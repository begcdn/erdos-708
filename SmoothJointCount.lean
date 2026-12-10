module

public import SmoothJoint
public import SmoothClassError

@[expose] public section

namespace Erdos708.SmoothJointCount
open Finset SmoothJoint SmoothClassError SmoothRankin SmoothBandModel SmoothBandSieve DivisorIntervalTransfer SparsePairTransfer
noncomputable section

private theorem degree_count (n h : ℕ) : (∑ j ∈ range (h+1), n.choose j) ≤ (n+1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,pow_succ]
    have hi := (Nat.choose_le_pow n (h+1)).trans
      (show n^(h+1) ≤ (n+1)^h*n by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) h))
    nlinarith only [ih,hi]

/-- Each band gets half the previous logarithmic size budget. -/
def fit : List (List ℕ) → ℝ → Prop
  | [], _ => True
  | ps::bs, u => (ps.toFinset.card:ℝ)+1 ≤ Real.exp u ∧ fit bs (u/2)

theorem fee_bound (bs : List (List ℕ)) (k : ℕ) (u : ℝ) (un : 0≤u) (ok : fit bs u) :
    0 ≤ (fees bs k).1 ∧ 0 ≤ (fees bs k).2 ∧
      (fees bs k).1+(fees bs k).2 ≤ Real.exp (u*(4*k+6)) := by
  induction bs generalizing k u with
  | nil => simp only [fees,zero_le_one,le_refl,add_zero,true_and,Real.one_le_exp_iff]; positivity
  | cons ps bs ih =>
    obtain ⟨size,rest⟩ := ok
    obtain ⟨nu,ne,bd⟩ := ih (k+1) (u/2) (by positivity) rest
    have eu : 0 ≤ upperFee ps k := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have ee : 0 ≤ errFee ps k := Nat.cast_nonneg _
    have small : upperFee ps k+errFee ps k ≤ ((ps.toFinset.card:ℝ)+1)^(2*k+1) := by
      unfold upperFee errFee
      simp only [card_powersetCard]
      exact_mod_cast (show (∑ j ∈ range (2*k+1), ps.toFinset.card.choose j)+
        ps.toFinset.card.choose (2*k+1) ≤ _ by rw [←sum_range_succ]; exact degree_count _ _)
    have est := small.trans (pow_le_pow_left₀ (by positivity) size _)
    rw [←Real.exp_nat_mul] at est
    have full := mul_le_mul est bd (add_nonneg nu ne) (Real.exp_pos _).le
    rw [←Real.exp_add] at full
    simp only [fees]
    refine ⟨mul_nonneg eu nu,add_nonneg (mul_nonneg ee nu) (mul_nonneg eu ne),?_⟩
    have idn : ((2*k+1:ℕ):ℝ)*u + u/2*(4*((k+1:ℕ):ℝ)+6) = u*(4*k+6) := by push_cast; ring
    rw [idn] at full
    nlinarith only [full,mul_nonneg ee ne]

private theorem no_hit_indicator (bs : List (List ℕ)) (k n : ℕ) :
    ((profiles bs k n).map (fun b => emptyHit b.1)).prod =
      if ∀ p ∈ bs.flatten, ¬p ∣ n then 1 else 0 := by
  classical
  induction bs generalizing k with
  | nil => simp [profiles]
  | cons ps bs ih =>
    have emp : hits ps n = 0 ↔ ∀ p ∈ ps, ¬p ∣ n := by
      simp [hits,List.filter_eq_nil_iff]
    simp only [profiles,List.map_cons,List.prod_cons]
    rw [ih]
    have both : (∀ p ∈ (ps::bs).flatten, ¬p ∣ n) ↔
        (∀ p ∈ ps, ¬p ∣ n) ∧ (∀ p ∈ bs.flatten, ¬p ∣ n) := by
      simp only [List.flatten_cons,List.mem_append,or_imp,forall_and]
    simp only [emptyHit,emp,both]
    split_ifs <;> simp_all

private theorem mass_eq (bs : List (List ℕ)) (nd : bs.flatten.Nodup) :
    noHits (bs.map probs) = mass bs.flatten.toFinset := by
  rw [mass,List.prod_toFinset _ nd]
  induction bs with
  | nil => simp [noHits]
  | cons ps bs ih =>
    have tail := List.Nodup.of_append_right nd
    simpa [noHits,probs,miss,List.map_map,Function.comp_def] using
      congrArg (fun a => (ps.map (fun p : ℕ => 1-1/(p:ℝ))).prod*a) (ih tail)

/-- Joint arithmetic lower count of a specified smooth part, including
the endpoint loss from every band and a uniform bound for the model error. -/
theorem exact_lower (bs : List (List ℕ)) (k s H : ℕ) (u : ℝ)
    (nd : bs.flatten.Nodup) (prime : ∀ p ∈ bs.flatten, Nat.Prime p)
    (good : ∀ xs ∈ bs.map probs, valid xs ∧ xs.sum≤2)
    (un : 0≤u) (size : fit bs u) (cut : 2*rate k ≤ 1)
    (a : Nat.factoredNumbers bs.flatten.toFinset) :
    ((H:ℝ)/a.val) * (mass bs.flatten.toFinset*(1-2*rate k)) ≤
      (((range H).filter (fun i => part bs.flatten.toFinset (s+i+1)=a)).card:ℝ)
        + Real.exp (u*(4*k+6)) := by
  classical
  let P := bs.flatten.toFinset
  let U := fun n : ℕ => ((widths (profiles bs k n)).1:ℝ)
  let E := fun n : ℕ => ((widths (profiles bs k n)).2:ℝ)
  have pos := Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp a.property).1
  have pr (p) (pm : p ∈ P) := prime p (List.mem_toFinset.mp pm)
  have site (n : ℕ) (nz : n≠0) :
      mult a.val n*U (n/a.val) - mult a.val n*E (n/a.val) ≤
        if part P n=a then 1 else 0 := by
    have sw := (sandwich (profiles bs k (n/a.val))).2.2
    rw [no_hit_indicator] at sw
    by_cases dv : a.val ∣ n
    · have iff := exact_class P pr a n nz
      by_cases rough : ∀ p ∈ P, ¬p ∣ n/a.val
      · have r : ∀ p ∈ bs.flatten, ¬p ∣ n/a.val := fun p pm => rough p (List.mem_toFinset.mpr pm)
        simp only [if_pos r] at sw
        simp only [mult,if_pos dv,one_mul,if_pos (iff.mpr ⟨dv,rough⟩)]
        dsimp [U,E]; exact_mod_cast sw
      · have r : ¬∀ p ∈ bs.flatten, ¬p ∣ n/a.val :=
          fun h => rough (fun p pm => h p (List.mem_toFinset.mp pm))
        simp only [if_neg r] at sw
        simp only [mult,if_pos dv,one_mul,if_neg (fun h => rough (iff.mp h).2)]
        dsimp [U,E]; exact_mod_cast sw
    · simp [mult,dv]; split <;> norm_num
  obtain ⟨up,err⟩ := joint bs k nd prime
  have first := (abs_le.mp (up a.val s H pos)).1
  have second := (abs_le.mp (err a.val s H pos)).2
  have cnt := sum_le_sum (s:=range H) (fun i _ => site (s+i+1) (by omega))
  simp only [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at cnt
  have ind := independent_lower (bs.map probs) k good cut
  rw [mass_eq bs nd] at ind
  have low := mul_le_mul_of_nonneg_left ind (show 0≤(H:ℝ)/a.val by positivity)
  have fee := (fee_bound bs k u un size).2.2
  simp only [block] at first second
  dsimp [U,E] at cnt
  change _ ≤ (((range H).filter (fun i => part P (s+i+1)=a)).card:ℝ) + _
  nlinarith only [first,second,cnt,low,fee]

theorem event_bound (bs : List (List ℕ)) (k s H Y : ℕ) (u : ℝ) (hy : 2≤Y) (hH : 0<H)
    (nd : bs.flatten.Nodup) (prime : ∀ p ∈ bs.flatten, Nat.Prime p ∧ p≤Y)
    (good : ∀ xs ∈ bs.map probs, valid xs ∧ xs.sum≤2)
    (un : 0≤u) (size : fit bs u) (cut : 2*rate k ≤ 1)
    (B : Set (Nat.factoredNumbers bs.flatten.toFinset)) [DecidablePred (· ∈ B)] :
    |(∑' n, B.indicator (fun n : Nat.factoredNumbers bs.flatten.toFinset =>
        mass bs.flatten.toFinset/n.val) n) -
      (((range H).filter (fun i => part bs.flatten.toFinset (s+i+1) ∈ B)).card:ℝ)/H| ≤
      2*rate k + (Real.exp (u*(4*k+6))/H)*((H:ℝ)^(1/3:ℝ)+1)
        + Real.exp (4-Real.log H/(12*Real.log Y)) := by
  have hn : (0:ℝ)<H := by exact_mod_cast hH
  apply interval_event _ Y s H hy hH (fun p pm => prime p (List.mem_toFinset.mp pm)) _ _
    (by unfold rate; positivity) (by positivity)
  intro n _
  have lo := exact_lower bs k s H u nd (fun p pm => (prime p pm).1) good un size cut n
  have div := div_le_div_of_nonneg_right lo hn.le
  rw [add_div] at div
  have eqn (m : ℝ) : ((H:ℝ)/n.val)*(m*(1-2*rate k))/H =
      m/n.val - 2*rate k*(m/n.val) := by field_simp
  rw [eqn] at div
  linarith only [div]

#print axioms event_bound
#print axioms fee_bound
end
end Erdos708.SmoothJointCount
