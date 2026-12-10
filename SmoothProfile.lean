module

public import SmoothJointCount
public import DenseFlatten
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Erdos708.SmoothProfile
open Finset SmoothJointCount SmoothJoint SmoothClassError SmoothRankin SmoothBandModel
noncomputable section

theorem bands (P : Finset ℕ) (Y : ℕ) (u : ℝ) (bound : (Y:ℝ)≤Real.exp u)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y) :
    ∃ bs : List (List ℕ), bs.flatten.toFinset=P ∧ bs.flatten.Nodup ∧
      (∀ xs ∈ bs.map probs, valid xs ∧ xs.sum≤2) ∧ fit bs u := by
  classical
  induction Y using Nat.strong_induction_on generalizing P u with
  | h Y ih =>
    by_cases emp : P=∅
    · exact ⟨[],by simp [emp],by simp,by simp,trivial⟩
    obtain ⟨p,pm⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    have big := (hp p pm).1.two_le.trans (hp p pm).2
    let y := Nat.sqrt Y
    let L := P.filter (·≤y)
    let R := P \ L
    have hl (p) (pm : p∈L) : Nat.Prime p ∧ p≤y :=
      ⟨(hp p (mem_filter.mp pm).1).1,(mem_filter.mp pm).2⟩
    have hr (p) (pm : p∈R) : Nat.Prime p ∧ Y<p^2 ∧ p≤Y := by
      obtain ⟨inP,out⟩ := mem_sdiff.mp pm
      exact ⟨(hp p inP).1,lt_of_not_ge (fun h => out (mem_filter.mpr ⟨inP,Nat.le_sqrt'.mpr h⟩)),(hp p inP).2⟩
    have root : (y:ℝ) ≤ Real.exp (u/2) := by
      have sqy : (y:ℝ)^2 ≤ Y := by exact_mod_cast (show y^2≤Y by simpa [y,sq] using Nat.sqrt_le Y)
      have eqn : Real.exp (u/2)^2 = Real.exp u := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith only [sqy,bound,eqn,Real.exp_pos (u/2),sq_nonneg ((y:ℝ)-Real.exp (u/2))]
    obtain ⟨bs,union,distinct,good,sz⟩ := ih y (Nat.sqrt_lt_self big) L (u/2) root hl
    refine ⟨R.toList::bs,?_,?_,?_,?_⟩
    · simp [union,R,sdiff_union_of_subset (show L ⊆ P from filter_subset ..)]
    · apply List.nodup_append'.mpr
      refine ⟨R.nodup_toList,distinct,?_⟩
      intro r hm hr'
      have ins := List.mem_toFinset.mpr hr'
      rw [union] at ins
      exact (mem_sdiff.mp (Finset.mem_toList.mp hm)).2 ins
    · intro xs mem
      obtain rfl | rest := List.mem_cons.mp mem
      · constructor
        · intro x xm
          obtain ⟨r,rm,rfl⟩ := List.mem_map.mp xm
          have rp := (hr r (Finset.mem_toList.mp rm)).1
          exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast rp.two_le)⟩
        · have mass := DenseFlatten.large_mass R Y (by omega) hr
          simpa [probs,SparsePairTransfer.reciprocal,List.sum_toFinset _ R.nodup_toList] using mass
      · exact good xs rest
    · refine ⟨?_,sz⟩
      have inc : R ⊆ Icc 2 Y := fun r rm => mem_Icc.mpr ⟨(hr r rm).1.two_le,(hr r rm).2.2⟩
      have card := card_le_card inc
      rw [Nat.card_Icc] at card
      apply le_trans _ bound
      simp only [Finset.toList_toFinset]
      exact_mod_cast (show R.card+1≤Y by omega)

/-- All the prime bands and the exact-atom lower bounds are constructed;
the result is uniform over the shift, prime pool, and smooth-profile event. -/
theorem comparison (P : Finset ℕ) (Y s H k : ℕ) (hy : 2≤Y) (hH : 0<H)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y) (cut : 2*rate k≤1)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    |(∑' n, B.indicator (fun n : Nat.factoredNumbers P => mass P/n.val) n) -
      (((range H).filter (fun i => part P (s+i+1) ∈ B)).card:ℝ)/H| ≤
      2*rate k + (Real.exp (Real.log Y*(4*k+6))/H)*((H:ℝ)^(1/3:ℝ)+1)
        + Real.exp (4-Real.log H/(12*Real.log Y)) := by
  have yr : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  obtain ⟨bs,union,nd,good,sz⟩ := bands P Y (Real.log Y) (Real.exp_log yr).ge hp
  subst P
  exact event_bound bs k s H Y (Real.log Y) hy hH nd (fun p pm => hp p (List.mem_toFinset.mpr pm)) good
    (Real.log_nonneg (by exact_mod_cast (show 1≤Y by omega))) sz cut B

/-- Exponential accuracy for every smooth class on a translated interval.
The interval-to-sieve log ratio only needs to grow linearly with L. -/
theorem uniform (P : Finset ℕ) (Y s H : ℕ) (L : ℝ) (large : 100 ≤ L)
    (hy : 2≤Y) (hH : 0<H) (hp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (length_bound : 100*L*Real.log Y ≤ Real.log H)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    |(∑' n, B.indicator (fun n : Nat.factoredNumbers P => mass P/n.val) n) -
      (((range H).filter (fun i => part P (s+i+1) ∈ B)).card:ℝ)/H| ≤ Real.exp (-4*L) := by
  let k := ⌈8*L⌉₊
  let u := Real.log Y
  let v := Real.log H
  have log2 : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have umin : 1/2 ≤ u := log2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hy))
  have vp : 0 ≤ v := Real.log_nonneg (by exact_mod_cast hH)
  have up : 0<u := by linarith
  have lp : 0≤L := by linarith
  have kmin : 8*L ≤ (k:ℝ) := Nat.le_ceil _
  have kmax : (k:ℝ) ≤ 8*L+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have r : 2*rate k ≤ Real.exp (-5*L) := by
    have ide : 2*rate k = Real.exp (10-(2*k:ℕ)*Real.log 2) := by
      rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
      unfold rate; rw [pow_succ]; ring
    rw [ide,Real.exp_le_exp]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg k),kmin,large]
  have cut := r.trans (Real.exp_le_one_iff.mpr (by linarith))
  have cmp := comparison P Y s H k hy hH hp cut B
  have length' : 100*L*u ≤ v := length_bound
  have exponent : u*(4*k+6) - 2*v/3 ≤ -5*L := by
    nlinarith only [mul_le_mul_of_nonneg_left kmax up.le,length',
      mul_nonneg (show 0≤L-1 by linarith) (show 0≤u-1/2 by linarith),umin,large,
      mul_nonneg up.le (show 0 ≤ L-10 by linarith)]
  have yr : 0 < (H:ℝ) := by exact_mod_cast hH
  have heq : Real.exp v = H := Real.exp_log yr
  have root : (H:ℝ)^(1/3:ℝ) = Real.exp (v/3) := by rw [Real.rpow_def_of_pos yr]; congr 1; dsimp [v]; ring
  have root1 : 1 ≤ Real.exp (v/3) := Real.one_le_exp_iff.mpr (by positivity)
  have middle : (Real.exp (u*(4*k+6))/H)*((H:ℝ)^(1/3:ℝ)+1) ≤ 2*Real.exp (-5*L) := by
    rw [root,←heq,←Real.exp_sub]
    have m := mul_le_mul_of_nonneg_left (show Real.exp (v/3)+1 ≤ 2*Real.exp (v/3) by linarith) (Real.exp_pos (u*(4*k+6)-v)).le
    apply m.trans
    rw [←mul_left_comm,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr; linarith
  have last : Real.exp (4-v/(12*u)) ≤ Real.exp (-5*L) := by
    have cmp' : (5*L+4)*(12*u) ≤ v := by
      calc
        _ ≤ (100*L)*u := by rw [mul_assoc]; nlinarith only [mul_le_mul_of_nonneg_right (show (5*L+4)*12 ≤ 100*L by linarith) up.le]
        _ ≤ _ := length'
    linarith only [Real.exp_le_exp.mpr (show 4-v/(12*u)≤ -5*L by
      linarith only [(le_div_iff₀ (show 0<12*u by positivity)).mpr cmp'])]
  have pay : 4*Real.exp (-5*L) ≤ Real.exp (-4*L) := by
    have four : 4≤Real.exp L := by linarith [Real.add_one_le_exp L]
    have h := mul_le_mul_of_nonneg_right four (Real.exp_pos (-5*L)).le
    rw [←Real.exp_add] at h
    simpa only [show L+ -5*L = -4*L by ring] using h
  change _ ≤ 2*rate k + (Real.exp (u*(4*k+6))/H)*((H:ℝ)^(1/3:ℝ)+1) + Real.exp (4-v/(12*u)) at cmp
  linarith only [cmp,r,middle,last,pay]

#print axioms uniform
#print axioms comparison
end
end Erdos708.SmoothProfile
