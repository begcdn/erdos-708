module

public import SmoothRankin

@[expose] public section

namespace Erdos708.SmoothClassError
open Finset
noncomputable section

/-- Lower approximations on finitely many atoms suffice for a two-sided
bound on every event. Only the model needs a tail estimate. -/
theorem event_error {α : Type*} (p a : α → ℝ) (S : Finset α) (B : Set α)
    (pn : ∀ i, 0≤p i) (an : ∀ i, 0≤a i) (pm : HasSum p 1) (am : HasSum a 1)
    (ε δ : ℝ) (en : 0≤ε) (dn : 0≤δ)
    (atoms : ∀ i ∈ S, p i - a i ≤ ε*p i + δ) :
    |(∑' i, B.indicator p i) - ∑' i, B.indicator a i| ≤
      ε+δ*S.card+∑' i, (S:Set α)ᶜ.indicator p i := by
  classical
  let c := (S:Set α).indicator (fun _ => δ)
  have cs : HasSum c (δ*S.card) := by
    have e : HasSum c (∑ i ∈ S, c i) := hasSum_sum_of_ne_finset_zero (s:=S) (f:=c)
      (fun i hi => by simp [c,hi])
    have sum : (∑ i ∈ S, c i) = ∑ _i ∈ S, δ :=
      sum_congr rfl (fun i im => by simp [c,im])
    rwa [sum,sum_const,nsmul_eq_mul,mul_comm] at e
  have ts := pm.summable.indicator (S:Set α)ᶜ
  have budget := ((pm.mul_left ε).add cs).add ts.hasSum
  have loss (A : Set α) :
      (∑' i, A.indicator p i) - ∑' i, A.indicator a i ≤
        ε+δ*S.card+∑' i, (S:Set α)ᶜ.indicator p i := by
    have pt (i) : A.indicator p i - A.indicator a i ≤
        (ε*p i+c i)+(S:Set α)ᶜ.indicator p i := by
      by_cases ia : i ∈ A <;> by_cases ins : i ∈ S <;>
        simp [Set.indicator,ia,ins,c] <;> first | linarith only [atoms i ins] | nlinarith only [mul_nonneg en (pn i),pn i,an i,dn]
    have u := ((pm.summable.indicator A).sub (am.summable.indicator A)).tsum_le_tsum pt budget.summable
    rw [(pm.summable.indicator A).tsum_sub (am.summable.indicator A),budget.tsum_eq] at u
    simpa using u
  have split (f : α → ℝ) (hf : HasSum f 1) :
      (∑' i, B.indicator f i) + (∑' i, Bᶜ.indicator f i) = 1 := by
    rw [←(hf.summable.indicator B).tsum_add (hf.summable.indicator Bᶜ)]
    convert hf.tsum_eq using 1
    congr 1; funext i; by_cases h : i ∈ B <;> simp [Set.indicator,h]
  exact abs_le.mpr ⟨by linarith only [loss Bᶜ,split p pm,split a am],loss B⟩

/-- Event discrepancy in terms of the sieve lower bound for each small
exact smooth part. The empirical distribution may have arbitrary large parts. -/
theorem smooth_event (P : Finset ℕ) (Y : ℕ) (hy : 2≤Y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y) (H : ℝ) (hH : 0<H)
    (a : Nat.factoredNumbers P → ℝ) (an : ∀ n, 0≤a n) (am : HasSum a 1)
    (ε δ : ℝ) (en : 0≤ε) (dn : 0≤δ)
    (atoms : ∀ n : Nat.factoredNumbers P, (n.val:ℝ)<H^(1/3:ℝ) →
      SmoothRankin.mass P/n.val - a n ≤ ε*(SmoothRankin.mass P/n.val)+δ)
    (B : Set (Nat.factoredNumbers P)) :
    |(∑' n, B.indicator (fun n : Nat.factoredNumbers P => SmoothRankin.mass P/n.val) n) -
        ∑' n, B.indicator a n| ≤
      ε+δ*(H^(1/3:ℝ)+1)+Real.exp (4-Real.log H/(12*Real.log Y)) := by
  classical
  let T := H^(1/3:ℝ)
  let S := (range ⌈T⌉₊).subtype (· ∈ Nat.factoredNumbers P)
  have mem (n : Nat.factoredNumbers P) : n∈S ↔ (n.val:ℝ)<T := by
    simp [S,Nat.lt_ceil]
  have cnt : (S.card:ℝ) ≤ T+1 := by
    have le : S.card ≤ ⌈T⌉₊ := by
      simpa [S,Finset.subtype] using card_le_card
        (filter_subset (fun n => n ∈ Nat.factoredNumbers P) (range ⌈T⌉₊))
    exact (Nat.cast_le.mpr le).trans (Nat.ceil_lt_add_one (Real.rpow_nonneg hH.le _)).le
  have mn : 0 ≤ SmoothRankin.mass P := prod_nonneg fun p pm => sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (hp p pm).1.pos)).mpr (by exact_mod_cast (hp p pm).1.one_le))
  have e := event_error (fun n : Nat.factoredNumbers P => SmoothRankin.mass P/n.val)
    a S B (fun n => by positivity) an (SmoothRankin.total_probability P (fun p pm => (hp p pm).1))
    am ε δ en dn (fun n h => atoms n ((mem n).mp h))
  have eqn (n : Nat.factoredNumbers P) :
      (S:Set (Nat.factoredNumbers P))ᶜ.indicator (fun n => SmoothRankin.mass P/(n.val:ℝ)) n =
        if T≤(n.val:ℝ) then SmoothRankin.mass P/(n.val:ℝ) else 0 := by
    simp [Set.indicator,mem,not_lt]
  simp only [eqn] at e
  linarith only [e,mul_le_mul_of_nonneg_left cnt dn,SmoothRankin.cube_root_tail P Y hy hp H hH]

def part (P : Finset ℕ) (n : ℕ) : Nat.factoredNumbers P :=
  ⟨_,Nat.prod_mem_factoredNumbers P n⟩

theorem part_mul (P : Finset ℕ) (a b : ℕ) (ha : a≠0) (hb : b≠0) :
    (part P (a*b)).val = (part P a).val*(part P b).val := by
  have perm := (Nat.perm_primeFactorsList_mul ha hb).filter (fun p => decide (p ∈ P))
  simpa [part,List.filter_append] using perm.prod_eq

private theorem rough_part (P : Finset ℕ) (n : ℕ) (rough : ∀ p ∈ P, ¬p ∣ n) :
    (part P n).val = 1 := by
  have empty : (n.primeFactorsList.filter (fun p => decide (p ∈ P))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p pm
    simpa using (show p ∉ P from fun hp => rough p hp (Nat.dvd_of_mem_primeFactorsList pm))
  simp [part,empty]

theorem rough_invariance (P : Finset ℕ) (d n : ℕ) (hd : d≠0) (hn : n≠0)
    (rough : ∀ p ∈ P, ¬p ∣ d) : part P (d*n) = part P n := by
  apply Subtype.ext
  rw [part_mul P d n hd hn,rough_part P d rough,one_mul]

theorem exact_class (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (a : Nat.factoredNumbers P) (n : ℕ) (hn : n≠0) :
    part P n = a ↔ a.val ∣ n ∧ ∀ p ∈ P, ¬p ∣ n/a.val := by
  have pos := Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp a.property).1
  have fixed : (part P a.val).val = a.val := by
    change (a.val.primeFactorsList.filter (fun p => decide (p∈P))).prod = a.val
    rw [List.filter_eq_self.mpr (fun p pm => decide_eq_true (a.property.2 p pm))]
    exact Nat.prod_primeFactorsList pos.ne'
  have splits (dv : a.val ∣ n) : (part P n).val = a.val*(part P (n/a.val)).val := by
    have eqn := Nat.mul_div_cancel' dv
    have nz : n/a.val ≠ 0 := fun h => hn (by simpa [h] using eqn.symm)
    conv_lhs => rw [←eqn,part_mul P _ _ pos.ne' nz,fixed]
  constructor
  · intro e
    have dv : a.val ∣ n := by
      rw [←e]
      change (List.filter _ _).prod ∣ n
      calc
        _ ∣ n.primeFactorsList.prod := (List.filter_sublist ..).prod_dvd_prod
        _ = n := Nat.prod_primeFactorsList hn
    refine ⟨dv,?_⟩
    have prod := splits dv
    rw [e] at prod
    have one : (part P (n/a.val)).val = 1 :=
      Nat.eq_of_mul_eq_mul_left pos (show a.val*(part P (n/a.val)).val = a.val*1 by simpa using prod.symm)
    intro p pm hit
    have nz : n/a.val ≠ 0 := fun h => hn (by simpa [h] using (Nat.mul_div_cancel' dv).symm)
    have mem := (Nat.mem_primeFactorsList nz).mpr ⟨hp p pm,hit⟩
    have bad : p ∣ (part P (n/a.val)).val := List.dvd_prod (List.mem_filter.mpr ⟨mem,by simpa using pm⟩)
    rw [one] at bad
    exact (hp p pm).ne_one (Nat.dvd_one.mp bad)
  · rintro ⟨dv,rough⟩
    exact Subtype.ext (by rw [splits dv,rough_part P _ rough,mul_one])

private theorem empirical_event {α : Type*} [DecidableEq α] (f : ℕ → α) (H : ℕ)
    (B : Set α) [DecidablePred (· ∈ B)] :
    HasSum (B.indicator (fun n => (((range H).filter (fun k => f k = n)).card:ℝ)/H))
      ((((range H).filter (fun k => f k ∈ B)).card:ℝ)/H) := by
  classical
  let g := fun k n => if n=f k then (if f k ∈ B then (1:ℝ)/H else 0) else 0
  have h := hasSum_sum (s:=range H) (f:=g) (fun k _ =>
    hasSum_ite_eq (f k) (if f k ∈ B then (1:ℝ)/H else 0))
  have val (n : α) : B.indicator (fun n => (((range H).filter (fun k => f k=n)).card:ℝ)/H) n =
      ∑ k ∈ range H, g k n := by
    by_cases mem : n∈B
    · rw [Set.indicator_of_mem mem]
      have term (k) : g k n = if f k=n then (1:ℝ)/H else 0 := by
        by_cases eqn : f k=n <;> simp [g,eqn,mem,Ne.symm]
      simp only [term,←sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
    · rw [Set.indicator_of_notMem mem]
      symm; apply sum_eq_zero; intro k _
      by_cases eqn : f k=n <;> simp [g,eqn,mem,Ne.symm]
  simp only [funext val]
  simpa only [←sum_filter,sum_const,nsmul_eq_mul,mul_one_div] using h

/-- The event estimate in actual interval counts; only small-atom
lower counts remain to be supplied by the joint sieve. -/
theorem interval_event (P : Finset ℕ) (Y s H : ℕ) (hy : 2≤Y) (hH : 0<H)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y)
    (ε δ : ℝ) (en : 0≤ε) (dn : 0≤δ)
    (atoms : ∀ n : Nat.factoredNumbers P, (n.val:ℝ)<(H:ℝ)^(1/3:ℝ) →
      SmoothRankin.mass P/n.val - (((range H).filter (fun k => part P (s+k+1)=n)).card:ℝ)/H
        ≤ ε*(SmoothRankin.mass P/n.val)+δ)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    |(∑' n, B.indicator (fun n : Nat.factoredNumbers P => SmoothRankin.mass P/n.val) n) -
      (((range H).filter (fun k => part P (s+k+1) ∈ B)).card:ℝ)/H| ≤
        ε+δ*((H:ℝ)^(1/3:ℝ)+1)+Real.exp (4-Real.log H/(12*Real.log Y)) := by
  classical
  let f := fun k => part P (s+k+1)
  let a := fun n => (((range H).filter (fun k => f k=n)).card:ℝ)/H
  have full := empirical_event f H Set.univ
  have am : HasSum a 1 := by simpa [a,Nat.ne_of_gt hH] using full
  have est := smooth_event P Y hy hp H (by exact_mod_cast hH) a (fun n => by dsimp [a]; positivity)
    am ε δ en dn atoms B
  have obs := (empirical_event f H B).tsum_eq
  change (∑' n, B.indicator a n) = _ at obs
  rwa [obs] at est

#print axioms exact_class
#print axioms interval_event
#print axioms smooth_event
#print axioms event_error
end
end Erdos708.SmoothClassError
