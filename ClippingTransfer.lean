module

public import OversizedPartner

@[expose] public section

namespace Erdos708.ClippingTransfer
open Finset DivisorIntervalTransfer OversizedPartner

noncomputable def excess (a : ℝ) (j : ℕ) := max (a*j-1) 0

private theorem mono_excess {a : ℝ} (ha : 0 ≤ a) : Monotone (excess a) := by
  intro i j h
  unfold excess
  gcongr

private theorem expansion (a : ℝ) (p n B : ℕ) (hp : Nat.Prime p) (hn : n ≠ 0) :
    (∑ j ∈ range B, if p^(j+1) ∣ n then excess a (j+1)-excess a j else 0) =
      excess a (min B (n.factorization p)) := by
  induction B with
  | zero => simp [excess]
  | succ B ih =>
    rw [sum_range_succ, ih]
    simp only [hp.pow_dvd_iff_le_factorization hn]
    split_ifs with h
    · rw [min_eq_left (by omega),min_eq_left h]
      ring
    · rw [min_eq_right (by omega),min_eq_right (by omega),add_zero]

theorem one_prime (a : ℝ) (ha : 0 ≤ a) (p s X : ℕ) (hp : Nat.Prime p) :
    block (fun n => excess a (n.factorization p)) 0 X ≤
    block (fun n => excess a (n.factorization p)) s X := by
  let B := s+X
  let f := fun j n : ℕ => if p^(j+1) ∣ n then excess a (j+1)-excess a j else 0
  have expand (t : ℕ) (ht : t ≤ s) :
      block (fun n => excess a (n.factorization p)) t X =
      ∑ j ∈ range B, block (f j) t X := by
    unfold block
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have lt : t+k+1 ≤ B := by dsimp [B]; omega
    have expBound := Nat.factorization_le_of_le_pow (p:=p)
      (lt.trans (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)))
    simpa [f, min_eq_right expBound] using (expansion a p (t+k+1) B (by assumption) (by omega)).symm
  rw [expand 0 (Nat.zero_le _),expand s le_rfl]
  apply sum_le_sum
  intro j _
  have nn := mono_excess ha (Nat.le_succ j)
  simpa only [f,add_zero,max_eq_right (by linarith : -(excess a (j+1)-excess a j) ≤ 0)] using
    term (p^(j+1)) s X (excess a (j+1)-excess a j)

theorem surplus_transfer (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) :
    block (fun n => price P z n - clipped P z n) 0 X ≤
    block (fun n => price P z n - clipped P z n) s X := by
  have eqn (t : ℕ) : block (fun n => price P z n - clipped P z n) t X =
      ∑ p ∈ P, block (fun n => excess (z p) (n.factorization p)) t X := by
    unfold block price clipped
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    dsimp only
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold excess
    rcases le_total 1 (z p * ((t+k+1).factorization p:ℝ)) with h | h
    · rw [min_eq_left h,max_eq_left (by linarith)]
    · rw [min_eq_right h,max_eq_right (by linarith),sub_self]
  rw [eqn,eqn]
  exact sum_le_sum fun p h => one_prime _ (hz p h) p s X (hp p h)

theorem lift_hinge (P A : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (err : ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) (sub : A ⊆ range X)
    (hc : (∑ k ∈ A, max (clipped P z (k+1)-2) 0) ≤
      block (fun n => max (clipped P z n-1) 0) s X + err) :
    (∑ k ∈ A, max (price P z (k+1)-2) 0) ≤
      block (fun n => max (price P z n-1) 0) s X + err := by
  have leP (n : ℕ) : clipped P z n ≤ price P z n :=
    sum_le_sum fun p _ => min_le_right _ _
  have ident (n : ℕ) : price P z n - clipped P z n + max (clipped P z n-1) 0 =
      max (price P z n-1) 0 := by
    by_cases h : ∃ p ∈ P, 1 ≤ z p * (n.factorization p:ℝ)
    · obtain ⟨p,hm,h⟩ := h
      have base := single_le_sum (f:=fun q => min 1 (z q * (n.factorization q:ℝ)))
        (fun q hq => le_min (by norm_num) (mul_nonneg (hz q hq) (Nat.cast_nonneg _))) hm
      rw [min_eq_left h] at base
      change 1 ≤ clipped P z n at base
      rw [max_eq_left (by linarith),max_eq_left (by linarith [leP n])]
      ring
    · have eqn : clipped P z n = price P z n := by
        apply sum_congr rfl
        intro p hm
        exact min_eq_right (le_of_not_ge fun hh => h ⟨p,hm,hh⟩)
      simp [eqn]
  have cost := surplus_transfer P z s X hp hz
  have part : (∑ k ∈ A, (price P z (k+1)-clipped P z (k+1))) ≤
      block (fun n => price P z n - clipped P z n) 0 X := by
    simpa [block] using sum_le_sum_of_subset_of_nonneg (f:=fun k => price P z (k+1)-clipped P z (k+1))
      sub (fun k _ _ => sub_nonneg.mpr (leP _))
  have target : block (fun n => price P z n - clipped P z n) s X +
      block (fun n => max (clipped P z n-1) 0) s X = block (fun n => max (price P z n-1) 0) s X := by
    simp only [block,←sum_add_distrib,ident]
  calc
    _ ≤ ∑ k ∈ A, ((price P z (k+1)-clipped P z (k+1)) + max (clipped P z (k+1)-2) 0) := by
      apply sum_le_sum
      intro k _
      apply max_le <;> linarith [leP (k+1),le_max_left (clipped P z (k+1)-2) 0,
        le_max_right (clipped P z (k+1)-2) 0]
    _ ≤ _ := by rw [sum_add_distrib]; linarith

#print axioms lift_hinge
#print axioms surplus_transfer
end Erdos708.ClippingTransfer
