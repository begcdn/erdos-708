module

public import CoverDuality
public import DenseVariance

@[expose] public section

namespace Erdos708.DenseWeakPrices
open Finset DivisorIntervalTransfer OversizedPartner SparsePairTransfer DenseVariance HalfSample
noncomputable section

theorem distinct_le_price (P Q : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0) (sub : Q ⊆ P)
    (prime : ∀ p ∈ Q, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) :
    distinctPrice Q z n ≤ price P z n := by
  calc
    _ ≤ ∑ p ∈ Q, z p*n.factorization p := by
      apply sum_le_sum; intro p hp
      apply mul_le_mul_of_nonneg_left _ (hz _ (sub hp))
      unfold mult
      split_ifs with hit
      · exact_mod_cast ((prime p hp).dvd_iff_one_le_factorization hn).mp hit
      · positivity
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun p hp _ => mul_nonneg (hz p hp) (Nat.cast_nonneg _)

/-- A large mean on distinct small prime factors already proves the full
two-threshold inequality, for arbitrary prices on the other factors. -/
theorem large_mean (P Q : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (sub : Q ⊆ P)
    (prime : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (short : Q.card^2 ≤ X) (large : 8 ≤ mean Q z) :
    block (fun n => hinge 2 (price P z n)) 0 X ≤ block (fun n => hinge 1 (price P z n)) s X := by
  let μ := mean Q z
  let f := distinctPrice Q z
  let w := price P z
  have qp := fun p h => prime p (sub h)
  have dom (n) (hn : n ≠ 0) := distinct_le_price P Q z n hn sub qp (fun p h => (hz p h).1)
  have nn (n) : 0 ≤ w n := sum_nonneg fun p h => mul_nonneg (hz p h).1 (Nat.cast_nonneg _)
  have var := variance Q z 0 X 1 qp (fun p h => hz p (sub h)) short
  change 8 ≤ μ at large
  change block (fun n => (f n-μ)^2) 0 X ≤ X*(1*μ+3*1^2) at var
  let c := (μ-2)^2
  have cp : 0 < c := sq_pos_of_pos (by linarith)
  have gain : 2*(μ+3) ≤ c := by dsimp [c]; nlinarith [sq_nonneg (μ-8)]
  have loss (n) (hn : n ≠ 0) : hinge 2 (w n)*c ≤ (w n-2)*c+2*(f n-μ)^2 := by
    by_cases high : 2 ≤ w n
    · rw [hinge,max_eq_left (sub_nonneg.mpr high)]; linarith [sq_nonneg (f n-μ)]
    · rw [hinge,max_eq_right (by linarith)]
      have le : μ-2 ≤ μ-f n := by have := dom n hn; change f n ≤ w n at this; linarith
      have sq := mul_self_le_mul_self (by linarith : 0 ≤ μ-2) le
      dsimp [c]; nlinarith only [sq,mul_nonneg (nn n) cp.le]
  have bal : block (fun n => hinge 2 (w n)) 0 X *c ≤ (block w 0 X - X)*c := by
    have h := sum_le_sum (s:=range X) (fun k _ => loss (0+k+1) (by omega))
    simp only [block] at var ⊢
    simp only [sub_mul,sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at h
    linarith only [h,var,mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg X)]
  have lin : block w 0 X ≤ block w s X := by
    unfold block
    dsimp [w,price]
    rw [sum_comm,Finset.sum_comm (s:=range X)]
    apply sum_le_sum; intro p hp
    simp only [←mul_sum,Nat.zero_add]
    exact mul_le_mul_of_nonneg_left (CoverDuality.valuation_capacity (range X) s X p (prime p hp) Subset.rfl) (hz p hp).1
  have target : block w s X - X ≤ block (fun n => hinge 1 (w n)) s X := by
    have h := sum_le_sum (s:=range X) (fun k _ => le_max_left (w (s+k+1)-1) 0)
    simpa [block,hinge,sum_sub_distrib] using h
  exact (le_of_mul_le_mul_right bal cp).trans ((sub_le_sub_right lin _).trans target)

/-- An L1 bound for replacing weak distinct prices by their common mean. -/
theorem flatten_distinct (Q : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (b : ℝ)
    (prime : ∀ p ∈ Q, Nat.Prime p) (hz : ∀ p ∈ Q, 0 ≤ z p ∧ z p ≤ b)
    (short : Q.card^2 ≤ X) :
    block (fun n => |distinctPrice Q z n - mean Q z|) s X ≤
      X*Real.sqrt (b*mean Q z+3*b^2) := by
  have var := variance Q z s X b prime hz short
  let f := fun k => distinctPrice Q z (s+k+1) - mean Q z
  have cs := sq_sum_le_card_mul_sum_sq (s:=range X) (f:=fun k => |f k|)
  simp only [card_range,sq_abs] at cs
  change ∑ k ∈ range X, f k^2 ≤ _ at var
  change ∑ k ∈ range X, |f k| ≤ _
  by_cases bn : 0 ≤ b
  · have mp : 0 ≤ mean Q z := sum_nonneg fun p hp => mul_nonneg (hz p hp).1 (by positivity)
    have nn : 0 ≤ b*mean Q z+3*b^2 := by positivity
    have rhs : 0 ≤ (X:ℝ)*Real.sqrt (b*mean Q z+3*b^2) := by positivity
    apply (sq_le_sq₀ (sum_nonneg fun k _ => abs_nonneg _) rhs).mp
    rw [mul_pow,Real.sq_sqrt nn]
    exact cs.trans ((mul_le_mul_of_nonneg_left var (Nat.cast_nonneg X)).trans_eq (by ring))
  · have empty : Q = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => bn ((hz p hp).1.trans (hz p hp).2)
    simp [f,empty,distinctPrice,mean]; positivity

#print axioms large_mean
#print axioms flatten_distinct
end
end Erdos708.DenseWeakPrices
