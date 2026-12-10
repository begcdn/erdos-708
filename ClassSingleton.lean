module

public import SmoothRows

@[expose] public section

namespace Erdos708.ClassSingleton
open Finset SmoothRows SmoothClassError ConditionalRows SparsePairTransfer
noncomputable section

/-- Shift the single-base charges of any one smooth class, with an
absolute endpoint cost per charged prime. The weights may be the portions
removed by clipping at the bin deficit. -/
theorem transfer (P Q : Finset ℕ) (Y s X : ℕ) (L : ℝ) (B : Set (Nat.factoredNumbers P))
    [DecidablePred (· ∈ B)] (w : ℕ → ℝ) (large : 100≤L) (hy : 2≤Y)
    (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y) (qp : ∀ p ∈ Q, Nat.Prime p ∧ p∉P)
    (weights : ∀ p ∈ Q, 0≤w p ∧ w p≤1)
    (room : ∀ p ∈ Q, ∀ t ∈ ({0,s}:Finset ℕ),
      100*L*Real.log Y ≤ Real.log ((((t+X)/p-t/p:ℕ):ℝ))) :
    let C := fun n => part P n ∈ B
    let charge := fun t => ∑ p ∈ Q, w p * ((classSites C p t X).card:ℝ)
    charge 0 ≤ charge s + 2*Real.exp (-4*L)*X*reciprocal Q + 4*Q.card := by
  intro C charge
  let ξ := Real.exp (-4*L)
  let β := probability P B
  have prob := probability_bounds P B (fun p pm => (pp p pm).1)
  have err : 0≤ξ ∧ ξ≤1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have est (p) (pm : p∈Q) (t) (tm : t∈({0,s}:Finset ℕ)) :
      |((classSites C p t X).card:ℝ)-β*(X/p)| ≤ ξ*(X/p)+2 := by
    refine marginal C p t X (qp p pm).1.pos ?_ β ξ prob err ?_
    · intro n hn
      change (part P (p*n) ∈ B) ↔ part P n ∈ B
      rw [rough_invariance P _ _ (qp p pm).1.ne_zero hn.ne' (by
        intro a am dv
        exact (qp p pm).2 (((Nat.prime_dvd_prime_iff_eq (pp a am).1 (qp p pm).1).mp dv) ▸ am))]
    · exact ioc P Y _ _ L large hy pp (room p pm t tm) B
  have row (p) (pm : p∈Q) : w p*((classSites C p 0 X).card:ℝ) ≤
      w p*((classSites C p s X).card:ℝ) + (2*ξ*X)*((1:ℝ)/p)+4 := by
    have a := (abs_le.mp (est p pm 0 (by simp))).2
    have b := (abs_le.mp (est p pm s (by simp))).1
    have delta : ((classSites C p 0 X).card:ℝ)-((classSites C p s X).card:ℝ) ≤ 2*(ξ*(X/p)+2) := by linarith
    have dif := mul_le_mul_of_nonneg_left delta (weights p pm).1
    have fee := mul_le_mul_of_nonneg_right (weights p pm).2 (show 0≤2*(ξ*(X/p)+2) by positivity)
    rw [mul_sub] at dif
    linarith only [dif,fee,show 2*(ξ*(X/p)+2) = (2*ξ*X)*(1/p)+4 by ring]
  have total := sum_le_sum row
  simpa [charge,ξ,reciprocal,sum_add_distrib,mul_sum,mul_comm] using total

/-- The weighted incidence count is exactly the pointwise distinct-base charge. -/
theorem incidence (C : ℕ → Prop) [DecidablePred C] (Q : Finset ℕ) (w : ℕ → ℝ) (s X : ℕ) :
    (∑ p ∈ Q, w p * ((classSites C p s X).card:ℝ)) =
    ∑ k ∈ range X, if C (s+k+1) then ∑ p ∈ Q.filter (fun p => p ∣ s+k+1), w p else 0 := by
  calc
    _ = ∑ p ∈ Q, ∑ k ∈ range X, if p ∣ s+k+1 ∧ C (s+k+1) then w p else 0 := by
      apply sum_congr rfl
      intro p _
      rw [←sum_filter]
      simp [classSites,mul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      by_cases h : C (s+k+1) <;> simp [h,sum_filter]

#print axioms incidence
#print axioms transfer
end
end Erdos708.ClassSingleton
