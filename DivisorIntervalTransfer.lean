module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos708.DivisorIntervalTransfer

open Finset

/-- The sum runs over s+1 through s+X, inclusive. -/
noncomputable def block (f : ℕ → ℝ) (s X : ℕ) : ℝ :=
  ∑ k ∈ range X, f (s+k+1)

noncomputable def poly (D : Finset ℕ) (c : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ d ∈ D, if d ∣ x then c d else 0

theorem initial_block (d n : ℕ) (w : ℝ) :
    block (fun x => if d ∣ x then w else 0) 0 n = (n/d : ℕ)*w := by
  simp [block, ←Finset.sum_filter, Nat.card_multiples] 

theorem split (f : ℕ → ℝ) (s X : ℕ) :
    block f 0 (s+X) = block f 0 s + block f s X := by
  simp [block, Finset.sum_range_add]

theorem term (d s X : ℕ) (w : ℝ) :
    block (fun x => if d ∣ x then w else 0) 0 X ≤
      block (fun x => if d ∣ x then w else 0) s X + max (-w) 0 := by
  have eqn := split (fun x => if d ∣ x then w else 0) s X
  rw [initial_block, initial_block] at eqn
  rw [initial_block]
  have lo : s/d + X/d ≤ (s+X)/d := Nat.div_add_div_le_add_div
  have hi := Nat.add_div_le_div_add_div_add_one s X d
  have alt : (s+X)/d = s/d+X/d ∨ (s+X)/d = s/d+X/d+1 := by omega
  rcases alt with h | h <;> rw [h] at eqn <;> push_cast at eqn <;>
    linarith [le_max_left (-w) 0, le_max_right (-w) 0]

theorem poly_sum (D : Finset ℕ) (c : ℕ → ℝ) (s X : ℕ) :
    block (poly D c) s X =
      ∑ d ∈ D, block (fun x => if d ∣ x then c d else 0) s X := by
  unfold block poly
  rw [Finset.sum_comm]

theorem polynomial_transfer (D : Finset ℕ) (c : ℕ → ℝ) (s X : ℕ) :
    block (poly D c) 0 X ≤ block (poly D c) s X + ∑ d ∈ D, max (-c d) 0 := by
  rw [poly_sum, poly_sum, ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => term d s X (c d)

/-- Pointwise comparison loses only the total negative coefficient mass. -/
theorem transfer (D : Finset ℕ) (c ref target : ℕ → ℝ) (s X : ℕ)
    (lower : ∀ x, 0 < x → x ≤ X → ref x ≤ poly D c x)
    (upper : ∀ x, poly D c x ≤ target x) :
    block ref 0 X ≤ block target s X + ∑ d ∈ D, max (-c d) 0 := by
  have hr : block ref 0 X ≤ block (poly D c) 0 X := by
    apply Finset.sum_le_sum
    intro k hk
    have := Finset.mem_range.mp hk
    exact lower _ (by omega) (by omega)
  have ht : block (poly D c) s X ≤ block target s X :=
    Finset.sum_le_sum fun _ _ => upper _
  linarith [polynomial_transfer D c s X]

#print axioms transfer
end Erdos708.DivisorIntervalTransfer
