module

public import DivisorIntervalTransfer
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Erdos708.PeriodicDivisorTransfer

open Finset DivisorIntervalTransfer

theorem split_at (f : ℕ → ℝ) (s a b : ℕ) :
    block f s (a+b) = block f s a + block f (s+a) b := by
  simp [block, Finset.sum_range_add, Nat.add_assoc]

theorem period_block (f : ℕ → ℝ) {L : ℕ} (h : ∀ n, f (n+L) = f n) (s : ℕ) :
    block f s L = block f 0 L := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h1 := split_at f s 1 L
    have h2 := split_at f s L 1
    rw [Nat.add_comm 1 L] at h1
    rw [h2] at h1
    have one (a : ℕ) : block f a 1 = f (a+1) := by simp [block]
    rw [one, one, show s+L+1 = (s+1)+L by omega, h, ih] at h1
    linarith

theorem remove_periods (f : ℕ → ℝ) {L : ℕ} (h : ∀ n, f (n+L) = f n)
    (k r s : ℕ) :
    block f s (L*k+r) = k * block f 0 L + block f (s+L*k) r := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show L*k+L+r = L+(L*k+r) by omega, split_at, ih, period_block f h]
    rw [show s+L+L*k = s+(L*k+L) by omega, Nat.cast_succ]
    ring

/-- A remainder shorter than one period contains at most Q multiples of d. -/
theorem remainder_bound (f : ℕ → ℝ) {d Q r : ℕ} (hd : 0 < d) (hr : r < d*Q)
    {B : ℝ} (hB : 0 ≤ B) (bound : ∀ x, |f x| ≤ if d ∣ x then B else 0)
    (s : ℕ) : |block f s r| ≤ Q*B := by
  let g := fun x => if d ∣ x then (1:ℝ) else 0
  have hb := split g s r
  change block (fun x => if d ∣ x then (1:ℝ) else 0) 0 (s+r) =
    block (fun x => if d ∣ x then (1:ℝ) else 0) 0 s + block g s r at hb
  rw [initial_block,initial_block] at hb
  have hh := Nat.add_div_le_div_add_div_add_one s r d
  have hq : r/d < Q := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using hr)
  have hn : (s+r)/d ≤ s/d+Q := by omega
  have hn' : (((s+r)/d : ℕ):ℝ) ≤ ((s/d:ℕ):ℝ) + Q := by exact_mod_cast hn
  have cap : block g s r ≤ Q := by linarith
  calc
    |block f s r| ≤ ∑ k ∈ range r, |f (s+k+1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range r, g (s+k+1)*B := by
      apply Finset.sum_le_sum
      intro k _
      simpa [g,ite_mul] using bound (s+k+1)
    _ = block g s r * B := by simp [block,Finset.sum_mul]
    _ ≤ Q*B := mul_le_mul_of_nonneg_right cap hB

theorem periodic_divisor_transfer (f : ℕ → ℝ) {d Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (per : ∀ n, f (n+d*Q) = f n)
    {B : ℝ} (hB : 0 ≤ B) (bound : ∀ x, |f x| ≤ if d ∣ x then B else 0)
    (s X : ℕ) : |block f 0 X - block f s X| ≤ 2*Q*B := by
  let L := d*Q
  have hl : 0 < L := Nat.mul_pos hd hQ
  let r := X%L
  let k := X/L
  have rep : L*k+r = X := Nat.div_add_mod X L
  have a := remove_periods f per k r 0
  have b := remove_periods f per k r s
  change block f 0 (L*k+r) = _ at a
  change block f s (L*k+r) = _ at b
  rw [rep] at a b
  have rr : r < d*Q := Nat.mod_lt X hl
  have ha := abs_le.mp (remainder_bound f hd rr hB bound (0+L*k))
  have hb := abs_le.mp (remainder_bound f hd rr hB bound (s+L*k))
  apply abs_le.mpr
  constructor <;> linarith

#print axioms periodic_divisor_transfer
end Erdos708.PeriodicDivisorTransfer
