module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace Erdos708.HalfDivisorSieve

abbrev Entry := ℕ × Bool

def ordered : ℕ → List Entry → Prop
  | _, [] => True
  | cap, (p, _) :: xs => 0 < p ∧ p ≤ cap ∧ ordered p xs

def hits : List Entry → ℕ
  | [] => 1
  | (p, true) :: xs => p * hits xs
  | (_, false) :: xs => hits xs

/-- Values normalized by the exact product of 1/2 over actual hits. -/
def bounds : List Entry → ℕ → ℕ → ℤ × ℤ
  | [], _, _ => (1, 1)
  | (p, hit) :: xs, d, X =>
    let skip := bounds xs d X
    if d*p ≤ X then
      if hit then
        let take := bounds xs (d*p) X
        (2*skip.1-take.2, 2*skip.2-take.1)
      else skip
    else (0, if hit then 2*skip.2 else skip.2)

theorem positive_hits {cap xs} (ord : ordered cap xs) : 0 < hits xs := by
  induction xs generalizing cap with
  | nil => decide
  | cons e xs ih =>
    rcases e with ⟨p, b⟩
    obtain ⟨hp, _, ht⟩ := ord
    cases b <;> simp only [hits]
    · exact ih ht
    · exact Nat.mul_pos hp (ih ht)

theorem universal (xs : List Entry) (d X : ℕ) :
    (bounds xs d X).1 ≤ 1 ∧ 1 ≤ (bounds xs d X).2 := by
  induction xs generalizing d with
  | nil => simp [bounds]
  | cons e xs ih =>
    rcases e with ⟨p, b⟩
    have hs := ih d
    have ht := ih (d*p)
    by_cases h : d*p ≤ X <;> cases b <;> simp [bounds,h] <;> omega

theorem reserve {xs cap d X} (ord : ordered cap xs)
    (room : d * hits xs * cap ≤ X) : bounds xs d X = (1,1) := by
  induction xs generalizing cap d with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp, hcap, ho⟩ := ord
    have hx : 1 ≤ hits xs := positive_hits ho
    cases b <;> simp only [hits] at room
    · have r := Nat.le_trans (Nat.mul_le_mul_left (d * hits xs) hcap) room
      have fit : d*p ≤ X := by
        have hd := Nat.mul_le_mul_left d hx
        simp only [Nat.mul_one] at hd
        exact Nat.le_trans (Nat.mul_le_mul_right p hd) r
      simp [bounds, fit, ih ho r]
    · have r := Nat.le_trans (Nat.mul_le_mul_left (d * (p * hits xs)) hcap) room
      have rt : d*p * hits xs * p ≤ X := by simpa [Nat.mul_assoc] using r
      have rs : d * hits xs * p ≤ X := by
        have h := Nat.mul_le_mul_right (hits xs) (Nat.mul_le_mul_left d (show 1 ≤ p from hp))
        simp only [Nat.mul_one] at h
        exact Nat.le_trans (Nat.mul_le_mul_right p h) rt
      have fit : d*p ≤ X := by
        have hd := Nat.mul_le_mul_left d hx
        simp only [Nat.mul_one] at hd
        exact Nat.le_trans (Nat.mul_le_mul_right p hd) rs
      simp [bounds, fit, ih ho rt, ih ho rs]

theorem reference {xs cap d X} (ord : ordered cap xs)
    (room : d * hits xs ≤ X) :
    0 ≤ (bounds xs d X).1 ∧ (bounds xs d X).2 ≤ 2 := by
  induction xs generalizing cap d with
  | nil => simp [bounds]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp, _, ho⟩ := ord
    cases b <;> simp only [hits] at room
    · have hh := ih ho room
      by_cases fit : d*p ≤ X <;> simp [bounds, fit] <;> omega
    · have rt : d*p * hits xs ≤ X := by simpa [Nat.mul_assoc] using room
      have rs : d * hits xs * p ≤ X := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using room
      have fit : d*p ≤ X := by
        have h := Nat.mul_le_mul_left (d*p) (show 1 ≤ hits xs from positive_hits ho)
        simpa only [Nat.mul_one] using Nat.le_trans h rt
      have hs := reserve ho rs
      have ht := ih ho rt
      simp [bounds, fit, hs] <;> omega

#print axioms universal
#print axioms reserve
#print axioms reference
end Erdos708.HalfDivisorSieve
