module

public import SparsePairTransfer
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

namespace Erdos708.SmoothBandSieve
open Finset

/-- Even inclusion-exclusion through degree 2k for n actual hits. -/
def upper (n k : ℕ) : ℤ :=
  ∑ i ∈ range (2*k+1), (-1)^i*(n.choose i : ℤ)

def emptyHit (n : ℕ) : ℤ := if n=0 then 1 else 0

theorem band_bounds (n k : ℕ) :
    0 ≤ emptyHit n ∧ emptyHit n ≤ upper n k ∧
      upper n k - emptyHit n ≤ (n.choose (2*k+1) : ℤ) := by
  cases n with
  | zero =>
    have eqn : upper 0 k = 1 := by
      unfold upper
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
      · simp
    simp [eqn, emptyHit]
  | succ n =>
    have h := Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=2*k)
    rw [pow_mul] at h
    simp only [neg_one_sq, one_pow, one_mul] at h
    rw [upper,h,emptyHit,if_neg (Nat.succ_ne_zero _),Nat.choose_succ_succ]
    push_cast
    simp only [sub_zero]
    exact ⟨trivial, by positivity, by omega⟩

/-- Each pair specifies the hit count and the half-degree in one band. -/
def widths : List (ℕ × ℕ) → ℤ × ℤ
  | [] => (1,0)
  | (n,k)::bs =>
    let (u,e) := widths bs
    (upper n k*u, (n.choose (2*k+1):ℤ)*u+upper n k*e)

theorem sandwich (bs : List (ℕ × ℕ)) :
    let a := (bs.map (fun b => emptyHit b.1)).prod
    0 ≤ a ∧ a ≤ (widths bs).1 ∧ (widths bs).1 - (widths bs).2 ≤ a := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨n,k⟩ := b
    obtain ⟨ha,hu,he⟩ := ih
    obtain ⟨hp,hq,hr⟩ := band_bounds n k
    simp only [List.map_cons,List.prod_cons,widths]
    constructor
    · exact mul_nonneg hp ha
    constructor
    · exact mul_le_mul hq hu ha (hp.trans hq)
    · have h₁ := mul_le_mul_of_nonneg_right hr (ha.trans hu)
      have h₂ := mul_le_mul_of_nonneg_left he hp
      have h₃ := mul_le_mul_of_nonneg_right hq (show 0 ≤ (widths bs).2 by omega)
      linarith

/-- Count possible contributions of a fixed squarefree monomial in the
upper product and its sum of corrections. Each pair gives the number of
selected primes and the truncation degree in a band. -/
def multiplicities : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1,0)
  | (n,h)::bs =>
    let (u,e) := multiplicities bs
    ((if n≤h then u else 0),
      (if n=h+1 then u else 0) + (if n≤h then e else 0))

theorem unique_contribution (bs : List (ℕ × ℕ)) :
    (multiplicities bs).1 + (multiplicities bs).2 ≤ 1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨n,h⟩ := b
    simp only [multiplicities]
    split_ifs <;> omega

open DivisorIntervalTransfer SparsePairTransfer

/-- Uniform floor error on an exact smooth-part class s. The moment model
on that class uses 1/(s*d), even when d and s share a prime. -/
theorem class_floor (D : Finset ℕ) (c : ℕ → ℝ) (s shift H : ℕ) (hs : 0<s)
    (hd : ∀ d ∈ D, 0<d) (hc : ∀ d ∈ D, |c d| ≤ 1) :
    |block (fun n => ∑ d ∈ D, c d * mult (s*d) n) shift H -
      ∑ d ∈ D, c d * ((H:ℝ)/(s*d:ℕ))| ≤ D.card := by
  have expand : block (fun n => ∑ d ∈ D, c d * mult (s*d) n) shift H =
      ∑ d ∈ D, c d * block (mult (s*d)) shift H := by
    unfold block
    rw [sum_comm]
    simp only [mul_sum]
  rw [expand, ←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ D, (1:ℝ) := by
      apply sum_le_sum
      intro d dm
      rw [←mul_sub,abs_mul]
      simpa using mul_le_mul (hc d dm) (mult_mean (s*d) shift H (Nat.mul_pos hs (hd d dm)))
        (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    _ = _ := by simp

#print axioms unique_contribution
#print axioms class_floor
#print axioms sandwich
end Erdos708.SmoothBandSieve
