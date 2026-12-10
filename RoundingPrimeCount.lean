module

public import WitnessRank
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace Erdos708.RoundingPrimeCount
open Finset WitnessRank

/-- There are o(m) prime rows up through 4m. This follows from the elementary
upper bound for the sum of their logarithms. -/
theorem small_prime_rows (δ : ℝ) (hd : 0 < δ) : ∃ M : ℕ, ∀ m ≥ M,
    ((primesTo (4*m)).card:ℝ) ≤ δ*m := by
  let c := 8*Real.log 4/δ
  let N := ⌈Real.exp c⌉₊
  let M := ⌈2*(N+1:ℝ)/δ⌉₊
  have lc := Real.log_pos (by norm_num : (1:ℝ)<4)
  have pos : 0 < c := by dsimp [c]; positivity
  have eqn : δ*c = 8*Real.log 4 := by dsimp [c]; field_simp
  refine ⟨M,fun m hm => ?_⟩
  let P := primesTo (4*m)
  let S := P.filter (· ≤ N)
  let B := P \ S
  have ss : S ⊆ range (N+1) := fun _ h => mem_range.mpr (by have := (mem_filter.mp h).2; omega)
  have few : (S.card:ℝ) ≤ N+1 := by exact_mod_cast (card_le_card ss).trans_eq (card_range _)
  have big (p) (hp : p ∈ B) : c ≤ Real.log p := by
    have h := mem_sdiff.mp hp
    have gt : N < p := lt_of_not_ge fun le => h.2 (mem_filter.mpr ⟨h.1,le⟩)
    have re : Real.exp c ≤ (p:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast gt.le)
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < p by omega))).mpr re
  have idn : ∑ p ∈ P, Real.log p = Chebyshev.theta (4*m:ℕ) := by
    simp only [Chebyshev.theta,Nat.floor_natCast]
    rfl
  have large : B.card*c ≤ Real.log 4*(4*m:ℕ) := by
    calc
      _ = ∑ _p ∈ B, c := by simp
      _ ≤ ∑ p ∈ B, Real.log p := sum_le_sum big
      _ ≤ ∑ p ∈ P, Real.log p := sum_le_sum_of_subset_of_nonneg sdiff_subset (by
        intro p hp _
        have pp : Nat.Prime p := (mem_filter.mp hp).2
        exact Real.log_nonneg (by exact_mod_cast pp.one_le))
      _ ≤ _ := idn.le.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  have bbound : 2*(B.card:ℝ) ≤ δ*m := by
    push_cast at large
    apply le_of_mul_le_mul_right (a:=c) _ pos
    linarith only [large,congrArg (fun t : ℝ => t*m) eqn]
  have sbound : 2*(S.card:ℝ) ≤ δ*m := by
    have lo := (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (by exact_mod_cast hm : (M:ℝ) ≤ m) :
      2*(N+1:ℝ)/δ ≤ m)
    linarith
  have partition : (B.card:ℝ)+S.card=P.card := by exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (· ≤ N) P)
  change (P.card:ℝ) ≤ δ*m
  linarith

#print axioms small_prime_rows
end Erdos708.RoundingPrimeCount
