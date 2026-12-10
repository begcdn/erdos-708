module

public import OversizedPartner

@[expose] public section

namespace Erdos708.Saturation
open Finset OversizedPartner HalfSample

/-- Equality of feasible primal and dual objective values forces every strictly
saturated target site to have primal coefficient one. -/
theorem saturation_count (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ)
    (d y : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (box : ∀ k < X, 0 ≤ y k ∧ y k ≤ 1)
    (feasible : ∀ p ∈ P, d p ≤ ∑ k ∈ range X, y k * (s+k+1).factorization p)
    (equal : ∑ k ∈ range X, y k =
      (∑ p ∈ P, z p*d p) - ∑ k ∈ range X, hinge 1 (price P z (s+k+1))) :
    ((saturated P z s X).card:ℝ) ≤ ∑ k ∈ range X, y k := by
  let w := fun k => price P z (s+k+1)
  have weak : (∑ p ∈ P, z p*d p) ≤ ∑ k ∈ range X, y k*w k := by
    calc
      _ ≤ ∑ p ∈ P, z p*(∑ k ∈ range X, y k*(s+k+1).factorization p) :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (feasible p hp) (hz p hp)
      _ = _ := by
        simp only [mul_sum,w,price]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro p _
        ring
  let slack := fun k => y k + hinge 1 (w k) - y k*w k
  have nonneg (k : ℕ) (hk : k < X) : 0 ≤ slack k := by
    obtain ⟨pos,cap⟩ := box k hk
    by_cases gt : 1 ≤ w k
    · simp only [slack,hinge,max_eq_left (sub_nonneg.mpr gt)]
      nlinarith [mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr gt)]
    · simp only [slack,hinge,max_eq_right (sub_nonpos.mpr (le_of_not_ge gt))]
      nlinarith [mul_nonneg pos (sub_nonneg.mpr (le_of_not_ge gt))]
  have zero : ∑ k ∈ range X, slack k ≤ 0 := by
    simp only [slack,sum_sub_distrib,sum_add_distrib]
    change (∑ k ∈ range X, y k) = _ - ∑ k ∈ range X, hinge 1 (w k) at equal
    linarith
  have forced (k : ℕ) (hk : k ∈ saturated P z s X) : y k = 1 := by
    obtain ⟨mem,gt⟩ := mem_filter.mp hk
    have sk := single_le_sum (f:=slack) (fun k h => nonneg k (mem_range.mp h)) mem
    change 1 < w k at gt
    have cap := (box k (mem_range.mp mem)).2
    by_contra ne
    have lt := lt_of_le_of_ne cap ne
    have loss := mul_pos (sub_pos.mpr lt) (sub_pos.mpr gt)
    have neg := sk.trans zero
    simp only [slack,hinge,max_eq_left (sub_nonneg.mpr gt.le)] at neg
    nlinarith
  calc
    _ = ∑ k ∈ saturated P z s X, y k := by
      rw [sum_congr rfl forced]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun k h _ => (box k (mem_range.mp h)).1)

theorem multiples_saturated (P : Finset ℕ) (z : ℕ → ℝ) (s X d : ℕ)
    (hz : ∀ p ∈ P, 0 ≤ z p) (hd : 0 < d) (heavy : 1 < price P z d) :
    X/d ≤ (saturated P z s X).card := by
  have sub : (range X).filter (fun k => d ∣ s+k+1) ⊆ saturated P z s X := by
    intro k hk
    obtain ⟨h,div⟩ := mem_filter.mp hk
    have v := (Nat.factorization_le_iff_dvd hd.ne' (by omega : s+k+1 ≠ 0)).mpr div
    refine mem_filter.mpr ⟨h,heavy.trans_le ?_⟩
    exact sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (by exact_mod_cast v p) (hz p hp))
  have shift := (SparsePairTransfer.mult_shift d s X).1
  rw [←mult_count] at shift
  change _ - DivisorIntervalTransfer.block (fun x => if d ∣ x then 1 else 0) 0 X ≥ 0 at shift
  rw [DivisorIntervalTransfer.initial_block] at shift
  have hs : (X/d:ℕ) ≤ ((range X).filter (fun k => d ∣ s+k+1)).card := by
    apply (Nat.cast_le (α:=ℝ)).mp
    linarith
  exact hs.trans (card_le_card sub)

theorem power_test (P : Finset ℕ) (z : ℕ → ℝ) (s X p j a F : ℕ)
    (hz : ∀ t ∈ P, 0 ≤ z t) (pp : Nat.Prime p) (pin : p ∈ P)
    (rows : (saturated P z s X).card < X/F)
    (heavy : 1 < (a:ℝ) * min 1 (z p*j)) : F < (p^j)^a := by
  have pos := pow_pos (pow_pos pp.pos j) a
  have wz : 1 < price P z ((p^j)^a) := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (z p*j)) (Nat.cast_nonneg a)
    have idn : price P z ((p^j)^a) = z p * (j*a) := by
      simp [price,←pow_mul,pp.factorization_pow,Finsupp.single_apply,mul_ite,pin]
    rw [idn]
    linarith
  have hits := multiples_saturated P z s X _ hz pos wz
  by_contra! small
  exact rows.not_ge ((Nat.div_le_div_left small pos).trans hits)

/-- The total original price of saturated sites equals their cardinality plus
the dual penalty. This quantity bounds the sum of exact pivot-row charges. -/
theorem saturated_price (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) :
    ∑ k ∈ saturated P z s X, price P z (s+k+1) =
      (saturated P z s X).card + ∑ k ∈ range X, hinge 1 (price P z (s+k+1)) := by
  let S := saturated P z s X
  let w := fun k => price P z (s+k+1)
  have penalty : (∑ k ∈ S, hinge 1 (w k)) = ∑ k ∈ range X, hinge 1 (w k) := by
    apply sum_subset (filter_subset ..)
    intro k hk miss
    have le : w k ≤ 1 := le_of_not_gt fun h => miss (mem_filter.mpr ⟨hk,h⟩)
    simp [hinge,sub_nonpos.mpr le]
  change (∑ k ∈ S, w k) = _ + _
  calc
    _ = ∑ k ∈ S, (1+hinge 1 (w k)) := by
      apply sum_congr rfl
      intro k hk
      have gt : 1 < w k := (mem_filter.mp hk).2
      simp [hinge,sub_nonneg.mpr gt.le]
    _ = _ := by simp [sum_add_distrib,penalty,S,w]

#print axioms saturated_price
#print axioms saturation_count
#print axioms power_test
end Erdos708.Saturation
