module

public import DenseComparison
public import IntegralCover

@[expose] public section

namespace Erdos708.DenseIntegralCover
open Finset OversizedPartner DivisorIntervalTransfer HalfSample WitnessRank CoverDuality DenseComparison
noncomputable section

/-- For every fixed bound K on interval length divided by input size, the
intended integral divisibility claim holds uniformly over all shifts. -/
theorem dense_integral (δ K : ℝ) (hd : 0 < δ) (hk : 0 < K) :
    ∃ M : ℕ, ∀ (A : Finset ℕ) (s X : ℕ), M ≤ A.card → A.Nonempty → A ⊆ range X →
      (X:ℝ) ≤ K*A.card →
      ∃ T ⊆ range X, (T.card:ℝ) ≤ (2+δ)*A.card ∧
        (∏ i ∈ A, (i+1)) ∣ ∏ k ∈ T, (s+k+1) := by
  classical
  let e := δ/(4*K)
  have ep : 0 < e := by dsimp [e]; positivity
  obtain ⟨C,cn,comparison⟩ := hinge_bound e ep
  obtain ⟨M,rows⟩ := RoundingPrimeCount.small_prime_rows e ep
  refine ⟨max M ⌈2*C/δ⌉₊,?_⟩
  intro A s X size ne sub density
  have card := (card_le_card sub).trans_eq (card_range _)
  have xp : 0 < X := ne.card_pos.trans_le card
  let P := primesTo X
  have pr (p) (h : p ∈ P) : Nat.Prime p ∧ p ≤ X := ⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).2⟩
  obtain ⟨y,hy,z,hz,feas,eqn⟩ := attaining_pair P A s X (fun p h => (pr p h).1) sub
  have hinge := comparison P z s X xp pr (fun p _ => ⟨hz.1 p,hz.2 p⟩)
  have sum_ref : (∑ k ∈ A, price P z (k+1)) ≤ 2*A.card + block (fun n => HalfSample.hinge 2 (price P z n)) 0 X := by
    have h := sum_le_sum (s:=A) (fun k _ => (show price P z (k+1) ≤ 2+HalfSample.hinge 2 (price P z (k+1)) by
      unfold HalfSample.hinge; linarith only [le_max_left (price P z (k+1)-2) 0]))
    have f := sum_le_sum_of_subset_of_nonneg (f:=fun k => HalfSample.hinge 2 (price P z (k+1))) sub (fun _ _ _ => le_max_right ..)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    simp only [block,Nat.zero_add]
    linarith only [h,f]
  obtain ⟨T,ts,bound,paid⟩ := FractionalRounding.round_up (range X) P (fun k p => ((s+k+1).factorization p:ℝ)) y
    (fun k _ => ⟨hy.1 k,hy.2 k⟩) (fun _ _ _ _ => Nat.cast_nonneg _)
  have count := rows X ((le_max_left ..).trans (size.trans card))
  have ps : P ⊆ primesTo (4*X) := fun p h => mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr p h).1.one_le,
    by have := (pr p h).2; omega⟩,(pr p h).1⟩
  have small : (P.card:ℝ) ≤ e*X := (Nat.cast_le.mpr (card_le_card ps)).trans count
  have overhead : 2*C ≤ δ*A.card := by
    have step := (Nat.le_ceil (2*C/δ)).trans (Nat.cast_le.mpr ((le_max_right ..).trans size))
    linarith only [(div_le_iff₀ hd).mp step]
  have idn : 4*e*K=δ := by dsimp [e]; field_simp
  refine ⟨T,ts,?_,IntegralCover.product_dvd A T s (fun p pp => ?_)⟩
  · change _ = _ - block (fun n => HalfSample.hinge 1 (price P z n)) s X at eqn
    linarith only [sum_ref,hinge,eqn,bound,small,overhead,mul_le_mul_of_nonneg_left density ep.le,
      congrArg (fun u : ℝ => u*A.card) idn]
  · by_cases pm : p ∈ P
    · exact_mod_cast (feas p pm).trans (paid p pm)
    · have zero (k) (h : k ∈ A) : (k+1).factorization p=0 := by
        apply Finsupp.notMem_support_iff.mp
        intro mem
        obtain ⟨_,div,_⟩ := Nat.mem_primeFactors.mp mem
        exact pm (mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.one_le,(Nat.le_of_dvd (Nat.succ_pos k) div).trans
          (mem_range.mp (sub h))⟩,pp⟩)
      rw [sum_eq_zero zero]; omega

#print axioms dense_integral
end
end Erdos708.DenseIntegralCover
