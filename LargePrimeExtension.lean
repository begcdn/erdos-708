module

public import PrimeAugmentation

@[expose] public section

namespace Erdos708.LargePrimeExtension
open Finset PrimeAugmentation

/-- Add back a family B by deferring one sufficiently large prime per input.
The selected set grows by at most two sites per new input. -/
theorem extend (G B S : Finset ℕ) (q : ℕ → ℕ) (s X : ℕ)
    (sources : B ⊆ range X) (sites : S ⊆ range X)
    (cover : ∀ p, Nat.Prime p → ∑ k ∈ G, (k+1).factorization p ≤
      ∑ k ∈ S, (s+k+1).factorization p)
    (choice : ∀ k ∈ B, Nat.Prime (q k) ∧ q k ∣ k+1 ∧ S.card+B.card ≤ q k)
    (absent : ∀ k ∈ B, ∀ i ∈ G, (i+1).factorization (q k) = 0) :
    ∃ T ⊆ range X, T.card ≤ S.card+2*B.card ∧ ∀ p, Nat.Prime p →
      ∑ k ∈ G ∪ B, (k+1).factorization p ≤ ∑ k ∈ T, (s+k+1).factorization p := by
  classical
  let c := fun k => (k+1)/(q k)
  have split (k) (hk : k ∈ B) : q k*c k = k+1 := Nat.mul_div_cancel' (choice k hk).2.1
  have cpos (k) (hk : k ∈ B) : 0 < c k := by
    by_contra! zero; have eqn := split k hk; rw [show c k=0 by omega,mul_zero] at eqn; omega
  obtain ⟨f,inj,fresh⟩ := cofactor_sites B S c s X cpos (by
    intro k hk
    exact (Nat.mul_le_mul_right _ (choice k hk).2.2).trans ((split k hk).le.trans (mem_range.mp (sources hk))))
  let F := B.image f
  let S₀ := S ∪ F
  let P := B.image q
  let assigned := fun p => B.filter (fun k => q k ≠ p)
  have dis : Disjoint S F := disjoint_left.mpr (by
    intro j hj hf
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hf
    exact (fresh k hk).2.2 hj)
  have inside : S₀ ⊆ range X := union_subset sites (by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (fresh k hk).1)
  have from_c (p k : ℕ) (hk : k ∈ B) (ne : q k ≠ p) :
      (k+1).factorization p ≤ (s+f k+1).factorization p := by
    have eqn := congrArg (fun n : ℕ => n.factorization p) (split k hk)
    rw [Nat.factorization_mul (choice k hk).1.ne_zero (cpos k hk).ne',
      Finsupp.add_apply,(choice k hk).1.factorization,Finsupp.single_eq_of_ne ne.symm,zero_add] at eqn
    rw [←eqn]
    exact (Nat.factorization_le_iff_dvd (cpos k hk).ne' (by omega)).mpr (fresh k hk).2.1 p
  obtain ⟨T,ts,keep,cost,pay⟩ := repair_family B S₀ P assigned (fun _ => f) s X sources inside
    (by intro p hp; obtain ⟨k,hk,rfl⟩ := mem_image.mp hp; exact (choice k hk).1)
    (by intro p _ k hk; exact mem_union_right _ (mem_image_of_mem f (mem_filter.mp hk).1))
    (fun p _ => inj.mono (filter_subset ..))
    (fun p _ k hk => from_c p k (mem_filter.mp hk).1 (mem_filter.mp hk).2)
  have fibers (p) : B \ assigned p = B.filter (fun k => q k=p) := by
    ext k; simp [assigned]; tauto
  have count : ∑ p ∈ P, (B \ assigned p).card = B.card := by
    simp_rw [fibers]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_true_of_mem fun k hk => mem_image_of_mem q hk
  have bound : S₀.card ≤ S.card+B.card := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  refine ⟨T,ts,by rw [count] at cost; omega,?_⟩
  intro p pp
  have both : ∑ k ∈ G ∪ B, (k+1).factorization p ≤
      (∑ k ∈ G, (k+1).factorization p) + ∑ k ∈ B, (k+1).factorization p :=
    Nat.le.intro (Finset.sum_union_inter (s₁:=G) (s₂:=B) (f:=fun k => (k+1).factorization p))
  by_cases hm : p ∈ P
  · obtain ⟨k,hk,eq⟩ := mem_image.mp hm
    have zero := sum_eq_zero (s:=G) (fun i hi => eq ▸ absent k hk i hi)
    rw [zero,zero_add] at both
    exact both.trans (pay p hm)
  · have all (k) (hk : k ∈ B) : q k ≠ p := fun eq => hm (eq ▸ mem_image_of_mem q hk)
    have covered : (∑ k ∈ B, (k+1).factorization p) ≤ ∑ j ∈ F, (s+j+1).factorization p := by
      rw [sum_image inj]
      exact sum_le_sum fun k hk => from_c p k hk (all k hk)
    have h := add_le_add (cover p pp) covered
    rw [←sum_union dis] at h
    exact (both.trans h).trans (sum_le_sum_of_subset keep)

#print axioms extend
end Erdos708.LargePrimeExtension
