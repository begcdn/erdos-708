module

public import BandSource
public import DenseComparison

@[expose] public section

namespace Erdos708.SparseDualPrice
open Finset OversizedPartner DenseVariance SparsePairTransfer DivisorIntervalTransfer HalfSample
noncomputable section

/-- Either the whole reference hinge is already paid or the mean of all
prime prices is at most ten, independently of X and the shift. -/
theorem mean_or_paid (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (xp : 0<X)
    (pp : ∀ p ∈ P,Nat.Prime p ∧ p≤X) (hz : ∀ p ∈ P,0≤z p ∧ z p≤1) :
    mean P z≤10 ∨ block (fun n => hinge 2 (price P z n)) 0 X ≤
      block (fun n => hinge 1 (price P z n)) s X := by
  let Q := P.filter fun p => p^2≤X
  have sub : Q⊆P := filter_subset ..
  by_cases high : 8≤mean Q z
  · right
    apply DenseWeakPrices.large_mean P Q z s X sub (fun p pm => (pp p pm).1) hz _ high
    have inside : Q⊆Icc 1 (Nat.sqrt X) := fun p pm => mem_Icc.mpr
      ⟨(pp p (sub pm)).1.pos,Nat.le_sqrt'.mpr (mem_filter.mp pm).2⟩
    have count : Q.card≤Nat.sqrt X := by simpa using card_le_card inside
    exact (Nat.pow_le_pow_left count 2).trans (by simpa [sq] using Nat.sqrt_le X)
  · left
    let R := P \ Q
    have mass := DenseFlatten.large_mass R X xp (by
      intro p pm
      obtain ⟨mem,miss⟩ := mem_sdiff.mp pm
      exact ⟨(pp p mem).1,lt_of_not_ge (fun h => miss (mem_filter.mpr ⟨mem,h⟩)),(pp p mem).2⟩)
    have rem : mean R z≤reciprocal R := by
      apply sum_le_sum
      intro p pm
      simpa using mul_le_mul_of_nonneg_right (hz p (mem_sdiff.mp pm).1).2 (by positivity : 0≤(1:ℝ)/p)
    have split := sum_sdiff (f:=fun p => z p*(1/(p:ℝ))) sub
    change mean R z+mean Q z=mean P z at split
    linarith

/-- For an attaining dual price, saturation costs no more than the total
source price. The mean bound then gives the scale mL on the sparse range. -/
theorem saturated (P A : Finset ℕ) (z y : ℕ → ℝ) (s X : ℕ) (L : ℝ)
    (sub : A⊆range X) (ne : A.Nonempty) (prime : ∀ p ∈ P,Nat.Prime p)
    (hz : ∀ p ∈ P,0≤z p ∧ z p≤1) (lp : 1≤L) (scale : (A.card:ℝ)*Real.exp L=X)
    (mu : mean P z≤10) (box : ∀ k<X,0≤y k ∧ y k≤1)
    (feasible : ∀ p ∈ P, (∑ k ∈ A, ((k+1).factorization p:ℝ)) ≤
      ∑ k ∈ range X, y k*(s+k+1).factorization p)
    (equal : ∑ k ∈ range X, y k = (∑ k ∈ A,price P z (k+1)) -
      ∑ k ∈ range X,hinge 1 (price P z (s+k+1))) :
    ((OversizedPartner.saturated P z s X).card:ℝ)≤84*L*A.card ∧
      ∑ k ∈ OversizedPartner.saturated P z s X,price P z (s+k+1)≤84*L*A.card := by
  have mp : 0<(A.card:ℝ) := by exact_mod_cast ne.card_pos
  have logeq : Real.log ((X:ℝ)/A.card)=L := by rw [←scale,mul_div_cancel_left₀ _ mp.ne',Real.log_exp]
  have bound := SparsePriceMoment.subset_price P A z X prime hz sub ne
  rw [logeq] at bound
  have swap : (∑ k ∈ A,price P z (k+1)) = ∑ p ∈ P,z p*(∑ k ∈ A,((k+1).factorization p:ℝ)) := by
    simp only [price,mul_sum]; rw [sum_comm]
  have count := Saturation.saturation_count P z s X _ y (fun p pm => (hz p pm).1) box feasible (swap ▸ equal)
  have paid := Saturation.saturated_price P z s X
  have input : (∑ k ∈ A,price P z (k+1)) ≤ 84*L*A.card := by
    nlinarith only [bound,mul_le_mul_of_nonneg_left mu mp.le,mul_le_mul_of_nonneg_left lp mp.le]
  have penalty : 0≤∑ k ∈ range X,hinge 1 (price P z (s+k+1)) := sum_nonneg fun _ _ => le_max_right ..
  constructor <;> linarith only [count,paid,equal,input,penalty]

#print axioms mean_or_paid
#print axioms saturated
end
end Erdos708.SparseDualPrice
