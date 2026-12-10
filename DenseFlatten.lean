module

public import DenseWeakPrices
public import DensePowerTail

@[expose] public section

namespace Erdos708.DenseFlatten
open Finset DenseVariance DenseWeakPrices DensePowerTail DivisorIntervalTransfer SparsePairTransfer OversizedPartner HalfSample
noncomputable section

theorem large_hits (P : Finset ℕ) (X n : ℕ) (hn : 0<n) (le : n ≤ X)
    (large : ∀ p ∈ P, Nat.Prime p ∧ X < p^2) : (P.filter (· ∣ n)).card ≤ 1 := by
  apply card_le_one.mpr
  intro p pm q qm
  obtain ⟨ip,dp⟩ := mem_filter.mp pm
  obtain ⟨iq,dq⟩ := mem_filter.mp qm
  by_contra ne
  have cp := (Nat.coprime_primes (large p ip).1 (large q iq).1).mpr ne
  have prod := (Nat.le_of_dvd hn (cp.mul_dvd_of_dvd_of_dvd dp dq)).trans le
  rcases le_total p q with h | h
  · nlinarith only [Nat.mul_le_mul_left p h,prod,(large p ip).2]
  · nlinarith only [Nat.mul_le_mul_right q h,prod,(large q iq).2]

theorem large_price (P : Finset ℕ) (z : ℕ → ℝ) (X n : ℕ) (b : ℝ)
    (hn : 0<n) (le : n ≤ X) (bn : 0 ≤ b) (hz : ∀ p ∈ P, z p ≤ b)
    (large : ∀ p ∈ P, Nat.Prime p ∧ X < p^2) : distinctPrice P z n ≤ b := by
  have cnt : (((P.filter (· ∣ n)).card):ℝ) ≤ 1 := by exact_mod_cast large_hits P X n hn le large
  calc
    _ = ∑ p ∈ P.filter (· ∣ n), z p := by simp [distinctPrice,mult,sum_filter,mul_ite]
    _ ≤ ∑ _p ∈ P.filter (· ∣ n), b := sum_le_sum fun p h => hz p (mem_filter.mp h).1
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right cnt bn

theorem large_mass (P : Finset ℕ) (X : ℕ) (xp : 0 < X)
    (large : ∀ p ∈ P, Nat.Prime p ∧ X < p^2 ∧ p ≤ X) : reciprocal P ≤ 2 := by
  have term (p) (pm : p ∈ P) : (X:ℝ)*(1/p) ≤ 2*block (mult p) 0 X := by
    change _ ≤ 2*block (fun x => if p ∣ x then (1:ℝ) else 0) 0 X
    rw [initial_block,mul_one,mul_one_div]
    have pp := (large p pm).1.pos
    have div : 1 ≤ X/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa using (large p pm).2.2)
    have ub := (Nat.lt_mul_div_succ X pp).le
    apply (div_le_iff₀ (by exact_mod_cast pp)).mpr
    exact_mod_cast (show X ≤ 2*(X/p)*p by nlinarith only [ub,Nat.mul_le_mul_left p div])
  have cnt : ∑ p ∈ P, block (mult p) 0 X ≤ X := by
    simp only [block]; rw [sum_comm]
    calc
      _ ≤ ∑ _k ∈ range X, (1:ℝ) := sum_le_sum (fun k hk => by
        have h := large_price P (fun _ => 1) X (0+k+1) 1 (by omega) (by have := mem_range.mp hk; omega)
          zero_le_one (by simp) (fun p h => ⟨(large p h).1,(large p h).2.1⟩)
        simpa only [distinctPrice,one_mul] using h)
      _ = _ := by simp
  have h := sum_le_sum term
  simp only [←mul_sum] at h
  change X*reciprocal P ≤ _ at h
  apply le_of_mul_le_mul_left (a:=(X:ℝ)) _ (by exact_mod_cast xp)
  linarith only [h,cnt]

/-- Replace every weak valuation by the mean of the first copies up through
the square root. On the reference the omitted copies cost at most 2bX. -/
theorem weak_reference (P : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (b : ℝ) (bn : 0 ≤ b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ X) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ b) :
    let Q := P.filter (fun p => p^2 ≤ X)
    block (fun n => price P z n - distinctPrice Q z n) 0 X ≤ 2*b*X := by
  classical
  let Q := P.filter (fun p => p^2 ≤ X)
  let B := P \ Q
  have split (n) : distinctPrice B z n + distinctPrice Q z n = distinctPrice P z n :=
    sum_sdiff (filter_subset ..)
  have bnprice (n) (hn : 0<n) (le : n ≤ X) : distinctPrice B z n ≤ b :=
    large_price B z X n b hn le bn (fun p h => (hz p (mem_sdiff.mp h).1).2) (by
      intro p h
      have pm := (mem_sdiff.mp h).1
      exact ⟨(hp p pm).1,lt_of_not_ge fun hq => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨pm,hq⟩)⟩)
  let rest := fun p n : ℕ => ((n.factorization p - 1:ℕ):ℝ)
  have entry (p n) (pm : p ∈ P) (hn : 0 < n) :
      z p*n.factorization p-z p*mult p n = z p*rest p n := by
    unfold mult rest
    split_ifs with h
    · rw [Nat.cast_sub (((hp p pm).1.dvd_iff_one_le_factorization hn.ne').mp h)]; push_cast; ring
    · have zero : n.factorization p = 0 := by have := mt ((hp p pm).1.dvd_iff_one_le_factorization hn.ne').mpr h; omega
      simp [zero]
  have price_rest (n) (hn : 0<n) : price P z n-distinctPrice P z n = ∑ p ∈ P, z p*rest p n := by
    simp only [price,distinctPrice,←sum_sub_distrib]
    exact sum_congr rfl (fun p pm => entry p n pm hn)
  have repeatsum := repeats P X 1 (by decide) (fun p h => ⟨(hp p h).1,(hp p h).1.one_lt,(hp p h).2⟩)
  have raw : block (fun n => ∑ p ∈ P, z p*rest p n) 0 X ≤ b*X := by
    simp only [block]; rw [sum_comm]
    have bound := sum_le_sum (s:=P) (fun p pm => mul_le_mul_of_nonneg_right (hz p pm).2
      (show 0 ≤ block (rest p) 0 X from sum_nonneg fun k _ => Nat.cast_nonneg _))
    rw [←mul_sum] at bound
    have final := bound.trans (mul_le_mul_of_nonneg_left (by simpa [rest] using repeatsum : ∑ p ∈ P, block (rest p) 0 X ≤ X) bn)
    simpa only [block,mul_sum] using final
  change block (fun n => price P z n-distinctPrice Q z n) 0 X ≤ _
  have h := sum_le_sum (s:=range X) (fun k hk => (show price P z (0+k+1)-distinctPrice Q z (0+k+1) ≤
      (∑ p ∈ P, z p*rest p (0+k+1))+b by
    linarith only [price_rest (0+k+1) (by omega),split (0+k+1),
      bnprice (0+k+1) (by omega) (by have := mem_range.mp hk; omega)]))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at h
  unfold block at raw ⊢; linarith only [raw,h]

#print axioms weak_reference
#print axioms large_mass
end
end Erdos708.DenseFlatten
