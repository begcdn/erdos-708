module

public import ComplexityTail
public import DenseFlatten
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace Erdos708.SparsePriceMoment
open Finset DenseFlatten DenseVariance OversizedPartner SparsePairTransfer DivisorIntervalTransfer
noncomputable section

def weight (P : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) := ∏ p ∈ P, (1+z p/2)^n.factorization p

private theorem strip (P : Finset ℕ) (z : ℕ → ℝ) (p j X : ℕ) (hp : Nat.Prime p) (fresh : p ∉ P) :
    (∑ n ∈ (Icc 1 X).filter (fun n => p^j ∣ n), weight P z n) =
      ∑ k ∈ Icc 1 (X/p^j), weight P z k := by
  let d := p^j
  have pos : 0 < d := pow_pos hp.pos _
  have eqn : (Icc 1 X).filter (fun n => p^j ∣ n) = (Icc 1 (X/d)).image (fun k => d*k) := by
    ext n
    constructor
    · intro h
      obtain ⟨h,div⟩ := mem_filter.mp h
      obtain ⟨k,eq⟩ := div
      refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le pos).mpr ?_⟩,eq.symm⟩
      · by_contra! zero; simp [show k=0 by omega] at eq; have := (mem_Icc.mp h).1; omega
      · change n = d*k at eq; rw [Nat.mul_comm k d,←eq]; exact (mem_Icc.mp h).2
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pos (mem_Icc.mp hk).1,
        by simpa [Nat.mul_comm d k] using (Nat.le_div_iff_mul_le pos).mp (mem_Icc.mp hk).2⟩,dvd_mul_right ..⟩
  rw [eqn,sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left pos h)]
  apply sum_congr rfl; intro k hk
  apply prod_congr rfl; intro q hq
  have ne : q ≠ p := fun e => fresh (e ▸ hq)
  have kn : k ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hk).1
  rw [Nat.factorization_mul pos.ne' kn,Finsupp.add_apply]
  simp [d,hp.factorization_pow,Finsupp.single_eq_of_ne ne]

private theorem expansion (a : ℝ) (p n X : ℕ) (hp : Nat.Prime p) (nz : n ≠ 0) (le : n ≤ X) :
    a^n.factorization p = 1+(a-1)*∑ j ∈ range X, if p^(j+1) ∣ n then a^j else 0 := by
  have fit := Nat.factorization_le_of_le_pow (p:=p) (le.trans (Nat.lt_pow_self hp.one_lt).le)
  have eqn : (range X).filter (fun j => p^(j+1) ∣ n) = range (n.factorization p) := by
    ext j; simp only [mem_filter,mem_range,hp.pow_dvd_iff_le_factorization nz]; omega
  rw [←sum_filter,eqn]
  linarith only [geom_sum_mul a (n.factorization p)]

theorem moment (P : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) :
    ∑ n ∈ Icc 1 X, weight P z n ≤ X*Real.exp (2*mean P z) := by
  classical
  induction P using Finset.induction_on generalizing X with
  | empty => simp [weight,mean]
  | @insert p P fresh ih =>
    have pp := hp p (mem_insert_self ..)
    have cap := hz p (mem_insert_self ..)
    have step (x : ℕ) := ih x (fun q h => hp q (mem_insert_of_mem h)) (fun q h => hz q (mem_insert_of_mem h))
    let a := 1+z p/2
    let C := Real.exp (2*mean P z)
    have cp : 0 ≤ C := (Real.exp_pos _).le
    have an : 0 ≤ a-1 := by dsimp [a]; linarith
    have ap : 0 < a := by linarith
    have pr : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    have pos : (0:ℝ) < p := by linarith
    have gap : 0 < (p:ℝ)-a := by dsimp [a]; linarith
    have ident (n) (hn : n ∈ Icc 1 X) : weight (insert p P) z n =
        weight P z n+(a-1)*∑ j ∈ range X, if p^(j+1) ∣ n then a^j*weight P z n else 0 := by
      rw [weight,prod_insert fresh]
      change a^n.factorization p * weight P z n = _
      rw [expansion a p n X pp (by have := (mem_Icc.mp hn).1; omega) (mem_Icc.mp hn).2]
      simp [add_mul,mul_assoc,sum_mul,ite_mul]
    have row (j : ℕ) : (∑ n ∈ Icc 1 X, if p^(j+1) ∣ n then a^j*weight P z n else 0) ≤
        (a/(p:ℝ))^j*((X:ℝ)/p*C) := by
      rw [←sum_filter,←mul_sum,strip P z p (j+1) X pp fresh]
      have est := (step (X/p^(j+1))).trans (mul_le_mul_of_nonneg_right (Nat.cast_div_le ..) cp)
      apply (mul_le_mul_of_nonneg_left est (pow_nonneg ap.le j)).trans_eq
      dsimp [C]; push_cast; rw [div_pow,pow_succ]; field_simp
    have total := sum_le_sum (s:=range X) (fun j _ => row j)
    rw [←sum_mul] at total
    let r := a/(p:ℝ)
    have rn : 0 ≤ r := by dsimp [r]; positivity
    have below : r < 1 := (div_lt_one pos).mpr (by linarith)
    have geo : (∑ j ∈ range X, r^j) ≤ 1/(1-r) := by
      apply (le_div_iff₀ (sub_pos.mpr below)).mpr
      linarith only [geom_sum_mul r X,pow_nonneg rn X]
    have chord : (a-1)/(p-a) ≤ 2*z p*(1/p) := by
      apply (div_le_iff₀ gap).mpr
      rw [mul_one_div,div_mul_eq_mul_div,le_div_iff₀ pos]
      have v := mul_le_mul_of_nonneg_left pr cap.1
      dsimp [a]; nlinarith only [v,mul_le_mul_of_nonneg_left cap.2 cap.1]
    have bound := total.trans (mul_le_mul_of_nonneg_right geo (by positivity : 0 ≤ (X:ℝ)/p*C))
    have expb := Real.add_one_le_exp (2*z p*(1/p))
    have h : (X:ℝ)*C+(a-1)*(1/(1-r)*(X/p*C)) = X*C*(1+(a-1)/(p-a)) := by
      dsimp [r]; field_simp
    rw [sum_congr rfl ident,sum_add_distrib,←mul_sum]
    conv_lhs => rhs; rhs; rw [sum_comm]
    apply (add_le_add (step X) (mul_le_mul_of_nonneg_left bound an)).trans
    rw [h,mean,sum_insert fresh,mul_add (2:ℝ),Real.exp_add]
    have e := mul_le_mul_of_nonneg_left (show 1+(a-1)/(p-a) ≤ Real.exp (2*z p*(1/p)) by linarith)
      (by positivity : 0 ≤ (X:ℝ)*C)
    simpa only [C,mean,mul_assoc,mul_comm,mul_left_comm] using e

private theorem dominated (P : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) :
    Real.exp (price P z n/4) ≤ weight P z n := by
  have lin : price P z n/4 = ∑ p ∈ P, (n.factorization p:ℝ)*(z p/4) := by
    simp only [price,sum_div]; apply sum_congr rfl; intro p _; ring
  rw [lin,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro p pm
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have pos : 0 < 1+z p/2 := by linarith [(hz p pm).1]
  rw [←Real.exp_log pos]; apply Real.exp_le_exp.mpr
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos pos)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ pos]
  nlinarith [(hz p pm).1,mul_le_mul_of_nonneg_left (hz p pm).2 (hz p pm).1]

theorem excess_tail (P : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (H : ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0≤z p ∧ z p≤1) :
    ∑ k ∈ range X, HalfSample.hinge H (price P z (k+1)) ≤
      4*X*Real.exp (2*mean P z-H/4) := by
  have point (k) : HalfSample.hinge H (price P z (k+1)) ≤
      4*(weight P z (k+1)/Real.exp (H/4)) := by
    have h := Real.add_one_le_exp (price P z (k+1)/4-H/4)
    rw [Real.exp_sub] at h
    have pay := div_le_div_of_nonneg_right (dominated P z (k+1) hz) (Real.exp_pos (H/4)).le
    apply max_le
    · linarith
    · have pos := (Real.exp_pos _).le.trans (dominated P z (k+1) hz)
      positivity
  have sum := sum_le_sum (fun k (_ : k∈range X) => point k)
  rw [←mul_sum,←sum_div] at sum
  have shift : ∑ k ∈ range X, weight P z (k+1) = ∑ n ∈ Icc 1 X, weight P z n := by
    apply sum_bij (fun k _ => k+1)
    · intro k km; exact mem_Icc.mpr ⟨by omega,mem_range.mp km⟩
    · intro _ _ _ _ eqn; omega
    · intro n nm
      obtain ⟨lo,hi⟩ := mem_Icc.mp nm
      exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
    · intro _ _; rfl
  rw [shift] at sum
  calc
    _ ≤ _ := sum
    _ ≤ 4*((X*Real.exp (2*mean P z))/Real.exp (H/4)) := by
      gcongr
      exact moment P z X hp hz
    _ = _ := by rw [Real.exp_sub]; ring

/-- Uniform price of a chosen subset in terms of its cardinality. In particular,
an exponentially small exceptional set has negligible price on the m scale. -/
theorem subset_price (P A : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (sub : A ⊆ range X) (ne : A.Nonempty) :
    ∑ k ∈ A, price P z (k+1) ≤ 4*A.card*(2*mean P z+Real.log ((X:ℝ)/A.card)) := by
  let m : ℝ := A.card
  let W := 2*mean P z
  let t := W+Real.log ((X:ℝ)/m)
  have mp : 0 < m := by dsimp [m]; exact_mod_cast ne.card_pos
  have xp : (0:ℝ) < X := by exact_mod_cast ne.card_pos.trans_le ((card_le_card sub).trans_eq (card_range _))
  have tp : Real.exp t = Real.exp W * (X/m) := by rw [Real.exp_add,Real.exp_log (div_pos xp mp)]
  have tangent (k) : price P z (k+1)/4 ≤ t-1+weight P z (k+1)/Real.exp t := by
    have h := Real.add_one_le_exp (price P z (k+1)/4-t)
    rw [Real.exp_sub] at h
    linarith only [h,div_le_div_of_nonneg_right (dominated P z (k+1) hz) (Real.exp_pos t).le]
  let I := A.image (·+1)
  have ins : I ⊆ Icc 1 X := by
    intro n h; obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨by omega,mem_range.mp (sub hk)⟩
  have charge : (∑ k ∈ A, weight P z (k+1)) ≤ X*Real.exp W := by
    have bound := (sum_le_sum_of_subset_of_nonneg (f:=weight P z) ins (by
      intro n _ _; exact prod_nonneg (fun p hp => pow_nonneg (by linarith [(hz p hp).1]) _))).trans (moment P z X hp hz)
    simpa only [I,sum_image (fun a _ b _ h => Nat.add_right_cancel h)] using bound
  have sum := sum_le_sum (fun k (_ : k ∈ A) => tangent k)
  simp only [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  have norm : X*Real.exp W /Real.exp t = m := by rw [tp]; field_simp
  have lim := (div_le_div_of_nonneg_right charge (Real.exp_pos t).le).trans_eq norm
  change _ ≤ 4*m*t
  change _ ≤ m*(t-1)+_ at sum
  linarith only [sum,lim]

theorem price_of_card_bound (P B : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (Y : ℝ) (hy : 1≤Y)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (sub : B ⊆ range X) (small : (B.card:ℝ) ≤ X/Y) :
    ∑ k ∈ B, price P z (k+1) ≤ 4*((X:ℝ)/Y)*(2*mean P z + Real.log Y + 1) := by
  have mn : 0 ≤ mean P z := sum_nonneg (fun p pm => mul_nonneg (hz p pm).1 (by positivity))
  have ly : 0 ≤ Real.log Y := Real.log_nonneg hy
  have yn : (0:ℝ)<Y := by linarith
  by_cases ne : B.Nonempty
  · have bn : 0 < (B.card:ℝ) := by exact_mod_cast ne.card_pos
    have xp : 0 < (X:ℝ) := by
      exact_mod_cast ne.card_pos.trans_le (show B.card ≤ X by simpa using card_le_card sub)
    let t := (X:ℝ)/Y/B.card
    have tp : 0 < t := by dsimp [t]; positivity
    have logeq : Real.log ((X:ℝ)/B.card) = Real.log Y + Real.log t := by
      rw [←Real.log_mul yn.ne' tp.ne']; congr 1; dsimp [t]; field_simp
    have idn : (B.card:ℝ)*t = X/Y := by dsimp [t]; field_simp
    have extra := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos tp) bn.le
    have main := mul_le_mul_of_nonneg_right small (show 0 ≤ 2*mean P z + Real.log Y by linarith)
    have h := subset_price P B z X hp hz sub ne
    rw [logeq] at h
    change (∑ k ∈ B, price P z (k+1)) ≤ _
    nlinarith only [extra,main,idn,h,bn.le]
  · have emp := not_nonempty_iff_eq_empty.mp ne
    change (∑ k ∈ B, price P z (k+1)) ≤ _
    rw [emp,sum_empty]; positivity

/-- Discarding every source with a repeated rough prime costs the full price
of those sites, including the valuations of all other primes. -/
theorem repeated_source_price (P Q : Finset ℕ) (z : ℕ → ℝ) (X Y : ℕ) (hy : 0 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (hq : ∀ p ∈ Q, Nat.Prime p ∧ Y < p ∧ p ≤ X) :
    let B := (range X).filter (fun k => ∃ p ∈ Q, 2 ≤ (k+1).factorization p)
    ∑ k ∈ B, price P z (k+1) ≤ 4*((X:ℝ)/Y)*(2*mean P z + Real.log Y + 1) := by
  classical
  let B := (range X).filter (fun k => ∃ p ∈ Q, 2 ≤ (k+1).factorization p)
  let r := fun p k : ℕ => (((k+1).factorization p-1:ℕ):ℝ)
  have rn (p k : ℕ) : 0 ≤ r p k := Nat.cast_nonneg _
  have small : (B.card:ℝ) ≤ (X:ℝ)/Y := by
    calc
      (B.card:ℝ) = ∑ _k ∈ B, (1:ℝ) := by simp
      _ ≤ ∑ k ∈ B, ∑ p ∈ Q, r p k := by
        apply sum_le_sum; intro k hk
        obtain ⟨p,pm,hits⟩ := (mem_filter.mp hk).2
        have one : (1:ℝ) ≤ r p k := by
          dsimp [r]; exact_mod_cast (show 1 ≤ (k+1).factorization p-1 by omega)
        exact one.trans (single_le_sum (fun q _ => rn q k) pm)
      _ ≤ ∑ k ∈ range X, ∑ p ∈ Q, r p k := sum_le_sum_of_subset_of_nonneg
        (filter_subset ..) (fun k _ _ => sum_nonneg (fun p _ => rn p k))
      _ ≤ _ := by rw [sum_comm]; simpa [r,block] using DensePowerTail.repeats Q X Y hy hq
  exact price_of_card_bound P B z X Y (by exact_mod_cast hy) hp hz (filter_subset ..) small

/-- Full source price lost by excluding integers with many distinct rough bases. -/
theorem pool_degree_price (P Q : Finset ℕ) (z : ℕ → ℝ) (X R : ℕ) (c Y : ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hc : 0≤c) (hy : 1≤Y)
    (scale : Y * Real.exp (c * reciprocal Q) ≤ (1+c)^R) :
    let B := (range X).filter (fun k => R < (Q ∩ (k+1).primeFactors).card)
    ∑ k ∈ B, price P z (k+1) ≤ 4*(X/Y)*(2*mean P z + Real.log Y + 1) := by
  let B := (range X).filter (fun k => R < (Q ∩ (k+1).primeFactors).card)
  apply price_of_card_bound P B z X Y hy hp hz (filter_subset ..)
  apply (le_div_iff₀ (by linarith : 0<Y)).mpr
  apply le_of_mul_le_mul_right _ (Real.exp_pos (c * reciprocal Q))
  have bound := ComplexityTail.pool_tail Q hq X R c hc
  change (B.card:ℝ) * _ ≤ _ at bound
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg B.card)).trans bound

#print axioms pool_degree_price
#print axioms repeated_source_price
#print axioms subset_price

#print axioms moment
end
end Erdos708.SparsePriceMoment
