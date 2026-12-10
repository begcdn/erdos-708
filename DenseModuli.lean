module

public import HalfSampleFiniteBound
public import SparsePairTransfer
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section

namespace Erdos708.DenseModuli
open Finset HalfSampleFiniteBound SparsePairTransfer
noncomputable section

private theorem totient_ratio (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p) :
    ((∏ p ∈ S, p).totient:ℝ) / (∏ p ∈ S, (p:ℝ)) = ∏ p ∈ S, (1-1/(p:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    have hp := prime p (mem_insert_self ..)
    have rest := fun q h => prime q (mem_insert_of_mem h)
    have cop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q h =>
      (Nat.coprime_primes hp (rest q h)).mpr fun eq => fresh (eq ▸ h)
    simp only [prod_insert fresh,Nat.totient_mul cop,Nat.totient_prime hp,Nat.cast_mul,
      Nat.cast_sub hp.one_le,Nat.cast_one,mul_div_mul_comm,←ih rest]
    have pp : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [sub_div,div_self pp]

/-- Uniform over every prime pool of bounded reciprocal mass and every X.
The fixed additive constant may depend on M and the desired density. -/
theorem thin_moduli (M ε : ℝ) (ep : 0 < ε) :
    ∃ B : ℕ, ∀ (pool : List ℕ) (X : ℕ), (∀ p ∈ pool, Nat.Prime p) →
      reciprocal pool.toFinset ≤ M → ((allowed pool X).card:ℝ) ≤ ε*X+B := by
  classical
  let c := M-Real.log ε
  obtain ⟨F,hF⟩ : ∃ F : Finset Nat.Primes, c < ∑ p ∈ F, 1/(p:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  let val : Nat.Primes → ℕ := fun p => p.val
  let S := F.image val
  have primes (p) (hp : p ∈ S) : Nat.Prime p := by obtain ⟨q,_,rfl⟩ := mem_image.mp hp; exact q.prop
  have large : c < reciprocal S := by
    unfold reciprocal S; rw [sum_image]
    · exact hF
    · intro a _ b _ h; exact Subtype.ext h
  refine ⟨∏ p ∈ S, p,?_⟩
  intro pool X hp hm
  let A := S \ pool.toFinset
  let D := ∏ p ∈ A, p
  have ap := fun p (h : p ∈ A) => primes p (mem_sdiff.mp h).1
  have pos : 0 < D := prod_pos (fun p h => (ap p h).pos)
  have co (p) (pm : p ∈ pool) : Nat.Coprime p D :=
    Nat.Coprime.prod_right fun q h => (Nat.coprime_primes (hp p pm) (ap q h)).mpr
      (fun eq => (mem_sdiff.mp h).2 (eq ▸ List.mem_toFinset.mpr pm))
  have miss : -Real.log ε ≤ reciprocal A := by
    have le : reciprocal (S ∩ pool.toFinset) ≤ reciprocal pool.toFinset :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)
    have eqn := sum_sdiff (f:=fun p : ℕ => (1:ℝ)/p) (inter_subset_left (s₁:=S) (s₂:=pool.toFinset))
    have diff : S \ (S ∩ pool.toFinset) = A := by ext p; simp [A]
    rw [diff] at eqn
    change reciprocal A + reciprocal (S ∩ pool.toFinset) = reciprocal S at eqn
    dsimp [c] at large; linarith
  have prod_est : (D.totient:ℝ)/D ≤ ε := by
    have eqn := totient_ratio A ap
    have dc : (D:ℝ) = ∏ p ∈ A, (p:ℝ) := by unfold D; push_cast; rfl
    rw [dc]
    apply eqn.le.trans
    calc
      _ ≤ ∏ p ∈ A, Real.exp (-(1/(p:ℝ))) := by
        apply prod_le_prod₀ (fun p h => sub_nonneg.mpr ((div_le_one (by exact_mod_cast (ap p h).pos)).mpr
          (by exact_mod_cast (ap p h).one_le)))
        intro p _
        linarith only [Real.add_one_le_exp (-(1/(p:ℝ)))]
      _ = Real.exp (-reciprocal A) := by rw [←Real.exp_sum]; simp [reciprocal]
      _ ≤ ε := by rw [←Real.exp_log ep]; exact Real.exp_le_exp.mpr (by linarith)
  have raw := allowed_le_totient pool X D pos.ne' hp co
  have r : ((allowed pool X).card:ℝ) ≤ D.totient * ((X:ℝ)/D+1) := by
    apply (Nat.cast_le.mpr raw).trans
    push_cast
    exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_div_le ..) _) (Nat.cast_nonneg _)
  have bd : D ≤ ∏ p ∈ S, p := Nat.le_of_dvd (prod_pos (fun p h => (primes p h).pos))
    (prod_dvd_prod_of_subset A S id sdiff_subset)
  have bt : (D.totient:ℝ) ≤ (∏ p ∈ S, p : ℕ) := by exact_mod_cast (Nat.totient_le D).trans bd
  have idn : (D.totient:ℝ)*((X:ℝ)/D+1) = (D.totient/D)*X+D.totient := by ring
  exact r.trans (idn.le.trans (add_le_add (mul_le_mul_of_nonneg_right prod_est (Nat.cast_nonneg _)) bt))

#print axioms thin_moduli
end
end Erdos708.DenseModuli
