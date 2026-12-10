module

public import HalfSampleCertificate
public import DivisorIntervalTransfer
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

@[expose] public section

namespace Erdos708.HalfSampleInterval

open Finset ArithmeticFunction HalfSample HalfSampleRows HalfDivisorSieve
open HalfSampleCertificate DivisorIntervalTransfer

def flags (pool : List ℕ) (x : ℕ) : List Entry :=
  pool.map (fun p => (p, decide (p ∣ x)))

theorem flags_ordered (xs : List ℕ) (x t cap : ℕ) :
    ordered cap (flags xs t) → ordered cap (flags xs x) := by
  induction xs generalizing cap with
  | nil => exact id
  | cons p xs ih =>
    intro h
    exact ⟨h.1, h.2.1, ih p h.2.2⟩

theorem hits_filter (xs : List ℕ) (x : ℕ) :
    hits (flags xs x) = (xs.filter (fun p => decide (p ∣ x))).prod := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : p ∣ x <;> simp [flags,hits,h, ih, flags] at *

theorem hits_dvd (xs : List ℕ) (x : ℕ) (hn : xs.Nodup)
    (hp : ∀ p ∈ xs, Nat.Prime p) : hits (flags xs x) ∣ x := by
  rw [hits_filter]
  let ys := xs.filter (fun p => decide (p ∣ x))
  have hnd : ys.Nodup := hn.filter _
  have eqn := List.prod_toFinset (M:=ℕ) id hnd
  change ys.prod ∣ x
  rw [show ys.prod = ∏ p ∈ ys.toFinset, p by simpa using eqn.symm]
  apply Finset.prod_primes_dvd
  · intro p h
    have h' : p ∈ ys := List.mem_toFinset.mp h
    exact Nat.prime_iff.mp (hp p (List.mem_filter.mp h').1)
  · intro p h
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2

noncomputable def coeff (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ a ∈ d.divisorsAntidiagonal, ((ArithmeticFunction.moebius a.1 : ℤ) : ℝ) * f a.2

theorem gcd_expansion (f : ℕ → ℝ) {m : ℕ} (hm : 0 < m)
    (hf : ∀ x, f (m.gcd x) = f x) (x : ℕ) :
    poly m.divisors (coeff f) x = f x := by
  have inv : ∀ n > 0, ∑ i ∈ n.divisors, coeff f i = f n :=
    sum_eq_iff_sum_mul_moebius_eq.mpr (fun _ _ => rfl)
  have hg : 0 < m.gcd x := Nat.gcd_pos_of_pos_left x hm
  have eqn : m.divisors.filter (fun d => d ∣ x) = (m.gcd x).divisors := by
    ext d
    simp [Nat.mem_divisors, hm.ne', hg.ne', Nat.dvd_gcd_iff]
  rw [poly, ←Finset.sum_filter, eqn, inv _ hg, hf]

noncomputable def value (z : ℕ → ℝ) (v : ℝ) (X : ℕ) (pool : List ℕ) (x : ℕ) : ℝ :=
  cert z v X (flags pool x)

theorem block_hinge (z : ℕ → ℝ) (v : ℝ) (s X cap : ℕ) (pool : List ℕ)
    (ho : ordered cap (flags pool 0)) (hn : pool.Nodup)
    (hp : ∀ p ∈ pool, Nat.Prime p) (hz : ∀ p, 0 ≤ z p) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    block (fun x => hinge (v+1) (prices z (flags pool x)).sum) 0 X ≤
    block (fun x => hinge v (prices z (flags pool x)).sum) s X +
      ∑ d ∈ pool.prod.divisors, max (-coeff (value z v X pool) d) 0 := by
  have hm : 0 < pool.prod := List.prod_pos (fun p h => (hp p h).pos)
  have stable (x : ℕ) : flags pool (pool.prod.gcd x) = flags pool x := by
    apply List.map_congr_left
    intro p h
    have hdiv : p ∣ pool.prod := List.dvd_prod h
    simp [Nat.dvd_gcd_iff, hdiv]
  have expansion (x : ℕ) := gcd_expansion (value z v X pool) hm
    (fun n => congrArg (cert z v X) (stable n)) x
  apply transfer
  · intro x hx hX
    rw [expansion]
    exact cert_reference hz hv hv' (flags_ordered pool x 0 cap ho)
      (Nat.le_trans (Nat.le_of_dvd hx (hits_dvd pool x hn hp)) hX)
  · intro x
    rw [expansion]
    exact cert_target hz v X (flags_ordered pool x 0 cap ho)

#print axioms block_hinge
end Erdos708.HalfSampleInterval
