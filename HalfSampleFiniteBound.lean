module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.GCD.BigOperators
public import PeriodicDivisorTransfer
public import HalfSampleInterval
public import HalfCertificateCoefficients
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

namespace Erdos708.HalfSampleFiniteBound

open Finset HalfSampleInterval HalfCertificateCoefficients HalfRowCoefficients
open HalfSampleCertificate HalfSampleRows HalfDivisorSieve HalfSample DivisorIntervalTransfer

def mark (pool : List ℕ) (S : Finset ℕ) : List Entry :=
  pool.map (fun p => (p, decide (p ∈ S)))

def active (pool : List ℕ) (x : ℕ) := pool.toFinset.filter (fun p => p ∣ x)

theorem mark_insert {p : ℕ} {pool : List ℕ} (hp : p ∉ pool) (S : Finset ℕ) :
    mark pool (insert p S) = mark pool S := by
  unfold mark
  apply List.map_congr_left
  intro q hq
  have hne : q ≠ p := fun h => hp (h ▸ hq)
  simp [hne]

theorem expand_powerset (pool : List ℕ) (hn : pool.Nodup) (x : ℕ) (f : List Entry → ℝ) :
    expand 1 (flags pool x) f = ∑ S ∈ (active pool x).powerset, f (mark pool S) := by
  induction pool generalizing f with
  | nil => simp [flags,active,mark,expand]
  | cons p ps ih =>
    obtain ⟨hnot,ht⟩ := List.nodup_cons.mp hn
    have hpa : p ∉ active ps x := by simp [active,hnot]
    have hs (S) (hS : S ∈ (active ps x).powerset) : p ∉ S :=
      fun h => hpa (mem_powerset.mp hS h)
    have skip (S) (hS : S ∈ (active ps x).powerset) :
        mark (p::ps) S = (p,false)::mark ps S := by simp [mark,hs S hS]
    have take (S : Finset ℕ) : mark (p::ps) (insert p S) = (p,true)::mark ps S := by
      change (_,_) :: mark ps (insert p S) = _
      simp [mark_insert hnot]
    by_cases hh : p ∣ x
    · have ac : active (p::ps) x = insert p (active ps x) := by simp [active,Finset.filter_insert,hh]
      rw [ac, sum_powerset_insert hpa]
      change expand 1 ((p,decide (p ∣ x))::flags ps x) f = _
      simp only [hh,decide_true,expand,one_mul,ih ht]
      congr 1 <;> apply sum_congr rfl <;> intro S hS
      · rw [skip S hS]
      · rw [take]
    · have ac : active (p::ps) x = active ps x := by simp [active,Finset.filter_insert,hh]
      rw [ac]
      change expand 1 ((p,decide (p ∣ x))::flags ps x) f = _
      simp only [hh,decide_false,expand,ih ht]
      apply sum_congr rfl
      intro S hS
      rw [skip S hS]

def modulus (S : Finset ℕ) := ∏ p ∈ S, p

theorem set_poly (pool : List ℕ) (hn : pool.Nodup) (hp : ∀ p ∈ pool, Nat.Prime p)
    (x : ℕ) (f : List Entry → ℝ) :
    expand 1 (flags pool x) f =
    ∑ S ∈ pool.toFinset.powerset, if modulus S ∣ x then f (mark pool S) else 0 := by
  rw [expand_powerset _ hn, ←sum_filter]
  congr 1
  ext S
  simp only [mem_filter,mem_powerset]
  constructor
  · intro h
    refine ⟨fun p hS => (mem_filter.mp (h hS)).1, Finset.prod_primes_dvd x ?_ ?_⟩
    · intro p hS
      exact Nat.prime_iff.mp (hp p (List.mem_toFinset.mp (mem_filter.mp (h hS)).1))
    · intro p hS
      exact (mem_filter.mp (h hS)).2
  · rintro ⟨hs, hd⟩ p hS
    exact mem_filter.mpr ⟨hs hS, dvd_trans (dvd_prod_of_mem id hS) hd⟩

theorem hits_mark (pool : List ℕ) (hn : pool.Nodup) (S : Finset ℕ) (hS : S ⊆ pool.toFinset) :
    hits (mark pool S) = modulus S := by
  have eqprod : ∀ ps : List ℕ, hits (mark ps S) = (ps.filter (fun p => decide (p ∈ S))).prod := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => by_cases h : p ∈ S <;> simp_all [mark,hits]
  rw [eqprod]
  let ys := pool.filter (fun p => decide (p ∈ S))
  have he : ys.toFinset = S := by ext p; simp [ys]; exact fun h => List.mem_toFinset.mp (hS h)
  have hh := List.prod_toFinset (M:=ℕ) id (hn.filter (fun p => decide (p ∈ S)))
  change ys.prod = modulus S
  rw [←he]
  simpa [modulus,ys] using hh.symm


theorem ordered_mark (pool : List ℕ) (S : Finset ℕ) (cap : ℕ) (ho : ordered cap (flags pool 0)) :
    ordered cap (mark pool S) := by
  induction pool generalizing cap with
  | nil => trivial
  | cons p ps ih => exact ⟨ho.1,ho.2.1, ih p ho.2.2⟩

def allowed (pool : List ℕ) (X : ℕ) := pool.toFinset.powerset.filter (fun S => modulus S ≤ X)

/-- Distinct supported products occupy distinct positive integers coprime to Q. -/
theorem allowed_le_coprime (pool : List ℕ) (X Q : ℕ) (hp : ∀ p ∈ pool, Nat.Prime p)
    (hc : ∀ p ∈ pool, p.Coprime Q) :
    (allowed pool X).card ≤ ((Icc 1 X).filter (fun d => Nat.Coprime d Q)).card := by
  have sub {S : Finset ℕ} (h : S ∈ allowed pool X) : S ⊆ pool.toFinset :=
    mem_powerset.mp (mem_filter.mp h).1
  have primes {S : Finset ℕ} (h : S ∈ allowed pool X) : ∀ p ∈ S, Nat.Prime p :=
    fun p hm => hp p (List.mem_toFinset.mp (sub h hm))
  apply card_le_card_of_injOn modulus
  · intro S h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Finset.prod_pos (fun p hm => (primes h p hm).pos),
      (mem_filter.mp h).2⟩, Nat.coprime_prod_left_iff.mpr
        (fun p hm => hc p (List.mem_toFinset.mp (sub h hm)))⟩
  · intro A ha B hb he
    simpa only [modulus,Nat.primeFactors_prod (primes ha),Nat.primeFactors_prod (primes hb)]
      using congrArg Nat.primeFactors he

theorem allowed_le_totient (pool : List ℕ) (X Q : ℕ) (hQ : Q ≠ 0)
    (hp : ∀ p ∈ pool, Nat.Prime p) (hc : ∀ p ∈ pool, p.Coprime Q) :
    (allowed pool X).card ≤ Q.totient * (X / Q + 1) := by
  apply (allowed_le_coprime pool X Q hp hc).trans
  have eqs : ((Icc 1 X).filter (fun d => Nat.Coprime d Q)) =
      ((Ico 1 (1+X)).filter (fun d => Nat.Coprime Q d)) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ico]
    rw [show d.Coprime Q ↔ Q.Coprime d from Nat.coprime_comm]
    omega
  rw [eqs]
  exact Nat.Ico_filter_coprime_le 1 X hQ

theorem value_expansion (z : ℕ → ℝ) (v : ℝ) (X : ℕ) (pool : List ℕ)
    (ho : ordered X (flags pool 0)) (hn : pool.Nodup)
    (hp : ∀ p ∈ pool, Nat.Prime p) (x : ℕ) :
    value z v X pool x = ∑ S ∈ allowed pool X,
      if modulus S ∣ x then certCoeff z v X (mark pool S) else 0 := by
    unfold value
    rw [←cert_expands, set_poly _ hn hp]
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro S hS hnS
    have sub := mem_powerset.mp hS
    have far : X < modulus S := by simpa [allowed,hS] using hnS
    have hf : X < hits (mark pool S) := (hits_mark pool hn S sub) ▸ far
    simp [certCoeff_outside (ordered_mark pool S X ho) (Nat.le_refl X) hf]

/-- Direct finite arithmetic bound, with no bound on the number of primes. -/
theorem finite_bound (z : ℕ → ℝ) (v : ℝ) (s X : ℕ) (pool : List ℕ)
    (ho : ordered X (flags pool 0)) (hn : pool.Nodup)
    (hp : ∀ p ∈ pool, Nat.Prime p) (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    block (fun x => hinge (v+1) (prices z (flags pool x)).sum) 0 X ≤
    block (fun x => hinge v (prices z (flags pool x)).sum) s X + (allowed pool X).card / 2 := by
  let c := fun S => certCoeff z v X (mark pool S)
  let D := allowed pool X
  let G := fun x => ∑ S ∈ D, if modulus S ∣ x then c S else 0
  have repr (x : ℕ) : value z v X pool x = G x := value_expansion z v X pool ho hn hp x
  have hb (s' : ℕ) : block G s' X =
      ∑ S ∈ D, block (fun x => if modulus S ∣ x then c S else 0) s' X := by
    unfold block G
    rw [sum_comm]
  have upper (x : ℕ) : G x ≤ hinge v (prices z (flags pool x)).sum := by
    rw [←repr]
    exact cert_target (fun p => (hz p).1) v X (flags_ordered pool x 0 X ho)
  have lower (x : ℕ) (hx : 0<x) (hl : x ≤ X) : hinge (v+1) (prices z (flags pool x)).sum ≤ G x := by
    rw [←repr]
    exact cert_reference (fun p => (hz p).1) hv hv' (flags_ordered pool x 0 X ho)
      (Nat.le_trans (Nat.le_of_dvd hx (hits_dvd pool x hn hp)) hl)
  have errors : block G 0 X ≤ block G s X + (D.card:ℝ)/2 := by
    rw [hb,hb]
    calc
      _ ≤ ∑ S ∈ D, (block (fun x => if modulus S ∣ x then c S else 0) s X + 1/2) := by
        apply sum_le_sum
        intro S _
        have h := certCoeff_lower (v:=v) (X:=X) hz (ordered_mark pool S X ho)
        have he : max (-c S) 0 ≤ 1/2 := max_le (by dsimp [c]; linarith) (by norm_num)
        linarith [term (modulus S) s X (c S)]
      _ = _ := by simp [sum_add_distrib]; ring
  have hl : block (fun x => hinge (v+1) (prices z (flags pool x)).sum) 0 X ≤ block G 0 X := by
    apply sum_le_sum
    intro k hk
    exact lower _ (by omega) (by have := mem_range.mp hk; omega)
  have hu : block G s X ≤ block (fun x => hinge v (prices z (flags pool x)).sum) s X := sum_le_sum fun _ _ => upper _
  exact le_trans hl (le_trans errors (add_le_add hu le_rfl))

/-- A varying periodic background costs at most two periods per supported modulus. -/
theorem periodic_bound (z v : ℕ → ℝ) (s X Q : ℕ) (pool : List ℕ)
    (ho : ordered X (flags pool 0)) (hn : pool.Nodup) (hp : ∀ p ∈ pool, Nat.Prime p)
    (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hQ : 0 < Q) (period : ∀ x k, v (x+k*Q) = v x) :
    block (fun x => hinge (v x+1) (prices z (flags pool x)).sum) 0 X ≤
    block (fun x => hinge (v x) (prices z (flags pool x)).sum) s X + (allowed pool X).card * (2*Q:ℝ) := by
  let D := allowed pool X
  let f := fun (S : Finset ℕ) (x : ℕ) => if modulus S ∣ x then
    certCoeff z (v x) X (mark pool S) else 0
  let G := fun x => ∑ S ∈ D, f S x
  have repr (x : ℕ) : value z (v x) X pool x = G x := value_expansion z (v x) X pool ho hn hp x
  have hb (a : ℕ) : block G a X = ∑ S ∈ D, block (f S) a X := by unfold block G; rw [sum_comm]
  have errors : block G 0 X ≤ block G s X + D.card * (2*Q:ℝ) := by
    rw [hb,hb]
    calc
      _ ≤ ∑ S ∈ D, (block (f S) s X + 2*Q) := by
        apply sum_le_sum
        intro S hS
        have sub := mem_powerset.mp (mem_filter.mp hS).1
        have hd : 0 < modulus S := Finset.prod_pos fun p hm => (hp p (List.mem_toFinset.mp (sub hm))).pos
        have per (x : ℕ) : f S (x+modulus S*Q) = f S x := by
          simp [f,period,Nat.dvd_add_left (dvd_mul_right (modulus S) Q)]
        have cap (x : ℕ) : |f S x| ≤ if modulus S ∣ x then (1:ℝ) else 0 := by
          by_cases h : modulus S ∣ x
          · simp only [f,if_pos h,abs_le]
            have hl := certCoeff_lower (v:=v x) (X:=X) hz (ordered_mark pool S X ho)
            exact ⟨by linarith,certCoeff_upper hz (ordered_mark pool S X ho)⟩
          · simp [f,h]
        have he := PeriodicDivisorTransfer.periodic_divisor_transfer (f S) hd hQ per zero_le_one cap s X
        linarith [(abs_le.mp he).2]
      _ = _ := by simp [sum_add_distrib]
  have hl : block (fun x => hinge (v x+1) (prices z (flags pool x)).sum) 0 X ≤ block G 0 X := by
    apply sum_le_sum
    intro k hk
    rw [←repr]
    apply cert_reference (fun p => (hz p).1) (hv _).1 (hv _).2 (flags_ordered pool _ 0 X ho)
    exact Nat.le_trans (Nat.le_of_dvd (by omega) (hits_dvd pool _ hn hp)) (by have := mem_range.mp hk; omega)
  have hu : block G s X ≤ block (fun x => hinge (v x) (prices z (flags pool x)).sum) s X := by
    apply sum_le_sum
    intro k _
    rw [←repr]
    exact cert_target (fun p => (hz p).1) _ X (flags_ordered pool _ 0 X ho)
  exact le_trans hl (le_trans errors (add_le_add hu le_rfl))

#print axioms periodic_bound
#print axioms finite_bound
end Erdos708.HalfSampleFiniteBound
