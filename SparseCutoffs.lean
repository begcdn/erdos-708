module

public import ComplexityTail
public import PrimeReciprocalBound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Erdos708.SparseCutoffs
open Finset ComplexityTail PrimeReciprocalBound WitnessRank OversizedPartner SparsePairTransfer

theorem binomial_tilt (A N : ℕ) (u : ℝ) :
    (((A+N).choose N):ℝ) ≤ Real.exp ((A+N:ℝ)*Real.exp (-u) + A*u) := by
  let v := Real.exp (-u)
  have hv : 0 < v := Real.exp_pos _
  have term : v^A * ((A+N).choose N:ℝ) ≤ (v+1)^(A+N) := by
    rw [add_pow]
    have h := single_le_sum (s:=range (A+N+1))
      (f:=fun i => v^i * (1:ℝ)^(A+N-i) * ((A+N).choose i:ℝ))
      (fun i _ => by positivity) (mem_range.mpr (by omega : A < A+N+1))
    rw [Nat.choose_symm_add (a:=A) (b:=N)] at h
    simpa only [one_pow,mul_one] using h
  have bound := pow_le_pow_left₀ (by positivity : 0 ≤ v+1) (Real.add_one_le_exp v) (A+N)
  rw [←Real.exp_nat_mul] at bound
  rw [Real.exp_add]
  have idn : v^A*Real.exp ((A:ℝ)*u) = 1 := by
    rw [show v^A = Real.exp (A*(-u)) by rw [Real.exp_nat_mul],←Real.exp_add]
    simp
  calc
    _ = (v^A * ((A+N).choose N:ℝ)) * Real.exp ((A:ℝ)*u) := by
      rw [mul_right_comm,idn,one_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [Nat.cast_add] using term.trans bound

/-- For any desired exponent loss β, the complementary sparse condition supplies
both rank cutoffs, bounds both binomial factors, and controls discarded price.
The threshold constant is independent of the instance and its prices. -/
theorem complementary_cutoffs (β : ℝ) (hβ : 0 < β) (smallβ : β ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℕ) (L : ℝ), 2 ≤ X →
      C*(1+Real.log (Real.log X/Real.log 2)) ≤ L →
      ∀ (P : Finset ℕ) (z : ℕ → ℝ), (∀ p ∈ P, z p ≤ 1) →
      ∃ R N K : ℕ, 4*(2*(R:ℝ)+reciprocal (primesTo X)+1) ≤ K ∧
        (((R+N).choose N):ℝ) ≤ Real.exp (β*L) ∧
        (((K+N).choose N):ℝ) ≤ Real.exp (β*L) ∧
        ∑ k ∈ irregular X R N, price P z (k+1) ≤
          (X*Real.exp (-L)) * ((2/Real.log 2)*Real.exp (-2*L)) := by
  let u := 100/β
  let α := β/(100*(u+1))
  have up : 0 < u := by dsimp [u]; positivity
  have ap : 0 < α := by dsimp [α]; positivity
  have aid : α*(u+1) = β/100 := by dsimp [α]; field_simp
  have asmall : α ≤ 1 := by nlinarith [mul_nonneg ap.le up.le]
  have scaled : α*u ≤ β/100 := by linarith
  have uid : u*β = 100 := by dsimp [u]; field_simp
  have eu : Real.exp (-u) ≤ β/100 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<100)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hβ.le]
  let c := Real.exp (5/α)-1
  have cp : 0 ≤ c := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  let C := 10*(1+1/α+c)
  have ci : 1 ≤ C := by dsimp [C]; linarith [one_div_pos.mpr ap]
  refine ⟨C,ci,?_⟩
  intro X L hx parameter P z hz
  let D := 1+Real.log (Real.log X/Real.log 2)
  change C*D ≤ L at parameter
  have l2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have l2small : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have lx : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have logp : 0 < Real.log 2 := by linarith
  have ratio := (one_le_div logp).mpr lx
  have d1 : 1 ≤ D := by dsimp [D]; linarith [Real.log_nonneg ratio]
  have hl : 1 ≤ L := (one_le_mul_of_one_le_of_one_le ci d1).trans parameter
  have mass : reciprocal (primesTo X) ≤ 5*D := by
    have b := prime_reciprocal X hx
    dsimp [D] at *; linarith [Real.log_nonneg ratio]
  have csmall : c*5 ≤ C := by dsimp [C]; linarith [one_div_pos.mpr ap]
  have bigC : 5/α ≤ C := by dsimp [C]; linarith [one_div_pos.mpr ap,show 5/α=5*(1/α) by ring]
  have CD := mul_le_mul_of_nonneg_right bigC (by linarith : 0 ≤ D)
  have smallM : reciprocal (primesTo X) ≤ α*L := by
    have h := (div_le_iff₀ ap).mp (show 5*D/α ≤ L by linarith only [CD,parameter,show 5*D/α=5/α*D by ring])
    linarith
  have bigL : 1 ≤ α*L := by
    have h := (div_le_iff₀ ap).mp (show 5/α ≤ L from bigC.trans ((le_mul_of_one_le_right (by linarith) d1).trans parameter))
    linarith
  have cM : c*reciprocal (primesTo X) ≤ L := by
    linarith only [mul_le_mul_of_nonneg_left mass cp,mul_le_mul_of_nonneg_right csmall (by linarith : 0 ≤ D),parameter]
  have size : Real.log X ≤ Real.exp L := by
    rw [←Real.log_le_iff_le_exp (by linarith : 0 < Real.log X)]
    have v : Real.log X ≤ Real.log X/Real.log 2 := (le_div_iff₀ logp).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left l2small (by linarith : 0 ≤ Real.log X)])
    have h := Real.log_le_log (by linarith) v
    have dL := (le_mul_of_one_le_left (by linarith : 0 ≤ D) ci).trans parameter
    dsimp [D] at dL
    linarith
  obtain ⟨R,N,hR,hN,price⟩ := choose_cutoffs P z X L α (by omega) (by linarith) ap hz cM size
  let M := reciprocal (primesTo X)
  have mp : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  let K := ⌈4*(2*(R:ℝ)+M+1)⌉₊
  have ceilK := Nat.ceil_lt_add_one (show 0 ≤ 4*(2*(R:ℝ)+M+1) by positivity)
  change (K:ℝ) < _ at ceilK
  have rsmall : (R:ℝ) ≤ 2*(α*L) := by linarith
  have ksmall : (K:ℝ) ≤ 25*(α*L) := by change M ≤ α*L at smallM; linarith
  have nsmall : (N:ℝ) ≤ 20*L := by
    have cost : 8*L/Real.log 2 ≤ 16*L := (div_le_iff₀ logp).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left l2 (by linarith : 0 ≤ L)])
    linarith [mul_le_mul_of_nonneg_right asmall (by linarith : 0 ≤ L)]
  have choose (a : ℕ) (ha : (a:ℝ) ≤ 25*(α*L)) : (((a+N).choose N):ℝ) ≤ Real.exp (β*L) := by
    apply (binomial_tilt a N u).trans (Real.exp_le_exp.mpr ?_)
    have lpos : 0 ≤ L := by linarith
    have acap : (a:ℝ)+N ≤ 45*L := by linarith [mul_le_mul_of_nonneg_right asmall lpos]
    have first := mul_le_mul acap eu (Real.exp_pos _).le (by linarith : 0 ≤ 45*L)
    have second := mul_le_mul_of_nonneg_right ha up.le
    nlinarith only [first,second,mul_le_mul_of_nonneg_right scaled lpos,mul_nonneg hβ.le lpos]
  exact ⟨R,N,K,Nat.le_ceil _,choose R (by linarith),choose K ksmall,price⟩

open ControllingPair in
/-- Normalized cost of the bad gcd chains. A is any input subset; its members
are charged their full valuation price. The second bound controls both the
dense-pivot and the oversized-partner counts. -/
theorem intersection_costs (P inputs : Finset ℕ) (z : ℕ → ℝ) (s X R N K J : ℕ)
    (E m : ℝ) (hE : 0 < E) (sub : inputs ⊆ range X)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (cut : 4*(2*(R:ℝ)+reciprocal (primesTo X)+1) ≤ K)
    (ca : (((R+N).choose N):ℝ) ≤ E) (cb : (((K+N).choose N):ℝ) ≤ E)
    (sat : ((saturated P z s X).card:ℝ) ≤ m*E) (scale : Real.log X/Real.log 2 ≤ E) :
    let H := witnesses P z X (complexity R N)
    let r := 1/E^8
    let Z := exceptions H X J r
    (∑ k ∈ inputs ∩ Z, price P z (k+1)) ≤ 4*J*m/E^3 ∧
      X * reciprocal (corePool H X (r^J)) ≤ 4*m*E^(8*J+3) ∧
      (X:ℝ) * reciprocal H ≤ 4*m*E^2 := by
  let H := witnesses P z X (complexity R N)
  let r := 1/E^8
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨core,exc⟩ := actual_families P z s X R N K J r hr (fun p hp => (hz p hp).1) cut
  let A : ℝ := (R+N).choose N
  let B : ℝ := (K+N).choose N
  let S : ℝ := (saturated P z s X).card
  let Z := exceptions H X J r
  have nnA : 0 ≤ A := Nat.cast_nonneg _
  have nnB : 0 ≤ B := Nat.cast_nonneg _
  have nnS : 0 ≤ S := Nat.cast_nonneg _
  have mpos : 0 ≤ m := nonneg_of_mul_nonneg_left (nnS.trans sat) hE
  change (Z.card:ℝ) ≤ 4*J*A^2*r*B*S at exc
  change X*r^J*reciprocal (corePool H X (r^J)) ≤ 4*A*B*S at core
  change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  constructor
  · have pc := exception_price P (inputs ∩ Z) z X (Subset.trans inter_subset_left sub) (fun p hp => (hz p hp).2)
    have ccard : ((inputs ∩ Z).card:ℝ) ≤ Z.card := by exact_mod_cast card_le_card (inter_subset_right (s₁:=inputs) (s₂:=Z))
    have ez : (Z.card:ℝ) ≤ 4*J*E^2*r*E*(m*E) := by
      apply exc.trans
      gcongr
    apply pc.trans
    calc
      _ ≤ (4*J*E^2*r*E*(m*E))*E := mul_le_mul_of_nonneg_right (ccard.trans ez) hE.le |>.trans'
          (mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg _))
      _ = _ := by dsimp [r]; field_simp
  · constructor
    · have est : X*r^J*reciprocal (corePool H X (r^J)) ≤ 4*E*E*(m*E) := by
        apply core.trans
        gcongr
      have powpos : 0 < E^(8*J) := by positivity
      have cancel : r^J * E^(8*J) = 1 := by
        simp [r,one_div, pow_mul, ne_of_gt hE]
      change X * reciprocal (corePool H X (r^J)) ≤ _
      rw [pow_add]
      calc
        _ = (X*r^J*reciprocal (corePool H X (r^J)))*E^(8*J) := by
          calc
            _ = X*reciprocal (corePool H X (r^J))*(r^J*E^(8*J)) := by rw [cancel,mul_one]
            _ = _ := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right est powpos.le).trans_eq (by ring)
    · have h := witness_mass_bound P z s X R N K (fun p hp => (hz p hp).1) cut
      change X/4*reciprocal H ≤ S*B at h
      have rhs := mul_le_mul sat cb nnB (mul_nonneg mpos hE.le)
      linarith only [h.trans rhs]

#print axioms intersection_costs
#print axioms complementary_cutoffs
end Erdos708.SparseCutoffs
