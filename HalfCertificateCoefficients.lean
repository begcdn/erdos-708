module

public import HalfRowCoefficients
public import HalfSampleCertificate

@[expose] public section

namespace Erdos708.HalfCertificateCoefficients

open HalfDivisorSieve HalfSieveCoefficients HalfSample HalfSampleRows
open HalfRowCoefficients HalfSampleCertificate

theorem rowCoeff_outside {z m cap D X} (ord : ordered cap m)
    (far : X < D*hits m) (h : ℝ → ℝ) : rowCoeff z m D X h = 0 := by
  have cancel (d : ℕ) (s : ℝ) (rest : List Entry) (he : d*hits rest = hits m) :
      (if D*d ≤ X then h s else 0) * ((coef rest (D*d) X).1 : ℝ) = 0 := by
    by_cases fit : D*d ≤ X
    · have hfar : X < D*d*hits rest := by simpa [Nat.mul_assoc,he] using far
      simp [coef_outside rest fit hfar]
    · simp [fit]
  rw [←sample_zero z m]
  apply le_antisymm <;> apply sample_mono ord <;> intro d s rest hr he <;> simp [cancel d s rest he]

noncomputable def pivotCoeff (z : ℕ → ℝ) (v : ℝ) (p X : ℕ) : List Entry → ℝ
  | [] => marginal v 0 (z p)
  | (_,false)::m => pivotCoeff z v p X m
  | (r,true)::m => rowCoeff z m (p*r) X (mixed v (z r) (z p)) / 2

noncomputable def certCoeff (z : ℕ → ℝ) (v : ℝ) (X : ℕ) : List Entry → ℝ
  | [] => 0
  | (_,false)::m => certCoeff z v X m
  | (p,true)::m => pivotCoeff z v p X m

theorem expand_div_two (xs : List Entry) (f : List Entry → ℝ) :
    expand 1 xs (fun m => f m/2) = expand 1 xs f / 2 := by
  have h := expand_lin 1 (1/2) 0 xs f f
  simpa [mul_comm, div_eq_inv_mul] using h

theorem pivot_expands (z : ℕ → ℝ) (v : ℝ) (p X : ℕ) (xs : List Entry) :
    expand 1 xs (pivotCoeff z v p X) = pivot z v p X xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    cases b <;> simp [expand,pivotCoeff,pivot,expand_div_two,row_expands,ih]

theorem cert_expands (z : ℕ → ℝ) (v : ℝ) (X : ℕ) (xs : List Entry) :
    expand 1 xs (certCoeff z v X) = cert z v X xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp [expand,certCoeff,pivot_expands,cert,ih,add_comm]

theorem pivotCoeff_outside {z v p X m cap} (ord : ordered cap m) (hp : p ≤ X)
    (far : X < p*hits m) : pivotCoeff z v p X m = 0 := by
  induction m generalizing cap with
  | nil => simp [hits] at far; omega
  | cons e m ih =>
    rcases e with ⟨r,b⟩
    cases b
    · exact ih ord.2.2 far
    · have fr : X < p*r*hits m := by simpa [hits,Nat.mul_assoc] using far
      simp [pivotCoeff,rowCoeff_outside ord.2.2 fr]

theorem certCoeff_outside {z v X m cap} (ord : ordered cap m) (capX : cap ≤ X)
    (far : X < hits m) : certCoeff z v X m = 0 := by
  induction m generalizing cap with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨p,b⟩
    cases b
    · exact ih ord.2.2 (Nat.le_trans ord.2.1 capX) far
    · exact pivotCoeff_outside ord.2.2 (Nat.le_trans ord.2.1 capX) far

theorem pivotCoeff_lower {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1)
    {v p X m cap} (ord : ordered cap m) : -(1/2:ℝ) ≤ pivotCoeff z v p X m := by
  induction m generalizing cap with
  | nil => simp only [pivotCoeff, marginal, hinge]; have := hz p; grind
  | cons e m ih =>
    rcases e with ⟨r,b⟩
    cases b
    · exact ih ord.2.2
    · have hr := hz r
      have hp := hz p
      have bound (s : ℝ) : 0 ≤ mixed v (z r) (z p) s ∧ mixed v (z r) (z p) s ≤ 1 := by
        unfold mixed marginal hinge; grind
      have hh := abs_le.mp (rowCoeff_bound (z:=z) ord.2.2 (p*r) X _ bound)
      simp only [pivotCoeff]
      linarith

theorem certCoeff_lower {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1)
    {v X m cap} (ord : ordered cap m) : -(1/2:ℝ) ≤ certCoeff z v X m := by
  induction m generalizing cap with
  | nil => simp [certCoeff]
  | cons e m ih =>
    rcases e with ⟨p,b⟩
    cases b
    · exact ih ord.2.2
    · exact pivotCoeff_lower hz ord.2.2

theorem pivotCoeff_upper {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1)
    {v p X m cap} (ord : ordered cap m) : pivotCoeff z v p X m ≤ 1 := by
  induction m generalizing cap with
  | nil => simp only [pivotCoeff, marginal, hinge]; have := hz p; grind
  | cons e m ih =>
    rcases e with ⟨r,b⟩
    cases b
    · exact ih ord.2.2
    · have hr := hz r
      have hp := hz p
      have bound (s : ℝ) : 0 ≤ mixed v (z r) (z p) s ∧ mixed v (z r) (z p) s ≤ 1 := by
        unfold mixed marginal hinge; grind
      have hh := abs_le.mp (rowCoeff_bound (z:=z) ord.2.2 (p*r) X _ bound)
      simp only [pivotCoeff]
      linarith

theorem certCoeff_upper {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1)
    {v X m cap} (ord : ordered cap m) : certCoeff z v X m ≤ 1 := by
  induction m generalizing cap with
  | nil => simp [certCoeff]
  | cons e m ih =>
    rcases e with ⟨p,b⟩
    cases b
    · exact ih ord.2.2
    · exact pivotCoeff_upper hz ord.2.2

#print axioms cert_expands
#print axioms certCoeff_outside
#print axioms certCoeff_lower
end Erdos708.HalfCertificateCoefficients
