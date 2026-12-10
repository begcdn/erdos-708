module

public import HalfSampleRows
public import HalfSieveCoefficients

@[expose] public section

namespace Erdos708.HalfRowCoefficients

open HalfSampleRows HalfDivisorSieve HalfSieveCoefficients

/-- At k=1 this sums monomials over sublists of the actual hits.
At k=2 the skip branch also supplies the normalization used by the sieve. -/
noncomputable def expand (k : ℝ) : List Entry → (List Entry → ℝ) → ℝ
  | [], f => f []
  | (p,false)::xs, f => expand k xs (fun m => f ((p,false)::m))
  | (p,true)::xs, f => k*expand k xs (fun m => f ((p,false)::m)) +
                          expand k xs (fun m => f ((p,true)::m))

theorem expand_lin (k a b : ℝ) (xs : List Entry) (f g : List Entry → ℝ) :
    expand k xs (fun m => a*f m+b*g m) = a*expand k xs f+b*expand k xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,t⟩
    cases t <;> simp only [expand, ih] <;> ring

theorem sample_lin (z : ℕ → ℝ) (a b : ℝ) (xs : List Entry)
    (f g : ℕ → ℝ → List Entry → ℝ) :
    sample z xs (fun d s m => a*f d s m+b*g d s m) =
      a*sample z xs f+b*sample z xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,t⟩
    cases t <;> simp only [sample, ih] <;> ring

theorem expand_half (xs : List Entry) (f g : List Entry → ℝ) :
    expand 1 xs (fun m => (f m+g m)/2) = (expand 1 xs f + expand 1 xs g)/2 := by
  convert expand_lin 1 (1/2) (1/2) xs f g using 1 <;> grind

theorem interchange (z : ℕ → ℝ) (xs : List Entry) (f : ℕ → ℝ → List Entry → ℝ) :
    expand 1 xs (fun m => sample z m f) =
      sample z xs (fun d s rest => expand 2 rest (f d s)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,t⟩
    cases t <;> simp only [expand,sample,expand_half,ih,one_mul]
    have split := sample_lin z 2 1 xs
      (fun d s m => expand 2 m (fun l => f d s ((p,false)::l)))
      (fun d s m => expand 2 m (fun l => f d s ((p,true)::l)))
    simp only [one_mul] at split
    linarith

theorem expand_scaled_int (a : ℝ) (xs : List Entry) (f : List Entry → ℤ) :
    expand 2 xs (fun m => a*(f m:ℝ)) = a*(eval xs f:ℝ) := by
  induction xs generalizing f with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,t⟩
    cases t <;> simp only [expand,eval,ih] <;> push_cast <;> ring

noncomputable def rowCoeff (z : ℕ → ℝ) (m : List Entry) (D X : ℕ) (h : ℝ → ℝ) : ℝ :=
  sample z m (fun d s rest =>
    (if D*d ≤ X then h s else 0) * ((coef rest (D*d) X).1 : ℝ))

theorem row_expands (z : ℕ → ℝ) (xs : List Entry) (D X : ℕ) (h : ℝ → ℝ) :
    expand 1 xs (fun m => rowCoeff z m D X h) = row z xs D X h := by
  unfold rowCoeff row
  rw [interchange]
  congr 1
  funext d s rest
  rw [expand_scaled_int, (eval_coef rest (D*d) X).1]
  unfold multiplier
  split <;> simp_all

theorem rowCoeff_bound {z m cap} (ho : ordered cap m) (D X : ℕ) (h : ℝ → ℝ)
    (hh : ∀ s, 0 ≤ h s ∧ h s ≤ 1) : |rowCoeff z m D X h| ≤ 1 := by
  have cn (a : ℝ) : sample z m (fun _ _ _ => a) = a := by
    clear ho
    induction m with
    | nil => rfl
    | cons e xs ih =>
      rcases e with ⟨p,b⟩
      cases b <;> simp [sample, ih] <;> ring
  apply abs_le.mpr
  constructor
  · rw [←cn (-1)]
    apply sample_mono ho
    intro d s rest _ _
    have := (coef_bound rest (D*d) X)
    have hl : (-1:ℝ) ≤ ((coef rest (D*d) X).1 : ℝ) := by exact_mod_cast this.1
    split <;> nlinarith [hh s, mul_nonneg (hh s).1 (show 0 ≤ ((coef rest (D*d) X).1:ℝ)+1 by linarith)]
  · rw [←cn 1]
    apply sample_mono ho
    intro d s rest _ _
    have := coef_bound rest (D*d) X
    have hu : ((coef rest (D*d) X).1:ℝ) ≤ 1 := by exact_mod_cast this.2.1
    split <;> nlinarith [hh s, mul_nonneg (hh s).1 (show 0 ≤ 1-((coef rest (D*d) X).1:ℝ) by linarith)]

#print axioms row_expands
#print axioms rowCoeff_bound
end Erdos708.HalfRowCoefficients
