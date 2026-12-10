module

public import HalfDivisorSieve

@[expose] public section

namespace Erdos708.HalfSieveCoefficients

open HalfDivisorSieve

/-- Lower and upper monomial coefficients, multiplied by 2 for each selected
variable. The Bool is a monomial-selection flag, independent of actual hits. -/
def coef : List Entry → ℕ → ℕ → ℤ × ℤ
  | [], _, _ => (1,1)
  | (p,false)::xs, d, X =>
    let skip := coef xs d X
    (if d*p ≤ X then skip.1 else 0, skip.2)
  | (p,true)::xs, d, X =>
    let take := coef xs (d*p) X
    if d*p ≤ X then (-take.2,-take.1) else (0,0)

theorem coef_bound (xs : List Entry) (d X : ℕ) :
    -1 ≤ (coef xs d X).1 ∧ (coef xs d X).1 ≤ 1 ∧
    -1 ≤ (coef xs d X).2 ∧ (coef xs d X).2 ≤ 1 := by
  induction xs generalizing d with
  | nil => simp [coef]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    have hs := ih d
    have ht := ih (d*p)
    by_cases h : d*p ≤ X <;> cases b <;> simp [coef,h] <;> omega

theorem coef_outside (xs : List Entry) {d X : ℕ} (fit : d ≤ X) (far : X < d*hits xs) :
    coef xs d X = (0,0) := by
  induction xs generalizing d with
  | nil => simp [hits] at far; omega
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b
    · simp [coef, ih fit far]
    · by_cases h : d*p ≤ X
      · have ht : X < d*p*hits xs := by simpa [hits, Nat.mul_assoc] using far
        simp [coef,h,ih h ht]
      · simp [coef,h]

/-- Evaluation scaled by 2^(number of actual hits). An unselected hit supplies
a factor of two, while selection cancels it against the coefficient scale. -/
def eval : List Entry → (List Entry → ℤ) → ℤ
  | [], f => f []
  | (p,false)::xs, f => eval xs (fun m => f ((p,false)::m))
  | (p,true)::xs, f => 2*eval xs (fun m => f ((p,false)::m)) +
                          eval xs (fun m => f ((p,true)::m))

theorem eval_zero (xs : List Entry) : eval xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp [eval,ih]

theorem eval_neg (xs : List Entry) (f : List Entry → ℤ) :
    eval xs (fun m => -f m) = -eval xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp only [eval,ih] <;> omega

theorem eval_coef (xs : List Entry) (d X : ℕ) :
    eval xs (fun m => (coef m d X).1) = (bounds xs d X).1 ∧
    eval xs (fun m => (coef m d X).2) = (bounds xs d X).2 := by
  induction xs generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    have hs := ih d
    have ht := ih (d*p)
    cases b <;> by_cases h : d*p ≤ X <;>
      simp [eval,coef,bounds,h,eval_zero,eval_neg,hs.1,hs.2,ht.1,ht.2] <;> omega

#print axioms eval_coef
#print axioms coef_bound
#print axioms coef_outside
end Erdos708.HalfSieveCoefficients
