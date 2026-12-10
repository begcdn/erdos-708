module

public import HalfSampleHinge
public import HalfDivisorSieve

@[expose] public section

namespace Erdos708.HalfSampleRows

open HalfSample HalfDivisorSieve

/-- Fair average over the hit subset. Each outcome remembers its product and
price, and the sieve pool after removing exactly that subset. -/
noncomputable def sample (z : ℕ → ℝ) :
    List Entry → (ℕ → ℝ → List Entry → ℝ) → ℝ
  | [], f => f 1 0 []
  | (p,false)::xs, f => sample z xs (fun d s rest => f d s ((p,false)::rest))
  | (p,true)::xs, f =>
    (sample z xs (fun d s rest => f d s ((p,true)::rest)) +
     sample z xs (fun d s rest => f (p*d) (z p+s) rest)) / 2

theorem sample_mono {z xs cap} (ho : ordered cap xs)
    {f g : ℕ → ℝ → List Entry → ℝ}
    (h : ∀ d s rest, ordered cap rest → d * hits rest = hits xs →
      f d s rest ≤ g d s rest) : sample z xs f ≤ sample z xs g := by
  induction xs generalizing cap f g with
  | nil => exact h 1 0 [] trivial rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,hcap,ht⟩ := ho
    have weaken {ys} (hys : ordered p ys) : ordered cap ys := by
      cases ys with
      | nil => trivial
      | cons e ys =>
        rcases e with ⟨q,b⟩
        exact ⟨hys.1, Nat.le_trans hys.2.1 hcap, hys.2.2⟩
    cases b
    · apply ih ht
      intro d s rest hr he
      exact h d s ((p,false)::rest) ⟨hp,hcap,hr⟩ he
    · simp only [sample]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add
      · apply ih ht
        intro d s rest hr he
        apply h d s ((p,true)::rest) ⟨hp,hcap,hr⟩
        simpa [hits, Nat.mul_left_comm] using congrArg (p * ·) he
      · apply ih ht
        intro d s rest hr he
        apply h (p*d) (z p+s) rest (weaken hr)
        simpa [hits,Nat.mul_assoc] using congrArg (p * ·) he

def prices (z : ℕ → ℝ) : List Entry → List ℝ
  | [] => []
  | (_,false)::xs => prices z xs
  | (p,true)::xs => z p :: prices z xs

theorem sample_price (z : ℕ → ℝ) (xs : List Entry) (f : ℝ → ℝ) (t : ℝ) :
    sample z xs (fun _ s _ => f (t+s)) = avg f (prices z xs) t := by
  induction xs generalizing t with
  | nil => simp [sample, prices, avg]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp [sample, prices, avg, ←add_assoc, ih]

theorem sample_zero (z : ℕ → ℝ) (xs : List Entry) :
    sample z xs (fun _ _ _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp [sample,ih]

def multiplier (rest : List Entry) (d X : ℕ) : ℝ :=
  if d ≤ X then ((bounds rest d X).1 : ℝ) else 0

noncomputable def row (z : ℕ → ℝ) (xs : List Entry) (pivotProduct X : ℕ)
    (h : ℝ → ℝ) : ℝ :=
  sample z xs (fun d s rest => h s * multiplier rest (pivotProduct*d) X)

/-- Every mixed-increment row minorizes its exact fair-sample average on any target. -/
theorem row_le {z xs cap} (ho : ordered cap xs) (D X : ℕ)
    (h : ℝ → ℝ) (hh : ∀ s, 0 ≤ h s) :
    row z xs D X h ≤ avg h (prices z xs) 0 := by
  rw [←sample_price]; simp only [zero_add]
  apply sample_mono ho
  intro d s rest _ _
  have hu := (universal rest (D*d) X).1
  unfold multiplier
  split
  · exact mul_le_of_le_one_right (hh s) (by exact_mod_cast hu)
  · simp [hh]

theorem row_nonneg {z xs cap} (ho : ordered cap xs) {D X : ℕ}
    (room : D*hits xs ≤ X) (h : ℝ → ℝ) (hh : ∀ s, 0 ≤ h s) :
    0 ≤ row z xs D X h := by
  rw [←sample_zero z xs]
  apply sample_mono ho
  intro d s rest hr he
  have rr : D*d*hits rest ≤ X := by simpa [Nat.mul_assoc,he] using room
  have fit : D*d ≤ X := by
    have pos := positive_hits hr
    exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (D*d) (show 1 ≤ hits rest from pos)) rr
  simp only [multiplier, if_pos fit]
  exact mul_nonneg (hh s) (by exact_mod_cast (reference hr rr).1)

theorem row_exact {z xs cap} (ho : ordered cap xs) {D X : ℕ}
    (room : D*hits xs*cap ≤ X) (fit0 : D*hits xs ≤ X) (h : ℝ → ℝ) :
    row z xs D X h = avg h (prices z xs) 0 := by
  rw [←sample_price]; simp only [zero_add]
  have eqn (d : ℕ) (rest : List Entry) (hr : ordered cap rest)
      (he : d*hits rest = hits xs) : multiplier rest (D*d) X = 1 := by
    have rr : D*d*hits rest*cap ≤ X := by simpa [Nat.mul_assoc,he] using room
    have rt : D*d*hits rest ≤ X := by simpa [Nat.mul_assoc,he] using fit0
    have fit : D*d ≤ X := by
      exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (D*d) (show 1 ≤ hits rest from positive_hits hr)) rt
    simp [multiplier,fit,reserve hr rr]
  apply le_antisymm <;> apply sample_mono ho <;> intro d s rest hr he <;> simp [eqn d rest hr he]

#print axioms row_le
#print axioms row_nonneg
#print axioms row_exact
end Erdos708.HalfSampleRows
