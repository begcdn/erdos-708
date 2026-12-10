module

public import HalfSampleRows

@[expose] public section

namespace Erdos708.HalfSampleCertificate

open HalfDivisorSieve HalfSample HalfSampleRows

theorem avg_congr_le (xs : List ℝ) {f g : ℝ → ℝ} (h : ∀ t, f t ≤ g t) (s : ℝ) :
    avg f xs s ≤ avg g xs s := by
  induction xs generalizing s with
  | nil => exact h s
  | cons x xs ih => simp only [avg]; linarith [ih s, ih (s+x)]

theorem avg_add (f g : ℝ → ℝ) (xs : List ℝ) (s : ℝ) :
    avg (fun t => f t + g t) xs s = avg f xs s + avg g xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [avg, ih]; ring

theorem avg_sub (f g : ℝ → ℝ) (xs : List ℝ) (s : ℝ) :
    avg (fun t => f t - g t) xs s = avg f xs s - avg g xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [avg, ih]; ring

theorem avg_shift (f : ℝ → ℝ) (c : ℝ) (xs : List ℝ) (s : ℝ) :
    avg (fun t => f (t+c)) xs s = avg f xs (s+c) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [avg, ih]; rw [add_right_comm s x c]

theorem avg_affine (xs : List ℝ) (s k : ℝ) :
    avg (fun t => 2*t+k) xs s = 2*s + xs.sum + k := by
  induction xs generalizing s with
  | nil => simp [avg]
  | cons x xs ih => simp only [avg, ih, List.sum_cons]; ring

def mixed (v c d t : ℝ) : ℝ := marginal v (t+c) d - marginal v t d

theorem mixed_nonneg {v c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (s : ℝ) :
    0 ≤ mixed v c d s := by unfold mixed marginal hinge; grind

theorem avg_cons_marginal (v c d : ℝ) (ys : List ℝ) :
    avg (fun t => marginal v t d) (c::ys) 0 =
    avg (fun t => marginal v t d) ys 0 + avg (mixed v c d) ys 0 / 2 := by
  change _ = _ + avg (fun t => marginal v (t+c) d - marginal v t d) ys 0 / 2
  rw [avg_sub, avg_shift (fun t => marginal v t d)]
  simp only [avg, zero_add]
  ring

/-- Include the baseline and the lower divisor row for every earlier partner. -/
noncomputable def pivot (z : ℕ → ℝ) (v : ℝ) (p X : ℕ) : List Entry → ℝ
  | [] => marginal v 0 (z p)
  | (_,false)::xs => pivot z v p X xs
  | (r,true)::xs => pivot z v p X xs + row z xs (p*r) X (mixed v (z r) (z p)) / 2

noncomputable def cert (z : ℕ → ℝ) (v : ℝ) (X : ℕ) : List Entry → ℝ
  | [] => 0
  | (_,false)::xs => cert z v X xs
  | (p,true)::xs => pivot z v p X xs + cert z v X xs

theorem pivot_le {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) (v : ℝ) (p X : ℕ)
    {xs cap} (ord : ordered cap xs) :
    pivot z v p X xs ≤ avg (fun t => marginal v t (z p)) (prices z xs) 0 := by
  induction xs generalizing cap with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨_,_,ho⟩ := ord
    cases b
    · exact ih ho
    · simp only [pivot,prices,avg_cons_marginal]
      linarith [ih ho, row_le (z:=z) ho (p*r) X _ (mixed_nonneg (hz r) (hz p) (v:=v))]

theorem pivot_exact {z : ℕ → ℝ} {v : ℝ} {p X cap : ℕ} {xs}
    (ord : ordered cap xs) (room : p*hits xs*cap ≤ X) (fit : p*hits xs ≤ X) :
    pivot z v p X xs = avg (fun t => marginal v t (z p)) (prices z xs) 0 := by
  induction xs generalizing cap with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨hr,hcap,ho⟩ := ord
    cases b
    · exact ih ho (Nat.le_trans (Nat.mul_le_mul_left _ hcap) room) fit
    · have rf : p*r*hits xs ≤ X := by simpa [hits,Nat.mul_assoc] using fit
      have rr : p*r*hits xs*r ≤ X := Nat.le_trans (Nat.mul_le_mul_left _ hcap)
        (by simpa [hits,Nat.mul_assoc] using room)
      have rf' : p*hits xs*r ≤ X := by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using rf
      have lt : p*hits xs ≤ X := Nat.le_trans
        (by simpa using Nat.mul_le_mul_left (p*hits xs) (show 1 ≤ r from hr)) rf'
      simp only [pivot,prices,avg_cons_marginal]
      rw [row_exact ho rr rf, ih ho rf' lt]

theorem cert_exact {z : ℕ → ℝ} {v : ℝ} {X cap : ℕ} {xs}
    (ord : ordered cap xs) (hroom : hits xs * cap ≤ X) (hfit : hits xs ≤ X) :
    cert z v X xs = 2*(avg (hinge v) (prices z xs) 0 - hinge v 0) := by
  induction xs generalizing cap with
  | nil => simp [cert,prices,avg]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,hcap,ho⟩ := ord
    cases b
    · exact ih ho (Nat.le_trans (Nat.mul_le_mul_left _ hcap) hroom) hfit
    · have fit : p*hits xs ≤ X := hfit
      have room : p*hits xs*p ≤ X := Nat.le_trans (Nat.mul_le_mul_left _ hcap) hroom
      have tailroom : hits xs*p ≤ X := by simpa [Nat.mul_comm] using fit
      have tailfit : hits xs ≤ X := Nat.le_trans
        (by simpa using Nat.mul_le_mul_left (hits xs) (show 1 ≤ p from hp)) tailroom
      simp only [cert, prices, avg]
      rw [pivot_exact ho room fit, ih ho tailroom tailfit]
      simp only [marginal, avg_sub, avg_shift, zero_add]
      ring

theorem avg_hinge_lower (v : ℝ) (xs : List ℝ) (s : ℝ) :
    s + xs.sum/2 - v ≤ avg (hinge v) xs s := by
  induction xs generalizing s with
  | nil => simpa [avg, List.sum_nil,hinge] using le_max_left (s-v) 0
  | cons x xs ih =>
    simp only [List.sum_cons, avg]
    linarith [ih s, ih (s+x)]

theorem pivot_nonneg {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) {v : ℝ}
    {p X cap : ℕ} {xs} (ord : ordered cap xs) (fit : p*hits xs ≤ X) :
    0 ≤ pivot z v p X xs := by
  induction xs generalizing cap with
  | nil => simp only [pivot, marginal, hinge]; have := hz p; grind
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨hr,_,ho⟩ := ord
    cases b
    · exact ih ho fit
    · have rt : p*r*hits xs ≤ X := by simpa [hits,Nat.mul_assoc] using fit
      have ft : p*hits xs ≤ X := Nat.le_trans (by
        simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          Nat.mul_le_mul_left (p*hits xs) (show 1 ≤ r from hr)) rt
      simp only [pivot]
      exact add_nonneg (ih ho ft) (div_nonneg (row_nonneg ho rt _ (mixed_nonneg (hz r) (hz p))) (by norm_num))

theorem top_pivot_bound {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) {v : ℝ} (hv : 0 ≤ v)
    {p X cap : ℕ} {xs} (ord : ordered cap xs) (fit : p*hits xs ≤ X) :
    z p + (prices z xs).sum - 2*v ≤
      pivot z v p X xs + 2*(avg (hinge v) (prices z xs) 0 - hinge v 0) := by
  have h0 : hinge v 0 = 0 := max_eq_right (by linarith)
  induction xs generalizing cap with
  | nil =>
    simp only [prices, List.sum_nil, pivot, avg, marginal, zero_add, add_zero, h0]
    have := le_max_left (z p-v) 0
    unfold hinge; linarith
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨hr,_,ho⟩ := ord
    cases b
    · exact ih ho fit
    · have ft : p*r*hits xs ≤ X := by simpa [hits,Nat.mul_assoc] using fit
      have room : p*hits xs*r ≤ X := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ft
      have fit' : p*hits xs ≤ X := Nat.le_trans
        (by simpa using Nat.mul_le_mul_left (p*hits xs) (show 1 ≤ r from hr)) room
      have hn := row_nonneg (z:=z) ho ft _ (mixed_nonneg (v:=v) (hz r) (hz p))
      simp only [prices, List.sum_cons, pivot, pivot_exact ho room fit', avg, h0, zero_add, sub_zero]
      simp only [marginal, avg_sub, avg_shift, zero_add]
      linarith [avg_hinge_lower v (prices z xs) (z p), avg_hinge_lower v (prices z xs) (z r)]

theorem cert_reference {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    {xs cap X} (ord : ordered cap xs) (fit : hits xs ≤ X) :
    hinge (v+1) (prices z xs).sum ≤ cert z v X xs := by
  induction xs generalizing cap with
  | nil => simp [prices, cert, hinge]; linarith
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,_,ho⟩ := ord
    cases b
    · exact ih ho fit
    · have ft : p * hits xs ≤ X := fit
      have room : hits xs * p ≤ X := by simpa [Nat.mul_comm] using ft
      have rt : hits xs ≤ X := Nat.le_trans
        (by simpa using Nat.mul_le_mul_left (hits xs) (show 1 ≤ p from hp)) room
      have bound := top_pivot_bound hz hv ho ft
      rw [← cert_exact (z:=z) (v:=v) ho room rt] at bound
      have pos := le_trans (le_max_right _ _) (ih ho rt)
      simp only [cert,prices,List.sum_cons,hinge]
      exact max_le (by linarith) (add_nonneg (pivot_nonneg hz ho ft) pos)

theorem avg_marginal_upper {v t : ℝ} (ht : 0 ≤ t) {xs : List ℝ}
    (hn : ∀ x ∈ xs, 0 ≤ x) (s : ℝ) :
    avg (fun w => marginal v w t) xs s ≤ marginal v (s+xs.sum) t := by
  induction xs generalizing s with
  | nil => simp [avg]
  | cons x xs ih =>
    have hx := hn x (by simp)
    have tail : ∀ a ∈ xs, 0 ≤ a := fun a ha => hn a (by simp [ha])
    have inc := mixed_nonneg (v:=v) hx ht (s+xs.sum)
    unfold mixed at inc
    simp only [avg, List.sum_cons]
    have h1 := ih tail s
    have h2 := ih tail (s+x)
    rw [show s+xs.sum+x = s+(x+xs.sum) by ring] at inc
    rw [add_assoc] at h2
    linarith

theorem price_nonneg {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) (xs : List Entry) :
    ∀ x ∈ prices z xs, 0 ≤ x := by
  induction xs with
  | nil => simp [prices]
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b <;> simp only [prices, List.mem_cons]
    · exact ih
    · rintro x (rfl | h)
      · exact hz p
      · exact ih _ h

theorem cert_target {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) (v : ℝ) (X : ℕ)
    {xs cap} (ord : ordered cap xs) :
    cert z v X xs ≤ hinge v (prices z xs).sum := by
  induction xs generalizing cap with
  | nil => exact le_max_right _ _
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨_,_,ho⟩ := ord
    cases b
    · exact ih ho
    · have h := le_trans (pivot_le hz v p X ho)
        (avg_marginal_upper (hz p) (price_nonneg hz xs) 0)
      simp only [zero_add, marginal] at h
      simp only [cert,prices,List.sum_cons]
      rw [add_comm (z p)]
      linarith [ih ho]

#print axioms cert_reference
#print axioms cert_target
end Erdos708.HalfSampleCertificate
