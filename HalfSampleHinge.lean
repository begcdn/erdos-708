module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos708.HalfSample

def hinge (v s : ℝ) : ℝ := max (s - v) 0

def marginal (v s d : ℝ) : ℝ := hinge v (s + d) - hinge v s

theorem mixed_le_deficit (v s c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    marginal v (s+c) d - marginal v s d ≤ max (v-s) 0 := by
  unfold marginal hinge
  grind

/-- Conditional on a sampled prefix of price s, the unused credit pays for the
last possibly inexact pair, whose prices are c and d. -/
theorem two_hit_payment (v s c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (marginal v (s+c) d - marginal v s d) / 2 ≤
      (max (v-s) 0 + max (v-(s+c)) 0 + max (v-(s+d)) 0 +
       max (v-(s+c+d)) 0) / 2 := by
  linarith [mixed_le_deficit v s c d hc hd, le_max_right (v-(s+c)) 0,
    le_max_right (v-(s+d)) 0, le_max_right (v-(s+c+d)) 0]

/-- The argument of f is the sum of a fair independently chosen sublist. -/
noncomputable def avg (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], s => f s
  | x :: xs, s => (avg f xs s + avg f xs (s+x)) / 2

noncomputable def payments (v : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | x :: xs, s =>
    marginal v s x + (payments v xs s + payments v xs (s+x)) / 2

theorem payments_eq (v : ℝ) (xs : List ℝ) (s : ℝ) :
    payments v xs s = 2 * (avg (hinge v) xs s - hinge v s) := by
  induction xs generalizing s with
  | nil => simp [payments, avg]
  | cons x xs ih =>
    simp only [payments, avg, ih, marginal]
    ring

theorem avg_append (f : ℝ → ℝ) (xs ys : List ℝ) (s : ℝ) :
    avg f (xs ++ ys) s = avg (avg f ys) xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [avg, ih]

/-- Conditional final-pair bound after any finite prefix. -/
theorem prefix_bound (v c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (xs : List ℝ) (s : ℝ) :
    2*s + xs.sum + c + d - 2*v ≤
      2 * avg (hinge v) (xs ++ [c,d]) s -
      avg (fun t => (marginal v (t+c) d - marginal v t d)/2) xs s := by
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append, List.sum_nil, avg, hinge, add_zero]
    have h := two_hit_payment v s c d hc hd
    have ident (x : ℝ) : max (x-v) 0 = x-v + max (v-x) 0 := by
      rcases le_total x v with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    simp only [ident]
    linarith
  | cons x xs ih =>
    simp only [List.cons_append, List.sum_cons, avg]
    linarith [ih s, ih (s+x)]

theorem reference_hinge (v c d cert : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (xs : List ℝ) (hn : 0 ≤ cert)
    (hl : payments v (xs ++ [c,d]) 0 -
      avg (fun t => (marginal v (t+c) d - marginal v t d)/2) xs 0 ≤ cert) :
    hinge (v+1) (xs.sum+c+d) ≤ cert := by
  rw [payments_eq] at hl
  have hz : hinge v 0 = 0 := max_eq_right (by linarith)
  rw [hz, sub_zero] at hl
  have h := prefix_bound v c d hc hd xs 0
  exact max_le (by linarith) hn

#print axioms reference_hinge
#print axioms two_hit_payment
#print axioms payments_eq
end Erdos708.HalfSample
