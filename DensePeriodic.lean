module

public import DenseModuli
public import DenseVariance
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Erdos708.DensePeriodic
open Finset HalfSampleFiniteBound HalfSampleInterval HalfDivisorSieve HalfSampleRows
open SparsePairTransfer DenseVariance DivisorIntervalTransfer HalfSample DenseModuli
noncomputable section

private theorem price_list (pool : List ℕ) (z : ℕ → ℝ) (x : ℕ) (nd : pool.Nodup) :
    (prices z (flags pool x)).sum = distinctPrice pool.toFinset z x := by
  induction pool with
  | nil => simp [prices,flags,distinctPrice]
  | cons p l ih =>
    obtain ⟨pm,nd⟩ := List.nodup_cons.mp nd
    have miss : p ∉ l.toFinset := by simpa using pm
    have h := ih nd
    by_cases d : p ∣ x <;>
      simpa [flags,prices,distinctPrice,miss,mult,d] using h

private theorem ordered_list (pool : List ℕ) (X : ℕ) (ord : pool.Pairwise (· ≥ ·))
    (fit : ∀ p ∈ pool, 0 < p ∧ p ≤ X) : ordered X (flags pool 0) := by
  induction pool generalizing X with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨prev,rest⟩ := List.pairwise_cons.mp ord
    obtain ⟨pos,le⟩ := fit p (by simp)
    exact ⟨pos,le,ih p rest (fun q h => ⟨(fit q (by simp [h])).1,prev q h⟩)⟩

/-- Uniform dense transfer for distinct strong prices with any bounded periodic
background. The additive constant is independent of X, the shift, and the pool. -/
theorem background (M ε U : ℝ) (Q : ℕ) (ep : 0 < ε) (un : 0 ≤ U) (qp : 0 < Q) :
    ∃ C : ℝ, ∀ (P : Finset ℕ) (z u : ℕ → ℝ) (s X : ℕ),
      reciprocal P ≤ M → (∀ p ∈ P, Nat.Prime p ∧ p ≤ X) → (∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) →
      (∀ n, 0 ≤ u n ∧ u n ≤ U) → (∀ n k, u (n+k*Q) = u n) →
      block (fun n => hinge 2 (u n+distinctPrice P z n)) 0 X ≤
        block (fun n => hinge 1 (u n+distinctPrice P z n)) s X + ε*X + C := by
  have qr : (0:ℝ) < Q := by exact_mod_cast qp
  obtain ⟨B,count⟩ := thin_moduli M (ε/(2*Q)) (by positivity)
  refine ⟨2*Q*(B+U),?_⟩
  intro P z u s X mass pp price ub period
  let l := P.sort (· ≥ ·)
  have idn : l.toFinset = P := by simp [l]
  have mem (p) : p ∈ l ↔ p ∈ P := by simp [l]
  have nd : l.Nodup := sort_nodup ..
  have ho := ordered_list l X (pairwise_sort ..) (fun p h => ⟨(pp p ((mem p).mp h)).1.pos,(pp p ((mem p).mp h)).2⟩)
  let z' := fun p => if p ∈ P then z p else 0
  have cap (p) : 0 ≤ z' p ∧ z' p ≤ 1 := by dsimp [z']; split <;> simp_all
  have eql (x) : (prices z' (flags l x)).sum = distinctPrice P z x := by
    rw [price_list _ _ _ nd,idn]
    apply sum_congr rfl
    intro p h
    simp [z',h]
  let a := fun n => max (u n-1) 0
  let v := fun n => max (1-u n) 0
  have cv (n) : 0 ≤ v n ∧ v n ≤ 1 := ⟨le_max_right ..,max_le (by linarith [(ub n).1]) zero_le_one⟩
  have row := periodic_bound z' v s X Q l ho nd (fun p h => (pp p ((mem p).mp h)).1) cap cv qp
    (fun n k => by simp [v,period])
  simp only [eql] at row
  have size := count l X (fun p h => (pp p ((mem p).mp h)).1) (by simpa [idn] using mass)
  have baseline := PeriodicDivisorTransfer.periodic_divisor_transfer a (d:=1) (by decide) qp
    (fun n => by simpa [a] using congrArg (fun x : ℝ => max (x-1) 0) (period n 1))
    un (by intro n; simp only [one_dvd,if_true]; rw [abs_of_nonneg (le_max_right ..)]
           exact max_le (by linarith [(ub n).2]) un) s X
  have base := (abs_le.mp baseline).2
  let W := distinctPrice P z
  have wn (n) : 0 ≤ W n := sum_nonneg (fun p h => mul_nonneg (price p h).1 (by unfold mult; split <;> norm_num))
  have source (n) : hinge 2 (u n+W n) ≤ a n+hinge (v n+1) (W n) := by
    dsimp [a,v,hinge]; grind
  have target (n) : hinge 1 (u n+W n) = a n+hinge (v n) (W n) := by
    have := wn n; dsimp [a,v,hinge]; grind
  have lower := sum_le_sum (s:=range X) (fun k _ => source (0+k+1))
  simp only [sum_add_distrib] at lower
  have upper : block (fun n => hinge 1 (u n+W n)) s X =
      block a s X+block (fun n => hinge (v n) (W n)) s X := by simp [block,target,sum_add_distrib]
  have mag := mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ (2*Q:ℝ))
  have id : ε/(2*Q)*(2*Q)=ε := by field_simp
  change block (fun n => hinge 2 (u n+W n)) 0 X ≤ _
  change block (fun n => hinge 2 (u n+W n)) 0 X ≤ block a 0 X+block (fun n => hinge (v n+1) (W n)) 0 X at lower
  change block (fun n => hinge (v n+1) (W n)) 0 X ≤ block (fun n => hinge (v n) (W n)) s X + _ at row
  change _ ≤ block (fun n => hinge 1 (u n+W n)) s X + _ + _
  rw [upper]
  linarith only [lower,row,base,mag,congrArg (fun t : ℝ => X*t) id]

#print axioms background
end
end Erdos708.DensePeriodic
