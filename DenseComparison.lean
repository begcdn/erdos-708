module

public import DenseStrong
public import DenseFlatten

@[expose] public section

namespace Erdos708.DenseComparison
open Finset DenseStrong DenseFlatten DenseVariance DenseWeakPrices DivisorIntervalTransfer HalfSample
open OversizedPartner SparsePairTransfer
noncomputable section

private theorem few (Q : Finset ℕ) (X : ℕ) (fit : ∀ p ∈ Q, 0<p ∧ p^2 ≤ X) : Q.card^2 ≤ X := by
  have sub : Q ⊆ Icc 1 (Nat.sqrt X) := fun p h => mem_Icc.mpr ⟨(fit p h).1,Nat.le_sqrt'.mpr (fit p h).2⟩
  have count : Q.card ≤ Nat.sqrt X := by simpa using card_le_card sub
  exact (Nat.pow_le_pow_left count 2).trans (by simpa [sq] using Nat.sqrt_le X)

theorem hinge_bound (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ),
      0 < X → (∀ p ∈ P, Nat.Prime p ∧ p ≤ X) → (∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) →
      block (fun n => hinge 2 (price P z n)) 0 X ≤
        block (fun n => hinge 1 (price P z n)) s X + ε*X+C := by
  classical
  let t := min 1 ε
  let b := (t/32)^2
  have tp : 0 < t := lt_min zero_lt_one he
  have t1 : t ≤ 1 := min_le_left ..
  have te : t ≤ ε := min_le_right ..
  have bp : 0 < b := by dsimp [b]; positivity
  have b1 : b ≤ 1 := by dsimp [b]; nlinarith [mul_le_mul_of_nonneg_right t1 tp.le]
  have bt : 2*b ≤ t/8 := by dsimp [b]; nlinarith [mul_le_mul_of_nonneg_right t1 tp.le]
  obtain ⟨C,st⟩ := strong (8/b+2) (t/2) (by positivity)
  refine ⟨max C 0,le_max_right ..,?_⟩
  intro P z s X xp pp hz
  let Q := P.filter (fun p => p^2 ≤ X)
  have qs : Q ⊆ P := filter_subset ..
  have short := few Q X (fun p h => ⟨(pp p (qs h)).1.pos,(mem_filter.mp h).2⟩)
  by_cases high : 8 ≤ mean Q z
  · have large := large_mean P Q z s X qs (fun p h => (pp p h).1) hz short high
    linarith only [large,mul_nonneg he.le (Nat.cast_nonneg X),le_max_right C 0]
  let H := P.filter (fun p => b ≤ z p)
  let A := P \ H
  let W := A.filter (fun p => p^2 ≤ X)
  let B := H.filter (fun p => X < p^2)
  have hs : H ⊆ P := filter_subset ..
  have asub : A ⊆ P := sdiff_subset
  have ws : W ⊆ A := filter_subset ..
  have wq : W ⊆ Q := fun p h => mem_filter.mpr ⟨asub (ws h),(mem_filter.mp h).2⟩
  have wh (p) (h : p ∈ A) : 0 ≤ z p ∧ z p ≤ b := ⟨(hz p (asub h)).1,le_of_not_ge (fun gt =>
    (mem_sdiff.mp h).2 (mem_filter.mpr ⟨asub h,gt⟩))⟩
  let μ := mean W z
  have mp : 0 ≤ μ := sum_nonneg fun p h => mul_nonneg (wh p (ws h)).1 (by positivity)
  have m8 : μ ≤ 8 := (sum_le_sum_of_subset_of_nonneg wq (fun p h _ => mul_nonneg (hz p (qs h)).1
    (by positivity : 0 ≤ 1/(p:ℝ)))).trans (le_of_not_ge high)
  have bounded : reciprocal H ≤ 8/b+2 := by
    have big := large_mass B X xp (fun p h => ⟨(pp p (hs (mem_filter.mp h).1)).1,(mem_filter.mp h).2,
      (pp p (hs (mem_filter.mp h).1)).2⟩)
    have sub : H \ B ⊆ Q := fun p h => mem_filter.mpr ⟨hs (mem_sdiff.mp h).1,le_of_not_gt
      (fun gt => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,gt⟩))⟩
    have left : b*reciprocal (H \ B) ≤ mean Q z := by
      unfold reciprocal; rw [mul_sum]
      exact (sum_le_sum (s:=H \ B) (fun p h => mul_le_mul_of_nonneg_right (mem_filter.mp (mem_sdiff.mp h).1).2
        (by positivity : 0 ≤ 1/(p:ℝ)))).trans (sum_le_sum_of_subset_of_nonneg sub (fun p h _ => mul_nonneg (hz p (qs h)).1 (by positivity)))
    have lim : reciprocal (H \ B) ≤ 8/b := (le_div_iff₀ bp).mpr (by linarith only [left,le_of_not_ge high])
    have h := sum_sdiff (f:=fun p : ℕ => 1/(p:ℝ)) (show B ⊆ H from filter_subset ..)
    change reciprocal (H \ B) + reciprocal B = reciprocal H at h
    linarith only [big,lim,h]
  have strong := st H z s X μ mp m8 bounded (fun p h => pp p (hs h)) (fun p h => hz p (hs h))
  have weak := weak_reference A z X b bp.le (fun p h => pp p (asub h)) wh
  have dev (u) := flatten_distinct W z u X b (fun p h => (pp p (asub (ws h))).1)
    (fun p h => wh p (ws h)) (Nat.le_trans (Nat.pow_le_pow_left (card_le_card wq) 2) short)
  have err : Real.sqrt (b*mean W z+3*b^2) ≤ t/8 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    change b*μ+3*b^2 ≤ _
    have m := mul_le_mul_of_nonneg_left m8 bp.le
    have v := mul_le_mul_of_nonneg_left b1 bp.le
    dsimp [b] at m v ⊢; nlinarith only [m,v,sq_nonneg t]
  let f := distinctPrice W z
  let w := price P z
  let g := price H z
  let a := price A z
  have split (n) : a n+g n=w n := sum_sdiff (filter_subset ..)
  have le (n) (nz : n ≠ 0) : f n ≤ a n := distinct_le_price A W z n nz ws
    (fun p h => (pp p (asub (ws h))).1) (fun p h => (wh p h).1)
  have ref (n) (nz : n ≠ 0) : hinge 2 (w n) ≤ hinge 2 (μ+g n)+(a n-f n)+|f n-μ| := by
    have := split n; have := le n nz
    unfold hinge; apply max_le <;> linarith [le_max_left (μ+g n-2) 0,le_max_right (μ+g n-2) 0,
      le_abs_self (f n-μ),abs_nonneg (f n-μ)]
  have tgt (n) (nz : n ≠ 0) : hinge 1 (μ+g n) ≤ hinge 1 (w n)+|f n-μ| := by
    have := split n; have := le n nz
    unfold hinge; apply max_le <;> linarith [le_max_left (w n-1) 0,le_max_right (w n-1) 0,
      neg_le_abs (f n-μ),abs_nonneg (f n-μ)]
  have r := sum_le_sum (s:=range X) (fun k _ => ref (0+k+1) (by omega))
  have u := sum_le_sum (s:=range X) (fun k _ => tgt (s+k+1) (by omega))
  simp only [sum_add_distrib] at r u
  have dev' (v) : block (fun n => |f n-μ|) v X ≤ X*(t/8) :=
    (dev v).trans (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg X))
  change block (fun n => a n-f n) 0 X ≤ _ at weak
  change block (fun n => hinge 2 (μ+g n)) 0 X ≤ block (fun n => hinge 1 (μ+g n)) s X + _ + _ at strong
  change block (fun n => hinge 2 (w n)) 0 X ≤ block (fun n => hinge 1 (w n)) s X + _ + _
  have d0 := dev' 0; have ds := dev' s
  unfold block at strong weak d0 ds ⊢
  linarith only [r,u,strong,weak,d0,ds,mul_le_mul_of_nonneg_right bt (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_right te (Nat.cast_nonneg X),le_max_left C 0,mul_nonneg tp.le (Nat.cast_nonneg X)]

#print axioms hinge_bound
end
end Erdos708.DenseComparison
