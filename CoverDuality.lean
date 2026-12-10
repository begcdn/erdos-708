module

public import ClippingTransfer
public import Saturation
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.Quasiconvex

@[expose] public section

namespace Erdos708.CoverDuality
open Finset HalfSample OversizedPartner
noncomputable section

def box (c : ℝ) : Set (ℕ → ℝ) := Set.Icc 0 (fun _ => c)

def game (P I : Finset ℕ) (d : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (y z : ℕ → ℝ) :=
  (∑ p ∈ P, z p*d p) + ∑ k ∈ I, y k*(1-∑ p ∈ P, z p*v k p)

theorem saddle (P I : Finset ℕ) (d : ℕ → ℝ) (v : ℕ → ℕ → ℝ) :
    ∃ y ∈ box 1, ∃ z ∈ box 2, IsSaddlePointOn (box 1) (box 2) (game P I d v) y z := by
  have inhabited (c : ℝ) (h : 0 ≤ c) : (box c).Nonempty := ⟨0,le_rfl,fun _ => h⟩
  have cv (c : ℝ) : Convex ℝ (box c) := convex_Icc ..
  refine Sion.exists_isSaddlePointOn (inhabited 1 (by norm_num)) (cv 1) isCompact_Icc
    ?_ ?_ (cv 2) (inhabited 2 (by norm_num)) isCompact_Icc ?_ ?_
  · intro z _
    apply ContinuousOn.lowerSemicontinuousOn
    unfold game
    fun_prop
  · intro z _
    apply ConvexOn.quasiconvexOn
    refine ⟨cv 1,?_⟩
    intro x _ y _ a b _ _ hab
    simp only [game,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,
      ←mul_sum]
    linarith only [congrArg (fun u : ℝ => u*∑ p ∈ P, z p*d p) hab]
  · intro y _
    apply ContinuousOn.upperSemicontinuousOn
    unfold game
    fun_prop
  · intro y _
    apply ConcaveOn.quasiconcaveOn
    refine ⟨cv 2,?_⟩
    intro x _ z _ a b _ _ hab
    have term (k : ℕ) : y k*(1-∑ p ∈ P,(a*x p+b*z p)*v k p) =
        a*(y k*(1-∑ p ∈ P,x p*v k p))+b*(y k*(1-∑ p ∈ P,z p*v k p)) := by
      simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum]
      linarith only [congrArg (fun u : ℝ => u*y k) hab]
    simp only [game,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp only [term]
    simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    linarith

private theorem best (I : Finset ℕ) (u c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hu : u ∈ box M)
    (optimal : ∀ v ∈ box M, ∑ i ∈ I, v i*c i ≤ ∑ i ∈ I, u i*c i) :
    ∀ i ∈ I, (0 < c i → u i = M) ∧ (c i < 0 → u i = 0) := by
  let v := fun i => if 0 < c i then M else 0
  have hv : v ∈ box M := ⟨fun i => by dsimp [v]; split <;> simp_all,
    fun i => by dsimp [v]; split <;> simp_all⟩
  let gap := fun i => v i*c i-u i*c i
  have nn (i) : 0 ≤ gap i := by
    dsimp [gap,v]; split_ifs with h
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hu.2 i) h.le)
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (hu.1 i) (le_of_not_gt h)]
  have total : ∑ i ∈ I, gap i ≤ 0 := by
    simpa only [gap,sum_sub_distrib,sub_nonpos] using optimal v hv
  intro i hi
  have eqn := le_antisymm ((single_le_sum (fun j _ => nn j) hi).trans total) (nn i)
  constructor
  · intro h
    simp only [gap,v,if_pos h,sub_eq_zero] at eqn
    exact (mul_right_cancel₀ h.ne' eqn).symm
  · intro h
    simp only [gap,v,if_neg h.not_gt,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at eqn
    exact eqn.resolve_right h.ne

theorem game_swap (P I : Finset ℕ) (d : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (y z : ℕ → ℝ) :
    game P I d v y z = (∑ k ∈ I, y k)+ ∑ p ∈ P, z p*(d p-∑ k ∈ I, y k*v k p) := by
  simp only [game,mul_sub,mul_one,sum_sub_distrib,mul_sum]
  have swap : (∑ k ∈ I, ∑ p ∈ P, y k*(z p*v k p)) = ∑ p ∈ P, ∑ k ∈ I, z p*(y k*v k p) := by
    rw [sum_comm]; simp only [mul_left_comm]
  linarith only [swap]

/-- A price of two on any positive outstanding integral demand forces every
contributing site to be fully selected, contradicting that outstanding demand. -/
theorem cover (P I : Finset ℕ) (d : ℕ → ℝ) (v : ℕ → ℕ → ℕ)
    (capacity : ∀ p ∈ P, d p ≤ ∑ k ∈ I, (v k p:ℝ)) :
    ∃ y ∈ box 1, ∃ t ∈ box 1, (∀ p ∈ P, d p ≤ ∑ k ∈ I, y k*v k p) ∧
      ∑ k ∈ I, y k = (∑ p ∈ P, t p*d p) - ∑ k ∈ I, hinge 1 (∑ p ∈ P, t p*v k p) := by
  let V := fun k p => (v k p:ℝ)
  obtain ⟨y,hy,z,hz,sad⟩ := saddle P I d V
  let w := fun k => ∑ p ∈ P, z p*V k p
  let c := fun p => d p-∑ k ∈ I, y k*V k p
  have primal := best I y (fun k => w k-1) 1 (by norm_num) hy (by
    intro u hu
    have h := sad u hu z hz
    simp only [game] at h
    simp only [w,mul_sub,mul_one,sum_sub_distrib] at h ⊢
    linarith)
  have dual := best P z c 2 (by norm_num) hz (by
    intro u hu
    have h := sad y hy u hu
    simp only [game_swap] at h
    linarith)
  let t := fun p => min 1 (z p)
  have ht : t ∈ box 1 := ⟨fun p => le_min (by norm_num) (hz.1 p),fun _ => min_le_left ..⟩
  have feasible (p) (hp : p ∈ P) : d p ≤ ∑ k ∈ I, y k*V k p := by
    by_contra! h
    have full := (dual p hp).1 (sub_pos.mpr h)
    have eqn (k) (hk : k ∈ I) : y k*V k p = V k p := by
      by_cases pos : 0 < v k p
      · have lo := single_le_sum (f:=fun p => z p*V k p) (fun p _ => mul_nonneg (hz.1 p) (Nat.cast_nonneg _)) hp
        rw [full] at lo
        have more : 1 < w k := by
          change _ ≤ w k at lo
          have h1 : (1:ℝ) ≤ V k p := by dsimp [V]; exact_mod_cast pos
          linarith
        rw [(primal k hk).1 (sub_pos.mpr more),one_mul]
      · simp [V,show v k p = 0 by omega]
    rw [sum_congr rfl eqn] at h
    exact h.not_ge (capacity p hp)
  refine ⟨y,hy,t,ht,feasible,?_⟩
  let W := fun k => ∑ p ∈ P, t p*V k p
  have wle (k) : W k ≤ w k := sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)
  have slack (k) (hk : k ∈ I) : y k*(1-W k) = -hinge 1 (W k) := by
    rcases lt_trichotomy (W k) 1 with low | mid | high
    · have same : w k = W k := by
        apply sum_congr rfl
        intro p hp
        by_cases zero : v k p = 0
        · simp [V,zero]
        · have small : z p ≤ 1 := by
            by_contra! gt
            have le := single_le_sum (f:=fun p => t p*V k p)
              (fun p _ => mul_nonneg (ht.1 p) (Nat.cast_nonneg _)) hp
            change t p*V k p ≤ W k at le
            have one : t p = 1 := min_eq_left gt.le
            rw [one,one_mul] at le
            have pos : (1:ℝ) ≤ V k p := by dsimp [V]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
            linarith
          simp [t,min_eq_right small]
      rw [(primal k hk).2 (by rw [same]; linarith),zero_mul]
      simp [hinge,sub_nonpos.mpr low.le]
    · simp [mid,hinge]
    · rw [(primal k hk).1 (by linarith only [high,wle k]),one_mul]
      simp [hinge,sub_nonneg.mpr high.le]
  have vanish (p) (hp : p ∈ P) : t p*c p = 0 := by
    have nc : c p ≤ 0 := sub_nonpos.mpr (feasible p hp)
    rcases nc.lt_or_eq with h | h
    · simp [t,(dual p hp).2 h]
    · rw [h,mul_zero]
  have eqn := game_swap P I d V y t
  change (∑ p ∈ P, t p*d p) + (∑ k ∈ I, y k*(1-W k)) = (∑ k ∈ I, y k) + ∑ p ∈ P, t p*c p at eqn
  rw [sum_congr rfl slack,sum_congr rfl vanish,sum_const_zero,add_zero,sum_neg_distrib] at eqn
  linarith only [eqn]

open DivisorIntervalTransfer in
theorem valuation_capacity (A : Finset ℕ) (s X p : ℕ) (hp : Nat.Prime p) (sub : A ⊆ range X) :
    ∑ k ∈ A, ((k+1).factorization p:ℝ) ≤ ∑ k ∈ range X, ((s+k+1).factorization p:ℝ) := by
    let F := fun n : ℕ => ((n.factorization p):ℝ)
    have split (t : ℕ) : block F t X = block (fun n => ClippingTransfer.excess 1 (n.factorization p)) t X +
        block (fun n => if p ∣ n then 1 else 0) t X := by
      simp only [block,←sum_add_distrib]
      apply sum_congr rfl
      intro k _
      have nz : t+k+1 ≠ 0 := by omega
      by_cases div : p ∣ t+k+1
      · have h : (1:ℝ) ≤ (t+k+1).factorization p := by exact_mod_cast (hp.dvd_iff_one_le_factorization nz).mp div
        simp [F,ClippingTransfer.excess,div,sub_nonneg.mpr h]
      · have zero : (t+k+1).factorization p = 0 := by
          have := mt (hp.dvd_iff_one_le_factorization nz).mpr div
          omega
        simp [F,ClippingTransfer.excess,div,zero]
    have h := ClippingTransfer.one_prime 1 (by norm_num) p s X hp
    have h' := term p s X 1
    have le : block F 0 X ≤ block F s X := by rw [split 0,split s]; exact add_le_add h (by simpa using h')
    exact (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => Nat.cast_nonneg _)).trans (by simpa [block,F] using le)

theorem attaining_pair (P A : Finset ℕ) (s X : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (sub : A ⊆ range X) :
    ∃ y ∈ box 1, ∃ z ∈ box 1, (∀ p ∈ P, (∑ k ∈ A, ((k+1).factorization p:ℝ)) ≤
      ∑ k ∈ range X, y k*(s+k+1).factorization p) ∧
    ∑ k ∈ range X, y k = (∑ k ∈ A, price P z (k+1)) -
      ∑ k ∈ range X, hinge 1 (price P z (s+k+1)) := by
  obtain ⟨y,hy,z,hz,feas,eqn⟩ := cover P (range X) (fun p => ∑ k ∈ A, ((k+1).factorization p:ℝ))
    (fun k p => (s+k+1).factorization p) (fun p pm => valuation_capacity A s X p (hp p pm) sub)
  refine ⟨y,hy,z,hz,feas,?_⟩
  have swap : (∑ k ∈ A, price P z (k+1)) = ∑ p ∈ P, z p*∑ k ∈ A, ((k+1).factorization p:ℝ) := by
    simp only [price,mul_sum]; rw [sum_comm]
  rw [swap]
  exact eqn

#print axioms attaining_pair

#print axioms cover

#print axioms saddle
end
end Erdos708.CoverDuality
