module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import PrimeAugmentation

@[expose] public section

namespace Erdos708.FractionalRounding
open Finset
noncomputable section

/-- Dependent valuation columns admit a perturbation which does not increase
the sum of the site weights. -/
private theorem direction (I P : Finset ℕ) (v : ℕ → ℕ → ℝ) (many : P.card < I.card) :
    ∃ g : ℕ → ℝ, (∀ p ∈ P, ∑ k ∈ I, g k*v k p = 0) ∧ (∑ k ∈ I, g k) ≤ 0 ∧
      ∃ k ∈ I, g k ≠ 0 := by
  classical
  let col : I → P → ℝ := fun k p => v k p
  have dep : ¬LinearIndependent ℝ col := by
    intro h
    have le := h.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using many.not_ge (by simpa using le)
  obtain ⟨f,null,k,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  let g := Subtype.val.extend f (fun _ => (0:ℝ))
  have cancel (p) (hp : p ∈ P) : ∑ k ∈ I, g k*v k p = 0 := by
    rw [←sum_attach]
    have h := congrFun null (⟨p,hp⟩ : P)
    simpa [g,Subtype.val_injective.extend_apply,col,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  have nonzero : g k ≠ 0 := by simpa [g,Subtype.val_injective.extend_apply] using nz
  by_cases h : (∑ k ∈ I, g k) ≤ 0
  · exact ⟨g,cancel,h,k,k.2,nonzero⟩
  · refine ⟨fun i => -g i,fun p hp => ?_,?_,k,k.2,neg_ne_zero.mpr nonzero⟩
    · simp only [neg_mul,sum_neg_distrib,cancel p hp,neg_zero]
    · rw [sum_neg_distrib]; linarith

/-- Move along a cost-nonincreasing kernel direction until a coordinate reaches
an endpoint. Existing endpoints may give step size zero. -/
private theorem endpoint (I : Finset ℕ) (y g : ℕ → ℝ)
    (box : ∀ k ∈ I, 0 ≤ y k ∧ y k ≤ 1) (nz : ∃ k ∈ I, g k ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ k ∈ I, 0 ≤ y k+t*g k ∧ y k+t*g k ≤ 1) ∧
      ∃ k ∈ I, y k+t*g k=0 ∨ y k+t*g k=1 := by
  classical
  let step := fun k => if 0 < g k then (1-y k)/g k else y k/(-g k)
  let F := I.filter (fun k => g k ≠ 0)
  obtain ⟨i,hi,gi⟩ := nz
  have ne : F.Nonempty := ⟨i,mem_filter.mpr ⟨hi,gi⟩⟩
  obtain ⟨a,ha,lo⟩ := F.exists_min_image step ne
  obtain ⟨ai,ag⟩ := mem_filter.mp ha
  have tpos : 0 ≤ step a := by
    dsimp [step]; split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr (box a ai).2) h.le
    · exact div_nonneg (box a ai).1 (by linarith)
  refine ⟨step a,tpos,?_,a,ai,?_⟩
  · intro k hk
    obtain ⟨pos,cap⟩ := box k hk
    rcases lt_trichotomy 0 (g k) with up | zero | down
    · have lt := lo k (mem_filter.mpr ⟨hk,up.ne'⟩)
      rw [show step k = (1-y k)/g k by simp [step,up]] at lt
      exact ⟨add_nonneg pos (mul_nonneg tpos up.le),by linarith [(le_div_iff₀ up).mp lt]⟩
    · simpa [←zero] using box k hk
    · have lt := lo k (mem_filter.mpr ⟨hk,down.ne⟩)
      rw [show step k = y k/(-g k) by simp [step,down.not_gt]] at lt
      exact ⟨by linarith [(le_div_iff₀ (neg_pos.mpr down)).mp lt],
        by linarith [mul_nonpos_of_nonneg_of_nonpos tpos down.le]⟩
  · dsimp [step]; split_ifs with h
    · right; field_simp; ring
    · left; field_simp; ring

/-- Nonnegative moment constraints can be rounded upward at additive cost at
most their number. -/
theorem round_up (I P : Finset ℕ) (v : ℕ → ℕ → ℝ) (y : ℕ → ℝ)
    (box : ∀ k ∈ I, 0 ≤ y k ∧ y k ≤ 1) (nn : ∀ k ∈ I, ∀ p ∈ P, 0 ≤ v k p) :
    ∃ S ⊆ I, (S.card:ℝ) ≤ (∑ k ∈ I, y k) + P.card ∧
      ∀ p ∈ P, (∑ k ∈ I, y k*v k p) ≤ ∑ k ∈ S, v k p := by
  classical
  induction I using Finset.strongInductionOn generalizing y with
  | _ I ih =>
    by_cases few : I.card ≤ P.card
    · exact ⟨I,Subset.rfl,by linarith [sum_nonneg (fun k hk => (box k hk).1),
        show (I.card:ℝ) ≤ P.card by exact_mod_cast few],fun p hp => sum_le_sum fun k hk =>
        (mul_le_mul_of_nonneg_right (box k hk).2 (nn k hk p hp)).trans_eq (one_mul _)⟩
    obtain ⟨g,ker,cost,nz⟩ := direction I P v (by omega)
    obtain ⟨t,tp,boxed,k,hk,last⟩ := endpoint I y g box nz
    let w := fun i => y i+t*g i
    have cheaper : ∑ i ∈ I, w i ≤ ∑ i ∈ I, y i := by
      simp only [w,sum_add_distrib,←mul_sum]
      linarith [mul_nonpos_of_nonneg_of_nonpos tp cost]
    have same (p) (hp : p ∈ P) : (∑ i ∈ I, w i*v i p) = ∑ i ∈ I, y i*v i p := by
      simp [w,add_mul,mul_assoc,sum_add_distrib,←mul_sum,ker p hp]
    obtain ⟨S,sub,budget,pay⟩ := ih (I.erase k) (erase_ssubset hk) w
      (fun i hi => boxed i (mem_of_mem_erase hi)) (fun i hi => nn i (mem_of_mem_erase hi))
    have split := sum_erase_add I w hk
    have fresh : k ∉ S := fun h => notMem_erase _ _ (sub h)
    rcases last with zero | one
    · change w k = 0 at zero
      refine ⟨S,sub.trans (erase_subset ..),by linarith,fun p hp => ?_⟩
      have idn := sum_erase_add I (fun i => w i*v i p) hk
      rw [zero,zero_mul,add_zero,same p hp] at idn
      exact idn ▸ pay p hp
    · change w k = 1 at one
      refine ⟨insert k S,insert_subset hk (sub.trans (erase_subset ..)),?_,fun p hp => ?_⟩
      · rw [card_insert_of_notMem fresh,Nat.cast_add_one]; linarith
      · have idn := sum_erase_add I (fun i => w i*v i p) hk
        rw [one,one_mul,same p hp] at idn
        rw [sum_insert fresh,←idn]
        linarith only [pay p hp]

#print axioms round_up
end
end Erdos708.FractionalRounding
