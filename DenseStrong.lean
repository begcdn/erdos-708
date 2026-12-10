module

public import DensePeriodic
public import DensePowerTail
public import DenseWeakPrices

@[expose] public section

namespace Erdos708.DenseStrong
open Finset DensePeriodic DensePowerTail DenseVariance DenseWeakPrices HalfSample DivisorIntervalTransfer
open OversizedPartner SparsePairTransfer
noncomputable section

def truncated (p K n : ℕ) := ∑ j ∈ range K, mult (p^(j+1)) n

theorem truncated_eq (p K n : ℕ) (pp : Nat.Prime p) (nz : n ≠ 0) :
    truncated p K n = (min K (n.factorization p) : ℕ) := by
  have eqn : (range K).filter (fun j => p^(j+1) ∣ n) = range (min K (n.factorization p)) := by
    ext j; simp only [mem_filter,mem_range,pp.pow_dvd_iff_le_factorization nz,lt_min_iff]; omega
  simp [truncated,mult,eqn]

theorem strong (M ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, ∀ (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (μ : ℝ),
      0 ≤ μ → μ ≤ 8 → reciprocal P ≤ M → (∀ p ∈ P, Nat.Prime p ∧ p ≤ X) →
      (∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) →
      block (fun n => hinge 2 (μ+price P z n)) 0 X ≤
        block (fun n => hinge 1 (μ+price P z n)) s X + ε*X+C := by
  classical
  let Y := 1+⌈3/ε⌉₊
  let K := 1+⌈3*(Y+1:ℝ)/ε⌉₊
  let Q := (Y.factorial)^K
  have yp : 0 < Y := by dsimp [Y]; omega
  have kp : 0 < K := by dsimp [K]; omega
  have qp : 0 < Q := pow_pos (Nat.factorial_pos _) _
  have ylarge : 3 ≤ ε*Y := by
    have h := (div_le_iff₀ he).mp (Nat.le_ceil (3/ε))
    dsimp [Y]; push_cast; linarith
  have klarge : 3*((Y:ℝ)+1) ≤ ε*2^K := by
    have h := (div_le_iff₀ he).mp (Nat.le_ceil (3*((Y:ℝ)+1)/ε))
    have kbig : (K:ℝ) ≤ 2^K := by exact_mod_cast (Nat.lt_pow_self (a:=2) (n:=K) (by decide)).le
    have kc := mul_le_mul_of_nonneg_left kbig he.le
    dsimp [K] at kc; push_cast at kc; dsimp [K]; linarith
  obtain ⟨C,transfer⟩ := background M (ε/3) (8+(Y+1:ℝ)*K) Q (by positivity) (by positivity) qp
  refine ⟨C,?_⟩
  intro P z s X μ mn mu mass pp hz
  let S := P.filter (· ≤ Y)
  let B := P \ S
  have sp : S ⊆ P := filter_subset ..
  have bp : B ⊆ P := sdiff_subset
  let u := fun n => μ+∑ p ∈ S, z p*truncated p K n
  let w := fun n => u n + distinctPrice B z n
  have sc : S.card ≤ Y+1 := (card_le_card (show S ⊆ range (Y+1) from fun p hp =>
    mem_range.mpr (by have := (mem_filter.mp hp).2; omega))).trans_eq (card_range _)
  have bounds (p n) : 0 ≤ truncated p K n ∧ truncated p K n ≤ K := by
    unfold truncated
    constructor
    · apply sum_nonneg; intro j _; unfold mult; split <;> norm_num
    · calc
        _ ≤ ∑ _j ∈ range K, (1:ℝ) := sum_le_sum fun j _ => by unfold mult; split <;> norm_num
        _ = _ := by simp
  have ub (n) : 0 ≤ u n ∧ u n ≤ 8+(Y+1:ℝ)*K := by
    have cap := sum_le_sum (s:=S) (fun p pm => mul_le_mul (hz p (sp pm)).2 (bounds p n).2 (bounds ..).1 zero_le_one)
    simp only [one_mul,sum_const,nsmul_eq_mul] at cap
    exact ⟨add_nonneg mn (sum_nonneg (fun p pm => mul_nonneg (hz p (sp pm)).1 (bounds ..).1)),
      add_le_add mu (cap.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sc) (Nat.cast_nonneg _)))⟩
  have per (n k) : u (n+k*Q) = u n := by
    dsimp [u,truncated]; congr 1
    apply sum_congr rfl; intro p pm; congr 1
    apply sum_congr rfl; intro j hj
    have dvd := dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (mem_range.mp hj)))
      (pow_dvd_pow_of_dvd (Nat.dvd_factorial (pp p (sp pm)).1.pos (mem_filter.mp pm).2) K)
    simp only [mult,Nat.dvd_add_left (dvd_trans dvd (dvd_mul_left Q k))]
  have trans := transfer B z u s X (by exact (sum_le_sum_of_subset_of_nonneg bp (fun p _ _ => by positivity)).trans mass)
    (fun p h => pp p (bp h)) (fun p h => hz p (bp h)) ub per
  let tail := fun (S : Finset ℕ) (j n : ℕ) => ∑ p ∈ S, ((n.factorization p-j:ℕ):ℝ)
  have lost (n : ℕ) (hn : n ≠ 0) : w n ≤ μ+price P z n ∧ μ+price P z n ≤ w n + tail S K n + tail B 1 n := by
    have eqn := sum_sdiff (f:=fun p => z p * (n.factorization p:ℝ)) sp
    change price B z n + price S z n = price P z n at eqn
    have piece (F : Finset ℕ) (fs : F ⊆ P) (j : ℕ) :
        let x := ∑ p ∈ F, z p*truncated p j n
        x ≤ price F z n ∧ price F z n ≤ x+tail F j n := by
      constructor
      · exact sum_le_sum (fun p h => mul_le_mul_of_nonneg_left (by rw [truncated_eq _ _ _ (pp p (fs h)).1 hn]; exact_mod_cast min_le_right ..) (hz p (fs h)).1)
      · dsimp only [tail]; rw [←sum_add_distrib]
        apply sum_le_sum; intro p h
        rw [truncated_eq _ _ _ (pp p (fs h)).1 hn]
        have ar : (n.factorization p:ℝ) = min j (n.factorization p) + ((n.factorization p-j:ℕ):ℝ) := by exact_mod_cast (show n.factorization p = min j (n.factorization p)+(n.factorization p-j) by omega)
        have h1 := mul_le_mul_of_nonneg_right (hz p (fs h)).2 (Nat.cast_nonneg (n.factorization p-j) (α:=ℝ))
        linarith only [congrArg (fun a : ℝ => z p*a) ar,h1]
    have b1 := piece B bp 1
    have sK := piece S sp K
    have single (p) : truncated p 1 n = mult p n := by simp [truncated]
    simp only [single] at b1
    dsimp [w,u,distinctPrice]
    constructor <;> linarith only [eqn,b1.1,b1.2,sK.1,sK.2]
  have boundS (p) (hp : p ∈ S) : block (fun n => ((n.factorization p - K:ℕ):ℝ)) 0 X ≤ X/(2:ℝ)^K := by
    apply (copies p K X (pp p (sp hp)).1).trans
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    have pr : (2:ℝ) ≤ p := by exact_mod_cast (pp p (sp hp)).1.two_le
    exact (by simpa using mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) pr K) (by linarith : (1:ℝ)≤p-1) zero_le_one (by positivity))
  have tailS : block (tail S K) 0 X ≤ (Y+1:ℝ)*(X/2^K) := by
    unfold block tail; rw [sum_comm]
    have h := sum_le_sum boundS
    simp only [sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sc) (by positivity))
  have tailB : block (tail B 1) 0 X ≤ (X:ℝ)/Y := by
    unfold block tail; rw [sum_comm]
    exact repeats B X Y yp (fun p h => ⟨(pp p (bp h)).1,lt_of_not_ge fun le =>
      (mem_sdiff.mp h).2 (mem_filter.mpr ⟨bp h,le⟩),(pp p (bp h)).2⟩)
  have ref := sum_le_sum (s:=range X) (fun k _ => (show hinge 2 (μ+price P z (0+k+1)) ≤
      hinge 2 (w (0+k+1)) + tail S K (0+k+1)+tail B 1 (0+k+1) by
    have h := (lost (0+k+1) (by omega)).2
    have pos (F j) : 0 ≤ tail F j (0+k+1) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    unfold hinge; apply max_le <;> linarith [le_max_left (w (0+k+1)-2) 0,le_max_right (w (0+k+1)-2) 0,pos S K,pos B 1]))
  have target := sum_le_sum (s:=range X) (fun k _ =>
    max_le_max_right 0 (sub_le_sub_right (lost (s+k+1) (by omega)).1 1))
  have yerr : (X:ℝ)/Y ≤ (ε/3)*X := by
    apply (div_le_iff₀ (by exact_mod_cast yp : (0:ℝ)<Y)).mpr; linarith only [mul_le_mul_of_nonneg_right ylarge (Nat.cast_nonneg X)]
  have kerr : ((Y:ℝ)+1)*(X/2^K) ≤ (ε/3)*X := by
    rw [←mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right klarge (Nat.cast_nonneg X)]
  change block (fun n => hinge 2 (w n)) 0 X ≤ block (fun n => hinge 1 (w n)) s X + _ + _ at trans
  change block (fun n => hinge 1 (w n)) s X ≤ block (fun n => hinge 1 (μ+price P z n)) s X at target
  simp only [sum_add_distrib] at ref
  unfold block at tailS tailB trans target ⊢
  linarith only [ref,trans,target,tailS,tailB,yerr,kerr]

#print axioms strong
end
end Erdos708.DenseStrong
