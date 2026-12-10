module

public import WitnessRank
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace Erdos708.PrimeReciprocalBound
open Finset WitnessRank SparsePairTransfer

theorem mono {n m : ℕ} (h : n ≤ m) : primesTo n ⊆ primesTo m := by
  intro p hp
  obtain ⟨range,prime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp range).1,(mem_Icc.mp range).2.trans h⟩,prime⟩

theorem dyadic_step (j : ℕ) (hj : 0 < j) :
    reciprocal (primesTo (2^(j+1))) ≤ reciprocal (primesTo (2^j)) + 4/j := by
  let U : ℕ := 2^j
  let A := primesTo (2^(j+1)) \ primesTo U
  have logU : Real.log U = j*Real.log 2 := by simp [U,Real.log_pow]
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have posU : (0:ℝ) < U := by dsimp [U]; positivity
  have scale : 0 < (U:ℝ)*Real.log 2 := mul_pos posU l2
  have theta : (U:ℝ)*Real.log 2 * (j:ℝ)*reciprocal A ≤ Real.log 4 * (2^(j+1):ℕ) := by
    calc
      _ = ∑ p ∈ A, (U:ℝ)*Real.log 2*j*(1/p) := mul_sum ..
      _ ≤ ∑ p ∈ A, Real.log p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨u,notlow⟩ := mem_sdiff.mp hp
        have pr := (mem_filter.mp u).2
        have gt : U < p := lt_of_not_ge (fun h => notlow (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,h⟩,pr⟩))
        have gt' : (U:ℝ) ≤ p := by exact_mod_cast gt.le
        have a := Real.log_le_log posU gt'
        rw [logU] at a
        rw [←div_eq_mul_one_div,div_le_iff₀ (by exact_mod_cast pr.pos)]
        have lu : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast pr.one_le)
        linarith only [mul_le_mul_of_nonneg_left a posU.le,mul_le_mul_of_nonneg_right gt' lu]
      _ ≤ ∑ p ∈ Nat.primesLE (2^(j+1)), Real.log p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have up := mem_filter.mp (mem_sdiff.mp hp).1
          exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp up.1).2,up.2⟩
        · intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      _ ≤ _ := by
        rw [←Chebyshev.theta_eq_sum_primesLE_log]
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have four : Real.log 4 = 2*Real.log 2 := by simpa only [show (2:ℝ)^2 = 4 by norm_num,Nat.cast_ofNat] using Real.log_pow (2:ℝ) 2
  rw [four,pow_succ,Nat.cast_mul,Nat.cast_ofNat] at theta
  change _ ≤ 2*Real.log 2*((U:ℝ)*2) at theta
  have shell : reciprocal A ≤ 4/j := by
    apply (le_div_iff₀ (by exact_mod_cast hj)).mpr
    apply le_of_mul_le_mul_left (a:=(U:ℝ)*Real.log 2) _ scale
    linarith only [theta]
  have sub : primesTo U ⊆ primesTo (2^(j+1)) := mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
  have split := sum_sdiff (f:=fun p : ℕ => (1:ℝ)/p) sub
  change reciprocal A + reciprocal (primesTo U) = _ at split
  change _ ≤ reciprocal (primesTo U) + _
  unfold reciprocal at *
  linarith

theorem power_bound (j : ℕ) :
    reciprocal (primesTo (2^(j+1))) ≤ 1+4*(harmonic j:ℝ) := by
  induction j with
  | zero =>
    have f : primesTo 2 = {2} := by decide
    norm_num [f,reciprocal,harmonic]
  | succ j ih =>
    have step := dyadic_step (j+1) (by omega)
    have add : (harmonic (j+1):ℝ) = (harmonic j:ℝ) + 1/(j+1) := by
      simp [harmonic,sum_range_succ]
    rw [add]
    linarith only [ih,step,show 4*((1:ℝ)/(j+1)) = 4/((j+1:ℕ):ℝ) by push_cast; ring]

theorem prime_reciprocal (X : ℕ) (hx : 2 ≤ X) :
    reciprocal (primesTo X) ≤ 5 + 4*Real.log (Real.log X/Real.log 2) := by
  let j := Nat.log 2 X
  have jpos : 0 < j := Nat.log_pos_iff.mpr ⟨hx,by decide⟩
  have cover : X ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide) X).le
  have sub : reciprocal (primesTo X) ≤ reciprocal (primesTo (2^(j+1))) :=
    sum_le_sum_of_subset_of_nonneg (mono cover) (fun _ _ _ => by positivity)
  have hj : (2:ℝ)^j ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have m := Real.log_le_log (by positivity) hj
  rw [Real.log_pow] at m
  have lr := Real.log_le_log (by exact_mod_cast jpos) ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr m)
  linarith [power_bound j,harmonic_le_one_add_log j]

#print axioms prime_reciprocal
end Erdos708.PrimeReciprocalBound
