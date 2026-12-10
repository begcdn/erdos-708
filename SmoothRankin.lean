module

public import SmoothBandExpansion
public import Mathlib.NumberTheory.EulerProduct.Basic

@[expose] public section

namespace Erdos708.SmoothRankin
open Finset DivisorIntervalTransfer SparsePairTransfer
noncomputable section

/-- Count log p on the first Y multiples. The product of the distinct
dividing primes at a site n divides n. -/
theorem log_mass (P : Finset ℕ) (Y : ℕ) (yp : 0<Y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y) :
    ∑ p ∈ P, Real.log p / p ≤ 2*Real.log Y := by
  have term (p) (pm : p ∈ P) :
      (Y:ℝ)/p ≤ 2*block (mult p) 0 Y := by
    change _ ≤ 2*block (fun n => if p ∣ n then 1 else 0) 0 Y
    rw [initial_block,mul_one]
    have pos := (hp p pm).1.pos
    have div : 1 ≤ Y/p := (Nat.le_div_iff_mul_le pos).mpr (by simpa using (hp p pm).2)
    apply (div_le_iff₀ (by exact_mod_cast pos)).mpr
    exact_mod_cast (show Y ≤ 2*(Y/p)*p by nlinarith only [(Nat.lt_mul_div_succ Y pos).le,Nat.mul_le_mul_left p div])
  have site (n : ℕ) (hn : 0<n) (ny : n≤Y) :
      ∑ p ∈ P, Real.log p * mult p n ≤ Real.log Y := by
    let F := P.filter (fun p => p ∣ n)
    have prime (p) (pm : p ∈ F) := (hp p (mem_filter.mp pm).1).1
    have dv := prod_primes_dvd n (fun p pm => (prime p pm).prime) (fun p pm => (mem_filter.mp pm).2)
    have idn : ∑ p ∈ P, Real.log p * mult p n = ∑ p ∈ F, Real.log p := by
      simp [F,sum_filter,mult,mul_ite]
    rw [idn,←Real.log_prod (f:=fun p : ℕ => (p:ℝ)) (fun p pm => (by exact_mod_cast (prime p pm).ne_zero : (p:ℝ) ≠ 0))]
    apply Real.log_le_log (prod_pos fun p pm => by exact_mod_cast (prime p pm).pos)
    rw [←Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hn dv).trans ny
  have bound := sum_le_sum (s:=range Y) (fun k hk => site (0+k+1) (by omega) (by have := mem_range.mp hk; omega))
  simp only [sum_const,nsmul_eq_mul,card_range] at bound
  rw [sum_comm] at bound
  have estimates := sum_le_sum (fun p pm => mul_le_mul_of_nonneg_left (term p pm)
    (Real.log_nonneg (x:=(p:ℝ)) (by exact_mod_cast (hp p pm).1.one_le)))
  have rhs : ∑ p ∈ P, Real.log p * (2*block (mult p) 0 Y) =
      2*(∑ p ∈ P, ∑ k ∈ range Y, Real.log p*mult p (0+k+1)) := by
    simp only [block,←mul_sum]; ring_nf; rw [sum_mul]
  rw [rhs] at estimates
  apply le_of_mul_le_mul_left (a:=(Y:ℝ)) _ (by exact_mod_cast yp)
  rw [mul_sum]
  calc
    _ = ∑ p ∈ P, Real.log p*((Y:ℝ)/p) := by apply sum_congr rfl; intro p _; ring
    _ ≤ _ := by linarith only [estimates,bound]

def mass (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ))

/-- The local geometric-series factor after multiplying by the zero-exponent
probability. The logarithmic tilt is u=t log(p). -/
private theorem local_factor (p u : ℝ) (p2 : 2≤p) (un : 0≤u) (us : u≤1/4) :
    (1-1/p)/(1-Real.exp u/p) ≤ Real.exp (8*u/p) := by
  have pp : 0<p := by linarith
  have eu := Real.exp_bound_div_one_sub_of_interval un (by linarith)
  have e : Real.exp u ≤ 1+2*u := by
    apply eu.trans
    apply (div_le_iff₀ (by linarith : 0<1-u)).mpr
    nlinarith [mul_nonneg un (show 0≤1-2*u by linarith)]
  have ed : Real.exp u/p ≤ 3/4 := (div_le_iff₀ pp).mpr (by linarith)
  have d : 0 < 1-Real.exp u/p := by linarith
  have idn : (1-1/p)/(1-Real.exp u/p) = 1 + ((Real.exp u-1)/p)/(1-Real.exp u/p) := by
    apply (div_eq_iff d.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ d.ne']; ring
  rw [idn]
  apply le_trans _ (Real.add_one_le_exp _)
  have h : (Real.exp u-1)/p ≤ (8*u/p)*(1-Real.exp u/p) := by
    have m := mul_le_mul_of_nonneg_left (show 1/4 ≤ 1-Real.exp u/p by linarith)
      (show 0≤8*u/p by positivity)
    apply (div_le_div_of_nonneg_right (show Real.exp u-1 ≤ 2*u by linarith) pp.le).trans
    convert m using 1; ring
  linarith only [(div_le_iff₀ d).mpr h]

theorem euler_moment (P : Finset ℕ) (Y : ℕ) (yp : 0<Y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y) (t : ℝ) (tn : 0≤t)
    (scale : t*Real.log Y ≤ 1/4) :
    (∏ p ∈ P, (1-1/(p:ℝ))/(1-Real.exp (t*Real.log p)/p)) ≤ Real.exp 4 := by
  have est (p) (pm : p ∈ P) := local_factor p (t*Real.log p)
    (by exact_mod_cast (hp p pm).1.two_le)
    (mul_nonneg tn (Real.log_nonneg (x:=(p:ℝ)) (by exact_mod_cast (hp p pm).1.one_le)))
    ((mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (hp p pm).1.pos)
      (by exact_mod_cast (hp p pm).2)) tn).trans scale)
  have nn (p) (pm : p ∈ P) :
      0≤ (1-1/(p:ℝ))/(1-Real.exp (t*Real.log p)/p) := by
    have pp : (0:ℝ)<p := by exact_mod_cast (hp p pm).1.pos
    have us := (mul_le_mul_of_nonneg_left (Real.log_le_log pp (by exact_mod_cast (hp p pm).2)) tn).trans scale
    have ep := Real.exp_bound_div_one_sub_of_interval
      (mul_nonneg tn (Real.log_nonneg (x:=(p:ℝ)) (by exact_mod_cast (hp p pm).1.one_le))) (by linarith : t*Real.log p<1)
    have two : (2:ℝ) ≤ p := by exact_mod_cast (hp p pm).1.two_le
    apply div_nonneg (by rw [sub_nonneg,div_le_one pp]; linarith)
    apply sub_nonneg.mpr ((div_le_one pp).mpr (ep.trans _))
    apply (div_le_iff₀ (by linarith : 0 < 1-t*Real.log p)).mpr
    nlinarith [mul_le_mul_of_nonneg_right two (show 0≤1-t*Real.log p by linarith)]
  apply (prod_le_prod₀ nn est).trans
  rw [←Real.exp_sum,Real.exp_le_exp]
  have eqn : ∑ p ∈ P, 8*(t*Real.log p)/p = (8*t)*∑ p ∈ P, Real.log p/p := by
    rw [mul_sum]; apply sum_congr rfl; intro p _; ring
  rw [eqn]
  nlinarith only [mul_le_mul_of_nonneg_left (log_mass P Y yp hp) tn,scale]

/-- The Euler product is the moment of the full countable model on smooth
parts, with all prime exponents allowed. -/
theorem smooth_series (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (t : ℝ) (ht : t<1) :
    HasSum (fun n : Nat.factoredNumbers P => mass P*((n.val:ℝ)^(t-1)))
      (∏ p ∈ P, (1-1/(p:ℝ))/(1-Real.exp (t*Real.log p)/p)) := by
  let f := fun n : ℕ => (n:ℝ)^(t-1)
  have eqn (p j : ℕ) : f (p^j) = (f p)^j := by
    simp only [f,Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg _),
      ←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    rw [mul_comm]
  have geom (p : ℕ) (pr : Nat.Prime p) : 0 ≤ f p ∧ f p < 1 :=
    ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast pr.one_lt) (by linarith)⟩
  have fact := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f:=f) (by simp [f]) (fun {m n} _ => by simp [f,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)])
    (fun {p} pr => by
      simp only [eqn,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (geom p pr).1 _)]
      exact summable_geometric_of_lt_one (geom p pr).1 (geom p pr).2) P
  have h := fact.2.mul_left (mass P)
  have primes : P.filter Nat.Prime = P := filter_true_of_mem hp
  rw [primes] at h
  suffices eqprod : (∏ p ∈ P, (1-1/(p:ℝ))/(1-Real.exp (t*Real.log p)/p)) =
      mass P * ∏ p ∈ P, ∑' j : ℕ, f (p^j) by rw [eqprod]; exact h
  unfold mass
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p pm
  have pp : 0 < (p:ℝ) := by exact_mod_cast (hp p pm).pos
  simp only [eqn,tsum_geometric_of_lt_one (geom p (hp p pm)).1 (geom p (hp p pm)).2]
  simp [f,Real.rpow_sub_one pp.ne',Real.rpow_def_of_pos pp,div_eq_mul_inv,mul_comm]

theorem total_probability (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    HasSum (fun n : Nat.factoredNumbers P => mass P/(n.val:ℝ)) 1 := by
  have eqn (p) (pm : p ∈ P) : (1:ℝ)-1/p ≠ 0 := by
    have a : (1:ℝ)<p := by exact_mod_cast (hp p pm).one_lt
    exact ne_of_gt (sub_pos.mpr ((div_lt_one (by linarith : 0<(p:ℝ))).mpr a))
  have h := smooth_series P hp 0 (by norm_num)
  simp only [zero_sub,Real.rpow_neg_one,zero_mul,Real.exp_zero] at h
  have prod : (∏ p ∈ P, (1-1/(p:ℝ))/(1-1/(p:ℝ))) = 1 :=
    prod_eq_one (fun p pm => div_self (eqn p pm))
  rw [prod] at h
  simpa only [div_eq_mul_inv] using h

theorem tail (P : Finset ℕ) (Y : ℕ) (yp : 0<Y) (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y)
    (t T : ℝ) (tn : 0≤t) (ht : t<1) (scale : t*Real.log Y ≤ 1/4) (tp : 0<T) :
    (∑' n : Nat.factoredNumbers P, if T ≤ (n.val:ℝ) then mass P/(n.val:ℝ) else 0)
      ≤ Real.exp 4 / T^t := by
  have pr := fun p pm => (hp p pm).1
  have norm := total_probability P pr
  have mom := smooth_series P pr t ht
  have mn : 0 ≤ mass P := prod_nonneg fun p pm => sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (hp p pm).1.pos)).mpr (by exact_mod_cast (hp p pm).1.one_le))
  let tailTerm := fun n : Nat.factoredNumbers P => if T ≤ (n.val:ℝ) then mass P/(n.val:ℝ) else 0
  have nn (n : Nat.factoredNumbers P) : 0 < (n.val:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp n.property).1
  have summ : Summable tailTerm := Summable.of_nonneg_of_le
    (fun n => by dsimp [tailTerm]; split <;> positivity)
    (fun n => by dsimp [tailTerm]; split <;> first | rfl | positivity) norm.summable
  have point (n : Nat.factoredNumbers P) : T^t*tailTerm n ≤ mass P*(n.val:ℝ)^(t-1) := by
    dsimp [tailTerm]
    rw [Real.rpow_sub_one (nn n).ne']
    split_ifs with h
    · have est := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow tp.le h tn)
        (div_nonneg mn (nn n).le)
      linarith only [show T^t*(mass P/(n.val:ℝ)) ≤ mass P*((n.val:ℝ)^t/n.val) by
        simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using est]
    · rw [mul_zero]; positivity
  have bound := (summ.mul_left (T^t)).tsum_le_tsum point mom.summable
  rw [tsum_mul_left,mom.tsum_eq] at bound
  apply (le_div_iff₀ (Real.rpow_pos_of_pos tp t)).mpr
  rw [mul_comm]
  exact bound.trans (euler_moment P Y yp hp t tn scale)

theorem cube_root_tail (P : Finset ℕ) (Y : ℕ) (hy : 2≤Y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y) (H : ℝ) (hH : 0<H) :
    (∑' n : Nat.factoredNumbers P, if H^(1/3:ℝ) ≤ (n.val:ℝ) then mass P/(n.val:ℝ) else 0)
      ≤ Real.exp (4-Real.log H/(12*Real.log Y)) := by
  have ly : 1/4 < Real.log Y := by
    apply (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0<Y))).mpr
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : 0≤(1/4:ℝ)) (by norm_num)
    have yr : (2:ℝ) ≤ Y := by exact_mod_cast hy
    norm_num at h; linarith
  let t := 1/(4*Real.log Y)
  have den : 0 < 4*Real.log Y := by linarith
  have sm : t < 1 := (div_lt_one den).mpr (by linarith)
  have scale : t*Real.log Y ≤ 1/4 := by dsimp [t]; field_simp; linarith
  apply (tail P Y (by omega) hp t _ (by dsimp [t]; positivity) sm scale (Real.rpow_pos_of_pos hH _)).trans_eq
  rw [←Real.rpow_mul hH.le,Real.rpow_def_of_pos hH,←Real.exp_sub]
  congr 1
  dsimp [t]; ring

#print axioms cube_root_tail
#print axioms tail
#print axioms euler_moment
end
end Erdos708.SmoothRankin
