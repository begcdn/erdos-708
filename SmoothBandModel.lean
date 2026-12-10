module

public import SmoothBandSieve
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace Erdos708.SmoothBandModel
open SmoothBandSieve
noncomputable section

/-- Expectation of a function of the number of independent hits. -/
def avg : List ℝ → (ℕ → ℝ) → ℕ → ℝ
  | [], f, n => f n
  | x::xs, f, n => (1-x)*avg xs f n + x*avg xs f (n+1)

def valid (xs : List ℝ) := ∀ x ∈ xs, 0≤x ∧ x≤1/2

theorem mono (xs : List ℝ) (hx : valid xs) (f g : ℕ → ℝ) (le : ∀ n, f n ≤ g n) (n : ℕ) :
    avg xs f n ≤ avg xs g n := by
  induction xs generalizing n with
  | nil => exact le n
  | cons x xs ih =>
    have ok := hx x List.mem_cons_self
    have tail : valid xs := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih tail n) (by linarith))
      (mul_le_mul_of_nonneg_left (ih tail (n+1)) ok.1)

theorem scale (xs : List ℝ) (a : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    avg xs (fun k => a*f k) n = a*avg xs f n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [avg,ih]; ring

def miss (xs : List ℝ) := (xs.map (fun x => 1-x)).prod

theorem empty_mean (xs : List ℝ) (n : ℕ) :
    avg xs (fun k => (emptyHit k:ℝ)) n = if n=0 then miss xs else 0 := by
  induction xs generalizing n with
  | nil => cases n <;> simp [avg,emptyHit,miss]
  | cons x xs ih => cases n <;> simp [avg,ih,miss]

theorem miss_lower (xs : List ℝ) (hx : valid xs) :
    Real.exp (-2*xs.sum) ≤ miss xs := by
  induction xs with
  | nil => simp [miss]
  | cons x xs ih =>
    obtain ⟨xn,xt⟩ := hx x List.mem_cons_self
    have tail := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have one : Real.exp (-(2*x)) ≤ 1-x := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have exp := Real.add_one_le_exp (2*x)
      nlinarith [mul_le_mul_of_nonneg_left exp (show 0 ≤ 1-x by linarith),
        mul_nonneg xn (show 0 ≤ 1-2*x by linarith)]
    rw [List.sum_cons,mul_add,Real.exp_add]
    exact mul_le_mul (by simpa using one) tail (Real.exp_pos _).le (by linarith)

theorem exponential_moment (xs : List ℝ) (hx : valid xs) (n : ℕ) :
    avg xs (fun k => (4:ℝ)^k) n ≤ 4^n * Real.exp (3*xs.sum) := by
  induction xs generalizing n with
  | nil => simp [avg]
  | cons x xs ih =>
    obtain ⟨xn,xt⟩ := hx x List.mem_cons_self
    have tail : valid xs := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have est := add_le_add (mul_le_mul_of_nonneg_left (ih tail n) (show 0≤1-x by linarith))
      (mul_le_mul_of_nonneg_left (ih tail (n+1)) xn)
    change (1-x)*_+x*_ ≤ _
    rw [List.sum_cons,mul_add,Real.exp_add]
    have ex := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3*x))
      (show 0 ≤ (4:ℝ)^n * Real.exp (3*xs.sum) by positivity)
    rw [pow_succ] at est
    nlinarith only [est,ex]

/-- Relative expected error at truncation degree h−1 in a band of mass ≤2. -/
theorem relative_tail (xs : List ℝ) (hx : valid xs) (mass : xs.sum ≤ 2) (h : ℕ) :
    avg xs (fun n => (n.choose h:ℝ)) 0 ≤ miss xs * (Real.exp 10 / 2^h) := by
  have coeff (n : ℕ) : (2:ℝ)^h*(n.choose h:ℝ) ≤ 4^n := by
    by_cases hn : h≤n
    · have a : (2:ℝ)^h ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
      have b : (n.choose h:ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow n h
      calc
        _ ≤ 2^n*2^n := mul_le_mul a b (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [←mul_pow]; norm_num
    · simp [Nat.choose_eq_zero_of_lt (by omega : n<h)]
  have m := (mono xs hx _ _ coeff 0).trans (exponential_moment xs hx 0)
  rw [scale] at m
  simp only [pow_zero,one_mul] at m
  have low := (Real.exp_le_exp.mpr (show -4 ≤ -2*xs.sum by linarith)).trans (miss_lower xs hx)
  have upper := Real.exp_le_exp.mpr (show 3*xs.sum ≤ 6 by linarith)
  have pay := mul_le_mul_of_nonneg_right low (Real.exp_pos 10).le
  rw [←Real.exp_add,show (-4:ℝ)+10=6 by norm_num] at pay
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [pay,upper,m]

def upperMean (xs : List ℝ) (k : ℕ) := avg xs (fun n => (upper n k : ℝ)) 0

def errorMean (xs : List ℝ) (k : ℕ) := avg xs (fun n => (n.choose (2*k+1):ℝ)) 0

def rate (k : ℕ) := Real.exp 10 / (2:ℝ)^(2*k+1)

/-- Product of upper means and the single-band corrections in the
independent model. Each successive band uses two more sieve degrees. -/
def model : List (List ℝ) → ℕ → ℝ × ℝ
  | [], _ => (1,0)
  | xs::bs, k =>
    let (u,e) := model bs (k+1)
    (upperMean xs k*u, errorMean xs k*u+upperMean xs k*e)

def noHits (bs : List (List ℝ)) := (bs.map miss).prod

private theorem rate_step (k : ℕ) : 4*rate (k+1) = rate k := by
  unfold rate
  rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add]
  ring

private theorem model_bounds (bs : List (List ℝ)) (k : ℕ)
    (ok : ∀ xs ∈ bs, valid xs ∧ xs.sum ≤ 2) :
    0 ≤ noHits bs ∧ noHits bs ≤ (model bs k).1 ∧
      (model bs k).2 ≤ (model bs k).1*(2*rate k) := by
  induction bs generalizing k with
  | nil => simp [noHits,model,rate]; positivity
  | cons xs bs ih =>
    obtain ⟨hx,mass⟩ := ok xs List.mem_cons_self
    obtain ⟨nn,lo,loss⟩ := ih (k+1) (fun ys hy => ok ys (List.mem_cons_of_mem _ hy))
    have above : miss xs ≤ upperMean xs k := by
      have m := mono xs hx (fun n => (emptyHit n:ℝ)) (fun n => (upper n k:ℝ))
        (fun n => by exact_mod_cast (band_bounds n k).2.1) 0
      simpa [empty_mean,upperMean] using m
    have mpos := (Real.exp_pos _).le.trans (miss_lower xs hx)
    have rpos : 0 ≤ rate k := by unfold rate; positivity
    have err := (relative_tail xs hx mass (2*k+1)).trans (mul_le_mul_of_nonneg_right above rpos)
    change errorMean xs k ≤ upperMean xs k * rate k at err
    have tpos := nn.trans lo
    have upos := mpos.trans above
    have pr := mul_nonneg upos tpos
    have sumrates : rate k + 2*rate (k+1) ≤ 2*rate k := by linarith [rate_step k]
    simp only [noHits,List.map_cons,List.prod_cons,model]
    refine ⟨mul_nonneg mpos nn,mul_le_mul above lo nn upos,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right err tpos,mul_le_mul_of_nonneg_left loss upos,
      mul_le_mul_of_nonneg_left sumrates pr]

/-- Relative lower bound uniform in the number of disjoint prime bands. -/
theorem independent_lower (bs : List (List ℝ)) (k : ℕ)
    (ok : ∀ xs ∈ bs, valid xs ∧ xs.sum ≤ 2) (cut : 2*rate k ≤ 1) :
    noHits bs*(1-2*rate k) ≤ (model bs k).1 - (model bs k).2 := by
  obtain ⟨_,lo,err⟩ := model_bounds bs k ok
  nlinarith only [err,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr cut)]

#print axioms independent_lower
#print axioms relative_tail
end
end Erdos708.SmoothBandModel
