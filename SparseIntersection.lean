module

public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Erdos708.SparseIntersection
open Finset

/-- A family of retained incidences bounds the witness mass on a shifted block.
A witness may use its own eligibility predicate. -/
theorem retained_mass (H sites : Finset ℕ) (hits : ℕ → Finset ℕ) (scale : ℝ)
    (B : ℕ) (inside : ∀ h ∈ H, hits h ⊆ sites)
    (many : ∀ h ∈ H, scale / h ≤ (hits h).card)
    (few : ∀ x ∈ sites, (H.filter (fun h => x ∈ hits h)).card ≤ B) :
    scale * (∑ h ∈ H, (1:ℝ)/h) ≤ sites.card * (B:ℝ) := by
  calc
    _ ≤ ∑ h ∈ H, ((hits h).card:ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun h hh => by simpa [div_eq_mul_inv] using many h hh
    _ = ∑ h ∈ H, ∑ x ∈ sites, if x ∈ hits h then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro h hh
      have eqs : sites.filter (fun x => x ∈ hits h) = hits h := by
        ext x
        simp only [mem_filter]
        exact ⟨And.right,fun hx => ⟨inside h hh hx,hx⟩⟩
      rw [←sum_filter,eqs]
      simp
    _ = ∑ x ∈ sites, ∑ h ∈ H, if x ∈ hits h then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _x ∈ sites, (B:ℝ) := by
      apply sum_le_sum
      intro x hx
      simpa [←sum_filter] using (show ((H.filter (fun h => x ∈ hits h)).card:ℝ) ≤ B by exact_mod_cast few x hx)
    _ = _ := by simp

/-- Reciprocal mass of witnesses divisible by j, normalized by j. -/
noncomputable def mass (H : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ h ∈ H, if j ∣ h then (j:ℝ)/h else 0

/-- Total intersection weight at e for witnesses whose gcd has small mass. -/
noncomputable def loss (H : Finset ℕ) (e : ℕ) (u : ℝ) : ℝ :=
  ∑ h ∈ H, if mass H (e.gcd h) < u then (e.gcd h:ℝ)/h else 0

theorem loss_le (H : Finset ℕ) {e : ℕ} (he : e ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    loss H e u ≤ e.divisors.card * u := by
  let w := fun j h : ℕ => if mass H j < u ∧ j ∣ h then (j:ℝ)/h else 0
  calc
    loss H e u ≤ ∑ h ∈ H, ∑ j ∈ e.divisors, w j h := by
      apply sum_le_sum
      intro h _
      by_cases small : mass H (e.gcd h) < u
      · simp only [small,if_true]
        have hm := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left e h, he⟩
        have hs := single_le_sum (f:=fun j => w j h)
          (fun j _ => by dsimp [w]; split <;> positivity) hm
        simpa only [w,small,Nat.gcd_dvd_right,true_and,if_true,and_self] using hs
      · simp only [small,if_false]
        exact sum_nonneg fun j _ => by dsimp [w]; split <;> positivity
    _ = ∑ j ∈ e.divisors, ∑ h ∈ H, w j h := sum_comm
    _ ≤ ∑ _j ∈ e.divisors, u := by
      apply sum_le_sum
      intro j _
      by_cases hj : mass H j < u
      · simp only [w,hj,true_and]; exact hj.le
      · simpa [w,hj] using hu
    _ = _ := by simp

/-- One gcd step, summed over all heavy divisors in any finite search set.
The input K bounds divisor counts only on witnesses. -/
theorem weighted_step (H E : Finset ℕ) (hp : ∀ h ∈ H, 0 < h)
    (ep : ∀ e ∈ E, 0 < e) (K : ℕ) (hk : ∀ h ∈ H, h.divisors.card ≤ K)
    {t u : ℝ} (hu : 0 ≤ u) :
    t * (∑ e ∈ E, if t ≤ mass H e then loss H e u / e else 0)
      ≤ K^2 * u * (∑ h ∈ H, (1:ℝ)/h) := by
  let f := fun e h : ℕ => if e ∣ h then loss H e u / h else 0
  have nonneg (e : ℕ) : 0 ≤ loss H e u := by
    unfold loss
    exact sum_nonneg fun h _ => by split <;> positivity
  calc
    _ ≤ ∑ e ∈ E, ∑ h ∈ H, f e h := by
      rw [mul_sum]
      apply sum_le_sum
      intro e he
      by_cases heavy : t ≤ mass H e
      · simp only [heavy,if_true]
        calc
          _ ≤ mass H e * (loss H e u / e) := mul_le_mul_of_nonneg_right heavy (div_nonneg (nonneg e) (by positivity))
          _ = _ := by
            unfold mass
            rw [sum_mul]
            apply sum_congr rfl
            intro h hh
            by_cases hd : e ∣ h
            · simp [f,hd]; field_simp [Nat.ne_of_gt (ep e he),Nat.ne_of_gt (hp h hh)]
            · simp [f,hd]
      · simp only [heavy,if_false,mul_zero]
        apply sum_nonneg
        intro h _
        dsimp [f]
        split
        · exact div_nonneg (nonneg e) (by positivity)
        · exact le_rfl
    _ = ∑ h ∈ H, ∑ e ∈ E, f e h := sum_comm
    _ ≤ ∑ h ∈ H, (K:ℝ)^2 * u * (1/h) := by
      apply sum_le_sum
      intro h hh
      have pos := hp h hh
      let D := E.filter (fun e => e ∣ h)
      have sub : D ⊆ h.divisors := fun e he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,pos.ne'⟩
      have hc : D.card ≤ K := (card_le_card sub).trans (hk h hh)
      calc
        _ = ∑ e ∈ D, loss H e u / h := by simp [D,f,sum_filter]
        _ ≤ ∑ _e ∈ D, (K:ℝ)*u/h := by
          apply sum_le_sum
          intro e he
          have hd := (mem_filter.mp he).2
          have small : e.divisors ⊆ h.divisors := fun d hm =>
            Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hm).1 hd,pos.ne'⟩
          have bound : (e.divisors.card:ℝ) ≤ K := by exact_mod_cast (card_le_card small).trans (hk h hh)
          exact div_le_div_of_nonneg_right ((loss_le H (ep e (mem_filter.mp he).1).ne' hu).trans
            (mul_le_mul_of_nonneg_right bound hu)) (by positivity)
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          calc
            _ ≤ (K:ℝ)*(K*u/h) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
            _ = _ := by ring
    _ = _ := (mul_sum ..).symm

/-- Reciprocal mass of all possible heavy cores, irrespective of source or chain. -/
theorem core_mass (H G : Finset ℕ) (hp : ∀ h ∈ H, 0 < h) (gp : ∀ g ∈ G, 0 < g)
    (K : ℕ) (hk : ∀ h ∈ H, h.divisors.card ≤ K) (t : ℝ)
    (heavy : ∀ g ∈ G, t ≤ mass H g) :
    t * (∑ g ∈ G, (1:ℝ)/g) ≤ K * (∑ h ∈ H, (1:ℝ)/h) := by
  calc
    _ ≤ ∑ g ∈ G, mass H g * (1/g) := by
      rw [mul_sum]
      exact sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (heavy g hg) (by positivity)
    _ = ∑ g ∈ G, ∑ h ∈ H, if g ∣ h then (1:ℝ)/h else 0 := by
      apply sum_congr rfl
      intro g hg
      rw [mass,sum_mul]
      apply sum_congr rfl
      intro h _
      by_cases hd : g ∣ h <;> simp [hd,(gp g hg).ne',div_eq_mul_inv,mul_comm]
    _ = ∑ h ∈ H, ∑ g ∈ G, if g ∣ h then (1:ℝ)/h else 0 := sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro h hh
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have sub : G.filter (fun g => g ∣ h) ⊆ h.divisors :=
        fun g hg => Nat.mem_divisors.mpr ⟨(mem_filter.mp hg).2,(hp h hh).ne'⟩
      exact_mod_cast (card_le_card sub).trans (hk h hh)

private theorem card_union_real {ι : Type*} (F : Finset ι) (A : ι → Finset ℕ) :
    ((F.biUnion A).card : ℝ) ≤ ∑ i ∈ F, ((A i).card:ℝ) := by
  exact_mod_cast (card_biUnion_le (s:=F) (t:=A))

/-- Each index k represents the source integer k+1. -/
noncomputable def bad (X : ℕ) (H E : Finset ℕ) (t u : ℝ) : Finset ℕ := by
  classical
  exact E.biUnion fun e => H.biUnion fun h =>
    if t ≤ mass H e ∧ mass H (e.gcd h) < u then
      (range X).filter (fun k => e.lcm h ∣ k+1) else ∅

theorem bad_count (X : ℕ) (H E : Finset ℕ) (hp : ∀ h ∈ H, 0 < h)
    (ep : ∀ e ∈ E, 0 < e) (K : ℕ) (hk : ∀ h ∈ H, h.divisors.card ≤ K)
    {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    t * (bad X H E t u).card ≤ X * (K^2 * u * (∑ h ∈ H, (1:ℝ)/h)) := by
  classical
  let A := fun (e h : ℕ) => if t ≤ mass H e ∧ mass H (e.gcd h) < u then
    (range X).filter (fun k => e.lcm h ∣ k+1) else ∅
  have upper : ((bad X H E t u).card:ℝ) ≤
      X * ∑ e ∈ E, if t ≤ mass H e then loss H e u / e else 0 := by
    calc
      _ ≤ ∑ e ∈ E, ((H.biUnion (A e)).card:ℝ) := card_union_real E _
      _ ≤ ∑ e ∈ E, ∑ h ∈ H, ((A e h).card:ℝ) := sum_le_sum fun e _ => card_union_real H _
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro e he
        by_cases heavy : t ≤ mass H e
        · simp only [heavy,if_true,loss,sum_div,mul_sum]
          apply sum_le_sum
          intro h hh
          by_cases small : mass H (e.gcd h) < u
          · simp only [A,heavy,small,and_self,if_true,Nat.card_multiples]
            apply Nat.cast_div_le.trans
            have heh : (e.lcm h:ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos (ep e he) (hp h hh)).ne'
            have idn : (e.gcd h:ℝ) * (e.lcm h:ℝ) = (e:ℝ)*h := by exact_mod_cast Nat.gcd_mul_lcm e h
            apply le_of_eq
            field_simp [heh,(ep e he).ne',(hp h hh).ne']
            nlinarith only [congrArg (fun r : ℝ => X*r) idn]
          · simp [A,small]
        · simp [A,heavy]
  calc
    _ ≤ t * (X * ∑ e ∈ E, if t ≤ mass H e then loss H e u / e else 0) :=
      mul_le_mul_of_nonneg_left upper ht.le
    _ = X * (t * ∑ e ∈ E, if t ≤ mass H e then loss H e u / e else 0) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_step H E hp ep K hk hu) (by positivity)

/-- A source outside the exceptional set retains mass at the next gcd. -/
theorem good_step {X k e h : ℕ} {H : Finset ℕ} {t u : ℝ}
    (hk : k < X) (he : e ∣ k+1) (hh : h ∣ k+1) (member : h ∈ H)
    (heavy : t ≤ mass H e) (good : k ∉ bad X H (Icc 1 X) t u) :
    u ≤ mass H (e.gcd h) := by
  classical
  by_contra! small
  apply good
  have hE : e ∈ Icc 1 X := mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he (by omega),
    (Nat.le_of_dvd (by omega) he).trans (by omega)⟩
  refine mem_biUnion.mpr ⟨e,hE,mem_biUnion.mpr ⟨h,member,?_⟩⟩
  simp only [heavy,small,and_self,if_true,mem_filter,mem_range]
  exact ⟨hk,Nat.lcm_dvd he hh⟩

/-- Any chain of at most J intersections may be selected after seeing the source. -/
theorem chain_mass {X k J : ℕ} {H : Finset ℕ} (T : ℕ → ℝ)
    (hk : k < X) (good : ∀ i < J, k ∉ bad X H (Icc 1 X) (T i) (T (i+1)))
    (e : ℕ → ℕ) (h : ℕ → ℕ) (start : T 0 ≤ mass H (e 0))
    (div0 : e 0 ∣ k+1)
    (step : ∀ i < J, h i ∈ H ∧ h i ∣ k+1 ∧ e (i+1) = (e i).gcd (h i)) :
    ∀ i ≤ J, T i ≤ mass H (e i) ∧ e i ∣ k+1 := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨start,div0⟩
  | succ i ih =>
    intro hi
    obtain ⟨large, div⟩ := ih (by omega)
    obtain ⟨hm,dh,eq⟩ := step i (by omega)
    rw [eq]
    exact ⟨good_step hk div dh hm large (good i (by omega)),
      dvd_trans (Nat.gcd_dvd_left ..) div⟩

/-- With geometric thresholds, a single small exceptional set works for all chains. -/
theorem geometric_count (X J : ℕ) (H : Finset ℕ) (hp : ∀ h ∈ H, 0 < h)
    (K : ℕ) (hk : ∀ h ∈ H, h.divisors.card ≤ K) (r : ℝ) (hr : 0 < r) :
    (((range J).biUnion fun i => bad X H (Icc 1 X) (r^i) (r^(i+1))).card:ℝ) ≤
    J * (X * (K^2 * r * (∑ h ∈ H, (1:ℝ)/h))) := by
  apply (card_union_real (range J) _).trans
  calc
    _ ≤ ∑ _i ∈ range J, (X:ℝ) * (K^2*r*(∑ h ∈ H, (1:ℝ)/h)) := by
      apply sum_le_sum
      intro i _
      have ep (e : ℕ) (he : e ∈ Icc 1 X) : 0 < e := (mem_Icc.mp he).1
      have hb := bad_count X H (Icc 1 X) hp ep K hk (pow_pos hr i) (pow_nonneg hr.le (i+1))
      apply le_of_mul_le_mul_left (a:=r^i) _ (pow_pos hr i)
      exact hb.trans_eq (by rw [pow_succ]; ring)
    _ = _ := by simp

theorem witness_mass {H : Finset ℕ} {h : ℕ} (hh : h ∈ H) (hp : 0 < h) :
    1 ≤ mass H h := by
  have hs := single_le_sum (f:=fun n : ℕ => if h ∣ n then (h:ℝ)/n else 0)
    (fun n _ => by split <;> positivity) hh
  simpa [mass,hp.ne'] using hs

/-- The chosen gcd still has a prime factor when the last threshold exceeds total mass. -/
theorem surviving_prime {X k J : ℕ} {H : Finset ℕ} (T : ℕ → ℝ)
    (hk : k < X) (good : ∀ i < J, k ∉ bad X H (Icc 1 X) (T i) (T (i+1)))
    (e h : ℕ → ℕ) (start : T 0 ≤ 1) (member : e 0 ∈ H) (div0 : e 0 ∣ k+1)
    (step : ∀ i < J, h i ∈ H ∧ h i ∣ k+1 ∧ e (i+1) = (e i).gcd (h i))
    (endMass : (∑ n ∈ H, (1:ℝ)/n) < T J) :
    ∃ p, Nat.Prime p ∧ p ∣ e J := by
  have hm := start.trans (witness_mass member (Nat.pos_of_dvd_of_pos div0 (by omega)))
  have large := (chain_mass T hk good e h hm div0 step J le_rfl).1
  apply Nat.exists_prime_and_dvd
  intro one
  rw [one] at large
  exact endMass.not_ge (by simpa [mass] using large)

#print axioms core_mass
#print axioms surviving_prime
#print axioms geometric_count
#print axioms chain_mass
#print axioms bad_count
#print axioms weighted_step
end Erdos708.SparseIntersection
