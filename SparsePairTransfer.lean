module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import DivisorIntervalTransfer
public import HalfSampleHinge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Erdos708.SparsePairTransfer
open DivisorIntervalTransfer HalfSample Finset

/-- In a d-multiple retain precisely those sites whose multiplier avoids p and q. -/
def exactHit (d p q x : ℕ) : Prop := d ∣ x ∧ ¬d*p ∣ x ∧ ¬d*q ∣ x

instance (d p q x : ℕ) : Decidable (exactHit d p q x) := by unfold exactHit; infer_instance

noncomputable def mult (d x : ℕ) : ℝ := if d ∣ x then 1 else 0

theorem exact_expansion (d p q x : ℕ) (hd : 0 < d) (hc : p.Coprime q) :
    (if exactHit d p q x then (1:ℝ) else 0) =
      mult d x - mult (d*p) x - mult (d*q) x + mult (d*(p*q)) x := by
  by_cases h : d ∣ x
  · obtain ⟨k,rfl⟩ := h
    have prod : p*q ∣ k ↔ p ∣ k ∧ q ∣ k := ⟨fun hh => ⟨dvd_trans (dvd_mul_right ..) hh,
      dvd_trans (dvd_mul_left ..) hh⟩, fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
    simp only [exactHit,mult,dvd_mul_right,Nat.mul_dvd_mul_iff_left hd,prod,true_and,if_true]
    by_cases hp : p ∣ k <;> by_cases hq : q ∣ k <;> simp [hp,hq]
  · have no (r : ℕ) : ¬ d*r ∣ x := fun hh => h (dvd_trans (dvd_mul_right ..) hh)
    simp [exactHit,mult,h,no]

theorem mult_shift (d s X : ℕ) :
    0 ≤ block (mult d) s X - block (mult d) 0 X ∧
    block (mult d) s X - block (mult d) 0 X ≤ 1 := by
  have a := term d s X 1
  have b := term d s X (-1)
  have neg (i : ℕ) : block (fun x => if d ∣ x then (-1:ℝ) else 0) i X =
      -block (mult d) i X := by
    simp only [block,mult,←sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    split <;> simp
  rw [neg,neg] at b
  change block (mult d) 0 X ≤ block (mult d) s X + _ at a
  constructor <;> linarith [show max (-(1:ℝ)) 0 = 0 by norm_num,
    show max (-(-1:ℝ)) 0 = 1 by norm_num]

theorem exact_shift (d p q s X : ℕ) (hd : 0 < d) (hc : p.Coprime q) :
    |block (fun x => if exactHit d p q x then 1 else 0) s X -
      block (fun x => if exactHit d p q x then 1 else 0) 0 X| ≤ 2 := by
  have repr (i : ℕ) : block (fun x => if exactHit d p q x then 1 else 0) i X =
      block (mult d) i X - block (mult (d*p)) i X - block (mult (d*q)) i X +
        block (mult (d*(p*q))) i X := by
    simp only [block,exact_expansion d p q _ hd hc,sum_add_distrib,sum_sub_distrib]
  rw [repr,repr,abs_le]
  have a := mult_shift d s X
  have b := mult_shift (d*p) s X
  have c := mult_shift (d*q) s X
  have f := mult_shift (d*(p*q)) s X
  constructor <;> linarith

theorem card_sum (F : Finset ℕ) (A : ℕ → Finset ℕ) :
    (∑ i ∈ F, (A i).card) ≤ (F.biUnion A).card +
      ∑ i ∈ F, ∑ j ∈ F.erase i, ((A i) ∩ (A j)).card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have overlap : ((A i) ∩ F.biUnion A).card ≤ ∑ j ∈ F, ((A i) ∩ (A j)).card := by
      have sets : (A i) ∩ F.biUnion A = F.biUnion (fun j => (A i) ∩ (A j)) := by
        ext x
        simp
        aesop
      rw [sets]
      exact card_biUnion_le
    have prev : (∑ j ∈ F, ∑ l ∈ F.erase j, ((A j) ∩ (A l)).card) ≤
        ∑ j ∈ F, ∑ l ∈ (insert i F).erase j, ((A j) ∩ (A l)).card := by
      apply sum_le_sum
      intro j _
      exact sum_le_sum_of_subset (erase_subset_erase _ (subset_insert ..))
    simp only [sum_insert hi,biUnion_insert,erase_insert hi]
    have balance := card_union_add_card_inter (A i) (F.biUnion A)
    omega

/-- Transfer any union of exact pair rows. The error uses target intersections only. -/
theorem union_transfer (F : Finset ℕ) (A B : ℕ → Finset ℕ)
    (close : ∀ i ∈ F, (A i).card ≤ (B i).card + 2) :
    (F.biUnion A).card ≤ (F.biUnion B).card + 2*F.card +
      ∑ i ∈ F, ∑ j ∈ F.erase i, ((B i) ∩ (B j)).card := by
  have ref := card_biUnion_le (s:=F) (t:=A)
  have single := sum_le_sum close
  have targ := card_sum F B
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at single
  omega

def rowSites (d p q s X : ℕ) := (range X).filter (fun k => exactHit d p q (s+k+1))

theorem mult_mean (d s X : ℕ) (hd : 0 < d) :
    |block (mult d) s X - (X:ℝ)/d| ≤ 1 := by
  have shift := mult_shift d s X
  change 0 ≤ block (mult d) s X - block (fun x => if d ∣ x then 1 else 0) 0 X ∧
    block (mult d) s X - block (fun x => if d ∣ x then 1 else 0) 0 X ≤ 1 at shift
  rw [initial_block] at shift
  have lo := Nat.cast_div_le (α:=ℝ) (m:=X) (n:=d)
  have hi : (X:ℝ)/d ≤ ((X/d:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
    have hh : X ≤ (X/d+1)*d := by simpa [mul_comm] using (Nat.lt_mul_div_succ X hd).le
    exact_mod_cast hh
  rw [abs_le]
  constructor <;> linarith

theorem row_card (d p q s X : ℕ) :
    ((rowSites d p q s X).card : ℝ) =
    block (fun x => if exactHit d p q x then 1 else 0) s X := by
  simp only [rowSites,block,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem row_mean (d p q s X : ℕ) (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    |((rowSites d p q s X).card:ℝ) - (X:ℝ)/d*(1-1/p)*(1-1/q)| ≤ 4 := by
  rw [row_card]
  have repr : block (fun x => if exactHit d p q x then 1 else 0) s X =
      block (mult d) s X - block (mult (d*p)) s X - block (mult (d*q)) s X +
        block (mult (d*(p*q))) s X := by
    simp only [block,exact_expansion d p q _ hd hc,sum_add_distrib,sum_sub_distrib]
  have a := abs_le.mp (mult_mean d s X hd)
  have b := abs_le.mp (mult_mean (d*p) s X (Nat.mul_pos hd hp))
  have c := abs_le.mp (mult_mean (d*q) s X (Nat.mul_pos hd hq))
  have f := abs_le.mp (mult_mean (d*(p*q)) s X (Nat.mul_pos hd (Nat.mul_pos hp hq)))
  have eqm : (X:ℝ)/d*(1-1/p)*(1-1/q) = (X:ℝ)/d - (X:ℝ)/(d*p:ℕ) -
      (X:ℝ)/(d*q:ℕ) + (X:ℝ)/(d*(p*q):ℕ) := by
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [repr,eqm,abs_le]
  constructor <;> linarith

theorem exact_union (F : Finset ℕ) (d p : ℕ → ℕ) (q s X : ℕ)
    (hd : ∀ i ∈ F, 0 < d i) (hc : ∀ i ∈ F, (p i).Coprime q) :
    (F.biUnion (fun i => rowSites (d i) (p i) q 0 X)).card ≤
      (F.biUnion (fun i => rowSites (d i) (p i) q s X)).card + 2*F.card +
      ∑ i ∈ F, ∑ j ∈ F.erase i,
        ((rowSites (d i) (p i) q s X) ∩ (rowSites (d j) (p j) q s X)).card := by
  apply union_transfer
  intro i hi
  have diff := (abs_le.mp (exact_shift (d i) (p i) q s X (hd i hi) (hc i hi))).1
  rw [←row_card,←row_card] at diff
  exact_mod_cast (show ((rowSites (d i) (p i) q 0 X).card:ℝ) ≤
    (rowSites (d i) (p i) q s X).card + 2 by linarith)

private theorem incompatible {d e p r q x : ℕ}
    (h : d*p ∣ e) (a : exactHit d p q x) (b : exactHit e r q x) : False :=
  a.2.1 (dvd_trans h b.1)

/-- Exact rows for different powers of the same prime have empty intersection.
For distinct prime bases there is at most one extra multiple at the endpoints. -/
theorem power_inter (Q q s X i j p r a b : ℕ) (pi : Nat.Prime p) (pr : Nat.Prime r)
    (hi : i = p^a) (hj : j = r^b) (hne : i ≠ j) :
    ((rowSites (Q*i) p q s X) ∩ (rowSites (Q*j) r q s X)).card ≤ X/(Q*(i*j))+1 := by
  by_cases same : p = r
  · subst r
    have emp : (rowSites (Q*i) p q s X) ∩ (rowSites (Q*j) p q s X) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨left,right⟩ := mem_inter.mp hk
      have hl := (mem_filter.mp left).2
      have hr := (mem_filter.mp right).2
      rcases lt_trichotomy a b with h | h | h
      · apply incompatible _ hl hr
        simpa only [hi,hj,Nat.mul_assoc,←pow_succ] using
          Nat.mul_dvd_mul_left Q (pow_dvd_pow p (Nat.succ_le_iff.mpr h))
      · exact hne (by simp [hi,hj,h])
      · apply incompatible _ hr hl
        simpa only [hi,hj,Nat.mul_assoc,←pow_succ] using
          Nat.mul_dvd_mul_left Q (pow_dvd_pow p (Nat.succ_le_iff.mpr h))
    simp [emp]
  · let d := Q*(i*j)
    have cop : i.Coprime j := by rw [hi,hj]; exact Nat.coprime_pow_primes a b pi pr same
    have sub : (rowSites (Q*i) p q s X) ∩ (rowSites (Q*j) r q s X) ⊆
        (range X).filter (fun k => d ∣ s+k+1) := by
      intro k hk
      obtain ⟨h1,h2⟩ := mem_inter.mp hk
      have hits1 := mem_filter.mp h1
      have hits2 := mem_filter.mp h2
      refine mem_filter.mpr ⟨hits1.1,?_⟩
      have both := Nat.lcm_dvd hits1.2.1 hits2.2.1
      simpa only [Nat.lcm_mul_left,cop.lcm_eq_mul,d] using both
    apply (card_le_card sub).trans
    have ct (z : ℕ) : (((range X).filter (fun k => d ∣ z+k+1)).card:ℝ) = block (mult d) z X := by
      simp only [block,mult,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have bound := (mult_shift d s X).2
    rw [←ct s] at bound
    change _ - block (fun x => if d ∣ x then 1 else 0) 0 X ≤ _ at bound
    rw [initial_block] at bound
    exact_mod_cast (show (((range X).filter (fun k => d ∣ s+k+1)).card:ℝ) ≤
      ((X/d:ℕ):ℝ)+1 by linarith)

theorem power_union (F : Finset ℕ) (p a : ℕ → ℕ) (q Q s X : ℕ) (hQ : 0 < Q)
    (prime : ∀ i ∈ F, Nat.Prime (p i)) (power : ∀ i ∈ F, i = (p i)^(a i))
    (cop : ∀ i ∈ F, (p i).Coprime q) :
    (F.biUnion (fun i => rowSites (Q*i) (p i) q 0 X)).card ≤
      (F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card + 2*F.card +
      ∑ i ∈ F, ∑ j ∈ F.erase i, (X/(Q*(i*j))+1) := by
  have hd (i : ℕ) (hi : i ∈ F) : 0 < Q*i := by
    have pos : 0 < i := by rw [power i hi]; exact pow_pos (prime i hi).pos _
    exact Nat.mul_pos hQ pos
  apply (exact_union F _ p q s X hd cop).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact power_inter Q q s X i j _ _ _ _ (prime i hi) (prime j hj) (power i hi) (power j hj) hne.symm

noncomputable def reciprocal (F : Finset ℕ) : ℝ := ∑ i ∈ F, (1:ℝ)/i

theorem overlap_cost (F : Finset ℕ) (X Q : ℕ) :
    ((∑ i ∈ F, ∑ j ∈ F.erase i, (X/(Q*(i*j))+1) : ℕ):ℝ) ≤
      (X:ℝ)/Q*(reciprocal F)^2 + (F.card:ℝ)^2 := by
  let w := fun (i j : ℕ) => (X:ℝ)/Q*((1:ℝ)/i)*((1:ℝ)/j)+1
  calc
    _ ≤ ∑ i ∈ F, ∑ j ∈ F.erase i, w i j := by
      push_cast
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have h := Nat.cast_div_le (α:=ℝ) (m:=X) (n:=Q*(i*j))
      simpa [w,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using add_le_add_right h 1
    _ ≤ ∑ i ∈ F, ∑ j ∈ F, w i j := by
      apply sum_le_sum
      intro i _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => by dsimp [w]; positivity)
    _ = _ := by
      simp only [w,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,reciprocal]
      rw [←sum_mul,←mul_sum]
      ring

/-- The source union loses only a quadratic reciprocal-mass term and endpoint errors. -/
theorem power_union_real (F : Finset ℕ) (p a : ℕ → ℕ) (q Q s X : ℕ) (hQ : 0 < Q)
    (prime : ∀ i ∈ F, Nat.Prime (p i)) (power : ∀ i ∈ F, i = (p i)^(a i))
    (cop : ∀ i ∈ F, (p i).Coprime q) :
    ((F.biUnion (fun i => rowSites (Q*i) (p i) q 0 X)).card:ℝ) ≤
      (F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card +
      2*F.card + (X:ℝ)/Q*(reciprocal F)^2 + (F.card:ℝ)^2 := by
  have h := power_union F p a q Q s X hQ prime power cop
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h'
  linarith [overlap_cost F X Q]

theorem card_le_reciprocal (F : Finset ℕ) (U : ℝ) (sizes : ∀ i ∈ F, 0 < i ∧ (i:ℝ) ≤ U) :
    (F.card:ℝ) ≤ U * reciprocal F := by
  calc
    _ = ∑ _i ∈ F, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ F, U*(1/i) := by
      apply sum_le_sum
      intro i hi
      rw [←div_eq_mul_one_div,le_div_iff₀ (by exact_mod_cast (sizes i hi).1)]
      simpa using (sizes i hi).2
    _ = _ := (mul_sum ..).symm

theorem small_partner_union (F : Finset ℕ) (p a : ℕ → ℕ) (q Q s X : ℕ) (hQ : 0 < Q)
    (prime : ∀ i ∈ F, Nat.Prime (p i)) (power : ∀ i ∈ F, i = (p i)^(a i))
    (cop : ∀ i ∈ F, (p i).Coprime q) (U : ℝ) (cap : U^2 ≤ (X:ℝ)/Q)
    (sizes : ∀ i ∈ F, (i:ℝ) ≤ U) :
    ((F.biUnion (fun i => rowSites (Q*i) (p i) q 0 X)).card:ℝ) ≤
      (F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card +
      2*U*reciprocal F + 2*((X:ℝ)/Q)*(reciprocal F)^2 := by
  have k := card_le_reciprocal F U (fun i hi => ⟨by rw [power i hi]; exact pow_pos (prime i hi).pos _, sizes i hi⟩)
  have ks := pow_le_pow_left₀ (Nat.cast_nonneg F.card) k 2
  rw [mul_pow] at ks
  have cost := mul_le_mul_of_nonneg_right cap (sq_nonneg (reciprocal F))
  linarith [power_union_real F p a q Q s X hQ prime power cop]

theorem power_union_lower (F : Finset ℕ) (p a : ℕ → ℕ) (q Q s X : ℕ)
    (hQ : 0 < Q) (hq : Nat.Prime q) (prime : ∀ i ∈ F, Nat.Prime (p i))
    (power : ∀ i ∈ F, i = (p i)^(a i)) (cop : ∀ i ∈ F, (p i).Coprime q) :
    (X:ℝ)/Q*reciprocal F/4 ≤ (F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card +
      4*F.card + (X:ℝ)/Q*(reciprocal F)^2 + (F.card:ℝ)^2 := by
  let B := fun i => rowSites (Q*i) (p i) q s X
  have lower (i : ℕ) (hi : i ∈ F) : (X:ℝ)/Q*(1/i)/4 ≤ (B i).card+4 := by
    have ip : 0 < i := by rw [power i hi]; exact pow_pos (prime i hi).pos _
    have hh := (abs_le.mp (row_mean (Q*i) (p i) q s X (Nat.mul_pos hQ ip)
      (prime i hi).pos hq.pos (cop i hi))).1
    have factor (v : ℕ) (pv : Nat.Prime v) : (1/2:ℝ) ≤ 1-1/v := by
      have hv : (2:ℝ) ≤ v := by exact_mod_cast pv.two_le
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hv]
    have coeff := mul_le_mul (factor (p i) (prime i hi)) (factor q hq) (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (factor (p i) (prime i hi)))
    have comp := mul_le_mul_of_nonneg_left coeff (by positivity : (0:ℝ) ≤ X/(Q*i:ℕ))
    change _ ≤ ((rowSites (Q*i) (p i) q s X).card:ℝ)+4
    have idiv : (X:ℝ)/(Q*i:ℕ) = (X:ℝ)/Q*(1/i) := by simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    rw [idiv] at comp hh
    linarith only [hh,comp]
  have sumlo := sum_le_sum lower
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←Finset.sum_div,←mul_sum] at sumlo
  have ov : (∑ i ∈ F, ∑ j ∈ F.erase i, ((B i) ∩ (B j)).card) ≤
      ∑ i ∈ F, ∑ j ∈ F.erase i, (X/(Q*(i*j))+1) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact power_inter Q q s X i j _ _ _ _ (prime i hi) (prime j hj) (power i hi) (power j hj) hne.symm
  have un := (card_sum F B).trans (Nat.add_le_add_left ov _)
  have un' := (Nat.cast_le (α:=ℝ)).mpr un
  rw [Nat.cast_add,Nat.cast_sum] at un'
  change _ ≤ ((F.biUnion B).card:ℝ) + _
      + (X:ℝ)/Q*(reciprocal F)^2 + (F.card:ℝ)^2
  have err := overlap_cost F X Q
  unfold reciprocal at *
  linarith

/-- A sparse target row forces the partner reciprocal mass to be small. Applying the
union lower bound to subsets avoids a separate second-moment estimate. -/
theorem sparse_mass (F : Finset ℕ) (p a : ℕ → ℕ) (q Q s X : ℕ)
    (hQ : 0 < Q) (hq : Nat.Prime q) (prime : ∀ i ∈ F, Nat.Prime (p i))
    (power : ∀ i ∈ F, i = (p i)^(a i)) (cop : ∀ i ∈ F, (p i).Coprime q)
    (H U : ℝ) (length_eq : H = (X:ℝ)/Q) (hH : 0 < H)
    (cap : U^2 ≤ H) (long : 64*U ≤ H)
    (sizes : ∀ i ∈ F, (i:ℝ) ≤ U ∧ (1:ℝ)/i ≤ 1/64)
    (sparse : ((F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card:ℝ) < H/512) :
    H * reciprocal F ≤ 8 * (F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card := by
  let B := fun i => rowSites (Q*i) (p i) q s X
  have local_bound (S : Finset ℕ) (sub : S ⊆ F) (small : reciprocal S ≤ 1/32) :
      H*reciprocal S ≤ 8*((F.biUnion B).card:ℝ) := by
    have lo := power_union_lower S p a q Q s X hQ hq (fun i hi => prime i (sub hi))
      (fun i hi => power i (sub hi)) (fun i hi => cop i (sub hi))
    rw [←length_eq] at lo
    have ct := card_le_reciprocal S U (fun i hi => ⟨by
      rw [power i (sub hi)]; exact pow_pos (prime i (sub hi)).pos _, (sizes i (sub hi)).1⟩)
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg S.card) ct 2
    rw [mul_pow] at sq
    have cap' := mul_le_mul_of_nonneg_right cap (sq_nonneg (reciprocal S))
    have nn : 0 ≤ reciprocal S := sum_nonneg (fun i _ => by positivity)
    have lin := mul_le_mul_of_nonneg_right long nn
    have quad := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small nn) hH.le
    have inc : S.biUnion B ⊆ F.biUnion B := fun x hx => by
      obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,sub hi,hh⟩
    have upper : ((S.biUnion B).card:ℝ) ≤ (F.biUnion B).card := by exact_mod_cast card_le_card inc
    change _ ≤ ((S.biUnion B).card:ℝ) + _ + _ + _ at lo
    linarith
  have all_small (S : Finset ℕ) : S ⊆ F → reciprocal S < 1/64 := by
    induction S using Finset.induction_on with
    | empty => simp [reciprocal]
    | @insert i S hi ih =>
      intro sub
      have tail := ih (Subset.trans (subset_insert ..) sub)
      have item := (sizes i (sub (mem_insert_self ..))).2
      have bound : reciprocal (insert i S) ≤ 1/32 := by
        rw [reciprocal,sum_insert hi]
        change 1/(i:ℝ)+reciprocal S ≤ _
        linarith
      have step := local_bound (insert i S) sub bound
      change ((F.biUnion B).card:ℝ) < H/512 at sparse
      apply lt_of_mul_lt_mul_left (a:=H) _ hH.le
      linarith
  exact local_bound F (Subset.rfl) (by linarith [all_small F (Subset.rfl)])

/-- Uniform relative comparison, also for every level-set choice of F in a sparse row. -/
theorem sparse_row_transfer (F : Finset ℕ) (p a : ℕ → ℕ) (q Q s X : ℕ)
    (hQ : 0 < Q) (hq : Nat.Prime q) (prime : ∀ i ∈ F, Nat.Prime (p i))
    (power : ∀ i ∈ F, i = (p i)^(a i)) (cop : ∀ i ∈ F, (p i).Coprime q)
    (H U η : ℝ) (length_eq : H = (X:ℝ)/Q) (hH : 0 < H)
    (cap : U^2 ≤ H) (short : U ≤ η*H) (hη : 0 ≤ η) (small : η < 1/512)
    (sizes : ∀ i ∈ F, (i:ℝ) ≤ U ∧ (1:ℝ)/i ≤ 1/64)
    (thin : ((F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card:ℝ) ≤ η*H) :
    ((F.biUnion (fun i => rowSites (Q*i) (p i) q 0 X)).card:ℝ) ≤
      (1+144*η)*(F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card := by
  let T : ℝ := (F.biUnion (fun i => rowSites (Q*i) (p i) q s X)).card
  change T ≤ η*H at thin
  have smallH := mul_lt_mul_of_pos_right small hH
  have hm := sparse_mass F p a q Q s X hQ hq prime power cop H U length_eq hH cap
    (by linarith) sizes (by change T < H/512; linarith)
  change H*reciprocal F ≤ 8*T at hm
  have mass_le : reciprocal F ≤ 8*η := by
    apply le_of_mul_le_mul_left (a:=H) _ hH
    linarith
  have nn : 0 ≤ reciprocal F := sum_nonneg fun i _ => by positivity
  have e1 := mul_le_mul_of_nonneg_right short nn
  have e2 := mul_le_mul_of_nonneg_left mass_le (mul_nonneg hH.le nn)
  have e3 := mul_le_mul_of_nonneg_left hm hη
  have cmp := small_partner_union F p a q Q s X hQ prime power cop U (by rwa [←length_eq])
    (fun i hi => (sizes i hi).1)
  rw [←length_eq] at cmp
  change _ ≤ T + _ + _ at cmp
  change _ ≤ (1+144*η)*T
  linarith only [cmp,e1,e2,e3]

/-- At each pivot the maximum credit over its eligible predecessors fits its hinge increment.
Here earlier is the total prefix price, and partner bounds every eligible predecessor. -/
theorem pivot_credit {D earlier partner price : ℝ} (hp : 0 ≤ price)
    (hs : partner ≤ earlier) (hc : partner ≤ D) :
    hinge D (partner+price) ≤ marginal D earlier price := by
  unfold hinge marginal
  unfold hinge
  grind

/-- A row may have arbitrarily many eligible partners. Only its largest credit is paid. -/
theorem ordered_credit (D : ℝ) (prices credits : ℕ → ℝ) (N : ℕ)
    (hp : ∀ i < N, 0 ≤ prices i)
    (h : ∀ i < N, ∃ partner ≤ ∑ j ∈ range i, prices j,
      partner ≤ D ∧ credits i ≤ hinge D (partner+prices i)) (hD : 0 ≤ D) :
    ∑ i ∈ range N, credits i ≤ hinge D (∑ i ∈ range N, prices i) := by
  induction N with
  | zero => simp [hinge,hD]
  | succ n ih =>
    obtain ⟨b,hs,hcap,credit⟩ := h n (by omega)
    have last := credit.trans (pivot_credit (hp n (by omega)) hs hcap)
    have prev := ih (fun i hi => hp i (by omega)) (fun i hi => h i (by omega))
    rw [sum_range_succ,sum_range_succ]
    unfold marginal at last
    linarith

open MeasureTheory in
/-- Integrating level counts above a fixed cutoff transfers the total positive excess. -/
theorem from_levels (A B : Finset ℕ) (f g : ℕ → ℝ) (l c : ℝ)
    (levels : ∀ t > l, ((A.filter (fun i => t < f i)).card:ℝ) ≤
      c * (B.filter (fun i => t < g i)).card) :
    ∑ i ∈ A, hinge l (f i) ≤ c * ∑ j ∈ B, hinge l (g j) := by
  classical
  let layer := fun a : ℝ => (Set.Ioo l a).indicator (fun _ => (1:ℝ))
  have intg (a : ℝ) : Integrable (layer a) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have value (a : ℝ) : (∫ t, layer a t) = hinge l a := by
    change (∫ t, (Set.Ioo l a).indicator 1 t) = _
    rw [integral_indicator_one measurableSet_Ioo,Real.volume_real_Ioo]
    rfl
  let total := fun (F : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) => ∑ i ∈ F, layer (w i) t
  have total_int (F : Finset ℕ) (w : ℕ → ℝ) : Integrable (total F w) :=
    integrable_finsetSum _ (fun i _ => intg (w i))
  have total_val (F : Finset ℕ) (w : ℕ → ℝ) :
      (∫ t, total F w t) = ∑ i ∈ F, hinge l (w i) := by
    unfold total
    rw [integral_finsetSum _ (fun i _ => intg (w i))]
    simp only [value]
  have bound (t : ℝ) : total A f t ≤ c * total B g t := by
    by_cases ht : l < t
    · simpa [total,layer,Set.indicator,Set.mem_Ioo,ht,←sum_filter] using levels t ht
    · simp [total,layer,Set.indicator,Set.mem_Ioo,ht]
  have h := integral_mono (total_int A f) ((total_int B g).const_mul c) bound
  simpa only [integral_const_mul,total_val] using h

/-- A site receives just the largest eligible partner credit in this pivot row. -/
noncomputable def rowCredit (F : Finset ℕ) (w : ℕ → ℝ) (row : ℕ → Finset ℕ) (k : ℕ) : ℝ :=
  (insert 0 ((F.filter (fun i => k ∈ row i)).image w)).sup' (insert_nonempty ..) id

theorem row_level (F : Finset ℕ) (w : ℕ → ℝ) (row : ℕ → Finset ℕ)
    (X : ℕ) (inside : ∀ i ∈ F, row i ⊆ range X) {t : ℝ} (ht : 0 ≤ t) :
    (range X).filter (fun k => t < rowCredit F w row k) =
    (F.filter (fun i => t < w i)).biUnion row := by
  apply Finset.ext
  intro k
  rw [mem_filter,mem_biUnion]
  simp only [rowCredit,lt_sup'_iff,mem_insert,mem_image,mem_filter,id_eq]
  constructor
  · rintro ⟨_,b,(rfl|⟨i,⟨hi,hk⟩,rfl⟩),gt⟩
    · exact False.elim (ht.not_gt gt)
    · exact ⟨i,⟨hi,gt⟩,hk⟩
  · rintro ⟨i,⟨hi,gt⟩,hk⟩
    exact ⟨inside i hi hk,w i,Or.inr ⟨i,⟨hi,hk⟩,rfl⟩,gt⟩

theorem transfer_row_credit (F : Finset ℕ) (p a : ℕ → ℕ) (w : ℕ → ℝ) (q Q s X : ℕ)
    (hQ : 0 < Q) (hq : Nat.Prime q) (prime : ∀ i ∈ F, Nat.Prime (p i))
    (power : ∀ i ∈ F, i = (p i)^(a i)) (cop : ∀ i ∈ F, (p i).Coprime q)
    (H U η l : ℝ) (length_eq : H = (X:ℝ)/Q) (hH : 0 < H)
    (cap : U^2 ≤ H) (short : U ≤ η*H) (hη : 0 ≤ η) (small : η < 1/512) (hl : 0 ≤ l)
    (sizes : ∀ i ∈ F, (i:ℝ) ≤ U ∧ (1:ℝ)/i ≤ 1/64)
    (thin : (((F.filter (fun i => l < w i)).biUnion
      (fun i => rowSites (Q*i) (p i) q s X)).card:ℝ) ≤ η*H) :
    ∑ k ∈ range X, hinge l (rowCredit F w (fun i => rowSites (Q*i) (p i) q 0 X) k) ≤
      (1+144*η)* ∑ k ∈ range X, hinge l (rowCredit F w (fun i => rowSites (Q*i) (p i) q s X) k) := by
  apply from_levels
  intro t ht
  have ins (b i : ℕ) : rowSites (Q*i) (p i) q b X ⊆ range X := filter_subset .. 
  rw [row_level F w _ X (fun i _ => ins 0 i) (hl.trans ht.le),
    row_level F w _ X (fun i _ => ins s i) (hl.trans ht.le)]
  let S := F.filter (fun i => t < w i)
  have sub : S ⊆ F := filter_subset ..
  apply sparse_row_transfer S p a q Q s X hQ hq (fun i hi => prime i (sub hi))
    (fun i hi => power i (sub hi)) (fun i hi => cop i (sub hi)) H U η length_eq hH cap short hη small
    (fun i hi => sizes i (sub hi))
  apply le_trans _ thin
  apply Nat.cast_le.mpr
  apply card_le_card
  intro k hk
  obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨sub hi,ht.trans (mem_filter.mp hi).2⟩,hk⟩

#print axioms transfer_row_credit
#print axioms from_levels
#print axioms sparse_row_transfer
#print axioms sparse_mass
#print axioms small_partner_union
#print axioms power_union_real
#print axioms power_union
#print axioms exact_union
#print axioms exact_shift
#print axioms ordered_credit
end Erdos708.SparsePairTransfer
