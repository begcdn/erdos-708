module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import SparsePairTransfer
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace Erdos708.OversizedPartner
open Finset SparsePairTransfer DivisorIntervalTransfer

/-- Quotients f/gcd(e,f) range over divisors of members of E. -/
def quotients (E : Finset ℕ) := E.biUnion Nat.divisors

theorem lcm_row (E : Finset ℕ) (ep : ∀ f ∈ E, 0 < f) {e : ℕ} (he : 0 < e) :
    ∑ f ∈ E, (1:ℝ)/(e.lcm f) ≤ (1:ℝ)/e * (e.divisors.card * reciprocal (quotients E)) := by
  let code := fun f : ℕ => (e.gcd f, f/(e.gcd f))
  have recover (f : ℕ) : (code f).1 * (code f).2 = f := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have inside {f : ℕ} (hf : f ∈ E) : code f ∈ e.divisors ×ˢ quotients E := by
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,he.ne'⟩,?_⟩
    apply mem_biUnion.mpr ⟨f,hf,?_⟩
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..),(ep f hf).ne'⟩
  have ident (f : ℕ) : e.lcm f = e*(code f).2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left f he)
    rw [Nat.gcd_mul_lcm]
    calc
      e*f = e*((code f).1*(code f).2) := by rw [recover]
      _ = _ := by dsimp [code]; ring
  let weight := fun c : ℕ × ℕ => (1:ℝ)/e * (1/c.2)
  calc
    _ = ∑ f ∈ E, weight (code f) := by
      apply sum_congr rfl
      intro f _
      simp [ident,weight,div_eq_mul_inv,mul_comm]
    _ = ∑ c ∈ E.image code, weight c := by
      apply (sum_image _).symm
      intro a _ b _ hab
      simpa only [recover] using congrArg (fun x : ℕ × ℕ => x.1*x.2) hab
    _ ≤ ∑ c ∈ e.divisors ×ˢ quotients E, weight c := by
      apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun _ h => inside h)
      intro c _ _
      dsimp [weight]; positivity
    _ = _ := by simp [sum_product,weight,←mul_sum,reciprocal]

/-- Positions with multiplier divisible by e and the pivot exponent still exact.
For e coprime to q the exclusions are exactly the multiples of Q*e*q. -/
def sites (Q q s X e : ℕ) := (range X).filter
  (fun k => Q*e ∣ s+k+1 ∧ ¬(Q*e)*q ∣ s+k+1)

theorem mult_count (d s X : ℕ) :
    (((range X).filter (fun k => d ∣ s+k+1)).card:ℝ) = block (mult d) s X := by
  simp only [mult,block,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem hits_mean (Q q s X e : ℕ) (hd : 0 < Q*e) (hq : Nat.Prime q) :
    (X:ℝ)/(Q*e:ℕ)/2 - 2 ≤ (sites Q q s X e).card := by
  let d := Q*e
  have repr : ((sites Q q s X e).card:ℝ) = block (mult d) s X - block (mult (d*q)) s X := by
    change (((range X).filter _).card:ℝ) = _
    simp only [block,←sum_sub_distrib]
    rw [←sum_boole]
    apply sum_congr rfl
    intro k _
    by_cases h : d*q ∣ s+k+1
    · have h' := dvd_trans (dvd_mul_right d q) h
      simp [mult,d] at h h' ⊢
      simp [h,h']
    · by_cases h' : d ∣ s+k+1 <;> simp_all [mult,d]
  have a := (abs_le.mp (mult_mean d s X hd)).1
  have b := (abs_le.mp (mult_mean (d*q) s X (Nat.mul_pos hd hq.pos))).2
  have frac : (X:ℝ)/(d*q:ℕ) = ((X:ℝ)/d)*(1/q) := by
    simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  have half := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ q by exact_mod_cast hq.two_le)
  have h := mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ (X:ℝ)/d)
  rw [repr]
  rw [frac] at b
  change (X:ℝ)/d/2 - 2 ≤ _
  linarith

theorem incidence_square (E W : Finset ℕ) (A : ℕ → Finset ℕ) (inside : ∀ e ∈ E, A e ⊆ W) :
    (∑ e ∈ E, ((A e).card:ℝ))^2 ≤ W.card *
      ∑ e ∈ E, ∑ f ∈ E, (((A e) ∩ (A f)).card:ℝ) := by
  let I := fun (e k : ℕ) => if k ∈ A e then (1:ℝ) else 0
  have ident (S : Finset ℕ) (hs : S ⊆ W) :
      (∑ k ∈ W, if k ∈ S then (1:ℝ) else 0) = S.card := by
    rw [sum_boole]
    have eqs : W.filter (fun k => k ∈ S) = S := by
      ext k
      exact mem_filter.trans ⟨And.right,fun hk => ⟨hs hk,hk⟩⟩
    rw [eqs]
  have first : (∑ k ∈ W, ∑ e ∈ E, I e k) = ∑ e ∈ E, ((A e).card:ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl fun e he => ident _ (inside e he)
  have second : (∑ k ∈ W, (∑ e ∈ E, I e k)^2) =
      ∑ e ∈ E, ∑ f ∈ E, (((A e) ∩ (A f)).card:ℝ) := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [←ident _ (Subset.trans inter_subset_left (inside e he))]
    apply sum_congr rfl
    intro k _
    by_cases a : k ∈ A e <;> by_cases b : k ∈ A f <;> simp [I,a,b]
  rw [←first,←second]
  exact sq_sum_le_card_mul_sum_sq

theorem collision (Q q s X e f : ℕ) (hp : 0 < Q) (he : 0 < e) (hf : 0 < f) :
    (((sites Q q s X e) ∩ (sites Q q s X f)).card:ℝ) ≤
        (X:ℝ)/Q*(1/(e.lcm f))+1 := by
  let d := Q*(e.lcm f)
  have sub : sites Q q s X e ∩ sites Q q s X f ⊆
      (range X).filter (fun k => d ∣ s+k+1) := by
    intro k hk
    obtain ⟨a,b⟩ := mem_inter.mp hk
    obtain ⟨r,h,_⟩ := mem_filter.mp a
    obtain ⟨_,j,_⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨r,by simpa [d,Nat.lcm_mul_left] using Nat.lcm_dvd h j⟩
  have cap := (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)
  rw [mult_count] at cap
  have hm := (abs_le.mp (mult_mean d s X (Nat.mul_pos hp (Nat.lcm_pos he hf)))).2
  have eqd : (X:ℝ)/d = (X:ℝ)/Q*(1/(e.lcm f)) := by
    simp [d,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  rw [eqd] at hm
  linarith

/-- All selected cofactors are at most U; their contribution is bounded by the
number of saturated sites on the exact row, times an explicit collision factor. -/
theorem cofactor_mass (Q q s X U K : ℕ) (E W : Finset ℕ) (hp : 0 < Q) (hq : Nat.Prime q)
    (sizes : ∀ e ∈ E, 0 < e ∧ e ≤ U ∧ e.divisors.card ≤ K)
    (H : ℝ) (length_eq : H = (X:ℝ)/Q) (cap : (U:ℝ)^2 ≤ H) (long : 8*(U:ℝ) ≤ H)
    (inside : ∀ e ∈ E, sites Q q s X e ⊆ W) :
    H * reciprocal E ≤ 16 * W.card * (K * reciprocal (quotients E) + 1) := by
  let A := sites Q q s X
  have hH : 0 ≤ H := by rw [length_eq]; positivity
  have nn (F : Finset ℕ) : 0 ≤ reciprocal F := sum_nonneg fun i _ => by positivity
  have card1 := card_le_reciprocal E U (fun e he => ⟨(sizes e he).1,by exact_mod_cast (sizes e he).2.1⟩)
  have sub : E ⊆ Icc 1 U := fun e he => mem_Icc.mpr ⟨(sizes e he).1,(sizes e he).2.1⟩
  have card2 : (E.card:ℝ) ≤ U := by exact_mod_cast (by simpa using card_le_card sub : E.card ≤ U)
  have endpts : (E.card:ℝ)^2 ≤ H * reciprocal E := by
    have m := mul_le_mul card2 card1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [m,mul_le_mul_of_nonneg_right cap (nn E)]
  have lower : H*reciprocal E/4 ≤ ∑ e ∈ E, ((A e).card:ℝ) := by
    have each (e : ℕ) (he : e ∈ E) : H*(1/e)/2 - 2 ≤ ((A e).card:ℝ) := by
      have hm := hits_mean Q q s X e (Nat.mul_pos hp (sizes e he).1) hq
      simpa [A,length_eq,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hm
    have h := sum_le_sum each
    simp only [sum_sub_distrib,←Finset.sum_div,←mul_sum,sum_const,nsmul_eq_mul] at h
    change H*reciprocal E/2 - _ ≤ _ at h
    linarith [mul_le_mul_of_nonneg_right long (nn E)]
  have upper : (∑ e ∈ E, ∑ f ∈ E, (((A e) ∩ (A f)).card:ℝ)) ≤
      (H*reciprocal E) * (K*reciprocal (quotients E)+1) := by
    calc
      _ ≤ ∑ e ∈ E, ∑ f ∈ E, (H*(1/(e.lcm f))+1) := by
        exact sum_le_sum fun e he => sum_le_sum fun f hf => by
          rw [length_eq]; exact collision Q q s X e f hp (sizes e he).1 (sizes f hf).1
      _ ≤ ∑ e ∈ E, (H*(1/e)*(K*reciprocal (quotients E)) + E.card) := by
        apply sum_le_sum
        intro e he
        simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
        have h := lcm_row E (fun f hf => (sizes f hf).1) (sizes e he).1
        have k := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (sizes e he).2.2) (nn (quotients E))
        have he' := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (1:ℝ)/e)
        linarith only [mul_le_mul_of_nonneg_left (h.trans he') hH]
      _ ≤ _ := by
        simp only [sum_add_distrib,←sum_mul,←mul_sum,sum_const,nsmul_eq_mul]
        change H*reciprocal E * _ + _ ≤ _
        linarith
  have cs := (incidence_square E W A inside).trans
    (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))
  by_cases pos : 0 < H*reciprocal E
  · have sqle := pow_le_pow_left₀ (by positivity : 0 ≤ H*reciprocal E/4) lower 2
    apply le_of_mul_le_mul_left (a:=H*reciprocal E) _ pos
    linarith only [sqle.trans cs]
  · have z := mul_nonneg hH (nn E)
    have c := nn (quotients E)
    exact (le_of_not_gt pos).trans (by positivity)

/-- Source integers represented by a pivot, a core, and a cofactor. The union
may count additional sources, which makes it valid for arbitrary source subfamilies. -/
def sourceSites (Q X : ℕ) (G E : Finset ℕ) :=
  G.biUnion fun g => E.biUnion fun e => (range X).filter (fun k => Q*g*e ∣ k+1)

theorem source_count (Q X : ℕ) (G E : Finset ℕ) :
    ((sourceSites Q X G E).card:ℝ) ≤ (X:ℝ)/Q*reciprocal E*reciprocal G := by
  let B := fun g e => (range X).filter (fun k => Q*g*e ∣ k+1)
  have total : (sourceSites Q X G E).card ≤ ∑ g ∈ G, ∑ e ∈ E, (B g e).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
  have cast := (Nat.cast_le (α:=ℝ)).mpr total
  push_cast at cast
  apply cast.trans
  calc
    _ ≤ ∑ g ∈ G, ∑ e ∈ E, ((X:ℝ)/Q*(1/g)*(1/e)) := by
      apply sum_le_sum
      intro g _
      apply sum_le_sum
      intro e _
      simp only [B,Nat.card_multiples]
      simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
        (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=Q*g*e))
    _ = _ := by simp only [←mul_sum,←sum_mul,reciprocal]; ring

theorem oversized_count (Q q s X U K : ℕ) (E G W : Finset ℕ) (hp : 0 < Q) (hq : Nat.Prime q)
    (sizes : ∀ e ∈ E, 0 < e ∧ e ≤ U ∧ e.divisors.card ≤ K)
    (H : ℝ) (length_eq : H = (X:ℝ)/Q) (cap : (U:ℝ)^2 ≤ H) (long : 8*(U:ℝ) ≤ H)
    (inside : ∀ e ∈ E, sites Q q s X e ⊆ W) :
    ((sourceSites Q X G E).card:ℝ) ≤
      16 * W.card * (K * reciprocal (quotients E) + 1) * reciprocal G := by
  have h := cofactor_mass Q q s X U K E W hp hq sizes H length_eq cap long inside
  rw [length_eq] at h
  exact (source_count Q X G E).trans (mul_le_mul_of_nonneg_right h
    (sum_nonneg fun _ _ => by positivity))

noncomputable def price (P : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, z p * n.factorization p

noncomputable def clipped (P : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, min 1 (z p * n.factorization p)

noncomputable def saturated (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) :=
  (range X).filter (fun k => 1 < price P z (s+k+1))

noncomputable def exactRow (P : Finset ℕ) (z : ℕ → ℝ) (q j s X : ℕ) :=
  (saturated P z s X).filter (fun k => (s+k+1).factorization q = j)

/-- Every cofactor hit is charged to its actual exponent row in the saturated set. -/
theorem saturated_hits (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (q j s X e : ℕ) (hq : Nat.Prime q) (member : q ∈ P) (he : 0 < e) (cop : q.Coprime e)
    (heavy : 1 < min 1 (z q * j) + clipped P z e) :
    sites (q^j) q s X e ⊆ exactRow P z q j s X := by
  intro k hk
  obtain ⟨inRange,div,exc⟩ := mem_filter.mp hk
  let x := s+k+1
  have hx : x ≠ 0 := by dsimp [x]; omega
  have Qp := pow_pos hq.pos j
  have atom : (q^j * e).factorization ≤ x.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.mul_pos Qp he).ne' hx).mpr div
  have qpart : q^j ∣ x := dvd_trans (dvd_mul_right ..) div
  have exact_exp : x.factorization q = j := by
    have lo := (hq.pow_dvd_iff_le_factorization hx).mp qpart
    by_contra! ne
    have extra := (hq.pow_dvd_iff_le_factorization hx).mpr (show j+1 ≤ x.factorization q by omega)
    obtain ⟨m,hm⟩ := div
    change x = q^j*e*m at hm
    rw [hm,pow_succ,Nat.mul_assoc] at extra
    have divm := cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left Qp).mp extra)
    apply exc
    change q^j*e*q ∣ x
    rw [hm]
    exact Nat.mul_dvd_mul_left _ divm
  have lin : price P z (q^j*e) ≤ price P z x := sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast atom p) (hz p hp)
  have split : price P z (q^j*e) = z q * j + price P z e := by
    simp only [price,Nat.factorization_mul Qp.ne' he.ne',Finsupp.add_apply,Nat.cast_add,mul_add,sum_add_distrib]
    rw [hq.factorization_pow]
    simp [Finsupp.single_apply,member,mul_ite]
  have le := sum_le_sum (s:=P) (fun p _ => min_le_right (1:ℝ) (z p*e.factorization p))
  change clipped P z e ≤ price P z e at le
  rw [split] at lin
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨inRange,by
    change 1 < price P z x; linarith [min_le_right (1:ℝ) (z q*j)]⟩,exact_exp⟩

/-- Different pivot powers of the same base charge mutually disjoint exact rows. -/
theorem sum_exact_rows (P R : Finset ℕ) (z : ℕ → ℝ) (base expo : ℕ → ℕ) (s X : ℕ) (δ : ℝ)
    (hz : ∀ p ∈ P, 0 ≤ z p) (member : ∀ Q ∈ R, base Q ∈ P)
    (power : ∀ Q ∈ R, Q = (base Q)^(expo Q))
    (large : ∀ Q ∈ R, δ ≤ z (base Q) * expo Q) :
    δ*(∑ Q ∈ R, ((exactRow P z (base Q) (expo Q) s X).card:ℝ)) ≤
      ∑ k ∈ saturated P z s X, price P z (s+k+1) := by
  classical
  let W := saturated P z s X
  let hits := fun k => R.filter (fun Q => (s+k+1).factorization (base Q) = expo Q)
  calc
    _ = ∑ k ∈ W, ∑ Q ∈ hits k, δ := by
      rw [mul_sum]
      unfold hits
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro Q _
      simp [W,exactRow,←sum_filter,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      let w := fun p => z p * (s+k+1).factorization p
      calc
        _ ≤ ∑ Q ∈ hits k, w (base Q) := by
          apply sum_le_sum
          intro Q hh
          simpa only [w,(mem_filter.mp hh).2] using large Q (mem_filter.mp hh).1
        _ = ∑ p ∈ (hits k).image base, w p := by
          apply (sum_image _).symm
          intro Q hQ S hS eq
          obtain ⟨qr,qe⟩ := mem_filter.mp hQ
          obtain ⟨sr,se⟩ := mem_filter.mp hS
          rw [power Q qr,power S sr,←qe,←se,eq]
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg
          · exact image_subset_iff.mpr fun Q hh => member Q (mem_filter.mp hh).1
          · intro p hp _
            exact mul_nonneg (hz p hp) (Nat.cast_nonneg _)

theorem quotient_harmonic (E : Finset ℕ) (X : ℕ) (sizes : ∀ e ∈ E, e ≤ X) :
    reciprocal (quotients E) ≤ 1 + Real.log X := by
  have sub : quotients E ⊆ Icc 1 X := by
    intro v hv
    obtain ⟨e,he,hd⟩ := mem_biUnion.mp hv
    obtain ⟨div,ne⟩ := Nat.mem_divisors.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos div ne.bot_lt,(Nat.le_of_dvd ne.bot_lt div).trans (sizes e he)⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ => (1:ℝ)/v) sub (fun _ _ _ => by positivity))
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using harmonic_le_one_add_log X

theorem short_cofactor {Q g e X : ℕ} (fit : Q*g*e ≤ X) (large : X < Q*g*g) (hp : 0 < Q) :
    e ≤ Nat.sqrt (X/Q) := by
  have small : e ≤ g := by
    by_contra! h
    exact large.not_ge (le_trans (Nat.mul_le_mul_left _ h.le) fit)
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le hp).mpr
  calc
    e*e*Q = Q*e*e := by ring
    _ ≤ Q*g*e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
    _ ≤ X := fit

/-- All represented sources together, with saturation and the disjoint exact
exponents accounted for across the entire collection of pivots. -/
theorem oversized_sources (P R G A : Finset ℕ) (z : ℕ → ℝ) (base expo : ℕ → ℕ)
    (E : ℕ → Finset ℕ) (s X K : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hz : ∀ p ∈ P, 0 ≤ z p) (member : ∀ Q ∈ R, base Q ∈ P)
    (prime : ∀ Q ∈ R, Nat.Prime (base Q)) (power : ∀ Q ∈ R, Q = (base Q)^(expo Q))
    (pivot_price : ∀ Q ∈ R, δ ≤ z (base Q)*expo Q)
    (long : ∀ Q ∈ R, 8 ≤ Nat.sqrt (X/Q))
    (sizes : ∀ Q ∈ R, ∀ e ∈ E Q, 0 < e ∧ e ≤ Nat.sqrt (X/Q) ∧ e.divisors.card ≤ K)
    (eligible : ∀ Q ∈ R, ∀ e ∈ E Q, (base Q).Coprime e ∧
      1 < min 1 (z (base Q)*expo Q) + clipped P z e)
    (represented : ∀ k ∈ A, ∃ Q ∈ R, ∃ g ∈ G, ∃ e ∈ E Q, k < X ∧ Q*g*e ∣ k+1) :
    δ*A.card ≤ (16*(K*(1+Real.log X)+1)*reciprocal G) *
      ∑ k ∈ saturated P z s X, price P z (s+k+1) := by
  let W := fun Q => exactRow P z (base Q) (expo Q) s X
  let C : ℝ := 16*(K*(1+Real.log X)+1)*reciprocal G
  have cpos : 0 ≤ C := by
    have lg : 0 ≤ 1+Real.log X := by simpa [quotients,reciprocal] using quotient_harmonic ∅ X (by simp)
    have rg : 0 ≤ reciprocal G := sum_nonneg fun _ _ => by positivity
    dsimp [C]; positivity
  have bound (Q : ℕ) (hQ : Q ∈ R) : ((sourceSites Q X G (E Q)).card:ℝ) ≤ C*(W Q).card := by
    let U := Nat.sqrt (X/Q)
    have pos : 0 < Q := by rw [power Q hQ]; exact pow_pos (prime Q hQ).pos _
    have cap : (U:ℝ)^2 ≤ (X:ℝ)/Q := by
      exact le_trans (by exact_mod_cast Nat.sqrt_le' (X/Q)) (Nat.cast_div_le (α:=ℝ))
    have hu : (8:ℝ) ≤ U := by exact_mod_cast long Q hQ
    have len : 8*(U:ℝ) ≤ (X:ℝ)/Q := (by nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg U)] : _ ≤ (U:ℝ)^2).trans cap
    have ins (e : ℕ) (he : e ∈ E Q) : sites Q (base Q) s X e ⊆ W Q := by
      nth_rw 1 [power Q hQ]
      exact saturated_hits P z hz _ _ _ _ _ (prime Q hQ) (member Q hQ) (sizes Q hQ e he).1
        (eligible Q hQ e he).1 (eligible Q hQ e he).2
    have h := oversized_count Q (base Q) s X U K (E Q) G (W Q) pos (prime Q hQ)
      (sizes Q hQ) _ rfl cap len ins
    have har := quotient_harmonic (E Q) X fun e he => (sizes Q hQ e he).2.1.trans
      ((Nat.sqrt_le_self _).trans (Nat.div_le_self ..))
    have rg : 0 ≤ reciprocal G := sum_nonneg fun _ _ => by positivity
    dsimp only [C]
    calc
      _ ≤ _ := h
      _ ≤ 16 * (W Q).card * (K*(1+Real.log X)+1) * reciprocal G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left har (Nat.cast_nonneg K)) le_rfl) (mul_nonneg (by norm_num) (Nat.cast_nonneg (W Q).card))) rg
      _ = _ := by ring
  have sub : A ⊆ R.biUnion (fun Q => sourceSites Q X G (E Q)) := by
    intro k hk
    obtain ⟨Q,hQ,g,hg,e,he,lt,div⟩ := represented k hk
    exact mem_biUnion.mpr ⟨Q,hQ,mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_range.mpr lt,div⟩⟩⟩⟩
  have count := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at count
  have total := count.trans (sum_le_sum bound)
  rw [←mul_sum] at total
  have allrows := sum_exact_rows P R z base expo s X δ hz member power pivot_price
  change δ*(∑ Q ∈ R, ((W Q).card:ℝ)) ≤ _ at allrows
  change δ*A.card ≤ C*_
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left total hδ
    _ = C*(δ*∑ Q ∈ R, ((W Q).card:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left allrows cpos

theorem clipped_mul (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    clipped P z (m*n) ≤ clipped P z m + clipped P z n := by
  simp only [clipped,Nat.factorization_mul hm hn,Finsupp.add_apply,Nat.cast_add,mul_add,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have a := mul_nonneg (hz p hp) (Nat.cast_nonneg (m.factorization p))
  have b := mul_nonneg (hz p hp) (Nat.cast_nonneg (n.factorization p))
  grind

theorem clipped_power (P : Finset ℕ) (z : ℕ → ℝ) {q : ℕ} (hq : Nat.Prime q) (j : ℕ) :
    clipped P z (q^j) = if q ∈ P then min 1 (z q * j) else 0 := by
  unfold clipped
  rw [hq.factorization_pow]
  calc
    _ = ∑ p ∈ P, if p = q then min 1 (z q * j) else 0 := by
      apply sum_congr rfl
      intro p _
      by_cases h : p=q <;> simp [h]
    _ = _ := by simp

/-- The oversized-partner case with the cofactor pool constructed from the actual
source factorization and prices. Indices in A represent the positive integers k+1. -/
theorem oversized_atoms (P R G A : Finset ℕ) (z : ℕ → ℝ) (base expo : ℕ → ℕ)
    (s X K : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hz : ∀ p ∈ P, 0 ≤ z p)
    (member : ∀ Q ∈ R, base Q ∈ P) (prime : ∀ Q ∈ R, Nat.Prime (base Q))
    (power : ∀ Q ∈ R, Q = (base Q)^(expo Q))
    (pivot_price : ∀ Q ∈ R, δ ≤ z (base Q)*expo Q) (long : ∀ Q ∈ R, 8 ≤ Nat.sqrt (X/Q))
    (complexity : ∀ k ∈ A, (k+1).divisors.card ≤ K)
    (excess : ∀ k ∈ A, 2 < clipped P z (k+1))
    (atoms : ∀ k ∈ A, k < X ∧ ∃ Q ∈ R, ∃ g ∈ G, ∃ r j e : ℕ,
      Nat.Prime r ∧ g = r^j ∧ X < Q*g*g ∧ k+1 = Q*g*e ∧ ¬Q*(base Q) ∣ k+1) :
    δ*A.card ≤ (16*(K*(1+Real.log X)+1)*reciprocal G) *
      ∑ k ∈ saturated P z s X, price P z (s+k+1) := by
  classical
  let E := fun Q => (Icc 1 (Nat.sqrt (X/Q))).filter fun e =>
    e.divisors.card ≤ K ∧ (base Q).Coprime e ∧
      1 < min 1 (z (base Q)*expo Q) + clipped P z e
  apply oversized_sources P R G A z base expo E s X K δ hδ hz member prime power pivot_price long
  · intro Q _ e he
    obtain ⟨h,hk,_,_⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,hk⟩
  · intro Q _ e he
    exact (mem_filter.mp he).2.2
  · intro k hk
    obtain ⟨lt,Q,hQ,g,hg,r,j,e,hr,geq,large,eq,exactQ⟩ := atoms k hk
    have posQ : 0 < Q := by rw [power Q hQ]; exact pow_pos (prime Q hQ).pos _
    have posg : 0 < g := by rw [geq]; exact pow_pos hr.pos _
    have pose : 0 < e := by by_contra! h; simp [show e=0 by omega] at eq
    have ediv : e ∣ k+1 := eq ▸ dvd_mul_left .. 
    have sub : e.divisors ⊆ (k+1).divisors := fun d hd =>
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 ediv,by omega⟩
    have ec : (base Q).Coprime e := by
      apply (prime Q hQ).coprime_iff_not_dvd.mpr
      intro h
      apply exactQ
      rw [eq,Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left _ (dvd_trans h (dvd_mul_left ..))
    have atomQ : clipped P z Q = min 1 (z (base Q)*expo Q) := by
      nth_rw 1 [power Q hQ]
      simp [clipped_power P z (prime Q hQ),member Q hQ]
    have atomG : clipped P z g ≤ 1 := by
      rw [geq,clipped_power P z hr]; split <;> simp
    have h1 := clipped_mul P z hz (Nat.mul_pos posQ posg).ne' pose.ne'
    have h2 := clipped_mul P z hz posQ.ne' posg.ne'
    rw [atomQ] at h2
    have h3 := excess k hk
    rw [eq] at h3
    have good : e ∈ E Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨pose,short_cofactor
      (by omega : Q*g*e ≤ X) large posQ⟩,(card_le_card sub).trans (complexity k hk),ec,by linarith⟩
    exact ⟨Q,hQ,g,hg,e,good,lt,eq ▸ dvd_refl _⟩

/-- A dense pivot consumes a definite fraction of its own exact target row.
Only the reciprocal mass of possible cores is needed to discard such sources. -/
theorem dense_atoms (P R G A : Finset ℕ) (z : ℕ → ℝ) (base expo : ℕ → ℕ)
    (s X : ℕ) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hz : ∀ p ∈ P, 0 ≤ z p) (member : ∀ Q ∈ R, base Q ∈ P)
    (power : ∀ Q ∈ R, Q = (base Q)^(expo Q))
    (pivot_price : ∀ Q ∈ R, δ ≤ z (base Q)*expo Q)
    (dense : ∀ Q ∈ R, η*((X:ℝ)/Q) ≤ (exactRow P z (base Q) (expo Q) s X).card)
    (atoms : ∀ k ∈ A, k < X ∧ ∃ Q ∈ R, ∃ g ∈ G, Q ∣ k+1 ∧ g ∣ k+1 ∧ Q.Coprime g) :
    δ*η*A.card ≤ reciprocal G * ∑ k ∈ saturated P z s X, price P z (s+k+1) := by
  let W := fun Q => exactRow P z (base Q) (expo Q) s X
  have sub : A ⊆ R.biUnion (fun Q => sourceSites Q X G {1}) := by
    intro k hk
    obtain ⟨lt,Q,hQ,g,hg,dq,dg,cop⟩ := atoms k hk
    exact mem_biUnion.mpr ⟨Q,hQ,mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr
      ⟨1,mem_singleton_self _,mem_filter.mpr ⟨mem_range.mpr lt,by simpa using cop.mul_dvd_of_dvd_of_dvd dq dg⟩⟩⟩⟩
  have count := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at count
  have rg : 0 ≤ reciprocal G := sum_nonneg fun _ _ => by positivity
  have each (Q : ℕ) (hQ : Q ∈ R) : η*(sourceSites Q X G {1}).card ≤ (W Q).card * reciprocal G := by
    have h := source_count Q X G {1}
    simp only [reciprocal,sum_singleton,Nat.cast_one,div_one,mul_one] at h
    change _ ≤ (X:ℝ)/Q*reciprocal G at h
    have d := mul_le_mul_of_nonneg_right (dense Q hQ) rg
    change _ ≤ ((W Q).card:ℝ)*_ at d
    linarith only [mul_le_mul_of_nonneg_left h hη,d]
  have sums := sum_le_sum each
  rw [←mul_sum,←sum_mul] at sums
  have h := (mul_le_mul_of_nonneg_left count hη).trans sums
  have rows := sum_exact_rows P R z base expo s X δ hz member power pivot_price
  change δ*(∑ Q ∈ R, ((W Q).card:ℝ)) ≤ _ at rows
  linarith only [mul_le_mul_of_nonneg_left h hδ,mul_le_mul_of_nonneg_right rows rg]

/-- If the core divides the available cofactor and all its full powers exceed
the square-root cutoff, it consists of exactly one full power. -/
theorem singleton_core (S : Finset ℕ) (Q X g : ℕ) (hne : S.Nonempty)
    (whole : g = ∏ i ∈ S, i) (fit : Q*g ≤ X) (pos : 0 < g)
    (large : ∀ i ∈ S, X < Q*i*i) : ∃ i ∈ S, g = i := by
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image id hne
  have only (j : ℕ) (hj : j ∈ S) : j = i := by
    by_contra ne
    have sub : ({i,j} : Finset ℕ) ⊆ S := by
      intro k hk
      rcases mem_insert.mp hk with rfl | h
      · exact hi
      · simpa only [mem_singleton.mp h] using hj
    have div : i*j ∣ g := by
      rw [whole]
      simpa [Ne.symm ne] using prod_dvd_prod_of_subset ({i,j} : Finset ℕ) S id sub
    have less := Nat.le_of_dvd pos div
    have ord : i ≤ j := hmin j hj
    have h : Q*i*i ≤ Q*g := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left i ord).trans less)
    exact (large i hi).not_ge (h.trans fit)
  have sing : S = {i} := by ext j; simp only [mem_singleton]; exact ⟨only j,fun e => e ▸ hi⟩
  exact ⟨i,hi,by simpa [sing] using whole⟩

#print axioms singleton_core
#print axioms dense_atoms
#print axioms oversized_atoms
#print axioms oversized_sources
#print axioms sum_exact_rows
#print axioms saturated_hits
#print axioms oversized_count
#print axioms cofactor_mass
end Erdos708.OversizedPartner
