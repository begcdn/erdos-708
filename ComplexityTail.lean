module

public import Saturation
public import WitnessRank
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Erdos708.ComplexityTail
open Finset WitnessRank SparsePairTransfer OversizedPartner ArithmeticFunction

theorem pool_moment (P : Finset ℕ) (prime : ∀ p ∈ P, Nat.Prime p) (X : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ k ∈ range X, (1+c)^(P ∩ (k+1).primeFactors).card ≤
      X * Real.exp (c * reciprocal P) := by
  let d := fun S : Finset ℕ => ∏ p ∈ S, p
  have poly (k : ℕ) (hk : k ∈ range X) :
      (1+c)^(P ∩ (k+1).primeFactors).card =
      ∑ S ∈ P.powerset, if d S ∣ k+1 then c^S.card else 0 := by
    have eqs : P.powerset.filter (fun S => d S ∣ k+1) = (P ∩ (k+1).primeFactors).powerset := by
      ext S
      simp only [mem_filter,mem_powerset]
      constructor
      · rintro ⟨sub,div⟩ p hp
        exact mem_inter.mpr ⟨sub hp,Nat.mem_primeFactors.mpr ⟨prime p (sub hp),
          dvd_trans (dvd_prod_of_mem id hp) div,by omega⟩⟩
      · intro sub
        exact ⟨fun p hp => (mem_inter.mp (sub hp)).1,
          prod_primes_dvd _ (fun p hp => (prime p (mem_inter.mp (sub hp)).1).prime)
            (fun p hp => (Nat.mem_primeFactors.mp (mem_inter.mp (sub hp)).2).2.1)⟩
    rw [←sum_filter,eqs]
    simpa using prod_one_add (f:=fun _ : ℕ => c) (P ∩ (k+1).primeFactors)
  calc
    _ = ∑ S ∈ P.powerset, ∑ k ∈ range X, if d S ∣ k+1 then c^S.card else 0 := by
      rw [sum_comm]
      exact sum_congr rfl poly
    _ ≤ ∑ S ∈ P.powerset, X * (∏ p ∈ S, c/(p:ℝ)) := by
      apply sum_le_sum
      intro S _
      rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
      have h := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=d S)) (pow_nonneg hc S.card)
      simpa [d,prod_div_distrib,prod_mul_distrib,prod_inv_distrib,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
    _ = X * ∏ p ∈ P, (1+c/(p:ℝ)) := by rw [←mul_sum,prod_one_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
      calc
        _ ≤ ∏ p ∈ P, Real.exp (c/(p:ℝ)) := by
          apply prod_le_prod₀ (fun p _ => by positivity)
          intro p _
          linarith [Real.add_one_le_exp (c/(p:ℝ))]
        _ = _ := by simp [←Real.exp_sum,reciprocal,div_eq_mul_inv,mul_sum]

theorem pool_tail (P : Finset ℕ) (prime : ∀ p ∈ P, Nat.Prime p) (X R : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (((range X).filter (fun k => R < (P ∩ (k+1).primeFactors).card)).card:ℝ) * (1+c)^R ≤
      X*Real.exp (c*reciprocal P) := by
  let A := (range X).filter (fun k => R < (P ∩ (k+1).primeFactors).card)
  calc
    _ = ∑ _k ∈ A, (1+c)^R := by simp [A]
    _ ≤ ∑ k ∈ A, (1+c)^(P ∩ (k+1).primeFactors).card := by
      exact sum_le_sum fun k hk => pow_le_pow_right₀ (by linarith) (mem_filter.mp hk).2.le
    _ ≤ ∑ k ∈ range X, (1+c)^(P ∩ (k+1).primeFactors).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
    _ ≤ _ := pool_moment P prime X c hc

private theorem primesTo_inter {X k : ℕ} (hk : k ∈ range X) :
    primesTo X ∩ (k+1).primeFactors = (k+1).primeFactors := by
  apply inter_eq_right.mpr
  intro p pm
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,(Nat.le_of_dvd (by omega) dv).trans (mem_range.mp hk)⟩,pr⟩

theorem distinct_moment (X : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ k ∈ range X, (1+c)^(k+1).primeFactors.card ≤
      X * Real.exp (c * reciprocal (primesTo X)) := by
  apply le_trans _ (pool_moment (primesTo X) (fun p pm => (mem_filter.mp pm).2) X c hc)
  exact le_of_eq (sum_congr rfl fun k hk => by rw [primesTo_inter hk])

theorem distinct_tail (X R : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (((range X).filter (fun k => R < (k+1).primeFactors.card)).card:ℝ) * (1+c)^R ≤
      X*Real.exp (c*reciprocal (primesTo X)) := by
  let A := (range X).filter (fun k => R < (k+1).primeFactors.card)
  calc
    _ = ∑ _k ∈ A, (1+c)^R := by simp [A]
    _ ≤ ∑ k ∈ A, (1+c)^(k+1).primeFactors.card := by
      exact sum_le_sum fun k hk => pow_le_pow_right₀ (by linarith) (mem_filter.mp hk).2.le
    _ ≤ ∑ k ∈ range X, (1+c)^(k+1).primeFactors.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
    _ ≤ _ := distinct_moment X c hc

theorem two_pow_length {n : ℕ} (hn : n ≠ 0) : 2^n.primeFactorsList.length ≤ n := by
  have aux (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) : 2^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ]
      rw [mul_comm]
      exact Nat.mul_le_mul (hl p (by simp)) (ih (fun r hr => hl r (by simp [hr])))
  simpa [Nat.prod_primeFactorsList hn] using aux n.primeFactorsList (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)

theorem large_square {n R t : ℕ} (hn : n ≠ 0) (few : n.primeFactors.card ≤ R)
    (many : R + 2*t < n.primeFactorsList.length) :
    ∃ b, 2^t < b ∧ b^2 ∣ n := by
  obtain ⟨a,b,eq,sf⟩ := Nat.sq_mul_squarefree n
  have ha : a ≠ 0 := by intro h; simp [h] at eq; omega
  have hb : b ≠ 0 := by intro h; simp [h] at eq; omega
  have small := card_le_card (Nat.primeFactors_mono (eq ▸ dvd_mul_left a (b^2)) hn)
  have omega_a : a.primeFactorsList.length = a.primeFactors.card := by
    have h := (cardDistinctFactors_eq_cardFactors_iff_squarefree ha).mpr sf
    simpa [cardFactors_apply,cardDistinctFactors_apply,←Nat.toFinset_factors,List.card_toFinset] using h.symm
  have decomp := cardFactors_mul (pow_ne_zero 2 hb) ha
  rw [eq,cardFactors_pow] at decomp
  change n.primeFactorsList.length = 2*b.primeFactorsList.length + a.primeFactorsList.length at decomp
  have ht : t < b.primeFactorsList.length := by omega
  exact ⟨b,(Nat.pow_lt_pow_right (by decide : 1<2) ht).trans_le (two_pow_length hb),eq ▸ dvd_mul_right ..⟩

def squareHits (X B : ℕ) := (Ico B X).biUnion fun i =>
  (range X).filter (fun k => (i+1)^2 ∣ k+1)

theorem square_tail (X B : ℕ) (hB : 0 < B) : ((squareHits X B).card:ℝ) ≤ (X:ℝ)/B := by
  by_cases le : B ≤ X
  · have ct := (Nat.cast_le (α:=ℝ)).mpr (card_biUnion_le (s:=Ico B X)
        (t:=fun i => (range X).filter (fun k => (i+1)^2 ∣ k+1)))
    simp only [Nat.card_multiples,Nat.cast_sum] at ct
    apply ct.trans
    calc
      _ ≤ ∑ i ∈ Ico B X, (X:ℝ)*(1/i - 1/(i+1)) := by
        apply sum_le_sum
        intro i hi
        apply Nat.cast_div_le.trans
        have pos : (0:ℝ) < i := by exact_mod_cast hB.trans_le (mem_Ico.mp hi).1
        have hp : 0 < (i:ℝ)+1 := by positivity
        push_cast
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        field_simp
        nlinarith
      _ ≤ _ := by
        let f := fun i : ℕ => (1:ℝ)/i
        simp only [←Nat.cast_one (R:=ℝ),←Nat.cast_add]
        simp only [Nat.cast_one]
        change (∑ i ∈ Ico B X, (X:ℝ)*(f i-f (i+1))) ≤ _
        rw [←mul_sum,sum_Ico_eq_sub _ le,sum_range_sub',sum_range_sub']
        dsimp [f]
        have p : 0 ≤ (X:ℝ)*(1/X) := by positivity
        linarith only [p,show (X:ℝ)/B = X*(1/B) by ring]
  · simp [squareHits,Ico_eq_empty (by omega : ¬B<X)]; positivity

theorem large_square_mem {X k t R : ℕ} (hk : k < X) (few : (k+1).primeFactors.card ≤ R)
    (many : R+2*t < (k+1).primeFactorsList.length) : k ∈ squareHits X (2^t) := by
  obtain ⟨b,hb,div⟩ := large_square (by omega : k+1 ≠ 0) few many
  have bpos : 0 < b := (Nat.two_pow_pos t).trans hb
  have upto := Nat.le_of_dvd (by omega : 0 < k+1) div
  have ble : b ≤ b^2 := by simpa [sq] using Nat.mul_le_mul_left b (show 1 ≤ b by omega)
  refine mem_biUnion.mpr ⟨b-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨mem_range.mpr hk,?_⟩⟩
  simpa only [show b-1+1=b by omega] using div

def irregular (X R N : ℕ) := (range X).filter (fun k => ¬((k+1).primeFactors.card ≤ R ∧ (k+1).primeFactorsList.length ≤ N))

theorem irregular_bound (X R t : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ((irregular X R (R+2*t)).card:ℝ) ≤
      X*Real.exp (c*reciprocal (primesTo X))/(1+c)^R + X/(2:ℝ)^t := by
  let A := (range X).filter (fun k => R < (k+1).primeFactors.card)
  have sub : irregular X R (R+2*t) ⊆ A ∪ squareHits X (2^t) := by
    intro k hk
    obtain ⟨h,exc⟩ := mem_filter.mp hk
    by_cases few : (k+1).primeFactors.card ≤ R
    · exact mem_union_right _ (large_square_mem (mem_range.mp h) few (lt_of_not_ge (fun hm => exc ⟨few,hm⟩)))
    · exact mem_union_left _ (mem_filter.mpr ⟨h,lt_of_not_ge few⟩)
  have ct := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans (card_union_le ..))
  push_cast at ct
  have hA := (le_div_iff₀ (by positivity : 0 < (1+c)^R)).mpr (distinct_tail X R c hc)
  change (A.card:ℝ) ≤ _ at hA
  have hS := square_tail X (2^t) (Nat.two_pow_pos t)
  push_cast at hS
  exact ct.trans (add_le_add hA hS)

theorem price_log_bound (P : Finset ℕ) (z : ℕ → ℝ) (n X : ℕ) (hn : 0 < n) (hx : n ≤ X)
    (hz : ∀ p ∈ P, z p ≤ 1) : price P z n ≤ Real.log X/Real.log 2 := by
  have lf : n.primeFactorsList.length = ∑ p ∈ n.factorization.support ∪ P, n.factorization p := by
    change cardFactors n = _
    rw [cardFactors_eq_sum_factorization]
    exact Finsupp.sum_of_support_subset _ subset_union_left _ (by simp)
  have le : (∑ p ∈ P, n.factorization p) ≤ n.primeFactorsList.length := by
    rw [lf]
    exact sum_le_sum_of_subset subset_union_right
  have bound : price P z n ≤ n.primeFactorsList.length := by
    calc
      _ ≤ ∑ p ∈ P, (n.factorization p:ℝ) := by
        apply sum_le_sum
        intro p hp
        simpa using mul_le_mul_of_nonneg_right (hz p hp) (Nat.cast_nonneg (α:=ℝ) (n.factorization p))
      _ ≤ _ := by exact_mod_cast le
  have h := (two_pow_length hn.ne').trans hx
  have h' : (2:ℝ)^n.primeFactorsList.length ≤ X := by exact_mod_cast h
  have logle := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at logle
  exact bound.trans ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr logle)

theorem irregular_exponential (X R t : ℕ) (c L : ℝ) (hc : 0 ≤ c)
    (distinct_cut : c*reciprocal (primesTo X)+4*L ≤ R*Real.log (1+c))
    (repeat_cut : 4*L ≤ t*Real.log 2) :
    ((irregular X R (R+2*t)).card:ℝ) ≤ 2*X*Real.exp (-4*L) := by
  have base : 0 < 1+c := by linarith
  have first : Real.exp (c*reciprocal (primesTo X))/(1+c)^R ≤ Real.exp (-4*L) := by
    rw [←Real.exp_log base,←Real.exp_nat_mul,←Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  have second : (1:ℝ)/(2:ℝ)^t ≤ Real.exp (-4*L) := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul,one_div,←Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have e := irregular_bound X R t c hc
  rw [mul_div_assoc,div_eq_mul_one_div (X:ℝ)] at e
  linarith only [e,mul_le_mul_of_nonneg_left first (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_left second (Nat.cast_nonneg X)]

theorem exception_price (P E : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (sub : E ⊆ range X)
    (hz : ∀ p ∈ P, z p ≤ 1) : ∑ k ∈ E, price P z (k+1) ≤ E.card*(Real.log X/Real.log 2) := by
  calc
    _ ≤ ∑ _k ∈ E, (Real.log X/Real.log 2) := sum_le_sum fun k hk =>
      price_log_bound P z (k+1) X (by omega) (mem_range.mp (sub hk)) hz
    _ = _ := by simp

/-- For an equal-objective LP pair the saturated target price is bounded by
the input price. The complementary sparse range only needs this crude bound. -/
theorem saturated_budget (P A : Finset ℕ) (z y : ℕ → ℝ) (s X : ℕ)
    (sub : A ⊆ range X) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (box : ∀ k < X, 0 ≤ y k ∧ y k ≤ 1)
    (feasible : ∀ p ∈ P, (∑ k ∈ A, ((k+1).factorization p:ℝ)) ≤
      ∑ k ∈ range X, y k*(s+k+1).factorization p)
    (equal : ∑ k ∈ range X, y k = (∑ k ∈ A, price P z (k+1)) -
      ∑ k ∈ range X, HalfSample.hinge 1 (price P z (s+k+1))) :
    ((saturated P z s X).card:ℝ) ≤ ∑ k ∈ saturated P z s X, price P z (s+k+1) ∧
      ∑ k ∈ saturated P z s X, price P z (s+k+1) ≤ A.card*(Real.log X/Real.log 2) := by
  have swap : (∑ k ∈ A, price P z (k+1)) =
      ∑ p ∈ P, z p*(∑ k ∈ A, ((k+1).factorization p:ℝ)) := by
    simp only [price,mul_sum]
    rw [sum_comm]
  have cap := Saturation.saturation_count P z s X _ y (fun p hp => (hz p hp).1) box feasible (swap ▸ equal)
  rw [Saturation.saturated_price]
  have pos : 0 ≤ ∑ k ∈ range X, HalfSample.hinge 1 (price P z (s+k+1)) :=
    sum_nonneg fun _ _ => le_max_right .. 
  constructor
  · linarith
  · linarith [exception_price P A z X sub (fun p hp => (hz p hp).2)]

/-- An explicit bound relative to m = X exp(-L), valid for the original
valuation price, for the complementary sparse range. -/
theorem irregular_price (P : Finset ℕ) (z : ℕ → ℝ) (X R t : ℕ) (c L : ℝ)
    (hx : 0 < X) (hc : 0 ≤ c) (hz : ∀ p ∈ P, z p ≤ 1)
    (distinct_cut : c*reciprocal (primesTo X)+4*L ≤ R*Real.log (1+c))
    (repeat_cut : 4*L ≤ t*Real.log 2) (size : Real.log X ≤ Real.exp L) :
    ∑ k ∈ irregular X R (R+2*t), price P z (k+1) ≤
      (X*Real.exp (-L)) * ((2/Real.log 2)*Real.exp (-2*L)) := by
  have lpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lx : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hx)
  have card := irregular_exponential X R t c L hc distinct_cut repeat_cut
  have cost := exception_price P (irregular X R (R+2*t)) z X (filter_subset ..) hz
  calc
    _ ≤ (2*X*Real.exp (-4*L))*(Real.exp L/Real.log 2) :=
      cost.trans (mul_le_mul card (div_le_div_of_nonneg_right size lpos.le)
        (div_nonneg lx lpos.le) (by positivity))
    _ = _ := by
      have ee : Real.exp (-4*L)*Real.exp L = Real.exp (-L)*Real.exp (-2*L) := by
        rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
      calc
        _ = (2*X/Real.log 2)*(Real.exp (-4*L)*Real.exp L) := by ring
        _ = _ := by rw [ee]; ring

/-- The distinct-factor cutoff can be an arbitrarily small fixed fraction of L.
The reciprocal prime sum required here is o(L) in the complementary sparse regime. -/
theorem choose_cutoffs (P : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (L α : ℝ)
    (hx : 0 < X) (hL : 0 ≤ L) (hα : 0 < α) (hz : ∀ p ∈ P, z p ≤ 1)
    (mass : (Real.exp (5/α)-1)*reciprocal (primesTo X) ≤ L)
    (size : Real.log X ≤ Real.exp L) :
    ∃ R N : ℕ, (R:ℝ) ≤ α*L+1 ∧ (N:ℝ) ≤ α*L + 8*L/Real.log 2 + 3 ∧
      ∑ k ∈ irregular X R N, price P z (k+1) ≤
        (X*Real.exp (-L)) * ((2/Real.log 2)*Real.exp (-2*L)) := by
  let R := ⌈α*L⌉₊
  let t := ⌈4*L/Real.log 2⌉₊
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have loR : α*L ≤ R := Nat.le_ceil _
  have lot : 4*L/Real.log 2 ≤ t := Nat.le_ceil _
  have hiR := Nat.ceil_lt_add_one (mul_nonneg hα.le hL)
  have hit := Nat.ceil_lt_add_one (show 0 ≤ 4*L/Real.log 2 by positivity)
  change (R:ℝ) < _ at hiR
  change (t:ℝ) < _ at hit
  refine ⟨R,R+2*t,hiR.le,?_,?_⟩
  · push_cast
    simp only [div_eq_mul_inv] at hit ⊢
    linarith
  · apply irregular_price P z X R t (Real.exp (5/α)-1) L hx _ hz _ ((div_le_iff₀ lp).mp lot) size
    · exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
    · rw [show 1+(Real.exp (5/α)-1)=Real.exp (5/α) by ring,Real.log_exp]
      have bound := mul_le_mul_of_nonneg_right loR (by positivity : (0:ℝ) ≤ 5/α)
      have prod : α*L*(5/α) = 5*L := by field_simp [hα.ne']
      linarith

#print axioms saturated_budget
#print axioms choose_cutoffs
#print axioms irregular_price
#print axioms irregular_bound
#print axioms distinct_tail
#print axioms large_square
end Erdos708.ComplexityTail
