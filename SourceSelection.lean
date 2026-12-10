module

public import OrderedRows
public import Saturation

@[expose] public section

namespace Erdos708.SourceSelection
open Finset OversizedPartner ControllingPair SparsePairTransfer SparseIntersection HalfSample

def exponent (i : ℕ) := i.factorization i.minFac

noncomputable def pivots (P : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (ε : ℝ) :=
  (range (X+1)).filter fun Q => Q.minFac ∈ P ∧ Q = Q.minFac^(exponent Q) ∧
    ε ≤ z Q.minFac * exponent Q

noncomputable def denseRows (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (ε η : ℝ) :=
  (pivots P z X ε).filter fun Q =>
    η*((X:ℝ)/Q) < (exactRow P z Q.minFac (exponent Q) s X).card

noncomputable def longRows (P : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (ε : ℝ) :=
  (pivots P z X ε).filter fun Q => 8 ≤ Nat.sqrt (X/Q)

noncomputable def partners (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (ε η : ℝ) (Q : ℕ) :=
  (range Q).filter fun i => i ∈ pivots P z X ε ∧ Q ∈ pivots P z X ε ∧
    Q ∉ denseRows P z s X ε η ∧ i.minFac.Coprime Q.minFac ∧ Q*i*i ≤ X ∧ 64 ≤ i ∧ 1 ≤ η*i

noncomputable def denseLabels (R G A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.filter fun k => ∃ Q ∈ R, ∃ g ∈ G, Q ∣ k+1 ∧ g ∣ k+1 ∧ Q.Coprime g

noncomputable def largeLabels (P R G A : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact A.filter fun k => 2 < clipped P z (k+1) ∧ ∃ Q ∈ R, ∃ g ∈ G, ∃ r j e : ℕ,
    Nat.Prime r ∧ g = r^j ∧ X < Q*g*g ∧ k+1 = Q*g*e ∧ ¬Q*Q.minFac ∣ k+1

private theorem pivot_of_full (P : Finset ℕ) (z : ℕ → ℝ) {n X p : ℕ} {ε : ℝ}
    (hn : n ≤ X) (hp : p ∈ P ∩ n.primeFactors) (heavy : ε < atomPrice z n p) :
    let i := full n p
    i ∈ pivots P z X ε ∧ i.minFac = p ∧ exponent i = n.factorization p := by
  obtain ⟨pin,fact⟩ := mem_inter.mp hp
  obtain ⟨prime,div,nz⟩ := Nat.mem_primeFactors.mp fact
  have exp1 := (prime.dvd_iff_one_le_factorization nz).mp div
  have base : (full n p).minFac = p := prime.pow_minFac (by omega)
  have index : exponent (full n p) = n.factorization p := by
    unfold exponent
    rw [base]
    simp [full,prime.factorization_pow]
  have fit := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ((prime.pow_dvd_iff_le_factorization nz).mpr le_rfl)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (fit.trans hn)),?_⟩,base,index⟩
  rw [base,index]
  exact ⟨pin,rfl,heavy.le.trans (min_le_right ..)⟩

/-- The controlling core's two alternatives land in the counted exceptions or in
the same finite row pool on which the regular transfer theorem operates. -/
theorem select_source (P A : Finset ℕ) (z : ℕ → ℝ) (s X k J : ℕ) (ε η : ℝ)
    (T : ℕ → ℝ) (complex : ℕ → Prop) (regular : ∀ h, h ∣ k+1 → complex h)
    (hk : k < X) (ha : k ∈ A) (hz : ∀ p ∈ P, 0 ≤ z p)
    (hJ : 0 < J) (hε : 0 ≤ ε) (small : ε ≤ 1) (budget : 5 ≤ J*ε) (start : T 0 ≤ 1)
    (finish : reciprocal (witnesses P z X complex) < T J)
    (good : ∀ i < J, k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1)))
    (scale : ∀ i ∈ pivots P z X ε, 64 ≤ i ∧ 1 ≤ η*i)
    (excess : 2+2*ε < clipped P z (k+1)) :
    let G := corePool (witnesses P z X complex) X (T J)
    k ∈ denseLabels (denseRows P z s X ε η) G A ∨
    k ∈ largeLabels P (longRows P z X ε) G A z X ∨
    ∃ p ∈ (k+1).primeFactors, ∃ q ∈ (k+1).primeFactors, p ≠ q ∧
      full (k+1) p ∈ partners P z s X ε η (full (k+1) q) ∧
      clipped P z (k+1)-2-ε ≤ atomPrice z (k+1) p + atomPrice z (k+1) q - 1 := by
  classical
  obtain ⟨q,qm,g,gm,div,cop,qh,qex,p,pm,ne,lt,ph,pay,alt⟩ :=
    source_alternative P z X k J ε T complex regular hk hz hJ hε small budget start finish good excess
  let n := k+1
  let Q := full n q
  let i := full n p
  obtain ⟨qm',qb,qe⟩ := pivot_of_full P z (n:=n) (by dsimp [n]; omega : n ≤ X) qm qh
  obtain ⟨im,ib,ie⟩ := pivot_of_full P z (n:=n) (by dsimp [n]; omega : n ≤ X) pm ph
  by_cases dense : Q ∈ denseRows P z s X ε η
  · exact Or.inl (mem_filter.mpr ⟨ha,Q,dense,g,gm,dvd_trans (dvd_mul_right ..) div,
      dvd_trans (dvd_mul_left ..) div,cop⟩)
  rcases alt with fit | ⟨eq,large⟩
  · right; right
    refine ⟨p,(mem_inter.mp pm).2,q,(mem_inter.mp qm).2,ne,mem_filter.mpr
      ⟨mem_range.mpr lt,im,qm',dense,?_,fit,scale _ im⟩,pay⟩
    rw [ib,qb]
    exact (Nat.prime_of_mem_primeFactors (mem_inter.mp pm).2).coprime_iff_not_dvd.mpr
      (fun h => ne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors (mem_inter.mp pm).2)
        (Nat.prime_of_mem_primeFactors (mem_inter.mp qm).2)).mp h))
  · right; left
    have qpos : 0 < Q := pow_pos (Nat.prime_of_mem_primeFactors (mem_inter.mp qm).2).pos _
    have bound := Nat.le_of_dvd (Nat.succ_pos k) div
    have lim : 64 ≤ X/Q := (Nat.le_div_iff_mul_le qpos).mpr (by
      have low : 64 ≤ g := eq ▸ (scale _ im).1
      calc
        64*Q ≤ g*Q := Nat.mul_le_mul_right Q low
        _ = Q*g := Nat.mul_comm ..
        _ ≤ X := bound.trans (by omega))
    have long : Q ∈ longRows P z X ε := mem_filter.mpr ⟨qm',Nat.le_sqrt.mpr lim⟩
    obtain ⟨e,repr⟩ := div
    have ex : ¬ Q*Q.minFac ∣ n := by change (full n q).minFac = q at qb; change ¬full n q * (full n q).minFac ∣ n; rw [qb]; exact qex
    have pr := Nat.prime_of_mem_primeFactors (mem_inter.mp pm).2
    exact mem_filter.mpr ⟨ha,by linarith,Q,long,g,gm,p,n.factorization p,e,pr,eq,large,repr,ex⟩

theorem pivot_scale (P : Finset ℕ) (z : ℕ → ℝ) (s X a D : ℕ) (ε η : ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) (he : ε ≤ 1)
    (amplify : 1 < (a:ℝ)*ε) (cut : 64 ≤ D) (length : 1 ≤ η*D) (hη : 0 ≤ η)
    (sat : (saturated P z s X).card < X/(D^a)) :
    ∀ i ∈ pivots P z X ε, 64 ≤ i ∧ 1 ≤ η*i := by
  intro i hi
  obtain ⟨_,pin,repr,price⟩ := mem_filter.mp hi
  have heavy := amplify.trans_le (mul_le_mul_of_nonneg_left (le_min he price) (Nat.cast_nonneg a))
  have h := Saturation.power_test P z s X i.minFac (exponent i) a (D^a) hz (hp _ pin) pin sat heavy
  rw [←repr] at h
  have le : D ≤ i := le_of_not_gt fun small => h.not_ge (Nat.pow_le_pow_left small.le _)
  exact ⟨cut.trans le,length.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le) hη)⟩

theorem rejection_bounds (P G A : Finset ℕ) (z : ℕ → ℝ) (s X K : ℕ) (ε η : ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) (he : 0 ≤ ε) (hη : 0 ≤ η)
    (sub : A ⊆ range X) (comp : ∀ k ∈ A, (k+1).divisors.card ≤ K) :
    let S := ∑ k ∈ saturated P z s X, price P z (s+k+1)
    ε*η*(denseLabels (denseRows P z s X ε η) G A).card ≤ reciprocal G*S ∧
    ε*(largeLabels P (longRows P z X ε) G A z X).card ≤ 16*(K*(1+Real.log X)+1)*reciprocal G*S := by
  classical
  constructor
  · apply dense_atoms P (denseRows P z s X ε η) G (denseLabels (denseRows P z s X ε η) G A) z Nat.minFac exponent s X ε η he hη hz
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.1
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.2.1
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.2.2
    · intro Q h; exact (mem_filter.mp h).2.le
    · intro k h
      exact ⟨mem_range.mp (sub (mem_filter.mp h).1),(mem_filter.mp h).2⟩
  · apply oversized_atoms P (longRows P z X ε) G (largeLabels P (longRows P z X ε) G A z X) z Nat.minFac exponent s X K ε he hz
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.1
    · intro Q h; exact hp _ (mem_filter.mp (mem_filter.mp h).1).2.1
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.2.1
    · intro Q h; exact (mem_filter.mp (mem_filter.mp h).1).2.2.2
    · intro Q h; exact (mem_filter.mp h).2
    · intro k h; exact comp k (mem_filter.mp h).1
    · intro k h; exact (mem_filter.mp h).2.1
    · intro k h; exact ⟨mem_range.mp (sub (mem_filter.mp h).1),(mem_filter.mp h).2.2⟩

/-- A finite comparison for all inputs surviving the complexity and intersection
cutoffs. The dense and oversized exceptions are exactly those in rejection_bounds. -/
theorem selected_transfer (P A : Finset ℕ) (z : ℕ → ℝ) (s X J : ℕ) (ε η : ℝ)
    (T : ℕ → ℝ) (complex : ℕ → Prop) (hp : ∀ p ∈ P, Nat.Prime p)
    (hz : ∀ p ∈ P, 0 ≤ z p) (sub : A ⊆ range X)
    (regular : ∀ k ∈ A, ∀ h, h ∣ k+1 → complex h)
    (hJ : 0 < J) (he : 0 ≤ ε) (small : ε ≤ 1) (hη : 0 ≤ η) (tiny : η < 1/512)
    (room : 5 ≤ J*ε) (start : T 0 ≤ 1) (finish : reciprocal (witnesses P z X complex) < T J)
    (good : ∀ k ∈ A, ∀ i < J, k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1)))
    (scale : ∀ i ∈ pivots P z X ε, 64 ≤ i ∧ 1 ≤ η*i) :
    let G := corePool (witnesses P z X complex) X (T J)
    let D := denseLabels (denseRows P z s X ε η) G A
    let O := largeLabels P (longRows P z X ε) G A z X
    ∑ k ∈ A, hinge 2 (price P z (k+1)) ≤
      DivisorIntervalTransfer.block (fun n => hinge 1 (price P z n)) s X +
      (2*ε+144*η*(1+ε))*A.card + (1+ε)*(D.card+O.card) := by
  classical
  dsimp only
  let G := corePool (witnesses P z X complex) X (T J)
  let D := denseLabels (denseRows P z s X ε η) G A
  let O := largeLabels P (longRows P z X ε) G A z X
  let R := A \ (D ∪ O)
  let F := partners P z s X ε η
  let H := fun k => hinge 2 (clipped P z (k+1))
  have cap (k) (hk : k ∈ A) : H k ≤ 1+ε := by
    have h := source_price_bound P z X k J ε T complex (regular k hk) (mem_range.mp (sub hk))
      hz hJ he small room start finish (good k hk)
    apply max_le <;> linarith
  have rs : R ⊆ A := sdiff_subset
  have rsize : (R.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card rs
  have bound : ∑ k ∈ R, H k ≤ (1+ε)*A.card := by
    calc
      _ ≤ ∑ _k ∈ R, (1+ε) := sum_le_sum fun k hk => cap k (rs hk)
      _ = (1+ε)*R.card := by simp [add_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left rsize (by linarith)
  have trans := OrderedRows.regular_clipped_transfer P R F z s X ε η _ he hη tiny hp hz
    (rs.trans sub) (by
      intro Q _ i hi
      obtain ⟨lt,im,qm,_,cop,_⟩ := mem_filter.mp hi
      obtain ⟨_,ip,ie,_⟩ := mem_filter.mp im
      obtain ⟨_,qp,qe,_⟩ := mem_filter.mp qm
      exact ⟨mem_range.mp lt,ip,qp,cop,ie,qe⟩)
    (by intro Q _ i hi; exact (mem_filter.mp hi).2.2.2.2.2)
    (by
      intro Q _ ne
      obtain ⟨i,hi⟩ := ne
      obtain ⟨_,_,qm,nd,_⟩ := mem_filter.mp hi
      exact le_of_not_gt fun h => nd (mem_filter.mpr ⟨qm,h⟩))
    (by
      intro k hk excess
      have ha := rs hk
      rcases select_source P A z s X k J ε η T complex (regular k ha) (mem_range.mp (sub ha))
        ha hz hJ he small room start finish (good k ha) scale excess with d | o | pay
      · exact False.elim ((mem_sdiff.mp hk).2 (mem_union_left O d))
      · exact False.elim ((mem_sdiff.mp hk).2 (mem_union_right D o))
      · exact pay) bound
  have extras : ∑ k ∈ A \ R, H k ≤ (1+ε)*(D.card+O.card) := by
    have ss : A \ R ⊆ D ∪ O := by
      intro k hk
      by_contra miss
      exact (mem_sdiff.mp hk).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,miss⟩)
    have count := (card_le_card ss).trans (card_union_le ..)
    calc
      _ ≤ ∑ _k ∈ A \ R, (1+ε) := sum_le_sum fun k hk => cap k (mem_sdiff.mp hk).1
      _ = (1+ε)*(A \ R).card := by simp [add_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by linarith)
  rw [add_assoc]
  apply ClippingTransfer.lift_hinge P A z s X _ hp hz sub
  have split := sum_sdiff rs (f:=H)
  change ∑ k ∈ A, H k ≤ _
  rw [←split]
  change (∑ k ∈ R, H k) ≤ _ at trans
  change _ ≤ DivisorIntervalTransfer.block (fun n => hinge 1 (clipped P z n)) s X +
    ((2*ε+144*η*(1+ε))*A.card + (1+ε)*(D.card+O.card))
  linarith only [extras,trans,mul_le_mul_of_nonneg_left rsize (by linarith : 0 ≤ 2*ε)]

#print axioms selected_transfer

#print axioms rejection_bounds
#print axioms pivot_scale

#print axioms select_source
end Erdos708.SourceSelection
