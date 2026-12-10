module

public import SparseIntersection
public import OversizedPartner

@[expose] public section

namespace Erdos708.ControllingPair
open Finset SparseIntersection OversizedPartner

/-- A light item always fits one of J bins: before insertion at least one
bin has load at most ε, since all loads sum to at most Jε. -/
theorem group_light (F : Finset ℕ) (w : ℕ → ℝ) (J : ℕ) (hJ : 0 < J)
    (B ε : ℝ) (hB : 0 < B) (nonneg : ∀ i ∈ F, 0 ≤ w i)
    (light : ∀ i ∈ F, w i < B-ε) (total : ∑ i ∈ F, w i ≤ J*ε) :
    ∃ color : ℕ → Fin J, ∀ j, ∑ i ∈ F.filter (fun i => color i = j), w i < B := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hJ⟩, by simpa using fun _ => hB⟩
  | @insert a S ha ih =>
    have sub := subset_insert a S
    have wa := nonneg a (mem_insert_self ..)
    rw [sum_insert ha] at total
    obtain ⟨c,bounded⟩ := ih (fun i hi => nonneg i (sub hi)) (fun i hi => light i (sub hi)) (by linarith)
    have choose : ∃ j : Fin J, ∑ i ∈ S.filter (fun i => c i = j), w i ≤ ε := by
      by_contra! all
      have hne : (univ : Finset (Fin J)).Nonempty := ⟨⟨0,hJ⟩,mem_univ _⟩
      have h := sum_lt_sum_of_nonempty hne (fun j _ => all j)
      rw [sum_fiberwise_of_maps_to (fun i _ => mem_univ (c i))] at h
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
      linarith
    obtain ⟨j,hj⟩ := choose
    let d := fun i => if i=a then j else c i
    refine ⟨d,?_⟩
    intro l
    have same : S.filter (fun i => d i=l) = S.filter (fun i => c i=l) := by
      apply filter_congr
      intro i hi
      simp [d,show i ≠ a from fun h => ha (h ▸ hi)]
    rw [filter_insert,same]
    by_cases eq : j=l
    · subst l
      have fresh : a ∉ S.filter (fun i => c i=j) := fun h => ha (mem_filter.mp h).1
      simp only [d,if_pos rfl,ite_true,sum_insert fresh]
      linarith [light a (mem_insert_self ..)]
    · simp [d,eq,bounded l]

def atomProd (F : Finset ℕ) (pow : ℕ → ℕ) := ∏ p ∈ F, pow p

theorem inter_gcd {F A B : Finset ℕ} {pow : ℕ → ℕ}
    (distinct : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (pow p).Coprime (pow q))
    (ha : A ⊆ F) (hb : B ⊆ F) :
    atomProd (A ∩ B) pow = (atomProd A pow).gcd (atomProd B pow) := by
  have cop : (atomProd (A \ B) pow).Coprime (atomProd (B \ A) pow) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact distinct p (ha (mem_sdiff.mp hp).1) q (hb (mem_sdiff.mp hq).1)
      (fun h => (mem_sdiff.mp hp).2 (h ▸ (mem_sdiff.mp hq).1))
  unfold atomProd
  rw [←prod_inter_mul_prod_sdiff A B pow,←prod_inter_mul_prod_sdiff B A pow,inter_comm B A,Nat.gcd_mul_left]
  change _ = _ * (atomProd (A \ B) pow).gcd (atomProd (B \ A) pow)
  rw [cop.gcd_eq_one,mul_one]

/-- The entire canonical product of the expensive atoms is a heavy common
divisor. No choice of a particular surviving prime is needed to define it. -/
theorem controlling_core (F H : Finset ℕ) (pow : ℕ → ℕ) (w : ℕ → ℝ)
    (X k J : ℕ) (T : ℕ → ℝ) (D ε : ℝ) (hJ : 0 < J) (hk : k < X)
    (div : atomProd F pow ∣ k+1)
    (distinct : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (pow p).Coprime (pow q))
    (nonneg : ∀ p ∈ F, 0 ≤ w p) (limit : ∑ p ∈ F, w p ≤ J*ε)
    (excess : D < ∑ p ∈ F, w p)
    (admissible : ∀ A ⊆ F, D < ∑ p ∈ A, w p → atomProd A pow ∈ H)
    (start : T 0 ≤ 1) (finish : (∑ h ∈ H, (1:ℝ)/h) < T J)
    (good : ∀ i < J, k ∉ bad X H (Icc 1 X) (T i) (T (i+1))) :
    let C := F.filter (fun p => (∑ x ∈ F, w x)-D-ε ≤ w p)
    C.Nonempty ∧ T J ≤ mass H (atomProd C pow) ∧ atomProd C pow ∣ k+1 := by
  classical
  let B := (∑ p ∈ F, w p)-D
  let low := F.filter (fun p => w p < B-ε)
  have sub : low ⊆ F := filter_subset .. 
  have cost : ∑ p ∈ low, w p ≤ J*ε :=
    (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => nonneg p hp)).trans limit
  obtain ⟨c,loads⟩ := group_light low w J hJ B ε (sub_pos.mpr excess)
    (fun p hp => nonneg p (sub hp)) (fun p hp => (mem_filter.mp hp).2) cost
  let bin := fun i : ℕ => low.filter (fun p => (c p).val = i)
  let keep := fun i : ℕ => F.filter (fun p => p ∉ low ∨ i ≤ (c p).val)
  let witness := fun i : ℕ => F \ bin i
  have startSet : keep 0 = F := by simp [keep]
  have nextSet (i : ℕ) : keep (i+1) = keep i ∩ witness i := by
    ext p
    simp only [keep,witness,bin,mem_inter,mem_sdiff,mem_filter]
    by_cases hp : p ∈ F <;> by_cases h : p ∈ low <;> (simp [hp,h] <;> omega)
  have witnesses (i : ℕ) (hi : i < J) : atomProd (witness i) pow ∈ H := by
    have bs : bin i ⊆ F := (filter_subset ..).trans sub
    have load := loads ⟨i,hi⟩
    have eqs : bin i = low.filter (fun p => c p = ⟨i,hi⟩) := by
      apply filter_congr
      intro p _
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [←eqs] at load
    apply admissible _ sdiff_subset
    have rem := sum_sdiff (f:=w) bs
    change D < ∑ p ∈ F \ bin i, w p
    dsimp [B] at load
    linarith
  have step (i : ℕ) (hi : i < J) :
      atomProd (witness i) pow ∈ H ∧ atomProd (witness i) pow ∣ k+1 ∧
      atomProd (keep (i+1)) pow = (atomProd (keep i) pow).gcd (atomProd (witness i) pow) := by
    refine ⟨witnesses i hi,dvd_trans (prod_dvd_prod_of_subset _ _ pow sdiff_subset) div,?_⟩
    rw [nextSet]
    exact inter_gcd distinct (filter_subset ..) sdiff_subset
  have c0 : T 0 ≤ mass H (atomProd (keep 0) pow) := by
    rw [startSet]
    exact start.trans (witness_mass (admissible F Subset.rfl excess) (Nat.pos_of_dvd_of_pos div (by omega)))
  have final := chain_mass T hk good (fun i => atomProd (keep i) pow) (fun i => atomProd (witness i) pow)
    c0 (startSet ▸ div) step J le_rfl
  let C := F.filter (fun p => (∑ x ∈ F, w x)-D-ε ≤ w p)
  have endSet : keep J = C := by
    ext p
    simp only [keep,C,low,mem_filter]
    have lt := (c p).isLt
    dsimp [B]
    grind
  change C.Nonempty ∧ _ ∧ _
  rw [endSet] at final
  refine ⟨?_,final⟩
  by_contra! empty
  have zero : C = ∅ := empty
  have large := final.1
  rw [zero] at large
  exact finish.not_ge (by simpa [atomProd,mass] using large)

def full (n p : ℕ) := p ^ n.factorization p

noncomputable def atomPrice (z : ℕ → ℝ) (n p : ℕ) := min 1 (z p * n.factorization p)

theorem prod_exponents (A : Finset ℕ) (n p : ℕ) (prime : ∀ t ∈ A, Nat.Prime t) :
    (atomProd A (full n)).factorization p = if p ∈ A then n.factorization p else 0 := by
  unfold atomProd full
  rw [Nat.factorization_prod_apply (fun a ha => pow_ne_zero _ (prime a ha).ne_zero)]
  calc
    _ = ∑ a ∈ A, if a=p then n.factorization p else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [(prime a ha).factorization_pow]
      by_cases h : a=p <;> simp [h]
    _ = _ := by simp

theorem prod_price (P A : Finset ℕ) (z : ℕ → ℝ) (n : ℕ)
    (sub : A ⊆ P) (prime : ∀ t ∈ A, Nat.Prime t) :
    clipped P z (atomProd A (full n)) = ∑ p ∈ A, atomPrice z n p := by
  unfold clipped
  calc
    _ = ∑ p ∈ P, if p ∈ A then atomPrice z n p else 0 := by
      apply sum_congr rfl
      intro p _
      rw [prod_exponents A n p prime]
      by_cases h : p ∈ A <;> simp [h,atomPrice]
    _ = _ := by
      rw [←sum_filter]
      have eqs : P.filter (fun p => p ∈ A) = A := by
        ext p; exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
      rw [eqs]

noncomputable def witnesses (P : Finset ℕ) (z : ℕ → ℝ) (X : ℕ) (complex : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun h => complex h ∧ 1 < clipped P z h ∧ ∀ p : ℕ, h*full h p ≤ X)

theorem full_product_dvd {n : ℕ} (hn : n ≠ 0) {A : Finset ℕ} (ha : A ⊆ n.primeFactors) :
    atomProd A (full n) ∣ n := by
  have hd := prod_dvd_prod_of_subset _ _ (full n) ha
  simpa only [atomProd,full,←Nat.prod_primeFactors_pow_factorization hn] using hd

theorem admissible_product (P F A : Finset ℕ) (z : ℕ → ℝ) (X k q : ℕ)
    (complex : ℕ → Prop) (regular : ∀ h, h ∣ k+1 → complex h)
    (hk : k < X) (inF : A ⊆ F) (inP : F ⊆ P) (prime : ∀ p ∈ F, Nat.Prime p)
    (pivot : Nat.Prime q) (apart : q ∉ F) (bases : F ⊆ (k+1).primeFactors)
    (order : ∀ p ∈ F, full (k+1) p ≤ full (k+1) q)
    (price : 1 < ∑ p ∈ A, atomPrice z (k+1) p) :
    atomProd A (full (k+1)) ∈ witnesses P z X complex := by
  classical
  let n := k+1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have divA : atomProd A (full n) ∣ n := full_product_dvd hn (Subset.trans inF bases)
  have divQ : full n q ∣ n := (pivot.pow_dvd_iff_le_factorization hn).mpr le_rfl
  have cop : (atomProd A (full n)).Coprime (full n q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact Nat.coprime_pow_primes _ _ (prime p (inF hp)) pivot (fun h => apart (h ▸ inF hp))
  have both := Nat.le_of_dvd hn.bot_lt (cop.mul_dvd_of_dvd_of_dvd divA divQ)
  have nx : n ≤ X := by dsimp [n]; omega
  have small := (Nat.le_of_dvd hn.bot_lt divA).trans nx
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos divA hn.bot_lt,small⟩,
    regular _ divA,?_,?_⟩
  · rwa [prod_price _ _ _ _ (Subset.trans inF inP) (fun p hp => prime p (inF hp))]
  · intro p
    change atomProd A (full n) * p^(atomProd A (full n)).factorization p ≤ X
    rw [prod_exponents A n p (fun t ht => prime t (inF ht))]
    by_cases hp : p ∈ A
    · simp only [hp,if_true]
      exact (Nat.mul_le_mul_left _ (order p (inF hp))).trans (both.trans nx)
    · simpa [hp] using small

noncomputable def corePool (H : Finset ℕ) (X : ℕ) (t : ℝ) :=
  (Icc 1 X).filter (fun g => t ≤ mass H g)

/-- For the actual price and admissible-divisor family, every atom of the core
pairs with the pivot at the required price. The core is chosen from one global pool. -/
theorem selected_core (P F : Finset ℕ) (z : ℕ → ℝ) (X k q J : ℕ) (ε : ℝ)
    (T : ℕ → ℝ) (complex : ℕ → Prop) (regular : ∀ h, h ∣ k+1 → complex h)
    (hk : k < X) (inP : F ⊆ P) (bases : F ⊆ (k+1).primeFactors)
    (pivot : Nat.Prime q) (apart : q ∉ F)
    (order : ∀ p ∈ F, full (k+1) p ≤ full (k+1) q)
    (hz : ∀ p ∈ P, 0 ≤ z p) (hJ : 0 < J)
    (limit : ∑ p ∈ F, atomPrice z (k+1) p ≤ J*ε)
    (excess : 1 < ∑ p ∈ F, atomPrice z (k+1) p)
    (start : T 0 ≤ 1) (finish : (∑ h ∈ witnesses P z X complex, (1:ℝ)/h) < T J)
    (good : ∀ i < J, k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1))) :
    ∃ C ⊆ F, C.Nonempty ∧
      atomProd C (full (k+1)) ∈ corePool (witnesses P z X complex) X (T J) ∧
      (full (k+1) q)*(atomProd C (full (k+1))) ∣ k+1 ∧
      (full (k+1) q).Coprime (atomProd C (full (k+1))) ∧
      ∀ p ∈ C, (∑ x ∈ F, atomPrice z (k+1) x)-1-ε ≤ atomPrice z (k+1) p := by
  let n := k+1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have prime (p) (hp : p ∈ F) := Nat.prime_of_mem_primeFactors (bases hp)
  have distinct (p : ℕ) (hp : p ∈ F) (r : ℕ) (hr : r ∈ F) (ne : p ≠ r) :
      (full n p).Coprime (full n r) := Nat.coprime_pow_primes _ _ (prime p hp) (prime r hr) ne
  let C := F.filter (fun p => (∑ x ∈ F, atomPrice z n x)-1-ε ≤ atomPrice z n p)
  have sub : C ⊆ F := filter_subset ..
  obtain ⟨ne,heavy,div⟩ := controlling_core F (witnesses P z X complex) (full n) (atomPrice z n)
    X k J T 1 ε hJ hk (full_product_dvd hn bases) distinct
    (fun p hp => le_min (by norm_num) (mul_nonneg (hz p (inP hp)) (Nat.cast_nonneg _))) limit excess
    (fun A ha price => admissible_product P F A z X k q complex regular hk ha inP prime pivot apart bases order price)
    start finish good
  change atomProd C (full n) ∣ n at div
  have hcop : (full n q).Coprime (atomProd C (full n)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact Nat.coprime_pow_primes _ _ pivot (prime p (sub hp)) (fun h => apart (h ▸ sub hp))
  refine ⟨C,sub,ne,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos div hn.bot_lt,
    (Nat.le_of_dvd hn.bot_lt div).trans (by dsimp [n]; omega)⟩,heavy⟩,
    hcop.mul_dvd_of_dvd_of_dvd ((pivot.pow_dvd_iff_le_factorization hn).mpr le_rfl) div,hcop,?_⟩
  exact fun p hp => (mem_filter.mp hp).2

/-- A first crossing of a threshold overshoots by at most one atom price. -/
theorem first_crossing (S : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (cap : ∀ p ∈ S, w p ≤ 1) (crossed : t < ∑ p ∈ S, w p) :
    ∃ A ⊆ S, t < ∑ p ∈ A, w p ∧ ∑ p ∈ A, w p ≤ t+1 := by
  induction S using Finset.induction_on with
  | empty => simp at crossed; linarith
  | @insert p S hp ih =>
    by_cases earlier : t < ∑ r ∈ S, w r
    · obtain ⟨A,sub,lo,hi⟩ := ih (fun x hx => cap x (mem_insert_of_mem hx)) earlier
      exact ⟨A,Subset.trans sub (subset_insert ..),lo,hi⟩
    · refine ⟨insert p S,Subset.rfl,crossed,?_⟩
      rw [sum_insert hp]
      linarith [cap p (mem_insert_self ..),le_of_not_gt earlier]

theorem price_on_bases (P : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) :
    clipped P z n = ∑ p ∈ P ∩ n.primeFactors, atomPrice z n p := by
  symm
  apply sum_subset inter_subset_left
  intro p hp h
  have absent : p ∉ n.primeFactors := fun hm => h (mem_inter.mpr ⟨hp,hm⟩)
  have exp0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp absent
  simp [atomPrice,exp0]

/-- The first crossing and the controlling core give a price bound uniform in
the number of prime factors on every regular source outside the exceptional set. -/
theorem source_price_bound (P : Finset ℕ) (z : ℕ → ℝ) (X k J : ℕ) (ε : ℝ)
    (T : ℕ → ℝ) (complex : ℕ → Prop) (regular : ∀ h, h ∣ k+1 → complex h)
    (hk : k < X) (hz : ∀ p ∈ P, 0 ≤ z p) (hJ : 0 < J) (hε : 0 ≤ ε) (small : ε ≤ 1)
    (budget : 5 ≤ J*ε) (start : T 0 ≤ 1)
    (finish : (∑ h ∈ witnesses P z X complex, (1:ℝ)/h) < T J)
    (good : ∀ i < J, k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1))) :
    clipped P z (k+1) ≤ 3+ε := by
  classical
  let n := k+1
  let S := P ∩ n.primeFactors
  let w := atomPrice z n
  by_contra! high
  rw [price_on_bases] at high
  obtain ⟨A,sub,above,below⟩ := first_crossing S w (3+ε) (by linarith)
    (fun p _ => min_le_left ..) high
  have ne : A.Nonempty := by
    by_contra! hempty
    rw [hempty,sum_empty] at above
    linarith
  obtain ⟨q,hq,maximal⟩ := A.exists_max_image (full n) ne
  let F := A.erase q
  have finA : F ⊆ A := erase_subset ..
  have pin : F ⊆ P := fun _ h => (mem_inter.mp (sub (finA h))).1
  have bases : F ⊆ n.primeFactors := fun _ h => (mem_inter.mp (sub (finA h))).2
  have hs := sum_erase_add A w hq
  change (∑ p ∈ F, w p) + w q = ∑ p ∈ A, w p at hs
  have qcap : w q ≤ 1 := min_le_left ..
  have qpos : 0 ≤ w q := le_min (by norm_num) (mul_nonneg (hz q (mem_inter.mp (sub hq)).1) (Nat.cast_nonneg _))
  have lim : ∑ p ∈ F, w p ≤ J*ε := by linarith
  have exc : 1 < ∑ p ∈ F, w p := by linarith
  obtain ⟨C,_,cn,_,_,_,pay⟩ := selected_core P F z X k q J ε T complex regular hk pin bases
    (Nat.prime_of_mem_primeFactors (mem_inter.mp (sub hq)).2) (by simp [F])
    (fun p hp => maximal p (finA hp)) hz hJ lim exc start finish good
  obtain ⟨p,hp⟩ := cn
  have low := pay p hp
  change (∑ t ∈ F, w t)-1-ε ≤ w p at low
  have pcap : w p ≤ 1 := min_le_left ..
  linarith

theorem full_injective {n : ℕ} : Set.InjOn (full n) (n.primeFactors : Set ℕ) := by
  intro p hp r hr eq
  have pp := Nat.prime_of_mem_primeFactors hp
  have pr := Nat.prime_of_mem_primeFactors hr
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have hpos := (pp.dvd_iff_one_le_factorization hn).mp (Nat.mem_primeFactors.mp hp).2.1
  by_contra ne
  have e := congrArg (fun m : ℕ => m.factorization p) eq
  simp only [full,pp.factorization_pow,pr.factorization_pow,Finsupp.single_apply] at e
  simp [Ne.symm ne] at e
  omega

/-- An actual source supplies both a globally heavy core and an exact pivot.
Either the paying partner is small enough for the regular row comparison, or
the core is a single full power and the oversized-partner count applies. -/
theorem source_alternative (P : Finset ℕ) (z : ℕ → ℝ) (X k J : ℕ) (ε : ℝ)
    (T : ℕ → ℝ) (complex : ℕ → Prop) (regular : ∀ h, h ∣ k+1 → complex h)
    (hk : k < X) (hz : ∀ p ∈ P, 0 ≤ z p) (hJ : 0 < J) (hε : 0 ≤ ε) (small : ε ≤ 1)
    (budget : 5 ≤ J*ε) (start : T 0 ≤ 1)
    (finish : (∑ h ∈ witnesses P z X complex, (1:ℝ)/h) < T J)
    (good : ∀ i < J, k ∉ bad X (witnesses P z X complex) (Icc 1 X) (T i) (T (i+1)))
    (excess : 2+2*ε < clipped P z (k+1)) :
    let n := k+1
    ∃ q ∈ P ∩ n.primeFactors, ∃ g ∈ corePool (witnesses P z X complex) X (T J),
      (full n q)*g ∣ n ∧ (full n q).Coprime g ∧ ε < atomPrice z n q ∧
      ¬(full n q)*q ∣ n ∧
      ∃ p ∈ P ∩ n.primeFactors, p ≠ q ∧ full n p < full n q ∧ ε < atomPrice z n p ∧
        clipped P z n - 2 - ε ≤ atomPrice z n p + atomPrice z n q - 1 ∧
        (full n q * full n p * full n p ≤ X ∨ (g = full n p ∧ X < full n q*g*g)) := by
  classical
  let n := k+1
  let S := P ∩ n.primeFactors
  let w := atomPrice z n
  have total : clipped P z n = ∑ p ∈ S, w p := price_on_bases P z n
  have ne : S.Nonempty := by
    by_contra! hempty
    rw [hempty,sum_empty] at total
    change 2+2*ε < clipped P z n at excess
    linarith
  obtain ⟨q,hq,maximal⟩ := S.exists_max_image (full n) ne
  let F := S.erase q
  have pin : F ⊆ P := fun _ hp => (mem_inter.mp (mem_erase.mp hp).2).1
  have bases : F ⊆ n.primeFactors := fun _ hp => (mem_inter.mp (mem_erase.mp hp).2).2
  have hs := sum_erase_add S w hq
  change (∑ p ∈ F, w p)+w q = _ at hs
  have pc (p) : w p ≤ 1 := min_le_left .. 
  have qpos : 0 ≤ w q := le_min (by norm_num) (mul_nonneg (hz q (mem_inter.mp hq).1) (Nat.cast_nonneg _))
  have bound := source_price_bound P z X k J ε T complex regular hk hz hJ hε small budget start finish good
  change clipped P z n ≤ _ at bound
  change 2+2*ε < clipped P z n at excess
  have limit : ∑ p ∈ F, w p ≤ J*ε := by linarith
  have exc : 1 < ∑ p ∈ F, w p := by linarith [pc q]
  have qprime := Nat.prime_of_mem_primeFactors (mem_inter.mp hq).2
  obtain ⟨C,sub,cn,heavy,div,cop,pay⟩ := selected_core P F z X k q J ε T complex regular hk pin bases
    qprime (by simp [F]) (fun p hp => maximal p (mem_erase.mp hp).2)
    hz hJ limit exc start finish good
  let g := atomProd C (full n)
  have price (p : ℕ) (hp : p ∈ C) : clipped P z n - 2 - ε ≤ w p+w q-1 := by
    have h := pay p hp
    change (∑ x ∈ F, w x)-1-ε ≤ w p at h
    linarith
  have hn : n ≠ 0 := by dsimp [n]; omega
  have exactQ : ¬full n q*q ∣ n := by simpa [full,←pow_succ] using Nat.pow_succ_factorization_not_dvd hn qprime
  obtain ⟨r,hr⟩ := cn
  refine ⟨q,hq,g,heavy,div,cop,?_,exactQ,?_⟩
  · change ε < w q; linarith [price r hr,pc r]
  have finishPair (p : ℕ) (hp : p ∈ C) : p ≠ q ∧ full n p < full n q ∧ ε < w p ∧
      clipped P z n - 2 - ε ≤ w p + w q - 1 := by
    have h := mem_erase.mp (sub hp)
    have neq := h.1
    have hpow : full n p ≠ full n q := fun he => neq
      (full_injective (bases (sub hp)) (mem_inter.mp hq).2 he)
    exact ⟨neq,lt_of_le_of_ne (maximal p h.2) hpow,by linarith [price p hp,pc q],price p hp⟩
  by_cases has : ∃ p ∈ C, full n q * full n p * full n p ≤ X
  · obtain ⟨p,hp,hfit⟩ := has
    obtain ⟨a,b,c,d⟩ := finishPair p hp
    exact ⟨p,(mem_erase.mp (sub hp)).2,a,b,c,d,Or.inl hfit⟩
  · push Not at has
    let A := C.image (full n)
    have whole : g = ∏ i ∈ A, i := by
      dsimp [A,g,atomProd]
      rw [prod_image]
      intro a ha b hb he
      exact full_injective (bases (sub ha)) (bases (sub hb)) he
    have gp : 0 < g := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (bases (sub hp))).pos _
    have fit := (Nat.le_of_dvd hn.bot_lt div).trans (show n ≤ X by dsimp [n]; omega)
    obtain ⟨i,hi,eq⟩ := singleton_core A (full n q) X g ⟨full n r,mem_image.mpr ⟨r,hr,rfl⟩⟩ whole fit gp (by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact has p hp)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b,c,d⟩ := finishPair p hp
    exact ⟨p,(mem_erase.mp (sub hp)).2,a,b,c,d,Or.inr ⟨eq,by rw [eq]; exact has p hp⟩⟩

noncomputable def exceptions (H : Finset ℕ) (X J : ℕ) (r : ℝ) :=
  (range J).biUnion fun i => bad X H (Icc 1 X) (r^i) (r^(i+1))

theorem outside_steps {H : Finset ℕ} {X J k : ℕ} {r : ℝ} (hk : k ∉ exceptions H X J r) :
    ∀ i < J, k ∉ bad X H (Icc 1 X) (r^i) (r^(i+1)) :=
  fun i hi hm => hk (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hm⟩)

theorem family_bounds (P : Finset ℕ) (z : ℕ → ℝ) (X J K : ℕ) (r : ℝ)
    (hr : 0 < r) (complex : ℕ → Prop) (hK : ∀ h, complex h → h.divisors.card ≤ K) :
    let H := witnesses P z X complex
    let G := corePool H X (r^J)
    let Z := exceptions H X J r
    r^J * SparsePairTransfer.reciprocal G ≤ K * SparsePairTransfer.reciprocal H ∧
      (Z.card:ℝ) ≤ J*(X*(K^2*r*SparsePairTransfer.reciprocal H)) := by
  classical
  let H := witnesses P z X complex
  have pos (h : ℕ) (hh : h ∈ H) : 0 < h := (mem_Icc.mp (mem_filter.mp hh).1).1
  have cap (h : ℕ) (hh : h ∈ H) := hK h (mem_filter.mp hh).2.1
  exact ⟨core_mass H _ pos (fun g hg => (mem_Icc.mp (mem_filter.mp hg).1).1)
    K cap _ (fun g hg => (mem_filter.mp hg).2), geometric_count X J H pos K cap r hr⟩

#print axioms family_bounds
#print axioms source_alternative
#print axioms source_price_bound
#print axioms selected_core
#print axioms controlling_core
end Erdos708.ControllingPair
