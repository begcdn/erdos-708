module

public import ConditionalRank

@[expose] public section

namespace Erdos708.ClassWitness
open Finset SmoothRows SmoothClassError ConditionalRows ConditionalRank SparsePairTransfer
open WitnessRank ControllingPair OversizedPartner
noncomputable section

theorem price_part (P : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) :
    price P z (part P n).val = price P z n := by
  let xs := n.primeFactorsList.filter (fun p => decide (p∈P))
  have eqn := Nat.primeFactorsList_unique (show xs.prod=(part P n).val by rfl)
    (fun p pm => Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter pm))
  unfold price
  apply sum_congr rfl; intro p pm
  rw [←Nat.primeFactorsList_count_eq,←Nat.primeFactorsList_count_eq,
    ←List.perm_iff_count.mp eqn p]
  simp [xs,List.count_filter,pm]

def familySet (Q : Finset ℕ) (v : ℕ → ℝ) (D : ℝ) (X N : ℕ) := (Icc 1 X).filter
  (fun h => h.primeFactorsList.length≤N ∧ h.primeFactors ⊆ tested Q X h ∧
    D < ∑ p ∈ h.primeFactors, v p)

/-- Every translated class hit of a witness really exceeds the original
unit price threshold, even with the clipped rough weights. -/
theorem forced_of_factors (U P Q : Finset ℕ) (z v : ℕ → ℝ) (D : ℝ) (s X : ℕ)
    (pz : P ⊆ U) (qz : Q ⊆ U) (sep : Disjoint P Q)
    (zn : ∀ p ∈ U, 0≤z p) (cap : ∀ p ∈ Q, v p ≤ z p)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor : ∀ a ∈ B, 1-D ≤ price P z a.val)
    (h : ℕ) (support : h.primeFactors ⊆ Q) (cost : D < ∑ p ∈ h.primeFactors, v p) :
    classSites (fun n => part P n ∈ B) h s X ⊆ saturated U z s X := by
  intro k km
  obtain ⟨idx,dvd,bin⟩ := mem_filter.mp km
  let n := s+k+1
  have sub (p) (pm : p∈h.primeFactors) : p∈Q := support pm
  have dis : Disjoint P h.primeFactors := disjoint_left.mpr (fun p pm pf => disjoint_left.mp sep pm (sub p pf))
  have low := floor (part P n) bin
  rw [price_part] at low
  have rough : (∑ p ∈ h.primeFactors, v p) ≤ price h.primeFactors z n := by
    apply sum_le_sum
    intro p pm
    have prime := (Nat.mem_primeFactors.mp pm).1
    have hit := (Nat.mem_primeFactors.mp pm).2.1.trans dvd
    have e := (prime.dvd_iff_one_le_factorization (show n ≠ 0 by dsimp [n]; omega)).mp hit
    apply (cap p (sub p pm)).trans
    simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast e : (1:ℝ) ≤ n.factorization p)
      (zn p (qz (sub p pm)))
  have whole : price P z n + price h.primeFactors z n ≤ price U z n := by
    unfold price
    rw [←sum_union dis]
    exact sum_le_sum_of_subset_of_nonneg (union_subset pz (fun p pm => qz (sub p pm)))
      (fun p pm _ => mul_nonneg (zn p pm) (Nat.cast_nonneg _))
  exact mem_filter.mpr ⟨idx,by change 1 < price U z n; linarith only [low,rough,cost,whole]⟩

theorem forced (U P Q : Finset ℕ) (z v : ℕ → ℝ) (D : ℝ) (s X N : ℕ)
    (pz : P ⊆ U) (qz : Q ⊆ U) (sep : Disjoint P Q)
    (zn : ∀ p ∈ U, 0≤z p) (cap : ∀ p ∈ Q, v p ≤ z p)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor : ∀ a ∈ B, 1-D ≤ price P z a.val)
    (h : ℕ) (hm : h∈familySet Q v D X N) :
    classSites (fun n => part P n ∈ B) h s X ⊆ saturated U z s X := by
  obtain ⟨_,_,supports,cost⟩ := mem_filter.mp hm
  exact forced_of_factors U P Q z v D s X pz qz sep zn cap B floor h
    (fun p pm => (mem_filter.mp (supports pm)).1) cost

theorem reciprocal_bound (U P Q : Finset ℕ) (z v : ℕ → ℝ) (D L : ℝ) (Y Z s X N : ℕ)
    (large : 100≤L) (hy : 2≤Y) (dn : 0≤D) (pz : P⊆U) (qz : Q⊆U)
    (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y) (qp : ∀ p ∈ Q, Nat.Prime p ∧ p∉P ∧ Z≤p)
    (zn : ∀ p ∈ U, 0≤z p) (cap : ∀ p ∈ Q, v p≤z p)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor : ∀ a ∈ B, 1-D≤price P z a.val)
    (err : Real.exp (-4*L) ≤ probability P B/2) (zp : 0<Z)
    (room : 2048*L*Real.log Y ≤ probability P B*Real.log Z) :
    (probability P B*X/8)*reciprocal (familySet Q v D X N) ≤
      (saturated U z s X).card*Real.exp (32*(N+reciprocal Q+1)) := by
  have sep := disjoint_left.mpr (fun p (pm : p∈P) (qm : p∈Q) => (qp p qm).2.1 pm)
  apply uniform_family P Q _ _ Y s X N L large hy pp (fun p pm => ⟨(qp p pm).1,(qp p pm).2.1⟩)
    B err (fun h hm => (mem_Icc.mp (mem_filter.mp hm).1).1)
    (fun h hm => (mem_filter.mp hm).2.2.1) (fun h hm => (mem_filter.mp hm).2.1) _
    (forced U P Q z v D s X N pz qz sep zn cap B floor)
  intro h hm
  obtain ⟨rangeH,_,supp,gt⟩ := mem_filter.mp hm
  have ex : h.primeFactors.Nonempty := by
    by_contra! no
    simp [no] at gt
    linarith
  obtain ⟨p,pm⟩ := ex
  obtain ⟨inQ,size⟩ := mem_filter.mp (supp pm)
  have sz := (Nat.le_div_iff_mul_le (mem_Icc.mp rangeH).1).mpr (by simpa [Nat.mul_comm] using size)
  have le := (qp p inQ).2.2.trans sz
  exact room.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast zp) (by exact_mod_cast le))
    (probability_bounds P B (fun p pm => (pp p pm).1)).1)

theorem product_witness (Q A : Finset ℕ) (v : ℕ → ℝ) (D : ℝ) (X N q : ℕ)
    (pq : Nat.Prime q) (prime : ∀ p ∈ A, Nat.Prime p) (sub : A ⊆ Q)
    (order : ∀ p ∈ A, p<q) (len : A.card≤N) (bound : q*(∏ p ∈ A, p)≤X)
    (gt : D < ∑ p ∈ A, v p) : (∏ p ∈ A, p) ∈ familySet Q v D X N := by
  let h := ∏ p ∈ A, p
  have hp : 0<h := prod_pos fun p pm => (prime p pm).pos
  have pf : h.primeFactors=A := Nat.primeFactors_prod prime
  have lst := Nat.primeFactorsList_unique (l:=A.toList) (n:=h)
    (by simpa [h] using (List.prod_toFinset id A.nodup_toList).symm)
    (fun p pm => prime p (Finset.mem_toList.mp pm))
  change h ∈ familySet Q v D X N
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩,?_,?_,by rwa [pf]⟩
  · have le := Nat.mul_le_mul_right h pq.one_le
    simpa using (show 1*h≤X from le.trans bound)
  · rw [←lst.length_eq,Finset.length_toList]
    exact len
  · rw [pf]
    intro p pm
    exact mem_filter.mpr ⟨sub pm,by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_right h (order p pm).le).trans bound⟩

/-- Prime partners certified by the conditional witness family on one source
label. Each prime in the core pays up to the full residual minus ε. -/
theorem source_core (Q F : Finset ℕ) (v : ℕ → ℝ) (D ε r : ℝ) (X k q N J : ℕ)
    (hk : k<X) (hJ : 0<J) (unit : D≤1) (sub : F⊆Q) (bases : F⊆(k+1).primeFactors)
    (pq : Nat.Prime q) (dq : q ∣ k+1) (order : ∀ p ∈ F, p<q) (len : F.card≤N)
    (nn : ∀ p ∈ F, 0≤v p) (limit : ∑ p ∈ F, v p ≤ J*ε)
    (cross : D<∑ p ∈ F, v p) (finish : reciprocal (familySet Q v D X N)<r^J)
    (clean : k ∉ exceptions (familySet Q v D X N) X J r) :
    ∃ C ⊆ F, C.Nonempty ∧ (∏ p ∈ C, p) ∈ corePool (familySet Q v D X N) X (r^J) ∧
      q*(∏ p ∈ C, p) ∣ k+1 ∧ q.Coprime (∏ p ∈ C, p) ∧
      ∀ p ∈ C, (∑ x ∈ F, v x)+v q-1-D-ε ≤ v q+v p-D := by
  let H := familySet Q v D X N
  have prime (p) (pm : p∈F) := Nat.prime_of_mem_primeFactors (bases pm)
  have divides (A : Finset ℕ) (am : A ⊆ F) :
      q.Coprime (∏ p ∈ A, p) ∧ q*(∏ p ∈ A, p) ∣ k+1 := by
    have cp := Nat.coprime_prod_right_iff.mpr (fun p pm =>
      (Nat.coprime_primes pq (prime p (am pm))).mpr (order p (am pm)).ne')
    exact ⟨cp,cp.mul_dvd_of_dvd_of_dvd dq (prod_primes_dvd _ (fun p pm => (prime p (am pm)).prime)
      (fun p pm => (Nat.mem_primeFactors.mp (bases (am pm))).2.1))⟩
  have admissible (A : Finset ℕ) (am : A ⊆ F) (gt : D < ∑ p ∈ A, v p) : atomProd A id ∈ H := by
    exact product_witness Q A v D X N q pq (fun p pm => prime p (am pm)) (am.trans sub)
      (fun p pm => order p (am pm)) ((card_le_card am).trans len)
      ((Nat.le_of_dvd (by omega) (divides A am).2).trans (by omega)) gt
  let C := F.filter (fun p => (∑ x ∈ F, v x)-D-ε≤v p)
  have cs : C⊆F := filter_subset ..
  have df : atomProd F id ∣ k+1 := (dvd_mul_left _ q).trans (divides F Subset.rfl).2
  obtain ⟨ne,heavy,dvd⟩ := controlling_core F H id v X k J (fun i => r^i) D ε hJ hk df
    (fun p pm t tm h => (Nat.coprime_primes (prime p pm) (prime t tm)).mpr h)
    nn limit cross admissible (by simp) finish (outside_steps clean)
  change (∏ p ∈ C, p) ∣ k+1 at dvd
  refine ⟨C,cs,ne,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd (by omega),
    (Nat.le_of_dvd (by omega) dvd).trans (by omega)⟩,heavy⟩,(divides C cs).2,(divides C cs).1,?_⟩
  intro p pm
  linarith only [(mem_filter.mp pm).2,unit]

/-- Both exceptional source count and total reciprocal core mass from the
same conditional witness family, with an explicit degree-only divisor cap. -/
theorem pools (Q : Finset ℕ) (v : ℕ → ℝ) (D r : ℝ) (X N J : ℕ) (rp : 0<r) :
    let F := familySet Q v D X N
    let K := (2*N).choose N
    r^J*reciprocal (corePool F X (r^J)) ≤ K*reciprocal F ∧
      ((exceptions F X J r).card:ℝ) ≤ J*(X*((K:ℝ)^2*r*reciprocal F)) := by
  let F := familySet Q v D X N
  have pos (h) (hm : h∈F) := (mem_Icc.mp (mem_filter.mp hm).1).1
  have cap (h) (hm : h∈F) : h.divisors.card≤(2*N).choose N := by
    have len := (mem_filter.mp hm).2.1
    have c : complexity N N h := ⟨(List.toFinset_card_le _).trans len,len⟩
    simpa [two_mul] using divisor_count c
  exact ⟨SparseIntersection.core_mass F _ pos (fun g gm => (mem_Icc.mp (mem_filter.mp gm).1).1) _ cap _
    (fun g gm => (mem_filter.mp gm).2),SparseIntersection.geometric_count X J F pos _ cap r rp⟩

/-- The first crossing caps the total distinct-base price at a regular source. -/
theorem source_price (Q : Finset ℕ) (v : ℕ → ℝ) (ε r : ℝ) (X k N J : ℕ)
    (hk : k<X) (hJ : 0<J) (ep : 0≤ε) (small : ε≤1) (budget : 5≤J*ε)
    (nn : ∀ p ∈ Q, 0≤v p) (cap : ∀ p ∈ Q, v p≤1)
    (degree : (Q ∩ (k+1).primeFactors).card≤N)
    (finish : reciprocal (familySet Q v 1 X N)<r^J)
    (clean : k ∉ exceptions (familySet Q v 1 X N) X J r) :
    ∑ p ∈ Q ∩ (k+1).primeFactors, v p ≤ 3+ε := by
  by_contra! high
  obtain ⟨A,sub,lo,hi⟩ := first_crossing _ v (3+ε) (by linarith)
    (fun p pm => cap p (mem_inter.mp pm).1) high
  have ne : A.Nonempty := by
    by_contra! empty
    rw [empty,sum_empty] at lo
    linarith
  let q := A.max' ne
  have qm : q ∈ A := A.max'_mem ne
  let F := A.erase q
  have fs : F ⊆ A := erase_subset ..
  have fq : F ⊆ Q := fun _ pm => (mem_inter.mp (sub (fs pm))).1
  have qb := mem_inter.mp (sub qm)
  have split := sum_erase_add A v qm
  change (∑ p ∈ F, v p) + v q = ∑ p ∈ A, v p at split
  obtain ⟨C,cs,cn,_,_,_,pay⟩ := source_core Q F v 1 ε r X k q N J hk hJ le_rfl fq
    (fun _ pm => (mem_inter.mp (sub (fs pm))).2) (Nat.prime_of_mem_primeFactors qb.2)
    (Nat.mem_primeFactors.mp qb.2).2.1
    (fun p pm => lt_of_le_of_ne (A.le_max' _ (fs pm)) (mem_erase.mp pm).1)
    ((card_le_card (fs.trans sub)).trans degree) (fun p pm => nn p (fq pm))
    (by linarith [nn q qb.1]) (by linarith [cap q qb.1]) finish clean
  obtain ⟨p,pm⟩ := cn
  linarith [pay p pm,cap p (fq (cs pm)),cap q qb.1]

#print axioms source_price
#print axioms source_core
#print axioms pools
#print axioms reciprocal_bound
end
end Erdos708.ClassWitness
