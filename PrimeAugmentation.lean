module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OversizedPartner

@[expose] public section

namespace Erdos708.PrimeAugmentation
open Finset

/-- A single choice of up to K highest-valuation spare sites realizes all
truncated threshold counts at once. -/
theorem top_sites (v : ℕ → ℕ) (K : ℕ) (I : Finset ℕ) :
    ∃ U ⊆ I, U.card ≤ K ∧ ∀ j : ℕ,
      (U.filter (j ≤ v ·)).card = min K (I.filter (j ≤ v ·)).card := by
  classical
  induction K generalizing I with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ K ih =>
    by_cases ne : I.Nonempty
    · obtain ⟨x,hx,largest⟩ := I.exists_max_image v ne
      obtain ⟨U,sub,card,levels⟩ := ih (I.erase x)
      have fresh : x ∉ U := fun h => notMem_erase _ _ (sub h)
      refine ⟨insert x U,insert_subset hx (sub.trans (erase_subset ..)),by
        rw [card_insert_of_notMem fresh]; omega,?_⟩
      intro j
      by_cases hit : j ≤ v x
      · have idn : I = insert x (I.erase x) := (insert_erase hx).symm
        rw [idn]
        simp only [filter_insert,hit,if_true,card_insert_of_notMem (fun h => fresh (mem_filter.mp h).1),
          card_insert_of_notMem (fun h => notMem_erase x I (mem_filter.mp h).1),levels]
        omega
      · have zero (T : Finset ℕ) (ht : T ⊆ I) : T.filter (j ≤ v ·) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro k hk
          exact hit ((mem_filter.mp hk).2.trans (largest k (ht (mem_filter.mp hk).1)))
        rw [zero _ (insert_subset hx (sub.trans (erase_subset ..))),zero I Subset.rfl]
        simp
    · exact ⟨∅,empty_subset _,by simp,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

/-- Already chosen sites realize the assigned cofactor demands. K deferred
atoms then cost at most K extra sites, even when the old sites occupy some of
the highest available valuations. -/
theorem augment (v demand : ℕ → ℕ) (I S : Finset ℕ) (K : ℕ) (sub : S ⊆ I)
    (capacity : ∀ j, demand j ≤ (I.filter (j ≤ v ·)).card)
    (shortfall : ∀ j, demand j ≤ (S.filter (j ≤ v ·)).card + K) :
    ∃ U ⊆ I \ S, U.card ≤ K ∧ ∀ j, demand j ≤ ((S ∪ U).filter (j ≤ v ·)).card := by
  classical
  obtain ⟨U,us,bound,levels⟩ := top_sites v K (I \ S)
  refine ⟨U,us,bound,?_⟩
  intro j
  have dis : Disjoint S U := disjoint_left.mpr fun _ hs hu => (mem_sdiff.mp (us hu)).2 hs
  have dis' : Disjoint S (I \ S) := disjoint_left.mpr fun _ hs h => (mem_sdiff.mp h).2 hs
  have partition : S ∪ (I \ S) = I := by ext x; simp; grind
  have card (T : Finset ℕ) (h : Disjoint S T) : ((S ∪ T).filter (j ≤ v ·)).card =
      (S.filter (j ≤ v ·)).card + (T.filter (j ≤ v ·)).card := by
    rw [filter_union,card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))]
  have avail := card (I \ S) dis'
  rw [partition] at avail
  rw [card U dis,levels]
  have c := capacity j
  have s := shortfall j
  omega

/-- Counts above positive integer thresholds determine the total valuation. -/
theorem from_thresholds (A B : Finset ℕ) (u v : ℕ → ℕ)
    (counts : ∀ j, (A.filter (fun i => j+1 ≤ u i)).card ≤
      (B.filter (fun i => j+1 ≤ v i)).card) : ∑ i ∈ A, u i ≤ ∑ k ∈ B, v k := by
  classical
  let M := ∑ i ∈ A, u i
  have layers (T : Finset ℕ) (w : ℕ → ℕ) :
      (∑ j ∈ range M, (T.filter (fun i => j+1 ≤ w i)).card) = ∑ i ∈ T, min M (w i) := by
    calc
      _ = ∑ j ∈ range M, ∑ i ∈ T, if j < w i then 1 else 0 := by
        apply sum_congr rfl; intro j _; rw [sum_boole]; rfl
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        rw [sum_boole]
        have eqn : (range M).filter (fun j => j < w i) = range (min M (w i)) := by
          ext j; simp
        simp [eqn]
  have c := sum_le_sum (s:=range M) (fun j _ => counts j)
  rw [layers,layers] at c
  have orig : ∑ i ∈ A, u i = ∑ i ∈ A, min M (u i) := sum_congr rfl fun i hi =>
    (min_eq_right (single_le_sum (fun j _ => Nat.zero_le (u j)) hi)).symm
  exact orig.le.trans (c.trans (sum_le_sum fun _ _ => min_le_right ..))

/-- Transfer all prime-power threshold capacities from distinct source labels
to a block shifted by s, even before any choices of target sites. -/
theorem interval_thresholds (A : Finset ℕ) (s X p : ℕ) (hp : Nat.Prime p)
    (sub : A ⊆ range X) (j : ℕ) :
    (A.filter (fun k => j+1 ≤ (k+1).factorization p)).card ≤
      ((range X).filter (fun k => j+1 ≤ (s+k+1).factorization p)).card := by
  let d := p^(j+1)
  have eqn (t : ℕ) : (range X).filter (fun k => j+1 ≤ (t+k+1).factorization p) =
      (range X).filter (fun k => d ∣ t+k+1) := by
    ext k
    simp only [mem_filter,hp.pow_dvd_iff_le_factorization (by omega : t+k+1 ≠ 0),d]
  have shift := (SparsePairTransfer.mult_shift d s X).1
  rw [←OversizedPartner.mult_count,←OversizedPartner.mult_count] at shift
  have cnt : ((range X).filter (fun k => d ∣ 0+k+1)).card ≤
      ((range X).filter (fun k => d ∣ s+k+1)).card := by exact_mod_cast (sub_nonneg.mp shift)
  rw [←eqn,←eqn] at cnt
  exact (card_le_card (filter_subset_filter _ sub)).trans (by simpa only [Nat.zero_add] using cnt)

#print axioms interval_thresholds
#print axioms from_thresholds

/-- For one prime, at most K new sites repair all unassigned source atoms.
The shortfall assumption involves only the previously chosen sites. -/
theorem repair_prime (A S : Finset ℕ) (s X p K : ℕ) (hp : Nat.Prime p)
    (sources : A ⊆ range X) (sites : S ⊆ range X)
    (shortfall : ∀ j, (A.filter (fun k => j+1 ≤ (k+1).factorization p)).card ≤
      (S.filter (fun k => j+1 ≤ (s+k+1).factorization p)).card + K) :
    ∃ U ⊆ range X \ S, U.card ≤ K ∧
      (∑ k ∈ A, (k+1).factorization p) ≤ ∑ k ∈ S ∪ U, (s+k+1).factorization p := by
  let demand : ℕ → ℕ := fun j => if j=0 then 0 else (A.filter (fun k => j ≤ (k+1).factorization p)).card
  obtain ⟨U,sub,bound,counts⟩ := augment (fun k => (s+k+1).factorization p) demand (range X) S K sites
    (fun j => by cases j with
                 | zero => simp [demand]
                 | succ j => simpa only [demand,Nat.succ_ne_zero,if_false] using interval_thresholds A s X p hp sources j)
    (fun j => by cases j with
                 | zero => simp [demand]
                 | succ j => simpa only [demand,Nat.succ_ne_zero,if_false] using shortfall j)
  exact ⟨U,sub,bound,from_thresholds A (S ∪ U) _ _ (fun j => by simpa [demand] using counts (j+1))⟩

/-- Distinct cofactor sites cover the threshold demand of every input except
the atoms deferred at p. Collisions among the later repairs can only reduce
the final number of sites. -/
theorem repair_family (A S P : Finset ℕ) (assigned : ℕ → Finset ℕ)
    (site : ℕ → ℕ → ℕ) (s X : ℕ) (sources : A ⊆ range X) (sites : S ⊆ range X)
    (prime : ∀ p ∈ P, Nat.Prime p)
    (inside : ∀ p ∈ P, ∀ k ∈ assigned p, site p k ∈ S)
    (distinct : ∀ p ∈ P, Set.InjOn (site p) (assigned p))
    (pays : ∀ p ∈ P, ∀ k ∈ assigned p, (k+1).factorization p ≤ (s+site p k+1).factorization p) :
    ∃ T ⊆ range X, S ⊆ T ∧ T.card ≤ S.card + ∑ p ∈ P, (A \ assigned p).card ∧
      ∀ p ∈ P, (∑ k ∈ A, (k+1).factorization p) ≤ ∑ k ∈ T, (s+k+1).factorization p := by
  classical
  have fix (p : ℕ) (hp : p ∈ P) := repair_prime A S s X p (A \ assigned p).card (prime p hp) sources sites
  have make (p : ℕ) (hp : p ∈ P) : ∃ U ⊆ range X \ S, U.card ≤ (A \ assigned p).card ∧
      (∑ k ∈ A, (k+1).factorization p) ≤ ∑ k ∈ S ∪ U, (s+k+1).factorization p := by
    apply fix p hp
    intro j
    let L := A.filter (fun k => j+1 ≤ (k+1).factorization p)
    let B := S.filter (fun k => j+1 ≤ (s+k+1).factorization p)
    let H := L ∩ assigned p
    have core : H.card ≤ B.card := by
      apply card_le_card_of_injOn (site p)
      · intro k hk
        obtain ⟨hl,ha⟩ := mem_inter.mp hk
        exact mem_filter.mpr ⟨inside p hp k ha,(mem_filter.mp hl).2.trans (pays p hp k ha)⟩
      · exact (distinct p hp).mono (by intro k hk; exact (mem_inter.mp hk).2)
    have extra : L \ H ⊆ A \ assigned p := by
      intro k hk
      obtain ⟨hl,miss⟩ := mem_sdiff.mp hk
      exact mem_sdiff.mpr ⟨(mem_filter.mp hl).1,fun ha => miss (mem_inter.mpr ⟨hl,ha⟩)⟩
    have split := card_sdiff_add_card_eq_card (show H ⊆ L from inter_subset_left)
    change L.card ≤ B.card + _
    have n := card_le_card extra
    omega
  choose U us bound sum using make
  let W := P.biUnion (fun p => if h : p ∈ P then U p h else ∅)
  have incl (p) (hp : p ∈ P) : U p hp ⊆ W := by
    intro k hk; exact mem_biUnion.mpr ⟨p,hp,by simpa [hp] using hk⟩
  have all : W ⊆ range X := by
    intro k hk
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hk
    exact (mem_sdiff.mp (us p hp (by simpa [hp] using h))).1
  have total : W.card ≤ ∑ p ∈ P, (A \ assigned p).card := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hp
    simpa [hp] using bound p hp
  refine ⟨S ∪ W,union_subset sites all,subset_union_left,(card_union_le ..).trans (Nat.add_le_add_left total _),?_⟩
  intro p hp
  exact (sum p hp).trans (sum_le_sum_of_subset (union_subset_union Subset.rfl (incl p hp)))

/-- The same supply lower bound for each request suffices to choose mutually
distinct sites while preserving a previously selected set. -/
theorem fresh_sites (B S : Finset ℕ) (pool : ℕ → Finset ℕ)
    (supply : ∀ k ∈ B, S.card+B.card ≤ (pool k).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f B ∧ ∀ k ∈ B, f k ∈ pool k ∧ f k ∉ S := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert a B ha ih =>
    have count := card_insert_of_notMem ha
    obtain ⟨g,inj,allowed⟩ := ih (by
      intro k hk
      have h := supply k (mem_insert_of_mem hk)
      rw [count] at h
      omega)
    have many := supply a (mem_insert_self ..)
    rw [count] at many
    have used := card_union_le S (B.image g)
    have image_bound := card_image_le (s:=B) (f:=g)
    obtain ⟨x,hx,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show (S ∪ B.image g).card < (pool a).card by omega)
    have free : x ∉ B.image g := fun h => miss (mem_union_right _ h)
    refine ⟨Function.update g a x,?_,?_⟩
    · intro i hi j hj eqn
      by_cases ia : i = a
      · subst i
        by_cases ja : j = a
        · exact ja.symm
        · have jB := (mem_insert.mp hj).resolve_left ja
          have e : x = g j := by simpa [Function.update_of_ne ja] using eqn
          exact False.elim (free (e ▸ mem_image_of_mem g jB))
      · have iB := (mem_insert.mp hi).resolve_left ia
        by_cases ja : j = a
        · subst j
          have e : g i = x := by simpa [Function.update_of_ne ia] using eqn
          exact False.elim (free (e ▸ mem_image_of_mem g iB))
        · exact inj iB ((mem_insert.mp hj).resolve_left ja)
            (by simpa [Function.update_of_ne ia,Function.update_of_ne ja] using eqn)
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨by simpa using hx,by simpa using (fun h => miss (mem_union_left _ h) : x ∉ S)⟩
      · have ne : k ≠ a := fun h => ha (h ▸ hk)
        simpa [Function.update_of_ne ne] using allowed k hk

theorem cofactor_sites (B S : Finset ℕ) (cofactor : ℕ → ℕ) (s X : ℕ)
    (pos : ∀ k ∈ B, 0 < cofactor k)
    (fit : ∀ k ∈ B, (S.card+B.card)*cofactor k ≤ X) :
    ∃ f : ℕ → ℕ, Set.InjOn f B ∧ ∀ k ∈ B, f k < X ∧ cofactor k ∣ s+f k+1 ∧ f k ∉ S := by
  let pool := fun k => (range X).filter (fun i => cofactor k ∣ s+i+1)
  have supply (k) (hk : k ∈ B) : S.card+B.card ≤ (pool k).card := by
    apply ((Nat.le_div_iff_mul_le (pos k hk)).mpr (fit k hk)).trans
    have shift := (SparsePairTransfer.mult_shift (cofactor k) s X).1
    rw [←OversizedPartner.mult_count] at shift
    change 0 ≤ ((pool k).card:ℝ) - DivisorIntervalTransfer.block
      (fun x => if cofactor k ∣ x then 1 else 0) 0 X at shift
    rw [DivisorIntervalTransfer.initial_block,mul_one] at shift
    exact_mod_cast sub_nonneg.mp shift
  obtain ⟨f,inj,allowed⟩ := fresh_sites B S pool supply
  refine ⟨f,inj,fun k hk => ?_⟩
  obtain ⟨hit,fresh⟩ := allowed k hk
  obtain ⟨range,div⟩ := mem_filter.mp hit
  exact ⟨mem_range.mp range,div,fresh⟩

#print axioms cofactor_sites

#print axioms fresh_sites

#print axioms repair_family

#print axioms repair_prime

#print axioms augment
end Erdos708.PrimeAugmentation
