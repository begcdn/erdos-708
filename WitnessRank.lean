module

public import ControllingPair
public import Mathlib.Data.Sym.Card
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

namespace Erdos708.WitnessRank
open Finset ControllingPair OversizedPartner SparsePairTransfer

/-- Encode an integer by its multiset of prime factors padded with ones. -/
theorem profile_count (A P : Finset ℕ) (N : ℕ) (one : 1 ∉ P)
    (pos : ∀ h ∈ A, h ≠ 0) (support : ∀ h ∈ A, h.primeFactors ⊆ P)
    (length : ∀ h ∈ A, h.primeFactorsList.length ≤ N) :
    A.card ≤ (P.card+N).choose N := by
  let S := insert 1 P
  let dec := fun v : Sym S N => (v.val.map (fun p : S => p.val)).prod
  have sub : A ⊆ univ.image dec := by
    intro h hh
    let xs := h.primeFactorsList ++ List.replicate (N-h.primeFactorsList.length) 1
    have mem (p) (hp : p ∈ xs) : p ∈ S := by
      rcases List.mem_append.mp hp with hm | hm
      · exact mem_insert_of_mem (support h hh (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hm))
      · exact mem_insert.mpr (Or.inl (List.eq_of_mem_replicate hm))
    let ys : List S := xs.attach.map (fun p => ⟨p.val,mem p.val p.property⟩)
    have llen : xs.length = N := by
      simp only [xs,List.length_append,List.length_replicate]
      have := length h hh
      omega
    have mlen : (ys : Multiset S).card = N := by simpa [ys] using llen
    refine mem_image.mpr ⟨⟨ys,mlen⟩,mem_univ _,?_⟩
    change ((ys : Multiset S).map (fun p : S => p.val)).prod = h
    have yy : ys.map (fun p : S => p.val) = xs := by simp [ys,Function.comp_def]
    change (ys.map (fun p : S => p.val)).prod = h
    rw [yy]
    simp [xs,Nat.prod_primeFactorsList (pos h hh)]
  calc
    A.card ≤ (univ.image dec).card := card_le_card sub
    _ ≤ univ.card := card_image_le
    _ = _ := by
      rw [card_univ,Sym.card_sym_eq_choose]
      simp [S,one,Nat.add_right_comm]

def multiples (s X d : ℕ) := (range X).filter (fun k => d ∣ s+k+1)

def tested (P : Finset ℕ) (X h : ℕ) := P.filter (fun p => h*p ≤ X)

def hitBases (P : Finset ℕ) (s X h k : ℕ) :=
  (tested P X h).filter (fun p => p ∣ s+k+1)

def retained (P : Finset ℕ) (s X h K : ℕ) :=
  (multiples s X h).filter (fun k => (hitBases P s X h k).card ≤ K)

theorem multiples_bounds (s X d : ℕ) (hd : 0 < d) (small : d ≤ X) :
    (X:ℝ)/d/2 ≤ (multiples s X d).card ∧ ((multiples s X d).card:ℝ) ≤ (X:ℝ)/d+1 := by
  rw [show ((multiples s X d).card:ℝ) = DivisorIntervalTransfer.block (mult d) s X from mult_count d s X]
  have shift := (mult_shift d s X).1
  change _ - DivisorIntervalTransfer.block (fun x => if d ∣ x then 1 else 0) 0 X ≥ 0 at shift
  rw [DivisorIntervalTransfer.initial_block] at shift
  have one : (1:ℝ) ≤ ((X/d:ℕ):ℝ) := by exact_mod_cast Nat.div_pos small hd
  have bounds := abs_le.mp (mult_mean d s X hd)
  constructor <;> linarith

theorem rank_moment (P : Finset ℕ) (s X h : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hh : 0 < h) (small : h ≤ X) :
    ∑ k ∈ multiples s X h, ((hitBases P s X h k).card:ℝ) ≤
      ((X:ℝ)/h) * (2*h.primeFactors.card + reciprocal P + 1) := by
  let F := tested P X h
  let M := multiples s X h
  let L : ℝ := (X:ℝ)/h
  have pos : 0 ≤ L := by dsimp [L]; positivity
  have one : 1 ≤ L := (one_le_div (by exact_mod_cast hh)).mpr (by exact_mod_cast small)
  let count := fun p => (M.filter (fun k => p ∣ s+k+1)).card
  have rewriteSum : (∑ k ∈ M, ((hitBases P s X h k).card:ℝ)) = ∑ p ∈ F, (count p:ℝ) := by
    simp only [hitBases,count,←Finset.sum_boole,F]
    rw [sum_comm]
  have sub : F ⊆ P := filter_subset ..
  have fc : (F.card:ℝ) ≤ L := by
    have sub' : F ⊆ Icc 1 (X/h) := by
      intro p hm
      exact mem_Icc.mpr ⟨(hp p (sub hm)).pos, (Nat.le_div_iff_mul_le hh).mpr
        (by simpa [mul_comm] using (mem_filter.mp hm).2)⟩
    apply le_trans _ (Nat.cast_div_le (α:=ℝ))
    exact_mod_cast (by simpa using card_le_card sub' : F.card ≤ X/h)
  have divides : F.filter (fun p => p ∣ h) ⊆ h.primeFactors := fun p hmem =>
    Nat.mem_primeFactors.mpr ⟨hp p (sub (mem_filter.mp hmem).1),(mem_filter.mp hmem).2,hh.ne'⟩
  have each (p : ℕ) (hm : p ∈ F) :
      (count p:ℝ) ≤ (if p ∣ h then 2*L else 0) + L*(1/p)+1 := by
    by_cases div : p ∣ h
    · have n := (Nat.cast_le (α:=ℝ)).mpr ((M.card_filter_le (fun k => p ∣ s+k+1)))
      have hi := (multiples_bounds s X h hh small).2
      change (count p:ℝ) ≤ (M.card:ℝ) at n
      change (M.card:ℝ) ≤ L + 1 at hi
      simp only [div,if_true]
      linarith [mul_nonneg pos (by positivity : (0:ℝ) ≤ 1/p)]
    · have cp := ((hp p (sub hm)).coprime_iff_not_dvd.mpr div).symm
      have st : M.filter (fun k => p ∣ s+k+1) ⊆ multiples s X (h*p) := by
        intro k hk
        obtain ⟨km,dp⟩ := mem_filter.mp hk
        obtain ⟨kr,dh⟩ := mem_filter.mp km
        exact mem_filter.mpr ⟨kr,cp.mul_dvd_of_dvd_of_dvd dh dp⟩
      have c := (Nat.cast_le (α:=ℝ)).mpr (card_le_card st)
      change (count p:ℝ) ≤ (((range X).filter (fun k => h*p ∣ s+k+1)).card:ℝ) at c
      rw [mult_count] at c
      have b := (abs_le.mp (mult_mean (h*p) s X (Nat.mul_pos hh (hp p (sub hm)).pos))).2
      have he : (X:ℝ)/(h*p:ℕ) = L*(1/p) := by simp [L,div_eq_mul_inv,mul_assoc,mul_comm]
      simp only [div,if_false,zero_add]
      rw [he] at b
      linarith
  change (∑ k ∈ M, _) ≤ _
  rw [rewriteSum]
  apply (sum_le_sum each).trans
  simp only [sum_add_distrib,←sum_filter,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have dc : (((F.filter (fun p => p ∣ h)).card):ℝ) ≤ h.primeFactors.card := by exact_mod_cast card_le_card divides
  have reci : reciprocal F ≤ reciprocal P := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity)
  change 2*(_ * L) + L*reciprocal F + _ ≤ L*_
  linarith [mul_le_mul_of_nonneg_right dc pos,mul_le_mul_of_nonneg_left reci pos]

theorem retained_count (P : Finset ℕ) (s X h K : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hh : 0 < h) (small : h ≤ X)
    (cut : 4*(2*(h.primeFactors.card:ℝ)+reciprocal P+1) ≤ K) :
    (X:ℝ)/h/4 ≤ (retained P s X h K).card := by
  let M := multiples s X h
  let G := retained P s X h K
  have subset : G ⊆ M := filter_subset ..
  have split := card_sdiff_add_card_eq_card subset
  have lo := (multiples_bounds s X h hh small).1
  change _ ≤ (M.card:ℝ) at lo
  have reci : 0 ≤ reciprocal P := sum_nonneg (fun _ _ => by positivity)
  have pos : (0:ℝ) < K := by linarith [Nat.cast_nonneg (α:=ℝ) h.primeFactors.card]
  have bad : ((M \ G).card:ℝ) * K ≤
      ∑ k ∈ M, ((hitBases P s X h k).card:ℝ) := by
    calc
      _ = ∑ _k ∈ M \ G, (K:ℝ) := by simp
      _ ≤ ∑ k ∈ M \ G, ((hitBases P s X h k).card:ℝ) := by
        apply sum_le_sum
        intro k hk
        have hm := mem_sdiff.mp hk
        have exc : ¬ (hitBases P s X h k).card ≤ K := fun hyp => hm.2 (mem_filter.mpr ⟨hm.1,hyp⟩)
        exact_mod_cast (le_of_lt (lt_of_not_ge exc))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  have cap := bad.trans (rank_moment P s X h hp hh small)
  have upper : ((M \ G).card:ℝ) ≤ (X:ℝ)/h/4 := by
    apply le_of_mul_le_mul_right (a:=(K:ℝ)) _ pos
    linarith [mul_le_mul_of_nonneg_left cut (by positivity : (0:ℝ) ≤ X/h)]
  have eqn : ((M \ G).card:ℝ) + G.card = M.card := by exact_mod_cast split
  change _ ≤ (G.card:ℝ)
  linarith

/-- At one target site, take the retained witness with the largest tested prime
range. Its small prime bases contain the supports of all other retained witnesses. -/
theorem retained_multiplicity (P H : Finset ℕ) (s X k K N : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (pos : ∀ h ∈ H, 0 < h)
    (supp : ∀ h ∈ H, h.primeFactors ⊆ tested P X h)
    (length : ∀ h ∈ H, h.primeFactorsList.length ≤ N) :
    (H.filter (fun h => k ∈ retained P s X h K)).card ≤ (K+N).choose N := by
  let A := H.filter (fun h => k ∈ retained P s X h K)
  by_cases ne : A.Nonempty
  · obtain ⟨a,ha,least⟩ := A.exists_min_image id ne
    let B := hitBases P s X a k
    have cardB : B.card ≤ K := (mem_filter.mp (mem_filter.mp ha).2).2
    have one : 1 ∉ B := fun hm => Nat.not_prime_one (hp 1 (mem_filter.mp (mem_filter.mp hm).1).1)
    have supports (h : ℕ) (hh : h ∈ A) : h.primeFactors ⊆ B := by
      intro p hpf
      obtain ⟨inh,good⟩ := mem_filter.mp hh
      have ht := mem_filter.mp (supp h inh hpf)
      have ha_le : a ≤ h := least h hh
      have divh := (mem_filter.mp (mem_filter.mp good).1).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht.1,(Nat.mul_le_mul_right p ha_le).trans ht.2⟩,
        dvd_trans (Nat.mem_primeFactors.mp hpf).2.1 divh⟩
    exact (profile_count A B N one (fun h hh => (pos h (mem_filter.mp hh).1).ne') supports
      (fun h hh => length h (mem_filter.mp hh).1)).trans (Nat.choose_le_choose _ (by omega))
  · change A.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]

def complexity (R N h : ℕ) := h.primeFactors.card ≤ R ∧ h.primeFactorsList.length ≤ N

theorem hereditary {R N h n : ℕ} (fit : complexity R N n) (div : h ∣ n) (hn : n ≠ 0) :
    complexity R N h := ⟨(card_le_card (Nat.primeFactors_mono div hn)).trans fit.1,
      (Nat.primeFactorsList_sublist_of_dvd div hn).length_le.trans fit.2⟩

theorem divisor_count {R N h : ℕ} (fit : complexity R N h) :
    h.divisors.card ≤ (R+N).choose N := by
  by_cases zero : h=0
  · simp [zero]
  · apply (profile_count h.divisors h.primeFactors N
      (fun hm => Nat.not_prime_one (Nat.prime_of_mem_primeFactors hm))
      (fun d hd => (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero zero)).ne')
      (fun d hd => Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 zero)
      (fun d hd => (hereditary fit (Nat.mem_divisors.mp hd).1 zero).2)).trans
    exact Nat.choose_le_choose _ (Nat.add_le_add_right fit.1 N)

def primesTo (X : ℕ) := (Icc 1 X).filter Nat.Prime

/-- Reciprocal mass bound for the actual witness family, uniform in the shift.
Only the cardinality of the saturated set enters on the right. -/
theorem witness_mass_bound (P : Finset ℕ) (z : ℕ → ℝ) (s X R N K : ℕ)
    (hz : ∀ p ∈ P, 0 ≤ z p) (cut : 4*(2*(R:ℝ)+reciprocal (primesTo X)+1) ≤ K) :
    (X:ℝ)/4 * reciprocal (witnesses P z X (complexity R N)) ≤
      (saturated P z s X).card * (((K+N).choose N):ℝ) := by
  classical
  let H := witnesses P z X (complexity R N)
  let L := primesTo X
  have info {h : ℕ} (hh : h ∈ H) : (1 ≤ h ∧ h ≤ X) ∧
      complexity R N h ∧ 1 < clipped P z h ∧ ∀ p : ℕ, h*full h p ≤ X :=
    ⟨mem_Icc.mp (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
  have prime (p : ℕ) (hp : p ∈ L) : Nat.Prime p := (mem_filter.mp hp).2
  apply SparseIntersection.retained_mass H (saturated P z s X) (fun h => retained L s X h K) _ _
  · intro h hh k hk
    obtain ⟨rangeK,div⟩ := mem_filter.mp (mem_filter.mp hk).1
    have v := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (info hh).1.1) (by omega : s+k+1 ≠ 0)).mpr div
    refine mem_filter.mpr ⟨rangeK,(info hh).2.2.1.trans_le ?_⟩
    apply sum_le_sum
    intro p hp
    exact (min_le_right ..).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast v p) (hz p hp))
  · intro h hh
    have small : (h.primeFactors.card:ℝ) ≤ R := by exact_mod_cast (info hh).2.1.1
    have count := retained_count L s X h K prime (info hh).1.1 (info hh).1.2 (by
      change 4*(2*(h.primeFactors.card:ℝ)+reciprocal (primesTo X)+1) ≤ K; linarith)
    simpa only [div_div, mul_comm (4:ℝ)] using count
  · intro k _
    apply retained_multiplicity L H s X k K N prime (fun h hh => (info hh).1.1) _ (fun h hh => (info hh).2.1.2)
    intro h hh p hp
    obtain ⟨pr,dp,hpos⟩ := Nat.mem_primeFactors.mp hp
    have psmall := (Nat.le_of_dvd hpos.bot_lt dp).trans (info hh).1.2
    have one := (pr.dvd_iff_one_le_factorization hpos).mp dp
    have ple : p ≤ full h p := by
      change p ≤ p^h.factorization p
      simpa using Nat.pow_le_pow_right pr.pos one
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,psmall⟩,pr⟩,
      (Nat.mul_le_mul_left h ple).trans ((info hh).2.2.2 p)⟩

/-- Explicit exceptional count and core reciprocal mass for the constructed
families. The right sides use only the saturation count and complexity cutoffs. -/
theorem actual_families (P : Finset ℕ) (z : ℕ → ℝ) (s X R N K J : ℕ) (r : ℝ) (hr : 0 < r)
    (hz : ∀ p ∈ P, 0 ≤ z p) (cut : 4*(2*(R:ℝ)+reciprocal (primesTo X)+1) ≤ K) :
    let H := witnesses P z X (complexity R N)
    let S := ((saturated P z s X).card:ℝ)
    let A := (((R+N).choose N):ℝ)
    let B := (((K+N).choose N):ℝ)
    X*r^J*reciprocal (corePool H X (r^J)) ≤ 4*A*B*S ∧
      ((exceptions H X J r).card:ℝ) ≤ 4*J*A^2*r*B*S := by
  let H := witnesses P z X (complexity R N)
  let A : ℝ := (R+N).choose N
  let B : ℝ := (K+N).choose N
  let S : ℝ := (saturated P z s X).card
  have m := witness_mass_bound P z s X R N K hz cut
  change X/4 * reciprocal H ≤ S*B at m
  have fam := family_bounds P z X J ((R+N).choose N) r hr (complexity R N) (fun _ hh => divisor_count hh)
  obtain ⟨mass,count⟩ := fam
  change r^J * reciprocal (corePool H X (r^J)) ≤ A*reciprocal H at mass
  change ((exceptions H X J r).card:ℝ) ≤ J*(X*(A^2*r*reciprocal H)) at count
  change X*r^J*reciprocal (corePool H X (r^J)) ≤ 4*A*B*S ∧
    ((exceptions H X J r).card:ℝ) ≤ 4*J*A^2*r*B*S
  have a : 0 ≤ A := Nat.cast_nonneg _
  constructor
  · linarith only [mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg X),mul_le_mul_of_nonneg_left m a]
  · linarith only [count,mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (J:ℝ)*A^2*r)]

#print axioms actual_families
#print axioms witness_mass_bound
#print axioms divisor_count
#print axioms retained_count
#print axioms retained_multiplicity
end Erdos708.WitnessRank
