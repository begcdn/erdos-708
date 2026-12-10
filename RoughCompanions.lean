module

public import ClassWitness

@[expose] public section

namespace Erdos708.RoughCompanions
open Finset SparsePairTransfer OversizedPartner SmoothRankin
noncomputable section

theorem harmonic (Q E : Finset ℕ) (qp : ∀ p ∈ Q, Nat.Prime p)
    (rough : ∀ e ∈ E, e ∈ Nat.factoredNumbers Q) :
    reciprocal E ≤ Real.exp (2*reciprocal Q) := by
  let ps := Q.toList.map (fun p : ℕ => (1:ℝ)/p)
  have ok : SmoothBandModel.valid ps := by
    intro x xm
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp xm
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (qp p (mem_toList.mp pm)).two_le)⟩
  have mu : ps.sum=reciprocal Q := by
    simpa [ps,reciprocal] using (List.sum_toFinset (fun p : ℕ => (1:ℝ)/p) Q.nodup_toList).symm
  have prod : SmoothBandModel.miss ps=mass Q := by
    simpa [ps,SmoothBandModel.miss,mass,List.map_map,Function.comp_def] using
      (List.prod_toFinset (fun p : ℕ => 1-1/(p:ℝ)) Q.nodup_toList).symm
  have low := SmoothBandModel.miss_lower ps ok
  rw [mu,prod] at low
  have pos := (Real.exp_pos _).le.trans low
  have norm := total_probability Q qp
  let D := E.subtype (· ∈ Nat.factoredNumbers Q)
  have prob := norm.summable.sum_le_tsum D (fun n _ => div_nonneg pos (Nat.cast_nonneg n.val))
  rw [norm.tsum_eq] at prob
  have eqn : (∑ n ∈ D, mass Q/(n.val:ℝ)) = mass Q*reciprocal E := by
    rw [reciprocal,mul_sum]
    apply sum_bij (fun n _ => n.val)
    · intro n nm; exact mem_subtype.mp nm
    · intro a _ b _ e; exact Subtype.ext e
    · intro n nm; exact ⟨⟨n,rough n nm⟩,mem_subtype.mpr nm,rfl⟩
    · intro n _; ring
  rw [eqn] at prob
  have eb := mul_le_mul_of_nonneg_right low (show 0≤reciprocal E from sum_nonneg (fun _ _ => by positivity))
  rw [show -2*reciprocal Q = -(2*reciprocal Q) by ring,Real.exp_neg] at eb
  apply le_of_mul_le_mul_left (a:=(Real.exp (2*reciprocal Q))⁻¹) _ (inv_pos.mpr (Real.exp_pos _))
  simpa only [inv_mul_cancel₀ (Real.exp_pos _).ne'] using eb.trans prob

/-- Oversized partner counts now depend on the rough pool's reciprocal mass,
uniformly in X and in the shift. -/
theorem count (Q E G W : Finset ℕ) (q s X U K : ℕ) (pq : Nat.Prime q)
    (qp : ∀ p ∈ Q, Nat.Prime p) (rough : ∀ e ∈ E, e ∈ Nat.factoredNumbers Q)
    (sizes : ∀ e ∈ E, 0 < e ∧ e ≤ U ∧ e.divisors.card ≤ K)
    (H : ℝ) (length_eq : H = (X:ℝ)/q) (cap : (U:ℝ)^2 ≤ H) (long : 8*(U:ℝ) ≤ H)
    (inside : ∀ e ∈ E, sites q q s X e ⊆ W) :
    ((sourceSites q X G E).card:ℝ)
      ≤ 16*W.card*(K*Real.exp (2*reciprocal Q)+1)*reciprocal G := by
  have h := oversized_count q q s X U K E G W pq.pos pq sizes H length_eq cap long inside
  have quot := harmonic Q (quotients E) qp (by
    intro d dm; obtain ⟨e,em,dmem⟩ := mem_biUnion.mp dm
    exact Nat.mem_factoredNumbers_of_dvd (rough e em) (Nat.mem_divisors.mp dmem).1)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (show 0≤reciprocal G from sum_nonneg (fun _ _ => by positivity))
  gcongr

/-- A uniform count of oversized exceptions across all prime pivots. -/
theorem all_pivots (P Q R G A : Finset ℕ) (z : ℕ → ℝ) (E : ℕ → Finset ℕ)
    (s X K : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hz : ∀ p ∈ P, 0≤z p)
    (qp : ∀ p ∈ Q, Nat.Prime p) (rp : ∀ q ∈ R, Nat.Prime q) (member : R⊆P)
    (pivot_price : ∀ q ∈ R, δ≤z q) (long : ∀ q ∈ R, 8≤Nat.sqrt (X/q))
    (rough : ∀ q ∈ R, ∀ e ∈ E q, e ∈ Nat.factoredNumbers Q)
    (sizes : ∀ q ∈ R, ∀ e ∈ E q, 0<e ∧ e≤Nat.sqrt (X/q) ∧ e.divisors.card≤K)
    (eligible : ∀ q ∈ R, ∀ e ∈ E q, q.Coprime e ∧ 1<min 1 (z q)+clipped P z e)
    (represented : ∀ k ∈ A, ∃ q ∈ R, ∃ g ∈ G, ∃ e ∈ E q, k<X ∧ q*g*e ∣ k+1) :
    δ*A.card ≤ (16*(K*Real.exp (2*reciprocal Q)+1)*reciprocal G) *
      ∑ k ∈ saturated P z s X, price P z (s+k+1) := by
  let W := fun q => exactRow P z q 1 s X
  let C : ℝ := 16*(K*Real.exp (2*reciprocal Q)+1)*reciprocal G
  have cpos : 0≤C := by
    have rg : 0≤reciprocal G := sum_nonneg fun _ _ => by positivity
    dsimp [C]; positivity
  have bound (q : ℕ) (qm : q∈R) : ((sourceSites q X G (E q)).card:ℝ) ≤ C*(W q).card := by
    let U := Nat.sqrt (X/q)
    have cap : (U:ℝ)^2 ≤ (X:ℝ)/q :=
      le_trans (by exact_mod_cast Nat.sqrt_le' (X/q)) (Nat.cast_div_le (α:=ℝ))
    have hu : (8:ℝ)≤U := by exact_mod_cast long q qm
    have len : 8*(U:ℝ) ≤ (X:ℝ)/q :=
      (by nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg U)] : _ ≤ (U:ℝ)^2).trans cap
    have ins (e) (em : e∈E q) : sites q q s X e ⊆ W q := by
      simpa [W] using saturated_hits P z hz q 1 s X e (rp q qm) (member qm)
        (sizes q qm e em).1 (eligible q qm e em).1 (by simpa using (eligible q qm e em).2)
    exact (count Q (E q) G (W q) q s X U K (rp q qm) qp (rough q qm) (sizes q qm)
      _ rfl cap len ins).trans_eq (by dsimp [C]; ring)
  have sub : A ⊆ R.biUnion (fun Q => sourceSites Q X G (E Q)) := by
    intro k hk
    obtain ⟨Q,hQ,g,hg,e,he,lt,div⟩ := represented k hk
    exact mem_biUnion.mpr ⟨Q,hQ,mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_range.mpr lt,div⟩⟩⟩⟩
  have count := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at count
  have total := count.trans (sum_le_sum bound)
  rw [←mul_sum] at total
  have allrows := sum_exact_rows P R z id (fun _ => 1) s X δ hz member (fun _ _ => by simp) (fun q qm => by simpa using pivot_price q qm)
  change δ*(∑ Q ∈ R, ((W Q).card:ℝ)) ≤ _ at allrows
  change δ*A.card ≤ C*_
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left total hδ
    _ = C*(δ*∑ Q ∈ R, ((W Q).card:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left allrows cpos

/-- Turn a large singleton core and the remaining distinct rough factors
of an actual source into a short, saturating cofactor. -/
theorem large_labels (P Q R G A : Finset ℕ) (z v : ℕ → ℝ) (s X N : ℕ)
    (δ D : ℝ) (hδ : 0≤δ) (hz : ∀ p ∈ P, 0≤z p) (qp : ∀ p ∈ Q, Nat.Prime p)
    (sub : Q⊆P) (rsub : R⊆Q) (cap : ∀ p ∈ Q, v p≤min 1 (z p) ∧ v p≤D)
    (heavy : ∀ q ∈ R, δ≤z q) (long : ∀ q ∈ R, 8≤Nat.sqrt (X/q))
    (labels : ∀ k ∈ A, k<X ∧ ∃ q ∈ R, ∃ F ⊆ Q, ∃ p ∈ F,
      p∈G ∧ X<q*p*p ∧ F.card≤N ∧ (∀ t ∈ F, t<q) ∧ q*(∏ t ∈ F,t) ∣ k+1 ∧
      1+D < v q + ∑ t ∈ F, v t) :
    δ*A.card ≤ (16*((2*N).choose N*Real.exp (2*reciprocal Q)+1)*reciprocal G) *
      ∑ k ∈ saturated P z s X, price P z (s+k+1) := by
  classical
  let K := (2*N).choose N
  let E := fun q => (Icc 1 (Nat.sqrt (X/q))).filter (fun e =>
    e ∈ Nat.factoredNumbers Q ∧ e.divisors.card≤K ∧ q.Coprime e ∧ 1<min 1 (z q)+clipped P z e)
  apply all_pivots P Q R G A z E s X K δ hδ hz qp (fun q qm => qp q (rsub qm)) (rsub.trans sub)
    heavy long (fun _ _ _ em => (mem_filter.mp em).2.1)
    (fun _ _ _ em => ⟨(mem_Icc.mp (mem_filter.mp em).1).1,(mem_Icc.mp (mem_filter.mp em).1).2,
      (mem_filter.mp em).2.2.1⟩) (fun _ _ _ em => (mem_filter.mp em).2.2.2)
  intro k km
  obtain ⟨idx,q,qm,F,fs,p,pm,pg,large,len,order,dv,cross⟩ := labels k km
  let S := F.erase p
  let e := ∏ t ∈ S,t
  have sf : S⊆F := erase_subset ..
  have prime (t) (tm : t∈S) := qp t (fs (sf tm))
  have ep : 0<e := prod_pos fun t tm => (prime t tm).pos
  have repr : q*p*e = q*(∏ t ∈ F,t) := by
    rw [mul_assoc,mul_comm p e]; exact congrArg (q*·) (prod_erase_mul F id pm)
  have fit : q*p*e≤X := by rw [repr]; exact (Nat.le_of_dvd (by omega) dv).trans (by omega)
  have pf : e.primeFactors=S := Nat.primeFactors_prod prime
  have rough : e ∈ Nat.factoredNumbers Q := by
    refine ⟨ep.ne',?_⟩
    intro t tm
    apply fs (sf ?_)
    rw [←pf]
    exact List.mem_toFinset.mpr tm
  have lengthEq := Nat.primeFactorsList_unique (l:=S.toList) (n:=e)
    (by simpa [e] using (List.prod_toFinset id S.nodup_toList).symm)
    (fun t tm => prime t (mem_toList.mp tm))
  have ec : e.divisors.card≤K := by
    apply le_trans (WitnessRank.divisor_count (R:=N) (N:=N) (h:=e) ?_) (by simp [K,two_mul])
    constructor
    · rw [pf]; exact (card_le_card sf).trans len
    · rw [←lengthEq.length_eq,length_toList]; exact (card_le_card sf).trans len
  have cop : q.Coprime e := Nat.coprime_prod_right_iff.mpr fun t tm =>
    (Nat.coprime_primes (qp q (rsub qm)) (prime t tm)).mpr (order t (sf tm)).ne'
  have pay : ∑ t ∈ S,v t ≤ clipped P z e := by
    unfold clipped
    apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ((sf.trans fs).trans sub) ?_)
    · intro t tm
      have divides := (Nat.mem_primeFactors.mp (pf ▸ tm : t ∈ e.primeFactors)).2.1
      have one := ((prime t tm).dvd_iff_one_le_factorization ep.ne').mp divides
      apply (cap t (fs (sf tm))).1.trans
      apply min_le_min_left
      simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast one : (1:ℝ)≤e.factorization t)
        (hz t (sub (fs (sf tm))))
    · intro t tm _; exact le_min (by norm_num) (mul_nonneg (hz t tm) (Nat.cast_nonneg _))
  have split := sum_erase_add F v pm
  change (∑ t ∈ S,v t)+v p = ∑ t ∈ F,v t at split
  have em : e∈E q := mem_filter.mpr ⟨mem_Icc.mpr ⟨ep,short_cofactor fit large (qp q (rsub qm)).pos⟩,
    rough,ec,cop,by linarith [(cap q (rsub qm)).1,(cap p (fs pm)).2]⟩
  exact ⟨q,qm,p,pg,e,em,idx,repr ▸ dv⟩

def pivotSites (P : Finset ℕ) (z : ℕ → ℝ) (s X q : ℕ) :=
  (saturated P z s X).filter fun k => q ∣ s+k+1

theorem pivot_incidence (P R : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (δ : ℝ)
    (hz : ∀ p ∈ P, 0≤z p) (sub : R⊆P) (prime : ∀ q ∈ R, Nat.Prime q)
    (heavy : ∀ q ∈ R, δ≤z q) :
    δ*(∑ q ∈ R, ((pivotSites P z s X q).card:ℝ)) ≤
      ∑ k ∈ saturated P z s X, price P z (s+k+1) := by
  rw [mul_sum]
  calc
    _ = ∑ k ∈ saturated P z s X, ∑ q ∈ R.filter (fun q => q ∣ s+k+1), δ := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      simp [pivotSites,←sum_filter,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      unfold price
      apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans sub) ?_)
      · intro q qm
        obtain ⟨mem,dvd⟩ := mem_filter.mp qm
        have lo := ((prime q mem).dvd_iff_one_le_factorization (by omega : s+k+1≠0)).mp dvd
        apply (heavy q mem).trans
        simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast lo : (1:ℝ)≤(s+k+1).factorization q)
          (hz q (sub mem))
      · intro t tm _
        exact mul_nonneg (hz t tm) (Nat.cast_nonneg _)

/-- Dense pivot exceptions, using every saturated multiple on the target,
including targets on which the pivot occurs repeatedly. -/
theorem dense_labels (P R G A : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (δ η : ℝ)
    (hδ : 0≤δ) (hη : 0≤η) (hz : ∀ p ∈ P, 0≤z p) (member : R⊆P)
    (prime : ∀ q ∈ R, Nat.Prime q) (pivot_price : ∀ q ∈ R, δ≤z q)
    (dense : ∀ q ∈ R, η*((X:ℝ)/q) ≤ (pivotSites P z s X q).card)
    (atoms : ∀ k ∈ A, k<X ∧ ∃ q ∈ R, ∃ g ∈ G, q*g ∣ k+1) :
    δ*η*A.card ≤ reciprocal G * ∑ k ∈ saturated P z s X, price P z (s+k+1) := by
  let W := pivotSites P z s X
  have sub : A ⊆ R.biUnion (fun Q => sourceSites Q X G {1}) := by
    intro k hk
    obtain ⟨lt,q,qm,g,gm,dv⟩ := atoms k hk
    exact mem_biUnion.mpr ⟨q,qm,mem_biUnion.mpr ⟨g,gm,mem_biUnion.mpr ⟨1,mem_singleton_self 1,
      mem_filter.mpr ⟨mem_range.mpr lt,by simpa using dv⟩⟩⟩⟩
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
  have rows := pivot_incidence P R z s X δ hz member prime pivot_price
  change δ*(∑ Q ∈ R, ((W Q).card:ℝ)) ≤ _ at rows
  linarith only [mul_le_mul_of_nonneg_left h hδ,mul_le_mul_of_nonneg_right rows rg]

#print axioms dense_labels
#print axioms large_labels
#print axioms all_pivots
#print axioms harmonic
#print axioms count
end
end Erdos708.RoughCompanions
