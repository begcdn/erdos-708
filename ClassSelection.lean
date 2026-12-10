module

public import RoughCompanions

@[expose] public section

namespace Erdos708.ClassSelection
open Finset RoughCompanions ClassWitness ControllingPair OversizedPartner SparsePairTransfer
noncomputable section

/-- Total count of regular sources in a frequent bin for which every paying
small partner fails. The bound is uniform in the number of pivot primes. -/
theorem rejected (P Q A : Finset ℕ) (z v V : ℕ → ℝ) (s X N J : ℕ) (ε D r η : ℝ)
    (ep : 0≤ε) (et : 0≤η) (unit : D≤1) (hJ : 0<J)
    (sub : Q⊆P) (hz : ∀ p ∈ P, 0≤z p) (qp : ∀ p ∈ Q, Nat.Prime p ∧ 64≤p)
    (vp : ∀ p ∈ Q, 0≤v p ∧ v p≤min 1 (z p) ∧ v p≤D)
    (finish : reciprocal (familySet Q v D X N)<r^J)
    (labels : ∀ k ∈ A, k<X ∧ k ∉ exceptions (familySet Q v D X N) X J r ∧
      ∃ q ∈ Q, ∃ F ⊆ Q, F.card≤N ∧ (∀ p ∈ F, p<q) ∧ q*(∏ t ∈ F,t) ∣ k+1 ∧
      ∑ p ∈ F,v p ≤ J*ε ∧ V k = (∑ p ∈ F,v p)+v q ∧ 1+D+2*ε<V k)
    (failed : ∀ k ∈ A, ∀ q ∈ Q, ∀ p ∈ Q, p<q → q*p ∣ k+1 → q*p*p≤X →
      ((pivotSites P z s X q).card:ℝ)<η*((X:ℝ)/q) →
      ¬(V k-1-D-ε ≤ v q+v p-D)) :
    let G := corePool (familySet Q v D X N) X (r^J)
    let S := ∑ k ∈ saturated P z s X, price P z (s+k+1)
    ε*η*A.card ≤ (1+η*16*((2*N).choose N*Real.exp (2*reciprocal Q)+1))*reciprocal G*S := by
  classical
  intro G S
  let R := Q.filter (fun q => ε≤z q ∧ 8≤Nat.sqrt (X/q))
  let B := R.filter (fun q => η*((X:ℝ)/q)≤(pivotSites P z s X q).card)
  let bad := A.filter (fun k => ∃ q ∈ B, ∃ g ∈ G, q*g ∣ k+1)
  let rest := A \ bad
  have bs : B⊆Q := (filter_subset ..).trans (filter_subset ..)
  have dense := dense_labels P B G bad z s X ε η ep et hz (bs.trans sub)
    (fun q qm => (qp q (bs qm)).1) (fun q qm => (mem_filter.mp (mem_filter.mp qm).1).2.1)
    (fun q qm => (mem_filter.mp qm).2) (fun k km =>
      ⟨(labels k (mem_filter.mp km).1).1,(mem_filter.mp km).2⟩)
  have big := large_labels P Q R G rest z v s X N ε D ep hz (fun p pm => (qp p pm).1)
    sub (filter_subset ..) (fun p pm => (vp p pm).2)
    (fun q qm => (mem_filter.mp qm).2.1) (fun q qm => (mem_filter.mp qm).2.2) (by
    intro k km
    obtain ⟨ka,kb⟩ := mem_sdiff.mp km
    obtain ⟨idx,clean,q,qm,F,fs,len,order,dv,limit,eqn,high⟩ := labels k ka
    have bases : F⊆(k+1).primeFactors := by
      intro p pm
      exact Nat.mem_primeFactors.mpr ⟨(qp p (fs pm)).1,
        ((dvd_prod_of_mem id pm).trans (dvd_mul_left _ q)).trans dv,by omega⟩
    have pq := (qp q qm).1
    obtain ⟨C,cs,ne,gm,hit,_,pay⟩ := source_core Q F v D ε r X k q N J idx hJ unit
      fs bases pq ((dvd_mul_right ..).trans dv) order len (fun p pm => (vp p (fs pm)).1)
      limit (by linarith [(vp q qm).2.1.trans (min_le_left ..)]) finish clean
    let g := ∏ p ∈ C,p
    have fit : q*g≤X := (Nat.le_of_dvd (by omega) hit).trans (by omega)
    have qr : q∈R := by
      obtain ⟨p,pm⟩ := ne
      have cond := pay p pm
      have wt := (vp q qm).2.1.trans (min_le_right ..)
      have qrPrice : ε≤z q := by linarith [(vp p (fs (cs pm))).2.2]
      have gl : 0<g := prod_pos fun t tm => (qp t (fs (cs tm))).1.pos
      have ge := (qp p (fs (cs pm))).2.trans (Nat.le_of_dvd gl (dvd_prod_of_mem id pm))
      have room : 64≤X/q := ge.trans ((Nat.le_div_iff_mul_le pq.pos).mpr (by simpa [Nat.mul_comm] using fit))
      exact mem_filter.mpr ⟨qm,qrPrice,Nat.le_sqrt'.mpr (by norm_num; exact room)⟩
    have thin : ((pivotSites P z s X q).card:ℝ)<η*((X:ℝ)/q) := by
      by_contra! denseQ
      exact kb (mem_filter.mpr ⟨ka,q,mem_filter.mpr ⟨qr,denseQ⟩,g,gm,hit⟩)
    have overs (p) (pm : p∈C) : X<q*p*p := by
      by_contra! fits
      have row := Nat.mul_dvd_mul_left q (dvd_prod_of_mem id pm)
      exact failed k ka q qm p (fs (cs pm)) (order p (cs pm)) (row.trans hit) fits thin (eqn ▸ pay p pm)
    obtain ⟨p,pm,only⟩ := singleton_core C q X g ne rfl fit
      (prod_pos fun t tm => (qp t (fs (cs tm))).1.pos) overs
    exact ⟨idx,q,qr,F,fs,p,cs pm,only ▸ gm,overs p pm,len,order,dv,by linarith⟩)
  have split := card_sdiff_add_card_eq_card (filter_subset _ _ : bad⊆A)
  have eqn : (A.card:ℝ)=rest.card+bad.card := by exact_mod_cast split.symm
  change ε*η*(bad.card:ℝ)≤reciprocal G*S at dense
  change ε*(rest.card:ℝ)≤_*S at big
  rw [eqn]
  linarith only [dense,mul_le_mul_of_nonneg_left big et]

#print axioms rejected
end
end Erdos708.ClassSelection
