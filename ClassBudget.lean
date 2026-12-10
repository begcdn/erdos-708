module

public import SmoothRows

@[expose] public section

namespace Erdos708.ClassBudget
open Finset HalfSample SparsePairTransfer ConditionalRows
noncomputable section

def credit (C : ℕ → Prop) [DecidablePred C] (F : ℕ → Finset ℕ) (v : ℕ → ℝ)
    (D : ℝ) (s X q k : ℕ) := hinge 0 (rowCredit (F q)
      (fun p => hinge D (v p+v q)) (fun p => classSites C (q*p) s X) k)

/-- All pivot rows within one class draw on a single clipped target hinge. -/
theorem site (C : ℕ → Prop) [DecidablePred C] (F : ℕ → Finset ℕ) (v : ℕ → ℝ)
    (D : ℝ) (s X N k : ℕ) (hD : 0≤D) (nn : ∀ p, 0≤v p)
    (pairs : ∀ q<N, ∀ p ∈ F q, p<q ∧ v p≤D) :
    ∑ q ∈ range N, credit C F v D s X q k ≤
      if C (s+k+1) then hinge D (∑ p ∈ range N, if p ∣ s+k+1 then v p else 0) else 0 := by
  let n := s+k+1
  let a := fun p => if p ∣ n then v p else 0
  have an (p) : 0≤a p := by dsimp [a]; split <;> simp [nn]
  by_cases cls : C (s+k+1)
  · rw [if_pos cls]
    apply ordered_credit D a _ N (fun p _ => an p) _ hD
    intro q qm
    let b := ∑ j ∈ range q, a j
    refine ⟨min D b,min_le_right ..,min_le_left ..,?_⟩
    unfold credit hinge
    rw [sub_zero]
    apply max_le _ (le_max_right ..)
    apply sup'_le (insert_nonempty ..)
    intro w wm
    rcases mem_insert.mp wm with h | h
    · simpa [h] using (le_max_right (min D b+a q-D) 0)
    obtain ⟨p,pm,rfl⟩ := mem_image.mp h
    obtain ⟨fp,hit⟩ := mem_filter.mp pm
    have dv := (mem_filter.mp hit).2.1
    have pa : a p = v p := if_pos ((dvd_mul_left p q).trans dv)
    have qa : a q = v q := if_pos ((dvd_mul_right q p).trans dv)
    obtain ⟨lt,cap⟩ := pairs q qm p fp
    have pre : a p≤b := single_le_sum (fun j _ => an j) (mem_range.mpr lt)
    rw [pa] at pre
    change max (v p+v q-D) 0 ≤ max (min D b+a q-D) 0
    rw [qa]
    exact max_le_max_right 0 (sub_le_sub_right (add_le_add (le_min cap pre) le_rfl) _)
  · rw [if_neg cls]
    apply sum_nonpos
    intro q _
    have empty : ((F q).filter (fun p => k ∈ classSites C (q*p) s X)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p pm
      exact cls (mem_filter.mp (mem_filter.mp pm).2).2.2
    simp [credit,rowCredit,empty,hinge]

/-- On a target, adding back the discarded portions uses exactly the
unclipped hinge at the same threshold. -/
theorem restore (T : Finset ℕ) (z : ℕ → ℝ) (D : ℝ) (hd : 0≤D)
    (nn : ∀ p ∈ T, 0≤z p) :
    (∑ p ∈ T, (z p-min D (z p))) + hinge D (∑ p ∈ T, min D (z p)) =
      hinge D (∑ p ∈ T, z p) := by
  rw [sum_sub_distrib]
  by_cases highEntry : ∃ p ∈ T, D < z p
  · obtain ⟨p,pm,high⟩ := highEntry
    have clip : D ≤ ∑ q ∈ T, min D (z q) := by
      simpa [min_eq_left high.le] using
        (single_le_sum (fun q qm => le_min hd (nn q qm)) pm :
          min D (z p) ≤ ∑ q ∈ T, min D (z q))
    have total := clip.trans (sum_le_sum fun q (_ : q∈T) => min_le_right D (z q))
    simp only [hinge,max_eq_left (sub_nonneg.mpr clip),max_eq_left (sub_nonneg.mpr total)]
    ring
  · push Not at highEntry
    have eqn : (∑ p ∈ T, min D (z p)) = ∑ p ∈ T, z p :=
      sum_congr rfl fun p pm => min_eq_right (highEntry p pm)
    simp [eqn]

/-- The target pays both the pivot credits and the portions removed by clipping,
using the lower endpoint of its smooth-price class. -/
theorem payment (C : ℕ → Prop) [DecidablePred C] (F : ℕ → Finset ℕ) (z : ℕ → ℝ)
    (D u : ℝ) (s X N k : ℕ) (hd : 0≤D) (nn : ∀ p, 0≤z p)
    (pairs : ∀ q<N, ∀ p ∈ F q, p<q) (floorPrice : C (s+k+1) → 1-D≤u) :
    let T := (range N).filter (fun p => p ∣ s+k+1)
    (if C (s+k+1) then ∑ p ∈ T, (z p-min D (z p)) else 0) +
      (∑ q ∈ range N, credit C F (fun p => min D (z p)) D s X q k) ≤
      if C (s+k+1) then hinge 1 (u+∑ p ∈ T, z p) else 0 := by
  intro T
  have bound := site C F (fun p => min D (z p)) D s X N k hd
    (fun p => le_min hd (nn p)) (fun q qm p pm => ⟨pairs q qm p pm,min_le_left ..⟩)
  by_cases hit : C (s+k+1)
  · rw [if_pos hit] at bound
    rw [if_pos hit,if_pos hit]
    rw [←sum_filter] at bound
    apply le_trans (add_le_add le_rfl bound)
    rw [restore T z D hd (fun p _ => nn p)]
    unfold hinge
    apply max_le_max_right
    linarith [floorPrice hit]
  · simpa [hit] using bound

/-- When classes are disjoint at a target, their total charge fits its
single allowance, including when the target lies outside every class. -/
theorem disjoint_payment (I : Finset ℕ) (hit : ℕ → Prop) [DecidablePred hit]
    (charge : ℕ → ℝ) (allowance : ℝ) (nn : 0≤allowance)
    (unique : ∀ i ∈ I, ∀ j ∈ I, hit i → hit j → i=j)
    (pay : ∀ i ∈ I, charge i ≤ if hit i then allowance else 0) :
    ∑ i ∈ I, charge i ≤ allowance := by
  by_cases someHit : ∃ i ∈ I, hit i
  · obtain ⟨i,im,hi⟩ := someHit
    rw [←sum_erase_add I charge im]
    have rest : ∑ j ∈ I.erase i, charge j ≤ 0 := by
      apply sum_nonpos
      intro j jm
      obtain ⟨diff,mem⟩ := mem_erase.mp jm
      have miss : ¬hit j := fun hj => diff (unique j mem i im hj hi)
      simpa [miss] using pay j mem
    have at_i : charge i ≤ allowance := by simpa [hi] using pay i im
    linarith
  · apply le_trans (sum_nonpos fun j jm => ?_) nn
    have miss : ¬hit j := fun hj => someHit ⟨j,jm,hj⟩
    simpa [miss] using pay j jm

/-- Joint target budget for all low smooth-price bins and all pivots.
The input may have repeated rough factors; the bound only needs their
distinct-base prices and is therefore also paid by the full price. -/
theorem bins (I : Finset ℕ) (C : ℕ → ℕ → Prop) [∀ i, DecidablePred (C i)]
    (F : ℕ → ℕ → Finset ℕ) (z D u : ℕ → ℝ) (s X N : ℕ)
    (nn : ∀ p, 0≤z p) (hd : ∀ i ∈ I, 0≤D i)
    (pairs : ∀ i ∈ I, ∀ q<N, ∀ p ∈ F i q, p<q)
    (floorPrice : ∀ i ∈ I, ∀ n, C i n → 1-D i≤u n)
    (disjoint : ∀ n i, i ∈ I → ∀ j ∈ I, C i n → C j n → i=j) :
    let T := fun n : ℕ => (range N).filter (fun p => p ∣ n)
    let load := fun i k =>
      (if C i (s+k+1) then ∑ p ∈ T (s+k+1), (z p-min (D i) (z p)) else 0) +
      ∑ q ∈ range N, credit (C i) (F i) (fun p => min (D i) (z p)) (D i) s X q k
    ∑ i ∈ I, ∑ k ∈ range X, load i k ≤
      ∑ k ∈ range X, if (I.filter (fun i => C i (s+k+1))).Nonempty then
        hinge 1 (u (s+k+1)+∑ p ∈ T (s+k+1), z p) else 0 := by
  intro T load
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  by_cases active : (I.filter (fun i => C i (s+k+1))).Nonempty
  swap
  · rw [if_neg active]
    apply sum_nonpos
    intro i im
    have miss : ¬C i (s+k+1) := fun h => active ⟨i,mem_filter.mpr ⟨im,h⟩⟩
    simpa [load,miss] using payment (C i) (F i) z (D i) (u (s+k+1)) s X N k (hd i im) nn
      (pairs i im) (floorPrice i im _)
  rw [if_pos active]
  apply disjoint_payment I (fun i => C i (s+k+1)) (fun i => load i k) _ (le_max_right ..)
    (disjoint (s+k+1))
  intro i im
  exact payment (C i) (F i) z (D i) (u (s+k+1)) s X N k (hd i im) nn
    (pairs i im) (floorPrice i im _)

/-- A common relative loss works for every frequent bin, independently of its probability. -/
theorem ratio {β ξ τ δ η : ℝ} (bp : 0<β) (ep : 0≤η) (small : η≤1/8)
    (x : ξ≤η*β) (t : τ≤η*β) (d : δ≤η) :
    (β+ξ+τ)/((1-δ)*(β-ξ-τ)) ≤ 1+8*η := by
  have b : (1-2*η)*β ≤ β-ξ-τ := by linarith
  have stable : 0 < (1-2*η)*β := mul_pos (by linarith) bp
  have fac : (1-η)*((1-2*η)*β) ≤ (1-δ)*(β-ξ-τ) :=
    mul_le_mul (by linarith) b stable.le (by linarith)
  apply (div_le_iff₀ (mul_pos (by linarith) (stable.trans_le b))).mpr
  have lower : (1-3*η)*β ≤ (1-η)*((1-2*η)*β) := by
    nlinarith only [mul_nonneg (sq_nonneg η) bp.le]
  have step : (1+2*η) ≤ (1+8*η)*(1-3*η) := by
    nlinarith only [mul_nonneg ep (show 0≤1/8-η by linarith)]
  nlinarith only [x,t,mul_le_mul_of_nonneg_right step bp.le,
    mul_le_mul_of_nonneg_left (lower.trans fac) (show 0≤1+8*η by linarith)]

#print axioms ratio
#print axioms bins
#print axioms disjoint_payment
#print axioms payment
#print axioms restore
#print axioms site
end
end Erdos708.ClassBudget
