module

public import BandSource
public import RoughRows

@[expose] public section

namespace Erdos708.HighSmooth
open Finset HalfSample OversizedPartner SmoothClassError ClassWitness DenseVariance
noncomputable section
open MeasureTheory

/-- Integrate additive level-count errors only across the truncated interval. -/
theorem truncated (A : Finset ℕ) (f g : ℕ → ℝ) (l H E : ℝ)
    (levels : ∀ t, l<t → t<H → ((A.filter (fun k => t<f k)).card:ℝ) ≤
      (A.filter (fun k => t<g k)).card+E) :
    ∑ k ∈ A, hinge l (min H (f k)) ≤ (∑ k ∈ A, hinge l (g k))+E*hinge l H := by
  classical
  let layer := fun a : ℝ => (Set.Ioo l a).indicator (fun _ => (1:ℝ))
  have intg (a : ℝ) : Integrable (layer a) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have value (a : ℝ) : (∫ t, layer a t) = hinge l a := by
    change (∫ t, (Set.Ioo l a).indicator 1 t) = _
    rw [integral_indicator_one measurableSet_Ioo,Real.volume_real_Ioo]; rfl
  let total := fun (w : ℕ → ℝ) (t : ℝ) => ∑ k ∈ A, layer (w k) t
  have ti (w) : Integrable (total w) := integrable_finsetSum _ fun k _ => intg (w k)
  have tv (w) : (∫ t, total w t) = ∑ k ∈ A, hinge l (w k) := by
    unfold total
    rw [integral_finsetSum _ (fun k _ => intg (w k))]
    simp only [value]
  have row (t : ℝ) : total (fun k => min H (f k)) t ≤ total g t + E*layer H t := by
    by_cases lt : l<t
    · by_cases ht : t<H
      · simpa [total,layer,Set.indicator,Set.mem_Ioo,lt,lt_min_iff,ht,←sum_filter] using levels t lt ht
      · simp [total,layer,Set.indicator,Set.mem_Ioo,lt,lt_min_iff,ht]
    · simp [total,layer,Set.indicator,Set.mem_Ioo,lt]
  have h := integral_mono (ti _) ((ti g).add ((intg H).const_mul E)) row
  change (∫ t,total (fun k => min H (f k)) t) ≤ ∫ t,total g t + E*layer H t at h
  simpa only [integral_add (ti g) ((intg H).const_mul E),integral_const_mul,tv,value] using h

theorem transfer (P : Finset ℕ) (z : ℕ → ℝ) (s X Y : ℕ) (L H : ℝ)
    (large : 100≤L) (hy : 2≤Y) (xp : 0<X) (hp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (hz : ∀ p ∈ P, 0≤z p ∧ z p≤1) (long : 100*L*Real.log Y≤Real.log X) (cap : 1≤H) :
    (∑ k ∈ range X,hinge 1 (price P z (k+1))) ≤ (∑ k ∈ range X,hinge 1 (price P z (s+k+1))) +
      2*Real.exp (-4*L)*X*(H-1) + 4*X*Real.exp (2*mean P z-H/4) := by
  classical
  let f := fun k => price P z (k+1)
  let g := fun k => price P z (s+k+1)
  have bound := truncated (range X) f g 1 H (2*Real.exp (-4*L)*X) (by
    intro t _ _
    let B : Set (Nat.factoredNumbers P) := {a | t<price P z a.val}
    have model (a : ℕ) := SmoothProfile.uniform P Y a X L large hy xp hp long B
    have eqn (a n) : (part P (a+n+1) ∈ B) ↔ t<price P z (a+n+1) := by
      change t<price P z (part P (a+n+1)).val ↔ _
      rw [price_part]
    have src := (abs_le.mp (model 0)).1
    have tgt := (abs_le.mp (model s)).2
    have eq0 (k) : part P (k+1) ∈ B ↔ t<price P z (k+1) := by simpa using eqn 0 k
    simp only [eqn,zero_add,eq0] at src tgt
    have xpos : 0<(X:ℝ) := by exact_mod_cast xp
    change ((range X).filter (fun k => t<price P z (k+1))).card ≤
      (((range X).filter (fun k => t<price P z (s+k+1))).card:ℝ)+_
    have h := mul_le_mul_of_nonneg_right (by linarith only [src,tgt] :
      (((range X).filter (fun k => t<price P z (k+1))).card:ℝ)/X ≤
      (((range X).filter (fun k => t<price P z (s+k+1))).card:ℝ)/X+2*Real.exp (-4*L)) xpos.le
    simpa [add_mul,div_mul_cancel₀ _ xpos.ne'] using h)
  have decomp (k : ℕ) : hinge 1 (f k) = hinge 1 (min H (f k))+hinge H (f k) := by
    unfold hinge; grind
  have tail := SparsePriceMoment.excess_tail P z X H (fun p pm => (hp p pm).1) hz
  change (∑ k ∈ range X,hinge H (f k))≤_ at tail
  change (∑ k ∈ range X,hinge 1 (f k))≤(∑ k ∈ range X,hinge 1 (g k))+_+_
  simp_rw [decomp,sum_add_distrib]
  rw [show hinge 1 H=H-1 from max_eq_left (by linarith)] at bound
  linarith only [bound,tail]

/-- All high smooth-price sources charge only high smooth-price targets,
including the large-prime and repeat terms. -/
theorem high_class (P Q A : Finset ℕ) (z : ℕ → ℝ) (s X Y Z : ℕ) (L H : ℝ)
    (large : 100≤L) (hy : 2≤Y) (xp : 0<X) (zp : 0<Z)
    (pp : ∀ p ∈ P,Nat.Prime p ∧ p≤Y) (qp : ∀ p ∈ Q,Nat.Prime p ∧ p∉P ∧ Z<p ∧ p≤X)
    (pprice : ∀ p ∈ P,0≤z p ∧ z p≤1) (qprice : ∀ p ∈ Q,0≤z p ∧ z p≤1)
    (xr : 100*L*Real.log Y≤Real.log X) (zr : 100*L*Real.log Y≤Real.log Z) (cap : 1≤H)
    (inside : A⊆range X) (high : ∀ k ∈ A,1≤price P z (k+1)) :
    (∑ k ∈ A,hinge 2 (price P z (k+1)+price Q z (k+1))) ≤
      (∑ k ∈ range X,if 1≤price P z (s+k+1) then hinge 1 (price P z (s+k+1)+price Q z (s+k+1)) else 0) +
      2*Real.exp (-4*L)*X*(H-1) + 4*X*Real.exp (2*mean P z-H/4) +
      2*Real.exp (-4*L)*X*SparsePairTransfer.reciprocal Q+5*((X:ℝ)/Z) := by
  classical
  let F := RoughRows.shortRows Q Z X
  let d := RoughRows.distinct F z
  let u := price P z
  let w := price Q z
  let h := fun n => if 1≤u n then d n else 0
  have fs : F⊆Q := filter_subset ..
  have dp (n) : 0≤d n := sum_nonneg (fun p pm => (qprice p (fs (mem_filter.mp pm).1)).1)
  have hn (n) : 0≤h n := by dsimp [h]; split <;> simp [dp]
  have prime (p) (pm : p∈Q) := (qp p pm).1
  have pt (k) (km : k∈A) : hinge 2 (u (k+1)+w (k+1)) ≤ hinge 1 (u (k+1))+h (k+1)+RoughRows.extra Q (k+1) := by
    have cost := (RoughRows.prices Q z (k+1) (by omega) prime qprice).2
    obtain eqn | ⟨p,pm,single⟩ := RoughRows.dichotomy Q Z X (k+1) (by omega) (mem_range.mp (inside km))
      (fun p pm => ⟨prime p pm,(qp p pm).2.2.1.le⟩)
    all_goals
      have hh : h (k+1)=d (k+1) := if_pos (high k km)
      have en : 0≤RoughRows.extra Q (k+1) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      rw [hh]; apply max_le _ (by unfold hinge; linarith [le_max_right (u (k+1)-1) 0,dp (k+1)])
      change u (k+1)+price Q z (k+1)-2≤max (u (k+1)-1) 0+d (k+1)+_
    · have deq : RoughRows.distinct Q z (k+1) = d (k+1) := by
        change (∑ p ∈ RoughRows.hits Q (k+1),z p) = ∑ p ∈ RoughRows.hits F (k+1),z p
        rw [eqn]
      linarith [le_max_left (u (k+1)-1) 0]
    · simp [RoughRows.distinct,single] at cost
      linarith [(qprice p pm).2,dp (k+1),le_max_left (u (k+1)-1) 0]
  have src := sum_le_sum pt
  simp only [sum_add_distrib] at src
  have us := (sum_le_sum_of_subset_of_nonneg inside (fun k _ _ => le_max_right (u (k+1)-1) 0)).trans
    (transfer P z s X Y L H large hy xp pp pprice xr cap)
  let B : Set (Nat.factoredNumbers P) := {a | 1≤price P z a.val}
  have eqB (n) : (part P n ∈ B) ↔ 1≤u n := by change 1≤price P z (part P n).val ↔ _; rw [price_part]
  have rough := RoughRows.transfer P Q z Y Z s X L B large hy zp pp (fun p pm => ⟨prime p pm,(qp p pm).2.1⟩) qprice zr
  simp only [eqB,zero_add] at rough
  have hs := (sum_le_sum_of_subset_of_nonneg inside (fun k _ _ => hn (k+1))).trans rough
  have extra := RoughRows.extras Q A Z X zp inside (fun p pm => ⟨prime p pm,(qp p pm).2.2⟩)
  have tgt (k : ℕ) : hinge 1 (u (s+k+1))+h (s+k+1) ≤
      if 1≤u (s+k+1) then hinge 1 (u (s+k+1)+w (s+k+1)) else 0 := by
    let n := s+k+1
    have dw : d n ≤ w n := by
      apply ((RoughRows.prices F z n (by dsimp [n]; omega) (fun p pm => prime p (fs pm))
        (fun p pm => qprice p (fs pm))).1).trans
      exact sum_le_sum_of_subset_of_nonneg fs fun p pm _ => mul_nonneg (qprice p pm).1 (Nat.cast_nonneg _)
    by_cases hi : 1≤u n
    · change hinge 1 (u n)+h n ≤ _
      rw [show h n=d n from if_pos hi,if_pos hi]
      unfold hinge
      rw [max_eq_left (by linarith : 0≤u n-1)]
      linarith [le_max_left (u n+w n-1) 0]
    · change hinge 1 (u n)+(if 1≤u n then _ else _) ≤ if 1≤u n then _ else _
      simp [hi,hinge,max_eq_right (by linarith : u n-1≤0)]
  have payment := sum_le_sum (fun k (_ : k∈range X) => tgt k)
  rw [sum_add_distrib] at payment
  change (∑ k ∈ A,hinge 2 (u (k+1)+w (k+1)))≤(∑ k ∈ range X,if 1≤u (s+k+1) then hinge 1 (u (s+k+1)+w (s+k+1)) else 0)+_+_+_+_
  change (∑ k ∈ A,hinge 1 (u (k+1)))≤(∑ k ∈ range X,hinge 1 (u (s+k+1)))+_+_ at us
  change (∑ k ∈ A,h (k+1))≤(∑ k ∈ range X,h (s+k+1))+_+_ at hs
  linarith only [payment,us,hs,extra,src]

#print axioms high_class
#print axioms transfer
end
end Erdos708.HighSmooth
