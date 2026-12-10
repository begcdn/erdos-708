module

public import BinResidual

@[expose] public section

namespace Erdos708.LowClassBound
open Finset SparsePairTransfer OversizedPartner HalfSample RoughRows SmoothRows SmoothClassError
open ClassWitness RoughCompanions
noncomputable section

/-- A complete comparison for a single low bin on bounded-degree,
bounded-price inputs, uniformly over the bin probability. -/
theorem compare (U P Q A : Finset ℕ) (z : ℕ → ℝ) (s X Y Z N J : ℕ) (D L ε η m T : ℝ)
    (pz : P⊆U) (qz : Q⊆U) (pp : ∀ p ∈ P,Nat.Prime p ∧ p≤Y)
    (qp : ∀ p ∈ Q,Nat.Prime p ∧ p∉P ∧ Z<p ∧ p≤X) (hz : ∀ p ∈ U,0≤z p ∧ z p≤1)
    (large : 100≤L) (hy : 2≤Y) (zl : 64≤Z) (ep : 0<ε) (et : 0<η) (small : η≤1/8)
    (hd : 0≤D) (unit : D≤1) (hJ : 0<J) (budget : 4≤J*ε) (mp : 0<m) (big : 8≤T)
    (enough : 16≤ε*η*T^2) (room : m*T^(12*J+40)≤X)
    (gap : 2048*L*Real.log Y≤(1/T^4)*Real.log Z)
    (err : Real.exp (-4*L)≤η*(1/T^4)) (endp : 2/(Z:ℝ)≤η*(1/T^4))
    (cost : Real.exp (32*(N+reciprocal Q+1))≤T)
    (choose : ((2*N).choose N:ℝ)≤T) (cof : Real.exp (2*reciprocal Q)≤T)
    (sat : ((saturated U z s X).card:ℝ)≤m*T) (satPrice : (∑ k ∈ saturated U z s X,price U z (s+k+1))≤m*T)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (width : ∀ a ∈ B,1-D≤price P z a.val ∧ price P z a.val<1 ∧ price P z a.val≤1-D+ε)
    (inside : A⊆range X) (bin : ∀ k ∈ A,part P (k+1)∈B)
    (deg : ∀ k ∈ A,(hits Q (k+1)).card≤N) (cap : ∀ k ∈ A,distinct Q z (k+1)≤4) :
    (∑ k ∈ A,hinge 2 (price P z (k+1)+price Q z (k+1))) ≤
      (∑ k ∈ range X,if part P (s+k+1)∈B then hinge 1 (price P z (s+k+1)+price Q z (s+k+1)) else 0) +
      (5*ε+32*η)*A.card+32*m/T^2+4*(J*m/T^3)+4*(m/T^17)+
      2*Real.exp (-4*L)*X*reciprocal Q+5*((X:ℝ)/Z) := by
  classical
  let v := fun p => min D (z p)
  let C := fun n => part P n∈B
  let V := fun k => distinct Q v (k+1)
  let F := fun q => ThinClass.partners Q v D q X
  let θ := η*(1/T^4)^2/16
  let Tq := Q.filter (fun q => ((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q))
  let W := ∑ q ∈ Tq,∑ k ∈ range X,ClassBudget.credit C F v D s X q k
  have tp : 0<T := by linarith
  have t1 : 1≤T := by linarith
  have zp : 0<Z := by omega
  have denom : 0≤1/T^4 := by positivity
  have b1 : 1/T^4≤1 := by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ t1 (n:=4))
  have zl' : 0≤Real.log Z := Real.log_nonneg (by exact_mod_cast (by omega : 1≤Z))
  have yl : 0≤Real.log Y := Real.log_nonneg (by exact_mod_cast (by omega : 1≤Y))
  have long : 100*L*Real.log Y≤Real.log Z := by
    nlinarith only [gap,mul_le_mul_of_nonneg_right b1 zl',mul_nonneg (by linarith : 0≤L) yl]
  have capV (k) (km : k∈A) : V k≤4 :=
    (sum_le_sum (fun p (_ : p∈hits Q (k+1)) => min_le_right D (z p))).trans (cap k km)
  have wn : 0≤W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right ..
  have errB := err.trans (mul_le_mul_of_nonneg_right (by linarith : η≤1) denom)
  have cn : 0≤reciprocal Q := sum_nonneg fun _ _ => by positivity
  have res : (∑ k ∈ A,hinge (1+D) (V k)) ≤ W +
      ((4*ε+32*η)*A.card+32*m/T^2+4*(J*m/T^3)+4*(m/T^17)) := by
    by_cases freq : 1/T^4≤probability P B
    swap
    · have rr := BinResidual.rare U P Q A z v s X N Y Z L D m T large hy zp long hd pp qz
        (fun p pm => ⟨(qp p pm).1,(qp p pm).2.1,(qp p pm).2.2.1.le⟩) (fun p pm => (hz p pm).1)
        (fun _ _ => ⟨min_le_right ..,min_le_left ..⟩) B (fun k km => ⟨mem_range.mp (inside km),bin k km⟩)
        deg capV mp.le big (le_of_not_ge freq) (by simpa using errB) sat
        ((Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])).trans cost)
      apply rr.trans
      linarith only [wn,show 0≤(4*ε+32*η)*A.card by positivity,show 0≤(J:ℝ)*m/T^3 by positivity,
        show 0≤m/T^17 by positivity]
    obtain ⟨pos,maxθ,pay,endp',ac,rounding,tiny,sparse⟩ := BandCosts.density T ε η (probability P B)
      (Real.exp (-4*L)) Z big ep et small freq enough (by exact_mod_cast zp) err endp
    let r := 1/T^12
    have raw := reciprocal_bound U P Q z v D L Y Z s X N large hy hd pz qz pp
      (fun p pm => ⟨(qp p pm).1,(qp p pm).2.1,(qp p pm).2.2.1.le⟩) (fun p pm => (hz p pm).1) (fun p _ => min_le_right ..)
      B (fun a am => (width a am).1) (by
        have sm := mul_le_mul_of_nonneg_right (by linarith : η≤1/2) denom
        linarith only [err,sm,freq]) zp (gap.trans (mul_le_mul_of_nonneg_right freq zl'))
    have family := BandCosts.frequent Q v D T (probability P B) m _ X N J big mp freq sat
      (raw.trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))) choose room
    have sep := disjoint_left.mpr (fun p (pm : p∈P) (qm : p∈Q) => (qp p qm).2.1 pm)
    have transfer := BinResidual.frequent U Q A z v s X N J D ε r θ η m T hd unit ep et.le hJ budget qz
      (fun p pm => (hz p pm).1) (fun p pm => ⟨(qp p pm).1,zl.trans (qp p pm).2.2.1.le⟩)
      (fun p pm => ⟨le_min hd (hz p (qz pm)).1,le_min (le_trans (min_le_left ..) unit) (min_le_right ..),min_le_left ..⟩)
      C (fun k km => ⟨mem_range.mp (inside km),bin k km⟩) deg capV big mp.le ⟨pos,maxθ⟩ pay choose cof
      satPrice family.2.1 family.2.2.1 family.2.2.2 (by
        intro q qm thin
        exact ThinClass.transfer U P Q z v D L (2/Z) η η θ s X q Y Z pz qz sep (fun p pm => (hz p pm).1)
          (fun p _ => min_le_right ..) qm pp (fun p pm => ⟨(qp p pm).1,(qp p pm).2.2.1.le⟩)
          hy zp large long et.le small (by positivity) endp' le_rfl B (fun a am => (width a am).1)
          ac rounding tiny sparse thin.le)
    change _ ≤ W+_+_+_ at transfer
    apply transfer.trans
    linarith only [show (0:ℝ)≤32*m/T^2 by positivity]
  have main := LowSmooth.assemble P Q A Tq F z B Y Z s X L D ε _ large hy zp hd ep.le pp qp
    (fun p pm => hz p (qz pm)) long inside bin width (filter_subset ..) (fun q _ p pm =>
      ⟨(mem_filter.mp pm).2.1,(mem_filter.mp pm).1⟩) res
  linarith only [main]

#print axioms compare
end
end Erdos708.LowClassBound
