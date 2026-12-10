module

public import ClassSelection
public import ClassBudget

@[expose] public section

namespace Erdos708.ThinClass
open Finset RoughCompanions ClassWitness ClassBudget OversizedPartner SparsePairTransfer ConditionalRows
open SmoothRows SmoothClassError HalfSample
noncomputable section

def partners (Q : Finset ℕ) (v : ℕ → ℝ) (D : ℝ) (q X : ℕ) :=
  Q.filter fun p => p<q ∧ q*p*p≤X ∧ D<v q+v p

theorem target (U P Q : Finset ℕ) (z v : ℕ → ℝ) (D : ℝ) (s X q : ℕ)
    (pz : P⊆U) (qz : Q⊆U) (sep : Disjoint P Q) (qp : ∀ p ∈ Q, Nat.Prime p)
    (zn : ∀ p ∈ U, 0≤z p) (cap : ∀ p ∈ Q, v p≤z p) (qm : q∈Q)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor : ∀ a ∈ B, 1-D≤price P z a.val) :
    (partners Q v D q X).biUnion (fun p => classSites (fun n => part P n ∈ B) (q*p) s X) ⊆
      pivotSites U z s X q := by
  intro k km
  obtain ⟨p,pm,hit⟩ := mem_biUnion.mp km
  obtain ⟨mem,lt,_,gt⟩ := mem_filter.mp pm
  have pf : (q*p).primeFactors = {q,p} := by
    rw [Nat.primeFactors_mul (qp q qm).ne_zero (qp p mem).ne_zero,(qp q qm).primeFactors,(qp p mem).primeFactors]
    simp
  have sat := forced_of_factors U P Q z v D s X pz qz sep zn cap B floor (q*p)
    (by rw [pf]; exact insert_subset qm (singleton_subset_iff.mpr mem))
    (by simpa [pf,lt.ne'] using gt)
  exact mem_filter.mpr ⟨sat hit,(dvd_mul_right ..).trans (mem_filter.mp hit).2.1⟩

theorem shift_length (d Z t X : ℕ) (dp : 0<d) (room : d*Z≤X) :
    Z≤(t+X)/d-t/d := by
  have h : (t+d*Z)/d ≤ (t+X)/d := Nat.div_le_div_right (Nat.add_le_add_left room t)
  rw [Nat.add_mul_div_left _ _ dp] at h
  omega

/-- A single lower bound Z for the rough primes verifies the marginal,
endpoint and quotient-length hypotheses for every nonempty thin row. -/
theorem transfer (U P Q : Finset ℕ) (z v : ℕ → ℝ) (D L τ δ η θ : ℝ) (s X q Y Z : ℕ)
    (pz : P⊆U) (qz : Q⊆U) (sep : Disjoint P Q) (zn : ∀ p ∈ U, 0≤z p)
    (cap : ∀ p ∈ Q, v p≤z p) (qm : q∈Q) (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (qp : ∀ p ∈ Q, Nat.Prime p ∧ Z≤p) (hy : 2≤Y) (zp : 0<Z) (large : 100≤L)
    (logroom : 100*L*Real.log Y≤Real.log Z) (et : 0≤η) (small : η≤1/8)
    (fee : 0≤τ) (endpoint : 2≤τ*Z) (delta : δ≤η)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor : ∀ a ∈ B, 1-D≤price P z a.val)
    (accuracy : Real.exp (-4*L)≤η*probability P B) (rounding : τ≤η*probability P B)
    (tiny : (1:ℝ)/Z ≤ (probability P B-Real.exp (-4*L)-τ)/8)
    (density : 4*θ≤δ*(probability P B-Real.exp (-4*L)-τ)^2)
    (thin : ((pivotSites U z s X q).card:ℝ)≤θ*((X:ℝ)/q)) :
    let F := partners Q v D q X
    let C := fun n => part P n ∈ B
    (∑ k ∈ range X, ClassBudget.credit C (fun _ => F) v D 0 X q k) ≤
      (1+8*η)*∑ k ∈ range X, ClassBudget.credit C (fun _ => F) v D s X q k := by
  intro F C
  by_cases ne : F.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne,ClassBudget.credit,rowCredit,hinge]
  let H := (X:ℝ)/q
  have qr := (qp q qm).1
  have zpos : (0:ℝ)<Z := by exact_mod_cast zp
  have qpos : (0:ℝ)<q := by exact_mod_cast qr.pos
  have prime (p) (pm : p∈F) := qp p (mem_filter.mp pm).1
  have fit (p) (pm : p∈F) := (mem_filter.mp pm).2.2.1
  have bound (p) (pm : p∈F) : (p:ℝ)^2≤H := by
    apply (le_div_iff₀ qpos).mpr
    exact_mod_cast (by simpa [sq,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using fit p pm : p^2*q≤X)
  obtain ⟨p₀,pm₀⟩ := ne
  have size (p) (pm : p∈F) : (p:ℝ)≤Real.sqrt H := Real.le_sqrt_of_sq_le (bound p pm)
  have zle : (Z:ℝ)≤Real.sqrt H := (by exact_mod_cast (prime p₀ pm₀).2 : (Z:ℝ)≤p₀).trans (size p₀ pm₀)
  have root := zpos.trans_le zle
  have hp := Real.sqrt_pos.mp root
  have sqr := Real.sq_sqrt hp.le
  have endp := endpoint.trans (mul_le_mul_of_nonneg_left zle fee)
  have rm : 0<probability P B-Real.exp (-4*L)-τ := by linarith [one_div_pos.mpr zpos]
  have prob : 0<probability P B := by linarith [(Real.exp_pos (-4*L))]
  have dis (p) (pm : p∈Q) : p∉P := fun h => disjoint_left.mp sep h pm
  have row := SmoothRows.credit P F Y q s X B (fun p => hinge D (v p+v q))
    H (Real.sqrt H) L τ δ large hy pp qr (dis q qm)
    (fun p pm => ⟨(prime p pm).1,dis p (mem_filter.mp pm).1⟩) hp fee rm (by linarith)
    rfl sqr.le ((mul_le_mul_of_nonneg_right endp root.le).trans_eq (by rw [mul_assoc,←sq,sqr])) size
    (fun p pm => (one_div_le_one_div_of_le zpos (by exact_mod_cast (prime p pm).2)).trans tiny)
    (by
      intro p pm t _
      apply logroom.trans (Real.log_le_log zpos ?_)
      exact_mod_cast shift_length (q*p) Z t X (Nat.mul_pos qr.pos (prime p pm).1.pos)
        ((Nat.mul_le_mul_left (q*p) (prime p pm).2).trans (fit p pm)))
    (by
      have ct := card_le_card (target U P Q z v D s X q pz qz sep (fun p pm => (qp p pm).1) zn cap qm B floor)
      have cnt : (((F.biUnion (fun p => classSites C (q*p) s X)).card):ℝ) ≤ θ*H :=
        (by exact_mod_cast ct : _ ≤ ((pivotSites U z s X q).card:ℝ)).trans thin
      nlinarith only [cnt,mul_le_mul_of_nonneg_right density hp.le])
  apply row.trans
  apply mul_le_mul_of_nonneg_right (ClassBudget.ratio prob et small accuracy rounding delta)
  exact sum_nonneg fun _ _ => le_max_right ..

/-- Sum the retained source residuals within a bin. A relative row error
costs at most that fraction of the retained source price budget. -/
theorem retained (Q T A : Finset ℕ) (v V : ℕ → ℝ) (D ε η b : ℝ) (s X : ℕ)
    (C : ℕ → Prop) [DecidablePred C] (ep : 0≤ε) (et : 0≤η)
    (inside : A⊆range X) (bin : ∀ k ∈ A, C (k+1))
    (bound : ∑ k ∈ A, hinge (1+D) (V k) ≤ b)
    (witness : ∀ k ∈ A, 1+D+2*ε<V k → ∃ q ∈ T, ∃ p ∈ Q, p<q ∧
      q*p*p≤X ∧ q*p ∣ k+1 ∧ V k-1-D-ε≤v q+v p-D)
    (rows : ∀ q ∈ T, (∑ k ∈ range X, ClassBudget.credit C (fun q => partners Q v D q X) v D 0 X q k) ≤
      (1+8*η)*∑ k ∈ range X, ClassBudget.credit C (fun q => partners Q v D q X) v D s X q k) :
    ∑ k ∈ A, hinge (1+D) (V k) ≤
      (∑ q ∈ T, ∑ k ∈ range X, ClassBudget.credit C (fun q => partners Q v D q X) v D s X q k)
      + 2*ε*A.card + 8*η*b := by
  let c := fun t q k => ClassBudget.credit C (fun q => partners Q v D q X) v D t X q k
  have nn (t q k) : 0≤c t q k := le_max_right ..
  have point (k) (km : k∈A) : hinge (1+D) (V k) ≤ 2*ε+∑ q ∈ T,c 0 q k := by
    by_cases high : 1+D+2*ε<V k
    · obtain ⟨q,qm,p,pm,lt,fit,dv,pay⟩ := witness k km high
      have gt : D<v q+v p := by linarith
      have fp : p ∈ partners Q v D q X := mem_filter.mpr ⟨pm,lt,fit,gt⟩
      have kp : k ∈ classSites C (q*p) 0 X := mem_filter.mpr ⟨inside km,by simpa using dv,by simpa using bin k km⟩
      let w := fun p => hinge D (v p+v q)
      let row := fun p => classSites C (q*p) 0 X
      have wm : w p ∈ insert 0 (((partners Q v D q X).filter (fun t => k ∈ row t)).image w) :=
        mem_insert_of_mem (mem_image_of_mem w (mem_filter.mpr ⟨fp,kp⟩))
      have ll : w p ≤ rowCredit (partners Q v D q X) w row k := le_sup' id wm
      have hh : w p ≤ c 0 q k := ll.trans (by simp [c,ClassBudget.credit,w,row,hinge])
      have charged := hh.trans (single_le_sum (fun t _ => nn 0 t k) qm)
      change max (v p+v q-D) 0 ≤ _ at charged
      unfold hinge
      apply max_le <;> linarith [le_max_left (v p+v q-D) 0,nn 0 q k,sum_nonneg (fun t (_ : t∈T) => nn 0 t k)]
    · unfold hinge
      apply max_le <;> linarith [sum_nonneg (fun t (_ : t∈T) => nn 0 t k)]
  have pts := sum_le_sum point
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm] at pts
  have cmp := sum_le_sum fun q (qm : q∈T) =>
    (sum_le_sum_of_subset_of_nonneg inside (fun k _ _ => nn 0 q k)).trans (rows q qm)
  rw [←mul_sum] at cmp
  let targetSum := ∑ q ∈ T, ∑ k ∈ range X,c s q k
  change _ ≤ (1+8*η)*targetSum at cmp
  change _ ≤ targetSum+_+_ 
  by_cases h : targetSum≤b
  · nlinarith only [pts,cmp,mul_le_mul_of_nonneg_left h (by linarith : 0≤8*η)]
  · have bp : 0≤b := (sum_nonneg (fun k (_ : k∈A) => le_max_right ..)).trans bound
    nlinarith only [bound,lt_of_not_ge h,mul_nonneg ep (Nat.cast_nonneg A.card),mul_nonneg et bp]

/-- Full residual comparison on regular high-excess sources in one bin.
Its inputs are divisor descriptions of the sources and the row comparison,
with no assumption that the sources already have usable partners. -/
theorem regular (U Q A : Finset ℕ) (z v V : ℕ → ℝ) (s X N J : ℕ) (ε D r θ η M : ℝ)
    (ep : 0<ε) (th : 0<θ) (et : 0≤η) (unit : D≤1) (hJ : 0<J)
    (sub : Q⊆U) (hz : ∀ p ∈ U, 0≤z p) (qp : ∀ p ∈ Q, Nat.Prime p ∧ 64≤p)
    (vp : ∀ p ∈ Q, 0≤v p ∧ v p≤min 1 (z p) ∧ v p≤D)
    (finish : reciprocal (familySet Q v D X N)<r^J)
    (labels : ∀ k ∈ A, k<X ∧ k ∉ ControllingPair.exceptions (familySet Q v D X N) X J r ∧
      ∃ q ∈ Q, ∃ F ⊆ Q, F.card≤N ∧ (∀ p ∈ F, p<q) ∧ q*(∏ t ∈ F,t) ∣ k+1 ∧
      ∑ p ∈ F,v p ≤ J*ε ∧ V k = (∑ p ∈ F,v p)+v q ∧ 1+D+2*ε<V k)
    (C : ℕ → Prop) [DecidablePred C] (bin : ∀ k ∈ A, C (k+1))
    (cap : ∀ k ∈ A, hinge (1+D) (V k)≤M) (non : 0≤M)
    (rows : ∀ q ∈ Q, ((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q) →
      (∑ k ∈ range X, ClassBudget.credit C (fun q => partners Q v D q X) v D 0 X q k) ≤
      (1+8*η)*∑ k ∈ range X, ClassBudget.credit C (fun q => partners Q v D q X) v D s X q k) :
    let T := Q.filter (fun q => ((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q))
    let G := ControllingPair.corePool (familySet Q v D X N) X (r^J)
    let S := ∑ k ∈ saturated U z s X, price U z (s+k+1)
    ∑ k ∈ A, hinge (1+D) (V k) ≤
      (∑ q ∈ T, ∑ k ∈ range X, ClassBudget.credit C (fun q => partners Q v D q X) v D s X q k)
      + (2*ε+8*η*M)*A.card +
      M*((1+θ*16*((2*N).choose N*Real.exp (2*reciprocal Q)+1))*reciprocal G*S/(ε*θ)) := by
  classical
  intro T G S
  let good := A.filter fun k => ∃ q ∈ T, ∃ p ∈ Q, p<q ∧ q*p*p≤X ∧ q*p ∣ k+1 ∧ V k-1-D-ε≤v q+v p-D
  let bad := A \ good
  have gs : good⊆A := filter_subset ..
  have bs : bad⊆A := sdiff_subset
  have reject := ClassSelection.rejected U Q bad z v V s X N J ε D r θ ep.le th.le unit hJ
    sub hz qp vp finish (fun k km => labels k (bs km)) (by
      intro k km q qm p pm lt dv fit thin pay
      exact (mem_sdiff.mp km).2 (mem_filter.mpr ⟨bs km,q,mem_filter.mpr ⟨qm,thin⟩,p,pm,lt,fit,dv,pay⟩))
  have bc := (le_div_iff₀ (mul_pos ep th)).mpr ((mul_comm ..).le.trans reject)
  have sum_cap (B : Finset ℕ) (bsub : B⊆A) : ∑ k ∈ B, hinge (1+D) (V k) ≤ M*B.card := by
    simpa [mul_comm] using sum_le_sum (fun k (km : k∈B) => cap k (bsub km))
  have paid := retained Q T good v V D ε η (M*good.card) s X C ep.le et
    (fun k km => mem_range.mpr (labels k (gs km)).1) (fun k km => bin k (gs km))
    (sum_cap good gs) (fun k km _ => (mem_filter.mp km).2)
    (fun q qm => rows q (mem_filter.mp qm).1 (mem_filter.mp qm).2)
  rw [←sum_sdiff gs]
  have cg : (good.card:ℝ)≤A.card := by exact_mod_cast card_le_card gs
  have weight : 0≤2*ε+8*η*M := by positivity
  change (∑ k ∈ bad, _) + _ ≤ _
  nlinarith only [paid,sum_cap bad bs,mul_le_mul_of_nonneg_left cg weight,
    mul_le_mul_of_nonneg_left bc non]

/-- One density cutoff works simultaneously for all bins above a probability
floor b, with endpoint allowance 2/Z and relative error controlled by η. -/
theorem common_parameters {β b ξ η Z : ℝ} (bp : 0<b) (floor : b≤β)
    (zp : 0<Z) (ep : 0<η) (small : η≤1/8)
    (acc : ξ≤η*b) (endp : 2/Z≤η*b) :
    let τ := 2/Z
    let θ := η*b^2/16
    0<θ ∧ 2≤τ*Z ∧ ξ≤η*β ∧ τ≤η*β ∧
      1/Z≤(β-ξ-τ)/8 ∧ 4*θ≤η*(β-ξ-τ)^2 := by
  intro τ θ
  have h : η*b ≤ b/8 := by nlinarith only [mul_le_mul_of_nonneg_right small bp.le]
  have low : b/2 ≤ β-ξ-τ := by dsimp [τ]; linarith
  have sqr := mul_self_le_mul_self (by linarith : 0≤b/2) low
  have up := mul_le_mul_of_nonneg_left floor ep.le
  refine ⟨by dsimp [θ]; positivity,by dsimp [τ]; rw [div_mul_cancel₀ _ zp.ne'],
    acc.trans up,endp.trans up,?_,?_⟩
  · dsimp [τ] at *
    linarith only [endp,h,low,show 2/Z=2*(1/Z) by ring]
  · dsimp [θ]
    nlinarith only [mul_le_mul_of_nonneg_left sqr ep.le]

#print axioms common_parameters
#print axioms regular
#print axioms retained
#print axioms target
#print axioms transfer
end
end Erdos708.ThinClass
