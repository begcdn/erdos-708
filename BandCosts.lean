module

public import BandSchedule
public import ClassWitness
public import ThinClass

@[expose] public section

namespace Erdos708.BandCosts
open Finset SparsePairTransfer ClassWitness ControllingPair
noncomputable section

theorem rank_factors (N : ℕ) (M a L : ℝ) (mp : 0≤M)
    (bounded : 128*(N+M+1)≤a*L) :
    let T := Real.exp (a*L/4)
    Real.exp (32*(N+M+1))≤T ∧ ((2*N).choose N:ℝ)≤T ∧ Real.exp (2*M)≤T := by
  intro T
  have h : Real.exp (32*(N+M+1))≤T := Real.exp_le_exp.mpr (by linarith)
  refine ⟨h,?_,Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])⟩
  have c := Nat.choose_le_two_pow (2*N) N
  calc
    _ ≤ (2:ℝ)^(2*N) := by exact_mod_cast c
    _ ≤ (Real.exp 1)^(2*N) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by rw [←Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith

/-- Explicit margins for the conditional witness mass, intersection cutoff,
core mass, and exceptional source count. Here m is the source count. -/
theorem frequent (Q : Finset ℕ) (v : ℕ → ℝ) (D T β m S : ℝ) (X N J : ℕ)
    (large : 8≤T) (mp : 0<m) (floor : 1/T^4≤β) (sat : S≤m*T)
    (rank : (β*X/8)*reciprocal (familySet Q v D X N) ≤ S*T)
    (choose : ((2*N).choose N:ℝ)≤T) (room : m*T^(12*J+40) ≤ X) :
    let F := familySet Q v D X N
    let r := 1/T^12
    X*reciprocal F ≤ m*T^7 ∧ reciprocal F<r^J ∧
    reciprocal (corePool F X (r^J)) ≤ 1/T^32 ∧
    ((exceptions F X J r).card:ℝ) ≤ J*m/T^3 := by
  intro F r
  have tp : 0<T := by linarith
  have t1 : 1<T := by linarith
  have fnn : 0≤reciprocal F := sum_nonneg fun _ _ => by positivity
  have xf : 0≤(X:ℝ)*reciprocal F := mul_nonneg (Nat.cast_nonneg _) fnn
  have mult := mul_le_mul_of_nonneg_right floor xf
  have raw : (1/T^4)*((X:ℝ)*reciprocal F) ≤ 8*(m*T^2) := by
    change (β*X/8)*reciprocal F ≤ S*T at rank
    nlinarith only [mult,rank,mul_le_mul_of_nonneg_right sat tp.le]
  have mass : X*reciprocal F ≤ m*T^7 := by
    have h := mul_le_mul_of_nonneg_left raw (pow_pos tp 4).le
    field_simp [tp.ne'] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left large (show 0≤m*T^6 by positivity)]
  let E := T^(12*J)
  have en : 0<E := pow_pos tp _
  have cap : m*E*T^40≤X := by simpa only [pow_add,←mul_assoc] using room
  have small : E*T^33*reciprocal F ≤ 1 := by
    apply le_of_mul_le_mul_left (a:=m*T^7) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right cap fnn,mass]
  have inv : r^J=1/E := by simp only [r,E,one_div,inv_pow,←pow_mul]
  have strict : reciprocal F<r^J := by
    rw [inv,lt_div_iff₀ en]
    by_contra! h
    have strictPow := one_lt_pow₀ t1 (by decide : (33:ℕ)≠0)
    nlinarith only [small,mul_le_mul_of_nonneg_right h (pow_pos tp 33).le,strictPow]
  obtain ⟨core,exc⟩ := pools Q v D r X N J (by dsimp [r]; positivity)
  change r^J*reciprocal (corePool F X (r^J)) ≤ ((2*N).choose N:ℝ)*reciprocal F at core
  have co := core.trans (mul_le_mul_of_nonneg_right choose fnn)
  have norm : reciprocal (corePool F X (r^J)) ≤ 1/T^32 := by
    let g := reciprocal (corePool F X (r^J))
    change r^J*g ≤ T*reciprocal F at co
    change g≤1/T^32
    rw [inv] at co
    have scaled := mul_le_mul_of_nonneg_left co en.le
    field_simp [en.ne'] at scaled
    apply (le_div_iff₀ (pow_pos tp 32)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right scaled (pow_pos tp 32).le,small]
  refine ⟨mass,strict,norm,?_⟩
  let K : ℝ := (2*N).choose N
  change _ ≤ J*(X*(K^2*r*reciprocal F)) at exc
  have kpos : 0≤K := Nat.cast_nonneg _
  have kb : K^2≤T^2 := by simpa only [sq] using mul_self_le_mul_self kpos choose
  apply exc.trans
  apply (le_div_iff₀ (pow_pos tp 3)).mpr
  dsimp [r]
  field_simp [tp.ne']
  nlinarith only [mul_le_mul_of_nonneg_right mass (show 0≤(J:ℝ)*T^2 by positivity),
    mul_le_mul_of_nonneg_right kb (show 0≤(J:ℝ)*((X:ℝ)*reciprocal F) by positivity)]

/-- Error term for all sources without a paying partner in a frequent bin. -/
theorem rejected_cost (T ε θ m K H G S : ℝ) (large : 8≤T) (mn : 0≤m)
    (kp : 0≤K) (hp : 0≤H) (gp : 0≤G) (sp : 0≤S)
    (geom : 0≤θ ∧ θ≤1) (pay : 1/T^10≤ε*θ)
    (kcap : K≤T) (hcap : H≤T) (core : G≤1/T^32) (sat : S≤m*T) :
    (1+θ*16*(K*H+1))*G*S/(ε*θ) ≤ m/T^17 := by
  have tp : 0<T := by linarith
  have coeff : 1+θ*16*(K*H+1) ≤ T^4 := by
    have h := mul_le_mul kcap hcap hp tp.le
    have h2 := mul_le_mul_of_nonneg_right geom.2 (show 0≤16*(K*H+1) by positivity)
    have sz : 64≤T^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤8) large]
    nlinarith only [h,h2,sz,mul_le_mul_of_nonneg_right sz (sq_nonneg T)]
  have numerator := mul_le_mul (mul_le_mul coeff core gp (pow_pos tp 4).le) sat sp
    (show 0≤T^4*(1/T^32) by positivity)
  have denom : 0<ε*θ := (by positivity : 0<1/T^10).trans_le pay
  apply (div_le_iff₀ denom).mpr
  apply numerator.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left pay (show 0≤m/T^17 by positivity))
  apply le_of_eq
  field_simp [tp.ne'] <;> ring

/-- Count loss in a rare bin; its probability threshold is T⁻⁴. -/
theorem rare_cost (T m β ξ S H : ℝ) (large : 8≤T) (mp : 0≤m) (sp : 0≤S)
    (hp : 0≤H) (b : β≤1/T^4) (err : ξ≤1/T^4) (sat : S≤m*T) (rank : H≤T) :
    4*(β+ξ)*S*H≤8*m/T^2 := by
  have tp : 0<T := by linarith
  calc
    _ ≤ 4*(1/T^4+1/T^4)*(m*T)*T := by gcongr
    _ = _ := by field_simp; ring

/-- Connect a selected band to the conditional witness theorem and the
actual exception/core estimates without hypotheses on the divisor family. -/
theorem selected (U P Q : Finset ℕ) (z v : ℕ → ℝ) (D L m l : ℝ)
    (n k k' X s J : ℕ) (st : BandSchedule.Step 128 L l k k') (fit : k'≤n)
    (top : X≤BandSchedule.cutoff n) (large : 100≤L) (mp : 0<m) (dn : 0≤D)
    (pz : P⊆U) (qz : Q⊆U) (zn : ∀ p ∈ U, 0≤z p) (cap : ∀ p ∈ Q, v p≤z p)
    (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤BandSchedule.cutoff (n-k'))
    (qp : ∀ p ∈ Q, Nat.Prime p ∧ p∉P ∧ BandSchedule.cutoff (n-k)<p ∧ p≤X)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (floor : ∀ a ∈ B, 1-D≤OversizedPartner.price P z a.val) :
    let T := Real.exp (st.a*L/4)
    let F := familySet Q v D X st.degree
    let r := 1/T^12
    8≤T → 1/T^4≤SmoothRows.probability P B →
    Real.exp (-4*L)≤1/(2*T^4) →
    ((OversizedPartner.saturated U z s X).card:ℝ)≤m*T →
    m*T^(12*J+40)≤X →
    X*reciprocal F ≤ m*T^7 ∧ reciprocal F<r^J ∧
    reciprocal (corePool F X (r^J))≤1/T^32 ∧ ((exceptions F X J r).card:ℝ)≤J*m/T^3 := by
  intro T F r big freq err sat room
  let Y := BandSchedule.cutoff (n-k')
  let Z := BandSchedule.cutoff (n-k)
  obtain ⟨hy,yz,_,cost,_,gap⟩ := BandSchedule.realize 128 L l n k k' X st fit Q top
    (fun p pm => ⟨(qp p pm).1,(qp p pm).2.2⟩) (by norm_num)
  have men := rank_factors st.degree (reciprocal Q) st.a L (sum_nonneg fun _ _ => by positivity) cost
  have idn : 1/T^4=Real.exp (-st.a*L) := by
    dsimp [T]; rw [←Real.exp_nat_mul,one_div,←Real.exp_neg]; congr 1 <;> ring
  have bg := freq
  rw [idn] at bg
  have logpos : 0≤Real.log Z := Real.log_nonneg (by exact_mod_cast (by omega : 1≤BandSchedule.cutoff (n-k)))
  have rank := reciprocal_bound U P Q z v D L Y Z s X st.degree large hy dn pz qz pp
    (fun p pm => ⟨(qp p pm).1,(qp p pm).2.1,(qp p pm).2.2.1.le⟩) zn cap B floor
    (by linarith only [err,freq,show 1/(2*T^4)=(1/T^4)/2 by ring]) (by dsimp [Z,BandSchedule.cutoff]; positivity)
    (gap.trans (mul_le_mul_of_nonneg_right bg logpos))
  exact frequent Q v D T _ m _ X st.degree J big mp freq sat
    (rank.trans (mul_le_mul_of_nonneg_left men.1 (Nat.cast_nonneg _))) men.2.1 room

/-- All frequent classes use the same pivot-density cutoff η/(16T⁸).
Its reciprocal fits inside the loss allowed by rejected_cost. -/
theorem density (T ε η β ξ Z : ℝ) (large : 8≤T) (ep : 0<ε) (et : 0<η)
    (small : η≤1/8) (floor : 1/T^4≤β) (enough : 16≤ε*η*T^2)
    (zp : 0<Z) (err : ξ≤η*(1/T^4)) (endpoint : 2/Z≤η*(1/T^4)) :
    let τ := 2/Z
    let θ := η*(1/T^4)^2/16
    0<θ ∧ θ≤1 ∧ 1/T^10≤ε*θ ∧ 2≤τ*Z ∧ ξ≤η*β ∧ τ≤η*β ∧
      1/Z≤(β-ξ-τ)/8 ∧ 4*θ≤η*(β-ξ-τ)^2 := by
  intro τ θ
  have tp : 0<T := by linarith
  have t1 : 1≤T := by linarith
  obtain ⟨pos,scale,x,t,tiny,sparse⟩ := ThinClass.common_parameters
    (by positivity : 0<1/T^4) floor zp et small err endpoint
  refine ⟨pos,?_,?_,scale,x,t,tiny,sparse⟩
  · have le : 1/T^4≤1 := by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ t1)
    dsimp [θ]
    nlinarith only [mul_self_le_mul_self (by positivity : 0≤1/T^4) le,
      mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity : 0≤1/T^4) le) et.le,small]
  · dsimp [θ]
    field_simp [tp.ne']
    nlinarith only [enough]

#print axioms density
#print axioms selected
#print axioms rejected_cost
#print axioms rare_cost
#print axioms frequent
#print axioms rank_factors
end
end Erdos708.BandCosts
