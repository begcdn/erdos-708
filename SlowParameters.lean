module

public import ClassSum
public import RegularInputs
public import SparseDualPrice

@[expose] public section

namespace Erdos708.SlowParameters
open Finset
noncomputable section

/-- At the initial band the top endpoint can exceed X. Minimality of its
double-dyadic index bounds its logarithm by twice log X. -/
theorem block_room (n a b X : ℕ) (L l : ℝ) (st : BandSchedule.Step 128 L l a b)
    (fits : b≤n) (minimal : ∀ j<n,BandSchedule.cutoff j<X) (lp : 0≤L) :
    100*L*Real.log (BandSchedule.cutoff (n-b))≤Real.log X := by
  have step := st.step
  have np : 0<n := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
  have ht := minimal j (Nat.lt_succ_self _)
  have top : Real.log (BandSchedule.cutoff (j+1))≤2*Real.log X := by
    have h := Real.log_le_log (by dsimp [BandSchedule.cutoff]; positivity : (0:ℝ)<BandSchedule.cutoff j)
      (by exact_mod_cast ht.le : (BandSchedule.cutoff j:ℝ)≤X)
    rw [BandSchedule.log_cutoff] at h ⊢
    rw [pow_succ]
    linarith only [h]
  let Y := BandSchedule.cutoff (j+1-b)
  let Z := BandSchedule.cutoff (j+1-a)
  have mono : Z≤BandSchedule.cutoff (j+1) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have cap := (Real.log_le_log (by dsimp [Z,BandSchedule.cutoff]; positivity : (0:ℝ)<Z)
    (by exact_mod_cast mono)).trans top
  have vals := BandSchedule.realize 128 L l (j+1) a b (BandSchedule.cutoff (j+1)) st fits ∅ le_rfl (by simp) (by norm_num)
  have yz := vals.2.1
  have gap := vals.2.2.2.2.2
  have lpY : 0≤Real.log Y := Real.log_nonneg (by exact_mod_cast (show 1≤Y from (by decide : 1≤2).trans vals.1))
  have lpZ : 0≤Real.log Z := Real.log_nonneg (by exact_mod_cast (show 1≤Z from (by omega)))
  have fac : Real.exp (-st.a*L)≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg st.positive.le lp])
  have raw := gap.trans (mul_le_mul_of_nonneg_right fac lpZ)
  change 100*L*Real.log Y≤_
  nlinarith only [raw,cap,mul_nonneg lp lpY]

theorem numerical (X Z J : ℕ) (L T ε m M μ : ℝ) (lp : 1≤L) (mp : 0<m) (ep : 0<ε)
    (size : m*Real.exp L=X) (t1 : 1≤T) (scale : T≤Real.exp L)
    (zpos : 0<Z) (zlog : 2*L≤Real.log Z) (rough : M≤L) (smooth : μ≤10)
    (budget : (400+50*(J:ℝ)+4*J^2)*L≤ε*T) :
    let row := 2*Real.exp (-4*L)*X*M+5*((X:ℝ)/Z)
    let low := 32*m/T^2+4*(J*m/T^3)+4*(m/T^17)+row
    let high := 2*Real.exp (-4*L)*X*(100*L-1)+4*X*Real.exp (2*μ-100*L/4)+row
    let Y := Real.exp L*T
    J*low+high+8*(X/Y)*(2*μ+Real.log Y+1)≤ε*m := by
  intro row low high Y
  have tp : 0<T := by linarith
  have ex := Real.exp_pos L
  have el : L≤Real.exp L := by linarith [Real.add_one_le_exp L]
  have e1 : 1≤Real.exp L := by linarith
  have xy : (X:ℝ)/Y=m/T := by rw [←size]; dsimp [Y]; field_simp
  have logy : Real.log Y≤2*L := by
    dsimp [Y]; rw [Real.log_mul ex.ne' tp.ne',Real.log_exp]
    have t := Real.log_le_log tp scale
    rw [Real.log_exp] at t; linarith
  have q1 : (X:ℝ)/Z≤m/T := by
    apply (div_le_div_iff₀ (by exact_mod_cast zpos : 0<(Z:ℝ)) tp).mpr
    have z := Real.exp_le_exp.mpr zlog
    rw [Real.exp_log (by exact_mod_cast zpos : 0<(Z:ℝ)),two_mul,Real.exp_add] at z
    rw [←size,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left scale ex.le).trans z) mp.le
  have eqn : Real.exp (-4*L)*(X:ℝ)=m/Real.exp (3*L) := by
    rw [←size,mul_left_comm,←Real.exp_add,div_eq_mul_inv,←Real.exp_neg]
    congr 2; ring
  have decay : (m/Real.exp (3*L))*L ≤ m/T := by
    have cube : Real.exp (3*L)=Real.exp L^3 := by rw [show (3:ℝ)*L=(3:ℕ)*L by norm_num,Real.exp_nat_mul]
    rw [cube]
    apply (le_div_iff₀ tp).mpr
    field_simp [ex.ne']
    have e2 : Real.exp L*Real.exp L ≤ Real.exp L^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right e1 (sq_nonneg (Real.exp L))]
    have b := (mul_le_mul el scale tp.le ex.le).trans e2
    nlinarith only [b,mul_le_mul_of_nonneg_left b mp.le]
  let h := m/T
  have pos : 0≤h := by dsimp [h]; positivity
  have rowB : row≤7*h := by
    dsimp [row]; nlinarith only [mul_le_mul_of_nonneg_left rough
      (mul_nonneg (Real.exp_pos (-4*L)).le (Nat.cast_nonneg X)),congrArg (fun v : ℝ => v*L) eqn,decay,q1]
  have power (n : ℕ) (np : 1≤n) : m/T^n≤h := div_le_div_of_nonneg_left mp.le tp
    (by simpa only [pow_one] using (pow_le_pow_right₀ t1 np))
  have lj : 0≤(J:ℝ) := Nat.cast_nonneg _
  have lowB : low≤(43+4*J)*h := by
    have scaleJ := mul_le_mul_of_nonneg_left (power 3 (by decide)) lj
    dsimp [low]
    linarith only [power 2 (by decide),power 17 (by decide),scaleJ,rowB,
      show 32*m/T^2=32*(m/T^2) by ring,show J*m/T^3=J*(m/T^3) by ring]
  have etail : Real.exp (2*μ-100*L/4) ≤ Real.exp (-4*L) := Real.exp_le_exp.mpr (by linarith)
  have const : m/Real.exp (3*L)≤h := by
    apply le_trans _ decay
    nlinarith only [mul_le_mul_of_nonneg_left lp (show 0≤m/Real.exp (3*L) by positivity)]
  have highB : high≤211*h := by
    dsimp [high]
    nlinarith only [rowB,decay,const,eqn,congrArg (fun v : ℝ => v*L) eqn,
      mul_le_mul_of_nonneg_left etail (Nat.cast_nonneg (α:=ℝ) X),show 0≤Real.exp (-4*L)*X by positivity]
  rw [xy]
  change (J:ℝ)*low+high+8*h*(2*μ+Real.log Y+1)≤ε*m
  have limit := mul_le_mul_of_nonneg_right budget pos
  have cancel : T*h=m := by dsimp [h]; field_simp
  nlinarith only [mul_le_mul_of_nonneg_left lowB lj,highB,mul_le_mul_of_nonneg_right smooth pos,
    mul_le_mul_of_nonneg_right logy pos,limit,congrArg (ε*·) cancel,
    mul_le_mul_of_nonneg_right lp pos,mul_le_mul_of_nonneg_right lp (mul_nonneg lj pos),
    mul_le_mul_of_nonneg_right lp (mul_nonneg (sq_nonneg (J:ℝ)) pos),pos,mul_nonneg lj pos]

theorem profile_accuracy (L T ε Z : ℝ) (lp : 1≤L) (t1 : 1≤T) (fee : 4≤ε*T)
    (top : T^8≤Real.exp L) (zp : 0<Z) (zlog : 2*L≤Real.log Z) :
    Real.exp (-4*L)≤ε*(1/T^4) ∧ 2/Z≤ε*(1/T^4) := by
  have tp : 0<T := by linarith
  have ep : 0≤ε := by by_contra! h; linarith [mul_neg_of_neg_of_pos h tp]
  have pow4 := one_le_pow₀ t1 (n:=4)
  have pow3 := one_le_pow₀ t1 (n:=3)
  have sufficient : 2*T^4≤ε*T^8 := by
    have step := mul_le_mul_of_nonneg_right fee (pow_pos tp 7).le
    have ge : T^4≤T^7 := pow_le_pow_right₀ t1 (by decide)
    nlinarith only [step,ge,pow4]
  have inc := top.trans (Real.exp_le_exp.mpr (by linarith : L≤2*L))
  have z := Real.exp_le_exp.mpr zlog
  rw [Real.exp_log zp] at z
  constructor
  · rw [neg_mul,Real.exp_neg,←one_div]
    have bound := sufficient.trans (mul_le_mul_of_nonneg_left
      (top.trans (Real.exp_le_exp.mpr (by linarith : L≤4*L))) ep)
    field_simp [tp.ne']
    nlinarith only [bound,pow4]
  · have bound := sufficient.trans (mul_le_mul_of_nonneg_left (inc.trans z) ep)
    field_simp [tp.ne',zp.ne']
    linarith only [bound]

#print axioms profile_accuracy
#print axioms numerical
#print axioms block_room
end
end Erdos708.SlowParameters
