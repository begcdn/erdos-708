module

public import ConditionalRank

@[expose] public section

namespace Erdos708.BandSchedule
open Finset Filter SparsePairTransfer
noncomputable section

/-- A dyadic index is one logarithm below the usual exponent. -/
def cutoff (j : ℕ) : ℕ := 2^(2^j)

theorem mass (Q : Finset ℕ) (j k : ℕ)
    (pool : ∀ p ∈ Q, Nat.Prime p ∧ cutoff j<p ∧ p≤cutoff (j+k)) :
    reciprocal Q ≤ 4*k := by
  induction k generalizing Q with
  | zero =>
    have em : Q=∅ := eq_empty_iff_forall_notMem.mpr (fun p pm => (pool p pm).2.1.not_ge (pool p pm).2.2)
    simp [em,reciprocal]
  | succ k ih =>
    let A := Q.filter (fun p => p≤cutoff (j+k))
    let B := Q \ A
    have lower := ih A (fun p pm => ⟨(pool p (mem_filter.mp pm).1).1,
      (pool p (mem_filter.mp pm).1).2.1,(mem_filter.mp pm).2⟩)
    let a := 2^(j+k)
    have ap : 0<a := by dsimp [a]; positivity
    have upper := ConditionalRank.shell B a a ap (by
      intro p pm
      obtain ⟨qm,am⟩ := mem_sdiff.mp pm
      refine ⟨(pool p qm).1,lt_of_not_ge (fun h => am (mem_filter.mpr ⟨qm,h⟩)),?_⟩
      simpa only [cutoff,a,←Nat.add_assoc,pow_succ,Nat.mul_two] using (pool p qm).2.2)
    have eqn := sum_sdiff (f:=fun p : ℕ => (1:ℝ)/p) (filter_subset _ _ : A⊆Q)
    change reciprocal B+reciprocal A=reciprocal Q at eqn
    have an : (a:ℝ)≠0 := by exact_mod_cast ap.ne'
    rw [mul_div_cancel_right₀ _ an] at upper
    push_cast
    linarith

/-- A step controls the rough-factor degree tail, its exponential
multiplicity loss, and the separation needed by the smooth-profile bound. -/
structure Step (B L lower : ℝ) (k k' : ℕ) where
  a : ℝ
  degree : ℕ
  tilt : ℝ
  floor : lower≤a
  positive : 0<a
  step : k<k'
  tail : Real.exp (3*L)*Real.exp (tilt*(4*k)) ≤ (1+tilt)^degree
  tilt_nonneg : 0≤tilt
  cost : B*(degree+4*k+1)≤a*L
  gap : 2048*L*Real.exp (a*L)≤(2:ℝ)^(k'-k)

inductive Chain (B L lower : ℝ) : ℕ → ℕ → Prop
  | start : Chain B L lower 0 0
  | next {i k k'} : Chain B L lower i k → Step B L lower k k' → Chain B L lower (i+1) k'

theorem weaken {B L l u : ℝ} (h : l≤u) {i k : ℕ} (c : Chain B L u i k) : Chain B L l i k := by
  induction c with
  | start => exact .start
  | next _ st ih =>
    exact .next ih {st with floor := h.trans st.floor}

/-- The lower probability exponent is bounded away from zero uniformly in L,
even after choosing an arbitrarily long fixed menu of cutoffs. -/
theorem menu (B : ℝ) (b1 : 1≤B) (i : ℕ) (d : ℝ) (dp : 0<d) :
    ∃ l : ℝ, 0<l ∧ ∀ᶠ L : ℝ in atTop, ∃ k : ℕ, (k:ℝ)≤d*L ∧ Chain B L l i k := by
  induction i generalizing d with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L lp
    exact ⟨0,by simpa using mul_nonneg dp.le lp,.start⟩
  | succ i ih =>
    let a := d/16
    let t := 32*B/a
    let c := Real.exp t-1
    let e := min (d/4) (min (a/(32*B)) (1/(4*Real.exp t)))
    have ap : 0<a := by dsimp [a]; positivity
    have bp : 0<B := by linarith
    have tp : 0<t := by dsimp [t]; positivity
    have cp : 0≤c := by dsimp [c]; linarith [Real.add_one_le_exp t]
    have ep : 0<e := by dsimp [e]; positivity
    obtain ⟨l,lp,prev⟩ := ih e ep
    refine ⟨min l a,lt_min lp ap,?_⟩
    filter_upwards [prev,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*B/a),
      eventually_ge_atTop (4096/a^2),eventually_ge_atTop (1/a)] with L prev large size big one
    obtain ⟨k,km,chain⟩ := prev
    have Lp : 0<L := by linarith
    let N := ⌈4*L/t⌉₊
    let g := ⌈4*a*L⌉₊
    have nlo := Nat.le_ceil (4*L/t)
    have nhi := (Nat.ceil_lt_add_one (by positivity : 0≤4*L/t)).le
    have glo := Nat.le_ceil (4*a*L)
    have ghi := (Nat.ceil_lt_add_one (by positivity : 0≤4*a*L)).le
    have hl : 1≤a*L := by have := (div_le_iff₀ ap).mp one; linarith
    have k1 := km.trans (mul_le_mul_of_nonneg_right (min_le_left _ _ : e≤d/4) Lp.le)
    have k2 := km.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_left ..) : e≤a/(32*B)) Lp.le)
    have k3 := km.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..) : e≤1/(4*Real.exp t)) Lp.le)
    have nfee : B*N ≤ a*L/8+B := by
      have h := mul_le_mul_of_nonneg_left nhi bp.le
      have eqn : B*(4*L/t)=a*L/8 := by
        dsimp [t]; field_simp; ring
      rw [mul_add,eqn,mul_one] at h
      exact h
    have kfee : 4*B*k≤a*L/8 := by
      have h := mul_le_mul_of_nonneg_right k2 (show 0≤32*B by positivity)
      nlinarith only [h,congrArg (fun x : ℝ => x*L) (div_mul_cancel₀ a (by positivity : 32*B≠0))]
    have tail : c*(4*k)≤L := by
      have h := mul_le_mul_of_nonneg_right k3 (show 0≤4*Real.exp t by positivity)
      have idn := congrArg (fun x : ℝ => x*L) (div_mul_cancel₀ 1 (by positivity : 4*Real.exp t≠0))
      dsimp [c]
      nlinarith only [h,idn,Nat.cast_nonneg (α:=ℝ) k]
    have expbig : 2048*L≤Real.exp (a*L) := by
      have h := (div_le_iff₀ (sq_pos_of_pos ap)).mp big
      have ee := Real.quadratic_le_exp_of_nonneg (mul_nonneg ap.le Lp.le)
      nlinarith only [mul_le_mul_of_nonneg_right h Lp.le,ee,hl]
    refine ⟨k+g,?_,.next (weaken (min_le_left ..) chain) ?_⟩
    · push_cast; dsimp [g,a] at *; linarith
    refine ⟨a,N,c,min_le_right ..,ap,?_,?_,cp,?_,?_⟩
    · have gp : 0<g := Nat.ceil_pos.mpr (by positivity)
      omega
    · dsimp [c]; rw [show 1+(Real.exp t-1)=Real.exp t by ring,←Real.exp_nat_mul,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have enough := (div_le_iff₀ tp).mp nlo
      linarith
    · have h := (div_le_iff₀ ap).mp size
      linarith
    · rw [Nat.add_sub_cancel_left,←Real.exp_log (by norm_num : 0<(2:ℝ)),←Real.exp_nat_mul]
      apply (mul_le_mul_of_nonneg_right expbig (Real.exp_pos _).le).trans
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have l2 := Real.log_two_gt_d9
      exact le_trans (by dsimp [g]; linarith : a*L+a*L≤(g:ℝ)/2)
        (by nlinarith only [mul_le_mul_of_nonneg_left l2.le (Nat.cast_nonneg (α:=ℝ) g),
          Nat.cast_nonneg (α:=ℝ) g])

theorem log_cutoff (j : ℕ) : Real.log (cutoff j) = (2:ℝ)^j * Real.log 2 := by
  simp [cutoff,Real.log_pow]

/-- Interpret an abstract step as integer cutoffs and a bound for the
actual reciprocal sum of the selected primes. -/
theorem realize (B L l : ℝ) (n k k' X : ℕ) (st : Step B L l k k') (fits : k'≤n)
    (Q : Finset ℕ) (top : X≤cutoff n) (pool : ∀ p ∈ Q, Nat.Prime p ∧ cutoff (n-k)<p ∧ p≤X)
    (Bpos : 0≤B) :
    let Z := cutoff (n-k)
    let Y := cutoff (n-k')
    2≤Y ∧ Y<Z ∧ reciprocal Q≤4*k ∧
    B*(st.degree+reciprocal Q+1)≤st.a*L ∧
    Real.exp (3*L)*Real.exp (st.tilt*reciprocal Q) ≤ (1+st.tilt)^st.degree ∧
    2048*L*Real.log Y ≤ Real.exp (-st.a*L)*Real.log Z := by
  intro Z Y
  have kk := st.step
  have h := mass Q (n-k) k (by
    rw [Nat.sub_add_cancel (kk.le.trans fits)]
    intro p pm; exact ⟨(pool p pm).1,(pool p pm).2.1,(pool p pm).2.2.trans top⟩)
  have y0 : 2≤Y := Nat.le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by decide)))
  have ord : Y<Z := Nat.pow_lt_pow_right (by decide : 1<2)
    (Nat.pow_lt_pow_right (by decide : 1<2) (by omega))
  have ratio : Real.log Z = (2:ℝ)^(k'-k)*Real.log Y := by
    simp only [Z,Y,log_cutoff]
    rw [←mul_assoc,←pow_add,show k'-k+(n-k')=n-k by omega]
  refine ⟨y0,ord,h,(mul_le_mul_of_nonneg_left (by linarith : _+reciprocal Q+1≤(st.degree:ℝ)+4*k+1) Bpos).trans st.cost,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h st.tilt_nonneg))
      (Real.exp_pos _).le).trans st.tail
  · have ly : 0≤Real.log Y := Real.log_nonneg (by exact_mod_cast (by omega : 1≤Y))
    have sh := mul_le_mul_of_nonneg_right st.gap ly
    rw [←ratio] at sh
    rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [sh]

/-- A low-cost band exists for every cumulative source-price function whose
total increase is bounded. The selected step retains all scale guarantees. -/
theorem cheap {B L l : ℝ} {i k : ℕ} (ch : Chain B L l i k) (pos : 0 < i)
    (f : ℕ → ℝ) (fee : ℝ) (total : f k-f 0 ≤ i*fee) :
    ∃ a b : ℕ, b≤k ∧ Nonempty (Step B L l a b) ∧ f b-f a≤fee := by
  by_contra! failed
  have grow {j h : ℕ} (c : Chain B L l j h) (fit : h≤k) :
      (j:ℝ)*fee ≤ f h-f 0 ∧ (0 < j → (j:ℝ)*fee < f h-f 0) := by
    induction c with
    | start => simp
    | @next j h h' prev step ih =>
      have pref := (ih (step.step.le.trans fit)).1
      have inc := failed h h' fit ⟨step⟩
      push_cast
      constructor <;> intros <;> linarith
  exact (grow ch le_rfl).2 pos |>.not_ge total

/-- Enclose X by the first double-dyadic endpoint. Under the slowly sparse
hypothesis its index is at least cL, so a chain of cost at most cL/2 fits. -/
theorem top_index (X : ℕ) (c L : ℝ) (hx : 2≤X) (slow : c*L≤Real.log (Real.log X)) :
    ∃ n : ℕ, X≤cutoff n ∧ (∀ j<n, cutoff j<X) ∧ c*L≤n := by
  have ex : ∃ n : ℕ, X≤cutoff n := ⟨X,(Nat.le_of_lt (Nat.lt_two_pow_self (n:=X))).trans
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=2^X)))⟩
  let n := Nat.find ex
  have top : X≤cutoff n := Nat.find_spec ex
  refine ⟨n,top,fun j hj => lt_of_not_ge (Nat.find_min ex hj),?_⟩
  have xp : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have xl : 0<Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have log1 := Real.log_le_log xp (by exact_mod_cast top : (X:ℝ)≤cutoff n)
  rw [log_cutoff] at log1
  have ln := Real.log_two_lt_d9.le
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have logsmall : Real.log 2≤1 := by linarith
  have bound : Real.log X≤(2:ℝ)^n := log1.trans (by
    simpa using mul_le_mul_of_nonneg_left logsmall (show 0≤(2:ℝ)^n by positivity))
  have log2 := Real.log_le_log xl bound
  rw [Real.log_pow] at log2
  exact slow.trans (log2.trans (by simpa using mul_le_mul_of_nonneg_left logsmall (Nat.cast_nonneg (α:=ℝ) n)))

theorem bottom (c A : ℝ) (cp : 0<c) :
    ∀ᶠ L : ℝ in atTop, ∀ n k : ℕ, c*L≤n → (k:ℝ)≤c*L/2 →
      A*L ≤ Real.log (cutoff (n-k)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (64*A/c^2)] with L lp big n k top short
  have kn : k≤n := by exact_mod_cast (show (k:ℝ)≤n by nlinarith [mul_pos cp (by linarith : 0<L)])
  let x := (n-k:ℕ)*Real.log 2
  have l2 : 1/2≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lin : c*L/4≤x := by
    dsimp [x]
    rw [Nat.cast_sub kn]
    nlinarith only [mul_le_mul_of_nonneg_left l2 (show 0≤(n:ℝ)-k by exact sub_nonneg.mpr (by exact_mod_cast kn)),top,short]
  have pos : 0≤c*L/4 := by positivity
  have ee := Real.quadratic_le_exp_of_nonneg (pos.trans lin)
  have lower := (div_le_iff₀ (sq_pos_of_pos cp)).mp big
  rw [log_cutoff]
  have eqn : (2:ℝ)^(n-k)=Real.exp x := by simp [x,Real.exp_nat_mul,Real.exp_log]
  rw [eqn]
  nlinarith only [mul_le_mul_of_nonneg_right lower (show 0≤L by linarith),
    mul_self_le_mul_self pos lin,ee,pos.trans lin,mul_le_mul_of_nonneg_left l2 (Real.exp_pos x).le]

/-- Simultaneously bound the witness parameter above by the available
density ratio and below by any prescribed linear multiple of L. -/
theorem margin (B l d A : ℝ) (H : ℕ) (lp : 0<l) (small : (H:ℝ)*d≤4) :
    ∀ᶠ L : ℝ in atTop, ∀ k k' : ℕ, ∀ st : Step B L l k k', (k':ℝ)≤d*L →
      let T := Real.exp (st.a*L/4)
      A*L≤T ∧ T^H≤Real.exp L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (32*A/l^2)] with L pos big k k' st fit
  intro T
  have hL : 0≤L := by linarith
  have m := mul_le_mul_of_nonneg_right st.floor hL
  have p : 0≤l*L/4 := by positivity
  have h := (div_le_iff₀ (sq_pos_of_pos lp)).mp big
  have ee := Real.quadratic_le_exp_of_nonneg p
  have ub : Real.exp (st.a*L) ≤ (2:ℝ)^(k'-k) :=
    (by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤2048*L by linarith) (Real.exp_pos (st.a*L)).le] :
      _ ≤ 2048*L*Real.exp (st.a*L)).trans st.gap
  have logu := Real.log_le_log (Real.exp_pos _) ub
  rw [Real.log_exp,Real.log_pow,Nat.cast_sub st.step.le] at logu
  have dif : (0:ℝ)≤k'-k := sub_nonneg.mpr (by exact_mod_cast st.step.le)
  have ub' : st.a*L≤(k':ℝ) := by
    nlinarith only [logu,mul_le_mul_of_nonneg_right (show Real.log 2≤1 by linarith [Real.log_two_lt_d9]) dif,Nat.cast_nonneg (α:=ℝ) k]
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr (by linarith : l*L/4≤st.a*L/4))
    nlinarith only [ee,p,mul_le_mul_of_nonneg_right h hL]
  · dsimp [T]
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (ub'.trans fit) (Nat.cast_nonneg (α:=ℝ) H),
      mul_le_mul_of_nonneg_right small hL]

/-- A menu for each sufficiently large instance. The extra step supplies
the degree and witness budgets for the pool below the final candidate band. -/
theorem uniform (i H : ℕ) (c A : ℝ) (cp : 0<c) :
    ∃ l : ℝ, 0<l ∧ ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, 2≤X → c*L≤Real.log (Real.log X) →
      ∃ n k last : ℕ, X≤cutoff n ∧ (∀ j<n, cutoff j<X) ∧ last≤n ∧
      Chain 128 L l i k ∧ Nonempty (Step 128 L l k last) ∧
      (∀ j≤last, A*L≤Real.log (cutoff (n-j))) ∧
      (∀ j h, ∀ st : Step 128 L l j h, h≤last →
        A*L≤Real.exp (st.a*L/4) ∧ (Real.exp (st.a*L/4))^H≤Real.exp L) := by
  let d := min (c/2) (1/((H:ℝ)+1))
  have dp : 0<d := by dsimp [d]; positivity
  have dh : (H:ℝ)*d≤4 := by
    have small : d≤1/((H:ℝ)+1) := min_le_right ..
    have h := (le_div_iff₀ (by positivity)).mp small
    linarith
  obtain ⟨l,lp,menus⟩ := menu 128 (by norm_num) (i+1) d dp
  refine ⟨l,lp,?_⟩
  filter_upwards [menus,margin 128 l d A H lp dh,bottom c A cp,eventually_ge_atTop (1:ℝ)] with L menus margins base pos
  intro X hx slow
  obtain ⟨n,top,minimal,depth⟩ := top_index X c L hx slow
  obtain ⟨last,bound,ch⟩ := menus
  have length : (last:ℝ)≤c*L/2 :=
    (bound.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by linarith))).trans_eq (by ring)
  have fit : last≤n := by exact_mod_cast (show (last:ℝ)≤n by linarith [mul_pos cp (by linarith : 0<L)])
  cases ch with
  | @next _ k _ earlier stLast =>
    refine ⟨n,k,_,top,minimal,fit,earlier,⟨stLast⟩,?_,?_⟩
    · intro j jm
      exact base n j depth ((by exact_mod_cast jm : (j:ℝ)≤_).trans length)
    · intro j h st hm
      exact margins j h st ((by exact_mod_cast hm : (h:ℝ)≤_).trans bound)

#print axioms uniform
#print axioms margin
#print axioms bottom
#print axioms top_index
#print axioms cheap
#print axioms menu
#print axioms realize

end
end Erdos708.BandSchedule
