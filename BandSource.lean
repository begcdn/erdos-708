module

public import BandCosts
public import SparsePriceMoment
public import RareClass

@[expose] public section

namespace Erdos708.BandSource
open Finset SparsePairTransfer ClassWitness ControllingPair OversizedPartner
open SparsePriceMoment DenseVariance
noncomputable section

/-- Bound the full rough source price below the last candidate band. This
includes repeated prime powers and inputs excluded by either cutoff. -/
theorem rough_total (Q A : Finset ℕ) (z : ℕ → ℝ) (X Z N J : ℕ) (ε r c W Y : ℝ)
    (inside : A⊆range X) (zp : 0<Z) (qp : ∀ p ∈ Q, Nat.Prime p ∧ Z<p ∧ p≤X)
    (hz : ∀ p ∈ Q, 0≤z p ∧ z p≤1)
    (hJ : 0<J) (ep : 0≤ε) (small : ε≤1) (budget : 5≤J*ε)
    (cp : 0≤c) (wp : 1≤W) (degree : W*Real.exp (c*reciprocal Q) ≤ (1+c)^N)
    (yp : 1≤Y) (short : Y≤Z) (exc : ((exceptions (familySet Q z 1 X N) X J r).card:ℝ)≤X/Y)
    (finish : reciprocal (familySet Q z 1 X N)<r^J) :
    (∑ k ∈ A, price Q z (k+1)) ≤ (3+ε)*A.card +
      4*(X/W)*(2*mean Q z+Real.log W+1) +
      4*(X/Y)*(2*mean Q z+Real.log Y+1) +
      4*(X/Y)*(2*mean Q z+Real.log Y+1) := by
  classical
  let V := fun k => price Q z (k+1)
  let E := exceptions (familySet Q z 1 X N) X J r
  let G := (range X).filter (fun k => N<(Q ∩ (k+1).primeFactors).card)
  let R := (range X).filter (fun k => ∃ p ∈ Q, 2≤(k+1).factorization p)
  have nn (k) : 0≤V k := sum_nonneg fun p pm => mul_nonneg (hz p pm).1 (Nat.cast_nonneg _)
  let charge := fun (T : Finset ℕ) k => if k∈T then V k else 0
  have ch (T : Finset ℕ) (k) : 0≤charge T k := by dsimp [charge]; split <;> simp [nn]
  have point (k) (km : k∈A) : V k ≤ 3+ε+charge G k+charge E k+charge R k := by
    by_cases g : k∈G
    · have a := ch E k; have b := ch R k
      rw [show charge G k=V k by simp [charge,g]]; linarith
    by_cases e : k∈E
    · have a := ch G k; have b := ch R k
      rw [show charge E k=V k by simp [charge,e]]; linarith
    by_cases rep : k∈R
    · have a := ch G k; have b := ch E k
      rw [show charge R k=V k by simp [charge,rep]]; linarith
    have deg : (Q ∩ (k+1).primeFactors).card≤N := le_of_not_gt (fun h => g (mem_filter.mpr ⟨inside km,h⟩))
    have low := source_price Q z ε r X k N J (mem_range.mp (inside km)) hJ ep small budget
      (fun p pm => (hz p pm).1) (fun p pm => (hz p pm).2) deg finish e
    have eqn : V k = ∑ p ∈ Q ∩ (k+1).primeFactors, z p := by
      unfold V price
      rw [←filter_mem_eq_inter,sum_filter]
      apply sum_congr rfl
      intro p pm
      have le : (k+1).factorization p≤1 := by
        by_contra! h; exact rep (mem_filter.mpr ⟨inside km,p,pm,h⟩)
      split_ifs with pf
      · have one := ((qp p pm).1.dvd_iff_one_le_factorization (by omega : k+1≠0)).mp (Nat.mem_primeFactors.mp pf).2.1
        simp [le_antisymm le one]
      · have no : (k+1).factorization p=0 := Finsupp.notMem_support_iff.mp pf
        simp [no]
    simpa [charge,g,e,rep,eqn] using low
  have collect (T : Finset ℕ) (upper : ℝ) (b : ∑ k ∈ range X ∩ T, V k≤upper) :
      ∑ k ∈ A, charge T k ≤ upper := by
    apply le_trans _ b
    rw [←filter_mem_eq_inter,sum_filter]
    exact sum_le_sum_of_subset_of_nonneg inside (fun k _ _ => ch T k)
  have gsum := pool_degree_price Q Q z X N c W (fun p pm => (qp p pm).1) hz
    (fun p pm => (qp p pm).1) cp wp degree
  have inc : R ⊆ ComplexityTail.squareHits X Z := by
    intro k km
    obtain ⟨idx,p,pm,dbl⟩ := mem_filter.mp km
    obtain ⟨prime,low,hi⟩ := qp p pm
    have key : p-1+1=p := by omega
    refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨idx,?_⟩⟩
    rw [key]
    exact (prime.pow_dvd_iff_le_factorization (by omega)).mpr dbl
  have cardR := (by exact_mod_cast card_le_card inc : (R.card:ℝ) ≤ (ComplexityTail.squareHits X Z).card).trans
    ((ComplexityTail.square_tail X Z zp).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) short))
  have rsum := price_of_card_bound Q R z X Y yp (fun p pm => (qp p pm).1) hz (filter_subset ..) cardR
  have esum := price_of_card_bound Q (range X ∩ E) z X Y yp (fun p pm => (qp p pm).1) hz inter_subset_left
    ((by exact_mod_cast card_le_card (inter_subset_right (s₁:=range X) (s₂:=E)) : _ ≤ (E.card:ℝ)).trans exc)
  have g' := (collect G (∑ k ∈ G,V k) (by rw [inter_eq_right.mpr (filter_subset ..)])).trans gsum
  have r' := (collect R (∑ k ∈ R,V k) (by rw [inter_eq_right.mpr (filter_subset ..)])).trans rsum
  have e' := collect E _ esum
  have sum := sum_le_sum point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  change ∑ k ∈ A,V k ≤ _
  linarith only [sum,g',r',e']

def above (U : Finset ℕ) (n k : ℕ) := U.filter fun p => BandSchedule.cutoff (n-k)<p

theorem cheap_band (U A : Finset ℕ) (z : ℕ → ℝ) (n j k : ℕ) (L l fee : ℝ)
    (chain : BandSchedule.Chain 128 L l j k) (pos : 0<j)
    (top : ∀ p ∈ U, p≤BandSchedule.cutoff n)
    (total : ∑ t ∈ A, price (above U n k) z (t+1) ≤ j*fee) :
    ∃ a b : ℕ, b≤k ∧ Nonempty (BandSchedule.Step 128 L l a b) ∧
      (∑ t ∈ A, price (above U n b \ above U n a) z (t+1)) ≤ fee := by
  let f := fun k => ∑ t ∈ A, price (above U n k) z (t+1)
  have em : above U n 0=∅ := eq_empty_iff_forall_notMem.mpr fun p pm =>
    (mem_filter.mp pm).2.not_ge (by simpa using top p (mem_filter.mp pm).1)
  have zero : f 0=0 := by simp [f,em,price]
  obtain ⟨a,b,le,step,diff⟩ := BandSchedule.cheap chain pos f fee (by simpa [zero,f] using total)
  refine ⟨a,b,le,step,?_⟩
  obtain ⟨st⟩ := step
  have sub : above U n a ⊆ above U n b := by
    intro p pm
    obtain ⟨inU,gt⟩ := mem_filter.mp pm
    apply mem_filter.mpr ⟨inU,lt_of_le_of_lt ?_ gt⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left st.step.le n))
  have eqn (t : ℕ) := sum_sdiff (f:=fun p => z p*((t+1).factorization p)) sub
  have summed := sum_congr (s₁:=A) rfl (fun t _ => eqn t)
  rw [sum_add_distrib] at summed
  change (∑ t ∈ A,price _ z (t+1))+f a=f b at summed
  linarith only [diff,summed]

/-- At the lower endpoint of the menu the regular-source bound applies
without conditioning on any smooth event. -/
theorem terminal (U Q A : Finset ℕ) (z : ℕ → ℝ) (X Z N J s : ℕ) (L m T ε c Y : ℝ)
    (large : 8≤T) (mp : 0<m) (inside : A⊆range X) (zp : 0<Z) (sub : Q⊆U)
    (qp : ∀ p ∈ Q, Nat.Prime p ∧ Z<p ∧ p≤X) (hz : ∀ p ∈ U, 0≤z p ∧ z p≤1)
    (hJ : 0<J) (ep : 0≤ε) (small : ε≤1) (budget : 5≤J*ε)
    (rank : Real.exp (32*(N+reciprocal Q+1))≤T) (choose : ((2*N).choose N:ℝ)≤T)
    (sat : ((saturated U z s X).card:ℝ)≤m*T) (room : m*T^(12*J+40)≤X)
    (cp : 0≤c) (yp : 1≤Y) (short : Y≤Z) (wy : Y≤Real.exp (3*L))
    (degree : Real.exp (3*L)*Real.exp (c*reciprocal Q)≤(1+c)^N)
    (cardRoom : J*m/T^3 ≤ X/Y)
    (negligible : 12*(X/Y)*(2*mean Q z+Real.log Y+1)≤m) :
    (∑ k ∈ A,price Q z (k+1)) ≤ (3+ε)*A.card+m := by
  let F := familySet Q z 1 X N
  have raw := RareClass.unconditional U Q z z s X N sub (fun p pm => (qp p pm).1) (fun p pm => (hz p pm).1)
    (fun _ _ => le_rfl)
  have mn : 0≤reciprocal Q := sum_nonneg fun _ _ => by positivity
  have fh : 0≤(X:ℝ)*reciprocal F := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
  have rp : Real.exp (16*(N+reciprocal Q+1))≤T :=
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])).trans rank
  have costs := BandCosts.frequent Q z 1 T 1 m _ X N J large mp
    (by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ (by linarith : 1≤T) (n:=4)))
    sat (by
      have h := raw.trans (mul_le_mul_of_nonneg_left rp (Nat.cast_nonneg _))
      change ((X:ℝ)/4)*reciprocal F ≤ _ at h
      linarith only [h,fh]) choose room
  have sum := rough_total Q A z X Z N J ε (1/T^12) c Y Y inside zp qp (fun p pm => hz p (sub pm))
    hJ ep small budget cp yp ((mul_le_mul_of_nonneg_right wy (Real.exp_pos _).le).trans degree) yp short
    (costs.2.2.2.trans cardRoom) costs.2.1
  linarith only [sum,negligible]

theorem terminal_scale (X Z J : ℕ) (m L T M : ℝ) (mp : 0<m) (lp : 1≤L)
    (size : m*Real.exp L=X) (big : 60*L≤T) (upper : T≤Real.exp L)
    (lower : 2*L≤Real.log Z) (zp : 0<Z) (mean : M≤L) (depth : (J:ℝ)≤T^2) :
    let Y := Real.exp L*T
    1≤Y ∧ Y≤Z ∧ Y≤Real.exp (3*L) ∧ (J:ℝ)*m/T^3≤X/Y ∧
      12*(X/Y)*(2*M+Real.log Y+1)≤m := by
  intro Y
  have tp : 0<T := by linarith
  have t1 : 1≤T := by linarith
  have ex := Real.exp_pos L
  have ex1 : 1≤Real.exp L := Real.one_le_exp (by linarith)
  have hat : 1≤Y := by simpa only [one_mul] using mul_le_mul ex1 t1 (by norm_num : (0:ℝ)≤1) ex.le
  have yy : Y≤Real.exp (2*L) := by
    rw [two_mul,Real.exp_add]; exact mul_le_mul_of_nonneg_left upper ex.le
  have zbig := Real.exp_le_exp.mpr lower
  rw [Real.exp_log (by exact_mod_cast zp : 0<(Z:ℝ))] at zbig
  have idn : (X:ℝ)/Y=m/T := by rw [←size]; dsimp [Y]; field_simp
  have logy := Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hat) yy
  rw [Real.log_exp] at logy
  refine ⟨hat,yy.trans zbig,yy.trans (Real.exp_le_exp.mpr (by linarith)),?_,?_⟩
  · rw [idn]; field_simp [tp.ne']; linarith only [depth]
  · rw [idn]
    field_simp [tp.ne']
    linarith only [mean,logy,big,lp]

/-- Uniformly in the source labels, capped weights, and target shift,
select an actual cheap band with the required rank, tail and gap parameters. -/
theorem choose (J : ℕ) (c ε C A₀ : ℝ) (cp : 0<c) (ep : 0<ε) (small : ε≤1)
    (hJ : 0<J) (budget : 5≤J*ε) (cn : 0≤C) (an : 0≤A₀) :
    ∃ l : ℝ, 0<l ∧ ∀ᶠ L : ℝ in Filter.atTop, ∀ (X s : ℕ) (U A : Finset ℕ) (z : ℕ → ℝ),
      2≤X → c*L≤Real.log (Real.log X) → A.Nonempty → A⊆range X → (A.card:ℝ)*Real.exp L=X →
      (∀ p ∈ U, Nat.Prime p ∧ p≤X) → (∀ p ∈ U, 0≤z p ∧ z p≤1) →
      ((saturated U z s X).card:ℝ)≤(C*L)*A.card →
      ∃ n a b : ℕ, X≤BandSchedule.cutoff n ∧ (∀ j<n, BandSchedule.cutoff j<X) ∧ b≤n ∧
        ∃ st : BandSchedule.Step 128 L l a b,
        (∑ t ∈ A,price (above U n b \ above U n a) z (t+1))≤ε*A.card ∧
        A₀*L≤Real.log (BandSchedule.cutoff (n-b)) ∧
        A₀*L≤Real.exp (st.a*L/4) ∧ (Real.exp (st.a*L/4))^(12*J+40)≤Real.exp L := by
  let D := 64+(J:ℝ)+C+A₀
  obtain ⟨l,lp,menu⟩ := BandSchedule.uniform J (12*J+40) c D cp
  refine ⟨l,lp,?_⟩
  filter_upwards [menu,Filter.eventually_ge_atTop (1:ℝ)] with L menu l1
  intro X s U A z hx slow ne inside size up hz sat
  obtain ⟨n,k,last,top,minimal,fits,ch,⟨st⟩,bottom,margin⟩ := menu X hx slow
  let Q := above U n k
  let Z := BandSchedule.cutoff (n-k)
  let T := Real.exp (st.a*L/4)
  have mem (p) (pm : p∈Q) := (mem_filter.mp pm).1
  have pool (p) (pm : p∈Q) : Nat.Prime p ∧ Z<p ∧ p≤X :=
    ⟨(up p (mem p pm)).1,(mem_filter.mp pm).2,(up p (mem p pm)).2⟩
  obtain ⟨_,_,_,cost,degree,_⟩ := BandSchedule.realize 128 L l n k last X st fits Q top pool (by norm_num)
  obtain ⟨tl,th⟩ := margin k last st le_rfl
  change D*L≤T at tl
  change T^(12*J+40)≤Real.exp L at th
  have tp : 0<T := Real.exp_pos _
  have nd := Nat.cast_nonneg (α:=ℝ) J
  have sixty : 60*L≤T := (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith : 60≤D) (by linarith)).trans tl
  have t1 : 1≤T := by linarith
  have upper : T≤Real.exp L := by
    apply le_trans _ th
    simpa only [pow_one] using (pow_le_pow_right₀ t1 (by omega : 1≤12*J+40))
  have zpos : 0<Z := by dsimp [Z,BandSchedule.cutoff]; positivity
  have zmin := bottom k st.step.le
  have zlo : 2*L≤Real.log Z := (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith : 2≤D) (by linarith)).trans zmin
  have mt : 0<(A.card:ℝ) := by exact_mod_cast ne.card_pos
  have tst : (J:ℝ)≤T := by
    apply le_trans _ tl
    have dp : 0≤D := by dsimp [D]; positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 dp,show (J:ℝ)≤D by dsimp [D]; linarith]
  have maxC : C*L≤T := by
    apply le_trans _ tl
    have dp : 0≤D := by dsimp [D]; positivity
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by linarith)
  have factors := BandCosts.rank_factors st.degree (reciprocal Q) st.a L
    (sum_nonneg fun _ _ => by positivity) cost
  have gap : st.a*L/4≤L := Real.exp_le_exp.mp upper
  have mu : mean Q z≤reciprocal Q := by
    apply sum_le_sum
    intro p pm
    simpa using mul_le_mul_of_nonneg_right (hz p (mem p pm)).2 (by positivity : 0≤(1/(p:ℝ)))
  have mp : mean Q z≤L := by linarith [Nat.cast_nonneg (α:=ℝ) st.degree]
  obtain ⟨yp,short,wy,cardR,loss⟩ := terminal_scale X Z J _ L T _ mt l1 size sixty upper zlo zpos mp
    (tst.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr t1) tp.le]))
  have price_bound := terminal U Q A z X Z st.degree J s L _ T ε st.tilt _ (by linarith) mt inside
    zpos (fun _ pm => (mem_filter.mp pm).1) pool hz hJ ep.le small budget factors.1 factors.2.1
    (sat.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right maxC mt.le)) (size ▸ mul_le_mul_of_nonneg_left th mt.le)
    st.tilt_nonneg yp short wy degree cardR loss
  have jc : (3+ε)*A.card+A.card ≤ J*(ε*A.card) := by
    nlinarith only [mul_le_mul_of_nonneg_right small mt.le,mul_le_mul_of_nonneg_right budget mt.le]
  obtain ⟨a,b,bk,⟨data⟩,cheap⟩ := cheap_band U A z n J k L l (ε*A.card) ch hJ
    (fun p pm => (up p pm).2.trans top) (price_bound.trans jc)
  have endFit := bk.trans st.step.le
  have budget' := margin a b data endFit
  have need : A₀*L≤D*L := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by linarith)
  exact ⟨n,a,b,top,minimal,endFit.trans fits,data,cheap,need.trans (bottom b endFit),need.trans budget'.1,budget'.2⟩

#print axioms choose
#print axioms terminal_scale
#print axioms terminal
#print axioms cheap_band
#print axioms rough_total
end
end Erdos708.BandSource
