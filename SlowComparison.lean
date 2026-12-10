module

public import SlowParameters

@[expose] public section

namespace Erdos708.SlowComparison
open Finset Filter OversizedPartner HalfSample SparsePairTransfer DenseVariance RoughRows BandSchedule
noncomputable section

/-- Uniform sparse comparison when log log X is bounded below by c log(X/m).
Prices satisfying the saturation and mean budget are those still requiring work. -/
theorem hinge (c ε : ℝ) (cp : 0<c) (ep : 0<ε) (small : ε≤1/8) :
    ∀ᶠ L : ℝ in atTop, ∀ (X s : ℕ) (U A : Finset ℕ) (z : ℕ → ℝ),
      2≤X → c*L≤Real.log (Real.log X) → A.Nonempty → A⊆range X → (A.card:ℝ)*Real.exp L=X →
      (∀ p ∈ U,Nat.Prime p ∧ p≤X) → (∀ p ∈ U,0≤z p ∧ z p≤1) → mean U z≤10 →
      ((saturated U z s X).card:ℝ)≤84*L*A.card →
      (∑ k ∈ saturated U z s X,price U z (s+k+1))≤84*L*A.card →
      (∑ k ∈ A,HalfSample.hinge 2 (price U z (k+1))) ≤
        (∑ k ∈ range X,HalfSample.hinge 1 (price U z (s+k+1)))+39*ε*A.card := by
  let J := ⌈5/ε⌉₊
  have jpos : 0<J := Nat.ceil_pos.mpr (by positivity)
  have budget := (div_le_iff₀ ep).mp (Nat.le_ceil (5/ε))
  change 5≤J*ε at budget
  let K := (1000+100*(J:ℝ)+8*(J:ℝ)^2)/ε
  have kp : 0<K := by dsimp [K]; positivity
  have kid : K*ε=1000+100*(J:ℝ)+8*(J:ℝ)^2 := div_mul_cancel₀ _ ep.ne'
  have jn := Nat.cast_nonneg (α:=ℝ) J
  have sqj := sq_nonneg (J:ℝ)
  have kbig : 84≤K := by nlinarith only [kid,jn,sqj,mul_le_mul_of_nonneg_left (by linarith : ε≤1) kp.le]
  obtain ⟨l,_,choice⟩ := BandSource.choose J c ε 84 K cp ep (by linarith) jpos budget (by norm_num) kp.le
  filter_upwards [choice,eventually_ge_atTop (100:ℝ)] with L choice large
  intro X s U A z hx slow ne inside size up hz mu sat sp
  obtain ⟨n,a,b,top,minimal,fit,st,cheap,depth,margin,lim⟩ := choice X s U A z hx slow ne inside size up hz sat
  let Y := cutoff (n-b)
  let Z := cutoff (n-a)
  let Q := BandSource.above U n a
  let B := BandSource.above U n b
  let P := U \ B
  let T := Real.exp (st.a*L/4)
  let m : ℝ := A.card
  have mp : 0<m := by dsimp [m]; exact_mod_cast ne.card_pos
  have lp : 0<L := by linarith
  have xp : 0<X := by omega
  have qs : Q⊆U := filter_subset ..
  have bs : B⊆U := filter_subset ..
  have ps : P⊆U := sdiff_subset
  have pool (p) (pm : p∈Q) : Nat.Prime p ∧ Z<p ∧ p≤X :=
    ⟨(up p (qs pm)).1,(mem_filter.mp pm).2,(up p (qs pm)).2⟩
  obtain ⟨hy,yz,_,cost,degree,gap⟩ := realize 128 L l n a b X st fit Q top pool (by norm_num)
  change 2≤Y at hy
  change Y<Z at yz
  change K*L≤T at margin
  change T^(12*J+40)≤Real.exp L at lim
  have qb : Q⊆B := fun p pm => mem_filter.mpr ⟨qs pm,yz.trans (pool p pm).2.1⟩
  have pp (p) (pm : p∈P) : Nat.Prime p ∧ p≤Y :=
    ⟨(up p (ps pm)).1,le_of_not_gt fun h => (mem_sdiff.mp pm).2 (mem_filter.mpr ⟨ps pm,h⟩)⟩
  have qp (p) (pm : p∈Q) : Nat.Prime p ∧ p∉P ∧ Z<p ∧ p≤X :=
    ⟨(pool p pm).1,fun h => (mem_sdiff.mp h).2 (qb pm),(pool p pm).2⟩
  have mt := (mul_le_mul_of_nonneg_right kbig lp.le).trans margin
  have big : 8≤T := by linarith
  have tp : 0<T := by linarith
  have t1 : 1≤T := by linarith
  have tpow (h : ℕ) (le : h≤12*J+40) := (pow_le_pow_right₀ t1 le).trans lim
  have upper : T≤Real.exp L := by simpa using tpow 1 (by omega)
  have enough : 4≤ε*T := by
    nlinarith only [mul_le_mul_of_nonneg_left margin ep.le,congrArg (fun x : ℝ => x*L) kid,
      mul_nonneg jn lp.le,mul_nonneg sqj lp.le,large]
  have fee : 16≤ε*ε*T^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤4) enough]
  have xpZ : 0<Z := by omega
  have zlog := depth.trans (Real.log_le_log (by exact_mod_cast (show 0<Y by omega)) (by exact_mod_cast yz.le : (Y:ℝ)≤Z))
  have zroom : 2*L≤Real.log Z := (mul_le_mul_of_nonneg_right (by linarith : 2≤K) lp.le).trans zlog
  have zl : 64≤Z := by
    have h := Real.log_le_sub_one_of_pos (by exact_mod_cast xpZ : 0<(Z:ℝ))
    exact_mod_cast (show (64:ℝ)≤Z by linarith)
  have factors := BandCosts.rank_factors st.degree (reciprocal Q) st.a L
    (sum_nonneg fun _ _ => by positivity) cost
  have gap' : 2048*L*Real.log Y≤(1/T^4)*Real.log Z := by
    have eqn : 1/T^4=Real.exp (-st.a*L) := by
      dsimp [T]; rw [←Real.exp_nat_mul,one_div,←Real.exp_neg]; congr 1 <;> ring
    rwa [eqn]
  have xroom := SlowParameters.block_room n a b X L l st fit minimal lp.le
  obtain ⟨accuracy,endpoint⟩ := SlowParameters.profile_accuracy L T ε Z (by linarith) t1 enough
    (tpow 8 (by omega)) (by exact_mod_cast xpZ) zroom
  have bound : m*T^(12*J+40)≤X := size ▸ mul_le_mul_of_nonneg_left lim mp.le
  have satBound := sat.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right mt mp.le)
  have priceBound := sp.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right mt mp.le)
  let Y₀ := Real.exp L*T
  have depthJ : (J:ℝ)≤T^2 := by
    have KJ : (J:ℝ)≤K := by nlinarith only [kid,jn,sqj,mul_le_mul_of_nonneg_left (by linarith : ε≤1) kp.le]
    nlinarith only [KJ,margin,mul_le_mul_of_nonneg_left (by linarith : 1≤L) kp.le,
      mul_nonneg (sub_nonneg.mpr t1) tp.le]
  obtain ⟨yp,short,wy,cardRoom,_⟩ := BandSource.terminal_scale X Z J m L T (mean U z) mp (by linarith)
    size (by linarith) upper zroom xpZ (by linarith) depthJ
  obtain ⟨G,gs,regular,loss⟩ := RegularInputs.clean U Q A z s X st.degree J m T ε st.tilt Y₀ inside qs
    (fun p pm => (up p pm).1) hz jpos ep.le (by linarith) budget big mp bound factors.1 factors.2.1
    satBound yp st.tilt_nonneg ((mul_le_mul_of_nonneg_right wy (Real.exp_pos _).le).trans degree) cardRoom
  have charged := ClassSum.compare U P Q G z s X Y Z st.degree J  L ε ε m T (100*L) ps qs pp qp hz large hy zl
    ep ep small jpos (by linarith) mp big fee bound gap' accuracy endpoint factors.1 factors.2.1 factors.2.2 satBound
    priceBound xroom (by linarith) xp (gs.trans inside) (fun k km => (regular k km).1) (fun k km => (regular k km).2)
  let row := 2*Real.exp (-4*L)*X*reciprocal Q+5*((X:ℝ)/Z)
  let low := 32*m/T^2+4*(J*m/T^3)+4*(m/T^17)+row
  let high := 2*Real.exp (-4*L)*X*(100*L-1)+4*X*Real.exp (2*mean P z-100*L/4)+row
  have muP : mean P z≤mean U z := sum_le_sum_of_subset_of_nonneg ps fun p pm _ => mul_nonneg (hz p pm).1 (by positivity)
  have gapScale : st.a*L/4≤L := Real.exp_le_exp.mp upper
  have sm : reciprocal Q≤L := by linarith [Nat.cast_nonneg (α:=ℝ) st.degree]
  have stat : (400+50*(J:ℝ)+4*(J:ℝ)^2)*L≤ε*T := by
    nlinarith only [mul_le_mul_of_nonneg_left margin ep.le,congrArg (fun x : ℝ => x*L) kid,
      mul_nonneg jn lp.le,mul_nonneg sqj lp.le,lp.le]
  have num := SlowParameters.numerical X Z J L T ε m (reciprocal Q) (mean U z) (by linarith)
    mp ep size t1 upper xpZ zroom sm mu stat
  have hle : high≤2*Real.exp (-4*L)*X*(100*L-1)+4*X*Real.exp (2*mean U z-100*L/4)+row := by
    dsimp [high]; gcongr
  let lossVal := 8*(X/Y₀)*(2*mean U z+Real.log Y₀+1)
  change _+_+lossVal≤ε*m at num
  have total := RegularInputs.lift U B Q A G z s X _ lossVal ((5*ε+32*ε)*G.card+J*low+high)
    bs qb gs (fun p pm => (hz p pm).1) cheap loss (by simpa only [low,high,row,P,add_assoc] using charged)
  have gcard : (G.card:ℝ)≤m := by dsimp [m]; exact_mod_cast card_le_card gs
  change _ ≤ _+39*ε*m
  dsimp only [low,row] at total num hle
  nlinarith only [total,hle,num,mul_le_mul_of_nonneg_left gcard ep.le]

#print axioms hinge
end
end Erdos708.SlowComparison
