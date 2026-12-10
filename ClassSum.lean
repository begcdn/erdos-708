module

public import LowClassBound

@[expose] public section

namespace Erdos708.ClassSum
open Finset HalfSample RoughRows OversizedPartner SparsePairTransfer DenseVariance SmoothClassError
noncomputable section

def label (J : ℕ) (u : ℝ) := if 1≤u then J else ⌊J*u⌋₊

theorem label_spec (J : ℕ) (jp : 0<J) (u : ℝ) :
    label J u≤J ∧ (label J u=J ↔ 1≤u) := by
  by_cases h : 1≤u
  · simp [label,h]
  · have bound := (Nat.floor_lt' jp.ne').mpr (show J*u<(J:ℝ) by
      nlinarith only [mul_lt_mul_of_pos_left (lt_of_not_ge h) (by exact_mod_cast jp : (0:ℝ)<J)])
    simp [label,h,bound.le,bound.ne]

theorem width (J i : ℕ) (jp : 0<J) (im : i<J) (u ε : ℝ) (un : 0≤u)
    (which : label J u=i) (budget : 1≤J*ε) :
    let D := 1-(i:ℝ)/J
    1-D≤u ∧ u<1 ∧ u≤1-D+ε := by
  have jp' : 0<(J:ℝ) := by exact_mod_cast jp
  have lo : u<1 := lt_of_not_ge fun h => im.ne (which ▸ (label_spec J jp u).2.mpr h)
  simp [label,lo.not_ge] at which
  have left := Nat.floor_le (mul_nonneg jp'.le un)
  have right := Nat.lt_floor_add_one ((J:ℝ)*u)
  rw [which] at left right
  have lower := (div_le_iff₀ jp').mpr (by linarith only [left] : (i:ℝ)≤u*J)
  have upper : u≤(i:ℝ)/J+ε := by
    apply le_of_mul_le_mul_right _ jp'
    nlinarith only [right,budget,div_mul_cancel₀ (i:ℝ) jp'.ne']
  dsimp; exact ⟨by linarith,lo,by linarith⟩

/-- Aggregate per-class comparisons. The linear source error is charged
once across the partition. The absolute low-bin error is paid J times. -/
theorem collect (A : Finset ℕ) (X J : ℕ) (a b : ℕ → ℕ) (f g : ℕ → ℝ)
    (slope low high : ℝ) (jp : 0<J) (non : 0≤slope)
    (src : ∀ k ∈ A,a k≤J) (dst : ∀ k ∈ range X,b k≤J)
    (classes : ∀ i<J, (∑ k ∈ A.filter (fun k => a k=i),f k) ≤
      (∑ k ∈ range X,if b k=i then g k else 0)+slope*(A.filter (fun k => a k=i)).card+low)
    (last : (∑ k ∈ A.filter (fun k => a k=J),f k) ≤
      (∑ k ∈ range X,if b k=J then g k else 0)+high) :
    (∑ k ∈ A,f k)≤(∑ k ∈ range X,g k)+slope*A.card+J*low+high := by
  let part := fun (S : Finset ℕ) (h : ℕ → ℕ) i => S.filter (fun k => h k=i)
  have bounds (i) (im : i∈range (J+1)) :
      (∑ k ∈ part A a i,f k) ≤ (∑ k ∈ part (range X) b i,g k)+slope*(part A a i).card+
      (if i=J then high else low) := by
    change (∑ k ∈ A.filter _,_)≤(∑ k ∈ (range X).filter _,_)+_+_
    rw [sum_filter (s:=range X)]
    by_cases h : i=J
    · subst i; simp only [if_true]
      linarith only [last,mul_nonneg non (Nat.cast_nonneg (part A a J).card)]
    · rw [if_neg h]
      exact classes i (by have := mem_range.mp im; omega)
  have totals := sum_le_sum bounds
  have srcsum (w : ℕ → ℝ) : (∑ i ∈ range (J+1),∑ k ∈ part A a i,w k)=∑ k ∈ A,w k :=
    sum_fiberwise_of_maps_to (fun k km => mem_range.mpr (Nat.lt_succ_of_le (src k km))) _
  have tgtsum : (∑ i ∈ range (J+1),∑ k ∈ part (range X) b i,g k)=∑ k ∈ range X,g k :=
    sum_fiberwise_of_maps_to (fun k km => mem_range.mpr (Nat.lt_succ_of_le (dst k km))) _
  have count : (∑ i ∈ range (J+1),((part A a i).card:ℝ))=A.card := by simpa using srcsum (fun _ => 1)
  have fees : (∑ i ∈ range (J+1),if i=J then high else low) = J*low+high := by
    rw [sum_range_succ]
    simp only [if_pos rfl]
    congr 1
    exact (sum_congr rfl fun i im => if_neg (mem_range.mp im).ne).trans (by simp)
  rw [srcsum,sum_add_distrib,sum_add_distrib,tgtsum,←mul_sum,count,fees] at totals
  linarith only [totals]

/-- The full high and low comparisons on the same two prime pools. -/
theorem compare (U P Q A : Finset ℕ) (z : ℕ → ℝ) (s X Y Z N J : ℕ) (L ε η m T H : ℝ)
    (pz : P⊆U) (qz : Q⊆U) (pp : ∀ p ∈ P,Nat.Prime p ∧ p≤Y)
    (qp : ∀ p ∈ Q,Nat.Prime p ∧ p∉P ∧ Z<p ∧ p≤X) (hz : ∀ p ∈ U,0≤z p ∧ z p≤1)
    (large : 100≤L) (hy : 2≤Y) (zl : 64≤Z) (ep : 0<ε) (et : 0<η) (small : η≤1/8)
    (hJ : 0<J) (budget : 4≤J*ε) (mp : 0<m) (big : 8≤T)
    (enough : 16≤ε*η*T^2) (room : m*T^(12*J+40)≤X)
    (gap : 2048*L*Real.log Y≤(1/T^4)*Real.log Z)
    (err : Real.exp (-4*L)≤η*(1/T^4)) (endp : 2/(Z:ℝ)≤η*(1/T^4))
    (cost : Real.exp (32*(N+reciprocal Q+1))≤T)
    (choose : ((2*N).choose N:ℝ)≤T) (cof : Real.exp (2*reciprocal Q)≤T)
    (sat : ((saturated U z s X).card:ℝ)≤m*T) (satPrice : (∑ k ∈ saturated U z s X,price U z (s+k+1))≤m*T)
    (xr : 100*L*Real.log Y≤Real.log X) (hH : 1≤H) (xp : 0<X)
    (inside : A⊆range X) (deg : ∀ k ∈ A,(hits Q (k+1)).card≤N)
    (cap : ∀ k ∈ A,distinct Q z (k+1)≤4) :
    let errRows := 2*Real.exp (-4*L)*X*reciprocal Q+5*((X:ℝ)/Z)
    let errLow := 32*m/T^2+4*(J*m/T^3)+4*(m/T^17)+errRows
    let errHigh := 2*Real.exp (-4*L)*X*(H-1)+4*X*Real.exp (2*mean P z-H/4)+errRows
    (∑ k ∈ A,hinge 2 (price P z (k+1)+price Q z (k+1))) ≤
      (∑ k ∈ range X,hinge 1 (price P z (s+k+1)+price Q z (s+k+1)))+
      (5*ε+32*η)*A.card+J*errLow+errHigh := by
  classical
  intro errRows errLow errHigh
  let u := price P z
  let a := fun k => label J (u (k+1))
  let b := fun k => label J (u (s+k+1))
  have un (n) : 0≤u n := sum_nonneg fun p pm => mul_nonneg (hz p (pz pm)).1 (Nat.cast_nonneg _)
  have zp : 0<Z := by omega
  have long : 100*L*Real.log Y≤Real.log Z := by
    have d1 : 1/T^4≤1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ (by linarith : 1≤T) (n:=4))
    have zl' : 0≤Real.log Z := Real.log_nonneg (by exact_mod_cast (by omega : 1≤Z))
    have yl : 0≤Real.log Y := Real.log_nonneg (by exact_mod_cast (by omega : 1≤Y))
    nlinarith only [gap,mul_le_mul_of_nonneg_right d1 zl',mul_nonneg (by linarith : 0≤L) yl]
  apply collect A X J a b _ _ _ errLow errHigh hJ (by positivity)
    (fun _ _ => (label_spec J hJ _).1) (fun _ _ => (label_spec J hJ _).1)
  · intro i im
    let D := 1-(i:ℝ)/J
    let B : Set (Nat.factoredNumbers P) := {x | label J (u x.val)=i}
    have cls (n) : part P n∈B ↔ label J (u n)=i := by
      change label J (price P z (part P n).val)=i ↔ _; rw [ClassWitness.price_part]
    have hd : 0≤D := sub_nonneg.mpr ((div_le_one (by exact_mod_cast hJ)).mpr (by exact_mod_cast im.le))
    let Ai := A.filter (fun k => a k=i)
    have sub : Ai⊆A := filter_subset ..
    have est := LowClassBound.compare U P Q Ai z s X Y Z N J D L ε η m T pz qz pp qp hz large hy zl ep et small
      hd (by dsimp [D]; linarith [show (0:ℝ)≤(i:ℝ)/J by positivity]) hJ budget mp big enough room gap err endp cost choose cof sat satPrice B
      (fun x xm => width J i hJ im _ ε (un _) xm (by linarith)) (sub.trans inside)
      (fun k km => (cls _).mpr (mem_filter.mp km).2) (fun k km => deg k (sub km)) (fun k km => cap k (sub km))
    simp only [cls] at est
    dsimp only [errLow,errRows]
    change (∑ k ∈ Ai,_) ≤ (∑ k ∈ range X,if label J (u (s+k+1))=i then _ else 0)+_+_
    linarith only [est]
  · let Ai := A.filter (fun k => a k=J)
    have sub : Ai⊆A := filter_subset ..
    have est := HighSmooth.high_class P Q Ai z s X Y Z L H large hy xp zp pp qp
      (fun p pm => hz p (pz pm)) (fun p pm => hz p (qz pm)) xr long hH (sub.trans inside)
      (fun k km => (label_spec J hJ _).2.mp (mem_filter.mp km).2)
    change (∑ k ∈ Ai,_)≤(∑ k ∈ range X,if label J (u (s+k+1))=J then _ else 0)+_
    simp only [(label_spec J hJ _).2]
    dsimp only [u,errHigh,errRows]
    linarith only [est]

#print axioms compare
#print axioms collect
#print axioms width
end
end Erdos708.ClassSum
