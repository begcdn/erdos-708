module

public import BinResidual

@[expose] public section

namespace Erdos708.RegularInputs
open Finset RoughRows ControllingPair ClassWitness OversizedPartner SparsePairTransfer DenseVariance
noncomputable section

/-- Remove the high-degree and unconditional witness exceptions once for
all bins. Their cost includes the full source price on all primes. -/
theorem clean (U Q A : Finset ℕ) (z : ℕ → ℝ) (s X N J : ℕ) (m T ε c Y : ℝ)
    (inside : A⊆range X) (sub : Q⊆U) (up : ∀ p ∈ U,Nat.Prime p)
    (hz : ∀ p ∈ U,0≤z p ∧ z p≤1) (hJ : 0<J) (ep : 0≤ε) (small : ε≤1) (budget : 5≤J*ε)
    (big : 8≤T) (mp : 0<m) (room : m*T^(12*J+40)≤X)
    (rank : Real.exp (32*(N+reciprocal Q+1))≤T) (choose : ((2*N).choose N:ℝ)≤T)
    (sat : ((saturated U z s X).card:ℝ)≤m*T) (yp : 1≤Y) (cp : 0≤c)
    (degree : Y*Real.exp (c*reciprocal Q)≤(1+c)^N) (count : J*m/T^3≤X/Y) :
    ∃ G⊆A,(∀ k ∈ G,(hits Q (k+1)).card≤N ∧ distinct Q z (k+1)≤4) ∧
      (∑ k ∈ A \ G,price U z (k+1))≤8*(X/Y)*(2*mean U z+Real.log Y+1) := by
  classical
  let E := exceptions (familySet Q z 1 X N) X J (1/T^12)
  let B := (range X).filter fun k => N<(Q ∩ (k+1).primeFactors).card
  let G := A.filter fun k => k∉B ∧ k∉E
  have qprime (p) (pm : p∈Q) := up p (sub pm)
  have raw := RareClass.unconditional U Q z z s X N sub qprime (fun p pm => (hz p pm).1) (fun _ _ => le_rfl)
  have mn : 0≤reciprocal Q := sum_nonneg (fun _ _ => by positivity)
  have rank' : Real.exp (16*(N+reciprocal Q+1))≤T := (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])).trans rank
  have Fp : 0≤(X:ℝ)*reciprocal (familySet Q z 1 X N) := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
  have costs := BandCosts.frequent Q z 1 T 1 m _ X N J big mp
    (by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ (by linarith : 1≤T) (n:=4)))
    sat (by
      have h := raw.trans (mul_le_mul_of_nonneg_left rank' (Nat.cast_nonneg _))
      linarith only [h,Fp]) choose room
  have gs : G⊆A := filter_subset ..
  refine ⟨G,gs,?_,?_⟩
  · intro k km
    have idx := inside (gs km)
    obtain ⟨_,notB,notE⟩ := mem_filter.mp km
    have dg : (Q ∩ (k+1).primeFactors).card≤N :=
      le_of_not_gt fun h => notB (mem_filter.mpr ⟨idx,h⟩)
    have eqn : hits Q (k+1)=Q ∩ (k+1).primeFactors := by
      ext p
      simp only [hits,mem_filter,mem_inter]
      exact ⟨fun h => ⟨h.1,Nat.mem_primeFactors.mpr ⟨qprime p h.1,h.2,by omega⟩⟩,
        fun h => ⟨h.1,(Nat.mem_primeFactors.mp h.2).2.1⟩⟩
    have bd := source_price Q z ε (1/T^12) X k N J (mem_range.mp idx) hJ ep small budget
      (fun p pm => (hz p (sub pm)).1) (fun p pm => (hz p (sub pm)).2) dg costs.2.1 notE
    unfold distinct; rw [eqn]
    exact ⟨dg,by linarith⟩
  · let V := fun k => price U z (k+1)
    have nn (k) : 0≤V k := sum_nonneg fun p pm => mul_nonneg (hz p pm).1 (Nat.cast_nonneg _)
    let loss := 4*(X/Y)*(2*mean U z+Real.log Y+1)
    have bsum : ∑ k ∈ B,V k≤loss := SparsePriceMoment.pool_degree_price U Q z X N c Y up hz qprime cp yp degree
    have esum : ∑ k ∈ range X ∩ E,V k≤loss := SparsePriceMoment.price_of_card_bound U _ z X Y yp up hz inter_subset_left
      ((by exact_mod_cast card_le_card (inter_subset_right (s₁:=range X) (s₂:=E)) : _ ≤ (E.card:ℝ)).trans
        (costs.2.2.2.trans count))
    have inc : A \ G⊆ B ∪ (range X ∩ E) := by
      intro k km
      obtain ⟨ka,kg⟩ := mem_sdiff.mp km
      by_cases hb : k∈B
      · exact mem_union_left _ hb
      · exact mem_union_right _ (mem_inter.mpr ⟨inside ka,by_contra fun en => kg (mem_filter.mpr ⟨ka,hb,en⟩)⟩)
    have u := sum_union_inter (s₁:=B) (s₂:=range X ∩ E) (f:=V)
    have overlap := sum_nonneg (s:=B ∩ (range X ∩ E)) (fun k _ => nn k)
    have removed := sum_le_sum_of_subset_of_nonneg inc (fun k _ _ => nn k)
    change (∑ k ∈ A \ G,V k)≤_
    dsimp [loss] at bsum esum
    linarith only [u,overlap,removed,bsum,esum]

/-- Lift the two-pool inequality to the original prime pool, paying the
discarded band and discarded inputs once in the source interval. -/
theorem lift (U B Q A G : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (band lost err : ℝ)
    (bs : B⊆U) (qs : Q⊆B) (gs : G⊆A) (nn : ∀ p ∈ U,0≤z p)
    (cheap : (∑ k ∈ A,price (B \ Q) z (k+1))≤band)
    (removed : (∑ k ∈ A \ G,price U z (k+1))≤lost)
    (paid : (∑ k ∈ G,HalfSample.hinge 2 (price (U \ B) z (k+1)+price Q z (k+1))) ≤
      (∑ k ∈ range X,HalfSample.hinge 1 (price (U \ B) z (s+k+1)+price Q z (s+k+1)))+err) :
    (∑ k ∈ A,HalfSample.hinge 2 (price U z (k+1))) ≤
      (∑ k ∈ range X,HalfSample.hinge 1 (price U z (s+k+1)))+err+lost+band := by
  have pos (n) (S : Finset ℕ) (sub : S⊆U) : 0≤price S z n :=
    sum_nonneg fun p pm => mul_nonneg (nn p (sub pm)) (Nat.cast_nonneg _)
  have bn (n) := pos n (B \ Q) (sdiff_subset.trans bs)
  have split (n) : price U z n=price (U \ B) z n+price Q z n+price (B \ Q) z n := by
    have h := sum_sdiff (f:=fun p => z p*(n.factorization p:ℝ)) bs
    have h' := sum_sdiff (f:=fun p => z p*(n.factorization p:ℝ)) qs
    unfold price; linarith only [h,h']
  have src (k : ℕ) : HalfSample.hinge 2 (price U z (k+1))≤
      HalfSample.hinge 2 (price (U \ B) z (k+1)+price Q z (k+1))+price (B \ Q) z (k+1) := by
    rw [split]
    unfold HalfSample.hinge
    grind [bn (k+1)]
  have tgt (k : ℕ) : HalfSample.hinge 1 (price (U \ B) z (s+k+1)+price Q z (s+k+1))≤
      HalfSample.hinge 1 (price U z (s+k+1)) := by
    rw [split]; apply max_le_max_right; linarith only [bn (s+k+1)]
  have small := (sum_le_sum_of_subset_of_nonneg gs (fun k _ _ => bn (k+1))).trans cheap
  have rs := (sum_le_sum (fun k (_ : k∈A \ G) =>
    (show HalfSample.hinge 2 (price U z (k+1))≤price U z (k+1) from
      max_le (by linarith) (pos (k+1) U Subset.rfl)))).trans removed
  have hs := sum_le_sum (fun k (_ : k∈G) => src k)
  rw [sum_add_distrib] at hs
  have ht := sum_le_sum (fun k (_ : k∈range X) => tgt k)
  rw [←sum_sdiff gs]
  linarith only [rs,hs,ht,small,paid]

#print axioms lift
#print axioms clean
end
end Erdos708.RegularInputs
