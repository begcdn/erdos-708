module

public import LowSmooth
public import RareClass

@[expose] public section

namespace Erdos708.BinResidual
open Finset RoughRows SparsePairTransfer HalfSample OversizedPartner ClassWitness ControllingPair
open SmoothRows SmoothClassError RoughCompanions
noncomputable section

theorem describe (Q : Finset ℕ) (v : ℕ → ℝ) (k N : ℕ)
    (qp : ∀ p ∈ Q,Nat.Prime p) (pos : 0<distinct Q v (k+1)) (degree : (hits Q (k+1)).card≤N) :
    ∃ q ∈ Q,∃ F ⊆ Q,F.card≤N ∧ (∀ p ∈ F,p<q) ∧ q*(∏ p ∈ F,p) ∣ k+1 ∧
      distinct Q v (k+1)=(∑ p ∈ F,v p)+v q := by
  let S := hits Q (k+1)
  have ne : S.Nonempty := by
    by_contra! emp
    change 0<∑ p ∈ S,v p at pos
    simp [emp] at pos
  let q := S.max' ne
  have qm : q∈S := S.max'_mem ne
  let F := S.erase q
  have fs : F⊆S := erase_subset ..
  have div : (∏ p ∈ S,p) ∣ k+1 := prod_primes_dvd _ (fun p pm => (qp p (mem_filter.mp pm).1).prime)
    (fun p pm => (mem_filter.mp pm).2)
  have prodEq : q*(∏ p ∈ F,p)=∏ p ∈ S,p := by rw [mul_comm]; exact prod_erase_mul S id qm
  exact ⟨q,(mem_filter.mp qm).1,F,fs.trans (filter_subset ..),(card_le_card fs).trans degree,
    fun p pm => lt_of_le_of_ne (S.le_max' _ (fs pm)) (mem_erase.mp pm).1,prodEq ▸ div,(sum_erase_add S v qm).symm⟩

theorem rare (U P Q A : Finset ℕ) (z v : ℕ → ℝ) (s X N Y Z : ℕ) (L D m T : ℝ)
    (large : 100≤L) (hy : 2≤Y) (zp : 0<Z) (room : 100*L*Real.log Y≤Real.log Z) (hd : 0≤D)
    (pp : ∀ p ∈ P,Nat.Prime p ∧ p≤Y) (sub : Q⊆U) (qp : ∀ p ∈ Q,Nat.Prime p ∧ p∉P ∧ Z≤p)
    (zn : ∀ p ∈ U,0≤z p) (vp : ∀ p ∈ Q,v p≤z p ∧ v p≤D)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (inside : ∀ k ∈ A,k<X ∧ part P (k+1)∈B) (deg : ∀ k ∈ A,(hits Q (k+1)).card≤N)
    (capped : ∀ k ∈ A,distinct Q v (k+1)≤4) (mp : 0≤m) (big : 8≤T)
    (rareB : probability P B≤1/T^4) (err : Real.exp (-4*L)≤1/T^4)
    (sat : ((saturated U z s X).card:ℝ)≤m*T) (rank : Real.exp (16*(N+reciprocal Q+1))≤T) :
    ∑ k ∈ A,hinge (1+D) (distinct Q v (k+1))≤32*m/T^2 := by
  let V := fun k => distinct Q v (k+1)
  let F := A.filter (fun k => 1+D<V k)
  have fs : F⊆A := filter_subset ..
  have cnt := RareClass.sources U P Q F z v D L Y Z s X N large hy zp room pp sub qp zn
    (fun p pm => (vp p pm).1) (fun p pm => (vp p pm).2) B (fun k km => inside k (fs km)) (by
      intro k km
      have high := (mem_filter.mp km).2
      change 1+D<distinct Q v (k+1) at high
      obtain ⟨q,qm,S,sm,len,order,dv,sum⟩ := describe Q v k N (fun p pm => (qp p pm).1) (by linarith) (deg k (fs km))
      exact ⟨q,qm,S,sm,order,len,dv,by linarith⟩)
  have card := cnt.trans (BandCosts.rare_cost T m _ _ _ _ big mp (Nat.cast_nonneg _) (Real.exp_pos _).le rareB err sat rank)
  have eqn : (∑ k ∈ F,hinge (1+D) (V k))=∑ k ∈ A,hinge (1+D) (V k) :=
    sum_subset fs (fun k km out => max_eq_right (by
      have low : V k≤1+D := le_of_not_gt fun h => out (mem_filter.mpr ⟨km,h⟩)
      linarith))
  have pay (k) (km : k∈F) : hinge (1+D) (V k)≤4 := max_le (by
    have h : V k≤4 := capped k (fs km); linarith) (by norm_num)
  have sum := sum_le_sum pay
  simp only [sum_const,nsmul_eq_mul,eqn] at sum
  change (∑ k ∈ A,hinge (1+D) (V k))≤_
  linarith only [sum,card,show 32*m/T^2=4*(8*m/T^2) by ring]

theorem frequent (U Q A : Finset ℕ) (z v : ℕ → ℝ) (s X N J : ℕ) (D ε r θ η m T : ℝ)
    (hd : 0≤D) (unit : D≤1) (ep : 0<ε) (et : 0≤η) (hJ : 0<J) (budget : 4≤J*ε)
    (sub : Q⊆U) (zn : ∀ p ∈ U,0≤z p) (qp : ∀ p ∈ Q,Nat.Prime p ∧ 64≤p)
    (vp : ∀ p ∈ Q,0≤v p ∧ v p≤min 1 (z p) ∧ v p≤D)
    (C : ℕ → Prop) [DecidablePred C] (inside : ∀ k ∈ A,k<X ∧ C (k+1))
    (deg : ∀ k ∈ A,(hits Q (k+1)).card≤N) (cap : ∀ k ∈ A,distinct Q v (k+1)≤4)
    (big : 8≤T) (mp : 0≤m) (thin : 0<θ ∧ θ≤1) (pay : 1/T^10≤ε*θ)
    (choose : ((2*N).choose N:ℝ)≤T) (mass : Real.exp (2*reciprocal Q)≤T)
    (sat : (∑ k ∈ saturated U z s X,price U z (s+k+1))≤m*T)
    (finish : reciprocal (familySet Q v D X N)<r^J)
    (core : reciprocal (corePool (familySet Q v D X N) X (r^J))≤1/T^32)
    (exc : ((exceptions (familySet Q v D X N) X J r).card:ℝ)≤J*m/T^3)
    (rows : ∀ q ∈ Q,((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q) →
      (∑ k ∈ range X,ClassBudget.credit C (fun q => ThinClass.partners Q v D q X) v D 0 X q k)≤
      (1+8*η)*∑ k ∈ range X,ClassBudget.credit C (fun q => ThinClass.partners Q v D q X) v D s X q k) :
    let Tq := Q.filter (fun q => ((pivotSites U z s X q).card:ℝ)<θ*((X:ℝ)/q))
    (∑ k ∈ A,hinge (1+D) (distinct Q v (k+1))) ≤
      (∑ q ∈ Tq, ∑ k ∈ range X,ClassBudget.credit C (fun q => ThinClass.partners Q v D q X) v D s X q k) +
      (4*ε+32*η)*A.card + 4*(J*m/T^3)+4*(m/T^17) := by
  classical
  intro Tq
  let V := fun k => distinct Q v (k+1)
  let H := familySet Q v D X N
  let E := exceptions H X J r
  let G := corePool H X (r^J)
  let S := ∑ k ∈ saturated U z s X,price U z (s+k+1)
  let F := A.filter fun k => 1+D+2*ε<V k ∧ k∉E
  have fs : F⊆A := filter_subset ..
  have capH (k) (km : k∈A) : hinge (1+D) (V k)≤4 :=
    max_le (by have b : V k≤4 := cap k km; linarith) (by norm_num)
  have charged := ThinClass.regular U Q F z v V s X N J ε D r θ η 4 ep thin.1 et unit hJ sub zn qp vp finish (by
    intro k km
    obtain ⟨above,clean⟩ := (mem_filter.mp km).2
    change 1+D+2*ε<distinct Q v (k+1) at above
    obtain ⟨q,qm,B,bs,len,ord,dv,eqn⟩ := describe Q v k N (fun p pm => (qp p pm).1) (by linarith) (deg k (fs km))
    exact ⟨(inside k (fs km)).1,clean,q,qm,B,bs,len,ord,dv,by linarith [(vp q qm).1,cap k (fs km)],eqn,above⟩)
    C (fun k km => (inside k (fs km)).2) (fun k km => capH k (fs km)) (by norm_num) rows
  have sc : 0≤S := sum_nonneg (fun k _ => sum_nonneg (fun p pm => mul_nonneg (zn p pm) (Nat.cast_nonneg _)))
  have reject := BandCosts.rejected_cost T ε θ m _ _ (reciprocal G) S big mp (Nat.cast_nonneg _) (Real.exp_pos _).le
    (sum_nonneg (fun _ _ => by positivity)) sc ⟨thin.1.le,thin.2⟩ pay choose mass core sat
  let residual := fun k => hinge (1+D) (V k)
  have rest (k) (km : k∈A \ F) : residual k≤2*ε+(if k∈E then 4 else 0) := by
    obtain ⟨ka,kf⟩ := mem_sdiff.mp km
    by_cases ex : k∈E
    · simp [ex]; exact (capH k ka).trans (by linarith)
    · have b : V k≤1+D+2*ε := le_of_not_gt (fun above => kf (mem_filter.mpr ⟨ka,above,ex⟩))
      simp [ex,residual,hinge]; constructor <;> linarith
  have restSum := sum_le_sum rest
  rw [sum_add_distrib,←sum_filter] at restSum
  have count : (((A \ F).filter (fun k => k∈E)).card:ℝ) ≤ E.card :=
    by exact_mod_cast card_le_card (show ((A \ F).filter (fun k => k∈E))⊆E from fun _ km => (mem_filter.mp km).2)
  simp only [sum_const,nsmul_eq_mul] at restSum
  have first : ((A \ F).card:ℝ)≤A.card := by exact_mod_cast card_le_card (sdiff_subset : A \ F⊆A)
  have second : (F.card:ℝ)≤A.card := by exact_mod_cast card_le_card fs
  let targetSum := ∑ q ∈ Tq, ∑ k ∈ range X,ClassBudget.credit C (fun q => ThinClass.partners Q v D q X) v D s X q k
  change (∑ k ∈ F,residual k) ≤ targetSum+(2*ε+8*η*4)*F.card+4*_ at charged
  change (∑ k ∈ A,residual k)≤targetSum+_+_+_
  rw [←sum_sdiff fs]
  change (E.card:ℝ)≤_ at exc
  nlinarith only [restSum,count,exc,charged,reject,mul_le_mul_of_nonneg_left first ep.le,
    mul_le_mul_of_nonneg_left second (show 0≤2*ε+32*η by linarith)]

#print axioms frequent
#print axioms describe
#print axioms rare
end
end Erdos708.BinResidual
