module

public import ClassWitness

@[expose] public section

namespace Erdos708.RareClass
open Finset ClassWitness SmoothRows SmoothClassError ConditionalRows WitnessRank SparsePairTransfer
open OversizedPartner
noncomputable section

/-- On the reference block, exact quotient length is floor(X/h). No
rounding term per witness survives in the upper estimate, even for rare B. -/
theorem union_count (P F : Finset ℕ) (Y X : ℕ) (L : ℝ) (large : 100≤L)
    (hy : 2≤Y) (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (pos : ∀ h ∈ F, 0<h) (rough : ∀ h ∈ F, ∀ p ∈ P, ¬p ∣ h)
    (room : ∀ h ∈ F, 100*L*Real.log Y ≤ Real.log ((X/h:ℕ):ℝ))
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    ((F.biUnion (fun h => classSites (fun n => part P n ∈ B) h 0 X)).card:ℝ) ≤
      (probability P B+Real.exp (-4*L))*X*reciprocal F := by
  let C := fun n => part P n ∈ B
  let β := probability P B
  let ξ := Real.exp (-4*L)
  have bn := (probability_bounds P B (fun p pm => (pp p pm).1)).1
  change 0≤β at bn
  have non : 0≤β+ξ := add_nonneg bn (Real.exp_pos _).le
  have each (h) (hm : h∈F) : ((classSites C h 0 X).card:ℝ) ≤ (β+ξ)*X*(1/h) := by
    have cnt := quotient_count C h 0 X (pos h hm) (fun n hn => by
      dsimp [C]; rw [rough_invariance P h n (pos h hm).ne' hn.ne' (rough h hm)])
    have est := (abs_le.mp (ioc P Y 0 (X/h) L large hy pp (by simpa using room h hm) B)).2
    simp only [Nat.card_Ioc,Nat.sub_zero] at est
    simp only [Nat.zero_div,zero_add] at cnt
    rw [cnt]
    have scale := mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=h)) non
    change _ - β*((X/h:ℕ):ℝ) ≤ ξ*((X/h:ℕ):ℝ) at est
    change _ ≤ (β+ξ)*X*(1/h)
    change (((Ioc 0 (X/h)).filter C).card:ℝ) - β*((X/h:ℕ):ℝ) ≤ ξ*((X/h:ℕ):ℝ) at est
    rw [mul_assoc,mul_one_div]
    exact (by linarith only [est] : _ ≤ (β+ξ)*((X/h:ℕ):ℝ)).trans scale
  have total := sum_le_sum each
  rw [←mul_sum] at total
  exact (Nat.cast_le.mpr (card_biUnion_le (s:=F) (t:=fun h => classSites C h 0 X)) |>.trans
    (by simpa [β,ξ,reciprocal] using total))

/-- The unit-threshold rough family forces saturation independently of the
smooth class. This avoids division by a rare event probability. -/
theorem unconditional (U Q : Finset ℕ) (z v : ℕ → ℝ) (s X N : ℕ)
    (qz : Q⊆U) (qp : ∀ p ∈ Q, Nat.Prime p) (zn : ∀ p ∈ U, 0≤z p)
    (cap : ∀ p ∈ Q, v p≤z p) :
    ((X:ℝ)/4)*reciprocal (familySet Q v 1 X N) ≤
      (saturated U z s X).card*Real.exp (16*(N+reciprocal Q+1)) := by
  let F := familySet Q v 1 X N
  let K := ⌈4*(2*(N:ℝ)+reciprocal Q+1)⌉₊
  have pos (h) (hm : h∈F) := (mem_Icc.mp (mem_filter.mp hm).1).1
  have sm (h) (hm : h∈F) := (mem_Icc.mp (mem_filter.mp hm).1).2
  have supp (h) (hm : h∈F) := (mem_filter.mp hm).2.2.1
  have degree (h) (hm : h∈F) := (mem_filter.mp hm).2.1
  have ch := forced U ∅ Q z v 1 s X N (empty_subset _) qz (by simp) zn cap
    Set.univ (fun _ _ => by simp [price])
  have raw := SparseIntersection.retained_mass F (saturated U z s X) (fun h => retained Q s X h K)
    ((X:ℝ)/4) ((K+N).choose N) (by
      intro h hm k km
      obtain ⟨inside,_⟩ := mem_filter.mp km
      obtain ⟨idx,dv⟩ := mem_filter.mp inside
      exact ch h hm (mem_filter.mpr ⟨idx,dv,Set.mem_univ _⟩)) (by
      intro h hm
      have n : h.primeFactors.card≤N := (List.toFinset_card_le _).trans (degree h hm)
      have hi : (h.primeFactors.card:ℝ)≤N := by exact_mod_cast n
      have cut := Nat.le_ceil (4*(2*(N:ℝ)+reciprocal Q+1))
      have cnt := retained_count Q s X h K qp (pos h hm) (sm h hm) (by dsimp [K]; linarith)
      convert cnt using 1; ring) (fun k _ => retained_multiplicity Q F s X k K N qp pos supp degree)
  apply raw.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have M : 0≤reciprocal Q := sum_nonneg fun _ _ => by positivity
  have kh : (K:ℝ)≤4*(2*(N:ℝ)+reciprocal Q+1)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have choose : (((K+N).choose N):ℝ) ≤ (2:ℝ)^(K+N) := by exact_mod_cast Nat.choose_le_two_pow (K+N) N
  apply choose.trans
  rw [←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul,Real.exp_le_exp]
  have le := mul_le_mul_of_nonneg_left (show Real.log 2≤1 by linarith only [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) (K+N))
  push_cast at le ⊢
  linarith only [le,kh,M,Nat.cast_nonneg (α:=ℝ) N]

/-- Rare-class source labels with positive residual excess. Counting the
largest prime once leaves a unit-threshold witness on the reference site. -/
theorem sources (U P Q A : Finset ℕ) (z v : ℕ → ℝ) (D L : ℝ) (Y Z s X N : ℕ)
    (large : 100≤L) (hy : 2≤Y) (zp : 0<Z) (long : 100*L*Real.log Y≤Real.log Z)
    (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y) (qz : Q⊆U)
    (qp : ∀ p ∈ Q, Nat.Prime p ∧ p∉P ∧ Z≤p)
    (zn : ∀ p ∈ U, 0≤z p) (cap : ∀ p ∈ Q, v p≤z p) (clip : ∀ p ∈ Q, v p≤D)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (inside : ∀ k ∈ A, k<X ∧ part P (k+1) ∈ B)
    (labels : ∀ k ∈ A, ∃ q ∈ Q, ∃ S ⊆ Q, (∀ p ∈ S, p<q) ∧ S.card≤N ∧
      q*(∏ p ∈ S, p) ∣ k+1 ∧ 1+D < (∑ p ∈ S, v p)+v q) :
    (A.card:ℝ) ≤ 4*(probability P B + Real.exp (-4*L))*
      (saturated U z s X).card*Real.exp (16*(N+reciprocal Q+1)) := by
  let F := familySet Q v 1 X N
  let rows := fun h => classSites (fun n => part P n ∈ B) h 0 X
  have inc : A ⊆ F.biUnion rows := by
    intro k km
    obtain ⟨idx,bin⟩ := inside k km
    obtain ⟨q,qm,S,sub,order,len,dv,ex⟩ := labels k km
    have witness := product_witness Q S v 1 X N q (qp q qm).1 (fun p pm => (qp p (sub pm)).1)
      sub order len ((Nat.le_of_dvd (by omega) dv).trans (by omega)) (by linarith [clip q qm])
    exact mem_biUnion.mpr ⟨_,witness,mem_filter.mpr ⟨mem_range.mpr idx,by simpa using (dvd_mul_left _ q).trans dv,by simpa using bin⟩⟩
  have mu := union_count P F Y X L large hy pp (fun h hm => (mem_Icc.mp (mem_filter.mp hm).1).1) (by
    intro h hm p pm dv
    have pf := Nat.mem_primeFactors.mpr ⟨(pp p pm).1,dv,Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hm).1).1⟩
    exact (qp p (mem_filter.mp ((mem_filter.mp hm).2.2.1 pf)).1).2.1 pm) (by
    intro h hm
    obtain ⟨rangeH,_,supp,gt⟩ := mem_filter.mp hm
    have ex : h.primeFactors.Nonempty := by
      by_contra! no; norm_num [no] at gt
    obtain ⟨p,pm⟩ := ex
    obtain ⟨qm,size⟩ := mem_filter.mp (supp pm)
    have le := (qp p qm).2.2.trans ((Nat.le_div_iff_mul_le (mem_Icc.mp rangeH).1).mpr
      (by simpa [Nat.mul_comm] using size))
    exact long.trans (Real.log_le_log (by exact_mod_cast zp) (by exact_mod_cast le))) B
  have charged := unconditional U Q z v s X N qz (fun p pm => (qp p pm).1) zn cap
  have non := add_nonneg (probability_bounds P B (fun p pm => (pp p pm).1)).1 (Real.exp_pos (-4*L)).le
  have cnt : (A.card:ℝ)≤(F.biUnion rows).card := by exact_mod_cast card_le_card inc
  change ((F.biUnion rows).card:ℝ)≤_*X*reciprocal F at mu
  change ((X:ℝ)/4)*reciprocal F≤_ at charged
  nlinarith only [cnt,mu,mul_le_mul_of_nonneg_left charged non]

#print axioms sources
#print axioms union_count
#print axioms unconditional
end
end Erdos708.RareClass
