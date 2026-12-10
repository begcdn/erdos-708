module

public import SlowComparison
public import DenseIntegralCover

@[expose] public section

namespace Erdos708.AsymptoticCover
open Finset Filter OversizedPartner HalfSample DivisorIntervalTransfer SparsePairTransfer
noncomputable section

theorem slow_fractional (δ c : ℝ) (dp : 0<δ) (cp : 0<c) :
    ∃ L₀ : ℝ, ∀ (A : Finset ℕ) (s X : ℕ), 2≤X → A.Nonempty → A⊆range X →
      let L := Real.log ((X:ℝ)/A.card)
      L₀≤L → c*L≤Real.log (Real.log X) →
      ∃ y : ℕ → ℝ, (∀ k<X,0≤y k ∧ y k≤1) ∧
      (∀ p, Nat.Prime p → (∑ k ∈ A,((k+1).factorization p:ℝ)) ≤
        ∑ k ∈ range X,y k*(s+k+1).factorization p) ∧ ∑ k ∈ range X,y k≤(2+δ)*A.card := by
  let ε := min (1/8) (δ/40)
  have ep : 0<ε := lt_min (by norm_num) (by positivity)
  obtain ⟨L₀,go⟩ := eventually_atTop.mp (SlowComparison.hinge c ε cp ep (min_le_left ..))
  refine ⟨max 1 L₀,?_⟩
  intro A s X hx ne sub L large slow
  let U := A.biUnion (fun k => (k+1).primeFactors)
  have up (p) (pm : p∈U) : Nat.Prime p ∧ p≤X := by
    obtain ⟨k,km,pf⟩ := mem_biUnion.mp pm
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pf
    exact ⟨pr,(Nat.le_of_dvd (by omega) dv).trans (mem_range.mp (sub km))⟩
  obtain ⟨y,hy,z,hz,feas,eqn⟩ := CoverDuality.attaining_pair U A s X (fun p pm => (up p pm).1) sub
  have prices (p : ℕ) (_ : p∈U) := And.intro (hz.1 p) (hz.2 p)
  have box (k : ℕ) (_ : k<X) := And.intro (hy.1 k) (hy.2 k)
  have mp : 0<(A.card:ℝ) := by exact_mod_cast ne.card_pos
  have xp : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have size : (A.card:ℝ)*Real.exp L=X := by dsimp [L]; rw [Real.exp_log (div_pos xp mp)]; field_simp
  have paid : (∑ k ∈ A,hinge 2 (price U z (k+1))) ≤
      (∑ k ∈ range X,hinge 1 (price U z (s+k+1)))+39*ε*A.card := by
    rcases SparseDualPrice.mean_or_paid U z s X (by omega) up prices with mu | full
    · obtain ⟨cnt,total⟩ := SparseDualPrice.saturated U A z y s X L sub ne (fun p pm => (up p pm).1)
        prices ((le_max_left ..).trans large) size mu box feas eqn
      exact go L ((le_max_right ..).trans large) X s U A z hx slow ne sub size up prices mu cnt total
    · have fit := sum_le_sum_of_subset_of_nonneg (f:=fun k => hinge 2 (price U z (k+1))) sub
          (fun k _ _ => le_max_right ..)
      simp only [block,zero_add] at full
      linarith only [fit,full,show (0:ℝ)≤39*ε*A.card by positivity]
  refine ⟨y,box,?_,?_⟩
  · intro p _
    by_cases hm : p∈U
    · exact feas p hm
    · have van (k) (hk : k∈A) : (k+1).factorization p=0 :=
        Finsupp.notMem_support_iff.mp (fun h => hm (mem_biUnion.mpr ⟨k,hk,h⟩))
      simp only [sum_congr rfl (fun k hk => congrArg (fun j : ℕ => (j:ℝ)) (van k hk)),Nat.cast_zero,sum_const_zero]
      exact sum_nonneg fun k _ => mul_nonneg (hy.1 k) (Nat.cast_nonneg _)
  · have pt (k) (_ : k∈A) : price U z (k+1)≤2+hinge 2 (price U z (k+1)) := by unfold hinge; grind
    have h := sum_le_sum pt
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    have scale : 39*ε≤δ := by linarith [show ε≤δ/40 from min_le_right ..]
    nlinarith only [mul_le_mul_of_nonneg_right scale mp.le,h,paid,eqn]

/-- For all sufficiently sparse inputs, the fractional conclusion is uniform
in both the input maximum and the translate. -/
theorem sparse (δ : ℝ) (dp : 0<δ) :
    ∃ L₀ : ℝ, ∀ (A : Finset ℕ) (s X : ℕ), 2≤X → A.Nonempty → A⊆range X →
      L₀≤Real.log ((X:ℝ)/A.card) →
      ∃ y : ℕ → ℝ, (∀ k<X,0≤y k ∧ y k≤1) ∧
      (∀ p, Nat.Prime p → (∑ k ∈ A,((k+1).factorization p:ℝ)) ≤
        ∑ k ∈ range X,y k*(s+k+1).factorization p) ∧ ∑ k ∈ range X,y k≤(2+δ)*A.card := by
  obtain ⟨C,F,fast⟩ := ComplementaryRange.fractional_cover δ dp
  let K := max 1 C
  have kp : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let c := 1/(2*K)
  obtain ⟨S,slow⟩ := slow_fractional δ c dp (by dsimp [c]; positivity)
  refine ⟨max (4*K) (max F S),?_⟩
  intro A s X hx ne sub large
  let L := Real.log ((X:ℝ)/A.card)
  have lower : 4*K≤L := (le_max_left ..).trans large
  have lf : F≤L := (le_max_left ..).trans ((le_max_right ..).trans large)
  have ls : S≤L := (le_max_right ..).trans ((le_max_right ..).trans large)
  by_cases fit : C*(1+Real.log (Real.log X/Real.log 2))≤L
  · exact fast A s X hx ne sub fit lf
  apply slow A s X hx ne sub ls
  have x2 : (2:ℝ)≤X := by exact_mod_cast hx
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have lx := Real.log_le_log (by norm_num : (0:ℝ)<2) x2
  have logn := Real.log_nonneg ((one_le_div lp).mpr lx)
  have bound := mul_le_mul_of_nonneg_right (le_max_right 1 C) (by linarith : 0≤1+Real.log (Real.log X/Real.log 2))
  change C*_≤K*_ at bound
  have low : -1≤Real.log (Real.log 2) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/2) (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2≤Real.log 2)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith [Real.log_two_lt_d9]
  rw [Real.log_div (lp.trans_le lx).ne' lp.ne'] at bound fit
  have big := lt_of_not_ge fit
  dsimp [c]
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0<2*K)).mpr
  nlinarith only [big,bound,lower,mul_le_mul_of_nonneg_left low kp.le]

/-- For every δ>0, all sufficiently large input families have an integral
divisibility cover of size at most (2+δ)n in every target block of length X. -/
theorem integral (δ : ℝ) (dp : 0<δ) :
    ∃ M : ℕ, ∀ (A : Finset ℕ) (s X : ℕ), M≤A.card → A.Nonempty → A⊆range X →
      ∃ T⊆range X,(T.card:ℝ)≤(2+δ)*A.card ∧ (∏ k ∈ A,(k+1)) ∣ ∏ k ∈ T,(s+k+1) := by
  let e := min (1/2) (δ/2)
  have ep : 0<e := lt_min (by norm_num) (by positivity)
  obtain ⟨L₀,frac⟩ := sparse e ep
  let K := Real.exp L₀
  obtain ⟨D,dense⟩ := DenseIntegralCover.dense_integral δ K dp (Real.exp_pos _)
  obtain ⟨N,rows⟩ := RoundingPrimeCount.small_prime_rows e ep
  refine ⟨max 2 (max D N),?_⟩
  intro A s X size ne inside
  by_cases dens : (X:ℝ)≤K*A.card
  · exact dense A s X ((le_max_left ..).trans ((le_max_right ..).trans size)) ne inside dens
  have lo := (le_max_left ..).trans size
  have card := (card_le_card inside).trans_eq (card_range _)
  obtain ⟨T,ts,tc,dv⟩ := IntegralCover.reduce A s X inside e ep.le (min_le_left ..)
    (rows A.card ((le_max_right ..).trans ((le_max_right ..).trans size))) (by
      intro G gs gn
      have gp : 0<(G.card:ℝ) := by exact_mod_cast gn.card_pos
      have gc : (G.card:ℝ)≤A.card := by exact_mod_cast card_le_card gs
      have ub := (mul_le_mul_of_nonneg_left gc (Real.exp_pos L₀).le).trans (lt_of_not_ge dens).le
      apply frac G s X (by omega) gn (gs.trans inside)
      rw [Real.le_log_iff_exp_le (by exact div_pos (by exact_mod_cast (by omega : 0<X)) gp)]
      exact (le_div_iff₀ gp).mpr ub)
  refine ⟨T,ts,tc.trans (mul_le_mul_of_nonneg_right (by linarith [show e≤δ/2 from min_le_right ..]) (Nat.cast_nonneg _)),dv⟩

#print axioms integral
end
end Erdos708.AsymptoticCover
