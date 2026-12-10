module

public import SparseComparison
public import CoverDuality

@[expose] public section

namespace Erdos708.ComplementaryRange
open Finset HalfSample OversizedPartner ComplexityTail SparseCutoffs SparseComparison DivisorIntervalTransfer

set_option maxHeartbeats 800000 in
/-- Uniform complementary-sparse LP estimate for an attaining capped primal/dual pair.
The two density thresholds depend only on the requested accuracy. -/
theorem objective (ε : ℝ) (he : 0 < ε) (small : ε ≤ 1) :
    ∃ C L₀ : ℝ, ∀ (P A : Finset ℕ) (z y : ℕ → ℝ) (s X : ℕ) (L : ℝ),
    2 ≤ X → A.Nonempty → A ⊆ range X → (A.card:ℝ) = X*Real.exp (-L) →
    C*(1+Real.log (Real.log X/Real.log 2)) ≤ L → L₀ ≤ L →
    (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) →
    (∀ k < X, 0 ≤ y k ∧ y k ≤ 1) →
    (∀ p ∈ P, (∑ k ∈ A, ((k+1).factorization p:ℝ)) ≤
      ∑ k ∈ range X, y k*(s+k+1).factorization p) →
    (∑ k ∈ range X, y k = (∑ k ∈ A, price P z (k+1)) -
      ∑ k ∈ range X, hinge 1 (price P z (s+k+1))) →
    ∑ k ∈ range X, y k ≤ (2+4*ε)*A.card := by
  let η := ε/1024
  let J := ⌈5/ε⌉₊
  let a := ⌈2/ε⌉₊
  let D := 64+⌈1/η⌉₊
  let b : ℕ := 8*J+12
  let β := 1/(2*(b:ℝ))
  have ep : 0 < η := by dsimp [η]; positivity
  have jroom : 5 ≤ (J:ℝ)*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hJ : 0 < J := by by_contra! h; norm_num [show J=0 by omega] at jroom
  have amp : 1 < (a:ℝ)*ε := lt_of_lt_of_le (by norm_num : (1:ℝ)<2)
    ((div_le_iff₀ he).mp (Nat.le_ceil _))
  have cut : 64 ≤ D := by dsimp [D]; omega
  have dsize : 1 ≤ η*D := by
    have u := (div_le_iff₀ ep).mp (Nat.le_ceil (1/η))
    dsimp [D]; push_cast; nlinarith
  have b1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by dsimp [b]; omega)
  have bp : 0 < β := by dsimp [β]; positivity
  have bsmall : β ≤ 1 := by dsimp [β]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have bid : β*b = 1/2 := by dsimp [β]; field_simp
  obtain ⟨C,c1,cutoffs⟩ := complementary_cutoffs β bp bsmall
  let U := max ((D^a:ℕ):ℝ) (max (1/η) ((104+4*J)/ε))
  refine ⟨max C (1/β),max (U/β) (2*Real.log 4),?_⟩
  intro P A z y s X L hx ne sub mEq density Llo hp hz box feasible equal
  let m : ℝ := A.card
  let E := Real.exp (β*L)
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_of_lt ne.card_pos
  have ltwo := Real.log_pos (by norm_num : (1:ℝ)<2)
  have lx := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hx : (2:ℝ)≤X)
  have tpos : 0 ≤ Real.log (Real.log X/Real.log 2) :=
    Real.log_nonneg ((one_le_div ltwo).mpr lx)
  have order (c : ℝ) (hc : c ≤ max C (1/β)) :
      c*(1+Real.log (Real.log X/Real.log 2)) ≤ L :=
    (mul_le_mul_of_nonneg_right hc (by linarith)).trans density
  have Lp : 0 ≤ L := le_trans (by positivity : 0 ≤ C*(1+Real.log (Real.log X/Real.log 2)))
    (order C (le_max_left ..))
  have one : 1 ≤ E := Real.one_le_exp (mul_nonneg bp.le Lp)
  have Epos : 0 < E := Real.exp_pos _
  have UE : U ≤ E := by
    have u := (div_le_iff₀ bp).mp ((le_max_left ..).trans Llo : U/β ≤ L)
    exact (by linarith : U ≤ β*L+1).trans (Real.add_one_le_exp _)
  have power_cap : ((D^a:ℕ):ℝ) ≤ E := (le_max_left ..).trans UE
  have eta_cap : 1 ≤ η*E := by
    have h := (div_le_iff₀ ep).mp (((le_max_left ..).trans (le_max_right ..)).trans UE : 1/η ≤ E)
    linarith
  have eps_cap : 104+4*(J:ℝ) ≤ ε*E := by
    have h := (div_le_iff₀ he).mp (((le_max_right ..).trans (le_max_right ..)).trans UE :
      (104+4*(J:ℝ))/ε ≤ E)
    linarith
  have log_cap : Real.log X/Real.log 2 ≤ E := by
    have hd := order (1/β) (le_max_right ..)
    have v := mul_le_mul_of_nonneg_left hd bp.le
    have idn : β*(1/β)=1 := by field_simp
    rw [←mul_assoc,idn,one_mul] at v
    rw [←Real.exp_log (lt_of_lt_of_le zero_lt_one ((one_le_div ltwo).mpr lx))]
    exact Real.exp_le_exp.mpr (by linarith)
  have spread : 4*m*E^b ≤ X := by
    have expPow : E^b = Real.exp (L/2) := by
      rw [←Real.exp_nat_mul]; congr 1; linarith only [congrArg (fun u : ℝ => u*L) bid]
    have bound : 4 ≤ Real.exp (L/2) := by
      rw [←Real.exp_log (by norm_num : (0:ℝ)<4)]
      apply Real.exp_le_exp.mpr
      linarith only [show 2*Real.log 4 ≤ L from (le_max_right ..).trans Llo]
    have idn : Real.exp (-L)*Real.exp (L/2)*Real.exp (L/2)=1 := by
      rw [←Real.exp_add,←Real.exp_add,show -L+L/2+L/2=0 by ring,Real.exp_zero]
    have ident : m*E^b*Real.exp (L/2) = X := by
      dsimp [m]; rw [mEq,expPow]; linarith only [congrArg (fun v : ℝ => X*v) idn]
    calc
      _ = (m*E^b)*4 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ m*E^b)).trans_eq ident
  obtain ⟨R,N,K,rank,ca,cb,tail⟩ := cutoffs X L hx (order C (le_max_left ..)) P z (fun p h => (hz p h).2)
  obtain ⟨sat,prices⟩ := saturated_budget P A z y s X sub hz box feasible equal
  have pc := prices.trans (mul_le_mul_of_nonneg_left log_cap (Nat.cast_nonneg _))
  have cmp := normalized_comparison P A z s X R N K J a D ε η E m _ hp hz sub le_rfl hm he small ep
    (by dsimp [η]; linarith) one hJ jroom rank ca cb (sat.trans pc) pc log_cap tail spread amp cut dsize
    power_cap (by linarith) eta_cap
  have et : Real.exp (-2*L) ≤ 1/E := by
    rw [one_div,←Real.exp_neg]; apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right bsmall Lp,Lp]
  have lbound : 2/Real.log 2 ≤ 4 := (div_le_iff₀ ltwo).mpr (by linarith [Real.log_two_gt_d9])
  have terr := mul_le_mul lbound et (Real.exp_pos _).le (by norm_num)
  rw [←mEq] at cmp
  have eerr : (100+4*(J:ℝ))/E + 4*(1/E) ≤ ε := by
    rw [←mul_one_div,←add_mul,mul_one_div]; exact (div_le_iff₀ Epos).mpr (by linarith)
  have first : 144*η*(1+ε) ≤ ε := by
    dsimp [η]; nlinarith [mul_le_mul_of_nonneg_left small he.le]
  have src : ∑ k ∈ A, price P z (k+1) ≤ 2*m + ∑ k ∈ A, hinge 2 (price P z (k+1)) := by
    have h := sum_le_sum (s:=A) (fun k _ => (show price P z (k+1) ≤ 2 + hinge 2 (price P z (k+1)) by
      unfold hinge; linarith [le_max_left (price P z (k+1)-2) 0]))
    simpa [sum_add_distrib,m,mul_comm] using h
  change _ ≤ (2+4*ε)*m
  change _ ≤ (∑ k ∈ range X, hinge 1 (price P z (s+k+1))) + _ + m*_ at cmp
  linarith only [equal,src,cmp,mul_le_mul_of_nonneg_left terr (by positivity : 0 ≤ m),
    mul_le_mul_of_nonneg_right eerr (by positivity : 0 ≤ m),
    mul_le_mul_of_nonneg_right first (by positivity : 0 ≤ m)]

/-- The fractional covering bound with no prices, optimality assumptions, or
specified prime set. All prime valuations of the input product are covered. -/
theorem fractional_cover (δ : ℝ) (hd : 0 < δ) :
    ∃ C L₀ : ℝ, ∀ (A : Finset ℕ) (s X : ℕ), 2 ≤ X → A.Nonempty → A ⊆ range X →
      let L := Real.log ((X:ℝ)/A.card)
      C*(1+Real.log (Real.log X/Real.log 2)) ≤ L → L₀ ≤ L →
      ∃ y : ℕ → ℝ, (∀ k < X, 0 ≤ y k ∧ y k ≤ 1) ∧
        (∀ p : ℕ, Nat.Prime p → (∑ k ∈ A, ((k+1).factorization p:ℝ)) ≤
          ∑ k ∈ range X, y k*(s+k+1).factorization p) ∧
        ∑ k ∈ range X, y k ≤ (2+δ)*A.card := by
  let ε := min 1 (δ/4)
  have ep : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨C,L₀,use⟩ := objective ε ep (min_le_left ..)
  refine ⟨C,L₀,?_⟩
  intro A s X hx ne sub L density large
  let P := A.biUnion (fun k => (k+1).primeFactors)
  have prime (p) (hp : p ∈ P) : Nat.Prime p := by
    obtain ⟨k,_,h⟩ := mem_biUnion.mp hp; exact Nat.prime_of_mem_primeFactors h
  obtain ⟨y,hy,z,hz,feas,eqn⟩ := CoverDuality.attaining_pair P A s X prime sub
  have box (k : ℕ) : 0 ≤ y k ∧ y k ≤ 1 := ⟨hy.1 k,hy.2 k⟩
  have ap : (0:ℝ) < A.card := by exact_mod_cast ne.card_pos
  have xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have eqm : (A.card:ℝ) = X*Real.exp (-L) := by
    dsimp [L]; rw [Real.exp_neg,Real.exp_log (div_pos xp ap)]; field_simp
  have b := use P A z y s X L hx ne sub eqm density large prime
    (fun p _ => ⟨hz.1 p,hz.2 p⟩) (fun k _ => box k) feas eqn
  refine ⟨y,fun k _ => box k,?_,b.trans (mul_le_mul_of_nonneg_right ?_ ap.le)⟩
  · intro p _
    by_cases hm : p ∈ P
    · exact feas p hm
    · have van (k) (hk : k ∈ A) : (k+1).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hm (mem_biUnion.mpr ⟨k,hk,h⟩))
      simp only [sum_congr rfl (fun k hk => congrArg (fun j : ℕ => (j:ℝ)) (van k hk)),
        Nat.cast_zero,sum_const_zero]
      exact sum_nonneg fun k _ => mul_nonneg (box k).1 (Nat.cast_nonneg _)
  · linarith only [show ε ≤ δ/4 from min_le_right ..]

#print axioms fractional_cover

#print axioms objective
end Erdos708.ComplementaryRange
