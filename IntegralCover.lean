module

public import FractionalRounding
public import LargePrimeExtension
public import ComplementaryRange
public import RoundingPrimeCount

@[expose] public section

namespace Erdos708.IntegralCover
open Finset WitnessRank FractionalRounding LargePrimeExtension

theorem product_dvd (A S : Finset ℕ) (s : ℕ) (cover : ∀ p, Nat.Prime p →
    ∑ k ∈ A, (k+1).factorization p ≤ ∑ k ∈ S, (s+k+1).factorization p) :
    (∏ k ∈ A, (k+1)) ∣ ∏ k ∈ S, (s+k+1) := by
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr (by intros; omega))
    (prod_ne_zero_iff.mpr (by intros; omega))).mp
  intro p
  by_cases pp : Nat.Prime p
  · rw [Nat.factorization_prod_apply (fun k (_ : k ∈ A) => Nat.succ_ne_zero k),
      Nat.factorization_prod_apply (fun k (_ : k ∈ S) => Nat.succ_ne_zero (s+k))]
    exact cover p pp
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

/-- An integral cover with per-prime rounding cost only for primes through 4m.
The fractional hypothesis is used once, on the inputs supported on those primes. -/
theorem reduce (A : Finset ℕ) (s X : ℕ) (sub : A ⊆ range X) (ε : ℝ)
    (he : 0 ≤ ε) (small : ε ≤ 1/2)
    (rows : ((primesTo (4*A.card)).card:ℝ) ≤ ε*A.card)
    (fractional : ∀ G ⊆ A, G.Nonempty →
      ∃ y : ℕ → ℝ, (∀ k < X, 0 ≤ y k ∧ y k ≤ 1) ∧
        (∀ p, Nat.Prime p → (∑ i ∈ G, ((i+1).factorization p:ℝ)) ≤
          ∑ k ∈ range X, y k*(s+k+1).factorization p) ∧
        ∑ k ∈ range X, y k ≤ (2+ε)*G.card) :
    ∃ T ⊆ range X, (T.card:ℝ) ≤ (2+2*ε)*A.card ∧ (∏ i ∈ A, (i+1)) ∣ ∏ k ∈ T, (s+k+1) := by
  classical
  let m := A.card
  let P := primesTo (4*m)
  let G := A.filter (fun k => (k+1).primeFactors ⊆ P)
  let B := A \ G
  have ga : G ⊆ A := filter_subset ..
  have ba : B ⊆ A := sdiff_subset
  have split : B.card+G.card = m := card_sdiff_add_card_eq_card ga
  have splitR : (B.card:ℝ)+G.card=m := by exact_mod_cast split
  have gsize : (G.card:ℝ) ≤ m := by exact_mod_cast card_le_card ga
  have prime (p) (hp : p ∈ P) : Nat.Prime p := (mem_filter.mp hp).2
  have outside (p) (miss : p ∉ P) (i) (hi : i ∈ G) : (i+1).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (fun h => miss ((mem_filter.mp hi).2 h))
  have base : ∃ S ⊆ range X, (S.card:ℝ) ≤ (2+ε)*G.card + P.card ∧
      ∀ p, Nat.Prime p → ∑ i ∈ G, (i+1).factorization p ≤ ∑ k ∈ S, (s+k+1).factorization p := by
    by_cases ne : G.Nonempty
    · obtain ⟨y,box,paid,cost⟩ := fractional G ga ne
      obtain ⟨S,ss,sz,cov⟩ := round_up (range X) P (fun k p => ((s+k+1).factorization p:ℝ)) y
        (fun k h => box k (mem_range.mp h)) (fun _ _ _ _ => Nat.cast_nonneg _)
      refine ⟨S,ss,sz.trans (add_le_add_left cost _),fun p pp => ?_⟩
      by_cases pm : p ∈ P
      · exact_mod_cast (paid p pp).trans (cov p pm)
      · rw [sum_eq_zero (fun i hi => outside p pm i hi)]; omega
    · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne],by simp [not_nonempty_iff_eq_empty.mp ne]⟩
  obtain ⟨S,ss,sz,cov⟩ := base
  change (P.card:ℝ) ≤ ε*m at rows
  have fee := mul_le_mul_of_nonneg_left gsize he
  have fee' := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg m (α:=ℝ))
  have fit : S.card+B.card ≤ 4*m := by
    exact_mod_cast (show (S.card:ℝ)+B.card ≤ 4*m by linarith only [sz,splitR,rows,fee,fee',gsize])
  have choose_q (k) (hk : k ∈ B) : ∃ q, q ∈ (k+1).primeFactors ∧ q ∉ P := by
    by_contra! neg
    exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨ba hk,neg⟩)
  choose q props using choose_q
  let pick := fun k => if h : k ∈ B then q k h else 2
  have prop (k) (hk : k ∈ B) : pick k ∈ (k+1).primeFactors ∧ pick k ∉ P := by simpa [pick,hk] using props k hk
  obtain ⟨T,ts,tsize,done⟩ := LargePrimeExtension.extend G B S pick s X (ba.trans sub) ss cov
    (by
      intro k hk
      obtain ⟨pm,abs⟩ := prop k hk
      obtain ⟨pp,dvd,_⟩ := Nat.mem_primeFactors.mp pm
      refine ⟨pp,dvd,fit.trans ?_⟩
      exact le_of_not_gt fun lt => abs (mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.one_le,lt.le⟩,pp⟩))
    (fun k hk i hi => outside _ (prop k hk).2 i hi)
  have cover := product_dvd (G ∪ B) T s done
  have union : G ∪ B = A := by ext k; simp [B]; grind
  rw [union] at cover
  refine ⟨T,ts,?_,cover⟩
  change _ ≤ (2+2*ε)*m
  have est : (T.card:ℝ) ≤ S.card+2*B.card := by exact_mod_cast tsize
  linarith only [est,sz,rows,splitR,fee]

/-- The Erdos product-divisibility conclusion, uniformly in the shift, in the
complementary sparse range. The chosen factors are distinct interval sites. -/
theorem sparse_integral (δ : ℝ) (hd : 0 < δ) :
    ∃ (M : ℕ) (C L₀ : ℝ), ∀ (A : Finset ℕ) (s X : ℕ), 2 ≤ X → M ≤ A.card →
      A.Nonempty → A ⊆ range X →
      let L := Real.log ((X:ℝ)/A.card)
      C*(1+Real.log (Real.log X/Real.log 2)) ≤ L → L₀ ≤ L →
      ∃ T ⊆ range X, (T.card:ℝ) ≤ (2+δ)*A.card ∧
        (∏ i ∈ A, (i+1)) ∣ ∏ k ∈ T, (s+k+1) := by
  let ε := min (1/2) (δ/2)
  have ep : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨M,rows⟩ := RoundingPrimeCount.small_prime_rows ε ep
  obtain ⟨C,L₀,covers⟩ := ComplementaryRange.fractional_cover ε ep
  refine ⟨M,C,L₀,?_⟩
  intro A s X hx size _ sub L density large
  obtain ⟨T,ts,bound,dvd⟩ := reduce A s X sub ε ep.le (min_le_left ..) (rows A.card size) (by
    intro G ga ne
    have gpos : (0:ℝ) < G.card := by exact_mod_cast ne.card_pos
    have less : (G.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card ga
    have xP : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
    have shift : L ≤ Real.log ((X:ℝ)/G.card) :=
      Real.log_le_log (div_pos xP (gpos.trans_le less)) (div_le_div_of_nonneg_left xP.le gpos less)
    exact covers G s X hx ne (ga.trans sub) (density.trans shift) (large.trans shift))
  exact ⟨T,ts,bound.trans (mul_le_mul_of_nonneg_right (by linarith only [show ε ≤ δ/2 from min_le_right ..])
    (Nat.cast_nonneg _)),dvd⟩

#print axioms sparse_integral

#print axioms reduce
end Erdos708.IntegralCover
