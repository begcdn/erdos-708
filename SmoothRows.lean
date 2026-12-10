module

public import SmoothProfile
public import ConditionalRows

@[expose] public section

namespace Erdos708.SmoothRows
open Finset SmoothClassError SmoothRankin ConditionalRows SparsePairTransfer
noncomputable section

def probability (P : Finset ℕ) (B : Set (Nat.factoredNumbers P)) :=
  ∑' n, B.indicator (fun n : Nat.factoredNumbers P => mass P/n.val) n

theorem probability_bounds (P : Finset ℕ) (B : Set (Nat.factoredNumbers P))
    (hp : ∀ p ∈ P, Nat.Prime p) : 0≤probability P B ∧ probability P B≤1 := by
  have mn : 0 ≤ mass P := prod_nonneg fun p pm => sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (hp p pm).pos)).mpr (by exact_mod_cast (hp p pm).one_le))
  let f := fun n : Nat.factoredNumbers P => mass P/(n.val:ℝ)
  have fn (n) : 0 ≤ f n := by dsimp [f]; positivity
  have norm := total_probability P hp
  have sn : Summable f := norm.summable
  refine ⟨tsum_nonneg (fun n => Set.indicator_nonneg (fun i _ => fn i) n),?_⟩
  apply le_trans ((sn.indicator B).tsum_le_tsum (fun n => Set.indicator_le_self' (fun i _ => fn i) n) sn)
  exact norm.tsum_eq.le

/-- Quotient intervals use absolute endpoints; this gives their class count
directly in the units needed by the union and conditional rank arguments. -/
theorem ioc (P : Finset ℕ) (Y lo hi : ℕ) (L : ℝ) (large : 100≤L) (hy : 2≤Y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (long : 100*L*Real.log Y ≤ Real.log ((hi-lo:ℕ):ℝ))
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] :
    let I := Ioc lo hi
    |((I.filter (fun n => part P n ∈ B)).card:ℝ) - probability P B*I.card| ≤ Real.exp (-4*L)*I.card := by
  let h := hi-lo
  have pos : 0<h := by
    by_contra! z
    have hz : hi-lo=0 := by change h=0; omega
    rw [hz,Nat.cast_zero,Real.log_zero] at long
    have yu : 0<Real.log Y := Real.log_pos (by exact_mod_cast hy)
    nlinarith [mul_pos (show 0<100*L by linarith) yu]
  have count : ((range h).filter (fun i => part P (lo+i+1) ∈ B)).card =
      ((Ioc lo hi).filter (fun n => part P n ∈ B)).card := by
    apply card_bij (fun i _ => lo+i+1)
    · intro i im
      obtain ⟨r,b⟩ := mem_filter.mp im
      have sz := mem_range.mp r
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by dsimp [h] at sz; omega⟩,b⟩
    · intro i _ j _ eqn; omega
    · intro n nm
      obtain ⟨v,b⟩ := mem_filter.mp nm
      obtain ⟨l,r⟩ := mem_Ioc.mp v
      have eqn : lo+(n-lo-1)+1=n := by omega
      exact ⟨n-lo-1,mem_filter.mpr ⟨mem_range.mpr (by dsimp [h]; omega),eqn.symm ▸ b⟩,eqn⟩
  have est := SmoothProfile.uniform P Y lo h L large hy pos hp long B
  rw [count,abs_sub_comm] at est
  have hr : 0 < (h:ℝ) := by exact_mod_cast pos
  have scaled := mul_le_mul_of_nonneg_right est hr.le
  rw [←abs_of_pos hr,←abs_mul] at scaled
  simp only [abs_of_pos hr,sub_mul,div_mul_cancel₀ _ hr.ne'] at scaled
  simpa only [Nat.card_Ioc,probability,h] using scaled

theorem credit (P F : Finset ℕ) (Y q s X : ℕ) (B : Set (Nat.factoredNumbers P))
    [DecidablePred (· ∈ B)] (w : ℕ → ℝ) (H U L τ δ : ℝ)
    (large : 100≤L) (hy : 2≤Y) (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (hq : Nat.Prime q) (outq : q∉P) (prime : ∀ p ∈ F, Nat.Prime p ∧ p∉P)
    (hH : 0<H) (fee : 0≤τ) (room : 0<probability P B-Real.exp (-4*L)-τ)
    (hδ : δ<1/4) (length_eq : H=(X:ℝ)/q) (cap : U^2 ≤ H) (long : 2*U ≤ τ*H)
    (size : ∀ p ∈ F, (p:ℝ) ≤ U)
    (tiny : ∀ p ∈ F, (1:ℝ)/p ≤ (probability P B-Real.exp (-4*L)-τ)/8)
    (intervals : ∀ p ∈ F, ∀ v ∈ ({0,s}:Finset ℕ),
      100*L*Real.log Y ≤ Real.log ((((v+X)/(q*p)-v/(q*p):ℕ):ℝ)))
    (sparse : 4*((F.biUnion (fun p => classSites (fun n => part P n ∈ B) (q*p) s X)).card:ℝ) ≤
      δ*(H*(probability P B-Real.exp (-4*L)-τ)^2)) :
    let β := probability P B
    let ξ := Real.exp (-4*L)
    let W := fun v => ∑ k ∈ range X, HalfSample.hinge 0
      (rowCredit F w (fun p => classSites (fun n => part P n ∈ B) (q*p) v X) k)
    W 0 ≤ (β+ξ+τ)/((1-δ)*(β-ξ-τ))*W s := by
  apply profile_credit F _ w q s X H U (probability P B) (Real.exp (-4*L)) τ δ
    hq.pos hH (probability_bounds P B (fun p pm => (pp p pm).1))
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩ fee room hδ length_eq cap long
    (fun p pm => (prime p pm).1) size tiny
  · intro p pm n hn
    have rough (r) (rm : r ∈ P) : ¬r ∣ q*p := by
      intro hit
      obtain dq | dp := (pp r rm).1.dvd_mul.mp hit
      · exact outq (((Nat.prime_dvd_prime_iff_eq (pp r rm).1 hq).mp dq) ▸ rm)
      · exact (prime p pm).2 (((Nat.prime_dvd_prime_iff_eq (pp r rm).1 (prime p pm).1).mp dp) ▸ rm)
    rw [rough_invariance P _ _ (Nat.mul_pos hq.pos (prime p pm).1.pos).ne' hn.ne' rough]
  · intro p pm v vm
    exact ioc P Y _ _ L large hy pp (intervals p pm v vm) B
  · exact sparse

#print axioms credit
#print axioms ioc
end
end Erdos708.SmoothRows
