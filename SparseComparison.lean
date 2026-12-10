module

public import SourceSelection
public import SparseCutoffs

@[expose] public section

namespace Erdos708.SparseComparison
open Finset HalfSample OversizedPartner ControllingPair SourceSelection ComplexityTail
open SparseCutoffs SparsePairTransfer WitnessRank DivisorIntervalTransfer

/-- End-to-end finite sparse comparison. All errors depend only on numerical
cutoffs, saturation, and the price of the complexity tail. -/
theorem finite_comparison (P A : Finset ℕ) (z : ℕ → ℝ) (s X R N K J a D : ℕ)
    (ε η E m tail : ℝ) (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (hx : 0 < X) (sub : A ⊆ range X) (size : (A.card:ℝ) ≤ m)
    (he : 0 < ε) (small : ε ≤ 1) (hη : 0 < η) (tiny : η < 1/512) (hE : 0 < E)
    (hJ : 0 < J) (room : 5 ≤ J*ε)
    (cut : 4*(2*(R:ℝ)+reciprocal (primesTo X)+1) ≤ K)
    (ca : (((R+N).choose N):ℝ) ≤ E) (cb : (((K+N).choose N):ℝ) ≤ E)
    (sat : ((saturated P z s X).card:ℝ) ≤ m*E)
    (price_cap : ∑ k ∈ saturated P z s X, price P z (s+k+1) ≤ m*E)
    (log_cap : Real.log X/Real.log 2 ≤ E)
    (tail_price : ∑ k ∈ irregular X R N, price P z (k+1) ≤ tail)
    (mass : 4*m*E^2 < X*(1/E^8)^J)
    (amplify : 1 < (a:ℝ)*ε) (min_size : 64 ≤ D) (length : 1 ≤ η*D)
    (sat_power : (saturated P z s X).card < X/(D^a)) :
    let penalty := block (fun n => hinge 1 (price P z n)) s X
    let γ := 4*m*E^(8*J+3)/X
    ∑ k ∈ A, hinge 2 (price P z (k+1)) ≤ penalty + (2*ε+144*η*(1+ε))*m +
      (1+ε)*(γ*(m*E)/(ε*η) + 16*(E*(1+Real.log X)+1)*γ*(m*E)/ε) + tail + 4*J*m/E^3 := by
  classical
  let H := witnesses P z X (complexity R N)
  let r := 1/E^8
  let G := corePool H X (r^J)
  let Z := exceptions H X J r
  let I := irregular X R N
  let B := A \ (I ∪ Z)
  let Dens := denseLabels (denseRows P z s X ε η) G B
  let Big := largeLabels P (longRows P z X ε) G B z X
  let S := ∑ k ∈ saturated P z s X, price P z (s+k+1)
  let γ := 4*m*E^(8*J+3)/X
  let w := fun k => price P z (k+1)
  let f := fun k => hinge 2 (w k)
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  have zm := fun p h => (hz p h).1
  have pw (n) : 0 ≤ price P z n := sum_nonneg fun p hp => mul_nonneg (zm p hp) (Nat.cast_nonneg _)
  have mm := (Nat.cast_nonneg A.card (α:=ℝ)).trans size
  have bs : B ⊆ A := sdiff_subset
  have bsz : (B.card:ℝ) ≤ m := (Nat.cast_le.mpr (card_le_card bs)).trans size
  have reg (k) (hk : k ∈ B) : complexity R N (k+1) := by
    by_contra miss
    exact (mem_sdiff.mp hk).2 (mem_union_left Z (mem_filter.mpr ⟨sub (bs hk),miss⟩))
  have clean (k) (hk : k ∈ B) : k ∉ Z := fun hm => (mem_sdiff.mp hk).2 (mem_union_right I hm)
  obtain ⟨exc,core,witness⟩ := intersection_costs P A z s X R N K J E m hE sub hz cut ca cb sat log_cap
  change ∑ k ∈ A ∩ Z, w k ≤ 4*J*m/E^3 at exc
  change X*reciprocal G ≤ _ at core
  have core_le : reciprocal G ≤ γ := (le_div_iff₀ hX).mpr (by linarith only [core])
  have low : reciprocal H < r^J := lt_of_mul_lt_mul_left (witness.trans_lt mass) hX.le
  have scales := pivot_scale P z s X a D ε η hp zm small amplify min_size length hη.le sat_power
  have useB := selected_transfer P B z s X J ε η (fun j => r^j) (complexity R N) hp zm
    (bs.trans sub) (fun k hk _ div => hereditary (reg k hk) div (by omega)) hJ he.le small hη.le tiny
    room (by simp) low (fun k hk => outside_steps (clean k hk)) scales
  change ∑ k ∈ B, f k ≤ _ + _ * B.card + (1+ε)*(Dens.card+Big.card) at useB
  obtain ⟨d,o⟩ := rejection_bounds P G B z s X ((R+N).choose N) ε η hp zm he.le hη.le
    (bs.trans sub) (fun k hk => divisor_count (reg k hk))
  change ε*η*Dens.card ≤ reciprocal G*S at d
  change ε*Big.card ≤ 16*((((R+N).choose N):ℝ)*(1+Real.log X)+1)*reciprocal G*S at o
  have sn : 0 ≤ S := sum_nonneg fun k _ => pw _
  have gn : 0 ≤ reciprocal G := sum_nonneg fun k _ => by positivity
  have logn : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hx)
  have d' : (Dens.card:ℝ) ≤ γ*(m*E)/(ε*η) := (le_div_iff₀ (mul_pos he hη)).mpr (by
    rw [mul_comm]
    exact d.trans (mul_le_mul core_le price_cap sn (gn.trans core_le)))
  have o' : (Big.card:ℝ) ≤ 16*(E*(1+Real.log X)+1)*γ*(m*E)/ε := (le_div_iff₀ he).mpr (by
    rw [mul_comm]
    apply o.trans
    gcongr)
  have removed : ∑ k ∈ A \ B, f k ≤ tail + 4*J*m/E^3 := by
    have ss : A \ B ⊆ I ∪ (A ∩ Z) := by
      intro k hk
      obtain ⟨ha,nb⟩ := mem_sdiff.mp hk
      by_cases hi : k ∈ I
      · exact mem_union_left _ hi
      · apply mem_union_right
        exact mem_inter.mpr ⟨ha,by_contra fun nz => nb (mem_sdiff.mpr ⟨ha,fun h => (mem_union.mp h).elim hi nz⟩)⟩
    calc
      _ ≤ ∑ k ∈ A \ B, w k := sum_le_sum fun k _ => max_le (by dsimp [w]; linarith) (pw _)
      _ ≤ ∑ k ∈ I ∪ (A ∩ Z), w k := sum_le_sum_of_subset_of_nonneg ss (fun k _ _ => pw _)
      _ ≤ (∑ k ∈ I, w k) + ∑ k ∈ A ∩ Z, w k  := by
        have ident := sum_union_inter (s₁:=I) (s₂:=A ∩ Z) (f:=w)
        linarith only [ident,sum_nonneg (s:=I ∩ (A ∩ Z)) (fun k _ => pw (k+1))]
      _ ≤ _ := add_le_add tail_price exc
  have selected := add_le_add (mul_le_mul_of_nonneg_left bsz (by positivity : 0 ≤ 2*ε+144*η*(1+ε)))
    (mul_le_mul_of_nonneg_left (add_le_add d' o') (by linarith : 0 ≤ 1+ε))
  have split := sum_sdiff bs (f:=f)
  dsimp only
  change ∑ k ∈ A, f k ≤ _ + _ + (1+ε)*(γ*(m*E)/(ε*η) + 16*(E*(1+Real.log X)+1)*γ*(m*E)/ε) + _ + _
  linarith only [split,removed,useB,selected]

set_option maxHeartbeats 850000 in
/-- A polynomial separation between interval length and source size absorbs
the two rejection costs and automatically enforces the saturation power test. -/
theorem normalized_comparison (P A : Finset ℕ) (z : ℕ → ℝ) (s X R N K J a D : ℕ)
    (ε η E m tail : ℝ) (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (sub : A ⊆ range X) (size : (A.card:ℝ) ≤ m) (hm : 1 ≤ m)
    (he : 0 < ε) (small : ε ≤ 1) (hη : 0 < η) (tiny : η < 1/512) (one : 1 ≤ E)
    (hJ : 0 < J) (room : 5 ≤ J*ε)
    (cut : 4*(2*(R:ℝ)+reciprocal (primesTo X)+1) ≤ K)
    (ca : (((R+N).choose N):ℝ) ≤ E) (cb : (((K+N).choose N):ℝ) ≤ E)
    (sat : ((saturated P z s X).card:ℝ) ≤ m*E)
    (price_cap : ∑ k ∈ saturated P z s X, price P z (s+k+1) ≤ m*E)
    (log_cap : Real.log X/Real.log 2 ≤ E)
    (tail_price : ∑ k ∈ irregular X R N, price P z (k+1) ≤ tail)
    (spread : 4*m*E^(8*J+12) ≤ X) (amplify : 1 < (a:ℝ)*ε)
    (min_size : 64 ≤ D) (length : 1 ≤ η*D) (power_cap : (D^a:ℕ) ≤ E)
    (epsilon_cap : 1 ≤ ε*E) (eta_cap : 1 ≤ η*E) :
    ∑ k ∈ A, hinge 2 (price P z (k+1)) ≤ block (fun n => hinge 1 (price P z n)) s X +
      (2*ε+144*η*(1+ε)+(100+4*J)/E)*m + tail := by
  have mp : 0 < m := by linarith
  have ep : 0 < E := by linarith
  have xp : (0:ℝ) < X := lt_of_lt_of_le (by positivity) spread
  have hx : 0 < X := by exact_mod_cast xp
  have sep (i : ℕ) (hi : i ≤ 8*J+12) : 4*m*E^i ≤ X :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one hi) (by positivity)).trans spread
  have r_eq : (1/E^8)^J = 1/E^(8*J) := by simp [pow_mul]
  have mass : 4*m*E^2 < X*(1/E^8)^J := by
    rw [r_eq,mul_one_div,lt_div_iff₀ (by positivity)]
    have ltE : 1 < E := by
      by_contra! h; nlinarith [mul_le_mul_of_nonneg_left h hη.le]
    have inc := pow_lt_pow_right₀ ltE (show 8*J+2 < 8*J+12 by omega)
    have h := mul_lt_mul_of_pos_left inc (by positivity : 0 < 4*m)
    simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using h.trans_le spread
  have satpow : (saturated P z s X).card < X/(D^a) := by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < D) _)).mpr
    have cap1 : ((saturated P z s X).card:ℝ)+1 ≤ 2*m*E := by nlinarith [mul_le_mul hm one (by norm_num) mp.le]
    have h := mul_le_mul cap1 power_cap (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast h.trans (le_trans (by nlinarith only [sq_nonneg E,mul_nonneg mp.le (sq_nonneg E)] :
      2*m*E*E ≤ 4*m*E^2) (sep 2 (by omega)))
  have h := finite_comparison P A z s X R N K J a D ε η E m tail hp hz hx sub size he small hη tiny
    ep hJ room cut ca cb sat price_cap log_cap tail_price mass amplify min_size length satpow
  let γ := 4*m*E^(8*J+3)/X
  have g : γ ≤ 1/E^9 := by
    apply (div_le_div_iff₀ xp (pow_pos ep 9)).mpr
    simpa only [one_mul,show 8*J+12=8*J+3+9 by omega,pow_add,mul_assoc] using spread
  have gnn : 0 ≤ γ := by dsimp [γ]; positivity
  have lp : Real.log X ≤ E := by
    have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have b := (div_le_iff₀ l2).mp log_cap
    exact b.trans (by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) ep.le])
  have c : 16*(E*(1+Real.log X)+1) ≤ 48*E^2 := by
    nlinarith [mul_le_mul_of_nonneg_left lp ep.le,sq_nonneg (E-1)]
  have invε : 1/ε ≤ E := (div_le_iff₀ he).mpr (by linarith only [epsilon_cap])
  have invη : 1/η ≤ E := (div_le_iff₀ hη).mpr (by linarith only [eta_cap])
  have p9 := pow_pos ep 9
  have d : γ*(m*E)/(ε*η) ≤ m/E := by
    calc
      _ = γ*(m*E)*(1/ε)*(1/η) := by field_simp
      _ ≤ (1/E^9)*(m*E)*E*E := by gcongr
      _ ≤ _ := by
        field_simp
        exact one_le_pow₀ one
  have o : 16*(E*(1+Real.log X)+1)*γ*(m*E)/ε ≤ 48*m/E := by
    calc
      _ = 16*(E*(1+Real.log X)+1)*γ*(m*E)*(1/ε) := by ring
      _ ≤ 48*E^2*(1/E^9)*(m*E)*E := by gcongr
      _ ≤ _ := by
        field_simp
        exact one_le_pow₀ one
  have jcost : 4*J*m/E^3 ≤ 4*J*m/E := by
    apply div_le_div_of_nonneg_left (by positivity) ep
    simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 3)
  have total := mul_le_mul_of_nonneg_left (add_le_add d o) (by linarith : 0 ≤ 1+ε)
  have c2 := mul_le_mul_of_nonneg_right (by linarith : 1+ε ≤ 2) (by positivity : 0 ≤ m/E+48*m/E)
  dsimp only at h
  change _ ≤ _ + _ + (1+ε)*(γ*(m*E)/(ε*η)+16*(E*(1+Real.log X)+1)*γ*(m*E)/ε) + _ + _ at h
  have nn : 0 ≤ m/E := by positivity
  simp only [div_eq_mul_inv] at h total c2 jcost nn ⊢
  linarith only [h,total,c2,jcost,nn]

#print axioms normalized_comparison

#print axioms finite_comparison
end Erdos708.SparseComparison
