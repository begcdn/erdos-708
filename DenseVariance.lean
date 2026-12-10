module

public import OversizedPartner

@[expose] public section

namespace Erdos708.DenseVariance
open Finset DivisorIntervalTransfer SparsePairTransfer
noncomputable section

def mean (P : Finset ℕ) (z : ℕ → ℝ) := ∑ p ∈ P, z p*(1/(p:ℝ))
def distinctPrice (P : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) := ∑ p ∈ P, z p*mult p n
def centered (p n : ℕ) := mult p n - 1/(p:ℝ)

private theorem covariance (p q s X : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    block (fun n => centered p n * centered q n) s X ≤ 3 + if p=q then (X:ℝ)/p else 0 := by
  let a := 1/(p:ℝ)
  let b := 1/(q:ℝ)
  have an : 0 ≤ a := by dsimp [a]; positivity
  have bn : 0 ≤ b := by dsimp [b]; positivity
  have ap : a ≤ 1 := (div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_le)
  have bp : b ≤ 1 := (div_le_one (by exact_mod_cast hq.pos)).mpr (by exact_mod_cast hq.one_le)
  have lower (p) (h : Nat.Prime p) : (X:ℝ)*(1/p)-1 ≤ block (mult p) s X := by
    have low := (abs_le.mp (mult_mean p s X h.pos)).1
    rw [mul_one_div]; linarith only [low]
  have u := mul_le_mul_of_nonneg_right (lower p hp) bn
  have v := mul_le_mul_of_nonneg_right (lower q hq) an
  have joint : block (fun n => mult p n * mult q n) s X ≤
      X*a*b+1 + (if p=q then (X:ℝ)/p else 0) := by
    by_cases eq : p=q
    · subst q
      have idn (n) : mult p n*mult p n = mult p n := by unfold mult; split <;> simp
      simp only [idn,if_true]
      have high := (abs_le.mp (mult_mean p s X hp.pos)).2
      linarith [show 0 ≤ (X:ℝ)*a*b by positivity]
    · have cop := (Nat.coprime_primes hp hq).mpr eq
      have idn (n) : mult p n*mult q n = mult (p*q) n := by
        by_cases pp : p ∣ n <;> by_cases qq : q ∣ n
        · simp [mult,pp,qq,cop.mul_dvd_of_dvd_of_dvd pp qq]
        · simp [mult,pp,qq,show ¬p*q ∣ n from fun h => qq (dvd_trans (dvd_mul_left q p) h)]
        · simp [mult,pp,qq,show ¬p*q ∣ n from fun h => pp (dvd_trans (dvd_mul_right p q) h)]
        · simp [mult,pp,qq,show ¬p*q ∣ n from fun h => pp (dvd_trans (dvd_mul_right p q) h)]
      simp only [idn,if_neg eq,add_zero]
      have high := (abs_le.mp (mult_mean (p*q) s X (Nat.mul_pos hp.pos hq.pos))).2
      have ide : (X:ℝ)/(p*q:ℕ) = X*a*b := by simp [a,b,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
      linarith only [high,ide]
  have idn (n) : centered p n * centered q n = mult p n * mult q n -
      mult p n*b - mult q n*a + a*b := by unfold centered; dsimp [a,b]; ring
  have expansion : block (fun n => centered p n*centered q n) s X =
      block (fun n => mult p n*mult q n) s X - block (mult p) s X*b -
      block (mult q) s X*a + X*(a*b) := by simp [idn,block,sum_add_distrib,sum_sub_distrib,sum_mul]
  change ((X:ℝ)*a-1)*b ≤ _ at u
  change ((X:ℝ)*b-1)*a ≤ _ at v
  linarith only [expansion,joint,u,v,ap,bp]

private theorem block_sum (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (s X : ℕ) :
    block (fun n => ∑ p ∈ P, f p n) s X = ∑ p ∈ P, block (f p) s X := by
  unfold block; rw [sum_comm]

/-- Mean square over any shifted block. Only the count of supported primes
enters the floor-count error, allowing every prime through sqrt(X). -/
theorem variance (P : Finset ℕ) (z : ℕ → ℝ) (s X : ℕ) (b : ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ b)
    (short : P.card^2 ≤ X) :
    block (fun n => (distinctPrice P z n - mean P z)^2) s X ≤ X*(b*mean P z + 3*b^2) := by
  by_cases pb : P.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp pb,distinctPrice,mean,block]; positivity
  have bn : 0 ≤ b := by obtain ⟨p,h⟩ := pb; exact (hz p h).1.trans (hz p h).2
  have identity (n) : (distinctPrice P z n-mean P z)^2 =
      ∑ p ∈ P, ∑ q ∈ P, (z p*z q)*(centered p n*centered q n) := by
    simp only [distinctPrice,mean,←sum_sub_distrib,←mul_sub,centered,sq,sum_mul,mul_sum]
    apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _; ring
  have term (p) (pm : p ∈ P) (q) (qm : q ∈ P) :
      block (fun n => z p*z q*(centered p n*centered q n)) s X ≤
        3*(z p*z q) + if p=q then X*(z p*z p*(1/(p:ℝ))) else 0 := by
    have h := mul_le_mul_of_nonneg_left (covariance p q s X (hp p pm) (hp q qm)) (mul_nonneg (hz p pm).1 (hz q qm).1)
    have eqn : block (fun n => z p*z q*(centered p n*centered q n)) s X =
        z p*z q*block (fun n => centered p n*centered q n) s X := by simp [block,mul_sum]
    rw [eqn]
    apply h.trans_eq
    by_cases eq : p=q <;> simp [eq] <;> ring
  have summed := sum_le_sum (fun p pm => sum_le_sum (fun q qm => term p pm q qm))
  have evaluate (p) (pm : p ∈ P) : (∑ q ∈ P, (3*(z p*z q) +
      if p=q then X*(z p*z p*(1/(p:ℝ))) else 0)) =
      3*z p*(∑ q ∈ P, z q) + X*(z p*z p*(1/(p:ℝ))) := by
    simp [sum_add_distrib,mul_sum,mul_assoc,pm]
  have squares := sum_le_sum (s:=P) (fun p pm => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hz p pm).2 (hz p pm).1) (by positivity : 0 ≤ 1/(p:ℝ)))
  have mass := sum_le_sum (s:=P) (fun p pm => (hz p pm).2)
  simp only [sum_const,nsmul_eq_mul] at mass
  have costly := mul_self_le_mul_self (sum_nonneg fun p pm => (hz p pm).1) mass
  change (∑ p ∈ P, z p)*(∑ p ∈ P, z p) ≤ _ at costly
  have sizeR : (P.card:ℝ)^2 ≤ X := by exact_mod_cast short
  have shortCost := mul_le_mul_of_nonneg_right sizeR (sq_nonneg b)
  have sqcost : (∑ p ∈ P, z p*z p*(1/(p:ℝ))) ≤ b*mean P z := by
    simpa only [mean,mul_assoc,←mul_sum] using squares
  simp only [identity,block_sum]
  apply summed.trans
  rw [sum_congr rfl evaluate,sum_add_distrib,←mul_sum,←sum_mul,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left sqcost (Nat.cast_nonneg X),costly,shortCost]

#print axioms variance
end
end Erdos708.DenseVariance
