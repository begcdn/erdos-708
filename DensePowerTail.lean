module

public import DenseVariance

@[expose] public section

namespace Erdos708.DensePowerTail
open Finset DivisorIntervalTransfer SparsePairTransfer DenseVariance
noncomputable section

/-- Reference cost of dropping copies beyond exponent K at a single prime. -/
theorem copies (p K X : ℕ) (hp : Nat.Prime p) :
    block (fun n => ((n.factorization p - K : ℕ):ℝ)) 0 X ≤
      X/((p:ℝ)^K*(p-1)) := by
  let hit := fun j n => mult (p^(K+j+1)) n
  have decomp (n : ℕ) (nz : n ≠ 0) (le : n ≤ X) :
      ((n.factorization p-K:ℕ):ℝ) = ∑ j ∈ range X, hit j n := by
    have val := Nat.factorization_le_of_le_pow (p:=p) (le.trans (Nat.lt_pow_self hp.one_lt).le)
    have eqn : (range X).filter (fun j => p^(K+j+1) ∣ n) = range (n.factorization p-K) := by
      ext j
      simp only [mem_filter,mem_range,hp.pow_dvd_iff_le_factorization nz]
      omega
    simp [hit,mult,eqn]
  have hd : block (fun n => ((n.factorization p-K:ℕ):ℝ)) 0 X =
      ∑ j ∈ range X, block (hit j) 0 X := by
    unfold block
    rw [sum_comm]
    exact sum_congr rfl fun k hk => decomp _ (by omega) (by have := mem_range.mp hk; omega)
  let u := fun j : ℕ => (X:ℝ)/((p:ℝ)^(K+j)*(p-1))
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have bound (j : ℕ) : block (hit j) 0 X ≤ u j-u (j+1) := by
    change block (fun n => if p^(K+j+1) ∣ n then (1:ℝ) else 0) 0 X ≤ _
    rw [initial_block,mul_one]
    have upper := Nat.cast_div_le (α:=ℝ) (m:=X) (n:=p^(K+j+1))
    apply upper.trans_eq
    push_cast
    simp only [u,←Nat.add_assoc,pow_succ]
    field_simp [ne_of_gt pp,ne_of_gt (sub_pos.mpr pp)]
  rw [hd]
  apply (sum_le_sum (fun j _ => bound j)).trans
  have tel (n : ℕ) : (∑ j ∈ range n, (u j-u (j+1))) = u 0-u n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  rw [tel]
  have nn : 0 ≤ u X := by dsimp [u]; positivity
  simpa only [u,Nat.add_zero] using sub_le_self (u 0) nn

/-- Summing repeat copies for any pool above Y costs at most X/Y. -/
theorem repeats (P : Finset ℕ) (X Y : ℕ) (pos : 0 < Y)
    (pool : ∀ p ∈ P, Nat.Prime p ∧ Y < p ∧ p ≤ X) :
    ∑ p ∈ P, block (fun n => ((n.factorization p-1:ℕ):ℝ)) 0 X ≤ (X:ℝ)/Y := by
  let u := fun j : ℕ => (X:ℝ)/(Y+j)
  let indices := P.image (fun p => p-(Y+1))
  have reconstruct (p) (h : p ∈ P) : Y+(p-(Y+1))+1 = p := by have := (pool p h).2.1; omega
  have term (p) (h : p ∈ P) : block (fun n => ((n.factorization p-1:ℕ):ℝ)) 0 X ≤
      u (p-(Y+1))-u (p-(Y+1)+1) := by
    apply (copies p 1 X (pool p h).1).trans_eq
    set j := p-(Y+1)
    have r : (p:ℝ)=Y+j+1 := by exact_mod_cast (reconstruct p h).symm
    simp only [u,Nat.cast_add,Nat.cast_one,pow_one,r,add_sub_cancel_right]
    have h0 : 0 < (Y:ℝ)+j := by positivity
    field_simp
    ring
  have ins : indices ⊆ range X := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have := pool p hp
    exact mem_range.mpr (by omega)
  calc
    _ ≤ ∑ p ∈ P, (u (p-(Y+1))-u (p-(Y+1)+1)) := sum_le_sum term
    _ = ∑ j ∈ indices, (u j-u (j+1)) := by
      unfold indices; rw [sum_image]
      intro a ha b hb eq
      exact (reconstruct a ha).symm.trans ((congrArg (fun j => Y+j+1) eq).trans (reconstruct b hb))
    _ ≤ ∑ j ∈ range X, (u j-u (j+1)) := sum_le_sum_of_subset_of_nonneg ins (by
      intro j _ _
      apply sub_nonneg.mpr
      unfold u
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      push_cast; linarith)
    _ ≤ _ := by
      have tel (n : ℕ) : (∑ j ∈ range n, (u j-u (j+1))) = u 0-u n := by
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ,ih]; ring
      rw [tel]; dsimp [u]; simp only [Nat.cast_zero,add_zero]
      linarith [show 0 ≤ (X:ℝ)/(Y+X) by positivity]

#print axioms repeats
end
end Erdos708.DensePowerTail
