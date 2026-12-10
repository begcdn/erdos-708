module

public import SmoothBandModel

@[expose] public section

namespace Erdos708.SmoothBandExpansion
open SmoothBandModel SmoothBandSieve Finset
noncomputable section

private theorem shift (xs : List ℝ) (f : ℕ → ℝ) (n : ℕ) :
    avg xs f (n+1) = avg xs (fun j => f (j+1)) n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [avg,ih n,ih (n+1)]

private theorem add (xs : List ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    avg xs (fun j => f j+g j) n = avg xs f n + avg xs g n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [avg,ih]; ring

private theorem const_avg (xs : List ℝ) (c : ℝ) (n : ℕ) : avg xs (fun _ => c) n = c := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [avg,ih]; ring

def monomials (F : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  ∑ S ∈ F.powersetCard j, ∏ p ∈ S, w p

private theorem insert_degree (F : Finset ℕ) (w : ℕ → ℝ) (p j : ℕ) (hp : p ∉ F) :
    monomials (insert p F) w (j+1) = monomials F w (j+1) + w p * monomials F w j := by
  have fresh {i : ℕ} {S : Finset ℕ} (mem : S ∈ F.powersetCard i) : p ∉ S :=
    fun h => hp ((mem_powersetCard.mp mem).1 h)
  unfold monomials
  rw [powersetCard_succ_insert hp,sum_union]
  · rw [sum_image,mul_sum]
    · congr 1
      exact sum_congr rfl (fun S h => prod_insert (fresh h))
    · intro A ha B hb eqn
      simpa [fresh ha,fresh hb] using congrArg (fun T : Finset ℕ => T.erase p) eqn
  · apply disjoint_left.mpr
    intro A h h'
    obtain ⟨S,_,rfl⟩ := mem_image.mp h'
    exact fresh h (mem_insert_self ..)

theorem expected_degree (ps : List ℕ) (w : ℕ → ℝ) (distinct : ps.Nodup) (j : ℕ) :
    avg (ps.map w) (fun n => (n.choose j:ℝ)) 0 = monomials ps.toFinset w j := by
  induction ps generalizing j with
  | nil =>
    cases j with
    | zero => simp [avg,monomials]
    | succ j =>
      have eqn : (∅ : Finset ℕ).powersetCard (j+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [avg,monomials,eqn]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    cases j with
    | zero => simp [Nat.choose_zero_right,const_avg,monomials]
    | succ j =>
      simp only [List.map_cons,avg,List.toFinset_cons]
      rw [insert_degree _ _ _ _ (by simpa using fresh),shift _ _ 0]
      have pascal : (fun n => ((n+1).choose (j+1):ℝ)) =
          (fun n => (n.choose j:ℝ)+(n.choose (j+1):ℝ)) := by
        funext n; simp [Nat.choose_succ_succ]
      rw [pascal,add,ih tail j,ih tail (j+1)]
      ring

private theorem avg_sum (xs : List ℝ) (f : ℕ → ℕ → ℝ) (J : Finset ℕ) (n : ℕ) :
    avg xs (fun m => ∑ j ∈ J, f j m) n = ∑ j ∈ J, avg xs (f j) n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [avg,ih,mul_sum,sum_add_distrib]

theorem expected_upper (ps : List ℕ) (w : ℕ → ℝ) (distinct : ps.Nodup) (k : ℕ) :
    upperMean (ps.map w) k =
      ∑ j ∈ range (2*k+1), (-1:ℝ)^j * monomials ps.toFinset w j := by
  unfold upperMean upper
  push_cast
  rw [avg_sum]
  apply sum_congr rfl
  intro j _
  rw [scale,expected_degree _ _ distinct]

open SparsePairTransfer

theorem product_hits (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, mult p n) = mult (∏ p ∈ S, p) n := by
  by_cases all : ∀ p ∈ S, p ∣ n
  · have dvd := prod_primes_dvd n (fun p pm => (hp p pm).prime) all
    rw [show mult (∏ p ∈ S, p) n = 1 by simp [mult,dvd]]
    exact prod_eq_one (fun p pm => by simp [mult,all p pm])
  · push Not at all
    obtain ⟨p,pm,no⟩ := all
    have nd : ¬(∏ q ∈ S, q) ∣ n := fun h => no ((dvd_prod_of_mem id pm).trans h)
    rw [prod_eq_zero pm (by simp [mult,no])]
    simp [mult,nd]

theorem deterministic (ps : List ℕ) (n m : ℕ) (f : ℕ → ℝ) :
    avg (ps.map (fun p => mult p n)) f m =
      f (m+(ps.filter (fun p => decide (p ∣ n))).length) := by
  induction ps generalizing m with
  | nil => simp [avg]
  | cons p ps ih =>
    simp only [List.map_cons,avg,ih]
    by_cases hit : p ∣ n <;> simp [mult,hit,Nat.add_assoc,Nat.add_comm]

/-- The identical subset expansion evaluates the binomial count on actual
integers and the reciprocal divisors in the independent model. -/
theorem degree_transfer (ps : List ℕ) (distinct : ps.Nodup)
    (hp : ∀ p ∈ ps, Nat.Prime p) (j n : ℕ) :
    (((ps.filter (fun p => decide (p ∣ n))).length.choose j : ℕ):ℝ) =
      ∑ S ∈ ps.toFinset.powersetCard j, mult (∏ p ∈ S, p) n ∧
    avg (ps.map (fun p : ℕ => (1:ℝ)/p)) (fun a => (a.choose j:ℝ)) 0 =
      ∑ S ∈ ps.toFinset.powersetCard j, (1:ℝ)/(∏ p ∈ S, p : ℕ) := by
  constructor
  · have eqn := expected_degree ps (fun p => mult p n) distinct j
    rw [deterministic] at eqn
    simp only [zero_add] at eqn
    apply eqn.trans
    exact sum_congr rfl fun S hm => product_hits S
      (fun p pm => hp p (List.mem_toFinset.mp ((mem_powersetCard.mp hm).1 pm))) n
  · rw [expected_degree ps _ distinct]
    unfold monomials
    apply sum_congr rfl
    intro S _
    simp [div_eq_mul_inv]

open DivisorIntervalTransfer

theorem quotient_hit (s d n : ℕ) (hs : 0<s) :
    mult s n * mult d (n/s) = mult (s*d) n := by
  by_cases h : s ∣ n
  · obtain ⟨m,rfl⟩ := h
    simp [mult,Nat.mul_div_cancel_left _ hs,Nat.mul_dvd_mul_iff_left hs]
  · have no : ¬s*d ∣ n := fun hsd => h (dvd_trans (dvd_mul_right s d) hsd)
    simp [mult,h,no]

/-- Uniform transfer for a whole degree on the quotient by s, allowing s
to share primes with the band. Each retained subset costs at most one. -/
theorem degree_discrepancy (ps : List ℕ) (distinct : ps.Nodup)
    (hp : ∀ p ∈ ps, Nat.Prime p) (j s shift H : ℕ) (hs : 0<s) :
    |block (fun n => mult s n * ((ps.filter (fun p => decide (p ∣ n/s))).length.choose j:ℝ)) shift H -
      ((H:ℝ)/s)*avg (ps.map (fun p : ℕ => (1:ℝ)/p)) (fun a => (a.choose j:ℝ)) 0| ≤
      (ps.toFinset.powersetCard j).card := by
  let J := ps.toFinset.powersetCard j
  let d := fun S : Finset ℕ => ∏ p ∈ S, p
  have one (n) := (degree_transfer ps distinct hp j (n/s)).1
  have expected := (degree_transfer ps distinct hp j 0).2
  have expand : block (fun n => mult s n * ((ps.filter (fun p => decide (p ∣ n/s))).length.choose j:ℝ)) shift H =
      ∑ S ∈ J, block (mult (s*d S)) shift H := by
    simp only [block,one,mul_sum,quotient_hit _ _ _ hs]
    rw [sum_comm]
  rw [expand,expected,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ J, (1:ℝ) := by
      apply sum_le_sum
      intro S hm
      have pp : 0 < d S := prod_pos (fun p pm => (hp p
        (List.mem_toFinset.mp ((mem_powersetCard.mp hm).1 pm))).pos)
      have single := mult_mean (s*d S) shift H (Nat.mul_pos hs pp)
      simpa [d,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using single
    _ = _ := by simp [J]

#print axioms degree_discrepancy
#print axioms degree_transfer
#print axioms expected_degree
#print axioms expected_upper
end
end Erdos708.SmoothBandExpansion
