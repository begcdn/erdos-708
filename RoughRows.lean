module

public import ClassSingleton
public import ThinClass
public import DensePowerTail

@[expose] public section

namespace Erdos708.RoughRows
open Finset OversizedPartner SparsePairTransfer ClassSingleton ConditionalRows
open SmoothClassError
noncomputable section

def shortRows (Q : Finset ℕ) (Z X : ℕ) := Q.filter fun p => p*Z≤X

def hits (Q : Finset ℕ) (n : ℕ) := Q.filter fun p => p ∣ n

def distinct (Q : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) := ∑ p ∈ hits Q n,z p

def extra (Q : Finset ℕ) (n : ℕ) := ∑ p ∈ Q,((n.factorization p-1:ℕ):ℝ)

/-- If a rough base fails the long-row cutoff, it is the only rough base
on its source. This also identifies exactly when every distinct price can be transferred. -/
theorem dichotomy (Q : Finset ℕ) (Z X n : ℕ) (pos : 0<n) (fit : n≤X)
    (qp : ∀ p ∈ Q, Nat.Prime p ∧ Z≤p) :
    hits Q n = hits (shortRows Q Z X) n ∨ ∃ p ∈ Q, hits Q n={p} := by
  classical
  by_cases all : ∀ p ∈ hits Q n,p*Z≤X
  · left
    ext p
    simp only [hits,shortRows,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,all p (mem_filter.mpr h)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  · push Not at all
    obtain ⟨p,pm,out⟩ := all
    obtain ⟨pq,dv⟩ := mem_filter.mp pm
    refine Or.inr ⟨p,pq,eq_singleton_iff_unique_mem.mpr ⟨pm,?_⟩⟩
    intro q qm
    by_contra ne
    obtain ⟨qq,dq⟩ := mem_filter.mp qm
    have cop := (Nat.coprime_primes (qp p pq).1 (qp q qq).1).mpr (Ne.symm ne)
    have size := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd dv dq)
    exact out.not_ge ((Nat.mul_le_mul_left p (qp q qq).2).trans (size.trans fit))

theorem prices (Q : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) (pos : 0<n)
    (qp : ∀ p ∈ Q,Nat.Prime p) (hz : ∀ p ∈ Q,0≤z p ∧ z p≤1) :
    distinct Q z n ≤ price Q z n ∧ price Q z n ≤ distinct Q z n+extra Q n := by
  unfold distinct hits price extra
  rw [sum_filter,←sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro p pm <;> split_ifs with dv
  · have h := ((qp p pm).dvd_iff_one_le_factorization pos.ne').mp dv
    simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast h : (1:ℝ)≤n.factorization p) (hz p pm).1
  · exact mul_nonneg (hz p pm).1 (Nat.cast_nonneg _)
  · have h := ((qp p pm).dvd_iff_one_le_factorization pos.ne').mp dv
    rw [Nat.cast_sub h,Nat.cast_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hz p pm).2)
      (sub_nonneg.mpr (by exact_mod_cast h : (1:ℝ)≤n.factorization p))]
  · simp [Nat.factorization_eq_zero_of_not_dvd dv]

theorem extras (Q A : Finset ℕ) (Z X : ℕ) (zp : 0<Z) (sub : A⊆range X)
    (qp : ∀ p ∈ Q, Nat.Prime p ∧ Z<p ∧ p≤X) :
    ∑ k ∈ A,extra Q (k+1) ≤ (X:ℝ)/Z := by
  have inc := sum_le_sum_of_subset_of_nonneg (f:=fun k => extra Q (k+1)) sub
    (fun k _ _ => sum_nonneg (fun p (_ : p∈Q) => Nat.cast_nonneg _))
  apply inc.trans
  unfold extra
  rw [sum_comm]
  simpa [DivisorIntervalTransfer.block] using DensePowerTail.repeats Q X Z zp qp

/-- Direct transfer of the total distinct charge on the actual long rows.
There is no primality assumption on the translated target integer. -/
theorem transfer (P Q : Finset ℕ) (w : ℕ → ℝ) (Y Z s X : ℕ) (L : ℝ)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (large : 100≤L) (hy : 2≤Y) (zp : 0<Z)
    (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y) (qp : ∀ p ∈ Q, Nat.Prime p ∧ p∉P)
    (ww : ∀ p ∈ Q,0≤w p ∧ w p≤1) (room : 100*L*Real.log Y≤Real.log Z) :
    let cost := fun t => ∑ k ∈ range X, if part P (t+k+1) ∈ B then distinct (shortRows Q Z X) w (t+k+1) else 0
    cost 0 ≤ cost s + 2*Real.exp (-4*L)*X*reciprocal Q+4*((X:ℝ)/Z) := by
  intro cost
  let F := shortRows Q Z X
  let C := fun n => part P n ∈ B
  have incl : F⊆Q := filter_subset ..
  have cnt := ClassSingleton.transfer P F Y s X L B w large hy pp
    (fun p pm => qp p (incl pm)) (fun p pm => ww p (incl pm)) (by
      intro p pm t _
      apply room.trans (Real.log_le_log (by exact_mod_cast zp) ?_)
      exact_mod_cast ThinClass.shift_length p Z t X (qp p (incl pm)).1.pos (mem_filter.mp pm).2)
  have eqn (t) : ∑ p ∈ F,w p*((classSites C p t X).card:ℝ) = cost t := incidence C F w t X
  change (∑ p ∈ F,_) ≤ (∑ p ∈ F,_)+_+_ at cnt
  rw [eqn,eqn] at cnt
  have massLe : reciprocal F≤reciprocal Q := sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => by positivity
  have c : F.card≤X/Z := by
    have fits : F⊆Icc 1 (X/Z) := fun p pm =>
      mem_Icc.mpr ⟨(qp p (incl pm)).1.pos,(Nat.le_div_iff_mul_le zp).mpr (mem_filter.mp pm).2⟩
    simpa using card_le_card fits
  have cc := (by exact_mod_cast c : (F.card:ℝ)≤(X/Z:ℕ)).trans (Nat.cast_div_le (α:=ℝ))
  exact cnt.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left massLe (by positivity)))
    (mul_le_mul_of_nonneg_left cc (by norm_num)))

#print axioms dichotomy
#print axioms prices
#print axioms extras
#print axioms transfer
end
end Erdos708.RoughRows
