module

public import ClippingTransfer
public import ControllingPair

@[expose] public section

namespace Erdos708.OrderedRows
open Finset HalfSample SparsePairTransfer OversizedPartner DivisorIntervalTransfer

noncomputable def atom (z : ℕ → ℝ) (p j : ℕ) := min 1 (z p * j)

/-- Restricting a level test to exact exponents identifies the actual atom on a hit. -/
theorem exact_factor {p j e n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) (cop : p.Coprime e)
    (div : p^j*e ∣ n) (exc : ¬(p^j*e)*p ∣ n) : n.factorization p = j := by
  have lo := (hp.pow_dvd_iff_le_factorization hn).mp (dvd_trans (dvd_mul_right ..) div)
  by_contra! ne
  have extra := (hp.pow_dvd_iff_le_factorization hn).mpr (show j+1 ≤ n.factorization p by omega)
  obtain ⟨m,hm⟩ := div
  rw [hm,pow_succ,Nat.mul_assoc] at extra
  have h := cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos j)).mp extra)
  exact exc (hm ▸ Nat.mul_dvd_mul_left _ h)

noncomputable def credit (F : ℕ → Finset ℕ) (p j : ℕ → ℕ) (z : ℕ → ℝ)
    (s X Q k : ℕ) := rowCredit (F Q)
      (fun i => hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)))
      (fun i => rowSites (Q*i) (p i) (p Q) s X) k

/-- Summing the maxima across pivot rows spends the site's clipped hinge only once. -/
theorem target_budget (P : Finset ℕ) (F : ℕ → Finset ℕ) (p j : ℕ → ℕ) (z : ℕ → ℝ)
    (s X N k : ℕ) (hz : ∀ b ∈ P, 0 ≤ z b)
    (pairs : ∀ Q < N, ∀ i ∈ F Q, i < Q ∧ p i ∈ P ∧ p Q ∈ P ∧
      Nat.Prime (p i) ∧ Nat.Prime (p Q) ∧ (p i).Coprime (p Q) ∧
      i = (p i)^(j i) ∧ Q = (p Q)^(j Q)) :
    ∑ Q ∈ range N, credit F p j z s X Q k ≤ hinge 1 (clipped P z (s+k+1)) := by
  classical
  let n := s+k+1
  let value := fun b : ℕ => atom z b (n.factorization b)
  let full := fun b : ℕ => b^(n.factorization b)
  let priceAt := fun Q : ℕ => ∑ b ∈ P, if full b = Q then value b else 0
  have nn (b) (hb : b ∈ P) : 0 ≤ value b := le_min (by norm_num) (mul_nonneg (hz b hb) (Nat.cast_nonneg _))
  have part (Q b) (hb : b ∈ P) (eqn : full b = Q) : value b ≤ priceAt Q := by
    have h := single_le_sum (f:=fun c => if full c = Q then value c else 0)
      (fun c hc => by split_ifs <;> first | exact le_rfl | solve_by_elim) hb
    simpa only [eqn,if_true] using h
  have pn (Q) : 0 ≤ priceAt Q := sum_nonneg fun b hb => by split_ifs <;> first | exact le_rfl | solve_by_elim
  have total : ∑ Q ∈ range N, priceAt Q ≤ clipped P z n := by
    unfold priceAt
    rw [sum_comm]
    apply sum_le_sum
    intro b hb
    simpa [eq_comm, value,atom] using
      (show (if full b ∈ range N then value b else 0) ≤ value b by split_ifs <;> first | exact le_rfl | solve_by_elim)
  apply le_trans _ (max_le_max_right 0 (sub_le_sub_right total 1))
  apply ordered_credit 1 priceAt _ N (fun Q _ => pn Q) _ (by norm_num)
  intro Q hQ
  let earlier := ∑ t ∈ range Q, priceAt t
  have en : 0 ≤ earlier := sum_nonneg fun t _ => pn t
  refine ⟨min 1 earlier,min_le_right ..,min_le_left ..,?_⟩
  apply sup'_le (insert_nonempty ..)
  intro v hv
  rcases mem_insert.mp hv with h | h
  · rw [h]; exact le_max_right .. 
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hi,hit⟩ := mem_filter.mp hi
  obtain ⟨lt,ib,qb,ip,qp,cop,ie,qe⟩ := pairs Q hQ i hi
  obtain ⟨div,ei,eqn⟩ := (mem_filter.mp hit).2
  have hn : n ≠ 0 := by dsimp [n]; omega
  have exi : n.factorization (p i) = j i := by
    apply exact_factor ip hn (e:=Q)
    · rw [qe]; exact cop.pow_right _
    · simpa only [←ie,mul_comm i Q] using div
    · simpa only [←ie,mul_comm i Q] using ei
  have exq : n.factorization (p Q) = j Q := by
    apply exact_factor qp hn (e:=i)
    · rw [ie]; exact cop.symm.pow_right _
    · simpa only [←qe] using div
    · simpa only [←qe] using eqn
  have pi := part i (p i) ib (by simpa only [full,exi] using ie.symm)
  have pq := part Q (p Q) qb (by simpa only [full,exq] using qe.symm)
  have pre : priceAt i ≤ earlier := single_le_sum (fun t _ => pn t) (mem_range.mpr lt)
  simp only [value,exi,exq] at pi pq
  apply max_le_max_right
  apply sub_le_sub_right
  exact add_le_add (le_min (min_le_left ..) (pi.trans pre)) pq

/-- A witnessed pair in a sparse row pays the retained input up to a fixed loss.
The relative row error is converted using only the retained source budget. -/
theorem assemble (P A : Finset ℕ) (F : ℕ → Finset ℕ) (p j : ℕ → ℕ) (z : ℕ → ℝ)
    (s X N : ℕ) (l η loss B : ℝ) (hl : 0 ≤ l) (hη : 0 ≤ η) (small : η < 1/512)
    (hz : ∀ b ∈ P, 0 ≤ z b) (sub : A ⊆ range X)
    (pairs : ∀ Q < N, ∀ i ∈ F Q, i < Q ∧ p i ∈ P ∧ p Q ∈ P ∧
      Nat.Prime (p i) ∧ Nat.Prime (p Q) ∧ (p i).Coprime (p Q) ∧
      i = (p i)^(j i) ∧ Q = (p Q)^(j Q))
    (geometry : ∀ Q < N, (F Q).Nonempty → 0 < Q ∧ ∃ U : ℝ, U^2 ≤ (X:ℝ)/Q ∧
      U ≤ η*((X:ℝ)/Q) ∧ (∀ i ∈ F Q, (i:ℝ) ≤ U ∧ (1:ℝ)/i ≤ 1/64) ∧
      ((((F Q).filter (fun i => l < hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)))).biUnion
        (fun i => rowSites (Q*i) (p i) (p Q) s X)).card:ℝ) ≤ η*((X:ℝ)/Q))
    (witness : ∀ k ∈ A, hinge 2 (clipped P z (k+1)) ≤ loss ∨
      ∃ Q < N, ∃ i ∈ F Q, k ∈ rowSites (Q*i) (p i) (p Q) 0 X ∧
        hinge 2 (clipped P z (k+1)) ≤ loss +
          hinge l (hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q))))
    (budget : ∑ k ∈ A, hinge 2 (clipped P z (k+1)) ≤ B) (loss_nn : 0 ≤ loss) :
    ∑ k ∈ A, hinge 2 (clipped P z (k+1)) ≤ block (fun n => hinge 1 (clipped P z n)) s X +
      loss*A.card + 144*η*B := by
  classical
  let C := fun t Q k => hinge l (credit F p j z t X Q k)
  have cn (t Q k) : 0 ≤ C t Q k := le_max_right .. 
  have row (Q) (hQ : Q < N) : ∑ k ∈ range X, C 0 Q k ≤
      (1+144*η)*∑ k ∈ range X, C s Q k := by
    by_cases ne : (F Q).Nonempty
    · obtain ⟨i,hi⟩ := ne
      obtain ⟨pos,U,cap,short,sizes,thin⟩ := geometry Q hQ ⟨i,hi⟩
      by_cases xp : 0 < X
      swap
      · have zero : X = 0 := by omega
        simp [zero]
      have data := fun i hi => pairs Q hQ i hi
      exact transfer_row_credit (F Q) p j _ (p Q) Q s X pos (data i hi).2.2.2.2.1
        (fun i h => (data i h).2.2.2.1) (fun i h => (data i h).2.2.2.2.2.2.1)
        (fun i h => (data i h).2.2.2.2.2.1) _ U η l rfl (by positivity) cap short hη small hl sizes thin
    · simp [C,credit,rowCredit,not_nonempty_iff_eq_empty.mp ne,hinge,hl]
  have src : ∑ k ∈ A, hinge 2 (clipped P z (k+1)) ≤ loss*A.card +
      ∑ Q ∈ range N, ∑ k ∈ range X, C 0 Q k := by
    rw [sum_comm]
    have point (k) (hk : k ∈ A) : hinge 2 (clipped P z (k+1)) ≤ loss + ∑ Q ∈ range N, C 0 Q k := by
      rcases witness k hk with h | ⟨Q,hQ,i,hi,hit,paid⟩
      · linarith [sum_nonneg (s:=range N) (fun Q _ => cn 0 Q k)]
      have mem : hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)) ∈
          insert 0 (((F Q).filter (fun i => k ∈ rowSites (Q*i) (p i) (p Q) 0 X)).image
          (fun i => hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q)))) :=
        mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hit⟩))
      have bound := le_sup' id mem
      have b : hinge l (hinge 1 (atom z (p i) (j i) + atom z (p Q) (j Q))) ≤ C 0 Q k :=
        max_le_max_right 0 (sub_le_sub_right bound l)
      exact paid.trans (add_le_add_right (b.trans (single_le_sum (fun Q _ => cn 0 Q k) (mem_range.mpr hQ))) loss)
    have h := sum_le_sum point
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)] at h
    exact h.trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => sum_nonneg (fun Q _ => cn 0 Q k))) _)
  have tgt : ∑ Q ∈ range N, ∑ k ∈ range X, C s Q k ≤ block (fun n => hinge 1 (clipped P z n)) s X := by
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    apply le_trans _ (target_budget P F p j z s X N k hz pairs)
    apply sum_le_sum
    intro Q _
    have nonneg : 0 ≤ credit F p j z s X Q k := le_sup' id (mem_insert_self ..)
    exact max_le (by linarith) nonneg
  have rows := sum_le_sum (fun Q h => row Q (mem_range.mp h))
  rw [←mul_sum] at rows
  have cmp := src.trans (add_le_add_right (rows.trans (mul_le_mul_of_nonneg_left tgt (by linarith))) _)
  by_cases h : block (fun n => hinge 1 (clipped P z n)) s X ≤ B
  · linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 144*η)]
  · linarith [mul_nonneg loss_nn (Nat.cast_nonneg A.card),
      mul_nonneg (by linarith : 0 ≤ 144*η) (show 0 ≤ B from (sum_nonneg (fun k _ => le_max_right ..)).trans budget)]

/-- The measured sparsity of the saturated pivot row bounds all partner level tests. -/
theorem level_inside (P F : Finset ℕ) (p j : ℕ → ℕ) (z : ℕ → ℝ) (s X Q : ℕ)
    (l : ℝ) (hl : 0 ≤ l) (hz : ∀ b ∈ P, 0 ≤ z b) (qp : Nat.Prime (p Q))
    (qm : p Q ∈ P) (qe : Q = (p Q)^(j Q))
    (partners : ∀ i ∈ F, p i ∈ P ∧ Nat.Prime (p i) ∧ (p i).Coprime (p Q) ∧ i = (p i)^(j i)) :
    (F.filter (fun i => l < hinge 1 (atom z (p i) (j i)+atom z (p Q) (j Q)))).biUnion
      (fun i => rowSites (Q*i) (p i) (p Q) s X) ⊆ exactRow P z (p Q) (j Q) s X := by
  intro k hk
  obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hk
  obtain ⟨hi,gt⟩ := mem_filter.mp hi
  obtain ⟨im,ip,cop,ie⟩ := partners i hi
  have ai : atom z (p i) (j i) ≤ clipped P z i := by
    have h := single_le_sum (f:=fun b => min 1 (z b * i.factorization b))
      (fun b hb => le_min (by norm_num) (mul_nonneg (hz b hb) (Nat.cast_nonneg _))) im
    have ex : i.factorization (p i) = j i := by
      calc
        _ = ((p i)^(j i)).factorization (p i) := congrArg (fun m : ℕ => m.factorization (p i)) ie
        _ = _ := by rw [ip.factorization_pow,Finsupp.single_eq_same]
    simpa only [atom,clipped,ex] using h
  have heavy : 1 < atom z (p Q) (j Q) + clipped P z i := by
    unfold hinge at gt
    rcases lt_max_iff.mp gt with h | h
    · linarith
    · linarith
  have sub := saturated_hits P z hz (p Q) (j Q) s X i qp qm (ie ▸ pow_pos ip.pos _)
    (by rw [ie]; exact cop.symm.pow_right _) heavy
  apply sub
  obtain ⟨hk,div,_,exactQ⟩ := mem_filter.mp hit
  exact mem_filter.mpr ⟨hk,by simpa only [←qe] using div,by simpa only [←qe] using exactQ⟩

#print axioms level_inside

/-- Two distinct full powers of a reference input realize the exact pair test,
with the numerical powers themselves indexing their unique bases and exponents. -/
theorem source_hit (k X p q : ℕ) (hk : k < X)
    (hp : p ∈ (k+1).primeFactors) (hq : q ∈ (k+1).primeFactors) (ne : p ≠ q) :
    let i := ControllingPair.full (k+1) p
    let Q := ControllingPair.full (k+1) q
    i.minFac = p ∧ Q.minFac = q ∧ i.factorization p = (k+1).factorization p ∧
      Q.factorization q = (k+1).factorization q ∧ k ∈ rowSites (Q*i) p q 0 X := by
  let n := k+1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have atom_data (b) (hb : b ∈ n.primeFactors) :
      (ControllingPair.full n b).minFac = b ∧
      (ControllingPair.full n b).factorization b = n.factorization b ∧
      ControllingPair.full n b ∣ n ∧ ¬ControllingPair.full n b * b ∣ n := by
    obtain ⟨bp,div,_⟩ := Nat.mem_primeFactors.mp hb
    have pos := (bp.dvd_iff_one_le_factorization hn).mp div
    exact ⟨bp.pow_minFac (by omega),by simp [ControllingPair.full,bp.factorization_pow],
      (bp.pow_dvd_iff_le_factorization hn).mpr le_rfl,
      by simpa [ControllingPair.full,←pow_succ] using Nat.pow_succ_factorization_not_dvd hn bp⟩
  obtain ⟨ip,ie,idvd,iex⟩ := atom_data p hp
  obtain ⟨qp,qe,qdvd,qex⟩ := atom_data q hq
  let i := ControllingPair.full n p
  let Q := ControllingPair.full n q
  have cop : Q.Coprime i := Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hq)
    (Nat.prime_of_mem_primeFactors hp) ne.symm
  have exi : i*p ∣ (Q*i)*p := by exact mul_dvd_mul_right (dvd_mul_left i Q) p
  have exq : Q*q ∣ (Q*i)*q := by exact mul_dvd_mul_right (dvd_mul_right Q i) q
  refine ⟨ip,qp,ie,qe,mem_filter.mpr ⟨mem_range.mpr hk,?_⟩⟩
  simpa only [Nat.zero_add] using (show exactHit (Q*i) p q n from
    ⟨cop.mul_dvd_of_dvd_of_dvd qdvd idvd,fun h => iex (dvd_trans exi h),fun h => qex (dvd_trans exq h)⟩)

/-- Keep precisely those source labels for which the small, sparse alternative is
available. The full-power witnesses then supply the hypothesis of assemble
with per-input allowance 2ε when the row credits are truncated at ε. -/
theorem retained_witness (P : Finset ℕ) (F : ℕ → Finset ℕ) (z : ℕ → ℝ)
    (X k : ℕ) (hk : k < X) (ε : ℝ) (he : 0 ≤ ε)
    (pay : 2+2*ε < clipped P z (k+1) →
      ∃ p ∈ (k+1).primeFactors, ∃ q ∈ (k+1).primeFactors, p ≠ q ∧
        ControllingPair.full (k+1) p ∈ F (ControllingPair.full (k+1) q) ∧
        clipped P z (k+1)-2-ε ≤ ControllingPair.atomPrice z (k+1) p +
          ControllingPair.atomPrice z (k+1) q - 1) :
    hinge 2 (clipped P z (k+1)) ≤ 2*ε ∨
    ∃ Q < X+1, ∃ i ∈ F Q, k ∈ rowSites (Q*i) i.minFac Q.minFac 0 X ∧
      hinge 2 (clipped P z (k+1)) ≤ 2*ε +
        hinge ε (hinge 1 (atom z i.minFac (i.factorization i.minFac) +
          atom z Q.minFac (Q.factorization Q.minFac))) := by
  by_cases hi : 2+2*ε < clipped P z (k+1)
  swap
  · left; apply max_le <;> linarith
  obtain ⟨p,hp,q,hq,ne,hm,paid⟩ := pay hi
  let n := k+1
  let Q := ControllingPair.full n q
  let i := ControllingPair.full n p
  obtain ⟨ib,qb,ie,qe,hit⟩ := source_hit k X p q hk hp hq ne
  change i.minFac = p at ib
  change Q.minFac = q at qb
  have div : Q ∣ n := ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization
    (by dsimp [n]; omega : n ≠ 0)).mpr le_rfl
  have le := Nat.le_of_dvd (by dsimp [n]; omega : 0 < n) div
  refine Or.inr ⟨Q,by dsimp [n] at le; omega,i,hm,?_,?_⟩
  · simpa only [ib,qb] using hit
  · rw [ib,qb,ie,qe]
    change clipped P z (k+1)-2-ε ≤ atom z p ((k+1).factorization p) +
      atom z q ((k+1).factorization q) - 1 at paid
    unfold hinge
    grind

#print axioms retained_witness

/-- The small-partner product test and a lower bound on the partner power
give a single geometric cutoff for every level in the row. -/
theorem regular_geometry (P F : Finset ℕ) (p j : ℕ → ℕ) (z : ℕ → ℝ)
    (s X Q : ℕ) (l η : ℝ) (hl : 0 ≤ l) (hη : 0 ≤ η) (hz : ∀ b ∈ P, 0 ≤ z b)
    (qp : Nat.Prime (p Q)) (qm : p Q ∈ P) (qe : Q = (p Q)^(j Q))
    (partners : ∀ i ∈ F, p i ∈ P ∧ Nat.Prime (p i) ∧ (p i).Coprime (p Q) ∧ i = (p i)^(j i))
    (fit : ∀ i ∈ F, Q*i*i ≤ X ∧ 64 ≤ i ∧ 1 ≤ η*i)
    (ne : F.Nonempty) (sparse : ((exactRow P z (p Q) (j Q) s X).card:ℝ) ≤ η*((X:ℝ)/Q)) :
    0 < Q ∧ ∃ U : ℝ, U^2 ≤ (X:ℝ)/Q ∧ U ≤ η*((X:ℝ)/Q) ∧
      (∀ i ∈ F, (i:ℝ) ≤ U ∧ (1:ℝ)/i ≤ 1/64) ∧
      (((F.filter (fun i => l < hinge 1 (atom z (p i) (j i)+atom z (p Q) (j Q)))).biUnion
        (fun i => rowSites (Q*i) (p i) (p Q) s X)).card:ℝ) ≤ η*((X:ℝ)/Q) := by
  have pos : 0 < Q := qe ▸ pow_pos qp.pos _
  let H := (X:ℝ)/Q
  have hn : 0 ≤ H := by dsimp [H]; positivity
  have sq := Real.sq_sqrt hn
  have sizes (i) (hi : i ∈ F) : (i:ℝ) ≤ Real.sqrt H := by
    have fit' : (Q:ℝ)*i*i ≤ X := by exact_mod_cast (fit i hi).1
    have h : (i:ℝ)^2 ≤ H := (le_div_iff₀ (by exact_mod_cast pos : (0:ℝ)<Q)).mpr (by linarith only [fit'])
    exact (Real.le_sqrt (Nat.cast_nonneg _) hn).mpr h
  obtain ⟨i,hi⟩ := ne
  have h1 := (fit i hi).2.2.trans (mul_le_mul_of_nonneg_left (sizes i hi) hη)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg H)
  refine ⟨pos,Real.sqrt H,sq.le,by nlinarith only [h2,congrArg (fun x => η*x) sq],?_,?_⟩
  · intro a ha
    exact ⟨sizes a ha,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (fit a ha).2.1)⟩
  · exact (Nat.cast_le.mpr (card_le_card (level_inside P F p j z s X Q l hl hz qp qm qe partners))).trans sparse

#print axioms regular_geometry

/-- Comparison on retained inputs before restoring surplus. -/
theorem regular_clipped_transfer (P A : Finset ℕ) (F : ℕ → Finset ℕ) (z : ℕ → ℝ) (s X : ℕ)
    (ε η B : ℝ) (he : 0 ≤ ε) (hη : 0 ≤ η) (small : η < 1/512)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) (sub : A ⊆ range X)
    (pairs : ∀ Q < X+1, ∀ i ∈ F Q, i < Q ∧ i.minFac ∈ P ∧ Q.minFac ∈ P ∧
      i.minFac.Coprime Q.minFac ∧ i = i.minFac^(i.factorization i.minFac) ∧
      Q = Q.minFac^(Q.factorization Q.minFac))
    (fit : ∀ Q < X+1, ∀ i ∈ F Q, Q*i*i ≤ X ∧ 64 ≤ i ∧ 1 ≤ η*i)
    (thin : ∀ Q < X+1, (F Q).Nonempty →
      ((exactRow P z Q.minFac (Q.factorization Q.minFac) s X).card:ℝ) ≤ η*((X:ℝ)/Q))
    (pay : ∀ k ∈ A, 2+2*ε < clipped P z (k+1) →
      ∃ p ∈ (k+1).primeFactors, ∃ q ∈ (k+1).primeFactors, p ≠ q ∧
        ControllingPair.full (k+1) p ∈ F (ControllingPair.full (k+1) q) ∧
        clipped P z (k+1)-2-ε ≤ ControllingPair.atomPrice z (k+1) p +
          ControllingPair.atomPrice z (k+1) q - 1)
    (budget : ∑ k ∈ A, hinge 2 (clipped P z (k+1)) ≤ B) :
    ∑ k ∈ A, hinge 2 (clipped P z (k+1)) ≤ block (fun n => hinge 1 (clipped P z n)) s X +
      (2*ε*A.card + 144*η*B) := by
  have h := assemble P A F Nat.minFac (fun i => i.factorization i.minFac) z
    s X (X+1) ε η (2*ε) B he hη small hz sub
    (fun Q hQ i hi => by
      obtain ⟨lt,im,qm,cop,ie,qe⟩ := pairs Q hQ i hi
      exact ⟨lt,im,qm,hp _ im,hp _ qm,cop,ie,qe⟩)
    (fun Q hQ ne => by
      obtain ⟨i,hi⟩ := ne
      obtain ⟨_,_,qm,_,_,qe⟩ := pairs Q hQ i hi
      apply regular_geometry P (F Q) Nat.minFac (fun i => i.factorization i.minFac) z
        s X Q ε η he hη hz (hp _ qm) qm qe _ (fit Q hQ) ⟨i,hi⟩ (thin Q hQ ⟨i,hi⟩)
      intro a ha
      obtain ⟨_,am,_,cop,ae,_⟩ := pairs Q hQ a ha
      exact ⟨am,hp _ am,cop,ae⟩)
    (fun k hk => retained_witness P F z X k (mem_range.mp (sub hk)) ε he (pay k hk))
    budget (by linarith)
  simpa only [hinge,add_assoc] using h

/-- Full (unclipped) comparison on any retained family admitting paying small
partners. All row densities refer to saturation for the original price. -/
theorem regular_transfer (P A : Finset ℕ) (F : ℕ → Finset ℕ) (z : ℕ → ℝ) (s X : ℕ)
    (ε η B : ℝ) (he : 0 ≤ ε) (hη : 0 ≤ η) (small : η < 1/512)
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, 0 ≤ z p) (sub : A ⊆ range X)
    (pairs : ∀ Q < X+1, ∀ i ∈ F Q, i < Q ∧ i.minFac ∈ P ∧ Q.minFac ∈ P ∧
      i.minFac.Coprime Q.minFac ∧ i = i.minFac^(i.factorization i.minFac) ∧
      Q = Q.minFac^(Q.factorization Q.minFac))
    (fit : ∀ Q < X+1, ∀ i ∈ F Q, Q*i*i ≤ X ∧ 64 ≤ i ∧ 1 ≤ η*i)
    (thin : ∀ Q < X+1, (F Q).Nonempty →
      ((exactRow P z Q.minFac (Q.factorization Q.minFac) s X).card:ℝ) ≤ η*((X:ℝ)/Q))
    (pay : ∀ k ∈ A, 2+2*ε < clipped P z (k+1) →
      ∃ p ∈ (k+1).primeFactors, ∃ q ∈ (k+1).primeFactors, p ≠ q ∧
        ControllingPair.full (k+1) p ∈ F (ControllingPair.full (k+1) q) ∧
        clipped P z (k+1)-2-ε ≤ ControllingPair.atomPrice z (k+1) p +
          ControllingPair.atomPrice z (k+1) q - 1)
    (budget : ∑ k ∈ A, hinge 2 (clipped P z (k+1)) ≤ B) :
    ∑ k ∈ A, hinge 2 (price P z (k+1)) ≤ block (fun n => hinge 1 (price P z n)) s X +
      (2*ε*A.card + 144*η*B) := by
  apply ClippingTransfer.lift_hinge P A z s X _ hp hz sub
  exact regular_clipped_transfer P A F z s X ε η B he hη small hp hz sub pairs fit thin pay budget

#print axioms regular_transfer

#print axioms source_hit
#print axioms assemble

#print axioms target_budget
end Erdos708.OrderedRows
