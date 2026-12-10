module

public import HighSmooth

@[expose] public section

namespace Erdos708.LowSmooth
open Finset RoughRows ClassBudget OversizedPartner HalfSample SparsePairTransfer SmoothClassError
noncomputable section

/-- Separate the low-bin source excess into its singleton-row charges,
its clipped residual, the bin width, and the cost of repeated rough primes. -/
theorem source (Q : Finset ℕ) (z : ℕ → ℝ) (Z X n : ℕ) (u D ε : ℝ)
    (pos : 0<n) (fit : n≤X) (qp : ∀ p ∈ Q,Nat.Prime p ∧ Z≤p)
    (hz : ∀ p ∈ Q,0≤z p ∧ z p≤1) (hd : 0≤D) (ep : 0≤ε)
    (bin : u<1 ∧ u≤1-D+ε) :
    let v := fun p => min D (z p)
    hinge 2 (u+price Q z n) ≤ hinge (1+D) (distinct Q v n) +
      distinct (shortRows Q Z X) (fun p => z p-v p) n + ε+extra Q n := by
  intro v
  let F := shortRows Q Z X
  have pay := (prices Q z n pos (fun p pm => (qp p pm).1) hz).2
  have nn (S : Finset ℕ) : 0≤distinct S (fun p => z p-v p) n :=
    sum_nonneg fun p _ => sub_nonneg.mpr (min_le_right ..)
  have en : 0≤extra Q n := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have tail : 0≤hinge (1+D) (distinct Q v n) := le_max_right ..
  apply max_le _ (by linarith [nn F])
  rcases dichotomy Q Z X n pos fit qp with eqn | ⟨p,pm,one⟩
  · have split : distinct Q z n = distinct Q v n + distinct F (fun p => z p-v p) n := by
      unfold distinct; rw [←eqn,sum_sub_distrib]; ring
    linarith [le_max_left (distinct Q v n-(1+D)) 0,show
      distinct Q v n-(1+D) ≤ hinge (1+D) (distinct Q v n) from le_max_left ..,bin.2]
  · simp [distinct,one] at pay
    linarith [(hz p pm).2,bin.1,nn F]

theorem credit_congr (C : ℕ → Prop) [DecidablePred C] (F : ℕ → Finset ℕ)
    (v w : ℕ → ℝ) (D : ℝ) (s X q k : ℕ) (pivot : v q=w q) (other : ∀ p ∈ F q,v p=w p) :
    credit C F v D s X q k=credit C F w D s X q k := by
  let S := (F q).filter fun p => k∈ConditionalRows.classSites C (q*p) s X
  have eqn : S.image (fun p => hinge D (v p+v q)) = S.image (fun p => hinge D (w p+w q)) :=
    image_congr fun p pm => by rw [pivot,other p (mem_filter.mp pm).1]
  unfold credit rowCredit
  change hinge 0 ((insert 0 (S.image _)).sup' _ id) = hinge 0 ((insert 0 (S.image _)).sup' _ id)
  simp only [eqn]

/-- Only the high-enough-weight partners in the active pivot set are charged.
All of them share the actual per-site low-bin target allowance. -/
theorem target (Q T : Finset ℕ) (z : ℕ → ℝ) (F : ℕ → Finset ℕ) (C : ℕ → Prop) [DecidablePred C]
    (D u : ℝ) (s X Z N k : ℕ) (hd : 0≤D) (nn : ∀ p ∈ Q,0≤z p ∧ z p≤1)
    (qp : ∀ p ∈ Q,Nat.Prime p) (ts : T⊆Q) (qs : Q⊆range N)
    (pairs : ∀ q<N, ∀ p ∈ F q,p<q ∧ p∈Q) (floor : C (s+k+1) → 1-D≤u) :
    let v := fun p => min D (z p)
    (if C (s+k+1) then distinct (shortRows Q Z X) (fun p => z p-v p) (s+k+1) else 0) +
      (∑ q ∈ T,credit C F v D s X q k) ≤ if C (s+k+1) then hinge 1 (u+price Q z (s+k+1)) else 0 := by
  intro v
  let n := s+k+1
  let w := fun p => if p∈Q then z p else 0
  let v' := fun p => min D (w p)
  have wn (p) : 0≤w p := by dsimp [w]; split_ifs with h <;> simp [nn, *]
  have eqv (p) (pm : p∈Q) : v p=v' p := by simp [v,v',w,pm]
  have paid := payment C F w D u s X N k hd wn (fun q qm p pm => (pairs q qm p pm).1) floor
  let S := hits (range N) n
  let E := hits (shortRows Q Z X) n
  have subset : E⊆S := fun p pm => mem_filter.mpr
    ⟨qs (mem_filter.mp (mem_filter.mp pm).1).1,(mem_filter.mp pm).2⟩
  have delta : (∑ p ∈ E,(z p-v p)) ≤ ∑ p ∈ S,(w p-v' p) := by
    apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => sub_nonneg.mpr (min_le_right ..)))
    intro p pm
    have pq := (mem_filter.mp (mem_filter.mp pm).1).1
    simp [w,v,v',pq]
  have sumW : (∑ p ∈ S,w p)=distinct Q z n := by
    unfold w
    rw [←sum_filter]
    congr 1
    ext p
    simp only [S,hits,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨qs h.1,h.2⟩,h.1⟩⟩
  have row : (∑ q ∈ T,credit C F v D s X q k) ≤ ∑ q ∈ range N,credit C F v' D s X q k := by
    apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (ts.trans qs) (fun _ _ _ => le_max_right ..))
    intro q qm
    exact (credit_congr C F v v' D s X q k (eqv q (ts qm)) (fun p pm => eqv p
      (pairs q (mem_range.mp (qs (ts qm))) p pm).2)).le
  change (if C n then ∑ p ∈ S,(w p-v' p) else 0)+_ ≤ if C n then hinge 1 (u+∑ p ∈ S,w p) else 0 at paid
  change (if C n then ∑ p ∈ E,(z p-v p) else 0)+_ ≤ if C n then hinge 1 (u+price Q z n) else 0
  by_cases cl : C n
  · simp only [cl,if_true,sumW] at paid ⊢
    exact ((add_le_add delta row).trans paid).trans (max_le_max_right _ (by
      linarith [(prices Q z n (by dsimp [n]; omega) qp nn).1]))
  · simp only [cl,if_false,zero_add] at paid ⊢
    exact row.trans paid

/-- Assemble one low class from its clipped residual comparison. The
right side spends only this bin's target allowance. -/
theorem assemble (P Q A T : Finset ℕ) (F : ℕ → Finset ℕ) (z : ℕ → ℝ)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)] (Y Z s X : ℕ) (L D ε err : ℝ)
    (large : 100≤L) (hy : 2≤Y) (zp : 0<Z) (hd : 0≤D) (ep : 0≤ε)
    (pp : ∀ p ∈ P,Nat.Prime p ∧ p≤Y) (qp : ∀ p ∈ Q,Nat.Prime p ∧ p∉P ∧ Z<p ∧ p≤X)
    (hz : ∀ p ∈ Q,0≤z p ∧ z p≤1) (room : 100*L*Real.log Y≤Real.log Z)
    (inside : A⊆range X) (bin : ∀ k ∈ A,part P (k+1) ∈ B)
    (width : ∀ a ∈ B,1-D≤price P z a.val ∧ price P z a.val<1 ∧ price P z a.val≤1-D+ε)
    (ts : T⊆Q) (pairs : ∀ q<X+1,∀ p ∈ F q,p<q ∧ p∈Q)
    (residual : let v := fun p => min D (z p)
      (∑ k ∈ A,hinge (1+D) (distinct Q v (k+1))) ≤
      (∑ q ∈ T,∑ k ∈ range X,credit (fun n => part P n ∈ B) F v D s X q k)+err) :
    (∑ k ∈ A,hinge 2 (price P z (k+1)+price Q z (k+1))) ≤
      (∑ k ∈ range X,if part P (s+k+1) ∈ B then hinge 1 (price P z (s+k+1)+price Q z (s+k+1)) else 0) +
      ε*A.card+err+2*Real.exp (-4*L)*X*reciprocal Q+5*((X:ℝ)/Z) := by
  classical
  let v := fun p => min D (z p)
  let off := fun p => z p-v p
  let C := fun n => part P n ∈ B
  let cost := fun n => if C n then distinct (shortRows Q Z X) off n else 0
  let V := fun k => hinge (1+D) (distinct Q v (k+1))
  have offn (p) : 0≤off p := sub_nonneg.mpr (min_le_right ..)
  have bounds (n) (cl : C n) := width (part P n) cl
  have site (k) (km : k∈A) : hinge 2 (price P z (k+1)+price Q z (k+1))≤V k+cost (k+1)+ε+extra Q (k+1) := by
    have b := bounds (k+1) (bin k km)
    rw [ClassWitness.price_part] at b
    simpa [V,cost,off,v,C,bin k km] using source Q z Z X (k+1) (price P z (k+1)) D ε (by omega)
      (mem_range.mp (inside km)) (fun p pm => ⟨(qp p pm).1,(qp p pm).2.2.1.le⟩) hz hd ep b.2
  have singleton := RoughRows.transfer P Q off Y Z s X L B large hy zp pp
    (fun p pm => ⟨(qp p pm).1,(qp p pm).2.1⟩) (fun p pm => ⟨offn p,by
      dsimp [off,v]; linarith [(hz p pm).2,le_min hd (hz p pm).1]⟩) room
  simp only [zero_add] at singleton
  have non (n) : 0≤cost n := by
    dsimp [cost]; split <;> first | exact sum_nonneg (fun p _ => offn p) | exact le_rfl
  have cmp := (sum_le_sum_of_subset_of_nonneg inside (fun k _ _ => non (k+1))).trans singleton
  have rows (k) (_ : k∈range X) := target Q T z F C D (price P z (s+k+1)) s X Z (X+1) k hd hz
    (fun p pm => (qp p pm).1) ts (fun p pm => mem_range.mpr (Nat.lt_succ_of_le (qp p pm).2.2.2)) pairs
    (fun cl => by simpa [ClassWitness.price_part] using (bounds (s+k+1) cl).1)
  have pay := sum_le_sum rows
  change (∑ k ∈ range X,(cost (s+k+1)+∑ q ∈ T,credit C F v D s X q k)) ≤ _ at pay
  rw [sum_add_distrib,sum_comm (s:=range X) (t:=T)] at pay
  have pts := sum_le_sum site
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at pts
  have rem := extras Q A Z X zp inside (fun p pm => ⟨(qp p pm).1,(qp p pm).2.2⟩)
  change (∑ k ∈ A,V k) ≤ (∑ q ∈ T,∑ k ∈ range X,credit C F v D s X q k)+err at residual
  change (∑ k ∈ A,cost (k+1))≤(∑ k ∈ range X,cost (s+k+1))+_+_ at cmp
  change _≤(∑ k ∈ range X,if C (s+k+1) then _ else 0)+_+_+_+_
  linarith only [pay,pts,rem,residual,cmp]

#print axioms assemble
#print axioms target
#print axioms source
end
end Erdos708.LowSmooth
