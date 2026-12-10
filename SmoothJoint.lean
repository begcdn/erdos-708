module

public import SmoothBandExpansion

@[expose] public section

namespace Erdos708.SmoothJoint
open Finset DivisorIntervalTransfer SparsePairTransfer SmoothBandExpansion SmoothBandModel SmoothBandSieve
noncomputable section

def hits (ps : List ℕ) (n : ℕ) := (ps.filter (fun p => decide (p ∣ n))).length
def probs (ps : List ℕ) := ps.map (fun p : ℕ => (1:ℝ)/p)

/-- The modulus already extracted from the interval may contain pool primes. -/
def Transfer (f : ℕ → ℝ) (m E : ℝ) : Prop := ∀ (a s H : ℕ), 0<a →
  |block (fun n => mult a n * f (n/a)) s H - (H:ℝ)/a*m| ≤ E

theorem base : Transfer (fun _ => 1) 1 1 := by
  intro a s H ha
  simpa using mult_mean a s H ha

theorem zero : Transfer (fun _ => 0) 0 0 := by
  intro a s H ha; simp [block]

theorem add {f g : ℕ → ℝ} {m v E D : ℝ} (hf : Transfer f m E) (hg : Transfer g v D) :
    Transfer (fun n => f n+g n) (m+v) (E+D) := by
  intro a s H ha
  have eqn : block (fun n => mult a n*(f (n/a)+g (n/a))) s H - H/a*(m+v) =
      (block (fun n => mult a n*f (n/a)) s H-H/a*m)+(block (fun n => mult a n*g (n/a)) s H-H/a*v) := by
    simp only [block,mul_add,sum_add_distrib]; ring
  rw [eqn]
  exact (abs_add_le ..).trans (add_le_add (hf a s H ha) (hg a s H ha))

theorem scaleT {f : ℕ → ℝ} {m E : ℝ} (hf : Transfer f m E) (c : ℝ) :
    Transfer (fun n => c*f n) (c*m) (|c| * E) := by
  intro a s H ha
  have eqn : block (fun n => mult a n*(c*f (n/a))) s H - H/a*(c*m) =
      c*(block (fun n => mult a n*f (n/a)) s H-H/a*m) := by
    simp only [block,mul_sub,mul_sum,mul_left_comm,mul_comm,mul_assoc]
  rw [eqn,abs_mul]; exact mul_le_mul_of_nonneg_left (hf a s H ha) (abs_nonneg _)

theorem sumT {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ) (m E : ι → ℝ)
    (ok : ∀ i ∈ I, Transfer (f i) (m i) (E i)) :
    Transfer (fun n => ∑ i ∈ I, f i n) (∑ i ∈ I, m i) (∑ i ∈ I, E i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | @insert i I fresh ih =>
    simpa [fresh] using add (ok i (mem_insert_self ..)) (ih (fun x hx => ok x (mem_insert_of_mem hx)))

/-- Insert a subset-product into an interval sum before invoking the
remaining bands' uniform estimate. -/
theorem insert_modulus {f : ℕ → ℝ} {m E : ℝ} (hf : Transfer f m E)
    (d : ℕ) (hd : 0<d) (inv : ∀ n, f (d*n) = f n) :
    Transfer (fun n => mult d n*f n) ((1/(d:ℝ))*m) E := by
  intro a s H ha
  have eqn (n : ℕ) : mult a n*(mult d (n/a)*f (n/a)) =
      mult (a*d) n*f (n/(a*d)) := by
    rw [←mul_assoc,quotient_hit a d n ha]
    by_cases hit : a*d ∣ n
    · obtain ⟨k,rfl⟩ := hit
      rw [Nat.mul_div_cancel_left _ (Nat.mul_pos ha hd),Nat.mul_assoc,Nat.mul_div_cancel_left _ ha,inv]
    · simp [mult,hit]
  change |block (fun n => mult a n*(mult d (n/a)*f (n/a))) s H - _| ≤ E
  simp_rw [eqn]
  simpa only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm]
    using hf (a*d) s H (Nat.mul_pos ha hd)

/-- Add a whole degree from the next prime band to the existing certificate.
The accumulated floor cost is multiplied by the number of subsets. -/
theorem degree {f : ℕ → ℝ} {m E : ℝ} (hf : Transfer f m E)
    (ps : List ℕ) (distinct : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p) (j : ℕ)
    (inv : ∀ p ∈ ps, ∀ n, f (p*n)=f n) :
    Transfer (fun n => ((hits ps n).choose j:ℝ)*f n)
      (avg (probs ps) (fun a => (a.choose j:ℝ)) 0*m) ((ps.toFinset.powersetCard j).card*E) := by
  let J := ps.toFinset.powersetCard j
  let d := fun S : Finset ℕ => ∏ p ∈ S, p
  have keep (S : Finset ℕ) (sub : S ⊆ ps.toFinset) (n : ℕ) : f (d S*n)=f n := by
    induction S using Finset.induction_on with
    | empty => simp [d]
    | @insert p S fresh ih =>
      have pm := List.mem_toFinset.mp (sub (mem_insert_self ..))
      rw [show d (insert p S)=p*d S from prod_insert fresh, Nat.mul_assoc,inv p pm,ih (fun q h => sub (mem_insert_of_mem h))]
  have each (S) (hm : S ∈ J) := insert_modulus hf (d S)
    (prod_pos (fun p pm => (hp p (List.mem_toFinset.mp ((mem_powersetCard.mp hm).1 pm))).pos))
    (keep S (mem_powersetCard.mp hm).1)
  have all := sumT J _ _ _ each
  have ar (n) : ((hits ps n).choose j:ℝ) = ∑ S ∈ J, mult (d S) n :=
    (degree_transfer ps distinct hp j n).1
  have md : avg (probs ps) (fun a => (a.choose j:ℝ)) 0 = ∑ S ∈ J, (1:ℝ)/d S :=
    (degree_transfer ps distinct hp j 0).2
  simpa only [ar,md,sum_mul,sum_const,nsmul_eq_mul] using all

def upperFee (ps : List ℕ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (2*k+1), ((ps.toFinset.powersetCard j).card:ℝ)

def errFee (ps : List ℕ) (k : ℕ) : ℝ := (ps.toFinset.powersetCard (2*k+1)).card

theorem adjoin_upper {f : ℕ → ℝ} {m E : ℝ} (hf : Transfer f m E)
    (ps : List ℕ) (distinct : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p) (k : ℕ)
    (inv : ∀ p ∈ ps, ∀ n, f (p*n)=f n) :
    Transfer (fun n => (upper (hits ps n) k:ℝ)*f n)
      (upperMean (probs ps) k*m) (upperFee ps k*E) := by
  let c := fun j => (-1:ℝ)^j
  have sign (j : ℕ) : |c j| = 1 := by simp [c,abs_pow]
  have each (j : ℕ) := scaleT (degree hf ps distinct hp j inv) (c j)
  have summed := sumT (range (2*k+1)) _ _ _ (fun j _ => each j)
  have md : upperMean (probs ps) k =
      ∑ j ∈ range (2*k+1), c j * avg (probs ps) (fun a => (a.choose j:ℝ)) 0 := by
    unfold probs
    rw [expected_upper ps _ distinct]; apply sum_congr rfl; intro j _
    rw [expected_degree ps _ distinct]
  simpa only [upper,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,md,upperFee,sum_mul,mul_assoc,sign,one_mul,c] using summed

def profiles : List (List ℕ) → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | ps::bs, k, n => (hits ps n,k)::profiles bs (k+1) n

def fees : List (List ℕ) → ℕ → ℝ × ℝ
  | [], _ => (1,0)
  | ps::bs, k =>
    let (u,e) := fees bs (k+1)
    (upperFee ps k*u, errFee ps k*u + upperFee ps k*e)

private theorem unchanged (bs : List (List ℕ)) (k p n : ℕ)
    (pr : ∀ r ∈ bs.flatten, Nat.Prime r) (outside : p ∉ bs.flatten) (pp : Nat.Prime p) :
    profiles bs k (p*n) = profiles bs k n := by
  induction bs generalizing k with
  | nil => rfl
  | cons xs bs ih =>
    have tail (r) (rm : r ∈ bs.flatten) := pr r (by simp [rm])
    have out : p ∉ bs.flatten := fun h => outside (by simp [h])
    have hh : hits xs (p*n) = hits xs n := by
      unfold hits; congr 1
      apply List.filter_congr
      intro r rm
      have rp := pr r (by simp [rm])
      have nd : ¬r ∣ p := fun h => outside (by
        have e := (Nat.prime_dvd_prime_iff_eq rp pp).mp h
        simp [←e,rm])
      simp [rp.dvd_mul,nd]
    simp only [profiles,hh,ih _ tail out]

/-- Full upper-product and correction-product discrepancies, jointly
for all disjoint prime bands and all intervals and extracted moduli. -/
theorem joint (bs : List (List ℕ)) (k : ℕ) (unique : bs.flatten.Nodup)
    (prime : ∀ p ∈ bs.flatten, Nat.Prime p) :
    Transfer (fun n => ((widths (profiles bs k n)).1:ℝ)) (model (bs.map probs) k).1 (fees bs k).1 ∧
    Transfer (fun n => ((widths (profiles bs k n)).2:ℝ)) (model (bs.map probs) k).2 (fees bs k).2 := by
  induction bs generalizing k with
  | nil => simpa [profiles,widths,model,fees] using And.intro base zero
  | cons ps bs ih =>
    have split := List.nodup_append.mp unique
    have head (p) (pm : p ∈ ps) := prime p (by simp [pm])
    have tail (p) (pm : p ∈ bs.flatten) := prime p (by simp [pm])
    have inv (p) (pm : p ∈ ps) (n) := unchanged bs (k+1) p n tail
      (fun h => split.2.2 p pm p h rfl) (head p pm)
    obtain ⟨u,e⟩ := ih (k+1) split.2.1 tail
    have uu := adjoin_upper u ps split.1 head k (fun p pm n => by rw [inv p pm n])
    have ue := adjoin_upper e ps split.1 head k (fun p pm n => by rw [inv p pm n])
    have eu := degree u ps split.1 head (2*k+1) (fun p pm n => by rw [inv p pm n])
    refine ⟨?_,?_⟩
    · simpa only [profiles,widths,List.map_cons,model,fees,Int.cast_mul] using uu
    · simpa only [profiles,widths,List.map_cons,model,fees,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        errorMean,errFee] using add eu ue

#print axioms joint
#print axioms degree
end
end Erdos708.SmoothJoint
