module

public import SparsePairTransfer

@[expose] public section

namespace Erdos708.ConditionalRows
open Finset SparsePairTransfer DivisorIntervalTransfer
noncomputable section

def classSites (C : ℕ → Prop) [DecidablePred C] (d s X : ℕ) :=
  (range X).filter (fun k => d ∣ s+k+1 ∧ C (s+k+1))

/-- Division by d gives precisely one consecutive multiplier interval. -/
theorem quotient_count (C : ℕ → Prop) [DecidablePred C] (d s X : ℕ) (hd : 0 < d)
    (inv : ∀ n, 0<n → (C (d*n) ↔ C n)) :
    (classSites C d s X).card = ((Ioc (s/d) ((s+X)/d)).filter C).card := by
  let f := fun k : ℕ => (s+k+1)/d
  apply card_bij (fun k _ => f k)
  · intro k hk
    obtain ⟨ks,dvd,condition⟩ := mem_filter.mp hk
    have ks' := mem_range.mp ks
    have eqn : d*f k = s+k+1 := Nat.mul_div_cancel' dvd
    have pos : 0 < f k := by by_contra! zero; simp [show f k=0 by omega] at eqn
    apply mem_filter.mpr
    constructor
    · apply mem_Ioc.mpr
      constructor
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        rw [Nat.mul_comm,eqn]; omega
      · apply (Nat.le_div_iff_mul_le hd).mpr
        rw [Nat.mul_comm,eqn]; omega
    · exact (inv _ pos).mp (eqn.symm ▸ condition)
  · intro k hk l hl eqn
    have a := Nat.mul_div_cancel' (mem_filter.mp hk).2.1
    have b := Nat.mul_div_cancel' (mem_filter.mp hl).2.1
    change f k = f l at eqn
    change d*f k = _ at a
    change d*f l = _ at b
    rw [eqn] at a
    omega
  · intro n hn
    obtain ⟨bounds,good⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp bounds
    have low := (Nat.div_lt_iff_lt_mul hd).mp lo
    have high := (Nat.le_div_iff_mul_le hd).mp hi
    rw [Nat.mul_comm] at low high
    let k := d*n-(s+1)
    have eqn : s+k+1 = d*n := by dsimp [k]; omega
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩,?_⟩
    · rw [eqn]; exact dvd_mul_right .. 
    · rw [eqn]; exact (inv n ((Nat.zero_le _).trans_lt lo)).mpr good
    · change (s+k+1)/d = n
      rw [eqn,Nat.mul_div_cancel_left _ hd]

/-- Any smooth-class discrepancy bound on the quotient interval yields
the single-partner incidence estimate, with an absolute endpoint cost. -/
theorem marginal (C : ℕ → Prop) [DecidablePred C] (d s X : ℕ) (hd : 0<d)
    (inv : ∀ n, 0<n → (C (d*n) ↔ C n)) (β ξ : ℝ)
    (prob : 0≤β ∧ β≤1) (err : 0≤ξ ∧ ξ≤1)
    (model : let I := Ioc (s/d) ((s+X)/d)
             |((I.filter C).card:ℝ) - β*I.card| ≤ ξ*I.card) :
    |((classSites C d s X).card:ℝ) - β*((X:ℝ)/d)| ≤ ξ*((X:ℝ)/d)+2 := by
  let I := Ioc (s/d) ((s+X)/d)
  have count := quotient_count (fun _ => True) d s X hd (fun _ _ => Iff.rfl)
  have equality : block (mult d) s X = (I.card:ℝ) := by
    simpa [block,mult,classSites,I] using (congrArg (fun a : ℕ => (a:ℝ)) count)
  have len := mult_mean d s X hd
  rw [equality] at len
  have length_hi := (abs_le.mp len).2
  change |((I.filter C).card:ℝ)-β*I.card| ≤ ξ*I.card at model
  rw [quotient_count C d s X hd inv]
  change |((I.filter C).card:ℝ) - β*(X/d)| ≤ _
  have diff : ((I.filter C).card:ℝ) - β*(X/d) =
      (((I.filter C).card:ℝ)-β*I.card)+β*((I.card:ℝ)-X/d) := by ring
  rw [diff]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg prob.1]
  have endpoint := mul_le_mul_of_nonneg_left len prob.1
  nlinarith only [model,endpoint,prob.2,err.2,mul_le_mul_of_nonneg_left length_hi err.1]

/-- The sets may impose any additional test on a multiple of q*p. -/
theorem class_lower (F : Finset ℕ) (B : ℕ → Finset ℕ) (q s X : ℕ) (H U b : ℝ)
    (length_eq : H=(X:ℝ)/q) (cap : U^2 ≤ H)
    (prime : ∀ p ∈ F, Nat.Prime p) (size : ∀ p ∈ F, (p:ℝ) ≤ U)
    (hits : ∀ p ∈ F, ∀ k ∈ B p, k<X ∧ q*p ∣ s+k+1)
    (lower : ∀ p ∈ F, b*H*(1/p) ≤ (B p).card) :
    b*H*reciprocal F ≤ (F.biUnion B).card + 2*H*(reciprocal F)^2 := by
  have pair (p r : ℕ) (pm : p ∈ F) (rm : r ∈ F) (ne : p ≠ r) :
      ((B p) ∩ (B r)).card ≤ X/(q*(p*r))+1 := by
    let d := q*(p*r)
    have cop := (Nat.coprime_primes (prime p pm) (prime r rm)).mpr ne
    have sub : B p ∩ B r ⊆ (range X).filter (fun k => d ∣ s+k+1) := by
      intro k hk
      obtain ⟨one,two⟩ := mem_inter.mp hk
      obtain ⟨lk,dp⟩ := hits p pm k one
      have dr := (hits r rm k two).2
      exact mem_filter.mpr ⟨mem_range.mpr lk, by simpa [d,Nat.lcm_mul_left,cop.lcm_eq_mul] using Nat.lcm_dvd dp dr⟩
    have ct : (((range X).filter (fun k => d ∣ s+k+1)).card:ℝ) = block (mult d) s X := by
      simp [block,mult]
    have bound := (mult_shift d s X).2
    rw [←ct] at bound
    change _ - block (fun x => if d ∣ x then 1 else 0) 0 X ≤ _ at bound
    rw [initial_block] at bound
    apply (card_le_card sub).trans
    exact_mod_cast (show (((range X).filter (fun k => d ∣ s+k+1)).card:ℝ) ≤ ((X/d:ℕ):ℝ)+1 by linarith)
  have ov := sum_le_sum (s:=F) (fun p hp => sum_le_sum (s:=F.erase p) (fun r hr =>
    pair p r hp (mem_erase.mp hr).2 (mem_erase.mp hr).1.symm))
  have un := (card_sum F B).trans (Nat.add_le_add_left ov _)
  have unr := (Nat.cast_le (α:=ℝ)).mpr un
  rw [Nat.cast_sum,Nat.cast_add] at unr
  have err := overlap_cost F X q
  rw [←length_eq] at err
  have count := card_le_reciprocal F U (fun p pm => ⟨(prime p pm).pos,size p pm⟩)
  have sqc := pow_le_pow_left₀ (Nat.cast_nonneg F.card) count 2
  rw [mul_pow] at sqc
  have last := mul_le_mul_of_nonneg_right cap (sq_nonneg (reciprocal F))
  have lo := sum_le_sum lower
  rw [←mul_sum] at lo
  change b*H*reciprocal F ≤ _ at lo
  linarith only [lo,unr,err,sqc,last]

/-- A small target union forces small harmonic mass even when the
conditioning event has small probability. No joint equidistribution is needed. -/
theorem sparse_mass_bound (F : Finset ℕ) (B : ℕ → Finset ℕ) (q s X : ℕ) (H U b : ℝ)
    (hH : 0<H) (hb : 0<b) (length_eq : H=(X:ℝ)/q) (cap : U^2 ≤ H)
    (prime : ∀ p ∈ F, Nat.Prime p) (size : ∀ p ∈ F, (p:ℝ) ≤ U)
    (tiny : ∀ p ∈ F, (1:ℝ)/p ≤ b/8)
    (hits : ∀ p ∈ F, ∀ k ∈ B p, k<X ∧ q*p ∣ s+k+1)
    (lower : ∀ p ∈ F, b*H*(1/p) ≤ (B p).card)
    (sparse : ((F.biUnion B).card:ℝ) < H*b^2/16) :
    b*H*reciprocal F ≤ 2*(F.biUnion B).card := by
  have local_est (S : Finset ℕ) (sub : S ⊆ F) (small : reciprocal S ≤ b/4) :
      b*H*reciprocal S ≤ 2*(F.biUnion B).card := by
    have lo := class_lower S B q s X H U b length_eq cap (fun p hp => prime p (sub hp))
      (fun p hp => size p (sub hp)) (fun p hp => hits p (sub hp)) (fun p hp => lower p (sub hp))
    have inc : S.biUnion B ⊆ F.biUnion B := fun k hk => by
      obtain ⟨p,pm,hit⟩ := mem_biUnion.mp hk
      exact mem_biUnion.mpr ⟨p,sub pm,hit⟩
    have upper : ((S.biUnion B).card:ℝ) ≤ (F.biUnion B).card := by exact_mod_cast card_le_card inc
    have nn : 0 ≤ reciprocal S := sum_nonneg fun _ _ => by positivity
    have quad := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small nn) hH.le
    nlinarith only [lo,upper,quad]
  have every (S : Finset ℕ) : S ⊆ F → reciprocal S < b/8 := by
    induction S using Finset.induction_on with
    | empty => simp [reciprocal,hb]
    | @insert p S pm ih =>
      intro sub
      have prev := ih (Subset.trans (subset_insert ..) sub)
      have atom := tiny p (sub (mem_insert_self ..))
      have fit : reciprocal (insert p S) ≤ b/4 := by
        rw [reciprocal,sum_insert pm]
        change 1/(p:ℝ)+reciprocal S ≤ _
        linarith
      have tmp := local_est (insert p S) sub fit
      apply lt_of_mul_lt_mul_left (a:=b*H) _ (mul_pos hb hH).le
      nlinarith only [tmp,sparse]
  exact local_est F Subset.rfl (by linarith [every F Subset.rfl])

/-- Compare the unions at their conditional marginal rates a and b. -/
theorem union_bound (F : Finset ℕ) (A B : ℕ → Finset ℕ) (q s X : ℕ) (H U a b δ : ℝ)
    (hH : 0<H) (hb : 0<b) (ha : 0≤a) (hδ : δ<1/4)
    (length_eq : H=(X:ℝ)/q) (cap : U^2 ≤ H)
    (prime : ∀ p ∈ F, Nat.Prime p) (size : ∀ p ∈ F, (p:ℝ) ≤ U)
    (tiny : ∀ p ∈ F, (1:ℝ)/p ≤ b/8)
    (hits : ∀ p ∈ F, ∀ k ∈ B p, k<X ∧ q*p ∣ s+k+1)
    (lower : ∀ p ∈ F, b*H*(1/p) ≤ (B p).card)
    (upper : ∀ p ∈ F, ((A p).card:ℝ) ≤ a*H*(1/p))
    (sparse : 4*((F.biUnion B).card:ℝ) ≤ δ*(H*b^2)) :
    ((F.biUnion A).card:ℝ) ≤ a/((1-δ)*b)*(F.biUnion B).card := by
  have pos : 0 < H*b^2 := by positivity
  have sm : ((F.biUnion B).card:ℝ) < H*b^2/16 := by
    linarith only [sparse,mul_lt_mul_of_pos_right hδ pos]
  have mass := sparse_mass_bound F B q s X H U b hH hb length_eq cap prime size tiny hits lower sm
  have t : 2*reciprocal F ≤ δ*b := by
    apply le_of_mul_le_mul_left (a:=b*H) _ (mul_pos hb hH)
    nlinarith only [mass,sparse]
  have lo := class_lower F B q s X H U b length_eq cap prime size hits lower
  have nn : 0 ≤ reciprocal F := sum_nonneg fun _ _ => by positivity
  have loss := mul_le_mul_of_nonneg_right t (mul_nonneg hH.le nn)
  have pay : ((1-δ)*b)*(H*reciprocal F) ≤ (F.biUnion B).card := by nlinarith only [loss,lo]
  have ref : ((F.biUnion A).card:ℝ) ≤ ∑ p ∈ F, ((A p).card:ℝ) := by exact_mod_cast card_biUnion_le
  have raw := sum_le_sum upper
  rw [←mul_sum] at raw
  change _ ≤ a*H*reciprocal F at raw
  have den : 0 < (1-δ)*b := mul_pos (by linarith) hb
  rw [div_mul_eq_mul_div,le_div_iff₀ den]
  have x := mul_le_mul_of_nonneg_right (ref.trans raw) den.le
  nlinarith only [x,mul_le_mul_of_nonneg_left pay ha]

/-- Integrated comparison: a site with several partners receives its highest
eligible credit just once. Sparsity is only assumed for the whole row. -/
theorem credit_bound (F : Finset ℕ) (A B : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (q s X : ℕ) (H U a b δ : ℝ) (hH : 0<H) (hb : 0<b) (ha : 0≤a) (hδ : δ<1/4)
    (length_eq : H=(X:ℝ)/q) (cap : U^2 ≤ H)
    (prime : ∀ p ∈ F, Nat.Prime p) (size : ∀ p ∈ F, (p:ℝ) ≤ U)
    (tiny : ∀ p ∈ F, (1:ℝ)/p ≤ b/8)
    (inside : ∀ p ∈ F, A p ⊆ range X)
    (hits : ∀ p ∈ F, ∀ k ∈ B p, k<X ∧ q*p ∣ s+k+1)
    (lower : ∀ p ∈ F, b*H*(1/p) ≤ (B p).card)
    (upper : ∀ p ∈ F, ((A p).card:ℝ) ≤ a*H*(1/p))
    (sparse : 4*((F.biUnion B).card:ℝ) ≤ δ*(H*b^2)) :
    ∑ k ∈ range X, HalfSample.hinge 0 (rowCredit F w A k) ≤
      a/((1-δ)*b)*∑ k ∈ range X, HalfSample.hinge 0 (rowCredit F w B k) := by
  apply from_levels
  intro t ht
  have insideB (p) (pm : p ∈ F) : B p ⊆ range X :=
    fun k km => mem_range.mpr (hits p pm k km).1
  rw [row_level F w A X inside ht.le,row_level F w B X insideB ht.le]
  let S := F.filter (fun p => t < w p)
  have sub : S ⊆ F := filter_subset ..
  have inc : S.biUnion B ⊆ F.biUnion B := fun k hk => by
    obtain ⟨p,pm,hit⟩ := mem_biUnion.mp hk
    exact mem_biUnion.mpr ⟨p,sub pm,hit⟩
  have cnt : ((S.biUnion B).card:ℝ) ≤ (F.biUnion B).card := by exact_mod_cast card_le_card inc
  exact union_bound S A B q s X H U a b δ hH hb ha hδ length_eq cap
    (fun p hp => prime p (sub hp)) (fun p hp => size p (sub hp))
    (fun p hp => tiny p (sub hp)) (fun p hp => hits p (sub hp))
    (fun p hp => lower p (sub hp)) (fun p hp => upper p (sub hp)) (by linarith)

/-- Source and target single-partner counts are obtained from a single
smooth-profile model on their quotient intervals. -/
theorem profile_credit (F : Finset ℕ) (C : ℕ → Prop) [DecidablePred C] (w : ℕ → ℝ)
    (q s X : ℕ) (H U β ξ τ δ : ℝ) (hq : 0<q) (hH : 0<H)
    (prob : 0≤β ∧ β≤1) (err : 0≤ξ ∧ ξ≤1) (fee : 0≤τ) (room : 0<β-ξ-τ)
    (hδ : δ<1/4) (length_eq : H=(X:ℝ)/q) (cap : U^2 ≤ H) (long : 2*U ≤ τ*H)
    (prime : ∀ p ∈ F, Nat.Prime p) (size : ∀ p ∈ F, (p:ℝ) ≤ U)
    (tiny : ∀ p ∈ F, (1:ℝ)/p ≤ (β-ξ-τ)/8)
    (inv : ∀ p ∈ F, ∀ n, 0<n → (C ((q*p)*n) ↔ C n))
    (model : ∀ p ∈ F, ∀ v ∈ ({0,s} : Finset ℕ),
      let I := Ioc (v/(q*p)) ((v+X)/(q*p))
      |((I.filter C).card:ℝ) - β*I.card| ≤ ξ*I.card)
    (sparse : 4*((F.biUnion (fun p => classSites C (q*p) s X)).card:ℝ) ≤ δ*(H*(β-ξ-τ)^2)) :
    let W := fun v => ∑ k ∈ range X, HalfSample.hinge 0
      (rowCredit F w (fun p => classSites C (q*p) v X) k)
    W 0 ≤ (β+ξ+τ)/((1-δ)*(β-ξ-τ))*W s := by
  have marginal_bounds (p) (pm : p ∈ F) (v) (vm : v ∈ ({0,s}:Finset ℕ)) :
      (β-ξ-τ)*H*(1/p) ≤ (classSites C (q*p) v X).card ∧
        ((classSites C (q*p) v X).card:ℝ) ≤ (β+ξ+τ)*H*(1/p) := by
    have h := marginal C (q*p) v X (Nat.mul_pos hq (prime p pm).pos) (inv p pm)
      β ξ prob err (model p pm v vm)
    have eqn : (X:ℝ)/(q*p:ℕ) = H*(1/p) := by
      rw [length_eq]; simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    rw [eqn,abs_le] at h
    have pp : 0 < (p:ℝ) := by exact_mod_cast (prime p pm).pos
    have endpoint : 2 ≤ τ*H*(1/p) := by
      rw [←div_eq_mul_one_div,le_div_iff₀ pp]; linarith [size p pm]
    constructor <;> nlinarith only [h.1,h.2,endpoint]
  apply credit_bound F _ _ w q s X H U (β+ξ+τ) (β-ξ-τ) δ hH room (by linarith [prob.1,err.1])
    hδ length_eq cap prime size tiny
  · intro p hp; exact filter_subset ..
  · intro p hp k hk
    obtain ⟨mem,hit,_⟩ := mem_filter.mp hk
    exact ⟨mem_range.mp mem,hit⟩
  · intro p hp; exact (marginal_bounds p hp s (by simp)).1
  · intro p hp; exact (marginal_bounds p hp 0 (by simp)).2
  · exact sparse

#print axioms profile_credit
#print axioms marginal
#print axioms credit_bound
#print axioms class_lower
#print axioms sparse_mass_bound
end
end Erdos708.ConditionalRows
