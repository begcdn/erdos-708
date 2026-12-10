module

public import SmoothRows
public import PrimeReciprocalBound

@[expose] public section

namespace Erdos708.ConditionalRank
open Finset SmoothRows SmoothClassError ConditionalRows WitnessRank PrimeReciprocalBound
open SparsePairTransfer SparseIntersection
noncomputable section

/-- Reciprocal mass in a short logarithmic band, including its endpoints
according to the open-left convention. -/
theorem shell (F : Finset ℕ) (a b : ℕ) (ap : 0<a)
    (pool : ∀ p ∈ F, Nat.Prime p ∧ 2^a<p ∧ p≤2^(a+b)) :
    reciprocal F ≤ 4*b/a := by
  have est (j : ℕ) : reciprocal (primesTo (2^(a+j))) ≤ reciprocal (primesTo (2^a)) + 4*j/a := by
    induction j with
    | zero => simp
    | succ j ih =>
      have one := dyadic_step (a+j) (by omega)
      have step : (4:ℝ)/(a+j:ℕ) ≤ 4/a := div_le_div_of_nonneg_left (by norm_num)
        (by exact_mod_cast ap) (by exact_mod_cast (show a≤a+j by omega))
      push_cast at one step ⊢
      rw [←Nat.add_assoc,mul_add,add_div]
      linarith
  let U := primesTo (2^(a+b))
  let V := primesTo (2^a)
  have sub : V ⊆ U := mono (Nat.pow_le_pow_right (by decide) (by omega : a≤a+b))
  have inc : F ⊆ U \ V := by
    intro p pm
    obtain ⟨pr,lo,hi⟩ := pool p pm
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,hi⟩,pr⟩,
      fun h => lo.not_ge (mem_Icc.mp (mem_filter.mp h).1).2⟩
  have sumle : reciprocal F ≤ reciprocal (U \ V) := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)
  have eqn := sum_sdiff (f:=fun p : ℕ => (1:ℝ)/p) sub
  change reciprocal (U \ V)+reciprocal V=reciprocal U at eqn
  have e := est b
  change reciprocal U ≤ reciprocal V + _ at e
  linarith only [e,eqn,sumle]

theorem class_count (P : Finset ℕ) (Y s X d D : ℕ) (L : ℝ)
    (large : 100≤L) (hy : 2≤Y) (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (hd : 0<d) (rough : ∀ p ∈ P, ¬p ∣ d)
    (dp : 0<D) (long : 100*L*Real.log Y ≤ Real.log D) (fit : d*D≤X)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (err : Real.exp (-4*L) ≤ probability P B/2) :
    let C := fun n => part P n ∈ B
    let β := probability P B
    β*((X:ℝ)/d)/4 ≤ (classSites C d s X).card ∧
      ((classSites C d s X).card:ℝ) ≤ 3*β*((X:ℝ)/d) := by
  let C := fun n => part P n ∈ B
  let I := Ioc (s/d) ((s+X)/d)
  let β := probability P B
  have df : d≤X := by nlinarith only [fit,Nat.mul_le_mul_left d dp]
  have enough : D ≤ (s+X)/d-s/d := by
    have h : s/d+X/d ≤ (s+X)/d := Nat.div_add_div_le_add_div
    have raw := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using fit : D*d≤X)
    omega
  have lg : 100*L*Real.log Y ≤ Real.log (((s+X)/d-s/d:ℕ):ℝ) := long.trans (Real.log_le_log (by exact_mod_cast dp) (by exact_mod_cast enough))
  have count := quotient_count C d s X hd (fun n hn => by
    dsimp [C]; rw [rough_invariance P d n hd.ne' hn.ne' rough])
  have full := quotient_count (fun _ => True) d s X hd (fun _ _ => Iff.rfl)
  have ic : (multiples s X d).card=I.card := by simpa [classSites,multiples,I] using full
  obtain ⟨low,high⟩ := multiples_bounds s X d hd df
  rw [ic] at low high
  have unit : 1≤(X:ℝ)/d := (one_le_div (by exact_mod_cast hd)).mpr (by exact_mod_cast df)
  have model := abs_le.mp (ioc P Y (s/d) ((s+X)/d) L large hy pp lg B)
  change _ ≤ ((I.filter C).card:ℝ)-β*I.card ∧ _ ≤ _ at model
  change β*((X:ℝ)/d)/4 ≤ _ ∧ _ ≤ 3*β*((X:ℝ)/d)
  rw [count]
  have bn := (probability_bounds P B (fun p pm => (pp p pm).1)).1
  change 0≤β at bn
  change _ ≤ β/2 at err
  have loss := mul_le_mul_of_nonneg_right err (Nat.cast_nonneg (α:=ℝ) I.card)
  change _ ≤ ((I.filter C).card:ℝ) ∧ ((I.filter C).card:ℝ) ≤ _
  constructor <;> nlinarith only [model.1,model.2,loss,mul_le_mul_of_nonneg_left low bn,
    mul_le_mul_of_nonneg_left high bn,mul_le_mul_of_nonneg_left unit bn]

/-- Within one class the primes too near the endpoint to use the smooth
estimate cost only their unconditioned reciprocal mass. -/
theorem moment (Q : Finset ℕ) (C : ℕ → Prop) [DecidablePred C]
    (s X h a b : ℕ) (β : ℝ) (bn : 0≤β) (hh : 0<h) (ap : 0<a)
    (prime : ∀ p ∈ Q, Nat.Prime p) (top : X/h ≤ 2^(a+b))
    (thin : (4:ℝ)*b/a ≤ β)
    (base : ((classSites C h s X).card:ℝ) ≤ 3*β*((X:ℝ)/h))
    (low : ∀ p ∈ tested Q X h, ¬p ∣ h → p ≤ 2^a →
      ((classSites C (h*p) s X).card:ℝ) ≤ 3*β*((X:ℝ)/(h*p:ℕ))) :
    ∑ k ∈ classSites C h s X, ((hitBases Q s X h k).card:ℝ) ≤
      β*((X:ℝ)/h)*(3*h.primeFactors.card + 3*reciprocal Q + 2) := by
  let F := tested Q X h
  let V := F.filter (fun p => 2^a<p)
  let A := classSites C h s X
  let H := (X:ℝ)/h
  let count := fun p => (A.filter (fun k => p ∣ s+k+1)).card
  have nn : 0≤H := by dsimp [H]; positivity
  have fp (p) (pm : p ∈ F) := prime p (mem_filter.mp pm).1
  have sz (p) (pm : p ∈ F) : p≤X/h := (Nat.le_div_iff_mul_le hh).mpr (by
    simpa [Nat.mul_comm] using (mem_filter.mp pm).2)
  have sh := (shell V a b ap (fun p pm => ⟨fp p (mem_filter.mp pm).1,
    (mem_filter.mp pm).2,(sz p (mem_filter.mp pm).1).trans top⟩)).trans thin
  have ident : (∑ k ∈ A, ((hitBases Q s X h k).card:ℝ)) = ∑ p ∈ F, (count p:ℝ) := by
    simp only [hitBases,count,←sum_boole,F]; rw [sum_comm]
  have one (p) (pm : p ∈ F) : (count p:ℝ) ≤
      (if p ∣ h then 3*β*H else 0) + 3*β*H*(1/p) +
      (if 2^a<p then 2*H*(1/p) else 0) := by
    have non : 0 ≤ 3*β*H*(1/(p:ℝ)) := by positivity
    have extra : 0 ≤ (if 2^a<p then 2*H*(1/(p:ℝ)) else 0) := by split <;> positivity
    by_cases div : p ∣ h
    · have le : (count p:ℝ) ≤ A.card := by exact_mod_cast card_filter_le ..
      change (A.card:ℝ) ≤ 3*β*H at base
      simp only [if_pos div]; linarith only [le,base,non,extra]
    · have sub : A.filter (fun k => p ∣ s+k+1) ⊆ classSites C (h*p) s X := by
        intro k hk
        obtain ⟨ak,dp⟩ := mem_filter.mp hk
        obtain ⟨idx,dh,c⟩ := mem_filter.mp ak
        exact mem_filter.mpr ⟨idx,((fp p pm).coprime_iff_not_dvd.mpr div).symm.mul_dvd_of_dvd_of_dvd dh dp,c⟩
      have le : (count p:ℝ) ≤ (classSites C (h*p) s X).card := by exact_mod_cast card_le_card sub
      have idn : (X:ℝ)/(h*p:ℕ) = H*(1/p) := by simp [H,div_eq_mul_inv,mul_assoc,mul_comm]
      simp only [if_neg div,zero_add]
      by_cases small : p ≤ 2^a
      · have bd := low p pm div small
        rw [idn] at bd
        simp only [if_neg (not_lt_of_ge small),add_zero]
        linarith only [le,bd]
      · simp only [if_pos (lt_of_not_ge small)]
        have inc : classSites C (h*p) s X ⊆ multiples s X (h*p) :=
          fun k km => mem_filter.mpr ⟨(mem_filter.mp km).1,(mem_filter.mp km).2.1⟩
        have le' : ((classSites C (h*p) s X).card:ℝ) ≤ (multiples s X (h*p)).card := by exact_mod_cast card_le_card inc
        have fit := (mem_filter.mp pm).2
        have pos := Nat.mul_pos hh (fp p pm).pos
        have hi := (multiples_bounds s X (h*p) pos fit).2
        have unit : 1≤(X:ℝ)/(h*p:ℕ) := (one_le_div (by exact_mod_cast pos)).mpr (by exact_mod_cast fit)
        rw [idn] at hi unit
        linarith only [le,le',hi,unit,non]
  have all := sum_le_sum one
  rw [←ident] at all
  simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,←mul_sum] at all
  have dc : ((F.filter (fun p => p ∣ h)).card:ℝ) ≤ h.primeFactors.card := by
    exact_mod_cast card_le_card (fun p pm => Nat.mem_primeFactors.mpr
      ⟨fp p (mem_filter.mp pm).1,(mem_filter.mp pm).2,hh.ne'⟩)
  have reci : reciprocal F ≤ reciprocal Q := sum_le_sum_of_subset_of_nonneg
    (filter_subset ..) (fun _ _ _ => by positivity)
  change _ ≤ _*(3*β*H)+3*β*H*reciprocal F + 2*H*reciprocal V at all
  change _ ≤ β*H*_
  nlinarith only [all,mul_le_mul_of_nonneg_right dc (show 0≤3*β*H by positivity),
    mul_le_mul_of_nonneg_left reci (show 0≤3*β*H by positivity),mul_le_mul_of_nonneg_left sh nn]

/-- Convert the conditional first moment into many class sites with a
bounded number of tested prime bases. -/
private theorem retain (Q : Finset ℕ) (C : ℕ → Prop) [DecidablePred C]
    (s X h K : ℕ) (β H A : ℝ) (bn : 0≤β) (hn : 0≤H) (kp : 0<K)
    (low : β*H/4 ≤ (classSites C h s X).card)
    (sum_bd : ∑ k ∈ classSites C h s X, ((hitBases Q s X h k).card:ℝ) ≤ β*H*A)
    (cut : 8*A ≤ K) :
    β*H/8 ≤ ((classSites C h s X).filter (fun k => (hitBases Q s X h k).card≤K)).card := by
  let M := classSites C h s X
  let G := M.filter (fun k => (hitBases Q s X h k).card≤K)
  have sub : G ⊆ M := filter_subset ..
  have count : ((M \ G).card:ℝ)+G.card=M.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
  have bad : ((M \ G).card:ℝ)*K ≤ ∑ k ∈ M, ((hitBases Q s X h k).card:ℝ) := by
    calc
      _ = ∑ _k ∈ M \ G, (K:ℝ) := by simp
      _ ≤ ∑ k ∈ M \ G, ((hitBases Q s X h k).card:ℝ) := by
        apply sum_le_sum; intro k km
        obtain ⟨inside,no⟩ := mem_sdiff.mp km
        have ne : ¬(hitBases Q s X h k).card≤K := fun h => no (mem_filter.mpr ⟨inside,h⟩)
        exact_mod_cast (by omega : K ≤ (hitBases Q s X h k).card)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  have cap : ((M \ G).card:ℝ) ≤ β*H/8 := by
    apply le_of_mul_le_mul_right (a:=(K:ℝ)) _ (by exact_mod_cast kp)
    nlinarith only [bad.trans sum_bd,mul_le_mul_of_nonneg_left cut (mul_nonneg bn hn)]
  change β*H/8 ≤ (G.card:ℝ)
  change β*H/4 ≤ (M.card:ℝ) at low
  linarith only [low,count,cap]

/-- Conditional witness reciprocal mass. Every member of the family forces
membership in the same set of charged sites on the fixed smooth class. -/
theorem family (P Q F sites : Finset ℕ) (Y s X D b R N K : ℕ) (a : ℕ → ℕ)
    (L : ℝ) (large : 100≤L) (hy : 2≤Y) (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (qp : ∀ p ∈ Q, Nat.Prime p ∧ p∉P)
    (dp : 0<D) (long : 100*L*Real.log Y ≤ Real.log D)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (err : Real.exp (-4*L) ≤ probability P B/2)
    (pos : ∀ h ∈ F, 0<h) (supp : ∀ h ∈ F, h.primeFactors ⊆ tested Q X h)
    (bases : ∀ h ∈ F, h.primeFactors.card ≤ R)
    (degree : ∀ h ∈ F, h.primeFactorsList.length ≤ N)
    (wide : ∀ h ∈ F, h*2^(a h)*D ≤ X)
    (top : ∀ h ∈ F, X/h ≤ 2^(a h+b))
    (apos : ∀ h ∈ F, 0<a h) (thin : ∀ h ∈ F, (4:ℝ)*b/(a h)≤probability P B)
    (cut : 8*(3*(R:ℝ)+3*reciprocal Q+2) ≤ K)
    (forced : ∀ h ∈ F, classSites (fun n => part P n ∈ B) h s X ⊆ sites) :
    (probability P B*X/8)*reciprocal F ≤ sites.card*(((K+N).choose N):ℝ) := by
  let β := probability P B
  let C := fun n => part P n ∈ B
  let G := fun h => (classSites C h s X).filter (fun k => (hitBases Q s X h k).card≤K)
  have bn : 0≤β := (probability_bounds P B (fun p pm => (pp p pm).1)).1
  have reci : 0≤reciprocal Q := sum_nonneg (fun _ _ => by positivity)
  have kp : 0<K := by by_contra! z; simp [show K=0 by omega] at cut; linarith [Nat.cast_nonneg (α:=ℝ) R]
  apply retained_mass F sites G _ _ (fun h hm => Subset.trans (filter_subset ..) (forced h hm))
  · intro h hm
    have hh := pos h hm
    have rough (p) (pm : p∈P) : ¬p ∣ h := fun dv =>
      (qp p (mem_filter.mp (supp h hm (Nat.mem_primeFactors.mpr ⟨(pp p pm).1,dv,hh.ne'⟩))).1).2 pm
    have pow1 : 1 ≤ 2^(a h) := Nat.one_le_pow _ _ (by decide)
    have fit : h*D≤X := (show h*D≤h*2^(a h)*D by
      exact Nat.mul_le_mul_right D (by simpa using Nat.mul_le_mul_left h pow1)).trans (wide h hm)
    obtain ⟨bl,bu⟩ := class_count P Y s X h D L large hy pp hh rough dp long fit B err
    have mo := moment Q C s X h (a h) b β bn hh (apos h hm) (fun p pm => (qp p pm).1)
      (top h hm) (thin h hm) bu (by
        intro p pm _ le
        have pq := qp p (mem_filter.mp pm).1
        have rp (r) (rm : r ∈ P) : ¬r ∣ h*p := fun dv => by
          obtain dh | dp := (pp r rm).1.dvd_mul.mp dv
          · exact rough r rm dh
          · exact pq.2 (((Nat.prime_dvd_prime_iff_eq (pp r rm).1 pq.1).mp dp) ▸ rm)
        exact (class_count P Y s X (h*p) D L large hy pp (Nat.mul_pos hh pq.1.pos)
          rp dp long ((Nat.mul_le_mul_right D (Nat.mul_le_mul_left h le)).trans (wide h hm)) B err).2)
    have bound := retain Q C s X h K β ((X:ℝ)/h) _ bn (by positivity) kp bl mo (by
      have le : (h.primeFactors.card:ℝ)≤R := by exact_mod_cast bases h hm
      linarith)
    convert bound using 1; ring
  · intro k _
    apply le_trans _ (retained_multiplicity Q F s X k K N (fun p pm => (qp p pm).1) pos supp degree)
    apply card_le_card; intro h mem
    obtain ⟨hm,hit⟩ := mem_filter.mp mem
    obtain ⟨site,rank⟩ := mem_filter.mp hit
    obtain ⟨idx,dv,_⟩ := mem_filter.mp site
    exact mem_filter.mpr ⟨hm,mem_filter.mpr ⟨mem_filter.mpr ⟨idx,dv⟩,rank⟩⟩

/-- The rank and dyadic thresholds are chosen here. Class probability
appears only in the length requirement and the single density factor;
it does not occur in the multiplicity exponent. -/
theorem uniform_family (P Q F sites : Finset ℕ) (Y s X N : ℕ)
    (L : ℝ) (large : 100≤L) (hy : 2≤Y) (pp : ∀ p ∈ P, Nat.Prime p ∧ p≤Y)
    (qp : ∀ p ∈ Q, Nat.Prime p ∧ p∉P)
    (B : Set (Nat.factoredNumbers P)) [DecidablePred (· ∈ B)]
    (err : Real.exp (-4*L) ≤ probability P B/2)
    (pos : ∀ h ∈ F, 0<h) (supp : ∀ h ∈ F, h.primeFactors ⊆ tested Q X h)
    (degree : ∀ h ∈ F, h.primeFactorsList.length ≤ N)
    (room : ∀ h ∈ F, 2048*L*Real.log Y ≤ probability P B * Real.log ((X/h:ℕ):ℝ))
    (forced : ∀ h ∈ F, classSites (fun n => part P n ∈ B) h s X ⊆ sites) :
    (probability P B*X/8)*reciprocal F ≤ sites.card*Real.exp (32*(N+reciprocal Q+1)) := by
  let β := probability P B
  let v := L*Real.log Y
  let j := ⌈200*v⌉₊
  let z := ⌈4*((j:ℝ)+1)/β⌉₊+1
  let K := ⌈8*(3*(N:ℝ)+3*reciprocal Q+2)⌉₊
  let a := fun h => Nat.log 2 (X/h)-j
  have bp : 0<β := by dsimp [β]; linarith [Real.exp_pos (-4*L)]
  have b1 : β≤1 := (probability_bounds P B (fun p pm => (pp p pm).1)).2
  have loglow : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have loghi : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have yl := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hy : (2:ℝ)≤Y)
  have vp : 1≤v := by
    dsimp [v]
    nlinarith only [mul_le_mul_of_nonneg_right large (show 0≤Real.log Y by linarith),yl,loglow]
  have jlo : 200*v ≤ (j:ℝ) := Nat.le_ceil _
  have jhi : (j:ℝ) ≤ 200*v+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have zp : 0<z := by dsimp [z]; omega
  have zlo : 4*((j:ℝ)+1) ≤ β*(z:ℝ) := by
    have h := (div_le_iff₀ bp).mp (Nat.le_ceil (4*((j:ℝ)+1)/β))
    dsimp [z]; push_cast; nlinarith only [h,bp.le]
  have zhi : β*(z:ℝ) ≤ 4*((j:ℝ)+1)+2*β := by
    have up := Nat.ceil_lt_add_one (by positivity : 0≤4*((j:ℝ)+1)/β)
    have h := mul_le_mul_of_nonneg_right up.le bp.le
    rw [add_mul,div_mul_cancel₀ _ bp.ne',one_mul] at h
    dsimp [z]; push_cast; nlinarith only [h]
  have minimum (h) (hm : h ∈ F) : 2^(j+z) ≤ X/h := by
    have fit := room h hm
    change 2048*L*Real.log Y ≤ β*_ at fit
    have xpos : X/h≠0 := by
      intro zero; rw [zero,Nat.cast_zero,Real.log_zero,mul_zero] at fit
      dsimp [v] at vp; nlinarith only [fit,vp]
    have step : ((j+z:ℕ):ℝ)*Real.log 2 ≤ Real.log ((X/h:ℕ):ℝ) := by
      apply le_of_mul_le_mul_left (a:=β) _ bp
      have one := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loghi
        (Nat.cast_nonneg (j+z))) bp.le
      push_cast at one ⊢
      dsimp [v] at jhi vp
      nlinarith only [one,fit,zhi,jhi,vp,b1,mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg j)]
    have hle := Real.exp_le_exp.mpr step
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero xpos)] at hle
    exact_mod_cast hle
  have lelog (h) (hm : h ∈ F) := Nat.le_log_of_pow_le (by decide : 1<2) (minimum h hm)
  have addlog (h) (hm : h ∈ F) : a h+j=Nat.log 2 (X/h) := by
    have := lelog h hm; dsimp [a]; omega
  have cutoff : 100*L*Real.log Y ≤ Real.log ((2^j:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]; norm_num only [Nat.cast_ofNat]
    dsimp [v] at jlo
    nlinarith only [mul_le_mul_of_nonneg_left loglow (Nat.cast_nonneg j),jlo]
  have M : 0≤reciprocal Q := sum_nonneg fun _ _ => by positivity
  have bd := family P Q F sites Y s X (2^j) (j+1) N N K a L large hy pp qp (by positivity)
    cutoff B err pos supp (fun h hm => (show h.primeFactors.card ≤ h.primeFactorsList.length from
      List.toFinset_card_le _).trans (degree h hm)) degree (by
      intro h hm
      rw [Nat.mul_assoc,←pow_add,addlog h hm]
      have nz : X/h≠0 := Nat.ne_of_gt ((pow_pos (by decide : 0<2) _).trans_le (minimum h hm))
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (pos h hm)).mp (Nat.pow_log_le_self 2 nz)
    ) (by
      intro h hm; rw [←Nat.add_assoc,addlog h hm]; exact (Nat.lt_pow_succ_log_self (by decide) _).le
    ) (fun h hm => by have := lelog h hm; dsimp [a]; omega) (by
      intro h hm
      have za : z ≤ a h := by have := lelog h hm; dsimp [a]; omega
      apply (div_le_iff₀ (by exact_mod_cast zp.trans_le za : (0:ℝ)<a h)).mpr
      push_cast
      exact zlo.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast za) bp.le)
    ) (Nat.le_ceil _) forced
  apply bd.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have kh : (K:ℝ)≤8*(3*(N:ℝ)+3*reciprocal Q+2)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have choose : (((K+N).choose N):ℝ) ≤ (2:ℝ)^(K+N) := by exact_mod_cast Nat.choose_le_two_pow (K+N) N
  apply choose.trans
  rw [←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul,Real.exp_le_exp]
  have le := mul_le_mul_of_nonneg_left loghi (Nat.cast_nonneg (α:=ℝ) (K+N))
  push_cast at le ⊢
  nlinarith only [le,kh,M,Nat.cast_nonneg (α:=ℝ) N]

#print axioms uniform_family
#print axioms family
#print axioms moment
#print axioms shell
#print axioms class_count
end
end Erdos708.ConditionalRank
