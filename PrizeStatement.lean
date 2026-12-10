module

public import AsymptoticCover

@[expose] public section

namespace Erdos708.PrizeStatement
open Finset Filter
noncomputable section

/-- The quantifiers and positive integer interval of lefttosolve2/open-math-agents#27059.
The uniform size k is an upper bound on the number of selected target integers. -/
def SizeSuffices (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card=n → (∀ a ∈ A,2≤a) → ∀ m : ℕ,1≤m →
    ∃ B : Finset ℕ,B⊆Ico m (m+A.sup id) ∧ B.card≤k ∧ (∏ a ∈ A,a) ∣ (∏ b ∈ B,b)

theorem main : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ,(k:ℝ)≤(2+ε)*n ∧ SizeSuffices n k := by
  intro ε ep
  obtain ⟨M,cover⟩ := AsymptoticCover.integral ε ep
  filter_upwards [eventually_ge_atTop (max 1 M)] with n large
  let k := ⌊(2+ε)*n⌋₊
  refine ⟨k,Nat.floor_le (by positivity),?_⟩
  intro A card lo m positive
  let S := A.image (fun a => a-1)
  have inject : Set.InjOn (fun a : ℕ => a-1) A := by
    intro a am b bm eqn; change a-1=b-1 at eqn; have := lo a am; have := lo b bm; omega
  have sc : S.card=n := (card_image_of_injOn inject).trans card
  have ne : S.Nonempty := card_pos.mp (sc ▸ (by omega : 0<n))
  have source : S⊆range (A.sup id) := by
    intro j jm
    obtain ⟨a,am,rfl⟩ := mem_image.mp jm
    have amax : a≤A.sup id := le_sup (f:=id) am
    have := lo a am
    exact mem_range.mpr (by omega)
  obtain ⟨T,ts,cost,dvd⟩ := cover S (m-1) (A.sup id) (sc ▸ (by omega : M≤n)) ne source
  let f := fun t : ℕ => m-1+t+1
  have inj : Function.Injective f := fun a b eqn => by dsimp [f] at eqn; omega
  refine ⟨T.image f,?_,?_,?_⟩
  · intro b bm
    obtain ⟨t,tm,rfl⟩ := mem_image.mp bm
    have lt := mem_range.mp (ts tm)
    exact mem_Ico.mpr (by dsimp [f]; constructor <;> omega)
  · rw [card_image_of_injective _ inj]
    apply Nat.le_floor
    rwa [sc] at cost
  · have e : (∏ j ∈ S,(j+1))=∏ a ∈ A,a := by
      unfold S
      rw [prod_image inject]
      exact prod_congr rfl (fun a am => by have := lo a am; omega)
    rw [prod_image inj.injOn,←e]
    exact dvd

#print axioms main
end
end Erdos708.PrizeStatement
