module

public import Mathlib
public import PrizeStatement

/-!
# Erdős Problem 708 (Solution)

The definitions below are copied verbatim from `Challenge.lean`. The proof is begcdn's
formalization (`github.com/begcdn/erdos-708` at commit
`bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f`), whose main theorem is
`Erdos708.PrizeStatement.main`: for every `ε > 0` and all large `n` there is `k ≤ (2 + ε) n`
with `SizeSuffices n k`. `SizeSuffices` uses the windows `Ico m (m + max A)` with `1 ≤ m`; the
bridge below shifts them to `window start (max A) = Icc (start + 1) (start + max A)`.

The bridge proves membership `HasCoveringSize n k` for an explicit `k ≤ (2 + ε) n`
(`erdos_708_witness`), so the bound on `g n = sInf {k | HasCoveringSize n k}` does not come from
the junk value of `sInf ∅`.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace Erdos708

/-- The block $\{x + 1, \dots, x + L\}$ of `length` consecutive positive integers after `start`. -/
def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)

/-- `HasProductCover A start k` states that the window of $\max(A)$ consecutive positive integers
after `start` contains a subset $B$ of size at most $k$ whose product is divisible by
$\prod_{a \in A} a$. Writing $|B| \le k$ makes the predicate upward closed in $k$ and handles
short windows such as $A = \{2, \dots, n + 1\}$ where $\max(A) = n + 1 < g(n)$. -/
def HasProductCover (A : Finset ℕ) (start k : ℕ) : Prop :=
  ∃ B : Finset ℕ, B ⊆ window start (A.sup id) ∧ B.card ≤ k ∧
    (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

/-- `HasCoveringSize n k` states that every $n$-element subset $A \subseteq [2, \infty)$ of
natural numbers and every starting offset `start` admit a product cover of size at most `k`.
Restricting to positive windows matches [Er92c] without changing $g(n)$, since any window in
$\mathbb{Z}$ containing $0$ is covered by $\{0\}$ and negative windows reflect via $b \mapsto -b$.
-/
def HasCoveringSize (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ start : ℕ,
    HasProductCover A start k

/-- The Erdős–Surányi function $g(n)$: the minimal $k$ such that every $n$-element subset
$A \subseteq [2, \infty) \cap \mathbb{N}$ and every block $I$ of $\max(A)$ consecutive positive
integers admit $B \subseteq I$ with $|B| \le k$ and $\prod_{a \in A} a \mid \prod_{b \in B} b$.
Nonemptiness of $\{k : \mathbb{N} \mid \text{HasCoveringSize } n\ k\}$ holds by [Ch26]
(`erdos_708.variants.chen_twelve_n`), so `sInf` is the true minimum (`g 0 = 0`). -/
noncomputable def g (n : ℕ) : ℕ := sInf {k : ℕ | HasCoveringSize n k}

/-- begcdn's `SizeSuffices n k` (windows `Ico m (m + max A)`, `1 ≤ m`) gives
`HasCoveringSize n k` (windows `Icc (start + 1) (start + max A)`), taking `m = start + 1`. -/
theorem hasCoveringSize_of_sizeSuffices {n k : ℕ}
    (h : PrizeStatement.SizeSuffices n k) : HasCoveringSize n k := by
  intro A hcard htwo start
  obtain ⟨B, hB, hBcard, hdvd⟩ := h A hcard htwo (start + 1) (by omega)
  refine ⟨B, fun b hb ↦ ?_, hBcard, hdvd⟩
  have := Finset.mem_Ico.mp (hB hb)
  exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩

/-- For every `ε > 0` and all large `n`, some `k ≤ (2 + ε) n` is a covering size. -/
theorem erdos_708_witness :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (k : ℝ) ≤ (2 + ε) * n ∧ HasCoveringSize n k := by
  intro ε hε
  filter_upwards [PrizeStatement.main ε hε] with n ⟨k, hk, hsuff⟩
  exact ⟨k, hk, hasCoveringSize_of_sizeSuffices hsuff⟩

/--
Let $g(n)$ be minimal such that for any $A \subseteq [2, \infty) \cap \mathbb{N}$ with $|A| = n$
and any set $I$ of $\max(A)$ consecutive positive integers there exists some $B \subseteq I$ with
$|B| \le g(n)$ such that
$$\prod_{a \in A} a \mid \prod_{b \in B} b.$$
Is it true that $g(n) \le (2 + o(1)) n$?

See also [709](https://www.erdosproblems.com/709).
-/
theorem erdos_708 :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (2 + ε) * (n : ℝ) := by
  intro ε hε
  filter_upwards [erdos_708_witness ε hε] with n ⟨k, hk, hcov⟩
  exact (Nat.cast_le.mpr (Nat.sInf_le hcov)).trans hk

end Erdos708
