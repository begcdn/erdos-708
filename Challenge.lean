module

public import Mathlib

/-!
# Erdős Problem 708 (Challenge)

The definitions `window`, `HasProductCover`, `HasCoveringSize`, `g` and the theorem `erdos_708`
are copied verbatim from `google-deepmind/formal-conjectures#8104`
(`FormalConjectures/ErdosProblems/708.lean` at commit
`6933d7724cac36e49cf9d49e8863f6652ed52c00`), with the repository-specific `@[category …]`
attributes removed and `FormalConjecturesUtil` replaced by `Mathlib`. No other declaration of that
file is included here; the docstring of `g` refers to one of them (`chen_twelve_n`) only to explain
why `sInf` is the true minimum.

*References:*
- [erdosproblems.com/708](https://www.erdosproblems.com/708)
- [ErSu59] Erdős, Pál and Surányi, János, *Megjegyzések egy versenyfeladathoz* (*Bemerkungen zu
  einer Aufgabe eines mathematischen Wettbewerbs*). Mat. Lapok 10 (1959), 39–48.
- [Er92c] Erdős, P., *Some of my forgotten problems in number theory*. Hardy–Ramanujan J. 15
  (1992), 34–50.
- [Ch26] Chen, Haoyu, *Explicit upper bounds for the Erdős–Surányi function $g(n)$*. Zenodo
  preprint (2026). [doi:10.5281/zenodo.22660853](https://doi.org/10.5281/zenodo.22660853)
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
  sorry

end Erdos708
