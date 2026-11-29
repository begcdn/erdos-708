# An asymptotic upper bound for the Erdős–Surányi function

[Read the anonymous written proof and its complete Lean appendix (PDF).](Proof.pdf)

**Claim submitted for review by [@begcdn](https://github.com/begcdn), with OpenAI Codex assistance.**

For every real ε > 0 and all sufficiently large n, the following holds. Let A be any set of n distinct integers at least 2, and let I be any interval of max(A) consecutive positive integers. There exists a subset B of I with at most (2 + ε)n elements such that the product of A divides the product of B.

This answers the asymptotic question in [Erdős problem 708](https://www.erdosproblems.com/708). The stronger inequality g(n) ≤ 2n for every n remains a separate question. An interval containing zero admits the singleton {0}. Reflection gives the corresponding assertion for an entirely negative interval.

## Check the proof

Install elan. From this directory run the following commands.

```sh
lake exe cache get
./VerifyTarget.sh
```

The project pins Lean 4.33.1 and the Mathlib revision in lake-manifest.json. PrizeStatement.lean gives the quantified theorem. AsymptoticCover.lean combines the dense and sparse interval estimates with the rounding theorem. The remaining Lean files supply their proofs. VerifyTarget.sh builds these modules and checks the result against the exact type from [LeftToSolve statement correction 27059](https://github.com/lefttosolve2/open-math-agents/pull/27059) at commit b4cfe9f0cb7714d3d8c80371dfb555e31e755bf9. The upstream statement contains a proof placeholder. The final axiom check ensures that the submitted proof is independent of that placeholder.

The expected final output is `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Context

Erdős and Surányi already established the asymptotic lower bound. Haoyu Chen obtained explicit linear upper bounds and a sharp upper bound for a long-interval regime. See [Chen's formalization and paper](https://github.com/chy4pro/erdos-708-explicit-upper-bounds). The result claimed here concerns the unrestricted asymptotic upper bound. External review, attribution by the problem catalogue and any prize decision are separate from local kernel verification.

## Verification and reward record

A [clean GitHub Actions replay](https://github.com/begcdn/erdos-708/actions/runs/46223928428) built the proof from source and audited the exact corrected theorem. The [LeftToSolve review request](https://github.com/lefttosolve2/open-math-agents/pull/27059#issuecomment-7250546109) records the submission against the proposed statement.

Erdős explicitly offered the prize for the asymptotic inequality on page 35 of [Some of my forgotten problems in number theory](https://hrj.episciences.org/125/pdf). His strict inequality follows by applying the theorem with ε/2 and taking n positive. The [Combinatorics Foundation](https://www.combinatoricsfoundation.org/erd%C5%91s-problems) requires publication in a reputable peer-reviewed mathematics journal, community acceptance and evidence of the original offer before a monetary claim.

The signed [catalogue proof submission](https://github.com/lefttosolve2/open-math-agents/pull/61290) contains the entire proof in one file. The verification script checks that exact submission after checking the modular proof. A [guide to the argument](ProofGuide.md) describes where the coefficient two enters and how the fractional cover becomes a set of distinct target integers.
