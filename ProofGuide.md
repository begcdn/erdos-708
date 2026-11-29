# Reading the proof of the asymptotic bound

Write $X=\max A$, $m=|A|$, and $I=\{s+1,\ldots,s+X\}$. A subset of $I$ covers $A$ exactly when its sum of $p$-adic valuations dominates the corresponding sum for $A$ at every prime $p$. The proof first relaxes selection of each target integer $b$ to a variable $0\le y_b\le1$. The objective is to minimize $\sum_b y_b$. Only primes dividing the inputs can have positive demand.

## Where the coefficient two enters

For an attaining fractional cover there are prime weights $0\le z_p\le1$. Write $w(t)=\sum_p z_p v_p(t)$ and $u_+=\max(u,0)$. The crucial identity is

$$\sum_{b\in I}y_b=\sum_{a\in A}w(a)-\sum_{b\in I}(w(b)-1)_+.$$

The unit subtraction comes from the capacity of a single target position. Since $w(a)\le2+(w(a)-2)_+$, it suffices to bound the source excess above two by the target excess above one, up to an error that is small relative to $m$. This reduces a simultaneous family of divisibility constraints to an inequality for a single system of prices. The identity, including attainment and the bound on each price, is proved in [CoverDuality.lean](CoverDuality.lean).

## The uniform estimate over interval lengths

When $X\le Km$ for fixed $K$, the excess comparison holds even with all of $[1,X]$ on the source side, with error $\eta X+C_\eta$ independent of the translate. Taking $\eta$ small in terms of $K$ and then $m$ large makes this error small compared to $m$. Rounding incurs at most one extra position per relevant prime, and $\pi(X)=o(m)$ in this range. See [DenseComparison.lean](DenseComparison.lean) and [DenseIntegralCover.lean](DenseIntegralCover.lean).

For large $L=\log(X/m)$ the proof needs an error measured against the actual source set. There are two overlapping estimates. One applies once $L$ exceeds a fixed multiple of $1+\log(\log X/\log 2)$. The other applies when $\log\log X\ge cL$ for any fixed $c>0$ and $L$ is sufficiently large. After the first estimate fixes its constant, one can choose $c$ small enough that every sufficiently large $L$ lies in at least one range. See [ComplementaryRange.lean](ComplementaryRange.lean) and the theorem named `sparse` in [AsymptoticCover.lean](AsymptoticCover.lean).

The second range uses the dual identity again. Either the target excess already pays the entire source excess, or the mean prime price is bounded. In the latter case both the number of saturated target positions and their total price are at most $84Lm$. This budget allows selection of a band of primes with small loss. Separating the contributions below and above the band, then comparing disjoint high- and low-price classes, gives a total excess error at most $39\eta m$. The exact estimates and their order of use appear in [SparseDualPrice.lean](SparseDualPrice.lean), [BandSource.lean](BandSource.lean), [ClassSum.lean](ClassSum.lean), and [SlowComparison.lean](SlowComparison.lean).

## Why rounding does not lose the leading constant

In a sparse interval $\pi(X)$ can exceed $m$. Retain the subfamily $G$ whose prime divisors are all at most $4m$. Its interval-to-cardinality ratio is at least $X/m$, so the uniform sparse fractional estimate still applies. Rounding its cover costs at most $\pi(4m)=o(m)$ additional positions. The rounding proof moves along a linear dependence between fractional valuation columns, choosing a cost-nonincreasing direction, until a coefficient reaches zero or one. It rounds the remaining fractional coefficients upward once there are at most as many as there are prime constraints. See [FractionalRounding.lean](FractionalRounding.lean).

Each excluded input has a prime divisor exceeding $4m$. The extension lemma uses such a prime to reserve a fresh multiple of the cofactor, and repairs the prime valuation demand across the family, using at most two further positions per excluded input. Consequently, if the retained cover costs $(2+\eta)|G|+\pi(4m)$, the extended cover costs at most $(2+\eta)|G|+\pi(4m)+2(m-|G|)$. See [LargePrimeExtension.lean](LargePrimeExtension.lean) and [IntegralCover.lean](IntegralCover.lean).

Finally take $k=\lfloor(2+\varepsilon)m\rfloor$. It depends only on $m$ and $\varepsilon$. Converting selected positions back to integers gives the required subset for every eligible $A$ and every interval. [PrizeStatement.lean](PrizeStatement.lean) carries out this last quantifier and indexing step. The complete derivations of the comparison estimates are in the linked Lean sources.
