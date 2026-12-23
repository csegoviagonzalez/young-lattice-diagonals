# From the paper to the proofs

The section numbers follow [Young-lattice diagonals with symmetric polynomials](https://arxiv.org/abs/2608.22561). Each link opens the source at the corresponding declaration.

[YoungLattice.lean](YoungLattice.lean) uses the namespace `YoungLattice`. [YoungAnalysis.lean](YoungAnalysis.lean) and [Bridge.lean](Bridge.lean) both use `YoungAnalytic`. The latter file identifies the finite partition sums with the analytic coefficients.

The excess is $k=r-1$ and the depth is $d$. The [harmonic sequence](YoungAnalysis.lean#L510) starts at index zero, so its first term is one. [`Eweighted`](YoungLattice.lean#L838) divides each monomial symmetric sum by the product of the part factorials. [`Ehat`](YoungLattice.lean#L394) omits that divisor. The logarithm in §4 is a separate weight.

| Section | Results in Lean |
| --- | --- |
| §2 · Symmetric polynomials | [Monomial orbits](YoungLattice.lean#L377) and [Newton’s identities](YoungLattice.lean#L1541) |
| §3 · Diagonals | [Finite product](YoungLattice.lean#L1007), [analytic coefficient](Bridge.lean#L108), [harmonic limit](Bridge.lean#L103) and [total mass](YoungAnalysis.lean#L1064) |
| §4 · Logarithmic weights | [Locally uniform asymptotic](YoungAnalysis.lean#L1143), [fixed excess](Bridge.lean#L165), [total weighted mass](YoungAnalysis.lean#L1325) and [convergence in ℓ¹](YoungAnalysis.lean#L1398) |
| §5 · Assembly | [Espinosa’s theorem](YoungLattice.lean#L757) and [harmonic segments](YoungLattice.lean#L747) |
| §6 · Excess and depth | [First-column removal](YoungLattice.lean#L1132), [depth limits](Bridge.lean#L249) and [the two decompositions](YoungAnalysis.lean#L2366) of $e^{\gamma}$ |
| §6 · Zeta values | [Depth expansion](YoungAnalysis.lean#L2154), [partition blocks](YoungAnalysis.lean#L1945), [Abel limit](YoungAnalysis.lean#L2254), [Newton recurrence](YoungAnalysis.lean#L2668) and [ordinary zeta values](YoungAnalysis.lean#L3405) |
| §7 · Nonnegative alphabets | [Square-summable expansion](YoungAnalysis.lean#L328), [finite mass criterion](YoungAnalysis.lean#L439), [limiting proportions](YoungAnalysis.lean#L3020) and [prime alphabet](YoungAnalysis.lean#L2902) |

## Scope

The finite identities use rational alphabets. The formal exponential identity over the polynomial ring in indeterminates lies outside this development. The calculations cover selected entries of the numerical table, including [the third diagonal constant](YoungAnalysis.lean#L3508).

The prime example uses a [convergent series](YoungAnalysis.lean#L2885) for the Meissel–Mertens constant. Lean proves the [equivalence of the classical sum and product asymptotics](YoungAnalysis.lean#L3920). An independent proof of either asymptotic lies outside this development.

[Verification instructions](README.md) · [Axiom audit](Audit.lean#L10)
