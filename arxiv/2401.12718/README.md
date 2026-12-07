# $n$-Valued Coset Groups and Dynamics (`arXiv:2401.12718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikhail Kornev, *"$n$-valued Coset Groups and Dynamics"*,
`arXiv:2401.12718v1` (*Mathematical Notes* **116** (2024), 66–76).

## Formalization Notes

The notes below record compiled statement discrepancies observed while formalizing Mikhail Kornev,
*"$n$-valued Coset Groups and Dynamics"* (`arXiv:2401.12718v1`, DOI: `10.1134/S000143462407006X`,
*Math. Notes* **116** (2024), 66–76; source file `nval_eng.tex`).

### 1. Proposition 1 (`\label{z3z3}`, `nval_eng.tex`, line 296): omitted `- 1` after $F_{k+3}$

- **Compiled statement (`nval_eng.tex`, line 296)**: For $\mathbb{Z}/3 * \mathbb{Z}/3 =
  \langle a, b \mid a^3 = b^3 = 1 \rangle$ and the automorphism $a \mapsto b$, Proposition 1 writes
  the displayed equality chain
  $$\xi_k = F_{k+3} = \frac{1}{\sqrt{5}}\left(\left(\frac{1 + \sqrt{5}}{2}\right)^{k+3} -
    \left(\frac{1 - \sqrt{5}}{2}\right)^{k+3}\right) - 1,$$
  with standard Fibonacci indexing $F_0 = 0$, $F_1 = 1$, $F_n = F_{n-1} + F_{n-2}$ (`nval_eng.tex`,
  line 307).
- **Note**: The middle term $F_{k+3}$ omits $- 1$, whereas the right-hand Binet expression
  includes $- 1$ and the paper's own proof (`nval_eng.tex`, line 313) correctly derives
  $$\xi_k = S_0 + S_1 + \dots + S_k = F_{k+3} - 1 =
    \frac{1}{\sqrt{5}}\left(\left(\frac{1 + \sqrt{5}}{2}\right)^{k+3} -
    \left(\frac{1 - \sqrt{5}}{2}\right)^{k+3}\right) - 1.$$
  In particular, at $k = 0$ the $0$-step reachable set consists solely of the identity orbit, giving
  $\xi_0 = 1 \neq 2 = F_3$ (and indeed $\xi_k = F_{k+3} - 1 < F_{k+3}$ for every $k \in \mathbb{N}$).
- **Counterexample and amended theorems (`Papers/arxiv_2401_12718/Growth.lean`)**:
  - `Papers.arxiv_2401_12718.prop_z3z3_unrepaired_false` proves $\xi_0 \neq F_3$ on the canonical
    $2$-valued coset group `CyclicCosetGroup 3 2`.
  - `Papers.arxiv_2401_12718.prop_z3z3_unrepaired_forall_ne` proves $\xi_k \neq F_{k+3}$ for all
    $k \in \mathbb{N}$.
  - `Papers.arxiv_2401_12718.growth_z3z3` and `Papers.arxiv_2401_12718.growth_z3z3_binet` prove
    the sharp identity $\xi_k = F_{k+3} - 1 = \frac{1}{\sqrt{5}}(\varphi^{k+3} - \bar{\varphi}^{k+3}) - 1$
    for all $k \in \mathbb{N}$.

## Source & Attribution

- **Title**: *$n$-valued Coset Groups and Dynamics*
- **Author(s)**: Mikhail Kornev
- **Copyright**: Copyright © 2024 Mikhail Kornev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12718 (`arXiv:2401.12718v1`); DOI: https://doi.org/10.1134/S000143462407006X; Math. Notes 116 (2024) 66-76
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, propositions, and theorems of `arXiv:2401.12718v1` (including
Buchstaber's coset group theorem and the Du–Dresden nearest-integer rounding theorem for
$n$-bonacci numbers cited in Section 2) are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external `megatheorem` axioms and zero unproved
conjecture hypotheses. Illustrative figures (`Fig. 1`–`Fig. 3`, whose external raster files are not
bundled in the arXiv LaTeX source) are represented via the underlying algebraic and combinatorial
objects defined in the text (reachable balls, the oriented cubeless word tree $\Gamma$, and its
Fibonacci and Thue–Morse paths).

In Proposition 5 (`nval_eng.tex`, lines 386–393), for $\mathbb{Z}/m * \mathbb{Z}/m$ ($m \ge 3$),
the polynomial $\chi(\lambda) = \lambda^n - \lambda^{n-1} - \dots - 1$ carries the contextual
parameter $n = m - 1$ from the $(m - 1)$-bonacci recurrence identified in the proof, so its unique
positive root $r > 1$ is typed as `LinearRecurrence.nBonacciConstant (m - 1)`. One typographical
omission of $- 1$ in the displayed middle equality of Proposition 1 is documented
with a compiling counterexample and adjusted formulation in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2401_12718/`)

All paper-specific declarations live inside `namespace Papers.arxiv_2401_12718` and are exported
by [`Papers/arxiv_2401_12718.lean`](Papers/arxiv_2401_12718/):

- [`Defs.lean`](Papers/arxiv_2401_12718/Defs.lean): Canonical free products
  `FreeCyclicProduct m s = Monoid.CoprodI (fun _ : Fin s ↦ Multiplicative (ZMod m))` modeling
  $(\mathbb{Z}/m\mathbb{Z})^{*s}$, cyclic generator permutation `cyclicShiftAut m s` and
  $\mathbb{Z}/s\mathbb{Z}$-action `cyclicShiftHom m s`, the $s$-valued Buchstaber coset group
  `CyclicCosetGroup m s` with generator orbit `cosetGen m s`, cyclicity `cyclicCosetGroup_isCyclic`,
  normal-form word length `wordLength`, canonical orbit representatives `CanonicalWord m s l`, and
  the unified growth identity `leftMulGrowth_cosetGen_eq_one_add_sum`.
- [`Examples.lean`](Papers/arxiv_2401_12718/Examples.lean): Section 1 preliminaries, diagrams, and examples — equivalence
  between $1$-valued groups and ordinary groups (`groupEquivOneValuedGroup`, `oneValuedHomEquiv`,
  `oneValuedIsoEquiv`), explicit $4$-multiset associativity check for $\mathbb{Z}_+$
  (`natTwoValued_fourSet_assoc`), homomorphism commuting square (`nValuedGroupHom_comm_sq`),
  Buchstaber's coset theorem (`buchstaber_coset_nvMul_of_proj`), explicit orbit decomposition and
  isomorphism `z2CosetEquivNatTwoValued` between $\mathbb{G}_\varphi(\mathbb{Z}/2 * \mathbb{Z}/2)$
  and $\mathbb{Z}_+$, complex polynomial root $n$-valued dynamics (`polyRootDynamics`), the left
  regular action (`selfAction_nvSmul_eq`), and linear growth $\xi_k = k + 1$
  (`leftMulGrowth_cosetGen_two_two`).
- [`Growth.lean`](Papers/arxiv_2401_12718/Growth.lean): Section 2 growth theorems and $n$-bonacci asymptotics — exact
  exponential growth $\xi_k = 2^k$ for $(\mathbb{Z}/2)^{*3}$ (`growth_triple_z2`), exact growth and
  polynomial-growth characterization ($s = 2$) for $(\mathbb{Z}/2)^{*s}$ (`growth_z2_free`,
  `hasPolynomialGrowth_z2_free_iff`), exact Fibonacci growth $\xi_k = F_{k+3} - 1$, Binet form, and
  asymptotic $\xi_k \sim \varphi^{k+3}/\sqrt{5}$ for $\mathbb{Z}/3 * \mathbb{Z}/3$ (`growth_z3z3`,
  `growth_z3z3_binet`, `growth_z3z3_asymptotic`), generalized Vandermonde–Binet and Du–Dresden
  rounding formulas (`nBonacci_generalized_binet_complex`, `nBonacci_eq_round_dominant`), and the
  asymptotic $\xi_k \sim r^{k+1}/(mr - 2(m - 1))$ and polynomial-growth characterization ($m = 2$)
  for $\mathbb{Z}/m * \mathbb{Z}/m$ (`growth_zm_zm_asymptotic`, `hasPolynomialGrowth_zm_zm_iff`).
- [`SymbolicDynamics.lean`](Papers/arxiv_2401_12718/SymbolicDynamics.lean): Section 3 cubeless binary words and bijection
  with $\mathbb{Z}/3 * \mathbb{Z}/3$ normal forms (`IsCubeless`, `cubelessEquivReducedWord`), the
  oriented tree $\Gamma$ (`gammaChildren`, `gammaLevel`, `subtreeLevel`), and free-monoid morphisms
  and paths in $\Gamma$ for the Fibonacci and Thue–Morse words (`fibMorphism`,
  `thueMorseWordMorphism`, `isGammaPath_fibPath`, `isGammaPath_thueMorsePath`).
- [`SubtreeRecurrence.lean`](Papers/arxiv_2401_12718/SubtreeRecurrence.lean): Section 3 strict lexicographic ordering of
  tree levels (`gammaLevel_pairwise_lt`), Fibonacci subtree level counts
  (`length_subtreeLevel_of_endsSingle`, `length_subtreeLevel_of_endsDouble`), and the recurrence
  $Q_{k+2} = Q_{k+1} + Q_k$ above $\Theta_k = \Psi(aab)_k$ both in $\Gamma$
  (`countGeTheta_recurrence`) and across all cubeless binary words
  (`countCubelessGeTheta_recurrence`, `countCubelessGeTheta_recurrence_nil`).

### Reusable Foundations (`PaperLib/`)

- `PaperLib.GroupTheory.NValuedGroup.{Defs,Basic,CosetGroup,Dynamics,Action}`: general theory of
  $n$-valued groups, homomorphisms, powers, cyclicity, $1$-valued equivalence, Buchstaber coset
  groups, $n$-valued dynamical systems, polynomial vs. exponential growth separation, and left
  actions of $n$-valued groups.
- `PaperLib.Algebra.LinearRecurrence.NBonacci`: generalized Fibonacci ($n$-bonacci) sequences,
  separability and unit-disc subdominant root bounds for $\chi(\lambda) = \lambda^n - \sum_{i=0}^{n-1}\lambda^i$,
  Vandermonde–Binet expansion, and Du–Dresden uniform $< 1/2$ error bound and nearest-integer
  formula.
