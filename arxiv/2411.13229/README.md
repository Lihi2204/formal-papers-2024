# *On cospectral graphons* (`arXiv:2411.13229`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jan Hladký, Daniel Iľkovič, Jared León, and Xichao Shu,
*On cospectral graphons* (`arXiv:2411.13229`, dated 2026-01-09; The Electronic Journal of
Combinatorics, DOI [`10.37236/13768`](https://doi.org/10.37236/13768)), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
axiom pillars.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered when formalizing
Jan Hladký, Daniel Iľkovič, Jared León, and Xichao Shu, *On cospectral graphons*
(`arXiv:2411.13229`, dated 2026-01-09, EJC DOI `10.37236/13768`), from
`main.tex` under standard Lean axioms.

### 1. Theorem 3.2 (`Spec(U) = Spec(W)` vs. full-space unitary intertwining)

- **Source location**: Section 3, Theorem 3.2, items `(iii)` and `(iv)`, and the proof of
  `(iii) → (iv)` (`main.tex` lines 145--154 and 193--199).
- **Note**: The paper defines $Spec(W)$ as the discrete multiset of eigenvalues of
  the compact symmetric Hilbert--Schmidt operator $T_W$ on $L^2([0, 1])$ satisfying Parseval's
  identity $\|W\|_2^2 = \sum_{\lambda \in Spec(W)} \lambda^2$ and $t(C_k, W) = \sum_{\lambda \in
  Spec(W)} \lambda^k$ ($k \ge 3$). As a multiset of nonzero eigenvalues with finite multiplicity,
  $Spec(W)$ determines the spectral multiplicity of every $\lambda \neq 0$, and therefore determines
  $T_W|_{(\ker T_W)^\perp}$ up to unitary equivalence, but does not record the dimension of the
  zero eigenspace $\ker T_W$.
  - In the proof of `(iii) → (iv)`, the orthogonal direct sum decomposition ranges over
    $\lambda \in Spec(W)$, which decomposes $(\ker T_W)^\perp$ rather than all of $L^2([0, 1])$
    when $\ker T_W \neq \{0\}$; extending the resulting isometry $T_0 \colon (\ker T_W)^\perp
    \to (\ker T_U)^\perp$ to a surjective isometry $T \colon L^2([0, 1]) \to L^2([0, 1])$
    intertwining $T_W$ and $T_U$ requires $\ker T_W$ and $\ker T_U$ to be linearly isometric (i.e.
    to have the same Hilbert-space dimension).
  - Equivalently, item `(iv)` is strictly stronger than `(i)`--`(iii)`: `(iv)` implies `(i)`--`(iii)`
    unconditionally (`Papers.arxiv_2411_13229.thm_spec_equiv_unconditional_four_to_three`),
    whereas `(iii)` does not imply `(iv)` in general.
- **Explicit counterexample on $[0, 1]^2$**: Define
  \[
    W(x, y):= \frac{1}{2}\min(x, y),
    \qquad
    U(x, y):= \mathbf{1}_{[0, 1/2]^2}(x, y)\,\min(2x, 2y)
  \]
  (`counterexampleW` and `counterexampleU` in `Papers/arxiv-2411.13229/SpecEquiv.lean`). Scaling by
  $x \mapsto 2x$ on $[0, 1/2]$ and integrating shows that $T_U$ has the exact same nonzero
  eigenvalues with multiplicity as $T_W$ (`counterexampleU_specMult_eq`), so $U$ and $W$ are
  cospectral and satisfy `(i)`, `(ii)`, and `(iii)`. However,
  - $T_W$ is injective ($\ker T_W = \{0\}$, `ker_integralCLM_counterexampleW_eq_bot`), whereas
  - $T_U$ annihilates $\mathbf{1}_{(1/2, 1]} \neq 0$ ($\ker T_U \neq \{0\}$,
    `ker_integralCLM_counterexampleU_ne_bot`),
  so no unitary operator $T \colon L^2([0, 1]) \to L^2([0, 1])$ can satisfy $T \circ T_W = T_U
  \circ T$ (`thm_spec_equiv_iii_not_implies_iv`). In `SpecEquiv.lean`, the entire chain
  `(i)`, `(ii)`, `(iii)`, `AreCospectral`, $\ker T_W = \bot$, $\ker T_U \neq \bot$, and the
  nonexistence of any full-space unitary intertwiner is formally verified under standard Lean
  axioms.
- **Formalization resolution**:
  - `thm_spec_equiv_three_way` establishes unconditionally that `(i)`, `(ii)`, `(iii)`,
    `AreCospectral U W`, and existence of a linear isometry equivalence
    $(\ker T_W)^\perp \simeq_{\mathrm{li}} (\ker T_U)^\perp$ intertwining the restricted operators
    are all equivalent.
  - `thm_spec_equiv_unconditional_four_to_three` proves the unconditional direction `(iv) → (iii)`.
  - `thm_spec_equiv_repaired` and `thm_spec_equiv_repaired_linearIsometryEquiv` prove the full
    four-way equivalence under the explicit kernel-isometry hypothesis
    `Nonempty (ker T_W ≃ₗᵢ[ℝ] ker T_U)`.
  - `thm_spec_equiv_iii_not_implies_iv` formally verifies all three conditions `(i)`, `(ii)`, `(iii)`
    and the negation of `(iv)` for `(counterexampleU, counterexampleW)`.

## Source & Attribution

- **Title**: *On Cospectral Graphons*
- **Author(s)**: Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu
- **Copyright**: Copyright © 2026 Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13229v1 (`arXiv:2411.13229v1`); DOI: https://doi.org/10.37236/13768; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every declaration in `Papers.arxiv_2411_13229` and its supporting `PaperLib`
  modules depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  In particular, the cited fractional-isomorphism approximation theorem of Hladký and Hng
  (Theorem 4.1, labeled Theorem 4 in Section 4) is proved directly under standard Lean axioms
  without introducing any external axiom pillars.
- **Open problem**: The equal-$L^1$ cospectral inapproximability problem from the end of Section 4
  is formulated cleanly as an explicit `Prop` predicate
  `Papers.arxiv_2411_13229.equalL1CospectralInapproximabilityProblem`.
- **Formalization notes / statement repair**: Equivalence `(iii) ↔ (iv)` in Section 3, Theorem 3.2
  requires an additional kernel-isometry hypothesis between
  $\ker T_W$ and $\ker T_U$; see `## Formalization Notes`. Without this hypothesis, `(i)`, `(ii)`,
  and `(iii)` hold unconditionally together with unitary intertwining on $(\ker T_W)^\perp \to
  (\ker T_U)^\perp$ (`thm_spec_equiv_three_way`), and `(iii)` does not imply full-space `(iv)`
  (`thm_spec_equiv_iii_not_implies_iv`).

## Module Layout

- `Papers/arxiv-2411.13229.lean`: top-level module exporting `Defs`, `SpecEquiv`, and
  `Inapproximability`.
- `Papers/arxiv-2411.13229/Defs.lean`: `IsUnitary`, `graphonL1Norm`, `IsZeroOneValued`,
  `TendstoGraphSequence`, and $L^1$/$L^2$/cut-distance bridges.
- `Papers/arxiv-2411.13229/SpecEquiv.lean`: unconditional three-way spectral equivalence and
  orthogonal-complement intertwining (`thm_spec_equiv_three_way`), unconditional `(iv) → (iii)`
  (`thm_spec_equiv_unconditional_four_to_three`), repaired four-way equivalence
  (`thm_spec_equiv_repaired`, `thm_spec_equiv_repaired_linearIsometryEquiv`), and the explicit
  $[0, 1]^2$ kernel-dimension counterexample (`counterexampleW`, `counterexampleU`,
  `thm_spec_equiv_iii_not_implies_iv`).
- `Papers/arxiv-2411.13229/Inapproximability.lean`:
  - Section 4 Hladký--Hng theorem (`thm_hladky_hng_general`, `thm_hladky_hng`).
  - Preparatory cut-distance $L^1$ inequality in the proof of Proposition 4.3
    (`integral_sub_le_cutDist`, `graphonL1Norm_sub_le_cutDist`) and Proposition 4.3
    (`prop_dist_norm_not_approx`, `prop_dist_norm_not_approx_general`).
  - Finite-graph cycle-trace identity and limit inheritance of cospectrality
    (`homDensity_cycleGraph_finiteGraphGraphon_eq_trace`,
    `areCospectral_finiteGraphGraphon_of_areCospectral`, `areCospectral_of_tendstoGraphSequence`).
  - Explicit cospectral inapproximable pair `constHalfGraphon` and `topLeftQuarterGraphon`
    (`thm_cospectralinaproximable`), open problem `equalL1CospectralInapproximabilityProblem`,
    and deterministic/non-vacuity witnesses (`halfCliqueGraph`, `tendstoGraphSequence_halfCliqueGraph`).
- Supporting reusable `PaperLib` modules (all under standard Lean axioms):
  - `PaperLib.Combinatorics.DenseGraphLimits.Spectrum.{Basic,ParsevalCycle,Cospectral}`:
    Hilbert--Schmidt spectral theory, Parseval identity, cycle-moment expansion, spectral
    equivalence, and unitary conjugacy on $(\ker T_W)^\perp$.
  - `PaperLib.Combinatorics.DenseGraphLimits.FractionalIsomorphism.{TreeMoments,Quotient,Equitable,RoundingApproximation,Approximation}`:
    rooted-tree profile laws, quotient graphon conditional-degree approximation, equitable
    partition switching regularization, McDiarmid coarse-equitable rounding, and the Hladký--Hng
    fractional-isomorphism graph approximation theorem.
- Source correspondence: derived from `main.tex` (`arXiv:2411.13229`,
  dated 2026-01-09).
