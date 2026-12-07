# Relationships between Global and Local Monotonicity of Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Relationships between Global and Local Monotonicity of Operators** by
Pham Duy Khanh, Vu Vinh Huy Khoa, Juan Enrique Martínez-Legaz, and Boris S. Mordukhovich
(`arXiv:2403.20227v1` / `arXiv:2403.20227`).

## Source & Attribution

- **Title**: *Relationships between Global and Local Monotonicity of Operators*
- **Author(s)**: Pham Duy Khanh, Vu Vinh Huy Khoa, Juan Enrique Martínez-Legaz, Boris S. Mordukhovich
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.20227 (`arXiv:2403.20227` / `arXiv:2403.20227v1`); arXiv math.FA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, lemma, theorem, corollary, remark, and counterexample in
`arXiv:2403.20227v1` is formalized and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external unproven
assumptions:

- **Standing properness convention**: Section 1 specifies that operators $T$ are assumed proper
  ($\mathrm{dom}\, T \neq \varnothing$) throughout the paper. Where mathematically required (such as
  excluding the empty multifunction from vacuously satisfying local or coderivative criteria while
  failing global maximal monotonicity on nonempty Hilbert spaces), properness (`IsProper T` or
  `D.Nonempty`) is stated explicitly as a theorem hypothesis; results that hold even for empty
  domains omit it.
- **Two independent single-valued proofs**: Section 3 presents two independent proofs of Theorem 3.1.
  Both are formalized separately: the open-equivalence-class segment proof on locally convex real
  topological vector spaces, and the compact parameter-minimization proof, which holds on arbitrary
  real topological vector spaces without requiring local convexity.
- **Cited variational-analysis characterizations proved from first principles**: Pennanen's
  Hilbert-space equivalence between type-(A) and type-(B) local maximal monotonicity (Section 2) and
  both regular-coderivative characterizations of global and local maximal monotonicity on real
  Hilbert spaces (Lemma 6.1 from Chieu–Lee–Mordukhovich–Nghia and Lemma 6.2 from
  Khanh–Khoa–Mordukhovich–Phat, Section 6) are proved unconditionally under standard Lean axioms
  using Minty's theorem, the Borwein–Preiss smooth variational principle, and Mordukhovich's Asplund
  constrained sum rule.

All paper-specific declarations live inside `namespace Papers.arxiv_2403_20227` and are exported
via `Papers/arxiv_2403_20227.lean`.

## Section-to-Module Mapping

| Paper section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 1 & Section 2 | `Papers/arxiv_2403_20227/MonotoneDefs.lean` | Properness `IsProper` and partial single-valued lift `partialOp`; dual monotonicity `IsMonotoneRel`, `IsGlobalMonotone`, `IsGlobalMaximalMonotone`, `IsLocallyMonotoneAt` (neighborhood robustness), and local maximal monotonicity of types (A) and (B) (`IsLocallyMaximalMonotoneTypeA`, `IsLocallyMaximalMonotoneTypeB`, `IsLocallyMaximalMonotoneTypeA.isLocallyMaximalMonotoneTypeB`) on real topological vector spaces; Hilbert-space primal counterparts, Fréchet–Riesz `toDualOp` bridges, local hypomonotonicity `IsLocallyHypomonotoneAt`, and Pennanen's equivalence `isHilbertLocallyMaximalMonotoneTypeA_iff`. |
| Section 3 | `Papers/arxiv_2403_20227/SingleValued.lean` | Segment continuity `IsSegmentContinuous`; Theorem 3.1 via both the locally convex open-equivalence-class proof (`isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp`) and the general real-TVS compact-attainment proof (`isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp_tvs`), plus Hilbert primal corollaries (`isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_partialOp`); Remark 3.2 graph path-connectedness and discontinuous planar ray example `rayPlanarDiscontinuousFun`; Example 3.3 sharpness counterexamples (`nonConvexDomExampleOp`, `discontinuousStepFun`) and infinite-dimensional $\ell^2(\mathbb{N})$ witness `lpBallCubicDualOp`. |
| Section 4 (Propositions 4.1–4.3) | `Papers/arxiv_2403_20227/PlanarPaths.lean` | Nonnegative quadrant `nonnegQuadrant` and local quadrant comparability `HasLocalQuadrantOrderAt` / `HasLocalQuadrantOrder`; Proposition 4.1 endpoint extremality and constancy (`planar_path_extremal_of_fst_lt`, `planar_path_fst_const_of_fst_eq`); Proposition 4.2 arc-image local monotonicity equivalence (`hasLocalQuadrantOrderAt_iff_locallyMonotone_image`); Proposition 4.3 global componentwise monotonicity (`planar_path_components_monotone`). |
| Section 4 (Theorem 4.4 & Remarks 4.5–4.6) & Section 5 | `Papers/arxiv_2403_20227/UnivariateAndPlanar.lean` | Theorem 4.4 univariate path-connected-graph local-to-global monotonicity (`isSetMonotone_of_isPathConnected_graph`, `isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_of_isPathConnected_graph`); Remarks 4.5–4.6 univariate comparisons and step-operator counterexample (`monotone_iff_locally_nondecreasing`, `isPathConnected_graph_ofFun_iff_continuous`, `convexDomStepOp`, `absSubdiffMultifunction`); Example 5.1 Martínez-Legaz planar counterexample `legazPlanarOp` on `EuclideanSpace ℝ (Fin 2)` (`exists_planar_pathConnected_locallyMonotone_not_isSetMonotone`). |
| Section 6 (Lemmas 6.1–6.2, Theorem 6.3 & Remark 6.4) | `Papers/arxiv_2403_20227/HilbertMaximal.lean` | Regular coderivative positive-semidefiniteness `IsCoderivativePosSemidefOn` and `IsCoderivativePosSemidef`; Lemma 6.1 (`isMaximalMonotone_iff_hypomonotone_and_coderivative_posSemidef`) and Lemma 6.2 (`isHilbertLocallyMaximalAt_iff_locallyHypo_and_coderivPosSemidef`); Theorem 6.3 (`isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt`); Remark 6.4 sharpness counterexamples (`openIntervalZeroOp`, `twoVerticalLinesOp`) and infinite-dimensional multi-valued unit-ball normal-cone witness `lpUnitBallNormalOp` on $\ell^2(\mathbb{N})$. |
| Section 6 (Corollary 6.5) | `Papers/arxiv_2403_20227/SingleValuedMaximal.lean` | Corollary 6.5 (`isMaximalMonotone_partialOp_iff_forall_isHilbertLocallyMaximalMonotoneAt`), type-(A), `IsAtMostSingleValued`, and total-map specializations, and infinite-dimensional proper-domain radial blow-up witness `lpOpenBallBlowupOp` on $\ell^2(\mathbb{N})$. |
