# Equi-affine minimal-degree moving frames for polynomial curves (`arXiv:2402.06610v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hoon Hong and Irina A. Kogan, *"Equi-affine minimal-degree moving frames
for polynomial curves"* (`arXiv:2402.06610v2`, `arXiv-2024-07-11.tex` and worked example files
`ex_EAMFM.tex`, `ex_EMCM.tex`, `ex_ES.tex`, `ex_ES1.tex`, `ex_ES2.tex`, `ex_MMC.tex`).

## Source & Attribution

- **Title**: *Equi-affine minimal-degree moving frames for polynomial curves*
- **Author(s)**: Hoon Hong, Irina A. Kogan
- **Copyright**: Copyright © 2024 Hoon Hong, Irina A. Kogan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.06610 (`arXiv:2402.06610v2`, source dated `2024-07-11`); arXiv math.AG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, Section 5 algorithms
(`MMC`, `ES1`, `ES2`, `ES`, `EMCM`, `EAMFM`), Appendix Sylvester constructions (`thm-bez` and
`thm-mu`), and concrete worked examples from the compiled LaTeX source are formalized in
`namespace Papers.arxiv_2402_06610` **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatic assumptions.

Two minor statement discrepancies in `arXiv:2402.06610v2` are documented and resolved in
[Formalization Notes](#formalization-notes) with formal standard-Lean-axioms witnesses: the matrix-labeling
discrepancy in Example 39 (`arXiv-2024-07-11.tex:1404`, verified in
[`Examples.lean`](Papers/arxiv_2402_06610/Examples.lean)) and the ambient-dimension typo `b ∈ K^{2d+1}` for
`b ∈ K^{n(d+1)}` in Theorem 83 (`arXiv-2024-07-11.tex:2306–2307`, witnessed by
`thm_bez_dim_erratum` and repaired in [`SylvesterBezout.lean`](Papers/arxiv_2402_06610/SylvesterBezout.lean)). Minor
typographical slips in proof prose and conventions are also noted in
[Formalization Notes](#formalization-notes).

## Module Map

Root re-export module: [`Papers/arxiv-2402.06610.lean`](Papers/arxiv_2402_06610/).

| Module | Paper Sections / Labels | Key Declarations |
| :--- | :--- | :--- |
| [`Equivariantization.lean`](Papers/arxiv_2402_06610/Equivariantization.lean) | §3.2 (`def-act`–`prop-G1G2`) | `IsGroupAction`, `IsEquivSection`, `canonMap`, `equivariantize`, `exists_equivSection_iff_isFreeAction`, `inductive_isEquivSection` |
| [`Defs.lean`](Papers/arxiv_2402_06610/Defs.lean) | §2–§3 (`def-mdeg`, `def-regc`, `def-mf`, `def-eamf`, `def-regpv`, `def-mc`, `def-emc`) | `vecDeg`, `matDeg`, `SpecialAffineGroup`, `IsGenericCurve`, `IsRegularPolyVec`, `IsMovingFrame`, `IsMinDegMatrixCompletion` |
| [`GenericCurves.lean`](Papers/arxiv_2402_06610/GenericCurves.lean) | §2 Prop, §3.1 (`lem-tv`, `prop-diff`, `lem-mc`, `thm-trivial`) | `prop_allAct_genericCurve`, `lem_tv`, `curveDeriv`, `prop_diff`, `lem_mc`, `thm_trivial` |
| [`EquivariantSection.lean`](Papers/arxiv_2402_06610/EquivariantSection.lean) | §3.3 (`thm-eq-mc`, `thm-rho12`, `cor-eq-mc`) | `coeffMat`, `rightPivotIdx`, `sectionSL`, `sectionShift`, `sectionProd`, `thm_rho12`, `cor_eq_mc` |
| [`SylvesterMatrix.lean`](Papers/arxiv_2402_06610/SylvesterMatrix.lean) | Appendix §6.1–§6.2 (`periodic`, `lem-card`, `lem-rank`, `lem-aA`) | `sylvesterMatrix`, `pivotalIndices`, `basicNonPivotalIndices`, `lem_periodic`, `lem_card`, `lem_rank`, `lem_aA` |
| [`SylvesterBezout.lean`](Papers/arxiv_2402_06610/SylvesterBezout.lean) | §4.1–§4.2, App. §6.3 (`def-bez`, `lem-bez`, `thm-bez`, `lem-deg-inv`, `lem-bez-deg-inv`) | `IsBezoutVector`, `IsMinDegBezoutVector`, `minBezoutVec`, `thm_bez`, `thm_bez_dim_erratum`, `minBezoutDeg`, `lem_deg_inv`, `cor_deg_inv`, `lem_bez_deg_inv` |
| [`MuBasis.lean`](Papers/arxiv_2402_06610/MuBasis.lean) | §4.1, App. §6.4 (`def-outer`, `def-mu`, `rem-mu`, `thm-mu`) | `outerProd`, `adjoinCol`, `IsMuBasis`, `syzSubmodule`, `linearIndependent_leadingVec_of_isMuBasis`, `sylvesterMuBasis`, `thm_mu` |
| [`MatrixCompletion.lean`](Papers/arxiv_2402_06610/MatrixCompletion.lean) | §4–§5 (`thm-mc`, `rem-norm`, `cor-mmc`, `rem-qs`, `prop-min-deg-inv`, `thm-min-deg-inv`, `eq-deg-mc`, `thm-mdeamf`) | `thm_mc`, `rem_norm`, `cor_mmc`, `IsQuillenSuslinMatrix`, `rem_qs_colwise_optimal`, `prop_min_deg_inv`, `thm_min_deg_inv`, `eq_deg_mc`, `thm_mdeamf` |
| [`MainAlgorithms.lean`](Papers/arxiv_2402_06610/MainAlgorithms.lean) | §5 (`EAMFM`, `EMCM`, `ES`, `ES1`, `ES2`, `alg-mmc`) | `algMMC`, `algES1`, `algES2`, `algES`, `algEMCM`, `algEAMFM`, `algEMCM_spec`, `algEAMFM_spec` |
| [`Examples.lean`](Papers/arxiv_2402_06610/Examples.lean) | Worked examples (`ex-mc`–`ex-qs`, `ex-disc`, `eq-deg-mc`, `ex_*.tex`) | `exCurve1_isGenericCurve`, `minBezoutDeg_exVecMC`, `exQS_col_deg_strictly_better_than_invTranspose_exM1`, `equivariantize_exDropNMap_exDropReg`, `ex_disc_erratum_sectionSL_ne`, `exAlgF_isMinDegMovingFrame` |
| [`AppendixExamples.lean`](Papers/arxiv_2402_06610/AppendixExamples.lean) | Appendix worked examples (`ex-A`, `ex-period`, `ex-sharp-flat`, `ex-Aa`) | `sylvesterMatrix_exAppVec`, `nonPivotalIndices_exAppA`, `basicNonPivotalIndices_exAppA`, `sharpVec_exSharpVec`, `vecDot_exAppVec_flatVec_exAaH` |

## Verification

Verified on Lean `v4.36.0`:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2402_06610'`
- `lake exe axioms --module 'Papers.arxiv_2402_06610'` (all declarations depend solely on `[propext, Classical.choice, Quot.sound]`)

## Formalization Notes

Reference source: Hoon Hong and Irina A. Kogan, *"Equi-affine minimal-degree moving frames for
polynomial curves"*, `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`).

### 1. Matrix label in Example 39 (`arXiv-2024-07-11.tex:1402–1411`)

In Example 39 (*discontinuity of sections*, `arXiv-2024-07-11.tex:1402–1411`),
for the parametric polynomial vector
`v_c = [t^4 + 5, t^3 + 7, c t^2 + t + 4]^T` (`exDiscVec c`), the source text states for `c ≠ 0`:

> `ρ₁(v_c) = [[3/(2c²), -2/c, -1/c], [-3/(2c), 1, 0], [c, 0, 0]]` and `ρ₂(v_c) = 1/(2c)`.

Here `exDiscVec c` satisfies all standing regularity hypotheses for every `c : ℚ`
(`Papers.arxiv_2402_06610.exDiscVec_isRegular`, giving `Papers.arxiv_2402_06610.exDiscReg c`),
and `sectionShiftVal (exDiscReg c) = 1 / (2 * c)` (`sectionShiftVal_exDiscReg_ne_zero`) agrees with
the text. However, the printed `3 × 3` matrix is the first component
`L(v_c) = ρ₁(π₂(v_c)) = ((sectionProd (exDiscReg c)).1).1` of the combined section `ρ(v_c)` rather
than `ρ₁(v_c) = (sectionSL (exDiscReg c)).1` itself:

- **Disproof theorem** (standard Lean axioms only):
  `Papers.arxiv_2402_06610.ex_disc_erratum_sectionSL_ne` proves that for every `c ≠ 0` in `ℚ`,
  `(sectionSL (exDiscReg c)).1 ≠ ![![3 / (2 * c ^ 2), -2 / c, -1 / c], ![-3 / (2 * c), 1, 0], ![c, 0, 0]]`
  (entry `(0, 0)` of `sectionSL (exDiscReg c)` is `0`, whereas `3 / (2 * c ^ 2) ≠ 0`).
- **Corrected identities**:
  - `Papers.arxiv_2402_06610.sectionSL_exDiscReg_ne_zero` proves that for `c ≠ 0`,
    `(sectionSL (exDiscReg c)).1 = ![![0, 0, -1 / c], ![0, 1, 0], ![c, 0, 0]]`.
  - `Papers.arxiv_2402_06610.sectionProd_exDiscReg_ne_zero` proves that for `c ≠ 0`,
    `((sectionProd (exDiscReg c)).1).1` equals the printed matrix
    `![![3 / (2 * c ^ 2), -2 / c, -1 / c], ![-3 / (2 * c), 1, 0], ![c, 0, 0]]`.
  - For `c = 0`, `π₂(v_0) = v_0`, so `sectionSL_exDiscReg_zero` and `sectionProd_exDiscReg_zero`
    both give `![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]]`, matching `arXiv-2024-07-11.tex:1413–1419`.

### 2. Ambient dimension typo in Theorem 83 (`arXiv-2024-07-11.tex:2306–2307`)

In Theorem 83 (*Minimal-Degree Bézout Vector*,
`arXiv-2024-07-11.tex:2300–2316`), lines `2306–2307` read:

> Define vector `b ∈ K^{2d+1}` by setting its `p_j`-th element to be `α_j` for
> `j = 1, ..., 2d + 1` and all other elements to be `0`, and let `\mathbf{b} = b^\flat`.

Here `K^{2d+1}` is a typographical error for `K^{n(d+1)}` (as stated explicitly in the preceding
paragraph at `arXiv-2024-07-11.tex:2296`, since the pivotal column indices
`p = {p_1, ..., p_{2d+1}}` range inside `{1, ..., n(d+1)}` and `b^\flat = S^n_d b` takes inputs in
`K^{n(d+1)}`).

- **Disproof / witness theorem** (standard Lean axioms only):
  `Papers.arxiv_2402_06610.thm_bez_dim_erratum` establishes for any field `K` (`n = 4, d = 1`,
  `v = ![X, X, X, 1]`) that `vecDeg v = 1`, `vecGcd v = 1`, and `2 * 1 + 1 = 3 < 4 * (1 + 1) = 8`,
  yet every solution `h : Fin 8 → K` to `sylvesterMatrix v 1 *ᵥ h = stdBasisZero` (and in
  particular `minBezoutCoeffVec v 1`) has `h 3 = 1 ≠ 0` at 0-based coordinate `3 ≥ 2 * 1 + 1`
  (1-based index `4 > 2d + 1`).
- **Repaired theorem**:
  `Papers.arxiv_2402_06610.minBezoutCoeffVec` and `Papers.arxiv_2402_06610.thm_bez` in
  [`SylvesterBezout.lean`](Papers/arxiv_2402_06610/SylvesterBezout.lean) use the corrected ambient space
  `Fin (n * (d + 1)) → K`, under which all conclusions of Theorem 83 hold and support
  every downstream algorithm (`MMC`, `EMCM`, `EAMFM`).

### 3. Additional formalization conventions and minor source notes

- **Standing hypotheses in Appendix 6**: In Proposition 78 (`\label{lem-rank}`) and Theorem 84
  (`\label{thm-mu}`), `v ∈ K[t]^n_d` carries the exact-degree hypothesis `vecDeg v = d` (and
  `1 < n`, `vecGcd v = 1` from Section 4 and Appendix 6.1), whereas Section 6.2 (`lem-aA`) and
  Lemma 82 (`lem-bez`) use the bounded-degree hypothesis `vecDeg v ≤ d`.
- **Proof prose in Theorem 36 (`thm-rho12`)**: For `k = d - 1`, the `t^{d-1}` coefficient of
  `s · π₁(v)_n` is `b_n + d * |Vbar| * s` rather than `b_n + d * s`, and canonicalization uses
  `ρ₂(v)⁻¹ = -ρ₂(v)`. The theorem statement (`eq-rho2`) and all conclusions hold verbatim.
- **Unimodular inverse-transpose (`rem-qs`)**: In [`MatrixCompletion.lean`](Papers/arxiv_2402_06610/MatrixCompletion.lean),
  `invTranspose M := M.adjugateᵀ` equals `M⁻¹ᵀ` when `M.det = 1`; both the `det = 1`
  biconditionals and the unconditional equivalences `M.det = 1 ∧ ...` are provided.
- **Minor notation typo**: In `ex-sharp-flat` (`arXiv-2024-07-11.tex:2154`), `\mathbb{Q}^3_3[s]`
  is a minor notation typo for `\mathbb{Q}[t]^3_2`.
