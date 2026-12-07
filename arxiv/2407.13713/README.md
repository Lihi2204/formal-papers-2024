# `arxiv-2407.13713`: Orthogonality of Bilinear Forms and Application to Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Saikat Roy, Tanusri Senapati, and Debmalya Sain**, *Orthogonality of bilinear forms and application to matrices* (`main.tex`).

## Formalization Notes

### 1. Missing Nontriviality Hypothesis in Corollary 1

1. **Source location**: `main.tex`, lines 180–182 (Corollary 1):
   > Let $\mathbb{X}$ be a finite-dimensional real Banach space. Let $T, A \in \mathbb{L}(\mathbb{X})$. Then $T \perp_B A$ if and only if there exist $x, y \in M_T$ such that $Ax \in Tx^+$ and $Ay \in Ty^-$.

2. **Counterexample explanation**: The zero-dimensional space $\mathbb{X} = \{0\}$ (formally `Fin 0 → ℝ`) is a finite-dimensional real Banach space (`FiniteDimensional ℝ X`, `CompleteSpace X`). Taking $T = A = 0 \in \mathbb{L}(\mathbb{X})$, we have $\|T + \lambda A\| = 0 \ge 0 = \|T\|$ for every $\lambda \in \mathbb{R}$, so $T \perp_B A$ holds. However, the unit sphere $S_{\mathbb{X}} = \{x \in \mathbb{X} : \|x\| = 1\}$ is empty, so $M_T = \{x \in S_{\mathbb{X}} : \|Tx\| = \|T\|\} = \emptyset$, contradicting the existential right-hand side.

3. **Lean 4 counterexample and formalization**:
   - `ContinuousLinearMap.isBirkhoffOrthogonal_zero_fin0_and_normAttainmentSet_eq_empty` (`PaperLib/Analysis/NormedSpace/ContinuousMapOrthogonality.lean`): proves `NormedSpace.IsBirkhoffOrthogonal ℝ (0 : (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)) 0 ∧ (0 : (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)).normAttainmentSet = ∅`.
   - `Papers.arxiv_2407_13713.ContinuousLinearMap.not_forall_finDim_isBirkhoffOrthogonal_iff_birkhoffPlus_minus` (`Papers/arxiv-2407.13713/FunctionSpace.lean`): directly disproves the unguarded universal statement over all finite-dimensional real Banach spaces `X`.

4. **Sharp amended theorem**:
   - `Papers.arxiv_2407_13713.ContinuousLinearMap.operator_isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus` (`Papers/arxiv-2407.13713/FunctionSpace.lean`, proved via the unit-sphere restriction bridge `ContinuousLinearMap.restrictSphere` in `PaperLib/Analysis/NormedSpace/ContinuousMapOrthogonality.lean`): adds the minimal sharp hypothesis `[Nontrivial X]` (while generalizing finite-dimensional completeness to `[ProperSpace X]` and `X →L[ℝ] X` to `X →L[ℝ] Y`).

### Non-Formalization notes (Strict Generalizations)

- **Theorem 2.2 (`main.tex:149–151`) and Theorem 2.3 (`main.tex:172–176`)**: Formalized with strictly weaker hypotheses (strict generalizations): unused nonzeroness assumptions (`g ≠ 0`, `f ≠ 0`) and unused subset/compactness conditions on Theorem 2.3 are omitted; `[IsPreconnected D]` handles arbitrary preconnected subsets.
- **Theorem 2.6 (`main.tex:223–226`)**: The source note restricts to $n$-dimensional spaces with $n > 1$. The formalization generalizes cleanly to `[NeZero n]` for real $n \times n$ matrices (`Papers.arxiv_2407_13713.Matrix.isBirkhoffOrthogonal_iff_exists_mulVec_dotProduct_eq_zero`) and `[ProperSpace H] [Nontrivial H]` for bounded real Hilbert operators (`Papers.arxiv_2407_13713.ContinuousLinearMap.hilbert_isBirkhoffOrthogonal_iff_exists_unit_inner_eq_zero`), with `n = 0` sharpness witnessed in `Papers.arxiv_2407_13713.Matrix.finZero_matrix_bhatiaSemrl_counterexample`.

## Source & Attribution

- **Title**: *Orthogonality of bilinear forms and application to matrices*
- **Author(s)**: Saikat Roy, Tanusri Senapati, Debmalya Sain
- **Copyright**: Copyright © 2021 Saikat Roy, Tanusri Senapati, Debmalya Sain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13713v1 (`arXiv:2407.13713v1`); DOI: https://doi.org/10.1016/j.laa.2020.12.032; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper Scope

All definitions, propositions, theorems, corollaries, and examples of the compiled article (`main.tex`, lines 1–275) are formalized in `Papers.arxiv_2407_13713`.

## Correspondence with Source Paper (`Papers.arxiv_2407_13713`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2407_13713` | Module | Notes |
|:--- |:--- |:--- |:--- |
| Theorem 2.1 (111–113) | `ContinuousMap.isBirkhoffOrthogonal_iff_exists_mem_birkhoffPlus_and_mem_birkhoffMinus` | `FunctionSpace` | Drops unused `g ≠ 0` |
| Theorem 2.2 (149–151) | `ContinuousMap.isBirkhoffOrthogonal_iff_exists_pointwise_of_isConnected` | `FunctionSpace` | Drops unused `f ≠ 0` |
| Example on `[0, 2]` (166–168) | `ContinuousMap.sinPiIcc_isBirkhoffOrthogonal_constOne_not_pointwise` | `FunctionSpace` | `f u = sin (π * u)`, `g = 1` |
| Theorem 2.3 (172–176) | `ContinuousMap.exists_birkhoffPlus_and_birkhoffMinus_iff_exists_isBirkhoffOrthogonal` | `FunctionSpace` | Preconnected `D`, drops unused compact/nonzero hypotheses |
| Corollary 1 (180–182) | `ContinuousLinearMap.not_forall_finDim_isBirkhoffOrthogonal_iff_birkhoffPlus_minus`, `ContinuousLinearMap.operator_isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus` | `FunctionSpace` | **Formalization note repaired** with `[Nontrivial X]` (see `## Formalization Notes`); generalized to `[ProperSpace X]` and `X →L[ℝ] Y` |
| Corollary 2 (192–194) | `ContinuousLinearMap.operator_isBirkhoffOrthogonal_iff_of_normAttainmentSet_eq_union_neg`, `ContinuousLinearMap.exists_pointwise_isBirkhoffOrthogonal_of_normAttainmentSet_eq_union_neg` | `FunctionSpace` | Generalized to `[ProperSpace X]` and `X →L[ℝ] Y` |
| Equation (1) & Proposition 2.4 (93–102, 202–207) | `ContinuousLinearMap.toSesqForm_add_smul`, `ContinuousLinearMap.norm_toSesqForm_eq_opNorm`, `ContinuousLinearMap.norm_restrictSphereProd_toSesqForm`, `ContinuousLinearMap.bilinNormAttainmentSet_toSesqForm_of_ne_zero` | `BilinearForm` | Drops unused finite-dimensionality / second-argument nonzeroness (built on `ContinuousLinearMap.toSesqForm_apply_apply` and `toSesqFormₗᵢEquiv` from `PaperLib`) |
| Theorem 2.5 (211–221) | `ContinuousLinearMap.isBirkhoffOrthogonal_toSesqForm_iff_exists_zero`, `ContinuousLinearMap.isBirkhoffOrthogonal_bilinForm_iff_exists_zero`, `ContinuousLinearMap.isBirkhoffOrthogonal_zero_id_bilin_real` | `BilinearForm` | Both represented forms (`toSesqForm A`) and general `H₁ →L[ℝ] H₂ →L[ℝ] ℝ` via Fréchet–Riesz, with `Φ = 0` sharpness witness |
| Theorem 2.6 (223–234) | `ContinuousLinearMap.hilbert_isBirkhoffOrthogonal_iff_exists_unit_inner_eq_zero`, `Matrix.isBirkhoffOrthogonal_iff_toEuclideanCLM`, `Matrix.isBirkhoffOrthogonal_iff_exists_mulVec_dotProduct_eq_zero` | `BilinearForm` | Deduced from Theorem 2.5; sharp `[NeZero n]` (with `n = 0` sharpness in `Matrix.finZero_matrix_bhatiaSemrl_counterexample`) |

## Supporting Mathematical Modules (`PaperLib`)

- `PaperLib.Analysis.NormedSpace.ContinuousMapOrthogonality`: directional Birkhoff–James half-spaces `NormedSpace.birkhoffPlus` / `birkhoffMinus`, compactness and nonemptiness of `ContinuousMap.normAttainmentSet`, unit-sphere operator restriction bridge `ContinuousLinearMap.restrictSphere`, and concrete `ℝ` half-space asymmetry and `Fin 0 → ℝ` witnesses.
- `PaperLib.Analysis.InnerProductSpace.NormAttainmentSet`: closed subspace `ContinuousLinearMap.normAttainmentSubspace` via operator defect inequalities, Sain–Paul connectedness / antipodal dichotomy for inner product operators without completeness or finite-dimensionality, Cauchy–Schwarz rigidity `mem_sphere_and_abs_inner_eq_opNorm_iff`, and witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℓ²(ℕ, ℝ)`.
- `PaperLib.Analysis.InnerProductSpace.BilinearOrthogonality`: `ContinuousLinearMap.restrictSphereProd`, `ContinuousLinearMap.bilinNormAttainmentSet`, `toSesqFormₗᵢ` and Fréchet–Riesz equivalence `toSesqFormₗᵢEquiv`, Cauchy–Schwarz rigidity for `bilinNormAttainmentSet`, `ℓ²(ℕ, ℝ)` Riesz witness, and `A = 0` sharpness witness `not_mem_bilinNormAttainmentSet_zero_id_real`.

## Intended-Domain Non-Degenerate Witnesses

- Non-Hilbert Banach operator witness (`Fin 2 → ℝ` with `ℓ^∞` norm): `Papers.arxiv_2407_13713.ContinuousLinearMap.fin2Proj_isBirkhoffOrthogonal_connected_witness`.
- Full-rank non-symmetric `2 × 2` matrix and bilinear witness: `Papers.arxiv_2407_13713.Matrix.finTwo_nonsymm_bhatiaSemrl_and_bilin_witness`.
- Infinite-dimensional Hilbert `ℓ²(ℕ, ℝ)` witnesses: `ContinuousLinearMap.isConnected_normAttainmentSet_id_l2Nat` and `ContinuousLinearMap.norm_toSesqForm_id_l2Nat`.

## Verification

```bash
lake build --no-ansi -q PaperLib.Analysis.NormedSpace.ContinuousMapOrthogonality \
  PaperLib.Analysis.InnerProductSpace.NormAttainmentSet \
  PaperLib.Analysis.InnerProductSpace.BilinearOrthogonality \
  'Papers.arxiv_2407_13713'
lake exe runLinter --no-build PaperLib.Analysis.NormedSpace.ContinuousMapOrthogonality \
  PaperLib.Analysis.InnerProductSpace.NormAttainmentSet \
  PaperLib.Analysis.InnerProductSpace.BilinearOrthogonality \
  'Papers.arxiv_2407_13713'
lake exe module-system PaperLib.Analysis.NormedSpace.ContinuousMapOrthogonality \
  PaperLib.Analysis.InnerProductSpace.NormAttainmentSet \
  PaperLib.Analysis.InnerProductSpace.BilinearOrthogonality \
  'Papers.arxiv_2407_13713'
lake exe axioms --module PaperLib.Analysis.NormedSpace.ContinuousMapOrthogonality \
  --module PaperLib.Analysis.InnerProductSpace.NormAttainmentSet \
  --module PaperLib.Analysis.InnerProductSpace.BilinearOrthogonality \
  --module 'Papers.arxiv_2407_13713'
```
