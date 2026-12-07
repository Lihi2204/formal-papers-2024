# A mutual control problem for semilinear systems via fixed point approach (`arXiv:2407.21131`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Radu Precup and Andrei Stan's paper *A mutual control problem for semilinear systems via fixed point approach*.

## Formalization Notes

The notes below record verified mathematical discrepancies in the compiled LaTeX source of Radu Precup and Andrei Stan, *A mutual control problem for semilinear systems via fixed point approach* (`arXiv:2407.21131`, [https://arxiv.org/abs/2407.21131](https://arxiv.org/abs/2407.21131), `main.tex`, arXiv publication date `2024-07-30`, TeX `LastRevised` `2024-09-13`), together with compiling Lean 4 counterexamples and amended theorem statements.

### 1. Derivative $h'(0)$ and critical-point hypothesis in Section 2.1, Lemma 2.1(ii)

- **Source location**: `main.tex` (`arXiv:2407.21131`, TeX rev. `2024-09-13`), line 441 and lines 453–470 (proof lines 498–504).
- **Note**:
  In Section 2.1, under the standing assumptions $T > 0$, $a_{ij} \ge 0$, $0 \le a_{11} < 1$, and $0 < a_{22} < 1/T$, line 441 states
  $$h'(0) = -a_{22}(1 - a_{11})\left(\frac{T^2}{2} + 1\right) < 0,$$
  and Lemma 2.1(ii) (lines 459–470) asserts that whenever $h(0) \ge 0$, there exists $\theta_1 > 0$ such that $h'(\theta_1) = 0$. However, differentiating
  $$h(\theta) = a_{11} - 1 + a_{22}(1 - a_{11})\frac{1 - e^{-\theta T}}{\theta} + a_{12} a_{21}\frac{e^{\theta T} - 1}{\theta}$$
  at $\theta = 0$ yields
  $$h'(0) = -\frac{T^2}{2}\,\tau, \qquad \tau := a_{22}(1 - a_{11}) - a_{12} a_{21}.$$
  Consequently, when $\tau \le 0$ and $h(0) \ge 0$, one has $h'(0) \ge 0$ and (since $h''(\theta) > 0$ on $\mathbb{R}$) $h'(\theta) > 0$ for every $\theta > 0$. In that regime no critical point $\theta_1 > 0$ exists, and $h(\theta) \ge h(0) \ge 0$ for all $\theta \ge 0$ so $M(\theta)$ never converges to zero. In addition, in part (ii)(a) when $\tau > 0$ and $h(0) = 0$, the smaller root of $h$ on $[0, \infty)$ is $\sigma_1 = 0$ rather than strictly positive ($0 < \sigma_1$ holds if and only if $h(0) > 0$).
- **Compiling Lean counterexamples** (`Papers/arxiv-2407.21131/MatrixConvergence.lean`):
  `Papers.arxiv_2407_21131.erratum1_deriv_zero_counterexample` and `Papers.arxiv_2407_21131.erratum1_lemma1_ii_counterexample`, using $T = 1$, $a_{11} = 0$, $a_{12} = 1$, $a_{21} = 1$, $a_{22} = 1/2$, which satisfy every stated hypothesis of Section 2.1 and Lemma 2.1(ii) ($0 \le a_{11} < 1$, $0 < a_{22} < 1/T$, $a_{12}, a_{21} \ge 0$, $h(0) = 1/2 \ge 0$), while $h'(0) = 1/4 > 0$ and $h'(\theta_1) > 0$ for all $\theta_1 > 0$.
- **Repaired Lean statements** (`Papers/arxiv-2407.21131/MatrixConvergence.lean`):
  - `Papers.arxiv_2407_21131.paramCharFunDeriv_zero` and `Papers.arxiv_2407_21131.hasDerivAt_paramCharFun_zero`: exact formula $h'(0) = -(T^2 / 2)\tau$.
  - `Papers.arxiv_2407_21131.paramMatrix_lemma1_part_ii`: adds the sharp hypothesis $0 < \tau$, proving uniqueness of $\theta_1 > 0$ and recording `0 ≤ σ₁` with `paramCharFun ... 0 = 0 ↔ σ₁ = 0`.
  - `Papers.arxiv_2407_21131.not_isConvergentToZero_paramMatrix_of_tau_nonpos`: proves that for $\tau \le 0$ and $h(0) \ge 0$, $h'(\theta) > 0$ for all $\theta > 0$ and $M(\theta)$ does not converge to zero for any $\theta \ge 0$.

### 2. Converse direction in the radius-selection step of Section 2.4 (Theorem 2.5)

- **Source location**: `main.tex` (`arXiv:2407.21131`, TeX rev. `2024-09-13`), lines 1002–1022 in the proof of Section 2.4, Theorem 2.5 (lines 871–1023).
- **Note**:
  In the proof of Theorem 2.5, after establishing the entrywise nonnegativity of $(I - M(\theta))^{-1}$ when $M(\theta)$ converges to zero, the text asserts that choosing $R = (R_1, R_2)^\top > 0$ large enough so that
  $$(I - M(\theta))^{-1} \begin{bmatrix} \eta_1 \\ \eta_2 \end{bmatrix} \le \begin{bmatrix} R_1 \\ R_2 \end{bmatrix}$$
  yields the invariance condition $M(\theta) R + \eta \le R$ (equivalently $\eta \le (I - M(\theta)) R$) and hence $(N_1, N_2)(B_{R_1} \times B_{R_2}) \subseteq B_{R_1} \times B_{R_2}$. Left-multiplying $M(\theta) R + \eta \le R$ by the nonnegative matrix $(I - M(\theta))^{-1}$ proves the forward implication $M(\theta) R + \eta \le R \implies (I - M(\theta))^{-1} \eta \le R$, whereas the converse implication fails in general — and the ball invariance $N_1(B_{R_1} \times B_{R_2}) \subseteq B_{R_1}$ itself can fail when $R_1, R_2$ only satisfy $(I - M(\theta))^{-1} \eta \le R$. Theorem 2.5 itself remains true as stated because the specific choice $R = (I - M(\theta))^{-1} \eta$ satisfies $M(\theta) R + \eta = R$ with equality (and $R = (I - M(\theta))^{-1}(\eta + 1)$ gives strictly positive radii $R_1, R_2 > 0$ with $M(\theta) R + \eta < R$).
- **Compiling Lean counterexample** (`Papers/arxiv-2407.21131/MutualControl.lean`):
  `Papers.arxiv_2407_21131.erratum2_schauder_converse_counterexample`, with $n = 1$, $A = B = 0$, $T = 1$, $k = 1$, $\beta = 0$, $f(u, v) = \frac{1}{2} v + e_0$, $g(u, v) = \frac{1}{2} u + e_0$ ($C_A = C_B = 1$, $a = d = 0$, $b = c = \frac{1}{2}$, $\gamma = \delta = 1$), $\theta = 0$, and $R = (12, 100)^\top$. Every standing and theorem hypothesis holds: $M(0) = \begin{bmatrix} 1/2 & 1/2 \\ 1/2 & 0 \end{bmatrix}$ converges to zero ($\det(I - M(0)) = 1/4$), $\eta = (2, 1)^\top$, and $(I - M(0))^{-1}\eta = (10, 6)^\top \le (12, 100)^\top = R$, yet:
  1. $(M(0) R + \eta)_1 = 58 > 12 = R_1$, so $M(0) R + \eta \le R$ fails; and
  2. for $x = 0 \in B_{12}$ and $y(t) = (100 t) e_0 \in B_{100} \cap C_\beta([0, 1]; \mathbb{R}^1)$, $\|N_1(0, y)\| \ge |N_1(0, y)(0)| = 25 > 12$, so $B_{12} \times B_{100}$ is not invariant under $(N_1, N_2)$.
- **Repaired Lean theorems** (`Papers/arxiv-2407.21131/MutualControl.lean`):
  - `Papers.arxiv_2407_21131.mutualControl_schauder_exists_of_invariant_radii`: requires the genuine invariance condition $M(\theta) R + \eta \le R$ explicitly.
  - `Papers.arxiv_2407_21131.mutualControl_schauder_exists`, `Papers.arxiv_2407_21131.mutualControl_schauder_exists_at`, and `Papers.arxiv_2407_21131.mutualControl_schauder_exists_pos`: establish Theorem 2.5 unconditionally by taking $R = (I - M(\theta))^{-1} \eta$ (or $(I - M(\theta))^{-1}(\eta + 1)$ for strictly positive radii).

## Source & Attribution

- **Title**: *A mutual control problem for semilinear systems via fixed point approach* (title as in compiled LaTeX source `main.tex` lines 51–52; `SOURCE_LICENSE.txt` records the same title with singular `"semilinear system"`).
- **Author(s) / Attribution Parties**: Radu Precup, Andrei Stan.
- **Copyright**: Copyright © 2024 the author(s) (retained by the authors under CC BY 4.0; no separate copyright line appears in `main.tex`).
- **Source**: [https://arxiv.org/abs/2407.21131](https://arxiv.org/abs/2407.21131) (`arXiv:2407.21131v2`, arXiv publication date `2024-07-30`; compiled LaTeX source `main.tex`, `LastRevised` `2024-09-13`). No `arxiv_metadata.json` or DOI is present in the source folder.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (recorded as `http://creativecommons.org/licenses/by/4.0/` in `SOURCE_LICENSE.txt`), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Both the original source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2407.21131/` and `Papers/arxiv-2407.21131.lean`, together with this `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint, translating and formally proving the mathematical definitions, statements, and proofs (with explicit formal repairs and boundary clarifications documented in `## Formalization Notes` and below).
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

- **Axiom foundation**: All declarations in `Papers.arxiv_2407_21131` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no extra axioms, and no external theorem axioms or open-conjecture hypotheses.
- **Coverage**: Every formalizable mathematical definition, lemma, theorem, remark, and concrete example in `main.tex` (compiled lines 1–1182) is formalized. (Section 3, *Conclusions*, lines 1102–1111, is purely narrative commentary and contains no formal definitions or claims.)
- **Canonical representations**:
  - States take values in `EuclideanSpace ℝ (Fin n)` equipped with the standard Euclidean norm and inner product, and continuous paths on `[0, T]` live in `C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))` under the uniform norm alongside Bielecki rescaling `ProbabilityTheory.bieleckiRescale` and Bielecki norms `ProbabilityTheory.bieleckiNorm` ($\|y\|_\theta = \max_{t \in [0, T]} e^{-\theta t}|y(t)|$).
  - The matrix exponential semigroups $S_A(t) = e^{-tA}$ are constructed via `NormedSpace.exp` (`semigroupCLM`), with compactness of fixed-point images established via Arzelà–Ascoli (`C(Icc 0 T, E)`) and finite-dimensional completeness/compactness of closed bounded balls in `ℝⁿ`.
  - Section 2.1(ii) uses the principal branch of the real Lambert function `Real.lambertW`.
  - Non-vacuity is verified through nontrivial `2 × 2` matrix benchmarks, Example 1 (`M(0.3505)` vs `M(0)` and `M̃(θ)`), and coupled `n = 2` differential mutual control systems (`perov_exampleOne_ode_benchmark`, `schauder_nonLipschitz_benchmark`, and `avramescu_mixed_benchmark`).
- **Source discrepancies**: Two genuine compiled-source discrepancies were found, verified with compiling Lean counterexamples on canonical objects, and formally repaired — see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`main.tex` lines) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| §1 Abstract mutual control & Nash reduction (87–220) | `FixedPoints.lean` | `IsControlSol`, `IsControllable`, `graphLeft`, `graphRight`, `IsAbstractMutualControlSol`, `IsMutuallyControllable`, `stateControlSet₁`/`₂`, `IsNashEquilibrium`, `fderiv_eq_zero_of_isNashEquilibrium`, `isAbstractMutualControlSol_of_isNashEquilibrium` |
| §1.2 Convergent-to-zero matrices & Lemma 1.1 (305–333) | `FixedPoints.lean` | `IsConvergentToZero`, `isConvergentToZero_tfae`, `isConvergentToZero_iff_realSpectralRadius_lt_one`, `isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg`, `isConvergentToZero_fin_two_iff` |
| §1 Perov (Theorem 1.2) & Avramescu (Theorem 1.3) theorems (345–399) | `FixedPoints.lean` | `perov_fixed_point`, `perov_fixed_point_of_isConvergentToZero`, `perov_fixed_point_of_componentwise`, `avramescu_fixed_point`, `avramescu_partial_unique`, `exists_unique_coupled_perov_benchmark` |
| §2.1 Parameterized matrix `M(θ)`, `h(θ)`, Lemma 2.1, Remark 1 (`a₂₂ = 0`) (405–514) | `MatrixConvergence.lean` | `expDiffDiv`, `oneSubExpNegDiv`, `paramTau`, `paramMatrix`, `paramCharFun`, `strictConvexOn_paramCharFun`, `paramMatrix_lemma1_part_i`, `paramMatrix_lemma1_part_ii` (repaired), `not_isConvergentToZero_paramMatrix_of_tau_nonpos`, `isConvergentToZero_paramMatrix_of_a22_eq_zero_iff`, `erratum1_*` |
| §2.1 Approximate matrix `M̃(θ)`, Lemma 2.2, Remark 2, & Example 1 (516–658) | `ApproxMatrix.lean` | `approxParamMatrix`, `paramMatrix_le_approxParamMatrix`, `isConvergentToZero_paramMatrix_of_approx`, `approxParamCharFun`, `strictConvexOn_approxParamCharFun`, `approxCriticalTheta`, `approxParamMatrix_lemma2_part_ii`, `isConvergentToZero_approxParamMatrix_of_offDiag_zero_iff`, `exampleOne_*` |
| §1.1–1.2, §2.2 Semigroups, Bielecki norms, mutual control system (1.1)–(1.2), (2.2)–(2.3), Lemma 2.3 (221–344, 660–749) | `BieleckiSpaces.lean` | `semigroupCLM`, `norm_semigroupCLM_le_one_of_transpose_eq_neg`, `controlPathSet`, `bieleckiBall`, `controlBall`, `IsMutualControlDiffSol`, `IsMutualControlMildSol`, `opN₁`, `opN₂`, `isMutualControlDiffSol_iff_isMutualControlMildSol`, `isMutualControlMildSol_iff_fixedPoint`, `isAbstractMutualControlSol_iff_isMutualControlDiffSol` |
| §§2.3–2.5 Matrix coefficients, bounds, continuity, & compactness (750–1096) | `OperatorBounds.lean` | `mcA11`–`mcA22`, `mcMatrix`, `mcEta1`, `mcEta2`, `opN₁_lipschitz_le`, `opN₂_lipschitz_bielecki_le`, `opN₂_bielecki_sub_left_fixed_le`, `opN₁_growth_le`, `opN₂_growth_bielecki_le`, `continuous_opN₁`, `continuous_opN₂`, `isCompact_closure_opN₁_image`, `isCompact_closure_opN₂_image` |
| §§2.3–2.5 Perov (Theorem 2.4), Schauder (Theorem 2.5), Avramescu (Theorem 2.6), Remark 3, & ODE benchmarks (750–1096) | `MutualControl.lean` | `isAbstractMutualControlSol_of_isMutualControlDiffSol`, `mutualControl_perov_existsUnique`, `mutualControl_schauder_exists_of_invariant_radii`, `mutualControl_schauder_exists_at`, `mutualControl_schauder_exists`, `mutualControl_schauder_exists_pos`, `erratum2_schauder_converse_counterexample`, `mutualControl_avramescu_exists`, `mutualControl_avramescu_partial_unique_of_lt`, `mutualControl_avramescu_partial_unique`, `perov_exampleOne_ode_benchmark`, `schauder_nonLipschitz_benchmark`, `avramescu_mixed_benchmark` |

Umbrella module: `Papers/arxiv-2407.21131.lean` (`Papers.arxiv_2407_21131`).

## Routine Formalization & Notation Notes

The following minor notational, implicitness, and typographical items in `main.tex` are handled cleanly in the formalization and are not formalization notes:

1. **Perov contraction inequality typo (`main.tex` lines 354–366)**: The display typesets $d_1(x, y)$ and $d_2(u, v)$ on the right-hand side in place of the componentwise distances $d_1(x, u)$ and $d_2(y, v)$ between $(x, y)$ and $(u, v)$. `perov_fixed_point` uses the intended distances `dist p.1 q.1` and `dist p.2 q.2`.
2. **Domain nonemptiness and Fréchet embedding in §1 (`main.tex` lines 190–215, 348–395)**: Perov's and Avramescu's fixed-point theorems assume nonempty spaces/domains (`[Nonempty X₁]`, `[Nonempty X₂]`, `D₁.Nonempty`, `[Nonempty D₂]`) explicitly. In `isAbstractMutualControlSol_of_isNashEquilibrium`, the partial Fréchet derivatives in `D₁ →L[ℝ] ℝ` and `D₂ →L[ℝ] ℝ` are embedded into the common linear space `(D₁ →L[ℝ] ℝ) × (D₂ →L[ℝ] ℝ)`.
3. **Standing hypotheses in Remark 1 ($a_{22} = 0$, `main.tex` lines 507–514)**: `isConvergentToZero_paramMatrix_of_a22_eq_zero_iff` makes the standing hypotheses $T > 0$ and $a_{11}, a_{12}, a_{21} \ge 0$ explicit.
4. **Carried-over hypotheses in Lemma 2.2(ii) (`main.tex` lines 571–581)**: Because $\theta_1 = \frac{1}{T}(W(\frac{\tau}{e a_{12} a_{21}}) + 1)$ divides by $T$ and $a_{12} a_{21}$ and evaluates the nonnegative Lambert branch $W : \mathbb{R}_+ \to \mathbb{R}_+$, `approxParamMatrix_lemma2_part_ii` states $T > 0$, $\tau > 0$ (from part (i)), and $a_{12} a_{21} > 0$ explicitly; `isConvergentToZero_approxParamMatrix_of_offDiag_zero_iff` records the complementary $a_{12} a_{21} = 0$ case.
5. **Argument/norm typos in §2.4 estimates (`main.tex` lines 933 and 940)**: The proof writes $N_2(y, y)(t)$ instead of $N_2(x, y)(t)$ on line 933 and omits the Bielecki norm `‖ · ‖_θ` on line 940; `opN₂_growth_bielecki_le` formalizes the intended `bieleckiNorm θ T (opN₂ ... (x, y))` estimate.
6. **Inherited hypotheses in Remark 3 (§2.5, `main.tex` lines 1091–1096)**: `mutualControl_avramescu_partial_unique` makes the preceding theorem's standing matrix/Lipschitz hypotheses explicit, alongside the sharper direct formulation `mutualControl_avramescu_partial_unique_of_lt` under $d C_B \frac{1 - e^{-\theta T}}{\theta} < 1$.
