# Formalization of `arxiv-2411.01862`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Collocation method for a functional equation arising in behavioral sciences*
- **Authors**: Josefa Caballero, Hanna Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani
- **Publication**: *Journal of Computational and Applied Mathematics* **458** (2025), 116343 (DOI: `10.1016/j.cam.2024.116343`)
- **arXiv ID**: `arXiv:2411.01862v1`
- **Staged Source**: `collocation_clean2.tex`

All declarations reside in `namespace Papers.arxiv_2411_01862`, contain zero `sorry`s, and depend solely on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Formalization Notes

Staged source: `collocation_clean2.tex` (J. Caballero, H. Okrasińska-Płociniczak, Ł. Płociniczak, and K. Sadarangani, *Collocation method for a functional equation arising in behavioral sciences*, *J. Comput. Appl. Math.* **458** (2025), 116343, `arXiv:2411.01862v1`).

Every substantive statement or proof discrepancy below is accompanied by a compiling Lean counterexample satisfying all standing and local assumptions of the paper, together with a sharp amended theorem proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

### 1. Proof of Proposition 1: Unbounded Difference-Quotient Lipschitz Norm (`collocation_clean2.tex`, line 207)

1. **Source location and verbatim excerpt (`collocation_clean2.tex`, Section 2, lines 152–154 and 189–208)**:
   - Proposition 1 (lines 152–154):
     > Assume `(A)` and let $\varphi_1,\varphi_2\in C^m[0,1]$ and $\varphi$, $f \in C^{m+1}[0,1]$ for some $m\geq 1$. Additionally, assume that $(1+\|\varphi\|)(\|\varphi_1\|+\|\varphi_2\|)<1$. Then, the solution $u$ of Eq. (3) belongs to $C^m[0,1]$.
   - Proof step (lines 188–208, using $M$ defined in Eq. (8) at lines 178–179):
     > $\|D_h u\| \le \|\varphi\|_\infty \|D_h u\| \|\varphi_1\| + \|\varphi\| \|D_h u\|_\infty + \dots$ (line 189)
     >
     > $\|D_h u\| \le \dfrac{2 M\|\varphi'\|_\infty + (\|\varphi_1'\|_\infty + \|\varphi_2'\|_\infty) M \|u\| + 2\|\varphi''\|_\infty \|u\|_\infty + \|f''\|_\infty}{1 - \|\varphi_1'\|_\infty - \|\varphi_2'\|_\infty}.$ (line 207)

2. **Mathematical explanation**:
   - The proposition statement itself (`u ∈ C^m[0, 1]`) is true (even when `φ, f` are only `C^m[0, 1]`). However, the proof's uniform Lipschitz bound at line 207 on the forward difference quotients `D_h u(x) = h⁻¹(u(x + h) - u(x))` is false for `m = 1`: the estimate at lines 189–191 bounds the Lipschitz seminorm of `D_h(u ∘ φ₁)` by `‖D_h u‖ ‖φ₁‖`, neglecting the curvature of `φ₁` when `φ₁ ∈ C^1[0, 1] \ C^{1,1}[0, 1]`.
   - Taking `φ(x) = x`, `φ₁(x) = 1 - (1 / 10)(1 - x)^{3/2}`, `φ₂(x) = 0`, and `f(x) = x(1 - x)`, all hypotheses of Proposition 1 for `m = 1` hold (`φ, f ∈ C^∞[0, 1]`, `φ₁, φ₂ ∈ C^1[0, 1]`, `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) ≤ 3 / 10 < 1`). Because `φ₁'(1) = 0`, the derivative equation gives `u'(1) = f'(1) = -1 ≠ 0`, whereas near `x = 1` the differentiated equation `u'(x) = x φ₁'(x) u'(φ₁(x)) + (u(φ₁(x)) - u(0)) + f'(x)` contains the non-Lipschitz term `+(3 / 20) x (1 - x)^{1/2} u'(φ₁(x))` (since `φ₁'(x) = +(3 / 20)(1 - x)^{1/2}`). Consequently `u'` fails to be Lipschitz near `x = 1`, and `D_h u` has unbounded Lipschitz seminorm on `[0, 1 - h]` as `h → 0⁺`.

3. **Compiling Lean counterexamples (`Papers/arxiv_2411_01862/Regularity.lean`)**:
   - `Papers.arxiv_2411_01862.regProofCounterCoeffs`: admissible `C¹` / `C²` coefficients with `regProofCounterCoeffs_contractConst_le : contractConst regProofCounterCoeffs ≤ 3 / 10`.
   - `Papers.arxiv_2411_01862.not_lipschitz_derivWithin_regProofCounterCoeffs`: refutes Lipschitz continuity of `u'` on `[0, 1]`.
   - `Papers.arxiv_2411_01862.not_bdd_diffQuot_lipNorm_regProofCounterCoeffs`: for every `C : ℝ`, produces `h ∈ (0, 1/2)` and distinct `x, y ∈ [0, 1 - h]` with `|D_h u(x) - D_h u(y)| / |x - y| > C`.

4. **Sharp amended Lean proof (`Papers/arxiv_2411_01862/Regularity.lean`)**:
   - `Papers.arxiv_2411_01862.contDiffOn_one_exactSol`, `Papers.arxiv_2411_01862.contDiffOn_exactSol_of_contDiffOn`, and `Papers.arxiv_2411_01862.contDiffOn_exactSol` establish Proposition 1 unconditionally (even assuming only `ContDiffOn ℝ m` on all four coefficients) via Picard iteration in `C^1[0, 1]` and an inductive `C^k → C^{k+1}` fixed-point contraction on the `k`-th derivative.

---

### 2. Lemma 1: General $H_0^1[0, 1]$ Projection Convergence and the `n = 1` Projection Norm

1. **Source location and verbatim excerpt (`collocation_clean2.tex`, Section 3, lines 254–267 and 305–333)**:
   - Lines 259–262:
     > Then, $P_h: H_0^1[0,1] \mapsto H_0^1[0,1]$ with $\|P_h\| = 1$. Furthermore, the interpolation error vanishes in the limit, that is,
     >
     > $\lim_{h \to 0} \|v - P_h v\| = 0.$
   - Line 311:
     > Note that since $e_h$ is a Lipschitz function it belongs to the Sobolev space $W_{1,\infty}$ and $\|e_h - J_\epsilon e_h\| = \|e_h - J_\epsilon e_h\|_{W^{1,\infty}}$ ... Also, from a standard theory of mollifiers we know that the convergence is also in that norm, hence the first term above vanishes as $\epsilon \to 0$.

2. **Mathematical explanation**:
   - **(2a) Failure of $\lim_{h \to 0} \|v - P_h v\| = 0$ on general $H_0^1[0, 1]$**: Standard mollifiers converge in $W^{1, p}$ only for $1 \le p < \infty$, not in $W^{1,\infty}$ (whose $C^1$ closure is strictly smaller than $W^{1,\infty}$). Because piecewise-linear interpolants $P_h v$ are continuous piecewise affine, any function in the $H_0^1[0, 1]$ closure of $\{P_h v\}_{h > 0}$ need not stay close to a Lipschitz function with a non-grid corner. Specifically, for the tent function `v(x) = min((1 - s) x, s(1 - x))` with irrational breakpoint `s = 1 / √2 ∈ (0, 1)`, no grid point `i / n` ever equals `s`; on the subinterval `[k / n, (k + 1) / n]` bracketing `s`, the jump between `v'` and `(P_h v)'` leaves `‖v - P_h v‖ ≥ 1 / 2` for every `n ≥ 1`.
   - **(2b) Degenerate case `n = 1` (`h = 1`) in `‖P_h‖ = 1`**: When `n = 1`, the mesh `{0, 1}` has no interior nodes (`v(0) = v(1) = 0`), so `P_1 v = 0` for every `v ∈ H_0^1[0, 1]` and `‖P_1‖ = 0 ≠ 1`. The identity `‖P_h‖ = 1` holds for all `n ≥ 2`, witnessed by any interior hat basis function.

3. **Compiling Lean counterexamples (`Papers/arxiv_2411_01862/Projection.lean`)**:
   - `Papers.arxiv_2411_01862.sawtoothFun`, `Papers.arxiv_2411_01862.norm_sub_p1Interp01_sawtoothFun_ge` (`1 / 2 ≤ ‖sawtoothFun - p1Interp01 n _ sawtoothFun‖` for all `n ≥ 1`), and `Papers.arxiv_2411_01862.not_tendsto_p1Interp01_of_sawtooth` (`¬ Tendsto ... (𝓝 0)`).
   - `Papers.arxiv_2411_01862.p1Interp01_one_eq_zero` and `Papers.arxiv_2411_01862.opNorm_p1Interp01_one` (`‖p1Interp01 1 _‖ = 0`).

4. **Sharp amended Lean theorems (`Papers/arxiv_2411_01862/Projection.lean`)**:
   - `Papers.arxiv_2411_01862.opNorm_p1Interp01_eq_one`: `‖p1Interp01 n _‖ = 1` for all `n ≥ 2`.
   - `Papers.arxiv_2411_01862.tendsto_p1Interp01_of_contDiffOn`: `‖v - p1Interp01 (n + 1) _ v‖ → 0` as `n → ∞` for every `v ∈ H_0^1[0, 1]` satisfying `ContDiffOn ℝ 1 (extendIcc v) (Set.Icc 0 1)`.

---

### 3. Theorem 2 (Part 2): Logarithmic Correction to the $C^2[0, 1]$ Supremum-Norm Rate

1. **Source location and verbatim excerpt (`collocation_clean2.tex`, Section 3, lines 348–352 and 371–375; Section 4.1, line 409)**:
   - Lines 348–352:
     > If, additionally, $u\in C^2[0,1]$, then
     >
     > $\|u - u_h\|_\infty \le C h^2,$
     >
     > for some $C=C(u) > 0$.
   - Lines 371–375:
     > Finally, in the case of $u\in C^2[0,1]$ we can see that the error of the interpolation $P_h u - u$ in the Lipschitz norm is given by Eq. (12). Therefore, for $x\in[x_{i-1},x_i]$ we have
     >
     > $|P_h u(x) - u(x)| = \left|\int_{x_{i-1}}^{x} ((P_h u)'(z) - u'(z))\,dz\right| \le C h \int_{x_{i-1}}^{x_i} dz = C h^2,$
     >
     > what concludes the proof after taking the supremum over $x\in[0,1]$.

2. **Mathematical explanation**:
   - The integral estimate in lines 371–375 bounds only the interpolation residual `‖u - P_h u‖_∞ ≤ C h^2` (sharply `M / (8 n^2)` by Rolle's theorem), leaving unestimated `(I - P_h T)⁻¹` in `u - u_h = (I - P_h T)⁻¹(u - P_h u)`. Unlike the Lipschitz norm where `‖T‖ < 1`, in the supremum norm `‖T‖_{C_0 → C_0} = 1`.
   - Near `x = 1` (when `u''(1) ≠ 0`), `(u - P_h u)(1 - ε)` retains size `Θ(h^2)` across all dyadic/triadic scales `ε ≈ α^k ≥ h` (`k = 1, ..., Θ(log(1/h))`). Iterating `P_h T` sums `Θ(log(1/h))` positive contributions of size `Θ(h^2)` before the contraction toward the boundary enters the boundary cell `[1 - h, 1]`.
   - Specifically, for `φ(x) = x`, `φ₁(x) = 2/3 + x/3`, `φ₂(x) = x / 10`, and exact solution `u(x) = x(1 - x) ∈ C^∞[0, 1] ∩ H_0^1[0, 1]` (`f = u - T u`), all hypotheses of Theorem 2 hold (`contractConst = 13 / 15 < 1`), yet along `n = 3^M` (`M ≥ 2`), evaluating at `x^* = 1 - ((3^{M-1} - 1) / (2 · 3^M))` yields `‖u - u_h‖_∞ ≥ ((M - 1) / 9) n^{-2}`, growing like `Θ(h^2 log(1/h))`.

3. **Compiling Lean counterexamples (`Papers/arxiv_2411_01862/SupConvergence.lean`)**:
   - `Papers.arxiv_2411_01862.supErrCounterCoeffs` with `contractConst_supErrCounterCoeffs : contractConst = 13 / 15 < 1` and `exactSol_supErrCounterCoeffs : exactSol = barrierPsi` (`ContDiffOn ℝ ⊤`).
   - `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_supErrCounterCoeffs_ge` and `Papers.arxiv_2411_01862.not_exists_sq_sup_bound_collocSol` (`¬ ∃ C, ∀ n ≥ 1, ‖u - u_{1/n}‖_∞ ≤ C n^{-2}`).

4. **Sharp amended Lean theorems (`Papers/arxiv_2411_01862/SupConvergence.lean`, `Papers/arxiv_2411_01862/Examples.lean`)**:
   - **General `u ∈ C^2[0, 1]`**: `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_continuousMap_le_sq_log` proves `‖u - u_h‖_∞ ≤ C(u, c) · (1 + log n) / n^2` whenever `0 < barrierRate c` (and `M / (8 n^2)` when `barrierRate c = 0`, `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_continuousMap_le_sq_of_barrierRate_zero`).
   - **Endpoint-curvature vanishing (`O(n^{-2})`)**: `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_continuousMap_le_sq_of_bound` proves `‖u - u_h‖_∞ ≤ (M₂ / (4 (1 - barrierRate c))) · n^{-2}` whenever `|u''(x)| ≤ M₂ x(1 - x)` on `(0, 1)`, and `Papers.arxiv_2411_01862.norm_exactSol_sub_collocSol_continuousMap_le_sq_of_contDiffOn_three` proves true `O(n^{-2})` convergence when `u ∈ C^3[0, 1]` with `u''(0) = u''(1) = 0` (instantiated on Eq. (14) in `Papers.arxiv_2411_01862.exactSmooth_colloc_sup_bound`).

---

### Formalization & Indexing Notes (Non-Vacuous Typographical Details)

- **Remark 1 (`collocation_clean2.tex`, lines 248–250, 344, and 501)**: Remark 1 states that rigorous solvability of Eq. (10) remains open in general, and Theorem 2 assumes uniqueness of Eq. (10) as a hypothesis. Under the standing contraction assumption `(1 + ‖φ‖)(‖φ₁‖ + ‖φ₂‖) < 1`, `‖P_h T‖ ≤ ‖T‖ < 1` on `H_0^1[0, 1]`, so `(I - P_h T)` is unconditionally invertible and both Eq. (9) and Eq. (10) admit unique solutions for all `n ≥ 1` (`Papers.arxiv_2411_01862.existsUnique_isCollocationSol`, `Papers.arxiv_2411_01862.existsUnique_isAlgebraicSystemSol`).
- **Proof display at `line 365` and Eq. (10) (`lines 239–245`, `line 365`)**: The display at line 365 reverses the sign on the right-hand side (`P_h u - u` instead of `u - P_h u`; formalized cleanly in `Papers.arxiv_2411_01862.id_sub_projOpT_exactSol_sub_collocSol`), and Eq. (10) writes `b_0 = 0`, `a_{i-1} x_i + b_{i-1}` (with 1-based cell coefficients) and `u` for `u_h` on line 242; in Lean, cell coefficients are indexed over `k : Fin n` (`Papers.arxiv_2411_01862.IsAlgebraicSystemSol`).

## Source & Attribution

- **Title**: *Collocation method for a functional equation arising in behavioral sciences*
- **Author(s)**: Josefa Caballero, Hanna Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani
- **Copyright**: Copyright © 2024 Josefa Caballero, Hanna Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01862v1 (`arXiv:2411.01862v1`); DOI: https://doi.org/10.1016/j.cam.2024.116343; Journal of Computational and Applied Mathematics 458 (2025), 116343
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, operators, existence/uniqueness theorems, regularity theory, collocation discretization, convergence estimates, and analytical benchmark models from Sections 1–4 of `collocation_clean2.tex`:

- **Section 1 & Section 2**: Lipschitz spaces $H^1[0, 1]$ and $H_0^1[0, 1]$, basepoint norms, admissible coefficients `(A)`, nonlocal operator $T$, general Dirichlet boundary-value shift, Banach contraction existence/uniqueness/Picard iteration (Theorem 1), derivative-supremum norm identity (Eq. (5)), and $C^m[0, 1]$ regularity inheritance (Proposition 1).
- **Section 3**: Uniform-mesh piecewise-linear collocation (Eq. (9)), the explicit $2n$ algebraic system (Eq. (10)), unconditional unique solvability (resolving the open question in Remark 1), interpolation projection analysis (Lemma 1), and both parts of the convergence theorem (Theorem 2).
- **Section 4**: Analytical setups, exact Lipschitz constants, uniqueness, regularity, and convergence bounds for the Paradise Fish equation (Eqs. (2) and (13)), the smooth trigonometric test problem (Eq. (14)), and the $1/2$-Hölder cusp test problem (Eq. (15)).

Empirical `Mathematica` computations, timing figures, and extrapolation tables in Section 4 (Table 1, Figs. 1–6) are outside formal proof scope, and the open problems noted in Remark 2 and Section 5 (higher-order $m$-th degree collocation convergence and general Hölder-space collocation rates) are not formalized beyond the unconditional resolution of Remark 1 and the $1/2$-Hölder example in Section 4.3.

Substantive mathematical discrepancies encountered during formalization (the unbounded difference-quotient Lipschitz norm at `collocation_clean2.tex`, line 207, failure of general $H_0^1[0, 1]$ projection convergence and the `n = 1` projection norm in Lemma 1, and the logarithmic correction $\Theta(h^2 \log(1/h))$ required in Theorem 2 Part 2 when $u''(0)$ or $u''(1)$ is nonzero) are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

---

## Module Architecture

The formalization comprises 7 core Lean modules (~6,000 Lean LOC; `0` `sorry`s) plus the top-level re-export umbrella:

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2411_01862.lean` | Re-export umbrella and package overview |
| `Papers/arxiv_2411_01862/Defs.lean` | `Icc01`, `H1Icc`, `H01Icc` Banach space, `AdmissibleCoeffs` `(A)`, `opT` and contraction constant |
| `Papers/arxiv_2411_01862/Basic.lean` | `H1Icc.normAt` equivalence, boundary-condition shift, Neumann inverse, Theorem 1 |
| `Papers/arxiv_2411_01862/Projection.lean` | Uniform `P₁` projection `p1Interp01`, `‖P_h‖`, `C²` Lipschitz rate, `sawtoothFun` counterexample & `C¹` repair |
| `Papers/arxiv_2411_01862/Regularity.lean` | `‖v‖ = ‖v'‖_∞` (Eq. (5)), Proposition 1 ($C^m$), line 207 counterexample |
| `Papers/arxiv_2411_01862/Collocation.lean` | Collocation scheme, `2n` algebraic system, Remark 1 solvability, Theorem 2 Part 1 |
| `Papers/arxiv_2411_01862/SupConvergence.lean` | Quadratic barrier, `supErrCounterCoeffs` counterexample, sharp `O(n^{-2} log n)` & `O(n^{-2})` repairs |
| `Papers/arxiv_2411_01862/Examples.lean` | Section 4.1 Paradise Fish, Section 4.2 smooth `sin(π x)`, Section 4.3 `1/2`-Hölder cusp |

---

## Source Correspondence

| Source Item (`collocation_clean2.tex`) | Mathematical Content | Lean Declarations (`namespace Papers.arxiv_2411_01862`) | Module |
|:--- |:--- |:--- |:--- |
| Sec. 1, Eq. (1) (L51–53) | Nonlocal functional equation `u = T u + f` | `opTRaw`, `opTMap`, `existsUnique_boundarySol` | `Defs`, `Basic` |
| Sec. 1, Eq. (2) (L59–62) | Paradise Fish coefficients & `(0, 1)` BCs | `paradiseFishWeightCoeffs`, `paradiseFish_existsUnique_boundarySol` | `Examples` |
| Sec. 2 (L70–81) | `H^1[0, 1]`, `H_0^1[0, 1]`, `‖v‖₁`, `‖v‖` | `H1Icc`, `H01Icc`, `lipNorm`, `H1Icc.normAt_*`, `H01Icc.normAt_pt0/pt1` | `Defs`, `Basic` |
| Sec. 2, Eq. (3), operator $T$, Assumptions (A) (L84–104) | Homogeneous problem, `T`, assumptions `(A)`, boundary shift | `AdmissibleCoeffs`, `opT`, `opNorm_opT_le`, `boundaryShiftCoeffs`, `boundaryShift_sol_iff` | `Defs`, `Basic` |
| Sec. 2, Theorem 1, Eq. (4) (L108–144) | Banach fixed-point existence, uniqueness, `(I - T)⁻¹ f`, a priori bound | `existsUnique_sol`, `exactSol`, `exactSol_eq_invOneSub`, `exactSol_eq_tsum`, `norm_exactSol_le`, `tendsto_picard_exactSol` | `Basic` |
| Sec. 2, Eq. (5) (L146–149) | `‖v‖ = ‖v'‖_∞` on `C¹[0, 1]` | `lipNorm_eq_sSup_derivWithin`, `H01Icc.norm_eq_sSup_derivWithin`, `H1Icc.normAt_pt0/pt1_eq_sSup_derivWithin_of_pt0/pt1` | `Regularity` |
| Sec. 2, Proposition 1, Eqs. (6)–(8) (L152–217) | `C^m` regularity inheritance & line 207 formalization note | `contDiffOn_exactSol`, `contDiffOn_exactSol_of_contDiffOn`, `contDiffOn_boundarySol`, `regProofCounterCoeffs`, `not_bdd_diffQuot_lipNorm_regProofCounterCoeffs` | `Regularity` |
| Sec. 3, Eqs. (9)–(10) (L225–245) | `P₁` collocation scheme & `2n` algebraic system | `IsPiecewiseLinearOnMesh`, `IsCollocationSol`, `IsAlgebraicSystemSol`, `collocEquivAlgebraicSystem` | `Collocation` |
| Sec. 3, Remark 1 (L248–250) | Unconditional solvability of collocation & algebraic systems | `projOpT`, `opNorm_projOpT_lt_one`, `existsUnique_isCollocationSol`, `existsUnique_isAlgebraicSystemSol` | `Collocation` |
| Sec. 3, Lemma 1, Eqs. (11)–(12) (L254–339) | Projection `P_h`, norm `0` (`n=1`) / `1` (`n≥2`), `sawtoothFun` counterexample, `C¹` convergence & `C²` Lipschitz bound | `p1Interp01`, `opNorm_p1Interp01_one`, `opNorm_p1Interp01_eq_one`, `abs_sub_p1Interp01_le`, `norm_sub_p1Interp01_le_of_contDiffOn`, `sawtoothFun`, `not_tendsto_p1Interp01_of_sawtooth`, `tendsto_p1Interp01_of_contDiffOn` | `Projection` |
| Sec. 3, Theorem 2 Part 1 (L343–347, 354–370) | `(I - P_h T)(u - u_h) = u - P_h u` & `‖u - u_h‖ ≤ (1 - ‖T‖)⁻¹ ‖u - P_h u‖` | `id_sub_projOpT_exactSol_sub_collocSol`, `norm_exactSol_sub_collocSol_le_opNorm`, `norm_exactSol_sub_collocSol_le`, `tendsto_collocSol_of_contDiffOn`, `norm_exactSol_sub_collocSol_le_of_contDiffOn` | `Collocation` |
| Sec. 3, Theorem 2 Part 2 (L348–352, 371–375) | `C^∞` counterexample to `O(h²)` & sharp `O(h² log(1/h))` / `O(h²)` repairs | `supErrCounterCoeffs`, `not_exists_sq_sup_bound_collocSol`, `norm_exactSol_sub_collocSol_continuousMap_le_sq_log`, `norm_exactSol_sub_collocSol_continuousMap_le_sq_of_bound`, `norm_exactSol_sub_collocSol_continuousMap_le_sq_of_contDiffOn_three` | `SupConvergence` |
| Sec. 4.1, Eq. (13) (L385–410) | Paradise Fish shift, diagonal `α = β` uniqueness (`0 < α < 1`), `C^∞` & `O(n⁻² log n)` rate | `paradiseFishCoeffs`, `paradiseFishCoeffs_eq_boundaryShiftCoeffs`, `paradiseFish_eq_linear_of_eq`, `paradiseFish_contDiffOn`, `paradiseFish_colloc_sup_bound` | `Examples` |
| Sec. 4.2, Eq. (14) (L431–446) | Smooth test `u(x) = sin(π x)`, `3α < 1`, true `O(n⁻²)` error | `exactSmoothCoeffs`, `contractConst_exactSmoothCoeffs`, `exactSol_exactSmoothCoeffs`, `exactSmooth_colloc_sup_bound` | `Examples` |
| Sec. 4.3, Eq. (15) (L472–483) | `1/2`-Hölder cusp `√(1/2 - \|x - 1/2\|)`, uniqueness in `C_0[0, 1]`, `O(n^{-1/2})` interpolation, projected collocation solvability | `nonsmoothWeightCoeffs`, `nonsmoothSol`, `holderWith_nonsmoothSol`, `not_lipschitz_nonsmoothSol`, `nonsmoothSol_unique_continuous`, `nonsmooth_interp_error_le`, `nonsmooth_existsUnique_collocSol` | `Examples` |
