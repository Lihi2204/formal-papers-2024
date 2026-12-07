# A Composite Decomposition Method for Large-Scale Global Optimization (`arXiv:2403.01192v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Machine-checked Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework, decomposition algorithms, BMS benchmark suite, and accuracy metrics in Maojiang Tian, Minyang Chen, Wei Du, Yang Tang, Yaochu Jin, and Gary G. Yen, *"A Composite Decomposition Method for Large-Scale Global Optimization"* ([arXiv:2403.01192v2](https://arxiv.org/abs/2403.01192), `TAI_template.tex`). All paper-specific definitions and theorems sit inside `namespace Papers.arxiv_2403_01192`, built on `Mathlib` and reusable optimization modules in `PaperLib`.

## Formalization Notes

Statement discrepancies and missing boundary hypotheses found in `arXiv:2403.01192v2`, together with compiling genuine-carrier counterexamples and certified repairs, are documented in [Formalization Notes](#formalization-notes).

Statement discrepancies, missing side conditions, and pseudocode/formula typos observed in the compiled TeX source `TAI_template.tex` (`arXiv:2403.01192v2`, Tian, Chen, Du, Tang, Jin, and Yen, *"A Composite Decomposition Method for Large-Scale Global Optimization"*) are recorded below, each with its exact compiled source location, a mathematical counterexample, the compiling Lean 4 refutation on genuine carriers, and the certified repair.

---

### 1. Nonnegativity and pointwise sign condition in Definition 3 (`\label{Multiplicative Separability}`, Section II.A, lines 318–328)

- **Source location**: `TAI_template.tex`, lines 318–328 (`\label{Multiplicative Separability}`, Condition 2: `$f_i(\bm{X}_i) \ge 0 \text{ or } f_i(\bm{X}_i) < 0$`).
- **Note**: Two readings of Condition 2 fail to imply argmin separability (Definition 1):
  1. Allowing `$0 \le f_i(\bm{X}_i)$` permits a factor to vanish at an optimum, absorbing all other factors (`0 * ... = 0`) so arbitrary coordinates in another block become joint minimizers despite failing slice optimality at a generic context. For example, on `[0, 1]^2` with `$f(x) = (x_0 - 1)^2 (x_1 - 1)^2$` and context `cv = (1, 1)`, every point `(x_0, x_1)` minimizes every univariate slice at `cv`, whereas `(0, 0)` does not minimize `f`.
  2. Reading Condition 2 pointwise for each `x` makes `0 ≤ f_i(x) ∨ f_i(x) < 0` hold trivially for every real-valued function, admitting sign-changing products such as `f(x) = x_0 * x_1` on `[-1, 1]^2` where the slice minimizer flips sign with the context coordinate.
- **Compiling Lean counterexamples** (`Papers/arxiv_2403_01192/SeparabilityDefs.lean`):
  - `Papers.arxiv_2403_01192.not_isLSGOSeparableOn_zero_absorption` (zero-absorption refutation of `IsLiteralMultSeparableOn`).
  - `Papers.arxiv_2403_01192.not_isLSGOSeparableOn_pointwise_sign_changing` (refutation of pointwise `IsPointwiseMultSeparableOn`).
- **Amended theorem** (`Papers/arxiv_2403_01192/SeparabilityDefs.lean`):
  - Under uniform strict constant sign per block on the box (`IsStrictSignMultSeparableOn`: either `∀ x ∈ boxDomain lb ub, 0 < f_sub j x` or `∀ x ∈ boxDomain lb ub, f_sub j x < 0`, matching prose line 331), `IsStrictSignMultSeparableOn.isLSGOSeparableOn` and `IsFullyMultSeparableOn.isFullySeparableOn` hold unconditionally for every context in `boxDomain lb ub`.

---

### 2. Non-strict monotonicity in Definition 4 (`\label{Composite Separability}`, Section II.A, lines 342–351)

- **Source location**: `TAI_template.tex`, lines 342–351 (`\label{Composite Separability}`, Condition 2: *"H(·) is monotonically increasing in its domain"*).
- **Note**: A non-strictly monotone outer map preserves minimizers forward (`g(x) ≤ g(y) → H(g(x)) ≤ H(g(y))`) but can collapse distinct non-optimal inner values onto the global minimum plateau. On `[-1, 1]^2`, with `g(x) = x_0 + x_1`, `H(t) = max(t, 0)`, and context `cv = (-1, -1)`, every univariate slice at `cv` (`(y_0, -1)` and `(-1, y_1)`) lies in `g ≤ 0`, so `(H ∘ g)(coordSplice {k} cv y) = 0` constantly for all `y ∈ [-1, 1]^2`. Consequently, `x^* = (1, 1)` minimizes both univariate slices at `cv`, yet `(H ∘ g)(cv) = 0 < 2 = (H ∘ g)(x^*)`, so `x^* = (1, 1)` fails to minimize `H ∘ g` globally on `[-1, 1]^2`, giving a counterexample to `IsFullySeparableOn` even though `g` is fully additively separable.
- **Compiling Lean counterexample** (`Papers/arxiv_2403_01192/SeparabilityDefs.lean`):
  - `Papers.arxiv_2403_01192.not_isFullySeparableOn_comp_monotone_max` (forwarding `Optimization.not_isArgminSeparableOn_comp_monotone_max_fin_two`).
- **Amended theorems** (`Papers/arxiv_2403_01192/SeparabilityDefs.lean`):
  - Forward preservation for non-strict `MonotoneOn`: `Papers.arxiv_2403_01192.isMinOn_boxDomain_comp_of_monotoneOn`.
  - Exact two-way separability equivalence under `StrictMonoOn H (g '' boxDomain lb ub)`: `Papers.arxiv_2403_01192.isLSGOSeparableOn_comp_iff_of_strictMonoOn` and `IsStrictCompositeSeparableOn.isLSGOSeparableOn`.

---

### 3. Positivity of factors, `\label{equ8}` polarity, and mixed-objective behavior in DDG (Section II.B, lines 411–428)

- **Source location**: `TAI_template.tex`, lines 411–428.
- **Note**:
  1. Line 411 states that if the minimum of a multiplicatively separable function is positive (`> 0`), it transforms via `ln f = ∑ ln f_i`. However, an even number of uniformly strictly negative factors yields a positive product (`f_1 = -(x_0^2 + 1) < 0`, `f_2 = -(x_1^2 + 1) < 0`, `min f = 1 > 0`) whose real logarithms are undefined at the negative factor values unless one passes to `ln |f_i|`.
  2. Lines 422–428 write *"DDG determines that the two variables ... are multiplicatively separable if [\label{equ8}: mixed log-difference ≠ 0]"*, reversing the polarity of the interaction test: a nonzero logarithmic cross-residual certifies that the two variables lie in a **common** interacting group (not separate multiplicatively separable groups), whereas distinct multiplicative groups yield equality (`= 0`).
  3. Even on strictly positive objectives with disjoint multiplicative subblocks, mixed additive terms break logarithmic linearity: on `example1Fun(x) = x_0^2 + (x_1^2 + 1)(x_2^2 + 1)` over `[1, 2] × [-2, 2]^2`, `0 < example1Fun x` everywhere and `ddgCrossResidual example1Sub2 ... = 0` on the multiplicative part `(x_1^2 + 1)(x_2^2 + 1)`, yet `ddgCrossResidual example1Fun ... = Real.log (10 / 9) ≠ 0`, witnessing DDG's mixed additive-multiplicative limitation (distinct from the `\label{equ8}` wording reversal) that motivates Stage 1 additive removal in CSG.
- **Compiling Lean witnesses** (`Papers/arxiv_2403_01192/DecompositionPrinciples.lean`):
  - `Papers.arxiv_2403_01192.neg_factors_pos_min_witness` (even number of negative factors with `min f = 1 > 0`).
  - `Papers.arxiv_2403_01192.ddgCrossResidual_example1Fun_ne_zero` (witnessing DDG's mixed additive-multiplicative non-vanishing on strictly positive `example1Fun`).
- **Amended theorems** (`Papers/arxiv_2403_01192/DecompositionPrinciples.lean`):
  - `Papers.arxiv_2403_01192.ln_abs_prod_eq_sum_ln_abs_of_ne_zero` (valid for arbitrary nonzero factors via `Real.log |·|`), `exists_group_mem_of_ddgCrossResidual_ne_zero` (correct interaction polarity), and `ddgCrossResidual_eq_zero_of_disjoint_group` (separable vanishing).

---

### 4. Sign changes and `lb i = 0` degeneracy in Proposition 1 and Algorithm 3 (Section III.B, `\label{Pro1}` and `\label{algorithm_MSVD}`, lines 615–679)

- **Source location**: `TAI_template.tex`, lines 615–647 and lines 661–679.
- **Note**:
  1. Proposition 1 writes `F(x) = f(x_1) - f(x_2) = (1/2) * x_i * f'_i(X'_i)` and concludes that `F(x)` is multiplicatively separable. On symmetric boxes `[-a, a]^D` (`a > 0`), the factor `(1/2) * x_i` crosses zero and changes sign, violating Definition 3's constant-sign requirement.
  2. When a lower bound satisfies `lb i = 0` (so `lb i / 2 = lb i`), the lower probe difference `F_{l,l} = f(x_{l,l}) - f(x'_{l,l}) = 0` vanishes (`F_{l,u} = 0` likewise), collapsing the factor `h(lb i) - h(lb i / 2)` for linear factors `h = id` and producing `β₂ = ln 2 > 0` regardless of the convention assigned to `ln 0`.
  3. Line 644 omits the prime on `\boldsymbol{X}'_i` in the final factor `f'_i(X_i)` (written correctly with `X'_i` on lines 632 and 638).
- **Compiling Lean counterexamples** (`Papers/arxiv_2403_01192/AdditiveMultiplicativeStages.lean`):
  - `Papers.arxiv_2403_01192.prop1Extract_sign_changing_on_symmBox` (counterexample to constant-sign multiplicative separability of `prop1Extract` on `[-1, 1]^2`).
  - `Papers.arxiv_2403_01192.msvdBeta2_pos_when_lb_eq_zero` (proves `msvdBeta2 = Real.log 2 > 0` for any logarithm extension `L` agreeing with `Real.log` on `(0, ∞)` when `lb 0 = 0`).
- **Amended theorems** (`Papers/arxiv_2403_01192/AdditiveMultiplicativeStages.lean`):
  - `Papers.arxiv_2403_01192.prop1Extract_eq_sub_mul_general`, `prop1Extract_isMultiplicativelySeparableOn`, `msvdProbeExtracts_abs_pos`, and `msvdBeta2_eq_zero` (exact vanishing under `h (lb i) ≠ h (lb i / 2)`, `h (ub i) ≠ h (ub i / 2)`, and nonzero cofactors).

---

### 5. Evaluation-variable overwrite typo in Algorithm 3 Line 2 (`\label{algorithm_MSVD}`, Section III.B, line 669)

- **Source location**: `TAI_template.tex`, line 669 (`\label{algorithm_MSVD}`, Line 2: `$f'_{l,l} \gets f(\bm{x}'_{u,l})$`).
- **Note**: Algorithm 3 Line 2 assigns `f(\bm{x}'_{u,l})` to `f'_{l,l}` rather than `f'_{u,l}`. Leaving `f'_{u,l}` uninitialized while overwriting `f'_{l,l}` collapses `F_{l,l} = f_{l,l} - f'_{l,l}` to `f(lb) - f(x'_{u,l}) = 0` on strict-sign multiplicatively separable functions such as `f(x) = x_0 * (x_1 + 2)` on `[1, 2]^2`.
- **Compiling Lean counterexample** (`Papers/arxiv_2403_01192/AdditiveMultiplicativeStages.lean`):
  - `Papers.arxiv_2403_01192.msvdLine2_overwrites_fll_witness` (proves `IsFullyMultSeparableOn` and `msvdLine2OverwrittenFLL f lb ub 0 = 0 ≠ 3 / 2 = prop1Extract f 0 lb`, while the corrected assignment yields `msvdBeta2 f lb ub 0 = 0`).
- **Amended definition and theorem**: `Papers.arxiv_2403_01192.msvdDelta1`, `msvdDelta2`, `msvdBeta2`, and `msvdBeta2_eq_zero`.

---

### 6. Stage 2 `F_{u,u} = 0` degeneracy and Stage 3 boundary failure in Figure 1 (`\label{pic4}`, Section III.A, lines 565–574)

- **Source location**: `TAI_template.tex`, Figure 1 (`\label{pic4}`, lines 565–574: `$f(\bm{x}) = x_1 + x_2 \cdot x_3 + \sqrt{x_4 + x_5} + (x_6 - x_7 - 1)^2$`; `CSG.png`, which states the objective without specifying a search box `[lb, ub]`).
- **Note**: Two boundary/zero degeneracies arise when executing Stages 2 and 3 of Algorithm 1 / Algorithm 2 on `fig1ExampleFun`:
  1. **Unconditional Stage 3 GSVD failure on `√(x_4 + x_5)` (0-based `i ∈ {3, 4}`)**: Because `x ↦ √(x_3 + x_4)` is strictly increasing in both coordinates over every box `[lb, ub]` on which the radical is nondecreasing, its univariate minimizer is always attained at the lower boundary `cArc i i = lb i`. For any positive perturbation `δ > 0`, the left probe `cArc i i - δ < lb i` exits bounds immediately on iteration `t = 0`, and `f(base[i := lr.1]) ≤ f(base)` holds since `lr.1 < base i`, forcing `gsvdPred` to return `false` unconditionally across every `(lb, ub, cArc, δ, S)`.
  2. **MSVD `ln |0|` dependence at coordinate `6` (1-based `x_7`) when `ub_6 - (3/4)*ub_7 = 1`**: Whenever a box's upper bound satisfies `ub_6 - (3/4)*ub_7 = 1` (for instance on the formalization's illustrative box `fig1Box = [1, 4]^7`), `(4 - 4 - 1)^2 = 1 = (4 - 2 - 1)^2`, so `prop1Extract fig1ExampleFun 6 fig1Ub = 0`. Consequently MSVD evaluates `L |F_{u,u}| = L 0`: for any logarithm extension `L` agreeing with `Real.log` on `(0, ∞)`, the Stage 2 residual equals `|L 0 - Real.log 36|`, depending on the out-of-domain convention chosen for `L 0` (setting `L 0 = Real.log 36` makes `β₂ = 0`, whereas Lean's totalization `Real.log 0 = 0` yields `Real.log 36`).
- **Compiling Lean witnesses** (`Papers/arxiv_2403_01192/EndToEndAccuracy.lean`):
  - `Papers.arxiv_2403_01192.fig1ExampleFun_gsvdPred_false` and `fig1ExampleFun_gsvd_boundary_exit`.
  - `Papers.arxiv_2403_01192.fig1_prop1Extract_coord_six_ub_eq_zero` (`prop1Extract fig1ExampleFun 6 fig1Ub = 0`).
  - `Papers.arxiv_2403_01192.fig1_msvd_coord_six_log_extension_dep` (proving `|L 0 - Real.log 36|` for every extension `L` on `(0, ∞)`, `0` at `L 0 = Real.log 36`, and `Real.log 36` under `Real.log 0 = 0`).
- **Certified interior repair** (`Papers/arxiv_2403_01192/EndToEndAccuracy.lean`):
  - Replacing `√(x_3 + x_4)` by the interior-minimum radical `√(1 + (x_3 - 2)^2 + (x_4 - 2)^2)` over `[1, 5]^7` (`fig1InteriorFun`) preserves global partial argmin separability across `fig1Groups` (`fig1InteriorFun_isArgminSeparableOn`, `isLSGOSeparableOn_fig1InteriorFun`) and achieves complete Stage 1–4 `csgRun` recovery (`csgRun_fig1InteriorFun_accuracy`, `SA = 1`, `naMatchedMetric = 1`, `naGreedyMetric = 1`).

---

### 7. Nested conditional in Algorithm 4 and RGD union cancellation in Algorithm 5 (`\label{algorithm_NVG}`, Section III.C, lines 718–781)

- **Source location**: `TAI_template.tex`, lines 718–727 (`\label{algorithm_NVG}`, Lines 5–14) and lines 758–776 (`\label{algorithm_RGD}`, Lines 2–21).
- **Note**:
  1. In the pseudocode of Algorithm 4, the second `if |N^*| == 1 ... else ...` block is nested *inside* `if |N^*| == 0` instead of forming an `else if |N^*| == 1` branch. Whenever `|N^*| > 0`, the outer `|N^*| == 0` guard is false, so the algorithm skips adding `x_i` to existing groups or merging interacting groups.
  2. In Algorithm 5, `rgdInteractsOn` probes `x_i` against the union `N` of all remaining active groups held at `ub` (`\label{algorithm_RGD}`, Line 2). When multiple active groups interact individually with `x_i` but exert canceling variations when simultaneously set to `ub`, `rgdInteractsOn` returns `false` on the union (`N`), causing `rgdFindGroupsOnF` to return `[]` without splitting `N`. For instance, on `f(x) = (x_0 - x_1 + x_2)^2` over `[-1, 2]^3` with `cArc _ = 0` and `δ = 1/4`, coordinate `0` interacts with `{1}` and `{2}` individually while evaluating `false` on `{1, 2}` (`ub_1 = ub_2 = 2` makes `x_0 - 2 + 2 = x_0` symmetric around `0`).
- **Compiling Lean counterexamples** (`Papers/arxiv_2403_01192/RecursiveGrouping.lean`, `CompositeGrouping.lean`):
  - `Papers.arxiv_2403_01192.nvgStepLiteral_drops_interacting` (proves `nvgStepLiteral groups nStar x = groups` for all `nStar ≠ []`, and `(1 : Fin 2) ∉ g` for every `g` in the output on `{0}`, `[({0})]` at `x = 1`).
  - `Papers.arxiv_2403_01192.rgd_multi_group_cancellation_witness` (proves `rgdInteractsOn` is `true` on `{1}` and `{2}` individually, `false` on `{1, 2}`, and `rgdFindGroupsOnF ... 0 [{1}, {2}] = []`).
- **Amended definitions and theorems** (`Papers/arxiv_2403_01192/RecursiveGrouping.lean`, `CompositeGrouping.lean`):
  - Three-way branch `nvgStep` (`|N^*| = 0`, `= 1`, `> 1`), connected-component theorem `nvgRun_connected_components`, and `nvgRunOnF_eq_nvgRun_of_agree` proving exact equivalence between `nvgRunOnF` and connected-component `nvgRun` under non-cancellation across unions in `V`.

---

### 8. Golden-section evaluation bound Eq. (13) and FE-count offset (Section III.D, line 825)

- **Source location**: `TAI_template.tex`, Eq. (13), line 825 (`$k = \lceil \log_a \frac{\epsilon}{(ub - lb)} x \rceil$`) and lines 819–830.
- **Note**:
  1. Equation (13) prints an extraneous factor `x` inside the logarithm (`(\epsilon / (ub - lb)) * x`). Setting `x = (ub - lb) / \epsilon > 0` collapses `k` to `0` even when `\epsilon < ub - lb`.
  2. Even with `x` omitted, `⌈log_a(\epsilon / (ub - lb))⌉` counts golden-section **contractions** `m`, whereas `m` contractions consume `m + 1` function evaluations (two interior probes on the first step plus one new probe per subsequent step). On `[0, 1]` with `ε = 7/10`, `1` contraction suffices for bracket width `≤ 7/10` (`(√5 - 1)/2 < 0.7`) while requiring `2` function evaluations (`1` is insufficient since initial probes leave width `(√5 - 1)/2`).
- **Compiling Lean witnesses** (`Papers/arxiv_2403_01192/RecursiveGrouping.lean`):
  - `Papers.arxiv_2403_01192.gssMaxItersPrinted_stray_factor_zero` (verifies `gssMaxItersPrinted lb ub ε ((ub - lb) / ε) = 0` while `ε < width`).
  - `Papers.arxiv_2403_01192.gssContraction_vs_FE_witness` (proves `gssMaxItersCorrected 0 1 (7 / 10) = 1` and `gssFEsForContractions 1 = 2`).
- **Amended theorems** (`Papers/arxiv_2403_01192/RecursiveGrouping.lean`):
  - `Papers.arxiv_2403_01192.gssMaxItersCorrected_le_iff_width_le` and `width_iterMax_gssMaxItersCorrected_le` (bridging to `PaperLib.Optimization.GoldenSectionSearch.Basic`).

---

### 9. Unboundedness below of literal `f₁₅` in Table II (`\label{tab BMS}`, Section IV.A, line 912)

- **Source location**: `TAI_template.tex`, Table II, line 912 (`$F_{15}(\bm{x}) = F_{\mathrm{rast}}(\bm{z}) + F_{\mathrm{prodsqu}}(\bm{z}) + F_{\mathrm{logabs}}(\bm{z}) + \log\{\sum_{k=1}^{D/4/m} F_{\mathrm{schw}}(\bm{z}(P_{(k-1)*m+1}:P_{k*m}))\}$`).
- **Note**: Because `F_schw` vanishes at `z = 0`, the inner sum `∑_{k} F_schw(...)` approaches `0⁺` as `x → o`, so its logarithm diverges to `-∞` rather than attaining a finite minimum at `x = o` (unlike `F_{logabs}(z) = log(1 + ∑ |z_i|)`). On any box containing `o` with slack `o (P 0) < ub (P 0)`, `f₁₅` takes arbitrarily negative values on points where the inner sum is strictly positive (genuine logarithm domain `(0, ∞)`).
- **Compiling Lean witness** (`Papers/arxiv_2403_01192/BenchmarkSuite.lean`):
  - `Papers.arxiv_2403_01192.bmsF15_unbounded_below_near_opt` (for every `B : ℝ`, exhibits `x ∈ boxDomain lb ub` with strictly positive inner Schwefel sum and `bmsF15 m P o x < B`).
- **Amended definitions and theorems** (`Papers/arxiv_2403_01192/BenchmarkSuite.lean`):
  - `Papers.arxiv_2403_01192.isArgminSeparableOn_bmsF15_pos` (argmin separability of literal `bmsF15` on boxes avoiding the zero locus) and `bmsF15Shifted` / `bmsF15Shifted_ge_one` / `isArgminSeparableOn_bmsF15Shifted` (adding `1` inside the logarithm to match `F_logabs`, restoring unique minimum `1` at `x = o`).

---

### 10. Max-without-inj vs. once-only matching in Eq. (16) `NA` (`\label{equ NA}`, Section IV.B, lines 984–992)

- **Source location**: `TAI_template.tex`, Eq. (16) (`\label{equ NA}`, lines 984–989) and prose line 991 (*"The group `g_i` is only checked once"*).
- **Note**: The displayed formula in Eq. (16) takes an independent maximum `max_{j=1..k} |g^*_i ∩ g_j|` for each true group `g^*_i` without excluding already-matched formed groups. Whenever an algorithm (such as RDG2 or MDG on `f₁₄`–`f₁₅`) merges all `m` true non-separable groups into a single formed group `g_1 = ⋃_i g^*_i`, the unconstrained display formula evaluates to `100%` (`1`), contradicting Tables III and IV (`20.0%` at `m = 5` on `f₁₄`–`f₁₅` and average `(2m + 1) / (3m)` across `f₁₀`–`f₁₅`: `73.3%`, `70.0%`, `68.9%`, `68.3%`, `68%`). Enforcing the once-only matching rule from line 991 gives `1 / m` on the merged single group and recovers Tables III and IV accurately.
- **Compiling Lean witness and exact formulas** (`Papers/arxiv_2403_01192/AccuracyMetrics.lean`):
  - `Papers.arxiv_2403_01192.naMetric_merged_single_group` (proves `naFormulaMetric gStar gMerged = 1` whereas `naMatchedMetric gStar gMerged = 1 / m` and `naGreedyMetric gStar gMerged = 1 / m`).
  - `Papers.arxiv_2403_01192.bms_table_four_na_average_formula` (verifies `(4 * 1 + 2 * (1 / m)) / 6 = (2 * m + 1) / (3 * m)` and the exact Table IV ratios for `m ∈ {5, 10, 15, 20, 25}`).

---

### 11. Minor Typographical Notes (Non-Blocking)

- `TAI_template.tex`, lines 669 (`f'_{l,l}` vs. `f'_{u,l}` handled in §5), 672 (`\emph{f}_{u,l}'` undefined until Line 2 is fixed), 789 (`omputational`), 807 (`variableses`), 850 (`Sariables`), and 910 (stray `)` at the end of `F_{13}`), as well as line 522 (`[cv(1:i-1)), x_i, cv(i+1:D))]` unmatched parentheses).
- Boundary behavior noted in text: Algorithm 2 assumes interior minima `x^*_i ∈ (lb_i, ub_i)` when forming `x^*_i - δ`; at boundary minima `x^*_i = lb_i`, any `δ > 0` steps outside `lb_i` (`gsvdLeftProbe_lt_lb_of_min_eq_lb`). Similarly, multimodal objectives can have a strict local slice minimum that shifts globally (`multimodal_local_shift_counterexample`), which is why GSG/CSG invoke convexity/strong-separability hypotheses (`unique_min_spliceUpdate_of_convexOn_of_lt_min`).

## Source & Attribution

- **Title**: *A Composite Decomposition Method for Large-Scale Global Optimization*
- **Author(s)**: Maojiang Tian, Minyang Chen, Wei Du, Yang Tang, Yaochu Jin, Gary G. Yen
- **Copyright**: Copyright © 2024 Maojiang Tian, Minyang Chen, Wei Du, Yang Tang, Yaochu Jin, Gary G. Yen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01192 (`arXiv:2403.01192v2`, 2024-03-02); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2403_01192.lean`, `Papers/arxiv_2403_01192/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (with statement discrepancies and certified repairs recorded in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, example, proposition, algorithm specification, benchmark construction, complexity bound, and grouping accuracy identity in Sections II–IV.B of `TAI_template.tex` (lines 275–1140) is formalized and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems or open-conjecture axioms.

The empirical evolutionary-algorithm evaluation logs and non-mathematical figures/tables in Sections IV.B–V—specifically experimental runs of DECC/SaNSDE, CEC/BNS/BMS runtime tables (`tab GroupResults`, `tab GroupResults1`, `tab FEsForNSV`, `tab OptimizationResults1`, `tab OptimizationResults`), convergence curves (`\label{fcc_mode_classification}`, Fig. 2), and external unincluded Supplementary Sections S.I–S.III—lie outside formal mathematical proof scope; their underlying analytical definitions (`saMetric`, `naMatchedMetric`, `naGreedyMetric`), theoretical proportion formulas (`bms_additive_only_sa_proportions`, `naMetric_merged_single_group`, `bms_table_four_na_average_formula`), benchmark functions (`bmsF1`–`bmsF15`), and end-to-end `csgRun` exact decomposition accuracy theorems (`csgRun_fig1InteriorFun_accuracy`, `csgRun_bmsF12_accuracy`–`csgRun_bmsF15Shifted_accuracy`) are proved formally.

## Module Architecture

### Reusable `PaperLib` Prerequisites (`PaperLib/Optimization/`)

| Module | Scope |
|:--- |:--- |
| [`PaperLib/Optimization/GlobalOptimization/Separability/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GlobalOptimization/Separability/Basic.lean) | Coordinate splicing (`coordSplice`), `DependsOnlyOn`, `IsArgminSeparableOn`, `IsCoordSeparableOn`, `HasCoordMinShiftInvarianceOn`, additive/strict-sign multiplicative/strict-monotone composite separability bridges, and counterexamples |
| [`PaperLib/Optimization/Separability/DifferentialGrouping.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GlobalOptimization/Separability/DifferentialGrouping.lean) | Coordinate shift/forward-difference operators, `dgCrossResidual`, `rdgMixedDiff`, `ddgCrossResidual`, and group interaction theorems |
| [`PaperLib/Optimization/Nonconvex/GoldenSectionSearch.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Nonconvex/GoldenSectionSearch.lean) | Golden-section search `Bracket`, probe rules, and geometric contraction rate `width_iterMax` |

### Paper Modules (`Papers/arxiv_2403_01192/`, `namespace Papers.arxiv_2403_01192`)

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`SeparabilityDefs.lean`](Papers/arxiv_2403_01192/SeparabilityDefs.lean) | 727 | Section II.A: `boxDomain`, `midpointContext`, `IsGroupPartition`, general/additive/multiplicative/composite separability, Examples 1–2, and sign/plateau counterexamples |
| [`DecompositionPrinciples.lean`](Papers/arxiv_2403_01192/DecompositionPrinciples.lean) | 533 | Section II.B: DG, RDG (`IsUnitSupportedIn`), DDG (`\label{equ8}`, `ddgCrossResidual_example1Fun_ne_zero`), Minimum Points Shift Principle (`spliceUpdate`), and multimodal shift counterexample |
| [`AdditiveMultiplicativeStages.lean`](Papers/arxiv_2403_01192/AdditiveMultiplicativeStages.lean) | 795 | Section III.A–B: Stage 1 additive test (`csgBeta1`), Proposition 1 (`prop1Extract`), MSVD (`msvdBeta2`), Line 2 overwrite witness, and 7-D Figure 1 problem (`fig1ExampleFun`) |
| [`RecursiveGrouping.lean`](Papers/arxiv_2403_01192/RecursiveGrouping.lean) | 946 | Section III.A, III.C–D: GSVD (`gsvdLocalMinTest`, `gsvdStepRadius`), RGD/NVG (`rgdFindGroups`, `rgdQueryCount_le`, `nvgRun_connected_components`), `csgBuildArchive`, `csgDecompose_partitions_coords`, FE counts, non-vacuous `nvgTotalQueries_le`, and Eq. (13) GSS bounds |
| [`CompositeGrouping.lean`](Papers/arxiv_2403_01192/CompositeGrouping.lean) | 768 | Section III: genuine GSS minimizer `csgGssMin` (`abs_csgGssMin_sub_le_half`), adaptive probe loop (`probeLoopAux`, `gsvdPred`, `rgdInteractsOn`, `rgdFindGroupsOnF`, `nvgRunOnF`), multi-group RGD cancellation witness (`rgd_multi_group_cancellation_witness`), and end-to-end `csgRun` (`csgRun_partitions_coords`, `nvgRunOnF_eq_nvgRun_of_agree`) |
| [`SeparableBasisFunctions.lean`](Papers/arxiv_2403_01192/SeparableBasisFunctions.lean) | 788 | Section IV.A: `shiftedPermVec`, `vecSlice`, slice pullback theorems, and separable basis functions (`basisSphere`, `basisRastrigin`, `basisElliptic`, `basisProdSq`, `basisProdRastrigin`, `basisCone`, `basisLogAbs`) |
| [`NonseparableBasisFunctions.lean`](Papers/arxiv_2403_01192/NonseparableBasisFunctions.lean) | 688 | Section IV.A: non-separable bases (`basisRosenbrock`, `basisSchwefel12`, `basisRotRastrigin`, `givensRot`) and DG / variational non-separability |
| [`BenchmarkSuite.lean`](Papers/arxiv_2403_01192/BenchmarkSuite.lean) | 1,338 | Section IV.A: BMS test suite `bmsF1`–`bmsF15` + regularized `bmsF15Shifted`, slice arithmetic (`bms_slice_lengths_exact`), global minima, `bmsF15` unboundedness below, and coordinate/partial argmin separability |
| [`AccuracyMetrics.lean`](Papers/arxiv_2403_01192/AccuracyMetrics.lean) | 648 | Section IV.B: `saMetric`, `naFormulaMetric` / `naMatchedMetric` / `naGreedyMetric`, exact permutation recovery (`naGreedyMetric_exact_recovery_equiv`), and Table III/IV analytical proportion formulas |
| [`EndToEndAccuracy.lean`](Papers/arxiv_2403_01192/EndToEndAccuracy.lean) | 945 | Section III.A–C, IV.B: Figure 1 Stage 2/3 degeneracy (`fig1_msvd_coord_six_log_extension_dep` on `fig1Box`, unconditional `fig1ExampleFun_gsvdPred_false`), `csgBuildArchive_cArc_spec`, and end-to-end `csgRun` exact recovery on `fig1InteriorFun` (`csgRun_fig1InteriorFun_accuracy`) |
| [`BmsBoxCalibration.lean`](Papers/arxiv_2403_01192/BmsBoxCalibration.lean) | 941 | Section IV.A–B: Taylor cosine/sine sandwiches, `rotRastLine_unimodal_sandwich`, 16-D BMS setup (`bmsPerm`, `bmsRot`, `bmsShift`, `bmsBox`, `bmsS1Star`–`bmsS3Star`, `bmsGroupStar`, `bmsAdj`), additive-summand cancellation identities, and `bmsQ1_stage1_zero` |
| [`BmsQuarterCalibration.lean`](Papers/arxiv_2403_01192/BmsQuarterCalibration.lean) | 751 | Section IV.A–B: `Q2` Stage 1–2 calibration (`bmsQ2_prodSq_stage12`, `bmsQ2_prodRast_stage12`) and `Q3` Stage 1–3 calibration (`bmsQ3_logAbs_stage123`, `bmsQ3_cone_stage123`) over `bmsBox` |
| [`BmsQ0Calibration.lean`](Papers/arxiv_2403_01192/BmsQ0Calibration.lean) | 913 | Section IV.A–B: `Q0` block forms (`schw2`, `q0RotSum`, `q0RotSqrt`, `q0SchwSum`, `q0SchwLog`), outer-monotone lifting (`csgGssMin_lift_unimodal`, `q0_lift_diff`), and `Q0` Schwefel 1.2 Stage 1–4 calibration (`bmsQ0_schw_stage12`, `bmsQ0_schw_stage34`) |
| [`BmsQ0RotRastCalibration.lean`](Papers/arxiv_2403_01192/BmsQ0RotRastCalibration.lean) | 1,286 | Section IV.A–B: `Q0` rotated-Rastrigin Stage 1–4 calibration (`bmsQ0_rotRast_stage12`, `bmsQ0_rotRast_stage34`) on `bmsF12` (`q0RotSum`) and `bmsF14` (`q0RotSqrt`) over `bmsBox` |
| [`BmsEndToEndAccuracy.lean`](Papers/arxiv_2403_01192/BmsEndToEndAccuracy.lean) | 548 | Section IV.B: full Stage 1–4 `csgRun` exact recovery theorems `csgRun_bmsF12_accuracy`, `csgRun_bmsF13_accuracy`, `csgRun_bmsF14_accuracy`, `csgRun_bmsF15Shifted_accuracy` (`SA = 1`, `NA_matched = 1`, `NA_greedy = 1`) |
| [`../arxiv-2403.01192.lean`](Papers/arxiv_2403_01192/) | 136 | Root umbrella re-exporting all fifteen paper modules |

## Source-to-Lean Correspondence

| Compiled Source Item (`TAI_template.tex`) | Primary Module | Key Declarations (`Papers.arxiv_2403_01192.*`) |
|:--- |:--- |:--- |
| Sec. II.A, Def. 1 (`\label{defn:Separability}`, ll. 279–300) | `SeparabilityDefs.lean` | `IsGroupPartition`, `.le_dim`, `.eq_or_lt_dim`, `.exists_eq_singleton_of_eq`, `singletonPartition`, `IsLSGOSeparableOn`, `IsFullySeparableOn`, `IsPartiallySeparableOn` |
| Sec. II.A, Def. 2 (`\label{Additive Separability}`, ll. 302–313) | `SeparabilityDefs.lean` | `IsLSGOAdditivelySeparableOn`, `IsFullyAdditivelySeparableOn`, `IsLSGOAdditivelySeparableOn.isLSGOSeparableOn`, `IsFullyAdditivelySeparableOn.isFullySeparableOn` |
| Sec. II.A, Def. 3 (`\label{Multiplicative Separability}`, ll. 318–331) | `SeparabilityDefs.lean` | `IsLiteralMultSeparableOn`, `IsPointwiseMultSeparableOn`, `IsStrictSignMultSeparableOn`, `IsFullyMultSeparableOn`, `IsStrictSignMultSeparableOn.isLSGOSeparableOn`, `not_isLSGOSeparableOn_zero_absorption`, `not_isLSGOSeparableOn_pointwise_sign_changing` |
| Sec. II.A, Ex. 1 (`\label{MSV}`, ll. 333–340) | `SeparabilityDefs.lean` | `example1Fun`, `example1Sub2`, `example1Stage1Groups`, `isLSGOAdditivelySeparableOn_example1Fun`, `isArgminSeparableOn_example1Sub2`, `isFullySeparableOn_example1Fun` |
| Sec. II.A, Def. 4 (`\label{Composite Separability}`, ll. 342–351) | `SeparabilityDefs.lean` | `IsLiteralCompositeSeparableOn`, `IsStrictCompositeSeparableOn`, `isMinOn_boxDomain_comp_of_monotoneOn`, `isLSGOSeparableOn_comp_iff_of_strictMonoOn`, `not_isFullySeparableOn_comp_monotone_max` |
| Sec. II.A, Ex. 2 (ll. 352–356) | `SeparabilityDefs.lean` | `example2Fun`, `isFullySeparableOn_example2Fun`, `isMinOn_example2Fun_zero` |
| Sec. II.B, DG & RDG (ll. 370–409) | `DecompositionPrinciples.lean` | `exists_group_mem_of_dgCrossResidual_ne_zero`, `exists_group_mem_of_dgCrossResidual_ne_zero_on_boxDomain`, `IsUnitSupportedIn`, `exists_group_inter_of_rdg_ineq`, `exists_group_inter_of_rdg_ineq_on_boxDomain` |
| Sec. II.B, DDG, `\label{equ9}` (ll. 410–440) | `DecompositionPrinciples.lean` | `ln_prod_eq_sum_ln_of_pos`, `ln_abs_prod_eq_sum_ln_abs_of_ne_zero`, `neg_factors_pos_min_witness`, `exists_group_mem_of_ddgCrossResidual_ne_zero`, `ddgCrossResidual_eq_zero_of_disjoint_group`, `ddgCrossResidual_example1Fun_ne_zero` |
| Sec. II.B, Minimum Points Shift Principle (ll. 442–476) | `DecompositionPrinciples.lean` | `spliceUpdate`, `lt_min_spliceUpdate_of_unique_min`, `lt_min_spliceUpdate_of_hasCoordMinShiftInvarianceOn`, `unique_min_spliceUpdate_of_convexOn_of_lt_min`, `multimodal_local_shift_counterexample` |
| Sec. III.A, Alg. 1 (`\label{algorithm_CSG}`, ll. 502–563) | `AdditiveMultiplicativeStages.lean`, `RecursiveGrouping.lean`, `CompositeGrouping.lean`, `EndToEndAccuracy.lean` | `csgProbeLU`, `csgProbeUL`, `csgDelta1`, `csgDelta2`, `csgBeta1`, `csgBeta1_eq_zero_of_isLSGOAdditivelySeparableOn`, `CsgOutput`, `CsgArchiveState`, `csgBuildArchive`, `csgBuildArchive_cArc_spec`, `csgGssMin`, `abs_csgGssMin_sub_le_half`, `csgRun`, `csgRun_partitions_coords` |
| Sec. III.A, Fig. 1 (`\label{pic4}`, ll. 565–574) | `AdditiveMultiplicativeStages.lean`, `EndToEndAccuracy.lean` | `fig1ExampleFun`, `fig1Box`, `fig1Groups`, `isGroupPartition_fig1Groups`, `fig1ExampleFun_stage_summary`, `fig1ExampleFun_isArgminSeparableOn`, `isLSGOSeparableOn_fig1ExampleFun`, `fig1_prop1Extract_coord_six_ub_eq_zero`, `fig1_msvd_coord_six_log_extension_dep`, `fig1ExampleFun_gsvdPred_false`, `fig1ExampleFun_gsvd_boundary_exit`, `fig1InteriorFun`, `csgRun_fig1InteriorFun_accuracy` |
| Sec. III.A, Alg. 2 (`\label{algorithm_GSVD}`, ll. 577–603) | `RecursiveGrouping.lean`, `CompositeGrouping.lean` | `gsvdLocalMinTest`, `gsvdLocalMinTest_of_strictCoordMin`, `gsvdLeftProbe_lt_lb_of_min_eq_lb`, `gsvdStepRadius`, `exists_width_lt_gsvdStepRadius`, `probeLoopAux`, `probeLoopAux_nonzero_or_oob`, `gsvdPred`, `gsvdPred_eq_decide_of_inBounds` |
| Sec. III.B, Prop. 1 (`\label{Pro1}`, ll. 615–647) | `AdditiveMultiplicativeStages.lean` | `prop1Extract`, `prop1Extract_eq_sub_mul_general`, `prop1Extract_eq_half_mul`, `prop1Extract_isMultiplicativelySeparableOn`, `prop1Extract_sign_changing_on_symmBox` |
| Sec. III.B, Alg. 3 (`\label{algorithm_MSVD}`, ll. 661–679) | `AdditiveMultiplicativeStages.lean` | `msvdDelta1`, `msvdDelta2`, `msvdBeta2`, `msvdProbeExtracts_abs_pos`, `msvdBeta2_eq_zero`, `msvdBeta2_pos_when_lb_eq_zero`, `msvdLine2OverwrittenFLL`, `msvdLine2_overwrites_fll_witness` |
| Sec. III.C, Alg. 4–5 (`\label{algorithm_NVG}`, ll. 705–781) | `RecursiveGrouping.lean`, `CompositeGrouping.lean` | `rgdMinShiftInteracts`, `not_hasCoordMinShiftInvarianceOn_of_rgdMinShiftInteracts`, `rgdFindGroups`, `rgdQueryCount`, `rgdFindGroups_eq_filter`, `rgdQueryCount_le`, `nvgStepLiteral_drops_interacting`, `nvgStep`, `nvgRun`, `nvgRun_connected_components`, `rgdInteractsOn`, `rgdFindGroupsOnF`, `nvgRunOnF`, `nvgRunOnF_eq_nvgRun_of_agree`, `rgd_multi_group_cancellation_witness` |
| Sec. III.D, Eq. (13) & Table I (`\label{com}`, ll. 785–866) | `RecursiveGrouping.lean` | `csgStage1FEs`, `csgStage2FEs`, `csgSeparableStagesFEs`, `csgDetectionFEs_no_separable`, `csgSeparableStagesFEs_bms_f1_f2`, `nvgTotalQueries_le`, `gssContractionRatio`, `gssMaxItersPrinted_stray_factor_zero`, `gssMaxItersCorrected_le_iff_width_le`, `width_iterMax_gssMaxItersCorrected_le`, `gssFEsForContractions`, `gssContraction_vs_FE_witness` |
| Sec. IV.A, Basis Functions & BMS `f₁`–`f₁₅` (`\label{tab BMS}`, ll. 887–964) | `SeparableBasisFunctions.lean`, `NonseparableBasisFunctions.lean`, `BenchmarkSuite.lean` | `basisSphere`–`basisLogAbs`, `basisRosenbrock`, `basisSchwefel12`, `basisRotRastrigin`, `givensRot`, `bmsF1`–`bmsF15`, `bmsF15Shifted`, `bmsF1_ge_one`–`bmsF15Shifted_ge_one`, `bmsF15_unbounded_below_near_opt`, `isFullySeparableOn_bmsF1`–`bmsF9`, `isArgminSeparableOn_bmsF10`–`bmsF15_pos` |
| Sec. IV.B, Eqs. (15)–(16), Tables III–IV, & 16-D BMS recovery (ll. 969–1090) | `AccuracyMetrics.lean`, `BmsBoxCalibration.lean`, `BmsQuarterCalibration.lean`, `BmsQ0Calibration.lean`, `BmsQ0RotRastCalibration.lean`, `BmsEndToEndAccuracy.lean` | `saMetric`, `saMetric_eq_one_iff`, `bms_additive_only_sa_proportions`, `naFormulaMetric`, `IsOnceOnlyMatching`, `naMatchedMetric`, `naGreedyMetric`, `naMetric_bounds`, `naMetric_exact_recovery`, `naGreedyMetric_exact_recovery`, `naGreedyMetric_exact_recovery_equiv`, `naMetric_merged_single_group`, `bms_table_four_na_average_formula`, `bmsQ1_stage1_zero`, `bmsQ2_prodSq_stage12`, `bmsQ2_prodRast_stage12`, `bmsQ3_logAbs_stage123`, `bmsQ3_cone_stage123`, `bmsQ0_schw_stage12`, `bmsQ0_schw_stage34`, `bmsQ0_rotRast_stage12`, `bmsQ0_rotRast_stage34`, `csgRun_bmsF12_accuracy`–`csgRun_bmsF15Shifted_accuracy` |
