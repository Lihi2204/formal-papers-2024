# Weighted Approximation By Max-Product Generalized Exponential Sampling Series (`arXiv:2409.14884`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four statement discrepancies observed while formalizing Satyaranjan Pradhan and Madan Mohan Soren, *"Weighted Approximation By Max-Product Generalized Exponential Sampling Series"* (`arXiv:2409.14884`, `main.tex`, submitted 2024-09-23), together with compiling counterexamples on genuine kernels and functions and the corresponding repaired Lean 4 statements. Minor notational and typographical normalizations are also summarized at the end.

---

### 1. Bounded-Interval Sampling Index Set (`Lemma 2.3(1)`, `main.tex:184-195`)

- **Source statement**: For a compact interval $I = [a, b] \subset \mathbb{R}_+$ and $x \in I$, Lemma 2.3(1) asserts $\bigvee_{k \in \mathbb{J}_w} |\chi(e^{-k} x^w)| \ge \eta(x)$ where $\mathbb{J}_w = \{k \in \mathbb{Z} : \lceil w \log a \rceil \le k \le \lfloor w \log b \rfloor\}$.
- **Note**: Choosing $k_1 = \lfloor w \log x \rfloor$ puts $e^{-k_1} x^w \in [1, e)$, which guarantees $k_1 \le \lfloor w \log b \rfloor$ for $x \le b$ but need not satisfy $\lceil w \log a \rceil \le k_1$ when $x$ is close to $a$. Consequently, $\mathbb{J}_w$ can either be empty or omit the witness $k_1$:
  - On $[3/2, 2]$ with $w = 1$ and $\chi = \mathbf{1}_{[1, e]}$ ($\eta = 1$), $\lceil \log(3/2) \rceil = 1 > 0 = \lfloor \log 2 \rfloor$, so $\mathbb{J}_1 = \emptyset$ and the supremum is $0 < 1$.
  - On $[3/2, e]$ with $w = 1$ and $x = 3/2$, $\mathbb{J}_1 = \{1\}$, missing $k_1 = 0$, and $|\chi(e^{-1} \cdot 3/2)| = 0 < 1$.
- **Lean counterexamples**: [`erratum_lemma2_3_empty`](Papers/arxiv_2409_14884/ErrataBasic.lean) and [`erratum_lemma2_3_miss`](Papers/arxiv_2409_14884/ErrataBasic.lean) using `paperIndexSet` and `boxKernel`.
- **Formalized statement**: [`repairedIndexSet`](Papers/arxiv_2409_14884/Preliminaries.lean) replaces $\lceil w \log a \rceil$ with $\lfloor w \log a \rfloor$, giving [`floor_mul_log_mem_repairedIndexSet`](Papers/arxiv_2409_14884/Preliminaries.lean) and [`le_bigVeeOn_repairedIndexSet`](Papers/arxiv_2409_14884/Preliminaries.lean). Since $\exp(\lfloor w \log a \rfloor / w)$ can lie slightly below $a$, the bounded-interval operator properties (`Lemma 2.6(1)–(4)`, [`maxProductOpOn`](Papers/arxiv_2409_14884/MaxProductOperators.lean)) take function hypotheses on $(0, \infty)$.

---

### 2. Weighted Operator Norm Factor (`Theorem 3.2`, `main.tex:282-307`)

- **Source statement**: Theorem 3.2 states that for $w > 0$ and a kernel satisfying $(\chi_1)$ and $(\chi_2)$ with $\mu = 2$,
  $$\| MG_w^\chi \|_{\mathcal{B}^{\overline{\omega}}(\mathbb{R}_+) \to \mathcal{B}^{\overline{\omega}}(\mathbb{R}_+)} \le \frac{1}{\eta^2} \left( m_0(\chi) + \frac{2}{w} m_1(\chi) + \frac{1}{w^2} m_2(\chi) \right).$$
- **Note**: In lines 294–296 of `main.tex`, the proof replaces $\bigvee_{k \in \mathbb{Z}} \Psi(e^{k/w}) |\chi(e^{-k} x^w)|$ with $|MG_w^\chi(\Psi, x)|$ (dropping the normalization denominator $\bigvee_k \chi(e^{-k} x^w)$) and then applies Theorem 3.1, introducing a spurious $1/\eta$ factor on top of the $1/\eta$ already coming from line 289. When $\eta > 1$, scaling $\chi$ by a positive constant leaves $MG_w^\chi$ invariant while scaling $m_j(\chi)/\eta^2$ as $1/\eta$. Specifically, for $\chi = 10 \cdot \mathbf{1}_{[1, e]}$ ($\eta = 10$, $m_0, m_1, m_2 \le 10$), $w = 1$, and $f \equiv 1$ ($\|f\|_{\overline{\omega}} = 1$), we have $\|MG_1^\chi f\|_{\overline{\omega}} = 1$, whereas $\frac{1}{10^2}(m_0 + 2 m_1 + m_2) \le \frac{2}{5} < 1$.
- **Lean counterexample**: [`erratum_theorem3_2_inv_sq_fails`](Papers/arxiv_2409_14884/ErrataBasic.lean) on `scaledBoxKernel` ($\eta = 10$).
- **Formalized statement**: [`weightedNorm_maxProductOp_le`](Papers/arxiv_2409_14884/MaxProductOperators.lean) and [`sSup_weightedNorm_maxProductOp_le`](Papers/arxiv_2409_14884/MaxProductOperators.lean) establish the sharp bound with factor $1 / \eta$.

---

### 3. Sampling-Rate Hypothesis $1 \le w$ and Absolute Moments (`Theorem 3.4`, `main.tex:381-401`)

- **Source statement**: Theorem 3.4 states for any kernel satisfying $(\chi_1), (\chi_2)$ with $\mu = 5$ and $f \in \mathcal{UB}_+^{\overline{\omega}}(\mathbb{R}_+)$ that
  $$\| MG_w^\chi(f, x) - f(x) \|_{\overline{\omega}} \le \frac{64 \, \Omega(f, 1/w)}{\eta} (M_0(\chi) + M_5(\chi)).$$
- **Note**: Two conditions used in the proof are missing or written differently in the theorem statement:
  1. **Implicit lower bound $1 \le w$**: Line 398 sets $\delta = 1/w$ under the line-392 hypothesis $\delta \le 1$ (so that $16(1 + \delta^2)^2 \le 64$). Without $1 \le w$, the claim fails for small $w$: with $\chi = \mathbf{1}_{[1, e]}$ ($\eta = 1$, $m_0, m_5 \le 1$), $f(x) = \Psi(x) = 1 + \log^2 x \in \mathcal{UB}_+^{\overline{\omega}}(\mathbb{R}_+)$, and $w = 1/100$, the left-hand side is at least $10000$ while the right-hand side is at most $384$.
  2. **Algebraic vs. discrete absolute moments**: The statement writes algebraic moments $M_0(\chi) + M_5(\chi)$ instead of discrete absolute moments $m_0(\chi) + m_5(\chi)$. For the nonnegative kernel $\chi = \mathbf{1}_{[1, e]} + \mathbf{1}_{[e^{100}, e^{101}]}$, every point $k - \log u$ in the support is nonpositive, so $M_0(\chi, u) = 1$ and $M_5(\chi, u) = 0$ identically in $u > 0$. With $w = 1$ and $f = \Psi$, the bound using $M_0 + M_5$ is at most $192$, while $\|MG_1^\chi \Psi - \Psi\|_{\overline{\omega}} \ge 10000$.
- **Lean counterexamples**: [`erratum_theorem3_4_small_w_fails`](Papers/arxiv_2409_14884/ErrataBasic.lean) and [`erratum_theorem3_4_alg_moments_fail`](Papers/arxiv_2409_14884/ErrataBasic.lean) (using `boxKernel` and `twoBumpKernel`).
- **Formalized statement**: [`abs_maxProductOp_sub_le_weightedLogModulus`](Papers/arxiv_2409_14884/MaxProductOperators.lean) and [`weightedNorm_maxProductOp_sub_le`](Papers/arxiv_2409_14884/MaxProductOperators.lean) explicitly assume `1 ≤ w` and replace `M₀ + M₅` with `discreteAbsMoment χ 0 + discreteAbsMoment χ 5` (and normalize the norm notation to `weightedNorm`).

---

### 4. Quantitative Voronovskaja Commutation (`Theorem 3.5`, `main.tex:417-453`)

- **Source statement**: For a kernel satisfying $(\chi_1)$, $(\chi_2)$, and $(\chi_3)$ up to order $r$ (with constant algebraic moments $M_t(\chi)$ and $\mu = r + 5$) and $f \in C^r(\mathbb{R}_+)$ with $\vartheta^r f \in \mathcal{UB}_+^{\overline{\omega}}(\mathbb{R}_+)$, Theorem 3.5 states for every $x \in \mathbb{R}_+$ that
  $$\left| w^r \left[ MG_w^\chi(f; x) - \frac{1}{M_0(\chi)} \sum_{t=0}^r \frac{\vartheta^t f(x)}{t! \, w^t} M_t(\chi) \right] \right| \le \frac{64}{r! \, M_0(\chi)} (1 + \log^2 x) \, \Omega(\vartheta^r f, w^{-1}) (m_r(\chi) + m_{r+5}(\chi)).$$
- **Note**: In lines 436–438 of `main.tex`, the proof moves the nonlinear supremum operator $\bigvee_{k \in \mathbb{Z}}$ inside the finite sum $\sum_{t=0}^r$ as an equality (and splits $\bigvee_k (A_k + B_k)$ as an equality in line 429). Because $T \mapsto \bigvee_{k \in \mathbb{Z}} T_k$ is subadditive rather than linear, $\bigvee_k \sum_{t=0}^r c_t(k)$ can be strictly smaller than $\sum_{t=0}^r \bigvee_k c_t(k)$. With $r = 2$, $f(t) = \Psi(t) = 1 + \log^2 t$ (so $\vartheta^2 \Psi \equiv 2$ has $\Omega(\vartheta^2 \Psi, 1/2) = 0$), $x = 1$, $w = 2$, and the explicit kernel `piecewiseMomentKernel` satisfying $(\chi_1)$ for all $\mu \ge 0$, $(\chi_2)$ with $\eta = 1$, and $(\chi_3)$ with positive constants $(M_0, M_1, M_2) = (1, 1, 4)$, the paper's right-hand side equals $0$ whereas its left-hand side equals $3$. In addition, line 451 sets $\delta = w^{-1}$ using $\delta \le 1$, which implicitly requires $1 \le w$.
- **Lean counterexample**: [`erratum_theorem3_5_commute_fails`](Papers/arxiv_2409_14884/ErrataVoronovskaja.lean) using `piecewiseMomentKernel` and `psiWeight`.
- **Amended formulations**:
  1. [`voronovskaja_maxProductOp_le`](Papers/arxiv_2409_14884/Voronovskaja.lean) (and [`voronovskaja_maxProductOp_le_of_kernelLowerBound`](Papers/arxiv_2409_14884/Voronovskaja.lean)) establishes the two-sided estimate for $1 \le w$ with the Mellin–Taylor polynomial kept inside `maxProductOp`:
     $$w^r \left| MG_w^\chi(f; x) - MG_w^\chi(P_{r,x}; x) \right| \le \frac{64}{r! \, M_0(\chi)} (1 + \log^2 x) \, \Omega(\vartheta^r f, w^{-1}) (m_r(\chi) + m_{r+5}(\chi)).$$
  2. [`voronovskaja_maxProductOp_sub_sum_le`](Papers/arxiv_2409_14884/Voronovskaja.lean) establishes the one-sided upper bound with $\frac{1}{M_0(\chi)} \sum_{t=0}^r \frac{\vartheta^t f(x)}{t! \, w^t} M_t(\chi)$ whenever $(\vartheta^t f)(x) \ge 0$ for all $t \le r$.
  3. [`tendsto_voronovskaja_maxProductOp`](Papers/arxiv_2409_14884/Voronovskaja.lean) gives the asymptotic convergence as $w \to \infty$ when $\vartheta^r f \in \mathcal{UB}^{\overline{\omega}}(\mathbb{R}_+)$.
  4. [`voronovskaja_joint_nonvacuity`](Papers/arxiv_2409_14884/ErrataVoronovskaja.lean) verifies all hypotheses jointly on `piecewiseMomentKernel` and `t ↦ t / (1 + t)` with strictly positive modulus $0 < \Omega(\vartheta f, 1/2)$.

---

### 5. Minor Notational and Typographical Normalizations

For completeness, the formalization standardizes the following minor notational variations in `main.tex`:

- **Condition $(\chi_2)$**: `main.tex:158` writes $\inf_{x \in [1, e]} \chi(x) =: \eta(x)$ even though the infimum over $[1, e]$ is independent of $x$ and assumed positive; formalized as a uniform constant `0 < η` in `KernelLowerBound χ η`.
- **Lemma 2.5(3)–(5) (`main.tex:220-224`)**: Normalizes the typographical $\mu(f, \delta)$ in (3) to $\Omega(f, \delta)$, makes $\delta > 0$ explicit in (4), and uses the right-hand limit $\delta \to 0^+$ (`𝓝[>] 0`) in (5).
- **Theorem 3.3 proof (`main.tex:310-377`)**: The kernel tail split at lines 349–363 omits the factor $w$ in $|k - w \log x| > \delta$ (matching $|k/w - \log x| > \delta \iff |k - w \log x| > \delta w$), and the pointwise convergence conclusion holds for all nonnegative functions in `IsWeightedBounded` (subsuming bounded functions).
- **Mellin–Taylor notation (`main.tex:409-415`)**: Normalizes typographical $f(t)$ vs. $f(u)$, $\eta$ vs. $\vartheta$, and global `ContDiffOn ℝ r f (Ioi 0)` regularity on $(0, \infty)$ so all iterated Euler operators $\vartheta^t f$ are well defined along the interval between $u$ and $x$.

## Source & Attribution

- **Title**: *Weighted Approximation By Max-Product Generalized Exponential Sampling Series*
- **Author(s)**: Satyaranjan Pradhan, Madan Mohan Soren
- **Copyright**: Copyright © 2024 Satyaranjan Pradhan, Madan Mohan Soren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14884 (`arXiv:2409.14884v2`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers **all mathematical definitions, lemmas, and theorems in Sections 2 and 3** of `main.tex` (arXiv preprint `arXiv:2409.14884`, submitted 2024-09-23; no explicit version suffix is recorded in the staged metadata) inside `namespace Papers.arxiv_2409_14884`.

- **Canonical carriers**: The Mellin differential calculus in Section 3 reuses `MeasureTheory.eulerHomogOp` (`ϑ f t = t • deriv f t`) from `PaperLib.Analysis.MellinTransform.Differential` together with Mathlib's `ContDiffOn`, `iteratedDeriv`, Taylor Lagrange remainder (`taylor_mean_remainder_lagrange_iteratedDeriv`), and normed space APIs.
- **Statement discrepancies & repairs**: Four source statements require amended hypotheses or bounds (Lemma 2.3(1) lower index endpoint, Theorem 3.2 `1 / η` vs `1 / η²` norm factor, Theorem 3.4 `1 ≤ w` and absolute moments `m₀ + m₅`, and Theorem 3.5 nonlinear supremum commutation inside the Voronovskaja theorem). Both the amended theorems and compiling Lean counterexamples to the original statements are included and documented in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2409_14884.lean](Papers/arxiv_2409_14884/) | Public umbrella exporting all seven modules |
| [Preliminaries.lean](Papers/arxiv_2409_14884/Preliminaries.lean) | Log-uniform continuity, `bigVee`/`bigVeeOn` API, kernel assumptions `(χ₁)`–`(χ₃)`, Lemmas 2.1–2.3 |
| [MellinTaylor.lean](Papers/arxiv_2409_14884/MellinTaylor.lean) | Pullback `f ∘ Real.exp` regularity, `iteratedDeriv`–`eulerHomogOp` identity, Mellin–Taylor Lagrange remainder |
| [WeightedSpaces.lean](Papers/arxiv_2409_14884/WeightedSpaces.lean) | Weights `omegaBar`/`psiWeight`, spaces `IsWeightedBounded`/`IsWeightedLogUC`/`WeightedLogUC`, Definition 2.4, Lemma 2.5 |
| [MaxProductOperators.lean](Papers/arxiv_2409_14884/MaxProductOperators.lean) | Operators `maxProductOpOn`/`maxProductOp`, Lemma 2.6, Theorems 3.1–3.4 |
| [Voronovskaja.lean](Papers/arxiv_2409_14884/Voronovskaja.lean) | Mellin–Taylor remainder bounds, repaired Voronovskaja Theorem 3.5 (`voronovskaja_maxProductOp_le`), one-sided sum bound, asymptotic limit |
| [ErrataBasic.lean](Papers/arxiv_2409_14884/ErrataBasic.lean) | Compiling counterexamples for Lemma 2.3(1), Theorem 3.2, and Theorem 3.4 |
| [ErrataVoronovskaja.lean](Papers/arxiv_2409_14884/ErrataVoronovskaja.lean) | Compiling counterexample for Theorem 3.5 commutation and joint non-vacuity witness `voronovskaja_joint_nonvacuity` |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Status / Notes |
|:--- |:--- |:--- |
| Sec. 2: Log-uniform continuity, $\bigvee_\Lambda T_l$, $(\chi_1)$, $(\chi_2)$ | `IsLogUniformContinuous`, `bigVeeOn`, `bigVee`, `IsKernelBoundedMeasurable`, `discreteAbsMoment`, `KernelMomentFinite`, `KernelLowerBound` | Faithful (with explicit `η > 0` constant in `KernelLowerBound`) |
| Sec. 2, Lemma 2.1 ($m_\nu(\chi) < \infty$ for $0 \le \nu \le \mu$) | `kernelMomentFinite_of_le`, `discreteAbsMoment_le_of_le` | Faithful |
| Sec. 2, Lemma 2.2 (uniform $O(w^{-\nu})$ tail decay) | `bigVeeOn_tail_le_div_rpow`, `bigVeeOn_tail_isBigO`, `bigVeeOn_tail_isBigOWith` | Faithful (uniform over `u > 0` and per-`u` explicit constant) |
| Sec. 2, Lemma 2.3(1)–(2) (kernel lower bounds) | `repairedIndexSet`, `le_bigVeeOn_repairedIndexSet`, `le_bigVee_of_kernelLowerBound` | (2) faithful; (1) repaired from `⌈w log a⌉` to `⌊w log a⌋` (`## Formalization Notes` §1) |
| Sec. 2: $\overline{\omega}(x)$, $\mathcal{B}^{\overline{\omega}}, \mathcal{UB}^{\overline{\omega}}, \mathcal{UB}_+^{\overline{\omega}}$, $\|\cdot\|_{\overline{\omega}}$ | `omegaBar`, `psiWeight`, `IsWeightedBounded`, `IsWeightedLogUC`, `IsWeightedLogUCNonneg`, `weightedNorm`, `WeightedLogUC` | Faithful (`NormedAddCommGroup` & `NormedSpace ℝ` on `WeightedLogUC`, witness `psiWeightMem`) |
| Sec. 2, Definition 2.4 ($\Omega(f,\delta)$) | `weightedLogModulus` | Faithful |
| Sec. 2, Lemma 2.5(1)–(5) (properties of $\Omega$) | `weightedLogModulus_mono`, `weightedLogModulus_le_three_mul_weightedNorm`, `weightedLogModulus_mul_le_linear`, `weightedLogModulus_mul_le`, `abs_sub_le_weightedLogModulus`, `tendsto_weightedLogModulus_nhdsGT_zero` | Faithful (plus tighter linear scaling bound) |
| Sec. 2: $MG_w^\chi$ and Lemma 2.6(1)–(4) | `maxProductOpOn`, `maxProductOp`, `maxProductOpOn_mono`, `maxProductOpOn_add_le`, `abs_sub_maxProductOpOn_le`, `maxProductOpOn_const_mul` (+ global counterparts) | Faithful on `(0, ∞)` consistent with `repairedIndexSet` |
| Sec. 3, Theorem 3.1 ($|MG_w^\chi(\Psi, x)|$) | `abs_maxProductOp_psiWeight_le`, `maxProductOp_psiWeight_le` | Faithful |
| Sec. 3, Theorem 3.2 (boundedness & norm of $MG_w^\chi$) | `maxProductOp_isWeightedBounded`, `weightedNorm_maxProductOp_le`, `sSup_weightedNorm_maxProductOp_le` | Repaired norm constant from `1 / η²` to sharp `1 / η` (`## Formalization Notes` §2) |
| Sec. 3, Theorem 3.3 (pointwise & weighted uniform convergence) | `abs_maxProductOp_sub_le`, `tendsto_maxProductOp`, `tendsto_maxProductOp_of_isBoundedOnIoi`, `tendsto_weightedNorm_maxProductOp_sub` | Faithful (pointwise claim generalized to nonnegative `IsWeightedBounded`) |
| Sec. 3, Theorem 3.4 (quantitative rate in $\Omega$) | `abs_maxProductOp_sub_le_weightedLogModulus`, `weightedNorm_maxProductOp_sub_le` | Repaired with `1 ≤ w` and discrete absolute moments `m₀ + m₅` (`## Formalization Notes` §3) |
| Sec. 3: $M_j(\chi, u)$, $(\chi_3)$, Mellin–Taylor expansion & remainder | `algebraicMoment`, `KernelAlgMomentConst`, `mellinTaylorPoly`, `mellinTaylorRemainder`, `exists_between_mellinTaylorRemainder_eq`, `abs_mellinTaylorRemainder_le` | Faithful via `MeasureTheory.eulerHomogOp` |
| Sec. 3, Theorem 3.5 (quantitative Voronovskaja theorem) | `voronovskaja_maxProductOp_le`, `voronovskaja_maxProductOp_sub_sum_le`, `tendsto_voronovskaja_maxProductOp` | Repaired keeping `mellinTaylorPoly` inside `maxProductOp`, plus valid one-sided `M_t` upper bound and asymptotic limit (`## Formalization Notes` §4) |

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`) via scoped `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms --module`.
