# Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of Bounded Variation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of S. Akansha, *"Exploring Chebyshev Polynomial
Approximations: Error Estimates for Functions of Bounded Variation"* (`arXiv:2404.18723v1`), proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero extra
axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies and minor typographical cross-references
identified in the compiled LaTeX source (`errestimates.tex`,
`arXiv:2404.18723v1`) during formalization in Lean 4, together with the amended statements and
mechanized counterexamples in `Papers.arxiv_2404_18723`.

---

### 1. Missing Continuity / Summability Hypotheses in Lemma 2.1 (`errestimates.tex:316–320`)

- **Source statement**: For any positive integer $n$ and any integer $0 \le k < 2n$,
  $$c_{k,n} - c_k = \sum_{j=1}^{\infty} (-1)^j \bigl(c_{2jn - k} + c_{2jn + k}\bigr),$$
  stated without regularity or summability hypotheses on $f$.
- **Note**: The quadrature-approximated coefficient $c_{k,n}$ depends on the pointwise
  values of $f$ at the $n$ Gauss–Chebyshev nodes, whereas the exact Chebyshev coefficient $c_k$
  is invariant under modifying $f$ on a null set. Moreover, for a general bounded-variation
  function with a jump at a quadrature node, the alternating series on the right-hand side can
  converge to a different limit than $c_{k,n} - c_k$ (or fail to converge).
- **Formalized counterexample**: `Papers.arxiv_2404_18723.exists_bv_counterexample_ident_chebyshevApproxAccur`
  (`Papers/arxiv-2404.18723/Preliminaries.lean`) constructs the right-continuous step function
  `Polynomial.Chebyshev.rightContSign` on $[-1, 1]$ with $n = 1$ and $k = 0$: $f$ has bounded
  variation on $[-1, 1]$, yet $c_{0,1} - c_0 = 2$ while
  $\sum_{j=1}^{\infty} (-1)^j (c_{2j} + c_{2j}) = 0$.
- **Formalization**: `Papers.arxiv_2404_18723.ident_chebyshevApproxAccur` requires
  `a ≤ b`, `ContinuousOn f (Set.Icc a b)` (continuity of $f$ on $[a, b]$), and summability of the
  aliased Chebyshev coefficient pairs; `ident_chebyshevApproxAccur_of_summable` discharges the
  aliased-pair summability hypothesis from $\sum_{m=0}^{\infty} |c_m| < \infty$ (while still
  assuming `ContinuousOn f (Set.Icc a b)`).

---

### 2. Missing Weight-Integrability, Continuity, and Summability Hypotheses in Lemma 2.2 (`errestimates.tex:322–326`)

- **Source statement**: For $0 \le d < 2n$ and *any* $f \in L^1[a, b]$,
  $$\|C_d[f] - C_{d,n}[f]\|_1 \le (b - a) \sum_{j=1}^{\infty} \sum_{i = 2jn - d}^{2jn + d} |c_i|.$$
- **Note**: An arbitrary $f \in L^1[a, b]$ need not be integrable against the Chebyshev
  weight $(x - a)^{-1/2}(b - x)^{-1/2}$ (so $c_i$ need not exist as a Lebesgue integral), and
  even for $f \in L^2_\omega[a, b] \cap L^1[a, b]$ of bounded variation, modifying $f$ at a
  quadrature node alters $C_{d,n}[f]$ without changing $C_d[f]$ or any $c_i$.
- **Formalized counterexample**: `Papers.arxiv_2404_18723.exists_l1_counterexample_estimate_chebyshevCoeff`
  (`Papers/arxiv-2404.18723/Preliminaries.lean`) shows that for `Polynomial.Chebyshev.rightContSign`
  on $[-1, 1]$ with $d = 0$ and $n = 1$, $\|C_0[f] - C_{0,1}[f]\|_1 = 2$ whereas the double sum
  on the right-hand side equals $0$.
- **Formalization**: `Papers.arxiv_2404_18723.integral_chebyshevPartialSum_sub_approx_le_interval`
  and `eLpNorm_chebyshevPartialSum_sub_approx_le_interval` assume `a ≤ b`,
  `ContinuousOn f (Set.Icc a b)` (continuity of $f$ on $[a, b]$), and summability of the aliased
  Chebyshev coefficient blocks (with
  `integral_chebyshevPartialSum_sub_approx_le_interval_of_summable` and
  `eLpNorm_chebyshevPartialSum_sub_approx_le_interval_of_summable` discharging block summability
  from $\sum_{m=0}^{\infty} |c_m| < \infty$, while still assuming `ContinuousOn f (Set.Icc a b)`).

---

### 3. Chebyshev $T$-Variation vs. Jordan Total Variation in Remark 3.1 (`errestimates.tex:408–410`)

- **Source statement**: Remark 3.1 states that when $f^{(k)}$ is absolutely continuous on $[a, b]$,
  $V_k = \|f^{(k)}\|_T = \int_0^\pi |(f^{(k)})'(\mathsf{G}(\cos\theta))|\,d\theta$ is *"precisely
  the total variation of $f^{(k)}$"*.
- **Note**: Under the substitution $x = \mathsf{G}(\cos\theta) = a + \frac{b-a}{2}(\cos\theta + 1)$,
  $dx = -\frac{b-a}{2}\sin\theta\,d\theta$, so the Jordan total variation of an absolutely
  continuous function $g$ on $[a, b]$ is
  $$\mathrm{Var}_{[a,b]}(g) = \int_a^b |g'(x)|\,dx = \frac{b - a}{2}\int_0^\pi |g'(\mathsf{G}(\cos\theta))|\sin\theta\,d\theta,$$
  which differs from $\mathcal{V}_T(a, b; g) = \int_0^\pi |g'(\mathsf{G}(\cos\theta))|\,d\theta$ by
  the Jacobian factor $\frac{b-a}{2}\sin\theta$. In general
  $\mathrm{Var}_{[a,b]}(g) \le \frac{b-a}{2}\mathcal{V}_T(a, b; g)$.
- **Formalized counterexample**: `Papers.arxiv_2404_18723.chebyshevTVar_id_neg_one_one_ne_eVariationOn`
  (`Papers/arxiv-2404.18723/ChebyshevTVar.lean`) proves that for $g(x) = x$ on $[-1, 1]$,
  $\mathcal{V}_T(-1, 1; \mathrm{id}) = \pi$ while $\mathrm{Var}_{[-1,1]}(\mathrm{id}) = 2 \ne \pi$.
- **Formalization**: `Papers.arxiv_2404_18723.chebyshevTVar` defines $\mathcal{V}_T(a, b; g)$
  distributional-variationally on $[a, b]$, `eVariationOn_Icc_le_chebyshevTVar` proves
  $\mathrm{Var}_{[a,b]}(g) \le \frac{b-a}{2}\mathcal{V}_T(a, b; g)$, and
  `chebyshevTVar_piecewise_jump_eq'` gives the exact evaluation formula for piecewise-FTC
  functions with jump discontinuities.

---

### 4. Boundary $0/0$ Cancellation at $j = p, i = 0$ in Lemma 3.1 (`errestimates.tex:413–418`)

- **Source statement**: Eq. (3.6) (`errestimates.tex:415`) writes
  $$c_j = \left(\frac{b-a}{4}\right)^p \sum_{i=0}^{p} \binom{p}{i} \frac{(-1)^i (j + 2i - p)}{(j + i)(j + i - 1)\cdots(j + i - p)} c^{(p)}_{j + 2i - p}$$
  for all $j \ge p$ and $1 \le p \le k$.
- **Note**: At the boundary index $j = p$ and $i = 0$, both the numerator factor
  $j + 2i - p = 0$ and the final denominator factor $j + i - p = 0$ vanish (giving $0/0$ in
  real arithmetic, as noted in line 471 for $j = k, i = 0$), whereas the $p$-fold integration-by-parts
  identity produces the well-defined boundary term $\frac{1}{p!} c_0^{(p)}$.
- **Formalization**: `Papers.arxiv_2404_18723.thm_c_jformula` (`Papers/arxiv-2404.18723/DecayBounds.lean`)
  evaluates the $i = 0$ summand at $j = p$ as $\frac{1}{p!} c_0^{(p)}$ and proves the unsplit
  product formula `thm_c_jformula_of_ge` for all $j \ge p + 1$.

---

### 5. Theorem Cross-Reference Typos in Section 5 (`errestimates.tex:622, 630, 634`)

- **Source statement**: In Example 5.1 ($g(t) = |t| / (t + 2)$ on $[-1, 1]$,
  $k = 1$), line 622 states *"we can compute $V_1$ in Theorems 4.1 and
  4.2 as $V_1 = 1 + \frac{2\pi}{\sqrt{3}}$"*, whereas $V_1 = 1 + 2\pi/\sqrt{3}$
  is the Chebyshev $T$-variation parameter for Majidian's bounds (Theorems 3.1
  and 4.1), while Theorems 3.2 and
  4.2 use the Jordan total variation $V_1^{\mathrm{Xiang}} = 25/9 \approx 2.7778$.
  Similarly, lines 630 and 634 cite Theorem 4.1 instead of Theorem
  3.1 when referring to the coefficient decay plot in Figure 1(a).
- **Formalization**: `Papers.arxiv_2404_18723.toReal_chebyshevTVar_exampleGDeriv` proves
  $\mathcal{V}_T(-1, 1; g') = 1 + 2\pi/\sqrt{3}$, `toReal_eVariationOn_exampleGDeriv` proves
  $\mathrm{Var}_{[-1,1]}(g') = 25/9$, and `exampleG_xiangDecayBound_lt_majidianDecayBound` and
  `exampleG_xiangErrBound_lt_majidianErrBound` establish strict sharpness for both the decay bounds
  (Theorem 3.2 vs. Theorem 3.1) and the $L^1$ error
  estimates (Theorem 4.2 vs. Theorem 4.1).

---

### 6. Explicit Regularity, FTC, and Integrability Hypotheses in Theorems 3.1–4.2 and Lemma 3.1

- **Theorems 3.1 and 4.1 (`thm_coeffbound_general`, `thm_coeffbound`, `thm_coeffbound_of_continuousOn`, `thm_errestimate`, `thm_errestimate_eLpNorm`)**:
  - Absolute continuity of $f^{(0)}, \dots, f^{(k-1)}$ on $[a, b]$ is formalized via the
    fundamental theorem of calculus `hftc` (`∀ r < k, ∀ x ∈ Set.Icc a b, derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t`),
    paired with interval integrability `hint_ab` (`∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b`)
    and trigonometric integrability `hint` (`∀ r < k, IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi`)
    required for the integration-by-parts recurrence `intervalChebyshevCoeff_eq_sub_of_ftc`.
  - Bounded variation of $f^{(k)}$ on $[a, b]$ (commented out in `errestimates.tex:341`) is
    explicitly assumed via `hbv : BoundedVariationOn (derivIter k) (Set.Icc a b)` along with
    `hvt : chebyshevTVar a b (derivIter k) ≠ ⊤`.
  - To relate the Jordan variation on $[a, b]$ to the distributional Chebyshev $T$-variation
    `chebyshevTVar` without changing $L^1$ equivalence classes, `thm_coeffbound` and
    `thm_errestimate` assume endpoint continuity (`hca : ContinuousWithinAt (derivIter k) (Set.Icc a b) a`,
    `hcb : ContinuousWithinAt (derivIter k) (Set.Icc a b) b`) and interior right-continuity
    (`hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt (derivIter k) (Set.Ici x) x`);
    `thm_coeffbound_of_continuousOn` discharges `hca`, `hcb`, and `hrc` from
    `ContinuousOn (derivIter k) (Set.Icc a b)`.
- **Lemma 3.1 and Theorems 3.2 and 4.2 (`thm_c_jformula_of_ge`, `thm_c_jformula`, `thm_decayc_jinV_k`, `thm_errestxiang18`, `thm_errestxiang18_eLpNorm`)**:
  - The paper's proof of Lemma 3.1 and Theorem 3.2 implicitly applies $p$-fold integration by
    parts to $c_j^{(0)}, \dots, c_j^{(p-1)}$. The Lean statements make these implicit absolute
    continuity and integrability hypotheses explicit via `hftc`, `hint_ab`, and `hint` (together
    with `hbv : BoundedVariationOn (derivIter k) (Set.Icc a b)` in Theorems 3.2 and 4.2).

## Source & Attribution

- **Title**: *Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of Bounded Variation*
- **Author(s)**: S Akansha
- **Copyright**: Copyright © 2024 S Akansha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18723 (`arXiv:2404.18723v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All formalizable compiled mathematical definitions, lemmas, propositions, theorems, remarks, and
numerical comparison examples in `errestimates.tex` (`arXiv:2404.18723v1`)
are formalized in `namespace Papers.arxiv_2404_18723` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Reusable library foundations (`PaperLib/NumericalAnalysis/Approximation/ChebyshevQuadrature/`)**:
  - `Basic.lean`: Affine rescaling $\mathsf{G} : [-1, 1] \to [a, b]$ and $\mathsf{G}^{-1}$, exact
    Chebyshev coefficients `intervalChebyshevCoeff`, Gauss–Chebyshev quadrature nodes
    `gaussChebyshevNode`, quadrature-approximated Chebyshev coefficients
    `intervalGaussChebyshevCoeff`, and truncated Chebyshev partial sums `chebyshevPartialSum` and
    `chebyshevApproxPartialSum`.
  - `Aliasing.lean`: Discrete Chebyshev orthogonality at Gauss–Chebyshev nodes, the Fox–Parker
    aliasing identity `intervalGaussChebyshevCoeff_sub_eq_tsum`, unweighted $L^1([a, b])$ partial-sum
    aliasing error estimates, and the right-continuous step function `rightContSign` used for
    sharpness counterexamples.
- **Paper formalization (`Papers/arxiv-2404.18723/`)**:
  - `Preliminaries.lean`: Section 2 ($\arccos$ formula, Chebyshev orthogonality and norms,
    Gauss–Chebyshev quadrature exactness, $1$-indexed quadrature points $t_l$, interval aliasing
    lemmas, and bounded-variation/$L^1$ counterexamples to unguarded infinite-sum statements).
  - `ChebyshevTVar.lean`: Section 3 Eq. (3.2) & Remark 3.1 (distributional Chebyshev $T$-variation
    $\mathcal{V}_T(a, b; g)$, piecewise jump evaluation formula, and separation from Jordan total
    variation).
  - `DecayBounds.lean`: Section 3 Theorem 3.1 (`thm_coeffbound`), Lemma 3.1 (`thm_c_jformula`),
    and Theorem 3.2 (`thm_decayc_jinV_k`).
  - `ErrorEstimates.lean`: Section 4 Theorem 4.1 (`thm_errestimate`), Remark 4.1
    (`remark_ub_behavior_*`), and Theorem 4.2 (`thm_errestxiang18`).
  - `NumericalComparison.lean`: Section 5 Example 5.1 & Figure 1 ($g(t) = |t| / (t + 2)$ on $[-1, 1]$
    with $k = 1$, exact evaluation $V_1^{\mathrm{Maj}} = 1 + 2\pi/\sqrt{3}$ and
    $V_1^{\mathrm{Xiang}} = 25/9$, and unconditional strict sharpness of Xiang's decay and $L^1$
    error bounds).

See `## Formalization Notes` for detailed notes, explicit regularity/integrability hypotheses, and
mechanized counterexamples for statement discrepancies in `arXiv:2404.18723v1`.

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Eqs. (2.1)–(2.4) (`errestimates.tex:227–256`) | `eval_T_eq_cos_mul_arccos`, `integral_inv_sqrt_mul_eval_T_mul_eval_T`, `integral_eval_T_sq_measureT`, `sqrt_integral_eval_T_sq_measureT`, `hasSum_chebyshevSeries_Icc`, `chebyshevCosCoeff_eq_intervalIntegral_inv_sqrt`, `chebyshevCosCoeff_zero_div_two_eq_div_norm_sq`, `chebyshevCosCoeff_eq_div_norm_sq_of_ne_zero` | `t ∈ [-1, 1]` (`-1 ≤ t ∧ t ≤ 1`), `p q : ℕ`, and for series expansion `f : ℝ → ℝ` with `Summable` Chebyshev coefficients and pointwise convergence on `[-1, 1]`. | Matches $T_j(t) = \cos(j \arccos t)$, three-case weighted orthogonality ($\pi$, $\pi/2$, $0$), $\Vert T_j \Vert_\omega$, series representation $\frac{c_0}{2} + \sum_{j=1}^\infty c_j T_j(t)$, and integral coefficient formulas. | `Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.measureT`, `Polynomial.Chebyshev.chebyshevCosCoeff`, `Real.arccos`. | Canonical Mathlib/PaperLib Chebyshev carriers; non-vacuous on explicit low-degree Chebyshev polynomials; proved under standard Lean axioms. | FAITHFUL |
| Eqs. (2.5)–(2.7) (`errestimates.tex:273–284`) | `chebyshevQuadPoint`, `sum_Icc_chebyshevQuadPoint_eq_sum_gaussChebyshevNode`, `eval_T_chebyshevQuadPoint_eq_zero`, `integral_inv_sqrt_mul_eval_eq_sum_chebyshevQuadPoint`, `gaussChebyshevApproxCoeff_eq_sum_chebyshevQuadPoint` | `n : ℕ` with `1 ≤ n`, `l ∈ Finset.Icc 1 n`, and for quadrature exactness a polynomial `P : ℝ[X]` of degree `≤ 2 * n - 1`. | Matches $t_l = \cos\bigl(\frac{(2l-1)\pi}{2n}\bigr)$ ($1 \le l \le n$), $T_n(t_l) = 0$, exactness of $\frac{\pi}{n}\sum_{l=1}^n P(t_l)$ for $\deg P \le 2n - 1$, and $c_{k,n} = \frac{2}{n}\sum_{l=1}^n f(t_l) T_k(t_l)$. | `Polynomial.Chebyshev.gaussChebyshevNode`, `Polynomial.Chebyshev.gaussChebyshevApproxCoeff`, `Polynomial.Chebyshev.T`. | Exact $1$-to-$0$ index bridge; verified on $n \ge 1$ and polynomial test functions; standard Lean axioms only. | FAITHFUL |
| Subsection 2.2 Eqs. (2.8)–(2.10) (`errestimates.tex:287–308`) | `invOn_affineInv_affineMap_Icc`, `bijOn_affineMap_Icc`, `intervalChebyshevCoeff_eq_intervalIntegral_div_sqrt`, `intervalIntegral_div_sqrt_eq_integral_cos`, `intervalGaussChebyshevCoeff_eq_sum_chebyshevQuadPoint` | `a b : ℝ` with `a < b`, `j : ℕ`, `1 ≤ n`, and `Integrable` on `(0, π)` for the trigonometric coefficient integral. | Matches bijection $\mathsf{G} : [-1, 1] \to [a, b]$ with inverse $\mathsf{G}^{-1}$, $c_j = \frac{2}{\pi}\int_0^\pi f(\mathsf{G}(\cos\theta))\cos(j\theta)\,d\theta$, and $1$-indexed $c_{k,n}$ on $[a, b]$. | `Polynomial.Chebyshev.affineMap`, `Polynomial.Chebyshev.affineInv`, `Polynomial.Chebyshev.intervalChebyshevCoeff`, `Polynomial.Chebyshev.intervalGaussChebyshevCoeff`, `Polynomial.Chebyshev.chebyshevPartialSum`, `Polynomial.Chebyshev.chebyshevApproxPartialSum`. | Canonical interval carriers on arbitrary `a < b`; non-vacuous on affine and rational test functions; standard Lean axioms only. | FAITHFUL |
| Lemma 2.1 (`errestimates.tex:316–320`) | `hasSum_ident_chebyshevApproxAccur`, `ident_chebyshevApproxAccur`, `ident_chebyshevApproxAccur_of_summable`, `exists_bv_counterexample_ident_chebyshevApproxAccur` | `a ≤ b`, `1 ≤ n`, `k < 2 * n`, `ContinuousOn f (Set.Icc a b)` (continuity of `f` on `[a, b]`), and `Summable` of the odd/even aliased Chebyshev coefficient pairs (discharged automatically from `Summable (fun j ↦ \|intervalChebyshevCoeff a b f j\|)`). | Proves $c_{k,n} - c_k = \sum_{j=1}^\infty (-1)^j (c_{2jn - k} + c_{2jn + k})$ under continuity on `[a, b]` and summability, and disproves the unguarded statement via `rightContSign` ($n = 1, k = 0$). | `Polynomial.Chebyshev.intervalGaussChebyshevCoeff`, `Polynomial.Chebyshev.intervalChebyshevCoeff`, `Polynomial.Chebyshev.rightContSign`. | Explicit continuity/summability repair documented in `## Formalization Notes` §1 with compiling BV counterexample; standard Lean axioms only. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Lemma 2.2 (`errestimates.tex:322–326`) | `eLpNorm_chebyshevPartialSum_sub_approx_le_interval`, `integral_chebyshevPartialSum_sub_approx_le_interval`, `eLpNorm_chebyshevPartialSum_sub_approx_le_interval_of_summable`, `integral_chebyshevPartialSum_sub_approx_le_interval_of_summable`, `exists_l1_counterexample_estimate_chebyshevCoeff` | `a ≤ b`, `1 ≤ n`, `d < 2 * n`, `ContinuousOn f (Set.Icc a b)` (continuity of `f` on `[a, b]`), and summability of the aliased coefficient blocks (discharged from `Summable (fun j ↦ \|intervalChebyshevCoeff a b f j\|)`). | Proves $\Vert C_d[f] - C_{d,n}[f] \Vert_{L^1([a,b])} \le (b - a) \sum_{j=1}^\infty \sum_{i = 2jn - d}^{2jn + d} \lvert c_i \rvert$ (both `ENNReal` `eLpNorm` and real integral forms), and disproves the unguarded $L^1$ statement via `rightContSign`. | `MeasureTheory.eLpNorm`, `Polynomial.Chebyshev.chebyshevPartialSum`, `Polynomial.Chebyshev.chebyshevApproxPartialSum`, `Polynomial.Chebyshev.rightContSign`. | Explicit regularity/summability repair documented in `## Formalization Notes` §2 with compiling $L^1$/BV counterexample; standard Lean axioms only. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Section 3 Chebyshev $T$-variation & Remark 3.1 (`errestimates.tex:343–345, 408–410`) | `chebyshevClassicalTVar`, `chebyshevTVar`, `chebyshevTVar_of_boundedVariationOn`, `eVariationOn_Icc_le_chebyshevTVar`, `chebyshevTVar_eq_ofReal_integral_abs_deriv`, `chebyshevTVar_piecewise_jump_eq'`, `chebyshevTVar_id_neg_one_one_ne_eVariationOn` | `a < b`, `g : ℝ → ℝ` (with `BoundedVariationOn g (Set.Icc a b)` for finiteness and piecewise FTC hypotheses for jump evaluation). | Formalizes distributional Chebyshev $T$-variation $\mathcal{V}_T(a, b; g)$, proves $\mathrm{Var}_{[a,b]}(g) \le \frac{b-a}{2}\mathcal{V}_T(a, b; g)$, evaluates jump contributions exactly, and disproves Remark 3.1's equality claim on `g(x) = x` over `[-1, 1]` ($\pi \ne 2$). | `eVariationOn`, `BoundedVariationOn`, `Polynomial.Chebyshev.affineMap`. | Distributional $T$-variation matches Eq. (3.2) and jump-discontinuity Remark 3.1; separation counterexample documented in `## Formalization Notes` §3; standard Lean axioms only. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Theorem 3.1 (`errestimates.tex:339–359`) | `majidianEvenProd`, `majidianOddProd`, `majidianDecayBound`, `thm_coeffbound_general`, `thm_coeffbound`, `thm_coeffbound_of_continuousOn` | `a < b`, `k : ℕ`, derivative tower `f^{(0)}, …, f^{(k)}` with `f^{(0)}, …, f^{(k-1)}` satisfying FTC (`hftc`, `hint_ab`) and trigonometric integrability (`hint`), `BoundedVariationOn f^{(k)} (Set.Icc a b)` (`hbv`), endpoint/right continuity (`hca`, `hcb`, `hrc`), `V_k = (chebyshevTVar a b f^{(k)}).toReal`, and `k + 1 ≤ j`. | Matches $\lvert c_j \rvert \le \left(\frac{b-a}{2}\right)^{k+1} \frac{2 V_k}{\pi \prod_{i=-s}^s (j + 2i)}$ for $k = 2s$ and $\left(\frac{b-a}{2}\right)^{k+1} \frac{2 V_k}{\pi \prod_{i=-s}^{s+1} (j + 2i - 1)}$ for $k = 2s + 1$, proved via the inductive bound `thm_coeffbound_general`. | `chebyshevTVar`, `Polynomial.Chebyshev.intervalChebyshevCoeff`, `majidianDecayBound`. | Direct inductive proof matching Eq. (3.5) and allowing piecewise-smooth `f^{(k)}` with jumps; instantiated on `g(t) = \lvert t \rvert / (t + 2)` in Section 5; standard Lean axioms only. | FAITHFUL |
| Lemma 3.1 (`errestimates.tex:413–418`) | `fallingProd`, `thm_c_jformula_of_ge`, `thm_c_jformula` | `a < b`, `1 ≤ p`, `p ≤ j`, derivative tower `f^{(0)}, …, f^{(p)}` with `f^{(0)}, …, f^{(p-1)}` satisfying FTC (`hftc`, `hint_ab`) and trigonometric integrability (`hint`) on `(0, π)`. | Proves the $p$-fold integration-by-parts identity for $c_j$ in terms of $c^{(p)}_{j + 2i - p}$, with the exact product formula for all $j \ge p + 1$ (`thm_c_jformula_of_ge`) and desingularized $i = 0$ boundary term $\frac{1}{p!} c_0^{(p)}$ at $j = p$ (`thm_c_jformula`). | `fallingProd`, `Polynomial.Chebyshev.intervalChebyshevCoeff`. | Desingularizes the $0/0$ boundary term at $j = p, i = 0$ documented in `## Formalization Notes` §4; proved by induction on $p$ under standard Lean axioms. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Theorem 3.2 (`errestimates.tex:425–432`) | `xiangDecayBound`, `thm_decayc_jinV_k` | `a < b`, `k : ℕ`, derivative tower `f^{(0)}, …, f^{(k)}` with `f^{(0)}, …, f^{(k-1)}` satisfying FTC (`hftc`, `hint_ab`) and trigonometric integrability (`hint`), `BoundedVariationOn f^{(k)} (Set.Icc a b)` (`hbv`), `V_k = (eVariationOn f^{(k)} (Set.Icc a b)).toReal`, and `k + 1 ≤ j`. | Matches $\lvert c_j^{(k)} \rvert \le \frac{2 V_k}{j \pi}$ ($j \ge 1$) and $\lvert c_j \rvert \le \frac{2 V_k}{\pi} \left(\frac{b-a}{4}\right)^k \sum_{i=0}^k \binom{k}{i} \frac{1}{(j+i)\cdots(j+i-k)}$ ($j \ge k + 1$). | `eVariationOn`, `BoundedVariationOn`, `xiangDecayBound`, `fallingProd`. | Uses Jordan variation `eVariationOn` on `[a, b]` and `thm_c_jformula_of_ge`; instantiated on `g(t) = \lvert t \rvert / (t + 2)` in Section 5; standard Lean axioms only. | FAITHFUL |
| Theorem 4.1 (`errestimates.tex:486–517`) | `majidianPiDenom`, `majidianPiProd`, `majidianErrBound`, `thm_errestimate`, `thm_errestimate_eLpNorm` | `a < b`, `1 ≤ k`, `k + 1 ≤ n`, `k ≤ d`, `d ≤ 2 * n - k - 1`, hypotheses of Theorem 3.1 (`hftc`, `hint_ab`, `hint`, `hbv`, `hca`, `hcb`, `hrc`, `hvt`) with `V_k = (chebyshevTVar a b f^{(k)}).toReal`. | Matches $\Vert f - \mathsf{C}_{d,n}[f] \Vert_{L^1([a,b])} \le \mathbb{T}_{d,n}^{\mathrm{Maj}}$ across both regimes $d = n - l$ ($1 \le l \le n - k$) and $d = n + l$ ($0 \le l \le n - k - 1$) and both parities $k = 2s$ and $k = 2s + 1$. | `majidianErrBound`, `majidianPiProd`, `chebyshevTVar`, `Polynomial.Chebyshev.chebyshevApproxPartialSum`, `MeasureTheory.eLpNorm`. | Exact four-branch product formula $\Pi_{\alpha,\beta}(\eta)$; proved via aliasing decomposition and telescoping sums; instantiated on `g(t) = \lvert t \rvert / (t + 2)` in Section 5; standard Lean axioms only. | FAITHFUL |
| Remark 4.1 (`errestimates.tex:547–550`) | `remark_ub_behavior_symmetry`, `remark_ub_behavior_anti_lt`, `remark_ub_behavior_mono_ge` | `a < b`, `0 ≤ V_k`, `1 ≤ k`, `k + 1 ≤ n`, and `k ≤ d ≤ 2 * n - k - 1` (with `0 ≤ l ≤ n - k - 1` for symmetry). | Proves $\mathbb{T}_{n - l - 1, n}^{\mathrm{Maj}} = \frac{2}{3}\mathbb{T}_{n + l, n}^{\mathrm{Maj}}$, antitonicity of $d \mapsto \mathbb{T}_{d,n}^{\mathrm{Maj}}$ on $[k, n]$, and monotonicity on $[n, 2n - k - 1]$. | `majidianErrBound`, `majidianPiProd`. | Exact identity and monotonicity on the valid domain of Theorem 4.1; proved under standard Lean axioms. | FAITHFUL |
| Theorem 4.2 (`errestimates.tex:554–570`) | `xiangErrBound`, `thm_errestxiang18`, `thm_errestxiang18_eLpNorm` | `a < b`, `1 ≤ k`, `k ≤ n`, `k ≤ d`, `d ≤ 2 * n - k - 1`, hypotheses of Theorem 3.2 (`hftc`, `hint_ab`, `hint`, `hbv`) with `V_k = (eVariationOn f^{(k)} (Set.Icc a b)).toReal`. | Matches $\Vert f - \mathsf{C}_{d,n}[f] \Vert_{L^1([a,b])} \le \mathbb{T}_{d,n}^{\mathrm{Xiang}}$ for both $d = n - l$ ($1 \le l \le n - k$) and $d = n + l$ ($0 \le l \le n - k - 1$). | `xiangErrBound`, `fallingProd`, `eVariationOn`, `Polynomial.Chebyshev.chebyshevApproxPartialSum`, `MeasureTheory.eLpNorm`. | Exact binomial-falling-product formula; proved via telescoping partial fractions and aliasing bounds; instantiated on `g(t) = \lvert t \rvert / (t + 2)` in Section 5; standard Lean axioms only. | FAITHFUL |
| Example 5.1 & Figure 1 (`errestimates.tex:608–635`) | `exampleG`, `exampleGDeriv`, `exampleGSecondDeriv`, `exampleGDerivIter`, `toReal_chebyshevTVar_exampleGDeriv`, `toReal_eVariationOn_exampleGDeriv`, `exampleG_abs_intervalChebyshevCoeff_le_xiang`, `exampleG_abs_intervalChebyshevCoeff_le_majidian`, `exampleG_l1_error_le_xiang`, `exampleG_eLpNorm_error_le_xiang`, `exampleG_l1_error_le_majidian`, `exampleG_eLpNorm_error_le_majidian`, `exampleG_xiangDecayBound_lt_majidianDecayBound`, `exampleG_xiangErrBound_lt_majidianErrBound`, `exampleG_fig1b_xiangErrBound_lt_majidianErrBound` | $g(t) = \lvert t \rvert / (t + 2)$ on $[-1, 1]$ ($k = 1$), $j \ge 2$ for Figure 1(a) decay comparison, and $1 \le d \le 2n - 2$ (including $n = 200, d = 200 - 2^i, 1 \le i \le 7$) for Figure 1(b) $L^1$ error comparison. | Proves $V_1^{\mathrm{Maj}} = 1 + 2\pi/\sqrt{3}$, $V_1^{\mathrm{Xiang}} = 25/9$, instantiates Theorems 3.1, 3.2, 4.1, and 4.2 directly on $g$, and proves strict inequality $\mathbb{B}_j^{\mathrm{Xiang}} < \mathbb{B}_j^{\mathrm{Maj}}$ ($\forall j \ge 2$) and $\mathbb{T}_{d,n}^{\mathrm{Xiang}} < \mathbb{T}_{d,n}^{\mathrm{Maj}}$ ($\forall 1 \le d \le 2n - 2$). | `exampleG`, `chebyshevTVar`, `eVariationOn`, `xiangDecayBound`, `majidianDecayBound`, `xiangErrBound`, `majidianErrBound`. | Corrects cross-reference typos in line 622/630/634 (`## Formalization Notes` §5) and proves strict sharpness across the full parameter domain; standard Lean axioms only. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
