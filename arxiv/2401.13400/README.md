# Lean 4 Formalization of `arXiv:2401.13400v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Asier Estevan, Juan-José Minãna, and Oscar Valero, *"On fixed point
theory in partially ordered sets and an application to asymptotic complexity of algorithms"*,
`arXiv:2401.13400v1` (`cs.IT`, 2024; published in *Revista de la Real Academia de Ciencias Exactas,
Físicas y Naturales. Serie A. Matemáticas*, DOI `10.1007/s13398-019-00691-8`).

## Formalization Notes

The notes below record five mathematical discrepancies identified while formalizing Asier Estevan,
Juan-José Minãna, and Oscar Valero, *"On fixed point theory in partially ordered sets and an
application to asymptotic complexity of algorithms"*, `arXiv:2401.13400v1` (DOI:
`10.1007/s13398-019-00691-8`, `main.tex`). Each item cites the
exact location in `arXiv:2401.13400v1`, states a formal Lean counterexample on genuine carriers
satisfying the paper's standing assumptions, and records the repaired formalization.

---

### 1. Example 2.4: Continuity of $f(x) = x / 2$ on $([0, 1], \preceq_1)$

- **Location (`arXiv:2401.13400v1`)**: Section 2 (*The fixed point theorems*), Example 2.4,
  `main.tex`, lines 288–295.
- **Source statement**: On $[0, 1]$ equipped with the partial order
  $x \preceq_1 y \iff x = y \text{ or } y = 1$, the paper defines $f : [0, 1] \to [0, 1]$ by
  $f(x) = x / 2$ and states that $f$ is sequentially $\preceq_1$-continuous while failing to be
  orbitally $\preceq_1$-continuous at $1$.
- **Note**:
  1. The map $f(x) = x / 2$ is neither monotone nor sequentially $\preceq_1$-continuous on
     $([0, 1], \preceq_1)$: we have $0 \preceq_1 1$, whereas
     $f(0) = 0 \ne \frac{1}{2} = f(1)$ and $\frac{1}{2} \ne 1$, so $f(0) \not\preceq_1 f(1)$.
     Likewise, the increasing sequence $x_0 = 0$, $x_{n+1} = 1$ has supremum $1$ in
     $([0, 1], \preceq_1)$, while $(f(x_n))_{n \in \mathbb{N}}$ takes values
     $0, \frac{1}{2}, \frac{1}{2}, \dots$, whose supremum in $([0, 1], \preceq_1)$ is $1$
     (since $0 \preceq_1 y$ and $\frac{1}{2} \preceq_1 y$ hold simultaneously only when $y = 1$),
     which differs from $f(1) = \frac{1}{2}$.
  2. Furthermore, on $([0, 1], \preceq_1)$, $1$ is the top element, so every sequentially
     $\preceq_1$-continuous map $h : [0, 1] \to [0, 1]$ is automatically orbitally
     $\preceq_1$-continuous at $1$ (either $h(1) = 1$, or $h$ is constant by monotonicity since
     $y \preceq_1 1 \implies h(y) \preceq_1 h(1)$).
- **Formal counterexamples and repair (`Papers/arxiv_2401_13400/FixedPoint.lean`)**:
  - `Papers.arxiv_2401_13400.erratum_noocHalfMap_not_monotone`:
    proves `¬ Monotone noocHalfMap` on `NoocCarrier`.
  - `Papers.arxiv_2401_13400.erratum_noocHalfMap_not_seqOrderContinuous`:
    proves `¬ Order.IsSeqOrderContinuous noocHalfMap`.
  - `Papers.arxiv_2401_13400.erratum_nooc_no_seqOrderContinuous_not_orbitallyContinuous_at_one`:
    proves that every `Order.IsSeqOrderContinuous` self-map on `NoocCarrier` satisfies
    `IsOrbitallyOrderContinuousAt · noocOne`.
  - **Formalization**: On the same poset `NoocCarrier`, the map `noocRepairedMap` defined by
    $g(x) = \frac{1}{2}$ for $x < 1$ and $g(1) = 1$ is sequentially $\preceq_1$-continuous
    (`Papers.arxiv_2401_13400.noocRepairedMap_seqOrderContinuous`) while failing orbital
    $\preceq_1$-continuity at $0$
    (`Papers.arxiv_2401_13400.noocRepairedMap_not_orbitallyContinuous_at_zero`), preserving
    the intended separating example for the remark at line 297.

---

### 2. Complexity Space Defining Summability Condition

- **Location (`arXiv:2401.13400v1`)**: Section 3 (*The application*),
  `main.tex`, lines 686–692 and line 712.
- **Source statement**: The complexity space is written as
  $$\mathcal{C} = \left\{ f : \mathbb{N} \to \mathbb{R}^+ : \sum_{n=1}^{\infty} 2^{-n} f(n) < \infty \right\}$$
  (omitting the reciprocal $f(n)^{-1}$ from Schellekens' definition), and the text states at line 692
  that this condition holds for all functions $f_B$ satisfying $f_B(n) \le 2^n$ for all
  $n \in \mathbb{N}$.
- **Note**:
  1. Under the literal condition $\sum_{n=1}^{\infty} 2^{-n} f(n) < \infty$ without the
     reciprocal, the boundary function $f_B(n) = 2^n$ gives
     $\sum_{n=1}^{\infty} 2^{-n} \cdot 2^n = \sum_{n=1}^{\infty} 1 = \infty$.
  2. Under the same literal condition without the reciprocal, for any integer $b > 1$, the
     divide-and-conquer subspace $\mathcal{C}_{b, c}$ requiring $f(n) = \infty$ for all
     $n \in \mathbb{N} \setminus \{b^k : k \in \mathbb{N}\}$ with $n > 1$ (line 712) is empty,
     because $2^{-(b+1)} \cdot \infty = \infty$ at $n = b + 1 \notin \{b^k : k \ge 1\}$.
  3. Moreover, $f(n) = 1$ and $g(n) = 2^{-n}$ both satisfy
     $\sum_{n=1}^{\infty} 2^{-n} f(n) < \infty$ and $\sum_{n=1}^{\infty} 2^{-n} g(n) < \infty$,
     yet the complexity quasi-metric series
     $\sum_{n=1}^{\infty} 2^{-n} \max\bigl(g(n)^{-1} - f(n)^{-1}, 0\bigr) = \sum_{n=1}^{\infty} (1 - 2^{-n})$
     diverges.
- **Formal counterexamples and repair (`Papers/arxiv_2401_13400/ComplexityMethod.lean`)**:
  - `Papers.arxiv_2401_13400.erratum_literalComplexity_two_pow_not_summable`:
    proves `¬ Summable (fun n : ℕ+ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ) * (2 : ℝ) ^ (n : ℕ))`.
  - `Papers.arxiv_2401_13400.erratum_literalComplexity_dcSubspace_empty`:
    proves that for any `b : ℕ+` with `1 < b` and any `f : ℕ+ → ℝ≥0∞` taking `⊤` outside
    `{b ^ k | k : ℕ+}`, `(∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * f n) = ⊤`.
  - `Papers.arxiv_2401_13400.erratum_literalComplexity_dist_unbounded`:
    proves that $f(n) = 1$ and $g(n) = 2^{-n}$ satisfy $\sum_{n=1}^{\infty} 2^{-n} f(n) < \infty$
    and $\sum_{n=1}^{\infty} 2^{-n} g(n) < \infty$ while the quasi-metric series diverges.
  - **Formalization**: Formalizing `Metric.ComplexitySpace`
    (`PaperLib/Topology/QuasiMetric/ComplexitySpace.lean`) with Schellekens' intended reciprocal
    summability condition $\sum_{n=1}^{\infty} 2^{-n} f(n)^{-1} < \infty$ restores nonemptiness
    of $\mathcal{C}_{b, c}$, membership of $f_B(n) = 2^n$, and finiteness of $d_{\mathcal{C}}$
    across all Section 3 theorems.

---

### 3. Mergesort Global Logarithmic Upper Bound (Line 702)

- **Location (`arXiv:2401.13400v1`)**: Section 3 (*The application*),
  `main.tex`, line 702.
- **Source statement**: The text writes $f_M \in \mathcal{O}(f_{\log}) \cap \Omega(f_{\log})$
  where $f_M \in \mathcal{C}_{2, c}$ represents the running time of Mergesort and
  $f_{\log} \in \mathcal{C}$ is defined by $f_{\log}(1) = c$ ($c \in \mathbb{R}^+$) and
  $f_{\log}(n) = n \log_2(n)$ for all $n \in \mathbb{N}$ with $n > 1$.
- **Note**: Because $f_{T_M} \in \mathcal{C}_{2, c}$ takes value $\infty$ on
  every $n > 1$ that is not a power of $2$, while $f_{\log}(n) = n \log_2(n) < \infty$ for all
  $n > 1$, the lower bound $f_{T_M} \in \Omega(f_{\log})$ holds, whereas the upper bound
  $f_{T_M} \in \mathcal{O}(f_{\log})$ fails for every $c > 0$: for any $C > 0$ and $n_0 \in \mathbb{N}^+$,
  at $n = 2^{n_0} + 1 \notin \{1\} \cup \mathbb{N}_2$ one has $f_{T_M}(n) = \infty$ while
  $C f_{\log}(n) < \infty$.
- **Formal counterexamples and repair (`Papers/arxiv_2401_13400/DivideAndConquer.lean`)**:
  - `Papers.arxiv_2401_13400.erratum_mergesortExact_not_isBigO_globalLog2`:
    proves `¬ Metric.ComplexitySpace.IsBigO (mergesortExact c hc : Metric.ComplexitySpace) (mergesortGlobalLog2 c hc)`
    for every `c > 0`.
  - **Formalization**: Comparing $f_{T_M}$ against the $\mathcal{C}_{2, c}$-restricted logarithmic
    function `mergesortLog2` ($c$ at $1$, $n \log_2 n$ on $\mathbb{N}_2$, $\infty$ otherwise)
    yields both $f_{T_M} \in \Omega(f_{\log, 2, c}) \cap \mathcal{O}(f_{\log, 2, c})$ and
    $f_{T_M} \in \Omega(f_{\log})$ (`Papers.arxiv_2401_13400.mergesortExact_asymptotics`).

---

### 4. Mergesort Candidate Formula (Equation (5))

- **Location (`arXiv:2401.13400v1`)**: Section 3 (*The application*), Equation (5)
  and surrounding text, `main.tex`, lines 751–761.
- **Source statement**: For the Mergesort recurrence $T_M(1) = c$,
  $T_M(n) = 2 T_M(n / 2) + n / 2$ ($n \in \mathbb{N}_2$, $c \in \mathbb{R}^+$), the text states
  that for $g_1, g_2 \in \mathcal{C}_{2, c}$, one has
  $g_1 \preceq_{d_{\mathcal{C}}} \Phi_{T_M}(g_1)$ and
  $\Phi_{T_M}(g_2) \preceq_{d_{\mathcal{C}}} g_2$ if and only if $g_1 = g_2 = g$, where $g$ is
  defined in Equation (5) by
  $$g(n) = \begin{cases} c & \text{if } n = 1, \\ \frac{1}{2} n \log_2(n) & \text{if } n \in \mathbb{N}_2, \\ \infty & \text{otherwise.} \end{cases}$$
- **Note**:
  1. For every $c > 0$, the function $g$ in Equation (5) satisfies
     $g \preceq_{d_{\mathcal{C}}} \Phi_{T_M}(g)$ (`mergesortCandidate_prefixed`), because
     $g(2) = 1 \le 2c + 1 = \Phi_{T_M}(g)(2)$ and
     $g(2^k) = k 2^{k-1} = 2 g(2^{k-1}) + 2^{k-1} = \Phi_{T_M}(g)(2^k)$ for all $k \ge 2$.
  2. However, for every $c > 0$, $g$ fails $\Phi_{T_M}(g) \preceq_{d_{\mathcal{C}}} g$, because at
     $n = 2$ one has $\Phi_{T_M}(g)(2) = 2c + 1 > 1 = g(2)$. Consequently, $g$ is not a fixed
     point of $\Phi_{T_M}$.
  3. Moreover, the biconditional at lines 751–761 fails in both directions: taking $g_1 = g_2 = g$
     makes the right-hand side true while the left-hand side is false, and taking
     $(g_1, g_2) = (g, \top_{\mathcal{C}_{2, c}})$ (where $\top_{\mathcal{C}_{2, c}}(1) = c$ and
     $\top_{\mathcal{C}_{2, c}}(n) = \infty$ for $n > 1$) makes the left-hand side true with
     $g_1 \ne g_2$.
- **Formal counterexamples and repair (`Papers/arxiv_2401_13400/DivideAndConquer.lean`)**:
  - `Papers.arxiv_2401_13400.mergesortCandidate_prefixed`:
    proves `mergesortCandidate c hc ≤ mergesortOp c hc (mergesortCandidate c hc)` for all
    `c > 0`.
  - `Papers.arxiv_2401_13400.erratum_mergesortCandidate_not_postfixed`:
    proves `¬ (mergesortOp c hc (mergesortCandidate c hc) ≤ mergesortCandidate c hc)` for all
    `c > 0`.
  - `Papers.arxiv_2401_13400.erratum_mergesortCandidate_not_fixedPoint`:
    proves `mergesortCandidate c hc ∉ Function.fixedPoints (mergesortOp c hc)` for all `c > 0`.
  - `Papers.arxiv_2401_13400.erratum_mergesort_iff_false`:
    refutes the biconditional claim at lines 751–761 for every `c > 0`.
  - **Formalization**: The unique fixed point of $\Phi_{T_M}$ in $\mathcal{C}_{2, c}$ is `mergesortExact c hc`,
    given by $f_{T_M}(1) = c$, $f_{T_M}(n) = c n + \frac{1}{2} n \log_2(n)$ for
    $n \in \mathbb{N}_2$, and $f_{T_M}(n) = \infty$ otherwise
    (`Papers.arxiv_2401_13400.mergesortExact_mem_fixedPoints`,
    `Papers.arxiv_2401_13400.mergesortExact_unique_fixedPoint`), which satisfies
    $f_{T_M} \in \Omega(g) \cap \mathcal{O}(g)$,
    $f_{T_M} \in \Omega(f_{\log, 2, c}) \cap \mathcal{O}(f_{\log, 2, c})$, and
    $f_{T_M} \in \Omega(f_{\log})$
    (`Papers.arxiv_2401_13400.mergesortExact_asymptotics`).

---

### 5. Divide-and-Conquer Reduction (Equation (7)) and Retrieval of Theorem 3.1 from Theorem 3.2

- **Location (`arXiv:2401.13400v1`)**: Section 3 (*The application*), Equation (7)
  and surrounding text, `main.tex`, lines 781–793 and line 815.
- **Source statement**: Lines 781–793 state that any divide-and-conquer recurrence (1)
  ($a, b \in \mathbb{N}$ with $a, b > 1$, $c \in \mathbb{R}^+$, $h \in \mathcal{C}$ with
  $h(n) < \infty$ for all $n$) transforms into the order-$1$ linear recurrence (7)
  ($S(1) = c$, $S(m) = a S(m - 1) + r(m)$ for $m > 1$) with $S(m) = T(b^{m-1})$ and
  $r(m) = h(b^{m-1})$, and line 815 states that Theorem 3.1 can thereby be retrieved
  from Theorem 3.2.
- **Note**:
  1. The assumption $h \in \mathcal{C}$ with $\forall n,\, h(n) < \infty$ does not imply
     $r \in \mathcal{C}$: for $b = 2$ and $h(n) = 1 / n$ (which belongs to $\mathcal{C}$ because
     $\sum_{n=1}^{\infty} 2^{-n} n \le \sum_{n=1}^{\infty} (3/4)^n < \infty$), the sampled
     sequence $r(m) = h(2^{m-1}) = 2^{-(m-1)}$ satisfies
     $\sum_{m=1}^{\infty} 2^{-m} r(m)^{-1} = \sum_{m=1}^{\infty} \frac{1}{2} = \infty$. Likewise,
     an arbitrary comparison function $g \in \mathcal{C}_{2, 1}$ need not sample to an element of
     $\mathcal{C}$ along $m \mapsto 2^{m-1}$.
  2. Applying Theorem 3.2 with $k = 1$ and $a_1 = a > 1$ yields contraction factor
     $\frac{1}{2a} < \frac{1}{2}$ (for example $\frac{1}{4} \ne \frac{1}{2}$ when $a = 2$) with
     respect to coordinate weights $2^{-m}$ on $\mathcal{C}_c$, rather than the $\frac{1}{2}$
     contraction factor of Theorem 3.1 on $\mathcal{C}_{b, c}$.
- **Formal counterexamples and repair (`Papers/arxiv_2401_13400/LinearRecurrence.lean`)**:
  - `Papers.arxiv_2401_13400.erratum_dcToLinear_sampled_not_in_complexitySpace`:
    constructs $h \in \mathcal{C}$ with $\forall n,\, h(n) \ne \top$ such that
    $r(m) = h(2^{m-1})$ is not in `Metric.ComplexitySpace`.
  - `Papers.arxiv_2401_13400.erratum_dcSubspace_sampled_not_in_complexitySpace`:
    constructs $g \in \mathcal{C}_{2, 1}$ whose sampled sequence $m \mapsto g(2^{m-1})$ does not
    belong to `Metric.ComplexitySpace`.
  - `Papers.arxiv_2401_13400.erratum_dcToLinear_contractionConst_mismatch`:
    proves `linearRecContractionConst 1 (fun _ ↦ (a : ℝ)) = 1 / (2 * (a : ℝ)) < 1 / 2` for all
    `a > 1` (and `1 / 4 ≠ 1 / 2` for `a = 2`).
  - **Formalization**: Unconditionally, any fixed point $f_T \in \mathcal{C}_{b, c}$ of `dcOp a b c hc h`
    still samples to $S(m) = f_T(b^{m-1})$ in `Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c)`
    solving $S(1) = c$ and $S(m + 1) = a S(m) + h(b^m)$
    (`Papers.arxiv_2401_13400.dcRecurrence_sampled_mem_linearRecSubspace`). Conditionally, when
    $r(m) = h(b^{m-1}) \in \mathcal{C}$ (and $g_{\mathrm{sub}}(m) = g(b^{m-1}) \in \mathcal{C}$ for
    comparison functions $g \in \mathcal{C}_{b, c}$), Theorem 3.2 yields the unique fixed
    point $f_T$ of Equation (1) together with its $\Omega(g)$ and $\mathcal{O}(g)$ bounds
    (`Papers.arxiv_2401_13400.dcRecurrence_as_linearRecurrence`,
    `Papers.arxiv_2401_13400.dcRecurrence_bounds_from_schT2`).

## Source & Attribution

- **Title**: *On fixed point theory in partially ordered sets and an application to asymptotic complexity of algorithms*
- **Author(s)**: Asier Estevan, Juan-José Minãna, Oscar Valero
- **Copyright**: Copyright © 2024 Asier Estevan, Juan-José Minãna, Oscar Valero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13400 (`arXiv:2401.13400v1`); DOI: https://doi.org/10.1007/s13398-019-00691-8; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Formalized version**: `arXiv:2401.13400v1` (`main.tex`).
- **Coverage**: Every formal definition, theorem, proposition, lemma, corollary, and mathematical
  example in Sections 2 and 3 of `arXiv:2401.13400v1` (Sections 1 and 4 are non-technical
  introduction and conclusion prose).
- **Namespace**: All paper-specific definitions, instances, theorems, and counterexamples live in
  `namespace Papers.arxiv_2401_13400` and are exported via `Papers/arxiv_2401_13400.lean`.

---

## Reusable Infrastructure (`PaperLib`)

Three reusable mathematical modules in canonical `PaperLib` domain directories support this
formalization:

1. **`PaperLib.Order.Domain.SeqChainComplete`** (`PaperLib/Order/Domain/SeqChainComplete.lean`):
   - Sequential chain-completeness (`Order.IsSeqChainComplete`), sequential order continuity
     (`Order.IsSeqOrderContinuous`), Kleene fixed-point iteration lemmas, and order-isomorphism
     transfer (`Order.IsSeqChainComplete.of_orderIso`).
2. **`PaperLib.Topology.QuasiMetric.SmythCompleteness`**
   (`PaperLib/Topology/QuasiMetric/SmythCompleteness.lean`):
   - Forward specialization partial order (`Metric.ForwardZeroDist`), left/right $K$-Cauchy
     sequences (`Metric.IsLeftKCauchy`, `Metric.IsRightKCauchy`), left/right Smyth completeness
     (`Metric.IsLeftSmythComplete`, `Metric.IsRightSmythComplete`), closed-subspace restriction
     (`Metric.IsLeftSmythComplete.restrict`), weightable quasi-metrics (`Metric.IsWeightable`),
     specialization chain-completeness (`Metric.IsSpecChainComplete`), and quasi-contraction
     fixed-point theorems (`Metric.IsQuasiContractionWith.existsUnique_fixedPoint_of_le_apply`)
     built on `PaperLib.Topology.QuasiMetric.Basic` (`Metric.IsT0QuasiMetric`).
3. **`PaperLib.Topology.QuasiMetric.ComplexitySpace`**
   (`PaperLib/Topology/QuasiMetric/ComplexitySpace.lean`):
   - Schellekens' complexity space $(\mathcal{C}, d_{\mathcal{C}})$ (`Metric.ComplexitySpace`),
     asymptotic dominance predicates `Metric.ComplexitySpace.IsBigO` and
     `Metric.ComplexitySpace.IsBigOmega`, closedness and left Smyth completeness of
     divide-and-conquer subspaces (`Metric.ComplexitySpace.dcSubspace`), $k$-step linear
     recurrence subspaces (`Metric.ComplexitySpace.linearRecSubspace`), and probabilistic
     divide-and-conquer subspaces (`Metric.ComplexitySpace.probRecSubspace`).

---

## Section-to-Module Map (`Papers/arxiv_2401_13400/`)

| Paper Section (`arXiv:2401.13400v1`) | Source Results / Lines | Lean Module & Key Declarations |
| --- | --- | --- |
| **Section 2**: Poset fixed-point theory & separating examples | Theorem 2.1 through Corollary 2.15 (lines 224–483) | `Papers/arxiv_2401_13400/FixedPoint.lean`: `monotdcpo2`, `IsOrbitallyOrderContinuousAt`, `nonOrderContMap`, `NoocCarrier`, `noocHalfMap`, `noocRepairedMap`, `seqOrderContinuous_isOrbitallyOrderContinuousAt`, `Nm2Carrier`, `nm2Map`, `exDeMap`, `icoZeroTwoMap`, `orbKleene_tfae`, `nufp_id_orbitallyContinuous`, `orbKleenecor`, `orbdcop_iff`, `orbdcop2`, `orbmonot_iff`, `ex_nm_counterexample`, `monotdcpo_iff` |
| **Section 2**: Quasi-metric fixed-point theory & completeness bridges | Corollary 2.16 through Corollary 2.24 (lines 485–678) | `Papers/arxiv_2401_13400/QuasiMetricFixedPoint.lean`: `orbdcopCC_iff`, `monotdcpoCC_iff`, `lemma_least`, `prop_completeness_leftSmyth`, `prop_completeness_rightSmyth_dual`, `prop_completeness_weightable_bicomplete`, `prop_completeness`, `prop_usefullemma`, `cor_apply1_iff`, `cor_completeness1_iff`, `cor_apply2_iff`, `cor_completeness2_iff`, `iciHalfMap_cor_completeness2_benchmark` |
| **Section 3**: Complexity space, continuity bridges & orbital method | Lines 682–700 & Proposition 3.3, Theorem 3.5 through Proposition 3.10 (lines 841–923) | `Papers/arxiv_2401_13400/ComplexityMethod.lean`: `mem_isBigO_of_le`, `mem_isBigO_of_dist_eq_zero`, `mem_isBigOmega_of_le`, `mem_isBigOmega_of_dist_eq_zero`, `prop_useful`, `compTech`, `compTech2`, `lemma_upper`, `prop_cont`, `cor_cont3`, `prop_cont2` |
| **Section 3**: Divide-and-conquer & Mergesort recurrences | Equations (1)–(5) & Theorem 3.1 (lines 702–762, 924–927) | `Papers/arxiv_2401_13400/DivideAndConquer.lean`: `dcBase`, `dcTop`, `dcOp`, `mem_fixedPoints_dcOp_iff`, `schT_leftSmythComplete`, `dcOp_isQuasiContractionWith`, `schT_existsUnique_fixedPoint`, `schT_isBigOmega`, `schT_isBigO`, `schT`, `schT_from_compTech`, `mergesortOp`, `mergesortCandidate`, `mergesortCandidate_prefixed`, `mergesortExact`, `mergesortExact_unique_fixedPoint`, `mergesortExact_asymptotics` |
| **Section 3**: General $k$-step linear recurrences & divide-and-conquer reduction | Equations (6)–(8) & Theorem 3.2 (lines 765–817, 924–927) | `Papers/arxiv_2401_13400/LinearRecurrence.lean`: `linearRecOp`, `linearRecContractionConst`, `linearRecOp_isQuasiContractionWith`, `schT2`, `schT2_from_compTech`, `dcRecurrence_sampled_mem_linearRecSubspace`, `dcRecurrence_as_linearRecurrence`, `dcRecurrence_bounds_from_schT2`, `linearRec_benchmark` |
| **Section 3**: Probabilistic recurrences & Theorem 3.4 | Equations (9)–(10) & Theorem 3.4 (lines 819–861, 935–956) | `Papers/arxiv_2401_13400/ProbabilisticRecurrence.lean`: `probRecOp`, `probRecOp_isOrbitallyOrderContinuousAt`, `probRecOp_from_compTech`, `probRec_theoremR`, `probRec_benchmark`, `prop_useful_from_completeness` |
| **Formalization notes**: Verified source statement discrepancies & repairs | Lines 288–295, 686–692, 702, 712, 751–761, 781–793, 815 | `## Formalization Notes` and `erratum_*` theorems in `FixedPoint.lean`, `ComplexityMethod.lean`, `DivideAndConquer.lean`, and `LinearRecurrence.lean` |
