# On Approximately Convex and Affine Sequences (`arXiv:2406.15380v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of *On approximately Convex and Affine Sequences* by Angshuman Robin Goswami (`arXiv:2406.15380v1`).

## Formalization Notes

Source: Angshuman Robin Goswami, *On approximately Convex and Affine Sequences*, `arXiv:2406.15380v1` (`main.tex`).

### 1. Existential Quantifier in Equation (2) and Theorems 1.3 and 1.4

- **Compiled source location (`arXiv:2406.15380v1`)**:
  - Abstract (`main.tex`, lines 99–110), Introduction Equation `(2)` (`main.tex`, lines 147–150),
  - Section 1, Theorem 1.3 (`main.tex`, lines 235–237, and proof step at lines 277–286),
  - Section 1, Theorem 1.4 (`main.tex`, lines 298–301).
- **Note**:
  Equation `(2)` defines a sequence $\langle u_n \rangle_{n=0}^{\infty}$ to be $\varepsilon$-convex ($\varepsilon > 0$) if for all $i, j \in \mathbb{N}$ with $i < j$ there exists at least one $n \in [i + 1, j] \cap \mathbb{N}$ such that
  \[
    u_i - u_{i-1} \le u_j - u_{j-1} + \frac{\varepsilon}{n - i}.
  \]
  Because $n = i + 1$ always belongs to $[i + 1, j] \cap \mathbb{N}$ whenever $i < j$ and yields $\varepsilon / (n - i) = \varepsilon$, for $\varepsilon \ge 0$ this existential condition is equivalent to the uniform pairwise increment bound $u_i - u_{i-1} \le u_j - u_{j-1} + \varepsilon$ (`IsLiteralEpsConvexSeq`, `isLiteralEpsConvexSeq_iff_uniform_diff`).

  In the proof of Theorem 1.3 (`main.tex`, lines 280–281), however, Equation `(2)` is invoked with the externally fixed index $n = n_2$ rather than an existentially chosen $n$, and lines 271–276 assume $n_1 + 1 \le n_2 \le n_3 - 1$ for arbitrary $x < u < y$ in $\mathbb{R}_+$ (which need not hold when $x, u, y$ are separated by less than $1$). Under the literal existential definition `IsLiteralEpsConvexSeq` (and the corresponding two-sided condition `IsLiteralEpsAffineSeq`), a sequence can accumulate bounded unit-slope drift over arbitrarily long blocks and violate both conclusions of Theorem 1.3 and the conclusion of Theorem 1.4.
- **Counterexamples on genuine carriers (`Papers/arxiv_2406_15380/ApproxConvexSequences.lean`)**:
  For every $\varepsilon > 0$, consider the sequence `rampCounterexampleSeq ε 5` defined by $u_n = \varepsilon \min(n, 5)$ for $n \ge 0$:
  1. Every unit increment $u_i - u_{i-1}$ ($i \ge 1$) equals either $\varepsilon$ (for $1 \le i \le 5$) or $0$ (for $i \ge 6$), so $|(u_i - u_{i-1}) - (u_j - u_{j-1})| \le \varepsilon = \varepsilon / ((i + 1) - i)$, witnessed by $n = i + 1 \in [i + 1, j]$. Thus $u$ satisfies both `IsLiteralEpsConvexSeq ε u` and `IsLiteralEpsAffineSeq ε u` (`isLiteralEpsConvexSeq_rampCounterexampleSeq`, `isLiteralEpsAffineSeq_rampCounterexampleSeq`).
  2. **Theorem 1.3 counterexample (`rampCounterexampleSeq_not_ext_and_not_approx_convex`)**:
     - No slope-$\varepsilon$-convex function $f : [0, \infty) \to \mathbb{R}$ satisfies $f(n) = u_n$ for all $n \in \mathbb{N} \cup \{0\}$, since at $0 < 5 < 10$ one has $(u_5 - u_0 - \varepsilon) / 5 = 4\varepsilon / 5 > \varepsilon / 5 = (u_{10} - u_5 + \varepsilon) / 5$.
     - No convex sequence $\langle v_n \rangle_{n=0}^{\infty}$ satisfies $|u_n - v_n| \le \varepsilon / 2$ for all $n \ge 0$, since sequential convexity requires $2 v_5 \le v_0 + v_{10}$, whereas $|u_n - v_n| \le \varepsilon / 2$ forces $2 v_5 \ge 9\varepsilon > 6\varepsilon \ge v_0 + v_{10}$.
  3. **Theorem 1.4 counterexample (`rampCounterexampleSeq_not_approx_arithmetic`)**:
     - No arithmetic sequence $\langle a_n \rangle_{n=0}^{\infty}$ satisfies $|u_n - a_n| \le \varepsilon$ for all $n \ge 0$, since $2 a_5 = a_0 + a_{10}$ whereas $|u_n - a_n| \le \varepsilon$ forces $2 a_5 \ge 8\varepsilon > 7\varepsilon \ge a_0 + a_{10}$.
- **Sharp amended statements (`Papers/arxiv_2406_15380/ApproxConvexSequences.lean`)**:
  1. **Discrete secant $\varepsilon$-convexity and $\varepsilon$-affinity (`IsSecantEpsConvexSeq`, `IsSecantEpsAffineSeq`)**: Requiring the discrete three-point secant inequality
     \[
       \frac{u_q - u_p - \varepsilon}{q - p} \le \frac{u_r - u_q + \varepsilon}{r - q} \qquad (0 \le p < q < r)
     \]
     is necessary and sufficient (`0 ≤ ε`) for the piecewise-affine interpolation `TauCeti.linearInterpolate u` to be $\varepsilon$-convex on $[0, \infty)$ (`isSlopeEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq`) and necessary and sufficient for the existence of a convex sequence $v$ with $|u_n - v_n| \le \varepsilon / 2$ (`isSecantEpsConvexSeq_iff_exists_isConvexSeq_abs_sub_le_half`, `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq`, `exists_decomposition_isConvexSeq_add_bdd_of_isSecantEpsConvexSeq`). Under the corresponding two-sided condition `IsSecantEpsAffineSeq ε u`, there exists an arithmetic sequence $a$ with $|u_n - a_n| \le \varepsilon$ (`exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq`, `exists_decomposition_isArithmeticSeq_add_bdd_of_isSecantEpsAffineSeq`), inhabited by non-convex, non-arithmetic sequences (`nonArithmetic_isSecantEpsAffineSeq_witness`).
  2. **Universal-$n$ reading of Equation `(2)` (`IsUniversalIncEpsConvexSeq`, `IsUniversalIncEpsAffineSeq`)**: Requiring $u_i - u_{i-1} \le u_j - u_{j-1} + \varepsilon / (n - i)$ for *all* $n \in [i + 1, j] \cap \mathbb{N}$ (equivalently for $n = j$ when $\varepsilon \ge 0$, `isUniversalIncEpsConvexSeq_iff_endpoint`) implies `IsSecantEpsConvexSeq ε u` via discrete quantile coupling (`IsUniversalIncEpsConvexSeq.isSecantEpsConvexSeq`), yielding both conclusions of Theorem 1.3 (`exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isUniversalIncEpsConvexSeq`) on strictly non-convex sequences (`nonConvex_isUniversalIncEpsConvexSeq_witness`). By contrast, the two-sided universal-$n$ condition `IsUniversalIncEpsAffineSeq ε u` forces constant first differences as $j \to \infty$ (`isUniversalIncEpsAffineSeq_iff_isArithmeticSeq`).

### 2. Typographical Notation Slip `f(n) = v_n` in Theorem 1.3

- **Compiled source location (`arXiv:2406.15380v1`)**:
  Section 1, Theorem 1.3 (`main.tex`, line 237, and proof line 241).
- **Note**:
  Line 237 states that the $\varepsilon$-convex function $f : \mathbb{R}_+ \to \mathbb{R}$ satisfies $f(n) = v_n$ for all $n \in \mathbb{N} \cup \{0\}$ (before the sequence $\langle v_n \rangle_{n=0}^{\infty}$ is introduced in the next sentence), and line 241 repeats $f(n) = v_n$, whereas Equation `(9)` (`main.tex`, line 240) defines $f$ by piecewise-affine interpolation of $\langle u_n \rangle_{n=0}^{\infty}$ so that $f(n) = u_n$ (as subsequently used on lines 278, 295, and 300, while $v_n = g(n)$ is the approximating convex sequence on line 295). In the formalization, $f(n) = u_n$ is stated in `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq` and `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isUniversalIncEpsConvexSeq`.

### 3. Strictly Positive Denominators in Lemma 1.2

- **Compiled source location (`arXiv:2406.15380v1`)**:
  Introduction (`main.tex`, line 117) and Section 1, Lemma 1.2 (`main.tex`, lines 224–227, Equation `(7)`).
- **Note**:
  Line 117 defines $\mathbb{R}_+$ as the set of non-negative real numbers, and Lemma 1.2 states the mediant inequality for $b_1, \dots, b_n \in \mathbb{R}_+$ and $n \in \mathbb{N}$. Because the ratios $a_i / b_i$ and $(a_1 + \dots + a_n) / (b_1 + \dots + b_n)$ require nonzero denominators (and Lean totalizes division by zero to $0$), `mediant_mem_Icc_of_nonempty` and `mediant_fin_bounds` (`Papers/arxiv_2406_15380/EpsAffineFunctions.lean`) explicitly assume strictly positive denominators $0 < b_i$ (together with $0 < n$ for `Fin n`).

## Source & Attribution

- **Title**: *On approximately Convex and Affine Sequences*
- **Author(s)**: Angshuman Robin Goswami
- **Copyright**: Copyright © 2024 Angshuman Robin Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15380 (`arXiv:2406.15380v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, characterizations, and main stability theorems of `arXiv:2406.15380v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or open-conjecture hypotheses:

1. **Approximately convex and affine real functions**:
   - Fractional mediant bounds $\min_i (a_i / b_i) \le (\sum_i a_i) / (\sum_i b_i) \le \max_i (a_i / b_i)$ for positive denominators (Lemma 1.2).
   - Equivalence between two-secant $\varepsilon$-slope convexity and standard $\varepsilon$-convexity `Convex.IsEpsConvexOn` on convex subsets of $\mathbb{R}$, together with one-dimensional Hyers–Ulam stability (`exists_convexOn_abs_sub_le_half_of_isEpsConvexOn`), concave–convex hyperplane separation (`exists_affineMap_between_of_concaveOn_of_convexOn`), and $\varepsilon$-approximation of $\varepsilon$-affine functions by affine maps (Theorem 1.1).
2. **Convex, arithmetic, and Wright-convex sequences**:
   - Sequential convexity (Equation `(1)`), concavity, and arithmetic progressions, monotonicity of first differences, bridges to `TauCeti.IsConvexSeq` and piecewise-affine interpolation `TauCeti.linearInterpolate`, functional Wright convexity on real intervals, and the equivalence between sequential convexity and sequential Wright convexity in both $0$-indexed and $1$-indexed conventions (Theorem 1.5).
3. **Approximately convex and affine sequences (statement discrepancies and adjusted formulations)**:
   - As documented in `## Formalization Notes`, the existential quantifier over $n \in [i + 1, j] \cap \mathbb{N}$ in Equation `(2)` reduces for $\varepsilon \ge 0$ to $u_i - u_{i-1} \le u_j - u_{j-1} + \varepsilon$ (choosing $n = i + 1$), and the explicit ramp sequence $u_n = \varepsilon \min(n, 5)$ ($\varepsilon > 0$) refutes the literal existential statements of Theorems 1.3 and 1.4 (`rampCounterexampleSeq_not_ext_and_not_approx_convex`, `rampCounterexampleSeq_not_approx_arithmetic`), while line 237 contains a typographical slip $f(n) = v_n$ for $f(n) = u_n$.
   - Unconditional mediant secant bounds for `TauCeti.linearInterpolate` (`linearInterpolate_secant_bounds`) and sharp amended versions of Theorems 1.3 and 1.4 are proved under both discrete secant $\varepsilon$-convexity / $\varepsilon$-affinity (`IsSecantEpsConvexSeq`, `IsSecantEpsAffineSeq` — characterizing when `TauCeti.linearInterpolate u` is $\varepsilon$-convex or $\varepsilon$-affine on $[0, \infty)$) and the universal-$n$ reading of Equation `(2)` (`IsUniversalIncEpsConvexSeq`, `IsUniversalIncEpsAffineSeq`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2406.15380v1`) | Lean Module | Key Declarations (`Papers.arxiv_2406_15380`) |
|:--- |:--- |:--- |
| Introduction (convex, concave, arithmetic, and Wright-convex functions & sequences) and Section 1, Theorem 1.5 | [`ConvexSequences.lean`](Papers/arxiv_2406_15380/ConvexSequences.lean) | `IsConvexSeq`, `IsConcaveSeq`, `IsArithmeticSeq`, `isConvexSeq_iff_sub_le_sub`, `isConvexSeq_iff_monotone_diff`, `isArithmeticSeq_iff_isConvexSeq_and_isConcaveSeq`, `IsWrightConvexOn`, `isWrightConvexOn_iff_four_point`, `isWrightConvexOn_of_convexOn`, `IsWrightConvexSeq`, `isConvexSeq_iff_isWrightConvexSeq`, `isConvexSeqPos_iff_isWrightConvexSeqPos` |
| Section 1, Theorem 1.1 and Lemma 1.2 | [`EpsAffineFunctions.lean`](Papers/arxiv_2406_15380/EpsAffineFunctions.lean) | `mediant_mem_Icc_of_nonempty`, `mediant_fin_bounds`, `IsSlopeEpsConvexOn`, `isSlopeEpsConvexOn_iff_isEpsConvexOn`, `exists_convexOn_abs_sub_le_half_of_isEpsConvexOn`, `exists_affineMap_between_of_concaveOn_of_convexOn`, `IsEpsAffineOn`, `exists_affineMap_abs_sub_le_of_isEpsAffineOn`, `exists_affine_subtype_abs_sub_le` |
| Abstract, Introduction Equation `(2)`, and Section 1, Theorems 1.3 & 1.4 | [`ApproxConvexSequences.lean`](Papers/arxiv_2406_15380/ApproxConvexSequences.lean) | `IsLiteralEpsConvexSeq`, `IsLiteralEpsAffineSeq`, `linearInterpolate_barycentric`, `linearInterpolate_secant_bounds`, `rampCounterexampleSeq_not_ext_and_not_approx_convex`, `rampCounterexampleSeq_not_approx_arithmetic`, `IsSecantEpsConvexSeq`, `IsSecantEpsAffineSeq`, `isSlopeEpsConvexOn_linearInterpolate_iff_isSecantEpsConvexSeq`, `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isSecantEpsConvexSeq`, `exists_isArithmeticSeq_abs_sub_le_of_isSecantEpsAffineSeq`, `IsUniversalIncEpsConvexSeq`, `exists_isSlopeEpsConvexOn_and_isConvexSeq_of_isUniversalIncEpsConvexSeq`, `isUniversalIncEpsAffineSeq_iff_isArithmeticSeq` |
