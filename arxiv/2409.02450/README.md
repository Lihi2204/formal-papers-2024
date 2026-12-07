# Some Extensions from Famous Theorems for $h$-Mid-Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Amir Garejelo, Farzollah Mirzapour, and Ali Morassaei**, *Some extensions from famous theorems for $h$-mid-convex function* (`arXiv:2409.02450`, 2024).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing **Amir Garejelo, Farzollah Mirzapour, and Ali Morassaei**, *Some extensions from famous theorems for $h$-mid-convex function* (`arXiv:2409.02450`). Each item cites the exact location in `main.tex`, provides a compiling Lean counterexample on genuine real carriers satisfying the paper's standing assumptions, and points to the sharp amended theorem.

### 1. Non-negativity of $f$ in Theorem 2.1, Remark 2.2, and Corollary 3.5

- **Source location (`arXiv:2409.02450`)**: Section 2, unnumbered Theorem (`main.tex`, lines 134–136) and Remark (`main.tex`, lines 221–223); Section 3, Corollary `[Mehdi Theorem]` (`main.tex`, lines 520–522).
- **Note**: In Section 1 (`main.tex`, lines 92–95, Eq. (1.2)), Varošanec's class $SX(h, I)$ of $h$-convex functions requires $f$ to be non-negative on $I$, whereas the definition of $h$-mid-convexity (`main.tex`, lines 100–103) imposes no sign condition on $f$. The proofs in Section 2 establish the two-point inequality $f(tx + (1-t)y) \le h(t)f(x) + h(1-t)f(y)$ from continuity and $h$-mid-convexity, which holds regardless of the sign of $f$, but membership in $SX(h, I)$ additionally requires $f \ge 0$ on $I$ (and on $I^\circ$ in Corollary 3.5, which also implicitly carries forward the Section 2–3 hypotheses on $h$).
- **Lean counterexamples**:
  - `Papers.arxiv_2409_02450.not_isHConvexOn_const_neg_one` (`RationalJensen.lean`): on $[0, 1]$ with $h(t) = t$ and $f(x) = -1$, all stated hypotheses of Theorem 2.1 and the two-point inequality hold, yet $\neg\,\mathrm{IsHConvexOn}\;\mathrm{id}\;[0, 1]\;f$.
  - `Papers.arxiv_2409_02450.exists_mehdi_counterexample_not_nonneg` and `Papers.arxiv_2409_02450.exists_mehdi_counterexample_unconstrained_h` (`Regularity.lean`): on $[0, 1]$ with $h = |\cdot|$ and $f \equiv -1$, $f$ is continuous on $(0, 1)$ yet not $h$-convex on $(0, 1)$; and if the standing hypotheses on $h$ are dropped completely (e.g. $h \equiv 2$ on $[-1, 1]$ and $f(0) = 1$, $f(x) = 1/2$ for $x \ne 0$), $f \ge 0$ is $h$-mid-convex and bounded above on $[-1, 1]$ yet discontinuous at $0 \in (-1, 1)$.
- **Amended statements**:
  - Two-point $h$-convexity inequality without assuming $f \ge 0$: `Papers.arxiv_2409_02450.IsHMidConvexOn.le_h_combo_Icc_of_continuousOn` and `Papers.arxiv_2409_02450.IsHMidConvexOn.le_h_combo_Icc_of_isMultiplicativeOn`.
  - Full $h$-convexity with $f \ge 0$: `Papers.arxiv_2409_02450.IsHMidConvexOn.isHConvexOn_Icc_of_continuousOn`, `Papers.arxiv_2409_02450.IsHMidConvexOn.isHConvexOn_Icc_of_isMultiplicativeOn`, `Papers.arxiv_2409_02450.mehdi_continuousOn_interior`, and `Papers.arxiv_2409_02450.mehdi_isHConvexOn_interior`.

### 2. Zero Rational Weights $\lambda_i = 0$ in Theorem 2.3

- **Source location (`arXiv:2409.02450`)**: Section 2, Theorem 2.3 (`main.tex`, lines 225–230 and line 322).
- **Note**: Theorem 2.3 assumes $h : \mathbb{R}^+ \to \mathbb{R}^+$ is super-multiplicative with $h(t) \ge t$ on $\mathbb{R}^+ = (0, \infty)$, and states Eq. (2.6) for $\lambda_i \in \mathbb{Q} \cap [0, 1]$ (whereas its proof at line 322 writes $\lambda_i = u_i / d$ with $u_i \in \mathbb{Z}^+$, i.e. $\lambda_i > 0$). When $\lambda_i = 0$ is permitted and $h$ is constrained only on $(0, \infty)$ (leaving $h(0) > 0$ unconstrained), negative values of $f$ can reverse Eq. (2.6) on the zero-weight summands.
- **Lean counterexample**: `Papers.arxiv_2409_02450.exists_not_rat_jensen_le_of_zero_weight` (`RationalJensen.lean`), taking $h(t) = t$ for $t > 0$ and $h(t) = 1$ for $t \le 0$, $f \equiv -1$ on $[0, 1]$, and rational weights $(\lambda_1, \lambda_2) = (1, 0)$.
- **Amended statements**:
  - Positive rational weights $\lambda_i \in \mathbb{Q} \cap (0, 1]$ (no sign or $h(0)$ hypothesis needed): `Papers.arxiv_2409_02450.IsHMidConvexOn.rat_jensen_le_Icc_of_pos`.
  - Non-negative rational weights $\lambda_i \in \mathbb{Q} \cap [0, 1]$ when $h$ is super-multiplicative and non-negative on $[0, \infty)$ (which forces $h(0) = 0$) or when $f \ge 0$ and $h(0) \ge 0$: `Papers.arxiv_2409_02450.IsHMidConvexOn.rat_jensen_le_Icc_of_Ici` and `Papers.arxiv_2409_02450.IsHMidConvexOn.rat_jensen_le_of_nonneg`.

### 3. Endpoint Discontinuity in Lemma 3.1 (`[Jensen's Theorem]`)

- **Source location (`arXiv:2409.02450`)**: Section 3, Lemma `[Jensen's Theorem]` (`main.tex`, lines 333–335; cf. proof lines 337, 349, 400).
- **Note**: Lemma 3.1 assumes $f$ is $h$-mid-convex and bounded above by $M$ on the closed interval $[a, b]$ and states without domain qualification that $f$ is continuous, while the proof restricts to interior points $x \in (a, b)$ with $x \pm n\delta \in (a, b)$. As for classical convex functions on $[a, b]$, upward jumps can occur at the endpoints $a$ and $b$.
- **Lean counterexample**: `Papers.arxiv_2409_02450.exists_jensen_counterexample_Icc` (`Regularity.lean`), taking $h(t) = |t|$, $[a, b] = [0, 1]$, $M = 1$, and $f(x) = 1$ for $x \in \{0, 1\}$ and $f(x) = 0$ on $(0, 1)$.
- **Amended statements**: Continuity on the open interior $(a, b)$ is proved in `Papers.arxiv_2409_02450.jensen_theorem_Ioo` and `Papers.arxiv_2409_02450.jensen_continuousOn_Ioo`.

### 4. Global vs. $[0, 1]$ Upper Bound on $h$ in Theorem 3.2 (`[Bernstein-Doetsch Theorem]`)

- **Source location (`arXiv:2409.02450`)**: Section 3, Theorem `[Bernstein-Doetsch Theorem]` (`main.tex`, lines 406–408 and proof lines 438–440).
- **Note**: Theorem 3.2 states "Let $h : \mathbb{R} \to [0, +\infty)$ be a super-multiplicative continuous function and, bounded to $M'$ such that $h(t) \ge t$ and $h(0) = 0$." No function $h : \mathbb{R} \to \mathbb{R}$ can simultaneously satisfy $h(t) \ge t$ and $h(t) \le M'$ for all $t > 0$ (evaluating at $t = \max(1, M' + 1)$ yields a contradiction); the proof at lines 438–440 uses $h(\lambda) \le M'$ and $h(1 - \lambda) \le M'$ only for $\lambda \in (0, 1)$.
- **Lean inconsistency proof**: `Papers.arxiv_2409_02450.not_exists_superMultiplicative_ge_id_and_bddAbove` and `Papers.arxiv_2409_02450.not_exists_superMultiplicative_ge_id_and_bddAbove_univ` (`Regularity.lean`).
- **Amended statements**: Restricting the bound $h(t) \le M'$ to $t \in [0, 1]$ (or omitting $M'$ altogether) yields a non-vacuous theorem proved in `Papers.arxiv_2409_02450.bernstein_doetsch_theorem` and `Papers.arxiv_2409_02450.bernstein_doetsch_continuousOn_Ioo`.

## Source & Attribution

- **Title**: *Some extensions from famous theorems for $h$-mid-convex function*
- **Author(s)**: Amir Garejelo, Farzollah Mirzapour, Ali Morassaei
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.02450 (`arXiv:2409.02450v1`); arXiv math.FA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, examples, and counterexamples in `arXiv:2409.02450` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom assumptions. All paper-specific declarations reside in `namespace Papers.arxiv_2409_02450`.

A central structural observation proved in `RationalJensen.lean` (`eq_id_on_Ioi_of_isSuperMultiplicativeOn`) is that any function $h : \mathbb{R} \to \mathbb{R}$ that is super-multiplicative on $(0, \infty)$ and satisfies $h(t) \ge t$ for all $t > 0$ necessarily satisfies $h(1) = 1$ and $h(t) = t$ for all $t > 0$ (since $h(1)^2 \le h(1)$ with $h(1) \ge 1$ gives $h(1) = 1$, and $1 = t \cdot t^{-1} \le h(t) h(t^{-1}) \le h(1) = 1$ forces $h(t) = t$). Consequently, every $h$-mid-convex function under the paper's hypotheses on $h$ is classically mid-convex, and all five automatic continuity theorems in Section 3 follow unconditionally once minor boundary, domain, and non-negativity statement discrepancies documented in `## Formalization Notes` are accounted for.

## Section-to-Module Mapping

| Paper section (`arXiv:2409.02450`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 1: Introduction (Eq. (1.1), Eq. (1.2), Eq. (1.3), Eq. (1.4), Example 1.1) | `Papers/arxiv-2409.02450/Defs.lean` | `IsMidConvexOn`, `isMidConvexOn_iff_rat_jensen`, `IsMidConvexOn.convexOn_of_continuousOn`, `IsGodunovaLevinOn`, `IsBrecknerConvexOn`, `IsPFunctionOn`, `IsHConvexOn`, `IsHConcaveOn`, `IsHMidConvexOn`, `IsSuperAdditiveOn`, `IsSubAdditiveOn`, `IsAdditiveOn`, `IsSuperMultiplicativeOn`, `IsSubMultiplicativeOn`, `IsMultiplicativeOn`, `isHConvexOn_id_iff`, `isHConcaveOn_id_iff`, `isHConvexOn_inv_iff_isGodunovaLevinOn`, `IsPFunctionOn.isHConvexOn_const_one`, `IsBrecknerConvexOn.isHConvexOn_rpow`, `varosanecExampleFun`, `isMultiplicativeOn_Ioi_varosanecExampleFun_zero`, `isSuperMultiplicativeOn_Ici_varosanecExampleFun`, `isSubMultiplicativeOn_Ici_varosanecExampleFun` |
| Section 2: Results on $h$-mid-convexity and $h$-convexity (Theorem 2.1, Eq. (2.1), Eq. (2.2), Remark 2.2, Theorem 2.3, Eq. (2.6)) | `Papers/arxiv-2409.02450/RationalJensen.lean` | `eq_id_on_Ioi_of_isSuperMultiplicativeOn`, `scalar_ineq_of_isSuperMultiplicativeOn`, `scalar_ineq_succ_of_isSuperMultiplicativeOn`, `IsHMidConvexOn.equal_weight_jensen_le_Icc`, `IsHMidConvexOn.rat_jensen_le_Icc_of_pos`, `IsHMidConvexOn.rat_jensen_le_Icc_of_Ici`, `IsHMidConvexOn.rat_jensen_le_of_nonneg`, `IsHMidConvexOn.le_h_combo_Icc_of_continuousOn`, `IsHMidConvexOn.isHConvexOn_Icc_of_continuousOn`, `IsHMidConvexOn.isHConvexOn_Icc_of_isMultiplicativeOn`, `sq_witness_sec2` |
| Section 3: Some famous theorems (Lemma 3.1, Theorem 3.2, Theorem 3.3, Theorem 3.4, Corollary 3.5) | `Papers/arxiv-2409.02450/Regularity.lean` | `jensen_continuousOn_Ioo`, `jensen_theorem_Ioo`, `bernstein_doetsch_continuousOn_Ioo`, `bernstein_doetsch_theorem`, `ostrowski_continuousOn_Ioo`, `ostrowski_theorem`, `blumberg_sierpinski_continuousOn_Ioo`, `blumberg_sierpinski_theorem`, `mehdi_continuousOn_interior`, `mehdi_isHConvexOn_interior`, `section3_intended_domain_witness` |
| Top-level re-export | `Papers/arxiv-2409.02450.lean` | Umbrella module re-exporting `Defs`, `RationalJensen`, and `Regularity` |
