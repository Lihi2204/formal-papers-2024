# A Parametric Optimization Point-Of-View of Comparison Functions (`arXiv:2408.14440`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Assalé Adjé, *A Parametric Optimization Point-Of-View of Comparison
Functions* (`arXiv:2408.14440v1`, 2024-08-26), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below refer to the compiled LaTeX source
`shortkhalilpaper-arxiv.tex` of Assalé Adjé, *A Parametric
Optimization Point-Of-View of Comparison Functions* (`arXiv:2408.14440v1`, submitted 2024-08-26).

### 1. Corollary 2 (line 334): Missing Level-Boundedness Hypothesis on $f$

- **Source statement**: Corollary 2 (lines 333–335) states that for every lower semicontinuous,
  positive definite function $f : \mathbb{R}^d \to \mathbb{R}$, $\underline{\alpha}^f$ satisfies
  Condition (5) ($\underline{\alpha}^f(0) = 0$ and $\underline{\alpha}^f(s) > 0$ for
  all $s > 0$).
- **Note**: Without level-boundedness of $f$, $\liminf_{\|x\| \to \infty} f(x)$ can equal
  $0$, forcing $\underline{\alpha}^f(s) = 0$ for every $s \ge 0$. For $d \ge 1$ and
  $f(x) = \|x\|^2 / (1 + \|x\|^4)$, $f$ is continuous (hence lower semicontinuous) and positive
  definite, yet $\underline{\alpha}^f(s) = 0$ for all $s \ge 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2408_14440.not_cor2_unrepaired_rd` in
    `Papers/arxiv_2408_14440/Errata.lean`.
  - Amended statement: `Papers.arxiv_2408_14440.cor2_repaired_isPosDefNonneg_alphaInf_rd` in
    `Papers/arxiv_2408_14440/PositiveDefinite.lean`, adding `(hf_lb : IsLevelBounded f)`.
- **Related proof notes in Section 3.2**:
  - In Proposition 8's proof (line 330), the text asserts that $[s \le g]$ is nonempty for every
    $s \ge 0$. When $g$ is bounded above (for instance $g(x) = \|x\|^2 / (1 + \|x\|^2)$ on
    $\mathbb{R}^d$), $[s \le g] = \emptyset$ for $s \ge 1$
    (`Papers.arxiv_2408_14440.not_prop8_proof_superlevel_nonempty_rd`); Proposition 8 itself
    remains valid because $f^{\wedge g}(s) = +\infty > 0$ whenever $[s \le g] = \emptyset$.
  - In Proposition 7 (lines 310–320), item (2) ($\inf_{\mathbb{R}^d} g \le 0$)
    follows automatically from item (4) ($\emptyset \ne \{f = 0\} \subseteq \{g = 0\}$) via
    `Papers.arxiv_2408_14440.prop7_iInf_le_zero_of_zero_subset_rd`.

### 2. Theorem 2 (lines 340–348 and proof line 351): Effective Domain and Sublevel Boundary Density

- **Source statement**: Theorem 2 asserts that for $f, g : \mathbb{R}^d \to \mathbb{R}$:
  1. if $f$ and $g$ are lower semicontinuous, then $f^{\vee g}$ is lower semicontinuous on
     $\mathbb{R}$;
  2. if $g$ is lower semicontinuous and level-bounded and $f$ is upper semicontinuous, then
     $f^{\vee g}$ is upper semicontinuous, finite-valued, and attained on $\mathbb{R}$;
  3. consequently, if $f$ is continuous and $g$ is lower semicontinuous and level-bounded, then
     $f^{\vee g}$ is continuous on $\mathbb{R}$.
- **Discrepancies**:
  1. *Below $\inf_{\mathbb{R}^d} g$*: For $f(x) = g(x) = \|x\|^2$ on $\mathbb{R}^d$ ($d \ge 1$),
     $f^{\vee g}(s) = -\infty$ for $s < 0$ and $f^{\vee g}(0) = 0$. Thus $f^{\vee g}$ is neither
     finite-valued nor attained at $s = -1 < \inf g$, and is not lower semicontinuous at
     $s = 0 = \inf g$.
  2. *Strictly above $\inf_{\mathbb{R}^d} g$*: Even on $\{s \in \mathbb{R} : \inf g \le s\}$, lower
     hemicontinuity of $s \mapsto [g \le s]$ requires sublevel boundary density
     $[g \le s] \subseteq \overline{[g < s]}$ for all $s > \inf g$. For $d \ge 1$,
     $f(x) = \|x\|^2$, and $g(x) = \min(\|x\|, \|x - 3 e_0\| + 1)$ (both continuous, positive
     definite, and level-bounded with $\inf g = 0$), $[g \le 1]$ has an isolated point at $3 e_0$,
     so $f^{\vee g}(s) < 1$ on $[0, 1)$ while $f^{\vee g}(1) \ge 9$, violating lower
     semicontinuity at $s = 1$. In the proof at line 351, for $s_n = 1 - 1/(n + 2) \uparrow 1$,
     the Painlevé–Kuratowski lower limit of $[g \le s_n]$ is the closed unit ball around $0$ and
     strictly excludes $3 e_0 \in [g \le 1]$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2408_14440.not_thm2_global_at_iInf_rd`,
    `Papers.arxiv_2408_14440.not_thm2_finite_below_iInf_rd`,
    `Papers.arxiv_2408_14440.not_thm2_above_iInf_rd`, and
    `Papers.arxiv_2408_14440.not_thm2_proof_pk_limit_rd` in
    `Papers/arxiv_2408_14440/Errata.lean`.
  - Amended statements: `Papers.arxiv_2408_14440.thm2_strictSupFg_lowerSemicontinuous` (global
    lower semicontinuity of $s \mapsto \sup_{g(x) < s} f(x)$),
    `Papers.arxiv_2408_14440.thm2_part1_repaired_lowerSemicontinuousOn`,
    `Papers.arxiv_2408_14440.thm2_part2_repaired_upperSemicontinuous`, and
    `Papers.arxiv_2408_14440.thm2_repaired_continuousOn` in
    `Papers/arxiv_2408_14440/Continuity.lean`, restricting lower semicontinuity, finiteness,
    attainment, and continuity to $\{s \in \mathbb{R} : \inf_{\mathbb{R}^d} g \le s\}$ and adding
    sublevel density $\forall s > \inf_{\mathbb{R}^d} g,\ [g \le s] \subseteq \overline{[g < s]}$.

### 3. Corollary 3 (lines 365–373): Dual Domain and Superlevel Boundary Density

- **Source statement**: Corollary 3 deduces global upper semicontinuity, global finiteness and
  minimizer attainment, and global continuity of $f^{\wedge g}$ on $\mathbb{R}$ from Theorem 2 by
  negation duality.
- **Discrepancies**: By negation duality $f^{\wedge g}(s) = -((-f)^{\vee (-g)}(-s))$, the same two
  restrictions apply dually:
  1. For $s > \sup_{\mathbb{R}^d} g$, $[s \le g] = \emptyset$ and $f^{\wedge g}(s) = +\infty$ (not
     finite-valued or attained), and upper semicontinuity can fail at $s = \sup g$.
  2. On $\{s \in \mathbb{R} : s \le \sup g\}$, upper semicontinuity at $s < \sup g$ requires
     superlevel boundary density $[s \le g] \subseteq \overline{[s < g]}$. Taking $f(x) = -\|x\|^2$
     and $g(x) = -\min(\|x\|, \|x - 3 e_0\| + 1)$ on $\mathbb{R}^d$ ($d \ge 1$) gives continuous
     $f, g$ with $-g$ level-bounded and $\sup g = 0$, yet $f^{\wedge g}$ fails upper
     semicontinuity at $s = -1 < \sup g$ and at $s = 0 = \sup g$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2408_14440.not_cor3_above_and_at_iSup_rd` and
    `Papers.arxiv_2408_14440.not_cor3_finite_above_iSup_rd` in
    `Papers/arxiv_2408_14440/Errata.lean`.
  - Amended statements: `Papers.arxiv_2408_14440.cor3_part1_repaired_upperSemicontinuousOn`,
    `Papers.arxiv_2408_14440.cor3_part2_repaired_lowerSemicontinuous`, and
    `Papers.arxiv_2408_14440.cor3_repaired_continuousOn` in
    `Papers/arxiv_2408_14440/Continuity.lean`.

### 4. Additional Textual and Example Discrepancies

- **Line 123 (extended-real metric lower semicontinuity)**: For $f : X \to \overline{\mathbb{R}}$,
  line 123 separates only $f(x) = -\infty$ from the finite inequality $f(y) \ge f(x) - \varepsilon$.
  When $f(x) = +\infty$, $+\infty - \varepsilon = +\infty$, which fails for $f(0) = +\infty$ and
  $f(x) = 1/|x|$ ($x \ne 0$) even though $f$ is lower semicontinuous at $0$
  (`Papers.arxiv_2408_14440.not_line123_ereal_top_diff` in `Errata.lean`; separated into the
  $-\infty$, $+\infty$, and finite regimes in `lowerSemicontinuousWithinAt_iff_norm_ereal` in
  `Preliminaries.lean`).
- **Line 175 (sequential Painlevé–Kuratowski $\liminf$)**: Line 175 writes $x_n \in C_n$ for all
  $n \in \mathbb{N}$; in general topological spaces, sequential $\mathrm{PK}\text{-}\liminf$ requires
  $x_n \in C_n$ eventually (which coincides with everywhere membership when every $C_n$ is
  nonempty; `Papers.arxiv_2408_14440.pk_liminf_seq_equiv` in `Preliminaries.lean`).
- **Line 229 (boundary regimes for $f^{\wedge g}$)**: Line 229 states that $f^{\wedge g}(s) = \inf_{\mathbb{R}^d} f$
  when $s > \inf_{\mathbb{R}^d} g$ and that $[s \le g]$ is nonempty when $s > \sup_{\mathbb{R}^d} g$.
  The inequalities are reversed: $f^{\wedge g}(s) = \inf_{\mathbb{R}^d} f$ holds for
  $s \le \inf_{\mathbb{R}^d} g$, while $[s \le g]$ is nonempty for $s < \sup_{\mathbb{R}^d} g$
  (`Papers.arxiv_2408_14440.not_line229_gt_iInf_eq_iInf_rd` and
  `Papers.arxiv_2408_14440.not_line229_gt_iSup_nonempty_rd` in `Errata.lean`; exact regimes in
  `infFg_boundary_regimes_rd` in `PositiveDefinite.lean`).
- **Line 362 (unbounded-value example)**: For $f(x) = 1/x$ ($x > 0$) and $0$ ($x \le 0$), line 362
  states that for any increasing, lower semicontinuous, nonnegative $g$, $f^{\vee g}$ is finite on
  $\mathbb{R}_-$ and equals $+\infty$ on $\mathbb{R}_+^*$. For $g(x) = \max(x, 0)$, $f^{\vee g}(s) = -\infty$
  when $s < 0$ (and $0$ at $s = 0$), while for constant $g(x) = 1$, $f^{\vee g}(1/2) = -\infty$
  (`Papers.arxiv_2408_14440.not_line362_finite_on_nonpos` and
  `Papers.arxiv_2408_14440.not_line362_top_on_pos` in `Errata.lean`; verified for $g(x) = \max(x, 0)$
  in `line362_supFg_nonneg_ramp_eq` in `Continuity.lean`).
- **Proposition 9 (line 410)**: Proposition 9 lists upper semicontinuity of $g$ as a hypothesis,
  although the construction of the compact-valued localization family $C(t)$ uses only
  level-boundedness and lower semicontinuity of $f$ together with attainment of $\sup_{\mathbb{R}^d} g$
  when finite (`Papers.arxiv_2408_14440.prop9_exists_compact_inter_rd` in `Continuity.lean`).

## Source & Attribution

- **Title**: *A Parametric Optimization Point-Of-View of Comparison Functions*
- **Author(s)**: Assalé Adjé
- **Copyright**: Copyright © 2024 Assalé Adjé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14440 (`arXiv:2408.14440v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The paper studies generalized Hahn–Khalil comparison functions defined via parametric optimization
over sublevel and superlevel constraints of a map $g : \mathbb{R}^d \to \mathbb{R}$:
$$f^{\vee g}(s) := \sup_{g(x) \le s} f(x), \qquad
  f^{\wedge g}(s) := \inf_{s \le g(x)} f(x),$$
specializing when $g(x) = \|x\|$ to $\overline{\alpha}^f(s) = \sup_{\|y\| \le s} f(y)$ and
$\underline{\alpha}^f(s) = \inf_{s \le \|y\|} f(y)$.

All definitions, propositions, theorems, corollaries, and examples from the paper are formalized
under standard Lean axioms on `EuclideanSpace ℝ (Fin d)` and `ℝ`. Several statements in the
preprint require sharp domain or regularity hypotheses (effective parameter domains
$\{s : \inf g \le s\}$ and $\{s : s \le \sup g\}$, sublevel/superlevel boundary density, and
level-boundedness of $f$ in Corollary 2); `PositiveDefinite.lean` and `Continuity.lean` prove the
sharp amended theorems, while `Errata.lean` and `## Formalization Notes` document the
counterexamples to the unguarded statements.

## Module Map

- `Papers/arxiv_2408_14440.lean`: root umbrella importing all paper modules.
- `Papers/arxiv_2408_14440/Preliminaries.lean`: Section 2 semicontinuity criteria,
  level-boundedness and coercive attainment, set-valued hemicontinuity (Propositions 1–2),
  monotone Painlevé–Kuratowski limits, and Berge's maximum theorem (Theorem 1).
- `Papers/arxiv_2408_14440/PositiveDefinite.lean`: Sections 3.1–3.2 boundary regimes, negation
  duality, monotonicity (Proposition 3), positive definiteness characterizations on $[0, \infty)$
  (Propositions 4–8, Corollary 1, amended Corollary 2), and Example 1.
- `Papers/arxiv_2408_14440/Continuity.lean`: Section 3.3 continuity and semicontinuity theorems
  (amended Theorem 2, amended Corollary 3, Theorem 3, Proposition 9, and Corollary 4).
- `Papers/arxiv_2408_14440/Errata.lean`: formal counterexamples on $\mathbb{R}^d$ ($d \ge 1$) and
  $\mathbb{R}$ for the statement discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes`: detailed formalization notes and statement discrepancies.
