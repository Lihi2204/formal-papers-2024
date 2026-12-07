# A Kannappan-sine subtraction law on semigroups (`arXiv:2401.06147v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Ahmed Jafar, Omar Ajebbar, Elhoucien Elqorachi
- **Title**: *A Kannappan-sine subtraction law on semigroups*
- **Source version**: `arXiv:2401.06147v1` (`math.GM`)
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Overview & Scope

This formalization covers all definitions, auxiliary results, preparatory reductions, main
classification theorems, topological continuity statements, and the Section 7 worked example of
`arXiv:2401.06147v1` on general semigroups $S$ equipped with an involutive semigroup automorphism
$\sigma : S \to S$ and a fixed element $z_0 \in S$:

1. **Kannappan's multiplicative functional equation** (Section 3, Proposition 3.1):
   $$f(x\,\sigma(y)\,z_0) = f(x)\,f(y) \qquad (x, y \in S).$$
2. **The Kannappan-sine subtraction law** (Sections 2, 4, 5, Theorem 5.1):
   $$f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x) \qquad (x, y \in S).$$
3. **The $\lambda$-shifted Kannappan-sine subtraction law** (Section 6, Theorem 6.1):
   $$f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x) + \lambda\,g(x\,\sigma(y)\,z_0)
   \qquad (x, y \in S,\; \lambda \in \mathbb{C}).$$
4. **Worked example on $(\mathbb{N}^+ \times \mathbb{N}^+, +)$** (Section 7, Example 7.1):
   explicit classification of exponentials, additive maps, and solutions of the Kannappan-sine
   subtraction law on the commutative semigroup $S = \mathbb{N}^+ \times \mathbb{N}^+$ (which is
   neither a group nor a monoid) with $\sigma(x, y) = (y, x)$.

All statements are formulated on canonical Mathlib and `PaperLib` carriers (`[Semigroup S]`,
`MulEquiv S S`, `MulHom S ℂ`, `LinearIndependent ℂ ![f, g]`, `TopologicalSpace S`,
`ContinuousMul S`, and `SemigroupFunctionalEquation.ebanksPsi`). Three minor inaccuracies in the
source statements are documented with verified Lean counterexamples and adjusted formulations in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Paper Statements | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–2, 5–6 (Definitions) | Equations (1.2), (1.3), (1.5), (3.1); Notation 2.4; solution families of Theorems 5.1 and 6.1 | [`Defs.lean`](Papers/arxiv_2401_06147/Defs.lean) | `shiftMulSq`, `IsKannappanMulEq`, `IsKannappanSineSubEq`, `IsKannappanSineSubVariantEq`, `KannappanSineSubSol1`..`7`, `KannappanSineSubVariantSol1`..`8` |
| Section 2 & Section 3 | Lemmas 2.1, 2.2, 2.3; Proposition 3.1 | [`Auxiliary.lean`](Papers/arxiv_2401_06147/Auxiliary.lean) | `lemma_2_1`, `lemma_2_2`, `lemma_2_3_a`, `lemma_2_3_b`, `prop_3_1_i`, `prop_3_1_ii`, `prop_3_1` |
| Section 4 | Lemmas 4.1, 4.3, 4.4 (see naming note below) | [`Preparatory.lean`](Papers/arxiv_2401_06147/Preparatory.lean) | `lemma_4_1`, `lemma_4_2` (Lemma 4.3), `lemma_4_3_i` / `lemma_4_3_ii` (Lemma 4.4), `sineSub_of_case1`, `sineSub_of_subcase2_1`, `sineSub_of_subcase2_2` |
| Section 5 & Section 6 | Theorem 5.1; Theorem 6.1 | [`MainResults.lean`](Papers/arxiv_2401_06147/MainResults.lean) | `theorem_5_1_sufficiency`, `theorem_5_1_necessity`, `theorem_5_1`, `theorem_5_1_continuous`, `theorem_6_1_sufficiency`, `theorem_6_1_necessity`, `theorem_6_1`, `theorem_6_1_continuous` |
| Section 7 | Example 7.1 (including Equation (7.1)) | [`Example.lean`](Papers/arxiv_2401_06147/Example.lean) | `ExampleSemigroup`, `exampleSemigroup_not_monoid`, `exampleSigma`, `mem_shiftMulSq_exampleSemigroup_iff`, `example_exponential_classification`, `example_addHom_classification`, `example_7_1_family4_impossible_of_diff_one`, `example_7_1_classification_of_diff_one` |
| Formalization notes | Counterexamples for Theorems 5.1(7), 6.1(6), 6.1(8), and Example 7.1 | [`Errata.lean`](Papers/arxiv_2401_06147/Errata.lean) | `erratum_1_thm5_1_family7_A_zero_counterexample`, `erratum_2_thm6_1_family6_beta_vs_delta`, `erratum_3_example_7_1_family4_diff_two` |
| Root Re-export | All sections | [`../arxiv_2401_06147.lean`](Papers/arxiv_2401_06147/) | Re-exports all modules above |

**Naming note (`Preparatory.lean`):** In Section 4 of the compiled LaTeX source, Remark 4.2 shares
the theorem counter with the lemmas, so the second and third lemmas compile as **Lemma 4.3** and
**Lemma 4.4**. In `Preparatory.lean`, these declarations are named `lemma_4_2` (corresponding to
compiled Lemma 4.3) and `lemma_4_3_i` / `lemma_4_3_ii` (corresponding to compiled Lemma 4.4).

Shared semigroup sine addition and subtraction prerequisites (Ebanks's extension $\Psi_{A\chi, \rho}$,
classification of the sine subtraction law on semigroups, and automatic continuity lemmas) are
formalized in
[`PaperLib/Analysis/FunctionalEquation/SemigroupSineSubtraction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FunctionalEquation/SemigroupSineSubtraction.lean).

## Formalization Notes

The notes below record discrepancies between the compiled LaTeX statements in `arXiv:2401.06147v1`
(`kannappan_sine_sub.tex`) and the mathematically exact statements verified in Lean 4, together
with compiling counterexamples on genuine carriers in [`Errata.lean`](Papers/arxiv_2401_06147/Errata.lean).

### 1. Non-zero requirement on $A$ in Theorem 5.1(7) and Theorem 6.1(8)

- **Source location**: `arXiv:2401.06147v1`, `kannappan_sine_sub.tex`, Theorem 5.1(7) (lines 389–397)
  and Theorem 6.1(8) (lines 605–613).
- **Note**: Both solution families stipulate *"a non-zero additive function
  $A : S \setminus I_\chi \longrightarrow \mathbb{C}$"*. However, in the authors' own proof of
  Theorem 5.1, Subcase 2.1(ii) (lines 480–492) yields solutions of the form
  $f = \Psi_{A\chi, \rho}$ and $g = \frac{1}{\delta}(\chi + c \Psi_{A\chi, \rho})$ with
  $\alpha = 0$ and $\Psi_{A\chi, \rho} \neq 0$, where $A$ can vanish identically on
  $S \setminus I_\chi$ provided $\rho \neq 0$ on $P_\chi$.
- **Counterexample**: [`erratum_1_thm5_1_family7_A_zero_counterexample`](Papers/arxiv_2401_06147/Errata.lean) constructs a
  4-element commutative monoid $S = \{1, 0_a, 0_b, \mathbf{0}\}$ with involutive automorphism
  $\sigma(0_a) = 0_b$, $\sigma(0_b) = 0_a$, $\sigma(1) = 1$, $\sigma(\mathbf{0}) = \mathbf{0}$,
  and $z_0 = 1$. Taking $\chi(1) = 1$, $\chi(0_a) = \chi(0_b) = \chi(\mathbf{0}) = 0$, $A = 0$,
  and $\rho(0_a) = 1, \rho(0_b) = -1, \rho(\mathbf{0}) = 0$, the pair
  $(f, g) = (\Psi_{A\chi, \rho}, \chi)$ is linearly independent and solves the Kannappan-sine
  subtraction law with $A = 0$ identically, so it is excluded if $A \neq 0$ is required.
- **Formalized statement**: Replace *"a non-zero additive function $A$"* by the condition
  $\Psi_{A\chi, \rho} \neq 0$ (`ebanksPsi χ A ρ ≠ 0`), as formalized in `KannappanSineSubSol7` and
  `KannappanSineSubVariantSol8`.

### 2. Typographical parameter $\beta$ instead of $\delta$ in Theorem 6.1(6)

- **Source location**: `arXiv:2401.06147v1`, `kannappan_sine_sub.tex`, Theorem 6.1(6) (lines 590–596).
- **Note**: Line 595 prints
  $$f = (\alpha + \lambda)\frac{\chi + \chi \circ \sigma}{2\delta} + [c(\alpha + \lambda) + 2b\beta]\frac{\chi - \chi \circ \sigma}{2\delta},$$
  introducing an unbound symbol $\beta$ instead of $\delta$ (compare Theorem 5.1(5) at line 365,
  where the corresponding term is $(\alpha c + 2b\delta)$).
- **Counterexample**: [`erratum_2_thm6_1_family6_beta_vs_delta`](Papers/arxiv_2401_06147/Errata.lean) verifies on
  $(\mathbb{Z}, +)$ with $\sigma(n) = -n$, $z_0 = 1$, $\lambda = 1$, $\chi(n) = 2^n$, and
  $(\alpha, \delta, b, c) = (-9/2, 5/4, 3, 0)$ that the expression with $2b\delta = 15/2$ satisfies
  the $\lambda$-shifted Kannappan-sine subtraction law, whereas substituting $\beta = 1$ into the
  printed formula violates the equation at $(x, y) = (0, 0)$.
- **Formalized statement**: Replace $2b\beta$ by $2b\delta$, giving
  $[c(\alpha + \lambda) + 2b\delta]\frac{\chi - \chi \circ \sigma}{2\delta}$, as formalized in
  `KannappanSineSubVariantSol6`.

### 3. Elimination of family (4) in Section 7 Example 7.1 requires $|s_0 - t_0| = 1$

- **Source location**: `arXiv:2401.06147v1`, `kannappan_sine_sub.tex`, Section 7, Example 7.1
  (lines 683–685).
- **Note**: For $S = \mathbb{N}^+ \times \mathbb{N}^+$ with $\sigma(x, y) = (y, x)$,
  $z_0 = (s_0, t_0)$, and $\chi(x, y) = a_1^x a_2^y$ ($a_1, a_2 \in \mathbb{C}^*$), line 683 states:
  *"For $s_0 \neq t_0$, the constraint $\chi \circ \sigma(z_0) = \chi(z_0)$, in the solution family
  (4) of Theorem 5.1, implies that $a_1 = a_2$"*. From $a_1^{s_0} a_2^{t_0} = a_2^{s_0} a_1^{t_0}$,
  one obtains $(a_1 / a_2)^{s_0 - t_0} = 1$, which forces $a_1 = a_2$ when $|s_0 - t_0| = 1$, but
  allows $a_1 / a_2$ to be any non-trivial $|s_0 - t_0|$-th root of unity whenever $|s_0 - t_0| \ge 2$.
- **Counterexample**: [`erratum_3_example_7_1_family4_diff_two`](Papers/arxiv_2401_06147/Errata.lean) takes
  $z_0 = (1, 3)$ ($s_0 = 1 \neq 3 = t_0$) and $(a_1, a_2) = (1, -1)$ on
  `Multiplicative (ℕ+ × ℕ+)`, producing a linearly independent solution pair $(f, g)$ in family (4)
  with $\chi \circ \sigma \neq \chi$.
- **Formalized statement**: Family (4) is excluded when $|s_0 - t_0| = 1$
  (`example_7_1_family4_impossible_of_diff_one`); for general $s_0 \neq t_0$, family (4) occurs
  precisely when $(a_1 / a_2)^{s_0 - t_0} = 1$ with $a_1 \neq a_2$ and
  $\beta = (a_1^{s_0} a_2^{t_0})^{-1}$.

## Source & Attribution

- **Title**: *A Kannappan-sine subtraction law on semigroups*
- **Author(s)**: Ahmed Jafar, Omar Ajebbar, Elhoucien Elqorachi
- **Copyright**: Copyright © 2023 Ahmed Jafar, Omar Ajebbar, Elhoucien Elqorachi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06147 (`arXiv:2401.06147v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
