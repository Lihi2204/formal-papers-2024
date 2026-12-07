# Cauchy–Schwarz-Type Inequalities for Additive Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zsolt Páles and Mahmood Kamil Shihab, *Cauchy--Schwarz-type inequalities for additive functions* (`arXiv:2402.08587v1`).

## Formalization Notes

### 1. Section 4, Theorem 4.7 (`\label{TB}`, `main.tex` lines 598–606 of `arXiv:2402.08587v1`)

- **Compiled statement**: *"Let $p$ be a square free positive integer. Then there exist two discontinuous additive functions $A : \mathbb{Q}(\sqrt{p}) \to \mathbb{R}$ and $B : \mathbb{Q}(\sqrt{p}) \to \mathbb{R}$ such that the functions $A$ and $B$ fulfill the inequalities $B(x^2)B(y^2) \le A(xy)^2 \le A(x^2)A(y^2)$ and $B(x^2)B(y^2) \le B(xy)^2 \le A(x^2)A(y^2)$ for all $x, y \in \mathbb{Q}(\sqrt{p})$."*
- **Statement discrepancy at the degenerate case $p = 1$**: Under the standard number-theoretic definition of a square-free integer (not divisible by the square of any prime, equivalently every divisor $r$ with $r^2 \mid p$ is a unit), $p = 1$ is a square-free positive integer. However, when $p = 1$ the subfield $\mathbb{Q}(\sqrt{1}) \subseteq \mathbb{R}$ coincides with $\mathbb{Q}$, and every Cauchy-additive function $f : \mathbb{Q} \to \mathbb{R}$ satisfies $f(q) = q f(1)$ for all $q \in \mathbb{Q}$, which is continuous with respect to the subspace topology inherited from $\mathbb{R}$. Hence no discontinuous Cauchy-additive function $\mathbb{Q}(\sqrt{1}) \to \mathbb{R}$ exists, and in the proof (`main.tex` line 610) the decomposition $x = a + b\sqrt{1}$ with $a, b \in \mathbb{Q}$ is non-unique.
- **Formalized counterexample**: `Papers.arxiv_2402_08587.not_exists_discontinuous_isAdditive_realQuadraticSubfield_one` (in `Papers/arxiv_2402_08587/QuadraticFieldWitness.lean`, using `squarefree_one_and_pos`, `realQuadraticSubfield_one_eq_bot`, and `continuous_of_isAdditive_realQuadraticSubfield_one`).
- **Formalized statement**: Adding the explicit side condition $1 < p$ excludes the trivial case $p = 1$, ensuring $\sqrt{p}$ is irrational and the coordinate projections $A(a + b\sqrt{p}) = a$ and $B(a + b\sqrt{p}) = b\sqrt{p}$ are well-defined, Cauchy-additive, discontinuous at $1 + \sqrt{p}$, and satisfy both chains of multiplicative inequalities (`Papers.arxiv_2402_08587.exists_discontinuous_isAdditive_realQuadraticSubfield` in `Papers/arxiv_2402_08587/QuadraticFieldWitness.lean`).

## Source & Attribution

- **Title**: *Cauchy--Schwarz-type inequalities for additive functions*
- **Author(s)**: Zsolt Páles, Mahmood Kamil Shihab
- **Copyright**: Copyright © 2024 Zsolt Páles, Mahmood Kamil Shihab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08587 (`arXiv:2402.08587v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, theorem, corollary, inline identity, and counterexample across Sections 2–4 of `arXiv:2402.08587v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses. All paper-specific declarations reside in `namespace Papers.arxiv_2402_08587`.

One minor boundary condition in Section 4, Theorem 4.7 is documented in `## Formalization Notes`: under the standard convention where $p = 1$ is counted among square-free positive integers, $\mathbb{Q}(\sqrt{1}) = \mathbb{Q} \subseteq \mathbb{R}$ admits only continuous Cauchy-additive maps into $\mathbb{R}$, so Theorem 4.7 requires $1 < p$ in addition to `Squarefree p`. Both the $p = 1$ refutation and the sharp $1 < p$ existence theorem are proved.

## Section-to-Module Mapping

| Paper section (`arXiv:2402.08587v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2: *The inequality $A(x*y)^2 \le A(x*x)A(y*y)$* | `Papers/arxiv_2402_08587/DirectInequality.lean` | `IsAdditive` API; Theorem 2.1 (`\label{T1+}`: `sq_apply_mul_le_of_exists_sum_mul_self`); Theorem 2.2 (`\label{T1}`: `sq_apply_mul_le_of_isAdditive_nonUnital` on non-unital commutative rings, `eq_zero_or_nonneg_sq_or_nonpos_sq_of_sq_apply_mul_le`, and `sq_apply_mul_le_iff` on unital commutative rings); non-vacuity and sharpness witnesses on $\mathbb{R} \times \mathbb{R}$ |
| Section 3: *The inequality $A(x*x)A(y*y) \le A(x*y)^2$* | `Papers/arxiv_2402_08587/ReverseInequality.lean` | Theorem 3.1 (`\label{T3}`: `mul_apply_sq_le_of_exists_sub_mul_self`); Theorem 3.2 (`\label{T4}`: `mul_apply_sq_le_of_exists_symm_mul`); Corollary 3.3 & derivation remark (`\label{C4}`: `mul_apply_sq_le_of_leibniz`, `derivation_apply_sq_mul_le`); Theorem 3.4 (`\label{T2}`: `nonnegUnitSqSet`, `one_mem_and_mul_apply_sq_le_on_nonnegUnitSqSet_iff`, plus witness on $\mathbb{C}$); Example 3.5 (`\label{ea}`: `perturbedId_counterexample`); Example 3.6 (`\label{eco}`: `absSubOne_counterexample`) |
| Section 4 (Part 1): *Consequences of systems of Levi–Civita-type functional equations* | `Papers/arxiv_2402_08587/LeviCivitaSystems.lean` | Theorem 4.1 & identity chain (`\label{T5}`: `elliptic_leviCivita_bounds_of_exists`, `elliptic_leviCivita_identity_and_chain_of_exists`); Corollary 4.2 (`\label{C5}`: `cos_sin_double_bounds`); Corollary 4.3 (`\label{CA1}`: `mulHom_complex_re_im_bounds`); Corollary 4.4 (`\label{CA2}`: `complex_ringEquiv_re_im_isAdditive_and_bounds`); Theorem 4.5 & identity (`\label{T6}`: `hyperbolic_leviCivita_bounds_of_exists`, `hyperbolic_leviCivita_identity_of_exists`); Corollary 4.6 (`\label{C6}`: `sinh_cosh_double_bounds`) |
| Section 4 (Part 2): *Discontinuous additive functions on $\mathbb{Q}(\sqrt{p})$* | `Papers/arxiv_2402_08587/QuadraticFieldWitness.lean` | Real subfield $\mathbb{Q}(\sqrt{p}) \subseteq \mathbb{R}$ (`realQuadraticSubfield`, `mem_realQuadraticSubfield_iff`); coordinate projections `qSqrtRatPart` and `qSqrtRadPart`; amended Theorem 4.7 (`\label{TB}`: `exists_discontinuous_isAdditive_realQuadraticSubfield` and $\mathbb{Q}(\sqrt{2})$ specialization); $p = 1$ boundary refutation (`not_exists_discontinuous_isAdditive_realQuadraticSubfield_one`) |
| Paper umbrella | `Papers/arxiv_2402_08587.lean` | Re-exports all four modules above |
