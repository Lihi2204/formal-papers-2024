# Three-Dimensional Lie Algebras Admitting Regular Semisimple Algebraic Nijenhuis Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2410.10536v1** (`arXiv:2410.10536v1`), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies below refer to the compiled LaTeX source of `arXiv:2410.10536v1`
(`main.tex`).

### 1. Displayed explicit Nijenhuis eigenbasis for $\mathfrak{b}_{3,3}$ (Section 5, `main.tex:367-374`)

- **Source statement (`arXiv:2410.10536v1`, `main.tex:367-374`)**:
  Section 5 writes as an explicit Nijenhuis eigenbasis of $\mathfrak{b}_{3,3}$
  ($[\eta_1, \eta_2] = \eta_3$, $[\eta_2, \eta_3] = \eta_1$, $[\eta_3, \eta_1] = \eta_2$):
  $$\zeta_1 = -\eta_1 + \eta_2 + \eta_3, \quad \zeta_2 = \eta_1 + \eta_2 - \eta_3, \quad \zeta_3 = 2\eta_1,$$
  stating the structure relations $[\zeta_1, \zeta_2] = \zeta_1 - \zeta_2$, $[\zeta_2, \zeta_3] = \zeta_3 - 2\zeta_2$, $[\zeta_3, \zeta_1] = -2\zeta_1 - \zeta_3$.
- **Note**:
  Because these vectors are copied from the real case $\mathfrak{a}_{3,4}$ without incorporating the factor $i$ under $\mathfrak{b}_{3,3} \simeq \mathfrak{sl}(2, \mathbb{C})$, the quadratic form $M_1^2 + M_2^2 + M_3^2$ takes value $(-2)^2 + 0^2 + (-2)^2 = 8 \neq 0$ on $\zeta_1 \times \zeta_2 = (-2, 0, -2)$ (indeed $[\zeta_1, \zeta_2] = -2\eta_1 - 2\eta_3 \notin \operatorname{span}_{\mathbb{C}}\{\zeta_1, \zeta_2\}$).
- **Lean counterexample**:
  `Papers.arxiv_2410_10536.b33_paper_displayed_triple_bracket_not_mem_span` and `Papers.arxiv_2410_10536.not_isNijenhuisEigenbasis_of_b33_paper_displayed` in `Papers/arxiv_2410_10536/ComplexClassification.lean` prove that `(-η₁ + η₂ + η₃, η₁ + η₂ - η₃, 2 η₁)` is a basis of `B33` yet `[z₁, z₂] ∉ Submodule.span ℂ {z₁, z₂}`.
- **Amended basis**:
  Applying the isomorphism $\eta_1 \mapsto i\eta_1, \eta_2 \mapsto i\eta_2, \eta_3 \mapsto \eta_3$ (`b33EquivComplexSL2Model`) yields the complex basis `b33ExampleBasis` (`ComplexClassification.lean`):
  $$\zeta_1 = -i\eta_1 + i\eta_2 + \eta_3, \quad \zeta_2 = i\eta_1 + i\eta_2 - \eta_3, \quad \zeta_3 = 2i\eta_1,$$
  which satisfies the exact displayed bracket relations $[\zeta_1, \zeta_2] = \zeta_1 - \zeta_2$, $[\zeta_2, \zeta_3] = \zeta_3 - 2\zeta_2$, and $[\zeta_3, \zeta_1] = -2\zeta_1 - \zeta_3$ (`b33ExampleBasis_bracket_01`, `b33ExampleBasis_bracket_12`, `b33ExampleBasis_bracket_20`).

### 2. Displayed explicit Nijenhuis eigenbasis for $\mathfrak{b}_{3,6}(a)$ (Section 5, `main.tex:376-383`)

- **Source statement (`arXiv:2410.10536v1`, `main.tex:376-383`)**:
  Section 5 writes as an explicit Nijenhuis eigenbasis of $\mathfrak{b}_{3,6}(a)$
  ($[\eta_1, \eta_2] = a\eta_2 + \eta_3$, $[\eta_3, \eta_1] = \eta_2 - a\eta_3$, $a \in \mathbb{C}$):
  $$\zeta_1 = \eta_1 + \eta_3, \quad \zeta_2 = \eta_1 + \eta_2, \quad \zeta_3 = \eta_2 + \eta_3,$$
  stating $[\zeta_1, \zeta_2] = (1 + a)(\zeta_2 - \zeta_1)$, $[\zeta_2, \zeta_3] = (a - 1)\zeta_3$, $[\zeta_3, \zeta_1] = (1 - a)\zeta_3$.
- **Note**:
  Here $M = \zeta_2 \times \zeta_3 = (1, -1, 1)$ satisfies $M_2^2 + M_3^2 = (-1)^2 + 1^2 = 2 \neq 0$, and $M' = \zeta_1 \times \zeta_2 = (-1, 1, 1)$ satisfies $(M'_2)^2 + (M'_3)^2 = 2 \neq 0$, so neither $[\zeta_1, \zeta_2]$ nor $[\zeta_2, \zeta_3]$ lies in the corresponding two-dimensional span for any $a \in \mathbb{C}$.
- **Lean counterexample**:
  `Papers.arxiv_2410_10536.b36_paper_displayed_triple_bracket_not_mem_span` and `Papers.arxiv_2410_10536.not_isNijenhuisEigenbasis_of_b36_paper_displayed` in `Papers/arxiv_2410_10536/ComplexClassification.lean` prove for every `a : ℂ` that `(η₁ + η₃, η₁ + η₂, η₂ + η₃)` is linearly independent yet fails the Nijenhuis eigenbasis condition on both `(z₁, z₂)` and `(z₂, z₃)`.
- **Amended basis**:
  Taking `b36ExampleBasis a` (`ComplexClassification.lean`),
  $$\zeta_1 = i\eta_1 - i\eta_3, \quad \zeta_2 = i\eta_1 + \eta_2, \quad \zeta_3 = \eta_2 - i\eta_3,$$
  gives a Nijenhuis eigenbasis of $\mathfrak{b}_{3,6}(a)$ for every $a \in \mathbb{C}$ (`isNijenhuisEigenbasis_b36ExampleBasis`) with brackets $[\zeta_1, \zeta_2] = (1 + ia)(\zeta_2 - \zeta_1)$, $[\zeta_2, \zeta_3] = (ia - 1)\zeta_3$, and $[\zeta_3, \zeta_1] = (1 - ia)\zeta_3$.

### 3. Parameter-sign symmetry in $\mathfrak{a}_{3,7}(a)$ and $\mathfrak{a}_{3,8}(b)$ (Section 2, `main.tex:153-154`)

- **Source statement (`arXiv:2410.10536v1`, `main.tex:153-154`)**:
  Section 2 writes that *"The parameters $a$ for $\mathfrak{a}_{3,7}$ and $b$ for $\mathfrak{a}_{3,8}$ are arbitrary real numbers, which for different values yield non-isomorphic Lie algebras."*
- **Note**:
  Under the change of basis $(\eta_1, \eta_2, \eta_3) \mapsto (-\eta_1, \eta_2, -\eta_3)$, the brackets satisfy $\mathfrak{a}_{3,7}(a) \simeq \mathfrak{a}_{3,7}(-a)$ and $\mathfrak{a}_{3,8}(b) \simeq \mathfrak{a}_{3,8}(-b)$ for every parameter value (distinct parameters $|a_1| \neq |a_2|$ yield non-isomorphic algebras, whereas opposite signs $a$ and $-a$ give isomorphic algebras).
- **Lean counterexample**:
  `Papers.arxiv_2410_10536.a37NegEquiv`, `Papers.arxiv_2410_10536.a38NegEquiv` (`ThreeDimAlgebras.lean`), `Papers.arxiv_2410_10536.a37_param_iso_counterexample`, and `Papers.arxiv_2410_10536.a38_param_iso_counterexample` (`RealClassification.lean`) witness `(1 : ℝ) ≠ -1` with explicit Lie isomorphisms `A37 1 ≃ₗ⁅ℝ⁆ A37 (-1)` and `A38 1 ≃ₗ⁅ℝ⁆ A38 (-1)`.

## Source & Attribution

- **Title**: *Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators*
- **Author(s)**: Zhikhareva Ekaterina Sergeevna
- **Copyright**: Copyright © 2024 Zhikhareva Ekaterina Sergeevna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10536 (`arXiv:2410.10536v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized against `arXiv:2410.10536v1` (`main.tex`).
- **Coverage**: Formalizes all definitions, theorems, examples, projective moduli descriptions, and Section 6 equivalence analyses across Sections 1–6, including proofs of the real and complex 3-dimensional Bianchi classifications (`exists_lieEquiv_realBianchi`, `exists_lieEquiv_complexBianchi`) so Theorems 2 and 3 hold for arbitrary 3-dimensional Lie algebras as well as on the explicit Bianchi lists.
- **Formalization notes**: Three minor discrepancies in `arXiv:2410.10536v1` are documented and accompanied by compiling counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2410_10536/Defs.lean) | Sections 1 & 3 | `IsAlgebraicNijenhuis` (via `LinearMap.nijenhuisTorsion`), `IsRegularSemisimple`, `IsNijenhuisEigenbasis`, Theorem 1 (`admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis`), commuting diagonal operators (`diagOp`, `commute_diagOp`), Examples 1–3 (`sokolovNijenhuisOp`, `centralExtNijenhuisOp`, nilpotent Lie algebras), `RescaleEquiv`, `AutRescaleEquiv`, `NijenhuisOpEquiv`. |
| [ThreeDimAlgebras.lean](Papers/arxiv_2410_10536/ThreeDimAlgebras.lean) | Section 2 | Uniform `Bianchi3 K S hS` 3D Lie algebra carrier, explicit Bianchi lists `A31`–`A38` and `B31`–`B36`, Lie isomorphisms to `TauCeti.heisenberg`, `LieAlgebra.Orthogonal.so`, and `LieAlgebra.SpecialLinear.sl`, parameter-sign isomorphisms (`a37NegEquiv`, `a38NegEquiv`, `b36NegEquiv`), coordinate isomorphism `lieEquivBianchi3OfBasis`. |
| [QuadraticCriterion.lean](Papers/arxiv_2410_10536/QuadraticCriterion.lean) | Sections 2, 4, 5 | Homogeneous quadratic criterion `subalgebraQuad` (`det ![α, β, ⁅α, β⁆] = 0`), cofactor duality `dualTriple`, main 3D criterion `admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad`, projective duality equivalence `projDualEquiv`, explicit quadratic forms for all Bianchi types. |
| [BianchiReduction.lean](Papers/arxiv_2410_10536/BianchiReduction.lean) | Section 2 | Change-of-basis calculus (`bianchi3ChangeOfBasis`), unimodular diagonalization via orthogonal bilinear bases (`exists_diagonal_of_skewVec_eq_zero`), and non-unimodular `2 × 2` plane-action reduction (`exists_planeAction_of_skewVec_ne_zero`). |
| [BianchiClassification.lean](Papers/arxiv_2410_10536/BianchiClassification.lean) | Section 2 | Full 3-dimensional real and complex Bianchi classification theorems `exists_lieEquiv_realBianchi` and `exists_lieEquiv_complexBianchi`. |
| [RealClassification.lean](Papers/arxiv_2410_10536/RealClassification.lean) | Sections 2 & 4 | Theorem 2 (`real_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff`), negative cases (`A32`, `A33`, `A36`, `A37`), explicit eigenbases (`a34ExampleBasis`, `isNijenhuisEigenbasis_a35`, `a38ExampleBasis`), projective moduli bijections (`a34ModuliEquivOvalTriples`, `a35ModuliEquivNonCollinearTriples`, `a38ModuliEquivLinesTriples`), and parameter counterexamples. |
| [ComplexClassification.lean](Papers/arxiv_2410_10536/ComplexClassification.lean) | Sections 2 & 5 | Theorem 3 (`complex_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff`), negative cases (`B32`, `B35`), repaired explicit eigenbases (`b33ExampleBasis`, `b36ExampleBasis`), `isNijenhuisEigenbasis_b34`, and counterexamples to the displayed Section 5 triples. |
| [Equivalence.lean](Papers/arxiv_2410_10536/Equivalence.lean) | Section 6 | Abelian equivalence (`autRescaleEquiv_of_isLieAbelian`, `nijenhuisOpEquiv_of_isLieAbelian`), universal $\mathfrak{sl}(2)$ eigenbasis bracket form (`sl2_nijenhuisEigenbasis_bracket_form`) and uniqueness (`autRescaleEquiv_sl2`, `nijenhuisOpEquiv_sl2`), non-uniqueness on type V (`exists_not_autRescaleEquiv_a35`, `exists_not_nijenhuisOpEquiv_a35`, `exists_not_autRescaleEquiv_b34`, `exists_not_nijenhuisOpEquiv_b34`). |
| [../arxiv-2410.10536.lean](Papers/arxiv_2410_10536/Umbrella.lean) | Abstract & Section 2 | Root entry point re-exporting all modules and proving `real_complex_so3_contrast` for $\mathfrak{so}(3, \mathbb{R})$ vs. $\mathfrak{so}(3, \mathbb{C})$. |
