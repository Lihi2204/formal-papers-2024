module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhikhareva Ekaterina Sergeevna,
   "Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators",
   arXiv:2410.10536, https://arxiv.org/abs/2410.10536v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10536.BianchiClassification
public import Papers.arxiv_2410_10536.BianchiReduction
public import Papers.arxiv_2410_10536.ComplexClassification
public import Papers.arxiv_2410_10536.Defs
public import Papers.arxiv_2410_10536.Equivalence
public import Papers.arxiv_2410_10536.QuadraticCriterion
public import Papers.arxiv_2410_10536.RealClassification
public import Papers.arxiv_2410_10536.ThreeDimAlgebras

/-!
# Three-Dimensional Lie Algebras Admitting Regular Semisimple Algebraic Nijenhuis Operators

Formalization of:

* Zhikhareva Ekaterina Sergeevna,
  *Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators*,
  `arXiv:2410.10536v1` (`arXiv:2410.10536`, 2024).

All definitions, intermediate constructions, theorems, examples, and moduli space descriptions are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results formalized

1. **Theorem 1** (`\label{t1}`, Sections 1 & 3; `Defs.lean`):
   `Papers.arxiv_2410_10536.admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis`,
   characterizing regular semisimple algebraic Nijenhuis operators via Nijenhuis eigenbases,
   together with commuting diagonal families (`diagOp`, `commute_diagOp`) and Examples 1–3
   (`sokolovNijenhuisOp`, `centralExtNijenhuisOp`,
   `isLieAbelian_of_isNilpotent_of_isNijenhuisEigenbasis`).
2. **Real & complex Bianchi classifications & quadratic subalgebra criterion** (Sections 2, 4, 5;
   `ThreeDimAlgebras.lean`, `QuadraticCriterion.lean`, `BianchiReduction.lean`,
   `BianchiClassification.lean`): `exists_lieEquiv_realBianchi`, `exists_lieEquiv_complexBianchi`,
   `admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad`, `projDualEquiv`.
3. **Theorem 2** (`\label{t2}`, Sections 2 & 4; `RealClassification.lean`):
   `Papers.arxiv_2410_10536.real_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff`, explicit
   Nijenhuis eigenbases for $\mathfrak{a}_{3,4}$, $\mathfrak{a}_{3,5}$, $\mathfrak{a}_{3,8}(b)$,
   and projective moduli space bijections `a34ModuliEquivOvalTriples`,
   `a35ModuliEquivNonCollinearTriples`, and `a38ModuliEquivLinesTriples`.
4. **Theorem 3** (`\label{t3}`, Sections 2 & 5; `ComplexClassification.lean`):
   `Papers.arxiv_2410_10536.complex_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff`,
   showing in particular `real_complex_so3_contrast` ($\mathfrak{so}(3, \mathbb{R})$ admits no
   Nijenhuis eigenbasis whereas $\mathfrak{so}(3, \mathbb{C})$ does), together with repaired
   explicit Nijenhuis eigenbases for $\mathfrak{b}_{3,3}$ and $\mathfrak{b}_{3,6}(a)$.
5. **Equivalence of algebraic Nijenhuis operators** (Section 6; `Equivalence.lean`):
   uniqueness up to `AutRescaleEquiv`/`NijenhuisOpEquiv` on abelian Lie algebras and
   $\mathfrak{sl}(2)$ (universal bracket form `sl2_nijenhuisEigenbasis_bracket_form`), and
   non-uniqueness on type V Lie algebras ($\mathfrak{a}_{3,5}$ and $\mathfrak{b}_{3,4}$).

## Formalization Notes

See `README.md#formalization-notes` for three statement discrepancies verified in
`arXiv:2410.10536v1` with compiling counterexamples (`a37_param_iso_counterexample`,
`a38_param_iso_counterexample`, `b33_paper_displayed_triple_bracket_not_mem_span`,
`b36_paper_displayed_triple_bracket_not_mem_span`).
-/

public section

namespace Papers.arxiv_2410_10536

/-- Real vs. complex contrast highlighted in the Abstract and Section 2 (`main.tex:45-46`,
`main.tex:236-238`): $\mathfrak{so}(3, \mathbb{R})$ does not admit a regular semisimple algebraic
Nijenhuis operator (nor a Nijenhuis eigenbasis), whereas $\mathfrak{so}(3, \mathbb{C})$ does. -/
theorem real_complex_so3_contrast :
    ¬ AdmitsRegularSemisimpleNijenhuis ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
      AdmitsRegularSemisimpleNijenhuis ℂ (LieAlgebra.Orthogonal.so (Fin 3) ℂ) :=
  ⟨not_admitsRegularSemisimpleNijenhuis_so3_real, admitsRegularSemisimpleNijenhuis_so3_complex⟩

end Papers.arxiv_2410_10536
