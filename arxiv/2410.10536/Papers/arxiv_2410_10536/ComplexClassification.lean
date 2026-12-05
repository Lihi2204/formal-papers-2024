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
public import Papers.arxiv_2410_10536.QuadraticCriterion

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of 3-Dimensional Complex Lie Algebras Admitting Nijenhuis Eigenbases

Formalizes Theorem 3 (`\label{t3}`, Section 2 and Section 5) of:

* Zhikhareva Ekaterina Sergeevna,
  *Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators*,
  `arXiv:2410.10536` (2024).

Using the quadratic subalgebra criterion (`QuadraticCriterion.lean`) and the full complex Bianchi
classification (`BianchiClassification.lean`), we prove that among the non-abelian 3-dimensional
complex Lie algebras, precisely $\mathfrak{b}_{3,3} \simeq \mathfrak{so}(3, \mathbb{C}) \simeq
\mathfrak{sl}(2, \mathbb{C})$, $\mathfrak{b}_{3,4}$, and $\mathfrak{b}_{3,6}(a)$ ($a \in
\mathbb{C}$) admit a Nijenhuis eigenbasis (equivalently, a regular semisimple algebraic Nijenhuis
operator), whereas $\mathfrak{b}_{3,2} \simeq \mathfrak{heis}_3(\mathbb{C})$ and
$\mathfrak{b}_{3,5}$ do not.

We also supply explicit repaired Nijenhuis eigenbases `b33ExampleBasis` and `b36ExampleBasis`
together with compiling counterexamples `b33_paper_displayed_triple_bracket_not_mem_span` and
`b36_paper_displayed_triple_bracket_not_mem_span` showing that the real-coefficient vectors
displayed in Section 5 of `arXiv:2410.10536v1` are bases of $\mathfrak{b}_{3,3}$ and
$\mathfrak{b}_{3,6}(a)$ yet fail to be Nijenhuis eigenbases.

## Main declarations

* `Papers.arxiv_2410_10536.not_admitsNijenhuisEigenbasis_b32`,
  `Papers.arxiv_2410_10536.not_admitsNijenhuisEigenbasis_heisenberg_complex`,
  `Papers.arxiv_2410_10536.not_admitsNijenhuisEigenbasis_b35`: negative admissibility results.
* `Papers.arxiv_2410_10536.b33ExampleBasis`,
  `Papers.arxiv_2410_10536.isNijenhuisEigenbasis_b33ExampleBasis`,
  `Papers.arxiv_2410_10536.admitsNijenhuisEigenbasis_b33`,
  `Papers.arxiv_2410_10536.admitsNijenhuisEigenbasis_so3_complex`,
  `Papers.arxiv_2410_10536.admitsNijenhuisEigenbasis_sl2_complex`: explicit Nijenhuis
  eigenbasis and admissibility for $\mathfrak{b}_{3,3} \simeq \mathfrak{so}(3, \mathbb{C}) \simeq
  \mathfrak{sl}(2, \mathbb{C})$.
* `Papers.arxiv_2410_10536.bracket_mem_span_pair_b34`,
  `Papers.arxiv_2410_10536.isNijenhuisEigenbasis_b34`,
  `Papers.arxiv_2410_10536.admitsNijenhuisEigenbasis_b34`: every basis of $\mathfrak{b}_{3,4}$
  is a Nijenhuis eigenbasis.
* `Papers.arxiv_2410_10536.b36ExampleBasis`,
  `Papers.arxiv_2410_10536.isNijenhuisEigenbasis_b36ExampleBasis`,
  `Papers.arxiv_2410_10536.admitsNijenhuisEigenbasis_b36`: explicit Nijenhuis eigenbasis and
  admissibility for $\mathfrak{b}_{3,6}(a)$.
* `Papers.arxiv_2410_10536.complex_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff`,
  `Papers.arxiv_2410_10536.complex_nonabelian_threeDim_admitsRegularSemisimpleNijenhuis_iff`:
  Theorem 3 for arbitrary 3-dimensional non-abelian complex Lie algebras.
* `Papers.arxiv_2410_10536.b33_paper_displayed_triple_bracket_not_mem_span`,
  `Papers.arxiv_2410_10536.b36_paper_displayed_triple_bracket_not_mem_span`: compiling
  counterexamples for the displayed Section 5 basis formulas in `arXiv:2410.10536v1`.

## Source correspondence

* Section 2 (`main.tex:215-239`), Theorem 3 (`\label{t3}`, `main.tex:229-231`):
  `complex_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff`,
  `complex_nonabelian_threeDim_admitsRegularSemisimpleNijenhuis_iff`,
  `admitsNijenhuisEigenbasis_so3_complex`, `admitsNijenhuisEigenbasis_sl2_complex`.
* Section 5 (`\label{sec5}`, `main.tex:344-387`): quadratic-criterion proofs for
  $\mathfrak{b}_{3,2}$–$\mathfrak{b}_{3,6}$ and explicit Nijenhuis eigenbases.

## Formalization Notes

See `README.md#formalization-notes` for the Section 5 (`arXiv:2410.10536v1`,
`main.tex:367-383`) displayed basis formulas for $\mathfrak{b}_{3,3}$ and $\mathfrak{b}_{3,6}(a)$,
witnessed by `b33_paper_displayed_triple_bracket_not_mem_span` and
`b36_paper_displayed_triple_bracket_not_mem_span`.
-/

public section

namespace Papers.arxiv_2410_10536

open Matrix
open scoped Matrix

/-! ### 1. Private Helpers for 3-Dimensional Complex Bases and Abelianness -/

private noncomputable def bianchi3BasisOfDetNeZero {S : Matrix (Fin 3) (Fin 3) ℂ}
    {hS : IsJacobiMatrix S} (v : Fin 3 → Fin 3 → ℂ)
    (hdet : Matrix.det (Matrix.of v) ≠ 0) :
    Module.Basis (Fin 3) ℂ (Bianchi3 ℂ S hS) :=
  (basisOfLinearIndependentOfCardEqFinrank
    ((linearIndependent_fin3_iff_det_ne_zero v).mpr hdet)
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])).map Bianchi3.equivFun.symm

private theorem bianchi3BasisOfDetNeZero_apply {S : Matrix (Fin 3) (Fin 3) ℂ}
    {hS : IsJacobiMatrix S} (v : Fin 3 → Fin 3 → ℂ)
    (hdet : Matrix.det (Matrix.of v) ≠ 0) (i : Fin 3) :
    bianchi3BasisOfDetNeZero (hS := hS) v hdet i = ⟨v i⟩ := by
  simp [bianchi3BasisOfDetNeZero]

private theorem admitsNijenhuisEigenbasis_of_fin3_basis
    {S : Matrix (Fin 3) (Fin 3) ℂ} {hS : IsJacobiMatrix S}
    (b : Module.Basis (Fin 3) ℂ (Bianchi3 ℂ S hS)) (hb : IsNijenhuisEigenbasis b) :
    AdmitsNijenhuisEigenbasis ℂ (Bianchi3 ℂ S hS) := by
  have hdim : Module.finrank ℂ (Bianchi3 ℂ S hS) = 3 := Bianchi3.finrank_eq_three
  rw [admitsNijenhuisEigenbasis_def]
  refine ⟨b.reindex (finCongr hdim.symm), ?_⟩
  rw [isNijenhuisEigenbasis_def] at hb ⊢
  intro i j
  simpa [Module.Basis.reindex_apply] using
    hb ((finCongr hdim.symm).symm i) ((finCongr hdim.symm).symm j)

private theorem isLieAbelian_of_lieEquiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') [IsLieAbelian L'] : IsLieAbelian L where
  trivial x y := e.injective (by simp [trivial_lie_zero])

private theorem linearIndependent_pair_of_fin3 {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {u v w : V}
    (h : LinearIndependent K ![u, v, w]) (i j : Fin 3) (hij : i ≠ j) :
    LinearIndependent K ![![u, v, w] i, ![u, v, w] j] := by
  have hinj : Function.Injective (fun m : Fin 2 ↦ if m = 0 then i else j) := by
    intro m₁ m₂ hm
    fin_cases m₁ <;> fin_cases m₂
    · rfl
    · exact absurd hm hij
    · exact absurd hm.symm hij
    · rfl
  convert h.comp (fun m : Fin 2 ↦ if m = 0 then i else j) hinj using 1
  ext m
  fin_cases m <;> rfl

/-! ### 2. Negative Admissibility Results: $\mathfrak{b}_{3,2}$ and $\mathfrak{b}_{3,5}$ -/

section NegativeCases

/-- $\mathfrak{b}_{3,2}$ (the 3-dimensional complex Heisenberg Lie algebra) does not admit a
Nijenhuis eigenbasis (Section 5, `main.tex:354`: equation `\eqref{xt1}` reduces to $M_1^2 = 0$,
which has no three linearly independent solutions). -/
theorem not_admitsNijenhuisEigenbasis_b32 : ¬ AdmitsNijenhuisEigenbasis ℂ B32 := by
  rw [admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad]
  rintro ⟨M, hMli, hMq⟩
  have hM0 : ∀ k : Fin 3, M k 0 = 0 := fun k ↦ by
    have hk := hMq k
    rw [subalgebraQuad_matHeis] at hk
    exact sq_eq_zero_iff.mp hk
  have hdet : Matrix.det (Matrix.of M) = 0 := by
    rw [Matrix.det_fin_three]
    simp [hM0]
  exact (linearIndependent_fin3_iff_det_ne_zero M).mp hMli hdet

/-- $\mathfrak{b}_{3,2}$ does not admit a regular semisimple algebraic Nijenhuis operator. -/
theorem not_admitsRegularSemisimpleNijenhuis_b32 :
    ¬ AdmitsRegularSemisimpleNijenhuis ℂ B32 := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex]
  exact not_admitsNijenhuisEigenbasis_b32

/-- The canonical 3-dimensional complex Heisenberg Lie algebra `TauCeti.heisenberg ℂ` does not
admit a Nijenhuis eigenbasis. -/
theorem not_admitsNijenhuisEigenbasis_heisenberg_complex :
    ¬ AdmitsNijenhuisEigenbasis ℂ (TauCeti.heisenberg ℂ) := by
  rw [← admitsNijenhuisEigenbasis_congr b32EquivHeisenberg]
  exact not_admitsNijenhuisEigenbasis_b32

/-- `TauCeti.heisenberg ℂ` does not admit a regular semisimple algebraic Nijenhuis operator. -/
theorem not_admitsRegularSemisimpleNijenhuis_heisenberg_complex :
    ¬ AdmitsRegularSemisimpleNijenhuis ℂ (TauCeti.heisenberg ℂ) := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex]
  exact not_admitsNijenhuisEigenbasis_heisenberg_complex

/-- $\mathfrak{b}_{3,5}$ (Bianchi Type IV over $\mathbb{C}$) does not admit a Nijenhuis
eigenbasis (Section 5, `main.tex:357`: equation `\eqref{xt1}` reduces to $M_3^2 = 0$, which has no
three linearly independent solutions). -/
theorem not_admitsNijenhuisEigenbasis_b35 : ¬ AdmitsNijenhuisEigenbasis ℂ B35 := by
  rw [admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad]
  rintro ⟨M, hMli, hMq⟩
  have hM2 : ∀ k : Fin 3, M k 2 = 0 := fun k ↦ by
    have hk := hMq k
    rw [subalgebraQuad_matTypeIV] at hk
    exact sq_eq_zero_iff.mp hk
  have hdet : Matrix.det (Matrix.of M) = 0 := by
    rw [Matrix.det_fin_three]
    simp [hM2]
  exact (linearIndependent_fin3_iff_det_ne_zero M).mp hMli hdet

/-- $\mathfrak{b}_{3,5}$ does not admit a regular semisimple algebraic Nijenhuis operator. -/
theorem not_admitsRegularSemisimpleNijenhuis_b35 :
    ¬ AdmitsRegularSemisimpleNijenhuis ℂ B35 := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex]
  exact not_admitsNijenhuisEigenbasis_b35

end NegativeCases

/-! ### 3. Positive Admissibility Results and Explicit Nijenhuis Eigenbases -/

section PositiveCases

/-! #### 3.1. $\mathfrak{b}_{3,1}$ (Abelian) -/

/-- $\mathfrak{b}_{3,1}$ (3-dimensional complex abelian Lie algebra) admits a Nijenhuis
eigenbasis. -/
theorem admitsNijenhuisEigenbasis_b31 : AdmitsNijenhuisEigenbasis ℂ B31 :=
  admitsNijenhuisEigenbasis_of_fin3_basis (Bianchi3.stdBasis : Module.Basis (Fin 3) ℂ B31)
    (isNijenhuisEigenbasis_of_isLieAbelian (Bianchi3.stdBasis : Module.Basis (Fin 3) ℂ B31))

/-- $\mathfrak{b}_{3,1}$ admits a regular semisimple algebraic Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_b31 : AdmitsRegularSemisimpleNijenhuis ℂ B31 :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex.mpr
    admitsNijenhuisEigenbasis_b31

/-! #### 3.2. $\mathfrak{b}_{3,3} \simeq \mathfrak{so}(3, \mathbb{C}) \simeq
\mathfrak{sl}(2, \mathbb{C})$ -/

/-- Three linearly independent complex solutions to the $\mathfrak{b}_{3,3}$ quadratic equation
$M_1^2 + M_2^2 + M_3^2 = 0$ (Section 5, `main.tex:361-362`). -/
theorem exists_linearIndependent_subalgebraQuad_b33 :
    ∃ M : Fin 3 → Fin 3 → ℂ, LinearIndependent ℂ M ∧
      ∀ k : Fin 3, subalgebraQuad (matSO3 ℂ) (M k) = 0 := by
  let M : Fin 3 → Fin 3 → ℂ := ![![1, Complex.I, 0], ![1, 0, Complex.I], ![0, 1, Complex.I]]
  refine ⟨M, ?_, ?_⟩
  · rw [linearIndependent_fin3_iff_det_ne_zero]
    have hval : Matrix.det (Matrix.of M) = 1 - Complex.I := by
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -hI
    rw [hval]
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  · intro k
    rw [subalgebraQuad_matSO3]
    fin_cases k <;> simp [M, Complex.I_sq]

private def b33ExampleMat : Fin 3 → Fin 3 → ℂ :=
  ![![-Complex.I, Complex.I, 1], ![Complex.I, Complex.I, -1], ![2 * Complex.I, 0, 0]]

private theorem det_b33ExampleMat_ne_zero :
    Matrix.det (Matrix.of b33ExampleMat) ≠ 0 := by
  have hval : Matrix.det (Matrix.of b33ExampleMat) = (4 : ℂ) := by
    rw [Matrix.det_fin_three]
    simp only [b33ExampleMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -4 * hI
  rw [hval]
  norm_num

/-- Repaired explicit Nijenhuis eigenbasis of $\mathfrak{b}_{3,3}$ (Section 5, `main.tex:367-374`):
$$\zeta_1 = -i\eta_1 + i\eta_2 + \eta_3, \quad
  \zeta_2 = i\eta_1 + i\eta_2 - \eta_3, \quad
  \zeta_3 = 2i\eta_1.$$
Obtained from the $\mathfrak{a}_{3,4}$ Nijenhuis eigenbasis via the complex Lie isomorphism
$\mathfrak{b}_{3,3} \simeq \mathfrak{sl}(2, \mathbb{C})$, it satisfies the exact bracket relations
displayed in Section 5 (`main.tex:373`). -/
noncomputable def b33ExampleBasis : Module.Basis (Fin 3) ℂ B33 :=
  bianchi3BasisOfDetNeZero b33ExampleMat det_b33ExampleMat_ne_zero

/-- First basis vector of `b33ExampleBasis`: `ζ₁ = -I η₁ + I η₂ + η₃`. -/
@[simp]
theorem b33ExampleBasis_zero : b33ExampleBasis 0 = ⟨![-Complex.I, Complex.I, 1]⟩ :=
  bianchi3BasisOfDetNeZero_apply b33ExampleMat det_b33ExampleMat_ne_zero 0

/-- Second basis vector of `b33ExampleBasis`: `ζ₂ = I η₁ + I η₂ - η₃`. -/
@[simp]
theorem b33ExampleBasis_one : b33ExampleBasis 1 = ⟨![Complex.I, Complex.I, -1]⟩ :=
  bianchi3BasisOfDetNeZero_apply b33ExampleMat det_b33ExampleMat_ne_zero 1

/-- Third basis vector of `b33ExampleBasis`: `ζ₃ = 2 I η₁`. -/
@[simp]
theorem b33ExampleBasis_two : b33ExampleBasis 2 = ⟨![2 * Complex.I, 0, 0]⟩ :=
  bianchi3BasisOfDetNeZero_apply b33ExampleMat det_b33ExampleMat_ne_zero 2

/-- Standard-basis expansion of `b33ExampleBasis 0`. -/
theorem b33ExampleBasis_zero_eq_stdBasis :
    b33ExampleBasis 0 =
      (-Complex.I) • (Bianchi3.stdBasis 0 : B33) +
      Complex.I • (Bianchi3.stdBasis 1 : B33) +
      (Bianchi3.stdBasis 2 : B33) := by
  ext i
  fin_cases i <;> simp

/-- Standard-basis expansion of `b33ExampleBasis 1`. -/
theorem b33ExampleBasis_one_eq_stdBasis :
    b33ExampleBasis 1 =
      Complex.I • (Bianchi3.stdBasis 0 : B33) +
      Complex.I • (Bianchi3.stdBasis 1 : B33) -
      (Bianchi3.stdBasis 2 : B33) := by
  ext i
  fin_cases i <;> simp

/-- Standard-basis expansion of `b33ExampleBasis 2`. -/
theorem b33ExampleBasis_two_eq_stdBasis :
    b33ExampleBasis 2 = (2 * Complex.I) • (Bianchi3.stdBasis 0 : B33) := by
  ext i
  fin_cases i <;> simp

/-- Exact Section 5 bracket relation (`main.tex:373`): `[ζ₁, ζ₂] = ζ₁ - ζ₂`. -/
theorem b33ExampleBasis_bracket_01 :
    ⁅b33ExampleBasis 0, b33ExampleBasis 1⁆ = b33ExampleBasis 0 - b33ExampleBasis 1 := by
  ext i
  fin_cases i <;>
    simp [Bianchi3.val_bracket, matSO3_def, cross_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- Exact Section 5 bracket relation (`main.tex:373`): `[ζ₂, ζ₃] = ζ₃ - 2 ζ₂`. -/
theorem b33ExampleBasis_bracket_12 :
    ⁅b33ExampleBasis 1, b33ExampleBasis 2⁆ = b33ExampleBasis 2 - (2 : ℂ) • b33ExampleBasis 1 := by
  ext i
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases i <;>
    simp [Bianchi3.val_bracket, matSO3_def, cross_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  linear_combination -2 * hI

/-- Exact Section 5 bracket relation (`main.tex:373`): `[ζ₃, ζ₁] = -2 ζ₁ - ζ₃`. -/
theorem b33ExampleBasis_bracket_20 :
    ⁅b33ExampleBasis 2, b33ExampleBasis 0⁆ =
      (-2 : ℂ) • b33ExampleBasis 0 - b33ExampleBasis 2 := by
  ext i
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases i <;>
    simp [Bianchi3.val_bracket, matSO3_def, cross_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  linear_combination 2 * hI

/-- `b33ExampleBasis` is a Nijenhuis eigenbasis of $\mathfrak{b}_{3,3}$. -/
theorem isNijenhuisEigenbasis_b33ExampleBasis : IsNijenhuisEigenbasis b33ExampleBasis := by
  rw [isNijenhuisEigenbasis_iff_lt]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
    (try exact absurd hij (by decide))
  · refine ⟨1, -1, ?_⟩
    rw [b33ExampleBasis_bracket_01]
    simp [sub_eq_add_neg]
  · refine ⟨2, 1, ?_⟩
    rw [← lie_skew, b33ExampleBasis_bracket_20]
    simp only [neg_smul, one_smul, sub_eq_add_neg]
    abel
  · refine ⟨-2, 1, ?_⟩
    rw [b33ExampleBasis_bracket_12]
    simp only [neg_smul, one_smul, sub_eq_add_neg]
    abel

/-- $\mathfrak{b}_{3,3}$ admits a Nijenhuis eigenbasis. -/
theorem admitsNijenhuisEigenbasis_b33 : AdmitsNijenhuisEigenbasis ℂ B33 :=
  admitsNijenhuisEigenbasis_of_fin3_basis b33ExampleBasis isNijenhuisEigenbasis_b33ExampleBasis

/-- $\mathfrak{b}_{3,3}$ admits a regular semisimple algebraic Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_b33 : AdmitsRegularSemisimpleNijenhuis ℂ B33 :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex.mpr
    admitsNijenhuisEigenbasis_b33

/-- $\mathfrak{so}(3, \mathbb{C})$ admits a Nijenhuis eigenbasis (`main.tex:237-238`). -/
theorem admitsNijenhuisEigenbasis_so3_complex :
    AdmitsNijenhuisEigenbasis ℂ (LieAlgebra.Orthogonal.so (Fin 3) ℂ) :=
  (admitsNijenhuisEigenbasis_congr b33EquivSo3).mp admitsNijenhuisEigenbasis_b33

/-- $\mathfrak{so}(3, \mathbb{C})$ admits a regular semisimple algebraic Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_so3_complex :
    AdmitsRegularSemisimpleNijenhuis ℂ (LieAlgebra.Orthogonal.so (Fin 3) ℂ) :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex.mpr
    admitsNijenhuisEigenbasis_so3_complex

/-- $\mathfrak{sl}(2, \mathbb{C})$ admits a Nijenhuis eigenbasis. -/
theorem admitsNijenhuisEigenbasis_sl2_complex :
    AdmitsNijenhuisEigenbasis ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  (admitsNijenhuisEigenbasis_congr b33EquivSl2).mp admitsNijenhuisEigenbasis_b33

/-- $\mathfrak{sl}(2, \mathbb{C})$ admits a regular semisimple algebraic Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_sl2_complex :
    AdmitsRegularSemisimpleNijenhuis ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex.mpr
    admitsNijenhuisEigenbasis_sl2_complex

/-! #### 3.3. $\mathfrak{b}_{3,4}$ (Every Basis is a Nijenhuis Eigenbasis) -/

/-- In $\mathfrak{b}_{3,4}$, every bracket lies in the linear span of its arguments:
`⁅u, v⁆ = (-v.val 0) • u + (u.val 0) • v`. -/
theorem bracket_eq_smul_add_smul_b34 (u v : B34) :
    ⁅u, v⁆ = (-v.val 0) • u + (u.val 0) • v := by
  ext i
  fin_cases i <;>
    simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct] <;>
    ring

/-- Every pair of vectors in $\mathfrak{b}_{3,4}$ has bracket in its span. -/
theorem bracket_mem_span_pair_b34 (u v : B34) :
    ⁅u, v⁆ ∈ Submodule.span ℂ ({u, v} : Set B34) := by
  rw [Submodule.mem_span_pair]
  exact ⟨-v.val 0, u.val 0, (bracket_eq_smul_add_smul_b34 u v).symm⟩

/-- Every basis of $\mathfrak{b}_{3,4}$ is a Nijenhuis eigenbasis (Section 5, `main.tex:356`:
equation `\eqref{xt1}` imposes no condition). -/
theorem isNijenhuisEigenbasis_b34 (b : Module.Basis (Fin 3) ℂ B34) :
    IsNijenhuisEigenbasis b := by
  rw [isNijenhuisEigenbasis_def]
  intro i j
  exact bracket_mem_span_pair_b34 (b i) (b j)

/-- $\mathfrak{b}_{3,4}$ admits a Nijenhuis eigenbasis. -/
theorem admitsNijenhuisEigenbasis_b34 : AdmitsNijenhuisEigenbasis ℂ B34 :=
  admitsNijenhuisEigenbasis_of_fin3_basis Bianchi3.stdBasis
    (isNijenhuisEigenbasis_b34 Bianchi3.stdBasis)

/-- $\mathfrak{b}_{3,4}$ admits a regular semisimple algebraic Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_b34 : AdmitsRegularSemisimpleNijenhuis ℂ B34 :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex.mpr
    admitsNijenhuisEigenbasis_b34

/-! #### 3.4. $\mathfrak{b}_{3,6}(a)$ -/

/-- Three linearly independent complex solutions to the $\mathfrak{b}_{3,6}(a)$ quadratic equation
$M_2^2 + M_3^2 = 0$ (Section 5, `main.tex:361-362`). -/
theorem exists_linearIndependent_subalgebraQuad_b36 (a : ℂ) :
    ∃ M : Fin 3 → Fin 3 → ℂ, LinearIndependent ℂ M ∧
      ∀ k : Fin 3, subalgebraQuad (matTypeVII a) (M k) = 0 := by
  let M : Fin 3 → Fin 3 → ℂ := ![![1, 0, 0], ![0, 1, Complex.I], ![0, 1, -Complex.I]]
  refine ⟨M, ?_, ?_⟩
  · rw [linearIndependent_fin3_iff_det_ne_zero]
    have hval : Matrix.det (Matrix.of M) = -2 * Complex.I := by
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hval]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  · intro k
    rw [subalgebraQuad_matTypeVII]
    fin_cases k <;> simp [M, Complex.I_sq]

private def b36ExampleMat : Fin 3 → Fin 3 → ℂ :=
  ![![Complex.I, 0, -Complex.I], ![Complex.I, 1, 0], ![0, 1, -Complex.I]]

private theorem det_b36ExampleMat_ne_zero :
    Matrix.det (Matrix.of b36ExampleMat) ≠ 0 := by
  have hval : Matrix.det (Matrix.of b36ExampleMat) = (2 : ℂ) := by
    rw [Matrix.det_fin_three]
    simp only [b36ExampleMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -2 * hI
  rw [hval]
  norm_num

/-- Repaired explicit Nijenhuis eigenbasis of $\mathfrak{b}_{3,6}(a)$ for every $a \in \mathbb{C}$:
$$\zeta_1 = i\eta_1 - i\eta_3, \quad \zeta_2 = i\eta_1 + \eta_2, \quad \zeta_3 = \eta_2 - i\eta_3.$$
Its bracket relations are
$[\zeta_1, \zeta_2] = (1 + ia)(\zeta_2 - \zeta_1)$,
$[\zeta_2, \zeta_3] = (ia - 1)\zeta_3$, and
$[\zeta_3, \zeta_1] = (1 - ia)\zeta_3$. -/
noncomputable def b36ExampleBasis (a : ℂ) : Module.Basis (Fin 3) ℂ (B36 a) :=
  bianchi3BasisOfDetNeZero b36ExampleMat det_b36ExampleMat_ne_zero

/-- First basis vector of `b36ExampleBasis a`: `ζ₁ = I η₁ - I η₃`. -/
@[simp]
theorem b36ExampleBasis_zero (a : ℂ) :
    b36ExampleBasis a 0 = ⟨![Complex.I, 0, -Complex.I]⟩ :=
  bianchi3BasisOfDetNeZero_apply b36ExampleMat det_b36ExampleMat_ne_zero 0

/-- Second basis vector of `b36ExampleBasis a`: `ζ₂ = I η₁ + η₂`. -/
@[simp]
theorem b36ExampleBasis_one (a : ℂ) :
    b36ExampleBasis a 1 = ⟨![Complex.I, 1, 0]⟩ :=
  bianchi3BasisOfDetNeZero_apply b36ExampleMat det_b36ExampleMat_ne_zero 1

/-- Third basis vector of `b36ExampleBasis a`: `ζ₃ = η₂ - I η₃`. -/
@[simp]
theorem b36ExampleBasis_two (a : ℂ) :
    b36ExampleBasis a 2 = ⟨![0, 1, -Complex.I]⟩ :=
  bianchi3BasisOfDetNeZero_apply b36ExampleMat det_b36ExampleMat_ne_zero 2

/-- Standard-basis expansion of `b36ExampleBasis a 0`. -/
theorem b36ExampleBasis_zero_eq_stdBasis (a : ℂ) :
    b36ExampleBasis a 0 =
      Complex.I • (Bianchi3.stdBasis 0 : B36 a) - Complex.I • (Bianchi3.stdBasis 2 : B36 a) := by
  ext i
  fin_cases i <;> simp

/-- Standard-basis expansion of `b36ExampleBasis a 1`. -/
theorem b36ExampleBasis_one_eq_stdBasis (a : ℂ) :
    b36ExampleBasis a 1 =
      Complex.I • (Bianchi3.stdBasis 0 : B36 a) + (Bianchi3.stdBasis 1 : B36 a) := by
  ext i
  fin_cases i <;> simp

/-- Standard-basis expansion of `b36ExampleBasis a 2`. -/
theorem b36ExampleBasis_two_eq_stdBasis (a : ℂ) :
    b36ExampleBasis a 2 =
      (Bianchi3.stdBasis 1 : B36 a) - Complex.I • (Bianchi3.stdBasis 2 : B36 a) := by
  ext i
  fin_cases i <;> simp

/-- Bracket relation `[ζ₁, ζ₂] = (1 + i a) • (ζ₂ - ζ₁)` in `b36ExampleBasis a`. -/
theorem b36ExampleBasis_bracket_01 (a : ℂ) :
    ⁅b36ExampleBasis a 0, b36ExampleBasis a 1⁆ =
      (1 + Complex.I * a) • (b36ExampleBasis a 1 - b36ExampleBasis a 0) := by
  ext i
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases i <;>
    simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination -a * hI

/-- Bracket relation `[ζ₂, ζ₃] = (i a - 1) • ζ₃` in `b36ExampleBasis a`. -/
theorem b36ExampleBasis_bracket_12 (a : ℂ) :
    ⁅b36ExampleBasis a 1, b36ExampleBasis a 2⁆ =
      (Complex.I * a - 1) • b36ExampleBasis a 2 := by
  ext i
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases i <;>
    simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination a * hI

/-- Bracket relation `[ζ₃, ζ₁] = (1 - i a) • ζ₃` in `b36ExampleBasis a`. -/
theorem b36ExampleBasis_bracket_20 (a : ℂ) :
    ⁅b36ExampleBasis a 2, b36ExampleBasis a 0⁆ =
      (1 - Complex.I * a) • b36ExampleBasis a 2 := by
  ext i
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases i <;>
    simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination -a * hI

/-- `b36ExampleBasis a` is a Nijenhuis eigenbasis of $\mathfrak{b}_{3,6}(a)$ for every
$a \in \mathbb{C}$. -/
theorem isNijenhuisEigenbasis_b36ExampleBasis (a : ℂ) :
    IsNijenhuisEigenbasis (b36ExampleBasis a) := by
  rw [isNijenhuisEigenbasis_iff_lt]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
    (try exact absurd hij (by decide))
  · refine ⟨-(1 + Complex.I * a), 1 + Complex.I * a, ?_⟩
    rw [b36ExampleBasis_bracket_01, smul_sub, sub_eq_add_neg, neg_smul, add_comm]
  · refine ⟨0, Complex.I * a - 1, ?_⟩
    rw [← lie_skew, b36ExampleBasis_bracket_20, zero_smul, zero_add, ← neg_smul]
    congr 1
    ring
  · refine ⟨0, Complex.I * a - 1, ?_⟩
    rw [b36ExampleBasis_bracket_12, zero_smul, zero_add]

/-- $\mathfrak{b}_{3,6}(a)$ admits a Nijenhuis eigenbasis for every $a \in \mathbb{C}$. -/
theorem admitsNijenhuisEigenbasis_b36 (a : ℂ) : AdmitsNijenhuisEigenbasis ℂ (B36 a) :=
  admitsNijenhuisEigenbasis_of_fin3_basis (b36ExampleBasis a)
    (isNijenhuisEigenbasis_b36ExampleBasis a)

/-- $\mathfrak{b}_{3,6}(a)$ admits a regular semisimple algebraic Nijenhuis operator for every
$a \in \mathbb{C}$. -/
theorem admitsRegularSemisimpleNijenhuis_b36 (a : ℂ) :
    AdmitsRegularSemisimpleNijenhuis ℂ (B36 a) :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex.mpr
    (admitsNijenhuisEigenbasis_b36 a)

end PositiveCases

/-! ### 4. Theorem 3: Full Classification of 3-Dimensional Complex Lie Algebras -/

section TheoremThree

/-- **Theorem 3** (`\label{t3}`, `main.tex:229-231`): A 3-dimensional non-abelian complex Lie
algebra `L` admits a Nijenhuis eigenbasis if and only if it is Lie-isomorphic to
$\mathfrak{b}_{3,3}$, $\mathfrak{b}_{3,4}$, or $\mathfrak{b}_{3,6}(a)$ for some
$a \in \mathbb{C}$. -/
theorem complex_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 3) (hnonab : ¬ IsLieAbelian L) :
    AdmitsNijenhuisEigenbasis ℂ L ↔
      Nonempty (L ≃ₗ⁅ℂ⁆ B33) ∨
      Nonempty (L ≃ₗ⁅ℂ⁆ B34) ∨
      ∃ a : ℂ, Nonempty (L ≃ₗ⁅ℂ⁆ B36 a) := by
  constructor
  · intro hadm
    have hclass := exists_lieEquiv_complexBianchi L hdim
    rw [complexBianchiClass_def] at hclass
    rcases hclass with h | h | h | h | h | ⟨a, h⟩
    · obtain ⟨e⟩ := h
      exact absurd (isLieAbelian_of_lieEquiv e) hnonab
    · obtain ⟨e⟩ := h
      exact absurd ((admitsNijenhuisEigenbasis_congr e).mp hadm) not_admitsNijenhuisEigenbasis_b32
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨e⟩ := h
      exact absurd ((admitsNijenhuisEigenbasis_congr e).mp hadm) not_admitsNijenhuisEigenbasis_b35
    · exact Or.inr (Or.inr ⟨a, h⟩)
  · rintro (h | h | ⟨a, h⟩)
    · obtain ⟨e⟩ := h
      exact (admitsNijenhuisEigenbasis_congr e).mpr admitsNijenhuisEigenbasis_b33
    · obtain ⟨e⟩ := h
      exact (admitsNijenhuisEigenbasis_congr e).mpr admitsNijenhuisEigenbasis_b34
    · obtain ⟨e⟩ := h
      exact (admitsNijenhuisEigenbasis_congr e).mpr (admitsNijenhuisEigenbasis_b36 a)

/-- **Theorem 3 (operator form)** (`\label{t3}`, `main.tex:229-231` combined with Theorem 1): A
3-dimensional non-abelian complex Lie algebra `L` admits a regular semisimple algebraic Nijenhuis
operator if and only if it is Lie-isomorphic to $\mathfrak{b}_{3,3}$, $\mathfrak{b}_{3,4}$, or
$\mathfrak{b}_{3,6}(a)$ for some $a \in \mathbb{C}$. -/
theorem complex_nonabelian_threeDim_admitsRegularSemisimpleNijenhuis_iff
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 3) (hnonab : ¬ IsLieAbelian L) :
    AdmitsRegularSemisimpleNijenhuis ℂ L ↔
      Nonempty (L ≃ₗ⁅ℂ⁆ B33) ∨
      Nonempty (L ≃ₗ⁅ℂ⁆ B34) ∨
      ∃ a : ℂ, Nonempty (L ≃ₗ⁅ℂ⁆ B36 a) := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex]
  exact complex_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff hdim hnonab

end TheoremThree

/-! ### 5. Compiling Counterexamples for Displayed Section 5 Basis Formulas -/

section ErrataCounterexamples

/-- Counterexample for the Section 5 (`arXiv:2410.10536v1`, `main.tex:367-374`) displayed basis of
$\mathfrak{b}_{3,3}$: the real-coefficient triple
`z₁ = -η₁ + η₂ + η₃`, `z₂ = η₁ + η₂ - η₃`, `z₃ = 2 η₁` is linearly independent (hence a basis of
$\mathfrak{b}_{3,3}$), yet `⁅z₁, z₂⁆ ∉ span {z₁, z₂}` (indeed
`subalgebraQuad (matSO3 ℂ) (z₁.val ⨯₃ z₂.val) = 8 ≠ 0`), so it is not a Nijenhuis eigenbasis of
$\mathfrak{b}_{3,3}$. -/
theorem b33_paper_displayed_triple_bracket_not_mem_span :
    let η : Fin 3 → B33 := Bianchi3.stdBasis
    let z₁ : B33 := -η 0 + η 1 + η 2
    let z₂ : B33 := η 0 + η 1 - η 2
    let z₃ : B33 := (2 : ℂ) • η 0
    LinearIndependent ℂ ![z₁, z₂, z₃] ∧
      ⁅z₁, z₂⁆ ∉ Submodule.span ℂ ({z₁, z₂} : Set B33) := by
  intro η z₁ z₂ z₃
  have hz₁ : z₁.val = ![-1, 1, 1] := by ext i; fin_cases i <;> simp [z₁, η]
  have hz₂ : z₂.val = ![1, 1, -1] := by ext i; fin_cases i <;> simp [z₂, η]
  have hz₃ : z₃.val = ![2, 0, 0] := by ext i; fin_cases i <;> simp [z₃, η]
  have hdet : Matrix.det (Matrix.of ![z₁.val, z₂.val, z₃.val]) ≠ 0 := by
    rw [hz₁, hz₂, hz₃, Matrix.det_fin_three]
    norm_num
  have hli_val : LinearIndependent ℂ ![z₁.val, z₂.val, z₃.val] :=
    (linearIndependent_fin3_iff_det_ne_zero _).mpr hdet
  have hli : LinearIndependent ℂ ![z₁, z₂, z₃] := by
    have hcomp := hli_val.map' (Bianchi3.equivFun (S := matSO3 ℂ)
      (hS := isJacobiMatrix_matSO3 ℂ)).symm.toLinearMap
      (LinearEquiv.ker (Bianchi3.equivFun (S := matSO3 ℂ)
        (hS := isJacobiMatrix_matSO3 ℂ)).symm)
    convert hcomp using 1
    ext i
    fin_cases i <;> simp
  refine ⟨hli, ?_⟩
  have hli01 : LinearIndependent ℂ ![z₁, z₂] :=
    linearIndependent_pair_of_fin3 hli 0 1 (by decide)
  rw [mem_span_pair_bracket_iff_subalgebraQuad hli01, subalgebraQuad_matSO3, hz₁, hz₂]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- Counterexample for the Section 5 (`arXiv:2410.10536v1`, `main.tex:376-383`) displayed basis of
$\mathfrak{b}_{3,6}(a)$: for every $a \in \mathbb{C}$, the triple
`z₁ = η₁ + η₃`, `z₂ = η₁ + η₂`, `z₃ = η₂ + η₃` is linearly independent (hence a basis of
$\mathfrak{b}_{3,6}(a)$), yet `⁅z₁, z₂⁆ ∉ span {z₁, z₂}` and `⁅z₂, z₃⁆ ∉ span {z₂, z₃}` (each
normal vector satisfies `M₂² + M₃² = 2 ≠ 0`), so it is not a Nijenhuis eigenbasis of
$\mathfrak{b}_{3,6}(a)$. -/
theorem b36_paper_displayed_triple_bracket_not_mem_span (a : ℂ) :
    let η : Fin 3 → B36 a := Bianchi3.stdBasis
    let z₁ : B36 a := η 0 + η 2
    let z₂ : B36 a := η 0 + η 1
    let z₃ : B36 a := η 1 + η 2
    LinearIndependent ℂ ![z₁, z₂, z₃] ∧
      ⁅z₁, z₂⁆ ∉ Submodule.span ℂ ({z₁, z₂} : Set (B36 a)) ∧
      ⁅z₂, z₃⁆ ∉ Submodule.span ℂ ({z₂, z₃} : Set (B36 a)) := by
  intro η z₁ z₂ z₃
  have hz₁ : z₁.val = ![1, 0, 1] := by ext i; fin_cases i <;> simp [z₁, η]
  have hz₂ : z₂.val = ![1, 1, 0] := by ext i; fin_cases i <;> simp [z₂, η]
  have hz₃ : z₃.val = ![0, 1, 1] := by ext i; fin_cases i <;> simp [z₃, η]
  have hdet : Matrix.det (Matrix.of ![z₁.val, z₂.val, z₃.val]) ≠ 0 := by
    rw [hz₁, hz₂, hz₃, Matrix.det_fin_three]
    norm_num
  have hli_val : LinearIndependent ℂ ![z₁.val, z₂.val, z₃.val] :=
    (linearIndependent_fin3_iff_det_ne_zero _).mpr hdet
  have hli : LinearIndependent ℂ ![z₁, z₂, z₃] := by
    have hcomp := hli_val.map' (Bianchi3.equivFun (S := matTypeVII a)
      (hS := isJacobiMatrix_matTypeVII a)).symm.toLinearMap
      (LinearEquiv.ker (Bianchi3.equivFun (S := matTypeVII a)
        (hS := isJacobiMatrix_matTypeVII a)).symm)
    convert hcomp using 1
    ext i
    fin_cases i <;> simp
  refine ⟨hli, ?_, ?_⟩
  · have hli01 : LinearIndependent ℂ ![z₁, z₂] :=
      linearIndependent_pair_of_fin3 hli 0 1 (by decide)
    rw [mem_span_pair_bracket_iff_subalgebraQuad hli01, subalgebraQuad_matTypeVII, hz₁, hz₂]
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  · have hli12 : LinearIndependent ℂ ![z₂, z₃] :=
      linearIndependent_pair_of_fin3 hli 1 2 (by decide)
    rw [mem_span_pair_bracket_iff_subalgebraQuad hli12, subalgebraQuad_matTypeVII, hz₂, hz₃]
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- No basis of $\mathfrak{b}_{3,3}$ formed by the displayed Section 5 vectors
`(-η₁ + η₂ + η₃, η₁ + η₂ - η₃, 2 η₁)` is a Nijenhuis eigenbasis. -/
theorem not_isNijenhuisEigenbasis_of_b33_paper_displayed
    (b : Module.Basis (Fin 3) ℂ B33)
    (hb0 : b 0 = -(Bianchi3.stdBasis 0 : B33) + Bianchi3.stdBasis 1 + Bianchi3.stdBasis 2)
    (hb1 : b 1 = (Bianchi3.stdBasis 0 : B33) + Bianchi3.stdBasis 1 - Bianchi3.stdBasis 2) :
    ¬ IsNijenhuisEigenbasis b := by
  intro hb
  rw [isNijenhuisEigenbasis_def] at hb
  have h01 := hb 0 1
  rw [hb0, hb1] at h01
  exact b33_paper_displayed_triple_bracket_not_mem_span.2 h01

/-- For every $a \in \mathbb{C}$, no basis of $\mathfrak{b}_{3,6}(a)$ formed by the displayed
Section 5 vectors `(η₁ + η₃, η₁ + η₂, η₂ + η₃)` is a Nijenhuis eigenbasis. -/
theorem not_isNijenhuisEigenbasis_of_b36_paper_displayed (a : ℂ)
    (b : Module.Basis (Fin 3) ℂ (B36 a))
    (hb0 : b 0 = (Bianchi3.stdBasis 0 : B36 a) + Bianchi3.stdBasis 2)
    (hb1 : b 1 = (Bianchi3.stdBasis 0 : B36 a) + Bianchi3.stdBasis 1) :
    ¬ IsNijenhuisEigenbasis b := by
  intro hb
  rw [isNijenhuisEigenbasis_def] at hb
  have h01 := hb 0 1
  rw [hb0, hb1] at h01
  exact (b36_paper_displayed_triple_bracket_not_mem_span a).2.1 h01

end ErrataCounterexamples

end Papers.arxiv_2410_10536
