module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann, "The
   Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces", arXiv:2403.18368,
   https://arxiv.org/abs/2403.18368, DOI: https://doi.org/10.1007/s11117-025-01123-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2403_18368.IntegralPositivity
public import Papers.arxiv_2403_18368.MatrixKernels
public import Papers.arxiv_2403_18368.UrysohnCutoff

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Instances.Matrix

/-!
# The Mercer–Young Theorem for Matrix-Valued Kernels and Classical Specialization

This module synthesizes the implications `(iii) ⇒ (ii)` (`Papers.arxiv_2403_18368.MatrixKernels`),
`(ii) ⇒ (i)` (`Papers.arxiv_2403_18368.UrysohnCutoff`), and `(i) ⇒ (iii)`
(`Papers.arxiv_2403_18368.IntegralPositivity`) to establish the matrix-valued Mercer–Young
theorem on separable metric spaces, its four-way complex equivalence under symmetry, interface
corollaries (`IsOpenPosMeasure`, Frobenius-norm boundedness, `Lp`, `EuclideanSpace`), the scalar
lift to classical compact intervals `[a, b]` (`a < b`), and concrete non-vacuity and sharpness
witnesses.

## Main declarations

* **Matrix-valued Mercer–Young theorem (`Papers.arxiv_2403_18368`)**:
  - `Papers.arxiv_2403_18368.mercerYoung_matrix_tfae`,
    `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_iff_isIntegrallyPosDefContinuous`,
    `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_iff_isIntegrallyPosDefL1`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefContinuous_iff_isIntegrallyPosDefL1`.
  - `Papers.arxiv_2403_18368.mercerYoung_matrix_four_way_tfae`.
  - `Papers.arxiv_2403_18368.mercerYoung_matrix_openPos_tfae`,
    `Papers.arxiv_2403_18368.mercerYoung_matrix_frobenius_tfae`,
    `Papers.arxiv_2403_18368.mercerYoung_matrix_lp_tfae`,
    `Papers.arxiv_2403_18368.mercerYoung_matrix_euclidean_tfae`.
* **Scalar lift and classical Mercer–Young theorem (`Papers.arxiv_2403_18368`)**:
  - `Papers.arxiv_2403_18368.scalarLiftMatrix`, `Papers.arxiv_2403_18368.scalarLiftMatrix_def`,
    `Papers.arxiv_2403_18368.scalarLiftMatrix_apply`,
    `Papers.arxiv_2403_18368.continuous_scalarLiftMatrix_iff`,
    `Papers.arxiv_2403_18368.isBoundedMatrixKernel_scalarLiftMatrix_iff`,
    `Papers.arxiv_2403_18368.isSymmMatrixKernel_scalarLiftMatrix_iff`,
    `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_scalarLiftMatrix_iff`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefContinuous_scalarLiftMatrix_iff`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_scalarLiftMatrix_iff`.
  - `Papers.arxiv_2403_18368.mercerYoung_compactInterval_subtype_tfae`,
    `Papers.arxiv_2403_18368.mercerYoung_compactInterval_tfae`.
* **Concrete non-vacuity and sharpness witnesses (`Papers.arxiv_2403_18368`)**:
  - `Papers.arxiv_2403_18368.rotationGramKernel`,
    `Papers.arxiv_2403_18368.rotationGramKernel_def`,
    `Papers.arxiv_2403_18368.rotationGramKernel_apply`,
    `Papers.arxiv_2403_18368.continuous_rotationGramKernel`,
    `Papers.arxiv_2403_18368.isBoundedMatrixKernel_rotationGramKernel`,
    `Papers.arxiv_2403_18368.isSymmMatrixKernel_rotationGramKernel`,
    `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_rotationGramKernel`,
    `Papers.arxiv_2403_18368.rotationGramKernel_mercerYoung_witness`.
  - `Papers.arxiv_2403_18368.constNegOneMatrixKernel_not_posDef_witness`,
    `Papers.arxiv_2403_18368.supportSharpnessKernel_witness`,
    `Papers.arxiv_2403_18368.compactInterval_self_sharpness_witness`.

## Source correspondence

Anchored to `mercer-young.tex` (E. Neuman and S. Tuschmann,
*The Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces*,
`arXiv:2403.18368`):

* Theorem 1.2 — `Papers.arxiv_2403_18368.mercerYoung_matrix_tfae` (together with its
  pairwise equivalences, `Papers.arxiv_2403_18368.mercerYoung_matrix_four_way_tfae`, and interface
  corollaries). Note: the three-way real characterization does not require symmetry of `K`,
  strictly generalizing the statement in the source; symmetry is retained in
  `Papers.arxiv_2403_18368.mercerYoung_matrix_four_way_tfae` for complex positive definiteness.
* Remark 1.3 — `Papers.arxiv_2403_18368.scalarLiftMatrix` and
  `Papers.arxiv_2403_18368.mercerYoung_compactInterval_subtype_tfae`.
* Theorem 1.1 — `Papers.arxiv_2403_18368.mercerYoung_compactInterval_tfae` (likewise omitting
  symmetry of `K`, and requiring non-degeneracy `a < b`).
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2403_18368

/-! ### Main matrix-valued Mercer–Young theorem and interface corollaries -/

section MatrixMercerYoung

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {N : ℕ} {μ : Measure X} [IsLocallyFiniteMeasure μ]

/-- **Matrix-valued Mercer–Young theorem**: on a separable metric space `X` equipped with a
locally finite full-support Borel measure `μ`, for any continuous bounded kernel
`K : X × X → Matrix (Fin N) (Fin N) ℝ`, discrete positive definiteness, integral positive
definiteness on continuous `L¹` functions, and integral positive definiteness on `L¹` are
equivalent. -/
theorem mercerYoung_matrix_tfae (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) :
    List.TFAE
      [IsPosDefRealMatrixKernel K,
       IsIntegrallyPosDefContinuous μ K,
       IsIntegrallyPosDefL1 μ K] := by
  tfae_have 1 → 3 := isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel hK_cont hK_bdd
  tfae_have 3 → 2 := isIntegrallyPosDefContinuous_of_isIntegrallyPosDefL1
  tfae_have 2 → 1 := isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous hμ_supp hK_cont hK_bdd
  tfae_finish

/-- Equivalence between discrete positive definiteness and integral positive definiteness on
continuous `L¹` functions for a continuous bounded matrix-valued kernel. -/
theorem isPosDefRealMatrixKernel_iff_isIntegrallyPosDefContinuous
    (hμ_supp : μ.support = Set.univ) {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK_cont : Continuous K) (hK_bdd : IsBoundedMatrixKernel K) :
    IsPosDefRealMatrixKernel K ↔ IsIntegrallyPosDefContinuous μ K :=
  (mercerYoung_matrix_tfae hμ_supp hK_cont hK_bdd).out 1 2

/-- Equivalence between discrete positive definiteness and integral positive definiteness on `L¹`
for a continuous bounded matrix-valued kernel. -/
theorem isPosDefRealMatrixKernel_iff_isIntegrallyPosDefL1
    (hμ_supp : μ.support = Set.univ) {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK_cont : Continuous K) (hK_bdd : IsBoundedMatrixKernel K) :
    IsPosDefRealMatrixKernel K ↔ IsIntegrallyPosDefL1 μ K :=
  (mercerYoung_matrix_tfae hμ_supp hK_cont hK_bdd).out 1 3

/-- Equivalence between integral positive definiteness on continuous `L¹` functions and on `L¹`
for a continuous bounded matrix-valued kernel. -/
theorem isIntegrallyPosDefContinuous_iff_isIntegrallyPosDefL1
    (hμ_supp : μ.support = Set.univ) {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK_cont : Continuous K) (hK_bdd : IsBoundedMatrixKernel K) :
    IsIntegrallyPosDefContinuous μ K ↔ IsIntegrallyPosDefL1 μ K :=
  (mercerYoung_matrix_tfae hμ_supp hK_cont hK_bdd).out 2 3

/-- **Four-way matrix-valued Mercer–Young theorem**: adding kernel symmetry
`IsSymmMatrixKernel K` includes complex positive definiteness `IsPosDefComplexMatrixKernel K` in
the equivalence. -/
theorem mercerYoung_matrix_four_way_tfae (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) (hK_symm : IsSymmMatrixKernel K) :
    List.TFAE
      [IsPosDefRealMatrixKernel K,
       IsPosDefComplexMatrixKernel K,
       IsIntegrallyPosDefContinuous μ K,
       IsIntegrallyPosDefL1 μ K] := by
  tfae_have 1 ↔ 2 := isPosDefRealMatrixKernel_iff_complex hK_symm
  tfae_have 1 → 4 := isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel hK_cont hK_bdd
  tfae_have 4 → 3 := isIntegrallyPosDefContinuous_of_isIntegrallyPosDefL1
  tfae_have 3 → 1 := isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous hμ_supp hK_cont hK_bdd
  tfae_finish

/-- **Open-positive measure form** of the matrix-valued Mercer–Young theorem, assuming
`[μ.IsOpenPosMeasure]` instead of `μ.support = Set.univ`. -/
theorem mercerYoung_matrix_openPos_tfae [μ.IsOpenPosMeasure]
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) :
    List.TFAE
      [IsPosDefRealMatrixKernel K,
       IsIntegrallyPosDefContinuous μ K,
       IsIntegrallyPosDefL1 μ K] :=
  mercerYoung_matrix_tfae (isOpenPosMeasure_iff_support_eq_univ.mp inferInstance) hK_cont hK_bdd

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **Frobenius-norm boundedness form** of the matrix-valued Mercer–Young theorem. -/
theorem mercerYoung_matrix_frobenius_tfae (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : Bornology.IsBounded (Set.range K)) :
    List.TFAE
      [IsPosDefRealMatrixKernel K,
       IsIntegrallyPosDefContinuous μ K,
       IsIntegrallyPosDefL1 μ K] :=
  mercerYoung_matrix_tfae hμ_supp hK_cont
    (isBoundedMatrixKernel_iff_isBounded_frobenius.mpr hK_bdd)

end Frobenius

/-- **`Lp` interface corollary** of the matrix-valued Mercer–Young theorem using bundled
`Lp (Fin N → ℝ) 1 μ` elements. -/
theorem mercerYoung_matrix_lp_tfae (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) :
    List.TFAE
      [IsPosDefRealMatrixKernel K,
       ∀ f : C(X, Fin N → ℝ), Integrable f μ →
         0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ,
       ∀ f : Lp (Fin N → ℝ) 1 μ,
         0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ] := by
  have h := mercerYoung_matrix_tfae hμ_supp hK_cont hK_bdd
  rw [isIntegrallyPosDefContinuous_iff, isIntegrallyPosDefL1_iff_lp] at h
  exact h

/-- **`EuclideanSpace` interface corollary** of the matrix-valued Mercer–Young theorem using
`EuclideanSpace ℝ (Fin N)`. -/
theorem mercerYoung_matrix_euclidean_tfae (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) :
    List.TFAE
      [IsPosDefRealMatrixKernel K,
       ∀ f : C(X, EuclideanSpace ℝ (Fin N)), Integrable f μ →
         0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ,
       ∀ f : X → EuclideanSpace ℝ (Fin N), Integrable f μ →
         0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ] := by
  have h := mercerYoung_matrix_tfae hμ_supp hK_cont hK_bdd
  rw [isIntegrallyPosDefContinuous_iff_euclidean, isIntegrallyPosDefL1_iff_euclidean] at h
  exact h

end MatrixMercerYoung

/-! ### Scalar lift and classical Mercer–Young theorem on compact intervals -/

section ScalarLift

/-- Lifts a scalar kernel `k : X × X → ℝ` to a `1 × 1` matrix-valued kernel
`p ↦ Matrix.of fun _ _ ↦ k p`. -/
def scalarLiftMatrix {X : Type*} (k : X × X → ℝ) : X × X → Matrix (Fin 1) (Fin 1) ℝ :=
  fun p ↦ Matrix.of fun _ _ ↦ k p

/-- Definitional identity for `MeasureTheory.scalarLiftMatrix`. -/
theorem scalarLiftMatrix_def {X : Type*} (k : X × X → ℝ) :
    scalarLiftMatrix k = fun p ↦ Matrix.of fun _ _ ↦ k p := by
  rfl

@[simp, grind =]
theorem scalarLiftMatrix_apply {X : Type*} (k : X × X → ℝ) (p : X × X) (i j : Fin 1) :
    scalarLiftMatrix k p i j = k p := by
  rfl

private theorem dotProduct_scalarLiftMatrix_mulVec {X : Type*} (k : X × X → ℝ) (p : X × X)
    (u v : Fin 1 → ℝ) :
    u ⬝ᵥ (scalarLiftMatrix k p *ᵥ v) = u 0 * k p * v 0 := by
  simp [dotProduct, Matrix.mulVec, mul_assoc]

/-- Continuity of `scalarLiftMatrix k` is equivalent to continuity of `k`. -/
theorem continuous_scalarLiftMatrix_iff {X : Type*} [TopologicalSpace X] {k : X × X → ℝ} :
    Continuous (scalarLiftMatrix k) ↔ Continuous k := by
  constructor
  · intro h
    simpa [scalarLiftMatrix_apply] using h.matrix_elem 0 0
  · intro h
    exact continuous_matrix fun _ _ ↦ by simpa [scalarLiftMatrix_apply] using h

/-- Boundedness of `scalarLiftMatrix k` is equivalent to uniform boundedness of `k`. -/
theorem isBoundedMatrixKernel_scalarLiftMatrix_iff {X : Type*} {k : X × X → ℝ} :
    IsBoundedMatrixKernel (scalarLiftMatrix k) ↔ ∃ C : ℝ, ∀ p : X × X, |k p| ≤ C := by
  rw [isBoundedMatrixKernel_iff]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun p ↦ by simpa using hC p 0 0⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, fun p i j ↦ by simpa using hC p⟩

/-- Symmetry of `scalarLiftMatrix k` is equivalent to symmetry of `k`. -/
theorem isSymmMatrixKernel_scalarLiftMatrix_iff {X : Type*} {k : X × X → ℝ} :
    IsSymmMatrixKernel (scalarLiftMatrix k) ↔ ∀ x y : X, k (x, y) = k (y, x) := by
  rw [isSymmMatrixKernel_iff]
  constructor
  · intro h x y
    have hxy := congr_fun (congr_fun (h x y) 0) 0
    simpa using hxy
  · intro h x y
    ext i j
    simp [h x y]

/-- Discrete positive definiteness of `scalarLiftMatrix k` is equivalent to scalar positive
definiteness of `k`. -/
theorem isPosDefRealMatrixKernel_scalarLiftMatrix_iff {X : Type*} {k : X × X → ℝ} :
    IsPosDefRealMatrixKernel (scalarLiftMatrix k) ↔
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * k (x i, x j) * c j := by
  rw [isPosDefRealMatrixKernel_iff]
  constructor
  · intro h n x c
    simpa [dotProduct_scalarLiftMatrix_mulVec] using h n x (fun i _ ↦ c i)
  · intro h n x c
    simpa [dotProduct_scalarLiftMatrix_mulVec] using h n x (fun i ↦ c i 0)

/-- Integral positive definiteness on continuous `L¹` functions for `scalarLiftMatrix k` reduces
to the scalar quadratic integral condition. -/
theorem isIntegrallyPosDefContinuous_scalarLiftMatrix_iff {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {k : X × X → ℝ} :
    IsIntegrallyPosDefContinuous μ (scalarLiftMatrix k) ↔
      ∀ f : C(X, ℝ), Integrable f μ → 0 ≤ ∫ x, ∫ y, f x * k (x, y) * f y ∂μ ∂μ := by
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  rw [isIntegrallyPosDefContinuous_iff]
  constructor
  · intro h f hf
    let g : C(X, Fin 1 → ℝ) := ⟨fun x ↦ e.symm (f x), e.symm.continuous.comp f.continuous⟩
    have hg : Integrable g μ := e.symm.integrable_comp_iff.mpr hf
    simpa [g, e, dotProduct_scalarLiftMatrix_mulVec] using h g hg
  · intro h g hg
    let f : C(X, ℝ) := ⟨fun x ↦ e (g x), e.continuous.comp g.continuous⟩
    have hf : Integrable f μ := e.integrable_comp_iff.mpr hg
    simpa [f, e, dotProduct_scalarLiftMatrix_mulVec] using h f hf

/-- Integral positive definiteness on `L¹` for `scalarLiftMatrix k` reduces to the scalar
`L¹` quadratic integral condition. -/
theorem isIntegrallyPosDefL1_scalarLiftMatrix_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {k : X × X → ℝ} :
    IsIntegrallyPosDefL1 μ (scalarLiftMatrix k) ↔
      ∀ f : X → ℝ, Integrable f μ → 0 ≤ ∫ x, ∫ y, f x * k (x, y) * f y ∂μ ∂μ := by
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  rw [isIntegrallyPosDefL1_iff]
  constructor
  · intro h f hf
    simpa [e, dotProduct_scalarLiftMatrix_mulVec] using
      h (fun x ↦ e.symm (f x)) (e.symm.integrable_comp_iff.mpr hf)
  · intro h g hg
    simpa [e, dotProduct_scalarLiftMatrix_mulVec] using
      h (fun x ↦ e (g x)) (e.integrable_comp_iff.mpr hg)

end ScalarLift

section ClassicalMercerYoung

/-- **Subtype compact-interval Mercer–Young theorem**: for `a < b` and a continuous scalar kernel
`K : C(Set.Icc a b × Set.Icc a b, ℝ)`, discrete positive definiteness, integral positive
definiteness over `C(Set.Icc a b, ℝ)`, and integral positive definiteness over
`L¹(Set.Icc a b, μ)` (with `μ = Measure.comap Subtype.val volume`) are equivalent. -/
theorem mercerYoung_compactInterval_subtype_tfae {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    List.TFAE
      [∀ (n : ℕ) (x : Fin n → Set.Icc a b) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * K (x i, x j) * c j,
       ∀ f : C(Set.Icc a b, ℝ), 0 ≤ ∫ x, ∫ y, f x * K (x, y) * f y ∂μ ∂μ,
       ∀ f : Set.Icc a b → ℝ, Integrable f μ →
          0 ≤ ∫ x, ∫ y, f x * K (x, y) * f y ∂μ ∂μ] := by
  intro μ
  have hμ_open : μ.IsOpenPosMeasure := isOpenPosMeasure_comap_subtype_Icc hab
  have hμ_supp : μ.support = Set.univ := isOpenPosMeasure_iff_support_eq_univ.mp hμ_open
  have hK_cont : Continuous (scalarLiftMatrix K) :=
    continuous_scalarLiftMatrix_iff.mpr K.continuous
  have hK_bdd : IsBoundedMatrixKernel (scalarLiftMatrix K) := by
    rw [isBoundedMatrixKernel_scalarLiftMatrix_iff]
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn K.continuous.continuousOn
    exact ⟨C, fun p ↦ by simpa [Real.norm_eq_abs] using hC p (Set.mem_univ p)⟩
  have htfae := mercerYoung_matrix_tfae hμ_supp hK_cont hK_bdd
  rw [isPosDefRealMatrixKernel_scalarLiftMatrix_iff,
    isIntegrallyPosDefContinuous_scalarLiftMatrix_iff,
    isIntegrallyPosDefL1_scalarLiftMatrix_iff] at htfae
  have hcont_iff :
      (∀ f : C(Set.Icc a b, ℝ), Integrable f μ → 0 ≤ ∫ x, ∫ y, f x * K (x, y) * f y ∂μ ∂μ) ↔
        ∀ f : C(Set.Icc a b, ℝ), 0 ≤ ∫ x, ∫ y, f x * K (x, y) * f y ∂μ ∂μ := by
    refine ⟨fun h f ↦ h f ?_, fun h f _ ↦ h f⟩
    exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rwa [hcont_iff] at htfae

/-- **Classical Mercer–Young theorem**: for `a < b` and a kernel `K : ℝ × ℝ → ℝ` continuous on
`Set.Icc a b ×ˢ Set.Icc a b`, discrete positive definiteness on `Set.Icc a b`, interval-integral
positive definiteness over functions continuous on `Set.Icc a b`, and interval-integral positive
definiteness over functions integrable on `Set.Icc a b` are equivalent. -/
theorem mercerYoung_compactInterval_tfae {a b : ℝ} (hab : a < b) {K : ℝ × ℝ → ℝ}
    (hK_cont : ContinuousOn K (Set.Icc a b ×ˢ Set.Icc a b)) :
    List.TFAE
      [∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc a b) →
          ∀ c : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, c i * K (x i, x j) * c j,
       ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
          0 ≤ ∫ x in a..b, ∫ y in a..b, f x * K (x, y) * f y,
       ∀ f : ℝ → ℝ, IntegrableOn f (Set.Icc a b) →
          0 ≤ ∫ x in a..b, ∫ y in a..b, f x * K (x, y) * f y] := by
  classical
  let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  let Ksub : C(Set.Icc a b × Set.Icc a b, ℝ) :=
    { toFun := fun p ↦ K (p.1.1, p.2.1)
      continuous_toFun := hK_cont.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun p ↦ Set.mk_mem_prod p.1.2 p.2.2 }
  have hsub := mercerYoung_compactInterval_subtype_tfae hab (K := Ksub)
  dsimp only at hsub
  have h1 :
      (∀ (n : ℕ) (x : Fin n → Set.Icc a b) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * Ksub (x i, x j) * c j) ↔
        ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc a b) →
          ∀ c : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, c i * K (x i, x j) * c j := by
    constructor
    · intro h n x hx c
      exact h n (fun i ↦ ⟨x i, hx i⟩) c
    · intro h n x c
      exact h n (fun i ↦ (x i).1) (fun i ↦ (x i).2) c
  have hint_eq (g : Set.Icc a b → ℝ) (g' : ℝ → ℝ) (hg : ∀ x : Set.Icc a b, g x = g' x) :
      ∫ x : Set.Icc a b, ∫ y : Set.Icc a b, g x * Ksub (x, y) * g y ∂μ ∂μ =
        ∫ x in a..b, ∫ y in a..b, g' x * K (x, y) * g' y := by
    refine integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun x ↦ ?_
    refine integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun y ↦ ?_
    simp [Ksub, hg x, hg y]
  have h2 :
      (∀ f : C(Set.Icc a b, ℝ), 0 ≤ ∫ x, ∫ y, f x * Ksub (x, y) * f y ∂μ ∂μ) ↔
        ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
          0 ≤ ∫ x in a..b, ∫ y in a..b, f x * K (x, y) * f y := by
    constructor
    · intro h f hf_cont
      let fsub : C(Set.Icc a b, ℝ) :=
        ⟨(Set.Icc a b).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf_cont⟩
      rw [← hint_eq fsub f fun _ ↦ rfl]
      exact h fsub
    · intro h f
      let f' : ℝ → ℝ := Function.extend Subtype.val f 0
      have hf'_eq (x : Set.Icc a b) : f' x = f x := Subtype.val_injective.extend_apply f 0 x
      have hf'_cont : ContinuousOn f' (Set.Icc a b) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hres : (Set.Icc a b).domRestrict f' = f := funext hf'_eq
        rw [hres]
        exact f.continuous
      rw [hint_eq f f' fun x ↦ (hf'_eq x).symm]
      exact h f' hf'_cont
  have h3 :
      (∀ f : Set.Icc a b → ℝ, Integrable f μ →
          0 ≤ ∫ x, ∫ y, f x * Ksub (x, y) * f y ∂μ ∂μ) ↔
        ∀ f : ℝ → ℝ, IntegrableOn f (Set.Icc a b) →
          0 ≤ ∫ x in a..b, ∫ y in a..b, f x * K (x, y) * f y := by
    constructor
    · intro h f hf_int
      have hf_sub : Integrable (f ∘ Subtype.val) μ :=
        (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hf_int
      rw [← hint_eq (f ∘ Subtype.val) f fun _ ↦ rfl]
      exact h (f ∘ Subtype.val) hf_sub
    · intro h f hf_int
      let f' : ℝ → ℝ := Function.extend Subtype.val f 0
      have hf'_eq (x : Set.Icc a b) : f' x = f x := Subtype.val_injective.extend_apply f 0 x
      have hf'_int : IntegrableOn f' (Set.Icc a b) := by
        rw [integrableOn_iff_comap_subtypeVal measurableSet_Icc]
        have hcomp : f' ∘ Subtype.val = f := funext hf'_eq
        rwa [hcomp]
      rw [hint_eq f f' fun x ↦ (hf'_eq x).symm]
      exact h f' hf'_int
  rwa [h1, h2, h3] at hsub

end ClassicalMercerYoung

/-! ### Concrete intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-constant `2 × 2` rotation Gram kernel on `ℝ × ℝ`, realizing
`((R p.1)ᵀ * R p.2)` with `R θ = [[cos θ, sin θ], [-sin θ, cos θ]]`. -/
def rotationGramKernel (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.cos (p.1 - p.2)
    else if i = 0 then Real.sin (p.2 - p.1)
    else Real.sin (p.1 - p.2)

/-- Definitional identity for `MeasureTheory.rotationGramKernel`. -/
theorem rotationGramKernel_def (p : ℝ × ℝ) :
    rotationGramKernel p =
      Matrix.of fun i j ↦
        if i = j then Real.cos (p.1 - p.2)
        else if i = 0 then Real.sin (p.2 - p.1)
        else Real.sin (p.1 - p.2) := by
  rfl

@[simp, grind =]
theorem rotationGramKernel_apply (p : ℝ × ℝ) (i j : Fin 2) :
    rotationGramKernel p i j =
      if i = j then Real.cos (p.1 - p.2)
      else if i = 0 then Real.sin (p.2 - p.1)
      else Real.sin (p.1 - p.2) := by
  rfl

/-- `MeasureTheory.rotationGramKernel` is continuous on `ℝ × ℝ`. -/
theorem continuous_rotationGramKernel : Continuous rotationGramKernel := by
  rw [show rotationGramKernel = fun p : ℝ × ℝ ↦
      Matrix.of fun i j ↦
        if i = j then Real.cos (p.1 - p.2)
        else if i = 0 then Real.sin (p.2 - p.1)
        else Real.sin (p.1 - p.2) from funext rotationGramKernel_def]
  refine continuous_matrix fun i j ↦ ?_
  dsimp only [of_apply]
  split_ifs <;> fun_prop

/-- `Papers.arxiv_2403_18368.rotationGramKernel` is uniformly entry-bounded by `1`. -/
theorem isBoundedMatrixKernel_rotationGramKernel :
    IsBoundedMatrixKernel rotationGramKernel := by
  rw [isBoundedMatrixKernel_iff]
  refine ⟨1, fun p i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]

/-- `Papers.arxiv_2403_18368.rotationGramKernel` is symmetric. -/
theorem isSymmMatrixKernel_rotationGramKernel :
    IsSymmMatrixKernel rotationGramKernel := by
  rw [isSymmMatrixKernel_iff]
  intro x y
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.transpose_apply, rotationGramKernel_apply,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [← neg_sub x y, Real.cos_neg]
  · rw [← neg_sub x y, Real.cos_neg]

private def rotationMatrix2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.cos θ
    else if i = 0 then Real.sin θ
    else -Real.sin θ

private theorem rotationGramKernel_eq_transpose_mul (x y : ℝ) :
    rotationGramKernel (x, y) = (rotationMatrix2 x)ᵀ * rotationMatrix2 y := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [rotationMatrix2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub]
  · simp only [rotationGramKernel_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one,
      ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply, rotationMatrix2, Matrix.of_apply,
      Fin.sum_univ_two, one_ne_zero, Real.sin_sub]
    ring
  · simp only [rotationGramKernel_apply, Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero,
      ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply, rotationMatrix2, Matrix.of_apply,
      Fin.sum_univ_two, zero_ne_one, Real.sin_sub]
    ring
  · simp [rotationMatrix2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub, add_comm]

/-- `Papers.arxiv_2403_18368.rotationGramKernel` is real positive definite on `ℝ`. -/
theorem isPosDefRealMatrixKernel_rotationGramKernel :
    IsPosDefRealMatrixKernel rotationGramKernel := by
  rw [isPosDefRealMatrixKernel_iff]
  intro n x c
  let v : Fin n → Fin 2 → ℝ := fun i ↦ rotationMatrix2 (x i) *ᵥ c i
  have hterm (i j : Fin n) :
      c i ⬝ᵥ (rotationGramKernel (x i, x j) *ᵥ c j) = v i ⬝ᵥ v j := by
    rw [rotationGramKernel_eq_transpose_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  simp_rw [hterm, dotProduct]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2, v i k * v j k) =
        ∑ k : Fin 2, (∑ i : Fin n, v i k) ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2, v i k * v j k)
          = ∑ i : Fin n, ∑ k : Fin 2, ∑ j : Fin n, v i k * v j k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin 2, ∑ i : Fin n, ∑ j : Fin n, v i k * v j k := Finset.sum_comm
      _ = ∑ k : Fin 2, (∑ i : Fin n, v i k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sq, Finset.sum_mul_sum]
  rw [hswap]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- **Non-compact `2 × 2` intended-domain witness**: applying the four-way Mercer–Young theorem
to `rotationGramKernel` on `(ℝ, volume)` yields `IsIntegrallyPosDefL1`,
`IsIntegrallyPosDefContinuous`, and `IsPosDefComplexMatrixKernel`. -/
theorem rotationGramKernel_mercerYoung_witness :
    IsIntegrallyPosDefL1 volume rotationGramKernel ∧
      IsIntegrallyPosDefContinuous volume rotationGramKernel ∧
      IsPosDefComplexMatrixKernel rotationGramKernel := by
  have hμ_supp : (volume : Measure ℝ).support = Set.univ :=
    isOpenPosMeasure_iff_support_eq_univ.mp inferInstance
  have htfae := mercerYoung_matrix_four_way_tfae hμ_supp
    continuous_rotationGramKernel
    isBoundedMatrixKernel_rotationGramKernel
    isSymmMatrixKernel_rotationGramKernel
  exact
    ⟨(htfae.out 1 4).mp isPosDefRealMatrixKernel_rotationGramKernel,
     (htfae.out 1 3).mp isPosDefRealMatrixKernel_rotationGramKernel,
     (htfae.out 1 2).mp isPosDefRealMatrixKernel_rotationGramKernel⟩

/-- **Negative witness on `(ℝ, volume)`**: the constant `2 × 2` kernel `-1` is continuous and
bounded, yet fails both discrete positive definiteness and continuous integral positive
definiteness. -/
theorem constNegOneMatrixKernel_not_posDef_witness :
    let K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -1
    Continuous K ∧ IsBoundedMatrixKernel K ∧
      ¬ IsPosDefRealMatrixKernel K ∧ ¬ IsIntegrallyPosDefContinuous volume K := by
  intro K
  have hcont : Continuous K := continuous_const
  have hbdd : IsBoundedMatrixKernel K := by
    rw [isBoundedMatrixKernel_iff]
    refine ⟨1, fun _ i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [K]
  have hnot_pd : ¬ IsPosDefRealMatrixKernel K := by
    rw [isPosDefRealMatrixKernel_iff]
    intro h
    have h0 := h 1 (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℝ))
    simp [K, dotProduct, Matrix.mulVec] at h0
    linarith
  have hμ_supp : (volume : Measure ℝ).support = Set.univ :=
    isOpenPosMeasure_iff_support_eq_univ.mp inferInstance
  have hnot_ipd : ¬ IsIntegrallyPosDefContinuous volume K := fun h ↦
    hnot_pd ((isPosDefRealMatrixKernel_iff_isIntegrallyPosDefContinuous
      hμ_supp hcont hbdd).mpr h)
  exact ⟨hcont, hbdd, hnot_pd, hnot_ipd⟩

/-- **Support-hypothesis sharpness witness**: on `(ℝ, volume.restrict (Set.Icc 0 1))`, a negative
`1 × 1` bump kernel supported near `5 / 2` is continuous, bounded, symmetric, and integrally
positive definite for both `L¹` and continuous `L¹` functions, yet fails discrete positive
definiteness because `μ.support ≠ Set.univ`. -/
theorem supportSharpnessKernel_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
    let K : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun p ↦ Matrix.of fun _ _ ↦ -(max 0 (1 - 4 * |p.1 - 5 / 2|) * max 0 (1 - 4 * |p.2 - 5 / 2|))
    Continuous K ∧ IsBoundedMatrixKernel K ∧ IsSymmMatrixKernel K ∧
      IsIntegrallyPosDefL1 μ K ∧ IsIntegrallyPosDefContinuous μ K ∧
      ¬ IsPosDefRealMatrixKernel K := by
  intro μ K
  have hcont : Continuous K := by
    refine continuous_matrix fun _ _ ↦ ?_
    fun_prop
  have hbump_bounds (t : ℝ) : 0 ≤ max (0 : ℝ) (1 - 4 * |t - 5 / 2|) ∧
      max (0 : ℝ) (1 - 4 * |t - 5 / 2|) ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (t - 5 / 2)])⟩
  have hbdd : IsBoundedMatrixKernel K := by
    rw [isBoundedMatrixKernel_iff]
    refine ⟨1, fun p i j ↦ ?_⟩
    have h1 := hbump_bounds p.1
    have h2 := hbump_bounds p.2
    have hprod_nonneg : 0 ≤ max (0 : ℝ) (1 - 4 * |p.1 - 5 / 2|) *
        max (0 : ℝ) (1 - 4 * |p.2 - 5 / 2|) := mul_nonneg h1.1 h2.1
    have hprod_le : max (0 : ℝ) (1 - 4 * |p.1 - 5 / 2|) *
        max (0 : ℝ) (1 - 4 * |p.2 - 5 / 2|) ≤ 1 := by
      simpa using mul_le_mul h1.2 h2.2 h2.1 zero_le_one
    simp only [K, Matrix.of_apply, abs_neg, abs_of_nonneg hprod_nonneg, hprod_le]
  have hsymm : IsSymmMatrixKernel K := by
    rw [isSymmMatrixKernel_iff]
    intro x y
    ext i j
    simp [K, mul_comm]
  have hbump_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      max (0 : ℝ) (1 - 4 * |t - 5 / 2|) = 0 := by
    have habs : |t - 5 / 2| = -(t - 5 / 2) := abs_of_nonpos (by linarith [ht.2])
    exact max_eq_left (by linarith [ht.2, habs])
  have hl1 : IsIntegrallyPosDefL1 μ K := by
    rw [isIntegrallyPosDefL1_iff]
    intro f _
    have houter :
        (∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hinner : ∀ y : ℝ, f x ⬝ᵥ (K (x, y) *ᵥ f y) = 0 := by
        intro y
        simp [K, dotProduct, Matrix.mulVec, hbump_Icc hx]
      simp [hinner]
    rw [houter]
  have hcont_ipd : IsIntegrallyPosDefContinuous μ K :=
    isIntegrallyPosDefContinuous_of_isIntegrallyPosDefL1 hl1
  have hnot_pd : ¬ IsPosDefRealMatrixKernel K := by
    rw [isPosDefRealMatrixKernel_iff]
    intro h
    have h0 := h 1 (fun _ ↦ (5 / 2 : ℝ)) (fun _ _ ↦ (1 : ℝ))
    simp [K, dotProduct, Matrix.mulVec] at h0
    linarith
  exact ⟨hcont, hbdd, hsymm, hl1, hcont_ipd, hnot_pd⟩

/-- **Non-degenerate interval sharpness witness**: on the degenerate singleton interval
`Set.Icc a a`, the constant scalar kernel `K ≡ -1` satisfies both interval-integral positivity
conditions `(ii)` and `(iii)` yet fails discrete positive definiteness `(i)`. -/
theorem compactInterval_self_sharpness_witness (a : ℝ) :
    let K : ℝ × ℝ → ℝ := fun _ ↦ -1
    ContinuousOn K (Set.Icc a a ×ˢ Set.Icc a a) ∧
      (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a a) →
        0 ≤ ∫ x in a..a, ∫ y in a..a, f x * K (x, y) * f y) ∧
      (∀ f : ℝ → ℝ, IntegrableOn f (Set.Icc a a) →
        0 ≤ ∫ x in a..a, ∫ y in a..a, f x * K (x, y) * f y) ∧
      ¬ (∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc a a) →
        ∀ c : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, c i * K (x i, x j) * c j) := by
  intro K
  refine ⟨continuousOn_const, ?_, ?_, ?_⟩
  · intro f _
    simp
  · intro f _
    simp
  · intro h
    have h0 := h 1 (fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ (1 : ℝ))
    simp [K] at h0
    linarith

end Witnesses

end Papers.arxiv_2403_18368
