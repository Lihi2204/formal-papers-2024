module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail G. Katz, "Mutually unbiased bases
   via complex projective trigonometry", arXiv:2405.20873, https://arxiv.org/abs/2405.20873,
   DOI: https://doi.org/10.1515/math-2024-0019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.ProjectiveCosineLaw
public import PaperLib.Topology.ComplexProjectiveSpace.Subspace.Conjugation
public import Papers.arxiv_2405_20873.ProjectiveGeometry

/-!
# Cut Locus, Equator, and Totally Geodesic Real Projective Planes in `ℂℙ²`

Formalization of Sections 1.3–1.4 of Mikhail G. Katz, *"Mutually unbiased bases via complex
projective trigonometry"* (`arXiv:2405.20873`, `2024-05-31`):

1. The cut locus `cutLocus A` of maximal distance `π` from `A` (`\eqref{e12}`), identification
   with `cpLine (ℂ ∙ u₀)ᗮ` and `cpLineSpan v₁ v₂`, and intersection `ℓ ∩ m = {E}`.
2. Antipodal poles `A' = [(v₁ + i v₂)/√2]`, `A'' = [(v₁ - i v₂)/√2]` forming an
   `IsProjectiveBasis` `{A, A', A''}` and the equidistant great-circle equator `S¹ ⊆ m`.
3. Totally geodesic real projective planes `rp2Subspace U ⊆ UnitCurvatureCP 2` of constant
   totally real sectional curvature `1 / 4`, real-geodesic containment, and shared inclusion of
   `γ_{ABE}` and `S¹` across phased real planes `ℝℙ²_B, ℝℙ²_C, ℝℙ²_D`.

## Source correspondence

From `main.tex` (Section 1, `\label{s1}`):
* Equation `\eqref{e12}` (lines 137–154): `cutLocus`, `cutLocus_eq_cpLine_orthogonal`,
  `orthonormal_triple_repr`, `cutLocus_eq_cpLineSpan`, `cpLineSpan_inter_cutLocus_eq_singleton`.
* Lines 155–178: `equatorCircle`, `equatorSet`, `equatorPolePlus`, `equatorPoleMinus`,
  `equatorSet_eq_equidistant`, `isProjectiveBasis_poles`, `rp2Embedding`, `rp2Subspace`,
  `isClosedEmbedding_rp2Embedding`, `dist_rp2Embedding`, `unitCPGeodesic_mem_rp2Subspace`,
  `unitCP_sectionalCurvature_totallyReal_on_rp2`, `geodesic_and_equator_subset_rp2Subspace`.
-/

public section

namespace Papers.arxiv_2405_20873

noncomputable section

open Bundle ComplexProjective CovariantDerivative InnerProductGeometry Metric Module
open Projectivization Set TauCeti TauCeti.Manifold
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real RealInnerProductSpace TauCeti.ComplexManifold

private abbrev instFinDimRealFinComplexCut (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplexCut

/-! ### 1.3 Cut Locus `\eqref{e12}`, Antipode `E = ℓ ∩ m`, Poles `A', A''`, and Equator `S¹` -/

/-- **Equation `(1.2)`**: the cut locus `m ⊆ ℂℙ^d` consisting of all points at maximal geodesic
distance `π` from `A`. -/
def cutLocus {d : ℕ} (A : UnitCurvatureCP d) : Set (UnitCurvatureCP d) :=
  {X | dist A X = Real.pi}

theorem cutLocus_def {d : ℕ} (A : UnitCurvatureCP d) :
    cutLocus A = {X | dist A X = Real.pi} := (rfl)

@[simp]
theorem mem_cutLocus_iff {d : ℕ} {A X : UnitCurvatureCP d} :
    X ∈ cutLocus A ↔ dist A X = Real.pi := Iff.rfl

/-- For `A = [u₀]`, `cutLocus A` is precisely the projective hyperplane `cpLine (ℂ ∙ u₀)ᗮ`. -/
theorem cutLocus_eq_cpLine_orthogonal {d : ℕ} {u₀ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) :
    cutLocus (unitCPMk u₀ (ne_zero_of_norm_one hu₀)) = cpLine (ℂ ∙ u₀)ᗮ := by
  ext X
  obtain ⟨v, hv, rfl⟩ := exists_unit_rep_unitCP X
  rw [mem_cutLocus_iff, dist_unitCP_eq_pi_iff hu₀ hv, mem_cpLine_iff]
  constructor
  · intro huv
    exact ⟨v, ne_zero_of_norm_one hv, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr huv,
      rfl⟩
  · intro hmem
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (rep_mem_of_mem_cpLine (ne_zero_of_norm_one hv) (mem_cpLine_iff.mpr hmem))

/-- In `ℂ³`, any orthonormal triple `(u₀, v₁, v₂)` expands every vector `w`. -/
theorem orthonormal_triple_repr {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (w : EuclideanSpace ℂ (Fin 3)) :
    w = ⟪u₀, w⟫_ℂ • u₀ + ⟪v₁, w⟫_ℂ • v₁ + ⟪v₂, w⟫_ℂ • v₂ := by
  have h10 : ⟪v₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h20 : ⟪v₂, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h02, map_zero]
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  let f : Fin 3 → EuclideanSpace ℂ (Fin 3) := ![u₀, v₁, v₂]
  have horth : Orthonormal ℂ f := by
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let b := (basisOfOrthonormalOfCardEqFinrank horth
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).toOrthonormalBasis
    (by simpa using horth)
  have hb0 : b 0 = u₀ := by simp [b, f]
  have hb1 : b 1 = v₁ := by simp [b, f]
  have hb2 : b 2 = v₂ := by simp [b, f]
  have hsum := b.sum_repr' w
  rw [Fin.sum_univ_three, hb0, hb1, hb2] at hsum
  exact hsum.symm

theorem cutLocus_eq_cpLineSpan {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    cutLocus (unitCPMk u₀ (ne_zero_of_norm_one hu₀)) = cpLineSpan v₁ v₂ := by
  rw [cutLocus_eq_cpLine_orthogonal hu₀, cpLineSpan_def]
  congr 1
  ext w
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Submodule.mem_span_pair]
  constructor
  · intro h0w
    refine ⟨⟪v₁, w⟫_ℂ, ⟪v₂, w⟫_ℂ, ?_⟩
    conv_rhs => rw [orthonormal_triple_repr hu₀ hv₁ hv₂ h01 h02 h12 w, h0w, zero_smul, zero_add]
  · rintro ⟨a, b, rfl⟩
    simp [inner_add_right, inner_smul_right, h01, h02]

/-- Intersection `ℓ ∩ m = {E}` of `ℓ = cpLineSpan u₀ v₁` with `m = cutLocus [u₀]`. -/
theorem cpLineSpan_inter_cutLocus_eq_singleton {d : ℕ}
    {u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))} (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) :
    cpLineSpan u₀ v₁ ∩ cutLocus (unitCPMk u₀ (ne_zero_of_norm_one hu₀)) =
      {unitCPMk v₁ (ne_zero_of_norm_one hv₁)} := by
  ext X
  constructor
  · rintro ⟨hXℓ, hXm⟩
    obtain ⟨w, hw, rfl⟩ := exists_unit_rep_unitCP X
    rw [cpLineSpan_def] at hXℓ
    have hw_span := rep_mem_of_mem_cpLine (ne_zero_of_norm_one hw) hXℓ
    rw [Submodule.mem_span_pair] at hw_span
    rcases hw_span with ⟨a, b, rfl⟩
    rw [mem_cutLocus_iff, dist_unitCP_eq_pi_iff hu₀ hw] at hXm
    have ha : a = 0 := by
      simpa [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀, h01] using hXm
    have hb : b ≠ 0 := fun hb0 ↦ by
      apply ne_zero_of_norm_one hw
      rw [ha, hb0, zero_smul, zero_smul, add_zero]
    rw [mem_singleton_iff, unitCPMk_eq_iff]
    exact ⟨b⁻¹, inv_ne_zero hb, by rw [ha, zero_smul, zero_add, inv_smul_smul₀ hb]⟩
  · intro hX
    rw [mem_singleton_iff] at hX
    subst hX
    refine ⟨?_, ?_⟩
    · rw [cpLineSpan_def]
      exact unitCPMk_mem_cpLine (ne_zero_of_norm_one hv₁) (Submodule.subset_span (by simp))
    · rw [mem_cutLocus_iff, dist_unitCP_eq_pi_iff hu₀ hv₁]
      exact h01

/-- Closed unit-speed geodesic equator `S¹ ⊆ m` through `E = [v₁]` associated to an orthonormal
pair `(v₁, v₂)` in `u₀ᗮ`: `s ↦ [cos(s/2) v₁ + sin(s/2) v₂]`. -/
def equatorCircle {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0) : ℝ → UnitCurvatureCP d :=
  unitCPGeodesic hv₁ hv₂ hv₁₂

theorem equatorCircle_def {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0) :
  equatorCircle hv₁ hv₂ hv₁₂ = unitCPGeodesic hv₁ hv₂ hv₁₂ := (rfl)

@[simp]
theorem equatorCircle_apply {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0) (s : ℝ) :
    equatorCircle hv₁ hv₂ hv₁₂ s = unitCPGeodesic hv₁ hv₂ hv₁₂ s := (rfl)

/-- Image set of the equator `S¹ ⊆ m`. -/
def equatorSet {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0) : Set (UnitCurvatureCP d) :=
  Set.range (equatorCircle hv₁ hv₂ hv₁₂)

theorem equatorSet_def {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0) :
    equatorSet hv₁ hv₂ hv₁₂ = Set.range (equatorCircle hv₁ hv₂ hv₁₂) := (rfl)

@[simp]
theorem mem_equatorSet_iff {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0) {X : UnitCurvatureCP d} :
    X ∈ equatorSet hv₁ hv₂ hv₁₂ ↔ ∃ s : ℝ, equatorCircle hv₁ hv₂ hv₁₂ s = X := Iff.rfl

theorem equatorSet_subset_cutLocus {d : ℕ} {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    equatorSet hv₁ hv₂ h12 ⊆ cutLocus (unitCPMk u₀ (ne_zero_of_norm_one hu₀)) := by
  rintro X ⟨s, rfl⟩
  rw [equatorCircle_apply, unitCPGeodesic_def, mem_cutLocus_iff,
    dist_unitCP_eq_pi_iff hu₀ (norm_unitCPGeodesicVec hv₁ hv₂ h12 s), unitCPGeodesicVec_def,
    inner_add_right, inner_smul_right, inner_smul_right, h01, h02, mul_zero, mul_zero, add_zero]

/-- North pole `A' = [(v₁ + i v₂) / √2]` on `m` orthogonal to the equator `S¹`. -/
def equatorPolePlus {d : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (v₁ + Complex.I • v₂)

theorem equatorPolePlus_def {d : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))) :
    equatorPolePlus v₁ v₂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (v₁ + Complex.I • v₂) := (rfl)

/-- South pole `A'' = [(v₁ - i v₂) / √2]` on `m` orthogonal to the equator `S¹`. -/
def equatorPoleMinus {d : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (v₁ - Complex.I • v₂)

theorem equatorPoleMinus_def {d : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))) :
    equatorPoleMinus v₁ v₂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (v₁ - Complex.I • v₂) := (rfl)

theorem norm_equatorPolePlus {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    ‖equatorPolePlus v₁ v₂‖ = 1 := by
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  have hrt : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hi : ⟪equatorPolePlus v₁ v₂, equatorPolePlus v₁ v₂⟫_ℂ = 1 := by
    rw [equatorPolePlus, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      h12, h21, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁, hv₂,
      RCLike.ofReal_one, one_pow, Complex.conj_I]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    rw [neg_mul, Complex.I_mul_I, neg_neg, one_add_one_eq_two, ← mul_assoc, hrt]
    norm_num
  rw [inner_self_eq_norm_sq_to_K] at hi
  have hre : ‖equatorPolePlus v₁ v₂‖ ^ 2 = 1 ^ 2 := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hre

theorem norm_equatorPoleMinus {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    ‖equatorPoleMinus v₁ v₂‖ = 1 := by
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  have hrt : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hi : ⟪equatorPoleMinus v₁ v₂, equatorPoleMinus v₁ v₂⟫_ℂ = 1 := by
    rw [equatorPoleMinus, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      h12, h21, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁, hv₂,
      RCLike.ofReal_one, one_pow, Complex.conj_I]
    simp only [mul_one, mul_zero, sub_zero, zero_sub]
    rw [neg_mul, Complex.I_mul_I, neg_neg, sub_neg_eq_add, one_add_one_eq_two, ← mul_assoc, hrt]
    norm_num
  rw [inner_self_eq_norm_sq_to_K] at hi
  have hre : ‖equatorPoleMinus v₁ v₂‖ ^ 2 = 1 ^ 2 := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hre

theorem inner_equatorPolePlus_equatorPoleMinus {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    ⟪equatorPolePlus v₁ v₂, equatorPoleMinus v₁ v₂⟫_ℂ = 0 := by
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  rw [equatorPolePlus, equatorPoleMinus, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_add_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    h12, h21, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁, hv₂,
    RCLike.ofReal_one, one_pow, Complex.conj_I]
  simp only [mul_one, mul_zero, sub_zero, zero_sub]
  rw [neg_mul, Complex.I_mul_I]; norm_num

theorem inner_base_equatorPolePlus {d : ℕ} {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) :
    ⟪u₀, equatorPolePlus v₁ v₂⟫_ℂ = 0 := by
  rw [equatorPolePlus, inner_smul_right, inner_add_right, inner_smul_right, h01, h02, mul_zero,
    add_zero, mul_zero]

theorem inner_base_equatorPoleMinus {d : ℕ} {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) :
    ⟪u₀, equatorPoleMinus v₁ v₂⟫_ℂ = 0 := by
  rw [equatorPoleMinus, inner_smul_right, inner_sub_right, inner_smul_right, h01, h02, mul_zero,
    sub_zero, mul_zero]

/-- For an orthonormal triple `(u₀, v₁, v₂)` in `ℂ³`, `{[u₀], A', A''}` is an `IsProjectiveBasis`
in `UnitCurvatureCP 2`. -/
theorem isProjectiveBasis_poles {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    IsProjectiveBasis
      ![unitCPMk u₀ (ne_zero_of_norm_one hu₀),
        unitCPMk (equatorPolePlus v₁ v₂)
          (ne_zero_of_norm_one (norm_equatorPolePlus hv₁ hv₂ h12)),
        unitCPMk (equatorPoleMinus v₁ v₂)
          (ne_zero_of_norm_one (norm_equatorPoleMinus hv₁ hv₂ h12))] := by
  have hnp := norm_equatorPolePlus hv₁ hv₂ h12
  have hnm := norm_equatorPoleMinus hv₁ hv₂ h12
  rw [isProjectiveBasis_def]
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · exact absurd rfl hij
  · exact (dist_unitCP_eq_pi_iff hu₀ hnp).mpr (inner_base_equatorPolePlus h01 h02)
  · exact (dist_unitCP_eq_pi_iff hu₀ hnm).mpr (inner_base_equatorPoleMinus h01 h02)
  · rw [dist_comm]; exact (dist_unitCP_eq_pi_iff hu₀ hnp).mpr (inner_base_equatorPolePlus h01 h02)
  · exact absurd rfl hij
  · exact (dist_unitCP_eq_pi_iff hnp hnm).mpr
      (inner_equatorPolePlus_equatorPoleMinus hv₁ hv₂ h12)
  · rw [dist_comm]
    exact (dist_unitCP_eq_pi_iff hu₀ hnm).mpr (inner_base_equatorPoleMinus h01 h02)
  · rw [dist_comm]
    exact (dist_unitCP_eq_pi_iff hnp hnm).mpr (inner_equatorPolePlus_equatorPoleMinus hv₁ hv₂ h12)
  · exact absurd rfl hij

theorem dist_equatorPole_equatorSet {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    {X : UnitCurvatureCP d} (hX : X ∈ equatorSet hv₁ hv₂ h12) :
    dist (unitCPMk (equatorPolePlus v₁ v₂)
        (ne_zero_of_norm_one (norm_equatorPolePlus hv₁ hv₂ h12))) X = Real.pi / 2 ∧
      dist (unitCPMk (equatorPoleMinus v₁ v₂)
        (ne_zero_of_norm_one (norm_equatorPoleMinus hv₁ hv₂ h12))) X = Real.pi / 2 := by
  rcases hX with ⟨s, rfl⟩
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  have hnp := norm_equatorPolePlus hv₁ hv₂ h12
  have hnm := norm_equatorPoleMinus hv₁ hv₂ h12
  have hnv := norm_unitCPGeodesicVec hv₁ hv₂ h12 s
  let zm : ℂ := { re := Real.cos (s / 2), im := -Real.sin (s / 2) }
  let zp : ℂ := { re := Real.cos (s / 2), im := Real.sin (s / 2) }
  have hzm : (Real.cos (s / 2) : ℂ) - Complex.I * (Real.sin (s / 2) : ℂ) = zm := by
    apply Complex.ext <;>
      simp only [zm, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hzp : (Real.cos (s / 2) : ℂ) + Complex.I * (Real.sin (s / 2) : ℂ) = zp := by
    apply Complex.ext <;>
      simp only [zp, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hunit : ‖zm‖ = 1 := by
    have hns : Complex.normSq zm = 1 ^ 2 := by
      rw [Complex.normSq_apply]; dsimp [zm]; nlinarith [Real.cos_sq_add_sin_sq (s / 2)]
    rw [Complex.normSq_eq_norm_sq] at hns
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hns
  have hunitp : ‖zp‖ = 1 := by
    have hns : Complex.normSq zp = 1 ^ 2 := by
      rw [Complex.normSq_apply]; dsimp [zp]; nlinarith [Real.cos_sq_add_sin_sq (s / 2)]
    rw [Complex.normSq_eq_norm_sq] at hns
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hns
  have hin_p : ⟪equatorPolePlus v₁ v₂, unitCPGeodesicVec v₁ v₂ s⟫_ℂ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * zm := by
    rw [equatorPolePlus, unitCPGeodesicVec_def, inner_smul_left, Complex.conj_ofReal,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, h12, h21, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hv₁, hv₂, RCLike.ofReal_one, one_pow, Complex.conj_I, ← hzm]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    ring
  have hin_m : ⟪equatorPoleMinus v₁ v₂, unitCPGeodesicVec v₁ v₂ s⟫_ℂ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * zp := by
    rw [equatorPoleMinus, unitCPGeodesicVec_def, inner_smul_left, Complex.conj_ofReal,
      inner_sub_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, h12, h21, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hv₁, hv₂, RCLike.ofReal_one, one_pow, Complex.conj_I, ← hzp]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    ring
  have hrt : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = Real.sqrt 2 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_eq_one_div,
      div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have harc : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨?_, ?_⟩
  · rw [equatorCircle_apply, unitCPGeodesic_def, dist_unitCP_eq hnp hnv, hin_p, norm_mul, hunit,
      mul_one, hrt, harc]; ring
  · rw [equatorCircle_apply, unitCPGeodesic_def, dist_unitCP_eq hnm hnv, hin_m, norm_mul, hunitp,
      mul_one, hrt, harc]; ring

/-- In `UnitCurvatureCP 2`, the equator `equatorSet` is precisely the locus on `m = cutLocus [u₀]`
equidistant from the two antipodal poles `A'` and `A''`. -/
theorem equatorSet_eq_equidistant {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    let A := unitCPMk u₀ (ne_zero_of_norm_one hu₀)
    let A' := unitCPMk (equatorPolePlus v₁ v₂)
      (ne_zero_of_norm_one (norm_equatorPolePlus hv₁ hv₂ h12))
    let A'' := unitCPMk (equatorPoleMinus v₁ v₂)
      (ne_zero_of_norm_one (norm_equatorPoleMinus hv₁ hv₂ h12))
    equatorSet hv₁ hv₂ h12 = {X | X ∈ cutLocus A ∧ dist A' X = dist A'' X} := by
  intro A A' A''
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  have hnp := norm_equatorPolePlus hv₁ hv₂ h12
  have hnm := norm_equatorPoleMinus hv₁ hv₂ h12
  ext X
  constructor
  · intro hX
    refine ⟨equatorSet_subset_cutLocus hu₀ hv₁ hv₂ h01 h02 h12 hX, ?_⟩
    have hd := dist_equatorPole_equatorSet hv₁ hv₂ h12 hX
    exact hd.1.trans hd.2.symm
  · rintro ⟨hXm, heq⟩
    obtain ⟨w, hw, rfl⟩ := exists_unit_rep_unitCP X
    rw [mem_cutLocus_iff, dist_unitCP_eq_pi_iff hu₀ hw] at hXm
    set a : ℂ := ⟪v₁, w⟫_ℂ
    set b : ℂ := ⟪v₂, w⟫_ℂ
    have hw_rep : w = a • v₁ + b • v₂ := by
      conv_lhs => rw [orthonormal_triple_repr hu₀ hv₁ hv₂ h01 h02 h12 w, hXm, zero_smul, zero_add]
    have hcos_eq : Real.cos (dist A' (unitCPMk w (ne_zero_of_norm_one hw)) / 2) =
        Real.cos (dist A'' (unitCPMk w (ne_zero_of_norm_one hw)) / 2) := by rw [heq]
    rw [cos_dist_unitCP_div_two hnp hw, cos_dist_unitCP_div_two hnm hw] at hcos_eq
    have hin_p : ⟪equatorPolePlus v₁ v₂, w⟫_ℂ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (a - Complex.I * b) := by
      rw [hw_rep, equatorPolePlus, inner_smul_left, Complex.conj_ofReal,
        inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, h12, h21, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hv₁, hv₂, RCLike.ofReal_one, one_pow, Complex.conj_I]
      simp only [mul_one, mul_zero, add_zero, zero_add]
      ring
    have hin_m : ⟪equatorPoleMinus v₁ v₂, w⟫_ℂ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (a + Complex.I * b) := by
      rw [hw_rep, equatorPoleMinus, inner_smul_left, Complex.conj_ofReal,
        inner_sub_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, h12, h21, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hv₁, hv₂, RCLike.ofReal_one, one_pow, Complex.conj_I]
      simp only [mul_one, mul_zero, add_zero, zero_add]
      ring
    rw [hin_p, hin_m, norm_mul, norm_mul] at hcos_eq
    have hrt_pos : 0 < ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
    have hnorm_eq : ‖a - Complex.I * b‖ = ‖a + Complex.I * b‖ :=
      mul_left_cancel₀ hrt_pos.ne' hcos_eq
    have hsq_eq : ‖a - Complex.I * b‖ ^ 2 = ‖a + Complex.I * b‖ ^ 2 := by rw [hnorm_eq]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply] at hsq_eq
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add] at hsq_eq
    have him : (a * conj b).im = 0 := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; linarith
    have hw_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      have hi : ⟪w, w⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hw, RCLike.ofReal_one, one_pow]
      rw [hw_rep, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        h12, h21, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁, hv₂,
        RCLike.ofReal_one, one_pow] at hi
      simp only [mul_one, mul_zero, add_zero, zero_add] at hi
      have hca : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      have hcb : conj b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [hca, hcb] at hi
      simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
    by_cases hb0 : b = 0
    · have ha1 : ‖a‖ = 1 := by
        rw [hb0, norm_zero, zero_pow two_ne_zero, add_zero] at hw_sq
        exact (sq_eq_sq₀ (norm_nonneg a) zero_le_one).mp (by simpa using hw_sq)
      have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha1; norm_num at ha1
      refine ⟨0, ?_⟩
      rw [equatorCircle_apply, unitCPGeodesic_zero, unitCPMk_eq_iff]
      exact ⟨a, ha0, by rw [hw_rep, hb0, zero_smul, add_zero]⟩
    · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
      let ζ : ℂ := conj b / (‖b‖ : ℂ)
      have hζ : ζ ≠ 0 := div_ne_zero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hb0)
        (Complex.ofReal_ne_zero.mpr hb_pos.ne')
      let x : ℝ := (a * conj b).re / ‖b‖
      let y : ℝ := ‖b‖
      have hre_ba : conj b * a = ((a * conj b).re : ℂ) := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]; ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im] at him ⊢
          linarith
      have hx : ζ * a = (x : ℂ) := by
        dsimp only [ζ, x]
        rw [div_mul_eq_mul_div, hre_ba, Complex.ofReal_div]
      have hy : ζ * b = (y : ℂ) := by
        dsimp only [ζ, y]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hb_pos.ne')]
      have hxy : x ^ 2 + y ^ 2 = 1 := by
        have hax : x ^ 2 = ‖a‖ ^ 2 := by
          have hnorm : ‖(x : ℂ)‖ = ‖a‖ := by
            rw [← hx, norm_mul, Complex.norm_div, Complex.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg hb_pos.le, div_self hb_pos.ne', one_mul]
          rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
          calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
            _ = ‖a‖ ^ 2 := by rw [hnorm]
        rw [hax]; exact hw_sq
      let z : ℂ := ⟨x, y⟩
      have hz_norm : ‖z‖ = 1 := by
        have hns : Complex.normSq z = 1 ^ 2 := by
          rw [Complex.normSq_apply]; dsimp [z]; nlinarith [hxy]
        rw [Complex.normSq_eq_norm_sq] at hns
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hns
      have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_norm; norm_num at hz_norm
      refine ⟨2 * Complex.arg z, ?_⟩
      have hcos_z : Real.cos (2 * Complex.arg z / 2) = x := by
        rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.cos_arg hz0, hz_norm, div_one]
      have hsin_z : Real.sin (2 * Complex.arg z / 2) = y := by
        rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.sin_arg, hz_norm, div_one]
      rw [equatorCircle_apply, unitCPGeodesic_def, unitCPMk_eq_iff]
      refine ⟨ζ⁻¹, inv_ne_zero hζ, ?_⟩
      rw [unitCPGeodesicVec_def, hcos_z, hsin_z]
      have hzw : ζ • w = (x : ℂ) • v₁ + (y : ℂ) • v₂ := by
        rw [hw_rep, smul_add, smul_smul, smul_smul, hx, hy]
      rw [← hzw, inv_smul_smul₀ hζ]

/-- Coordinatewise inclusion `ℝⁿ → ℂⁿ`. -/
def realVecInComplex {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (x j : ℂ)

@[simp]
theorem realVecInComplex_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    realVecInComplex x j = (x j : ℂ) := (rfl)

theorem norm_realVecInComplex {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖realVecInComplex x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.norm_real]

theorem inner_realVecInComplex {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪realVecInComplex x, realVecInComplex y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Canonical unitary matrix in `U(3)` whose columns are an orthonormal triple `(u₀, v₁, v₂)` in
`ℂ³`. -/
def unitaryOfOrthonormalTriple {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    Matrix.unitaryGroup (Fin 3) ℂ :=
  have h10 : ⟪v₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h20 : ⟪v₂, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h02, map_zero]
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  let f : Fin 3 → EuclideanSpace ℂ (Fin 3) := ![u₀, v₁, v₂]
  have horth : Orthonormal ℂ f :=
    ⟨fun i ↦ by fin_cases i <;> assumption,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]⟩
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r k ↦ f k r
  have hM : M ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ r : Fin 3, (star M) i r * M r j = ⟪f i, f j⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [M, Matrix.star_apply, RCLike.inner_apply, mul_comm]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, horth.1 i]; norm_num
    · rw [ite_eq_right hij, horth.2 hij]
  ⟨M, hM⟩

theorem unitaryOfOrthonormalTriple_mulVec {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((unitaryOfOrthonormalTriple hu₀ hv₁ hv₂ h01 h02 h12 :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp (realVecInComplex x)) =
      (x 0 : ℂ) • u₀ + (x 1 : ℂ) • v₁ + (x 2 : ℂ) • v₂ := by
  ext r
  change ((Matrix.of fun r k ↦ ![u₀, v₁, v₂] k r) *ᵥ
    WithLp.ofLp (realVecInComplex x)) r = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.of_apply, realVecInComplex, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, smul_eq_mul]
  ring

/-- Canonical closed embedding `ℝℙ² → ℂℙ²` twisted by `U ∈ U(3)`. -/
def rp2Embedding (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    TauCeti.RealProjectiveSpace 2 → UnitCurvatureCP 2 :=
  fun q ↦ (unitaryUnitCP 2 U)
    ((projEuclideanHomeomorphUnitCP 2)
      ((Projectivization.homeomorphComplexProjectiveSpace 2).symm
        (TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace 2 q)))

/-- The totally geodesic real projective plane `ℝℙ²_U ⊆ UnitCurvatureCP 2` associated to `U`. -/
def rp2Subspace (U : Matrix.unitaryGroup (Fin 3) ℂ) : Set (UnitCurvatureCP 2) :=
  Set.range (rp2Embedding U)

theorem isClosedEmbedding_rp2Embedding (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    Topology.IsClosedEmbedding (rp2Embedding U) :=
  ((unitaryUnitCP 2 U).toDiffeomorph.toHomeomorph.isClosedEmbedding.comp
    ((projEuclideanHomeomorphUnitCP 2).isClosedEmbedding.comp
      ((Projectivization.homeomorphComplexProjectiveSpace 2).symm.isClosedEmbedding))).comp
    (TauCeti.ComplexProjectiveSpace.isClosedEmbedding_ofRealProjectiveSpace 2)

@[simp]
theorem rp2Embedding_mk (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    rp2Embedding U (TauCeti.RealProjectiveSpace.mk 2 x) =
      unitCPMk (WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
          WithLp.ofLp (realVecInComplex x.1)))
        (ne_zero_of_norm_one (by
          rw [norm_unitary_mulVec, norm_realVecInComplex, mem_sphere_zero_iff_norm.mp x.2])) := by
  dsimp only [rp2Embedding]
  rw [TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace_mk]
  have hcoe : (⟨WithLp.toLp 2 fun j : Fin 3 ↦ (x.1 j : ℂ),
      mem_sphere_zero_iff_norm.mpr (TauCeti.ComplexProjectiveSpace.norm_ofReal_toLp_eq_one x)⟩ :
      sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) =
    ⟨realVecInComplex x.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_realVecInComplex, mem_sphere_zero_iff_norm.mp x.2])⟩ := rfl
  rw [hcoe, Projectivization.homeomorphComplexProjectiveSpace_symm_apply,
    projEuclideanHomeomorphUnitCP_mk, unitaryUnitCP_mk]

/-- On `ℝℙ²_U` (constant curvature `1 / 4`), intrinsic distance between two antipodal-quotient
classes `[x], [y] ∈ S² / {±1}` is `2 * arccos |⟪x, y⟫_ℝ|`. -/
theorem dist_rp2Embedding (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dist (rp2Embedding U (TauCeti.RealProjectiveSpace.mk 2 x))
      (rp2Embedding U (TauCeti.RealProjectiveSpace.mk 2 y)) =
      2 * Real.arccos |⟪x.1, y.1⟫_ℝ| := by
  rw [rp2Embedding_mk, rp2Embedding_mk,
    dist_unitCP_eq
      (by rw [norm_unitary_mulVec, norm_realVecInComplex, mem_sphere_zero_iff_norm.mp x.2])
      (by rw [norm_unitary_mulVec, norm_realVecInComplex, mem_sphere_zero_iff_norm.mp y.2]),
    inner_unitary_mulVec, inner_realVecInComplex, Complex.norm_real, Real.norm_eq_abs]

/-- Any unit-speed geodesic connecting real directions in `U(ℝ³)` lies inside `rp2Subspace U`. -/
theorem unitCPGeodesic_mem_rp2Subspace (U : Matrix.unitaryGroup (Fin 3) ℂ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℝ = 0)
    (t : ℝ) :
    let ux := WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp (realVecInComplex x))
    let vy := WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp (realVecInComplex y))
    have hux : ‖ux‖ = 1 := by rw [norm_unitary_mulVec, norm_realVecInComplex, hx]
    have hvy : ‖vy‖ = 1 := by rw [norm_unitary_mulVec, norm_realVecInComplex, hy]
    have huv : ⟪ux, vy⟫_ℂ = 0 := by rw [inner_unitary_mulVec, inner_realVecInComplex, hxy]; simp
    unitCPGeodesic hux hvy huv t ∈ rp2Subspace U := by
  intro ux vy hux hvy huv
  let z : EuclideanSpace ℝ (Fin 3) := Real.cos (t / 2) • x + Real.sin (t / 2) • y
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, hxy]
  have hz_norm : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hxy, hyx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy]
    nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
  refine ⟨TauCeti.RealProjectiveSpace.mk 2 ⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩, ?_⟩
  rw [rp2Embedding_mk, unitCPGeodesic_def, unitCPMk_eq_iff]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul, unitCPGeodesicVec_def]
  have hreal : WithLp.ofLp (realVecInComplex z) =
      (Real.cos (t / 2) : ℂ) • WithLp.ofLp (realVecInComplex x) +
        (Real.sin (t / 2) : ℂ) • WithLp.ofLp (realVecInComplex y) := by
    ext j; simp [z]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, hreal, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, ux, vy]

/-- Any two linearly independent tangent directions to `rp2Subspace U` (real-geodesic velocities)
span a totally real `2`-plane of sectional curvature `1 / 4`. -/
theorem unitCP_sectionalCurvature_totallyReal_on_rp2 (U : Matrix.unitaryGroup (Fin 3) ℂ)
    {x y₁ y₂ : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hy₁ : ‖y₁‖ = 1) (hy₂ : ‖y₂‖ = 1)
    (hxy₁ : ⟪x, y₁⟫_ℝ = 0) (hxy₂ : ⟪x, y₂⟫_ℝ = 0)
    (hlin_y : LinearIndependent ℝ ![y₁, y₂]) :
    let ux := WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp (realVecInComplex x))
    let vy₁ := WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp (realVecInComplex y₁))
    let vy₂ := WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp (realVecInComplex y₂))
    have hux : ‖ux‖ = 1 := by rw [norm_unitary_mulVec, norm_realVecInComplex, hx]
    have hvy₁ : ‖vy₁‖ = 1 := by rw [norm_unitary_mulVec, norm_realVecInComplex, hy₁]
    have hvy₂ : ‖vy₂‖ = 1 := by rw [norm_unitary_mulVec, norm_realVecInComplex, hy₂]
    have huv₁ : ⟪ux, vy₁⟫_ℂ = 0 := by
      rw [inner_unitary_mulVec, inner_realVecInComplex, hxy₁]; simp
    have huv₂ : ⟪ux, vy₂⟫_ℂ = 0 := by
      rw [inner_unitary_mulVec, inner_realVecInComplex, hxy₂]; simp
    let p := unitCPMk ux (ne_zero_of_norm_one hux)
    let γ₁ := unitCPGeodesic hux hvy₁ huv₁
    let γ₂ := unitCPGeodesic hux hvy₂ huv₂
    let u₁ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) p :=
      tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ₁ 0) p (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ₁ 0)
    let u₂ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) p :=
      tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ₂ 0) p (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ₂ 0)
    LinearIndependent ℝ ![u₁, u₂] ∧
      (leviCivitaConnection 𝓘(ℝ, Fin 2 → ℂ) (UnitCurvatureCP 2)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin 2 → ℂ)) p u₁ u₂ = 1 / 4 := by
  intro ux vy₁ vy₂ hux hvy₁ hvy₂ huv₁ huv₂ p γ₁ γ₂ u₁ u₂
  have hu₁ : ‖u₁‖ = 1 := by
    have hh1 := unitCPHerm_curveVelocity_unitCPGeodesic_zero hux hvy₁ hvy₁ huv₁ huv₁
    have hre1 : inner ℝ u₁ u₁ = 1 := by
      change (unitCPHerm p u₁ u₁).re = 1
      rw [hh1, inner_self_eq_norm_sq_to_K, hvy₁, RCLike.ofReal_one, one_pow, Complex.one_re]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [← real_inner_self_eq_norm_sq, hre1, one_pow])
  have hu₂ : ‖u₂‖ = 1 := by
    have hh2 := unitCPHerm_curveVelocity_unitCPGeodesic_zero hux hvy₂ hvy₂ huv₂ huv₂
    have hre2 : inner ℝ u₂ u₂ = 1 := by
      change (unitCPHerm p u₂ u₂).re = 1
      rw [hh2, inner_self_eq_norm_sq_to_K, hvy₂, RCLike.ofReal_one, one_pow, Complex.one_re]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [← real_inner_self_eq_norm_sq, hre2, one_pow])
  have hherm : unitCPHerm p u₁ u₂ = ⟪vy₁, vy₂⟫_ℂ :=
    unitCPHerm_curveVelocity_unitCPGeodesic_zero hux hvy₁ hvy₂ huv₁ huv₂
  have hreal : inner ℝ (unitCPJ p u₁) u₂ = 0 := by
    change (unitCPHerm p u₁ u₂).im = 0
    rw [hherm, inner_unitary_mulVec, inner_realVecInComplex, Complex.ofReal_im]
  have hinner : inner ℝ u₁ u₂ = ⟪y₁, y₂⟫_ℝ := by
    change (unitCPHerm p u₁ u₂).re = _
    rw [hherm, inner_unitary_mulVec, inner_realVecInComplex, Complex.ofReal_re]
  have hlt1 : |⟪y₁, y₂⟫_ℝ| < 1 := by
    have hcs := abs_real_inner_le_norm y₁ y₂
    rw [hy₁, hy₂, mul_one] at hcs
    rcases lt_or_eq_of_le hcs with h | h
    · exact h
    · exfalso
      rcases (abs_eq zero_le_one).mp h with he | he
      · have h0 : y₁ - y₂ = 0 := by
          apply norm_eq_zero.mp
          apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
          rw [norm_sub_sq_real, hy₁, hy₂, he]; ring
        have hc := Fintype.linearIndependent_iff.mp hlin_y ![1, -1]
          (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using h0) 0
        norm_num at hc
      · have h0 : y₁ + y₂ = 0 := by
          apply norm_eq_zero.mp
          apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
          rw [norm_add_sq_real, hy₁, hy₂, he]; ring
        have hc := Fintype.linearIndependent_iff.mp hlin_y ![1, 1]
          (by simpa [Fin.sum_univ_two] using h0) 0
        norm_num at hc
  have hlin_u : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • u₁ + g 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hi0 := congrArg (fun v ↦ inner ℝ v u₁) hg0
    have hi1 := congrArg (fun v ↦ inner ℝ v u₂) hg0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one, real_inner_comm u₁ u₂, hinner] at hi0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one, hinner] at hi1
    have hdet : 1 - ⟪y₁, y₂⟫_ℝ ^ 2 ≠ 0 := by
      have hsq : ⟪y₁, y₂⟫_ℝ ^ 2 < 1 := by nlinarith [abs_lt.mp hlt1]
      linarith
    have hg1 : g 1 * (1 - ⟪y₁, y₂⟫_ℝ ^ 2) = 0 := by linear_combination hi1 - ⟪y₁, y₂⟫_ℝ * hi0
    have h1 : g 1 = 0 := (mul_eq_zero.mp hg1).resolve_right hdet
    have h0 : g 0 = 0 := by rw [h1, zero_mul, add_zero] at hi0; exact hi0
    intro i; fin_cases i <;> assumption
  exact ⟨hlin_u, unitCP_sectionalCurvature_totallyReal p hlin_u hreal⟩

/-- For any orthonormal triple `(u₀, v₁, v₂)` and phase `ζ` with `‖ζ‖ = 1`, the real projective
plane `rp2Subspace Uζ` spanned by `(u₀, ζ • v₁, ζ • v₂)` contains both the great circle
`γ_{A, [ζ•v₁]}` through `A` and `E` and the fixed equator `equatorSet hv₁ hv₂ h12`. -/
theorem geodesic_and_equator_subset_rp2Subspace {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    have hv₁' : ‖ζ • v₁‖ = 1 := by rw [norm_smul, hζ, one_mul, hv₁]
    have hv₂' : ‖ζ • v₂‖ = 1 := by rw [norm_smul, hζ, one_mul, hv₂]
    have h01' : ⟪u₀, ζ • v₁⟫_ℂ = 0 := by rw [inner_smul_right, h01, mul_zero]
    have h02' : ⟪u₀, ζ • v₂⟫_ℂ = 0 := by rw [inner_smul_right, h02, mul_zero]
    have h12' : ⟪ζ • v₁, ζ • v₂⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, h12, mul_zero, mul_zero]
    let Uζ := unitaryOfOrthonormalTriple hu₀ hv₁' hv₂' h01' h02' h12'
    Set.range (unitCPGeodesic hu₀ hv₁' h01') ⊆ rp2Subspace Uζ ∧
      equatorSet hv₁ hv₂ h12 ⊆ rp2Subspace Uζ := by
  intro hv₁' hv₂' h01' h02' h12' Uζ
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₂]
  have hU0 : WithLp.toLp 2 ((Uζ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
      WithLp.ofLp (realVecInComplex e₀)) = u₀ := by
    rw [unitaryOfOrthonormalTriple_mulVec]; simp [e₀]
  have hU1 : WithLp.toLp 2 ((Uζ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
      WithLp.ofLp (realVecInComplex e₁)) = ζ • v₁ := by
    rw [unitaryOfOrthonormalTriple_mulVec]; simp [e₁]
  have hU2 : WithLp.toLp 2 ((Uζ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
      WithLp.ofLp (realVecInComplex e₂)) = ζ • v₂ := by
    rw [unitaryOfOrthonormalTriple_mulVec]; simp [e₂]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    have hmem := unitCPGeodesic_mem_rp2Subspace Uζ he₀ he₁ he₀₁ t
    dsimp only at hmem
    convert hmem using 1
    rw [unitCPGeodesic_def, unitCPGeodesic_def]; congr 1
    rw [unitCPGeodesicVec_def, unitCPGeodesicVec_def, hU0, hU1]
  · rintro _ ⟨s, rfl⟩
    have hmem := unitCPGeodesic_mem_rp2Subspace Uζ he₁ he₂ he₁₂ s
    dsimp only at hmem
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hζ; norm_num at hζ
    convert hmem using 1
    rw [equatorCircle_apply, unitCPGeodesic_def, unitCPGeodesic_def, unitCPMk_eq_iff]
    refine ⟨ζ, hζ0, ?_⟩
    rw [unitCPGeodesicVec_def, unitCPGeodesicVec_def, hU1, hU2, smul_add, smul_smul,
      smul_smul, smul_smul, smul_smul, mul_comm ζ, mul_comm ζ]

end

end Papers.arxiv_2405_20873
