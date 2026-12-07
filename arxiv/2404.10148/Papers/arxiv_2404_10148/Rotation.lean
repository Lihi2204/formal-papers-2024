module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v2), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2404_10148.Defs
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.HasLaw

/-!
# Orthogonal Vector Representation and Rotation Argument for `arXiv:2404.10148v2`

Formalizes Appendix §A.1 (`propo:vectorRepresentation`, `lemma:orthogonalIndependence`,
`lem:rotation_argument`, `representationTheorem`) and coordinate-splitting laws for standard
normal vectors on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source correspondence & errata
* `paper_appendix.tex` (§A.1.1–§A.2, lines 248–390).
* Erratum (`propo:vectorRepresentation`, `paper_appendix.tex:273-279`): literal uniqueness fails
  when `|ρ| = 1` (and existence fails when `n = 1`); repaired with `|ρ| < 1` and `2 ≤ n`.
-/

public section

namespace Papers.arxiv_2404_10148

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace

/-! ### 1. Orthogonal Vector Representation (`propo:vectorRepresentation`) -/
section VectorRepresentation

/-- **Erratum (`propo:vectorRepresentation`)**: on `EuclideanSpace ℝ (Fin 2)` with `x = y = e₀`,
both `e₁` and `-e₁` are distinct unit vectors orthogonal to `unitVec x` satisfying the identity. -/
theorem propo_vectorRepresentation_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    x ≠ 0 ∧ e₁ ≠ -e₁ ∧ (‖e₁‖ = 1 ∧ ⟪e₁, unitVec x⟫ = 0 ∧ unitVec x =
        cosineSimilarity x x • unitVec x + √(1 - cosineSimilarity x x ^ 2) • e₁) ∧
      (‖-e₁‖ = 1 ∧ ⟪-e₁, unitVec x⟫ = 0 ∧ unitVec x = cosineSimilarity x x • unitVec x +
        √(1 - cosineSimilarity x x ^ 2) • (-e₁)) := by
  intro x e₁
  have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrArg (fun v : _ ↦ v 0) h
  have hne : e₁ ≠ -e₁ := fun h ↦ absurd (congrArg (fun v : _ ↦ v 1) h) (by simp [e₁]; norm_num)
  have hin : ⟪e₁, unitVec x⟫ = 0 := by
    rw [unitVec_def, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]; simp [x, e₁]
  have hcos := cosineSimilarity_self_of_ne_zero hx
  exact ⟨hx, hne, ⟨by simp [e₁], hin, by simp [hcos]⟩,
    ⟨by simp [e₁], by simp [inner_neg_left, hin], by simp [hcos]⟩⟩

/-- Literal universal uniqueness in `propo:vectorRepresentation` fails when `|ρ| = 1`. -/
theorem propo_vectorRepresentation_literal_false :
    ¬ (∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)), x ≠ 0 → y ≠ 0 →
      ∃! r : EuclideanSpace ℝ (Fin n), ‖r‖ = 1 ∧ ⟪r, unitVec y⟫ = 0 ∧
        unitVec x = cosineSimilarity x y • unitVec y + √(1 - cosineSimilarity x y ^ 2) • r) := by
  intro h; obtain ⟨hx, hne, h1, h2⟩ := propo_vectorRepresentation_counterexample
  obtain ⟨r, -, hr⟩ := h 2 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) hx hx
  exact hne ((hr _ h1).trans (hr _ h2).symm)

/-- **Unique representation (`|cosineSimilarity x y| < 1`)**. -/
theorem propo_vectorRepresentation_unique {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) (hρ : |cosineSimilarity x y| < 1) :
    ∃! r : EuclideanSpace ℝ (Fin n), ‖r‖ = 1 ∧ ⟪r, unitVec y⟫ = 0 ∧
      unitVec x = cosineSimilarity x y • unitVec y + √(1 - cosineSimilarity x y ^ 2) • r := by
  set ρ := cosineSimilarity x y; have hin := inner_unitVec_eq_cosineSimilarity x y
  have hsqrt : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hρ])
  set r₀ : EuclideanSpace ℝ (Fin n) := unitVec x - ρ • unitVec y
  have hr₀ : ‖r₀‖ = √(1 - ρ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg r₀), norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, norm_unitVec_of_ne_zero hx, norm_unitVec_of_ne_zero hy,
      hin]; congr 1; ring
  refine ⟨(√(1 - ρ ^ 2))⁻¹ • r₀, ⟨?_, ?_, ?_⟩, fun r' ⟨_, _, hr'⟩ ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le), hr₀, inv_mul_cancel₀ hsqrt.ne']
  · rw [inner_smul_left, conj_trivial, inner_sub_left, inner_smul_left, conj_trivial, hin,
      real_inner_self_eq_norm_sq, norm_unitVec_of_ne_zero hy]; ring
  · rw [smul_smul, mul_inv_cancel₀ hsqrt.ne', one_smul, add_sub_cancel]
  · exact smul_right_injective (EuclideanSpace ℝ (Fin n)) hsqrt.ne' (by
      dsimp only; rw [eq_sub_of_add_eq' hr'.symm, smul_smul, mul_inv_cancel₀ hsqrt.ne', one_smul])

private lemma exists_unit_orthogonal_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) : ∃ r : EuclideanSpace ℝ (Fin n), ‖r‖ = 1 ∧ ⟪r, u⟫ = 0 := by
  by_cases hu : u = 0
  · exact ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp, by simp [hu]⟩
  · have hpos : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ := by
      have hdim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
      rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at hdim; omega
    obtain ⟨w, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨unitVec w.1, norm_unitVec_of_ne_zero (Subtype.coe_ne_coe.mpr hw0), by
      rw [unitVec_def, inner_smul_left, conj_trivial,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2, mul_zero]⟩

private lemma unitVec_eq_smul_of_abs_cos_eq_one {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) (hρ : |cosineSimilarity x y| = 1) :
    unitVec x = cosineSimilarity x y • unitVec y := by
  have hρsq : cosineSimilarity x y ^ 2 = 1 := by rw [← sq_abs, hρ, one_pow]
  refine sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_unitVec_of_ne_zero hx, norm_unitVec_of_ne_zero hy, inner_unitVec_eq_cosineSimilarity]
  nlinarith [hρsq]

/-- **Existence (`2 ≤ n`)**: for nonzero `x, y : EuclideanSpace ℝ (Fin n)`, there exists a unit
vector `r` orthogonal to `unitVec y` satisfying `unitVec x = ρ • unitVec y + √(1 - ρ²) • r`. -/
theorem propo_vectorRepresentation_exists {n : ℕ} (hn : 2 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ r : EuclideanSpace ℝ (Fin n), ‖r‖ = 1 ∧ ⟪r, unitVec y⟫ = 0 ∧
      unitVec x = cosineSimilarity x y • unitVec y + √(1 - cosineSimilarity x y ^ 2) • r := by
  rcases (abs_cosineSimilarity_le_one x y).lt_or_eq with hlt | heq
  · exact (propo_vectorRepresentation_unique hx hy hlt).exists
  · obtain ⟨r, hr1, hr0⟩ := exists_unit_orthogonal_of_two_le hn (unitVec y)
    exact ⟨r, hr1, hr0, by
      simp [show cosineSimilarity x y ^ 2 = 1 by rw [← sq_abs, heq, one_pow],
        unitVec_eq_smul_of_abs_cos_eq_one hx hy heq]⟩

end VectorRepresentation

/-! ### 2. Measurable Householder Rotation onto Axis 0 -/
section HouseholderAxis0

/-- Householder reflection in `O(q)` mapping `z ≠ 0` onto `‖z‖ • e₀` and `0` to `1`. -/
noncomputable def householderAxis0 {q : ℕ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin q) (Fin q) ℝ :=
  if z = 0 then 1 else Matrix.householder (unitVec z - EuclideanSpace.single ⟨0, hq⟩ 1)
lemma householderAxis0_def {q : ℕ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin q)) :
    householderAxis0 hq z =
      if z = 0 then 1 else Matrix.householder (unitVec z - EuclideanSpace.single ⟨0, hq⟩ 1) := by
  rfl
@[simp] lemma householderAxis0_zero {q : ℕ} (hq : 0 < q) :
    householderAxis0 hq (0 : EuclideanSpace ℝ (Fin q)) = 1 := by simp [householderAxis0_def]

lemma measurable_householderAxis0 {q : ℕ} (hq : 0 < q) : Measurable (householderAxis0 hq) := by
  classical
  set v := fun z : EuclideanSpace ℝ (Fin q) ↦ unitVec z - EuclideanSpace.single ⟨0, hq⟩ 1
  have hv : Measurable v := by
    rw [show v = fun z ↦ ‖z‖⁻¹ • z - EuclideanSpace.single ⟨0, hq⟩ 1 from
      funext fun z ↦ by simp [v, unitVec_def]]
    exact (measurable_norm.inv.smul measurable_id).sub measurable_const
  rw [Matrix.measurable_iff]; intro i j
  have hc (k : Fin q) := (PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) k).measurable
  have hh : Measurable fun z ↦ Matrix.householder (v z) i j :=
    (show (fun z ↦ Matrix.householder (v z) i j) = fun z ↦ if v z = 0 then
        (1 : Matrix (Fin q) (Fin q) ℝ) i j else (1 : Matrix (Fin q) (Fin q) ℝ) i j -
          (2 / ‖v z‖ ^ 2) * ((v z).ofLp i * (v z).ofLp j) by
      ext z; rw [Matrix.householder_apply]; simp [star_trivial, smul_eq_mul]) ▸
      Measurable.ite (hv (measurableSet_singleton 0)) measurable_const
        (measurable_const.sub ((measurable_const.div ((measurable_norm.comp hv).pow_const 2)).mul
          (((hc i).comp hv).mul ((hc j).comp hv))))
  exact (show (fun z ↦ householderAxis0 hq z i j) = fun z ↦ if z = 0 then
      (1 : Matrix (Fin q) (Fin q) ℝ) i j else Matrix.householder (v z) i j by
    ext z; by_cases hz : z = 0 <;> simp [householderAxis0_def, hz, v]) ▸
    Measurable.ite (measurableSet_singleton 0) measurable_const hh

lemma householderAxis0_mem_unitaryGroup {q : ℕ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin q)) :
    householderAxis0 hq z ∈ Matrix.unitaryGroup (Fin q) ℝ := by
  rw [householderAxis0_def]; split_ifs
  exacts [Submonoid.one_mem _, Matrix.householder_mem_unitaryGroup _]

lemma householderAxis0_toEuclideanLin_unitVec {q : ℕ} (hq : 0 < q)
    {z : EuclideanSpace ℝ (Fin q)} (hz : z ≠ 0) :
    (householderAxis0 hq z).toEuclideanLin (unitVec z) = EuclideanSpace.single ⟨0, hq⟩ 1 := by
  set u := unitVec z; set e₀ : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single ⟨0, hq⟩ 1
  have hortho : ⟪u - e₀, u + e₀⟫ = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm e₀ u, norm_unitVec_of_ne_zero hz,
      show ‖e₀‖ = 1 by simp [e₀]]; ring
  rw [householderAxis0_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
  conv_lhs => rw [show u = (2⁻¹ : ℝ) • ((u + e₀) + (u - e₀)) by ext i; simp; ring]
  rw [map_smul, map_add, Matrix.householder_toEuclideanLin_of_inner_eq_zero hortho,
    Matrix.householder_toEuclideanLin_self]
  ext i; dsimp [u, e₀]; simp; ring

private lemma norm_smul_unitVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : E} (hz : z ≠ 0) : ‖z‖ • unitVec z = z := by
  rw [unitVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

lemma householderAxis0_toEuclideanLin_self {q : ℕ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin q)) :
    (householderAxis0 hq z).toEuclideanLin z = ‖z‖ • EuclideanSpace.single ⟨0, hq⟩ 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · conv_lhs => arg 2; rw [← norm_smul_unitVec hz]
    rw [map_smul, householderAxis0_toEuclideanLin_unitVec hq hz]

lemma inner_toEuclideanLin_of_mem_unitaryGroup {q : ℕ} {U : Matrix (Fin q) (Fin q) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin q) ℝ) (v w : EuclideanSpace ℝ (Fin q)) :
    ⟪U.toEuclideanLin v, U.toEuclideanLin w⟫ = ⟪v, w⟫ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change ⟪v, (Matrix.toLpLin 2 2 Uᴴ ∘ₗ Matrix.toLpLin 2 2 U) w⟫ = ⟪v, w⟫
  rw [← Matrix.toLpLin_mul_same, hUU]; simp

lemma norm_toEuclideanLin_of_mem_unitaryGroup {q : ℕ} {U : Matrix (Fin q) (Fin q) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin q) ℝ) (v : EuclideanSpace ℝ (Fin q)) :
    ‖U.toEuclideanLin v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_of_mem_unitaryGroup hU v v]
end HouseholderAxis0

/-! ### 3. Orthogonal Independence (`lemma:orthogonalIndependence`) -/
section OrthogonalIndependence
private lemma measurePreserving_toLp_pi_gaussianReal {n : ℕ} :
    MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) (multivariateGaussian 0 1) :=
  ⟨(PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable, by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]; rfl⟩
private lemma measurePreserving_ofLp_multivariateGaussian {n : ℕ} :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
      (multivariateGaussian 0 1) (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) :=
  ⟨(PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable, by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
    simp [Function.comp_def]⟩

/-- Any unit vector `u : EuclideanSpace ℝ (Fin n)` projects to `multivariateGaussian 0 1`. -/
theorem hasLaw_unnormalizedProjLinearMap_unitVec {q n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    HasLaw (fun Q : Fin q → Fin n → ℝ ↦ unnormalizedProjLinearMap Q u)
      (multivariateGaussian 0 1) (jlGaussianMatrixMeasure q n) :=
  have hf : HasLaw (fun g : Fin n → ℝ ↦ ∑ j : Fin n, g j * u j) (gaussianReal 0 1) _ :=
    (show ‖u‖₊ ^ 2 = (1 : ℝ≥0) from NNReal.coe_injective (by simp [coe_nnNorm, hu])) ▸
      hasLaw_dotProduct_pi_gaussianReal u
  have hmp : MeasurePreserving (fun (Q : Fin q → Fin n → ℝ) (i : Fin q) ↦ ∑ j, Q i j * u j)
      (jlGaussianMatrixMeasure q n) (Measure.pi fun _ : Fin q ↦ gaussianReal (0 : ℝ) 1) :=
    jlGaussianMatrixMeasure_def q n ▸ measurePreserving_pi _ _ fun _ ↦ hf.measurePreserving
      (Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const)
  (show (WithLp.toLp 2 : (Fin q → ℝ) → EuclideanSpace ℝ (Fin q)) ∘
      (fun (Q : Fin q → Fin n → ℝ) (i : Fin q) ↦ ∑ j, Q i j * u j) =
      fun Q ↦ unnormalizedProjLinearMap Q u by ext Q i; simp) ▸
    measurePreserving_toLp_pi_gaussianReal.hasLaw.comp hmp.hasLaw

/-- **Orthogonal independence (`lemma:orthogonalIndependence`)**: orthonormal `x, y` project to
product standard multivariate Gaussian vectors `(Q x, Q y)`. -/
theorem lemma_orthogonalIndependence {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫ = 0) :
    HasLaw (fun Q : Fin q → Fin n → ℝ ↦
        (unnormalizedProjLinearMap Q x, unnormalizedProjLinearMap Q y))
      ((multivariateGaussian 0 1).prod (multivariateGaussian 0 1))
      (jlGaussianMatrixMeasure q n) := by
  let rowLaw : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  let L : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j ↦ if k = 0 then x j else y j
  let pairRow : (Fin n → ℝ) → ℝ × ℝ := fun g ↦ (∑ j : Fin n, g j * x j, ∑ j : Fin n, g j * y j)
  have hcov : L * L.transpose = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> simp only [Matrix.transpose_apply, Matrix.of_apply, L]
    · have h := real_inner_self_eq_norm_sq x; rw [PiLp.inner_apply, hx, one_pow] at h
      simpa [sq] using h
    · simpa [PiLp.inner_apply, real_inner_comm, mul_comm] using hxy
    · simpa [PiLp.inner_apply, mul_comm] using hxy
    · have h := real_inner_self_eq_norm_sq y; rw [PiLp.inner_apply, hy, one_pow] at h
      simpa [sq] using h
  have haff : HasLaw (fun v : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin v)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨by fun_prop, by
    simpa [map_zero, add_zero, hcov] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one L (0 : EuclideanSpace ℝ (Fin 2))⟩
  have hpairRow : HasLaw pairRow ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) rowLaw :=
    (by ext g <;> simp [pairRow, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, L, mul_comm] :
      pairRow = (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) ∘
        (fun g : Fin n → ℝ ↦ L.toEuclideanLin (WithLp.toLp 2 g))) ▸
      ((measurePreserving_finTwoArrow (gaussianReal (0 : ℝ) 1)).comp
        measurePreserving_ofLp_multivariateGaussian).hasLaw.comp
      (haff.comp measurePreserving_toLp_pi_gaussianReal.hasLaw)
  have hpi : MeasurePreserving (fun (Q : Fin q → Fin n → ℝ) (i : Fin q) ↦ pairRow (Q i))
      (jlGaussianMatrixMeasure q n)
      (Measure.pi fun _ : Fin q ↦ (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) :=
    jlGaussianMatrixMeasure_def q n ▸ measurePreserving_pi (fun _ ↦ rowLaw) _ fun _ ↦
      hpairRow.measurePreserving ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).mul measurable_const).prodMk
        (Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const))
  convert (((measurePreserving_toLp_pi_gaussianReal (n := q)).prod
      measurePreserving_toLp_pi_gaussianReal).comp
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin q) _ _).comp hpi)).hasLaw using 1
  ext Q i <;> simp only [Function.comp_apply, unnormalizedProjLinearMap_apply] <;> rfl

/-- Independence of `Q x` and `Q y` under `jlGaussianMatrixMeasure q n` for orthonormal `x, y`. -/
theorem indepFun_unnormalizedProjLinearMap_of_orthonormal {q n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫ = 0) :
    IndepFun (fun Q : Fin q → Fin n → ℝ ↦ unnormalizedProjLinearMap Q x)
      (fun Q : Fin q → Fin n → ℝ ↦ unnormalizedProjLinearMap Q y) (jlGaussianMatrixMeasure q n) :=
  (indepFun_iff_hasLaw_prodMk_prod (hasLaw_unnormalizedProjLinearMap_unitVec hx)
    (hasLaw_unnormalizedProjLinearMap_unitVec hy)).mpr (lemma_orthogonalIndependence hx hy hxy)
end OrthogonalIndependence

/-! ### 4. Rotation Argument (`lem:rotation_argument`) -/
section RotationArgument
variable {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [instP : IsProbabilityMeasure P]
  {H N : Ω → EuclideanSpace ℝ (Fin q)} {U : EuclideanSpace ℝ (Fin q) → Matrix (Fin q) (Fin q) ℝ}
  (hU_meas : Measurable U) (hU_unit : ∀ z, U z ∈ Matrix.unitaryGroup (Fin q) ℝ)
  (hH : HasLaw H (multivariateGaussian 0 1) P) (hN : HasLaw N (multivariateGaussian 0 1) P)
  (hHN : IndepFun H N P)
include instP hU_meas hU_unit hH hN hHN

/-- **Rotation argument (`lem:rotation_argument`)**: if `H, N ~ N(0, I_q)` are independent and
`U : ℝ^q → O(q)` is measurable, then `(U(N) H, N)` has product law `N(0, I_q) × N(0, I_q)`. -/
theorem lem_rotation_argument :
    HasLaw (fun ω ↦ ((U (N ω)).toEuclideanLin (H ω), N ω))
      ((multivariateGaussian 0 1).prod (multivariateGaussian 0 1)) P := by
  let γ : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 1
  let F : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) :=
    fun p ↦ ((U p.2).toEuclideanLin p.1, p.2)
  have hF_meas : Measurable F :=
    ((show (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦
        (U p.2).toEuclideanLin p.1) = WithLp.toLp 2 ∘
          fun (p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) i ↦
            ∑ j : Fin q, U p.2 i j * p.1 j by
      ext p i; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]) ▸
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          ((hU_meas.eval_matrix (i := i) (j := j)).comp measurable_snd).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).measurable.comp
              measurable_fst))).prodMk measurable_snd
  have hmap : (γ.prod γ).map F = γ.prod γ := by
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply hF_meas (hA.prod hB), Measure.prod_apply_symm (hF_meas (hA.prod hB))]
    have hsec (z : EuclideanSpace ℝ (Fin q)) :
        γ ((fun h ↦ (h, z)) ⁻¹' (F ⁻¹' (A ×ˢ B))) = B.indicator (fun _ ↦ γ A) z := by
      by_cases hz : z ∈ B
      · have hUU : U z * 1 * (U z).transpose = 1 := by
          simpa [Matrix.mul_one, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.mem_unitaryGroup_iff.mp (hU_unit z)
        have hlin : γ.map (U z).toEuclideanLin = γ := by
          simpa only [map_zero, add_zero, hUU] using
            TauCeti.Probability.map_affine_multivariateGaussian
              (0 : EuclideanSpace ℝ (Fin q)) Matrix.PosSemidef.one (U z) 0
        rw [show (fun h ↦ (h, z)) ⁻¹' (F ⁻¹' (A ×ˢ B)) = (U z).toEuclideanLin ⁻¹' A by
            ext h; simp [F, hz],
          ← Measure.map_apply (U z).toEuclideanLin.continuous_of_finiteDimensional.measurable hA,
          hlin, Set.indicator_of_mem hz]
      · rw [show (fun h ↦ (h, z)) ⁻¹' (F ⁻¹' (A ×ˢ B)) = ∅ by ext h; simp [F, hz],
          measure_empty, Set.indicator_of_notMem hz]
    simp_rw [hsec]; rw [lintegral_indicator hB, setLIntegral_const, mul_comm]
  exact (⟨hF_meas.aemeasurable, hmap⟩ : HasLaw F (γ.prod γ) (γ.prod γ)).comp (hHN.hasLaw_prod hH hN)

/-- Marginal standard Gaussian law of `U(N) H` from `lem_rotation_argument`. -/
theorem lem_rotation_argument_hasLaw_fst :
    HasLaw (fun ω ↦ (U (N ω)).toEuclideanLin (H ω)) (multivariateGaussian 0 1) P :=
  (measurePreserving_fst.hasLaw).comp (lem_rotation_argument hU_meas hU_unit hH hN hHN)

/-- Independence of `U(N) H` and `N` from `lem_rotation_argument`. -/
theorem lem_rotation_argument_indepFun : IndepFun (fun ω ↦ (U (N ω)).toEuclideanLin (H ω)) N P :=
  (indepFun_iff_hasLaw_prodMk_prod
    (lem_rotation_argument_hasLaw_fst hU_meas hU_unit hH hN hHN) hN).mpr
    (lem_rotation_argument hU_meas hU_unit hH hN hHN)
end RotationArgument

/-! ### 5. Coordinate Splitting and Independence Helpers -/
section CoordinateLaws
/-- Sum of squares of all coordinates strictly after index `0`. -/
noncomputable def subvecTailNormSq {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∑ j : Fin q, if j.1 = 0 then 0 else (v j) ^ 2
lemma subvecTailNormSq_def {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) :
    subvecTailNormSq v = ∑ j : Fin q, if j.1 = 0 then 0 else (v j) ^ 2 := by rfl
lemma subvecTailNormSq_nonneg {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) : 0 ≤ subvecTailNormSq v :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
lemma subvecTailNormSq_smul {q : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin q)) :
    subvecTailNormSq (c • v) = c ^ 2 * subvecTailNormSq v := by
  simp only [subvecTailNormSq_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
lemma measurable_subvecTailNormSq {q : ℕ} : Measurable (subvecTailNormSq (q := q)) :=
  (funext subvecTailNormSq_def : subvecTailNormSq (q := q) =
      fun v ↦ ∑ j : Fin q, if j.1 = 0 then 0 else (v j) ^ 2) ▸
    Finset.measurable_sum Finset.univ fun j _ ↦ by
      split_ifs; exacts [measurable_const, (PiLp.continuous_apply 2 _ j).measurable.pow_const 2]
lemma subvecTailNormSq_eq_sum_succ {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    subvecTailNormSq v = ∑ j : Fin m, (v j.succ) ^ 2 := by
  rw [subvecTailNormSq_def, Fin.sum_univ_succ]; simp
lemma subvecTailNormSq_eq_sum_fin_sub_one {q : ℕ} (hq : 0 < q) (v : EuclideanSpace ℝ (Fin q)) :
    subvecTailNormSq v = ∑ j : Fin (q - 1), (v ⟨j.1 + 1, by omega⟩) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'; exact subvecTailNormSq_eq_sum_succ v
lemma norm_sq_eq_head_add_subvecTailNormSq {q : ℕ} (hq : 0 < q) (v : EuclideanSpace ℝ (Fin q)) :
    ‖v‖ ^ 2 = (v ⟨0, hq⟩) ^ 2 + subvecTailNormSq v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, subvecTailNormSq_eq_sum_succ]
  simp [Real.norm_eq_abs, sq_abs]

private lemma isProb_chiSq_sub_one {q : ℕ} (hq : 0 < q) :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1)) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
    (sub_nonneg.mpr (by exact_mod_cast hq : (1 : ℝ) ≤ q))
private lemma measurePreserving_sum_sq_pi_gaussianReal {k : ℕ} :
    MeasurePreserving (fun y : Fin k → ℝ ↦ ∑ j : Fin k, y j ^ 2)
      (Measure.pi fun _ : Fin k ↦ gaussianReal (0 : ℝ) 1)
      (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
  ⟨Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const 2, by
    simpa [Fintype.card_fin] using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin k) 1⟩
private lemma hasLaw_head_subvecTailNormSq_std {q : ℕ} (hq : 0 < q) :
    HasLaw (fun M : EuclideanSpace ℝ (Fin q) ↦ (M ⟨0, hq⟩, subvecTailNormSq M))
      ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1)))
      (multivariateGaussian 0 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)
  simpa [Function.comp_def, subvecTailNormSq_eq_sum_succ, Fin.tail,
      show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring] using
    ((((MeasurePreserving.id (gaussianReal (0 : ℝ) 1)).prod
        measurePreserving_sum_sq_pi_gaussianReal).comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ gaussianReal (0 : ℝ) 1) 0)).comp
      measurePreserving_ofLp_multivariateGaussian).hasLaw

section SingleM
variable {q : ℕ} (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {M : Ω → EuclideanSpace ℝ (Fin q)} (hM : HasLaw M (multivariateGaussian 0 1) P)
include hq hM

/-- Joint distribution `(M 0, subvecTailNormSq M)` for `M ~ N(0, I_q)`. -/
theorem hasLaw_head_subvecTailNormSq_of_multivariateGaussian :
    HasLaw (fun ω ↦ (M ω ⟨0, hq⟩, subvecTailNormSq (M ω)))
      ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1))) P :=
  (hasLaw_head_subvecTailNormSq_std hq).comp hM

/-- Marginal law `M 0 ~ N(0, 1)` for `M ~ N(0, I_q)`. -/
theorem hasLaw_head_of_multivariateGaussian : HasLaw (fun ω ↦ M ω ⟨0, hq⟩) (gaussianReal 0 1) P :=
  let _ := isProb_chiSq_sub_one hq
  (measurePreserving_fst.hasLaw).comp (hasLaw_head_subvecTailNormSq_of_multivariateGaussian hq hM)

/-- Marginal law `subvecTailNormSq M ~ χ²(q - 1)` for `M ~ N(0, I_q)`. -/
theorem hasLaw_subvecTailNormSq_of_multivariateGaussian :
    HasLaw (fun ω ↦ subvecTailNormSq (M ω))
      (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1)) P :=
  let _ := isProb_chiSq_sub_one hq
  (measurePreserving_snd.hasLaw).comp (hasLaw_head_subvecTailNormSq_of_multivariateGaussian hq hM)

/-- Equivalent `Fin (q - 1)` sum form: `∑ j : Fin (q - 1), (M ⟨j.1 + 1, _⟩) ^ 2 ~ χ²(q - 1)`. -/
theorem hasLaw_tail_sum_fin_sub_one_of_multivariateGaussian :
    HasLaw (fun ω ↦ ∑ j : Fin (q - 1), (M ω ⟨j.1 + 1, by omega⟩) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1)) P := by
  simpa [subvecTailNormSq_eq_sum_fin_sub_one hq] using
    hasLaw_subvecTailNormSq_of_multivariateGaussian hq hM

end SingleM

/-- Equivalent `Fin m` sum form: `∑ j : Fin m, (M j.succ) ^ 2 ~ χ²(m)`. -/
theorem hasLaw_tail_sum_succ_of_multivariateGaussian {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → EuclideanSpace ℝ (Fin (m + 1))}
    (hM : HasLaw M (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ ∑ j : Fin m, (M ω j.succ) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (m : ℝ)) P := by
  simpa [subvecTailNormSq_eq_sum_succ] using
    hasLaw_subvecTailNormSq_of_multivariateGaussian (Nat.succ_pos m) hM

/-- Independence of `M 0` and `subvecTailNormSq M` for `M ~ N(0, I_q)`. -/
theorem indepFun_head_subvecTailNormSq_of_multivariateGaussian {q : ℕ} (hq : 0 < q) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ (Fin q)} (hM : HasLaw M (multivariateGaussian 0 1) P) :
    IndepFun (fun ω ↦ M ω ⟨0, hq⟩) (fun ω ↦ subvecTailNormSq (M ω)) P :=
  (indepFun_iff_hasLaw_prodMk_prod (hasLaw_head_of_multivariateGaussian hq hM)
    (hasLaw_subvecTailNormSq_of_multivariateGaussian hq hM)).mpr
    (hasLaw_head_subvecTailNormSq_of_multivariateGaussian hq hM)

/-- `‖N‖ ^ 2 ~ χ²(q)` for `N ~ N(0, I_q)`. -/
theorem hasLaw_norm_sq_of_multivariateGaussian {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → EuclideanSpace ℝ (Fin q)}
    (hN : HasLaw N (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ ‖N ω‖ ^ 2) (TauCeti.Probability.chiSquaredMeasure (q : ℝ)) P := by
  simpa [Function.comp_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
    ((measurePreserving_sum_sq_pi_gaussianReal.comp
      measurePreserving_ofLp_multivariateGaussian).hasLaw.comp hN)

/-- For `0 < q`, `N ~ N(0, I_q)` is almost surely nonzero. -/
theorem ae_ne_zero_of_multivariateGaussian {q : ℕ} (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → EuclideanSpace ℝ (Fin q)}
    (hN : HasLaw N (multivariateGaussian 0 1) P) : ∀ᵐ ω ∂P, N ω ≠ 0 :=
  (((hasLaw_norm_sq_of_multivariateGaussian hN).ae_iff (measurableSet_Ioi (a := (0 : ℝ))).mem).mpr
    (TauCeti.Probability.ae_pos_chiSquaredMeasure (Nat.cast_pos.mpr hq))).mono
    fun _ hω hz ↦ by simp [hz] at hω

/-- Joint product law `((M 0, subvecTailNormSq M), N)` when `(M, N) ~ N(0, I_q) × N(0, I_q)`. -/
theorem hasLaw_head_subvecTailNormSq_prod_of_prod {q : ℕ} (hq : 0 < q) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M N : Ω → EuclideanSpace ℝ (Fin q)}
    (hMN : HasLaw (fun ω ↦ (M ω, N ω))
      ((multivariateGaussian 0 1).prod (multivariateGaussian 0 1)) P) :
    HasLaw (fun ω ↦ ((M ω ⟨0, hq⟩, subvecTailNormSq (M ω)), N ω))
      (((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure ((q : ℝ) - 1))).prod
        (multivariateGaussian 0 1)) P :=
  (((hasLaw_head_subvecTailNormSq_std hq).measurePreserving
    ((PiLp.continuous_apply 2 _ ⟨0, hq⟩).measurable.prodMk measurable_subvecTailNormSq)).prod
    (MeasurePreserving.id (multivariateGaussian 0 1))).hasLaw.comp hMN

private lemma indepFun_assoc {α β γ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {f : Ω → α} {g : Ω → β} {h : Ω → γ}
    (hfgh : HasLaw (fun ω ↦ ((f ω, g ω), h ω)) ((μ.prod ν).prod ρ) P) :
    IndepFun f (fun ω ↦ (g ω, h ω)) P :=
  let ha : HasLaw (fun ω ↦ (f ω, (g ω, h ω))) (μ.prod (ν.prod ρ)) P :=
    (⟨MeasurableEquiv.prodAssoc.measurable.aemeasurable, Measure.prodAssoc_prod⟩ :
      HasLaw MeasurableEquiv.prodAssoc _ _).comp hfgh
  (indepFun_iff_hasLaw_prodMk_prod ((measurePreserving_fst.hasLaw).comp ha)
    ((measurePreserving_snd.hasLaw).comp ha)).mpr ha

section JointMN
variable {q : ℕ} (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [instP : IsProbabilityMeasure P] {M N : Ω → EuclideanSpace ℝ (Fin q)}
  (hMN : HasLaw (fun ω ↦ (M ω, N ω))
    ((multivariateGaussian 0 1).prod (multivariateGaussian 0 1)) P)
include hq instP hMN

/-- Joint independence `(M 0, subvecTailNormSq M) ⟂ᵢ N`. -/
theorem indepFun_head_tail_with_N :
    IndepFun (fun ω ↦ (M ω ⟨0, hq⟩, subvecTailNormSq (M ω))) N P :=
  let _ := isProb_chiSq_sub_one hq; let hj := hasLaw_head_subvecTailNormSq_prod_of_prod hq hMN
  (indepFun_iff_hasLaw_prodMk_prod ((measurePreserving_fst.hasLaw).comp hj)
    ((measurePreserving_snd.hasLaw).comp hj)).mpr hj

/-- Joint independence `M 0 ⟂ᵢ (subvecTailNormSq M, N)`. -/
theorem indepFun_head_with_tail_N :
    IndepFun (fun ω ↦ M ω ⟨0, hq⟩) (fun ω ↦ (subvecTailNormSq (M ω), N ω)) P :=
  let _ := isProb_chiSq_sub_one hq
  indepFun_assoc (hasLaw_head_subvecTailNormSq_prod_of_prod hq hMN)

/-- Joint independence `subvecTailNormSq M ⟂ᵢ (M 0, N)`. -/
theorem indepFun_tail_with_head_N :
    IndepFun (fun ω ↦ subvecTailNormSq (M ω)) (fun ω ↦ (M ω ⟨0, hq⟩, N ω)) P :=
  let _ := isProb_chiSq_sub_one hq
  indepFun_assoc ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).hasLaw.comp
    (hasLaw_head_subvecTailNormSq_prod_of_prod hq hMN))

/-- Independence `(M 0, subvecTailNormSq M) ⟂ᵢ ‖N‖ ^ 2`. -/
theorem indepFun_head_subvecTailNormSq_normSq :
    IndepFun (fun ω ↦ (M ω ⟨0, hq⟩, subvecTailNormSq (M ω))) (fun ω ↦ ‖N ω‖ ^ 2) P :=
  (indepFun_head_tail_with_N hq hMN).comp measurable_id (continuous_norm.pow 2).measurable

/-- Independence `M 0 ⟂ᵢ ‖N‖ ^ 2`. -/
theorem indepFun_head_normSq : IndepFun (fun ω ↦ M ω ⟨0, hq⟩) (fun ω ↦ ‖N ω‖ ^ 2) P :=
  (indepFun_head_subvecTailNormSq_normSq hq hMN).comp measurable_fst measurable_id

/-- Independence `subvecTailNormSq M ⟂ᵢ ‖N‖ ^ 2`. -/
theorem indepFun_subvecTailNormSq_normSq :
    IndepFun (fun ω ↦ subvecTailNormSq (M ω)) (fun ω ↦ ‖N ω‖ ^ 2) P :=
  (indepFun_head_subvecTailNormSq_normSq hq hMN).comp measurable_snd measurable_id

end JointMN
end CoordinateLaws

/-! ### 6. Orthogonal Representation Theorem (`representationTheorem`) -/
section RepresentationTheorem

section OrthoVec
variable {n : ℕ} (hn : 2 ≤ n) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
include hn hx hy

/-- Chosen unit orthogonal vector `r` for nonzero `x, y : EuclideanSpace ℝ (Fin n)` (`2 ≤ n`). -/
noncomputable def orthoRepVec : EuclideanSpace ℝ (Fin n) :=
  Classical.choose (propo_vectorRepresentation_exists hn hx hy)
lemma norm_orthoRepVec : ‖orthoRepVec hn hx hy‖ = 1 :=
  (Classical.choose_spec (propo_vectorRepresentation_exists hn hx hy)).1
lemma inner_orthoRepVec_unitVec : ⟪orthoRepVec hn hx hy, unitVec y⟫ = 0 :=
  (Classical.choose_spec (propo_vectorRepresentation_exists hn hx hy)).2.1
lemma unitVec_eq_orthoRepVec : unitVec x = cosineSimilarity x y • unitVec y +
    √(1 - cosineSimilarity x y ^ 2) • orthoRepVec hn hx hy :=
  (Classical.choose_spec (propo_vectorRepresentation_exists hn hx hy)).2.2
end OrthoVec

/-- First standard-normal vector `N = Q ỹ` in `representationTheorem` for `2 ≤ n`. -/
noncomputable def rotVecN_of_two_le {q n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Q : Fin q → Fin n → ℝ) : EuclideanSpace ℝ (Fin q) :=
  unnormalizedProjLinearMap Q (unitVec y)
lemma rotVecN_of_two_le_def {q n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (Q : Fin q → Fin n → ℝ) :
    rotVecN_of_two_le y Q = unnormalizedProjLinearMap Q (unitVec y) := by rfl

/-- Second standard-normal vector `M = U(Q ỹ) (Q r)` in `representationTheorem` for `2 ≤ n`. -/
noncomputable def rotVecM_of_two_le {q n : ℕ} (hq : 0 < q) (hn : 2 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) (Q : Fin q → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  (householderAxis0 hq (rotVecN_of_two_le y Q)).toEuclideanLin
    (unnormalizedProjLinearMap Q (orthoRepVec hn hx hy))
lemma rotVecM_of_two_le_def {q n : ℕ} (hq : 0 < q) (hn : 2 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) (Q : Fin q → Fin n → ℝ) :
    rotVecM_of_two_le hq hn hx hy Q = (householderAxis0 hq (rotVecN_of_two_le y Q)).toEuclideanLin
      (unnormalizedProjLinearMap Q (orthoRepVec hn hx hy)) := by rfl

private lemma representation_algebra_of_two_le {q n : ℕ} (hq : 0 < q) (hn : 2 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) (Q : Fin q → Fin n → ℝ) :
    let ρ := cosineSimilarity x y; let N := rotVecN_of_two_le y Q
    let M := rotVecM_of_two_le hq hn hx hy Q
    ⟪unnormalizedProjLinearMap Q x, unnormalizedProjLinearMap Q y⟫ =
        ‖x‖ * ‖y‖ * (ρ * ‖N‖ ^ 2 + M ⟨0, hq⟩ * ‖N‖ * √(1 - ρ ^ 2)) ∧
      (N ≠ 0 → cosineSimilarity (unnormalizedProjLinearMap Q x) (unnormalizedProjLinearMap Q y) =
        (ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2)) / √((ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2)) ^ 2 +
          (1 - ρ ^ 2) * ∑ j : Fin q, if j.1 = 0 then 0 else (M j) ^ 2)) := by
  intro ρ N M
  set r := orthoRepVec hn hx hy; set H := unnormalizedProjLinearMap Q r
  set U := householderAxis0 hq N
  set e₀ : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single ⟨0, hq⟩ 1
  have hU := householderAxis0_mem_unitaryGroup hq N
  have hUN := householderAxis0_toEuclideanLin_self hq N
  have hQx : unnormalizedProjLinearMap Q x = ‖x‖ • (ρ • N + √(1 - ρ ^ 2) • H) := by
    conv_lhs => rw [← norm_smul_unitVec hx, unitVec_eq_orthoRepVec hn hx hy]
    simp [N, H, r, ρ, rotVecN_of_two_le]
  have hQy : unnormalizedProjLinearMap Q y = ‖y‖ • N := by
    (conv_lhs => rw [← norm_smul_unitVec hy]); simp [N, rotVecN_of_two_le]
  let W : EuclideanSpace ℝ (Fin q) := (ρ * ‖N‖) • e₀ + √(1 - ρ ^ 2) • M
  have hUW : U.toEuclideanLin (ρ • N + √(1 - ρ ^ 2) • H) = W := by
    rw [map_add, map_smul, map_smul, hUN, show U.toEuclideanLin H = M from rfl, smul_smul]
  have hMe₀ : ⟪M, e₀⟫ = M ⟨0, hq⟩ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (⟨0, hq⟩ : Fin q)] <;> simp +contextual [e₀]
  have hinner_base : ⟪ρ • N + √(1 - ρ ^ 2) • H, N⟫ =
      ‖N‖ * (ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2)) := by
    rw [← inner_toEuclideanLin_of_mem_unitaryGroup hU, hUW, hUN, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, show ‖e₀‖ = 1 by simp [e₀], hMe₀, starRingEnd_apply,
      star_trivial]; ring
  refine ⟨by rw [hQx, hQy, inner_smul_left, inner_smul_right, conj_trivial, hinner_base]; ring,
    fun hN0 ↦ ?_⟩
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp (abs_cosineSimilarity_le_one x y)]
  have hW_norm_sq : ‖W‖ ^ 2 = (ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2)) ^ 2 +
      (1 - ρ ^ 2) * ∑ j : Fin q, if j.1 = 0 then 0 else (M j) ^ 2 := by
    rw [norm_sq_eq_head_add_subvecTailNormSq hq W, show W ⟨0, hq⟩ =
        ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2) by simp [W, e₀, mul_comm],
      subvecTailNormSq_def, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [mul_zero]
    · have hj0 : j ≠ ⟨0, hq⟩ := fun h ↦ hj (congrArg Fin.val h)
      rw [show W j = √(1 - ρ ^ 2) * M j by simp [W, e₀, hj0], mul_pow, Real.sq_sqrt h1ρ]
  rw [hQx, hQy, cosineSimilarity_smul_left_pos (norm_pos_iff.mpr hx),
    cosineSimilarity_smul_right_pos (norm_pos_iff.mpr hy), cosineSimilarity_def, hinner_base,
    ← norm_toEuclideanLin_of_mem_unitaryGroup hU (ρ • N + √(1 - ρ ^ 2) • H), hUW,
    ← Real.sqrt_sq (norm_nonneg W), hW_norm_sq, mul_comm ‖N‖,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hN0)]

/-- **Representation theorem (`2 ≤ n` on `jlGaussianMatrixMeasure q n`)**. -/
theorem representationTheorem_of_two_le {q n : ℕ} (hq : 0 < q) (hn : 2 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    let ρ := cosineSimilarity x y; let M := rotVecM_of_two_le hq hn hx hy (q := q)
    let N := rotVecN_of_two_le y (q := q)
    HasLaw M (multivariateGaussian 0 1) (jlGaussianMatrixMeasure q n) ∧
      HasLaw N (multivariateGaussian 0 1) (jlGaussianMatrixMeasure q n) ∧
      IndepFun M N (jlGaussianMatrixMeasure q n) ∧
      HasLaw (fun Q ↦ (M Q, N Q)) ((multivariateGaussian 0 1).prod (multivariateGaussian 0 1))
        (jlGaussianMatrixMeasure q n) ∧
      (∀ Q, ⟪unnormalizedProjLinearMap Q x, unnormalizedProjLinearMap Q y⟫ =
        ‖x‖ * ‖y‖ * (ρ * ‖N Q‖ ^ 2 + M Q ⟨0, hq⟩ * ‖N Q‖ * √(1 - ρ ^ 2))) ∧
      (∀ Q, N Q ≠ 0 → cosineSimilarity (unnormalizedProjLinearMap Q x)
          (unnormalizedProjLinearMap Q y) = (ρ * ‖N Q‖ + M Q ⟨0, hq⟩ * √(1 - ρ ^ 2)) /
        √((ρ * ‖N Q‖ + M Q ⟨0, hq⟩ * √(1 - ρ ^ 2)) ^ 2 +
          (1 - ρ ^ 2) * ∑ j : Fin q, if j.1 = 0 then 0 else (M Q j) ^ 2)) ∧
      (∀ᵐ Q ∂jlGaussianMatrixMeasure q n, cosineSimilarity (unnormalizedProjLinearMap Q x)
          (unnormalizedProjLinearMap Q y) = (ρ * ‖N Q‖ + M Q ⟨0, hq⟩ * √(1 - ρ ^ 2)) /
        √((ρ * ‖N Q‖ + M Q ⟨0, hq⟩ * √(1 - ρ ^ 2)) ^ 2 +
          (1 - ρ ^ 2) * ∑ j : Fin q, if j.1 = 0 then 0 else (M Q j) ^ 2)) := by
  intro ρ M N
  have hH := hasLaw_unnormalizedProjLinearMap_unitVec (q := q) (norm_orthoRepVec hn hx hy)
  have hN := hasLaw_unnormalizedProjLinearMap_unitVec (q := q) (norm_unitVec_of_ne_zero hy)
  have hHN := indepFun_unnormalizedProjLinearMap_of_orthonormal (q := q)
    (norm_orthoRepVec hn hx hy) (norm_unitVec_of_ne_zero hy) (inner_orthoRepVec_unitVec hn hx hy)
  have hUm := measurable_householderAxis0 hq; have hUu := householderAxis0_mem_unitaryGroup hq
  have halg := representation_algebra_of_two_le hq hn hx hy
  exact ⟨lem_rotation_argument_hasLaw_fst hUm hUu hH hN hHN, hN,
    lem_rotation_argument_indepFun hUm hUu hH hN hHN, lem_rotation_argument hUm hUu hH hN hHN,
    fun Q ↦ (halg Q).1, fun Q ↦ (halg Q).2,
    (ae_ne_zero_of_multivariateGaussian hq hN).mono fun Q hQ ↦ (halg Q).2 hQ⟩

/-- Extended projection probability space `jlGaussianMatrixMeasure q n × N(0, I_q)`. -/
noncomputable def extProjMeasure (q n : ℕ) :
    Measure ((Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)) :=
  (jlGaussianMatrixMeasure q n).prod (multivariateGaussian 0 1)
lemma extProjMeasure_def (q n : ℕ) :
    extProjMeasure q n = (jlGaussianMatrixMeasure q n).prod (multivariateGaussian 0 1) := by rfl
instance isProbabilityMeasure_extProjMeasure (q n : ℕ) :
    IsProbabilityMeasure (extProjMeasure q n) := by rw [extProjMeasure_def]; infer_instance
lemma measurePreserving_fst_extProjMeasure (q n : ℕ) :
    MeasurePreserving Prod.fst (extProjMeasure q n) (jlGaussianMatrixMeasure q n) :=
  measurePreserving_fst

/-- Canonical `N` on `(Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)` (`N = Q ỹ`). -/
noncomputable def rotVecN {q n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (p : (Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  unnormalizedProjLinearMap p.1 (unitVec y)
lemma rotVecN_def {q n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (p : (Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)) :
    rotVecN y p = unnormalizedProjLinearMap p.1 (unitVec y) := by rfl

/-- Canonical `M` on `(Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)` (`U(Q ỹ)(Q r)` for `2 ≤ n`,
and the auxiliary standard normal factor `p.2` when `n < 2`). -/
noncomputable def rotVecM {q n : ℕ} (hq : 0 < q) (x y : EuclideanSpace ℝ (Fin n))
    (p : (Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  @dite _ (2 ≤ n ∧ x ≠ 0 ∧ y ≠ 0) (Classical.propDecidable _)
    (fun h ↦ rotVecM_of_two_le hq h.1 h.2.1 h.2.2 p.1) (fun _ ↦ p.2)
lemma rotVecM_eq_of_two_le {q n : ℕ} (hq : 0 < q) (hn : 2 ≤ n) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) (p : (Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)) :
    rotVecM hq x y p = rotVecM_of_two_le hq hn hx hy p.1 := by
  dsimp only [rotVecM]; split_ifs with h <;> first | rfl | exact absurd ⟨hn, hx, hy⟩ h
lemma rotVecM_eq_snd_of_lt_two {q n : ℕ} (hq : 0 < q) (hn : n < 2) (x y : EuclideanSpace ℝ (Fin n))
    (p : (Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)) : rotVecM hq x y p = p.2 := by
  dsimp only [rotVecM]; split_ifs with h <;> first | omega | rfl

private lemma abs_cosineSimilarity_eq_one_of_fin_one {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ≠ 0) (hy : y ≠ 0) : |cosineSimilarity x y| = 1 := by
  have hnorm (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
    rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
  have hy0 : y 0 ≠ 0 := fun h ↦ hy (by ext i; fin_cases i; exact h)
  rw [cosineSimilarity_def, show ⟪x, y⟫ = x 0 * y 0 by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm], hnorm x, hnorm y, abs_div,
    abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (y 0))),
    div_self (mul_ne_zero (abs_ne_zero.mpr hx0) (abs_ne_zero.mpr hy0))]

private lemma representation_fin_one {q : ℕ} (hq : 0 < q) {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ≠ 0) (hy : y ≠ 0) (p : (Fin q → Fin 1 → ℝ) × EuclideanSpace ℝ (Fin q)) :
    let ρ := cosineSimilarity x y; let M := rotVecM hq x y p; let N := rotVecN y p
    ⟪unnormalizedProjLinearMap p.1 x, unnormalizedProjLinearMap p.1 y⟫ =
        ‖x‖ * ‖y‖ * (ρ * ‖N‖ ^ 2 + M ⟨0, hq⟩ * ‖N‖ * √(1 - ρ ^ 2)) ∧
      (N ≠ 0 → cosineSimilarity (unnormalizedProjLinearMap p.1 x)
          (unnormalizedProjLinearMap p.1 y) = (ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2)) /
        √((ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2)) ^ 2 +
          (1 - ρ ^ 2) * ∑ j : Fin q, if j.1 = 0 then 0 else (M j) ^ 2)) := by
  intro ρ M N
  have hρ_abs : |ρ| = 1 := abs_cosineSimilarity_eq_one_of_fin_one hx hy
  have h1ρ : 1 - ρ ^ 2 = 0 := by rw [← sq_abs ρ, hρ_abs]; norm_num
  have hQx : unnormalizedProjLinearMap p.1 x = (‖x‖ * ρ) • N := by
    (conv_lhs => rw [← norm_smul_unitVec hx, unitVec_eq_smul_of_abs_cos_eq_one hx hy hρ_abs])
    simp [N, ρ, rotVecN_def, smul_smul]
  have hQy : unnormalizedProjLinearMap p.1 y = ‖y‖ • N := by
    (conv_lhs => rw [← norm_smul_unitVec hy]); simp [N, rotVecN_def]
  refine ⟨by rw [hQx, hQy, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, h1ρ, Real.sqrt_zero, mul_zero, add_zero]; ring, fun hp ↦ ?_⟩
  rw [hQx, hQy, cosineSimilarity_smul_right_pos (norm_pos_iff.mpr hy)]
  rcases abs_eq (zero_le_one' ℝ) |>.mp hρ_abs with h1 | hneg1
  · rw [h1, mul_one, cosineSimilarity_smul_left_pos (norm_pos_iff.mpr hx),
      cosineSimilarity_self_of_ne_zero hp]; simp [norm_ne_zero_iff.mpr hp]
  · rw [hneg1, mul_neg_one, cosineSimilarity_smul_left_neg
      (neg_lt_zero.mpr (norm_pos_iff.mpr hx)), cosineSimilarity_self_of_ne_zero hp]
    simp [norm_ne_zero_iff.mpr hp]

/-- **General Orthogonal Representation Theorem (`representationTheorem`)** for all
`1 ≤ q` and nonzero `x, y : EuclideanSpace ℝ (Fin n)` on `extProjMeasure q n`. -/
theorem representationTheorem {q n : ℕ} (hq : 0 < q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    let ρ := cosineSimilarity x y; let M := rotVecM hq x y (q := q); let N := rotVecN y (q := q)
    HasLaw M (multivariateGaussian 0 1) (extProjMeasure q n) ∧
      HasLaw N (multivariateGaussian 0 1) (extProjMeasure q n) ∧
      IndepFun M N (extProjMeasure q n) ∧
      HasLaw (fun p ↦ (M p, N p)) ((multivariateGaussian 0 1).prod (multivariateGaussian 0 1))
        (extProjMeasure q n) ∧
      (∀ p, ⟪unnormalizedProjLinearMap p.1 x, unnormalizedProjLinearMap p.1 y⟫ =
        ‖x‖ * ‖y‖ * (ρ * ‖N p‖ ^ 2 + M p ⟨0, hq⟩ * ‖N p‖ * √(1 - ρ ^ 2))) ∧
      (∀ p, N p ≠ 0 → cosineSimilarity (unnormalizedProjLinearMap p.1 x)
          (unnormalizedProjLinearMap p.1 y) = (ρ * ‖N p‖ + M p ⟨0, hq⟩ * √(1 - ρ ^ 2)) /
        √((ρ * ‖N p‖ + M p ⟨0, hq⟩ * √(1 - ρ ^ 2)) ^ 2 +
          (1 - ρ ^ 2) * ∑ j : Fin q, if j.1 = 0 then 0 else (M p j) ^ 2)) ∧
      (∀ᵐ p ∂extProjMeasure q n, cosineSimilarity (unnormalizedProjLinearMap p.1 x)
          (unnormalizedProjLinearMap p.1 y) = (ρ * ‖N p‖ + M p ⟨0, hq⟩ * √(1 - ρ ^ 2)) /
        √((ρ * ‖N p‖ + M p ⟨0, hq⟩ * √(1 - ρ ^ 2)) ^ 2 +
          (1 - ρ ^ 2) * ∑ j : Fin q, if j.1 = 0 then 0 else (M p j) ^ 2)) := by
  intro ρ M N
  by_cases hn2 : 2 ≤ n
  · obtain ⟨hM0, hN0, _, hpair0, hdot0, hcos_pt0, _⟩ :=
      representationTheorem_of_two_le hq hn2 hx hy
    have hM_eq : M = rotVecM_of_two_le hq hn2 hx hy ∘ Prod.fst :=
      funext fun p ↦ rotVecM_eq_of_two_le hq hn2 hx hy p
    have hfst := (measurePreserving_fst_extProjMeasure q n).hasLaw
    have hM := hM_eq ▸ hM0.comp hfst
    have hN : HasLaw N (multivariateGaussian 0 1) (extProjMeasure q n) :=
      (rfl : N = rotVecN_of_two_le y ∘ Prod.fst) ▸ hN0.comp hfst
    have hpair := (funext fun p ↦ Prod.ext (congrFun hM_eq p) rfl : (fun p ↦ (M p, N p)) =
      (fun Q ↦ (rotVecM_of_two_le hq hn2 hx hy Q, rotVecN_of_two_le y Q)) ∘ Prod.fst) ▸
      hpair0.comp hfst
    refine ⟨hM, hN, (indepFun_iff_hasLaw_prodMk_prod hM hN).mpr hpair, hpair,
      fun p ↦ by simpa only [rotVecM_eq_of_two_le hq hn2 hx hy p, ρ, M, N, rotVecN_def,
        rotVecN_of_two_le_def] using hdot0 p.1,
      fun p hp ↦ by simpa only [rotVecM_eq_of_two_le hq hn2 hx hy p, ρ, M, N, rotVecN_def,
        rotVecN_of_two_le_def] using hcos_pt0 p.1 hp,
      (ae_ne_zero_of_multivariateGaussian hq hN).mono fun p hp ↦ by
        simpa only [rotVecM_eq_of_two_le hq hn2 hx hy p, ρ, M, N, rotVecN_def,
          rotVecN_of_two_le_def] using hcos_pt0 p.1 hp⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ hx (by subst h; ext i; exact Fin.elim0 i)
    obtain rfl : n = 1 := by omega
    have hM_eq : M = Prod.snd := funext fun p ↦ rotVecM_eq_snd_of_lt_two hq (by omega) x y p
    have hM : HasLaw M (multivariateGaussian 0 1) (extProjMeasure q 1) := by
      rw [hM_eq, extProjMeasure_def]; exact measurePreserving_snd.hasLaw
    have hN : HasLaw N (multivariateGaussian 0 1) (extProjMeasure q 1) :=
      (rfl : N = rotVecN_of_two_le y ∘ Prod.fst) ▸ (hasLaw_unnormalizedProjLinearMap_unitVec
        (norm_unitVec_of_ne_zero hy)).comp (measurePreserving_fst_extProjMeasure q 1).hasLaw
    have hMN : IndepFun M N (extProjMeasure q 1) := by
      rw [hM_eq, extProjMeasure_def]
      exact (indepFun_prod (measurable_unnormalizedProjLinearMap (unitVec y)) measurable_id).symm
    have h1 := representation_fin_one hq hx hy
    exact ⟨hM, hN, hMN, (indepFun_iff_hasLaw_prodMk_prod hM hN).mp hMN,
      fun p ↦ (h1 p).1, fun p ↦ (h1 p).2,
      (ae_ne_zero_of_multivariateGaussian hq hN).mono fun p hp ↦ (h1 p).2 hp⟩

end RepresentationTheorem

end Papers.arxiv_2404_10148
