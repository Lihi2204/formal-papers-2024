module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Rawat, Haripada Roy, "Fractional
   Hardy's inequality for half-spaces in the Heisenberg group", arXiv:2412.07439,
   https://arxiv.org/abs/2412.07439, DOI: https://doi.org/10.1016/j.jmaa.2025.129674. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.Group

import PaperLib.Analysis.HeisenbergHeat.WeightConvolution

/-!
# Horizontal Geometry, Product Volume, Balls, and Cylinders in $\mathbb{H}^n$

Foundational horizontal geometry and Haar measure decompositions on `HeisenbergGroupN n` for
`arXiv:2412.07439`: the $2n$-dimensional Euclidean horizontal plane `HorizSpace n`, horizontal
projection `horizProj`, quartic Korányi distance bound `dist_pow_four_le`, squared sub-gradient
norm `subGradientSq`, measure-preserving horizontal-vertical product equivalence
`measurableEquivHorizProd`, box volumes and coordinate/vertical/cylindrical null sets, Korányi
balls `koranyiBall`, and infinite horizontal cylinders `horizCylinder`.

## Main declarations

- `Papers.arxiv_2412_07439.HorizSpace`, `Papers.arxiv_2412_07439.horizProj`,
  `Papers.arxiv_2412_07439.dist_pow_four_le`, `Papers.arxiv_2412_07439.subGradientSq`
- `Papers.arxiv_2412_07439.measurableEquivHorizProd`, `Papers.arxiv_2412_07439.volume_box`,
  `Papers.arxiv_2412_07439.volume_horizProj_eq_zero`,
  `Papers.arxiv_2412_07439.volume_norm_horizProj_eq_zero`
- `Papers.arxiv_2412_07439.koranyiBall`, `Papers.arxiv_2412_07439.volume_ball_eq`,
  `Papers.arxiv_2412_07439.horizCylinder`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 1 (`\label{set B_r}`, lines 185–207):
    `Papers.arxiv_2412_07439.HorizSpace`, `Papers.arxiv_2412_07439.horizProj`,
    `Papers.arxiv_2412_07439.dist_pow_four_le`, `Papers.arxiv_2412_07439.subGradientSq`,
    `Papers.arxiv_2412_07439.measurableEquivHorizProd`, `Papers.arxiv_2412_07439.koranyiBall`,
    `Papers.arxiv_2412_07439.volume_ball_eq`, `Papers.arxiv_2412_07439.horizCylinder`.

## Formalization Notes

None. (`HeisenbergGroupN n` uses `(η * ζ).τ = η.τ + ζ.τ + 2 (⟪η.x, ζ.y⟫ - ⟪ζ.x, η.y⟫)`, isomorphic
to `(x, y, t) ∘ (x', y', t') = (x + x', y + y', t + t' + 2 ⟪y, x'⟫ - 2 ⟪x, y'⟫)` via `t ↦ -t`.)
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Horizontal Projection and Euclidean Horizontal Plane -/

section HorizontalPlane
variable {n : ℕ}

/-- The $2n$-dimensional Euclidean horizontal plane with $\ell^2$ product norm. -/
abbrev HorizSpace (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Horizontal projection $\xi = (x, y, \tau) \mapsto z = (x, y)$ onto `HorizSpace n`. -/
def horizProj (ξ : HeisenbergGroupN n) : HorizSpace n := WithLp.toLp 2 (ξ.x, ξ.y)

/-- Definitional unfolding of `horizProj`. -/
theorem horizProj_def (ξ : HeisenbergGroupN n) :
    horizProj ξ = WithLp.toLp 2 (ξ.x, ξ.y) := by rfl

@[simp, grind =] theorem horizProj_fst (ξ : HeisenbergGroupN n) :
    (horizProj ξ).fst = ξ.x := by rfl
@[simp, grind =] theorem horizProj_snd (ξ : HeisenbergGroupN n) :
    (horizProj ξ).snd = ξ.y := by rfl
@[simp, grind =] theorem horizProj_one :
    horizProj (1 : HeisenbergGroupN n) = 0 := by rfl
@[simp, grind =] theorem horizProj_inv (ξ : HeisenbergGroupN n) :
    horizProj ξ⁻¹ = -horizProj ξ := by rfl
@[simp, grind =] theorem horizProj_mul (η ζ : HeisenbergGroupN n) :
    horizProj (η * ζ) = horizProj η + horizProj ζ := by rfl
@[simp, grind =] theorem horizProj_dilation (r : ℝ) (ξ : HeisenbergGroupN n) :
    horizProj (dilation r ξ) = r • horizProj ξ := by rfl

/-- Continuity of the first horizontal coordinate `ξ ↦ ξ.x` on `HeisenbergGroupN n`. -/
theorem continuous_x : Continuous (fun ξ : HeisenbergGroupN n ↦ ξ.x) :=
  continuous_fst.comp homeomorphProd.continuous

/-- Continuity of the second horizontal coordinate `ξ ↦ ξ.y` on `HeisenbergGroupN n`. -/
theorem continuous_y : Continuous (fun ξ : HeisenbergGroupN n ↦ ξ.y) :=
  continuous_fst.comp (continuous_snd.comp homeomorphProd.continuous)

/-- Continuity of the vertical coordinate `ξ ↦ ξ.τ` on `HeisenbergGroupN n`. -/
theorem continuous_τ : Continuous (fun ξ : HeisenbergGroupN n ↦ ξ.τ) :=
  continuous_snd.comp (continuous_snd.comp homeomorphProd.continuous)

/-- Continuity of the horizontal projection `horizProj` on `HeisenbergGroupN n`. -/
theorem continuous_horizProj : Continuous (horizProj (n := n)) :=
  (WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
    (continuous_x.prodMk continuous_y)

/-- Borel measurability of `horizProj` on `HeisenbergGroupN n`. -/
theorem measurable_horizProj : Measurable (horizProj (n := n)) := continuous_horizProj.measurable

/-- Squared Euclidean norm of `horizProj ξ`: `‖horizProj ξ‖ ^ 2 = ‖ξ.x‖ ^ 2 + ‖ξ.y‖ ^ 2`. -/
theorem norm_horizProj_sq (ξ : HeisenbergGroupN n) :
    ‖horizProj ξ‖ ^ 2 = ‖ξ.x‖ ^ 2 + ‖ξ.y‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (horizProj ξ)

/-- Fourth-power identity `koranyiNorm ξ ^ 4 = ‖horizProj ξ‖ ^ 4 + ξ.τ ^ 2`. -/
theorem koranyiNorm_pow_four_eq_horizProj (ξ : HeisenbergGroupN n) :
    koranyiNorm ξ ^ 4 = ‖horizProj ξ‖ ^ 4 + ξ.τ ^ 2 := by
  rw [koranyiNorm_pow_four, ← norm_horizProj_sq]; ring

/-- The Euclidean norm of `horizProj ξ` is bounded above by `koranyiNorm ξ`. -/
theorem norm_horizProj_le_koranyiNorm (ξ : HeisenbergGroupN n) : ‖horizProj ξ‖ ≤ koranyiNorm ξ :=
  le_of_sq_le_sq (by rw [norm_horizProj_sq]; exact norm_sq_add_norm_sq_le_koranyiNorm_sq ξ)
    (koranyiNorm_nonneg ξ)

/-- `horizProj` is $1$-Lipschitz: `‖horizProj η - horizProj ζ‖ ≤ dist η ζ`. -/
theorem norm_horizProj_sub_le_dist (η ζ : HeisenbergGroupN n) :
    ‖horizProj η - horizProj ζ‖ ≤ dist η ζ := by
  rw [show horizProj η - horizProj ζ = horizProj (ζ⁻¹ * η) by
    rw [horizProj_mul, horizProj_inv, neg_add_eq_sub], dist_eq]
  exact norm_horizProj_le_koranyiNorm (ζ⁻¹ * η)

/-- Real dimension of `HorizSpace n`: `Module.finrank ℝ (HorizSpace n) = 2 * n`. -/
theorem finrank_horizSpace : Module.finrank ℝ (HorizSpace n) = 2 * n := by
  rw [LinearEquiv.finrank_eq
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
    Module.finrank_prod, finrank_euclideanSpace_fin]; omega

/-- Quartic Korányi distance upper bound in terms of horizontal and vertical increments. -/
theorem dist_pow_four_le (ξ ξ' : HeisenbergGroupN n) :
    dist ξ' ξ ^ 4 ≤ ‖horizProj ξ' - horizProj ξ‖ ^ 4 + 2 * (ξ'.τ - ξ.τ) ^ 2 +
      8 * ‖horizProj ξ‖ ^ 2 * ‖horizProj ξ' - horizProj ξ‖ ^ 2 := by
  rw [dist_eq, koranyiNorm_pow_four_eq_horizProj, horizProj_mul, horizProj_inv, neg_add_eq_sub]
  let w : HorizSpace n := WithLp.toLp 2 (ξ.y, -ξ.x)
  have hw_norm : ‖w‖ ^ 2 = ‖horizProj ξ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, norm_horizProj_sq]
    change ‖ξ.y‖ ^ 2 + ‖-ξ.x‖ ^ 2 = ‖ξ.x‖ ^ 2 + ‖ξ.y‖ ^ 2; rw [norm_neg]; ring
  have hτ : (ξ⁻¹ * ξ').τ = (ξ'.τ - ξ.τ) + 2 * inner ℝ w (horizProj ξ' - horizProj ξ) := by
    rw [WithLp.prod_inner_apply]
    change (ξ⁻¹ * ξ').τ =
      (ξ'.τ - ξ.τ) + 2 * (inner ℝ ξ.y (ξ'.x - ξ.x) + inner ℝ (-ξ.x) (ξ'.y - ξ.y))
    simp only [mul_τ, inv_x, inv_y, inv_τ, inner_neg_left, inner_neg_right, inner_sub_right,
      real_inner_comm ξ.y]; ring
  have hcs : (inner ℝ w (horizProj ξ' - horizProj ξ)) ^ 2 ≤
      ‖horizProj ξ‖ ^ 2 * ‖horizProj ξ' - horizProj ξ‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm w (horizProj ξ' - horizProj ξ)) 2
    rwa [sq_abs, mul_pow, hw_norm] at h
  rw [hτ]; nlinarith [sq_nonneg ((ξ'.τ - ξ.τ) - 2 * inner ℝ w (horizProj ξ' - horizProj ξ))]

/-- Squared Euclidean norm of the Heisenberg sub-gradient
$|\nabla_{\mathbb{H}^n}(u)(\xi)|^2 = \sum_{i=1}^n (|X_i(u)(\xi)|^2 + |Y_i(u)(\xi)|^2)$. -/
noncomputable def subGradientSq (u : HeisenbergGroupN n → ℝ) (ξ : HeisenbergGroupN n) : ℝ :=
  ∑ i : Fin n, (leftFieldX i u ξ ^ 2 + leftFieldY i u ξ ^ 2)

/-- Definitional unfolding of `subGradientSq`. -/
theorem subGradientSq_def (u : HeisenbergGroupN n → ℝ) (ξ : HeisenbergGroupN n) :
    subGradientSq u ξ = ∑ i : Fin n, (leftFieldX i u ξ ^ 2 + leftFieldY i u ξ ^ 2) := by rfl

/-- Nonnegativity of `subGradientSq u ξ`. -/
theorem subGradientSq_nonneg (u : HeisenbergGroupN n → ℝ) (ξ : HeisenbergGroupN n) :
    0 ≤ subGradientSq u ξ :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp, grind =] theorem subGradientSq_zero (ξ : HeisenbergGroupN n) :
    subGradientSq 0 ξ = 0 := by
  simp [subGradientSq_def, leftFieldX_def, leftFieldY_def]

@[simp] theorem subGradientSq_const (c : ℝ) (ξ : HeisenbergGroupN n) :
    subGradientSq (fun _ ↦ c) ξ = 0 := by
  simp [subGradientSq_def, leftFieldX_def, leftFieldY_def]

/-- Left-translation invariance of `subGradientSq`. -/
theorem subGradientSq_comp_mul_left (u : HeisenbergGroupN n → ℝ) (g ξ : HeisenbergGroupN n) :
    subGradientSq (fun η ↦ u (g * η)) ξ = subGradientSq u (g * ξ) := by
  simp only [subGradientSq_def, leftFieldX_comp_mul_left, leftFieldY_comp_mul_left]

/-- Anisotropic dilation scaling of `subGradientSq`. -/
theorem subGradientSq_comp_dilation (r : ℝ) (u : HeisenbergGroupN n → ℝ) (ξ : HeisenbergGroupN n) :
    subGradientSq (fun η ↦ u (dilation r η)) ξ = r ^ 2 * subGradientSq u (dilation r ξ) := by
  simp only [subGradientSq_def, leftFieldX_comp_dilation, leftFieldY_comp_dilation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end HorizontalPlane

/-! ### 2. Measure-Preserving Product Decompositions, Balls, Cylinders, and Null Sets -/

section MeasureAndBalls
variable {n : ℕ}

/-- `volume` on `HeisenbergGroupN n` is a left Haar measure. -/
scoped instance instIsHaarMeasureVolume : (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure :=
  haarMeasure_eq_volume (n := n) ▸ HomogeneousGroup.instIsHaarMeasureHaarMeasure

/-- Closed Korányi balls in `HeisenbergGroupN n` are compact (`ProperSpace`). -/
scoped instance instProperSpace : ProperSpace (HeisenbergGroupN n) where
  isCompact_closedBall η r := by
    rcases lt_or_ge r 0 with hr | hr
    · simp [Metric.closedBall_eq_empty.mpr hr]
    · have h1 : IsCompact (Metric.closedBall (1 : HeisenbergGroupN n) r) := by
        refine (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).prod
            ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).prod
              (isCompact_closedBall (0 : ℝ) (r ^ 2)))).image
          homeomorphProd.symm.continuous).of_isClosed_subset Metric.isClosed_closedBall
          fun ξ hξ ↦ ?_
        have hnorm : koranyiNorm ξ ≤ r := by simpa [Metric.mem_closedBall] using hξ
        refine ⟨homeomorphProd ξ, ⟨?_, ?_, ?_⟩, homeomorphProd.symm_apply_apply ξ⟩
        · simpa using (norm_x_le_koranyiNorm ξ).trans hnorm
        · simpa using (norm_y_le_koranyiNorm ξ).trans hnorm
        · simpa using (abs_τ_le_koranyiNorm_sq ξ).trans
            (pow_le_pow_left₀ (koranyiNorm_nonneg ξ) hnorm 2)
      have himg : Metric.closedBall η r = (fun ξ ↦ η * ξ) '' Metric.closedBall 1 r := by
        ext ξ; exact ⟨fun hξ ↦ ⟨η⁻¹ * ξ, by simpa [Metric.mem_closedBall, dist_eq] using hξ,
          mul_inv_cancel_left η ξ⟩, by rintro ⟨ζ, hζ, rfl⟩; simpa [dist_eq] using hζ⟩
      exact himg ▸ h1.image (isometry_mul_left η).continuous

/-- Measurable equivalence `HeisenbergGroupN n ≃ᵐ HorizSpace n × ℝ` sending
`ξ ↦ (horizProj ξ, ξ.τ)`. -/
noncomputable def measurableEquivHorizProd : HeisenbergGroupN n ≃ᵐ HorizSpace n × ℝ :=
  measurableEquivProd.trans <| MeasurableEquiv.prodAssoc.symm.trans <|
    MeasurableEquiv.prodCongr
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (.refl ℝ)

@[simp, grind =] theorem measurableEquivHorizProd_apply (ξ : HeisenbergGroupN n) :
    measurableEquivHorizProd ξ = (horizProj ξ, ξ.τ) := by rfl

@[simp, grind =] theorem measurableEquivHorizProd_symm_apply (p : HorizSpace n × ℝ) :
    measurableEquivHorizProd.symm p = ⟨p.1.fst, p.1.snd, p.2⟩ := by rfl

private theorem measurePreserving_measurableEquivProd :
    MeasurePreserving (measurableEquivProd (n := n)) volume volume :=
  (⟨measurableEquivProd.symm.measurable, volume_def.symm⟩ :
    MeasurePreserving (measurableEquivProd (n := n)).symm volume volume).symm

/-- `measurableEquivHorizProd` preserves Lebesgue `volume`. -/
theorem measurePreserving_measurableEquivHorizProd :
    MeasurePreserving (measurableEquivHorizProd (n := n)) volume volume :=
  measurePreserving_measurableEquivProd.trans <| volume_preserving_prodAssoc.symm.trans <|
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).symm.prod (MeasurePreserving.id volume)

/-- `measurableEquivHorizProd.symm` preserves Lebesgue `volume`. -/
theorem measurePreserving_measurableEquivHorizProd_symm :
    MeasurePreserving (measurableEquivHorizProd (n := n)).symm volume volume :=
  measurePreserving_measurableEquivHorizProd.symm

/-- Volume of a horizontal-vertical product set `{ξ | horizProj ξ ∈ S ∧ ξ.τ ∈ I}`. -/
theorem volume_preimage_horizProj_prod_τ (S : Set (HorizSpace n)) (I : Set ℝ) :
    volume {ξ : HeisenbergGroupN n | horizProj ξ ∈ S ∧ ξ.τ ∈ I} = volume S * volume I := by
  have hpre : {ξ : HeisenbergGroupN n | horizProj ξ ∈ S ∧ ξ.τ ∈ I} =
      measurableEquivHorizProd ⁻¹' (S ×ˢ I) := by ext ξ; simp
  rw [hpre, measurePreserving_measurableEquivHorizProd.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod]

/-- Volume of a coordinate box in `HeisenbergGroupN n`. -/
theorem volume_box (A B : Fin n → Set ℝ) (I : Set ℝ) :
    volume {ξ : HeisenbergGroupN n | (∀ i, ξ.x i ∈ A i) ∧ (∀ i, ξ.y i ∈ B i) ∧ ξ.τ ∈ I} =
      (∏ i, volume (A i)) * (∏ i, volume (B i)) * volume I := by
  let SX := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Set.pi Set.univ A
  let SY := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Set.pi Set.univ B
  have hpre : {ξ : HeisenbergGroupN n | (∀ i, ξ.x i ∈ A i) ∧ (∀ i, ξ.y i ∈ B i) ∧ ξ.τ ∈ I} =
      measurableEquivProd ⁻¹' (SX ×ˢ (SY ×ˢ I)) := by ext ξ; simp [SX, SY]
  rw [hpre, measurePreserving_measurableEquivProd.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv,
    volume_pi_pi, volume_pi_pi, mul_assoc]

/-- Any first-block horizontal coordinate hyperplane `{ξ | ξ.x i = c}` has zero volume. -/
theorem volume_x_coord_eq_zero (i : Fin n) (c : ℝ) :
    volume {ξ : HeisenbergGroupN n | ξ.x i = c} = 0 := by
  classical
  have hset : {ξ : HeisenbergGroupN n | ξ.x i = c} =
      {ξ | (∀ j, ξ.x j ∈ if j = i then ({c} : Set ℝ) else Set.univ) ∧
        (∀ j, ξ.y j ∈ (Set.univ : Set ℝ)) ∧ ξ.τ ∈ (Set.univ : Set ℝ)} := by
    ext ξ; exact ⟨fun h ↦ ⟨(fun j ↦ by split_ifs with hji <;> [exact hji ▸ h; trivial]),
      fun _ ↦ trivial, trivial⟩, fun ⟨hx, _, _⟩ ↦ by simpa using hx i⟩
  rw [hset, volume_box, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_mul, zero_mul]

/-- Any second-block horizontal coordinate hyperplane `{ξ | ξ.y i = c}` has zero volume. -/
theorem volume_y_coord_eq_zero (i : Fin n) (c : ℝ) :
    volume {ξ : HeisenbergGroupN n | ξ.y i = c} = 0 := by
  classical
  have hset : {ξ : HeisenbergGroupN n | ξ.y i = c} =
      {ξ | (∀ j, ξ.x j ∈ (Set.univ : Set ℝ)) ∧
        (∀ j, ξ.y j ∈ if j = i then ({c} : Set ℝ) else Set.univ) ∧ ξ.τ ∈ (Set.univ : Set ℝ)} := by
    ext ξ; refine ⟨fun h ↦ ⟨fun _ ↦ trivial, ?_, trivial⟩, fun ⟨_, hy, _⟩ ↦ by simpa using hy i⟩
    intro j; split_ifs with hji <;> [exact hji ▸ h; trivial]
  rw [hset, volume_box, Finset.prod_eq_zero (f := fun j ↦ volume (if j = i then ({c} : Set ℝ)
    else Set.univ)) (Finset.mem_univ i) (by simp), mul_zero, zero_mul]

/-- Any vertical hyperplane `{ξ | ξ.τ = c}` has zero Lebesgue volume. -/
theorem volume_τ_eq_zero (c : ℝ) : volume {ξ : HeisenbergGroupN n | ξ.τ = c} = 0 := by
  have hset : {ξ : HeisenbergGroupN n | ξ.τ = c} =
      {ξ | horizProj ξ ∈ (Set.univ : Set (HorizSpace n)) ∧ ξ.τ ∈ ({c} : Set ℝ)} := by ext ξ; simp
  rw [hset, volume_preimage_horizProj_prod_τ, Real.volume_singleton, mul_zero]

/-- For $n \ge 1$, the vertical line `{ξ | horizProj ξ = z₀}` above any `z₀` has zero volume. -/
theorem volume_horizProj_eq_zero [NeZero n] (z₀ : HorizSpace n) :
    volume {ξ : HeisenbergGroupN n | horizProj ξ = z₀} = 0 :=
  measure_mono_null (fun _ hξ ↦ congrArg (fun z : HorizSpace n ↦ z.fst 0) hξ)
    (volume_x_coord_eq_zero 0 (z₀.fst 0))

/-- For $n \ge 1$, any horizontal cylinder boundary `{ξ | ‖horizProj ξ‖ = r}` has zero volume. -/
theorem volume_norm_horizProj_eq_zero [NeZero n] (r : ℝ) :
    volume {ξ : HeisenbergGroupN n | ‖horizProj ξ‖ = r} = 0 := by
  have : Nontrivial (HorizSpace n) :=
    ⟨0, WithLp.toLp 2 (EuclideanSpace.single 0 1, 0), fun h ↦ by
      simpa using congrArg (fun z : HorizSpace n ↦ z.fst 0) h⟩
  have hset : {ξ : HeisenbergGroupN n | ‖horizProj ξ‖ = r} =
      {ξ | horizProj ξ ∈ Metric.sphere (0 : HorizSpace n) r ∧ ξ.τ ∈ (Set.univ : Set ℝ)} := by
    ext ξ; simp
  rw [hset, volume_preimage_horizProj_prod_τ,
    Measure.addHaar_sphere (volume : Measure (HorizSpace n)) 0 r, zero_mul]

/-- Open Korányi ball $B(\xi_0, r) = \{\xi \in \mathbb{H}^n : d(\xi_0^{-1} \cdot \xi) < r\}$. -/
noncomputable abbrev koranyiBall (ξ₀ : HeisenbergGroupN n) (r : ℝ) :
    Set (HeisenbergGroupN n) :=
  Metric.ball ξ₀ r

/-- Membership in `koranyiBall ξ₀ r` via the left-invariant Korányi gauge. -/
theorem mem_koranyiBall_iff {ξ₀ ξ : HeisenbergGroupN n} {r : ℝ} :
    ξ ∈ koranyiBall ξ₀ r ↔ koranyiNorm (ξ₀⁻¹ * ξ) < r := Metric.mem_ball

/-- Exact Haar volume scaling of open Korányi balls: for all $\eta \in \mathbb{H}^n$ and $r \ge 0$,
$\mathrm{vol}(B(\eta, r)) = \mathrm{vol}(\overline{B}(1, 1)) \cdot r^{2n+2}$. -/
theorem volume_ball_eq (η : HeisenbergGroupN n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball η r) = unitKoranyiBallVol n * ENNReal.ofReal (r ^ (2 * n + 2)) := by
  have hunit : volume (Metric.ball (1 : HeisenbergGroupN n) 1) = unitKoranyiBallVol n := by
    refine le_antisymm (unitKoranyiBallVol_def n ▸ measure_mono Metric.ball_subset_closedBall) ?_
    have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s ^ (2 * n + 2)) * unitKoranyiBallVol n)
        (𝓝[<] 1) (𝓝 (ENNReal.ofReal ((1 : ℝ) ^ (2 * n + 2)) * unitKoranyiBallVol n)) :=
      ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.comp (continuous_pow (2 * n + 2))).continuousWithinAt.tendsto)
        (Or.inr (unitKoranyiBallVol_lt_top n).ne)
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ENNReal.ofReal (s ^ (2 * n + 2)) * unitKoranyiBallVol n ≤
        volume (Metric.ball (1 : HeisenbergGroupN n) 1) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [← show s ^ (2 * n + 2 : ℝ) = s ^ (2 * n + 2) by
        rw [show (2 * n + 2 : ℝ) = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
        unitKoranyiBallVol_def, ← volume_image_dilation hs.1]
      refine measure_mono ?_; rintro _ ⟨ξ, hξ, rfl⟩
      have hξ' : koranyiNorm ξ ≤ 1 := by simpa [Metric.mem_closedBall] using hξ
      rw [Metric.mem_ball, dist_one_right, koranyiNorm_dilation, abs_of_pos hs.1]
      nlinarith [hs.1, hs.2, koranyiNorm_nonneg ξ]
    simpa using le_of_tendsto htend hev
  rcases hr.eq_or_lt with rfl | hpos
  · simp [zero_pow (by omega : 2 * n + 2 ≠ 0)]
  · have hdil : dilation r '' Metric.ball (1 : HeisenbergGroupN n) 1 = Metric.ball 1 r := by
      ext ζ; refine ⟨?_, fun hζ ↦ ⟨dilation r⁻¹ ζ, ?_,
        by rw [dilation_dilation, mul_inv_cancel₀ hpos.ne', dilation_one]⟩⟩
      · rintro ⟨ξ, hξ, rfl⟩; have : koranyiNorm ξ < 1 := by simpa [Metric.mem_ball] using hξ
        rw [Metric.mem_ball, dist_one_right, koranyiNorm_dilation, abs_of_pos hpos]; nlinarith
      · rw [Metric.mem_ball, dist_one_right, koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hpos)]
        exact (inv_mul_lt_iff₀ hpos).mpr (by simpa [Metric.mem_ball] using hζ)
    rw [show Metric.ball η r = (fun ζ ↦ η⁻¹ * ζ) ⁻¹' Metric.ball 1 r by
        ext; simp [Metric.mem_ball, dist_eq],
      measure_preimage_mul, ← hdil, volume_image_dilation hpos, hunit,
      show (r ^ (2 * n + 2 : ℝ)) = r ^ (2 * n + 2) by
        rw [show (2 * n + 2 : ℝ) = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
      mul_comm]

/-- Infinite vertical cylinder `B_z(z₀, r) = {ξ ∈ ℍⁿ | ‖horizProj ξ - z₀‖ < r}`. -/
def horizCylinder (z₀ : HorizSpace n) (r : ℝ) : Set (HeisenbergGroupN n) :=
  {ξ | ‖horizProj ξ - z₀‖ < r}

/-- Definitional unfolding of `horizCylinder`. -/
theorem horizCylinder_def (z₀ : HorizSpace n) (r : ℝ) :
    horizCylinder z₀ r = {ξ | ‖horizProj ξ - z₀‖ < r} := by rfl

@[simp, grind =] theorem mem_horizCylinder_iff {z₀ : HorizSpace n} {r : ℝ}
    {ξ : HeisenbergGroupN n} : ξ ∈ horizCylinder z₀ r ↔ ‖horizProj ξ - z₀‖ < r := by rfl

/-- Every infinite horizontal cylinder `horizCylinder z₀ r` is open. -/
theorem isOpen_horizCylinder (z₀ : HorizSpace n) (r : ℝ) : IsOpen (horizCylinder z₀ r) := by
  rw [show horizCylinder z₀ r = horizProj ⁻¹' Metric.ball z₀ r by
    ext ξ; simp [Metric.mem_ball, dist_eq_norm]]
  exact Metric.isOpen_ball.preimage continuous_horizProj

/-- Every infinite horizontal cylinder `horizCylinder z₀ r` is Borel measurable. -/
theorem measurableSet_horizCylinder (z₀ : HorizSpace n) (r : ℝ) :
    MeasurableSet (horizCylinder z₀ r) := (isOpen_horizCylinder z₀ r).measurableSet

/-- Positive anisotropic dilation maps `horizCylinder z₀ s` onto
`horizCylinder (r • z₀) (r * s)`. -/
theorem horizCylinder_dilation {r : ℝ} (hr : 0 < r) (z₀ : HorizSpace n) (s : ℝ) :
    dilation r '' horizCylinder z₀ s = horizCylinder (r • z₀) (r * s) := by
  ext η; refine ⟨?_, fun hη ↦ ⟨dilation r⁻¹ η, ?_,
    by rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one]⟩⟩
  · rintro ⟨ξ, hξ, rfl⟩; rw [mem_horizCylinder_iff] at hξ ⊢
    rw [horizProj_dilation, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left hξ hr
  · rw [mem_horizCylinder_iff] at hη ⊢
    rw [horizProj_dilation, show r⁻¹ • horizProj η - z₀ = r⁻¹ • (horizProj η - r • z₀) by
      rw [smul_sub, inv_smul_smul₀ hr.ne'], norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_lt_iff₀ hr).mpr hη

end MeasureAndBalls

end Papers.arxiv_2412_07439
