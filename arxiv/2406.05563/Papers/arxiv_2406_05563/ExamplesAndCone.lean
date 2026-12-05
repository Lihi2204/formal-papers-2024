module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Montgomery, "The negative energy N-body problem has finite diameter", arXiv:2406.05563,
https://arxiv.org/abs/2406.05563. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Escape-Game Examples and Equidistant to a Rectangular Cone

Formalization of the four model escape-rate examples for subspace arrangements and the analysis
of the equidistant set of a rectangular cone in `ℝ³`, from Richard Montgomery,
*The negative energy N-body problem has finite diameter* (`arXiv:2406.05563`).

## Main declarations

* `Papers.arxiv_2406_05563.infDist_submodule_eq_norm_sub_starProjection`,
  `Papers.arxiv_2406_05563.exists_unit_ray_escape_submodule`,
  `Papers.arxiv_2406_05563.submodule_escape_rate_le_one`:
  exact distance formula, optimal orthogonal unit-ray escape at rate `1`, and `1`-Lipschitz
  upper bound for a proper linear subspace of a finite-dimensional real inner-product space.
* `Papers.arxiv_2406_05563.axesLocus2`,
  `Papers.arxiv_2406_05563.diagUnitVec2`,
  `Papers.arxiv_2406_05563.quadrantDiagUnitVec2`,
  `Papers.arxiv_2406_05563.infDist_axesLocus2`,
  `Papers.arxiv_2406_05563.infDist_axesLocus2_add_smul_diagUnitVec2`,
  `Papers.arxiv_2406_05563.infDist_axesLocus2_add_smul_quadrantDiagUnitVec2`,
  `Papers.arxiv_2406_05563.axesLocus2_escape_rate_from_zero_le`:
  distance `min |q 0| |q 1|` to the union of the coordinate axes in `ℝ²`, quadrant-by-quadrant
  diagonal escape at rate `1 / √2`, and optimality among curves of speed at most `1` from `0`.
* `Papers.arxiv_2406_05563.acuteSector`,
  `Papers.arxiv_2406_05563.bisectorUnitVec`,
  `Papers.arxiv_2406_05563.frontier_acuteSector_eq`,
  `Papers.arxiv_2406_05563.infDist_frontier_acuteSector`,
  `Papers.arxiv_2406_05563.infDist_frontier_acuteSector_add_smul_bisector`,
  `Papers.arxiv_2406_05563.acuteSector_escape_rate_from_zero_le`:
  exact distance to the boundary of an acute planar sector of opening angle `θ_* ∈ (0, π / 2)`,
  unit angle-bisector escape at rate `sin (θ_* / 2)`, and optimality from the vertex `0`.
* `Papers.arxiv_2406_05563.coordHyperplanes`,
  `Papers.arxiv_2406_05563.positiveOrthant`,
  `Papers.arxiv_2406_05563.orthantDiagUnitVec`,
  `Papers.arxiv_2406_05563.infDist_coordHyperplanes`,
  `Papers.arxiv_2406_05563.infDist_coordHyperplanes_add_smul_orthantDiagUnitVec`,
  `Papers.arxiv_2406_05563.coordHyperplanes_escape_rate_from_zero_le`:
  distance `inf_i |q i|` to the union of the coordinate hyperplanes in `ℝⁿ` (`0 < n`), escape
  from the positive orthant along `(√n)⁻¹ • (1, ..., 1)` at rate `1 / √n`, and optimality from `0`.
* `Papers.arxiv_2406_05563.rectCone`, `Papers.arxiv_2406_05563.ellPos`,
  `Papers.arxiv_2406_05563.ellNeg`, `Papers.arxiv_2406_05563.fPos`,
  `Papers.arxiv_2406_05563.fNeg`,
  `Papers.arxiv_2406_05563.rectConeEquidistant`,
  `Papers.arxiv_2406_05563.rectCone_eq_halfspaces`,
  `Papers.arxiv_2406_05563.mem_rectConeEquidistant_iff`,
  `Papers.arxiv_2406_05563.max_sqrt_le_third_of_mem_rectConeEquidistant`,
  `Papers.arxiv_2406_05563.rectConeEquidistant_not_translate_cone`,
  `Papers.arxiv_2406_05563.mem_rectConeEquidistant_slice_iff`,
  `Papers.arxiv_2406_05563.rectConeEquidistantAspectRatio`,
  `Papers.arxiv_2406_05563.tendsto_rectConeEquidistantAspectRatio`:
  the rectangular cone `K₀ = {a |x| ≤ z, b |y| ≤ z}` in `ℝ³`, its unit-distance offset `K₁`,
  proof that `K₁` for `a = 1`, `0 < b < 1` is neither closed under nonnegative scaling nor a
  translate of any cone (its bottom slice `z = √2` is a line segment of positive length), and
  convergence of the horizontal cross-sectional aspect ratio to `b` as `z₀ → ∞`.

## Source correspondence

* Section 5.1:
  - Item 1 (single linear subspace): `infDist_submodule_eq_norm_sub_starProjection`,
    `exists_unit_ray_escape_submodule`, `submodule_escape_rate_le_one`.
  - Item 2 (coordinate axes in `ℝ²`): `axesLocus2`, `diagUnitVec2`, `quadrantDiagUnitVec2`,
    `infDist_axesLocus2`, `infDist_axesLocus2_add_smul_diagUnitVec2`,
    `infDist_axesLocus2_add_smul_quadrantDiagUnitVec2`, `axesLocus2_escape_rate_from_zero_le`.
  - Item 3 (two lines at acute angle `θ_* < π / 2`): `acuteSector`, `bisectorUnitVec`,
    `frontier_acuteSector_eq`, `infDist_frontier_acuteSector`,
    `infDist_frontier_acuteSector_add_smul_bisector`, `acuteSector_escape_rate_from_zero_le`.
  - Item 4 (coordinate hyperplanes in `ℝⁿ`): `coordHyperplanes`, `positiveOrthant`,
    `orthantDiagUnitVec`, `infDist_coordHyperplanes`,
    `infDist_coordHyperplanes_add_smul_orthantDiagUnitVec`,
    `coordHyperplanes_escape_rate_from_zero_le`.
* Appendix B (`\section{A cone and its equidistant}`, lines 805–844):
  `rectCone`, `ellPos`, `ellNeg`, `fPos`, `fNeg`, `rectConeEquidistant`, `rectCone_eq_halfspaces`,
  `rectCone_smul_mem`, `mem_rectConeEquidistant_iff`,
  `max_sqrt_le_third_of_mem_rectConeEquidistant`, `zero_notMem_rectConeEquidistant`,
  `not_smul_closed_rectConeEquidistant`, `rectConeEquidistant_not_translate_cone`,
  `mem_rectConeEquidistant_slice_iff`, `rectConeEquidistantAspectRatio`,
  `tendsto_rectConeEquidistantAspectRatio`.

## Formalization Notes

* In Appendix B (line 823 of `DiameterL.tex`), the normalization factor on `f_±` is printed as
  `1 / √(a² + 1)` instead of `1 / √(b² + 1)`, whereas the resulting inequalities on line 827
  use the unit-normal denominator `√(b² + 1)`. We use the unit-length denominator `√(b² + 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2406_05563

open scoped RealInnerProductSpace

/-! ### Section 5.1, Item 1: Single Linear Subspace -/

section SubspaceEscape

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Euclidean distance from a point `q` to a linear subspace `L` of a finite-dimensional real
inner-product space equals `‖q - L.starProjection q‖`. -/
theorem infDist_submodule_eq_norm_sub_starProjection
    (L : Submodule ℝ E) (q : E) :
    Metric.infDist q (L : Set E) = ‖q - L.starProjection q‖ := by
  rw [← L.dist_starProjection_eq_infDist q, dist_eq_norm]

/-- From any point `p` in a finite-dimensional real inner-product space, moving along a unit
vector orthogonal to a proper linear subspace `L` increases `Metric.infDist · L` linearly at rate
`1` for all `s ≥ 0`. -/
theorem exists_unit_ray_escape_submodule
    (L : Submodule ℝ E) (hL : L ≠ ⊤) (p : E) :
    ∃ v : E, ‖v‖ = 1 ∧
      ∀ s : ℝ, 0 ≤ s →
        Metric.infDist (p + s • v) (L : Set E) = Metric.infDist p (L : Set E) + 1 * s := by
  by_cases hp : p ∈ L
  · have hL_orth : Lᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hL
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_orth
    let v : E := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hv_orth : v ∈ Lᗮ := Lᗮ.smul_mem _ hw_mem
    have hv_proj : L.starProjection v = 0 :=
      L.eq_starProjection_of_mem_orthogonal' L.zero_mem hv_orth (zero_add v).symm
    have hp_proj : L.starProjection p = p :=
      L.eq_starProjection_of_mem_orthogonal' hp Lᗮ.zero_mem (add_zero p).symm
    refine ⟨v, hv_norm, fun s hs ↦ ?_⟩
    rw [infDist_submodule_eq_norm_sub_starProjection, infDist_submodule_eq_norm_sub_starProjection,
      map_add, map_smul, hp_proj, hv_proj]
    simp [norm_smul, hv_norm, abs_of_nonneg hs]
  · let u : E := p - L.starProjection p
    have hu_orth : u ∈ Lᗮ := L.sub_starProjection_mem_orthogonal p
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hpeq : p = L.starProjection p := sub_eq_zero.mp hu0
      exact hp (hpeq ▸ L.starProjection_apply_mem p)
    let v : E := ‖u‖⁻¹ • u
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    have hv_orth : v ∈ Lᗮ := Lᗮ.smul_mem _ hu_orth
    have hv_proj : L.starProjection v = 0 :=
      L.eq_starProjection_of_mem_orthogonal' L.zero_mem hv_orth (zero_add v).symm
    have hu_eq : u = ‖u‖ • v := by
      simp [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    refine ⟨v, hv_norm, fun s hs ↦ ?_⟩
    rw [infDist_submodule_eq_norm_sub_starProjection, infDist_submodule_eq_norm_sub_starProjection,
      map_add, map_smul, hv_proj]
    have hdiff : (p + s • v) - (L.starProjection p + s • (0 : E)) = (‖u‖ + s) • v := by
      rw [smul_zero, add_zero, add_sub_right_comm]
      change u + s • v = (‖u‖ + s) • v
      conv_lhs => rw [hu_eq]
      rw [← add_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg u) hs),
      hv_norm, mul_one, one_mul]

end SubspaceEscape

section SubspaceEscapeUpperBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- No curve parameterized with speed at most `1` can achieve an escape rate strictly greater
than `1` from a linear subspace `L`, because `Metric.infDist · L` is `1`-Lipschitz. -/
theorem submodule_escape_rate_le_one
    (L : Submodule ℝ E) (γ : ℝ → E) (hγ : ∀ s : ℝ, 0 ≤ s → dist (γ s) (γ 0) ≤ s)
    {c T : ℝ} (hT : 0 < T)
    (hrate : ∀ s : ℝ, 0 ≤ s → s ≤ T →
      Metric.infDist (γ 0) (L : Set E) + c * s ≤ Metric.infDist (γ s) (L : Set E)) :
    c ≤ 1 := by
  have h1 := hrate T hT.le le_rfl
  have h2 : Metric.infDist (γ T) (L : Set E) ≤ Metric.infDist (γ 0) (L : Set E) + T :=
    Metric.infDist_le_infDist_add_dist.trans (add_le_add_right (hγ T hT.le) _)
  have h3 : c * T ≤ 1 * T := by linarith
  exact le_of_mul_le_mul_right h3 hT

end SubspaceEscapeUpperBound

/-! ### Section 5.1, Item 2: Coordinate Axes in `ℝ²` -/

section Axes2D

/-- The union of the coordinate axes `{q | q 0 = 0 ∨ q 1 = 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
def axesLocus2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 = 0 ∨ q 1 = 0}

@[simp]
theorem mem_axesLocus2 {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ axesLocus2 ↔ q 0 = 0 ∨ q 1 = 0 :=
  Iff.rfl

/-- The unit diagonal vector `(√2)⁻¹ • !₂[1, 1]` in the first quadrant of `ℝ²`. -/
noncomputable def diagUnitVec2 : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt 2)⁻¹ • !₂[1, 1]

theorem diagUnitVec2_def :
    diagUnitVec2 = (Real.sqrt 2)⁻¹ • !₂[1, 1] :=
  rfl

/-- The unit diagonal vector `(√2)⁻¹ • !₂[σ₀, σ₁]` in the quadrant indexed by signs
`σ₀, σ₁ ∈ {-1, 1}`. -/
noncomputable def quadrantDiagUnitVec2 (σ₀ σ₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt 2)⁻¹ • !₂[σ₀, σ₁]

theorem quadrantDiagUnitVec2_def (σ₀ σ₁ : ℝ) :
    quadrantDiagUnitVec2 σ₀ σ₁ = (Real.sqrt 2)⁻¹ • !₂[σ₀, σ₁] :=
  rfl

private lemma norm_vec2 (x y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The first-quadrant diagonal direction `diagUnitVec2` has Euclidean norm `1`. -/
@[simp]
theorem norm_diagUnitVec2 : ‖diagUnitVec2‖ = 1 := by
  rw [diagUnitVec2_def, norm_smul, norm_vec2, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  norm_num [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]

/-- Each signed quadrant diagonal vector `quadrantDiagUnitVec2 σ₀ σ₁` with `|σ₀| = 1` and
`|σ₁| = 1` has Euclidean norm `1`. -/
theorem norm_quadrantDiagUnitVec2 {σ₀ σ₁ : ℝ} (h₀ : |σ₀| = 1) (h₁ : |σ₁| = 1) :
    ‖quadrantDiagUnitVec2 σ₀ σ₁‖ = 1 := by
  have hsq₀ : σ₀ ^ 2 = 1 := by rw [← sq_abs, h₀, one_pow]
  have hsq₁ : σ₁ ^ 2 = 1 := by rw [← sq_abs, h₁, one_pow]
  rw [quadrantDiagUnitVec2_def, norm_smul, norm_vec2, hsq₀, hsq₁, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  norm_num [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]

private lemma infDist_coord_zero_fin2_0 (q : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist q {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = |q 0| := by
  have hne : ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}).Nonempty := ⟨0, by simp⟩
  refine le_antisymm ?_ ?_
  · calc
      Metric.infDist q {x | x 0 = 0} ≤ dist q !₂[0, q 1] :=
        Metric.infDist_le_dist_of_mem (by simp)
      _ = ‖q - !₂[0, q 1]‖ := dist_eq_norm _ _
      _ = |q 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.sqrt_sq_eq_abs]
  · rw [Metric.le_infDist hne]
    intro y hy
    have hy0 : y 0 = 0 := hy
    calc
      |q 0| = ‖(q - y) 0‖ := by simp [hy0, Real.norm_eq_abs]
      _ ≤ ‖q - y‖ := PiLp.norm_apply_le (q - y) 0
      _ = dist q y := (dist_eq_norm q y).symm

private lemma infDist_coord_zero_fin2_1 (q : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist q {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} = |q 1| := by
  have hne : ({x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}).Nonempty := ⟨0, by simp⟩
  refine le_antisymm ?_ ?_
  · calc
      Metric.infDist q {x | x 1 = 0} ≤ dist q !₂[q 0, 0] :=
        Metric.infDist_le_dist_of_mem (by simp)
      _ = ‖q - !₂[q 0, 0]‖ := dist_eq_norm _ _
      _ = |q 1| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.sqrt_sq_eq_abs]
  · rw [Metric.le_infDist hne]
    intro y hy
    have hy1 : y 1 = 0 := hy
    calc
      |q 1| = ‖(q - y) 1‖ := by simp [hy1, Real.norm_eq_abs]
      _ ≤ ‖q - y‖ := PiLp.norm_apply_le (q - y) 1
      _ = dist q y := (dist_eq_norm q y).symm

/-- The Euclidean distance from `q ∈ ℝ²` to the union of the coordinate axes `axesLocus2`
equals `min |q 0| |q 1|`. -/
theorem infDist_axesLocus2 (q : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist q axesLocus2 = min |q 0| |q 1| := by
  have hunion : axesLocus2 =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∪ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
    ext x
    rfl
  have hne0 : ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}).Nonempty := ⟨0, by simp⟩
  have hne1 : ({x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}).Nonempty := ⟨0, by simp⟩
  rw [hunion, Metric.infDist, Metric.infEDist_union,
    ENNReal.toReal_min (Metric.infEDist_ne_top hne0) (Metric.infEDist_ne_top hne1),
    ← Metric.infDist, ← Metric.infDist, infDist_coord_zero_fin2_0, infDist_coord_zero_fin2_1]

/-- In any of the four quadrants `{p | 0 ≤ σ₀ * p 0 ∧ 0 ≤ σ₁ * p 1}` (`|σ₀| = |σ₁| = 1`),
translating at unit speed along `quadrantDiagUnitVec2 σ₀ σ₁` increases distance to the
coordinate axes linearly at rate `1 / √2`. -/
theorem infDist_axesLocus2_add_smul_quadrantDiagUnitVec2
    {σ₀ σ₁ : ℝ} (h₀ : |σ₀| = 1) (h₁ : |σ₁| = 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp₀ : 0 ≤ σ₀ * p 0) (hp₁ : 0 ≤ σ₁ * p 1)
    {s : ℝ} (hs : 0 ≤ s) :
    Metric.infDist (p + s • quadrantDiagUnitVec2 σ₀ σ₁) axesLocus2 =
      Metric.infDist p axesLocus2 + (1 / Real.sqrt 2) * s := by
  have hinv_nonneg : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have hsq₀ : σ₀ * σ₀ = 1 := by
    nlinarith [sq_abs σ₀, h₀]
  have hsq₁ : σ₁ * σ₁ = 1 := by
    nlinarith [sq_abs σ₁, h₁]
  have hc₀ : |(p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0| = |p 0| + (1 / Real.sqrt 2) * s := by
    have hval : (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0 = p 0 + s * ((Real.sqrt 2)⁻¹ * σ₀) := by
      simp [quadrantDiagUnitVec2_def]
    have hprod : 0 ≤ σ₀ * (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0 := by
      rw [hval]
      have : σ₀ * (p 0 + s * ((Real.sqrt 2)⁻¹ * σ₀)) =
          σ₀ * p 0 + s * (Real.sqrt 2)⁻¹ * (σ₀ * σ₀) := by
        ring
      rw [this, hsq₀, mul_one]
      exact add_nonneg hp₀ (mul_nonneg hs hinv_nonneg)
    have habs_p : |p 0| = σ₀ * p 0 := by
      calc
        |p 0| = |σ₀| * |p 0| := by rw [h₀, one_mul]
        _ = |σ₀ * p 0| := (abs_mul σ₀ (p 0)).symm
        _ = σ₀ * p 0 := abs_of_nonneg hp₀
    have habs_q : |(p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0| =
        σ₀ * (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0 := by
      calc
        |(p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0|
            = |σ₀| * |(p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0| := by rw [h₀, one_mul]
        _ = |σ₀ * (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0| := (abs_mul _ _).symm
        _ = σ₀ * (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 0 := abs_of_nonneg hprod
    rw [habs_q, habs_p, hval, one_div]
    calc
      σ₀ * (p 0 + s * ((Real.sqrt 2)⁻¹ * σ₀))
          = σ₀ * p 0 + (Real.sqrt 2)⁻¹ * s * (σ₀ * σ₀) := by ring
      _ = σ₀ * p 0 + (Real.sqrt 2)⁻¹ * s := by rw [hsq₀, mul_one]
  have hc₁ : |(p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1| = |p 1| + (1 / Real.sqrt 2) * s := by
    have hval : (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1 = p 1 + s * ((Real.sqrt 2)⁻¹ * σ₁) := by
      simp [quadrantDiagUnitVec2_def]
    have hprod : 0 ≤ σ₁ * (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1 := by
      rw [hval]
      have : σ₁ * (p 1 + s * ((Real.sqrt 2)⁻¹ * σ₁)) =
          σ₁ * p 1 + s * (Real.sqrt 2)⁻¹ * (σ₁ * σ₁) := by
        ring
      rw [this, hsq₁, mul_one]
      exact add_nonneg hp₁ (mul_nonneg hs hinv_nonneg)
    have habs_p : |p 1| = σ₁ * p 1 := by
      calc
        |p 1| = |σ₁| * |p 1| := by rw [h₁, one_mul]
        _ = |σ₁ * p 1| := (abs_mul σ₁ (p 1)).symm
        _ = σ₁ * p 1 := abs_of_nonneg hp₁
    have habs_q : |(p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1| =
        σ₁ * (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1 := by
      calc
        |(p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1|
            = |σ₁| * |(p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1| := by rw [h₁, one_mul]
        _ = |σ₁ * (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1| := (abs_mul _ _).symm
        _ = σ₁ * (p + s • quadrantDiagUnitVec2 σ₀ σ₁) 1 := abs_of_nonneg hprod
    rw [habs_q, habs_p, hval, one_div]
    calc
      σ₁ * (p 1 + s * ((Real.sqrt 2)⁻¹ * σ₁))
          = σ₁ * p 1 + (Real.sqrt 2)⁻¹ * s * (σ₁ * σ₁) := by ring
      _ = σ₁ * p 1 + (Real.sqrt 2)⁻¹ * s := by rw [hsq₁, mul_one]
  rw [infDist_axesLocus2, infDist_axesLocus2, hc₀, hc₁, min_add_add_right]

/-- In the first quadrant `{p | 0 ≤ p 0 ∧ 0 ≤ p 1}`, the diagonal ray `p + s • diagUnitVec2`
achieves escape rate `1 / √2` from `axesLocus2` for all `s ≥ 0`. -/
theorem infDist_axesLocus2_add_smul_diagUnitVec2
    {p : EuclideanSpace ℝ (Fin 2)} (hp₀ : 0 ≤ p 0) (hp₁ : 0 ≤ p 1)
    {s : ℝ} (hs : 0 ≤ s) :
    Metric.infDist p axesLocus2 + (1 / Real.sqrt 2) * s ≤
      Metric.infDist (p + s • diagUnitVec2) axesLocus2 := by
  have heq : diagUnitVec2 = quadrantDiagUnitVec2 1 1 := rfl
  rw [heq, infDist_axesLocus2_add_smul_quadrantDiagUnitVec2
    (by norm_num) (by norm_num) (by linarith) (by linarith) hs]

/-- On `EuclideanSpace ℝ (Fin 2)`, `min |q 0| |q 1| ≤ ‖q‖ / √2`. -/
theorem min_abs_le_norm_div_sqrt_two (q : EuclideanSpace ℝ (Fin 2)) :
    min |q 0| |q 1| ≤ ‖q‖ / Real.sqrt 2 := by
  set m : ℝ := min |q 0| |q 1|
  have hm_nonneg : 0 ≤ m := le_min (abs_nonneg _) (abs_nonneg _)
  have hm₀ : m ^ 2 ≤ (q 0) ^ 2 := by
    have hle : m ≤ |q 0| := min_le_left _ _
    nlinarith [sq_abs (q 0)]
  have hm₁ : m ^ 2 ≤ (q 1) ^ 2 := by
    have hle : m ≤ |q 1| := min_le_right _ _
    nlinarith [sq_abs (q 1)]
  have hnorm_sq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq_abs]
  have h2m : (Real.sqrt 2 * m) ^ 2 ≤ ‖q‖ ^ 2 := by
    calc
      (Real.sqrt 2 * m) ^ 2 = 2 * m ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (q 0) ^ 2 + (q 1) ^ 2 := by linarith
      _ = ‖q‖ ^ 2 := hnorm_sq.symm
  have hmul : Real.sqrt 2 * m ≤ ‖q‖ := by
    nlinarith [Real.sqrt_nonneg 2, norm_nonneg q]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  linarith

/-- No path starting at `0` with speed at most `1` can escape `axesLocus2` at rate strictly
greater than `1 / √2`. -/
theorem axesLocus2_escape_rate_from_zero_le
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ₀ : γ 0 = 0)
    (hγ : ∀ s : ℝ, 0 ≤ s → dist (γ s) 0 ≤ s)
    {c T : ℝ} (hT : 0 < T)
    (hrate : ∀ s : ℝ, 0 ≤ s → s ≤ T → c * s ≤ Metric.infDist (γ s) axesLocus2) :
    c ≤ 1 / Real.sqrt 2 := by
  have _ := hγ₀
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have h1 : c * T ≤ Metric.infDist (γ T) axesLocus2 := hrate T hT.le le_rfl
  have h2 : Metric.infDist (γ T) axesLocus2 ≤ ‖γ T‖ / Real.sqrt 2 := by
    rw [infDist_axesLocus2]
    exact min_abs_le_norm_div_sqrt_two (γ T)
  have h3 : ‖γ T‖ ≤ T := by
    simpa [dist_zero_right] using hγ T hT.le
  have h4 : ‖γ T‖ / Real.sqrt 2 ≤ (1 / Real.sqrt 2) * T := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h3 hsqrt_pos.le
  exact le_of_mul_le_mul_right (h1.trans (h2.trans h4)) hT

end Axes2D

/-! ### Section 5.1, Item 3: Two Lines at Acute Angle `θ_* ∈ (0, π / 2)` -/

section AcuteSector

/-- The closed planar sector `{q | 0 ≤ q 1 ∧ 0 ≤ sin θ * q 0 - cos θ * q 1}` bounded by the
lines `y = 0` and `sin θ · x - cos θ · y = 0`. -/
def acuteSector (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 ≤ q 1 ∧ 0 ≤ Real.sin θ * q 0 - Real.cos θ * q 1}

@[simp]
theorem mem_acuteSector {θ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ acuteSector θ ↔ 0 ≤ q 1 ∧ 0 ≤ Real.sin θ * q 0 - Real.cos θ * q 1 :=
  Iff.rfl

/-- The unit angle-bisector vector `!₂[cos (θ / 2), sin (θ / 2)]` of `acuteSector θ`. -/
noncomputable def bisectorUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (θ / 2), Real.sin (θ / 2)]

theorem bisectorUnitVec_def (θ : ℝ) :
    bisectorUnitVec θ = !₂[Real.cos (θ / 2), Real.sin (θ / 2)] :=
  rfl

/-- The angle-bisector vector `bisectorUnitVec θ` has Euclidean norm `1`. -/
@[simp]
theorem norm_bisectorUnitVec (θ : ℝ) : ‖bisectorUnitVec θ‖ = 1 := by
  rw [bisectorUnitVec_def, norm_vec2, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The frontier of `acuteSector θ` for `0 < θ < π / 2` consists of the points of
`acuteSector θ` lying on either bounding ray `y = 0` or `sin θ · x - cos θ · y = 0`. -/
theorem frontier_acuteSector_eq {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    frontier (acuteSector θ) =
      {q ∈ acuteSector θ | q 1 = 0 ∨ Real.sin θ * q 0 - Real.cos θ * q 1 = 0} := by
  have hc₀ : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc₁ : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hclosed : IsClosed (acuteSector θ) :=
    (isClosed_le continuous_const hc₁).inter
      (isClosed_le continuous_const ((continuous_const.mul hc₀).sub (continuous_const.mul hc₁)))
  have hint : interior (acuteSector θ) =
      {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1 ∧ 0 < Real.sin θ * q 0 - Real.cos θ * q 1} := by
    refine subset_antisymm ?_ ?_
    · intro q hq
      have hq_mem : q ∈ acuteSector θ := interior_subset hq
      rw [mem_interior] at hq
      obtain ⟨U, hU_sub, hU_open, hqU⟩ := hq
      rw [Metric.isOpen_iff] at hU_open
      obtain ⟨r, hr_pos, hr_ball⟩ := hU_open q hqU
      refine ⟨?_, ?_⟩
      · by_contra hle
        have hq1 : q 1 = 0 := le_antisymm (not_lt.mp hle) hq_mem.1
        let q' : EuclideanSpace ℝ (Fin 2) := q - (r / 2) • !₂[0, 1]
        have hdist : dist q' q < r := by
          rw [dist_eq_norm]
          have hsub : q' - q = -(r / 2) • !₂[0, 1] := by
            simp [q', sub_eq_add_neg, neg_smul]
          rw [hsub, norm_smul, norm_vec2, Real.norm_eq_abs, abs_neg,
            abs_of_pos (half_pos hr_pos)]
          norm_num
          linarith
        have hq'_mem : q' ∈ acuteSector θ := hU_sub (hr_ball hdist)
        have : 0 ≤ q' 1 := hq'_mem.1
        simp [q', hq1] at this
        linarith
      · by_contra hle
        have hq2 : Real.sin θ * q 0 - Real.cos θ * q 1 = 0 :=
          le_antisymm (not_lt.mp hle) hq_mem.2
        let n : EuclideanSpace ℝ (Fin 2) := !₂[Real.sin θ, -Real.cos θ]
        have hn_norm : ‖n‖ = 1 := by
          simp [n, norm_vec2, Real.sin_sq_add_cos_sq]
        let q' : EuclideanSpace ℝ (Fin 2) := q - (r / 2) • n
        have hdist : dist q' q < r := by
          rw [dist_eq_norm]
          have hsub : q' - q = -(r / 2) • n := by
            simp [q', sub_eq_add_neg, neg_smul]
          rw [hsub, norm_smul, hn_norm, mul_one, Real.norm_eq_abs, abs_neg,
            abs_of_pos (half_pos hr_pos)]
          linarith
        have hq'_mem : q' ∈ acuteSector θ := hU_sub (hr_ball hdist)
        have hpos : 0 ≤ Real.sin θ * q' 0 - Real.cos θ * q' 1 := hq'_mem.2
        have hcalc : Real.sin θ * q' 0 - Real.cos θ * q' 1 =
            (Real.sin θ * q 0 - Real.cos θ * q 1) -
              (r / 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
          simp only [q', n, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul]
          ring
        rw [hcalc, hq2, Real.sin_sq_add_cos_sq] at hpos
        linarith
    · exact interior_maximal (fun q hq ↦ ⟨hq.1.le, hq.2.le⟩)
        ((isOpen_lt continuous_const hc₁).inter
          (isOpen_lt continuous_const ((continuous_const.mul hc₀).sub (continuous_const.mul hc₁))))
  have _ := hθ₀
  have _ := hθ₁
  rw [frontier, hclosed.closure_eq, hint]
  ext q
  simp only [Set.mem_sdiff, mem_acuteSector, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    by_cases h1_zero : q 1 = 0
    · exact Or.inl h1_zero
    · refine Or.inr (le_antisymm ?_ h2)
      by_contra h2_pos
      exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm h1_zero), not_le.mp h2_pos⟩
  · rintro ⟨⟨h1, h2⟩, hbd⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro ⟨h1_pos, h2_pos⟩
    rcases hbd with h1_zero | h2_zero <;> linarith

/-- For `0 < θ < π / 2` and any point `q ∈ acuteSector θ`, the Euclidean distance from `q`
to `frontier (acuteSector θ)` equals `min (q 1) (sin θ * q 0 - cos θ * q 1)`. -/
theorem infDist_frontier_acuteSector {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ acuteSector θ) :
    Metric.infDist q (frontier (acuteSector θ)) =
      min (q 1) (Real.sin θ * q 0 - Real.cos θ * q 1) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  have hq0 : 0 ≤ q 0 := by
    have hmul : 0 ≤ Real.sin θ * q 0 := by
      nlinarith [hq.1, hq.2, hcos]
    exact nonneg_of_mul_nonneg_right hmul hsin
  let F₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 = 0 ∧ 0 ≤ y 0}
  let F₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | Real.sin θ * y 0 - Real.cos θ * y 1 = 0 ∧ 0 ≤ y 1}
  have hfr : frontier (acuteSector θ) = F₁ ∪ F₂ := by
    rw [frontier_acuteSector_eq hθ₀ hθ₁]
    ext y
    simp only [F₁, F₂, Set.mem_ofPred_eq, mem_acuteSector, Set.mem_union]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hy1_zero | hy2_zero⟩
      · left
        refine ⟨hy1_zero, ?_⟩
        rw [hy1_zero, mul_zero, sub_zero] at hy2
        exact nonneg_of_mul_nonneg_right hy2 hsin
      · right
        exact ⟨hy2_zero, hy1⟩
    · rintro (⟨hy1_zero, hy0⟩ | ⟨hy2_zero, hy1⟩)
      · refine ⟨⟨by linarith, ?_⟩, Or.inl hy1_zero⟩
        rw [hy1_zero, mul_zero, sub_zero]
        exact mul_nonneg hsin.le hy0
      · refine ⟨⟨hy1, by linarith⟩, Or.inr hy2_zero⟩
  have hne₁ : F₁.Nonempty := ⟨0, by simp [F₁]⟩
  have hne₂ : F₂.Nonempty := ⟨0, by simp [F₂]⟩
  have hd₁ : Metric.infDist q F₁ = q 1 := by
    refine le_antisymm ?_ ?_
    · calc
        Metric.infDist q F₁ ≤ dist q !₂[q 0, 0] :=
          Metric.infDist_le_dist_of_mem ⟨rfl, hq0⟩
        _ = ‖q - !₂[q 0, 0]‖ := dist_eq_norm _ _
        _ = q 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [Real.sqrt_sq hq.1]
    · rw [Metric.le_infDist hne₁]
      intro y hy
      calc
        q 1 ≤ |q 1| := le_abs_self _
        _ = ‖(q - y) 1‖ := by simp [hy.1, Real.norm_eq_abs]
        _ ≤ ‖q - y‖ := PiLp.norm_apply_le (q - y) 1
        _ = dist q y := (dist_eq_norm q y).symm
  have hd₂ : Metric.infDist q F₂ = Real.sin θ * q 0 - Real.cos θ * q 1 := by
    let n : EuclideanSpace ℝ (Fin 2) := !₂[Real.sin θ, -Real.cos θ]
    have hn_norm : ‖n‖ = 1 := by
      simp [n, norm_vec2, Real.sin_sq_add_cos_sq]
    refine le_antisymm ?_ ?_
    · let t₀ : ℝ := Real.cos θ * q 0 + Real.sin θ * q 1
      have ht₀ : 0 ≤ t₀ := add_nonneg (mul_nonneg hcos.le hq0) (mul_nonneg hsin.le hq.1)
      let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[t₀ * Real.cos θ, t₀ * Real.sin θ]
      have hy₁_mem : y₁ ∈ F₂ := by
        refine ⟨?_, mul_nonneg ht₀ hsin.le⟩
        simp only [y₁, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hdiff : q - y₁ = (Real.sin θ * q 0 - Real.cos θ * q 1) • n := by
        ext i
        fin_cases i
        · simp only [y₁, n, t₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
          calc
            q 0 - (Real.cos θ * q 0 + Real.sin θ * q 1) * Real.cos θ
                = q 0 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
                    (Real.cos θ * q 0 + Real.sin θ * q 1) * Real.cos θ := by rw [hsc, mul_one]
            _ = (Real.sin θ * q 0 - Real.cos θ * q 1) * Real.sin θ := by ring
        · simp only [y₁, n, t₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
          calc
            q 1 - (Real.cos θ * q 0 + Real.sin θ * q 1) * Real.sin θ
                = q 1 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
                    (Real.cos θ * q 0 + Real.sin θ * q 1) * Real.sin θ := by rw [hsc, mul_one]
            _ = (Real.sin θ * q 0 - Real.cos θ * q 1) * -Real.cos θ := by ring
      calc
        Metric.infDist q F₂ ≤ dist q y₁ := Metric.infDist_le_dist_of_mem hy₁_mem
        _ = ‖q - y₁‖ := dist_eq_norm _ _
        _ = Real.sin θ * q 0 - Real.cos θ * q 1 := by
          rw [hdiff, norm_smul, hn_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hq.2]
    · rw [Metric.le_infDist hne₂]
      intro y hy
      have hlin : Real.sin θ * q 0 - Real.cos θ * q 1 = inner ℝ (q - y) n := by
        have hy0 : Real.sin θ * y 0 - Real.cos θ * y 1 = 0 := hy.1
        simp only [n, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        linarith
      calc
        Real.sin θ * q 0 - Real.cos θ * q 1 ≤ |inner ℝ (q - y) n| := by
          rw [hlin]
          exact le_abs_self _
        _ ≤ ‖q - y‖ * ‖n‖ := abs_real_inner_le_norm (q - y) n
        _ = dist q y := by rw [hn_norm, mul_one, dist_eq_norm]
  rw [hfr, Metric.infDist, Metric.infEDist_union,
    ENNReal.toReal_min (Metric.infEDist_ne_top hne₁) (Metric.infEDist_ne_top hne₂),
    ← Metric.infDist, ← Metric.infDist, hd₁, hd₂]

/-- Translating a point `p ∈ acuteSector θ` (`0 < θ < π / 2`) along the unit angle bisector
`bisectorUnitVec θ` stays inside `acuteSector θ` and increases distance to the boundary
linearly at exact rate `sin (θ / 2)`. -/
theorem infDist_frontier_acuteSector_add_smul_bisector
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ acuteSector θ)
    {s : ℝ} (hs : 0 ≤ s) :
    p + s • bisectorUnitVec θ ∈ acuteSector θ ∧
      Metric.infDist (p + s • bisectorUnitVec θ) (frontier (acuteSector θ)) =
        Metric.infDist p (frontier (acuteSector θ)) + Real.sin (θ / 2) * s := by
  have hsin_half : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₀) (by linarith [Real.pi_pos])
  have hbis_coord₁ : (bisectorUnitVec θ) 1 = Real.sin (θ / 2) := rfl
  have hbis_lin :
      Real.sin θ * (bisectorUnitVec θ) 0 - Real.cos θ * (bisectorUnitVec θ) 1 =
        Real.sin (θ / 2) := by
    simp only [bisectorUnitVec_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsub : Real.sin (θ - θ / 2) =
        Real.sin θ * Real.cos (θ / 2) - Real.cos θ * Real.sin (θ / 2) :=
      Real.sin_sub θ (θ / 2)
    have hhalf : θ - θ / 2 = θ / 2 := by ring
    rw [← hsub, hhalf]
  have h2 :
      Real.sin θ * (p + s • bisectorUnitVec θ) 0 -
        Real.cos θ * (p + s • bisectorUnitVec θ) 1 =
      (Real.sin θ * p 0 - Real.cos θ * p 1) + Real.sin (θ / 2) * s := by
    have h0 : (p + s • bisectorUnitVec θ) 0 = p 0 + s * (bisectorUnitVec θ) 0 := rfl
    have h1' : (p + s • bisectorUnitVec θ) 1 = p 1 + s * (bisectorUnitVec θ) 1 := rfl
    rw [h0, h1']
    calc
      Real.sin θ * (p 0 + s * (bisectorUnitVec θ) 0) -
          Real.cos θ * (p 1 + s * (bisectorUnitVec θ) 1)
          = (Real.sin θ * p 0 - Real.cos θ * p 1) +
              s * (Real.sin θ * (bisectorUnitVec θ) 0 -
                Real.cos θ * (bisectorUnitVec θ) 1) := by ring
      _ = (Real.sin θ * p 0 - Real.cos θ * p 1) + Real.sin (θ / 2) * s := by
        rw [hbis_lin]
        linarith
  have h1 : (p + s • bisectorUnitVec θ) 1 = p 1 + Real.sin (θ / 2) * s := by
    simp only [PiLp.add_apply, PiLp.smul_apply, hbis_coord₁, smul_eq_mul]
    linarith
  have hq_mem : p + s • bisectorUnitVec θ ∈ acuteSector θ := by
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact add_nonneg hp.1 (mul_nonneg hsin_half.le hs)
    · rw [h2]
      exact add_nonneg hp.2 (mul_nonneg hsin_half.le hs)
  refine ⟨hq_mem, ?_⟩
  rw [infDist_frontier_acuteSector hθ₀ hθ₁ hq_mem, infDist_frontier_acuteSector hθ₀ hθ₁ hp,
    h2, h1, min_add_add_right]

/-- For every `q ∈ acuteSector θ` (`0 < θ < π / 2`), the boundary distance satisfies
`Metric.infDist q (frontier (acuteSector θ)) ≤ sin (θ / 2) * ‖q‖`. -/
theorem infDist_frontier_acuteSector_le_norm_mul_sin_half
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ acuteSector θ) :
    Metric.infDist q (frontier (acuteSector θ)) ≤ Real.sin (θ / 2) * ‖q‖ := by
  have hsin_half : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₀) (by linarith [Real.pi_pos])
  rw [infDist_frontier_acuteSector hθ₀ hθ₁ hq]
  have hcs : inner ℝ q (bisectorUnitVec θ) ≤ ‖q‖ := by
    calc
      inner ℝ q (bisectorUnitVec θ) ≤ |inner ℝ q (bisectorUnitVec θ)| := le_abs_self _
      _ ≤ ‖q‖ * ‖bisectorUnitVec θ‖ := abs_real_inner_le_norm q (bisectorUnitVec θ)
      _ = ‖q‖ := by rw [norm_bisectorUnitVec, mul_one]
  have hinner : inner ℝ q (bisectorUnitVec θ) =
      q 0 * Real.cos (θ / 2) + q 1 * Real.sin (θ / 2) := by
    simp [bisectorUnitVec_def, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h2 : 2 * (θ / 2) = θ := by ring
  have hsin_dbl : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    rw [h2] at h
    exact h.symm
  have hcos_dbl : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have hsc := Real.cos_sq_add_sin_sq (θ / 2)
    rw [h2] at h
    linarith
  have hid :
      q 1 + (Real.sin θ * q 0 - Real.cos θ * q 1) =
        2 * Real.sin (θ / 2) * (q 0 * Real.cos (θ / 2) + q 1 * Real.sin (θ / 2)) := by
    calc
      q 1 + (Real.sin θ * q 0 - Real.cos θ * q 1)
          = Real.sin θ * q 0 + (1 - Real.cos θ) * q 1 := by ring
      _ = (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * q 0 +
            (2 * Real.sin (θ / 2) ^ 2) * q 1 := by rw [hsin_dbl, hcos_dbl]
      _ = 2 * Real.sin (θ / 2) * (q 0 * Real.cos (θ / 2) + q 1 * Real.sin (θ / 2)) := by ring
  have hmin_le :
      2 * min (q 1) (Real.sin θ * q 0 - Real.cos θ * q 1) ≤
        q 1 + (Real.sin θ * q 0 - Real.cos θ * q 1) := by
    linarith [min_le_left (q 1) (Real.sin θ * q 0 - Real.cos θ * q 1),
      min_le_right (q 1) (Real.sin θ * q 0 - Real.cos θ * q 1)]
  rw [hinner] at hcs
  have hmul_le :
      2 * Real.sin (θ / 2) * (q 0 * Real.cos (θ / 2) + q 1 * Real.sin (θ / 2)) ≤
        2 * (Real.sin (θ / 2) * ‖q‖) := by
    nlinarith
  linarith

/-- No curve starting at the apex `0`, staying inside `acuteSector θ` (`0 < θ < π / 2`), and
traveling at speed at most `1` can escape `frontier (acuteSector θ)` at rate strictly greater
than `sin (θ / 2)`. -/
theorem acuteSector_escape_rate_from_zero_le
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ₀ : γ 0 = 0)
    (hγ : ∀ s : ℝ, 0 ≤ s → dist (γ s) 0 ≤ s)
    {c T : ℝ} (hT : 0 < T)
    (hmem : ∀ s : ℝ, 0 ≤ s → s ≤ T → γ s ∈ acuteSector θ)
    (hrate : ∀ s : ℝ, 0 ≤ s → s ≤ T →
      c * s ≤ Metric.infDist (γ s) (frontier (acuteSector θ))) :
    c ≤ Real.sin (θ / 2) := by
  have _ := hγ₀
  have hsin_half : 0 ≤ Real.sin (θ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₀) (by linarith [Real.pi_pos])).le
  have h1 : c * T ≤ Metric.infDist (γ T) (frontier (acuteSector θ)) := hrate T hT.le le_rfl
  have h2 : Metric.infDist (γ T) (frontier (acuteSector θ)) ≤ Real.sin (θ / 2) * ‖γ T‖ :=
    infDist_frontier_acuteSector_le_norm_mul_sin_half hθ₀ hθ₁ (hmem T hT.le le_rfl)
  have h3 : Real.sin (θ / 2) * ‖γ T‖ ≤ Real.sin (θ / 2) * T := by
    have hnorm : ‖γ T‖ ≤ T := by simpa [dist_zero_right] using hγ T hT.le
    exact mul_le_mul_of_nonneg_left hnorm hsin_half
  exact le_of_mul_le_mul_right (h1.trans (h2.trans h3)) hT

end AcuteSector

/-! ### Section 5.1, Item 4: Coordinate Hyperplanes in `ℝⁿ` -/

section CoordinateHyperplanes

/-- The union of the coordinate hyperplanes `{q | ∃ i, q i = 0}` in `EuclideanSpace ℝ (Fin n)`. -/
def coordHyperplanes (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {q | ∃ i : Fin n, q i = 0}

@[simp]
theorem mem_coordHyperplanes {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ coordHyperplanes n ↔ ∃ i : Fin n, q i = 0 :=
  Iff.rfl

/-- The closed positive orthant `{q | ∀ i, 0 ≤ q i}` in `EuclideanSpace ℝ (Fin n)`. -/
def positiveOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {q | ∀ i : Fin n, 0 ≤ q i}

@[simp]
theorem mem_positiveOrthant {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ positiveOrthant n ↔ ∀ i : Fin n, 0 ≤ q i :=
  Iff.rfl

/-- The unit diagonal vector `(√n)⁻¹ • (1, ..., 1)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def orthantDiagUnitVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

theorem orthantDiagUnitVec_def (n : ℕ) :
    orthantDiagUnitVec n = (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) :=
  rfl

/-- For `0 < n`, the diagonal vector `orthantDiagUnitVec n` has Euclidean norm `1`. -/
theorem norm_orthantDiagUnitVec {n : ℕ} (hn : 0 < n) :
    ‖orthantDiagUnitVec n‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hones : ‖(WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖ =
      Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [orthantDiagUnitVec_def, norm_smul, hones, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hn_pos)]

/-- For `0 < n`, the Euclidean distance from `q ∈ ℝⁿ` to the union of the coordinate
hyperplanes `coordHyperplanes n` equals `Finset.univ.inf' huniv (fun i ↦ |q i|)`. -/
theorem infDist_coordHyperplanes {n : ℕ} (huniv : (Finset.univ : Finset (Fin n)).Nonempty)
    (q : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist q (coordHyperplanes n) = Finset.univ.inf' huniv (fun i ↦ |q i|) := by
  have hne : (coordHyperplanes n).Nonempty := ⟨0, huniv.choose, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' huniv (fun i ↦ |q i|)
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (Function.update (WithLp.ofLp q) i_min 0)
    have hy_mem : y ∈ coordHyperplanes n := ⟨i_min, by simp [y]⟩
    have hdist : dist q y = |q i_min| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin n, ‖(q - y) i‖ ^ 2 = |q i_min| ^ 2 := by
        rw [Finset.sum_eq_single i_min]
        · simp [y, Real.norm_eq_abs]
        · intro j _ hj
          simp [y, hj]
        · intro hnot
          exact absurd (Finset.mem_univ i_min) hnot
      rw [hsum, Real.sqrt_sq (abs_nonneg _)]
    calc
      Metric.infDist q (coordHyperplanes n) ≤ dist q y :=
        Metric.infDist_le_dist_of_mem hy_mem
      _ = |q i_min| := hdist
      _ = Finset.univ.inf' huniv (fun i ↦ |q i|) := hi_min.symm
  · rw [Metric.le_infDist hne]
    intro y hy
    obtain ⟨i, hi⟩ := hy
    calc
      Finset.univ.inf' huniv (fun j ↦ |q j|) ≤ |q i| :=
        Finset.inf'_le (fun j ↦ |q j|) (Finset.mem_univ i)
      _ = ‖(q - y) i‖ := by simp [hi, Real.norm_eq_abs]
      _ ≤ ‖q - y‖ := PiLp.norm_apply_le (q - y) i
      _ = dist q y := (dist_eq_norm q y).symm

/-- For `0 < n` and any point `p ∈ positiveOrthant n`, translating along `orthantDiagUnitVec n`
remains in `positiveOrthant n` and increases distance to `coordHyperplanes n` linearly at
rate `1 / √n`. -/
theorem infDist_coordHyperplanes_add_smul_orthantDiagUnitVec
    {n : ℕ} (hn : 0 < n) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ positiveOrthant n)
    {s : ℝ} (hs : 0 ≤ s) :
    p + s • orthantDiagUnitVec n ∈ positiveOrthant n ∧
      Metric.infDist (p + s • orthantDiagUnitVec n) (coordHyperplanes n) =
        Metric.infDist p (coordHyperplanes n) + (1 / Real.sqrt n) * s := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hstep_nonneg : 0 ≤ (1 / Real.sqrt n) * s :=
    mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg n)) hs
  have hcoord : ∀ i : Fin n,
      (p + s • orthantDiagUnitVec n) i = p i + (1 / Real.sqrt n) * s := by
    intro i
    simp only [orthantDiagUnitVec_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_div]
    ring
  have hmem : p + s • orthantDiagUnitVec n ∈ positiveOrthant n := by
    intro i
    rw [hcoord i]
    exact add_nonneg (hp i) hstep_nonneg
  refine ⟨hmem, ?_⟩
  rw [infDist_coordHyperplanes huniv, infDist_coordHyperplanes huniv]
  have habs_q : ∀ i : Fin n, |(p + s • orthantDiagUnitVec n) i| = p i + (1 / Real.sqrt n) * s :=
    fun i ↦ (abs_of_nonneg (hmem i)).trans (hcoord i)
  have habs_p : ∀ i : Fin n, |p i| = p i := fun i ↦ abs_of_nonneg (hp i)
  simp_rw [habs_q, habs_p]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' huniv (fun i ↦ p i)
    calc
      Finset.univ.inf' huniv (fun i ↦ p i + (1 / Real.sqrt n) * s)
          ≤ p i₀ + (1 / Real.sqrt n) * s :=
        Finset.inf'_le (fun i ↦ p i + (1 / Real.sqrt n) * s) (Finset.mem_univ i₀)
      _ = Finset.univ.inf' huniv (fun i ↦ p i) + (1 / Real.sqrt n) * s := by rw [hi₀]
  · obtain ⟨i₁, _, hi₁⟩ :=
      Finset.exists_mem_eq_inf' huniv (fun i ↦ p i + (1 / Real.sqrt n) * s)
    rw [hi₁]
    linarith [Finset.inf'_le (fun j ↦ p j) (Finset.mem_univ i₁)]

/-- For `0 < n` and any `q ∈ ℝⁿ`, `Finset.univ.inf' huniv (fun i ↦ |q i|) ≤ ‖q‖ / √n`. -/
theorem inf'_abs_le_norm_div_sqrt
    {n : ℕ} (hn : 0 < n) (huniv : (Finset.univ : Finset (Fin n)).Nonempty)
    (q : EuclideanSpace ℝ (Fin n)) :
    Finset.univ.inf' huniv (fun i ↦ |q i|) ≤ ‖q‖ / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m : ℝ := Finset.univ.inf' huniv (fun i ↦ |q i|)
  have hm_nonneg : 0 ≤ m := by
    rw [Finset.le_inf'_iff]
    intro i _
    exact abs_nonneg _
  have hsum : (n : ℝ) * m ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), m ^ 2 ≤ ‖q i‖ ^ 2 := by
      intro i _
      have hle : m ≤ |q i| := Finset.inf'_le (fun j ↦ |q j|) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      nlinarith
    calc
      (n : ℝ) * m ^ 2 = ∑ _i : Fin n, m ^ 2 := by simp
      _ ≤ ∑ i : Fin n, ‖q i‖ ^ 2 := Finset.sum_le_sum hterm
  have hsq : (Real.sqrt n * m) ^ 2 ≤ ‖q‖ ^ 2 := by
    calc
      (Real.sqrt n * m) ^ 2 = (n : ℝ) * m ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
      _ ≤ ‖q‖ ^ 2 := hsum
  have hmul : Real.sqrt n * m ≤ ‖q‖ := by
    nlinarith [Real.sqrt_nonneg n, norm_nonneg q]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
  linarith

/-- For `0 < n`, no path starting at `0` with speed at most `1` can escape `coordHyperplanes n`
at rate strictly greater than `1 / √n`. -/
theorem coordHyperplanes_escape_rate_from_zero_le
    {n : ℕ} (hn : 0 < n)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ₀ : γ 0 = 0)
    (hγ : ∀ s : ℝ, 0 ≤ s → dist (γ s) 0 ≤ s)
    {c T : ℝ} (hT : 0 < T)
    (hrate : ∀ s : ℝ, 0 ≤ s → s ≤ T → c * s ≤ Metric.infDist (γ s) (coordHyperplanes n)) :
    c ≤ 1 / Real.sqrt n := by
  have _ := hγ₀
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : c * T ≤ Metric.infDist (γ T) (coordHyperplanes n) := hrate T hT.le le_rfl
  have h2 : Metric.infDist (γ T) (coordHyperplanes n) ≤ ‖γ T‖ / Real.sqrt n := by
    rw [infDist_coordHyperplanes huniv]
    exact inf'_abs_le_norm_div_sqrt hn huniv (γ T)
  have h3 : ‖γ T‖ ≤ T := by
    simpa [dist_zero_right] using hγ T hT.le
  have h4 : ‖γ T‖ / Real.sqrt n ≤ (1 / Real.sqrt n) * T := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h3 hsqrt_pos.le
  exact le_of_mul_le_mul_right (h1.trans (h2.trans h4)) hT

end CoordinateHyperplanes

/-! ### Appendix B: A Rectangular Cone and Its Equidistant -/

section RectangularCone

/-- The rectangular cone `K₀ = {q ∈ ℝ³ | a |q 0| ≤ q 2 ∧ b |q 1| ≤ q 2}` over the rectangle
`[-1/a, 1/a] × [-1/b, 1/b]` at height `z = 1`. -/
def rectCone (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | a * |q 0| ≤ q 2 ∧ b * |q 1| ≤ q 2}

@[simp]
theorem mem_rectCone {a b : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ rectCone a b ↔ a * |q 0| ≤ q 2 ∧ b * |q 1| ≤ q 2 :=
  Iff.rfl

/-- First inward unit-normal linear functional `(z + a x) / √(a² + 1)` defining `rectCone a b`. -/
noncomputable def ellPos (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 2 + a * q 0) / Real.sqrt (a ^ 2 + 1)

theorem ellPos_def (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ellPos a q = (q 2 + a * q 0) / Real.sqrt (a ^ 2 + 1) :=
  rfl

/-- Second inward unit-normal linear functional `(z - a x) / √(a² + 1)` defining `rectCone a b`. -/
noncomputable def ellNeg (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 2 - a * q 0) / Real.sqrt (a ^ 2 + 1)

theorem ellNeg_def (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ellNeg a q = (q 2 - a * q 0) / Real.sqrt (a ^ 2 + 1) :=
  rfl

/-- Third inward unit-normal linear functional `(z + b y) / √(b² + 1)` defining `rectCone a b`. -/
noncomputable def fPos (b : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 2 + b * q 1) / Real.sqrt (b ^ 2 + 1)

theorem fPos_def (b : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    fPos b q = (q 2 + b * q 1) / Real.sqrt (b ^ 2 + 1) :=
  rfl

/-- Fourth inward unit-normal linear functional `(z - b y) / √(b² + 1)` defining `rectCone a b`. -/
noncomputable def fNeg (b : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 2 - b * q 1) / Real.sqrt (b ^ 2 + 1)

theorem fNeg_def (b : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    fNeg b q = (q 2 - b * q 1) / Real.sqrt (b ^ 2 + 1) :=
  rfl

private lemma mul_abs_le_iff_add_sub {c x z : ℝ} (hc : 0 < c) :
    c * |x| ≤ z ↔ 0 ≤ z + c * x ∧ 0 ≤ z - c * x := by
  have habs : c * |x| = |c * x| := by
    rw [abs_mul, abs_of_pos hc]
  rw [habs, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- For `0 < a` and `0 < b`, `rectCone a b` is cut out by the four nonnegative half-spaces
`0 ≤ ellPos a q`, `0 ≤ ellNeg a q`, `0 ≤ fPos b q`, and `0 ≤ fNeg b q`. -/
theorem rectCone_eq_halfspaces {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectCone a b =
      {q | 0 ≤ ellPos a q ∧ 0 ≤ ellNeg a q ∧ 0 ≤ fPos b q ∧ 0 ≤ fNeg b q} := by
  have hsqa : 0 < Real.sqrt (a ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqb : 0 < Real.sqrt (b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  ext q
  simp only [mem_rectCone, Set.mem_ofPred_eq, ellPos_def, ellNeg_def, fPos_def, fNeg_def,
    div_nonneg_iff]
  rw [mul_abs_le_iff_add_sub ha, mul_abs_le_iff_add_sub hb]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    exact ⟨Or.inl ⟨ha1, hsqa.le⟩, Or.inl ⟨ha2, hsqa.le⟩,
      Or.inl ⟨hb1, hsqb.le⟩, Or.inl ⟨hb2, hsqb.le⟩⟩
  · rintro ⟨ha1 | ha1, ha2 | ha2, hb1 | hb1, hb2 | hb2⟩ <;>
      first
      | linarith
      | exact ⟨⟨ha1.1, ha2.1⟩, ⟨hb1.1, hb2.1⟩⟩

/-- `rectCone a b` is closed under nonnegative scalar multiplication. -/
theorem rectCone_smul_mem {a b : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ rectCone a b) {r : ℝ} (hr : 0 ≤ r) :
    r • q ∈ rectCone a b := by
  refine ⟨?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    calc
      a * (r * |q 0|) = r * (a * |q 0|) := by ring
      _ ≤ r * q 2 := mul_le_mul_of_nonneg_left hq.1 hr
  · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    calc
      b * (r * |q 1|) = r * (b * |q 1|) := by ring
      _ ≤ r * q 2 := mul_le_mul_of_nonneg_left hq.2 hr

/-- The unit-distance equidistant set `K₁` inside `rectCone a b`, defined by
`1 ≤ ellPos a q`, `1 ≤ ellNeg a q`, `1 ≤ fPos b q`, and `1 ≤ fNeg b q`. -/
def rectConeEquidistant (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | 1 ≤ ellPos a q ∧ 1 ≤ ellNeg a q ∧ 1 ≤ fPos b q ∧ 1 ≤ fNeg b q}

/-- Algebraic characterization of `rectConeEquidistant a b`: a point `q = (x, y, z)` lies in
`rectConeEquidistant a b` iff `√(a² + 1) + a |x| ≤ z` and `√(b² + 1) + b |y| ≤ z`. -/
theorem mem_rectConeEquidistant_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ rectConeEquidistant a b ↔
      Real.sqrt (a ^ 2 + 1) + a * |q 0| ≤ q 2 ∧
      Real.sqrt (b ^ 2 + 1) + b * |q 1| ≤ q 2 := by
  have hsqa : 0 < Real.sqrt (a ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqb : 0 < Real.sqrt (b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  simp only [rectConeEquidistant, Set.mem_ofPred_eq, ellPos_def, ellNeg_def, fPos_def, fNeg_def,
    one_le_div hsqa, one_le_div hsqb]
  have ha_iff : Real.sqrt (a ^ 2 + 1) + a * |q 0| ≤ q 2 ↔
      Real.sqrt (a ^ 2 + 1) ≤ q 2 + a * q 0 ∧ Real.sqrt (a ^ 2 + 1) ≤ q 2 - a * q 0 := by
    rw [← le_sub_iff_add_le', mul_abs_le_iff_add_sub ha]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hb_iff : Real.sqrt (b ^ 2 + 1) + b * |q 1| ≤ q 2 ↔
      Real.sqrt (b ^ 2 + 1) ≤ q 2 + b * q 1 ∧ Real.sqrt (b ^ 2 + 1) ≤ q 2 - b * q 1 := by
    rw [← le_sub_iff_add_le', mul_abs_le_iff_add_sub hb]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [ha_iff, hb_iff]
  tauto

/-- Every point `q ∈ rectConeEquidistant a b` (`0 < a`, `0 < b`) has third coordinate
`q 2 ≥ max (√(a² + 1)) (√(b² + 1))`. -/
theorem max_sqrt_le_third_of_mem_rectConeEquidistant
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ rectConeEquidistant a b) :
    max (Real.sqrt (a ^ 2 + 1)) (Real.sqrt (b ^ 2 + 1)) ≤ q 2 := by
  rw [mem_rectConeEquidistant_iff ha hb] at hq
  exact max_le (by nlinarith [abs_nonneg (q 0)]) (by nlinarith [abs_nonneg (q 1)])

/-- For `a = 1` and `0 < b < 1`, the origin `0` does not lie in `rectConeEquidistant 1 b`. -/
theorem zero_notMem_rectConeEquidistant {b : ℝ} (hb₀ : 0 < b) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ rectConeEquidistant 1 b := by
  intro h0
  have hle := max_sqrt_le_third_of_mem_rectConeEquidistant zero_lt_one hb₀ h0
  have hpos : 0 < Real.sqrt (1 ^ 2 + 1) := Real.sqrt_pos.mpr (by norm_num)
  have h02 : (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  linarith [le_max_left (Real.sqrt (1 ^ 2 + 1)) (Real.sqrt (b ^ 2 + 1))]

/-- For `a = 1` and `0 < b < 1`, `rectConeEquidistant 1 b` is not closed under nonnegative
scalar multiplication. -/
theorem not_smul_closed_rectConeEquidistant {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) :
    ¬ ∀ q ∈ rectConeEquidistant 1 b, ∀ r : ℝ, 0 ≤ r → r • q ∈ rectConeEquidistant 1 b := by
  intro hclosed
  have hlt : Real.sqrt (b ^ 2 + 1) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, Real.sqrt 2]
  have hp₀ : p₀ ∈ rectConeEquidistant 1 b := by
    rw [mem_rectConeEquidistant_iff zero_lt_one hb₀]
    refine ⟨?_, ?_⟩
    · norm_num [p₀]
    · simp only [p₀, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
      nlinarith
  have h0 : (0 : ℝ) • p₀ ∈ rectConeEquidistant 1 b := hclosed p₀ hp₀ 0 le_rfl
  rw [zero_smul] at h0
  exact zero_notMem_rectConeEquidistant hb₀ h0

/-- For `a = 1` and `0 < b < 1`, `rectConeEquidistant 1 b` is not a translate of any cone
closed under nonnegative scalar multiplication, because its minimum-`z` slice `z = √2` is a
line segment of positive length `2 * (√2 - √(b² + 1)) / b > 0` rather than a single apex. -/
theorem rectConeEquidistant_not_translate_cone {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) :
    ¬ ∃ (v₀ : EuclideanSpace ℝ (Fin 3)) (K' : Set (EuclideanSpace ℝ (Fin 3))),
      (∀ x ∈ K', ∀ r : ℝ, 0 ≤ r → r • x ∈ K') ∧
      rectConeEquidistant 1 b = (fun x ↦ v₀ + x) '' K' := by
  rintro ⟨v₀, K', hK', heq⟩
  have hlt : Real.sqrt (b ^ 2 + 1) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  let L : ℝ := (Real.sqrt 2 - Real.sqrt (b ^ 2 + 1)) / b
  have hL : 0 < L := div_pos (sub_pos.mpr hlt) hb₀
  have hbL : b * L = Real.sqrt 2 - Real.sqrt (b ^ 2 + 1) := mul_div_cancel₀ _ hb₀.ne'
  let pPos : EuclideanSpace ℝ (Fin 3) := !₂[0, L, Real.sqrt 2]
  let pNeg : EuclideanSpace ℝ (Fin 3) := !₂[0, -L, Real.sqrt 2]
  have hpPos : pPos ∈ rectConeEquidistant 1 b := by
    rw [mem_rectConeEquidistant_iff zero_lt_one hb₀]
    refine ⟨by norm_num [pPos], ?_⟩
    have hy1 : pPos 1 = L := rfl
    have hy2 : pPos 2 = Real.sqrt 2 := rfl
    rw [hy1, hy2, abs_of_pos hL, hbL]
    linarith
  have hpNeg : pNeg ∈ rectConeEquidistant 1 b := by
    rw [mem_rectConeEquidistant_iff zero_lt_one hb₀]
    refine ⟨by norm_num [pNeg], ?_⟩
    have hy1 : pNeg 1 = -L := rfl
    have hy2 : pNeg 2 = Real.sqrt 2 := rfl
    rw [hy1, hy2, abs_neg, abs_of_pos hL, hbL]
    linarith
  have hpPos' : pPos ∈ (fun x ↦ v₀ + x) '' K' := heq ▸ hpPos
  have hpNeg' : pNeg ∈ (fun x ↦ v₀ + x) '' K' := heq ▸ hpNeg
  obtain ⟨xPos, hxPosK, hxPosEq⟩ := hpPos'
  obtain ⟨xNeg, hxNegK, hxNegEq⟩ := hpNeg'
  have hv₀_mem : v₀ ∈ rectConeEquidistant 1 b := by
    rw [heq]
    refine ⟨0, ?_, add_zero v₀⟩
    simpa using hK' xPos hxPosK 0 le_rfl
  have h2xPos_mem : v₀ + (2 : ℝ) • xPos ∈ rectConeEquidistant 1 b := by
    rw [heq]
    exact ⟨(2 : ℝ) • xPos, hK' xPos hxPosK 2 (by norm_num), rfl⟩
  have h2xNeg_mem : v₀ + (2 : ℝ) • xNeg ∈ rectConeEquidistant 1 b := by
    rw [heq]
    exact ⟨(2 : ℝ) • xNeg, hK' xNeg hxNegK 2 (by norm_num), rfl⟩
  have hz_low : Real.sqrt 2 ≤ v₀ 2 := by
    have h := max_sqrt_le_third_of_mem_rectConeEquidistant zero_lt_one hb₀ hv₀_mem
    have h1 : Real.sqrt (1 ^ 2 + 1) = Real.sqrt 2 := by norm_num
    rw [h1] at h
    exact le_trans (le_max_left _ _) h
  have hz_2xPos : (v₀ + (2 : ℝ) • xPos) 2 = 2 * Real.sqrt 2 - v₀ 2 := by
    have hxPos2 : v₀ 2 + xPos 2 = Real.sqrt 2 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hxPosEq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hz_high : v₀ 2 ≤ Real.sqrt 2 := by
    have h := max_sqrt_le_third_of_mem_rectConeEquidistant zero_lt_one hb₀ h2xPos_mem
    have h1 : Real.sqrt (1 ^ 2 + 1) = Real.sqrt 2 := by norm_num
    rw [h1, hz_2xPos] at h
    linarith [le_max_left (Real.sqrt 2) (Real.sqrt (b ^ 2 + 1))]
  have hv₀2 : v₀ 2 = Real.sqrt 2 := le_antisymm hz_high hz_low
  rw [mem_rectConeEquidistant_iff zero_lt_one hb₀] at h2xPos_mem h2xNeg_mem
  have hy_2xPos : (v₀ + (2 : ℝ) • xPos) 1 = 2 * L - v₀ 1 := by
    have hxPos1 : v₀ 1 + xPos 1 = L :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hxPosEq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hy_2xNeg : (v₀ + (2 : ℝ) • xNeg) 1 = -2 * L - v₀ 1 := by
    have hxNeg1 : v₀ 1 + xNeg 1 = -L :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hxNegEq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hz_2xNeg : (v₀ + (2 : ℝ) • xNeg) 2 = Real.sqrt 2 := by
    have hxNeg2 : v₀ 2 + xNeg 2 = Real.sqrt 2 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hxNegEq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hboundPos : b * |2 * L - v₀ 1| ≤ b * L := by
    have h := h2xPos_mem.2
    rw [hy_2xPos, hz_2xPos, hv₀2] at h
    linarith
  have hboundNeg : b * |-2 * L - v₀ 1| ≤ b * L := by
    have h := h2xNeg_mem.2
    rw [hy_2xNeg, hz_2xNeg] at h
    linarith
  have habsPos : |2 * L - v₀ 1| ≤ L := le_of_mul_le_mul_left hboundPos hb₀
  have habsNeg : |-2 * L - v₀ 1| ≤ L := le_of_mul_le_mul_left hboundNeg hb₀
  rw [abs_le] at habsPos habsNeg
  linarith

/-- For `a = 1`, `0 < b < 1`, and `z₀ > √2`, the horizontal slice `{q ∈ rectConeEquidistant 1 b |
q 2 = z₀}` is the rectangle `[-(z₀ - √2), z₀ - √2] × [-(z₀ - √(b² + 1)) / b,
(z₀ - √(b² + 1)) / b]`. -/
theorem mem_rectConeEquidistant_slice_iff
    {b z₀ : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hz₀ : Real.sqrt 2 < z₀)
    (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ rectConeEquidistant 1 b ∧ q 2 = z₀ ↔
      q 0 ∈ Set.Icc (-(z₀ - Real.sqrt 2)) (z₀ - Real.sqrt 2) ∧
      q 1 ∈ Set.Icc (-((z₀ - Real.sqrt (b ^ 2 + 1)) / b))
        ((z₀ - Real.sqrt (b ^ 2 + 1)) / b) ∧
      q 2 = z₀ := by
  have _ := hb₁
  have _ := hz₀
  set w : ℝ := (z₀ - Real.sqrt (b ^ 2 + 1)) / b
  have hbw : b * w = z₀ - Real.sqrt (b ^ 2 + 1) := mul_div_cancel₀ _ hb₀.ne'
  rw [mem_rectConeEquidistant_iff zero_lt_one hb₀]
  simp only [Set.mem_Icc, one_pow, one_mul]
  have h1 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h1]
  constructor
  · rintro ⟨⟨hx, hy⟩, hz⟩
    rw [hz] at hx hy
    have hx' : -(z₀ - Real.sqrt 2) ≤ q 0 ∧ q 0 ≤ z₀ - Real.sqrt 2 :=
      abs_le.mp (by linarith)
    have hy_abs : |b * q 1| ≤ b * w := by
      rw [abs_mul, abs_of_pos hb₀]
      linarith
    have hy_mul : -(b * w) ≤ b * q 1 ∧ b * q 1 ≤ b * w := abs_le.mp hy_abs
    have hy' : -w ≤ q 1 ∧ q 1 ≤ w :=
      ⟨le_of_mul_le_mul_left (by linarith) hb₀, le_of_mul_le_mul_left hy_mul.2 hb₀⟩
    exact ⟨hx', hy', hz⟩
  · rintro ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, hz⟩
    have hx' : |q 0| ≤ z₀ - Real.sqrt 2 := abs_le.mpr ⟨hx₁, hx₂⟩
    have hy_mul₁ : -(b * w) ≤ b * q 1 := by
      have := mul_le_mul_of_nonneg_left hy₁ hb₀.le
      linarith
    have hy_mul₂ : b * q 1 ≤ b * w := mul_le_mul_of_nonneg_left hy₂ hb₀.le
    have hy_abs : |b * q 1| ≤ b * w := abs_le.mpr ⟨hy_mul₁, hy_mul₂⟩
    rw [abs_mul, abs_of_pos hb₀] at hy_abs
    refine ⟨⟨?_, ?_⟩, hz⟩ <;> linarith

/-- The horizontal slice aspect ratio `(1 - √2 / z₀) / ((1 - √(b² + 1) / z₀) / b)` of
`rectConeEquidistant 1 b` at height `z₀`. -/
noncomputable def rectConeEquidistantAspectRatio (b z₀ : ℝ) : ℝ :=
  (1 - Real.sqrt 2 / z₀) / ((1 - Real.sqrt (b ^ 2 + 1) / z₀) / b)

theorem rectConeEquidistantAspectRatio_def (b z₀ : ℝ) :
    rectConeEquidistantAspectRatio b z₀ =
      (1 - Real.sqrt 2 / z₀) / ((1 - Real.sqrt (b ^ 2 + 1) / z₀) / b) :=
  rfl

/-- For `z₀ > √2` and `0 < b < 1`, the ratio of the `x`-side length `2 (z₀ - √2)` to the
`y`-side length `2 (z₀ - √(b² + 1)) / b` of the horizontal slice equals
`rectConeEquidistantAspectRatio b z₀`. -/
theorem rectConeEquidistant_side_ratio_eq
    {b z₀ : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hz₀ : Real.sqrt 2 < z₀) :
    (2 * (z₀ - Real.sqrt 2)) / (2 * ((z₀ - Real.sqrt (b ^ 2 + 1)) / b)) =
      rectConeEquidistantAspectRatio b z₀ := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt (b ^ 2 + 1) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hz_ne : z₀ ≠ 0 := by linarith
  have hnum : z₀ - Real.sqrt 2 = z₀ * (1 - Real.sqrt 2 / z₀) := by
    field_simp [hz_ne]
  have hden : z₀ - Real.sqrt (b ^ 2 + 1) = z₀ * (1 - Real.sqrt (b ^ 2 + 1) / z₀) := by
    field_simp [hz_ne]
  have h2z_ne : 2 * z₀ ≠ 0 := mul_ne_zero (by norm_num) hz_ne
  rw [rectConeEquidistantAspectRatio_def, hnum, hden]
  calc
    2 * (z₀ * (1 - Real.sqrt 2 / z₀)) / (2 * (z₀ * (1 - Real.sqrt (b ^ 2 + 1) / z₀) / b))
        = ((2 * z₀) * (1 - Real.sqrt 2 / z₀)) /
            ((2 * z₀) * ((1 - Real.sqrt (b ^ 2 + 1) / z₀) / b)) := by ring
    _ = (1 - Real.sqrt 2 / z₀) / ((1 - Real.sqrt (b ^ 2 + 1) / z₀) / b) :=
      mul_div_mul_left _ _ h2z_ne

/-- As `z₀ → ∞`, the aspect ratio `rectConeEquidistantAspectRatio b z₀` of the horizontal slice
of `rectConeEquidistant 1 b` converges to `b` (the aspect ratio `(1 / 1) / (1 / b)` of the
base rectangle of `rectCone 1 b`). -/
theorem tendsto_rectConeEquidistantAspectRatio {b : ℝ} (hb₀ : 0 < b) :
    Filter.Tendsto (rectConeEquidistantAspectRatio b) Filter.atTop (nhds b) := by
  have h1 : Filter.Tendsto (fun z₀ : ℝ ↦ Real.sqrt 2 / z₀) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 : Filter.Tendsto (fun z₀ : ℝ ↦ Real.sqrt (b ^ 2 + 1) / z₀) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hnum : Filter.Tendsto (fun z₀ : ℝ ↦ 1 - Real.sqrt 2 / z₀) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa using h
  have hden :
      Filter.Tendsto (fun z₀ : ℝ ↦ (1 - Real.sqrt (b ^ 2 + 1) / z₀) / b)
        Filter.atTop (nhds (1 / b)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).div_const b
    simpa using h
  have hinv_ne : (1 / b : ℝ) ≠ 0 := one_div_ne_zero hb₀.ne'
  have hlim : (1 : ℝ) / (1 / b) = b := one_div_one_div b
  have hdiv := hnum.div hden hinv_ne
  rw [hlim] at hdiv
  exact hdiv

end RectangularCone

end Papers.arxiv_2406_05563
