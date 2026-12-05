module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina Kamber Hamzić, László Németh, Zenan Å
   abanac, "Generalisation of an IMO Geometry Problem", arXiv:2408.01071,
   https://arxiv.org/abs/2408.01071, DOI: https://doi.org/10.1017/mag.2025.10076. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RadicalAxis
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Order.Filter.AtTopBot.Field
public import Papers.arxiv_2408_01071.Parametrization

/-!
# Analytic Coordinate Theorems for the Generalised IMO Problem

Section 2 coordinate proofs for Dina Kamber Hamzić, László Németh, and Zenan Šabanac,
*Generalisation of an IMO Geometry Problem* (*Math. Gaz.* **109** (2025), 273–280;
`arXiv:2408.01071`):

* **Vertical lines and radical axis**: `verticalLine p` representing `x = p` in `ℝ²`, its
  orthogonality to the center line, parallelism, tangents at `A, B, C, D`, and identification of
  `(leftCircle a r₁).radicalAxis (rightCircle a r₂)` with `verticalLine ((r₁² - r₂²) / (4a))`.
* **Generic intersection and variation**: for any `q ≠ 0` and `r₁ + r₂ - 2a ≠ 0`, `AM` and `DN`
  are non-parallel and meet uniquely at `P' = (targetX p a r₁ r₂, targetY p q a r₁ r₂)` on the
  parallel line `verticalLine (targetX p a r₁ r₂)`, moving strictly with `q` off `B, C`, and
  fixing `p` if and only if `p` is the radical axis.
* **Special cases**:
  1. `P` on the center line (`q = 0`): `M = A`, `N = D`, parallel disjoint tangents, and
     `|targetY p q a r₁ r₂| → ∞` as `q → 0`.
  2. `p` through `B` or `C`: constant locus `P' = A` or `P' = D`, with `p'` tangent to `k₁` or
     `k₂`.
  3. Externally tangent circles (`r₁ + r₂ = 2a`): `B = C`, `IsExtTangentAt`, collinearity of
     `P, C, B, M, N`, Thales right angles `∠AMC = ∠DNB = π/2`, and parallel lines `AM ∥ DN`.

## Main declarations

* `Imo1995Generalisation.verticalLine`, `Imo1995Generalisation.radicalAxis_symm_eq_verticalLine`.
* `Imo1995Generalisation.coord_generalisation_unique_inter`,
  `Imo1995Generalisation.coord_generalisation_targetY_injOn`,
  `Imo1995Generalisation.coord_generalisation_radicalAxis_fixed`.
* `Imo1995Generalisation.coord_special_xAxis_parallel_tangents`,
  `Imo1995Generalisation.tendsto_abs_targetY_nhdsNE_zero_atTop`,
  `Imo1995Generalisation.coord_special_ptB_constant`,
  `Imo1995Generalisation.coord_special_ptC_constant`,
  `Imo1995Generalisation.coord_extTangent_parallel`.

## Source correspondence

* `IMO_geometry_problem_generalization.tex` (Section 2):
  - Line `x = p` and radical axis `x = (r₁² - r₂²)/(4a)`: `verticalLine`,
    `radicalAxis_symm_eq_verticalLine`.
  - Equations `\eqref{eq1}`–`\eqref{eq5}` and unique locus point `P'`:
    `coord_generalisation_unique_inter`, `coord_generalisation_targetY_injOn`,
    `coord_generalisation_radicalAxis_fixed`.
  - Special cases (`q = 0`, `p = a - r₂` or `r₁ - a`, `r₁ + r₂ = 2a`):
    `coord_special_xAxis_parallel_tangents`, `tendsto_abs_targetY_nhdsNE_zero_atTop`,
    `coord_special_ptB_constant`, `coord_special_ptC_constant`,
    `isExtTangentAt_leftCircle_rightCircle`, `coord_extTangent_parallel`.

## Formalization Notes

None.
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace Topology

namespace Imo1995Generalisation

open EuclideanGeometry

/-! ### Section 1: Vertical Lines in `ℝ²` and Radical-Axis Identification -/

/-- The vertical affine line `x = p` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def verticalLine (p : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (WithLp.toLp 2 ![p, 0]) (Submodule.span ℝ {WithLp.toLp 2 ![0, 1]})

/-- Definitional formula for `verticalLine`. -/
theorem verticalLine_def (p : ℝ) :
    verticalLine p =
      AffineSubspace.mk' (WithLp.toLp 2 ![p, 0]) (Submodule.span ℝ {WithLp.toLp 2 ![0, 1]}) := by
  rfl

/-- A point lies on `verticalLine p` if and only if its first coordinate equals `p`. -/
@[simp, grind =]
theorem mem_verticalLine_iff {p : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ verticalLine p ↔ x 0 = p := by
  rw [verticalLine_def, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congr_fun (congr_arg WithLp.ofLp hc) 0
    simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply,
      Matrix.cons_val_zero] at h0
    linarith
  · intro hx
    refine ⟨x 1, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · simp [hx]
    · simp

/-- Direction submodule of `verticalLine p`. -/
theorem direction_verticalLine (p : ℝ) :
    (verticalLine p).direction = Submodule.span ℝ {WithLp.toLp 2 ![0, 1]} := by
  rw [verticalLine_def, AffineSubspace.direction_mk']

/-- Every `verticalLine p` is nonempty. -/
theorem verticalLine_nonempty (p : ℝ) :
    (verticalLine p : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 ![p, 0], mem_verticalLine_iff.mpr rfl⟩

/-- Every `verticalLine p` is one-dimensional. -/
theorem finrank_direction_verticalLine (p : ℝ) :
    Module.finrank ℝ (verticalLine p).direction = 1 := by
  have hv : (WithLp.toLp 2 ![0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp at h1
  rw [direction_verticalLine, finrank_span_singleton hv]

/-- Any two vertical lines are parallel. -/
@[simp]
theorem verticalLine_parallel (p p' : ℝ) : verticalLine p ∥ verticalLine p' := by
  refine AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr ⟨?_, ?_⟩
  · rw [direction_verticalLine, direction_verticalLine]
  · exact iff_of_false
      ((AffineSubspace.nonempty_iff_ne_bot _).mp (verticalLine_nonempty p))
      ((AffineSubspace.nonempty_iff_ne_bot _).mp (verticalLine_nonempty p'))

/-- Two vertical lines coincide if and only if their defining abscissas coincide. -/
@[simp]
theorem verticalLine_eq_iff {p p' : ℝ} : verticalLine p = verticalLine p' ↔ p = p' := by
  constructor
  · intro h
    have hmem : WithLp.toLp 2 ![p, 0] ∈ verticalLine p' :=
      h ▸ (mem_verticalLine_iff.mpr rfl)
    simpa [mem_verticalLine_iff] using hmem
  · rintro rfl
    rfl

/-- Distinct vertical lines are disjoint. -/
theorem verticalLine_disjoint_of_ne {p p' : ℝ} (h : p ≠ p') :
    Disjoint (verticalLine p : Set (EuclideanSpace ℝ (Fin 2)))
      (verticalLine p' : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  rw [SetLike.mem_coe, mem_verticalLine_iff] at hx₁ hx₂
  exact h (hx₁.symm.trans hx₂)

/-- Every `verticalLine p` is orthogonal to the horizontal direction spanned by `(1, 0)`. -/
theorem verticalLine_direction_isOrtho_xAxis (p : ℝ) :
    (verticalLine p).direction ⟂ Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} := by
  rw [direction_verticalLine, Submodule.isOrtho_iff_inner_eq]
  rintro u hu v hv
  rcases Submodule.mem_span_singleton.mp hu with ⟨cu, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv with ⟨cv, rfl⟩
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]

/-- In the symmetric coordinate frame (`a ≠ 0`), the radical axis of `leftCircle a r₁` and
`rightCircle a r₂` is the vertical line `x = (r₁² - r₂²) / (4a)`. -/
theorem radicalAxis_symm_eq_verticalLine {a r₁ r₂ : ℝ} (ha : a ≠ 0) :
    (leftCircle a r₁).radicalAxis (rightCircle a r₂) =
      verticalLine ((r₁ ^ 2 - r₂ ^ 2) / (4 * a)) := by
  ext x
  rw [leftCircle_def, rightCircle_def, Sphere.mem_radicalAxis_symm_xAxis_iff ha,
    mem_verticalLine_iff]

private theorem isTangentAt_verticalLine_of_xCoord {c r q₀ : ℝ}
    (hq :
      WithLp.toLp 2 ![q₀, 0] ∈ (⟨WithLp.toLp 2 ![c, 0], r⟩ : Sphere (EuclideanSpace ℝ (Fin 2)))) :
    (⟨WithLp.toLp 2 ![c, 0], r⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).IsTangentAt
      (WithLp.toLp 2 ![q₀, 0]) (verticalLine q₀) := by
  refine ⟨hq, mem_verticalLine_iff.mpr rfl, fun x hx ↦ ?_⟩
  rw [mem_verticalLine_iff] at hx
  rw [Sphere.mem_orthRadius_iff_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, vsub_eq_sub, PiLp.sub_apply, hx, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_self, mul_zero, zero_mul, zero_add]

/-- The vertical line `x = -a - r₁` is tangent to `leftCircle a r₁` at `ptA a r₁`. -/
theorem isTangentAt_verticalLine_ptA (a r₁ : ℝ) (hr₁ : 0 ≤ r₁) :
    (leftCircle a r₁).IsTangentAt (ptA a r₁) (verticalLine (-a - r₁)) := by
  rw [leftCircle_def, ptA_def]
  exact isTangentAt_verticalLine_of_xCoord
    (by simpa [leftCircle_def, ptA_def] using ptA_mem_leftCircle hr₁)

/-- The vertical line `x = -a + r₁` is tangent to `leftCircle a r₁` at `ptC a r₁`. -/
theorem isTangentAt_verticalLine_ptC (a r₁ : ℝ) (hr₁ : 0 ≤ r₁) :
    (leftCircle a r₁).IsTangentAt (ptC a r₁) (verticalLine (-a + r₁)) := by
  rw [leftCircle_def, ptC_def]
  exact isTangentAt_verticalLine_of_xCoord
    (by simpa [leftCircle_def, ptC_def] using ptC_mem_leftCircle hr₁)

/-- The vertical line `x = a - r₂` is tangent to `rightCircle a r₂` at `ptB a r₂`. -/
theorem isTangentAt_verticalLine_ptB (a r₂ : ℝ) (hr₂ : 0 ≤ r₂) :
    (rightCircle a r₂).IsTangentAt (ptB a r₂) (verticalLine (a - r₂)) := by
  rw [rightCircle_def, ptB_def]
  exact isTangentAt_verticalLine_of_xCoord
    (by simpa [rightCircle_def, ptB_def] using ptB_mem_rightCircle hr₂)

/-- The vertical line `x = a + r₂` is tangent to `rightCircle a r₂` at `ptD a r₂`. -/
theorem isTangentAt_verticalLine_ptD (a r₂ : ℝ) (hr₂ : 0 ≤ r₂) :
    (rightCircle a r₂).IsTangentAt (ptD a r₂) (verticalLine (a + r₂)) := by
  rw [rightCircle_def, ptD_def]
  exact isTangentAt_verticalLine_of_xCoord
    (by simpa [rightCircle_def, ptD_def] using ptD_mem_rightCircle hr₂)

/-! ### Section 2: Generic Coordinate Theorem, Variation, and Radical Axis Fixed Line -/

private theorem not_parallel_of_cross_ne_zero {p₁ p₁' p₂ p₂' : EuclideanSpace ℝ (Fin 2)}
    (hcross : (p₁' 0 - p₁ 0) * (p₂' 1 - p₂ 1) - (p₁' 1 - p₁ 1) * (p₂' 0 - p₂ 0) ≠ 0) :
    ¬ line[ℝ, p₁, p₁'] ∥ line[ℝ, p₂, p₂'] := by
  intro hpar
  have hmem₁ : p₁' -ᵥ p₁ ∈ line[ℝ, p₁, p₁'].direction :=
    AffineSubspace.vsub_mem_direction
      (right_mem_affineSpan_pair ℝ p₁ p₁') (left_mem_affineSpan_pair ℝ p₁ p₁')
  rw [hpar.direction_eq, direction_affineSpan, vectorSpan_pair_rev,
    Submodule.mem_span_singleton] at hmem₁
  rcases hmem₁ with ⟨c, hc⟩
  have h0 : p₁' 0 - p₁ 0 = c * (p₂' 0 - p₂ 0) := by
    have hz := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hc
    simpa [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub] using hz.symm
  have h1 : p₁' 1 - p₁ 1 = c * (p₂' 1 - p₂ 1) := by
    have hz := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
    simpa [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub] using hz.symm
  apply hcross
  rw [h0, h1]
  ring

private theorem paramCircleLeft_ne_ptA {a r₁ u : ℝ} (hr₁ : r₁ ≠ 0) :
    paramCircleLeft a r₁ u ≠ ptA a r₁ := by
  intro h
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [paramCircleLeft_def, ptA_def, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  have hmul : (r₁ * (1 - u ^ 2) / (1 + u ^ 2) - a) * (1 + u ^ 2) = (-a - r₁) * (1 + u ^ 2) :=
    congrArg (· * (1 + u ^ 2)) h0
  rw [sub_mul, div_mul_cancel₀ _ hden] at hmul
  exact hr₁ (by linarith)

private theorem paramCircleRight_ne_ptD {a r₂ v : ℝ} (hr₂ : r₂ ≠ 0) (hv : v ≠ 0) :
    paramCircleRight a r₂ v ≠ ptD a r₂ := by
  intro h
  have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
  simp only [paramCircleRight_def, ptD_def, PiLp.toLp_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero] at h1
  have hden : 1 + v ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden] at h1
  rcases mul_eq_zero.mp h1 with h2 | hv0
  · rcases mul_eq_zero.mp h2 with htwo | hr0
    · norm_num at htwo
    · exact hr₂ hr0
  · exact hv hv0

private theorem ptB_ne_ptD {a r₂ : ℝ} (hr₂ : r₂ ≠ 0) : ptB a r₂ ≠ ptD a r₂ := by
  intro h
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [ptB_def, ptD_def, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
  exact hr₂ (by linarith)

private theorem finrank_affineSpan_pair_eq_one {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hne : p₁ ≠ p₂) :
    Module.finrank ℝ (line[ℝ, p₁, p₂]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair_rev, finrank_span_singleton (vsub_ne_zero.mpr hne.symm)]

/-- Properties of the second intersection `M` of line `CP` with `leftCircle a r₁` when
`q ≠ 0` and `0 < r₁`. -/
theorem secondInter_ptC_mem_and_ne {a r₁ p q : ℝ} (hr₁ : 0 < r₁) (hq : q ≠ 0) :
    let P := WithLp.toLp 2 ![p, q]
    let M := (leftCircle a r₁).secondInter (ptC a r₁) (P -ᵥ ptC a r₁)
    M ∈ leftCircle a r₁ ∧ M ∈ line[ℝ, ptC a r₁, P] ∧ M ≠ ptA a r₁ ∧
      (M = ptC a r₁ ↔ p = r₁ - a) := by
  dsimp only
  have hM : (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁) =
      paramCircleLeft a r₁ (tangentHalfU p q a r₁) :=
    secondInter_ptC_eq_paramCircleLeft a r₁ p hq
  refine ⟨(Sphere.secondInter_mem _).mpr (ptC_mem_leftCircle hr₁.le),
    Sphere.secondInter_vsub_mem_affineSpan _ _ _, ?_, ?_⟩
  · rw [hM]
    exact paramCircleLeft_ne_ptA hr₁.ne'
  · rw [hM]
    constructor
    · intro h
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
      simp only [paramCircleLeft_def, ptC_def, tangentHalfU_def, PiLp.toLp_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hden : 1 + ((r₁ - a - p) / q) ^ 2 ≠ 0 := by positivity
      rw [div_eq_zero_iff, or_iff_left hden] at h1
      have hu : (r₁ - a - p) / q = 0 := by
        rcases mul_eq_zero.mp h1 with h2 | hu
        · linarith
        · exact hu
      rw [div_eq_zero_iff, or_iff_left hq] at hu
      linarith
    · intro hp
      have hu : tangentHalfU p q a r₁ = 0 := by
        rw [tangentHalfU_def, hp, sub_self, zero_div]
      rw [hu, paramCircleLeft_zero]

/-- Properties of the second intersection `N` of line `BP` with `rightCircle a r₂` when
`q ≠ 0` and `0 < r₂`. -/
theorem secondInter_ptB_mem_and_ne {a r₂ p q : ℝ} (hr₂ : 0 < r₂) (hq : q ≠ 0) :
    let P := WithLp.toLp 2 ![p, q]
    let N := (rightCircle a r₂).secondInter (ptB a r₂) (P -ᵥ ptB a r₂)
    N ∈ rightCircle a r₂ ∧ N ∈ line[ℝ, ptB a r₂, P] ∧ N ≠ ptD a r₂ ∧
      (N = ptB a r₂ ↔ p = a - r₂) := by
  dsimp only
  refine ⟨(Sphere.secondInter_mem _).mpr (ptB_mem_rightCircle hr₂.le),
    Sphere.secondInter_vsub_mem_affineSpan _ _ _, ?_, ?_⟩
  · by_cases hpB : r₂ - a + p = 0
    · have hp_eq : p = a - r₂ := by linarith
      rw [hp_eq, secondInter_ptB_at_ptB]
      exact ptB_ne_ptD hr₂.ne'
    · rw [secondInter_ptB_eq_paramCircleRight a r₂ q hpB]
      have hv : tangentHalfV p q a r₂ ≠ 0 := by
        rw [tangentHalfV_def]
        exact div_ne_zero hq hpB
      exact paramCircleRight_ne_ptD hr₂.ne' hv
  · by_cases hpB : r₂ - a + p = 0
    · have hp_eq : p = a - r₂ := by linarith
      rw [hp_eq, secondInter_ptB_at_ptB]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · constructor
      · intro h
        rw [secondInter_ptB_eq_paramCircleRight a r₂ q hpB] at h
        have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
        simp only [paramCircleRight_def, ptB_def, tangentHalfV_def, PiLp.toLp_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        have hv : q / (r₂ - a + p) ≠ 0 := div_ne_zero hq hpB
        have hden : 1 + (q / (r₂ - a + p)) ^ 2 ≠ 0 := by positivity
        rw [div_eq_zero_iff, or_iff_left hden] at h1
        exfalso
        rcases mul_eq_zero.mp h1 with h2 | hv0
        · linarith
        · exact hv hv0
      · intro hp_eq
        exfalso
        apply hpB
        linarith

/-- Generic locus theorem in the symmetric coordinate frame: for `0 < r₁, r₂`,
`r₁ + r₂ - 2a ≠ 0`, and `q ≠ 0`, lines `AM` and `DN` are not parallel and intersect uniquely at
`P' = (targetX p a r₁ r₂, targetY p q a r₁ r₂)` on `verticalLine (targetX p a r₁ r₂)`. -/
theorem coord_generalisation_unique_inter {a r₁ r₂ p q : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hq : q ≠ 0) (hd : r₁ + r₂ - 2 * a ≠ 0) :
    let P := WithLp.toLp 2 ![p, q]
    let M := (leftCircle a r₁).secondInter (ptC a r₁) (P -ᵥ ptC a r₁)
    let N := (rightCircle a r₂).secondInter (ptB a r₂) (P -ᵥ ptB a r₂)
    let P' := WithLp.toLp 2 ![targetX p a r₁ r₂, targetY p q a r₁ r₂]
    ¬ line[ℝ, ptA a r₁, M] ∥ line[ℝ, ptD a r₂, N] ∧
      (∃! Q, Q ∈ line[ℝ, ptA a r₁, M] ∧ Q ∈ line[ℝ, ptD a r₂, N]) ∧
      P' ∈ line[ℝ, ptA a r₁, M] ∧ P' ∈ line[ℝ, ptD a r₂, N] ∧
      P' ∈ verticalLine (targetX p a r₁ r₂) := by
  dsimp only
  have hM_props := secondInter_ptC_mem_and_ne (a := a) (r₁ := r₁) (p := p) (q := q) hr₁ hq
  have hN_props := secondInter_ptB_mem_and_ne (a := a) (r₂ := r₂) (p := p) (q := q) hr₂ hq
  have hAM_ne : ptA a r₁ ≠
      (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁) :=
    hM_props.2.2.1.symm
  have hDN_ne : ptD a r₂ ≠
      (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂) :=
    hN_props.2.2.1.symm
  have hnotpar :
      ¬ line[ℝ, ptA a r₁,
            (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁)] ∥
        line[ℝ, ptD a r₂,
            (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂)] := by
    apply not_parallel_of_cross_ne_zero
    rw [secondInter_ptC_eq_paramCircleLeft a r₁ p hq]
    by_cases hpB : r₂ - a + p = 0
    · have hp_eq : p = a - r₂ := by linarith
      rw [hp_eq, secondInter_ptB_at_ptB]
      have hden_u : 1 + tangentHalfU (a - r₂) q a r₁ ^ 2 ≠ 0 := by positivity
      have hcross :
          (paramCircleLeft a r₁ (tangentHalfU (a - r₂) q a r₁) 0 - ptA a r₁ 0) *
              (ptB a r₂ 1 - ptD a r₂ 1) -
            (paramCircleLeft a r₁ (tangentHalfU (a - r₂) q a r₁) 1 - ptA a r₁ 1) *
              (ptB a r₂ 0 - ptD a r₂ 0) =
            4 * r₁ * r₂ * (r₁ + r₂ - 2 * a) / (q * (1 + tangentHalfU (a - r₂) q a r₁ ^ 2)) := by
        simp only [paramCircleLeft_def, ptA_def, ptB_def, ptD_def, tangentHalfU_def,
          PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [eq_div_iff (mul_ne_zero hq (by
          simpa only [tangentHalfU_def] using hden_u))]
        have hu_den : 1 + ((r₁ - a - (a - r₂)) / q) ^ 2 ≠ 0 := by positivity
        field_simp [hq, hu_den]
        ring
      rw [hcross]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr₁.ne') hr₂.ne') hd)
        (mul_ne_zero hq hden_u)
    · rw [secondInter_ptB_eq_paramCircleRight a r₂ q hpB]
      have hden_u : 1 + tangentHalfU p q a r₁ ^ 2 ≠ 0 := by positivity
      have hden_v : 1 + tangentHalfV p q a r₂ ^ 2 ≠ 0 := by positivity
      have hden_prod :
          (1 + tangentHalfU p q a r₁ ^ 2) * (1 + tangentHalfV p q a r₂ ^ 2) *
            (r₂ - a + p) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hden_u hden_v) hpB
      have hcross :
          (paramCircleLeft a r₁ (tangentHalfU p q a r₁) 0 - ptA a r₁ 0) *
              (paramCircleRight a r₂ (tangentHalfV p q a r₂) 1 - ptD a r₂ 1) -
            (paramCircleLeft a r₁ (tangentHalfU p q a r₁) 1 - ptA a r₁ 1) *
              (paramCircleRight a r₂ (tangentHalfV p q a r₂) 0 - ptD a r₂ 0) =
            4 * r₁ * r₂ * tangentHalfV p q a r₂ * (r₁ + r₂ - 2 * a) /
              ((1 + tangentHalfU p q a r₁ ^ 2) * (1 + tangentHalfV p q a r₂ ^ 2) *
                (r₂ - a + p)) := by
        simp only [paramCircleLeft_def, paramCircleRight_def, ptA_def, ptD_def,
          tangentHalfU_def, tangentHalfV_def, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [eq_div_iff (by simpa only [tangentHalfU_def, tangentHalfV_def] using hden_prod)]
        have hu_den : 1 + ((r₁ - a - p) / q) ^ 2 ≠ 0 := by positivity
        have hv_den : 1 + (q / (r₂ - a + p)) ^ 2 ≠ 0 := by positivity
        field_simp [hq, hpB, hu_den, hv_den]
        ring
      rw [hcross]
      have hv_ne : tangentHalfV p q a r₂ ≠ 0 := by
        rw [tangentHalfV_def]
        exact div_ne_zero hq hpB
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr₁.ne') hr₂.ne')
          hv_ne) hd)
        hden_prod
  have huniq :
      ∃! Q, Q ∈ line[ℝ, ptA a r₁,
            (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁)] ∧
          Q ∈ line[ℝ, ptD a r₂,
            (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂)] :=
    existsUnique_inter_of_not_parallel_finrank_two
      ⟨ptA a r₁, left_mem_affineSpan_pair ℝ _ _⟩
      ⟨ptD a r₂, left_mem_affineSpan_pair ℝ _ _⟩
      (finrank_affineSpan_pair_eq_one hAM_ne)
      (finrank_affineSpan_pair_eq_one hDN_ne)
      hnotpar
  have hP'_AM :
      WithLp.toLp 2 ![targetX p a r₁ r₂, targetY p q a r₁ r₂] ∈
        line[ℝ, ptA a r₁,
          (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁)] := by
    rw [mem_affineSpan_pair_iff_det_collinearMatrix_eq_zero hAM_ne,
      secondInter_ptC_eq_paramCircleLeft a r₁ p hq]
    exact det_collinearMatrix_ptA_target hq hd
  have hP'_DN :
      WithLp.toLp 2 ![targetX p a r₁ r₂, targetY p q a r₁ r₂] ∈
        line[ℝ, ptD a r₂,
          (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂)] := by
    by_cases hpB : r₂ - a + p = 0
    · have hp_eq : p = a - r₂ := by linarith
      have hDN_ne' : ptD a r₂ ≠ ptB a r₂ := (ptB_ne_ptD hr₂.ne').symm
      rw [hp_eq, secondInter_ptB_at_ptB, targetX_ptB_eq a r₁ r₂ hd, targetY_ptB_eq,
        mem_affineSpan_pair_iff_det_collinearMatrix_eq_zero hDN_ne', det_collinearMatrix]
      simp [ptD_def, ptB_def]
    · rw [mem_affineSpan_pair_iff_det_collinearMatrix_eq_zero hDN_ne,
        secondInter_ptB_eq_paramCircleRight a r₂ q hpB]
      exact det_collinearMatrix_ptD_target hq hd hpB
  exact ⟨hnotpar, huniq, hP'_AM, hP'_DN, mem_verticalLine_iff.mpr rfl⟩

/-- Any common intersection point `Q` of `AM` and `DN` in `coord_generalisation_unique_inter`
equals `WithLp.toLp 2 ![targetX p a r₁ r₂, targetY p q a r₁ r₂]`. -/
theorem coord_generalisation_inter_eq {a r₁ r₂ p q : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hq : q ≠ 0) (hd : r₁ + r₂ - 2 * a ≠ 0) {Q : EuclideanSpace ℝ (Fin 2)}
    (hQ₁ : Q ∈ line[ℝ, ptA a r₁,
      (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁)])
    (hQ₂ : Q ∈ line[ℝ, ptD a r₂,
      (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂)]) :
    Q = WithLp.toLp 2 ![targetX p a r₁ r₂, targetY p q a r₁ r₂] := by
  have h := coord_generalisation_unique_inter (a := a) (r₁ := r₁) (r₂ := r₂) (p := p) (q := q)
    hr₁ hr₂ hq hd
  exact h.2.1.unique ⟨hQ₁, hQ₂⟩ ⟨h.2.2.1, h.2.2.2.1⟩

/-- Strict variation of `targetY` with respect to `q ≠ 0` when `p ∉ {a - r₂, r₁ - a}`,
`r₁ + r₂ + 2a ≠ 0`, and `r₁ + r₂ - 2a ≠ 0`. -/
theorem coord_generalisation_targetY_injOn {a r₁ r₂ p : ℝ} (hsum : r₁ + r₂ + 2 * a ≠ 0)
    (hd : r₁ + r₂ - 2 * a ≠ 0) (hpB : p ≠ a - r₂) (hpC : p ≠ r₁ - a) {q₁ q₂ : ℝ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hq : q₁ ≠ q₂) :
    targetY p q₁ a r₁ r₂ ≠ targetY p q₂ a r₁ r₂ := by
  intro heq
  rw [targetY_def, targetY_def, div_eq_div_iff (mul_ne_zero hq₁ hd) (mul_ne_zero hq₂ hd)] at heq
  have hnum : (r₁ + r₂ + 2 * a) * (a - r₁ + p) * (a - r₂ - p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsum (by intro h; exact hpC (by linarith)))
      (by intro h; exact hpB (by linarith))
  have hqeq : q₂ * (r₁ + r₂ - 2 * a) = q₁ * (r₁ + r₂ - 2 * a) := by
    apply mul_left_cancel₀ hnum
    linarith
  exact hq (mul_right_cancel₀ hd hqeq).symm

/-- Fixed-line equivalence in the symmetric frame: the target vertical line `p'` equals `p` if
and only if `p` is the radical axis of `leftCircle a r₁` and `rightCircle a r₂`. -/
theorem coord_generalisation_radicalAxis_fixed {a r₁ r₂ p : ℝ} (ha : a ≠ 0)
    (hd : r₁ + r₂ - 2 * a ≠ 0) :
    verticalLine (targetX p a r₁ r₂) = verticalLine p ↔
      verticalLine p = (leftCircle a r₁).radicalAxis (rightCircle a r₂) := by
  rw [verticalLine_eq_iff, targetX_eq_self_iff ha hd, radicalAxis_symm_eq_verticalLine ha,
    verticalLine_eq_iff]

/-! ### Section 3: Special Cases of Section 2 -/

/-- When `P = (p, 0)` lies on the center line (with `P ≠ ptC a r₁`), the second intersection
of `CP` with `leftCircle a r₁` is `ptA a r₁`. -/
theorem secondInter_ptC_on_xAxis {a r₁ p : ℝ} (hp : p ≠ -a + r₁) :
    (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, 0] -ᵥ ptC a r₁) = ptA a r₁ := by
  have hd0 : p + a - r₁ ≠ 0 := by
    intro h
    exact hp (by linarith)
  have hinn :
      ⟪WithLp.toLp 2 ![p, 0] -ᵥ ptC a r₁, ptC a r₁ -ᵥ (leftCircle a r₁).center⟫ =
        (p + a - r₁) * r₁ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ptC_def, leftCircle_center]
    ring
  have hvv :
      ⟪WithLp.toLp 2 ![p, 0] -ᵥ ptC a r₁, WithLp.toLp 2 ![p, 0] -ᵥ ptC a r₁⟫ =
        (p + a - r₁) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ptC_def]
    ring
  rw [Sphere.secondInter, hinn, hvv]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [ptC_def, ptA_def]
    field_simp [hd0]
    ring
  · simp [ptC_def, ptA_def]

/-- When `P = (p, 0)` lies on the center line (with `P ≠ ptB a r₂`), the second intersection
of `BP` with `rightCircle a r₂` is `ptD a r₂`. -/
theorem secondInter_ptB_on_xAxis {a r₂ p : ℝ} (hp : p ≠ a - r₂) :
    (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, 0] -ᵥ ptB a r₂) = ptD a r₂ := by
  have hd0 : r₂ - a + p ≠ 0 := by
    intro h
    exact hp (by linarith)
  have hinn :
      ⟪WithLp.toLp 2 ![p, 0] -ᵥ ptB a r₂, ptB a r₂ -ᵥ (rightCircle a r₂).center⟫ =
        -(r₂ - a + p) * r₂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ptB_def, rightCircle_center]
    ring
  have hvv :
      ⟪WithLp.toLp 2 ![p, 0] -ᵥ ptB a r₂, WithLp.toLp 2 ![p, 0] -ᵥ ptB a r₂⟫ =
        (r₂ - a + p) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ptB_def]
    ring
  rw [Sphere.secondInter, hinn, hvv]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [ptB_def, ptD_def]
    field_simp [hd0]
    ring
  · simp [ptB_def, ptD_def]

/-- Special case `q = 0`: when `P = (p, 0)` avoids `B` and `C`, we obtain `M = ptA` and
`N = ptD`, whose vertical tangent lines `x = -a - r₁` and `x = a + r₂` are parallel and
disjoint whenever `r₁ + r₂ + 2a ≠ 0`. -/
theorem coord_special_xAxis_parallel_tangents {a r₁ r₂ p : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : r₁ + r₂ + 2 * a ≠ 0) (hpB : p ≠ a - r₂) (hpC : p ≠ r₁ - a) :
    let P := WithLp.toLp 2 ![p, 0]
    let M := (leftCircle a r₁).secondInter (ptC a r₁) (P -ᵥ ptC a r₁)
    let N := (rightCircle a r₂).secondInter (ptB a r₂) (P -ᵥ ptB a r₂)
    M = ptA a r₁ ∧ N = ptD a r₂ ∧
      (leftCircle a r₁).IsTangentAt (ptA a r₁) (verticalLine (-a - r₁)) ∧
      (rightCircle a r₂).IsTangentAt (ptD a r₂) (verticalLine (a + r₂)) ∧
      verticalLine (-a - r₁) ∥ verticalLine (a + r₂) ∧
      Disjoint (verticalLine (-a - r₁) : Set (EuclideanSpace ℝ (Fin 2)))
        (verticalLine (a + r₂) : Set (EuclideanSpace ℝ (Fin 2))) := by
  dsimp only
  refine ⟨secondInter_ptC_on_xAxis (fun h ↦ hpC (by linarith)), secondInter_ptB_on_xAxis hpB,
    isTangentAt_verticalLine_ptA a r₁ hr₁, isTangentAt_verticalLine_ptD a r₂ hr₂,
    verticalLine_parallel _ _, verticalLine_disjoint_of_ne (fun h ↦ hsum (by linarith))⟩

/-- Limiting blow-up of the ordinate `|targetY p q a r₁ r₂| → ∞` as `q → 0` (`q ≠ 0`) when
`P' ≠ A, D` (`p ≠ a - r₂`, `p ≠ r₁ - a`) and `r₁ + r₂ ± 2a ≠ 0`. -/
theorem tendsto_abs_targetY_nhdsNE_zero_atTop {p a r₁ r₂ : ℝ} (hsum : r₁ + r₂ + 2 * a ≠ 0)
    (hd : r₁ + r₂ - 2 * a ≠ 0) (hpB : p ≠ a - r₂) (hpC : p ≠ r₁ - a) :
    Filter.Tendsto (fun q ↦ |targetY p q a r₁ r₂|) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  let c : ℝ := (r₁ + r₂ + 2 * a) * (a - r₁ + p) * (a - r₂ - p) / (r₁ + r₂ - 2 * a)
  have hc_ne : c ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero hsum ?_) ?_) hd
    · intro h
      exact hpC (by linarith)
    · intro h
      exact hpB (by linarith)
  have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
  have heq : (fun q ↦ |targetY p q a r₁ r₂|) = fun q : ℝ ↦ |c| * ‖q⁻¹‖ := by
    ext q
    rw [targetY_def, Real.norm_eq_abs, ← abs_mul]
    congr 1
    dsimp only [c]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [heq]
  exact (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℝ)).const_mul_atTop hc_pos

/-- Special case `B ∈ p` (`p = a - r₂`): `P'` degenerates to the constant point `ptA a r₁`, and
the target vertical line `x = targetX (a - r₂) a r₁ r₂` is tangent to `leftCircle a r₁` at `ptA`. -/
theorem coord_special_ptB_constant {a r₁ r₂ q : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hq : q ≠ 0) (hd : r₁ + r₂ - 2 * a ≠ 0) :
    let P := WithLp.toLp 2 ![a - r₂, q]
    let M := (leftCircle a r₁).secondInter (ptC a r₁) (P -ᵥ ptC a r₁)
    let N := (rightCircle a r₂).secondInter (ptB a r₂) (P -ᵥ ptB a r₂)
    (∀ Q, Q ∈ line[ℝ, ptA a r₁, M] ∧ Q ∈ line[ℝ, ptD a r₂, N] → Q = ptA a r₁) ∧
      ptA a r₁ ∈ line[ℝ, ptA a r₁, M] ∧ ptA a r₁ ∈ line[ℝ, ptD a r₂, N] ∧
      (leftCircle a r₁).IsTangentAt (ptA a r₁) (verticalLine (targetX (a - r₂) a r₁ r₂)) := by
  dsimp only
  have hQ : ∀ Q, Q ∈ line[ℝ, ptA a r₁,
        (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![a - r₂, q] -ᵥ ptC a r₁)] ∧
      Q ∈ line[ℝ, ptD a r₂,
        (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![a - r₂, q] -ᵥ ptB a r₂)] →
      Q = ptA a r₁ := by
    intro Q ⟨h₁, h₂⟩
    rw [coord_generalisation_inter_eq hr₁ hr₂ hq hd h₁ h₂, targetX_ptB_eq a r₁ r₂ hd,
      targetY_ptB_eq, ptA_def]
  have htan : (leftCircle a r₁).IsTangentAt (ptA a r₁) (verticalLine (targetX (a - r₂) a r₁ r₂)) :=
    by
      rw [targetX_ptB_eq a r₁ r₂ hd]
      exact isTangentAt_verticalLine_ptA a r₁ hr₁.le
  refine ⟨hQ, left_mem_affineSpan_pair ℝ _ _, ?_, htan⟩
  have hptA :
      ptA a r₁ = WithLp.toLp 2 ![targetX (a - r₂) a r₁ r₂, targetY (a - r₂) q a r₁ r₂] := by
    rw [ptA_def, targetX_ptB_eq a r₁ r₂ hd, targetY_ptB_eq]
  have h := coord_generalisation_unique_inter (a := a) (r₁ := r₁) (r₂ := r₂) (p := a - r₂)
    (q := q) hr₁ hr₂ hq hd
  exact hptA ▸ h.2.2.2.1

/-- Special case `C ∈ p` (`p = r₁ - a`): `P'` degenerates to the constant point `ptD a r₂`, and
the target vertical line `x = targetX (r₁ - a) a r₁ r₂` is tangent to `rightCircle a r₂` at
`ptD`. -/
theorem coord_special_ptC_constant {a r₁ r₂ q : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hq : q ≠ 0) (hd : r₁ + r₂ - 2 * a ≠ 0) :
    let P := WithLp.toLp 2 ![r₁ - a, q]
    let M := (leftCircle a r₁).secondInter (ptC a r₁) (P -ᵥ ptC a r₁)
    let N := (rightCircle a r₂).secondInter (ptB a r₂) (P -ᵥ ptB a r₂)
    (∀ Q, Q ∈ line[ℝ, ptA a r₁, M] ∧ Q ∈ line[ℝ, ptD a r₂, N] → Q = ptD a r₂) ∧
      ptD a r₂ ∈ line[ℝ, ptA a r₁, M] ∧ ptD a r₂ ∈ line[ℝ, ptD a r₂, N] ∧
      (rightCircle a r₂).IsTangentAt (ptD a r₂) (verticalLine (targetX (r₁ - a) a r₁ r₂)) := by
  dsimp only
  have hQ : ∀ Q, Q ∈ line[ℝ, ptA a r₁,
        (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![r₁ - a, q] -ᵥ ptC a r₁)] ∧
      Q ∈ line[ℝ, ptD a r₂,
        (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![r₁ - a, q] -ᵥ ptB a r₂)] →
      Q = ptD a r₂ := by
    intro Q ⟨h₁, h₂⟩
    rw [coord_generalisation_inter_eq hr₁ hr₂ hq hd h₁ h₂, targetX_ptC_eq a r₁ r₂ hd,
      targetY_ptC_eq, ptD_def]
  have htan :
      (rightCircle a r₂).IsTangentAt (ptD a r₂) (verticalLine (targetX (r₁ - a) a r₁ r₂)) := by
    rw [targetX_ptC_eq a r₁ r₂ hd]
    exact isTangentAt_verticalLine_ptD a r₂ hr₂.le
  refine ⟨hQ, ?_, left_mem_affineSpan_pair ℝ _ _, htan⟩
  have hptD :
      ptD a r₂ = WithLp.toLp 2 ![targetX (r₁ - a) a r₁ r₂, targetY (r₁ - a) q a r₁ r₂] := by
    rw [ptD_def, targetX_ptC_eq a r₁ r₂ hd, targetY_ptC_eq]
  have h := coord_generalisation_unique_inter (a := a) (r₁ := r₁) (r₂ := r₂) (p := r₁ - a)
    (q := q) hr₁ hr₂ hq hd
  exact hptD ▸ h.2.2.1

/-- Under external tangency `r₁ + r₂ = 2a`, `ptB a r₂ = ptC a r₁`. -/
theorem ptB_eq_ptC_of_extTangent {a r₁ r₂ : ℝ} (htan : r₁ + r₂ = 2 * a) :
    ptB a r₂ = ptC a r₁ := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [ptB_def, ptC_def, PiLp.toLp_apply, Matrix.cons_val_zero]
    linarith
  · simp [ptB_def, ptC_def]

/-- Under external tangency `r₁ + r₂ = 2a` (`0 ≤ r₁, r₂`), `leftCircle a r₁` and
`rightCircle a r₂` are externally tangent at `ptC a r₁`. -/
theorem isExtTangentAt_leftCircle_rightCircle {a r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (htan : r₁ + r₂ = 2 * a) :
    (leftCircle a r₁).IsExtTangentAt (rightCircle a r₂) (ptC a r₁) := by
  refine ⟨ptC_mem_leftCircle hr₁, ptB_eq_ptC_of_extTangent htan ▸ ptB_mem_rightCircle hr₂, ?_⟩
  have hc₁ : dist (leftCircle a r₁).center (ptC a r₁) = r₁ := by
    rw [mem_sphere'.mp (ptC_mem_leftCircle hr₁), leftCircle_radius]
  have hc₂ : dist (ptC a r₁) (rightCircle a r₂).center = r₂ := by
    rw [← ptB_eq_ptC_of_extTangent htan, mem_sphere.mp (ptB_mem_rightCircle hr₂),
      rightCircle_radius]
  have hd : dist (leftCircle a r₁).center (rightCircle a r₂).center = 2 * a := by
    have ha : 0 ≤ 2 * a := by linarith
    rw [leftCircle_center, rightCircle_center, ← sq_eq_sq₀ dist_nonneg ha,
      EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    ring
  rw [← dist_add_dist_eq_iff, hc₁, hc₂, hd, htan]

/-- Special case `r₁ + r₂ = 2a` (external tangency): `P, C, B, M, N` are collinear, the inscribed
angles `∠ A M C` and `∠ D N B` are `π / 2` by Thales' theorem, and lines `AM` and `DN` are
parallel. -/
theorem coord_extTangent_parallel {a r₁ r₂ p q : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (htan : r₁ + r₂ = 2 * a) (hq : q ≠ 0) :
    let P := WithLp.toLp 2 ![p, q]
    let M := (leftCircle a r₁).secondInter (ptC a r₁) (P -ᵥ ptC a r₁)
    let N := (rightCircle a r₂).secondInter (ptB a r₂) (P -ᵥ ptB a r₂)
    Collinear ℝ ({P, ptC a r₁, ptB a r₂, M, N} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∠ (ptA a r₁) M (ptC a r₁) = π / 2 ∧
      ∠ (ptD a r₂) N (ptB a r₂) = π / 2 ∧
      line[ℝ, ptA a r₁, M] ∥ line[ℝ, ptD a r₂, N] := by
  dsimp only
  have hBC : ptB a r₂ = ptC a r₁ := ptB_eq_ptC_of_extTangent htan
  have hM_props := secondInter_ptC_mem_and_ne (a := a) (r₁ := r₁) (p := p) (q := q) hr₁ hq
  have hN_props := secondInter_ptB_mem_and_ne (a := a) (r₂ := r₂) (p := p) (q := q) hr₂ hq
  have hcol :
      Collinear ℝ
        ({WithLp.toLp 2 ![p, q], ptC a r₁, ptB a r₂,
          (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁),
          (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂)} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      ⟨ptC a r₁, WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁, ?_⟩
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [one_smul, vsub_vadd]⟩
    · exact ⟨0, by rw [zero_smul, zero_vadd]⟩
    · exact ⟨0, by rw [zero_smul, zero_vadd, hBC]⟩
    · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hM_props.2.1
      exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
    · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hN_props.2.1
      refine ⟨t, ?_⟩
      rw [← ht, hBC, AffineMap.lineMap_apply]
  have hang₁ :
      ∠ (ptA a r₁) ((leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁))
        (ptC a r₁) = π / 2 :=
    (Sphere.thales_theorem (isDiameter_leftCircle_ptA_ptC hr₁.le)).mpr hM_props.1
  have hang₂ :
      ∠ (ptD a r₂) ((rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂))
        (ptB a r₂) = π / 2 :=
    (Sphere.thales_theorem (isDiameter_rightCircle_ptB_ptD hr₂.le).symm).mpr hN_props.1
  have hvec :
      (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂) -ᵥ ptD a r₂ =
        -(r₂ / r₁) •
          ((leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁) -ᵥ
            ptA a r₁) := by
    rw [secondInter_ptC_eq_paramCircleLeft a r₁ p hq]
    by_cases hpB : r₂ - a + p = 0
    · have hp_eq : p = a - r₂ := by linarith
      have hu0 : tangentHalfU (a - r₂) q a r₁ = 0 := by
        rw [tangentHalfU_def]
        have hnum : r₁ - a - (a - r₂) = 0 := by linarith
        rw [hnum, zero_div]
      rw [hp_eq, secondInter_ptB_at_ptB, hu0, paramCircleLeft_zero]
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ptB_def, ptD_def,
          ptC_def, ptA_def, Matrix.cons_val_zero]
        field_simp [hr₁.ne']
        ring
      · simp [ptB_def, ptD_def, ptC_def, ptA_def]
    · rw [secondInter_ptB_eq_paramCircleRight a r₂ q hpB]
      have hv : tangentHalfV p q a r₂ ≠ 0 := by
        rw [tangentHalfV_def]
        exact div_ne_zero hq hpB
      have huv : tangentHalfU p q a r₁ = -(tangentHalfV p q a r₂)⁻¹ := by
        rw [tangentHalfU_def, tangentHalfV_def, inv_div]
        have hrel : r₁ - a - p = -(r₂ - a + p) := by linarith
        rw [hrel, neg_div]
      rw [huv]
      set v := tangentHalfV p q a r₂
      have hden_v : 1 + v ^ 2 ≠ 0 := by positivity
      have hden_vi : 1 + (-v⁻¹) ^ 2 ≠ 0 := by positivity
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          paramCircleRight_def, paramCircleLeft_def, ptD_def, ptA_def, Matrix.cons_val_zero]
        field_simp [hr₁.ne', hv, hden_v, hden_vi]
        ring
      · simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          paramCircleRight_def, paramCircleLeft_def, ptD_def, ptA_def, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        field_simp [hr₁.ne', hv, hden_v, hden_vi]
        ring
  have hscalar : -(r₂ / r₁) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hr₂.ne' hr₁.ne')
  have hpar :
      line[ℝ, ptA a r₁,
          (leftCircle a r₁).secondInter (ptC a r₁) (WithLp.toLp 2 ![p, q] -ᵥ ptC a r₁)] ∥
        line[ℝ, ptD a r₂,
          (rightCircle a r₂).secondInter (ptB a r₂) (WithLp.toLp 2 ![p, q] -ᵥ ptB a r₂)] := by
    refine AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr ⟨?_, ?_⟩
    · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev,
        hvec, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hscalar)]
    · exact iff_of_false
        ((AffineSubspace.nonempty_iff_ne_bot _).mp ⟨ptA a r₁, left_mem_affineSpan_pair ℝ _ _⟩)
        ((AffineSubspace.nonempty_iff_ne_bot _).mp ⟨ptD a r₂, left_mem_affineSpan_pair ℝ _ _⟩)
  exact ⟨hcol, hang₁, hang₂, hpar⟩

end Imo1995Generalisation
