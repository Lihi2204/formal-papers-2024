module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2402_16589.DiskParameterization
public import Papers.arxiv_2402_16589.SectorGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Tensor-Product Angular Maps, Circle Identity, Equivalence, and Coarse Meshes

Formalization of the tensor-product angular coordinate maps `(g₁, g₂)`, quarter-circle rational
models `(quarterCos, quarterSin)` and explicit inverse `quarterInv`, exact unit-circle identity
`g₁(ζ₂)² + g₂(ζ₂)² = 1`, radial norm `‖F(ζ₁, ζ₂)‖ = ζ₁`, collapse of `{0} × [0, 1]`, global
equivalence `diskParamEquiv : paramUnitSquare ≃ diskWithCrack` with explicit inverse `diskParamInv`,
unification `diskWithCrack = sectorDomain (2 * Real.pi)`, and exact coarse Bézier mesh
correspondence `F '' Q_{(1, j₂)} = K_{(1, j₂)}` from Thomas Apel and Philipp Zilk
(`arXiv:2402.16589`).

## Source correspondence

`2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):
* Section 4.1 (`\label{subsection: Parameterization}`, `\label{eq: coarse parametric mesh}`,
  `\label{eq: coarse physical mesh}`): `diskParam_singularEdge`, `paramUnitSquare`, `diskWithCrack`,
  `diskWithCrack_eq_sectorDomain_two_pi`, `coarseParamMesh`, `coarsePhysMesh`,
  `diskParam_image_coarseParamMesh`.
* Appendix A (`\label{eq: Tensor-product form of F}`): `g1`, `g2`, `diskParam_eq_radial_mul_g`.
* Appendix B (`\label{sec: appendix comparison}`): `quarterDenom_eq`,
  `quarterCos_sq_add_quarterSin_sq`, `g1_sq_add_g2_sq`, `norm_diskParam_eq`, `diskParamEquiv`.
-/

public section

namespace Papers.arxiv_2402_16589

/-! ### 1. Angular Maps `g₁, g₂` and Quarter-Circle Rational Models -/

/-- First angular NURBS coordinate `g₁(ζ₂)`. -/
noncomputable def g1 (ζ₂ : ℝ) : ℝ :=
  (angularBSpline 0 ζ₂ + angularBSpline 1 ζ₂ / Real.sqrt 2 -
    angularBSpline 3 ζ₂ / Real.sqrt 2 - angularBSpline 4 ζ₂ -
    angularBSpline 5 ζ₂ / Real.sqrt 2 + angularBSpline 7 ζ₂ / Real.sqrt 2 +
    angularBSpline 8 ζ₂) / unitWeightFn ζ₂
theorem g1_def : g1 = fun ζ₂ ↦
    (angularBSpline 0 ζ₂ + angularBSpline 1 ζ₂ / Real.sqrt 2 -
      angularBSpline 3 ζ₂ / Real.sqrt 2 - angularBSpline 4 ζ₂ -
      angularBSpline 5 ζ₂ / Real.sqrt 2 + angularBSpline 7 ζ₂ / Real.sqrt 2 +
      angularBSpline 8 ζ₂) / unitWeightFn ζ₂ := by rfl
@[simp, grind =] theorem g1_apply (ζ₂ : ℝ) : g1 ζ₂ =
    (angularBSpline 0 ζ₂ + angularBSpline 1 ζ₂ / Real.sqrt 2 -
      angularBSpline 3 ζ₂ / Real.sqrt 2 - angularBSpline 4 ζ₂ -
      angularBSpline 5 ζ₂ / Real.sqrt 2 + angularBSpline 7 ζ₂ / Real.sqrt 2 +
      angularBSpline 8 ζ₂) / unitWeightFn ζ₂ := by rfl

/-- Second angular NURBS coordinate `g₂(ζ₂)`. -/
noncomputable def g2 (ζ₂ : ℝ) : ℝ :=
  (angularBSpline 1 ζ₂ / Real.sqrt 2 + angularBSpline 2 ζ₂ +
    angularBSpline 3 ζ₂ / Real.sqrt 2 - angularBSpline 5 ζ₂ / Real.sqrt 2 -
    angularBSpline 6 ζ₂ - angularBSpline 7 ζ₂ / Real.sqrt 2) / unitWeightFn ζ₂
theorem g2_def : g2 = fun ζ₂ ↦
    (angularBSpline 1 ζ₂ / Real.sqrt 2 + angularBSpline 2 ζ₂ +
      angularBSpline 3 ζ₂ / Real.sqrt 2 - angularBSpline 5 ζ₂ / Real.sqrt 2 -
      angularBSpline 6 ζ₂ - angularBSpline 7 ζ₂ / Real.sqrt 2) / unitWeightFn ζ₂ := by rfl
@[simp, grind =] theorem g2_apply (ζ₂ : ℝ) : g2 ζ₂ =
    (angularBSpline 1 ζ₂ / Real.sqrt 2 + angularBSpline 2 ζ₂ +
      angularBSpline 3 ζ₂ / Real.sqrt 2 - angularBSpline 5 ζ₂ / Real.sqrt 2 -
      angularBSpline 6 ζ₂ - angularBSpline 7 ζ₂ / Real.sqrt 2) / unitWeightFn ζ₂ := by rfl

/-- Rational Bézier cosine-like model on the first quarter `[0, 1]`. -/
noncomputable def quarterCos (t : ℝ) : ℝ :=
  ((1 - t) ^ 2 + Real.sqrt 2 * t * (1 - t)) / (1 - (2 - Real.sqrt 2) * t * (1 - t))
theorem quarterCos_def : quarterCos = fun t ↦
    ((1 - t) ^ 2 + Real.sqrt 2 * t * (1 - t)) / (1 - (2 - Real.sqrt 2) * t * (1 - t)) := by rfl
@[simp, grind =] theorem quarterCos_apply (t : ℝ) : quarterCos t =
    ((1 - t) ^ 2 + Real.sqrt 2 * t * (1 - t)) / (1 - (2 - Real.sqrt 2) * t * (1 - t)) := by rfl

/-- Rational Bézier sine-like model on the first quarter `[0, 1]`. -/
noncomputable def quarterSin (t : ℝ) : ℝ :=
  (Real.sqrt 2 * t * (1 - t) + t ^ 2) / (1 - (2 - Real.sqrt 2) * t * (1 - t))
theorem quarterSin_def : quarterSin = fun t ↦
    (Real.sqrt 2 * t * (1 - t) + t ^ 2) / (1 - (2 - Real.sqrt 2) * t * (1 - t)) := by rfl
@[simp, grind =] theorem quarterSin_apply (t : ℝ) : quarterSin t =
    (Real.sqrt 2 * t * (1 - t) + t ^ 2) / (1 - (2 - Real.sqrt 2) * t * (1 - t)) := by rfl

/-- Complementary symmetry `quarterSin t = quarterCos (1 - t)`. -/
theorem quarterSin_eq_quarterCos_one_sub (t : ℝ) : quarterSin t = quarterCos (1 - t) := by
  rw [quarterSin_apply, quarterCos_apply]; ring_nf

/-- Expanded Bernstein-basis form of `1 - (2 - √2) t (1 - t)`. -/
theorem quarterDenom_eq (t : ℝ) :
    1 - (2 - Real.sqrt 2) * t * (1 - t) = (1 - t) ^ 2 + Real.sqrt 2 * t * (1 - t) + t ^ 2 := by ring

/-- Global strict positivity of `1 - (2 - √2) t (1 - t)`. -/
theorem quarterDenom_pos (t : ℝ) : 0 < 1 - (2 - Real.sqrt 2) * t * (1 - t) := by
  have heq : 1 - (2 - Real.sqrt 2) * t * (1 - t) =
      (1 - t + t * (Real.sqrt 2 / 2)) ^ 2 + t ^ 2 / 2 := by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num
  · linarith [heq, sq_nonneg (1 - t + t * (Real.sqrt 2 / 2)), sq_pos_of_ne_zero ht]

/-- Quarter-circle rotational reduction of `g1` on `[q / 4, (q + 1) / 4]` (`q : Fin 4`). -/
theorem g1_quarter (q : Fin 4) {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) :
    let t := 4 * ζ₂ - (q : ℝ)
    g1 ζ₂ = match q with
      | 0 => quarterCos t | 1 => -quarterSin t | 2 => -quarterCos t | 3 => quarterSin t := by
  rw [g1_apply, unitWeightFn_quarter hζ₂]; simp_rw [angularBSpline_eq_quarter q _ hζ₂]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd := (quarterDenom_pos (4 * ζ₂ - (q : ℝ))).ne'
  fin_cases q <;> simp [quarterCos_apply, quarterSin_apply] <;> field_simp [hs, hd] <;>
    ring_nf <;> simp [hsq] <;> ring

/-- Quarter-circle rotational reduction of `g2` on `[q / 4, (q + 1) / 4]` (`q : Fin 4`). -/
theorem g2_quarter (q : Fin 4) {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) :
    let t := 4 * ζ₂ - (q : ℝ)
    g2 ζ₂ = match q with
      | 0 => quarterSin t | 1 => quarterCos t | 2 => -quarterSin t | 3 => -quarterCos t := by
  rw [g2_apply, unitWeightFn_quarter hζ₂]; simp_rw [angularBSpline_eq_quarter q _ hζ₂]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd := (quarterDenom_pos (4 * ζ₂ - (q : ℝ))).ne'
  fin_cases q <;> simp [quarterCos_apply, quarterSin_apply] <;> field_simp [hs, hd] <;>
    ring_nf <;> simp [hsq] <;> ring

/-- Tensor-product factorization `F(ζ₁, ζ₂) = ζ₁ • (g₁(ζ₂), g₂(ζ₂))` on `[0, 1]²`. -/
theorem diskParam_eq_radial_mul_g {ζ : ℝ × ℝ} (hζ : ζ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    diskParam ζ = ζ.1 • !₂[g1 ζ.2, g2 ζ.2] := by
  have hW : NURBS.weightSum diskWeights (fun i ↦ diskBSplineBasis i ζ) = unitWeightFn ζ.2 := by
    rw [← diskWeightFn_apply, show ζ = (ζ.1, ζ.2) from rfl, diskWeightFn_eq_unitWeightFn hζ.1 ζ.2]
  have hr1 : radialBSpline 1 ζ.1 = ζ.1 := radialBSpline_one_eq hζ.1
  have hunit := (unitWeightFn_pos hζ.2).ne'; have hsq : Real.sqrt 2 ≠ 0 := by positivity
  ext k; fin_cases k <;>
  · simp only [diskParam_apply, NURBS.point_euclidean_apply, NURBS.basis_apply, hW]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, diskBSplineBasis_apply,
      diskControlPoints_fst_zero, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hr1]
    simp only [Fin.sum_univ_succ, Fin.isValue, diskControlPoints_fst_one, diskWeights_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, PiLp.smul_apply, smul_eq_mul, g1_apply, g2_apply]
    norm_num; field_simp [hunit, hsq]; ring_nf

/-- Collapse of the singular edge `{(0, ζ₂) : ζ₂ ∈ [0, 1]}` to `(0, 0)`. -/
theorem diskParam_singularEdge {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1) : diskParam (0, ζ₂) = 0 := by
  rw [diskParam_eq_radial_mul_g ⟨⟨le_rfl, zero_le_one⟩, hζ₂⟩, zero_smul]

/-- Circle identity `quarterCos t ^ 2 + quarterSin t ^ 2 = 1` for all `t : ℝ`. -/
theorem quarterCos_sq_add_quarterSin_sq (t : ℝ) : quarterCos t ^ 2 + quarterSin t ^ 2 = 1 := by
  rw [quarterCos_apply, quarterSin_apply, div_pow, div_pow, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 (quarterDenom_pos t).ne')]
  ring_nf; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Exact unit-circle identity `g₁(ζ₂)² + g₂(ζ₂)² = 1` for all `ζ₂ ∈ [0, 1]`. -/
theorem g1_sq_add_g2_sq {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1) : g1 ζ₂ ^ 2 + g2 ζ₂ ^ 2 = 1 := by
  obtain ⟨q, hq⟩ := quarter_of_mem_Icc hζ₂; rw [g1_quarter q hq, g2_quarter q hq]
  fin_cases q <;> dsimp only <;> simp only [neg_sq, quarterCos_sq_add_quarterSin_sq, add_comm]

/-- Radial norm identity `‖F(ζ₁, ζ₂)‖ = ζ₁` on `[0, 1]²`. -/
theorem norm_diskParam_eq {ζ : ℝ × ℝ} (hζ₁ : ζ.1 ∈ Set.Icc (0 : ℝ) 1)
    (hζ₂ : ζ.2 ∈ Set.Icc (0 : ℝ) 1) : ‖diskParam ζ‖ = ζ.1 := by
  rw [diskParam_eq_radial_mul_g ⟨hζ₁, hζ₂⟩, norm_smul, Real.norm_of_nonneg hζ₁.1,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [g1_sq_add_g2_sq hζ₂, Real.sqrt_one, mul_one]

/-! ### 2. Domain Equivalence `paramUnitSquare ≃ diskWithCrack` and Explicit Inverse -/

/-- Open parametric unit square `Ω̂ = (0, 1)²`. -/
@[expose] def paramUnitSquare : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
theorem paramUnitSquare_def : paramUnitSquare = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by rfl
@[simp, grind =] theorem mem_paramUnitSquare_iff (ζ : ℝ × ℝ) :
    ζ ∈ paramUnitSquare ↔ (0 < ζ.1 ∧ ζ.1 < 1) ∧ (0 < ζ.2 ∧ ζ.2 < 1) := by rfl

/-- Physical unit disk with a crack along `[0, 1) × {0}`. -/
@[expose] def diskWithCrack : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x | ‖x‖ < 1 ∧ ¬ (0 ≤ x 0 ∧ x 1 = 0) }
theorem diskWithCrack_def :
    diskWithCrack = { x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 1 ∧ ¬ (0 ≤ x 0 ∧ x 1 = 0) } := by rfl
@[simp, grind =] theorem mem_diskWithCrack_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ diskWithCrack ↔ ‖x‖ < 1 ∧ ¬ (0 ≤ x 0 ∧ x 1 = 0) := by rfl

/-- Exact set equality identifying `diskWithCrack` with `sectorDomain (2 * Real.pi)`. -/
theorem diskWithCrack_eq_sectorDomain_two_pi :
    diskWithCrack = (sectorDomain (2 * Real.pi) : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; simp only [mem_diskWithCrack_iff, SetLike.mem_coe, mem_sectorDomain_iff,
    mem_sectorSlitPlane_iff]
  refine ⟨fun ⟨hn, hc⟩ ↦ ?_, fun ⟨hs, hn, _⟩ ↦ ⟨hn, fun ⟨hx0, hx1⟩ ↦ ?_⟩⟩
  · have hs : x 0 < 0 ∨ x 1 ≠ 0 := by rw [not_and_or, not_le] at hc; exact hc
    exact ⟨hs, hn, (sectorAngle_mem_Ioo_of_mem_sectorSlitPlane (mem_sectorSlitPlane_iff.mpr hs)).2⟩
  · rcases hs with hlt | hne; exacts [by linarith, hne hx1]

/-- Strict positivity of `quarterCos` on `[0, 1)`. -/
theorem quarterCos_pos_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : 0 < quarterCos t := by
  rw [quarterCos_apply]; refine div_pos ?_ (quarterDenom_pos t)
  linarith [sq_pos_of_pos (sub_pos.mpr ht.2),
    mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2) ht.1) (sub_nonneg.mpr ht.2.le)]

/-- Nonnegativity of `quarterCos` on `[0, 1]`. -/
theorem quarterCos_nonneg_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ quarterCos t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [quarterCos_apply]
  · exact (quarterCos_pos_of_mem_Ico ⟨ht.1, hlt⟩).le

/-- Strict positivity of `quarterSin` on `(0, 1]`. -/
theorem quarterSin_pos_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 < quarterSin t := by
  rw [quarterSin_eq_quarterCos_one_sub]
  exact quarterCos_pos_of_mem_Ico ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩

/-- Nonnegativity of `quarterSin` on `[0, 1]`. -/
theorem quarterSin_nonneg_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ quarterSin t := by
  rw [quarterSin_eq_quarterCos_one_sub]
  exact quarterCos_nonneg_of_mem_Icc ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩

/-- Strict upper bound `quarterCos t < 1` on `(0, 1]`. -/
theorem quarterCos_lt_one_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : quarterCos t < 1 := by
  nlinarith [quarterCos_sq_add_quarterSin_sq t, sq_pos_of_pos (quarterSin_pos_of_mem_Ioc ht),
    quarterCos_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩]

/-- Parameterized quarter evaluation of `(g1, g2)` at `((q : ℝ) + t) / 4` for `t ∈ [0, 1]`. -/
theorem g_quarter_param (q : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g1 (((q : ℝ) + t) / 4) = (match q with
      | 0 => quarterCos t | 1 => -quarterSin t | 2 => -quarterCos t | 3 => quarterSin t) ∧
    g2 (((q : ℝ) + t) / 4) = (match q with
      | 0 => quarterSin t | 1 => quarterCos t | 2 => -quarterSin t | 3 => -quarterCos t) := by
  have hq : ((q : ℝ) + t) / 4 ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := g1_quarter q hq; have h2 := g2_quarter q hq
  rw [show 4 * (((q : ℝ) + t) / 4) - (q : ℝ) = t by ring] at h1 h2
  fin_cases q <;> exact ⟨h1, h2⟩

/-- Characterization of when `diskParam ζ` lies in `diskWithCrack` for `ζ ∈ [0, 1]²`. -/
theorem diskParam_mem_diskWithCrack_iff {ζ : ℝ × ℝ}
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    diskParam ζ ∈ diskWithCrack ↔ ζ ∈ paramUnitSquare := by
  rw [mem_diskWithCrack_iff, mem_paramUnitSquare_iff, norm_diskParam_eq hζ.1 hζ.2,
    diskParam_eq_radial_mul_g hζ]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨hlt1, hcrack⟩ ↦ ?_, fun ⟨⟨hpos1, hlt1⟩, ⟨hpos2, hlt2⟩⟩ ↦ ⟨hlt1, fun ⟨hx0, hx1⟩ ↦ ?_⟩⟩
  · have hpos1 : 0 < ζ.1 := lt_of_le_of_ne hζ.1.1 fun h0 ↦ hcrack (by simp [← h0])
    have hne0 : ζ.2 ≠ 0 := fun h0 ↦ hcrack (by
      have h := g_quarter_param 0 (t := 0) ⟨le_rfl, zero_le_one⟩
      rw [show ((0 : Fin 4) + (0 : ℝ)) / 4 = 0 by simp] at h; rw [h0, h.1, h.2]
      norm_num [quarterCos_apply, quarterSin_apply]; positivity)
    have hne1 : ζ.2 ≠ 1 := fun h1 ↦ hcrack (by
      have h := g_quarter_param 3 (t := 1) ⟨zero_le_one, le_rfl⟩
      rw [show (((3 : Fin 4) : ℝ) + 1) / 4 = 1 by norm_num] at h; rw [h1, h.1, h.2]
      norm_num [quarterCos_apply, quarterSin_apply]; positivity)
    exact ⟨⟨hpos1, hlt1⟩, ⟨lt_of_le_of_ne hζ.2.1 hne0.symm, lt_of_le_of_ne hζ.2.2 hne1⟩⟩
  · have hg2 : g2 ζ.2 = 0 := (mul_eq_zero.mp hx1).resolve_left hpos1.ne'
    have hg1 : 0 ≤ g1 ζ.2 := nonneg_of_mul_nonneg_right hx0 hpos1
    obtain ⟨q, hq⟩ := quarter_of_mem_Icc hζ.2
    rw [g1_quarter q hq] at hg1; rw [g2_quarter q hq] at hg2
    fin_cases q <;> dsimp only at hg1 hg2
    · have hg2' : quarterSin (4 * ζ.2) = 0 := by simpa using hg2
      exact absurd hg2' (quarterSin_pos_of_mem_Ioc ⟨by linarith, by linarith [hq.2]⟩).ne'
    · rcases eq_or_lt_of_le (show 4 * ζ.2 - 1 ≤ 1 by linarith [hq.2]) with htop | hltp
      · simp only [Nat.cast_one] at hg1; norm_num [htop, quarterSin_apply] at hg1
      · have hg2' : quarterCos (4 * ζ.2 - 1) = 0 := by simpa using hg2
        exact absurd hg2' (quarterCos_pos_of_mem_Ico ⟨by linarith [hq.1], hltp⟩).ne'
    · rcases eq_or_lt_of_le (show 0 ≤ 4 * ζ.2 - 2 by linarith [hq.1]) with hbot | hgtp
      · simp only [Nat.cast_ofNat] at hg1; norm_num [← hbot, quarterCos_apply] at hg1
      · simp only [Nat.cast_ofNat] at hg2
        linarith [quarterSin_pos_of_mem_Ioc (t := 4 * ζ.2 - 2) ⟨hgtp, by linarith [hq.2]⟩]
    · simp only [Nat.cast_ofNat] at hg2
      linarith [quarterCos_pos_of_mem_Ico (t := 4 * ζ.2 - 3) ⟨by linarith [hq.1], by linarith⟩]

/-- Strict monotonicity of `quarterSin t / quarterCos t` on `[0, 1)`. -/
theorem strictMonoOn_quarterSin_div_quarterCos :
    StrictMonoOn (fun t ↦ quarterSin t / quarterCos t) (Set.Ico (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [div_lt_div_iff₀ (quarterCos_pos_of_mem_Ico ht₁) (quarterCos_pos_of_mem_Ico ht₂),
    quarterSin_apply, quarterCos_apply, quarterSin_apply, quarterCos_apply]
  have hd1 := quarterDenom_pos t₁; have hd2 := quarterDenom_pos t₂
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hd1 hd2) (mul_pos hd2 hd1)]
  have hdiff :
      (Real.sqrt 2 * t₂ * (1 - t₂) + t₂ ^ 2) * ((1 - t₁) ^ 2 + Real.sqrt 2 * t₁ * (1 - t₁)) -
        (Real.sqrt 2 * t₁ * (1 - t₁) + t₁ ^ 2) * ((1 - t₂) ^ 2 + Real.sqrt 2 * t₂ * (1 - t₂)) =
      (t₂ - t₁) * (Real.sqrt 2 * (1 - t₁) * (1 - t₂) +
        ((1 - t₁) * t₂ + t₁ * (1 - t₂)) + Real.sqrt 2 * t₁ * t₂) := by ring
  have hs1 : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hfac : 1 ≤ Real.sqrt 2 * (1 - t₁) * (1 - t₂) + ((1 - t₁) * t₂ + t₁ * (1 - t₂)) +
      Real.sqrt 2 * t₁ * t₂ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₁.2.le) (sub_nonneg.mpr ht₂.2.le),
      mul_nonneg ht₁.1 ht₂.1]
  have hpos := mul_pos (sub_pos.mpr hlt) (by linarith : (0 : ℝ) < Real.sqrt 2 * (1 - t₁) *
    (1 - t₂) + ((1 - t₁) * t₂ + t₁ * (1 - t₂)) + Real.sqrt 2 * t₁ * t₂)
  rw [← hdiff] at hpos; nlinarith [mul_pos hd1 hd2]

/-- Strict antitonicity of `quarterCos` on `[0, 1]`. -/
theorem strictAntitoneOn_quarterCos : StrictAntiOn quarterCos (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rcases eq_or_lt_of_le ht₂.2 with rfl | ht2lt
  · rw [show quarterCos 1 = 0 by simp [quarterCos_apply]]
    exact quarterCos_pos_of_mem_Ico ⟨ht₁.1, hlt⟩
  · have htan := strictMonoOn_quarterSin_div_quarterCos ⟨ht₁.1, hlt.trans ht2lt⟩ ⟨ht₂.1, ht2lt⟩ hlt
    have hc1 := quarterCos_pos_of_mem_Ico ⟨ht₁.1, hlt.trans ht2lt⟩
    have hc2 := quarterCos_pos_of_mem_Ico ⟨ht₂.1, ht2lt⟩
    by_contra hle; push Not at hle
    have hs1 := quarterSin_nonneg_of_mem_Icc ht₁; have hs2 := quarterSin_nonneg_of_mem_Icc ht₂
    have hs2_le_s1 : quarterSin t₂ ≤ quarterSin t₁ := by
      nlinarith [quarterCos_sq_add_quarterSin_sq t₁, quarterCos_sq_add_quarterSin_sq t₂]
    linarith [div_le_div₀ hs1 hs2_le_s1 hc1 hle]

/-- Strict monotonicity of `quarterSin` on `[0, 1]`. -/
theorem strictMonoOn_quarterSin : StrictMonoOn quarterSin (Set.Icc (0 : ℝ) 1) :=
  fun _ ht₁ _ ht₂ hlt ↦ by
    rw [quarterSin_eq_quarterCos_one_sub, quarterSin_eq_quarterCos_one_sub]
    exact strictAntitoneOn_quarterCos ⟨sub_nonneg.mpr ht₂.2, by linarith [ht₂.1]⟩
      ⟨sub_nonneg.mpr ht₁.2, by linarith [ht₁.1]⟩ (by linarith)

/-- Explicit rational-linear-fractional inverse of `(quarterCos, quarterSin)` on the first
quadrant of the unit circle. -/
noncomputable def quarterInv (x y : ℝ) : ℝ := Real.sqrt 2 * y / (x + (Real.sqrt 2 - 1) * y + 1)
theorem quarterInv_def :
    quarterInv = fun x y ↦ Real.sqrt 2 * y / (x + (Real.sqrt 2 - 1) * y + 1) := by rfl
@[simp, grind =] theorem quarterInv_apply (x y : ℝ) :
    quarterInv x y = Real.sqrt 2 * y / (x + (Real.sqrt 2 - 1) * y + 1) := by rfl

private lemma quarterInv_denom_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x + (Real.sqrt 2 - 1) * y + 1 := by
  have hs : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith [mul_nonneg (sub_nonneg.mpr hs) hy]

/-- Half-open range containment `quarterInv x y ∈ [0, 1)` when `x > 0`, `0 ≤ y ≤ 1`. -/
theorem quarterInv_mem_Ico {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    quarterInv x y ∈ Set.Ico (0 : ℝ) 1 := by
  have hd := quarterInv_denom_pos hx.le hy; rw [quarterInv_apply, Set.mem_Ico]
  exact ⟨div_nonneg (mul_nonneg (by positivity) hy) hd.le, (div_lt_one hd).mpr (by linarith)⟩

/-- Open-interval containment `quarterInv x y ∈ (0, 1)` when `x > 0` and `0 < y ≤ 1`. -/
theorem quarterInv_mem_Ioo {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy1 : y ≤ 1) :
    quarterInv x y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos (mul_pos (by positivity) hy) (quarterInv_denom_pos hx.le hy.le),
    (quarterInv_mem_Ico hx hy.le hy1).2⟩

/-- Left inverse identity `quarterInv (quarterCos t) (quarterSin t) = t` on `[0, 1]`. -/
theorem quarterInv_quarterCos_quarterSin {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quarterInv (quarterCos t) (quarterSin t) = t := by
  have hd := (quarterDenom_pos t).ne'; have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq]
  have hden_pos : 0 < 2 + (Real.sqrt 2 - 2) * t := by
    nlinarith [ht.1, ht.2, show (0 : ℝ) < Real.sqrt 2 by positivity]
  have h1 : quarterCos t + (Real.sqrt 2 - 1) * quarterSin t + 1 =
      (2 + (Real.sqrt 2 - 2) * t) / (1 - (2 - Real.sqrt 2) * t * (1 - t)) := by
    rw [quarterCos_apply, quarterSin_apply, mul_div_assoc', ← add_div, div_add' _ _ _ hd,
      div_eq_div_iff hd hd]; ring_nf; simp [hsq, hsq3]; ring
  rw [quarterInv_apply, h1, quarterSin_apply, mul_div_assoc', div_div_div_cancel_right₀ hd,
    div_eq_iff hden_pos.ne']; ring_nf; simp [hsq]; ring

private lemma quarterCos_sin_quarterInv_aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ^ 2 + y ^ 2 = 1) :
    quarterCos (quarterInv x y) = x ∧ quarterSin (quarterInv x y) = y := by
  set D : ℝ := x + (Real.sqrt 2 - 1) * y + 1
  set N : ℝ := Real.sqrt 2 * y
  have hD : 0 < D := quarterInv_denom_pos hx hy
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1t : 1 - quarterInv x y = (x - y + 1) / D := by
    rw [quarterInv_apply]; change 1 - N / D = (x - y + 1) / D
    field_simp [hD.ne']; simp [D, N]; ring
  have hw_id : (x - y + 1) ^ 2 + Real.sqrt 2 * N * (x - y + 1) + N ^ 2 = 2 * (1 + x) := by
    change (x - y + 1) ^ 2 + Real.sqrt 2 * (Real.sqrt 2 * y) * (x - y + 1) +
      (Real.sqrt 2 * y) ^ 2 = 2 * (1 + x); nlinarith [hsq, hxy]
  have hN2 : N ^ 2 = 2 * y ^ 2 := by change (Real.sqrt 2 * y) ^ 2 = 2 * y ^ 2; nlinarith [hsq]
  have hc_id : (x - y + 1) ^ 2 + Real.sqrt 2 * N * (x - y + 1) = 2 * x * (1 + x) := by
    nlinarith [hw_id, hN2, hxy]
  have hs_id : Real.sqrt 2 * N * (x - y + 1) + N ^ 2 = 2 * y * (1 + x) := by
    change Real.sqrt 2 * (Real.sqrt 2 * y) * (x - y + 1) + N ^ 2 = 2 * y * (1 + x)
    nlinarith [hsq, hN2]
  have hden_eq : 1 - (2 - Real.sqrt 2) * quarterInv x y * (1 - quarterInv x y) =
      2 * (1 + x) / D ^ 2 := by
    rw [quarterDenom_eq, h1t, quarterInv_apply]
    change ((x - y + 1) / D) ^ 2 + Real.sqrt 2 * (N / D) * ((x - y + 1) / D) + (N / D) ^ 2 =
      2 * (1 + x) / D ^ 2
    field_simp [hD.ne']; linarith [hw_id]
  have hx1 : 1 + x ≠ 0 := by linarith
  constructor
  · rw [quarterCos_apply, hden_eq, h1t, quarterInv_apply]
    change (((x - y + 1) / D) ^ 2 + Real.sqrt 2 * (N / D) * ((x - y + 1) / D)) /
      (2 * (1 + x) / D ^ 2) = x
    field_simp [hD.ne', hx1]; linarith [hc_id]
  · rw [quarterSin_apply, hden_eq, h1t, quarterInv_apply]
    change (Real.sqrt 2 * (N / D) * ((x - y + 1) / D) + (N / D) ^ 2) /
      (2 * (1 + x) / D ^ 2) = y
    field_simp [hD.ne', hx1]; linarith [hs_id]

/-- Right inverse identity for `quarterCos ∘ quarterInv` on the first-quadrant unit circle. -/
theorem quarterCos_quarterInv {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ^ 2 + y ^ 2 = 1) :
    quarterCos (quarterInv x y) = x := (quarterCos_sin_quarterInv_aux hx hy hxy).1

/-- Right inverse identity for `quarterSin ∘ quarterInv` on the first-quadrant unit circle. -/
theorem quarterSin_quarterInv {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ^ 2 + y ^ 2 = 1) :
    quarterSin (quarterInv x y) = y := (quarterCos_sin_quarterInv_aux hx hy hxy).2

/-- Explicit inverse of `diskParam` on `diskWithCrack`, via quadrant rotation and `quarterInv`. -/
noncomputable def diskParamInv (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  let r := ‖x‖; let u := x 0 / r; let v := x 1 / r
  (r, if 0 < v then (if 0 < u then quarterInv u v / 4 else (1 + quarterInv v (-u)) / 4)
      else (if u < 0 then (2 + quarterInv (-u) (-v)) / 4 else (3 + quarterInv (-v) u) / 4))
theorem diskParamInv_def : diskParamInv = fun x : EuclideanSpace ℝ (Fin 2) ↦
    let r := ‖x‖; let u := x 0 / r; let v := x 1 / r
    (r, if 0 < v then (if 0 < u then quarterInv u v / 4 else (1 + quarterInv v (-u)) / 4)
        else (if u < 0 then (2 + quarterInv (-u) (-v)) / 4
              else (3 + quarterInv (-v) u) / 4)) := by rfl
@[simp, grind =] theorem diskParamInv_apply (x : EuclideanSpace ℝ (Fin 2)) : diskParamInv x =
    let r := ‖x‖; let u := x 0 / r; let v := x 1 / r
    (r, if 0 < v then (if 0 < u then quarterInv u v / 4 else (1 + quarterInv v (-u)) / 4)
        else (if u < 0 then (2 + quarterInv (-u) (-v)) / 4
              else (3 + quarterInv (-v) u) / 4)) := by rfl

private lemma unit_coords_of_mem_diskWithCrack {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskWithCrack) :
    0 < ‖x‖ ∧ (x 0 / ‖x‖) ^ 2 + (x 1 / ‖x‖) ^ 2 = 1 ∧
      |x 0 / ‖x‖| ≤ 1 ∧ |x 1 / ‖x‖| ≤ 1 ∧ ¬ (0 ≤ x 0 / ‖x‖ ∧ x 1 / ‖x‖ = 0) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hx.2 (by simp [h0])
  have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
  have h1 : (x 0 / ‖x‖) ^ 2 + (x 1 / ‖x‖) ^ 2 = 1 := by field_simp [hr.ne']; exact hsq
  refine ⟨hr, h1, abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    fun ⟨hu, hv⟩ ↦ hx.2 ⟨nonneg_of_mul_nonneg_left hu (inv_pos.mpr hr),
      (div_eq_zero_iff.mp hv).resolve_right hr.ne'⟩⟩

/-- Image of `diskWithCrack` under `diskParamInv` lies inside `paramUnitSquare`. -/
theorem diskParamInv_mem_paramUnitSquare {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskWithCrack) : diskParamInv x ∈ paramUnitSquare := by
  obtain ⟨hr, _, hu_abs, hv_abs, hcrack⟩ := unit_coords_of_mem_diskWithCrack hx
  rw [diskParamInv_apply, mem_paramUnitSquare_iff]; refine ⟨⟨hr, hx.1⟩, ?_⟩
  set u := x 0 / ‖x‖; set v := x 1 / ‖x‖; dsimp only; split_ifs with hv hu1 hu2
  · have hq := quarterInv_mem_Ioo hu1 hv (abs_le.mp hv_abs).2
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · have hq := quarterInv_mem_Ico hv (neg_nonneg.mpr (not_lt.mp hu1))
      (neg_le.mpr (abs_le.mp hu_abs).1)
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · have hq := quarterInv_mem_Ico (neg_pos.mpr hu2) (neg_nonneg.mpr (not_lt.mp hv))
      (neg_le.mpr (abs_le.mp hv_abs).1)
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · have hv_neg : v < 0 := lt_of_le_of_ne (not_lt.mp hv) fun hv0 ↦ hcrack ⟨not_lt.mp hu2, hv0⟩
    have hq := quarterInv_mem_Ico (neg_pos.mpr hv_neg) (not_lt.mp hu2) (abs_le.mp hu_abs).2
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

private lemma g_quarter_quarterInv (q : Fin 4) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a ^ 2 + b ^ 2 = 1) :
    g1 (((q : ℝ) + quarterInv a b) / 4) = (match q with
      | 0 => a | 1 => -b | 2 => -a | 3 => b) ∧
    g2 (((q : ℝ) + quarterInv a b) / 4) = (match q with
      | 0 => b | 1 => a | 2 => -b | 3 => -a) := by
  have hq := quarterInv_mem_Ico ha hb hb1; have h := g_quarter_param q ⟨hq.1, hq.2.le⟩
  rwa [quarterCos_quarterInv ha.le hb hab, quarterSin_quarterInv ha.le hb hab] at h

/-- Right inverse `diskParam (diskParamInv x) = x` on `diskWithCrack`. -/
theorem diskParam_diskParamInv {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskWithCrack) :
    diskParam (diskParamInv x) = x := by
  have hmem := diskParamInv_mem_paramUnitSquare hx
  rw [diskParam_eq_radial_mul_g ⟨Set.Ioo_subset_Icc_self hmem.1, Set.Ioo_subset_Icc_self hmem.2⟩]
  obtain ⟨hr, huv, hu_abs, hv_abs, hcrack⟩ := unit_coords_of_mem_diskWithCrack hx
  set u := x 0 / ‖x‖; set v := x 1 / ‖x‖
  have hu_le := abs_le.mp hu_abs; have hv_le := abs_le.mp hv_abs
  have hgoal : g1 (diskParamInv x).2 = u ∧ g2 (diskParamInv x).2 = v := by
    rw [diskParamInv_apply]; dsimp only; split_ifs with hv hu1 hu2
    · simpa using g_quarter_quarterInv 0 hu1 hv.le hv_le.2 huv
    · simpa using g_quarter_quarterInv 1 hv (neg_nonneg.mpr (not_lt.mp hu1))
        (neg_le.mpr hu_le.1) (by linarith)
    · simpa using g_quarter_quarterInv 2 (neg_pos.mpr hu2) (neg_nonneg.mpr (not_lt.mp hv))
        (neg_le.mpr hv_le.1) (by linarith)
    · have hv_neg : v < 0 := lt_of_le_of_ne (not_lt.mp hv) fun hv0 ↦ hcrack ⟨not_lt.mp hu2, hv0⟩
      simpa using g_quarter_quarterInv 3 (neg_pos.mpr hv_neg) (not_lt.mp hu2) hu_le.2 (by linarith)
  rw [hgoal.1, hgoal.2, show (diskParamInv x).1 = ‖x‖ by simp [diskParamInv_apply]]
  ext k; fin_cases k <;> simp [u, v, mul_div_cancel₀ _ hr.ne']

/-- Left inverse `diskParamInv (diskParam ζ) = ζ` on `paramUnitSquare`. -/
theorem diskParamInv_diskParam {ζ : ℝ × ℝ} (hζ : ζ ∈ paramUnitSquare) :
    diskParamInv (diskParam ζ) = ζ := by
  have hIcc1 := Set.Ioo_subset_Icc_self hζ.1; have hIcc2 := Set.Ioo_subset_Icc_self hζ.2
  have hr : ‖diskParam ζ‖ = ζ.1 := norm_diskParam_eq hIcc1 hIcc2
  have hpar := diskParam_eq_radial_mul_g ⟨hIcc1, hIcc2⟩
  have hu : (diskParam ζ) 0 / ‖diskParam ζ‖ = g1 ζ.2 := by
    rw [hr, hpar]; simp [mul_div_cancel_left₀ _ hζ.1.1.ne']
  have hv : (diskParam ζ) 1 / ‖diskParam ζ‖ = g2 ζ.2 := by
    rw [hr, hpar]; simp [mul_div_cancel_left₀ _ hζ.1.1.ne']
  rw [diskParamInv_apply]; dsimp only; rw [hu, hv, hr]; ext; · rfl
  dsimp only; rcases lt_or_ge ζ.2 (1 / 4) with h1 | h1
  · have ht : 4 * ζ.2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hζ.2.1], by linarith⟩
    have hgp := g_quarter_param 0 ⟨ht.1, ht.2.le⟩
    rw [show ((0 : Fin 4) + 4 * ζ.2) / 4 = ζ.2 by simp] at hgp
    have hcp := quarterCos_pos_of_mem_Ico ht
    have hsp := quarterSin_pos_of_mem_Ioc ⟨by linarith [hζ.2.1], ht.2.le⟩
    rw [hgp.1, hgp.2]; dsimp only
    rw [ite_eq_left_iff.mpr (absurd hsp), ite_eq_left_iff.mpr (absurd hcp),
      quarterInv_quarterCos_quarterSin ⟨ht.1, ht.2.le⟩]; ring
  · rcases lt_or_ge ζ.2 (1 / 2) with h2 | h2
    · have ht : 4 * ζ.2 - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hgp := g_quarter_param 1 ⟨ht.1, ht.2.le⟩
      rw [show ((1 : Fin 4) + (4 * ζ.2 - 1)) / 4 = ζ.2 by simp] at hgp
      have hcp := quarterCos_pos_of_mem_Ico ht
      have hsn := quarterSin_nonneg_of_mem_Icc ⟨ht.1, ht.2.le⟩
      rw [hgp.1, hgp.2]; dsimp only
      rw [ite_eq_left_iff.mpr (absurd hcp),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (neg_nonpos.mpr hsn))), neg_neg,
        quarterInv_quarterCos_quarterSin ⟨ht.1, ht.2.le⟩]; ring
    · rcases lt_or_ge ζ.2 (3 / 4) with h3 | h3
      · have ht : 4 * ζ.2 - 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hgp := g_quarter_param 2 ⟨ht.1, ht.2.le⟩
        rw [show ((2 : Fin 4) + (4 * ζ.2 - 2)) / 4 = ζ.2 by simp] at hgp
        have hcp := quarterCos_pos_of_mem_Ico ht
        have hsn := quarterSin_nonneg_of_mem_Icc ⟨ht.1, ht.2.le⟩
        rw [hgp.1, hgp.2]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (neg_nonpos.mpr hsn))),
          ite_eq_left_iff.mpr (absurd (neg_lt_zero.mpr hcp)),
          neg_neg, neg_neg, quarterInv_quarterCos_quarterSin ⟨ht.1, ht.2.le⟩]; ring
      · have ht : 4 * ζ.2 - 3 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hζ.2.2]⟩
        have hgp := g_quarter_param 3 ⟨ht.1, ht.2.le⟩
        rw [show ((3 : Fin 4) + (4 * ζ.2 - 3)) / 4 = ζ.2 by simp] at hgp
        have hcp := quarterCos_pos_of_mem_Ico ht
        have hsn := quarterSin_nonneg_of_mem_Icc ⟨ht.1, ht.2.le⟩
        rw [hgp.1, hgp.2]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (neg_lt_zero.mpr hcp).le)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hsn)),
          neg_neg, quarterInv_quarterCos_quarterSin ⟨ht.1, ht.2.le⟩]; ring

/-- Injectivity of `diskParam` on `paramUnitSquare`. -/
theorem injOn_diskParam_paramUnitSquare : Set.InjOn diskParam paramUnitSquare :=
  fun _ h₁ _ h₂ heq ↦ (diskParamInv_diskParam h₁).symm.trans (heq ▸ diskParamInv_diskParam h₂)

/-- Surjectivity of `diskParam` from `paramUnitSquare` onto `diskWithCrack`. -/
theorem surjOn_diskParam_paramUnitSquare : Set.SurjOn diskParam paramUnitSquare diskWithCrack :=
  fun x hx ↦ ⟨diskParamInv x, diskParamInv_mem_paramUnitSquare hx, diskParam_diskParamInv hx⟩

/-- Explicit equivalence `F : paramUnitSquare ≃ diskWithCrack` with inverse `diskParamInv`. -/
noncomputable def diskParamEquiv : paramUnitSquare ≃ diskWithCrack where
  toFun ζ := ⟨diskParam ζ.1, (diskParam_mem_diskWithCrack_iff
    ⟨Set.Ioo_subset_Icc_self ζ.2.1, Set.Ioo_subset_Icc_self ζ.2.2⟩).mpr ζ.2⟩
  invFun x := ⟨diskParamInv x.1, diskParamInv_mem_paramUnitSquare x.2⟩
  left_inv ζ := Subtype.ext (diskParamInv_diskParam ζ.2)
  right_inv x := Subtype.ext (diskParam_diskParamInv x.2)
theorem diskParamEquiv_def : diskParamEquiv =
    { toFun := fun ζ ↦ ⟨diskParam ζ.1, (diskParam_mem_diskWithCrack_iff
        ⟨Set.Ioo_subset_Icc_self ζ.2.1, Set.Ioo_subset_Icc_self ζ.2.2⟩).mpr ζ.2⟩
      invFun := fun x ↦ ⟨diskParamInv x.1, diskParamInv_mem_paramUnitSquare x.2⟩
      left_inv := fun ζ ↦ Subtype.ext (diskParamInv_diskParam ζ.2)
      right_inv := fun x ↦ Subtype.ext (diskParam_diskParamInv x.2) } := by rfl
@[simp, grind =] theorem diskParamEquiv_apply (ζ : paramUnitSquare) :
    (diskParamEquiv ζ : EuclideanSpace ℝ (Fin 2)) = diskParam ζ.1 := by rfl
@[simp, grind =] theorem diskParamEquiv_symm_apply (x : diskWithCrack) :
    (diskParamEquiv.symm x : ℝ × ℝ) = diskParamInv x.1 := by rfl

/-- Pointwise NURBS representation of `diskParamEquiv`. -/
theorem diskParamEquiv_coe_eq_nurbsPoint (ζ : paramUnitSquare) :
    (diskParamEquiv ζ : EuclideanSpace ℝ (Fin 2)) =
      NURBS.point diskWeights (fun i ↦ diskBSplineBasis i ζ.1) diskControlPoints := by
  rw [diskParamEquiv_apply, diskParam_apply]

/-! ### 3. Coarse Parametric and Physical Bézier Meshes -/

/-- Coarse parametric Bézier element `Q_{(1, j₂)} = (0, 1) × (j₂ / 4, (j₂ + 1) / 4)`
(`0 ≤ j₂ < 4`). -/
noncomputable def coarseParamMesh (j₂ : Fin 4) : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo ((j₂ : ℝ) / 4) (((j₂ : ℝ) + 1) / 4)
theorem coarseParamMesh_def (j₂ : Fin 4) :
    coarseParamMesh j₂ = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo ((j₂ : ℝ) / 4) (((j₂ : ℝ) + 1) / 4) := by rfl
@[simp, grind =] theorem mem_coarseParamMesh_iff (j₂ : Fin 4) (ζ : ℝ × ℝ) :
    ζ ∈ coarseParamMesh j₂ ↔
      (0 < ζ.1 ∧ ζ.1 < 1) ∧ ((j₂ : ℝ) / 4 < ζ.2 ∧ ζ.2 < ((j₂ : ℝ) + 1) / 4) := by rfl

/-- Inclusion of every coarse parametric Bézier element into `paramUnitSquare`. -/
theorem coarseParamMesh_subset_paramUnitSquare (j₂ : Fin 4) :
    coarseParamMesh j₂ ⊆ paramUnitSquare := fun ζ hζ ↦ by
  rw [mem_coarseParamMesh_iff] at hζ; rw [mem_paramUnitSquare_iff]
  have hj1 : ((j₂ : ℝ) + 1) / 4 ≤ 1 := by
    have : (j₂ : ℝ) + 1 ≤ 4 := by exact_mod_cast j₂.2
    linarith
  exact ⟨hζ.1, ⟨(by positivity : (0 : ℝ) ≤ (j₂ : ℝ) / 4).trans_lt hζ.2.1, hζ.2.2.trans_le hj1⟩⟩

/-- Coarse physical Bézier element `K_{(1, j₂)}` in polar coordinates (`0 ≤ j₂ < 4`). -/
noncomputable def coarsePhysMesh (j₂ : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x | ∃ r ∈ Set.Ioo (0 : ℝ) 1,
    ∃ φ ∈ Set.Ioo ((j₂ : ℝ) * Real.pi / 2) (((j₂ : ℝ) + 1) * Real.pi / 2),
    x = !₂[r * Real.cos φ, r * Real.sin φ] }
theorem coarsePhysMesh_def (j₂ : Fin 4) : coarsePhysMesh j₂ =
    { x | ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∃ φ ∈ Set.Ioo ((j₂ : ℝ) * Real.pi / 2) (((j₂ : ℝ) + 1) * Real.pi / 2),
      x = !₂[r * Real.cos φ, r * Real.sin φ] } := by rfl
@[simp, grind =] theorem mem_coarsePhysMesh_iff (j₂ : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ coarsePhysMesh j₂ ↔ ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∃ φ ∈ Set.Ioo ((j₂ : ℝ) * Real.pi / 2) (((j₂ : ℝ) + 1) * Real.pi / 2),
      x = !₂[r * Real.cos φ, r * Real.sin φ] := by rfl

/-- Quadrant rotation formulas for `cos (j₂ π / 2 + α)` and `sin (j₂ π / 2 + α)` (`j₂ : Fin 4`). -/
theorem polar_quadrant_trig (j₂ : Fin 4) (α : ℝ) :
    let φ := (j₂ : ℝ) * Real.pi / 2 + α
    Real.cos φ = (match j₂ with
      | 0 => Real.cos α | 1 => -Real.sin α | 2 => -Real.cos α | 3 => Real.sin α) ∧
    Real.sin φ = (match j₂ with
      | 0 => Real.sin α | 1 => Real.cos α | 2 => -Real.sin α | 3 => -Real.cos α) := by
  fin_cases j₂
  · simp
  · simp [Real.cos_add, Real.sin_add]
  · simp [Real.cos_add, Real.sin_add, show (2 : ℝ) * Real.pi / 2 = Real.pi by ring]
  · simp [show (3 : ℝ) * Real.pi / 2 + α = (Real.pi + Real.pi / 2) + α by ring,
      Real.cos_add, Real.sin_add]

/-- Inclusion of every coarse physical Bézier element into `diskWithCrack`. -/
theorem coarsePhysMesh_subset_diskWithCrack (j₂ : Fin 4) : coarsePhysMesh j₂ ⊆ diskWithCrack := by
  rintro x ⟨r, hr, φ, hφ, rfl⟩; rw [mem_diskWithCrack_iff]
  have hnorm : ‖!₂[r * Real.cos φ, r * Real.sin φ]‖ = r := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by
      nlinarith [Real.cos_sq_add_sin_sq φ], Real.sqrt_sq hr.1.le]
  refine ⟨by rw [hnorm]; exact hr.2, ?_⟩
  set α := φ - (j₂ : ℝ) * Real.pi / 2
  have hφ_hi : ((j₂ : ℝ) + 1) * Real.pi / 2 = (j₂ : ℝ) * Real.pi / 2 + Real.pi / 2 := by ring
  have hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by dsimp only [α]; linarith [hφ.1], by dsimp only [α]; linarith [hφ.2, hφ_hi]⟩
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hs := Real.sin_pos_of_mem_Ioo ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩
  have htrig := polar_quadrant_trig j₂ α
  rw [show (j₂ : ℝ) * Real.pi / 2 + α = φ by ring] at htrig
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [htrig.1, htrig.2]
  intro ⟨hx0, hx1⟩; fin_cases j₂ <;> dsimp only at hx0 hx1
  · linarith [(mul_eq_zero.mp hx1).resolve_left hr.1.ne']
  · linarith [(mul_eq_zero.mp hx1).resolve_left hr.1.ne']
  · linarith [mul_neg_of_pos_of_neg hr.1 (neg_lt_zero.mpr hc)]
  · linarith [(mul_eq_zero.mp hx1).resolve_left hr.1.ne']

/-- Exact identification `F '' Q_{(1, j₂)} = K_{(1, j₂)}` (`0 ≤ j₂ < 4`). -/
theorem diskParam_image_coarseParamMesh (j₂ : Fin 4) :
    diskParam '' coarseParamMesh j₂ = coarsePhysMesh j₂ := by
  have hφ_hi : ((j₂ : ℝ) + 1) * Real.pi / 2 = (j₂ : ℝ) * Real.pi / 2 + Real.pi / 2 := by ring
  have hz_hi : ((j₂ : ℝ) + 1) / 4 = (j₂ : ℝ) / 4 + 1 / 4 := by ring
  ext x; simp only [Set.mem_image, mem_coarsePhysMesh_iff]; constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have hmem := coarseParamMesh_subset_paramUnitSquare j₂ hζ; rw [mem_coarseParamMesh_iff] at hζ
    have hq : ζ.2 ∈ Set.Icc ((j₂ : ℝ) / 4) (((j₂ : ℝ) + 1) / 4) := ⟨hζ.2.1.le, hζ.2.2.le⟩
    set t := 4 * ζ.2 - (j₂ : ℝ)
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hζ.2.1], by linarith [hζ.2.2, hz_hi]⟩
    have hqc_pos := quarterCos_pos_of_mem_Ico ⟨ht.1.le, ht.2⟩
    have hqc_lt := quarterCos_lt_one_of_mem_Ioc ⟨ht.1, ht.2.le⟩
    have hqs_pos := quarterSin_pos_of_mem_Ioc ⟨ht.1, ht.2.le⟩
    set α := Real.arccos (quarterCos t)
    have hα_pos := Real.arccos_pos.mpr hqc_lt; have hα_lt := Real.arccos_lt_pi_div_two.mpr hqc_pos
    have hcos_α : Real.cos α = quarterCos t := Real.cos_arccos (by linarith) (by linarith)
    have hsin_α : Real.sin α = quarterSin t := by
      rw [Real.sin_arccos, show 1 - quarterCos t ^ 2 = quarterSin t ^ 2 by
        linarith [quarterCos_sq_add_quarterSin_sq t], Real.sqrt_sq hqs_pos.le]
    have htrig := polar_quadrant_trig j₂ α; rw [hcos_α, hsin_α] at htrig
    refine ⟨ζ.1, hζ.1, (j₂ : ℝ) * Real.pi / 2 + α, ⟨by linarith, by linarith⟩, ?_⟩
    rw [diskParam_eq_radial_mul_g ⟨Set.Ioo_subset_Icc_self hmem.1, Set.Ioo_subset_Icc_self hmem.2⟩,
      g1_quarter j₂ hq, g2_quarter j₂ hq]
    ext k; fin_cases k <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · rw [htrig.1]; fin_cases j₂ <;> rfl
    · rw [htrig.2]; fin_cases j₂ <;> rfl
  · rintro ⟨r, hr, φ, hφ, rfl⟩
    set α := φ - (j₂ : ℝ) * Real.pi / 2
    have hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
      ⟨by dsimp only [α]; linarith [hφ.1], by dsimp only [α]; linarith [hφ.2, hφ_hi]⟩
    have hc_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    have hs_pos := Real.sin_pos_of_mem_Ioo ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩
    set t := quarterInv (Real.cos α) (Real.sin α)
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := quarterInv_mem_Ioo hc_pos hs_pos (Real.sin_le_one α)
    set ζ₂ := ((j₂ : ℝ) + t) / 4
    have hcoarse : (r, ζ₂) ∈ coarseParamMesh j₂ := (mem_coarseParamMesh_iff j₂ (r, ζ₂)).mpr
      ⟨hr, ⟨by dsimp only [ζ₂]; linarith [ht.1], by dsimp only [ζ₂]; linarith [ht.2, hz_hi]⟩⟩
    have hmem := coarseParamMesh_subset_paramUnitSquare j₂ hcoarse
    have hgp := g_quarter_quarterInv j₂ hc_pos hs_pos.le (Real.sin_le_one α)
      (Real.cos_sq_add_sin_sq α)
    have htrig := polar_quadrant_trig j₂ α
    rw [show (j₂ : ℝ) * Real.pi / 2 + α = φ by ring] at htrig
    refine ⟨(r, ζ₂), hcoarse, ?_⟩
    rw [diskParam_eq_radial_mul_g ⟨Set.Ioo_subset_Icc_self hmem.1, Set.Ioo_subset_Icc_self hmem.2⟩,
      hgp.1, hgp.2, htrig.1, htrig.2]
    ext k; fin_cases k <;> rfl

end Papers.arxiv_2402_16589

end
