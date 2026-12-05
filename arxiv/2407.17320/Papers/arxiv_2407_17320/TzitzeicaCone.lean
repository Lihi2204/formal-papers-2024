module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.AffineSpheres
public import PaperLib.Optimization.Conic.ProperCone
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Translated Three-Dimensional Tzitzéica Pseudo-Cone and Radial Smoothness

Constructs the three-dimensional translated Tzitzéica pseudo-cone
$K_3 = \{x \in \mathbb{R}^3 \mid 1 < x_0,\, 1 < x_1,\, 1 < x_2,\,
(x_0 - 1)(x_1 - 1)(x_2 - 1) \ge 1\}$ over $C_3 = \mathbb{R}_{\ge 0}^3$
(`tzitzeicaTranslatedPseudoConeFinThree`) together with its boundary, spherical, and copolar
parametrizations (`tzitzeicaParam`, `tzitzeicaSphericalParam`, `tzitzeicaDualParam`) and proves
`IsCPseudoCone`, closed-form radial coincidence, and $C^2$ radial regularity via the implicit
function theorem.

## Main declarations

- `tzitzeicaTranslatedPseudoConeFinThree`, `isCPseudoCone_tzitzeicaTranslated`.
- `tzitzeicaParam`, `tzitzeicaSphericalParam`, `tzitzeicaDualParam`.
- `radialParam_tzitzeica_eq`, `contDiffAt_pseudoRadialFun_tzitzeica`,
  `tzitzeicaParam_derivatives`, `tzitzeica_normalDir_derivatives`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`,
lines 281–283).

## Formalization Notes

Provides the three-dimensional pseudo-cone carrier and $C^2$ radial setup used in
`Papers.arxiv_2407_17320.AffineSphereWitnesses` to disprove unqualified copolar preservation of
affine hyperspheres when the center $c_0 \ne 0$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Translated 3D Tzitzéica pseudo-cone and implicit-function $C^2$ regularity -/

section TzitzeicaPseudoConeSetup

private noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

@[simp] private lemma vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] private lemma vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] private lemma vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

private lemma mem_nonnegOrthant_fin3 {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ ProperCone.nonnegOrthant (Fin 3) ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  rw [ProperCone.mem_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma mem_interior_nonnegOrthant_fin3 {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  rw [ProperCone.mem_interior_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- The translated three-dimensional Tzitzéica pseudo-cone
$K_3 = \{x \in \mathbb{R}^3 \mid 1 < x_0,\, 1 < x_1,\, 1 < x_2,\,
1 \le (x_0 - 1)(x_1 - 1)(x_2 - 1)\}$ over $C_3 = \mathbb{R}_{\ge 0}^3$. -/
@[expose] def tzitzeicaTranslatedPseudoConeFinThree : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 1 < x 0 ∧ 1 < x 1 ∧ 1 < x 2 ∧ 1 ≤ (x 0 - 1) * (x 1 - 1) * (x 2 - 1)}

/-- Definitional unfolding of `tzitzeicaTranslatedPseudoConeFinThree`. -/
theorem tzitzeicaTranslatedPseudoConeFinThree_def :
    tzitzeicaTranslatedPseudoConeFinThree = {x : EuclideanSpace ℝ (Fin 3) |
      1 < x 0 ∧ 1 < x 1 ∧ 1 < x 2 ∧ 1 ≤ (x 0 - 1) * (x 1 - 1) * (x 2 - 1)} := rfl

/-- Coordinate characterization of `tzitzeicaTranslatedPseudoConeFinThree`. -/
@[simp, grind =] theorem mem_tzitzeicaTranslatedPseudoConeFinThree
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ tzitzeicaTranslatedPseudoConeFinThree ↔
      1 < x 0 ∧ 1 < x 1 ∧ 1 < x 2 ∧ 1 ≤ (x 0 - 1) * (x 1 - 1) * (x 2 - 1) := Iff.rfl

/-- `tzitzeicaTranslatedPseudoConeFinThree` is a genuine `nonnegOrthant (Fin 3)`-pseudo-cone. -/
theorem isCPseudoCone_tzitzeicaTranslated :
    IsCPseudoCone (ProperCone.nonnegOrthant (Fin 3)) tzitzeicaTranslatedPseudoConeFinThree := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := vec3 2 2 2
  have hp₀ : p₀ ∈ tzitzeicaTranslatedPseudoConeFinThree := by
    rw [mem_tzitzeicaTranslatedPseudoConeFinThree]
    change (1 : ℝ) < 2 ∧ (1 : ℝ) < 2 ∧ (1 : ℝ) < 2 ∧ (1 : ℝ) ≤ (2 - 1) * (2 - 1) * (2 - 1)
    norm_num
  have hcl_eq : tzitzeicaTranslatedPseudoConeFinThree =
      {x : EuclideanSpace ℝ (Fin 3) |
        1 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ (x 0 - 1) * (x 1 - 1) * (x 2 - 1)} := by
    ext x; rw [mem_tzitzeicaTranslatedPseudoConeFinThree]
    refine ⟨fun ⟨h0, h1, h2, hm⟩ ↦ ⟨h0.le, h1.le, h2.le, hm⟩, fun ⟨h0, h1, h2, hm⟩ ↦ ?_⟩
    exact ⟨lt_of_le_of_ne h0 fun h ↦ by rw [← h, sub_self, zero_mul, zero_mul] at hm; linarith,
      lt_of_le_of_ne h1 fun h ↦ by rw [← h, sub_self, mul_zero, zero_mul] at hm; linarith,
      lt_of_le_of_ne h2 fun h ↦ by rw [← h, sub_self, mul_zero] at hm; linarith, hm⟩
  let π₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let π₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let π₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hclosed : IsClosed tzitzeicaTranslatedPseudoConeFinThree := by
    rw [hcl_eq]
    exact (isClosed_le (continuous_const (y := (1 : ℝ))) π₀.continuous).inter <|
      (isClosed_le (continuous_const (y := (1 : ℝ))) π₁.continuous).inter <|
        (isClosed_le (continuous_const (y := (1 : ℝ))) π₂.continuous).inter
          (isClosed_le (continuous_const (y := (1 : ℝ)))
            (((π₀.continuous.sub continuous_const).mul
              (π₁.continuous.sub continuous_const)).mul (π₂.continuous.sub continuous_const)))
  have hconv : Convex ℝ tzitzeicaTranslatedPseudoConeFinThree := by
    intro x hx y hy a b ha hb hab
    rw [mem_tzitzeicaTranslatedPseudoConeFinThree] at hx hy ⊢
    have ha_b : ![a, b] 0 + ![a, b] 1 = 1 := by simp [hab]
    have hcoord : ∀ i : Fin 3, 1 < (a • x + b • y) i ∧
        (x i - 1) ^ a * (y i - 1) ^ b ≤ (a • x + b • y) i - 1 := by
      have hpos : ∀ i : Fin 3, 1 < x i → 1 < y i → 1 < (a • x + b • y) i ∧
          (x i - 1) ^ a * (y i - 1) ^ b ≤ (a • x + b • y) i - 1 := fun i hxi hyi ↦ by
        have hlin : (a • x + b • y) i - 1 = a * (x i - 1) + b * (y i - 1) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc a * x i + b * y i - 1 = a * x i + b * y i - (a + b) := by rw [hab]
            _ = a * (x i - 1) + b * (y i - 1) := by ring
        have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ ![a, b]
          ![x i - 1, y i - 1]
          (fun j _ ↦ by fin_cases j <;> simp [ha, hb])
          (by rw [Fin.sum_univ_two]; exact ha_b)
          (fun j _ ↦ by fin_cases j <;> simp <;> linarith)
        rw [Fin.prod_univ_two, Fin.sum_univ_two] at hgm
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgm
        have hpos_prod : 0 < (x i - 1) ^ a * (y i - 1) ^ b :=
          mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hxi) a)
            (Real.rpow_pos_of_pos (sub_pos.mpr hyi) b)
        exact ⟨by linarith, hlin ▸ hgm⟩
      intro i; fin_cases i
      · exact hpos 0 hx.1 hy.1
      · exact hpos 1 hx.2.1 hy.2.1
      · exact hpos 2 hx.2.2.1 hy.2.2.1
    refine ⟨(hcoord 0).1, (hcoord 1).1, (hcoord 2).1, ?_⟩
    have h0 := (hcoord 0).2; have h1 := (hcoord 1).2; have h2 := (hcoord 2).2
    have hm1 : 0 ≤ (x 0 - 1) ^ a * (y 0 - 1) ^ b :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.1).le a)
        (Real.rpow_nonneg (sub_pos.mpr hy.1).le b)
    have hm2 : 0 ≤ (x 1 - 1) ^ a * (y 1 - 1) ^ b :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2.1).le a)
        (Real.rpow_nonneg (sub_pos.mpr hy.2.1).le b)
    have hm3 : 0 ≤ (x 2 - 1) ^ a * (y 2 - 1) ^ b :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2.2.1).le a)
        (Real.rpow_nonneg (sub_pos.mpr hy.2.2.1).le b)
    have hprod_le :
        ((x 0 - 1) ^ a * (y 0 - 1) ^ b) * ((x 1 - 1) ^ a * (y 1 - 1) ^ b) *
          ((x 2 - 1) ^ a * (y 2 - 1) ^ b) ≤
          ((a • x + b • y) 0 - 1) * ((a • x + b • y) 1 - 1) * ((a • x + b • y) 2 - 1) :=
      mul_le_mul (mul_le_mul h0 h1 hm2 (le_trans hm1 h0)) h2 hm3
        (mul_nonneg (le_trans hm1 h0) (le_trans hm2 h1))
    have hpow_x : (x 0 - 1) ^ a * (x 1 - 1) ^ a * (x 2 - 1) ^ a =
        ((x 0 - 1) * (x 1 - 1) * (x 2 - 1)) ^ a := by
      rw [Real.mul_rpow (mul_nonneg (sub_pos.mpr hx.1).le (sub_pos.mpr hx.2.1).le)
          (sub_pos.mpr hx.2.2.1).le,
        Real.mul_rpow (sub_pos.mpr hx.1).le (sub_pos.mpr hx.2.1).le]
    have hpow_y : (y 0 - 1) ^ b * (y 1 - 1) ^ b * (y 2 - 1) ^ b =
        ((y 0 - 1) * (y 1 - 1) * (y 2 - 1)) ^ b := by
      rw [Real.mul_rpow (mul_nonneg (sub_pos.mpr hy.1).le (sub_pos.mpr hy.2.1).le)
          (sub_pos.mpr hy.2.2.1).le,
        Real.mul_rpow (sub_pos.mpr hy.1).le (sub_pos.mpr hy.2.1).le]
    have hrx : 1 ≤ ((x 0 - 1) * (x 1 - 1) * (x 2 - 1)) ^ a := Real.one_le_rpow hx.2.2.2 ha
    have hry : 1 ≤ ((y 0 - 1) * (y 1 - 1) * (y 2 - 1)) ^ b := Real.one_le_rpow hy.2.2.2 hb
    have h1_le : (1 : ℝ) ≤
        ((x 0 - 1) ^ a * (y 0 - 1) ^ b) * ((x 1 - 1) ^ a * (y 1 - 1) ^ b) *
          ((x 2 - 1) ^ a * (y 2 - 1) ^ b) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((x 0 - 1) * (x 1 - 1) * (x 2 - 1)) ^ a *
              ((y 0 - 1) * (y 1 - 1) * (y 2 - 1)) ^ b :=
            mul_le_mul hrx hry zero_le_one (zero_le_one.trans hrx)
        _ = ((x 0 - 1) ^ a * (y 0 - 1) ^ b) * ((x 1 - 1) ^ a * (y 1 - 1) ^ b) *
              ((x 2 - 1) ^ a * (y 2 - 1) ^ b) := by
            rw [← hpow_x, ← hpow_y]; ring
    exact h1_le.trans hprod_le
  refine isCPseudoCone_iff.mpr ⟨isPseudoCone_iff.mpr ⟨⟨p₀, hp₀⟩, hclosed, hconv,
    fun h0 ↦ by have h00 : (1 : ℝ) < 0 := h0.1; linarith,
    fun y hy r hr ↦ ?_⟩, ?_⟩
  · rw [mem_tzitzeicaTranslatedPseudoConeFinThree] at hy ⊢
    change 1 < r * y 0 ∧ 1 < r * y 1 ∧ 1 < r * y 2 ∧
      1 ≤ (r * y 0 - 1) * (r * y 1 - 1) * (r * y 2 - 1)
    have hge : ∀ a, 1 < a → a - 1 ≤ r * a - 1 := fun a ha ↦ by nlinarith
    have h0 := hge (y 0) hy.1; have h1 := hge (y 1) hy.2.1; have h2 := hge (y 2) hy.2.2.1
    refine ⟨by linarith [hy.1], by linarith [hy.2.1], by linarith [hy.2.2.1], ?_⟩
    exact hy.2.2.2.trans <| mul_le_mul
      (mul_le_mul h0 h1 (sub_pos.mpr hy.2.1).le (by linarith [hy.1]))
      h2 (sub_pos.mpr hy.2.2.1).le (mul_nonneg (by linarith [hy.1]) (by linarith [hy.2.1]))
  · ext v
    simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone, mem_nonnegOrthant_fin3,
      mem_tzitzeicaTranslatedPseudoConeFinThree]
    refine ⟨fun hv ↦ ⟨?_, ?_, ?_⟩, fun ⟨hv0, hv1, hv2⟩ x hx t ht ↦ ?_⟩
    · by_contra hneg; push Not at hneg
      have h := (hv p₀ hp₀ (-2 / v 0) (div_nonneg_of_nonpos (by norm_num) hneg.le)).1
      change 1 < 2 + (-2 / v 0) * v 0 at h; rw [div_mul_cancel₀ _ hneg.ne] at h; linarith
    · by_contra hneg; push Not at hneg
      have h := (hv p₀ hp₀ (-2 / v 1) (div_nonneg_of_nonpos (by norm_num) hneg.le)).2.1
      change 1 < 2 + (-2 / v 1) * v 1 at h; rw [div_mul_cancel₀ _ hneg.ne] at h; linarith
    · by_contra hneg; push Not at hneg
      have h := (hv p₀ hp₀ (-2 / v 2) (div_nonneg_of_nonpos (by norm_num) hneg.le)).2.2.1
      change 1 < 2 + (-2 / v 2) * v 2 at h; rw [div_mul_cancel₀ _ hneg.ne] at h; linarith
    · change 1 < x 0 + t * v 0 ∧ 1 < x 1 + t * v 1 ∧ 1 < x 2 + t * v 2 ∧
        1 ≤ (x 0 + t * v 0 - 1) * (x 1 + t * v 1 - 1) * (x 2 + t * v 2 - 1)
      have h0 : 0 ≤ t * v 0 := mul_nonneg ht hv0
      have h1 : 0 ≤ t * v 1 := mul_nonneg ht hv1
      have h2 : 0 ≤ t * v 2 := mul_nonneg ht hv2
      refine ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], ?_⟩
      exact hx.2.2.2.trans <| mul_le_mul
        (mul_le_mul (by linarith) (by linarith) (sub_pos.mpr hx.2.1).le (by linarith [hx.1]))
        (by linarith) (sub_pos.mpr hx.2.2.1).le
        (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2.1]))

/-- Coordinate boundary parametrization $X(u, v) = (1 + u, 1 + v, 1 + (u v)^{-1})$ of
`tzitzeicaTranslatedPseudoConeFinThree`. -/
@[expose] noncomputable def tzitzeicaParam (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1 + p 0, 1 + p 1, 1 + (p 0 * p 1)⁻¹]

/-- Definitional unfolding of `tzitzeicaParam`. -/
theorem tzitzeicaParam_def :
    tzitzeicaParam = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1 + p 0, 1 + p 1, 1 + (p 0 * p 1)⁻¹] := rfl

/-- Pointwise evaluation of `tzitzeicaParam`. -/
@[simp, grind =] theorem tzitzeicaParam_apply (p : EuclideanSpace ℝ (Fin 2)) :
    tzitzeicaParam p =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1 + p 0, 1 + p 1, 1 + (p 0 * p 1)⁻¹] := rfl

/-- Spherical image parametrization $U(p) = \|X(p)\|^{-1} X(p)$ associated to `tzitzeicaParam`. -/
@[expose] noncomputable def tzitzeicaSphericalParam (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖tzitzeicaParam p‖⁻¹ • tzitzeicaParam p

/-- Definitional unfolding of `tzitzeicaSphericalParam`. -/
theorem tzitzeicaSphericalParam_def :
    tzitzeicaSphericalParam = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ‖tzitzeicaParam p‖⁻¹ • tzitzeicaParam p := rfl

/-- Pointwise evaluation of `tzitzeicaSphericalParam`. -/
@[simp, grind =] theorem tzitzeicaSphericalParam_apply (p : EuclideanSpace ℝ (Fin 2)) :
    tzitzeicaSphericalParam p = ‖tzitzeicaParam p‖⁻¹ • tzitzeicaParam p := rfl

/-- Explicit copolar boundary parametrization $X^*(u, v) = (-v, -u, -u^2 v^2) /
(u^2 v^2 + 3 u v + u + v)$ of `copolar tzitzeicaTranslatedPseudoConeFinThree`. -/
@[expose] noncomputable def tzitzeicaDualParam (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  (p 0 ^ 2 * p 1 ^ 2 + 3 * p 0 * p 1 + p 0 + p 1)⁻¹ •
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-p 1, -p 0, -(p 0 ^ 2 * p 1 ^ 2)]

/-- Definitional unfolding of `tzitzeicaDualParam`. -/
theorem tzitzeicaDualParam_def :
    tzitzeicaDualParam = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (p 0 ^ 2 * p 1 ^ 2 + 3 * p 0 * p 1 + p 0 + p 1)⁻¹ •
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-p 1, -p 0, -(p 0 ^ 2 * p 1 ^ 2)] := rfl

/-- Pointwise evaluation of `tzitzeicaDualParam`. -/
@[simp, grind =] theorem tzitzeicaDualParam_apply (p : EuclideanSpace ℝ (Fin 2)) :
    tzitzeicaDualParam p =
      (p 0 ^ 2 * p 1 ^ 2 + 3 * p 0 * p 1 + p 0 + p 1)⁻¹ •
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-p 1, -p 0, -(p 0 ^ 2 * p 1 ^ 2)] := rfl

private lemma pseudoRadialFun_tzitzeica_eq {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3))))
    {r : ℝ} (hr0 : 1 < r * x 0) (hr1 : 1 < r * x 1) (hr2 : 1 < r * x 2)
    (hmul : (r * x 0 - 1) * (r * x 1 - 1) * (r * x 2 - 1) = 1) :
    pseudoRadialFun tzitzeicaTranslatedPseudoConeFinThree x = r := by
  obtain ⟨hx0, hx1, hx2⟩ := mem_interior_nonnegOrthant_fin3.mp hx
  have hr_pos : 0 < r := by nlinarith
  have hmem : r • x ∈ tzitzeicaTranslatedPseudoConeFinThree := by
    rw [mem_tzitzeicaTranslatedPseudoConeFinThree]
    exact ⟨hr0, hr1, hr2, hmul.ge⟩
  rw [pseudoRadialFun_def]
  refine IsLeast.csInf_eq ⟨⟨hr_pos, hmem⟩, fun s ⟨_, hs_mem⟩ ↦ ?_⟩
  rw [mem_tzitzeicaTranslatedPseudoConeFinThree] at hs_mem
  simp only [PiLp.smul_apply, smul_eq_mul] at hs_mem
  by_contra hlt; push Not at hlt
  have hlt0 : s * x 0 - 1 < r * x 0 - 1 := by linarith [mul_lt_mul_of_pos_right hlt hx0]
  have hlt1 : s * x 1 - 1 < r * x 1 - 1 := by linarith [mul_lt_mul_of_pos_right hlt hx1]
  have hlt2 : s * x 2 - 1 < r * x 2 - 1 := by linarith [mul_lt_mul_of_pos_right hlt hx2]
  have ha := sub_pos.mpr hs_mem.1
  have hb := sub_pos.mpr hs_mem.2.1
  have hc := sub_pos.mpr hs_mem.2.2.1
  have hprod_lt : (s * x 0 - 1) * (s * x 1 - 1) * (s * x 2 - 1) <
      (r * x 0 - 1) * (r * x 1 - 1) * (r * x 2 - 1) :=
    mul_lt_mul'' (mul_lt_mul'' hlt0 hlt1 ha.le hb.le) hlt2 (mul_pos ha hb).le hc.le
  linarith [hs_mem.2.2.2]

/-- On the open positive quadrant $p_0 > 0, p_1 > 0$, the radial boundary parametrization of
`tzitzeicaTranslatedPseudoConeFinThree` over `tzitzeicaSphericalParam` coincides with
`tzitzeicaParam`. -/
theorem radialParam_tzitzeica_eq {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    radialParam tzitzeicaTranslatedPseudoConeFinThree tzitzeicaSphericalParam p =
      tzitzeicaParam p := by
  set X := tzitzeicaParam p
  have hX_coords : X 0 = 1 + p 0 ∧ X 1 = 1 + p 1 ∧ X 2 = 1 + (p 0 * p 1)⁻¹ :=
    ⟨by simp [X, tzitzeicaParam_apply], by simp [X, tzitzeicaParam_apply],
     by simp [X, tzitzeicaParam_apply]⟩
  have hX0 : 1 < X 0 := by linarith [hX_coords.1]
  have hX1 : 1 < X 1 := by linarith [hX_coords.2.1]
  have hX2 : 1 < X 2 := by linarith [hX_coords.2.2, inv_pos.mpr (mul_pos hp0 hp1)]
  have hX_int : X ∈ interior (ProperCone.nonnegOrthant (Fin 3) :
      Set (EuclideanSpace ℝ (Fin 3))) :=
    mem_interior_nonnegOrthant_fin3.mpr ⟨by linarith, by linarith, by linarith⟩
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    simp only [PiLp.zero_apply] at this; linarith
  have hn_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX_ne
  have hU_int : tzitzeicaSphericalParam p ∈
      interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3))) :=
    smul_mem_interior_properCone (inv_pos.mpr hn_pos) hX_int
  have hm : ∀ i : Fin 3, ‖X‖ * (tzitzeicaSphericalParam p i) = X i := fun i ↦ by
    rw [tzitzeicaSphericalParam_apply, PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hρ : pseudoRadialFun tzitzeicaTranslatedPseudoConeFinThree (tzitzeicaSphericalParam p) =
      ‖X‖ := by
    refine pseudoRadialFun_tzitzeica_eq hU_int (by rw [hm 0]; exact hX0)
      (by rw [hm 1]; exact hX1) (by rw [hm 2]; exact hX2) ?_
    rw [hm 0, hm 1, hm 2, hX_coords.1, hX_coords.2.1, hX_coords.2.2]
    field_simp [hp0.ne', hp1.ne']; ring
  rw [radialParam_apply, hρ, tzitzeicaSphericalParam_apply, smul_smul,
    mul_inv_cancel₀ hn_pos.ne', one_smul]

/-- The radial function of `tzitzeicaTranslatedPseudoConeFinThree` is $C^2$ at every point of
`interior (ProperCone.nonnegOrthant (Fin 3))`. -/
theorem contDiffAt_pseudoRadialFun_tzitzeica {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3)))) :
    ContDiffAt ℝ 2 (pseudoRadialFun tzitzeicaTranslatedPseudoConeFinThree) x := by
  obtain ⟨hx0, hx1, hx2⟩ := mem_interior_nonnegOrthant_fin3.mp hx
  set r₀ := pseudoRadialFun tzitzeicaTranslatedPseudoConeFinThree x
  obtain ⟨hr₀_pos, hmem, _⟩ := exists_smul_eq_pseudoRadialFun
    isCPseudoCone_tzitzeicaTranslated.isPseudoCone
    (interior_cone_subset_radialConeDomain isCPseudoCone_tzitzeicaTranslated hx)
  rw [mem_tzitzeicaTranslatedPseudoConeFinThree] at hmem
  simp only [PiLp.smul_apply, smul_eq_mul] at hmem
  have hr₀_eq1 : (r₀ * x 0 - 1) * (r₀ * x 1 - 1) * (r₀ * x 2 - 1) = 1 := by
    by_contra hne
    have hgt : 1 < (r₀ * x 0 - 1) * (r₀ * x 1 - 1) * (r₀ * x 2 - 1) :=
      lt_of_le_of_ne hmem.2.2.2 (Ne.symm hne)
    let g : ℝ → ℝ := fun r ↦ (r * x 0 - 1) * (r * x 1 - 1) * (r * x 2 - 1)
    have hg_cont : Continuous g := by fun_prop
    have hev : ∀ᶠ r in 𝓝 r₀, 1 < r * x 0 ∧ 1 < r * x 1 ∧ 1 < r * x 2 ∧ 1 < g r :=
      (((continuous_id.mul (continuous_const (y := x 0))).continuousAt.eventually
          (lt_mem_nhds hmem.1)).and <|
        ((continuous_id.mul (continuous_const (y := x 1))).continuousAt.eventually
          (lt_mem_nhds hmem.2.1)).and <|
        ((continuous_id.mul (continuous_const (y := x 2))).continuousAt.eventually
          (lt_mem_nhds hmem.2.2.1)).and <|
        hg_cont.continuousAt.eventually (lt_mem_nhds hgt))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    let r : ℝ := max (r₀ / 2) (r₀ - ε / 2)
    have hr_pos' : 0 < r := lt_of_lt_of_le (half_pos hr₀_pos) (le_max_left _ _)
    have hr_lt : r < r₀ := max_lt (half_lt_self hr₀_pos) (by linarith)
    have hr_dist : dist r r₀ < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
      have hge : r₀ - ε / 2 ≤ r := le_max_right _ _
      linarith
    obtain ⟨hr0, hr1, hr2, hrm⟩ := hε hr_dist
    have hr_mem : r • x ∈ tzitzeicaTranslatedPseudoConeFinThree := by
      rw [mem_tzitzeicaTranslatedPseudoConeFinThree]
      exact ⟨hr0, hr1, hr2, hrm.le⟩
    have hle : r₀ ≤ r := by
      rw [show r₀ = pseudoRadialFun tzitzeicaTranslatedPseudoConeFinThree x from rfl,
        pseudoRadialFun_def]
      exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr_pos', hr_mem⟩
    linarith
  let F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ :=
    fun p ↦ (p.2 * p.1 0 - 1) * (p.2 * p.1 1 - 1) * (p.2 * p.1 2 - 1) - 1
  have hF_smooth : ContDiffAt ℝ 2 F (x, r₀) := by
    let π₀ : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
    let π₁ : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
      (EuclideanSpace.proj (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
    let π₂ : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
      (EuclideanSpace.proj (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
    let πr : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
    change ContDiffAt ℝ 2 (fun p ↦ (πr p * π₀ p - 1) * (πr p * π₁ p - 1) * (πr p * π₂ p - 1) - 1)
      (x, r₀)
    fun_prop
  let a0 := r₀ * x 0 - 1
  let a1 := r₀ * x 1 - 1
  let a2 := r₀ * x 2 - 1
  have ha0 : 0 < a0 := sub_pos.mpr hmem.1
  have ha1 : 0 < a1 := sub_pos.mpr hmem.2.1
  have ha2 : 0 < a2 := sub_pos.mpr hmem.2.2.1
  set c : ℝ := x 0 * a1 * a2 + x 1 * a0 * a2 + x 2 * a0 * a1
  have hc_pos : 0 < c := by positivity
  have hF_deriv_r : HasDerivAt (fun r ↦ F (x, r)) c r₀ := by
    have h0 : HasDerivAt (fun r ↦ r * x 0 - 1) (x 0) r₀ := by
      simpa using ((hasDerivAt_id r₀).mul_const (x 0)).sub_const 1
    have h1 : HasDerivAt (fun r ↦ r * x 1 - 1) (x 1) r₀ := by
      simpa using ((hasDerivAt_id r₀).mul_const (x 1)).sub_const 1
    have h2 : HasDerivAt (fun r ↦ r * x 2 - 1) (x 2) r₀ := by
      simpa using ((hasDerivAt_id r₀).mul_const (x 2)).sub_const 1
    convert ((h0.mul h1).mul h2).sub_const 1 using 1
    dsimp [a0, a1, a2, c]; ring
  have hF_inr : (fderiv ℝ F (x, r₀) ∘L ContinuousLinearMap.inr ℝ
      (EuclideanSpace ℝ (Fin 3)) ℝ) = c • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have hcomp := (hF_smooth.differentiableAt (by norm_num)).hasFDerivAt.comp r₀
      ((hasFDerivAt_const x r₀).prodMk (hasFDerivAt_id r₀))
    have hev1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hcomp.unique hF_deriv_r.hasFDerivAt)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at hev1
    have hlin : fderiv ℝ F (x, r₀) ((0 : EuclideanSpace ℝ (Fin 3)), t) =
        t • fderiv ℝ F (x, r₀) ((0 : EuclideanSpace ℝ (Fin 3)), 1) := by
      rw [← map_smul]; congr 1; simp
    rw [hlin, smul_eq_mul, hev1]; ring
  have hinv : (fderiv ℝ F (x, r₀) ∘L ContinuousLinearMap.inr ℝ
      (EuclideanSpace ℝ (Fin 3)) ℝ).IsInvertible := by
    rw [hF_inr]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.ext fun t ↦ by simp [inv_mul_cancel_left₀ hc_pos.ne'])
      (ContinuousLinearMap.ext fun t ↦ by simp [mul_inv_cancel_left₀ hc_pos.ne'])
  let ψ := hF_smooth.implicitFunction (by norm_num) hinv
  have hψC2 : ContDiffAt ℝ 2 ψ x := hF_smooth.contDiffAt_implicitFunction (by norm_num) hinv
  have hψ_self : ψ x = r₀ := hF_smooth.implicitFunction_apply_self (by norm_num) hinv
  have hψ_ev := hF_smooth.eventually_apply_implicitFunction (by norm_num) hinv
  have hψ_cont : ContinuousAt ψ x := hψC2.continuousAt
  have hev_cond : ∀ᶠ y in 𝓝 x,
      y ∈ interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3))) ∧
        1 < ψ y * y 0 ∧ 1 < ψ y * y 1 ∧ 1 < ψ y * y 2 := by
    let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj
    have hc0 : ContinuousAt (fun y ↦ ψ y * pr 0 y) x := hψ_cont.mul (pr 0).continuous.continuousAt
    have hc1 : ContinuousAt (fun y ↦ ψ y * pr 1 y) x := hψ_cont.mul (pr 1).continuous.continuousAt
    have hc2 : ContinuousAt (fun y ↦ ψ y * pr 2 y) x := hψ_cont.mul (pr 2).continuous.continuousAt
    have hint_ev : ∀ᶠ y in 𝓝 x,
        y ∈ interior (ProperCone.nonnegOrthant (Fin 3) : Set (EuclideanSpace ℝ (Fin 3))) :=
      isOpen_interior.mem_nhds hx
    exact hint_ev.and <|
      (hc0.eventually (lt_mem_nhds (by change 1 < ψ x * x 0; rw [hψ_self]; exact hmem.1))).and <|
        (hc1.eventually (lt_mem_nhds
          (by change 1 < ψ x * x 1; rw [hψ_self]; exact hmem.2.1))).and <|
        (hc2.eventually (lt_mem_nhds
          (by change 1 < ψ x * x 2; rw [hψ_self]; exact hmem.2.2.1)))
  refine hψC2.congr_of_eventuallyEq ?_
  filter_upwards [hψ_ev, hev_cond] with y hyF ⟨hy_int, hy0, hy1, hy2⟩
  have hFx0 : F (x, r₀) = 0 := by dsimp [F]; linarith
  have hy_eq1 : (ψ y * y 0 - 1) * (ψ y * y 1 - 1) * (ψ y * y 2 - 1) = 1 := by
    dsimp [F] at hyF; linarith [hyF.trans hFx0]
  exact pseudoRadialFun_tzitzeica_eq hy_int hy0 hy1 hy2 hy_eq1

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

/-- $C^2$ regularity and coordinate partial derivatives of `tzitzeicaParam` on the open positive
quadrant. -/
theorem tzitzeicaParam_derivatives {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    ContDiffAt ℝ 2 tzitzeicaParam p ∧
      fderiv ℝ tzitzeicaParam p e₀ =
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, -(p 0 ^ 2 * p 1)⁻¹] ∧
      fderiv ℝ tzitzeicaParam p e₁ =
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, -(p 0 * p 1 ^ 2)⁻¹] := by
  intro e₀ e₁
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let b₀ : EuclideanSpace ℝ (Fin 3) := vec3 1 0 0
  let b₁ : EuclideanSpace ℝ (Fin 3) := vec3 0 1 0
  let b₂ : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1
  have hprod_ne : p 0 * p 1 ≠ 0 := mul_ne_zero hp0.ne' hp1.ne'
  have heq : tzitzeicaParam = fun q ↦
      (1 + π₀ q) • b₀ + (1 + π₁ q) • b₁ + (1 + (π₀ q * π₁ q)⁻¹) • b₂ := by
    ext q i; fin_cases i <;> simp [tzitzeicaParam_apply, b₀, b₁, b₂, π₀, π₁]
  have hC2 : ContDiffAt ℝ 2 tzitzeicaParam p := by
    rw [heq]
    have hinv : ContDiffAt ℝ 2 (fun q ↦ (π₀ q * π₁ q)⁻¹) p :=
      (π₀.contDiff.contDiffAt.mul π₁.contDiff.contDiffAt).inv hprod_ne
    exact (((contDiffAt_const.add π₀.contDiff.contDiffAt).smul contDiffAt_const).add
      ((contDiffAt_const.add π₁.contDiff.contDiffAt).smul contDiffAt_const)).add
      ((contDiffAt_const.add hinv).smul contDiffAt_const)
  have hfd_prod : HasFDerivAt (fun q ↦ π₀ q * π₁ q) (p 1 • π₀ + p 0 • π₁) p := by
    convert π₀.hasFDerivAt.mul π₁.hasFDerivAt using 1
    ext w; simp [π₀, π₁, smul_eq_mul]; ring
  have hfd_inv0 : HasFDerivAt (fun q ↦ (π₀ q * π₁ q)⁻¹)
      (-((p 0 * p 1) ^ 2)⁻¹ • (p 1 • π₀ + p 0 • π₁)) p := by
    convert (hasDerivAt_inv hprod_ne).comp_hasFDerivAt p hfd_prod using 1
    ext w; simp [π₀, π₁]
  have hfd_inv : HasFDerivAt (fun q ↦ 1 + (π₀ q * π₁ q)⁻¹)
      (-((p 0 * p 1) ^ 2)⁻¹ • (p 1 • π₀ + p 0 • π₁)) p := by
    simpa using (hasFDerivAt_const (1 : ℝ) p).fun_add hfd_inv0
  have hfd0 : HasFDerivAt (fun q ↦ 1 + π₀ q) π₀ p := by
    simpa using (hasFDerivAt_const (1 : ℝ) p).fun_add π₀.hasFDerivAt
  have hfd1 : HasFDerivAt (fun q ↦ 1 + π₁ q) π₁ p := by
    simpa using (hasFDerivAt_const (1 : ℝ) p).fun_add π₁.hasFDerivAt
  have hfd : HasFDerivAt tzitzeicaParam
      ((π₀.smulRight b₀ + π₁.smulRight b₁) +
        (-((p 0 * p 1) ^ 2)⁻¹ • (p 1 • π₀ + p 0 • π₁)).smulRight b₂) p := by
    rw [heq]
    exact ((hfd0.smul_const b₀).fun_add (hfd1.smul_const b₁)).fun_add (hfd_inv.smul_const b₂)
  refine ⟨hC2, ?_, ?_⟩
  · rw [hfd.fderiv]; ext i; fin_cases i <;> simp [b₀, b₁, b₂, π₀, π₁, e₀]
    field_simp [hp0.ne', hp1.ne']
  · rw [hfd.fderiv]; ext i; fin_cases i <;> simp [b₀, b₁, b₂, π₀, π₁, e₁]
    field_simp [hp0.ne', hp1.ne']

/-- $C^2$ regularity and coordinate partial derivatives of the unnormalized outer-normal field
`q ↦ (-q 1, -q 0, -q 0 ^ 2 * q 1 ^ 2)` of `tzitzeicaParam`. -/
theorem tzitzeica_normalDir_derivatives {p : EuclideanSpace ℝ (Fin 2)} :
    let M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun q ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-q 1, -q 0, -(q 0 ^ 2 * q 1 ^ 2)]
    let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    ContDiffAt ℝ 2 M p ∧
      fderiv ℝ M p e₀ =
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, -1, -2 * p 0 * p 1 ^ 2] ∧
      fderiv ℝ M p e₁ =
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-1, 0, -2 * p 0 ^ 2 * p 1] := by
  intro M e₀ e₁
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let b₀ : EuclideanSpace ℝ (Fin 3) := vec3 1 0 0
  let b₁ : EuclideanSpace ℝ (Fin 3) := vec3 0 1 0
  let b₂ : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1
  have heq : M = fun q ↦
      (-π₁ q) • b₀ + (-π₀ q) • b₁ + (-(π₀ q ^ 2 * π₁ q ^ 2)) • b₂ := by
    ext q i; fin_cases i <;> simp [M, b₀, b₁, b₂, π₀, π₁]
  have hC2 : ContDiffAt ℝ 2 M p := by
    rw [heq]
    have hsq0 : ContDiffAt ℝ 2 (fun q ↦ π₀ q ^ 2) p := π₀.contDiff.contDiffAt.pow 2
    have hsq1 : ContDiffAt ℝ 2 (fun q ↦ π₁ q ^ 2) p := π₁.contDiff.contDiffAt.pow 2
    exact ((π₁.contDiff.contDiffAt.neg.smul contDiffAt_const).add
      (π₀.contDiff.contDiffAt.neg.smul contDiffAt_const)).add
      (((hsq0.mul hsq1).neg).smul contDiffAt_const)
  have hfd_sq0 : HasFDerivAt (fun q ↦ π₀ q ^ 2) ((2 * p 0) • π₀) p := by
    convert (π₀.hasFDerivAt.pow 2) using 1; ext w; simp [π₀]
  have hfd_sq1 : HasFDerivAt (fun q ↦ π₁ q ^ 2) ((2 * p 1) • π₁) p := by
    convert (π₁.hasFDerivAt.pow 2) using 1; ext w; simp [π₁]
  have hfd_p2 : HasFDerivAt (fun q ↦ -(π₀ q ^ 2 * π₁ q ^ 2))
      (-((2 * p 0 * p 1 ^ 2) • π₀ + (2 * p 0 ^ 2 * p 1) • π₁)) p := by
    convert (hfd_sq0.mul hfd_sq1).fun_neg using 1
    ext w; simp [π₀, π₁, smul_eq_mul]; ring
  have hfd : HasFDerivAt M
      (((-π₁).smulRight b₀ + (-π₀).smulRight b₁) +
        (-((2 * p 0 * p 1 ^ 2) • π₀ + (2 * p 0 ^ 2 * p 1) • π₁)).smulRight b₂) p := by
    rw [heq]
    exact (((π₁.hasFDerivAt.fun_neg).smul_const b₀).fun_add
      ((π₀.hasFDerivAt.fun_neg).smul_const b₁)).fun_add (hfd_p2.smul_const b₂)
  refine ⟨hC2, ?_, ?_⟩
  · rw [hfd.fderiv]; ext i; fin_cases i <;> simp [b₀, b₁, b₂, π₀, π₁, e₀]
  · rw [hfd.fderiv]; ext i; fin_cases i <;> simp [b₀, b₁, b₂, π₀, π₁, e₁]

end TzitzeicaPseudoConeSetup

end Papers.arxiv_2407_17320
