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

public import Papers.arxiv_2407_17320.CentroaffineForms
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Planar Non-Vacuity and Section 5 Discrepancy Witness

Constructs the non-quadratic planar $C$-pseudo-cone
`cubicHyperbolaPseudoConeFinTwo` ($K = \{(x_0, x_1) \in \mathbb{R}^2 \mid x_0 \ge 0,\, x_1 \ge 0,\,
x_0^2 x_1 \ge 1\}$) with crucial-pair parametrizations `cubicParam` and `cubicDualParam`, verifying
simultaneously all Section 5 hypotheses of Rolf Schneider, *"The copolarity of
pseudo-cones"* (`arXiv:2407.17320v1`) with nonvanishing cubic fundamental form ($G_{00} =
\overline{G}_{00} = -2$, $A_{000} = 2 = -\overline{A}_{000}$) and witnessing the missing dual
asterisk in $-\langle X_\gamma, X_{\alpha\|\beta}\rangle$ at line 391 ($-\langle X_0,
X_{0\|0}\rangle = 7 \ne 2$).

## Main declarations

- `cubicHyperbolaPseudoConeFinTwo`, `isCPseudoCone_cubicHyperbolaPseudoConeFinTwo`,
  `cubicParam`, `cubicDualParam`, `isCrucialPair_cubicParam`, `cubicParam_section5_witness`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).

## Formalization Notes

Provides the concrete planar counterexample for the missing dual asterisk in
`-⟨X_γ, X_{α||β}⟩` at line 391; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Matrix Module Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Planar non-vacuity and Section 5 discrepancy witness -/

section PlanarCubicWitness

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Planar $C$-pseudo-cone `K = {(x₀, x₁) ∈ ℝ² | 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ 1 ≤ x₀² * x₁}` with nonvanishing
centroaffine cubic fundamental form. -/
@[expose] def cubicHyperbolaPseudoConeFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 ^ 2 * x 1}

/-- Definitional unfolding of `cubicHyperbolaPseudoConeFinTwo`. -/
theorem cubicHyperbolaPseudoConeFinTwo_def :
    cubicHyperbolaPseudoConeFinTwo = {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 ^ 2 * x 1} :=
  rfl

/-- Coordinate membership characterization of `cubicHyperbolaPseudoConeFinTwo`. -/
@[simp, grind =] theorem mem_cubicHyperbolaPseudoConeFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cubicHyperbolaPseudoConeFinTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 ^ 2 * x 1 :=
  Iff.rfl

/-- `cubicHyperbolaPseudoConeFinTwo` is a `nonnegQuadrantFinTwo`-pseudo-cone in `ℝ²`. -/
theorem isCPseudoCone_cubicHyperbolaPseudoConeFinTwo :
    IsCPseudoCone nonnegQuadrantFinTwo cubicHyperbolaPseudoConeFinTwo := by
  let p : EuclideanSpace ℝ (Fin 2) := vec2 1 1
  have hp : p ∈ cubicHyperbolaPseudoConeFinTwo := by
    rw [mem_cubicHyperbolaPseudoConeFinTwo]; simp [p]
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hclosed : IsClosed cubicHyperbolaPseudoConeFinTwo := by
    rw [cubicHyperbolaPseudoConeFinTwo_def]
    exact (isClosed_le (continuous_const (y := (0 : ℝ))) π₀.continuous).inter
      ((isClosed_le (continuous_const (y := (0 : ℝ))) π₁.continuous).inter
        (isClosed_le (continuous_const (y := (1 : ℝ)))
          ((π₀.continuous.pow 2).mul π₁.continuous)))
  have hconv : Convex ℝ cubicHyperbolaPseudoConeFinTwo := by
    intro x hx y hy a b ha hb hab
    rw [mem_cubicHyperbolaPseudoConeFinTwo] at hx hy ⊢
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
    have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx.1 fun h ↦ by
      have := hx.2.2; rw [← h] at this; norm_num at this
    have hy0_pos : 0 < y 0 := lt_of_le_of_ne hy.1 fun h ↦ by
      have := hy.2.2; rw [← h] at this; norm_num at this
    have hxy_pos : 0 < x 0 ^ 2 * y 0 ^ 2 := by positivity
    have h1 : x 0 ^ 2 * y 0 ^ 2 * (a * x 1 + b * y 1) ≥ a * y 0 ^ 2 + b * x 0 ^ 2 := by
      have ha_term : a * y 0 ^ 2 ≤ a * y 0 ^ 2 * (x 0 ^ 2 * x 1) :=
        le_mul_of_one_le_right (mul_nonneg ha (sq_nonneg _)) hx.2.2
      have hb_term : b * x 0 ^ 2 ≤ b * x 0 ^ 2 * (y 0 ^ 2 * y 1) :=
        le_mul_of_one_le_right (mul_nonneg hb (sq_nonneg _)) hy.2.2
      linarith [show x 0 ^ 2 * y 0 ^ 2 * (a * x 1 + b * y 1) =
        a * y 0 ^ 2 * (x 0 ^ 2 * x 1) + b * x 0 ^ 2 * (y 0 ^ 2 * y 1) by ring]
    have h2 : (a * x 0 + b * y 0) ^ 2 * (a * y 0 ^ 2 + b * x 0 ^ 2) ≥ x 0 ^ 2 * y 0 ^ 2 := by
      have hid : (a * x 0 + b * y 0) ^ 2 * (a * y 0 ^ 2 + b * x 0 ^ 2) -
          (a + b) ^ 3 * x 0 ^ 2 * y 0 ^ 2 =
          a * b * (x 0 - y 0) ^ 2 * (a * x 0 * (x 0 + 2 * y 0) + b * y 0 * (2 * x 0 + y 0)) := by
        ring
      have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 *
          (a * x 0 * (x 0 + 2 * y 0) + b * y 0 * (2 * x 0 + y 0)) := by
        have := hx.1; have := hy.1; positivity
      rw [hab, one_pow] at hid; linarith
    have h3 : x 0 ^ 2 * y 0 ^ 2 * 1 ≤
        x 0 ^ 2 * y 0 ^ 2 * ((a * x 0 + b * y 0) ^ 2 * (a * x 1 + b * y 1)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (a * x 0 + b * y 0))
      linarith [show x 0 ^ 2 * y 0 ^ 2 * ((a * x 0 + b * y 0) ^ 2 * (a * x 1 + b * y 1)) =
        (a * x 0 + b * y 0) ^ 2 * (x 0 ^ 2 * y 0 ^ 2 * (a * x 1 + b * y 1)) by ring]
    exact le_of_mul_le_mul_left h3 hxy_pos
  refine isCPseudoCone_iff.mpr ⟨isPseudoCone_iff.mpr ⟨⟨p, hp⟩, hclosed, hconv,
    fun h0 ↦ by have := h0.2.2; norm_num at this,
    fun y hy r hr ↦ ?_⟩, ?_⟩
  · rw [mem_cubicHyperbolaPseudoConeFinTwo] at hy ⊢
    refine ⟨mul_nonneg (by linarith) hy.1, mul_nonneg (by linarith) hy.2.1, ?_⟩
    have hr3 : 1 ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 1)]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ r ^ 3 * (y 0 ^ 2 * y 1) := mul_le_mul hr3 hy.2.2 zero_le_one (by positivity)
      _ = (r * y 0) ^ 2 * (r * y 1) := by ring
  · ext v; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone,
      mem_nonnegQuadrantFinTwo, mem_cubicHyperbolaPseudoConeFinTwo]
    refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun hv x hx t ht ↦ ?_⟩
    · by_contra hneg; push Not at hneg
      have h0 := (hv p hp (-2 / v 0) (div_nonneg_of_nonpos (by norm_num) hneg.le)).1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, p] at h0
      rw [div_mul_cancel₀ (-2 : ℝ) hneg.ne] at h0; norm_num at h0
    · by_contra hneg; push Not at hneg
      have h1 := (hv p hp (-2 / v 1) (div_nonneg_of_nonpos (by norm_num) hneg.le)).2.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_one, p] at h1
      rw [div_mul_cancel₀ (-2 : ℝ) hneg.ne] at h1; norm_num at h1
    · have htv0 : 0 ≤ t * v 0 := mul_nonneg ht hv.1
      have htv1 : 0 ≤ t * v 1 := mul_nonneg ht hv.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by linarith [hx.1], by linarith [hx.2.1], ?_⟩
      calc (1 : ℝ) ≤ x 0 ^ 2 * x 1 := hx.2.2
        _ ≤ (x 0 + t * v 0) ^ 2 * (x 1 + t * v 1) :=
          mul_le_mul (pow_le_pow_left₀ hx.1 (by linarith) 2) (by linarith) hx.2.1 (by positivity)

/-- Boundary parametrization `X(t) = (t, t⁻²)` of `cubicHyperbolaPseudoConeFinTwo`. -/
@[expose] noncomputable def cubicParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, (t ^ 2)⁻¹]

/-- Definitional unfolding of `cubicParam`. -/
theorem cubicParam_def :
    cubicParam = fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, (t ^ 2)⁻¹] :=
  rfl

/-- Zeroth coordinate of `cubicParam t`. -/
@[simp, grind =] theorem cubicParam_apply_zero (t : ℝ) : cubicParam t 0 = t := rfl

/-- First coordinate of `cubicParam t`. -/
@[simp, grind =] theorem cubicParam_apply_one (t : ℝ) : cubicParam t 1 = (t ^ 2)⁻¹ := rfl

/-- Dual crucial parametrization `X^*(t) = (-(2 / 3) t⁻¹, -(1 / 3) t²)` of
`copolar cubicHyperbolaPseudoConeFinTwo`. -/
@[expose] noncomputable def cubicDualParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(2 / 3 : ℝ) * t⁻¹, -(1 / 3 : ℝ) * t ^ 2]

/-- Definitional unfolding of `cubicDualParam`. -/
theorem cubicDualParam_def :
    cubicDualParam = fun t : ℝ ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(2 / 3 : ℝ) * t⁻¹, -(1 / 3 : ℝ) * t ^ 2] :=
  rfl

/-- Zeroth coordinate of `cubicDualParam t`. -/
@[simp, grind =] theorem cubicDualParam_apply_zero (t : ℝ) :
    cubicDualParam t 0 = -(2 / 3 : ℝ) * t⁻¹ :=
  rfl

/-- First coordinate of `cubicDualParam t`. -/
@[simp, grind =] theorem cubicDualParam_apply_one (t : ℝ) :
    cubicDualParam t 1 = -(1 / 3 : ℝ) * t ^ 2 :=
  rfl

/-- For every `0 < t`, `(cubicParam t, cubicDualParam t)` is a crucial pair of
`cubicHyperbolaPseudoConeFinTwo`. -/
theorem isCrucialPair_cubicParam {t : ℝ} (ht : 0 < t) :
    IsCrucialPair cubicHyperbolaPseudoConeFinTwo (cubicParam t) (cubicDualParam t) := by
  have hK := isCPseudoCone_cubicHyperbolaPseudoConeFinTwo
  have hfr : cubicParam t ∈ frontier cubicHyperbolaPseudoConeFinTwo := by
    refine ⟨hK.isClosed.closure_eq.symm ▸ ⟨ht.le, inv_nonneg.mpr (sq_nonneg t), ?_⟩, fun hint ↦ ?_⟩
    · simp only [cubicParam_apply_zero, cubicParam_apply_one]
      rw [mul_inv_cancel₀ (pow_ne_zero 2 ht.ne')]
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      set s : ℝ := min (t / 2) (δ / 2)
      have hs_pos : 0 < s := lt_min (half_pos ht) (half_pos hδ)
      have hs_lt_t : s < t := (min_le_left _ _).trans_lt (half_lt_self ht)
      have hs_lt_δ : s < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
      let y : EuclideanSpace ℝ (Fin 2) := vec2 (t - s) ((t ^ 2)⁻¹)
      have hy_dist : dist y (cubicParam t) < δ := by
        have hdiff : y - cubicParam t = vec2 (-s) 0 := by
          ext i; fin_cases i <;> simp [y, cubicParam]
        rw [dist_eq_norm, hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [vec2_zero, vec2_one, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos,
          abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_sq hs_pos.le]
        exact hs_lt_δ
      have hy_mem : y ∈ cubicHyperbolaPseudoConeFinTwo := interior_subset (hball hy_dist)
      have hmul := hy_mem.2.2
      simp only [vec2_zero, vec2_one, y] at hmul
      have hlt : (t - s) ^ 2 * (t ^ 2)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (sq_pos_of_pos ht)]
        nlinarith
      linarith
  refine ⟨hfr, ?_, fun z hz ↦ ?_⟩
  · rw [inner_fin_two]
    simp only [cubicParam_apply_zero, cubicParam_apply_one, cubicDualParam_apply_zero,
      cubicDualParam_apply_one]
    field_simp [ht.ne']; ring
  · rw [mem_cubicHyperbolaPseudoConeFinTwo] at hz
    rw [inner_fin_two]
    simp only [PiLp.sub_apply, cubicParam_apply_zero, cubicParam_apply_one,
      cubicDualParam_apply_zero, cubicDualParam_apply_one]
    set a : ℝ := z 0 * t⁻¹
    set b : ℝ := z 1 * t ^ 2
    have ha : 0 ≤ a := mul_nonneg hz.1 (inv_nonneg.mpr ht.le)
    have hb : 0 ≤ b := mul_nonneg hz.2.1 (sq_nonneg t)
    have hab1 : 1 ≤ a ^ 2 * b := by
      have heq : a ^ 2 * b = (z 0 ^ 2 * z 1) * (t⁻¹ ^ 2 * t ^ 2) := by dsimp [a, b]; ring
      rw [heq, show t⁻¹ ^ 2 * t ^ 2 = 1 by field_simp [ht.ne'], mul_one]
      exact hz.2.2
    have hamgm : (2 * a + b) ^ 3 - 27 * a ^ 2 * b = (a - b) ^ 2 * (8 * a + b) := by ring
    have hcube : (3 : ℝ) ^ 3 ≤ (2 * a + b) ^ 3 := by
      have hnn : 0 ≤ (a - b) ^ 2 * (8 * a + b) := by positivity
      linarith
    have h3le : (3 : ℝ) ≤ 2 * a + b := by
      by_contra hlt; push Not at hlt
      have : (2 * a + b) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
      linarith
    have hinner_eq : (z 0 - t) * (-(2 / 3 : ℝ) * t⁻¹) +
        (z 1 - (t ^ 2)⁻¹) * (-(1 / 3 : ℝ) * t ^ 2) = 1 - (1 / 3 : ℝ) * (2 * a + b) := by
      dsimp [a, b]; field_simp [ht.ne']; ring
    linarith

private lemma cubicParam_eq_sum :
    cubicParam = fun t : ℝ ↦ t • vec2 1 0 + (t ^ 2)⁻¹ • vec2 0 1 := by
  funext t; ext i; fin_cases i <;> simp [cubicParam]

private lemma cubicDualParam_eq_sum :
    cubicDualParam = fun t : ℝ ↦
      (-(2 / 3 : ℝ) * t⁻¹) • vec2 1 0 + (-(1 / 3 : ℝ) * t ^ 2) • vec2 0 1 := by
  funext t; ext i; fin_cases i <;> simp [cubicDualParam]

private lemma fderiv_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {t : ℝ} (h : HasDerivAt f f' t) : fderiv ℝ f t 1 = f' := by
  rw [h.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

private lemma sndFDeriv_one_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t : ℝ} (hc2 : ContDiffAt ℝ 2 f t) :
    fderiv ℝ (fderiv ℝ f) t 1 1 = fderiv ℝ (fun s ↦ fderiv ℝ f s 1) t 1 := by
  have h1 := congrArg (fun L : ℝ →L[ℝ] F ↦ L 1)
    (fderiv_clm_apply ((hc2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      (differentiableAt_const (1 : ℝ)))
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    fderiv_const_apply, zero_apply, map_zero] at h1
  exact (zero_add _).symm.trans h1.symm

private lemma hasDerivAt_inv_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-2 * (t ^ 3)⁻¹) t := by
  convert ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)) using 1
  field_simp [ht]; ring

private lemma hasDerivAt_inv_cube {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -2 * (s ^ 3)⁻¹) (6 * (t ^ 4)⁻¹) t := by
  convert (((hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht)).const_mul (-2 : ℝ)) using 1
  field_simp [ht]; ring

private lemma fderiv_cubicParam_one {t : ℝ} (ht : t ≠ 0) :
    fderiv ℝ cubicParam t 1 = vec2 1 (-2 * (t ^ 3)⁻¹) := by
  rw [cubicParam_eq_sum]
  have hd : HasDerivAt (fun s : ℝ ↦ s • vec2 1 0 + (s ^ 2)⁻¹ • vec2 0 1)
      ((1 : ℝ) • vec2 1 0 + (-2 * (t ^ 3)⁻¹) • vec2 0 1) t :=
    ((hasDerivAt_id t).smul_const _).fun_add ((hasDerivAt_inv_sq ht).smul_const _)
  rw [fderiv_apply_one hd]
  ext i; fin_cases i <;> simp

private lemma sndFDeriv_cubicParam_one {t : ℝ} (ht : t ≠ 0) :
    fderiv ℝ (fderiv ℝ cubicParam) t 1 1 = vec2 0 (6 * (t ^ 4)⁻¹) := by
  have hev : (fun s ↦ fderiv ℝ cubicParam s 1) =ᶠ[𝓝 t] fun s ↦ vec2 1 (-2 * (s ^ 3)⁻¹) :=
    (continuousAt_id.eventually_ne ht).mono fun _ hs ↦ fderiv_cubicParam_one hs
  have ha : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ) • vec2 1 0) 0 t := hasDerivAt_const t _
  have hb := (hasDerivAt_inv_cube ht).smul_const (vec2 0 1)
  have heq : (fun s : ℝ ↦ vec2 1 (-2 * (s ^ 3)⁻¹)) =
      fun s : ℝ ↦ (1 : ℝ) • vec2 1 0 + (-2 * (s ^ 3)⁻¹) • vec2 0 1 := by
    funext s; ext i; fin_cases i <;> simp
  have hc2 : ContDiffAt ℝ 2 cubicParam t := by
    rw [cubicParam_eq_sum]
    exact (contDiffAt_id.smul contDiffAt_const).add
      (((contDiffAt_id.pow 2).inv (pow_ne_zero 2 ht)).smul contDiffAt_const)
  rw [sndFDeriv_one_one hc2, hev.fderiv_eq, heq, fderiv_apply_one (ha.fun_add hb)]
  ext i; fin_cases i <;> simp

private lemma fderiv_cubicDualParam_one {t : ℝ} (ht : t ≠ 0) :
    fderiv ℝ cubicDualParam t 1 = vec2 ((2 / 3 : ℝ) * (t ^ 2)⁻¹) (-(2 / 3 : ℝ) * t) := by
  rw [cubicDualParam_eq_sum]
  have hd1 : HasDerivAt (fun s : ℝ ↦ -(2 / 3 : ℝ) * s⁻¹) ((2 / 3 : ℝ) * (t ^ 2)⁻¹) t := by
    convert ((hasDerivAt_inv ht).const_mul (-(2 / 3 : ℝ))) using 1
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ -(1 / 3 : ℝ) * s ^ 2) (-(2 / 3 : ℝ) * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (-(1 / 3 : ℝ))) using 1
    norm_num; ring
  rw [fderiv_apply_one ((hd1.smul_const _).fun_add (hd2.smul_const _))]
  ext i; fin_cases i <;> simp

private lemma sndFDeriv_cubicDualParam_one {t : ℝ} (ht : t ≠ 0) :
    fderiv ℝ (fderiv ℝ cubicDualParam) t 1 1 = vec2 (-(4 / 3 : ℝ) * (t ^ 3)⁻¹) (-(2 / 3 : ℝ)) := by
  have hev : (fun s ↦ fderiv ℝ cubicDualParam s 1) =ᶠ[𝓝 t]
      fun s ↦ vec2 ((2 / 3 : ℝ) * (s ^ 2)⁻¹) (-(2 / 3 : ℝ) * s) :=
    (continuousAt_id.eventually_ne ht).mono fun _ hs ↦ fderiv_cubicDualParam_one hs
  have hd1 : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * (s ^ 2)⁻¹) (-(4 / 3 : ℝ) * (t ^ 3)⁻¹) t := by
    convert ((hasDerivAt_inv_sq ht).const_mul (2 / 3 : ℝ)) using 1
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ -(2 / 3 : ℝ) * s) (-(2 / 3 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(2 / 3 : ℝ))
  have heq : (fun s : ℝ ↦ vec2 ((2 / 3 : ℝ) * (s ^ 2)⁻¹) (-(2 / 3 : ℝ) * s)) =
      fun s : ℝ ↦ ((2 / 3 : ℝ) * (s ^ 2)⁻¹) • vec2 1 0 + (-(2 / 3 : ℝ) * s) • vec2 0 1 := by
    funext s; ext i; fin_cases i <;> simp
  have hc2 : ContDiffAt ℝ 2 cubicDualParam t := by
    rw [cubicDualParam_eq_sum]
    exact ((contDiffAt_const.mul (contDiffAt_id.inv ht)).smul contDiffAt_const).add
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).smul contDiffAt_const)
  rw [sndFDeriv_one_one hc2, hev.fderiv_eq, heq,
    fderiv_apply_one ((hd1.smul_const _).fun_add (hd2.smul_const _))]
  ext i; fin_cases i <;> simp

private lemma cubicParam_contDiffAt_and_inj {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ 3 cubicParam t ∧ ContDiffAt ℝ 3 cubicDualParam t ∧
      Injective (fderiv ℝ cubicParam t) ∧ Injective (fderiv ℝ cubicDualParam t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubicParam_eq_sum]
    exact (contDiffAt_id.smul contDiffAt_const).add
      (((contDiffAt_id.pow 2).inv (pow_ne_zero 2 ht)).smul contDiffAt_const)
  · rw [cubicDualParam_eq_sum]
    exact ((contDiffAt_const.mul (contDiffAt_id.inv ht)).smul contDiffAt_const).add
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).smul contDiffAt_const)
  · refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have h1 : fderiv ℝ cubicParam t (v • (1 : ℝ)) = 0 := by simpa using hv
    rw [map_smul, fderiv_cubicParam_one ht] at h1
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h1
    simp only [PiLp.smul_apply, vec2_zero, smul_eq_mul, mul_one, PiLp.zero_apply] at h0
    exact h0
  · refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have h1 : fderiv ℝ cubicDualParam t (v • (1 : ℝ)) = 0 := by simpa using hv
    rw [map_smul, fderiv_cubicDualParam_one ht] at h1
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h1
    simp only [PiLp.smul_apply, vec2_zero, smul_eq_mul, PiLp.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right
      (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 2 ht)))

/-- **Non-vacuity and missing-asterisk witness**: on `cubicHyperbolaPseudoConeFinTwo` at `p = 1`
with `bV = Module.Basis.singleton (Fin 1) ℝ`:
1. All Section 5 hypotheses hold jointly, including positive Gauss curvatures of both `cubicParam`
   and `cubicDualParam`.
2. `metricMatrix bV cubicParam 1 0 0 = -2` and `metricMatrix bV cubicDualParam 1 0 0 = -2`.
3. `cubicFundamentalForm bV cubicParam cubicDualParam 1 0 0 0 = 2 ≠ 0` and
   `cubicFundamentalForm bV cubicDualParam cubicParam 1 0 0 0 = -2`.
4. `-⟪fderiv ℝ cubicParam 1 (bV 0), covDerivFrame bV ... cubicParam 1 0 0⟫ = 7 ≠ 2`. -/
theorem cubicParam_section5_witness :
    let bV : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
    (∀ᶠ t in 𝓝 (1 : ℝ), IsCrucialPair cubicHyperbolaPseudoConeFinTwo
      (cubicParam t) (cubicDualParam t)) ∧
    ContDiffAt ℝ 3 cubicParam (1 : ℝ) ∧
    ContDiffAt ℝ 3 cubicDualParam (1 : ℝ) ∧
    Injective (fderiv ℝ cubicParam (1 : ℝ)) ∧
    Injective (fderiv ℝ cubicDualParam (1 : ℝ)) ∧
    0 < gaussCurvature cubicParam (fun q ↦ ‖cubicDualParam q‖⁻¹ • cubicDualParam q) (1 : ℝ) ∧
    0 < gaussCurvature cubicDualParam (fun q ↦ ‖cubicParam q‖⁻¹ • cubicParam q) (1 : ℝ) ∧
    metricMatrix bV cubicParam (1 : ℝ) 0 0 = -2 ∧
    metricMatrix bV cubicDualParam (1 : ℝ) 0 0 = -2 ∧
    cubicFundamentalForm bV cubicParam cubicDualParam (1 : ℝ) 0 0 0 = 2 ∧
    cubicFundamentalForm bV cubicDualParam cubicParam (1 : ℝ) 0 0 0 = -2 ∧
    -⟪fderiv ℝ cubicParam (1 : ℝ) (bV 0),
        covDerivFrame bV (leviCivitaSymbolDual bV cubicParam cubicDualParam (1 : ℝ))
          cubicParam (1 : ℝ) 0 0⟫ = 7 := by
  intro bV
  have hp : ∀ᶠ t in 𝓝 (1 : ℝ),
      IsCrucialPair cubicHyperbolaPseudoConeFinTwo (cubicParam t) (cubicDualParam t) :=
    (lt_mem_nhds zero_lt_one).mono fun _ ht ↦ isCrucialPair_cubicParam ht
  obtain ⟨hXC3, hXStarC3, hX_inj, hXStar_inj⟩ := cubicParam_contDiffAt_and_inj one_ne_zero
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℝ + 1 := by
    simp [finrank_euclideanSpace]
  have hK := isCPseudoCone_cubicHyperbolaPseudoConeFinTwo
  have hsal := salient_nonnegQuadrantFinTwo
  have hint := interior_nonnegQuadrantFinTwo_nonempty
  have hb0 : bV 0 = (1 : ℝ) := by simp [bV]
  have hκ1 : 0 < gaussCurvature cubicParam
      (fun q ↦ ‖cubicDualParam q‖⁻¹ • cubicDualParam q) (1 : ℝ) :=
    (gaussCurvature_pos_iff_injective_fderiv_dual hdim hsal hK hp
      (hXC3.of_le (by norm_num)) (hXStarC3.of_le (by norm_num)) hX_inj bV).mpr hXStar_inj
  have hκ2 : 0 < gaussCurvature cubicDualParam
      (fun q ↦ ‖cubicParam q‖⁻¹ • cubicParam q) (1 : ℝ) :=
    (gaussCurvature_pos_iff_injective_fderiv_dual hdim
      (salient_polarCone_of_interior_nonempty hint) (isCPseudoCone_copolar hsal hK)
      (hp.mono fun _ hq ↦ isCrucialPair_copolar_of_isCrucialPair hsal hK hq)
      (hXStarC3.of_le (by norm_num)) (hXC3.of_le (by norm_num)) hXStar_inj bV).mpr hX_inj
  have hG_t : ∀ {t : ℝ}, 0 < t →
      TauCeti.Centroaffine.metric cubicParam t (1 : ℝ) (1 : ℝ) = -2 * (t ^ 2)⁻¹ := by
    intro t ht
    have hpt : ∀ᶠ s in 𝓝 t,
        IsCrucialPair cubicHyperbolaPseudoConeFinTwo (cubicParam s) (cubicDualParam s) :=
      (lt_mem_nhds ht).mono fun _ hs ↦ isCrucialPair_cubicParam hs
    obtain ⟨hXt, hXStart, hX_inj_t, _⟩ := cubicParam_contDiffAt_and_inj ht.ne'
    rw [(centroaffineMetric_eq_neg_inner_fderiv hdim hsal hK hpt hXt hXStart hX_inj_t
      (1 : ℝ) (1 : ℝ)).1, fderiv_cubicDualParam_one ht.ne', fderiv_cubicParam_one ht.ne',
      inner_fin_two]
    simp only [vec2_zero, vec2_one]
    field_simp [ht.ne']; ring
  have hG00 : metricMatrix bV cubicParam (1 : ℝ) 0 0 = -2 := by
    rw [metricMatrix_apply, hb0, hG_t zero_lt_one]; norm_num
  have hGStar00 : metricMatrix bV cubicDualParam (1 : ℝ) 0 0 = -2 := by
    rw [metricMatrix_apply,
      ← centroaffineMetric_copolar_eq hdim hsal hint hK hp hXC3 hXStarC3 hX_inj hXStar_inj,
      ← metricMatrix_apply, hG00]
  have hdG00 : dMetricMatrix bV cubicParam (1 : ℝ) 0 0 0 = 4 := by
    rw [dMetricMatrix_apply, hb0]
    have hev : (fun s ↦ TauCeti.Centroaffine.metric cubicParam s (1 : ℝ) (1 : ℝ)) =ᶠ[𝓝 (1 : ℝ)]
        fun s ↦ -2 * (s ^ 2)⁻¹ :=
      (lt_mem_nhds zero_lt_one).mono fun _ hs ↦ hG_t hs
    rw [hev.fderiv_eq, fderiv_apply_one ((hasDerivAt_inv_sq one_ne_zero).const_mul (-2 : ℝ))]
    norm_num
  obtain ⟨hcX_ev, _⟩ :=
    isCentroaffineAt_of_crucialPair hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj
  have hΓ0 : connectionSymbol bV cubicParam (1 : ℝ) 0 0 0 = -2 := by
    have hg := hcX_ev.self_of_nhds.fderiv_fderiv_eq_gauss (1 : ℝ) (1 : ℝ)
    have hlin : fderiv ℝ cubicParam (1 : ℝ)
        (TauCeti.Centroaffine.connectionForm cubicParam (1 : ℝ) (1 : ℝ) (1 : ℝ)) =
        (TauCeti.Centroaffine.connectionForm cubicParam (1 : ℝ) (1 : ℝ) (1 : ℝ)) •
          fderiv ℝ cubicParam (1 : ℝ) (1 : ℝ) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [sndFDeriv_cubicParam_one one_ne_zero, hlin, fderiv_cubicParam_one one_ne_zero,
      hG_t zero_lt_one] at hg
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hg
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, cubicParam_apply_zero,
      one_pow, inv_one, mul_one] at h0
    have hrepr : TauCeti.Centroaffine.connectionForm cubicParam (1 : ℝ) (1 : ℝ) (1 : ℝ) =
        connectionSymbol bV cubicParam (1 : ℝ) 0 0 0 := by
      simp [connectionSymbol_apply, bV, hb0]
    rw [hrepr] at h0; linarith
  have hΓStar0 : connectionSymbol bV cubicDualParam (1 : ℝ) 0 0 0 = 0 := by
    have hconj := areConjugate_connectionSymbol hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV
      0 0 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdG00, hG00,
      hΓ0] at hconj
    linarith
  have hΓh0 : leviCivitaSymbolDual bV cubicParam cubicDualParam (1 : ℝ) 0 0 0 = -1 := by
    rw [leviCivitaSymbolDual_apply, hΓ0, hΓStar0]; norm_num
  have hA000 : cubicFundamentalForm bV cubicParam cubicDualParam (1 : ℝ) 0 0 0 = 2 := by
    rw [cubicFundamentalForm_eq_centroaffine_cubicForm
        hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV 0 0 0,
      TauCeti.Centroaffine.cubicForm_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      TauCeti.Centroaffine.differenceTensor_apply, hG00, hΓ0, hΓh0]
    norm_num
  have hAStar000 : cubicFundamentalForm bV cubicDualParam cubicParam (1 : ℝ) 0 0 0 = -2 := by
    have hcop := cubicFundamentalForm_copolar_eq_neg
      hdim hsal hint hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV 0 0 0
    linarith [hA000, hcop]
  have hL391 : -⟪fderiv ℝ cubicParam (1 : ℝ) (bV 0),
      covDerivFrame bV (leviCivitaSymbolDual bV cubicParam cubicDualParam (1 : ℝ))
        cubicParam (1 : ℝ) 0 0⟫ = 7 := by
    rw [covDerivFrame_apply, hb0, sndFDeriv_cubicParam_one one_ne_zero]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hb0, hΓh0,
      fderiv_cubicParam_one one_ne_zero, inner_fin_two, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, vec2_zero, vec2_one]
    norm_num
  exact ⟨hp, hXC3, hXStarC3, hX_inj, hXStar_inj, hκ1, hκ2,
    hG00, hGStar00, hA000, hAStar000, hL391⟩

end PlanarCubicWitness

end Papers.arxiv_2407_17320
