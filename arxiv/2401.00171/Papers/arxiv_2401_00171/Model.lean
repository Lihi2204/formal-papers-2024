module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
   "Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of
   Richards' Equation", arXiv:2401.00171, https://arxiv.org/abs/2401.00171. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
"Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of Richards'
Equation", arXiv:2401.00171 (v1), https://arxiv.org/abs/2401.00171. Original paper copyright (c)
2023 Fabio V. Difonzo, Sabrina F. Pellegrino, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_00171/README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.Polynomial

/-!
# Peridynamic Formulation of Richards' Equation: Kernel, Operator, and Continuous Evolution

This module formalizes Section 2 and Lemma 3.2
of Difonzo and Pellegrino (arXiv:2401.00171v1): the distributed influence function, exact
closed-form normalization constant $\beta$, affine interval homeomorphisms and depth coordinates,
the peridynamic integral operator $\mathcal{L}$, its four-term convolution decomposition, the
weighted Chebyshev $L^2_w([-1, 1])$ mapping property (`Polynomial.Chebyshev.measureT`), and global
existence and uniqueness of both $L^2_w$-valued and continuous classical solutions to the
peridynamic Richards evolution under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00171.distributedInfluence`: the distributed influence function
  $\varphi_\delta(z) = \max(0, (|z| - 1 + \delta) / \delta)$ for $|z| \ge 1 - \delta$.
* `Papers.arxiv_2401_00171.normalizedInfluence`: the normalized influence kernel
  $\overline{\varphi}_\delta(z) = \varphi_\delta(z) / |z|$.
* `Papers.arxiv_2401_00171.peridynamicKernel`: the horizon-truncated symmetric kernel
  $\mathbf{1}_{|x| \le 1} \overline{\varphi}_\delta(x)$.
* `Papers.arxiv_2401_00171.betaConst` and `betaConst_eq`: the normalization integral
  $\beta = \int_{-1}^1 \overline{\varphi}_\delta(z)\,\mathrm{d}z =
  2\left(1 + \frac{1 - \delta}{\delta}\ln(1 - \delta)\right)$.
* `Papers.arxiv_2401_00171.affineIntervalHomeomorph` and `soilDepthToUnit`: affine
  domain mappings between $[a, b]$ (and $[0, Z]$) and $[-1, 1]$.
* `Papers.arxiv_2401_00171.hydraulicPotential`, `fluxProduct`, `peridynamicOp`, and
  `peridynamicOp_eq_conv_decomp`: the hydraulic potential $H = h_m(u) + z$, flux product
  $\Lambda = K(u) H$, peridynamic integral operator $\mathcal{L}$, and its four-term decomposition.
* `Papers.arxiv_2401_00171.memLp_peridynamicOp_measureT`: $L^2_w$ membership of
  $\mathcal{L}(u)$ under local Lipschitz continuity and $L^\infty([-1, 1])$ bounds.
* `Papers.arxiv_2401_00171.IsBoundedLipschitzConstitutive`, `peridynamicOpL2`, and
  `existsUnique_strongL2Solution`: bounded globally Lipschitz constitutive laws, lifted
  $L^2_w$ operator, and global existence and uniqueness of strong $L^2_w$ evolutions.
* `Papers.arxiv_2401_00171.peridynamicOpCont` and
  `existsUnique_classicalRichardsSolution`: continuous-function operator on $C([-1, 1], \mathbb{R})$
  and global existence and uniqueness of classical pointwise continuous solutions.

## Source correspondence

* Section 2:
  - `\eqref{eq:distributedInfluenceFunction}`: `distributedInfluence`,
    `distributedInfluence_def`, `distributedInfluence_neg`, `distributedInfluence_nonneg`,
    `distributedInfluence_eq_zero_of_abs_lt`, `continuous_distributedInfluence`.
  - Line 248: `normalizedInfluence`, `normalizedInfluence_def`, `normalizedInfluence_neg`,
    `normalizedInfluence_nonneg`, `normalizedInfluence_eq_zero_of_abs_lt`,
    `continuous_normalizedInfluence`, `normalizedInfluence_le_one`, `peridynamicKernel`.
  - Line 252: `betaConst`, `betaConst_def`, `betaConst_eq`, `betaConst_pos`, `betaConst_le_two`.
  - `\label{rem:affineTransformation}` and Section 4 depth transform: `affineToUnit`,
    `affineFromUnit`, `affineIntervalHomeomorph`, `soilDepthToUnit`.
  - `\eqref{eq:L}`, line 247, `\eqref{eq:semischeme}`: `hydraulicPotential`, `fluxProduct`,
    `peridynamicOp`, `peridynamicOp_eq_conv_decomp`, `integral_peridynamicKernel_eq_betaConst`.
  - `\eqref{eq:model}`: `IsStrongL2Solution`, `existsUnique_strongL2Solution`,
    `IsClassicalRichardsSolution`, `existsUnique_classicalRichardsSolution`.
* Section 3, Lemma 3.2:
  - `memLp_peridynamicOp_measureT`, `memLp_peridynamicOp_measureT_of_continuousOn`,
    `memLp_peridynamicOp_measureT_polynomial`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory intervalIntegral
open scoped Topology NNReal

namespace Papers.arxiv_2401_00171

/-! ### 1. Distributed Influence Function and Exact Closed-Form Integral -/

/-- Distributed influence function $\varphi_\delta(z)$ for horizon $\delta \in (0, 1)$, supported on
$1 - \delta \le |z|$. -/
noncomputable def distributedInfluence (δ z : ℝ) : ℝ :=
  if 1 - δ ≤ |z| then (|z| - 1 + δ) / δ else 0

theorem distributedInfluence_def (δ z : ℝ) :
    distributedInfluence δ z = if 1 - δ ≤ |z| then (|z| - 1 + δ) / δ else 0 :=
  rfl

@[simp]
theorem distributedInfluence_neg (δ z : ℝ) :
    distributedInfluence δ (-z) = distributedInfluence δ z := by
  simp [distributedInfluence_def, abs_neg]

theorem distributedInfluence_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    0 ≤ distributedInfluence δ z := by
  rw [distributedInfluence_def]
  split_ifs with h
  · exact div_nonneg (by linarith) hδ.le
  · exact le_rfl

theorem distributedInfluence_eq_zero_of_abs_lt {δ z : ℝ} (h : |z| < 1 - δ) :
    distributedInfluence δ z = 0 := by
  rw [distributedInfluence_def, ite_eq_right_iff]
  intro hle
  linarith

theorem distributedInfluence_eq_max (δ z : ℝ) (hδ : 0 < δ) :
    distributedInfluence δ z = max 0 ((|z| - 1 + δ) / δ) := by
  rw [distributedInfluence_def]
  split_ifs with h
  · rw [max_eq_right (div_nonneg (by linarith) hδ.le)]
  · rw [max_eq_left]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp h]) hδ.le

theorem continuous_distributedInfluence {δ : ℝ} (hδ : 0 < δ) :
    Continuous (distributedInfluence δ) := by
  have h_eq : distributedInfluence δ = fun z ↦ max 0 ((|z| - 1 + δ) / δ) :=
    funext (distributedInfluence_eq_max δ · hδ)
  rw [h_eq]
  fun_prop

/-- Normalized influence kernel $\overline{\varphi}_\delta(z) = \varphi_\delta(z) / |z|$. -/
noncomputable def normalizedInfluence (δ z : ℝ) : ℝ :=
  distributedInfluence δ z / |z|

theorem normalizedInfluence_def (δ z : ℝ) :
    normalizedInfluence δ z = distributedInfluence δ z / |z| :=
  rfl

@[simp]
theorem normalizedInfluence_neg (δ z : ℝ) :
    normalizedInfluence δ (-z) = normalizedInfluence δ z := by
  simp [normalizedInfluence_def, abs_neg]

theorem normalizedInfluence_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    0 ≤ normalizedInfluence δ z := by
  rw [normalizedInfluence_def]
  exact div_nonneg (distributedInfluence_nonneg hδ z) (abs_nonneg z)

theorem normalizedInfluence_eq_zero_of_abs_lt {δ z : ℝ} (h : |z| < 1 - δ) :
    normalizedInfluence δ z = 0 := by
  rw [normalizedInfluence_def, distributedInfluence_eq_zero_of_abs_lt h, zero_div]

theorem continuous_normalizedInfluence {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Continuous (normalizedInfluence δ) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : |z| < 1 - δ
  · have hopen : IsOpen {x : ℝ | |x| < 1 - δ} := isOpen_lt continuous_abs continuous_const
    have h_ev : normalizedInfluence δ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with x hx
      exact normalizedInfluence_eq_zero_of_abs_lt hx
    exact continuousAt_const.congr h_ev.symm
  · have hz_pos : 0 < |z| := by linarith [not_lt.mp hz]
    have h_cont : ContinuousAt (fun x ↦ distributedInfluence δ x / |x|) z :=
      (continuous_distributedInfluence hδ₀).continuousAt.div continuous_abs.continuousAt
        hz_pos.ne'
    exact h_cont.congr (Filter.Eventually.of_forall fun x ↦ (normalizedInfluence_def δ x).symm)

theorem normalizedInfluence_le_one {δ z : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hz : |z| ≤ 1) :
    normalizedInfluence δ z ≤ 1 := by
  rw [normalizedInfluence_def, distributedInfluence_def]
  split_ifs with h
  · by_cases hz0 : |z| = 0
    · simp [hz0]
    · have hz_pos : 0 < |z| := lt_of_le_of_ne (abs_nonneg z) (Ne.symm hz0)
      rw [div_le_one hz_pos, div_le_iff₀ hδ₀]
      nlinarith
  · rw [zero_div]
    exact zero_le_one

/-- Truncated symmetric peridynamic interaction kernel $\mathbf{1}_{|x| \le 1}
\overline{\varphi}_\delta(x)$. -/
noncomputable def peridynamicKernel (δ x : ℝ) : ℝ :=
  if |x| ≤ 1 then normalizedInfluence δ x else 0

theorem peridynamicKernel_def (δ x : ℝ) :
    peridynamicKernel δ x = if |x| ≤ 1 then normalizedInfluence δ x else 0 :=
  rfl

@[simp]
theorem peridynamicKernel_neg (δ x : ℝ) :
    peridynamicKernel δ (-x) = peridynamicKernel δ x := by
  simp [peridynamicKernel_def, abs_neg]

theorem peridynamicKernel_sub_symm (δ z z' : ℝ) :
    peridynamicKernel δ (z' - z) = peridynamicKernel δ (z - z') := by
  rw [← peridynamicKernel_neg δ (z' - z), neg_sub]

theorem peridynamicKernel_nonneg {δ : ℝ} (hδ₀ : 0 < δ) (x : ℝ) :
    0 ≤ peridynamicKernel δ x := by
  rw [peridynamicKernel_def]
  split_ifs
  · exact normalizedInfluence_nonneg hδ₀ x
  · exact le_rfl

theorem peridynamicKernel_le_one {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (x : ℝ) :
    peridynamicKernel δ x ≤ 1 := by
  rw [peridynamicKernel_def]
  split_ifs with h
  · exact normalizedInfluence_le_one hδ₀ hδ₁ h
  · exact zero_le_one

theorem peridynamicKernel_eq_normalizedInfluence_of_abs_le {δ x : ℝ} (hx : |x| ≤ 1) :
    peridynamicKernel δ x = normalizedInfluence δ x := by
  rw [peridynamicKernel_def, ite_eq_left_iff]
  intro h
  exact absurd hx h

theorem measurable_peridynamicKernel {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Measurable (peridynamicKernel δ) := by
  have hset : MeasurableSet {x : ℝ | |x| ≤ 1} := measurableSet_le continuous_abs.measurable
    measurable_const
  exact Measurable.ite hset (continuous_normalizedInfluence hδ₀ hδ₁).measurable measurable_const

/-- The normalization constant $\beta(\delta) = \int_{-1}^1 \overline{\varphi}_\delta(z)\,
\mathrm{d}z$. -/
noncomputable def betaConst (δ : ℝ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, normalizedInfluence δ z

theorem betaConst_def (δ : ℝ) :
    betaConst δ = ∫ z in (-1 : ℝ)..1, normalizedInfluence δ z :=
  rfl

/-- Exact closed-form evaluation of $\beta(\delta)$ for $\delta \in (0, 1)$:
$\beta(\delta) = 2\left(1 + \frac{1 - \delta}{\delta} \ln(1 - \delta)\right)$. -/
theorem betaConst_eq {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    betaConst δ = 2 * (1 + (1 - δ) / δ * Real.log (1 - δ)) := by
  have hcont : Continuous (normalizedInfluence δ) := continuous_normalizedInfluence hδ₀ hδ₁
  have hint_left : IntervalIntegrable (normalizedInfluence δ) volume (-1) (-(1 - δ)) :=
    hcont.intervalIntegrable _ _
  have hint_mid : IntervalIntegrable (normalizedInfluence δ) volume (-(1 - δ)) (1 - δ) :=
    hcont.intervalIntegrable _ _
  have hint_right : IntervalIntegrable (normalizedInfluence δ) volume (1 - δ) 1 :=
    hcont.intervalIntegrable _ _
  have hsplit1 :
      ∫ z in (-1 : ℝ)..1, normalizedInfluence δ z =
        (∫ z in (-1 : ℝ)..(-(1 - δ)), normalizedInfluence δ z) +
          ∫ z in (-(1 - δ))..1, normalizedInfluence δ z :=
    (intervalIntegral.integral_add_adjacent_intervals hint_left
      (hcont.intervalIntegrable _ _)).symm
  have hsplit2 :
      ∫ z in (-(1 - δ))..1, normalizedInfluence δ z =
        (∫ z in (-(1 - δ))..(1 - δ), normalizedInfluence δ z) +
          ∫ z in (1 - δ)..1, normalizedInfluence δ z :=
    (intervalIntegral.integral_add_adjacent_intervals hint_mid hint_right).symm
  have hmid : ∫ z in (-(1 - δ))..(1 - δ), normalizedInfluence δ z = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hzero : Set.EqOn (normalizedInfluence δ) (fun _ ↦ 0)
        (Set.Ioo (-(1 - δ)) (1 - δ)) := by
      intro z hz
      apply normalizedInfluence_eq_zero_of_abs_lt
      rw [abs_lt]
      exact ⟨hz.1, hz.2⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
  have hleft_eq :
      ∫ z in (-1 : ℝ)..(-(1 - δ)), normalizedInfluence δ z =
        ∫ z in (1 - δ)..1, normalizedInfluence δ z := by
    have hcomp := intervalIntegral.integral_comp_neg (normalizedInfluence δ) (a := 1 - δ) (b := 1)
    simp_rw [normalizedInfluence_neg] at hcomp
    simpa [neg_neg] using hcomp.symm
  have hright :
      ∫ z in (1 - δ)..1, normalizedInfluence δ z =
        1 + (1 - δ) / δ * Real.log (1 - δ) := by
    have h_eq : Set.EqOn (normalizedInfluence δ)
        (fun z ↦ 1 / δ - ((1 - δ) / δ) * z⁻¹) (Set.Icc (1 - δ) 1) := by
      intro z hz
      have hz_nonneg : 0 ≤ z := by linarith [hz.1, hδ₁]
      have hz_abs : |z| = z := abs_of_nonneg hz_nonneg
      have hz_cond : 1 - δ ≤ |z| := by rw [hz_abs]; exact hz.1
      rw [normalizedInfluence_def, distributedInfluence_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hz_cond h), hz_abs]
      have hz_ne : z ≠ 0 := by linarith [hz.1, hδ₁]
      field_simp [hδ₀.ne', hz_ne]
      ring
    have hu : Set.uIcc (1 - δ) 1 = Set.Icc (1 - δ) 1 := Set.uIcc_of_le (by linarith)
    rw [intervalIntegral.integral_congr (hu ▸ h_eq)]
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / δ : ℝ)) volume (1 - δ) 1 :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun z : ℝ ↦ ((1 - δ) / δ) * z⁻¹) volume (1 - δ) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [hu]
      refine continuousOn_const.mul (continuousOn_inv₀.mono fun z hz ↦ ?_)
      exact ne_of_gt (by linarith [hz.1, hδ₁])
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by linarith : 0 < 1 - δ) zero_lt_one]
    have h1_sub : (1 : ℝ) - (1 - δ) = δ := by ring
    rw [smul_eq_mul, h1_sub, one_div, mul_inv_cancel₀ hδ₀.ne', one_div, Real.log_inv]
    ring
  rw [betaConst_def, hsplit1, hsplit2, hmid, zero_add, hleft_eq, hright]
  ring

theorem betaConst_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 0 < betaConst δ := by
  have hcont : Continuous (normalizedInfluence δ) := continuous_normalizedInfluence hδ₀ hδ₁
  rw [betaConst_def]
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    hcont.continuousOn (fun x _ ↦ normalizedInfluence_nonneg hδ₀ x) ⟨1, by norm_num, ?_⟩
  rw [normalizedInfluence_def, distributedInfluence_def]
  norm_num [hδ₀.le]
  exact div_pos hδ₀ hδ₀

theorem betaConst_le_two {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) : betaConst δ ≤ 2 := by
  rw [betaConst_def]
  have hle : ∀ z ∈ Set.Icc (-1 : ℝ) 1, normalizedInfluence δ z ≤ 1 :=
    fun z hz ↦ normalizedInfluence_le_one hδ₀ hδ₁ (abs_le.mpr hz)
  have hint : IntervalIntegrable (normalizedInfluence δ) volume (-1) 1 := by
    by_cases h1 : δ = 1
    · subst h1
      refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ))) ?_ ?_
      · have heq : (fun z : ℝ ↦ if z = 0 then (0 : ℝ) else 1) =
            normalizedInfluence 1 := by
          ext z
          by_cases hz : z = 0
          · simp [hz, normalizedInfluence_def, distributedInfluence_def]
          · have hz_abs : 0 < |z| := abs_pos.mpr hz
            simp [hz, normalizedInfluence_def, distributedInfluence_def, hz_abs.le, hz_abs.ne']
        rw [← heq]
        exact (Measurable.ite (measurableSet_eq : MeasurableSet {z : ℝ | z = 0}) measurable_const
          measurable_const).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
        rw [Set.uIoc_of_le (by norm_num)] at hz
        have hnn := normalizedInfluence_nonneg hδ₀ z
        have h1' := normalizedInfluence_le_one hδ₀ le_rfl (abs_le.mpr ⟨hz.1.le, hz.2⟩)
        simpa [Real.norm_of_nonneg hnn] using h1'
    · exact (continuous_normalizedInfluence hδ₀ (lt_of_le_of_ne hδ₁ h1)).intervalIntegrable _ _
  calc ∫ z in (-1 : ℝ)..1, normalizedInfluence δ z
    _ ≤ ∫ _z in (-1 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const hle
    _ = 2 := by norm_num

/-! ### 2. Affine Spatial Domain Transformation -/

/-- Affine rescaling mapping $[a, b]$ onto $[-1, 1]$. -/
noncomputable def affineToUnit (a b x : ℝ) : ℝ :=
  (2 * x - (a + b)) / (b - a)

/-- Inverse affine rescaling mapping $[-1, 1]$ onto $[a, b]$. -/
noncomputable def affineFromUnit (a b z : ℝ) : ℝ :=
  ((b - a) * z + (a + b)) / 2

theorem affineToUnit_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    affineToUnit a b x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [Set.mem_Icc, affineToUnit, le_div_iff₀ hba, div_le_iff₀ hba]
  constructor <;> linarith [hx.1, hx.2]

theorem affineFromUnit_mem_Icc {a b z : ℝ} (hab : a < b) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    affineFromUnit a b z ∈ Set.Icc a b := by
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  rw [Set.mem_Icc, affineFromUnit]
  constructor <;> nlinarith [hz.1, hz.2]

theorem affineFromUnit_affineToUnit {a b x : ℝ} (hab : a < b) :
    affineFromUnit a b (affineToUnit a b x) = x := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp [affineFromUnit, affineToUnit]
  field_simp [hba]
  ring

theorem affineToUnit_affineFromUnit {a b z : ℝ} (hab : a < b) :
    affineToUnit a b (affineFromUnit a b z) = z := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp [affineFromUnit, affineToUnit]
  field_simp [hba]
  ring

/-- Homeomorphism between a nontrivial compact interval $[a, b]$ and $[-1, 1]$. -/
noncomputable def affineIntervalHomeomorph {a b : ℝ} (hab : a < b) :
    Set.Icc a b ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun x := ⟨affineToUnit a b x.1, affineToUnit_mem_Icc hab x.2⟩
  invFun z := ⟨affineFromUnit a b z.1, affineFromUnit_mem_Icc hab z.2⟩
  left_inv x := Subtype.ext (affineFromUnit_affineToUnit hab)
  right_inv z := Subtype.ext (affineToUnit_affineFromUnit hab)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold affineToUnit
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    unfold affineFromUnit
    fun_prop

@[simp]
theorem affineIntervalHomeomorph_apply {a b : ℝ} (hab : a < b) (x : Set.Icc a b) :
    (affineIntervalHomeomorph hab x : ℝ) = affineToUnit a b x.1 :=
  rfl

@[simp]
theorem affineIntervalHomeomorph_symm_apply {a b : ℝ} (hab : a < b) (z : Set.Icc (-1 : ℝ) 1) :
    ((affineIntervalHomeomorph hab).symm z : ℝ) = affineFromUnit a b z.1 :=
  rfl

/-- Flipped soil-depth affine map $x(z) = (Z - 2z) / Z$ mapping $[0, Z]$ onto $[-1, 1]$. -/
noncomputable def soilDepthToUnit (Z z : ℝ) : ℝ :=
  (Z - 2 * z) / Z

theorem soilDepthToUnit_mem_Icc {Z z : ℝ} (hZ : 0 < Z) (hz : z ∈ Set.Icc 0 Z) :
    soilDepthToUnit Z z ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, soilDepthToUnit, le_div_iff₀ hZ, div_le_iff₀ hZ]
  constructor <;> linarith [hz.1, hz.2]

theorem soilDepthToUnit_zero {Z : ℝ} (hZ : 0 < Z) : soilDepthToUnit Z 0 = 1 := by
  simp [soilDepthToUnit, hZ.ne']

theorem soilDepthToUnit_right {Z : ℝ} (hZ : 0 < Z) : soilDepthToUnit Z Z = -1 := by
  rw [soilDepthToUnit]
  field_simp [hZ.ne']
  ring

/-! ### 3. Constitutive Relations, Peridynamic Operator, and Convolution Decomposition -/

/-- Hydraulic potential $H(z) = h_m(u(z)) + z$. -/
def hydraulicPotential (h_m : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  h_m (u z) + z

theorem hydraulicPotential_def (h_m : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) :
    hydraulicPotential h_m u z = h_m (u z) + z :=
  rfl

/-- Flux product $\Lambda(z) = K(u(z)) H(z)$. -/
def fluxProduct (K h_m : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  K (u z) * hydraulicPotential h_m u z

theorem fluxProduct_def (K h_m : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) :
    fluxProduct K h_m u z = K (u z) * hydraulicPotential h_m u z :=
  rfl

/-- Nonlocal peridynamic Richards operator
$\mathcal{L}(u)(z) = \int_{-1}^1 \mathbf{1}_{|z' - z| \le 1} \overline{\varphi}_\delta(z' - z)
\frac{K(u(z)) + K(u(z'))}{2}(H(z') - H(z))\,\mathrm{d}z'$. -/
noncomputable def peridynamicOp (δ : ℝ) (K h_m : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ z' in (-1 : ℝ)..1,
    peridynamicKernel δ (z' - z) *
      ((K (u z) + K (u z')) / 2 * (hydraulicPotential h_m u z' - hydraulicPotential h_m u z))

theorem peridynamicOp_def (δ : ℝ) (K h_m : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) :
    peridynamicOp δ K h_m u z =
      ∫ z' in (-1 : ℝ)..1,
        peridynamicKernel δ (z' - z) *
          ((K (u z) + K (u z')) / 2 * (hydraulicPotential h_m u z' - hydraulicPotential h_m u z)) :=
  rfl

theorem integral_peridynamicKernel_eq_betaConst (δ : ℝ) :
    ∫ z' in (-1 : ℝ)..1, peridynamicKernel δ z' = betaConst δ := by
  rw [betaConst_def]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hz
  exact peridynamicKernel_eq_normalizedInfluence_of_abs_le (abs_le.mpr hz)

theorem peridynamicOp_eq_conv_decomp {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m u : ℝ → ℝ}
    (hK_int : IntervalIntegrable (fun z' ↦ K (u z')) volume (-1) 1)
    (hH_int : IntervalIntegrable (fun z' ↦ hydraulicPotential h_m u z') volume (-1) 1)
    (hΛ_int : IntervalIntegrable (fun z' ↦ fluxProduct K h_m u z') volume (-1) 1)
    (z : ℝ) :
    peridynamicOp δ K h_m u z =
      ((∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * fluxProduct K h_m u z') +
        K (u z) *
          (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * hydraulicPotential h_m u z') -
        hydraulicPotential h_m u z *
          (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * K (u z')) -
        (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z)) * fluxProduct K h_m u z) / 2 := by
  have hker_bd : ∀ z', ‖peridynamicKernel δ (z' - z)‖ ≤ 1 := fun z' ↦ by
    rw [Real.norm_of_nonneg (peridynamicKernel_nonneg hδ₀ _)]
    exact peridynamicKernel_le_one hδ₀ hδ₁.le _
  have hker_meas : StronglyMeasurable (fun z' ↦ peridynamicKernel δ (z' - z)) :=
    ((measurable_peridynamicKernel hδ₀ hδ₁).comp (measurable_id.sub_const z)).stronglyMeasurable
  have hint_const : IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z)) volume (-1) 1 :=
    IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
      hker_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' ↦ by
        simpa [Real.norm_of_nonneg (peridynamicKernel_nonneg hδ₀ _)] using
          peridynamicKernel_le_one hδ₀ hδ₁.le (z' - z))
  have hker_mul : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume (-1) 1 →
      IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z) * f z') volume (-1) 1 := by
    intro f hf
    have h_ae : AEStronglyMeasurable f (volume.restrict (Set.uIoc (-1) 1)) := by
      rw [Set.uIoc_of_le (by norm_num)]
      exact hf.1.aestronglyMeasurable
    exact IntervalIntegrable.mono_fun hf
      (hker_meas.aestronglyMeasurable.mul h_ae)
      (Filter.Eventually.of_forall fun z' ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using hker_bd z'))
  have h1 : IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z) * fluxProduct K h_m u z')
      volume (-1) 1 := hker_mul hΛ_int
  have h2 : IntervalIntegrable
      (fun z' ↦ peridynamicKernel δ (z' - z) * (K (u z) * hydraulicPotential h_m u z'))
      volume (-1) 1 := by
    have heq : (fun z' ↦ peridynamicKernel δ (z' - z) * (K (u z) * hydraulicPotential h_m u z')) =
        fun z' ↦ K (u z) * (peridynamicKernel δ (z' - z) * hydraulicPotential h_m u z') := by
      ext z'; ring
    rw [heq]
    exact (hker_mul hH_int).const_mul _
  have h3 : IntervalIntegrable
      (fun z' ↦ peridynamicKernel δ (z' - z) * (K (u z') * hydraulicPotential h_m u z))
      volume (-1) 1 := by
    have heq : (fun z' ↦ peridynamicKernel δ (z' - z) * (K (u z') * hydraulicPotential h_m u z)) =
        fun z' ↦ hydraulicPotential h_m u z * (peridynamicKernel δ (z' - z) * K (u z')) := by
      ext z'; ring
    rw [heq]
    exact (hker_mul hK_int).const_mul _
  have h4 : IntervalIntegrable
      (fun z' ↦ peridynamicKernel δ (z' - z) * fluxProduct K h_m u z)
      volume (-1) 1 := hint_const.mul_const _
  have h_integrand :
      (fun z' ↦ peridynamicKernel δ (z' - z) *
        ((K (u z) + K (u z')) / 2 * (hydraulicPotential h_m u z' - hydraulicPotential h_m u z))) =
      fun z' ↦ ((peridynamicKernel δ (z' - z) * fluxProduct K h_m u z' +
        peridynamicKernel δ (z' - z) * (K (u z) * hydraulicPotential h_m u z')) -
        peridynamicKernel δ (z' - z) * (K (u z') * hydraulicPotential h_m u z) -
        peridynamicKernel δ (z' - z) * fluxProduct K h_m u z) / 2 := by
    ext z'
    simp only [fluxProduct_def]
    ring
  rw [peridynamicOp_def, h_integrand, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (((h1.add h2).sub h3)) h4,
    intervalIntegral.integral_sub (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2]
  have hi2 : (∫ z' in (-1 : ℝ)..1,
      peridynamicKernel δ (z' - z) * (K (u z) * hydraulicPotential h_m u z')) =
      K (u z) * ∫ z' in (-1 : ℝ)..1,
        peridynamicKernel δ (z' - z) * hydraulicPotential h_m u z' := by
    have heq : (fun z' ↦ peridynamicKernel δ (z' - z) * (K (u z) * hydraulicPotential h_m u z')) =
        fun z' ↦ K (u z) * (peridynamicKernel δ (z' - z) * hydraulicPotential h_m u z') := by
      ext z'; ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hi3 : (∫ z' in (-1 : ℝ)..1,
      peridynamicKernel δ (z' - z) * (K (u z') * hydraulicPotential h_m u z)) =
      hydraulicPotential h_m u z * ∫ z' in (-1 : ℝ)..1,
        peridynamicKernel δ (z' - z) * K (u z') := by
    have heq : (fun z' ↦ peridynamicKernel δ (z' - z) * (K (u z') * hydraulicPotential h_m u z)) =
        fun z' ↦ hydraulicPotential h_m u z * (peridynamicKernel δ (z' - z) * K (u z')) := by
      ext z'; ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hi4 : (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * fluxProduct K h_m u z) =
      (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z)) * fluxProduct K h_m u z :=
    intervalIntegral.integral_mul_const _ _
  rw [hi2, hi3, hi4]

/-! ### 4. $L^2_w([-1, 1])$ Mapping Property (Lemma 3.2) -/

private theorem locallyLipschitz_exists_bound {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ B ≥ 0, ∀ s ∈ Set.Icc (-M) M, |f s| ≤ B := by
  have hcont : Continuous f := hf.continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont.abs.continuousOn
  refine ⟨B, le_trans (abs_nonneg (f 0)) (hB ⟨0, ⟨neg_nonpos.mpr hM, hM⟩, rfl⟩), ?_⟩
  exact fun s hs ↦ hB ⟨s, hs, rfl⟩

private theorem continuous_convolution_kernel {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-1) 1) :
    Continuous (fun z ↦ ∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * g z') := by
  rw [continuous_iff_continuousAt]
  intro z₀
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun z' ↦ |g z'|) ?_ ?_ hg.abs ?_
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    have hker_meas : StronglyMeasurable (fun z' ↦ peridynamicKernel δ (z' - z)) :=
      ((measurable_peridynamicKernel hδ₀ hδ₁).comp (measurable_id.sub_const z)).stronglyMeasurable
    have h_ae : AEStronglyMeasurable g (volume.restrict (Set.uIoc (-1) 1)) := by
      rw [Set.uIoc_of_le (by norm_num)]
      exact hg.1.aestronglyMeasurable
    exact hker_meas.aestronglyMeasurable.mul h_ae
  · refine Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun z' _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (peridynamicKernel_nonneg hδ₀ _)]
    exact peridynamicKernel_le_one hδ₀ hδ₁.le _
  · have h_ae_ne : ∀ᵐ z' ∂volume, z' ≠ z₀ + 1 ∧ z' ≠ z₀ - 1 :=
      (ae_iff.mpr (by simp [measure_singleton])).and (ae_iff.mpr (by simp [measure_singleton]))
    filter_upwards [h_ae_ne] with z' hz' _
    have h_ne1 : |z' - z₀| ≠ 1 := by
      intro h_eq
      rcases abs_eq zero_le_one |>.mp h_eq with hpos | hneg
      · exact hz'.1 (by linarith)
      · exact hz'.2 (by linarith)
    have h_ker_cont : ContinuousAt (fun z ↦ peridynamicKernel δ (z' - z)) z₀ := by
      rcases lt_or_gt_of_ne h_ne1 with hlt | hgt
      · have hopen : IsOpen {z : ℝ | |z' - z| < 1} :=
          isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_id)) continuous_const
        have h_ev : (fun z ↦ peridynamicKernel δ (z' - z)) =ᶠ[𝓝 z₀]
            fun z ↦ normalizedInfluence δ (z' - z) := by
          filter_upwards [hopen.mem_nhds hlt] with z hz
          exact peridynamicKernel_eq_normalizedInfluence_of_abs_le hz.le
        exact ((continuous_normalizedInfluence hδ₀ hδ₁).comp
          (continuous_const.sub continuous_id)).continuousAt.congr h_ev.symm
      · have hopen : IsOpen {z : ℝ | 1 < |z' - z|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id))
        have h_ev : (fun z ↦ peridynamicKernel δ (z' - z)) =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hgt] with z hz
          rw [peridynamicKernel_def, ite_eq_right_iff]
          intro hle
          linarith
        exact continuousAt_const.congr h_ev.symm
    exact h_ker_cont.mul continuousAt_const

private theorem peridynamicOp_aestronglyMeasurable_measureT {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m u : ℝ → ℝ}
    (hK_meas : AEStronglyMeasurable (fun z ↦ K (u z)) (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hh_meas : AEStronglyMeasurable (fun z ↦ h_m (u z)) (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hK_int : IntervalIntegrable (fun z' ↦ K (u z')) volume (-1) 1)
    (hH_int : IntervalIntegrable (fun z' ↦ hydraulicPotential h_m u z') volume (-1) 1)
    (hΛ_int : IntervalIntegrable (fun z' ↦ fluxProduct K h_m u z') volume (-1) 1) :
    AEStronglyMeasurable (peridynamicOp δ K h_m u) Polynomial.Chebyshev.measureT := by
  have h_meas_Icc :
      AEStronglyMeasurable (peridynamicOp δ K h_m u) (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have h1_cont := continuous_convolution_kernel hδ₀ hδ₁ hΛ_int
    have h2_cont := continuous_convolution_kernel hδ₀ hδ₁ hH_int
    have h3_cont := continuous_convolution_kernel hδ₀ hδ₁ hK_int
    have h4_cont : Continuous (fun z ↦ ∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z)) := by
      simpa only [mul_one] using
        continuous_convolution_kernel hδ₀ hδ₁ (intervalIntegrable_const (c := (1 : ℝ)))
    have hH_meas : AEStronglyMeasurable (hydraulicPotential h_m u)
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      hh_meas.add continuous_id.aestronglyMeasurable
    have hΛ_meas : AEStronglyMeasurable (fluxProduct K h_m u)
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      hK_meas.mul hH_meas
    have h_decomp_ae :
        AEStronglyMeasurable
          (fun z ↦
            ((∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * fluxProduct K h_m u z') +
              K (u z) * (∫ z' in (-1 : ℝ)..1,
                peridynamicKernel δ (z' - z) * hydraulicPotential h_m u z') -
              hydraulicPotential h_m u z *
                (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * K (u z')) -
              (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z)) * fluxProduct K h_m u z) / 2)
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
      have hterm1 : AEStronglyMeasurable
          (fun z ↦ (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * fluxProduct K h_m u z') +
            K (u z) * ∫ z' in (-1 : ℝ)..1,
              peridynamicKernel δ (z' - z) * hydraulicPotential h_m u z')
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
        h1_cont.aestronglyMeasurable.add (hK_meas.mul h2_cont.aestronglyMeasurable)
      have hterm2 : AEStronglyMeasurable
          (fun z ↦ hydraulicPotential h_m u z *
            ∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * K (u z'))
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
        hH_meas.mul h3_cont.aestronglyMeasurable
      have hterm3 : AEStronglyMeasurable
          (fun z ↦ (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z)) * fluxProduct K h_m u z)
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
        h4_cont.aestronglyMeasurable.mul hΛ_meas
      exact (((hterm1.sub hterm2).sub hterm3).mul_const (2⁻¹ : ℝ)).congr
        (Filter.Eventually.of_forall fun z ↦ by
          change ((((∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * fluxProduct K h_m u z') +
            K (u z) * ∫ z' in (-1 : ℝ)..1,
              peridynamicKernel δ (z' - z) * hydraulicPotential h_m u z') -
            hydraulicPotential h_m u z *
              ∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * K (u z')) -
            (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z)) * fluxProduct K h_m u z) *
              (2⁻¹ : ℝ) = _
          simp only [div_eq_mul_inv])
    exact h_decomp_ae.congr (Filter.Eventually.of_forall fun z ↦
      (peridynamicOp_eq_conv_decomp hδ₀ hδ₁ hK_int hH_int hΛ_int z).symm)
  rw [TauCeti.chebyshevMeasureT_eq_withDensity]
  exact (h_meas_Icc.mono_set Set.Ioc_subset_Icc_self).mono_ac
    (withDensity_absolutelyContinuous _ _)

private theorem peridynamicOp_abs_le_of_bounds {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {K h_m u : ℝ → ℝ} {B_K B_h : ℝ} (hB_K0 : 0 ≤ B_K)
    (hB_K : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |K (u z)| ≤ B_K)
    (hB_h : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |h_m (u z)| ≤ B_h)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |peridynamicOp δ K h_m u z| ≤ 2 * (B_K * (2 * (B_h + 1))) := by
  rw [peridynamicOp_def]
  have h_int_le :
      ‖∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) *
        ((K (u z) + K (u z')) / 2 *
          (hydraulicPotential h_m u z' - hydraulicPotential h_m u z))‖ ≤
        (B_K * (2 * (B_h + 1))) * |1 - (-1 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z' hz' ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hz'
    have hz'_Icc : z' ∈ Set.Icc (-1 : ℝ) 1 := ⟨hz'.1.le, hz'.2⟩
    have hker : |peridynamicKernel δ (z' - z)| ≤ 1 := by
      rw [abs_of_nonneg (peridynamicKernel_nonneg hδ₀ _)]
      exact peridynamicKernel_le_one hδ₀ hδ₁ _
    have hK_ave : |(K (u z) + K (u z')) / 2| ≤ B_K := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), div_le_iff₀ two_pos]
      calc |K (u z) + K (u z')| ≤ |K (u z)| + |K (u z')| := abs_add_le _ _
        _ ≤ B_K + B_K := add_le_add (hB_K z hz) (hB_K z' hz'_Icc)
        _ = B_K * 2 := by ring
    have hH_diff : |hydraulicPotential h_m u z' - hydraulicPotential h_m u z| ≤
        2 * (B_h + 1) := by
      rw [hydraulicPotential_def, hydraulicPotential_def]
      have hz1 : |h_m (u z') + z'| ≤ B_h + 1 :=
        (abs_add_le _ _).trans (add_le_add (hB_h z' hz'_Icc) (abs_le.mpr hz'_Icc))
      have hz2 : |h_m (u z) + z| ≤ B_h + 1 :=
        (abs_add_le _ _).trans (add_le_add (hB_h z hz) (abs_le.mpr hz))
      calc |(h_m (u z') + z') - (h_m (u z) + z)|
        _ ≤ |h_m (u z') + z'| + |h_m (u z) + z| := abs_sub _ _
        _ ≤ 2 * (B_h + 1) := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |peridynamicKernel δ (z' - z)| * (|(K (u z) + K (u z')) / 2| *
          |hydraulicPotential h_m u z' - hydraulicPotential h_m u z|)
      _ ≤ 1 * (B_K * (2 * (B_h + 1))) :=
          mul_le_mul hker (mul_le_mul hK_ave hH_diff (abs_nonneg _) hB_K0)
            (by positivity) zero_le_one
      _ = B_K * (2 * (B_h + 1)) := one_mul _
  rw [← Real.norm_eq_abs]
  calc ‖∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) *
        ((K (u z) + K (u z')) / 2 *
          (hydraulicPotential h_m u z' - hydraulicPotential h_m u z))‖
    _ ≤ (B_K * (2 * (B_h + 1))) * |1 - (-1 : ℝ)| := h_int_le
    _ = 2 * (B_K * (2 * (B_h + 1))) := by norm_num; ring

private theorem intervalIntegrable_constitutive_bounds {K h_m u : ℝ → ℝ}
    {B_K B_h : ℝ} (hB_K0 : 0 ≤ B_K)
    (hK_meas : AEStronglyMeasurable (fun z ↦ K (u z)) (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hh_meas : AEStronglyMeasurable (fun z ↦ h_m (u z)) (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hB_K : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |K (u z)| ≤ B_K)
    (hB_h : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |h_m (u z)| ≤ B_h) :
    IntervalIntegrable (fun z' ↦ K (u z')) volume (-1) 1 ∧
      IntervalIntegrable (fun z' ↦ hydraulicPotential h_m u z') volume (-1) 1 ∧
      IntervalIntegrable (fun z' ↦ fluxProduct K h_m u z') volume (-1) 1 := by
  have hK_int : IntervalIntegrable (fun z' ↦ K (u z')) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    refine ⟨hK_meas, HasFiniteIntegral.of_bounded (C := B_K) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    simpa [Real.norm_eq_abs] using hB_K z hz
  have hH_int : IntervalIntegrable (fun z' ↦ hydraulicPotential h_m u z') volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    refine ⟨hh_meas.add continuous_id.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := B_h + 1) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [Real.norm_eq_abs, hydraulicPotential_def]
    exact (abs_add_le _ _).trans (add_le_add (hB_h z hz) (abs_le.mpr hz))
  have hΛ_int : IntervalIntegrable (fun z' ↦ fluxProduct K h_m u z') volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    refine ⟨hK_meas.mul (hh_meas.add continuous_id.aestronglyMeasurable),
      HasFiniteIntegral.of_bounded (C := B_K * (B_h + 1)) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [Real.norm_eq_abs, fluxProduct_def, abs_mul, hydraulicPotential_def]
    exact mul_le_mul (hB_K z hz)
      ((abs_add_le _ _).trans (add_le_add (hB_h z hz) (abs_le.mpr hz)))
      (abs_nonneg _) hB_K0
  exact ⟨hK_int, hH_int, hΛ_int⟩

/-- **Lemma 3.2**: if `K` and `h_m` are locally Lipschitz and `u` is
essentially measurable and bounded on `[-1, 1]`, then `peridynamicOp δ K h_m u` belongs to
`L^2_w([-1, 1]) = Lp ℝ 2 Polynomial.Chebyshev.measureT`. -/
theorem memLp_peridynamicOp_measureT {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m : ℝ → ℝ} (hK : LocallyLipschitz K) (hh : LocallyLipschitz h_m)
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hu_bdd : ∃ M, ∀ z ∈ Set.Icc (-1 : ℝ) 1, |u z| ≤ M) :
    MemLp (peridynamicOp δ K h_m u) 2 Polynomial.Chebyshev.measureT := by
  obtain ⟨M₀, hM₀⟩ := hu_bdd
  let M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left 0 M₀
  have hu_M : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |u z| ≤ M :=
    fun z hz ↦ (hM₀ z hz).trans (le_max_right 0 M₀)
  obtain ⟨B_K, hB_K0, hB_K⟩ := locallyLipschitz_exists_bound hK hM_nonneg
  obtain ⟨B_h, hB_h0, hB_h⟩ := locallyLipschitz_exists_bound hh hM_nonneg
  have hK_meas : AEStronglyMeasurable (fun z ↦ K (u z)) (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    hK.continuous.comp_aestronglyMeasurable hu_meas
  have hh_meas :
      AEStronglyMeasurable (fun z ↦ h_m (u z)) (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    hh.continuous.comp_aestronglyMeasurable hu_meas
  obtain ⟨hK_int, hH_int, hΛ_int⟩ := intervalIntegrable_constitutive_bounds hB_K0 hK_meas hh_meas
    (fun w hw ↦ hB_K (u w) (abs_le.mp (hu_M w hw)))
    (fun w hw ↦ hB_h (u w) (abs_le.mp (hu_M w hw)))
  have h_ae_meas := peridynamicOp_aestronglyMeasurable_measureT hδ₀ hδ₁ hK_meas hh_meas
    hK_int hH_int hΛ_int
  refine MemLp.of_bound h_ae_meas (2 * (B_K * (2 * (B_h + 1)))) ?_
  filter_upwards [TauCeti.ae_mem_Icc_measureT] with z hz
  rw [Real.norm_eq_abs]
  exact peridynamicOp_abs_le_of_bounds hδ₀ hδ₁.le hB_K0
    (fun w hw ↦ hB_K (u w) (abs_le.mp (hu_M w hw)))
    (fun w hw ↦ hB_h (u w) (abs_le.mp (hu_M w hw))) hz

/-- Specialization of Lemma 3.2 to functions continuous on `[-1, 1]`. -/
theorem memLp_peridynamicOp_measureT_of_continuousOn {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m : ℝ → ℝ} (hK : LocallyLipschitz K) (hh : LocallyLipschitz h_m)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1)) :
    MemLp (peridynamicOp δ K h_m u) 2 Polynomial.Chebyshev.measureT := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hu.abs
  exact memLp_peridynamicOp_measureT hδ₀ hδ₁ hK hh
    (hu.aestronglyMeasurable measurableSet_Icc) ⟨M, fun z hz ↦ hM ⟨z, hz, rfl⟩⟩

open scoped Polynomial in
/-- Specialization of Lemma 3.2 to polynomials `p : ℝ[X]`. -/
theorem memLp_peridynamicOp_measureT_polynomial {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m : ℝ → ℝ} (hK : LocallyLipschitz K) (hh : LocallyLipschitz h_m) (p : ℝ[X]) :
    MemLp (peridynamicOp δ K h_m fun z ↦ p.eval z) 2 Polynomial.Chebyshev.measureT :=
  memLp_peridynamicOp_measureT_of_continuousOn hδ₀ hδ₁ hK hh p.continuous.continuousOn

/-! ### 5. Bounded Globally Lipschitz Constitutive Laws and `L²_w` Evolution -/

/-- Typeclass capturing bounded, globally Lipschitz constitutive relations `(K, h_m)`. -/
class IsBoundedLipschitzConstitutive (K h_m : ℝ → ℝ) : Prop where
  bdd_K : ∃ M_K ≥ 0, ∀ s, |K s| ≤ M_K
  bdd_hm : ∃ M_h ≥ 0, ∀ s, |h_m s| ≤ M_h
  lip_K : ∃ L_K, LipschitzWith L_K K
  lip_hm : ∃ L_h, LipschitzWith L_h h_m

instance instIsBoundedLipschitzConstitutive_const_arctan (K₀ : ℝ) :
    IsBoundedLipschitzConstitutive (fun _ ↦ K₀) Real.arctan where
  bdd_K := ⟨|K₀|, abs_nonneg _, fun _ ↦ le_rfl⟩
  bdd_hm := ⟨Real.pi / 2, by positivity, fun s ↦ by
    rw [abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan s).le, (Real.arctan_lt_pi_div_two s).le⟩⟩
  lip_K := ⟨0, LipschitzWith.const K₀⟩
  lip_hm := ⟨1, by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun s ↦ ?_
    rw [Real.deriv_arctan, Real.nnNorm_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
    exact NNReal.coe_le_coe.mp (by simpa [one_div] using inv_le_one_of_one_le₀ h1)⟩

instance instIsBoundedLipschitzConstitutive_clamped_arctan (K₀ : ℝ) :
    IsBoundedLipschitzConstitutive (fun s ↦ K₀ + max (-1) (min 1 s)) Real.arctan where
  bdd_K := ⟨|K₀| + 1, by positivity, fun s ↦ by
    have hclamp : |max (-1 : ℝ) (min 1 s)| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    calc |K₀ + max (-1) (min 1 s)| ≤ |K₀| + |max (-1) (min 1 s)| := abs_add_le _ _
      _ ≤ |K₀| + 1 := by linarith⟩
  bdd_hm := (instIsBoundedLipschitzConstitutive_const_arctan K₀).bdd_hm
  lip_K := ⟨1, by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_left_eq_sub]
    have hclamp : LipschitzWith 1 (fun s : ℝ ↦ max (-1 : ℝ) (min 1 s)) :=
      (LipschitzWith.id.const_min 1).const_max (-1)
    simpa [Real.dist_eq] using hclamp.dist_le_mul x y⟩
  lip_hm := (instIsBoundedLipschitzConstitutive_const_arctan K₀).lip_hm

/-- Any `L^2_w([-1, 1])` function maps under `peridynamicOp δ K h_m` into `L^2_w([-1, 1])`
when `(K, h_m)` is bounded and globally Lipschitz. -/
theorem memLp_peridynamicOp_of_boundedLipschitz {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m]
    (u : Lp ℝ 2 Polynomial.Chebyshev.measureT) :
    MemLp (peridynamicOp δ K h_m u) 2 Polynomial.Chebyshev.measureT := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := hKH.bdd_K
  obtain ⟨M_h, hM_h0, hM_h⟩ := hKH.bdd_hm
  obtain ⟨L_K, hL_K⟩ := hKH.lip_K
  obtain ⟨L_h, hL_h⟩ := hKH.lip_hm
  have hu_ae : AEStronglyMeasurable u (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    (Lp.aestronglyMeasurable u).mono_ac TauCeti.volume_restrict_absolutelyContinuous_measureT
  have hu_Icc : AEStronglyMeasurable u (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have h_eq : volume.restrict (Set.Ioc (-1 : ℝ) 1) = volume.restrict (Set.Icc (-1 : ℝ) 1) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc
    rwa [← h_eq]
  have hK_meas : AEStronglyMeasurable (fun z ↦ K (u z)) (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    hL_K.continuous.comp_aestronglyMeasurable hu_Icc
  have hh_meas :
      AEStronglyMeasurable (fun z ↦ h_m (u z)) (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    hL_h.continuous.comp_aestronglyMeasurable hu_Icc
  obtain ⟨hK_int, hH_int, hΛ_int⟩ := intervalIntegrable_constitutive_bounds hM_K0 hK_meas hh_meas
    (fun w _ ↦ hM_K (u w)) (fun w _ ↦ hM_h (u w))
  have h_ae_meas := peridynamicOp_aestronglyMeasurable_measureT hδ₀ hδ₁ hK_meas hh_meas
    hK_int hH_int hΛ_int
  refine MemLp.of_bound h_ae_meas (2 * (M_K * (2 * (M_h + 1)))) ?_
  filter_upwards [TauCeti.ae_mem_Icc_measureT] with z hz
  rw [Real.norm_eq_abs]
  exact peridynamicOp_abs_le_of_bounds hδ₀ hδ₁.le hM_K0
    (fun w _ ↦ hM_K (u w)) (fun w _ ↦ hM_h (u w)) hz

/-- Lifted peridynamic operator acting on `L²_w([-1, 1]) = Lp ℝ 2 Polynomial.Chebyshev.measureT`. -/
noncomputable def peridynamicOpL2 (δ : ℝ) (K h_m : ℝ → ℝ)
    [IsBoundedLipschitzConstitutive K h_m] :
    Lp ℝ 2 Polynomial.Chebyshev.measureT → Lp ℝ 2 Polynomial.Chebyshev.measureT :=
  fun u ↦
    if hδ : 0 < δ ∧ δ < 1 then
      (memLp_peridynamicOp_of_boundedLipschitz hδ.1 hδ.2 K h_m u).toLp _
    else 0

theorem coeFn_peridynamicOpL2 {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    (u : Lp ℝ 2 Polynomial.Chebyshev.measureT) :
    ⇑(peridynamicOpL2 δ K h_m u) =ᵐ[Polynomial.Chebyshev.measureT] peridynamicOp δ K h_m u := by
  rw [peridynamicOpL2, dite_eq_left ⟨hδ₀, hδ₁⟩]
  exact MemLp.coeFn_toLp _

/-- Uniform `L²_w` boundedness of `peridynamicOpL2`. -/
theorem exists_norm_peridynamicOpL2_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m] :
    ∃ C ≥ 0, ∀ u : Lp ℝ 2 Polynomial.Chebyshev.measureT, ‖peridynamicOpL2 δ K h_m u‖ ≤ C := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := hKH.bdd_K
  obtain ⟨M_h, hM_h0, hM_h⟩ := hKH.bdd_hm
  let B : ℝ := 2 * (M_K * (2 * (M_h + 1)))
  have hB0 : 0 ≤ B := by positivity
  refine ⟨((measureUnivNNReal Polynomial.Chebyshev.measureT : ℝ) ^ (1 / 2 : ℝ)) * B,
    by positivity, fun u ↦ ?_⟩
  have h_ae : ∀ᵐ z ∂Polynomial.Chebyshev.measureT, ‖peridynamicOpL2 δ K h_m u z‖ ≤ B := by
    filter_upwards [coeFn_peridynamicOpL2 hδ₀ hδ₁ K h_m u, TauCeti.ae_mem_Icc_measureT] with
      z hz hIcc
    rw [hz, Real.norm_eq_abs]
    exact peridynamicOp_abs_le_of_bounds hδ₀ hδ₁.le hM_K0
      (fun w _ ↦ hM_K (u w)) (fun w _ ↦ hM_h (u w)) hIcc
  exact (Lp.norm_le_of_ae_bound hB0 h_ae).trans_eq (by
    rw [ENNReal.toReal_ofNat]
    norm_num)

private theorem peridynamicOp_pointwise_sub_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {K h_m : ℝ → ℝ} {M_K M_h L_K L_h : ℝ}
    (hM_K0 : 0 ≤ M_K) (hM_K : ∀ s, |K s| ≤ M_K)
    (hM_h0 : 0 ≤ M_h) (hM_h : ∀ s, |h_m s| ≤ M_h)
    (hL_K0 : 0 ≤ L_K) (hL_K : ∀ x y, |K x - K y| ≤ L_K * |x - y|)
    (hL_h0 : 0 ≤ L_h) (hL_h : ∀ x y, |h_m x - h_m y| ≤ L_h * |x - y|)
    {u v : ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (huv_int : IntervalIntegrable (fun z' ↦ |u z' - v z'|) volume (-1) 1)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |peridynamicOp δ K h_m u z - peridynamicOp δ K h_m v z| ≤
      (2 * L_K * (M_h + 1) + 2 * M_K * L_h) * |u z - v z| +
        (L_K * (M_h + 1) + M_K * L_h) * ∫ z' in (-1 : ℝ)..1, |u z' - v z'| := by
  let A : ℝ := L_K * (M_h + 1) + M_K * L_h
  have hA0 : 0 ≤ A := by positivity
  have hker_le : ∀ z', |peridynamicKernel δ (z' - z)| ≤ 1 := fun z' ↦ by
    rw [abs_of_nonneg (peridynamicKernel_nonneg hδ₀ _)]
    exact peridynamicKernel_le_one hδ₀ hδ₁ _
  have hK_ave_le : ∀ (w : ℝ → ℝ) (z' : ℝ), |(K (w z) + K (w z')) / 2| ≤ M_K := fun w z' ↦ by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), div_le_iff₀ two_pos]
    calc |K (w z) + K (w z')| ≤ |K (w z)| + |K (w z')| := abs_add_le _ _
      _ ≤ M_K * 2 := by linarith [hM_K (w z), hM_K (w z')]
  have hH_diff_le : ∀ w, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
      |hydraulicPotential h_m w z' - hydraulicPotential h_m w z| ≤ 2 * (M_h + 1) :=
    fun w z' hz' ↦ by
      rw [hydraulicPotential_def, hydraulicPotential_def]
      calc |(h_m (w z') + z') - (h_m (w z) + z)|
        _ ≤ |h_m (w z') + z'| + |h_m (w z) + z| := abs_sub _ _
        _ ≤ (|h_m (w z')| + |z'|) + (|h_m (w z)| + |z|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ ≤ 2 * (M_h + 1) := by linarith [hM_h (w z'), hM_h (w z), abs_le.mpr hz', abs_le.mpr hz]
  have h_integrand_le : ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
      |peridynamicKernel δ (z' - z) *
        ((K (u z) + K (u z')) / 2 * (hydraulicPotential h_m u z' - hydraulicPotential h_m u z)) -
       peridynamicKernel δ (z' - z) *
        ((K (v z) + K (v z')) / 2 * (hydraulicPotential h_m v z' - hydraulicPotential h_m v z))| ≤
        A * |u z - v z| + A * |u z' - v z'| := by
    intro z' hz'
    have hK_diff : |(K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2| ≤
        (L_K / 2) * (|u z - v z| + |u z' - v z'|) := by
      have heq : (K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2 =
          ((K (u z) - K (v z)) + (K (u z') - K (v z'))) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), div_le_iff₀ two_pos]
      calc |(K (u z) - K (v z)) + (K (u z') - K (v z'))|
        _ ≤ |K (u z) - K (v z)| + |K (u z') - K (v z')| := abs_add_le _ _
        _ ≤ L_K * |u z - v z| + L_K * |u z' - v z'| := add_le_add (hL_K _ _) (hL_K _ _)
        _ = (L_K / 2) * (|u z - v z| + |u z' - v z'|) * 2 := by ring
    have hH_diff :
        |(hydraulicPotential h_m u z' - hydraulicPotential h_m u z) -
          (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)| ≤
          L_h * (|u z - v z| + |u z' - v z'|) := by
      have heq : (hydraulicPotential h_m u z' - hydraulicPotential h_m u z) -
          (hydraulicPotential h_m v z' - hydraulicPotential h_m v z) =
          (h_m (u z') - h_m (v z')) - (h_m (u z) - h_m (v z)) := by
        simp only [hydraulicPotential_def]; ring
      rw [heq]
      calc |(h_m (u z') - h_m (v z')) - (h_m (u z) - h_m (v z))|
        _ ≤ |h_m (u z') - h_m (v z')| + |h_m (u z) - h_m (v z)| := abs_sub _ _
        _ ≤ L_h * |u z' - v z'| + L_h * |u z - v z| := add_le_add (hL_h _ _) (hL_h _ _)
        _ = L_h * (|u z - v z| + |u z' - v z'|) := by ring
    have hfactor :
        peridynamicKernel δ (z' - z) *
          ((K (u z) + K (u z')) / 2 * (hydraulicPotential h_m u z' - hydraulicPotential h_m u z)) -
        peridynamicKernel δ (z' - z) *
          ((K (v z) + K (v z')) / 2 * (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)) =
        peridynamicKernel δ (z' - z) *
          (((K (u z) + K (u z')) / 2) *
            ((hydraulicPotential h_m u z' - hydraulicPotential h_m u z) -
              (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)) +
           ((K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2) *
            (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)) := by ring
    rw [hfactor, abs_mul]
    have h_inner_le :
        |((K (u z) + K (u z')) / 2) *
            ((hydraulicPotential h_m u z' - hydraulicPotential h_m u z) -
              (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)) +
          ((K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2) *
            (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)| ≤
          A * |u z - v z| + A * |u z' - v z'| := by
      calc |((K (u z) + K (u z')) / 2) *
              ((hydraulicPotential h_m u z' - hydraulicPotential h_m u z) -
                (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)) +
            ((K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2) *
              (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)|
        _ ≤ |((K (u z) + K (u z')) / 2) *
              ((hydraulicPotential h_m u z' - hydraulicPotential h_m u z) -
                (hydraulicPotential h_m v z' - hydraulicPotential h_m v z))| +
            |((K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2) *
              (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)| := abs_add_le _ _
        _ = |(K (u z) + K (u z')) / 2| *
              |(hydraulicPotential h_m u z' - hydraulicPotential h_m u z) -
                (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)| +
            |(K (u z) + K (u z')) / 2 - (K (v z) + K (v z')) / 2| *
              |hydraulicPotential h_m v z' - hydraulicPotential h_m v z| := by
              rw [abs_mul, abs_mul]
        _ ≤ M_K * (L_h * (|u z - v z| + |u z' - v z'|)) +
            ((L_K / 2) * (|u z - v z| + |u z' - v z'|)) * (2 * (M_h + 1)) :=
            add_le_add (mul_le_mul (hK_ave_le u z') hH_diff (abs_nonneg _) hM_K0)
              (mul_le_mul hK_diff (hH_diff_le v z' hz') (abs_nonneg _) (by positivity))
        _ = A * |u z - v z| + A * |u z' - v z'| := by dsimp only [A]; ring
    exact (mul_le_mul (hker_le z') h_inner_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hint_fn : ∀ {w : ℝ → ℝ}, AEStronglyMeasurable w (volume.restrict (Set.Icc (-1 : ℝ) 1)) →
      IntervalIntegrable (fun z' ↦ peridynamicKernel δ (z' - z) *
        ((K (w z) + K (w z')) / 2 *
          (hydraulicPotential h_m w z' - hydraulicPotential h_m w z))) volume (-1) 1 := by
    intro w hw_meas
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    have h_lip_cont : ∀ {φ : ℝ → ℝ} {L : ℝ}, 0 ≤ L → (∀ x y, |φ x - φ y| ≤ L * |x - y|) →
        Continuous φ := fun {φ L} hL hφ ↦
      continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ by
        refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
        calc dist (φ y) (φ x) = |φ y - φ x| := Real.dist_eq _ _
          _ ≤ L * |y - x| := hφ y x
          _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = (L + 1) * dist y x := by rw [Real.dist_eq]
          _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
    have hker_meas : Measurable (fun z' ↦ peridynamicKernel δ (z' - z)) := by
      have hset : MeasurableSet {x : ℝ | |x| ≤ 1} :=
        measurableSet_le continuous_abs.measurable measurable_const
      have h_norm : Measurable (normalizedInfluence δ) := by
        rw [show normalizedInfluence δ = fun x ↦ distributedInfluence δ x / |x| from
          funext (normalizedInfluence_def δ)]
        exact (continuous_distributedInfluence hδ₀).measurable.div continuous_abs.measurable
      exact (Measurable.ite hset h_norm measurable_const).comp (measurable_id.sub_const z)
    have hKw := (h_lip_cont hL_K0 hL_K).comp_aestronglyMeasurable hw_meas
    have hHw := ((h_lip_cont hL_h0 hL_h).comp_aestronglyMeasurable hw_meas).add
      continuous_id.aestronglyMeasurable
    have h_avg : AEStronglyMeasurable (fun z' ↦ (K (w z) + K (w z')) / 2)
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (((aestronglyMeasurable_const (b := K (w z))).add hKw).mul_const (2⁻¹ : ℝ)).congr
        (Filter.Eventually.of_forall fun z' ↦ by
          change (K (w z) + K (w z')) * (2⁻¹ : ℝ) = (K (w z) + K (w z')) / 2
          simp only [div_eq_mul_inv])
    refine ⟨hker_meas.aestronglyMeasurable.mul (h_avg.mul (hHw.sub aestronglyMeasurable_const)),
      HasFiniteIntegral.of_bounded (C := M_K * (2 * (M_h + 1))) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z' hz'
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |peridynamicKernel δ (z' - z)| * (|(K (w z) + K (w z')) / 2| *
          |hydraulicPotential h_m w z' - hydraulicPotential h_m w z|)
      _ ≤ 1 * (M_K * (2 * (M_h + 1))) :=
          mul_le_mul (hker_le z') (mul_le_mul (hK_ave_le w z') (hH_diff_le w z' hz')
            (abs_nonneg _) hM_K0) (by positivity) zero_le_one
      _ = M_K * (2 * (M_h + 1)) := one_mul _
  have hint_u := hint_fn hu_meas
  have hint_v := hint_fn hv_meas
  rw [peridynamicOp_def, peridynamicOp_def, ← intervalIntegral.integral_sub hint_u hint_v]
  calc |∫ z' in (-1 : ℝ)..1,
        (peridynamicKernel δ (z' - z) *
          ((K (u z) + K (u z')) / 2 * (hydraulicPotential h_m u z' - hydraulicPotential h_m u z)) -
         peridynamicKernel δ (z' - z) *
          ((K (v z) + K (v z')) / 2 * (hydraulicPotential h_m v z' - hydraulicPotential h_m v z)))|
    _ ≤ ∫ z' in (-1 : ℝ)..1,
        |peridynamicKernel δ (z' - z) *
          ((K (u z) + K (u z')) / 2 * (hydraulicPotential h_m u z' - hydraulicPotential h_m u z)) -
         peridynamicKernel δ (z' - z) *
          ((K (v z) + K (v z')) / 2 *
            (hydraulicPotential h_m v z' - hydraulicPotential h_m v z))| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ z' in (-1 : ℝ)..1, (A * |u z - v z| + A * |u z' - v z'|) :=
        intervalIntegral.integral_mono_on (by norm_num) (hint_u.sub hint_v).abs
          (intervalIntegrable_const.add (huv_int.const_mul A)) h_integrand_le
    _ = 2 * A * |u z - v z| + A * ∫ z' in (-1 : ℝ)..1, |u z' - v z'| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (huv_int.const_mul A),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
        ring
    _ = (2 * L_K * (M_h + 1) + 2 * M_K * L_h) * |u z - v z| +
          (L_K * (M_h + 1) + M_K * L_h) * ∫ z' in (-1 : ℝ)..1, |u z' - v z'| := by
        dsimp only [A]; ring

open scoped RealInnerProductSpace in
/-- Global `L²_w` Lipschitz continuity of `peridynamicOpL2`. -/
theorem exists_lipschitzWith_peridynamicOpL2 {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m] :
    ∃ L : ℝ≥0, LipschitzWith L (peridynamicOpL2 δ K h_m) := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := hKH.bdd_K
  obtain ⟨M_h, hM_h0, hM_h⟩ := hKH.bdd_hm
  obtain ⟨L_K, hL_K⟩ := hKH.lip_K
  obtain ⟨L_h, hL_h⟩ := hKH.lip_hm
  let A : ℝ := (L_K : ℝ) * (M_h + 1) + M_K * (L_h : ℝ)
  have hA0 : 0 ≤ A := by positivity
  let C_tot : ℝ := 2 * A + Real.sqrt (Real.pi * 2) * A
  have hC_tot0 : 0 ≤ C_tot := by positivity
  refine ⟨⟨C_tot, hC_tot0⟩, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have h_ae_diff : ∀ᵐ x ∂Polynomial.Chebyshev.measureT, (u - v) x = u x - v x := Lp.coeFn_sub u v
  have huv_Icc : ∀ {w : Lp ℝ 2 Polynomial.Chebyshev.measureT},
      AEStronglyMeasurable w (volume.restrict (Set.Icc (-1 : ℝ) 1)) := fun {w} ↦ by
    have h1 := (Lp.aestronglyMeasurable w).mono_ac
      TauCeti.volume_restrict_absolutelyContinuous_measureT
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have huv_mem_T : MemLp (fun z' ↦ |u z' - v z'|) 2 Polynomial.Chebyshev.measureT := by
    refine ((Lp.memLp (u - v)).norm).ae_eq ?_
    filter_upwards [h_ae_diff] with z' hz'; rw [hz', Real.norm_eq_abs]
  have h_int_sq : ∫ z', (u z' - v z') ^ 2 ∂Polynomial.Chebyshev.measureT = ‖u - v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h_ae_diff] with x hx; rw [hx, Real.inner_apply]; ring
  let f_diff : ℝ → ℝ := fun z' ↦ (u z' - v z') ^ 2
  have h_sq_T_int : Integrable f_diff Polynomial.Chebyshev.measureT := by
    simpa [f_diff, sq_abs] using huv_mem_T.integrable_sq
  have h_w_int : Integrable (fun z' ↦ √(1 - z' ^ 2)⁻¹ * f_diff z')
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    have h1 : Integrable f_diff ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (√(1 - x ^ 2)⁻¹)) := by
      rwa [← TauCeti.chebyshevMeasureT_eq_withDensity]
    have h2 := (integrable_withDensity_iff_integrable_smul'
      TauCeti.measurable_chebyshevWeight.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
    refine h2.congr (Filter.Eventually.of_forall fun z' ↦ by simp [smul_eq_mul])
  have h_sqrt_ae : ∀ᵐ z' ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)), 1 ≤ √(1 - z' ^ 2)⁻¹ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z' hz'
    exact (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt
      ((one_le_inv₀ (by nlinarith [hz'.1, hz'.2])).mpr (by nlinarith [sq_nonneg z'])))
  have huv_Ioc_sq : IntegrableOn f_diff (Set.Ioc (-1 : ℝ) 1) volume := by
    refine h_w_int.mono' ((huv_Icc.sub huv_Icc).pow 2 |>.mono_set Set.Ioc_subset_Icc_self) ?_
    filter_upwards [h_sqrt_ae] with z' hsqrt_ge
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc f_diff z' = 1 * f_diff z' := (one_mul _).symm
      _ ≤ √(1 - z' ^ 2)⁻¹ * f_diff z' := mul_le_mul_of_nonneg_right hsqrt_ge (sq_nonneg _)
  have huv_L2_le : ∫ z' in (-1 : ℝ)..1, f_diff z' ≤ ‖u - v‖ ^ 2 := by
    have h_int_w : ∫ z', f_diff z' ∂Polynomial.Chebyshev.measureT =
        ∫ z' in Set.Ioc (-1 : ℝ) 1, √(1 - z' ^ 2)⁻¹ * f_diff z' := by
      rw [TauCeti.chebyshevMeasureT_eq_withDensity,
        integral_withDensity_eq_integral_toReal_smul
          TauCeti.measurable_chebyshevWeight.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ by simp [smul_eq_mul])
    rw [← h_int_sq, h_int_w, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine integral_mono_ae huv_Ioc_sq h_w_int ?_
    filter_upwards [h_sqrt_ae] with z' hsqrt_ge
    simpa [f_diff] using mul_le_mul_of_nonneg_right hsqrt_ge (sq_nonneg (u z' - v z'))
  have huv_abs_Ioc : IntegrableOn (fun z' ↦ |u z' - v z'|) (Set.Ioc (-1 : ℝ) 1) volume := by
    have h_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (-1 : ℝ) 1) volume :=
      integrableOn_const (by norm_num)
    refine (h_one.add huv_Ioc_sq).mono' (continuous_abs.comp_aestronglyMeasurable
      (huv_Icc.sub huv_Icc) |>.mono_set Set.Ioc_subset_Icc_self) ?_
    filter_upwards with z'
    rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
    dsimp only [f_diff]; nlinarith [abs_nonneg (u z' - v z'), sq_abs (u z' - v z')]
  have huv_int : IntervalIntegrable (fun z' ↦ |u z' - v z'|) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr huv_abs_Ioc
  have huv_int_le : ∫ z' in (-1 : ℝ)..1, |u z' - v z'| ≤ Real.sqrt 2 * ‖u - v‖ := by
    have h_abs_memLp : MemLp (fun z' ↦ |u z' - v z'|) (ENNReal.ofReal 2)
        (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
      have h_meas_abs : AEStronglyMeasurable (fun z' ↦ |u z' - v z'|)
          (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
        (continuous_abs.comp_aestronglyMeasurable
          ((huv_Icc (w := u)).sub (huv_Icc (w := v)))).mono_set Set.Ioc_subset_Icc_self
      simpa using (memLp_two_iff_integrable_sq h_meas_abs).mpr
        (huv_Ioc_sq.congr_fun (fun z' _ ↦ by simp [f_diff, sq_abs]) measurableSet_Ioc)
    have h_inner_cs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := volume.restrict (Set.Ioc (-1 : ℝ) 1)) (Real.HolderConjugate.two_two)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (memLp_const 1) h_abs_memLp
    have h_pow : ∫ z' in (-1 : ℝ)..1, |u z' - v z'| ≤
        Real.sqrt 2 * Real.sqrt (∫ z' in (-1 : ℝ)..1, f_diff z') := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have h1 : (∫ x in Set.Ioc (-1 : ℝ) 1, (1 : ℝ) ^ (2 : ℝ)) = 2 := by simp; norm_num
      have h2 : ∫ a in Set.Ioc (-1 : ℝ) 1, |u a - v a| ^ (2 : ℝ) =
          ∫ z' in Set.Ioc (-1 : ℝ) 1, f_diff z' :=
        integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ by simp [f_diff, sq_abs])
      rw [h1, h2] at h_inner_cs
      simpa [one_mul, Real.sqrt_eq_rpow] using h_inner_cs
    calc ∫ z' in (-1 : ℝ)..1, |u z' - v z'|
      _ ≤ Real.sqrt 2 * Real.sqrt (∫ z' in (-1 : ℝ)..1, f_diff z') := h_pow
      _ ≤ Real.sqrt 2 * Real.sqrt (‖u - v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv_L2_le) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * ‖u - v‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  let I_diff : ℝ := ∫ z' in (-1 : ℝ)..1, |u z' - v z'|
  have hI_diff_nonneg : 0 ≤ I_diff :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _
  have h_ae_op : ∀ᵐ z ∂Polynomial.Chebyshev.measureT,
      ‖(peridynamicOpL2 δ K h_m u - peridynamicOpL2 δ K h_m v) z‖ ≤
        (2 * A) * |(u - v) z| + A * I_diff := by
    filter_upwards [Lp.coeFn_sub (peridynamicOpL2 δ K h_m u) (peridynamicOpL2 δ K h_m v),
      coeFn_peridynamicOpL2 hδ₀ hδ₁ K h_m u, coeFn_peridynamicOpL2 hδ₀ hδ₁ K h_m v,
      h_ae_diff, TauCeti.ae_mem_Icc_measureT] with z hsub hu_op hv_op huv_z hzIcc
    rw [hsub, Pi.sub_apply, hu_op, hv_op, Real.norm_eq_abs, huv_z]
    have hpt := peridynamicOp_pointwise_sub_le hδ₀ hδ₁.le hM_K0 hM_K hM_h0 hM_h
      L_K.coe_nonneg (fun x y ↦ by simpa [Real.dist_eq] using hL_K.dist_le_mul x y)
      L_h.coe_nonneg (fun x y ↦ by simpa [Real.dist_eq] using hL_h.dist_le_mul x y)
      huv_Icc huv_Icc huv_int hzIcc
    refine hpt.trans_eq ?_; dsimp only [A, I_diff]; ring
  let g_abs : Lp ℝ 2 Polynomial.Chebyshev.measureT := huv_mem_T.toLp _
  have hg_abs_norm : ‖g_abs‖ = ‖u - v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae huv_mem_T.aestronglyMeasurable (Lp.aestronglyMeasurable _) ?_
    filter_upwards [h_ae_diff] with z hz; rw [Real.norm_eq_abs, Real.norm_eq_abs, hz, abs_abs]
  have h_const_mem : MemLp (fun _ : ℝ ↦ A * I_diff) 2 Polynomial.Chebyshev.measureT :=
    memLp_const _
  let g_const : Lp ℝ 2 Polynomial.Chebyshev.measureT := h_const_mem.toLp _
  have h_const_norm : ‖g_const‖ = Real.sqrt Real.pi * (A * I_diff) := by
    rw [Lp.norm_toLp, MeasureTheory.eLpNorm_const (c := A * I_diff) two_ne_zero
      TauCeti.chebyshevMeasureT_ne_zero, TauCeti.chebyshevMeasureT_univ]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [Real.eNorm_of_nonneg (mul_nonneg hA0 hI_diff_nonneg), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hA0 hI_diff_nonneg), ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal Real.pi_pos.le, Real.sqrt_eq_rpow, mul_comm]; norm_num
  let g_rhs : Lp ℝ 2 Polynomial.Chebyshev.measureT := (2 * A) • g_abs + g_const
  have h_le_rhs : ‖peridynamicOpL2 δ K h_m u - peridynamicOpL2 δ K h_m v‖ ≤ ‖g_rhs‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h_ae_op, h_ae_diff, MemLp.coeFn_toLp huv_mem_T,
      MemLp.coeFn_toLp h_const_mem, Lp.coeFn_smul (2 * A) g_abs,
      Lp.coeFn_add ((2 * A) • g_abs) g_const] with z hz huv_z hga hgc hsmul hadd
    have hrhs_val : g_rhs z = (2 * A) * |u z - v z| + A * I_diff := by
      dsimp only [g_rhs]; rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hga, hgc]
    rw [hrhs_val, Real.norm_of_nonneg (add_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
      (mul_nonneg hA0 hI_diff_nonneg))]
    rwa [huv_z] at hz
  have hrhs_norm : ‖g_rhs‖ ≤ (2 * A) * ‖u - v‖ + Real.sqrt Real.pi * (A * I_diff) := by
    calc ‖g_rhs‖ ≤ ‖(2 * A) • g_abs‖ + ‖g_const‖ := norm_add_le _ _
      _ = (2 * A) * ‖u - v‖ + Real.sqrt Real.pi * (A * I_diff) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hg_abs_norm, h_const_norm]
  calc ‖peridynamicOpL2 δ K h_m u - peridynamicOpL2 δ K h_m v‖
    _ ≤ (2 * A) * ‖u - v‖ + Real.sqrt Real.pi * (A * I_diff) := h_le_rhs.trans hrhs_norm
    _ ≤ (2 * A) * ‖u - v‖ + Real.sqrt Real.pi * (A * (Real.sqrt 2 * ‖u - v‖)) := by gcongr
    _ = C_tot * ‖u - v‖ := by dsimp only [C_tot]; rw [Real.sqrt_mul Real.pi_pos.le]; ring

/-- Strong `L²_w([-1, 1])` solution predicate for the continuous peridynamic Richards evolution
`\eqref{eq:model}` on `[0, T]`. -/
def IsStrongL2Solution (δ T : ℝ) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    (S θ₀ : Lp ℝ 2 Polynomial.Chebyshev.measureT)
    (θ : ℝ → Lp ℝ 2 Polynomial.Chebyshev.measureT) : Prop :=
  θ 0 = θ₀ ∧ ContinuousOn θ (Set.Icc 0 T) ∧
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt θ (peridynamicOpL2 δ K h_m (θ t) + S) (Set.Icc 0 T) t

theorem isStrongL2Solution_iff (δ T : ℝ) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    (S θ₀ : Lp ℝ 2 Polynomial.Chebyshev.measureT)
    (θ : ℝ → Lp ℝ 2 Polynomial.Chebyshev.measureT) :
    IsStrongL2Solution δ T K h_m S θ₀ θ ↔ θ 0 = θ₀ ∧ ContinuousOn θ (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt θ (peridynamicOpL2 δ K h_m (θ t) + S) (Set.Icc 0 T) t :=
  Iff.rfl

private theorem hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ} (ht : t ∈ Set.Ico a b) {g : ℝ → E} {g' : E}
    (hg : HasDerivWithinAt g g' (Set.Icc a b) t) : HasDerivWithinAt g g' (Set.Ici t) t := by
  have hmem : Set.Icc a b ∈ 𝓝[Set.Ioi t] t := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Iio b, Iio_mem_nhds ht.2, ?_⟩
    exact fun x ⟨hxb, htx⟩ ↦ ⟨le_trans ht.1 htx.le, hxb.le⟩
  exact (hg.mono_of_mem_nhdsWithin hmem).Ici_of_Ioi

private theorem picard_global_existsUnique_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T C_bd : ℝ} (hT : 0 < T) (hC_bd0 : 0 ≤ C_bd)
    {L_lip : ℝ≥0} {op : E → E} (h_bd : ∀ u : E, ‖op u‖ ≤ C_bd)
    (h_lip : LipschitzWith L_lip op) (S θ₀ : E) :
    ∃! θ : C(Set.Icc 0 T, E),
      θ ⟨0, ⟨le_rfl, hT.le⟩⟩ = θ₀ ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
        HasDerivWithinAt (fun τ ↦ θ (Set.projIcc 0 T hT.le τ)) (op (θ ⟨t, ht⟩) + S)
          (Set.Icc 0 T) t := by
  let f : ℝ → E → E := fun _ u ↦ op u + S
  let L_rhs : ℝ≥0 := ⟨C_bd + ‖S‖, by positivity⟩
  let a : ℝ≥0 := ⟨(C_bd + ‖S‖) * T, by positivity⟩
  have hpl : IsPicardLindelof f (⟨0, ⟨le_rfl, hT.le⟩⟩ : Set.Icc 0 T) θ₀ a 0 L_rhs L_lip :=
    { lipschitzOnWith := fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
        simpa [f, dist_eq_norm] using h_lip.dist_le_mul u v
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ u _ ↦
        (norm_add_le (op u) S).trans (add_le_add (h_bd u) le_rfl)
      mul_max_le := by
        change (L_rhs : ℝ) * max (T - 0) (0 - 0) ≤ (a : ℝ) - 0
        simp only [sub_zero, max_eq_left hT.le, L_rhs, a]; rfl }
  obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα_cont : ContinuousOn α (Set.Icc 0 T) :=
    HasDerivWithinAt.continuousOn fun t ht ↦ hα_deriv t ht
  let θ_sol : C(Set.Icc 0 T, E) :=
    ⟨fun t ↦ α t.1, continuousOn_iff_continuous_domRestrict.mp hα_cont⟩
  have heq : Set.EqOn (fun τ ↦ θ_sol (Set.projIcc 0 T hT.le τ)) α (Set.Icc 0 T) := fun τ hτ ↦ by
    change α (Set.projIcc 0 T hT.le τ : Set.Icc 0 T).1 = α τ
    rw [Set.projIcc_of_mem hT.le hτ]
  refine ⟨θ_sol, ⟨hα0, fun t ht ↦ ((hα_deriv t ht).congr heq (heq ht)).congr_deriv rfl⟩,
    fun ψ ⟨hψ0, hψ_deriv⟩ ↦ ?_⟩
  ext1 t
  have hψ_ext : Set.EqOn (fun τ ↦ ψ (Set.projIcc 0 T hT.le τ))
      (fun τ ↦ θ_sol (Set.projIcc 0 T hT.le τ)) (Set.Icc 0 T) := by
    refine ODE_solution_unique (v := f) (K := L_lip) (a := 0) (b := T)
      (fun _ ↦ LipschitzWith.of_dist_le_mul fun u v ↦ by
        simpa [f, dist_eq_norm] using h_lip.dist_le_mul u v)
      (ψ.continuous.comp continuous_projIcc).continuousOn
      (fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hτ
        simpa only [f, Set.projIcc_of_mem hT.le hτ_Icc] using
          hasDerivWithinAt_Ici_of_Icc hτ (hψ_deriv τ hτ_Icc))
      (θ_sol.continuous.comp continuous_projIcc).continuousOn
      (fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hτ
        have hd := ((hα_deriv τ hτ_Icc).congr heq (heq hτ_Icc)).congr_deriv
          (by change op (α τ) + S = f τ (θ_sol (Set.projIcc 0 T hT.le τ))
              rw [Set.projIcc_of_mem hT.le hτ_Icc]; rfl)
        exact hasDerivWithinAt_Ici_of_Icc hτ hd)
      (by rw [Set.projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩, hψ0]; exact hα0.symm)
  simpa [Set.projIcc_of_mem hT.le t.2] using hψ_ext t.2

/-- Global existence and uniqueness on `[0, T]` of strong `L^2_w([-1, 1])` solutions to
`\eqref{eq:model}` when `(K, h_m)` is bounded and globally Lipschitz (`0 < δ < 1`, `0 < T`). -/
theorem existsUnique_strongL2Solution {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m]
    (S θ₀ : Lp ℝ 2 Polynomial.Chebyshev.measureT) :
    ∃! θ : C(Set.Icc 0 T, Lp ℝ 2 Polynomial.Chebyshev.measureT),
      θ ⟨0, ⟨le_rfl, hT.le⟩⟩ = θ₀ ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
        HasDerivWithinAt (fun τ ↦ θ (Set.projIcc 0 T hT.le τ))
          (peridynamicOpL2 δ K h_m (θ ⟨t, ht⟩) + S) (Set.Icc 0 T) t := by
  obtain ⟨C_bd, hC_bd0, hC_bd⟩ := exists_norm_peridynamicOpL2_le hδ₀ hδ₁ K h_m
  obtain ⟨L_lip, hL_lip⟩ := exists_lipschitzWith_peridynamicOpL2 hδ₀ hδ₁ K h_m
  exact picard_global_existsUnique_on_Icc hT hC_bd0 hC_bd hL_lip S θ₀

/-! ### 6. Continuity on `C([-1, 1], ℝ)` and Classical Continuous Evolutions -/

/-- Continuity of `peridynamicOp δ K h_m u` on `[-1, 1]` for continuous `u`. -/
theorem continuousOn_peridynamicOp {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m : ℝ → ℝ} (hK : Continuous K) (hh : Continuous h_m)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (-1 : ℝ) 1)) :
    ContinuousOn (peridynamicOp δ K h_m u) (Set.Icc (-1 : ℝ) 1) := by
  have hK_int : IntervalIntegrable (fun z' ↦ K (u z')) volume (-1) 1 :=
    (hK.comp_continuousOn hu).intervalIntegrable_of_Icc (by norm_num)
  have hH_int : IntervalIntegrable (fun z' ↦ hydraulicPotential h_m u z') volume (-1) 1 :=
    ((hh.comp_continuousOn hu).add continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
  have hΛ_int : IntervalIntegrable (fun z' ↦ fluxProduct K h_m u z') volume (-1) 1 :=
    ((hK.comp_continuousOn hu).mul
      ((hh.comp_continuousOn hu).add continuousOn_id)).intervalIntegrable_of_Icc (by norm_num)
  have h1_cont := continuous_convolution_kernel hδ₀ hδ₁ hΛ_int
  have h2_cont := continuous_convolution_kernel hδ₀ hδ₁ hH_int
  have h3_cont := continuous_convolution_kernel hδ₀ hδ₁ hK_int
  have h4_cont : Continuous (fun z ↦ ∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z)) := by
    simpa only [mul_one] using
      continuous_convolution_kernel hδ₀ hδ₁ (intervalIntegrable_const (c := (1 : ℝ)))
  have hKu_cont : ContinuousOn (fun z ↦ K (u z)) (Set.Icc (-1 : ℝ) 1) := hK.comp_continuousOn hu
  have hH_cont : ContinuousOn (hydraulicPotential h_m u) (Set.Icc (-1 : ℝ) 1) :=
    (hh.comp_continuousOn hu).add continuousOn_id
  have hΛ_cont : ContinuousOn (fluxProduct K h_m u) (Set.Icc (-1 : ℝ) 1) := hKu_cont.mul hH_cont
  have h_decomp_cont : ContinuousOn
      (fun z ↦
        ((∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * fluxProduct K h_m u z') +
          K (u z) * (∫ z' in (-1 : ℝ)..1,
            peridynamicKernel δ (z' - z) * hydraulicPotential h_m u z') -
          hydraulicPotential h_m u z *
            (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z) * K (u z')) -
          (∫ z' in (-1 : ℝ)..1, peridynamicKernel δ (z' - z)) * fluxProduct K h_m u z) / 2)
      (Set.Icc (-1 : ℝ) 1) :=
    (((h1_cont.continuousOn.add (hKu_cont.mul h2_cont.continuousOn)).sub
      (hH_cont.mul h3_cont.continuousOn)).sub
      (h4_cont.continuousOn.mul hΛ_cont)).div_const 2
  exact h_decomp_cont.congr fun z _ ↦ peridynamicOp_eq_conv_decomp hδ₀ hδ₁ hK_int hH_int hΛ_int z

/-- Lifted peridynamic operator acting on `C([-1, 1], ℝ)`. -/
noncomputable def peridynamicOpCont (δ : ℝ) (K h_m : ℝ → ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hK : Continuous K) (hh : Continuous h_m)
    (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) : C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun z := peridynamicOp δ K h_m (fun x ↦ u (Set.projIcc (-1) 1 (by norm_num) x)) z.1
  continuous_toFun := by
    have hu_cont : ContinuousOn (fun x ↦ u (Set.projIcc (-1) 1 (by norm_num) x))
        (Set.Icc (-1 : ℝ) 1) :=
      (u.continuous.comp continuous_projIcc).continuousOn
    exact (continuousOn_peridynamicOp hδ₀ hδ₁ hK hh hu_cont).domRestrict

@[simp]
theorem peridynamicOpCont_apply {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {K h_m : ℝ → ℝ} (hK : Continuous K) (hh : Continuous h_m)
    (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) (z : Set.Icc (-1 : ℝ) 1) :
    peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh u z =
      peridynamicOp δ K h_m (fun x ↦ u (Set.projIcc (-1) 1 (by norm_num) x)) z.1 := rfl

/-- Classical pointwise continuous solution predicate for `\eqref{eq:model}` on `[0, T]`. -/
def IsClassicalRichardsSolution (δ T : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) (hK : Continuous K) (hh : Continuous h_m)
    (S θ₀ : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (θ : C(Set.Icc 0 T, C(Set.Icc (-1 : ℝ) 1, ℝ))) : Prop :=
  (∃ hT : 0 ≤ T, θ ⟨0, ⟨le_rfl, hT⟩⟩ = θ₀) ∧
  ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
    HasDerivWithinAt (fun τ ↦ θ (Set.projIcc 0 T (le_trans ht.1 ht.2) τ))
      (peridynamicOpCont δ K h_m hδ₀ hδ₁ hK hh (θ ⟨t, ht⟩) + S) (Set.Icc 0 T) t

/-- Uniform bound for `peridynamicOpCont` on `C([-1, 1], ℝ)`. -/
theorem exists_norm_peridynamicOpCont_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m] :
    ∃ C ≥ 0, ∀ u : C(Set.Icc (-1 : ℝ) 1, ℝ),
      ‖peridynamicOpCont δ K h_m hδ₀ hδ₁ hKH.lip_K.choose_spec.continuous
        hKH.lip_hm.choose_spec.continuous u‖ ≤ C := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := hKH.bdd_K
  obtain ⟨M_h, hM_h0, hM_h⟩ := hKH.bdd_hm
  let B : ℝ := 2 * (M_K * (2 * (M_h + 1)))
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B, hB0, fun u ↦ (ContinuousMap.norm_le _ hB0).mpr fun z ↦ ?_⟩
  rw [peridynamicOpCont_apply, Real.norm_eq_abs]
  exact peridynamicOp_abs_le_of_bounds hδ₀ hδ₁.le hM_K0 (fun w _ ↦ hM_K _) (fun w _ ↦ hM_h _) z.2

/-- Global Lipschitz continuity of `peridynamicOpCont` on `C([-1, 1], ℝ)`. -/
theorem exists_lipschitzWith_peridynamicOpCont {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m] :
    ∃ L : ℝ≥0, LipschitzWith L (peridynamicOpCont δ K h_m hδ₀ hδ₁
      hKH.lip_K.choose_spec.continuous hKH.lip_hm.choose_spec.continuous) := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := hKH.bdd_K
  obtain ⟨M_h, hM_h0, hM_h⟩ := hKH.bdd_hm
  obtain ⟨L_K, hL_K⟩ := hKH.lip_K
  obtain ⟨L_h, hL_h⟩ := hKH.lip_hm
  let A : ℝ := (L_K : ℝ) * (M_h + 1) + M_K * (L_h : ℝ)
  have hA0 : 0 ≤ A := by positivity
  let L_cont : ℝ≥0 := ⟨4 * A, by positivity⟩
  refine ⟨L_cont, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [ContinuousMap.dist_le (mul_nonneg L_cont.coe_nonneg dist_nonneg)]
  intro z
  rw [peridynamicOpCont_apply, peridynamicOpCont_apply, Real.dist_eq]
  let u' : ℝ → ℝ := fun x ↦ u (Set.projIcc (-1) 1 (by norm_num) x)
  let v' : ℝ → ℝ := fun x ↦ v (Set.projIcc (-1) 1 (by norm_num) x)
  have hu'_cont : Continuous u' := u.continuous.comp continuous_projIcc
  have hv'_cont : Continuous v' := v.continuous.comp continuous_projIcc
  have huv_int : IntervalIntegrable (fun z' ↦ |u' z' - v' z'|) volume (-1) 1 :=
    (hu'_cont.sub hv'_cont).abs.intervalIntegrable (-1) 1
  have hpt := peridynamicOp_pointwise_sub_le hδ₀ hδ₁.le hM_K0 hM_K hM_h0 hM_h
    L_K.coe_nonneg (fun x y ↦ by simpa [Real.dist_eq] using hL_K.dist_le_mul x y)
    L_h.coe_nonneg (fun x y ↦ by simpa [Real.dist_eq] using hL_h.dist_le_mul x y)
    hu'_cont.aestronglyMeasurable hv'_cont.aestronglyMeasurable huv_int z.2
  have h_pt_dist : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |u' x - v' x| ≤ dist u v := fun x hx ↦ by
    have h_eq : |u' x - v' x| = dist (u ⟨x, hx⟩) (v ⟨x, hx⟩) := by
      simp [u', v', Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx, Real.dist_eq]
    rw [h_eq]
    exact ContinuousMap.dist_le (dist_nonneg (α := C(Set.Icc (-1 : ℝ) 1, ℝ)) (x := u)) |>.mp le_rfl
      ⟨x, hx⟩
  have h_int_dist : ∫ z' in (-1 : ℝ)..1, |u' z' - v' z'| ≤ 2 * dist u v := by
    calc ∫ z' in (-1 : ℝ)..1, |u' z' - v' z'|
      _ ≤ ∫ _z' in (-1 : ℝ)..1, dist u v :=
          intervalIntegral.integral_mono_on (by norm_num) huv_int intervalIntegrable_const h_pt_dist
      _ = 2 * dist u v := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc |peridynamicOp δ K h_m u' z.1 - peridynamicOp δ K h_m v' z.1|
    _ ≤ (2 * L_K * (M_h + 1) + 2 * M_K * L_h) * |u' z.1 - v' z.1| +
          (L_K * (M_h + 1) + M_K * L_h) * ∫ z' in (-1 : ℝ)..1, |u' z' - v' z'| := hpt
    _ ≤ (2 * A) * dist u v + A * (2 * dist u v) := by
        have h1 : (2 * L_K * (M_h + 1) + 2 * M_K * L_h) = 2 * A := by dsimp [A]; ring
        have h2 : (L_K * (M_h + 1) + M_K * L_h) = A := rfl
        rw [h1, h2]
        exact add_le_add (mul_le_mul_of_nonneg_left (h_pt_dist z.1 z.2) (by positivity))
          (mul_le_mul_of_nonneg_left h_int_dist hA0)
    _ = (L_cont : ℝ) * dist u v := by
        change (2 * A) * dist u v + A * (2 * dist u v) = (4 * A) * dist u v; ring

/-- Global existence and uniqueness of classical solutions `θ ∈ C([0, T], C([-1, 1], ℝ))` to
`\eqref{eq:model}` when `(K, h_m)` is bounded and globally Lipschitz (`0 < δ < 1`, `0 < T`). -/
theorem existsUnique_classicalRichardsSolution {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [hKH : IsBoundedLipschitzConstitutive K h_m]
    (S θ₀ : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ∃! θ : C(Set.Icc 0 T, C(Set.Icc (-1 : ℝ) 1, ℝ)),
      θ ⟨0, ⟨le_rfl, hT.le⟩⟩ = θ₀ ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
        HasDerivWithinAt (fun τ ↦ θ (Set.projIcc 0 T hT.le τ))
          (peridynamicOpCont δ K h_m hδ₀ hδ₁ hKH.lip_K.choose_spec.continuous
            hKH.lip_hm.choose_spec.continuous (θ ⟨t, ht⟩) + S) (Set.Icc 0 T) t := by
  obtain ⟨C_bd, hC_bd0, hC_bd⟩ := exists_norm_peridynamicOpCont_le hδ₀ hδ₁ K h_m
  obtain ⟨L_lip, hL_lip⟩ := exists_lipschitzWith_peridynamicOpCont hδ₀ hδ₁ K h_m
  exact picard_global_existsUnique_on_Icc hT hC_bd0 hC_bd hL_lip S θ₀

end Papers.arxiv_2401_00171
