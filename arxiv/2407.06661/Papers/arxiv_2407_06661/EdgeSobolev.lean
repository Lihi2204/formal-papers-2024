module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v2), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Single-Edge Sobolev Spaces, Traces, and Affine Rescaling

This module develops the one-dimensional Sobolev spaces `L²(0, L)`, `H¹(0, L)`, and `H²(0, L)` on
bounded open intervals `(0, L)`, continuous representatives and endpoint value/derivative traces,
Poincaré inequalities, one-dimensional integration by parts, and the affine rescaling equivalence
`(0, L) ≃ (0, 1)` used across the metric-graph analysis of Ammari--Bonnetier--Duca
(`arXiv:2407.06661v2`).

## Main declarations

* Single-edge carriers and projections on `(0, L)`:
  `Papers.arxiv_2407_06661.edgeOpen`, `Papers.arxiv_2407_06661.EdgeL2`,
  `Papers.arxiv_2407_06661.EdgeH1`, `Papers.arxiv_2407_06661.EdgeH2`,
  `Papers.arxiv_2407_06661.edgeValueL2`, `Papers.arxiv_2407_06661.edgeDerivL2`,
  `Papers.arxiv_2407_06661.edgeRepC0`, `Papers.arxiv_2407_06661.edgeTrace0`, and
  `Papers.arxiv_2407_06661.edgeTraceL`.
* Fundamental theorem of calculus and Poincaré inequalities:
  `Papers.arxiv_2407_06661.integral_edgeDerivL2_eq_sub`,
  `Papers.arxiv_2407_06661.norm_edgeValueL2_le_of_edgeTrace0_eq_zero`, and
  `Papers.arxiv_2407_06661.norm_edgeValueL2_le_of_edgeTraceL_eq_zero`.
* Second-order Sobolev operators and integration by parts:
  `Papers.arxiv_2407_06661.edgeH2ToH1`, `Papers.arxiv_2407_06661.edgeSecondDerivL2`,
  `Papers.arxiv_2407_06661.edgeH2DerivH1`, `Papers.arxiv_2407_06661.edgeH2DerivTrace0`,
  `Papers.arxiv_2407_06661.edgeH2DerivTraceL`,
  `Papers.arxiv_2407_06661.inner_edgeSecondDerivL2_eq`, and
  `Papers.arxiv_2407_06661.edgeRescaleH1`.

## Source correspondence

* Section 2 (`\ref{star_2materials_costant}`, `\ref{mainxSNK}`): edge Sobolev spaces and affine
  change of variables `(0, L_j) ≃ (0, 1)`.
* Sections 5--7 (`\ref{spec_star}`, `\ref{spec_star_neumann}`, `\ref{spec_tad}`): edge `H²` spaces,
  endpoint derivative traces, and one-dimensional integration by parts.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace

/-! ### Single-edge Sobolev spaces on `(0, L)` -/

/-- The open interval `(0, L)` bundled as an open subset of `ℝ`. -/
abbrev edgeOpen (L : ℝ) : Opens ℝ := ⟨Ioo 0 L, isOpen_Ioo⟩

/-- Restricting Lebesgue measure on `ℝ` to `(0, L)` gives a finite measure. -/
scoped instance instIsFiniteMeasureRestrictEdgeOpen (L : ℝ) :
    IsFiniteMeasure (volume.restrict (edgeOpen L : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 L

/-- The real Hilbert space `L²(0, L)` with respect to restricted Lebesgue measure. -/
abbrev EdgeL2 (L : ℝ) : Type := Lp ℝ 2 (Measure.restrict volume (Ioo 0 L))

/-- The first-order real Sobolev Hilbert space `H¹(0, L) = W^{1,2}(0, L)`. -/
abbrev EdgeH1 (L : ℝ) : Type := TauCeti.W1p volume (edgeOpen L) 2

/-- The second-order real Sobolev space `H²(0, L) = W^{2,2}(0, L)`. -/
abbrev EdgeH2 (L : ℝ) : Type := TauCeti.Wkp volume (edgeOpen L) 2 2

/-- Continuous linear projection taking an `H¹(0, L)` function to its `L²(0, L)` value class. -/
def edgeValueL2 (L : ℝ) : EdgeH1 L →L[ℝ] EdgeL2 L := TauCeti.W1p.valueL

theorem edgeValueL2_def (L : ℝ) : edgeValueL2 L = TauCeti.W1p.valueL := (rfl)

theorem edgeValueL2_eq_value (L : ℝ) (u : EdgeH1 L) :
    edgeValueL2 L u = TauCeti.W1p.value u := TauCeti.W1p.valueL_apply u

/-- Continuous linear projection taking an `H¹(0, L)` function to its `L²(0, L)` weak derivative. -/
def edgeDerivL2 (L : ℝ) : EdgeH1 L →L[ℝ] EdgeL2 L := TauCeti.W1p.gradientL

theorem edgeDerivL2_def (L : ℝ) : edgeDerivL2 L = TauCeti.W1p.gradientL := (rfl)

theorem edgeDerivL2_eq_gradient (L : ℝ) (u : EdgeH1 L) :
    edgeDerivL2 L u = TauCeti.W1p.gradient u := TauCeti.W1p.gradientL_apply u

/-- Two `H¹(0, L)` functions with the same `L²(0, L)` value component are equal. -/
theorem ext_edgeValueL2 {L : ℝ} {u v : EdgeH1 L} (h : edgeValueL2 L u = edgeValueL2 L v) :
    u = v :=
  TauCeti.W1p.ext_value
    ((edgeValueL2_eq_value L u).symm.trans (h.trans (edgeValueL2_eq_value L v)))

/-- The `L²(0, L)` inner product expressed as a set integral over `(0, L)`. -/
theorem inner_edgeL2_eq_setIntegral {L : ℝ} (f g : EdgeL2 L) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo 0 L, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- For `0 ≤ L`, the `L²(0, L)` inner product equals the interval integral on `0..L`. -/
theorem inner_edgeL2_eq_intervalIntegral {L : ℝ} (hL : 0 ≤ L) (f g : EdgeL2 L) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..L, f x * g x := by
  rw [inner_edgeL2_eq_setIntegral, integral_of_le hL, integral_Ioc_eq_integral_Ioo]

/-- The squared `L²(0, L)` norm expressed as a set integral over `(0, L)`. -/
theorem norm_edgeL2_sq_eq_setIntegral {L : ℝ} (f : EdgeL2 L) :
    ‖f‖ ^ 2 = ∫ x in Ioo 0 L, f x ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- The `L²` norm of the value component is controlled by the `H¹` norm. -/
theorem norm_edgeValueL2_le {L : ℝ} (u : EdgeH1 L) : ‖edgeValueL2 L u‖ ≤ ‖u‖ := by
  rw [edgeValueL2_eq_value]; exact TauCeti.W1p.norm_value_le u

/-- The `L²` norm of the weak derivative is controlled by the `H¹` norm. -/
theorem norm_edgeDerivL2_le {L : ℝ} (u : EdgeH1 L) : ‖edgeDerivL2 L u‖ ≤ ‖u‖ := by
  rw [edgeDerivL2_eq_gradient]; exact TauCeti.W1p.norm_gradient_le u

/-- The squared Hilbert norm on `H¹(0, L)` is the sum of the squared `L²` norms of the value
and weak derivative. -/
theorem norm_edgeH1_sq_eq {L : ℝ} (u : EdgeH1 L) :
    ‖u‖ ^ 2 = ‖edgeValueL2 L u‖ ^ 2 + ‖edgeDerivL2 L u‖ ^ 2 := by
  rw [edgeValueL2_eq_value, edgeDerivL2_eq_gradient]
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u

/-- The inner product on `H¹(0, L)` is the sum of the `L²` inner products of the values and
weak derivatives. -/
theorem inner_edgeH1_eq {L : ℝ} (u v : EdgeH1 L) :
    ⟪u, v⟫_ℝ = ⟪edgeValueL2 L u, edgeValueL2 L v⟫_ℝ + ⟪edgeDerivL2 L u, edgeDerivL2 L v⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (edgeValueL2 L u),
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (edgeDerivL2 L u)]
  simp only [← sq, norm_edgeH1_sq_eq, map_add]; ring

@[simp]
theorem edgeValueL2_const (L : ℝ) (c : ℝ) :
    edgeValueL2 L (TauCeti.W1p.const c) = Lp.const 2 (volume.restrict (Ioo 0 L)) c := by
  rw [edgeValueL2_eq_value]; exact TauCeti.W1p.value_const c

@[simp]
theorem edgeDerivL2_const (L : ℝ) (c : ℝ) : edgeDerivL2 L (TauCeti.W1p.const c) = 0 := by
  rw [edgeDerivL2_eq_gradient]; exact TauCeti.W1p.gradient_const c

/-- The value component of `intervalCoord` on `(0, L)` agrees almost everywhere with `t ↦ t`. -/
theorem edgeValueL2_intervalCoord_ae (L : ℝ) :
    edgeValueL2 L TauCeti.W1p.intervalCoord =ᵐ[volume.restrict (Ioo 0 L)] fun t ↦ t := by
  rw [edgeValueL2_eq_value]; exact TauCeti.W1p.value_intervalCoord

/-- The weak derivative of `intervalCoord` on `(0, L)` agrees almost everywhere with `1`. -/
theorem edgeDerivL2_intervalCoord_ae (L : ℝ) :
    edgeDerivL2 L TauCeti.W1p.intervalCoord =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ 1 := by
  rw [edgeDerivL2_eq_gradient]; exact TauCeti.W1p.gradient_intervalCoord

/-! ### Continuous representatives and endpoint traces on `[0, L]` -/

/-- Bounded linear map sending `u ∈ H¹(0, L)` (`0 < L`) to its unique continuous representative
on `[0, L]`. -/
def edgeRepC0 {L : ℝ} (hL : 0 < L) : EdgeH1 L →L[ℝ] C(Icc 0 L, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL hL

theorem edgeRepC0_def {L : ℝ} (hL : 0 < L) :
    edgeRepC0 hL = TauCeti.W1p.intervalRepresentativeL hL := (rfl)

/-- Left-endpoint trace `u ↦ u(0)` on `H¹(0, L)` (`0 < L`) as a continuous linear functional. -/
def edgeTrace0 {L : ℝ} (hL : 0 < L) : EdgeH1 L →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hL)

theorem edgeTrace0_def {L : ℝ} (hL : 0 < L) :
    edgeTrace0 hL = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hL) := (rfl)

/-- Right-endpoint trace `u ↦ u(L)` on `H¹(0, L)` (`0 < L`) as a continuous linear functional. -/
def edgeTraceL {L : ℝ} (hL : 0 < L) : EdgeH1 L →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hL)

theorem edgeTraceL_def {L : ℝ} (hL : 0 < L) :
    edgeTraceL hL = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hL) := (rfl)

/-- The continuous representative agrees almost everywhere on `(0, L)` with `edgeValueL2 L u`. -/
theorem edgeValueL2_ae_eq_edgeRepC0 {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    edgeValueL2 L u =ᵐ[volume.restrict (Ioo 0 L)]
      fun t ↦ edgeRepC0 hL u (projIcc 0 L hL.le t) := by
  rw [edgeValueL2_eq_value, edgeRepC0_def]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u

/-- Uniqueness characterization of the continuous representative on `[0, L]`. -/
theorem edgeRepC0_eq_iff {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) (w : C(Icc 0 L, ℝ)) :
    edgeRepC0 hL u = w ↔
      edgeValueL2 L u =ᵐ[volume.restrict (Ioo 0 L)] fun t ↦ w (projIcc 0 L hL.le t) := by
  rw [edgeValueL2_eq_value, edgeRepC0_def]
  exact TauCeti.W1p.intervalRepresentativeL_eq_iff hL u w

/-- The continuous-representative map on `H¹(0, L)` is injective. -/
theorem edgeRepC0_injective {L : ℝ} (hL : 0 < L) : Function.Injective (edgeRepC0 hL) :=
  TauCeti.W1p.intervalRepresentativeL_injective hL

/-- Left-endpoint trace is evaluation of `edgeRepC0` at `0`. -/
theorem edgeTrace0_eq_edgeRepC0 {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    edgeTrace0 hL u = edgeRepC0 hL u ⟨0, left_mem_Icc.mpr hL.le⟩ := by
  simp [edgeTrace0_def, edgeRepC0_def]

/-- Right-endpoint trace is evaluation of `edgeRepC0` at `L`. -/
theorem edgeTraceL_eq_edgeRepC0 {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    edgeTraceL hL u = edgeRepC0 hL u ⟨L, right_mem_Icc.mpr hL.le⟩ := by
  simp [edgeTraceL_def, edgeRepC0_def]

/-- Endpoint trace pair of `u ∈ H¹(0, L)` in terms of `edgeTrace0` and `edgeTraceL`. -/
theorem intervalTraceL_eq_edgeTrace_pair {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    TauCeti.W1p.intervalTraceL hL u = (edgeTrace0 hL u, edgeTraceL hL u) := (rfl)

@[simp]
theorem edgeRepC0_const {L : ℝ} (hL : 0 < L) (c : ℝ) :
    edgeRepC0 hL (TauCeti.W1p.const c) = ContinuousMap.const (Icc 0 L) c :=
  TauCeti.W1p.intervalRepresentativeL_const hL c

@[simp]
theorem edgeRepC0_intervalCoord {L : ℝ} (hL : 0 < L) (t : Icc 0 L) :
    edgeRepC0 hL TauCeti.W1p.intervalCoord t = t.val :=
  TauCeti.W1p.intervalRepresentativeL_intervalCoord hL t

@[simp↓]
theorem edgeRepC0_intervalLiftL {L : ℝ} (hL : 0 < L) (z : ℝ × ℝ) (t : Icc 0 L) :
    edgeRepC0 hL (TauCeti.W1p.intervalLiftL 0 L z) t = z.1 + (z.2 - z.1) * t.val / L := by
  rw [edgeRepC0_def, TauCeti.W1p.intervalRepresentativeL_intervalLiftL hL z t, sub_zero, sub_zero]

@[simp]
theorem edgeTrace0_const {L : ℝ} (hL : 0 < L) (c : ℝ) :
    edgeTrace0 hL (TauCeti.W1p.const c) = c := by
  rw [edgeTrace0_eq_edgeRepC0, edgeRepC0_const]; rfl

@[simp]
theorem edgeTraceL_const {L : ℝ} (hL : 0 < L) (c : ℝ) :
    edgeTraceL hL (TauCeti.W1p.const c) = c := by
  rw [edgeTraceL_eq_edgeRepC0, edgeRepC0_const]; rfl

@[simp]
theorem edgeTrace0_intervalCoord {L : ℝ} (hL : 0 < L) :
    edgeTrace0 hL TauCeti.W1p.intervalCoord = 0 := by
  rw [edgeTrace0_eq_edgeRepC0, edgeRepC0_intervalCoord]

@[simp]
theorem edgeTraceL_intervalCoord {L : ℝ} (hL : 0 < L) :
    edgeTraceL hL TauCeti.W1p.intervalCoord = L := by
  rw [edgeTraceL_eq_edgeRepC0, edgeRepC0_intervalCoord]

@[simp↓]
theorem edgeTrace0_intervalLiftL {L : ℝ} (hL : 0 < L) (z : ℝ × ℝ) :
    edgeTrace0 hL (TauCeti.W1p.intervalLiftL 0 L z) = z.1 :=
  congrArg Prod.fst (TauCeti.W1p.intervalTraceL_intervalLiftL (p := 2) hL z)

@[simp↓]
theorem edgeTraceL_intervalLiftL {L : ℝ} (hL : 0 < L) (z : ℝ × ℝ) :
    edgeTraceL hL (TauCeti.W1p.intervalLiftL 0 L z) = z.2 :=
  congrArg Prod.snd (TauCeti.W1p.intervalTraceL_intervalLiftL (p := 2) hL z)

/-- Decomposition of the affine endpoint lift on `(0, L)` (`0 < L`) into a constant plus a
scalar multiple of `intervalCoord`. -/
theorem intervalLiftL_eq_const_add_smul_intervalCoord {L : ℝ} (hL : 0 < L) (z : ℝ × ℝ) :
    (TauCeti.W1p.intervalLiftL 0 L z : EdgeH1 L) =
      TauCeti.W1p.const z.1 + ((z.2 - z.1) / L) • TauCeti.W1p.intervalCoord := by
  apply edgeRepC0_injective hL; ext t
  rw [edgeRepC0_intervalLiftL hL, map_add, map_smul, edgeRepC0_const]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply,
    edgeRepC0_intervalCoord, smul_eq_mul]; ring

/-- The weak derivative of the affine endpoint lift on `(0, L)` (`0 < L`) is `(z.2 - z.1) / L`
almost everywhere. -/
theorem edgeDerivL2_intervalLiftL_ae {L : ℝ} (hL : 0 < L) (z : ℝ × ℝ) :
    edgeDerivL2 L (TauCeti.W1p.intervalLiftL 0 L z) =ᵐ[volume.restrict (Ioo 0 L)]
      fun _ ↦ (z.2 - z.1) / L := by
  rw [intervalLiftL_eq_const_add_smul_intervalCoord hL z, map_add, edgeDerivL2_const, zero_add,
    map_smul]
  filter_upwards [Lp.coeFn_smul ((z.2 - z.1) / L) (edgeDerivL2 L TauCeti.W1p.intervalCoord),
    edgeDerivL2_intervalCoord_ae L] with x hx hcoord
  rw [hx, Pi.smul_apply, hcoord, smul_eq_mul, mul_one]

/-- Vanishing of both endpoint traces characterizes membership in `W^{1,2}_0(0, L)`. -/
theorem mem_w1p0Submodule_edgeOpen_iff {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    u ∈ TauCeti.w1p0Submodule volume (edgeOpen L) 2 ↔
      edgeTrace0 hL u = 0 ∧ edgeTraceL hL u = 0 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero ENNReal.ofNat_ne_top hL u,
    intervalTraceL_eq_edgeTrace_pair, Prod.mk_eq_zero]

/-- Fundamental theorem of calculus between any two points of `[0, L]` for `u ∈ H¹(0, L)`. -/
theorem integral_edgeDerivL2_eq_edgeRepC0_sub {L : ℝ} (hL : 0 < L) (u : EdgeH1 L)
    (s t : Icc 0 L) :
    ∫ x in s.val..t.val, edgeDerivL2 L u x = edgeRepC0 hL u t - edgeRepC0 hL u s := by
  rw [edgeDerivL2_eq_gradient, edgeRepC0_def]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hL u s t

/-- Fundamental theorem of calculus on `(0, L)` in interval-integral form. -/
theorem integral_edgeDerivL2_eq_sub {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    ∫ x in (0 : ℝ)..L, edgeDerivL2 L u x = edgeTraceL hL u - edgeTrace0 hL u := by
  rw [edgeTrace0_eq_edgeRepC0, edgeTraceL_eq_edgeRepC0]
  exact integral_edgeDerivL2_eq_edgeRepC0_sub hL u ⟨0, left_mem_Icc.mpr hL.le⟩
    ⟨L, right_mem_Icc.mpr hL.le⟩

/-- Fundamental theorem of calculus on `(0, L)` in set-integral form. -/
theorem setIntegral_edgeDerivL2_eq_sub {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    ∫ x in Ioo 0 L, edgeDerivL2 L u x = edgeTraceL hL u - edgeTrace0 hL u := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le hL.le, integral_edgeDerivL2_eq_sub hL u]

/-! ### Poincaré inequalities on `(0, L)` -/

private theorem measureUnivNNReal_edgeOpen {L : ℝ} (hL : 0 < L) :
    (measureUnivNNReal (volume.restrict (Ioo 0 L)) : ℝ) = L := by
  rw [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]

private theorem norm_edgeL2_le_of_ae_le_l1 {L : ℝ} (hL : 0 < L) (f g : EdgeL2 L)
    (hfg : ∀ᵐ x ∂volume.restrict (Ioo 0 L), ‖f x‖ ≤ ∫ s in (0 : ℝ)..L, ‖g s‖) :
    ‖f‖ ≤ L * ‖g‖ := by
  set N : ℝ := ∫ s in (0 : ℝ)..L, ‖g s‖
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ norm_nonneg _
  have hN : N ≤ L ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) * ‖g‖ := by
    have h := Lp.integral_norm_le_mul_norm g
    simp only [Measure.restrict_apply_univ] at h
    rwa [Real.volume_Ioo, sub_zero, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, one_div,
      ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hL.le] at h
  have h1 : ‖f‖ ≤ L ^ (2 : ℝ≥0∞).toReal⁻¹ * N := by
    simpa only [measureUnivNNReal_edgeOpen hL] using Lp.norm_le_of_ae_bound hN0 hfg
  calc
    ‖f‖ ≤ L ^ (2 : ℝ≥0∞).toReal⁻¹ * N := h1
    _ ≤ L ^ (2 : ℝ≥0∞).toReal⁻¹ * (L ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) * ‖g‖) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
    _ = L * ‖g‖ := by rw [← mul_assoc, ← Real.rpow_add hL, add_sub_cancel, Real.rpow_one]

/-- One-dimensional Poincaré inequality on `(0, L)` when the left-endpoint trace vanishes. -/
theorem norm_edgeValueL2_le_of_edgeTrace0_eq_zero {L : ℝ} (hL : 0 < L) {u : EdgeH1 L}
    (hu : edgeTrace0 hL u = 0) : ‖edgeValueL2 L u‖ ≤ L * ‖edgeDerivL2 L u‖ := by
  have hgn : IntervalIntegrable (fun s ↦ ‖edgeDerivL2 L u s‖) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
      ((Lp.memLp (edgeDerivL2 L u)).integrable Fact.out).norm
  refine norm_edgeL2_le_of_ae_le_l1 hL (edgeValueL2 L u) (edgeDerivL2 L u) ?_
  filter_upwards [edgeValueL2_ae_eq_edgeRepC0 hL u, ae_restrict_mem measurableSet_Ioo]
    with x hx hxI
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hxI
  have hftc := integral_edgeDerivL2_eq_edgeRepC0_sub hL u ⟨0, left_mem_Icc.mpr hL.le⟩ ⟨x, hxIcc⟩
  rw [← edgeTrace0_eq_edgeRepC0, hu, sub_zero] at hftc
  rw [hx, projIcc_of_mem hL.le hxIcc, ← hftc]
  exact (intervalIntegral.norm_integral_le_integral_norm hxIcc.1).trans
    (intervalIntegral.integral_mono_interval le_rfl hxIcc.1 hxIcc.2
      (ae_of_all _ fun _ ↦ norm_nonneg _) hgn)

/-- Full `H¹(0, L)` norm Poincaré inequality when the left-endpoint trace vanishes. -/
theorem norm_edgeH1_sq_le_of_edgeTrace0_eq_zero {L : ℝ} (hL : 0 < L) {u : EdgeH1 L}
    (hu : edgeTrace0 hL u = 0) : ‖u‖ ^ 2 ≤ (1 + L ^ 2) * ‖edgeDerivL2 L u‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_edgeValueL2_le_of_edgeTrace0_eq_zero hL hu) 2
  rw [norm_edgeH1_sq_eq]; nlinarith

/-- One-dimensional Poincaré inequality on `(0, L)` when the right-endpoint trace vanishes. -/
theorem norm_edgeValueL2_le_of_edgeTraceL_eq_zero {L : ℝ} (hL : 0 < L) {u : EdgeH1 L}
    (hu : edgeTraceL hL u = 0) : ‖edgeValueL2 L u‖ ≤ L * ‖edgeDerivL2 L u‖ := by
  have hgn : IntervalIntegrable (fun s ↦ ‖edgeDerivL2 L u s‖) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
      ((Lp.memLp (edgeDerivL2 L u)).integrable Fact.out).norm
  refine norm_edgeL2_le_of_ae_le_l1 hL (edgeValueL2 L u) (edgeDerivL2 L u) ?_
  filter_upwards [edgeValueL2_ae_eq_edgeRepC0 hL u, ae_restrict_mem measurableSet_Ioo]
    with x hx hxI
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hxI
  have hftc := integral_edgeDerivL2_eq_edgeRepC0_sub hL u ⟨x, hxIcc⟩ ⟨L, right_mem_Icc.mpr hL.le⟩
  rw [← edgeTraceL_eq_edgeRepC0, hu, zero_sub] at hftc
  have hrep : edgeRepC0 hL u ⟨x, hxIcc⟩ = -∫ s in x..L, edgeDerivL2 L u s := by linarith
  rw [hx, projIcc_of_mem hL.le hxIcc, hrep, norm_neg]
  exact (intervalIntegral.norm_integral_le_integral_norm hxIcc.2).trans
    (intervalIntegral.integral_mono_interval hxIcc.1 hxIcc.2 le_rfl
      (ae_of_all _ fun _ ↦ norm_nonneg _) hgn)

/-- Full `H¹(0, L)` norm Poincaré inequality when the right-endpoint trace vanishes. -/
theorem norm_edgeH1_sq_le_of_edgeTraceL_eq_zero {L : ℝ} (hL : 0 < L) {u : EdgeH1 L}
    (hu : edgeTraceL hL u = 0) : ‖u‖ ^ 2 ≤ (1 + L ^ 2) * ‖edgeDerivL2 L u‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_edgeValueL2_le_of_edgeTraceL_eq_zero hL hu) 2
  rw [norm_edgeH1_sq_eq]; nlinarith

/-! ### Second-order Sobolev functions `EdgeH2`, derivative traces, and integration by parts -/

/-- Continuous linear inclusion forgetting the second derivative `H²(0, L) →L[ℝ] H¹(0, L)`. -/
def edgeH2ToH1 (L : ℝ) : EdgeH2 L →L[ℝ] EdgeH1 L := TauCeti.Wkp.firstOrderL 1

theorem edgeH2ToH1_def (L : ℝ) : edgeH2ToH1 L = TauCeti.Wkp.firstOrderL 1 := (rfl)

/-- Value component of the `H¹(0, L)` projection of `u ∈ H²(0, L)`. -/
theorem edgeValueL2_edgeH2ToH1 (L : ℝ) (u : EdgeH2 L) :
    edgeValueL2 L (edgeH2ToH1 L u) = TauCeti.Wkp.value 2 u := by
  rw [edgeValueL2_eq_value, edgeH2ToH1_def, TauCeti.Wkp.firstOrderL_apply,
    TauCeti.Wkp.value_firstOrder]

private def evalOneIG : TauCeti.IteratedGradient ℝ 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

private def evalOneLpL (L : ℝ) :
    Lp (TauCeti.IteratedGradient ℝ 1) 2 (volume.restrict (edgeOpen L : Set ℝ)) →L[ℝ] EdgeL2 L :=
  evalOneIG.compLpL 2 (volume.restrict (edgeOpen L : Set ℝ))

/-- Continuous linear map extracting the scalar weak second derivative `u'' ∈ L²(0, L)` of
`u ∈ H²(0, L)`. -/
def edgeSecondDerivL2 (L : ℝ) : EdgeH2 L →L[ℝ] EdgeL2 L :=
  (evalOneLpL L).comp (TauCeti.Wkp.iteratedGradientL 1)

/-- Almost everywhere on `(0, L)`, `edgeSecondDerivL2 L u` agrees with the weak Hessian evaluated
along the unit direction `1`. -/
theorem edgeSecondDerivL2_ae_eq (L : ℝ) (u : EdgeH2 L) :
    edgeSecondDerivL2 L u =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 := by
  have h : edgeSecondDerivL2 L u = evalOneLpL L (TauCeti.Wkp.iteratedGradient 1 u) := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply]; rfl
  rw [h]
  exact evalOneIG.coeFn_compLpL (TauCeti.Wkp.iteratedGradient 1 u)

private theorem hasWeakFDerivOn_edgeDerivL2_edgeH2ToH1 (L : ℝ) (u : EdgeH2 L) :
    TauCeti.HasWeakFDerivOn volume (edgeOpen L) (edgeDerivL2 L (edgeH2ToH1 L u))
      (fun x ↦ innerSL ℝ (edgeSecondDerivL2 L u x)) := by
  have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  have h1 : edgeDerivL2 L (edgeH2ToH1 L u) =
      TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) := by
    rw [edgeDerivL2_eq_gradient, edgeH2ToH1_def, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.Wkp.gradient_firstOrder_one]
  rw [h1]
  refine hH.congr_ae_deriv ?_
  filter_upwards [edgeSecondDerivL2_ae_eq L u] with x hx
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : TauCeti.Wkp.iteratedGradient 1 u x v = v * TauCeti.Wkp.iteratedGradient 1 u x 1 := by
    simpa [smul_eq_mul] using (TauCeti.Wkp.iteratedGradient 1 u x : ℝ →L[ℝ] ℝ).map_smul v (1 : ℝ)
  rw [innerSL_apply_apply, hx, hv]; simp

private def edgeH2DerivH1Aux (L : ℝ) (u : EdgeH2 L) : EdgeH1 L :=
  TauCeti.W1p.mk (edgeDerivL2 L (edgeH2ToH1 L u)) (edgeSecondDerivL2 L u)
    (hasWeakFDerivOn_edgeDerivL2_edgeH2ToH1 L u)

private theorem value_edgeH2DerivH1Aux (L : ℝ) (u : EdgeH2 L) :
    TauCeti.W1p.value (edgeH2DerivH1Aux L u) = edgeDerivL2 L (edgeH2ToH1 L u) :=
  TauCeti.W1p.value_mk _ _ _

private theorem gradient_edgeH2DerivH1Aux (L : ℝ) (u : EdgeH2 L) :
    TauCeti.W1p.gradient (edgeH2DerivH1Aux L u) = edgeSecondDerivL2 L u :=
  TauCeti.W1p.gradient_mk _ _ _

/-- Continuous linear first-derivative operator `H²(0, L) →L[ℝ] H¹(0, L)` sending `u` to `u'`
as an element of `H¹(0, L)` with value `u'` and weak derivative `u''`. -/
def edgeH2DerivH1 (L : ℝ) : EdgeH2 L →L[ℝ] EdgeH1 L :=
  LinearMap.mkContinuous
    { toFun := edgeH2DerivH1Aux L
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext_value
        have hL1 := value_edgeH2DerivH1Aux L (u + v)
        have hR : TauCeti.W1p.value (edgeH2DerivH1Aux L u + edgeH2DerivH1Aux L v) =
            edgeDerivL2 L (edgeH2ToH1 L u) + edgeDerivL2 L (edgeH2ToH1 L v) := by
          rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply, value_edgeH2DerivH1Aux, value_edgeH2DerivH1Aux]
        rw [hL1, hR, map_add, map_add]
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext_value
        have hL1 := value_edgeH2DerivH1Aux L (c • u)
        have hR : TauCeti.W1p.value (c • edgeH2DerivH1Aux L u) =
            c • edgeDerivL2 L (edgeH2ToH1 L u) := by
          rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
            value_edgeH2DerivH1Aux]
        rw [RingHom.id_apply, hL1, hR, map_smul, map_smul] }
    (‖(edgeDerivL2 L).comp (edgeH2ToH1 L)‖ + ‖edgeSecondDerivL2 L‖)
    (fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (edgeH2DerivH1Aux L u)
      rw [value_edgeH2DerivH1Aux, gradient_edgeH2DerivH1Aux] at hle
      calc
        ‖edgeH2DerivH1Aux L u‖
          ≤ ‖((edgeDerivL2 L).comp (edgeH2ToH1 L)) u‖ + ‖edgeSecondDerivL2 L u‖ := hle
        _ ≤ ‖(edgeDerivL2 L).comp (edgeH2ToH1 L)‖ * ‖u‖ + ‖edgeSecondDerivL2 L‖ * ‖u‖ :=
            add_le_add (((edgeDerivL2 L).comp (edgeH2ToH1 L)).le_opNorm u)
              ((edgeSecondDerivL2 L).le_opNorm u)
        _ = (‖(edgeDerivL2 L).comp (edgeH2ToH1 L)‖ + ‖edgeSecondDerivL2 L‖) * ‖u‖ := by ring)

/-- The `L²` value of `edgeH2DerivH1 L u` is the weak first derivative of `u`. -/
theorem edgeValueL2_edgeH2DerivH1 (L : ℝ) (u : EdgeH2 L) :
    edgeValueL2 L (edgeH2DerivH1 L u) = edgeDerivL2 L (edgeH2ToH1 L u) := by
  rw [edgeValueL2_eq_value]; exact value_edgeH2DerivH1Aux L u

/-- The weak first derivative of `edgeH2DerivH1 L u` is `edgeSecondDerivL2 L u`. -/
theorem edgeDerivL2_edgeH2DerivH1 (L : ℝ) (u : EdgeH2 L) :
    edgeDerivL2 L (edgeH2DerivH1 L u) = edgeSecondDerivL2 L u := by
  rw [edgeDerivL2_eq_gradient]; exact gradient_edgeH2DerivH1Aux L u

/-- Almost everywhere on `(0, L)`, the weak derivative of `edgeH2DerivH1 L u` agrees with
`x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1`. -/
theorem edgeDerivL2_edgeH2DerivH1_ae_eq (L : ℝ) (u : EdgeH2 L) :
    edgeDerivL2 L (edgeH2DerivH1 L u) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 := by
  rw [edgeDerivL2_edgeH2DerivH1]; exact edgeSecondDerivL2_ae_eq L u

/-- Left-endpoint derivative trace `u ↦ u'(0)` on `H²(0, L)` (`0 < L`) as a continuous linear
functional. -/
def edgeH2DerivTrace0 {L : ℝ} (hL : 0 < L) : EdgeH2 L →L[ℝ] ℝ :=
  (edgeTrace0 hL).comp (edgeH2DerivH1 L)

theorem edgeH2DerivTrace0_def {L : ℝ} (hL : 0 < L) :
    edgeH2DerivTrace0 hL = (edgeTrace0 hL).comp (edgeH2DerivH1 L) := (rfl)

/-- Evaluating `edgeH2DerivTrace0` applies `edgeTrace0` to `edgeH2DerivH1`. -/
theorem edgeH2DerivTrace0_apply {L : ℝ} (hL : 0 < L) (u : EdgeH2 L) :
    edgeH2DerivTrace0 hL u = edgeTrace0 hL (edgeH2DerivH1 L u) := (rfl)

/-- Right-endpoint derivative trace `u ↦ u'(L)` on `H²(0, L)` (`0 < L`) as a continuous linear
functional. -/
def edgeH2DerivTraceL {L : ℝ} (hL : 0 < L) : EdgeH2 L →L[ℝ] ℝ :=
  (edgeTraceL hL).comp (edgeH2DerivH1 L)

theorem edgeH2DerivTraceL_def {L : ℝ} (hL : 0 < L) :
    edgeH2DerivTraceL hL = (edgeTraceL hL).comp (edgeH2DerivH1 L) := (rfl)

/-- Evaluating `edgeH2DerivTraceL` applies `edgeTraceL` to `edgeH2DerivH1`. -/
theorem edgeH2DerivTraceL_apply {L : ℝ} (hL : 0 < L) (u : EdgeH2 L) :
    edgeH2DerivTraceL hL u = edgeTraceL hL (edgeH2DerivH1 L u) := (rfl)

/-- First-order one-dimensional integration by parts for `w, v ∈ H¹(0, L)` (`0 < L`). -/
theorem inner_edgeDerivL2_edgeValueL2_eq {L : ℝ} (hL : 0 < L) (w v : EdgeH1 L) :
    ⟪edgeDerivL2 L w, edgeValueL2 L v⟫_ℝ =
      edgeTraceL hL w * edgeTraceL hL v - edgeTrace0 hL w * edgeTrace0 hL v -
        ⟪edgeValueL2 L w, edgeDerivL2 L v⟫_ℝ := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hL w v
  rw [intervalTraceL_eq_edgeTrace_pair hL w, intervalTraceL_eq_edgeTrace_pair hL v] at hibp
  have h1 : ∫ t in (0 : ℝ)..L,
      TauCeti.W1p.intervalRepresentativeL hL w (projIcc 0 L hL.le t) *
        TauCeti.W1p.gradient v t = ⟪edgeValueL2 L w, edgeDerivL2 L v⟫_ℝ := by
    rw [inner_edgeL2_eq_setIntegral, integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL w] with t ht
    rw [edgeValueL2_eq_value, edgeDerivL2_eq_gradient, ht]
  have h2 : ∫ t in (0 : ℝ)..L,
      TauCeti.W1p.gradient w t *
        TauCeti.W1p.intervalRepresentativeL hL v (projIcc 0 L hL.le t) =
      ⟪edgeDerivL2 L w, edgeValueL2 L v⟫_ℝ := by
    rw [inner_edgeL2_eq_setIntegral, integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL v] with t ht
    rw [edgeDerivL2_eq_gradient, edgeValueL2_eq_value, ht]
  rw [h1, h2] at hibp; linarith

/-- One-dimensional integration by parts pairing the weak second derivative `u''` of
`u ∈ H²(0, L)` against `v ∈ H¹(0, L)` (`0 < L`). -/
theorem inner_edgeSecondDerivL2_eq {L : ℝ} (hL : 0 < L) (u : EdgeH2 L) (v : EdgeH1 L) :
    ⟪edgeSecondDerivL2 L u, edgeValueL2 L v⟫_ℝ =
      edgeH2DerivTraceL hL u * edgeTraceL hL v - edgeH2DerivTrace0 hL u * edgeTrace0 hL v -
        ⟪edgeDerivL2 L (edgeH2ToH1 L u), edgeDerivL2 L v⟫_ℝ := by
  have h := inner_edgeDerivL2_edgeValueL2_eq hL (edgeH2DerivH1 L u) v
  rwa [edgeDerivL2_edgeH2DerivH1, edgeValueL2_edgeH2DerivH1, ← edgeH2DerivTrace0_apply,
    ← edgeH2DerivTraceL_apply] at h

/-! ### Affine edge rescaling `(0, L) ≃ (0, 1)` -/

private def scaleCLE {L : ℝ} (hL : 0 < L) : ℝ ≃L[ℝ] ℝ :=
  (LinearEquiv.smulOfUnit (M := ℝ) (Units.mk0 L hL.ne')).toContinuousLinearEquiv

private theorem scaleCLE_apply {L : ℝ} (hL : 0 < L) (y : ℝ) : scaleCLE hL y = L * y := rfl

private theorem scaleCLE_symm_apply {L : ℝ} (hL : 0 < L) (x : ℝ) :
    (scaleCLE hL).symm x = L⁻¹ * x := rfl

private theorem mapsTo_scaleCLE {L : ℝ} (hL : 0 < L) :
    MapsTo (scaleCLE hL) (edgeOpen 1) (edgeOpen L) :=
  fun _ ⟨hy0, hy1⟩ ↦ ⟨mul_pos hL hy0, mul_lt_of_lt_one_right hL hy1⟩

private theorem mapsTo_scaleCLE_symm {L : ℝ} (hL : 0 < L) :
    MapsTo (scaleCLE hL).symm (edgeOpen L) (edgeOpen 1) :=
  fun _ ⟨hx0, hxL⟩ ↦ ⟨mul_pos (inv_pos.mpr hL) hx0, (inv_mul_lt_iff₀ hL).mpr (by linarith)⟩

private theorem abs_det_cle_pos (e : ℝ ≃L[ℝ] ℝ) : 0 < |(e : ℝ →L[ℝ] ℝ).det| :=
  abs_pos.mpr (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

private def edgeRescaleH1Fwd {L : ℝ} (hL : 0 < L) : EdgeH1 L →L[ℝ] EdgeH1 1 :=
  TauCeti.W1p.compL (scaleCLE hL) ENNReal.ofNat_ne_top
    (scaleCLE hL).differentiable.differentiableOn (scaleCLE hL).injective.injOn
    (mapsTo_scaleCLE hL) (fun x _ ↦ by rw [(scaleCLE hL).fderiv])
    (abs_det_cle_pos (scaleCLE hL)) (fun x _ ↦ by rw [(scaleCLE hL).fderiv])

private def edgeRescaleH1Inv {L : ℝ} (hL : 0 < L) : EdgeH1 1 →L[ℝ] EdgeH1 L :=
  TauCeti.W1p.compL (scaleCLE hL).symm ENNReal.ofNat_ne_top
    (scaleCLE hL).symm.differentiable.differentiableOn (scaleCLE hL).symm.injective.injOn
    (mapsTo_scaleCLE_symm hL) (fun x _ ↦ by rw [(scaleCLE hL).symm.fderiv])
    (abs_det_cle_pos (scaleCLE hL).symm) (fun x _ ↦ by rw [(scaleCLE hL).symm.fderiv])

/-- Continuous linear equivalence `H¹(0, L) ≃L[ℝ] H¹(0, 1)` (`0 < L`) induced by the affine
change of variables `y ↦ L * y` mapping `(0, 1)` onto `(0, L)`. -/
def edgeRescaleH1 {L : ℝ} (hL : 0 < L) : EdgeH1 L ≃L[ℝ] EdgeH1 1 :=
  ContinuousLinearEquiv.equivOfInverse (edgeRescaleH1Fwd hL) (edgeRescaleH1Inv hL)
    (fun u ↦ TauCeti.W1p.compL_compL_of_leftInvOn _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun x _ ↦ (scaleCLE hL).apply_symm_apply x) u)
    (fun v ↦ TauCeti.W1p.compL_compL_of_leftInvOn _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun y _ ↦ (scaleCLE hL).symm_apply_apply y) v)

/-- Almost everywhere on `(0, 1)`, `edgeRescaleH1 hL u` evaluates to `y ↦ u(L * y)`. -/
theorem edgeValueL2_edgeRescaleH1_ae {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    edgeValueL2 1 (edgeRescaleH1 hL u) =ᵐ[volume.restrict (Ioo 0 1)]
      fun y ↦ edgeValueL2 L u (L * y) := by
  rw [edgeValueL2_eq_value, edgeValueL2_eq_value]
  exact TauCeti.W1p.value_compL_ae (scaleCLE hL) ENNReal.ofNat_ne_top
    (scaleCLE hL).differentiable.differentiableOn (scaleCLE hL).injective.injOn
    (mapsTo_scaleCLE hL) (fun x _ ↦ by rw [(scaleCLE hL).fderiv])
    (abs_det_cle_pos (scaleCLE hL)) (fun x _ ↦ by rw [(scaleCLE hL).fderiv]) u

/-- Almost everywhere on `(0, L)`, `(edgeRescaleH1 hL).symm v` evaluates to `x ↦ v(L⁻¹ * x)`. -/
theorem edgeValueL2_edgeRescaleH1_symm_ae {L : ℝ} (hL : 0 < L) (v : EdgeH1 1) :
    edgeValueL2 L ((edgeRescaleH1 hL).symm v) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ edgeValueL2 1 v (L⁻¹ * x) := by
  rw [edgeValueL2_eq_value, edgeValueL2_eq_value]
  exact TauCeti.W1p.value_compL_ae (scaleCLE hL).symm ENNReal.ofNat_ne_top
    (scaleCLE hL).symm.differentiable.differentiableOn (scaleCLE hL).symm.injective.injOn
    (mapsTo_scaleCLE_symm hL) (fun x _ ↦ by rw [(scaleCLE hL).symm.fderiv])
    (abs_det_cle_pos (scaleCLE hL).symm) (fun x _ ↦ by rw [(scaleCLE hL).symm.fderiv]) v

private theorem adjoint_real_clm_apply (A : ℝ →L[ℝ] ℝ) (z : ℝ) : A.adjoint z = A 1 * z := by
  apply ext_inner_right ℝ; intro w
  have hw : A w = w * A 1 := by simpa [smul_eq_mul] using A.map_smul w (1 : ℝ)
  rw [ContinuousLinearMap.adjoint_inner_left, hw]; simp [mul_comm, mul_left_comm]

/-- Chain rule for `edgeRescaleH1`: almost everywhere on `(0, 1)`, the weak derivative of
`edgeRescaleH1 hL u` equals `y ↦ L * u'(L * y)`. -/
theorem edgeDerivL2_edgeRescaleH1_ae {L : ℝ} (hL : 0 < L) (u : EdgeH1 L) :
    edgeDerivL2 1 (edgeRescaleH1 hL u) =ᵐ[volume.restrict (Ioo 0 1)]
      fun y ↦ L * edgeDerivL2 L u (L * y) := by
  rw [edgeDerivL2_eq_gradient, edgeDerivL2_eq_gradient]
  change TauCeti.W1p.gradient (edgeRescaleH1Fwd hL u) =ᵐ[volume.restrict (Ioo 0 1)]
    fun y ↦ L * TauCeti.W1p.gradient u (L * y)
  filter_upwards [TauCeti.W1p.gradient_compL_ae (scaleCLE hL) ENNReal.ofNat_ne_top
    (scaleCLE hL).differentiable.differentiableOn (scaleCLE hL).injective.injOn
    (mapsTo_scaleCLE hL) (fun x _ ↦ by rw [(scaleCLE hL).fderiv])
    (abs_det_cle_pos (scaleCLE hL)) (fun x _ ↦ by rw [(scaleCLE hL).fderiv]) u] with y hy
  rw [(scaleCLE hL).fderiv, adjoint_real_clm_apply, ContinuousLinearEquiv.coe_coe,
    scaleCLE_apply, mul_one] at hy
  exact hy

/-- Chain rule for `(edgeRescaleH1 hL).symm`: almost everywhere on `(0, L)`, the weak derivative
equals `x ↦ L⁻¹ * v'(L⁻¹ * x)`. -/
theorem edgeDerivL2_edgeRescaleH1_symm_ae {L : ℝ} (hL : 0 < L) (v : EdgeH1 1) :
    edgeDerivL2 L ((edgeRescaleH1 hL).symm v) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ L⁻¹ * edgeDerivL2 1 v (L⁻¹ * x) := by
  rw [edgeDerivL2_eq_gradient, edgeDerivL2_eq_gradient]
  change TauCeti.W1p.gradient (edgeRescaleH1Inv hL v) =ᵐ[volume.restrict (Ioo 0 L)]
    fun x ↦ L⁻¹ * TauCeti.W1p.gradient v (L⁻¹ * x)
  filter_upwards [TauCeti.W1p.gradient_compL_ae (scaleCLE hL).symm ENNReal.ofNat_ne_top
    (scaleCLE hL).symm.differentiable.differentiableOn (scaleCLE hL).symm.injective.injOn
    (mapsTo_scaleCLE_symm hL) (fun x _ ↦ by rw [(scaleCLE hL).symm.fderiv])
    (abs_det_cle_pos (scaleCLE hL).symm) (fun x _ ↦ by rw [(scaleCLE hL).symm.fderiv]) v] with x hx
  rw [(scaleCLE hL).symm.fderiv, adjoint_real_clm_apply, ContinuousLinearEquiv.coe_coe,
    scaleCLE_symm_apply, mul_one] at hx
  exact hx

/-- The continuous representative of `edgeRescaleH1 hL u` at `y ∈ [0, 1]` is `u(L * y)`. -/
theorem edgeRepC0_edgeRescaleH1 {L : ℝ} (hL : 0 < L) (h1 : (0 : ℝ) < 1) (u : EdgeH1 L)
    (y : Icc (0 : ℝ) 1) :
    edgeRepC0 h1 (edgeRescaleH1 hL u) y =
      edgeRepC0 hL u
        ⟨L * y.val, ⟨mul_nonneg hL.le y.2.1, mul_le_of_le_one_right hL.le y.2.2⟩⟩ := by
  let scaleIcc : C(Icc (0 : ℝ) 1, Icc 0 L) :=
    ⟨fun t ↦ ⟨L * t.val, ⟨mul_nonneg hL.le t.2.1, mul_le_of_le_one_right hL.le t.2.2⟩⟩,
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩
  have hrep : edgeRepC0 h1 (edgeRescaleH1 hL u) = (edgeRepC0 hL u).comp scaleIcc := by
    apply (edgeRepC0_eq_iff h1 _ _).mpr
    have hmap := map_restrict_le_smul_restrict_of_differentiableOn volume
      (edgeOpen 1).isOpen (scaleCLE hL).differentiable.differentiableOn
      (scaleCLE hL).injective.injOn (mapsTo_scaleCLE hL) (abs_det_cle_pos (scaleCLE hL))
      (fun x _ ↦ by rw [(scaleCLE hL).fderiv])
    have hpull := ae_comp_of_map_absolutelyContinuous
      ((scaleCLE hL).continuous.continuousOn.aemeasurable measurableSet_Ioo)
      (Measure.absolutelyContinuous_of_le_smul hmap) (edgeValueL2_ae_eq_edgeRepC0 hL u)
    filter_upwards [edgeValueL2_edgeRescaleH1_ae hL u, hpull,
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htI
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htI
    have hLtIcc : L * t ∈ Icc 0 L := Ioo_subset_Icc_self (mapsTo_scaleCLE hL htI)
    rw [ht1]; change edgeValueL2 L u (scaleCLE hL t) = _
    rw [ht2, projIcc_of_mem zero_le_one htIcc, scaleCLE_apply, projIcc_of_mem hL.le hLtIcc]; rfl
  exact congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f y) hrep

@[simp]
theorem edgeTrace0_edgeRescaleH1 {L : ℝ} (hL : 0 < L) (h1 : (0 : ℝ) < 1) (u : EdgeH1 L) :
    edgeTrace0 h1 (edgeRescaleH1 hL u) = edgeTrace0 hL u := by
  rw [edgeTrace0_eq_edgeRepC0 h1, edgeRepC0_edgeRescaleH1 hL h1 u, edgeTrace0_eq_edgeRepC0 hL]
  congr 1; ext; simp

@[simp]
theorem edgeTraceL_edgeRescaleH1 {L : ℝ} (hL : 0 < L) (h1 : (0 : ℝ) < 1) (u : EdgeH1 L) :
    edgeTraceL h1 (edgeRescaleH1 hL u) = edgeTraceL hL u := by
  rw [edgeTraceL_eq_edgeRepC0 h1, edgeRepC0_edgeRescaleH1 hL h1 u, edgeTraceL_eq_edgeRepC0 hL]
  congr 1; ext; simp

@[simp]
theorem edgeTrace0_edgeRescaleH1_symm {L : ℝ} (hL : 0 < L) (h1 : (0 : ℝ) < 1) (v : EdgeH1 1) :
    edgeTrace0 hL ((edgeRescaleH1 hL).symm v) = edgeTrace0 h1 v := by
  simpa using (edgeTrace0_edgeRescaleH1 hL h1 ((edgeRescaleH1 hL).symm v)).symm

@[simp]
theorem edgeTraceL_edgeRescaleH1_symm {L : ℝ} (hL : 0 < L) (h1 : (0 : ℝ) < 1) (v : EdgeH1 1) :
    edgeTraceL hL ((edgeRescaleH1 hL).symm v) = edgeTraceL h1 v := by
  simpa using (edgeTraceL_edgeRescaleH1 hL h1 ((edgeRescaleH1 hL).symm v)).symm

/-- Linear change of variables `x = L * y` on `(0, L)` (`0 < L`). -/
theorem setIntegral_Ioo_comp_mul_left {L : ℝ} (hL : 0 < L) (F : ℝ → ℝ) :
    ∫ x in Ioo 0 L, F x = L * ∫ y in Ioo 0 1, F (L * y) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le hL.le,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun x ↦ F x) hL.ne']
  simp [smul_eq_mul, mul_inv_cancel_left₀ hL.ne']

/-- Weighted weak-derivative integral change of variables under `edgeRescaleH1 hL`:
`∫_0^L k(x) u'(x) v'(x) dx = ∫_0^1 (k(L y) / L) (ũ)'(y) (ṽ)'(y) dy`. -/
theorem setIntegral_mul_edgeDerivL2_eq_edgeRescaleH1 {L : ℝ} (hL : 0 < L) (k : ℝ → ℝ)
    (u v : EdgeH1 L) :
    ∫ x in Ioo 0 L, k x * edgeDerivL2 L u x * edgeDerivL2 L v x =
      ∫ y in Ioo 0 1, (k (L * y) / L) *
        edgeDerivL2 1 (edgeRescaleH1 hL u) y * edgeDerivL2 1 (edgeRescaleH1 hL v) y := by
  rw [setIntegral_Ioo_comp_mul_left hL, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [edgeDerivL2_edgeRescaleH1_ae hL u, edgeDerivL2_edgeRescaleH1_ae hL v]
    with y hu hv
  rw [hu, hv]; field_simp [hL.ne']

/-- Derivative `L²` inner-product scaling under `edgeRescaleH1 hL`. -/
theorem inner_edgeDerivL2_edgeRescaleH1 {L : ℝ} (hL : 0 < L) (u v : EdgeH1 L) :
    ⟪edgeDerivL2 1 (edgeRescaleH1 hL u), edgeDerivL2 1 (edgeRescaleH1 hL v)⟫_ℝ =
      L * ⟪edgeDerivL2 L u, edgeDerivL2 L v⟫_ℝ := by
  rw [inner_edgeL2_eq_setIntegral, inner_edgeL2_eq_setIntegral, setIntegral_Ioo_comp_mul_left hL,
    ← mul_assoc, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [edgeDerivL2_edgeRescaleH1_ae hL u, edgeDerivL2_edgeRescaleH1_ae hL v]
    with y hu hv
  rw [hu, hv]; ring

/-- Value `L²` inner-product scaling under `edgeRescaleH1 hL`. -/
theorem inner_edgeValueL2_edgeRescaleH1 {L : ℝ} (hL : 0 < L) (u v : EdgeH1 L) :
    ⟪edgeValueL2 1 (edgeRescaleH1 hL u), edgeValueL2 1 (edgeRescaleH1 hL v)⟫_ℝ =
      L⁻¹ * ⟪edgeValueL2 L u, edgeValueL2 L v⟫_ℝ := by
  rw [inner_edgeL2_eq_setIntegral, inner_edgeL2_eq_setIntegral, setIntegral_Ioo_comp_mul_left hL,
    inv_mul_cancel_left₀ hL.ne']
  refine integral_congr_ae ?_
  filter_upwards [edgeValueL2_edgeRescaleH1_ae hL u, edgeValueL2_edgeRescaleH1_ae hL v]
    with y hu hv
  rw [hu, hv]

end Papers.arxiv_2407_06661
