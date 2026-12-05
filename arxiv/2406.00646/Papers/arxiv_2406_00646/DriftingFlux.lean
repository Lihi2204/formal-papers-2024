module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Bailie, Henk A. Dijkstra, Bernd
   Krauskopf, "A detailed analysis of the origin of deep-decoupling oscillations",
   arXiv:2406.00646, https://arxiv.org/abs/2406.00646. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2406_00646.Model

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Non-Autonomous Drifting Virtual Salinity Flux and Adiabatic Tracking

This module formalizes Section 6 ("Drifting virtual salinity flux") of Bailie, Dijkstra, and
Krauskopf (arXiv:2406.00646), analyzing the adjusted two-box Welander model under a linearly
ramped virtual salinity flux:

1. **Linear ramp virtual salinity flux**: `driftingMu μStart μEnd r t = (1 - r * t) * μStart +
   r * t * μEnd` with endpoint evaluations (`driftingMu_zero`, `driftingMu_inv`), convex-hull
   bounds (`driftingMu_mem_Icc`), strict monotonicity (`strictAntiOn_driftingMu`), and exact
   derivative (`hasDerivAt_driftingMu`).
2. **Non-autonomous drifting Welander vector field**: `driftingWelanderField` with `@[simp]`
   coordinate evaluations and joint continuity (`continuous_driftingWelanderField`).
3. **Compact-box Lipschitz bound and exact non-autonomous flow**: an explicit Lipschitz bound
   `lipschitzOnWith_welanderField_box` on closed boxes `[a₀, b₀] × [a₁, b₁]` proved via
   `convExchangeDeriv1_le` and the mean value theorem, together with the canonical box-clamped
   Picard flow `driftingSol` on `[0, T_end]`, forward invariance of `absorbingBox κ₁ μStart`
   (`driftingSol_mem_absorbingBox`), exact unclamped ODE solving (`hasDerivWithinAt_driftingSol`,
   `hasDerivAt_driftingSol`), and Grönwall uniqueness (`eq_driftingSol_of_hasDerivWithinAt`).
4. **Quantitative adiabatic Grönwall tracking**: `dist_driftingSol_frozenSol_le` comparing
   `driftingSol` on any subwindow `[t₁, t₂] ⊆ [0, T_end]` against a frozen-flux trajectory at
   `driftingMu μStart μEnd r t₁`, and uniform convergence to the frozen-parameter trajectory in
   the slow-drift limit `r → 0⁺` (`tendsto_driftingSol_frozenSol_of_driftRate_zero`).
5. **Threshold crossing order and canonical ramp witness**: `rampCrossingTime`,
   `driftingMu_rampCrossingTime`, the five-phase transition partition
   `drifting_regime_transition_order`, and the benchmark witness `canonicalRamp_witness` for
   `μStart = 0.32`, `μEnd = 0.11`, `r = 0.001`, `η = -0.17`, `eps = 0.009`, `T_end = 1000` across
   the observation windows `[5, 25]`, `[300, 320]`, and `[950, 970]`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `driftingMu`, `driftingMu_def`, `driftingMu_zero`, `driftingMu_inv`, `driftingMu_mem_Icc`,
  `strictAntiOn_driftingMu`, `hasDerivAt_driftingMu`.
* `driftingWelanderField`, `driftingWelanderField_def`, `driftingWelanderField_apply_zero`,
  `driftingWelanderField_apply_one`, `continuous_driftingWelanderField`.
* `closedBox`, `welanderBoxLipConst`, `lipschitzOnWith_welanderField_box`, `driftingSol`,
  `driftingSol_zero`, `driftingSol_mem_absorbingBox`, `hasDerivWithinAt_driftingSol`,
  `hasDerivAt_driftingSol`, `eq_driftingSol_of_hasDerivWithinAt`.
* `dist_driftingSol_frozenSol_le`, `dist_driftingSol_frozenSol_exp_le`,
  `tendsto_driftingSol_frozenSol_of_driftRate_zero`.
* `rampCrossingTime`, `driftingMu_rampCrossingTime`, `drifting_regime_transition_order`,
  `canonicalRamp_witness`.

## Source correspondence

* Section 6 ("Drifting virtual salinity flux"), Eq. (10) and Fig. 8 of
  `BDK_AMOC_ARVIX.tex`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Linear Ramp Virtual Salinity Flux -/

section LinearRamp

/-- Linearly ramped virtual salinity flux `μ(t) = (1 - r * t) * μStart + r * t * μEnd`. -/
def driftingMu (μStart μEnd r t : ℝ) : ℝ :=
  (1 - r * t) * μStart + r * t * μEnd

/-- Defining equation for `driftingMu`. -/
theorem driftingMu_def (μStart μEnd r t : ℝ) :
    driftingMu μStart μEnd r t = (1 - r * t) * μStart + r * t * μEnd := rfl

/-- Initial value of `driftingMu` at `t = 0`. -/
@[simp]
theorem driftingMu_zero (μStart μEnd r : ℝ) :
    driftingMu μStart μEnd r 0 = μStart := by
  simp [driftingMu_def]

/-- Terminal value of `driftingMu` at `t = r⁻¹` for `r ≠ 0`. -/
@[simp]
theorem driftingMu_inv (μStart μEnd : ℝ) {r : ℝ} (hr : r ≠ 0) :
    driftingMu μStart μEnd r r⁻¹ = μEnd := by
  rw [driftingMu_def, mul_inv_cancel₀ hr]
  ring

/-- Terminal value of `driftingMu` at `t = 1 / r` for `r ≠ 0`. -/
theorem driftingMu_one_div (μStart μEnd : ℝ) {r : ℝ} (hr : r ≠ 0) :
    driftingMu μStart μEnd r (1 / r) = μEnd := by
  rw [one_div]
  exact driftingMu_inv μStart μEnd hr

/-- Convex-hull containment `driftingMu μStart μEnd r t ∈ [min μStart μEnd, max μStart μEnd]`
for `0 ≤ r`, `0 ≤ t`, and `r * t ≤ 1`. -/
theorem driftingMu_mem_Icc {μStart μEnd r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r * t ≤ 1) :
    driftingMu μStart μEnd r t ∈ Set.Icc (min μStart μEnd) (max μStart μEnd) := by
  have h0 : 0 ≤ r * t := mul_nonneg hr ht
  have h1 : 0 ≤ 1 - r * t := sub_nonneg.mpr hrt
  have hmin1 : min μStart μEnd ≤ μStart := min_le_left _ _
  have hmin2 : min μStart μEnd ≤ μEnd := min_le_right _ _
  have hmax1 : μStart ≤ max μStart μEnd := le_max_left _ _
  have hmax2 : μEnd ≤ max μStart μEnd := le_max_right _ _
  rw [Set.mem_Icc, driftingMu_def]
  constructor
  · calc min μStart μEnd
        = (1 - r * t) * min μStart μEnd + r * t * min μStart μEnd := by ring
      _ ≤ (1 - r * t) * μStart + r * t * μEnd := by gcongr
  · calc (1 - r * t) * μStart + r * t * μEnd
        ≤ (1 - r * t) * max μStart μEnd + r * t * max μStart μEnd := by gcongr
      _ = max μStart μEnd := by ring

/-- Upper bound `driftingMu μStart μEnd r t ≤ μStart` when `μEnd ≤ μStart`, `0 ≤ r`, and `0 ≤ t`. -/
theorem driftingMu_le_start {μStart μEnd r t : ℝ}
    (hμ : μEnd ≤ μStart) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    driftingMu μStart μEnd r t ≤ μStart := by
  rw [driftingMu_def]
  have hdiff : μStart - ((1 - r * t) * μStart + r * t * μEnd) = r * t * (μStart - μEnd) := by
    ring
  have hnn : 0 ≤ r * t * (μStart - μEnd) :=
    mul_nonneg (mul_nonneg hr ht) (sub_nonneg.mpr hμ)
  linarith

/-- Lower bound `μEnd ≤ driftingMu μStart μEnd r t` when `μEnd ≤ μStart` and `r * t ≤ 1`. -/
theorem end_le_driftingMu {μStart μEnd r t : ℝ} (hμ : μEnd ≤ μStart) (hrt : r * t ≤ 1) :
    μEnd ≤ driftingMu μStart μEnd r t := by
  rw [driftingMu_def]
  have hdiff : (1 - r * t) * μStart + r * t * μEnd - μEnd = (1 - r * t) * (μStart - μEnd) := by
    ring
  have hnn : 0 ≤ (1 - r * t) * (μStart - μEnd) :=
    mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hμ)
  linarith

/-- Nonnegativity of `driftingMu μStart μEnd r t` when `0 ≤ μEnd ≤ μStart` and `r * t ≤ 1`. -/
theorem driftingMu_nonneg {μStart μEnd r t : ℝ}
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hrt : r * t ≤ 1) :
    0 ≤ driftingMu μStart μEnd r t :=
  hμEnd.trans (end_le_driftingMu hμ hrt)

/-- Difference identity for `driftingMu` at two times `t₁` and `t₂`. -/
theorem driftingMu_sub_driftingMu (μStart μEnd r t₁ t₂ : ℝ) :
    driftingMu μStart μEnd r t₁ - driftingMu μStart μEnd r t₂ =
      r * (μEnd - μStart) * (t₁ - t₂) := by
  rw [driftingMu_def, driftingMu_def]
  ring

/-- Global strict antitonicity of `driftingMu μStart μEnd r` for `μEnd < μStart` and `0 < r`. -/
theorem strictAnti_driftingMu {μStart μEnd r : ℝ} (hμ : μEnd < μStart) (hr : 0 < r) :
    StrictAnti (driftingMu μStart μEnd r) := by
  intro t₁ t₂ ht
  rw [← sub_pos, driftingMu_sub_driftingMu]
  have hdiff : driftingMu μStart μEnd r t₁ - driftingMu μStart μEnd r t₂ =
      r * (μStart - μEnd) * (t₂ - t₁) := by
    rw [driftingMu_sub_driftingMu]
    ring
  have hpos : 0 < r * (μStart - μEnd) * (t₂ - t₁) :=
    mul_pos (mul_pos hr (sub_pos.mpr hμ)) (sub_pos.mpr ht)
  linarith

/-- Strict antitonicity of `driftingMu μStart μEnd r` on any subset `s : Set ℝ` for `μEnd < μStart`
and `0 < r`. -/
theorem strictAntiOn_driftingMu {μStart μEnd r : ℝ} (hμ : μEnd < μStart) (hr : 0 < r)
    (s : Set ℝ) :
    StrictAntiOn (driftingMu μStart μEnd r) s :=
  (strictAnti_driftingMu hμ hr).strictAntiOn s

/-- Exact derivative `HasDerivAt` of `driftingMu μStart μEnd r` at any time `t : ℝ`. -/
theorem hasDerivAt_driftingMu (μStart μEnd r t : ℝ) :
    HasDerivAt (driftingMu μStart μEnd r) (r * (μEnd - μStart)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - r * s) * μStart) ((-r) * μStart) t := by
    simpa using (((hasDerivAt_id' t).const_mul r).const_sub 1).mul_const μStart
  have h2 : HasDerivAt (fun s : ℝ ↦ r * s * μEnd) (r * μEnd) t := by
    simpa using ((hasDerivAt_id' t).const_mul r).mul_const μEnd
  exact (h1.add h2).congr_deriv (by ring)

/-- Continuity of `driftingMu μStart μEnd r`. -/
theorem continuous_driftingMu (μStart μEnd r : ℝ) : Continuous (driftingMu μStart μEnd r) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_driftingMu μStart μEnd r t).continuousAt

end LinearRamp

/-! ## 2. Non-Autonomous Drifting Welander Vector Field -/

section DriftingVectorField

/-- Non-autonomous vector field of the adjusted Welander model with linearly ramped virtual
salinity flux `driftingMu μStart μEnd r t`. -/
def driftingWelanderField (κ₁ κ₂ eps μStart μEnd r η t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r t) η z

/-- Defining equation for `driftingWelanderField`. -/
theorem driftingWelanderField_def (κ₁ κ₂ eps μStart μEnd r η t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t z =
      welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r t) η z := rfl

/-- First coordinate (`dx/dt`) of `driftingWelanderField`. -/
@[simp]
theorem driftingWelanderField_apply_zero (κ₁ κ₂ eps μStart μEnd r η t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t z 0 =
      1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0 := rfl

/-- Second coordinate (`dy/dt`) of `driftingWelanderField`. -/
@[simp]
theorem driftingWelanderField_apply_one (κ₁ κ₂ eps μStart μEnd r η t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t z 1 =
      driftingMu μStart μEnd r t - convExchange2D κ₁ κ₂ eps η z * z 1 := rfl

private lemma continuous_vec2_of_continuous {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ vec2 (f x) (g x)) := by
  have heq : (fun x ↦ vec2 (f x) (g x)) = fun x ↦ f x • vec2 1 0 + g x • vec2 0 1 := by
    ext x i
    fin_cases i <;> simp
  rw [heq]
  exact (hf.smul continuous_const).add (hg.smul continuous_const)

private lemma continuous_convExchange2D (κ₁ κ₂ eps η : ℝ) :
    Continuous (convExchange2D κ₁ κ₂ eps η) := by
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have htanh : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.tanh ((z 1 - z 0 - η) / eps)) :=
    Real.continuous_tanh.comp (((h1.sub h0).sub continuous_const).div_const eps)
  have heq : convExchange2D κ₁ κ₂ eps η = fun z : EuclideanSpace ℝ (Fin 2) ↦
      κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + Real.tanh ((z 1 - z 0 - η) / eps)) := by
    ext z
    rfl
  rw [heq]
  exact continuous_const.add (continuous_const.mul (continuous_const.add htanh))

/-- Continuity of the autonomous `welanderField` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_welanderField (κ₁ κ₂ eps μ η : ℝ) :
    Continuous (welanderField κ₁ κ₂ eps μ η) := by
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hK := continuous_convExchange2D κ₁ κ₂ eps η
  exact continuous_vec2_of_continuous
    ((continuous_const.sub h0).sub (hK.mul h0))
    (continuous_const.sub (hK.mul h1))

/-- Joint continuity of `Function.uncurry (driftingWelanderField κ₁ κ₂ eps μStart μEnd r η)` on
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_driftingWelanderField (κ₁ κ₂ eps μStart μEnd r η : ℝ) :
    Continuous (Function.uncurry (driftingWelanderField κ₁ κ₂ eps μStart μEnd r η)) := by
  have h0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  have hK : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      convExchange2D κ₁ κ₂ eps η p.2) :=
    (continuous_convExchange2D κ₁ κ₂ eps η).comp continuous_snd
  have hμ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      driftingMu μStart μEnd r p.1) :=
    (continuous_driftingMu μStart μEnd r).comp continuous_fst
  exact continuous_vec2_of_continuous
    ((continuous_const.sub h0).sub (hK.mul h0))
    (hμ.sub (hK.mul h1))

end DriftingVectorField

/-! ## 3. Compact-Box Lipschitz Bound and Box-Clamped Non-Autonomous Flow -/

section BoxLipschitzAndFlow

/-- Closed rectangular box `[a₀, b₀] × [a₁, b₁]` in `EuclideanSpace ℝ (Fin 2)`. -/
def closedBox (a₀ b₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Set.Icc a₀ b₀ ∧ z 1 ∈ Set.Icc a₁ b₁}

/-- Defining equation for `closedBox`. -/
theorem closedBox_def (a₀ b₀ a₁ b₁ : ℝ) :
    closedBox a₀ b₀ a₁ b₁ = {z | z 0 ∈ Set.Icc a₀ b₀ ∧ z 1 ∈ Set.Icc a₁ b₁} := rfl

/-- Membership characterization for `closedBox`. -/
@[simp, grind =]
theorem mem_closedBox_iff {a₀ b₀ a₁ b₁ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ closedBox a₀ b₀ a₁ b₁ ↔ z 0 ∈ Set.Icc a₀ b₀ ∧ z 1 ∈ Set.Icc a₁ b₁ := Iff.rfl

/-- Characterization of `absorbingBox κ₁ μ` as `closedBox 0 1 0 (μ / κ₁)`. -/
theorem absorbingBox_eq_closedBox (κ₁ μ : ℝ) :
    absorbingBox κ₁ μ = closedBox 0 1 0 (μ / κ₁) := by
  ext z
  rw [mem_absorbingBox_iff, mem_closedBox_iff, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- Explicit Lipschitz constant for `welanderField` on `closedBox a₀ b₀ a₁ b₁`. -/
def welanderBoxLipConst (κ₁ κ₂ eps a₀ b₀ a₁ b₁ : ℝ) : ℝ :=
  1 + 2 * max |κ₁| |κ₂| + (max |a₀| |b₀| + max |a₁| |b₁|) * ((κ₂ - κ₁) / eps)

/-- Defining equation for `welanderBoxLipConst`. -/
theorem welanderBoxLipConst_def (κ₁ κ₂ eps a₀ b₀ a₁ b₁ : ℝ) :
    welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁ =
      1 + 2 * max |κ₁| |κ₂| + (max |a₀| |b₀| + max |a₁| |b₁|) * ((κ₂ - κ₁) / eps) := rfl

/-- Lower bound `1 ≤ welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁` for `κ₁ ≤ κ₂` and `0 < eps`. -/
theorem one_le_welanderBoxLipConst {κ₁ κ₂ eps : ℝ} (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (a₀ b₀ a₁ b₁ : ℝ) :
    1 ≤ welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁ := by
  rw [welanderBoxLipConst_def]
  have h1 : 0 ≤ 2 * max |κ₁| |κ₂| := by positivity
  have h2 : 0 ≤ (max |a₀| |b₀| + max |a₁| |b₁|) * ((κ₂ - κ₁) / eps) :=
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hκ) heps.le)
  linarith

/-- Nonnegativity of `welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁` for `κ₁ ≤ κ₂` and `0 < eps`. -/
theorem welanderBoxLipConst_nonneg {κ₁ κ₂ eps : ℝ} (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (a₀ b₀ a₁ b₁ : ℝ) :
    0 ≤ welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁ :=
  zero_le_one.trans (one_le_welanderBoxLipConst hκ heps a₀ b₀ a₁ b₁)

private lemma abs_le_max_abs_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |x| ≤ max |a| |b| := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    exact (hx.2.trans (le_abs_self b)).trans (le_max_right _ _)
  · rw [abs_of_nonpos hx0]
    exact ((neg_le_neg hx.1).trans (neg_le_abs a)).trans (le_max_left _ _)

private lemma abs_coord0_le_norm (z : EuclideanSpace ℝ (Fin 2)) : |z 0| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0

private lemma abs_coord1_le_norm (z : EuclideanSpace ℝ (Fin 2)) : |z 1| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1

private lemma norm_le_abs_coord0_add_abs_coord1 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ≤ |z 0| + |z 1| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (z 0), sq_abs (z 1), abs_nonneg (z 0), abs_nonneg (z 1)]

private lemma abs_convExchange_sub_le {κ₁ κ₂ eps : ℝ} (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (η ρ₁ ρ₂ : ℝ) :
    |convExchange κ₁ κ₂ eps η ρ₁ - convExchange κ₁ κ₂ eps η ρ₂| ≤
      ((κ₂ - κ₁) / (2 * eps)) * |ρ₁ - ρ₂| := by
  have hderiv : ∀ ρ : ℝ,
      HasDerivWithinAt (convExchange κ₁ κ₂ eps η) (convExchangeDeriv1 κ₁ κ₂ eps η ρ)
        Set.univ ρ :=
    fun ρ ↦ (hasDerivAt_convExchange κ₁ κ₂ eps η ρ heps.ne').hasDerivWithinAt
  have hslope : 0 ≤ (κ₂ - κ₁) / (2 * eps) := div_nonneg (sub_nonneg.mpr hκ) (by positivity)
  let C : ℝ≥0 := ⟨(κ₂ - κ₁) / (2 * eps), hslope⟩
  have hbound : ∀ ρ ∈ Set.univ, ‖convExchangeDeriv1 κ₁ κ₂ eps η ρ‖₊ ≤ C := fun ρ _ ↦ by
    have hnn : 0 ≤ convExchangeDeriv1 κ₁ κ₂ eps η ρ := by
      rw [convExchangeDeriv1_def]
      exact div_nonneg (sub_nonneg.mpr hκ) (by positivity)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact convExchangeDeriv1_le hκ heps η ρ
  have hlip : LipschitzOnWith C (convExchange κ₁ κ₂ eps η) Set.univ :=
    convex_univ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (fun ρ _ ↦ hderiv ρ) hbound
  have hd := hlip.dist_le_mul ρ₁ (Set.mem_univ ρ₁) ρ₂ (Set.mem_univ ρ₂)
  rw [Real.dist_eq, Real.dist_eq] at hd
  exact hd

private lemma abs_convExchange2D_sub_le {κ₁ κ₂ eps : ℝ} (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (η : ℝ) (z w : EuclideanSpace ℝ (Fin 2)) :
    |convExchange2D κ₁ κ₂ eps η z - convExchange2D κ₁ κ₂ eps η w| ≤
      ((κ₂ - κ₁) / eps) * ‖z - w‖ := by
  have hK := abs_convExchange_sub_le hκ heps η (density z) (density w)
  have hρ : |density z - density w| ≤ 2 * ‖z - w‖ := by
    rw [density_def, density_def]
    have heq : z 1 - z 0 - (w 1 - w 0) = (z 1 - w 1) - (z 0 - w 0) := by ring
    rw [heq]
    have h0 : |z 0 - w 0| ≤ ‖z - w‖ := by simpa using abs_coord0_le_norm (z - w)
    have h1 : |z 1 - w 1| ≤ ‖z - w‖ := by simpa using abs_coord1_le_norm (z - w)
    exact (abs_sub _ _).trans (by linarith)
  have hslope : 0 ≤ (κ₂ - κ₁) / (2 * eps) := div_nonneg (sub_nonneg.mpr hκ) (by positivity)
  calc |convExchange2D κ₁ κ₂ eps η z - convExchange2D κ₁ κ₂ eps η w|
      ≤ ((κ₂ - κ₁) / (2 * eps)) * |density z - density w| := hK
    _ ≤ ((κ₂ - κ₁) / (2 * eps)) * (2 * ‖z - w‖) := mul_le_mul_of_nonneg_left hρ hslope
    _ = ((κ₂ - κ₁) / eps) * ‖z - w‖ := by ring

/-- **Compact-box Lipschitz bound**: for `κ₁ ≤ κ₂` and `0 < eps`, `welanderField κ₁ κ₂ eps μ η`
is Lipschitz on `closedBox a₀ b₀ a₁ b₁` with explicit constant
`welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁`. -/
theorem lipschitzOnWith_welanderField_box
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ ≤ κ₂) (heps : 0 < eps) (μ η a₀ b₀ a₁ b₁ : ℝ) :
    LipschitzOnWith
      ⟨welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁,
        welanderBoxLipConst_nonneg hκ heps a₀ b₀ a₁ b₁⟩
      (welanderField κ₁ κ₂ eps μ η) (closedBox a₀ b₀ a₁ b₁) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  set Kz : ℝ := convExchange2D κ₁ κ₂ eps η z
  set Kw : ℝ := convExchange2D κ₁ κ₂ eps η w
  set Mκ : ℝ := max |κ₁| |κ₂|
  set M₀ : ℝ := max |a₀| |b₀|
  set M₁ : ℝ := max |a₁| |b₁|
  set Lρ : ℝ := (κ₂ - κ₁) / eps
  have hKz : |Kz| ≤ Mκ := abs_le_max_abs_of_mem_Icc
    ⟨convExchange_ge_left hκ eps η (density z), convExchange_le_right hκ eps η (density z)⟩
  have hw0 : |w 0| ≤ M₀ := abs_le_max_abs_of_mem_Icc hw.1
  have hw1 : |w 1| ≤ M₁ := abs_le_max_abs_of_mem_Icc hw.2
  have hdz0 : |z 0 - w 0| ≤ ‖z - w‖ := by simpa using abs_coord0_le_norm (z - w)
  have hdz1 : |z 1 - w 1| ≤ ‖z - w‖ := by simpa using abs_coord1_le_norm (z - w)
  have hdK : |Kz - Kw| ≤ Lρ * ‖z - w‖ := abs_convExchange2D_sub_le hκ heps η z w
  have hLρ : 0 ≤ Lρ := div_nonneg (sub_nonneg.mpr hκ) heps.le
  have hMκ : 0 ≤ Mκ := by positivity
  have hF0 : |(welanderField κ₁ κ₂ eps μ η z - welanderField κ₁ κ₂ eps μ η w) 0| ≤
      (1 + Mκ + M₀ * Lρ) * ‖z - w‖ := by
    simp only [PiLp.sub_apply, welanderField_apply_zero]
    have heq : 1 - z 0 - Kz * z 0 - (1 - w 0 - Kw * w 0) =
        -(1 + Kz) * (z 0 - w 0) - w 0 * (Kz - Kw) := by ring
    rw [heq]
    have h1 : |-(1 + Kz) * (z 0 - w 0)| ≤ (1 + Mκ) * ‖z - w‖ := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul ((abs_add_le 1 Kz).trans (by norm_num; linarith))
        hdz0 (abs_nonneg _) (by positivity)
    have h2 : |w 0 * (Kz - Kw)| ≤ M₀ * Lρ * ‖z - w‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul hw0 hdK (abs_nonneg _) (by positivity)
    calc |-(1 + Kz) * (z 0 - w 0) - w 0 * (Kz - Kw)|
        ≤ |-(1 + Kz) * (z 0 - w 0)| + |w 0 * (Kz - Kw)| := abs_sub _ _
      _ ≤ (1 + Mκ) * ‖z - w‖ + M₀ * Lρ * ‖z - w‖ := add_le_add h1 h2
      _ = (1 + Mκ + M₀ * Lρ) * ‖z - w‖ := by ring
  have hF1 : |(welanderField κ₁ κ₂ eps μ η z - welanderField κ₁ κ₂ eps μ η w) 1| ≤
      (Mκ + M₁ * Lρ) * ‖z - w‖ := by
    simp only [PiLp.sub_apply, welanderField_apply_one]
    have heq : μ - Kz * z 1 - (μ - Kw * w 1) = -Kz * (z 1 - w 1) - w 1 * (Kz - Kw) := by ring
    rw [heq]
    have h1 : |-Kz * (z 1 - w 1)| ≤ Mκ * ‖z - w‖ := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul hKz hdz1 (abs_nonneg _) hMκ
    have h2 : |w 1 * (Kz - Kw)| ≤ M₁ * Lρ * ‖z - w‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul hw1 hdK (abs_nonneg _) (by positivity)
    calc |-Kz * (z 1 - w 1) - w 1 * (Kz - Kw)|
        ≤ |-Kz * (z 1 - w 1)| + |w 1 * (Kz - Kw)| := abs_sub _ _
      _ ≤ Mκ * ‖z - w‖ + M₁ * Lρ * ‖z - w‖ := add_le_add h1 h2
      _ = (Mκ + M₁ * Lρ) * ‖z - w‖ := by ring
  calc ‖welanderField κ₁ κ₂ eps μ η z - welanderField κ₁ κ₂ eps μ η w‖
      ≤ |(welanderField κ₁ κ₂ eps μ η z - welanderField κ₁ κ₂ eps μ η w) 0| +
          |(welanderField κ₁ κ₂ eps μ η z - welanderField κ₁ κ₂ eps μ η w) 1| :=
        norm_le_abs_coord0_add_abs_coord1 _
    _ ≤ (1 + Mκ + M₀ * Lρ) * ‖z - w‖ + (Mκ + M₁ * Lρ) * ‖z - w‖ := add_le_add hF0 hF1
    _ = welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁ * ‖z - w‖ := by
        rw [welanderBoxLipConst_def]
        ring

/-- Clamp real scalar `x` to the closed interval `[min a b, max a b]` (`[a, b]` when `a ≤ b`). -/
def clampScalar (a b x : ℝ) : ℝ := min (max a b) (max a x)

private lemma clampScalar_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampScalar a b x ∈ Set.Icc a b := by
  rw [clampScalar, max_eq_right hab]
  exact ⟨le_min hab (le_max_left a x), min_le_left b (max a x)⟩

private lemma clampScalar_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampScalar a b x = x := by
  rw [clampScalar, max_eq_right (hx.1.trans hx.2), max_eq_right hx.1, min_eq_right hx.2]

/-- Clamp a planar state `z` coordinatewise to `closedBox a₀ b₀ a₁ b₁`. -/
def clampBox (a₀ b₀ a₁ b₁ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (clampScalar a₀ b₀ (z 0)) (clampScalar a₁ b₁ (z 1))

private lemma clampBox_mem_closedBox {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (z : EuclideanSpace ℝ (Fin 2)) :
    clampBox a₀ b₀ a₁ b₁ z ∈ closedBox a₀ b₀ a₁ b₁ :=
  ⟨clampScalar_mem_Icc h₀ _, clampScalar_mem_Icc h₁ _⟩

private lemma clampBox_eq_self {a₀ b₀ a₁ b₁ : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedBox a₀ b₀ a₁ b₁) :
    clampBox a₀ b₀ a₁ b₁ z = z := by
  ext i
  fin_cases i
  · exact clampScalar_eq_self hz.1
  · exact clampScalar_eq_self hz.2

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  have h1 : max a x ≤ max a y + |x - y| :=
    max_le ((le_max_left a y).trans (le_add_of_nonneg_right (abs_nonneg (x - y))))
      (by linarith [le_max_right a y, le_abs_self (x - y)])
  have h2 : max a y ≤ max a x + |x - y| :=
    max_le ((le_max_left a x).trans (le_add_of_nonneg_right (abs_nonneg (x - y))))
      (by linarith [le_max_right a x, neg_le_abs (x - y)])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_min_sub_min_le (b x y : ℝ) : |min b x - min b y| ≤ |x - y| := by
  have h1 : min b x ≤ min b y + |x - y| := by
    have ha : min b x ≤ b + |x - y| := (min_le_left b x).trans (by linarith [abs_nonneg (x - y)])
    have hb : min b x ≤ y + |x - y| := (min_le_right b x).trans (by linarith [le_abs_self (x - y)])
    linarith [le_min ha hb, min_add_add_right b y |x - y|]
  have h2 : min b y ≤ min b x + |x - y| := by
    have ha : min b y ≤ b + |x - y| := (min_le_left b y).trans (by linarith [abs_nonneg (x - y)])
    have hb : min b y ≤ x + |x - y| := (min_le_right b y).trans (by linarith [neg_le_abs (x - y)])
    linarith [le_min ha hb, min_add_add_right b x |x - y|]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma norm_clampBox_sub_le (a₀ b₀ a₁ b₁ : ℝ) (z w : EuclideanSpace ℝ (Fin 2)) :
    ‖clampBox a₀ b₀ a₁ b₁ z - clampBox a₀ b₀ a₁ b₁ w‖ ≤ ‖z - w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, clampBox, vec2_apply_zero, vec2_apply_one, Real.norm_eq_abs, sq_abs]
  have h0 : |clampScalar a₀ b₀ (z 0) - clampScalar a₀ b₀ (w 0)| ≤ |z 0 - w 0| :=
    (abs_min_sub_min_le _ _ _).trans (abs_max_sub_max_le _ _ _)
  have h1 : |clampScalar a₁ b₁ (z 1) - clampScalar a₁ b₁ (w 1)| ≤ |z 1 - w 1| :=
    (abs_min_sub_min_le _ _ _).trans (abs_max_sub_max_le _ _ _)
  have hs0 : (clampScalar a₀ b₀ (z 0) - clampScalar a₀ b₀ (w 0)) ^ 2 ≤ (z 0 - w 0) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hs1 : (clampScalar a₁ b₁ (z 1) - clampScalar a₁ b₁ (w 1)) ^ 2 ≤ (z 1 - w 1) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

private lemma continuous_clampBox (a₀ b₀ a₁ b₁ : ℝ) :
    Continuous (clampBox a₀ b₀ a₁ b₁) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {w} hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  exact (norm_clampBox_sub_le a₀ b₀ a₁ b₁ w z).trans_lt hw

/-- Absorbing-box clamped drifting Welander vector field (equal to `driftingWelanderField` on
`closedBox a₀ b₀ a₁ b₁` and globally Lipschitz in state). -/
def clampedDriftingField (κ₁ κ₂ eps μStart μEnd r η a₀ b₀ a₁ b₁ t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t (clampBox a₀ b₀ a₁ b₁ z)

private lemma continuous_clampedDriftingField (κ₁ κ₂ eps μStart μEnd r η a₀ b₀ a₁ b₁ : ℝ) :
    Continuous (Function.uncurry (clampedDriftingField κ₁ κ₂ eps μStart μEnd r η a₀ b₀ a₁ b₁)) := by
  have heq : Function.uncurry (clampedDriftingField κ₁ κ₂ eps μStart μEnd r η a₀ b₀ a₁ b₁) =
      Function.uncurry (driftingWelanderField κ₁ κ₂ eps μStart μEnd r η) ∘
        fun p ↦ (p.1, clampBox a₀ b₀ a₁ b₁ p.2) := rfl
  rw [heq]
  exact (continuous_driftingWelanderField κ₁ κ₂ eps μStart μEnd r η).comp
    (continuous_fst.prodMk ((continuous_clampBox a₀ b₀ a₁ b₁).comp continuous_snd))

private lemma norm_clampedDriftingField_sub_le
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (μStart μEnd r η : ℝ) {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (t : ℝ) (z w : EuclideanSpace ℝ (Fin 2)) :
    ‖clampedDriftingField κ₁ κ₂ eps μStart μEnd r η a₀ b₀ a₁ b₁ t z -
        clampedDriftingField κ₁ κ₂ eps μStart μEnd r η a₀ b₀ a₁ b₁ t w‖ ≤
      welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁ * ‖z - w‖ := by
  have hlip := lipschitzOnWith_welanderField_box hκ heps (driftingMu μStart μEnd r t) η
    a₀ b₀ a₁ b₁
  have hdist := hlip.dist_le_mul (clampBox a₀ b₀ a₁ b₁ z) (clampBox_mem_closedBox h₀ h₁ z)
    (clampBox a₀ b₀ a₁ b₁ w) (clampBox_mem_closedBox h₀ h₁ w)
  rw [dist_eq_norm, dist_eq_norm] at hdist
  dsimp only [clampedDriftingField, driftingWelanderField]
  exact hdist.trans (mul_le_mul_of_nonneg_left (norm_clampBox_sub_le a₀ b₀ a₁ b₁ z w)
    (welanderBoxLipConst_nonneg hκ heps a₀ b₀ a₁ b₁))

/-- Canonical non-autonomous trajectory of the drifting Welander model on `[0, T_end]` starting
at `z₀`, constructed via `ODE.nonautFlow` applied to the absorbing-box clamped vector field. -/
def driftingSol (κ₁ κ₂ eps μStart μEnd r η T_end : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ODE.nonautFlow
    (clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 (μStart / κ₁))
    0 T_end 0 z₀ t

/-- Defining equation for `driftingSol`. -/
theorem driftingSol_def (κ₁ κ₂ eps μStart μEnd r η T_end : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t =
      ODE.nonautFlow
        (clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 (μStart / κ₁))
        0 T_end 0 z₀ t := rfl

/-- Initial value `driftingSol ... z₀ 0 = z₀` whenever `0 ≤ T_end`. -/
@[simp]
theorem driftingSol_zero (κ₁ κ₂ eps μStart μEnd r η : ℝ) {T_end : ℝ} (hT : 0 ≤ T_end)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ 0 = z₀ :=
  ODE.nonautFlow_init _ ⟨le_rfl, hT⟩ z₀

private lemma continuousOn_driftingSol_aux {κ₁ κ₂ eps μStart μEnd r η T_end : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps) (hμStart : 0 ≤ μStart) (hT : 0 ≤ T_end)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀) (Set.Icc 0 T_end) := by
  have heq : driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ =
      ODE.nonautFlow (clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 (μStart / κ₁))
        0 T_end 0 z₀ := funext (driftingSol_def κ₁ κ₂ eps μStart μEnd r η T_end z₀)
  rw [heq]
  exact ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩
    (continuous_clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 (μStart / κ₁)).continuousOn
    (fun t _ z w ↦ norm_clampedDriftingField_sub_le hκ heps μStart μEnd r η
      zero_le_one (div_nonneg hμStart hκ₁.le) t z w)
    z₀

private lemma hasDerivWithinAt_clamped_driftingSol (κ₁ κ₂ eps μStart μEnd r η T_end : ℝ)
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps) (hμStart : 0 ≤ μStart) (hT : 0 ≤ T_end)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Set.Icc 0 T_end) :
    HasDerivWithinAt (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀)
      (clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 (μStart / κ₁) t
        (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t))
      (Set.Icc 0 T_end) t := by
  have heq : driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ =
      ODE.nonautFlow (clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 (μStart / κ₁))
        0 T_end 0 z₀ := funext (driftingSol_def κ₁ κ₂ eps μStart μEnd r η T_end z₀)
  rw [heq]
  exact ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hT⟩
    (continuous_clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 (μStart / κ₁)).continuousOn
    (fun s _ z w ↦ norm_clampedDriftingField_sub_le hκ heps μStart μEnd r η
      zero_le_one (div_nonneg hμStart hκ₁.le) s z w)
    z₀ ht

private lemma icc_mem_nhdsWithin_Ici_of_lt {a b s : ℝ} (has : a ≤ s) (hsb : s < b) :
    Set.Icc a b ∈ 𝓝[Set.Ici s] s := by
  refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hsb)) ?_
  intro u hu
  exact ⟨has.trans hu.1, hu.2.le⟩

private lemma le_of_hasDerivWithinAt_nonpos_of_gt_Icc {y y' : ℝ → ℝ} {T B : ℝ}
    (hT : 0 ≤ T) (hy : ContinuousOn y (Set.Icc 0 T))
    (hyd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (y' s) (Set.Icc 0 T) s)
    (hy0 : y 0 ≤ B) (hdec : ∀ s ∈ Set.Ico 0 T, B < y s → y' s ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, y t ≤ B := by
  let yExt : ℝ → ℝ := fun s ↦ if s ≤ T then y s else y T
  have hyExt_eq_left : Set.EqOn yExt y (Set.Icc 0 T) := fun s hs ↦ ite_eq_left hs.2
  have hyExt_eq_right : Set.EqOn yExt (fun _ ↦ y T) (Set.Ici T) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hgt
    · exact ite_eq_left le_rfl
    · exact ite_eq_right (not_le.mpr hgt)
  have hIci_eq : Set.Ici (0 : ℝ) = Set.Icc 0 T ∪ Set.Ici T := by
    ext s
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hs
      by_cases hsT : s ≤ T
      · exact Or.inl ⟨hs, hsT⟩
      · exact Or.inr (le_of_not_ge hsT)
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact hT.trans h2
  have hyExt_cont : ContinuousOn yExt (Set.Ici 0) := by
    rw [hIci_eq]
    exact (hy.congr hyExt_eq_left).union_of_isClosed
      (continuousOn_const.congr hyExt_eq_right) isClosed_Icc isClosed_Ici
  let yExt' : ℝ → ℝ := fun s ↦ if s < T then y' s else 0
  have hyExt_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt yExt (yExt' s) (Set.Ici s) s := by
    intro s hs
    dsimp only [yExt']
    split_ifs with hsT
    · have hmem : Set.Icc 0 T ∈ 𝓝[Set.Ici s] s := icc_mem_nhdsWithin_Ici_of_lt hs hsT
      have hd := (hyd s ⟨hs, hsT.le⟩).mono_of_mem_nhdsWithin hmem
      exact hd.congr_of_eventuallyEq
        (Filter.mem_of_superset hmem fun u hu ↦ hyExt_eq_left hu)
        (hyExt_eq_left ⟨hs, hsT.le⟩)
    · have hTs : T ≤ s := le_of_not_gt hsT
      exact (hasDerivWithinAt_const s (Set.Ici s) (y T)).congr
        (fun u hu ↦ hyExt_eq_right (hTs.trans hu)) (hyExt_eq_right hTs)
  have hyExt0 : yExt 0 ≤ B := by simpa [yExt, hT] using hy0
  have hdecExt : ∀ s ∈ Set.Ici (0 : ℝ), B < yExt s → yExt' s ≤ 0 := by
    intro s hs hgt
    dsimp only [yExt']
    split_ifs with hsT
    · rw [hyExt_eq_left ⟨hs, hsT.le⟩] at hgt
      exact hdec s ⟨hs, hsT⟩ hgt
    · exact le_rfl
  have hres := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hyExt_cont hyExt_deriv hyExt0 hdecExt
  intro t ht
  rw [← hyExt_eq_left ht]
  exact hres t ht.1

/-- Forward invariance of `absorbingBox κ₁ μStart` along `driftingSol` on `[0, T_end]` when
`0 < κ₁ ≤ κ₂`, `0 < eps`, `0 ≤ μEnd ≤ μStart`, `0 ≤ r`, `r * T_end ≤ 1`, and `0 ≤ T_end`. -/
theorem driftingSol_mem_absorbingBox {κ₁ κ₂ eps μStart μEnd r η T_end : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hr : 0 ≤ r) (hrT : r * T_end ≤ 1)
    (hT : 0 ≤ T_end) {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ absorbingBox κ₁ μStart)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_end) :
    driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t ∈ absorbingBox κ₁ μStart := by
  have hμStart : 0 ≤ μStart := hμEnd.trans hμ
  set z := driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀
  set Bmax : ℝ := μStart / κ₁
  have hBmax : 0 ≤ Bmax := div_nonneg hμStart hκ₁.le
  set w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ clampBox 0 1 0 Bmax (z s)
  have hw_mem : ∀ s : ℝ, w s ∈ closedBox 0 1 0 Bmax :=
    fun s ↦ clampBox_mem_closedBox zero_le_one hBmax (z s)
  have hK : ∀ s : ℝ, κ₁ ≤ convExchange2D κ₁ κ₂ eps η (w s) :=
    fun s ↦ convExchange_ge_left hκ eps η (density (w s))
  have hz_cont : ContinuousOn z (Set.Icc 0 T_end) :=
    continuousOn_driftingSol_aux hκ₁ hκ heps hμStart hT z₀
  have hz_deriv : ∀ s ∈ Set.Icc 0 T_end,
      HasDerivWithinAt z
        (driftingWelanderField κ₁ κ₂ eps μStart μEnd r η s (w s))
        (Set.Icc 0 T_end) s :=
    fun s hs ↦ hasDerivWithinAt_clamped_driftingSol κ₁ κ₂ eps μStart μEnd r η T_end
      hκ₁ hκ heps hμStart hT z₀ hs
  have hx_deriv : ∀ s ∈ Set.Icc 0 T_end,
      HasDerivWithinAt (fun u ↦ z u 0)
        (1 - w s 0 - convExchange2D κ₁ κ₂ eps η (w s) * w s 0) (Set.Icc 0 T_end) s :=
    fun s hs ↦ (hasDerivWithinAt_euclideanSpace_fin2_iff.mp (hz_deriv s hs)).1
  have hy_deriv : ∀ s ∈ Set.Icc 0 T_end,
      HasDerivWithinAt (fun u ↦ z u 1)
        (driftingMu μStart μEnd r s - convExchange2D κ₁ κ₂ eps η (w s) * w s 1)
        (Set.Icc 0 T_end) s :=
    fun s hs ↦ (hasDerivWithinAt_euclideanSpace_fin2_iff.mp (hz_deriv s hs)).2
  have hx_cont : ContinuousOn (fun u ↦ z u 0) (Set.Icc 0 T_end) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hz_cont
  have hy_cont : ContinuousOn (fun u ↦ z u 1) (Set.Icc 0 T_end) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hz_cont
  have hz0_eq : z 0 = z₀ := driftingSol_zero κ₁ κ₂ eps μStart μEnd r η hT z₀
  rw [mem_absorbingBox_iff] at hz₀
  have hx_nonneg : ∀ s ∈ Set.Icc 0 T_end, 0 ≤ z s 0 := fun s hs ↦ by
    have hneg := le_of_hasDerivWithinAt_nonpos_of_gt_Icc hT hx_cont.neg
      (fun u hu ↦ (hx_deriv u hu).neg) (by change -z 0 0 ≤ 0; rw [hz0_eq]; linarith [hz₀.1])
      (fun u _ hgt ↦ by
        have hu0 : z u 0 < 0 := by dsimp at hgt; linarith
        have hw0 : w u 0 = 0 := by
          dsimp only [w]
          rw [clampBox, vec2_apply_zero, clampScalar, max_eq_right zero_le_one,
            max_eq_left hu0.le, min_eq_right zero_le_one]
        dsimp
        rw [hw0]
        linarith)
      s hs
    dsimp at hneg
    linarith
  have hx_le_one : ∀ s ∈ Set.Icc 0 T_end, z s 0 ≤ 1 :=
    le_of_hasDerivWithinAt_nonpos_of_gt_Icc hT hx_cont hx_deriv
      (by simpa [hz0_eq] using hz₀.2.1)
      (fun u _ hgt ↦ by
        have hw0 : w u 0 = 1 := by
          dsimp only [w]
          rw [clampBox, vec2_apply_zero, clampScalar, max_eq_right zero_le_one,
            max_eq_right (zero_le_one.trans hgt.le), min_eq_left hgt.le]
        rw [hw0]
        nlinarith [hK u])
  have hy_nonneg : ∀ s ∈ Set.Icc 0 T_end, 0 ≤ z s 1 := fun s hs ↦ by
    have hneg := le_of_hasDerivWithinAt_nonpos_of_gt_Icc hT hy_cont.neg
      (fun u hu ↦ (hy_deriv u hu).neg) (by change -z 0 1 ≤ 0; rw [hz0_eq]; linarith [hz₀.2.2.1])
      (fun u hu hgt ↦ by
        have hu1 : z u 1 < 0 := by dsimp at hgt; linarith
        have hw1 : w u 1 = 0 := by
          dsimp only [w]
          rw [clampBox, vec2_apply_one, clampScalar, max_eq_right hBmax,
            max_eq_left hu1.le, min_eq_right hBmax]
        have hru : r * u ≤ 1 := (mul_le_mul_of_nonneg_left hu.2.le hr).trans hrT
        have hμu : 0 ≤ driftingMu μStart μEnd r u := driftingMu_nonneg hμEnd hμ hru
        dsimp
        rw [hw1]
        linarith)
      s hs
    dsimp at hneg
    linarith
  have hy_le : ∀ s ∈ Set.Icc 0 T_end, z s 1 ≤ Bmax :=
    le_of_hasDerivWithinAt_nonpos_of_gt_Icc hT hy_cont hy_deriv
      (by simpa [hz0_eq, Bmax] using hz₀.2.2.2)
      (fun u hu hgt ↦ by
        have hw1 : w u 1 = Bmax := by
          dsimp only [w]
          rw [clampBox, vec2_apply_one, clampScalar, max_eq_right hBmax,
            max_eq_right (hBmax.trans hgt.le), min_eq_left hgt.le]
        have hμu : driftingMu μStart μEnd r u ≤ μStart :=
          driftingMu_le_start hμ hr hu.1
        have hprod : μStart ≤ convExchange2D κ₁ κ₂ eps η (w u) * Bmax := by
          calc μStart = κ₁ * Bmax := by dsimp [Bmax]; field_simp [hκ₁.ne']
            _ ≤ convExchange2D κ₁ κ₂ eps η (w u) * Bmax :=
                mul_le_mul_of_nonneg_right (hK u) hBmax
        rw [hw1]
        linarith)
  exact ⟨hx_nonneg t ht, hx_le_one t ht, hy_nonneg t ht, hy_le t ht⟩

/-- Exact within-interval ODE solution property for `driftingSol` on `[0, T_end]` when
`z₀ ∈ absorbingBox κ₁ μStart`. -/
theorem hasDerivWithinAt_driftingSol {κ₁ κ₂ eps μStart μEnd r η T_end : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hr : 0 ≤ r) (hrT : r * T_end ≤ 1)
    (hT : 0 ≤ T_end) {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ absorbingBox κ₁ μStart)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_end) :
    HasDerivWithinAt (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀)
      (driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t
        (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t))
      (Set.Icc 0 T_end) t := by
  have hμStart : 0 ≤ μStart := hμEnd.trans hμ
  have hmem := driftingSol_mem_absorbingBox (η := η) hκ₁ hκ heps hμEnd hμ hr hrT hT hz₀ ht
  rw [absorbingBox_eq_closedBox] at hmem
  have hd := hasDerivWithinAt_clamped_driftingSol κ₁ κ₂ eps μStart μEnd r η T_end
    hκ₁ hκ heps hμStart hT z₀ ht
  have heq_deriv :
      clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 (μStart / κ₁) t
        (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t) =
      driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t
        (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t) := by
    dsimp only [clampedDriftingField]
    rw [clampBox_eq_self hmem]
  exact hd.congr_deriv heq_deriv

/-- Exact interior ODE solution property `HasDerivAt` for `driftingSol` on `(0, T_end)` when
`z₀ ∈ absorbingBox κ₁ μStart`. -/
theorem hasDerivAt_driftingSol {κ₁ κ₂ eps μStart μEnd r η T_end : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hr : 0 ≤ r) (hrT : r * T_end ≤ 1)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ absorbingBox κ₁ μStart)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T_end) :
    HasDerivAt (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀)
      (driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t
        (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t))
      t :=
  (hasDerivWithinAt_driftingSol hκ₁ hκ heps hμEnd hμ hr hrT (ht.1.le.trans ht.2.le) hz₀
    (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Grönwall uniqueness on `[0, T_end]` for any continuous curve solving `driftingWelanderField`
within `[0, T_end]` starting at `z₀ ∈ absorbingBox κ₁ μStart`. -/
theorem eq_driftingSol_of_hasDerivWithinAt {κ₁ κ₂ eps μStart μEnd r η T_end : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hr : 0 ≤ r) (hrT : r * T_end ≤ 1)
    (hT : 0 ≤ T_end) {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ absorbingBox κ₁ μStart)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw₀ : w 0 = z₀)
    (hw : ∀ t ∈ Set.Icc 0 T_end,
      HasDerivWithinAt w (driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t (w t))
        (Set.Icc 0 T_end) t) :
    Set.EqOn w (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀) (Set.Icc 0 T_end) := by
  have hμStart : 0 ≤ μStart := hμEnd.trans hμ
  have hw_cont : ContinuousOn w (Set.Icc 0 T_end) := fun t ht ↦ (hw t ht).continuousWithinAt
  have hne : (Set.Icc (0 : ℝ) T_end).Nonempty := ⟨0, le_rfl, hT⟩
  have hcont0 : ContinuousOn (fun t ↦ w t 0) (Set.Icc 0 T_end) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hw_cont
  have hcont1 : ContinuousOn (fun t ↦ w t 1) (Set.Icc 0 T_end) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hw_cont
  obtain ⟨t0min, _, ht0min⟩ := isCompact_Icc.exists_isMinOn hne hcont0
  obtain ⟨t0max, _, ht0max⟩ := isCompact_Icc.exists_isMaxOn hne hcont0
  obtain ⟨t1min, _, ht1min⟩ := isCompact_Icc.exists_isMinOn hne hcont1
  obtain ⟨t1max, _, ht1max⟩ := isCompact_Icc.exists_isMaxOn hne hcont1
  set a₀ : ℝ := min 0 (w t0min 0)
  set b₀ : ℝ := max 1 (w t0max 0)
  set a₁ : ℝ := min 0 (w t1min 1)
  set b₁ : ℝ := max (μStart / κ₁) (w t1max 1)
  have ha₀ : a₀ ≤ 0 := min_le_left _ _
  have hb₀ : 1 ≤ b₀ := le_max_left _ _
  have ha₁ : a₁ ≤ 0 := min_le_left _ _
  have hb₁ : μStart / κ₁ ≤ b₁ := le_max_left _ _
  have h₀ : a₀ ≤ b₀ := ha₀.trans (zero_le_one.trans hb₀)
  have h₁ : a₁ ≤ b₁ := ha₁.trans ((div_nonneg hμStart hκ₁.le).trans hb₁)
  have hw_box : ∀ t ∈ Set.Icc 0 T_end, w t ∈ closedBox a₀ b₀ a₁ b₁ := fun t ht ↦ by
    have ht0_low : w t0min 0 ≤ w t 0 := ht0min ht
    have ht0_high : w t 0 ≤ w t0max 0 := ht0max ht
    have ht1_low : w t1min 1 ≤ w t 1 := ht1min ht
    have ht1_high : w t 1 ≤ w t1max 1 := ht1max ht
    exact ⟨⟨(min_le_right 0 (w t0min 0)).trans ht0_low,
        ht0_high.trans (le_max_right 1 (w t0max 0))⟩,
      ⟨(min_le_right 0 (w t1min 1)).trans ht1_low,
        ht1_high.trans (le_max_right (μStart / κ₁) (w t1max 1))⟩⟩
  have hz_box : ∀ t ∈ Set.Icc 0 T_end,
      driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t ∈ closedBox a₀ b₀ a₁ b₁ := fun t ht ↦ by
    have hmem := driftingSol_mem_absorbingBox (η := η) hκ₁ hκ heps hμEnd hμ hr hrT hT hz₀ ht
    rw [mem_absorbingBox_iff] at hmem
    exact ⟨⟨ha₀.trans hmem.1, hmem.2.1.trans hb₀⟩,
      ⟨ha₁.trans hmem.2.2.1, hmem.2.2.2.trans hb₁⟩⟩
  let Fbig := clampedDriftingField κ₁ κ₂ eps μStart μEnd r η a₀ b₀ a₁ b₁
  have hFbig_cont : ContinuousOn (Function.uncurry Fbig) (Set.Icc 0 T_end ×ˢ Set.univ) :=
    (continuous_clampedDriftingField κ₁ κ₂ eps μStart μEnd r η a₀ b₀ a₁ b₁).continuousOn
  have hFbig_lip : ∀ t ∈ Set.Icc 0 T_end, ∀ x y,
      ‖Fbig t x - Fbig t y‖ ≤ welanderBoxLipConst κ₁ κ₂ eps a₀ b₀ a₁ b₁ * ‖x - y‖ :=
    fun t _ x y ↦ norm_clampedDriftingField_sub_le hκ heps μStart μEnd r η h₀ h₁ t x y
  have hw_eq : Set.EqOn w (ODE.nonautFlow Fbig 0 T_end 0 z₀) (Set.Icc 0 T_end) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hT⟩ hFbig_cont hFbig_lip hw_cont hw₀
      fun t ht ↦ by
        have hd := hw t ht
        have heq_d : driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t (w t) = Fbig t (w t) := by
          dsimp only [Fbig, clampedDriftingField]
          rw [clampBox_eq_self (hw_box t ht)]
        exact hd.congr_deriv heq_d
  have hz_eq : Set.EqOn (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀)
      (ODE.nonautFlow Fbig 0 T_end 0 z₀) (Set.Icc 0 T_end) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hT⟩ hFbig_cont hFbig_lip
      (continuousOn_driftingSol_aux hκ₁ hκ heps hμStart hT z₀)
      (driftingSol_zero κ₁ κ₂ eps μStart μEnd r η hT z₀)
      fun t ht ↦ by
        have hd := hasDerivWithinAt_driftingSol (η := η) hκ₁ hκ heps hμEnd hμ hr hrT hT hz₀ ht
        have heq_d : driftingWelanderField κ₁ κ₂ eps μStart μEnd r η t
              (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t) =
            Fbig t (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t) := by
          dsimp only [Fbig, clampedDriftingField]
          rw [clampBox_eq_self (hz_box t ht)]
        exact hd.congr_deriv heq_d
  intro t ht
  exact (hw_eq ht).trans (hz_eq ht).symm

end BoxLipschitzAndFlow

/-! ## 4. Quantitative Adiabatic Grönwall Tracking Theorem -/

section AdiabaticGronwall

private lemma le_of_hasDerivWithinAt_nonpos_of_gt_Icc_on {y y' : ℝ → ℝ} {a b B : ℝ}
    (hab : a ≤ b) (hy : ContinuousOn y (Set.Icc a b))
    (hyd : ∀ s ∈ Set.Icc a b, HasDerivWithinAt y (y' s) (Set.Icc a b) s)
    (hya : y a ≤ B) (hdec : ∀ s ∈ Set.Ico a b, B < y s → y' s ≤ 0) :
    ∀ t ∈ Set.Icc a b, y t ≤ B := by
  have hmaps : MapsTo (fun u : ℝ ↦ u + a) (Set.Icc 0 (b - a)) (Set.Icc a b) :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hy_shift : ContinuousOn (fun u ↦ y (u + a)) (Set.Icc 0 (b - a)) :=
    hy.comp (continuous_id.add continuous_const).continuousOn hmaps
  have hyd_shift : ∀ u ∈ Set.Icc 0 (b - a),
      HasDerivWithinAt (fun v ↦ y (v + a)) (y' (u + a)) (Set.Icc 0 (b - a)) u := fun u hu ↦ by
    simpa only [one_smul, Function.comp_def] using
      (hyd (u + a) (hmaps hu)).scomp u ((hasDerivAt_id' u).add_const a).hasDerivWithinAt hmaps
  have hres := le_of_hasDerivWithinAt_nonpos_of_gt_Icc (sub_nonneg.mpr hab) hy_shift hyd_shift
    (by simpa using hya) (fun u hu hgt ↦ hdec (u + a) ⟨by linarith [hu.1], by linarith [hu.2]⟩ hgt)
  intro t ht
  simpa [sub_add_cancel] using hres (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩

private lemma frozenSol_mem_absorbingBox {κ₁ κ₂ eps μ μMax η a b : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hμ0 : 0 ≤ μ) (hμMax : μ ≤ μMax) (hab : a ≤ b)
    {y₁ : EuclideanSpace ℝ (Fin 2)} (hy₁ : y₁ ∈ absorbingBox κ₁ μMax)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw₀ : w a = y₁)
    (hw : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt w (welanderField κ₁ κ₂ eps μ η (w t)) (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    w t ∈ absorbingBox κ₁ μMax := by
  have hμMax0 : 0 ≤ μMax := hμ0.trans hμMax
  have hw_cont : ContinuousOn w (Set.Icc a b) := fun s hs ↦ (hw s hs).continuousWithinAt
  have hx_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ w u 0)
        (1 - w s 0 - convExchange2D κ₁ κ₂ eps η (w s) * w s 0) (Set.Icc a b) s :=
    fun s hs ↦ (hasDerivWithinAt_euclideanSpace_fin2_iff.mp (hw s hs)).1
  have hy_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ w u 1)
        (μ - convExchange2D κ₁ κ₂ eps η (w s) * w s 1) (Set.Icc a b) s :=
    fun s hs ↦ (hasDerivWithinAt_euclideanSpace_fin2_iff.mp (hw s hs)).2
  have hx_cont : ContinuousOn (fun u ↦ w u 0) (Set.Icc a b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hw_cont
  have hy_cont : ContinuousOn (fun u ↦ w u 1) (Set.Icc a b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hw_cont
  have hK : ∀ s : ℝ, κ₁ ≤ convExchange2D κ₁ κ₂ eps η (w s) :=
    fun s ↦ convExchange_ge_left hκ eps η (density (w s))
  rw [mem_absorbingBox_iff] at hy₁
  have hx_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ w s 0 := fun s hs ↦ by
    have hneg := le_of_hasDerivWithinAt_nonpos_of_gt_Icc_on hab hx_cont.neg
      (fun u hu ↦ (hx_deriv u hu).neg) (by change -w a 0 ≤ 0; rw [hw₀]; linarith [hy₁.1])
      (fun u _ hgt ↦ by
        have hu0 : w u 0 < 0 := by dsimp at hgt; linarith
        nlinarith [hK u])
      s hs
    dsimp at hneg
    linarith
  have hx_le_one : ∀ s ∈ Set.Icc a b, w s 0 ≤ 1 :=
    le_of_hasDerivWithinAt_nonpos_of_gt_Icc_on hab hx_cont hx_deriv
      (by simpa [hw₀] using hy₁.2.1)
      (fun u _ hgt ↦ by nlinarith [hK u])
  have hy_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ w s 1 := fun s hs ↦ by
    have hneg := le_of_hasDerivWithinAt_nonpos_of_gt_Icc_on hab hy_cont.neg
      (fun u hu ↦ (hy_deriv u hu).neg) (by change -w a 1 ≤ 0; rw [hw₀]; linarith [hy₁.2.2.1])
      (fun u _ hgt ↦ by
        have hu1 : w u 1 < 0 := by dsimp at hgt; linarith
        nlinarith [hK u])
      s hs
    dsimp at hneg
    linarith
  have hy_le : ∀ s ∈ Set.Icc a b, w s 1 ≤ μMax / κ₁ :=
    le_of_hasDerivWithinAt_nonpos_of_gt_Icc_on hab hy_cont hy_deriv
      (by simpa [hw₀] using hy₁.2.2.2)
      (fun u _ hgt ↦ by
        have hbox : 0 ≤ μMax / κ₁ := div_nonneg hμMax0 hκ₁.le
        have hu1 : 0 < w u 1 := hbox.trans_lt hgt
        have h1 : μMax = κ₁ * (μMax / κ₁) := (mul_div_cancel₀ μMax hκ₁.ne').symm
        have h2 : κ₁ * (μMax / κ₁) < κ₁ * w u 1 := mul_lt_mul_of_pos_left hgt hκ₁
        have h3 : κ₁ * w u 1 ≤ convExchange2D κ₁ κ₂ eps η (w u) * w u 1 :=
          mul_le_mul_of_nonneg_right (hK u) hu1.le
        linarith)
  exact ⟨hx_nonneg t ht, hx_le_one t ht, hy_nonneg t ht, hy_le t ht⟩

private lemma gronwallBound_le_mul_exp {δ K ε x X : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 < K) (hε : 0 ≤ ε) (hx0 : 0 ≤ x) (hxX : x ≤ X) :
    gronwallBound δ K ε x ≤ (δ + ε * X) * Real.exp (K * X) := by
  unfold gronwallBound
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hK.ne']
  have hexp1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * x)))
      (Real.exp_pos (K * x)).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have hterm : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
    calc ε / K * (Real.exp (K * x) - 1)
        ≤ ε / K * (K * x * Real.exp (K * x)) :=
          mul_le_mul_of_nonneg_left hexp1 (div_nonneg hε hK.le)
      _ = ε * x * Real.exp (K * x) := by field_simp [hK.ne']
  have h1 : δ * Real.exp (K * x) + ε / K * (Real.exp (K * x) - 1) ≤
      (δ + ε * x) * Real.exp (K * x) := by
    linarith
  have hX : 0 ≤ X := hx0.trans hxX
  have h0 : 0 ≤ δ + ε * X := by positivity
  have h2 : (δ + ε * x) * Real.exp (K * x) ≤ (δ + ε * X) * Real.exp (K * X) := by
    gcongr
  exact h1.trans h2

/-- **Quantitative adiabatic Grönwall tracking theorem**: on any subwindow `[t₁, t₂] ⊆ [0, T_end]`
(`t₁ ≤ t₂`), the distance between `driftingSol` and any frozen-flux trajectory `w` of
`welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r t₁) η` starting at `w t₁ = y₁` inside
`absorbingBox κ₁ μStart` is bounded by `gronwallBound` with Lipschitz constant `K_box` and ramp
drift perturbation `r * |μStart - μEnd| * (t₂ - t₁)`. -/
theorem dist_driftingSol_frozenSol_le
    {κ₁ κ₂ eps μStart μEnd r η : ℝ} (T_end : ℝ) {t₁ t₂ t : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hr : 0 ≤ r) (hrT : r * T_end ≤ 1)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T_end)
    {z₀ y₁ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ absorbingBox κ₁ μStart) (hy₁ : y₁ ∈ absorbingBox κ₁ μStart)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw₀ : w t₁ = y₁)
    (hw : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivWithinAt w (welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r t₁) η (w s))
        (Set.Icc t₁ t₂) s)
    (ht : t ∈ Set.Icc t₁ t₂) :
    dist (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t) (w t) ≤
      gronwallBound (dist (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t₁) y₁)
        (welanderBoxLipConst κ₁ κ₂ eps 0 1 0 (μStart / κ₁))
        (r * |μStart - μEnd| * (t₂ - t₁)) (t - t₁) := by
  have hμStart : 0 ≤ μStart := hμEnd.trans hμ
  have hT : 0 ≤ T_end := ht₁.trans (ht₁₂.trans ht₂)
  set Bmax : ℝ := μStart / κ₁
  have hBmax : 0 ≤ Bmax := div_nonneg hμStart hκ₁.le
  set Kbox : ℝ := welanderBoxLipConst κ₁ κ₂ eps 0 1 0 Bmax
  let F₁ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 Bmax
  let F₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ z ↦ welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r t₁) η
      (clampBox 0 1 0 Bmax z)
  have hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.Icc t₁ t₂ ×ˢ Set.univ) :=
    (continuous_clampedDriftingField κ₁ κ₂ eps μStart μEnd r η 0 1 0 Bmax).continuousOn
  have hF₁_lip : ∀ τ ∈ Set.Icc t₁ t₂, ∀ x y, ‖F₁ τ x - F₁ τ y‖ ≤ Kbox * ‖x - y‖ :=
    fun τ _ x y ↦ norm_clampedDriftingField_sub_le hκ heps μStart μEnd r η
      zero_le_one hBmax τ x y
  have hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.Icc t₁ t₂ ×ˢ Set.univ) :=
    ((continuous_welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r t₁) η).comp
      ((continuous_clampBox 0 1 0 Bmax).comp continuous_snd)).continuousOn
  have hF₂_lip : ∀ τ ∈ Set.Icc t₁ t₂, ∀ x y, ‖F₂ τ x - F₂ τ y‖ ≤ Kbox * ‖x - y‖ :=
    fun _ _ x y ↦ by
      have hlip := lipschitzOnWith_welanderField_box hκ heps (driftingMu μStart μEnd r t₁) η
        0 1 0 Bmax
      have hdist := hlip.dist_le_mul (clampBox 0 1 0 Bmax x)
        (clampBox_mem_closedBox zero_le_one hBmax x)
        (clampBox 0 1 0 Bmax y) (clampBox_mem_closedBox zero_le_one hBmax y)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_left (norm_clampBox_sub_le 0 1 0 Bmax x y)
        (welanderBoxLipConst_nonneg hκ heps 0 1 0 Bmax))
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc 0 T_end :=
    fun s hs ↦ ⟨ht₁.trans hs.1, hs.2.trans ht₂⟩
  have hz_eq : driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t =
      ODE.nonautFlow F₁ t₁ t₂ t₁ (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t₁) t := by
    refine ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, ht₁₂⟩ hF₁_cont hF₁_lip
      ((continuousOn_driftingSol_aux hκ₁ hκ heps hμStart hT z₀).mono hsub) rfl
      (fun s hs ↦ ?_) ht
    have hmem := driftingSol_mem_absorbingBox (η := η) hκ₁ hκ heps hμEnd hμ hr hrT hT hz₀ (hsub hs)
    rw [absorbingBox_eq_closedBox] at hmem
    have hd := (hasDerivWithinAt_driftingSol (η := η) hκ₁ hκ heps hμEnd hμ hr hrT hT hz₀
      (hsub hs)).mono hsub
    have heq_d : driftingWelanderField κ₁ κ₂ eps μStart μEnd r η s
          (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ s) =
        F₁ s (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ s) := by
      dsimp only [F₁, clampedDriftingField]
      rw [clampBox_eq_self hmem]
    exact hd.congr_deriv heq_d
  have hrt₁ : r * t₁ ≤ 1 := (mul_le_mul_of_nonneg_left (ht₁₂.trans ht₂) hr).trans hrT
  have hμ₁_nonneg : 0 ≤ driftingMu μStart μEnd r t₁ := driftingMu_nonneg hμEnd hμ hrt₁
  have hμ₁_le : driftingMu μStart μEnd r t₁ ≤ μStart := driftingMu_le_start hμ hr ht₁
  have hw_cont : ContinuousOn w (Set.Icc t₁ t₂) := fun s hs ↦ (hw s hs).continuousWithinAt
  have hw_eq : w t = ODE.nonautFlow F₂ t₁ t₂ t₁ y₁ t := by
    refine ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, ht₁₂⟩ hF₂_cont hF₂_lip
      hw_cont hw₀ (fun s hs ↦ ?_) ht
    have hmem := frozenSol_mem_absorbingBox hκ₁ hκ hμ₁_nonneg hμ₁_le ht₁₂ hy₁ hw₀ hw hs
    rw [absorbingBox_eq_closedBox] at hmem
    have hd := hw s hs
    have heq_f : welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r t₁) η (w s) =
        F₂ s (w s) := by
      dsimp [F₂]
      rw [clampBox_eq_self hmem]
    exact hd.congr_deriv heq_f
  have hpert : ∀ τ ∈ Set.Icc t₁ t₂, ∀ x,
      ‖F₁ τ x - F₂ τ x‖ ≤ r * |μStart - μEnd| * (t₂ - t₁) := fun τ hτ x ↦ by
    have hsub_vec : F₁ τ x - F₂ τ x =
        vec2 0 (driftingMu μStart μEnd r τ - driftingMu μStart μEnd r t₁) := by
      ext i
      fin_cases i
      · simp [F₁, F₂, clampedDriftingField]
      · simp [F₁, F₂, clampedDriftingField]
    have hnorm_eq : ‖vec2 0 (driftingMu μStart μEnd r τ - driftingMu μStart μEnd r t₁)‖ =
        |driftingMu μStart μEnd r τ - driftingMu μStart μEnd r t₁| := by
      refine le_antisymm ?_ ?_
      · simpa using norm_le_abs_coord0_add_abs_coord1
          (vec2 0 (driftingMu μStart μEnd r τ - driftingMu μStart μEnd r t₁))
      · simpa using abs_coord1_le_norm
          (vec2 0 (driftingMu μStart μEnd r τ - driftingMu μStart μEnd r t₁))
    rw [hsub_vec, hnorm_eq, driftingMu_sub_driftingMu, abs_mul, abs_mul,
      abs_of_nonneg hr, abs_sub_comm μEnd μStart, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 t₁) (mul_nonneg hr (abs_nonneg _))
  have hgr := ODE.dist_nonautFlow_le ⟨le_rfl, ht₁₂⟩ ht hF₁_cont hF₁_lip hF₂_cont hF₂_lip
    hpert (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t₁) y₁
  rw [← hz_eq, ← hw_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hgr
  exact hgr

/-- Elementary exponential form of `dist_driftingSol_frozenSol_le` on `[t₁, t₂]`. -/
theorem dist_driftingSol_frozenSol_exp_le
    {κ₁ κ₂ eps μStart μEnd r η : ℝ} (T_end : ℝ) {t₁ t₂ t : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hr : 0 ≤ r) (hrT : r * T_end ≤ 1)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T_end)
    {z₀ y₁ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ absorbingBox κ₁ μStart) (hy₁ : y₁ ∈ absorbingBox κ₁ μStart)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw₀ : w t₁ = y₁)
    (hw : ∀ s ∈ Set.Icc t₁ t₂,
      HasDerivWithinAt w (welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r t₁) η (w s))
        (Set.Icc t₁ t₂) s)
    (ht : t ∈ Set.Icc t₁ t₂) :
    dist (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t) (w t) ≤
      (dist (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t₁) y₁ +
        r * |μStart - μEnd| * (t₂ - t₁) ^ 2) *
        Real.exp (welanderBoxLipConst κ₁ κ₂ eps 0 1 0 (μStart / κ₁) * (t₂ - t₁)) := by
  have hgr := dist_driftingSol_frozenSol_le T_end hκ₁ hκ heps hμEnd hμ hr hrT ht₁ ht₁₂ ht₂
    hz₀ hy₁ hw₀ hw ht
  have hexp := gronwallBound_le_mul_exp
    (dist_nonneg : 0 ≤ dist (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t₁) y₁)
    (zero_lt_one.trans_le (one_le_welanderBoxLipConst hκ heps 0 1 0 (μStart / κ₁)))
    (mul_nonneg (mul_nonneg hr (abs_nonneg (μStart - μEnd))) (sub_nonneg.mpr ht₁₂))
    (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 t₁)
  have hsq : r * |μStart - μEnd| * (t₂ - t₁) * (t₂ - t₁) =
      r * |μStart - μEnd| * (t₂ - t₁) ^ 2 := by ring
  rw [hsq] at hexp
  exact hgr.trans hexp

/-- **Uniform adiabatic convergence as `r → 0⁺`**: on `[0, T_end]`, `driftingSol` converges
uniformly to the frozen-parameter trajectory `w` of `welanderField κ₁ κ₂ eps μStart η` starting at
`w 0 = z₀` as the drift rate `r → 0⁺`. -/
theorem tendsto_driftingSol_frozenSol_of_driftRate_zero
    {κ₁ κ₂ eps μStart μEnd η T_end : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hT : 0 ≤ T_end)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ absorbingBox κ₁ μStart)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw₀ : w 0 = z₀)
    (hw : ∀ t ∈ Set.Icc 0 T_end,
      HasDerivWithinAt w (welanderField κ₁ κ₂ eps μStart η (w t)) (Set.Icc 0 T_end) t) :
    ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc 0 T_end,
      dist (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t) (w t) < ε := by
  intro ε hε
  set Kbox : ℝ := welanderBoxLipConst κ₁ κ₂ eps 0 1 0 (μStart / κ₁)
  set C : ℝ := |μStart - μEnd| * T_end ^ 2 * Real.exp (Kbox * T_end) + 1
  have hC : 0 < C := by positivity
  let rCap : ℝ := if T_end = 0 then 1 else 1 / T_end
  have hrCap : 0 < rCap := by
    by_cases hT0 : T_end = 0
    · simp [rCap, hT0]
    · have hTpos : 0 < T_end := lt_of_le_of_ne hT (Ne.symm hT0)
      simp [rCap, hT0, hTpos]
  let δ : ℝ := min (ε / C) rCap
  have hδ : 0 < δ := lt_min (div_pos hε hC) hrCap
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr t ht
  have hr_pos : 0 < r := hr.1
  have hr_lt_eps : r < ε / C := hr.2.trans_le (min_le_left _ _)
  have hr_lt_cap : r < rCap := hr.2.trans_le (min_le_right _ _)
  have hrT : r * T_end ≤ 1 := by
    by_cases hT0 : T_end = 0
    · simp [hT0]
    · have hTpos : 0 < T_end := lt_of_le_of_ne hT (Ne.symm hT0)
      have hr1 : r < 1 / T_end := by simpa [rCap, hT0] using hr_lt_cap
      exact ((mul_lt_mul_of_pos_right hr1 hTpos).trans_eq (one_div_mul_cancel hT0)).le
  have hw' : ∀ s ∈ Set.Icc 0 T_end,
      HasDerivWithinAt w (welanderField κ₁ κ₂ eps (driftingMu μStart μEnd r 0) η (w s))
        (Set.Icc 0 T_end) s := by
    simpa [driftingMu_zero] using hw
  have hbound := dist_driftingSol_frozenSol_exp_le T_end hκ₁ hκ heps hμEnd hμ hr_pos.le hrT
    le_rfl hT le_rfl hz₀ hz₀ hw₀ hw' ht
  rw [driftingSol_zero κ₁ κ₂ eps μStart μEnd r η hT z₀, dist_self, zero_add, sub_zero] at hbound
  have hC1 : |μStart - μEnd| * T_end ^ 2 * Real.exp (Kbox * T_end) ≤ C := by
    dsimp [C]
    linarith
  calc dist (driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t) (w t)
      ≤ r * |μStart - μEnd| * T_end ^ 2 * Real.exp (Kbox * T_end) := hbound
    _ = r * (|μStart - μEnd| * T_end ^ 2 * Real.exp (Kbox * T_end)) := by ring
    _ ≤ r * C := mul_le_mul_of_nonneg_left hC1 hr_pos.le
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hr_lt_eps hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- Pointwise convergence `driftingSol ... r ... t → w t` as `r → 0⁺` for `t ∈ [0, T_end]`. -/
theorem tendsto_driftingSol_apply_frozenSol_of_driftRate_zero
    {κ₁ κ₂ eps μStart μEnd η T_end : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    (hμEnd : 0 ≤ μEnd) (hμ : μEnd ≤ μStart) (hT : 0 ≤ T_end)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ absorbingBox κ₁ μStart)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw₀ : w 0 = z₀)
    (hw : ∀ s ∈ Set.Icc 0 T_end,
      HasDerivWithinAt w (welanderField κ₁ κ₂ eps μStart η (w s)) (Set.Icc 0 T_end) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T_end) :
    Tendsto (fun r ↦ driftingSol κ₁ κ₂ eps μStart μEnd r η T_end z₀ t)
      (𝓝[>] (0 : ℝ)) (𝓝 (w t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_driftingSol_frozenSol_of_driftRate_zero
    hκ₁ hκ heps hμEnd hμ hT hz₀ hw₀ hw ε hε] with r hr
  exact hr t ht

end AdiabaticGronwall

/-! ## 5. Threshold Crossing Order and Canonical Ramp Witness -/

section RegimeTransitionOrder

/-- Time at which the linear ramp `driftingMu μStart μEnd r` crosses threshold `μThresh`. -/
def rampCrossingTime (μStart μEnd r μThresh : ℝ) : ℝ :=
  (μStart - μThresh) / (r * (μStart - μEnd))

/-- Defining equation for `rampCrossingTime`. -/
theorem rampCrossingTime_def (μStart μEnd r μThresh : ℝ) :
    rampCrossingTime μStart μEnd r μThresh = (μStart - μThresh) / (r * (μStart - μEnd)) := rfl

/-- Exact crossing identity `driftingMu μStart μEnd r (rampCrossingTime μStart μEnd r μThresh) =
μThresh` for `μEnd < μStart` and `0 < r`. -/
theorem driftingMu_rampCrossingTime {μStart μEnd r : ℝ} (hμ : μEnd < μStart) (hr : 0 < r)
    (μThresh : ℝ) :
    driftingMu μStart μEnd r (rampCrossingTime μStart μEnd r μThresh) = μThresh := by
  have hr0 : r ≠ 0 := hr.ne'
  have hμ0 : μStart - μEnd ≠ 0 := (sub_pos.mpr hμ).ne'
  rw [driftingMu_def, rampCrossingTime_def]
  field_simp
  ring

/-- Positivity of `rampCrossingTime μStart μEnd r μThresh` when `μThresh < μStart`,
`μEnd < μStart`, and `0 < r`. -/
theorem rampCrossingTime_pos {μStart μEnd r μThresh : ℝ}
    (hThresh : μThresh < μStart) (hEnd : μEnd < μStart) (hr : 0 < r) :
    0 < rampCrossingTime μStart μEnd r μThresh := by
  rw [rampCrossingTime_def]
  exact div_pos (sub_pos.mpr hThresh) (mul_pos hr (sub_pos.mpr hEnd))

/-- Upper bound `rampCrossingTime μStart μEnd r μThresh < 1 / r` when `μEnd < μThresh`,
`μEnd < μStart`, and `0 < r`. -/
theorem rampCrossingTime_lt_one_div {μStart μEnd r μThresh : ℝ}
    (hEnd : μEnd < μThresh) (hStart : μEnd < μStart) (hr : 0 < r) :
    rampCrossingTime μStart μEnd r μThresh < 1 / r := by
  rw [rampCrossingTime_def, ← sub_pos]
  have hr0 : r ≠ 0 := hr.ne'
  have hμ0 : μStart - μEnd ≠ 0 := (sub_pos.mpr hStart).ne'
  have heq : 1 / r - (μStart - μThresh) / (r * (μStart - μEnd)) =
      (μThresh - μEnd) / (r * (μStart - μEnd)) := by
    field_simp
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr hEnd) (mul_pos hr (sub_pos.mpr hStart))

/-- Order reversal of crossing times along a downward ramp: higher thresholds are crossed
earlier (`μ₁ < μ₂ → rampCrossingTime ... μ₂ < rampCrossingTime ... μ₁`). -/
theorem rampCrossingTime_lt_of_lt {μStart μEnd r μ₁ μ₂ : ℝ}
    (hμ : μEnd < μStart) (hr : 0 < r) (h₁₂ : μ₁ < μ₂) :
    rampCrossingTime μStart μEnd r μ₂ < rampCrossingTime μStart μEnd r μ₁ := by
  rw [rampCrossingTime_def, rampCrossingTime_def, ← sub_pos]
  have hr0 : r ≠ 0 := hr.ne'
  have hμ0 : μStart - μEnd ≠ 0 := (sub_pos.mpr hμ).ne'
  have heq : (μStart - μ₁) / (r * (μStart - μEnd)) - (μStart - μ₂) / (r * (μStart - μEnd)) =
      (μ₂ - μ₁) / (r * (μStart - μEnd)) := by
    field_simp
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr h₁₂) (mul_pos hr (sub_pos.mpr hμ))

/-- **Threshold crossing order along downward ramp (`P₂ → T⁺ → W → T⁻ → P₁`)**: whenever
`μEnd < μTminus < μTplus < μStart` and `0 < r`, the crossing times satisfy
`0 < t_Tplus < t_Tminus < 1 / r` and partition `[0, 1 / r]` into the five ordered phases
`[0, t_Tplus)`, `{t_Tplus}`, `(t_Tplus, t_Tminus)`, `{t_Tminus}`, and `(t_Tminus, 1 / r]`. -/
theorem drifting_regime_transition_order
    {μStart μEnd r μTminus μTplus : ℝ}
    (hEnd : μEnd < μTminus) (hMid : μTminus < μTplus) (hStart : μTplus < μStart)
    (hr : 0 < r) :
    let t_Tplus := rampCrossingTime μStart μEnd r μTplus
    let t_Tminus := rampCrossingTime μStart μEnd r μTminus
    0 < t_Tplus ∧ t_Tplus < t_Tminus ∧ t_Tminus < 1 / r ∧
    (Set.Icc 0 (1 / r) =
      Set.Ico 0 t_Tplus ∪ {t_Tplus} ∪ Set.Ioo t_Tplus t_Tminus ∪
        {t_Tminus} ∪ Set.Ioc t_Tminus (1 / r)) ∧
    (∀ t ∈ Set.Ico 0 t_Tplus,
      μTplus < driftingMu μStart μEnd r t ∧ driftingMu μStart μEnd r t ≤ μStart) ∧
    (driftingMu μStart μEnd r t_Tplus = μTplus) ∧
    (∀ t ∈ Set.Ioo t_Tplus t_Tminus,
      μTminus < driftingMu μStart μEnd r t ∧ driftingMu μStart μEnd r t < μTplus) ∧
    (driftingMu μStart μEnd r t_Tminus = μTminus) ∧
    (∀ t ∈ Set.Ioc t_Tminus (1 / r),
      μEnd ≤ driftingMu μStart μEnd r t ∧ driftingMu μStart μEnd r t < μTminus) := by
  intro t_Tplus t_Tminus
  have hFull : μEnd < μStart := hEnd.trans (hMid.trans hStart)
  have ht1_pos : 0 < t_Tplus := rampCrossingTime_pos hStart hFull hr
  have ht12 : t_Tplus < t_Tminus := rampCrossingTime_lt_of_lt hFull hr hMid
  have ht2_lt : t_Tminus < 1 / r := rampCrossingTime_lt_one_div hEnd hFull hr
  have hanti : StrictAnti (driftingMu μStart μEnd r) := strictAnti_driftingMu hFull hr
  have hcross1 : driftingMu μStart μEnd r t_Tplus = μTplus :=
    driftingMu_rampCrossingTime hFull hr μTplus
  have hcross2 : driftingMu μStart μEnd r t_Tminus = μTminus :=
    driftingMu_rampCrossingTime hFull hr μTminus
  have hpart : Set.Icc 0 (1 / r) =
      Set.Ico 0 t_Tplus ∪ {t_Tplus} ∪ Set.Ioo t_Tplus t_Tminus ∪
        {t_Tminus} ∪ Set.Ioc t_Tminus (1 / r) := by
    ext t
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff,
      Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨ht0, htr⟩
      rcases lt_trichotomy t t_Tplus with h1 | rfl | h1
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ht0, h1⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
      · rcases lt_trichotomy t t_Tminus with h2 | rfl | h2
        · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h2, htr⟩
    · rintro ((((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) | rfl) | ⟨h1, h2⟩)
      · exact ⟨h1, h2.le.trans (ht12.le.trans ht2_lt.le)⟩
      · exact ⟨ht1_pos.le, ht12.le.trans ht2_lt.le⟩
      · exact ⟨ht1_pos.le.trans h1.le, h2.le.trans ht2_lt.le⟩
      · exact ⟨ht1_pos.le.trans ht12.le, ht2_lt.le⟩
      · exact ⟨ht1_pos.le.trans (ht12.le.trans h1.le), h2⟩
  refine ⟨ht1_pos, ht12, ht2_lt, hpart, ?_, hcross1, ?_, hcross2, ?_⟩
  · rintro t ⟨ht0, htt1⟩
    refine ⟨?_, ?_⟩
    · simpa only [hcross1] using hanti htt1
    · simpa only [driftingMu_zero] using hanti.antitone ht0
  · rintro t ⟨htt1, htt2⟩
    refine ⟨?_, ?_⟩
    · simpa only [hcross2] using hanti htt2
    · simpa only [hcross1] using hanti htt1
  · rintro t ⟨htt2, httr⟩
    refine ⟨?_, ?_⟩
    · simpa only [driftingMu_one_div μStart μEnd hr.ne'] using hanti.antitone httr
    · simpa only [hcross2] using hanti htt2

/-- **Canonical benchmark ramp witness (Section 6 & Fig. 8)**: for `κ₁ = 0.1`, `κ₂ = 1.0`,
`eps = 0.009`, `η = -0.17`, `μStart = 0.32`, `μEnd = 0.11`, `r = 0.001`, and `T_end = 1000`,
verifies forward invariance of `absorbingBox 0.1 0.32`, exact ODE satisfaction on `[0, 1000]`,
ordered regime crossing across `[0, 1000]`, placement of the three observation windows
`[5, 25]`, `[300, 320]`, and `[950, 970]`, and the quantitative Grönwall adiabatic bound. -/
theorem canonicalRamp_witness :
    let z₀ : EuclideanSpace ℝ (Fin 2) := vec2 (1 / 2) 1
    let z := driftingSol canonicalKappa1 canonicalKappa2 0.009 0.32 0.11 0.001 (-0.17) 1000 z₀
    let tHigh := rampCrossingTime 0.32 0.11 0.001 0.3092
    let tLow := rampCrossingTime 0.32 0.11 0.001 0.1616
    z₀ ∈ absorbingBox canonicalKappa1 0.32 ∧
    z 0 = z₀ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1000, z t ∈ absorbingBox canonicalKappa1 0.32) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1000,
      HasDerivWithinAt z
        (driftingWelanderField canonicalKappa1 canonicalKappa2 0.009 0.32 0.11 0.001 (-0.17) t
          (z t))
        (Set.Icc 0 1000) t) ∧
    (0 < tHigh ∧ tHigh < tLow ∧ tLow < 1000) ∧
    (Set.Icc (5 : ℝ) 25 ⊆ Set.Ico 0 tHigh ∧
      ∀ t ∈ Set.Icc (5 : ℝ) 25,
        (0.3092 : ℝ) < driftingMu 0.32 0.11 0.001 t ∧ driftingMu 0.32 0.11 0.001 t ≤ 0.32) ∧
    (Set.Icc (300 : ℝ) 320 ⊆ Set.Ioo tHigh tLow ∧
      ∀ t ∈ Set.Icc (300 : ℝ) 320,
        (0.1616 : ℝ) < driftingMu 0.32 0.11 0.001 t ∧ driftingMu 0.32 0.11 0.001 t < 0.3092) ∧
    (Set.Icc (950 : ℝ) 970 ⊆ Set.Ioc tLow 1000 ∧
      ∀ t ∈ Set.Icc (950 : ℝ) 970,
        (0.11 : ℝ) ≤ driftingMu 0.32 0.11 0.001 t ∧ driftingMu 0.32 0.11 0.001 t < 0.1616) ∧
    (∀ (a b : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin 2)),
      (a = 5 ∧ b = 25 ∨ a = 300 ∧ b = 320 ∨ a = 950 ∧ b = 970) →
      w a = z a →
      (∀ s ∈ Set.Icc a b,
        HasDerivWithinAt w
          (welanderField canonicalKappa1 canonicalKappa2 0.009
            (driftingMu 0.32 0.11 0.001 a) (-0.17) (w s))
          (Set.Icc a b) s) →
      ∀ t ∈ Set.Icc a b,
        dist (z t) (w t) ≤
          gronwallBound 0
            (welanderBoxLipConst canonicalKappa1 canonicalKappa2 0.009 0 1 0
              (0.32 / canonicalKappa1))
            0.0042 (t - a)) := by
  intro z₀ z tHigh tLow
  have hκ₁ : 0 < canonicalKappa1 := canonicalKappa1_pos
  have hκ : canonicalKappa1 ≤ canonicalKappa2 := canonicalKappa1_lt_canonicalKappa2.le
  have heps : (0 : ℝ) < 0.009 := by norm_num
  have hμEnd : (0 : ℝ) ≤ 0.11 := by norm_num
  have hμ : (0.11 : ℝ) ≤ 0.32 := by norm_num
  have hr : (0 : ℝ) ≤ 0.001 := by norm_num
  have hr_pos : (0 : ℝ) < 0.001 := by norm_num
  have hrT : (0.001 : ℝ) * 1000 ≤ 1 := by norm_num
  have hT : (0 : ℝ) ≤ 1000 := by norm_num
  have hz₀ : z₀ ∈ absorbingBox canonicalKappa1 0.32 := by
    rw [mem_absorbingBox_iff, canonicalKappa1_def]
    simp only [z₀, vec2_apply_zero, vec2_apply_one]
    norm_num
  have hz_init : z 0 = z₀ := driftingSol_zero canonicalKappa1 canonicalKappa2 0.009
    0.32 0.11 0.001 (-0.17) hT z₀
  have hz_box : ∀ t ∈ Set.Icc (0 : ℝ) 1000, z t ∈ absorbingBox canonicalKappa1 0.32 :=
    fun t ht ↦ driftingSol_mem_absorbingBox hκ₁ hκ heps hμEnd hμ hr hrT hT hz₀ ht
  have hz_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1000,
      HasDerivWithinAt z
        (driftingWelanderField canonicalKappa1 canonicalKappa2 0.009 0.32 0.11 0.001 (-0.17) t
          (z t))
        (Set.Icc 0 1000) t :=
    fun t ht ↦ hasDerivWithinAt_driftingSol hκ₁ hκ heps hμEnd hμ hr hrT hT hz₀ ht
  obtain ⟨htHigh_pos, htHigh_lt_tLow, htLow_lt_inv, _, hP2, _, hW, _, hP1⟩ :=
    drifting_regime_transition_order (μStart := 0.32) (μEnd := 0.11) (r := 0.001)
      (μTminus := 0.1616) (μTplus := 0.3092)
      (by norm_num) (by norm_num) (by norm_num) hr_pos
  have hinv_eq : (1 : ℝ) / 0.001 = 1000 := by norm_num
  have htHigh_val : tHigh = 360 / 7 := by
    dsimp [tHigh]
    rw [rampCrossingTime_def]
    norm_num
  have htLow_val : tLow = 5280 / 7 := by
    dsimp [tLow]
    rw [rampCrossingTime_def]
    norm_num
  have hwin1_sub : Set.Icc (5 : ℝ) 25 ⊆ Set.Ico 0 tHigh := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2, htHigh_val]⟩
  have hwin2_sub : Set.Icc (300 : ℝ) 320 ⊆ Set.Ioo tHigh tLow := fun t ht ↦
    ⟨by linarith [ht.1, htHigh_val], by linarith [ht.2, htLow_val]⟩
  have hwin3_sub : Set.Icc (950 : ℝ) 970 ⊆ Set.Ioc tLow 1000 := fun t ht ↦
    ⟨by linarith [ht.1, htLow_val], ht.2.trans (by norm_num)⟩
  refine ⟨hz₀, hz_init, hz_box, hz_deriv,
    ⟨htHigh_pos, htHigh_lt_tLow, hinv_eq ▸ htLow_lt_inv⟩,
    ⟨hwin1_sub, fun t ht ↦ hP2 t (hwin1_sub ht)⟩,
    ⟨hwin2_sub, fun t ht ↦ hW t (hwin2_sub ht)⟩,
    ⟨hwin3_sub, fun t ht ↦ by
      have h := hP1 t (by simpa [hinv_eq] using hwin3_sub ht)
      simpa [hinv_eq] using h⟩,
    fun a b w hab hwa hw t ht ↦ ?_⟩
  have hab_bounds :
      (0 : ℝ) ≤ a ∧ a ≤ b ∧ b ≤ 1000 ∧ (0.001 : ℝ) * |0.32 - 0.11| * (b - a) = 0.0042 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hgr := dist_driftingSol_frozenSol_le 1000 hκ₁ hκ heps hμEnd hμ hr hrT
    hab_bounds.1 hab_bounds.2.1 hab_bounds.2.2.1 hz₀
    (hz_box a ⟨hab_bounds.1, hab_bounds.2.1.trans hab_bounds.2.2.1⟩) hwa hw ht
  change dist (z t) (w t) ≤
    gronwallBound (dist (z a) (z a))
      (welanderBoxLipConst canonicalKappa1 canonicalKappa2 0.009 0 1 0
        (0.32 / canonicalKappa1))
      ((0.001 : ℝ) * |0.32 - 0.11| * (b - a)) (t - a) at hgr
  simpa [hab_bounds.2.2.2] using hgr

end RegimeTransitionOrder

end Papers.arxiv_2406_00646
