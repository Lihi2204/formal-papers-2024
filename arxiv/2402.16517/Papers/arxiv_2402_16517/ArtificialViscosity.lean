module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caldana, Paola F. Antonietti, Luca
   Dede', "Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of
   Conservation Laws using Physics-Informed Machine Learning", arXiv:2402.16517,
   https://arxiv.org/abs/2402.16517, DOI: https://doi.org/10.1016/j.jcp.2024.113476. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_16517.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Artificial Viscosity Models, Smooth Activations, and Neural Viscosity Operator

Formalization of Section 3 and Section 4.3 (`\label{sec:training-in-practice}`,
hyperparameter architecture and feature dimensions) of Matteo Caldana, Paola F. Antonietti, and
Luca Dede', *"Discovering Artificial Viscosity Models for Discontinuous Galerkin approximation of
Conservation Laws using Physics-Informed Machine Learning"* (`arXiv:2402.16517`,
*Journal of Computational Physics*, DOI `10.1016/j.jcp.2024.113476`).

## Main declarations

* **Viscosity upper limit, thresholding, and 3-step smoothing**:
  `viscMax`, `viscThreshold`, `viscThresholdLiteral`, `viscThreshold_le_upper`,
  `viscThreshold_nonneg`, `viscThreshold_zero_left`, `viscThresholdLiteral_breaks_upper_and_zero`,
  `vertexPatchAvg`, `inf'_le_vertexPatchAvg`, `vertexPatchAvg_le_sup'`, `vertexPatchAvg_nonneg`,
  `vertexPatchAvg_pos`, `vertexPatchAvg_const`, `simplexLinearInterp`,
  `inf'_le_simplexLinearInterp`, `simplexLinearInterp_le_sup'`, `simplexLinearInterp_nonneg`,
  `simplexLinearInterp_const`, `simplexLinearInterp_single`, `vertexPatch1D`, `vertexVisc1D`,
  `piecewiseLinear1D`, `continuous_piecewiseLinear1D`, `piecewiseLinear1D_node`,
  `piecewiseLinear1D_nonneg`, `inf'_le_piecewiseLinear1D`, `piecewiseLinear1D_le_sup'`.
* **Scalar entropy pairs and Entropy Viscosity (EV) operator**:
  `IsScalarEntropyPair`, `isScalarEntropyPair_quad_advection`, `isScalarEntropyPair_quad_burgers`,
  `entropy_conservation_of_strongSol`, `entropy_inequality_of_strongSol`, `entropyResidual`,
  `entropyResidual_eq_zero_of_strongSol`, `entropyJumpIndicator`, `evCellViscosity`,
  `evBoundedViscosity`, `evCellViscosity_nonneg`, `evCellViscosity_scale_mesh`,
  `evCellViscosity_zero`, `evBoundedViscosity_nonneg`, `evBoundedViscosity_le_viscMax`,
  `evBoundedViscosity_zero`.
* **Softplus, smooth activations, softplus FNNs, and supervised loss**:
  `softplus`, `softplus_pos`, `softplus_ne_zero`, `hasDerivAt_softplus`, `deriv_softplus_mem_Ioo`,
  `strictMono_softplus`, `convexOn_softplus`, `contDiff_softplus`, `max_zero_lt_softplus`,
  `softplus_le_max_zero_add_log_two`, `silu`, `contDiff_silu`, `elu`, `continuous_elu`, `gelu`,
  `contDiff_gelu`, `evalSoftplusFNN`, `evalSoftplusFNN_pos`, `contDiff_evalSoftplusFNN`,
  `contDiff_evalSoftplusFNN_gelu`, `contDiff_evalSoftplusFNN_silu`,
  `contDiff_evalSoftplusFNN_tanh`, `paramSoftplusFNN`, `paramSoftplusFNN_pos`,
  `contDiff_uncurry_paramSoftplusFNN`, `classicSupervisedLoss`, `classicSupervisedLoss_nonneg`,
  `classicSupervisedLoss_eq_zero_iff`.
* **Neural viscosity nodal statistics and output rescaling**:
  `nodalMean`, `nodalStd`, `nodalMin`, `nodalMax`, `nodalStats4`, `nodalMin_le_nodalMean`,
  `nodalMean_le_nodalMax`, `nodalStd_nonneg`, `nodalStd_eq_zero_iff`, `neuralInputDim`,
  `neuralInputDim_one_two`, `neuralInputDim_two_four`, `globalLinearScale`,
  `globalLinearScale_mem_Icc`, `globalLinearScale_left`, `globalLinearScale_right`,
  `effectiveMeshScale`, `neuralCellViscosity`, `neuralCellViscosity_div`,
  `neuralCellViscosity_nonneg`, `neuralCellViscosity_pos`, `neuralCellViscosity_zero_jump`,
  `neuralCellViscosity_smooth_bound`, `neuralCellViscosity_shock_regime`,
  `onlineNeuralViscosity1D_continuous_and_bounded`.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{sec:av-outline}`, lines 327–349), Section 3.2
  (`\label{eq:ev-visc}`, lines 350–380),
  Section 3.3 (`\label{eq:loss_classic}`, lines 381–400), Section 3.4
  (`\label{sec:neural-viscosity}`, lines 401–438), and Section 4.3 (lines 665–675).

## Formalization Notes

* **Statement discrepancy in Eq. (12) (`\label{eq:max_visc}`, `main.tex:335`)**:
  The prose in `main.tex:332–333, 338, 374` states that artificial viscosity must vanish or remain
  small on smooth regions, avoid large over-dissipative values, and impose $\mu_{\max}(t)$ as an
  upper limit assuring at-most-linear $O(h/k)$ viscous scaling. However, the displayed formula in
  Eq. (12) prints $\mu_K^{\mathrm{bnd}} = \max\{\max_{\boldsymbol{x} \in K} \mu_K, \mu_{\max}(t)\}$
  rather than $\min\{\max_{\boldsymbol{x} \in K} \mu_K, \mu_{\max}(t)\}$. We formalize both the
  intended upper-limit operator `viscThreshold` ($\min$) and the literal printed formula
  `viscThresholdLiteral` ($\max$), and prove in `viscThresholdLiteral_breaks_upper_and_zero` on
  1D unit linear advection ($c_{\max} = 1/2$, $h = 1/10$, $k = 1$, $|\boldsymbol{f}'| = 1$) that
  `viscThresholdLiteral` neither vanishes on zero-indicator smooth cells nor respects the upper
  bound $\mu_{\max} = 1/20$ on discontinuous cells, whereas `viscThreshold` satisfies both.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2402_16517

/-! ### Section 3.1: Viscosity Thresholding and 3-Step Global Piecewise-Linear Smoothing -/

section ViscosityThresholdAndSmoothing

/-- Maximum viscosity scale `cMax * (h / k) * maxWaveSpeed` scaling linearly in `h / k`. -/
def viscMax (cMax h : ℝ) (k : ℕ) (maxWaveSpeed : ℝ) : ℝ := cMax * (h / (k : ℝ)) * maxWaveSpeed

theorem viscMax_def (cMax h : ℝ) (k : ℕ) (maxWaveSpeed : ℝ) :
    viscMax cMax h k maxWaveSpeed = cMax * (h / (k : ℝ)) * maxWaveSpeed := rfl

/-- `viscMax` is nonnegative for nonnegative `cMax`, `h`, and `maxWaveSpeed`. -/
theorem viscMax_nonneg {cMax h maxWaveSpeed : ℝ} (hc : 0 ≤ cMax) (hh : 0 ≤ h)
    (k : ℕ) (hw : 0 ≤ maxWaveSpeed) : 0 ≤ viscMax cMax h k maxWaveSpeed := by
  rw [viscMax_def]; positivity

/-- `viscMax` is strictly positive when `0 < cMax`, `0 < h`, `1 ≤ k`, and `0 < maxWaveSpeed`. -/
theorem viscMax_pos {cMax h maxWaveSpeed : ℝ} {k : ℕ} (hc : 0 < cMax) (hh : 0 < h)
    (hk : 1 ≤ k) (hw : 0 < maxWaveSpeed) : 0 < viscMax cMax h k maxWaveSpeed := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk; rw [viscMax_def]; positivity

/-- Linear mesh-size scaling `viscMax cMax (α * h) k maxWaveSpeed = α * viscMax ...`. -/
theorem viscMax_scale_mesh (cMax α h : ℝ) (k : ℕ) (maxWaveSpeed : ℝ) :
    viscMax cMax (α * h) k maxWaveSpeed = α * viscMax cMax h k maxWaveSpeed := by
  rw [viscMax_def, viscMax_def]; ring

/-- Upper-limit viscosity threshold `min cellViscSup viscUpper` capping cell viscosity above. -/
def viscThreshold (cellViscSup viscUpper : ℝ) : ℝ := min cellViscSup viscUpper

theorem viscThreshold_def (cellViscSup viscUpper : ℝ) :
    viscThreshold cellViscSup viscUpper = min cellViscSup viscUpper := rfl

/-- Maximum-based operator `max cellViscSup viscUpper` taking the larger of cell viscosity and
`viscUpper`. -/
def viscThresholdLiteral (cellViscSup viscUpper : ℝ) : ℝ := max cellViscSup viscUpper

theorem viscThresholdLiteral_def (cellViscSup viscUpper : ℝ) :
    viscThresholdLiteral cellViscSup viscUpper = max cellViscSup viscUpper := rfl

/-- `viscThreshold` enforces the upper bound `viscUpper`. -/
theorem viscThreshold_le_upper (cellViscSup viscUpper : ℝ) :
    viscThreshold cellViscSup viscUpper ≤ viscUpper := min_le_right cellViscSup viscUpper

/-- `viscThreshold` never exceeds `cellViscSup`. -/
theorem viscThreshold_le_cell (cellViscSup viscUpper : ℝ) :
    viscThreshold cellViscSup viscUpper ≤ cellViscSup := min_le_left cellViscSup viscUpper

/-- `viscThreshold` preserves nonnegativity when both inputs are nonnegative. -/
theorem viscThreshold_nonneg {cellViscSup viscUpper : ℝ}
    (hc : 0 ≤ cellViscSup) (hu : 0 ≤ viscUpper) : 0 ≤ viscThreshold cellViscSup viscUpper :=
  le_min hc hu

/-- On smooth cells (`cellViscSup = 0`), `viscThreshold` vanishes when `0 ≤ viscUpper`. -/
@[simp, grind =] theorem viscThreshold_zero_left {viscUpper : ℝ} (hu : 0 ≤ viscUpper) :
    viscThreshold 0 viscUpper = 0 := min_eq_left hu

/-- Concrete counterexample on 1D unit linear advection (`cMax = 1/2`, `h = 1/10`, `k = 1`,
`maxWaveSpeed = 1`, giving `viscMax = 1/20 > 0`): `viscThresholdLiteral` fails to vanish when
`cellViscSup = 0` and violates the `viscMax` upper bound when `cellViscSup = 1`, whereas
`viscThreshold` satisfies both properties. -/
theorem viscThresholdLiteral_breaks_upper_and_zero :
    viscMax (1 / 2) (1 / 10) 1 1 = 1 / 20 ∧
      viscThresholdLiteral 0 (viscMax (1 / 2) (1 / 10) 1 1) = 1 / 20 ∧
      viscThresholdLiteral 0 (viscMax (1 / 2) (1 / 10) 1 1) ≠ 0 ∧
      viscThreshold 0 (viscMax (1 / 2) (1 / 10) 1 1) = 0 ∧
      ¬ (viscThresholdLiteral 1 (viscMax (1 / 2) (1 / 10) 1 1) ≤
          viscMax (1 / 2) (1 / 10) 1 1) ∧
      viscThreshold 1 (viscMax (1 / 2) (1 / 10) 1 1) ≤ viscMax (1 / 2) (1 / 10) 1 1 := by
  simp only [viscMax_def, viscThresholdLiteral_def, viscThreshold_def]; norm_num

/-- Arithmetic mean of element viscosities over the finite patch `patch` sharing a mesh vertex. -/
def vertexPatchAvg {κ : Type*} (patch : Finset κ) (μCell : κ → ℝ) : ℝ :=
  (∑ K ∈ patch, μCell K) / (patch.card : ℝ)

theorem vertexPatchAvg_def {κ : Type*} (patch : Finset κ) (μCell : κ → ℝ) :
    vertexPatchAvg patch μCell = (∑ K ∈ patch, μCell K) / (patch.card : ℝ) := rfl

@[simp, grind =] theorem vertexPatchAvg_empty {κ : Type*} (μCell : κ → ℝ) :
    vertexPatchAvg (∅ : Finset κ) μCell = 0 := by simp [vertexPatchAvg_def]

@[simp, grind =] theorem vertexPatchAvg_singleton {κ : Type*} (K : κ) (μCell : κ → ℝ) :
    vertexPatchAvg {K} μCell = μCell K := by simp [vertexPatchAvg_def]

/-- Lower patch-extremum bound `inf' ≤ vertexPatchAvg` on any nonempty vertex patch. -/
theorem inf'_le_vertexPatchAvg {κ : Type*} {patch : Finset κ} (hpatch : patch.Nonempty)
    (μCell : κ → ℝ) : patch.inf' hpatch μCell ≤ vertexPatchAvg patch μCell := by
  rw [vertexPatchAvg_def, le_div_iff₀ (Nat.cast_pos.mpr hpatch.card_pos)]
  have hsum : ∑ _K ∈ patch, patch.inf' hpatch μCell ≤ ∑ K ∈ patch, μCell K :=
    Finset.sum_le_sum fun K hK ↦ Finset.inf'_le μCell hK
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

/-- Upper patch-extremum bound `vertexPatchAvg ≤ sup'` on any nonempty vertex patch. -/
theorem vertexPatchAvg_le_sup' {κ : Type*} {patch : Finset κ} (hpatch : patch.Nonempty)
    (μCell : κ → ℝ) : vertexPatchAvg patch μCell ≤ patch.sup' hpatch μCell := by
  rw [vertexPatchAvg_def, div_le_iff₀ (Nat.cast_pos.mpr hpatch.card_pos)]
  have hsum : ∑ K ∈ patch, μCell K ≤ ∑ _K ∈ patch, patch.sup' hpatch μCell :=
    Finset.sum_le_sum fun K hK ↦ Finset.le_sup' μCell hK
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

/-- `vertexPatchAvg` preserves nonnegativity of cell viscosities. -/
theorem vertexPatchAvg_nonneg {κ : Type*} (patch : Finset κ) {μCell : κ → ℝ}
    (hμ : ∀ K ∈ patch, 0 ≤ μCell K) : 0 ≤ vertexPatchAvg patch μCell :=
  div_nonneg (Finset.sum_nonneg hμ) (Nat.cast_nonneg patch.card)

/-- `vertexPatchAvg` preserves strict positivity on any nonempty vertex patch. -/
theorem vertexPatchAvg_pos {κ : Type*} {patch : Finset κ} (hpatch : patch.Nonempty)
    {μCell : κ → ℝ} (hμ : ∀ K ∈ patch, 0 < μCell K) : 0 < vertexPatchAvg patch μCell :=
  div_pos (Finset.sum_pos hμ hpatch) (Nat.cast_pos.mpr hpatch.card_pos)

/-- Constant preservation of `vertexPatchAvg` on any nonempty vertex patch. -/
theorem vertexPatchAvg_const {κ : Type*} {patch : Finset κ} (hpatch : patch.Nonempty) (c : ℝ) :
    vertexPatchAvg patch (fun _ ↦ c) = c := by
  rw [vertexPatchAvg_def, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_pos.mpr hpatch.card_pos).ne']

/-- Affine barycentric evaluation of the element-wise linear interpolant from `(d + 1)` simplex
vertex viscosities `μVert`. -/
def simplexLinearInterp {d : ℕ} (μVert bary : Fin (d + 1) → ℝ) : ℝ :=
  ∑ i : Fin (d + 1), bary i * μVert i

theorem simplexLinearInterp_def {d : ℕ} (μVert bary : Fin (d + 1) → ℝ) :
    simplexLinearInterp μVert bary = ∑ i : Fin (d + 1), bary i * μVert i := rfl

/-- Continuity of `simplexLinearInterp μVert` with respect to barycentric coordinates. -/
theorem continuous_simplexLinearInterp {d : ℕ} (μVert : Fin (d + 1) → ℝ) :
    Continuous (simplexLinearInterp μVert) := by
  rw [funext (simplexLinearInterp_def μVert)]; fun_prop

/-- Vertex nodal agreement: at `bary = Pi.single i 1`, `simplexLinearInterp` returns `μVert i`. -/
@[simp, grind =] theorem simplexLinearInterp_single {d : ℕ} (μVert : Fin (d + 1) → ℝ)
    (i : Fin (d + 1)) : simplexLinearInterp μVert (Pi.single i 1) = μVert i := by
  rw [simplexLinearInterp_def, Finset.sum_eq_single i]; · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Constant reproduction of `simplexLinearInterp` whenever the barycentric weights sum to `1`. -/
theorem simplexLinearInterp_const {d : ℕ} {bary : Fin (d + 1) → ℝ}
    (hbary_sum : ∑ i : Fin (d + 1), bary i = 1) (c : ℝ) :
    simplexLinearInterp (fun _ ↦ c) bary = c := by
  rw [simplexLinearInterp_def, ← Finset.sum_mul, hbary_sum, one_mul]

/-- Nonnegativity preservation of `simplexLinearInterp`. -/
theorem simplexLinearInterp_nonneg {d : ℕ} {μVert bary : Fin (d + 1) → ℝ}
    (hbary : ∀ i, 0 ≤ bary i) (hμ : ∀ i, 0 ≤ μVert i) : 0 ≤ simplexLinearInterp μVert bary :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hbary i) (hμ i)

/-- Minimum-principle lower bound for `simplexLinearInterp` over convex barycentric weights. -/
theorem inf'_le_simplexLinearInterp {d : ℕ} (μVert : Fin (d + 1) → ℝ)
    {bary : Fin (d + 1) → ℝ} (hbary_nonneg : ∀ i, 0 ≤ bary i)
    (hbary_sum : ∑ i : Fin (d + 1), bary i = 1) :
    Finset.univ.inf' Finset.univ_nonempty μVert ≤ simplexLinearInterp μVert bary := by
  rw [show Finset.univ.inf' Finset.univ_nonempty μVert =
    ∑ i : Fin (d + 1), bary i * Finset.univ.inf' Finset.univ_nonempty μVert by
      rw [← Finset.sum_mul, hbary_sum, one_mul], simplexLinearInterp_def]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le μVert (Finset.mem_univ i)) (hbary_nonneg i)

/-- Maximum-principle upper bound for `simplexLinearInterp` over convex barycentric weights. -/
theorem simplexLinearInterp_le_sup' {d : ℕ} (μVert : Fin (d + 1) → ℝ)
    {bary : Fin (d + 1) → ℝ} (hbary_nonneg : ∀ i, 0 ≤ bary i)
    (hbary_sum : ∑ i : Fin (d + 1), bary i = 1) :
    simplexLinearInterp μVert bary ≤ Finset.univ.sup' Finset.univ_nonempty μVert := by
  rw [show Finset.univ.sup' Finset.univ_nonempty μVert =
    ∑ i : Fin (d + 1), bary i * Finset.univ.sup' Finset.univ_nonempty μVert by
      rw [← Finset.sum_mul, hbary_sum, one_mul], simplexLinearInterp_def]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' μVert (Finset.mem_univ i)) (hbary_nonneg i)

/-- Incidence patch of 1D mesh cells `K : Fin N` sharing vertex `i : Fin (N + 1)` on `[0, 1]`. -/
def vertexPatch1D {N : ℕ} (i : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun K : Fin N ↦ K.val = i.val ∨ K.val + 1 = i.val

/-- Every vertex `i : Fin (N + 1)` of an `N`-cell partition (`1 ≤ N`) has a nonempty cell patch. -/
theorem vertexPatch1D_nonempty {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    (vertexPatch1D i).Nonempty := by
  by_cases hi : i.val < N
  · exact ⟨⟨i.val, hi⟩, by simp [vertexPatch1D]⟩
  · exact ⟨⟨N - 1, by omega⟩, by simp [vertexPatch1D]; omega⟩

/-- 1D vertex viscosity vector obtained via `vertexPatchAvg` over `vertexPatch1D`. -/
def vertexVisc1D {N : ℕ} (μCell : Fin N → ℝ) (i : Fin (N + 1)) : ℝ :=
  vertexPatchAvg (vertexPatch1D i) μCell

theorem vertexVisc1D_def {N : ℕ} (μCell : Fin N → ℝ) (i : Fin (N + 1)) :
    vertexVisc1D μCell i = vertexPatchAvg (vertexPatch1D i) μCell := rfl

/-- Left-boundary evaluation of `vertexVisc1D`: at vertex `0`, only cell `0` is incident. -/
theorem vertexVisc1D_zero {N : ℕ} (hN : 1 ≤ N) (μCell : Fin N → ℝ) :
    vertexVisc1D μCell 0 = μCell ⟨0, hN⟩ := by
  have hpatch : vertexPatch1D (0 : Fin (N + 1)) = {⟨0, hN⟩} := by
    ext K; simp [vertexPatch1D, Fin.ext_iff]
  rw [vertexVisc1D_def, hpatch, vertexPatchAvg_singleton]

/-- Right-boundary evaluation of `vertexVisc1D`: at `Fin.last N`, only cell `N - 1` is incident. -/
theorem vertexVisc1D_last {N : ℕ} (hN : 1 ≤ N) (μCell : Fin N → ℝ) :
    vertexVisc1D μCell (Fin.last N) = μCell ⟨N - 1, by omega⟩ := by
  have hpatch : vertexPatch1D (Fin.last N) = {⟨N - 1, by omega⟩} := by
    ext K; simp only [vertexPatch1D, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [vertexVisc1D_def, hpatch, vertexPatchAvg_singleton]

/-- Interior-vertex evaluation of `vertexVisc1D`: `(μCell (i - 1) + μCell i) / 2`. -/
theorem vertexVisc1D_interior {N : ℕ} (μCell : Fin N → ℝ) (i : Fin (N + 1))
    (hi₀ : 0 < i.val) (hiN : i.val < N) :
    vertexVisc1D μCell i = (μCell ⟨i.val - 1, by omega⟩ + μCell ⟨i.val, hiN⟩) / 2 := by
  let KL : Fin N := ⟨i.val - 1, by omega⟩
  let KR : Fin N := ⟨i.val, hiN⟩
  have hne : KL ≠ KR := fun h ↦ by have hv := congrArg Fin.val h; dsimp [KL, KR] at hv; omega
  have hpatch : vertexPatch1D i = {KL, KR} := by
    ext K; simp only [vertexPatch1D, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, KL, KR]; omega
  rw [vertexVisc1D_def, hpatch, vertexPatchAvg_def, Finset.sum_pair hne, Finset.card_pair hne]
  norm_cast

/-- Globally continuous 1D piecewise-linear viscosity interpolant on `[0, 1]` with `N` uniform
cells and vertex values `μVert : Fin (N + 1) → ℝ`. -/
def piecewiseLinear1D (N : ℕ) (μVert : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  μVert 0 + ∑ m : Fin N,
    (μVert m.succ - μVert m.castSucc) * min 1 (max 0 ((N : ℝ) * x - (m : ℝ)))

theorem piecewiseLinear1D_def (N : ℕ) (μVert : Fin (N + 1) → ℝ) (x : ℝ) :
    piecewiseLinear1D N μVert x =
      μVert 0 + ∑ m : Fin N,
        (μVert m.succ - μVert m.castSucc) * min 1 (max 0 ((N : ℝ) * x - (m : ℝ))) := rfl

private lemma telescoping_fin_prefix :
    ∀ (N : ℕ) (v : Fin (N + 1) → ℝ) (k : ℕ) (hk : k ≤ N),
      v 0 + (∑ m : Fin N, if m.val < k then v m.succ - v m.castSucc else 0) = v ⟨k, by omega⟩
  | N, v, 0, _ => by simp
  | N, v, k + 1, hk => by
    let kFin : Fin N := ⟨k, hk⟩
    have hsingle : (∑ m : Fin N, if m.val = k then v m.succ - v m.castSucc else 0) =
        v kFin.succ - v kFin.castSucc := by
      rw [Finset.sum_eq_single kFin]; · simp [kFin]
      · intro m _ hm; exact ite_eq_right_iff.mpr fun hval ↦ absurd (Fin.ext hval) hm
      · intro hkFin; exact absurd (Finset.mem_univ kFin) hkFin
    have hsplit : (∑ m : Fin N, if m.val < k + 1 then v m.succ - v m.castSucc else 0) =
        (∑ m : Fin N, if m.val < k then v m.succ - v m.castSucc else 0) +
          (v kFin.succ - v kFin.castSucc) := by
      rw [← hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.val < k
      · simp [hm, show m.val ≠ k by omega, show m.val < k + 1 by omega]
      · by_cases heq : m.val = k; · simp [heq]
        · simp [hm, heq, show ¬ m.val < k + 1 by omega]
    rw [hsplit, ← add_assoc, telescoping_fin_prefix N v k (by omega)]
    change v ⟨k, by omega⟩ + (v ⟨k + 1, by omega⟩ - v ⟨k, by omega⟩) = v ⟨k + 1, by omega⟩; ring

/-- Left-clamped evaluation: for `x ≤ 0`, `piecewiseLinear1D N μVert x = μVert 0`. -/
theorem piecewiseLinear1D_of_nonpos (N : ℕ) (μVert : Fin (N + 1) → ℝ) {x : ℝ} (hx : x ≤ 0) :
    piecewiseLinear1D N μVert x = μVert 0 := by
  rw [piecewiseLinear1D_def]
  have hzero : ∀ m : Fin N, min (1 : ℝ) (max 0 ((N : ℝ) * x - (m : ℝ))) = 0 := fun m ↦ by
    have hNx : (N : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hx
    rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) m.val]), min_eq_right zero_le_one]
  simp [hzero]

/-- Right-clamped evaluation: for `1 ≤ x`, `piecewiseLinear1D N μVert x = μVert (Fin.last N)`. -/
theorem piecewiseLinear1D_of_one_le (N : ℕ) (μVert : Fin (N + 1) → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    piecewiseLinear1D N μVert x = μVert (Fin.last N) := by
  rw [piecewiseLinear1D_def]
  have hone : ∀ m : Fin N, min (1 : ℝ) (max 0 ((N : ℝ) * x - (m : ℝ))) = 1 := fun m ↦ by
    have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast m.isLt
    have hNx : (N : ℝ) ≤ (N : ℝ) * x := le_mul_of_one_le_right (Nat.cast_nonneg N) hx
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hsum : (∑ m : Fin N, (μVert m.succ - μVert m.castSucc) *
      min 1 (max 0 ((N : ℝ) * x - (m : ℝ)))) =
      ∑ m : Fin N, if m.val < N then μVert m.succ - μVert m.castSucc else 0 :=
    Finset.sum_congr rfl fun m _ ↦ by simp [hone m, m.isLt]
  rw [hsum, telescoping_fin_prefix N μVert N le_rfl]; rfl

/-- Explicit affine formula on the `k`-th mesh cell `[k / N, (k + 1) / N]`. -/
theorem piecewiseLinear1D_on_cell {N : ℕ} (hN : 1 ≤ N) (μVert : Fin (N + 1) → ℝ) (k : Fin N)
    {x : ℝ} (hx : x ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) :
    piecewiseLinear1D N μVert x =
      (1 - ((N : ℝ) * x - (k : ℝ))) * μVert k.castSucc +
        ((N : ℝ) * x - (k : ℝ)) * μVert k.succ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlo : (k : ℝ) ≤ (N : ℝ) * x := by linarith [(div_le_iff₀ hNpos).mp hx.1]
  have hhi : (N : ℝ) * x ≤ (k : ℝ) + 1 := by linarith [(le_div_iff₀ hNpos).mp hx.2]
  rw [piecewiseLinear1D_def]
  have hsingle : (∑ m : Fin N,
      if m = k then (μVert m.succ - μVert m.castSucc) * ((N : ℝ) * x - (k : ℝ)) else 0) =
      (μVert k.succ - μVert k.castSucc) * ((N : ℝ) * x - (k : ℝ)) := by
    rw [Finset.sum_eq_single k]; · simp
    · intro m _ hm; simp [hm]
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  have hsplit : (∑ m : Fin N, (μVert m.succ - μVert m.castSucc) *
      min 1 (max 0 ((N : ℝ) * x - (m : ℝ)))) =
      (∑ m : Fin N, if m.val < k.val then μVert m.succ - μVert m.castSucc else 0) +
        (μVert k.succ - μVert k.castSucc) * ((N : ℝ) * x - (k : ℝ)) := by
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hlt : m.val < k.val
    · have hne : m ≠ k := fun h ↦ by subst h; omega
      have hm1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      simp only [hlt, ↓reduceIte, hne, add_zero]
      rw [max_eq_right (by linarith), min_eq_left (by linarith), mul_one]
    · by_cases heq : m = k
      · subst heq; simp only [hlt, ↓reduceIte, zero_add]
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      · have hgt : k.val + 1 ≤ m.val := by
          have hval_ne : m.val ≠ k.val := fun h ↦ heq (Fin.ext h); omega
        have hm_ge : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        simp only [hlt, ↓reduceIte, heq, add_zero]
        rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]
  rw [hsplit, ← add_assoc, telescoping_fin_prefix N μVert k.val (Nat.le_of_lt k.isLt)]
  change μVert k.castSucc + (μVert k.succ - μVert k.castSucc) * ((N : ℝ) * x - (k : ℝ)) = _; ring

/-- Global continuity of `piecewiseLinear1D`. -/
theorem continuous_piecewiseLinear1D (N : ℕ) (μVert : Fin (N + 1) → ℝ) :
    Continuous (piecewiseLinear1D N μVert) := by
  rw [funext (piecewiseLinear1D_def N μVert)]; fun_prop

/-- Exact nodal interpolation: `piecewiseLinear1D N μVert ((i : ℝ) / N) = μVert i` for `1 ≤ N`. -/
theorem piecewiseLinear1D_node {N : ℕ} (hN : 1 ≤ N) (μVert : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : piecewiseLinear1D N μVert ((i : ℝ) / (N : ℝ)) = μVert i := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  by_cases hi : i.val < N
  · let k : Fin N := ⟨i.val, hi⟩
    have hx : ((i : ℝ) / (N : ℝ)) ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by change (i.val : ℝ) ≤ (i.val : ℝ) + 1; linarith)
        (Nat.cast_nonneg N)⟩
    rw [piecewiseLinear1D_on_cell hN μVert k hx]
    have hNi : (N : ℝ) * ((i : ℝ) / (N : ℝ)) - (k : ℝ) = 0 := by
      change (N : ℝ) * ((i.val : ℝ) / (N : ℝ)) - (i.val : ℝ) = 0
      rw [mul_div_cancel₀ _ hNne, sub_self]
    rw [hNi]; simp [k]
  · have hi_eq : i = Fin.last N := Fin.ext (by simp; omega)
    subst hi_eq; rw [Fin.val_last, div_self hNne]; exact piecewiseLinear1D_of_one_le N μVert le_rfl

private lemma piecewiseLinear1D_mem_Icc_inf_sup (N : ℕ) (μVert : Fin (N + 1) → ℝ) (x : ℝ) :
    piecewiseLinear1D N μVert x ∈
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty μVert)
        (Finset.univ.sup' Finset.univ_nonempty μVert) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [piecewiseLinear1D_def]; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ⟨Finset.inf'_le μVert (Finset.mem_univ 0), Finset.le_sup' μVert (Finset.mem_univ 0)⟩
  · by_cases hx0 : x ≤ 0
    · rw [piecewiseLinear1D_of_nonpos N μVert hx0]
      exact ⟨Finset.inf'_le μVert (Finset.mem_univ 0), Finset.le_sup' μVert (Finset.mem_univ 0)⟩
    · by_cases hx1 : 1 ≤ x
      · rw [piecewiseLinear1D_of_one_le N μVert hx1]
        exact ⟨Finset.inf'_le μVert (Finset.mem_univ (Fin.last N)),
          Finset.le_sup' μVert (Finset.mem_univ (Fin.last N))⟩
      · push Not at hx0 hx1
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hNx_nonneg : 0 ≤ (N : ℝ) * x := mul_nonneg hNpos.le hx0.le
        let k : Fin N := ⟨⌊(N : ℝ) * x⌋₊, (Nat.floor_lt hNx_nonneg).mpr (by nlinarith)⟩
        have hk_lo : (k : ℝ) ≤ (N : ℝ) * x := Nat.floor_le hNx_nonneg
        have hk_hi : (N : ℝ) * x ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
        have hx_cell : x ∈ Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) :=
          ⟨(div_le_iff₀ hNpos).mpr (by linarith), (le_div_iff₀ hNpos).mpr (by linarith)⟩
        rw [piecewiseLinear1D_on_cell hN μVert k hx_cell]
        have hLi := Finset.inf'_le μVert (Finset.mem_univ k.castSucc)
        have hRi := Finset.inf'_le μVert (Finset.mem_univ k.succ)
        have hLs := Finset.le_sup' μVert (Finset.mem_univ k.castSucc)
        have hRs := Finset.le_sup' μVert (Finset.mem_univ k.succ)
        exact ⟨by nlinarith, by nlinarith⟩

/-- Global minimum-principle lower bound for `piecewiseLinear1D` across all `x : ℝ`. -/
theorem inf'_le_piecewiseLinear1D (N : ℕ) (μVert : Fin (N + 1) → ℝ) (x : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty μVert ≤ piecewiseLinear1D N μVert x :=
  (piecewiseLinear1D_mem_Icc_inf_sup N μVert x).1

/-- Global maximum-principle upper bound for `piecewiseLinear1D` across all `x : ℝ`. -/
theorem piecewiseLinear1D_le_sup' (N : ℕ) (μVert : Fin (N + 1) → ℝ) (x : ℝ) :
    piecewiseLinear1D N μVert x ≤ Finset.univ.sup' Finset.univ_nonempty μVert :=
  (piecewiseLinear1D_mem_Icc_inf_sup N μVert x).2

/-- Nonnegativity preservation of `piecewiseLinear1D` for nonnegative vertex viscosities. -/
theorem piecewiseLinear1D_nonneg (N : ℕ) {μVert : Fin (N + 1) → ℝ}
    (hμ : ∀ i, 0 ≤ μVert i) (x : ℝ) : 0 ≤ piecewiseLinear1D N μVert x :=
  (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hμ i).trans
    (inf'_le_piecewiseLinear1D N μVert x)

end ViscosityThresholdAndSmoothing

/-! ### Section 3.2: Scalar Entropy Pairs and the Entropy Viscosity (EV) Operator -/

section EntropyViscosity

/-- Smooth convex entropy pair `(E, F)` for a `d`-dimensional scalar conservation law with flux
`f : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin d) ℝ`. -/
def IsScalarEntropyPair {d : ℕ} (E : ℝ → ℝ) (F : Fin d → ℝ → ℝ)
    (f : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin d) ℝ) : Prop :=
  ConvexOn ℝ Set.univ E ∧ Differentiable ℝ E ∧ (∀ j : Fin d, Differentiable ℝ (F j)) ∧
    ∀ w : ℝ, ∀ j : Fin d, deriv (F j) w = deriv E w * deriv (fun s ↦ f (fun _ ↦ s) 0 j) w

@[simp, grind =] theorem isScalarEntropyPair_iff {d : ℕ} {E : ℝ → ℝ} {F : Fin d → ℝ → ℝ}
    {f : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin d) ℝ} :
    IsScalarEntropyPair E F f ↔
      ConvexOn ℝ Set.univ E ∧ Differentiable ℝ E ∧ (∀ j : Fin d, Differentiable ℝ (F j)) ∧
        ∀ w : ℝ, ∀ j : Fin d, deriv (F j) w = deriv E w * deriv (fun s ↦ f (fun _ ↦ s) 0 j) w :=
  Iff.rfl

private lemma convexOn_half_sq : ConvexOn ℝ Set.univ (fun w : ℝ ↦ w ^ 2 / 2) := by
  have hconv : ConvexOn ℝ Set.univ (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) :=
    (Even.convexOn_pow (n := 2) ⟨1, rfl⟩).smul (by positivity)
  convert hconv using 1; ext w; ring

/-- Quadratic entropy `E(w) = w^2 / 2` with `F_j(w) = β_j w^2 / 2` forms an `IsScalarEntropyPair`
for `d`-dimensional linear advection `f(u)_{0, j} = β_j u_0`. -/
theorem isScalarEntropyPair_quad_advection {d : ℕ} (β : Fin d → ℝ) :
    IsScalarEntropyPair (fun w ↦ w ^ 2 / 2) (fun j w ↦ β j * (w ^ 2 / 2))
      (fun u ↦ Matrix.of fun _ j ↦ β j * u 0) := by
  refine ⟨convexOn_half_sq, by fun_prop, fun _ ↦ by fun_prop, fun w j ↦ ?_⟩
  have hE : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) w w := by
    simpa using ((hasDerivAt_pow 2 w).div_const 2)
  have hF : HasDerivAt (fun s : ℝ ↦ β j * (s ^ 2 / 2)) (β j * w) w := by
    simpa using hE.const_mul (β j)
  have hf : HasDerivAt (fun s : ℝ ↦ β j * s) (β j) w := by
    simpa using (hasDerivAt_id w).const_mul (β j)
  rw [hF.deriv, hE.deriv]; simp only [Matrix.of_apply]; rw [hf.deriv, mul_comm]

/-- Quadratic entropy `E(w) = w^2 / 2` with `F_0(w) = w^3 / 3` forms an `IsScalarEntropyPair`
for 1D inviscid Burgers' equation `f(u)_{0, 0} = u_0^2 / 2`. -/
theorem isScalarEntropyPair_quad_burgers :
    IsScalarEntropyPair (d := 1) (fun w ↦ w ^ 2 / 2) (fun _ w ↦ w ^ 3 / 3)
      (fun u ↦ Matrix.of fun _ _ ↦ u 0 ^ 2 / 2) := by
  refine ⟨convexOn_half_sq, by fun_prop, fun _ ↦ by fun_prop, fun w _ ↦ ?_⟩
  have hE : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) w w := by
    simpa using ((hasDerivAt_pow 2 w).div_const 2)
  have hF : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (w ^ 2) w := by
    convert (hasDerivAt_pow 3 w).div_const 3 using 1; ring
  simp only [Matrix.of_apply]; rw [hF.deriv, hE.deriv]; ring

/-- Space-time entropy residual `D_h(x, t) = ∂_t E(u_h) + ∇ · F(u_h)`. -/
def entropyResidual {d : ℕ} (E : ℝ → ℝ) (F : Fin d → ℝ → ℝ)
    (uh : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ E (uh x s)) t + ∑ j : Fin d, coordPartial (fun z ↦ F j (uh z t)) j x

theorem entropyResidual_def {d : ℕ} (E : ℝ → ℝ) (F : Fin d → ℝ → ℝ)
    (uh : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    entropyResidual E F uh x t =
      deriv (fun s ↦ E (uh x s)) t + ∑ j : Fin d, coordPartial (fun z ↦ F j (uh z t)) j x := rfl

/-- Smooth inviscid entropy conservation law: if `(E, F)` is a scalar entropy pair for `f` (with
differentiable scalar flux components) and `u` is a coordinate-differentiable classical solution of
the inviscid conservation law `∂_t u + ∇ · f(u) = 0`, then `∂_t E(u) + ∇ · F(u) = 0` at every
`(x, t) ∈ Ω × (0, T]`. -/
theorem entropy_conservation_of_strongSol {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {E : ℝ → ℝ} {F : Fin d → ℝ → ℝ} {f : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → Fin 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → Fin 1 → ℝ}
    (hEF : IsScalarEntropyPair E F f)
    (hf : ∀ j : Fin d, Differentiable ℝ (fun s ↦ f (fun _ ↦ s) 0 j))
    (hu : IsStrongConvectionDiffusionSol Ω T (fun _ ↦ 0) f u₀ u)
    (hu_coord : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ∀ j : Fin d,
      DifferentiableCoordAt (fun z ↦ u z t 0) x j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    deriv (fun s ↦ E (u x s 0)) t +
      ∑ j : Fin d, coordPartial (fun z ↦ F j (u z t 0)) j x = 0 := by
  obtain ⟨_, hEdiff, hFdiff, hcompat⟩ := isScalarEntropyPair_iff.mp hEF
  obtain ⟨_, _, hsol⟩ := isStrongConvectionDiffusionSol_iff.mp hu
  obtain ⟨hu_t, _, hu_pde⟩ := hsol x hx t ht 0
  have hEt : deriv (fun s ↦ E (u x s 0)) t = deriv E (u x t 0) * deriv (fun s ↦ u x s 0) t :=
    ((hEdiff (u x t 0)).hasDerivAt.comp t hu_t.hasDerivAt).deriv
  let φ : Fin d → ℝ → ℝ := fun j s ↦ u (coordSlice x j s) t 0
  have hφ0 : ∀ j : Fin d, φ j 0 = u x t 0 := fun j ↦ by simp [φ]
  have hslice_u : ∀ j : Fin d, HasDerivAt (φ j) (coordPartial (fun z ↦ u z t 0) j x) 0 :=
    fun j ↦ by
      rw [coordPartial_def]; exact (differentiableCoordAt_iff.mp (hu_coord x hx t ht j)).hasDerivAt
  have hFx : ∀ j : Fin d, coordPartial (fun z ↦ F j (u z t 0)) j x =
      deriv (F j) (u x t 0) * coordPartial (fun z ↦ u z t 0) j x := fun j ↦ by
    have hF_at : HasDerivAt (F j) (deriv (F j) (u x t 0)) (φ j 0) := by
      rw [hφ0 j]; exact (hFdiff j (u x t 0)).hasDerivAt
    exact coordPartial_eq_of_hasDerivAt (hF_at.comp (0 : ℝ) (hslice_u j))
  have hfx : ∀ j : Fin d,
      coordPartial (fun z ↦ convectionDiffusionFlux (fun _ ↦ 0) f u z t 0 j) j x =
        deriv (fun s ↦ f (fun _ ↦ s) 0 j) (u x t 0) * coordPartial (fun z ↦ u z t 0) j x :=
    fun j ↦ by
      have hf_at : HasDerivAt (fun s ↦ f (fun _ ↦ s) 0 j)
          (deriv (fun s ↦ f (fun _ ↦ s) 0 j) (u x t 0)) (φ j 0) := by
        rw [hφ0 j]; exact (hf j (u x t 0)).hasDerivAt
      have hcomp := hf_at.comp (0 : ℝ) (hslice_u j)
      have hfun : ((fun s ↦ f (fun _ ↦ s) 0 j) ∘ φ j) =
          fun s ↦ convectionDiffusionFlux (fun _ ↦ 0) f u (coordSlice x j s) t 0 j := by
        funext s
        have hvec : (fun _ : Fin 1 ↦ φ j s) = u (coordSlice x j s) t := by
          ext r; rw [Fin.eq_zero r]
        simp only [Function.comp_apply, convectionDiffusionFlux_zero_visc, hvec]
      rw [hfun] at hcomp; exact coordPartial_eq_of_hasDerivAt hcomp
  rw [hEt]
  have hsumF : (∑ j : Fin d, coordPartial (fun z ↦ F j (u z t 0)) j x) =
      deriv E (u x t 0) * ∑ j : Fin d,
        coordPartial (fun z ↦ convectionDiffusionFlux (fun _ ↦ 0) f u z t 0 j) j x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hFx j, hcompat (u x t 0) j, hfx j, mul_assoc]
  rw [hsumF, ← mul_add, hu_pde, mul_zero]

/-- Smooth inviscid strong solutions satisfy the entropy inequality `∂_t E(u) + ∇ · F(u) ≤ 0`. -/
theorem entropy_inequality_of_strongSol {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {E : ℝ → ℝ} {F : Fin d → ℝ → ℝ} {f : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → Fin 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → Fin 1 → ℝ}
    (hEF : IsScalarEntropyPair E F f)
    (hf : ∀ j : Fin d, Differentiable ℝ (fun s ↦ f (fun _ ↦ s) 0 j))
    (hu : IsStrongConvectionDiffusionSol Ω T (fun _ ↦ 0) f u₀ u)
    (hu_coord : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ∀ j : Fin d,
      DifferentiableCoordAt (fun z ↦ u z t 0) x j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    deriv (fun s ↦ E (u x s 0)) t + ∑ j : Fin d, coordPartial (fun z ↦ F j (u z t 0)) j x ≤ 0 :=
  (entropy_conservation_of_strongSol hEF hf hu hu_coord hx ht).le

/-- Exact vanishing of `entropyResidual` on smooth inviscid strong solutions. -/
theorem entropyResidual_eq_zero_of_strongSol {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {E : ℝ → ℝ} {F : Fin d → ℝ → ℝ} {f : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → Fin 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → Fin 1 → ℝ}
    (hEF : IsScalarEntropyPair E F f)
    (hf : ∀ j : Fin d, Differentiable ℝ (fun s ↦ f (fun _ ↦ s) 0 j))
    (hu : IsStrongConvectionDiffusionSol Ω T (fun _ ↦ 0) f u₀ u)
    (hu_coord : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ∀ j : Fin d,
      DifferentiableCoordAt (fun z ↦ u z t 0) x j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    entropyResidual E F (fun z s ↦ u z s 0) x t = 0 :=
  entropy_conservation_of_strongSol hEF hf hu hu_coord hx ht

/-- Entropy-flux interface jump indicator `(h / k)⁻¹ * jumpDot`. -/
def entropyJumpIndicator (h : ℝ) (k : ℕ) (jumpDot : ℝ) : ℝ := (h / (k : ℝ))⁻¹ * jumpDot

theorem entropyJumpIndicator_def (h : ℝ) (k : ℕ) (jumpDot : ℝ) :
    entropyJumpIndicator h k jumpDot = (h / (k : ℝ))⁻¹ * jumpDot := rfl

@[simp, grind =] theorem entropyJumpIndicator_zero_jump (h : ℝ) (k : ℕ) :
    entropyJumpIndicator h k 0 = 0 := by simp [entropyJumpIndicator_def]

/-- Local cell entropy viscosity `cK * (h / k)^2 * max |Dh| |Hh| / entropyDevSup`. -/
def evCellViscosity (cK h : ℝ) (k : ℕ) (Dh Hh entropyDevSup : ℝ) : ℝ :=
  cK * (h / (k : ℝ)) ^ 2 * max |Dh| |Hh| / entropyDevSup

theorem evCellViscosity_def (cK h : ℝ) (k : ℕ) (Dh Hh entropyDevSup : ℝ) :
    evCellViscosity cK h k Dh Hh entropyDevSup =
      cK * (h / (k : ℝ)) ^ 2 * max |Dh| |Hh| / entropyDevSup := rfl

/-- Thresholded Entropy Viscosity `min(evCellViscosity, viscMax)`. -/
def evBoundedViscosity (cK cMax h : ℝ) (k : ℕ) (Dh Hh entropyDevSup maxWaveSpeed : ℝ) : ℝ :=
  viscThreshold (evCellViscosity cK h k Dh Hh entropyDevSup) (viscMax cMax h k maxWaveSpeed)

theorem evBoundedViscosity_def (cK cMax h : ℝ) (k : ℕ)
    (Dh Hh entropyDevSup maxWaveSpeed : ℝ) :
    evBoundedViscosity cK cMax h k Dh Hh entropyDevSup maxWaveSpeed =
      viscThreshold (evCellViscosity cK h k Dh Hh entropyDevSup)
        (viscMax cMax h k maxWaveSpeed) := rfl

/-- Nonnegativity of `evCellViscosity` for `0 ≤ cK` and `0 ≤ entropyDevSup`. -/
theorem evCellViscosity_nonneg {cK entropyDevSup : ℝ} (hcK : 0 ≤ cK) (h : ℝ) (k : ℕ)
    (Dh Hh : ℝ) (hdev : 0 ≤ entropyDevSup) : 0 ≤ evCellViscosity cK h k Dh Hh entropyDevSup := by
  rw [evCellViscosity_def]
  have hmax : 0 ≤ max |Dh| |Hh| := (abs_nonneg Dh).trans (le_max_left _ _); positivity

/-- Quadratic `(h / k)^2` scaling of `evCellViscosity` under mesh rescaling `h ↦ α * h`. -/
theorem evCellViscosity_scale_mesh (cK α h : ℝ) (k : ℕ) (Dh Hh entropyDevSup : ℝ) :
    evCellViscosity cK (α * h) k Dh Hh entropyDevSup =
      α ^ 2 * evCellViscosity cK h k Dh Hh entropyDevSup := by
  rw [evCellViscosity_def, evCellViscosity_def]; ring

/-- `evCellViscosity` vanishes identically when `Dh = 0` and `Hh = 0`. -/
@[simp, grind =] theorem evCellViscosity_zero (cK h : ℝ) (k : ℕ) (entropyDevSup : ℝ) :
    evCellViscosity cK h k 0 0 entropyDevSup = 0 := by simp [evCellViscosity_def]

/-- Nonnegativity of `evBoundedViscosity` under nonnegative physical and tuning parameters. -/
theorem evBoundedViscosity_nonneg {cK cMax h entropyDevSup maxWaveSpeed : ℝ}
    (hcK : 0 ≤ cK) (hcMax : 0 ≤ cMax) (hh : 0 ≤ h) (k : ℕ) (Dh Hh : ℝ)
    (hdev : 0 ≤ entropyDevSup) (hw : 0 ≤ maxWaveSpeed) :
    0 ≤ evBoundedViscosity cK cMax h k Dh Hh entropyDevSup maxWaveSpeed :=
  viscThreshold_nonneg (evCellViscosity_nonneg hcK h k Dh Hh hdev) (viscMax_nonneg hcMax hh k hw)

/-- `evBoundedViscosity` respects the linear `O(h / k)` upper bound `viscMax`. -/
theorem evBoundedViscosity_le_viscMax (cK cMax h : ℝ) (k : ℕ)
    (Dh Hh entropyDevSup maxWaveSpeed : ℝ) :
    evBoundedViscosity cK cMax h k Dh Hh entropyDevSup maxWaveSpeed ≤
      viscMax cMax h k maxWaveSpeed := viscThreshold_le_upper _ _

/-- `evBoundedViscosity` vanishes when `Dh = 0` and `Hh = 0` for nonnegative `viscMax` inputs. -/
theorem evBoundedViscosity_zero {cMax h maxWaveSpeed : ℝ} (hcMax : 0 ≤ cMax) (hh : 0 ≤ h)
    (hw : 0 ≤ maxWaveSpeed) (cK : ℝ) (k : ℕ) (entropyDevSup : ℝ) :
    evBoundedViscosity cK cMax h k 0 0 entropyDevSup maxWaveSpeed = 0 := by
  rw [evBoundedViscosity_def, evCellViscosity_zero,
    viscThreshold_zero_left (viscMax_nonneg hcMax hh k hw)]

end EntropyViscosity

/-! ### Section 3.3: Softplus, Smooth Hidden Activations, Softplus FNNs, and Supervised Loss -/

section NeuralNetworksAndActivations

/-- Output-layer softplus activation `softplus(t) = log(1 + e^t)`. -/
def softplus (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

theorem softplus_def (t : ℝ) : softplus t = Real.log (1 + Real.exp t) := rfl

@[simp, grind =] theorem softplus_zero : softplus 0 = Real.log 2 := by
  rw [softplus_def, Real.exp_zero]; norm_num

/-- Strict positivity `0 < softplus t` for every `t : ℝ`. -/
theorem softplus_pos (t : ℝ) : 0 < softplus t := Real.log_pos (by linarith [Real.exp_pos t])

/-- Non-vanishing of `softplus`: `softplus t ≠ 0` for every `t : ℝ`. -/
theorem softplus_ne_zero (t : ℝ) : softplus t ≠ 0 := (softplus_pos t).ne'

/-- Exact `HasDerivAt` derivative `e^t / (1 + e^t)` of `softplus` at `t`. -/
theorem hasDerivAt_softplus (t : ℝ) :
    HasDerivAt softplus (Real.exp t / (1 + Real.exp t)) t := by
  have hexp : HasDerivAt (fun s ↦ 1 + Real.exp s) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  exact hexp.log (by positivity)

/-- Closed-form logistic derivative `deriv softplus t = e^t / (1 + e^t)`. -/
theorem deriv_softplus (t : ℝ) : deriv softplus t = Real.exp t / (1 + Real.exp t) :=
  (hasDerivAt_softplus t).deriv

/-- The derivative of `softplus` lies strictly in `(0, 1)` everywhere on `ℝ`. -/
theorem deriv_softplus_mem_Ioo (t : ℝ) : deriv softplus t ∈ Set.Ioo 0 1 := by
  rw [deriv_softplus]
  have hexp := Real.exp_pos t; have hden : 0 < 1 + Real.exp t := by linarith
  exact ⟨div_pos hexp hden, (div_lt_one hden).mpr (by linarith)⟩

/-- `softplus` is strictly increasing on `ℝ`. -/
theorem strictMono_softplus : StrictMono softplus := fun _ _ hab ↦
  Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr hab])

/-- `softplus` is smooth of every order (`ContDiff ℝ ⊤`, real-analytic on `ℝ`). -/
theorem contDiff_softplus : ContDiff ℝ ⊤ softplus :=
  (contDiff_const.add Real.contDiff_exp).log fun _ ↦ by positivity

/-- `softplus` is convex on `ℝ`. -/
theorem convexOn_softplus : ConvexOn ℝ Set.univ softplus := by
  have hdiff : Differentiable ℝ softplus := fun t ↦ (hasDerivAt_softplus t).differentiableAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn fun a _ b _ hab ↦ ?_
  rw [deriv_softplus, deriv_softplus, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_le_exp.mpr hab]

/-- Strict lower ReLU bound `max 0 t < softplus t` for every `t : ℝ`. -/
theorem max_zero_lt_softplus (t : ℝ) : max 0 t < softplus t := by
  refine max_lt (softplus_pos t) ?_
  calc
    t = Real.log (Real.exp t) := (Real.log_exp t).symm
    _ < Real.log (1 + Real.exp t) := Real.log_lt_log (Real.exp_pos t) (by linarith)

/-- Sharp upper ReLU approximation bound `softplus t ≤ max 0 t + log 2` for every `t : ℝ`. -/
theorem softplus_le_max_zero_add_log_two (t : ℝ) : softplus t ≤ max 0 t + Real.log 2 := by
  rw [softplus_def]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_left ht, zero_add]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr ht])
  · rw [max_eq_right ht]
    calc
      Real.log (1 + Real.exp t) ≤ Real.log (Real.exp t * 2) :=
        Real.log_le_log (by positivity) (by linarith [Real.one_le_exp ht])
      _ = t + Real.log 2 := by rw [Real.log_mul (Real.exp_pos t).ne' two_ne_zero, Real.log_exp]

/-- Sigmoid Linear Unit (SiLU) activation `silu(t) = t / (1 + e^{-t})`. -/
def silu (t : ℝ) : ℝ := t / (1 + Real.exp (-t))

theorem silu_def (t : ℝ) : silu t = t / (1 + Real.exp (-t)) := rfl

@[simp, grind =] theorem silu_zero : silu 0 = 0 := by simp [silu_def]

/-- `silu` is smooth of every order (`ContDiff ℝ ⊤`). -/
theorem contDiff_silu : ContDiff ℝ ⊤ silu :=
  contDiff_id.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)) fun _ ↦ by positivity

/-- Exponential Linear Unit (ELU) activation `elu(α, t)` with slope parameter `α`. -/
def elu (α t : ℝ) : ℝ := if 0 ≤ t then t else α * (Real.exp t - 1)

theorem elu_def (α t : ℝ) : elu α t = if 0 ≤ t then t else α * (Real.exp t - 1) := rfl

@[simp, grind =] theorem elu_zero (α : ℝ) : elu α 0 = 0 := by simp [elu_def]

/-- On nonnegative inputs `0 ≤ t`, `elu α t = t`. -/
theorem elu_of_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : elu α t = t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- On negative inputs `t < 0`, `elu α t = α * (exp t - 1)`. -/
theorem elu_of_neg (α : ℝ) {t : ℝ} (ht : t < 0) : elu α t = α * (Real.exp t - 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

/-- `elu α` is globally continuous on `ℝ` for every slope parameter `α`. -/
theorem continuous_elu (α : ℝ) : Continuous (elu α) := by
  rw [funext (elu_def α)]
  refine Continuous.if_le continuous_id (by fun_prop) continuous_const (by fun_prop) ?_
  intro t ht; subst ht; simp

/-- Exact Gaussian Error Linear Unit (GeLU) activation
`gelu(t) = t * (1/2 + (1 / √(2π)) * ∫_0^t e^{-s^2 / 2} ds)`. -/
def gelu (t : ℝ) : ℝ :=
  t * (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2))

theorem gelu_def (t : ℝ) :
    gelu t =
      t * (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2)) := rfl

@[simp, grind =] theorem gelu_zero : gelu 0 = 0 := by simp [gelu_def]

private lemma analyticOnNhd_gaussIntegral :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2)) Set.univ := by
  intro t₀ _
  let φ : ℝ → ℂ := fun u ↦ ((Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) : ℂ)
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  let H : ℂ × ℂ → ℂ := fun p ↦ p.1 * Complex.exp (-(p.2 * p.1) ^ 2 / 2)
  let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hH_an : ∀ w ∈ K, AnalyticAt ℂ H ((t₀ : ℂ), w) := fun w _ ↦
    analyticAt_fst.mul (((((analyticAt_snd.mul analyticAt_fst).pow 2).neg).mul
      analyticAt_const)).cexp
  let F : ℂ → ℂ := fun z ↦ ∫ u in Set.Ioc (0 : ℝ) 1, (1 : ℂ) • H (z, φ u)
  have hF_an : AnalyticAt ℂ F (t₀ : ℂ) :=
    TauCeti.analyticAt_integral_smul (isCompact_Icc.image Complex.continuous_ofReal) hφ
      (fun u ↦ ⟨_, (Set.projIcc 0 1 zero_le_one u).2, rfl⟩) hH_an (integrable_const (1 : ℂ))
  have hreal_an : AnalyticAt ℝ (fun t : ℝ ↦ (F (t : ℂ)).re) t₀ :=
    (Complex.reCLM.analyticAt _).comp (hF_an.restrictScalars.comp (Complex.ofRealCLM.analyticAt t₀))
  refine hreal_an.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [F]
  have hchg : ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2) =
      ∫ u in (0 : ℝ)..1, t * Real.exp (-(u * t) ^ 2 / 2) := by
    have hsmul := intervalIntegral.smul_integral_comp_mul_right
      (f := fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (a := (0 : ℝ)) (b := (1 : ℝ)) t
    simp only [smul_eq_mul, zero_mul, one_mul, ← intervalIntegral.integral_const_mul] at hsmul
    exact hsmul.symm
  rw [hchg, intervalIntegral.integral_of_le zero_le_one]
  have hpt : Set.EqOn (fun u : ℝ ↦ (1 : ℂ) • H ((t : ℂ), φ u))
      (fun u : ℝ ↦ ((t * Real.exp (-(u * t) ^ 2 / 2) : ℝ) : ℂ)) (Set.Ioc 0 1) := fun u hu ↦ by
    have hproj := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hu.1.le, hu.2⟩)
    simp only [H, φ, hproj, one_smul, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpt, integral_complex_ofReal,
    Complex.ofReal_re]

/-- `gelu` is smooth of every order (`ContDiff ℝ ⊤`, real-analytic on `ℝ`). -/
theorem contDiff_gelu : ContDiff ℝ ⊤ gelu := by
  rw [funext gelu_def]
  exact contDiff_id.mul
    (contDiff_const.add (contDiff_const.mul analyticOnNhd_gaussIntegral.contDiff))

/-- Feed-forward neural network with hidden trunk `Φ : NeuralNetwork.ANN` (using activation `σ`),
scalar output weights `(wOut, bOut)`, and output activation `softplus`. -/
def evalSoftplusFNN (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ) (x : Fin Φ.inDim → ℝ) : ℝ :=
  softplus (dotProduct wOut (Φ.realize σ x) + bOut)

theorem evalSoftplusFNN_def (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ) (x : Fin Φ.inDim → ℝ) :
    evalSoftplusFNN σ Φ wOut bOut x = softplus (dotProduct wOut (Φ.realize σ x) + bOut) := rfl

/-- Strict positivity `0 < evalSoftplusFNN σ Φ wOut bOut x` for all inputs `x`. -/
theorem evalSoftplusFNN_pos (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANN)
    (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ) (x : Fin Φ.inDim → ℝ) :
    0 < evalSoftplusFNN σ Φ wOut bOut x := softplus_pos _

/-- Whenever `ContDiff ℝ ⊤ σ`, `evalSoftplusFNN σ Φ wOut bOut` satisfies `ContDiff ℝ ⊤`. -/
theorem contDiff_evalSoftplusFNN {σ : ℝ → ℝ} (hσ : ContDiff ℝ ⊤ σ) (Φ : NeuralNetwork.ANN)
    (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ) : ContDiff ℝ ⊤ (evalSoftplusFNN σ Φ wOut bOut) := by
  have hreal : ContDiff ℝ ⊤ (Φ.realize σ) := Φ.contDiff_realize hσ
  have hlin : ContDiff ℝ ⊤ (fun x : Fin Φ.inDim → ℝ ↦ dotProduct wOut (Φ.realize σ x) + bOut) :=
    (ContDiff.sum fun j _ ↦ contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin Φ.outDim ↦ ℝ) j).comp hreal)).add contDiff_const
  rw [funext (evalSoftplusFNN_def σ Φ wOut bOut)]; exact contDiff_softplus.comp hlin

/-- Smoothness (`ContDiff ℝ ⊤`) of `gelu`-activated softplus-output FNNs. -/
theorem contDiff_evalSoftplusFNN_gelu (Φ : NeuralNetwork.ANN)
    (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ) : ContDiff ℝ ⊤ (evalSoftplusFNN gelu Φ wOut bOut) :=
  contDiff_evalSoftplusFNN contDiff_gelu Φ wOut bOut

/-- Smoothness (`ContDiff ℝ ⊤`) of `silu`-activated softplus-output FNNs. -/
theorem contDiff_evalSoftplusFNN_silu (Φ : NeuralNetwork.ANN)
    (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ) : ContDiff ℝ ⊤ (evalSoftplusFNN silu Φ wOut bOut) :=
  contDiff_evalSoftplusFNN contDiff_silu Φ wOut bOut

/-- Smoothness (`ContDiff ℝ ⊤`) of `Real.tanh`-activated softplus-output FNNs. -/
theorem contDiff_evalSoftplusFNN_tanh (Φ : NeuralNetwork.ANN)
    (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ) : ContDiff ℝ ⊤ (evalSoftplusFNN Real.tanh Φ wOut bOut) :=
  contDiff_evalSoftplusFNN NeuralNetwork.contDiff_tanh Φ wOut bOut

/-- Explicitly parameterized 2-layer softplus-output FNN with input dimension `nIn`, hidden width
`width`, hidden activation `σ`, and flattened parameter vector `θ`. -/
def paramSoftplusFNN {nIn width : ℕ} (σ : ℝ → ℝ)
    (θ : Fin (width * nIn + width + width + 1) → ℝ) (x : Fin nIn → ℝ) : ℝ :=
  softplus ((∑ r : Fin width, θ ⟨width * nIn + width + r.val, by omega⟩ *
    σ ((∑ j : Fin nIn, θ ⟨r.val * nIn + j.val,
        calc r.val * nIn + j.val < (r.val + 1) * nIn := by rw [Nat.succ_mul]; omega
          _ ≤ width * nIn + width + width + 1 :=
            (Nat.mul_le_mul_right nIn r.isLt).trans (by omega)⟩ * x j) +
      θ ⟨width * nIn + r.val, by omega⟩)) + θ ⟨width * nIn + width + width, by omega⟩)

theorem paramSoftplusFNN_def {nIn width : ℕ} (σ : ℝ → ℝ)
    (θ : Fin (width * nIn + width + width + 1) → ℝ) (x : Fin nIn → ℝ) :
    paramSoftplusFNN σ θ x =
      softplus ((∑ r : Fin width, θ ⟨width * nIn + width + r.val, by omega⟩ *
        σ ((∑ j : Fin nIn, θ ⟨r.val * nIn + j.val,
            calc r.val * nIn + j.val < (r.val + 1) * nIn := by rw [Nat.succ_mul]; omega
              _ ≤ width * nIn + width + width + 1 :=
                (Nat.mul_le_mul_right nIn r.isLt).trans (by omega)⟩ * x j) +
          θ ⟨width * nIn + r.val, by omega⟩)) + θ ⟨width * nIn + width + width, by omega⟩) := rfl

/-- Guaranteed strict positivity `0 < paramSoftplusFNN σ θ x` for all `θ` and `x`. -/
theorem paramSoftplusFNN_pos {nIn width : ℕ} (σ : ℝ → ℝ)
    (θ : Fin (width * nIn + width + width + 1) → ℝ) (x : Fin nIn → ℝ) :
    0 < paramSoftplusFNN σ θ x := softplus_pos _

/-- Joint smoothness (`ContDiff ℝ ⊤`) of `(θ, x) ↦ paramSoftplusFNN σ θ x` whenever
`ContDiff ℝ ⊤ σ`. -/
theorem contDiff_uncurry_paramSoftplusFNN {nIn width : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ ⊤ σ) :
    ContDiff ℝ ⊤
      (fun p : (Fin (width * nIn + width + width + 1) → ℝ) × (Fin nIn → ℝ) ↦
        paramSoftplusFNN σ p.1 p.2) := by
  let P := width * nIn + width + width + 1
  have hθ : ∀ idx : Fin P, ContDiff ℝ ⊤ (fun p : (Fin P → ℝ) × (Fin nIn → ℝ) ↦ p.1 idx) :=
    fun idx ↦ (contDiff_apply ℝ (fun _ : Fin P ↦ ℝ) idx).comp contDiff_fst
  have hx : ∀ j : Fin nIn, ContDiff ℝ ⊤ (fun p : (Fin P → ℝ) × (Fin nIn → ℝ) ↦ p.2 j) :=
    fun j ↦ (contDiff_apply ℝ (fun _ : Fin nIn ↦ ℝ) j).comp contDiff_snd
  refine contDiff_softplus.comp ((ContDiff.sum fun r _ ↦ ?_).add
    (hθ ⟨width * nIn + width + width, by omega⟩))
  exact (hθ ⟨width * nIn + width + r.val, by omega⟩).mul
    (hσ.comp ((ContDiff.sum fun j _ ↦
      (hθ ⟨r.val * nIn + j.val,
        calc r.val * nIn + j.val < (r.val + 1) * nIn := by rw [Nat.succ_mul]; omega
          _ ≤ width * nIn + width + width + 1 :=
            (Nat.mul_le_mul_right nIn r.isLt).trans (by omega)⟩).mul (hx j)).add
      (hθ ⟨width * nIn + r.val, by omega⟩)))

/-- Classical supervised training loss averaging discrete `q`-norm prediction errors across
`Ntrain` labeled examples. -/
def classicSupervisedLoss {Ntrain nOut : ℕ} (q : ℝ)
    (target pred : Fin Ntrain → Fin nOut → ℝ) : ℝ :=
  (1 / (Ntrain : ℝ)) * ∑ i : Fin Ntrain, vecQNorm q (fun r ↦ target i r - pred i r)

theorem classicSupervisedLoss_def {Ntrain nOut : ℕ} (q : ℝ)
    (target pred : Fin Ntrain → Fin nOut → ℝ) :
    classicSupervisedLoss q target pred =
      (1 / (Ntrain : ℝ)) * ∑ i : Fin Ntrain, vecQNorm q (fun r ↦ target i r - pred i r) := rfl

/-- `classicSupervisedLoss` is always nonnegative. -/
theorem classicSupervisedLoss_nonneg {Ntrain nOut : ℕ} (q : ℝ)
    (target pred : Fin Ntrain → Fin nOut → ℝ) : 0 ≤ classicSupervisedLoss q target pred := by
  rw [classicSupervisedLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ vecQNorm_nonneg q _)

/-- For `0 < Ntrain` and `0 < q`, `classicSupervisedLoss q target pred = 0 ↔ target = pred`. -/
theorem classicSupervisedLoss_eq_zero_iff {Ntrain nOut : ℕ} {q : ℝ}
    (hN : 0 < Ntrain) (hq : 0 < q) (target pred : Fin Ntrain → Fin nOut → ℝ) :
    classicSupervisedLoss q target pred = 0 ↔ target = pred := by
  have hNpos : (0 : ℝ) < 1 / (Ntrain : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  constructor
  · intro hloss
    rw [classicSupervisedLoss_def, mul_eq_zero, or_iff_right hNpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ vecQNorm_nonneg q _] at hloss
    ext i r
    have hi := hloss i (Finset.mem_univ i); rw [vecQNorm_def] at hi
    have hpow0 : vecQNormPow q (fun s ↦ target i s - pred i s) = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos
        (lt_of_le_of_ne (vecQNormPow_nonneg q _) (Ne.symm hne)) (1 / q)).ne' hi
    rw [vecQNormPow_def,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q] at hpow0
    have hr := hpow0 r (Finset.mem_univ r)
    have habs0 : |target i r - pred i r| = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) q).ne' hr
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  · rintro rfl; rw [classicSupervisedLoss_def]
    have hsum : (∑ i : Fin Ntrain, vecQNorm q (fun r ↦ target i r - target i r)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show (fun r : Fin nOut ↦ target i r - target i r) = 0 from funext fun _ ↦ sub_self _,
          vecQNorm_zero_vec hq]
    rw [hsum, mul_zero]

end NeuralNetworksAndActivations

/-! ### Section 3.4 & 4.3: Neural Viscosity Statistics, Global Scaling, and Output Rescaling -/

section NeuralViscosityOperator

/-- Arithmetic mean of `(M + 1)` local nodal values on a mesh cell. -/
def nodalMean {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ :=
  (∑ i : Fin (M + 1), v i) / ((M + 1 : ℕ) : ℝ)

theorem nodalMean_def {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalMean v = (∑ i : Fin (M + 1), v i) / ((M + 1 : ℕ) : ℝ) := rfl

/-- Standard deviation of `(M + 1)` local nodal values on a mesh cell. -/
def nodalStd {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin (M + 1), (v i - nodalMean v) ^ 2) / ((M + 1 : ℕ) : ℝ))

theorem nodalStd_def {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalStd v =
      Real.sqrt ((∑ i : Fin (M + 1), (v i - nodalMean v) ^ 2) / ((M + 1 : ℕ) : ℝ)) := rfl

/-- Minimum of `(M + 1)` local nodal values on a mesh cell. -/
def nodalMin {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty v

theorem nodalMin_def {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalMin v = Finset.univ.inf' Finset.univ_nonempty v := rfl

/-- Maximum of `(M + 1)` local nodal values on a mesh cell. -/
def nodalMax {M : ℕ} (v : Fin (M + 1) → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty v

theorem nodalMax_def {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalMax v = Finset.univ.sup' Finset.univ_nonempty v := rfl

/-- Four-component summary vector `![nodalMean v, nodalStd v, nodalMin v, nodalMax v]`. -/
def nodalStats4 {M : ℕ} (v : Fin (M + 1) → ℝ) : Fin 4 → ℝ :=
  ![nodalMean v, nodalStd v, nodalMin v, nodalMax v]

theorem nodalStats4_def {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalStats4 v = ![nodalMean v, nodalStd v, nodalMin v, nodalMax v] := rfl

@[simp, grind =] theorem nodalStats4_zero {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalStats4 v 0 = nodalMean v := rfl

@[simp, grind =] theorem nodalStats4_one {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalStats4 v 1 = nodalStd v := rfl

@[simp, grind =] theorem nodalStats4_two {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalStats4 v 2 = nodalMin v := rfl

@[simp, grind =] theorem nodalStats4_three {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalStats4 v 3 = nodalMax v := rfl

/-- Every nodal value `v i` is bounded below by `nodalMin v`. -/
theorem nodalMin_le {M : ℕ} (v : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : nodalMin v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

/-- Every nodal value `v i` is bounded above by `nodalMax v`. -/
theorem le_nodalMax {M : ℕ} (v : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : v i ≤ nodalMax v :=
  Finset.le_sup' v (Finset.mem_univ i)

/-- The nodal minimum never exceeds the nodal mean. -/
theorem nodalMin_le_nodalMean {M : ℕ} (v : Fin (M + 1) → ℝ) : nodalMin v ≤ nodalMean v := by
  rw [nodalMean_def, le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos M))]
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ nodalMin_le v i

/-- The nodal mean never exceeds the nodal maximum. -/
theorem nodalMean_le_nodalMax {M : ℕ} (v : Fin (M + 1) → ℝ) : nodalMean v ≤ nodalMax v := by
  rw [nodalMean_def, div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos M))]
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ le_nodalMax v i

/-- `nodalStd` is always nonnegative. -/
theorem nodalStd_nonneg {M : ℕ} (v : Fin (M + 1) → ℝ) : 0 ≤ nodalStd v := Real.sqrt_nonneg _

/-- `nodalStd v = 0` if and only if all nodal values of `v` are mutually equal. -/
theorem nodalStd_eq_zero_iff {M : ℕ} (v : Fin (M + 1) → ℝ) :
    nodalStd v = 0 ↔ ∀ i j : Fin (M + 1), v i = v j := by
  have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  constructor
  · intro hstd
    have hnonneg : 0 ≤ (∑ i : Fin (M + 1), (v i - nodalMean v) ^ 2) / ((M + 1 : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hM.le
    rw [nodalStd_def, Real.sqrt_eq_zero hnonneg, div_eq_zero_iff, or_iff_left hM.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hstd
    intro i j
    have hi : v i = nodalMean v := sub_eq_zero.mp (sq_eq_zero_iff.mp (hstd i (Finset.mem_univ i)))
    have hj : v j = nodalMean v := sub_eq_zero.mp (sq_eq_zero_iff.mp (hstd j (Finset.mem_univ j)))
    exact hi.trans hj.symm
  · intro hconst
    have hmean : nodalMean v = v 0 := by
      rw [nodalMean_def, show (∑ i : Fin (M + 1), v i) = ∑ _i : Fin (M + 1), v 0 from
        Finset.sum_congr rfl fun i _ ↦ hconst i 0, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hM.ne']
    rw [nodalStd_def]
    have hsq : ∀ i : Fin (M + 1), (v i - nodalMean v) ^ 2 = 0 := fun i ↦ by
      rw [hmean, hconst i 0, sub_self, sq, mul_zero]
    simp [hsq]

/-- Total dimension `4 + 4d + 4 + 4d + jumpStats + 1` of the local neural-viscosity feature vector
in spatial dimension `d` with `jumpStats` interface-jump summary components. -/
def neuralInputDim (d jumpStats : ℕ) : ℕ := 4 + 4 * d + 4 + 4 * d + jumpStats + 1

theorem neuralInputDim_def (d jumpStats : ℕ) :
    neuralInputDim d jumpStats = 4 + 4 * d + 4 + 4 * d + jumpStats + 1 := rfl

/-- In one spatial dimension (`d = 1`, `jumpStats = 2`), `neuralInputDim` equals `19`. -/
@[simp, grind =] theorem neuralInputDim_one_two : neuralInputDim 1 2 = 19 := rfl

/-- In two spatial dimensions (`d = 2`, `jumpStats = 4`), `neuralInputDim` equals `29`. -/
@[simp, grind =] theorem neuralInputDim_two_four : neuralInputDim 2 4 = 29 := rfl

/-- Global affine input scaling mapping `[vMin, vMax]` onto `[-1, 1]` when `vMin < vMax` and
returning `0` otherwise. -/
def globalLinearScale (vMin vMax v : ℝ) : ℝ :=
  if vMin < vMax then 2 * (v - vMin) / (vMax - vMin) - 1 else 0

theorem globalLinearScale_def (vMin vMax v : ℝ) :
    globalLinearScale vMin vMax v =
      if vMin < vMax then 2 * (v - vMin) / (vMax - vMin) - 1 else 0 := rfl

/-- Every `v ∈ [vMin, vMax]` is mapped into `[-1, 1]` by `globalLinearScale`. -/
theorem globalLinearScale_mem_Icc {vMin vMax v : ℝ} (hv : v ∈ Set.Icc vMin vMax) :
    globalLinearScale vMin vMax v ∈ Set.Icc (-1) 1 := by
  rw [globalLinearScale_def]; split_ifs with hlt
  · have hden : 0 < vMax - vMin := sub_pos.mpr hlt
    exact ⟨by linarith [div_nonneg (show 0 ≤ 2 * (v - vMin) by linarith [hv.1]) hden.le],
      by linarith [(div_le_iff₀ hden).mpr (show 2 * (v - vMin) ≤ 2 * (vMax - vMin) by
        linarith [hv.2])]⟩
  · exact ⟨by norm_num, by norm_num⟩

/-- For `vMin < vMax`, `globalLinearScale` maps `vMin` to `-1`. -/
theorem globalLinearScale_left {vMin vMax : ℝ} (h : vMin < vMax) :
    globalLinearScale vMin vMax vMin = -1 := by
  rw [globalLinearScale_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]; simp

/-- For `vMin < vMax`, `globalLinearScale` maps `vMax` to `1`. -/
theorem globalLinearScale_right {vMin vMax : ℝ} (h : vMin < vMax) :
    globalLinearScale vMin vMax vMax = 1 := by
  rw [globalLinearScale_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
    mul_div_cancel_right₀ 2 (sub_pos.mpr h).ne']; norm_num

/-- Parameter-free effective mesh scale `min maxJump h`. -/
def effectiveMeshScale (maxJump h : ℝ) : ℝ := min maxJump h

theorem effectiveMeshScale_def (maxJump h : ℝ) : effectiveMeshScale maxJump h = min maxJump h := rfl

/-- Nonnegativity of `effectiveMeshScale maxJump h` when `0 ≤ maxJump` and `0 ≤ h`. -/
theorem effectiveMeshScale_nonneg {maxJump h : ℝ} (hj : 0 ≤ maxJump) (hh : 0 ≤ h) :
    0 ≤ effectiveMeshScale maxJump h := le_min hj hh

/-- `effectiveMeshScale maxJump h` never exceeds `maxJump`. -/
theorem effectiveMeshScale_le_jump (maxJump h : ℝ) : effectiveMeshScale maxJump h ≤ maxJump :=
  min_le_left maxJump h

/-- `effectiveMeshScale maxJump h` never exceeds `h`. -/
theorem effectiveMeshScale_le_mesh (maxJump h : ℝ) : effectiveMeshScale maxJump h ≤ h :=
  min_le_right maxJump h

@[simp, grind =] theorem effectiveMeshScale_zero_jump {h : ℝ} (hh : 0 ≤ h) :
    effectiveMeshScale 0 h = 0 := min_eq_left hh

/-- Rescaled cell neural viscosity `nnOut * (localWaveSpeed * effectiveMeshScale maxJump h)`. -/
def neuralCellViscosity (nnOut localWaveSpeed maxJump h : ℝ) : ℝ :=
  nnOut * (localWaveSpeed * effectiveMeshScale maxJump h)

theorem neuralCellViscosity_def (nnOut localWaveSpeed maxJump h : ℝ) :
    neuralCellViscosity nnOut localWaveSpeed maxJump h =
      nnOut * (localWaveSpeed * effectiveMeshScale maxJump h) := rfl

/-- Exact quotient identity recovering `nnOut` from `neuralCellViscosity` when
`localWaveSpeed ≠ 0` and `effectiveMeshScale maxJump h ≠ 0`. -/
theorem neuralCellViscosity_div (nnOut : ℝ) {localWaveSpeed maxJump h : ℝ}
    (hΛ : localWaveSpeed ≠ 0) (hh : effectiveMeshScale maxJump h ≠ 0) :
    neuralCellViscosity nnOut localWaveSpeed maxJump h /
      (localWaveSpeed * effectiveMeshScale maxJump h) = nnOut := by
  rw [neuralCellViscosity_def, mul_div_cancel_right₀ nnOut (mul_ne_zero hΛ hh)]

/-- Nonnegativity of `neuralCellViscosity`. -/
theorem neuralCellViscosity_nonneg {nnOut localWaveSpeed maxJump h : ℝ}
    (hy : 0 ≤ nnOut) (hΛ : 0 ≤ localWaveSpeed) (hj : 0 ≤ maxJump) (hh : 0 ≤ h) :
    0 ≤ neuralCellViscosity nnOut localWaveSpeed maxJump h :=
  mul_nonneg hy (mul_nonneg hΛ (effectiveMeshScale_nonneg hj hh))

/-- Strict positivity of `neuralCellViscosity` when all four inputs are strictly positive. -/
theorem neuralCellViscosity_pos {nnOut localWaveSpeed maxJump h : ℝ}
    (hy : 0 < nnOut) (hΛ : 0 < localWaveSpeed) (hj : 0 < maxJump) (hh : 0 < h) :
    0 < neuralCellViscosity nnOut localWaveSpeed maxJump h :=
  mul_pos hy (mul_pos hΛ (lt_min hj hh))

/-- Exact vanishing of `neuralCellViscosity` when `maxJump = 0` and `0 ≤ h`. -/
@[simp, grind =] theorem neuralCellViscosity_zero_jump (nnOut localWaveSpeed : ℝ) {h : ℝ}
    (hh : 0 ≤ h) : neuralCellViscosity nnOut localWaveSpeed 0 h = 0 := by
  rw [neuralCellViscosity_def, effectiveMeshScale_zero_jump hh, mul_zero, mul_zero]

/-- Smooth-regime `O(h^{k+1})` viscosity bound: whenever `maxJump ≤ C₀ * h ^ (k + 1)`,
`neuralCellViscosity nnOut localWaveSpeed maxJump h` is nonnegative and bounded above by
`nnOut * localWaveSpeed * C₀ * h ^ (k + 1)`. -/
theorem neuralCellViscosity_smooth_bound {nnOut localWaveSpeed maxJump h C₀ : ℝ} {k : ℕ}
    (hy : 0 ≤ nnOut) (hΛ : 0 ≤ localWaveSpeed) (hj : 0 ≤ maxJump) (hh : 0 ≤ h)
    (hsmooth : maxJump ≤ C₀ * h ^ (k + 1)) :
    0 ≤ neuralCellViscosity nnOut localWaveSpeed maxJump h ∧
      neuralCellViscosity nnOut localWaveSpeed maxJump h ≤
        nnOut * localWaveSpeed * C₀ * h ^ (k + 1) := by
  refine ⟨neuralCellViscosity_nonneg hy hΛ hj hh, ?_⟩
  have hscale := (effectiveMeshScale_le_jump maxJump h).trans hsmooth
  rw [neuralCellViscosity_def, ← mul_assoc, mul_assoc (nnOut * localWaveSpeed) C₀]
  exact mul_le_mul_of_nonneg_left hscale (mul_nonneg hy hΛ)

/-- Shock-regime `O(h)` viscosity scaling: when `0 < h` and `h ≤ maxJump`,
`effectiveMeshScale maxJump h = h` and `neuralCellViscosity = nnOut * localWaveSpeed * h`. -/
theorem neuralCellViscosity_shock_regime (nnOut localWaveSpeed : ℝ) {maxJump h : ℝ}
    (hh : 0 < h) (hshock : h ≤ maxJump) :
    0 < effectiveMeshScale maxJump h ∧
      effectiveMeshScale maxJump h = h ∧
      neuralCellViscosity nnOut localWaveSpeed maxJump h = nnOut * localWaveSpeed * h := by
  have heff : effectiveMeshScale maxJump h = h := min_eq_right hshock
  exact ⟨heff.symm ▸ hh, heff, by rw [neuralCellViscosity_def, heff, mul_assoc]⟩

/-- End-to-end online 1D neural-viscosity pipeline: evaluating `evalSoftplusFNN σ Φ wOut bOut`
independently on each of `N ≥ 1` cells, rescaling by
`localWaveSpeed K * effectiveMeshScale (maxJump K) h`, averaging onto mesh vertices via
`vertexVisc1D`, and interpolating via `piecewiseLinear1D` produces a globally continuous,
nonnegative viscosity field bounded above by the maximum cell viscosity. -/
theorem onlineNeuralViscosity1D_continuous_and_bounded {N : ℕ} (hN : 1 ≤ N)
    (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANN) (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ)
    (feat : Fin N → Fin Φ.inDim → ℝ) (localWaveSpeed maxJump : Fin N → ℝ) {h : ℝ}
    (hΛ : ∀ K, 0 ≤ localWaveSpeed K) (hj : ∀ K, 0 ≤ maxJump K) (hh : 0 ≤ h) :
    let μCell : Fin N → ℝ := fun K ↦
      neuralCellViscosity (evalSoftplusFNN σ Φ wOut bOut (feat K))
        (localWaveSpeed K) (maxJump K) h
    let μSmooth : ℝ → ℝ := piecewiseLinear1D N (vertexVisc1D μCell)
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    Continuous μSmooth ∧
      (∀ x : ℝ, 0 ≤ μSmooth x) ∧
      ∀ x : ℝ, μSmooth x ≤ Finset.univ.sup' hne μCell := by
  intro μCell μSmooth hne
  have hμCell : ∀ K : Fin N, 0 ≤ μCell K := fun K ↦
    neuralCellViscosity_nonneg (evalSoftplusFNN_pos σ Φ wOut bOut (feat K)).le (hΛ K) (hj K) hh
  have hvert_nonneg : ∀ i : Fin (N + 1), 0 ≤ vertexVisc1D μCell i := fun i ↦
    vertexPatchAvg_nonneg (vertexPatch1D i) fun K _ ↦ hμCell K
  have hvert_le : ∀ i : Fin (N + 1), vertexVisc1D μCell i ≤ Finset.univ.sup' hne μCell := fun i ↦
    let hpatch := vertexPatch1D_nonempty hN i
    (vertexPatchAvg_le_sup' hpatch μCell).trans
      (Finset.sup'_le hpatch μCell fun K _ ↦ Finset.le_sup' μCell (Finset.mem_univ K))
  exact ⟨continuous_piecewiseLinear1D N (vertexVisc1D μCell),
    piecewiseLinear1D_nonneg N hvert_nonneg, fun x ↦
      (piecewiseLinear1D_le_sup' N (vertexVisc1D μCell) x).trans
        (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hvert_le i)⟩

end NeuralViscosityOperator

end Papers.arxiv_2402_16517
