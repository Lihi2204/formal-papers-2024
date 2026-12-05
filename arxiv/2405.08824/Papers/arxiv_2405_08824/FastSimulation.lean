module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schuett, "Application of
   Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of
   BESSY II", arXiv:2405.08824 (v1), https://arxiv.org/abs/2405.08824v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import Papers.arxiv_2405_08824.MarkovDecisionProcess
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Stochastic Simulation Parameters, Grid Interpolation, Kicker Survival, and Early Stopping

This module formalizes the fast approximated BESSY II injection simulation and MDP modifications in
Chapter 5 (`Calculations`, Section 5.1) of `arXiv:2405.08824v1`, including the BESSY II noise and
initial-beam standard deviations, 4-corner inverse-normalized-distance Euclidean grid interpolation
on non-degenerate phase cells, the quartic-exponential kicker survival rate, passive post-kick
policy invariance and the early-stopped MDP equivalence, and quartic deadzone action adaptation
with shaped running rewards. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_08824.firstRoundStd`, `Papers.arxiv_2405_08824.xRoundStd`,
  `Papers.arxiv_2405_08824.pxRoundStd`, `Papers.arxiv_2405_08824.kickerNoiseStd`,
  `Papers.arxiv_2405_08824.initialBeamStdX`, `Papers.arxiv_2405_08824.initialBeamStdPx`.
* `Papers.arxiv_2405_08824.cellCorners`, `Papers.arxiv_2405_08824.cornerDistances`,
  `Papers.arxiv_2405_08824.normalizedDistances`,
  `Papers.arxiv_2405_08824.oneSubNormalizedDistances`,
  `Papers.arxiv_2405_08824.cornerWeights`, `Papers.arxiv_2405_08824.gridInterpolateStep`.
* `Papers.arxiv_2405_08824.interpolatedOptimalKick`,
  `Papers.arxiv_2405_08824.kickerSurvivalCountApprox`,
  `Papers.arxiv_2405_08824.kickerSurvivalProbApprox`,
  `Papers.arxiv_2405_08824.multiElectronExpectedSurvival`.
* `Papers.arxiv_2405_08824.FiniteHorizonMDP.IsPostKickPassiveSet`,
  `Papers.arxiv_2405_08824.policyValue_eq_of_mem_passiveSet`,
  `Papers.arxiv_2405_08824.policyValue_kick_shortcut`,
  `Papers.arxiv_2405_08824.policyValueReal_kick_shortcut`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.earlyStopped`,
  `Papers.arxiv_2405_08824.policyValueReal_earlyStopped`.
* `Papers.arxiv_2405_08824.quarticActionMap`, `Papers.arxiv_2405_08824.deadzoneAction`,
  `Papers.arxiv_2405_08824.shapedRunningReward`.

## Source correspondence

* Sections 5.1.1–5.1.4 (`main.tex` lines 2000–2139) of `arXiv:2405.08824v1`.

## Formalization Notes

* Section 5.1.1 (`main.tex` line 2044) defines `initialBeamStdX = 0.00112` and
  `initialBeamStdPx = 6.29e-5` as standard deviations `σ_x, σ_{px}`, whereas Sections 4.2.2–4.2.3
  (`main.tex` lines 1880–1887, 1948–1952) place those un-squared values on the diagonal of `Σ`
  (reconciled via `bessyInitialCovFromStd` and `bessyInitialCov_ne_sq_std_counterexample` in
  `InjectionModels.lean`).
-/

public section

namespace Papers.arxiv_2405_08824

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. BESSY II Stochastic Simulation Noise Parameters -/

/-- First-round electron position and angle noise standard deviation `6.5 × 10⁻⁵`. -/
def firstRoundStd : ℝ := 6.5e-5
theorem firstRoundStd_def : firstRoundStd = 6.5e-5 := by rfl

/-- Subsequent-round horizontal position noise standard deviation `6.5 × 10⁻⁶ m`. -/
def xRoundStd : ℝ := 6.5e-6
theorem xRoundStd_def : xRoundStd = 6.5e-6 := by rfl

/-- Subsequent-round horizontal flight-angle noise standard deviation `5.2 × 10⁻⁶ rad`. -/
def pxRoundStd : ℝ := 5.2e-6
theorem pxRoundStd_def : pxRoundStd = 5.2e-6 := by rfl

/-- Non-linear kicker relative strength noise standard deviation `0.0125`. -/
def kickerNoiseStd : ℝ := 0.0125
theorem kickerNoiseStd_def : kickerNoiseStd = 0.0125 := by rfl

/-- Newly injected 1000-electron bunch horizontal position standard deviation `σ_x = 0.00112 m`. -/
def initialBeamStdX : ℝ := 0.00112
theorem initialBeamStdX_def : initialBeamStdX = 0.00112 := by rfl

/-- Newly injected 1000-electron bunch flight-angle standard deviation `σ_px = 6.29 × 10⁻⁵ rad`. -/
def initialBeamStdPx : ℝ := 6.29e-5
theorem initialBeamStdPx_def : initialBeamStdPx = 6.29e-5 := by rfl

/-- Strict positivity of all six simulation noise and initial-beam standard deviations. -/
theorem simulationNoiseStd_pos :
    0 < firstRoundStd ∧ 0 < xRoundStd ∧ 0 < pxRoundStd ∧
      0 < kickerNoiseStd ∧ 0 < initialBeamStdX ∧ 0 < initialBeamStdPx := by
  rw [firstRoundStd_def, xRoundStd_def, pxRoundStd_def, kickerNoiseStd_def,
    initialBeamStdX_def, initialBeamStdPx_def]
  norm_num

/-- Subsequent-round position noise is strictly smaller than first-round injection noise. -/
theorem xRoundStd_lt_firstRoundStd : xRoundStd < firstRoundStd := by
  rw [xRoundStd_def, firstRoundStd_def]; norm_num

/-- Subsequent-round angle noise is strictly smaller than first-round injection noise. -/
theorem pxRoundStd_lt_firstRoundStd : pxRoundStd < firstRoundStd := by
  rw [pxRoundStd_def, firstRoundStd_def]; norm_num

/-! ### 2. Four-Corner Inverse-Normalized-Distance Grid Interpolation -/

/-- The four ordered border corners `((x_lo, px_lo), (x_lo, px_hi), (x_hi, px_lo), (x_hi, px_hi))`
of a rectangular phase-space grid cell `[x_lo, x_hi] × [px_lo, px_hi]` in `ℝ²`. -/
noncomputable def cellCorners (x_lo x_hi px_lo px_hi : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![x_lo, px_lo]
  | 1 => WithLp.toLp 2 ![x_lo, px_hi]
  | 2 => WithLp.toLp 2 ![x_hi, px_lo]
  | 3 => WithLp.toLp 2 ![x_hi, px_hi]

theorem cellCorners_def (x_lo x_hi px_lo px_hi : ℝ) :
    cellCorners x_lo x_hi px_lo px_hi = fun
      | 0 => WithLp.toLp 2 ![x_lo, px_lo]
      | 1 => WithLp.toLp 2 ![x_lo, px_hi]
      | 2 => WithLp.toLp 2 ![x_hi, px_lo]
      | 3 => WithLp.toLp 2 ![x_hi, px_hi] := by rfl

@[simp] theorem cellCorners_zero (x_lo x_hi px_lo px_hi : ℝ) :
    cellCorners x_lo x_hi px_lo px_hi 0 = WithLp.toLp 2 ![x_lo, px_lo] := by rfl
@[simp] theorem cellCorners_one (x_lo x_hi px_lo px_hi : ℝ) :
    cellCorners x_lo x_hi px_lo px_hi 1 = WithLp.toLp 2 ![x_lo, px_hi] := by rfl
@[simp] theorem cellCorners_two (x_lo x_hi px_lo px_hi : ℝ) :
    cellCorners x_lo x_hi px_lo px_hi 2 = WithLp.toLp 2 ![x_hi, px_lo] := by rfl
@[simp] theorem cellCorners_three (x_lo x_hi px_lo px_hi : ℝ) :
    cellCorners x_lo x_hi px_lo px_hi 3 = WithLp.toLp 2 ![x_hi, px_hi] := by rfl

/-- On a non-degenerate grid cell (`x_lo < x_hi` and `px_lo < px_hi`), the four border corners are
pairwise distinct. -/
theorem cellCorners_injective {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) : Function.Injective (cellCorners x_lo x_hi px_lo px_hi) := by
  intro i j hij
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;> simp_all [hx.ne, hx.ne', hpx.ne, hpx.ne']

/-- Euclidean distance vector `d ∈ ℝ⁴` from `q ∈ ℝ²` to each of the four ordered cell corners. -/
noncomputable def cornerDistances (x_lo x_hi px_lo px_hi : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k ↦ ‖q - cellCorners x_lo x_hi px_lo px_hi k‖

theorem cornerDistances_def (x_lo x_hi px_lo px_hi : ℝ) :
    cornerDistances x_lo x_hi px_lo px_hi =
      fun q ↦ WithLp.toLp 2 fun k ↦ ‖q - cellCorners x_lo x_hi px_lo px_hi k‖ := by rfl

@[simp] theorem cornerDistances_apply (x_lo x_hi px_lo px_hi : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    cornerDistances x_lo x_hi px_lo px_hi q k =
      ‖q - cellCorners x_lo x_hi px_lo px_hi k‖ := by rfl

/-- Continuity of the corner-distance vector `q ↦ d(q)` on `ℝ²`. -/
theorem continuous_cornerDistances (x_lo x_hi px_lo px_hi : ℝ) :
    Continuous (cornerDistances x_lo x_hi px_lo px_hi) := by
  rw [cornerDistances_def]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ (continuous_id.sub continuous_const).norm)

/-- On any non-degenerate grid cell, `‖cornerDistances ... q‖ > 0` for every `q ∈ ℝ²`. -/
theorem cornerDistances_norm_pos {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖cornerDistances x_lo x_hi px_lo px_hi q‖ := by
  let b₀ := cellCorners x_lo x_hi px_lo px_hi 0
  let b₃ := cellCorners x_lo x_hi px_lo px_hi 3
  have hdiag_sq : 0 < (x_lo - x_hi) ^ 2 + (px_lo - px_hi) ^ 2 :=
    add_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hpx.ne))
  have hb_pos : 0 < ‖b₀ - b₃‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_pos.mpr (by simpa [b₀, b₃, Real.norm_eq_abs, sq_abs] using hdiag_sq)
  have htri : ‖b₀ - b₃‖ ≤ ‖q - b₀‖ + ‖q - b₃‖ := by
    calc
      ‖b₀ - b₃‖ = ‖(b₀ - q) + (q - b₃)‖ := by abel_nf
      _ ≤ ‖b₀ - q‖ + ‖q - b₃‖ := norm_add_le _ _
      _ = ‖q - b₀‖ + ‖q - b₃‖ := by rw [norm_sub_rev]
  by_contra hle
  have hzero : cornerDistances x_lo x_hi px_lo px_hi q = 0 :=
    norm_le_zero_iff.mp (not_lt.mp hle)
  have hd0 : ‖q - b₀‖ = 0 :=
    by simpa [b₀] using congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hzero
  have hd3 : ‖q - b₃‖ = 0 :=
    by simpa [b₃] using congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hzero
  linarith

/-- Normalized distance vector `d_n = d / ‖d‖₂ ∈ ℝ⁴`. -/
noncomputable def normalizedDistances (x_lo x_hi px_lo px_hi : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (‖cornerDistances x_lo x_hi px_lo px_hi q‖)⁻¹ • cornerDistances x_lo x_hi px_lo px_hi q

theorem normalizedDistances_def (x_lo x_hi px_lo px_hi : ℝ) :
    normalizedDistances x_lo x_hi px_lo px_hi = fun q ↦
      (‖cornerDistances x_lo x_hi px_lo px_hi q‖)⁻¹ •
        cornerDistances x_lo x_hi px_lo px_hi q := by rfl

@[simp] theorem normalizedDistances_apply (x_lo x_hi px_lo px_hi : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    normalizedDistances x_lo x_hi px_lo px_hi q k =
      (‖cornerDistances x_lo x_hi px_lo px_hi q‖)⁻¹ *
        cornerDistances x_lo x_hi px_lo px_hi q k := by rfl

/-- For a non-degenerate cell, `d_n(q)` has unit Euclidean norm for every `q ∈ ℝ²`. -/
theorem norm_normalizedDistances {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖normalizedDistances x_lo x_hi px_lo px_hi q‖ = 1 := by
  have hpos := cornerDistances_norm_pos hx hpx q
  rw [normalizedDistances_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Every entry `d_{n,k}(q)` of the normalized distance vector lies in `[0, 1]`. -/
theorem normalizedDistances_mem_Icc {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    normalizedDistances x_lo x_hi px_lo px_hi q k ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos := cornerDistances_norm_pos hx hpx q
  refine ⟨by
    rw [normalizedDistances_apply, cornerDistances_apply]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _), ?_⟩
  exact (le_abs_self _).trans ((PiLp.norm_apply_le _ k).trans
    (norm_normalizedDistances hx hpx q).le)

/-- Unnormalized inverse-distance vector `1 - d_n ∈ ℝ⁴` with entries `1 - d_{n,k}`. -/
noncomputable def oneSubNormalizedDistances (x_lo x_hi px_lo px_hi : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k ↦ 1 - normalizedDistances x_lo x_hi px_lo px_hi q k

theorem oneSubNormalizedDistances_def (x_lo x_hi px_lo px_hi : ℝ) :
    oneSubNormalizedDistances x_lo x_hi px_lo px_hi = fun q ↦
      WithLp.toLp 2 fun k ↦ 1 - normalizedDistances x_lo x_hi px_lo px_hi q k := by rfl

@[simp] theorem oneSubNormalizedDistances_apply (x_lo x_hi px_lo px_hi : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    oneSubNormalizedDistances x_lo x_hi px_lo px_hi q k =
      1 - normalizedDistances x_lo x_hi px_lo px_hi q k := by rfl

/-- On any non-degenerate cell, `‖1 - d_n(q)‖₂ > 0` for every `q ∈ ℝ²`. -/
theorem oneSubNormalizedDistances_norm_pos {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖oneSubNormalizedDistances x_lo x_hi px_lo px_hi q‖ := by
  by_contra hle
  have hzero : oneSubNormalizedDistances x_lo x_hi px_lo px_hi q = 0 :=
    norm_le_zero_iff.mp (not_lt.mp hle)
  have hdn_one : ∀ k : Fin 4, normalizedDistances x_lo x_hi px_lo px_hi q k = 1 := fun k ↦ by
    have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v k) hzero
    simp only [oneSubNormalizedDistances_apply, PiLp.zero_apply] at hk; linarith
  have hnorm1 := norm_normalizedDistances hx hpx q
  rw [EuclideanSpace.norm_eq, show (∑ k : Fin 4,
    ‖normalizedDistances x_lo x_hi px_lo px_hi q k‖ ^ 2) = 4 by simp_rw [hdn_one]; norm_num,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hnorm1
  linarith

/-- Normalized inverse-distance weight vector `d_r = (1 - d_n) / ‖1 - d_n‖₂ ∈ ℝ⁴`. -/
noncomputable def cornerWeights (x_lo x_hi px_lo px_hi : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (‖oneSubNormalizedDistances x_lo x_hi px_lo px_hi q‖)⁻¹ •
    oneSubNormalizedDistances x_lo x_hi px_lo px_hi q

theorem cornerWeights_def (x_lo x_hi px_lo px_hi : ℝ) :
    cornerWeights x_lo x_hi px_lo px_hi = fun q ↦
      (‖oneSubNormalizedDistances x_lo x_hi px_lo px_hi q‖)⁻¹ •
        oneSubNormalizedDistances x_lo x_hi px_lo px_hi q := by rfl

@[simp] theorem cornerWeights_apply (x_lo x_hi px_lo px_hi : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    cornerWeights x_lo x_hi px_lo px_hi q k =
      (‖oneSubNormalizedDistances x_lo x_hi px_lo px_hi q‖)⁻¹ *
        oneSubNormalizedDistances x_lo x_hi px_lo px_hi q k := by rfl

/-- For a non-degenerate cell, the weight vector `d_r(q)` has unit Euclidean norm. -/
theorem norm_cornerWeights {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi) (hpx : px_lo < px_hi)
    (q : EuclideanSpace ℝ (Fin 2)) : ‖cornerWeights x_lo x_hi px_lo px_hi q‖ = 1 := by
  have hpos := oneSubNormalizedDistances_norm_pos hx hpx q
  rw [cornerWeights_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Every entry `d_{r,k}(q)` of the weight vector is nonnegative on a non-degenerate cell. -/
theorem cornerWeights_nonneg {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    0 ≤ cornerWeights x_lo x_hi px_lo px_hi q k := by
  rw [cornerWeights_apply, oneSubNormalizedDistances_apply]
  exact mul_nonneg (inv_nonneg.mpr (oneSubNormalizedDistances_norm_pos hx hpx q).le)
    (sub_nonneg.mpr (normalizedDistances_mem_Icc hx hpx q k).2)

/-- Distance-reversal monotonicity: corner `a` is at least as close to `q` as corner `b` iff
corner `a` receives weight at least as large as corner `b`. -/
theorem cornerDistances_le_iff_cornerWeights_ge {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (q : EuclideanSpace ℝ (Fin 2)) (a b : Fin 4) :
    cornerDistances x_lo x_hi px_lo px_hi q a ≤ cornerDistances x_lo x_hi px_lo px_hi q b ↔
      cornerWeights x_lo x_hi px_lo px_hi q b ≤ cornerWeights x_lo x_hi px_lo px_hi q a := by
  have hd := inv_pos.mpr (cornerDistances_norm_pos hx hpx q)
  have hu := inv_pos.mpr (oneSubNormalizedDistances_norm_pos hx hpx q)
  simp only [cornerWeights_apply, oneSubNormalizedDistances_apply, normalizedDistances_apply]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left h hd.le) 1) hu.le,
    fun h ↦ le_of_mul_le_mul_left (by linarith [le_of_mul_le_mul_left h hu]) hd⟩

/-- Global continuity of the weight map `q ↦ d_r(q)` on all of `ℝ²` for a non-degenerate cell. -/
theorem continuous_cornerWeights {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) : Continuous (cornerWeights x_lo x_hi px_lo px_hi) := by
  have hcd := continuous_cornerDistances x_lo x_hi px_lo px_hi
  have hnd : Continuous (normalizedDistances x_lo x_hi px_lo px_hi) := by
    rw [normalizedDistances_def]
    exact (hcd.norm.inv₀ fun q ↦ (cornerDistances_norm_pos hx hpx q).ne').smul hcd
  have hos : Continuous (oneSubNormalizedDistances x_lo x_hi px_lo px_hi) := by
    rw [oneSubNormalizedDistances_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k ↦ continuous_const.sub ((PiLp.continuous_apply 2 _ k).comp hnd))
  rw [cornerWeights_def]
  exact (hos.norm.inv₀ fun q ↦ (oneSubNormalizedDistances_norm_pos hx hpx q).ne').smul hos

private lemma continuous_weightedSum {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (vals : Fin 4 → ℝ) :
    Continuous (fun q ↦ ∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k * vals k) := by
  have hcw := continuous_cornerWeights hx hpx
  simp_rw [Fin.sum_univ_four]
  have ht : ∀ k : Fin 4, Continuous (fun q ↦ cornerWeights x_lo x_hi px_lo px_hi q k * vals k) :=
    fun k ↦ ((PiLp.continuous_apply 2 _ k).comp hcw).mul continuous_const
  exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)

/-- Interpolated one-round drift-kick transition `(x', px') = (d_rᵀ x̃, d_rᵀ p̃ˣ)`. -/
noncomputable def gridInterpolateStep (x_lo x_hi px_lo px_hi : ℝ) (xVals pxVals : Fin 4 → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k * xVals k,
   ∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k * pxVals k)

theorem gridInterpolateStep_def (x_lo x_hi px_lo px_hi : ℝ) (xVals pxVals : Fin 4 → ℝ) :
    gridInterpolateStep x_lo x_hi px_lo px_hi xVals pxVals = fun q ↦
      (∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k * xVals k,
       ∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k * pxVals k) := by rfl

@[simp] theorem gridInterpolateStep_apply (x_lo x_hi px_lo px_hi : ℝ) (xVals pxVals : Fin 4 → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    gridInterpolateStep x_lo x_hi px_lo px_hi xVals pxVals q =
      (∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k * xVals k,
       ∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k * pxVals k) := by rfl

/-- Continuity of the grid-interpolated transition map `q ↦ (x'(q), px'(q))` on `ℝ²`. -/
theorem continuous_gridInterpolateStep {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (xVals pxVals : Fin 4 → ℝ) :
    Continuous (gridInterpolateStep x_lo x_hi px_lo px_hi xVals pxVals) := by
  rw [gridInterpolateStep_def]
  exact (continuous_weightedSum hx hpx xVals).prodMk (continuous_weightedSum hx hpx pxVals)

/-! ### 3. Quartic-Exponential Non-Linear Kicker Survival Approximation -/

/-- Grid-interpolated optimal kicker strength `α*(q)`, assigning `-1` to non-surviving border
corners so the weighted combination remains well-defined on mixed cells. -/
noncomputable def interpolatedOptimalKick (x_lo x_hi px_lo px_hi : ℝ)
    (cornerSurvived : Fin 4 → Bool) (cornerOptKick : Fin 4 → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k *
    (if cornerSurvived k then cornerOptKick k else -1)

theorem interpolatedOptimalKick_def (x_lo x_hi px_lo px_hi : ℝ)
    (cornerSurvived : Fin 4 → Bool) (cornerOptKick : Fin 4 → ℝ) :
    interpolatedOptimalKick x_lo x_hi px_lo px_hi cornerSurvived cornerOptKick = fun q ↦
      ∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k *
        (if cornerSurvived k then cornerOptKick k else -1) := by rfl

@[simp] theorem interpolatedOptimalKick_apply (x_lo x_hi px_lo px_hi : ℝ)
    (cornerSurvived : Fin 4 → Bool) (cornerOptKick : Fin 4 → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    interpolatedOptimalKick x_lo x_hi px_lo px_hi cornerSurvived cornerOptKick q =
      ∑ k : Fin 4, cornerWeights x_lo x_hi px_lo px_hi q k *
        (if cornerSurvived k then cornerOptKick k else -1) := by rfl

/-- Continuity of `interpolatedOptimalKick` on `ℝ²` for a non-degenerate cell. -/
theorem continuous_interpolatedOptimalKick {x_lo x_hi px_lo px_hi : ℝ} (hx : x_lo < x_hi)
    (hpx : px_lo < px_hi) (cornerSurvived : Fin 4 → Bool) (cornerOptKick : Fin 4 → ℝ) :
    Continuous (interpolatedOptimalKick x_lo x_hi px_lo px_hi cornerSurvived cornerOptKick) := by
  rw [interpolatedOptimalKick_def]
  exact continuous_weightedSum hx hpx _

/-- Fitted expected electron survival count out of 1000: `985 · exp(-(14.5 · (α - α*))⁴)`. -/
noncomputable def kickerSurvivalCountApprox (αStar α : ℝ) : ℝ :=
  985 * Real.exp (-((14.5 : ℝ) * (α - αStar)) ^ 4)

theorem kickerSurvivalCountApprox_def :
    kickerSurvivalCountApprox =
      fun αStar α ↦ 985 * Real.exp (-((14.5 : ℝ) * (α - αStar)) ^ 4) := by rfl

@[simp] theorem kickerSurvivalCountApprox_apply (αStar α : ℝ) :
    kickerSurvivalCountApprox αStar α =
      985 * Real.exp (-((14.5 : ℝ) * (α - αStar)) ^ 4) := by rfl

/-- Approximate single-electron injection survival probability (`0` if no cell corner survived). -/
noncomputable def kickerSurvivalProbApprox (anyCornerSurvived : Bool) (αStar α : ℝ) : ℝ :=
  if anyCornerSurvived then kickerSurvivalCountApprox αStar α / 1000 else 0

theorem kickerSurvivalProbApprox_def :
    kickerSurvivalProbApprox = fun anyCornerSurvived αStar α ↦
      if anyCornerSurvived then kickerSurvivalCountApprox αStar α / 1000 else 0 := by rfl

@[simp] theorem kickerSurvivalProbApprox_apply (anyCornerSurvived : Bool) (αStar α : ℝ) :
    kickerSurvivalProbApprox anyCornerSurvived αStar α =
      if anyCornerSurvived then kickerSurvivalCountApprox αStar α / 1000 else 0 := by rfl

/-- Expected number of surviving electrons out of a 1000-electron bunch. -/
noncomputable def multiElectronExpectedSurvival (anyCornerSurvived : Fin 1000 → Bool)
    (αStar : Fin 1000 → ℝ) (α : ℝ) : ℝ :=
  ∑ l : Fin 1000, kickerSurvivalProbApprox (anyCornerSurvived l) (αStar l) α

theorem multiElectronExpectedSurvival_def :
    multiElectronExpectedSurvival = fun anyCornerSurvived αStar α ↦
      ∑ l : Fin 1000, kickerSurvivalProbApprox (anyCornerSurvived l) (αStar l) α := by rfl

@[simp] theorem multiElectronExpectedSurvival_apply (anyCornerSurvived : Fin 1000 → Bool)
    (αStar : Fin 1000 → ℝ) (α : ℝ) :
    multiElectronExpectedSurvival anyCornerSurvived αStar α =
      ∑ l : Fin 1000, kickerSurvivalProbApprox (anyCornerSurvived l) (αStar l) α := by rfl

/-- Strict positivity `0 < kickerSurvivalCountApprox αStar α` for all `αStar, α ∈ ℝ`. -/
theorem kickerSurvivalCountApprox_pos (αStar α : ℝ) : 0 < kickerSurvivalCountApprox αStar α := by
  rw [kickerSurvivalCountApprox_apply]; exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Global upper bound `kickerSurvivalCountApprox αStar α ≤ 985`. -/
theorem kickerSurvivalCountApprox_le (αStar α : ℝ) : kickerSurvivalCountApprox αStar α ≤ 985 := by
  rw [kickerSurvivalCountApprox_apply]
  have hexp : Real.exp (-((14.5 : ℝ) * (α - αStar)) ^ 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Even.pow_nonneg (by decide) _))
  linarith

/-- Unique global maximum characterization: `kickerSurvivalCountApprox αStar α = 985 ↔ α = αStar`.
-/
theorem kickerSurvivalCountApprox_eq_max_iff (αStar α : ℝ) :
    kickerSurvivalCountApprox αStar α = 985 ↔ α = αStar := by
  rw [kickerSurvivalCountApprox_apply]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hpow : -((14.5 : ℝ) * (α - αStar)) ^ 4 = 0 :=
    (Real.exp_eq_one_iff _).mp (by linarith)
  rcases mul_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp (neg_eq_zero.mp hpow)) with h14 | hsub
  · norm_num at h14
  · exact sub_eq_zero.mp hsub

/-- Symmetry of the survival-count curve around the optimal kicker strength `αStar`. -/
theorem kickerSurvivalCountApprox_symm (αStar δ : ℝ) :
    kickerSurvivalCountApprox αStar (αStar + δ) =
      kickerSurvivalCountApprox αStar (αStar - δ) := by
  rw [kickerSurvivalCountApprox_apply, kickerSurvivalCountApprox_apply]; congr 2; ring

/-- Strict decrease of `kickerSurvivalCountApprox` in the deviation `|α - αStar|`. -/
theorem kickerSurvivalCountApprox_lt_iff_abs_lt (αStar α₁ α₂ : ℝ) :
    kickerSurvivalCountApprox αStar α₂ < kickerSurvivalCountApprox αStar α₁ ↔
      |α₁ - αStar| < |α₂ - αStar| := by
  rw [kickerSurvivalCountApprox_apply, kickerSurvivalCountApprox_apply]
  have hpow4 : ∀ t : ℝ, ((14.5 : ℝ) * t) ^ 4 = ((14.5 : ℝ) * |t|) ^ 4 := fun t ↦ by
    calc ((14.5 : ℝ) * t) ^ 4 = 14.5 ^ 4 * (t ^ 2) ^ 2 := by ring
      _ = 14.5 ^ 4 * (|t| ^ 2) ^ 2 := by rw [sq_abs]
      _ = ((14.5 : ℝ) * |t|) ^ 4 := by ring
  have hpow_iff : ((14.5 : ℝ) * |α₁ - αStar|) ^ 4 < ((14.5 : ℝ) * |α₂ - αStar|) ^ 4 ↔
      |α₁ - αStar| < |α₂ - αStar| := by
    rw [pow_lt_pow_iff_left₀ (mul_nonneg (by norm_num) (abs_nonneg _))
      (mul_nonneg (by norm_num) (abs_nonneg _)) (by decide)]
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (by norm_num),
      fun h ↦ mul_lt_mul_of_pos_left h (by norm_num)⟩
  constructor <;> intro h
  · have hexp : Real.exp (-((14.5 : ℝ) * (α₂ - αStar)) ^ 4) <
        Real.exp (-((14.5 : ℝ) * (α₁ - αStar)) ^ 4) := by linarith
    have hneg := Real.exp_lt_exp.mp hexp
    rw [neg_lt_neg_iff, hpow4 (α₁ - αStar), hpow4 (α₂ - αStar)] at hneg
    exact hpow_iff.mp hneg
  · have hlt4 := hpow_iff.mpr h
    rw [← hpow4 (α₁ - αStar), ← hpow4 (α₂ - αStar), ← neg_lt_neg_iff, ← Real.exp_lt_exp] at hlt4
    linarith

/-- The single-electron survival probability lies in `[0, 985 / 1000]`. -/
theorem kickerSurvivalProbApprox_mem_Icc (anyCornerSurvived : Bool) (αStar α : ℝ) :
    kickerSurvivalProbApprox anyCornerSurvived αStar α ∈ Set.Icc (0 : ℝ) (985 / 1000) := by
  have hpos := kickerSurvivalCountApprox_pos αStar α
  have hle := kickerSurvivalCountApprox_le αStar α
  rw [kickerSurvivalProbApprox_apply]
  cases anyCornerSurvived
  · simp; norm_num
  · exact ⟨div_nonneg hpos.le (by norm_num), div_le_div_of_nonneg_right hle (by norm_num)⟩

/-- Strict inefficiency bound: the single-electron survival probability is strictly `< 1`. -/
theorem kickerSurvivalProbApprox_lt_one (anyCornerSurvived : Bool) (αStar α : ℝ) :
    kickerSurvivalProbApprox anyCornerSurvived αStar α < 1 :=
  (kickerSurvivalProbApprox_mem_Icc anyCornerSurvived αStar α).2.trans_lt (by norm_num)

/-- The 1000-electron expected survival sum lies in `[0, 985]`. -/
theorem multiElectronExpectedSurvival_mem_Icc (anyCornerSurvived : Fin 1000 → Bool)
    (αStar : Fin 1000 → ℝ) (α : ℝ) :
    multiElectronExpectedSurvival anyCornerSurvived αStar α ∈ Set.Icc (0 : ℝ) 985 := by
  have hbd := fun l ↦ kickerSurvivalProbApprox_mem_Icc (anyCornerSurvived l) (αStar l) α
  rw [multiElectronExpectedSurvival_apply, Set.mem_Icc]
  refine ⟨Finset.sum_nonneg fun l _ ↦ (hbd l).1, (Finset.sum_le_sum fun l _ ↦ (hbd l).2).trans ?_⟩
  rw [Finset.sum_const, Finset.card_fin]; norm_num

/-! ### 4. Post-Kick Policy Invariance and Early-Stopping MDP Equivalence -/

section EarlyStopping

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- A measurable subset `S ⊆ E` is a passive post-kick region of `M` if `M.β = 1` and, on `S`,
stage rewards vanish, transitions are action-independent, and `S` is absorbing almost surely. -/
def FiniteHorizonMDP.IsPostKickPassiveSet (M : FiniteHorizonMDP E A) (S : Set E) : Prop :=
  MeasurableSet S ∧ M.β = 1 ∧ (∀ x ∈ S, ∀ a : A, M.r (x, a) = 0) ∧
    (∀ x ∈ S, ∀ a₁ a₂ : A, M.p (x, a₁) = M.p (x, a₂)) ∧
    (∀ x ∈ S, ∀ a : A, M.p (x, a) Sᶜ = 0)

theorem isPostKickPassiveSet_def (M : FiniteHorizonMDP E A) (S : Set E) :
    M.IsPostKickPassiveSet S = (MeasurableSet S ∧ M.β = 1 ∧ (∀ x ∈ S, ∀ a : A, M.r (x, a) = 0) ∧
      (∀ x ∈ S, ∀ a₁ a₂ : A, M.p (x, a₁) = M.p (x, a₂)) ∧
      (∀ x ∈ S, ∀ a : A, M.p (x, a) Sᶜ = 0)) := by rfl

@[simp] theorem isPostKickPassiveSet_iff (M : FiniteHorizonMDP E A) (S : Set E) :
    M.IsPostKickPassiveSet S ↔ MeasurableSet S ∧ M.β = 1 ∧ (∀ x ∈ S, ∀ a : A, M.r (x, a) = 0) ∧
      (∀ x ∈ S, ∀ a₁ a₂ : A, M.p (x, a₁) = M.p (x, a₂)) ∧
      (∀ x ∈ S, ∀ a : A, M.p (x, a) Sᶜ = 0) := by rfl

private lemma fin_backwards_ind {N : ℕ} (P : Fin (N + 1) → Prop)
    (h_last : P (Fin.last N)) (h_step : ∀ n : Fin N, P n.succ → P n.castSucc)
    (m : Fin (N + 1)) : P m := by
  suffices ∀ k (m : Fin (N + 1)), N - (m : ℕ) = k → P m from this (N - (m : ℕ)) m rfl
  intro k; induction k with
  | zero => intro m hm; exact (Fin.ext (by simp; omega) : m = Fin.last N) ▸ h_last
  | succ k ih =>
    intro m hm; let n : Fin N := ⟨(m : ℕ), by omega⟩
    exact (Fin.ext rfl : m = n.castSucc) ▸ h_step n (ih n.succ (by simp [n]; omega))

/-- Starting from `x ∈ S` in a passive post-kick set, `ℙ_{m,x}^π` is independent of `π`. -/
theorem condPathKernel_eq_of_mem_passiveSet {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) (π₁ π₂ : Policy M.N E A) (m : Fin (M.N + 1))
    {x : E} (hx : x ∈ S) : M.condPathKernel π₁ m x = M.condPathKernel π₂ m x := by
  rcases (isPostKickPassiveSet_iff M S).mp hS with ⟨-, -, -, hp_indep, hp_abs⟩
  refine fin_backwards_ind
    (fun m' ↦ ∀ y ∈ S, M.condPathKernel π₁ m' y = M.condPathKernel π₂ m' y) ?_ ?_ m x hx
  · intro y _; rw [condPathKernel_last_apply, condPathKernel_last_apply]
  · intro k ih y hy; ext B hB
    rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB,
      lintegral_condPathKernel_castSucc M π₁ k y (measurable_one.indicator hB),
      lintegral_condPathKernel_castSucc M π₂ k y (measurable_one.indicator hB),
      hp_indep y hy (π₁ k y) (π₂ k y)]
    have hae : ∀ᵐ x' ∂(M.p (y, π₂ k y)), x' ∈ S := by rw [ae_iff]; exact hp_abs y hy (π₂ k y)
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x' hx'; rw [ih x' hx']

private lemma ae_all_mem_passiveSet {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) (π : Policy M.N E A) (m : Fin (M.N + 1))
    {x : E} (hx : x ∈ S) : ∀ᵐ ω ∂(M.condPathKernel π m x), ∀ j : Fin (M.N + 1), ω j ∈ S := by
  rcases (isPostKickPassiveSet_iff M S).mp hS with ⟨hSm, -, -, -, hp_abs⟩
  let Good : Set (Trajectory M.N E) := ⋂ j : Fin (M.N + 1), stateProj j ⁻¹' S
  have hGood : MeasurableSet Good :=
    MeasurableSet.iInter fun j ↦ hSm.preimage (measurable_stateProj j)
  suffices ∀ y ∈ S, M.condPathKernel π m y Goodᶜ = 0 by
    have hae : ∀ᵐ ω ∂(M.condPathKernel π m x), ω ∈ Good := by rw [ae_iff]; exact this x hx
    filter_upwards [hae] with ω hω j; simpa using Set.mem_iInter.mp hω j
  refine fin_backwards_ind (fun m' ↦ ∀ y ∈ S, M.condPathKernel π m' y Goodᶜ = 0) ?_ ?_ m
  · intro y hy; rw [condPathKernel_last_apply, Measure.dirac_apply' _ hGood.compl]
    have hmem : (fun _ : Fin (M.N + 1) ↦ y) ∈ Good := Set.mem_iInter.mpr fun _ ↦ by simp [hy]
    simp [hmem]
  · intro k ih y hy
    rw [← lintegral_indicator_one hGood.compl,
      lintegral_condPathKernel_castSucc M π k y (measurable_one.indicator hGood.compl)]
    have hae_S : ∀ᵐ x' ∂(M.p (y, π k y)), x' ∈ S := by rw [ae_iff]; exact hp_abs y hy (π k y)
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact ((measurable_one.indicator hGood.compl).comp (Measurable.of_eval fun i ↦ by
        by_cases hi : (i : ℕ) ≤ (k : ℕ) <;> simp only [hi, ↓reduceIte]
        · exact measurable_const
        · exact measurable_pi_apply i)).lintegral_kernel.aemeasurable
    · filter_upwards [hae_S] with x' hx'
      have hle : ∀ ω : Trajectory M.N E, Goodᶜ.indicator (1 : Trajectory M.N E → ℝ≥0∞)
          (fun i ↦ if (i : ℕ) ≤ (k : ℕ) then y else ω i) ≤ Goodᶜ.indicator 1 ω := fun ω ↦ by
        by_cases hω : ω ∈ Good
        · have hsp : (fun i : Fin (M.N + 1) ↦ if (i : ℕ) ≤ (k : ℕ) then y else ω i) ∈ Good := by
            refine Set.mem_iInter.mpr fun j ↦ ?_
            simp only [Set.mem_preimage, stateProj_apply]
            by_cases hj : (j : ℕ) ≤ (k : ℕ)
            · simp [hj, hy]
            · have hωj := Set.mem_iInter.mp hω j
              simp only [Set.mem_preimage, stateProj_apply] at hωj; simp [hj, hωj]
          simp [hsp, hω]
        · classical
          rw [Set.indicator_of_mem (Set.mem_compl hω)]
          by_cases hsp : (fun i : Fin (M.N + 1) ↦ if (i : ℕ) ≤ (k : ℕ) then y else ω i) ∈ Goodᶜ <;>
            simp [hsp]
      exact nonpos_iff_eq_zero.mp ((lintegral_mono hle).trans_eq
        (by rw [lintegral_indicator_one hGood.compl]; exact ih x' hx'))

private lemma totalReturn_ae_eq_terminal_of_mem_passiveSet {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) (π : Policy M.N E A) (m : Fin (M.N + 1))
    {x : E} (hx : x ∈ S) :
    M.totalReturn π m =ᵐ[M.condPathKernel π m x] fun ω ↦ M.g (ω (Fin.last M.N)) := by
  rcases (isPostKickPassiveSet_iff M S).mp hS with ⟨-, hβ, hr0, -, -⟩
  filter_upwards [ae_all_mem_passiveSet hS π m hx] with ω hω
  rw [totalReturn_apply, hβ, one_pow, one_mul, Finset.sum_eq_zero fun k _ ↦ ?_, zero_add]
  split_ifs <;> [simp [hr0 (ω k.castSucc) (hω k.castSucc) (π k (ω k.castSucc))]; rfl]

/-- On a passive post-kick set `S`, `V_{m,π}(x)` reduces to expected terminal reward `g(X_N)`. -/
theorem policyValue_eq_terminal_of_mem_passiveSet {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) (π : Policy M.N E A) (m : Fin (M.N + 1))
    {x : E} (hx : x ∈ S) :
    M.policyValue π m x =
      erealIntegral (M.condPathKernel π m x) (fun ω ↦ (M.g (ω (Fin.last M.N)) : EReal)) := by
  rw [policyValue_apply]
  exact erealIntegral_congr_ae ((totalReturn_ae_eq_terminal_of_mem_passiveSet hS π m hx).mono
    fun _ hω ↦ congr_arg (fun z : ℝ ↦ (z : EReal)) hω)

/-- Passive post-kick policy invariance in `EReal`: `V_{m,π₁}(x) = V_{m,π₂}(x)` for `x ∈ S`. -/
theorem policyValue_eq_of_mem_passiveSet {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) (π₁ π₂ : Policy M.N E A) (m : Fin (M.N + 1))
    {x : E} (hx : x ∈ S) : M.policyValue π₁ m x = M.policyValue π₂ m x := by
  rw [policyValue_eq_terminal_of_mem_passiveSet hS π₁ m hx,
    policyValue_eq_terminal_of_mem_passiveSet hS π₂ m hx,
    condPathKernel_eq_of_mem_passiveSet hS π₁ π₂ m hx]

/-- On a passive post-kick set `S` when `A` is nonempty, `V_m(x) = V_{m,π}(x)` for all `π`. -/
theorem valueFunction_eq_policyValue_of_mem_passiveSet [Nonempty A] {M : FiniteHorizonMDP E A}
    {S : Set E} (hS : M.IsPostKickPassiveSet S) (π : Policy M.N E A) (m : Fin (M.N + 1))
    {x : E} (hx : x ∈ S) : M.valueFunction m x = M.policyValue π m x := by
  rw [valueFunction_apply, show (fun π' ↦ M.policyValue π' m x) = fun _ ↦ M.policyValue π m x
    from funext fun π' ↦ policyValue_eq_of_mem_passiveSet hS π' π m hx, ciSup_const]

/-- Real-valued passive post-kick terminal reduction under bounded terminal reward `|g| ≤ C`. -/
theorem policyValueReal_eq_terminal_of_mem_passiveSet {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) {C : ℝ} (hg : ∀ y, |M.g y| ≤ C)
    (π : Policy M.N E A) (m : Fin (M.N + 1)) {x : E} (hx : x ∈ S) :
    Integrable (fun ω : Trajectory M.N E ↦ M.g (ω (Fin.last M.N))) (M.condPathKernel π m x) ∧
      M.policyValueReal π m x = ∫ ω, M.g (ω (Fin.last M.N)) ∂(M.condPathKernel π m x) :=
  ⟨⟨(M.measurable_g.comp (measurable_pi_apply (Fin.last M.N))).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C)
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg _)⟩, by
    rw [policyValueReal_apply]
    exact integral_congr_ae (totalReturn_ae_eq_terminal_of_mem_passiveSet hS π m hx)⟩

/-- Passive post-kick policy invariance in `ℝ` under bounded terminal reward `|g| ≤ C`. -/
theorem policyValueReal_eq_of_mem_passiveSet {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) {C : ℝ} (hg : ∀ y, |M.g y| ≤ C)
    (π₁ π₂ : Policy M.N E A) (m : Fin (M.N + 1)) {x : E} (hx : x ∈ S) :
    M.policyValueReal π₁ m x = M.policyValueReal π₂ m x := by
  have h1 := policyValueReal_eq_terminal_of_mem_passiveSet hS hg π₁ m hx
  have h2 := policyValueReal_eq_terminal_of_mem_passiveSet hS hg π₂ m hx
  apply EReal.coe_injective
  rw [h1.2, h2.2, ← erealIntegral_coe_of_integrable h1.1, ← erealIntegral_coe_of_integrable h2.1,
    condPathKernel_eq_of_mem_passiveSet hS π₁ π₂ m hx]

/-- Kick-round shortcut identity in `EReal` under assumption `(A_N)`. -/
theorem policyValue_kick_shortcut {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) (hA : M.IsUpperRewardIntegrable)
    (π : Policy M.N E A) (n : Fin M.N) (x : E) (a₀ : A)
    (hr0 : M.r (x, π n x) = 0) (hpS : M.p (x, π n x) Sᶜ = 0) :
    M.policyValue π n.castSucc x =
      erealIntegral (M.p (x, π n x)) (fun x' ↦
        erealIntegral (M.condPathKernel (Policy.const M.N a₀) n.succ x')
          (fun ω ↦ (M.g (ω (Fin.last M.N)) : EReal))) := by
  rw [reward_iteration M hA π n x, hr0, mul_zero, EReal.coe_zero, zero_add]
  have hae : ∀ᵐ x' ∂(M.p (x, π n x)), x' ∈ S := by rw [ae_iff]; exact hpS
  refine erealIntegral_congr_ae ?_
  filter_upwards [hae] with x' hx'
  rw [policyValue_eq_of_mem_passiveSet hS π (Policy.const M.N a₀) n.succ hx',
    policyValue_eq_terminal_of_mem_passiveSet hS (Policy.const M.N a₀) n.succ hx']

/-- Kick-round shortcut identity in `ℝ` under bounded stage and terminal rewards. -/
theorem policyValueReal_kick_shortcut {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S)
    (hbdd : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N E A) (n : Fin M.N) (x : E) (a₀ : A)
    (hr0 : M.r (x, π n x) = 0) (hpS : M.p (x, π n x) Sᶜ = 0) :
    M.policyValueReal π n.castSucc x =
      ∫ x', (∫ ω, M.g (ω (Fin.last M.N))
        ∂(M.condPathKernel (Policy.const M.N a₀) n.succ x')) ∂(M.p (x, π n x)) := by
  rw [reward_iteration_real M hbdd π n x, hr0, mul_zero, zero_add]
  rcases hbdd with ⟨C, -, hg⟩
  have hae : ∀ᵐ x' ∂(M.p (x, π n x)), x' ∈ S := by rw [ae_iff]; exact hpS
  refine integral_congr_ae ?_
  filter_upwards [hae] with x' hx'
  rw [policyValueReal_eq_of_mem_passiveSet hS hg π (Policy.const M.N a₀) n.succ hx',
    (policyValueReal_eq_terminal_of_mem_passiveSet hS hg (Policy.const M.N a₀) n.succ hx').2]

/-- Time-augmented state space `Option (Fin (N + 1) × E)` with cemetery state `none`. -/
abbrev EarlyStoppedState (N : ℕ) (E : Type*) : Type _ := Option (Fin (N + 1) × E)

/-- Canonical lift of `π : Policy N E A` to `EarlyStoppedState N E`. -/
def Policy.liftEarlyStopped {N : ℕ} (π : Policy N E A) (a₀ : A) :
    Policy N (EarlyStoppedState N E) A :=
  fun k ↦ ⟨fun z ↦ z.elim a₀ (fun mx ↦ π k mx.2),
    Option.measurable_elim a₀ ((π k).measurable.comp measurable_snd)⟩

theorem Policy.liftEarlyStopped_def {N : ℕ} (π : Policy N E A) (a₀ : A) :
    Policy.liftEarlyStopped π a₀ = fun k ↦ ⟨fun z ↦ z.elim a₀ (fun mx ↦ π k mx.2),
      Option.measurable_elim a₀ ((π k).measurable.comp measurable_snd)⟩ := by rfl

@[simp] theorem Policy.liftEarlyStopped_some {N : ℕ} (π : Policy N E A) (a₀ : A) (k : Fin N)
    (m : Fin (N + 1)) (x : E) : Policy.liftEarlyStopped π a₀ k (some (m, x)) = π k x := by rfl

@[simp] theorem Policy.liftEarlyStopped_none {N : ℕ} (π : Policy N E A) (a₀ : A) (k : Fin N) :
    Policy.liftEarlyStopped π a₀ k none = a₀ := by rfl

private lemma measurable_earlyStopped_fn {N : ℕ} {Y : Type*} [MeasurableSpace Y] (y₀ : Y)
    (f : Fin (N + 1) → E × A → Y) (hf : ∀ m, Measurable (f m)) :
    Measurable (fun za : EarlyStoppedState N E × A ↦
      match za.1 with | none => y₀ | some (m, x) => f m (x, za.2)) := by
  have hcur : Measurable (fun q : Fin (N + 1) × (E × A) ↦ f q.1 q.2) :=
    measurable_from_prod_countable_right hf
  have hsome : Measurable (fun mxea : (Fin (N + 1) × E) × A ↦ f mxea.1.1 (mxea.1.2, mxea.2)) :=
    hcur.comp (MeasurableEquiv.prodAssoc).measurable
  let F : ((Fin (N + 1) × E) × A) ⊕ (PUnit × A) → Y :=
    Sum.elim (fun mxea ↦ f mxea.1.1 (mxea.1.2, mxea.2)) (fun _ ↦ y₀)
  let g : EarlyStoppedState N E × A → ((Fin (N + 1) × E) ⊕ PUnit) × A :=
    fun za ↦ (Option.measurableEquivSum za.1, za.2)
  have hg : Measurable g :=
    (Option.measurableEquivSum.measurable.comp measurable_fst).prodMk measurable_snd
  let e := MeasurableEquiv.sumProdDistrib (Fin (N + 1) × E) PUnit A
  have heq : (fun za : EarlyStoppedState N E × A ↦
      match za.1 with | none => y₀ | some (m, x) => f m (x, za.2)) = F ∘ e ∘ g := by
    ext ⟨z, a⟩; cases z with
    | none => simp [F, e, g, Option.measurableEquivSum_none, MeasurableEquiv.sumProdDistrib]
    | some mx =>
      rcases mx with ⟨m, x⟩
      simp [F, e, g, Option.measurableEquivSum_some, MeasurableEquiv.sumProdDistrib]
  rw [heq]; exact (hsome.sumElim measurable_const).comp (e.measurable.comp hg)

/-- Transition kernel of the early-stopped simulation on `EarlyStoppedState M.N E`. -/
noncomputable def earlyStoppedKernel (M : FiniteHorizonMDP E A) (activates : E × A → Bool)
    (hact : Measurable activates) :
    Kernel (EarlyStoppedState M.N E × A) (EarlyStoppedState M.N E) where
  toFun za := match za.1 with
    | none => Measure.dirac none
    | some (m, x) =>
      if hlt : (m : ℕ) < M.N then
        if activates (x, za.2) then Measure.dirac none
        else (M.p (x, za.2)).map (fun x' ↦ some ((⟨(m : ℕ), hlt⟩ : Fin M.N).succ, x'))
      else Measure.dirac none
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm : ∀ m : Fin (M.N + 1), Measurable (fun ea : E × A ↦
        (if hlt : (m : ℕ) < M.N then
          if activates ea then Measure.dirac none
          else (M.p ea).map (fun x' ↦ some ((⟨(m : ℕ), hlt⟩ : Fin M.N).succ, x'))
        else Measure.dirac none) s) := fun m ↦ by
      by_cases hlt : (m : ℕ) < M.N
      · simp only [hlt, ↓reduceDIte]
        let n : Fin M.N := ⟨(m : ℕ), hlt⟩
        have hemb : Measurable (fun x' : E ↦ (some (n.succ, x') : EarlyStoppedState M.N E)) :=
          Option.measurable_some.comp (measurable_const.prodMk measurable_id)
        have hmap : Measurable (fun ea : E × A ↦
            ((M.p ea).map (fun x' ↦ some (n.succ, x'))) s) := by
          rw [show (fun ea : E × A ↦ ((M.p ea).map (fun x' ↦ some (n.succ, x'))) s) =
            fun ea ↦ M.p ea ((fun x' ↦ some (n.succ, x')) ⁻¹' s) from
            funext fun _ ↦ Measure.map_apply hemb hs]
          exact M.p.measurable_coe (hs.preimage hemb)
        have hite : (fun ea : E × A ↦ (if activates ea then Measure.dirac none
            else (M.p ea).map (fun x' ↦ some (n.succ, x'))) s) =
            fun ea ↦ if ea ∈ {q : E × A | activates q = true} then
              (Measure.dirac (none : EarlyStoppedState M.N E)) s
            else ((M.p ea).map (fun x' ↦ some (n.succ, x'))) s := by
          ext ea; by_cases h : activates ea = true <;> simp [h]
        rw [hite]; exact Measurable.ite (hact (MeasurableSet.singleton true)) measurable_const hmap
      · simp only [hlt, ↓reduceDIte]; exact measurable_const
    convert measurable_earlyStopped_fn ((Measure.dirac (none : EarlyStoppedState M.N E)) s) _ hm
      using 1
    ext ⟨z, a⟩; cases z with | none => rfl | some mx => rcases mx with ⟨m, x⟩; rfl

@[simp] theorem earlyStoppedKernel_none (M : FiniteHorizonMDP E A) (activates : E × A → Bool)
    (hact : Measurable activates) (a : A) :
    earlyStoppedKernel M activates hact (none, a) = Measure.dirac none := by rfl

/-- Evaluation of `earlyStoppedKernel` at an active pre-horizon state `some (n.castSucc, x)`. -/
@[simp] theorem earlyStoppedKernel_some_castSucc (M : FiniteHorizonMDP E A)
    (activates : E × A → Bool) (hact : Measurable activates) (n : Fin M.N) (x : E) (a : A) :
    earlyStoppedKernel M activates hact (some (n.castSucc, x), a) =
      if activates (x, a) then Measure.dirac none
      else (M.p (x, a)).map (fun x' ↦ some (n.succ, x')) := by
  have hlt : (n.castSucc : ℕ) < M.N := n.isLt
  have hn : (⟨(n.castSucc : ℕ), hlt⟩ : Fin M.N) = n := Fin.ext rfl
  change (if h : (n.castSucc : ℕ) < M.N then
    if activates (x, a) then Measure.dirac none
    else (M.p (x, a)).map (fun x' ↦ some ((⟨(n.castSucc : ℕ), h⟩ : Fin M.N).succ, x'))
    else Measure.dirac none) = _
  simp only [hlt, ↓reduceDIte, hn]

/-- Stage reward of the early-stopped simulation on `EarlyStoppedState M.N E`. -/
noncomputable def earlyStoppedReward (M : FiniteHorizonMDP E A) (activates : E × A → Bool)
    (a₀ : A) (za : EarlyStoppedState M.N E × A) : ℝ :=
  match za.1 with
  | none => 0
  | some (m, x) =>
    if hlt : (m : ℕ) < M.N then
      if activates (x, za.2) then
        ∫ x', M.policyValueReal (Policy.const M.N a₀) (⟨(m : ℕ), hlt⟩ : Fin M.N).succ x'
          ∂(M.p (x, za.2))
      else M.r (x, za.2)
    else 0

theorem earlyStoppedReward_def (M : FiniteHorizonMDP E A) (activates : E × A → Bool) (a₀ : A) :
    earlyStoppedReward M activates a₀ = fun za ↦ match za.1 with
      | none => 0
      | some (m, x) =>
        if hlt : (m : ℕ) < M.N then
          if activates (x, za.2) then
            ∫ x', M.policyValueReal (Policy.const M.N a₀) (⟨(m : ℕ), hlt⟩ : Fin M.N).succ x'
              ∂(M.p (x, za.2))
          else M.r (x, za.2)
        else 0 := by rfl

@[simp] theorem earlyStoppedReward_none (M : FiniteHorizonMDP E A) (activates : E × A → Bool)
    (a₀ : A) (a : A) : earlyStoppedReward M activates a₀ (none, a) = 0 := by rfl

/-- Evaluation of `earlyStoppedReward` at an active pre-horizon state `some (n.castSucc, x)`. -/
@[simp] theorem earlyStoppedReward_some_castSucc (M : FiniteHorizonMDP E A)
    (activates : E × A → Bool) (a₀ : A) (n : Fin M.N) (x : E) (a : A) :
    earlyStoppedReward M activates a₀ (some (n.castSucc, x), a) =
      if activates (x, a) then
        ∫ x', M.policyValueReal (Policy.const M.N a₀) n.succ x' ∂(M.p (x, a))
      else M.r (x, a) := by
  have hlt : (n.castSucc : ℕ) < M.N := n.isLt
  have hn : (⟨(n.castSucc : ℕ), hlt⟩ : Fin M.N) = n := Fin.ext rfl
  simp only [earlyStoppedReward, hlt, ↓reduceDIte, hn]

private lemma measurable_policyValueReal (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (m : Fin (M.N + 1)) : Measurable (M.policyValueReal π m) := by
  rw [policyValueReal_def]
  exact ((measurable_totalReturn M π m).stronglyMeasurable.integral_kernel).measurable

/-- Measurability of the early-stopped stage reward `earlyStoppedReward`. -/
theorem measurable_earlyStoppedReward (M : FiniteHorizonMDP E A)
    (activates : E × A → Bool) (hact : Measurable activates) (a₀ : A) :
    Measurable (earlyStoppedReward M activates a₀) := by
  convert measurable_earlyStopped_fn (0 : ℝ)
    (fun m ea ↦ if hlt : (m : ℕ) < M.N then if activates ea then
        ∫ x', M.policyValueReal (Policy.const M.N a₀) (⟨(m : ℕ), hlt⟩ : Fin M.N).succ x' ∂(M.p ea)
      else M.r ea else 0) (fun m ↦ ?_) using 1
  · ext ⟨z, a⟩; cases z with | none => rfl | some mx => rcases mx with ⟨m, x⟩; rfl
  by_cases hlt : (m : ℕ) < M.N
  · simp only [hlt, ↓reduceDIte]
    let n : Fin M.N := ⟨(m : ℕ), hlt⟩
    have hint : Measurable (fun ea : E × A ↦
        ∫ x', M.policyValueReal (Policy.const M.N a₀) n.succ x' ∂(M.p ea)) :=
      ((measurable_policyValueReal M (Policy.const M.N a₀)
        n.succ).stronglyMeasurable.integral_kernel).measurable
    have hite : (fun ea : E × A ↦ if activates ea then
        ∫ x', M.policyValueReal (Policy.const M.N a₀) n.succ x' ∂(M.p ea) else M.r ea) =
        fun ea ↦ if ea ∈ {q : E × A | activates q = true} then
          ∫ x', M.policyValueReal (Policy.const M.N a₀) n.succ x' ∂(M.p ea) else M.r ea := by
      ext ea; by_cases h : activates ea = true <;> simp [h]
    rw [hite]; exact Measurable.ite (hact (MeasurableSet.singleton true)) hint M.measurable_r
  · simp only [hlt, ↓reduceDIte]; exact measurable_const

/-- Each state-action slice of `earlyStoppedKernel` is a probability measure. -/
theorem isProb_earlyStoppedKernel (M : FiniteHorizonMDP E A) (activates : E × A → Bool)
    (hact : Measurable activates) (za : EarlyStoppedState M.N E × A) :
    IsProbabilityMeasure (earlyStoppedKernel M activates hact za) := by
  rcases za with ⟨z, a⟩; cases z with
  | none => change IsProbabilityMeasure (Measure.dirac none); infer_instance
  | some mx =>
    rcases mx with ⟨m, x⟩
    by_cases hlt : (m : ℕ) < M.N
    · by_cases ha : activates (x, a) = true
      · change IsProbabilityMeasure (if h : (m : ℕ) < M.N then _ else _)
        simp only [hlt, ↓reduceDIte, ha, ↓reduceIte]; infer_instance
      · change IsProbabilityMeasure (if h : (m : ℕ) < M.N then _ else _)
        simp only [hlt, ↓reduceDIte, ha, Bool.false_eq_true, ↓reduceIte]
        exact (Measure.isProbabilityMeasure_map_iff
          (Option.measurable_some.comp
            (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
    · change IsProbabilityMeasure (if h : (m : ℕ) < M.N then _ else _)
      simp only [hlt, ↓reduceDIte]; infer_instance

/-- Early-stopped finite-horizon MDP `M.earlyStopped activates hact a₀` on
`EarlyStoppedState M.N E`, terminating to `none` immediately upon kicker activation. -/
@[expose]
noncomputable def FiniteHorizonMDP.earlyStopped (M : FiniteHorizonMDP E A)
    (activates : E × A → Bool) (hact : Measurable activates) (a₀ : A) :
    FiniteHorizonMDP (EarlyStoppedState M.N E) A where
  N := M.N
  p := earlyStoppedKernel M activates hact
  isMarkov_p := ⟨fun za ↦ isProb_earlyStoppedKernel M activates hact za⟩
  p₀ := M.p₀.map (fun x ↦ some (0, x))
  isProb_p₀ := (Measure.isProbabilityMeasure_map_iff
    (Option.measurable_some.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr
    inferInstance
  r := earlyStoppedReward M activates a₀
  measurable_r := measurable_earlyStoppedReward M activates hact a₀
  β := M.β
  β_pos := M.β_pos
  β_le_one := M.β_le_one
  g := fun z ↦ z.elim 0 (fun mx ↦ M.g mx.2)
  measurable_g := Option.measurable_elim 0 (M.measurable_g.comp measurable_snd)

private lemma earlyStopped_bounded {M : FiniteHorizonMDP E A}
    (activates : E × A → Bool) (hact : Measurable activates) (a₀ : A)
    (hbdd : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C)) :
    ∃ B : ℝ, (∀ za, |(M.earlyStopped activates hact a₀).r za| ≤ B) ∧
      (∀ z, |(M.earlyStopped activates hact a₀).g z| ≤ B) := by
  rcases hbdd with ⟨C, hr, hg⟩
  let C₀ : ℝ := max C 0
  let B_tot : ℝ := (∑ k : Fin M.N, M.β ^ (k : ℕ) * C₀) + M.β ^ M.N * C₀
  refine ⟨max C₀ B_tot, ?_, fun z ↦ ?_⟩
  · rintro ⟨z, a⟩; change |earlyStoppedReward M activates a₀ (z, a)| ≤ max C₀ B_tot
    cases z with
    | none => simp [earlyStoppedReward, C₀]
    | some mx =>
      rcases mx with ⟨m, x⟩
      by_cases hlt : (m : ℕ) < M.N
      · let n : Fin M.N := ⟨(m : ℕ), hlt⟩
        by_cases ha : activates (x, a) = true
        · simp only [earlyStoppedReward, hlt, ↓reduceDIte, ha, ↓reduceIte]
          refine le_trans ?_ (le_max_right C₀ B_tot)
          have hpt : ∀ x' : E,
              |M.policyValueReal (Policy.const M.N a₀) n.succ x'| ≤ B_tot := fun x' ↦ by
            rw [policyValueReal_apply, ← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans
              ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const B_tot) (Filter.Eventually.of_forall fun ω ↦ ?_)).trans (by simp))
            dsimp only; rw [Real.norm_eq_abs, totalReturn_apply]
            refine (abs_add_le _ _).trans
              ((add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans (add_le_add ?_ ?_))
            · refine Finset.sum_le_sum fun k _ ↦ ?_
              split_ifs
              · rw [abs_mul, abs_of_nonneg (M.β_pow_nonneg (k : ℕ))]
                exact mul_le_mul_of_nonneg_left ((hr _).trans (le_max_left C 0))
                  (M.β_pow_nonneg (k : ℕ))
              · simp only [abs_zero]
                exact mul_nonneg (M.β_pow_nonneg (k : ℕ)) (le_max_right C 0)
            · rw [abs_mul, abs_of_nonneg (M.β_pow_nonneg M.N)]
              exact mul_le_mul_of_nonneg_left ((hg _).trans (le_max_left C 0))
                (M.β_pow_nonneg M.N)
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans
            ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const B_tot) (Filter.Eventually.of_forall fun x' ↦ by
                dsimp only; rw [Real.norm_eq_abs]; exact hpt x')).trans (by simp))
        · simp only [earlyStoppedReward, hlt, ↓reduceDIte, ha, Bool.false_eq_true, ↓reduceIte]
          exact ((hr (x, a)).trans (le_max_left C 0)).trans (le_max_left C₀ B_tot)
      · simp [earlyStoppedReward, hlt, C₀]
  · cases z with
    | none => simp [FiniteHorizonMDP.earlyStopped, C₀]
    | some mx => exact ((hg mx.2).trans (le_max_left C 0)).trans (le_max_left C₀ B_tot)

private lemma integral_dirac_earlyStopped {N : ℕ} (f : EarlyStoppedState N E → ℝ)
    (hf : StronglyMeasurable f) :
    ∫ z, f z ∂(Measure.dirac (none : EarlyStoppedState N E)) = f none := by
  have h := Kernel.integral_deterministic' (f := f)
    (g := fun _ : ℝ ↦ (none : EarlyStoppedState N E))
    (measurable_const (mβ := inferInstance)) (a := (0 : ℝ)) hf
  rwa [Kernel.deterministic_apply] at h

private lemma policyValueReal_earlyStopped_none {M : FiniteHorizonMDP E A}
    (activates : E × A → Bool) (hact : Measurable activates) (a₀ : A)
    (hbdd : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N (EarlyStoppedState M.N E) A) (m : Fin (M.N + 1)) :
    (M.earlyStopped activates hact a₀).policyValueReal π m none = 0 := by
  have hbdd_stop := earlyStopped_bounded activates hact a₀ hbdd
  refine fin_backwards_ind (N := M.N)
    (fun m' ↦ (M.earlyStopped activates hact a₀).policyValueReal π m' none = 0) ?_ ?_ m
  · exact (policyValueReal_last (M.earlyStopped activates hact a₀) π none).trans
      (by simp [FiniteHorizonMDP.earlyStopped])
  · intro k ih
    refine (reward_iteration_real (M.earlyStopped activates hact a₀) hbdd_stop π k none).trans ?_
    have hr : (M.earlyStopped activates hact a₀).r (none, π k none) = 0 := rfl
    have hp : (M.earlyStopped activates hact a₀).p (none, π k none) = Measure.dirac none := rfl
    have hdir := integral_dirac_earlyStopped
      ((M.earlyStopped activates hact a₀).policyValueReal π k.succ)
      (measurable_policyValueReal (M.earlyStopped activates hact a₀) π k.succ).stronglyMeasurable
    exact (congr_arg₂ (· + ·) (by rw [hr, mul_zero])
      (((congr_arg (fun ν ↦ ∫ z, (M.earlyStopped activates hact a₀).policyValueReal π k.succ z ∂ν)
        hp).trans hdir).trans ih)).trans (zero_add 0)

/-- Early-stopping value-function equivalence: when `S` is a passive post-kick set and activating
actions have zero stage reward and enter `S` almost surely, `M.earlyStopped` has the exact same
real policy value as `M` at every epoch `m` and state `x ∈ E`. -/
theorem policyValueReal_earlyStopped {M : FiniteHorizonMDP E A} {S : Set E}
    (hS : M.IsPostKickPassiveSet S) (activates : E × A → Bool) (hact : Measurable activates)
    (hact_spec : ∀ x a, activates (x, a) = true → M.r (x, a) = 0 ∧ M.p (x, a) Sᶜ = 0)
    (hbdd : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N E A) (a₀ : A) (m : Fin (M.N + 1)) (x : E) :
    (M.earlyStopped activates hact a₀).policyValueReal (π.liftEarlyStopped a₀) m (some (m, x)) =
      M.policyValueReal π m x := by
  have hbdd_stop := earlyStopped_bounded activates hact a₀ hbdd
  have hβ1 : M.β = 1 := ((isPostKickPassiveSet_iff M S).mp hS).2.1
  refine fin_backwards_ind (N := M.N)
    (fun m' ↦ ∀ y : E, (M.earlyStopped activates hact a₀).policyValueReal
      (π.liftEarlyStopped a₀) m' (some (m', y)) = M.policyValueReal π m' y) ?_ ?_ m x
  · intro y
    exact (policyValueReal_last (M.earlyStopped activates hact a₀)
      (π.liftEarlyStopped a₀) (some (Fin.last M.N, y))).trans (policyValueReal_last M π y).symm
  · intro n ih y
    refine (reward_iteration_real (M.earlyStopped activates hact a₀) hbdd_stop
      (π.liftEarlyStopped a₀) n (some (n.castSucc, y))).trans ?_
    have hact_eq : (π.liftEarlyStopped a₀ n) (some (n.castSucc, y)) = π n y :=
      Policy.liftEarlyStopped_some π a₀ n n.castSucc y
    have hr0_step : (M.earlyStopped activates hact a₀).r
        (some (n.castSucc, y), (π.liftEarlyStopped a₀ n) (some (n.castSucc, y))) =
        earlyStoppedReward M activates a₀ (some (n.castSucc, y), π n y) := by rw [hact_eq]; rfl
    have hp0_step : (M.earlyStopped activates hact a₀).p
        (some (n.castSucc, y), (π.liftEarlyStopped a₀ n) (some (n.castSucc, y))) =
        earlyStoppedKernel M activates hact (some (n.castSucc, y), π n y) := by rw [hact_eq]; rfl
    rw [earlyStoppedReward_some_castSucc] at hr0_step
    rw [earlyStoppedKernel_some_castSucc] at hp0_step
    by_cases ha : activates (y, π n y) = true
    · obtain ⟨hr0, hpS⟩ := hact_spec y (π n y) ha
      simp only [ha, ↓reduceIte] at hr0_step hp0_step
      have hdir := integral_dirac_earlyStopped
        ((M.earlyStopped activates hact a₀).policyValueReal (π.liftEarlyStopped a₀) n.succ)
        (measurable_policyValueReal (M.earlyStopped activates hact a₀)
          (π.liftEarlyStopped a₀) n.succ).stronglyMeasurable
      have hnone0 := policyValueReal_earlyStopped_none activates hact a₀ hbdd
        (π.liftEarlyStopped a₀) n.succ
      have hβ_stop : (M.earlyStopped activates hact a₀).β = 1 := hβ1
      refine (congr_arg₂ (· + ·) (by rw [hβ_stop, one_pow, one_mul, hr0_step])
        (((congr_arg (fun ν ↦ ∫ z, (M.earlyStopped activates hact a₀).policyValueReal
          (π.liftEarlyStopped a₀) n.succ z ∂ν) hp0_step).trans hdir).trans hnone0)).trans ?_
      rw [add_zero, policyValueReal_kick_shortcut hS hbdd π n y a₀ hr0 hpS]
      rcases hbdd with ⟨C, -, hg⟩
      have hae : ∀ᵐ x' ∂(M.p (y, π n y)), x' ∈ S := by rw [ae_iff]; exact hpS
      refine integral_congr_ae ?_
      filter_upwards [hae] with x' hx'
      exact (policyValueReal_eq_terminal_of_mem_passiveSet hS hg
        (Policy.const M.N a₀) n.succ hx').2
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hr0_step hp0_step
      have hemb : Measurable (fun x' : E ↦ (some (n.succ, x') : EarlyStoppedState M.N E)) :=
        Option.measurable_some.comp (measurable_const.prodMk measurable_id)
      have hint_map : ∫ z', (M.earlyStopped activates hact a₀).policyValueReal
          (π.liftEarlyStopped a₀) n.succ z'
          ∂((M.p (y, π n y)).map (fun x' ↦ some (n.succ, x'))) =
          ∫ x', M.policyValueReal π n.succ x' ∂(M.p (y, π n y)) := by
        rw [integral_map hemb.aemeasurable
          (measurable_policyValueReal (M.earlyStopped activates hact a₀)
            (π.liftEarlyStopped a₀) n.succ).aestronglyMeasurable]
        simp_rw [ih]
      exact (congr_arg₂ (· + ·) (congr_arg₂ (· * ·) rfl hr0_step)
        ((congr_arg (fun ν ↦ ∫ z', (M.earlyStopped activates hact a₀).policyValueReal
          (π.liftEarlyStopped a₀) n.succ z' ∂ν) hp0_step).trans hint_map)).trans
        (reward_iteration_real M hbdd π n y).symm

/-- Intended-domain 1000-round phase-space single-electron injection witness verifying joint
inhabitation of `IsPostKickPassiveSet`, measurable deadzone activation, and bounded rewards. -/
theorem exists_phaseSpacePostKickMDP :
    ∃ (M : FiniteHorizonMDP ((ℝ × ℝ) × Bool) ℝ) (S : Set ((ℝ × ℝ) × Bool))
      (activates : ((ℝ × ℝ) × Bool) × ℝ → Bool) (_hact : Measurable activates),
      M.N = 1000 ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧ M.IsPostKickPassiveSet S ∧
      (∃ s a, activates (s, a) = true) ∧ (∃ s a, activates (s, a) = false) ∧
      (∀ s a, activates (s, a) = true → M.r (s, a) = 0 ∧ M.p (s, a) Sᶜ = 0) ∧
      (∃ C : ℝ, (∀ sa, |M.r sa| ≤ C) ∧ (∀ s, |M.g s| ≤ C)) := by
  let actSet : Set (((ℝ × ℝ) × Bool) × ℝ) := {sa | (0.16 : ℝ) < |sa.2|}
  have hactSet : MeasurableSet actSet :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd)
  let activates : ((ℝ × ℝ) × Bool) × ℝ → Bool := fun sa ↦ decide ((0.16 : ℝ) < |sa.2|)
  have hact : Measurable activates := by
    rw [show activates = fun sa ↦ if sa ∈ actSet then true else false by
      ext sa; by_cases h : (0.16 : ℝ) < |sa.2| <;> simp [activates, actSet, h]]
    exact Measurable.ite hactSet measurable_const measurable_const
  let kSet : Set (((ℝ × ℝ) × Bool) × ℝ) := {sa | sa.1.2 = true}
  have hkSet : MeasurableSet kSet :=
    (MeasurableSet.singleton true).preimage (measurable_snd.comp measurable_fst)
  let stepFn : ((ℝ × ℝ) × Bool) × ℝ → (ℝ × ℝ) × Bool := fun sa ↦
    ((sa.1.1.1, sa.1.1.2 + if sa ∈ kSet ∪ actSetᶜ then (0 : ℝ) else sa.2),
      if sa ∈ kSet ∪ actSet then true else false)
  have hstep : Measurable stepFn :=
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).add
        (Measurable.ite (hkSet.union hactSet.compl) measurable_const measurable_snd))).prodMk
      (Measurable.ite (hkSet.union hactSet) measurable_const measurable_const)
  let gSet : Set ((ℝ × ℝ) × Bool) := {s | s.1.1 < (0.015 : ℝ)}
  have hgSet : MeasurableSet gSet :=
    measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const
  let M : FiniteHorizonMDP ((ℝ × ℝ) × Bool) ℝ :=
    { N := 1000, p := Kernel.deterministic stepFn hstep, isMarkov_p := inferInstance,
      p₀ := Measure.dirac ((0.0164, 0), false), isProb_p₀ := inferInstance,
      r := fun _ ↦ 0, measurable_r := measurable_const, β := 1, β_pos := by norm_num,
      β_le_one := le_rfl, g := fun s ↦ if s ∈ gSet then 1 else 0,
      measurable_g := Measurable.ite hgSet measurable_const measurable_const }
  let S : Set ((ℝ × ℝ) × Bool) := {s | s.2 = true}
  have hSm : MeasurableSet S := (MeasurableSet.singleton true).preimage measurable_snd
  refine ⟨M, S, activates, hact, rfl, ⟨((0, 0), true), rfl⟩, ⟨((0, 0), false), by simp [S]⟩,
    ?_, ⟨((0, 0), false), 0.5, by simp [activates]; norm_num⟩,
    ⟨((0, 0), false), 0, by simp [activates]; norm_num⟩, ?_,
    ⟨1, fun _ ↦ by simp [M], fun _ ↦ by dsimp only [M]; split_ifs <;> norm_num⟩⟩
  · rw [isPostKickPassiveSet_iff]
    refine ⟨hSm, rfl, fun _ _ _ ↦ rfl, fun s hs _ _ ↦ ?_, fun s hs _ ↦ ?_⟩
    · simp only [M, Kernel.deterministic_apply]; have hs1 : s.2 = true := hs
      congr 1; simp [stepFn, kSet, hs1]
    · simp only [M, Kernel.deterministic_apply, Measure.dirac_apply' _ hSm.compl]
      have hs1 : s.2 = true := hs; simp [S, stepFn, kSet, hs1]
  · intro s a ha; refine ⟨rfl, ?_⟩
    simp only [M, Kernel.deterministic_apply, Measure.dirac_apply' _ hSm.compl]
    have ha1 : (0.16 : ℝ) < |a| := of_decide_eq_true ha; simp [S, stepFn, actSet, ha1]

end EarlyStopping

/-! ### 5. Quartic Deadzone Action Adaptation and Shaped Running Reward -/

/-- Smooth odd quartic action-shaping map `φ(x) = sign(x) · x⁴`. -/
noncomputable def quarticActionMap (x : ℝ) : ℝ := Real.sign x * x ^ 4

theorem quarticActionMap_def : quarticActionMap = fun x ↦ Real.sign x * x ^ 4 := by rfl

@[simp] theorem quarticActionMap_apply (x : ℝ) :
    quarticActionMap x = Real.sign x * x ^ 4 := by rfl

/-- At zero action, `quarticActionMap 0 = 0`. -/
theorem quarticActionMap_zero : quarticActionMap 0 = 0 := by simp

/-- Oddness `φ(-x) = -φ(x)` of `quarticActionMap`. -/
theorem quarticActionMap_neg (x : ℝ) : quarticActionMap (-x) = -quarticActionMap x := by
  rw [quarticActionMap_apply, quarticActionMap_apply, Real.sign_neg]; ring

private lemma quarticActionMap_eq_abs_pow_three_mul (x : ℝ) :
    quarticActionMap x = |x| ^ 3 * x := by
  rw [quarticActionMap_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

/-- Global continuity of `quarticActionMap` on `ℝ` (`sign(x) x⁴ = |x|³ x`). -/
theorem continuous_quarticActionMap : Continuous quarticActionMap := by
  rw [show quarticActionMap = fun x : ℝ ↦ |x| ^ 3 * x from
    funext quarticActionMap_eq_abs_pow_three_mul]
  exact (continuous_abs.pow 3).mul continuous_id

/-- Strict monotonicity of `quarticActionMap` across all of `ℝ`. -/
theorem strictMono_quarticActionMap : StrictMono quarticActionMap := by
  have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → a < b → quarticActionMap a < quarticActionMap b := by
    intro a b ha hab; have hb : 0 < b := lt_of_le_of_lt ha hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [quarticActionMap_zero, quarticActionMap_apply, Real.sign_of_pos hb, one_mul]
      exact pow_pos hb 4
    · rw [quarticActionMap_apply, quarticActionMap_apply,
        Real.sign_of_pos ha_pos, Real.sign_of_pos hb, one_mul, one_mul]
      exact pow_lt_pow_left₀ hab ha_pos.le (by decide)
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hnonneg ha hab
  · rcases le_or_gt 0 b with hb | hb
    · have hlt0 : quarticActionMap a < 0 := by
        rw [quarticActionMap_apply, Real.sign_of_neg ha]
        linarith [Even.pow_pos (by decide : Even 4) ha.ne]
      have hge0 : 0 ≤ quarticActionMap b := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp
        · simpa [quarticActionMap_zero] using (hnonneg le_rfl hb_pos).le
      exact hlt0.trans_le hge0
    · have hpos := hnonneg (by linarith) (neg_lt_neg hab)
      rw [quarticActionMap_neg, quarticActionMap_neg] at hpos; linarith

/-- `quarticActionMap` maps `[-1, 1]` into `[-1, 1]`. -/
theorem mapsTo_quarticActionMap_Icc :
    Set.MapsTo quarticActionMap (Set.Icc (-1) 1) (Set.Icc (-1) 1) := fun _ hx ↦ by
  have hlo : quarticActionMap (-1) = -1 := by
    rw [quarticActionMap_apply, Real.sign_of_neg (by norm_num)]; norm_num
  have hhi : quarticActionMap 1 = 1 := by
    rw [quarticActionMap_apply, Real.sign_of_pos (by norm_num)]; norm_num
  exact ⟨hlo ▸ strictMono_quarticActionMap.monotone hx.1,
    hhi ▸ strictMono_quarticActionMap.monotone hx.2⟩

/-- On `[-0.16, 0.16]`, `|quarticActionMap x| ≤ 0.16⁴ < kickerNoiseStd`. -/
theorem abs_quarticActionMap_le_of_mem_deadzone {x : ℝ} (hx : x ∈ Set.Icc (-0.16 : ℝ) 0.16) :
    |quarticActionMap x| ≤ (0.16 : ℝ) ^ 4 ∧ (0.16 : ℝ) ^ 4 < kickerNoiseStd := by
  refine ⟨?_, by rw [kickerNoiseStd_def]; norm_num⟩
  rw [quarticActionMap_eq_abs_pow_three_mul, abs_mul, abs_pow, abs_abs,
    show |x| ^ 3 * |x| = |x| ^ 4 by ring]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 4

/-- Deadzone-gated kicker action (`0` on `[-0.16, 0.16]`, `quarticActionMap x` outside). -/
noncomputable def deadzoneAction (x : ℝ) : ℝ :=
  if |x| ≤ (0.16 : ℝ) then 0 else quarticActionMap x

theorem deadzoneAction_def :
    deadzoneAction = fun x ↦ if |x| ≤ (0.16 : ℝ) then 0 else quarticActionMap x := by rfl

@[simp] theorem deadzoneAction_apply (x : ℝ) :
    deadzoneAction x = if |x| ≤ (0.16 : ℝ) then 0 else quarticActionMap x := by rfl

/-- Oddness `deadzoneAction (-x) = -deadzoneAction x`. -/
theorem deadzoneAction_neg (x : ℝ) : deadzoneAction (-x) = -deadzoneAction x := by
  rw [deadzoneAction_apply, deadzoneAction_apply, abs_neg, quarticActionMap_neg]
  split_ifs <;> ring

/-- Monotonicity of `deadzoneAction` on `ℝ`. -/
theorem monotone_deadzoneAction : Monotone deadzoneAction := by
  intro a b hab
  rw [deadzoneAction_apply, deadzoneAction_apply]
  by_cases ha : |a| ≤ (0.16 : ℝ) <;> by_cases hb : |b| ≤ (0.16 : ℝ) <;>
    simp only [ha, hb, ↓reduceIte]
  · exact le_rfl
  · have hb_pos : 0 < b := by
      rcases abs_le.mp ha with ⟨ha1, _⟩
      rcases lt_abs.mp (not_le.mp hb) with hb1 | hb1 <;> linarith
    exact (by simpa [quarticActionMap_zero] using strictMono_quarticActionMap hb_pos :
      0 < quarticActionMap b).le
  · have ha_neg : a < 0 := by
      rcases abs_le.mp hb with ⟨_, hb2⟩
      rcases lt_abs.mp (not_le.mp ha) with ha1 | ha1 <;> linarith
    exact (by simpa [quarticActionMap_zero] using strictMono_quarticActionMap ha_neg :
      quarticActionMap a < 0).le
  · exact strictMono_quarticActionMap.monotone hab

/-- `deadzoneAction` maps `[-1, 1]` into `[-1, 1]`. -/
theorem mapsTo_deadzoneAction_Icc :
    Set.MapsTo deadzoneAction (Set.Icc (-1) 1) (Set.Icc (-1) 1) := fun x hx ↦ by
  rw [deadzoneAction_apply]; split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · exact mapsTo_quarticActionMap_Icc hx

/-- Shaped running reward `r₁ - r₂ · |α|` when activated outside the kickable area (`0` else). -/
def shapedRunningReward (r₁ r₂ : ℝ) (activated outsideKickableArea : Bool) (α : ℝ) : ℝ :=
  if activated && outsideKickableArea then r₁ - r₂ * |α| else 0

theorem shapedRunningReward_def (r₁ r₂ : ℝ) (activated outsideKickableArea : Bool) :
    shapedRunningReward r₁ r₂ activated outsideKickableArea =
      fun α ↦ if activated && outsideKickableArea then r₁ - r₂ * |α| else 0 := by rfl

@[simp] theorem shapedRunningReward_apply (r₁ r₂ : ℝ) (activated outsideKickableArea : Bool)
    (α : ℝ) :
    shapedRunningReward r₁ r₂ activated outsideKickableArea α =
      if activated && outsideKickableArea then r₁ - r₂ * |α| else 0 := by rfl

/-- When `activated = true`, `outsideKickableArea = true`, and `0 < r₂`, `shapedRunningReward` is
strictly decreasing in `|α|` and uniquely maximized at `α = 0` with value `r₁`. -/
theorem shapedRunningReward_lt_and_max {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) :
    (∀ α₁ α₂ : ℝ,
      shapedRunningReward r₁ r₂ true true α₂ < shapedRunningReward r₁ r₂ true true α₁ ↔
        |α₁| < |α₂|) ∧
    (∀ α : ℝ, shapedRunningReward r₁ r₂ true true α ≤ r₁) ∧
    (∀ α : ℝ, shapedRunningReward r₁ r₂ true true α = r₁ ↔ α = 0) := by
  refine ⟨fun α₁ α₂ ↦ ?_, fun α ↦ ?_, fun α ↦ ?_⟩
  · simp only [shapedRunningReward_apply, Bool.and_self, ↓reduceIte]
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith) hr₂.le,
      fun h ↦ by linarith [mul_lt_mul_of_pos_left h hr₂]⟩
  · simp only [shapedRunningReward_apply, Bool.and_self, ↓reduceIte]
    linarith [mul_nonneg hr₂.le (abs_nonneg α)]
  · simp only [shapedRunningReward_apply, Bool.and_self, ↓reduceIte]
    refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
    rcases mul_eq_zero.mp (by linarith : r₂ * |α| = 0) with hr0 | habs
    · linarith
    · exact abs_eq_zero.mp habs

end Papers.arxiv_2405_08824
