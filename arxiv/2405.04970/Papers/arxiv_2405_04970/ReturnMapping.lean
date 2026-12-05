module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Strniša, Mitja Jančič, Gregor Kosec,
   "Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis
   Function approximation with Picard iteration", arXiv:2405.04970 (v1),
   https://arxiv.org/abs/2405.04970v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.J2Plasticity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2405_04970.PlaneStrainElasticity

import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isotropic Hardening, Elastic Predictor, and Scalar Return Mapping

Formalization of isotropic hardening curves, incremental elastic predictor, single-equation scalar
von Mises return mapping, Newton–Raphson solver convergence, and local bulk constitutive updates
from Strniša, Jančič, and Kosec (`arXiv:2405.04970v1`, Sec. 2, 4.3, 5).

## Main declarations
- Hardening curves: `IsIsotropicHardeningCurve`, `idealHardening`, `linearHardening`,
  `benchmarkLinearHardeningSlope`, `benchmarkLinearHardening`, `benchmarkLinearHardeningGPa`,
  `benchmarkLinearHardeningMPa`, `piecewiseLinearSlope`, `piecewiseLinearHardening`,
  `syntheticHardeningKnots`, `syntheticHardeningValues`, `syntheticHardening`.
- Elastic predictor and scalar return mapping: `ElastoPlasticPointState`, `elasticPredictor`,
  `elasticPredictorPlaneStrain`, `returnMapResidual`, `existsUnique_returnMapRoot`,
  `returnMapRoot`, `returnMapNewtonStep`, `returnMapNewtonIter`, `returnMapNewtonLoop`,
  `returnMapNewtonAlg`, `tendsto_returnMapNewtonIter_of_concaveOn`,
  `abs_returnMapNewtonStep_sub_le`.
- Local bulk updates and $J_2$ bridge: `updatedDeviatoricStress`, `updatedStress`,
  `updatedElasticStrain`, `updatedPlasticStrain`, `updatedAccumPlasticStrain`,
  `hardeningReturnMultiplier`, `hardeningReturnStress`, `updateElastoPlasticPointState`,
  `hookeStress_updatedElasticStrain_eq`, `updatedElasticStrain_add_updatedPlasticStrain`,
  `sqrt_two_div_three_mul_norm_updatedPlasticStrain_sub`, `vonMisesStress_updatedStress_eq`,
  `vonMisesYield_updatedStress_eq_zero`, `isKuhnTuckerPlastic_hardeningReturn`,
  `isStrictPlasticComplementarity_hardeningReturn`,
  `hardeningReturnMultiplier_idealHardening_eq_j2PlasticMultiplier`,
  `hardeningReturnStress_idealHardening_eq_j2StressUpdate`,
  `updatedPlasticStrain_idealHardening_eq_j2PlasticStrainUpdate`.

## Source correspondence
- `paper_plasticity_2d.tex` (`arXiv:2405.04970v1`):
  - Section 2 (lines 167–170): `IsIsotropicHardeningCurve`, `idealHardening`, `linearHardening`,
    `piecewiseLinearHardening`.
  - Section 2, `\label{eq: pred}` (lines 233–242): `ElastoPlasticPointState`, `elasticPredictor`,
    `elasticPredictorPlaneStrain`, `elasticPredictor_totalStrain`.
  - Section 2, `\label{eq: rm goal}` (lines 245–248): `returnMapResidual`,
    `existsUnique_returnMapRoot`, `returnMapRoot`.
  - Section 2, `\label{eq: updated}` (lines 250–258; subscript `i+1` for `i` on RHS of
    254–255): `updatedDeviatoricStress`, `updatedStress`, `updatedElasticStrain`,
    `updatedPlasticStrain`, `updatedAccumPlasticStrain`, `hardeningReturnMultiplier`,
    `hardeningReturnStress`, `updateElastoPlasticPointState`.
  - Section 2, `\label{alg:return_mapping}` (lines 280–309; `k_\mathrm{max}` for `I_\mathrm{max}`):
    `returnMapNewtonStep`, `returnMapNewtonIter`, `returnMapNewtonLoop`, `returnMapNewtonAlg`,
    `tendsto_returnMapNewtonIter_of_concaveOn`, `abs_returnMapNewtonStep_sub_le`.
  - Section 4.3 (lines 759–790; `0.24 MPa` for `0.24 GPa` on line 761) & Table 3
    `\label{tb: res linear}`: `benchmarkLinearHardeningSlope`, `benchmarkLinearHardening`,
    `benchmarkLinearHardeningGPa`, `benchmarkLinearHardeningMPa`.
  - Section 5, Table 5 `\label{tab:irregular}` (lines 829–868; `[MPa]` for `[GPa]` on line 840):
    `syntheticHardeningKnots`, `syntheticHardeningValues`, `syntheticHardening`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2405_04970
open Filter Matrix NumericalAnalysis.NonlinearEquations Set
open scoped Matrix Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Isotropic Hardening Curves: Ideal, Linear, and Multilinear -/

section HardeningCurves
/-- Rate-independent isotropic hardening curve $\sigma_y : [0, \infty) \to (0, \infty)$. -/
class IsIsotropicHardeningCurve (σy : ℝ → ℝ) : Prop where
  /-- Continuity on $[0, \infty)$. -/
  continuousOn_nonneg : ContinuousOn σy (Set.Ici 0)
  /-- Non-softening monotonicity on $[0, \infty)$. -/
  monotoneOn_nonneg : MonotoneOn σy (Set.Ici 0)
  /-- Positive initial yield stress $\sigma_y(0) > 0$. -/
  initial_pos : 0 < σy 0
theorem isIsotropicHardeningCurve_iff (σy : ℝ → ℝ) : IsIsotropicHardeningCurve σy ↔ ContinuousOn σy
    (Set.Ici 0) ∧ MonotoneOn σy (Set.Ici 0) ∧ 0 < σy 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨hc, hm, hp⟩ ↦ ⟨hc, hm, hp⟩⟩
/-- Positivity of $\sigma_y(\overline{\varepsilon}^p)$ for $\overline{\varepsilon}^p \ge 0$. -/
theorem IsIsotropicHardeningCurve.pos_of_nonneg {σy : ℝ → ℝ} [h : IsIsotropicHardeningCurve σy]
    {εpBar : ℝ} (hε : 0 ≤ εpBar) : 0 < σy εpBar :=
  lt_of_lt_of_le h.initial_pos (h.monotoneOn_nonneg (le_rfl : (0 : ℝ) ≤ 0) hε hε)
/-- Ideal (perfectly plastic) constant yield stress $\sigma_{y0}$. -/
def idealHardening (σy0 _εpBar : ℝ) : ℝ := σy0
theorem idealHardening_def (σy0 : ℝ) : idealHardening σy0 = fun _ ↦ σy0 := rfl
@[simp, grind =] theorem idealHardening_apply (σy0 εpBar : ℝ) : idealHardening σy0 εpBar = σy0 :=
  rfl
/-- Constant positive yield stress defines an `IsIsotropicHardeningCurve`. -/
theorem isIsotropicHardeningCurve_idealHardening {σy0 : ℝ} (hσ : 0 < σy0) :
    IsIsotropicHardeningCurve (idealHardening σy0) := ⟨continuousOn_const, monotoneOn_const, hσ⟩
/-- Linear isotropic hardening curve $\sigma_{y0} + H \overline{\varepsilon}^p$. -/
def linearHardening (σy0 H εpBar : ℝ) : ℝ := σy0 + H * εpBar
theorem linearHardening_def (σy0 H : ℝ) : linearHardening σy0 H = fun x ↦ σy0 + H * x := rfl
@[simp, grind =] theorem linearHardening_apply (σy0 H εpBar : ℝ) :
    linearHardening σy0 H εpBar = σy0 + H * εpBar := rfl
private lemma idealHardening_eq_linear (σy0 : ℝ) : idealHardening σy0 = linearHardening σy0 0 :=
  funext fun _ ↦ by simp [idealHardening, linearHardening]
/-- Linear hardening with $\sigma_{y0} > 0$ and $H \ge 0$ satisfies `IsIsotropicHardeningCurve`. -/
theorem isIsotropicHardeningCurve_linearHardening {σy0 H : ℝ} (hσ : 0 < σy0) (hH : 0 ≤ H) :
    IsIsotropicHardeningCurve (linearHardening σy0 H) :=
  ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
    fun _ _ _ _ hxy ↦ by simp only [linearHardening_apply]; nlinarith,
    by simpa [linearHardening_apply] using hσ⟩
/-- Linear hardening is concave on every ray $[a, \infty)$. -/
theorem concaveOn_linearHardening (σy0 H a : ℝ) : ConcaveOn ℝ (Set.Ici a) (linearHardening σy0 H) :=
  ⟨convex_Ici a, fun x _ y _ p q _ _ hpq ↦ by
    simp only [linearHardening_apply, smul_eq_mul]
    rw [show p * (σy0 + H * x) + q * (σy0 + H * y) = (p + q) * σy0 + H * (p * x + q * y) by ring,
      hpq, one_mul]⟩
/-- Constant derivative $H$ of `linearHardening σy0 H`. -/
theorem hasDerivAt_linearHardening (σy0 H x : ℝ) : HasDerivAt (linearHardening σy0 H) H x := by
  simpa [linearHardening_def] using ((hasDerivAt_id x).const_mul H).const_add σy0
/-- Benchmark steel linear hardening slope $H = 10\text{ MPa} = 0.01\text{ GPa}$. -/
def benchmarkLinearHardeningSlope : ℝ := 1 / 100
theorem benchmarkLinearHardeningSlope_def : benchmarkLinearHardeningSlope = 1 / 100 := rfl
/-- Positivity of `benchmarkLinearHardeningSlope`. -/
theorem benchmarkLinearHardeningSlope_pos : 0 < benchmarkLinearHardeningSlope :=
  show (0 : ℝ) < 1 / 100 by norm_num
/-- Benchmark steel linear hardening curve $0.24 + 0.01 \overline{\varepsilon}^p$ in GPa. -/
def benchmarkLinearHardening : ℝ → ℝ :=
  linearHardening benchmarkYieldStress benchmarkLinearHardeningSlope
theorem benchmarkLinearHardening_def : benchmarkLinearHardening =
    linearHardening benchmarkYieldStress benchmarkLinearHardeningSlope := rfl
@[simp, grind =] theorem benchmarkLinearHardening_apply (εpBar : ℝ) : benchmarkLinearHardening
    εpBar = benchmarkYieldStress + benchmarkLinearHardeningSlope * εpBar := rfl
/-- Isotropic hardening instance for `benchmarkLinearHardening`. -/
instance instIsIsotropicHardeningCurveBenchmarkLinear :
    IsIsotropicHardeningCurve benchmarkLinearHardening := isIsotropicHardeningCurve_linearHardening
  benchmarkYieldStress_pos benchmarkLinearHardeningSlope_pos.le
/-- Benchmark steel linear hardening curve $0.24 + 10\overline{\varepsilon}^p$ in
$\mathrm{GPa}$ (matching the stress magnitudes in Table 3). -/
def benchmarkLinearHardeningGPa : ℝ → ℝ := linearHardening benchmarkYieldStress 10
theorem benchmarkLinearHardeningGPa_def :
    benchmarkLinearHardeningGPa = linearHardening benchmarkYieldStress 10 := rfl
@[simp, grind =] theorem benchmarkLinearHardeningGPa_apply (εpBar : ℝ) :
    benchmarkLinearHardeningGPa εpBar = benchmarkYieldStress + 10 * εpBar := rfl
/-- Isotropic hardening instance for `benchmarkLinearHardeningGPa`. -/
instance instIsIsotropicHardeningCurveBenchmarkLinearGPa :
    IsIsotropicHardeningCurve benchmarkLinearHardeningGPa :=
  isIsotropicHardeningCurve_linearHardening benchmarkYieldStress_pos (by norm_num)
/-- Benchmark steel linear hardening curve expressed in $\mathrm{MPa}$. -/
def benchmarkLinearHardeningMPa : ℝ → ℝ := linearHardening 240 10
/-- Unit conversion between $\mathrm{MPa}$ and $\mathrm{GPa}$ linear hardening curves. -/
theorem benchmarkLinearHardeningMPa_eq_thousand_mul (εpBar : ℝ) :
    benchmarkLinearHardeningMPa εpBar = 1000 * benchmarkLinearHardening εpBar := by
  rw [benchmarkLinearHardeningMPa, benchmarkLinearHardening_def, linearHardening_apply,
    linearHardening_apply, benchmarkLinearHardeningSlope, show benchmarkYieldStress = 24 / 100
      from rfl]; ring
/-- Secant slope on the $k$-th knot interval $[x_k, x_{k+1}]$. -/
def piecewiseLinearSlope {n : ℕ} (knots vals : Fin (n + 1) → ℝ) (k : Fin n) : ℝ :=
  (vals k.succ - vals k.castSucc) / (knots k.succ - knots k.castSucc)
theorem piecewiseLinearSlope_def {n : ℕ} (knots vals : Fin (n + 1) → ℝ) (k : Fin n) :
    piecewiseLinearSlope knots vals k = (vals k.succ - vals k.castSucc) /
      (knots k.succ - knots k.castSucc) := rfl
/-- Piecewise-linear interpolation across `knots` and `vals`. -/
def piecewiseLinearHardening {n : ℕ} (knots vals : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  vals 0 + ∑ k : Fin n, piecewiseLinearSlope knots vals k *
    (min (max x (knots k.castSucc)) (knots k.succ) - knots k.castSucc)
theorem piecewiseLinearHardening_def {n : ℕ} (knots vals : Fin (n + 1) → ℝ) :
    piecewiseLinearHardening knots vals = fun x ↦ vals 0 + ∑ k : Fin n, piecewiseLinearSlope knots
      vals k * (min (max x (knots k.castSucc)) (knots k.succ) - knots k.castSucc) := rfl
@[simp, grind =] theorem piecewiseLinearHardening_apply {n : ℕ} (knots vals : Fin (n + 1) → ℝ)
    (x : ℝ) : piecewiseLinearHardening knots vals x = vals 0 + ∑ k : Fin n, piecewiseLinearSlope
      knots vals k * (min (max x (knots k.castSucc)) (knots k.succ) - knots k.castSucc) := rfl
private lemma knot_le {n : ℕ} {knots : Fin (n + 1) → ℝ} (hk : StrictMono knots) (k : Fin n) :
    knots k.castSucc ≤ knots k.succ := (hk (Fin.lt_def.mpr (Nat.lt_succ_self k.1))).le
private lemma knot_sub_pos {n : ℕ} {knots : Fin (n + 1) → ℝ} (hk : StrictMono knots) (k : Fin n) :
    0 < knots k.succ - knots k.castSucc := sub_pos.mpr (hk (Fin.lt_def.mpr (Nat.lt_succ_self k.1)))
/-- Global continuity of `piecewiseLinearHardening` on $\mathbb{R}$. -/
theorem continuous_piecewiseLinearHardening {n : ℕ} (knots vals : Fin (n + 1) → ℝ) :
    Continuous (piecewiseLinearHardening knots vals) := by
  have hsum : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ k ∈ s,
      piecewiseLinearSlope knots vals k *
        (min (max x (knots k.castSucc)) (knots k.succ) - knots k.castSucc)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (((continuous_id.max continuous_const).min
        continuous_const).sub continuous_const)).add ih
  rw [piecewiseLinearHardening_def]; exact continuous_const.add (hsum Finset.univ)
/-- Monotonicity of `piecewiseLinearHardening` for strictly increasing knots and non-decreasing
values. -/
theorem monotone_piecewiseLinearHardening {n : ℕ} {knots vals : Fin (n + 1) → ℝ}
    (hk : StrictMono knots) (hv : ∀ k : Fin n, vals k.castSucc ≤ vals k.succ) :
    Monotone (piecewiseLinearHardening knots vals) := fun _ _ hxy ↦ by
  simp only [piecewiseLinearHardening_apply]
  exact add_le_add_right (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_right (min_le_min_right _ (max_le_max_right _ hxy)) _)
    (div_nonneg (sub_nonneg.mpr (hv k)) (knot_sub_pos hk k).le)) _
private lemma ramp_of_le {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) : min (max x a) b - a = 0 := by
  rw [max_eq_right hx, min_eq_left hab, sub_self]
private lemma ramp_of_ge {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    min (max x a) b - a = b - a := by rw [max_eq_left (hab.trans hx), min_eq_right hx]
private lemma ramp_eq_min_sub {a b x : ℝ} (hab : a ≤ b) :
    min (max x a) b - a = min x b - min x a := by
  rcases le_total x a with h | h
  · rw [ramp_of_le hab h, min_eq_left h, min_eq_left (h.trans hab), sub_self]
  · rw [max_eq_left h, min_eq_right h]
private lemma slope_mul_width {n : ℕ} {knots vals : Fin (n + 1) → ℝ} (hk : StrictMono knots)
    (k : Fin n) : piecewiseLinearSlope knots vals k * (knots k.succ - knots k.castSucc) =
      vals k.succ - vals k.castSucc := by
  rw [piecewiseLinearSlope_def, div_mul_cancel₀ _ (knot_sub_pos hk k).ne']
private lemma sum_fin_lt_eq_sub {n : ℕ} (g : Fin (n + 1) → ℝ) (m : ℕ) (hm : m ≤ n) :
    (∑ k : Fin n, if k.1 < m then g k.succ - g k.castSucc else 0) =
      g ⟨m, Nat.lt_succ_of_le hm⟩ - g 0 := by
  induction m with
  | zero => simp [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 from rfl]
  | succ m ih =>
    simp_rw [show ∀ k : Fin n, (if k.1 < m + 1 then g k.succ - g k.castSucc else 0) =
        (if k.1 < m then g k.succ - g k.castSucc else 0) +
        (if k = ⟨m, hm⟩ then g k.succ - g k.castSucc else 0) from fun k ↦ by
      by_cases h : k = ⟨m, hm⟩
      · subst h; simp
      · simp [h, show k.1 < m + 1 ↔ k.1 < m by have : k.1 ≠ m := fun h1 ↦ h (Fin.ext h1); omega],
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih (Nat.le_of_lt hm)]
    change (g ⟨m, _⟩ - g 0) + (g ⟨m + 1, _⟩ - g ⟨m, _⟩) = g ⟨m + 1, _⟩ - g 0; ring
/-- Constant clamping of `piecewiseLinearHardening` to `vals 0` below `knots 0`. -/
theorem piecewiseLinearHardening_of_le_zero {n : ℕ} {knots vals : Fin (n + 1) → ℝ}
    (hk : StrictMono knots) {x : ℝ} (hx : x ≤ knots 0) :
    piecewiseLinearHardening knots vals x = vals 0 := by
  rw [piecewiseLinearHardening_apply, Finset.sum_eq_zero fun k _ ↦ by
    rw [ramp_of_le (knot_le hk k) (hx.trans (hk.monotone (Fin.zero_le _))), mul_zero], add_zero]
/-- Constant clamping of `piecewiseLinearHardening` to `vals (Fin.last n)` above the last knot. -/
theorem piecewiseLinearHardening_of_ge_last {n : ℕ} {knots vals : Fin (n + 1) → ℝ}
    (hk : StrictMono knots) {x : ℝ} (hx : knots (Fin.last n) ≤ x) :
    piecewiseLinearHardening knots vals x = vals (Fin.last n) := by
  rw [piecewiseLinearHardening_apply]
  simp_rw [show ∀ k : Fin n, piecewiseLinearSlope knots vals k *
      (min (max x (knots k.castSucc)) (knots k.succ) - knots k.castSucc) =
      if k.1 < n then vals k.succ - vals k.castSucc else 0 from fun k ↦ by
    simp only [k.isLt, ↓reduceIte, ramp_of_ge (knot_le hk k) ((hk.monotone
      (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt k.isLt))).trans hx), slope_mul_width hk]]
  rw [sum_fin_lt_eq_sub vals n le_rfl,
    show (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl]; ring
/-- Exact affine segment formula for `piecewiseLinearHardening` on `[knots j.castSucc,
knots j.succ]`. -/
theorem piecewiseLinearHardening_eq_segment {n : ℕ} {knots vals : Fin (n + 1) → ℝ}
    (hk : StrictMono knots) (j : Fin n) {x : ℝ}
    (hx : x ∈ Set.Icc (knots j.castSucc) (knots j.succ)) : piecewiseLinearHardening knots vals x =
      vals j.castSucc + piecewiseLinearSlope knots vals j * (x - knots j.castSucc) := by
  rw [piecewiseLinearHardening_apply]
  simp_rw [show ∀ k : Fin n, piecewiseLinearSlope knots vals k *
      (min (max x (knots k.castSucc)) (knots k.succ) - knots k.castSucc) =
      (if k.1 < j.1 then vals k.succ - vals k.castSucc else 0) +
      (if k = j then piecewiseLinearSlope knots vals j * (x - knots j.castSucc) else 0) from
    fun k ↦ by
      by_cases hkj : k.1 < j.1
      · simp [hkj, show k ≠ j from fun h ↦ absurd hkj (by simp [h]), ramp_of_ge (knot_le hk k)
          ((hk.monotone (Nat.succ_le_of_lt hkj)).trans hx.1), slope_mul_width hk]
      · by_cases heq : k = j
        · subst heq; simp [max_eq_left hx.1, min_eq_left hx.2]
        · simp [hkj, heq, ramp_of_le (knot_le hk k) (hx.2.trans (hk.monotone
            (Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.mp hkj) (fun h ↦ heq (Fin.ext h.symm))))))]
    , Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_fin_lt_eq_sub vals j.1 (Nat.le_of_lt j.isLt)]
  rw [show (⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt j.isLt)⟩ : Fin (n + 1)) = j.castSucc from
    Fin.ext rfl]; ring
/-- Exact interpolation property `piecewiseLinearHardening knots vals (knots j) = vals j`. -/
theorem piecewiseLinearHardening_knot {n : ℕ} {knots vals : Fin (n + 1) → ℝ}
    (hk : StrictMono knots) (j : Fin (n + 1)) :
    piecewiseLinearHardening knots vals (knots j) = vals j := by
  by_cases hj : j.1 < n
  · let j' : Fin n := ⟨j.1, hj⟩
    rw [show j = j'.castSucc from Fin.ext rfl, piecewiseLinearHardening_eq_segment hk j'
      ⟨le_rfl, knot_le hk j'⟩, sub_self, mul_zero, add_zero]
  · rw [show j = Fin.last n from Fin.ext (by simp [Fin.val_last]; omega),
      piecewiseLinearHardening_of_ge_last hk le_rfl]
/-- Sufficient conditions for `piecewiseLinearHardening` to form an `IsIsotropicHardeningCurve`. -/
theorem isIsotropicHardeningCurve_piecewiseLinearHardening {n : ℕ}
    {knots vals : Fin (n + 1) → ℝ} (h0 : knots 0 = 0) (hk : StrictMono knots)
    (hv : ∀ k : Fin n, vals k.castSucc ≤ vals k.succ) (hpos : 0 < vals 0) :
    IsIsotropicHardeningCurve (piecewiseLinearHardening knots vals) := by
  refine ⟨(continuous_piecewiseLinearHardening knots vals).continuousOn,
    (monotone_piecewiseLinearHardening hk hv).monotoneOn _, ?_⟩
  have hk0 := piecewiseLinearHardening_knot (vals := vals) hk 0
  rw [h0] at hk0; change 0 < piecewiseLinearHardening knots vals 0; rwa [hk0]
private lemma abel_sum_fin {m : ℕ} (w : Fin (m + 1) → ℝ) (g : Fin (m + 2) → ℝ) :
    (∑ k : Fin (m + 1), w k * (g k.succ - g k.castSucc)) =
      w (Fin.last m) * g (Fin.last (m + 1)) - w 0 * g 0 +
        ∑ k : Fin m, (w k.castSucc - w k.succ) * g k.succ.castSucc := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, Fin.sum_univ_castSucc (fun k ↦ w k * g k.succ),
    Fin.sum_univ_succ (fun k ↦ w k * g k.castSucc), show ∀ k : Fin m, w k.castSucc *
      g k.castSucc.succ = w k.castSucc * g k.succ.castSucc from fun k ↦ congrArg
        (w k.castSucc * g ·) (Fin.ext rfl), Fin.succ_last, Fin.castSucc_zero, sub_mul,
    Finset.sum_sub_distrib]; ring
private lemma concaveOn_nonneg_mul_min_const {s : Set ℝ} (hs : Convex ℝ s) {c d : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ s fun x : ℝ ↦ c * min x d := ⟨hs, fun x _ y _ a b ha hb hab ↦ by
  simp only [smul_eq_mul]
  rw [show a * (c * min x d) + b * (c * min y d) = c * (a * min x d + b * min y d) by ring]
  refine mul_le_mul_of_nonneg_left (le_min
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) ?_) hc
  conv_rhs => rw [show d = a * d + b * d by rw [← add_mul, hab, one_mul]]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)⟩
/-- Concavity of `piecewiseLinearHardening` on $[x_0, \infty)$ for non-increasing slopes. -/
theorem concaveOn_piecewiseLinearHardening_Ici {n : ℕ} {knots vals : Fin (n + 1) → ℝ}
    (hk : StrictMono knots) (hv : ∀ k : Fin n, vals k.castSucc ≤ vals k.succ)
    (hant : Antitone (piecewiseLinearSlope knots vals)) :
    ConcaveOn ℝ (Set.Ici (knots 0)) (piecewiseLinearHardening knots vals) := by
  have hnonneg : ∀ k : Fin n, 0 ≤ piecewiseLinearSlope knots vals k := fun k ↦
    div_nonneg (sub_nonneg.mpr (hv k)) (knot_sub_pos hk k).le
  cases n with
  | zero =>
    rw [show piecewiseLinearHardening knots vals = fun _ ↦ vals 0 from
      funext fun x ↦ by simp [piecewiseLinearHardening_apply]]
    exact concaveOn_const (vals 0) (convex_Ici (knots 0))
  | succ m =>
    let w := piecewiseLinearSlope knots vals
    have hsum_conc : ∀ s : Finset (Fin m), ConcaveOn ℝ (Set.Ici (knots 0))
        (fun x ↦ ∑ k ∈ s, (w k.castSucc - w k.succ) * min x (knots k.succ.castSucc)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using concaveOn_const (0 : ℝ) (convex_Ici (knots 0))
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (concaveOn_nonneg_mul_min_const (convex_Ici (knots 0))
          (sub_nonneg.mpr (hant (Fin.castSucc_le_succ a)))).add ih
    have hmain : ConcaveOn ℝ (Set.Ici (knots 0)) (fun x ↦
        (vals 0 - w 0 * knots 0) + w (Fin.last m) * min x (knots (Fin.last (m + 1))) +
          ∑ k : Fin m, (w k.castSucc - w k.succ) * min x (knots k.succ.castSucc)) :=
      ((concaveOn_const _ (convex_Ici (knots 0))).add
        (concaveOn_nonneg_mul_min_const (convex_Ici (knots 0)) (hnonneg (Fin.last m)))).add
        (hsum_conc Finset.univ)
    refine hmain.congr fun x hx ↦ ?_
    rw [piecewiseLinearHardening_apply]; simp_rw [show ∀ k : Fin (m + 1), min (max x
      (knots k.castSucc)) (knots k.succ) - knots k.castSucc = min x (knots k.succ) -
        min x (knots k.castSucc) from fun k ↦ ramp_eq_min_sub (knot_le hk k)]
    rw [abel_sum_fin w (fun i ↦ min x (knots i)), min_eq_right (show knots 0 ≤ x from hx)]; ring
/-- Concavity of `piecewiseLinearHardening` on $[x_0, x_n]$ for non-increasing slopes. -/
theorem concaveOn_piecewiseLinearHardening_Icc {n : ℕ} {knots vals : Fin (n + 1) → ℝ}
    (hk : StrictMono knots) (hv : ∀ k : Fin n, vals k.castSucc ≤ vals k.succ)
    (hant : Antitone (piecewiseLinearSlope knots vals)) :
    ConcaveOn ℝ (Set.Icc (knots 0) (knots (Fin.last n))) (piecewiseLinearHardening knots vals) :=
  (concaveOn_piecewiseLinearHardening_Ici hk hv hant).subset Set.Icc_subset_Ici_self
    (convex_Icc _ _)
/-- Knot abscissas $\overline{\varepsilon}^p_k = k / 1000$ ($k = 0, \dots, 10$). -/
def syntheticHardeningKnots (k : Fin 11) : ℝ := (k : ℝ) / 1000
/-- Strict monotonicity of `syntheticHardeningKnots`. -/
theorem strictMono_syntheticHardeningKnots : StrictMono syntheticHardeningKnots := fun _ _ hij ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)
/-- Knot yield-stress values (in $\mathrm{GPa}$) for the 11-knot synthetic curve. -/
def syntheticHardeningValues : Fin 11 → ℝ :=
  ![240 / 1000, 290 / 1000, 330 / 1000, 370 / 1000, 400 / 1000, 430 / 1000,
    450 / 1000, 470 / 1000, 483 / 1000, 495 / 1000, 500 / 1000]
theorem syntheticHardeningValues_def : syntheticHardeningValues =
    ![240 / 1000, 290 / 1000, 330 / 1000, 370 / 1000, 400 / 1000, 430 / 1000,
      450 / 1000, 470 / 1000, 483 / 1000, 495 / 1000, 500 / 1000] := rfl
/-- 11-knot piecewise-linear synthetic isotropic hardening curve. -/
def syntheticHardening (εpBar : ℝ) : ℝ :=
  piecewiseLinearHardening syntheticHardeningKnots syntheticHardeningValues εpBar
/-- Exact interpolation values of `syntheticHardening` at the 11 tabulated knots. -/
theorem syntheticHardening_knot (k : Fin 11) :
    syntheticHardening ((k : ℝ) / 1000) = syntheticHardeningValues k :=
  piecewiseLinearHardening_knot strictMono_syntheticHardeningKnots k
/-- Exact interval slopes of `syntheticHardening` (decreasing from $50$ to $5\text{ GPa}$). -/
theorem syntheticHardening_slope (k : Fin 10) :
    piecewiseLinearSlope syntheticHardeningKnots syntheticHardeningValues k =
      (![50, 40, 40, 30, 30, 20, 20, 13, 12, 5] : Fin 10 → ℝ) k := by
  fin_cases k <;>
    simp [piecewiseLinearSlope_def, syntheticHardeningKnots, syntheticHardeningValues] <;> norm_num
private lemma antitone_syntheticHardening_slope :
    Antitone (piecewiseLinearSlope syntheticHardeningKnots syntheticHardeningValues) := by
  let s := piecewiseLinearSlope syntheticHardeningKnots syntheticHardeningValues
  have hs : ∀ k : Fin 9, s ⟨k.1 + 1, by omega⟩ ≤ s ⟨k.1, by omega⟩ := fun k ↦ by
    change piecewiseLinearSlope _ _ _ ≤ piecewiseLinearSlope _ _ _
    rw [syntheticHardening_slope, syntheticHardening_slope]; fin_cases k <;> norm_num
  have hstep : ∀ d (i j : Fin 10), j.1 = i.1 + d → s j ≤ s i := fun d ↦ by
    induction d with | zero => intro i j hij; rw [Fin.ext hij] | succ d ih =>
      intro i j hij; have hk := hs ⟨i.1 + d, by omega⟩
      rw [show (⟨i.1 + d + 1, _⟩ : Fin 10) = j from Fin.ext hij.symm] at hk
      exact hk.trans (ih i ⟨i.1 + d, by omega⟩ rfl)
  intro i j hij; exact hstep (j.1 - i.1) i j (Nat.add_sub_of_le (Fin.le_iff_val_le_val.mp hij)).symm
private lemma mono_syntheticHardeningValues :
    ∀ k : Fin 10, syntheticHardeningValues k.castSucc ≤ syntheticHardeningValues k.succ := by
  intro k; fin_cases k <;> simp [syntheticHardeningValues] <;> norm_num
/-- Isotropic hardening instance for `syntheticHardening`. -/
instance instIsIsotropicHardeningCurveSynthetic : IsIsotropicHardeningCurve syntheticHardening :=
  isIsotropicHardeningCurve_piecewiseLinearHardening
    (by simp [syntheticHardeningKnots]) strictMono_syntheticHardeningKnots
    mono_syntheticHardeningValues (by simp [syntheticHardeningValues])
/-- Concavity of `syntheticHardening` on the tabulated knot interval $[0, 0.01]$. -/
theorem syntheticHardening_concaveOn_Icc :
    ConcaveOn ℝ (Set.Icc 0 (1 / 100 : ℝ)) syntheticHardening := by
  have hc := concaveOn_piecewiseLinearHardening_Icc strictMono_syntheticHardeningKnots
    mono_syntheticHardeningValues antitone_syntheticHardening_slope
  rwa [show syntheticHardeningKnots 0 = 0 by simp [syntheticHardeningKnots],
    show syntheticHardeningKnots (Fin.last 10) = 1 / 100 by
      simp [syntheticHardeningKnots]; norm_num] at hc
/-- Concavity of `syntheticHardening` on $[0, \infty)$. -/
theorem syntheticHardening_concaveOn_Ici : ConcaveOn ℝ (Set.Ici 0) syntheticHardening := by
  have hc := concaveOn_piecewiseLinearHardening_Ici strictMono_syntheticHardeningKnots
    mono_syntheticHardeningValues antitone_syntheticHardening_slope
  rwa [show syntheticHardeningKnots 0 = 0 by simp [syntheticHardeningKnots]] at hc
end HardeningCurves

/-! ### 2. Elastic Predictor and Single-Equation Return Mapping -/

section PredictorAndReturnMap
/-- Local bulk state at a material point. -/
@[ext] structure ElastoPlasticPointState where
  /-- Planar displacement vector. -/
  disp : EuclideanSpace ℝ (Fin 2)
  /-- Elastic strain tensor. -/
  elasticStrain : Matrix (Fin 3) (Fin 3) ℝ
  /-- Plastic strain tensor. -/
  plasticStrain : Matrix (Fin 3) (Fin 3) ℝ
  /-- Accumulated equivalent plastic strain $\overline{\varepsilon}^p \ge 0$. -/
  accumPlasticStrain : ℝ
  /-- Three-dimensional Cauchy stress tensor. -/
  stress : Matrix (Fin 3) (Fin 3) ℝ
/-- Incremental elastic predictor updating displacement, elastic strain, and Hooke trial stress. -/
def elasticPredictor (lam μ : ℝ) (st : ElastoPlasticPointState)
    (δu : EuclideanSpace ℝ (Fin 2)) (δε : Matrix (Fin 3) (Fin 3) ℝ) :
    ElastoPlasticPointState where
  disp := st.disp + δu; elasticStrain := st.elasticStrain + δε; plasticStrain := st.plasticStrain
  accumPlasticStrain := st.accumPlasticStrain
  stress := Elasticity.hookeStress lam μ (st.elasticStrain + δε)
/-- Displacement component of `elasticPredictor`. -/
@[simp, grind =] theorem elasticPredictor_disp (lam μ : ℝ) (st : ElastoPlasticPointState)
    (δu : EuclideanSpace ℝ (Fin 2)) (δε : Matrix (Fin 3) (Fin 3) ℝ) :
    (elasticPredictor lam μ st δu δε).disp = st.disp + δu := rfl
/-- Elastic strain component of `elasticPredictor`. -/
@[simp, grind =] theorem elasticPredictor_elasticStrain (lam μ : ℝ) (st : ElastoPlasticPointState)
    (δu : EuclideanSpace ℝ (Fin 2)) (δε : Matrix (Fin 3) (Fin 3) ℝ) :
    (elasticPredictor lam μ st δu δε).elasticStrain = st.elasticStrain + δε := rfl
/-- Plastic strain component of `elasticPredictor`. -/
@[simp, grind =] theorem elasticPredictor_plasticStrain (lam μ : ℝ) (st : ElastoPlasticPointState)
    (δu : EuclideanSpace ℝ (Fin 2)) (δε : Matrix (Fin 3) (Fin 3) ℝ) :
    (elasticPredictor lam μ st δu δε).plasticStrain = st.plasticStrain := rfl
/-- Accumulated plastic strain component of `elasticPredictor`. -/
@[simp, grind =] theorem elasticPredictor_accumPlasticStrain (lam μ : ℝ)
    (st : ElastoPlasticPointState) (δu : EuclideanSpace ℝ (Fin 2)) (δε : Matrix (Fin 3) (Fin 3) ℝ) :
    (elasticPredictor lam μ st δu δε).accumPlasticStrain = st.accumPlasticStrain := rfl
/-- Trial Cauchy stress component of `elasticPredictor`. -/
@[simp, grind =] theorem elasticPredictor_stress (lam μ : ℝ) (st : ElastoPlasticPointState)
    (δu : EuclideanSpace ℝ (Fin 2)) (δε : Matrix (Fin 3) (Fin 3) ℝ) :
    (elasticPredictor lam μ st δu δε).stress =
      Elasticity.hookeStress lam μ (st.elasticStrain + δε) := rfl
/-- Plane-strain specialization of `elasticPredictor`. -/
def elasticPredictorPlaneStrain (lam μ : ℝ) (st : ElastoPlasticPointState)
    (δu : EuclideanSpace ℝ (Fin 2)) (δε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    ElastoPlasticPointState := elasticPredictor lam μ st δu (planeStrainEmbed δε2)
/-- Total strain conservation across an incremental elastic predictor step. -/
theorem elasticPredictor_totalStrain (lam μ : ℝ) (st : ElastoPlasticPointState)
    (δu : EuclideanSpace ℝ (Fin 2)) (δε εOld : Matrix (Fin 3) (Fin 3) ℝ)
    (h : εOld = st.elasticStrain + st.plasticStrain) : εOld + δε =
      (elasticPredictor lam μ st δu δε).elasticStrain +
        (elasticPredictor lam μ st δu δε).plasticStrain := by
  simp only [elasticPredictor_elasticStrain, elasticPredictor_plasticStrain, h]; abel
/-- Single-equation scalar return-mapping residual $\sigma_{\mathrm{VMS}} - 3\mu\Delta\gamma -
\sigma_y(\overline{\varepsilon}^p + \Delta\gamma)$. -/
def returnMapResidual (svms μ εpBar : ℝ) (σy : ℝ → ℝ) (Δγ : ℝ) : ℝ :=
  svms - 3 * μ * Δγ - σy (εpBar + Δγ)
theorem returnMapResidual_def (svms μ εpBar : ℝ) (σy : ℝ → ℝ) (Δγ : ℝ) :
    returnMapResidual svms μ εpBar σy Δγ = svms - 3 * μ * Δγ - σy (εpBar + Δγ) := rfl
@[simp, grind =] theorem returnMapResidual_apply (svms μ εpBar : ℝ) (σy : ℝ → ℝ) (Δγ : ℝ) :
    returnMapResidual svms μ εpBar σy Δγ = svms - 3 * μ * Δγ - σy (εpBar + Δγ) := rfl
/-- Value of `returnMapResidual` at $\Delta\gamma = 0$. -/
@[grind =] theorem returnMapResidual_zero (svms μ εpBar : ℝ) (σy : ℝ → ℝ) :
    returnMapResidual svms μ εpBar σy 0 = svms - σy εpBar := by simp
theorem returnMapResidual_zero_pos_iff (svms μ εpBar : ℝ) (σy : ℝ → ℝ) :
    0 < returnMapResidual svms μ εpBar σy 0 ↔ σy εpBar < svms := by
  rw [returnMapResidual_zero, sub_pos]
/-- Continuity of `returnMapResidual` on $[0, \infty)$ for an isotropic hardening curve. -/
theorem continuousOn_returnMapResidual (svms μ : ℝ) {εpBar : ℝ} (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [h : IsIsotropicHardeningCurve σy] :
    ContinuousOn (returnMapResidual svms μ εpBar σy) (Set.Ici 0) :=
  (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.sub
    (h.continuousOn_nonneg.comp (continuous_const.add continuous_id).continuousOn
      fun Δγ hΔγ ↦ by change 0 ≤ εpBar + Δγ; linarith [show 0 ≤ Δγ from hΔγ])
/-- Strict monotonicity (decreasing) of `returnMapResidual` on $[0, \infty)$ when $\mu > 0$. -/
theorem strictAntiOn_returnMapResidual (svms : ℝ) {μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [h : IsIsotropicHardeningCurve σy] :
    StrictAntiOn (returnMapResidual svms μ εpBar σy) (Set.Ici 0) := fun Δγ₁ h₁ Δγ₂ h₂ hlt ↦ by
  simp only [returnMapResidual_apply]
  have hm := h.monotoneOn_nonneg (show 0 ≤ εpBar + Δγ₁ by linarith [show 0 ≤ Δγ₁ from h₁])
    (show 0 ≤ εpBar + Δγ₂ by linarith [show 0 ≤ Δγ₂ from h₂]) (by linarith)
  nlinarith
/-- Nonpositivity of `returnMapResidual` at the elastic-limit upper bracket
$(\sigma_{\mathrm{VMS}} - \sigma_y(\overline{\varepsilon}^p)) / (3\mu)$. -/
theorem returnMapResidual_upper_nonpos {svms μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [h : IsIsotropicHardeningCurve σy] (hyield : σy εpBar < svms) :
    returnMapResidual svms μ εpBar σy ((svms - σy εpBar) / (3 * μ)) ≤ 0 := by
  have hpos : 0 < (svms - σy εpBar) / (3 * μ) := div_pos (sub_pos.mpr hyield) (by positivity)
  rw [returnMapResidual_apply, show svms - 3 * μ * ((svms - σy εpBar) / (3 * μ)) = σy εpBar by
    rw [mul_div_cancel₀ _ (by positivity)]; ring, sub_nonpos]
  exact h.monotoneOn_nonneg hε (by change 0 ≤ εpBar + _; linarith) (by linarith)
/-- **Existence and uniqueness of the single-equation return-mapping root**. -/
theorem existsUnique_returnMapRoot {svms μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [IsIsotropicHardeningCurve σy] (hyield : σy εpBar < svms) :
    ∃! Δγ : ℝ, 0 ≤ Δγ ∧ returnMapResidual svms μ εpBar σy Δγ = 0 := by
  obtain ⟨Δγ, hΔγmem, hΔγeq⟩ := intermediate_value_Icc'
    (div_pos (sub_pos.mpr hyield) (by positivity : 0 < 3 * μ)).le
    ((continuousOn_returnMapResidual svms μ hε σy).mono fun _ hx ↦ hx.1)
    ⟨returnMapResidual_upper_nonpos hμ hε σy hyield,
      by rw [returnMapResidual_zero]; exact (sub_pos.mpr hyield).le⟩
  exact ⟨Δγ, ⟨hΔγmem.1, hΔγeq⟩, fun y ⟨hy0, hyEq⟩ ↦
    (strictAntiOn_returnMapResidual svms hμ hε σy).injOn hy0 hΔγmem.1 (hyEq.trans hΔγeq.symm)⟩
/-- Strict positivity and upper bound
$0 < \Delta\gamma \le (\sigma_{\mathrm{VMS}} - \sigma_y(\overline{\varepsilon}^p)) / (3\mu)$. -/
theorem returnMapRoot_pos_and_le {svms μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [h : IsIsotropicHardeningCurve σy] (hyield : σy εpBar < svms)
    {Δγ : ℝ} (hΔγ0 : 0 ≤ Δγ) (hroot : returnMapResidual svms μ εpBar σy Δγ = 0) :
    0 < Δγ ∧ Δγ ≤ (svms - σy εpBar) / (3 * μ) := by
  have hpos : 0 < Δγ := lt_of_le_of_ne hΔγ0 fun h0 ↦ by
    rw [← h0, returnMapResidual_zero] at hroot; linarith
  have hmono := h.monotoneOn_nonneg hε (show 0 ≤ εpBar + Δγ by linarith) (by linarith)
  rw [returnMapResidual_apply] at hroot
  exact ⟨hpos, (le_div_iff₀ (by positivity)).mpr (by linarith)⟩
/-- Canonical two-branch scalar return-mapping plastic multiplier. -/
def returnMapRoot (svms μ εpBar : ℝ) (σy : ℝ → ℝ) : ℝ := by
  classical
  exact if h : 0 < returnMapResidual svms μ εpBar σy 0 ∧
      (∃ Δγ : ℝ, 0 ≤ Δγ ∧ returnMapResidual svms μ εpBar σy Δγ = 0)
    then Classical.choose h.2 else 0
/-- Vanishing of `returnMapRoot` in the elastically admissible regime. -/
theorem returnMapRoot_of_nonpos {svms μ εpBar : ℝ} {σy : ℝ → ℝ}
    (h : returnMapResidual svms μ εpBar σy 0 ≤ 0) : returnMapRoot svms μ εpBar σy = 0 := by
  classical
  rw [returnMapRoot]; split_ifs with h'
  · exact absurd h (not_le_of_gt h'.1)
  · rfl
/-- Characterization of `returnMapRoot` as any nonnegative zero of `returnMapResidual` when
yielding. -/
theorem returnMapRoot_eq_of_root {svms μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [IsIsotropicHardeningCurve σy] (hyield : σy εpBar < svms)
    {Δγ : ℝ} (hΔγ0 : 0 ≤ Δγ) (hroot : returnMapResidual svms μ εpBar σy Δγ = 0) :
    returnMapRoot svms μ εpBar σy = Δγ := by
  classical
  have hcond : 0 < returnMapResidual svms μ εpBar σy 0 ∧
      ∃ x : ℝ, 0 ≤ x ∧ returnMapResidual svms μ εpBar σy x = 0 :=
    ⟨(returnMapResidual_zero_pos_iff svms μ εpBar σy).mpr hyield, Δγ, hΔγ0, hroot⟩
  rw [returnMapRoot]; split_ifs
  exact (existsUnique_returnMapRoot hμ hε σy hyield).unique (Classical.choose_spec hcond.2)
    ⟨hΔγ0, hroot⟩
/-- Nonnegativity of `returnMapRoot`. -/
theorem returnMapRoot_nonneg {svms μ εpBar : ℝ} (σy : ℝ → ℝ) :
    0 ≤ returnMapRoot svms μ εpBar σy := by
  classical
  rw [returnMapRoot]; split_ifs with h
  · exact (Classical.choose_spec h.2).1
  · exact le_rfl
/-- `returnMapRoot` solves `returnMapResidual = 0` in the yielding regime. -/
theorem returnMapResidual_returnMapRoot {svms μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [IsIsotropicHardeningCurve σy] (hyield : σy εpBar < svms) :
    returnMapResidual svms μ εpBar σy (returnMapRoot svms μ εpBar σy) = 0 := by
  obtain ⟨Δγ, ⟨hΔγ0, hroot⟩, _⟩ := existsUnique_returnMapRoot hμ hε σy hyield
  rw [returnMapRoot_eq_of_root hμ hε σy hyield hΔγ0 hroot, hroot]
/-- Strict positivity of `returnMapRoot` in the yielding regime. -/
theorem returnMapRoot_pos_of_yielding {svms μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [IsIsotropicHardeningCurve σy] (hyield : σy εpBar < svms) :
    0 < returnMapRoot svms μ εpBar σy := (returnMapRoot_pos_and_le hμ hε σy hyield
  (returnMapRoot_nonneg σy) (returnMapResidual_returnMapRoot hμ hε σy hyield)).1
theorem returnMapResidual_linearHardening_eq_zero_iff (svms : ℝ) {μ εpBar σy0 H Δγ : ℝ}
    (hden : 3 * μ + H ≠ 0) : returnMapResidual svms μ εpBar (linearHardening σy0 H) Δγ = 0 ↔
      Δγ = (svms - (σy0 + H * εpBar)) / (3 * μ + H) := by
  rw [returnMapResidual_apply, linearHardening_apply,
    eq_comm (b := (svms - (σy0 + H * εpBar)) / (3 * μ + H)), div_eq_iff hden]
  constructor <;> intro h <;> linarith
theorem returnMapResidual_idealHardening_eq_zero_iff (svms : ℝ) {μ εpBar σy0 Δγ : ℝ}
    (hμ : μ ≠ 0) : returnMapResidual svms μ εpBar (idealHardening σy0) Δγ = 0 ↔
      Δγ = (svms - σy0) / (3 * μ) := by
  rw [idealHardening_eq_linear]
  simpa using returnMapResidual_linearHardening_eq_zero_iff svms (μ := μ) (εpBar := εpBar)
    (σy0 := σy0) (H := 0) (Δγ := Δγ) (by simpa using mul_ne_zero three_ne_zero hμ)
/-- Closed-form two-branch expression for `returnMapRoot` under linear hardening. -/
theorem returnMapRoot_linearHardening {svms μ εpBar σy0 H : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (hσ : 0 < σy0) (hH : 0 ≤ H) : returnMapRoot svms μ εpBar (linearHardening σy0 H) =
      max 0 ((svms - (σy0 + H * εpBar)) / (3 * μ + H)) := by
  have : IsIsotropicHardeningCurve (linearHardening σy0 H) :=
    isIsotropicHardeningCurve_linearHardening hσ hH
  by_cases h : svms ≤ σy0 + H * εpBar
  · rw [returnMapRoot_of_nonpos (by rw [returnMapResidual_zero, linearHardening_apply]; linarith),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith))]
  · have hyield : linearHardening σy0 H εpBar < svms := by
      rw [linearHardening_apply]; exact lt_of_not_ge h
    have hpos : 0 ≤ (svms - (σy0 + H * εpBar)) / (3 * μ + H) :=
      div_nonneg (sub_nonneg.mpr hyield.le) (by linarith)
    rw [returnMapRoot_eq_of_root hμ hε _ hyield hpos
        ((returnMapResidual_linearHardening_eq_zero_iff svms (by linarith)).mpr rfl),
      max_eq_right hpos]
/-- Closed-form two-branch expression for `returnMapRoot` under ideal plasticity. -/
theorem returnMapRoot_idealHardening {svms μ εpBar σy0 : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (hσ : 0 < σy0) :
    returnMapRoot svms μ εpBar (idealHardening σy0) = max 0 ((svms - σy0) / (3 * μ)) := by
  rw [idealHardening_eq_linear]
  simpa using returnMapRoot_linearHardening hμ hε hσ le_rfl (svms := svms) (εpBar := εpBar)
/-- One scalar Newton–Raphson return-mapping update step. -/
def returnMapNewtonStep (svms μ εpBar : ℝ) (σy Hslope : ℝ → ℝ) (Δγ : ℝ) : ℝ :=
  Δγ + returnMapResidual svms μ εpBar σy Δγ / (3 * μ + Hslope (εpBar + Δγ))
theorem returnMapNewtonStep_def (svms μ εpBar : ℝ) (σy Hslope : ℝ → ℝ) (Δγ : ℝ) :
    returnMapNewtonStep svms μ εpBar σy Hslope Δγ =
      Δγ + returnMapResidual svms μ εpBar σy Δγ / (3 * μ + Hslope (εpBar + Δγ)) := rfl
/-- Scalar Newton–Raphson iterate sequence starting from $\Delta\gamma_0 = 0$. -/
def returnMapNewtonIter (svms μ εpBar : ℝ) (σy Hslope : ℝ → ℝ) (k : ℕ) : ℝ :=
  (returnMapNewtonStep svms μ εpBar σy Hslope)^[k] 0
/-- Initial iterate $\Delta\gamma_0 = 0$ of `returnMapNewtonIter`. -/
@[simp, grind =] theorem returnMapNewtonIter_zero (svms μ εpBar : ℝ) (σy Hslope : ℝ → ℝ) :
    returnMapNewtonIter svms μ εpBar σy Hslope 0 = 0 := rfl
/-- One-step recurrence for `returnMapNewtonIter`. -/
@[simp, grind =] theorem returnMapNewtonIter_succ (svms μ εpBar : ℝ) (σy Hslope : ℝ → ℝ) (k : ℕ) :
    returnMapNewtonIter svms μ εpBar σy Hslope (k + 1) =
      returnMapNewtonStep svms μ εpBar σy Hslope (returnMapNewtonIter svms μ εpBar σy Hslope k) :=
  Function.iterate_succ_apply' _ k 0
/-- Recursive `do`-`while` loop kernel for scalar Newton–Raphson return mapping. -/
def returnMapNewtonLoop (svms μ εpBar : ℝ) (σy Hslope : ℝ → ℝ)
    (kMax : ℕ) (tol : ℝ) (k : ℕ) (Δγ : ℝ) : ℝ :=
  let Δγ' := returnMapNewtonStep svms μ εpBar σy Hslope Δγ
  if _ : |returnMapResidual svms μ εpBar σy Δγ'| > tol ∧ k + 1 < kMax then
    returnMapNewtonLoop svms μ εpBar σy Hslope kMax tol (k + 1) Δγ'
  else Δγ'
termination_by kMax - k
/-- Tolerance- and iteration-bounded scalar Newton–Raphson return-mapping solver. -/
def returnMapNewtonAlg (svms μ εpBar : ℝ) (σy Hslope : ℝ → ℝ) (kMax : ℕ) (tol : ℝ) : ℝ :=
  returnMapNewtonLoop svms μ εpBar σy Hslope kMax tol 0 0
/-- **One-step exactness for linear hardening** (including ideal plasticity $H = 0$). -/
theorem returnMapNewtonIter_linearHardening_one (svms μ εpBar σy0 H : ℝ) :
    returnMapNewtonIter svms μ εpBar (linearHardening σy0 H) (fun _ ↦ H) 1 =
      (svms - (σy0 + H * εpBar)) / (3 * μ + H) := by
  rw [returnMapNewtonIter_succ, returnMapNewtonIter_zero, returnMapNewtonStep_def,
    returnMapResidual_zero, linearHardening_apply, zero_add]
/-- Vanishing of the scalar residual after one Newton–Raphson step under linear hardening. -/
theorem returnMapResidual_newtonIter_linearHardening_one (svms : ℝ) {μ εpBar σy0 H : ℝ}
    (hden : 3 * μ + H ≠ 0) : returnMapResidual svms μ εpBar (linearHardening σy0 H)
      (returnMapNewtonIter svms μ εpBar (linearHardening σy0 H) (fun _ ↦ H) 1) = 0 := by
  rw [returnMapNewtonIter_linearHardening_one]
  exact (returnMapResidual_linearHardening_eq_zero_iff svms hden).mpr rfl
/-- Exact termination of `returnMapNewtonAlg` in one iteration for linear hardening. -/
theorem returnMapNewtonAlg_linearHardening (svms : ℝ) {μ εpBar σy0 H : ℝ}
    (hden : 3 * μ + H ≠ 0) (kMax : ℕ) {tol : ℝ} (htol : 0 ≤ tol) :
    returnMapNewtonAlg svms μ εpBar (linearHardening σy0 H) (fun _ ↦ H) kMax tol =
      (svms - (σy0 + H * εpBar)) / (3 * μ + H) := by
  rw [returnMapNewtonAlg]; conv_lhs => unfold returnMapNewtonLoop
  have h1 : returnMapNewtonStep svms μ εpBar (linearHardening σy0 H) (fun _ ↦ H) 0 =
      (svms - (σy0 + H * εpBar)) / (3 * μ + H) := by
    simpa [returnMapNewtonIter_succ, returnMapNewtonIter_zero] using
      returnMapNewtonIter_linearHardening_one svms μ εpBar σy0 H
  have hres : returnMapResidual svms μ εpBar (linearHardening σy0 H)
      (returnMapNewtonStep svms μ εpBar (linearHardening σy0 H) (fun _ ↦ H) 0) = 0 := by
    rw [h1]; exact (returnMapResidual_linearHardening_eq_zero_iff svms hden).mpr rfl
  dsimp only; split_ifs with h
  · exfalso; rw [hres, abs_zero] at h; linarith [h.1]
  · exact h1
private lemma derivWithin_nonneg_of_monotoneOn {f : ℝ → ℝ} {a x f' : ℝ}
    (hmono : MonotoneOn f (Set.Ici a)) (hx : a ≤ x)
    (hd : HasDerivWithinAt f f' (Set.Ici a) x) : 0 ≤ f' := by
  have hseq : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici a \ {x}] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)), Eventually.of_forall fun n ↦ ?_⟩
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by change a ≤ x + _; linarith, fun h ↦ by linarith [mem_singleton_iff.mp h]⟩
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp hseq)
    (Eventually.of_forall fun n ↦ ?_)
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  change 0 ≤ ((x + 1 / ((n : ℝ) + 1) - x)⁻¹ • (f (x + 1 / ((n : ℝ) + 1)) - f x))
  rw [add_sub_cancel_left, smul_eq_mul, mul_nonneg_iff_of_pos_left (inv_pos.mpr hn), sub_nonneg]
  exact hmono hx (by change a ≤ x + _; linarith) (by linarith)
private lemma convexOn_tangent_le {f : ℝ → ℝ} {s : Set ℝ} {x y f' : ℝ}
    (hconv : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivWithinAt f f' s x) :
    f x + f' * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hconv.le_slope_of_hasDerivWithinAt hx hy hxy hd
    rw [slope_def_field] at h; linarith [(le_div_iff₀ (sub_pos.mpr hxy)).mp h]
  · simp
  · have h := hconv.slope_le_of_hasDerivWithinAt hy hx hyx hd
    rw [slope_def_field] at h; linarith [(div_le_iff₀ (sub_pos.mpr hyx)).mp h]
private lemma antitoneOn_deriv_of_concaveOn {f f' : ℝ → ℝ} {s : Set ℝ}
    (hconc : ConcaveOn ℝ s f) (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) :
    AntitoneOn f' s := fun x hx y hy hxy ↦ by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · linarith [hconc.neg.le_slope_of_hasDerivWithinAt hx hy hlt (hd x hx).neg,
      hconc.neg.slope_le_of_hasDerivWithinAt hx hy hlt (hd y hy).neg]
/-- **Global monotone convergence of scalar Newton–Raphson return mapping** under concave
differentiable hardening. -/
theorem tendsto_returnMapNewtonIter_of_concaveOn {svms μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy Hslope : ℝ → ℝ) [hiso : IsIsotropicHardeningCurve σy] (hyield : σy εpBar < svms)
    (hconc : ConcaveOn ℝ (Set.Ici εpBar) σy)
    (hderiv : ∀ x ∈ Set.Ici εpBar, HasDerivWithinAt σy (Hslope x) (Set.Ici εpBar) x) :
    let ΔγStar := returnMapRoot svms μ εpBar σy
    (∀ k : ℕ, 0 ≤ returnMapNewtonIter svms μ εpBar σy Hslope k ∧
      returnMapNewtonIter svms μ εpBar σy Hslope k ≤
        returnMapNewtonIter svms μ εpBar σy Hslope (k + 1) ∧
      returnMapNewtonIter svms μ εpBar σy Hslope k ≤ ΔγStar) ∧
    Tendsto (returnMapNewtonIter svms μ εpBar σy Hslope) atTop (𝓝 ΔγStar) := by
  intro ΔγStar
  let g := returnMapResidual svms μ εpBar σy; let iter := returnMapNewtonIter svms μ εpBar σy Hslope
  have hH_nn : ∀ x ∈ Set.Ici εpBar, 0 ≤ Hslope x := fun x hx ↦ derivWithin_nonneg_of_monotoneOn
    (hiso.monotoneOn_nonneg.mono fun y hy ↦ by change 0 ≤ y; linarith [hy.out]) hx (hderiv x hx)
  have hH_anti := antitoneOn_deriv_of_concaveOn hconc hderiv
  have hg_root : g ΔγStar = 0 := returnMapResidual_returnMapRoot hμ hε σy hyield
  have hΔγStar_nn : 0 ≤ ΔγStar := returnMapRoot_nonneg σy
  have hg_conv : ConvexOn ℝ (Set.Ici 0) g := ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    have hc := hconc.2 (show εpBar + t₁ ∈ Set.Ici εpBar by change εpBar ≤ _; linarith [ht₁.out])
      (show εpBar + t₂ ∈ Set.Ici εpBar by change εpBar ≤ _; linarith [ht₂.out]) ha hb hab
    simp only [g, returnMapResidual_apply, smul_eq_mul] at hc ⊢
    have h1 : (a + b) * εpBar = εpBar := by rw [hab, one_mul]
    have h2 : (a + b) * svms = svms := by rw [hab, one_mul]
    rw [show εpBar + (a * t₁ + b * t₂) = a * (εpBar + t₁) + b * (εpBar + t₂) by linarith]; linarith⟩
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt g (-(3 * μ + Hslope (εpBar + t))) (Set.Ici 0) t := fun t ht ↦ by
    have hmap : MapsTo (fun s : ℝ ↦ εpBar + s) (Set.Ici 0) (Set.Ici εpBar) := fun s hs ↦ by
      change εpBar ≤ εpBar + s; linarith [hs.out]
    rw [show -(3 * μ + Hslope (εpBar + t)) = -(3 * μ) - Hslope (εpBar + t) * 1 by ring]
    exact (by simpa using (((hasDerivAt_id t).const_mul (3 * μ)).const_sub svms).hasDerivWithinAt :
      HasDerivWithinAt (fun s : ℝ ↦ svms - 3 * μ * s) (-(3 * μ)) _ t).sub
      ((hderiv (εpBar + t) (hmap ht)).comp t (by simpa using
        ((hasDerivAt_id t).const_add εpBar).hasDerivWithinAt) hmap)
  have hstep_bounds : ∀ t ∈ Set.Icc 0 ΔγStar, t ≤ returnMapNewtonStep svms μ εpBar σy Hslope t ∧
      returnMapNewtonStep svms μ εpBar σy Hslope t ≤ ΔγStar := fun t ht ↦ by
    have hg_nn : 0 ≤ g t := by
      rcases ht.2.eq_or_lt with rfl | hlt
      · rw [hg_root]
      · exact ((strictAntiOn_returnMapResidual svms hμ hε σy ht.1 hΔγStar_nn hlt).trans_eq'
          hg_root).le
    have hden_pos : 0 < 3 * μ + Hslope (εpBar + t) := by
      linarith [hH_nn (εpBar + t) (by change εpBar ≤ _; linarith [ht.1])]
    have htan := convexOn_tangent_le hg_conv ht.1 hΔγStar_nn (hg_deriv t ht.1)
    rw [hg_root] at htan
    have hle_div : g t / (3 * μ + Hslope (εpBar + t)) ≤ ΔγStar - t :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    have hdiv_nn : 0 ≤ g t / (3 * μ + Hslope (εpBar + t)) := div_nonneg hg_nn hden_pos.le
    exact ⟨by rw [returnMapNewtonStep_def]; linarith, by rw [returnMapNewtonStep_def]; linarith⟩
  have hchain : ∀ k : ℕ, 0 ≤ iter k ∧ iter k ≤ iter (k + 1) ∧ iter k ≤ ΔγStar := fun k ↦ by
    induction k with
    | zero => exact ⟨le_rfl, by simpa [iter, returnMapNewtonIter_succ, returnMapNewtonIter_zero]
        using (hstep_bounds 0 ⟨le_rfl, hΔγStar_nn⟩).1, hΔγStar_nn⟩
    | succ k ih =>
      have hk1 : iter (k + 1) ≤ ΔγStar := by
        simpa [iter, returnMapNewtonIter_succ] using (hstep_bounds (iter k) ⟨ih.1, ih.2.2⟩).2
      exact ⟨ih.1.trans ih.2.1, by simpa [iter, returnMapNewtonIter_succ] using
        (hstep_bounds (iter (k + 1)) ⟨ih.1.trans ih.2.1, hk1⟩).1, hk1⟩
  let L := ⨆ k, iter k
  have hL : Tendsto iter atTop (𝓝 L) := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦
    (hchain k).2.1) ⟨ΔγStar, by rintro _ ⟨k, rfl⟩; exact (hchain k).2.2⟩
  have hL_nn : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun k ↦ (hchain k).1)
  have hg_zero : Tendsto (fun k : ℕ ↦ g (iter k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) (by simpa [sub_self] using
      ((hL.comp (tendsto_add_atTop_nat 1)).sub hL).const_mul (3 * μ + Hslope εpBar))
    · rcases (hchain k).2.2.eq_or_lt with heq | hlt
      · rw [heq, hg_root]
      · exact ((strictAntiOn_returnMapResidual svms hμ hε σy (hchain k).1 hΔγStar_nn hlt).trans_eq'
          hg_root).le
    · have hk0 := (hchain k).1
      have hH_le : Hslope (εpBar + iter k) ≤ Hslope εpBar :=
        hH_anti (Set.mem_Ici.mpr le_rfl) (by change εpBar ≤ _; linarith) (by linarith)
      have hden_pos : 0 < 3 * μ + Hslope (εpBar + iter k) := by
        linarith [hH_nn (εpBar + iter k) (by change εpBar ≤ _; linarith)]
      rw [show g (iter k) = (3 * μ + Hslope (εpBar + iter k)) * (iter (k + 1) - iter k) by
        rw [show iter (k + 1) - iter k = g (iter k) / (3 * μ + Hslope (εpBar + iter k)) by
          simp [iter, returnMapNewtonIter_succ, returnMapNewtonStep_def, g],
          mul_div_cancel₀ _ hden_pos.ne']]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hchain k).2.1)
  have hg_cont : Tendsto (fun k : ℕ ↦ g (iter k)) atTop (𝓝 (g L)) :=
    ((continuousOn_returnMapResidual svms μ hε σy).continuousWithinAt hL_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL
        (Eventually.of_forall fun k ↦ (hchain k).1))
  exact ⟨hchain, (strictAntiOn_returnMapResidual svms hμ hε σy).injOn hL_nn hΔγStar_nn
    ((tendsto_nhds_unique hg_cont hg_zero).trans hg_root.symm) ▸ hL⟩
private noncomputable def scaleEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ c * v, map_add' := fun _ _ ↦ by ring
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
      invFun := fun v ↦ c⁻¹ * v, left_inv := fun _ ↦ by simp [hc],
      right_inv := fun _ ↦ by simp [hc] }
@[simp] private lemma scaleEquiv_apply (c : ℝ) (hc : c ≠ 0) (v : ℝ) :
    scaleEquiv c hc v = c * v := rfl
@[simp] private lemma scaleEquiv_symm_apply (c : ℝ) (hc : c ≠ 0) (v : ℝ) :
    (scaleEquiv c hc).symm v = c⁻¹ * v := rfl
/-- **Local quadratic convergence error bound for scalar return-mapping Newton–Raphson** bridged to
`NumericalAnalysis.NonlinearEquations.norm_newtonStep_sub_le`. -/
theorem abs_returnMapNewtonStep_sub_le {svms μ εpBar ΔγStar r : ℝ} {L : ℝ≥0}
    {σy Hslope : ℝ → ℝ} (hμ : 0 < μ) (hroot : returnMapResidual svms μ εpBar σy ΔγStar = 0)
    (hderiv : ∀ y ∈ Metric.closedBall ΔγStar r, HasDerivAt σy (Hslope (εpBar + y)) (εpBar + y))
    (hH_nn : ∀ y ∈ Metric.closedBall ΔγStar r, 0 ≤ Hslope (εpBar + y))
    (hH_lip : LipschitzOnWith L Hslope ((fun y ↦ εpBar + y) '' Metric.closedBall ΔγStar r))
    {Δγ : ℝ} (hΔγ : Δγ ∈ Metric.closedBall ΔγStar r) :
    |returnMapNewtonStep svms μ εpBar σy Hslope Δγ - ΔγStar| ≤
      ((L : ℝ) / (6 * μ)) * |Δγ - ΔγStar| ^ 2 := by
  classical
  let F := returnMapResidual svms μ εpBar σy
  let c : ℝ → ℝ := fun y ↦ if y ∈ Metric.closedBall ΔγStar r then
    -(3 * μ + Hslope (εpBar + y)) else -(3 * μ)
  have hc_ne : ∀ y, c y ≠ 0 := fun y ↦ by
    dsimp only [c]; split_ifs with hy <;> [linarith [hH_nn y hy]; linarith]
  have hc_val : ∀ y ∈ Metric.closedBall ΔγStar r, c y = -(3 * μ + Hslope (εpBar + y)) :=
    fun y hy ↦ by dsimp only [c]; split_ifs; rfl
  let J : ℝ → ℝ ≃L[ℝ] ℝ := fun y ↦ scaleEquiv (c y) (hc_ne y)
  have hF_deriv : ∀ y ∈ Metric.closedBall ΔγStar r, HasFDerivAt F (J y : ℝ →L[ℝ] ℝ) y :=
    fun y hy ↦ by
      have hsub := (by simpa using ((hasDerivAt_id y).const_mul (3 * μ)).const_sub svms :
          HasDerivAt (fun t : ℝ ↦ svms - 3 * μ * t) (-(3 * μ)) y).sub
        ((hderiv y hy).comp y (by simpa using (hasDerivAt_id y).const_add εpBar))
      rw [show -(3 * μ) - Hslope (εpBar + y) * 1 = c y by rw [hc_val y hy]; ring] at hsub
      refine hsub.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp [J]; ring
  have hJ_lip : LipschitzOnWith L (fun y ↦ (J y : ℝ →L[ℝ] ℝ)) (Metric.closedBall ΔγStar r) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg L.coe_nonneg (norm_nonneg _))
        fun v ↦ ?_
      have hval : ((J x : ℝ →L[ℝ] ℝ) - (J y : ℝ →L[ℝ] ℝ)) v =
          (Hslope (εpBar + y) - Hslope (εpBar + x)) * v := by
        change J x v - J y v = _; simp only [J, scaleEquiv_apply, hc_val x hx, hc_val y hy]; ring
      rw [hval, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hl := hH_lip.norm_sub_le (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show |εpBar + y - (εpBar + x)| = ‖x - y‖ by
        rw [Real.norm_eq_abs, abs_sub_comm]; ring_nf] at hl
      calc |Hslope (εpBar + y) - Hslope (εpBar + x)| * |v|
          ≤ ((L : ℝ) * ‖x - y‖) * |v| := mul_le_mul_of_nonneg_right hl (abs_nonneg v)
        _ = (L : ℝ) * ‖x - y‖ * ‖v‖ := by rw [← Real.norm_eq_abs v]
  have hM : ‖((J Δγ).symm : ℝ →L[ℝ] ℝ)‖ ≤ (3 * μ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change |(J Δγ).symm v| ≤ (3 * μ)⁻¹ * |v|
      simp only [J, scaleEquiv_symm_apply, hc_val Δγ hΔγ, abs_mul, abs_inv]
      have hden : 3 * μ ≤ |-(3 * μ + Hslope (εpBar + Δγ))| := by
        rw [abs_neg, abs_of_pos (by linarith [hH_nn Δγ hΔγ])]; linarith [hH_nn Δγ hΔγ]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden) (abs_nonneg v)
  have hstep : returnMapNewtonStep svms μ εpBar σy Hslope Δγ = newtonStep J F Δγ := by
    rw [returnMapNewtonStep_def, newtonStep_eq_sub, sub_eq_add_neg]
    change _ = Δγ + -(scaleEquiv (c Δγ) (hc_ne Δγ)).symm (F Δγ)
    simp only [scaleEquiv_symm_apply, hc_val Δγ hΔγ, F, inv_neg]; ring
  have hnb := norm_newtonStep_sub_le (M := (3 * μ)⁻¹) hroot hF_deriv hJ_lip hΔγ hM
  rw [← hstep, Real.norm_eq_abs, Real.norm_eq_abs] at hnb
  rwa [show (3 * μ)⁻¹ * (L : ℝ) / 2 = (L : ℝ) / (6 * μ) by
    have hμne : μ ≠ 0 := hμ.ne'; field_simp [hμne]; ring] at hnb
end PredictorAndReturnMap

/-! ### 3. Local Bulk Updates, Constitutive Consistency, and J2 Bridge -/

section LocalStateUpdates
/-- Updated deviatoric stress $(1 - 3\mu\Delta\gamma / \sigma_{\mathrm{VMS}}(\sigma_{\mathrm{tr}}))
\mathrm{dev}(\sigma_{\mathrm{tr}})$. -/
def updatedDeviatoricStress (μ Δγ : ℝ) (σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - 3 * μ * Δγ / vonMisesStress σTrial) • Elasticity.deviatoric σTrial
theorem updatedDeviatoricStress_def (μ Δγ : ℝ) (σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedDeviatoricStress μ Δγ σTrial =
      (1 - 3 * μ * Δγ / vonMisesStress σTrial) • Elasticity.deviatoric σTrial := rfl
/-- Zero plastic multiplier leaves the trial deviatoric stress unchanged. -/
@[simp, grind =] theorem updatedDeviatoricStress_zero (μ : ℝ) (σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedDeviatoricStress μ 0 σTrial = Elasticity.deviatoric σTrial := by
  simp [updatedDeviatoricStress_def]
/-- Trace-free property of `updatedDeviatoricStress`. -/
@[simp, grind =] theorem trace_updatedDeviatoricStress (μ Δγ : ℝ)
    (σTrial : Matrix (Fin 3) (Fin 3) ℝ) : (updatedDeviatoricStress μ Δγ σTrial).trace = 0 := by
  rw [updatedDeviatoricStress_def, Matrix.trace_smul, Elasticity.trace_deviatoric, smul_zero]
/-- Updated Cauchy stress $\mathbf{s}_{\mathrm{new}} + p_{\mathrm{hyd}}(\sigma_{\mathrm{tr}}) I$. -/
def updatedStress (μ Δγ : ℝ) (σTrial : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  updatedDeviatoricStress μ Δγ σTrial + hydrostaticStress σTrial • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem updatedStress_def (μ Δγ : ℝ) (σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedStress μ Δγ σTrial = updatedDeviatoricStress μ Δγ σTrial +
      hydrostaticStress σTrial • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
/-- Zero plastic multiplier leaves the trial Cauchy stress unchanged. -/
@[simp, grind =] theorem updatedStress_zero (μ : ℝ) (σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedStress μ 0 σTrial = σTrial := by
  rw [updatedStress_def, updatedDeviatoricStress_zero, ← stress_eq_deviatoric_add_hydrostatic]
/-- Updated elastic strain $\frac{1}{2\mu} \mathbf{s}_{\mathrm{new}} +
\frac{1}{3}\mathrm{tr}(\varepsilon^e_{\mathrm{tr}}) I$. -/
def updatedElasticStrain (μ Δγ : ℝ) (εeTrial σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := (1 / (2 * μ)) • updatedDeviatoricStress μ Δγ σTrial +
  ((1 / 3 : ℝ) * εeTrial.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem updatedElasticStrain_def (μ Δγ : ℝ) (εeTrial σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedElasticStrain μ Δγ εeTrial σTrial = (1 / (2 * μ)) • updatedDeviatoricStress μ Δγ
      σTrial + ((1 / 3 : ℝ) * εeTrial.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
/-- Updated plastic strain $\varepsilon^p_{\mathrm{old}} +
\frac{3\Delta\gamma}{2 \sigma_{\mathrm{VMS}}(\sigma_{\mathrm{tr}})}
\mathrm{dev}(\sigma_{\mathrm{tr}})$. -/
def updatedPlasticStrain (Δγ : ℝ) (εpOld σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  εpOld + ((3 / 2 : ℝ) * Δγ / vonMisesStress σTrial) • Elasticity.deviatoric σTrial
theorem updatedPlasticStrain_def (Δγ : ℝ) (εpOld σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedPlasticStrain Δγ εpOld σTrial =
      εpOld + ((3 / 2 : ℝ) * Δγ / vonMisesStress σTrial) • Elasticity.deviatoric σTrial := rfl
/-- Zero plastic multiplier leaves the plastic strain tensor unchanged. -/
@[simp, grind =] theorem updatedPlasticStrain_zero (εpOld σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedPlasticStrain 0 εpOld σTrial = εpOld := by simp [updatedPlasticStrain_def]
/-- Updated accumulated plastic strain $\overline{\varepsilon}^p + \Delta\gamma$. -/
def updatedAccumPlasticStrain (εpBar Δγ : ℝ) : ℝ := εpBar + Δγ
/-- Volumetric elastic strain preservation across return mapping. -/
@[simp, grind =] theorem trace_updatedElasticStrain (μ Δγ : ℝ)
    (εeTrial σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    (updatedElasticStrain μ Δγ εeTrial σTrial).trace = εeTrial.trace := by
  rw [updatedElasticStrain_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_updatedDeviatoricStress, smul_zero, zero_add, Matrix.trace_one, Fintype.card_fin]
  norm_num; ring
/-- Hydrostatic pressure invariance across return mapping. -/
@[simp, grind =] theorem hydrostaticStress_updatedStress (μ Δγ : ℝ)
    (σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    hydrostaticStress (updatedStress μ Δγ σTrial) = hydrostaticStress σTrial := by
  rw [hydrostaticStress_def, updatedStress_def, Matrix.trace_add, Matrix.trace_smul,
    trace_updatedDeviatoricStress, zero_add, Matrix.trace_one, Fintype.card_fin,
    hydrostaticStress_def]; norm_num; ring
/-- **Consistency Theorem 1 (Hooke consistency)**. -/
theorem hookeStress_updatedElasticStrain_eq (lam : ℝ) {μ Δγ : ℝ} (hμ : μ ≠ 0)
    (εeTrial : Matrix (Fin 3) (Fin 3) ℝ) : Elasticity.hookeStress lam μ
        (updatedElasticStrain μ Δγ εeTrial (Elasticity.hookeStress lam μ εeTrial)) =
      updatedStress μ Δγ (Elasticity.hookeStress lam μ εeTrial) := by
  rw [Elasticity.hookeStress_def, trace_updatedElasticStrain, updatedElasticStrain_def, smul_add,
    smul_smul, smul_smul, mul_one_div, div_self (mul_ne_zero two_ne_zero hμ), one_smul, add_assoc,
    ← add_smul, updatedStress_def, hydrostaticStress_hookeStress, bulkModulus_def]; congr 2; ring
/-- **Consistency Theorem 2a (Plastic incompressibility)**. -/
@[grind =] theorem trace_updatedPlasticStrain_sub (Δγ : ℝ)
    (εpOld σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    (updatedPlasticStrain Δγ εpOld σTrial - εpOld).trace = 0 := by
  rw [updatedPlasticStrain_def, add_sub_cancel_left, Matrix.trace_smul,
    Elasticity.trace_deviatoric, smul_zero]
/-- **Consistency Theorem 2b (Additive total strain preservation)**. -/
theorem updatedElasticStrain_add_updatedPlasticStrain (lam : ℝ) {μ Δγ : ℝ} (hμ : μ ≠ 0)
    (εeTrial εpOld : Matrix (Fin 3) (Fin 3) ℝ) :
    updatedElasticStrain μ Δγ εeTrial (Elasticity.hookeStress lam μ εeTrial) +
        updatedPlasticStrain Δγ εpOld (Elasticity.hookeStress lam μ εeTrial) =
      εeTrial + εpOld := by
  set σTrial := Elasticity.hookeStress lam μ εeTrial
  rw [updatedElasticStrain_def, updatedDeviatoricStress_def, updatedPlasticStrain_def,
    deviatoric_hookeStress lam μ εeTrial, smul_smul, smul_smul, smul_smul,
    show 1 / (2 * μ) * (1 - 3 * μ * Δγ / vonMisesStress σTrial) * (2 * μ) =
      1 - 3 * μ * Δγ / vonMisesStress σTrial by field_simp [hμ], sub_smul, one_smul,
    show (3 / 2 : ℝ) * Δγ / vonMisesStress σTrial * (2 * μ) =
      3 * μ * Δγ / vonMisesStress σTrial by ring]
  have hsplit : εeTrial = Elasticity.deviatoric εeTrial +
      ((1 / 3 : ℝ) * εeTrial.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Elasticity.deviatoric_def, Fintype.card_fin, Nat.cast_ofNat, smul_smul]
    simp only [one_div]; abel
  conv_rhs => arg 1; rw [hsplit]
  abel
/-- **Consistency Theorem 3 (Exact equivalent plastic strain increment)**. -/
theorem sqrt_two_div_three_mul_norm_updatedPlasticStrain_sub {Δγ : ℝ} (hΔγ : 0 ≤ Δγ)
    (εpOld : Matrix (Fin 3) (Fin 3) ℝ) {σTrial : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σTrial.IsSymm) (hsvms : 0 < vonMisesStress σTrial) :
    Real.sqrt (2 / 3 : ℝ) * ‖updatedPlasticStrain Δγ εpOld σTrial - εpOld‖ = Δγ := by
  have hs32 : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_pos : 0 < ‖Elasticity.deviatoric σTrial‖ := by
    nlinarith [vonMisesStress_eq_sqrt_three_div_two_mul_norm_deviatoric hσ]
  rw [updatedPlasticStrain_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hΔγ) hsvms.le),
    vonMisesStress_eq_sqrt_three_div_two_mul_norm_deviatoric hσ]
  have hs23 : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  field_simp [hnorm_pos.ne', hs32.ne']
  rw [show 3 * Real.sqrt (2 / 3) * Δγ =
      2 * (Δγ * (Real.sqrt (3 / 2) * (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)))) by
    rw [show Real.sqrt (3 / 2) * (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) =
      Real.sqrt (3 / 2) * Real.sqrt (3 / 2) * Real.sqrt (2 / 3) by ring,
      Real.mul_self_sqrt (by norm_num)]; ring, hs23, mul_one]; ring
/-- **Consistency Theorem 4a (Exact yield surface stress level)**. -/
theorem vonMisesStress_updatedStress_eq {μ Δγ εpBar : ℝ} (hμ : 0 ≤ μ) (hΔγ : 0 ≤ Δγ)
    {σy : ℝ → ℝ} (hσy : 0 < σy (εpBar + Δγ)) {σTrial : Matrix (Fin 3) (Fin 3) ℝ}
    (hroot : returnMapResidual (vonMisesStress σTrial) μ εpBar σy Δγ = 0) :
    vonMisesStress (updatedStress μ Δγ σTrial) = σy (εpBar + Δγ) := by
  rw [returnMapResidual_apply] at hroot
  have hvms_pos : 0 < vonMisesStress σTrial := by nlinarith
  have hcoeff : 1 - 3 * μ * Δγ / vonMisesStress σTrial =
      σy (εpBar + Δγ) / vonMisesStress σTrial := by field_simp [hvms_pos.ne']; linarith
  have hdev_vms : vonMisesStress (Elasticity.deviatoric σTrial) = vonMisesStress σTrial := by
    rw [deviatoric_eq_sub_hydrostaticStress, sub_eq_add_neg, ← neg_smul,
      vonMisesStress_add_smul_one]
  rw [updatedStress_def, vonMisesStress_add_smul_one, updatedDeviatoricStress_def,
    vonMisesStress_smul, hcoeff, abs_of_pos (div_pos hσy hvms_pos), hdev_vms,
    div_mul_cancel₀ _ hvms_pos.ne']
/-- **Consistency Theorem 4b (Zero yield function after return mapping)**. -/
theorem vonMisesYield_updatedStress_eq_zero {μ Δγ εpBar : ℝ} (hμ : 0 ≤ μ) (hΔγ : 0 ≤ Δγ)
    {σy : ℝ → ℝ} (hσy : 0 < σy (εpBar + Δγ)) {σTrial : Matrix (Fin 3) (Fin 3) ℝ}
    (hroot : returnMapResidual (vonMisesStress σTrial) μ εpBar σy Δγ = 0) :
    vonMisesYield (updatedStress μ Δγ σTrial) (σy (εpBar + Δγ)) = 0 := by
  rw [vonMisesYield_def, vonMisesStress_updatedStress_eq hμ hΔγ hσy hroot, sub_self]
/-- Two-branch hardening return-mapping plastic multiplier. -/
def hardeningReturnMultiplier (μ εpBar : ℝ) (σy : ℝ → ℝ)
    (σTrial : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Elasticity.returnMapMultiplier (fun σ ↦ vonMisesYield σ (σy εpBar)) σTrial
    (returnMapRoot (vonMisesStress σTrial) μ εpBar σy)
/-- Two-branch hardening return-mapping updated Cauchy stress. -/
def hardeningReturnStress (μ εpBar : ℝ) (σy : ℝ → ℝ)
    (σTrial : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.returnMapStress (fun σ ↦ vonMisesYield σ (σy εpBar)) σTrial
    (updatedStress μ (returnMapRoot (vonMisesStress σTrial) μ εpBar σy) σTrial)
/-- Vanishing of `hardeningReturnMultiplier` in the elastically admissible branch. -/
theorem hardeningReturnMultiplier_of_admissible (μ εpBar : ℝ) (σy : ℝ → ℝ)
    {σTrial : Matrix (Fin 3) (Fin 3) ℝ} (h : IsElasticAdmissible σTrial (σy εpBar)) :
    hardeningReturnMultiplier μ εpBar σy σTrial = 0 :=
  Elasticity.returnMapMultiplier_of_nonpos ((isElasticAdmissible_iff _ _).mp h)
/-- Formula for `hardeningReturnMultiplier` in the plastic yielding branch. -/
theorem hardeningReturnMultiplier_of_yielding (μ εpBar : ℝ) (σy : ℝ → ℝ)
    {σTrial : Matrix (Fin 3) (Fin 3) ℝ} (h : IsPlasticYielding σTrial (σy εpBar)) :
    hardeningReturnMultiplier μ εpBar σy σTrial =
      returnMapRoot (vonMisesStress σTrial) μ εpBar σy :=
  Elasticity.returnMapMultiplier_of_pos ((isPlasticYielding_iff _ _).mp h)
/-- Identity of `hardeningReturnStress` and trial stress in the elastically admissible branch. -/
theorem hardeningReturnStress_of_admissible (μ εpBar : ℝ) (σy : ℝ → ℝ)
    {σTrial : Matrix (Fin 3) (Fin 3) ℝ} (h : IsElasticAdmissible σTrial (σy εpBar)) :
    hardeningReturnStress μ εpBar σy σTrial = σTrial :=
  Elasticity.returnMapStress_of_nonpos ((isElasticAdmissible_iff _ _).mp h)
/-- Formula for `hardeningReturnStress` in the plastic yielding branch. -/
theorem hardeningReturnStress_of_yielding (μ εpBar : ℝ) (σy : ℝ → ℝ)
    {σTrial : Matrix (Fin 3) (Fin 3) ℝ} (h : IsPlasticYielding σTrial (σy εpBar)) :
    hardeningReturnStress μ εpBar σy σTrial =
      updatedStress μ (returnMapRoot (vonMisesStress σTrial) μ εpBar σy) σTrial :=
  Elasticity.returnMapStress_of_pos ((isPlasticYielding_iff _ _).mp h)
/-- Full bulk point-state return-mapping update following an elastic predictor state `stTrial`. -/
def updateElastoPlasticPointState (μ : ℝ) (σy : ℝ → ℝ) (stTrial : ElastoPlasticPointState) :
    ElastoPlasticPointState :=
  let Δγ := hardeningReturnMultiplier μ stTrial.accumPlasticStrain σy stTrial.stress
  { disp := stTrial.disp, elasticStrain := updatedElasticStrain μ Δγ stTrial.elasticStrain
      stTrial.stress, plasticStrain := updatedPlasticStrain Δγ stTrial.plasticStrain stTrial.stress,
    accumPlasticStrain := updatedAccumPlasticStrain stTrial.accumPlasticStrain Δγ,
    stress := hardeningReturnStress μ stTrial.accumPlasticStrain σy stTrial.stress }
/-- **Consistency Theorem 4c (Karush–Kuhn–Tucker complementarity)**. -/
theorem isKuhnTuckerPlastic_hardeningReturn {μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [hiso : IsIsotropicHardeningCurve σy] (σTrial : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.IsKuhnTuckerPlastic (hardeningReturnMultiplier μ εpBar σy σTrial)
      (vonMisesYield (hardeningReturnStress μ εpBar σy σTrial)
        (σy (εpBar + hardeningReturnMultiplier μ εpBar σy σTrial))) := by
  by_cases hadm : IsElasticAdmissible σTrial (σy εpBar)
  · rw [hardeningReturnMultiplier_of_admissible μ εpBar σy hadm,
      hardeningReturnStress_of_admissible μ εpBar σy hadm, add_zero,
      Elasticity.isKuhnTuckerPlastic_iff]
    exact ⟨le_rfl, (isElasticAdmissible_iff _ _).mp hadm, zero_mul _⟩
  · have hyield := (not_elasticAdmissible_iff_plasticYielding _ _).mp hadm
    have hlt := (isPlasticYielding_iff_lt_vonMisesStress _ _).mp hyield
    rw [hardeningReturnMultiplier_of_yielding μ εpBar σy hyield,
      hardeningReturnStress_of_yielding μ εpBar σy hyield]
    have hΔγ0 := returnMapRoot_nonneg (svms := vonMisesStress σTrial) (μ := μ) (εpBar := εpBar) σy
    have hΦ0 := vonMisesYield_updatedStress_eq_zero hμ.le hΔγ0
      (hiso.pos_of_nonneg (by linarith)) (returnMapResidual_returnMapRoot hμ hε σy hlt)
    rw [Elasticity.isKuhnTuckerPlastic_iff]; exact ⟨hΔγ0, hΦ0.le, by rw [hΦ0, mul_zero]⟩
private lemma strictComp_of_pos_zero {Δγ Φ : ℝ} (hΔ : 0 < Δγ) (hΦ : Φ = 0) :
    Elasticity.IsStrictPlasticComplementarity Δγ Φ :=
  (Elasticity.isStrictPlasticComplementarity_iff _ _).mpr ⟨hΔ.le, by rw [hΦ, mul_zero],
    ⟨fun _ ↦ hΦ, fun _ ↦ hΔ⟩, ⟨fun h ↦ absurd h hΔ.ne', fun h ↦ absurd h (by rw [hΦ]; simp)⟩⟩
/-- **Consistency Theorem 4d (Strict plastic complementarity away from neutral loading)**. -/
theorem isStrictPlasticComplementarity_hardeningReturn {μ εpBar : ℝ} (hμ : 0 < μ) (hε : 0 ≤ εpBar)
    (σy : ℝ → ℝ) [hiso : IsIsotropicHardeningCurve σy] {σTrial : Matrix (Fin 3) (Fin 3) ℝ}
    (hne : vonMisesYield σTrial (σy εpBar) ≠ 0) :
    Elasticity.IsStrictPlasticComplementarity (hardeningReturnMultiplier μ εpBar σy σTrial)
      (vonMisesYield (hardeningReturnStress μ εpBar σy σTrial)
        (σy (εpBar + hardeningReturnMultiplier μ εpBar σy σTrial))) := by
  by_cases hadm : IsElasticAdmissible σTrial (σy εpBar)
  · have hlt := lt_of_le_of_ne ((isElasticAdmissible_iff _ _).mp hadm) hne
    rw [hardeningReturnMultiplier_of_admissible μ εpBar σy hadm,
      hardeningReturnStress_of_admissible μ εpBar σy hadm, add_zero,
      Elasticity.isStrictPlasticComplementarity_iff]
    exact ⟨le_rfl, zero_mul _, ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hne⟩,
      ⟨fun _ ↦ hlt, fun _ ↦ rfl⟩⟩
  · have hyield := (not_elasticAdmissible_iff_plasticYielding _ _).mp hadm
    have hlt := (isPlasticYielding_iff_lt_vonMisesStress _ _).mp hyield
    rw [hardeningReturnMultiplier_of_yielding μ εpBar σy hyield,
      hardeningReturnStress_of_yielding μ εpBar σy hyield]
    have hΔγpos := returnMapRoot_pos_of_yielding hμ hε σy hlt
    exact strictComp_of_pos_zero hΔγpos (vonMisesYield_updatedStress_eq_zero hμ.le hΔγpos.le
      (hiso.pos_of_nonneg (by linarith)) (returnMapResidual_returnMapRoot hμ hε σy hlt))
private lemma three_div_two_mul_coeff {μ Δγ n s : ℝ} (hs : s ^ 2 = 3 / 2)
    (hn : n ≠ 0) (hsne : s ≠ 0) : 3 * μ * Δγ / (s * n) = 2 * μ * (Δγ * (s / n)) := by
  field_simp [hn, hsne]; rw [hs]; ring
private lemma hooke_trial_eq_j2 (lam μ σy0 : ℝ) {ε εpOld : Matrix (Fin 3) (Fin 3) ℝ}
    (hε : ε.IsSymm) (hεp : εpOld.IsSymm) : Elasticity.hookeStress lam μ (ε - εpOld) =
      Elasticity.j2TrialStress (bulkModulus lam μ) μ ε εpOld ∧
    (Elasticity.hookeStress lam μ (ε - εpOld)).IsSymm ∧
    vonMisesYield (Elasticity.hookeStress lam μ (ε - εpOld)) σy0 =
      Elasticity.j2YieldFunction (Elasticity.j2TrialStress (bulkModulus lam μ) μ ε εpOld) σy0 := by
  have htr : Elasticity.hookeStress lam μ (ε - εpOld) = Elasticity.j2TrialStress
      (bulkModulus lam μ) μ ε εpOld := by rw [Elasticity.j2TrialStress_def,
    applyMatrix_isotropicElasticity_bulkModulus_eq_hookeStress lam μ (hε.sub hεp)]
  have hsym : (Elasticity.hookeStress lam μ (ε - εpOld)).IsSymm :=
    Elasticity.isSymm_hookeStress (hε.sub hεp)
  exact ⟨htr, hsym, by rw [← htr]; exact vonMisesYield_eq_j2YieldFunction hsym σy0⟩
/-- **Consistency Theorem 5a (Plastic multiplier bridge to `Elasticity.j2PlasticMultiplier`)**. -/
theorem hardeningReturnMultiplier_idealHardening_eq_j2PlasticMultiplier
    (lam : ℝ) {μ σy0 εpBar : ℝ} (hμ : 0 < μ) (hεpBar : 0 ≤ εpBar) (hσ : 0 < σy0)
    {ε εpOld : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) (hεp : εpOld.IsSymm) :
    hardeningReturnMultiplier μ εpBar (idealHardening σy0)
        (Elasticity.hookeStress lam μ (ε - εpOld)) =
      Elasticity.j2PlasticMultiplier (bulkModulus lam μ) μ σy0 ε εpOld := by
  have ⟨_, _, hj2⟩ := hooke_trial_eq_j2 lam μ σy0 hε hεp
  rw [Elasticity.j2PlasticMultiplier_def, ← hj2, vonMisesYield_def]
  by_cases hadm : IsElasticAdmissible (Elasticity.hookeStress lam μ (ε - εpOld))
      (idealHardening σy0 εpBar)
  · rw [hardeningReturnMultiplier_of_admissible μ εpBar (idealHardening σy0) hadm,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by simpa [idealHardening_apply] using
        (isElasticAdmissible_iff_vonMisesStress_le _ _).mp hadm) (by positivity))]
  · rw [hardeningReturnMultiplier_of_yielding μ εpBar (idealHardening σy0)
        ((not_elasticAdmissible_iff_plasticYielding _ _).mp hadm),
      returnMapRoot_idealHardening hμ hεpBar hσ]
/-- **Consistency Theorem 5b (Stress update bridge to `Elasticity.j2StressUpdate`)**. -/
theorem hardeningReturnStress_idealHardening_eq_j2StressUpdate
    (lam : ℝ) {μ σy0 εpBar : ℝ} (hμ : 0 < μ) (hεpBar : 0 ≤ εpBar) (hσ : 0 < σy0)
    {ε εpOld : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) (hεp : εpOld.IsSymm) :
    hardeningReturnStress μ εpBar (idealHardening σy0) (Elasticity.hookeStress lam μ (ε - εpOld)) =
      Elasticity.j2StressUpdate (bulkModulus lam μ) μ σy0 ε εpOld := by
  set σTrial := Elasticity.hookeStress lam μ (ε - εpOld)
  have ⟨htr, hsymTrial, hj2⟩ := hooke_trial_eq_j2 lam μ σy0 hε hεp
  by_cases hadm : IsElasticAdmissible σTrial (idealHardening σy0 εpBar)
  · have hnonpos : Elasticity.j2YieldFunction (Elasticity.j2TrialStress (bulkModulus lam μ) μ ε
        εpOld) σy0 ≤ 0 := by
      rw [← hj2]; simpa [idealHardening_apply] using (isElasticAdmissible_iff _ _).mp hadm
    rw [hardeningReturnStress_of_admissible μ εpBar (idealHardening σy0) hadm,
      Elasticity.j2StressUpdate_of_nonpos hμ hnonpos, ← htr]
  · have hyield := (not_elasticAdmissible_iff_plasticYielding _ _).mp hadm
    have hlt : σy0 < vonMisesStress σTrial := by
      simpa [idealHardening_apply] using (isPlasticYielding_iff_lt_vonMisesStress _ _).mp hyield
    have hnorm_pos : 0 < ‖Elasticity.deviatoric σTrial‖ := by
      nlinarith [lt_trans hσ hlt, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2),
        vonMisesStress_eq_sqrt_three_div_two_mul_norm_deviatoric hsymTrial]
    have hmul_eq : max 0 ((vonMisesStress σTrial - σy0) / (3 * μ)) =
        Elasticity.j2PlasticMultiplier (bulkModulus lam μ) μ σy0 ε εpOld := by
      rw [← hardeningReturnMultiplier_idealHardening_eq_j2PlasticMultiplier lam hμ hεpBar hσ hε hεp,
        hardeningReturnMultiplier_of_yielding μ εpBar (idealHardening σy0) hyield,
        returnMapRoot_idealHardening hμ hεpBar hσ]
    rw [hardeningReturnStress_of_yielding μ εpBar (idealHardening σy0) hyield,
      returnMapRoot_idealHardening hμ hεpBar hσ, hmul_eq, updatedStress_def,
      updatedDeviatoricStress_def, sub_smul, one_smul, Elasticity.j2StressUpdate_eq_trial_sub,
      ← htr, Elasticity.j2PlasticStrainInc_def, Elasticity.j2FlowDir_def, ← htr, smul_smul,
      vonMisesStress_eq_sqrt_three_div_two_mul_norm_deviatoric hsymTrial,
      three_div_two_mul_coeff (Real.sq_sqrt (by norm_num)) hnorm_pos.ne'
        (Real.sqrt_pos.mpr (by norm_num)).ne']
    set Δγ := Elasticity.j2PlasticMultiplier (bulkModulus lam μ) μ σy0 ε εpOld
    rw [show Elasticity.deviatoric σTrial - (2 * μ * (Δγ * (Real.sqrt (3 / 2) /
        ‖Elasticity.deviatoric σTrial‖))) • Elasticity.deviatoric σTrial +
        hydrostaticStress σTrial • 1 = (Elasticity.deviatoric σTrial + hydrostaticStress σTrial • 1)
        - (2 * μ * Δγ) • (Real.sqrt (3 / 2) / ‖Elasticity.deviatoric σTrial‖) •
          Elasticity.deviatoric σTrial by rw [smul_smul, ← mul_assoc]; abel,
      ← stress_eq_deviatoric_add_hydrostatic]
/-- **Consistency Theorem 5c (Plastic strain update bridge to `Elasticity.j2PlasticStrainUpdate`)**.
-/
theorem updatedPlasticStrain_idealHardening_eq_j2PlasticStrainUpdate
    (lam : ℝ) {μ σy0 εpBar : ℝ} (hμ : 0 < μ) (hεpBar : 0 ≤ εpBar) (hσ : 0 < σy0)
    {ε εpOld : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) (hεp : εpOld.IsSymm) :
    updatedPlasticStrain (hardeningReturnMultiplier μ εpBar (idealHardening σy0)
          (Elasticity.hookeStress lam μ (ε - εpOld)))
        εpOld (Elasticity.hookeStress lam μ (ε - εpOld)) =
      Elasticity.j2PlasticStrainUpdate (bulkModulus lam μ) μ σy0 ε εpOld := by
  set σTrial := Elasticity.hookeStress lam μ (ε - εpOld)
  have ⟨htr, hsymTrial, _⟩ := hooke_trial_eq_j2 lam μ σy0 hε hεp
  rw [hardeningReturnMultiplier_idealHardening_eq_j2PlasticMultiplier lam hμ hεpBar hσ hε hεp,
    updatedPlasticStrain_def, Elasticity.j2PlasticStrainUpdate_def,
    Elasticity.j2PlasticStrainInc_def, Elasticity.j2FlowDir_def, ← htr]
  by_cases hadm : IsElasticAdmissible σTrial (idealHardening σy0 εpBar)
  · simp [show Elasticity.j2PlasticMultiplier (bulkModulus lam μ) μ σy0 ε εpOld = 0 by
      rw [← hardeningReturnMultiplier_idealHardening_eq_j2PlasticMultiplier lam hμ hεpBar hσ hε hεp]
      exact hardeningReturnMultiplier_of_admissible μ εpBar (idealHardening σy0) hadm]
  · have hyield := (not_elasticAdmissible_iff_plasticYielding _ _).mp hadm
    have hlt : σy0 < vonMisesStress σTrial := by
      simpa [idealHardening_apply] using (isPlasticYielding_iff_lt_vonMisesStress _ _).mp hyield
    have hnorm_pos : 0 < ‖Elasticity.deviatoric σTrial‖ := by
      nlinarith [lt_trans hσ hlt, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2),
        vonMisesStress_eq_sqrt_three_div_two_mul_norm_deviatoric hsymTrial]
    rw [smul_smul, vonMisesStress_eq_sqrt_three_div_two_mul_norm_deviatoric hsymTrial]
    congr 2; field_simp [hnorm_pos.ne',
      (Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt (3 / 2)).ne']
    rw [Real.sq_sqrt (by norm_num)]; ring
end LocalStateUpdates

end Papers.arxiv_2405_04970
end
