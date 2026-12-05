module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hashemitaheri, T. T. Le, T. Khan,
   H. Cherukuri, "Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification of the
   In-process Modal Parameters in Milling", arXiv:2407.10202 (v1),
   https://arxiv.org/abs/2407.10202v1. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2407_10202.AltintasBudakSLD
public import Papers.arxiv_2407_10202.ErrorMetrics
public import Papers.arxiv_2407_10202.ModalFRF
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Moments.SampleMean
import TauCeti.Probability.StrongLaw

/-!
# Deterministic and Monte Carlo Sensitivity Analysis of Stability Lobe Diagrams

This module formalizes deterministic one-at-a-time parameter perturbation, the local quadratic
asymptotic law of Mean Squared Error (MSE) boundary sensitivity, the multivariate uniform
neighborhood probability model, and the Monte Carlo uncertainty quantification estimators from
M. Hashemitaheri, T. T. Le, T. Khan, and H. Cherukuri, *Sensitivity Analysis and Monte Carlo Based
Uncertainty Quantification of the In-process Modal Parameters in Milling* (`arXiv:2407.10202v1`).

For $p \in \mathbb{R}^m$ (`EuclideanSpace ℝ (Fin m)`) and forward stability-boundary map
$b : \mathbb{R}^m \to (\mathrm{Fin}\,n \to \mathbb{R})$, one-at-a-time perturbation sends
$p_j \mapsto (1 + \varepsilon) p_j$ and evaluates $\mathrm{MSE}_{j, \varepsilon}(p)$, whose scaled
limit as $\varepsilon \to 0$ equals $p_j^2 \frac{1}{n} \sum_{i=1}^n (\partial_{p_j} b_i(p))^2$.
Over $\prod_{j=1}^m [(1 - t) p_j, (1 + t) p_j]$ under the product uniform law, continuity of $b$ on
$\{q \mid \forall l,\,0 < q_l\}$ yields unconditional $L^2$ integrability, unbiasedness, exact
$\sigma^2 / N$ mean-square error, strong laws for $\mathrm{meanMSE}_j$ and $\mathrm{stdMSE}_j$, and
recovery of $\mathrm{MSE}_{j, \varepsilon}(p)$ as $t \to 0^+$.

## Main declarations

* `perturbCoord`, `alg1EpsilonGrid`, `exactSensitivityMSE`, `tendsto_exactSensitivityMSE_div_sq`,
  `eventually_exactSensitivityMSE_lt_of_logSens`, `eventually_exactSensitivityMSE_lt_of_abs_lt`:
  relative coordinate perturbation, nine-point grid, deterministic MSE sensitivity, local quadratic
  asymptotic law, and parameter dominance corollaries.
* `paramBox`, `paramBoxPi`, `neighborhoodBoxMeasure`, `isProbabilityMeasure_neighborhoodBoxMeasure`,
  `neighborhoodBoxMeasure_notMem_paramBox_eq_zero`, `integral_eval_neighborhoodBoxMeasure`,
  `variance_eval_neighborhoodBoxMeasure`, `iIndepFun_eval_neighborhoodBoxMeasure`: compact
  parameter box and product uniform probability law.
* `mcSampleMSE`, `mcMeanMSE`, `mcStdMSE`, `popMeanMSE`, `popStdMSE`, `mcPathMeasure`,
  `memLp_two_mcSampleMSE`, `integrable_mcSampleMSE`, `integrable_mcSampleMSE_sq`: Monte Carlo
  estimators and unconditional $L^2$/$L^1$ integrability.
* `integral_mcMeanMSE`, `integral_mcMeanMSE_sub_popMeanMSE_sq`, `ae_tendsto_mcMeanMSE`,
  `ae_tendsto_mcStdMSE`, `tendsto_popMeanMSE_nhdsGT_zero`, `tendsto_popStdMSE_nhdsGT_zero`:
  unbiasedness, $\sigma^2 / N$ rate, strong laws, and $t \to 0^+$ recovery.
* `coordScaledBoundary`, `popMeanMSE_coordScaledBoundary_self`, `table5MeanSensitivity`,
  `table5StdSensitivity`, `continuousOn_mlaeObjective_sldDepthGrid`,
  `ex1PredictedModal_sldDepthGrid_mc_unbiased_and_mse`,
  `ex1PredictedModal_sldDepthGrid_ae_tendsto_mcMeanMSE`,
  `ex1PredictedModal_sldDepthGrid_ae_tendsto_mcStdMSE`: closed-form Jensen amplification
  benchmark, `ex1PredictedModal` and `sldDepthGrid` instantiations, and Table 5 dominance bounds.

## Source correspondence

* `arXiv:2407.10202v1`, Section 3.2 and Algorithm 1
  (`\label{alg:1}`, lines 334–368): `perturbCoord`, `alg1EpsilonGrid`, `exactSensitivityMSE`,
  `tendsto_exactSensitivityMSE_div_sq`, `eventually_exactSensitivityMSE_lt_of_logSens`,
  `eventually_exactSensitivityMSE_lt_of_abs_lt`.
* `arXiv:2407.10202v1`, Section 3.2 and Algorithm 2
  (`\label{alg:2}`, lines 370–406): `paramBox`, `paramBoxPi`, `neighborhoodBoxMeasure`,
  `mcSampleMSE`, `mcMeanMSE`, `mcStdMSE`, `popMeanMSE`, `popStdMSE`, `mcPathMeasure`,
  `integral_mcMeanMSE`, `integral_mcMeanMSE_sub_popMeanMSE_sq`, `ae_tendsto_mcMeanMSE`,
  `ae_tendsto_mcStdMSE`, `tendsto_popMeanMSE_nhdsGT_zero`.
* `arXiv:2407.10202v1`, Table 5 (`\label{tab:MC}`, lines 410–423) & end-to-end SLD pipeline:
  `ex1PredictedModal_coords_pos`, `isPhysical_of_mem_ex1PredictedModal_paramBox`,
  `table5MeanSensitivity`, `table5StdSensitivity`, `table5_naturalFreq_mean_dominance`,
  `table5_naturalFreq_std_dominance`, `continuousOn_mlaeObjective_sldDepthGrid`,
  `ex1PredictedModal_sldDepthGrid_mc_unbiased_and_mse`,
  `ex1PredictedModal_sldDepthGrid_ae_tendsto_mcMeanMSE`,
  `ex1PredictedModal_sldDepthGrid_ae_tendsto_mcStdMSE`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2407_10202

/-! ### One-at-a-Time Relative Parameter Perturbation and Algorithm 1 -/

section PerturbCoord
variable {m : ℕ}

/-- One-at-a-time relative coordinate perturbation sending coordinate $j$ of $p \in \mathbb{R}^m$
to $(1 + \varepsilon) p_j$ and leaving every coordinate $l \ne j$ unchanged. -/
noncomputable def perturbCoord (j : Fin m) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  p + (ε * p j) • EuclideanSpace.single j 1
theorem perturbCoord_def (j : Fin m) (ε : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    perturbCoord j ε p = p + (ε * p j) • EuclideanSpace.single j 1 := rfl

/-- Pointwise coordinate formula for `perturbCoord`. -/
theorem perturbCoord_apply (j l : Fin m) (ε : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    perturbCoord j ε p l = if l = j then (1 + ε) * p j else p l := by
  rw [perturbCoord_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

@[simp, grind =] theorem perturbCoord_apply_self (j : Fin m) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : perturbCoord j ε p j = (1 + ε) * p j := by
  simp [perturbCoord_apply]
/-- Coordinates $l \ne j$ are invariant under `perturbCoord j ε`. -/
theorem perturbCoord_apply_of_ne {j l : Fin m} (h : l ≠ j) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : perturbCoord j ε p l = p l := by simp [perturbCoord_apply, h]
@[simp, grind =] theorem perturbCoord_zero (j : Fin m) (p : EuclideanSpace ℝ (Fin m)) :
    perturbCoord j 0 p = p := by simp [perturbCoord_def]
@[simp, grind =] theorem perturbCoord_zero_vec (j : Fin m) (ε : ℝ) :
    perturbCoord j ε (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp [perturbCoord_def]
@[simp, grind =] theorem perturbCoord_sub_self (j : Fin m) (ε : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    perturbCoord j ε p - p = (ε * p j) • EuclideanSpace.single j 1 := add_sub_cancel_left p _
/-- Euclidean $L^2$ displacement norm `‖perturbCoord j ε p - p‖ = |ε * p j|`. -/
theorem norm_perturbCoord_sub_self (j : Fin m) (ε : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    ‖perturbCoord j ε p - p‖ = |ε * p j| := by
  rw [perturbCoord_sub_self, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

/-- Scalar unit-scaling equivariance of `perturbCoord`. -/
theorem perturbCoord_smul (j : Fin m) (ε c : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    perturbCoord j ε (c • p) = c • perturbCoord j ε p := by
  ext l; by_cases h : l = j
  · subst h; simp only [perturbCoord_apply_self, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [perturbCoord_apply_of_ne h]
/-- Commutativity of relative perturbations across arbitrary coordinates $j_1, j_2$. -/
theorem perturbCoord_comm (j₁ j₂ : Fin m) (ε₁ ε₂ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    perturbCoord j₁ ε₁ (perturbCoord j₂ ε₂ p) = perturbCoord j₂ ε₂ (perturbCoord j₁ ε₁ p) := by
  ext l; by_cases h1 : l = j₁ <;> by_cases h2 : l = j₂
  · subst h1; subst h2; simp only [perturbCoord_apply_self]; ring
  · subst h1; simp only [perturbCoord_apply_self, perturbCoord_apply_of_ne h2]
  · subst h2; simp only [perturbCoord_apply_self, perturbCoord_apply_of_ne h1]
  · simp only [perturbCoord_apply_of_ne h1, perturbCoord_apply_of_ne h2]
/-- Multiplicative composition of two relative perturbations along the same coordinate $j$. -/
theorem perturbCoord_perturbCoord_same (j : Fin m) (ε₁ ε₂ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    perturbCoord j ε₂ (perturbCoord j ε₁ p) = perturbCoord j (ε₁ + ε₂ + ε₁ * ε₂) p := by
  ext l; by_cases h : l = j
  · subst h; simp only [perturbCoord_apply_self]; ring
  · simp [perturbCoord_apply_of_ne h]
/-- Positive-orthant preservation under `perturbCoord j ε` for $\varepsilon > -1$. -/
theorem perturbCoord_pos {j : Fin m} {ε : ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hε : -1 < ε) (hp : ∀ l : Fin m, 0 < p l) (l : Fin m) : 0 < perturbCoord j ε p l := by
  by_cases h : l = j
  · subst h; rw [perturbCoord_apply_self]; exact mul_pos (by linarith) (hp l)
  · rw [perturbCoord_apply_of_ne h]; exact hp l
/-- Continuity of `p ↦ perturbCoord j ε p` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_perturbCoord (j : Fin m) (ε : ℝ) :
    Continuous (perturbCoord j ε : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  rw [show (perturbCoord j ε : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      fun p ↦ p + (ε * p j) • EuclideanSpace.single j 1 from rfl]
  exact continuous_id.add ((continuous_const.mul (PiLp.continuous_apply 2 _ j)).smul
    continuous_const)

end PerturbCoord

/-- Perturbing coordinate `0` ($f_n$) of `modalModeEquiv m` equals `scaleNaturalFreq (1 + ε)`. -/
theorem modalModeEquiv_symm_perturbCoord_zero (ε : ℝ) (m : ModalMode) :
    modalModeEquiv.symm (perturbCoord 0 ε (modalModeEquiv m)) = m.scaleNaturalFreq (1 + ε) := by
  ext <;> simp [perturbCoord_apply]

/-- Perturbing coordinate `1` ($k$) of `modalModeEquiv m` equals `scaleStiffness (1 + ε)`. -/
theorem modalModeEquiv_symm_perturbCoord_one (ε : ℝ) (m : ModalMode) :
    modalModeEquiv.symm (perturbCoord 1 ε (modalModeEquiv m)) = m.scaleStiffness (1 + ε) := by
  ext <;> simp [perturbCoord_apply]

/-- Nine-point relative perturbation grid $\{-0.20, -0.15, \dots, +0.20\}$ with step $0.05$. -/
def alg1EpsilonGrid : Fin 9 → ℝ := fun k ↦ -0.20 + 0.05 * (k : ℝ)
theorem alg1EpsilonGrid_def (k : Fin 9) : alg1EpsilonGrid k = -0.20 + 0.05 * (k : ℝ) := rfl
@[simp, grind =] theorem alg1EpsilonGrid_zero : alg1EpsilonGrid 0 = -1 / 5 := by
  rw [alg1EpsilonGrid_def]; norm_num
@[simp, grind =] theorem alg1EpsilonGrid_four : alg1EpsilonGrid 4 = 0 := by
  rw [alg1EpsilonGrid_def]; norm_num
@[simp, grind =] theorem alg1EpsilonGrid_eight : alg1EpsilonGrid 8 = 1 / 5 := by
  rw [alg1EpsilonGrid_def]; norm_num

/-- Reflection antisymmetry of `alg1EpsilonGrid` under order reversal `Fin.rev`. -/
theorem alg1EpsilonGrid_rev (k : Fin 9) : alg1EpsilonGrid k.rev = -alg1EpsilonGrid k := by
  fin_cases k <;> simp only [alg1EpsilonGrid_def] <;> norm_num

/-- Strict monotonicity of `alg1EpsilonGrid`. -/
theorem strictMono_alg1EpsilonGrid : StrictMono alg1EpsilonGrid := fun a b hab ↦ by
  rw [alg1EpsilonGrid_def, alg1EpsilonGrid_def]
  linarith [show (a : ℝ) < (b : ℝ) from Nat.cast_lt.mpr hab]

/-- Every point of `alg1EpsilonGrid` lies in $[-1/5, 1/5]$. -/
theorem alg1EpsilonGrid_mem_Icc (k : Fin 9) :
    alg1EpsilonGrid k ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast Fin.is_le k
  rw [alg1EpsilonGrid_def]; exact ⟨by linarith, by linarith⟩
/-- Every point of `alg1EpsilonGrid` lies in $[-1/4, 1/4]$. -/
theorem alg1EpsilonGrid_mem_Icc_quarter (k : Fin 9) :
    alg1EpsilonGrid k ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
  ⟨by linarith [(alg1EpsilonGrid_mem_Icc k).1], by linarith [(alg1EpsilonGrid_mem_Icc k).2]⟩
/-- Every grid ratio `alg1EpsilonGrid k` satisfies $-1 < \varepsilon$. -/
theorem neg_one_lt_alg1EpsilonGrid (k : Fin 9) : -1 < alg1EpsilonGrid k := by
  linarith [(alg1EpsilonGrid_mem_Icc k).1]

/-! ### Deterministic Sensitivity Metric and Local Quadratic Asymptotic Law -/

section DeterministicSensitivity
variable {m n : ℕ}

/-- Deterministic one-at-a-time MSE boundary sensitivity $\mathrm{MSE}_{j, \varepsilon}(p)$
comparing `bModel p` against `bModel (perturbCoord j ε p)`. -/
noncomputable def exactSensitivityMSE (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (j : Fin m) (ε : ℝ) : ℝ :=
  mseError (bModel p) (bModel (perturbCoord j ε p))
theorem exactSensitivityMSE_def (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (j : Fin m) (ε : ℝ) :
    exactSensitivityMSE bModel p j ε = mseError (bModel p) (bModel (perturbCoord j ε p)) := rfl
/-- Nonnegativity of `exactSensitivityMSE`. -/
theorem exactSensitivityMSE_nonneg (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (j : Fin m) (ε : ℝ) : 0 ≤ exactSensitivityMSE bModel p j ε :=
  mseError_nonneg (bModel p) (bModel (perturbCoord j ε p))
@[simp, grind =] theorem exactSensitivityMSE_zero (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (j : Fin m) : exactSensitivityMSE bModel p j 0 = 0 := by
  rw [exactSensitivityMSE_def, perturbCoord_zero, mseError_self]

/-- For `0 < n`, `exactSensitivityMSE` vanishes iff all $n$ predicted depths remain unchanged. -/
theorem exactSensitivityMSE_eq_zero_iff (hn : 0 < n) (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (j : Fin m) (ε : ℝ) :
    exactSensitivityMSE bModel p j ε = 0 ↔ bModel p = bModel (perturbCoord j ε p) :=
  mseError_eq_zero_iff hn (bModel p) (bModel (perturbCoord j ε p))

/-- Perturbation stability of `mlaeObjective` bounded via `exactSensitivityMSE` for `0 < n`. -/
theorem abs_mlaeObjective_perturbCoord_sub_le (hn : 0 < n)
    (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (bExp : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (j : Fin m) (ε : ℝ) :
    |mlaeObjective bModel bExp (perturbCoord j ε p) - mlaeObjective bModel bExp p| ≤
      Real.log (1 + Real.sqrt (exactSensitivityMSE bModel p j ε)) := by
  rw [mlaeObjective_apply, mlaeObjective_apply, exactSensitivityMSE_def]
  exact (abs_mlaeError_sub_le bExp (bModel (perturbCoord j ε p)) (bModel p)).trans
    ((mlaeError_comm (bModel (perturbCoord j ε p)) (bModel p)).le.trans
      (mlaeError_le_log_one_add_sqrt_mseError hn (bModel p) (bModel (perturbCoord j ε p))))

/-- Continuity of `p ↦ exactSensitivityMSE bModel p j ε` on `{q | ∀ l, 0 < q l}` whenever
`-1 < ε` and `bModel` is continuous on `{q | ∀ l, 0 < q l}`. -/
theorem continuousOn_exactSensitivityMSE {bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ} {ε : ℝ}
    (hε : -1 < ε) (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l})
    (j : Fin m) : ContinuousOn (fun p ↦ exactSensitivityMSE bModel p j ε)
      {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l} := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {q | ∀ l : Fin m, 0 < q l}
  have hpert : ContinuousOn (bModel ∘ perturbCoord j ε) S :=
    hb.comp (continuous_perturbCoord j ε).continuousOn fun _ hq l ↦ perturbCoord_pos hε hq l
  change ContinuousOn ((fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ mseError z.1 z.2) ∘
    fun p ↦ (bModel p, (bModel ∘ perturbCoord j ε) p)) S
  exact continuous_mseError.comp_continuousOn (hb.prodMk hpert)

private lemma hasDerivAt_perturbCoord_zero (j : Fin m) (p : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun ε : ℝ ↦ perturbCoord j ε p) ((p j) • EuclideanSpace.single j (1 : ℝ)) 0 := by
  have hmul : HasDerivAt (fun ε : ℝ ↦ ε * p j) (p j) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (p j)
  simpa [perturbCoord_def] using (hmul.smul_const (EuclideanSpace.single j (1 : ℝ))).const_add p

/-- **Exact Local Quadratic Asymptotic Law for One-at-a-Time MSE Sensitivity.**
If each depth component `q ↦ bModel q i` has Fréchet derivative `f' i` at `p`, then as
$\varepsilon \to 0$ in $\mathcal{N}_{\ne 0}(0)$, $\mathrm{MSE}_{j, \varepsilon}(p) / \varepsilon^2$
converges to $p_j^2 \cdot \frac{1}{n} \sum_{i=1}^n (\partial_{p_j} b_i(p))^2$. -/
theorem tendsto_exactSensitivityMSE_div_sq {bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
    {f' : Fin n → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i : Fin n, HasFDerivAt (fun q ↦ bModel q i) (f' i) p) (j : Fin m) :
    Tendsto (fun ε : ℝ ↦ exactSensitivityMSE bModel p j ε / ε ^ 2) (𝓝[≠] 0)
      (𝓝 ((p j) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (f' i (EuclideanSpace.single j 1)) ^ 2))) := by
  have hcoord : ∀ i : Fin n,
      Tendsto (fun ε : ℝ ↦ ((bModel p i - bModel (perturbCoord j ε p) i) / ε) ^ 2) (𝓝[≠] 0)
        (𝓝 ((p j) ^ 2 * (f' i (EuclideanSpace.single j 1)) ^ 2)) := fun i ↦ by
    have h0 : HasFDerivAt (fun q ↦ bModel q i) (f' i) (perturbCoord j 0 p) := by
      simpa only [perturbCoord_zero] using hf i
    have hsl := (h0.comp_hasDerivAt 0 (hasDerivAt_perturbCoord_zero j p)).tendsto_slope_zero.neg
    rw [map_smul, smul_eq_mul] at hsl
    have hneg : Tendsto (fun ε : ℝ ↦ (bModel p i - bModel (perturbCoord j ε p) i) / ε)
        (𝓝[≠] 0) (𝓝 (-(p j * f' i (EuclideanSpace.single j 1)))) :=
      hsl.congr fun ε ↦ by
        simp only [Function.comp_apply, zero_add, perturbCoord_zero, smul_eq_mul, div_eq_inv_mul]
        ring
    convert hneg.pow 2 using 2; ring
  have hsum : Tendsto
      (fun ε : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((bModel p i - bModel (perturbCoord j ε p) i) / ε) ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((p j) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (f' i (EuclideanSpace.single j 1)) ^ 2))) := by
    simpa only [← Finset.mul_sum, mul_left_comm ((n : ℝ)⁻¹) ((p j) ^ 2)] using
      (tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul (n : ℝ)⁻¹
  refine hsum.congr fun ε ↦ ?_
  rw [exactSensitivityMSE_def, mseError_def, mul_div_assoc, Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ div_pow _ _ 2

/-- Asymptotic parameter dominance from strictly larger mean-square logarithmic sensitivity. -/
theorem eventually_exactSensitivityMSE_lt_of_logSens {bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
    {f' : Fin n → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i : Fin n, HasFDerivAt (fun q ↦ bModel q i) (f' i) p) {j₁ j₂ : Fin m} {K : ℝ}
    (hdom : K ^ 2 * ((p j₂) ^ 2 *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (f' i (EuclideanSpace.single j₂ 1)) ^ 2)) <
      (p j₁) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (f' i (EuclideanSpace.single j₁ 1)) ^ 2)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      K ^ 2 * exactSensitivityMSE bModel p j₂ ε < exactSensitivityMSE bModel p j₁ ε := by
  have ht1 := tendsto_exactSensitivityMSE_div_sq hf j₁
  have ht2 := (tendsto_exactSensitivityMSE_div_sq hf j₂).const_mul (K ^ 2)
  have hlt := (tendsto_order.mp (ht2.sub ht1)).2 0 (sub_neg.mpr hdom) |>.mono fun _ h ↦ sub_neg.mp h
  filter_upwards [hlt, self_mem_nhdsWithin] with ε hε_lt hε_ne
  rw [Set.mem_compl_singleton_iff] at hε_ne
  rwa [← mul_div_assoc, div_lt_div_iff_of_pos_right (sq_pos_of_ne_zero hε_ne)] at hε_lt

/-- Pointwise logarithmic sensitivity dominance corollary for `0 < n` and `0 ≤ K`. -/
theorem eventually_exactSensitivityMSE_lt_of_abs_lt (hn : 0 < n)
    {bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
    {f' : Fin n → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i : Fin n, HasFDerivAt (fun q ↦ bModel q i) (f' i) p) {j₁ j₂ : Fin m} {K : ℝ}
    (hK : 0 ≤ K) (hdom : ∀ i : Fin n,
      K * |p j₂ * f' i (EuclideanSpace.single j₂ 1)| <
        |p j₁ * f' i (EuclideanSpace.single j₁ 1)|) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      K ^ 2 * exactSensitivityMSE bModel p j₂ ε < exactSensitivityMSE bModel p j₁ ε := by
  apply eventually_exactSensitivityMSE_lt_of_logSens hf
  have hpt : ∀ i : Fin n, K ^ 2 * ((p j₂) ^ 2 * (f' i (EuclideanSpace.single j₂ 1)) ^ 2) <
      (p j₁) ^ 2 * (f' i (EuclideanSpace.single j₁ 1)) ^ 2 := fun i ↦ by
    have hi : (K * |p j₂ * f' i (EuclideanSpace.single j₂ 1)|) ^ 2 <
        (p j₁ * f' i (EuclideanSpace.single j₁ 1)) ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg (mul_nonneg hK (abs_nonneg _))]; exact hdom i
    calc
      K ^ 2 * ((p j₂) ^ 2 * (f' i (EuclideanSpace.single j₂ 1)) ^ 2)
          = (K * |p j₂ * f' i (EuclideanSpace.single j₂ 1)|) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
      _ < (p j₁ * f' i (EuclideanSpace.single j₁ 1)) ^ 2 := hi
      _ = (p j₁) ^ 2 * (f' i (EuclideanSpace.single j₁ 1)) ^ 2 := mul_pow _ _ 2
  have hsum := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun i _ ↦ hpt i
  simpa only [← Finset.mul_sum, ← mul_assoc, mul_left_comm ((n : ℝ)⁻¹)] using
    mul_lt_mul_of_pos_left hsum (inv_pos.mpr (Nat.cast_pos.mpr hn))

end DeterministicSensitivity

/-! ### Uniform Parameter Neighborhood Box and Product Probability Measure -/

section NeighborhoodBox
variable {m : ℕ}

/-- Closed relative uncertainty hyperrectangle $\prod_{j=1}^m [(1 - t) p_j, (1 + t) p_j]$ in
`EuclideanSpace ℝ (Fin m)`. -/
def paramBox (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {q | ∀ j : Fin m, q j ∈ Set.Icc ((1 - t) * p j) ((1 + t) * p j)}
theorem paramBox_def (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    paramBox p t = {q | ∀ j : Fin m, q j ∈ Set.Icc ((1 - t) * p j) ((1 + t) * p j)} := rfl
@[simp, grind =] theorem mem_paramBox_iff (p : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin m)) :
    q ∈ paramBox p t ↔ ∀ j : Fin m, q j ∈ Set.Icc ((1 - t) * p j) ((1 + t) * p j) := Iff.rfl

/-- Coordinate-space relative uncertainty hyperrectangle in `Fin m → ℝ`. -/
def paramBoxPi (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ j : Fin m, x j ∈ Set.Icc ((1 - t) * p j) ((1 + t) * p j)}
theorem paramBoxPi_def (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    paramBoxPi p t = {x | ∀ j : Fin m, x j ∈ Set.Icc ((1 - t) * p j) ((1 + t) * p j)} := rfl
@[simp, grind =] theorem mem_paramBoxPi_iff (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) (x : Fin m → ℝ) :
    x ∈ paramBoxPi p t ↔ ∀ j : Fin m, x j ∈ Set.Icc ((1 - t) * p j) ((1 + t) * p j) := Iff.rfl
/-- Membership of `WithLp.toLp 2 x` in `paramBox p t` coincides with `x ∈ paramBoxPi p t`. -/
@[grind =] theorem toLp_mem_paramBox_iff (p : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (x : Fin m → ℝ) : WithLp.toLp 2 x ∈ paramBox p t ↔ x ∈ paramBoxPi p t := Iff.rfl

/-- Representation of `paramBoxPi p t` as `Set.univ.pi` of closed intervals. -/
theorem paramBoxPi_eq_univ_pi (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    paramBoxPi p t = Set.univ.pi fun j : Fin m ↦ Set.Icc ((1 - t) * p j) ((1 + t) * p j) := by
  ext x; simp only [paramBoxPi_def, Set.mem_ofPred_eq, Set.mem_univ_pi]
/-- Compactness of `paramBoxPi p t`. -/
theorem isCompact_paramBoxPi (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) : IsCompact (paramBoxPi p t) :=
  paramBoxPi_eq_univ_pi p t ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
/-- Borel measurability of `paramBoxPi p t`. -/
theorem measurableSet_paramBoxPi (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    MeasurableSet (paramBoxPi p t) := (isCompact_paramBoxPi p t).isClosed.measurableSet

/-- Compactness of the Euclidean parameter hyperrectangle `paramBox p t`. -/
theorem isCompact_paramBox (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) : IsCompact (paramBox p t) := by
  have himg : paramBox p t = WithLp.toLp 2 '' paramBoxPi p t := by
    ext q; exact ⟨fun hq ↦ ⟨WithLp.ofLp q, hq, rfl⟩, fun ⟨x, hx, hxq⟩ ↦ hxq ▸ hx⟩
  exact himg ▸ (isCompact_paramBoxPi p t).image (PiLp.continuous_toLp 2 _)

/-- The nominal vector $p$ belongs to `paramBox p t` whenever $0 \le t$ and $0 \le p_j$. -/
theorem self_mem_paramBox {p : EuclideanSpace ℝ (Fin m)} {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ j : Fin m, 0 ≤ p j) : p ∈ paramBox p t :=
  fun j ↦ ⟨by nlinarith [hp j], by nlinarith [hp j]⟩

/-- Positive-orthant containment: whenever $t < 1$ and $p_j > 0$, every $q \in \mathrm{paramBox}$
has strictly positive coordinates. -/
theorem paramBox_pos {p q : EuclideanSpace ℝ (Fin m)} {t : ℝ} (ht : t < 1)
    (hp : ∀ j : Fin m, 0 < p j) (hq : q ∈ paramBox p t) (j : Fin m) : 0 < q j :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr ht) (hp j)) (hq j).1

/-- Euclidean $L^2$ radius bound `‖q - p‖ ≤ t * ‖p‖` on `paramBox p t` for $t, p_j \ge 0$. -/
theorem norm_sub_le_of_mem_paramBox {p q : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (ht : 0 ≤ t) (hp : ∀ j : Fin m, 0 ≤ p j) (hq : q ∈ paramBox p t) : ‖q - p‖ ≤ t * ‖p‖ := by
  have hcoord : ∀ j : Fin m, ‖q j - p j‖ ^ 2 ≤ (t * p j) ^ 2 := fun j ↦ by
    rw [Real.norm_eq_abs]
    have habs : |q j - p j| ≤ t * p j := abs_le.mpr ⟨by linarith [(hq j).1], by linarith [(hq j).2]⟩
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (mul_nonneg ht (hp j))])
  have hsum : ‖q - p‖ ^ 2 ≤ (t * ‖p‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, mul_pow] using hcoord j
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg ht (norm_nonneg p)) (by simpa only [sq] using hsum)

/-- Product uniform probability law $\bigotimes_{j=1}^m \mathrm{Uniform}((1 - t) p_j, (1 + t) p_j)$
on `Fin m → ℝ` governing Monte Carlo parameter draws around $p$ with neighborhood width $t$. -/
noncomputable def neighborhoodBoxMeasure (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Measure (Fin m → ℝ) :=
  Measure.pi fun j : Fin m ↦ TauCeti.Probability.uniformMeasure ((1 - t) * p j) ((1 + t) * p j)
theorem neighborhoodBoxMeasure_def (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    neighborhoodBoxMeasure p t = Measure.pi fun j : Fin m ↦
      TauCeti.Probability.uniformMeasure ((1 - t) * p j) ((1 + t) * p j) := rfl
/-- `neighborhoodBoxMeasure p t` is always a finite measure. -/
instance isFiniteMeasure_neighborhoodBoxMeasure (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    IsFiniteMeasure (neighborhoodBoxMeasure p t) := by
  rw [neighborhoodBoxMeasure_def]; infer_instance

private lemma lower_lt_upper {c t : ℝ} (ht : 0 < t) (hc : 0 < c) : (1 - t) * c < (1 + t) * c := by
  nlinarith

/-- For $0 < t$ and $p_j > 0$, `neighborhoodBoxMeasure p t` is a probability measure. -/
theorem isProbabilityMeasure_neighborhoodBoxMeasure {p : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (ht : 0 < t) (hp : ∀ j : Fin m, 0 < p j) :
    IsProbabilityMeasure (neighborhoodBoxMeasure p t) := by
  rw [neighborhoodBoxMeasure_def]
  have hcoord : ∀ j : Fin m, IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure ((1 - t) * p j) ((1 + t) * p j)) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (lower_lt_upper ht (hp j))
  infer_instance

/-- Almost every draw under `neighborhoodBoxMeasure p t` belongs to `paramBoxPi p t`. -/
theorem ae_mem_paramBoxPi_neighborhoodBoxMeasure (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ∀ᵐ x ∂(neighborhoodBoxMeasure p t), x ∈ paramBoxPi p t := by
  rw [neighborhoodBoxMeasure_def]
  exact ae_all_iff.mpr fun j ↦ ((Measure.tendsto_eval_ae_ae (i := j)).eventually
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure).mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx

/-- Support concentration: `neighborhoodBoxMeasure p t` assigns zero mass outside `paramBox p t`. -/
theorem neighborhoodBoxMeasure_notMem_paramBox_eq_zero (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    neighborhoodBoxMeasure p t {x : Fin m → ℝ | WithLp.toLp 2 x ∉ paramBox p t} = 0 :=
  ae_iff.mp ((ae_mem_paramBoxPi_neighborhoodBoxMeasure p t).mono fun _ hx ↦ hx)

/-- Marginal measure preservation of coordinate $j$ onto its uniform interval marginal. -/
theorem measurePreserving_eval_neighborhoodBoxMeasure {p : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (ht : 0 < t) (hp : ∀ l : Fin m, 0 < p l) (j : Fin m) :
    MeasurePreserving (Function.eval j) (neighborhoodBoxMeasure p t)
      (TauCeti.Probability.uniformMeasure ((1 - t) * p j) ((1 + t) * p j)) := by
  rw [neighborhoodBoxMeasure_def]
  have hcoord : ∀ l : Fin m, IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure ((1 - t) * p l) ((1 + t) * p l)) :=
    fun l ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (lower_lt_upper ht (hp l))
  exact MeasureTheory.measurePreserving_eval _ j

/-- Exact coordinate expectation under `neighborhoodBoxMeasure p t`: $\mathbb{E}[X_j] = p_j$. -/
theorem integral_eval_neighborhoodBoxMeasure {p : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (ht : 0 < t) (hp : ∀ l : Fin m, 0 < p l) (j : Fin m) :
    ∫ x, x j ∂(neighborhoodBoxMeasure p t) = p j := by
  have hmp := measurePreserving_eval_neighborhoodBoxMeasure ht hp j
  have hmap : ∫ x, x j ∂(neighborhoodBoxMeasure p t) =
      ∫ y, y ∂(TauCeti.Probability.uniformMeasure ((1 - t) * p j) ((1 + t) * p j)) :=
    (integral_map (φ := fun x : Fin m → ℝ ↦ x j) (f := fun y : ℝ ↦ y)
      (measurable_pi_apply j).aemeasurable measurable_id'.aestronglyMeasurable).symm.trans
      (by rw [show (fun x : Fin m → ℝ ↦ x j) = Function.eval j from rfl, hmp.map_eq])
  rw [hmap, TauCeti.Probability.integral_id_uniformMeasure (lower_lt_upper ht (hp j))]; ring

/-- Exact coordinate variance `(t * p j) ^ 2 / 3` under `neighborhoodBoxMeasure p t`. -/
theorem variance_eval_neighborhoodBoxMeasure {p : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (ht : 0 < t) (hp : ∀ l : Fin m, 0 < p l) (j : Fin m) :
    variance (fun x : Fin m → ℝ ↦ x j) (neighborhoodBoxMeasure p t) = (t * p j) ^ 2 / 3 := by
  have hmp := measurePreserving_eval_neighborhoodBoxMeasure ht hp j
  simpa only [id_eq] using (hmp.variance_fun_comp (f := id) measurable_id.aemeasurable).trans <| by
    rw [TauCeti.Probability.variance_id_uniformMeasure (lower_lt_upper ht (hp j))]; ring

/-- Mutual independence of all $m$ parameter coordinates under `neighborhoodBoxMeasure p t`. -/
theorem iIndepFun_eval_neighborhoodBoxMeasure {p : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (ht : 0 < t) (hp : ∀ l : Fin m, 0 < p l) :
    iIndepFun (fun j (x : Fin m → ℝ) ↦ x j) (neighborhoodBoxMeasure p t) := by
  rw [neighborhoodBoxMeasure_def]
  have hcoord : ∀ l : Fin m, IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure ((1 - t) * p l) ((1 + t) * p l)) :=
    fun l ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (lower_lt_upper ht (hp l))
  exact iIndepFun_pi (X := fun _ : Fin m ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id.aemeasurable

end NeighborhoodBox

/-! ### Monte Carlo Sensitivity Estimators and Unconditional $L^2$ Integrability -/

section MonteCarloEstimators
variable {m n : ℕ}

/-- Single-path Monte Carlo MSE sensitivity random variable $\mathrm{MSE}_{j, \mathrm{path}}(x)$. -/
noncomputable def mcSampleMSE (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ) (j : Fin m)
    (x : Fin m → ℝ) : ℝ := exactSensitivityMSE bModel (WithLp.toLp 2 x) j ε
theorem mcSampleMSE_def (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ) (j : Fin m)
    (x : Fin m → ℝ) : mcSampleMSE bModel ε j x = exactSensitivityMSE bModel (WithLp.toLp 2 x) j ε :=
  rfl
/-- Nonnegativity of `mcSampleMSE`. -/
theorem mcSampleMSE_nonneg (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ) (j : Fin m)
    (x : Fin m → ℝ) : 0 ≤ mcSampleMSE bModel ε j x :=
  exactSensitivityMSE_nonneg bModel (WithLp.toLp 2 x) j ε
@[simp, grind =] theorem mcSampleMSE_zero (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (j : Fin m) (x : Fin m → ℝ) : mcSampleMSE bModel 0 j x = 0 := by
  rw [mcSampleMSE_def, exactSensitivityMSE_zero]

/-- Empirical Monte Carlo mean sensitivity $\mathrm{meanMSE}_j$ aggregating $N$ simulation paths. -/
noncomputable def mcMeanMSE {N : ℕ} (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ)
    (j : Fin m) (paths : Fin N → (Fin m → ℝ)) : ℝ :=
  pathMean (fun k : Fin N ↦ mcSampleMSE bModel ε j (paths k))
theorem mcMeanMSE_def {N : ℕ} (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ) (j : Fin m)
    (paths : Fin N → (Fin m → ℝ)) :
    mcMeanMSE bModel ε j paths = pathMean (fun k : Fin N ↦ mcSampleMSE bModel ε j (paths k)) := rfl
/-- Nonnegativity of `mcMeanMSE`. -/
theorem mcMeanMSE_nonneg {N : ℕ} (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ)
    (j : Fin m) (paths : Fin N → (Fin m → ℝ)) : 0 ≤ mcMeanMSE bModel ε j paths :=
  pathMean_nonneg fun k ↦ mcSampleMSE_nonneg bModel ε j (paths k)
@[simp, grind =] theorem mcMeanMSE_zero {N : ℕ} (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (j : Fin m) (paths : Fin N → (Fin m → ℝ)) : mcMeanMSE bModel 0 j paths = 0 := by
  have hz : (fun k : Fin N ↦ mcSampleMSE bModel 0 j (paths k)) = 0 :=
    funext fun k ↦ mcSampleMSE_zero bModel j (paths k)
  rw [mcMeanMSE_def, hz, pathMean_zero]

/-- Empirical Monte Carlo sensitivity standard deviation $\mathrm{stdMSE}_j$ across $N$ paths. -/
noncomputable def mcStdMSE {N : ℕ} (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ)
    (j : Fin m) (paths : Fin N → (Fin m → ℝ)) : ℝ :=
  pathStd (fun k : Fin N ↦ mcSampleMSE bModel ε j (paths k))
theorem mcStdMSE_def {N : ℕ} (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ) (j : Fin m)
    (paths : Fin N → (Fin m → ℝ)) :
    mcStdMSE bModel ε j paths = pathStd (fun k : Fin N ↦ mcSampleMSE bModel ε j (paths k)) := rfl
/-- Nonnegativity of `mcStdMSE`. -/
theorem mcStdMSE_nonneg {N : ℕ} (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ) (ε : ℝ) (j : Fin m)
    (paths : Fin N → (Fin m → ℝ)) : 0 ≤ mcStdMSE bModel ε j paths := pathStd_nonneg _
@[simp, grind =] theorem mcStdMSE_zero {N : ℕ} (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (j : Fin m) (paths : Fin N → (Fin m → ℝ)) : mcStdMSE bModel 0 j paths = 0 := by
  have hz : (fun k : Fin N ↦ mcSampleMSE bModel 0 j (paths k)) = 0 :=
    funext fun k ↦ mcSampleMSE_zero bModel j (paths k)
  rw [mcStdMSE_def, hz, pathStd_def, pathVariance_def, pathMean_zero]; simp

/-- Population neighborhood mean MSE sensitivity around $p$ with relative box half-width $t$. -/
noncomputable def popMeanMSE (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (j : Fin m) : ℝ :=
  ∫ x, mcSampleMSE bModel ε j x ∂(neighborhoodBoxMeasure p t)
theorem popMeanMSE_def (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (j : Fin m) :
    popMeanMSE bModel p t ε j = ∫ x, mcSampleMSE bModel ε j x ∂(neighborhoodBoxMeasure p t) := rfl
/-- Nonnegativity of `popMeanMSE`. -/
theorem popMeanMSE_nonneg (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (j : Fin m) : 0 ≤ popMeanMSE bModel p t ε j :=
  integral_nonneg fun x ↦ mcSampleMSE_nonneg bModel ε j x
@[simp, grind =] theorem popMeanMSE_zero (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) (j : Fin m) : popMeanMSE bModel p t 0 j = 0 := by
  simp [popMeanMSE_def]

/-- Population neighborhood standard deviation of MSE sensitivity around $p$ with half-width $t$. -/
noncomputable def popStdMSE (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (j : Fin m) : ℝ :=
  Real.sqrt (variance (mcSampleMSE bModel ε j) (neighborhoodBoxMeasure p t))
theorem popStdMSE_def (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (j : Fin m) :
    popStdMSE bModel p t ε j =
      Real.sqrt (variance (mcSampleMSE bModel ε j) (neighborhoodBoxMeasure p t)) := rfl
/-- Nonnegativity of `popStdMSE`. -/
theorem popStdMSE_nonneg (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (j : Fin m) : 0 ≤ popStdMSE bModel p t ε j :=
  Real.sqrt_nonneg _
@[simp, grind =] theorem popStdMSE_sq (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t ε : ℝ) (j : Fin m) :
    (popStdMSE bModel p t ε j) ^ 2 =
      variance (mcSampleMSE bModel ε j) (neighborhoodBoxMeasure p t) :=
  Real.sq_sqrt (variance_nonneg _ _)
@[simp, grind =] theorem popStdMSE_zero (bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) (j : Fin m) : popStdMSE bModel p t 0 j = 0 := by
  have hzero : mcSampleMSE bModel 0 j = 0 := funext fun x ↦ mcSampleMSE_zero bModel j x
  rw [popStdMSE_def, hzero]; simp

/-- Countable product probability law for an infinite sequence of uniform neighborhood draws. -/
noncomputable def mcPathMeasure (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Measure (ℕ → (Fin m → ℝ)) := Measure.infinitePi fun _ : ℕ ↦ neighborhoodBoxMeasure p t
theorem mcPathMeasure_def (p : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    mcPathMeasure p t = Measure.infinitePi fun _ : ℕ ↦ neighborhoodBoxMeasure p t := rfl
/-- For $0 < t$ and $p_l > 0$, `mcPathMeasure p t` is a probability measure. -/
theorem isProbabilityMeasure_mcPathMeasure {p : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (ht : 0 < t) (hp : ∀ l : Fin m, 0 < p l) : IsProbabilityMeasure (mcPathMeasure p t) := by
  rw [mcPathMeasure_def]
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht hp
  infer_instance

end MonteCarloEstimators

/-! ### Unconditional $L^2$ Integrability and Five Main Monte Carlo Theorems -/

section MonteCarloFixedWidth
variable {m n : ℕ} {bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
  {p : EuclideanSpace ℝ (Fin m)} {t ε : ℝ}

/-- Continuity of `mcSampleMSE bModel ε j` on `paramBoxPi p t` whenever $t < 1$, $p_l > 0$,
$\varepsilon > -1$, and `bModel` is continuous on `{q | ∀ l, 0 < q l}`. -/
theorem continuousOn_mcSampleMSE_paramBoxPi (ht : t < 1) (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    ContinuousOn (mcSampleMSE bModel ε j) (paramBoxPi p t) :=
  (continuousOn_exactSensitivityMSE hε hb j).comp (PiLp.continuous_toLp 2 _).continuousOn
    fun _ hx l ↦ paramBox_pos ht hp hx l

private lemma aestronglyMeasurable_mcSampleMSE (ht : t < 1) (hp : ∀ l : Fin m, 0 < p l)
    (hε : -1 < ε) (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l})
    (j : Fin m) : AEStronglyMeasurable (mcSampleMSE bModel ε j) (neighborhoodBoxMeasure p t) := by
  have h := (continuousOn_mcSampleMSE_paramBoxPi ht hp hε hb j).aestronglyMeasurable_of_isCompact
    (isCompact_paramBoxPi p t) (measurableSet_paramBoxPi p t) (μ := neighborhoodBoxMeasure p t)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_paramBoxPi_neighborhoodBoxMeasure p t)] at h

/-- **Unconditional $L^2$ Membership of Single-Path Monte Carlo Sensitivity.** -/
theorem memLp_two_mcSampleMSE (ht : t < 1) (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    MemLp (mcSampleMSE bModel ε j) 2 (neighborhoodBoxMeasure p t) := by
  obtain ⟨C, hC⟩ := (isCompact_paramBoxPi p t).exists_bound_of_continuousOn
    (continuousOn_mcSampleMSE_paramBoxPi ht hp hε hb j)
  exact MemLp.of_bound (aestronglyMeasurable_mcSampleMSE ht hp hε hb j) C
    ((ae_mem_paramBoxPi_neighborhoodBoxMeasure p t).mono hC)

/-- **Unconditional Integrability of Single-Path Monte Carlo Sensitivity.** -/
theorem integrable_mcSampleMSE (ht : t < 1) (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    Integrable (mcSampleMSE bModel ε j) (neighborhoodBoxMeasure p t) :=
  (memLp_two_mcSampleMSE ht hp hε hb j).integrable one_le_two

/-- **Unconditional Second-Moment Integrability of Single-Path Monte Carlo Sensitivity.** -/
theorem integrable_mcSampleMSE_sq (ht : t < 1) (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    Integrable (fun x ↦ (mcSampleMSE bModel ε j x) ^ 2) (neighborhoodBoxMeasure p t) :=
  (memLp_two_mcSampleMSE ht hp hε hb j).integrable_sq

private lemma integral_mcSampleMSE_eval_pi {N : ℕ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l})
    (j : Fin m) (k : Fin N) :
    ∫ paths, mcSampleMSE bModel ε j (paths k)
      ∂(Measure.pi fun _ : Fin N ↦ neighborhoodBoxMeasure p t) = popMeanMSE bModel p t ε j := by
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht₀ hp
  have hint := integrable_mcSampleMSE ht₁ hp hε hb j
  have hmp : MeasurePreserving (Function.eval k)
      (Measure.pi fun _ : Fin N ↦ neighborhoodBoxMeasure p t) (neighborhoodBoxMeasure p t) :=
    MeasureTheory.measurePreserving_eval _ k
  exact (integral_map (measurable_pi_apply k).aemeasurable
    (by rw [show (fun paths : Fin N → (Fin m → ℝ) ↦ paths k) = Function.eval k from rfl,
          hmp.map_eq]; exact hint.aestronglyMeasurable)).symm.trans
    (by rw [show (fun paths : Fin N → (Fin m → ℝ) ↦ paths k) = Function.eval k from rfl,
          hmp.map_eq, popMeanMSE_def])

/-- **1. Unbiasedness of the Monte Carlo Mean Sensitivity Estimator.**
For $N > 0$, $0 < t < 1$, strictly positive nominal parameters $p$, and $\varepsilon > -1$, the
expectation of `mcMeanMSE` across $N$ i.i.d. uniform neighborhood draws equals `popMeanMSE`. -/
theorem integral_mcMeanMSE {N : ℕ} (hN : 0 < N) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    ∫ paths, mcMeanMSE bModel ε j paths
      ∂(Measure.pi fun _ : Fin N ↦ neighborhoodBoxMeasure p t) = popMeanMSE bModel p t ε j := by
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht₀ hp
  have hint := integrable_mcSampleMSE ht₁ hp hε hb j
  have hint_k : ∀ k : Fin N,
      Integrable (fun paths : Fin N → (Fin m → ℝ) ↦ mcSampleMSE bModel ε j (paths k))
        (Measure.pi fun _ : Fin N ↦ neighborhoodBoxMeasure p t) := fun k ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ neighborhoodBoxMeasure p t)
      k).integrable_comp hint.aestronglyMeasurable).mpr hint
  simp_rw [mcMeanMSE_def, pathMean_def]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_k k]
  simp_rw [integral_mcSampleMSE_eval_pi ht₀ ht₁ hp hε hb j]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- **2. Exact $O(1/N)$ Mean-Square Convergence Rate for `mcMeanMSE`.**
For $N > 0$, $0 < t < 1$, strictly positive nominal parameters $p$, and $\varepsilon > -1$, the
mean-square estimation error of `mcMeanMSE` equals $(\mathrm{popStdMSE})^2 / N$. -/
theorem integral_mcMeanMSE_sub_popMeanMSE_sq {N : ℕ} (hN : 0 < N) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    ∫ paths, (mcMeanMSE bModel ε j paths - popMeanMSE bModel p t ε j) ^ 2
      ∂(Measure.pi fun _ : Fin N ↦ neighborhoodBoxMeasure p t) =
      (popStdMSE bModel p t ε j) ^ 2 / (N : ℝ) := by
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht₀ hp
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hL2 := memLp_two_mcSampleMSE ht₁ hp hε hb j
  set P : Measure (Fin N → (Fin m → ℝ)) := Measure.pi fun _ : Fin N ↦ neighborhoodBoxMeasure p t
  let Z : Fin N → (Fin N → (Fin m → ℝ)) → ℝ := fun k paths ↦ mcSampleMSE bModel ε j (paths k)
  have hZ_L2 : ∀ k : Fin N, MemLp (Z k) 2 P := fun k ↦
    hL2.comp_measurePreserving (MeasureTheory.measurePreserving_eval _ k)
  have hZ_mean : ∀ k : Fin N, P[Z k] = popMeanMSE bModel p t ε j :=
    fun k ↦ integral_mcSampleMSE_eval_pi ht₀ ht₁ hp hε hb j k
  have hZ_indep : Pairwise fun k₁ k₂ : Fin N ↦ Z k₁ ⟂ᵢ[P] Z k₂ := fun _ _ h12 ↦
    (iIndepFun_pi (X := fun _ : Fin N ↦ mcSampleMSE bModel ε j)
      fun _ ↦ hL2.aestronglyMeasurable.aemeasurable).indepFun h12
  have hfm : ∀ paths : Fin N → (Fin m → ℝ),
      mcMeanMSE bModel ε j paths = TauCeti.finiteMean ℝ (Z · paths) := fun paths ↦ by
    rw [mcMeanMSE_def, pathMean_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
      smul_eq_mul]
  simp_rw [hfm]
  rw [TauCeti.integral_finiteMean_sub_sq hZ_L2 hZ_mean hZ_indep, Fintype.card_fin]
  have hvar_k : ∀ k : Fin N, ∫ paths, (Z k paths - popMeanMSE bModel p t ε j) ^ 2 ∂P =
      (popStdMSE bModel p t ε j) ^ 2 := fun k ↦ by
    have hmp : MeasurePreserving (Function.eval k) P (neighborhoodBoxMeasure p t) :=
      MeasureTheory.measurePreserving_eval _ k
    rw [popStdMSE_sq, ← hmp.variance_fun_comp hL2.aestronglyMeasurable.aemeasurable,
      variance_eq_integral (hZ_L2 k).aestronglyMeasurable.aemeasurable, hZ_mean k]
  simp_rw [hvar_k]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

private lemma ae_tendsto_pathMean_infinitePi (ht₀ : 0 < t) (hp : ∀ l : Fin m, 0 < p l)
    {g : (Fin m → ℝ) → ℝ} (hg : Integrable g (neighborhoodBoxMeasure p t)) :
    ∀ᵐ ω ∂(mcPathMeasure p t),
      Tendsto (fun N : ℕ ↦ pathMean (fun k : Fin (N + 1) ↦ g (ω k))) atTop
        (𝓝 (∫ x, g x ∂(neighborhoodBoxMeasure p t))) := by
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht₀ hp
  rw [mcPathMeasure_def]
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi
    (neighborhoodBoxMeasure p t) hg] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
  simp only [Function.comp_apply, pathMean_def, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ g (ω i)) (N + 1)]

/-- **3. Almost-Sure Strong Law of Large Numbers for `mcMeanMSE`.**
Along almost every infinite Monte Carlo draw sequence under `mcPathMeasure p t`, `mcMeanMSE` over
the first $N + 1$ paths converges to `popMeanMSE` as $N \to \infty$. -/
theorem ae_tendsto_mcMeanMSE (ht₀ : 0 < t) (ht₁ : t < 1) (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    ∀ᵐ ω ∂(mcPathMeasure p t),
      Tendsto (fun N : ℕ ↦ mcMeanMSE bModel ε j (fun k : Fin (N + 1) ↦ ω k))
        atTop (𝓝 (popMeanMSE bModel p t ε j)) := by
  rw [popMeanMSE_def]
  simpa only [mcMeanMSE_def] using
    ae_tendsto_pathMean_infinitePi ht₀ hp (integrable_mcSampleMSE ht₁ hp hε hb j)

/-- **4. Almost-Sure Strong Law of Large Numbers for `mcStdMSE`.**
Along almost every infinite Monte Carlo draw sequence under `mcPathMeasure p t`, `mcStdMSE` over
the first $N + 1$ paths converges to `popStdMSE` as $N \to \infty$. -/
theorem ae_tendsto_mcStdMSE (ht₀ : 0 < t) (ht₁ : t < 1) (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    ∀ᵐ ω ∂(mcPathMeasure p t),
      Tendsto (fun N : ℕ ↦ mcStdMSE bModel ε j (fun k : Fin (N + 1) ↦ ω k))
        atTop (𝓝 (popStdMSE bModel p t ε j)) := by
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht₀ hp
  have hL2 := memLp_two_mcSampleMSE ht₁ hp hε hb j
  have hs1 := ae_tendsto_pathMean_infinitePi ht₀ hp (integrable_mcSampleMSE ht₁ hp hε hb j)
  have hs2 := ae_tendsto_pathMean_infinitePi ht₀ hp (integrable_mcSampleMSE_sq ht₁ hp hε hb j)
  filter_upwards [hs1, hs2] with ω hω1 hω2
  have hvar_lim : Tendsto
      (fun N : ℕ ↦ pathVariance (fun k : Fin (N + 1) ↦ mcSampleMSE bModel ε j (ω k)))
      atTop (𝓝 (variance (mcSampleMSE bModel ε j) (neighborhoodBoxMeasure p t))) := by
    rw [variance_eq_sub hL2]
    exact (hω2.sub (hω1.pow 2)).congr fun N ↦
      (pathVariance_eq_pathMean_sq_sub_sq_pathMean (Nat.succ_pos N) _).symm
  rw [popStdMSE_def]
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp hvar_lim).congr fun N ↦ by
    rw [Function.comp_apply, mcStdMSE_def, pathStd_def]

end MonteCarloFixedWidth

section MonteCarloShrinkingLimit
variable {m n : ℕ} {bModel : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
  {p : EuclideanSpace ℝ (Fin m)} {ε : ℝ}

private lemma isOpen_posOrthant (d : ℕ) :
    IsOpen {q : EuclideanSpace ℝ (Fin d) | ∀ l : Fin d, 0 < q l} := by
  have heq : {q : EuclideanSpace ℝ (Fin d) | ∀ l : Fin d, 0 < q l} =
      ⋂ l : Fin d, {q : EuclideanSpace ℝ (Fin d) | 0 < q l} := by ext q; simp
  exact heq ▸ isOpen_iInter_of_finite fun l ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ l)

private lemma eventually_nhdsGT_ae_abs_mcSampleMSE_sub_lt (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l})
    (j : Fin m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 ∧ ∀ᵐ x ∂(neighborhoodBoxMeasure p t),
      |mcSampleMSE bModel ε j x - exactSensitivityMSE bModel p j ε| < η := by
  have hcontAt : ContinuousAt (fun q ↦ exactSensitivityMSE bModel q j ε) p :=
    (continuousOn_exactSensitivityMSE hε hb j).continuousAt ((isOpen_posOrthant m).mem_nhds hp)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcontAt η hη
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
    (div_pos hr (by positivity : 0 < ‖p‖ + 1)))] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := lt_trans (lt_of_lt_of_le ht.2 (min_le_left _ _)) (by norm_num)
  have ht_r : t < r / (‖p‖ + 1) := lt_of_lt_of_le ht.2 (min_le_right _ _)
  refine ⟨ht0, ht1, (ae_mem_paramBoxPi_neighborhoodBoxMeasure p t).mono fun x hx ↦ ?_⟩
  have hdist : dist (WithLp.toLp 2 x) p < r := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((norm_sub_le_of_mem_paramBox ht0.le (fun l ↦ (hp l).le) hx).trans
      (mul_le_mul_of_nonneg_left (by linarith) ht0.le)) ((lt_div_iff₀ (by positivity)).mp ht_r)
  simpa only [Real.dist_eq, mcSampleMSE_def] using hball hdist

/-- **5. Shrinking-Neighborhood Recovery Limit (`t → 0⁺`) for `popMeanMSE`.** -/
theorem tendsto_popMeanMSE_nhdsGT_zero (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    Tendsto (fun t : ℝ ↦ popMeanMSE bModel p t ε j) (𝓝[>] 0)
      (𝓝 (exactSensitivityMSE bModel p j ε)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  filter_upwards [eventually_nhdsGT_ae_abs_mcSampleMSE_sub_lt hp hε hb j (half_pos hδ)] with
    t ⟨ht0, ht1, hae⟩
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht0 hp
  have hint := integrable_mcSampleMSE ht1 hp hε hb j
  set c := exactSensitivityMSE bModel p j ε
  have hsub : (∫ x, mcSampleMSE bModel ε j x ∂(neighborhoodBoxMeasure p t)) - c =
      ∫ x, (mcSampleMSE bModel ε j x - c) ∂(neighborhoodBoxMeasure p t) := by
    rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq, popMeanMSE_def, hsub, ← Real.norm_eq_abs]
  calc
    ‖∫ x, (mcSampleMSE bModel ε j x - c) ∂(neighborhoodBoxMeasure p t)‖
        ≤ ∫ x, ‖mcSampleMSE bModel ε j x - c‖ ∂(neighborhoodBoxMeasure p t) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _x, (δ / 2) ∂(neighborhoodBoxMeasure p t) :=
      integral_mono_ae (hint.sub (integrable_const c)).norm (integrable_const _)
        (hae.mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx.le)
    _ = δ / 2 := by rw [integral_const, probReal_univ, one_smul]
    _ < δ := half_lt_self hδ

/-- Shrinking-neighborhood dispersion limit: as $t \to 0^+$, `popStdMSE bModel p t ε j → 0`. -/
theorem tendsto_popStdMSE_nhdsGT_zero (hp : ∀ l : Fin m, 0 < p l) (hε : -1 < ε)
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin m) | ∀ l : Fin m, 0 < q l}) (j : Fin m) :
    Tendsto (fun t : ℝ ↦ popStdMSE bModel p t ε j) (𝓝[>] 0) (𝓝 0) := by
  suffices hvar : Tendsto
      (fun t : ℝ ↦ variance (mcSampleMSE bModel ε j) (neighborhoodBoxMeasure p t))
      (𝓝[>] 0) (𝓝 0) by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hvar
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ by rw [Function.comp_apply, popStdMSE_def]
  rw [Metric.tendsto_nhds]; intro δ hδ
  set η := Real.sqrt δ / 2
  filter_upwards [eventually_nhdsGT_ae_abs_mcSampleMSE_sub_lt hp hε hb j
    (show 0 < η from half_pos (Real.sqrt_pos.mpr hδ))] with t ⟨ht0, ht1, hae⟩
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht0 hp
  set c := exactSensitivityMSE bModel p j ε
  have hae_Icc : ∀ᵐ x ∂(neighborhoodBoxMeasure p t),
      mcSampleMSE bModel ε j x ∈ Set.Icc (c - η) (c + η) :=
    hae.mono fun _ hx ↦ ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
  have hbd := variance_le_sub_mul_sub hae_Icc
    (aestronglyMeasurable_mcSampleMSE ht1 hp hε hb j).aemeasurable
  have hquad : (c + η - (neighborhoodBoxMeasure p t)[mcSampleMSE bModel ε j]) *
      ((neighborhoodBoxMeasure p t)[mcSampleMSE bModel ε j] - (c - η)) ≤ η ^ 2 := by
    set μval := (neighborhoodBoxMeasure p t)[mcSampleMSE bModel ε j]
    nlinarith [sq_nonneg (μval - c)]
  have hη_sq : η ^ 2 < δ := by
    rw [show η ^ 2 = (Real.sqrt δ) ^ 2 / 4 by ring, Real.sq_sqrt hδ.le]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (variance_nonneg _ _)]
  exact lt_of_le_of_lt (hbd.trans hquad) hη_sq

end MonteCarloShrinkingLimit

/-! ### Closed-Form Analytical Benchmark and Table 5 Empirical Monte Carlo Bounds -/

/-- Coordinate-linear stability boundary map $b_i(p) = p_{j_0} c_i$. -/
def coordScaledBoundary {m n : ℕ} (j₀ : Fin m) (c : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : Fin n → ℝ := fun i ↦ p j₀ * c i
theorem coordScaledBoundary_def {m n : ℕ} (j₀ : Fin m) (c : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : coordScaledBoundary j₀ c p = fun i ↦ p j₀ * c i := rfl
@[simp, grind =] theorem coordScaledBoundary_apply {m n : ℕ} (j₀ : Fin m) (c : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin n) : coordScaledBoundary j₀ c p i = p j₀ * c i := rfl
/-- Global continuity of `coordScaledBoundary j₀ c`. -/
theorem continuous_coordScaledBoundary {m n : ℕ} (j₀ : Fin m) (c : Fin n → ℝ) :
    Continuous (coordScaledBoundary j₀ c) :=
  continuous_pi fun _ ↦ (PiLp.continuous_apply 2 _ j₀).mul continuous_const

/-- Closed-form `exactSensitivityMSE` on `coordScaledBoundary j₀ c` along $j_0$. -/
theorem exactSensitivityMSE_coordScaledBoundary_self {m n : ℕ} (j₀ : Fin m) (c : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    exactSensitivityMSE (coordScaledBoundary j₀ c) p j₀ ε =
      ε ^ 2 * (p j₀) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (c i) ^ 2) := by
  have hpert : coordScaledBoundary j₀ c (perturbCoord j₀ ε p) =
      (1 + ε) • coordScaledBoundary j₀ c p := by
    ext i; simp only [coordScaledBoundary_apply, perturbCoord_apply_self, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [exactSensitivityMSE_def, hpert, mseError_smul_right]
  simp only [coordScaledBoundary_apply, mul_pow, ← Finset.mul_sum]; ring

/-- Along $j \ne j_0$, `exactSensitivityMSE` of `coordScaledBoundary j₀ c` vanishes identically. -/
theorem exactSensitivityMSE_coordScaledBoundary_of_ne {m n : ℕ} {j₀ j : Fin m} (h : j ≠ j₀)
    (c : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    exactSensitivityMSE (coordScaledBoundary j₀ c) p j ε = 0 := by
  have hpert : coordScaledBoundary j₀ c (perturbCoord j ε p) = coordScaledBoundary j₀ c p := by
    ext i; simp [perturbCoord_apply_of_ne h.symm]
  rw [exactSensitivityMSE_def, hpert, mseError_self]

/-- **Closed-Form Population Monte Carlo Sensitivity (`popMeanMSE`) on `coordScaledBoundary`.**
Under uniform neighborhood uncertainty of half-width $t > 0$,
$\mathrm{popMeanMSE} = (1 + t^2 / 3) \cdot \mathrm{exactSensitivityMSE}$, demonstrating strict
$(1 + t^2 / 3)$ Jensen amplification and exact recovery as $t \to 0^+$. -/
theorem popMeanMSE_coordScaledBoundary_self {m n : ℕ} (j₀ : Fin m) (c : Fin n → ℝ)
    {p : EuclideanSpace ℝ (Fin m)} {t : ℝ} (ht : 0 < t) (hp : ∀ l : Fin m, 0 < p l) (ε : ℝ) :
    popMeanMSE (coordScaledBoundary j₀ c) p t ε j₀ =
      (1 + t ^ 2 / 3) * exactSensitivityMSE (coordScaledBoundary j₀ c) p j₀ ε := by
  have hQ : IsProbabilityMeasure (neighborhoodBoxMeasure p t) :=
    isProbabilityMeasure_neighborhoodBoxMeasure ht hp
  have hmp := measurePreserving_eval_neighborhoodBoxMeasure ht hp j₀
  have hL2_eval : MemLp (fun x : Fin m → ℝ ↦ x j₀) 2 (neighborhoodBoxMeasure p t) :=
    (memLp_of_bounded (a := (1 - t) * p j₀) (b := (1 + t) * p j₀)
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx)
      aestronglyMeasurable_id 2).comp_measurePreserving hmp
  have hsq_int : ∫ x, (x j₀) ^ 2 ∂(neighborhoodBoxMeasure p t) =
      (1 + t ^ 2 / 3) * (p j₀) ^ 2 := by
    have hv := variance_eq_sub hL2_eval
    rw [variance_eval_neighborhoodBoxMeasure ht hp j₀,
      integral_eval_neighborhoodBoxMeasure ht hp j₀] at hv
    change (t * p j₀) ^ 2 / 3 =
      (∫ x, (x j₀) ^ 2 ∂(neighborhoodBoxMeasure p t)) - (p j₀) ^ 2 at hv
    linarith
  set M : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (c i) ^ 2
  have hsample : ∀ x : Fin m → ℝ,
      mcSampleMSE (coordScaledBoundary j₀ c) ε j₀ x = (ε ^ 2 * M) * (x j₀) ^ 2 := fun x ↦ by
    rw [mcSampleMSE_def, exactSensitivityMSE_coordScaledBoundary_self]; simp only [M]; ring
  rw [popMeanMSE_def]; simp_rw [hsample]
  rw [integral_const_mul, hsq_int, exactSensitivityMSE_coordScaledBoundary_self]
  simp only [M]; ring

/-- All six Euclidean coordinates of `planarModalEquiv ex1PredictedModal` are strictly positive. -/
theorem ex1PredictedModal_coords_pos (j : Fin 6) : 0 < planarModalEquiv ex1PredictedModal j := by
  have hphys : (planarModalEquiv.symm (planarModalEquiv ex1PredictedModal)).IsPhysical := by
    simpa using ex1PredictedModal_isPhysical
  exact (isPhysical_planarModalEquiv_symm_iff _).mp hphys j

/-- Every draw in `paramBox (planarModalEquiv ex1PredictedModal) (1 / 10)` is physical. -/
theorem isPhysical_of_mem_ex1PredictedModal_paramBox {q : EuclideanSpace ℝ (Fin 6)}
    (hq : q ∈ paramBox (planarModalEquiv ex1PredictedModal) (1 / 10)) :
    (planarModalEquiv.symm q).IsPhysical :=
  (isPhysical_planarModalEquiv_symm_iff q).mpr
    (paramBox_pos (by norm_num) ex1PredictedModal_coords_pos hq)

/-- Intended-domain instantiation of Monte Carlo unbiasedness and $O(1/N)$ mean-square error on
the six-parameter `ex1PredictedModal` uncertainty neighborhood (`t = 1 / 10`, `ε = 1 / 100`). -/
theorem ex1PredictedModal_mc_unbiased_and_mse {n N : ℕ} (hN : 0 < N)
    {bModel : EuclideanSpace ℝ (Fin 6) → Fin n → ℝ}
    (hb : ContinuousOn bModel {q : EuclideanSpace ℝ (Fin 6) | ∀ l : Fin 6, 0 < q l}) (j : Fin 6) :
    let p₀ := planarModalEquiv ex1PredictedModal
    let P := Measure.pi fun _ : Fin N ↦ neighborhoodBoxMeasure p₀ (1 / 10)
    (∫ paths, mcMeanMSE bModel (1 / 100) j paths ∂P = popMeanMSE bModel p₀ (1 / 10) (1 / 100) j) ∧
      (∫ paths, (mcMeanMSE bModel (1 / 100) j paths -
          popMeanMSE bModel p₀ (1 / 10) (1 / 100) j) ^ 2 ∂P =
        (popStdMSE bModel p₀ (1 / 10) (1 / 100) j) ^ 2 / (N : ℝ)) :=
  ⟨integral_mcMeanMSE hN (by norm_num) (by norm_num)
      ex1PredictedModal_coords_pos (by norm_num) hb j,
    integral_mcMeanMSE_sub_popMeanMSE_sq hN (by norm_num) (by norm_num)
      ex1PredictedModal_coords_pos (by norm_num) hb j⟩

/-- Empirical Monte Carlo mean sensitivities across $(f_{nx}, k_x, \zeta_x, f_{ny}, k_y, \zeta_y)$
reported in Table 5 ($N = 10{,}000$, $t = 0.10$, $\varepsilon = 0.01$). -/
def table5MeanSensitivity : Fin 6 → ℝ := ![0.06610, 0.00080, 0.00025, 0.06798, 0.00078, 0.00026]
theorem table5MeanSensitivity_def :
    table5MeanSensitivity = ![0.06610, 0.00080, 0.00025, 0.06798, 0.00078, 0.00026] := rfl

/-- Empirical Monte Carlo standard deviations of sensitivity reported in Table 5. -/
def table5StdSensitivity : Fin 6 → ℝ := ![0.03202, 0.00029, 0.00012, 0.03174, 0.00026, 0.00013]
theorem table5StdSensitivity_def :
    table5StdSensitivity = ![0.03202, 0.00029, 0.00012, 0.03174, 0.00026, 0.00013] := rfl

/-- Table 5 natural-frequency mean dominance: both $f_{nx}$ (`0`) and $f_{ny}$ (`3`) exceed every
stiffness and damping-ratio mean sensitivity (`l ∈ {1, 2, 4, 5}`) by more than $82\times$. -/
theorem table5_naturalFreq_mean_dominance {l : Fin 6} (hl0 : l ≠ 0) (hl3 : l ≠ 3) :
    82 * table5MeanSensitivity l < table5MeanSensitivity 0 ∧
      82 * table5MeanSensitivity l < table5MeanSensitivity 3 := by
  fin_cases l <;> first | exact absurd rfl hl0 | exact absurd rfl hl3 |
    norm_num [table5MeanSensitivity_def]

/-- Table 5 natural-frequency dispersion dominance: both $f_{nx}$ (`0`) and $f_{ny}$ (`3`) exceed
every stiffness and damping-ratio sensitivity SD (`l ∈ {1, 2, 4, 5}`) by more than $109\times$. -/
theorem table5_naturalFreq_std_dominance {l : Fin 6} (hl0 : l ≠ 0) (hl3 : l ≠ 3) :
    109 * table5StdSensitivity l < table5StdSensitivity 0 ∧
      109 * table5StdSensitivity l < table5StdSensitivity 3 := by
  fin_cases l <;> first | exact absurd rfl hl0 | exact absurd rfl hl3 |
    norm_num [table5StdSensitivity_def]

/-! ### End-to-End Altintas–Budak SLD, MLAE Objective, and Monte Carlo UQ Theorems -/

/-- Continuity of the inverse-identification Mean Log Absolute Error objective
`v ↦ mlaeObjective bExp (sldDepthGrid cut numLobes Ω) v` across the entire positive six-parameter
modal orthant `{v : EuclideanSpace ℝ (Fin 6) | ∀ j : Fin 6, 0 < v j}`. -/
theorem continuousOn_mlaeObjective_sldDepthGrid {n : ℕ} {cut : CuttingConfig}
    (hcut : cut.IsPhysical) (numLobes : ℕ) (Ω : Fin n → ℝ) (bExp : Fin n → ℝ) :
    ContinuousOn (mlaeObjective (sldDepthGrid cut numLobes Ω) bExp)
      {v : EuclideanSpace ℝ (Fin 6) | ∀ j : Fin 6, 0 < v j} :=
  continuousOn_mlaeObjective (continuousOn_sldDepthGrid hcut numLobes Ω) bExp

/-- Unconditional Monte Carlo unbiasedness and $O(1/N)$ mean-square error of the $N$-path
sensitivity estimator `mcMeanMSE` evaluated directly on the Altintas–Budak multi-lobe SLD
boundary `sldDepthGrid ex1Cutting numLobes Ω` in the $\pm 10\%$ neighborhood of
`ex1PredictedModal` (`t = 1 / 10`, `ε = 1 / 100`). -/
theorem ex1PredictedModal_sldDepthGrid_mc_unbiased_and_mse {n N : ℕ} (hN : 0 < N)
    (numLobes : ℕ) (Ω : Fin n → ℝ) (j : Fin 6) :
    let bModel := sldDepthGrid ex1Cutting numLobes Ω
    let p₀ := planarModalEquiv ex1PredictedModal
    let P := Measure.pi fun _ : Fin N ↦ neighborhoodBoxMeasure p₀ (1 / 10)
    (∫ paths, mcMeanMSE bModel (1 / 100) j paths ∂P = popMeanMSE bModel p₀ (1 / 10) (1 / 100) j) ∧
      (∫ paths, (mcMeanMSE bModel (1 / 100) j paths -
          popMeanMSE bModel p₀ (1 / 10) (1 / 100) j) ^ 2 ∂P =
        (popStdMSE bModel p₀ (1 / 10) (1 / 100) j) ^ 2 / (N : ℝ)) :=
  ex1PredictedModal_mc_unbiased_and_mse hN
    (continuousOn_sldDepthGrid ex1Cutting_isPhysical numLobes Ω) j

/-- Almost-sure strong law convergence of `mcMeanMSE` to `popMeanMSE` as $N \to \infty$ for the
Altintas–Budak multi-lobe SLD evaluator `sldDepthGrid ex1Cutting numLobes Ω` around
`ex1PredictedModal` (`t = 1 / 10`, `ε = 1 / 100`). -/
theorem ex1PredictedModal_sldDepthGrid_ae_tendsto_mcMeanMSE {n : ℕ} (numLobes : ℕ)
    (Ω : Fin n → ℝ) (j : Fin 6) :
    let bModel := sldDepthGrid ex1Cutting numLobes Ω
    let p₀ := planarModalEquiv ex1PredictedModal
    ∀ᵐ ω ∂(mcPathMeasure p₀ (1 / 10)),
      Tendsto (fun N : ℕ ↦ mcMeanMSE bModel (1 / 100) j (fun k : Fin (N + 1) ↦ ω k))
        atTop (𝓝 (popMeanMSE bModel p₀ (1 / 10) (1 / 100) j)) := by
  dsimp only
  exact ae_tendsto_mcMeanMSE (t := 1 / 10) (ε := 1 / 100) (by norm_num) (by norm_num)
    ex1PredictedModal_coords_pos (by norm_num)
    (continuousOn_sldDepthGrid ex1Cutting_isPhysical numLobes Ω) j

/-- Almost-sure strong law convergence of `mcStdMSE` to `popStdMSE` as $N \to \infty$ for the
Altintas–Budak multi-lobe SLD evaluator `sldDepthGrid ex1Cutting numLobes Ω` around
`ex1PredictedModal` (`t = 1 / 10`, `ε = 1 / 100`). -/
theorem ex1PredictedModal_sldDepthGrid_ae_tendsto_mcStdMSE {n : ℕ} (numLobes : ℕ)
    (Ω : Fin n → ℝ) (j : Fin 6) :
    let bModel := sldDepthGrid ex1Cutting numLobes Ω
    let p₀ := planarModalEquiv ex1PredictedModal
    ∀ᵐ ω ∂(mcPathMeasure p₀ (1 / 10)),
      Tendsto (fun N : ℕ ↦ mcStdMSE bModel (1 / 100) j (fun k : Fin (N + 1) ↦ ω k))
        atTop (𝓝 (popStdMSE bModel p₀ (1 / 10) (1 / 100) j)) := by
  dsimp only
  exact ae_tendsto_mcStdMSE (t := 1 / 10) (ε := 1 / 100) (by norm_num) (by norm_num)
    ex1PredictedModal_coords_pos (by norm_num)
    (continuousOn_sldDepthGrid ex1Cutting_isPhysical numLobes Ω) j

end Papers.arxiv_2407_10202

end
