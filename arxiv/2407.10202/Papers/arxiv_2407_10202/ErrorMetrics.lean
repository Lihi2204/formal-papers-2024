module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Stability Lobe Error Metrics and Finite-Sample Aggregators

This module formalizes the stability lobe diagram (SLD) point-set representations, logarithmic and
quadratic boundary discrepancy metrics, critical-point weight transfers, and finite-sample Monte
Carlo sensitivity aggregators from M. Hashemitaheri, T. T. Le, T. Khan, and H. Cherukuri,
*Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification of the In-process Modal
Parameters in Milling*, `arXiv:2407.10202v1` (`https://arxiv.org/abs/2407.10202v1`, released under
CC0 1.0 Universal `https://creativecommons.org/publicdomain/zero/1.0/`).

Given `n` experimental spindle-speed records `Ω : Fin n → ℝ` with measured limiting stable axial
depths of cut `bExp : Fin n → ℝ` and physics-based predicted depths `bPred : Fin n → ℝ`, the
inverse Newton-Raphson identification objective evaluates the Mean Log Absolute Error (MLAE)
`(n : ℝ)⁻¹ * ∑ i, log (1 + |bExp i - bPred i|)`, optionally generalized to non-uniform weights
`∑ i, w i * log (1 + |bExp i - bPred i|)` to amplify sensitivity at lobe critical points. The
parameter-perturbation and Monte Carlo sensitivity analyses evaluate the Mean Squared Error (MSE)
`(n : ℝ)⁻¹ * ∑ i, (bOrig i - bMod i) ^ 2` across parameter perturbations and aggregate `N`
simulation paths via the empirical path mean, variance, and standard deviation.

## Main declarations

* `StabilityDiagram`, `sldFromDepths`: `n`-point stability lobe boundary diagrams `(Ω i, b i)` on a
  shared spindle-speed grid, with `sldFromDepths_eq_iff`.
* `one_le_one_add_abs_sub`, `zero_lt_one_add_abs_sub`, `zero_le_log_one_add_abs_sub`: strict
  positivity guards ensuring the logarithmic residual kernel `log (1 + |x - y|)` never evaluates
  `Real.log` on `(-∞, 0]`.
* `mlaeError`, `mlaeObjective`: Mean Log Absolute Error and the induced parameter-space objective,
  with metric axioms (`mlaeError_nonneg`, `mlaeError_self`, `mlaeError_comm`,
  `mlaeError_eq_zero_iff`, `mlaeError_pos_iff`, `mlaeError_triangle`, `abs_mlaeError_sub_le`), MAE
  upper bound `mlaeError_le_mae`, continuity (`continuous_mlaeError`, `continuous_mlaeObjective`,
  `continuousOn_mlaeObjective`), and exact coordinate/parameter derivatives
  (`hasDerivAt_mlaeError_coord`, `hasDerivAt_mlaeObjective_param`) away from zero residuals.
* `weightedMlaeError`, `shiftWeight`: critical-point weighted MLAE reducing to `mlaeError` under
  uniform weights (`weightedMlaeError_uniform`), satisfying the weighted metric axioms and strict
  error amplification (`weightedMlaeError_lt_shiftWeight`,
  `mlaeError_lt_weightedMlaeError_shiftWeight`) under mass-preserving weight transfers toward
  larger-residual critical points.
* `mseError`: Mean Squared Error between original and perturbed stability boundaries, homogeneous
  scaling `mseError_smul_right`, and the exact Jensen and Cauchy-Schwarz bridge
  (`mae_le_sqrt_mseError`, `mlaeError_le_log_one_add_mae`, `mlaeError_le_log_one_add_sqrt_mseError`)
  bounding MLAE directly in terms of `√MSE`.
* `pathMean`, `pathVariance`, `pathStd`: finite-sample Monte Carlo path aggregators satisfying the
  Koenig-Huygens second-moment identity `pathVariance_eq_pathMean_sq_sub_sq_pathMean`, Gauss-Markov
  optimality `pathVariance_le_mseError_const`, translation invariance (`pathVariance_add_const`,
  `pathStd_add_const`), homogeneous scaling `pathStd_smul`, constant-sample characterization
  `pathStd_eq_zero_iff`, and explicit three-point (`Fin 3`) benchmark evaluations.

## Source correspondence

* Section 2, Equations (1)–(3):
  `StabilityDiagram`, `sldFromDepths`, `sldFromDepths_eq_iff`.
* Section 2, Equation (4) and Equation (6):
  `mlaeError`, `mlaeObjective`, `mlaeError_triangle`, `hasDerivAt_mlaeError_coord`,
  `hasDerivAt_mlaeObjective_param`.
* Section 2, paragraph on solver adjustments (line 242, critical-point weighting):
  `weightedMlaeError`, `weightedMlaeError_uniform`, `shiftWeight`,
  `weightedMlaeError_lt_shiftWeight`, `mlaeError_lt_weightedMlaeError_shiftWeight`.
* Section 3.2, Algorithms 1 and 2 (`\label{alg:1}` line 347, `\label{alg:2}` line 390):
  `mseError`, `mseError_smul_right`, `mlaeError_le_log_one_add_sqrt_mseError`.
* Section 3.2, Algorithm 2 (`\label{alg:2}` lines 396–397, `meanMSE_j` and `stdMSE_j`):
  `pathMean`, `pathVariance`, `pathStd`, `pathVariance_eq_pathMean_sq_sub_sq_pathMean`,
  `pathStd_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_10202

/-! ### Stability Lobe Diagram Point Sets -/

/-- An `n`-point discretized stability lobe diagram (SLD), represented as an indexed family of
`(spindleSpeed, limitingDepthOfCut)` pairs in `ℝ × ℝ`. -/
abbrev StabilityDiagram (n : ℕ) : Type := Fin n → ℝ × ℝ

/-- Constructs an `n`-point stability lobe diagram from a spindle-speed grid `Ω : Fin n → ℝ` and
a limiting stable axial depth-of-cut vector `b : Fin n → ℝ`. -/
def sldFromDepths {n : ℕ} (Ω b : Fin n → ℝ) : StabilityDiagram n :=
  fun i ↦ (Ω i, b i)

theorem sldFromDepths_def {n : ℕ} (Ω b : Fin n → ℝ) :
    sldFromDepths Ω b = fun i ↦ (Ω i, b i) :=
  rfl

@[simp, grind =]
theorem sldFromDepths_apply {n : ℕ} (Ω b : Fin n → ℝ) (i : Fin n) :
    sldFromDepths Ω b i = (Ω i, b i) :=
  rfl

@[simp, grind =]
theorem sldFromDepths_fst {n : ℕ} (Ω b : Fin n → ℝ) :
    Prod.fst ∘ sldFromDepths Ω b = Ω :=
  rfl

@[simp, grind =]
theorem sldFromDepths_snd {n : ℕ} (Ω b : Fin n → ℝ) :
    Prod.snd ∘ sldFromDepths Ω b = b :=
  rfl

/-- Two discretized stability lobe diagrams agree if and only if both their spindle-speed grids
and their limiting depth-of-cut vectors agree pointwise. -/
theorem sldFromDepths_inj_iff {n : ℕ} (Ω₁ b₁ Ω₂ b₂ : Fin n → ℝ) :
    sldFromDepths Ω₁ b₁ = sldFromDepths Ω₂ b₂ ↔ Ω₁ = Ω₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · exact congrArg Prod.fst (congrFun h i)
    · exact congrArg Prod.snd (congrFun h i)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Sharing a common spindle-speed grid `Ω`, two discretized stability lobe diagrams agree if and
only if their limiting axial depth-of-cut vectors agree. -/
@[simp, grind =]
theorem sldFromDepths_eq_iff {n : ℕ} (Ω b₁ b₂ : Fin n → ℝ) :
    sldFromDepths Ω b₁ = sldFromDepths Ω b₂ ↔ b₁ = b₂ := by
  simp [sldFromDepths_inj_iff]

/-! ### Pointwise Logarithmic Residual Kernel and Mean Log Absolute Error -/

/-- The shifted absolute residual `1 + |x - y|` is bounded below by `1`. -/
theorem one_le_one_add_abs_sub (x y : ℝ) : 1 ≤ 1 + |x - y| :=
  le_add_of_nonneg_right (abs_nonneg (x - y))

/-- The shifted absolute residual `1 + |x - y|` is strictly positive for all `x, y : ℝ`, ensuring
that `Real.log (1 + |x - y|)` never evaluates `Real.log` on `(-∞, 0]`. -/
theorem zero_lt_one_add_abs_sub (x y : ℝ) : 0 < 1 + |x - y| :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_abs_sub x y)

/-- The pointwise logarithmic absolute error `Real.log (1 + |x - y|)` is nonnegative. -/
theorem zero_le_log_one_add_abs_sub (x y : ℝ) : 0 ≤ Real.log (1 + |x - y|) :=
  Real.log_nonneg (one_le_one_add_abs_sub x y)

/-- The pointwise logarithmic absolute error `Real.log (1 + |x - y|)` vanishes if and only if
`x = y`. -/
@[grind =]
theorem log_one_add_abs_sub_eq_zero_iff (x y : ℝ) :
    Real.log (1 + |x - y|) = 0 ↔ x = y := by
  rw [Real.log_eq_zero]
  have h1 : 1 ≤ 1 + |x - y| := one_le_one_add_abs_sub x y
  constructor
  · rintro (h0 | h1eq | hm1)
    · linarith
    · have habs : |x - y| = 0 := by linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · linarith
  · rintro rfl
    simp

/-- The pointwise logarithmic absolute error `Real.log (1 + |x - y|)` is strictly positive if and
only if `x ≠ y`. -/
theorem log_one_add_abs_sub_pos_iff (x y : ℝ) :
    0 < Real.log (1 + |x - y|) ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (zero_le_log_one_add_abs_sub x y), ne_comm, Ne,
    log_one_add_abs_sub_eq_zero_iff]

/-- Pointwise triangle inequality for the logarithmic residual metric `log (1 + |x - y|)`. -/
theorem log_one_add_abs_sub_triangle (x y z : ℝ) :
    Real.log (1 + |x - z|) ≤ Real.log (1 + |x - y|) + Real.log (1 + |y - z|) := by
  rw [← Real.log_mul (zero_lt_one_add_abs_sub x y).ne' (zero_lt_one_add_abs_sub y z).ne']
  apply Real.log_le_log (zero_lt_one_add_abs_sub x z)
  have htri : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
  have hprod : 0 ≤ |x - y| * |y - z| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

/-- Pointwise upper bound `Real.log (1 + |x - y|) ≤ |x - y|` from concavity of the logarithm at
`1`. -/
theorem log_one_add_abs_sub_le_abs_sub (x y : ℝ) :
    Real.log (1 + |x - y|) ≤ |x - y| := by
  have h := Real.log_le_sub_one_of_pos (zero_lt_one_add_abs_sub x y)
  linarith

/-- Mean Log Absolute Error (MLAE) between an experimental limiting depth-of-cut vector `bExp` and
a predicted limiting depth-of-cut vector `bPred` across `n` spindle speeds:
`(1 / n) * ∑ i, log (1 + |bExp i - bPred i|)`. -/
noncomputable def mlaeError {n : ℕ} (bExp bPred : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + |bExp i - bPred i|)

theorem mlaeError_def {n : ℕ} (bExp bPred : Fin n → ℝ) :
    mlaeError bExp bPred = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + |bExp i - bPred i|) :=
  rfl

/-- Parameter-space MLAE objective evaluating a forward stability boundary model
`bModel : P → Fin n → ℝ` against reference depths `bExp : Fin n → ℝ` at candidate parameters
`p : P`. -/
noncomputable def mlaeObjective {n : ℕ} {P : Type*} (bModel : P → Fin n → ℝ)
    (bExp : Fin n → ℝ) (p : P) : ℝ :=
  mlaeError bExp (bModel p)

theorem mlaeObjective_def {n : ℕ} {P : Type*} (bModel : P → Fin n → ℝ) (bExp : Fin n → ℝ) :
    mlaeObjective bModel bExp = fun p ↦ mlaeError bExp (bModel p) :=
  rfl

@[simp, grind =]
theorem mlaeObjective_apply {n : ℕ} {P : Type*} (bModel : P → Fin n → ℝ)
    (bExp : Fin n → ℝ) (p : P) :
    mlaeObjective bModel bExp p = mlaeError bExp (bModel p) :=
  rfl

/-- The Mean Log Absolute Error is nonnegative for every sample size `n` and all depth vectors. -/
theorem mlaeError_nonneg {n : ℕ} (bExp bPred : Fin n → ℝ) : 0 ≤ mlaeError bExp bPred := by
  rw [mlaeError_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ zero_le_log_one_add_abs_sub (bExp i) (bPred i))

/-- The parameter-space MLAE objective is everywhere nonnegative. -/
theorem mlaeObjective_nonneg {n : ℕ} {P : Type*} (bModel : P → Fin n → ℝ)
    (bExp : Fin n → ℝ) (p : P) : 0 ≤ mlaeObjective bModel bExp p :=
  mlaeError_nonneg bExp (bModel p)

@[simp, grind =]
theorem mlaeError_self {n : ℕ} (b : Fin n → ℝ) : mlaeError b b = 0 := by
  simp [mlaeError_def]

@[simp]
theorem mlaeError_zero_len (bExp bPred : Fin 0 → ℝ) : mlaeError bExp bPred = 0 := by
  simp [mlaeError_def]

/-- Symmetry of the Mean Log Absolute Error. -/
theorem mlaeError_comm {n : ℕ} (bExp bPred : Fin n → ℝ) :
    mlaeError bExp bPred = mlaeError bPred bExp := by
  simp only [mlaeError_def, abs_sub_comm]

/-- For a nonempty spindle-speed grid (`0 < n`), the Mean Log Absolute Error vanishes if and only
if the experimental and predicted depth vectors coincide pointwise. -/
theorem mlaeError_eq_zero_iff {n : ℕ} (hn : 0 < n) (bExp bPred : Fin n → ℝ) :
    mlaeError bExp bPred = 0 ↔ bExp = bPred := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [mlaeError_def, mul_eq_zero, or_iff_right hn',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ zero_le_log_one_add_abs_sub (bExp i) (bPred i))]
  simp only [Finset.mem_univ, true_imp_iff, log_one_add_abs_sub_eq_zero_iff, funext_iff]

/-- For `0 < n`, the parameter-space MLAE objective vanishes at `p` if and only if the forward
model matches `bExp` exactly at `p`. -/
theorem mlaeObjective_eq_zero_iff {n : ℕ} {P : Type*} (hn : 0 < n) (bModel : P → Fin n → ℝ)
    (bExp : Fin n → ℝ) (p : P) :
    mlaeObjective bModel bExp p = 0 ↔ bModel p = bExp := by
  rw [mlaeObjective_apply, mlaeError_eq_zero_iff hn, eq_comm]

/-- For `0 < n`, the Mean Log Absolute Error is strictly positive if and only if `bExp ≠ bPred`. -/
theorem mlaeError_pos_iff {n : ℕ} (hn : 0 < n) (bExp bPred : Fin n → ℝ) :
    0 < mlaeError bExp bPred ↔ bExp ≠ bPred := by
  rw [lt_iff_le_and_ne, and_iff_right (mlaeError_nonneg bExp bPred), ne_comm, Ne,
    mlaeError_eq_zero_iff hn]

/-- Triangle inequality for the Mean Log Absolute Error, making `mlaeError` a genuine metric on
`Fin n → ℝ` for every `0 < n`. -/
theorem mlaeError_triangle {n : ℕ} (u v w : Fin n → ℝ) :
    mlaeError u w ≤ mlaeError u v + mlaeError v w := by
  rw [mlaeError_def, mlaeError_def, mlaeError_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact log_one_add_abs_sub_triangle (u i) (v i) (w i)

/-- Reverse triangle inequality (1-Lipschitz stability with respect to `mlaeError`): changing a
predicted boundary from `u` to `v` perturbs its MLAE against `bExp` by at most `mlaeError u v`. -/
theorem abs_mlaeError_sub_le {n : ℕ} (bExp u v : Fin n → ℝ) :
    |mlaeError bExp u - mlaeError bExp v| ≤ mlaeError u v := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [mlaeError_triangle bExp v u, mlaeError_comm v u]
  · linarith [mlaeError_triangle bExp u v]

/-- The Mean Log Absolute Error is bounded above by the Mean Absolute Error (MAE). -/
theorem mlaeError_le_mae {n : ℕ} (u v : Fin n → ℝ) :
    mlaeError u v ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |u i - v i| := by
  rw [mlaeError_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ log_one_add_abs_sub_le_abs_sub (u i) (v i))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Joint continuity of `mlaeError` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem continuous_mlaeError {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ mlaeError p.1 p.2) := by
  rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ mlaeError p.1 p.2) =
      fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + |p.1 i - p.2 i|) from rfl]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  refine Continuous.log ?_ fun p ↦ (zero_lt_one_add_abs_sub (p.1 i) (p.2 i)).ne'
  fun_prop

/-- Continuity of the parameter-space MLAE objective for any continuous forward boundary model
`bModel : P → Fin n → ℝ`. -/
theorem continuous_mlaeObjective {n : ℕ} {P : Type*} [TopologicalSpace P]
    {bModel : P → Fin n → ℝ} (hb : Continuous bModel) (bExp : Fin n → ℝ) :
    Continuous (mlaeObjective bModel bExp) := by
  rw [mlaeObjective_def]
  exact continuous_mlaeError.comp (continuous_const.prodMk hb)

/-- Continuity on a set `s` of the parameter-space MLAE objective for any forward boundary model
`bModel : P → Fin n → ℝ` continuous on `s`. -/
theorem continuousOn_mlaeObjective {n : ℕ} {P : Type*} [TopologicalSpace P] {s : Set P}
    {bModel : P → Fin n → ℝ} (hb : ContinuousOn bModel s) (bExp : Fin n → ℝ) :
    ContinuousOn (mlaeObjective bModel bExp) s := by
  have hcomp : mlaeObjective bModel bExp = (fun b : Fin n → ℝ ↦ mlaeError bExp b) ∘ bModel := rfl
  rw [hcomp]
  exact (continuous_mlaeObjective continuous_id bExp).comp_continuousOn hb

private lemma hasDerivAt_log_one_add_abs_sub_right {a : ℝ} {g : ℝ → ℝ} {g' t₀ : ℝ}
    (hg : HasDerivAt g g' t₀) (hne : g t₀ ≠ a) :
    HasDerivAt (fun t ↦ Real.log (1 + |a - g t|))
      (((g t₀ - a) / (|g t₀ - a| * (1 + |a - g t₀|))) * g') t₀ := by
  have hsub : HasDerivAt (fun t ↦ g t - a) g' t₀ := hg.sub_const a
  have hne' : g t₀ - a ≠ 0 := sub_ne_zero.mpr hne
  have habs : HasDerivAt (fun t ↦ |a - g t|) (((g t₀ - a) / |g t₀ - a|) * g') t₀ := by
    have heq : (fun t ↦ |a - g t|) = fun t ↦ |g t - a| := funext fun t ↦ abs_sub_comm a (g t)
    rw [heq]
    rcases lt_trichotomy (g t₀ - a) 0 with hlt | heq0 | hgt
    · have hsign : ((g t₀ - a) / |g t₀ - a|) * g' = -g' := by
        rw [abs_of_neg hlt, div_neg_eq_neg_div, div_self hne']
        ring
      rw [hsign]
      convert (hsub.hasFDerivAt.abs_of_neg hlt).hasDerivAt using 1
      simp
    · exact absurd heq0 hne'
    · have hsign : ((g t₀ - a) / |g t₀ - a|) * g' = g' := by
        rw [abs_of_pos hgt, div_self hne', one_mul]
      rw [hsign]
      convert (hsub.hasFDerivAt.abs_of_pos hgt).hasDerivAt using 1
      simp
  have h1 : HasDerivAt (fun t ↦ 1 + |a - g t|) (((g t₀ - a) / |g t₀ - a|) * g') t₀ := by
    simpa using habs.const_add 1
  have hpos : 1 + |a - g t₀| ≠ 0 := (zero_lt_one_add_abs_sub a (g t₀)).ne'
  convert h1.log hpos using 1
  field_simp [hne', hpos]

/-- Exact coordinate derivative of `mlaeError bExp` along coordinate `i` at any predicted depth
vector `bPred` with nonzero `i`-th residual (`bPred i ≠ bExp i`). -/
theorem hasDerivAt_mlaeError_coord {n : ℕ} (bExp bPred : Fin n → ℝ) (i : Fin n)
    (h : bPred i ≠ bExp i) :
    HasDerivAt (fun t ↦ mlaeError bExp (Function.update bPred i t))
      ((n : ℝ)⁻¹ * ((bPred i - bExp i) / (|bPred i - bExp i| * (1 + |bExp i - bPred i|))))
      (bPred i) := by
  classical
  have hsum : HasDerivAt
      (fun t ↦ ∑ j : Fin n, Real.log (1 + |bExp j - Function.update bPred i t j|))
      (∑ j : Fin n, if j = i then
          (bPred i - bExp i) / (|bPred i - bExp i| * (1 + |bExp i - bPred i|))
        else 0)
      (bPred i) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [ite_true]
      have hupd : (fun t ↦ Real.log (1 + |bExp j - Function.update bPred j t j|)) =
          fun t ↦ Real.log (1 + |bExp j - t|) := by
        ext t
        simp
      rw [hupd]
      simpa using hasDerivAt_log_one_add_abs_sub_right (hasDerivAt_id (bPred j)) h
    · simp only [hji, ite_false]
      have hupd : (fun t ↦ Real.log (1 + |bExp j - Function.update bPred i t j|)) =
          fun _ ↦ Real.log (1 + |bExp j - bPred j|) := by
        ext t
        simp [Function.update_of_ne hji]
      rw [hupd]
      exact hasDerivAt_const (bPred i) _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  simpa [mlaeError_def] using hsum.const_mul (n : ℝ)⁻¹

/-- Exact parameter derivative of `mlaeObjective bModel bExp` along a scalar parameter trajectory
`t ↦ bModel t` wherever every spindle-speed residual `bModel t₀ i - bExp i` is nonzero, matching
the parameter sensitivity `∂MLAE / ∂p_j` in Section 2, Equation (6). -/
theorem hasDerivAt_mlaeObjective_param {n : ℕ} (bModel : ℝ → Fin n → ℝ) (bModel' : Fin n → ℝ)
    (bExp : Fin n → ℝ) (t₀ : ℝ) (hderiv : ∀ i, HasDerivAt (fun t ↦ bModel t i) (bModel' i) t₀)
    (hne : ∀ i, bModel t₀ i ≠ bExp i) :
    HasDerivAt (mlaeObjective bModel bExp)
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((bModel t₀ i - bExp i) / (|bModel t₀ i - bExp i| * (1 + |bExp i - bModel t₀ i|))) *
          bModel' i) t₀ := by
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin n, Real.log (1 + |bExp i - bModel t i|))
      (∑ i : Fin n,
        ((bModel t₀ i - bExp i) / (|bModel t₀ i - bExp i| * (1 + |bExp i - bModel t₀ i|))) *
          bModel' i) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_log_one_add_abs_sub_right (hderiv i) (hne i)
  simpa [mlaeObjective_def, mlaeError_def] using hsum.const_mul (n : ℝ)⁻¹

/-! ### Critical-Point Weighted MLAE -/

/-- Critical-point weighted Mean Log Absolute Error assigning weight `w i` to spindle-speed index
`i`: `∑ i, w i * log (1 + |bExp i - bPred i|)`. -/
noncomputable def weightedMlaeError {n : ℕ} (w : Fin n → ℝ) (bExp bPred : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * Real.log (1 + |bExp i - bPred i|)

theorem weightedMlaeError_def {n : ℕ} (w bExp bPred : Fin n → ℝ) :
    weightedMlaeError w bExp bPred = ∑ i : Fin n, w i * Real.log (1 + |bExp i - bPred i|) :=
  rfl

@[simp, grind =]
theorem weightedMlaeError_self {n : ℕ} (w b : Fin n → ℝ) :
    weightedMlaeError w b b = 0 := by
  simp [weightedMlaeError_def]

@[simp, grind =]
theorem weightedMlaeError_zero_weights {n : ℕ} (bExp bPred : Fin n → ℝ) :
    weightedMlaeError 0 bExp bPred = 0 := by
  simp [weightedMlaeError_def]

/-- Under uniform weights `w i = 1 / n`, `weightedMlaeError` reduces identically to `mlaeError`. -/
@[simp, grind =]
theorem weightedMlaeError_uniform {n : ℕ} (bExp bPred : Fin n → ℝ) :
    weightedMlaeError (fun _ ↦ (n : ℝ)⁻¹) bExp bPred = mlaeError bExp bPred := by
  rw [weightedMlaeError_def, mlaeError_def, Finset.mul_sum]

/-- Nonnegativity of `weightedMlaeError` for nonnegative weight vectors `w`. -/
theorem weightedMlaeError_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (bExp bPred : Fin n → ℝ) : 0 ≤ weightedMlaeError w bExp bPred :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (zero_le_log_one_add_abs_sub (bExp i) (bPred i))

/-- Symmetry of `weightedMlaeError` in its boundary depth arguments. -/
theorem weightedMlaeError_comm {n : ℕ} (w bExp bPred : Fin n → ℝ) :
    weightedMlaeError w bExp bPred = weightedMlaeError w bPred bExp := by
  simp only [weightedMlaeError_def, abs_sub_comm]

/-- Triangle inequality for `weightedMlaeError` under nonnegative weights `∀ i, 0 ≤ w i`. -/
theorem weightedMlaeError_triangle {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u v z : Fin n → ℝ) :
    weightedMlaeError w u z ≤ weightedMlaeError w u v + weightedMlaeError w v z := by
  rw [weightedMlaeError_def, weightedMlaeError_def, weightedMlaeError_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (log_one_add_abs_sub_triangle (u i) (v i) (z i)) (hw i)

/-- Under strictly positive weights `∀ i, 0 < w i`, `weightedMlaeError w bExp bPred` vanishes if
and only if `bExp = bPred`. -/
theorem weightedMlaeError_eq_zero_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (bExp bPred : Fin n → ℝ) :
    weightedMlaeError w bExp bPred = 0 ↔ bExp = bPred := by
  rw [weightedMlaeError_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    mul_nonneg (hw i).le (zero_le_log_one_add_abs_sub (bExp i) (bPred i)))]
  constructor
  · intro h
    ext i
    have hi := mul_eq_zero.mp (h i (Finset.mem_univ i))
    exact (log_one_add_abs_sub_eq_zero_iff (bExp i) (bPred i)).mp
      (hi.resolve_left (hw i).ne')
  · rintro rfl
    simp

/-- Mass-preserving weight transfer that shifts weight `δ` from a regular grid index `iReg` to a
critical-point lobe index `iCrit`. -/
def shiftWeight {n : ℕ} (w : Fin n → ℝ) (iCrit iReg : Fin n) (δ : ℝ) : Fin n → ℝ :=
  fun k ↦ w k + (if k = iCrit then δ else 0) - (if k = iReg then δ else 0)

theorem shiftWeight_def {n : ℕ} (w : Fin n → ℝ) (iCrit iReg : Fin n) (δ : ℝ) :
    shiftWeight w iCrit iReg δ =
      fun k ↦ w k + (if k = iCrit then δ else 0) - (if k = iReg then δ else 0) :=
  rfl

@[simp, grind =]
theorem shiftWeight_apply {n : ℕ} (w : Fin n → ℝ) (iCrit iReg : Fin n) (δ : ℝ) (k : Fin n) :
    shiftWeight w iCrit iReg δ k =
      w k + (if k = iCrit then δ else 0) - (if k = iReg then δ else 0) :=
  rfl

/-- Shifting weight `δ` from `iReg` to `iCrit` preserves the total weight sum `∑ k, w k`. -/
@[grind =]
theorem sum_shiftWeight {n : ℕ} (w : Fin n → ℝ) (iCrit iReg : Fin n) (δ : ℝ) :
    ∑ k : Fin n, shiftWeight w iCrit iReg δ k = ∑ k : Fin n, w k := by
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Shifting a nonnegative amount `0 ≤ δ ≤ w iReg` from `iReg` to `iCrit` preserves nonnegativity
of all weights. -/
theorem shiftWeight_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) {iCrit iReg : Fin n}
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ w iReg) (k : Fin n) :
    0 ≤ shiftWeight w iCrit iReg δ k := by
  rw [shiftWeight_apply]
  by_cases hkr : k = iReg
  · subst hkr
    split_ifs <;> linarith [hw k]
  · simp only [hkr, ite_false, sub_zero]
    split_ifs <;> linarith [hw k]

/-- Exact increment in `weightedMlaeError` produced by shifting weight `δ` from `iReg` to
`iCrit`. -/
theorem weightedMlaeError_shiftWeight_sub {n : ℕ} (w bExp bPred : Fin n → ℝ)
    (iCrit iReg : Fin n) (δ : ℝ) :
    weightedMlaeError (shiftWeight w iCrit iReg δ) bExp bPred -
        weightedMlaeError w bExp bPred =
      δ * (Real.log (1 + |bExp iCrit - bPred iCrit|) -
        Real.log (1 + |bExp iReg - bPred iReg|)) := by
  rw [weightedMlaeError_def, weightedMlaeError_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin n,
      shiftWeight w iCrit iReg δ k * Real.log (1 + |bExp k - bPred k|) -
          w k * Real.log (1 + |bExp k - bPred k|) =
        (if k = iCrit then δ * Real.log (1 + |bExp k - bPred k|) else 0) -
          (if k = iReg then δ * Real.log (1 + |bExp k - bPred k|) else 0) := by
    intro k
    rw [shiftWeight_apply]
    split_ifs <;> ring
  simp_rw [hterm]
  simp [Finset.sum_sub_distrib]
  ring

/-- Shifting positive weight `0 < δ` from a smaller-error grid index `iReg` to a critical-point
index `iCrit` with strictly larger depth residual strictly amplifies `weightedMlaeError`. -/
theorem weightedMlaeError_lt_shiftWeight {n : ℕ} (w bExp bPred : Fin n → ℝ)
    {iCrit iReg : Fin n} {δ : ℝ} (hδ : 0 < δ)
    (hcrit : |bExp iReg - bPred iReg| < |bExp iCrit - bPred iCrit|) :
    weightedMlaeError w bExp bPred <
      weightedMlaeError (shiftWeight w iCrit iReg δ) bExp bPred := by
  rw [← sub_pos, weightedMlaeError_shiftWeight_sub]
  refine mul_pos hδ (sub_pos.mpr ?_)
  exact Real.log_lt_log (zero_lt_one_add_abs_sub (bExp iReg) (bPred iReg)) (by linarith)

/-- Reallocating positive weight `0 < δ` from a smaller-residual point `iReg` to a larger-residual
critical point `iCrit` starting from the uniform `1 / n` weights strictly increases the objective
above the unweighted `mlaeError`. -/
theorem mlaeError_lt_weightedMlaeError_shiftWeight {n : ℕ} (bExp bPred : Fin n → ℝ)
    {iCrit iReg : Fin n} {δ : ℝ} (hδ : 0 < δ)
    (hcrit : |bExp iReg - bPred iReg| < |bExp iCrit - bPred iCrit|) :
    mlaeError bExp bPred <
      weightedMlaeError (shiftWeight (fun _ ↦ (n : ℝ)⁻¹) iCrit iReg δ) bExp bPred := by
  rw [← weightedMlaeError_uniform]
  exact weightedMlaeError_lt_shiftWeight (fun _ ↦ (n : ℝ)⁻¹) bExp bPred hδ hcrit

/-! ### Mean Squared Error and the MLAE–MSE Bridge -/

/-- Mean Squared Error (MSE) between an original limiting depth-of-cut vector `bOrig` and a
perturbed limiting depth-of-cut vector `bMod` across `n` spindle speeds:
`(1 / n) * ∑ i, (bOrig i - bMod i) ^ 2`. -/
noncomputable def mseError {n : ℕ} (bOrig bMod : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (bOrig i - bMod i) ^ 2

theorem mseError_def {n : ℕ} (bOrig bMod : Fin n → ℝ) :
    mseError bOrig bMod = (n : ℝ)⁻¹ * ∑ i : Fin n, (bOrig i - bMod i) ^ 2 :=
  rfl

/-- Nonnegativity of `mseError` for all boundary vectors. -/
theorem mseError_nonneg {n : ℕ} (bOrig bMod : Fin n → ℝ) : 0 ≤ mseError bOrig bMod := by
  rw [mseError_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (bOrig i - bMod i))

@[simp, grind =]
theorem mseError_self {n : ℕ} (b : Fin n → ℝ) : mseError b b = 0 := by
  simp [mseError_def]

@[simp]
theorem mseError_zero_len (bOrig bMod : Fin 0 → ℝ) : mseError bOrig bMod = 0 := by
  simp [mseError_def]

/-- Symmetry of `mseError`. -/
theorem mseError_comm {n : ℕ} (bOrig bMod : Fin n → ℝ) :
    mseError bOrig bMod = mseError bMod bOrig := by
  simp only [mseError_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `0 < n`, `mseError bOrig bMod` vanishes if and only if `bOrig = bMod`. -/
theorem mseError_eq_zero_iff {n : ℕ} (hn : 0 < n) (bOrig bMod : Fin n → ℝ) :
    mseError bOrig bMod = 0 ↔ bOrig = bMod := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [mseError_def, mul_eq_zero, or_iff_right hn',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (bOrig i - bMod i))]
  simp [sub_eq_zero, funext_iff]

/-- For `0 < n`, `mseError bOrig bMod` is strictly positive if and only if `bOrig ≠ bMod`. -/
theorem mseError_pos_iff {n : ℕ} (hn : 0 < n) (bOrig bMod : Fin n → ℝ) :
    0 < mseError bOrig bMod ↔ bOrig ≠ bMod := by
  rw [lt_iff_le_and_ne, and_iff_right (mseError_nonneg bOrig bMod), ne_comm, Ne,
    mseError_eq_zero_iff hn]

/-- Homogeneous quadratic scaling of `mseError` under relative scaling `(1 + ε) • b` of the depth
boundary. -/
theorem mseError_smul_right {n : ℕ} (b : Fin n → ℝ) (ε : ℝ) :
    mseError b ((1 + ε) • b) = ε ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (b i) ^ 2) := by
  rw [mseError_def]
  have hterm : ∀ i : Fin n, (b i - ((1 + ε) • b) i) ^ 2 = ε ^ 2 * (b i) ^ 2 := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Joint continuity of `mseError` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem continuous_mseError {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ mseError p.1 p.2) := by
  rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ mseError p.1 p.2) =
      fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.1 i - p.2 i) ^ 2 from rfl]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  fun_prop

/-- Cauchy-Schwarz inequality bounding the Mean Absolute Error by the root Mean Squared Error
`Real.sqrt (mseError u v)` for `0 < n`. -/
theorem mae_le_sqrt_mseError {n : ℕ} (hn : 0 < n) (u v : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, |u i - v i| ≤ Real.sqrt (mseError u v) := by
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i : Fin n, |u i - v i| * 1) ^ 2 ≤
      (∑ i : Fin n, |u i - v i| ^ 2) * (∑ _i : Fin n, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |u i - v i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [mseError_def, mul_pow]
  calc
    ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, |u i - v i|) ^ 2
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((∑ i : Fin n, (u i - v i) ^ 2) * n) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (u i - v i) ^ 2 := by
      field_simp [hn_ne]

/-- Jensen concavity bound for `x ↦ log (1 + x)`: for `0 < n`, the Mean Log Absolute Error is at
most `log (1 + MAE)`. -/
theorem mlaeError_le_log_one_add_mae {n : ℕ} (hn : 0 < n) (u v : Fin n → ℝ) :
    mlaeError u v ≤ Real.log (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, |u i - v i|) := by
  set μ : ℝ := 1 + (n : ℝ)⁻¹ * ∑ i : Fin n, |u i - v i|
  have hmae_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |u i - v i| :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i - v i))
  have hμ_pos : 0 < μ := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hpt : ∀ i : Fin n,
      Real.log (1 + |u i - v i|) ≤ Real.log μ + (1 + |u i - v i|) / μ - 1 := by
    intro i
    have hxi : 0 < 1 + |u i - v i| := zero_lt_one_add_abs_sub (u i) (v i)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hxi hμ_pos)
    rw [Real.log_div hxi.ne' hμ_pos.ne'] at hlog
    linarith
  have hsum : ∑ i : Fin n, Real.log (1 + |u i - v i|) ≤
      ∑ i : Fin n, (Real.log μ + (1 + |u i - v i|) / μ - 1) :=
    Finset.sum_le_sum fun i _ ↦ hpt i
  have hsum_rhs : ∑ i : Fin n, (Real.log μ + (1 + |u i - v i|) / μ - 1) = n * Real.log μ := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    have hnum : (n : ℝ) + ∑ x : Fin n, |u x - v x| = n * μ := by
      simp only [μ]
      field_simp [hn_ne]
    rw [hnum, mul_div_cancel_right₀ (n : ℝ) hμ_pos.ne']
    ring
  rw [hsum_rhs] at hsum
  rw [mlaeError_def]
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + |u i - v i|)
        ≤ (n : ℝ)⁻¹ * (n * Real.log μ) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = Real.log μ := inv_mul_cancel_left₀ hn_ne (Real.log μ)

/-- Exact Jensen and Cauchy-Schwarz bridge between Section 2's MLAE objective and Section 3.2's
MSE sensitivity measure: for `0 < n`, `mlaeError u v ≤ log (1 + √(mseError u v))`. -/
theorem mlaeError_le_log_one_add_sqrt_mseError {n : ℕ} (hn : 0 < n) (u v : Fin n → ℝ) :
    mlaeError u v ≤ Real.log (1 + Real.sqrt (mseError u v)) := by
  refine (mlaeError_le_log_one_add_mae hn u v).trans ?_
  have hmae_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |u i - v i| :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i - v i))
  apply Real.log_le_log (by linarith)
  linarith [mae_le_sqrt_mseError hn u v]

/-- Direct root-mean-square bound `mlaeError u v ≤ √(mseError u v)` for `0 < n`. -/
theorem mlaeError_le_sqrt_mseError {n : ℕ} (hn : 0 < n) (u v : Fin n → ℝ) :
    mlaeError u v ≤ Real.sqrt (mseError u v) :=
  (mlaeError_le_mae u v).trans (mae_le_sqrt_mseError hn u v)

/-! ### Finite-Sample Monte Carlo Path Aggregators -/

/-- Empirical Monte Carlo path mean `(1 / N) * ∑ k, x k` aggregating `N` simulation outcomes
(`meanMSE_j` in Algorithm 2). -/
noncomputable def pathMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, x k

/-- Empirical Monte Carlo path variance `(1 / N) * ∑ k, (x k - pathMean x) ^ 2` across `N`
simulation outcomes. -/
noncomputable def pathVariance {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, (x k - pathMean x) ^ 2

/-- Empirical Monte Carlo path standard deviation `√(pathVariance x)` across `N` simulation
outcomes (`stdMSE_j` in Algorithm 2). -/
noncomputable def pathStd {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (pathVariance x)

theorem pathMean_def {N : ℕ} (x : Fin N → ℝ) :
    pathMean x = (N : ℝ)⁻¹ * ∑ k : Fin N, x k :=
  rfl

theorem pathVariance_def {N : ℕ} (x : Fin N → ℝ) :
    pathVariance x = (N : ℝ)⁻¹ * ∑ k : Fin N, (x k - pathMean x) ^ 2 :=
  rfl

theorem pathStd_def {N : ℕ} (x : Fin N → ℝ) :
    pathStd x = Real.sqrt (pathVariance x) :=
  rfl

@[simp]
theorem pathMean_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    pathMean (fun _ : Fin N ↦ c) = c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [pathMean_def, hN']

@[simp, grind =]
theorem pathMean_zero (N : ℕ) : pathMean (0 : Fin N → ℝ) = 0 := by
  simp [pathMean_def]

/-- Additivity of the empirical Monte Carlo path mean. -/
theorem pathMean_add {N : ℕ} (x y : Fin N → ℝ) :
    pathMean (x + y) = pathMean x + pathMean y := by
  simp [pathMean_def, Finset.sum_add_distrib, mul_add]

/-- Linearity of `pathMean` under subtraction. -/
theorem pathMean_sub {N : ℕ} (x y : Fin N → ℝ) :
    pathMean (x - y) = pathMean x - pathMean y := by
  simp [pathMean_def, Finset.sum_sub_distrib, mul_sub]

/-- Homogeneous scaling of the empirical Monte Carlo path mean. -/
theorem pathMean_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    pathMean (c • x) = c * pathMean x := by
  simp only [pathMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Nonnegativity of `pathMean` for nonnegative path samples. -/
theorem pathMean_nonneg {N : ℕ} {x : Fin N → ℝ} (hx : ∀ k, 0 ≤ x k) : 0 ≤ pathMean x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun k _ ↦ hx k)

/-- For `0 < N`, the centered deviations `x k - pathMean x` sum to zero. -/
theorem sum_sub_pathMean_eq_zero {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    ∑ k : Fin N, (x k - pathMean x) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, pathMean_def]
  field_simp [hN']
  ring

/-- Nonnegativity of the empirical path variance `pathVariance x` (guarding `Real.sqrt` in
`pathStd`). -/
theorem pathVariance_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ pathVariance x := by
  rw [pathVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k - pathMean x))

/-- Nonnegativity of the empirical path standard deviation `pathStd x`. -/
theorem pathStd_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ pathStd x :=
  Real.sqrt_nonneg (pathVariance x)

@[simp, grind =]
theorem pathStd_sq {N : ℕ} (x : Fin N → ℝ) : (pathStd x) ^ 2 = pathVariance x :=
  Real.sq_sqrt (pathVariance_nonneg x)

/-- The empirical path variance equals `mseError` against the constant vector `pathMean x`. -/
theorem pathVariance_eq_mseError_pathMean {N : ℕ} (x : Fin N → ℝ) :
    pathVariance x = mseError x (fun _ ↦ pathMean x) :=
  rfl

/-- Koenig-Huygens second-moment decomposition: for `0 < N`, the empirical path variance equals
the mean of squares minus the square of the path mean. -/
theorem pathVariance_eq_pathMean_sq_sub_sq_pathMean {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    pathVariance x = pathMean (fun k ↦ (x k) ^ 2) - (pathMean x) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp : ∑ k : Fin N, (x k - pathMean x) ^ 2 =
      ∑ k : Fin N, (x k) ^ 2 - 2 * pathMean x * ∑ k : Fin N, x k +
        N * (pathMean x) ^ 2 := by
    have hterm : ∀ k : Fin N,
        (x k - pathMean x) ^ 2 =
          (x k) ^ 2 - 2 * pathMean x * x k + (pathMean x) ^ 2 := fun k ↦ by ring
    simp_rw [hterm]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_x : ∑ k : Fin N, x k = N * pathMean x := by
    rw [pathMean_def]
    field_simp [hN']
  rw [pathVariance_def, hexp, hsum_x]
  rw [show pathMean (fun k ↦ (x k) ^ 2) = (N : ℝ)⁻¹ * ∑ k : Fin N, (x k) ^ 2 from rfl]
  field_simp [hN']
  ring

/-- Empirical bias-variance (Pythagorean) decomposition: for `0 < N` and any scalar `c`,
`mseError x (fun _ ↦ c) = pathVariance x + (pathMean x - c) ^ 2`. -/
theorem mseError_const_eq_pathVariance_add_sq {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (c : ℝ) :
    mseError x (fun _ ↦ c) = pathVariance x + (pathMean x - c) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ k : Fin N,
      (x k - c) ^ 2 =
        (x k - pathMean x) ^ 2 + 2 * (pathMean x - c) * (x k - pathMean x) +
          (pathMean x - c) ^ 2 := fun k ↦ by ring
  rw [mseError_def, pathVariance_def]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_pathMean_eq_zero hN x, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']

/-- Gauss-Markov empirical optimality: `pathMean x` minimizes `mseError x (fun _ ↦ c)` over all
constants `c : ℝ`. -/
theorem pathVariance_le_mseError_const {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (c : ℝ) :
    pathVariance x ≤ mseError x (fun _ ↦ c) := by
  rw [mseError_const_eq_pathVariance_add_sq hN x c]
  exact le_add_of_nonneg_right (sq_nonneg (pathMean x - c))

/-- Translation equivariance of `pathMean` for `0 < N`. -/
theorem pathMean_add_const {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (c : ℝ) :
    pathMean (fun k ↦ x k + c) = pathMean x + c := by
  change pathMean (x + fun _ ↦ c) = pathMean x + c
  rw [pathMean_add, pathMean_const hN]

/-- Translation invariance of `pathVariance` for `0 < N`. -/
theorem pathVariance_add_const {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (c : ℝ) :
    pathVariance (fun k ↦ x k + c) = pathVariance x := by
  simp only [pathVariance_def, pathMean_add_const hN x c]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Translation invariance of `pathStd` for `0 < N`. -/
theorem pathStd_add_const {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (c : ℝ) :
    pathStd (fun k ↦ x k + c) = pathStd x := by
  rw [pathStd_def, pathStd_def, pathVariance_add_const hN x c]

/-- Quadratic homogeneity of `pathVariance` under scalar multiplication. -/
theorem pathVariance_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    pathVariance (c • x) = c ^ 2 * pathVariance x := by
  rw [pathVariance_def, pathVariance_def, pathMean_smul]
  have hterm : ∀ k : Fin N, ((c • x) k - c * pathMean x) ^ 2 = c ^ 2 * (x k - pathMean x) ^ 2 := by
    intro k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Absolute-homogeneous scaling of `pathStd` under arbitrary scalar multiplication `c : ℝ`. -/
theorem pathStd_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    pathStd (c • x) = |c| * pathStd x := by
  rw [pathStd_def, pathStd_def, pathVariance_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Positive-homogeneous scaling of `pathStd` under nonnegative scalar multiplication `0 ≤ c`. -/
theorem pathStd_smul_of_nonneg {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin N → ℝ) :
    pathStd (c • x) = c * pathStd x := by
  rw [pathStd_smul, abs_of_nonneg hc]

/-- For `0 < N`, `pathVariance x = 0` if and only if all `N` path outcomes coincide. -/
theorem pathVariance_eq_zero_iff {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    pathVariance x = 0 ↔ ∀ j k : Fin N, x j = x k := by
  have hN' : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  constructor
  · intro h
    rw [pathVariance_def, mul_eq_zero, or_iff_right hN',
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (x k - pathMean x))] at h
    intro j k
    have hj : x j = pathMean x := sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))
    have hk : x k = pathMean x := sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))
    exact hj.trans hk.symm
  · intro hconst
    cases N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ m =>
      have hx : x = fun _ ↦ x 0 := funext fun j ↦ hconst j 0
      rw [hx, pathVariance_def, pathMean_const hN]
      simp

/-- For `0 < N`, the Monte Carlo path standard deviation `pathStd x` vanishes if and only if all
`N` path outcomes coincide. -/
theorem pathStd_eq_zero_iff {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    pathStd x = 0 ↔ ∀ j k : Fin N, x j = x k := by
  rw [pathStd_def, Real.sqrt_eq_zero (pathVariance_nonneg x), pathVariance_eq_zero_iff hN]

/-! ### Concrete Three-Point Stability Lobe and Monte Carlo Benchmarks -/

/-- Three-point benchmark experimental limiting depth-of-cut profile `[2, 5, 3]` with an interior
lobe peak at index `1`. -/
def benchmarkDepthExp : Fin 3 → ℝ := ![2, 5, 3]

/-- Three-point benchmark predicted limiting depth-of-cut profile `[2, 8, 4]` with zero residual
at index `0`, peak critical-point residual `3` at index `1`, and moderate residual `1` at index
`2`. -/
def benchmarkDepthPred : Fin 3 → ℝ := ![2, 8, 4]

theorem benchmarkDepthExp_def : benchmarkDepthExp = ![2, 5, 3] :=
  rfl

theorem benchmarkDepthPred_def : benchmarkDepthPred = ![2, 8, 4] :=
  rfl

/-- Closed-form evaluation of `mlaeError` on the three-point lobe benchmark:
`mlaeError ![2, 5, 3] ![2, 8, 4] = log 2`. -/
theorem mlaeError_benchmark :
    mlaeError benchmarkDepthExp benchmarkDepthPred = Real.log 2 := by
  rw [mlaeError_def, Fin.sum_univ_three]
  change ((3 : ℕ) : ℝ)⁻¹ *
      (Real.log (1 + |(2 : ℝ) - 2|) + Real.log (1 + |(5 : ℝ) - 8|) +
        Real.log (1 + |(3 : ℝ) - 4|)) = Real.log 2
  have h0 : (1 : ℝ) + |(2 : ℝ) - 2| = 1 := by norm_num
  have h1 : (1 : ℝ) + |(5 : ℝ) - 8| = 2 ^ 2 := by norm_num
  have h2 : (1 : ℝ) + |(3 : ℝ) - 4| = 2 := by norm_num
  rw [h0, h1, h2, Real.log_one, Real.log_pow]
  push_cast
  ring

/-- Closed-form evaluation of `weightedMlaeError` on the three-point lobe benchmark when shifting
weight `1 / 6` from index `2` (residual `1`) to the critical lobe peak at index `1` (residual
`3`), giving `(7 / 6) * log 2`. -/
theorem weightedMlaeError_benchmark_crit :
    weightedMlaeError (shiftWeight (fun _ ↦ (3 : ℝ)⁻¹) 1 2 (6 : ℝ)⁻¹)
        benchmarkDepthExp benchmarkDepthPred =
      (7 / 6 : ℝ) * Real.log 2 := by
  have hsub := weightedMlaeError_shiftWeight_sub (fun _ ↦ (3 : ℝ)⁻¹)
    benchmarkDepthExp benchmarkDepthPred 1 2 (6 : ℝ)⁻¹
  have hunif : weightedMlaeError (fun _ ↦ (3 : ℝ)⁻¹) benchmarkDepthExp benchmarkDepthPred =
      mlaeError benchmarkDepthExp benchmarkDepthPred := by
    simpa using weightedMlaeError_uniform benchmarkDepthExp benchmarkDepthPred
  rw [hunif, mlaeError_benchmark] at hsub
  change weightedMlaeError (shiftWeight (fun _ ↦ (3 : ℝ)⁻¹) 1 2 (6 : ℝ)⁻¹)
        benchmarkDepthExp benchmarkDepthPred - Real.log 2 =
      (6 : ℝ)⁻¹ * (Real.log (1 + |(5 : ℝ) - 8|) - Real.log (1 + |(3 : ℝ) - 4|)) at hsub
  have h1 : (1 : ℝ) + |(5 : ℝ) - 8| = 2 ^ 2 := by norm_num
  have h2 : (1 : ℝ) + |(3 : ℝ) - 4| = 2 := by norm_num
  rw [h1, h2, Real.log_pow] at hsub
  push_cast at hsub
  linarith

/-- Strict amplification on the three-point benchmark: shifting weight `1 / 6` toward the lobe
peak strictly increases the objective from `log 2` to `(7 / 6) * log 2`. -/
theorem mlaeError_lt_weightedMlaeError_benchmark :
    mlaeError benchmarkDepthExp benchmarkDepthPred <
      weightedMlaeError (shiftWeight (fun _ ↦ (3 : ℝ)⁻¹) 1 2 (6 : ℝ)⁻¹)
        benchmarkDepthExp benchmarkDepthPred := by
  rw [mlaeError_benchmark, weightedMlaeError_benchmark_crit]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Closed-form evaluation of `mseError` on the three-point lobe benchmark:
`mseError ![2, 5, 3] ![2, 8, 4] = 10 / 3`. -/
theorem mseError_benchmark :
    mseError benchmarkDepthExp benchmarkDepthPred = 10 / 3 := by
  rw [mseError_def, benchmarkDepthExp_def, benchmarkDepthPred_def, Fin.sum_univ_three]
  norm_num [Matrix.vecHead, Matrix.vecTail]

/-- Non-constant three-path Monte Carlo MSE sample `[1, 4, 7]` for aggregator verification. -/
def benchmarkPathMse : Fin 3 → ℝ := ![1, 4, 7]

theorem benchmarkPathMse_def : benchmarkPathMse = ![1, 4, 7] :=
  rfl

/-- Exact evaluation `pathMean ![1, 4, 7] = 4`. -/
theorem pathMean_benchmarkPathMse : pathMean benchmarkPathMse = 4 := by
  rw [pathMean_def, benchmarkPathMse_def, Fin.sum_univ_three]
  norm_num [Matrix.vecHead, Matrix.vecTail]

/-- Exact evaluation `pathVariance ![1, 4, 7] = 6`. -/
theorem pathVariance_benchmarkPathMse : pathVariance benchmarkPathMse = 6 := by
  rw [pathVariance_def, pathMean_benchmarkPathMse, benchmarkPathMse_def, Fin.sum_univ_three]
  norm_num [Matrix.vecHead, Matrix.vecTail]

/-- Exact evaluation `pathStd ![1, 4, 7] = √6`. -/
theorem pathStd_benchmarkPathMse : pathStd benchmarkPathMse = Real.sqrt 6 := by
  rw [pathStd_def, pathVariance_benchmarkPathMse]

/-- Strict two-sided rational enclosure `2 < pathStd ![1, 4, 7] < 3` confirming non-degeneracy of
the empirical dispersion on the three-path sample. -/
theorem pathStd_benchmarkPathMse_bounds :
    2 < pathStd benchmarkPathMse ∧ pathStd benchmarkPathMse < 3 := by
  rw [pathStd_benchmarkPathMse]
  constructor
  · rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Papers.arxiv_2407_10202

end
