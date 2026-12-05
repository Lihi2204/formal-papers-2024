module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Schöbi, Nicolas Lanzetti, Florian
   Dörfler, Raffaello D'Andrea, Antonio Terpin, "Distributionally Robust Linear Quadratic
   Gaussian Regulator with Stationary Distributions", arXiv:2410.22826,
   https://arxiv.org/abs/2410.22826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GelbrichBall

import Mathlib.Probability.Independence.Integration

/-!
# Motivating Example: Stationary vs. Nonstationary DR-LQG

Formalization of the motivating two-step linear-quadratic-Gaussian control example in
`sections/introduction/related.tex`, comparing the stationary
distributionally robust LQG problem (`eq:dr-control-problem`) against the time-varying
(nonstationary) formulation (`eq:dr-control-problem:nonstationary`):

1. **System & Ambiguity Setup**: Two-dimensional state (`n = 2`), scalar input (`m = 1`), scalar
   output (`p = 1`), horizon `T = 2`, deterministic initial state `x₀ = 0`, dynamics
   `x_{t+1} = [[0, -1], [1, 0]] x_t + [[1], [0]] u_t + v_t`, `y_t = [[0, 1]] x_t + w_t`,
   quadratic stage/terminal cost `10 (x₂)_0^2 + u₀^2 + u₁^2`, and Gelbrich covariance balls
   `gelbrichCovBall I₂ 5` and `gelbrichCovBall I₁ 1`.
2. **Exact Expected Cost & Uniform Optimality of `κ₀ = κ₁ = 0`**: Both on any probability space
   with independent zero-mean square-integrable disturbances
   (`integral_motivatingTrajectoryCost_eq`) and via closed-loop covariance propagation
   (`motivatingExpectedCostCov_eq`), the expected cost equals
   `(κ₀^2 + 11 κ₁^2) (Sv₀)_{0,0} + (11 κ₂^2 - 20 κ₂ + 10) (Sv₀)_{1,1} +
   11 κ₂^2 (Sw₁)_{0,0} + 10 (Sv₁)_{0,0}`, establishing uniform optimality of `κ₀ = κ₁ = 0`.
3. **Nonstationary Minimax Solution**: Over independent Gelbrich balls at `t = 0, 1`, the minimax
   value equals `4680 / 11 = 425 + 5 / 11`, uniquely achieved by `(κ₀†, κ₁†, κ₂†) = (0, 0, 9 / 11)`
   and worst-case time-varying covariances `Sv₀ = diag(1, 36)`, `Sv₁ = diag(36, 1)`,
   `Sw₀ = Sw₁ = 4`.
4. **Stationary Suboptimality of the Nonstationary Policy**: Under stationary disturbances
   (`Sv₀ = Sv₁ = Sv`, `Sw₀ = Sw₁ = Sw`), deploying `κ₂† = 9 / 11` incurs worst-case cost at least
   `361 + 324 / 11 > 390`, whereas `κ₂ = 7 / 20` achieves worst-case cost `< 373`, proving
   `inf_κ sup_S J_stat(κ, S) < 373 < 390 < sup_S J_stat(κ†, S)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `motivatingA`, `motivatingB`, `motivatingC`, `motivatingQ₂`, `motivatingR₀`, `motivatingR₁`
- `motivatingTrajectoryCost`, `motivatingExpectedCostCov`, `motivatingExpectedCostCov_eq`
- `integral_motivatingTrajectoryCost_eq`, `motivatingExpectedCostCov_zero_zero_le`
- `motivatingProcessCovBall`, `motivatingMeasCovBall`
- `motivatingNonstatMinimax`, `motivatingStatLowerBound_nonstatPolicy`
- `motivatingStatUpperBound_tunedPolicy`, `motivating_stationary_suboptimality_gap`

## Source correspondence

`sections/introduction/related.tex` (lines 77–145).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder

namespace Papers.arxiv_2410_22826

/-! ### 1. System Dynamics, Cost Matrices, Linear Policies, and Ambiguity Sets -/

/-- State transition matrix `A = [[0, -1], [1, 0]]` of the motivating example. -/
@[expose] def motivatingA : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Control input matrix `B = [[1], [0]]` of the motivating example. -/
@[expose] def motivatingB : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- Observation matrix `C = [[0, 1]]` of the motivating example. -/
@[expose] def motivatingC : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

/-- Terminal state cost `Q₂ = diag(10, 0)` at `t = 2`. -/
@[expose] def motivatingQ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 0]

/-- Control cost `R₀ = I₁` at `t = 0`. -/
@[expose] def motivatingR₀ : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Control cost `R₁ = I₁` at `t = 1`. -/
@[expose] def motivatingR₁ : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Linear output-feedback control `u₀ = π₀(y₀) = κ₀ (C x₀ + w₀)` at `t = 0` (`x₀ = 0`). -/
@[expose] def motivatingCtrl₀ (κ₀ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  κ₀ • (WithLp.toLp 2 (motivatingC *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp) + w₀)

/-- Linear output-feedback control `u₁ = π₁(y₀, y₁) = κ₂ y₁ + κ₁ y₀` at `t = 1`. -/
@[expose] def motivatingCtrl₁ (κ₀ κ₁ κ₂ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (w₀ w₁ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  let y₀ := WithLp.toLp 2 (motivatingC *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp) + w₀
  let x₁ := WithLp.toLp 2 (motivatingA *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp +
    motivatingB *ᵥ (motivatingCtrl₀ κ₀ w₀).ofLp) + v₀
  let y₁ := WithLp.toLp 2 (motivatingC *ᵥ x₁.ofLp) + w₁
  κ₂ • y₁ + κ₁ • y₀

/-- Terminal state `x₂ = A x₁ + B u₁ + v₁` at `t = 2`. -/
@[expose] def motivatingState₂ (κ₀ κ₁ κ₂ : ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin 2))
    (w₀ w₁ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  let x₁ := WithLp.toLp 2 (motivatingA *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp +
    motivatingB *ᵥ (motivatingCtrl₀ κ₀ w₀).ofLp) + v₀
  WithLp.toLp 2 (motivatingA *ᵥ x₁.ofLp +
    motivatingB *ᵥ (motivatingCtrl₁ κ₀ κ₁ κ₂ v₀ w₀ w₁).ofLp) + v₁

@[simp] theorem motivatingCtrl₀_apply (κ₀ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 1)) :
    motivatingCtrl₀ κ₀ w₀ 0 = κ₀ * w₀ 0 := by
  simp [motivatingCtrl₀]

@[simp] theorem motivatingCtrl₁_apply (κ₀ κ₁ κ₂ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (w₀ w₁ : EuclideanSpace ℝ (Fin 1)) :
    motivatingCtrl₁ κ₀ κ₁ κ₂ v₀ w₀ w₁ 0 = κ₂ * (v₀ 1 + w₁ 0) + κ₁ * w₀ 0 := by
  simp [motivatingCtrl₁, motivatingC, motivatingB, dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  ring

@[simp] theorem motivatingState₂_apply_zero (κ₀ κ₁ κ₂ : ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin 2))
    (w₀ w₁ : EuclideanSpace ℝ (Fin 1)) :
    motivatingState₂ κ₀ κ₁ κ₂ v₀ v₁ w₀ w₁ 0 =
      (κ₂ - 1) * v₀ 1 + κ₂ * w₁ 0 + κ₁ * w₀ 0 + v₁ 0 := by
  simp [motivatingState₂, motivatingA, motivatingB,
    dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.vecHead, Matrix.vecTail]
  ring

/-- Sample-path quadratic LQG cost `x₂ᵀ Q₂ x₂ + u₀ᵀ R₀ u₀ + u₁ᵀ R₁ u₁` over horizon `T = 2`. -/
@[expose] def motivatingTrajectoryCost (κ₀ κ₁ κ₂ : ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin 2))
    (w₀ w₁ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (motivatingState₂ κ₀ κ₁ κ₂ v₀ v₁ w₀ w₁).ofLp ⬝ᵥ
      (motivatingQ₂ *ᵥ (motivatingState₂ κ₀ κ₁ κ₂ v₀ v₁ w₀ w₁).ofLp) +
    (motivatingCtrl₀ κ₀ w₀).ofLp ⬝ᵥ (motivatingR₀ *ᵥ (motivatingCtrl₀ κ₀ w₀).ofLp) +
    (motivatingCtrl₁ κ₀ κ₁ κ₂ v₀ w₀ w₁).ofLp ⬝ᵥ
      (motivatingR₁ *ᵥ (motivatingCtrl₁ κ₀ κ₁ κ₂ v₀ w₀ w₁).ofLp)

/-- Exact coordinate expansion of the sample-path quadratic cost `10 (x₂)_0^2 + u₀^2 + u₁^2`. -/
theorem motivatingTrajectoryCost_eq (κ₀ κ₁ κ₂ : ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin 2))
    (w₀ w₁ : EuclideanSpace ℝ (Fin 1)) :
    motivatingTrajectoryCost κ₀ κ₁ κ₂ v₀ v₁ w₀ w₁ =
      10 * ((κ₂ - 1) * v₀ 1 + κ₂ * w₁ 0 + κ₁ * w₀ 0 + v₁ 0) ^ 2 +
        (κ₀ * w₀ 0) ^ 2 + (κ₂ * (v₀ 1 + w₁ 0) + κ₁ * w₀ 0) ^ 2 := by
  simp [motivatingTrajectoryCost, motivatingQ₂, motivatingR₀, motivatingR₁,
    dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- Scalar `1 × 1` gain matrix `[[κ]]`. -/
@[expose] def motivatingGainMat (κ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := !![κ]

/-- Covariance-level expected LQG cost `tr(Q₂ S_{x₂}) + tr(R₀ S_{u₀}) + tr(R₁ S_{u₁})` under
independent zero-mean noise covariances `(Sv₀, Sv₁, Sw₀, Sw₁)`. -/
@[expose] def motivatingExpectedCostCov (κ₀ κ₁ κ₂ : ℝ)
    (Sv₀ Sv₁ : Matrix (Fin 2) (Fin 2) ℝ) (Sw₀ Sw₁ : Matrix (Fin 1) (Fin 1) ℝ) : ℝ :=
  let lv₀ := motivatingA + motivatingB * motivatingGainMat κ₂ * motivatingC
  let lw₁ := motivatingB * motivatingGainMat κ₂
  let lw₀ := motivatingA * motivatingB * motivatingGainMat κ₀ +
    motivatingB * motivatingGainMat κ₁
  let Sx₂ := lv₀ * Sv₀ * lv₀ᵀ + lw₁ * Sw₁ * lw₁ᵀ + lw₀ * Sw₀ * lw₀ᵀ + Sv₁
  let Su₀ := motivatingGainMat κ₀ * Sw₀ * (motivatingGainMat κ₀)ᵀ
  let Su₁ := (motivatingGainMat κ₂ * motivatingC) * Sv₀ * (motivatingGainMat κ₂ * motivatingC)ᵀ +
    motivatingGainMat κ₂ * Sw₁ * (motivatingGainMat κ₂)ᵀ +
    motivatingGainMat κ₁ * Sw₀ * (motivatingGainMat κ₁)ᵀ
  (motivatingQ₂ * Sx₂).trace + (motivatingR₀ * Su₀).trace + (motivatingR₁ * Su₁).trace

/-- Process-noise Gelbrich ambiguity ball `𝒢(I₂, 5)` (`r_v = 5`, `Ŝ_v = I₂`). -/
@[expose] def motivatingProcessCovBall : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  gelbrichCovBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 5

/-- Measurement-noise Gelbrich ambiguity ball `𝒢(I₁, 1)` (`r_w = 1`, `Ŝ_w = I₁`). -/
@[expose] def motivatingMeasCovBall : Set (Matrix (Fin 1) (Fin 1) ℝ) :=
  gelbrichCovBall (1 : Matrix (Fin 1) (Fin 1) ℝ) 1

/-! ### 2. Exact Expected Cost Formula and Uniform Optimality of `κ₀ = κ₁ = 0` -/

/-- Closed-form covariance cost formula for general `(κ₀, κ₁, κ₂)`. -/
theorem motivatingExpectedCostCov_eq (κ₀ κ₁ κ₂ : ℝ)
    (Sv₀ Sv₁ : Matrix (Fin 2) (Fin 2) ℝ) (Sw₀ Sw₁ : Matrix (Fin 1) (Fin 1) ℝ) :
    motivatingExpectedCostCov κ₀ κ₁ κ₂ Sv₀ Sv₁ Sw₀ Sw₁ =
      (κ₀ ^ 2 + 11 * κ₁ ^ 2) * Sw₀ 0 0 +
        (11 * κ₂ ^ 2 - 20 * κ₂ + 10) * Sv₀ 1 1 +
        11 * κ₂ ^ 2 * Sw₁ 0 0 +
        10 * Sv₁ 0 0 := by
  simp only [motivatingExpectedCostCov, motivatingA, motivatingB, motivatingC,
    motivatingQ₂, motivatingR₀, motivatingR₁, motivatingGainMat, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

private lemma memLp_coord {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (i : ι) :
    MemLp (fun ω ↦ X ω i) 2 P :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' hX

private lemma integral_sq_coord_eq_covMatrix {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (hX0 : ∫ ω, X ω ∂P = 0) (i : ι) :
    ∫ ω, (X ω i) ^ 2 ∂P = TauCeti.covMatrix (P.map X) i i := by
  have hcoord := memLp_coord hX i
  have hmean : ∫ ω, X ω i ∂P = 0 := by
    have hproj := (EuclideanSpace.proj i).integral_comp_comm (hX.integrable (by norm_num))
    rw [hX0, map_zero] at hproj
    exact hproj
  have hcov : TauCeti.covMatrix (P.map X) i i = cov[fun ω ↦ X ω i, fun ω ↦ X ω i; P] := by
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hX.aemeasurable]
    rfl
  rw [hcov, covariance_self hcoord.aemeasurable, variance_eq_sub hcoord, hmean]
  simp [sq]

private lemma integral_mul_coord_eq_zero {Ω ι₁ ι₂ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι₁] [Fintype ι₂]
    {X : Ω → EuclideanSpace ℝ ι₁} {Y : Ω → EuclideanSpace ℝ ι₂}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hXY : X ⟂ᵢ[P] Y) (i : ι₁) (j : ι₂) :
    ∫ ω, X ω i * Y ω j ∂P = 0 := by
  have hind : (fun ω ↦ X ω i) ⟂ᵢ[P] (fun ω ↦ Y ω j) :=
    hXY.comp (EuclideanSpace.proj i).continuous.measurable
      (EuclideanSpace.proj j).continuous.measurable
  have hXi : AEStronglyMeasurable (fun ω ↦ X ω i) P :=
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hYj : AEStronglyMeasurable (fun ω ↦ Y ω j) P :=
    (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable
  have hmean : ∫ ω, X ω i ∂P = 0 := by
    have hproj := (EuclideanSpace.proj i).integral_comp_comm (hX.integrable (by norm_num))
    rw [hX0, map_zero] at hproj
    exact hproj
  have hmul : ∫ ω, (fun ω ↦ X ω i) ω * (fun ω ↦ Y ω j) ω ∂P =
      (∫ ω, X ω i ∂P) * (∫ ω, Y ω j ∂P) :=
    hind.integral_mul_eq_mul_integral hXi hYj
  rw [hmul, hmean, zero_mul]

/-- **Exact probabilistic expected cost**: for any probability measure `P` with pairwise
independent zero-mean square-integrable disturbances `(v₀, v₁, w₀, w₁)`, the expected sample-path
cost equals `motivatingExpectedCostCov` evaluated at their pushforward covariance matrices. -/
theorem integral_motivatingTrajectoryCost_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {v₀ v₁ : Ω → EuclideanSpace ℝ (Fin 2)} {w₀ w₁ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hv₀ : MemLp v₀ 2 P) (hv₁ : MemLp v₁ 2 P) (hw₀ : MemLp w₀ 2 P) (hw₁ : MemLp w₁ 2 P)
    (hv₀0 : ∫ ω, v₀ ω ∂P = 0) (hv₁0 : ∫ ω, v₁ ω ∂P = 0)
    (hw₀0 : ∫ ω, w₀ ω ∂P = 0) (hw₁0 : ∫ ω, w₁ ω ∂P = 0)
    (hv₀v₁ : v₀ ⟂ᵢ[P] v₁) (hv₀w₀ : v₀ ⟂ᵢ[P] w₀) (hv₀w₁ : v₀ ⟂ᵢ[P] w₁)
    (hv₁w₀ : v₁ ⟂ᵢ[P] w₀) (hv₁w₁ : v₁ ⟂ᵢ[P] w₁) (hw₀w₁ : w₀ ⟂ᵢ[P] w₁)
    (κ₀ κ₁ κ₂ : ℝ) :
    ∫ ω, motivatingTrajectoryCost κ₀ κ₁ κ₂ (v₀ ω) (v₁ ω) (w₀ ω) (w₁ ω) ∂P =
      motivatingExpectedCostCov κ₀ κ₁ κ₂
        (TauCeti.covMatrix (P.map v₀)) (TauCeti.covMatrix (P.map v₁))
        (TauCeti.covMatrix (P.map w₀)) (TauCeti.covMatrix (P.map w₁)) := by
  have ha := memLp_coord hv₀ 1; have hb := memLp_coord hw₁ 0
  have hc := memLp_coord hw₀ 0; have hd := memLp_coord hv₁ 0
  have hsq_a := integral_sq_coord_eq_covMatrix hv₀ hv₀0 1
  have hsq_b := integral_sq_coord_eq_covMatrix hw₁ hw₁0 0
  have hsq_c := integral_sq_coord_eq_covMatrix hw₀ hw₀0 0
  have hsq_d := integral_sq_coord_eq_covMatrix hv₁ hv₁0 0
  have hab := integral_mul_coord_eq_zero hv₀ hw₁ hv₀0 hv₀w₁ 1 0
  have hac := integral_mul_coord_eq_zero hv₀ hw₀ hv₀0 hv₀w₀ 1 0
  have had := integral_mul_coord_eq_zero hv₀ hv₁ hv₀0 hv₀v₁ 1 0
  have hbc := integral_mul_coord_eq_zero hw₁ hw₀ hw₁0 hw₀w₁.symm 0 0
  have hbd := integral_mul_coord_eq_zero hw₁ hv₁ hw₁0 hv₁w₁.symm 0 0
  have hcd := integral_mul_coord_eq_zero hw₀ hv₁ hw₀0 hv₁w₀.symm 0 0
  have hexp : (fun ω ↦ motivatingTrajectoryCost κ₀ κ₁ κ₂ (v₀ ω) (v₁ ω) (w₀ ω) (w₁ ω)) =
      fun ω ↦ (κ₀ ^ 2 + 11 * κ₁ ^ 2) * (w₀ ω 0) ^ 2 +
        (11 * κ₂ ^ 2 - 20 * κ₂ + 10) * (v₀ ω 1) ^ 2 +
        11 * κ₂ ^ 2 * (w₁ ω 0) ^ 2 + 10 * (v₁ ω 0) ^ 2 +
        (22 * κ₂ ^ 2 - 20 * κ₂) * (v₀ ω 1 * w₁ ω 0) +
        (22 * κ₁ * κ₂ - 20 * κ₁) * (v₀ ω 1 * w₀ ω 0) +
        20 * (κ₂ - 1) * (v₀ ω 1 * v₁ ω 0) +
        22 * κ₁ * κ₂ * (w₁ ω 0 * w₀ ω 0) +
        20 * κ₂ * (w₁ ω 0 * v₁ ω 0) +
        20 * κ₁ * (w₀ ω 0 * v₁ ω 0) := by
    ext ω; rw [motivatingTrajectoryCost_eq]; ring
  rw [hexp, motivatingExpectedCostCov_eq]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add,
    integral_add, integral_add, integral_add, integral_add]
  · simp only [integral_const_mul, hsq_a, hsq_b, hsq_c, hsq_d, hab, hac, had, hbc, hbd, hcd,
      mul_zero, add_zero]
  all_goals
    repeat apply Integrable.add
    all_goals
      apply Integrable.const_mul
      first
      | exact ha.integrable_sq | exact hb.integrable_sq
      | exact hc.integrable_sq | exact hd.integrable_sq
      | exact ha.integrable_mul hb | exact ha.integrable_mul hc | exact ha.integrable_mul hd
      | exact hb.integrable_mul hc | exact hb.integrable_mul hd | exact hc.integrable_mul hd

/-- **Uniform optimality of `κ₀ = κ₁ = 0`**: because `y₀ = w₀` carries no information about
`x₁` (`C B = 0`), setting `κ₀ = κ₁ = 0` minimizes expected cost uniformly over every positive
semidefinite covariance tuple `(Sv₀, Sv₁, Sw₀, Sw₁)`, uniquely when `0 < Sw₀ 0 0`. -/
theorem motivatingExpectedCostCov_zero_zero_le
    {Sw₀ : Matrix (Fin 1) (Fin 1) ℝ} (hSw₀ : Sw₀.PosSemidef)
    (Sv₀ Sv₁ : Matrix (Fin 2) (Fin 2) ℝ) (Sw₁ : Matrix (Fin 1) (Fin 1) ℝ)
    (κ₀ κ₁ κ₂ : ℝ) :
    motivatingExpectedCostCov 0 0 κ₂ Sv₀ Sv₁ Sw₀ Sw₁ ≤
      motivatingExpectedCostCov κ₀ κ₁ κ₂ Sv₀ Sv₁ Sw₀ Sw₁ ∧
    (0 < Sw₀ 0 0 →
      (motivatingExpectedCostCov 0 0 κ₂ Sv₀ Sv₁ Sw₀ Sw₁ =
        motivatingExpectedCostCov κ₀ κ₁ κ₂ Sv₀ Sv₁ Sw₀ Sw₁ ↔ κ₀ = 0 ∧ κ₁ = 0)) := by
  rw [motivatingExpectedCostCov_eq, motivatingExpectedCostCov_eq]
  have hnonneg : 0 ≤ (κ₀ ^ 2 + 11 * κ₁ ^ 2) * Sw₀ 0 0 :=
    mul_nonneg (by positivity) hSw₀.diag_nonneg
  refine ⟨by linarith, fun hpos ↦ ⟨fun heq ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩⟩
  have hsum : κ₀ ^ 2 + 11 * κ₁ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (κ₀ ^ 2 + 11 * κ₁ ^ 2) * Sw₀ 0 0 = 0)).resolve_right hpos.ne'
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg κ₀, sq_nonneg κ₁]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg κ₀, sq_nonneg κ₁])⟩

/-- Reduced expected cost formula at `κ₀ = κ₁ = 0` (`related.tex`, lines 112–122). -/
theorem motivatingExpectedCostCov_zero_zero (κ₂ : ℝ)
    (Sv₀ Sv₁ : Matrix (Fin 2) (Fin 2) ℝ) (Sw₀ Sw₁ : Matrix (Fin 1) (Fin 1) ℝ) :
    motivatingExpectedCostCov 0 0 κ₂ Sv₀ Sv₁ Sw₀ Sw₁ =
      (11 * κ₂ ^ 2 - 20 * κ₂ + 10) * Sv₀ 1 1 + 11 * κ₂ ^ 2 * Sw₁ 0 0 + 10 * Sv₁ 0 0 := by
  rw [motivatingExpectedCostCov_eq]; ring

/-! ### 3. Gelbrich Ball Entry Bounds and Extremal Covariances -/

/-- Diagonal bounds for `Sv ∈ motivatingProcessCovBall = gelbrichCovBall I₂ 5`:
`(√(Sv_{0,0}) - 1)^2 + (√(Sv_{1,1}) - 1)^2 ≤ 25`, whence `0 ≤ Sv_{i,i} ≤ 36`. -/
theorem mem_motivatingProcessCovBall_diag_bound
    {Sv : Matrix (Fin 2) (Fin 2) ℝ} (hSv : Sv ∈ motivatingProcessCovBall) :
    0 ≤ Sv 0 0 ∧ 0 ≤ Sv 1 1 ∧
      (Real.sqrt (Sv 0 0) - 1) ^ 2 + (Real.sqrt (Sv 1 1) - 1) ^ 2 ≤ 25 ∧
      Sv 0 0 ≤ 36 ∧ Sv 1 1 ≤ 36 := by
  have hsq : TauCeti.gaussianWassersteinSq 0 0 Sv (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 5 ^ 2 :=
    ((mem_gelbrichCovBall_iff_sq_le PosSemidef.one (by norm_num)).mp hSv).2
  have hdiag := (sum_sqrt_diag_sub_one_sq_le_gaussianWassersteinSq hSv.1).trans hsq
  rw [Fin.sum_univ_two] at hdiag
  have h00 : 0 ≤ Sv 0 0 := hSv.1.diag_nonneg
  have h11 : 0 ≤ Sv 1 1 := hSv.1.diag_nonneg
  have hs0 : Real.sqrt (Sv 0 0) ≤ 6 := by nlinarith [sq_nonneg (Real.sqrt (Sv 1 1) - 1)]
  have hs1 : Real.sqrt (Sv 1 1) ≤ 6 := by nlinarith [sq_nonneg (Real.sqrt (Sv 0 0) - 1)]
  have hb0 : Sv 0 0 ≤ 36 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs0 2
    rw [Real.sq_sqrt h00] at hpow; linarith
  have hb1 : Sv 1 1 ≤ 36 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs1 2
    rw [Real.sq_sqrt h11] at hpow; linarith
  exact ⟨h00, h11, by linarith, hb0, hb1⟩

/-- Entry bound for `Sw ∈ motivatingMeasCovBall = gelbrichCovBall I₁ 1`: `0 ≤ Sw_{0,0} ≤ 4`. -/
theorem mem_motivatingMeasCovBall_bound
    {Sw : Matrix (Fin 1) (Fin 1) ℝ} (hSw : Sw ∈ motivatingMeasCovBall) :
    0 ≤ Sw 0 0 ∧ Sw 0 0 ≤ 4 := by
  have h00 : 0 ≤ Sw 0 0 := hSw.1.diag_nonneg
  have hmat : Sw = Matrix.of (fun _ _ : Fin 1 ↦ (Real.sqrt (Sw 0 0)) ^ 2) := by
    ext i j; fin_cases i; fin_cases j; exact (Real.sq_sqrt h00).symm
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ) ^ 2) := by
    ext i j; fin_cases i; fin_cases j; simp
  have habs : |Real.sqrt (Sw 0 0) - 1| ≤ 1 := by
    have hmem : Matrix.of (fun _ _ : Fin 1 ↦ (Real.sqrt (Sw 0 0)) ^ 2) ∈
        gelbrichCovBall (Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ) ^ 2)) 1 := by
      rwa [← hmat, ← h1]
    exact (mem_gelbrichCovBall_fin_one_iff (Real.sqrt_nonneg _) zero_le_one).mp hmem
  have hs : Real.sqrt (Sw 0 0) ≤ 2 := by linarith [(le_abs_self _).trans habs]
  have hb : Sw 0 0 ≤ 4 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt h00] at hpow; linarith
  exact ⟨h00, hb⟩

/-- Worst-case `t = 0` process covariance `Sv₀† = diag(1, 36)` in the nonstationary setting. -/
@[expose] def motivatingWorstProcessCov₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 36]

/-- Worst-case `t = 1` process covariance `Sv₁† = diag(36, 1)` in the nonstationary setting. -/
@[expose] def motivatingWorstProcessCov₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![36, 1]

/-- Worst-case measurement covariance `Sw† = 4 I₁` in both settings. -/
@[expose] def motivatingWorstMeasCov : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1

private lemma gwSq_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal ![a, b]) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt a - 1) ^ 2 + (Real.sqrt b - 1) ^ 2 := by
  have hd : ∀ i : Fin 2, 0 ≤ ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  have hsqrt : CFC.sqrt (Matrix.diagonal ![a, b]) =
      Matrix.diagonal (fun i ↦ Real.sqrt (![a, b] i)) :=
    CFC.sqrt_unique
      (by rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd i))
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg _))
  have hsqrt2 : CFC.sqrt (CFC.sqrt (Matrix.diagonal ![a, b]) * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      CFC.sqrt (Matrix.diagonal ![a, b])) = CFC.sqrt (Matrix.diagonal ![a, b]) := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.diagonal hd))]
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    hsqrt2, hsqrt]
  simp only [Matrix.trace_diagonal, Matrix.trace_one, Fintype.card_fin, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sub_sq, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring

private lemma diagonal_mem_motivatingProcessCovBall {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdist : (Real.sqrt a - 1) ^ 2 + (Real.sqrt b - 1) ^ 2 ≤ 25) :
    Matrix.diagonal ![a, b] ∈ motivatingProcessCovBall := by
  rw [motivatingProcessCovBall, mem_gelbrichCovBall_iff_sq_le PosSemidef.one (by norm_num),
    gwSq_diagonal_fin_two a b ha hb]
  refine ⟨posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> assumption, ?_⟩
  linarith

/-- `Sv₀† = diag(1, 36)` lies in `motivatingProcessCovBall`. -/
theorem motivatingWorstProcessCov₀_mem : motivatingWorstProcessCov₀ ∈ motivatingProcessCovBall :=
  diagonal_mem_motivatingProcessCovBall (by norm_num) (by norm_num) (by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]; norm_num)

/-- `Sv₁† = diag(36, 1)` lies in `motivatingProcessCovBall`. -/
theorem motivatingWorstProcessCov₁_mem : motivatingWorstProcessCov₁ ∈ motivatingProcessCovBall :=
  diagonal_mem_motivatingProcessCovBall (by norm_num) (by norm_num) (by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]; norm_num)

/-- `Sw† = 4 I₁` lies in `motivatingMeasCovBall`. -/
theorem motivatingWorstMeasCov_mem : motivatingWorstMeasCov ∈ motivatingMeasCovBall := by
  have hmat : motivatingWorstMeasCov = Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ) ^ 2) := by
    ext i j; fin_cases i; fin_cases j; simp [motivatingWorstMeasCov]; norm_num
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ) ^ 2) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [motivatingMeasCovBall, hmat, h1]
  exact (mem_gelbrichCovBall_fin_one_iff (by norm_num) zero_le_one).mpr (by norm_num)

/-! ### 4. Nonstationary Minimax Value and Optimal Policy `κ₂† = 9 / 11` -/

/-- Closed-form worst-case expected cost in the nonstationary setting
(`eq:dr-control-problem:nonstationary`) as a function of policy gains `(κ₀, κ₁, κ₂)`. -/
@[expose] def motivatingNonstatWorstCase (κ₀ κ₁ κ₂ : ℝ) : ℝ :=
  4 * κ₀ ^ 2 + 44 * κ₁ ^ 2 + 440 * κ₂ ^ 2 - 720 * κ₂ + 720

/-- Upper bound `motivatingExpectedCostCov ≤ motivatingNonstatWorstCase` across the entire
nonstationary Gelbrich ambiguity set. -/
theorem motivatingExpectedCostCov_le_nonstatWorstCase
    {Sv₀ Sv₁ : Matrix (Fin 2) (Fin 2) ℝ}
    (hSv₀ : Sv₀ ∈ motivatingProcessCovBall) (hSv₁ : Sv₁ ∈ motivatingProcessCovBall)
    {Sw₀ Sw₁ : Matrix (Fin 1) (Fin 1) ℝ}
    (hSw₀ : Sw₀ ∈ motivatingMeasCovBall) (hSw₁ : Sw₁ ∈ motivatingMeasCovBall)
    (κ₀ κ₁ κ₂ : ℝ) :
    motivatingExpectedCostCov κ₀ κ₁ κ₂ Sv₀ Sv₁ Sw₀ Sw₁ ≤
      motivatingNonstatWorstCase κ₀ κ₁ κ₂ := by
  rw [motivatingExpectedCostCov_eq, motivatingNonstatWorstCase]
  obtain ⟨_, _, _, _, hv₀⟩ := mem_motivatingProcessCovBall_diag_bound hSv₀
  obtain ⟨_, _, _, hv₁, _⟩ := mem_motivatingProcessCovBall_diag_bound hSv₁
  obtain ⟨_, hw₀⟩ := mem_motivatingMeasCovBall_bound hSw₀
  obtain ⟨_, hw₁⟩ := mem_motivatingMeasCovBall_bound hSw₁
  have hc0 : 0 ≤ κ₀ ^ 2 + 11 * κ₁ ^ 2 := by positivity
  have hc1 : 0 ≤ 11 * κ₂ ^ 2 - 20 * κ₂ + 10 := by nlinarith [sq_nonneg (11 * κ₂ - 10)]
  have hc2 : 0 ≤ 11 * κ₂ ^ 2 := by positivity
  nlinarith

/-- Exact attainment of `motivatingNonstatWorstCase` at `(Sv₀†, Sv₁†, Sw†, Sw†)`. -/
theorem motivatingExpectedCostCov_nonstatAttained (κ₀ κ₁ κ₂ : ℝ) :
    motivatingExpectedCostCov κ₀ κ₁ κ₂
      motivatingWorstProcessCov₀ motivatingWorstProcessCov₁
      motivatingWorstMeasCov motivatingWorstMeasCov =
        motivatingNonstatWorstCase κ₀ κ₁ κ₂ := by
  rw [motivatingExpectedCostCov_eq, motivatingNonstatWorstCase]
  simp [motivatingWorstProcessCov₀, motivatingWorstProcessCov₁, motivatingWorstMeasCov]
  ring

/-- Completing the square in `motivatingNonstatWorstCase`: unique minimizer `(0, 0, 9 / 11)`
with exact minimax value `4680 / 11 = 425 + 5 / 11`. -/
theorem motivatingNonstatWorstCase_eq_sq (κ₀ κ₁ κ₂ : ℝ) :
    motivatingNonstatWorstCase κ₀ κ₁ κ₂ =
      4 * κ₀ ^ 2 + 44 * κ₁ ^ 2 + 440 * (κ₂ - 9 / 11) ^ 2 + 4680 / 11 := by
  rw [motivatingNonstatWorstCase]; ring

private def nonstatCostSet (κ₀ κ₁ κ₂ : ℝ) : Set ℝ :=
  {c | ∃ Sv₀ ∈ motivatingProcessCovBall, ∃ Sv₁ ∈ motivatingProcessCovBall,
    ∃ Sw₀ ∈ motivatingMeasCovBall, ∃ Sw₁ ∈ motivatingMeasCovBall,
    c = motivatingExpectedCostCov κ₀ κ₁ κ₂ Sv₀ Sv₁ Sw₀ Sw₁}

/-- **Nonstationary minimax theorem (`eq:dr-control-problem:nonstationary`)**:
1. For every `(κ₀, κ₁, κ₂)`, the nonstationary worst-case cost equals `motivatingNonstatWorstCase`.
2. The minimax value `inf_{κ₀, κ₁, κ₂} sup_{(Sv₀, Sv₁, Sw₀, Sw₁)} J_nonstat` equals `4680 / 11`
   (`425 + 5 / 11`), uniquely achieved at `(κ₀†, κ₁†, κ₂†) = (0, 0, 9 / 11)`. -/
theorem motivatingNonstatMinimax :
    (∀ κ₀ κ₁ κ₂ : ℝ,
      sSup {c | ∃ Sv₀ ∈ motivatingProcessCovBall, ∃ Sv₁ ∈ motivatingProcessCovBall,
        ∃ Sw₀ ∈ motivatingMeasCovBall, ∃ Sw₁ ∈ motivatingMeasCovBall,
        c = motivatingExpectedCostCov κ₀ κ₁ κ₂ Sv₀ Sv₁ Sw₀ Sw₁} =
        motivatingNonstatWorstCase κ₀ κ₁ κ₂) ∧
    (⨅ κ : ℝ × ℝ × ℝ,
      sSup {c | ∃ Sv₀ ∈ motivatingProcessCovBall, ∃ Sv₁ ∈ motivatingProcessCovBall,
        ∃ Sw₀ ∈ motivatingMeasCovBall, ∃ Sw₁ ∈ motivatingMeasCovBall,
        c = motivatingExpectedCostCov κ.1 κ.2.1 κ.2.2 Sv₀ Sv₁ Sw₀ Sw₁}) = 4680 / 11 ∧
    (∀ κ₀ κ₁ κ₂ : ℝ,
      motivatingNonstatWorstCase κ₀ κ₁ κ₂ = 4680 / 11 ↔
        κ₀ = 0 ∧ κ₁ = 0 ∧ κ₂ = 9 / 11) := by
  have hsup (κ₀ κ₁ κ₂ : ℝ) : sSup (nonstatCostSet κ₀ κ₁ κ₂) =
      motivatingNonstatWorstCase κ₀ κ₁ κ₂ := by
    refine le_antisymm (csSup_le ?_ ?_) (le_csSup ?_ ?_)
    · exact ⟨_, motivatingWorstProcessCov₀, motivatingWorstProcessCov₀_mem,
        motivatingWorstProcessCov₁, motivatingWorstProcessCov₁_mem,
        motivatingWorstMeasCov, motivatingWorstMeasCov_mem,
        motivatingWorstMeasCov, motivatingWorstMeasCov_mem, rfl⟩
    · rintro _ ⟨Sv₀, h0, Sv₁, h1, Sw₀, hw0, Sw₁, hw1, rfl⟩
      exact motivatingExpectedCostCov_le_nonstatWorstCase h0 h1 hw0 hw1 κ₀ κ₁ κ₂
    · refine ⟨motivatingNonstatWorstCase κ₀ κ₁ κ₂, ?_⟩
      rintro _ ⟨Sv₀, h0, Sv₁, h1, Sw₀, hw0, Sw₁, hw1, rfl⟩
      exact motivatingExpectedCostCov_le_nonstatWorstCase h0 h1 hw0 hw1 κ₀ κ₁ κ₂
    · exact ⟨motivatingWorstProcessCov₀, motivatingWorstProcessCov₀_mem,
        motivatingWorstProcessCov₁, motivatingWorstProcessCov₁_mem,
        motivatingWorstMeasCov, motivatingWorstMeasCov_mem,
        motivatingWorstMeasCov, motivatingWorstMeasCov_mem,
        (motivatingExpectedCostCov_nonstatAttained κ₀ κ₁ κ₂).symm⟩
  have hge (κ : ℝ × ℝ × ℝ) : 4680 / 11 ≤ motivatingNonstatWorstCase κ.1 κ.2.1 κ.2.2 := by
    rw [motivatingNonstatWorstCase_eq_sq]
    nlinarith [sq_nonneg κ.1, sq_nonneg κ.2.1, sq_nonneg (κ.2.2 - 9 / 11)]
  have hmin : (⨅ κ : ℝ × ℝ × ℝ, sSup (nonstatCostSet κ.1 κ.2.1 κ.2.2)) = 4680 / 11 := by
    simp_rw [hsup]
    refine le_antisymm ?_ (le_ciInf hge)
    have h0 := ciInf_le ⟨(4680 : ℝ) / 11, by rintro _ ⟨κ, rfl⟩; exact hge κ⟩
      ((0 : ℝ), (0 : ℝ), (9 / 11 : ℝ))
    rw [motivatingNonstatWorstCase_eq_sq] at h0; linarith
  refine ⟨hsup, hmin, fun κ₀ κ₁ κ₂ ↦ ?_⟩
  rw [motivatingNonstatWorstCase_eq_sq]
  refine ⟨fun heq ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ by simp [h0, h1, h2]⟩
  have hsq : 4 * κ₀ ^ 2 + 44 * κ₁ ^ 2 + 440 * (κ₂ - 9 / 11) ^ 2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg κ₀, sq_nonneg κ₁, sq_nonneg (κ₂ - 9 / 11)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg κ₀, sq_nonneg κ₁, sq_nonneg (κ₂ - 9 / 11)]),
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg κ₀, sq_nonneg κ₁, sq_nonneg (κ₂ - 9 / 11)]))⟩

/-! ### 5. Stationary Suboptimality of the Nonstationary Optimal Policy -/

private def statCostSet (κ₀ κ₁ κ₂ : ℝ) : Set ℝ :=
  {c | ∃ Sv ∈ motivatingProcessCovBall, ∃ Sw ∈ motivatingMeasCovBall,
    c = motivatingExpectedCostCov κ₀ κ₁ κ₂ Sv Sv Sw Sw}

private lemma statCostSet_nonempty (κ₀ κ₁ κ₂ : ℝ) : (statCostSet κ₀ κ₁ κ₂).Nonempty :=
  ⟨_, 1, self_mem_gelbrichCovBall PosSemidef.one (by norm_num),
    1, self_mem_gelbrichCovBall PosSemidef.one (by norm_num), rfl⟩

private lemma statCostSet_bddAbove (κ₀ κ₁ κ₂ : ℝ) : BddAbove (statCostSet κ₀ κ₁ κ₂) :=
  ⟨motivatingNonstatWorstCase κ₀ κ₁ κ₂, fun _ ⟨_, hv, _, hw, hc⟩ ↦
    hc ▸ motivatingExpectedCostCov_le_nonstatWorstCase hv hv hw hw κ₀ κ₁ κ₂⟩

private lemma statCostSet_sSup_nonneg (κ₀ κ₁ κ₂ : ℝ) : 0 ≤ sSup (statCostSet κ₀ κ₁ κ₂) := by
  refine le_csSup_of_le (statCostSet_bddAbove κ₀ κ₁ κ₂)
    ⟨1, self_mem_gelbrichCovBall PosSemidef.one (by norm_num),
      1, self_mem_gelbrichCovBall PosSemidef.one (by norm_num), rfl⟩ ?_
  rw [motivatingExpectedCostCov_eq]
  have hc1 : 0 ≤ 11 * κ₂ ^ 2 - 20 * κ₂ + 10 := by nlinarith [sq_nonneg (11 * κ₂ - 10)]
  simp only [Matrix.one_apply_eq]; nlinarith [sq_nonneg κ₀, sq_nonneg κ₁, sq_nonneg κ₂]

/-- **Stationary lower bound for the nonstationary policy `κ₂† = 9 / 11`**:
evaluating at the feasible stationary pair `(Sv, Sw) = (diag(36, 1), 4 I₁)` already gives
cost `361 + 324 / 11 > 390`. -/
theorem motivatingStatLowerBound_nonstatPolicy :
    motivatingExpectedCostCov 0 0 (9 / 11)
      motivatingWorstProcessCov₁ motivatingWorstProcessCov₁
      motivatingWorstMeasCov motivatingWorstMeasCov = 361 + 324 / 11 ∧
    390 < sSup {c | ∃ Sv ∈ motivatingProcessCovBall, ∃ Sw ∈ motivatingMeasCovBall,
      c = motivatingExpectedCostCov 0 0 (9 / 11) Sv Sv Sw Sw} := by
  have heval : motivatingExpectedCostCov 0 0 (9 / 11)
      motivatingWorstProcessCov₁ motivatingWorstProcessCov₁
      motivatingWorstMeasCov motivatingWorstMeasCov = 361 + 324 / 11 := by
    rw [motivatingExpectedCostCov_zero_zero]
    simp [motivatingWorstProcessCov₁, motivatingWorstMeasCov]; norm_num
  refine ⟨heval, lt_of_lt_of_le (by norm_num) (le_csSup (statCostSet_bddAbove 0 0 (9 / 11))
    ⟨motivatingWorstProcessCov₁, motivatingWorstProcessCov₁_mem,
      motivatingWorstMeasCov, motivatingWorstMeasCov_mem, heval.symm⟩)⟩

/-- **Stationary upper bound at `κ₂ = 7 / 20 = 0.35`**: across all stationary covariances
`(Sv, Sw) ∈ motivatingProcessCovBall ×ˢ motivatingMeasCovBall`, the expected cost is bounded
above by `113936079 / 306100 < 373`. -/
theorem motivatingStatUpperBound_tunedPolicy :
    (∀ {Sv : Matrix (Fin 2) (Fin 2) ℝ} {Sw : Matrix (Fin 1) (Fin 1) ℝ},
      Sv ∈ motivatingProcessCovBall → Sw ∈ motivatingMeasCovBall →
      motivatingExpectedCostCov 0 0 (7 / 20) Sv Sv Sw Sw ≤ 113936079 / 306100) ∧
    sSup {c | ∃ Sv ∈ motivatingProcessCovBall, ∃ Sw ∈ motivatingMeasCovBall,
      c = motivatingExpectedCostCov 0 0 (7 / 20) Sv Sv Sw Sw} < 373 := by
  have hub : ∀ {Sv : Matrix (Fin 2) (Fin 2) ℝ} {Sw : Matrix (Fin 1) (Fin 1) ℝ},
      Sv ∈ motivatingProcessCovBall → Sw ∈ motivatingMeasCovBall →
      motivatingExpectedCostCov 0 0 (7 / 20) Sv Sv Sw Sw ≤ 113936079 / 306100 := by
    intro Sv Sw hSv hSw
    obtain ⟨h00, h11, hball, _, _⟩ := mem_motivatingProcessCovBall_diag_bound hSv
    obtain ⟨_, hw⟩ := mem_motivatingMeasCovBall_bound hSw
    let x := Real.sqrt (Sv 0 0); let y := Real.sqrt (Sv 1 1)
    have hx_quad : 10 * x ^ 2 ≤ 12 * (x - 1) ^ 2 + 60 := by nlinarith [sq_nonneg (2 * x - 12)]
    have hy_quad : (1739 / 400 : ℝ) * y ^ 2 ≤ 12 * (y - 1) ^ 2 + 20868 / 3061 := by
      nlinarith [sq_nonneg ((12 - 1739 / 400 : ℝ) * y - 12)]
    rw [motivatingExpectedCostCov_zero_zero, ← Real.sq_sqrt h00, ← Real.sq_sqrt h11]
    have hcoeff1 : 11 * (7 / 20 : ℝ) ^ 2 - 20 * (7 / 20 : ℝ) + 10 = 1739 / 400 := by norm_num
    have hcoeff2 : 11 * (7 / 20 : ℝ) ^ 2 = 539 / 400 := by norm_num
    rw [hcoeff1, hcoeff2]; dsimp only [x, y] at hx_quad hy_quad; linarith
  exact ⟨fun hv hw ↦ hub hv hw, lt_of_le_of_lt (csSup_le (statCostSet_nonempty 0 0 (7 / 20))
    (fun _ ⟨Sv, hv, Sw, hw, hc⟩ ↦ hc ▸ hub hv hw)) (by norm_num)⟩

/-- **Suboptimality of the nonstationary controller under stationary disturbances**:
the stationary minimax value is strictly below `373`, whereas deploying the nonstationary
optimal policy `(0, 0, 9 / 11)` under stationary disturbances yields worst-case cost strictly
above `390`. -/
theorem motivating_stationary_suboptimality_gap :
    (⨅ κ : ℝ × ℝ × ℝ,
      sSup {c | ∃ Sv ∈ motivatingProcessCovBall, ∃ Sw ∈ motivatingMeasCovBall,
        c = motivatingExpectedCostCov κ.1 κ.2.1 κ.2.2 Sv Sv Sw Sw}) < 373 ∧
    390 < sSup {c | ∃ Sv ∈ motivatingProcessCovBall, ∃ Sw ∈ motivatingMeasCovBall,
      c = motivatingExpectedCostCov 0 0 (9 / 11) Sv Sv Sw Sw} := by
  have hbdd : BddBelow (Set.range fun κ : ℝ × ℝ × ℝ ↦ sSup (statCostSet κ.1 κ.2.1 κ.2.2)) :=
    ⟨0, by rintro _ ⟨κ, rfl⟩; exact statCostSet_sSup_nonneg κ.1 κ.2.1 κ.2.2⟩
  exact ⟨lt_of_le_of_lt (ciInf_le hbdd ((0 : ℝ), (0 : ℝ), (7 / 20 : ℝ)))
    motivatingStatUpperBound_tunedPolicy.2, motivatingStatLowerBound_nonstatPolicy.2⟩

end Papers.arxiv_2410_22826
end
