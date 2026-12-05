module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, "Linear Convergence Results for Inertial Type
Projection Algorithm for Quasi-Variational Inequalities", arXiv:2404.13912 (v1),
https://arxiv.org/abs/2404.13912. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.MovingSetQVI
public import Papers.arxiv_2404_13912.InertialProjection

/-!
# Hypothesis Sharpness and Intermediate Lyapunov Counterexamples

This module formalizes counterexamples on `EuclideanSpace ℝ (Fin 2)` for the moving-set contraction
bound and two intermediate Lyapunov displays in Section 3 of Yao, Jolaoso, and Shehu
(`arXiv:2404.13912v1`), in `namespace Papers.arxiv_2404_13912`:

1. **Moving-set contraction bound (`lam < 1` / `lam + √(1 - μ ^ 2 / L ^ 2) < 1`)**: for
   `C = Metric.closedBall 0 1`, `Papers.arxiv_2404_13912.movingBallLamTwoCenter` (`x ↦ (2 : ℝ) •
   x`,
   `lam = 2`), `A = id` (`μ = L = 1`), `γ = 1` (`SatisfiesQVIStepCondition 1 1 2 1`),
   `θ = fun _ ↦ 1 / 2`, and `z₀ = 2 • e₀`, proves `z_k = (1 + (3 / 2) ^ k) • e₀`,
   `x_k = (1 + 2 * (3 / 2) ^ k) • e₀`, `‖z_k‖, ‖x_k‖ → +∞`, non-convergence, and non-unique
   solutions (`0` and `e₀ ≠ 0`).
2. **Intermediate Lyapunov constant and initial error factor**: defines
   `Papers.arxiv_2404_13912.paperLyapunovMaxFormula β a b` (`<
   Papers.arxiv_2404_13912.inertialQVILyapunovRate β a b`). On
   `Papers.arxiv_2404_13912.planarClosedUnitBall` (`lam = 0`), `A = id` (`μ = L = 1`, `xStar =
   0`),
   `θ = fun _ ↦ 1 / 2`, and `z₀ = (1 / 2) • e₀`: at `γ = 1 / 5`, `β = 4 / 5`,
   `paperLyapunovMaxFormula = 16 / 25`, and `‖x_1‖ ^ 2 + ‖z_1‖ ^ 2 = 3321 / 10000 > (16 / 25) *
   (41 / 100)`; at `γ = 1`, `x_0 = 0`, `‖x_0‖ ^ 2 + ‖z_0‖ ^ 2 = 1 / 4 ≠ 2 * ‖x_0‖ ^ 2`, and
   `‖z_1‖ ^ 2 = 1 / 16` refutes `‖z_1 - xStar‖ ^ 2 ≤ 2 * r ^ 1 * ‖x_0 - xStar‖ ^ 2` for all `r`.

## Main declarations

- `Papers.arxiv_2404_13912.movingBallLamTwoCenter`,
  `Papers.arxiv_2404_13912.movingBallLamTwoCenter_def`,
  `Papers.arxiv_2404_13912.movingBallLamTwoCenter_apply`,
  `Papers.arxiv_2404_13912.norm_movingBallLamTwoCenter_sub`,
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.nearestPointProj_movingBall_two_smul_forward`,
  `Papers.arxiv_2404_13912.inertialQVIZ_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.inertialQVIX_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.norm_inertialQVIZ_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.norm_inertialQVIX_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.tendsto_norm_inertialQVIZ_movingBall_two_smul_atTop`,
  `Papers.arxiv_2404_13912.tendsto_norm_inertialQVIX_movingBall_two_smul_atTop`,
  `Papers.arxiv_2404_13912.not_tendsto_inertialQVIX_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.not_tendsto_inertialQVIZ_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.movingSet_unbounded_and_nonunique_at_lam_two`.
- `Papers.arxiv_2404_13912.paperLyapunovMaxFormula`,
  `Papers.arxiv_2404_13912.paperLyapunovMaxFormula_def`,
  `Papers.arxiv_2404_13912.paperLyapunovMaxFormula_lt_inertialQVILyapunovRate`,
  `Papers.arxiv_2404_13912.planarClosedUnitBall`,
  `Papers.arxiv_2404_13912.planarClosedUnitBall_def`,
  `Papers.arxiv_2404_13912.planarClosedUnitBall_apply`,
  `Papers.arxiv_2404_13912.inertialQVIStepBeta_const_closedBall_one_fifth`,
  `Papers.arxiv_2404_13912.paperLyapunovMaxFormula_four_fifths_one_half`,
  `Papers.arxiv_2404_13912.lyapunov_zero_const_closedBall_one_fifth`,
  `Papers.arxiv_2404_13912.lyapunov_one_const_closedBall_one_fifth`,
  `Papers.arxiv_2404_13912.not_lyapunov_contraction_paperLyapunovMaxFormula`,
  `Papers.arxiv_2404_13912.inertialQVIX_zero_const_closedBall_one`,
  `Papers.arxiv_2404_13912.inertialQVIZ_one_const_closedBall_one`,
  `Papers.arxiv_2404_13912.not_initial_norm_sq_bound_of_proj_eq_sol`.

## Source correspondence

Anchored to `Inertial_type_QVI.tex` (`arXiv:2404.13912v1`, Section 3):

- Section 3, Corollary 3.4 (lines 378–381) and Assumption 3.1 (lines 240–245):
  `Papers.arxiv_2404_13912.movingBallLamTwoCenter`,
  `Papers.arxiv_2404_13912.satisfiesQVIStepCondition_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.nearestPointProj_movingBall_two_smul_forward`,
  `Papers.arxiv_2404_13912.inertialQVIZ_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.inertialQVIX_movingBall_two_smul`,
  `Papers.arxiv_2404_13912.tendsto_norm_inertialQVIZ_movingBall_two_smul_atTop`,
  `Papers.arxiv_2404_13912.tendsto_norm_inertialQVIX_movingBall_two_smul_atTop`,
  `Papers.arxiv_2404_13912.movingSet_unbounded_and_nonunique_at_lam_two`.
- Section 3, Proof of Theorem 3.3 (lines 334–370), intermediate Lyapunov and initial-error displays
  (lines 334–358, 360–365, and 367–370): `Papers.arxiv_2404_13912.paperLyapunovMaxFormula`,
  `Papers.arxiv_2404_13912.paperLyapunovMaxFormula_lt_inertialQVILyapunovRate`,
  `Papers.arxiv_2404_13912.planarClosedUnitBall`,
  `Papers.arxiv_2404_13912.not_lyapunov_contraction_paperLyapunovMaxFormula`,
  `Papers.arxiv_2404_13912.not_initial_norm_sq_bound_of_proj_eq_sol`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2404_13912

open Optimization

section PlanarHelpers

private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [PiLp.norm_single]; norm_num

private lemma single_zero_one_ne_zero :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h
  have hnorm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 0 := by rw [h, norm_zero]
  rw [norm_single_zero_one] at hnorm; norm_num at hnorm

private lemma norm_smul_single_zero_one_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    ‖c • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = c := by
  rw [norm_smul, Real.norm_of_nonneg hc, norm_single_zero_one, mul_one]

private lemma not_tendsto_nhds_of_tendsto_norm_atTop {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} (hdiv : Tendsto (fun k ↦ ‖u k‖) atTop atTop) (w : E) : ¬ Tendsto u atTop (𝓝 w) := by
  intro hlim
  have hlt := hlim.norm.eventually (Iio_mem_nhds (lt_add_one ‖w‖))
  have hge := hdiv.eventually (eventually_ge_atTop (‖w‖ + 1))
  obtain ⟨k, hk_lt, hk_ge⟩ := (hlt.and hge).exists; linarith

end PlanarHelpers

/-! ### 1. Moving-set non-uniqueness and unbounded divergence at `lam = 2` -/

section MovingBallLamTwo

/-- Doubling center map `x ↦ (2 : ℝ) • x` on `EuclideanSpace ℝ (Fin 2)` (`lam = 2`). -/
noncomputable def movingBallLamTwoCenter (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • x

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.movingBallLamTwoCenter`. -/
theorem movingBallLamTwoCenter_def :
    movingBallLamTwoCenter = fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x := rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.movingBallLamTwoCenter`. -/
@[simp, grind =]
theorem movingBallLamTwoCenter_apply (x : EuclideanSpace ℝ (Fin 2)) :
    movingBallLamTwoCenter x = (2 : ℝ) • x := rfl

/-- Exact `2`-Lipschitz norm identity for `Papers.arxiv_2404_13912.movingBallLamTwoCenter`. -/
theorem norm_movingBallLamTwoCenter_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖movingBallLamTwoCenter x - movingBallLamTwoCenter y‖ = 2 * ‖x - y‖ := by
  rw [movingBallLamTwoCenter_apply, movingBallLamTwoCenter_apply, ← smul_sub, norm_smul]; norm_num

/-- At `μ = 1`, `L = 1`, `lam = 2`, and `γ = 1`, `SatisfiesQVIStepCondition 1 1 2 1` holds. -/
theorem satisfiesQVIStepCondition_movingBall_two_smul : SatisfiesQVIStepCondition 1 1 2 1 :=
  satisfiesQVIStepCondition_iff.mpr ⟨zero_le_one, planarMovingBallTwoSmul_stepWindow⟩

/-- For `α ≥ 1`, the forward-backward projection at `y = α • e₀` onto the moving unit ball
`movingSet movingBallLamTwoCenter (Metric.closedBall 0 1) y` with `A = id` and `γ = 1` equals
`(2 * α - 1) • e₀`. -/
theorem nearestPointProj_movingBall_two_smul_forward {α : ℝ} (hα : 1 ≤ α) :
    Metric.nearestPointProj
        (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)
          (α • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))))
        (α • EuclideanSpace.single 0 1 - (1 : ℝ) • id (α • EuclideanSpace.single 0 1)) =
      (2 * α - 1) • EuclideanSpace.single 0 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h2α_pos : 0 < 2 * α := by linarith
  have hdiff : (α • e₀ - (1 : ℝ) • id (α • e₀)) - movingBallLamTwoCenter (α • e₀) =
      -((2 * α) • e₀) := by
    rw [id_eq, one_smul, sub_self, zero_sub, movingBallLamTwoCenter_apply, smul_smul]
  have hnorm : ‖(α • e₀ - (1 : ℝ) • id (α • e₀)) - movingBallLamTwoCenter (α • e₀)‖ = 2 * α := by
    rw [hdiff, norm_neg, norm_smul_single_zero_one_of_nonneg h2α_pos.le]
  have hle : 1 ≤ ‖(α • e₀ - (1 : ℝ) • id (α • e₀)) - movingBallLamTwoCenter (α • e₀)‖ := by
    rw [hnorm]; linarith
  rw [nearestPointProj_movingSet_closedBall_zero_of_le_norm movingBallLamTwoCenter one_pos
    (α • e₀) hle, hnorm, hdiff, movingBallLamTwoCenter_apply, smul_smul, smul_neg, smul_smul,
    one_div_mul_cancel h2α_pos.ne', ← sub_eq_add_neg, ← sub_smul]

private lemma inertialQVIZ_and_X_movingBall_two_smul (k : ℕ) :
    inertialQVIZ (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
        (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k =
      (1 + (3 / 2 : ℝ) ^ k) • EuclideanSpace.single 0 1 ∧
    inertialQVIX (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
        (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k =
      (1 + 2 * (3 / 2 : ℝ) ^ k) • EuclideanSpace.single 0 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  induction k with
  | zero =>
      refine ⟨by rw [inertialQVIZ_zero]; congr 1; norm_num, ?_⟩
      rw [inertialQVIX_zero, nearestPointProj_movingBall_two_smul_forward (by norm_num)]
      congr 1; norm_num
  | succ k ih =>
      rcases ih with ⟨hz, hx⟩
      have hz_next : inertialQVIZ (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
          (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • e₀) (k + 1) = (1 + (3 / 2 : ℝ) ^ (k + 1)) • e₀ := by
        rw [inertialQVIZ_succ, hz, hx, smul_smul, smul_smul, ← add_smul]; congr 1; ring
      refine ⟨hz_next, ?_⟩
      have hα : 1 ≤ 1 + (3 / 2 : ℝ) ^ (k + 1) := by
        have hpow : 0 ≤ (3 / 2 : ℝ) ^ (k + 1) := by positivity
        linarith
      rw [inertialQVIX_succ, inertialQVIY_const_one_half, hz_next,
        nearestPointProj_movingBall_two_smul_forward hα]
      congr 1; ring

/-- Closed-form formula `z_k = (1 + (3 / 2) ^ k) • e₀` for the averaged inertial QVI iterates on
the planar moving unit ball with center `movingBallLamTwoCenter`, `A = id`, `γ = 1`,
`θ = fun _ ↦ 1 / 2`, and `z₀ = 2 • e₀`. -/
theorem inertialQVIZ_movingBall_two_smul (k : ℕ) :
    inertialQVIZ (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
        (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k =
      (1 + (3 / 2 : ℝ) ^ k) • EuclideanSpace.single 0 1 :=
  (inertialQVIZ_and_X_movingBall_two_smul k).1

/-- Closed-form formula `x_k = (1 + 2 * (3 / 2) ^ k) • e₀` for the projected inertial QVI iterates
on the planar moving unit ball with center `movingBallLamTwoCenter`, `A = id`, `γ = 1`,
`θ = fun _ ↦ 1 / 2`, and `z₀ = 2 • e₀`. -/
theorem inertialQVIX_movingBall_two_smul (k : ℕ) :
    inertialQVIX (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
        (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k =
      (1 + 2 * (3 / 2 : ℝ) ^ k) • EuclideanSpace.single 0 1 :=
  (inertialQVIZ_and_X_movingBall_two_smul k).2

/-- Exact norm `‖z_k‖ = 1 + (3 / 2) ^ k` on the `lam = 2` planar moving unit ball. -/
theorem norm_inertialQVIZ_movingBall_two_smul (k : ℕ) :
    ‖inertialQVIZ (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
        (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k‖ = 1 + (3 / 2 : ℝ) ^ k := by
  rw [inertialQVIZ_movingBall_two_smul, norm_smul_single_zero_one_of_nonneg (by positivity)]

/-- Exact norm `‖x_k‖ = 1 + 2 * (3 / 2) ^ k` on the `lam = 2` planar moving unit ball. -/
theorem norm_inertialQVIX_movingBall_two_smul (k : ℕ) :
    ‖inertialQVIX (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
        (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k‖ =
      1 + 2 * (3 / 2 : ℝ) ^ k := by
  rw [inertialQVIX_movingBall_two_smul, norm_smul_single_zero_one_of_nonneg (by positivity)]

/-- Unbounded norm divergence `‖z_k‖ → +∞` on the `lam = 2` planar moving unit ball. -/
theorem tendsto_norm_inertialQVIZ_movingBall_two_smul_atTop :
    Tendsto (fun k : ℕ ↦
      ‖inertialQVIZ (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
          (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k‖) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_)
    (tendsto_pow_atTop_atTop_of_one_lt (r := (3 / 2 : ℝ)) (by norm_num))
  rw [norm_inertialQVIZ_movingBall_two_smul]; linarith

/-- Unbounded norm divergence `‖x_k‖ → +∞` on the `lam = 2` planar moving unit ball. -/
theorem tendsto_norm_inertialQVIX_movingBall_two_smul_atTop :
    Tendsto (fun k : ℕ ↦
      ‖inertialQVIX (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
          (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k‖) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_)
    (tendsto_pow_atTop_atTop_of_one_lt (r := (3 / 2 : ℝ)) (by norm_num))
  rw [norm_inertialQVIX_movingBall_two_smul]
  have hpow : 0 ≤ (3 / 2 : ℝ) ^ k := by positivity
  linarith

/-- The projected iterates `x_k` on the `lam = 2` planar moving unit ball do not converge to any
vector `w : EuclideanSpace ℝ (Fin 2)`. -/
theorem not_tendsto_inertialQVIX_movingBall_two_smul (w : EuclideanSpace ℝ (Fin 2)) :
    ¬ Tendsto (inertialQVIX (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
        (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1)) atTop (𝓝 w) :=
  not_tendsto_nhds_of_tendsto_norm_atTop tendsto_norm_inertialQVIX_movingBall_two_smul_atTop w

/-- The averaged iterates `z_k` on the `lam = 2` planar moving unit ball do not converge to any
vector `w : EuclideanSpace ℝ (Fin 2)`. -/
theorem not_tendsto_inertialQVIZ_movingBall_two_smul (w : EuclideanSpace ℝ (Fin 2)) :
    ¬ Tendsto (inertialQVIZ (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
        (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1)) atTop (𝓝 w) :=
  not_tendsto_nhds_of_tendsto_norm_atTop tendsto_norm_inertialQVIZ_movingBall_two_smul_atTop w

/-- **Necessity of `lam < 1` (`lam + √(1 - μ ^ 2 / L ^ 2) < 1`) for moving-set QVI linear
convergence**: on `EuclideanSpace ℝ (Fin 2)` with nonempty closed convex base set
`C = Metric.closedBall 0 1`, `2`-Lipschitz center `movingBallLamTwoCenter` (`lam = 2 ≥ 0`),
`1`-strongly monotone and `1`-Lipschitz operator `id` (`μ = L = 1 > 0`), step size `γ = 1`
satisfying `SatisfiesQVIStepCondition 1 1 2 1`, relaxation schedule `θ = fun _ ↦ 1 / 2` in
`[1 / 2, 1 / 2] ⊂ (0, 1)`, and initial point `z₀ = 2 • e₀`, both solution uniqueness and iterate
convergence fail: `0` and `e₀ ≠ 0` solve $\mathrm{QVI}(K_{c, C}, \mathrm{id})$ and both `‖x_k‖`
and `‖z_k‖` diverge to `+∞`. -/
theorem movingSet_unbounded_and_nonunique_at_lam_two :
    (0 : ℝ) < 1 ∧
      IsStronglyMonotoneOperator 1 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖id x - id y‖ ≤ 1 * ‖x - y‖) ∧
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty ∧
      IsClosed (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧ (0 : ℝ) ≤ 2 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        ‖movingBallLamTwoCenter x - movingBallLamTwoCenter y‖ ≤ 2 * ‖x - y‖) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ k : ℕ, (fun _ : ℕ ↦ (1 / 2 : ℝ)) k ∈ Icc (1 / 2 : ℝ) (1 / 2 : ℝ)) ∧
      SatisfiesQVIStepCondition 1 1 2 1 ∧
      IsQuasiVariationalInequalitySol
        (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 0 ∧
      IsQuasiVariationalInequalitySol
        (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id (EuclideanSpace.single 0 1) ∧
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      ¬ (∃! xStar : EuclideanSpace ℝ (Fin 2), IsQuasiVariationalInequalitySol
          (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id xStar) ∧
      Tendsto (fun k : ℕ ↦
        ‖inertialQVIX (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
            (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k‖) atTop atTop ∧
      Tendsto (fun k : ℕ ↦
        ‖inertialQVIZ (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
            (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1) k‖) atTop atTop ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        ¬ Tendsto (inertialQVIX (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
            (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1)) atTop (𝓝 w) ∧
        ¬ Tendsto (inertialQVIZ (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 1
            (fun _ ↦ (1 / 2 : ℝ)) ((2 : ℝ) • EuclideanSpace.single 0 1)) atTop (𝓝 w)) := by
  have hSol0 : IsQuasiVariationalInequalitySol
      (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id 0 := by
    rw [movingBallLamTwoCenter_def]
    exact isQuasiVariationalInequalitySol_planarMovingBall_two_smul_zero
  have hSol1 : IsQuasiVariationalInequalitySol
      (movingSet movingBallLamTwoCenter (Metric.closedBall 0 1)) id
      (EuclideanSpace.single 0 1) := by
    rw [movingBallLamTwoCenter_def]
    exact isQuasiVariationalInequalitySol_planarMovingBall_two_smul_single 0
  exact ⟨one_pos, isStronglyMonotoneOperator_one_id, fun _ _ ↦ by simp,
    Metric.nonempty_closedBall.mpr zero_le_one, Metric.isClosed_closedBall,
    convex_closedBall 0 1, by norm_num, fun x y ↦ (norm_movingBallLamTwoCenter_sub x y).le,
    by norm_num, by norm_num, by norm_num, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    satisfiesQVIStepCondition_movingBall_two_smul, hSol0, hSol1, single_zero_one_ne_zero,
    fun hUniq ↦ single_zero_one_ne_zero (hUniq.unique hSol1 hSol0),
    tendsto_norm_inertialQVIX_movingBall_two_smul_atTop,
    tendsto_norm_inertialQVIZ_movingBall_two_smul_atTop,
    fun w ↦ ⟨not_tendsto_inertialQVIX_movingBall_two_smul w,
      not_tendsto_inertialQVIZ_movingBall_two_smul w⟩⟩

end MovingBallLamTwo

/-! ### 2. Intermediate Lyapunov contraction constant and initial norm-square factor -/

section IntermediateLyapunovCounterexamples

/-- Three-term maximum `max (β ^ 2) (max (b * (1 - β ^ 2)) ((1 - β ^ 2) * (1 - a)))` formed from
the ungrouped squared-norm coefficients `β ^ 2`, `b * (1 - β ^ 2)`, and `(1 - β ^ 2) * (1 - a)`. -/
def paperLyapunovMaxFormula (β a b : ℝ) : ℝ :=
  max (β ^ 2) (max (b * (1 - β ^ 2)) ((1 - β ^ 2) * (1 - a)))

/-- Definitional unfolding of `Papers.arxiv_2404_13912.paperLyapunovMaxFormula`. -/
theorem paperLyapunovMaxFormula_def (β a b : ℝ) :
    paperLyapunovMaxFormula β a b =
      max (β ^ 2) (max (b * (1 - β ^ 2)) ((1 - β ^ 2) * (1 - a))) := rfl

/-- Whenever `0 < β < 1` and `0 < a ≤ b`, `paperLyapunovMaxFormula β a b` is strictly smaller than
the grouped Lyapunov contraction factor `inertialQVILyapunovRate β a b`. -/
theorem paperLyapunovMaxFormula_lt_inertialQVILyapunovRate {β a b : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hab : a ≤ b) :
    paperLyapunovMaxFormula β a b < inertialQVILyapunovRate β a b := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hβ_sq_pos : 0 < β ^ 2 := sq_pos_of_pos hβ0
  have hβ_sq_lt : β ^ 2 < 1 := by
    have hpow : β ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hβ1 hβ0.le two_ne_zero; linarith
  rw [paperLyapunovMaxFormula_def, inertialQVILyapunovRate_def]
  refine max_lt (lt_of_lt_of_le (by nlinarith) (le_max_left _ _))
    (max_lt (lt_of_lt_of_le (by nlinarith) (le_max_left _ _))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _)))

/-- Constant closed unit-ball constraint multifunction `x ↦ Metric.closedBall 0 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarClosedUnitBall (_ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.planarClosedUnitBall`. -/
theorem planarClosedUnitBall_def :
    planarClosedUnitBall =
      fun _ : EuclideanSpace ℝ (Fin 2) ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.planarClosedUnitBall`. -/
@[simp, grind =]
theorem planarClosedUnitBall_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarClosedUnitBall x = Metric.closedBall 0 1 := rfl

private lemma isQuasiVariationalInequalitySol_planarClosedUnitBall_zero :
    IsQuasiVariationalInequalitySol planarClosedUnitBall id 0 := by
  rw [isQuasiVariationalInequalitySol_iff, planarClosedUnitBall_apply]
  exact ⟨Metric.mem_closedBall_self zero_le_one, fun y _ ↦ by rw [id_eq, inner_zero_left]⟩

private lemma eq_zero_of_isQuasiVariationalInequalitySol_planarClosedUnitBall
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : IsQuasiVariationalInequalitySol planarClosedUnitBall id y) : y = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarClosedUnitBall y := by
    rw [planarClosedUnitBall_apply]; exact Metric.mem_closedBall_self zero_le_one
  have hinner : 0 ≤ ⟪id y, (0 : EuclideanSpace ℝ (Fin 2)) - y⟫_ℝ := hy.inner_nonneg h0
  rw [id_eq, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq] at hinner
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- At `μ = 1`, `L = 1`, `lam = 0`, and `γ = 1 / 5`, `inertialQVIStepBeta 1 1 0 (1 / 5) = 4 / 5`. -/
theorem inertialQVIStepBeta_const_closedBall_one_fifth :
    inertialQVIStepBeta 1 1 0 (1 / 5) = 4 / 5 := by
  rw [inertialQVIStepBeta_def]
  have hrad : (1 : ℝ) - 2 * 1 * (1 / 5) + (1 / 5) ^ 2 * 1 ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num), add_zero]

/-- Evaluation `paperLyapunovMaxFormula (4 / 5) (1 / 2) (1 / 2) = 16 / 25`. -/
theorem paperLyapunovMaxFormula_four_fifths_one_half :
    paperLyapunovMaxFormula (4 / 5) (1 / 2) (1 / 2) = 16 / 25 := by
  rw [paperLyapunovMaxFormula_def]; norm_num

private lemma inertialQVIX_zero_const_closedBall_one_fifth :
    inertialQVIX planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 = (2 / 5 : ℝ) • EuclideanSpace.single 0 1 := by
  have hstep0 :
      (1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) -
        (1 / 5 : ℝ) • id ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) =
      (2 / 5 : ℝ) • EuclideanSpace.single 0 1 := by rw [id_eq, smul_smul, ← sub_smul]; norm_num
  rw [inertialQVIX_zero, planarClosedUnitBall_apply, hstep0,
    nearestPointProj_closedBall_zero_of_norm_le]
  rw [norm_smul_single_zero_one_of_nonneg (by norm_num)]; norm_num

/-- Initial Lyapunov functional `‖x_0 - 0‖ ^ 2 + ‖z_0 - 0‖ ^ 2 = 41 / 100` on
`planarClosedUnitBall` with `A = id`, `γ = 1 / 5`, `θ = fun _ ↦ 1 / 2`, and `z₀ = (1 / 2) • e₀`. -/
theorem lyapunov_zero_const_closedBall_one_fifth :
    ‖inertialQVIX planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 +
      ‖inertialQVIZ planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 = 41 / 100 := by
  rw [inertialQVIX_zero_const_closedBall_one_fifth, inertialQVIZ_zero, sub_zero, sub_zero,
    norm_smul_single_zero_one_of_nonneg (by norm_num),
    norm_smul_single_zero_one_of_nonneg (by norm_num)]; norm_num

/-- First-step Lyapunov functional `‖x_1 - 0‖ ^ 2 + ‖z_1 - 0‖ ^ 2 = 3321 / 10000` on
`planarClosedUnitBall` with `A = id`, `γ = 1 / 5`, `θ = fun _ ↦ 1 / 2`, and `z₀ = (1 / 2) • e₀`. -/
theorem lyapunov_one_const_closedBall_one_fifth :
    ‖inertialQVIX planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 - 0‖ ^ 2 +
      ‖inertialQVIZ planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 - 0‖ ^ 2 = 3321 / 10000 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hz1 : inertialQVIZ planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) • e₀) 1 = (9 / 20 : ℝ) • e₀ := by
    rw [inertialQVIZ_succ, inertialQVIZ_zero, inertialQVIX_zero_const_closedBall_one_fifth,
      smul_smul, smul_smul, ← add_smul]; congr 1; norm_num
  have hstep1 : (9 / 20 : ℝ) • e₀ - (1 / 5 : ℝ) • id ((9 / 20 : ℝ) • e₀) = (9 / 25 : ℝ) • e₀ := by
    rw [id_eq, smul_smul, ← sub_smul]; norm_num
  have hx1 : inertialQVIX planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) • e₀) 1 = (9 / 25 : ℝ) • e₀ := by
    rw [inertialQVIX_succ, inertialQVIY_const_one_half, hz1, planarClosedUnitBall_apply, hstep1,
      nearestPointProj_closedBall_zero_of_norm_le]
    rw [norm_smul_single_zero_one_of_nonneg (by norm_num)]; norm_num
  rw [hx1, hz1, sub_zero, sub_zero, norm_smul_single_zero_one_of_nonneg (by norm_num),
    norm_smul_single_zero_one_of_nonneg (by norm_num)]; norm_num

/-- **Counterexample to one-step Lyapunov contraction with `paperLyapunovMaxFormula`**: on
`EuclideanSpace ℝ (Fin 2)` with constant closed convex constraint `planarClosedUnitBall`
(`lam = 0`), `1`-strongly monotone `1`-Lipschitz operator `id` (`μ = L = 1`, unique QVI solution
`xStar = 0`), relaxation `θ = fun _ ↦ 1 / 2` (`a = b = 1 / 2`), step size `γ = 1 / 5`, and initial
point `z₀ = (1 / 2) • e₀`, every hypothesis of `inertialQVI_linear_convergence` holds, yet
`‖x_1 - 0‖ ^ 2 + ‖z_1 - 0‖ ^ 2 = 3321 / 10000 > (16 / 25) * (41 / 100) =`
`paperLyapunovMaxFormula (inertialQVIStepBeta 1 1 0 (1 / 5)) (1 / 2) (1 / 2) *`
`(‖x_0 - 0‖ ^ 2 + ‖z_0 - 0‖ ^ 2)`. -/
theorem not_lyapunov_contraction_paperLyapunovMaxFormula :
    (0 : ℝ) < 1 ∧
      IsStronglyMonotoneOperator 1 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖id x - id y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x, (planarClosedUnitBall x).Nonempty) ∧ (∀ x, IsClosed (planarClosedUnitBall x)) ∧
      (∀ x, Convex ℝ (planarClosedUnitBall x)) ∧ (0 : ℝ) ≤ 0 ∧
      (∀ x y z, ‖Metric.nearestPointProj (planarClosedUnitBall x) z -
          Metric.nearestPointProj (planarClosedUnitBall y) z‖ ≤ 0 * ‖x - y‖) ∧
      (0 : ℝ) + Real.sqrt (1 - (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) < 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ k : ℕ, (fun _ : ℕ ↦ (1 / 2 : ℝ)) k ∈ Icc (1 / 2 : ℝ) (1 / 2 : ℝ)) ∧
      SatisfiesQVIStepCondition 1 1 0 (1 / 5) ∧
      IsQuasiVariationalInequalitySol planarClosedUnitBall id 0 ∧
      (∀ y, IsQuasiVariationalInequalitySol planarClosedUnitBall id y → y = 0) ∧
      inertialQVIStepBeta 1 1 0 (1 / 5) = 4 / 5 ∧
      paperLyapunovMaxFormula (inertialQVIStepBeta 1 1 0 (1 / 5)) (1 / 2) (1 / 2) = 16 / 25 ∧
      ‖inertialQVIX planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 +
        ‖inertialQVIZ planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 = 41 / 100 ∧
      ‖inertialQVIX planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 - 0‖ ^ 2 +
        ‖inertialQVIZ planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 - 0‖ ^ 2 = 3321 / 10000 ∧
      ¬ (‖inertialQVIX planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
            ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 - 0‖ ^ 2 +
          ‖inertialQVIZ planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
            ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 - 0‖ ^ 2 ≤
        paperLyapunovMaxFormula (inertialQVIStepBeta 1 1 0 (1 / 5)) (1 / 2) (1 / 2) *
          (‖inertialQVIX planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
              ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 +
            ‖inertialQVIZ planarClosedUnitBall id (1 / 5) (fun _ ↦ (1 / 2 : ℝ))
              ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2)) := by
  have hMax : paperLyapunovMaxFormula (inertialQVIStepBeta 1 1 0 (1 / 5)) (1 / 2) (1 / 2) =
      16 / 25 := by
    rw [inertialQVIStepBeta_const_closedBall_one_fifth]
    exact paperLyapunovMaxFormula_four_fifths_one_half
  exact ⟨one_pos, isStronglyMonotoneOperator_one_id, fun _ _ ↦ by simp,
    fun x ↦ by rw [planarClosedUnitBall_apply]; exact Metric.nonempty_closedBall.mpr zero_le_one,
    fun x ↦ by rw [planarClosedUnitBall_apply]; exact Metric.isClosed_closedBall,
    fun x ↦ by rw [planarClosedUnitBall_apply]; exact convex_closedBall 0 1,
    le_rfl, fun _ _ _ ↦ by simp, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, satisfiesQVIStepCondition_iff.mpr ⟨by norm_num, by norm_num⟩,
    isQuasiVariationalInequalitySol_planarClosedUnitBall_zero,
    fun _ hy ↦ eq_zero_of_isQuasiVariationalInequalitySol_planarClosedUnitBall hy,
    inertialQVIStepBeta_const_closedBall_one_fifth, hMax,
    lyapunov_zero_const_closedBall_one_fifth, lyapunov_one_const_closedBall_one_fifth,
    by rw [lyapunov_one_const_closedBall_one_fifth, hMax, lyapunov_zero_const_closedBall_one_fifth]
       norm_num⟩

/-- At unit step size `γ = 1` with `planarClosedUnitBall` and `A = id`, the initial projected
iterate `x_0` equals `0` for every initial point `z₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem inertialQVIX_zero_const_closedBall_one (θ : ℕ → ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    inertialQVIX planarClosedUnitBall id 1 θ z₀ 0 = 0 := by
  rw [inertialQVIX_zero, planarClosedUnitBall_apply, id_eq, one_smul, sub_self,
    nearestPointProj_closedBall_zero_of_norm_le]
  rw [norm_zero]; exact zero_le_one

/-- At unit step size `γ = 1` with `planarClosedUnitBall`, `A = id`, `θ = fun _ ↦ 1 / 2`, and
`z₀ = (1 / 2) • e₀`, the first averaged iterate `z_1` equals `(1 / 4) • e₀`. -/
theorem inertialQVIZ_one_const_closedBall_one :
    inertialQVIZ planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 =
      (1 / 4 : ℝ) • EuclideanSpace.single 0 1 := by
  rw [inertialQVIZ_succ, inertialQVIZ_zero, inertialQVIX_zero_const_closedBall_one, smul_zero,
    add_zero, smul_smul]; congr 1; norm_num

/-- **Counterexample to bounding the initial Lyapunov sum or `‖z_1 - xStar‖ ^ 2` by multiples of
`‖x_0 - xStar‖ ^ 2`**: on `EuclideanSpace ℝ (Fin 2)` with `planarClosedUnitBall` (`lam = 0`),
`A = id` (`μ = L = 1`, unique solution `xStar = 0`), `θ = fun _ ↦ 1 / 2` (`a = b = 1 / 2`), step
size `γ = 1`, and `z₀ = (1 / 2) • e₀`, every hypothesis of `inertialQVI_linear_convergence` holds
and `x_0 = 0 = xStar` (`‖x_0 - xStar‖ ^ 2 = 0`), while
`‖x_0 - xStar‖ ^ 2 + ‖z_0 - xStar‖ ^ 2 = 1 / 4 ≠ 2 * ‖x_0 - xStar‖ ^ 2` and
`‖z_1 - xStar‖ ^ 2 = 1 / 16 > 0`, so `‖z_1 - xStar‖ ^ 2 ≤ 2 * r ^ 1 * ‖x_0 - xStar‖ ^ 2` fails for
every `r : ℝ`. -/
theorem not_initial_norm_sq_bound_of_proj_eq_sol :
    (0 : ℝ) < 1 ∧
      IsStronglyMonotoneOperator 1 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖id x - id y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x, (planarClosedUnitBall x).Nonempty) ∧ (∀ x, IsClosed (planarClosedUnitBall x)) ∧
      (∀ x, Convex ℝ (planarClosedUnitBall x)) ∧ (0 : ℝ) ≤ 0 ∧
      (∀ x y z, ‖Metric.nearestPointProj (planarClosedUnitBall x) z -
          Metric.nearestPointProj (planarClosedUnitBall y) z‖ ≤ 0 * ‖x - y‖) ∧
      (0 : ℝ) + Real.sqrt (1 - (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) < 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ k : ℕ, (fun _ : ℕ ↦ (1 / 2 : ℝ)) k ∈ Icc (1 / 2 : ℝ) (1 / 2 : ℝ)) ∧
      SatisfiesQVIStepCondition 1 1 0 1 ∧
      IsQuasiVariationalInequalitySol planarClosedUnitBall id 0 ∧
      (∀ y, IsQuasiVariationalInequalitySol planarClosedUnitBall id y → y = 0) ∧
      inertialQVIX planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 = 0 ∧
      ‖inertialQVIX planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 = 0 ∧
      ‖inertialQVIX planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 +
        ‖inertialQVIZ planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 = 1 / 4 ∧
      ‖inertialQVIX planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 +
        ‖inertialQVIZ planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 ≠
        2 * ‖inertialQVIX planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
              ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2 ∧
      ‖inertialQVIZ planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 - 0‖ ^ 2 = 1 / 16 ∧
      (∀ r : ℝ, ¬ (‖inertialQVIZ planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
            ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 1 - 0‖ ^ 2 ≤
        2 * r ^ 1 * ‖inertialQVIX planarClosedUnitBall id 1 (fun _ ↦ (1 / 2 : ℝ))
            ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) 0 - 0‖ ^ 2)) := by
  set θ : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  set z₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hx0_sq : ‖inertialQVIX planarClosedUnitBall id 1 θ z₀ 0 - 0‖ ^ 2 = 0 := by
    rw [inertialQVIX_zero_const_closedBall_one, sub_self, norm_zero, sq]; norm_num
  have hInitSum :
      ‖inertialQVIX planarClosedUnitBall id 1 θ z₀ 0 - 0‖ ^ 2 +
        ‖inertialQVIZ planarClosedUnitBall id 1 θ z₀ 0 - 0‖ ^ 2 = 1 / 4 := by
    rw [hx0_sq, zero_add, inertialQVIZ_zero, sub_zero,
      norm_smul_single_zero_one_of_nonneg (by norm_num)]; norm_num
  have hz1_sq : ‖inertialQVIZ planarClosedUnitBall id 1 θ z₀ 1 - 0‖ ^ 2 = 1 / 16 := by
    rw [inertialQVIZ_one_const_closedBall_one, sub_zero,
      norm_smul_single_zero_one_of_nonneg (by norm_num)]; norm_num
  exact ⟨one_pos, isStronglyMonotoneOperator_one_id, fun _ _ ↦ by simp,
    fun x ↦ by rw [planarClosedUnitBall_apply]; exact Metric.nonempty_closedBall.mpr zero_le_one,
    fun x ↦ by rw [planarClosedUnitBall_apply]; exact Metric.isClosed_closedBall,
    fun x ↦ by rw [planarClosedUnitBall_apply]; exact convex_closedBall 0 1,
    le_rfl, fun _ _ _ ↦ by simp, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, satisfiesQVIStepCondition_iff.mpr ⟨zero_le_one, by norm_num⟩,
    isQuasiVariationalInequalitySol_planarClosedUnitBall_zero,
    fun _ hy ↦ eq_zero_of_isQuasiVariationalInequalitySol_planarClosedUnitBall hy,
    inertialQVIX_zero_const_closedBall_one θ z₀, hx0_sq, hInitSum,
    by rw [hInitSum, hx0_sq]; norm_num, hz1_sq,
    fun r ↦ by rw [hz1_sq, hx0_sq, mul_zero]; norm_num⟩

end IntermediateLyapunovCounterexamples

end Papers.arxiv_2404_13912
