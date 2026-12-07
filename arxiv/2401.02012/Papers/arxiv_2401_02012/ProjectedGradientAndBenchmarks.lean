module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen Minch, Hung Anh Vu, Anne Marie
   Warren, "Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine
   Learning", arXiv:2401.02012, https://arxiv.org/abs/2401.02012. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Projected Gradient Descent, Random Perturbation, and Numerical Benchmarks (`arXiv:2401.02012v1`)

Formalization of Section 3.3 (`03_03_other_methods.tex`) and Section 4
(`04_01_synthetic_redone.tex`–`04_04_efficiency.tex`) of Minch, Vu, and Warren,
*Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine Learning*
(`arXiv:2401.02012v1`):

1. **Euclidean closed-ball projection (`03_03_other_methods.tex`, line 16)**: closed-form radial
   projection `closedBallProj r x`, equivalence with `min 1 (r / ‖x‖) • x` and with
   `Optimization.metricProj (Metric.closedBall 0 r)`, obtuse-angle variational inequality, unique
   squared-distance minimizer property over `Metric.closedBall 0 r`, and `1`-Lipschitz continuity.
2. **Projected Gradient Descent (PGD) & random perturbation rescaling (`03_03_other_methods.tex`,
   line 12)**: `pgdAdvStep` and `pgdAdvIter` feasibility invariants, exact KKT fixed-point
   equivalence `pgdAdvStep_eq_self_iff_kkt_eq`, and sphere rescaling `rescaleToSphere`.
3. **Average epoch-time efficiency benchmarks (`04_04_efficiency.tex`, Table 1)**: exact recorded
   PGD, TRS, and random-perturbation epoch times across radii `0.10, 0.12, 0.14, 0.16, 0.18, 0.20`
   on Synthetic, Adult, and LSAT datasets, verifying the reported `PGD / TRS` speedup intervals
   (`[1.37, 2.91]`, `[8.49, 31.41]`, `[2.85, 9.64]`), attainment of minimum speedup at the smallest
   radius (`0.10`), and attainment of maximum speedup among the three largest radii (`≥ 0.16`).
4. **Synthetic 2D linear-classifier fairness benchmark (`04_01_synthetic_redone.tex`)**: empirical
   Independence, Separation, and Sufficiency gaps on `EuclideanSpace ℝ (Fin 2)` showing how
   group score shifts induce unfairness at the hyperplane `x₁ + x₂ = 1` and how raising the
   decision threshold to `x₁ + x₂ = 1.25` strictly reduces Independence and Separation gaps.

## Main declarations (in `Papers.arxiv_2401_02012.Optimization`)

- **Euclidean closed-ball projection**: `closedBallProj`, `closedBallProj_def`,
  `closedBallProj_of_norm_le`, `closedBallProj_of_r_lt_norm`, `closedBallProj_zero`,
  `closedBallProj_eq_min_one_div_norm`, `norm_closedBallProj_le`,
  `inner_sub_closedBallProj_le_zero`, `norm_sub_closedBallProj_sq_add_le`,
  `isMinOn_norm_sub_sq_closedBallProj`, `unique_isMinOn_norm_sub_sq_closedBallProj`,
  `closedBallProj_eq_metricProj`, `lipschitzWith_one_closedBallProj`.
- **PGD & random perturbation rescaling**: `pgdAdvStep`, `pgdAdvStep_def`, `pgdAdvIter`,
  `pgdAdvIter_def`, `pgdAdvIter_zero`, `pgdAdvIter_succ`, `norm_pgdAdvIter_succ_le`,
  `norm_pgdAdvIter_le`, `pgdAdvStep_eq_self_iff_kkt_eq`,
  `pgdAdvStep_eq_self_iff_projectedGradient_eq_zero`, `rescaleToSphere`, `rescaleToSphere_def`,
  `rescaleToSphere_zero`, `norm_rescaleToSphere`.
- **Table 1 epoch-time benchmarks**: `tableOneRadii`, `syntheticPGDTimes`, `syntheticTRSTimes`,
  `syntheticRNDTimes`, `adultPGDTimes`, `adultTRSTimes`, `adultRNDTimes`, `lsatPGDTimes`,
  `lsatTRSTimes`, `lsatRNDTimes`, `syntheticEpochSpeedup_bounds`, `adultEpochSpeedup_bounds`,
  `lsatEpochSpeedup_bounds`, `tableOne_min_at_smallest_radius`, `tableOne_max_at_large_radii`,
  `tableOne_rnd_fastest`.
- **Synthetic 2D fairness benchmark**: `linThresholdPred`, `empCondRate`, `empIndependenceGap`,
  `empSeparationGap`, `empSufficiencyGap`, `synthGroup`, `synthLabel`, `synthPrePoints`,
  `synthPostPoints`, `synthetic2D_unfair_vs_robust_threshold_witness`.

## Source correspondence

Anchored to `03_03_other_methods.tex` (Section 3.3),
`04_01_synthetic_redone.tex` (Section 4.1), and
`04_04_efficiency.tex` (Section 4.4, Table 1) of
`arXiv:2401.02012v1`.
-/

public section

open Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2401_02012
namespace Optimization

/-! ### Euclidean closed-ball projection (`03_03_other_methods.tex`, lines 14–18) -/

section ClosedBallProjection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Euclidean closed-ball projection onto `{z : X | ‖z‖ ≤ r}`: returns `x` if `‖x‖ ≤ r` and
radially scales `(r / ‖x‖) • x` onto the sphere of radius `r` otherwise. -/
@[expose] noncomputable def closedBallProj (r : ℝ) (x : X) : X :=
  if ‖x‖ ≤ r then x else (r / ‖x‖) • x

/-- Definitional unfolding of `Optimization.closedBallProj`. -/
theorem closedBallProj_def (r : ℝ) (x : X) :
    closedBallProj r x = if ‖x‖ ≤ r then x else (r / ‖x‖) • x := rfl

/-- Points already inside the closed ball `{z : X | ‖z‖ ≤ r}` are fixed by `closedBallProj r`. -/
@[simp] theorem closedBallProj_of_norm_le {r : ℝ} {x : X} (hx : ‖x‖ ≤ r) :
    closedBallProj r x = x :=
  ite_eq_left hx

/-- Points strictly outside the closed ball of radius `r` are scaled by `r / ‖x‖`. -/
theorem closedBallProj_of_r_lt_norm {r : ℝ} {x : X} (hx : r < ‖x‖) :
    closedBallProj r x = (r / ‖x‖) • x :=
  ite_eq_right (not_le_of_gt hx)

/-- For `0 ≤ r`, `closedBallProj r` fixes the origin `0`. -/
theorem closedBallProj_zero {r : ℝ} (hr : 0 ≤ r) :
    closedBallProj r (0 : X) = 0 :=
  closedBallProj_of_norm_le (by simpa using hr)

/-- Closed-form min-scaling formula `P(x) = min {1, r / ‖x‖} • x` (`03_03_other_methods.tex`,
line 16), valid for all `x : X` including `x = 0` when `0 ≤ r`. -/
theorem closedBallProj_eq_min_one_div_norm {r : ℝ} (hr : 0 ≤ r) (x : X) :
    closedBallProj r x = min (1 : ℝ) (r / ‖x‖) • x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [hr]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    by_cases hx : ‖x‖ ≤ r
    · have hle : (1 : ℝ) ≤ r / ‖x‖ := (le_div_iff₀ hxpos).mpr (by simpa using hx)
      rw [closedBallProj_of_norm_le hx, min_eq_left hle, one_smul]
    · have hlt : r < ‖x‖ := lt_of_not_ge hx
      have hle : r / ‖x‖ ≤ 1 := (div_le_iff₀ hxpos).mpr (by simpa using hlt.le)
      rw [closedBallProj_of_r_lt_norm hlt, min_eq_right hle]

/-- Feasibility of `closedBallProj r x`: `‖closedBallProj r x‖ ≤ r` whenever `0 ≤ r`. -/
theorem norm_closedBallProj_le {r : ℝ} (hr : 0 ≤ r) (x : X) :
    ‖closedBallProj r x‖ ≤ r := by
  by_cases hx : ‖x‖ ≤ r
  · simpa [closedBallProj_of_norm_le hx] using hx
  · have hlt : r < ‖x‖ := lt_of_not_ge hx
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hr hlt
    rw [closedBallProj_of_r_lt_norm hlt, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr hxpos.le), div_mul_cancel₀ _ hxpos.ne']

/-- Obtuse-angle variational inequality characterizing `closedBallProj r x` on the closed ball
of radius `r`: `⟪x - closedBallProj r x, z - closedBallProj r x⟫_ℝ ≤ 0` for all `‖z‖ ≤ r`. -/
theorem inner_sub_closedBallProj_le_zero {r : ℝ} (hr : 0 ≤ r) (x : X) {z : X} (hz : ‖z‖ ≤ r) :
    ⟪x - closedBallProj r x, z - closedBallProj r x⟫_ℝ ≤ 0 := by
  by_cases hx : ‖x‖ ≤ r
  · simp [closedBallProj_of_norm_le hx]
  · have hlt : r < ‖x‖ := lt_of_not_ge hx
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hr hlt
    set c : ℝ := r / ‖x‖
    have hc_lt : c < 1 := (div_lt_one hxpos).mpr hlt
    rw [closedBallProj_of_r_lt_norm hlt,
      show x - c • x = (1 - c) • x by rw [sub_smul, one_smul],
      real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hinner : ⟪x, z⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
      calc ⟪x, z⟫_ℝ ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
        _ ≤ ‖x‖ * r := mul_le_mul_of_nonneg_left hz hxpos.le
        _ = c * ‖x‖ ^ 2 := by dsimp [c]; field_simp [hxpos.ne']
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc_lt.le) (sub_nonpos.mpr hinner)

/-- Pythagorean distance-reduction inequality for `closedBallProj r`: for all `‖z‖ ≤ r`,
`‖x - closedBallProj r x‖ ^ 2 + ‖closedBallProj r x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2`. -/
theorem norm_sub_closedBallProj_sq_add_le {r : ℝ} (hr : 0 ≤ r) (x : X) {z : X} (hz : ‖z‖ ≤ r) :
    ‖x - closedBallProj r x‖ ^ 2 + ‖closedBallProj r x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  set p := closedBallProj r x
  have hsplit : x - z = (x - p) + (p - z) := by abel
  have hinner : 0 ≤ ⟪x - p, p - z⟫_ℝ := by
    rw [show p - z = -(z - p) by abel, inner_neg_right, neg_nonneg]
    exact inner_sub_closedBallProj_le_zero hr x hz
  rw [hsplit, norm_add_sq_real]
  linarith

/-- Variational optimality (`03_03_other_methods.tex`, line 14): `closedBallProj r x` minimizes
`z ↦ ‖x - z‖ ^ 2` over `Metric.closedBall 0 r`. -/
theorem isMinOn_norm_sub_sq_closedBallProj {r : ℝ} (hr : 0 ≤ r) (x : X) :
    IsMinOn (fun z : X ↦ ‖x - z‖ ^ 2) (Metric.closedBall (0 : X) r) (closedBallProj r x) := by
  intro z hz
  have hle := norm_sub_closedBallProj_sq_add_le hr x (mem_closedBall_zero_iff.mp hz)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hle

/-- Uniqueness of the squared-distance minimizer over `Metric.closedBall 0 r`: any minimizer `z`
in `Metric.closedBall 0 r` of `w ↦ ‖x - w‖ ^ 2` equals `closedBallProj r x`. -/
theorem unique_isMinOn_norm_sub_sq_closedBallProj {r : ℝ} (hr : 0 ≤ r) (x : X) :
    ∀ z ∈ Metric.closedBall (0 : X) r,
      IsMinOn (fun w : X ↦ ‖x - w‖ ^ 2) (Metric.closedBall (0 : X) r) z →
        z = closedBallProj r x := by
  intro z hz hmin
  have hp_mem : closedBallProj r x ∈ Metric.closedBall (0 : X) r :=
    mem_closedBall_zero_iff.mpr (norm_closedBallProj_le hr x)
  have hle1 : ‖x - z‖ ^ 2 ≤ ‖x - closedBallProj r x‖ ^ 2 := hmin hp_mem
  have hle2 := norm_sub_closedBallProj_sq_add_le hr x (mem_closedBall_zero_iff.mp hz)
  have hsq : ‖closedBallProj r x - z‖ ^ 2 ≤ 0 := by linarith
  have hzero : ‖closedBallProj r x - z‖ = 0 := by
    nlinarith [norm_nonneg (closedBallProj r x - z)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Agreement with `Optimization.metricProj` on `Metric.closedBall 0 r` in any complete real
inner product space. -/
theorem closedBallProj_eq_metricProj [CompleteSpace X] {r : ℝ} (hr : 0 ≤ r) (x : X) :
    closedBallProj r x = metricProj (Metric.closedBall (0 : X) r) x :=
  (eq_metricProj_iff ⟨0, Metric.mem_closedBall_self hr⟩ Metric.isClosed_closedBall
    (convex_closedBall (0 : X) r)).mpr ⟨mem_closedBall_zero_iff.mpr (norm_closedBallProj_le hr x),
    fun _ hy ↦ inner_sub_closedBallProj_le_zero hr x (mem_closedBall_zero_iff.mp hy)⟩

/-- Non-expansiveness (`1`-Lipschitz continuity) of `closedBallProj r` for `0 ≤ r`. -/
theorem lipschitzWith_one_closedBallProj [CompleteSpace X] {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith 1 (closedBallProj r : X → X) := by
  have hfn : (closedBallProj r : X → X) = metricProj (Metric.closedBall (0 : X) r) :=
    funext fun x ↦ closedBallProj_eq_metricProj hr x
  rw [hfn]
  exact lipschitzWith_one_metricProj (Metric.closedBall (0 : X) r)

end ClosedBallProjection

/-! ### Projected Gradient Descent (PGD) and random perturbation (`03_03_other_methods.tex`) -/

section PGDAndRandomPerturbation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Single inner Projected Gradient Descent (PGD) ascent step on the adversarial perturbation:
`P(δ + α • gradLoss δ)` (`03_03_other_methods.tex`, line 12). -/
@[expose] noncomputable def pgdAdvStep (gradLoss : X → X) (r α : ℝ) (δ : X) : X :=
  closedBallProj r (δ + α • gradLoss δ)

/-- Definitional unfolding of `Optimization.pgdAdvStep`. -/
theorem pgdAdvStep_def (gradLoss : X → X) (r α : ℝ) (δ : X) :
    pgdAdvStep gradLoss r α δ = closedBallProj r (δ + α • gradLoss δ) := rfl

/-- Multi-step PGD iteration sequence `δ^{(k)}` starting at `δ₀` with step-size schedule `α`. -/
@[expose] noncomputable def pgdAdvIter (gradLoss : X → X) (r : ℝ) (α : ℕ → ℝ) (δ₀ : X) : ℕ → X
  | 0 => δ₀
  | k + 1 => pgdAdvStep gradLoss r (α k) (pgdAdvIter gradLoss r α δ₀ k)

/-- Definitional unfolding of `Optimization.pgdAdvIter`. -/
theorem pgdAdvIter_def (gradLoss : X → X) (r : ℝ) (α : ℕ → ℝ) (δ₀ : X) :
    pgdAdvIter gradLoss r α δ₀ = fun k ↦ match k with
      | 0 => δ₀
      | k + 1 => pgdAdvStep gradLoss r (α k) (pgdAdvIter gradLoss r α δ₀ k) := by
  ext k; cases k <;> rfl

/-- Base case (`k = 0`) of `Optimization.pgdAdvIter`. -/
@[simp] theorem pgdAdvIter_zero (gradLoss : X → X) (r : ℝ) (α : ℕ → ℝ) (δ₀ : X) :
    pgdAdvIter gradLoss r α δ₀ 0 = δ₀ := rfl

/-- Inductive step (`k + 1`) of `Optimization.pgdAdvIter`. -/
@[simp] theorem pgdAdvIter_succ (gradLoss : X → X) (r : ℝ) (α : ℕ → ℝ) (δ₀ : X) (k : ℕ) :
    pgdAdvIter gradLoss r α δ₀ (k + 1) =
      pgdAdvStep gradLoss r (α k) (pgdAdvIter gradLoss r α δ₀ k) := rfl

/-- Every positive iterate `pgdAdvIter gradLoss r α δ₀ (k + 1)` lies in the closed ball of
radius `r` whenever `0 ≤ r`. -/
theorem norm_pgdAdvIter_succ_le (gradLoss : X → X) {r : ℝ} (hr : 0 ≤ r) (α : ℕ → ℝ)
    (δ₀ : X) (k : ℕ) : ‖pgdAdvIter gradLoss r α δ₀ (k + 1)‖ ≤ r :=
  norm_closedBallProj_le hr _

/-- When `‖δ₀‖ ≤ r` and `0 ≤ r`, all iterates `pgdAdvIter gradLoss r α δ₀ k` remain in the
closed ball of radius `r`. -/
theorem norm_pgdAdvIter_le (gradLoss : X → X) {r : ℝ} (hr : 0 ≤ r) (α : ℕ → ℝ)
    {δ₀ : X} (hδ₀ : ‖δ₀‖ ≤ r) : ∀ k : ℕ, ‖pgdAdvIter gradLoss r α δ₀ k‖ ≤ r
  | 0 => hδ₀
  | k + 1 => norm_pgdAdvIter_succ_le gradLoss hr α δ₀ k

/-- Exact KKT fixed-point equivalence for the inner PGD step: for `0 < r` and `0 < α`,
`δStar` is a fixed point of `pgdAdvStep g r α` if and only if there exists a nonnegative
Lagrange multiplier `lam ≥ 0` satisfying first-order stationarity `-g δStar + lam • δStar = 0`,
primal feasibility `‖δStar‖ ≤ r`, and complementary slackness `lam * (‖δStar‖ - r) = 0`. -/
theorem pgdAdvStep_eq_self_iff_kkt_eq {g : X → X} {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (δStar : X) :
    pgdAdvStep g r α δStar = δStar ↔
      ∃ lam : ℝ, -g δStar + lam • δStar = 0 ∧ ‖δStar‖ ≤ r ∧ 0 ≤ lam ∧
        lam * (‖δStar‖ - r) = 0 := by
  rw [pgdAdvStep_def]
  constructor
  · intro hp
    have hnorm : ‖δStar‖ ≤ r := hp ▸ norm_closedBallProj_le hr.le _
    set y := δStar + α • g δStar
    by_cases hy : ‖y‖ ≤ r
    · have hyg : y = δStar := by rw [← hp, closedBallProj_of_norm_le hy]
      have hsmul : α • g δStar = 0 := by
        rw [← add_sub_cancel_left δStar (α • g δStar)]
        exact sub_eq_zero.mpr hyg
      have hg0 : g δStar = 0 := (smul_eq_zero_iff_right hα.ne').mp hsmul
      exact ⟨0, by simp [hg0], hnorm, le_rfl, by simp⟩
    · have hlt : r < ‖y‖ := lt_of_not_ge hy
      set n : ℝ := ‖y‖
      have hypos : 0 < n := lt_trans hr hlt
      have hscaled : (r / n) • y = δStar := by
        simpa [n, closedBallProj_of_r_lt_norm hlt] using hp
      have hnorm_eq : ‖δStar‖ = r := by
        rw [← hscaled, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hypos.le),
          div_mul_cancel₀ _ hypos.ne']
      have hy_eq : y = (n / r) • δStar := by
        rw [← hscaled, smul_smul, div_mul_div_cancel₀ hr.ne', div_self hypos.ne', one_smul]
      refine ⟨(n - r) / (α * r), ?_, hnorm,
        div_nonneg (sub_nonneg.mpr hlt.le) (mul_pos hα hr).le,
        by rw [hnorm_eq, sub_self, mul_zero]⟩
      have hsub : α • g δStar = y - δStar := by dsimp [y]; abel
      have h1 : g δStar = α⁻¹ • (y - δStar) := by
        rw [← hsub, inv_smul_smul₀ hα.ne']
      have hg_eq : g δStar = ((n - r) / (α * r)) • δStar := by
        rw [h1, hy_eq, smul_sub, smul_smul, ← sub_smul]
        congr 1
        field_simp [hα.ne', hr.ne']
      rw [hg_eq, neg_add_cancel]
  · rintro ⟨lam, hstat, hnorm, hlam, hcompl⟩
    have hg : g δStar = lam • δStar := neg_add_eq_zero.mp hstat
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [hg, zero_smul, smul_zero, add_zero, closedBallProj_of_norm_le hnorm]
    · have hnorm_eq : ‖δStar‖ = r :=
        sub_eq_zero.mp ((mul_eq_zero.mp hcompl).resolve_left hlam_pos.ne')
      set c : ℝ := 1 + α * lam
      have hc_gt : 1 < c := by dsimp [c]; nlinarith
      have hy_eq : δStar + α • g δStar = c • δStar := by
        dsimp [c]; rw [hg, smul_smul, add_smul, one_smul]
      have hnorm_y : r < ‖δStar + α • g δStar‖ := by
        rw [hy_eq, norm_smul, Real.norm_of_nonneg (by linarith), hnorm_eq]
        nlinarith
      rw [closedBallProj_of_r_lt_norm hnorm_y, hy_eq, norm_smul,
        Real.norm_of_nonneg (by linarith), hnorm_eq, smul_smul,
        show r / (c * r) * c = 1 by field_simp [hr.ne', show c ≠ 0 by linarith], one_smul]

/-- Cone-stationarity equivalence for PGD fixed points via `Optimization.projectedGradient`:
for `0 ≤ r`, `0 < α`, and `‖δStar‖ ≤ r`, `pgdAdvStep g r α δStar = δStar` if and only if
`projectedGradient (Metric.closedBall 0 r) (-g δStar) δStar = 0`. -/
theorem pgdAdvStep_eq_self_iff_projectedGradient_eq_zero [CompleteSpace X] {g : X → X}
    {r α : ℝ} (hr : 0 ≤ r) (hα : 0 < α) {δStar : X} (hδ : ‖δStar‖ ≤ r) :
    pgdAdvStep g r α δStar = δStar ↔
      projectedGradient (Metric.closedBall (0 : X) r) (-g δStar) δStar = 0 := by
  have hmem : δStar ∈ Metric.closedBall (0 : X) r := mem_closedBall_zero_iff.mpr hδ
  have h02 : metricProj (Metric.closedBall (0 : X) r) (δStar - -(α • g δStar)) = δStar ↔
      -(-(α • g δStar)) ∈ normalCone (Metric.closedBall (0 : X) r) δStar :=
    (criticality_tfae Metric.isClosed_closedBall (convex_closedBall (0 : X) r)
      hmem (-(α • g δStar))).out 1 3
  rw [pgdAdvStep_def, closedBallProj_eq_metricProj hr,
    show δStar + α • g δStar = δStar - (-(α • g δStar)) by abel,
    h02, neg_neg, projectedGradient_eq_zero_iff (convex_closedBall (0 : X) r) hmem, neg_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ smul_mem_normalCone hα.le h⟩
  simpa [smul_smul, inv_mul_cancel₀ hα.ne'] using smul_mem_normalCone (inv_pos.mpr hα).le h

/-- Sphere rescaling operator used in the Random Perturbation control (`03_03_other_methods.tex`,
lines 4–7): maps a nonzero vector `u` to `(r / ‖u‖) • u` on the sphere of radius `r`, and `0`
to `0`. -/
@[expose] noncomputable def rescaleToSphere (r : ℝ) (u : X) : X :=
  @ite X (u = 0) (Classical.propDecidable _) 0 ((r / ‖u‖) • u)

/-- Definitional unfolding of `Optimization.rescaleToSphere`. -/
theorem rescaleToSphere_def (r : ℝ) (u : X) :
    rescaleToSphere r u = @ite X (u = 0) (Classical.propDecidable _) 0 ((r / ‖u‖) • u) := rfl

/-- Rescaling the zero vector returns `0`. -/
@[simp] theorem rescaleToSphere_zero (r : ℝ) :
    rescaleToSphere r (0 : X) = 0 :=
  ite_eq_left rfl

/-- Every nonzero vector rescaled by `rescaleToSphere r` with `0 ≤ r` has exact norm `r`. -/
theorem norm_rescaleToSphere {r : ℝ} (hr : 0 ≤ r) {u : X} (hu : u ≠ 0) :
    ‖rescaleToSphere r u‖ = r := by
  rw [rescaleToSphere_def, ite_eq_right hu, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr (norm_nonneg u)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

end PGDAndRandomPerturbation

/-! ### Computational efficiency Table 1 (`04_04_efficiency.tex`, `tab:num-eff-epoch times`) -/

section EfficiencyBenchmarks

/-- Perturbation radii `0.10, 0.12, 0.14, 0.16, 0.18, 0.20` tested in Table 1
(`04_04_efficiency.tex`). -/
@[expose] def tableOneRadii : Fin 6 → ℝ := ![0.10, 0.12, 0.14, 0.16, 0.18, 0.20]

/-- Recorded average PGD epoch times (seconds) on the Synthetic dataset (`04_04_efficiency.tex`,
Table 1). -/
@[expose] def syntheticPGDTimes : Fin 6 → ℝ := ![2.680, 3.597, 4.228, 4.486, 5.061, 5.080]

/-- Recorded average TRS epoch times (seconds) on the Synthetic dataset (`04_04_efficiency.tex`,
Table 1). -/
@[expose] def syntheticTRSTimes : Fin 6 → ℝ := ![1.945, 1.875, 1.806, 1.891, 1.742, 1.752]

/-- Recorded average Random Perturbation epoch times (seconds) on the Synthetic dataset
(`04_04_efficiency.tex`, Table 1). -/
@[expose] def syntheticRNDTimes : Fin 6 → ℝ := ![0.0387, 0.0366, 0.0387, 0.0389, 0.0387, 0.0375]

/-- Recorded average PGD epoch times (seconds) on the Adult dataset (`04_04_efficiency.tex`,
Table 1). -/
@[expose]
def adultPGDTimes : Fin 6 → ℝ := ![512.970, 593.173, 697.399, 1146.856, 1689.761, 1854.932]

/-- Recorded average TRS epoch times (seconds) on the Adult dataset (`04_04_efficiency.tex`,
Table 1). -/
@[expose] def adultTRSTimes : Fin 6 → ℝ := ![60.372, 61.557, 57.723, 58.707, 57.492, 59.061]

/-- Recorded average Random Perturbation epoch times (seconds) on the Adult dataset
(`04_04_efficiency.tex`, Table 1). -/
@[expose] def adultRNDTimes : Fin 6 → ℝ := ![0.0947, 0.101, 0.0972, 0.0919, 0.0974, 0.0939]

/-- Recorded average PGD epoch times (seconds) on the LSAT dataset (`04_04_efficiency.tex`,
Table 1). -/
@[expose] def lsatPGDTimes : Fin 6 → ℝ := ![1.129, 1.559, 2.844, 3.575, 3.347, 2.752]

/-- Recorded average TRS epoch times (seconds) on the LSAT dataset (`04_04_efficiency.tex`,
Table 1). -/
@[expose] def lsatTRSTimes : Fin 6 → ℝ := ![0.396, 0.396, 0.421, 0.371, 0.414, 0.385]

/-- Recorded average Random Perturbation epoch times (seconds) on the LSAT dataset
(`04_04_efficiency.tex`, Table 1). -/
@[expose] def lsatRNDTimes : Fin 6 → ℝ := ![0.0107, 0.0123, 0.0154, 0.0122, 0.0162, 0.0104]

/-- Synthetic dataset epoch speedup bounds (`04_04_efficiency.tex`, line 40): across all 6 radii,
`PGD / TRS` lies strictly between `1.37` and `2.91` (reported as `1.4` to `2.9` times faster). -/
theorem syntheticEpochSpeedup_bounds (i : Fin 6) :
    137 / 100 < syntheticPGDTimes i / syntheticTRSTimes i ∧
      syntheticPGDTimes i / syntheticTRSTimes i < 291 / 100 := by
  fin_cases i <;> norm_num [syntheticPGDTimes, syntheticTRSTimes]

/-- Adult dataset epoch speedup bounds (`04_04_efficiency.tex`, line 40): across all 6 radii,
`PGD / TRS` lies strictly between `8.49` and `31.41` (reported as `8.5` to `31.4` times faster). -/
theorem adultEpochSpeedup_bounds (i : Fin 6) :
    849 / 100 < adultPGDTimes i / adultTRSTimes i ∧
      adultPGDTimes i / adultTRSTimes i < 3141 / 100 := by
  fin_cases i <;> norm_num [adultPGDTimes, adultTRSTimes]

/-- LSAT dataset epoch speedup bounds (`04_04_efficiency.tex`, line 40): across all 6 radii,
`PGD / TRS` lies strictly between `2.85` and `9.64` (reported as `2.9` to `9.6` times faster). -/
theorem lsatEpochSpeedup_bounds (i : Fin 6) :
    285 / 100 < lsatPGDTimes i / lsatTRSTimes i ∧
      lsatPGDTimes i / lsatTRSTimes i < 964 / 100 := by
  fin_cases i <;> norm_num [lsatPGDTimes, lsatTRSTimes]

/-- Minimum `PGD / TRS` speedup occurs at the smallest radius `r = 0.10` (index `0`) in all three
datasets (`04_04_efficiency.tex`, line 42). -/
theorem tableOne_min_at_smallest_radius :
    (∀ i : Fin 6, syntheticPGDTimes 0 / syntheticTRSTimes 0 ≤
      syntheticPGDTimes i / syntheticTRSTimes i) ∧
    (∀ i : Fin 6, adultPGDTimes 0 / adultTRSTimes 0 ≤
      adultPGDTimes i / adultTRSTimes i) ∧
    (∀ i : Fin 6, lsatPGDTimes 0 / lsatTRSTimes 0 ≤
      lsatPGDTimes i / lsatTRSTimes i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [syntheticPGDTimes, syntheticTRSTimes]
  · fin_cases i <;> norm_num [adultPGDTimes, adultTRSTimes]
  · fin_cases i <;> norm_num [lsatPGDTimes, lsatTRSTimes]

/-- Maximum `PGD / TRS` speedup occurs among the three largest radii `r ∈ {0.16, 0.18, 0.20}`
(index `i ≥ 3`) in all three datasets (`04_04_efficiency.tex`, line 42). -/
theorem tableOne_max_at_large_radii :
    (∃ i : Fin 6, 3 ≤ i.val ∧ ∀ j : Fin 6,
      syntheticPGDTimes j / syntheticTRSTimes j ≤
        syntheticPGDTimes i / syntheticTRSTimes i) ∧
    (∃ i : Fin 6, 3 ≤ i.val ∧ ∀ j : Fin 6,
      adultPGDTimes j / adultTRSTimes j ≤
        adultPGDTimes i / adultTRSTimes i) ∧
    (∃ i : Fin 6, 3 ≤ i.val ∧ ∀ j : Fin 6,
      lsatPGDTimes j / lsatTRSTimes j ≤
        lsatPGDTimes i / lsatTRSTimes i) := by
  refine ⟨⟨4, by decide, fun j ↦ ?_⟩, ⟨5, by decide, fun j ↦ ?_⟩, ⟨3, by decide, fun j ↦ ?_⟩⟩
  · fin_cases j <;> norm_num [syntheticPGDTimes, syntheticTRSTimes]
  · fin_cases j <;> norm_num [adultPGDTimes, adultTRSTimes]
  · fin_cases j <;> norm_num [lsatPGDTimes, lsatTRSTimes]

/-- Across all three datasets and all 6 radii, Random Perturbation has strictly shorter epoch time
than TRS, which in turn has strictly shorter epoch time than PGD (`04_04_efficiency.tex`,
line 40). -/
theorem tableOne_rnd_fastest (i : Fin 6) :
    syntheticRNDTimes i < syntheticTRSTimes i ∧ syntheticTRSTimes i < syntheticPGDTimes i ∧
    adultRNDTimes i < adultTRSTimes i ∧ adultTRSTimes i < adultPGDTimes i ∧
    lsatRNDTimes i < lsatTRSTimes i ∧ lsatTRSTimes i < lsatPGDTimes i := by
  fin_cases i <;> norm_num [syntheticRNDTimes, syntheticTRSTimes, syntheticPGDTimes,
    adultRNDTimes, adultTRSTimes, adultPGDTimes, lsatRNDTimes, lsatTRSTimes, lsatPGDTimes]

end EfficiencyBenchmarks

/-! ### Synthetic 2D linear-classifier fairness benchmark (`04_01_synthetic_redone.tex`) -/

section Synthetic2DFairness

/-- Linear threshold classifier on `EuclideanSpace ℝ (Fin 2)` with normal vector `w` and
threshold `τ`, predicting `true` iff `τ ≤ ⟪w, x⟫_ℝ`. -/
@[expose] noncomputable def linThresholdPred (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Bool :=
  decide (τ ≤ ⟪w, x⟫_ℝ)

/-- Empirical conditional probability `P(event = true | cond = true)` over a finite sample of
size `N`. -/
@[expose] noncomputable def empCondRate {N : ℕ} (event cond : Fin N → Bool) : ℝ :=
  ((Finset.univ.filter fun i ↦ (event i && cond i) = true).card : ℝ) /
    ((Finset.univ.filter fun i ↦ cond i = true).card : ℝ)

/-- Empirical Independence gap `|P(Ŷ = 1 | s = A) - P(Ŷ = 1 | s = B)|` (`02_03_fairness.tex`,
eq. (2.6)), where `s i = false` denotes group `A` and `s i = true` denotes group `B`. -/
@[expose] noncomputable def empIndependenceGap {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (s : Fin N → Bool) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : ℝ :=
  |empCondRate (fun i ↦ linThresholdPred w τ (x i)) (fun i ↦ !s i) -
    empCondRate (fun i ↦ linThresholdPred w τ (x i)) s|

/-- Empirical Separation gap `|P(Ŷ = 1 | Y = yVal, s = A) - P(Ŷ = 1 | Y = yVal, s = B)|`
(`02_03_fairness.tex`, eq. (2.7)). -/
@[expose] noncomputable def empSeparationGap {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (s y : Fin N → Bool) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) (yVal : Bool) : ℝ :=
  |empCondRate (fun i ↦ linThresholdPred w τ (x i)) (fun i ↦ (y i == yVal) && !s i) -
    empCondRate (fun i ↦ linThresholdPred w τ (x i)) (fun i ↦ (y i == yVal) && s i)|

/-- Empirical Sufficiency gap `|P(Y = 1 | Ŷ = yHat, s = A) - P(Y = 1 | Ŷ = yHat, s = B)|`
(`02_03_fairness.tex`, eq. (2.8)). -/
@[expose] noncomputable def empSufficiencyGap {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (s y : Fin N → Bool) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) (yHat : Bool) : ℝ :=
  |empCondRate y (fun i ↦ (linThresholdPred w τ (x i) == yHat) && !s i) -
    empCondRate y (fun i ↦ (linThresholdPred w τ (x i) == yHat) && s i)|

/-- Sensitive group membership for the 8-point synthetic 2D cohort (`false` = `A`, `true` = `B`). -/
@[expose] def synthGroup : Fin 8 → Bool := ![false, false, false, false, true, true, true, true]

/-- True binary qualification labels for the 8-point synthetic 2D cohort (`true` = `1`,
`false` = `0`). -/
@[expose] def synthLabel : Fin 8 → Bool := ![true, true, false, false, true, true, false, false]

/-- Pre-shift 2D feature points in `EuclideanSpace ℝ (Fin 2)`, cleanly separated by the fair
hyperplane `x₁ + x₂ = 1` (`04_01_synthetic_redone.tex`, Figure 1(a)). -/
@[expose] def synthPrePoints : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  ![ WithLp.toLp 2 ![0.80, 0.80],
     WithLp.toLp 2 ![0.55, 0.55],
     WithLp.toLp 2 ![0.40, 0.40],
     WithLp.toLp 2 ![0.30, 0.30],
     WithLp.toLp 2 ![0.70, 0.70],
     WithLp.toLp 2 ![0.51, 0.51],
     WithLp.toLp 2 ![0.48, 0.48],
     WithLp.toLp 2 ![0.30, 0.30] ]

/-- Post-shift 2D feature points in `EuclideanSpace ℝ (Fin 2)`, obtained by shifting group `A`
scores down by `(-0.15, -0.15)` and group `B` scores up by `(+0.10, +0.10)`
(`04_01_synthetic_redone.tex`, lines 1 & 85). -/
@[expose] def synthPostPoints : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun i ↦
  synthPrePoints i +
    if synthGroup i then WithLp.toLp 2 ![0.10, 0.10] else WithLp.toLp 2 ![-0.15, -0.15]

private def boolInd (b : Bool) : ℝ := if b then 1 else 0

@[simp] private lemma boolInd_true : boolInd true = 1 := rfl
@[simp] private lemma boolInd_false : boolInd false = 0 := rfl

private lemma inner_ones_toLp_two (a b : ℝ) :
    ⟪WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![a, b]⟫_ℝ = a + b := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_one]

private lemma decide_le_iff_eq {a b : ℝ} (h : a = b) (τ : ℝ) :
    decide (τ ≤ a) = decide (τ ≤ b) := by
  subst h; rfl

private lemma natCast_bool_ite (b : Bool) :
    ((if b = true then 1 else 0 : ℕ) : ℝ) = boolInd b := by
  cases b <;> norm_num

private lemma card_filter_fin8 (f : Fin 8 → Bool) :
    ((Finset.univ.filter fun i ↦ f i = true).card : ℝ) =
      boolInd (f 0) + boolInd (f 1) + boolInd (f 2) + boolInd (f 3) +
      boolInd (f 4) + boolInd (f 5) + boolInd (f 6) + boolInd (f 7) := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, natCast_bool_ite, add_zero, add_assoc]
  rfl

private lemma empCondRate_fin8 (event cond : Fin 8 → Bool) :
    empCondRate event cond =
      (boolInd (event 0 && cond 0) + boolInd (event 1 && cond 1) +
       boolInd (event 2 && cond 2) + boolInd (event 3 && cond 3) +
       boolInd (event 4 && cond 4) + boolInd (event 5 && cond 5) +
       boolInd (event 6 && cond 6) + boolInd (event 7 && cond 7)) /
      (boolInd (cond 0) + boolInd (cond 1) + boolInd (cond 2) + boolInd (cond 3) +
       boolInd (cond 4) + boolInd (cond 5) + boolInd (cond 6) + boolInd (cond 7)) := by
  rw [empCondRate, card_filter_fin8, card_filter_fin8]

private lemma linThresholdPred_synthPrePoints (τ : ℝ) (i : Fin 8) :
    linThresholdPred (WithLp.toLp 2 ![1, 1]) τ (synthPrePoints i) =
      (![ decide (τ ≤ 1.60), decide (τ ≤ 1.10), decide (τ ≤ 0.80), decide (τ ≤ 0.60),
          decide (τ ≤ 1.40), decide (τ ≤ 1.02), decide (τ ≤ 0.96), decide (τ ≤ 0.60) ] :
        Fin 8 → Bool) i := by
  fin_cases i <;>
    exact decide_le_iff_eq (by dsimp [synthPrePoints]; rw [inner_ones_toLp_two]; norm_num) τ

private lemma linThresholdPred_synthPostPoints (τ : ℝ) (i : Fin 8) :
    linThresholdPred (WithLp.toLp 2 ![1, 1]) τ (synthPostPoints i) =
      (![ decide (τ ≤ 1.30), decide (τ ≤ 0.80), decide (τ ≤ 0.50), decide (τ ≤ 0.30),
          decide (τ ≤ 1.60), decide (τ ≤ 1.22), decide (τ ≤ 1.16), decide (τ ≤ 0.80) ] :
        Fin 8 → Bool) i := by
  fin_cases i <;>
    exact decide_le_iff_eq (by
      dsimp [synthPostPoints, synthPrePoints, synthGroup]
      rw [inner_add_right, inner_ones_toLp_two, inner_ones_toLp_two]
      norm_num) τ

/-- Synthetic 2D fairness/threshold witness (`04_01_synthetic_redone.tex`, lines 1 & 82–85):
for the linear classifier with normal `w = (1, 1)` on `EuclideanSpace ℝ (Fin 2)`:
1. On pre-shift data `synthPrePoints`, the nonrobust hyperplane `x₁ + x₂ = 1` achieves zero
   Independence, Separation (`Y = 1` and `Y = 0`), and Sufficiency (`Ŷ = 1` and `Ŷ = 0`) gaps.
2. On post-shift data `synthPostPoints`, the nonrobust hyperplane `x₁ + x₂ = 1` suffers strictly
   positive Independence (`1/2`), Separation (`1/2`), and Sufficiency (`1/3`) gaps.
3. Raising the decision threshold from `x₁ + x₂ = 1` to `x₁ + x₂ = 1.25` (`5 / 4`) eliminates
   the false-positive `B` sample and strictly reduces both the Independence gap and the
   Separation gaps (as well as the Sufficiency gaps). -/
theorem synthetic2D_unfair_vs_robust_threshold_witness :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    empIndependenceGap synthPrePoints synthGroup w 1 = 0 ∧
    empSeparationGap synthPrePoints synthGroup synthLabel w 1 true = 0 ∧
    empSeparationGap synthPrePoints synthGroup synthLabel w 1 false = 0 ∧
    empSufficiencyGap synthPrePoints synthGroup synthLabel w 1 true = 0 ∧
    empSufficiencyGap synthPrePoints synthGroup synthLabel w 1 false = 0 ∧
    0 < empIndependenceGap synthPostPoints synthGroup w 1 ∧
    0 < empSeparationGap synthPostPoints synthGroup synthLabel w 1 true ∧
    0 < empSeparationGap synthPostPoints synthGroup synthLabel w 1 false ∧
    0 < empSufficiencyGap synthPostPoints synthGroup synthLabel w 1 true ∧
    0 < empSufficiencyGap synthPostPoints synthGroup synthLabel w 1 false ∧
    empIndependenceGap synthPostPoints synthGroup w (5 / 4) <
      empIndependenceGap synthPostPoints synthGroup w 1 ∧
    empSeparationGap synthPostPoints synthGroup synthLabel w (5 / 4) true <
      empSeparationGap synthPostPoints synthGroup synthLabel w 1 true ∧
    empSeparationGap synthPostPoints synthGroup synthLabel w (5 / 4) false <
      empSeparationGap synthPostPoints synthGroup synthLabel w 1 false ∧
    empSufficiencyGap synthPostPoints synthGroup synthLabel w (5 / 4) true <
      empSufficiencyGap synthPostPoints synthGroup synthLabel w 1 true ∧
    empSufficiencyGap synthPostPoints synthGroup synthLabel w (5 / 4) false <
      empSufficiencyGap synthPostPoints synthGroup synthLabel w 1 false := by
  intro w
  simp only [w, empIndependenceGap, empSeparationGap, empSufficiencyGap, empCondRate_fin8,
    linThresholdPred_synthPrePoints, linThresholdPred_synthPostPoints, synthGroup, synthLabel]
  norm_num

end Synthetic2DFairness

end Optimization
end Papers.arxiv_2401_02012
