module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliz Akindji, Julia Slipantschuk, Oscar F.
   Bandtlow, Wolfram Just, "Convergence properties of dynamic mode decomposition for analytic
   interval maps", arXiv:2404.08512, https://arxiv.org/abs/2404.08512. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_08512.HardyDisk
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Analytic Full Branch Maps, Transfer Operators, and Koopman Operators

This module formalizes the standing assumptions for expanding analytic full branch interval maps
on `[-1, 1]` and constructs the associated transfer (Perron-Frobenius) operator on bounded
holomorphic spaces `HInftyDisk` and scaled Hardy-Hilbert spaces `HardyDisk`, its compact
factorization, quantitative finite-rank Taylor approximation bounds, the `L^2` duality relation,
the Banach-adjoint Koopman operator on `StrongDual ℂ (HardyDisk ρ)`, and concrete piecewise linear
examples.

## Main declarations

- `Papers.arxiv_2404_08512.AnalyticFullBranchMap`: structure encoding an analytic full branch map
  on
  `[-1, 1]` with `d` inverse branches extending holomorphically from `D_R` into `D_r` (`1 < r < R`).
- `Papers.arxiv_2404_08512.AnalyticFullBranchMap.derivSumSup`: uniform bound
  `sup_{z ∈ D_R} ∑ ℓ, ‖(φ ℓ)' z‖`.
- `Papers.arxiv_2404_08512.AnalyticFullBranchMap.branchDerivSup`: supremum
  `sup_{y ∈ [-1, 1] \ S} |T'(y)|` with `1 ≤ branchDerivSup`.
- `Papers.arxiv_2404_08512.transferOpHInfty`,
  `Papers.arxiv_2404_08512.norm_transferOpHInfty_le`:
  bounded transfer operator `H^∞(D_r) →L[ℂ] H^∞(D_R)`.
- `Papers.arxiv_2404_08512.transferOpH2`,
  `Papers.arxiv_2404_08512.isCompactOperator_transferOpH2`,
  `Papers.arxiv_2404_08512.norm_transferOpH2_sub_proj_comp_le`,
  `Papers.arxiv_2404_08512.norm_transferOpH2_sub_comp_proj_le`,
  `Papers.arxiv_2404_08512.norm_transferOpH2_sub_proj_comp_proj_le`,
  `Papers.arxiv_2404_08512.norm_transferOpH2_sub_proj_comp_proj_opt_le`:
  compact transfer operator on `H^2(D_ρ)` and its finite-rank approximation rates.
- `Papers.arxiv_2404_08512.integral_comp_mul_eq_integral_mul_transferOp`: duality identity on
  `[-1, 1]`.
- `Papers.arxiv_2404_08512.koopmanOp`, `Papers.arxiv_2404_08512.isCompactOperator_koopmanOp`,
  `Papers.arxiv_2404_08512.l2PairingFunctional`,
  `Papers.arxiv_2404_08512.koopmanOp_l2PairingFunctional`:
  Banach-adjoint Koopman operator on `(H^2(D_ρ))'` and its action on `L^2([-1, 1])` functionals.
- `Papers.arxiv_2404_08512.skewedDoublingMap`, `Papers.arxiv_2404_08512.uniformExpandingMap`,
  `Papers.arxiv_2404_08512.uniformExpandingMap_seven_satisfies_gamma_bound`:
  concrete non-degenerate witnesses.

## Source correspondence

- `\label{sec:2.1}` (standing assumptions and `\label{eq:2.1.3}`):
  `AnalyticFullBranchMap`, `integral_comp_mul_eq_integral_mul_transferOp`.
- `\label{lem:3}`: `transferOpHInfty`, `norm_transferOpHInfty_le`.
- `\label{lem:4}`: `transferOpH2`, `isCompactOperator_transferOpH2`,
  `norm_transferOpH2_sub_proj_comp_le`, `norm_transferOpH2_sub_comp_proj_le`,
  `norm_transferOpH2_sub_proj_comp_proj_le`, `norm_transferOpH2_sub_proj_comp_proj_opt_le`.
- Remark 2.18: `koopmanOp`, `l2PairingFunctional`,
  `koopmanOp_l2PairingFunctional`.
- `\label{sec:3.1}`: `skewedDoublingMap`, `uniformExpandingMap`.

## Formalization Notes

- Section 2.1 (`ms.tex`, lines 257–278) requires only `φ_ℓ ∈ H^∞(D_R)` and `φ_ℓ(D_R) ⊆ D_r`, which
  does not imply `φ_ℓ' ∈ H^∞(D_R)` needed for Lemma 2.3 and the exact-radius-`R`
  bounds that follow. `AnalyticFullBranchMap.φ_deriv_bdd` makes `φ_ℓ' ∈ H^∞(D_R)` explicit; see
  `README.md#formalization-notes` and `Main.lean` (`lemma3_unbounded_deriv_counterexample`)
  for a compiling counterexample without `φ_deriv_bdd`.
- `AnalyticFullBranchMap.{T_at_zero, T_at_last, T_at_interior}` records the branch-limit value
  convention at partition endpoints and critical points (matching Lemma 2.5 / `IsPiecewiseC1On`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2404_08512

/-! ### Standing assumptions: analytic full branch maps -/

/-- An expanding analytic full branch map `T : [-1, 1] → [-1, 1]` with `d > 0` branches whose
inverse branches `φ ℓ` extend holomorphically to the open disk `Metric.ball (0 : ℂ) R` and map it
into `Metric.ball (0 : ℂ) r` with `1 < r < R`. -/
structure AnalyticFullBranchMap where
  /-- Number of full branches. -/
  d : ℕ
  /-- Positivity of the number of branches. -/
  hd : 0 < d
  /-- The interval map `T : ℝ → ℝ`. -/
  T : ℝ → ℝ
  /-- `T` preserves the closed interval `[-1, 1]`. -/
  mapsTo_Icc : Set.MapsTo T (Set.Icc (-1) 1) (Set.Icc (-1) 1)
  /-- Strictly increasing partition points `-1 = pts 0 < pts 1 < ... < pts d = 1`. -/
  pts : Fin (d + 1) → ℝ
  /-- The partition points are strictly increasing. -/
  pts_strictMono : StrictMono pts
  /-- Left endpoint of the partition is `-1`. -/
  pts_zero : pts 0 = -1
  /-- Right endpoint of the partition is `1`. -/
  pts_last : pts (Fin.last d) = 1
  /-- Inner disk radius `r > 1`. -/
  r : ℝ
  /-- Outer disk radius `R > r`. -/
  R : ℝ
  /-- Expansion radius condition `1 < r`. -/
  hr_gt_one : 1 < r
  /-- Concentric disk condition `r < R`. -/
  hrR : r < R
  /-- Holomorphic inverse branches `φ ℓ : ℂ → ℂ` on `Metric.ball 0 R`. -/
  φ : Fin d → ℂ → ℂ
  /-- Each inverse branch is complex-differentiable on `Metric.ball 0 R`. -/
  φ_diff : ∀ ℓ, DifferentiableOn ℂ (φ ℓ) (Metric.ball 0 R)
  /-- Each inverse branch maps `Metric.ball 0 R` into `Metric.ball 0 r`. -/
  φ_mapsTo_ball : ∀ ℓ, Set.MapsTo (φ ℓ) (Metric.ball 0 R) (Metric.ball 0 r)
  /-- Each inverse branch has bounded complex derivative on `Metric.ball 0 R`. -/
  φ_deriv_bdd : ∀ ℓ, ∃ B : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv (φ ℓ) z‖ ≤ B
  /-- Real restrictions `φReal ℓ : ℝ → ℝ` of the inverse branches. -/
  φReal : Fin d → ℝ → ℝ
  /-- Compatibility of `φReal ℓ` with `φ ℓ` on `[-1, 1]`. -/
  φReal_eq : ∀ ℓ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, (φReal ℓ x : ℂ) = φ ℓ (x : ℂ)
  /-- Branch orientation sign `σ ℓ ∈ {1, -1}`. -/
  σ : Fin d → ℝ
  /-- Each orientation sign is `1` or `-1`. -/
  σ_sq : ∀ ℓ, σ ℓ = 1 ∨ σ ℓ = -1
  /-- Nonvanishing signed derivative of each real inverse branch on `[-1, 1]`. -/
  φReal_deriv_sign : ∀ ℓ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < σ ℓ * deriv (φReal ℓ) x
  /-- Endpoint values of each real inverse branch. -/
  φReal_endpoints : ∀ ℓ,
    (σ ℓ = 1 → φReal ℓ (-1) = pts ℓ.castSucc ∧ φReal ℓ 1 = pts ℓ.succ) ∧
    (σ ℓ = -1 → φReal ℓ (-1) = pts ℓ.succ ∧ φReal ℓ 1 = pts ℓ.castSucc)
  /-- Left-inverse relation `T (φReal ℓ x) = x` on `(-1, 1)`. -/
  T_comp_φReal : ∀ ℓ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1, T (φReal ℓ x) = x
  /-- Right-inverse relation `φReal ℓ (T y) = y` on each open branch subinterval. -/
  φReal_comp_T : ∀ ℓ, ∀ y ∈ Set.Ioo (pts ℓ.castSucc) (pts ℓ.succ), φReal ℓ (T y) = y
  /-- Endpoint value of `T` at `-1` matches the first branch limit. -/
  T_at_zero : T (pts 0) = if σ ⟨0, hd⟩ = 1 then -1 else 1
  /-- Endpoint value of `T` at `1` matches the last branch limit. -/
  T_at_last : T (pts (Fin.last d)) = if σ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 1 then 1 else -1
  /-- At each interior partition point, `T` agrees with the left or right branch limit. -/
  T_at_interior : ∀ j : Fin (d + 1), (hj0 : 0 < j.val) → (hjd : j.val < d) →
    T (pts j) = (if σ ⟨j.val - 1, by omega⟩ = 1 then 1 else -1) ∨
    T (pts j) = (if σ ⟨j.val, hjd⟩ = 1 then -1 else 1)

namespace AnalyticFullBranchMap

variable (M : AnalyticFullBranchMap)

theorem hr_pos : 0 < M.r := by linarith [M.hr_gt_one]

theorem hR_pos : 0 < M.R := by linarith [M.hr_gt_one, M.hrR]

theorem hR_gt_one : 1 < M.R := M.hr_gt_one.trans M.hrR

theorem ofReal_mem_ball_R {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) M.R := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_le.mpr hx, M.hR_gt_one]

theorem σ_mul_σ (ℓ : Fin M.d) : M.σ ℓ * M.σ ℓ = 1 := by
  rcases M.σ_sq ℓ with h | h <;> simp [h]

theorem norm_σ (ℓ : Fin M.d) : ‖(M.σ ℓ : ℂ)‖ = 1 := by
  rcases M.σ_sq ℓ with h | h <;> simp [h]

theorem abs_σ (ℓ : Fin M.d) : |M.σ ℓ| = 1 := by
  rcases M.σ_sq ℓ with h | h <;> simp [h]

/-- Each holomorphic branch derivative is again holomorphic on `Metric.ball 0 M.R`. -/
theorem φ_deriv_diff (ℓ : Fin M.d) :
    DifferentiableOn ℂ (deriv (M.φ ℓ)) (Metric.ball 0 M.R) :=
  (M.φ_diff ℓ).deriv Metric.isOpen_ball

/-- Each real inverse branch is differentiable at every point of `[-1, 1]`. -/
theorem φReal_differentiableAt (ℓ : Fin M.d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    DifferentiableAt ℝ (M.φReal ℓ) x := by
  by_contra hnd
  have h0 : deriv (M.φReal ℓ) x = 0 := deriv_zero_of_not_differentiableAt hnd
  have hpos := M.φReal_deriv_sign ℓ x hx
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Each real inverse branch has derivative `deriv (M.φReal ℓ) x` at every `x ∈ [-1, 1]`. -/
theorem φReal_hasDerivAt (ℓ : Fin M.d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (M.φReal ℓ) (deriv (M.φReal ℓ) x) x :=
  (M.φReal_differentiableAt ℓ hx).hasDerivAt

/-- Each real inverse branch is continuous on `[-1, 1]`. -/
theorem φReal_continuousOn (ℓ : Fin M.d) : ContinuousOn (M.φReal ℓ) (Set.Icc (-1) 1) :=
  fun _ hx ↦ (M.φReal_differentiableAt ℓ hx).continuousAt.continuousWithinAt

/-- On `[-1, 1]`, the real derivative of `φReal ℓ` embeds into `ℂ` as the complex derivative
`deriv (φ ℓ) (x : ℂ)`. -/
theorem ofReal_deriv_φReal_eq (ℓ : Fin M.d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((deriv (M.φReal ℓ) x : ℝ) : ℂ) = deriv (M.φ ℓ) (x : ℂ) := by
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ (M.φReal ℓ t : ℂ))
      ((deriv (M.φReal ℓ) x : ℝ) : ℂ) (Set.Icc (-1 : ℝ) 1) x :=
    (M.φReal_hasDerivAt ℓ hx).ofReal_comp.hasDerivWithinAt
  have hdiffC : DifferentiableAt ℂ (M.φ ℓ) (x : ℂ) :=
    (M.φ_diff ℓ).differentiableAt (Metric.isOpen_ball.mem_nhds (M.ofReal_mem_ball_R hx))
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ M.φ ℓ (t : ℂ))
      (deriv (M.φ ℓ) (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x :=
    hdiffC.hasDerivAt.comp_ofReal.hasDerivWithinAt
  have h2' : HasDerivWithinAt (fun t : ℝ ↦ (M.φReal ℓ t : ℂ))
      (deriv (M.φ ℓ) (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x :=
    h2.congr (fun t ht ↦ M.φReal_eq ℓ t ht) (M.φReal_eq ℓ x hx)
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 1) x :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx
  rw [← h1.derivWithin hu, h2'.derivWithin hu]

/-- On `[-1, 1]`, `deriv (φReal ℓ) x = (deriv (φ ℓ) (x : ℂ)).re`. -/
theorem deriv_φReal_eq_re (ℓ : Fin M.d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    deriv (M.φReal ℓ) x = (deriv (M.φ ℓ) (x : ℂ)).re := by
  rw [← M.ofReal_deriv_φReal_eq ℓ hx, Complex.ofReal_re]

/-- Continuity of `deriv (φReal ℓ)` on `[-1, 1]`. -/
theorem continuousOn_deriv_φReal (ℓ : Fin M.d) :
    ContinuousOn (deriv (M.φReal ℓ)) (Set.Icc (-1) 1) := by
  have hc : ContinuousOn (fun x : ℝ ↦ (deriv (M.φ ℓ) (x : ℂ)).re) (Set.Icc (-1) 1) :=
    Complex.continuous_re.comp_continuousOn
      ((M.φ_deriv_diff ℓ).continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun _ hx ↦ M.ofReal_mem_ball_R hx)
  exact hc.congr fun _ hx ↦ M.deriv_φReal_eq_re ℓ hx

/-- On `[-1, 1]`, `|deriv (φReal ℓ) x| = σ ℓ * deriv (φReal ℓ) x`. -/
theorem abs_deriv_φReal_eq (ℓ : Fin M.d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |deriv (M.φReal ℓ) x| = M.σ ℓ * deriv (M.φReal ℓ) x := by
  have hpos := M.φReal_deriv_sign ℓ x hx
  rcases M.σ_sq ℓ with hσ | hσ
  · rw [hσ, one_mul] at hpos ⊢; exact abs_of_pos hpos
  · rw [hσ, neg_one_mul] at hpos ⊢; exact abs_of_neg (by linarith)

theorem deriv_φReal_ne_zero (ℓ : Fin M.d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    deriv (M.φReal ℓ) x ≠ 0 := by
  intro h0
  have hpos := M.φReal_deriv_sign ℓ x hx
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- An orientation-preserving real inverse branch is strictly increasing on `[-1, 1]`. -/
theorem φReal_strictMonoOn_of_pos (ℓ : Fin M.d) (hσ : M.σ ℓ = 1) :
    StrictMonoOn (M.φReal ℓ) (Set.Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (M.φReal_continuousOn ℓ) fun x hx ↦ ?_
  simpa [hσ] using M.φReal_deriv_sign ℓ x (interior_subset hx)

/-- An orientation-reversing real inverse branch is strictly decreasing on `[-1, 1]`. -/
theorem φReal_strictAntiOn_of_neg (ℓ : Fin M.d) (hσ : M.σ ℓ = -1) :
    StrictAntiOn (M.φReal ℓ) (Set.Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) (M.φReal_continuousOn ℓ) fun x hx ↦ ?_
  have hpos := M.φReal_deriv_sign ℓ x (interior_subset hx)
  rw [hσ] at hpos; linarith

/-- Each real inverse branch is injective on `[-1, 1]`. -/
theorem φReal_injOn (ℓ : Fin M.d) : Set.InjOn (M.φReal ℓ) (Set.Icc (-1) 1) := by
  rcases M.σ_sq ℓ with hσ | hσ
  · exact (M.φReal_strictMonoOn_of_pos ℓ hσ).injOn
  · exact (M.φReal_strictAntiOn_of_neg ℓ hσ).injOn

/-- The image of `[-1, 1]` under `φReal ℓ` is `[pts ℓ.castSucc, pts ℓ.succ]`. -/
theorem φReal_image_Icc (ℓ : Fin M.d) :
    M.φReal ℓ '' Set.Icc (-1) 1 = Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rcases M.σ_sq ℓ with hσ | hσ
    · obtain ⟨hL, hR⟩ := (M.φReal_endpoints ℓ).1 hσ
      have hm := (M.φReal_strictMonoOn_of_pos ℓ hσ).monotoneOn
      exact ⟨hL ▸ hm (by norm_num) hx hx.1, hR ▸ hm hx (by norm_num) hx.2⟩
    · obtain ⟨hL, hR⟩ := (M.φReal_endpoints ℓ).2 hσ
      have ha := (M.φReal_strictAntiOn_of_neg ℓ hσ).antitoneOn
      exact ⟨hR ▸ ha hx (by norm_num) hx.2, hL ▸ ha (by norm_num) hx hx.1⟩
  · rcases M.σ_sq ℓ with hσ | hσ
    · obtain ⟨hL, hR⟩ := (M.φReal_endpoints ℓ).1 hσ
      rw [← hL, ← hR]
      exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (M.φReal_continuousOn ℓ)
    · obtain ⟨hL, hR⟩ := (M.φReal_endpoints ℓ).2 hσ
      rw [← hL, ← hR]
      exact intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) (M.φReal_continuousOn ℓ)

/-- The image of `(-1, 1)` under `φReal ℓ` is `(pts ℓ.castSucc, pts ℓ.succ)`. -/
theorem φReal_image_Ioo (ℓ : Fin M.d) :
    M.φReal ℓ '' Set.Ioo (-1) 1 = Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rcases M.σ_sq ℓ with hσ | hσ
    · obtain ⟨hL, hR⟩ := (M.φReal_endpoints ℓ).1 hσ
      have hm := M.φReal_strictMonoOn_of_pos ℓ hσ
      exact ⟨hL ▸ hm (by norm_num) (Set.Ioo_subset_Icc_self hx) hx.1,
        hR ▸ hm (Set.Ioo_subset_Icc_self hx) (by norm_num) hx.2⟩
    · obtain ⟨hL, hR⟩ := (M.φReal_endpoints ℓ).2 hσ
      have ha := M.φReal_strictAntiOn_of_neg ℓ hσ
      exact ⟨hR ▸ ha (Set.Ioo_subset_Icc_self hx) (by norm_num) hx.2,
        hL ▸ ha (by norm_num) (Set.Ioo_subset_Icc_self hx) hx.1⟩
  · intro y hy
    have hy_icc : y ∈ M.φReal ℓ '' Set.Icc (-1) 1 := by
      rw [M.φReal_image_Icc ℓ]; exact Set.Ioo_subset_Icc_self hy
    obtain ⟨x, hx, rfl⟩ := hy_icc
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h1 ↦ ?_, lt_of_le_of_ne hx.2 fun h2 ↦ ?_⟩, rfl⟩
    · rcases M.σ_sq ℓ with hσ | hσ
      · rw [← h1, ((M.φReal_endpoints ℓ).1 hσ).1] at hy; exact lt_irrefl _ hy.1
      · rw [← h1, ((M.φReal_endpoints ℓ).2 hσ).1] at hy; exact lt_irrefl _ hy.2
    · rcases M.σ_sq ℓ with hσ | hσ
      · rw [h2, ((M.φReal_endpoints ℓ).1 hσ).2] at hy; exact lt_irrefl _ hy.2
      · rw [h2, ((M.φReal_endpoints ℓ).2 hσ).2] at hy; exact lt_irrefl _ hy.1

theorem φReal_mapsTo_Icc (ℓ : Fin M.d) :
    Set.MapsTo (M.φReal ℓ) (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
  intro x hx
  have hmem : M.φReal ℓ x ∈ Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ) := by
    rw [← M.φReal_image_Icc ℓ]; exact ⟨x, hx, rfl⟩
  have h0 : -1 ≤ M.pts ℓ.castSucc := M.pts_zero ▸ M.pts_strictMono.monotone (Fin.zero_le _)
  have h1 : M.pts ℓ.succ ≤ 1 := M.pts_last ▸ M.pts_strictMono.monotone (Fin.le_last _)
  exact ⟨h0.trans hmem.1, hmem.2.trans h1⟩

theorem φReal_mapsTo_Ioo (ℓ : Fin M.d) :
    Set.MapsTo (M.φReal ℓ) (Set.Ioo (-1) 1) (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) := by
  intro x hx; rw [← M.φReal_image_Ioo ℓ]; exact ⟨x, hx, rfl⟩

theorem T_mapsTo_Ioo (ℓ : Fin M.d) :
    Set.MapsTo M.T (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) (Set.Ioo (-1) 1) := by
  intro y hy
  rw [← M.φReal_image_Ioo ℓ] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [M.T_comp_φReal ℓ x hx]

/-- The homeomorphism `[-1, 1] ≃ₜ [pts ℓ.castSucc, pts ℓ.succ]` induced by the `ℓ`-th real inverse
branch. -/
def branchHomeo (ℓ : Fin M.d) :
    Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ) := by
  have hbij : Function.Bijective (fun x : Set.Icc (-1 : ℝ) 1 ↦
      (⟨M.φReal ℓ x.1, by rw [← M.φReal_image_Icc ℓ]; exact ⟨x.1, x.2, rfl⟩⟩ :
        Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ))) :=
    ⟨fun a b hab ↦ Subtype.ext (M.φReal_injOn ℓ a.2 b.2 (congrArg Subtype.val hab)),
     fun ⟨y, hy⟩ ↦ by
       rw [← M.φReal_image_Icc ℓ] at hy
       obtain ⟨x, hx, hxy⟩ := hy
       exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) ?_
  exact (M.φReal_continuousOn ℓ).domRestrict.subtype_mk _

/-- The `C¹` extension of `T` from `(pts ℓ.castSucc, pts ℓ.succ)` to the closed branch interval
`[pts ℓ.castSucc, pts ℓ.succ]`, extended by `0` outside. -/
def branchExt (ℓ : Fin M.d) (y : ℝ) : ℝ := by
  classical
  exact if hy : y ∈ Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ) then
    ((M.branchHomeo ℓ).symm ⟨y, hy⟩).1
  else 0

theorem branchExt_mem_Icc (ℓ : Fin M.d) {y : ℝ}
    (hy : y ∈ Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :
    M.branchExt ℓ y ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold branchExt; simp only [hy, ↓reduceDIte]
  exact ((M.branchHomeo ℓ).symm ⟨y, hy⟩).2

theorem φReal_branchExt (ℓ : Fin M.d) {y : ℝ}
    (hy : y ∈ Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :
    M.φReal ℓ (M.branchExt ℓ y) = y := by
  unfold branchExt; simp only [hy, ↓reduceDIte]
  exact congrArg Subtype.val ((M.branchHomeo ℓ).apply_symm_apply ⟨y, hy⟩)

theorem branchExt_continuousOn (ℓ : Fin M.d) :
    ContinuousOn (M.branchExt ℓ) (Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)).domRestrict (M.branchExt ℓ) =
      fun y ↦ ((M.branchHomeo ℓ).symm y).1 := by
    funext y
    change M.branchExt ℓ y.1 = _
    unfold branchExt; simp only [y.2, ↓reduceDIte]
  rw [hfun]
  exact continuous_subtype_val.comp (M.branchHomeo ℓ).symm.continuous

theorem T_eq_branchExt_on_Ioo (ℓ : Fin M.d) {y : ℝ}
    (hy : y ∈ Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :
    M.T y = M.branchExt ℓ y := by
  have hy_icc : y ∈ Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ) := Set.Ioo_subset_Icc_self hy
  refine M.φReal_injOn ℓ (Set.Ioo_subset_Icc_self (M.T_mapsTo_Ioo ℓ hy))
    (M.branchExt_mem_Icc ℓ hy_icc) ?_
  rw [M.φReal_comp_T ℓ y hy, M.φReal_branchExt ℓ hy_icc]

/-- On each open branch subinterval `(pts ℓ.castSucc, pts ℓ.succ)`, `T` is continuous. -/
theorem T_continuousOn_Ioo (ℓ : Fin M.d) :
    ContinuousOn M.T (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :=
  ((M.branchExt_continuousOn ℓ).mono Set.Ioo_subset_Icc_self).congr
    fun _ hy ↦ M.T_eq_branchExt_on_Ioo ℓ hy

/-- On each open branch subinterval `(pts ℓ.castSucc, pts ℓ.succ)`, `T` has derivative
`(deriv (φReal ℓ) (T y))⁻¹`. -/
theorem T_hasDerivAt_on_Ioo (ℓ : Fin M.d) {y : ℝ}
    (hy : y ∈ Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :
    HasDerivAt M.T ((deriv (M.φReal ℓ) (M.T y))⁻¹) y := by
  have hcont : ContinuousAt M.T y :=
    (M.T_continuousOn_Ioo ℓ).continuousAt (isOpen_Ioo.mem_nhds hy)
  have hTy : M.T y ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self (M.T_mapsTo_Ioo ℓ hy)
  have hf : HasDerivAt (M.φReal ℓ) (deriv (M.φReal ℓ) (M.T y)) (M.T y) :=
    M.φReal_hasDerivAt ℓ hTy
  have hne : deriv (M.φReal ℓ) (M.T y) ≠ 0 := M.deriv_φReal_ne_zero ℓ hTy
  have hinv : ∀ᶠ z in 𝓝 y, M.φReal ℓ (M.T z) = z :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦ M.φReal_comp_T ℓ z hz
  exact hf.of_local_left_inverse hcont hne hinv

/-- Formula for `deriv M.T y` on each open branch subinterval. -/
theorem deriv_T_eq_on_Ioo (ℓ : Fin M.d) {y : ℝ}
    (hy : y ∈ Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :
    deriv M.T y = (deriv (M.φReal ℓ) (M.T y))⁻¹ :=
  (M.T_hasDerivAt_on_Ioo ℓ hy).deriv

/-- On each closed branch subinterval `[pts ℓ.castSucc, pts ℓ.succ]`, `branchExt ℓ` is `C¹` with
continuous derivative `(deriv (φReal ℓ) (branchExt ℓ y))⁻¹`. -/
theorem branchExt_hasDerivWithinAt (ℓ : Fin M.d) {y : ℝ}
    (hy : y ∈ Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :
    HasDerivWithinAt (M.branchExt ℓ) ((deriv (M.φReal ℓ) (M.branchExt ℓ y))⁻¹)
      (Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)) y := by
  have hx : M.branchExt ℓ y ∈ Set.Icc (-1 : ℝ) 1 := M.branchExt_mem_Icc ℓ hy
  have hf : HasDerivAt (M.φReal ℓ) (deriv (M.φReal ℓ) (M.branchExt ℓ y)) (M.branchExt ℓ y) :=
    M.φReal_hasDerivAt ℓ hx
  have hne : deriv (M.φReal ℓ) (M.branchExt ℓ y) ≠ 0 := M.deriv_φReal_ne_zero ℓ hx
  have hcont : Tendsto (M.branchExt ℓ)
      (𝓝[Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)] y) (𝓝[Set.univ] (M.branchExt ℓ y)) := by
    rw [nhdsWithin_univ]
    exact M.branchExt_continuousOn ℓ y hy
  have hinv : ∀ᶠ z in 𝓝[Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)] y,
      M.φReal ℓ (M.branchExt ℓ z) = z :=
    eventually_of_mem self_mem_nhdsWithin fun z hz ↦ M.φReal_branchExt ℓ hz
  have hfd : HasFDerivWithinAt (M.branchExt ℓ)
      ((ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv (M.φReal ℓ) (M.branchExt ℓ y)) hne)).symm : ℝ →L[ℝ] ℝ)
      (Set.Icc (M.pts ℓ.castSucc) (M.pts ℓ.succ)) y :=
    HasFDerivWithinAt.of_local_left_inverse hcont (hf.hasFDerivAt_equiv hne).hasFDerivWithinAt
      hy hinv
  simpa using hfd.hasDerivWithinAt

/-- Every point of `[-1, 1]` that is not a partition point lies in a unique open branch
subinterval `(pts ℓ.castSucc, pts ℓ.succ)`. -/
theorem exists_branch_of_mem_Icc_of_ne_pts {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hne : ∀ j : Fin (M.d + 1), y ≠ M.pts j) :
    ∃ ℓ : Fin M.d, y ∈ Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ) := by
  have h0 : M.pts 0 < y := lt_of_le_of_ne (M.pts_zero.symm ▸ hy.1) (hne 0).symm
  have hlast : y < M.pts (Fin.last M.d) :=
    lt_of_le_of_ne (M.pts_last.symm ▸ hy.2) (hne (Fin.last M.d))
  let S : Finset (Fin (M.d + 1)) := Finset.univ.filter fun j ↦ M.pts j < y
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩⟩
  let j₀ : Fin (M.d + 1) := S.max' hSne
  have hj₀_lt : M.pts j₀ < y := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hj₀_ne_last : j₀ ≠ Fin.last M.d := fun heq ↦ by rw [heq] at hj₀_lt; linarith
  have hj₀_val : j₀.val < M.d :=
    lt_of_le_of_ne (Nat.le_of_lt_succ j₀.2) fun heq ↦ hj₀_ne_last (Fin.ext heq)
  refine ⟨⟨j₀.val, hj₀_val⟩, hj₀_lt, ?_⟩
  have hnot : (⟨j₀.val, hj₀_val⟩ : Fin M.d).succ ∉ S := fun hmem ↦
    not_lt_of_ge (Finset.le_max' S _ hmem) (show j₀ < (⟨j₀.val, hj₀_val⟩ : Fin M.d).succ by
      change j₀.val < j₀.val + 1; omega)
  rw [Finset.mem_filter] at hnot
  push Not at hnot
  exact lt_of_le_of_ne (hnot (Finset.mem_univ _)) (hne _)

/-- Uniform supremum `‖T'‖ = sup_{y ∈ [-1, 1] \ S} |T'(y)|` of the derivative of `T` away from
the partition points. -/
def branchDerivSup : ℝ :=
  ⨆ y : {y : ℝ // y ∈ Set.Icc (-1 : ℝ) 1 ∧ ∀ j : Fin (M.d + 1), y ≠ M.pts j}, ‖deriv M.T y.1‖

private theorem exists_upper_bound_inv_deriv_φReal :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ℓ : Fin M.d, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖(deriv (M.φReal ℓ) x)⁻¹‖ ≤ B := by
  have hbranch (ℓ : Fin M.d) :
      ∃ B : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖(deriv (M.φReal ℓ) x)⁻¹‖ ≤ B := by
    have hcont : ContinuousOn (fun x ↦ ‖(deriv (M.φReal ℓ) x)⁻¹‖) (Set.Icc (-1) 1) :=
      ((M.continuousOn_deriv_φReal ℓ).inv₀ fun _ hx ↦ M.deriv_φReal_ne_zero ℓ hx).norm
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
    exact ⟨‖(deriv (M.φReal ℓ) x₀)⁻¹‖, fun _ hx ↦ hx₀ hx⟩
  choose B hB using hbranch
  refine ⟨Finset.univ.sup' ⟨⟨0, M.hd⟩, Finset.mem_univ _⟩ (fun ℓ ↦ max (B ℓ) 0),
    le_trans (le_max_right _ _) (Finset.le_sup' (fun ℓ ↦ max (B ℓ) 0) (Finset.mem_univ ⟨0, M.hd⟩)),
    fun ℓ x hx ↦ (hB ℓ x hx).trans ((le_max_left _ _).trans
      (Finset.le_sup' (fun ℓ ↦ max (B ℓ) 0) (Finset.mem_univ ℓ)))⟩

theorem bddAbove_branchDeriv :
    BddAbove (Set.range fun y :
        {y : ℝ // y ∈ Set.Icc (-1 : ℝ) 1 ∧ ∀ j : Fin (M.d + 1), y ≠ M.pts j} ↦
      ‖deriv M.T y.1‖) := by
  obtain ⟨B, _, hB⟩ := M.exists_upper_bound_inv_deriv_φReal
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨y, hy, hne⟩, rfl⟩
  dsimp only
  obtain ⟨ℓ, hℓ⟩ := M.exists_branch_of_mem_Icc_of_ne_pts hy hne
  rw [M.deriv_T_eq_on_Ioo ℓ hℓ]
  exact hB ℓ (M.T y) (Set.Ioo_subset_Icc_self (M.T_mapsTo_Ioo ℓ hℓ))

/-- On each open branch subinterval, `‖deriv M.T y‖ ≤ M.branchDerivSup`. -/
theorem norm_deriv_T_le_branchDerivSup (ℓ : Fin M.d) {y : ℝ}
    (hy : y ∈ Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :
    ‖deriv M.T y‖ ≤ M.branchDerivSup := by
  have hy_icc : y ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 : -1 ≤ M.pts ℓ.castSucc := M.pts_zero ▸ M.pts_strictMono.monotone (Fin.zero_le _)
    have h1 : M.pts ℓ.succ ≤ 1 := M.pts_last ▸ M.pts_strictMono.monotone (Fin.le_last _)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hne : ∀ j : Fin (M.d + 1), y ≠ M.pts j := by
    intro j heq; subst heq
    by_cases hle : j ≤ ℓ.castSucc
    · exact not_lt_of_ge (M.pts_strictMono.monotone hle) hy.1
    · have hge : ℓ.succ ≤ j := by
        change ℓ.val + 1 ≤ j.val; have : ℓ.val < j.val := not_le.mp hle; omega
      exact not_lt_of_ge (M.pts_strictMono.monotone hge) hy.2
  exact le_ciSup M.bddAbove_branchDeriv ⟨y, hy_icc, hne⟩

/-- Any full branch map on `[-1, 1]` satisfies `1 ≤ M.branchDerivSup`. -/
theorem one_le_branchDerivSup : 1 ≤ M.branchDerivSup := by
  let ℓ₀ : Fin M.d := ⟨0, M.hd⟩
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (M.φReal ℓ₀) (by norm_num : (-1 : ℝ) < 1)
    (M.φReal_continuousOn ℓ₀)
    (fun _ hx ↦ (M.φReal_differentiableAt ℓ₀ (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt)
  have hdiff_le : |M.φReal ℓ₀ 1 - M.φReal ℓ₀ (-1)| ≤ 2 := by
    have h1 := M.φReal_mapsTo_Icc ℓ₀ (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    have h0 := M.φReal_mapsTo_Icc ℓ₀ (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]
  have habs_le_one : |deriv (M.φReal ℓ₀) c| ≤ 1 := by
    rw [hderiv, abs_div, show |(1 : ℝ) - (-1)| = 2 by norm_num]; linarith
  have hpos : 0 < |deriv (M.φReal ℓ₀) c| :=
    abs_pos.mpr (M.deriv_φReal_ne_zero ℓ₀ (Set.Ioo_subset_Icc_self hc))
  have hinv_ge : 1 ≤ |deriv (M.φReal ℓ₀) c|⁻¹ := (one_le_inv₀ hpos).mpr habs_le_one
  set y : ℝ := M.φReal ℓ₀ c
  have hy : y ∈ Set.Ioo (M.pts ℓ₀.castSucc) (M.pts ℓ₀.succ) := M.φReal_mapsTo_Ioo ℓ₀ hc
  have hnorm : ‖deriv M.T y‖ = |deriv (M.φReal ℓ₀) c|⁻¹ := by
    rw [M.deriv_T_eq_on_Ioo ℓ₀ hy, M.T_comp_φReal ℓ₀ c hc, Real.norm_eq_abs, abs_inv]
  exact hinv_ge.trans (hnorm ▸ M.norm_deriv_T_le_branchDerivSup ℓ₀ hy)

/-! ### Derivative sum supremum `derivSumSup` -/

/-- The supremum `sup_{z ∈ D_R} ∑ ℓ, ‖(φ ℓ)' z‖` controlling the operator norm of the transfer
operator `H^∞(D_r) → H^∞(D_R)`. -/
def derivSumSup : ℝ :=
  ⨆ z : Metric.ball (0 : ℂ) M.R, ∑ ℓ : Fin M.d, ‖deriv (M.φ ℓ) z.1‖

theorem bddAbove_derivSum :
    BddAbove (Set.range fun z : Metric.ball (0 : ℂ) M.R ↦ ∑ ℓ : Fin M.d, ‖deriv (M.φ ℓ) z.1‖) := by
  choose B hB using M.φ_deriv_bdd
  refine ⟨∑ ℓ : Fin M.d, B ℓ, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact Finset.sum_le_sum fun ℓ _ ↦ hB ℓ z.1 z.2

theorem derivSumSup_nonneg : 0 ≤ M.derivSumSup := by
  have hle : ∑ ℓ : Fin M.d, ‖deriv (M.φ ℓ) 0‖ ≤ M.derivSumSup :=
    le_ciSup M.bddAbove_derivSum ⟨0, Metric.mem_ball_self M.hR_pos⟩
  exact le_trans (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hle

theorem sum_norm_deriv_le_derivSumSup {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) M.R) :
    ∑ ℓ : Fin M.d, ‖deriv (M.φ ℓ) z‖ ≤ M.derivSumSup :=
  le_ciSup M.bddAbove_derivSum ⟨z, hz⟩

end AnalyticFullBranchMap

/-! ### Lemma 2.3: Bounded transfer operator `H^∞(D_r) → H^∞(D_R)` -/

private theorem transferOpHInfty_bound (M : AnalyticFullBranchMap) (f : HInftyDisk M.r)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) M.R) :
    ‖∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) z * hInftyExtend f (M.φ ℓ z)‖ ≤
      M.derivSumSup * ‖f‖ :=
  calc
    ‖∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) z * hInftyExtend f (M.φ ℓ z)‖
      ≤ ∑ ℓ : Fin M.d, ‖(M.σ ℓ : ℂ) * deriv (M.φ ℓ) z * hInftyExtend f (M.φ ℓ z)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ℓ : Fin M.d, ‖deriv (M.φ ℓ) z‖ * ‖f‖ := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        rw [norm_mul, norm_mul, M.norm_σ ℓ, one_mul]
        exact mul_le_mul_of_nonneg_left (norm_hInftyExtend_le f _) (norm_nonneg _)
    _ = (∑ ℓ : Fin M.d, ‖deriv (M.φ ℓ) z‖) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ M.derivSumSup * ‖f‖ :=
        mul_le_mul_of_nonneg_right (M.sum_norm_deriv_le_derivSumSup hz) (norm_nonneg f)

/-- The transfer (Perron-Frobenius) operator `L̃ : H^∞(D_r) → H^∞(D_R)` defined by
`(L̃ f)(z) = ∑ ℓ, σ_ℓ * φ_ℓ'(z) * f(φ_ℓ(z))`. -/
def transferOpHInfty (M : AnalyticFullBranchMap) :
    HInftyDisk M.r →L[ℂ] HInftyDisk M.R :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        hInftyOf M.R
          (fun z ↦ ∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) z * hInftyExtend f (M.φ ℓ z))
          (DifferentiableOn.fun_sum fun ℓ _ ↦
            ((M.φ_deriv_diff ℓ).const_mul (M.σ ℓ : ℂ)).mul
              ((hInftyExtend_differentiableOn f).comp (M.φ_diff ℓ) (M.φ_mapsTo_ball ℓ)))
          (M.derivSumSup * ‖f‖)
          fun _ hz ↦ transferOpHInfty_bound M f hz
      map_add' := fun f g ↦ hInftyDisk_ext fun z hz ↦ by
        rw [hInftyExtend_add, hInftyExtend_of _ _ _ _ hz, hInftyExtend_of _ _ _ _ hz,
          hInftyExtend_of _ _ _ _ hz, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hInftyExtend_add, mul_add]
      map_smul' := fun c f ↦ hInftyDisk_ext fun z hz ↦ by
        rw [RingHom.id_apply, hInftyExtend_smul, hInftyExtend_of _ _ _ _ hz,
          hInftyExtend_of _ _ _ _ hz, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hInftyExtend_smul]; ring }
    M.derivSumSup
    fun f ↦ norm_hInftyDisk_le _ (mul_nonneg M.derivSumSup_nonneg (norm_nonneg f)) fun z hz ↦ by
      change ‖hInftyExtend (hInftyOf M.R _ _ _ _) z‖ ≤ _
      rw [hInftyExtend_of _ _ _ _ hz]
      exact transferOpHInfty_bound M f hz

/-- Pointwise formula for `transferOpHInfty M f` on `Metric.ball (0 : ℂ) M.R`. -/
@[simp]
theorem transferOpHInfty_apply (M : AnalyticFullBranchMap) (f : HInftyDisk M.r) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) M.R) :
    hInftyExtend (transferOpHInfty M f) z =
      ∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) z * hInftyExtend f (M.φ ℓ z) :=
  hInftyExtend_of _ _ _ _ hz

/-- Operator norm bound for `transferOpHInfty M`: `‖L̃‖ ≤ sup_{z ∈ D_R} ∑ ℓ, ‖φ_ℓ'(z)‖`. -/
theorem norm_transferOpHInfty_le (M : AnalyticFullBranchMap) :
    ‖transferOpHInfty M‖ ≤ M.derivSumSup :=
  LinearMap.mkContinuous_norm_le _ M.derivSumSup_nonneg _

/-! ### Proposition 2.4: Compact transfer operator on `H^2(D_ρ)` and finite-rank approximations -/

/-- The transfer operator `L : H^2(D_ρ) → H^2(D_ρ)` for `r < ρ < R`, factored as
`L = J₂ ∘ L̃ ∘ J₁`. -/
def transferOpH2 (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R) :
    HardyDisk ρ →L[ℂ] HardyDisk ρ :=
  (embHInftyToH2 (M.hr_pos.trans hρr) hρR).comp
    ((transferOpHInfty M).comp (embH2ToHInfty M.hr_pos hρr))

/-- Pointwise formula for `transferOpH2 M hρr hρR f` on `Metric.ball (0 : ℂ) ρ`. -/
theorem transferOpH2_apply (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R)
    (f : HardyDisk ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
    (transferOpH2 M hρr hρR f) z =
      ∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) z * f (M.φ ℓ z) := by
  have hzR : z ∈ Metric.ball (0 : ℂ) M.R := Metric.ball_subset_ball hρR.le hz
  rw [transferOpH2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    embHInftyToH2_apply (M.hr_pos.trans hρr) hρR _ hz, transferOpHInfty_apply M _ hzR]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [hInftyExtend_embH2ToHInfty M.hr_pos hρr f (M.φ_mapsTo_ball ℓ hzR)]

/-- The transfer operator `L : H^2(D_ρ) → H^2(D_ρ)` is compact. -/
theorem isCompactOperator_transferOpH2 (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) :
    IsCompactOperator (transferOpH2 M hρr hρR) :=
  ((isCompactOperator_embH2ToHInfty M.hr_pos hρr).clm_comp (transferOpHInfty M)).clm_comp
    (embHInftyToH2 (M.hr_pos.trans hρr) hρR)

/-- Left Taylor approximation bound: `‖L - P_N ∘ L‖ ≤ C * (ρ / R) ^ N`. -/
theorem norm_transferOpH2_sub_proj_comp_le (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (N : ℕ) :
    ‖transferOpH2 M hρr hρR - (taylorProj ρ N).comp (transferOpH2 M hρr hρR)‖ ≤
      (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (ρ / M.R) ^ N := by
  have hρ : 0 < ρ := M.hr_pos.trans hρr
  have hR : 0 < M.R := M.hR_pos
  have hfact : transferOpH2 M hρr hρR - (taylorProj ρ N).comp (transferOpH2 M hρr hρR) =
      (embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N).comp
        ((transferOpHInfty M).comp (embH2ToHInfty M.hr_pos hρr)) := by
    rw [transferOpH2, taylorProjHInftyToH2_eq, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_assoc]
  rw [hfact]
  calc
    ‖(embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N).comp
        ((transferOpHInfty M).comp (embH2ToHInfty M.hr_pos hρr))‖
      ≤ ‖embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N‖ *
          ‖(transferOpHInfty M).comp (embH2ToHInfty M.hr_pos hρr)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖embHInftyToH2 hρ hρR - taylorProjHInftyToH2 hρ hρR N‖ *
          (‖transferOpHInfty M‖ * ‖embH2ToHInfty M.hr_pos hρr‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (ρ / M.R) ^ N * (M.derivSumSup * (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2))) :=
        mul_le_mul (norm_embHInftyToH2_sub_taylorProj_le hρ hρR N)
          (mul_le_mul (norm_transferOpHInfty_le M) (norm_embH2ToHInfty_le M.hr_pos hρr)
            (norm_nonneg _) M.derivSumSup_nonneg)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (ρ / M.R) ^ N := by ring

/-- Right Taylor approximation bound: `‖L - L ∘ P_N‖ ≤ C * (r / ρ) ^ N`. -/
theorem norm_transferOpH2_sub_comp_proj_le (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (N : ℕ) :
    ‖transferOpH2 M hρr hρR - (transferOpH2 M hρr hρR).comp (taylorProj ρ N)‖ ≤
      (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (M.r / ρ) ^ N := by
  have hρ : 0 < ρ := M.hr_pos.trans hρr
  have hfact : transferOpH2 M hρr hρR - (transferOpH2 M hρr hρR).comp (taylorProj ρ N) =
      (embHInftyToH2 hρ hρR).comp
        ((transferOpHInfty M).comp
          (embH2ToHInfty M.hr_pos hρr - taylorProjH2ToHInfty M.hr_pos hρr N)) := by
    rw [transferOpH2, taylorProjH2ToHInfty_eq, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc]
  rw [hfact]
  calc
    ‖(embHInftyToH2 hρ hρR).comp
        ((transferOpHInfty M).comp
          (embH2ToHInfty M.hr_pos hρr - taylorProjH2ToHInfty M.hr_pos hρr N))‖
      ≤ ‖embHInftyToH2 hρ hρR‖ *
          ‖(transferOpHInfty M).comp
            (embH2ToHInfty M.hr_pos hρr - taylorProjH2ToHInfty M.hr_pos hρr N)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖embHInftyToH2 hρ hρR‖ *
          (‖transferOpHInfty M‖ *
            ‖embH2ToHInfty M.hr_pos hρr - taylorProjH2ToHInfty M.hr_pos hρr N‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (M.derivSumSup * ((ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * (M.r / ρ) ^ N)) :=
        mul_le_mul (norm_embHInftyToH2_le hρ hρR)
          (mul_le_mul (norm_transferOpHInfty_le M)
            (norm_embH2ToHInfty_sub_taylorProj_le M.hr_pos hρr N)
            (norm_nonneg _) M.derivSumSup_nonneg)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (M.r / ρ) ^ N := by ring

/-- Two-sided Galerkin Taylor approximation bound:
`‖L - P_N ∘ L ∘ P_N‖ ≤ C * ((ρ / R) ^ N + (r / ρ) ^ N)`. -/
theorem norm_transferOpH2_sub_proj_comp_proj_le (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (N : ℕ) :
    ‖transferOpH2 M hρr hρR -
        ((taylorProj ρ N).comp (transferOpH2 M hρr hρR)).comp (taylorProj ρ N)‖ ≤
      (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup *
        ((ρ / M.R) ^ N + (M.r / ρ) ^ N) := by
  let L := transferOpH2 M hρr hρR
  let P := taylorProj ρ N
  have hsplit : L - (P.comp L).comp P = (L - P.comp L) + P.comp (L - L.comp P) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc, sub_add_sub_cancel]
  change ‖L - (P.comp L).comp P‖ ≤ _
  rw [hsplit]
  have h1 : ‖L - P.comp L‖ ≤ (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (ρ / M.R) ^ N :=
    norm_transferOpH2_sub_proj_comp_le M hρr hρR N
  have h2 : ‖L - L.comp P‖ ≤ (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (M.r / ρ) ^ N :=
    norm_transferOpH2_sub_comp_proj_le M hρr hρR N
  have h3 : ‖P.comp (L - L.comp P)‖ ≤ ‖L - L.comp P‖ :=
    (ContinuousLinearMap.opNorm_comp_le P (L - L.comp P)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_taylorProj_le ρ N))
  calc
    ‖(L - P.comp L) + P.comp (L - L.comp P)‖
      ≤ ‖L - P.comp L‖ + ‖P.comp (L - L.comp P)‖ := norm_add_le _ _
    _ ≤ ‖L - P.comp L‖ + ‖L - L.comp P‖ := add_le_add_right h3 _
    _ ≤ (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (ρ / M.R) ^ N +
        (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup * (M.r / ρ) ^ N := add_le_add h1 h2
    _ = (ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup *
          ((ρ / M.R) ^ N + (M.r / ρ) ^ N) := by
        ring

theorem r_lt_sqrt_R_mul_r (M : AnalyticFullBranchMap) : M.r < Real.sqrt (M.R * M.r) := by
  have h2 := Real.sqrt_lt_sqrt (sq_nonneg M.r)
    (by nlinarith [M.hr_pos, M.hrR] : M.r ^ 2 < M.R * M.r)
  rwa [Real.sqrt_sq M.hr_pos.le] at h2

theorem sqrt_R_mul_r_lt_R (M : AnalyticFullBranchMap) : Real.sqrt (M.R * M.r) < M.R := by
  have h2 := Real.sqrt_lt_sqrt (mul_nonneg M.hR_pos.le M.hr_pos.le)
    (by nlinarith [M.hR_pos, M.hrR] : M.R * M.r < M.R ^ 2)
  rwa [Real.sqrt_sq M.hR_pos.le] at h2

/-- Optimized two-sided Galerkin approximation bound at the geometric mean radius `ρ = √(R * r)`:
`‖L - P_N ∘ L ∘ P_N‖ ≤ 2 * C * (r / R) ^ (N / 2)`. -/
theorem norm_transferOpH2_sub_proj_comp_proj_opt_le (M : AnalyticFullBranchMap) (N : ℕ) :
    let ρ := Real.sqrt (M.R * M.r)
    ‖transferOpH2 M (r_lt_sqrt_R_mul_r M) (sqrt_R_mul_r_lt_R M) -
        ((taylorProj ρ N).comp
          (transferOpH2 M (r_lt_sqrt_R_mul_r M) (sqrt_R_mul_r_lt_R M))).comp
          (taylorProj ρ N)‖ ≤
      2 * ((ρ / Real.sqrt (ρ ^ 2 - M.r ^ 2)) * M.derivSumSup) *
        (M.r / M.R) ^ ((N : ℝ) / 2) := by
  dsimp only
  set ρ : ℝ := Real.sqrt (M.R * M.r)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (mul_pos M.hR_pos M.hr_pos)
  have hρ_sq : ρ ^ 2 = M.R * M.r := Real.sq_sqrt (mul_nonneg M.hR_pos.le M.hr_pos.le)
  have hratio1 : ρ / M.R = Real.sqrt (M.r / M.R) := by
    have hsq : (ρ / M.R) ^ 2 = M.r / M.R := by rw [div_pow, hρ_sq]; field_simp [M.hR_pos.ne']
    rw [← hsq, Real.sqrt_sq (div_nonneg hρ_pos.le M.hR_pos.le)]
  have hratio2 : M.r / ρ = Real.sqrt (M.r / M.R) := by
    have hsq : (M.r / ρ) ^ 2 = M.r / M.R := by
      rw [div_pow, hρ_sq]; field_simp [M.hr_pos.ne', M.hR_pos.ne']
    rw [← hsq, Real.sqrt_sq (div_nonneg M.hr_pos.le hρ_pos.le)]
  have hpow : Real.sqrt (M.r / M.R) ^ N = (M.r / M.R) ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg M.hr_pos.le M.hR_pos.le)]
    congr 1; ring
  have hbase := norm_transferOpH2_sub_proj_comp_proj_le M
    (r_lt_sqrt_R_mul_r M) (sqrt_R_mul_r_lt_R M) N
  rw [hratio1, hratio2, hpow] at hbase
  linarith

/-! ### Duality identity `\eqref{eq:2.1.3a}` and `L^2` pullback under `T` -/

private theorem pairwiseDisjoint_branch_Ioo (M : AnalyticFullBranchMap) :
    ((Finset.univ : Finset (Fin M.d)) : Set (Fin M.d)).PairwiseDisjoint
      (fun ℓ ↦ Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro y hyi hyj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; exact Nat.succ_le_of_lt hlt
    exact not_lt_of_ge (M.pts_strictMono.monotone hle) (hyj.1.trans hyi.2)
  · have hle : j.succ ≤ i.castSucc := by change j.val + 1 ≤ i.val; exact Nat.succ_le_of_lt hgt
    exact not_lt_of_ge (M.pts_strictMono.monotone hle) (hyi.1.trans hyj.2)

private theorem iUnion_branch_Ioo_ae_eq_Ioo (M : AnalyticFullBranchMap) :
    (⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)), Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ) : Set ℝ)
      =ᵐ[volume] Set.Ioo (-1 : ℝ) 1 := by
  have hsub : (⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)),
      Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    rintro y hy
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hy
    obtain ⟨ℓ, hℓ⟩ := hy
    have h0 : -1 ≤ M.pts ℓ.castSucc := M.pts_zero ▸ M.pts_strictMono.monotone (Fin.zero_le _)
    have h1 : M.pts ℓ.succ ≤ 1 := M.pts_last ▸ M.pts_strictMono.monotone (Fin.le_last _)
    exact ⟨h0.trans_lt hℓ.1, hℓ.2.trans_le h1⟩
  have hdiff : Set.Ioo (-1 : ℝ) 1 \
      (⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)), Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) ⊆
      Set.range M.pts := by
    rintro y ⟨hy, hnot⟩
    by_contra hnr
    have hne : ∀ j : Fin (M.d + 1), y ≠ M.pts j := fun j heq ↦ hnr ⟨j, heq.symm⟩
    obtain ⟨ℓ, hℓ⟩ := M.exists_branch_of_mem_Icc_of_ne_pts (Set.Ioo_subset_Icc_self hy) hne
    exact hnot (Set.mem_biUnion (Finset.mem_univ ℓ) hℓ)
  have hnull : volume (Set.Ioo (-1 : ℝ) 1 \
      (⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)), Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ))) = 0 :=
    measure_mono_null hdiff ((Set.finite_range M.pts).countable.measure_zero volume)
  have hnull1 : volume ((⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)),
      Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) \ Set.Ioo (-1 : ℝ) 1) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  exact MeasureTheory.ae_eq_set.mpr ⟨hnull1, hnull⟩

/-- General Perron-Frobenius duality identity on `[-1, 1]` for an analytic full branch map. -/
theorem integral_comp_mul_eq_integral_mul_transferOp (M : AnalyticFullBranchMap)
    (g f : ℝ → ℂ)
    (hgi : ∀ ℓ : Fin M.d, IntegrableOn (fun x : ℝ ↦
      g x * ((M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x))) (Set.Ioo (-1) 1)) :
    ∫ x in (-1 : ℝ)..1, g (M.T x) * f x =
      ∫ x in (-1 : ℝ)..1, g x *
        (∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x)) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hbranch (ℓ : Fin M.d) :
      IntegrableOn (fun y : ℝ ↦ g (M.T y) * f y) (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) ∧
      ∫ y in Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ), g (M.T y) * f y =
        ∫ x in Set.Ioo (-1 : ℝ) 1,
          g x * ((M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x)) := by
    have himg := M.φReal_image_Ioo ℓ
    have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivWithinAt (M.φReal ℓ) (deriv (M.φReal ℓ) x) (Set.Ioo (-1 : ℝ) 1) x :=
      fun x hx ↦ (M.φReal_hasDerivAt ℓ (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
    have hinj : Set.InjOn (M.φReal ℓ) (Set.Ioo (-1) 1) :=
      (M.φReal_injOn ℓ).mono Set.Ioo_subset_Icc_self
    have heqOn : Set.EqOn
        (fun x : ℝ ↦ |deriv (M.φReal ℓ) x| • (g (M.T (M.φReal ℓ x)) * f (M.φReal ℓ x)))
        (fun x : ℝ ↦ g x * ((M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x)))
        (Set.Ioo (-1) 1) := by
      intro x hx
      dsimp only
      have hx_icc := Set.Ioo_subset_Icc_self hx
      rw [M.T_comp_φReal ℓ x hx, M.abs_deriv_φReal_eq ℓ hx_icc, Complex.real_smul,
        Complex.ofReal_mul, M.ofReal_deriv_φReal_eq ℓ hx_icc]
      ring
    constructor
    · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      exact (hgi ℓ).congr_fun (fun x hx ↦ (heqOn hx).symm) measurableSet_Ioo
    · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      exact setIntegral_congr_fun measurableSet_Ioo heqOn
  rw [← MeasureTheory.setIntegral_congr_set (iUnion_branch_Ioo_ae_eq_Ioo M),
    MeasureTheory.integral_biUnion_finset Finset.univ
      (fun _ _ ↦ measurableSet_Ioo) (pairwiseDisjoint_branch_Ioo M)
      (fun ℓ _ ↦ (hbranch ℓ).1)]
  calc
    ∑ ℓ : Fin M.d, ∫ y in Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ), g (M.T y) * f y
      = ∑ ℓ : Fin M.d, ∫ x in Set.Ioo (-1 : ℝ) 1,
          g x * ((M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x)) :=
        Finset.sum_congr rfl fun ℓ _ ↦ (hbranch ℓ).2
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
          ∑ ℓ : Fin M.d, g x * ((M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x)) :=
        (integral_finsetSum _ fun ℓ _ ↦ hgi ℓ).symm
    _ = ∫ x in Set.Ioo (-1 : ℝ) 1,
          g x * (∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x)) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Pullback of `L^2([-1, 1])` functions under an analytic full branch map `M.T` remains in
`L^2([-1, 1])`. -/
theorem memLp_comp_T (M : AnalyticFullBranchMap) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    MemLp (g ∘ M.T) 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hg_oo : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at hg
  have hg_sq : IntegrableOn (fun x : ℝ ↦ ‖g x‖ ^ 2) (Set.Ioo (-1 : ℝ) 1) := by
    change Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) (volume.restrict (Set.Ioo (-1 : ℝ) 1))
    have h := hg_oo.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.rpow_two] using h
  have hbranch_mem (ℓ : Fin M.d) :
      AEStronglyMeasurable (g ∘ M.T)
        (volume.restrict (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ))) ∧
      IntegrableOn (fun y : ℝ ↦ ‖(g ∘ M.T) y‖ ^ 2)
        (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) := by
    have himg := M.φReal_image_Ioo ℓ
    have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivWithinAt (M.φReal ℓ) (deriv (M.φReal ℓ) x) (Set.Ioo (-1 : ℝ) 1) x :=
      fun x hx ↦ (M.φReal_hasDerivAt ℓ (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
    have hinj : Set.InjOn (M.φReal ℓ) (Set.Ioo (-1) 1) :=
      (M.φReal_injOn ℓ).mono Set.Ioo_subset_Icc_self
    let gm : ℝ → ℂ := hg_oo.aestronglyMeasurable.mk g
    have hgm_sm : StronglyMeasurable gm := hg_oo.aestronglyMeasurable.stronglyMeasurable_mk
    have hgm_ae : g =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] gm :=
      hg_oo.aestronglyMeasurable.ae_eq_mk
    let Nset : Set ℝ := {x ∈ Set.Ioo (-1 : ℝ) 1 | g x ≠ gm x}
    have hN_ae : ∀ᵐ x ∂volume, x ∉ Nset := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hgm_ae
      filter_upwards [hgm_ae] with x hx hmem
      exact hmem.2 (hx hmem.1)
    have hind_int : IntegrableOn (fun y : ℝ ↦ Set.indicator Nset (fun _ ↦ (1 : ℝ)) (M.T y))
        (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) := by
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      have hz0 : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioo (-1) 1) := integrableOn_zero
      refine Integrable.congr hz0 ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hN_ae] with x hx hxo
      rw [M.T_comp_φReal ℓ x hxo, Set.indicator_of_notMem hx, smul_zero]
    have hind_zero : ∫ y in Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ),
        Set.indicator Nset (fun _ ↦ (1 : ℝ)) (M.T y) = 0 := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hN_ae] with x hx hxo
      rw [M.T_comp_φReal ℓ x hxo, Set.indicator_of_notMem hx, smul_zero]
    have hcomp_ae : (g ∘ M.T) =ᵐ[volume.restrict (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ))]
        (gm ∘ M.T) := by
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hind_int).mp hind_zero
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae0 ⊢
      filter_upwards [hae0] with y hy hyo
      have hnotN : M.T y ∉ Nset := fun hmem ↦ by
        have h1 := hy hyo; rw [Set.indicator_of_mem hmem] at h1; exact one_ne_zero h1
      by_contra hne
      exact hnotN ⟨M.T_mapsTo_Ioo ℓ hyo, hne⟩
    have haesm : AEStronglyMeasurable (g ∘ M.T)
        (volume.restrict (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ))) :=
      (hgm_sm.aestronglyMeasurable.comp_aemeasurable
        ((M.T_continuousOn_Ioo ℓ).aemeasurable measurableSet_Ioo)).congr hcomp_ae.symm
    have hsq_int : IntegrableOn (fun y : ℝ ↦ ‖(g ∘ M.T) y‖ ^ 2)
        (Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) := by
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      obtain ⟨B, hB⟩ := M.φ_deriv_bdd ℓ
      refine (hg_sq.const_mul (max B 0)).mono' ?_ ?_
      · have hcont_abs : ContinuousOn (fun x ↦ |deriv (M.φReal ℓ) x|) (Set.Ioo (-1) 1) :=
          ((M.continuousOn_deriv_φReal ℓ).mono Set.Ioo_subset_Icc_self).abs
        refine ((hcont_abs.aestronglyMeasurable measurableSet_Ioo).mul
          hg_sq.aestronglyMeasurable).congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun x hx ↦ by
          change |deriv (M.φReal ℓ) x| * ‖g x‖ ^ 2 = _
          simp only [Function.comp_apply, M.T_comp_φReal ℓ x hx, smul_eq_mul]
      · rw [ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun x hx ↦ by
          have hx_icc := Set.Ioo_subset_Icc_self hx
          simp only [Function.comp_apply, M.T_comp_φReal ℓ x hx, smul_eq_mul, Real.norm_eq_abs,
            abs_mul, abs_abs]
          rw [abs_of_nonneg (sq_nonneg ‖g x‖)]
          have hleB : |deriv (M.φReal ℓ) x| ≤ max B 0 := by
            have h1 : |deriv (M.φReal ℓ) x| = ‖deriv (M.φ ℓ) (x : ℂ)‖ := by
              rw [← M.ofReal_deriv_φReal_eq ℓ hx_icc, Complex.norm_real, Real.norm_eq_abs]
            rw [h1]
            exact (hB (x : ℂ) (M.ofReal_mem_ball_R hx_icc)).trans (le_max_left B 0)
          exact mul_le_mul_of_nonneg_right hleB (sq_nonneg _)
    exact ⟨haesm, hsq_int⟩
  have hunion_ae :
      (⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)), Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ) : Set ℝ)
        =ᵐ[volume] Set.Icc (-1 : ℝ) 1 :=
    (iUnion_branch_Ioo_ae_eq_Ioo M).trans Ioo_ae_eq_Icc
  have haesm_union : AEStronglyMeasurable (g ∘ M.T)
      (volume.restrict (⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)),
        Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ))) := by
    have hfin : ∀ s : Finset (Fin M.d), AEStronglyMeasurable (g ∘ M.T)
        (volume.restrict (⋃ ℓ ∈ s, Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert, aestronglyMeasurable_union_iff]
        exact ⟨(hbranch_mem a).1, ih⟩
    exact hfin Finset.univ
  have hsq_union : IntegrableOn (fun y : ℝ ↦ ‖(g ∘ M.T) y‖ ^ 2)
      (⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)), Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ)) :=
    integrableOn_finset_iUnion.mpr fun ℓ _ ↦ (hbranch_mem ℓ).2
  have hmem_union : MemLp (g ∘ M.T) 2
      (volume.restrict (⋃ ℓ ∈ (Finset.univ : Finset (Fin M.d)),
        Set.Ioo (M.pts ℓ.castSucc) (M.pts ℓ.succ))) :=
    (memLp_two_iff_integrable_sq_norm haesm_union).mpr hsq_union
  rwa [Measure.restrict_congr_set hunion_ae] at hmem_union

/-! ### Koopman operator on `(H^2(D_ρ))'` and Remark 2.18 -/

/-- The Banach-adjoint Koopman operator `K : (H^2(D_ρ))' →L[ℂ] (H^2(D_ρ))'`, defined as
precomposition with the transfer operator `L`. -/
def koopmanOp (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R) :
    StrongDual ℂ (HardyDisk ρ) →L[ℂ] StrongDual ℂ (HardyDisk ρ) :=
  ContinuousLinearMap.precomp ℂ (transferOpH2 M hρr hρR)

@[simp]
theorem koopmanOp_apply (M : AnalyticFullBranchMap) {ρ : ℝ} (hρr : M.r < ρ) (hρR : ρ < M.R)
    (ℓ : StrongDual ℂ (HardyDisk ρ)) (f : HardyDisk ρ) :
    koopmanOp M hρr hρR ℓ f = ℓ (transferOpH2 M hρr hρR f) := by
  unfold koopmanOp
  rfl

/-- The Koopman operator on `(H^2(D_ρ))'` is compact by Schauder's theorem. -/
theorem isCompactOperator_koopmanOp (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) :
    IsCompactOperator (koopmanOp M hρr hρR) :=
  (isCompactOperator_transferOpH2 M hρr hρR).precomp

private theorem hardyDisk_norm_apply_le_Icc {ρ : ℝ} (hρ : 1 < ρ) (f : HardyDisk ρ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖f (x : ℂ)‖ ≤ (ρ / Real.sqrt (ρ ^ 2 - 1)) * ‖f‖ := by
  have hx_norm : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have h1 := f.norm_apply_le (by linarith) hx_ball
  have hden_pos : 0 < Real.sqrt (ρ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hden_le : Real.sqrt (ρ ^ 2 - 1) ≤ Real.sqrt (ρ ^ 2 - ‖(x : ℂ)‖ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x : ℂ)])
  exact h1.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by linarith) hden_pos hden_le) (norm_nonneg f))

private theorem integrableOn_hardyDisk_mul_l2 {ρ : ℝ} (hρ : 1 < ρ) (f : HardyDisk ρ)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    IntegrableOn (fun x : ℝ ↦ f (x : ℂ) * g x) (Set.Icc (-1 : ℝ) 1) := by
  have hg1 : IntegrableOn g (Set.Icc (-1 : ℝ) 1) := hg.integrable one_le_two
  have hf_cont : ContinuousOn (fun x : ℝ ↦ f (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (f.continuousOn (by linarith)).comp Complex.continuous_ofReal.continuousOn fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_le.mpr hx]
  refine (hg1.norm.const_mul (ρ / Real.sqrt (ρ ^ 2 - 1) * ‖f‖)).mono'
    ((hf_cont.aestronglyMeasurable measurableSet_Icc).mul hg1.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact ae_of_all _ fun x hx ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hardyDisk_norm_apply_le_Icc hρ f hx) (norm_nonneg _)

/-- The bounded linear functional `ℓ_g(f) = ∫_{-1}^1 f(x) g(x) dx` on `H^2(D_ρ)` (`1 < ρ`)
associated to `g ∈ L^2([-1, 1])`. -/
def l2PairingFunctional {ρ : ℝ} (hρ : 1 < ρ) (g : ℝ → ℂ)
    (hg : MemLp g 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    StrongDual ℂ (HardyDisk ρ) :=
  let C : ℝ := (ρ / Real.sqrt (ρ ^ 2 - 1)) * ∫ x in Set.Icc (-1 : ℝ) 1, ‖g x‖
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x in (-1 : ℝ)..1, f (x : ℂ) * g x
      map_add' := fun f₁ f₂ ↦ by
        have h1 : IntervalIntegrable (fun x : ℝ ↦ f₁ (x : ℂ) * g x) volume (-1) 1 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
            ((integrableOn_hardyDisk_mul_l2 hρ f₁ hg).mono_set Set.Ioc_subset_Icc_self)
        have h2 : IntervalIntegrable (fun x : ℝ ↦ f₂ (x : ℂ) * g x) volume (-1) 1 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
            ((integrableOn_hardyDisk_mul_l2 hρ f₂ hg).mono_set Set.Ioc_subset_Icc_self)
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have hball : (x : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          linarith [abs_le.mpr hx]
        rw [HardyDisk.add_apply f₁ f₂ hball, add_mul]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [HardyDisk.smul_apply, mul_assoc] }
    C
    fun f ↦ by
      have hg1 : IntegrableOn g (Set.Icc (-1 : ℝ) 1) := hg.integrable one_le_two
      have hle : (-1 : ℝ) ≤ 1 := by norm_num
      change ‖∫ x in (-1 : ℝ)..1, f (x : ℂ) * g x‖ ≤ C * ‖f‖
      rw [intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc]
      calc
        ‖∫ x in Set.Icc (-1 : ℝ) 1, f (x : ℂ) * g x‖
          ≤ ∫ x in Set.Icc (-1 : ℝ) 1, ‖f (x : ℂ) * g x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Set.Icc (-1 : ℝ) 1, ((ρ / Real.sqrt (ρ ^ 2 - 1)) * ‖f‖) * ‖g x‖ := by
            refine setIntegral_mono_on
              (integrableOn_hardyDisk_mul_l2 hρ f hg).norm
              (hg1.norm.const_mul _) measurableSet_Icc fun x hx ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hardyDisk_norm_apply_le_Icc hρ f hx) (norm_nonneg _)
        _ = ((ρ / Real.sqrt (ρ ^ 2 - 1)) * ‖f‖) * ∫ x in Set.Icc (-1 : ℝ) 1, ‖g x‖ :=
            integral_const_mul _ _
        _ = C * ‖f‖ := by dsimp [C]; ring

@[simp]
theorem l2PairingFunctional_apply {ρ : ℝ} (hρ : 1 < ρ) (g : ℝ → ℂ)
    (hg : MemLp g 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) (f : HardyDisk ρ) :
    l2PairingFunctional hρ g hg f = ∫ x in (-1 : ℝ)..1, f (x : ℂ) * g x := by
  unfold l2PairingFunctional
  rfl

/-- On the subspace of `L^2([-1, 1])` pairing functionals `ℓ_g`, the Banach-adjoint Koopman
operator acts as composition `K(ℓ_g) = ℓ_{g ∘ T}`. -/
theorem koopmanOp_l2PairingFunctional (M : AnalyticFullBranchMap) {ρ : ℝ}
    (hρr : M.r < ρ) (hρR : ρ < M.R) (g : ℝ → ℂ)
    (hg : MemLp g 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    koopmanOp M hρr hρR (l2PairingFunctional (M.hr_gt_one.trans hρr) g hg) =
      l2PairingFunctional (M.hr_gt_one.trans hρr) (g ∘ M.T) (memLp_comp_T M hg) := by
  have hρ : 1 < ρ := M.hr_gt_one.trans hρr
  ext f
  simp only [koopmanOp_apply, l2PairingFunctional_apply, Function.comp_apply]
  have hgi (ℓ : Fin M.d) : IntegrableOn (fun x : ℝ ↦
      g x * ((M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x : ℂ))) (Set.Ioo (-1) 1) := by
    have hg1_icc : IntegrableOn g (Set.Icc (-1 : ℝ) 1) := hg.integrable one_le_two
    have hg1 : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) := hg1_icc.mono_set Set.Ioo_subset_Icc_self
    obtain ⟨B, hB⟩ := M.φ_deriv_bdd ℓ
    have hB0 : 0 ≤ max B 0 := le_max_right B 0
    have hf_cont : ContinuousOn (fun x : ℝ ↦ (M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) *
        f (M.φReal ℓ x : ℂ)) (Set.Ioo (-1) 1) := by
      have hd : ContinuousOn (fun x : ℝ ↦ (M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ)) (Set.Ioo (-1) 1) :=
        ((M.φ_deriv_diff ℓ).continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun _ hx ↦ M.ofReal_mem_ball_R (Set.Ioo_subset_Icc_self hx)).const_mul _
      have hf' : ContinuousOn (fun x : ℝ ↦ f (M.φReal ℓ x : ℂ)) (Set.Ioo (-1) 1) :=
        (f.continuousOn (by linarith)).comp
          (Complex.continuous_ofReal.comp_continuousOn
            ((M.φReal_continuousOn ℓ).mono Set.Ioo_subset_Icc_self))
          fun _ hx ↦ by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
            linarith [abs_le.mpr (M.φReal_mapsTo_Icc ℓ (Set.Ioo_subset_Icc_self hx))]
      exact hd.mul hf'
    refine (hg1.norm.const_mul (max B 0 * ((ρ / Real.sqrt (ρ ^ 2 - 1)) * ‖f‖))).mono'
      (hg1.aestronglyMeasurable.mul (hf_cont.aestronglyMeasurable measurableSet_Ioo)) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun x hx ↦ by
      have hx_icc := Set.Ioo_subset_Icc_self hx
      rw [norm_mul, norm_mul, norm_mul, M.norm_σ ℓ, one_mul, mul_comm ‖g x‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul
        ((hB (x : ℂ) (M.ofReal_mem_ball_R hx_icc)).trans (le_max_left B 0))
        (hardyDisk_norm_apply_le_Icc hρ f (M.φReal_mapsTo_Icc ℓ hx_icc))
        (norm_nonneg _) hB0
  have hdual := integral_comp_mul_eq_integral_mul_transferOp M g (fun x : ℝ ↦ f (x : ℂ)) hgi
  have hlhs : ∫ x in (-1 : ℝ)..1, (transferOpH2 M hρr hρR f) (x : ℂ) * g x =
      ∫ x in (-1 : ℝ)..1, g x *
        (∑ ℓ : Fin M.d, (M.σ ℓ : ℂ) * deriv (M.φ ℓ) (x : ℂ) * f (M.φReal ℓ x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_le.mpr hx]
    rw [transferOpH2_apply M hρr hρR f hx_ball, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [M.φReal_eq ℓ x hx]
  have hrhs : ∫ x in (-1 : ℝ)..1, f (x : ℂ) * g (M.T x) =
      ∫ x in (-1 : ℝ)..1, g (M.T x) * f (x : ℂ) :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hlhs, hrhs, hdual]

/-! ### Concrete non-degenerate witnesses -/

/-- The skewed doubling map `T_D` on `[-1, 1]` with skew parameter `a ∈ (-1, 1)`, packaged as an
`AnalyticFullBranchMap`. -/
def skewedDoublingMap (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ)
    (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r) :
    AnalyticFullBranchMap where
  d := 2
  hd := by norm_num
  T := fun x ↦ if x ≤ a then -1 + 2 * (x + 1) / (1 + a) else 1 + 2 * (x - 1) / (1 - a)
  mapsTo_Icc := fun x hx ↦ by
    have h1a : 0 < 1 + a := by linarith [ha.1]
    have h2a : 0 < 1 - a := by linarith [ha.2]
    by_cases hxa : x ≤ a
    · simp only [hxa, ↓reduceIte]
      have hdiv0 : 0 ≤ 2 * (x + 1) / (1 + a) := div_nonneg (by linarith [hx.1]) h1a.le
      have hdiv2 : 2 * (x + 1) / (1 + a) ≤ 2 := (div_le_iff₀ h1a).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    · simp only [hxa, ↓reduceIte]
      push Not at hxa
      have hdiv0 : 2 * (x - 1) / (1 - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) h2a.le
      have hdiv2 : -2 ≤ 2 * (x - 1) / (1 - a) := (le_div_iff₀ h2a).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
  pts := fun j ↦ match j with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => a | ⟨2, _⟩ => 1
  pts_strictMono := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ha.1, ha.2]
  pts_zero := rfl
  pts_last := rfl
  r := r
  R := R
  hr_gt_one := hr1
  hrR := hrR
  φ := fun ℓ z ↦ match ℓ with
    | ⟨0, _⟩ => ((1 + a) / 2 : ℂ) * z + ((a - 1) / 2 : ℂ)
    | ⟨1, _⟩ => ((1 - a) / 2 : ℂ) * z + ((a + 1) / 2 : ℂ)
  φ_diff := fun ℓ ↦ by
    fin_cases ℓ
    · exact ((differentiable_id.const_mul _).add_const _).differentiableOn
    · exact ((differentiable_id.const_mul _).add_const _).differentiableOn
  φ_mapsTo_ball := fun ℓ z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    have h1a : 0 < 1 + a := by linarith [ha.1]
    have h2a : 0 < 1 - a := by linarith [ha.2]
    fin_cases ℓ
    · dsimp only
      have hc1 : ‖(((1 + a) / 2 : ℝ) : ℂ)‖ = (1 + a) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hc2 : ‖(((a - 1) / 2 : ℝ) : ℂ)‖ = (1 - a) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
      have h1 : ((1 + (a : ℂ)) / 2) = (((1 + a) / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2 : (((a : ℂ) - 1) / 2) = (((a - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
      calc
        ‖((1 + (a : ℂ)) / 2) * z + ((a : ℂ) - 1) / 2‖
          ≤ ‖((1 + (a : ℂ)) / 2) * z‖ + ‖((a : ℂ) - 1) / 2‖ := norm_add_le _ _
        _ = ((1 + a) / 2) * ‖z‖ + (1 - a) / 2 := by rw [norm_mul, h1, h2, hc1, hc2]
        _ < ((1 + a) / 2) * R + (1 - a) / 2 := by nlinarith
        _ ≤ r := (le_max_left _ _).trans hcontr
    · dsimp only
      have hc1 : ‖(((1 - a) / 2 : ℝ) : ℂ)‖ = (1 - a) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hc2 : ‖(((a + 1) / 2 : ℝ) : ℂ)‖ = (1 + a) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; ring
      have h1 : ((1 - (a : ℂ)) / 2) = (((1 - a) / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2 : (((a : ℂ) + 1) / 2) = (((a + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
      calc
        ‖((1 - (a : ℂ)) / 2) * z + ((a : ℂ) + 1) / 2‖
          ≤ ‖((1 - (a : ℂ)) / 2) * z‖ + ‖((a : ℂ) + 1) / 2‖ := norm_add_le _ _
        _ = ((1 - a) / 2) * ‖z‖ + (1 + a) / 2 := by rw [norm_mul, h1, h2, hc1, hc2]
        _ < ((1 - a) / 2) * R + (1 + a) / 2 := by nlinarith
        _ ≤ r := (le_max_right _ _).trans hcontr
  φ_deriv_bdd := fun ℓ ↦ by
    fin_cases ℓ
    · refine ⟨‖((1 + (a : ℂ)) / 2)‖, fun z _ ↦ ?_⟩
      have hd : HasDerivAt (fun w : ℂ ↦ ((1 + (a : ℂ)) / 2) * w + ((a : ℂ) - 1) / 2)
          ((1 + (a : ℂ)) / 2) z := by
        simpa using ((hasDerivAt_id z).const_mul ((1 + (a : ℂ)) / 2)).add_const (((a : ℂ) - 1) / 2)
      rw [hd.deriv]
    · refine ⟨‖((1 - (a : ℂ)) / 2)‖, fun z _ ↦ ?_⟩
      have hd : HasDerivAt (fun w : ℂ ↦ ((1 - (a : ℂ)) / 2) * w + ((a : ℂ) + 1) / 2)
          ((1 - (a : ℂ)) / 2) z := by
        simpa using ((hasDerivAt_id z).const_mul ((1 - (a : ℂ)) / 2)).add_const (((a : ℂ) + 1) / 2)
      rw [hd.deriv]
  φReal := fun ℓ x ↦ match ℓ with
    | ⟨0, _⟩ => ((1 + a) / 2) * x + (a - 1) / 2
    | ⟨1, _⟩ => ((1 - a) / 2) * x + (a + 1) / 2
  φReal_eq := fun ℓ x _ ↦ by fin_cases ℓ <;> push_cast <;> ring
  σ := fun _ ↦ 1
  σ_sq := fun _ ↦ Or.inl rfl
  φReal_deriv_sign := fun ℓ x _ ↦ by
    fin_cases ℓ
    · have hd : HasDerivAt (fun t : ℝ ↦ ((1 + a) / 2) * t + (a - 1) / 2) ((1 + a) / 2) x := by
        simpa using ((hasDerivAt_id x).const_mul ((1 + a) / 2)).add_const ((a - 1) / 2)
      rw [one_mul, hd.deriv]; linarith [ha.1]
    · have hd : HasDerivAt (fun t : ℝ ↦ ((1 - a) / 2) * t + (a + 1) / 2) ((1 - a) / 2) x := by
        simpa using ((hasDerivAt_id x).const_mul ((1 - a) / 2)).add_const ((a + 1) / 2)
      rw [one_mul, hd.deriv]; linarith [ha.2]
  φReal_endpoints := fun ℓ ↦ by
    fin_cases ℓ
    · refine ⟨fun _ ↦ ⟨by dsimp; ring, by dsimp; ring⟩, fun h ↦ by norm_num at h⟩
    · refine ⟨fun _ ↦ ⟨by dsimp; ring, by dsimp; ring⟩, fun h ↦ by norm_num at h⟩
  T_comp_φReal := fun ℓ x hx ↦ by
    have h1a : 1 + a ≠ 0 := by linarith [ha.1]
    have h2a : 1 - a ≠ 0 := by linarith [ha.2]
    fin_cases ℓ
    · dsimp only
      have hle : ((1 + a) / 2) * x + (a - 1) / 2 ≤ a := by nlinarith [hx.2, ha.1]
      simp only [hle, ↓reduceIte]; field_simp [h1a]; ring
    · dsimp only
      have hgt : ¬(((1 - a) / 2) * x + (a + 1) / 2 ≤ a) := by
        push Not; nlinarith [hx.1, ha.2]
      simp only [hgt, ↓reduceIte]; field_simp [h2a]; ring
  φReal_comp_T := fun ℓ y hy ↦ by
    have h1a : 1 + a ≠ 0 := by linarith [ha.1]
    have h2a : 1 - a ≠ 0 := by linarith [ha.2]
    fin_cases ℓ
    · dsimp only at hy ⊢
      have hle : y ≤ a := hy.2.le
      simp only [hle, ↓reduceIte]; field_simp [h1a]; ring
    · dsimp only at hy ⊢
      have hgt : ¬(y ≤ a) := not_le.mpr hy.1
      simp only [hgt, ↓reduceIte]; field_simp [h2a]; ring
  T_at_zero := by simp [ha.1.le]
  T_at_last := by simp [not_le.mpr ha.2]
  T_at_interior := fun j hj0 hjd ↦ by
    rcases j with ⟨k, hk⟩
    dsimp only at hj0 hjd
    have hk1 : k = 1 := by omega
    subst hk1
    left
    have h1a : 1 + a ≠ 0 := by linarith [ha.1]
    dsimp only
    simp only [le_refl, ↓reduceIte]
    field_simp [h1a]; ring

/-- The `d`-branch uniform expanding map on `[-1, 1]` with slope `d ≥ 1` and inverse branches
`φ_ℓ(z) = z / d + (-1 + (2ℓ + 1) / d)`, packaged as an `AnalyticFullBranchMap`. -/
def uniformExpandingMap (d : ℕ) (hd : 1 ≤ d) (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : R / (d : ℝ) + 1 ≤ r) : AnalyticFullBranchMap where
  d := d
  hd := hd
  T := fun y ↦
    let k : ℕ := min (d - 1) ⌊(d : ℝ) * (y + 1) / 2⌋₊
    (d : ℝ) * y - (2 * (k : ℝ) + 1 - (d : ℝ))
  mapsTo_Icc := fun y hy ↦ by
    dsimp only
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    by_cases hy1 : y = 1
    · subst hy1
      rw [show (d : ℝ) * (1 + 1) / 2 = (d : ℝ) by ring, Nat.floor_natCast,
        min_eq_left (Nat.sub_le d 1), Nat.cast_sub hd, Nat.cast_one]
      exact ⟨by linarith, by linarith⟩
    · have hylt : y < 1 := lt_of_le_of_ne hy.2 hy1
      have hu0 : 0 ≤ (d : ℝ) * (y + 1) / 2 := by nlinarith [hy.1]
      have hfl_lt : ⌊(d : ℝ) * (y + 1) / 2⌋₊ < d := (Nat.floor_lt hu0).mpr (by nlinarith)
      rw [min_eq_right (by omega : ⌊(d : ℝ) * (y + 1) / 2⌋₊ ≤ d - 1)]
      exact ⟨by linarith [Nat.floor_le hu0],
        by linarith [Nat.lt_floor_add_one ((d : ℝ) * (y + 1) / 2)]⟩
  pts := fun j ↦ -1 + 2 * (j.val : ℝ) / (d : ℝ)
  pts_strictMono := fun i j hij ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith [div_lt_div_of_pos_right (by linarith : 2 * (i.val : ℝ) < 2 * (j.val : ℝ)) hd_pos]
  pts_zero := by simp
  pts_last := by
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [Fin.val_last]; field_simp [hd_ne]; ring
  r := r
  R := R
  hr_gt_one := hr1
  hrR := hrR
  φ := fun ℓ z ↦ z / (d : ℂ) + ((-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ) : ℝ) : ℂ)
  φ_diff := fun _ ↦ ((differentiable_id.div_const _).add_const _).differentiableOn
  φ_mapsTo_ball := fun ℓ z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hℓ_lt : (ℓ.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast ℓ.isLt
    have hshift : |-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ)| ≤ 1 := by
      rw [abs_le]
      have hpos : 0 ≤ (2 * (ℓ.val : ℝ) + 1) / (d : ℝ) := by positivity
      have hle2 : (2 * (ℓ.val : ℝ) + 1) / (d : ℝ) ≤ 2 := (div_le_iff₀ hd_pos).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    calc
      ‖z / (d : ℂ) + ((-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ) : ℝ) : ℂ)‖
        ≤ ‖z / (d : ℂ)‖ + ‖((-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = ‖z‖ / (d : ℝ) + |-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ)| := by
          rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      _ < R / (d : ℝ) + 1 := by linarith [div_lt_div_of_pos_right hz hd_pos]
      _ ≤ r := hcontr
  φ_deriv_bdd := fun ℓ ↦ by
    refine ⟨‖((d : ℂ)⁻¹)‖, fun z _ ↦ ?_⟩
    have hd' : HasDerivAt
        (fun w : ℂ ↦ w / (d : ℂ) + ((-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ) : ℝ) : ℂ))
        ((d : ℂ)⁻¹) z := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_id z).div_const (d : ℂ)).add_const
          ((-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ) : ℝ) : ℂ)
    rw [hd'.deriv]
  φReal := fun ℓ x ↦ x / (d : ℝ) + (-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ))
  φReal_eq := fun _ _ _ ↦ by push_cast; rfl
  σ := fun _ ↦ 1
  σ_sq := fun _ ↦ Or.inl rfl
  φReal_deriv_sign := fun ℓ x _ ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hd' : HasDerivAt
        (fun t : ℝ ↦ t / (d : ℝ) + (-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ)))
        ((d : ℝ)⁻¹) x := by
      simpa using ((hasDerivAt_id x).div_const (d : ℝ)).add_const
        (-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ))
    rw [one_mul, hd'.deriv]; exact inv_pos.mpr hd_pos
  φReal_endpoints := fun ℓ ↦ by
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun h ↦ by norm_num at h⟩
    · simp only [Fin.val_castSucc]; field_simp [hd_ne]; ring
    · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; field_simp [hd_ne]; ring
  T_comp_φReal := fun ℓ x hx ↦ by
    dsimp only
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hu : (d : ℝ) * (x / (d : ℝ) + (-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ)) + 1) / 2 =
        (ℓ.val : ℝ) + (x + 1) / 2 := by field_simp [hd_ne]; ring
    rw [hu]
    have hfl : ⌊(ℓ.val : ℝ) + (x + 1) / 2⌋₊ = ℓ.val := by
      rw [Nat.floor_eq_iff (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) ℓ.val])]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hfl, min_eq_right (by omega : ℓ.val ≤ d - 1)]; field_simp [hd_ne]; ring
  φReal_comp_T := fun ℓ y hy ↦ by
    dsimp only at hy ⊢
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hlo : (ℓ.val : ℝ) < (d : ℝ) * (y + 1) / 2 := by
      have h1 : -1 + 2 * (ℓ.val : ℝ) / (d : ℝ) < y := by
        simpa [Fin.val_castSucc] using hy.1
      have := (div_lt_iff₀ hd_pos).mp (by linarith : 2 * (ℓ.val : ℝ) / (d : ℝ) < y + 1)
      linarith
    have hhi : (d : ℝ) * (y + 1) / 2 < (ℓ.val : ℝ) + 1 := by
      have h1 : y < -1 + 2 * ((ℓ.val : ℝ) + 1) / (d : ℝ) := by
        simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using hy.2
      have := (lt_div_iff₀ hd_pos).mp (by linarith : y + 1 < 2 * ((ℓ.val : ℝ) + 1) / (d : ℝ))
      linarith
    have hfl : ⌊(d : ℝ) * (y + 1) / 2⌋₊ = ℓ.val := by
      rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) ℓ.val])]
      exact ⟨hlo.le, hhi⟩
    rw [hfl, min_eq_right (by omega : ℓ.val ≤ d - 1)]; field_simp [hd_ne]; ring
  T_at_zero := by
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero, neg_add_cancel,
      zero_div, Nat.floor_zero, min_eq_right (Nat.zero_le _), mul_neg, mul_one, ↓reduceIte]
    ring
  T_at_last := by
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [Fin.val_last, ↓reduceIte]
    rw [show -1 + 2 * (d : ℝ) / (d : ℝ) = 1 by field_simp [hd_ne]; ring,
      show (d : ℝ) * (1 + 1) / 2 = (d : ℝ) by ring, Nat.floor_natCast,
      min_eq_left (Nat.sub_le d 1), Nat.cast_sub hd, Nat.cast_one]
    ring
  T_at_interior := fun j hj0 hjd ↦ by
    right
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [↓reduceIte]
    rw [show (d : ℝ) * (-1 + 2 * (j.val : ℝ) / (d : ℝ) + 1) / 2 = (j.val : ℝ) by
        field_simp [hd_ne]; ring,
      Nat.floor_natCast, min_eq_right (by omega : j.val ≤ d - 1)]
    field_simp [hd_ne]; ring

@[simp]
theorem uniformExpandingMap_d (d : ℕ) (hd : 1 ≤ d) (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : R / (d : ℝ) + 1 ≤ r) : (uniformExpandingMap d hd r R hr1 hrR hcontr).d = d := by
  unfold uniformExpandingMap; rfl

@[simp]
theorem uniformExpandingMap_r (d : ℕ) (hd : 1 ≤ d) (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : R / (d : ℝ) + 1 ≤ r) : (uniformExpandingMap d hd r R hr1 hrR hcontr).r = r := by
  unfold uniformExpandingMap; rfl

@[simp]
theorem uniformExpandingMap_R (d : ℕ) (hd : 1 ≤ d) (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : R / (d : ℝ) + 1 ≤ r) : (uniformExpandingMap d hd r R hr1 hrR hcontr).R = R := by
  unfold uniformExpandingMap; rfl

@[simp]
theorem uniformExpandingMap_σ (d : ℕ) (hd : 1 ≤ d) (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : R / (d : ℝ) + 1 ≤ r) (ℓ : Fin (uniformExpandingMap d hd r R hr1 hrR hcontr).d) :
    (uniformExpandingMap d hd r R hr1 hrR hcontr).σ ℓ = 1 := by
  unfold uniformExpandingMap; rfl

@[simp]
theorem uniformExpandingMap_φ (d : ℕ) (hd : 1 ≤ d) (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : R / (d : ℝ) + 1 ≤ r) (ℓ : Fin (uniformExpandingMap d hd r R hr1 hrR hcontr).d)
    (z : ℂ) :
    (uniformExpandingMap d hd r R hr1 hrR hcontr).φ ℓ z =
      z / (d : ℂ) + ((-1 + (2 * (ℓ.val : ℝ) + 1) / (d : ℝ) : ℝ) : ℂ) := by
  unfold uniformExpandingMap; rfl

/-- Concrete non-degenerate witness: the 7-branch uniform expanding map with `r = 16`, `R = 100`
satisfies the strict contraction threshold `r / R < 1 / (1 + √2)²` required for the main
convergence theorem. -/
theorem uniformExpandingMap_seven_satisfies_gamma_bound :
    ∃ M : AnalyticFullBranchMap, M.d = 7 ∧ M.r / M.R < 1 / (1 + Real.sqrt 2) ^ 2 := by
  refine ⟨uniformExpandingMap 7 (by norm_num) 16 100 (by norm_num) (by norm_num) (by norm_num),
    uniformExpandingMap_d _ _ _ _ _ _ _, ?_⟩
  rw [uniformExpandingMap_r, uniformExpandingMap_R]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (1 + Real.sqrt 2) ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  nlinarith [Real.sqrt_nonneg 2, hsq]

end Papers.arxiv_2404_08512
