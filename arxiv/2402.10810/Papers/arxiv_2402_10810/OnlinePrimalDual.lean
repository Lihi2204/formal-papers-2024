/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.Duality
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient

import PaperLib.Optimization.FirstOrder.StrictFejer
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Online Projected Subgradient Ascent and VPDPO Dual Analysis

Online projected subgradient ascent (`alg:protocol-online-learning`, `alg:proj-subgrad`,
`thm:proj-subgrad`), repaired Variational Primal-Dual Policy Optimization dual updates (`alg:OPDO`),
the Coupling Lemma (`lem:couple-lemma`), and proxy/policy regret and constraint violation bounds
(`lem:spurious-bound`, `lem:error-bound`).

## Main declarations

* `Papers.arxiv_2402_10810.hilbertSupergrad`, `Papers.arxiv_2402_10810.projAscentStep`,
  `Papers.arxiv_2402_10810.IsOnlineProjAscentTraj`,
  `Papers.arxiv_2402_10810.online_proj_ascent_regret_const`,
  `Papers.arxiv_2402_10810.online_proj_ascent_regret_opt_const`,
  `Papers.arxiv_2402_10810.online_proj_ascent_regret_diminishing`: online concave ascent regret
  (`thm:proj-subgrad`).
* `Papers.arxiv_2402_10810.opdoDualRadius`, `Papers.arxiv_2402_10810.opdoDualGradBound`,
  `Papers.arxiv_2402_10810.IsOPDODualTraj`, `Papers.arxiv_2402_10810.opdoDualRun`,
  `Papers.arxiv_2402_10810.exists_isOPDODualTraj_opdoDualRun`: repaired VPDPO dual update on
  `doubleDualSet (2 * Γ)` (`alg:OPDO`), bounded supergradients, and constructive trajectory runner.
* `Papers.arxiv_2402_10810.opdo_couple_ineq`,
  `Papers.arxiv_2402_10810.opdo_regret_proxy_le`,
  `Papers.arxiv_2402_10810.opdo_violation_proxy_le_of_mem`,
  `Papers.arxiv_2402_10810.opdo_regret_and_violation_of_proxy_dist`: Coupling Lemma
  (`lem:couple-lemma`), proxy bounds (`lem:spurious-bound`, `lem:error-bound`), and true
  policy-embedding regret/violation bounds.

## Source correspondence & errata

`main.tex` (`arXiv:2402.10810v1`, Sections 3.2, 4, Appendix A.1, B).
Repairs: `alg:OPDO` (`main.tex:659, 665, 1056-1058`, project onto `doubleDualSet (2 * Γ)` so
`2 * γ* ≤ 2 * Γ`); `lem:error-bound` (`main.tex:1035`, `opdoDualRadius Γ = √(4 + 20 * Γ^2)` and
`opdoDualGradBound M G_g = √(8 * M^2 + G_g^2)` include `diam(ℬ_1) = 2`); `lem:spurious-bound` /
`lem:error-bound` (`main.tex:780-785, 1018-1022`, `opdo_violation_proxy_le_of_mem` requires
`ΨHat ∈ V`, while `opdo_regret_and_violation_of_proxy_dist` applies `thm:vio-bound` directly to any
true reachable `ΨPolicy ∈ V`).
-/
public section
noncomputable section
open BigOperators InnerProductSpace Set Topology
open scoped NNReal
namespace Papers.arxiv_2402_10810
section OnlineProjectedAscent
section Supergrad
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Hilbert superdifferential `∂⁺ h(x) = {g | ∀ y, h y ≤ h x + ⟪g, y - x⟫}`. -/
def hilbertSupergrad (h : H → ℝ) (x : H) : Set H := {g | ∀ y, h y ≤ h x + ⟪g, y - x⟫_ℝ}
theorem hilbertSupergrad_def (h : H → ℝ) (x : H) :
    hilbertSupergrad h x = {g | ∀ y, h y ≤ h x + ⟪g, y - x⟫_ℝ} := by unfold hilbertSupergrad; rfl
@[simp] theorem mem_hilbertSupergrad_iff {h : H → ℝ} {x g : H} :
    g ∈ hilbertSupergrad h x ↔ ∀ y, h y ≤ h x + ⟪g, y - x⟫_ℝ := by rw [hilbertSupergrad_def]; rfl
theorem mem_hilbertSupergrad_iff_neg_mem_subdiff {h : H → ℝ} {x g : H} :
    g ∈ hilbertSupergrad h x ↔ -g ∈ Optimization.hilbertSubdiff (fun z ↦ -h z) x := by
  simp only [mem_hilbertSupergrad_iff, Optimization.mem_hilbertSubdiff_iff, inner_neg_left]
  exact forall_congr' fun _ ↦ ⟨fun hy ↦ by linarith, fun hy ↦ by linarith⟩
theorem nonempty_hilbertSupergrad_of_concave [CompleteSpace H] {h : H → ℝ}
    (hconc : ConcaveOn ℝ Set.univ h) {x : H} (hcont : ContinuousAt h x) :
    (hilbertSupergrad h x).Nonempty := by
  obtain ⟨u, hu⟩ := Optimization.nonempty_hilbertSubdiff hconc.neg hcont.neg
  exact ⟨-u, mem_hilbertSupergrad_iff_neg_mem_subdiff.2 (by simpa using hu)⟩
theorem norm_le_of_mem_hilbertSupergrad {h : H → ℝ} {K : ℝ≥0} (hlip : LipschitzWith K h)
    {x g : H} (hg : g ∈ hilbertSupergrad h x) : ‖g‖ ≤ K := by
  have hneg_lip : LipschitzWith K (fun z ↦ -h z) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using hlip.dist_le_mul a b
  simpa using Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith hneg_lip x (Set.mem_univ x)
    (-g) (mem_hilbertSupergrad_iff_neg_mem_subdiff.1 hg)
/-- Canonical supergradient selection from `hilbertSupergrad h x`, defaulting to `0` if empty. -/
def supergradChoice (h : H → ℝ) (x : H) : H :=
  @dite H (hilbertSupergrad h x).Nonempty (Classical.propDecidable _)
    (fun hne ↦ Classical.choose hne) (fun _ ↦ 0)
theorem supergradChoice_mem [CompleteSpace H] {h : H → ℝ} (hconc : ConcaveOn ℝ Set.univ h)
    (hcont : Continuous h) (x : H) : supergradChoice h x ∈ hilbertSupergrad h x := by
  have hne := nonempty_hilbertSupergrad_of_concave hconc hcont.continuousAt (x := x)
  rw [supergradChoice, dite_eq_left hne]; exact Classical.choose_spec hne
end Supergrad
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Projected ascent step `Π_X(x + η • g)` (`alg:proj-subgrad`, `main.tex:1411`). -/
def projAscentStep (X : Set H) (η : ℝ) (g x : H) : H :=
  Optimization.metricProj X (x + η • g)
theorem projAscentStep_def (X : Set H) (η : ℝ) (g x : H) :
    projAscentStep X η g x = Optimization.metricProj X (x + η • g) := by unfold projAscentStep; rfl
theorem projAscentStep_mem {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (η : ℝ) (g x : H) : projAscentStep X η g x ∈ X := by
  rw [projAscentStep_def]; exact Optimization.metricProj_mem hne hclosed hconv _
/-- Equivalence between `projAscentStep X η g x` and
`argmax_{z ∈ X} (c + ⟪η • g, z - x⟫ - ‖z - x‖^2 / 2)` (`alg:proj-subgrad`, `main.tex:1411-1415`). -/
theorem projAscentStep_eq_iff_isMaxOn {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (c η : ℝ) (g x p : H) :
    p = projAscentStep X η g x ↔
      p ∈ X ∧ IsMaxOn (fun z ↦ c + ⟪η • g, z - x⟫_ℝ - ‖z - x‖ ^ 2 / 2) X p := by
  have hident : ∀ z : H, c + ⟪η • g, z - x⟫_ℝ - ‖z - x‖ ^ 2 / 2 =
      (c + ‖η • g‖ ^ 2 / 2) - ‖z - (x + η • g)‖ ^ 2 / 2 := fun z ↦ by
    have hsq := norm_sub_sq_real (z - x) (η • g)
    rw [sub_sub, real_inner_comm (η • g) (z - x)] at hsq; linarith
  constructor
  · rintro rfl
    set q := projAscentStep X η g x with hq
    refine ⟨projAscentStep_mem hne hclosed hconv η g x, isMaxOn_iff.2 fun y hy ↦ ?_⟩
    rw [hident y, hident q]
    have hvi : ⟪(x + η • g) - q, y - q⟫_ℝ ≤ 0 := by
      rw [hq, projAscentStep_def]
      exact Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (x + η • g) hy
    have hpyth := norm_sub_sq_real (y - q) ((x + η • g) - q)
    rw [show (y - q) - ((x + η • g) - q) = y - (x + η • g) by abel,
      norm_sub_rev (x + η • g) q, real_inner_comm] at hpyth
    nlinarith [sq_nonneg ‖y - q‖]
  · rintro ⟨hpX, hmax⟩
    set q := projAscentStep X η g x with hq
    have hle := isMaxOn_iff.1 hmax q (projAscentStep_mem hne hclosed hconv η g x)
    rw [hident q, hident p] at hle
    have hvi : ⟪(x + η • g) - q, p - q⟫_ℝ ≤ 0 := by
      rw [hq, projAscentStep_def]
      exact Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (x + η • g) hpX
    have hpyth := norm_sub_sq_real (p - q) ((x + η • g) - q)
    rw [show (p - q) - ((x + η • g) - q) = p - (x + η • g) by abel,
      norm_sub_rev (x + η • g) q, real_inner_comm] at hpyth
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
      (by nlinarith [norm_nonneg (p - q), sq_nonneg ‖p - q‖]) (norm_nonneg _)))
/-- 0-indexed online projected subgradient ascent trajectory of length `T` (`alg:proj-subgrad`). -/
def IsOnlineProjAscentTraj (X : Set H) (T : ℕ) (f : ℕ → H → ℝ) (η : ℕ → ℝ)
    (x g : ℕ → H) : Prop :=
  x 0 ∈ X ∧ (∀ t < T, g t ∈ hilbertSupergrad (f t) (x t)) ∧
    ∀ t < T, x (t + 1) = projAscentStep X (η t) (g t) (x t)
theorem isOnlineProjAscentTraj_def (X : Set H) (T : ℕ) (f : ℕ → H → ℝ) (η : ℕ → ℝ)
    (x g : ℕ → H) : IsOnlineProjAscentTraj X T f η x g =
      (x 0 ∈ X ∧ (∀ t < T, g t ∈ hilbertSupergrad (f t) (x t)) ∧
        ∀ t < T, x (t + 1) = projAscentStep X (η t) (g t) (x t)) := by
  unfold IsOnlineProjAscentTraj; rfl
@[simp] theorem isOnlineProjAscentTraj_iff {X : Set H} {T : ℕ} {f : ℕ → H → ℝ} {η : ℕ → ℝ}
    {x g : ℕ → H} : IsOnlineProjAscentTraj X T f η x g ↔
      x 0 ∈ X ∧ (∀ t < T, g t ∈ hilbertSupergrad (f t) (x t)) ∧
        ∀ t < T, x (t + 1) = projAscentStep X (η t) (g t) (x t) := by
  rw [isOnlineProjAscentTraj_def]
theorem IsOnlineProjAscentTraj.mem_of_le {X : Set H} {T : ℕ} {f : ℕ → H → ℝ} {η : ℕ → ℝ}
    {x g : ℕ → H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : IsOnlineProjAscentTraj X T f η x g) : ∀ t ≤ T, x t ∈ X
  | 0, _ => htraj.1
  | t + 1, ht => by
    rw [htraj.2.2 t (Nat.lt_of_succ_le ht)]
    exact projAscentStep_mem ⟨x 0, htraj.1⟩ hclosed hconv (η t) (g t) (x t)
private lemma sum_range_sub_succ (u : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (u t - u (t + 1)) = u 0 - u N := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring
private lemma sum_range_inv_sqrt_le (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 / Real.sqrt ((t : ℝ) + 1)) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hpos)]
      have hmul : (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m) *
          (Real.sqrt ((m : ℝ) + 1) + Real.sqrt m) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hpos.le, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
      have hsum_le : Real.sqrt ((m : ℝ) + 1) + Real.sqrt m ≤ 2 * Real.sqrt ((m : ℝ) + 1) := by
        linarith [Real.sqrt_le_sqrt (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith)]
      have hdiff_nn := sub_nonneg.2 (Real.sqrt_le_sqrt (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith))
      nlinarith
    push_cast; linarith
private lemma online_step_gap_le {X : Set H} {ft : H → ℝ} {xt xt1 gt y : H} {ηt : ℝ}
    (hy : y ∈ X) (hg : gt ∈ hilbertSupergrad ft xt) (hstep : xt1 = projAscentStep X ηt gt xt)
    (hη : 0 < ηt) :
    ft y - ft xt ≤ (‖xt - y‖ ^ 2 - ‖xt1 - y‖ ^ 2) / (2 * ηt) + (ηt / 2) * ‖gt‖ ^ 2 := by
  have hnonexp : ‖xt1 - y‖ ≤ ‖(xt + ηt • gt) - y‖ := by
    rw [hstep, projAscentStep_def]
    simpa [Optimization.metricProj_eq_self hy, dist_eq_norm] using
      (Optimization.lipschitzWith_one_metricProj X).dist_le_mul (xt + ηt • gt) y
  have hsq : ‖xt1 - y‖ ^ 2 ≤ ‖(xt - y) + ηt • gt‖ ^ 2 := by
    rw [show (xt - y) + ηt • gt = (xt + ηt • gt) - y by abel]
    exact sq_le_sq' (by linarith [norm_nonneg (xt1 - y)]) hnonexp
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
    show ⟪xt - y, gt⟫_ℝ = -⟪gt, y - xt⟫_ℝ by rw [real_inner_comm, ← inner_neg_right, neg_sub]]
    at hsq
  have hsup := mem_hilbertSupergrad_iff.1 hg y
  rw [show (‖xt - y‖ ^ 2 - ‖xt1 - y‖ ^ 2) / (2 * ηt) + (ηt / 2) * ‖gt‖ ^ 2 =
    (‖xt - y‖ ^ 2 - ‖xt1 - y‖ ^ 2 + ηt ^ 2 * ‖gt‖ ^ 2) / (2 * ηt) by field_simp [hη.ne'],
    le_div_iff₀ (by positivity)]
  nlinarith
/-- **Online projected subgradient ascent regret with constant step size `η > 0`**
(`thm:proj-subgrad`, `main.tex:1434`). -/
theorem online_proj_ascent_regret_const {X : Set H} {T : ℕ} {f : ℕ → H → ℝ} {η R G : ℝ}
    {x g : ℕ → H} {y : H} (hy : y ∈ X)
    (htraj : IsOnlineProjAscentTraj X T f (fun _ ↦ η) x g)
    (hη : 0 < η) (hR : ‖x 0 - y‖ ≤ R) (hG : ∀ t < T, ‖g t‖ ≤ G) :
    (∑ t ∈ Finset.range T, f t y) - ∑ t ∈ Finset.range T, f t (x t) ≤
      R ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * G ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have hstep : ∑ t ∈ Finset.range T, (f t y - f t (x t)) ≤
      ∑ t ∈ Finset.range T,
        ((‖x t - y‖ ^ 2 - ‖x (t + 1) - y‖ ^ 2) / (2 * η) + (η / 2) * G ^ 2) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.1 ht
    have hg_sq := sq_le_sq' (by linarith [norm_nonneg (g t), hG t ht_lt]) (hG t ht_lt)
    linarith [online_step_gap_le hy (htraj.2.1 t ht_lt) (htraj.2.2 t ht_lt) hη,
      mul_le_mul_of_nonneg_left hg_sq (show 0 ≤ η / 2 by positivity)]
  rw [Finset.sum_add_distrib, ← Finset.sum_div,
    sum_range_sub_succ (fun t ↦ ‖x t - y‖ ^ 2) T, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hstep
  have hdiv : (‖x 0 - y‖ ^ 2 - ‖x T - y‖ ^ 2) / (2 * η) ≤ R ^ 2 / (2 * η) :=
    div_le_div_of_nonneg_right
      (by nlinarith [sq_le_sq' (by linarith [norm_nonneg (x 0 - y)]) hR, sq_nonneg ‖x T - y‖])
      (by positivity)
  linarith
/-- **Online projected subgradient ascent regret with optimal pre-decided step size
`η = R / (G * √T)`** (`thm:proj-subgrad`, `main.tex:1409, 1437`, achieving `C = 1`). -/
theorem online_proj_ascent_regret_opt_const {X : Set H} {T : ℕ} {f : ℕ → H → ℝ} {R G : ℝ}
    {x g : ℕ → H} {y : H} (hy : y ∈ X) (hR_nn : 0 ≤ R) (hG_nn : 0 ≤ G)
    (htraj : IsOnlineProjAscentTraj X T f (fun _ ↦ R / (G * Real.sqrt T)) x g)
    (hR : ‖x 0 - y‖ ≤ R) (hG : ∀ t < T, ‖g t‖ ≤ G) :
    (∑ t ∈ Finset.range T, f t y) - ∑ t ∈ Finset.range T, f t (x t) ≤
      R * G * Real.sqrt T := by
  rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT_pos
  · simp
  rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
  · have hx0 : x 0 = y := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hR (norm_nonneg _)))
    have hxt : ∀ t ≤ T, x t = y := fun t ht ↦ by
      induction t with
      | zero => exact hx0
      | succ m ih =>
        rw [htraj.2.2 m (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht)]
        simp [projAscentStep_def, hy]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_zero]
    · simp
    · intro t ht; rw [hxt t (Nat.le_of_lt (Finset.mem_range.1 ht)), sub_self]
  rcases eq_or_lt_of_le hG_nn with rfl | hG_pos
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_nonpos fun t ht ↦ ?_).trans (by simp)
    have ht_lt : t < T := Finset.mem_range.1 ht
    have hgt0 : g t = 0 := norm_eq_zero.1 (le_antisymm (hG t ht_lt) (norm_nonneg _))
    have hsup := mem_hilbertSupergrad_iff.1 (htraj.2.1 t ht_lt) y
    rw [hgt0, inner_zero_left, add_zero] at hsup; linarith
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 (Nat.cast_pos.2 hT_pos)
  have hreg := online_proj_ascent_regret_const hy htraj
    (div_pos hR_pos (mul_pos hG_pos hsqrt_pos)) hR hG
  have h1 : R ^ 2 / (2 * (R / (G * Real.sqrt T))) = R * G * Real.sqrt T / 2 := by
    field_simp [hR_pos.ne', hG_pos.ne', hsqrt_pos.ne']
  have h2 : (R / (G * Real.sqrt T) / 2) * (T : ℝ) * G ^ 2 = R * G * Real.sqrt T / 2 := by
    field_simp [hR_pos.ne', hG_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg T)]
  linarith
/-- **Online projected subgradient ascent regret with diminishing step size
`η_t = R / (G * √(t + 1))`** (`thm:proj-subgrad`, `main.tex:1409, 1437`, achieving `C = 3 / 2`). -/
theorem online_proj_ascent_regret_diminishing {X : Set H} {T : ℕ} {f : ℕ → H → ℝ} {R G : ℝ}
    {x g : ℕ → H} {y : H} (hclosed : IsClosed X) (hconv : Convex ℝ X) (hy : y ∈ X)
    (hR_pos : 0 < R) (hG_pos : 0 < G)
    (htraj : IsOnlineProjAscentTraj X T f (fun t ↦ R / (G * Real.sqrt ((t : ℝ) + 1))) x g)
    (hR_diam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ R) (hG : ∀ t < T, ‖g t‖ ≤ G) :
    (∑ t ∈ Finset.range T, f t y) - ∑ t ∈ Finset.range T, f t (x t) ≤
      (3 / 2 : ℝ) * R * G * Real.sqrt T := by
  rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT_pos
  · simp
  rw [← Finset.sum_sub_distrib]
  set η : ℕ → ℝ := fun t ↦ R / (G * Real.sqrt ((t : ℝ) + 1))
  have hη_pos : ∀ t, 0 < η t := fun t ↦
    div_pos hR_pos (mul_pos hG_pos (Real.sqrt_pos.2 (by positivity)))
  have hinv_η : ∀ t, 1 / (2 * η t) = G * Real.sqrt ((t : ℝ) + 1) / (2 * R) := fun t ↦ by
    dsimp only [η]; field_simp [hR_pos.ne', hG_pos.ne',
      (Real.sqrt_pos.2 (show (0 : ℝ) < (t : ℝ) + 1 by positivity)).ne']
  have hstep : ∑ t ∈ Finset.range T, (f t y - f t (x t)) ≤
      (∑ t ∈ Finset.range T, (‖x t - y‖ ^ 2 - ‖x (t + 1) - y‖ ^ 2) * (1 / (2 * η t))) +
        ∑ t ∈ Finset.range T, (η t / 2) * G ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.1 ht
    have hg_sq := sq_le_sq' (by linarith [norm_nonneg (g t), hG t ht_lt]) (hG t ht_lt)
    have hgap := online_step_gap_le hy (htraj.2.1 t ht_lt) (htraj.2.2 t ht_lt) (hη_pos t)
    rw [div_eq_mul_one_div] at hgap
    linarith [mul_le_mul_of_nonneg_left hg_sq (show 0 ≤ η t / 2 by positivity)]
  have hx_sq : ∀ t ≤ T, ‖x t - y‖ ^ 2 ≤ R ^ 2 := fun t ht ↦
    sq_le_sq' (by linarith [norm_nonneg (x t - y)])
      (hR_diam (x t) (htraj.mem_of_le hclosed hconv t ht) y hy)
  have habp : ∀ m, m + 1 ≤ T →
      ∑ t ∈ Finset.range (m + 1), (‖x t - y‖ ^ 2 - ‖x (t + 1) - y‖ ^ 2) * (1 / (2 * η t)) ≤
        R ^ 2 * (1 / (2 * η m)) - ‖x (m + 1) - y‖ ^ 2 * (1 / (2 * η m)) := fun m ↦ by
    induction m with
    | zero =>
      intro _; simp only [Finset.range_one, Finset.sum_singleton, zero_add]
      have h0 : 0 ≤ 1 / (2 * η 0) := by have := hη_pos 0; positivity
      nlinarith [hx_sq 0 (Nat.zero_le T)]
    | succ k ih =>
      intro hkT; have hprev := ih (by omega); rw [Finset.sum_range_succ]
      have hmono : 1 / (2 * η k) ≤ 1 / (2 * η (k + 1)) := by
        rw [hinv_η k, hinv_η (k + 1)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by push_cast; linarith)) hG_pos.le) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 (hx_sq (k + 1) (by omega)))]
  have hpart1 : ∑ t ∈ Finset.range T, (‖x t - y‖ ^ 2 - ‖x (t + 1) - y‖ ^ 2) * (1 / (2 * η t)) ≤
      (1 / 2) * R * G * Real.sqrt T := by
    obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
    have h1 := habp m le_rfl
    have hsub_nn : 0 ≤ ‖x (m + 1) - y‖ ^ 2 * (1 / (2 * η m)) :=
      mul_nonneg (sq_nonneg _) (by have := hη_pos m; positivity)
    have h2 : R ^ 2 * (1 / (2 * η m)) = (1 / 2) * R * G * Real.sqrt (m + 1 : ℕ) := by
      rw [hinv_η m]; push_cast; field_simp [hR_pos.ne']
    linarith
  have hpart2 : ∑ t ∈ Finset.range T, (η t / 2) * G ^ 2 ≤ R * G * Real.sqrt T := by
    have hrw : ∑ t ∈ Finset.range T, (η t / 2) * G ^ 2 =
        (R * G / 2) * ∑ t ∈ Finset.range T, (1 / Real.sqrt ((t : ℝ) + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [η]
      field_simp [hG_pos.ne', (Real.sqrt_pos.2 (show (0 : ℝ) < (t : ℝ) + 1 by positivity)).ne']
    rw [hrw]
    linarith [mul_le_mul_of_nonneg_left (sum_range_inv_sqrt_le T)
      (show 0 ≤ R * G / 2 by positivity)]
  linarith
end OnlineProjectedAscent
section OPDODualAnalysis
/-- Diameter upper bound `√(4 + 20 * Γ^2)` for the repaired dual set `doubleDualSet (2 * Γ)`. -/
def opdoDualRadius (Γ : ℝ) : ℝ := Real.sqrt (4 + 20 * Γ ^ 2)
theorem opdoDualRadius_def (Γ : ℝ) : opdoDualRadius Γ = Real.sqrt (4 + 20 * Γ ^ 2) := by
  unfold opdoDualRadius; rfl
theorem opdoDualRadius_nonneg (Γ : ℝ) : 0 ≤ opdoDualRadius Γ := by
  rw [opdoDualRadius_def]; exact Real.sqrt_nonneg _
theorem opdoDualRadius_pos (Γ : ℝ) : 0 < opdoDualRadius Γ := by
  rw [opdoDualRadius_def]; exact Real.sqrt_pos.2 (by positivity)
theorem opdoDualRadius_le {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    opdoDualRadius Γ ≤ 2 + 4 * Real.sqrt 2 * Γ := by
  rw [opdoDualRadius_def]
  have hsq : 4 + 20 * Γ ^ 2 ≤ (2 + 4 * Real.sqrt 2 * Γ) ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hexp : (2 + 4 * Real.sqrt 2 * Γ) ^ 2 =
        4 + 16 * Real.sqrt 2 * Γ + 16 * Real.sqrt 2 ^ 2 * Γ ^ 2 := by ring
    rw [hexp, hs2]
    have hmid : 0 ≤ 16 * Real.sqrt 2 * Γ := by positivity
    linarith [sq_nonneg Γ]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
/-- Supergradient norm bound `√(8 * M^2 + G_g^2)` for `doubleDualKernel D f g Ψ`. -/
def opdoDualGradBound (M G_g : ℝ) : ℝ := Real.sqrt (8 * M ^ 2 + G_g ^ 2)
theorem opdoDualGradBound_def (M G_g : ℝ) :
    opdoDualGradBound M G_g = Real.sqrt (8 * M ^ 2 + G_g ^ 2) := by unfold opdoDualGradBound; rfl
theorem opdoDualGradBound_nonneg (M G_g : ℝ) : 0 ≤ opdoDualGradBound M G_g := by
  rw [opdoDualGradBound_def]; exact Real.sqrt_nonneg _
theorem opdoDualGradBound_le {M G_g : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G_g) :
    opdoDualGradBound M G_g ≤ 3 * M + G_g := by
  rw [opdoDualGradBound_def]
  exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg M])).trans_eq (Real.sqrt_sq (by positivity))
theorem norm_sub_le_opdoDualRadius {E : Type*} [NormedAddCommGroup E] {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {q₁ q₂ : WithLp 2 (E × WithLp 2 (E × ℝ))}
    (hq₁ : q₁ ∈ doubleDualSet (2 * Γ)) (hq₂ : q₂ ∈ doubleDualSet (2 * Γ)) :
    ‖q₁ - q₂‖ ≤ opdoDualRadius Γ := by
  have h := norm_sub_le_of_mem_doubleDualSet (by positivity : 0 ≤ 2 * Γ) hq₁ hq₂
  rwa [show 4 + 5 * (2 * Γ) ^ 2 = 4 + 20 * Γ ^ 2 by ring, ← opdoDualRadius_def] at h
section HilbertOPDO
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Lipschitz continuity of `q ↦ doubleDualKernel D f g Ψ q` with constant
`opdoDualGradBound M G_g = √(8 * M^2 + G_g^2)`. -/
theorem lipschitzWith_doubleDualKernel_snd {D : Set E} (hD_ne : D.Nonempty) (f g : E → ℝ)
    {M G_g : ℝ} (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    (hbddf : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1))
    (hbddg : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1))
    {Ψ : E} (hΨ : ‖Ψ‖ ≤ M) :
    LipschitzWith (⟨opdoDualGradBound M G_g, opdoDualGradBound_nonneg M G_g⟩ : ℝ≥0)
      (fun q : WithLp 2 (E × WithLp 2 (E × ℝ)) ↦ doubleDualKernel D f g Ψ q) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  set da : E := q₁.fst - q₂.fst
  set db : E := q₁.snd.fst - q₂.snd.fst
  set dc : ℝ := q₁.snd.snd - q₂.snd.snd
  have hlin : ⟪q₁.fst + q₁.snd.fst, Ψ⟫_ℝ - ⟪q₂.fst + q₂.snd.fst, Ψ⟫_ℝ =
      ⟪da, Ψ⟫_ℝ + ⟪db, Ψ⟫_ℝ := by
    rw [← inner_sub_left, show (q₁.fst + q₁.snd.fst) - (q₂.fst + q₂.snd.fst) = da + db by
      dsimp only [da, db]; abel, inner_add_left]
  have hsub_eq : doubleDualKernel D f g Ψ q₁ - doubleDualKernel D f g Ψ q₂ =
      ⟪da, Ψ⟫_ℝ + ⟪db, Ψ⟫_ℝ - (restrictedConjugate D f q₁.fst - restrictedConjugate D f q₂.fst) -
        (perspConj D g q₁.snd.fst q₁.snd.snd - perspConj D g q₂.snd.fst q₂.snd.snd) := by
    simp only [doubleDualKernel_def]; linarith
  have h1 : |⟪da, Ψ⟫_ℝ| ≤ M * ‖da‖ := (abs_real_inner_le_norm da Ψ).trans
    (by linarith [mul_le_mul_of_nonneg_left hΨ (norm_nonneg da)])
  have h2 : |⟪db, Ψ⟫_ℝ| ≤ M * ‖db‖ := (abs_real_inner_le_norm db Ψ).trans
    (by linarith [mul_le_mul_of_nonneg_left hΨ (norm_nonneg db)])
  have h3 := abs_restrictedConjugate_sub_le hD_ne f hD_bd hbddf q₁.fst q₂.fst
  have h4 := abs_perspConj_sub_le hD_ne g hD_bd hg_bd hbddg q₁.snd.fst q₂.snd.fst
    q₁.snd.snd q₂.snd.snd
  have habs_tot : |doubleDualKernel D f g Ψ q₁ - doubleDualKernel D f g Ψ q₂| ≤
      2 * M * ‖da‖ + 2 * M * ‖db‖ + |G_g| * |dc| := by
    rw [hsub_eq]
    have htri1 := abs_sub (⟪da, Ψ⟫_ℝ + ⟪db, Ψ⟫_ℝ -
      (restrictedConjugate D f q₁.fst - restrictedConjugate D f q₂.fst))
      (perspConj D g q₁.snd.fst q₁.snd.snd - perspConj D g q₂.snd.fst q₂.snd.snd)
    have htri2 := abs_sub (⟪da, Ψ⟫_ℝ + ⟪db, Ψ⟫_ℝ)
      (restrictedConjugate D f q₁.fst - restrictedConjugate D f q₂.fst)
    linarith [abs_add_le ⟪da, Ψ⟫_ℝ ⟪db, Ψ⟫_ℝ,
      mul_le_mul_of_nonneg_right (le_abs_self G_g) (abs_nonneg dc)]
  have hnorm_sq : ‖q₁ - q₂‖ ^ 2 = ‖da‖ ^ 2 + ‖db‖ ^ 2 + dc ^ 2 := by
    have ha := WithLp.prod_norm_sq_eq_of_L2 (q₁ - q₂)
    have hb : ‖q₁.snd - q₂.snd‖ ^ 2 = ‖db‖ ^ 2 + dc ^ 2 := by
      simpa [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs, db, dc] using
        WithLp.prod_norm_sq_eq_of_L2 (q₁.snd - q₂.snd)
    rw [WithLp.sub_fst, WithLp.sub_snd, hb] at ha; dsimp only [da]; linarith
  have hcs_sq : (2 * M * ‖da‖ + 2 * M * ‖db‖ + |G_g| * |dc|) ^ 2 ≤
      (opdoDualGradBound M G_g * ‖q₁ - q₂‖) ^ 2 := by
    rw [mul_pow, opdoDualGradBound_def, Real.sq_sqrt (by positivity), hnorm_sq]
    nlinarith [sq_nonneg (‖da‖ - ‖db‖), sq_nonneg (2 * M * |dc| - |G_g| * ‖da‖),
      sq_nonneg (2 * M * |dc| - |G_g| * ‖db‖), sq_abs G_g, sq_abs dc]
  exact habs_tot.trans (show _ ≤ opdoDualGradBound M G_g * ‖q₁ - q₂‖ by
    nlinarith [mul_nonneg (opdoDualGradBound_nonneg M G_g) (norm_nonneg (q₁ - q₂)),
      sq_nonneg (2 * M * ‖da‖ + 2 * M * ‖db‖ + |G_g| * |dc| -
        opdoDualGradBound M G_g * ‖q₁ - q₂‖)])
section CompleteOPDO
variable [CompleteSpace E]
/-- Product-splitting formula for `metricProj (doubleDualSet Γ')`
(`alg:OPDO`, `main.tex:667-670`). -/
theorem metricProj_doubleDualSet_eq {Γ' : ℝ} (hΓ' : 0 ≤ Γ')
    (q : WithLp 2 (E × WithLp 2 (E × ℝ))) :
    Optimization.metricProj (doubleDualSet (E := E) Γ') q =
      WithLp.toLp 2 (Optimization.metricProj (Metric.closedBall (0 : E) 1) q.fst,
        Optimization.metricProj {p : WithLp 2 (E × ℝ) | ‖p.fst‖ ≤ p.snd ∧ 0 ≤ p.snd ∧ p.snd ≤ Γ'}
          q.snd) := by
  let S₂ : Set (WithLp 2 (E × ℝ)) := {p | ‖p.fst‖ ≤ p.snd ∧ 0 ≤ p.snd ∧ p.snd ≤ Γ'}
  have h1_ne : (Metric.closedBall (0 : E) 1).Nonempty := ⟨0, by simp⟩
  have h1_cl : IsClosed (Metric.closedBall (0 : E) 1) := Metric.isClosed_closedBall
  have h1_cv : Convex ℝ (Metric.closedBall (0 : E) 1) := convex_closedBall 0 1
  have h2_ne : S₂.Nonempty := ⟨0, by simp [S₂, hΓ']⟩
  have h2_cl : IsClosed S₂ := by
    have heq : S₂ = {p : WithLp 2 (E × ℝ) | ‖p.fst‖ ≤ p.snd} ∩
        ({p | 0 ≤ p.snd} ∩ {p | p.snd ≤ Γ'}) := by ext p; simp [S₂]
    rw [heq]
    have hc1 := continuous_norm.comp (WithLp.continuous_fst 2 E ℝ)
    have hc2 := WithLp.continuous_snd 2 E ℝ
    exact (isClosed_le hc1 hc2).inter
      ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const))
  have h2_cv : Convex ℝ S₂ := by
    rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [S₂, Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
      WithLp.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
    refine ⟨?_, add_nonneg (mul_nonneg ha hp₁.2.1) (mul_nonneg hb hp₂.2.1),
      by nlinarith [hp₁.2.2, hp₂.2.2]⟩
    have htri := norm_add_le (a • p₁.fst) (b • p₂.fst)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    nlinarith [hp₁.1, hp₂.1]
  have hp₁_mem := Optimization.metricProj_mem h1_ne h1_cl h1_cv q.fst
  have hp₂_mem := Optimization.metricProj_mem h2_ne h2_cl h2_cv q.snd
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_doubleDualSet hΓ') (isClosed_doubleDualSet Γ')
    (convex_doubleDualSet Γ')]
  refine ⟨mem_doubleDualSet_iff.2 ⟨mem_closedBall_zero_iff.1 hp₁_mem, hp₂_mem.1, hp₂_mem.2.1,
    hp₂_mem.2.2⟩, fun y hy ↦ ?_⟩
  rw [mem_doubleDualSet_iff] at hy; rw [WithLp.prod_inner_apply]
  exact add_nonpos
    (Optimization.inner_sub_metricProj_le_zero h1_ne h1_cl h1_cv q.fst
      (mem_closedBall_zero_iff.2 hy.1))
    (Optimization.inner_sub_metricProj_le_zero h2_ne h2_cl h2_cv q.snd
      ⟨hy.2.1, hy.2.2.1, hy.2.2.2⟩)
/-- Repaired VPDPO dual trajectory (`alg:OPDO`, `main.tex:665-671`) on `doubleDualSet (2 * Γ)`. -/
def IsOPDODualTraj (D : Set E) (f g : E → ℝ) (Γ : ℝ) (T : ℕ) (η : ℕ → ℝ) (Ψ : ℕ → E)
    (q u : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ))) : Prop :=
  IsOnlineProjAscentTraj (doubleDualSet (E := E) (2 * Γ)) T
    (fun t ↦ doubleDualKernel D f g (Ψ t)) η q u
theorem isOPDODualTraj_def (D : Set E) (f g : E → ℝ) (Γ : ℝ) (T : ℕ) (η : ℕ → ℝ) (Ψ : ℕ → E)
    (q u : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ))) :
    IsOPDODualTraj D f g Γ T η Ψ q u =
      IsOnlineProjAscentTraj (doubleDualSet (E := E) (2 * Γ)) T
        (fun t ↦ doubleDualKernel D f g (Ψ t)) η q u := by unfold IsOPDODualTraj; rfl
@[simp] theorem isOPDODualTraj_iff {D : Set E} {f g : E → ℝ} {Γ : ℝ} {T : ℕ} {η : ℕ → ℝ}
    {Ψ : ℕ → E} {q u : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ))} :
    IsOPDODualTraj D f g Γ T η Ψ q u ↔
      q 0 ∈ doubleDualSet (2 * Γ) ∧
      (∀ t < T, u t ∈ hilbertSupergrad (doubleDualKernel D f g (Ψ t)) (q t)) ∧
      ∀ t < T, q (t + 1) = projAscentStep (doubleDualSet (2 * Γ)) (η t) (u t) (q t) := by
  rw [isOPDODualTraj_def, isOnlineProjAscentTraj_iff]
/-- Existence and norm bound of supergradients along any VPDPO dual step. -/
theorem norm_supergrad_doubleDualKernel_le {D : Set E} (hD_ne : D.Nonempty) (f g : E → ℝ)
    {M G_g : ℝ} (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    (hbddf : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1))
    (hbddg : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1))
    {Ψ : E} (hΨ : ‖Ψ‖ ≤ M) (q : WithLp 2 (E × WithLp 2 (E × ℝ))) :
    (hilbertSupergrad (doubleDualKernel D f g Ψ) q).Nonempty ∧
      ∀ u ∈ hilbertSupergrad (doubleDualKernel D f g Ψ) q, ‖u‖ ≤ opdoDualGradBound M G_g := by
  have hlip := lipschitzWith_doubleDualKernel_snd hD_ne f g hD_bd hg_bd hbddf hbddg hΨ
  exact ⟨nonempty_hilbertSupergrad_of_concave
    (concaveOn_doubleDualKernel_snd hD_ne f g hbddf hbddg Ψ) hlip.continuous.continuousAt,
    fun u hu ↦ norm_le_of_mem_hilbertSupergrad hlip hu⟩
/-- Constructive VPDPO dual runner starting at `q₀` (`alg:OPDO`, `main.tex:665-671`). -/
def opdoDualRun (D : Set E) (f g : E → ℝ) (Γ : ℝ) (η : ℕ → ℝ) (Ψ : ℕ → E)
    (q₀ : WithLp 2 (E × WithLp 2 (E × ℝ))) : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ))
  | 0 => q₀
  | t + 1 =>
    let qt := opdoDualRun D f g Γ η Ψ q₀ t
    projAscentStep (doubleDualSet (2 * Γ)) (η t)
      (supergradChoice (doubleDualKernel D f g (Ψ t)) qt) qt
@[simp] theorem opdoDualRun_zero (D : Set E) (f g : E → ℝ) (Γ : ℝ) (η : ℕ → ℝ) (Ψ : ℕ → E)
    (q₀ : WithLp 2 (E × WithLp 2 (E × ℝ))) : opdoDualRun D f g Γ η Ψ q₀ 0 = q₀ := by
  unfold opdoDualRun; rfl
theorem opdoDualRun_succ (D : Set E) (f g : E → ℝ) (Γ : ℝ) (η : ℕ → ℝ) (Ψ : ℕ → E)
    (q₀ : WithLp 2 (E × WithLp 2 (E × ℝ))) (t : ℕ) :
    opdoDualRun D f g Γ η Ψ q₀ (t + 1) =
      projAscentStep (doubleDualSet (2 * Γ)) (η t)
        (supergradChoice (doubleDualKernel D f g (Ψ t)) (opdoDualRun D f g Γ η Ψ q₀ t))
        (opdoDualRun D f g Γ η Ψ q₀ t) := by rw [opdoDualRun]
/-- Constructive inhabitation of `IsOPDODualTraj` from any `q₀ ∈ doubleDualSet (2 * Γ)`. -/
theorem exists_isOPDODualTraj_opdoDualRun {D : Set E} (hD_ne : D.Nonempty) (f g : E → ℝ)
    {M G_g Γ : ℝ} (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    (hbddf : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1))
    (hbddg : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1))
    (T : ℕ) (η : ℕ → ℝ) (Ψ : ℕ → E)
    {q₀ : WithLp 2 (E × WithLp 2 (E × ℝ))} (hq₀ : q₀ ∈ doubleDualSet (2 * Γ)) :
    ∃ u : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ)),
      IsOPDODualTraj D f g Γ T η Ψ (opdoDualRun D f g Γ η Ψ q₀) u := by
  obtain ⟨x₀, hx₀⟩ := hD_ne
  have hM : 0 ≤ M := (norm_nonneg x₀).trans (hD_bd x₀ hx₀)
  let q := opdoDualRun D f g Γ η Ψ q₀
  refine ⟨fun t ↦ supergradChoice (doubleDualKernel D f g (Ψ t)) (q t),
    isOPDODualTraj_iff.2 ⟨hq₀, fun t _ ↦ supergradChoice_mem
      (concaveOn_doubleDualKernel_snd ⟨x₀, hx₀⟩ f g hbddf hbddg (Ψ t))
      (continuous_doubleDualKernel_snd ⟨x₀, hx₀⟩ f g hM hD_bd hg_bd hbddf hbddg (Ψ t)) (q t),
      fun t _ ↦ opdoDualRun_succ D f g Γ η Ψ q₀ t⟩⟩
/-- **Repaired Coupling Lemma (`lem:couple-lemma`, `main.tex:753-760, 1036-1055`)**. -/
theorem opdo_couple_ineq {D : Set E} (hD_conv : Convex ℝ D) {f g : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g)
    {M G_g Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    {T : ℕ} (hT : 0 < T) {Ψ : ℕ → E} (hΨ_mem : ∀ t < T, Ψ t ∈ D)
    {q u : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ))}
    (htraj : IsOPDODualTraj D f g Γ T
      (fun _ ↦ opdoDualRadius Γ / (opdoDualGradBound M G_g * Real.sqrt T)) Ψ q u)
    {ΨStar : E} (hΨStar_D : ΨStar ∈ D) (hg_ΨStar : g ΨStar ≤ 0)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_le : γ ≤ 2 * Γ) :
    let ΨHat : E := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, Ψ t
    (T : ℝ) * (f ΨHat - f ΨStar + γ * g ΨHat) ≤
      (∑ t ∈ Finset.range T, ⟪(q t).fst + (q t).snd.fst, Ψ t - ΨStar⟫_ℝ) +
        opdoDualRadius Γ * opdoDualGradBound M G_g * Real.sqrt T := by
  intro ΨHat
  have hD_ne : D.Nonempty := ⟨ΨStar, hΨStar_D⟩
  have hbddf := bddAbove_restrictedConjugate_of_lipschitz f hf_lip hD_bd
  have hbddg := bddAbove_perspConj_of_lipschitz g hg_lip hD_bd
  have hΨHat_D : ΨHat ∈ D := by
    rw [show ΨHat = ∑ t ∈ Finset.range T, ((T : ℝ)⁻¹) • Ψ t from Finset.smul_sum]
    refine hD_conv.sum_mem (fun _ _ ↦ by positivity) ?_
      (fun t ht ↦ hΨ_mem t (Finset.mem_range.1 ht))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hT.ne')]
  obtain ⟨⟨αStar, hα_ball, _, _, hα_eq⟩, _⟩ :=
    fenchel_representation_of_convex_lipschitz hf_conv hf_lip hΨHat_D hbddf
  obtain ⟨⟨βStar, _, _, hγβ_ball, _, hβ_eq⟩, _⟩ :=
    persp_representation_of_convex_lipschitz hg_conv hg_lip hΨHat_D hγ_nn (hbddg · γ)
  let qRef := dualTriple αStar (γ • βStar) γ
  have hqRef_mem : qRef ∈ doubleDualSet (E := E) (2 * Γ) := mem_doubleDualSet_iff.2 (by
    dsimp only [qRef]; rw [dualTriple_fst, dualTriple_snd_fst, dualTriple_snd_snd]
    exact ⟨mem_closedBall_zero_iff.1 hα_ball, mem_closedBall_zero_iff.1 hγβ_ball, hγ_nn, hγ_le⟩)
  have hsum_ref : ∑ t ∈ Finset.range T, doubleDualKernel D f g (Ψ t) qRef =
      (T : ℝ) * (f ΨHat + γ * g ΨHat) := by
    dsimp only [qRef]
    simp only [doubleDualKernel_def, dualTriple_fst, dualTriple_snd_fst, dualTriple_snd_snd]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← inner_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hsum_Ψ : ∑ t ∈ Finset.range T, Ψ t = (T : ℝ) • ΨHat := by
      dsimp only [ΨHat]; rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hT.ne'), one_smul]
    rw [hsum_Ψ, real_inner_smul_right, inner_add_left]
    linear_combination (T : ℝ) * hα_eq + (T : ℝ) * hβ_eq
  have hq_mem := htraj.mem_of_le (isClosed_doubleDualSet _) (convex_doubleDualSet _)
  have hu_bd : ∀ t < T, ‖u t‖ ≤ opdoDualGradBound M G_g := fun t ht ↦
    (norm_supergrad_doubleDualKernel_le hD_ne f g hD_bd hg_bd hbddf hbddg
      (hD_bd (Ψ t) (hΨ_mem t ht)) (q t)).2 (u t) (htraj.2.1 t ht)
  have hreg := online_proj_ascent_regret_opt_const hqRef_mem (opdoDualRadius_nonneg Γ)
    (opdoDualGradBound_nonneg M G_g) htraj
    (norm_sub_le_opdoDualRadius hΓ (hq_mem 0 (Nat.zero_le T)) hqRef_mem) hu_bd
  have hterm_le : ∀ t ∈ Finset.range T,
      doubleDualKernel D f g (Ψ t) (q t) - f ΨStar ≤
        ⟪(q t).fst + (q t).snd.fst, Ψ t - ΨStar⟫_ℝ := fun t ht ↦ by
    have hqt := mem_doubleDualSet_iff.1 (hq_mem t (Nat.le_of_lt (Finset.mem_range.1 ht)))
    have h1 := le_restrictedConjugate hΨStar_D (hbddf (q t).fst)
    have h2 := le_perspConj hΨStar_D (hbddg (q t).snd.fst (q t).snd.snd)
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hqt.2.2.1 hg_ΨStar
    rw [doubleDualKernel_def, inner_sub_right, inner_add_left, inner_add_left]; linarith
  have hsum_le : (∑ t ∈ Finset.range T, doubleDualKernel D f g (Ψ t) (q t)) - (T : ℝ) * f ΨStar ≤
      ∑ t ∈ Finset.range T, ⟪(q t).fst + (q t).snd.fst, Ψ t - ΨStar⟫_ℝ := by
    have h := Finset.sum_le_sum hterm_le
    rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith
/-- **Proxy Regret Bound (`lem:spurious-bound` (1), `lem:error-bound` `eq:reg-bound`)**. -/
theorem opdo_regret_proxy_le {D : Set E} (hD_conv : Convex ℝ D) {f g : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g)
    {M G_g Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    {T : ℕ} (hT : 0 < T) {Ψ : ℕ → E} (hΨ_mem : ∀ t < T, Ψ t ∈ D)
    {q u : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ))}
    (htraj : IsOPDODualTraj D f g Γ T
      (fun _ ↦ opdoDualRadius Γ / (opdoDualGradBound M G_g * Real.sqrt T)) Ψ q u)
    {ΨStar : E} (hΨStar_D : ΨStar ∈ D) (hg_ΨStar : g ΨStar ≤ 0)
    (hopt : ∑ t ∈ Finset.range T, ⟪(q t).fst + (q t).snd.fst, Ψ t - ΨStar⟫_ℝ ≤ 0) :
    (T : ℝ) * (f ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, Ψ t) - f ΨStar) ≤
      opdoDualRadius Γ * opdoDualGradBound M G_g * Real.sqrt T := by
  have hc := opdo_couple_ineq hD_conv hf_conv hf_lip hg_conv hg_lip hΓ hD_bd hg_bd hT hΨ_mem
    htraj hΨStar_D hg_ΨStar le_rfl (by positivity : (0 : ℝ) ≤ 2 * Γ)
  dsimp only at hc; linarith
/-- **Conditional Proxy Violation Bound (`lem:spurious-bound` (2), `lem:error-bound`)**:
when `ΨHat ∈ V` and `(ΨStar, γStar)` is a saddle point on `V` with `γStar ≤ Γ` (`0 < Γ`). -/
theorem opdo_violation_proxy_le_of_mem {D V : Set E} (hD_conv : Convex ℝ D) {f g : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g)
    {M G_g Γ : ℝ} (hΓ_pos : 0 < Γ)
    (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    {T : ℕ} (hT : 0 < T) {Ψ : ℕ → E} (hΨ_mem : ∀ t < T, Ψ t ∈ D)
    {q u : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ))}
    (htraj : IsOPDODualTraj D f g Γ T
      (fun _ ↦ opdoDualRadius Γ / (opdoDualGradBound M G_g * Real.sqrt T)) Ψ q u)
    {ΨStar : E} {γStar : ℝ} (hΨStar_D : ΨStar ∈ D)
    (hsad : TauCeti.IsLagrangianSaddleOn V f (fun _ : Fin 1 ↦ g) ΨStar (fun _ ↦ γStar))
    (hγStar : γStar ≤ Γ)
    (hΨHat_V : ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, Ψ t) ∈ V)
    (hopt : ∑ t ∈ Finset.range T, ⟪(q t).fst + (q t).snd.fst, Ψ t - ΨStar⟫_ℝ ≤ 0) :
    (T : ℝ) * g ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, Ψ t) ≤
      opdoDualRadius Γ * opdoDualGradBound M G_g * Real.sqrt T / Γ := by
  set ΨHat : E := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, Ψ t
  have hg_ΨStar := (TauCeti.mem_ineqFeasibleSet_iff.1
    (TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad).1).2 0
  have hc := opdo_couple_ineq hD_conv hf_conv hf_lip hg_conv hg_lip hΓ_pos.le hD_bd hg_bd hT
    hΨ_mem htraj hΨStar_D hg_ΨStar (by positivity : 0 ≤ 2 * Γ) le_rfl
  dsimp only at hc
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  set B_reg : ℝ := opdoDualRadius Γ * opdoDualGradBound M G_g * Real.sqrt T
  have hB_nn := mul_nonneg (mul_nonneg (opdoDualRadius_nonneg Γ) (opdoDualGradBound_nonneg M G_g))
    (Real.sqrt_nonneg T)
  have hdiv : f ΨHat - f ΨStar + (2 * Γ) * g ΨHat ≤ B_reg / T := by
    rw [le_div_iff₀ hT_pos, mul_comm]; linarith
  have hvio := c2mdp_violation_le_of_saddle hsad (by positivity : 0 < 2 * Γ)
    (by linarith : 2 * γStar ≤ 2 * Γ) hΨHat_V (div_nonneg hB_nn hT_pos.le) hdiv
  rw [le_div_iff₀ hΓ_pos]
  rw [show 2 * (B_reg / T) / (2 * Γ) = B_reg / (T * Γ) by field_simp [hT_pos.ne', hΓ_pos.ne'],
    le_div_iff₀ (mul_pos hT_pos hΓ_pos)] at hvio
  linarith
/-- **True Policy Regret and Violation Bound (`thm:main-thm` / `thm:main-thm-lowrank` bridge)**:
for ANY true reachable embedding `ΨPolicy ∈ V` (`Ψ^{π̂}`, without requiring `ΨHat ∈ V`), when
`T * ‖ΨPolicy - ΨHat‖ ≤ Δ_est` and `γStar ≤ Γ` (`0 < Γ`). -/
theorem opdo_regret_and_violation_of_proxy_dist {D V : Set E} (hD_conv : Convex ℝ D) {f g : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g)
    {M G_g Γ Δ_est : ℝ} (hΓ_pos : 0 < Γ) (hΔ_nn : 0 ≤ Δ_est)
    (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    {T : ℕ} (hT : 0 < T) {Ψ : ℕ → E} (hΨ_mem : ∀ t < T, Ψ t ∈ D)
    {q u : ℕ → WithLp 2 (E × WithLp 2 (E × ℝ))}
    (htraj : IsOPDODualTraj D f g Γ T
      (fun _ ↦ opdoDualRadius Γ / (opdoDualGradBound M G_g * Real.sqrt T)) Ψ q u)
    {ΨStar ΨPolicy : E} {γStar : ℝ} (hΨStar_D : ΨStar ∈ D) (hΨPolicy_V : ΨPolicy ∈ V)
    (hsad : TauCeti.IsLagrangianSaddleOn V f (fun _ : Fin 1 ↦ g) ΨStar (fun _ ↦ γStar))
    (hγStar : γStar ≤ Γ)
    (hopt : ∑ t ∈ Finset.range T, ⟪(q t).fst + (q t).snd.fst, Ψ t - ΨStar⟫_ℝ ≤ 0)
    (hest : (T : ℝ) * ‖ΨPolicy - (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, Ψ t‖ ≤ Δ_est) :
    (T : ℝ) * (f ΨPolicy - f ΨStar) ≤
        Δ_est + opdoDualRadius Γ * opdoDualGradBound M G_g * Real.sqrt T ∧
      (T : ℝ) * g ΨPolicy ≤
        ((1 + 2 * Γ) * Δ_est + opdoDualRadius Γ * opdoDualGradBound M G_g * Real.sqrt T) / Γ := by
  set ΨHat : E := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, Ψ t
  have hg_ΨStar := (TauCeti.mem_ineqFeasibleSet_iff.1
    (TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad).1).2 0
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hf_diff : f ΨPolicy - f ΨHat ≤ ‖ΨPolicy - ΨHat‖ := (le_abs_self _).trans
    (by simpa [Real.dist_eq, dist_eq_norm] using hf_lip.dist_le_mul ΨPolicy ΨHat)
  have hg_diff : g ΨPolicy - g ΨHat ≤ ‖ΨPolicy - ΨHat‖ := (le_abs_self _).trans
    (by simpa [Real.dist_eq, dist_eq_norm] using hg_lip.dist_le_mul ΨPolicy ΨHat)
  have hreg_proxy := opdo_regret_proxy_le hD_conv hf_conv hf_lip hg_conv hg_lip hΓ_pos.le
    hD_bd hg_bd hT hΨ_mem htraj hΨStar_D hg_ΨStar hopt
  have hreg_pol : (T : ℝ) * (f ΨPolicy - f ΨStar) ≤
      Δ_est + opdoDualRadius Γ * opdoDualGradBound M G_g * Real.sqrt T := by
    linarith [mul_le_mul_of_nonneg_left hf_diff hT_pos.le]
  have hc := opdo_couple_ineq hD_conv hf_conv hf_lip hg_conv hg_lip hΓ_pos.le hD_bd hg_bd hT
    hΨ_mem htraj hΨStar_D hg_ΨStar (by positivity : 0 ≤ 2 * Γ) le_rfl
  dsimp only at hc
  set B_tot : ℝ := (1 + 2 * Γ) * Δ_est + opdoDualRadius Γ * opdoDualGradBound M G_g * Real.sqrt T
  have hB_nn : 0 ≤ B_tot := add_nonneg (mul_nonneg (by positivity) hΔ_nn)
    (mul_nonneg (mul_nonneg (opdoDualRadius_nonneg Γ) (opdoDualGradBound_nonneg M G_g))
      (Real.sqrt_nonneg T))
  have hc_pol : (T : ℝ) * (f ΨPolicy - f ΨStar + (2 * Γ) * g ΨPolicy) ≤ B_tot := by
    have hmul_f := mul_le_mul_of_nonneg_left hf_diff hT_pos.le
    have hmul_g := mul_le_mul_of_nonneg_left hg_diff
      (mul_nonneg hT_pos.le (by positivity : 0 ≤ 2 * Γ))
    have hm := mul_le_mul_of_nonneg_left hest (by positivity : 0 ≤ 2 * Γ)
    linarith
  have hvio := c2mdp_violation_le_of_saddle hsad (by positivity : 0 < 2 * Γ)
    (by linarith : 2 * γStar ≤ 2 * Γ) hΨPolicy_V (div_nonneg hB_nn hT_pos.le)
    (by rw [le_div_iff₀ hT_pos, mul_comm]; exact hc_pol)
  rw [show 2 * (B_tot / T) / (2 * Γ) = B_tot / (T * Γ) by field_simp [hT_pos.ne', hΓ_pos.ne'],
    le_div_iff₀ (mul_pos hT_pos hΓ_pos)] at hvio
  refine ⟨hreg_pol, ?_⟩; rw [le_div_iff₀ hΓ_pos]; linarith
end CompleteOPDO
end HilbertOPDO
end OPDODualAnalysis

end Papers.arxiv_2402_10810
