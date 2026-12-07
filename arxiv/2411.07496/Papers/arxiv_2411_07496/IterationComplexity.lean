module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_07496.IterateBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2411_07496.ComplexityChainRule
import Papers.arxiv_2411_07496.DinkelbachConvergence
import Papers.arxiv_2411_07496.MajorizationAndTrajectories
import Papers.arxiv_2411_07496.QuadraticConvergence
import Papers.arxiv_2411_07496.SubdiffCalculus

/-!
# Iteration Complexity, Pointwise Counterexample, and Joint Non-Vacuity (`arXiv:2411.07496v2`)

Ergodic and best-iterate `O(T^{-p}) + O(T^{(p-1)/2})` criticality rates, `p = 1 / 3`
`O(T^{-1/3})` rate, and `O(1 / ε^3)` `IsEpsCriticalPoint` iteration complexity for both
`FADMM-D` and `FADMM-Q`, together with a trajectory-level counterexample refuting the literal
pointwise `t = 1` wording in Theorem 6.3 and a non-degenerate joint non-vacuity
witness on `EuclideanSpace ℝ (Fin 2)` for Ganzhao Yuan, *ADMM for Structured Fractional
Minimization* (`arXiv:2411.07496v2`).

## Main declarations

* `Papers.arxiv_2411_07496.fadmmYCheck`: companion unsmoothed proximal point `y̌^{t+1}` along
  the trajectory.
* `Papers.arxiv_2411_07496.theorem_complexity_D`: ergodic and best-iterate iteration complexity
  for `FADMM-D` (Theorem 6.3, Parts (a) and (c)).
* `Papers.arxiv_2411_07496.theorem_complexity_Q`: ergodic and best-iterate iteration complexity
  for `FADMM-Q` (Theorem 6.3, Parts (b) and (c)).
* `Papers.arxiv_2411_07496.theorem_complexity_pointwise_counterexample`: genuine trajectory
  satisfying all standing hypotheses for both `FADMM-D` and `FADMM-Q` with `critResidual ≥ 1 / 8`
  at `t = 1`.
* `Papers.arxiv_2411_07496.intended_domain_joint_nonvacuity`: non-degenerate instantiation on
  `EuclideanSpace ℝ (Fin 2)` jointly satisfying all standing hypotheses and both algorithm
  trajectories (`FADMM-D` and `FADMM-Q`).

## Source correspondence

Read against `main.tex` (`arXiv:2411.07496v2`):
* `main.tex:687–689` (Theorem 6.3).
* `main.tex:1958–2105` (Appendix F, proof of Theorem 6.3).

## Formalization notes

* Theorem 6.3 (`main.tex:687–689`) writes free `t` in `Crit(W^t) ≤ ...` rather
  than `(1/T) ∑_{t=1}^T Crit(W^t)` and `∃ 1 ≤ t_bar ≤ T, Crit(W^{t_bar}) ≤ ...` as proved in
  Appendix F (`main.tex:2093–2105`); refuted at `t = 1` by
  `theorem_complexity_pointwise_counterexample` and proved in ergodic / best-iterate form in
  `theorem_complexity_D` and `theorem_complexity_Q`. See `Papers/arxiv_2411_07496/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07496

open Filter Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Gradient

/-- Companion nonsmooth proximal point `y̌^{t+1} = Prox(b^t; h, μ^t + 1 / β^t)` along an `FADMM`
trajectory (Algorithm 1, Step S5). -/
def fadmmYCheck {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X →L[ℝ] Y) (h : Y → ℝ) (β₀ ξ p χ : ℝ) (x : ℕ → X) (y z : ℕ → Y) (t : ℕ) : Y :=
  yProxCheck h (yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t))
    (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)

theorem fadmmYCheck_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X →L[ℝ] Y) (h : Y → ℝ) (β₀ ξ p χ : ℝ) (x : ℕ → X) (y z : ℕ → Y) (t : ℕ) :
    fadmmYCheck A h β₀ ξ p χ x y z t =
      yProxCheck h (yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t))
        (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) := by
  rfl

/-! ### Shared Ergodic-to-Complexity Reduction (Appendix F, Theorem 6.3 Part (c)) -/

section ComplexityEngine

private lemma sum_Icc_two_shift (F : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 2 T, F (t - 1) = ∑ s ∈ Finset.Icc 1 (T - 1), F s := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [show k + 1 + 1 - 1 = k + 1 by omega, Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 2),
      ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp

private lemma sum_Icc_one_split (F : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, F t = F 1 + ∑ t ∈ Finset.Icc 2 T, F t := by
  have hsplit : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]

private lemma complexity_of_step_and_ergodic_bounds {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {C_h C_d β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    {C_step C_conv : ℝ}
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hCd : 0 ≤ C_d) (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1)))
    (hCstep : 0 ≤ C_step) (hCconv : 0 ≤ C_conv)
    (hstep : ∀ t : ℕ, 1 ≤ t →
      x (t + 1) ∈ effDom δ ∧
      (realSubdiff h (fadmmYCheck A h β₀ ξ p χ x y z t)).Nonempty ∧
      (critStationaritySet f δ g A h d (x (t + 1)) (x t) (y t) (z (t + 1))).Nonempty ∧
      critResidual f δ g A h d (x (t + 1)) (x t)
          (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤
        C_step * stepNormResidual A x y (penaltySeq β₀ ξ p) t +
          (1 + ξ) * ‖A‖ * (penaltySeq β₀ ξ p (t - 1) * ‖A (x t) - y t‖) +
          complexityInvConst C_d C_h ξ χ d_low (dualBound (z 0) C_h) / penaltySeq β₀ ξ p t)
    (herg : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ≤
        C_conv * (T : ℝ) ^ ((p - 1) / 2)) :
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        critResidual f δ g A h d (x (t + 1)) (x t)
          (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤
        C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2) ∧
      ∃ t_bar ∈ Finset.Icc 1 T,
        IsEpsCriticalPoint f δ g A h d
          (C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2))
          (x (t_bar + 1)) (x t_bar)
          (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) ∧
    (p = 1 / 3 → ∃ C > 0,
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          critResidual f δ g A h d (x (t + 1)) (x t)
            (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤
          C * (T : ℝ) ^ (-(1 / 3 : ℝ)) ∧
        ∃ t_bar ∈ Finset.Icc 1 T,
          IsEpsCriticalPoint f δ g A h d (C * (T : ℝ) ^ (-(1 / 3 : ℝ)))
            (x (t_bar + 1)) (x t_bar)
            (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) ∧
      ∃ C₃ > 0, ∀ ε > 0, ∀ T : ℕ, C₃ / ε ^ 3 ≤ (T : ℝ) →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          critResidual f δ g A h d (x (t + 1)) (x t)
            (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤ ε ∧
        ∃ t_bar ∈ Finset.Icc 1 T,
          IsEpsCriticalPoint f δ g A h d ε
            (x (t_bar + 1)) (x t_bar)
            (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  set z_up := dualBound (z 0) C_h
  have hzu_nn : 0 ≤ z_up :=
    (norm_nonneg (z 0)).trans (by dsimp [z_up]; rw [dualBound_def]; exact le_max_left _ _)
  set C_inv := complexityInvConst C_d C_h ξ χ d_low z_up
  have hCinv : 0 ≤ C_inv := complexityInvConst_nonneg hCd hC hsc.1.le hχ.le hbd'.1 z_up
  set C₁ : ℝ := C_inv / (β₀ * ξ * (1 - p)) + 1
  set C₂ : ℝ := (C_step + (1 + ξ) * ‖A‖) * C_conv + (1 + ξ) * ‖A‖ * (2 * z_up) + 1
  have hC₁_pos : 0 < C₁ := by
    have hden : 0 < β₀ * ξ * (1 - p) := mul_pos (mul_pos hβ₀ hsc.1) (sub_pos.2 hsc.2.2.1.2)
    dsimp [C₁]; exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (div_nonneg hCinv hden.le))
  have hC₂_pos : 0 < C₂ := by
    have ha : 0 ≤ (C_step + (1 + ξ) * ‖A‖) * C_conv := by have := hsc.1; positivity
    have hb : 0 ≤ (1 + ξ) * ‖A‖ * (2 * z_up) := by have := hsc.1; positivity
    dsimp [C₂]; linarith
  have hpick : ∀ T : ℕ, 1 ≤ T → ∀ B : ℝ,
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        critResidual f δ g A h d (x (t + 1)) (x t)
          (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤ B) →
      ∃ t_bar ∈ Finset.Icc 1 T,
        IsEpsCriticalPoint f δ g A h d B (x (t_bar + 1)) (x t_bar)
          (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar) := by
    intro T hT B havg
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hex : ∃ t_bar ∈ Finset.Icc 1 T,
        critResidual f δ g A h d (x (t_bar + 1)) (x t_bar)
          (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar) ≤ B := by
      by_contra hnone; push Not at hnone
      have hlt := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩ hnone
      have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by
        exact_mod_cast (show (Finset.Icc 1 T).card = T by rw [Nat.card_Icc]; omega)
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← lt_div_iff₀' hT_pos] at hlt
      rw [one_div_mul_eq_div] at havg; linarith
    rcases hex with ⟨t_bar, ht_mem, hres_le⟩
    have ht1 : 1 ≤ t_bar := (Finset.mem_Icc.1 ht_mem).1
    obtain ⟨hx_next, hy_ne, hst_ne, _⟩ := hstep t_bar ht1
    refine ⟨t_bar, ht_mem, ?_⟩
    rw [isEpsCriticalPoint_def]
    exact ⟨hx_next, (hbd'.2.2 t_bar).1, hy_ne, hst_ne, hres_le⟩
  have hmain : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        critResidual f δ g A h d (x (t + 1)) (x t)
          (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤
        C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2) ∧
      ∃ t_bar ∈ Finset.Icc 1 T,
        IsEpsCriticalPoint f δ g A h d
          (C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2))
          (x (t_bar + 1)) (x t_bar)
          (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar) := by
    intro T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    set R := fun t ↦ critResidual f δ g A h d (x (t + 1)) (x t)
      (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t)
    set E := stepNormResidual A x y (penaltySeq β₀ ξ p)
    set F_res := fun t ↦ penaltySeq β₀ ξ p (t - 1) * ‖A (x t) - y t‖
    have hsum_step : ∑ t ∈ Finset.Icc 1 T, R t ≤
        C_step * ∑ t ∈ Finset.Icc 1 T, E t +
          (1 + ξ) * ‖A‖ * ∑ t ∈ Finset.Icc 1 T, F_res t +
          C_inv * ∑ t ∈ Finset.Icc 1 T, (penaltySeq β₀ ξ p t)⁻¹ := by
      have h1 : ∑ t ∈ Finset.Icc 1 T, R t ≤ ∑ t ∈ Finset.Icc 1 T, (C_step * E t +
          (1 + ξ) * ‖A‖ * F_res t + C_inv / penaltySeq β₀ ξ p t) :=
        Finset.sum_le_sum fun t ht ↦ (hstep t (Finset.mem_Icc.1 ht).1).2.2.2
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv] at h1
      exact h1
    have hE_nn (s : ℕ) : 0 ≤ E s := by
      dsimp [E]; rw [stepNormResidual_def]; have := penaltySeq_pos hβ₀ hsc.1.le p s; positivity
    have hfeas1 : F_res 1 ≤ 2 * z_up := by
      dsimp [F_res]
      exact penaltySeq_zero_mul_norm_feasibility_le hconv_h hC hlip hsched hβ₀ hy_min hz_upd
    have hfeas2 : ∑ t ∈ Finset.Icc 2 T, F_res t ≤ ∑ s ∈ Finset.Icc 1 T, E s := by
      have hle : ∑ t ∈ Finset.Icc 2 T, F_res t ≤ ∑ t ∈ Finset.Icc 2 T, E (t - 1) :=
        Finset.sum_le_sum fun t ht ↦ penaltySeq_pred_mul_norm_feasibility_le_stepNormResidual A x y
          hβ₀.le hsc.1.le (Finset.mem_Icc.1 ht).1
      rw [sum_Icc_two_shift E hT] at hle
      exact hle.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.sub_le T 1)) fun s _ _ ↦ hE_nn s)
    have hfeas_all : ∑ t ∈ Finset.Icc 1 T, F_res t ≤ 2 * z_up + ∑ s ∈ Finset.Icc 1 T, E s := by
      rw [sum_Icc_one_split F_res hT]; exact add_le_add hfeas1 hfeas2
    have hinv_sum : ∑ t ∈ Finset.Icc 1 T, (penaltySeq β₀ ξ p t)⁻¹ ≤
        (β₀ * ξ)⁻¹ * ((T : ℝ) ^ (1 - p) / (1 - p)) := by
      have hpt : ∀ t ∈ Finset.Icc 1 T,
          (penaltySeq β₀ ξ p t)⁻¹ ≤ (β₀ * ξ)⁻¹ * (1 / (t : ℝ) ^ p) := by
        intro t ht
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1
        have htp : 0 < (t : ℝ) ^ p := Real.rpow_pos_of_pos ht_pos p
        have hden : β₀ * ξ * (t : ℝ) ^ p ≤ penaltySeq β₀ ξ p t := by
          rw [penaltySeq_def]; linarith [mul_nonneg hβ₀.le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact ((inv_anti₀ (mul_pos (mul_pos hβ₀ hsc.1) htp) hden).trans_eq (by
          rw [one_div, mul_inv]))
      calc ∑ t ∈ Finset.Icc 1 T, (penaltySeq β₀ ξ p t)⁻¹
          ≤ ∑ t ∈ Finset.Icc 1 T, (β₀ * ξ)⁻¹ * (1 / (t : ℝ) ^ p) := Finset.sum_le_sum hpt
        _ = (β₀ * ξ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ p := (Finset.mul_sum _ _ _).symm
        _ ≤ (β₀ * ξ)⁻¹ * ((T : ℝ) ^ (1 - p) / (1 - p)) :=
            mul_le_mul_of_nonneg_left (lemma_lp_bounds_2 hT hsc.2.2.1).2
              (by have := hsc.1; positivity)
    have hcomb : ∑ t ∈ Finset.Icc 1 T, R t ≤
        (C_step + (1 + ξ) * ‖A‖) * ∑ t ∈ Finset.Icc 1 T, E t +
          (1 + ξ) * ‖A‖ * (2 * z_up) +
          (C_inv / (β₀ * ξ * (1 - p))) * (T : ℝ) ^ (1 - p) := by
      have hm1 := mul_le_mul_of_nonneg_left hfeas_all
        (by have := hsc.1; positivity : 0 ≤ (1 + ξ) * ‖A‖)
      have hm2 := mul_le_mul_of_nonneg_left hinv_sum hCinv
      have heq : C_inv * ((β₀ * ξ)⁻¹ * ((T : ℝ) ^ (1 - p) / (1 - p))) =
          (C_inv / (β₀ * ξ * (1 - p))) * (T : ℝ) ^ (1 - p) := by
        field_simp [hβ₀.ne', hsc.1.ne', sub_ne_zero.2 hsc.2.2.1.2.ne']
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (T : ℝ))
    have hT_rpow1 : (1 / (T : ℝ)) * (T : ℝ) ^ (1 - p) = (T : ℝ) ^ (-p) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hT_pos]; congr 1; ring
    have hT_rpow2 : (1 / (T : ℝ)) ≤ (T : ℝ) ^ ((p - 1) / 2) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith [hsc.2.2.1.1])
    have h1 : (1 / (T : ℝ)) * ((C_step + (1 + ξ) * ‖A‖) * ∑ t ∈ Finset.Icc 1 T, E t) ≤
        (C_step + (1 + ξ) * ‖A‖) * C_conv * (T : ℝ) ^ ((p - 1) / 2) := by
      calc (1 / (T : ℝ)) * ((C_step + (1 + ξ) * ‖A‖) * ∑ t ∈ Finset.Icc 1 T, E t)
          = (C_step + (1 + ξ) * ‖A‖) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, E t) := by ring
        _ ≤ (C_step + (1 + ξ) * ‖A‖) * (C_conv * (T : ℝ) ^ ((p - 1) / 2)) :=
            mul_le_mul_of_nonneg_left (herg T hT) (by have := hsc.1; positivity)
        _ = _ := by ring
    have h2 : (1 / (T : ℝ)) * ((1 + ξ) * ‖A‖ * (2 * z_up)) ≤
        (1 + ξ) * ‖A‖ * (2 * z_up) * (T : ℝ) ^ ((p - 1) / 2) := by
      rw [mul_comm (1 / (T : ℝ))]
      exact mul_le_mul_of_nonneg_left hT_rpow2 (by have := hsc.1; positivity)
    have h3 : (1 / (T : ℝ)) * ((C_inv / (β₀ * ξ * (1 - p))) * (T : ℝ) ^ (1 - p)) =
        (C_inv / (β₀ * ξ * (1 - p))) * (T : ℝ) ^ (-p) := by
      calc (1 / (T : ℝ)) * ((C_inv / (β₀ * ξ * (1 - p))) * (T : ℝ) ^ (1 - p))
          = (C_inv / (β₀ * ξ * (1 - p))) * ((1 / (T : ℝ)) * (T : ℝ) ^ (1 - p)) := by ring
        _ = _ := by rw [hT_rpow1]
    have havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, R t ≤
        C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2) := by
      have hrp1 : 0 ≤ (T : ℝ) ^ (-p) := Real.rpow_nonneg hT_pos.le _
      have hrp2 : 0 ≤ (T : ℝ) ^ ((p - 1) / 2) := Real.rpow_nonneg hT_pos.le _
      dsimp [C₁, C₂]; rw [mul_add, mul_add] at hdiv; linarith
    exact ⟨havg, hpick T hT _ havg⟩
  refine ⟨⟨C₁, hC₁_pos, C₂, hC₂_pos, hmain⟩, ?_⟩
  intro hp13
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun T hT ↦ ?_, (C₁ + C₂) ^ 3, by positivity, ?_⟩
  · have hm := (hmain T hT).1
    have hrp : (T : ℝ) ^ (-p) = (T : ℝ) ^ (-(1 / 3 : ℝ)) ∧
        (T : ℝ) ^ ((p - 1) / 2) = (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
      subst hp13; exact ⟨rfl, by congr 1; norm_num⟩
    rw [hrp.1, hrp.2, ← add_mul] at hm
    exact ⟨hm, hpick T hT _ hm⟩
  · intro ε hε T hT_bd
    have hT_pos_real : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_bd
    have hT1 : 1 ≤ T := Nat.succ_le_of_lt (Nat.cast_pos.1 hT_pos_real)
    have hpow_le : ((C₁ + C₂) / ε) ^ (3 : ℝ) ≤ (T : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]; exact hT_bd
    have hroot : (C₁ + C₂) / ε ≤ (T : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h1
    have hTp : 0 < (T : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hT_pos_real _
    have heps : (C₁ + C₂) * (T : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ε := by
      rw [Real.rpow_neg hT_pos_real.le, mul_inv_le_iff₀ hTp]
      rw [div_le_iff₀ hε] at hroot; linarith
    have hm := (hmain T hT1).1
    have hrp : (T : ℝ) ^ (-p) = (T : ℝ) ^ (-(1 / 3 : ℝ)) ∧
        (T : ℝ) ^ ((p - 1) / 2) = (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
      subst hp13; exact ⟨rfl, by congr 1; norm_num⟩
    rw [hrp.1, hrp.2, ← add_mul] at hm
    have havg := hm.trans heps
    exact ⟨havg, hpick T hT1 ε havg⟩

end ComplexityEngine

/-! ### Iteration Complexity Theorems for `FADMM-D` and `FADMM-Q` -/

section ComplexityTheorems

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Iteration complexity of `FADMM-D` (Theorem 6.3, Parts (a) and (c)):
for `p ∈ (0, 1)`, both the ergodic criticality average and a best iterate satisfy
`O(T^{-p}) + O(T^{(p-1)/2})`, yielding `O(T^{-1/3})` at `p = 1/3` and an `IsEpsCriticalPoint`
within `T ≥ O(1 / ε^3)` iterations. -/
theorem theorem_complexity_D
    {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularD d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y} {lam : ℕ → ℝ}
    (htraj : IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) :
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        critResidual f δ g A h d (x (t + 1)) (x t)
          (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤
        C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2) ∧
      ∃ t_bar ∈ Finset.Icc 1 T,
        IsEpsCriticalPoint f δ g A h d
          (C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2))
          (x (t_bar + 1)) (x t_bar)
          (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) ∧
    (p = 1 / 3 → ∃ C > 0,
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          critResidual f δ g A h d (x (t + 1)) (x t)
            (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤
          C * (T : ℝ) ^ (-(1 / 3 : ℝ)) ∧
        ∃ t_bar ∈ Finset.Icc 1 T,
          IsEpsCriticalPoint f δ g A h d (C * (T : ℝ) ^ (-(1 / 3 : ℝ)))
            (x (t_bar + 1)) (x t_bar)
            (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) ∧
      ∃ C₃ > 0, ∀ ε > 0, ∀ T : ℕ, C₃ / ε ^ 3 ≤ (T : ℝ) →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          critResidual f δ g A h d (x (t + 1)) (x t)
            (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤ ε ∧
        ∃ t_bar ∈ Finset.Icc 1 T,
          IsEpsCriticalPoint f δ g A h d ε
            (x (t_bar + 1)) (x t_bar)
            (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) := by
  have htr := htraj; rw [isFADMMDTrajectory_def] at htr
  have hd' := hd; rw [isDenomRegularD_def] at hd'
  obtain ⟨_, hrate, _⟩ :=
    theorem_conv_D hδ_bot hf hg hconv_h hC hlip hd hA hsched hβ₀ htraj hbd hpen
  exact complexity_of_step_and_ergodic_bounds hconv_h hC hlip hd'.1 hsched hβ₀ hbd
    (fun k ↦ (htr k).2.2.1) (fun k ↦ (htr k).2.2.2)
    (complexityStepConstD_nonneg A L_f W_d hβ₀ ξ θ (dualBound (z 0) C_h) d_low d_up F_up)
    (Real.sqrt_nonneg _)
    (fun t ht ↦ by
      obtain ⟨h1, h2, h3, h4⟩ :=
        critResidual_bound_FADMMD hδ_bot hf hconv_h hC hlip hd hA hsched hβ₀ htraj hbd hpen ht
      exact ⟨h1, h2, h3, h4⟩)
    hrate

/-- Iteration complexity of `FADMM-Q` (Theorem 6.3, Parts (b) and (c)):
for `p ∈ (0, 1)`, both the ergodic criticality average and a best iterate satisfy
`O(T^{-p}) + O(T^{(p-1)/2})`, yielding `O(T^{-1/3})` at `p = 1/3` and an `IsEpsCriticalPoint`
within `T ≥ O(1 / ε^3)` iterations. -/
theorem theorem_complexity_Q
    {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularQ d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {α : ℕ → ℝ} {x : ℕ → X} {y z : ℕ → Y}
    (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) :
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        critResidual f δ g A h d (x (t + 1)) (x t)
          (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤
        C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2) ∧
      ∃ t_bar ∈ Finset.Icc 1 T,
        IsEpsCriticalPoint f δ g A h d
          (C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2))
          (x (t_bar + 1)) (x t_bar)
          (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) ∧
    (p = 1 / 3 → ∃ C > 0,
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          critResidual f δ g A h d (x (t + 1)) (x t)
            (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤
          C * (T : ℝ) ^ (-(1 / 3 : ℝ)) ∧
        ∃ t_bar ∈ Finset.Icc 1 T,
          IsEpsCriticalPoint f δ g A h d (C * (T : ℝ) ^ (-(1 / 3 : ℝ)))
            (x (t_bar + 1)) (x t_bar)
            (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) ∧
      ∃ C₃ > 0, ∀ ε > 0, ∀ T : ℕ, C₃ / ε ^ 3 ≤ (T : ℝ) →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          critResidual f δ g A h d (x (t + 1)) (x t)
            (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t) ≤ ε ∧
        ∃ t_bar ∈ Finset.Icc 1 T,
          IsEpsCriticalPoint f δ g A h d ε
            (x (t_bar + 1)) (x t_bar)
            (fadmmYCheck A h β₀ ξ p χ x y z t_bar) (y t_bar) (z (t_bar + 1)) (z t_bar)) := by
  have htr := htraj; rw [isFADMMQTrajectory_def] at htr
  have hd' := hd; rw [isDenomRegularQ_def] at hd'
  obtain ⟨_, _, hrate, _⟩ :=
    theorem_conv_Q hδ_bot hf hg hdom hconv_h hC hlip hd hA hsched hβ₀ htraj hbd hpen
  exact complexity_of_step_and_ergodic_bounds hconv_h hC hlip hd'.1 hsched hβ₀ hbd
    (fun k ↦ (htr k).2.2.1) (fun k ↦ (htr k).2.2.2)
    (complexityStepConstQ_nonneg A (y 0) L_f W_d hβ₀ ξ θ (dualBound (z 0) C_h) x_up d_low d_up F_up)
    (Real.sqrt_nonneg _)
    (fun t ht ↦ by
      obtain ⟨h1, h2, h3, h4⟩ :=
        critResidual_bound_FADMMQ hδ_bot hf hdom hconv_h hC hlip hd hA hsched hβ₀ htraj hbd
          hpen ht
      exact ⟨h1, h2, h3, h4⟩)
    hrate

end ComplexityTheorems

/-! ### Private Helpers for Witnesses -/

section WitnessHelpers

private lemma nesterovSmooth_zero_ic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ) (y : E) :
    Optimization.nesterovSmooth (0 : E → ℝ) μ y = 0 := by
  have h1 : Optimization.nesterovSmooth (0 : E → ℝ) μ y ≤ 0 :=
    Optimization.nesterovSmooth_le (convexOn_const 0 convex_univ) continuous_const hμ y
  have h2 : 0 - Optimization.nesterovSmooth (0 : E → ℝ) μ y ≤ (μ / 2) * 0 ^ 2 :=
    Optimization.sub_nesterovSmooth_le (h := (0 : E → ℝ)) (convexOn_const 0 convex_univ) le_rfl
      (fun _ _ ↦ by simp) hμ y
  linarith

private lemma exactProx_of_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h) (hh_cont : Continuous h)
    {μ : ℝ} (hμ : 0 < μ) (y' : E) :
    ∃ y_bar : E, IsMinOn (fun y ↦ (1 / (2 * μ)) * ‖y - y'‖ ^ 2 + h y) Set.univ y_bar := by
  let ψ : E → EReal := fun y ↦ (h y : EReal)
  have hconv_epi : Convex ℝ {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)} := by
    have hs : {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)} = {q : E × ℝ | q.1 ∈ Set.univ ∧ h q.1 ≤ q.2} := by
      ext; simp [ψ]
    rw [hs]; exact convexOn_iff_convex_epigraph.1 hh
  have hlsc : LowerSemicontinuous ψ := (continuous_coe_real_ereal.comp hh_cont).lowerSemicontinuous
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.2 hμ
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent (TauCeti.isProper_coe h)
    hconv_epi hlsc hτ y'
  refine ⟨TauCeti.proximalMap ψ μ.toNNReal y', fun y _ ↦ ?_⟩
  have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hmem y
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Real.coe_toNNReal μ hμ.le] at hle
  have hdiv : ∀ u : E, dist y' u ^ 2 / (2 * μ) = (1 / (2 * μ)) * ‖u - y'‖ ^ 2 := fun u ↦ by
    rw [dist_comm, dist_eq_norm]; ring
  simpa [ψ, hdiv, add_comm] using hle

private lemma exactProx_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℝ) (hr : 0 ≤ r) (μ : ℝ) (x' : E) :
    ∃ x_bar : E, IsMinOn (fun x ↦ (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) r) x) Set.univ x_bar := by
  let S : Set E := Metric.closedBall (0 : E) r
  have hS_ne : S.Nonempty := ⟨0, Metric.mem_closedBall_self hr⟩
  have hS_comp : IsCompact S := isCompact_closedBall 0 r
  have hcont : ContinuousOn (fun x : E ↦ (1 / (2 * μ)) * ‖x - x'‖ ^ 2) S := by
    exact Continuous.continuousOn (by fun_prop)
  obtain ⟨x_bar, hxb, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont
  refine ⟨x_bar, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ S
  · change (((1 / (2 * μ)) * ‖x_bar - x'‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator S x_bar ≤
      (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) + VariationalAnalysis.charIndicator S x
    rw [VariationalAnalysis.charIndicator_of_mem hxb, VariationalAnalysis.charIndicator_of_mem hx,
      add_zero, add_zero, EReal.coe_le_coe_iff]
    exact hmin hx
  · change (((1 / (2 * μ)) * ‖x_bar - x'‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator S x_bar ≤
      (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) + VariationalAnalysis.charIndicator S x
    rw [VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]; exact le_top

private lemma hasGradientAt_half_norm_sq_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    HasGradientAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + c) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).add_const
    c).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma isLSmooth_half_norm_sq_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) :
    IsLSmooth (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + c) 1 := by
  have hg := hasGradientAt_half_norm_sq_add_const (E := E) c
  exact isLSmooth_iff.2 ⟨zero_le_one, fun u ↦ (hg u).differentiableAt, fun u v ↦ by
    rw [(hg u).gradient, (hg v).gradient, one_mul]⟩

private lemma isMinOn_closedBall_prox_of_mem {E : Type*} [NormedAddCommGroup E]
    {c r : ℝ} (hc : 0 ≤ c) (x' : E) (hx' : x' ∈ Metric.closedBall (0 : E) r) :
    IsMinOn (fun u : E ↦ (((1 / (2 * c⁻¹)) * ‖u - x'‖ ^ 2 : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) r) u) Set.univ x' := by
  intro u _
  by_cases hu : u ∈ Metric.closedBall (0 : E) r
  · change (((1 / (2 * c⁻¹)) * ‖x' - x'‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) r) x' ≤
      (((1 / (2 * c⁻¹)) * ‖u - x'‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) r) u
    rw [VariationalAnalysis.charIndicator_of_mem hx', VariationalAnalysis.charIndicator_of_mem hu,
      add_zero, add_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      EReal.coe_le_coe_iff]
    exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two (inv_nonneg.2 hc)))
      (sq_nonneg _)
  · change _ ≤ (((1 / (2 * c⁻¹)) * ‖u - x'‖ ^ 2 : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) r) u
    rw [VariationalAnalysis.charIndicator_of_notMem hu, EReal.coe_add_top]; exact le_top

end WitnessHelpers

/-! ### Pointwise Counterexample (Theorem 6.3, `main.tex:687–689`) -/

/-- Trajectory-level counterexample for the free-`t` wording in Theorem 6.3
(`main.tex:687–689`): on `EuclideanSpace ℝ (Fin 1)` with `A = id ≠ 0` and `p = 1 / 3`, all standing
and algorithmic assumptions hold for both `FADMM-D` and `FADMM-Q`, yet at `t = 1` we have
`critResidual ... ≥ 1 / 8 > 0`, refuting any `O(T^{-p}) + O(T^{(p-1)/2})` or `≤ ε` bound that
leaves `t` free instead of quantifying `∃ 1 ≤ t_bar ≤ T` or the ergodic average over `[1, T]`. -/
theorem theorem_complexity_pointwise_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let f : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + 2
    let δ : E → EReal := VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) 2)
    let g : E → ℝ := 0; let h : E → ℝ := 0; let d : E → ℝ := fun _ ↦ 1
    let ξ : ℝ := 1; let θ : ℝ := 2; let p : ℝ := 1 / 3; let χ : ℝ := 3; let β₀ : ℝ := 1
    let c : ℕ → ℝ := Nat.rec 1 (fun t ct ↦ (1 - 1 / (2 * (1 + penaltySeq β₀ ξ p t))) * ct)
    let x : ℕ → E := fun t ↦ EuclideanSpace.single 0 (c t)
    let y : ℕ → E := x
    let z : ℕ → E := 0
    let lam : ℕ → ℝ := fun t ↦
      modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t)
    let α : ℕ → ℝ := Nat.rec 0 (fun t _ ↦
      Real.sqrt (d (x t)) / modAugNumReal f δ g A h (x t) (y t) (z t)
        (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t))
    IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 2 ∧
      IsLSmooth f 1 ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧
      (∀ y₁ y₂ : E, |h y₁ - h y₂| ≤ (0 : ℝ) * ‖y₁ - y₂‖) ∧
      HasExactProximalOperators δ h ∧ IsDenomRegularD d 0 0 ∧ IsDenomRegularQ d 0 0 ∧
      IsAdmissibleSchedule ξ θ p χ ∧ A ≠ 0 ∧
      IsFADMMDTrajectory f δ g A h d 1 0 β₀ ξ θ p χ x y z lam ∧
      IsFADMMQTrajectory f δ g A h d 1 0 β₀ ξ θ p χ α x y z ∧
      IsBoundedTrajectoryObjective f δ g A h d x 1 1 2 (5 / 2) ∧
      IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) 0)) 2 1 ∧
      (1 / 8 : ℝ) ≤ critResidual f δ g A h d (x 2) (x 1)
        (fadmmYCheck A h β₀ ξ p χ x y z 1) (y 1) (z 2) (z 1) ∧
      (¬ ∃ C₁ C₂ : ℝ, ∀ T : ℕ, 1 ≤ T →
        critResidual f δ g A h d (x 2) (x 1)
          (fadmmYCheck A h β₀ ξ p χ x y z 1) (y 1) (z 2) (z 1) ≤
          C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2)) ∧
      (∃ ε > 0, ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ t ∈ Finset.Icc 1 T,
        ε < critResidual f δ g A h d (x (t + 1)) (x t)
          (fadmmYCheck A h β₀ ξ p χ x y z t) (y t) (z (t + 1)) (z t)) := by
  intro E A f δ g h d ξ θ p χ β₀ c x y z lam α
  have hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 2 := by
    rw [isBoundedEffectiveDomain_iff]; refine ⟨by norm_num, fun u hu ↦ ?_⟩
    rw [mem_effDom_fractionalObj_iff, mem_effDom_iff_ne_top] at hu
    by_contra hnot
    exact hu.1 (VariationalAnalysis.charIndicator_of_notMem fun hm ↦
      hnot (by simpa [Metric.mem_closedBall, dist_zero_right] using hm))
  have hf : IsLSmooth f 1 := isLSmooth_half_norm_sq_const 2
  have hprox : HasExactProximalOperators δ h := by
    rw [hasExactProximalOperators_def]
    exact ⟨fun μ hμ y' ↦ exactProx_of_convex (convexOn_const 0 convex_univ) continuous_const hμ y',
      fun μ _ x' ↦ exactProx_closedBall 2 (by norm_num) μ x'⟩
  have hdD : IsDenomRegularD d 0 0 := by
    rw [isDenomRegularD_def]
    exact ⟨le_rfl, le_rfl, fun _ _ ↦ by simp [d],
      (convexOn_const 1 convex_univ).isWeaklyConvexOn le_rfl⟩
  have hdQ : IsDenomRegularQ d 0 0 := by
    rw [isDenomRegularQ_def]
    refine ⟨le_rfl, le_rfl, fun _ _ ↦ by simp [d], ?_⟩
    rw [show (fun u : E ↦ Real.sqrt (d u)) = fun _ ↦ 1 from funext fun _ ↦ Real.sqrt_one]
    exact (convexOn_const 1 convex_univ).isWeaklyConvexOn le_rfl
  have hsched : IsAdmissibleSchedule ξ θ p χ := by
    rw [isAdmissibleSchedule_def]
    refine ⟨by norm_num [ξ], by norm_num [θ], ⟨by norm_num [p], by norm_num [p]⟩, ?_⟩
    have hsq : Real.sqrt (1 + ξ) < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [ξ]
    calc 2 * Real.sqrt (1 + ξ) < 2 * (3 / 2 : ℝ) := by gcongr
      _ = χ := by norm_num [χ]
  have hA : A ≠ 0 := by
    intro h0
    have h1 : ‖A (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
      rw [ContinuousLinearMap.id_apply]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
    rw [h0] at h1; simp at h1
  have hβ₀_pos : (0 : ℝ) < β₀ := by norm_num [β₀]
  have hc_bd : ∀ t : ℕ, 0 ≤ c t ∧ c t ≤ 1 := by
    intro t; induction t with
    | zero => dsimp [c]; norm_num
    | succ k ih =>
      have hβ := penaltySeq_ge_initial hβ₀_pos.le (by norm_num [ξ] : (0 : ℝ) ≤ ξ) p k
      have hf0 : 0 ≤ 1 - 1 / (2 * (1 + penaltySeq β₀ ξ p k)) := by
        have : 4 ≤ 2 * (1 + penaltySeq β₀ ξ p k) := by norm_num [β₀] at hβ ⊢; linarith
        have : 1 / (2 * (1 + penaltySeq β₀ ξ p k)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) this
        linarith
      have hf1 : 1 - 1 / (2 * (1 + penaltySeq β₀ ξ p k)) ≤ 1 := by
        have : 0 ≤ 1 / (2 * (1 + penaltySeq β₀ ξ p k)) := by positivity
        linarith
      change 0 ≤ (1 - 1 / (2 * (1 + penaltySeq β₀ ξ p k))) * c k ∧
        (1 - 1 / (2 * (1 + penaltySeq β₀ ξ p k))) * c k ≤ 1
      exact ⟨mul_nonneg hf0 ih.1, (mul_le_mul_of_nonneg_left ih.2 hf0).trans (by linarith)⟩
  have hxn : ∀ t : ℕ, ‖x t‖ ≤ 1 := fun t ↦ by
    have hnorm : ‖x t‖ = |c t| := by
      dsimp [x]
      rw [show (EuclideanSpace.single (0 : Fin 1) (c t) : E) =
          (c t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by
        ext i; fin_cases i; simp [EuclideanSpace.single]]
      rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, mul_one, Real.norm_eq_abs]
    rw [hnorm, abs_of_nonneg (hc_bd t).1]; exact (hc_bd t).2
  have hx_mem : ∀ t : ℕ, x t ∈ Metric.closedBall (0 : E) 2 := fun t ↦
    Metric.mem_closedBall.2 ((dist_zero_right (x t)).symm ▸ (hxn t).trans (by norm_num))
  have h0g : ∀ t, (0 : E) ∈ realSubdiff g (x t) := fun t ↦
    (mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_const 0 convex_univ)).2 (by simp)
  have h0d : ∀ t, (0 : E) ∈ realSubdiff d (x t) := fun t ↦
    (mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_const 1 convex_univ)).2 (by simp)
  have h0sd : ∀ t, (0 : E) ∈ realSubdiff (fun u ↦ Real.sqrt (d u)) (x t) := fun t ↦ by
    rw [show (fun u : E ↦ Real.sqrt (d u)) = fun _ ↦ 1 from funext fun _ ↦ Real.sqrt_one]
    exact (mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_const 1 convex_univ)).2 (by simp)
  have hU_pos : ∀ t : ℕ, 0 < modAugNumReal f δ g A h (x t) (y t) (z t)
      (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) := fun t ↦ by
    rw [modAugNumReal_def, lagSmooth_def,
      nesterovSmooth_zero_ic (smoothSeq_pos hsched hβ₀_pos t),
      show δ (x t) = 0 from VariationalAnalysis.charIndicator_of_mem (hx_mem t),
      EReal.toReal_zero]
    simp only [y, A, ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, inner_zero_left, add_zero, z, Pi.zero_apply, g, sub_zero, f]
    positivity
  have hx_center : ∀ t : ℕ,
      let β_t := penaltySeq β₀ ξ p t
      x (t + 1) = x t - (θ * (1 + β_t * ‖A‖ ^ 2 + 0))⁻¹ •
        (lagSmoothGradX f A (x t) (y t) (z t) β_t - 0 - 0) := fun t ↦ by
    intro β_t
    have hgrad : ∇ f (x t) = x t := (hasGradientAt_half_norm_sq_add_const 2 (x t)).gradient
    have hAn : ‖A‖ = 1 := ContinuousLinearMap.norm_id
    have hθ : θ = 2 := rfl
    rw [lagSmoothGradX_def, hgrad, hAn, hθ]
    simp only [y, z, A, ContinuousLinearMap.id_apply, Pi.zero_apply, map_zero, sub_self,
      smul_zero, add_zero, sub_zero, one_pow, mul_one]
    have hrec : c (t + 1) = (1 - 1 / (2 * (1 + β_t))) * c t := rfl
    ext i; fin_cases i
    rw [PiLp.sub_apply, PiLp.smul_apply]; simp [x, hrec]; ring
  have hy_step : ∀ t : ℕ, IsMinOn (fun y' ↦
      Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' + (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2)
      Set.univ (y (t + 1)) := fun t u _ ↦ by
    have hβ := penaltySeq_pos hβ₀_pos (by norm_num [ξ] : (0 : ℝ) ≤ ξ) p t
    have hμ := smoothSeq_pos hsched hβ₀_pos t
    change Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) (y (t + 1)) + _ ≤
      Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) u + _
    dsimp only [h]; rw [nesterovSmooth_zero_ic hμ, nesterovSmooth_zero_ic hμ]
    rw [show yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t) = y (t + 1) by
      rw [yCenter_eq_add hβ.ne']; simp [y, z, A]]
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
    exact mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _)
  have hz_step : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1)) := fun t ↦ by
    simp [y, z, A]
  have htrajD : IsFADMMDTrajectory f δ g A h d 1 0 β₀ ξ θ p χ x y z lam := by
    rw [isFADMMDTrajectory_def]; intro t
    have hβ := penaltySeq_pos hβ₀_pos (by norm_num [ξ] : (0 : ℝ) ≤ ξ) p t
    have hℓ : curvModulusD A 1 0 (penaltySeq β₀ ξ p t) (lam t) =
        1 + penaltySeq β₀ ξ p t * ‖A‖ ^ 2 + 0 := by
      rw [curvModulusD_def, mul_zero]
    have hc_pos : 0 < θ * curvModulusD A 1 0 (penaltySeq β₀ ξ p t) (lam t) := by
      rw [hℓ, ContinuousLinearMap.norm_id]; norm_num [θ]; positivity
    refine ⟨rfl, ⟨0, h0g t, 0, h0d t, ?_⟩, hy_step t, hz_step t⟩
    refine (isMinOn_majObjD_iff_prox f δ g A d 1 0 θ (y t) (z t) (penaltySeq β₀ ξ p t) (lam t)
      (x t) 0 0 (x (t + 1)) hc_pos.ne').2 ?_
    have hx' : x t - (θ * curvModulusD A 1 0 (penaltySeq β₀ ξ p t) (lam t))⁻¹ •
        (lagSmoothGradX f A (x t) (y t) (z t) (penaltySeq β₀ ξ p t) - 0 - lam t • 0) =
        x (t + 1) := by
      rw [smul_zero, hℓ, hx_center t]
    rw [hx']; exact isMinOn_closedBall_prox_of_mem hc_pos.le (x (t + 1)) (hx_mem (t + 1))
  have htrajQ : IsFADMMQTrajectory f δ g A h d 1 0 β₀ ξ θ p χ α x y z := by
    rw [isFADMMQTrajectory_def]; intro t
    have hβ := penaltySeq_pos hβ₀_pos (by norm_num [ξ] : (0 : ℝ) ≤ ξ) p t
    have hℓ : curvModulusQ A 1 0 (penaltySeq β₀ ξ p t) (α (t + 1)) =
        1 + penaltySeq β₀ ξ p t * ‖A‖ ^ 2 + 0 := by
      rw [curvModulusQ_def, mul_zero]
    have hc_pos : 0 < θ * curvModulusQ A 1 0 (penaltySeq β₀ ξ p t) (α (t + 1)) := by
      rw [hℓ, ContinuousLinearMap.norm_id]; norm_num [θ]; positivity
    refine ⟨rfl, ⟨0, h0g t, 0, h0sd t, ?_⟩, hy_step t, hz_step t⟩
    refine (isMinOn_majObjQ_iff_prox f δ g A d 1 0 θ (y t) (z t) (penaltySeq β₀ ξ p t)
      (α (t + 1)) (x t) 0 0 (x (t + 1)) hc_pos.ne').2 ?_
    have hx' : x t - (θ * curvModulusQ A 1 0 (penaltySeq β₀ ξ p t) (α (t + 1)))⁻¹ •
        (lagSmoothGradX f A (x t) (y t) (z t) (penaltySeq β₀ ξ p t) - 0 -
          (2 / α (t + 1)) • 0) =
        x (t + 1) := by
      rw [smul_zero, hℓ, hx_center t]
    rw [hx']; exact isMinOn_closedBall_prox_of_mem hc_pos.le (x (t + 1)) (hx_mem (t + 1))
  have hbd : IsBoundedTrajectoryObjective f δ g A h d x 1 1 2 (5 / 2) := by
    rw [isBoundedTrajectoryObjective_def]; refine ⟨by norm_num, by norm_num, fun t ↦ ?_⟩
    have hm : x t ∈ effDom (fractionalObj f δ g A h d) := by
      rw [mem_effDom_fractionalObj_iff, mem_effDom_iff_ne_top]
      refine ⟨?_, by simp [d]⟩
      dsimp only [δ]; rw [VariationalAnalysis.charIndicator_of_mem (hx_mem t)]
      exact EReal.zero_ne_top
    have hF : (fractionalObj f δ g A h d (x t)).toReal = (1 / 2 : ℝ) * ‖x t‖ ^ 2 + 2 := by
      rw [toReal_fractionalObj (VariationalAnalysis.charIndicator_ne_bot _ _)
        (mem_effDom_fractionalObj_iff.1 hm).1 (by simp [d]),
        VariationalAnalysis.charIndicator_of_mem (hx_mem t), EReal.toReal_zero]
      simp [f, g, h, d]
    have hsq : ‖x t‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hxn t) 2
    exact ⟨hm, by norm_num [d], by norm_num [d], by linarith [sq_nonneg ‖x t‖], by linarith⟩
  have hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) 0)) 2 1 := by
    rw [isLargeInitialPenalty_def, dualBound_def, vDown_def]; norm_num [z, β₀, χ]
  have hcrit1 : (1 / 8 : ℝ) ≤ critResidual f δ g A h d (x 2) (x 1)
      (fadmmYCheck A h β₀ ξ p χ x y z 1) (y 1) (z 2) (z 1) := by
    have hc1 : c 1 = 3 / 4 := by
      change (1 - 1 / (2 * (1 + penaltySeq β₀ ξ p 0))) * c 0 = 3 / 4
      rw [penaltySeq_zero (by norm_num [p] : 0 < p)]; dsimp [c]; norm_num [β₀]
    have hc2 : c 2 = 5 / 8 := by
      change (1 - 1 / (2 * (1 + penaltySeq β₀ ξ p 1))) * c 1 = 5 / 8
      rw [hc1, penaltySeq_one]; norm_num [β₀, ξ]
    have hdiff : ‖x 2 - x 1‖ = 1 / 8 := by
      have hx_sub : x 2 - x 1 = (c 2 - c 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i; fin_cases i; rw [PiLp.sub_apply, PiLp.smul_apply]; simp [x, hc1, hc2]
      rw [hx_sub, norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, mul_one,
        Real.norm_eq_abs, hc1, hc2]; norm_num
    rw [critResidual_def, hdiff]
    have hd1 : 0 ≤ Metric.infDist (0 : E)
        (realSubdiff h (fadmmYCheck A h β₀ ξ p χ x y z 1) - {z 2}) := Metric.infDist_nonneg
    have hd2 : 0 ≤ Metric.infDist (0 : E)
        (critStationaritySet f δ g A h d (x 2) (x 1) (y 1) (z 2)) := Metric.infDist_nonneg
    linarith [norm_nonneg (fadmmYCheck A h β₀ ξ p χ x y z 1 - y 1), norm_nonneg (z 2 - z 1),
      norm_nonneg (A (x 2) - fadmmYCheck A h β₀ ξ p χ x y z 1)]
  refine ⟨hdom, hf, convexOn_const 0 convex_univ, convexOn_const 0 convex_univ,
    fun _ _ ↦ by simp [h], hprox, hdD, hdQ, hsched, hA, htrajD, htrajQ, hbd, hpen, hcrit1, ?_, ?_⟩
  · rintro ⟨C₁, C₂, hfor⟩
    have hlim : Tendsto (fun T : ℕ ↦ C₁ * (T : ℝ) ^ (-p) + C₂ * (T : ℝ) ^ ((p - 1) / 2))
        atTop (𝓝 0) := by
      have hp1 : Tendsto (fun T : ℕ ↦ C₁ * (T : ℝ) ^ (-p)) atTop (𝓝 (C₁ * 0)) :=
        tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num [p] : 0 < p)).comp
          tendsto_natCast_atTop_atTop)
      have hp2 : Tendsto (fun T : ℕ ↦ C₂ * (T : ℝ) ^ (-((1 - p) / 2))) atTop (𝓝 (C₂ * 0)) :=
        tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num [p] : 0 < (1 - p) / 2)).comp
          tendsto_natCast_atTop_atTop)
      simpa only [mul_zero, add_zero, show -((1 - p) / 2) = (p - 1) / 2 by ring] using hp1.add hp2
    have hle0 := ge_of_tendsto hlim
      (eventually_atTop.2 ⟨1, fun T hT ↦ hcrit1.trans (hfor T hT)⟩)
    linarith
  · exact ⟨1 / 16, by norm_num, fun T₀ ↦ ⟨max 1 T₀, le_max_right _ _, 1,
      Finset.mem_Icc.2 ⟨le_rfl, le_max_left _ _⟩, by linarith⟩⟩

/-! ### Joint Intended-Domain Non-Vacuity on `EuclideanSpace ℝ (Fin 2)` -/

private lemma trig_denom_props :
    let E := EuclideanSpace ℝ (Fin 2)
    let d : E → ℝ := fun u ↦ (2 + (1 / 2 : ℝ) * Real.sin (u 0)) ^ 2
    (∀ u : E, 9 / 4 ≤ d u ∧ d u ≤ 25 / 4) ∧
      IsDenomRegularD d (5 / 2) 3 ∧ IsDenomRegularQ d (5 / 2) 3 := by
  intro E d
  let e0 : E := EuclideanSpace.single 0 (1 : ℝ)
  set ψ : E → ℝ := fun u ↦ 2 + (1 / 2 : ℝ) * Real.sin (u 0)
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hcoord : ∀ u : E, ‖innerSL ℝ e0‖ ≤ 1 ∧ u 0 = innerSL ℝ e0 u := fun u ↦
    ⟨by simp [he0], by
      rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [e0]⟩
  have hψ_bd : ∀ u : E, 3 / 2 ≤ ψ u ∧ ψ u ≤ 5 / 2 := fun u ↦ by
    dsimp only [ψ]
    exact ⟨by linarith [Real.neg_one_le_sin (u 0)], by linarith [Real.sin_le_one (u 0)]⟩
  have hd_bd : ∀ u : E, 9 / 4 ≤ d u ∧ d u ≤ 25 / 4 := fun u ↦ by
    obtain ⟨h1, h2⟩ := hψ_bd u
    exact ⟨by nlinarith, by nlinarith⟩
  have hderiv_ψ : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ 2 + (1 / 2 : ℝ) * Real.sin t)
      ((1 / 2 : ℝ) * Real.cos s) s := fun s ↦ by
    simpa using ((Real.hasDerivAt_sin s).const_mul (1 / 2 : ℝ)).const_add 2
  have hderiv_d : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (2 + (1 / 2 : ℝ) * Real.sin t) ^ 2)
      ((2 + (1 / 2 : ℝ) * Real.sin s) * Real.cos s) s := fun s ↦ by
    convert HasDerivAt.pow (hderiv_ψ s) 2 using 1; ring
  have hderiv2_d : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (2 + (1 / 2 : ℝ) * Real.sin t) * Real.cos t)
      ((1 / 2 : ℝ) * Real.cos s ^ 2 - (2 + (1 / 2 : ℝ) * Real.sin s) * Real.sin s) s := fun s ↦ by
    convert HasDerivAt.mul (hderiv_ψ s) (Real.hasDerivAt_cos s) using 1; ring
  have hcoord_fderiv : ∀ u : E, HasFDerivAt (fun z : E ↦ z 0) (innerSL ℝ e0) u := fun u ↦
    (innerSL ℝ e0).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (hcoord z).2)
  have hgrad_ψ : ∀ u : E, HasGradientAt ψ (((1 / 2 : ℝ) * Real.cos (u 0)) • e0) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hderiv_ψ (u 0)).comp_hasFDerivAt u (hcoord_fderiv u)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hgrad_d : ∀ u : E, HasGradientAt d (((2 + (1 / 2 : ℝ) * Real.sin (u 0)) *
      Real.cos (u 0)) • e0) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hderiv_d (u 0)).comp_hasFDerivAt u (hcoord_fderiv u)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, mul_comm]
  have hlip_d : ∀ u v : E, |d u - d v| ≤ (5 / 2 : ℝ) * ‖u - v‖ := fun u v ↦ by
    have hmv : |d u - d v| ≤ (5 / 2 : ℝ) * |u 0 - v 0| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hderiv_d s).hasDerivWithinAt) (fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hps : |2 + (1 / 2 : ℝ) * Real.sin s| ≤ 5 / 2 :=
            abs_le.2 ⟨by linarith [Real.neg_one_le_sin s], by linarith [Real.sin_le_one s]⟩
          exact (mul_le_mul hps (Real.abs_cos_le_one s) (abs_nonneg _) (by norm_num)).trans_eq
            (mul_one _))
        convex_univ (Set.mem_univ (v 0)) (Set.mem_univ (u 0))
    have huv : |u 0 - v 0| ≤ ‖u - v‖ := by
      rw [← PiLp.sub_apply]
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    exact hmv.trans (mul_le_mul_of_nonneg_left huv (by norm_num))
  have hlip_gd : ∀ u v : E,
      ‖((2 + (1 / 2 : ℝ) * Real.sin (u 0)) * Real.cos (u 0)) • e0 -
        ((2 + (1 / 2 : ℝ) * Real.sin (v 0)) * Real.cos (v 0)) • e0‖ ≤ 3 * ‖u - v‖ := by
    intro u v
    rw [← sub_smul, norm_smul, he0, mul_one, Real.norm_eq_abs]
    have hmv : |(2 + (1 / 2 : ℝ) * Real.sin (u 0)) * Real.cos (u 0) -
        (2 + (1 / 2 : ℝ) * Real.sin (v 0)) * Real.cos (v 0)| ≤ 3 * |u 0 - v 0| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hderiv2_d s).hasDerivWithinAt) (fun s _ ↦ by
          rw [Real.norm_eq_abs]
          have h1 : |(1 / 2 : ℝ) * Real.cos s ^ 2| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
            linarith [pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one s) (n := 2)]
          have h2 : |(2 + (1 / 2 : ℝ) * Real.sin s) * Real.sin s| ≤ 5 / 2 := by
            rw [abs_mul]
            have hps : |2 + (1 / 2 : ℝ) * Real.sin s| ≤ 5 / 2 :=
              abs_le.2 ⟨by linarith [Real.neg_one_le_sin s], by linarith [Real.sin_le_one s]⟩
            exact (mul_le_mul hps (Real.abs_sin_le_one s) (abs_nonneg _) (by norm_num)).trans_eq
              (mul_one _)
          exact (abs_sub _ _).trans (by linarith))
        convex_univ (Set.mem_univ (v 0)) (Set.mem_univ (u 0))
    have huv : |u 0 - v 0| ≤ ‖u - v‖ := by
      rw [← PiLp.sub_apply]
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    exact hmv.trans (mul_le_mul_of_nonneg_left huv (by norm_num))
  have hlip_gψ : ∀ u v : E,
      ‖((1 / 2 : ℝ) * Real.cos (u 0)) • e0 - ((1 / 2 : ℝ) * Real.cos (v 0)) • e0‖ ≤
        3 * ‖u - v‖ := by
    intro u v
    rw [← sub_smul, norm_smul, he0, mul_one, Real.norm_eq_abs]
    have hmv : |(1 / 2 : ℝ) * Real.cos (u 0) - (1 / 2 : ℝ) * Real.cos (v 0)| ≤
        (1 / 2 : ℝ) * |u 0 - v 0| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ ((Real.hasDerivAt_cos s).const_mul (1 / 2 : ℝ)).hasDerivWithinAt)
        (fun s _ ↦ by
          rw [Real.norm_eq_abs, mul_neg, abs_neg, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [Real.abs_sin_le_one s])
        convex_univ (Set.mem_univ (v 0)) (Set.mem_univ (u 0))
    have huv : |u 0 - v 0| ≤ ‖u - v‖ := by
      rw [← PiLp.sub_apply]
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    linarith [hmv.trans (mul_le_mul_of_nonneg_left huv (by norm_num)), norm_nonneg (u - v)]
  have hsqrt_eq : (fun u : E ↦ Real.sqrt (d u)) = ψ := funext fun u ↦ by
    dsimp only [d]; exact Real.sqrt_sq (by dsimp only [ψ] at hψ_bd; linarith [(hψ_bd u).1])
  rw [isDenomRegularD_def, isDenomRegularQ_def]
  refine ⟨hd_bd,
    ⟨by norm_num, by norm_num, hlip_d,
      NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad hgrad_d hlip_gd⟩,
    ⟨by norm_num, by norm_num, hlip_d, ?_⟩⟩
  rw [hsqrt_eq]
  exact NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad hgrad_ψ hlip_gψ

/-- Joint intended-domain non-vacuity on `EuclideanSpace ℝ (Fin 2)` with non-scalar `A ≠ 0`,
non-constant `L_f`-smooth `f`, compact convex-ball indicator `δ`, nonsmooth `g` and `h`, and
non-constant Lipschitz weakly convex denominator `d`, jointly satisfying every hypothesis of both
`theorem_conv_D`/`theorem_complexity_D` and `theorem_conv_Q`/`theorem_complexity_Q` along with
their ergodic and `O(1 / ε^3)` criticality conclusions. -/
theorem intended_domain_joint_nonvacuity :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : EuclideanSpace ℝ (Fin 2) → EReal)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (h d : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L_f C_d W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ)
      (xD : ℕ → EuclideanSpace ℝ (Fin 2)) (yD zD : ℕ → EuclideanSpace ℝ (Fin 2)) (lam : ℕ → ℝ)
      (α : ℕ → ℝ) (xQ : ℕ → EuclideanSpace ℝ (Fin 2)) (yQ zQ : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ u, δ u ≠ ⊥) ∧
      IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up ∧
      IsLSmooth f L_f ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧
      (∀ y₁ y₂, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖) ∧
      HasExactProximalOperators δ h ∧
      IsDenomRegularD d C_d W_d ∧ IsDenomRegularQ d C_d W_d ∧
      A ≠ 0 ∧ p = 1 / 3 ∧ IsAdmissibleSchedule ξ θ p χ ∧ 0 < β₀ ∧
      IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ xD yD zD lam ∧
      IsBoundedTrajectoryObjective f δ g A h d xD d_low d_up F_low F_up ∧
      IsLargeInitialPenalty β₀ (vDown χ (dualBound (zD 0) C_h)) F_low d_low ∧
      IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α xQ yQ zQ ∧
      IsBoundedTrajectoryObjective f δ g A h d xQ d_low d_up F_low F_up ∧
      IsLargeInitialPenalty β₀ (vDown χ (dualBound (zQ 0) C_h)) F_low d_low ∧
      (∃ C_D > 0, ∀ ε > 0, ∀ T : ℕ, C_D / ε ^ 3 ≤ (T : ℝ) →
        ∃ t_bar ∈ Finset.Icc 1 T, IsEpsCriticalPoint f δ g A h d ε
          (xD (t_bar + 1)) (xD t_bar) (fadmmYCheck A h β₀ ξ p χ xD yD zD t_bar)
          (yD t_bar) (zD (t_bar + 1)) (zD t_bar)) ∧
      (∃ C_Q > 0, ∀ ε > 0, ∀ T : ℕ, C_Q / ε ^ 3 ≤ (T : ℝ) →
        ∃ t_bar ∈ Finset.Icc 1 T, IsEpsCriticalPoint f δ g A h d ε
          (xQ (t_bar + 1)) (xQ t_bar) (fadmmYCheck A h β₀ ξ p χ xQ yQ zQ t_bar)
          (yQ t_bar) (zQ (t_bar + 1)) (zQ t_bar)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : E →L[ℝ] E :=
    { toFun := fun u ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 * u 0 else u 1
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · rw [PiLp.add_apply, PiLp.add_apply, PiLp.add_apply]; simp; ring
        · rw [PiLp.add_apply, PiLp.add_apply, PiLp.add_apply]; simp
      map_smul' := fun r u ↦ by
        ext i; fin_cases i
        · rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]; simp; ring
        · rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]; simp
      cont := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_const.mul (PiLp.continuous_apply 2 _ 0)
        · exact PiLp.continuous_apply 2 _ 1 }
  let f : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + 20
  let δ : E → EReal := VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) 2)
  let g : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖
  let h : E → ℝ := fun u ↦ ‖u‖
  let d : E → ℝ := fun u ↦ (2 + (1 / 2 : ℝ) * Real.sin (u 0)) ^ 2
  have hδ_bot : ∀ u : E, δ u ≠ ⊥ := fun u ↦ VariationalAnalysis.charIndicator_ne_bot _ u
  have hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 2 := by
    rw [isBoundedEffectiveDomain_iff]; refine ⟨by norm_num, fun u hu ↦ ?_⟩
    rw [mem_effDom_fractionalObj_iff, mem_effDom_iff_ne_top] at hu
    by_contra hnot
    exact hu.1 (VariationalAnalysis.charIndicator_of_notMem fun hm ↦
      hnot (by simpa [Metric.mem_closedBall, dist_zero_right] using hm))
  have hf : IsLSmooth f 1 := isLSmooth_half_norm_sq_const 20
  have hg : ConvexOn ℝ Set.univ g := convexOn_univ_norm.smul (by norm_num)
  have hh : ConvexOn ℝ Set.univ h := convexOn_univ_norm
  have hlip : ∀ y₁ y₂ : E, |h y₁ - h y₂| ≤ (1 : ℝ) * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    simpa [h] using abs_norm_sub_norm_le y₁ y₂
  have hprox : HasExactProximalOperators δ h := by
    rw [hasExactProximalOperators_def]
    exact ⟨fun μ hμ y' ↦ exactProx_of_convex hh continuous_norm hμ y',
      fun μ _ x' ↦ exactProx_closedBall 2 (by norm_num) μ x'⟩
  obtain ⟨hd_bd, hdD, hdQ⟩ := trig_denom_props
  have hA : A ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : E →L[ℝ] E ↦ (T (EuclideanSpace.single 0 (1 : ℝ))) 0) h0
    simp [A] at h1
  have hsched : IsAdmissibleSchedule (1 : ℝ) 2 (1 / 3 : ℝ) 3 := by
    rw [isAdmissibleSchedule_def]
    refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hsq : Real.sqrt (1 + 1) < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    calc 2 * Real.sqrt (1 + 1) < 2 * (3 / 2 : ℝ) := by gcongr
      _ = 3 := by norm_num
  have hS_comp : IsCompact (effDom δ) := by
    have : effDom δ = Metric.closedBall (0 : E) 2 := by
      ext u; rw [mem_effDom_iff_ne_top]; dsimp only [δ]; rw [VariationalAnalysis.charIndicator_def]
      split_ifs with hmem <;> simp [hmem]
    rw [this]; exact isCompact_closedBall 0 2
  have hS_ne : (effDom δ).Nonempty := ⟨0, by
    rw [mem_effDom_iff_ne_top]; dsimp only [δ]
    rw [VariationalAnalysis.charIndicator_of_mem (Metric.mem_closedBall_self (by norm_num))]
    exact EReal.zero_ne_top⟩
  have hδ_lsc : LowerSemicontinuousOn δ (effDom δ) := by
    intro u hu a ha
    have h0 : a < 0 := by
      rwa [show δ u = 0 by
        dsimp only [δ]; rw [VariationalAnalysis.charIndicator_of_mem]
        by_contra hnot
        exact (mem_effDom_iff_ne_top.1 hu) (VariationalAnalysis.charIndicator_of_notMem hnot)] at ha
    refine Filter.Eventually.of_forall fun v ↦ lt_of_lt_of_le h0 ?_
    exact VariationalAnalysis.charIndicator_nonneg _ v
  let x₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let y₀ : E := 0
  let z₀ : E := EuclideanSpace.single 1 (1 : ℝ)
  obtain ⟨xD, yD, zD, lam, hxD0, _, hzD0, htrajD⟩ :=
    exists_fadmmD_trajectory_of_compact_dom hS_comp hS_ne hδ_bot hδ_lsc hg
      (continuous_const.mul continuous_norm) hh zero_le_one hlip hdD hsched
      (by norm_num : (0 : ℝ) < 10) x₀ y₀ z₀
  obtain ⟨α, xQ, yQ, zQ, hxQ0, _, hzQ0, htrajQ⟩ :=
    exists_fadmmQ_trajectory_of_compact_dom hS_comp hS_ne hδ_bot hδ_lsc hg
      (continuous_const.mul continuous_norm) hh zero_le_one hlip hdQ hsched
      (by norm_num : (0 : ℝ) < 10) x₀ y₀ z₀
  have hAn_le : ‖A‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound A (by norm_num) fun u ↦ by
    have hsq : ‖A u‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change (2 * u 0) ^ 2 + (u 1) ^ 2 ≤ 2 ^ 2 * (u 0 ^ 2 + u 1 ^ 2)
      nlinarith [sq_nonneg (u 1)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hbd_of_eff : ∀ x : ℕ → E, (∀ t, x t ∈ effDom δ) →
      IsBoundedTrajectoryObjective f δ g A h d x (9 / 4) (25 / 4) (76 / 25) (104 / 9) := by
    intro x hx_eff
    rw [isBoundedTrajectoryObjective_def]
    refine ⟨by norm_num, by norm_num, fun t ↦ ?_⟩
    have hx_ball : x t ∈ Metric.closedBall (0 : E) 2 := by
      by_contra hnot
      exact (mem_effDom_iff_ne_top.1 (hx_eff t)) (VariationalAnalysis.charIndicator_of_notMem hnot)
    have hxn : ‖x t‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
    have hd0 : 9 / 4 ≤ d (x t) := (hd_bd (x t)).1
    have hd1 : d (x t) ≤ 25 / 4 := (hd_bd (x t)).2
    have hd_pos : 0 < d (x t) := lt_of_lt_of_le (by norm_num) hd0
    have hm : x t ∈ effDom (fractionalObj f δ g A h d) :=
      mem_effDom_fractionalObj_iff.2 ⟨hx_eff t, hd_pos.ne'⟩
    have hF : (fractionalObj f δ g A h d (x t)).toReal =
        ((1 / 2 : ℝ) * ‖x t‖ ^ 2 + 20 - (1 / 2 : ℝ) * ‖x t‖ + ‖A (x t)‖) / d (x t) := by
      rw [toReal_fractionalObj (hδ_bot (x t)) (hx_eff t) hd_pos.ne']
      dsimp only [δ]
      rw [VariationalAnalysis.charIndicator_of_mem hx_ball, EReal.toReal_zero, add_zero]
    have hnum_lo : 19 ≤ (1 / 2 : ℝ) * ‖x t‖ ^ 2 + 20 - (1 / 2 : ℝ) * ‖x t‖ + ‖A (x t)‖ := by
      nlinarith [norm_nonneg (x t), norm_nonneg (A (x t)), sq_nonneg ‖x t‖]
    have hnum_hi : (1 / 2 : ℝ) * ‖x t‖ ^ 2 + 20 - (1 / 2 : ℝ) * ‖x t‖ + ‖A (x t)‖ ≤ 26 := by
      have hAx := (A.le_opNorm (x t)).trans (mul_le_mul hAn_le hxn (norm_nonneg _) (by norm_num))
      nlinarith [norm_nonneg (x t), sq_nonneg (‖x t‖ - 2)]
    refine ⟨hm, hd0, hd1, ?_, ?_⟩
    · rw [hF, le_div_iff₀ hd_pos]; nlinarith
    · rw [hF, div_le_iff₀ hd_pos]; nlinarith
  have htrD := htrajD; rw [isFADMMDTrajectory_def] at htrD
  have htrQ := htrajQ; rw [isFADMMQTrajectory_def] at htrQ
  have hx0_norm : ‖x₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hxD_eff : ∀ t : ℕ, xD t ∈ effDom δ := by
    intro t; induction t with
    | zero =>
      rw [hxD0, mem_effDom_iff_ne_top]; dsimp only [δ]
      rw [VariationalAnalysis.charIndicator_of_mem]
      · exact EReal.zero_ne_top
      · rw [Metric.mem_closedBall, dist_zero_right, hx0_norm]; norm_num
    | succ k ih =>
      obtain ⟨_, _, _, _, hmin⟩ := (htrD k).2.1
      exact mem_effDom_of_isMinOn_add_coe ih (by
        rwa [show (fun u ↦ δ u + _) = majObjD f δ g A d 1 3 2 (yD k) (zD k)
          (penaltySeq 10 1 (1 / 3) k) (lam k) (xD k) _ _ from
            funext fun u ↦ (majObjD_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u).symm])
  have hxQ_eff : ∀ t : ℕ, xQ t ∈ effDom δ := by
    intro t; induction t with
    | zero =>
      rw [hxQ0, mem_effDom_iff_ne_top]; dsimp only [δ]
      rw [VariationalAnalysis.charIndicator_of_mem]
      · exact EReal.zero_ne_top
      · rw [Metric.mem_closedBall, dist_zero_right, hx0_norm]; norm_num
    | succ k ih =>
      obtain ⟨_, _, _, _, hmin⟩ := (htrQ k).2.1
      exact mem_effDom_of_isMinOn_add_coe ih (by
        rwa [show (fun u ↦ δ u + _) = majObjQ f δ g A d 1 3 2 (yQ k) (zQ k)
          (penaltySeq 10 1 (1 / 3) k) (α (k + 1)) (xQ k) _ _ from
            funext fun u ↦ (majObjQ_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u).symm])
  have hbdD := hbd_of_eff xD hxD_eff
  have hbdQ := hbd_of_eff xQ hxQ_eff
  have hz_norm : ‖z₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 1
  have hpenD : IsLargeInitialPenalty 10 (vDown 3 (dualBound (zD 0) 1)) (76 / 25) (9 / 4) := by
    rw [isLargeInitialPenalty_def, hzD0, dualBound_def, hz_norm, vDown_def]; norm_num
  have hpenQ : IsLargeInitialPenalty 10 (vDown 3 (dualBound (zQ 0) 1)) (76 / 25) (9 / 4) := by
    rw [isLargeInitialPenalty_def, hzQ0, dualBound_def, hz_norm, vDown_def]; norm_num
  obtain ⟨_, hCD⟩ := theorem_complexity_D hδ_bot hf hg hh zero_le_one hlip hdD hA hsched
    (by norm_num : (0 : ℝ) < 10) htrajD hbdD hpenD
  obtain ⟨_, hCQ⟩ := theorem_complexity_Q hδ_bot hf hg hdom hh zero_le_one hlip hdQ hA hsched
    (by norm_num : (0 : ℝ) < 10) htrajQ hbdQ hpenQ
  obtain ⟨_, _, _, C_D, hCD_pos, hCD_eps⟩ := hCD rfl
  obtain ⟨_, _, _, C_Q, hCQ_pos, hCQ_eps⟩ := hCQ rfl
  refine ⟨f, δ, g, A, h, d, 1, 5 / 2, 3, 1, 2, 10, 1, 2, 1 / 3, 3, 9 / 4, 25 / 4, 76 / 25, 104 / 9,
    xD, yD, zD, lam, α, xQ, yQ, zQ,
    hδ_bot, hdom, hf, hg, hh, hlip, hprox, hdD, hdQ, hA, rfl, hsched, by norm_num,
    htrajD, hbdD, hpenD, htrajQ, hbdQ, hpenQ,
    ⟨C_D, hCD_pos, fun ε hε T hT ↦ (hCD_eps ε hε T hT).2⟩,
    ⟨C_Q, hCQ_pos, fun ε hε T hT ↦ (hCQ_eps ε hε T hT).2⟩⟩

end Papers.arxiv_2411_07496

end
