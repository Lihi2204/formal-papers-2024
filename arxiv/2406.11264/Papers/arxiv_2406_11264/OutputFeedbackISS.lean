module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.BacksteppingEquiv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Output-Feedback Closed-Loop ISS (Proposition 5.2 and Theorem 5.3)

Establishes `L^∞` input-to-state stability for the observer target system `(35)` and the
closed-loop `(u, uTilde)` and `(u, uHat)` systems coupled via the observer-based output-feedback
control law `(33)`:

* **Proposition 5.2** (`proposition_5_2_observer_target_iss`,
  `proposition_5_2_observer_target_iss_classKL`): `L^∞` ISS of the observer target system `(35)`.
* **Theorem 5.3** (`theorem_5_3_output_feedback_iss`, `theorem_5_3_output_feedback_iss_classKL`,
  `theorem_5_3_output_feedback_closedloop_plant_observer`): `L^∞` ISS of the closed-loop
  plant-observer system under `(33)`.

## Main declarations

* `observerTargetISSConst`, `one_le_observerTargetISSConst`, `observerTargetISSConst_pos`.
* `proposition_5_2_observer_target_iss`, `proposition_5_2_observer_target_iss_classKL`.
* `outputFeedbackISSConst`, `one_le_outputFeedbackISSConst`, `outputFeedbackISSConst_pos`.
* `theorem_5_3_output_feedback_iss`, `theorem_5_3_output_feedback_iss_classKL`,
  `theorem_5_3_output_feedback_closedloop_plant_observer`.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §5
  Proposition `ISS-observer-target`, Theorem `ISS-output-feedback-closedloop`, and §5.2).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Observer Target ISS Constant and Proposition 5.2 -/

/-- Explicit positive ISS gain constant for the observer target system `(35)`. -/
def observerTargetISSConst (q p₀ cUnderVal σ kBar pBar mBar nBar : ℝ) : ℝ :=
  let C3 := errorISSConst q p₀ cUnderVal σ pBar mBar nBar
  max 1 (max ((|p₀| / q) * (C3 + 1))
    ((2 / (cUnderVal - σ)) * ((1 + kBar) * pBar + |p₀| * kBar) * (C3 + 1)))

theorem observerTargetISSConst_def (q p₀ cUnderVal σ kBar pBar mBar nBar : ℝ) :
    observerTargetISSConst q p₀ cUnderVal σ kBar pBar mBar nBar =
      max 1 (max ((|p₀| / q) * (errorISSConst q p₀ cUnderVal σ pBar mBar nBar + 1))
        ((2 / (cUnderVal - σ)) * ((1 + kBar) * pBar + |p₀| * kBar) *
          (errorISSConst q p₀ cUnderVal σ pBar mBar nBar + 1))) := by
  rfl

@[simp]
theorem one_le_observerTargetISSConst (q p₀ cUnderVal σ kBar pBar mBar nBar : ℝ) :
    1 ≤ observerTargetISSConst q p₀ cUnderVal σ kBar pBar mBar nBar :=
  le_max_left _ _

@[simp]
theorem observerTargetISSConst_pos (q p₀ cUnderVal σ kBar pBar mBar nBar : ℝ) :
    0 < observerTargetISSConst q p₀ cUnderVal σ kBar pBar mBar nBar :=
  lt_of_lt_of_le zero_lt_one (one_le_observerTargetISSConst q p₀ cUnderVal σ kBar pBar mBar nBar)

/-- **Proposition 5.2**: `L^∞` ISS of the observer target system
`(35)` driven by the estimation-error boundary trace `uTilde(0, t)` bounded via Theorem 4.4. -/
theorem proposition_5_2_observer_target_iss {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ}
    {f uTilde wHat : ℝ × ℝ → ℝ} {c₀ q p₀ σ T : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) (hp₀ : IsAdmissibleObserverP0 c₀ q p₀)
    (hp : IsObserverGainSol c₀ q p₀ p) (hσ_pos : 0 < σ) (hσ_lt : σ < cUnder lam c₀)
    (hT : 0 < T) (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1))
    (huTilde : IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T)
    (hwHat : IsObserverTargetSol (kernelK c₀ q) p lam c₀ q p₀ dₘ uHat₀ uTilde wHat T) :
    linfNorm01 (fun x ↦ wHat (x, T)) ≤
      observerTargetISSConst q p₀ (cUnder lam c₀) σ
        (kernelMaxNorm (kernelK c₀ q)) (intervalMaxNorm p)
        (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
        (Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) +
          Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
          linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ) := by
  have hK_cont : ContinuousOn (kernelK c₀ q) kernelTriangle :=
    (contDiff_kernelK c₀ q).continuous.continuousOn
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) := (isObserverGainSol_iff.1 hp).1
  have huTilde_cont : ContinuousOn uTilde (qtClosed T) :=
    (isC21On_iff.1 (isErrorSol_iff.1 huTilde).1).1
  have huTilde0_cont : ContinuousOn (fun t ↦ uTilde (0, t)) (Icc (0 : ℝ) T) :=
    huTilde_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      mem_qtClosed_iff.2 ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hKp_cont : ContinuousOn (observerKp (kernelK c₀ q) p p₀) (Icc (0 : ℝ) 1) := by
    have hV := continuousOn_volterraFwd01 hK_cont hp_cont
    have hk0 : ContinuousOn (fun x : ℝ ↦ kernelK c₀ q (x, 0)) (Icc (0 : ℝ) 1) :=
      (contDiff_kernelK c₀ q).continuous.comp (continuous_id.prodMk continuous_const)
      |>.continuousOn
    exact (hV.sub (continuousOn_const.mul hk0)).congr fun x _ ↦ by
      change observerKp (kernelK c₀ q) p p₀ x =
        volterraFwd01 (kernelK c₀ q) p x - p₀ * kernelK c₀ q (x, 0)
      rw [observerKp_apply, volterraFwd01_apply]
      ring
  have hpsi_cont : ContinuousOn
      (fun pt ↦ observerBrevePsi (kernelK c₀ q) p p₀ dₘ pt +
        observerKp (kernelK c₀ q) p p₀ pt.1 * uTilde (0, pt.2))
      (qtClosed T) := by
    have hKp_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ observerKp (kernelK c₀ q) p p₀ pt.1)
        (qtClosed T) := hKp_cont.comp continuousOn_fst fun _ hpt ↦ (mem_qtClosed_iff.1 hpt).1
    have hdm_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ dₘ pt.2) (qtClosed T) :=
      hdₘ.comp continuousOn_snd fun _ hpt ↦ (mem_qtClosed_iff.1 hpt).2
    have huT_prod : ContinuousOn (fun pt : ℝ × ℝ ↦ uTilde (0, pt.2)) (qtClosed T) :=
      huTilde0_cont.comp continuousOn_snd fun _ hpt ↦ (mem_qtClosed_iff.1 hpt).2
    exact ((hKp_prod.mul hdm_prod).add (hKp_prod.mul huT_prod)).congr fun pt _ ↦ by
      rw [observerBrevePsi_eq_observerKp_mul]; rfl
  have hd0'_cont : ContinuousOn (fun t ↦ -p₀ * dₘ t - p₀ * uTilde (0, t)) (Icc (0 : ℝ) T) :=
    (continuousOn_const.mul hdₘ).sub (continuousOn_const.mul huTilde0_cont)
  have hw0_cont : ContinuousOn (volterraFwd01 (kernelK c₀ q) uHat₀) (Icc (0 : ℝ) 1) :=
    continuousOn_volterraFwd01 hK_cont huHat₀
  set σ' : ℝ := (σ + cUnder lam c₀) / 2
  have hσσ' : σ < σ' := by dsimp [σ']; linarith
  have hσ'_pos : 0 < σ' := hσ_pos.trans hσσ'
  have hσ'_lt : σ' < cUnder lam c₀ := by dsimp [σ']; linarith
  have hc_sub_eq : cUnder lam c₀ - σ' = (cUnder lam c₀ - σ) / 2 := by dsimp [σ']; ring
  have hc_inv_eq : 1 / (cUnder lam c₀ - σ') = 2 / (cUnder lam c₀ - σ) := by
    have hne : cUnder lam c₀ - σ ≠ 0 := (sub_pos.2 hσ_lt).ne'
    rw [hc_sub_eq]
    field_simp [hne]
  rw [isObserverTargetSol_def] at hwHat
  have hmain := robinDirichletTarget_exp_weighted_linf_le hT hq hσ'_lt
    (fun _ ht ↦ hlam.cUnder_le ht.1.le) hpsi_cont hd0'_cont continuousOn_const hw0_cont hwHat
  set kBar := kernelMaxNorm (kernelK c₀ q)
  set pBar := intervalMaxNorm p
  set mBar := kernelMaxNorm (kernelM c₀)
  set nBar := kernelMaxNorm (kernelN c₀)
  set C3 := errorISSConst q p₀ (cUnder lam c₀) σ pBar mBar nBar
  set C4 := observerTargetISSConst q p₀ (cUnder lam c₀) σ kBar pBar mBar nBar
  set S : ℝ :=
    Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
      linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ
  set R : ℝ :=
    Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) +
      Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
      linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ
  have hC3_nn : 0 ≤ C3 := (errorISSConst_pos (kernelMaxNorm_nonneg _) (kernelMaxNorm_nonneg _)).le
  have hS_nn : 0 ≤ S := by
    have h1 : 0 ≤ Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) :=
      mul_nonneg (Real.exp_nonneg _) (linfNorm01_nonneg _)
    have h2 : 0 ≤ linfNormSpacetime T f := linfNormSpacetime_nonneg T f
    have h3 : 0 ≤ linfNormTime T d₀ := linfNormTime_nonneg T d₀
    have h4 : 0 ≤ linfNormTime T d₁ := linfNormTime_nonneg T d₁
    have h5 : 0 ≤ linfNormTime T dₘ := linfNormTime_nonneg T dₘ
    linarith
  have hR_nn : 0 ≤ R := by
    have h0 : 0 ≤ Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) :=
      mul_nonneg (Real.exp_nonneg _) (linfNorm01_nonneg _)
    dsimp [R]
    linarith [show 0 ≤ S from hS_nn]
  have hSR : S ≤ R := by
    have h0 : 0 ≤ Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) :=
      mul_nonneg (Real.exp_nonneg _) (linfNorm01_nonneg _)
    dsimp [R, S]
    linarith
  have hexp_nn : 0 ≤ Real.exp (-σ' * T) := Real.exp_nonneg _
  have hC4_ge1 : 1 ≤ C4 := one_le_observerTargetISSConst _ _ _ _ _ _ _ _
  have hC4_rob : (|p₀| / q) * (C3 + 1) ≤ C4 :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC4_psi : (2 / (cUnder lam c₀ - σ)) * ((1 + kBar) * pBar + |p₀| * kBar) * (C3 + 1) ≤ C4 :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hterm_uT : ∀ t ∈ Ioo (0 : ℝ) T,
      Real.exp (-σ' * T) * (Real.exp (σ' * t) * |uTilde (0, t)|) ≤ C3 * S := by
    intro t ht
    have hpt := abs_error_zero_le_of_isErrorSol hlam hp₀ hp hσ_pos hσ_lt hT hf hd₀ hd₁ hdₘ
      hu₀ huHat₀ huTilde (Ioo_subset_Icc_self ht)
    have hexp_diff : Real.exp (-σ' * T) * Real.exp (σ' * t) * Real.exp (-σ * t) ≤
        Real.exp (-σ * T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hdiff_nn : 0 ≤ σ' - σ := sub_nonneg.2 hσσ'.le
      nlinarith [ht.2]
    have hexp_sub : Real.exp (-σ' * T) * Real.exp (σ' * t) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      nlinarith [ht.2]
    have hmul : Real.exp (-σ' * T) * (Real.exp (σ' * t) * |uTilde (0, t)|) ≤
        Real.exp (-σ' * T) * (Real.exp (σ' * t) * (C3 * (Real.exp (-σ * t) *
          linfNorm01 (fun x ↦ u₀ x - uHat₀ x) + linfNormTime T dₘ + linfNormTime T d₀ +
          linfNormTime T d₁ + linfNormSpacetime T f))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpt (Real.exp_nonneg _)) hexp_nn
    have h1 : Real.exp (-σ' * T) * Real.exp (σ' * t) * Real.exp (-σ * t) *
          linfNorm01 (fun x ↦ u₀ x - uHat₀ x) ≤
        Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) :=
      mul_le_mul_of_nonneg_right hexp_diff (linfNorm01_nonneg _)
    have h2 : Real.exp (-σ' * T) * Real.exp (σ' * t) *
          (linfNormTime T dₘ + linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f) ≤
        1 * (linfNormTime T dₘ + linfNormTime T d₀ + linfNormTime T d₁ +
          linfNormSpacetime T f) :=
      mul_le_mul_of_nonneg_right hexp_sub (by
        have ha := linfNormTime_nonneg T dₘ
        have hb := linfNormTime_nonneg T d₀
        have hc := linfNormTime_nonneg T d₁
        have hd := linfNormSpacetime_nonneg T f
        linarith)
    calc Real.exp (-σ' * T) * (Real.exp (σ' * t) * |uTilde (0, t)|)
        ≤ C3 * ((Real.exp (-σ' * T) * Real.exp (σ' * t) * Real.exp (-σ * t)) *
              linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
            (Real.exp (-σ' * T) * Real.exp (σ' * t)) *
              (linfNormTime T dₘ + linfNormTime T d₀ + linfNormTime T d₁ +
                linfNormSpacetime T f)) := by
            refine hmul.trans_eq (by ring)
      _ ≤ C3 * S := by
            refine mul_le_mul_of_nonneg_left ?_ hC3_nn
            linarith
  have hterm_dm : ∀ t ∈ Ioo (0 : ℝ) T,
      Real.exp (-σ' * T) * (Real.exp (σ' * t) * |dₘ t|) ≤ linfNormTime T dₘ := by
    intro t ht
    have hd := abs_le_linfNormTime_of_continuousOn hT hdₘ (Ioo_subset_Icc_self ht)
    have hexp_sub : Real.exp (-σ' * T) * Real.exp (σ' * t) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      nlinarith [ht.2]
    calc Real.exp (-σ' * T) * (Real.exp (σ' * t) * |dₘ t|)
        = (Real.exp (-σ' * T) * Real.exp (σ' * t)) * |dₘ t| := by ring
      _ ≤ 1 * linfNormTime T dₘ := mul_le_mul hexp_sub hd (abs_nonneg _) zero_le_one
      _ = linfNormTime T dₘ := one_mul _
  have hsum_dm_uT : ∀ t ∈ Ioo (0 : ℝ) T,
      Real.exp (-σ' * T) * (Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|)) ≤ (C3 + 1) * S := by
    intro t ht
    have h1 := hterm_dm t ht
    have h2 := hterm_uT t ht
    have hdmS : linfNormTime T dₘ ≤ S := by
      have ha : 0 ≤ Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) :=
        mul_nonneg (Real.exp_nonneg _) (linfNorm01_nonneg _)
      have hb := linfNormSpacetime_nonneg T f
      have hc := linfNormTime_nonneg T d₀
      have hd := linfNormTime_nonneg T d₁
      linarith
    linarith
  have h0_le : Real.exp (-σ' * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) ≤ C4 * R := by
    have hexp_le : Real.exp (-σ' * T) ≤ Real.exp (-σ * T) :=
      Real.exp_le_exp.2 (by nlinarith [hT])
    have hw0_le : Real.exp (-σ' * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) ≤
        Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) :=
      mul_le_mul_of_nonneg_right hexp_le (linfNorm01_nonneg _)
    have hw0_R : Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) ≤ R := by
      dsimp [R]
      linarith [show 0 ≤ S from hS_nn]
    exact (hw0_le.trans hw0_R).trans (le_mul_of_one_le_left hR_nn hC4_ge1)
  have hrob_le : Real.exp (-σ' * T) *
      ((1 / q) * linfNormTime T (fun t ↦ Real.exp (σ' * t) * (-p₀ * dₘ t - p₀ * uTilde (0, t)))) ≤
      C4 * R := by
    have hexp_pos : 0 < Real.exp (σ' * T) := Real.exp_pos _
    have hlinf : linfNormTime T (fun t ↦ Real.exp (σ' * t) * (-p₀ * dₘ t - p₀ * uTilde (0, t))) ≤
        Real.exp (σ' * T) * (|p₀| * ((C3 + 1) * S)) := by
      refine linfNormTime_le_of_forall
        (mul_nonneg hexp_pos.le (mul_nonneg (abs_nonneg p₀) (mul_nonneg (by linarith) hS_nn)))
        fun t ht ↦ ?_
      have hcomb := hsum_dm_uT t ht
      have hmul_exp : Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|) ≤
          Real.exp (σ' * T) * ((C3 + 1) * S) := by
        have h := mul_le_mul_of_nonneg_left hcomb hexp_pos.le
        have hcancel : Real.exp (σ' * T) * Real.exp (-σ' * T) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|)
            = (Real.exp (σ' * T) * Real.exp (-σ' * T)) *
                (Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|)) := by
                rw [hcancel, one_mul]
          _ = Real.exp (σ' * T) *
                (Real.exp (-σ' * T) * (Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|))) := by
                ring
          _ ≤ Real.exp (σ' * T) * ((C3 + 1) * S) := h
      rw [abs_mul, abs_of_pos (Real.exp_pos (σ' * t))]
      have hab : |-p₀ * dₘ t - p₀ * uTilde (0, t)| ≤ |p₀| * (|dₘ t| + |uTilde (0, t)|) := by
        calc |-p₀ * dₘ t - p₀ * uTilde (0, t)|
            = |-(p₀ * (dₘ t + uTilde (0, t)))| := by ring_nf
          _ = |p₀ * (dₘ t + uTilde (0, t))| := abs_neg _
          _ = |p₀| * |dₘ t + uTilde (0, t)| := abs_mul _ _
          _ ≤ |p₀| * (|dₘ t| + |uTilde (0, t)|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      calc Real.exp (σ' * t) * |-p₀ * dₘ t - p₀ * uTilde (0, t)|
          ≤ Real.exp (σ' * t) * (|p₀| * (|dₘ t| + |uTilde (0, t)|)) :=
            mul_le_mul_of_nonneg_left hab (Real.exp_nonneg _)
        _ = |p₀| * (Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|)) := by ring
        _ ≤ |p₀| * (Real.exp (σ' * T) * ((C3 + 1) * S)) :=
            mul_le_mul_of_nonneg_left hmul_exp (abs_nonneg _)
        _ = Real.exp (σ' * T) * (|p₀| * ((C3 + 1) * S)) := by ring
    have hexp_cancel : Real.exp (-σ' * T) * Real.exp (σ' * T) = 1 := by
      rw [← Real.exp_add]; simp
    have hcoeff_nn : 0 ≤ |p₀| / q := div_nonneg (abs_nonneg _) hq.le
    calc Real.exp (-σ' * T) * ((1 / q) *
          linfNormTime T (fun t ↦ Real.exp (σ' * t) * (-p₀ * dₘ t - p₀ * uTilde (0, t))))
        ≤ Real.exp (-σ' * T) * ((1 / q) * (Real.exp (σ' * T) * (|p₀| * ((C3 + 1) * S)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlinf (div_nonneg zero_le_one hq.le)) hexp_nn
      _ = (Real.exp (-σ' * T) * Real.exp (σ' * T)) * ((|p₀| / q) * (C3 + 1) * S) := by ring
      _ = (|p₀| / q) * (C3 + 1) * S := by rw [hexp_cancel, one_mul]
      _ ≤ C4 * R := mul_le_mul hC4_rob hSR hS_nn (by positivity)
  have hdir_le : Real.exp (-σ' * T) *
      linfNormTime T (fun t ↦ Real.exp (σ' * t) * (0 : ℝ → ℝ) t) ≤ C4 * R := by
    have hzero : linfNormTime T (fun t ↦ Real.exp (σ' * t) * (0 : ℝ → ℝ) t) = 0 :=
      le_antisymm (linfNormTime_le_of_forall le_rfl fun _ _ ↦ by simp) (linfNormTime_nonneg _ _)
    rw [hzero, mul_zero]
    exact mul_nonneg (by linarith) hR_nn
  have hpsi_le : Real.exp (-σ' * T) * ((1 / (cUnder lam c₀ - σ')) *
      linfNormSpacetime T (fun pt ↦ Real.exp (σ' * pt.2) *
        (observerBrevePsi (kernelK c₀ q) p p₀ dₘ pt +
          observerKp (kernelK c₀ q) p p₀ pt.1 * uTilde (0, pt.2)))) ≤
      C4 * R := by
    have hKp_bound : 0 ≤ (1 + kBar) * pBar + |p₀| * kBar :=
      add_nonneg (mul_nonneg (by linarith [kernelMaxNorm_nonneg (kernelK c₀ q)])
        (intervalMaxNorm_nonneg p)) (mul_nonneg (abs_nonneg p₀) (kernelMaxNorm_nonneg _))
    have hexp_pos : 0 < Real.exp (σ' * T) := Real.exp_pos _
    have hlinf : linfNormSpacetime T (fun pt ↦ Real.exp (σ' * pt.2) *
          (observerBrevePsi (kernelK c₀ q) p p₀ dₘ pt +
            observerKp (kernelK c₀ q) p p₀ pt.1 * uTilde (0, pt.2))) ≤
        Real.exp (σ' * T) * (((1 + kBar) * pBar + |p₀| * kBar) * ((C3 + 1) * S)) := by
      refine linfNormSpacetime_le_of_forall
        (mul_nonneg hexp_pos.le (mul_nonneg hKp_bound (mul_nonneg (by linarith) hS_nn)))
        fun ⟨x, t⟩ hpt ↦ ?_
      obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
      have hKp_pt := abs_observerKp_le (p₀ := p₀) hK_cont hp_cont (Ioo_subset_Icc_self hx)
      have hcomb := hsum_dm_uT t ht
      have hcancel : Real.exp (σ' * T) * Real.exp (-σ' * T) = 1 := by
        rw [← Real.exp_add]; simp
      have hmul_exp : Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|) ≤
          Real.exp (σ' * T) * ((C3 + 1) * S) := by
        have h := mul_le_mul_of_nonneg_left hcomb hexp_pos.le
        calc Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|)
            = (Real.exp (σ' * T) * Real.exp (-σ' * T)) *
                (Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|)) := by
                rw [hcancel, one_mul]
          _ = Real.exp (σ' * T) *
                (Real.exp (-σ' * T) * (Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|))) := by
                ring
          _ ≤ Real.exp (σ' * T) * ((C3 + 1) * S) := h
      rw [observerBrevePsi_eq_observerKp_mul, ← mul_add, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos (σ' * t))]
      calc Real.exp (σ' * t) * (|observerKp (kernelK c₀ q) p p₀ x| * |dₘ t + uTilde (0, t)|)
          ≤ Real.exp (σ' * t) * (((1 + kBar) * pBar + |p₀| * kBar) * (|dₘ t| + |uTilde (0, t)|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hKp_pt (abs_add_le _ _) (abs_nonneg _) hKp_bound)
              (Real.exp_nonneg _)
        _ = ((1 + kBar) * pBar + |p₀| * kBar) *
              (Real.exp (σ' * t) * (|dₘ t| + |uTilde (0, t)|)) := by ring
        _ ≤ ((1 + kBar) * pBar + |p₀| * kBar) * (Real.exp (σ' * T) * ((C3 + 1) * S)) :=
            mul_le_mul_of_nonneg_left hmul_exp hKp_bound
        _ = Real.exp (σ' * T) * (((1 + kBar) * pBar + |p₀| * kBar) * ((C3 + 1) * S)) := by ring
    have hexp_cancel : Real.exp (-σ' * T) * Real.exp (σ' * T) = 1 := by
      rw [← Real.exp_add]; simp
    have hinv_nn : 0 ≤ 1 / (cUnder lam c₀ - σ') := div_nonneg zero_le_one (sub_pos.2 hσ'_lt).le
    calc Real.exp (-σ' * T) * ((1 / (cUnder lam c₀ - σ')) *
          linfNormSpacetime T (fun pt ↦ Real.exp (σ' * pt.2) *
            (observerBrevePsi (kernelK c₀ q) p p₀ dₘ pt +
              observerKp (kernelK c₀ q) p p₀ pt.1 * uTilde (0, pt.2))))
        ≤ Real.exp (-σ' * T) * ((1 / (cUnder lam c₀ - σ')) *
            (Real.exp (σ' * T) * (((1 + kBar) * pBar + |p₀| * kBar) * ((C3 + 1) * S)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlinf hinv_nn) hexp_nn
      _ = (Real.exp (-σ' * T) * Real.exp (σ' * T)) *
            ((1 / (cUnder lam c₀ - σ')) * ((1 + kBar) * pBar + |p₀| * kBar) * (C3 + 1) * S) := by
            ring
      _ = (2 / (cUnder lam c₀ - σ)) * ((1 + kBar) * pBar + |p₀| * kBar) * (C3 + 1) * S := by
            rw [hexp_cancel, one_mul, hc_inv_eq]
      _ ≤ C4 * R := mul_le_mul hC4_psi hSR hS_nn (by positivity)
  refine hmain.trans ?_
  rw [mul_max_of_nonneg _ _ hexp_nn, mul_max_of_nonneg _ _ hexp_nn,
    mul_max_of_nonneg _ _ hexp_nn]
  exact max_le h0_le (max_le hrob_le (max_le hdir_le hpsi_le))

/-- Comparison-function (`ODE.IsClassKL` / `ODE.IsClassK`) formulation of Proposition 5.2 uniform
over all horizons `T > 0`. -/
theorem proposition_5_2_observer_target_iss_classKL {lam p : ℝ → ℝ} {c₀ q p₀ : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) (hp₀ : IsAdmissibleObserverP0 c₀ q p₀)
    (hp : IsObserverGainSol c₀ q p₀ p) :
    ∃ (β₀ β₁ : ℝ → ℝ → ℝ) (γ₀ γ₁ γ₂ γ₃ : ℝ → ℝ),
      ODE.IsClassKL β₀ ∧ ODE.IsClassKL β₁ ∧
      ODE.IsClassK γ₀ ∧ ODE.IsClassK γ₁ ∧ ODE.IsClassK γ₂ ∧ ODE.IsClassK γ₃ ∧
      ∀ {T : ℝ}, 0 < T → ∀ {d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ} {f uTilde wHat : ℝ × ℝ → ℝ},
        ContinuousOn f (qtClosed T) → ContinuousOn d₀ (Icc (0 : ℝ) T) →
        ContinuousOn d₁ (Icc (0 : ℝ) T) → ContinuousOn dₘ (Icc (0 : ℝ) T) →
        ContinuousOn u₀ (Icc (0 : ℝ) 1) → ContinuousOn uHat₀ (Icc (0 : ℝ) 1) →
        IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T →
        IsObserverTargetSol (kernelK c₀ q) p lam c₀ q p₀ dₘ uHat₀ uTilde wHat T →
        linfNorm01 (fun x ↦ wHat (x, T)) ≤
          β₀ (linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀)) T +
            β₁ (linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) T +
            γ₀ (linfNormSpacetime T f) + γ₁ (linfNormTime T d₀) +
            γ₂ (linfNormTime T d₁) + γ₃ (linfNormTime T dₘ) := by
  set σ : ℝ := cUnder lam c₀ / 2
  have hc_pos : 0 < cUnder lam c₀ := hlam.cUnder_pos
  have hσ_pos : 0 < σ := half_pos hc_pos
  have hσ_lt : σ < cUnder lam c₀ := half_lt_self hc_pos
  set C4 : ℝ := observerTargetISSConst q p₀ (cUnder lam c₀) σ
    (kernelMaxNorm (kernelK c₀ q)) (intervalMaxNorm p)
    (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀))
  have hC4_pos : 0 < C4 := observerTargetISSConst_pos _ _ _ _ _ _ _ _
  refine ⟨fun r t ↦ C4 * r * Real.exp (-σ * t), fun r t ↦ C4 * r * Real.exp (-σ * t),
    fun r ↦ C4 * r, fun r ↦ C4 * r, fun r ↦ C4 * r, fun r ↦ C4 * r,
    ODE.isClassKL_mul_exp hC4_pos hσ_pos, ODE.isClassKL_mul_exp hC4_pos hσ_pos,
    ODE.isClassK_mul_left hC4_pos, ODE.isClassK_mul_left hC4_pos,
    ODE.isClassK_mul_left hC4_pos, ODE.isClassK_mul_left hC4_pos,
    fun {T} hT {d₀ d₁ dₘ u₀ uHat₀ f uTilde wHat}
      hf hd₀ hd₁ hdₘ hu₀ huHat₀ huTilde hwHat ↦ ?_⟩
  have hbd := proposition_5_2_observer_target_iss hlam hq hp₀ hp hσ_pos hσ_lt hT
    hf hd₀ hd₁ hdₘ hu₀ huHat₀ huTilde hwHat
  linarith

/-! ### 2. Output-Feedback Closed-Loop ISS Constant and Theorem 5.3 -/

/-- Explicit positive ISS gain constant for the closed-loop system `(1)` + `(21)` under `(33)`. -/
def outputFeedbackISSConst (q p₀ cUnderVal σ kBar lBar pBar mBar nBar : ℝ) : ℝ :=
  4 * (1 + lBar) * observerTargetISSConst q p₀ cUnderVal σ kBar pBar mBar nBar * (1 + kBar) +
    2 * errorISSConst q p₀ cUnderVal σ pBar mBar nBar

theorem outputFeedbackISSConst_def (q p₀ cUnderVal σ kBar lBar pBar mBar nBar : ℝ) :
    outputFeedbackISSConst q p₀ cUnderVal σ kBar lBar pBar mBar nBar =
      4 * (1 + lBar) * observerTargetISSConst q p₀ cUnderVal σ kBar pBar mBar nBar * (1 + kBar) +
        2 * errorISSConst q p₀ cUnderVal σ pBar mBar nBar := by
  rfl

theorem one_le_outputFeedbackISSConst {q p₀ cUnderVal σ kBar lBar pBar mBar nBar : ℝ}
    (hk : 0 ≤ kBar) (hl : 0 ≤ lBar) (hm : 0 ≤ mBar) (hn : 0 ≤ nBar) :
    1 ≤ outputFeedbackISSConst q p₀ cUnderVal σ kBar lBar pBar mBar nBar := by
  rw [outputFeedbackISSConst_def]
  have hC4 := one_le_observerTargetISSConst q p₀ cUnderVal σ kBar pBar mBar nBar
  have hC3 := one_le_errorISSConst (q := q) (p₀ := p₀) (cUnderVal := cUnderVal)
    (σ := σ) (pBar := pBar) hm hn
  have h12 := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + lBar) hC4
  have h123 := one_le_mul_of_one_le_of_one_le h12 (by linarith : 1 ≤ 1 + kBar)
  linarith

theorem outputFeedbackISSConst_pos {q p₀ cUnderVal σ kBar lBar pBar mBar nBar : ℝ}
    (hk : 0 ≤ kBar) (hl : 0 ≤ lBar) (hm : 0 ≤ mBar) (hn : 0 ≤ nBar) :
    0 < outputFeedbackISSConst q p₀ cUnderVal σ kBar lBar pBar mBar nBar :=
  lt_of_lt_of_le zero_lt_one (one_le_outputFeedbackISSConst hk hl hm hn)

private theorem uHat_iss_le {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ}
    {f u uHat : ℝ × ℝ → ℝ} {c₀ q p₀ σ T : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) (hp₀ : IsAdmissibleObserverP0 c₀ q p₀)
    (hp : IsObserverGainSol c₀ q p₀ p) (hσ_pos : 0 < σ) (hσ_lt : σ < cUnder lam c₀)
    (hT : 0 < T) (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1))
    (hu : IsPlantSol lam q f d₀ d₁ u₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u T)
    (huHat : IsObserverSol lam q p₀ p dₘ uHat₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u uHat T) :
    linfNorm01 (fun x ↦ uHat (x, T)) ≤
      (1 + kernelMaxNorm (kernelL c₀ q)) *
        observerTargetISSConst q p₀ (cUnder lam c₀) σ
          (kernelMaxNorm (kernelK c₀ q)) (intervalMaxNorm p)
          (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
        (Real.exp (-σ * T) * ((1 + kernelMaxNorm (kernelK c₀ q)) * linfNorm01 uHat₀) +
          Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
          linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ) := by
  have hlamT : ContinuousOn lam (Icc (0 : ℝ) T) :=
    (isAdmissibleLambda_iff.1 hlam).1.mono fun _ ht ↦ ht.1
  have hK_cont : ContinuousOn (kernelK c₀ q) kernelTriangle :=
    (contDiff_kernelK c₀ q).continuous.continuousOn
  have hL_cont : ContinuousOn (kernelL c₀ q) kernelTriangle :=
    (contDiff_kernelL c₀ q).continuous.continuousOn
  have hu_cont : ContinuousOn u (qtClosed T) := (isC21On_iff.1 (isPlantSol_iff.1 hu).1).1
  have huHat_cont : ContinuousOn uHat (qtClosed T) :=
    (isC21On_iff.1 (isObserverSol_iff.1 huHat).1).1
  have hu0_cont : ContinuousOn (fun t ↦ u (0, t)) (Ioo (0 : ℝ) T) :=
    hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦
      mem_qtClosed_iff.2 ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self ht⟩
  set uTilde := fun pt ↦ u pt - uHat pt
  have huTilde_sol : IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T :=
    hu.sub_isObserverSol_isErrorSol huHat
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) := (isObserverGainSol_iff.1 hp).1
  set wHat := volterraFwd (kernelK c₀ q) uHat
  have hwHat_sol : IsObserverTargetSol (kernelK c₀ q) p lam c₀ q p₀ dₘ uHat₀ uTilde wHat T :=
    lemma_5_1_observer_to_target hp_cont hlamT hdₘ hu0_cont huHat
  have hwHat_cont : ContinuousOn wHat (qtClosed T) :=
    (isC21On_iff.1 (isObserverTargetSol_iff.1 hwHat_sol).1).1
  have hwHatT_cont : ContinuousOn (fun x ↦ wHat (x, T)) (Icc (0 : ℝ) 1) :=
    hwHat_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨hT.le, le_rfl⟩⟩
  have hinv_T : ∀ x ∈ Ioo (0 : ℝ) 1,
      uHat (x, T) = volterraBwd01 (kernelL c₀ q) (fun z ↦ wHat (z, T)) x := fun x hx ↦ by
    have hmem : (x, T) ∈ qtClosed T :=
      mem_qtClosed_iff.2 ⟨Ioo_subset_Icc_self hx, ⟨hT.le, le_rfl⟩⟩
    have h := (volterraBwd_volterraFwd_kernelK_eqOn (c₀ := c₀) (q := q) huHat_cont hmem).symm
    change uHat (x, T) = volterraBwd (kernelL c₀ q) wHat (x, T) at h
    rw [volterraBwd_apply] at h
    rw [h, volterraBwd01_apply]
  have huHat_le_bwd : linfNorm01 (fun x ↦ uHat (x, T)) ≤
      linfNorm01 (volterraBwd01 (kernelL c₀ q) (fun z ↦ wHat (z, T))) :=
    linfNorm01_le_of_forall (linfNorm01_nonneg _) fun x hx ↦ by
      rw [hinv_T x hx]
      exact abs_le_linfNorm01_of_continuousOn (continuousOn_volterraBwd01 hL_cont hwHatT_cont)
        (Ioo_subset_Icc_self hx)
  have hbwd_le : linfNorm01 (volterraBwd01 (kernelL c₀ q) (fun z ↦ wHat (z, T))) ≤
      (1 + kernelMaxNorm (kernelL c₀ q)) * linfNorm01 (fun x ↦ wHat (x, T)) :=
    linfNorm01_volterraBwd01_le hL_cont hwHatT_cont
  have hwHat_iss := proposition_5_2_observer_target_iss hlam hq hp₀ hp hσ_pos hσ_lt hT
    hf hd₀ hd₁ hdₘ hu₀ huHat₀ huTilde_sol hwHat_sol
  have hw0_le : linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) ≤
      (1 + kernelMaxNorm (kernelK c₀ q)) * linfNorm01 uHat₀ :=
    linfNorm01_volterraFwd01_le hK_cont huHat₀
  have hl_nn : 0 ≤ 1 + kernelMaxNorm (kernelL c₀ q) := by
    linarith [kernelMaxNorm_nonneg (kernelL c₀ q)]
  have hC4_nn : 0 ≤ observerTargetISSConst q p₀ (cUnder lam c₀) σ
      (kernelMaxNorm (kernelK c₀ q)) (intervalMaxNorm p)
      (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) :=
    (observerTargetISSConst_pos _ _ _ _ _ _ _ _).le
  have hexp_hw : Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) ≤
      Real.exp (-σ * T) * ((1 + kernelMaxNorm (kernelK c₀ q)) * linfNorm01 uHat₀) :=
    mul_le_mul_of_nonneg_left hw0_le (Real.exp_nonneg _)
  calc linfNorm01 (fun x ↦ uHat (x, T))
      ≤ (1 + kernelMaxNorm (kernelL c₀ q)) * linfNorm01 (fun x ↦ wHat (x, T)) :=
          huHat_le_bwd.trans hbwd_le
    _ ≤ (1 + kernelMaxNorm (kernelL c₀ q)) *
          (observerTargetISSConst q p₀ (cUnder lam c₀) σ
              (kernelMaxNorm (kernelK c₀ q)) (intervalMaxNorm p)
              (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
            (Real.exp (-σ * T) * linfNorm01 (volterraFwd01 (kernelK c₀ q) uHat₀) +
              Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
              linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ +
              linfNormTime T dₘ)) :=
          mul_le_mul_of_nonneg_left hwHat_iss hl_nn
    _ ≤ (1 + kernelMaxNorm (kernelL c₀ q)) *
          (observerTargetISSConst q p₀ (cUnder lam c₀) σ
              (kernelMaxNorm (kernelK c₀ q)) (intervalMaxNorm p)
              (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
            (Real.exp (-σ * T) * ((1 + kernelMaxNorm (kernelK c₀ q)) * linfNorm01 uHat₀) +
              Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
              linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ +
              linfNormTime T dₘ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith [hexp_hw]) hC4_nn) hl_nn
    _ = _ := by ring

/-- **Theorem 5.3**: under the output-feedback control
law `(33)`, the coupled closed-loop `(u, uTilde)` system is ISS in the spatial `L^∞(0, 1)` norm
with respect to `f`, `d₀`, `d₁`, and `dₘ`. -/
theorem theorem_5_3_output_feedback_iss {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ}
    {f u uHat : ℝ × ℝ → ℝ} {c₀ q p₀ σ T : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) (hp₀ : IsAdmissibleObserverP0 c₀ q p₀)
    (hp : IsObserverGainSol c₀ q p₀ p) (hσ_pos : 0 < σ) (hσ_lt : σ < cUnder lam c₀)
    (hT : 0 < T) (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1))
    (hu : IsPlantSol lam q f d₀ d₁ u₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u T)
    (huHat : IsObserverSol lam q p₀ p dₘ uHat₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u uHat T) :
    linfNorm01 (fun x ↦ u (x, T)) + linfNorm01 (fun x ↦ u (x, T) - uHat (x, T)) ≤
      outputFeedbackISSConst q p₀ (cUnder lam c₀) σ
        (kernelMaxNorm (kernelK c₀ q)) (kernelMaxNorm (kernelL c₀ q))
        (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
        (Real.exp (-σ * T) * linfNorm01 u₀ +
          Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
          linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ) := by
  have hu_cont : ContinuousOn u (qtClosed T) := (isC21On_iff.1 (isPlantSol_iff.1 hu).1).1
  have huHat_cont : ContinuousOn uHat (qtClosed T) :=
    (isC21On_iff.1 (isObserverSol_iff.1 huHat).1).1
  have huT_cont : ContinuousOn (fun x ↦ u (x, T)) (Icc (0 : ℝ) 1) :=
    hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨hT.le, le_rfl⟩⟩
  have huHatT_cont : ContinuousOn (fun x ↦ uHat (x, T)) (Icc (0 : ℝ) 1) :=
    huHat_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨hT.le, le_rfl⟩⟩
  set uTilde := fun pt ↦ u pt - uHat pt
  have huTilde_sol : IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T :=
    hu.sub_isObserverSol_isErrorSol huHat
  have huTilde_iss := theorem_4_4_error_iss hlam hp₀ hp hσ_pos hσ_lt hT
    hf hd₀ hd₁ hdₘ hu₀ huHat₀ huTilde_sol
  have huHat_iss := uHat_iss_le hlam hq hp₀ hp hσ_pos hσ_lt hT
    hf hd₀ hd₁ hdₘ hu₀ huHat₀ hu huHat
  have huHat0_le : linfNorm01 uHat₀ ≤ linfNorm01 u₀ + linfNorm01 (fun x ↦ u₀ x - uHat₀ x) := by
    have heq : uHat₀ = fun x ↦ u₀ x - (u₀ x - uHat₀ x) := by ext x; ring
    have hdiff : ContinuousOn (fun x ↦ u₀ x - uHat₀ x) (Icc (0 : ℝ) 1) := hu₀.sub huHat₀
    have hsub := linfNorm01_sub_le hu₀ hdiff
    rw [← heq] at hsub
    exact hsub
  have huT_tri : linfNorm01 (fun x ↦ u (x, T)) ≤
      linfNorm01 (fun x ↦ uHat (x, T)) + linfNorm01 (fun x ↦ uTilde (x, T)) := by
    have heq : (fun x ↦ u (x, T)) = fun x ↦ uHat (x, T) + uTilde (x, T) := by
      ext x; dsimp [uTilde]; ring
    have hdiff : ContinuousOn (fun x ↦ uTilde (x, T)) (Icc (0 : ℝ) 1) := huT_cont.sub huHatT_cont
    have hadd := linfNorm01_add_le huHatT_cont hdiff
    rw [← heq] at hadd
    exact hadd
  set kBar := kernelMaxNorm (kernelK c₀ q)
  set lBar := kernelMaxNorm (kernelL c₀ q)
  set pBar := intervalMaxNorm p
  set mBar := kernelMaxNorm (kernelM c₀)
  set nBar := kernelMaxNorm (kernelN c₀)
  set C4 := observerTargetISSConst q p₀ (cUnder lam c₀) σ kBar pBar mBar nBar
  set C3 := errorISSConst q p₀ (cUnder lam c₀) σ pBar mBar nBar
  set S : ℝ :=
    Real.exp (-σ * T) * linfNorm01 u₀ +
      Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
      linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ
  have hk1 : 1 ≤ 1 + kBar := by linarith [kernelMaxNorm_nonneg (kernelK c₀ q)]
  have hl_nn : 0 ≤ 1 + lBar := by linarith [kernelMaxNorm_nonneg (kernelL c₀ q)]
  have hC4_nn : 0 ≤ C4 := (observerTargetISSConst_pos _ _ _ _ _ _ _ _).le
  have hexp_nn : 0 ≤ Real.exp (-σ * T) := Real.exp_nonneg _
  have huT0_nn : 0 ≤ Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) :=
    mul_nonneg hexp_nn (linfNorm01_nonneg _)
  have hf_nn : 0 ≤ linfNormSpacetime T f := linfNormSpacetime_nonneg T f
  have hd0_nn : 0 ≤ linfNormTime T d₀ := linfNormTime_nonneg T d₀
  have hd1_nn : 0 ≤ linfNormTime T d₁ := linfNormTime_nonneg T d₁
  have hdm_nn : 0 ≤ linfNormTime T dₘ := linfNormTime_nonneg T dₘ
  have hu0_nn : 0 ≤ Real.exp (-σ * T) * linfNorm01 u₀ := mul_nonneg hexp_nn (linfNorm01_nonneg _)
  have hS_nn : 0 ≤ S := by linarith
  have hw0_S : Real.exp (-σ * T) * ((1 + kBar) * linfNorm01 uHat₀) +
      Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
      linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ ≤
      2 * (1 + kBar) * S := by
    have h0 : Real.exp (-σ * T) * ((1 + kBar) * linfNorm01 uHat₀) ≤
        (1 + kBar) * (Real.exp (-σ * T) * linfNorm01 u₀ +
          Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) := by
      have hb := mul_le_mul_of_nonneg_left huHat0_le hexp_nn
      have hc := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1 + kBar)
      linarith
    have h1 := le_mul_of_one_le_left huT0_nn hk1
    have h2 := le_mul_of_one_le_left hf_nn hk1
    have h3 := le_mul_of_one_le_left hd0_nn hk1
    have h4 := le_mul_of_one_le_left hd1_nn hk1
    have h5 := le_mul_of_one_le_left hdm_nn hk1
    have hsum : Real.exp (-σ * T) * ((1 + kBar) * linfNorm01 uHat₀) +
        Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
        linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ ≤
        (1 + kBar) * (S + Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) := by
      linarith
    have h2S : S + Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) ≤ 2 * S := by
      linarith
    have hcomb := mul_le_mul_of_nonneg_left h2S (by linarith : 0 ≤ 1 + kBar)
    linarith
  have huHat_bd : linfNorm01 (fun x ↦ uHat (x, T)) ≤ 2 * (1 + lBar) * C4 * (1 + kBar) * S := by
    refine huHat_iss.trans ?_
    have hle := mul_le_mul_of_nonneg_left hw0_S (mul_nonneg hl_nn hC4_nn)
    linarith
  have huTilde_bd : linfNorm01 (fun x ↦ uTilde (x, T)) ≤ C3 * S := by
    refine huTilde_iss.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · linarith
    · exact (errorISSConst_pos (kernelMaxNorm_nonneg _) (kernelMaxNorm_nonneg _)).le
  have h4le : 2 * (1 + lBar) * C4 * (1 + kBar) * S ≤ 4 * (1 + lBar) * C4 * (1 + kBar) * S := by
    have hterm_nn : 0 ≤ (1 + lBar) * C4 * (1 + kBar) * S :=
      mul_nonneg (mul_nonneg (mul_nonneg hl_nn hC4_nn) (by linarith)) hS_nn
    linarith
  rw [outputFeedbackISSConst_def]
  calc linfNorm01 (fun x ↦ u (x, T)) + linfNorm01 (fun x ↦ u (x, T) - uHat (x, T))
      ≤ (linfNorm01 (fun x ↦ uHat (x, T)) + linfNorm01 (fun x ↦ uTilde (x, T))) +
          linfNorm01 (fun x ↦ uTilde (x, T)) := add_le_add huT_tri le_rfl
    _ ≤ 2 * (1 + lBar) * C4 * (1 + kBar) * S + 2 * (C3 * S) := by linarith
    _ ≤ 4 * (1 + lBar) * C4 * (1 + kBar) * S + 2 * (C3 * S) := add_le_add h4le le_rfl
    _ = (4 * (1 + lBar) * C4 * (1 + kBar) + 2 * C3) * S := by ring

/-- Comparison-function (`ODE.IsClassKL` / `ODE.IsClassK`) formulation of Theorem 5.3 uniform over
all horizons `T > 0`. -/
theorem theorem_5_3_output_feedback_iss_classKL {lam p : ℝ → ℝ} {c₀ q p₀ : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) (hp₀ : IsAdmissibleObserverP0 c₀ q p₀)
    (hp : IsObserverGainSol c₀ q p₀ p) :
    ∃ (β₀ β₁ : ℝ → ℝ → ℝ) (γ₀ γ₁ γ₂ γ₃ : ℝ → ℝ),
      ODE.IsClassKL β₀ ∧ ODE.IsClassKL β₁ ∧
      ODE.IsClassK γ₀ ∧ ODE.IsClassK γ₁ ∧ ODE.IsClassK γ₂ ∧ ODE.IsClassK γ₃ ∧
      ∀ {T : ℝ}, 0 < T → ∀ {d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ} {f u uHat : ℝ × ℝ → ℝ},
        ContinuousOn f (qtClosed T) → ContinuousOn d₀ (Icc (0 : ℝ) T) →
        ContinuousOn d₁ (Icc (0 : ℝ) T) → ContinuousOn dₘ (Icc (0 : ℝ) T) →
        ContinuousOn u₀ (Icc (0 : ℝ) 1) → ContinuousOn uHat₀ (Icc (0 : ℝ) 1) →
        IsPlantSol lam q f d₀ d₁ u₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u T →
        IsObserverSol lam q p₀ p dₘ uHat₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u uHat T →
        linfNorm01 (fun x ↦ u (x, T)) + linfNorm01 (fun x ↦ u (x, T) - uHat (x, T)) ≤
          β₀ (linfNorm01 u₀) T + β₁ (linfNorm01 (fun x ↦ u₀ x - uHat₀ x)) T +
            γ₀ (linfNormSpacetime T f) + γ₁ (linfNormTime T d₀) +
            γ₂ (linfNormTime T d₁) + γ₃ (linfNormTime T dₘ) := by
  set σ : ℝ := cUnder lam c₀ / 2
  have hc_pos : 0 < cUnder lam c₀ := hlam.cUnder_pos
  have hσ_pos : 0 < σ := half_pos hc_pos
  have hσ_lt : σ < cUnder lam c₀ := half_lt_self hc_pos
  set C5 : ℝ := outputFeedbackISSConst q p₀ (cUnder lam c₀) σ
    (kernelMaxNorm (kernelK c₀ q)) (kernelMaxNorm (kernelL c₀ q))
    (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀))
  have hC5_pos : 0 < C5 := outputFeedbackISSConst_pos (kernelMaxNorm_nonneg _)
    (kernelMaxNorm_nonneg _) (kernelMaxNorm_nonneg _) (kernelMaxNorm_nonneg _)
  refine ⟨fun r t ↦ C5 * r * Real.exp (-σ * t), fun r t ↦ C5 * r * Real.exp (-σ * t),
    fun r ↦ C5 * r, fun r ↦ C5 * r, fun r ↦ C5 * r, fun r ↦ C5 * r,
    ODE.isClassKL_mul_exp hC5_pos hσ_pos, ODE.isClassKL_mul_exp hC5_pos hσ_pos,
    ODE.isClassK_mul_left hC5_pos, ODE.isClassK_mul_left hC5_pos,
    ODE.isClassK_mul_left hC5_pos, ODE.isClassK_mul_left hC5_pos,
    fun {T} hT {d₀ d₁ dₘ u₀ uHat₀ f u uHat} hf hd₀ hd₁ hdₘ hu₀ huHat₀ hu huHat ↦ ?_⟩
  have hbd := theorem_5_3_output_feedback_iss hlam hq hp₀ hp hσ_pos hσ_lt hT
    hf hd₀ hd₁ hdₘ hu₀ huHat₀ hu huHat
  linarith

/-- Corollary of Theorem 5.3 expressed directly in the coupled plant-observer norm
`‖u[T]‖_{L^∞(0,1)} + ‖uHat[T]‖_{L^∞(0,1)}` and initial norms `‖u₀‖` and `‖uHat₀‖`. -/
theorem theorem_5_3_output_feedback_closedloop_plant_observer
    {lam d₀ d₁ dₘ u₀ uHat₀ p : ℝ → ℝ} {f u uHat : ℝ × ℝ → ℝ} {c₀ q p₀ σ T : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) (hp₀ : IsAdmissibleObserverP0 c₀ q p₀)
    (hp : IsObserverGainSol c₀ q p₀ p) (hσ_pos : 0 < σ) (hσ_lt : σ < cUnder lam c₀)
    (hT : 0 < T) (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T))
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) (huHat₀ : ContinuousOn uHat₀ (Icc (0 : ℝ) 1))
    (hu : IsPlantSol lam q f d₀ d₁ u₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u T)
    (huHat : IsObserverSol lam q p₀ p dₘ uHat₀ (outputFeedbackLaw (kernelK c₀ q) uHat) u uHat T) :
    linfNorm01 (fun x ↦ u (x, T)) + linfNorm01 (fun x ↦ uHat (x, T)) ≤
      outputFeedbackISSConst q p₀ (cUnder lam c₀) σ
        (kernelMaxNorm (kernelK c₀ q)) (kernelMaxNorm (kernelL c₀ q))
        (intervalMaxNorm p) (kernelMaxNorm (kernelM c₀)) (kernelMaxNorm (kernelN c₀)) *
        (Real.exp (-σ * T) * linfNorm01 u₀ + Real.exp (-σ * T) * linfNorm01 uHat₀ +
          linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ) := by
  have hu_cont : ContinuousOn u (qtClosed T) := (isC21On_iff.1 (isPlantSol_iff.1 hu).1).1
  have huHat_cont : ContinuousOn uHat (qtClosed T) :=
    (isC21On_iff.1 (isObserverSol_iff.1 huHat).1).1
  have huT_cont : ContinuousOn (fun x ↦ u (x, T)) (Icc (0 : ℝ) 1) :=
    hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨hT.le, le_rfl⟩⟩
  have huHatT_cont : ContinuousOn (fun x ↦ uHat (x, T)) (Icc (0 : ℝ) 1) :=
    huHat_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨hT.le, le_rfl⟩⟩
  set uTilde := fun pt ↦ u pt - uHat pt
  have huTilde_sol : IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T :=
    hu.sub_isObserverSol_isErrorSol huHat
  have huTilde_iss := theorem_4_4_error_iss hlam hp₀ hp hσ_pos hσ_lt hT
    hf hd₀ hd₁ hdₘ hu₀ huHat₀ huTilde_sol
  have huHat_iss := uHat_iss_le hlam hq hp₀ hp hσ_pos hσ_lt hT
    hf hd₀ hd₁ hdₘ hu₀ huHat₀ hu huHat
  have hsub0 : linfNorm01 (fun x ↦ u₀ x - uHat₀ x) ≤ linfNorm01 u₀ + linfNorm01 uHat₀ :=
    linfNorm01_sub_le hu₀ huHat₀
  have huT_tri : linfNorm01 (fun x ↦ u (x, T)) ≤
      linfNorm01 (fun x ↦ uHat (x, T)) + linfNorm01 (fun x ↦ uTilde (x, T)) := by
    have heq : (fun x ↦ u (x, T)) = fun x ↦ uHat (x, T) + uTilde (x, T) := by
      ext x; dsimp [uTilde]; ring
    have hdiff : ContinuousOn (fun x ↦ uTilde (x, T)) (Icc (0 : ℝ) 1) := huT_cont.sub huHatT_cont
    have hadd := linfNorm01_add_le huHatT_cont hdiff
    rw [← heq] at hadd
    exact hadd
  set kBar := kernelMaxNorm (kernelK c₀ q)
  set lBar := kernelMaxNorm (kernelL c₀ q)
  set pBar := intervalMaxNorm p
  set mBar := kernelMaxNorm (kernelM c₀)
  set nBar := kernelMaxNorm (kernelN c₀)
  set C4 := observerTargetISSConst q p₀ (cUnder lam c₀) σ kBar pBar mBar nBar
  set C3 := errorISSConst q p₀ (cUnder lam c₀) σ pBar mBar nBar
  set S : ℝ :=
    Real.exp (-σ * T) * linfNorm01 u₀ + Real.exp (-σ * T) * linfNorm01 uHat₀ +
      linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ
  have hk1 : 1 ≤ 1 + kBar := by linarith [kernelMaxNorm_nonneg (kernelK c₀ q)]
  have hl_nn : 0 ≤ 1 + lBar := by linarith [kernelMaxNorm_nonneg (kernelL c₀ q)]
  have hC4_nn : 0 ≤ C4 := (observerTargetISSConst_pos _ _ _ _ _ _ _ _).le
  have hC3_nn : 0 ≤ C3 := (errorISSConst_pos (kernelMaxNorm_nonneg _) (kernelMaxNorm_nonneg _)).le
  have hexp_nn : 0 ≤ Real.exp (-σ * T) := Real.exp_nonneg _
  have hu0_nn : 0 ≤ Real.exp (-σ * T) * linfNorm01 u₀ := mul_nonneg hexp_nn (linfNorm01_nonneg _)
  have huHat0_nn : 0 ≤ Real.exp (-σ * T) * linfNorm01 uHat₀ :=
    mul_nonneg hexp_nn (linfNorm01_nonneg _)
  have hf_nn : 0 ≤ linfNormSpacetime T f := linfNormSpacetime_nonneg T f
  have hd0_nn : 0 ≤ linfNormTime T d₀ := linfNormTime_nonneg T d₀
  have hd1_nn : 0 ≤ linfNormTime T d₁ := linfNormTime_nonneg T d₁
  have hdm_nn : 0 ≤ linfNormTime T dₘ := linfNormTime_nonneg T dₘ
  have hS_nn : 0 ≤ S := by linarith
  have hw0_S : Real.exp (-σ * T) * ((1 + kBar) * linfNorm01 uHat₀) +
      Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
      linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ ≤
      2 * (1 + kBar) * S := by
    have hsub_exp : Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) ≤
        Real.exp (-σ * T) * (linfNorm01 u₀ + linfNorm01 uHat₀) :=
      mul_le_mul_of_nonneg_left hsub0 hexp_nn
    have h0 : Real.exp (-σ * T) * ((1 + kBar) * linfNorm01 uHat₀) ≤
        (1 + kBar) * (Real.exp (-σ * T) * linfNorm01 uHat₀) := by
      linarith
    have h1 : Real.exp (-σ * T) * (linfNorm01 u₀ + linfNorm01 uHat₀) ≤
        (1 + kBar) * (Real.exp (-σ * T) * (linfNorm01 u₀ + linfNorm01 uHat₀)) :=
      le_mul_of_one_le_left (by linarith) hk1
    have h2 := le_mul_of_one_le_left hf_nn hk1
    have h3 := le_mul_of_one_le_left hd0_nn hk1
    have h4 := le_mul_of_one_le_left hd1_nn hk1
    have h5 := le_mul_of_one_le_left hdm_nn hk1
    have hsum : Real.exp (-σ * T) * ((1 + kBar) * linfNorm01 uHat₀) +
        Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) +
        linfNormSpacetime T f + linfNormTime T d₀ + linfNormTime T d₁ + linfNormTime T dₘ ≤
        (1 + kBar) * (S + Real.exp (-σ * T) * linfNorm01 uHat₀) := by
      linarith
    have h2S : S + Real.exp (-σ * T) * linfNorm01 uHat₀ ≤ 2 * S := by linarith
    have hcomb := mul_le_mul_of_nonneg_left h2S (by linarith : 0 ≤ 1 + kBar)
    linarith
  have huHat_bd : linfNorm01 (fun x ↦ uHat (x, T)) ≤ 2 * (1 + lBar) * C4 * (1 + kBar) * S := by
    refine huHat_iss.trans ?_
    have hle := mul_le_mul_of_nonneg_left hw0_S (mul_nonneg hl_nn hC4_nn)
    linarith
  have huTilde_bd : linfNorm01 (fun x ↦ uTilde (x, T)) ≤ C3 * S := by
    have hsub_exp : Real.exp (-σ * T) * linfNorm01 (fun x ↦ u₀ x - uHat₀ x) ≤
        Real.exp (-σ * T) * (linfNorm01 u₀ + linfNorm01 uHat₀) :=
      mul_le_mul_of_nonneg_left hsub0 hexp_nn
    exact huTilde_iss.trans (mul_le_mul_of_nonneg_left (by linarith) hC3_nn)
  have hC3_le : C3 * S ≤ 2 * C3 * S := by
    have hnn := mul_nonneg hC3_nn hS_nn
    linarith
  rw [outputFeedbackISSConst_def]
  calc linfNorm01 (fun x ↦ u (x, T)) + linfNorm01 (fun x ↦ uHat (x, T))
      ≤ (linfNorm01 (fun x ↦ uHat (x, T)) + linfNorm01 (fun x ↦ uTilde (x, T))) +
          linfNorm01 (fun x ↦ uHat (x, T)) := add_le_add huT_tri le_rfl
    _ = 2 * linfNorm01 (fun x ↦ uHat (x, T)) + linfNorm01 (fun x ↦ uTilde (x, T)) := by ring
    _ ≤ 2 * (2 * (1 + lBar) * C4 * (1 + kBar) * S) + C3 * S := by linarith
    _ ≤ 4 * (1 + lBar) * C4 * (1 + kBar) * S + 2 * C3 * S := by linarith
    _ = (4 * (1 + lBar) * C4 * (1 + kBar) + 2 * C3) * S := by ring

end Papers.arxiv_2406_11264
