module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Rosilho de Souza, Marcus J. Grote,
   Simone Pezzuto, Rolf Krause, "Explicit stabilized multirate methods for the monodomain model
   in cardiac electrophysiology", arXiv:2401.01745, https://arxiv.org/abs/2401.01745. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStageRecurrence
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2401_01745.ConvergenceBounds
public import Papers.arxiv_2401_01745.ExponentialMultirate
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# First-Order Local and Global Convergence of emRKC

Formalization of Section 4.5 (`src/exp_mES.tex:184-238`, Theorem `thm:convergence`) of
`arXiv:2401.01745` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building on the uniform ball estimates in `Papers.arxiv_2401_01745.ConvergenceBounds`:

* Uniform `O(Δt²)` local truncation error (`eq:acc_2`–`eq:acc_3`, `thm_emrkc_local_error`) using
  `NumericalAnalysis.norm_rkcStageIter_sub_euler_le`.
* First-order global convergence `O(Δt)` (`thm:convergence`): both for constant `Λ₀` via
  `NumericalAnalysis.norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope`
  (`thm_emrkc_global_convergence_of_const_lambda`), and for general state-dependent `Λ(y)` along
  any bounded trajectory tube (`thm_emrkc_global_convergence`).
  The coupled non-diagonal `Fin 3` joint non-vacuity witness is formalized in
  `Papers.arxiv_2401_01745.ConvergenceWitness`.
-/

public section

namespace Papers.arxiv_2401_01745

open Filter MeasureTheory NumericalAnalysis Set
open scoped Matrix NNReal

/-! ### Local Truncation Error (`eq:acc_2`–`eq:acc_3`) and Global Convergence (`thm:convergence`) -/

section ConvergenceTheorems

private lemma rkcStageIter_autonomous_t {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε h : ℝ) (g : E → E) (t₁ t₂ : ℝ) (y : E) (j : ℕ) :
    rkcStageIter s ε h (fun _ u ↦ g u) t₁ y j = rkcStageIter s ε h (fun _ u ↦ g u) t₂ y j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [ih0, ih1]

private lemma emrkcAveragedForce_autonomous_t {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf fF fS : (ι → ℝ) → (ι → ℝ))
    (eps : ℝ) (m : ℕ) (t η : ℝ) (y : ι → ℝ) :
    emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m t η y =
      emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m 0 η y := by
  by_cases hη : η = 0
  · subst hη; simp
  · rw [emrkcAveragedForce_of_ne_zero _ _ _ _ eps m t hη y,
      emrkcAveragedForce_of_ne_zero _ _ _ _ eps m 0 hη y]
    congr 2
    exact rkcStageIter_autonomous_t m eps η
      (fun u ↦ fF u + fS (emrkcExpPoint Λ y_inf η y)) t 0 (emrkcExpPoint Λ y_inf η y) m

private lemma lip_norm_le {E : Type*} [NormedAddCommGroup E] {f : E → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (u v : E) : ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := by
  simpa [dist_eq_norm] using hf.dist_le_mul u v

private lemma mul_geom_sum_le_gronwallEnvelope' {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (n : ℕ) :
    h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ (n * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · have hhΛ_pos : 0 < h * Λ := mul_pos hh_pos hΛ_pos
      rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]; exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

private lemma gronwallEnvelope_mono_right {Λ t₁ t₂ : ℝ} (hΛ : 0 ≤ Λ) (ht : t₁ ≤ t₂) :
    gronwallEnvelope Λ t₁ ≤ gronwallEnvelope Λ t₂ := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simpa using ht
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
    refine div_le_div_of_nonneg_right ?_ hΛ_pos.le
    exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hΛ_pos.le)) 1

private lemma norm_outerRkc_sub_outerRkc_on_ball {ι : Type*} [Fintype ι]
    (F : (ι → ℝ) → (ι → ℝ)) {s : ℕ} (hs : 1 ≤ s) {eps : ℝ} (heps : 0 ≤ eps) {dt : ℝ}
    (hdt : 0 ≤ dt) {x₀ : ι → ℝ} {R L : ℝ} (hL : 0 ≤ L) (hsmall : 2 * L * dt ≤ 1)
    (hFlip : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
      ‖F u - F v‖ ≤ L * ‖u - v‖)
    {u v : ι → ℝ}
    (hu : ∀ j ≤ s, rkcStageIter s eps dt (fun _ w ↦ F w) 0 u j ∈ Metric.closedBall x₀ R)
    (hv : ∀ j ≤ s, rkcStageIter s eps dt (fun _ w ↦ F w) 0 v j ∈ Metric.closedBall x₀ R) :
    ∀ j ≤ s, ‖rkcStageIter s eps dt (fun _ w ↦ F w) 0 u j -
      rkcStageIter s eps dt (fun _ w ↦ F w) 0 v j‖ ≤ 2 * ‖u - v‖ := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [rkcStageIter_zero, rkcStageIter_zero]
      linarith [norm_nonneg (u - v)]
    | succ k =>
      have h1 := rkcStageIter_sub_eq_sum s heps dt (fun _ w ↦ F w) 0 u (k + 1)
      have h2 := rkcStageIter_sub_eq_sum s heps dt (fun _ w ↦ F w) 0 v (k + 1)
      have hsub1 : rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k + 1) =
          u + dt • ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight s eps (k + 1) r •
            F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (r - 1)) := eq_add_of_sub_eq' h1
      have hsub2 : rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k + 1) =
          v + dt • ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight s eps (k + 1) r •
            F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (r - 1)) := eq_add_of_sub_eq' h2
      have hdiff : rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k + 1) -
          rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k + 1) =
          (u - v) + dt • ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight s eps (k + 1) r •
            (F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (r - 1)) -
              F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (r - 1))) := by
        have hcongr : (∑ r ∈ Finset.Icc 1 (k + 1),
            rkcStageWeight s eps (k + 1) r •
              F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (r - 1))) -
            (∑ r ∈ Finset.Icc 1 (k + 1),
              rkcStageWeight s eps (k + 1) r •
                F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (r - 1))) =
            ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight s eps (k + 1) r •
              (F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (r - 1)) -
                F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (r - 1))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [← smul_sub]
        rw [hsub1, hsub2, ← hcongr, smul_sub]; abel
      rw [hdiff]
      let diffTerm : ℕ → ι → ℝ := fun r ↦ rkcStageWeight s eps (k + 1) r •
        (F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (r - 1)) -
          F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (r - 1)))
      have htri := norm_add_le (u - v) (dt • ∑ r ∈ Finset.Icc 1 (k + 1), diffTerm r)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt] at htri
      have hterm : ∀ r ∈ Finset.Icc 1 (k + 1),
          ‖diffTerm r‖ ≤ rkcStageWeight s eps (k + 1) r * (L * (2 * ‖u - v‖)) := fun r hr ↦ by
        have hr_mem := Finset.mem_Icc.mp hr
        have hw_nn : 0 ≤ rkcStageWeight s eps (k + 1) r :=
          rkcStageWeight_nonneg hs heps hr_mem.2
        dsimp [diffTerm]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
        refine mul_le_mul_of_nonneg_left ?_ hw_nn
        have hih := ih (r - 1) (by omega) (by omega)
        have hF := hFlip _ (hu (r - 1) (by omega)) _ (hv (r - 1) (by omega))
        exact hF.trans (mul_le_mul_of_nonneg_left hih hL)
      have hsum_le : ‖∑ r ∈ Finset.Icc 1 (k + 1), diffTerm r‖ ≤ L * (2 * ‖u - v‖) := by
        calc ‖∑ r ∈ Finset.Icc 1 (k + 1), diffTerm r‖
            ≤ ∑ r ∈ Finset.Icc 1 (k + 1), ‖diffTerm r‖ := norm_sum_le _ _
          _ ≤ ∑ r ∈ Finset.Icc 1 (k + 1),
                rkcStageWeight s eps (k + 1) r * (L * (2 * ‖u - v‖)) :=
                Finset.sum_le_sum hterm
          _ = (∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight s eps (k + 1) r) *
                (L * (2 * ‖u - v‖)) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (L * (2 * ‖u - v‖)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [sum_rkcStageWeight_eq_rkcStageC s heps (k + 1)]
                exact rkcStageC_le_one hs heps hj
          _ = L * (2 * ‖u - v‖) := one_mul _
      have hdt_L : dt * (L * (2 * ‖u - v‖)) ≤ ‖u - v‖ := by
        calc dt * (L * (2 * ‖u - v‖)) = (2 * L * dt) * ‖u - v‖ := by ring
          _ ≤ 1 * ‖u - v‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
          _ = ‖u - v‖ := one_mul _
      have hdt_norm :
          dt * ‖∑ r ∈ Finset.Icc 1 (k + 1), diffTerm r‖ ≤ dt * (L * (2 * ‖u - v‖)) :=
        mul_le_mul_of_nonneg_left hsum_le hdt
      linarith

private lemma norm_emrkcAutonomousStep_sub_le_on_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    {x₀ : ι → ℝ} {R R' Ky MΛ LΛ eps rhoF rhoS dt₀ : ℝ}
    (hR : 0 ≤ R) (hKy : 0 ≤ Ky) (hMΛ : 0 ≤ MΛ) (hLΛ : 0 ≤ LΛ)
    (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2)
    (hyInf : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
      ‖y_inf u - y_inf v‖ ≤ Ky * ‖u - v‖)
    (hΛ_bd : ∀ u ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ, ‖Λ u *ᵥ w‖ ≤ MΛ * ‖w‖)
    (hΛ_lip : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ,
      ‖(Λ u - Λ v) *ᵥ w‖ ≤ LΛ * ‖u - v‖ * ‖w‖)
    (hsmallF : 2 * (KF : ℝ) * ((2 / rkcBeta eps) * dt₀) ≤ 1)
    (hsmallOuter :
      let η₀ := (2 / rkcBeta eps) * dt₀
      let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
      let Lφ := Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My + η₀ * MΛ * LΛ * My)
      let LwE := 1 + η₀ * Lφ
      let Lbar := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
      2 * Lbar * dt₀ ≤ 1)
    (hball_R :
      let η₀ := (2 / rkcBeta eps) * dt₀
      let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
      let D0 := Real.exp (η₀ * MΛ) * (MΛ * My)
      let MFS := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
      let Mbar := 2 * (MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)) + D0
      R' + dt₀ * Mbar ≤ R)
    {dt : ℝ} (hdt : dt ∈ Set.Icc (0 : ℝ) dt₀)
    {u v : ι → ℝ} (hu : u ∈ Metric.closedBall x₀ R') (hv : v ∈ Metric.closedBall x₀ R') :
    let η₀ := (2 / rkcBeta eps) * dt₀
    let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
    let Lφ := Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My + η₀ * MΛ * LΛ * My)
    let LwE := 1 + η₀ * Lφ
    let Lbar := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
    ‖emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt u -
      emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt v‖ ≤
      (1 + dt * (2 * Lbar)) * ‖u - v‖ := by
  intro η₀ My Lφ LwE Lbar
  have hβ : 0 < rkcBeta eps := by rw [rkcBeta_def]; linarith
  have hdt₀ : 0 ≤ dt₀ := hdt.1.trans hdt.2
  have hη₀_nn : 0 ≤ η₀ := by positivity
  have hLφ_nn : 0 ≤ Lφ := by positivity
  have hLwE_nn : 0 ≤ LwE := by positivity
  have hLbar_nn : 0 ≤ Lbar := by dsimp [Lbar]; positivity
  rcases hdt.1.eq_or_lt with rfl | hdt_pos
  · rw [emrkcAutonomousStep_zero_dt, emrkcAutonomousStep_zero_dt, zero_mul, add_zero, one_mul]
  · set s := (emrkcGetStages dt rhoS eps).1
    set ellS := (emrkcGetStages dt rhoS eps).2
    set η := emrkcEta dt rhoS eps
    set m := (emrkcGetStages η rhoF eps).1
    have hs1 : 1 ≤ s := one_le_emrkcGetStages dt rhoS eps
    have hm1 : 1 ≤ m := one_le_emrkcGetStages η rhoF eps
    have hη_nn : 0 ≤ η := emrkcEta_nonneg hdt.1 heps_lt
    have hη_le : η ≤ η₀ :=
      (emrkcEta_le_two_div_beta_mul hdt.1 heps_lt).trans
        (mul_le_mul_of_nonneg_left hdt.2 (by positivity))
    have hF_bd := norm_emrkcAveragedForce_le_on_ball Λ y_inf hfF hfS hR hKy hMΛ hη₀_nn
      hyInf hΛ_bd heps hm1 hsmallF
    have hF_lip := norm_emrkcAveragedForce_sub_le_on_ball Λ y_inf hfF hfS hR hKy hMΛ hLΛ
      hη₀_nn hyInf hΛ_bd hΛ_lip heps hm1 hsmallF
    let D0 := Real.exp (η₀ * MΛ) * (MΛ * My)
    let MFS := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
    let Mbar := 2 * (MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)) + D0
    have hMbar_nn : 0 ≤ Mbar := hF_bd.1
    let F : (ι → ℝ) → (ι → ℝ) := fun w ↦
      emrkcAveragedForce Λ y_inf (fun _ z ↦ fF z) (fun _ z ↦ fS z) eps m 0 η w
    have hstages_mem : ∀ w₀ ∈ Metric.closedBall x₀ R', ∀ j ≤ s,
        rkcStageIter s eps dt (fun _ w ↦ F w) 0 w₀ j ∈ Metric.closedBall x₀ R := by
      intro w₀ hw₀ j hj
      have hsub : Metric.closedBall w₀ (dt * Mbar) ⊆ Metric.closedBall x₀ R := fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw hw₀ ⊢
        have hsp : w - x₀ = (w - w₀) + (w₀ - x₀) := by abel
        have ht := hsp ▸ norm_add_le (w - w₀) (w₀ - x₀)
        have hdtM : dt * Mbar ≤ dt₀ * Mbar := mul_le_mul_of_nonneg_right hdt.2 hMbar_nn
        dsimp [Mbar, MFS, D0, My, η₀] at ht hdtM hball_R ⊢
        linarith
      have hbound : ∀ w ∈ Metric.closedBall w₀ (dt * Mbar), ‖F w‖ ≤ Mbar := fun w hw ↦
        hF_bd.2 η ⟨hη_nn, hη_le⟩ w (hsub hw)
      have hr := NumericalAnalysis.norm_rkcStageIter_sub_le hs1 heps hMbar_nn
        (by rw [abs_of_nonneg hdt.1]) hbound 0 j hj
      have hC1 : rkcStageC s eps j ≤ 1 := rkcStageC_le_one hs1 heps hj
      have hrad : ‖rkcStageIter s eps dt (fun _ w ↦ F w) 0 w₀ j - w₀‖ ≤ dt * Mbar := by
        rw [abs_of_nonneg hdt.1] at hr
        exact hr.trans (mul_le_of_le_one_left (mul_nonneg hdt.1 hMbar_nn) hC1)
      exact hsub (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hrad)
    have hsmall_dt : 2 * Lbar * dt ≤ 1 := by
      have hdt2 := hdt.2
      calc 2 * Lbar * dt ≤ 2 * Lbar * dt₀ := by gcongr
        _ ≤ 1 := hsmallOuter
    have hG_diff := norm_outerRkc_sub_outerRkc_on_ball F hs1 heps hdt.1 hLbar_nn hsmall_dt
      (fun a ha b hb ↦ hF_lip.2 η ⟨hη_nn, hη_le⟩ a ha b hb)
      (hstages_mem u hu) (hstages_mem v hv)
    have hsum_u := rkcStageIter_sub_eq_sum s heps dt (fun _ w ↦ F w) 0 u s
    have hsum_v := rkcStageIter_sub_eq_sum s heps dt (fun _ w ↦ F w) 0 v s
    have hF_t :
        (fun τ₁ w ↦ emrkcAveragedForce Λ y_inf (fun _ z ↦ fF z) (fun _ z ↦ fS z)
          eps m τ₁ η w) = fun _ w ↦ F w := by
      funext τ₁ w
      exact emrkcAveragedForce_autonomous_t Λ y_inf fF fS eps m τ₁ η w
    have hstep_u : emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt u =
        u + dt • ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
          F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k - 1)) := by
      rw [emrkcAutonomousStep_apply, emrkcStep_apply,
        show emrkcGetStages dt rhoS eps = (s, ellS) from Prod.mk.eta.symm]
      dsimp only
      rw [← emrkcEta_def dt rhoS eps, hF_t]
      exact eq_add_of_sub_eq' hsum_u
    have hstep_v : emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt v =
        v + dt • ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
          F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k - 1)) := by
      rw [emrkcAutonomousStep_apply, emrkcStep_apply,
        show emrkcGetStages dt rhoS eps = (s, ellS) from Prod.mk.eta.symm]
      dsimp only
      rw [← emrkcEta_def dt rhoS eps, hF_t]
      exact eq_add_of_sub_eq' hsum_v
    have hcongr : (∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
          F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k - 1))) -
        (∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
          F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k - 1))) =
        ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
          (F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k - 1)) -
            F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k - 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub]
    have hdiff : emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt u -
        emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt v =
        (u - v) + dt • ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
          (F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k - 1)) -
            F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k - 1))) := by
      rw [hstep_u, hstep_v, ← hcongr, smul_sub]; abel
    rw [hdiff]
    have htri := norm_add_le (u - v) (dt • ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
      (F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k - 1)) -
        F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k - 1))))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt.1] at htri
    have hsum_bd : ‖∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
          (F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k - 1)) -
            F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k - 1)))‖ ≤
        (2 * Lbar) * ‖u - v‖ := by
      calc ‖∑ k ∈ Finset.Icc 1 s, _‖
          ≤ ∑ k ∈ Finset.Icc 1 s, ‖rkcStageWeight s eps s k •
              (F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 u (k - 1)) -
                F (rkcStageIter s eps dt (fun _ w ↦ F w) 0 v (k - 1)))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k * ((2 * Lbar) * ‖u - v‖) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_mem := Finset.mem_Icc.mp hk
              have hw_nn : 0 ≤ rkcStageWeight s eps s k :=
                rkcStageWeight_nonneg hs1 heps hk_mem.2
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
              refine mul_le_mul_of_nonneg_left ?_ hw_nn
              have hFk := hF_lip.2 η ⟨hη_nn, hη_le⟩
                _ (hstages_mem u hu (k - 1) (by omega))
                _ (hstages_mem v hv (k - 1) (by omega))
              exact (hFk.trans (mul_le_mul_of_nonneg_left (hG_diff (k - 1) (by omega))
                hLbar_nn)).trans_eq (by ring)
        _ = (∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k) * ((2 * Lbar) * ‖u - v‖) :=
              (Finset.sum_mul _ _ _).symm
        _ = (2 * Lbar) * ‖u - v‖ := by rw [sum_rkcStageWeight_eq_one hs1 heps, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_bd hdt.1
    linarith

/-- Uniform `O(Δt²)` local truncation error (`thm:convergence`, `eq:acc_1`–`eq:acc_3`) on
`closedBall x₀ R'` whenever `R' + Δt₀ * Mbar ≤ R` and `2 K_F (2 / β(ε)) Δt₀ ≤ 1`. -/
theorem thm_emrkc_local_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS Kv : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (hv : LipschitzWith Kv (emrkcTotalRHS Λ y_inf fF fS))
    {x₀ : ι → ℝ} {R R' Ky MΛ LΛ eps rhoF rhoS dt₀ : ℝ}
    (hR : 0 ≤ R) (hKy : 0 ≤ Ky) (hMΛ : 0 ≤ MΛ) (hLΛ : 0 ≤ LΛ)
    (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2) (hdt₀ : 0 ≤ dt₀)
    (hyInf : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
      ‖y_inf u - y_inf v‖ ≤ Ky * ‖u - v‖)
    (hΛ_bd : ∀ u ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ, ‖Λ u *ᵥ w‖ ≤ MΛ * ‖w‖)
    (hΛ_lip : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ,
      ‖(Λ u - Λ v) *ᵥ w‖ ≤ LΛ * ‖u - v‖ * ‖w‖)
    (hsmall : 2 * (KF : ℝ) * ((2 / rkcBeta eps) * dt₀) ≤ 1)
    (hball_R : let η₀ := (2 / rkcBeta eps) * dt₀
      let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
      let D0 := Real.exp (η₀ * MΛ) * (MΛ * My)
      let MFS := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
      let Mbar := 2 * (MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)) + D0
      R' + dt₀ * Mbar ≤ R) :
    let η₀ := (2 / rkcBeta eps) * dt₀
    let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
    let D0 := Real.exp (η₀ * MΛ) * (MΛ * My)
    let MFS := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
    let Mu := MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)
    let Mbar := 2 * Mu + D0
    let Lφ := Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My + η₀ * MΛ * LΛ * My)
    let LwE := 1 + η₀ * Lφ
    let Lbar := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
    let Cavg := (1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * MΛ * (MΛ * My) +
      (KF : ℝ) * Real.exp ((KF : ℝ) * η₀) * Mu + ((KF : ℝ) + (KS : ℝ)) * D0 +
      (3 / 2 : ℝ) * (KF : ℝ) * (2 * Mu)
    let Mv := ‖emrkcTotalRHS Λ y_inf fF fS x₀‖ + (Kv : ℝ) * R
    let Cloc := Lbar * Mbar + Cavg * (2 / rkcBeta eps) +
      (Kv : ℝ) * Real.exp ((Kv : ℝ) * dt₀) * Mv
    0 ≤ Cloc ∧ ∀ dt ∈ Set.Icc (0 : ℝ) dt₀, ∀ y ∈ Metric.closedBall x₀ R',
      ‖emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt y -
        TauCeti.flowOfLipschitz (emrkcTotalRHS Λ y_inf fF fS) hv dt y‖ ≤ Cloc * dt ^ 2 := by
  intro η₀ My D0 MFS Mu Mbar Lφ LwE Lbar Cavg Mv Cloc
  have hβ : 0 < rkcBeta eps := by rw [rkcBeta_def]; linarith
  have hη₀_nn : 0 ≤ η₀ := by positivity
  have hMy_nn : 0 ≤ My := by positivity
  have hD0_nn : 0 ≤ D0 := by positivity
  have hMFS_nn : 0 ≤ MFS := by positivity
  have hMu_nn : 0 ≤ Mu := by positivity
  have hMbar_nn : 0 ≤ Mbar := by dsimp [Mbar]; positivity
  have hLφ_nn : 0 ≤ Lφ := by positivity
  have hLwE_nn : 0 ≤ LwE := by positivity
  have hLbar_nn : 0 ≤ Lbar := by dsimp [Lbar]; positivity
  have hCavg_nn : 0 ≤ Cavg := by dsimp [Cavg]; positivity
  have hMv_nn : 0 ≤ Mv := by positivity
  refine ⟨by dsimp [Cloc]; positivity, fun dt hdt y hy ↦ ?_⟩
  rcases hdt.1.eq_or_lt with rfl | hdt_pos
  · rw [emrkcAutonomousStep_zero_dt, Flow.map_zero_apply]; simp
  · set s := (emrkcGetStages dt rhoS eps).1
    set ellS := (emrkcGetStages dt rhoS eps).2
    set η := emrkcEta dt rhoS eps
    set m := (emrkcGetStages η rhoF eps).1
    have hs1 : 1 ≤ s := one_le_emrkcGetStages dt rhoS eps
    have hm1 : 1 ≤ m := one_le_emrkcGetStages η rhoF eps
    have hη_pos : 0 < η := emrkcEta_pos hdt_pos heps_lt
    have hη_le : η ≤ η₀ := by
      have h1 := emrkcEta_le_two_div_beta_mul (rhoS := rhoS) hdt.1 heps_lt
      have h2 := hdt.2
      calc η ≤ (2 / rkcBeta eps) * dt := h1
        _ ≤ (2 / rkcBeta eps) * dt₀ := by gcongr
        _ = η₀ := rfl
    have hball_sub : Metric.closedBall y (dt * Mbar) ⊆ Metric.closedBall x₀ R := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw hy ⊢
      have hsp : w - x₀ = (w - y) + (y - x₀) := by abel
      have ht := hsp ▸ norm_add_le (w - y) (y - x₀)
      have hdtM : dt * Mbar ≤ dt₀ * Mbar := mul_le_mul_of_nonneg_right hdt.2 hMbar_nn
      linarith
    have hy_mem_R : y ∈ Metric.closedBall x₀ R :=
      hball_sub (Metric.mem_closedBall_self (mul_nonneg hdt.1 hMbar_nn))
    have hF_bd := norm_emrkcAveragedForce_le_on_ball Λ y_inf hfF hfS hR hKy hMΛ hη₀_nn
      hyInf hΛ_bd heps hm1 hsmall
    have hF_lip := norm_emrkcAveragedForce_sub_le_on_ball Λ y_inf hfF hfS hR hKy hMΛ hLΛ
      hη₀_nn hyInf hΛ_bd hΛ_lip heps hm1 hsmall
    have hF_con := emrkcAveragedForce_sub_rhs_on_ball Λ y_inf hfF hfS hR hKy hMΛ hη₀_nn
      hyInf hΛ_bd heps hm1 hsmall
    let F : (ι → ℝ) → (ι → ℝ) := fun w ↦
      emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m 0 η w
    have hF_t :
        (fun τ₁ w ↦ emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u)
          eps m τ₁ η w) = fun _ w ↦ F w := by
      funext τ₁ w
      exact emrkcAveragedForce_autonomous_t Λ y_inf fF fS eps m τ₁ η w
    have hstep_eul :
        ‖emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt y - (y + dt • F y)‖ ≤
          (Lbar * Mbar) * dt ^ 2 := by
      rw [emrkcAutonomousStep_apply, emrkcStep_apply,
        show emrkcGetStages dt rhoS eps = (s, ellS) from Prod.mk.eta.symm]
      dsimp only
      rw [← emrkcEta_def dt rhoS eps, hF_t]
      exact NumericalAnalysis.norm_rkcStageIter_sub_euler_le hs1 heps
        (F := F) (y := y) (r := dt * Mbar) (M := Mbar) (L := Lbar) (h := dt)
        hMbar_nn hLbar_nn (by rw [abs_of_nonneg hdt.1])
        (fun w hw ↦ hF_bd.2 η ⟨hη_pos.le, hη_le⟩ w (hball_sub hw))
        (fun u hu v hv ↦ hF_lip.2 η ⟨hη_pos.le, hη_le⟩ u (hball_sub hu) v (hball_sub hv))
        0
    have havg_err :
        ‖(y + dt • F y) - (y + dt • emrkcTotalRHS Λ y_inf fF fS y)‖ ≤
          (Cavg * (2 / rkcBeta eps)) * dt ^ 2 := by
      have hsp : (y + dt • F y) - (y + dt • emrkcTotalRHS Λ y_inf fF fS y) =
          dt • (F y - emrkcTotalRHS Λ y_inf fF fS y) := by
        rw [smul_sub]; abel
      rw [hsp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt.1]
      have hcon := hF_con.2 η ⟨hη_pos, hη_le⟩ y hy_mem_R
      have hη_dt : η ≤ (2 / rkcBeta eps) * dt :=
        emrkcEta_le_two_div_beta_mul hdt.1 heps_lt
      calc dt * ‖F y - emrkcTotalRHS Λ y_inf fF fS y‖
          ≤ dt * (Cavg * η) := mul_le_mul_of_nonneg_left hcon hdt.1
        _ ≤ dt * (Cavg * ((2 / rkcBeta eps) * dt)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_dt hCavg_nn) hdt.1
        _ = (Cavg * (2 / rkcBeta eps)) * dt ^ 2 := by ring
    have hv_y : ‖emrkcTotalRHS Λ y_inf fF fS y‖ ≤ Mv := by
      have hy_dist : ‖y - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_mem_R
      have hlip : ‖emrkcTotalRHS Λ y_inf fF fS y - emrkcTotalRHS Λ y_inf fF fS x₀‖ ≤
          (Kv : ℝ) * R :=
        (lip_norm_le hv y x₀).trans (mul_le_mul_of_nonneg_left hy_dist Kv.coe_nonneg)
      have htri := (show emrkcTotalRHS Λ y_inf fF fS y =
          (emrkcTotalRHS Λ y_inf fF fS y - emrkcTotalRHS Λ y_inf fF fS x₀) +
            emrkcTotalRHS Λ y_inf fF fS x₀ by abel) ▸ norm_add_le _ _
      dsimp [Mv]; linarith
    have hex_eul :
        ‖TauCeti.flowOfLipschitz (emrkcTotalRHS Λ y_inf fF fS) hv dt y -
          (y + dt • emrkcTotalRHS Λ y_inf fF fS y)‖ ≤
          ((Kv : ℝ) * Real.exp ((Kv : ℝ) * dt₀) * Mv) * dt ^ 2 := by
      have h1 := norm_flowOfLipschitz_sub_euler_le hv y hdt.1 hdt.2
      exact h1.trans (by gcongr)
    have htri1 := norm_sub_le_norm_sub_add_norm_sub
      (emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt y)
      (y + dt • F y)
      (TauCeti.flowOfLipschitz (emrkcTotalRHS Λ y_inf fF fS) hv dt y)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (y + dt • F y)
      (y + dt • emrkcTotalRHS Λ y_inf fF fS y)
      (TauCeti.flowOfLipschitz (emrkcTotalRHS Λ y_inf fF fS) hv dt y)
    rw [norm_sub_rev (y + dt • emrkcTotalRHS Λ y_inf fF fS y)] at htri2
    dsimp [Cloc]
    linarith

/-- First-order global convergence (`thm:convergence`) for constant matrix `Λ₀` via
`NumericalAnalysis.norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope`. -/
theorem thm_emrkc_global_convergence_of_const_lambda {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ₀ : Matrix ι ι ℝ) (y_inf fF fS : (ι → ℝ) → (ι → ℝ))
    {KF KS Ky Kv : ℝ≥0} (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (hyInf : LipschitzWith Ky y_inf)
    (hv : LipschitzWith Kv (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS))
    {MΛ eps rhoF rhoS dt₀ T : ℝ} (hMΛ : 0 ≤ MΛ)
    (hΛ_bd : ∀ w : ι → ℝ, ‖Λ₀ *ᵥ w‖ ≤ MΛ * ‖w‖)
    (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2)
    (hdt₀ : 0 ≤ dt₀) (hT : 0 ≤ T) (x₀ y₀ : ι → ℝ)
    (hsmallF : 2 * (KF : ℝ) * ((2 / rkcBeta eps) * dt₀) ≤ 1)
    (hsmallOuter :
      let η₀ := (2 / rkcBeta eps) * dt₀
      let Lφ := Real.exp (η₀ * MΛ) * (MΛ * (1 + (Ky : ℝ)))
      let LwE := 1 + η₀ * Lφ
      let Lbar := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
      2 * Lbar * dt₀ ≤ 1) :
    let η₀ := (2 / rkcBeta eps) * dt₀
    let Lφ := Real.exp (η₀ * MΛ) * (MΛ * (1 + (Ky : ℝ)))
    let LwE := 1 + η₀ * Lφ
    let Lbar := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧ ∀ dt ∈ Set.Ioc (0 : ℝ) dt₀, ∀ n : ℕ, (n : ℝ) * dt ≤ T →
      ‖(emrkcAutonomousStep (fun _ ↦ Λ₀) y_inf fF fS eps rhoF rhoS dt)^[n] y₀ -
        TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS) hv
          ((n : ℝ) * dt) x₀‖ ≤
        Real.exp ((2 * Lbar) * ((n : ℝ) * dt)) * ‖y₀ - x₀‖ +
          C_loc * dt * gronwallEnvelope (2 * Lbar) ((n : ℝ) * dt) := by
  intro η₀ Lφ LwE Lbar
  have hβ : 0 < rkcBeta eps := by rw [rkcBeta_def]; linarith
  have hη₀_nn : 0 ≤ η₀ := by positivity
  have hLφ_nn : 0 ≤ Lφ := by positivity
  have hLwE_nn : 0 ≤ LwE := by positivity
  have hLbar_nn : 0 ≤ Lbar := by dsimp [Lbar]; positivity
  let R₀ : ℝ := 2 * T * Real.exp ((Kv : ℝ) * T) * ‖emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS x₀‖
  have hR₀_nn : 0 ≤ R₀ := by positivity
  let My : ℝ := ‖x₀ - y_inf x₀‖ + (1 + (Ky : ℝ)) * R₀
  let D0 : ℝ := Real.exp (η₀ * MΛ) * (MΛ * My)
  let MFS : ℝ := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R₀
  let Mu : ℝ := MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)
  let Cavg : ℝ := (1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * MΛ * (MΛ * My) +
    (KF : ℝ) * Real.exp ((KF : ℝ) * η₀) * Mu + ((KF : ℝ) + (KS : ℝ)) * D0 +
    (3 / 2 : ℝ) * (KF : ℝ) * (2 * Mu)
  let Mv : ℝ := ‖emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS x₀‖ + (Kv : ℝ) * R₀
  let Mbar_R₀ : ℝ := 2 * Mu + D0
  let C_loc : ℝ := 2 * Lbar * Mbar_R₀ + Cavg * (2 / rkcBeta eps) +
    (Kv : ℝ) * Real.exp ((Kv : ℝ) * dt₀) * Mv
  have hCavg_nn : 0 ≤ Cavg := by dsimp [Cavg]; positivity
  have hMbar_nn : 0 ≤ Mbar_R₀ := by dsimp [Mbar_R₀]; positivity
  have hMv_nn : 0 ≤ Mv := by positivity
  have hC_loc_nn : 0 ≤ C_loc := by dsimp [C_loc]; positivity
  let Φ := emrkcAutonomousStep (fun _ ↦ Λ₀) y_inf fF fS eps rhoF rhoS
  have hΦ_lip : HasLipschitzIncrement Φ dt₀ (2 * Lbar) := by
    rw [hasLipschitzIncrement_iff]
    intro τ hτ u v
    set s := (emrkcGetStages τ rhoS eps).1
    set ellS := (emrkcGetStages τ rhoS eps).2
    set η := emrkcEta τ rhoS eps
    set m := (emrkcGetStages η rhoF eps).1
    have hs1 : 1 ≤ s := one_le_emrkcGetStages τ rhoS eps
    have hm1 : 1 ≤ m := one_le_emrkcGetStages η rhoF eps
    have hη_nn : 0 ≤ η := emrkcEta_nonneg hτ.1.le heps_lt
    have hη_le : η ≤ η₀ :=
      (emrkcEta_le_two_div_beta_mul hτ.1.le heps_lt).trans
        (mul_le_mul_of_nonneg_left hτ.2 (by positivity))
    let F : (ι → ℝ) → (ι → ℝ) := fun w ↦
      emrkcAveragedForce (fun _ ↦ Λ₀) y_inf (fun _ z ↦ fF z) (fun _ z ↦ fS z) eps m 0 η w
    have hF_t :
        (fun τ₁ w ↦ emrkcAveragedForce (fun _ ↦ Λ₀) y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u)
          eps m τ₁ η w) = fun _ w ↦ F w := by
      funext τ₁ w
      exact emrkcAveragedForce_autonomous_t (fun _ ↦ Λ₀) y_inf fF fS eps m τ₁ η w
    have hF_lip_glob : ∀ a b : ι → ℝ, ‖F a - F b‖ ≤ Lbar * ‖a - b‖ := fun a b ↦ by
      let Rbig : ℝ := max (‖a - x₀‖) (‖b - x₀‖)
      have hRbig : 0 ≤ Rbig := le_max_of_le_left (norm_nonneg _)
      have hFlip_ball := norm_emrkcAveragedForce_sub_le_on_ball (fun _ ↦ Λ₀) y_inf hfF hfS
        (x₀ := x₀) hRbig Ky.coe_nonneg hMΛ le_rfl hη₀_nn
        (fun x _ y _ ↦ lip_norm_le hyInf x y)
        (fun _ _ w ↦ hΛ_bd w) (fun _ _ _ _ w ↦ by simp) heps hm1 hsmallF
      have ha_mem : a ∈ Metric.closedBall x₀ Rbig := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_max_left ‖a - x₀‖ ‖b - x₀‖
      have hb_mem : b ∈ Metric.closedBall x₀ Rbig := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_max_right ‖a - x₀‖ ‖b - x₀‖
      have h1 := hFlip_ball.2 η ⟨hη_nn, hη_le⟩ a ha_mem b hb_mem
      simp only [mul_zero, zero_mul, add_zero] at h1
      exact h1
    have hsmallτ : 2 * Lbar * τ ≤ 1 := by
      have hτ2 := hτ.2
      calc 2 * Lbar * τ ≤ 2 * Lbar * dt₀ := by gcongr
        _ ≤ 1 := hsmallOuter
    have hRmax : ∃ Rmax : ℝ, 0 ≤ Rmax ∧
        (∀ j ≤ s, rkcStageIter s eps τ (fun _ w ↦ F w) 0 u j ∈ Metric.closedBall x₀ Rmax) ∧
        (∀ j ≤ s, rkcStageIter s eps τ (fun _ w ↦ F w) 0 v j ∈ Metric.closedBall x₀ Rmax) := by
      let Sfin := Finset.Icc 0 s
      let Su := Sfin.image fun j ↦ ‖rkcStageIter s eps τ (fun _ w ↦ F w) 0 u j - x₀‖
      let Sv := Sfin.image fun j ↦ ‖rkcStageIter s eps τ (fun _ w ↦ F w) 0 v j - x₀‖
      refine ⟨max (Su.sup' (by simp [Sfin, Su]) id) (Sv.sup' (by simp [Sfin, Sv]) id), ?_, ?_, ?_⟩
      · refine le_max_of_le_left ?_
        have h0 : ‖u - x₀‖ ∈ Su := Finset.mem_image.mpr ⟨0, by simp [Sfin], by simp⟩
        exact (norm_nonneg _).trans (Finset.le_sup' id h0)
      · intro j hj
        have hm : ‖rkcStageIter s eps τ (fun _ w ↦ F w) 0 u j - x₀‖ ∈ Su :=
          Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (Finset.le_sup' id hm).trans (le_max_left _ _)
      · intro j hj
        have hm : ‖rkcStageIter s eps τ (fun _ w ↦ F w) 0 v j - x₀‖ ∈ Sv :=
          Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (Finset.le_sup' id hm).trans (le_max_right _ _)
    obtain ⟨Rmax, _, hu_mem, hv_mem⟩ := hRmax
    have hG_diff := norm_outerRkc_sub_outerRkc_on_ball F hs1 heps hτ.1.le (x₀ := x₀) (R := Rmax)
      hLbar_nn hsmallτ (fun a _ b _ ↦ hF_lip_glob a b) hu_mem hv_mem
    have hsum_u := rkcStageIter_sub_eq_sum s heps τ (fun _ w ↦ F w) 0 u s
    have hsum_v := rkcStageIter_sub_eq_sum s heps τ (fun _ w ↦ F w) 0 v s
    rw [oneStepIncrement_of_ne_zero Φ hτ.1.ne', oneStepIncrement_of_ne_zero Φ hτ.1.ne']
    have hΦ_u : Φ τ u - u = τ • ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
        F (rkcStageIter s eps τ (fun _ w ↦ F w) 0 u (k - 1)) := by
      dsimp [Φ]
      rw [emrkcAutonomousStep_apply, emrkcStep_apply,
        show emrkcGetStages τ rhoS eps = (s, ellS) from Prod.mk.eta.symm]
      dsimp only
      rw [← emrkcEta_def τ rhoS eps, hF_t]
      exact hsum_u
    have hΦ_v : Φ τ v - v = τ • ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k •
        F (rkcStageIter s eps τ (fun _ w ↦ F w) 0 v (k - 1)) := by
      dsimp [Φ]
      rw [emrkcAutonomousStep_apply, emrkcStep_apply,
        show emrkcGetStages τ rhoS eps = (s, ellS) from Prod.mk.eta.symm]
      dsimp only
      rw [← emrkcEta_def τ rhoS eps, hF_t]
      exact hsum_v
    rw [hΦ_u, hΦ_v, smul_smul, smul_smul, inv_mul_cancel₀ hτ.1.ne', one_smul, one_smul,
      ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.Icc 1 s,
            (rkcStageWeight s eps s k • F (rkcStageIter s eps τ (fun _ w ↦ F w) 0 u (k - 1)) -
              rkcStageWeight s eps s k • F (rkcStageIter s eps τ (fun _ w ↦ F w) 0 v (k - 1)))‖
        ≤ ∑ k ∈ Finset.Icc 1 s,
            ‖rkcStageWeight s eps s k •
              (F (rkcStageIter s eps τ (fun _ w ↦ F w) 0 u (k - 1)) -
                F (rkcStageIter s eps τ (fun _ w ↦ F w) 0 v (k - 1)))‖ := by
            refine (norm_sum_le _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub]
      _ ≤ ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k * (2 * Lbar * ‖u - v‖) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_mem := Finset.mem_Icc.mp hk
            have hw_nn : 0 ≤ rkcStageWeight s eps s k := rkcStageWeight_nonneg hs1 heps hk_mem.2
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
            refine mul_le_mul_of_nonneg_left ?_ hw_nn
            exact ((hF_lip_glob _ _).trans
              (mul_le_mul_of_nonneg_left (hG_diff (k - 1) (by omega)) hLbar_nn)).trans_eq
              (by ring)
      _ = (∑ k ∈ Finset.Icc 1 s, rkcStageWeight s eps s k) * (2 * Lbar * ‖u - v‖) :=
            (Finset.sum_mul _ _ _).symm
      _ = (2 * Lbar) * ‖u - v‖ := by rw [sum_rkcStageWeight_eq_one hs1 heps, one_mul]
  refine ⟨C_loc, hC_loc_nn, fun dt hdt n hnT ↦ ?_⟩
  have hloc : ∀ τ ∈ Set.Ioc (0 : ℝ) dt₀, ∀ t ∈ Set.Icc (0 : ℝ) (T - τ),
      ‖localTruncationDefect Φ
        (TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS) hv) τ
        (TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS) hv t x₀)‖ ≤
        C_loc * τ ^ 2 := by
    intro τ hτ t ht
    set y := TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS) hv t x₀
    have hy_mem : y ∈ Metric.closedBall x₀ R₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := norm_flowOfLipschitz_sub_self_le hv x₀ ht.1
      have htT : t ≤ T := by linarith [ht.2, hτ.1]
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT Kv.coe_nonneg)
      have ht0 := ht.1
      exact h1.trans (by dsimp [R₀]; gcongr)
    set s := (emrkcGetStages τ rhoS eps).1
    set ellS := (emrkcGetStages τ rhoS eps).2
    set η := emrkcEta τ rhoS eps
    set m := (emrkcGetStages η rhoF eps).1
    have hs1 : 1 ≤ s := one_le_emrkcGetStages τ rhoS eps
    have hm1 : 1 ≤ m := one_le_emrkcGetStages η rhoF eps
    have hη_pos : 0 < η := emrkcEta_pos hτ.1 heps_lt
    have hη_le : η ≤ η₀ :=
      (emrkcEta_le_two_div_beta_mul hτ.1.le heps_lt).trans
        (mul_le_mul_of_nonneg_left hτ.2 (by positivity))
    let F : (ι → ℝ) → (ι → ℝ) := fun w ↦
      emrkcAveragedForce (fun _ ↦ Λ₀) y_inf (fun _ z ↦ fF z) (fun _ z ↦ fS z) eps m 0 η w
    have hF_t :
        (fun τ₁ w ↦ emrkcAveragedForce (fun _ ↦ Λ₀) y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u)
          eps m τ₁ η w) = fun _ w ↦ F w := by
      funext τ₁ w
      exact emrkcAveragedForce_autonomous_t (fun _ ↦ Λ₀) y_inf fF fS eps m τ₁ η w
    have hF_bd_y : ‖F y‖ ≤ Mbar_R₀ := by
      have hbd := norm_emrkcAveragedForce_le_on_ball (fun _ ↦ Λ₀) y_inf hfF hfS
        (x₀ := x₀) hR₀_nn Ky.coe_nonneg hMΛ hη₀_nn (fun x _ z _ ↦ lip_norm_le hyInf x z)
        (fun _ _ w ↦ hΛ_bd w) heps hm1 hsmallF
      exact (hbd.2 η ⟨hη_pos.le, hη_le⟩ y hy_mem).trans_eq rfl
    have hF_lip_glob : ∀ a b : ι → ℝ, ‖F a - F b‖ ≤ Lbar * ‖a - b‖ := fun a b ↦ by
      let Rbig : ℝ := max ‖a - x₀‖ ‖b - x₀‖
      have hRbig : 0 ≤ Rbig := le_max_of_le_left (norm_nonneg _)
      have hFlip_ball := norm_emrkcAveragedForce_sub_le_on_ball (fun _ ↦ Λ₀) y_inf hfF hfS
        (x₀ := x₀) hRbig Ky.coe_nonneg hMΛ le_rfl hη₀_nn
        (fun x _ z _ ↦ lip_norm_le hyInf x z)
        (fun _ _ w ↦ hΛ_bd w) (fun _ _ _ _ w ↦ by simp) heps hm1 hsmallF
      have ha_mem : a ∈ Metric.closedBall x₀ Rbig := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_max_left ‖a - x₀‖ ‖b - x₀‖
      have hb_mem : b ∈ Metric.closedBall x₀ Rbig := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_max_right ‖a - x₀‖ ‖b - x₀‖
      have h1 := hFlip_ball.2 η ⟨hη_pos.le, hη_le⟩ a ha_mem b hb_mem
      simp only [mul_zero, zero_mul, add_zero] at h1
      exact h1
    have hball_y : ∀ w ∈ Metric.closedBall y (τ * (2 * Mbar_R₀)), ‖F w‖ ≤ 2 * Mbar_R₀ :=
      fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        have hFw : ‖F w - F y‖ ≤ Lbar * (τ * (2 * Mbar_R₀)) :=
          (hF_lip_glob w y).trans (mul_le_mul_of_nonneg_left hw hLbar_nn)
        have hsmallτ : 2 * Lbar * τ ≤ 1 := by
          have hτ2 := hτ.2
          calc 2 * Lbar * τ ≤ 2 * Lbar * dt₀ := by gcongr
            _ ≤ 1 := hsmallOuter
        have hLr : Lbar * (τ * (2 * Mbar_R₀)) ≤ Mbar_R₀ := by
          calc Lbar * (τ * (2 * Mbar_R₀)) = (2 * Lbar * τ) * Mbar_R₀ := by ring
            _ ≤ 1 * Mbar_R₀ := mul_le_mul_of_nonneg_right hsmallτ hMbar_nn
            _ = Mbar_R₀ := one_mul _
        have htri : ‖F w‖ ≤ ‖F w - F y‖ + ‖F y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (F w - F y) (F y)
        linarith only [htri, hFw, hLr, hF_bd_y]
    have hstep_eul :
        ‖Φ τ y - (y + τ • F y)‖ ≤ (2 * Lbar * Mbar_R₀) * τ ^ 2 := by
      dsimp [Φ]
      rw [emrkcAutonomousStep_apply, emrkcStep_apply,
        show emrkcGetStages τ rhoS eps = (s, ellS) from Prod.mk.eta.symm]
      dsimp only
      rw [← emrkcEta_def τ rhoS eps, hF_t]
      have h1 := NumericalAnalysis.norm_rkcStageIter_sub_euler_le hs1 heps
        (F := F) (y := y) (r := τ * (2 * Mbar_R₀)) (M := 2 * Mbar_R₀) (L := Lbar) (h := τ)
        (by positivity) hLbar_nn (by rw [abs_of_nonneg hτ.1.le])
        hball_y (fun a _ b _ ↦ hF_lip_glob a b) 0
      exact h1.trans_eq (by ring)
    have havg_err :
        ‖(y + τ • F y) - (y + τ • emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y)‖ ≤
          (Cavg * (2 / rkcBeta eps)) * τ ^ 2 := by
      have hcon := (emrkcAveragedForce_sub_rhs_on_ball (fun _ ↦ Λ₀) y_inf hfF hfS
        (x₀ := x₀) hR₀_nn Ky.coe_nonneg hMΛ hη₀_nn (fun x _ z _ ↦ lip_norm_le hyInf x z)
        (fun _ _ w ↦ hΛ_bd w) heps hm1 hsmallF).2 η ⟨hη_pos, hη_le⟩ y hy_mem
      have hη_τ : η ≤ (2 / rkcBeta eps) * τ := emrkcEta_le_two_div_beta_mul hτ.1.le heps_lt
      have hsp : (y + τ • F y) - (y + τ • emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y) =
          τ • (F y - emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y) := by
        rw [smul_sub]; abel
      rw [hsp, norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1]
      calc τ * ‖F y - emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y‖
          ≤ τ * (Cavg * η) := mul_le_mul_of_nonneg_left hcon hτ.1.le
        _ ≤ τ * (Cavg * ((2 / rkcBeta eps) * τ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_τ hCavg_nn) hτ.1.le
        _ = (Cavg * (2 / rkcBeta eps)) * τ ^ 2 := by ring
    have hv_y : ‖emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y‖ ≤ Mv := by
      have hy_dist : ‖y - x₀‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_mem
      have hlip : ‖emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y -
            emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS x₀‖ ≤ (Kv : ℝ) * R₀ :=
        (lip_norm_le hv y x₀).trans (mul_le_mul_of_nonneg_left hy_dist Kv.coe_nonneg)
      have htri := (show emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y =
          (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y -
            emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS x₀) +
            emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS x₀ by abel) ▸ norm_add_le _ _
      dsimp [Mv]; linarith
    have hex_eul :
        ‖TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS) hv τ y -
          (y + τ • emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y)‖ ≤
          ((Kv : ℝ) * Real.exp ((Kv : ℝ) * dt₀) * Mv) * τ ^ 2 := by
      have h1 := norm_flowOfLipschitz_sub_euler_le hv y hτ.1.le hτ.2
      exact h1.trans (by gcongr)
    rw [localTruncationDefect_apply]
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (Φ τ y) (y + τ • F y)
      (TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS) hv τ y)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (y + τ • F y)
      (y + τ • emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y)
      (TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS) hv τ y)
    rw [norm_sub_rev (y + τ • emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS y)] at htri2
    dsimp [C_loc]
    linarith
  have hconv := norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope (p := 1) (n := n)
    hv y₀ x₀ hΦ_lip (by positivity) hC_loc_nn (fun τ hτ t ht ↦ by
      simpa only [show (1 + 1 : ℕ) = 2 from rfl] using hloc τ hτ t ht) hdt hnT
  simpa only [pow_one] using hconv

private lemma geom_step_eq (q c x s : ℝ) (k : ℕ) :
    q * (q ^ k * x + c * s) + c = (q * q ^ k) * x + c * (q * s + 1) := by ring

/-- First-order global convergence (`thm:convergence`) of `emrkcAutonomousStep` for general
state-dependent `Λ(y)` on any bounded trajectory tube `closedBall x₀ R`. -/
theorem thm_emrkc_global_convergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS Kv : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (hv : LipschitzWith Kv (emrkcTotalRHS Λ y_inf fF fS))
    {x₀ y₀ : ι → ℝ} {R R' Ky MΛ LΛ eps rhoF rhoS dt₀ T : ℝ}
    (hR : 0 ≤ R) (hKy : 0 ≤ Ky) (hMΛ : 0 ≤ MΛ) (hLΛ : 0 ≤ LΛ)
    (heps : 0 ≤ eps) (heps_lt : eps < 3 / 2) (hdt₀ : 0 ≤ dt₀) (hT : 0 ≤ T)
    (hyInf : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
      ‖y_inf u - y_inf v‖ ≤ Ky * ‖u - v‖)
    (hΛ_bd : ∀ u ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ, ‖Λ u *ᵥ w‖ ≤ MΛ * ‖w‖)
    (hΛ_lip : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ,
      ‖(Λ u - Λ v) *ᵥ w‖ ≤ LΛ * ‖u - v‖ * ‖w‖)
    (hsmallF : 2 * (KF : ℝ) * ((2 / rkcBeta eps) * dt₀) ≤ 1)
    (hsmallOuter :
      let η₀ := (2 / rkcBeta eps) * dt₀
      let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
      let Lφ := Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My + η₀ * MΛ * LΛ * My)
      let LwE := 1 + η₀ * Lφ
      let Lbar := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
      2 * Lbar * dt₀ ≤ 1)
    (hball_R :
      let η₀ := (2 / rkcBeta eps) * dt₀
      let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
      let D0 := Real.exp (η₀ * MΛ) * (MΛ * My)
      let MFS := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
      let Mbar := 2 * (MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)) + D0
      R' + dt₀ * Mbar ≤ R)
    (hball_R' :
      let η₀ := (2 / rkcBeta eps) * dt₀
      let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
      let D0 := Real.exp (η₀ * MΛ) * (MΛ * My)
      let MFS := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
      let Mu := MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)
      let Mbar := 2 * Mu + D0
      let Lφ := Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My + η₀ * MΛ * LΛ * My)
      let LwE := 1 + η₀ * Lφ
      let Lbar := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
      let Cavg := (1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * MΛ * (MΛ * My) +
        (KF : ℝ) * Real.exp ((KF : ℝ) * η₀) * Mu + ((KF : ℝ) + (KS : ℝ)) * D0 +
        (3 / 2 : ℝ) * (KF : ℝ) * (2 * Mu)
      let Mv := ‖emrkcTotalRHS Λ y_inf fF fS x₀‖ + (Kv : ℝ) * R
      let Cloc := Lbar * Mbar + Cavg * (2 / rkcBeta eps) +
        (Kv : ℝ) * Real.exp ((Kv : ℝ) * dt₀) * Mv
      let Rexact := 2 * T * Real.exp ((Kv : ℝ) * T) * ‖emrkcTotalRHS Λ y_inf fF fS x₀‖
      Rexact + Real.exp ((2 * Lbar) * T) * ‖y₀ - x₀‖ +
        Cloc * dt₀ * gronwallEnvelope (2 * Lbar) T ≤ R') :
    let η₀ := (2 / rkcBeta eps) * dt₀
    let My := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
    let D0 := Real.exp (η₀ * MΛ) * (MΛ * My)
    let MFS := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
    let Mu := MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)
    let Mbar := 2 * Mu + D0
    let Lφ := Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My + η₀ * MΛ * LΛ * My)
    let LwE := 1 + η₀ * Lφ
    let Lbar := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
    let Cavg := (1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * MΛ * (MΛ * My) +
      (KF : ℝ) * Real.exp ((KF : ℝ) * η₀) * Mu + ((KF : ℝ) + (KS : ℝ)) * D0 +
      (3 / 2 : ℝ) * (KF : ℝ) * (2 * Mu)
    let Mv := ‖emrkcTotalRHS Λ y_inf fF fS x₀‖ + (Kv : ℝ) * R
    let Cloc := Lbar * Mbar + Cavg * (2 / rkcBeta eps) +
      (Kv : ℝ) * Real.exp ((Kv : ℝ) * dt₀) * Mv
    0 ≤ Cloc ∧ ∀ dt ∈ Set.Ioc (0 : ℝ) dt₀, ∀ n : ℕ, (n : ℝ) * dt ≤ T →
      ‖(emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt)^[n] y₀ -
        TauCeti.flowOfLipschitz (emrkcTotalRHS Λ y_inf fF fS) hv
          ((n : ℝ) * dt) x₀‖ ≤
        Real.exp ((2 * Lbar) * ((n : ℝ) * dt)) * ‖y₀ - x₀‖ +
          Cloc * dt * gronwallEnvelope (2 * Lbar) ((n : ℝ) * dt) := by
  intro η₀ My D0 MFS Mu Mbar Lφ LwE Lbar Cavg Mv Cloc
  have hβ : 0 < rkcBeta eps := by rw [rkcBeta_def]; linarith
  have hη₀_nn : 0 ≤ η₀ := by positivity
  have hMy_nn : 0 ≤ My := by positivity
  have hD0_nn : 0 ≤ D0 := by positivity
  have hMFS_nn : 0 ≤ MFS := by positivity
  have hMu_nn : 0 ≤ Mu := by positivity
  have hMbar_nn : 0 ≤ Mbar := by dsimp [Mbar]; positivity
  have hLφ_nn : 0 ≤ Lφ := by positivity
  have hLwE_nn : 0 ≤ LwE := by positivity
  have hLbar_nn : 0 ≤ Lbar := by dsimp [Lbar]; positivity
  have hCavg_nn : 0 ≤ Cavg := by dsimp [Cavg]; positivity
  have hMv_nn : 0 ≤ Mv := by positivity
  have hCloc_nn : 0 ≤ Cloc := by dsimp [Cloc]; positivity
  let Rexact : ℝ := 2 * T * Real.exp ((Kv : ℝ) * T) * ‖emrkcTotalRHS Λ y_inf fF fS x₀‖
  have hRexact_nn : 0 ≤ Rexact := by positivity
  have hgron_T : 0 ≤ gronwallEnvelope (2 * Lbar) T :=
    gronwallEnvelope_nonneg (mul_nonneg zero_le_two hLbar_nn) hT
  have hball_R'_folded :
      Rexact + Real.exp ((2 * Lbar) * T) * ‖y₀ - x₀‖ +
        Cloc * dt₀ * gronwallEnvelope (2 * Lbar) T ≤ R' := hball_R'
  refine ⟨hCloc_nn, fun dt hdt n hnT ↦ ?_⟩
  have hdt_pos : 0 < dt := hdt.1
  have hdt_nn : 0 ≤ dt := hdt_pos.le
  let Φ := emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS
  let φ := TauCeti.flowOfLipschitz (emrkcTotalRHS Λ y_inf fF fS) hv
  have hloc_ball := (thm_emrkc_local_error Λ y_inf hfF hfS hv hR hKy hMΛ hLΛ
    (rhoF := rhoF) (rhoS := rhoS) heps heps_lt hdt₀ hyInf hΛ_bd hΛ_lip hsmallF hball_R).2
  have hind : ∀ k ≤ n, ‖(Φ dt)^[k] y₀ - φ ((k : ℝ) * dt) x₀‖ ≤
      (1 + dt * (2 * Lbar)) ^ k * ‖y₀ - x₀‖ +
        Cloc * dt ^ 2 * ∑ j ∈ Finset.range k, (1 + dt * (2 * Lbar)) ^ j := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [φ]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have ihk := ih hk_le
      have hk_T : (k : ℝ) * dt ≤ T := by
        have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        have h1 : (k : ℝ) * dt ≤ (n : ℝ) * dt := mul_le_mul_of_nonneg_right hk_n hdt_nn
        exact h1.trans hnT
      have hv_exact : ‖φ ((k : ℝ) * dt) x₀ - x₀‖ ≤ Rexact := by
        have h1 := norm_flowOfLipschitz_sub_self_le hv x₀ (mul_nonneg (Nat.cast_nonneg k) hdt_nn)
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_T Kv.coe_nonneg)
        have hkn : 0 ≤ (k : ℝ) * dt := mul_nonneg (Nat.cast_nonneg k) hdt_nn
        exact h1.trans (by dsimp [Rexact]; gcongr)
      have hv_mem : φ ((k : ℝ) * dt) x₀ ∈ Metric.closedBall x₀ R' := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h2 : 0 ≤ Real.exp ((2 * Lbar) * T) * ‖y₀ - x₀‖ :=
          mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        have h3 : 0 ≤ Cloc * dt₀ * gronwallEnvelope (2 * Lbar) T :=
          mul_nonneg (mul_nonneg hCloc_nn hdt₀) hgron_T
        linarith only [hv_exact, hball_R'_folded, h2, h3]
      have hu_mem : (Φ dt)^[k] y₀ ∈ Metric.closedBall x₀ R' := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hbase_nn : 0 ≤ 1 + dt * (2 * Lbar) :=
          add_nonneg zero_le_one (mul_nonneg hdt_nn (mul_nonneg zero_le_two hLbar_nn))
        have hpow : (1 + dt * (2 * Lbar)) ^ k ≤ Real.exp ((2 * Lbar) * T) := calc
          (1 + dt * (2 * Lbar)) ^ k ≤ (Real.exp (dt * (2 * Lbar))) ^ k :=
            pow_le_pow_left₀ hbase_nn
              (by linarith only [Real.add_one_le_exp (dt * (2 * Lbar))]) k
          _ = Real.exp ((2 * Lbar) * ((k : ℝ) * dt)) := by
              rw [← Real.exp_nat_mul]; congr 1; rw [mul_comm (2 * Lbar), mul_assoc]
          _ ≤ Real.exp ((2 * Lbar) * T) :=
              Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hk_T (mul_nonneg zero_le_two hLbar_nn))
        have hsum_le : dt * ∑ j ∈ Finset.range k, (1 + dt * (2 * Lbar)) ^ j ≤
            gronwallEnvelope (2 * Lbar) T :=
          (mul_geom_sum_le_gronwallEnvelope' hdt_nn (mul_nonneg zero_le_two hLbar_nn) k).trans
            (gronwallEnvelope_mono_right (mul_nonneg zero_le_two hLbar_nn) hk_T)
        have hsum_nn : 0 ≤ dt * ∑ j ∈ Finset.range k, (1 + dt * (2 * Lbar)) ^ j :=
          mul_nonneg hdt_nn (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hbase_nn _)
        have hterm1 : (1 + dt * (2 * Lbar)) ^ k * ‖y₀ - x₀‖ ≤
            Real.exp ((2 * Lbar) * T) * ‖y₀ - x₀‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        have hterm2 : Cloc * dt ^ 2 * ∑ j ∈ Finset.range k, (1 + dt * (2 * Lbar)) ^ j ≤
            Cloc * dt₀ * gronwallEnvelope (2 * Lbar) T := by
          calc Cloc * dt ^ 2 * ∑ j ∈ Finset.range k, (1 + dt * (2 * Lbar)) ^ j
              = Cloc * dt * (dt * ∑ j ∈ Finset.range k, (1 + dt * (2 * Lbar)) ^ j) := by
                  rw [sq, ← mul_assoc Cloc dt dt, mul_assoc (Cloc * dt) dt _]
            _ ≤ Cloc * dt₀ * gronwallEnvelope (2 * Lbar) T :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdt.2 hCloc_nn)
                  hsum_le hsum_nn (mul_nonneg hCloc_nn hdt₀)
        have hsp : (Φ dt)^[k] y₀ - x₀ =
            ((Φ dt)^[k] y₀ - φ ((k : ℝ) * dt) x₀) + (φ ((k : ℝ) * dt) x₀ - x₀) := by abel
        have htri := hsp ▸ norm_add_le
          ((Φ dt)^[k] y₀ - φ ((k : ℝ) * dt) x₀) (φ ((k : ℝ) * dt) x₀ - x₀)
        linarith only [ihk, hv_exact, hterm1, hterm2, hball_R'_folded, htri]
      have hloc_k := hloc_ball dt ⟨hdt_nn, hdt.2⟩ (φ ((k : ℝ) * dt) x₀) hv_mem
      have hlip_k := norm_emrkcAutonomousStep_sub_le_on_ball Λ y_inf hfF hfS hR hKy hMΛ hLΛ
        (rhoF := rhoF) (rhoS := rhoS) heps heps_lt hyInf hΛ_bd hΛ_lip hsmallF hsmallOuter
        hball_R ⟨hdt_nn, hdt.2⟩ hu_mem hv_mem
      have href : φ (((k + 1 : ℕ) : ℝ) * dt) x₀ = φ dt (φ ((k : ℝ) * dt) x₀) := by
        dsimp [φ]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((k : ℝ) * dt) dt, Flow.map_add]
      rw [Function.iterate_succ_apply', href]
      have hsplit : Φ dt ((Φ dt)^[k] y₀) - φ dt (φ ((k : ℝ) * dt) x₀) =
          (Φ dt ((Φ dt)^[k] y₀) - Φ dt (φ ((k : ℝ) * dt) x₀)) +
            (Φ dt (φ ((k : ℝ) * dt) x₀) - φ dt (φ ((k : ℝ) * dt) x₀)) := by abel
      have hbase_nn : 0 ≤ 1 + dt * (2 * Lbar) :=
        add_nonneg zero_le_one (mul_nonneg hdt_nn (mul_nonneg zero_le_two hLbar_nn))
      calc ‖Φ dt ((Φ dt)^[k] y₀) - φ dt (φ ((k : ℝ) * dt) x₀)‖
          ≤ ‖Φ dt ((Φ dt)^[k] y₀) - Φ dt (φ ((k : ℝ) * dt) x₀)‖ +
              ‖Φ dt (φ ((k : ℝ) * dt) x₀) - φ dt (φ ((k : ℝ) * dt) x₀)‖ :=
              hsplit ▸ norm_add_le _ _
        _ ≤ (1 + dt * (2 * Lbar)) * ‖(Φ dt)^[k] y₀ - φ ((k : ℝ) * dt) x₀‖ + Cloc * dt ^ 2 :=
              add_le_add hlip_k hloc_k
        _ ≤ (1 + dt * (2 * Lbar)) * ((1 + dt * (2 * Lbar)) ^ k * ‖y₀ - x₀‖ +
              Cloc * dt ^ 2 * ∑ j ∈ Finset.range k, (1 + dt * (2 * Lbar)) ^ j) +
              Cloc * dt ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left ihk hbase_nn) le_rfl
        _ = (1 + dt * (2 * Lbar)) ^ (k + 1) * ‖y₀ - x₀‖ +
              Cloc * dt ^ 2 * ∑ j ∈ Finset.range (k + 1), (1 + dt * (2 * Lbar)) ^ j := by
              rw [Finset.sum_range_succ', pow_zero]
              simp_rw [pow_succ', ← Finset.mul_sum]
              exact geom_step_eq _ _ _ _ k
  have hn := hind n le_rfl
  have hpow : (1 + dt * (2 * Lbar)) ^ n ≤ Real.exp ((2 * Lbar) * ((n : ℝ) * dt)) := calc
    (1 + dt * (2 * Lbar)) ^ n ≤ (Real.exp (dt * (2 * Lbar))) ^ n :=
      pow_le_pow_left₀
        (add_nonneg zero_le_one (mul_nonneg hdt_nn (mul_nonneg zero_le_two hLbar_nn)))
        (by linarith only [Real.add_one_le_exp (dt * (2 * Lbar))]) n
    _ = Real.exp ((2 * Lbar) * ((n : ℝ) * dt)) := by
        rw [← Real.exp_nat_mul]; congr 1; rw [mul_comm (2 * Lbar), mul_assoc]
  have hsum := mul_geom_sum_le_gronwallEnvelope' hdt_nn (mul_nonneg zero_le_two hLbar_nn) n
  calc ‖(Φ dt)^[n] y₀ - φ ((n : ℝ) * dt) x₀‖
      ≤ (1 + dt * (2 * Lbar)) ^ n * ‖y₀ - x₀‖ +
          Cloc * dt * (dt * ∑ j ∈ Finset.range n, (1 + dt * (2 * Lbar)) ^ j) := by
          exact hn.trans_eq (by rw [sq, ← mul_assoc Cloc dt dt, mul_assoc (Cloc * dt) dt _])
    _ ≤ Real.exp ((2 * Lbar) * ((n : ℝ) * dt)) * ‖y₀ - x₀‖ +
          Cloc * dt * gronwallEnvelope (2 * Lbar) ((n : ℝ) * dt) :=
          add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hsum (mul_nonneg hCloc_nn hdt_nn))

end ConvergenceTheorems

end Papers.arxiv_2401_01745
