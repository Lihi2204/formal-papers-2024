module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: CH Ramanjaneyulu, Dinesh Nayak, D K K
   Vamsi, "A Study of Quantitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction", arXiv:2405.07183 (v1), https://arxiv.org/abs/2405.07183v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07183.OptimalControl

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Dosage Delay Optimal Drug Regimen Existence (`arXiv:2405.07183v1`)

This module proves existence of optimal six-component multidrug therapy (MDT) controls
$(D_{11}^*, D_{21}^*, D_{31}^*, D_{12}^*, D_{22}^*, D_{32}^*)$ for the Section 5 two-dosage
delayed-administration 11-compartment model of Type-I Lepra reaction with arbitrary dosage delay
$\tau \ge 0$ and toxicity delay $\tau_d \ge 0$, attaining the global infimum of `delayDosageCost`
over `delayAdmissibleSolutions`, together with its clinical benchmark instantiation.

## Main declarations

* `Papers.arxiv_2405_07183.exists_optimal_delayDosage_control`:
  global existence of optimal two-dosage delayed MDT controls on `[0, T]`.
* `Papers.arxiv_2405_07183.exists_optimal_clinical_delayDosage`:
  concrete instantiation on the Section 5.2 clinical simulation benchmark (`T = 60`, `tau = 30`,
  `tauD = 30`, `P = Q = R = 3/2`, `dMax = ![600, 3000, 300, 600, 3000, 300]`).

## Source correspondence

Read against `main.tex` (`arXiv:2405.07183v1`):

* Section 5.1 (`main.tex:1346-1352`, Section 5.2 benchmark `main.tex:1419-1431`):
  `exists_optimal_delayDosage_control`, `exists_optimal_clinical_delayDosage`.

## Formalization Notes

None in this module (using the repaired `delayDosageRHS` from `Defs`).
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_07183


/-- **Existence of an Optimal Two-Dosage Delayed Drug Regimen (`main.tex:1351`).**
For nonnegative biological rate parameters `K`, nonnegative quadratic weights $P, Q, R \ge 0$,
horizon $T \ge 0$, dosage delay $\tau \ge 0$, toxicity delay $\tau_d \ge 0$, nonnegative drug caps
`dMax ≥ 0`, nonnegative initial core compartments `x₀`, continuous nonnegative pre-initial plasma
history `φ` on $[-(\tau + \tau_d), 0]$ with $\varphi(0) = c_1(0)$, and admissible pre-initial
control history `ψ_hist` on $[-\tau, 0]$, the admissible set `delayAdmissibleSolutions` is
nonempty and admits an optimal two-dosage control $u^*$ and trajectory $x^*$ attaining the global
infimum of `delayDosageCost`. -/
theorem exists_optimal_delayDosage_control {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {P Q R T tau tauD : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T) (htau : 0 ≤ tau) (htauD : 0 ≤ tauD)
    {dMax : Fin 6 → ℝ} (hdMax : ∀ j : Fin 6, 0 ≤ dMax j)
    {x₀ : CompartmentVec} (hx₀ : NonnegCoreCompartments x₀)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc (-(tau + tauD)) 0))
    (hφ0 : φ 0 = concPlasma x₀) (hφ_nn : ∀ s ∈ Icc (-(tau + tauD)) 0, 0 ≤ φ s)
    {ψ_hist : ℝ → DelayControlVec}
    (hψ_hist : ODE.IsAdmissibleControlOn (delayControlBox dMax) (-tau) 0 ψ_hist) :
    let Ω := delayAdmissibleSolutions K T tau tauD dMax x₀ φ ψ_hist
    Ω.Nonempty ∧
    ∃ (x_star : ℝ → CompartmentVec) (u_star : ℝ → DelayControlVec),
      (x_star, u_star) ∈ Ω ∧
      (∀ t ∈ Icc 0 T, NonnegCoreCompartments (x_star t)) ∧
      (∀ pair ∈ Ω, delayDosageCost P Q R T tau x_star u_star ≤
        delayDosageCost P Q R T tau pair.1 pair.2) ∧
      delayDosageCost P Q R T tau x_star u_star =
        sInf ((fun pair ↦ delayDosageCost P Q R T tau pair.1 pair.2) '' Ω) := by
  intro Ω
  let U := delayControlBox dMax
  let μ := volume.restrict (Icc 0 T)
  set mDrug : ℝ := (dMax 0 + dMax 1 + dMax 2) + (dMax 3 + dMax 4 + dMax 5)
  have hmDrug : 0 ≤ mDrug := add_nonneg
    (add_nonneg (add_nonneg (hdMax 0) (hdMax 1)) (hdMax 2))
    (add_nonneg (add_nonneg (hdMax 3) (hdMax 4)) (hdMax 5))
  set R_all : ℝ := max (max (compartmentNormBound K T mDrug x₀) mDrug) 0
  have hR_all : 0 ≤ R_all := le_max_right _ _
  let u_init : ℝ → DelayControlVec := fun s ↦ if s ∈ Ico (-tau) 0 then ψ_hist s else 0
  have hu_init_adm : ODE.IsAdmissibleControlOn U 0 T u_init := by
    have h0_on : ∀ t ∈ Icc 0 T, u_init t = 0 := fun t ht ↦ by
      simp [u_init, show ¬ (t < 0) from not_lt.mpr ht.1]
    refine ⟨(aestronglyMeasurable_const (b := (0 : DelayControlVec))).aemeasurable.congr
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (h0_on t ht).symm),
      fun t ht ↦ by rw [h0_on t ht]; exact zero_mem_delayControlBox hdMax⟩
  obtain ⟨x_init, hx_init_traj, -, -, -⟩ :=
    existsUnique_delayDosageTrajectory hK hT htau htauD hdMax hx₀ hφ_cont hφ0 hφ_nn hψ_hist
      hu_init_adm fun s hs ↦ by dsimp only [u_init]; split_ifs; rfl
  have hΩ_ne : Ω.Nonempty := ⟨(x_init, u_init), hu_init_adm, hx_init_traj⟩
  refine ⟨hΩ_ne, ?_⟩
  have htraj_props {x : ℝ → CompartmentVec} {u : ℝ → DelayControlVec} (hpair : (x, u) ∈ Ω) :
      ContinuousOn x (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, NonnegCoreCompartments (x t)) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R_all) := by
    rcases mem_delayAdmissibleSolutions_iff.mp hpair with ⟨hu, hx_traj⟩
    obtain ⟨x_can, _, hx_nn, hx_norm, hx_uniq⟩ :=
      existsUnique_delayDosageTrajectory hK hT htau htauD hdMax hx₀ hφ_cont hφ0 hφ_nn hψ_hist
        hu hx_traj.2.1
    have heq := hx_uniq x hx_traj
    refine ⟨uIcc_of_le hT ▸ hx_traj.2.2.1.continuousOn,
      fun t ht ↦ heq ht ▸ hx_nn t ht,
      fun t ht ↦ (heq ht ▸ hx_norm t ht).trans
        ((le_max_left (compartmentNormBound K T mDrug x₀) mDrug).trans (le_max_left _ 0))⟩
  obtain ⟨M_Ψ, hM_Ψ⟩ := (isCompact_delayControlBox dMax).exists_bound_of_continuousOn
    (continuous_delayControlPenalty P Q R).continuousOn
  obtain ⟨R_U0, hR_U0⟩ := isBounded_iff_forall_norm_le.mp (isBounded_delayControlBox dMax)
  set R_U : ℝ := max R_U0 0
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R_U := fun w hw ↦ (hR_U0 w hw).trans (le_max_left _ _)
  have hIB_int {x : ℝ → CompartmentVec} (hx_cont : ContinuousOn x (Icc 0 T)) :
      IntervalIntegrable (fun t ↦ infected (x t) + bacteria (x t)) volume 0 T := by
    have hI_c : ContinuousOn (fun t ↦ infected (x t)) (Icc 0 T) := by
      simp_rw [infected_def]; exact (PiLp.continuous_apply 2 _ 3).comp_continuousOn hx_cont
    have hB_c : ContinuousOn (fun t ↦ bacteria (x t)) (Icc 0 T) := by
      simp_rw [bacteria_def]; exact (PiLp.continuous_apply 2 _ 4).comp_continuousOn hx_cont
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hI_c.add hB_c).integrableOn_Icc
  have hΨ_int {w : ℝ → DelayControlVec} (hw : ODE.IsAdmissibleControlOn U 0 T w) :
      IntervalIntegrable (fun t ↦ delayControlPenalty P Q R (w t)) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((integrableOn_const (C := max M_Ψ 0) (hs := measure_Icc_lt_top.ne)).mono'
        ((continuous_delayControlPenalty P Q R).comp_aestronglyMeasurable
          hw.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hM_Ψ _ (hw.2 t ht)).trans (le_max_left _ _)
  let V : Set ℝ := (fun pair ↦ delayDosageCost P Q R T tau pair.1 pair.2) '' Ω
  have hV_ne : V.Nonempty := hΩ_ne.image _
  have hV_bdd : BddBelow V := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨x, u⟩, hpair, rfl⟩
    obtain ⟨hx_cont, hx_nn, -⟩ := htraj_props hpair
    rcases mem_delayAdmissibleSolutions_iff.mp hpair with ⟨hu, hx_traj⟩
    dsimp only
    rw [delayDosageCost_def]
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
    rw [delayDosageLagrangian_eq_add_penalty, delayControlPenalty_def]
    rcases (nonnegCoreCompartments_iff _).mp (hx_nn t ht) with ⟨-, -, -, hIt, hBt⟩
    set w := effectiveDelayControl tau u t
    have h0 := sq_nonneg (w.ofLp 0)
    have h1 := sq_nonneg (w.ofLp 1)
    have h2 := sq_nonneg (w.ofLp 2)
    have h3 := sq_nonneg (w.ofLp 3)
    have h4 := sq_nonneg (w.ofLp 4)
    have h5 := sq_nonneg (w.ofLp 5)
    nlinarith
  set I_opt : ℝ := sInf V
  have hex_seq (n : ℕ) : ∃ pair ∈ Ω,
      delayDosageCost P Q R T tau pair.1 pair.2 < I_opt + 1 / ((n : ℝ) + 1) := by
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨pair, hp, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt hV_ne (lt_add_of_pos_right I_opt hpos_n)
    exact ⟨pair, hp, hr⟩
  choose p_seq hp_seq hcost_lt using hex_seq
  let x_seq : ℕ → ℝ → CompartmentVec := fun n ↦ (p_seq n).1
  let u_seq : ℕ → ℝ → DelayControlVec := fun n ↦ (p_seq n).2
  let w_seq : ℕ → ℝ → DelayControlVec := fun n ↦ effectiveDelayControl tau (u_seq n)
  have hu_seq (n : ℕ) : ODE.IsAdmissibleControlOn U 0 T (u_seq n) :=
    (mem_delayAdmissibleSolutions_iff.mp (hp_seq n)).1
  have hx_traj_seq (n : ℕ) :
      IsDelayDosageTrajectory K T tau tauD x₀ φ ψ_hist (u_seq n) (x_seq n) :=
    (mem_delayAdmissibleSolutions_iff.mp (hp_seq n)).2
  have hw_seq (n : ℕ) : ODE.IsAdmissibleControlOn U 0 T (w_seq n) :=
    isAdmissibleControlOn_effectiveDelayControl htau hψ_hist (hu_seq n) (hx_traj_seq n).2.1
  have hx_cont_seq (n : ℕ) : ContinuousOn (x_seq n) (Icc 0 T) := (htraj_props (hp_seq n)).1
  have hx_nn_seq (n : ℕ) : ∀ t ∈ Icc 0 T, NonnegCoreCompartments (x_seq n t) :=
    (htraj_props (hp_seq n)).2.1
  have hx_norm_seq (n : ℕ) : ∀ t ∈ Icc 0 T, ‖x_seq n t‖ ≤ R_all :=
    (htraj_props (hp_seq n)).2.2
  have hcost_ge (n : ℕ) : I_opt ≤ delayDosageCost P Q R T tau (x_seq n) (u_seq n) :=
    csInf_le hV_bdd ⟨p_seq n, hp_seq n, rfl⟩
  have hcost_lim : Tendsto (fun n ↦ delayDosageCost P Q R T tau (x_seq n) (u_seq n))
      atTop (𝓝 I_opt) := by
    have hup : Tendsto (fun n : ℕ ↦ I_opt + 1 / ((n : ℝ) + 1)) atTop (𝓝 I_opt) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := I_opt)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hcost_ge
      fun n ↦ (hcost_lt n).le
  obtain ⟨v_raw, -, -, ψ_sub, hψ_sub, ⟨hm_seq, hv_raw_mem, hweak_ψ⟩, -⟩ :=
    TauCeti.exists_subseq_weakStar_of_ae_norm_le (μ := μ)
      (fun n ↦ (hw_seq n).aestronglyMeasurable) (fun n ↦ (hw_seq n).ae_norm_le hU_norm)
  obtain ⟨L_pk, hL_pk⟩ := lipschitzWith_pkDrift K
  have hpk_sol_seq (n : ℕ) : ∀ t ∈ Icc 0 T,
      projPkCLM (x_seq n t) = projPkCLM x₀ +
        ∫ s in (0 : ℝ)..t, (pkDrift K (projPkCLM (x_seq n s)) +
          delayPkInputCLM K (w_seq n s)) := by
    intro t ht
    have hy0 : x_seq n 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        (hx_traj_seq n).2.2.2 0 (left_mem_Icc.mpr hT)
    let yTox : ℝ → ℝ := fun s ↦
      concPlasma (x_seq n (s - tau - tauD)) + concPlasma (x_seq n (s - tauD))
    have hyTox_cont : ContinuousOn yTox (Icc 0 T) := by
      have h1 : ContinuousOn (fun s ↦ concPlasma (x_seq n (s - tau - tauD))) (Icc 0 T) :=
        (continuousOn_shifted_concPlasma (add_nonneg htau htauD) le_rfl hφ_cont hφ0
          (hx_cont_seq n) hy0 (hx_traj_seq n).1).congr fun s _ ↦ by dsimp; rw [sub_sub]
      have h2 : ContinuousOn (fun s ↦ concPlasma (x_seq n (s - tauD))) (Icc 0 T) :=
        continuousOn_shifted_concPlasma htauD (by linarith) hφ_cont hφ0
          (hx_cont_seq n) hy0 (hx_traj_seq n).1
      exact h1.add h2
    obtain ⟨M_tn, hM_tn⟩ := isCompact_Icc.exists_bound_of_continuousOn hyTox_cont
    have hm_w := (hw_seq n).aestronglyMeasurable
    have hDrug_m : AEStronglyMeasurable
        (fun s ↦ ((w_seq n s).ofLp 0 + (w_seq n s).ofLp 1 + (w_seq n s).ofLp 2) +
          ((w_seq n s).ofLp 3 + (w_seq n s).ofLp 4 + (w_seq n s).ofLp 5)) μ :=
      ((((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm_w).add
        ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm_w)).add
        ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm_w)).add
        ((((PiLp.continuous_apply 2 _ 3).comp_aestronglyMeasurable hm_w).add
          ((PiLp.continuous_apply 2 _ 4).comp_aestronglyMeasurable hm_w)).add
          ((PiLp.continuous_apply 2 _ 5).comp_aestronglyMeasurable hm_w))
    have hDrug_b : ∀ s ∈ Icc 0 T,
        |((w_seq n s).ofLp 0 + (w_seq n s).ofLp 1 + (w_seq n s).ofLp 2) +
          ((w_seq n s).ofLp 3 + (w_seq n s).ofLp 4 + (w_seq n s).ofLp 5)| ≤ mDrug := fun s hs ↦ by
      have hb := mem_delayControlBox_iff.mp ((hw_seq n).2 s hs)
      rw [abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (hb 0).1 (hb 1).1) (hb 2).1)
        (add_nonneg (add_nonneg (hb 3).1 (hb 4).1) (hb 5).1))]
      exact add_le_add (add_le_add (add_le_add (hb 0).2 (hb 1).2) (hb 2).2)
        (add_le_add (add_le_add (hb 3).2 (hb 4).2) (hb 5).2)
    have hvel_int : IntegrableOn
        (fun s ↦ delayDosageRHS K (concPlasma (x_seq n (s - tau - tauD)))
          (concPlasma (x_seq n (s - tauD))) (x_seq n s) (u_seq n (s - tau)) (u_seq n s))
        (Icc 0 T) :=
      integrableOn_coreCompartmentRHS hK hDrug_m
        (hyTox_cont.aestronglyMeasurable measurableSet_Icc) hDrug_b hM_tn (hx_cont_seq n)
    have hvi : IntervalIntegrable
        (fun s ↦ delayDosageRHS K (concPlasma (x_seq n (s - tau - tauD)))
          (concPlasma (x_seq n (s - tauD))) (x_seq n s) (u_seq n (s - tau)) (u_seq n s))
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [(hx_traj_seq n).2.2.2 t ht, map_add, ← projPkCLM.intervalIntegral_comp_comm hvi]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [delayDosageRHS_eq_effectiveDelayControl, projPk_coreCompartmentRHS]; rfl
  obtain ⟨-, σ, zPk_star, w_star, hσ, hw_star_meas, hw_star_adm, hw_star_ae, -, -,
      hpk_unif0, hzPk_star_sol⟩ :=
    ODE.exists_subseq_tendstoUniformlyOn_controlAffine_of_tendsto_toWeakSpace_Lp hT
      (isCompact_closedBall (0 : PkVec) R_all) (delayControlBox_nonempty hdMax)
      (isClosed_delayControlBox dMax) (convex_delayControlBox dMax)
      (isBounded_delayControlBox dMax) hL_pk.continuous
      (continuous_const : Continuous fun _ : PkVec ↦ delayPkInputCLM K)
      (fun k ↦ hw_seq (ψ_sub k)) ⟨fun k ↦ hm_seq (ψ_sub k), hweak_ψ⟩
      (fun k ↦ projPkCLM.continuous.comp_continuousOn (hx_cont_seq (ψ_sub k)))
      (fun k t ht ↦ mem_closedBall_zero_iff.mpr
        ((norm_projPkCLM_le _).trans (hx_norm_seq (ψ_sub k) t ht)))
      (fun k ↦ hpk_sol_seq (ψ_sub k))
  let U_eff : ℝ → Set DelayControlVec := fun t ↦
    {w ∈ U | t < min T tau →
      w.ofLp 0 = (ψ_hist (t - tau)).ofLp 0 ∧
      w.ofLp 1 = (ψ_hist (t - tau)).ofLp 1 ∧
      w.ofLp 2 = (ψ_hist (t - tau)).ofLp 2}
  have hU_eff_closed (t : ℝ) : IsClosed (U_eff t) := by
    by_cases hlt : t < min T tau
    · have heq : U_eff t = U ∩ ({w | w.ofLp 0 = (ψ_hist (t - tau)).ofLp 0} ∩
          ({w | w.ofLp 1 = (ψ_hist (t - tau)).ofLp 1} ∩
            {w | w.ofLp 2 = (ψ_hist (t - tau)).ofLp 2})) := by
        ext w
        exact ⟨fun ⟨hwU, himp⟩ ↦ ⟨hwU, (himp hlt).1, (himp hlt).2.1, (himp hlt).2.2⟩,
          fun ⟨hwU, e0, e1, e2⟩ ↦ ⟨hwU, fun _ ↦ ⟨e0, e1, e2⟩⟩⟩
      rw [heq]
      exact (isClosed_delayControlBox dMax).inter
        ((isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
          ((isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
            (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const)))
    · have heq : U_eff t = U := by
        ext w
        exact ⟨fun h ↦ h.1, fun hwU ↦ ⟨hwU, fun h ↦ False.elim (hlt h)⟩⟩
      rw [heq]; exact isClosed_delayControlBox dMax
  have hU_eff_conv (t : ℝ) : Convex ℝ (U_eff t) := by
    rintro w₁ ⟨hw₁U, hw₁eq⟩ w₂ ⟨hw₂U, hw₂eq⟩ a b ha hb hab
    refine ⟨convex_delayControlBox dMax hw₁U hw₂U ha hb hab, fun hlt ↦ ?_⟩
    rcases hw₁eq hlt with ⟨e10, e11, e12⟩
    rcases hw₂eq hlt with ⟨e20, e21, e22⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e10, e11, e12, e20, e21, e22]
    exact ⟨by linear_combination (ψ_hist (t - tau)).ofLp 0 * hab,
      by linear_combination (ψ_hist (t - tau)).ofLp 1 * hab,
      by linear_combination (ψ_hist (t - tau)).ofLp 2 * hab⟩
  have hS_closed : IsClosed {v : Lp DelayControlVec 2 μ | ∀ᵐ t ∂μ, v t ∈ U_eff t} := by
    refine isSeqClosed_iff_isClosed.mp fun f g hf hlim ↦ ?_
    obtain ⟨ν, -, hν⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    filter_upwards [ae_all_iff.mpr fun k ↦ hf (ν k), hν] with t htf hνt
    exact (hU_eff_closed t).mem_of_tendsto hνt (Eventually.of_forall htf)
  have hS_conv : Convex ℝ {v : Lp DelayControlVec 2 μ | ∀ᵐ t ∂μ, v t ∈ U_eff t} := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change ∀ᵐ t ∂μ, (a • v₁ + b • v₂) t ∈ U_eff t
    filter_upwards [Lp.coeFn_add (a • v₁) (b • v₂), Lp.coeFn_smul a v₁, Lp.coeFn_smul b v₂,
      hv₁, hv₂] with t hadd ha₁ hb₂ ht₁ ht₂
    rw [hadd, Pi.add_apply, ha₁, hb₂, Pi.smul_apply, Pi.smul_apply]
    exact hU_eff_conv t ht₁ ht₂ ha hb hab
  have hw_mem_eff (k : ℕ) : ∀ᵐ t ∂μ, (hm_seq (ψ_sub k)).toLp (w_seq (ψ_sub k)) t ∈ U_eff t := by
    filter_upwards [(hm_seq (ψ_sub k)).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t heq ht
    rw [heq]
    refine ⟨(hw_seq (ψ_sub k)).2 t ht, fun hlt ↦ ?_⟩
    have hmem : t - tau ∈ Ico (-tau) 0 := ⟨by linarith [ht.1], by linarith [min_le_right T tau]⟩
    have hhist := (hx_traj_seq (ψ_sub k)).2.1 _ hmem
    simp [w_seq, effectiveDelayControl_def, hhist]
  have hv₀_mem_eff : ∀ᵐ t ∂μ, (hv_raw_mem.toLp v_raw) t ∈ U_eff t :=
    (TauCeti.isWeakSeqClosed_iff.mp (hS_closed.isWeakSeqClosed_of_convex hS_conv))
      hw_mem_eff hweak_ψ
  have hw_star_eff_ae : ∀ᵐ t ∂μ, w_star t ∈ U_eff t := by
    filter_upwards [hw_star_ae, hv₀_mem_eff] with t heq hmem
    rwa [heq]
  let u_on_pos : ℝ → DelayControlVec := fun s ↦
    (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![
      if s + tau ≤ T then (w_star (s + tau)).ofLp 0 else 0,
      if s + tau ≤ T then (w_star (s + tau)).ofLp 1 else 0,
      if s + tau ≤ T then (w_star (s + tau)).ofLp 2 else 0,
      (w_star s).ofLp 3,
      (w_star s).ofLp 4,
      (w_star s).ofLp 5
    ]
  have hu_on_pos_meas : Measurable u_on_pos := by
    have hshift : Measurable (fun s ↦ w_star (s + tau)) :=
      hw_star_meas.comp (measurable_id.add_const tau)
    have hle_set : MeasurableSet {s : ℝ | s + tau ≤ T} :=
      isClosed_le (continuous_id.add continuous_const) continuous_const |>.measurableSet
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ ?_)
    fin_cases j
    · exact Measurable.ite hle_set ((PiLp.continuous_apply 2 _ 0).measurable.comp hshift)
        measurable_const
    · exact Measurable.ite hle_set ((PiLp.continuous_apply 2 _ 1).measurable.comp hshift)
        measurable_const
    · exact Measurable.ite hle_set ((PiLp.continuous_apply 2 _ 2).measurable.comp hshift)
        measurable_const
    · exact (PiLp.continuous_apply 2 _ 3).measurable.comp hw_star_meas
    · exact (PiLp.continuous_apply 2 _ 4).measurable.comp hw_star_meas
    · exact (PiLp.continuous_apply 2 _ 5).measurable.comp hw_star_meas
  let u_star : ℝ → DelayControlVec := fun s ↦
    if s ∈ Ico (-tau) 0 then ψ_hist s else u_on_pos s
  have hu_star_hist : ∀ s ∈ Ico (-tau) 0, u_star s = ψ_hist s := fun s hs ↦ by
    dsimp only [u_star]; split_ifs; rfl
  have hu_star_on_Icc : ∀ s ∈ Icc 0 T, u_star s = u_on_pos s := fun s hs ↦ by
    dsimp only [u_star]
    split_ifs with h
    · exact False.elim (not_lt_of_ge hs.1 h.2)
    · rfl
  have hu_star_adm : ODE.IsAdmissibleControlOn U 0 T u_star := by
    refine ⟨hu_on_pos_meas.aemeasurable.congr
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (hu_star_on_Icc s hs).symm), fun s hs ↦ ?_⟩
    rw [hu_star_on_Icc s hs, mem_delayControlBox_iff]
    have hw_now := mem_delayControlBox_iff.mp (hw_star_adm.2 s hs)
    have hw_sh (i : Fin 3) :
        (if s + tau ≤ T then (w_star (s + tau)).ofLp ⟨i.val, by omega⟩ else 0) ∈
          Icc 0 (dMax ⟨i.val, by omega⟩) := by
      split_ifs with hle
      · exact mem_delayControlBox_iff.mp (hw_star_adm.2 (s + tau) ⟨by linarith [hs.1], hle⟩)
          ⟨i.val, by omega⟩
      · exact ⟨le_rfl, hdMax _⟩
    intro j
    fin_cases j
    · exact hw_sh 0
    · exact hw_sh 1
    · exact hw_sh 2
    · exact hw_now 3
    · exact hw_now 4
    · exact hw_now 5
  have heff_star_ae : effectiveDelayControl tau u_star =ᵐ[μ] w_star := by
    have hnot_min : ∀ᵐ t ∂μ, t ≠ min T tau := by
      rw [ae_iff]
      exact measure_mono_null (fun _ ht ↦ mem_singleton_iff.mpr (of_not_not ht))
        (nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (μ := volume) (s := Icc 0 T)
          _).trans_eq (measure_singleton (min T tau))))
    filter_upwards [hw_star_eff_ae, hnot_min, ae_restrict_mem measurableSet_Icc]
      with t hteff htne htI
    have hnow : u_star t = u_on_pos t := hu_star_on_Icc t htI
    rcases lt_or_gt_of_ne htne with hlt_min | hgt_min
    · have hmem_Ico : t - tau ∈ Ico (-tau) 0 :=
        ⟨by linarith [htI.1], by linarith [min_le_right T tau]⟩
      have hdel : u_star (t - tau) = ψ_hist (t - tau) := hu_star_hist _ hmem_Ico
      rcases hteff.2 hlt_min with ⟨e0, e1, e2⟩
      ext j
      fin_cases j <;> simp [effectiveDelayControl_def, hdel, hnow, u_on_pos, e0, e1, e2]
    · have hmin_eq : min T tau = tau := by
        by_contra hne
        have hmin_T : min T tau = T := by
          rcases min_choice T tau with h | h
          · exact h
          · exact False.elim (hne h)
        linarith [htI.2]
      rw [hmin_eq] at hgt_min
      have hmem_Icc : t - tau ∈ Icc 0 T := ⟨by linarith, by linarith [htI.2]⟩
      have hdel : u_star (t - tau) = u_on_pos (t - tau) := hu_star_on_Icc _ hmem_Icc
      have hpos_del : u_on_pos (t - tau) =
          (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![
            (w_star t).ofLp 0, (w_star t).ofLp 1, (w_star t).ofLp 2,
            (w_star (t - tau)).ofLp 3, (w_star (t - tau)).ofLp 4,
            (w_star (t - tau)).ofLp 5] := by
        dsimp only [u_on_pos]
        split_ifs with hle
        · rw [sub_add_cancel]
        · exfalso; linarith [htI.2]
      rw [effectiveDelayControl_def, hdel, hnow, hpos_del]
      dsimp only [u_on_pos]
      ext j; fin_cases j <;> simp
  obtain ⟨x_star, hx_star_traj, hx_star_nn, hx_star_norm0, -⟩ :=
    existsUnique_delayDosageTrajectory hK hT htau htauD hdMax hx₀ hφ_cont hφ0 hφ_nn hψ_hist
      hu_star_adm hu_star_hist
  have hx_star_cont : ContinuousOn x_star (Icc 0 T) :=
    uIcc_of_le hT ▸ hx_star_traj.2.2.1.continuousOn
  have hx_star_norm : ∀ t ∈ Icc 0 T, ‖x_star t‖ ≤ R_all := fun t ht ↦
    (hx_star_norm0 t ht).trans
      ((le_max_left (compartmentNormBound K T mDrug x₀) mDrug).trans (le_max_left _ 0))
  have heff_star_adm := isAdmissibleControlOn_effectiveDelayControl htau hψ_hist
    hu_star_adm hu_star_hist
  let wEffStar := effectiveDelayControl tau u_star
  let drugStar : ℝ → ℝ := fun s ↦
    ((wEffStar s).ofLp 0 + (wEffStar s).ofLp 1 + (wEffStar s).ofLp 2) +
      ((wEffStar s).ofLp 3 + (wEffStar s).ofLp 4 + (wEffStar s).ofLp 5)
  have hDrugStar_m : AEStronglyMeasurable drugStar μ := by
    have hm := heff_star_adm.aestronglyMeasurable
    exact ((((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm).add
      ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm)).add
      ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm)).add
      ((((PiLp.continuous_apply 2 _ 3).comp_aestronglyMeasurable hm).add
        ((PiLp.continuous_apply 2 _ 4).comp_aestronglyMeasurable hm)).add
        ((PiLp.continuous_apply 2 _ 5).comp_aestronglyMeasurable hm))
  have hDrugStar_b : ∀ s ∈ Icc 0 T, 0 ≤ drugStar s ∧ drugStar s ≤ mDrug := fun s hs ↦ by
    have hb := mem_delayControlBox_iff.mp (heff_star_adm.2 s hs)
    refine ⟨add_nonneg (add_nonneg (add_nonneg (hb 0).1 (hb 1).1) (hb 2).1)
      (add_nonneg (add_nonneg (hb 3).1 (hb 4).1) (hb 5).1), ?_⟩
    exact add_le_add (add_le_add (add_le_add (hb 0).2 (hb 1).2) (hb 2).2)
      (add_le_add (add_le_add (hb 3).2 (hb 4).2) (hb 5).2)
  let toxStar : ℝ → ℝ := fun s ↦
    concPlasma (x_star (s - tau - tauD)) + concPlasma (x_star (s - tauD))
  have hToxStar_cont : ContinuousOn toxStar (Icc 0 T) := by
    have hx0_eq : x_star 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hx_star_traj.2.2.2 0 (left_mem_Icc.mpr hT)
    have h1 : ContinuousOn (fun s ↦ concPlasma (x_star (s - tau - tauD))) (Icc 0 T) :=
      (continuousOn_shifted_concPlasma (add_nonneg htau htauD) le_rfl hφ_cont hφ0
        hx_star_cont hx0_eq hx_star_traj.1).congr fun s _ ↦ by dsimp; rw [sub_sub]
    have h2 : ContinuousOn (fun s ↦ concPlasma (x_star (s - tauD))) (Icc 0 T) :=
      continuousOn_shifted_concPlasma htauD (by linarith) hφ_cont hφ0
        hx_star_cont hx0_eq hx_star_traj.1
    exact h1.add h2
  have hpk_star_eq : EqOn (fun t ↦ projPkCLM (x_star t)) zPk_star (Icc 0 T) := by
    rcases (nonnegCoreCompartments_iff x₀).mp hx₀ with ⟨hc1₀, hc2₀, -⟩
    obtain ⟨zPk_can, -, -, -, hzPk_uniq⟩ :=
      existsUnique_pk_sol hK hT hmDrug hDrugStar_m hDrugStar_b
        (z₀ := projPkCLM x₀) (by simp [hc1₀]) (by simp [hc2₀])
    obtain ⟨M_ts, hM_ts⟩ := isCompact_Icc.exists_bound_of_continuousOn hToxStar_cont
    have hvel_int : IntegrableOn
        (fun s ↦ delayDosageRHS K (concPlasma (x_star (s - tau - tauD)))
          (concPlasma (x_star (s - tauD))) (x_star s) (u_star (s - tau)) (u_star s))
        (Icc 0 T) :=
      integrableOn_coreCompartmentRHS hK hDrugStar_m
        (hToxStar_cont.aestronglyMeasurable measurableSet_Icc)
        (fun s hs ↦ by rw [abs_of_nonneg (hDrugStar_b s hs).1]; exact (hDrugStar_b s hs).2)
        hM_ts hx_star_cont
    have h1 : EqOn (fun t ↦ projPkCLM (x_star t)) zPk_can (Icc 0 T) := by
      refine hzPk_uniq _ (projPkCLM.continuous.comp_continuousOn hx_star_cont) fun t ht ↦ ?_
      have hvi : IntervalIntegrable
          (fun s ↦ delayDosageRHS K (concPlasma (x_star (s - tau - tauD)))
            (concPlasma (x_star (s - tauD))) (x_star s) (u_star (s - tau)) (u_star s))
          volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
      rw [hx_star_traj.2.2.2 t ht, map_add, ← projPkCLM.intervalIntegral_comp_comm hvi]
      congr 1; refine intervalIntegral.integral_congr fun _ _ ↦ ?_
      rw [delayDosageRHS_eq_effectiveDelayControl, projPk_coreCompartmentRHS]
    have h2 : EqOn zPk_star zPk_can (Icc 0 T) := by
      have hzPk_star_c : ContinuousOn zPk_star (Icc 0 T) :=
        hpk_unif0.continuousOn (Eventually.of_forall (f := atTop) fun k ↦
          projPkCLM.continuous.comp_continuousOn (hx_cont_seq (ψ_sub (σ k)))).frequently
      refine hzPk_uniq _ hzPk_star_c fun t ht ↦ ?_
      rw [hzPk_star_sol t ht]
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp heff_star_ae] with s hs hsoc
      have hsT : s ∈ Icc 0 T := ⟨hsoc.1.le, hsoc.2.trans ht.2⟩
      rw [← hs hsT]; rfl
    exact fun t ht ↦ (h1 ht).trans (h2 ht).symm
  have hpk_unif : TendstoUniformlyOn (fun j t ↦ projPkCLM (x_seq (ψ_sub (σ j)) t))
      (fun t ↦ projPkCLM (x_star t)) atTop (Icc 0 T) :=
    hpk_unif0.congr_right hpk_star_eq.symm
  let toxSub : ℕ → ℝ → ℝ := fun j s ↦
    concPlasma (x_seq (ψ_sub (σ j)) (s - tau - tauD)) +
      concPlasma (x_seq (ψ_sub (σ j)) (s - tauD))
  have htox_unif : TendstoUniformlyOn toxSub toxStar atTop (Icc 0 T) := by
    have hshift_unif (Δ : ℝ) (hΔ0 : 0 ≤ Δ) (hΔ_le : Δ ≤ tau + tauD) :
        TendstoUniformlyOn (fun j s ↦ concPlasma (x_seq (ψ_sub (σ j)) (s - Δ)))
          (fun s ↦ concPlasma (x_star (s - Δ))) atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpk_unif ε hε] with j hj s hs
      by_cases hlt : s - Δ < 0
      · have hmem : s - Δ ∈ Icc (-(tau + tauD)) 0 := ⟨by linarith [hs.1], hlt.le⟩
        simp [(hx_traj_seq (ψ_sub (σ j))).1 _ hmem, hx_star_traj.1 _ hmem, hε]
      · have hmem : s - Δ ∈ Icc 0 T := ⟨not_lt.mp hlt, by linarith [hs.2]⟩
        have hp := hj (s - Δ) hmem
        rw [dist_eq_norm] at hp
        rw [Real.dist_eq]
        refine (?_ : |concPlasma (x_star (s - Δ)) - concPlasma (x_seq (ψ_sub (σ j)) (s - Δ))| ≤
            ‖projPkCLM (x_star (s - Δ)) - projPkCLM (x_seq (ψ_sub (σ j)) (s - Δ))‖).trans_lt hp
        simpa only [PiLp.sub_apply, projPkCLM_apply_zero] using
          abs_ofLp_le_norm
            (projPkCLM (x_star (s - Δ)) - projPkCLM (x_seq (ψ_sub (σ j)) (s - Δ))) 0
    have hu1 := hshift_unif (tau + tauD) (add_nonneg htau htauD) le_rfl
    have hu2 := hshift_unif tauD htauD (by linarith)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu1 (ε / 2) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp hu2 (ε / 2) (by positivity)] with j h1 h2 s hs
    have e1 : |concPlasma (x_star (s - tau - tauD)) -
        concPlasma (x_seq (ψ_sub (σ j)) (s - tau - tauD))| < ε / 2 := by
      simpa only [Real.dist_eq, sub_sub] using h1 s hs
    have e2 : |concPlasma (x_star (s - tauD)) -
        concPlasma (x_seq (ψ_sub (σ j)) (s - tauD))| < ε / 2 := by
      simpa only [Real.dist_eq] using h2 s hs
    rw [Real.dist_eq]
    dsimp only [toxSub, toxStar]
    have hrew : (concPlasma (x_star (s - tau - tauD)) + concPlasma (x_star (s - tauD))) -
        (concPlasma (x_seq (ψ_sub (σ j)) (s - tau - tauD)) +
          concPlasma (x_seq (ψ_sub (σ j)) (s - tauD))) =
        (concPlasma (x_star (s - tau - tauD)) -
          concPlasma (x_seq (ψ_sub (σ j)) (s - tau - tauD))) +
        (concPlasma (x_star (s - tauD)) -
          concPlasma (x_seq (ψ_sub (σ j)) (s - tauD))) := by ring
    rw [hrew]
    linarith [abs_add_le
      (concPlasma (x_star (s - tau - tauD)) -
        concPlasma (x_seq (ψ_sub (σ j)) (s - tau - tauD)))
      (concPlasma (x_star (s - tauD)) - concPlasma (x_seq (ψ_sub (σ j)) (s - tauD)))]
  have hToxSub_cont (j : ℕ) : ContinuousOn (toxSub j) (Icc 0 T) := by
    have hy0 : x_seq (ψ_sub (σ j)) 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        (hx_traj_seq (ψ_sub (σ j))).2.2.2 0 (left_mem_Icc.mpr hT)
    have h1 : ContinuousOn (fun s ↦ concPlasma (x_seq (ψ_sub (σ j)) (s - tau - tauD)))
        (Icc 0 T) :=
      (continuousOn_shifted_concPlasma (add_nonneg htau htauD) le_rfl hφ_cont hφ0
        (hx_cont_seq (ψ_sub (σ j))) hy0 (hx_traj_seq (ψ_sub (σ j))).1).congr
        fun s _ ↦ by dsimp; rw [sub_sub]
    have h2 : ContinuousOn (fun s ↦ concPlasma (x_seq (ψ_sub (σ j)) (s - tauD))) (Icc 0 T) :=
      continuousOn_shifted_concPlasma htauD (by linarith) hφ_cont hφ0
        (hx_cont_seq (ψ_sub (σ j))) hy0 (hx_traj_seq (ψ_sub (σ j))).1
    exact h1.add h2
  have hx_unif : TendstoUniformlyOn (fun j ↦ x_seq (ψ_sub (σ j))) x_star atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_downstream_of_pk hK hT hR_all
      (drugSeq := fun j s ↦
        ((w_seq (ψ_sub (σ j)) s).ofLp 0 + (w_seq (ψ_sub (σ j)) s).ofLp 1 +
          (w_seq (ψ_sub (σ j)) s).ofLp 2) +
        ((w_seq (ψ_sub (σ j)) s).ofLp 3 + (w_seq (ψ_sub (σ j)) s).ofLp 4 +
          (w_seq (ψ_sub (σ j)) s).ofLp 5))
      (drugStar := drugStar) (toxSeq := toxSub) (toxStar := toxStar)
      (fun j ↦ by
        have hm := (hw_seq (ψ_sub (σ j))).aestronglyMeasurable
        exact ((((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm).add
          ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm)).add
          ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm)).add
          ((((PiLp.continuous_apply 2 _ 3).comp_aestronglyMeasurable hm).add
            ((PiLp.continuous_apply 2 _ 4).comp_aestronglyMeasurable hm)).add
            ((PiLp.continuous_apply 2 _ 5).comp_aestronglyMeasurable hm)))
      hDrugStar_m
      (fun j s hs ↦ by
        have hb := mem_delayControlBox_iff.mp ((hw_seq (ψ_sub (σ j))).2 s hs)
        rw [abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (hb 0).1 (hb 1).1) (hb 2).1)
          (add_nonneg (add_nonneg (hb 3).1 (hb 4).1) (hb 5).1))]
        exact (add_le_add (add_le_add (add_le_add (hb 0).2 (hb 1).2) (hb 2).2)
          (add_le_add (add_le_add (hb 3).2 (hb 4).2) (hb 5).2)).trans
          ((le_max_right (compartmentNormBound K T mDrug x₀) mDrug).trans (le_max_left _ 0)))
      (fun s hs ↦ by
        rw [abs_of_nonneg (hDrugStar_b s hs).1]
        exact (hDrugStar_b s hs).2.trans
          ((le_max_right (compartmentNormBound K T mDrug x₀) mDrug).trans (le_max_left _ 0)))
      hToxSub_cont hToxStar_cont
      (fun j ↦ hx_cont_seq (ψ_sub (σ j))) hx_star_cont
      (fun j t ht ↦ (hx_traj_seq (ψ_sub (σ j))).2.2.2 t ht)
      hx_star_traj.2.2.2
      (fun j ↦ hx_nn_seq (ψ_sub (σ j))) hx_star_nn
      (fun j ↦ hx_norm_seq (ψ_sub (σ j))) hx_star_norm hpk_unif htox_unif
  have hIB_lim : Tendsto
      (fun j ↦ ∫ t in (0 : ℝ)..T,
        (infected (x_seq (ψ_sub (σ j)) t) + bacteria (x_seq (ψ_sub (σ j)) t))) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, (infected (x_star t) + bacteria (x_star t)))) := by
    simp_rw [intervalIntegral.integral_of_le hT]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * R_all)
      (fun j ↦ by
        have hc := hx_cont_seq (ψ_sub (σ j))
        have hI : ContinuousOn (fun t ↦ infected (x_seq (ψ_sub (σ j)) t)) (Icc 0 T) := by
          simp_rw [infected_def]; exact (PiLp.continuous_apply 2 _ 3).comp_continuousOn hc
        have hB : ContinuousOn (fun t ↦ bacteria (x_seq (ψ_sub (σ j)) t)) (Icc 0 T) := by
          simp_rw [bacteria_def]; exact (PiLp.continuous_apply 2 _ 4).comp_continuousOn hc
        exact ((hI.add hB).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun j ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htI := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, infected_def, bacteria_def]
      have h1 := (abs_ofLp_le_norm (x_seq (ψ_sub (σ j)) t) 3).trans
        (hx_norm_seq (ψ_sub (σ j)) t htI)
      have h2 := (abs_ofLp_le_norm (x_seq (ψ_sub (σ j)) t) 4).trans
        (hx_norm_seq (ψ_sub (σ j)) t htI)
      linarith [abs_add_le ((x_seq (ψ_sub (σ j)) t).ofLp 3) ((x_seq (ψ_sub (σ j)) t).ofLp 4)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htI := Ioc_subset_Icc_self ht
      have hlim_t := hx_unif.tendsto_at htI
      simp_rw [infected_def, bacteria_def]
      exact (((PiLp.continuous_apply 2 _ 3).tendsto _).comp hlim_t).add
        (((PiLp.continuous_apply 2 _ 4).tendsto _).comp hlim_t)
  have htot_sub : Tendsto
      (fun j ↦ delayDosageCost P Q R T tau (x_seq (ψ_sub (σ j))) (u_seq (ψ_sub (σ j))))
      atTop (𝓝 I_opt) := hcost_lim.comp (hψ_sub.comp hσ).tendsto_atTop
  have hΨ_lim : Tendsto
      (fun j ↦ ∫ t in (0 : ℝ)..T,
        delayControlPenalty P Q R ((hm_seq (ψ_sub (σ j))).toLp (w_seq (ψ_sub (σ j))) t))
      atTop (𝓝 (I_opt - ∫ t in (0 : ℝ)..T, (infected (x_star t) + bacteria (x_star t)))) := by
    refine (htot_sub.sub hIB_lim).congr fun j ↦ ?_
    rw [delayDosageCost_def]
    simp_rw [delayDosageLagrangian_eq_add_penalty]
    rw [intervalIntegral.integral_add (hIB_int (hx_cont_seq (ψ_sub (σ j))))
      (hΨ_int (hw_seq (ψ_sub (σ j)))), add_sub_cancel_left]
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (hm_seq (ψ_sub (σ j))).coeFn_toLp] with t ht htoc
    rw [ht (Ioc_subset_Icc_self htoc)]
  have hv_mem_sub (j : ℕ) : ∀ᵐ t ∂μ,
      (hm_seq (ψ_sub (σ j))).toLp (w_seq (ψ_sub (σ j))) t ∈ U := by
    filter_upwards [(hm_seq (ψ_sub (σ j))).coeFn_toLp, ae_restrict_mem measurableSet_Icc]
      with t heq ht
    rw [heq]; exact (hw_seq (ψ_sub (σ j))).2 t ht
  have hΨ_le := ODE.integral_le_of_tendsto_toWeakSpace_Lp_of_tendsto hT
    (isClosed_delayControlBox dMax) (isBounded_delayControlBox dMax)
    (continuous_delayControlPenalty P Q R).continuousOn
    (convexOn_delayControlPenalty hP hQ hR (convex_delayControlBox dMax))
    hv_mem_sub (hweak_ψ.comp hσ.tendsto_atTop) hΨ_lim
  have hΨ_star_eq : (∫ t in (0 : ℝ)..T, delayControlPenalty P Q R (wEffStar t)) =
      ∫ t in (0 : ℝ)..T, delayControlPenalty P Q R ((hv_raw_mem.toLp v_raw) t) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (heff_star_ae.trans hw_star_ae)] with t ht htoc
    dsimp only [wEffStar]
    rw [ht (Ioc_subset_Icc_self htoc)]
  have hstar_mem : (x_star, u_star) ∈ Ω := ⟨hu_star_adm, hx_star_traj⟩
  have hstar_le_I : delayDosageCost P Q R T tau x_star u_star ≤ I_opt := by
    rw [delayDosageCost_def]
    simp_rw [delayDosageLagrangian_eq_add_penalty]
    rw [intervalIntegral.integral_add (hIB_int hx_star_cont) (hΨ_int heff_star_adm), hΨ_star_eq]
    linarith
  have hI_le_star : I_opt ≤ delayDosageCost P Q R T tau x_star u_star :=
    csInf_le hV_bdd ⟨(x_star, u_star), hstar_mem, rfl⟩
  exact ⟨x_star, u_star, hstar_mem, hx_star_nn,
    fun pair hp ↦ hstar_le_I.trans (csInf_le hV_bdd ⟨pair, hp, rfl⟩),
    le_antisymm hstar_le_I hI_le_star⟩

/-- Concrete instantiation of `exists_optimal_delayDosage_control` on the Section 5.2 clinical
simulation parameters (`T = 60`, `tau = 30`, `tauD = 30`, `P = Q = R = 3/2`,
`dMax = ![600, 3000, 300, 600, 3000, 300]`). -/
theorem exists_optimal_clinical_delayDosage :
    ∃ (x_star : ℝ → CompartmentVec) (u_star : ℝ → DelayControlVec),
      (x_star, u_star) ∈ delayAdmissibleSolutions clinicalLepraKinetics 60 30 30
        ![600, 3000, 300, 600, 3000, 300] clinicalInitialVec (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (∀ pair ∈ delayAdmissibleSolutions clinicalLepraKinetics 60 30 30
          ![600, 3000, 300, 600, 3000, 300] clinicalInitialVec (fun _ ↦ 0) (fun _ ↦ 0),
        delayDosageCost (3 / 2) (3 / 2) (3 / 2) 60 30 x_star u_star ≤
          delayDosageCost (3 / 2) (3 / 2) (3 / 2) 60 30 pair.1 pair.2) := by
  have hdMax : ∀ j : Fin 6, (0 : ℝ) ≤ (![600, 3000, 300, 600, 3000, 300] : Fin 6 → ℝ) j :=
    fun j ↦ by fin_cases j <;> norm_num
  obtain ⟨-, x_star, u_star, hmem, -, hopt, -⟩ :=
    exists_optimal_delayDosage_control (P := 3 / 2) (Q := 3 / 2) (R := 3 / 2)
      (T := 60) (tau := 30) (tauD := 30) nonnegKinetics_clinicalLepraKinetics
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hdMax nonnegCoreCompartments_clinicalInitialVec continuousOn_const
      concPlasma_clinicalInitialVec.symm (fun _ _ ↦ le_rfl)
      ⟨aemeasurable_const, fun _ _ ↦ zero_mem_delayControlBox hdMax⟩
  exact ⟨x_star, u_star, hmem, hopt⟩

end Papers.arxiv_2405_07183
