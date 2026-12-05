module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Continuation
public import Papers.arxiv_2406_06630.RightHandSide

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Variation of Constants, Global Well-Posedness, and the Walther Solution Manifold

Under standard Lean axioms, this module proves variation of constants formulas, positivity
preservation, finite-horizon Grönwall a priori bounds, global existence, uniqueness, $C^1$
regularity, and exponential boundedness for the stem-cell delay differential equation, Hill-type
biological corollaries, and non-emptiness of the Walther $C^1$ solution manifold
(`arXiv:2406.06630`, Remark 3.13, Theorem 3.14, Sections 2 & 4).
-/

public section
noncomputable section
open Filter Function MeasureTheory Metric Set

namespace Papers.arxiv_2406_06630

local notation "hMat" => maturationHorizon
local notation "tauH1" => maturationDelayH1
local notation "H1Vec" => ODE.IntervalH1Vec (Fin 2)
local notation "vecRep" => ODE.intervalH1VecRepL
local notation "histSeg" => ODE.historyH1VecSegment
local notation "bioHb" => isGlobalBasicAssumptions_bio.isBasicAssumptions
local notation "bioHneg" =>
  neg_lt_zero.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon

/-! ### 1. Variation of Constants Formula and Nonnegativity Preservation -/

section VariationOfConstants
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
local notation "BasicAssump" => IsBasicAssumptions I J x₁ x₂ b ε K q β d g

private lemma delayPt_mem_Icc (hb : BasicAssump) (u : ODE.IntervalH1 (-hMat b K) 0) :
    -tauH1 hb u ∈ Icc (-hMat b K) 0 :=
  ⟨neg_le_neg (maturationDelayH1_mem_Icc hb u).2,
    neg_nonpos.mpr (maturationDelayH1_mem_Icc hb u).1⟩
private lemma delaySub_mem_Icc (hb : BasicAssump) {T s : ℝ} (hs : s ∈ Icc 0 T)
    (u : ODE.IntervalH1 (-hMat b K) 0) : s - tauH1 hb u ∈ Icc (-hMat b K) T :=
  ⟨by linarith [(maturationDelayH1_mem_Icc hb u).2, hs.1],
    by linarith [(maturationDelayH1_mem_Icc hb u).1, hs.2]⟩

/-- Continuous representative of a weak $H^1$-solution agrees with the initial history. -/
theorem IsStemCellSolutionOn.rep_eq_initial {h_basic : BasicAssump} {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (s : Icc (-hMat b K) 0) :
    let hneg := neg_lt_zero.mpr h_basic.pos_horizon
    vecRep (hneg.trans_le hT) x ⟨s.1, s.2.1, s.2.2.trans hT⟩ = vecRep hneg Φ s := by
  intro hneg; have h0 := ODE.intervalH1VecRepL_historyH1VecSegment hneg x (left_mem_Icc.mpr hT) s
  rw [hx.initial] at h0; simpa only [add_zero] using h0.symm
private lemma rep_eq_initial_of_nonpos {hb : BasicAssump} {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T} (hx : IsStemCellSolutionOn hb μ hT Φ x)
    (p : Icc (-hMat b K) T) (hp : p.1 ≤ 0) :
    vecRep ((neg_lt_zero.mpr hb.pos_horizon).trans_le hT) x p =
      vecRep (neg_lt_zero.mpr hb.pos_horizon) Φ ⟨p.1, p.2.1, hp⟩ :=
  hx.rep_eq_initial ⟨p.1, p.2.1, hp⟩

/-- Classical derivative within `[0, T]` for a weak $H^1$-solution in `matureCellDomain`. -/
theorem IsStemCellSolutionOn.hasDerivWithinAt {h_basic : BasicAssump} {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let hneg := neg_lt_zero.mpr h_basic.pos_horizon
    HasDerivWithinAt (fun r ↦ vecRep (hneg.trans_le hT) x
        (projIcc (-hMat b K) T (hneg.trans_le hT).le r))
      (stemCellRHS h_basic μ (histSeg x ht)) (Icc 0 T) t := by
  intro hneg; let G_t : ℝ → H1Vec (-hMat b K) 0 → Fin 2 → ℝ :=
    fun s _ ↦ stemCellRHS h_basic μ (histSeg x (projIcc 0 T hT s).2)
  have hG_c : ContinuousOn (Function.uncurry G_t) (Icc 0 T ×ˢ univ) :=
    ((continuousOn_stemCellRHS h_basic μ).comp_continuous
      ((ODE.continuous_historyH1VecSegment x).comp (continuous_projIcc.comp continuous_fst))
      fun p ↦ hxI _ (projIcc 0 T hT p.1).2).continuousOn
  have hx_t : ODE.IsH1FDESolutionOn hT G_t Φ x :=
    (isStemCellSolutionOn_iff.mp hx).congr_field fun s hs ↦ by simp [G_t, projIcc_of_mem hT hs]
  simpa only [G_t, projIcc_of_mem hT ht] using hx_t.hasDerivWithinAt hneg hG_c ht

private lemma vecRep_seg_zero {b K T : ℝ} (hneg : -hMat b K < 0) (hT : 0 ≤ T)
    (x : H1Vec (-hMat b K) T) {r : ℝ} (hr : r ∈ Icc 0 T) :
    vecRep hneg (histSeg x hr) ⟨0, right_mem_Icc.mpr hneg.le⟩ =
      vecRep (hneg.trans_le hT) x ⟨r, hneg.le.trans hr.1, hr.2⟩ :=
  (ODE.intervalH1VecRepL_historyH1VecSegment hneg x hr ⟨0, right_mem_Icc.mpr hneg.le⟩).trans
    (congrArg (vecRep (hneg.trans_le hT) x) (Subtype.ext (zero_add r)))
private lemma vecRep_mem_I_of_mature {hb : BasicAssump} {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T} (hx : IsStemCellSolutionOn hb μ hT Φ x)
    (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr hb.pos_horizon))
    (p : Icc (-hMat b K) T) :
    vecRep ((neg_lt_zero.mpr hb.pos_horizon).trans_le hT) x p 1 ∈ I := by
  let hneg := neg_lt_zero.mpr hb.pos_horizon; rcases le_or_gt p.1 0 with hp0 | hp_pos
  · rw [congrFun (rep_eq_initial_of_nonpos hx p hp0) 1]
    exact mem_matureCellDomain_iff.mp (hx.initial ▸ hxI 0 (left_mem_Icc.mpr hT)) _
  · exact (congrFun (vecRep_seg_zero hneg hT x ⟨hp_pos.le, p.2.2⟩) 1 :
      _ = vecRep _ x p 1) ▸ mem_matureCellDomain_iff.mp
        (hxI p.1 ⟨hp_pos.le, p.2.2⟩) ⟨0, right_mem_Icc.mpr hneg.le⟩
private lemma eq_zero_slope_const {F : ℝ → ℝ} (hF_c : Continuous F) {t : ℝ} (ht : 0 ≤ t)
    (hF_d : ∀ r ∈ Ioo 0 t, HasDerivAt F 0 r) : F t = F 0 := by
  rcases ht.eq_or_lt with rfl | ht_pos; · rfl
  obtain ⟨_, -, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) ht_pos hF_c.continuousOn hF_d
  linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')]

/-- **Variation of constants formula for the stem-cell compartment** on `[0, T]`. -/
theorem stemCellSolution_variationOfConstants_w (h_basic : BasicAssump) (μ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) (t : Icc 0 T) :
    let hneg := neg_lt_zero.mpr h_basic.pos_horizon
    vecRep (hneg.trans_le hT) x ⟨t.1, (neg_nonpos.mpr h_basic.pos_horizon.le).trans t.2.1, t.2.2⟩
        0 = vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 0 *
          Real.exp (∫ s in (0 : ℝ)..t.1, q (vecRep (hneg.trans_le hT) x
            (projIcc (-hMat b K) T (hneg.trans_le hT).le s) 1)) := by
  intro hneg; let hT' := hneg.trans_le hT; let rep := vecRep hT' x
  let W : ℝ → ℝ := fun r ↦ rep (projIcc (-hMat b K) T hT'.le r) 0
  let V : ℝ → ℝ := fun r ↦ rep (projIcc (-hMat b K) T hT'.le r) 1
  have hqV_c : Continuous (fun s ↦ q (V s)) :=
    h_basic.locallyLipschitzOn_q.continuousOn.comp_continuous ((continuous_apply 1).comp
      (rep.continuous.comp continuous_projIcc)) fun _ ↦ vecRep_mem_I_of_mature hx hxI _
  let Q : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, q (V s)
  have hQ_d : ∀ r : ℝ, HasDerivAt Q (q (V r)) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hqV_c.intervalIntegrable 0 r)
      hqV_c.aestronglyMeasurable.stronglyMeasurableAtFilter hqV_c.continuousAt
  let F : ℝ → ℝ := fun r ↦ W r * Real.exp (-Q r)
  have hF_c : Continuous F := ((continuous_apply 0).comp
    (rep.continuous.comp continuous_projIcc)).mul (Real.continuous_exp.comp
      (continuous_neg.comp (continuous_iff_continuousAt.mpr fun r ↦ (hQ_d r).continuousAt)))
  have hF_eq : F t.1 = F 0 := eq_zero_slope_const hF_c t.2.1 fun r hr ↦ by
    have hr_cc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans t.2.2⟩
    have hW_d : HasDerivAt W (q (V r) * W r) r := by
      have hd := (hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt hxI hr_cc) 0).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le t.2.2))
      have hseg := vecRep_seg_zero hneg hT x hr_cc
      have hp := projIcc_of_mem hT'.le ⟨hneg.le.trans hr_cc.1, hr_cc.2⟩
      rwa [stemCellRHS_zero, stemCellRHS₁_apply, congrFun hseg 1, congrFun hseg 0,
        ← congrArg (rep · 1) hp, ← congrArg (rep · 0) hp] at hd
    refine (hW_d.mul (hQ_d r).neg.exp).congr_deriv ?_; ring
  have hW0 : W 0 = vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 0 := by
    simpa only [W, projIcc_of_mem hT'.le ⟨hneg.le, hT⟩] using
      congrFun (hx.rep_eq_initial ⟨0, right_mem_Icc.mpr hneg.le⟩) 0
  have hWt : W t.1 = rep ⟨t.1, hneg.le.trans t.2.1, t.2.2⟩ 0 := by
    simp only [W, projIcc_of_mem hT'.le ⟨hneg.le.trans t.2.1, t.2.2⟩]
  simp only [F, Q, hW0, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hF_eq
  have hmul := congrArg (· * Real.exp (Q t.1)) hF_eq
  rwa [mul_assoc (W t.1), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, hWt] at hmul

private def vocInflow (hb : BasicAssump) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : H1Vec (-hMat b K) T) (s : ℝ) : ℝ :=
  let hneg := neg_lt_zero.mpr hb.pos_horizon; let u_s := histSeg x (projIcc 0 T hT s).2
  Real.exp (μ * s) * (β (evalMaturationDelay hb (u_s 1)) * maturationFactor hb (u_s 1) *
    vecRep hneg u_s ⟨-tauH1 hb (u_s 1), delayPt_mem_Icc hb (u_s 1)⟩ 0)
private lemma continuous_vocInflow (hb : BasicAssump) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x : H1Vec (-hMat b K) T} (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr hb.pos_horizon)) :
    Continuous (vocInflow hb μ hT x) := by
  let hneg := neg_lt_zero.mpr hb.pos_horizon
  let s0 : Icc (-hMat b K) 0 := ⟨0, right_mem_Icc.mpr hneg.le⟩
  let uP : ℝ → H1Vec (-hMat b K) 0 := fun s ↦ histSeg x (projIcc 0 T hT s).2
  have huP_c : Continuous uP := (ODE.continuous_historyH1VecSegment x).comp continuous_projIcc
  have hP_c : Continuous (fun s ↦ stemCellRHS hb μ (uP s) 1 + μ * vecRep hneg (uP s) s0 1) :=
    ((continuous_apply 1).comp ((continuousOn_stemCellRHS hb μ).comp_continuous huP_c
      fun _ ↦ hxI _ _)).add (continuous_const.mul ((continuous_apply 1).comp
      ((continuous_eval_const s0).comp ((vecRep hneg).continuous.comp huP_c))))
  exact (by ext s; dsimp only [vocInflow, uP]; rw [stemCellRHS_one, stemCellRHS₂_apply]; ring :
      vocInflow hb μ hT x = fun s ↦ Real.exp (μ * s) *
        (stemCellRHS hb μ (uP s) 1 + μ * vecRep hneg (uP s) s0 1)) ▸
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hP_c

/-- **Variation of constants formula for the mature-cell compartment** on `[0, T]`. -/
theorem stemCellSolution_variationOfConstants_v (h_basic : BasicAssump) (μ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) (t : Icc 0 T) :
    let hneg := neg_lt_zero.mpr h_basic.pos_horizon
    vecRep (hneg.trans_le hT) x ⟨t.1, (neg_nonpos.mpr h_basic.pos_horizon.le).trans t.2.1, t.2.2⟩
        1 = Real.exp (-μ * t.1) * (vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1 +
          ∫ s in (0 : ℝ)..t.1, Real.exp (μ * s) *
            (let hs := projIcc 0 T hT s; let u_s := histSeg x hs.2
             β (evalMaturationDelay h_basic (u_s 1)) * maturationFactor h_basic (u_s 1) *
               vecRep hneg u_s ⟨-tauH1 h_basic (u_s 1),
                 neg_le_neg (maturationDelayH1_mem_Icc h_basic (u_s 1)).2,
                 neg_nonpos.mpr (maturationDelayH1_mem_Icc h_basic (u_s 1)).1⟩ 0)) := by
  intro hneg; let hT' := hneg.trans_le hT; let rep := vecRep hT' x
  let V : ℝ → ℝ := fun r ↦ rep (projIcc (-hMat b K) T hT'.le r) 1
  let s0 : Icc (-hMat b K) 0 := ⟨0, right_mem_Icc.mpr hneg.le⟩
  have hH_c := continuous_vocInflow h_basic μ hT hxI
  let J : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, vocInflow h_basic μ hT x s
  have hJ_d : ∀ r : ℝ, HasDerivAt J (vocInflow h_basic μ hT x r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hH_c.intervalIntegrable 0 r)
      hH_c.aestronglyMeasurable.stronglyMeasurableAtFilter hH_c.continuousAt
  let G : ℝ → ℝ := fun r ↦ Real.exp (μ * r) * V r - J r
  have hG_c : Continuous G := ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul ((continuous_apply 1).comp
      (rep.continuous.comp continuous_projIcc))).sub
    (continuous_iff_continuousAt.mpr fun r ↦ (hJ_d r).continuousAt)
  have hG_eq : G t.1 = G 0 := eq_zero_slope_const hG_c t.2.1 fun r hr ↦ by
    have hr_cc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans t.2.2⟩
    have hV_d := (hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt hxI hr_cc) 1).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le t.2.2))
    have hE_d : HasDerivAt (fun s ↦ Real.exp (μ * s)) (Real.exp (μ * r) * μ) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul μ).exp
    have hVr : vecRep hneg (histSeg x hr_cc) s0 1 = V r := by
      simpa only [V, projIcc_of_mem hT'.le ⟨hneg.le.trans hr_cc.1, hr_cc.2⟩] using
        congrFun (vecRep_seg_zero hneg hT x hr_cc) 1
    have hHr : vocInflow h_basic μ hT x r =
        Real.exp (μ * r) * (stemCellRHS h_basic μ (histSeg x hr_cc) 1 + μ * V r) := by
      dsimp only [vocInflow]; simp only [projIcc_of_mem hT hr_cc, stemCellRHS_one,
        stemCellRHS₂_apply, ← hVr]; ring
    refine ((hE_d.mul hV_d).sub (hJ_d r)).congr_deriv ?_; rw [hHr]; ring
  have hV0 : V 0 = vecRep hneg Φ s0 1 := by
    simpa only [V, projIcc_of_mem hT'.le ⟨hneg.le, hT⟩] using congrFun (hx.rep_eq_initial s0) 1
  have hVt : V t.1 = rep ⟨t.1, hneg.le.trans t.2.1, t.2.2⟩ 1 := by
    simp only [V, projIcc_of_mem hT'.le ⟨hneg.le.trans t.2.1, t.2.2⟩]
  simp only [G, J, hV0, hVt, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
    sub_zero] at hG_eq
  have hmul := congrArg (Real.exp (-μ * t.1) * ·) (sub_eq_iff_eq_add.mp hG_eq)
  rwa [← mul_assoc (Real.exp (-μ * t.1)), ← Real.exp_add, show -μ * t.1 + μ * t.1 = 0 by ring,
    Real.exp_zero, one_mul] at hmul

private lemma eval_delay_eq_rep (hb : BasicAssump) {T : ℝ} (hT : 0 ≤ T)
    (x : H1Vec (-hMat b K) T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    let hneg := neg_lt_zero.mpr hb.pos_horizon; let u_s := histSeg x hs
    let pτ : Icc (-hMat b K) T := ⟨s - tauH1 hb (u_s 1), delaySub_mem_Icc hb hs (u_s 1)⟩
    vecRep hneg u_s ⟨-tauH1 hb (u_s 1), delayPt_mem_Icc hb (u_s 1)⟩ 0 =
        vecRep (hneg.trans_le hT) x pτ 0 ∧
      evalMaturationDelay hb (u_s 1) = vecRep (hneg.trans_le hT) x pτ 1 := by
  intro hneg u_s pτ
  have hseg := ODE.intervalH1VecRepL_historyH1VecSegment hneg x hs
    ⟨-tauH1 hb (u_s 1), delayPt_mem_Icc hb (u_s 1)⟩
  have hpt : (⟨-tauH1 hb (u_s 1) + s, by simpa only [neg_add_eq_sub] using pτ.2⟩ :
      Icc (-hMat b K) T) = pτ := Subtype.ext (by ring)
  rw [hpt] at hseg
  exact ⟨congrFun hseg 0, (evalMaturationDelay_apply hb (u_s 1)).trans
    ((ODE.intervalH1VecRepL_apply hneg u_s _ 1).symm.trans (congrFun hseg 1))⟩

/-- **Trajectory-level equivalence with the transport-reduced system `\label{fullPDE}`**: when
$\beta(z) = \gamma(z) / g(x_1, z)$ and $x = (w, v)$ is a weak $H^1$-solution in
`matureCellDomain I` on $[0, T]$, its continuous representative $(w, v)$ satisfies the system
`\label{fullPDE}` (lines 112–114) pointwise on $[0, T]$. -/
theorem IsStemCellSolutionOn.hasDerivWithinAt_fullPDE {h_basic : BasicAssump}
    {γ : ℝ → ℝ} (hβ : β = regulatedInflowRate γ g x₁) (μ : ℝ) {T : ℝ} {hT : 0 ≤ T}
    {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let hneg := neg_lt_zero.mpr h_basic.pos_horizon
    let hT' := hneg.trans_le hT
    let w : ℝ → ℝ := fun r ↦ vecRep hT' x (projIcc (-hMat b K) T hT'.le r) 0
    let v : ℝ → ℝ := fun r ↦ vecRep hT' x (projIcc (-hMat b K) T hT'.le r) 1
    let v_t := histSeg x ht 1
    let hψI := Set.range_subset_iff.mp (mem_matureCellDomain_iff_range_subset.mp (hxI t ht))
    let τ := maturationDelay h_basic (TauCeti.W1p.intervalRepresentativeL hneg v_t) hψI
    HasDerivWithinAt w (q (v t) * w t) (Icc 0 T) t ∧
      HasDerivWithinAt v
        ((γ (v (t - τ)) * g (x₂, v t) * w (t - τ) / g (x₁, v (t - τ))) *
          Real.exp (∫ s in (0 : ℝ)..τ,
            (d (charFlow h_basic (TauCeti.W1p.intervalRepresentativeL hneg v_t) hψI s,
                TauCeti.W1p.intervalRepresentativeL hneg v_t
                  (backTime h_basic.pos_horizon.le s)) -
              partialDerivFst g
                (charFlow h_basic (TauCeti.W1p.intervalRepresentativeL hneg v_t) hψI s,
                  TauCeti.W1p.intervalRepresentativeL hneg v_t
                    (backTime h_basic.pos_horizon.le s)))) - μ * v t)
        (Icc 0 T) t := by
  intro hneg hT' w v v_t hψI τ
  have hd := hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt hxI ht)
  have hseg0 := vecRep_seg_zero hneg hT x ht
  have hp_t := projIcc_of_mem hT'.le ⟨hneg.le.trans ht.1, ht.2⟩
  have hw_t : w t = vecRep hneg (histSeg x ht) ⟨0, right_mem_Icc.mpr hneg.le⟩ 0 := by
    dsimp only [w]; rw [hp_t]; exact (congrFun hseg0 0).symm
  have hv_t : v t = vecRep hneg (histSeg x ht) ⟨0, right_mem_Icc.mpr hneg.le⟩ 1 := by
    dsimp only [v]; rw [hp_t]; exact (congrFun hseg0 1).symm
  have hd0 := hd 0
  rw [stemCellRHS_zero, stemCellRHS₁_apply, ← hw_t, ← hv_t] at hd0
  have hd1 := hd 1
  rw [stemCellRHS_one, stemCellRHS₂_eq_fullPDE h_basic hβ μ (hxI t ht)] at hd1
  have hrange := mem_matureCellDomain_iff_range_subset.mp (hxI t ht)
  have hτ_eq : maturationDelayH1 h_basic v_t = τ := maturationDelayH1_eq h_basic hrange
  have hp_del : t - τ ∈ Icc (-hMat b K) T := by
    rw [← hτ_eq]; exact delaySub_mem_Icc h_basic ht v_t
  have hev := eval_delay_eq_rep h_basic hT x ht
  have hdel_eq : (⟨t - τ, hp_del⟩ : Icc (-hMat b K) T) =
      ⟨t - tauH1 h_basic v_t, delaySub_mem_Icc h_basic ht v_t⟩ :=
    Subtype.ext (congrArg (t - ·) hτ_eq.symm)
  have hsτ_eq : (⟨-τ, ⟨neg_le_neg (maturationDelay_mem_Icc h_basic _ hψI).2,
      neg_nonpos.mpr (maturationDelay_mem_Icc h_basic _ hψI).1⟩⟩ : Icc (-hMat b K) 0) =
      ⟨-tauH1 h_basic v_t, delayPt_mem_Icc h_basic v_t⟩ :=
    Subtype.ext (congrArg Neg.neg hτ_eq.symm)
  have hw_del : w (t - τ) =
      TauCeti.W1p.intervalRepresentativeL hneg (histSeg x ht 0)
        ⟨-τ, ⟨neg_le_neg (maturationDelay_mem_Icc h_basic _ hψI).2,
          neg_nonpos.mpr (maturationDelay_mem_Icc h_basic _ hψI).1⟩⟩ := by
    dsimp only [w]; rw [projIcc_of_mem hT'.le hp_del, hdel_eq, hsτ_eq]
    have h1 := hev.1
    dsimp only at h1
    rw [ODE.intervalH1VecRepL_apply] at h1
    exact h1.symm
  have hv_del : v (t - τ) =
      TauCeti.W1p.intervalRepresentativeL hneg v_t
        ⟨-τ, ⟨neg_le_neg (maturationDelay_mem_Icc h_basic _ hψI).2,
          neg_nonpos.mpr (maturationDelay_mem_Icc h_basic _ hψI).1⟩⟩ := by
    dsimp only [v]; rw [projIcc_of_mem hT'.le hp_del, hdel_eq, hsτ_eq]
    have h2 := (evalMaturationDelay_apply h_basic v_t).symm.trans hev.2
    dsimp only at h2
    exact h2.symm
  have hv_s0 : v t = TauCeti.W1p.intervalRepresentativeL hneg v_t
      ⟨0, right_mem_Icc.mpr hneg.le⟩ := by
    rw [hv_t, ODE.intervalH1VecRepL_apply]
  refine ⟨hd0, ?_⟩
  simpa only [hw_del, hv_del, hv_s0] using hd1

/-- **Positivity preservation** on `[-h, T]` under nonnegative initial history and inflow. -/
theorem stemCellSolution_nonneg (h_basic : BasicAssump) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    (hΦ : ∀ s : Icc (-hMat b K) 0, 0 ≤ vecRep (neg_lt_zero.mpr h_basic.pos_horizon) Φ s 0 ∧
      0 ≤ vecRep (neg_lt_zero.mpr h_basic.pos_horizon) Φ s 1)
    (hβ : ∀ z ∈ I, 0 ≤ z → 0 ≤ β z) (s : Icc (-hMat b K) T) :
    let hneg := neg_lt_zero.mpr h_basic.pos_horizon
    0 ≤ vecRep (hneg.trans_le hT) x s 0 ∧ 0 ≤ vecRep (hneg.trans_le hT) x s 1 := by
  intro hneg; let hT' := hneg.trans_le hT
  have hw_nn : ∀ p : Icc (-hMat b K) T, 0 ≤ vecRep hT' x p 0 := fun p ↦ by
    rcases le_or_gt p.1 0 with hp0 | hp_pos
    · rw [congrFun (rep_eq_initial_of_nonpos hx p hp0) 0]; exact (hΦ _).1
    · have hvoc :=
        stemCellSolution_variationOfConstants_w h_basic μ hT hx hxI ⟨p.1, hp_pos.le, p.2.2⟩
      dsimp only at hvoc; change vecRep hT' x p 0 = _ at hvoc
      exact hvoc ▸ mul_nonneg (hΦ ⟨0, right_mem_Icc.mpr hneg.le⟩).1 (Real.exp_pos _).le
  refine ⟨hw_nn s, ?_⟩; by_contra hv_neg; push Not at hv_neg
  let V : ℝ → ℝ := fun r ↦ vecRep hT' x (projIcc (-hMat b K) T hT'.le r) 1
  let S : Set ℝ := {r : ℝ | r ∈ Icc (-hMat b K) T ∧ V r < 0}
  have hS_ne : S.Nonempty := ⟨s.1, s.2, by simpa only [V, projIcc_of_mem hT'.le s.2] using hv_neg⟩
  have hS_bdd : BddBelow S := ⟨-hMat b K, fun _ hr ↦ hr.1.1⟩; let t₀ : ℝ := sInf S
  have ht₀_nn : 0 ≤ t₀ := le_csInf hS_ne fun r hr ↦ by_contra fun hlt ↦ not_le_of_gt hr.2 (by
    simpa only [V, projIcc_of_mem hT'.le hr.1] using
      (congrFun (rep_eq_initial_of_nonpos hx ⟨r, hr.1⟩ (not_le.mp hlt).le) 1).symm ▸
        (hΦ ⟨r, hr.1.1, (not_le.mp hlt).le⟩).2)
  obtain ⟨_, hL_τ⟩ := lipschitzOnWith_maturationDelayH1 h_basic
  let uP : ℝ → H1Vec (-hMat b K) 0 := fun r ↦ histSeg x (projIcc 0 T hT r).2
  have hτ_c : Continuous (fun r ↦ tauH1 h_basic (uP r 1)) := hL_τ.continuousOn.comp_continuous
    ((PiLp.continuous_apply 2 _ 1).comp ((ODE.continuous_historyH1VecSegment x).comp
      continuous_projIcc)) fun r ↦ mem_matureCellDomain_iff_range_subset.mp (hxI _ _)
  have hτ_pos : 0 < tauH1 h_basic (uP t₀ 1) := (maturationDelayH1_mem_Ioo h_basic
    (mem_matureCellDomain_iff_range_subset.mp (hxI _ (projIcc 0 T hT t₀).2))).1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((continuous_id.sub hτ_c).continuousAt (x := t₀)) _ (half_pos hτ_pos)
  obtain ⟨t₁, ht₁_S, ht₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₀ hδ_pos)
  have ht₁_cc : t₁ ∈ Icc 0 T := ⟨ht₀_nn.trans (csInf_le hS_bdd ht₁_S), ht₁_S.1.2⟩
  have hvoc := stemCellSolution_variationOfConstants_v h_basic μ hT hx hxI ⟨t₁, ht₁_cc⟩
  dsimp only at hvoc
  have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..t₁, vocInflow h_basic μ hT x r :=
    intervalIntegral.integral_nonneg ht₁_cc.1 fun r hr ↦ by
      have hr_cc : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht₁_cc.2⟩
      let u_r := histSeg x hr_cc; let τ_r := tauH1 h_basic (u_r 1)
      have hfr_lt : r - τ_r < t₀ := by
        rcases lt_or_ge r t₀ with hrt₀ | hrt₀
        · linarith [(maturationDelayH1_mem_Icc h_basic (u_r 1)).1]
        · have hf_cl := hδ (show dist r t₀ < δ by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrt₀)]; linarith [hr.2])
          simp only [Real.dist_eq, Pi.sub_apply, id_eq] at hf_cl
          rw [show tauH1 h_basic (uP r 1) = τ_r from by
            dsimp only [uP, u_r, τ_r]; rw [projIcc_of_mem hT hr_cc]] at hf_cl
          linarith [(abs_lt.mp hf_cl).2, hτ_pos]
      let pτ : Icc (-hMat b K) T := ⟨r - τ_r, delaySub_mem_Icc h_basic hr_cc (u_r 1)⟩
      have hVpτ_nn : 0 ≤ vecRep hT' x pτ 1 := by
        by_contra hneg_v
        have hVeq : V (r - τ_r) = vecRep hT' x pτ 1 :=
          congrFun (congrArg (vecRep hT' x) (projIcc_of_mem hT'.le pτ.2)) 1
        exact not_le_of_gt hfr_lt (csInf_le hS_bdd ⟨pτ.2, hVeq.symm ▸ not_le.mp hneg_v⟩)
      have hev := eval_delay_eq_rep h_basic hT x hr_cc
      have hu_rng := mem_matureCellDomain_iff_range_subset.mp (hxI r hr_cc)
      dsimp only [vocInflow]; simp only [projIcc_of_mem hT hr_cc]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg
        (hβ _ (evalMaturationDelay_mem_I h_basic hu_rng) (hev.2 ▸ hVpτ_nn))
        (maturationFactor_pos h_basic hu_rng).le) (hev.1 ▸ hw_nn pτ))
  have hVt₁_eq : V t₁ = vecRep hT' x ⟨t₁, hneg.le.trans ht₁_cc.1, ht₁_cc.2⟩ 1 := by
    simp only [V, projIcc_of_mem hT'.le ⟨hneg.le.trans ht₁_cc.1, ht₁_cc.2⟩]
  exact not_le_of_gt ht₁_S.2 (hVt₁_eq ▸ hvoc ▸ mul_nonneg (Real.exp_pos _).le
    (add_nonneg (hΦ ⟨0, right_mem_Icc.mpr hneg.le⟩).2 hint_nn))

end VariationOfConstants

/-! ### 2. Finite-Horizon A Priori Bounds, Global Existence, and Exponential Boundedness -/

section GlobalExistence
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
local notation "BasicAssump" => IsBasicAssumptions I J x₁ x₂ b ε K q β d g
local notation "GlobalAssump" => IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g
local notation "FurtherAssump" => IsGlobalFurtherAssumptions q β d g

/-- Sharp exponential bound $|w(t)| \le |\varphi(0)| e^{M_q t}$ on `[0, T]` when $|q| \le M_q$. -/
theorem abs_stemCellSolution_w_le (h_basic : BasicAssump) (μ : ℝ) {T M_q : ℝ} (hT : 0 ≤ T)
    (hMq : ∀ z ∈ I, |q z| ≤ M_q) {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) (t : Icc 0 T) :
    let hneg := neg_lt_zero.mpr h_basic.pos_horizon
    |vecRep (hneg.trans_le hT) x ⟨t.1, (neg_nonpos.mpr h_basic.pos_horizon.le).trans t.2.1, t.2.2⟩
        0| ≤ |vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 0| * Real.exp (M_q * t.1) := by
  intro hneg; have hvoc := stemCellSolution_variationOfConstants_w h_basic μ hT hx hxI t
  dsimp only at hvoc; rw [hvoc, abs_mul, abs_of_pos (Real.exp_pos _)]; let hT' := hneg.trans_le hT
  have hqV_c : Continuous (fun s ↦ q (vecRep hT' x (projIcc (-hMat b K) T hT'.le s) 1)) :=
    h_basic.locallyLipschitzOn_q.continuousOn.comp_continuous ((continuous_apply 1).comp
      ((vecRep hT' x).continuous.comp continuous_projIcc)) fun _ ↦ vecRep_mem_I_of_mature hx hxI _
  have hm := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ ↦ M_q) t.2.1
    (hqV_c.intervalIntegrable 0 t.1) intervalIntegrable_const fun _ _ ↦
      (le_abs_self _).trans (hMq _ (vecRep_mem_I_of_mature hx hxI _))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t.1] at hm
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) (abs_nonneg _)

private lemma abs_vecRep_apply_le_norm (hneg : -hMat b K < 0) (Φ : H1Vec (-hMat b K) 0)
    (s : Icc (-hMat b K) 0) (i : Fin 2) : |vecRep hneg Φ s i| ≤ ‖vecRep hneg Φ‖ := by
  simpa only [Real.norm_eq_abs] using
    (norm_le_pi_norm (vecRep hneg Φ s) i).trans ((vecRep hneg Φ).norm_coe_le_norm s)
private lemma abs_vecRep_zero_le_of_le (hb : BasicAssump) (μ : ℝ) {T M_q r : ℝ} (hT : 0 ≤ T)
    (hMq_nn : 0 ≤ M_q) (hMq : ∀ z ∈ I, |q z| ≤ M_q) (hr : 0 ≤ r)
    {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T} (hx : IsStemCellSolutionOn hb μ hT Φ x)
    (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr hb.pos_horizon))
    (p : Icc (-hMat b K) T) (hp_le : p.1 ≤ r) :
    |vecRep ((neg_lt_zero.mpr hb.pos_horizon).trans_le hT) x p 0| ≤
      ‖vecRep (neg_lt_zero.mpr hb.pos_horizon) Φ‖ * Real.exp (M_q * r) := by
  let hneg := neg_lt_zero.mpr hb.pos_horizon; rcases le_or_gt p.1 0 with hp0 | hp_pos
  · rw [congrFun (rep_eq_initial_of_nonpos hx p hp0) 0]
    exact (abs_vecRep_apply_le_norm hneg Φ _ 0).trans
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hMq_nn hr)))
  · have hbd := abs_stemCellSolution_w_le hb μ hT hMq hx hxI ⟨p.1, hp_pos.le, p.2.2⟩
    dsimp only at hbd; change |vecRep _ x p 0| ≤ _ at hbd
    exact hbd.trans (mul_le_mul (abs_vecRep_apply_le_norm hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 0)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp_le hMq_nn))
      (Real.exp_pos _).le (norm_nonneg _))
private lemma abs_voc_v_le_of_bound (hb : BasicAssump) (μ : ℝ) {T M_k : ℝ} (hT : 0 ≤ T)
    (hMk_nn : 0 ≤ M_k) (hMk : ∀ x' ∈ J, ∀ z' ∈ I, |d (x', z') - partialDerivFst g (x', z')| ≤ M_k)
    {Φ : H1Vec (-hMat b K) 0} {x : H1Vec (-hMat b K) T} (hx : IsStemCellSolutionOn hb μ hT Φ x)
    (hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      histSeg x ht ∈ matureCellDomain I (neg_lt_zero.mpr hb.pos_horizon))
    (t : Icc 0 T) {B : ℝ → ℝ} (hB_int : IntervalIntegrable B volume 0 t.1)
    (hB : ∀ s ∈ Icc 0 t.1, ∀ p : Icc (-hMat b K) T, p.1 ≤ s →
      Real.exp (μ * s) * |β (vecRep ((neg_lt_zero.mpr hb.pos_horizon).trans_le hT) x p 1)| *
        |vecRep ((neg_lt_zero.mpr hb.pos_horizon).trans_le hT) x p 0| ≤ B s) :
    let hneg := neg_lt_zero.mpr hb.pos_horizon
    |vecRep (hneg.trans_le hT) x ⟨t.1, (neg_nonpos.mpr hb.pos_horizon.le).trans t.2.1, t.2.2⟩ 1| ≤
      Real.exp (-μ * t.1) * (|vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1| +
        K * Real.exp (hMat b K * M_k) * ∫ s in (0 : ℝ)..t.1, B s) := by
  intro hneg; let M_G : ℝ := K * Real.exp (hMat b K * M_k)
  have hMG_nn : 0 ≤ M_G := mul_nonneg hb.pos_K.le (Real.exp_pos _).le
  have hvoc := stemCellSolution_variationOfConstants_v hb μ hT hx hxI t
  dsimp only at hvoc; rw [hvoc, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) t.2.1
    (f := vocInflow hb μ hT x)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) t.2.1
    ((continuous_abs.comp (continuous_vocInflow hb μ hT hxI)).intervalIntegrable 0 t.1)
    (hB_int.const_mul M_G) fun s hs ↦ by
      have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩; let u_s := histSeg x hs_T
      let pτ : Icc (-hMat b K) T := ⟨s - tauH1 hb (u_s 1), delaySub_mem_Icc hb hs_T (u_s 1)⟩
      have hev := eval_delay_eq_rep hb hT x hs_T
      dsimp only [Function.comp_def, vocInflow]; simp only [projIcc_of_mem hT hs_T]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hev.1, hev.2]
      exact (by ring : _ = |maturationFactor hb (u_s 1)| * _).trans_le
        (mul_le_mul (maturationFactor_le_of_bound hb hMk_nn hMk (u_s 1))
          (hB s hs pτ (sub_le_self s (maturationDelayH1_mem_Icc hb (u_s 1)).1))
          (by positivity) hMG_nn)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl (habs.trans hmono)))
    (Real.exp_pos _).le
private lemma continuousOn_runningSup {h T₁ : ℝ} (hneg : -h < 0) {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun t ↦ sSup (f '' Icc (-h) t)) (Icc 0 T₁) := by
  have hf_uc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-h) T₁) hf.continuousOn
  rw [Metric.continuousOn_iff]; intro t₁ ht₁ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t₂ ht₂ hdist ↦ ?_⟩
  have hstep : ∀ (a c : ℝ), a ∈ Icc 0 T₁ → c ∈ Icc 0 T₁ → dist a c < δ →
      sSup (f '' Icc (-h) a) ≤ sSup (f '' Icc (-h) c) + ε / 2 := fun a c ha hc hac ↦ by
    refine csSup_le ((nonempty_Icc.mpr (hneg.le.trans ha.1)).image f) ?_; rintro _ ⟨r, hr, rfl⟩
    have hr'_m : min r c ∈ Icc (-h) c := ⟨le_min hr.1 (hneg.le.trans hc.1), min_le_right r c⟩
    have hd_rr' : dist r (min r c) < δ := by
      rw [Real.dist_eq] at hac ⊢; rcases le_total r c with hrc | hcr
      · simpa only [min_eq_left hrc, sub_self, abs_zero] using hδ_pos
      · rw [min_eq_right hcr, abs_of_nonneg (sub_nonneg.mpr hcr)]
        exact (sub_le_sub_right hr.2 c).trans_lt ((le_abs_self _).trans_lt hac)
    have hf_cl := hδ r ⟨hr.1, hr.2.trans ha.2⟩ _ ⟨hr'_m.1, hr'_m.2.trans hc.2⟩ hd_rr'
    rw [Real.dist_eq] at hf_cl; linarith [(abs_lt.mp hf_cl).2,
      le_csSup (isCompact_Icc.image hf).bddAbove (mem_image_of_mem f hr'_m)]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hstep t₁ t₂ ht₁ ht₂ (dist_comm t₁ t₂ ▸ hdist)],
    by linarith [hstep t₂ t₁ ht₂ ht₁ hdist]⟩

private lemma hasBoundedWeakDerivVec_of_rhs_bound (hb : BasicAssump) (μ : ℝ) {T₁ α₀ M : ℝ}
    (hT₁ : 0 ≤ T₁) {Φ : H1Vec (-hMat b K) 0} (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    {x : H1Vec (-hMat b K) T₁} (hx : IsStemCellSolutionOn hb μ hT₁ Φ x)
    (hM : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁) (i : Fin 2), |stemCellRHS hb μ (histSeg x ht) i| ≤ M) :
    ODE.HasBoundedWeakDerivVec (max (max α₀ 1) M) x := by
  let hneg := neg_lt_zero.mpr hb.pos_horizon
  have hres0 : ODE.restrictIntervalH1Vec hT₁ x = Φ := ODE.intervalH1VecRepL_injective hneg <| by
    ext s i; rw [ODE.intervalH1VecRepL_restrictIntervalH1Vec hneg hT₁ x s]
    exact congrFun (hx.rep_eq_initial s) i
  have hsplit : volume.restrict (Ioo (-hMat b K) T₁) =
      volume.restrict (Ioo (-hMat b K) 0) + volume.restrict (Ioo 0 T₁) := by
    rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc (b := (0 : ℝ)),
      restrict_Ioo_eq_restrict_Ioc (a := (0 : ℝ)), ← Ioc_union_Ioc_eq_Ioc hneg.le hT₁,
      Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  rw [ODE.hasBoundedWeakDerivVec_iff]; intro i
  rw [ODE.hasBoundedWeakDeriv_iff, hsplit, ae_add_measure_iff]; refine ⟨?_, ?_⟩
  · have hgr := TauCeti.W1p.gradient_restrictL_ae (U := ⟨Ioo (-hMat b K) 0, isOpen_Ioo⟩)
      (Omega := ⟨Ioo (-hMat b K) T₁, isOpen_Ioo⟩)
      (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right hT₁)) (x i)
    simp only [TopologicalSpace.Opens.coe_mk] at hgr
    have hΦi := (ODE.hasBoundedWeakDeriv_iff.mp (ODE.hasBoundedWeakDerivVec_iff.mp hΦ i)).mono
      fun _ ht ↦ ht.trans ((le_max_left α₀ 1).trans (le_max_left (max α₀ 1) M))
    filter_upwards [hgr, hΦi] with t hgt hbd
    have hxi : ODE.restrictIntervalH1Vec hT₁ x i = Φ i := congrArg (· i) hres0
    rw [ODE.restrictIntervalH1Vec_apply] at hxi; exact hgt ▸ hxi ▸ hbd
  · filter_upwards [(isStemCellSolutionOn_iff.mp hx).ae_gradient_eq i,
      ae_restrict_mem measurableSet_Ioo] with t hxt ht_oo
    exact (hxt (Ioo_subset_Icc_self ht_oo)).symm ▸ (hM t (Ioo_subset_Icc_self ht_oo) i).trans
      (le_max_right _ _)

/-- **Uniform finite-horizon a priori bounds** for state components and weak derivatives. -/
theorem apriori_bounds_stemCellSolution (h_global : GlobalAssump) (h_further : FurtherAssump)
    (μ α₀ : ℝ) (Φ : H1Vec (-hMat b K) 0) (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ) {T : ℝ}
    (hT : 0 < T) :
    let hneg := neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon
    ∃ M_w M_v α : ℝ, 0 ≤ M_w ∧ 0 ≤ M_v ∧ 0 < α ∧
      ∀ {T₁ : ℝ} (hT₁ : 0 < T₁), T₁ ≤ T → ∀ x : H1Vec (-hMat b K) T₁,
        IsStemCellSolutionOn h_global.isBasicAssumptions μ hT₁.le Φ x →
        (∀ s : Icc (-hMat b K) T₁, |vecRep (hneg.trans hT₁) x s 0| ≤ M_w) ∧
        (∀ s : Icc (-hMat b K) T₁, |vecRep (hneg.trans hT₁) x s 1| ≤ M_v) ∧
        ODE.HasBoundedWeakDerivVec α x := by
  intro hneg; let hb0 := h_global.isBasicAssumptions
  obtain ⟨⟨M_q, hMq_nn, hMq⟩, ⟨M_k, hMk_nn, hMk⟩, ⟨C_β, a_β, hCβ_nn, haβ_nn, hβ_lin⟩⟩ :=
    isGlobalFurtherAssumptions_iff.mp h_further
  let M_Φ : ℝ := ‖vecRep hneg Φ‖; have hMΦ_nn : 0 ≤ M_Φ := norm_nonneg _
  let M_w : ℝ := M_Φ * Real.exp (M_q * T); let M_G : ℝ := K * Real.exp (hMat b K * M_k)
  let E_μ : ℝ := Real.exp (|μ| * T); let B₀ : ℝ := E_μ * M_Φ + E_μ ^ 2 * a_β * M_G * M_w * T
  let K₀ : ℝ := E_μ ^ 2 * C_β * M_G * M_w; let M_v : ℝ := B₀ * Real.exp (K₀ * T)
  let M_F : ℝ := max (M_q * M_w) ((C_β * M_v + a_β) * M_w * M_G + |μ| * M_v)
  have hMG_nn : 0 ≤ M_G := mul_nonneg hb0.pos_K.le (Real.exp_pos _).le
  have hEμ_nn : 0 ≤ E_μ := (Real.exp_pos _).le
  have hB₀_nn : 0 ≤ B₀ := add_nonneg (mul_nonneg hEμ_nn hMΦ_nn) (by positivity)
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨M_w, M_v, max (max α₀ 1) M_F, mul_nonneg hMΦ_nn (Real.exp_pos _).le,
    mul_nonneg hB₀_nn (Real.exp_pos _).le, lt_of_lt_of_le zero_lt_one
      ((le_max_right α₀ 1).trans (le_max_left _ _)), fun {T₁} hT₁ hT₁T x hx ↦ ?_⟩
  have hxI : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), histSeg x ht ∈ matureCellDomain univ hneg :=
    fun _ _ ↦ matureCellDomain_univ hneg ▸ mem_univ _
  have hw_bd : ∀ s : Icc (-hMat b K) T₁, |vecRep (hneg.trans hT₁) x s 0| ≤ M_w := fun s ↦
    abs_vecRep_zero_le_of_le hb0 μ hT₁.le hMq_nn (fun z _ ↦ hMq z) hT.le hx hxI s
      (s.2.2.trans hT₁T)
  let hT₁' := hneg.trans hT₁
  let f : ℝ → ℝ := fun r ↦ |vecRep hT₁' x (projIcc (-hMat b K) T₁ hT₁'.le r) 1|
  have hf_c : Continuous f := continuous_abs.comp
    ((continuous_apply 1).comp ((vecRep hT₁' x).continuous.comp continuous_projIcc))
  let S : ℝ → ℝ := fun t ↦ sSup (f '' Icc (-hMat b K) t)
  have hS_c : ContinuousOn S (Icc 0 T₁) := continuousOn_runningSup hneg hf_c
  have hS_nn : ∀ t ∈ Icc 0 T₁, 0 ≤ S t := fun t ht ↦ (abs_nonneg _ : 0 ≤ f 0).trans
    (le_csSup (isCompact_Icc.image hf_c).bddAbove (mem_image_of_mem f ⟨hneg.le, ht.1⟩))
  have hS_int : ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → c ≤ T₁ → IntervalIntegrable S volume a c :=
    fun ha hac hcT ↦ (hS_c.mono (Icc_subset_Icc ha hcT)).intervalIntegrable_of_Icc hac
  have hS_ineq : ∀ t ∈ Icc 0 T₁, S t ≤ B₀ + K₀ * ∫ s in (0 : ℝ)..t, S s := fun t ht ↦ by
    refine csSup_le ((nonempty_Icc.mpr (hneg.le.trans ht.1)).image f) ?_; rintro _ ⟨r, hr, rfl⟩
    rcases le_or_gt r 0 with hr0 | hr_pos
    · have hfr : f r = |vecRep hneg Φ ⟨r, hr.1, hr0⟩ 1| := by
        simpa only [f, projIcc_of_mem hT₁'.le ⟨hr.1, hr0.trans hT₁.le⟩] using
          congrArg abs (congrFun (rep_eq_initial_of_nonpos hx ⟨r, hr.1, hr0.trans hT₁.le⟩ hr0) 1)
      have h1 : f r ≤ E_μ * M_Φ := hfr ▸ (abs_vecRep_apply_le_norm hneg Φ _ 1).trans
        (le_mul_of_one_le_left hMΦ_nn (Real.one_le_exp (by positivity)))
      have hint_nn : 0 ≤ K₀ * ∫ s in (0 : ℝ)..t, S s := mul_nonneg hK₀_nn
        (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hS_nn s ⟨hs.1, hs.2.trans ht.2⟩)
      linarith [le_add_of_nonneg_right (show 0 ≤ E_μ ^ 2 * a_β * M_G * M_w * T by positivity)
        (a := E_μ * M_Φ)]
    · have hr_cc : r ∈ Icc 0 T₁ := ⟨hr_pos.le, hr.2.trans ht.2⟩
      have hint_r := hS_int le_rfl hr_cc.1 hr_cc.2
      have hvoc_le := abs_voc_v_le_of_bound hb0 μ hT₁.le hMk_nn (fun x' _ z' _ ↦ hMk x' z')
        hx hxI ⟨r, hr_cc⟩ ((intervalIntegrable_const (c := E_μ * a_β * M_w)).add
          (hint_r.const_mul (E_μ * C_β * M_w))) fun s hs p hp ↦ by
          have hexp_s : Real.exp (μ * s) ≤ E_μ := Real.exp_le_exp.mpr <|
            (mul_le_mul_of_nonneg_right (le_abs_self μ) hs.1).trans
              (mul_le_mul_of_nonneg_left ((hs.2.trans hr_cc.2).trans hT₁T) (abs_nonneg μ))
          have hv_p : |vecRep hT₁' x p 1| ≤ S s :=
            (by dsimp only [f]; rw [projIcc_of_mem hT₁'.le p.2] : f p.1 = |vecRep hT₁' x p 1|) ▸
              le_csSup (isCompact_Icc.image hf_c).bddAbove (mem_image_of_mem f ⟨p.2.1, hp⟩)
          have hβ_p := (hβ_lin (vecRep hT₁' x p 1)).trans
            (add_le_add_left (mul_le_mul_of_nonneg_left hv_p hCβ_nn) a_β)
          have hCS_nn := add_nonneg (mul_nonneg hCβ_nn (hS_nn s ⟨hs.1, hs.2.trans hr_cc.2⟩))
            haβ_nn
          exact (mul_le_mul (mul_le_mul hexp_s hβ_p (abs_nonneg _) hEμ_nn) (hw_bd p)
            (abs_nonneg _) (mul_nonneg hEμ_nn hCS_nn)).trans_eq (by ring)
      dsimp only at hvoc_le; change |vecRep hT₁' x ⟨r, hr.1, hr_cc.2⟩ 1| ≤ _ at hvoc_le
      rw [show |vecRep hT₁' x ⟨r, hr.1, hr_cc.2⟩ 1| = f r from by
          simp only [f, projIcc_of_mem hT₁'.le ⟨hr.1, hr_cc.2⟩],
        intervalIntegral.integral_add (intervalIntegrable_const (c := E_μ * a_β * M_w))
          (hint_r.const_mul _), intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul] at hvoc_le
      have hexp_r : Real.exp (-μ * r) ≤ E_μ := Real.exp_le_exp.mpr <|
        (mul_le_mul_of_nonneg_right (neg_le_abs μ) hr_pos.le).trans
          (mul_le_mul_of_nonneg_left (hr_cc.2.trans hT₁T) (abs_nonneg μ))
      have hS_rt : ∫ s in (0 : ℝ)..r, S s ≤ ∫ s in (0 : ℝ)..t, S s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_r
          (hS_int hr_pos.le hr.2 ht.2)]
        exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr.2 fun s hs ↦
          hS_nn s ⟨hr_pos.le.trans hs.1, hs.2.trans ht.2⟩)
      have hin := add_le_add (mul_le_mul_of_nonneg_right (hr_cc.2.trans hT₁T) (by positivity) :
          r * (E_μ * a_β * M_w) ≤ T * (E_μ * a_β * M_w))
        (mul_le_mul_of_nonneg_left hS_rt (show 0 ≤ E_μ * C_β * M_w by positivity))
      have hsum := add_le_add (abs_vecRep_apply_le_norm hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1)
        (mul_le_mul_of_nonneg_left hin hMG_nn)
      have hint_r_nn : 0 ≤ ∫ s in (0 : ℝ)..r, S s :=
        intervalIntegral.integral_nonneg hr_cc.1 fun s hs ↦ hS_nn s ⟨hs.1, hs.2.trans hr_cc.2⟩
      exact (hvoc_le.trans (mul_le_mul hexp_r hsum (add_nonneg (abs_nonneg _)
        (mul_nonneg hMG_nn (add_nonneg (by positivity) (mul_nonneg (by positivity) hint_r_nn))))
        hEμ_nn)).trans_eq (by dsimp only [B₀, K₀, M_G]; ring)
  have hS_gron := TauCeti.le_mul_exp_of_le_add_mul_integral hS_c hK₀_nn hS_ineq T₁
    (right_mem_Icc.mpr hT₁.le)
  rw [sub_zero] at hS_gron
  have hv_bd : ∀ s : Icc (-hMat b K) T₁, |vecRep hT₁' x s 1| ≤ M_v := fun s ↦
    (by dsimp only [f]; rw [projIcc_of_mem hT₁'.le s.2] : f s.1 = |vecRep hT₁' x s 1|) ▸
      (le_csSup (isCompact_Icc.image hf_c).bddAbove (mem_image_of_mem f s.2)).trans
        (hS_gron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hT₁T hK₀_nn)) hB₀_nn))
  refine ⟨hw_bd, hv_bd, hasBoundedWeakDerivVec_of_rhs_bound hb0 μ hT₁.le hΦ hx fun t ht i ↦ ?_⟩
  let u_t := histSeg x ht; have hseg0 := vecRep_seg_zero hneg hT₁.le x ht; fin_cases i
  · change |stemCellRHS hb0 μ u_t 0| ≤ M_F; rw [stemCellRHS_zero, stemCellRHS₁_apply, abs_mul]
    exact (mul_le_mul (hMq _) ((congrArg abs (congrFun hseg0 0)).trans_le (hw_bd _))
      (abs_nonneg _) hMq_nn).trans (le_max_left _ _)
  · change |stemCellRHS hb0 μ u_t 1| ≤ M_F; rw [stemCellRHS_one, stemCellRHS₂_apply]
    have hev := eval_delay_eq_rep hb0 hT₁.le x ht
    have hβ_t := (hβ_lin (evalMaturationDelay hb0 (u_t 1))).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hev.2 ▸ hv_bd _) hCβ_nn) a_β)
    have hsub := abs_sub (β (evalMaturationDelay hb0 (u_t 1)) * vecRep hneg u_t
      ⟨-tauH1 hb0 (u_t 1), delayPt_mem_Icc hb0 (u_t 1)⟩ 0 * maturationFactor hb0 (u_t 1))
      (μ * vecRep hneg u_t ⟨0, right_mem_Icc.mpr hneg.le⟩ 1)
    simp only [abs_mul] at hsub
    exact (hsub.trans (add_le_add (mul_le_mul (mul_le_mul hβ_t (hev.1 ▸ hw_bd _) (abs_nonneg _)
        (by positivity)) (maturationFactor_le_of_bound hb0 hMk_nn (fun x' _ z' _ ↦ hMk x' z')
          (u_t 1)) (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left ((congrArg abs (congrFun hseg0 1)).trans_le (hv_bd _))
        (abs_nonneg μ)))).trans (le_max_right _ _)

/-- Global-in-time classical and weak $H^1$-solution predicate on `[-h, ∞)`. -/
def IsGlobalStemCellSolution (h_basic : BasicAssump) (μ : ℝ) (Φ : H1Vec (-hMat b K) 0)
    (x : Ici (-hMat b K) → Fin 2 → ℝ) : Prop :=
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  Continuous x ∧ ContDiffOn ℝ 1 (fun r ↦ x ⟨max r (-hMat b K), le_max_right _ _⟩) (Ici 0) ∧
    (∀ (s : ℝ) (hs : s ∈ Icc (-hMat b K) 0), x ⟨s, hs.1⟩ = vecRep hneg Φ ⟨s, hs⟩) ∧
    ∀ (T : ℝ) (hT : 0 ≤ T), ∃! u : H1Vec (-hMat b K) T, IsStemCellSolutionOn h_basic μ hT Φ u ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 T), histSeg u ht ∈ matureCellDomain I hneg) ∧
      (∀ (s : ℝ) (hs : s ∈ Icc (-hMat b K) T),
        x ⟨s, hs.1⟩ = vecRep (hneg.trans_le hT) u ⟨s, hs⟩) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 T), HasDerivWithinAt
        (fun r ↦ x ⟨max r (-hMat b K), le_max_right _ _⟩)
        (stemCellRHS h_basic μ (histSeg u ht)) (Ici 0) t

theorem isGlobalStemCellSolution_def (h_basic : BasicAssump) (μ : ℝ) (Φ : H1Vec (-hMat b K) 0)
    (x : Ici (-hMat b K) → Fin 2 → ℝ) : IsGlobalStemCellSolution h_basic μ Φ x =
      (let hneg := neg_lt_zero.mpr h_basic.pos_horizon
       Continuous x ∧ ContDiffOn ℝ 1 (fun r ↦ x ⟨max r (-hMat b K), le_max_right _ _⟩) (Ici 0) ∧
         (∀ (s : ℝ) (hs : s ∈ Icc (-hMat b K) 0), x ⟨s, hs.1⟩ = vecRep hneg Φ ⟨s, hs⟩) ∧
         ∀ (T : ℝ) (hT : 0 ≤ T), ∃! u : H1Vec (-hMat b K) T, IsStemCellSolutionOn h_basic μ hT Φ u ∧
           (∀ (t : ℝ) (ht : t ∈ Icc 0 T), histSeg u ht ∈ matureCellDomain I hneg) ∧
           (∀ (s : ℝ) (hs : s ∈ Icc (-hMat b K) T),
             x ⟨s, hs.1⟩ = vecRep (hneg.trans_le hT) u ⟨s, hs⟩) ∧
           ∀ (t : ℝ) (ht : t ∈ Icc 0 T), HasDerivWithinAt
             (fun r ↦ x ⟨max r (-hMat b K), le_max_right _ _⟩)
             (stemCellRHS h_basic μ (histSeg u ht)) (Ici 0) t) := by rfl

@[simp, grind =]
theorem isGlobalStemCellSolution_iff {h_basic : BasicAssump} {μ : ℝ}
    {Φ : H1Vec (-hMat b K) 0} {x : Ici (-hMat b K) → Fin 2 → ℝ} :
    IsGlobalStemCellSolution h_basic μ Φ x ↔
      let hneg := neg_lt_zero.mpr h_basic.pos_horizon
      Continuous x ∧ ContDiffOn ℝ 1 (fun r ↦ x ⟨max r (-hMat b K), le_max_right _ _⟩) (Ici 0) ∧
        (∀ (s : ℝ) (hs : s ∈ Icc (-hMat b K) 0), x ⟨s, hs.1⟩ = vecRep hneg Φ ⟨s, hs⟩) ∧
        ∀ (T : ℝ) (hT : 0 ≤ T), ∃! u : H1Vec (-hMat b K) T, IsStemCellSolutionOn h_basic μ hT Φ u ∧
          (∀ (t : ℝ) (ht : t ∈ Icc 0 T), histSeg u ht ∈ matureCellDomain I hneg) ∧
          (∀ (s : ℝ) (hs : s ∈ Icc (-hMat b K) T),
            x ⟨s, hs.1⟩ = vecRep (hneg.trans_le hT) u ⟨s, hs⟩) ∧
          ∀ (t : ℝ) (ht : t ∈ Icc 0 T), HasDerivWithinAt
            (fun r ↦ x ⟨max r (-hMat b K), le_max_right _ _⟩)
            (stemCellRHS h_basic μ (histSeg u ht)) (Ici 0) t := by rfl

/-- **Global existence, uniqueness, and $C^1$ regularity** for every $\Phi \in V_{\alpha_0}$. -/
theorem existsUnique_global_stemCellSolution (h_global : GlobalAssump) (h_further : FurtherAssump)
    (μ : ℝ) {α₀ : ℝ} {Φ : H1Vec (-hMat b K) 0} (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ) :
    ∃! x : Ici (-hMat b K) → Fin 2 → ℝ,
      IsGlobalStemCellSolution h_global.isBasicAssumptions μ Φ x := by
  let hb0 := h_global.isBasicAssumptions; let hneg := neg_lt_zero.mpr hb0.pos_horizon
  have hG : ∀ T : ℝ, 0 < T → ODE.IsLocallyAlmostUniformlyLipschitz hneg T univ
      (fun _ ↦ stemCellRHS hb0 μ) :=
    fun T _ ↦ isLocallyAlmostUniformlyLipschitz_stemCellRHS_univ hb0 rfl μ T
  have hap : ∀ T : ℝ, 0 < T → ∃ α : ℝ, ∀ {T₁ : ℝ} (hT₁ : 0 < T₁), T₁ ≤ T →
      ∀ x : H1Vec (-hMat b K) T₁, ODE.IsH1FDESolutionOn hT₁.le (fun _ ↦ stemCellRHS hb0 μ) Φ x →
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), histSeg x ht ∈ (univ : Set _)) →
        ODE.HasBoundedWeakDerivVec α x ∧
          ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), histSeg x ht ∈ (univ : Set _) := fun T hT ↦ by
    obtain ⟨_, _, α, -, -, -, hbd⟩ :=
      apriori_bounds_stemCellSolution h_global h_further μ α₀ Φ hΦ hT
    exact ⟨α, fun hT₁ hT₁T x hx _ ↦
      ⟨(hbd hT₁ hT₁T x (isStemCellSolutionOn_iff.mpr hx)).2.2, fun _ _ ↦ mem_univ _⟩⟩
  obtain ⟨x_amb, hx_cont, hx_cd, hx_init, hx_T⟩ := ODE.exists_global_isH1FDESolution_of_apriori
    hneg Subset.rfl isClosed_univ hG hΦ (mem_univ Φ) hap
  let x : Ici (-hMat b K) → Fin 2 → ℝ := fun s ↦ x_amb s.1
  have hx_eq_amb : EqOn (fun r ↦ x ⟨max r (-hMat b K), le_max_right _ _⟩) x_amb (Ici 0) :=
    fun r hr ↦ by dsimp only [x]; rw [max_eq_left (hneg.le.trans hr)]
  refine ⟨x, ?_, fun y hy ↦ ?_⟩
  · change IsGlobalStemCellSolution hb0 μ Φ x; rw [isGlobalStemCellSolution_iff]
    refine ⟨hx_cont.comp_continuous continuous_subtype_val fun s ↦ s.2,
      hx_cd.congr fun r hr ↦ hx_eq_amb hr, hx_init, fun T hT ↦ ?_⟩
    obtain ⟨u, hu_sol, -, hx_u, hx_deriv⟩ := hx_T T hT
    refine ⟨u, ⟨isStemCellSolutionOn_iff.mpr hu_sol,
      fun _ _ ↦ matureCellDomain_univ hneg ▸ mem_univ _, hx_u, fun t ht ↦
        (hx_deriv t ht).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ici 0, self_mem_nhdsWithin, hx_eq_amb⟩) (hx_eq_amb ht.1)⟩,
      fun u' hu' ↦ ODE.intervalH1VecRepL_injective (hneg.trans_le hT)
        (by ext s i; exact congrFun ((hu'.2.2.1 s.1 s.2).symm.trans (hx_u s.1 s.2)) i)⟩
  · ext s i; let T : ℝ := max s.1 0
    obtain ⟨ux, hux_sol, -, hx_ux, -⟩ := hx_T T (le_max_right _ _)
    obtain ⟨uy, ⟨huy_sol, -, hy_uy, -⟩, -⟩ :=
      (isGlobalStemCellSolution_iff.mp hy).2.2.2 T (le_max_right _ _)
    have hu_eq : uy = ux := ODE.eq_of_isH1FDESolutionOn_locally hneg (le_max_right _ _) le_rfl
      ((hG (T + 1) (by positivity)).mono (by linarith)) hΦ
      (isStemCellSolutionOn_iff.mp huy_sol) hux_sol (fun _ _ ↦ mem_univ _)
    have hs_m : s.1 ∈ Icc (-hMat b K) T := ⟨s.2, le_max_left _ _⟩
    exact (hu_eq ▸ congrFun (hy_uy s.1 hs_m) i).trans (congrFun (hx_ux s.1 hs_m) i).symm

private lemma integral_exp_ge_one_le (lam t : ℝ) (hlam : 1 ≤ lam) :
    ∫ s in (0 : ℝ)..t, Real.exp (lam * s) ≤ Real.exp (lam * t) := by
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r ↦ Real.exp (lam * r) / lam) (Real.exp (lam * s)) s := fun s _ ↦ by
    have hd := (((hasDerivAt_id' s).const_mul lam).exp).div_const lam
    rwa [mul_one, mul_div_cancel_right₀ _ hpos.ne'] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t),
    mul_zero, Real.exp_zero]
  exact (sub_le_self _ (by positivity)).trans (div_le_self (Real.exp_pos _).le hlam)
private lemma abs_global_v_le_max (h_global : GlobalAssump) {M_k lam M_β μ t : ℝ}
    (hMk_nn : 0 ≤ M_k) (hMk : ∀ x z : ℝ, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k)
    (hlam1 : 1 ≤ lam) (hlam : ∀ z : ℝ, |q z| ≤ lam) (hMβ_nn : 0 ≤ M_β)
    (hMβ : ∀ z : ℝ, |β z| ≤ M_β) (ht : 0 ≤ t)
    {Φ : H1Vec (-hMat b K) 0} {x : Ici (-hMat b K) → Fin 2 → ℝ}
    (hx : IsGlobalStemCellSolution h_global.isBasicAssumptions μ Φ x) :
    let hb0 := h_global.isBasicAssumptions; let hneg := neg_lt_zero.mpr hb0.pos_horizon
    |x ⟨t, (neg_nonpos.mpr hb0.pos_horizon.le).trans ht⟩ 1| ≤
      Real.exp (-μ * t) * (|vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1| +
        M_β * (K * Real.exp (hMat b K * M_k)) * ‖vecRep hneg Φ‖ *
          Real.exp ((max μ 0 + lam) * t)) := by
  intro hb0 hneg; let M_Φ : ℝ := ‖vecRep hneg Φ‖; let M_G : ℝ := K * Real.exp (hMat b K * M_k)
  have hMG_nn : 0 ≤ M_G := mul_nonneg hb0.pos_K.le (Real.exp_pos _).le
  obtain ⟨u, ⟨hu_sol, huI, hx_u, -⟩, -⟩ := (isGlobalStemCellSolution_iff.mp hx).2.2.2 t ht
  have ht_m : t ∈ Icc (-hMat b K) t := ⟨hneg.le.trans ht, le_rfl⟩
  have hB_c : Continuous (fun s ↦ M_β * M_Φ * Real.exp ((max μ 0 + lam) * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hvoc := abs_voc_v_le_of_bound hb0 μ ht hMk_nn (fun x' _ z' _ ↦ hMk x' z') hu_sol huI
    ⟨t, right_mem_Icc.mpr ht⟩ (hB_c.intervalIntegrable 0 t) fun s hs p hp ↦ by
      have he_s := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left μ 0) hs.1)
      have hw_p := abs_vecRep_zero_le_of_le hb0 μ ht (zero_le_one.trans hlam1)
        (fun z _ ↦ hlam z) hs.1 hu_sol huI p hp
      refine (mul_le_mul (mul_le_mul he_s (hMβ _) (abs_nonneg _) (Real.exp_pos _).le) hw_p
        (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hMβ_nn)).trans_eq ?_
      rw [show Real.exp (max μ 0 * s) * M_β * (M_Φ * Real.exp (lam * s)) =
        M_β * M_Φ * (Real.exp (max μ 0 * s) * Real.exp (lam * s)) by ring, ← Real.exp_add]
      ring_nf
  dsimp only at hvoc; rw [intervalIntegral.integral_const_mul] at hvoc
  have hint_le : M_G * (M_β * M_Φ * ∫ s in (0 : ℝ)..t, Real.exp ((max μ 0 + lam) * s)) ≤
      M_β * M_G * M_Φ * Real.exp ((max μ 0 + lam) * t) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_exp_ge_one_le (max μ 0 + lam)
      t (by linarith [le_max_right μ 0])) (mul_nonneg hMβ_nn (norm_nonneg _))) hMG_nn).trans_eq
      (by ring)
  change |x ⟨t, ht_m.1⟩ 1| ≤ _; rw [hx_u t ht_m]
  exact (show |vecRep (hneg.trans_le ht) u ⟨t, ht_m⟩ 1| ≤ _ from hvoc).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hint_le) (Real.exp_pos _).le)

/-- **Exponential boundedness of global solutions** when $\beta$ is globally bounded. -/
theorem global_stemCellSolution_exponentiallyBounded (h_global : GlobalAssump)
    (h_further : FurtherAssump) (hβ_bdd : ∃ M_β : ℝ, ∀ z : ℝ, |β z| ≤ M_β) (μ : ℝ)
    {Φ : H1Vec (-hMat b K) 0} {x : Ici (-hMat b K) → Fin 2 → ℝ}
    (hx : IsGlobalStemCellSolution h_global.isBasicAssumptions μ Φ x) :
    ∃ C ω : ℝ, 0 ≤ C ∧ 0 ≤ ω ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖x ⟨t, (neg_nonpos.mpr h_global.isBasicAssumptions.pos_horizon.le).trans ht⟩‖ ≤
        C * Real.exp (ω * t) := by
  let hb0 := h_global.isBasicAssumptions; let hneg := neg_lt_zero.mpr hb0.pos_horizon
  obtain ⟨⟨M_q, hMq_nn, hMq⟩, ⟨M_k, hMk_nn, hMk⟩, -⟩ :=
    isGlobalFurtherAssumptions_iff.mp h_further
  obtain ⟨M_β, hMβ⟩ := hβ_bdd; have hMβ_nn : 0 ≤ M_β := (abs_nonneg (β 0)).trans (hMβ 0)
  let M_Φ : ℝ := ‖vecRep hneg Φ‖; let M_G : ℝ := K * Real.exp (hMat b K * M_k)
  let lam : ℝ := max M_q 1; let ω : ℝ := max (-μ) 0 + (max μ 0 + lam)
  let C : ℝ := M_Φ + M_β * M_G * M_Φ
  have hMG_nn : 0 ≤ M_G := mul_nonneg hb0.pos_K.le (Real.exp_pos _).le
  have hC_nn : 0 ≤ C :=
    add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hMβ_nn hMG_nn) (norm_nonneg _))
  refine ⟨C, ω, hC_nn, add_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _)
    (zero_le_one.trans (le_max_right _ _))), fun t ht ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le), Fin.forall_fin_two]
  simp only [Real.norm_eq_abs]; refine ⟨?_, ?_⟩
  · obtain ⟨u, ⟨hu_sol, huI, hx_u, -⟩, -⟩ := (isGlobalStemCellSolution_iff.mp hx).2.2.2 t ht
    have ht_m : t ∈ Icc (-hMat b K) t := ⟨hneg.le.trans ht, le_rfl⟩
    change |x ⟨t, ht_m.1⟩ 0| ≤ _; rw [hx_u t ht_m]
    have hMq_le : M_q ≤ ω := (le_max_left M_q 1).trans
      (by dsimp only [ω, lam]; linarith [le_max_right (-μ) 0, le_max_right μ 0])
    exact (abs_vecRep_zero_le_of_le hb0 μ ht hMq_nn (fun z _ ↦ hMq z) ht hu_sol huI
      ⟨t, ht_m⟩ le_rfl).trans (mul_le_mul (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hMβ_nn hMG_nn) (norm_nonneg _)))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hMq_le ht)) (Real.exp_pos _).le hC_nn)
  · have hv := abs_global_v_le_max h_global hMk_nn hMk (le_max_right M_q 1)
      (fun z ↦ (hMq z).trans (le_max_left M_q 1)) hMβ_nn hMβ ht hx
    dsimp only at hv
    have h0_le : |vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1| ≤
        M_Φ * Real.exp ((max μ 0 + lam) * t) := (abs_vecRep_apply_le_norm hneg Φ _ 1).trans
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg
        (add_nonneg (le_max_right _ _) (zero_le_one.trans (le_max_right _ _))) ht)))
    have h_in : |vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1| +
        M_β * M_G * M_Φ * Real.exp ((max μ 0 + lam) * t) ≤
        C * Real.exp ((max μ 0 + lam) * t) :=
      (add_le_add h0_le le_rfl).trans_eq (by dsimp only [C]; ring)
    refine (hv.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_left (-μ) 0) ht)) h_in (add_nonneg (abs_nonneg _) (mul_nonneg
        (mul_nonneg (mul_nonneg hMβ_nn hMG_nn) (norm_nonneg _)) (Real.exp_pos _).le))
      (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_left_comm (Real.exp (max (-μ) 0 * t)) C, ← Real.exp_add]; dsimp only [ω]; ring_nf

/-- Explicit mature-cell bound $|v(t)| \le c + C e^{(\mu + \max(M_q, 1)) t}$ when $\mu \ge 0$. -/
theorem global_stemCellSolution_mature_bound (h_global : GlobalAssump)
    (h_further : FurtherAssump) (hβ_bdd : ∃ M_β : ℝ, ∀ z : ℝ, |β z| ≤ M_β)
    {M_q μ : ℝ} (hMq : ∀ z : ℝ, |q z| ≤ M_q) (hμ : 0 ≤ μ)
    {Φ : H1Vec (-hMat b K) 0} {x : Ici (-hMat b K) → Fin 2 → ℝ}
    (hx : IsGlobalStemCellSolution h_global.isBasicAssumptions μ Φ x) :
    ∃ c C : ℝ, 0 ≤ c ∧ 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      |x ⟨t, (neg_nonpos.mpr h_global.isBasicAssumptions.pos_horizon.le).trans ht⟩ 1| ≤
        c + C * Real.exp ((μ + max M_q 1) * t) := by
  let hb0 := h_global.isBasicAssumptions; let hneg := neg_lt_zero.mpr hb0.pos_horizon
  obtain ⟨-, ⟨M_k, hMk_nn, hMk⟩, -⟩ := isGlobalFurtherAssumptions_iff.mp h_further
  obtain ⟨M_β, hMβ⟩ := hβ_bdd; have hMβ_nn : 0 ≤ M_β := (abs_nonneg (β 0)).trans (hMβ 0)
  let c : ℝ := |vecRep hneg Φ ⟨0, right_mem_Icc.mpr hneg.le⟩ 1|
  let C : ℝ := M_β * (K * Real.exp (hMat b K * M_k)) * ‖vecRep hneg Φ‖
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg hMβ_nn
    (mul_nonneg hb0.pos_K.le (Real.exp_pos _).le)) (norm_nonneg _)
  refine ⟨c, C, abs_nonneg _, hC_nn, fun t ht ↦ ?_⟩
  have hv := abs_global_v_le_max h_global hMk_nn hMk (le_max_right M_q 1)
    (fun z ↦ (hMq z).trans (le_max_left M_q 1)) hMβ_nn hMβ ht hx
  dsimp only at hv; rw [max_eq_left hμ] at hv
  exact (hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith))
    (add_nonneg (abs_nonneg _) (mul_nonneg hC_nn (Real.exp_pos _).le)))).trans_eq (one_mul _)

/-- Global existence and uniqueness for the smooth Hill-type biological model. -/
theorem existsUnique_global_bio_stemCellSolution (μ : ℝ) {α₀ : ℝ} {Φ : H1Vec (-hMat 4 2) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ) :
    ∃! x : Ici (-hMat 4 2) → Fin 2 → ℝ, IsGlobalStemCellSolution bioHb μ Φ x :=
  existsUnique_global_stemCellSolution isGlobalBasicAssumptions_bio
    isGlobalFurtherAssumptions_bio μ hΦ
/-- Global exponential boundedness for the smooth Hill-type biological model. -/
theorem global_bio_stemCellSolution_exponentiallyBounded (μ : ℝ) {Φ : H1Vec (-hMat 4 2) 0}
    {x : Ici (-hMat 4 2) → Fin 2 → ℝ} (hx : IsGlobalStemCellSolution bioHb μ Φ x) :
    ∃ C ω : ℝ, 0 ≤ C ∧ 0 ≤ ω ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖x ⟨t, (neg_nonpos.mpr (bioHb).pos_horizon.le).trans ht⟩‖ ≤ C * Real.exp (ω * t) :=
  global_stemCellSolution_exponentiallyBounded isGlobalBasicAssumptions_bio
    isGlobalFurtherAssumptions_bio ⟨1, abs_bioMaturationInflow_le_one⟩ μ hx
/-- Global nonnegativity for the smooth Hill-type biological model. -/
theorem global_bio_stemCellSolution_nonneg (μ : ℝ) {Φ : H1Vec (-hMat 4 2) 0}
    {x : Ici (-hMat 4 2) → Fin 2 → ℝ} (hx : IsGlobalStemCellSolution bioHb μ Φ x)
    (hΦ : ∀ s : Icc (-hMat 4 2) 0, 0 ≤ vecRep bioHneg Φ s 0 ∧ 0 ≤ vecRep bioHneg Φ s 1)
    (t : Ici (-hMat 4 2)) : 0 ≤ x t 0 ∧ 0 ≤ x t 1 := by
  let T : ℝ := max t.1 0
  obtain ⟨u, ⟨hu_sol, huI, hx_u, -⟩, -⟩ :=
    (isGlobalStemCellSolution_iff.mp hx).2.2.2 T (le_max_right _ _)
  have ht_m : t.1 ∈ Icc (-hMat 4 2) T := ⟨t.2, le_max_left _ _⟩
  exact (hx_u t.1 ht_m) ▸ stemCellSolution_nonneg bioHb μ (le_max_right _ _) hu_sol huI hΦ
    (fun z _ _ ↦ by rw [bioMaturationInflow_apply]; positivity) ⟨t.1, ht_m⟩

end GlobalExistence

/-! ### 3. Non-Emptiness of the Walther $C^1$ Solution Manifold -/

section WaltherSolutionManifold
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
local notation "BasicAssump" => IsBasicAssumptions I J x₁ x₂ b ε K q β d g

/-- Walther $C^1$ solution manifold $X = \{\Psi \in U \cap C^1 : \Psi'(0) = F(\Psi)\}$. -/
def WaltherSolutionManifold (h_basic : BasicAssump) (μ : ℝ) : Set (H1Vec (-hMat b K) 0) :=
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  {Ψ | Ψ ∈ matureCellDomain I hneg ∧ ∃ f : ℝ → Fin 2 → ℝ, ContDiffOn ℝ 1 f (Icc (-hMat b K) 0) ∧
    (∀ s : Icc (-hMat b K) 0, f s.1 = vecRep hneg Ψ s) ∧
    HasDerivWithinAt f (stemCellRHS h_basic μ Ψ) (Icc (-hMat b K) 0) 0}
theorem waltherSolutionManifold_def (h_basic : BasicAssump) (μ : ℝ) :
    WaltherSolutionManifold h_basic μ =
      let hneg := neg_lt_zero.mpr h_basic.pos_horizon
      {Ψ | Ψ ∈ matureCellDomain I hneg ∧ ∃ f : ℝ → Fin 2 → ℝ,
        ContDiffOn ℝ 1 f (Icc (-hMat b K) 0) ∧
        (∀ s : Icc (-hMat b K) 0, f s.1 = vecRep hneg Ψ s) ∧
        HasDerivWithinAt f (stemCellRHS h_basic μ Ψ) (Icc (-hMat b K) 0) 0} := by rfl
@[simp, grind =]
theorem mem_waltherSolutionManifold_iff {h_basic : BasicAssump} {μ : ℝ}
    {Ψ : H1Vec (-hMat b K) 0} :
    Ψ ∈ WaltherSolutionManifold h_basic μ ↔
      let hneg := neg_lt_zero.mpr h_basic.pos_horizon
      Ψ ∈ matureCellDomain I hneg ∧ ∃ f : ℝ → Fin 2 → ℝ, ContDiffOn ℝ 1 f (Icc (-hMat b K) 0) ∧
        (∀ s : Icc (-hMat b K) 0, f s.1 = vecRep hneg Ψ s) ∧
        HasDerivWithinAt f (stemCellRHS h_basic μ Ψ) (Icc (-hMat b K) 0) 0 := by rfl

/-- Every history segment $x_t$ at time $t \ge h$ of a global trajectory belongs to
`WaltherSolutionManifold`. -/
theorem historyH1VecSegment_mem_waltherSolutionManifold {h_basic : BasicAssump} {μ t : ℝ}
    {Φ : H1Vec (-hMat b K) 0} {x : Ici (-hMat b K) → Fin 2 → ℝ}
    (hx : IsGlobalStemCellSolution h_basic μ Φ x) (ht_h : hMat b K ≤ t) {u : H1Vec (-hMat b K) t}
    (huI : ∀ (r : ℝ) (hr : r ∈ Icc 0 t),
      histSeg u hr ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    (hx_u : ∀ (s : ℝ) (hs : s ∈ Icc (-hMat b K) t), x ⟨s, hs.1⟩ =
      vecRep ((neg_lt_zero.mpr h_basic.pos_horizon).trans_le (h_basic.pos_horizon.le.trans ht_h))
        u ⟨s, hs⟩)
    (hx_deriv : ∀ (r : ℝ) (hr : r ∈ Icc 0 t),
      HasDerivWithinAt (fun s ↦ x ⟨max s (-hMat b K), le_max_right _ _⟩)
        (stemCellRHS h_basic μ (histSeg u hr)) (Ici 0) r) :
    histSeg u (right_mem_Icc.mpr (h_basic.pos_horizon.le.trans ht_h)) ∈
      WaltherSolutionManifold h_basic μ := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  let ht_mem : t ∈ Icc 0 t := right_mem_Icc.mpr (h_basic.pos_horizon.le.trans ht_h)
  let f : ℝ → Fin 2 → ℝ := fun s ↦ x ⟨max (s + t) (-hMat b K), le_max_right _ _⟩
  have hmaps : MapsTo (· + t) (Icc (-hMat b K) 0) (Ici 0) :=
    fun s hs ↦ mem_Ici.mpr (by linarith [hs.1, ht_h])
  rw [mem_waltherSolutionManifold_iff]
  refine ⟨huI t ht_mem, f, (isGlobalStemCellSolution_iff.mp hx).2.1.comp
    (contDiff_id.add contDiff_const).contDiffOn hmaps, fun s ↦ ?_, ?_⟩
  · have hst_m : s.1 + t ∈ Icc (-hMat b K) t :=
      ⟨hneg.le.trans (by linarith [s.2.1, ht_h]), by linarith [s.2.2]⟩
    have hf_eq : f s.1 = x ⟨s.1 + t, hst_m.1⟩ := congrArg x (Subtype.ext (max_eq_left hst_m.1))
    rw [hf_eq, hx_u (s.1 + t) hst_m, ODE.intervalH1VecRepL_historyH1VecSegment]
  · rw [hasDerivWithinAt_pi]; intro i
    simpa only [Function.comp_def, mul_one] using HasDerivWithinAt.comp 0
      (by simpa only [zero_add] using hasDerivWithinAt_pi.mp (hx_deriv t ht_mem) i)
      (((hasDerivAt_id' 0).add_const t).hasDerivWithinAt) hmaps

/-- **Non-emptiness of the Walther $C^1$ solution manifold** for every $\mu \in \mathbb{R}$. -/
theorem waltherSolutionManifold_nonempty (h_global : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g)
    (h_further : IsGlobalFurtherAssumptions q β d g) (μ : ℝ) :
    (WaltherSolutionManifold h_global.isBasicAssumptions μ).Nonempty := by
  let hb0 := h_global.isBasicAssumptions
  obtain ⟨x, hx, -⟩ := existsUnique_global_stemCellSolution h_global h_further μ (Φ := 0)
    (ODE.hasBoundedWeakDerivVec_zero (α := 0) le_rfl (ι := Fin 2) (a := -hMat b K) (b := 0))
  obtain ⟨u, ⟨-, huI, hx_u, hx_deriv⟩, -⟩ :=
    (isGlobalStemCellSolution_iff.mp hx).2.2.2 (hMat b K) hb0.pos_horizon.le
  exact ⟨_, historyH1VecSegment_mem_waltherSolutionManifold hx le_rfl huI hx_u hx_deriv⟩

/-- Concrete non-emptiness of `WaltherSolutionManifold` for the Hill-type biological model. -/
theorem waltherSolutionManifold_bio_nonempty (μ : ℝ) :
    (WaltherSolutionManifold bioHb μ).Nonempty :=
  waltherSolutionManifold_nonempty isGlobalBasicAssumptions_bio isGlobalFurtherAssumptions_bio μ

end WaltherSolutionManifold
end Papers.arxiv_2406_06630
