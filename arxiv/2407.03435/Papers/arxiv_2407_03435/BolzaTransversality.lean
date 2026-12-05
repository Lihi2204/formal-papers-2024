module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Optimal synchronisation to a limit cycle", arXiv:2407.03435,
   https://arxiv.org/abs/2407.03435v2, DOI: https://doi.org/10.1063/5.0227287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03435.Defs
public import PaperLib.Analysis.Variational.EulerLagrange
public import PaperLib.Analysis.Variational.NullLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bolza Transversality, Constrained Euler–Lagrange Equations, and Legendre–Clebsch Condition

Formalization of Appendix A, Section 3.1,
and the variational / second-order part of Section 4.1 of
`arXiv:2407.03435` on `TauCeti`, `ODE.drivenLienardField`, and `Dynamics.pontryaginHamiltonian`.

## Main declarations

* `Papers.arxiv_2407_03435.bolzaFunctional`, `bolzaTargetVariation`,
  `transversality_orthogonality_of_localMin`, `transversality_curve_endpoint_of_localMin`,
  `transversality_limitCycle_endpoint`: Bolza cost functional and terminal transversality for both
  linear and curved target-manifold variations (Appendix A).
* `Papers.arxiv_2407_03435.augmentedLagrangian`, `IsConstrainedELSolution`,
  `IsConstrainedELSolution.momentum_one_eq`, `IsConstrainedELSolution.second_order_EL_lienard`:
  constrained phase-space Euler–Lagrange system and momentum elimination (Sections 3.1 and 4.1).
* `Papers.arxiv_2407_03435.controlHamiltonian`, `costateSecondDerivAffine`,
  `generalized_legendre_clebsch_iff`: control Hamiltonian, Pontryagin sign bridge, and generalized
  Legendre–Clebsch condition `h(x₁) ≥ 0`.

## Source correspondence

* `RPGyP24-Chaos-v2.tex` (`arXiv:2407.03435`):
  - Appendix A (`\label{app-transvers-cond}`, lines 660–708): `\eqref{eq:deltaS-v1}`,
    `\eqref{eq:transvers-cond}`, `\eqref{eq:extended-transvers}`.
  - Section 3.1 (`\label{sec:EL-equation}`, lines 261–320): `\eqref{eq:constrained-var-problem}`,
    `\eqref{eq:p1dot}`–`\eqref{eq:p20}`, `\eqref{eq:p1t}`, `\eqref{eq:E-L}`,
    `\eqref{eq:2nd-order-cond-min}`.
  - Section 4.1 (`\label{sec:lienard-eq}`, lines 520–560): `\eqref{eq:p1t-p2t-lienard}`,
    `\eqref{eq:EL_lienard}`, `\eqref{eq:hx1>0}`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2407_03435

/-! ### 1. Bolza Functional and Terminal Transversality (Appendix A) -/

section BolzaTransversality

/-- **Bolza cost functional** `S[u] = ∫_{t₀}^{t_f} L(t, u(t), u'(t)) dt + M(u(t_f))`
(`Appendix A`). -/
noncomputable def bolzaFunctional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E → ℝ) (M : E → ℝ) (u : ℝ → E) (t₀ tf : ℝ) : ℝ :=
  TauCeti.intervalAction L u t₀ tf + M (u tf)
@[simp, grind =] theorem bolzaFunctional_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℝ × E × E → ℝ) (M : E → ℝ) (u : ℝ → E) (t₀ tf : ℝ) :
    bolzaFunctional L M u t₀ tf = TauCeti.intervalAction L u t₀ tf + M (u tf) := by
  unfold bolzaFunctional; rfl
theorem bolzaFunctional_same {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E → ℝ) (M : E → ℝ) (u : ℝ → E) (t₀ : ℝ) :
    bolzaFunctional L M u t₀ t₀ = M (u t₀) := by
  rw [bolzaFunctional_apply, TauCeti.intervalAction_same, zero_add]

/-- One-parameter variation `v(s, t) = u(t) + ((t - t₀) / (t_f - t₀)) • (γ(t_lc + s) - u(t_f))`
fixing the initial endpoint `u(t₀)` while sliding the terminal endpoint along a curved target
`γ(t_lc + s) ∈ Set.range γ` (`Appendix A`, `g(x_f) = 0`). -/
noncomputable def bolzaTargetVariation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u γ : ℝ → E) (t₀ tf t_lc s t : ℝ) : E :=
  u t + ((t - t₀) / (tf - t₀)) • (γ (t_lc + s) - u tf)

theorem bolzaTargetVariation_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u γ : ℝ → E) (t₀ tf t_lc s t : ℝ) :
    bolzaTargetVariation u γ t₀ tf t_lc s t =
      u t + ((t - t₀) / (tf - t₀)) • (γ (t_lc + s) - u tf) := by
  unfold bolzaTargetVariation; rfl

@[simp, grind =]
theorem bolzaTargetVariation_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u γ : ℝ → E) (t₀ tf t_lc s t : ℝ) :
    bolzaTargetVariation u γ t₀ tf t_lc s t =
      u t + ((t - t₀) / (tf - t₀)) • (γ (t_lc + s) - u tf) := by
  unfold bolzaTargetVariation; rfl

/-- `bolzaTargetVariation` preserves the fixed initial state `u t₀` and lands on `γ (t_lc + s) ∈
Set.range γ` at `t = t_f`. -/
theorem bolzaTargetVariation_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u γ : ℝ → E} {t₀ tf t_lc : ℝ} (ht : t₀ < tf) (hutf : u tf = γ t_lc) (s : ℝ) :
    bolzaTargetVariation u γ t₀ tf t_lc 0 = u ∧
      bolzaTargetVariation u γ t₀ tf t_lc s t₀ = u t₀ ∧
      bolzaTargetVariation u γ t₀ tf t_lc s tf = γ (t_lc + s) ∧
      bolzaTargetVariation u γ t₀ tf t_lc s tf ∈ Set.range γ := by
  refine ⟨funext fun t ↦ by simp [bolzaTargetVariation_apply, hutf],
    by simp [bolzaTargetVariation_apply], ?_, ?_⟩
  · rw [bolzaTargetVariation_apply, div_self (sub_ne_zero.mpr ht.ne'), one_smul, add_sub_cancel]
  · rw [bolzaTargetVariation_apply, div_self (sub_ne_zero.mpr ht.ne'), one_smul, add_sub_cancel]
    exact ⟨t_lc + s, rfl⟩

section GenericBolza
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : ℝ × E × E → ℝ} {M : E → ℝ} {Gq Gv : ℝ × E × E → E} {gradM : E → E}
  {u η ζ : ℝ → E} {t₀ tf : ℝ}

/-- **First variation of the Bolza functional** at `s = 0` along `η`. -/
theorem hasDerivAt_bolzaFunctional (ht : t₀ < tf) (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc t₀ tf, ∀ q v : E, HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc t₀ tf)) (hη : ContDiffOn ℝ 1 η (Icc t₀ tf))
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc t₀ tf) t)) volume t₀ tf)
    (hM : HasFDerivAt M (innerSL ℝ (gradM (u tf))) (u tf)) :
    HasDerivAt (fun s : ℝ ↦ bolzaFunctional L M (fun t ↦ u t + s • η t) t₀ tf)
      (TauCeti.firstVariation Gq Gv u η t₀ tf + ⟪gradM (u tf), η tf⟫_ℝ) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ u tf + s • η tf) (η tf) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η tf)).const_add (u tf)
  have hterm : HasDerivAt (fun s : ℝ ↦ M (u tf + s • η tf)) ⟪gradM (u tf), η tf⟫_ℝ 0 := by
    simpa only [Function.comp_def, innerSL_apply_apply] using (by simpa only [zero_smul, add_zero]
      using hM : HasFDerivAt M (innerSL ℝ (gradM (u tf))) (u tf + (0 : ℝ) • η tf)).comp_hasDerivAt
      0 hline
  simp only [bolzaFunctional_apply]
  exact (TauCeti.hasDerivAt_intervalAction ht hGq hGv hL hu hη hLint).fun_add hterm

/-- Fixed-endpoint `C¹` local minima of `bolzaFunctional` have vanishing
`TauCeti.firstVariation`. -/
theorem firstVariation_eq_zero_of_isLocalMin_bolza (ht : t₀ < tf) (hGq : Continuous Gq)
    (hGv : Continuous Gv) (hL : ∀ t ∈ Icc t₀ tf, ∀ q v : E,
      HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc t₀ tf)) (hζ : ContDiffOn ℝ 1 ζ (Icc t₀ tf)) (hζf : ζ tf = 0)
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc t₀ tf) t)) volume t₀ tf)
    (hmin : IsLocalMin (fun s : ℝ ↦ bolzaFunctional L M (fun t ↦ u t + s • ζ t) t₀ tf) 0) :
    TauCeti.firstVariation Gq Gv u ζ t₀ tf = 0 := by
  refine TauCeti.firstVariation_eq_zero_of_isLocalMin ht hGq hGv hL hu hζ hLint ?_
  filter_upwards [hmin] with s hs
  simp only [bolzaFunctional_apply, hζf, smul_zero, add_zero] at hs; linarith

/-- **Boundary formula (`\eqref{eq:deltaS-v1}`) for stationary Bolza curves** with `η t₀ = 0`. -/
theorem firstVariation_bolza_eq_boundary_of_eulerLagrange [CompleteSpace E] (ht : t₀ < tf)
    (hGq : Continuous Gq) (hGv : Continuous Gv) (hL : ∀ t ∈ Icc t₀ tf, ∀ q v : E,
      HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc t₀ tf)) (hη : ContDiffOn ℝ 1 η (Icc t₀ tf)) (hη₀ : η t₀ = 0)
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc t₀ tf) t)) volume t₀ tf)
    (hM : HasFDerivAt M (innerSL ℝ (gradM (u tf))) (u tf))
    (hstat : ∀ ζ : ℝ → E, ContDiffOn ℝ 1 ζ (Icc t₀ tf) → ζ t₀ = 0 → ζ tf = 0 →
      TauCeti.firstVariation Gq Gv u ζ t₀ tf = 0) :
    HasDerivAt (fun s : ℝ ↦ bolzaFunctional L M (fun t ↦ u t + s • η t) t₀ tf)
      ⟪Gv (tf, u tf, derivWithin u (Icc t₀ tf) tf) + gradM (u tf), η tf⟫_ℝ 0 := by
  have hfv := TauCeti.firstVariation_eq_inner_sub_inner_of_eulerLagrange ht hGq hGv hu hstat hη
  rw [hη₀, inner_zero_right, sub_zero] at hfv
  exact (hasDerivAt_bolzaFunctional ht hGq hGv hL hu hη hLint hM).congr_deriv
    (by rw [hfv, inner_add_left])

/-- **General Bolza transversality orthogonality (`Appendix A`):**
`⟪p_f + gradM (u t_f), η t_f⟫_ℝ = 0`. -/
theorem transversality_orthogonality_of_localMin [CompleteSpace E] (ht : t₀ < tf)
    (hGq : Continuous Gq) (hGv : Continuous Gv) (hL : ∀ t ∈ Icc t₀ tf, ∀ q v : E,
      HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc t₀ tf)) (hη : ContDiffOn ℝ 1 η (Icc t₀ tf)) (hη₀ : η t₀ = 0)
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc t₀ tf) t)) volume t₀ tf)
    (hM : HasFDerivAt M (innerSL ℝ (gradM (u tf))) (u tf))
    (hstat : ∀ ζ : ℝ → E, ContDiffOn ℝ 1 ζ (Icc t₀ tf) → ζ t₀ = 0 → ζ tf = 0 →
      TauCeti.firstVariation Gq Gv u ζ t₀ tf = 0)
    (hmin : IsLocalMin (fun s : ℝ ↦ bolzaFunctional L M (fun t ↦ u t + s • η t) t₀ tf) 0) :
    ⟪Gv (tf, u tf, derivWithin u (Icc t₀ tf) tf) + gradM (u tf), η tf⟫_ℝ = 0 :=
  hmin.hasDerivAt_eq_zero
    (firstVariation_bolza_eq_boundary_of_eulerLagrange ht hGq hGv hL hu hη hη₀ hLint hM hstat)

/-- **Curved-target Bolza transversality (`Appendix A`):** if a stationary `C¹` curve `u` with
`u t_f = γ t_lc` locally minimizes `bolzaFunctional L M` along `bolzaTargetVariation u γ` for a
`C¹` target curve `γ`, then `p_f + gradM (u t_f)` is orthogonal to the target tangent `γ' t_lc`. -/
theorem transversality_curve_endpoint_of_localMin [CompleteSpace E] {γ γ' : ℝ → E} {t_lc : ℝ}
    (ht : t₀ < tf) (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc t₀ tf, ∀ q v : E,
      HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc t₀ tf)) (hγ' : Continuous γ')
    (hγ : ∀ r : ℝ, HasDerivAt γ (γ' r) r) (hutf : u tf = γ t_lc)
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc t₀ tf) t)) volume t₀ tf)
    (hM : HasFDerivAt M (innerSL ℝ (gradM (u tf))) (u tf))
    (hstat : ∀ ζ : ℝ → E, ContDiffOn ℝ 1 ζ (Icc t₀ tf) → ζ t₀ = 0 → ζ tf = 0 →
      TauCeti.firstVariation Gq Gv u ζ t₀ tf = 0)
    (hmin : IsLocalMin
      (fun s : ℝ ↦ bolzaFunctional L M (bolzaTargetVariation u γ t₀ tf t_lc s) t₀ tf) 0) :
    ⟪Gv (tf, u tf, derivWithin u (Icc t₀ tf) tf) + gradM (u tf), γ' t_lc⟫_ℝ = 0 := by
  have hu_diff := uniqueDiffOn_Icc ht
  have hsub_ne : tf - t₀ ≠ 0 := sub_ne_zero.mpr ht.ne'
  let φ : ℝ → ℝ := fun t ↦ (t - t₀) / (tf - t₀)
  let c : ℝ := (tf - t₀)⁻¹
  let w : ℝ → E := fun s ↦ γ (t_lc + s) - u tf
  let u' := derivWithin u (Icc t₀ tf)
  have hw0 : w 0 = 0 := by simp [w, hutf]
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ r).continuousAt
  have hw_cont : Continuous w :=
    (hγ_cont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hw_d : ∀ s : ℝ, HasDerivAt w (γ' (t_lc + s)) s := fun s ↦ by
    have hsh : HasDerivAt (fun r : ℝ ↦ t_lc + r) 1 s := (hasDerivAt_id' s).const_add t_lc
    simpa only [w, Function.comp_def, one_smul] using ((hγ (t_lc + s)).scomp s hsh).sub_const (u tf)
  have hφ_cd : ContDiffOn ℝ 1 φ (Icc t₀ tf) :=
    ((contDiffOn_id.sub contDiffOn_const).div_const (tf - t₀))
  have hφ_d : ∀ t : ℝ, HasDerivAt φ c t := fun t ↦
    (((hasDerivAt_id' t).sub_const t₀).div_const (tf - t₀)).congr_deriv (one_div _)
  have hv_cd : ∀ s : ℝ, ContDiffOn ℝ 1 (bolzaTargetVariation u γ t₀ tf t_lc s) (Icc t₀ tf) :=
    fun s ↦ (hu.add (hφ_cd.smul contDiffOn_const)).congr fun t _ ↦
      bolzaTargetVariation_apply u γ t₀ tf t_lc s t
  have hv_deriv : ∀ s : ℝ, ∀ t ∈ Icc t₀ tf,
      derivWithin (bolzaTargetVariation u γ t₀ tf t_lc s) (Icc t₀ tf) t = u' t + c • w s :=
    fun s t htm ↦ by
      have hd1 := (hu.differentiableOn one_ne_zero t htm).hasDerivWithinAt
      have hd2 := ((hφ_d t).smul_const (w s)).hasDerivWithinAt (s := Icc t₀ tf)
      exact ((hd1.fun_add hd2).congr (fun r _ ↦ bolzaTargetVariation_apply u γ t₀ tf t_lc s r)
        (bolzaTargetVariation_apply u γ t₀ tf t_lc s t)).derivWithin (hu_diff t htm)
  let F : ℝ → ℝ → ℝ := fun s t ↦ L (t, u t + φ t • w s, u' t + c • w s)
  let F' : ℝ → ℝ → ℝ := fun s t ↦
    ⟪Gq (t, u t + φ t • w s, u' t + c • w s), φ t • γ' (t_lc + s)⟫_ℝ +
      ⟪Gv (t, u t + φ t • w s, u' t + c • w s), c • γ' (t_lc + s)⟫_ℝ
  have hF'_cont : ContinuousOn F'.uncurry (Icc (-1 : ℝ) 1 ×ˢ Icc t₀ tf) := by
    have hsnd : MapsTo Prod.snd (Icc (-1 : ℝ) 1 ×ˢ Icc t₀ tf) (Icc t₀ tf) := fun _ hp ↦ hp.2
    have hu_p := hu.continuousOn.comp continuousOn_snd hsnd
    have hu'_p := (hu.continuousOn_derivWithin hu_diff le_rfl).comp continuousOn_snd hsnd
    have hφ_p := hφ_cd.continuousOn.comp continuousOn_snd hsnd
    have hw_p : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Icc (-1 : ℝ) 1 ×ˢ Icc t₀ tf) :=
      (hw_cont.comp continuous_fst).continuousOn
    have hγ'_p : ContinuousOn (fun p : ℝ × ℝ ↦ γ' (t_lc + p.1)) (Icc (-1 : ℝ) 1 ×ˢ Icc t₀ tf) :=
      (hγ'.comp (continuous_const.add continuous_fst)).continuousOn
    have hjet : ContinuousOn (fun p : ℝ × ℝ ↦
        (p.2, u p.2 + φ p.2 • w p.1, u' p.2 + c • w p.1)) (Icc (-1 : ℝ) 1 ×ˢ Icc t₀ tf) :=
      continuousOn_snd.prodMk ((hu_p.add (hφ_p.smul hw_p)).prodMk
        (hu'_p.add (continuousOn_const.smul hw_p)))
    exact ((hGq.comp_continuousOn hjet).inner (hφ_p.smul hγ'_p)).add
      ((hGv.comp_continuousOn hjet).inner (continuousOn_const.smul hγ'_p))
  obtain ⟨B_M, hBM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  have hFs_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) (volume.restrict (uIoc t₀ tf)) := fun s ↦ by
    have hs := (TauCeti.intervalIntegrable_lagrangian_iff ht hGq hGv hL (hv_cd s)).2
      ((TauCeti.intervalIntegrable_lagrangian_iff ht hGq hGv hL hu).1 hLint)
    have hs' : IntervalIntegrable (F s) volume t₀ tf := hs.congr fun t htm ↦ by
      rw [uIoc_of_le ht.le] at htm
      simp only [F, bolzaTargetVariation_apply, hv_deriv s t (Ioc_subset_Icc_self htm), φ, w]
    simpa only [uIoc_of_le ht.le] using hs'.1.aestronglyMeasurable
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (uIoc t₀ tf)) := by
    have hF'0_int : IntervalIntegrable (F' 0) volume t₀ tf :=
      (hF'_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        fun _ htm ↦ ⟨⟨by norm_num, by norm_num⟩, htm⟩).intervalIntegrable_of_Icc ht.le
    simpa only [uIoc_of_le ht.le] using hF'0_int.1.aestronglyMeasurable
  have hF_d : ∀ t ∈ Icc t₀ tf, ∀ s : ℝ, HasDerivAt (fun r ↦ F r t) (F' s t) s := fun t htm s ↦ by
    let P : E →L[ℝ] E × E :=
      (φ t • ContinuousLinearMap.id ℝ E).prod (c • ContinuousLinearMap.id ℝ E)
    let g : ℝ → E × E := fun r ↦ (u t + φ t • w r, u' t + c • w r)
    have hpair : HasDerivAt g (φ t • γ' (t_lc + s), c • γ' (t_lc + s)) s :=
      (P.hasFDerivAt.comp_hasDerivAt s (hw_d s)).const_add (u t, u' t)
    have hLs : HasFDerivAt (fun p : E × E ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, u t + φ t • w s, u' t + c • w s))).coprod
          (innerSL ℝ (Gv (t, u t + φ t • w s, u' t + c • w s)))) (g s) :=
      hL t htm (u t + φ t • w s) (u' t + c • w s)
    change HasDerivAt ((fun p : E × E ↦ L (t, p.1, p.2)) ∘ g) (F' s t) s
    exact (hLs.comp_hasDerivAt s hpair).congr_deriv
      (by simp only [F', coprod_apply, innerSL_apply_apply])
  have hact_d := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Icc (-1 : ℝ) 1) (bound := fun _ ↦ B_M)
    (Icc_mem_nhds (by norm_num) (by norm_num)) (Eventually.of_forall hFs_meas)
    (by simpa [F, u', hw0] using hLint) hF'0_meas (Eventually.of_forall fun t htm s hs ↦ by
      rw [uIoc_of_le ht.le] at htm
      exact hBM (mem_image_of_mem (fun x : ℝ × ℝ ↦ ‖F'.uncurry x‖)
        (mk_mem_prod hs (Ioc_subset_Icc_self htm)))) intervalIntegrable_const
    (Eventually.of_forall fun t htm s _ ↦ by
      rw [uIoc_of_le ht.le] at htm; exact hF_d t (Ioc_subset_Icc_self htm) s)).2
  let η₀ : ℝ → E := fun t ↦ φ t • γ' t_lc
  have hη₀_cd : ContDiffOn ℝ 1 η₀ (Icc t₀ tf) := hφ_cd.smul contDiffOn_const
  have hη₀_deriv : ∀ t ∈ Icc t₀ tf, derivWithin η₀ (Icc t₀ tf) t = c • γ' t_lc := fun t htm ↦
    (((hφ_d t).smul_const (γ' t_lc)).hasDerivWithinAt).derivWithin (hu_diff t htm)
  have hfv_eq : (∫ t in t₀..tf, F' 0 t) =
      ⟪Gv (tf, u tf, derivWithin u (Icc t₀ tf) tf), γ' t_lc⟫_ℝ := by
    have h1 : (∫ t in t₀..tf, F' 0 t) = TauCeti.firstVariation Gq Gv u η₀ t₀ tf := by
      rw [TauCeti.firstVariation_def]
      refine intervalIntegral.integral_congr fun t htm ↦ ?_
      rw [uIcc_of_le ht.le] at htm
      simp only [F', hw0, smul_zero, add_zero, η₀, hη₀_deriv t htm, u']
    have h2 := TauCeti.firstVariation_eq_inner_sub_inner_of_eulerLagrange ht hGq hGv hu hstat hη₀_cd
    have hη_init : η₀ t₀ = 0 := by simp [η₀, φ]
    have hη_term : η₀ tf = γ' t_lc := by simp [η₀, φ, div_self hsub_ne]
    rw [hη_init, hη_term, inner_zero_right, sub_zero] at h2
    exact h1.trans h2
  have hact_eq : (fun s : ℝ ↦ ∫ t in t₀..tf, F s t) =
      fun s : ℝ ↦ TauCeti.intervalAction L (bolzaTargetVariation u γ t₀ tf t_lc s) t₀ tf := by
    funext s
    rw [TauCeti.intervalAction_def]
    refine intervalIntegral.integral_congr fun t htm ↦ ?_
    rw [uIcc_of_le ht.le] at htm
    simp only [F, bolzaTargetVariation_apply, hv_deriv s t htm, φ, w]
  rw [hact_eq, hfv_eq] at hact_d
  have hterm_d : HasDerivAt (fun s : ℝ ↦ M (bolzaTargetVariation u γ t₀ tf t_lc s tf))
      ⟪gradM (u tf), γ' t_lc⟫_ℝ 0 := by
    have h_eq : (fun s : ℝ ↦ M (bolzaTargetVariation u γ t₀ tf t_lc s tf)) =
        fun s : ℝ ↦ M (γ (t_lc + s)) := funext fun s ↦ by
      rw [(bolzaTargetVariation_endpoints ht hutf s).2.2.1]
    rw [h_eq]
    have hγ0 : HasDerivAt (fun s : ℝ ↦ γ (t_lc + s)) (γ' t_lc) 0 := by
      have hsh : HasDerivAt (fun r : ℝ ↦ t_lc + r) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t_lc
      simpa only [Function.comp_def, add_zero, one_smul] using (hγ (t_lc + 0)).scomp 0 hsh
    have hM' : HasFDerivAt M (innerSL ℝ (gradM (u tf))) (γ (t_lc + 0)) := by
      simpa only [add_zero, ← hutf] using hM
    simpa only [Function.comp_def, innerSL_apply_apply] using hM'.comp_hasDerivAt 0 hγ0
  have hbolza_d : HasDerivAt
      (fun s : ℝ ↦ bolzaFunctional L M (bolzaTargetVariation u γ t₀ tf t_lc s) t₀ tf)
      ⟪Gv (tf, u tf, derivWithin u (Icc t₀ tf) tf) + gradM (u tf), γ' t_lc⟫_ℝ 0 := by
    simp only [bolzaFunctional_apply]
    exact (hact_d.fun_add hterm_d).congr_deriv (inner_add_left _ _ _).symm
  exact hmin.hasDerivAt_eq_zero hbolza_d
end GenericBolza

/-- Fréchet derivative of `lienardTotalEnergy V` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_lienardTotalEnergy {V : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hV : HasDerivAt V (deriv V (x 0)) (x 0)) :
    HasFDerivAt (lienardTotalEnergy V) (innerSL ℝ (ODE.vec2 (deriv V (x 0)) (x 1))) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ V (y 0)) (deriv V (x 0) • p₀) x := by
    simpa [Function.comp_def, p₀] using hV.comp_hasFDerivAt x p₀.hasFDerivAt
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2 / 2) (x 1 • p₁) x := by
    simpa [Function.comp_def, p₁] using (((hasDerivAt_pow 2 (x 1)).div_const 2).congr_deriv
      (by ring)).comp_hasFDerivAt x p₁.hasFDerivAt
  rw [show lienardTotalEnergy V = fun y ↦ V (y 0) + y 1 ^ 2 / 2 from
    funext (lienardTotalEnergy_apply V)]
  exact (hd0.add hd1).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp [innerSL_apply_apply, ODE.inner_vec2, p₀, p₁])

section PlanarBolza
variable {L : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ}
  {Gq Gv : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {u η : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ tf : ℝ}

/-- **Transversality condition for non-conservative work (`\eqref{eq:transvers-cond}`, `M = 0`):**
`⟪p_f, δx_f⟫_ℝ = 0`. -/
theorem transversality_nc_work (ht : t₀ < tf) (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc t₀ tf, ∀ q v : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc t₀ tf)) (hη : ContDiffOn ℝ 1 η (Icc t₀ tf)) (hη₀ : η t₀ = 0)
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc t₀ tf) t)) volume t₀ tf)
    (hstat : ∀ ζ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 ζ (Icc t₀ tf) →
      ζ t₀ = 0 → ζ tf = 0 → TauCeti.firstVariation Gq Gv u ζ t₀ tf = 0)
    (hmin : IsLocalMin
      (fun s : ℝ ↦ TauCeti.intervalAction L (fun t ↦ u t + s • η t) t₀ tf) 0) :
    ⟪Gv (tf, u tf, derivWithin u (Icc t₀ tf) tf), η tf⟫_ℝ = 0 := by
  simpa only [add_zero] using transversality_orthogonality_of_localMin (gradM := fun _ ↦ 0)
    ht hGq hGv hL hu hη hη₀ hLint ((hasFDerivAt_const (0 : ℝ) (u tf)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)) hstat
    (by simpa only [bolzaFunctional_apply, add_zero] using hmin : IsLocalMin (fun s : ℝ ↦
      bolzaFunctional L (fun _ ↦ (0 : ℝ)) (fun t ↦ u t + s • η t) t₀ tf) 0)

/-- **Modified transversality condition for total work (`\eqref{eq:extended-transvers}`,
`M = lienardTotalEnergy V`):** `⟪p_f + ODE.vec2 (deriv V (u t_f 0)) (u t_f 1), δx_f⟫_ℝ = 0`. -/
theorem transversality_total_work {V : ℝ → ℝ} (ht : t₀ < tf) (hGq : Continuous Gq)
    (hGv : Continuous Gv) (hL : ∀ t ∈ Icc t₀ tf, ∀ q v : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc t₀ tf)) (hη : ContDiffOn ℝ 1 η (Icc t₀ tf)) (hη₀ : η t₀ = 0)
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc t₀ tf) t)) volume t₀ tf)
    (hV : HasDerivAt V (deriv V (u tf 0)) (u tf 0))
    (hstat : ∀ ζ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 ζ (Icc t₀ tf) →
      ζ t₀ = 0 → ζ tf = 0 → TauCeti.firstVariation Gq Gv u ζ t₀ tf = 0)
    (hmin : IsLocalMin
      (fun s : ℝ ↦ bolzaFunctional L (lienardTotalEnergy V) (fun t ↦ u t + s • η t) t₀ tf) 0) :
    ⟪Gv (tf, u tf, derivWithin u (Icc t₀ tf) tf) +
      ODE.vec2 (deriv V (u tf 0)) (u tf 1), η tf⟫_ℝ = 0 :=
  transversality_orthogonality_of_localMin (gradM := fun x ↦ ODE.vec2 (deriv V (x 0)) (x 1))
    ht hGq hGv hL hu hη hη₀ hLint (hasFDerivAt_lienardTotalEnergy hV) hstat hmin

/-- **Curved limit-cycle Bolza transversality (`Appendix A` + `\eqref{eq:deltaxf-tangent}`):**
when the terminal curve is an autonomous `IsLienardLimitCycle μ h V γ T`, optimality along
`bolzaTargetVariation u γ` yields orthogonality against `ODE.classicalLienardField μ h V (γ t_lc)`.
-/
theorem transversality_limitCycle_endpoint {μ : ℝ} {h V : ℝ → ℝ} {M : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradM : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T t_lc : ℝ}
    (ht : t₀ < tf) (hh : Continuous h) (hV_cd : ContDiff ℝ 1 V)
    (hγ : IsLienardLimitCycle μ h V γ T) (hutf : u tf = γ t_lc)
    (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hL : ∀ t ∈ Icc t₀ tf, ∀ q v : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v))
    (hu : ContDiffOn ℝ 1 u (Icc t₀ tf))
    (hLint : IntervalIntegrable (fun t ↦ L (t, u t, derivWithin u (Icc t₀ tf) t)) volume t₀ tf)
    (hM : HasFDerivAt M (innerSL ℝ (gradM (u tf))) (u tf))
    (hstat : ∀ ζ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 ζ (Icc t₀ tf) →
      ζ t₀ = 0 → ζ tf = 0 → TauCeti.firstVariation Gq Gv u ζ t₀ tf = 0)
    (hmin : IsLocalMin
      (fun s : ℝ ↦ bolzaFunctional L M (bolzaTargetVariation u γ t₀ tf t_lc s) t₀ tf) 0) :
    ⟪Gv (tf, u tf, derivWithin u (Icc t₀ tf) tf) + gradM (u tf),
      ODE.classicalLienardField μ h V (γ t_lc)⟫_ℝ = 0 := by
  have hγ_d : ∀ r : ℝ, HasDerivAt γ (ODE.classicalLienardField μ h V (γ r)) r :=
    (isLienardLimitCycle_iff.mp hγ).2.2.2
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ_d r).continuousAt
  have hfield_cont : Continuous (fun r : ℝ ↦ ODE.classicalLienardField μ h V (γ r)) := by
    rw [ODE.continuous_iff_coord]
    have hc := ODE.continuous_iff_coord.mp hγ_cont
    simp only [ODE.lienardField_zero_coord, ODE.lienardField_one_coord]
    exact ⟨hc.2, (((continuous_const.mul (hh.comp hc.1)).mul hc.2).sub
      (hV_cd.continuous_deriv_one.comp hc.1))⟩
  exact transversality_curve_endpoint_of_localMin (gradM := gradM) (γ := γ)
    (γ' := fun r ↦ ODE.classicalLienardField μ h V (γ r)) ht hGq hGv hL hu hfield_cont hγ_d hutf
    hLint hM hstat hmin
end PlanarBolza

end BolzaTransversality

/-! ### 2. Constrained Euler–Lagrange Equations (Sections 3.1 and 4.1) -/

section ConstrainedEulerLagrange

/-- Augmented Lagrangian `L*(x, x', p, F)` (`\eqref{eq:constrained-var-problem}`–
`\eqref{eq:p20}`). -/
noncomputable def augmentedLagrangian (μ : ℝ) (h V : ℝ → ℝ) (q v : Fin 5 → ℝ) : ℝ :=
  μ * h (q 0) * q 1 ^ 2 + q 2 * (v 0 - q 1) +
    q 3 * (v 1 - (-μ * h (q 0) * q 1 - deriv V (q 0) + q 4))
@[simp, grind =] theorem augmentedLagrangian_apply (μ : ℝ) (h V : ℝ → ℝ) (q v : Fin 5 → ℝ) :
    augmentedLagrangian μ h V q v = μ * h (q 0) * q 1 ^ 2 + q 2 * (v 0 - q 1) +
      q 3 * (v 1 - (-μ * h (q 0) * q 1 - deriv V (q 0) + q 4)) := by
  unfold augmentedLagrangian; rfl

/-- Five-dimensional augmented trajectory `u(t) = (x₁(t), x₂(t), p₁(t), p₂(t), F(t))`. -/
def augmentedState (x₁ x₂ p₁ p₂ F : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![x₁ t, x₂ t, p₁ t, p₂ t, F t]
theorem augmentedState_def (x₁ x₂ p₁ p₂ F : ℝ → ℝ) (t : ℝ) :
    augmentedState x₁ x₂ p₁ p₂ F t = WithLp.toLp 2 ![x₁ t, x₂ t, p₁ t, p₂ t, F t] := by
  unfold augmentedState; rfl
@[simp, grind =] theorem augmentedState_apply (x₁ x₂ p₁ p₂ F : ℝ → ℝ) (t : ℝ) (i : Fin 5) :
    augmentedState x₁ x₂ p₁ p₂ F t i = ![x₁ t, x₂ t, p₁ t, p₂ t, F t] i := by
  unfold augmentedState; rfl

private lemma fin5_toLp_ext_iff {a b : EuclideanSpace ℝ (Fin 5)} :
    a = b ↔ a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 :=
  ⟨by rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
private lemma inner_fin5 (a b : EuclideanSpace ℝ (Fin 5)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_five]; ring
private lemma continuous_eucl5_iff {X : Type*} [TopologicalSpace X]
    {γ : X → EuclideanSpace ℝ (Fin 5)} :
    Continuous γ ↔ ∀ i : Fin 5, Continuous (fun t ↦ γ t i) :=
  ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) i).continuous.comp h,
   fun h ↦ (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp (continuous_pi h)⟩
private lemma contDiffOn_eucl5_iff {n : WithTop ℕ∞} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {s : Set ℝ} : ContDiffOn ℝ n γ s ↔ ∀ i : Fin 5, ContDiffOn ℝ n (fun t ↦ γ t i) s :=
  ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) i).contDiff.comp_contDiffOn h,
   fun h ↦ (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr h)⟩
private lemma hasDerivAt_eucl5_iff {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {v : EuclideanSpace ℝ (Fin 5)} {t : ℝ} :
    HasDerivAt γ v t ↔ ∀ i : Fin 5, HasDerivAt (fun s ↦ γ s i) (v i) t :=
  ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) i).hasFDerivAt.comp_hasDerivAt t h,
   fun h ↦ (((EuclideanSpace.equiv (Fin 5) ℝ).symm.hasFDerivAt.comp t
     (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt)).hasDerivAt).congr_deriv (by ext i; simp)⟩
private lemma continuous_snd_fst (i : Fin 5) : Continuous
    (fun z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦ z.2.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) i).continuous.comp continuous_snd.fst
private lemma continuous_snd_snd (i : Fin 5) : Continuous
    (fun z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦ z.2.2 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) i).continuous.comp continuous_snd.snd

/-- `ContDiffOn` characterization of `augmentedState` in terms of its five scalar components. -/
theorem contDiffOn_augmentedState_iff {n : WithTop ℕ∞} {x₁ x₂ p₁ p₂ F : ℝ → ℝ} {s : Set ℝ} :
    ContDiffOn ℝ n (augmentedState x₁ x₂ p₁ p₂ F) s ↔
      ContDiffOn ℝ n x₁ s ∧ ContDiffOn ℝ n x₂ s ∧ ContDiffOn ℝ n p₁ s ∧
        ContDiffOn ℝ n p₂ s ∧ ContDiffOn ℝ n F s := by
  rw [contDiffOn_eucl5_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Fin.isValue, augmentedState_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; tauto

/-- Five-dimensional Lagrangian adapter for `augmentedLagrangian`. -/
noncomputable def augmentedLagrangian5D (μ : ℝ) (h V : ℝ → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ :=
  augmentedLagrangian μ h V z.2.1 z.2.2
@[simp, grind =] theorem augmentedLagrangian5D_apply (μ : ℝ) (h V : ℝ → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) :
    augmentedLagrangian5D μ h V z = augmentedLagrangian μ h V z.2.1 z.2.2 := by
  unfold augmentedLagrangian5D; rfl

/-- State partial gradient `∇_q L*` in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def augmentedGradQ (μ : ℝ) (h V : ℝ → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![μ * deriv h (z.2.1 0) * z.2.1 1 ^ 2 + z.2.1 3 * (μ * deriv h (z.2.1 0) *
    z.2.1 1 + deriv (deriv V) (z.2.1 0)), 2 * μ * h (z.2.1 0) * z.2.1 1 - z.2.1 2 +
    μ * z.2.1 3 * h (z.2.1 0), z.2.2 0 - z.2.1 1, z.2.2 1 - (-μ * h (z.2.1 0) * z.2.1 1 -
    deriv V (z.2.1 0) + z.2.1 4), -z.2.1 3]
theorem augmentedGradQ_def (μ : ℝ) (h V : ℝ → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) :
    augmentedGradQ μ h V z = WithLp.toLp 2 ![μ * deriv h (z.2.1 0) * z.2.1 1 ^ 2 + z.2.1 3 *
      (μ * deriv h (z.2.1 0) * z.2.1 1 + deriv (deriv V) (z.2.1 0)), 2 * μ * h (z.2.1 0) *
      z.2.1 1 - z.2.1 2 + μ * z.2.1 3 * h (z.2.1 0), z.2.2 0 - z.2.1 1, z.2.2 1 -
      (-μ * h (z.2.1 0) * z.2.1 1 - deriv V (z.2.1 0) + z.2.1 4), -z.2.1 3] := by
  unfold augmentedGradQ; rfl
@[simp, grind =] theorem augmentedGradQ_apply (μ : ℝ) (h V : ℝ → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    augmentedGradQ μ h V z i = ![μ * deriv h (z.2.1 0) * z.2.1 1 ^ 2 + z.2.1 3 * (μ * deriv h
      (z.2.1 0) * z.2.1 1 + deriv (deriv V) (z.2.1 0)), 2 * μ * h (z.2.1 0) * z.2.1 1 - z.2.1 2 +
      μ * z.2.1 3 * h (z.2.1 0), z.2.2 0 - z.2.1 1, z.2.2 1 - (-μ * h (z.2.1 0) * z.2.1 1 -
      deriv V (z.2.1 0) + z.2.1 4), -z.2.1 3] i := by unfold augmentedGradQ; rfl

/-- Velocity partial gradient `∇_v L* = (p₁, p₂, 0, 0, 0)` in `EuclideanSpace ℝ (Fin 5)`. -/
def augmentedGradV (z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![z.2.1 2, z.2.1 3, 0, 0, 0]
theorem augmentedGradV_def (z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) :
    augmentedGradV z = WithLp.toLp 2 ![z.2.1 2, z.2.1 3, 0, 0, 0] := by unfold augmentedGradV; rfl
@[simp, grind =] theorem augmentedGradV_apply
    (z : ℝ × EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    augmentedGradV z i = ![z.2.1 2, z.2.1 3, 0, 0, 0] i := by unfold augmentedGradV; rfl

private lemma continuous_augmentedGradQ {μ : ℝ} {h V : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hV : ContDiff ℝ 2 V) : Continuous (augmentedGradQ μ h V) := by
  let c1 := continuous_snd_fst; let c2 := continuous_snd_snd
  have hdh := hh.continuous_deriv_one; have hdV := (hV.of_le one_le_two).continuous_deriv_one
  have hddV := (contDiff_succ_iff_deriv.mp hV).2.2.continuous_deriv_one
  rw [continuous_eucl5_iff]; intro i; fin_cases i <;> simp only [augmentedGradQ_apply]
  · exact ((continuous_const.mul (hdh.comp (c1 0))).mul ((c1 1).pow 2)).add ((c1 3).mul
      (((continuous_const.mul (hdh.comp (c1 0))).mul (c1 1)).add (hddV.comp (c1 0))))
  · exact (((continuous_const.mul (hh.continuous.comp (c1 0))).mul (c1 1)).sub (c1 2)).add
      ((continuous_const.mul (c1 3)).mul (hh.continuous.comp (c1 0)))
  · exact (c2 0).sub (c1 1)
  · exact (c2 1).sub ((((continuous_const.mul (hh.continuous.comp (c1 0))).mul (c1 1)).sub
      (hdV.comp (c1 0))).add (c1 4))
  · exact (c1 3).neg

private lemma continuous_augmentedGradV : Continuous augmentedGradV := by
  rw [continuous_eucl5_iff]; intro i; fin_cases i <;> simp only [augmentedGradV_apply]
  exacts [continuous_snd_fst 2, continuous_snd_fst 3, continuous_const, continuous_const,
    continuous_const]

private lemma hasFDerivAt_augmentedLagrangian5D {μ : ℝ} {h V : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hV : ContDiff ℝ 2 V) (t : ℝ) (q v : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦
        augmentedLagrangian5D μ h V (t, p.1, p.2))
      ((innerSL ℝ (augmentedGradQ μ h V (t, q, v))).coprod
        (innerSL ℝ (augmentedGradV (t, q, v)))) (q, v) := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5)
  let pq i := (P i).comp (fst ℝ (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)))
  let pv i := (P i).comp (snd ℝ (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)))
  have hq : ∀ i, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦
      p.1 i) (pq i) (q, v) := fun i ↦ (pq i).hasFDerivAt
  have hv : ∀ i, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦
      p.2 i) (pv i) (q, v) := fun i ↦ (pv i).hasFDerivAt
  have hdh : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦
      h (p.1 0)) (deriv h (q 0) • pq 0) (q, v) := by
    simpa only [Function.comp_def] using
      (hh.differentiable one_ne_zero (q 0)).hasDerivAt.comp_hasFDerivAt (q, v) (hq 0)
  have hdV : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦
      deriv V (p.1 0)) (deriv (deriv V) (q 0) • pq 0) (q, v) := by
    simpa only [Function.comp_def] using ((contDiff_succ_iff_deriv.mp hV).2.2.differentiable
      one_ne_zero (q 0)).hasDerivAt.comp_hasFDerivAt (q, v) (hq 0)
  simp only [augmentedLagrangian5D_apply, augmentedLagrangian_apply]
  exact ((((hdh.const_mul μ).mul ((hq 1).pow 2)).add ((hq 2).mul ((hv 0).sub (hq 1)))).add
    ((hq 3).mul ((hv 1).sub ((((hdh.const_mul (-μ)).mul (hq 1)).sub hdV).add
      (hq 4))))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp [innerSL_apply_apply, inner_fin5, pq, pv, P]; ring)

/-- Directional derivative of the 5D augmented action `TauCeti.intervalAction`. -/
theorem hasDerivAt_intervalAction_augmentedLagrangian5D {μ : ℝ} {h V : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hV : ContDiff ℝ 2 V) {u η : ℝ → EuclideanSpace ℝ (Fin 5)}
    {t₀ tf : ℝ} (ht : t₀ < tf) (hu : ContDiffOn ℝ 1 u (Icc t₀ tf))
    (hη : ContDiffOn ℝ 1 η (Icc t₀ tf)) :
    HasDerivAt (fun s : ℝ ↦ TauCeti.intervalAction (augmentedLagrangian5D μ h V)
        (fun t ↦ u t + s • η t) t₀ tf)
      (TauCeti.firstVariation (augmentedGradQ μ h V) augmentedGradV u η t₀ tf) 0 := by
  let c1 := continuous_snd_fst; let c2 := continuous_snd_snd
  have hLcont : Continuous (fun z ↦ augmentedLagrangian5D μ h V z) := by
    simp only [augmentedLagrangian5D_apply, augmentedLagrangian_apply]
    exact (((continuous_const.mul (hh.continuous.comp (c1 0))).mul ((c1 1).pow 2)).add
      ((c1 2).mul ((c2 0).sub (c1 1)))).add ((c1 3).mul ((c2 1).sub
        ((((continuous_const.mul (hh.continuous.comp (c1 0))).mul (c1 1)).sub
          ((hV.of_le one_le_two).continuous_deriv_one.comp (c1 0))).add (c1 4))))
  exact TauCeti.hasDerivAt_intervalAction_of_continuous ht hLcont (continuous_augmentedGradQ hh hV)
    continuous_augmentedGradV (fun _ _ q v ↦ hasFDerivAt_augmentedLagrangian5D hh hV _ q v) hu hη

/-- **Constrained Euler–Lagrange equations** (`\eqref{eq:p1dot}`–`\eqref{eq:p20}`, generalized to
Liénard damping `h` and potential `V`) on `(t₀, t_f)`. -/
def IsConstrainedELSolution (μ : ℝ) (h V : ℝ → ℝ) (t₀ tf : ℝ) (x₁ x₂ p₁ p₂ F : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo t₀ tf,
    HasDerivAt p₁ (μ * deriv h (x₁ t) * x₂ t ^ 2 +
      p₂ t * (μ * deriv h (x₁ t) * x₂ t + deriv (deriv V) (x₁ t))) t ∧
    HasDerivAt p₂ (2 * μ * h (x₁ t) * x₂ t - p₁ t + μ * p₂ t * h (x₁ t)) t ∧
    HasDerivAt x₁ (x₂ t) t ∧
    HasDerivAt x₂ (-μ * h (x₁ t) * x₂ t - deriv V (x₁ t) + F t) t ∧ p₂ t = 0
@[simp, grind =] theorem isConstrainedELSolution_iff {μ : ℝ} {h V : ℝ → ℝ} {t₀ tf : ℝ}
    {x₁ x₂ p₁ p₂ F : ℝ → ℝ} :
    IsConstrainedELSolution μ h V t₀ tf x₁ x₂ p₁ p₂ F ↔ ∀ t ∈ Ioo t₀ tf,
      HasDerivAt p₁ (μ * deriv h (x₁ t) * x₂ t ^ 2 + p₂ t * (μ * deriv h (x₁ t) * x₂ t +
        deriv (deriv V) (x₁ t))) t ∧ HasDerivAt p₂ (2 * μ * h (x₁ t) * x₂ t - p₁ t +
        μ * p₂ t * h (x₁ t)) t ∧ HasDerivAt x₁ (x₂ t) t ∧ HasDerivAt x₂ (-μ * h (x₁ t) *
        x₂ t - deriv V (x₁ t) + F t) t ∧ p₂ t = 0 := by
  unfold IsConstrainedELSolution; exact Iff.rfl

private lemma deriv_augmentedGradV_eq_of_contDiffOn {x₁ x₂ p₁ p₂ F : ℝ → ℝ} {t₀ tf t : ℝ}
    (hp₁ : ContDiffOn ℝ 1 p₁ (Icc t₀ tf)) (hp₂ : ContDiffOn ℝ 1 p₂ (Icc t₀ tf))
    (ht : t ∈ Ioo t₀ tf) :
    derivWithin (fun s ↦ augmentedGradV (s, augmentedState x₁ x₂ p₁ p₂ F s,
        derivWithin (augmentedState x₁ x₂ p₁ p₂ F) (Icc t₀ tf) s)) (Icc t₀ tf) t =
      WithLp.toLp 2 ![deriv p₁ t, deriv p₂ t, 0, 0, 0] := by
  have hd {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc t₀ tf)) : HasDerivAt f (deriv f t) t :=
    ((hf.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt.hasDerivAt
  rw [show (fun s ↦ augmentedGradV (s, augmentedState x₁ x₂ p₁ p₂ F s,
      derivWithin (augmentedState x₁ x₂ p₁ p₂ F) (Icc t₀ tf) s)) =
      fun s ↦ WithLp.toLp 2 ![p₁ s, p₂ s, 0, 0, 0] from
    funext fun _ ↦ by rw [fin5_toLp_ext_iff]; simp]
  have hγ : HasDerivAt (fun s ↦ WithLp.toLp 2 ![p₁ s, p₂ s, 0, 0, 0])
      (WithLp.toLp 2 ![deriv p₁ t, deriv p₂ t, 0, 0, 0]) t := by
    rw [hasDerivAt_eucl5_iff]; intro i; fin_cases i <;> [exact hd hp₁; exact hd hp₂;
      exact hasDerivAt_const t 0; exact hasDerivAt_const t 0; exact hasDerivAt_const t 0]
  exact hγ.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (ht.1.trans ht.2) t
    (Ioo_subset_Icc_self ht))

private lemma derivWithin_augmentedState_coord {x₁ x₂ p₁ p₂ F : ℝ → ℝ} {t₀ tf t : ℝ}
    (hu : ContDiffOn ℝ 1 (augmentedState x₁ x₂ p₁ p₂ F) (Icc t₀ tf)) (ht : t ∈ Ioo t₀ tf) :
    derivWithin (augmentedState x₁ x₂ p₁ p₂ F) (Icc t₀ tf) t 0 = deriv x₁ t ∧
      derivWithin (augmentedState x₁ x₂ p₁ p₂ F) (Icc t₀ tf) t 1 = deriv x₂ t := by
  have hmem := Icc_mem_nhds ht.1 ht.2
  have hc := hasDerivAt_eucl5_iff.mp ((hu.differentiableOn one_ne_zero t
    (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt hmem).differentiableAt.hasDerivAt
  rw [derivWithin_of_mem_nhds hmem]; exact ⟨(hc 0).deriv.symm, (hc 1).deriv.symm⟩

/-- Equivalence between `IsConstrainedELSolution` and vanishing `TauCeti.firstVariation` on
`EuclideanSpace ℝ (Fin 5)` (`TauCeti.contDiffOn_momentum_and_eulerLagrange`). -/
theorem isConstrainedELSolution_iff_firstVariation_eq_zero {μ : ℝ} {h V : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hV : ContDiff ℝ 2 V) {t₀ tf : ℝ} (ht : t₀ < tf)
    {x₁ x₂ p₁ p₂ F : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (augmentedState x₁ x₂ p₁ p₂ F) (Icc t₀ tf)) :
    IsConstrainedELSolution μ h V t₀ tf x₁ x₂ p₁ p₂ F ↔
      ∀ η : ℝ → EuclideanSpace ℝ (Fin 5), ContDiffOn ℝ 1 η (Icc t₀ tf) → η t₀ = 0 → η tf = 0 →
        TauCeti.firstVariation (augmentedGradQ μ h V) augmentedGradV
          (augmentedState x₁ x₂ p₁ p₂ F) η t₀ tf = 0 := by
  have hcomp := contDiffOn_augmentedState_iff.mp hu
  have hmem : ∀ t ∈ Ioo t₀ tf, Icc t₀ tf ∈ 𝓝 t := fun _ ht' ↦ Icc_mem_nhds ht'.1 ht'.2
  have hd_of {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc t₀ tf)) {t : ℝ} (ht' : t ∈ Ioo t₀ tf) :
      DifferentiableAt ℝ f t := ((hf.differentiableOn one_ne_zero t
    (Ioo_subset_Icc_self ht')).hasDerivWithinAt.hasDerivAt (hmem t ht')).differentiableAt
  constructor
  · intro hEL η hη hη₀ hηf
    let u := augmentedState x₁ x₂ p₁ p₂ F
    let P : ℝ → EuclideanSpace ℝ (Fin 5) :=
      fun s ↦ augmentedGradV (s, u s, derivWithin u (Icc t₀ tf) s)
    have hP_cd : ContDiffOn ℝ 1 P (Icc t₀ tf) := by
      rw [show P = fun s ↦ WithLp.toLp 2 ![p₁ s, p₂ s, 0, 0, 0] from
        funext fun _ ↦ by rw [fin5_toLp_ext_iff]; simp [P, u], contDiffOn_eucl5_iff]
      intro i; fin_cases i <;> [exact hcomp.2.2.1; exact hcomp.2.2.2.1; exact contDiffOn_const;
        exact contDiffOn_const; exact contDiffOn_const]
    have hEL_vec : ∀ t ∈ Ioo t₀ tf, derivWithin P (Icc t₀ tf) t =
        augmentedGradQ μ h V (t, u t, derivWithin u (Icc t₀ tf) t) := fun t ht' ↦ by
      have hp' := deriv_augmentedGradV_eq_of_contDiffOn (x₁ := x₁) (x₂ := x₂) (F := F)
        hcomp.2.2.1 hcomp.2.2.2.1 ht'
      have hud := derivWithin_augmentedState_coord hu ht'
      obtain ⟨hp1d, hp2d, hx1d, hx2d, hp2z⟩ := (isConstrainedELSolution_iff.mp hEL) t ht'
      dsimp only [P, u]; rw [hp', fin5_toLp_ext_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        augmentedGradQ_apply, augmentedState_apply, hud.1, hud.2]
      exact ⟨hp1d.deriv, hp2d.deriv, by linarith [hx1d.deriv], by linarith [hx2d.deriv],
        by linarith⟩
    have hcongr : TauCeti.firstVariation (augmentedGradQ μ h V) augmentedGradV u η t₀ tf =
        ∫ t in t₀..tf, (⟪derivWithin P (Icc t₀ tf) t, η t⟫_ℝ +
          ⟪P t, derivWithin η (Icc t₀ tf) t⟫_ℝ) := by
      rw [TauCeti.firstVariation_def]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(Ioo_ae_eq_Ioc : (Ioo t₀ tf : Set ℝ) =ᵐ[volume] Ioc t₀ tf).mem_iff]
        with t hmem' htIoc; rw [uIoc_of_le ht.le] at htIoc; rw [← hEL_vec t (hmem'.2 htIoc)]
    have hderiv : ∀ t ∈ Ioo t₀ tf, HasDerivAt (fun s ↦ ⟪P s, η s⟫_ℝ)
        (⟪derivWithin P (Icc t₀ tf) t, η t⟫_ℝ + ⟪P t, derivWithin η (Icc t₀ tf) t⟫_ℝ) t :=
      fun t ht' ↦ by simpa only [add_comm] using ((hP_cd.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht')).hasDerivWithinAt.inner ℝ (hη.differentiableOn one_ne_zero t
          (Ioo_subset_Icc_self ht')).hasDerivWithinAt).hasDerivAt (hmem t ht')
    have hint : IntervalIntegrable (fun t ↦ ⟪derivWithin P (Icc t₀ tf) t, η t⟫_ℝ +
        ⟪P t, derivWithin η (Icc t₀ tf) t⟫_ℝ) volume t₀ tf :=
      (((hP_cd.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl).inner hη.continuousOn).add
        (hP_cd.continuousOn.inner (hη.continuousOn_derivWithin (uniqueDiffOn_Icc ht)
          le_rfl))).intervalIntegrable_of_Icc ht.le
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      (hP_cd.continuousOn.inner hη.continuousOn) hderiv hint, hη₀, hηf]
    simp only [inner_zero_right, sub_self]
  · intro hstat
    have hEL := (TauCeti.contDiffOn_momentum_and_eulerLagrange ht
      (continuous_augmentedGradQ hh hV) continuous_augmentedGradV hu hstat).2
    rw [isConstrainedELSolution_iff]; intro t ht'
    have hvec := hEL t (Ioo_subset_Icc_self ht')
    have hud := derivWithin_augmentedState_coord hu ht'
    rw [deriv_augmentedGradV_eq_of_contDiffOn hcomp.2.2.1 hcomp.2.2.2.1 ht', fin5_toLp_ext_iff]
      at hvec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      augmentedGradQ_apply, augmentedState_apply, hud.1, hud.2] at hvec
    exact ⟨(hd_of hcomp.2.2.1 ht').hasDerivAt.congr_deriv hvec.1,
      (hd_of hcomp.2.2.2.1 ht').hasDerivAt.congr_deriv hvec.2.1,
      (hd_of hcomp.1 ht').hasDerivAt.congr_deriv (by linarith [hvec.2.2.1]),
      (hd_of hcomp.2.1 ht').hasDerivAt.congr_deriv (by linarith [hvec.2.2.2.1]),
      by linarith [hvec.2.2.2.2]⟩

/-- Equivalence between `IsConstrainedELSolution` and stationarity of `TauCeti.intervalAction`
for `augmentedLagrangian5D` against fixed-endpoint `C¹` variations. -/
theorem isConstrainedELSolution_iff_tauCeti_eulerLagrange {μ : ℝ} {h V : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hV : ContDiff ℝ 2 V) {t₀ tf : ℝ} (ht : t₀ < tf)
    {x₁ x₂ p₁ p₂ F : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (augmentedState x₁ x₂ p₁ p₂ F) (Icc t₀ tf)) :
    IsConstrainedELSolution μ h V t₀ tf x₁ x₂ p₁ p₂ F ↔
      ∀ η : ℝ → EuclideanSpace ℝ (Fin 5), ContDiffOn ℝ 1 η (Icc t₀ tf) → η t₀ = 0 → η tf = 0 →
        HasDerivAt (fun s : ℝ ↦ TauCeti.intervalAction (augmentedLagrangian5D μ h V)
            (fun t ↦ augmentedState x₁ x₂ p₁ p₂ F t + s • η t) t₀ tf) 0 0 := by
  rw [isConstrainedELSolution_iff_firstVariation_eq_zero hh hV ht hu]
  exact ⟨fun hstat η hη hη₀ hηf ↦ by
      simpa only [hstat η hη hη₀ hηf] using
        hasDerivAt_intervalAction_augmentedLagrangian5D (μ := μ) hh hV ht hu hη,
    fun hact η hη hη₀ hηf ↦
      (hasDerivAt_intervalAction_augmentedLagrangian5D (μ := μ) hh hV ht hu hη).unique
        (hact η hη hη₀ hηf)⟩

/-- Coordinate-slice 1D Lagrangian for `TauCeti.eulerLagrange1D` along coordinate `i : Fin 5` of
`augmentedLagrangian`, taking `(v, q, s) : ℝ × ℝ × ℝ`. -/
noncomputable def augmentedCoordLagrangian (μ : ℝ) (h V : ℝ → ℝ)
    (x₁ x₂ p₁ p₂ F : ℝ → ℝ) (i : Fin 5) (z : ℝ × ℝ × ℝ) : ℝ :=
  augmentedLagrangian μ h V
    (Function.update ![x₁ z.2.2, x₂ z.2.2, p₁ z.2.2, p₂ z.2.2, F z.2.2] i z.2.1)
    (Function.update ![deriv x₁ z.2.2, deriv x₂ z.2.2, deriv p₁ z.2.2, deriv p₂ z.2.2,
      deriv F z.2.2] i z.1)
@[simp, grind =] theorem augmentedCoordLagrangian_apply (μ : ℝ) (h V : ℝ → ℝ)
    (x₁ x₂ p₁ p₂ F : ℝ → ℝ) (i : Fin 5) (z : ℝ × ℝ × ℝ) :
    augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F i z = augmentedLagrangian μ h V
      (Function.update ![x₁ z.2.2, x₂ z.2.2, p₁ z.2.2, p₂ z.2.2, F z.2.2] i z.2.1)
      (Function.update ![deriv x₁ z.2.2, deriv x₂ z.2.2, deriv p₁ z.2.2, deriv p₂ z.2.2,
        deriv F z.2.2] i z.1) := by unfold augmentedCoordLagrangian; rfl

private lemma eulerLagrange1D_linear_vel (L : ℝ × ℝ × ℝ → ℝ) {p : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hL : ∀ v q s, L (v, q, s) = p s * v + U q s) {x : ℝ → ℝ} {t dU : ℝ}
    (hU : HasDerivAt (fun q ↦ U q t) dU (x t)) :
    TauCeti.eulerLagrange1D L x t = deriv p t - dU := by
  have hm : TauCeti.lagrangianMomentum L x = p := funext fun s ↦ by
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]; simp_rw [hL]
    exact (((hasDerivAt_id (deriv x s)).const_mul (p s)).add_const (U (x s) s)).congr_deriv
      (by ring) |>.deriv
  rw [TauCeti.eulerLagrange1D_def, hm, TauCeti.lagrangianPosDeriv_def]; simp_rw [hL]
  rw [(hU.const_add (p t * deriv x t)).deriv]

private lemma eulerLagrange1D_affine_pos (L : ℝ × ℝ × ℝ → ℝ) (a b : ℝ → ℝ)
    (hL : ∀ v q s, L (v, q, s) = a s * q + b s) (x : ℝ → ℝ) (t : ℝ) :
    TauCeti.eulerLagrange1D L x t = -a t := by
  simpa [deriv_const] using eulerLagrange1D_linear_vel L (p := 0) (U := fun q s ↦ a s * q + b s)
    (fun v q s ↦ by simp [hL]) (x := x) (t := t) (dU := a t)
    (by simpa using ((hasDerivAt_id (x t)).const_mul (a t)).add_const (b t))

/-- Equivalence between `IsConstrainedELSolution` and simultaneous vanishing of the five
componentwise `TauCeti.eulerLagrange1D` expressions on `(t₀, t_f)`. -/
theorem isConstrainedELSolution_iff_eulerLagrange1D {μ : ℝ} {h V : ℝ → ℝ} {t₀ tf : ℝ}
    {x₁ x₂ p₁ p₂ F : ℝ → ℝ}
    (hreg : ∀ t ∈ Ioo t₀ tf,
      DifferentiableAt ℝ x₁ t ∧ DifferentiableAt ℝ x₂ t ∧
      DifferentiableAt ℝ p₁ t ∧ DifferentiableAt ℝ p₂ t ∧
      DifferentiableAt ℝ h (x₁ t) ∧ DifferentiableAt ℝ (deriv V) (x₁ t)) :
    IsConstrainedELSolution μ h V t₀ tf x₁ x₂ p₁ p₂ F ↔
      ∀ t ∈ Ioo t₀ tf,
        TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 0) x₁ t = 0 ∧
        TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 1) x₂ t = 0 ∧
        TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 2) p₁ t = 0 ∧
        TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 3) p₂ t = 0 ∧
        TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 4) F t = 0 := by
  have he0 {t} (hh : DifferentiableAt ℝ h (x₁ t)) (hV : DifferentiableAt ℝ (deriv V) (x₁ t)) :
      TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 0) x₁ t =
      deriv p₁ t - (μ * deriv h (x₁ t) * x₂ t ^ 2 +
        p₂ t * (μ * deriv h (x₁ t) * x₂ t + deriv (deriv V) (x₁ t))) :=
    eulerLagrange1D_linear_vel _ (U := fun q s ↦ μ * h q * x₂ s ^ 2 - p₁ s * x₂ s +
        p₂ s * (deriv x₂ s + μ * h q * x₂ s + deriv V q - F s))
      (fun _ _ _ ↦ by simp [Function.update]; ring)
      ((((((hh.hasDerivAt.const_mul μ).mul_const (x₂ t ^ 2)).sub_const (p₁ t * x₂ t)).add
        (((((hh.hasDerivAt.const_mul μ).mul_const (x₂ t)).const_add (deriv x₂ t)).add
          hV.hasDerivAt).sub_const (F t) |>.const_mul (p₂ t)))).congr_deriv (by ring))
  have he1 (t) : TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 1)
      x₂ t = deriv p₂ t - (2 * μ * h (x₁ t) * x₂ t - p₁ t + μ * p₂ t * h (x₁ t)) :=
    eulerLagrange1D_linear_vel _ (U := fun q s ↦ μ * h (x₁ s) * q ^ 2 + p₁ s * (deriv x₁ s - q)
        + p₂ s * (μ * h (x₁ s) * q + deriv V (x₁ s) - F s))
      (fun _ _ _ ↦ by simp [Function.update]; ring)
      (((((hasDerivAt_pow 2 (x₂ t)).const_mul (μ * h (x₁ t))).add
        (((hasDerivAt_const (x₂ t) (deriv x₁ t)).sub (hasDerivAt_id (x₂ t))).const_mul (p₁ t))).add
        (((((hasDerivAt_id (x₂ t)).const_mul (μ * h (x₁ t))).add_const
          (deriv V (x₁ t))).sub_const (F t)).const_mul (p₂ t))).congr_deriv (by ring))
  have he2 (t) : TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 2) p₁ t =
      -(deriv x₁ t - x₂ t) := eulerLagrange1D_affine_pos _ (fun s ↦ deriv x₁ s - x₂ s)
    (fun s ↦ μ * h (x₁ s) * x₂ s ^ 2 + p₂ s * (deriv x₂ s - (-μ * h (x₁ s) * x₂ s -
      deriv V (x₁ s) + F s))) (fun _ _ _ ↦ by simp [Function.update]; ring) p₁ t
  have he3 (t) : TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 3) p₂ t =
      -(deriv x₂ t - (-μ * h (x₁ t) * x₂ t - deriv V (x₁ t) + F t)) :=
    eulerLagrange1D_affine_pos _ (fun s ↦ deriv x₂ s - (-μ * h (x₁ s) * x₂ s - deriv V (x₁ s) +
      F s)) (fun s ↦ μ * h (x₁ s) * x₂ s ^ 2 + p₁ s * (deriv x₁ s - x₂ s))
      (fun _ _ _ ↦ by simp [Function.update]; ring) p₂ t
  have he4 (t) : TauCeti.eulerLagrange1D (augmentedCoordLagrangian μ h V x₁ x₂ p₁ p₂ F 4) F t =
      p₂ t := by
    simpa using eulerLagrange1D_affine_pos _ (fun s ↦ -p₂ s) (fun s ↦ μ * h (x₁ s) * x₂ s ^ 2 +
      p₁ s * (deriv x₁ s - x₂ s) + p₂ s * (deriv x₂ s + μ * h (x₁ s) * x₂ s + deriv V (x₁ s)))
      (fun _ _ _ ↦ by simp [Function.update]; ring) F t
  rw [isConstrainedELSolution_iff]; refine ⟨fun hEL t ht ↦ ?_, fun hEL t ht ↦ ?_⟩
  · obtain ⟨-, -, -, -, hh, hV⟩ := hreg t ht; obtain ⟨hp1, hp2, hx1, hx2, hp20⟩ := hEL t ht
    rw [he0 hh hV, he1, he2, he3, he4]
    exact ⟨sub_eq_zero.mpr hp1.deriv, sub_eq_zero.mpr hp2.deriv,
      neg_eq_zero.mpr (sub_eq_zero.mpr hx1.deriv), neg_eq_zero.mpr (sub_eq_zero.mpr hx2.deriv),
      hp20⟩
  · obtain ⟨dx1, dx2, dp1, dp2, hh, hV⟩ := hreg t ht; obtain ⟨e0, e1, e2, e3, e4⟩ := hEL t ht
    rw [he0 hh hV, sub_eq_zero] at e0; rw [he1, sub_eq_zero] at e1
    rw [he2, neg_eq_zero, sub_eq_zero] at e2; rw [he3, neg_eq_zero, sub_eq_zero] at e3
    rw [he4] at e4; exact ⟨dp1.hasDerivAt.congr_deriv e0, dp2.hasDerivAt.congr_deriv e1,
      dx1.hasDerivAt.congr_deriv e2, dx2.hasDerivAt.congr_deriv e3, e4⟩

theorem deriv_vanDerPolDamping (x : ℝ) : deriv ODE.vanDerPolDamping x = 2 * x := by
  rw [show ODE.vanDerPolDamping = fun y : ℝ ↦ y ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
  exact (by simpa using (hasDerivAt_pow 2 x).sub_const 1 :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * x) x).deriv

theorem deriv_deriv_vanDerPolPotential (x : ℝ) : deriv (deriv ODE.vanDerPolPotential) x = 1 := by
  rw [show deriv ODE.vanDerPolPotential = id from funext ODE.deriv_vanDerPolPotential, deriv_id]

/-- Specialization of `IsConstrainedELSolution` to the driven van der Pol oscillator
(`\eqref{eq:p1dot}`–`\eqref{eq:p20}`). -/
theorem isConstrainedELSolution_vanDerPol_iff {μ t₀ tf : ℝ} {x₁ x₂ p₁ p₂ F : ℝ → ℝ} :
    IsConstrainedELSolution μ ODE.vanDerPolDamping ODE.vanDerPolPotential t₀ tf x₁ x₂ p₁ p₂ F ↔
      ∀ t ∈ Ioo t₀ tf,
        HasDerivAt p₁ (2 * μ * x₁ t * x₂ t ^ 2 + p₂ t * (2 * μ * x₁ t * x₂ t + 1)) t ∧
        HasDerivAt p₂ (2 * μ * (x₁ t ^ 2 - 1) * x₂ t - p₁ t + μ * p₂ t * (x₁ t ^ 2 - 1)) t ∧
        HasDerivAt x₁ (x₂ t) t ∧
        HasDerivAt x₂ (-μ * (x₁ t ^ 2 - 1) * x₂ t - x₁ t + F t) t ∧ p₂ t = 0 := by
  rw [isConstrainedELSolution_iff]; refine forall₂_congr fun t _ ↦ ?_
  simp only [deriv_vanDerPolDamping, ODE.vanDerPolDamping_apply, ODE.deriv_vanDerPolPotential,
    deriv_deriv_vanDerPolPotential]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1.congr_deriv (by ring), h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1.congr_deriv (by ring), h2, h3, h4, h5⟩⟩

/-- **Lagrange multiplier elimination (`\eqref{eq:p1t}`, `\eqref{eq:p1t-p2t-lienard}`):**
`p₁(t) = 2 μ h(x₁(t)) x₂(t)` on `(t₀, t_f)`. -/
theorem IsConstrainedELSolution.momentum_one_eq {μ : ℝ} {h V : ℝ → ℝ} {t₀ tf : ℝ}
    {x₁ x₂ p₁ p₂ F : ℝ → ℝ} (hEL : IsConstrainedELSolution μ h V t₀ tf x₁ x₂ p₁ p₂ F)
    {t : ℝ} (ht : t ∈ Ioo t₀ tf) : p₁ t = 2 * μ * h (x₁ t) * x₂ t := by
  have heq := (hEL t ht).2.1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hEL s hs).2.2.2.2))
  rw [(hEL t ht).2.2.2.2, mul_zero, zero_mul, add_zero] at heq; linarith

/-- Specialization of `momentum_one_eq` to the van der Pol oscillator (`\eqref{eq:p1t}`). -/
theorem IsConstrainedELSolution.momentum_one_vanDerPol_eq {μ t₀ tf : ℝ} {x₁ x₂ p₁ p₂ F : ℝ → ℝ}
    (hEL : IsConstrainedELSolution μ ODE.vanDerPolDamping ODE.vanDerPolPotential
      t₀ tf x₁ x₂ p₁ p₂ F) {t : ℝ} (ht : t ∈ Ioo t₀ tf) :
    p₁ t = 2 * μ * (x₁ t ^ 2 - 1) * x₂ t := by
  simpa only [ODE.vanDerPolDamping_apply] using hEL.momentum_one_eq ht

/-- **Liénard reduced second-order Euler–Lagrange ODE (`\eqref{eq:EL_lienard}`):**
`2 h(x₁(t)) x₂'(t) + h'(x₁(t)) x₁'(t)² = 0`. -/
theorem IsConstrainedELSolution.second_order_EL_lienard {μ : ℝ} {h V : ℝ → ℝ} {t₀ tf : ℝ}
    {x₁ x₂ p₁ p₂ F : ℝ → ℝ} (hEL : IsConstrainedELSolution μ h V t₀ tf x₁ x₂ p₁ p₂ F)
    (hμ : μ ≠ 0) {t : ℝ} (ht : t ∈ Ioo t₀ tf) (hh : DifferentiableAt ℝ h (x₁ t)) :
    2 * h (x₁ t) * deriv x₂ t + deriv h (x₁ t) * deriv x₁ t ^ 2 = 0 := by
  have hx1d := (hEL t ht).2.2.1
  have hp1_prod : HasDerivAt p₁
      (2 * μ * (deriv h (x₁ t) * x₂ t) * x₂ t + 2 * μ * h (x₁ t) * deriv x₂ t) t :=
    (((hh.hasDerivAt.comp t hx1d).const_mul (2 * μ)).mul
      (hEL t ht).2.2.2.1.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hEL.momentum_one_eq hs)
  have hp1_ode := (hEL t ht).1; rw [(hEL t ht).2.2.2.2, zero_mul, add_zero] at hp1_ode
  have heq := hp1_prod.unique hp1_ode
  have hcore := (mul_eq_zero.mp (show μ * (2 * h (x₁ t) * deriv x₂ t +
    deriv h (x₁ t) * x₂ t ^ 2) = 0 by linarith)).resolve_left hμ
  rwa [hx1d.deriv]

/-- Second-derivative form `2 h(x₁(t)) x₁''(t) + h'(x₁(t)) x₁'(t)² = 0` of
`\eqref{eq:EL_lienard}`. -/
theorem IsConstrainedELSolution.second_order_EL_lienard_deriv2 {μ : ℝ} {h V : ℝ → ℝ} {t₀ tf : ℝ}
    {x₁ x₂ p₁ p₂ F : ℝ → ℝ} (hEL : IsConstrainedELSolution μ h V t₀ tf x₁ x₂ p₁ p₂ F)
    (hμ : μ ≠ 0) {t : ℝ} (ht : t ∈ Ioo t₀ tf) (hh : DifferentiableAt ℝ h (x₁ t)) :
    2 * h (x₁ t) * deriv (deriv x₁) t + deriv h (x₁ t) * deriv x₁ t ^ 2 = 0 := by
  rw [(Filter.EventuallyEq.deriv_eq (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hEL s hs).2.2.1.deriv))]
  exact hEL.second_order_EL_lienard hμ ht hh

/-- **Van der Pol reduced second-order Euler–Lagrange ODE (`\eqref{eq:E-L}`):**
`(x₁(t)² - 1) x₂'(t) + x₁(t) x₁'(t)² = 0`. -/
theorem IsConstrainedELSolution.second_order_EL_vanDerPol {μ t₀ tf : ℝ} {x₁ x₂ p₁ p₂ F : ℝ → ℝ}
    (hEL : IsConstrainedELSolution μ ODE.vanDerPolDamping ODE.vanDerPolPotential
      t₀ tf x₁ x₂ p₁ p₂ F) (hμ : μ ≠ 0) {t : ℝ} (ht : t ∈ Ioo t₀ tf) :
    (x₁ t ^ 2 - 1) * deriv x₂ t + x₁ t * deriv x₁ t ^ 2 = 0 := by
  have hred := hEL.second_order_EL_lienard hμ ht (by
    rw [show ODE.vanDerPolDamping = fun y : ℝ ↦ y ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
    exact (differentiableAt_pow 2).sub_const 1)
  rw [ODE.vanDerPolDamping_apply, deriv_vanDerPolDamping] at hred; linarith

end ConstrainedEulerLagrange

/-! ### 3. Control Hamiltonian and Generalized Legendre–Clebsch Condition -/

section HamiltonianAndLegendreClebsch

/-- Classical-mechanics control Hamiltonian `H(x, p, F) = ⟪p, f(x; F)⟫_ℝ - μ h(x₁) x₂²`. -/
noncomputable def controlHamiltonian (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (F : ℝ) : ℝ :=
  ⟪p, ODE.drivenLienardField μ h V (x, F)⟫_ℝ - μ * h (x 0) * x 1 ^ 2
@[simp, grind =] theorem controlHamiltonian_apply (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (F : ℝ) : controlHamiltonian μ h V x p F =
      ⟪p, ODE.drivenLienardField μ h V (x, F)⟫_ℝ - μ * h (x 0) * x 1 ^ 2 := by
  unfold controlHamiltonian; rfl

/-- Coordinate expansion of `controlHamiltonian`. -/
theorem controlHamiltonian_eq_coord (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (F : ℝ) : controlHamiltonian μ h V x p F =
      p 0 * x 1 + p 1 * (-μ * h (x 0) * x 1 - deriv V (x 0) + F) - μ * h (x 0) * x 1 ^ 2 := by
  rw [controlHamiltonian_apply, ODE.inner_vec2, ODE.drivenLienardField_zero_coord,
    ODE.drivenLienardField_one_coord]

/-- **Sign correspondence with `Dynamics.pontryaginHamiltonian`** (footnote 2 of Section 3.1):
`H(x, p, F) = -pontryaginHamiltonian f L 0 x (-p) F`. -/
theorem controlHamiltonian_eq_neg_pontryagin (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (F : ℝ) :
    controlHamiltonian μ h V x p F =
      -Dynamics.pontryaginHamiltonian (fun _ y u ↦ ODE.drivenLienardField μ h V (y, u))
        (fun _ y _ ↦ μ * h (y 0) * y 1 ^ 2) 0 x (-p) F := by
  rw [controlHamiltonian_apply, Dynamics.pontryaginHamiltonian_apply, inner_neg_left]; ring

/-- **Legendre identity `⟪p, v⟫_ℝ - L*(x, v, p, F) = H(x, p, F)`** along arbitrary velocity `v`. -/
theorem inner_sub_augmentedLagrangian_eq_controlHamiltonian (μ : ℝ) (h V : ℝ → ℝ)
    (x₁ x₂ p₁ p₂ F v₀ v₁ p₁' p₂' F' : ℝ) :
    ⟪ODE.vec2 p₁ p₂, ODE.vec2 v₀ v₁⟫_ℝ -
        augmentedLagrangian μ h V ![x₁, x₂, p₁, p₂, F] ![v₀, v₁, p₁', p₂', F'] =
      controlHamiltonian μ h V (ODE.vec2 x₁ x₂) (ODE.vec2 p₁ p₂) F := by
  rw [ODE.inner_vec2, ODE.vec2_zero, ODE.vec2_one, augmentedLagrangian_apply,
    controlHamiltonian_eq_coord]
  simp only [ODE.vec2_zero, ODE.vec2_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Control partial derivative `∂H/∂F = p₂`. -/
theorem hasDerivAt_controlHamiltonian_F (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (F : ℝ) :
    HasDerivAt (fun u ↦ controlHamiltonian μ h V x p u) (p 1) F := by
  simp_rw [controlHamiltonian_eq_coord]
  exact (((hasDerivAt_const F (p 0 * x 1)).add (((hasDerivAt_const F
    (-μ * h (x 0) * x 1 - deriv V (x 0))).add (hasDerivAt_id F)).const_mul (p 1))).sub
    (hasDerivAt_const F (μ * h (x 0) * x 1 ^ 2))).congr_deriv (by ring)

theorem deriv_controlHamiltonian_F (μ : ℝ) (h V : ℝ → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (F : ℝ) :
    deriv (fun u ↦ controlHamiltonian μ h V x p u) F = p 1 :=
  (hasDerivAt_controlHamiltonian_F μ h V x p F).deriv

/-- Equivalence between the coordinate costate ODEs (`\eqref{eq:p1dot}`–`\eqref{eq:p2dot}`) and the
planar adjoint ODE via `ODE.adjoint_fderiv_lienardField`. -/
theorem hasDerivAt_costate_vec2_iff {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V]
    {x₁ x₂ p₁ p₂ : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ ODE.vec2 (p₁ s) (p₂ s))
        (-(fderiv ℝ (ODE.classicalLienardField μ h V) (ODE.vec2 (x₁ t) (x₂ t))).adjoint
            (ODE.vec2 (p₁ t) (p₂ t)) +
          ODE.vec2 (μ * deriv h (x₁ t) * x₂ t ^ 2) (2 * μ * h (x₁ t) * x₂ t)) t ↔
      HasDerivAt p₁ (μ * deriv h (x₁ t) * x₂ t ^ 2 +
          p₂ t * (μ * deriv h (x₁ t) * x₂ t + deriv (deriv V) (x₁ t))) t ∧
        HasDerivAt p₂ (2 * μ * h (x₁ t) * x₂ t - p₁ t + μ * p₂ t * h (x₁ t)) t := by
  rw [ODE.adjoint_fderiv_lienardField, ODE.vec2_neg, ODE.vec2_add]
  simp only [ODE.vec2_zero, ODE.vec2_one]; rw [ODE.hasDerivAt_iff_coord]
  simp only [ODE.vec2_zero, ODE.vec2_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.congr_deriv (by ring), h2.congr_deriv (by ring)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.congr_deriv (by ring), h2.congr_deriv (by ring)⟩⟩

/-- Affine-in-`F` expression for `d²/dt² (∂H/∂F) = d²/dt² (p₂)` along the state-costate ODEs. -/
noncomputable def costateSecondDerivAffine (μ : ℝ) (h V : ℝ → ℝ) (x₁ x₂ p₁ p₂ F : ℝ) : ℝ :=
  μ * deriv h x₁ * x₂ ^ 2 - 2 * μ * h x₁ * deriv V x₁ - μ * p₁ * h x₁ +
    μ ^ 2 * p₂ * h x₁ ^ 2 - p₂ * deriv (deriv V) x₁ + 2 * μ * h x₁ * F
@[simp, grind =] theorem costateSecondDerivAffine_apply (μ : ℝ) (h V : ℝ → ℝ)
    (x₁ x₂ p₁ p₂ F : ℝ) : costateSecondDerivAffine μ h V x₁ x₂ p₁ p₂ F =
      μ * deriv h x₁ * x₂ ^ 2 - 2 * μ * h x₁ * deriv V x₁ - μ * p₁ * h x₁ +
        μ ^ 2 * p₂ * h x₁ ^ 2 - p₂ * deriv (deriv V) x₁ + 2 * μ * h x₁ * F := by
  unfold costateSecondDerivAffine; rfl

/-- **Second time derivative of `p₂ = ∂H/∂F` along the state-costate ODEs.** -/
theorem hasDerivAt_costate_p2_twice {μ : ℝ} {h V : ℝ → ℝ} {x₁ x₂ p₁ p₂ F : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x₁ t)) (hx₁ : HasDerivAt x₁ (x₂ t) t)
    (hx₂ : HasDerivAt x₂ (-μ * h (x₁ t) * x₂ t - deriv V (x₁ t) + F t) t)
    (hp₁ : HasDerivAt p₁ (μ * deriv h (x₁ t) * x₂ t ^ 2 +
        p₂ t * (μ * deriv h (x₁ t) * x₂ t + deriv (deriv V) (x₁ t))) t)
    (hp₂ : ∀ᶠ s in 𝓝 t, HasDerivAt p₂ (2 * μ * h (x₁ s) * x₂ s - p₁ s + μ * p₂ s * h (x₁ s)) s) :
    HasDerivAt (deriv p₂)
      (costateSecondDerivAffine μ h V (x₁ t) (x₂ t) (p₁ t) (p₂ t) (F t)) t := by
  have hh_comp := hh.hasDerivAt.comp t hx₁
  refine (((((hh_comp.const_mul (2 * μ)).mul hx₂).sub hp₁).add
    ((hp₂.self_of_nhds.const_mul μ).mul hh_comp)).congr_of_eventuallyEq
      (hp₂.mono fun _ hs ↦ hs.deriv)).congr_deriv ?_
  rw [costateSecondDerivAffine_apply]; dsimp only [Function.comp_def]; ring

/-- Control derivative of `d²/dt² (∂H/∂F)`: `∂/∂F [costateSecondDerivAffine] = 2 μ h(x₁)`. -/
theorem hasDerivAt_costateSecondDerivAffine_F (μ : ℝ) (h V : ℝ → ℝ) (x₁ x₂ p₁ p₂ F : ℝ) :
    HasDerivAt (fun u ↦ costateSecondDerivAffine μ h V x₁ x₂ p₁ p₂ u) (2 * μ * h x₁) F := by
  simp_rw [costateSecondDerivAffine_apply]
  exact ((hasDerivAt_const F _).add ((hasDerivAt_id F).const_mul (2 * μ * h x₁))).congr_deriv
    (by ring)

/-- **Generalized Legendre–Clebsch condition (`\eqref{eq:hx1>0}`):** `0 ≤ 2 μ h(x₁) ↔ 0 ≤ h(x₁)`. -/
theorem generalized_legendre_clebsch_iff {μ : ℝ} (hμ : 0 < μ) (h : ℝ → ℝ) (x₁ : ℝ) :
    0 ≤ 2 * μ * h x₁ ↔ 0 ≤ h x₁ := mul_nonneg_iff_of_pos_left (mul_pos two_pos hμ)

/-- **Van der Pol generalized Legendre–Clebsch condition (`\eqref{eq:2nd-order-cond-min}`):**
for `μ > 0`, `0 ≤ 2 * μ * ODE.vanDerPolDamping x₁ ↔ 1 ≤ |x₁|`. -/
theorem generalized_legendre_clebsch_vanDerPol_iff {μ : ℝ} (hμ : 0 < μ) (x₁ : ℝ) :
    0 ≤ 2 * μ * ODE.vanDerPolDamping x₁ ↔ 1 ≤ |x₁| := by
  rw [generalized_legendre_clebsch_iff hμ,
    hasUniquePositiveRoot_vanDerPol.nonneg_iff (fun x ↦ by simp [ODE.vanDerPolDamping_apply])]

end HamiltonianAndLegendreClebsch

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Non-vacuity witness:** on `[0, 1]` with `μ = 1`, `(x₁ = 2, x₂ = 0, p₁ = 0, p₂ = 0, F = 2)`
solves `IsConstrainedELSolution`, makes `TauCeti.firstVariation = 0`, and satisfies `1 ≤ |x₁ t|`. -/
theorem exists_vanDerPol_constrainedEL_witness :
    ∃ (μ t₀ tf : ℝ) (x₁ x₂ p₁ p₂ F : ℝ → ℝ),
      0 < μ ∧ t₀ < tf ∧ ContDiffOn ℝ 1 (augmentedState x₁ x₂ p₁ p₂ F) (Icc t₀ tf) ∧
      IsConstrainedELSolution μ ODE.vanDerPolDamping ODE.vanDerPolPotential t₀ tf x₁ x₂ p₁ p₂ F ∧
      (∀ η : ℝ → EuclideanSpace ℝ (Fin 5), ContDiffOn ℝ 1 η (Icc t₀ tf) → η t₀ = 0 → η tf = 0 →
        TauCeti.firstVariation (augmentedGradQ μ ODE.vanDerPolDamping ODE.vanDerPolPotential)
          augmentedGradV (augmentedState x₁ x₂ p₁ p₂ F) η t₀ tf = 0) ∧
      (∀ t ∈ Ioo t₀ tf, 0 ≤ 2 * μ * ODE.vanDerPolDamping (x₁ t) ∧ 1 ≤ |x₁ t|) := by
  have hcd : ContDiffOn ℝ 1
      (augmentedState (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2))
      (Icc 0 1) := (contDiffOn_augmentedState_iff).mpr
    ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hEL : IsConstrainedELSolution 1 ODE.vanDerPolDamping ODE.vanDerPolPotential 0 1
      (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) :=
    isConstrainedELSolution_vanDerPol_iff.mpr fun t _ ↦ ⟨by simpa using hasDerivAt_const t 0,
      by simpa using hasDerivAt_const t 0, hasDerivAt_const t 2,
      by simpa using hasDerivAt_const t 0, rfl⟩
  refine ⟨1, 0, 1, _, _, _, _, _, one_pos, zero_lt_one, hcd, hEL,
    (isConstrainedELSolution_iff_firstVariation_eq_zero (ODE.isLienard_vanDerPol one_pos).contDiff_h
      (ODE.isLienard_vanDerPol one_pos).contDiff_V zero_lt_one hcd).mp hEL,
    fun _ _ ↦ ⟨(generalized_legendre_clebsch_vanDerPol_iff one_pos 2).mpr (by norm_num),
      by norm_num⟩⟩

/-- **Non-vacuity witness for `transversality_orthogonality_of_localMin`:** on `[0, 1]`,
`u(t) = vec2 t 0` is a nonconstant stationary Bolza curve for `L = ‖v‖² / 2` and `M(x) = -x 0`. -/
theorem exists_nonconstant_bolza_transversality_witness :
    ∃ (L : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (M : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Gv gradM : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) (u : ℝ → EuclideanSpace ℝ (Fin 2)),
      u 0 ≠ u 1 ∧ ContDiffOn ℝ 1 u (Icc 0 1) ∧
      (∀ η : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 →
        IsLocalMin (fun s : ℝ ↦ bolzaFunctional L M (fun t ↦ u t + s • η t) 0 1) 0 →
        ⟪Gv (1, u 1, derivWithin u (Icc 0 1) 1) + gradM (1, u 1, 0), η 1⟫_ℝ = 0) := by
  let L : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z.2.2‖ ^ 2 / 2
  let Gq : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ 0
  let Gv : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ z.2.2
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ODE.vec2 t 0
  have hu : ContDiffOn ℝ 1 u (Icc 0 1) :=
    ((ODE.contDiff_iff_coord (F := u)).mpr ⟨contDiff_id, contDiff_const⟩).contDiffOn
  refine ⟨L, (fun x ↦ -x 0), Gv, fun _ ↦ ODE.vec2 (-1) 0, u,
    fun h ↦ by simpa [u] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h, hu,
    fun η hη hη₀ hmin ↦ ?_⟩
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q v : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ L (t, p.1, p.2))
        ((innerSL ℝ (Gq (t, q, v))).coprod (innerSL ℝ (Gv (t, q, v)))) (q, v) := fun _ _ q v ↦
    ((((hasStrictFDerivAt_norm_sq v).hasFDerivAt.comp (q, v) (snd ℝ _ _).hasFDerivAt).const_mul
      (1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp [L, div_eq_inv_mul])).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [Gq, Gv])
  have hM : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0)
      (innerSL ℝ (ODE.vec2 (-1) 0)) (u 1) :=
    (-(EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [ODE.inner_vec2, innerSL_apply_apply])
  have hstat : ∀ ζ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 ζ (Icc 0 1) →
      ζ 0 = 0 → ζ 1 = 0 → TauCeti.firstVariation Gq Gv u ζ 0 1 = 0 := fun ζ hζ hζ₀ hζ₁ ↦ by
    have hud : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t = ODE.vec2 1 0 := fun t ht ↦
      ((ODE.hasDerivAt_iff_coord.mpr ⟨hasDerivAt_id t, hasDerivAt_const t 0⟩).hasDerivWithinAt
        ).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [TauCeti.firstVariation_def, intervalIntegral.integral_congr
      (g := fun t ↦ ⟪ODE.vec2 1 0, derivWithin ζ (Icc 0 1) t⟫_ℝ) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; simp [Gq, Gv, hud t ht]]
    exact (TauCeti.du_bois_reymond_exists_const_iff zero_lt_one continuousOn_const).2
      ⟨ODE.vec2 1 0, fun _ _ ↦ rfl⟩ ζ hζ hζ₀ hζ₁
  exact transversality_orthogonality_of_localMin (gradM := fun _ ↦ ODE.vec2 (-1) 0)
    zero_lt_one continuous_const continuous_snd.snd hL hu hη hη₀
    (TauCeti.intervalIntegrable_lagrangian_of_continuous zero_lt_one
      ((continuous_snd.snd.norm.pow 2).div_const 2) hu) hM hstat hmin

end NonVacuityWitnesses

end Papers.arxiv_2407_03435
