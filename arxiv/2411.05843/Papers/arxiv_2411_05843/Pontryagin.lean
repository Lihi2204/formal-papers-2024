module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilara Yapışkan, Cristiana J. Silva, Delfim
   F. M. Torres, "Optimal Control of Microcephaly Under Vertical Transmission of Zika",
   arXiv:2411.05843 (v1), https://arxiv.org/abs/2411.05843, DOI:
   https://doi.org/10.3390/axioms13110772. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2411_05843.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2411_05843.Hamiltonian
import Papers.arxiv_2411_05843.WellPosedness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Pontryagin Necessary Conditions, Classical Regularity, and Adjoint Uniqueness

This module proves the repaired Pontryagin Maximum Principle necessary optimality conditions,
classical interior $C^1$ regularity bootstrap, and backward costate uniqueness for the
eight-compartment vertical-transmission Zika optimal control problem under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.05843».pontryagin_necessary_conditions`: existence of an absolutely
  continuous costate trajectory `lam : ℝ → EuclideanSpace ℝ (Fin 8)` satisfying terminal
  transversality `lam tf = 0`, the backward integral and almost-everywhere differential adjoint
  equations, almost-everywhere minimization of `zikaHamiltonian` over `ControlBox uMax`, and the
  almost-everywhere box-projected optimal control formulas `optimalControl₁` and `optimalControl₂`.
- `Papers.«arxiv-2411.05843».pontryagin_classical_regularity`: feedback continuity on `[0, tf]`
  and classical pointwise differentiability on `(0, tf)` of optimal state-costate pairs once
  the control is replaced by its continuous feedback representative.
- `Papers.«arxiv-2411.05843».eqOn_adjoint_of_terminal_zero`: uniqueness on `[0, tf]` of continuous
  solutions to the backward adjoint integral equation with zero terminal value.

## Source correspondence

Formalizes Theorem 1 (`\label{eq6}`, `\label{eq7}`, `\label{eq8}`) and its proof
(`\label{eq9}`–`\label{eq12}`) in Section 3 (`\label{sec:ocp}`) of `arXiv:2411.05843v1`, together
with classical interior regularity and costate uniqueness for the repaired optimality system.

In `arXiv:2411.05843v1`, the printed controlled equation for `S_m'` (`\label{eq4}`), Hamiltonian
(`\label{eq9}`), adjoint system (`\label{eq6}`), and control characterization (`\label{eq8}`)
contain sign, derivative-prime, index, and factor-of-2 discrepancies; the theorems here establish
the mathematically corrected optimality system. See `README.md#formalization-notes` and
`Papers/arxiv-2411.05843/Errata.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2411_05843

/-! ### Private Helpers: Adjoint Structure, Integrability, and Augmented Jacobian -/

private lemma adjointField_eq_affine_control (r : ZikaRates) (w₁ w₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam =
      adjointField r w₁ w₂ x (0, 0) lam +
        u.1 • (adjointField r 0 0 x (1, 0) lam - adjointField r 0 0 x (0, 0) lam) +
        u.2 • (adjointField r 0 0 x (0, 1) lam - adjointField r 0 0 x (0, 0) lam) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, adjointField_apply_0, adjointField_apply_1,
      adjointField_apply_2, adjointField_apply_3, adjointField_apply_4, adjointField_apply_5,
      adjointField_apply_6, adjointField_apply_7] <;>
    ring

private lemma adjointField_sub_adjointField (r : ZikaRates) (w₁ w₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) (lam₁ lam₂ : EuclideanSpace ℝ (Fin 8)) :
    adjointField r w₁ w₂ x u lam₁ - adjointField r w₁ w₂ x u lam₂ =
      adjointField r 0 0 x u (lam₁ - lam₂) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.sub_apply,
      adjointField_apply_0, adjointField_apply_1, adjointField_apply_2, adjointField_apply_3,
      adjointField_apply_4, adjointField_apply_5, adjointField_apply_6, adjointField_apply_7] <;>
    ring

private lemma adjointField_zero_eq_sum_single (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 8)) :
    adjointField r 0 0 x u v =
      ∑ j : Fin 8, v j • adjointField r 0 0 x u (EuclideanSpace.single j (1 : ℝ)) := by
  ext i
  rw [Fin.sum_univ_eight]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.reduceEq, ↓reduceIte,
      adjointField_apply_0, adjointField_apply_1, adjointField_apply_2, adjointField_apply_3,
      adjointField_apply_4, adjointField_apply_5, adjointField_apply_6, adjointField_apply_7] <;>
    ring

private lemma continuousOn_adjointField_const_control {r : ZikaRates} (hK : r.K ≠ 0)
    (w₁ w₂ : ℝ) {tf : ℝ} {x lam : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx_cont : ContinuousOn x (Icc 0 tf)) (hx_N : ∀ t ∈ Icc 0 tf, 0 < totalWomen (x t))
    (hlam_cont : ContinuousOn lam (Icc 0 tf)) (u₀ : ℝ × ℝ) :
    ContinuousOn (fun t ↦ adjointField r w₁ w₂ (x t) u₀ (lam t)) (Icc 0 tf) :=
  (continuousOn_adjointField r w₁ w₂ hK).comp
    ((hx_cont.prodMk continuousOn_const).prodMk hlam_cont)
    fun t ht ↦ ⟨⟨(hx_N t ht).ne', trivial⟩, trivial⟩

private lemma ae_abs_u_le_max_of_admissible {tf uMax : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl tf uMax u) :
    (∀ᵐ t ∂volume.restrict (Icc 0 tf), |(u t).1| ≤ max uMax 0) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 tf), |(u t).2| ≤ max uMax 0) := by
  have hbox := ((isAdmissibleControl_iff tf uMax u).mp hu).2
  refine ⟨hbox.mono fun t ht ↦ ?_, hbox.mono fun t ht ↦ ?_⟩
  · have h1 := ((mem_controlBox_iff uMax (u t)).mp ht).1
    rw [abs_of_nonneg h1.1]
    exact h1.2.trans (le_max_left _ _)
  · have h2 := ((mem_controlBox_iff uMax (u t)).mp ht).2
    rw [abs_of_nonneg h2.1]
    exact h2.2.trans (le_max_left _ _)

private lemma integrableOn_smul_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {tf M : ℝ} (hM : 0 ≤ M) {a : ℝ → ℝ} {g : ℝ → E}
    (ha_m : AEStronglyMeasurable a (volume.restrict (Icc 0 tf)))
    (ha_b : ∀ᵐ t ∂volume.restrict (Icc 0 tf), |a t| ≤ M)
    (hg : ContinuousOn g (Icc 0 tf)) :
    IntegrableOn (fun t ↦ a t • g t) (Icc 0 tf) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (integrableOn_const (C := M * max C 0) (hs := measure_Icc_lt_top.ne)).mono'
    (ha_m.smul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ha_b, ae_restrict_mem measurableSet_Icc] with t hat ht
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hat ((hC t ht).trans (le_max_left _ _)) (norm_nonneg _) hM

private lemma integrableOn_adjointField {r : ZikaRates} (hK : r.K ≠ 0) (w₁ w₂ : ℝ)
    {tf uMax : ℝ} {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl tf uMax u)
    {x lam : ℝ → EuclideanSpace ℝ (Fin 8)} (hx_cont : ContinuousOn x (Icc 0 tf))
    (hx_N : ∀ t ∈ Icc 0 tf, 0 < totalWomen (x t))
    (hlam_cont : ContinuousOn lam (Icc 0 tf)) :
    IntegrableOn (fun t ↦ adjointField r w₁ w₂ (x t) (u t) (lam t)) (Icc 0 tf) := by
  have hu_m := ((isAdmissibleControl_iff tf uMax u).mp hu).1
  obtain ⟨hu1_b, hu2_b⟩ := ae_abs_u_le_max_of_admissible hu
  have hc00 := continuousOn_adjointField_const_control hK w₁ w₂ hx_cont hx_N hlam_cont (0, 0)
  have hc0 := continuousOn_adjointField_const_control hK 0 0 hx_cont hx_N hlam_cont (0, 0)
  have hc1 := continuousOn_adjointField_const_control hK 0 0 hx_cont hx_N hlam_cont (1, 0)
  have hc2 := continuousOn_adjointField_const_control hK 0 0 hx_cont hx_N hlam_cont (0, 1)
  have hint : IntegrableOn
      (fun t ↦ adjointField r w₁ w₂ (x t) (0, 0) (lam t) +
        (u t).1 • (adjointField r 0 0 (x t) (1, 0) (lam t) -
          adjointField r 0 0 (x t) (0, 0) (lam t)) +
        (u t).2 • (adjointField r 0 0 (x t) (0, 1) (lam t) -
          adjointField r 0 0 (x t) (0, 0) (lam t)))
      (Icc 0 tf) :=
    (hc00.integrableOn_Icc.add
      (integrableOn_smul_of_continuousOn (le_max_right uMax 0)
        (continuous_fst.comp_aestronglyMeasurable hu_m) hu1_b (hc1.sub hc0))).add
      (integrableOn_smul_of_continuousOn (le_max_right uMax 0)
        (continuous_snd.comp_aestronglyMeasurable hu_m) hu2_b (hc2.sub hc0))
  exact hint.congr_fun
    (fun t _ ↦ (adjointField_eq_affine_control r w₁ w₂ (x t) (u t) (lam t)).symm)
    measurableSet_Icc

private lemma exists_ae_linear_bound_adjointField_zero {r : ZikaRates} (hK : r.K ≠ 0)
    {tf uMax : ℝ} {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl tf uMax u)
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hx_cont : ContinuousOn x (Icc 0 tf))
    (hx_N : ∀ t ∈ Icc 0 tf, 0 < totalWomen (x t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      ∀ v : EuclideanSpace ℝ (Fin 8), ‖adjointField r 0 0 (x t) (u t) v‖ ≤ K * ‖v‖ := by
  let e : Fin 8 → EuclideanSpace ℝ (Fin 8) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hc : ∀ (v₀ : ℝ × ℝ) (j : Fin 8),
      ContinuousOn (fun t ↦ adjointField r 0 0 (x t) v₀ (e j)) (Icc 0 tf) :=
    fun v₀ j ↦ continuousOn_adjointField_const_control hK 0 0 hx_cont hx_N continuousOn_const v₀
  choose C₀ hC₀ using fun j : Fin 8 ↦ isCompact_Icc.exists_bound_of_continuousOn (hc (0, 0) j)
  choose C₁ hC₁ using fun j : Fin 8 ↦
    isCompact_Icc.exists_bound_of_continuousOn ((hc (1, 0) j).sub (hc (0, 0) j))
  choose C₂ hC₂ using fun j : Fin 8 ↦
    isCompact_Icc.exists_bound_of_continuousOn ((hc (0, 1) j).sub (hc (0, 0) j))
  set U : ℝ := max uMax 0
  have hU : 0 ≤ U := le_max_right uMax 0
  let B : Fin 8 → ℝ := fun j ↦ max (C₀ j) 0 + U * max (C₁ j) 0 + U * max (C₂ j) 0
  have hB_nn : ∀ j : Fin 8, 0 ≤ B j := fun j ↦ by dsimp only [B]; positivity
  refine ⟨∑ j : Fin 8, B j, Finset.sum_nonneg fun j _ ↦ hB_nn j, ?_⟩
  obtain ⟨hu1_b, hu2_b⟩ := ae_abs_u_le_max_of_admissible hu
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu1_b, hu2_b] with t ht hu1 hu2 v
  have hbasis : ∀ j : Fin 8, ‖adjointField r 0 0 (x t) (u t) (e j)‖ ≤ B j := fun j ↦ by
    rw [adjointField_eq_affine_control r 0 0 (x t) (u t) (e j)]
    set a₀ := adjointField r 0 0 (x t) (0, 0) (e j)
    set a₁ := adjointField r 0 0 (x t) (1, 0) (e j) - a₀
    set a₂ := adjointField r 0 0 (x t) (0, 1) (e j) - a₀
    have h1 := norm_add_le (a₀ + (u t).1 • a₁) ((u t).2 • a₂)
    have h2 := norm_add_le a₀ ((u t).1 • a₁)
    simp only [norm_smul, Real.norm_eq_abs] at h1 h2
    have ha₁ : ‖a₁‖ ≤ max (C₁ j) 0 := (hC₁ j t ht).trans (le_max_left (C₁ j) 0)
    have ha₂ : ‖a₂‖ ≤ max (C₂ j) 0 := (hC₂ j t ht).trans (le_max_left (C₂ j) 0)
    have hm1 : |(u t).1| * ‖a₁‖ ≤ U * max (C₁ j) 0 := mul_le_mul hu1 ha₁ (norm_nonneg _) hU
    have hm2 : |(u t).2| * ‖a₂‖ ≤ U * max (C₂ j) 0 := mul_le_mul hu2 ha₂ (norm_nonneg _) hU
    have hm0 : ‖a₀‖ ≤ max (C₀ j) 0 := (hC₀ j t ht).trans (le_max_left (C₀ j) 0)
    dsimp only [B]
    linarith
  rw [adjointField_zero_eq_sum_single r (x t) (u t) v, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hvj : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  exact mul_le_mul (hbasis j) hvj (abs_nonneg _) (hB_nn j)

private lemma gradient_sndL_aug (z : WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)) :
    gradient (fun y : WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ) ↦ (WithLp.ofLp y).2) z =
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 8)), (1 : ℝ)) := by
  let E := WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)
  let pr₂ : E →L[ℝ] ℝ := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ
  have hd : InnerProductSpace.toDual ℝ E
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 8)), (1 : ℝ))) = pr₂ := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    change inner ℝ (0 : EuclideanSpace ℝ (Fin 8)) (WithLp.ofLp v).1 +
      inner ℝ (1 : ℝ) (WithLp.ofLp v).2 = (WithLp.ofLp v).2
    rw [inner_zero_left, zero_add]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_one]
  have hgrad : HasGradientAt (fun y : E ↦ pr₂ y)
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 8)), (1 : ℝ))) z := by
    rw [hasGradientAt_iff_hasFDerivAt, hd]
    exact pr₂.hasFDerivAt
  exact hgrad.gradient

private lemma adjoint_fderiv_augmentedCutoffField {r : ZikaRates} (hr : PositiveRates r)
    (w₁ w₂ w₃ w₄ : ℝ) {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {uMax : ℝ} {z : WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)}
    (hz : (WithLp.ofLp z).1 ∈ InvariantBox r x₀)
    (v : Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax)
    (q : WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)) :
    (fderiv ℝ (fun y ↦ augmentedCutoffField r hr w₁ w₂ w₃ w₄ x₀ hx₀ (y, v)) z).adjoint q =
      WithLp.toLp 2
        ((fderiv ℝ (fun y ↦ controlledField r y (v.1.1, v.2.1)) (WithLp.ofLp z).1).adjoint
            (WithLp.ofLp q).1 +
          (WithLp.ofLp q).2 •
            gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y (v.1.1, v.2.1)) (WithLp.ofLp z).1,
          (0 : ℝ)) := by
  let E₀ := EuclideanSpace ℝ (Fin 8)
  let E := WithLp 2 (E₀ × ℝ)
  let pr₁ : E →L[ℝ] E₀ := WithLp.fstL 2 ℝ E₀ ℝ
  let emb : (E₀ × ℝ) ≃L[ℝ] E := (WithLp.prodContinuousLinearEquiv 2 ℝ E₀ ℝ).symm
  let x : E₀ := pr₁ z
  let uv : ℝ × ℝ := (v.1.1, v.2.1)
  have hbio := invariantBox_subset_biologicalDomain hr hx₀ hz
  have hN : totalWomen x ≠ 0 := ((mem_biologicalDomain_iff r x).mp hbio).2.1.ne'
  have hK : r.K ≠ 0 := hr.K_pos.ne'
  have hbump_ev : ∀ᶠ y : E in 𝓝 z, cutoffBump r hr x₀ hx₀ (WithLp.ofLp y).1 = 1 :=
    pr₁.continuous.continuousAt.eventually
      (cutoffBump_eventuallyEq_one_of_mem_invariantBox hr hx₀ hz)
  have heq : (fun y : E ↦ augmentedCutoffField r hr w₁ w₂ w₃ w₄ x₀ hx₀ (y, v)) =ᶠ[𝓝 z]
      fun y : E ↦ emb (controlledField r (pr₁ y) uv, runningCost w₁ w₂ w₃ w₄ (pr₁ y) uv) := by
    filter_upwards [hbump_ev] with y hy
    rw [augmentedCutoffField_apply, hy, one_smul, one_mul]
    apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    change w₁ * (pr₁ y) 1 + w₂ * totalAdultMosquitoes (pr₁ y) + w₃ * v.1.1 ^ 2 + w₄ * v.2.1 ^ 2 =
      runningCost w₁ w₂ w₃ w₄ (pr₁ y) uv
    rw [runningCost_apply]
  let Fx : E₀ →L[ℝ] E₀ := fderiv ℝ (fun y ↦ controlledField r y uv) x
  let Lx : E₀ →L[ℝ] ℝ := fderiv ℝ (fun y ↦ runningCost w₁ w₂ w₃ w₄ y uv) x
  have hFx : HasFDerivAt (fun y : E ↦ controlledField r (pr₁ y) uv) (Fx.comp pr₁) z :=
    HasFDerivAt.comp (g := fun y ↦ controlledField r y uv) z
      (differentiableAt_controlledField r hN hK uv).hasFDerivAt pr₁.hasFDerivAt
  have hLx : HasFDerivAt (fun y : E ↦ runningCost w₁ w₂ w₃ w₄ (pr₁ y) uv) (Lx.comp pr₁) z :=
    HasFDerivAt.comp (g := fun y ↦ runningCost w₁ w₂ w₃ w₄ y uv) z
      (differentiableAt_runningCost w₁ w₂ w₃ w₄ x uv).hasFDerivAt pr₁.hasFDerivAt
  have hAug : HasFDerivAt (fun y : E ↦ augmentedCutoffField r hr w₁ w₂ w₃ w₄ x₀ hx₀ (y, v))
      (emb.toContinuousLinearMap.comp ((Fx.comp pr₁).prod (Lx.comp pr₁))) z :=
    (emb.hasFDerivAt.comp z (hFx.prodMk hLx)).congr_of_eventuallyEq heq
  rw [hAug.fderiv]
  refine ext_inner_right ℝ fun δz ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℝ (WithLp.ofLp q).1 (Fx (WithLp.ofLp δz).1) +
      inner ℝ (WithLp.ofLp q).2 (Lx (WithLp.ofLp δz).1) =
    inner ℝ (Fx.adjoint (WithLp.ofLp q).1 +
        (WithLp.ofLp q).2 • gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y uv) x)
      (WithLp.ofLp δz).1 + inner ℝ (0 : ℝ) (WithLp.ofLp δz).2
  have hL_eq : Lx = InnerProductSpace.toDual ℝ E₀
      (gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y uv) x) :=
    (differentiableAt_runningCost w₁ w₂ w₃ w₄ x uv).hasFDerivAt.unique
      (hasFDerivAt_iff_hasGradientAt.mp
        (differentiableAt_runningCost w₁ w₂ w₃ w₄ x uv).hasFDerivAt).hasFDerivAt
  have hL_inner : Lx (WithLp.ofLp δz).1 =
      inner ℝ (gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y uv) x) (WithLp.ofLp δz).1 := by
    rw [hL_eq, InnerProductSpace.toDual_apply_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, hL_inner, inner_add_left, inner_smul_left,
    inner_zero_left, add_zero]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma intervalIntegral_congr_of_ae_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {tf a b : ℝ} (ha : a ∈ Icc 0 tf) (hb : b ∈ Icc 0 tf)
    {f g : ℝ → E} (h : ∀ᵐ s ∂volume.restrict (Icc 0 tf), f s = g s) :
    (∫ s in a..b, f s) = ∫ s in a..b, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc a b ⊆ Icc 0 tf := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with s hs hsu
  exact hs (hsub hsu)

private lemma inner_augmentedCutoffField_of_mem_invariantBox {r : ZikaRates}
    (hr : PositiveRates r) (w₁ w₂ w₃ w₄ : ℝ) {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hx₀ : x₀ ∈ BiologicalDomain r) {uMax μ : ℝ}
    {z p_t : WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)} {x lam_t : EuclideanSpace ℝ (Fin 8)}
    (hz_box : (WithLp.ofLp z).1 ∈ InvariantBox r x₀) (hz_eq : (WithLp.ofLp z).1 = x)
    (hp₁ : (WithLp.ofLp p_t).1 = (-μ) • lam_t) (hp₂ : (WithLp.ofLp p_t).2 = -μ)
    (v : Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax) :
    inner ℝ p_t (augmentedCutoffField r hr w₁ w₂ w₃ w₄ x₀ hx₀ (z, v)) =
      (-μ) * zikaHamiltonian r w₁ w₂ w₃ w₄ x lam_t (v.1.1, v.2.1) := by
  rw [augmentedCutoffField_apply, WithLp.prod_inner_apply]
  change inner ℝ (WithLp.ofLp p_t).1
      (cutoffBump r hr x₀ hx₀ (WithLp.ofLp z).1 •
        controlledField r (WithLp.ofLp z).1 (v.1.1, v.2.1)) +
    inner ℝ (WithLp.ofLp p_t).2
      (cutoffBump r hr x₀ hx₀ (WithLp.ofLp z).1 *
          (w₁ * (WithLp.ofLp z).1 1 + w₂ * totalAdultMosquitoes (WithLp.ofLp z).1) +
        w₃ * v.1.1 ^ 2 + w₄ * v.2.1 ^ 2) = _
  rw [cutoffBump_eq_one_of_mem_invariantBox hr hx₀ hz_box, one_smul, one_mul, hz_eq, hp₁, hp₂,
    inner_smul_left, zikaHamiltonian_apply, runningCost_apply]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

/-! ### Pontryagin Maximum Principle Necessary Conditions -/

/-- If `(u_star, x_star)` minimizes `objectiveFunctional w₁ w₂ w₃ w₄ tf` over all admissible
control-trajectory pairs on `[0, tf]` starting from `x₀ ∈ BiologicalDomain r` with
`PositiveRates r`, `0 < tf`, `0 ≤ uMax ≤ 1`, `0 < w₃`, and `0 < w₄`, then there exists an
absolutely continuous costate trajectory `lam : ℝ → EuclideanSpace ℝ (Fin 8)` satisfying terminal
transversality `lam tf = 0`, the backward integral and almost-everywhere differential adjoint
equations driven by `adjointField`, almost-everywhere minimization of `zikaHamiltonian` over
`ControlBox uMax`, and the almost-everywhere feedback formulas `optimalControl₁` and
`optimalControl₂`. -/
theorem pontryagin_necessary_conditions {r : ZikaRates} (hr : PositiveRates r)
    {w₁ w₂ w₃ w₄ tf uMax : ℝ} (hw₃ : 0 < w₃) (hw₄ : 0 < w₄)
    (htf : 0 < tf) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {u_star : ℝ → ℝ × ℝ} {x_star : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hu_star : IsAdmissibleControl tf uMax u_star)
    (hx_star : IsStateTrajectory r tf x₀ u_star x_star)
    (h_opt : ∀ (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl tf uMax u → IsStateTrajectory r tf x₀ u x →
      objectiveFunctional w₁ w₂ w₃ w₄ tf x_star u_star ≤
        objectiveFunctional w₁ w₂ w₃ w₄ tf x u) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8),
      AbsolutelyContinuousOnInterval lam 0 tf ∧
      lam tf = 0 ∧
      (∀ t ∈ Icc 0 tf,
        lam t = -∫ s in t..tf, adjointField r w₁ w₂ (x_star s) (u_star s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt lam (adjointField r w₁ w₂ (x_star t) (u_star t) (lam t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        IsMinOn (zikaHamiltonian r w₁ w₂ w₃ w₄ (x_star t) (lam t)) (ControlBox uMax) (u_star t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        (u_star t).1 = optimalControl₁ r w₃ uMax (x_star t) (lam t) ∧
        (u_star t).2 = optimalControl₂ w₄ uMax (x_star t) (lam t)) := by
  let E₀ := EuclideanSpace ℝ (Fin 8)
  let E := WithLp 2 (E₀ × ℝ)
  let U := Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax
  let pr₁ : E →L[ℝ] E₀ := WithLp.fstL 2 ℝ E₀ ℝ
  let pr₂ : E →L[ℝ] ℝ := WithLp.sndL 2 ℝ E₀ ℝ
  obtain ⟨M, L, hf_aug⟩ :=
    exists_isRegularControlField_augmentedCutoffField hr w₁ w₂ w₃ w₄ hx₀ (uMax := uMax)
  let u_bar : Dynamics.EkelandControl 0 tf U := toEkelandControl huMax0 u_star hu_star
  let z₀ : E := WithLp.toLp 2 (x₀, (0 : ℝ))
  let φ : E → ℝ := fun z ↦ (WithLp.ofLp z).2
  let C : Set (WithLp 2 (E × E)) := WithLp.ofLp ⁻¹' ({z₀} ×ˢ (Set.univ : Set E))
  have hC : IsClosed C := (isClosed_singleton.prod isClosed_univ).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous
  let z_bar := Dynamics.controlTraj hf_aug htf.le z₀ u_bar
  let x_bar : ℝ → E₀ := fun t ↦ (WithLp.ofLp (z_bar t)).1
  let u_bar_raw : ℝ → ℝ × ℝ := fun t ↦ ((u_bar.rep t).1.1, (u_bar.rep t).2.1)
  obtain ⟨hx_bar_box, hx_bar_traj, hz_bar_cost⟩ :=
    augmentedCutoffTraj_fst_eq_and_snd_eq hr hx₀ htf.le huMax0 huMax1 hf_aug u_bar
  have hu_bar_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), u_bar_raw t = u_star t :=
    toEkelandControl_rep_ae huMax0 hu_star
  have h0_mem : (0 : ℝ) ∈ Icc 0 tf := left_mem_Icc.mpr htf.le
  have htf_mem : tf ∈ Icc 0 tf := right_mem_Icc.mpr htf.le
  have hx_bar_traj_star : IsStateTrajectory r tf x₀ u_star x_bar := by
    rcases (isStateTrajectory_iff r tf x₀ u_bar_raw x_bar).mp hx_bar_traj with
      ⟨hac, hx0_eq, hxN, hx_int⟩
    refine (isStateTrajectory_iff r tf x₀ u_star x_bar).mpr ⟨hac, hx0_eq, hxN, fun t ht ↦ ?_⟩
    rw [hx_int t ht]; congr 1
    exact intervalIntegral_congr_of_ae_Icc h0_mem ht
      (hu_bar_ae.mono fun s hs ↦ by rw [hs])
  have hx_eq : EqOn x_bar x_star (Icc 0 tf) :=
    eqOn_stateTrajectory hr htf.le huMax0 huMax1 hx₀ hu_star hx_bar_traj_star hx_star
  have hφ_zbar : φ (z_bar tf) = objectiveFunctional w₁ w₂ w₃ w₄ tf x_star u_star := by
    change (WithLp.ofLp (z_bar tf)).2 = _
    rw [hz_bar_cost, objectiveFunctional_apply, objectiveFunctional_apply]
    refine intervalIntegral_congr_of_ae_Icc h0_mem htf_mem ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_bar_ae] with s hs_mem hs
    change runningCost w₁ w₂ w₃ w₄ (x_bar s) (u_bar_raw s) = _
    rw [hx_eq hs_mem, hs]
  have h_feas : WithLp.toLp 2 (z_bar 0, z_bar tf) ∈ C :=
    ⟨Dynamics.controlTraj_initial hf_aug htf.le z₀ u_bar, trivial⟩
  have h_opt_mayer : ∀ (y₀ : E) (u : Dynamics.EkelandControl 0 tf U),
      WithLp.toLp 2 (y₀, Dynamics.controlTraj hf_aug htf.le y₀ u tf) ∈ C →
        φ (z_bar tf) ≤ φ (Dynamics.controlTraj hf_aug htf.le y₀ u tf) := by
    intro y₀ u hmem; rcases hmem with ⟨rfl, -⟩
    obtain ⟨_, hx_u, hcost_u⟩ :=
      augmentedCutoffTraj_fst_eq_and_snd_eq hr hx₀ htf.le huMax0 huMax1 hf_aug u
    rw [hφ_zbar]; change _ ≤ (WithLp.ofLp (Dynamics.controlTraj hf_aug htf.le z₀ u tf)).2
    rw [hcost_u]; exact h_opt _ _ (ekelandControl_rep_isAdmissibleControl u) hx_u
  obtain ⟨μ, p, hμ_nn, hnontriv, hp_ac, hp_sol, htrans, hmax⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon htf hf_aug pr₂.contDiff hC z₀ u_bar
      h_feas h_opt_mayer
  have hptf : p tf = WithLp.toLp 2 ((0 : E₀), -μ) := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans
    have h2 := htrans.2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at h2
    change -(p tf) - μ • gradient φ (z_bar tf) = 0 at h2
    rw [gradient_sndL_aug (z_bar tf)] at h2
    have hp_eq : p tf = -(μ • WithLp.toLp 2 ((0 : E₀), (1 : ℝ))) := by
      rw [← neg_inj, neg_neg, sub_eq_zero.mp h2]
    rw [hp_eq]; exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn fun h0 ↦ hnontriv (by
    rw [← h0, hptf, ← h0, neg_zero]
    rw [show (WithLp.toLp 2 ((0 : E₀), (0 : ℝ)) : E) = 0 from rfl, norm_zero, add_zero])
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have hp_cont : ContinuousOn p (Icc 0 tf) := by
    simpa only [uIcc_of_le htf.le] using hp_ac.continuousOn'
  have hadj_int : IntegrableOn
      (fun s ↦ (Dynamics.controlJacobian hf_aug htf.le z₀ u_bar s).adjoint (p s)) (Icc 0 tf) :=
    ((ODE.isCaratheodoryLipschitzOn_neg_adjoint htf.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf_aug htf.le z₀ u_bar)
      (Dynamics.integrableOn_norm_controlJacobian hf_aug htf.le z₀ u_bar)
      (integrableOn_const (C := (0 : E)) (hs := measure_Icc_lt_top.ne))).integrableOn_comp
      hp_cont).neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc
  have hp_snd : ∀ t ∈ Icc 0 tf, (WithLp.ofLp (p t)).2 = -μ := fun t ht ↦ by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hadj_int.mono_set (Icc_subset_Icc_left ht.1))
    have hproj := congrArg pr₂ (hp_sol t ht)
    rw [map_add, ← pr₂.intervalIntegral_comp_comm hi] at hproj
    have h0 : (∫ s in t..tf,
        pr₂ ((Dynamics.controlJacobian hf_aug htf.le z₀ u_bar s).adjoint (p s))) = 0 := by
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ht.2] at hs
      rw [Dynamics.controlJacobian_def, adjoint_fderiv_augmentedCutoffField hr w₁ w₂ w₃ w₄ hx₀
        (hx_bar_box s ⟨ht.1.trans hs.1, hs.2⟩) (u_bar.rep s) (p s)]; rfl
    change (WithLp.ofLp (p t)).2 = (WithLp.ofLp (p tf)).2 + _ at hproj
    rwa [hptf, h0, add_zero] at hproj
  let lam : ℝ → E₀ := fun t ↦ (-μ⁻¹) • (WithLp.ofLp (p t)).1
  have hp_fst_eq : ∀ t, (WithLp.ofLp (p t)).1 = (-μ) • lam t := fun t ↦ by
    dsimp only [lam]; rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hμ_ne, one_smul]
  have hlam_ac : AbsolutelyContinuousOnInterval lam 0 tf :=
    hp_ac.comp_of_contDiffAt (φ := (-μ⁻¹) • pr₁) fun _ _ ↦ ((-μ⁻¹) • pr₁).contDiff.contDiffAt
  have hlam_tf : lam tf = 0 := by
    change (-μ⁻¹) • (WithLp.ofLp (p tf)).1 = 0; rw [hptf]; exact smul_zero _
  have hlam_int : ∀ t ∈ Icc 0 tf,
      lam t = -∫ s in t..tf, adjointField r w₁ w₂ (x_star s) (u_star s) (lam s) := fun t ht ↦ by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hadj_int.mono_set (Icc_subset_Icc_left ht.1))
    have hproj := congrArg pr₁ (hp_sol t ht)
    rw [map_add, ← pr₁.intervalIntegral_comp_comm hi] at hproj
    change (WithLp.ofLp (p t)).1 = (WithLp.ofLp (p tf)).1 + _ at hproj
    have htf1 : (WithLp.ofLp (p tf)).1 = 0 := by rw [hptf]
    rw [htf1, zero_add] at hproj
    have hint_eq : (∫ s in t..tf,
        pr₁ ((Dynamics.controlJacobian hf_aug htf.le z₀ u_bar s).adjoint (p s))) =
        ∫ s in t..tf, μ • adjointField r w₁ w₂ (x_star s) (u_star s) (lam s) := by
      refine intervalIntegral_congr_of_ae_Icc ht htf_mem ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_bar_ae] with s hs_mem hs
      have hNs : totalWomen (x_bar s) ≠ 0 :=
        ((mem_biologicalDomain_iff r (x_bar s)).mp
          (invariantBox_subset_biologicalDomain hr hx₀ (hx_bar_box s hs_mem))).2.1.ne'
      rw [Dynamics.controlJacobian_def, adjoint_fderiv_augmentedCutoffField hr w₁ w₂ w₃ w₄ hx₀
        (hx_bar_box s hs_mem) (u_bar.rep s) (p s)]
      change (fderiv ℝ (fun y ↦ controlledField r y (u_bar_raw s)) (x_bar s)).adjoint
          (WithLp.ofLp (p s)).1 +
        (WithLp.ofLp (p s)).2 •
          gradient (fun y ↦ runningCost w₁ w₂ w₃ w₄ y (u_bar_raw s)) (x_bar s) = _
      rw [hp_fst_eq s, hp_snd s hs_mem, map_smul, ← smul_add,
        adjoint_fderiv_controlledField_add_grad r w₁ w₂ w₃ w₄ hNs hr.K_pos.ne'
          (u_bar_raw s) (lam s),
        smul_neg, neg_smul, neg_neg, hx_eq hs_mem, hs]
    rw [hint_eq, intervalIntegral.integral_smul] at hproj
    dsimp only [lam]; rw [hproj, smul_smul, neg_mul, inv_mul_cancel₀ hμ_ne, neg_one_smul]
  rcases (isStateTrajectory_iff r tf x₀ u_star x_star).mp hx_star with ⟨hx_star_ac, _, hx_N, _⟩
  have hadj_star_int : IntegrableOn
      (fun s ↦ adjointField r w₁ w₂ (x_star s) (u_star s) (lam s)) (Icc 0 tf) :=
    integrableOn_adjointField hr.K_pos.ne' w₁ w₂ hu_star
      (by simpa only [uIcc_of_le htf.le] using hx_star_ac.continuousOn') hx_N
      (by simpa only [uIcc_of_le htf.le] using hlam_ac.continuousOn')
  have hlam_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt lam (adjointField r w₁ w₂ (x_star t) (u_star t) (lam t)) t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      htf.le hadj_star_int).mpr fun t ht ↦ by rw [hlam_tf, zero_sub]; exact hlam_int t ht).2
  have hmin_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      IsMinOn (zikaHamiltonian r w₁ w₂ w₃ w₄ (x_star t) (lam t)) (ControlBox uMax) (u_star t) := by
    filter_upwards [hmax, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hmax_t hu_t ht
    rw [isMinOn_iff]; intro w hw
    rcases (mem_controlBox_iff uMax w).mp hw with ⟨hw1, hw2⟩
    let vw : U := (⟨w.1, hw1⟩, ⟨w.2, hw2⟩)
    have hle := hmax_t vw
    rw [inner_augmentedCutoffField_of_mem_invariantBox hr w₁ w₂ w₃ w₄ hx₀ (hx_bar_box t ht)
        (hx_eq ht) (hp_fst_eq t) (hp_snd t ht) vw,
      inner_augmentedCutoffField_of_mem_invariantBox hr w₁ w₂ w₃ w₄ hx₀ (hx_bar_box t ht)
        (hx_eq ht) (hp_fst_eq t) (hp_snd t ht) (u_bar.rep t)] at hle
    change (-μ) * zikaHamiltonian r w₁ w₂ w₃ w₄ (x_star t) (lam t) w ≤
      (-μ) * zikaHamiltonian r w₁ w₂ w₃ w₄ (x_star t) (lam t) (u_bar_raw t) at hle
    rw [hu_t] at hle; nlinarith
  have hu_char : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      (u_star t).1 = optimalControl₁ r w₃ uMax (x_star t) (lam t) ∧
      (u_star t).2 = optimalControl₂ w₄ uMax (x_star t) (lam t) := by
    filter_upwards [hmin_ae, ((isAdmissibleControl_iff tf uMax u_star).mp hu_star).2]
      with t hmin_t hut
    exact (isMinOn_zikaHamiltonian_iff r w₁ w₂ hw₃ hw₄ huMax0 (x_star t) (lam t) hut).mp hmin_t
  exact ⟨lam, hlam_ac, hlam_tf, hlam_int, hlam_deriv, hmin_ae, hu_char⟩

/-! ### Classical Interior Regularity Bootstrap -/

/-- Given a state trajectory `x_star` and an absolutely continuous costate `lam` solving the
backward adjoint integral equation whose control `u_star` satisfies the box-projected optimality
formulas almost everywhere on `[0, tf]` (`0 < tf`, `0 ≤ uMax`, `PositiveRates r`), the feedback
representative `u_cont` is continuous on `[0, tf]`, takes values in `ControlBox uMax` everywhere
on `[0, tf]`, agrees with `u_star` almost everywhere on `[0, tf]`, and upgrades both `x_star` and
`lam` to classically differentiable solutions on the open interval `(0, tf)`. -/
theorem pontryagin_classical_regularity {r : ZikaRates} (hr : PositiveRates r)
    {w₁ w₂ w₃ w₄ tf uMax : ℝ} (htf : 0 < tf) (huMax0 : 0 ≤ uMax)
    {x₀ : EuclideanSpace ℝ (Fin 8)} {u_star : ℝ → ℝ × ℝ}
    {x_star lam : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx_star : IsStateTrajectory r tf x₀ u_star x_star)
    (hlam_ac : AbsolutelyContinuousOnInterval lam 0 tf)
    (hlam_int : ∀ t ∈ Icc 0 tf,
      lam t = -∫ s in t..tf, adjointField r w₁ w₂ (x_star s) (u_star s) (lam s))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      (u_star t).1 = optimalControl₁ r w₃ uMax (x_star t) (lam t) ∧
      (u_star t).2 = optimalControl₂ w₄ uMax (x_star t) (lam t)) :
    let u_cont : ℝ → ℝ × ℝ := fun t ↦
      (optimalControl₁ r w₃ uMax (x_star t) (lam t), optimalControl₂ w₄ uMax (x_star t) (lam t))
    ContinuousOn u_cont (Icc 0 tf) ∧
    (∀ t ∈ Icc 0 tf, u_cont t ∈ ControlBox uMax) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 tf), u_cont t = u_star t) ∧
    (∀ t ∈ Ioo 0 tf, HasDerivAt x_star (controlledField r (x_star t) (u_cont t)) t) ∧
    (∀ t ∈ Ioo 0 tf, HasDerivAt lam (adjointField r w₁ w₂ (x_star t) (u_cont t) (lam t)) t) := by
  intro u_cont
  rcases (isStateTrajectory_iff r tf x₀ u_star x_star).mp hx_star with ⟨hx_ac, _, hx_N, hx_int⟩
  have hx_cont : ContinuousOn x_star (Icc 0 tf) := by
    simpa only [uIcc_of_le htf.le] using hx_ac.continuousOn'
  have hlam_cont : ContinuousOn lam (Icc 0 tf) := by
    simpa only [uIcc_of_le htf.le] using hlam_ac.continuousOn'
  have hu1_cont : ContinuousOn
      (fun t ↦ optimalControl₁ r w₃ uMax (x_star t) (lam t)) (Icc 0 tf) :=
    (continuousOn_optimalControl₁ r w₃ uMax).comp (hx_cont.prodMk hlam_cont)
      fun t ht ↦ ⟨(hx_N t ht).ne', trivial⟩
  have hu2_cont : ContinuousOn
      (fun t ↦ optimalControl₂ w₄ uMax (x_star t) (lam t)) (Icc 0 tf) :=
    (continuous_optimalControl₂ w₄ uMax).comp_continuousOn (hx_cont.prodMk hlam_cont)
  have hu_cont : ContinuousOn u_cont (Icc 0 tf) := hu1_cont.prodMk hu2_cont
  have hu_box : ∀ t ∈ Icc 0 tf, u_cont t ∈ ControlBox uMax := fun t _ ↦
    (mem_controlBox_iff uMax (u_cont t)).mpr
      ⟨optimalControl₁_mem_Icc r w₃ huMax0 (x_star t) (lam t),
        optimalControl₂_mem_Icc w₄ huMax0 (x_star t) (lam t)⟩
  have hu_eq_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), u_cont t = u_star t :=
    hu_ae.mono fun _ ⟨h1, h2⟩ ↦ Prod.ext h1.symm h2.symm
  let f_cont : ℝ → EuclideanSpace ℝ (Fin 8) := fun s ↦ controlledField r (x_star s) (u_cont s)
  let g_cont : ℝ → EuclideanSpace ℝ (Fin 8) :=
    fun s ↦ adjointField r w₁ w₂ (x_star s) (u_cont s) (lam s)
  have hf_cont : ContinuousOn f_cont (Icc 0 tf) :=
    (continuousOn_controlledField r hr.K_pos.ne').comp (hx_cont.prodMk hu_cont)
      fun s hs ↦ ⟨(hx_N s hs).ne', trivial⟩
  have hg_cont : ContinuousOn g_cont (Icc 0 tf) :=
    (continuousOn_adjointField r w₁ w₂ hr.K_pos.ne').comp
      ((hx_cont.prodMk hu_cont).prodMk hlam_cont)
      fun s hs ↦ ⟨⟨(hx_N s hs).ne', trivial⟩, trivial⟩
  have hx_int_cont : ∀ τ ∈ Icc 0 tf, x_star τ = x₀ + ∫ s in (0 : ℝ)..τ, f_cont s := fun τ hτ ↦ by
    rw [hx_int τ hτ]; congr 1
    exact intervalIntegral_congr_of_ae_Icc (left_mem_Icc.mpr htf.le) hτ
      (hu_eq_ae.mono fun s hs ↦ by dsimp only [f_cont]; rw [hs])
  have hlam_int_cont : ∀ τ ∈ Icc 0 tf, lam τ = -∫ s in τ..tf, g_cont s := fun τ hτ ↦ by
    rw [hlam_int τ hτ]; congr 1
    exact intervalIntegral_congr_of_ae_Icc hτ (right_mem_Icc.mpr htf.le)
      (hu_eq_ae.mono fun s hs ↦ by dsimp only [g_cont]; rw [hs])
  refine ⟨hu_cont, hu_box, hu_eq_ae, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnhds : Icc 0 tf ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hf_cont.aestronglyMeasurable measurableSet_Icc) hnhds)
      ((hf_cont t ⟨ht.1.le, ht.2.le⟩).continuousAt hnhds)
    exact (hftc.const_add x₀).congr_of_eventuallyEq (Eventually.mono hnhds hx_int_cont)
  · have hnhds : Icc 0 tf ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hftc := (intervalIntegral.integral_hasDerivAt_left
      ((hg_cont.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hg_cont.aestronglyMeasurable measurableSet_Icc) hnhds)
      ((hg_cont t ⟨ht.1.le, ht.2.le⟩).continuousAt hnhds)).neg
    rw [neg_neg] at hftc
    exact hftc.congr_of_eventuallyEq (Eventually.mono hnhds hlam_int_cont)

/-! ### Uniqueness of the Adjoint Costate on `[0, tf]` -/

/-- Uniqueness on `[0, tf]` of continuous costate trajectories solving the backward adjoint
integral equation with terminal condition zero for a given admissible control `u` and continuous
state trajectory `x` satisfying `0 < totalWomen (x t)` on `[0, tf]`. -/
theorem eqOn_adjoint_of_terminal_zero {r : ZikaRates} (hr : PositiveRates r)
    {w₁ w₂ tf uMax : ℝ} (htf : 0 ≤ tf)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl tf uMax u)
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hx_cont : ContinuousOn x (Icc 0 tf))
    (hx_N : ∀ t ∈ Icc 0 tf, 0 < totalWomen (x t))
    {lam₁ lam₂ : ℝ → EuclideanSpace ℝ (Fin 8)}
    (h1_cont : ContinuousOn lam₁ (Icc 0 tf)) (h2_cont : ContinuousOn lam₂ (Icc 0 tf))
    (h1_int : ∀ t ∈ Icc 0 tf, lam₁ t = -∫ s in t..tf, adjointField r w₁ w₂ (x s) (u s) (lam₁ s))
    (h2_int : ∀ t ∈ Icc 0 tf, lam₂ t = -∫ s in t..tf, adjointField r w₁ w₂ (x s) (u s) (lam₂ s)) :
    EqOn lam₁ lam₂ (Icc 0 tf) := by
  have hg₁_int := integrableOn_adjointField hr.K_pos.ne' w₁ w₂ hu hx_cont hx_N h1_cont
  have hg₂_int := integrableOn_adjointField hr.K_pos.ne' w₁ w₂ hu hx_cont hx_N h2_cont
  obtain ⟨K, hK_nn, hK_bd⟩ :=
    exists_ae_linear_bound_adjointField_zero hr.K_pos.ne' hu hx_cont hx_N
  have hK_all : ∀ᵐ s ∂volume, s ∈ Icc 0 tf →
      ∀ v : EuclideanSpace ℝ (Fin 8), ‖adjointField r 0 0 (x s) (u s) v‖ ≤ K * ‖v‖ :=
    (ae_restrict_iff' measurableSet_Icc).mp hK_bd
  let d : ℝ → ℝ := fun t ↦ ‖lam₁ t - lam₂ t‖
  have hd_cont : ContinuousOn d (Icc 0 tf) := (h1_cont.sub h2_cont).norm
  have hdtf : d tf = 0 := by
    dsimp only [d]
    rw [h1_int tf (right_mem_Icc.mpr htf), h2_int tf (right_mem_Icc.mpr htf),
      intervalIntegral.integral_same, intervalIntegral.integral_same, sub_self, norm_zero]
  have hle : ∀ t ∈ Icc 0 tf, d t ≤ d tf + ∫ s in t..tf, K * d s := by
    intro t ht
    have hsub : Icc t tf ⊆ Icc 0 tf := Icc_subset_Icc_left ht.1
    have hi₁ : IntervalIntegrable
        (fun s ↦ adjointField r w₁ w₂ (x s) (u s) (lam₁ s)) volume t tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hg₁_int.mono_set hsub)
    have hi₂ : IntervalIntegrable
        (fun s ↦ adjointField r w₁ w₂ (x s) (u s) (lam₂ s)) volume t tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hg₂_int.mono_set hsub)
    have hdiff : lam₁ t - lam₂ t =
        -∫ s in t..tf, adjointField r 0 0 (x s) (u s) (lam₁ s - lam₂ s) := by
      rw [h1_int t ht, h2_int t ht, neg_sub_neg, ← intervalIntegral.integral_sub hi₂ hi₁,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← neg_sub, adjointField_sub_adjointField]
    have hKd_int : IntervalIntegrable (fun s ↦ K * d s) volume t tf :=
      ((continuousOn_const.mul hd_cont).mono hsub).intervalIntegrable_of_Icc ht.2
    have hnorm_ae : ∀ᵐ s ∂volume, s ∈ Ioc t tf →
        ‖adjointField r 0 0 (x s) (u s) (lam₁ s - lam₂ s)‖ ≤ K * d s := by
      filter_upwards [hK_all] with s hs hmem
      exact hs (hsub (Ioc_subset_Icc_self hmem)) (lam₁ s - lam₂ s)
    rw [hdtf, zero_add]
    dsimp only [d]
    rw [hdiff, norm_neg]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.2 hnorm_ae hKd_int
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hd_cont
    (integrableOn_const (C := K) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hK_nn) hle
  intro t ht
  have hdt0 : d t ≤ 0 := by simpa only [hdtf, zero_mul] using hgron t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hdt0)

end Papers.arxiv_2411_05843

end
