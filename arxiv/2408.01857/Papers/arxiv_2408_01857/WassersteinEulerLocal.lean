/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Karris, Evangelos A. Nikitopoulos,
   Ioannis G. Kevrekidis, Seungjoon Lee, Alexander Cloninger, "Using Linearized Optimal
   Transport to Predict the Evolution of Stochastic Particle Systems", arXiv:2408.01857,
   https://arxiv.org/abs/2408.01857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01857.TangentFields
public import PaperLib.MeasureTheory.OptimalTransport.CharacteristicFlow.Representation
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wasserstein Euler Method and Second-Order Local Truncation Error (`arXiv:2408.01857`, §3.2)

This module formalizes the first part of Section 3.2 (`L441–545`) of Karris, Nikitopoulos,
Kevrekidis, Lee, and Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of
Stochastic Particle Systems*, `arXiv:2408.01857` (2025-11-16):

1. **Wasserstein Euler iteration (`eqn:wp-euler-method`, L450–451)**:
   `wassersteinEulerSeq`, `wassersteinEulerSeq_def`, `wassersteinEulerSeq_zero`,
   `wassersteinEulerSeq_succ`, `coe_wassersteinEulerSeq_succ`, and
   `wassersteinEulerSeq_succ_eq_wassExp`.
2. **Characteristic-flow solution representation (`lem:cty-soln-rep`, L491–510)**:
   `isLocalCaratheodoryField_of_eLip`, `isLocalCaratheodoryField_of_bounds`,
   `isLocalCaratheodoryField_of_real_sup_lip`, `continuousOn_toFiniteMeasure_of_ac`,
   `continuity_eq_nonautFlow_rep_of_isLocalCaratheodoryField`, `continuity_eq_nonautFlow_rep`,
   `eq_map_nonautFlow_of_isContinuityEquation`, `eq_map_nonautFlow_of_isContinuityEquation_Ico`,
   and `ae_nonautFlow_trans_on_Icc`.
3. **Second-order local truncation error (`lem:lte-second-order`, L512–545)**:
   `wasserstein_euler_lte_second_order_of_isLocalCaratheodoryField` and
   `wasserstein_euler_lte_second_order`, proving both `MemLp (v t) 2 (μ t)` and the `O(H²)` local
   truncation bound without extra unpapered hypotheses.

## Main declarations

* `Papers.arxiv_2408_01857.wassersteinEulerSeq`,
  `Papers.arxiv_2408_01857.wassersteinEulerSeq_succ_eq_wassExp`
* `Papers.arxiv_2408_01857.isLocalCaratheodoryField_of_real_sup_lip`,
  `Papers.arxiv_2408_01857.continuity_eq_nonautFlow_rep_of_isLocalCaratheodoryField`,
  `Papers.arxiv_2408_01857.continuity_eq_nonautFlow_rep`,
  `Papers.arxiv_2408_01857.eq_map_nonautFlow_of_isContinuityEquation`,
  `Papers.arxiv_2408_01857.eq_map_nonautFlow_of_isContinuityEquation_Ico`,
  `Papers.arxiv_2408_01857.ae_nonautFlow_trans_on_Icc`
* `Papers.arxiv_2408_01857.wasserstein_euler_lte_second_order_of_isLocalCaratheodoryField`,
  `Papers.arxiv_2408_01857.wasserstein_euler_lte_second_order`

## Source correspondence

* `ArXivSubmission20251116.tex` (`L441–545`, §3.2):
  `eqn:wp-euler-method`, `lem:cty-soln-rep`, and `lem:lte-second-order`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01857

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

section WassersteinEulerMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Wasserstein Euler iteration (`eqn:wp-euler-method`, L450–451)**:
for step size `H : ℝ`, vector-field map `F : ℝ → P₂(E) → E → E`, and initial measure `μ₀`,
`μ_{(0)} = μ₀` and `μ_{(n+1)} = (id + H • F(nH, μ_{(n)}))_# μ_{(n)}`, using
`MeasureTheory.tangentPushforward`. -/
@[nolint defsWithUnderscore]
def wassersteinEulerSeq (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E) (H : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 E) : ℕ → TauCeti.WassersteinSpace 2 E :=
  Nat.rec μ₀ fun n μn ↦ MeasureTheory.tangentPushforward μn (F ((n : ℝ) * H) μn) H

/-- Definitional unfolding of `wassersteinEulerSeq`. -/
theorem wassersteinEulerSeq_def (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E) (H : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 E) :
    wassersteinEulerSeq F H μ₀ =
      Nat.rec μ₀ fun n μn ↦ MeasureTheory.tangentPushforward μn (F ((n : ℝ) * H) μn) H := by
  rfl

/-- Base step `μ_{(0)} = μ₀` of `wassersteinEulerSeq`. -/
@[simp]
theorem wassersteinEulerSeq_zero (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E) (H : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 E) :
    wassersteinEulerSeq F H μ₀ 0 = μ₀ := by
  rfl

/-- Recursive step `μ_{(n+1)} = tangentPushforward μ_{(n)} (F (n * H) μ_{(n)}) H`. -/
@[simp]
theorem wassersteinEulerSeq_succ (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E) (H : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 E) (n : ℕ) :
    wassersteinEulerSeq F H μ₀ (n + 1) =
      MeasureTheory.tangentPushforward (wassersteinEulerSeq F H μ₀ n)
        (F ((n : ℝ) * H) (wassersteinEulerSeq F H μ₀ n)) H := by
  rfl

/-- Underlying Borel measure of `wassersteinEulerSeq F H μ₀ (n + 1)` when the step vector field
lies in `L²(μ_{(n)})`. -/
theorem coe_wassersteinEulerSeq_succ (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E) (H : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 E) (n : ℕ)
    (hmem : MemLp (F ((n : ℝ) * H) (wassersteinEulerSeq F H μ₀ n)) 2
      ((wassersteinEulerSeq F H μ₀ n : ProbabilityMeasure E) : Measure E)) :
    ((wassersteinEulerSeq F H μ₀ (n + 1) : ProbabilityMeasure E) : Measure E) =
      ((wassersteinEulerSeq F H μ₀ n : ProbabilityMeasure E) : Measure E).map
        (fun x ↦ x + H • F ((n : ℝ) * H) (wassersteinEulerSeq F H μ₀ n) x) := by
  rw [wassersteinEulerSeq_succ, MeasureTheory.tangentPushforward_of_memLp _ _ hmem,
    MeasureTheory.coe_wassersteinPushforwardLinear]

/-- Expression of the Wasserstein Euler step via `wassExp` (`eqn:wp-euler-method`, L451):
`μ_{(n+1)} = exp_{μ_{(n)}}(H • F(nH, μ_{(n)}))` whenever `F(nH, μ_{(n)}) ∈ L²(μ_{(n)})`. -/
theorem wassersteinEulerSeq_succ_eq_wassExp (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    (H : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) (n : ℕ)
    (hmem : MemLp (F ((n : ℝ) * H) (wassersteinEulerSeq F H μ₀ n)) 2
      ((wassersteinEulerSeq F H μ₀ n : ProbabilityMeasure E) : Measure E)) :
    wassersteinEulerSeq F H μ₀ (n + 1) =
      wassExp (wassersteinEulerSeq F H μ₀ n)
        (H • F ((n : ℝ) * H) (wassersteinEulerSeq F H μ₀ n)) (hmem.const_smul H) := by
  rw [wassersteinEulerSeq_succ, MeasureTheory.tangentPushforward_of_memLp _ _ hmem,
    ← wassExp_smul_eq_wassersteinPushforwardLinear]

end WassersteinEulerMethod

section CaratheodoryBridges

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Construct `ODE.IsLocalCaratheodoryField` from joint measurability, integrable `⨆ x ∈ B`,
integrable `ℝ≥0∞`-valued Lipschitz quotient on compact sets `B`, and a.e. continuity on `B`. -/
theorem isLocalCaratheodoryField_of_eLip [BorelSpace E] [SecondCountableTopology E]
    {v : ℝ → E → E} {a b : ℝ}
    (hm : Measurable (Function.uncurry v))
    (hsup : ∀ B : Set E, IsCompact B → (∫⁻ t in Ioo a b, ⨆ x ∈ B, ‖v t x‖ₑ) < ∞)
    (hlip : ∀ B : Set E, IsCompact B →
      (∫⁻ t in Ioo a b, ⨆ x ∈ B, ⨆ y ∈ B, edist (v t x) (v t y) / edist x y) < ∞)
    (hcont : ∀ B : Set E, IsCompact B →
      ∀ᵐ t ∂volume.restrict (Ioo a b), ContinuousOn (v t) B) :
    ODE.IsLocalCaratheodoryField v a b :=
  ODE.IsLocalCaratheodoryField.of_lintegral_eLip hm hsup hlip hcont

/-- Construct `ODE.IsLocalCaratheodoryField` from joint measurability and `L¹(a, b)` compact-set
norm and Lipschitz bounds `M_B, L_B`. -/
theorem isLocalCaratheodoryField_of_bounds {v : ℝ → E → E} {a b : ℝ}
    (hm : Measurable (Function.uncurry v))
    (hB : ∀ B : Set E, IsCompact B →
      ∃ M L : ℝ → ℝ, IntegrableOn M (Ioo a b) ∧ IntegrableOn L (Ioo a b) ∧
        ∀ᵐ t ∂volume.restrict (Ioo a b),
          (∀ x ∈ B, ‖v t x‖ ≤ M t) ∧ (∀ x ∈ B, ∀ y ∈ B, ‖v t x - v t y‖ ≤ L t * ‖x - y‖)) :
    ODE.IsLocalCaratheodoryField v a b := by
  rw [ODE.isLocalCaratheodoryField_iff]
  refine ⟨hm, fun B _ ↦ ?_⟩
  obtain ⟨M, L, hM, hL, hML⟩ := hB B ‹IsCompact B›
  refine ⟨?_, L, (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp hL, hML.mono fun _ h ↦ h.2⟩
  have hle : ∀ᵐ t ∂volume.restrict (Ioo a b), (⨆ x ∈ B, ‖v t x‖ₑ) ≤ ‖M t‖ₑ := by
    filter_upwards [hML] with t ht
    refine iSup₂_le fun x hx ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((ht.1 x hx).trans (le_abs_self _))
  exact (lintegral_mono_ae hle).trans_lt hM.hasFiniteIntegral

/-- **Bridge from `eqn:8dot1dot8` (L498) to `ODE.IsLocalCaratheodoryField`**:
if `(t, x) ↦ v t x` is jointly measurable and for every compact `B ⊂ E`,
`t ↦ sup_{x ∈ B} ‖v t x‖` and a local Lipschitz constant `L_B` are integrable on `(a, b)`, then `v`
is a local Carathéodory field on `[a, b]` (handling `B = ∅` cleanly). -/
theorem isLocalCaratheodoryField_of_real_sup_lip {v : ℝ → E → E} {a b : ℝ}
    (hm : Measurable (Function.uncurry v))
    (hB : ∀ B : Set E, IsCompact B →
      ∃ L : ℝ → ℝ, IntegrableOn (fun t ↦ sSup ((fun x ↦ ‖v t x‖) '' B)) (Ioo a b) ∧
        IntegrableOn L (Ioo a b) ∧
        ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x ∈ B, ∀ y ∈ B,
          ‖v t x - v t y‖ ≤ L t * ‖x - y‖) :
    ODE.IsLocalCaratheodoryField v a b := by
  refine isLocalCaratheodoryField_of_bounds hm fun B hBc ↦ ?_
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨0, 0, integrableOn_zero, integrableOn_zero, .of_forall fun _ ↦ ⟨by simp, by simp⟩⟩
  · obtain ⟨L, hsup, hL, hLip⟩ := hB B hBc
    obtain ⟨y₀, hy₀⟩ := hBne
    obtain ⟨R, hBR⟩ := hBc.isBounded.subset_closedBall y₀
    refine ⟨fun t ↦ sSup ((fun x ↦ ‖v t x‖) '' B), L, hsup, hL, ?_⟩
    filter_upwards [hLip] with t ht
    refine ⟨fun x hx ↦ ?_, ht⟩
    have hbdd : BddAbove ((fun z ↦ ‖v t z‖) '' B) := by
      refine ⟨‖v t y₀‖ + max (L t) 0 * R, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hdist : ‖z - y₀‖ ≤ R := by
        rw [← dist_eq_norm]
        exact mem_closedBall.mp (hBR hz)
      calc ‖v t z‖
        _ ≤ ‖v t y₀‖ + ‖v t z - v t y₀‖ := norm_le_insert' _ _
        _ ≤ ‖v t y₀‖ + L t * ‖z - y₀‖ := add_le_add le_rfl (ht z hz y₀ hy₀)
        _ ≤ ‖v t y₀‖ + max (L t) 0 * R := add_le_add le_rfl
            (mul_le_mul (le_max_left _ _) hdist (norm_nonneg _) (le_max_right _ _))
    exact le_csSup hbdd ⟨x, hx, rfl⟩

end CaratheodoryBridges

section CharacteristicRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Any absolutely continuous curve in `TauCeti.WassersteinSpace 2 E` induces a narrowly continuous
curve of finite Borel measures on `[a, b]`. -/
theorem continuousOn_toFiniteMeasure_of_ac
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {a b : ℝ}
    (hab : a ≤ b) (hμ : AbsolutelyContinuousOnInterval μ a b) :
    ContinuousOn (fun t ↦ (μ t : ProbabilityMeasure E).toFiniteMeasure) (Icc a b) :=
  (ProbabilityMeasure.toFiniteMeasure_continuous.comp
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure).comp_continuousOn
      (hμ.continuousOn'.mono (uIcc_of_le hab ▸ subset_rfl))

/-- **Characteristic-flow representation (`lem:cty-soln-rep`, L491–510)** from
`ODE.IsLocalCaratheodoryField`: for an absolutely continuous curve `μ` in `P₂(E)` solving the
continuity equation with `v` on `(0, T)` (`T > 0`), `(μ 0)`-a.e. `x` has a unique continuous
integral solution `ODE.nonautFlow v 0 T 0 x` on `[0, T]`, and
`μ t = (fun x ↦ ODE.nonautFlow v t₀ T t₀ x t)_# μ t₀` for all `t₀ ∈ [0, T)` and `t ∈ [t₀, T]`. -/
theorem continuity_eq_nonautFlow_rep_of_isLocalCaratheodoryField
    {T : ℝ} (hT : 0 < T) {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v 0 T)
    (hv : ODE.IsLocalCaratheodoryField v 0 T) :
    (∀ᵐ x ∂((μ 0 : ProbabilityMeasure E) : Measure E),
      ContinuousOn (ODE.nonautFlow v 0 T 0 x) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ODE.nonautFlow v 0 T 0 x t =
        x + ∫ r in (0 : ℝ)..t, v r (ODE.nonautFlow v 0 T 0 x r)) ∧
      (∀ γ : ℝ → E, ContinuousOn γ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, γ t = x + ∫ r in (0 : ℝ)..t, v r (γ r)) →
        ∀ t ∈ Icc 0 T, γ t = ODE.nonautFlow v 0 T 0 x t)) ∧
    (∀ t ∈ Icc 0 T,
      ((μ t : ProbabilityMeasure E) : Measure E) =
        ((μ 0 : ProbabilityMeasure E) : Measure E).map (fun x ↦ ODE.nonautFlow v 0 T 0 x t)) ∧
    (∀ t₀ ∈ Ico 0 T, ∀ t ∈ Icc t₀ T,
      ((μ t : ProbabilityMeasure E) : Measure E) =
        ((μ t₀ : ProbabilityMeasure E) : Measure E).map
          (fun x ↦ ODE.nonautFlow v t₀ T t₀ x t)) := by
  have hν : ContinuousOn (fun t ↦ (μ t : ProbabilityMeasure E).toFiniteMeasure) (Icc 0 T) :=
    continuousOn_toFiniteMeasure_of_ac hT.le hμ
  refine ⟨?_, fun t ht ↦ eq_map_nonautFlow_of_isContinuityEquation hT ht hν hc hv,
    fun t₀ ht₀ t ht ↦ eq_map_nonautFlow_of_isContinuityEquation_Ico ht₀ ht hν hc hv⟩
  filter_upwards [ae_caraRightTime_eq_right_of_isContinuityEquation hT hν hc hv] with x hx
  obtain ⟨_, γ, hγ_cont, _, hγ_int⟩ := hx
  have hex : ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, γ s = x + ∫ r in (0 : ℝ)..s, v r (γ r) :=
    ⟨γ, hγ_cont, hγ_int⟩
  exact ⟨continuousOn_nonautFlow_of_exists hex, nonautFlow_eq_integral_of_exists hex,
    fun γ' hγ'_cont hγ'_int ↦
      eqOn_nonautFlow_of_integral_of_isLocalCaratheodoryField hv subset_rfl ⟨le_rfl, hT.le⟩
        hγ'_cont hγ'_int⟩

/-- **Characteristic-flow representation (`lem:cty-soln-rep`, L491–510)** under `eqn:8dot1dot8`
(`L498`). -/
theorem continuity_eq_nonautFlow_rep
    {T : ℝ} (hT : 0 < T) {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v 0 T)
    (hB : ∀ B : Set E, IsCompact B →
      ∃ L : ℝ → ℝ, IntegrableOn (fun t ↦ sSup ((fun x ↦ ‖v t x‖) '' B)) (Ioo 0 T) ∧
        IntegrableOn L (Ioo 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x ∈ B, ∀ y ∈ B,
          ‖v t x - v t y‖ ≤ L t * ‖x - y‖) :
    (∀ᵐ x ∂((μ 0 : ProbabilityMeasure E) : Measure E),
      ContinuousOn (ODE.nonautFlow v 0 T 0 x) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ODE.nonautFlow v 0 T 0 x t =
        x + ∫ r in (0 : ℝ)..t, v r (ODE.nonautFlow v 0 T 0 x r)) ∧
      (∀ γ : ℝ → E, ContinuousOn γ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, γ t = x + ∫ r in (0 : ℝ)..t, v r (γ r)) →
        ∀ t ∈ Icc 0 T, γ t = ODE.nonautFlow v 0 T 0 x t)) ∧
    (∀ t ∈ Icc 0 T,
      ((μ t : ProbabilityMeasure E) : Measure E) =
        ((μ 0 : ProbabilityMeasure E) : Measure E).map (fun x ↦ ODE.nonautFlow v 0 T 0 x t)) ∧
    (∀ t₀ ∈ Ico 0 T, ∀ t ∈ Icc t₀ T,
      ((μ t : ProbabilityMeasure E) : Measure E) =
        ((μ t₀ : ProbabilityMeasure E) : Measure E).map
          (fun x ↦ ODE.nonautFlow v t₀ T t₀ x t)) :=
  continuity_eq_nonautFlow_rep_of_isLocalCaratheodoryField hT hμ hc
    (isLocalCaratheodoryField_of_real_sup_lip hc.measurable_velocity hB)

/-- Pushforward representation `μ t = (fun x ↦ ODE.nonautFlow v a b a x t)_# (μ a)` on
`[a, b]`. -/
theorem eq_map_nonautFlow_of_isContinuityEquation
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    ((μ t : ProbabilityMeasure E) : Measure E) =
      ((μ a : ProbabilityMeasure E) : Measure E).map (fun x ↦ ODE.nonautFlow v a b a x t) :=
  MeasureTheory.eq_map_nonautFlow_of_isContinuityEquation hab ht
    (continuousOn_toFiniteMeasure_of_ac hab.le hμ) hc hv

/-- Subinterval pushforward representation
`μ t = (fun x ↦ ODE.nonautFlow v t₀ b t₀ x t)_# (μ t₀)` for `t₀ ∈ [a, b)` and `t ∈ [t₀, b]`. -/
theorem eq_map_nonautFlow_of_isContinuityEquation_Ico
    {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Ico a b) (ht : t ∈ Icc t₀ b)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    ((μ t : ProbabilityMeasure E) : Measure E) =
      ((μ t₀ : ProbabilityMeasure E) : Measure E).map (fun x ↦ ODE.nonautFlow v t₀ b t₀ x t) :=
  MeasureTheory.eq_map_nonautFlow_of_isContinuityEquation_Ico ht₀ ht
    (continuousOn_toFiniteMeasure_of_ac (ht₀.1.trans ht₀.2.le) hμ) hc hv

/-- Almost-everywhere flow semigroup identity on `[a, b]`: for `t₀ ∈ [a, b)` and `t ∈ [t₀, b]`,
`ODE.nonautFlow v t₀ b t₀ (ODE.nonautFlow v a b a x t₀) t = ODE.nonautFlow v a b a x t` for
`(μ a)`-a.e. `x`. -/
theorem ae_nonautFlow_trans_on_Icc
    {a b t₀ t : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Ico a b) (ht : t ∈ Icc t₀ b)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E)) v a b)
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    ∀ᵐ x ∂((μ a : ProbabilityMeasure E) : Measure E),
      ODE.nonautFlow v t₀ b t₀ (ODE.nonautFlow v a b a x t₀) t =
        ODE.nonautFlow v a b a x t :=
  MeasureTheory.ae_nonautFlow_trans_of_isContinuityEquation hab ht₀ ht
    (continuousOn_toFiniteMeasure_of_ac hab.le hμ) hc hv

end CharacteristicRepresentation

section WassersteinEulerLTE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma taylor_two_remainder_le [CompleteSpace E] {t H : ℝ} (hH : 0 < H) {f : ℝ → E}
    {v₀ : E} (hf_cd : ContDiffOn ℝ 2 f (Icc t (t + H)))
    (hf_deriv : HasDerivWithinAt f v₀ (Icc t (t + H)) t) :
    ‖f (t + H) - (f t + H • v₀)‖ ≤
      (H ^ 2 / 2) * Real.sqrt
        (⨆ r : Icc t (t + H), ‖iteratedDerivWithin 2 f (Icc t (t + H)) r‖ ^ 2) := by
  let I : Set ℝ := Icc t (t + H)
  have htH_le : t ≤ t + H := by linarith
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hcd_iff := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2) huniq).1 hf_cd
  let f₁ : ℝ → E := derivWithin f I
  let f₂ : ℝ → E := iteratedDerivWithin 2 f I
  have hf_cont : ContinuousOn f I := hf_cd.continuousOn
  have hf₁_cont : ContinuousOn f₁ I := by
    simpa only [f₁, iteratedDerivWithin_one] using hcd_iff.1 1 (by norm_num)
  have hf₂_cont : ContinuousOn f₂ I := hcd_iff.1 2 le_rfl
  have hf_diff : DifferentiableOn ℝ f I := by
    simpa only [iteratedDerivWithin_zero] using hcd_iff.2 0 (by norm_num)
  have hf₁_diff : DifferentiableOn ℝ f₁ I := by
    simpa only [f₁, iteratedDerivWithin_one] using hcd_iff.2 1 (by norm_num)
  have hf₁_t : f₁ t = v₀ := hf_deriv.derivWithin (huniq t ⟨le_rfl, htH_le⟩)
  have hf₁_eq (s : ℝ) (hs : s ∈ I) : f₁ s = v₀ + ∫ r in t..s, f₂ r := by
    have hsub : Icc t s ⊆ I := Icc_subset_Icc_right hs.2
    have hftc : ∫ r in t..s, f₂ r = f₁ s - f₁ t := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hf₁_cont.mono hsub)
        (fun r hr ↦ ?_) ((hf₂_cont.mono hsub).intervalIntegrable_of_Icc hs.1)
      have hr_mem : r ∈ I := ⟨hr.1.le, hr.2.le.trans hs.2⟩
      have hd := (hf₁_diff r hr_mem).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
      simpa only [f₁, f₂, iteratedDerivWithin_succ, iteratedDerivWithin_one,
        iteratedDerivWithin_zero] using hd
    rw [hftc, hf₁_t, add_sub_cancel]
  have hint_inner : IntervalIntegrable (fun s ↦ ∫ r in t..s, f₂ r) volume t (t + H) :=
    ((hf₁_cont.sub continuousOn_const).intervalIntegrable_of_Icc htH_le).congr
      fun s hs ↦ by
        have hsI : s ∈ I := by
          dsimp only [I]
          rw [← uIcc_of_le htH_le]
          exact uIoc_subset_uIcc hs
        change f₁ s - v₀ = ∫ r in t..s, f₂ r
        rw [hf₁_eq s hsI, add_sub_cancel_left]
  have hf_eq : f (t + H) - (f t + H • v₀) = ∫ s in t..(t + H), ∫ r in t..s, f₂ r := by
    have hftc : ∫ s in t..(t + H), f₁ s = f (t + H) - f t := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htH_le hf_cont
        (fun s hs ↦ ?_) (hf₁_cont.intervalIntegrable_of_Icc htH_le)
      exact (hf_diff s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hcongr : ∫ s in t..(t + H), f₁ s =
        ∫ s in t..(t + H), (v₀ + ∫ r in t..s, f₂ r) :=
      intervalIntegral.integral_congr fun s hs ↦
        hf₁_eq s (by dsimp only [I]; rw [← uIcc_of_le htH_le]; exact hs)
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_inner,
      intervalIntegral.integral_const, add_sub_cancel_left] at hftc
    rw [← sub_sub, ← hftc, add_sub_cancel_left]
  let M₂ : ℝ := ⨆ r : I, ‖f₂ r‖ ^ 2
  let M : ℝ := Real.sqrt M₂
  have hcomp_I : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hf₂_sub_cont : Continuous fun r : I ↦ ‖f₂ r‖ ^ 2 :=
    (hf₂_cont.domRestrict.norm).pow 2
  have hbdd : BddAbove (range fun r : I ↦ ‖f₂ r‖ ^ 2) := (isCompact_range hf₂_sub_cont).bddAbove
  have hle_M (r : ℝ) (hr : r ∈ I) : ‖f₂ r‖ ≤ M := by
    have hsq : ‖f₂ r‖ ^ 2 ≤ M₂ := le_ciSup hbdd ⟨r, hr⟩
    simpa only [M, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hinner_le (s : ℝ) (hs : s ∈ I) : ‖∫ r in t..s, f₂ r‖ ≤ M * (s - t) := by
    have hsub : Icc t s ⊆ I := Icc_subset_Icc_right hs.2
    calc ‖∫ r in t..s, f₂ r‖
      _ ≤ ∫ r in t..s, ‖f₂ r‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ _ in t..s, M :=
          intervalIntegral.integral_mono_on hs.1
            ((hf₂_cont.mono hsub).norm.intervalIntegrable_of_Icc hs.1)
            intervalIntegrable_const fun r hr ↦ hle_M r (hsub hr)
      _ = M * (s - t) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hint_lin : ∫ s in t..(t + H), (s - t) = H ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ (s - t) ^ 2 / 2)
      (fun s _ ↦
        (((hasDerivAt_pow 2 (s - t)).comp s
          ((hasDerivAt_id s).sub (hasDerivAt_const s t))).div_const 2).congr_deriv
          (by norm_num))
      ((continuous_sub_right t).intervalIntegrable t (t + H))
    simpa only [add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_zero] using hftc
  calc ‖f (t + H) - (f t + H • v₀)‖
    _ = ‖∫ s in t..(t + H), ∫ r in t..s, f₂ r‖ := by rw [hf_eq]
    _ ≤ ∫ s in t..(t + H), ‖∫ r in t..s, f₂ r‖ :=
        intervalIntegral.norm_integral_le_integral_norm htH_le
    _ ≤ ∫ s in t..(t + H), M * (s - t) :=
        intervalIntegral.integral_mono_on htH_le hint_inner.norm
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable
            t (t + H)) hinner_le
    _ = M * ∫ s in t..(t + H), (s - t) := intervalIntegral.integral_const_mul M _
    _ = (H ^ 2 / 2) * M := by rw [hint_lin, mul_comm]

/-- **Second-order local truncation error (`lem:lte-second-order`, L512–545)** from
`ODE.IsLocalCaratheodoryField`: derives `MemLp (v t) 2 (μ t)` automatically and bounds
`W₂(μ(t + H), (id + H • v_t)_# μ_t) ≤ (H² / 2) * (∫ sup ‖γ_x''(r)‖² dμ_t(x))^{1/2}`. -/
theorem wasserstein_euler_lte_second_order_of_isLocalCaratheodoryField
    {T : ℝ} {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E)) v 0 T)
    (hv : ODE.IsLocalCaratheodoryField v 0 T)
    {t H : ℝ} (ht : t ∈ Icc 0 T) (hH : 0 < H) (htH : t + H ≤ T)
    {γ : E → ℝ → E}
    (hγ_init : ∀ᵐ x ∂((μ t : ProbabilityMeasure E) : Measure E), γ x t = x)
    (hγ_deriv : ∀ᵐ x ∂((μ t : ProbabilityMeasure E) : Measure E),
      ∀ s ∈ Icc t (t + H), HasDerivWithinAt (γ x) (v s (γ x s)) (Icc t (t + H)) s)
    (hγ_cd : ∀ᵐ x ∂((μ t : ProbabilityMeasure E) : Measure E),
      ContDiffOn ℝ 2 (γ x) (Icc t (t + H)))
    (hγ_int : Integrable (fun x ↦
      ⨆ r : Icc t (t + H), ‖iteratedDerivWithin 2 (γ x) (Icc t (t + H)) r‖ ^ 2)
      ((μ t : ProbabilityMeasure E) : Measure E)) :
    MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ∧
    dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) ≤
      (H ^ 2 / 2) * Real.sqrt (∫ x,
        ⨆ r : Icc t (t + H), ‖iteratedDerivWithin 2 (γ x) (Icc t (t + H)) r‖ ^ 2
        ∂((μ t : ProbabilityMeasure E) : Measure E)) := by
  have htT : t < T := by linarith
  have htH_le : t ≤ t + H := by linarith
  have h0T : 0 ≤ T := ht.1.trans ht.2
  have hν : ContinuousOn (fun s ↦ (μ s : ProbabilityMeasure E).toFiniteMeasure) (Icc 0 T) :=
    continuousOn_toFiniteMeasure_of_ac h0T hμ
  have hsub_tT : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
  have hν_tT : ContinuousOn (fun s ↦ (μ s : ProbabilityMeasure E).toFiniteMeasure) (Icc t T) :=
    hν.mono hsub_tT
  have hc_tT : TauCeti.IsContinuityEquation (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E))
      v t T :=
    hc.mono ht.1 le_rfl
  have hv_tT : ODE.IsLocalCaratheodoryField v t T := hv.mono hsub_tT
  let flow : E → E := fun x ↦ ODE.nonautFlow v t T t x (t + H)
  have hflow_am : AEMeasurable flow ((μ t : ProbabilityMeasure E) : Measure E) :=
    aemeasurable_nonautFlow htT ⟨htH_le, htH⟩ hν_tT hc_tT hv_tT
  have hmap_tH : ((μ (t + H) : ProbabilityMeasure E) : Measure E) =
      ((μ t : ProbabilityMeasure E) : Measure E).map flow :=
    eq_map_nonautFlow_of_isContinuityEquation_Ico ⟨ht.1, htT⟩ ⟨htH_le, htH⟩ hμ hc hv
  have hflow_mem : MemLp flow 2 ((μ t : ProbabilityMeasure E) : Measure E) := by
    have hid : MemLp (id : E → E) 2 (((μ t : ProbabilityMeasure E) : Measure E).map flow) := by
      rw [← hmap_tH]
      exact (μ (t + H)).hasFiniteMoment.memLp_id
    simpa only [Function.id_comp] using
      (memLp_map_measure_iff hid.aestronglyMeasurable hflow_am).1 hid
  let M₂ : E → ℝ := fun x ↦
    ⨆ r : Icc t (t + H), ‖iteratedDerivWithin 2 (γ x) (Icc t (t + H)) r‖ ^ 2
  let R : E → E := fun x ↦ flow x - (x + H • v t x)
  let g : E → ℝ := fun x ↦ (H ^ 2 / 2) * Real.sqrt (M₂ x)
  have hflow_γ : ∀ᵐ x ∂((μ t : ProbabilityMeasure E) : Measure E),
      γ x (t + H) = flow x ∧
      ‖γ x (t + H) - (x + H • v t x)‖ ≤ g x ∧
      0 ≤ M₂ x := by
    filter_upwards [ae_caraRightTime_eq_right_of_isContinuityEquation htT hν_tT hc_tT hv_tT,
      hγ_init, hγ_deriv, hγ_cd] with x hx hinit hderiv hcd
    obtain ⟨_, φ, hφ_cont, _, hφ_int⟩ := hx
    have hsub_tH : Icc t (t + H) ⊆ Icc t T := Icc_subset_Icc_right htH
    have hsub_0H : Icc t (t + H) ⊆ Icc 0 T := Icc_subset_Icc ht.1 htH
    have hγ_int_eq : ∀ s ∈ Icc t (t + H), γ x s = x + ∫ r in t..s, v r (γ x r) := by
      intro s hs
      have hint_loc : IntegrableOn (fun r ↦ v r (γ x r)) (Icc t (t + H)) :=
        MeasureTheory.integrableOn_comp_of_isLocalCaratheodoryField hv hsub_0H hcd.continuousOn
      have hint_ts : IntervalIntegrable (fun r ↦ v r (γ x r)) volume t s := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
        exact hint_loc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
      have hftc : ∫ r in t..s, v r (γ x r) = γ x s - γ x t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          (hcd.continuousOn.mono (Icc_subset_Icc_right hs.2))
          (fun r hr ↦ (hderiv r ⟨hr.1.le, hr.2.le.trans hs.2⟩).hasDerivAt
            (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2)))
          hint_ts
      rw [hftc, hinit, add_sub_cancel]
    have hφ_init : φ t = x := by
      simpa only [intervalIntegral.integral_same, add_zero] using hφ_int t ⟨le_rfl, htT.le⟩
    have hφ_eq : γ x (t + H) = φ (t + H) :=
      ODE.caraLocal_eqOn hv hsub_0H (left_mem_Icc.mpr htH_le) hcd.continuousOn
        (hφ_cont.mono hsub_tH) (fun s hs ↦ by rw [hinit]; exact hγ_int_eq s hs)
        (fun s hs ↦ by rw [hφ_init]; exact hφ_int s (hsub_tH hs))
        (by rw [hinit, hφ_init]) (right_mem_Icc.mpr htH_le)
    have hφ_flow : φ (t + H) = flow x :=
      eqOn_nonautFlow_of_integral_of_isLocalCaratheodoryField hv_tT subset_rfl ⟨le_rfl, htT.le⟩
        hφ_cont hφ_int ⟨htH_le, htH⟩
    have hrem : ‖γ x (t + H) - (x + H • v t x)‖ ≤ g x := by
      have hdv₀ : HasDerivWithinAt (γ x) (v t x) (Icc t (t + H)) t := by
        simpa only [hinit] using hderiv t (left_mem_Icc.mpr htH_le)
      simpa only [hinit] using taylor_two_remainder_le hH hcd hdv₀
    have hcomp_I : CompactSpace (Icc t (t + H)) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hf₂_cont : ContinuousOn (iteratedDerivWithin 2 (γ x) (Icc t (t + H))) (Icc t (t + H)) :=
      ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2)
        (uniqueDiffOn_Icc (by linarith))).1 hcd).1 2 le_rfl
    have hbdd : BddAbove (range fun r : Icc t (t + H) ↦
        ‖iteratedDerivWithin 2 (γ x) (Icc t (t + H)) r‖ ^ 2) :=
      (isCompact_range ((hf₂_cont.domRestrict.norm).pow 2)).bddAbove
    have hM₂_nn : 0 ≤ M₂ x :=
      (sq_nonneg _).trans (le_ciSup hbdd ⟨t, left_mem_Icc.mpr htH_le⟩)
    exact ⟨hφ_eq.trans hφ_flow, hrem, hM₂_nn⟩
  have hvt_meas : Measurable (v t) := hc.measurable_velocity.comp measurable_prodMk_left
  have hR_aesm : AEStronglyMeasurable R ((μ t : ProbabilityMeasure E) : Measure E) :=
    hflow_am.aestronglyMeasurable.sub
      (continuous_id.aestronglyMeasurable.add (hvt_meas.const_smul H).aestronglyMeasurable)
  have hg_aesm : AEStronglyMeasurable g ((μ t : ProbabilityMeasure E) : Measure E) :=
    ((continuous_const.mul Real.continuous_sqrt).measurable.comp_aemeasurable
      hγ_int.aemeasurable).aestronglyMeasurable
  have hg_mem : MemLp g 2 ((μ t : ProbabilityMeasure E) : Measure E) := by
    refine (memLp_two_iff_integrable_sq_norm hg_aesm).2 ?_
    refine (hγ_int.const_mul ((H ^ 2 / 2) ^ 2)).congr ?_
    filter_upwards [hflow_γ] with x ⟨_, _, hM₂_nn⟩
    simp only [g, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hM₂_nn]
    rfl
  have hR_le : ∀ᵐ x ∂((μ t : ProbabilityMeasure E) : Measure E), ‖R x‖ ≤ g x := by
    filter_upwards [hflow_γ] with x ⟨hfx, hrem, _⟩
    simpa only [R, hfx] using hrem
  have hR_mem : MemLp R 2 ((μ t : ProbabilityMeasure E) : Measure E) :=
    hg_mem.mono' hR_aesm hR_le
  have hv_mem : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) := by
    have hsmul : MemLp (fun x ↦ H • v t x) 2 ((μ t : ProbabilityMeasure E) : Measure E) := by
      have heq : (fun x ↦ H • v t x) = fun x ↦ (flow x - x) - R x := by
        ext x; dsimp only [R]; abel
      rw [heq]
      exact (hflow_mem.sub (μ t).hasFiniteMoment.memLp_id).sub hR_mem
    have hinv : v t = fun x ↦ H⁻¹ • (H • v t x) := by
      ext x; rw [inv_smul_smul₀ hH.ne']
    rw [hinv]
    exact hsmul.const_smul H⁻¹
  refine ⟨hv_mem, ?_⟩
  let S : E → E := fun x ↦ x + H • v t x
  have hS_mem : MemLp S 2 ((μ t : ProbabilityMeasure E) : Measure E) :=
    (μ t).hasFiniteMoment.memLp_id.add (hv_mem.const_smul H)
  have hmap_S : ((MeasureTheory.tangentPushforward (μ t) (v t) H : ProbabilityMeasure E) :
      Measure E) = ((μ t : ProbabilityMeasure E) : Measure E).map S := by
    rw [MeasureTheory.tangentPushforward_of_memLp _ _ hv_mem,
      MeasureTheory.coe_wassersteinPushforwardLinear]
  have hdist_le : dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) ≤
      (eLpNorm R 2 ((μ t : ProbabilityMeasure E) : Measure E)).toReal :=
    dist_map_le_toReal_eLpNorm_sub hflow_mem hS_mem hmap_tH hmap_S
  have heLp_le : (eLpNorm R 2 ((μ t : ProbabilityMeasure E) : Measure E)).toReal ≤
      (eLpNorm g 2 ((μ t : ProbabilityMeasure E) : Measure E)).toReal :=
    ENNReal.toReal_mono hg_mem.eLpNorm_ne_top (eLpNorm_mono_ae_real hR_aesm hR_le)
  have heLp_g : (eLpNorm g 2 ((μ t : ProbabilityMeasure E) : Measure E)).toReal =
      (H ^ 2 / 2) * Real.sqrt (∫ x, M₂ x ∂((μ t : ProbabilityMeasure E) : Measure E)) := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral hg_mem, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    have hint_eq : ∫ x, ‖g x‖ ^ 2 ∂((μ t : ProbabilityMeasure E) : Measure E) =
        (H ^ 2 / 2) ^ 2 * ∫ x, M₂ x ∂((μ t : ProbabilityMeasure E) : Measure E) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hflow_γ] with x ⟨_, _, hM₂_nn⟩
      simp only [g, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hM₂_nn]
    rw [hint_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact (hdist_le.trans heLp_le).trans_eq heLp_g

/-- **Second-order local truncation error (`lem:lte-second-order`, L512–545)** under the
hypotheses of `continuity_eq_nonautFlow_rep` (`lem:cty-soln-rep`). -/
theorem wasserstein_euler_lte_second_order
    {T : ℝ} {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E)) v 0 T)
    (hB : ∀ B : Set E, IsCompact B →
      ∃ L : ℝ → ℝ, IntegrableOn (fun s ↦ sSup ((fun x ↦ ‖v s x‖) '' B)) (Ioo 0 T) ∧
        IntegrableOn L (Ioo 0 T) ∧
        ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ x ∈ B, ∀ y ∈ B,
          ‖v s x - v s y‖ ≤ L s * ‖x - y‖)
    {t H : ℝ} (ht : t ∈ Icc 0 T) (hH : 0 < H) (htH : t + H ≤ T)
    {γ : E → ℝ → E}
    (hγ_init : ∀ᵐ x ∂((μ t : ProbabilityMeasure E) : Measure E), γ x t = x)
    (hγ_deriv : ∀ᵐ x ∂((μ t : ProbabilityMeasure E) : Measure E),
      ∀ s ∈ Icc t (t + H), HasDerivWithinAt (γ x) (v s (γ x s)) (Icc t (t + H)) s)
    (hγ_cd : ∀ᵐ x ∂((μ t : ProbabilityMeasure E) : Measure E),
      ContDiffOn ℝ 2 (γ x) (Icc t (t + H)))
    (hγ_int : Integrable (fun x ↦
      ⨆ r : Icc t (t + H), ‖iteratedDerivWithin 2 (γ x) (Icc t (t + H)) r‖ ^ 2)
      ((μ t : ProbabilityMeasure E) : Measure E)) :
    MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ∧
    dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) ≤
      (H ^ 2 / 2) * Real.sqrt (∫ x,
        ⨆ r : Icc t (t + H), ‖iteratedDerivWithin 2 (γ x) (Icc t (t + H)) r‖ ^ 2
        ∂((μ t : ProbabilityMeasure E) : Measure E)) :=
  wasserstein_euler_lte_second_order_of_isLocalCaratheodoryField hμ hc
    (isLocalCaratheodoryField_of_real_sup_lip hc.measurable_velocity hB)
    ht hH htH hγ_init hγ_deriv hγ_cd hγ_int

end WassersteinEulerLTE

end Papers.arxiv_2408_01857
