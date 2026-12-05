module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2411_08796.MarkovPreliminaries.Basic

import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.TimeAverage

/-!
# α-Killed Processes, Extended Generator Domains, and Resolvent–Generator Inversion

This module formalizes the extended infinitesimal generator layer (Section 2, lines 371–436,
`\eqref{eq:invExtended}`) of Fabián Crocce and Ernesto Mordecki, *"Optimal stopping for Markov
processes with positive jumps"* (`arXiv:2411.08796v1`):

* `Papers.«arxiv-2411.08796».killedProcess` and
  `Papers.«arxiv-2411.08796».integral_killedProcess_eq`: the α-killed process `Y_t` with cemetery
  `none` and `E[f(Y_t)] = e^{-α t} E[f(X_t)]`.
* `Papers.«arxiv-2411.08796».InExtendedDomain` (`𝒟`) and
  `Papers.«arxiv-2411.08796».InKilledExtendedDomain` (`𝒟_α`).
* `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.inKilledExtendedDomain_of_inExtendedDomain`:
  the inclusion `𝒟 ⊆ 𝒟_α` with `A_α f = Af - α f` (line 436) proved via pathwise Fubini integration
  by parts and martingale time-integration.
* `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.eq_integral_neg_killedGenerator_greenMeasure`:
  the resolvent–generator inversion formula `f x = ∫ (-A_α f)(y) G_α(x, dy)`
  (`\eqref{eq:invExtended}`).

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, Section 2,
  lines 371–436).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_08796

/-! ### 1. α-killed process and extended generator domains `𝒟` and `𝒟_α` -/

section ExtendedGeneratorDomains

/-- **α-killed process** `Y_t(ω, T_α)` with cemetery state `none : Option ℝ`: `some (X_t ω)` when
`t < T_α` and `none` otherwise (lines 398–407). -/
noncomputable def killedProcess {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (p : Ω × ℝ) :
    Option ℝ := by
  classical
  exact if (t : ℝ) < p.2 then some (X t p.1) else none

theorem killedProcess_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (p : Ω × ℝ) :
    killedProcess X t p =
      @ite (Option ℝ) ((t : ℝ) < p.2) (Classical.propDecidable _) (some (X t p.1)) none := rfl

@[simp, grind =] theorem killedProcess_of_lt {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {t : ℝ≥0}
    {p : Ω × ℝ} (h : (t : ℝ) < p.2) : killedProcess X t p = some (X t p.1) := by
  classical
  change (if (t : ℝ) < p.2 then some (X t p.1) else none) = some (X t p.1)
  exact ite_eq_left h

@[simp, grind =] theorem killedProcess_of_le {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {t : ℝ≥0}
    {p : Ω × ℝ} (h : p.2 ≤ (t : ℝ)) : killedProcess X t p = none := by
  classical
  change (if (t : ℝ) < p.2 then some (X t p.1) else none) = none
  exact ite_eq_right (not_lt.mpr h)

/-- Extending `f : ℝ → ℝ` by `f(Δ) = 0` (`Option.elim · 0 f`), for `T_α ~ Exp(α)` (`α > 0`)
independent of `X`, `E[f(Y_t)] = e^{-α t} E[f(X_t)]` (line 407). -/
theorem integral_killedProcess_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [SFinite μ] {α : ℝ} (hα : 0 < α) (X : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ p, (killedProcess X t p).elim 0 f ∂(μ.prod (expMeasure α)) =
      Real.exp (-α * (t : ℝ)) * ∫ ω, f (X t ω) ∂μ := by
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have heq (p : Ω × ℝ) : (killedProcess X t p).elim 0 f =
      f (X t p.1) * (Ioi (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
    by_cases ht : (t : ℝ) < p.2
    · have hmem : p.2 ∈ Ioi (t : ℝ) := ht
      rw [killedProcess_of_lt X ht, Option.elim_some, indicator_of_mem hmem, mul_one]
    · have hnmem : p.2 ∉ Ioi (t : ℝ) := ht
      rw [killedProcess_of_le X (not_lt.mp ht), Option.elim_none,
        indicator_of_notMem hnmem, mul_zero]
  simp_rw [heq]
  rw [integral_prod_mul (fun ω ↦ f (X t ω)) ((Ioi (t : ℝ)).indicator fun _ ↦ (1 : ℝ)),
    integral_indicator measurableSet_Ioi, setIntegral_const, Measure.real_def,
    TauCeti.Probability.measure_Ioi_expMeasure hα (t : ℝ), ite_eq_left t.coe_nonneg,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_one, mul_comm, neg_mul]

theorem integrable_killedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {X : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {t : ℝ≥0}
    (hf : Integrable (fun ω ↦ f (X t ω)) μ) :
    Integrable (fun p ↦ (killedProcess X t p).elim 0 f) (μ.prod (expMeasure α)) := by
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have hind : Integrable ((Ioi (t : ℝ)).indicator fun _ : ℝ ↦ (1 : ℝ)) (expMeasure α) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  refine (hf.smul_prod hind).congr (ae_of_all _ fun p ↦ ?_)
  by_cases ht : (t : ℝ) < p.2
  · have hmem : p.2 ∈ Ioi (t : ℝ) := ht
    simp [killedProcess_of_lt X ht, indicator_of_mem hmem, smul_eq_mul]
  · have hnmem : p.2 ∉ Ioi (t : ℝ) := ht
    simp [killedProcess_of_le X (not_lt.mp ht), indicator_of_notMem hnmem, smul_eq_mul]

/-- **Domain `𝒟` of the extended infinitesimal generator** (lines 371–378). -/
def InExtendedDomain {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (f Af : ℝ → ℝ) : Prop :=
  Measurable f ∧ Measurable Af ∧
    (∀ (x : ℝ) (t : ℝ≥0), ∀ᵐ ω ∂(P x),
      ∫⁻ s in Iic t, ENNReal.ofReal |Af (X s ω)| ∂TauCeti.nnvolume < ⊤) ∧
    ∀ x : ℝ, Martingale (fun t : ℝ≥0 ↦ fun ω ↦ f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)) ℱ (P x) ∧
      ∀ᵐ ω ∂(P x), IsRightContinuous (fun t : ℝ≥0 ↦ f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω))

theorem inExtendedDomain_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (f Af : ℝ → ℝ) :
    InExtendedDomain ℱ P X f Af ↔
      Measurable f ∧ Measurable Af ∧
      (∀ (x : ℝ) (t : ℝ≥0), ∀ᵐ ω ∂(P x),
        ∫⁻ s in Iic t, ENNReal.ofReal |Af (X s ω)| ∂TauCeti.nnvolume < ⊤) ∧
      ∀ x : ℝ, Martingale (fun t : ℝ≥0 ↦ fun ω ↦ f (X t ω) - f (X 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)) ℱ (P x) ∧
        ∀ᵐ ω ∂(P x), IsRightContinuous (fun t : ℝ≥0 ↦ f (X t ω) - f (X 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)) := Iff.rfl

@[simp, grind =] theorem inExtendedDomain_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} {f Af : ℝ → ℝ} :
    InExtendedDomain ℱ P X f Af ↔
      Measurable f ∧ Measurable Af ∧
      (∀ (x : ℝ) (t : ℝ≥0), ∀ᵐ ω ∂(P x),
        ∫⁻ s in Iic t, ENNReal.ofReal |Af (X s ω)| ∂TauCeti.nnvolume < ⊤) ∧
      ∀ x : ℝ, Martingale (fun t : ℝ≥0 ↦ fun ω ↦ f (X t ω) - f (X 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)) ℱ (P x) ∧
        ∀ᵐ ω ∂(P x), IsRightContinuous (fun t : ℝ≥0 ↦ f (X t ω) - f (X 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)) := Iff.rfl

/-- **Domain `𝒟_α` of the extended generator of the α-killed process** (lines 409–417). -/
def InKilledExtendedDomain {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (f Aαf : ℝ → ℝ) : Prop :=
  Measurable f ∧ Measurable Aαf ∧
    (∀ (x : ℝ) (t : ℝ≥0), ∀ᵐ ω ∂(P x), ∫⁻ s in Iic t,
      ENNReal.ofReal (Real.exp (-α * (s : ℝ)) * |Aαf (X s ω)|) ∂TauCeti.nnvolume < ⊤) ∧
    ∀ x : ℝ, Martingale (fun t : ℝ≥0 ↦ fun ω ↦ Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) ℱ (P x) ∧
      ∀ᵐ ω ∂(P x), IsRightContinuous (fun t : ℝ≥0 ↦
        Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω))

theorem inKilledExtendedDomain_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (f Aαf : ℝ → ℝ) :
    InKilledExtendedDomain ℱ P X α f Aαf ↔
      Measurable f ∧ Measurable Aαf ∧
      (∀ (x : ℝ) (t : ℝ≥0), ∀ᵐ ω ∂(P x), ∫⁻ s in Iic t,
        ENNReal.ofReal (Real.exp (-α * (s : ℝ)) * |Aαf (X s ω)|) ∂TauCeti.nnvolume < ⊤) ∧
      ∀ x : ℝ, Martingale (fun t : ℝ≥0 ↦ fun ω ↦ Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) ℱ (P x) ∧
        ∀ᵐ ω ∂(P x), IsRightContinuous (fun t : ℝ≥0 ↦
          Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω) -
            ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) := Iff.rfl

@[simp, grind =] theorem inKilledExtendedDomain_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {f Aαf : ℝ → ℝ} :
    InKilledExtendedDomain ℱ P X α f Aαf ↔
      Measurable f ∧ Measurable Aαf ∧
      (∀ (x : ℝ) (t : ℝ≥0), ∀ᵐ ω ∂(P x), ∫⁻ s in Iic t,
        ENNReal.ofReal (Real.exp (-α * (s : ℝ)) * |Aαf (X s ω)|) ∂TauCeti.nnvolume < ⊤) ∧
      ∀ x : ℝ, Martingale (fun t : ℝ≥0 ↦ fun ω ↦ Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) ℱ (P x) ∧
        ∀ᵐ ω ∂(P x), IsRightContinuous (fun t : ℝ≥0 ↦
          Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω) -
            ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) := Iff.rfl

namespace InExtendedDomain
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} {f Af : ℝ → ℝ}
theorem measurable_f (h : InExtendedDomain ℱ P X f Af) : Measurable f := h.1
theorem measurable_Af (h : InExtendedDomain ℱ P X f Af) : Measurable Af := h.2.1
theorem martingale (h : InExtendedDomain ℱ P X f Af) (x : ℝ) :
    Martingale (fun t : ℝ≥0 ↦ fun ω ↦ f (X t ω) - f (X 0 ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)) ℱ (P x) := (h.2.2.2 x).1
theorem ae_isRightContinuous (h : InExtendedDomain ℱ P X f Af) (x : ℝ) :
    ∀ᵐ ω ∂(P x), IsRightContinuous (fun t : ℝ≥0 ↦ f (X t ω) - f (X 0 ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)) := (h.2.2.2 x).2
end InExtendedDomain

namespace InKilledExtendedDomain
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {f Aαf : ℝ → ℝ}
theorem measurable_f (h : InKilledExtendedDomain ℱ P X α f Aαf) : Measurable f := h.1
theorem measurable_Aαf (h : InKilledExtendedDomain ℱ P X α f Aαf) : Measurable Aαf := h.2.1
theorem martingale (h : InKilledExtendedDomain ℱ P X α f Aαf) (x : ℝ) :
    Martingale (fun t : ℝ≥0 ↦ fun ω ↦ Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) ℱ (P x) := (h.2.2.2 x).1
end InKilledExtendedDomain

private lemma intervalIntegral_mul_exp_neg (α a b : ℝ) :
    ∫ u in a..b, α * Real.exp (-α * u) = Real.exp (-α * a) - Real.exp (-α * b) := by
  have hd (u : ℝ) (_ : u ∈ uIcc a b) :
      HasDerivAt (fun x ↦ -Real.exp (-α * x)) (α * Real.exp (-α * u)) u := by
    have h1 := ((hasDerivAt_id u).const_mul (-α)).exp.neg
    have hfn : (fun x ↦ -Real.exp (-α * x)) = -fun x ↦ Real.exp (-α * id x) := rfl
    have hval : -(Real.exp (-α * id u) * (-α * 1)) = α * Real.exp (-α * u) := by
      simp only [id_eq]; ring
    rw [hfn, ← hval]; exact h1
  have hc : Continuous (fun u : ℝ ↦ α * Real.exp (-α * u)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b),
    sub_neg_eq_add, add_comm, sub_eq_add_neg]

private lemma nnvolume_Iic_lintegral_eq_Ioc {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0) :
    ∫⁻ s in Iic t, g s ∂TauCeti.nnvolume =
      ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), g r.toNNReal ∂volume := by
  have hfun (s : ℝ≥0) : (Iic t).indicator g s =
      ((Icc (0 : ℝ) (t : ℝ)).indicator (fun r : ℝ ↦ g r.toNNReal)) (s : ℝ) := by
    by_cases hs : s ≤ t
    · have hmem : (s : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      rw [indicator_of_mem hs, indicator_of_mem hmem, Real.toNNReal_coe]
    · have hnmem : (s : ℝ) ∉ Icc (0 : ℝ) (t : ℝ) := fun hm ↦ hs (NNReal.coe_le_coe.mp hm.2)
      rw [indicator_of_notMem hs, indicator_of_notMem hnmem]
  have hfun_eq : (fun s : ℝ≥0 ↦ (Iic t).indicator g s) =
      fun s : ℝ≥0 ↦ ((Icc (0 : ℝ) (t : ℝ)).indicator (fun r : ℝ ↦ g r.toNNReal)) (s : ℝ) :=
    funext hfun
  have hmap : ∫⁻ s in Iic t, g s ∂TauCeti.nnvolume =
      ∫⁻ r in Icc (0 : ℝ) (t : ℝ), g r.toNNReal ∂volume := by
    rw [← lintegral_indicator measurableSet_Iic, hfun_eq]
    have hm_ind : Measurable
        (fun r : ℝ ↦ (Icc (0 : ℝ) (t : ℝ)).indicator (fun y ↦ g y.toNNReal) r) :=
      (hg.comp measurable_real_toNNReal).indicator measurableSet_Icc
    have hlm := lintegral_map hm_ind NNReal.continuous_coe.measurable (μ := TauCeti.nnvolume)
    rw [TauCeti.map_coe_nnvolume, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Ici_self : Icc (0 : ℝ) (t : ℝ) ⊆ Ici 0)] at hlm
    exact hlm.symm
  rw [hmap, setLIntegral_congr Ioc_ae_eq_Icc.symm]

private lemma nnvolume_Iic_integral_eq_intervalIntegral {g : ℝ≥0 → ℝ} (hg : Measurable g)
    (t : ℝ≥0) :
    ∫ s in Iic t, g s ∂TauCeti.nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hfun (s : ℝ≥0) : (Iic t).indicator g s =
      ((Icc (0 : ℝ) (t : ℝ)).indicator (fun r : ℝ ↦ g r.toNNReal)) (s : ℝ) := by
    by_cases hs : s ≤ t
    · have hmem : (s : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      rw [indicator_of_mem hs, indicator_of_mem hmem, Real.toNNReal_coe]
    · have hnmem : (s : ℝ) ∉ Icc (0 : ℝ) (t : ℝ) := fun hm ↦ hs (NNReal.coe_le_coe.mp hm.2)
      rw [indicator_of_notMem hs, indicator_of_notMem hnmem]
  have hfun_eq : (fun s : ℝ≥0 ↦ (Iic t).indicator g s) =
      fun s : ℝ≥0 ↦ ((Icc (0 : ℝ) (t : ℝ)).indicator (fun r : ℝ ↦ g r.toNNReal)) (s : ℝ) :=
    funext hfun
  have hm_ind : Measurable (fun r : ℝ ↦ (Icc (0 : ℝ) (t : ℝ)).indicator (fun y ↦ g y.toNNReal) r) :=
    (hg.comp measurable_real_toNNReal).indicator measurableSet_Icc
  have him := integral_map NNReal.continuous_coe.measurable.aemeasurable
    hm_ind.aestronglyMeasurable (μ := TauCeti.nnvolume)
  rw [TauCeti.map_coe_nnvolume, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Ici_self : Icc (0 : ℝ) (t : ℝ) ⊆ Ici 0),
    setIntegral_congr_set Ioc_ae_eq_Icc.symm] at him
  rw [← integral_indicator measurableSet_Iic, hfun_eq, ← him]

private lemma triangle_fubini_exp_neg {α T : ℝ} (hT : 0 ≤ T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Ioc 0 T) volume) :
    (∫ u in (0 : ℝ)..T, α * Real.exp (-α * u) * (∫ s in (0 : ℝ)..u, ψ s)) =
      ∫ s in (0 : ℝ)..T, (Real.exp (-α * s) - Real.exp (-α * T)) * ψ s := by
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have hμT_fin : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let K : ℝ × ℝ → ℝ :=
    {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ (α * Real.exp (-α * p.1)) * ψ p.2)
  have hcont : Continuous (fun u : ℝ ↦ α * Real.exp (-α * u)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hK_int : Integrable K (μT.prod μT) :=
    (hcont.integrableOn_Ioc.smul_prod hψ).indicator (measurableSet_le measurable_snd measurable_fst)
  have hfub := integral_prod_symm K hK_int
  have hlhs : (∫ u, (∫ s, K (u, s) ∂μT) ∂μT) =
      ∫ u in (0 : ℝ)..T, α * Real.exp (-α * u) * (∫ s in (0 : ℝ)..u, ψ s) := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hslice : (fun s ↦ K (u, s)) =
        (Iic u).indicator (fun s ↦ (α * Real.exp (-α * u)) * ψ s) := by
      ext s
      by_cases hs : s ≤ u
      · have hm1 : (u, s) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} := hs
        have hm2 : s ∈ Iic u := hs
        simp [K, indicator_of_mem hm1, indicator_of_mem hm2]
      · have hm1 : (u, s) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} := hs
        have hm2 : s ∉ Iic u := hs
        simp [K, indicator_of_notMem hm1, indicator_of_notMem hm2]
    have hinter : Iic u ∩ Ioc 0 T = Ioc 0 u := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨hsu, hs0, _⟩ ↦ ⟨hs0, hsu⟩, fun ⟨hs0, hsu⟩ ↦ ⟨hsu, hs0, hsu.trans hu.2⟩⟩
    rw [hslice, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hinter, integral_const_mul, intervalIntegral.integral_of_le hu.1.le]
  have hrhs : (∫ s, (∫ u, K (u, s) ∂μT) ∂μT) =
      ∫ s in (0 : ℝ)..T, (Real.exp (-α * s) - Real.exp (-α * T)) * ψ s := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hslice : (fun u ↦ K (u, s)) =
        (Ici s).indicator (fun u ↦ (α * Real.exp (-α * u)) * ψ s) := by
      ext u
      by_cases hu : s ≤ u
      · have hm1 : (u, s) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} := hu
        have hm2 : u ∈ Ici s := hu
        simp [K, indicator_of_mem hm1, indicator_of_mem hm2]
      · have hm1 : (u, s) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} := hu
        have hm2 : u ∉ Ici s := hu
        simp [K, indicator_of_notMem hm1, indicator_of_notMem hm2]
    have hinter : Ici s ∩ Ioc 0 T = Icc s T := by
      ext u; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨hsu, _, huT⟩ ↦ ⟨hsu, huT⟩, fun ⟨hsu, huT⟩ ↦ ⟨hsu, hs.1.trans_le hsu, huT⟩⟩
    rw [hslice, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hinter, integral_mul_const, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hs.2, intervalIntegral_mul_exp_neg]
  rw [← hlhs, ← hrhs, ← integral_prod _ hK_int]; exact hfub

private lemma ibp_killed_path {α T φ₀ : ℝ} (hT : 0 ≤ T) {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioc 0 T) volume) (hψ : IntegrableOn ψ (Ioc 0 T) volume) :
    Real.exp (-α * T) * φ T - φ₀ - ∫ s in (0 : ℝ)..T, Real.exp (-α * s) * (ψ s - α * φ s) =
      Real.exp (-α * T) * (φ T - φ₀ - ∫ s in (0 : ℝ)..T, ψ s) +
        ∫ u in (0 : ℝ)..T,
          α * Real.exp (-α * u) * (φ u - φ₀ - ∫ s in (0 : ℝ)..u, ψ s) := by
  have hc_exp : Continuous (fun s : ℝ ↦ Real.exp (-α * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hc_αexp : Continuous (fun s : ℝ ↦ α * Real.exp (-α * s)) := continuous_const.mul hc_exp
  have hexp_bound (s : ℝ) (hs : s ∈ Ioc 0 T) :
      Real.exp (-α * s) ≤ max 1 (Real.exp (-α * T)) := by
    by_cases hα : 0 ≤ α
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
  have hi_exp_ψ : IntervalIntegrable (fun s ↦ Real.exp (-α * s) * ψ s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine hψ.bdd_mul (c := max 1 (Real.exp (-α * T))) hc_exp.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_bound s hs
  have hi_αexp_φ : IntervalIntegrable (fun s ↦ α * Real.exp (-α * s) * φ s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine hφ.bdd_mul (c := |α| * max 1 (Real.exp (-α * T))) hc_αexp.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr; exact hexp_bound s hs
  have hi_const : IntervalIntegrable (fun u ↦ α * Real.exp (-α * u) * φ₀) volume 0 T :=
    (hc_αexp.mul continuous_const).intervalIntegrable 0 T
  have hi_prim : IntervalIntegrable
      (fun u ↦ α * Real.exp (-α * u) * ∫ s in (0 : ℝ)..u, ψ s) volume 0 T := by
    let ψ_ext : ℝ → ℝ := (Ioc 0 T).indicator ψ
    have hcont_prim : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, ψ_ext s) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ ((integrable_indicator_iff measurableSet_Ioc).mpr hψ).intervalIntegrable) 0
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine (hc_αexp.mul hcont_prim).integrableOn_Ioc.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    change (α * Real.exp (-α * u)) * (∫ s in (0 : ℝ)..u, ψ_ext s) = _
    congr 1
    rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hm : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans hu.2⟩
    exact indicator_of_mem hm ψ
  have hlhs_split : (∫ s in (0 : ℝ)..T, Real.exp (-α * s) * (ψ s - α * φ s)) =
      (∫ s in (0 : ℝ)..T, Real.exp (-α * s) * ψ s) -
        ∫ s in (0 : ℝ)..T, α * Real.exp (-α * s) * φ s := by
    rw [show (fun s ↦ Real.exp (-α * s) * (ψ s - α * φ s)) =
        fun s ↦ Real.exp (-α * s) * ψ s - α * Real.exp (-α * s) * φ s by ext s; ring,
      intervalIntegral.integral_sub hi_exp_ψ hi_αexp_φ]
  have hrhs_split : (∫ u in (0 : ℝ)..T,
      α * Real.exp (-α * u) * (φ u - φ₀ - ∫ s in (0 : ℝ)..u, ψ s)) =
      (∫ u in (0 : ℝ)..T, α * Real.exp (-α * u) * φ u) -
        (∫ u in (0 : ℝ)..T, α * Real.exp (-α * u)) * φ₀ -
        ∫ u in (0 : ℝ)..T, α * Real.exp (-α * u) * (∫ s in (0 : ℝ)..u, ψ s) := by
    rw [show (fun u ↦ α * Real.exp (-α * u) * (φ u - φ₀ - ∫ s in (0 : ℝ)..u, ψ s)) =
        fun u ↦ (α * Real.exp (-α * u) * φ u - α * Real.exp (-α * u) * φ₀) -
          α * Real.exp (-α * u) * ∫ s in (0 : ℝ)..u, ψ s by ext u; ring,
      intervalIntegral.integral_sub (hi_αexp_φ.sub hi_const) hi_prim,
      intervalIntegral.integral_sub hi_αexp_φ hi_const, intervalIntegral.integral_mul_const]
  have htri_rhs : (∫ s in (0 : ℝ)..T, (Real.exp (-α * s) - Real.exp (-α * T)) * ψ s) =
      (∫ s in (0 : ℝ)..T, Real.exp (-α * s) * ψ s) -
        Real.exp (-α * T) * ∫ s in (0 : ℝ)..T, ψ s := by
    have hi_ψ : IntervalIntegrable ψ volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hψ
    rw [show (fun s ↦ (Real.exp (-α * s) - Real.exp (-α * T)) * ψ s) =
        fun s ↦ Real.exp (-α * s) * ψ s - Real.exp (-α * T) * ψ s by ext s; ring,
      intervalIntegral.integral_sub hi_exp_ψ (hi_ψ.const_mul _),
      intervalIntegral.integral_const_mul]
  rw [hlhs_split, hrhs_split, intervalIntegral_mul_exp_neg α 0 T, mul_zero, Real.exp_zero,
    triangle_fubini_exp_neg hT hψ, htri_rhs]
  ring

namespace IsStandardMarkovProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- **Inclusion `𝒟 ⊆ 𝒟_α` with `A_α f = Af - α f` (line 436)**. -/
theorem inKilledExtendedDomain_of_inExtendedDomain (hM : IsStandardMarkovProcess ℱ P X)
    (α : ℝ) {f Af : ℝ → ℝ} (hf : InExtendedDomain ℱ P X f Af)
    (hint : ∀ (x : ℝ) (t : ℝ≥0),
      ∫⁻ s in Iic t,
        (∫⁻ ω, ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|) ∂(P x)) ∂TauCeti.nnvolume < ⊤) :
    InKilledExtendedDomain ℱ P X α f (fun y ↦ Af y - α * f y) := by
  let Aαf : ℝ → ℝ := fun y ↦ Af y - α * f y
  have hAαf_m : Measurable Aαf := hf.measurable_Af.sub (measurable_const.mul hf.measurable_f)
  have hprod_m : Measurable (fun p : ℝ≥0 × Ω ↦
      ENNReal.ofReal (|f (X p.1 p.2)| + |Af (X p.1 p.2)|)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_abs.measurable.comp hf.measurable_f).comp hM.measurable_uncurry).add
        ((continuous_abs.measurable.comp hf.measurable_Af).comp hM.measurable_uncurry))
  have hsum_ae (x : ℝ) (t : ℝ≥0) : ∀ᵐ ω ∂(P x),
      ∫⁻ s in Iic t, ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|) ∂TauCeti.nnvolume < ⊤ := by
    have := hM.isProbabilityMeasure x
    have hlt : ∫⁻ ω, (∫⁻ s in Iic t,
        ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|) ∂TauCeti.nnvolume) ∂(P x) < ⊤ := by
      have hsw : (∫⁻ ω, (∫⁻ s in Iic t,
          ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|) ∂TauCeti.nnvolume) ∂(P x)) =
          ∫⁻ s in Iic t,
            (∫⁻ ω, ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|) ∂(P x)) ∂TauCeti.nnvolume :=
        lintegral_lintegral_swap (hprod_m.comp measurable_swap).aemeasurable
      rw [hsw]; exact hint x t
    exact ae_lt_top hprod_m.lintegral_prod_left' hlt.ne
  have hAαf_bound (t s : ℝ≥0) (hs : s ≤ t) (ω : Ω) :
      Real.exp (-α * (s : ℝ)) * |Aαf (X s ω)| ≤
        (max 1 (Real.exp (-α * (t : ℝ))) * (1 + |α|)) * (|f (X s ω)| + |Af (X s ω)|) := by
    have hs_t : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs
    have hexp_le : Real.exp (-α * (s : ℝ)) ≤ max 1 (Real.exp (-α * (t : ℝ))) := by
      by_cases hα : 0 ≤ α
      · exact (Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])).trans (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (by nlinarith [hs_t])).trans (le_max_right _ _)
    have habs_le : |Aαf (X s ω)| ≤ (1 + |α|) * (|f (X s ω)| + |Af (X s ω)|) := by
      have htri : |Af (X s ω) - α * f (X s ω)| ≤ |Af (X s ω)| + |α| * |f (X s ω)| := by
        simpa [abs_mul] using abs_sub (Af (X s ω)) (α * f (X s ω))
      nlinarith [abs_nonneg (f (X s ω)), abs_nonneg (Af (X s ω)), abs_nonneg α]
    calc
      Real.exp (-α * (s : ℝ)) * |Aαf (X s ω)|
        ≤ max 1 (Real.exp (-α * (t : ℝ))) * ((1 + |α|) * (|f (X s ω)| + |Af (X s ω)|)) :=
          mul_le_mul hexp_le habs_le (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
      _ = (max 1 (Real.exp (-α * (t : ℝ))) * (1 + |α|)) * (|f (X s ω)| + |Af (X s ω)|) := by ring
  refine ⟨hf.measurable_f, hAαf_m, fun x t ↦ ?_, fun x ↦ ?_⟩
  · filter_upwards [hsum_ae x t] with ω hω
    let C : ℝ := max 1 (Real.exp (-α * (t : ℝ))) * (1 + |α|)
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (a := ENNReal.ofReal C) ENNReal.ofReal_lt_top hω)
    have hconst_m : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal C *
        ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|)) :=
      measurable_const.mul (hprod_m.comp (measurable_id.prodMk measurable_const))
    have hconst_eq : ENNReal.ofReal C *
        (∫⁻ s in Iic t, ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|) ∂TauCeti.nnvolume) =
        ∫⁻ s in Iic t, ENNReal.ofReal C *
          ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|) ∂TauCeti.nnvolume :=
      (lintegral_const_mul _ (hprod_m.comp (measurable_id.prodMk measurable_const))).symm
    rw [hconst_eq]
    refine setLIntegral_mono hconst_m fun s hs ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C)]
    exact ENNReal.ofReal_le_ofReal (hAαf_bound t s hs ω)
  · have := hM.isProbabilityMeasure x
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
      f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)
    let Mα : ℝ≥0 → Ω → ℝ := fun t ω ↦
      Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)
    have hM_mart : Martingale M ℱ (P x) := hf.martingale x
    have hpath_int (T : ℝ≥0) : ∀ᵐ ω ∂(P x),
        IntegrableOn (fun r : ℝ ↦ f (X r.toNNReal ω)) (Ioc 0 (T : ℝ)) volume ∧
          IntegrableOn (fun r : ℝ ↦ Af (X r.toNNReal ω)) (Ioc 0 (T : ℝ)) volume := by
      filter_upwards [hsum_ae x T] with ω hω
      have hXω : Measurable (fun s : ℝ≥0 ↦ X s ω) :=
        hM.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
      have hsum_m : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|)) :=
        hprod_m.comp (measurable_id.prodMk measurable_const)
      rw [nnvolume_Iic_lintegral_eq_Ioc hsum_m T] at hω
      have hf_m : Measurable (fun r : ℝ ↦ f (X r.toNNReal ω)) :=
        hf.measurable_f.comp (hXω.comp measurable_real_toNNReal)
      have hAf_m : Measurable (fun r : ℝ ↦ Af (X r.toNNReal ω)) :=
        hf.measurable_Af.comp (hXω.comp measurable_real_toNNReal)
      refine ⟨⟨hf_m.aestronglyMeasurable, ?_⟩, ⟨hAf_m.aestronglyMeasurable, ?_⟩⟩
      · rw [hasFiniteIntegral_iff_eNorm]
        refine lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hω
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (abs_nonneg _))
      · rw [hasFiniteIntegral_iff_eNorm]
        refine lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hω
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (abs_nonneg _))
    have hMα_adap : StronglyAdapted ℱ Mα := by
      have hK_prog : IsStronglyProgressive ℱ
          (fun s ω ↦ Real.exp (-α * (s : ℝ)) * Aαf (X s ω)) := fun t ↦ by
        have hm1 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
            (fun p : Iic t × Ω ↦ Real.exp (-α * ((p.1 : ℝ≥0) : ℝ))) :=
          (Real.continuous_exp.measurable.comp ((measurable_const.mul
            (NNReal.continuous_coe.measurable.comp measurable_subtype_coe)).comp
              measurable_fst)).stronglyMeasurable
        have hm2 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
            (fun p : Iic t × Ω ↦ Aαf (X (p.1 : ℝ≥0) p.2)) :=
          (hAαf_m.comp (hM.isStronglyProgressive t).measurable).stronglyMeasurable
        exact hm1.mul hm2
      have hint_adap := hK_prog.stronglyAdapted_timeIntegral
      intro t
      have hfXt : StronglyMeasurable[ℱ t] (fun ω ↦ f (X t ω)) :=
        (hf.measurable_f.comp (hM.adapted t)).stronglyMeasurable
      have hfX0 : StronglyMeasurable[ℱ t] (fun ω ↦ f (X 0 ω)) :=
        ((hf.measurable_f.comp (hM.adapted 0)).mono (ℱ.mono zero_le) le_rfl).stronglyMeasurable
      have hint_t : StronglyMeasurable[ℱ t]
          (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) := by
        have heq_f : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) =
            fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (-α * (s.toNNReal : ℝ)) * Aαf (X s.toNNReal ω) := by
          ext ω
          rw [intervalIntegral.integral_of_le t.coe_nonneg,
            intervalIntegral.integral_of_le t.coe_nonneg]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [Real.coe_toNNReal s hs.1.le]
        rw [heq_f]; exact hint_adap t
      exact ((stronglyMeasurable_const.mul hfXt).sub hfX0).sub hint_t
    have hS_prod (T : ℝ≥0) : Integrable
        (fun p : ℝ × Ω ↦ |f (X p.1.toNNReal p.2)| + |Af (X p.1.toNNReal p.2)|)
        ((volume.restrict (Ioc 0 (T : ℝ))).prod (P x)) := by
      have hm_pair : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
        (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
      have hm_S : Measurable (fun p : ℝ × Ω ↦
          |f (X p.1.toNNReal p.2)| + |Af (X p.1.toNNReal p.2)|) :=
        (((continuous_abs.measurable.comp hf.measurable_f).comp hM.measurable_uncurry).add
          ((continuous_abs.measurable.comp hf.measurable_Af).comp hM.measurable_uncurry)).comp
          hm_pair
      refine ⟨hm_S.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm,
        lintegral_prod (fun p : ℝ × Ω ↦ ‖|f (X p.1.toNNReal p.2)| + |Af (X p.1.toNNReal p.2)|‖ₑ)
          hm_S.eNorm.aemeasurable]
      have heq : (∫⁻ r in Ioc 0 (T : ℝ), (∫⁻ ω,
          ‖|f (X r.toNNReal ω)| + |Af (X r.toNNReal ω)|‖ₑ ∂(P x)) ∂volume) =
          ∫⁻ s in Iic T,
            (∫⁻ ω, ENNReal.ofReal (|f (X s ω)| + |Af (X s ω)|) ∂(P x)) ∂TauCeti.nnvolume := by
        rw [nnvolume_Iic_lintegral_eq_Ioc hprod_m.lintegral_prod_right' T]
        refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      rw [heq]; exact hint x T
    have hProdM (T : ℝ≥0) : Integrable
        (fun p : ℝ × Ω ↦ α * Real.exp (-α * p.1) * M p.1.toNNReal p.2)
        ((volume.restrict (Ioc 0 (T : ℝ))).prod (P x)) := by
      let μT := volume.restrict (Ioc 0 (T : ℝ))
      have : IsFiniteMeasure μT :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have hm_pair : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
        (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
      have hAf_ind : StronglyMeasurable (Function.uncurry fun (s : ℝ) (p : ℝ × Ω) ↦
          (Ioc 0 (p.1.toNNReal : ℝ)).indicator (fun r ↦ Af (X r.toNNReal p.2)) s) := by
        have hind_set : MeasurableSet {q : ℝ × (ℝ × Ω) | 0 < q.1 ∧ q.1 ≤ (q.2.1.toNNReal : ℝ)} :=
          (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_fst
            (NNReal.continuous_coe.measurable.comp
              (measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd))))
        have hval : Measurable (fun q : ℝ × (ℝ × Ω) ↦ Af (X q.1.toNNReal q.2.2)) :=
          hf.measurable_Af.comp (hM.measurable_uncurry.comp
            ((measurable_real_toNNReal.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd)))
        have heq_f : (Function.uncurry fun (s : ℝ) (p : ℝ × Ω) ↦
            (Ioc 0 (p.1.toNNReal : ℝ)).indicator (fun r ↦ Af (X r.toNNReal p.2)) s) =
            {q : ℝ × (ℝ × Ω) | 0 < q.1 ∧ q.1 ≤ (q.2.1.toNNReal : ℝ)}.indicator
              (fun q ↦ Af (X q.1.toNNReal q.2.2)) := by
          ext ⟨s, p⟩
          dsimp only [Function.uncurry_apply_pair]
          by_cases hq : s ∈ Ioc 0 (p.1.toNNReal : ℝ)
          · have hm : (s, p) ∈ {q : ℝ × (ℝ × Ω) | 0 < q.1 ∧ q.1 ≤ (q.2.1.toNNReal : ℝ)} := hq
            rw [indicator_of_mem hq, indicator_of_mem hm]
          · have hm : (s, p) ∉ {q : ℝ × (ℝ × Ω) | 0 < q.1 ∧ q.1 ≤ (q.2.1.toNNReal : ℝ)} := hq
            rw [indicator_of_notMem hq, indicator_of_notMem hm]
        rw [heq_f]; exact hval.stronglyMeasurable.indicator hind_set
      have hM_joint : Measurable (fun p : ℝ × Ω ↦ M p.1.toNNReal p.2) := by
        have h1 : Measurable (fun p : ℝ × Ω ↦ f (X p.1.toNNReal p.2)) :=
          (hf.measurable_f.comp hM.measurable_uncurry).comp hm_pair
        have h2 : Measurable (fun p : ℝ × Ω ↦ f (X 0 p.2)) :=
          (hf.measurable_f.comp (hM.measurable_eval 0)).comp measurable_snd
        have h3 : Measurable (fun p : ℝ × Ω ↦
            ∫ s in (0 : ℝ)..(p.1.toNNReal : ℝ), Af (X s.toNNReal p.2)) := by
          have hint_m : Measurable (fun p : ℝ × Ω ↦ ∫ s, (Ioc 0 (p.1.toNNReal : ℝ)).indicator
              (fun r ↦ Af (X r.toNNReal p.2)) s ∂volume) :=
            (hAf_ind.integral_prod_left (μ := volume)).measurable
          have heq_f : (fun p : ℝ × Ω ↦
              ∫ s in (0 : ℝ)..(p.1.toNNReal : ℝ), Af (X s.toNNReal p.2)) =
              fun p : ℝ × Ω ↦ ∫ s, (Ioc 0 (p.1.toNNReal : ℝ)).indicator
                (fun r ↦ Af (X r.toNNReal p.2)) s ∂volume := by
            ext p
            rw [intervalIntegral.integral_of_le (p.1.toNNReal).coe_nonneg,
              integral_indicator measurableSet_Ioc]
          rw [heq_f]; exact hint_m
        exact (h1.sub h2).sub h3
      have hf0 : Integrable (fun p : ℝ × Ω ↦ |f (X 0 p.2)|) (μT.prod (P x)) := by
        have h0_int : Integrable (fun ω ↦ |f (X 0 ω)|) (P x) :=
          (integrable_const |f x|).congr ((hM.init_ae x).mono fun ω hω ↦ by dsimp only; rw [hω])
        exact ((integrable_const (1 : ℝ) (μ := μT)).smul_prod h0_int).congr
          (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])
      have hAf_int : Integrable (fun ω ↦ ∫ r in Ioc 0 (T : ℝ), |Af (X r.toNNReal ω)|) (P x) := by
        have hAf_p : Integrable (fun p : ℝ × Ω ↦ |Af (X p.1.toNNReal p.2)|) (μT.prod (P x)) :=
          (hS_prod T).mono'
            (((continuous_abs.measurable.comp hf.measurable_Af).comp hM.measurable_uncurry).comp
              hm_pair).aestronglyMeasurable
            (ae_of_all _ fun _ ↦ by
              rw [Real.norm_eq_abs, abs_abs]; exact le_add_of_nonneg_left (abs_nonneg _))
        exact hAf_p.integral_prod_right
      have hdom : Integrable (fun p : ℝ × Ω ↦
          (|α| * max 1 (Real.exp (-α * (T : ℝ)))) *
            ((|f (X p.1.toNNReal p.2)| + |Af (X p.1.toNNReal p.2)|) + |f (X 0 p.2)| +
              ∫ r in Ioc 0 (T : ℝ), |Af (X r.toNNReal p.2)|)) (μT.prod (P x)) :=
        (((hS_prod T).add hf0).add
          (((integrable_const (1 : ℝ) (μ := μT)).smul_prod hAf_int).congr
            (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]))).const_mul _
      have hα_cont : Continuous (fun r : ℝ ↦ α * Real.exp (-α * r)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      refine hdom.mono'
        ((hα_cont.measurable.comp measurable_fst).mul hM_joint).aestronglyMeasurable ?_
      have hleft : ∀ᵐ p : ℝ × Ω ∂(μT.prod (P x)), p.1 ∈ Ioc 0 (T : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      have hright : ∀ᵐ p : ℝ × Ω ∂(μT.prod (P x)),
          IntegrableOn (fun r : ℝ ↦ f (X r.toNNReal p.2)) (Ioc 0 (T : ℝ)) volume ∧
            IntegrableOn (fun r : ℝ ↦ Af (X r.toNNReal p.2)) (Ioc 0 (T : ℝ)) volume :=
        Measure.quasiMeasurePreserving_snd.ae (hpath_int T)
      filter_upwards [hleft, hright] with ⟨u, ω⟩ hu hω_int
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * u) ≤ max 1 (Real.exp (-α * (T : ℝ))) := by
        by_cases hα : 0 ≤ α
        · exact (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])).trans (le_max_left _ _)
        · exact (Real.exp_le_exp.mpr (by nlinarith [hu.2])).trans (le_max_right _ _)
      have hu_eq : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1.le
      have hM_le : |M u.toNNReal ω| ≤ (|f (X u.toNNReal ω)| + |Af (X u.toNNReal ω)|) +
          |f (X 0 ω)| + ∫ r in Ioc 0 (T : ℝ), |Af (X r.toNNReal ω)| := by
        have h1 : |M u.toNNReal ω| ≤ |f (X u.toNNReal ω)| + |f (X 0 ω)| +
            |∫ s in (0 : ℝ)..(u.toNNReal : ℝ), Af (X s.toNNReal ω)| := by
          linarith [abs_sub (f (X u.toNNReal ω) - f (X 0 ω))
            (∫ s in (0 : ℝ)..(u.toNNReal : ℝ), Af (X s.toNNReal ω)),
            abs_sub (f (X u.toNNReal ω)) (f (X 0 ω))]
        have h2 : |∫ s in (0 : ℝ)..(u.toNNReal : ℝ), Af (X s.toNNReal ω)| ≤
            ∫ r in Ioc 0 (T : ℝ), |Af (X r.toNNReal ω)| := by
          rw [hu_eq, intervalIntegral.integral_of_le hu.1.le]
          exact abs_integral_le_integral_abs.trans
            (setIntegral_mono_set hω_int.2.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans hu.2⟩))
        linarith [abs_nonneg (Af (X u.toNNReal ω))]
      have hle_exp : |α| * Real.exp (-α * u) * |M u.toNNReal ω| ≤
          (|α| * max 1 (Real.exp (-α * (T : ℝ)))) * |M u.toNNReal ω| := by
        have h1 : |α| * Real.exp (-α * u) ≤ |α| * max 1 (Real.exp (-α * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hM_le
        (mul_nonneg (abs_nonneg α) (le_trans zero_le_one (le_max_left 1 (Real.exp (-α * (T : ℝ))))))
      rw [mul_assoc (|α|) (max 1 (Real.exp (-α * (T : ℝ))))] at hle_exp h2
      exact hle_exp.trans h2
    have hMα_ae (t : ℝ≥0) : Mα t =ᵐ[P x] fun ω ↦
        Real.exp (-α * (t : ℝ)) * M t ω +
          ∫ u in (0 : ℝ)..(t : ℝ), α * Real.exp (-α * u) * M u.toNNReal ω := by
      filter_upwards [hpath_int t] with ω ⟨hφ, hψ⟩
      have hibp := ibp_killed_path t.coe_nonneg hφ hψ (α := α) (φ₀ := f (X 0 ω))
      have hL : Mα t ω = Real.exp (-α * (t : ℝ)) * (fun r ↦ f (X r.toNNReal ω)) (t : ℝ) -
          f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-α * s) * (Af (X s.toNNReal ω) - α * f (X s.toNNReal ω)) := by
        simp [Mα, Aαf]
      have hR : Real.exp (-α * (t : ℝ)) * M t ω +
          ∫ u in (0 : ℝ)..(t : ℝ), α * Real.exp (-α * u) * M u.toNNReal ω =
          Real.exp (-α * (t : ℝ)) * ((fun r ↦ f (X r.toNNReal ω)) (t : ℝ) - f (X 0 ω) -
            ∫ s in (0 : ℝ)..(t : ℝ), Af (X s.toNNReal ω)) +
          ∫ u in (0 : ℝ)..(t : ℝ), α * Real.exp (-α * u) *
            (f (X u.toNNReal ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..u, Af (X s.toNNReal ω)) := by
        simp only [M, Real.toNNReal_coe]
        congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hu0 : 0 ≤ u := by
          rw [Set.uIcc_of_le t.coe_nonneg] at hu; exact hu.1
        rw [Real.coe_toNNReal u hu0]
      rw [hL, hR]; exact hibp
    have hMα_int (t : ℝ≥0) : Integrable (Mα t) (P x) := by
      have hint_u : Integrable
          (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), α * Real.exp (-α * u) * M u.toNNReal ω) (P x) := by
        simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using
          (hProdM t).integral_prod_right
      exact (((hM_mart.integrable t).const_mul _).add hint_u).congr (hMα_ae t).symm
    refine ⟨(hMα_adap.martingale_iff_setIntegral_eq hMα_int).mpr fun t₁ t₂ ht A hA ↦ ?_, ?_⟩
    · have hA_m : MeasurableSet A := ℱ.le t₁ A hA
      have hset_eq (t : ℝ≥0) : ∫ ω in A, Mα t ω ∂(P x) =
          Real.exp (-α * (t : ℝ)) * (∫ ω in A, M t ω ∂(P x)) +
            ∫ u in Ioc 0 (t : ℝ), α * Real.exp (-α * u) *
              (∫ ω in A, M u.toNNReal ω ∂(P x)) ∂volume := by
        have hae_A : ∀ᵐ ω ∂((P x).restrict A), Mα t ω =
            Real.exp (-α * (t : ℝ)) * M t ω +
              ∫ u in Ioc 0 (t : ℝ), α * Real.exp (-α * u) * M u.toNNReal ω ∂volume := by
          filter_upwards [ae_restrict_of_ae (hMα_ae t)] with ω hω
          rwa [intervalIntegral.integral_of_le t.coe_nonneg] at hω
        have hprod_A : Integrable
            (fun p : ℝ × Ω ↦ α * Real.exp (-α * p.1) * M p.1.toNNReal p.2)
            ((volume.restrict (Ioc 0 (t : ℝ))).prod ((P x).restrict A)) := by
          have hsub_A : ((volume.restrict (Ioc 0 (t : ℝ))).prod ((P x).restrict A)) =
              ((volume.restrict (Ioc 0 (t : ℝ))).prod (P x)).restrict (univ ×ˢ A) := by
            rw [← Measure.prod_restrict univ A, Measure.restrict_univ]
          rw [hsub_A]; exact (hProdM t).restrict
        rw [integral_congr_ae hae_A,
          integral_add ((hM_mart.integrable t).integrableOn.const_mul _)
            hprod_A.integral_prod_right,
          integral_const_mul, ← integral_prod_symm _ hprod_A, integral_prod _ hprod_A]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        exact integral_const_mul (α * Real.exp (-α * u)) (fun ω ↦ M u.toNNReal ω)
          (μ := (P x).restrict A)
      rw [hset_eq t₁, hset_eq t₂]
      have ht_real : (t₁ : ℝ) ≤ (t₂ : ℝ) := NNReal.coe_le_coe.mpr ht
      have hunion : Ioc (0 : ℝ) (t₂ : ℝ) = Ioc 0 (t₁ : ℝ) ∪ Ioc (t₁ : ℝ) (t₂ : ℝ) :=
        (Ioc_union_Ioc_eq_Ioc t₁.coe_nonneg ht_real).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) (t₁ : ℝ)) (Ioc (t₁ : ℝ) (t₂ : ℝ)) :=
        Ioc_disjoint_Ioc_of_le le_rfl
      have hg_int : IntegrableOn
          (fun u : ℝ ↦ α * Real.exp (-α * u) * ∫ ω in A, M u.toNNReal ω ∂(P x))
          (Ioc 0 (t₂ : ℝ)) volume := by
        have hprod_A : Integrable
            (fun p : ℝ × Ω ↦ α * Real.exp (-α * p.1) * M p.1.toNNReal p.2)
            ((volume.restrict (Ioc 0 (t₂ : ℝ))).prod ((P x).restrict A)) := by
          have hsub_A : ((volume.restrict (Ioc 0 (t₂ : ℝ))).prod ((P x).restrict A)) =
              ((volume.restrict (Ioc 0 (t₂ : ℝ))).prod (P x)).restrict (univ ×ˢ A) := by
            rw [← Measure.prod_restrict univ A, Measure.restrict_univ]
          rw [hsub_A]; exact (hProdM t₂).restrict
        have h_eq : (fun u : ℝ ↦ ∫ ω in A, α * Real.exp (-α * u) * M u.toNNReal ω ∂(P x)) =
            fun u : ℝ ↦ α * Real.exp (-α * u) * ∫ ω in A, M u.toNNReal ω ∂(P x) :=
          funext fun u ↦ integral_const_mul _ _
        simpa only [IntegrableOn, h_eq] using hprod_A.integral_prod_left
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (hg_int.mono_set (Ioc_subset_Ioc_right ht_real))
        (hg_int.mono_set (Ioc_subset_Ioc_left t₁.coe_nonneg))]
      have htail : ∫ u in Ioc (t₁ : ℝ) (t₂ : ℝ),
          α * Real.exp (-α * u) * (∫ ω in A, M u.toNNReal ω ∂(P x)) =
          (Real.exp (-α * (t₁ : ℝ)) - Real.exp (-α * (t₂ : ℝ))) *
            (∫ ω in A, M t₁ ω ∂(P x)) := by
        have hcongr : ∀ u ∈ Ioc (t₁ : ℝ) (t₂ : ℝ),
            α * Real.exp (-α * u) * (∫ ω in A, M u.toNNReal ω ∂(P x)) =
              (α * Real.exp (-α * u)) * (∫ ω in A, M t₁ ω ∂(P x)) := by
          intro u hu
          have hle_u : t₁ ≤ u.toNNReal := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal u (t₁.coe_nonneg.trans hu.1.le)]
            exact hu.1.le
          rw [← hM_mart.setIntegral_eq hle_u hA]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_mul_const,
          ← intervalIntegral.integral_of_le ht_real, intervalIntegral_mul_exp_neg]
      rw [htail, ← hM_mart.setIntegral_eq ht hA]; ring
    · filter_upwards [hf.ae_isRightContinuous x, ae_all_iff.mpr fun N : ℕ ↦ hpath_int (N : ℝ≥0)]
        with ω hM_rc hN_int t
      obtain ⟨N, hN⟩ := exists_nat_gt t
      have htN : (t : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hprim_cont {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 (N : ℝ)) volume) :
          ContinuousWithinAt (fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(u : ℝ), g s) (Ioi t) t := by
        let g_ext : ℝ → ℝ := (Ioc 0 (N : ℝ)).indicator g
        have hc : Continuous (fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(u : ℝ), g_ext s) :=
          (intervalIntegral.continuous_primitive
            (fun a b ↦ ((integrable_indicator_iff measurableSet_Ioc).mpr hg).intervalIntegrable)
            0).comp NNReal.continuous_coe
        refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hN)] with u hu
          rw [intervalIntegral.integral_of_le u.coe_nonneg,
            intervalIntegral.integral_of_le u.coe_nonneg]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hm : s ∈ Ioc 0 (N : ℝ) := ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr hu.le)⟩
          exact (indicator_of_mem hm (f := g)).symm
        · rw [intervalIntegral.integral_of_le t.coe_nonneg,
            intervalIntegral.integral_of_le t.coe_nonneg]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hm : s ∈ Ioc 0 (N : ℝ) := ⟨hs.1, hs.2.trans htN.le⟩
          exact (indicator_of_mem hm (f := g)).symm
      have hAf_rc := hprim_cont (hN_int N).2
      have hfX_rc : ContinuousWithinAt (fun u : ℝ≥0 ↦ f (X u ω)) (Ioi t) t := by
        have heq : (fun u : ℝ≥0 ↦ f (X u ω)) =
            fun u ↦ (M u ω + f (X 0 ω)) + ∫ s in (0 : ℝ)..(u : ℝ), Af (X s.toNNReal ω) := by
          ext u; dsimp only [M]; ring
        rw [heq]
        exact ((hM_rc t).add continuousWithinAt_const).add hAf_rc
      have hAα_int : IntegrableOn
          (fun s : ℝ ↦ Real.exp (-α * s) * Aαf (X s.toNNReal ω)) (Ioc 0 (N : ℝ)) volume := by
        have hexp_c : Continuous (fun s : ℝ ↦ Real.exp (-α * s)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have hdiff : IntegrableOn (fun s : ℝ ↦ Aαf (X s.toNNReal ω)) (Ioc 0 (N : ℝ)) volume :=
          (hN_int N).2.sub ((hN_int N).1.const_mul α)
        refine hdiff.bdd_mul (c := max 1 (Real.exp (-α * (N : ℝ)))) hexp_c.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        by_cases hα : 0 ≤ α
        · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])).trans (le_max_left _ _)
        · exact (Real.exp_le_exp.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
      have hexp_rc : ContinuousWithinAt (fun u : ℝ≥0 ↦ Real.exp (-α * (u : ℝ))) (Ioi t) t :=
        (Real.continuous_exp.comp ((continuous_const (y := -α)).mul
          NNReal.continuous_coe)).continuousWithinAt
      exact ((hexp_rc.mul hfX_rc).sub continuousWithinAt_const).sub (hprim_cont hAα_int)

/-- **Resolvent–generator inversion (`\eqref{eq:invExtended}`, lines 421–434)**. -/
theorem eq_integral_neg_killedGenerator_greenMeasure (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {f Aαf : ℝ → ℝ} (hf : InKilledExtendedDomain ℱ P X α f Aαf)
    (htend : ∀ x : ℝ, Tendsto (fun t : ℝ≥0 ↦ ∫ ω, Real.exp (-α * (t : ℝ)) * f (X t ω) ∂(P x))
      atTop (𝓝 0))
    (hint : ∀ x : ℝ, ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
      (∫⁻ ω, ENNReal.ofReal |Aαf (X s ω)| ∂(P x)) ∂TauCeti.nnvolume < ⊤) (x : ℝ) :
    Integrable (fun y ↦ -Aαf y) (greenMeasure P X α x) ∧
      f x = ∫ y, -Aαf y ∂(greenMeasure P X α x) ∧
      f x = resolvent P X α (fun y ↦ -Aαf y) x := by
  have := hM.isProbabilityMeasure x
  have _ := hM.isFiniteMeasure_greenMeasure hα x
  have hneg_m : Measurable (fun y ↦ -Aαf y) := hf.measurable_Aαf.neg
  have hneg_int : Integrable (fun y ↦ -Aαf y) (greenMeasure P X α x) := by
    rw [hM.integrable_greenMeasure_iff α x hneg_m]
    simpa only [abs_neg] using hint x
  have hres_eq := hM.resolvent_eq_integral_greenMeasure α x hneg_m hneg_int
  suffices hfx : f x = resolvent P X α (fun y ↦ -Aαf y) x by
    exact ⟨hneg_int, hfx.trans hres_eq, hfx⟩
  have htime_int : Integrable
      (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * ∫ ω, -Aαf (X s ω) ∂(P x)) TauCeti.nnvolume :=
    IsStandardMarkovProcess.integrable_time_integral_of_integrable_greenMeasure hM α x hneg_m
      hneg_int
  have hstep (t : ℝ≥0) : f x = (∫ ω, Real.exp (-α * (t : ℝ)) * f (X t ω) ∂(P x)) +
      ∫ s in Iic t, Real.exp (-α * (s : ℝ)) * (∫ ω, -Aαf (X s ω) ∂(P x)) ∂TauCeti.nnvolume := by
    let Mα : ℝ≥0 → Ω → ℝ := fun u ω ↦
      Real.exp (-α * (u : ℝ)) * f (X u ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)
    have hmart := hf.martingale x
    have hzero : ∫ ω, Mα t ω ∂(P x) = 0 := by
      have heq := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
      rw [Measure.restrict_univ] at heq
      have h0 : Mα 0 = fun _ ↦ 0 := by ext ω; simp [Mα]
      have h0' : (fun ω ↦ Real.exp (-α * ((0 : ℝ≥0) : ℝ)) * f (X 0 ω) - f (X 0 ω) -
          ∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) =
          fun _ ↦ 0 := h0
      change ∫ ω, Mα t ω ∂(P x) = 0
      dsimp only [Mα]
      rw [← heq, h0', integral_zero]
    have hf0_int : Integrable (fun ω ↦ f (X 0 ω)) (P x) :=
      (integrable_const (f x)).congr ((hM.init_ae x).mono fun ω hω ↦ by dsimp only; rw [hω])
    have hf0_val : ∫ ω, f (X 0 ω) ∂(P x) = f x := by
      have h0e : (fun ω ↦ f (X 0 ω)) =ᵐ[P x] fun _ ↦ f x :=
        (hM.init_ae x).mono fun ω hω ↦ by dsimp only; rw [hω]
      rw [integral_congr_ae h0e, integral_const, probReal_univ, one_smul]
    have hdr_prod : Integrable (fun p : ℝ × Ω ↦ Real.exp (-α * p.1) * Aαf (X p.1.toNNReal p.2))
        ((volume.restrict (Ioc 0 (t : ℝ))).prod (P x)) := by
      have hm : Measurable (fun p : ℝ × Ω ↦ Real.exp (-α * p.1) * Aαf (X p.1.toNNReal p.2)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
          measurable_fst).mul (hf.measurable_Aαf.comp (hM.measurable_uncurry.comp
          ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm,
        lintegral_prod (fun p : ℝ × Ω ↦ ‖Real.exp (-α * p.1) * Aαf (X p.1.toNNReal p.2)‖ₑ)
          hm.eNorm.aemeasurable]
      have hle : (∫⁻ r in Ioc 0 (t : ℝ),
          (∫⁻ ω, ‖Real.exp (-α * r) * Aαf (X r.toNNReal ω)‖ₑ ∂(P x)) ∂volume) ≤
          ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
            (∫⁻ ω, ENNReal.ofReal |Aαf (X s ω)| ∂(P x)) ∂TauCeti.nnvolume := by
        calc
          _ = ∫⁻ s in Iic t, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
                (∫⁻ ω, ENNReal.ofReal |Aαf (X s ω)| ∂(P x)) ∂TauCeti.nnvolume := by
            have hm_exp : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ)))) :=
              ENNReal.measurable_ofReal.comp
                (Real.continuous_exp.comp ((continuous_const (y := -α)).mul
                  NNReal.continuous_coe)).measurable
            have hl_m : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
                ∫⁻ ω, ENNReal.ofReal |Aαf (X s ω)| ∂(P x)) :=
              hm_exp.mul
                (((ENNReal.measurable_ofReal.comp
                  (continuous_abs.measurable.comp hf.measurable_Aαf)).comp
                    hM.measurable_uncurry).lintegral_prod_right')
            rw [nnvolume_Iic_lintegral_eq_Ioc hl_m t]
            refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            rw [Real.coe_toNNReal r hr.1.le]
            have hm_r : Measurable (fun ω ↦ ENNReal.ofReal |Aαf (X r.toNNReal ω)|) :=
              (ENNReal.measurable_ofReal.comp
                (continuous_abs.measurable.comp hf.measurable_Aαf)).comp
                (hM.measurable_eval r.toNNReal)
            rw [← lintegral_const_mul (ENNReal.ofReal (Real.exp (-α * r))) hm_r]
            refine lintegral_congr fun ω ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _),
              ENNReal.ofReal_mul (Real.exp_pos _).le]
          _ ≤ _ := setLIntegral_le_lintegral _ _
      exact lt_of_le_of_lt hle (hint x)
    have hdr_int : Integrable
        (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) (P x) := by
      simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using hdr_prod.integral_prod_right
    have hfXt_int : Integrable (fun ω ↦ Real.exp (-α * (t : ℝ)) * f (X t ω)) (P x) := by
      have heq : (fun ω ↦ Real.exp (-α * (t : ℝ)) * f (X t ω)) =
          fun ω ↦ Mα t ω + f (X 0 ω) +
            ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω) := by
        ext ω; dsimp only [Mα]; ring
      rw [heq]; exact ((hmart.integrable t).add hf0_int).add hdr_int
    have hlin : ∫ ω, Mα t ω ∂(P x) =
        (∫ ω, Real.exp (-α * (t : ℝ)) * f (X t ω) ∂(P x)) - f x -
          ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) ∂(P x) := by
      have hMα_fn : Mα t = (fun ω ↦ Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω)) -
          fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω) := rfl
      rw [hMα_fn]
      have h1 : ∫ ω, ((fun ω ↦ Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω)) -
          fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) ω ∂(P x) =
          (∫ ω, (Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω)) ∂(P x)) -
            ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω)) ∂(P x) :=
        integral_sub (hfXt_int.sub hf0_int) hdr_int
      have hsub2 : ∫ ω, (Real.exp (-α * (t : ℝ)) * f (X t ω) - f (X 0 ω)) ∂(P x) =
          (∫ ω, Real.exp (-α * (t : ℝ)) * f (X t ω) ∂(P x)) - f x := by
        have hs1 := integral_sub hfXt_int hf0_int
        simpa [hf0_val] using hs1
      rw [h1, hsub2]
    have hdr_swap : (∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * s) * Aαf (X s.toNNReal ω))
        ∂(P x)) = -∫ s in Iic t, Real.exp (-α * (s : ℝ)) *
          (∫ ω, -Aαf (X s ω) ∂(P x)) ∂TauCeti.nnvolume := by
      have hgm : Measurable (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) *
          ∫ ω, -Aαf (X s ω) ∂(P x)) :=
        (Real.continuous_exp.comp ((continuous_const (y := -α)).mul
          NNReal.continuous_coe)).measurable.mul
          (hneg_m.comp hM.measurable_uncurry).stronglyMeasurable.integral_prod_right'.measurable
      rw [nnvolume_Iic_integral_eq_intervalIntegral hgm t,
        intervalIntegral.integral_of_le t.coe_nonneg]
      simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
      rw [← integral_prod_symm _ hdr_prod, integral_prod _ hdr_prod, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      dsimp only
      rw [Real.coe_toNNReal r hr.1.le, integral_const_mul, integral_neg, mul_neg, neg_neg]
    rw [hzero, hdr_swap, sub_neg_eq_add] at hlin
    linarith
  have hlim_int : Tendsto (fun n : ℕ ↦
      ∫ s in Iic (n : ℝ≥0), Real.exp (-α * (s : ℝ)) * (∫ ω, -Aαf (X s ω) ∂(P x)) ∂TauCeti.nnvolume)
      atTop (𝓝 (resolvent P X α (fun y ↦ -Aαf y) x)) := by
    simp_rw [← integral_indicator measurableSet_Iic, resolvent_def]
    refine tendsto_integral_of_dominated_convergence
      (fun s : ℝ≥0 ↦ |Real.exp (-α * (s : ℝ)) * ∫ ω, -Aαf (X s ω) ∂(P x)|)
      (fun n ↦ htime_int.aestronglyMeasurable.indicator measurableSet_Iic) htime_int.norm
      (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
    · by_cases hs : s ≤ (n : ℝ≥0)
      · rw [indicator_of_mem hs, Real.norm_eq_abs]
      · rw [indicator_of_notMem hs, norm_zero]; exact abs_nonneg _
    · obtain ⟨N, hN⟩ := exists_nat_ge s
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hsn : s ∈ Iic (n : ℝ≥0) := hN.trans (Nat.cast_le.mpr hn)
      exact (indicator_of_mem hsn (f := fun u : ℝ≥0 ↦
        Real.exp (-α * (u : ℝ)) * ∫ ω, -Aαf (X u ω) ∂(P x))).symm
  have hlim_sum : Tendsto (fun n : ℕ ↦ (∫ ω, Real.exp (-α * ((n : ℝ≥0) : ℝ)) * f (X n ω) ∂(P x)) +
      ∫ s in Iic (n : ℝ≥0), Real.exp (-α * (s : ℝ)) * (∫ ω, -Aαf (X s ω) ∂(P x)) ∂TauCeti.nnvolume)
      atTop (𝓝 (resolvent P X α (fun y ↦ -Aαf y) x)) := by
    have h1 := ((htend x).comp tendsto_natCast_atTop_atTop).add hlim_int
    simpa only [zero_add, Function.comp_apply] using h1
  have hconst_n : Tendsto (fun n : ℕ ↦ (∫ ω, Real.exp (-α * ((n : ℝ≥0) : ℝ)) * f (X n ω) ∂(P x)) +
      ∫ s in Iic (n : ℝ≥0), Real.exp (-α * (s : ℝ)) * (∫ ω, -Aαf (X s ω) ∂(P x)) ∂TauCeti.nnvolume)
      atTop (𝓝 (f x)) :=
    tendsto_const_nhds.congr fun n ↦ hstep (n : ℝ≥0)
  exact tendsto_nhds_unique hconst_n hlim_sum

end IsStandardMarkovProcess

end ExtendedGeneratorDomains

end Papers.arxiv_2411_08796
