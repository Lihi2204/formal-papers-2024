module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.CodingTheoremBase
public import Papers.arxiv_2408_15015.PoissonFuncRep

import PaperLib.InformationTheory.ChannelCoding.Basic
import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Rate-Distortion-Perception Coding Theorem with Common Randomness

Formalizes the finite-alphabet common-randomness operational characterization of the
rate-distortion-perception function (`\label{def:rdpf}`, Theorem 1 in Section II-A,
`main.tex` lines 141–197), proving $R_{\mathrm{cr}}(D, P) =
R(D, P)$ for all $D \ge 0$, $P \ge 0$ and arbitrary divergence functionals `div`.

## Main declarations
* `IsRDPFCodeRate`, `IsRDPFAchievable`, `IsRDPFAchievableWithoutIndep`: $(D, P)$-achievability
  predicates with and without the independence condition $X^n \perp\!\!\!\perp U$.
* `rdpfOperational`, `rdpfOperationalReal`: operational infimum rate $R_{\mathrm{cr}}(D, P)$ in
  `ℝ≥0∞` and `ℝ`.
* `rdpf_le_rdpfOperational`, `isRDPFAchievable_of_mem_rdpfFeasibleSet`,
  `rdpfOperational_eq_rdpf`, `rdpfOperationalReal_eq_rdpfReal`.
* `not_achievable_without_indep`: counterexample showing rate `0` would be achievable on
  `Bool` at $(D, P) = (0, 0)$ if independence $X^n \perp\!\!\!\perp U$ were omitted.

## Source correspondence (`main.tex`)
* Definition (Achievability) (`lines 155–169`): `IsRDPFAchievable`, `rdpfOperational`,
  `rdpfOperationalReal`.
* Theorem (`lines 193–197`): `rdpf_le_rdpfOperational`, `isRDPFAchievable_of_mem_rdpfFeasibleSet`,
  `rdpfOperational_eq_rdpf`, `rdpfOperationalReal_eq_rdpfReal`.

## Formalization notes
* In Definition (Achievability) (`main.tex` lines 155–169), the statement omits independence
  between the i.i.d. source $X^n$ and the common randomness $U$. Without $X^n \perp\!\!\!\perp U$,
  $U$ can encode $X^n$ directly so rate `0` satisfies all remaining constraints at $(0, 0)$ even
  when $R(0, 0) = \log 2 > 0$ (`not_achievable_without_indep`). -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

universe u

/-! ### 1. Common-Randomness Coding Achievability Definitions -/

section Definitions

/-- Core coding-system specification for a sequence of stochastic encoder/decoder pairs
`(f_E n, g_D n)` on `(Ω, Prob)` with source `X_n` and common randomness `U`, omitting only
the independence condition `X_n n ⟂ᵢ[Prob] U`. -/
def IsRDPFCodeRate {X : Type*} [MeasurableSpace X]
    (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P R : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (Prob : Measure Ω) [IsProbabilityMeasure Prob] (U : Ω → ℝ)
    (X_n : ∀ n : ℕ, Ω → (Fin n → X)) (f_E : ∀ n : ℕ, (Fin n → X) × ℝ → ℕ)
    (g_D : ∀ n : ℕ, ℕ × ℝ → (Fin n → X)) : Prop :=
  Measurable U ∧
    (∀ n, Measurable (X_n n)) ∧
    (∀ n, Prob.map (X_n n) = (PMF.pi (fun _ : Fin n ↦ p_X)).toMeasure) ∧
    (∀ n, Measurable (f_E n)) ∧
    (∀ n, Measurable (g_D n)) ∧
    (∀ n (i : Fin n),
      let Y_n : Ω → (Fin n → X) := fun ω ↦ g_D n (f_E n (X_n n ω, U ω), U ω)
      (∫ ω, d (X_n n ω i) (Y_n ω i) ∂Prob) ≤ D ∧
      ∃ q_i : PMF X, q_i.toMeasure = Prob.map (fun ω ↦ Y_n ω i) ∧
        div p_X q_i ≤ ENNReal.ofReal P) ∧
    (∀ n, condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob ≠ ⊤) ∧
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦
        (condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob).toReal / (n : ℝ))
        atTop (𝓝 L) ∧ L ≤ R

/-- Common-randomness `(D, P)`-achievability of rate `R` (`\label{def:rdpf}`,
`main.tex` lines 155–169, including the required source/common-randomness independence
`∀ n, X_n n ⟂ᵢ[Prob] U`). -/
def IsRDPFAchievable {X : Type u} [MeasurableSpace X]
    (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P R : ℝ) : Prop :=
  0 ≤ D ∧ 0 ≤ P ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Prob : Measure Ω) (_ : IsProbabilityMeasure Prob)
      (U : Ω → ℝ) (X_n : ∀ n : ℕ, Ω → (Fin n → X))
      (f_E : ∀ n : ℕ, (Fin n → X) × ℝ → ℕ)
      (g_D : ∀ n : ℕ, ℕ × ℝ → (Fin n → X)),
      (∀ n, X_n n ⟂ᵢ[Prob] U) ∧ IsRDPFCodeRate p_X d div D P R Prob U X_n f_E g_D

/-- Literal `(D, P)`-achievability predicate without `X_n n ⟂ᵢ[Prob] U`, used to formalize the
independence counterexample on `main.tex` lines 155–169 (`not_achievable_without_indep`). -/
def IsRDPFAchievableWithoutIndep {X : Type u} [MeasurableSpace X]
    (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞)
    (D P R : ℝ) : Prop :=
  0 ≤ D ∧ 0 ≤ P ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Prob : Measure Ω) (_ : IsProbabilityMeasure Prob)
      (U : Ω → ℝ) (X_n : ∀ n : ℕ, Ω → (Fin n → X))
      (f_E : ∀ n : ℕ, (Fin n → X) × ℝ → ℕ)
      (g_D : ∀ n : ℕ, ℕ × ℝ → (Fin n → X)),
      IsRDPFCodeRate p_X d div D P R Prob U X_n f_E g_D

/-- Operational common-randomness rate-distortion-perception function $R_{\mathrm{cr}}(D, P)$ in
`ℝ≥0∞`. -/
def rdpfOperational {X : Type u} [MeasurableSpace X]
    (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) : ℝ≥0∞ :=
  ⨅ R ∈ {R : ℝ | IsRDPFAchievable p_X d div D P R}, ENNReal.ofReal R

/-- Definitional unfolding of `rdpfOperational`. -/
theorem rdpfOperational_def {X : Type u} [MeasurableSpace X]
    (p_X : PMF X) (d : X → X → ℝ)
    (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    rdpfOperational p_X d div D P =
      ⨅ R ∈ {R : ℝ | IsRDPFAchievable p_X d div D P R}, ENNReal.ofReal R := by rfl

/-- Real-valued operational rate-distortion-perception function $R_{\mathrm{cr}}(D, P)$. -/
def rdpfOperationalReal {X : Type u} [MeasurableSpace X]
    (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) : ℝ :=
  (rdpfOperational p_X d div D P).toReal

/-- Definitional unfolding of `rdpfOperationalReal`. -/
theorem rdpfOperationalReal_def {X : Type u} [MeasurableSpace X]
    (p_X : PMF X) (d : X → X → ℝ)
    (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    rdpfOperationalReal p_X d div D P = (rdpfOperational p_X d div D P).toReal := by rfl

end Definitions

/-! ### 2. Converse: `rdpf ≤ rdpfOperational` -/

section Converse

/-- Regular conditional single-letter channel extracted from a joint probability measure `μ` on
`X × X` with first marginal `p_X.toMeasure`. -/
private def singleLetterChannelOfJoint {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p_X : PMF X) (μ : Measure (X × X))
    (hfst : μ.fst = p_X.toMeasure) (x : X) : PMF X :=
  if hx : p_X x = 0 then PMF.pure x
  else
    PMF.ofFintype (fun y ↦ μ {(x, y)} / p_X x) (by
      classical
      have hsum_y : ∑ y : X, μ {(x, y)} = p_X x := by
        have hdisj : Pairwise (Function.onFun Disjoint fun y : X ↦ ({(x, y)} : Set (X × X))) :=
          fun y₁ y₂ hne ↦ Set.disjoint_singleton.mpr (by simp [hne])
        have huni : (⋃ y : X, ({(x, y)} : Set (X × X))) = Prod.fst ⁻¹' {x} := by
          ext ⟨a, b⟩; simp [eq_comm]
        have hts : ∑' y : X, μ {(x, y)} = ∑ y : X, μ {(x, y)} :=
          tsum_fintype (L := .unconditional _) _
        rw [← hts, ← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, huni,
          ← Measure.map_apply measurable_fst (measurableSet_singleton x), ← Measure.fst, hfst,
          p_X.toMeasure_apply_singleton x (measurableSet_singleton x)]
      calc ∑ y : X, μ {(x, y)} / p_X x
          = ∑ y : X, μ {(x, y)} * (p_X x)⁻¹ := by simp_rw [div_eq_mul_inv]
        _ = (∑ y : X, μ {(x, y)}) * (p_X x)⁻¹ := (Finset.sum_mul Finset.univ _ _).symm
        _ = 1 := by
          rw [hsum_y, ← div_eq_mul_inv, ENNReal.div_self hx (p_X.apply_ne_top x)])

private lemma channelJointPMF_singleLetterChannelOfJoint {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p_X : PMF X) (μ : Measure (X × X))
    (hfst : μ.fst = p_X.toMeasure) :
    (channelJointPMF p_X (singleLetterChannelOfJoint p_X μ hfst)).toMeasure = μ := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)), channelJointPMF_apply,
    singleLetterChannelOfJoint]
  by_cases hx : p_X x = 0
  · have hμ0 : μ {(x, y)} = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ {(x, y)} ≤ μ (Prod.fst ⁻¹' {x}) := measure_mono (fun z hz ↦ by simp_all)
        _ = μ.fst {x} := (Measure.map_apply measurable_fst (measurableSet_singleton x)).symm
        _ = p_X x := by rw [hfst, p_X.toMeasure_apply_singleton x (measurableSet_singleton x)]
        _ = 0 := hx
    simp [hx, hμ0]
  · rw [dite_eq_right hx, PMF.ofFintype_apply, mul_comm,
      ENNReal.div_mul_cancel hx (p_X.apply_ne_top x)]

private lemma expectedDistortion_singleLetterChannelOfJoint {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p_X : PMF X) (d : X → X → ℝ)
    (μ : Measure (X × X)) [IsProbabilityMeasure μ] (hfst : μ.fst = p_X.toMeasure) :
    expectedDistortion p_X (singleLetterChannelOfJoint p_X μ hfst) d =
      ∫ z : X × X, d z.1 z.2 ∂μ := by
  have hj := channelJointPMF_singleLetterChannelOfJoint p_X μ hfst
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, expectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hsing : μ.real {(x, y)} = (p_X x).toReal *
      (singleLetterChannelOfJoint p_X μ hfst x y).toReal := by
    calc μ.real {(x, y)}
        = (channelJointPMF p_X (singleLetterChannelOfJoint p_X μ hfst)).toMeasure.real
            {(x, y)} := by rw [hj]
      _ = (p_X x).toReal * (singleLetterChannelOfJoint p_X μ hfst x y).toReal := by
          rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
            channelJointPMF_apply, ENNReal.toReal_mul]
  rw [hsing, smul_eq_mul]

private lemma rdpf_le_of_codeRate {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p_X : PMF X} {d : X → X → ℝ}
    {div : PMF X → PMF X → ℝ≥0∞} {D P R : ℝ} (hP : 0 ≤ P) {Ω : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {U : Ω → ℝ}
    {X_n : ∀ n : ℕ, Ω → (Fin n → X)} {f_E : ∀ n : ℕ, (Fin n → X) × ℝ → ℕ}
    {g_D : ∀ n : ℕ, ℕ × ℝ → (Fin n → X)}
    (hIndep : ∀ n, X_n n ⟂ᵢ[Prob] U)
    (hCode : IsRDPFCodeRate p_X d div D P R Prob U X_n f_E g_D) :
    rdpf p_X d div D P ≤ ENNReal.ofReal R := by
  rcases hCode with ⟨hU, hX, hLaw, hf_E, hg_D, hConstr, hFin, ⟨L, hTend, hLR⟩⟩
  have h1_nonempty : rdpf p_X d div D P ≠ ⊤ := by
    let Y_1 : Ω → (Fin 1 → X) := fun ω ↦ g_D 1 (f_E 1 (X_n 1 ω, U ω), U ω)
    have hY_1 : Measurable Y_1 := (hg_D 1).comp (((hf_E 1).comp ((hX 1).prodMk hU)).prodMk hU)
    have hXY1 : Measurable fun ω ↦ (X_n 1 ω 0, Y_1 ω 0) :=
      ((measurable_pi_apply 0).comp (hX 1)).prodMk ((measurable_pi_apply 0).comp hY_1)
    let μ_0 := Prob.map fun ω ↦ (X_n 1 ω 0, Y_1 ω 0)
    have : IsProbabilityMeasure μ_0 :=
      (Measure.isProbabilityMeasure_map_iff hXY1.aemeasurable).mpr inferInstance
    have hfst : μ_0.fst = p_X.toMeasure := by
      rw [Measure.fst]; dsimp only [μ_0]
      rw [Measure.map_map measurable_fst hXY1]
      change Prob.map (Function.eval 0 ∘ X_n 1) = p_X.toMeasure
      rw [← Measure.map_map (measurable_pi_apply 0) (hX 1), hLaw 1, toMeasure_pmf_pi,
        (measurePreserving_eval (fun _ : Fin 1 ↦ p_X.toMeasure) 0).map_eq]
    let Q_0 := singleLetterChannelOfJoint p_X μ_0 hfst
    have hD0 : expectedDistortion p_X Q_0 d ≤ D := by
      rw [expectedDistortion_singleLetterChannelOfJoint]; dsimp only [μ_0]
      rw [integral_map hXY1.aemeasurable
        (Measurable.of_discrete (α := X × X) (β := ℝ)).aestronglyMeasurable]
      exact (hConstr 1 0).1
    obtain ⟨q_0, hq0_eq, hP0⟩ := (hConstr 1 0).2
    have hmarg0 : channelOutputPMF p_X Q_0 = q_0 := by
      rw [← PMF.toMeasure_inj, ← map_snd_channelJointPMF, ← PMF.toMeasure_map _ _ measurable_snd,
        channelJointPMF_singleLetterChannelOfJoint, ← Measure.snd, hq0_eq, Measure.snd]
      dsimp only [μ_0]
      rw [Measure.map_map measurable_snd hXY1]; rfl
    have hfeas0 : Q_0 ∈ rdpfFeasibleSet p_X d div D P :=
      mem_rdpfFeasibleSet_iff.mpr ⟨hD0, hP, hmarg0 ▸ hP0⟩
    exact (rdpf_ne_top_iff_nonempty p_X d div D P).mpr ⟨Q_0, hfeas0⟩
  have hbound : ∀ n : ℕ, 1 ≤ n →
      rdpfReal p_X d div D P ≤
        (condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob).toReal / (n : ℝ) := by
    intro n hn
    let K_n : Ω → ℕ := fun ω ↦ f_E n (X_n n ω, U ω)
    let Y_n : Ω → (Fin n → X) := fun ω ↦ g_D n (K_n ω, U ω)
    have hY_n : Measurable Y_n := (hg_D n).comp (((hf_E n).comp ((hX n).prodMk hU)).prodMk hU)
    have hcoord_le : ∀ i : Fin n,
        rdpf p_X d div D P ≤
          mutualInfoRV (fun ω ↦ X_n n ω i) (fun ω ↦ Y_n ω i) Prob := fun i ↦ by
      let μ_i := Prob.map fun ω ↦ (X_n n ω i, Y_n ω i)
      have hmeas_i : Measurable fun ω ↦ (X_n n ω i, Y_n ω i) :=
        ((measurable_pi_apply i).comp (hX n)).prodMk ((measurable_pi_apply i).comp hY_n)
      have : IsProbabilityMeasure μ_i :=
        (Measure.isProbabilityMeasure_map_iff hmeas_i.aemeasurable).mpr inferInstance
      have hfst : μ_i.fst = p_X.toMeasure := by
        rw [Measure.fst]; dsimp only [μ_i]; rw [Measure.map_map measurable_fst hmeas_i]
        change Prob.map (Function.eval i ∘ X_n n) = p_X.toMeasure
        rw [← Measure.map_map (measurable_pi_apply i) (hX n), hLaw n, toMeasure_pmf_pi,
          (measurePreserving_eval (fun _ : Fin n ↦ p_X.toMeasure) i).map_eq]
      let Q_i := singleLetterChannelOfJoint p_X μ_i hfst
      have hDi : expectedDistortion p_X Q_i d ≤ D := by
        rw [expectedDistortion_singleLetterChannelOfJoint]; dsimp only [μ_i]
        rw [integral_map hmeas_i.aemeasurable
          (Measurable.of_discrete (α := X × X) (β := ℝ)).aestronglyMeasurable]
        exact (hConstr n i).1
      obtain ⟨q_i, hqi_eq, hPi⟩ := (hConstr n i).2
      have hmargi : channelOutputPMF p_X Q_i = q_i := by
        rw [← PMF.toMeasure_inj, ← map_snd_channelJointPMF, ← PMF.toMeasure_map _ _ measurable_snd,
          channelJointPMF_singleLetterChannelOfJoint, ← Measure.snd, hqi_eq, Measure.snd]
        dsimp only [μ_i]; rw [Measure.map_map measurable_snd hmeas_i]; rfl
      have hfeasi : Q_i ∈ rdpfFeasibleSet p_X d div D P :=
        mem_rdpfFeasibleSet_iff.mpr ⟨hDi, hP, hmargi ▸ hPi⟩
      have hmi_eq : channelMutualInfoENN p_X Q_i =
          mutualInfoRV (fun ω ↦ X_n n ω i) (fun ω ↦ Y_n ω i) Prob := by
        rw [channelMutualInfoENN_def, channelJointPMF_singleLetterChannelOfJoint, mutualInfoRV_def]
      rw [← hmi_eq, rdpf_def]
      exact iInf₂_le Q_i hfeasi
    have hsum_enn : (n : ℝ≥0∞) * rdpf p_X d div D P ≤
        ∑ i : Fin n, mutualInfoRV (fun ω ↦ X_n n ω i) (fun ω ↦ Y_n ω i) Prob := by
      have hconst := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
        hcoord_le i
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hconst
    have hdpi := mutualInfoRV_le_condEntropyCountableENN Prob hU (hX n) (hf_E n) (hg_D n)
      (hIndep n)
    have hsup := sum_mutualInfoRV_le_of_pi (hX n) hY_n (hLaw n)
    have hchain := (hsum_enn.trans hsup).trans hdpi
    have htr := ENNReal.toReal_mono (hFin n) hchain
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← rdpfReal_def] at htr
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa [mul_comm] using htr)
  have hle_L : rdpfReal p_X d div D P ≤ L :=
    ge_of_tendsto hTend (eventually_atTop.mpr ⟨1, hbound⟩)
  have hle_R : rdpfReal p_X d div D P ≤ R := hle_L.trans hLR
  rw [← ENNReal.ofReal_toReal h1_nonempty, ← rdpfReal_def]
  exact ENNReal.ofReal_le_ofReal hle_R

/-- **Converse of the common-randomness coding theorem** (`main.tex` lines 193–197):
$R(D, P) \le R_{\mathrm{cr}}(D, P)$. -/
theorem rdpf_le_rdpfOperational {X : Type u} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p_X : PMF X) (d : X → X → ℝ)
    (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    rdpf p_X d div D P ≤ rdpfOperational p_X d div D P := by
  rw [rdpfOperational_def]
  refine le_iInf₂ fun R hR ↦ ?_
  rcases hR with ⟨_, hP, Ω, _, Prob, _, U, X_n, f_E, g_D, hIndep, hCode⟩
  exact rdpf_le_of_codeRate hP hIndep hCode

end Converse

/-! ### 3. Achievability via Poisson Functional Representation: `R_cr(D, P) ≤ R(D, P)` -/

section Achievability

private lemma klDiv_pmf_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p q : ∀ i, PMF (α i)) :
    klDiv (PMF.pi p).toMeasure (PMF.pi q).toMeasure =
      ∑ i : ι, klDiv (p i).toMeasure (q i).toMeasure := by
  let _ (i : ι) := Fintype.ofFinite (α i)
  rw [toMeasure_pmf_pi, toMeasure_pmf_pi, klDiv_pi_eq_multiInfo_add_sum]
  have heval (i : ι) : (Measure.pi fun j ↦ (p j).toMeasure).map (Function.eval i) =
      (p i).toMeasure := (measurePreserving_eval (fun j ↦ (p j).toMeasure) i).map_eq
  have hmulti : multiInfo (Measure.pi fun i ↦ (p i).toMeasure) = 0 := by
    rw [multiInfo_def]; simp_rw [heval]; exact klDiv_self _
  rw [hmulti, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [heval i]

private lemma sum_pmf_pi_klDiv_eq_mul_channelMutualInfoENN {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p_X : PMF X) (Q : DiscreteChannel X X)
    (n : ℕ) :
    ∑ x : Fin n → X, PMF.pi (fun _ : Fin n ↦ p_X) x *
        (if ∀ i, p_X (x i) ≠ 0 then
          klDiv (PMF.pi fun i ↦ Q (x i)).toMeasure
            (PMF.pi fun _ : Fin n ↦ channelOutputPMF p_X Q).toMeasure
        else 0) =
      (n : ℝ≥0∞) * channelMutualInfoENN p_X Q := by
  classical
  have hterm (x : Fin n → X) :
      PMF.pi (fun _ : Fin n ↦ p_X) x *
          (if ∀ i, p_X (x i) ≠ 0 then
            klDiv (PMF.pi fun i ↦ Q (x i)).toMeasure
              (PMF.pi fun _ : Fin n ↦ channelOutputPMF p_X Q).toMeasure
          else 0) =
        ∑ i : Fin n, PMF.pi (fun _ : Fin n ↦ p_X) x *
          klDiv (Q (x i)).toMeasure (channelOutputPMF p_X Q).toMeasure := by
    by_cases hx : ∀ i, p_X (x i) ≠ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), klDiv_pmf_pi, Finset.mul_sum]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), mul_zero]
      have hpi0 : PMF.pi (fun _ : Fin n ↦ p_X) x = 0 := by
        rw [PMF.pi_apply]; push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
      simp [hpi0]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hsingle (i : Fin n) :
      ∑ x : Fin n → X, PMF.pi (fun _ : Fin n ↦ p_X) x *
          klDiv (Q (x i)).toMeasure (channelOutputPMF p_X Q).toMeasure =
        channelMutualInfoENN p_X Q := by
    have hfiber :
        ∑ x : Fin n → X, PMF.pi (fun _ : Fin n ↦ p_X) x *
            klDiv (Q (x i)).toMeasure (channelOutputPMF p_X Q).toMeasure =
          ∑ a : X, (∑ x ∈ Finset.univ with x i = a, PMF.pi (fun _ : Fin n ↦ p_X) x) *
            klDiv (Q a).toMeasure (channelOutputPMF p_X Q).toMeasure := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset X))
        (g := fun x : Fin n → X ↦ x i) (fun _ _ ↦ Finset.mem_univ _)
        (fun x ↦ PMF.pi (fun _ ↦ p_X) x *
          klDiv (Q (x i)).toMeasure (channelOutputPMF p_X Q).toMeasure)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    have hmarg_p (a : X) :
        ∑ x ∈ Finset.univ with x i = a, PMF.pi (fun _ : Fin n ↦ p_X) x = p_X a := by
      have hm := (measurePreserving_eval (fun _ : Fin n ↦ p_X.toMeasure) i).map_eq
      have hm_app := congrArg (fun μ : Measure X ↦ μ {a}) hm
      rw [← toMeasure_pmf_pi, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton a),
        PMF.toMeasure_apply, tsum_fintype (L := .unconditional _),
        p_X.toMeasure_apply_singleton a (measurableSet_singleton a)] at hm_app
      · change (∑ x : Fin n → X, if x i = a then PMF.pi (fun _ : Fin n ↦ p_X) x else 0) = p_X a
          at hm_app
        rwa [Finset.sum_filter]
      · exact (measurable_pi_apply i) (measurableSet_singleton a)
    rw [hfiber]; simp_rw [hmarg_p]
    have hkl_sum :
        ∑ a : X, p_X a * klDiv (Q a).toMeasure (channelOutputPMF p_X Q).toMeasure =
          channelKL p_X Q (channelOutputPMF p_X Q) := by
      classical
      have _ : DiscreteMeasurableSpace X := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
      rw [channelKL_def]
      let κ : Kernel X X := discreteChannelToKernel Q
      let η : Kernel X X := Kernel.const X (channelOutputPMF p_X Q).toMeasure
      have hcomp_L : (channelJointPMF p_X Q).toMeasure = p_X.toMeasure ⊗ₘ κ := by
        refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, b)),
          channelJointPMF_apply, Measure.compProd_apply (measurableSet_singleton _),
          lintegral_fintype, Finset.sum_eq_single a]
        · rw [p_X.toMeasure_apply_singleton a (measurableSet_singleton a),
            show Prod.mk a ⁻¹' {(a, b)} = ({b} : Set X) by ext y; simp,
            discreteChannelToKernel_apply_singleton, mul_comm]
        · intro x _ hxa
          have hpre : Prod.mk x ⁻¹' {(a, b)} = ∅ := by ext y; simp [hxa]
          simp [hpre]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hcomp_R :
          p_X.toMeasure.prod (channelOutputPMF p_X Q).toMeasure = p_X.toMeasure ⊗ₘ η := by
        refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
        have hprod : (p_X.toMeasure.prod (channelOutputPMF p_X Q).toMeasure) {(a, b)} =
            p_X.toMeasure {a} * (channelOutputPMF p_X Q).toMeasure {b} := by
          rw [← Set.singleton_prod_singleton, Measure.prod_prod]
        rw [hprod, Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype,
          Finset.sum_eq_single a]
        · rw [p_X.toMeasure_apply_singleton a (measurableSet_singleton a),
            show Prod.mk a ⁻¹' {(a, b)} = ({b} : Set X) by ext y; simp, mul_comm]
          simp [η]
        · intro x _ hxa
          have hpre : Prod.mk x ⁻¹' {(a, b)} = ∅ := by ext y; simp [hxa]
          simp [hpre]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hcomp_L, hcomp_R, TauCeti.klDiv_compProd_right, lintegral_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [p_X.toMeasure_apply_singleton a (measurableSet_singleton a), mul_comm]; rfl
    rw [hkl_sum, ← channelMutualInfoENN_eq_channelKL_outputPMF]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Achievability of single-letter feasible channels via Poisson Functional Representation**
(`main.tex` lines 193–197): if $0 \le D$ and $Q \in \mathcal{L}(D, P)$, then $I(p_X, Q)$ is
$(D, P)$-achievable using `commonRandMeasure` and `pfrEncode`/`pfrDecode`. -/
theorem isRDPFAchievable_of_mem_rdpfFeasibleSet {X : Type u} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p_X : PMF X} {d : X → X → ℝ}
    {div : PMF X → PMF X → ℝ≥0∞} {D P : ℝ} (hD : 0 ≤ D) {Q : DiscreteChannel X X}
    (hQ : Q ∈ rdpfFeasibleSet p_X d div D P) :
    IsRDPFAchievable p_X d div D P (channelMutualInfoNat p_X Q) := by
  classical
  obtain ⟨x₀, _⟩ := p_X.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have hP : 0 ≤ P := (mem_rdpfFeasibleSet_iff.mp hQ).2.1
  refine ⟨hD, hP, ?_⟩
  let Ω : Type u := (∀ n : ℕ, Fin n → X) × ℝ
  let μ_src : Measure (∀ n : ℕ, Fin n → X) :=
    Measure.infinitePi fun n : ℕ ↦ (PMF.pi fun _ : Fin n ↦ p_X).toMeasure
  have : IsProbabilityMeasure μ_src := by dsimp [μ_src]; infer_instance
  let Prob : Measure Ω := μ_src.prod commonRandMeasure
  have : IsProbabilityMeasure Prob := by dsimp [Prob]; infer_instance
  let U : Ω → ℝ := Prod.snd
  let X_n : ∀ n : ℕ, Ω → (Fin n → X) := fun n ω ↦ ω.1 n
  let q_Y : PMF X := channelOutputPMF p_X Q
  let r_n : ∀ n : ℕ, PMF (Fin n → X) := fun n ↦ PMF.pi fun _ ↦ q_Y
  let q_n : ∀ n : ℕ, (Fin n → X) → PMF (Fin n → X) := fun n x ↦
    if ∀ i, p_X (x i) ≠ 0 then PMF.pi fun i ↦ Q (x i) else r_n n
  have hsupp_qn (n : ℕ) (x : Fin n → X) : (q_n n x).support ⊆ (r_n n).support := by
    dsimp [q_n]; split_ifs with hx
    · intro y hy
      rw [PMF.mem_support_iff, PMF.pi_apply] at hy ⊢
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      have hQi : Q (x i) (y i) ≠ 0 :=
        fun h0 ↦ hy (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hle : p_X (x i) * Q (x i) (y i) ≤ q_Y (y i) := by
        dsimp [q_Y]; rw [channelOutputPMF_apply_fintype]
        exact Finset.single_le_sum (f := fun a ↦ p_X a * Q a (y i)) (fun _ _ ↦ zero_le)
          (Finset.mem_univ (x i))
      intro hq0
      exact mul_ne_zero (hx i) hQi (le_antisymm (hle.trans_eq hq0) zero_le)
    · exact Subset.rfl
  let f_E : ∀ n : ℕ, (Fin n → X) × ℝ → ℕ := fun n p ↦ pfrEncode (r_n n) (q_n n p.1) p.2
  let g_D : ∀ n : ℕ, ℕ × ℝ → (Fin n → X) := fun n p ↦ pfrDecode (r_n n) p.1 p.2
  have hU : Measurable U := measurable_snd
  have hX (n : ℕ) : Measurable (X_n n) := (measurable_pi_apply n).comp measurable_fst
  have hLaw (n : ℕ) : Prob.map (X_n n) = (PMF.pi (fun _ : Fin n ↦ p_X)).toMeasure := by
    rw [show X_n n = Function.eval n ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply n) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval_infinitePi _ n).map_eq
  have hIndep (n : ℕ) : X_n n ⟂ᵢ[Prob] U :=
    indepFun_prod (measurable_pi_apply n) measurable_id
  have hf_E (n : ℕ) : Measurable (f_E n) :=
    measurable_from_prod_countable_right fun x ↦ measurable_pfrEncode (r_n n) (q_n n x)
  have hg_D (n : ℕ) : Measurable (g_D n) := measurable_pfrDecode (r_n n)
  have hjoint (n : ℕ) (i : Fin n) :
      let Y_n : Ω → (Fin n → X) := fun ω ↦ g_D n (f_E n (X_n n ω, U ω), U ω)
      Prob.map (fun ω ↦ (X_n n ω i, Y_n ω i)) = (channelJointPMF p_X Q).toMeasure := by
    intro Y_n
    have hY_n : Measurable Y_n := (hg_D n).comp (((hf_E n).comp ((hX n).prodMk hU)).prodMk hU)
    have hXY : Measurable fun ω ↦ (X_n n ω i, Y_n ω i) :=
      ((measurable_pi_apply i).comp (hX n)).prodMk ((measurable_pi_apply i).comp hY_n)
    refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
    rw [Measure.map_apply hXY (measurableSet_singleton (a, b)),
      (channelJointPMF p_X Q).toMeasure_apply_singleton (a, b) (measurableSet_singleton (a, b)),
      channelJointPMF_apply]
    have hpre : (fun ω : Ω ↦ (X_n n ω i, Y_n ω i)) ⁻¹' {(a, b)} =
        ⋃ x ∈ (Finset.univ.filter fun x : Fin n → X ↦ x i = a),
          {ω : Ω | X_n n ω = x ∧ Y_n ω i = b} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ha, hb⟩ ↦ ⟨X_n n ω, ha, rfl, hb⟩, fun ⟨x, hx, hω, hb⟩ ↦ ⟨hω ▸ hx, hb⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun x : Fin n → X ↦
        {ω : Ω | X_n n ω = x ∧ Y_n ω i = b}) := fun x₁ x₂ hne ↦
      Set.disjoint_left.mpr fun ω ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
    have hmeas_x (x : Fin n → X) : MeasurableSet {ω : Ω | X_n n ω = x ∧ Y_n ω i = b} :=
      (measurableSet_eq_fun (hX n) measurable_const).inter
        (measurableSet_eq_fun ((measurable_pi_apply i).comp hY_n) measurable_const)
    have hrect (x : Fin n → X) :
        Prob {ω : Ω | X_n n ω = x ∧ Y_n ω i = b} =
          PMF.pi (fun _ : Fin n ↦ p_X) x *
            (if ∀ j, p_X (x j) ≠ 0 then Q (x i) b else q_Y b) := by
      let S₁ : Set (∀ m : ℕ, Fin m → X) := {ω₁ | ω₁ n = x}
      let S₂ : Set ℝ := {u | pfrDecode (r_n n) (pfrEncode (r_n n) (q_n n x) u) u i = b}
      have hS₁ : MeasurableSet S₁ := measurableSet_eq_fun (measurable_pi_apply n) measurable_const
      have hS₂ : MeasurableSet S₂ := measurableSet_eq_fun ((measurable_pi_apply i).comp
        ((measurable_pfrDecode (r_n n)).comp
          ((measurable_pfrEncode (r_n n) (q_n n x)).prodMk measurable_id))) measurable_const
      have hset_eq : {ω : Ω | X_n n ω = x ∧ Y_n ω i = b} = S₁ ×ˢ S₂ := by
        ext ⟨ω₁, u⟩; simp only [Set.mem_ofPred_eq, S₁, S₂, X_n, Y_n, g_D, f_E, U]
        exact ⟨fun ⟨hx, hb⟩ ↦ ⟨hx, by
          change pfrDecode (r_n n) (pfrEncode (r_n n) (q_n n x) u) u i = b
          rw [← hx]; exact hb⟩,
          fun ⟨hx, hb⟩ ↦ ⟨hx, by rw [show ω₁ n = x from hx]; exact hb⟩⟩
      rw [hset_eq]; dsimp only [Prob]; rw [Measure.prod_prod]
      have h1 : μ_src S₁ = PMF.pi (fun _ : Fin n ↦ p_X) x := by
        change μ_src (Function.eval n ⁻¹' {x}) = _
        rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton x),
          (measurePreserving_eval_infinitePi _ n).map_eq,
          (PMF.pi (fun _ : Fin n ↦ p_X)).toMeasure_apply_singleton x (measurableSet_singleton x)]
      have h2 : commonRandMeasure S₂ = if ∀ j, p_X (x j) ≠ 0 then Q (x i) b else q_Y b := by
        have hm := map_pfrDecode_pfrEncode (hsupp_qn n x)
        have hS2_eq : S₂ = (Function.eval i ∘
            (fun u ↦ pfrDecode (r_n n) (pfrEncode (r_n n) (q_n n x) u) u)) ⁻¹' {b} := rfl
        have hdec : Measurable fun u ↦ pfrDecode (r_n n) (pfrEncode (r_n n) (q_n n x) u) u :=
          (measurable_pfrDecode (r_n n)).comp
            ((measurable_pfrEncode (r_n n) (q_n n x)).prodMk measurable_id)
        rw [hS2_eq, ← Measure.map_apply ((measurable_pi_apply i).comp hdec)
            (measurableSet_singleton b), ← Measure.map_map (measurable_pi_apply i) hdec, hm]
        dsimp [q_n]; split_ifs with hx
        · rw [toMeasure_pmf_pi,
            (measurePreserving_eval (fun j ↦ (Q (x j)).toMeasure) i).map_eq,
            PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)]
        · dsimp [r_n]; rw [toMeasure_pmf_pi,
            (measurePreserving_eval (fun _ : Fin n ↦ q_Y.toMeasure) i).map_eq,
            PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)]
      rw [h1, h2]
    rw [hpre, measure_biUnion_finset (fun x _ y _ hxy ↦ hdisj hxy) (fun x _ ↦ hmeas_x x)]
    simp_rw [hrect]
    have hprod_eq (x : Fin n → X) (hx : x i = a) :
        PMF.pi (fun _ : Fin n ↦ p_X) x *
            (if ∀ j, p_X (x j) ≠ 0 then Q (x i) b else q_Y b) =
          PMF.pi (fun _ : Fin n ↦ p_X) x * Q a b := by
      by_cases hxp : ∀ j, p_X (x j) ≠ 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxp h), hx]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxp)]; push Not at hxp; obtain ⟨j₀, hj₀⟩ := hxp
        have hpi0 : PMF.pi (fun _ : Fin n ↦ p_X) x = 0 := by
          rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
        simp [hpi0]
    rw [Finset.sum_congr rfl fun x hx ↦ hprod_eq x (Finset.mem_filter.mp hx).2, ← Finset.sum_mul]
    congr 1
    have hm := (measurePreserving_eval (fun _ : Fin n ↦ p_X.toMeasure) i).map_eq
    have hm_app := congrArg (fun μ : Measure X ↦ μ {a}) hm
    rw [← toMeasure_pmf_pi, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton a),
      PMF.toMeasure_apply, tsum_fintype (L := .unconditional _),
      p_X.toMeasure_apply_singleton a (measurableSet_singleton a)] at hm_app
    · change (∑ x : Fin n → X, if x i = a then PMF.pi (fun _ : Fin n ↦ p_X) x else 0) = p_X a
        at hm_app
      rwa [Finset.sum_filter]
    · exact (measurable_pi_apply i) (measurableSet_singleton a)
  have hConstr (n : ℕ) (i : Fin n) :
      let Y_n : Ω → (Fin n → X) := fun ω ↦ g_D n (f_E n (X_n n ω, U ω), U ω)
      (∫ ω, d (X_n n ω i) (Y_n ω i) ∂Prob) ≤ D ∧
      ∃ q_i : PMF X, q_i.toMeasure = Prob.map (fun ω ↦ Y_n ω i) ∧
        div p_X q_i ≤ ENNReal.ofReal P := by
    intro Y_n
    have hY_n : Measurable Y_n := (hg_D n).comp (((hf_E n).comp ((hX n).prodMk hU)).prodMk hU)
    have hXY : Measurable fun ω ↦ (X_n n ω i, Y_n ω i) :=
      ((measurable_pi_apply i).comp (hX n)).prodMk ((measurable_pi_apply i).comp hY_n)
    have hj :
        Prob.map (fun ω ↦ (X_n n ω i, Y_n ω i)) = (channelJointPMF p_X Q).toMeasure := hjoint n i
    refine ⟨?_, q_Y, ?_, (mem_rdpfFeasibleSet_iff.mp hQ).2.2⟩
    · have hint_eq : (∫ ω, d (X_n n ω i) (Y_n ω i) ∂Prob) =
          ∫ z : X × X, d z.1 z.2 ∂(Prob.map fun ω ↦ (X_n n ω i, Y_n ω i)) :=
        (integral_map (f := fun z : X × X ↦ d z.1 z.2) hXY.aemeasurable
          (Measurable.of_discrete (α := X × X) (β := ℝ)).aestronglyMeasurable).symm
      rw [hint_eq, hj, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      have hdist : ∑ x : X, ∑ y : X, (channelJointPMF p_X Q).toMeasure.real {(x, y)} • d x y =
          expectedDistortion p_X Q d := by
        rw [expectedDistortion_def]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Measure.real, (channelJointPMF p_X Q).toMeasure_apply_singleton (x, y)
          (measurableSet_singleton (x, y)), channelJointPMF_apply, ENNReal.toReal_mul, smul_eq_mul]
      rw [hdist]; exact (mem_rdpfFeasibleSet_iff.mp hQ).1
    · dsimp [q_Y]
      rw [← map_snd_channelJointPMF p_X Q, ← PMF.toMeasure_map _ _ measurable_snd, ← hj,
        Measure.map_map measurable_snd hXY]; rfl
  have hLog_bd (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (Real.log (f_E n (X_n n ω, U ω) : ℝ)) ∂Prob ≤
        (n : ℝ≥0∞) * channelMutualInfoENN p_X Q + 2 := by
    let g : (∀ m : ℕ, Fin m → X) × ℝ → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (Real.log (pfrEncode (r_n n) (q_n n (p.1 n)) p.2 : ℝ))
    have hg_meas : Measurable g := by
      change Measurable fun p : (∀ m : ℕ, Fin m → X) × ℝ ↦
        ENNReal.ofReal (Real.log (f_E n (p.1 n, p.2) : ℝ))
      exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
        ((measurable_of_countable _).comp
          ((hf_E n).comp ((measurable_pi_apply n).prodMap measurable_id))))
    change ∫⁻ ω, g ω ∂(μ_src.prod commonRandMeasure) ≤ _
    rw [lintegral_prod g hg_meas.aemeasurable]
    have hinner (ω₁ : ∀ m : ℕ, Fin m → X) :
        ∫⁻ u, g (ω₁, u) ∂commonRandMeasure ≤
          klDiv (q_n n (ω₁ n)).toMeasure (r_n n).toMeasure + 2 :=
      lintegral_log_pfrEncode_le (hsupp_qn n (ω₁ n))
    have hstep : ∫⁻ ω₁, ∫⁻ u, g (ω₁, u) ∂commonRandMeasure ∂μ_src ≤
        ∫⁻ ω₁, (klDiv (q_n n (ω₁ n)).toMeasure (r_n n).toMeasure + 2) ∂μ_src :=
      lintegral_mono hinner
    refine hstep.trans_eq ?_
    have hpull : ∫⁻ ω₁, (klDiv (q_n n (ω₁ n)).toMeasure (r_n n).toMeasure + 2) ∂μ_src =
        ∫⁻ x : Fin n → X, (klDiv (q_n n x).toMeasure (r_n n).toMeasure + 2)
          ∂(PMF.pi (fun _ : Fin n ↦ p_X)).toMeasure := by
      rw [← (measurePreserving_eval_infinitePi
          (fun m : ℕ ↦ (PMF.pi fun _ : Fin m ↦ p_X).toMeasure) n).map_eq,
        lintegral_map]
      · exact Measurable.of_discrete
      · exact measurable_pi_apply n
    rw [hpull, lintegral_fintype]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), add_mul,
      Finset.sum_add_distrib]
    have h2 : ∑ x : Fin n → X, 2 * PMF.pi (fun _ : Fin n ↦ p_X) x = 2 := by
      rw [← Finset.mul_sum, ← tsum_fintype (L := .unconditional _),
        (PMF.pi fun _ : Fin n ↦ p_X).tsum_coe, mul_one]
    have hkl_sum :
        ∑ x : Fin n → X, klDiv (q_n n x).toMeasure (r_n n).toMeasure *
            PMF.pi (fun _ : Fin n ↦ p_X) x =
          (n : ℝ≥0∞) * channelMutualInfoENN p_X Q := by
      rw [← sum_pmf_pi_klDiv_eq_mul_channelMutualInfoENN p_X Q n]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_comm]; congr 1
      dsimp [q_n]; split_ifs with hx
      · rfl
      · exact klDiv_self _
    rw [hkl_sum, h2]
  have hH_bound (n : ℕ) :
      condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob ≠ ⊤ ∧
      condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob ≤
        ENNReal.ofReal ((n : ℝ) * channelMutualInfoNat p_X Q + 2 +
          2 * Real.log (((n : ℝ) * channelMutualInfoNat p_X Q + 2) / Real.log 2 + 2)) := by
    let K_n : Ω → ℕ := fun ω ↦ f_E n (X_n n ω, U ω)
    have hK : Measurable K_n := (hf_E n).comp ((hX n).prodMk hU)
    have hK_pos : ∀ (x : Fin n → X) (u : ℝ), 1 ≤ f_E n (x, u) := fun x u ↦
      pfrEncode_pos (r_n n) (q_n n x) u
    have hfib := ae_finite_fiber_of_factor (X_n n) U Prob (f_E n) (hf_E n) hK_pos (hX n) hU
    have hm_log : Measurable fun ω ↦ Real.log (K_n ω : ℝ) :=
      Real.measurable_log.comp ((measurable_of_countable _).comp hK)
    have hnn_log : 0 ≤ᵐ[Prob] fun ω ↦ Real.log (K_n ω : ℝ) :=
      Filter.Eventually.of_forall fun ω ↦
        Real.log_nonneg (by exact_mod_cast hK_pos (X_n n ω) (U ω))
    have hfin_rhs : (n : ℝ≥0∞) * channelMutualInfoENN p_X Q + 2 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
        (channelMutualInfoENN_ne_top p_X Q), by norm_num⟩
    have hint_log : Integrable (fun ω ↦ Real.log (K_n ω : ℝ)) Prob :=
      (lintegral_ofReal_ne_top_iff_integrable hm_log.aestronglyMeasurable hnn_log).mp
        (ne_top_of_le_ne_top hfin_rhs (hLog_bd n))
    have hE_le : (∫ ω, Real.log (K_n ω : ℝ) ∂Prob) ≤
        (n : ℝ) * channelMutualInfoNat p_X Q + 2 := by
      have htr := ENNReal.toReal_mono hfin_rhs (hLog_bd n)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_log hnn_log,
        ENNReal.toReal_ofReal (integral_nonneg fun ω ↦
          Real.log_nonneg (by exact_mod_cast hK_pos (X_n n ω) (U ω))),
        ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
          (channelMutualInfoENN_ne_top p_X Q)) (by norm_num),
        ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_channelMutualInfoENN] at htr
      simpa using htr
    have hE_nn : 0 ≤ ∫ ω, Real.log (K_n ω : ℝ) ∂Prob :=
      integral_nonneg fun ω ↦ Real.log_nonneg (by exact_mod_cast hK_pos (X_n n ω) (U ω))
    have hcb := condEntropyCountableENN_le_of_finite_fibers K_n U Prob hK hU hint_log hfib
    dsimp only at hcb
    have hmono :
        (∫ ω, Real.log (K_n ω : ℝ) ∂Prob) +
            2 * Real.log ((∫ ω, Real.log (K_n ω : ℝ) ∂Prob) / Real.log 2 + 2) ≤
          (n : ℝ) * channelMutualInfoNat p_X Q + 2 +
            2 * Real.log (((n : ℝ) * channelMutualInfoNat p_X Q + 2) / Real.log 2 + 2) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have harg_pos : 0 < (∫ ω, Real.log (K_n ω : ℝ) ∂Prob) / Real.log 2 + 2 := by positivity
      have hdiv_le : (∫ ω, Real.log (K_n ω : ℝ) ∂Prob) / Real.log 2 + 2 ≤
          ((n : ℝ) * channelMutualInfoNat p_X Q + 2) / Real.log 2 + 2 :=
        add_le_add (div_le_div_of_nonneg_right hE_le hlog2_pos.le) le_rfl
      have hlog_le := Real.log_le_log harg_pos hdiv_le
      linarith
    have hcb' := hcb.trans (ENNReal.ofReal_le_ofReal hmono)
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcb', hcb'⟩
  have hTend :
      Tendsto (fun n : ℕ ↦
        (condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob).toReal / (n : ℝ))
        atTop (𝓝 (channelMutualInfoNat p_X Q)) := by
    have hlo : ∀ᶠ n : ℕ in atTop, channelMutualInfoNat p_X Q ≤
        (condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob).toReal / (n : ℝ) := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      let Y_n : Ω → (Fin n → X) := fun ω ↦ g_D n (f_E n (X_n n ω, U ω), U ω)
      have hY_n : Measurable Y_n := (hg_D n).comp (((hf_E n).comp ((hX n).prodMk hU)).prodMk hU)
      have hcoord_eq : ∀ i : Fin n,
          mutualInfoRV (fun ω ↦ X_n n ω i) (fun ω ↦ Y_n ω i) Prob =
            channelMutualInfoENN p_X Q := fun i ↦ by
        rw [mutualInfoRV_def, hjoint n i, channelMutualInfoENN_def]
      have hsum : (n : ℝ≥0∞) * channelMutualInfoENN p_X Q =
          ∑ i : Fin n, mutualInfoRV (fun ω ↦ X_n n ω i) (fun ω ↦ Y_n ω i) Prob := by
        simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hchain := (hsum.le.trans (sum_mutualInfoRV_le_of_pi (hX n) hY_n (hLaw n))).trans
        (mutualInfoRV_le_condEntropyCountableENN Prob hU (hX n) (hf_E n) (hg_D n) (hIndep n))
      have htr := ENNReal.toReal_mono (hH_bound n).1 hchain
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_channelMutualInfoENN] at htr
      exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa [mul_comm] using htr)
    let C : ℝ := channelMutualInfoNat p_X Q
    let hiFn : ℕ → ℝ := fun n ↦
      C + (2 + 2 * Real.log ((n * C + 2) / Real.log 2 + 2)) / (n : ℝ)
    have hhi : ∀ᶠ n : ℕ in atTop,
        (condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob).toReal / (n : ℝ) ≤
          hiFn n := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hH_bound n).2
      have hC_nn : 0 ≤ C := channelMutualInfoNat_nonneg p_X Q
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_nn : 0 ≤ Real.log ((n * C + 2) / Real.log 2 + 2) :=
        Real.log_nonneg (by have := div_nonneg (by positivity : 0 ≤ (n : ℝ) * C + 2) hlog2.le
                            linarith)
      rw [ENNReal.toReal_ofReal (by positivity)] at htr
      have hdiv := div_le_div_of_nonneg_right htr hn_pos.le
      refine hdiv.trans_eq ?_
      dsimp [hiFn]; field_simp [hn_pos.ne']; ring
    have hlim_hi : Tendsto hiFn atTop (𝓝 C) := by
      have hsub : Tendsto (fun n : ℕ ↦ (2 + 2 * Real.log ((n * C + 2) / Real.log 2 + 2)) /
          (n : ℝ)) atTop (𝓝 0) := by
        have h_est : ∀ᶠ n : ℕ in atTop,
            ‖(2 + 2 * Real.log ((n * C + 2) / Real.log 2 + 2)) / (n : ℝ)‖ ≤
              (2 + 4 * Real.sqrt ((n * C + 2) / Real.log 2 + 2)) / (n : ℝ) := by
          refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hC_nn : 0 ≤ C := channelMutualInfoNat_nonneg p_X Q
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          set y : ℝ := (n * C + 2) / Real.log 2 + 2
          have hy1 : 1 ≤ y := by
            have := div_nonneg (by positivity : 0 ≤ (n : ℝ) * C + 2) hlog2.le; linarith
          have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
          have hlog_le : Real.log y ≤ 2 * Real.sqrt y := by
            have hsq := Real.mul_self_sqrt hy_pos.le
            have hl : Real.log y = 2 * Real.log (Real.sqrt y) := by
              rw [show (2 : ℝ) * Real.log (Real.sqrt y) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt y)
                by norm_num, ← Real.log_pow, sq, hsq]
            rw [hl]
            linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)]
          rw [Real.norm_of_nonneg (div_nonneg (by positivity [Real.log_nonneg hy1]) hn_pos.le)]
          exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
        have h_lim : Tendsto (fun n : ℕ ↦
            (2 + 4 * Real.sqrt ((n * C + 2) / Real.log 2 + 2)) / (n : ℝ))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_div_atTop_nhds_zero_nat 2
          have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
          have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv, mul_inv] using hinv.mul hinv
          have hrad : Tendsto (fun n : ℕ ↦
              (C / Real.log 2) * (n : ℝ)⁻¹ + (2 / Real.log 2 + 2) * (1 / ((n : ℝ) * (n : ℝ))))
              atTop (𝓝 0) := by
            simpa using (hinv.const_mul (C / Real.log 2)).add
              (hinv2.const_mul (2 / Real.log 2 + 2))
          have hsq : Tendsto (fun n : ℕ ↦
              4 * Real.sqrt ((C / Real.log 2) * (n : ℝ)⁻¹ +
                (2 / Real.log 2 + 2) * (1 / ((n : ℝ) * (n : ℝ)))))
              atTop (𝓝 0) := by
            have ht := (continuous_sqrt.tendsto 0).comp hrad
            rw [Real.sqrt_zero] at ht
            simpa using ht.const_mul 4
          have hadd := h1.add hsq
          rw [add_zero] at hadd
          refine hadd.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hC_nn : 0 ≤ C := channelMutualInfoNat_nonneg p_X Q
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hsqrt_eq : Real.sqrt ((n * C + 2) / Real.log 2 + 2) / (n : ℝ) =
              Real.sqrt ((C / Real.log 2) * (n : ℝ)⁻¹ +
                (2 / Real.log 2 + 2) * (1 / ((n : ℝ) * (n : ℝ)))) := by
            have hden : Real.sqrt ((n * C + 2) / Real.log 2 + 2) / (n : ℝ) =
                Real.sqrt (((n * C + 2) / Real.log 2 + 2) / (n : ℝ) ^ 2) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
            rw [hden]; congr 1; field_simp [hn_pos.ne', hlog2.ne']; ring
          rw [add_div, mul_div_assoc, hsqrt_eq]
        exact squeeze_zero_norm' h_est h_lim
      simpa [hiFn] using tendsto_const_nhds.add hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi
  exact ⟨Ω, inferInstance, Prob, inferInstance, U, X_n, f_E, g_D, hIndep, hU, hX, hLaw,
    hf_E, hg_D, hConstr, fun n ↦ (hH_bound n).1, channelMutualInfoNat p_X Q, hTend, le_rfl⟩

/-- **Common-randomness rate-distortion-perception coding theorem** (`main.tex` lines 193–197):
for all $D \ge 0$ and $P \ge 0$, $R_{\mathrm{cr}}(D, P) = R(D, P)$ in `ℝ≥0∞`. -/
theorem rdpfOperational_eq_rdpf {X : Type u} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p_X : PMF X) (d : X → X → ℝ)
    (div : PMF X → PMF X → ℝ≥0∞) {D P : ℝ} (hD : 0 ≤ D) :
    rdpfOperational p_X d div D P = rdpf p_X d div D P := by
  refine le_antisymm ?_ (rdpf_le_rdpfOperational p_X d div D P)
  rw [rdpf_def]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have hach := isRDPFAchievable_of_mem_rdpfFeasibleSet hD hQ
  have hle : rdpfOperational p_X d div D P ≤ ENNReal.ofReal (channelMutualInfoNat p_X Q) := by
    rw [rdpfOperational_def]; exact iInf₂_le _ hach
  rwa [← toReal_channelMutualInfoENN,
    ENNReal.ofReal_toReal (channelMutualInfoENN_ne_top p_X Q)] at hle

/-- Real-valued **common-randomness coding theorem**: for all $D \ge 0$, $R_{\mathrm{cr}}(D, P) =
R(D, P)$ in `ℝ` (`main.tex` lines 193–197). -/
theorem rdpfOperationalReal_eq_rdpfReal {X : Type u} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p_X : PMF X) (d : X → X → ℝ)
    (div : PMF X → PMF X → ℝ≥0∞) {D P : ℝ} (hD : 0 ≤ D) :
    rdpfOperationalReal p_X d div D P = rdpfReal p_X d div D P := by
  rw [rdpfOperationalReal_def, rdpfReal_def, rdpfOperational_eq_rdpf p_X d div hD]

end Achievability

/-! ### 4. Source Note: Independence `X_n ⟂ᵢ[Prob] U` Is Essential in Achievability -/

section IndependenceCounterexample

private noncomputable def bitSeqOfDependent (ω : ∀ n : ℕ, Fin n → Bool) (k : ℕ) : Bool :=
  if h : (Nat.unpair k).2 < (Nat.unpair k).1 then ω (Nat.unpair k).1 ⟨(Nat.unpair k).2, h⟩
  else false

private noncomputable def encodeDependentToReal (b : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, (if b k then (2 : ℝ) else 1) * (4 : ℝ)⁻¹ ^ (k + 1)

private noncomputable def decodeBitFromReal (k : ℕ) (u : ℝ) : Bool :=
  decide ((1 / 2 : ℝ) ≤ Int.fract ((4 : ℝ) ^ k * u))

private lemma summable_base4_digits (d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ 2) :
    Summable fun k : ℕ ↦ d k * (4 : ℝ)⁻¹ ^ (k + 1) := by
  have hgeom : Summable fun k : ℕ ↦ 2 * (4 : ℝ)⁻¹ ^ (k + 1) :=
    ((summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by positivity)
      (by norm_num)).comp_injective Nat.succ_injective).mul_left 2
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (k + 1) by positivity)]
  exact mul_le_mul_of_nonneg_right (hd k)
    (show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (k + 1) by positivity)

private lemma decodeBitFromReal_encodeDependentToReal (b : ℕ → Bool) (k : ℕ) :
    decodeBitFromReal k (encodeDependentToReal b) = b k := by
  let d (j : ℕ) : ℝ := if b j then 2 else 1
  have hd_bd (j : ℕ) : |d j| ≤ 2 := by dsimp [d]; split_ifs <;> norm_num
  have hsum : Summable fun j : ℕ ↦ d j * (4 : ℝ)⁻¹ ^ (j + 1) := summable_base4_digits d hd_bd
  have h4 : (4 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hmul : (4 : ℝ) ^ k * encodeDependentToReal b =
      (∑ j ∈ Finset.range k, (d j * (4 : ℝ) ^ (k - j - 1))) +
        (d k / 4 + ∑' m : ℕ, d (k + 1 + m) * (4 : ℝ)⁻¹ ^ (m + 2)) := by
    dsimp [encodeDependentToReal]
    rw [← tsum_mul_left]
    have hsum' := hsum.mul_left ((4 : ℝ) ^ k)
    have hsplit_nat : ∑ j ∈ Finset.range (k + 1), (4 : ℝ) ^ k * (d j * (4 : ℝ)⁻¹ ^ (j + 1)) =
        (∑ j ∈ Finset.range k, (4 : ℝ) ^ k * (d j * (4 : ℝ)⁻¹ ^ (j + 1))) +
          (4 : ℝ) ^ k * (d k * (4 : ℝ)⁻¹ ^ (k + 1)) := Finset.sum_range_succ _ k
    have hpref : ∑ j ∈ Finset.range k, (4 : ℝ) ^ k * (d j * (4 : ℝ)⁻¹ ^ (j + 1)) =
        ∑ j ∈ Finset.range k, d j * (4 : ℝ) ^ (k - j - 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hexp : k = (k - j - 1) + (j + 1) := by omega
      conv_lhs => rw [hexp, pow_add]
      rw [mul_assoc, mul_left_comm ((4 : ℝ) ^ (j + 1)), ← mul_pow,
        mul_inv_cancel₀ (by norm_num), one_pow, mul_one, mul_comm]
    have hmid : (4 : ℝ) ^ k * (d k * (4 : ℝ)⁻¹ ^ (k + 1)) = d k / 4 := by
      calc (4 : ℝ) ^ k * (d k * (4 : ℝ)⁻¹ ^ (k + 1))
          = d k * ((4 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ k) * (4 : ℝ)⁻¹ := by rw [pow_succ]; ring
        _ = d k / 4 := by rw [h4]; ring
    have htail : (∑' m : ℕ, (4 : ℝ) ^ k * (d (m + (k + 1)) * (4 : ℝ)⁻¹ ^ (m + (k + 1) + 1))) =
        ∑' m : ℕ, d (k + 1 + m) * (4 : ℝ)⁻¹ ^ (m + 2) := by
      refine tsum_congr fun m ↦ ?_
      have hexp : m + (k + 1) + 1 = k + (m + 2) := by omega
      rw [hexp, pow_add]
      calc (4 : ℝ) ^ k * (d (m + (k + 1)) * ((4 : ℝ)⁻¹ ^ k * (4 : ℝ)⁻¹ ^ (m + 2)))
          = d (m + (k + 1)) * ((4 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ k) * (4 : ℝ)⁻¹ ^ (m + 2) := by ring
        _ = d (k + 1 + m) * (4 : ℝ)⁻¹ ^ (m + 2) := by rw [h4, mul_one, add_comm m (k + 1)]
    rw [← (hsum'.sum_add_tsum_nat_add (k + 1)), hsplit_nat, hpref, hmid, htail, add_assoc]
  let n_int : ℤ := ∑ j ∈ Finset.range k, (if b j then 2 else 1) * (4 : ℤ) ^ (k - j - 1)
  have hn_cast : (n_int : ℝ) = ∑ j ∈ Finset.range k, d j * (4 : ℝ) ^ (k - j - 1) := by
    dsimp [n_int, d]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> norm_num
  have hgeom : Summable fun m : ℕ ↦ 2 * ((4 : ℝ)⁻¹ ^ 2 * (4 : ℝ)⁻¹ ^ m) :=
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _).mul_left _
  have hsum_tail : Summable fun m : ℕ ↦ d (k + 1 + m) * (4 : ℝ)⁻¹ ^ (m + 2) :=
    Summable.of_nonneg_of_le (fun m ↦ by dsimp [d]; split_ifs <;> positivity)
      (fun m ↦ by
        rw [add_comm m 2, pow_add]; dsimp [d]; split_ifs <;>
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) m])
      hgeom
  have htail_pos : 0 < ∑' m : ℕ, d (k + 1 + m) * (4 : ℝ)⁻¹ ^ (m + 2) := by
    have h0 : 0 < d (k + 1 + 0) * (4 : ℝ)⁻¹ ^ (0 + 2) := by
      dsimp [d]; split_ifs <;> norm_num
    exact lt_of_lt_of_le h0 (hsum_tail.le_tsum 0 fun m _ ↦ by
      dsimp [d]; split_ifs <;> positivity)
  have htail_le : ∑' m : ℕ, d (k + 1 + m) * (4 : ℝ)⁻¹ ^ (m + 2) ≤ 1 / 6 := by
    have hsum_geom : ∑' m : ℕ, 2 * ((4 : ℝ)⁻¹ ^ 2 * (4 : ℝ)⁻¹ ^ m) = 1 / 6 := by
      rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    refine (Summable.tsum_le_tsum (fun m ↦ ?_) hsum_tail hgeom).trans_eq hsum_geom
    rw [add_comm m 2, pow_add]; dsimp [d]; split_ifs <;>
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) m]
  have hrem_mem : d k / 4 + ∑' m : ℕ, d (k + 1 + m) * (4 : ℝ)⁻¹ ^ (m + 2) ∈ Set.Ico (0 : ℝ) 1 := by
    have hd_pos : 1 ≤ d k := by dsimp [d]; split_ifs <;> norm_num
    have hd_le : d k ≤ 2 := by dsimp [d]; split_ifs <;> norm_num
    exact ⟨by linarith, by linarith⟩
  have hfract : Int.fract ((4 : ℝ) ^ k * encodeDependentToReal b) =
      d k / 4 + ∑' m : ℕ, d (k + 1 + m) * (4 : ℝ)⁻¹ ^ (m + 2) := by
    rw [hmul, ← hn_cast, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr hrem_mem
  dsimp [decodeBitFromReal]; rw [hfract]
  by_cases hbk : b k = true
  · have hdk : d k = 2 := by dsimp [d]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbk h)]
    rw [hdk, hbk]; exact decide_eq_true (by linarith)
  · have hbf : b k = false := Bool.eq_false_iff.mpr hbk
    have hdk : d k = 1 := by dsimp [d]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbk)]
    rw [hdk, hbf]; exact decide_eq_false (by linarith)

/-- **Counterexample (`main.tex` lines 155–169)**: omitting the independence condition
$X^n \perp\!\!\!\perp U$ in Definition (Achievability) makes rate `0` vacuously `(0, 0)`-achievable
on uniform `Bool` under Hamming distortion and KL divergence, even though $R(0, 0) = \log 2 > 0$.
-/
theorem not_achievable_without_indep :
    let p₀ : PMF Bool := PMF.uniformFintype Bool
    let d₀ : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
    let div₀ : PMF Bool → PMF Bool → ℝ≥0∞ := fun p q ↦ klDiv p.toMeasure q.toMeasure
    IsRDPFAchievableWithoutIndep p₀ d₀ div₀ 0 0 0 ∧
      rdpfReal p₀ d₀ div₀ 0 0 = Real.log 2 ∧ 0 < rdpfReal p₀ d₀ div₀ 0 0 := by
  intro p₀ d₀ div₀
  let Ω : Type := ∀ n : ℕ, Fin n → Bool
  let Prob : Measure Ω := Measure.infinitePi fun n : ℕ ↦ (PMF.pi fun _ : Fin n ↦ p₀).toMeasure
  have : IsProbabilityMeasure Prob := by dsimp [Prob]; infer_instance
  let U : Ω → ℝ := fun ω ↦ encodeDependentToReal (bitSeqOfDependent ω)
  let X_n : ∀ n : ℕ, Ω → (Fin n → Bool) := fun n ω ↦ ω n
  let f_E : ∀ n : ℕ, (Fin n → Bool) × ℝ → ℕ := fun _ _ ↦ 1
  let g_D : ∀ n : ℕ, ℕ × ℝ → (Fin n → Bool) := fun n (_, u) i ↦
    decodeBitFromReal (Nat.pair n i.1) u
  have hU_meas : Measurable U := by
    have hpart (N : ℕ) : Measurable (fun ω : Ω ↦ ∑ k ∈ Finset.range N,
        (if bitSeqOfDependent ω k then (2 : ℝ) else 1) * (4 : ℝ)⁻¹ ^ (k + 1)) := by
      refine Finset.measurable_sum (Finset.range N) fun k _ ↦ ?_
      have hbit : Measurable (fun ω : Ω ↦ bitSeqOfDependent ω k) := by
        dsimp [bitSeqOfDependent]; split_ifs with h
        · have hm1 : Measurable (fun f : Fin (Nat.unpair k).1 → Bool ↦
              f ⟨(Nat.unpair k).2, h⟩) :=
            measurable_pi_apply (X := fun _ : Fin (Nat.unpair k).1 ↦ Bool) ⟨(Nat.unpair k).2, h⟩
          exact hm1.comp (measurable_pi_apply (Nat.unpair k).1)
        · exact measurable_const
      exact ((Measurable.ite (measurableSet_eq_fun hbit measurable_const)
        measurable_const measurable_const).mul_const _)
    exact measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.mpr fun ω ↦
      (summable_base4_digits _ (fun k ↦ by split_ifs <;> norm_num)).hasSum.tendsto_sum_nat)
  have hX_meas (n : ℕ) : Measurable (X_n n) := measurable_pi_apply n
  have hLaw (n : ℕ) : Prob.map (X_n n) = (PMF.pi (fun _ : Fin n ↦ p₀)).toMeasure :=
    (measurePreserving_eval_infinitePi _ n).map_eq
  have hf_meas (n : ℕ) : Measurable (f_E n) := measurable_const
  have hg_meas (n : ℕ) : Measurable (g_D n) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hset : MeasurableSet {u : ℝ | (2⁻¹ : ℝ) ≤ Int.fract ((4 : ℝ) ^ Nat.pair n i.1 * u)} :=
      measurableSet_Ici.preimage (measurable_fract.comp (measurable_const.mul measurable_id))
    have hfun : decodeBitFromReal (Nat.pair n i.1) = fun u ↦
        if (2⁻¹ : ℝ) ≤ Int.fract ((4 : ℝ) ^ Nat.pair n i.1 * u) then true else false := by
      ext u; simp only [decodeBitFromReal, one_div]; split_ifs with h
      · exact decide_eq_true h
      · exact decide_eq_false h
    have hdec : Measurable (decodeBitFromReal (Nat.pair n i.1)) := by
      rw [hfun]; exact Measurable.ite hset measurable_const measurable_const
    exact hdec.comp measurable_snd
  have hY_eq (n : ℕ) (ω : Ω) (i : Fin n) :
      g_D n (f_E n (X_n n ω, U ω), U ω) i = X_n n ω i := by
    dsimp [g_D, f_E, U]
    rw [decodeBitFromReal_encodeDependentToReal]
    dsimp [bitSeqOfDependent]
    rw [Nat.unpair_pair]
    split_ifs with h
    · rfl
    · exact absurd i.isLt h
  have hConstr (n : ℕ) (i : Fin n) :
      let Y_n : Ω → (Fin n → Bool) := fun ω ↦ g_D n (f_E n (X_n n ω, U ω), U ω)
      (∫ ω, d₀ (X_n n ω i) (Y_n ω i) ∂Prob) ≤ 0 ∧
      ∃ q_i : PMF Bool, q_i.toMeasure = Prob.map (fun ω ↦ Y_n ω i) ∧
        div₀ p₀ q_i ≤ ENNReal.ofReal 0 := by
    intro Y_n
    have hY_eq' : (fun ω ↦ Y_n ω i) = fun ω ↦ X_n n ω i := funext fun ω ↦ hY_eq n ω i
    have hY_pt (ω : Ω) : Y_n ω i = X_n n ω i := hY_eq n ω i
    refine ⟨?_, p₀, ?_, by simp [div₀]⟩
    · simp only [hY_pt, d₀, ↓reduceIte, integral_zero, le_rfl]
    · rw [hY_eq']
      change p₀.toMeasure = Prob.map (Function.eval i ∘ X_n n)
      rw [← Measure.map_map (measurable_pi_apply i) (hX_meas n), hLaw n, toMeasure_pmf_pi,
        (measurePreserving_eval (fun _ : Fin n ↦ p₀.toMeasure) i).map_eq]
  have hFin (n : ℕ) : condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob ≠ ⊤ := by
    rw [show (fun ω ↦ f_E n (X_n n ω, U ω)) = fun _ ↦ 1 from rfl,
      condEntropyCountableENN_const_left 1 Prob hU_meas]
    simp
  have hTend : Tendsto (fun n : ℕ ↦
      (condEntropyCountableENN (fun ω ↦ f_E n (X_n n ω, U ω)) U Prob).toReal / (n : ℝ))
      atTop (𝓝 0) := by
    simp only [show ∀ n ω, f_E n (X_n n ω, U ω) = 1 from fun _ _ ↦ rfl,
      condEntropyCountableENN_const_left 1 Prob hU_meas, ENNReal.toReal_zero, zero_div]
    exact tendsto_const_nhds
  have hAch : IsRDPFAchievableWithoutIndep p₀ d₀ div₀ 0 0 0 :=
    ⟨le_rfl, le_rfl, Ω, inferInstance, Prob, inferInstance, U, X_n, f_E, g_D,
      hU_meas, hX_meas, hLaw, hf_meas, hg_meas, hConstr, hFin, 0, hTend, le_rfl⟩
  have hrdpf_val : rdpfReal p₀ d₀ div₀ 0 0 = Real.log 2 := by
    have hfeas : PMF.pure ∈ rdpfFeasibleSet p₀ d₀ div₀ 0 0 :=
      pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ by simp [d₀])
        (by simp [div₀]) le_rfl le_rfl
    have huniq : ∀ Q ∈ rdpfFeasibleSet p₀ d₀ div₀ 0 0, Q = PMF.pure := fun Q hQ ↦ by
      have hdist := (mem_rdpfFeasibleSet_iff.mp hQ).1
      rw [expectedDistortion_def] at hdist
      have hterm_nn : ∀ x y : Bool, 0 ≤ (p₀ x).toReal * (Q x y).toReal * d₀ x y := fun x y ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (by dsimp [d₀]; split_ifs <;> norm_num)
      have hzero : ∀ x : Bool, Q x (!x) = 0 := fun x ↦ by
        have hle : (p₀ x).toReal * (Q x (!x)).toReal * d₀ x (!x) ≤ 0 :=
          (Finset.single_le_sum (fun y _ ↦ hterm_nn x y) (Finset.mem_univ (!x))).trans
            ((Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nn a y)
              (Finset.mem_univ x)).trans hdist)
        have hp_pos : (0 : ℝ) < (p₀ x).toReal := by
          simp [p₀, PMF.uniformFintype_apply]
        have hd1 : d₀ x (!x) = 1 := by simp [d₀]
        rw [hd1, mul_one] at hle
        have hq0 : (Q x (!x)).toReal = 0 :=
          le_antisymm (le_of_not_gt fun hq ↦ absurd (mul_pos hp_pos hq) hle.not_gt)
            ENNReal.toReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff (Q x (!x))).mp hq0 |>.resolve_right
          ((Q x).apply_ne_top _)
      funext x; ext y
      by_cases hy : y = x
      · subst hy
        have hsum := (Q y).tsum_coe
        rw [tsum_fintype, Fintype.sum_bool] at hsum
        cases y
        · have h0 : Q false true = 0 := by simpa using hzero false
          rw [h0, zero_add] at hsum; simp only [PMF.pure_apply, ↓reduceIte, hsum]
        · have h0 : Q true false = 0 := by simpa using hzero true
          rw [h0, add_zero] at hsum; simp only [PMF.pure_apply, ↓reduceIte, hsum]
      · have hny : y = !x := by cases x <;> cases y <;> simp_all
        subst hny; simp [PMF.pure_apply, hzero x, eq_comm]
    have hrdpf_eq : rdpf p₀ d₀ div₀ 0 0 = channelMutualInfoENN p₀ PMF.pure := by
      rw [rdpf_def]; refine le_antisymm (iInf₂_le _ hfeas) (le_iInf₂ fun Q hQ ↦ ?_)
      rw [huniq Q hQ]
    rw [rdpfReal_def, hrdpf_eq, toReal_channelMutualInfoENN, channelMutualInfoNat_def]
    have hp_val (x : Bool) : (p₀ x).toReal = 1 / 2 := by simp [p₀, PMF.uniformFintype_apply]
    have hm_val (y : Bool) : (channelOutputPMF p₀ PMF.pure y).toReal = 1 / 2 := by
      rw [channelOutputPMF_def, PMF.bind_pure, hp_val]
    rw [Fintype.sum_bool]
    simp only [Fintype.sum_bool, hp_val, hm_val, PMF.pure_apply, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero, mul_zero,
      zero_mul, zero_add, add_zero, one_div, div_inv_eq_mul, one_mul]
    ring
  exact ⟨hAch, hrdpf_val, hrdpf_val ▸ Real.log_pos (by norm_num)⟩

end IndependenceCounterexample
end Papers.arxiv_2408_15015
end


