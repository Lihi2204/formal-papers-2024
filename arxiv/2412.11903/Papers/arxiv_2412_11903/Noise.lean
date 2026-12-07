/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Vankov Iliev, "On the Protection
   Against Noise for Measurement-Based Quantum Computation", arXiv:2412.11903 (v2),
   https://arxiv.org/abs/2412.11903. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2412_11903.Probabilities
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

@[expose] public section

/-!
# Boltzmann–Shannon Entropy, Crosstalk Information, and Informational Independence

This module formalizes Section 3 (`\label{10}`, *"The Noise"*) of Valentin Vankov Iliev,
*"On the Protection Against Noise for Measurement-Based Quantum Computation"*
(`arXiv:2412.11903v2`).

## Main definitions and results

* `boltzmannShannonEntropy`: The Boltzmann–Shannon entropy function
  $E(\theta) = -2\theta\ln\theta - 2(\frac{1}{2}-\theta)\ln(\frac{1}{2}-\theta)$ for
  $\theta \in [0, \frac{1}{2}]$.
* `boltzmannShannonEntropy_eq_binEntropy_add_log_two`:
  $E(\theta) = H_{\mathrm{bin}}(2\theta) + \ln 2$.
* `boltzmannShannonEntropy_le_two_mul_log_two`,
  `boltzmannShannonEntropy_eq_two_mul_log_two_iff`: Maximum $E(\theta) \le 2\ln 2$ on
  $[0, \frac{1}{2}]$, attained if and only if $\theta = \frac{1}{4}$.
* `pmfShannonEntropyReal_jointOutcomePMF_bellState`: On any Bell state $\psi_{s,t}$, the Shannon
  entropy of the joint outcome distribution $S(\psi_{s,t}; \mathcal{A}_{\mu,\eta},
  \mathcal{B}_{\nu,\zeta})$ equals $E(p_{k,k})$.
* `crosstalkInfo`, `toReal_mutualInfo_jointOutcomePMF_bellState`, `degreeOfDependence`: The mutual
  information (crosstalk) $I = 2\ln 2 - E(\theta)$ and normalized degree of dependence
  $e(\theta) = (2\ln 2 - E(\theta)) / \ln 2 \in [0, 1]$.
* `IsInformationallyIndependent` and its equivalences with `obsARV ⟂ᵢ[P] obsBRV`,
  `InformationTheory.mutualInfo P = 0`, `degreeOfDependence = 0`, `p_{k,k} = 1/4`, and the two
  trigonometric conditions of Section 3 (`\label{10}`).
-/

namespace Papers.arxiv_2412_11903

open MeasureTheory ProbabilityTheory InformationTheory

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_zmod_two (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- The Boltzmann–Shannon entropy function of the joint binary measurement experiment on a Bell
state with diagonal outcome probability $\theta = p_{k,k} \in [0, \frac{1}{2}]$
(Section 3, `\label{10}`):
$$E(\theta) = -2\theta\ln\theta - 2\left(\frac{1}{2}-\theta\right)\ln\left(\frac{1}{2}-\theta\right)
= 2\,\mathrm{negMulLog}(\theta) + 2\,\mathrm{negMulLog}\left(\frac{1}{2}-\theta\right).$$ -/
noncomputable def boltzmannShannonEntropy (θ : ℝ) : ℝ :=
  -2 * θ * Real.log θ - 2 * (1 / 2 - θ) * Real.log (1 / 2 - θ)

lemma boltzmannShannonEntropy_eq_negMulLog (θ : ℝ) :
    boltzmannShannonEntropy θ =
      2 * Real.negMulLog θ + 2 * Real.negMulLog (1 / 2 - θ) := by
  simp only [boltzmannShannonEntropy, Real.negMulLog]
  ring

/-- Relation between the Boltzmann–Shannon entropy $E(\theta)$ and the binary Shannon entropy
$H_{\mathrm{bin}}(2\theta)$:
$$E(\theta) = H_{\mathrm{bin}}(2\theta) + \ln 2.$$ -/
theorem boltzmannShannonEntropy_eq_binEntropy_add_log_two (θ : ℝ) :
    boltzmannShannonEntropy θ = Real.binEntropy (2 * θ) + Real.log 2 := by
  rw [boltzmannShannonEntropy_eq_negMulLog, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h1 : θ = (1 / 2 : ℝ) * (2 * θ) := by ring
  have h2 : 1 / 2 - θ = (1 / 2 : ℝ) * (1 - 2 * θ) := by ring
  have hmul1 :
      Real.negMulLog θ =
        (2 * θ) * Real.negMulLog (1 / 2) + (1 / 2 : ℝ) * Real.negMulLog (2 * θ) := by
    conv_lhs => rw [h1]
    exact Real.negMulLog_mul (1 / 2) (2 * θ)
  have hmul2 :
      Real.negMulLog (1 / 2 - θ) =
        (1 - 2 * θ) * Real.negMulLog (1 / 2) + (1 / 2 : ℝ) * Real.negMulLog (1 - 2 * θ) := by
    conv_lhs => rw [h2]
    exact Real.negMulLog_mul (1 / 2) (1 - 2 * θ)
  have hhalf : 2 * Real.negMulLog (1 / 2) = Real.log 2 := by
    rw [Real.negMulLog, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hmul1, hmul2]
  linarith

/-- Lower bound $E(\theta) \ge \ln 2$ for $\theta \in [0, \frac{1}{2}]$. -/
theorem log_two_le_boltzmannShannonEntropy {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    Real.log 2 ≤ boltzmannShannonEntropy θ := by
  rw [boltzmannShannonEntropy_eq_binEntropy_add_log_two]
  have hb : 0 ≤ Real.binEntropy (2 * θ) :=
    Real.binEntropy_nonneg (by linarith) (by linarith)
  linarith

/-- Upper bound $E(\theta) \le 2\ln 2$. -/
theorem boltzmannShannonEntropy_le_two_mul_log_two (θ : ℝ) :
    boltzmannShannonEntropy θ ≤ 2 * Real.log 2 := by
  rw [boltzmannShannonEntropy_eq_binEntropy_add_log_two]
  have hb : Real.binEntropy (2 * θ) ≤ Real.log 2 :=
    Real.binEntropy_le_log_two (p := 2 * θ)
  linarith

/-- $E(\theta) = 2\ln 2$ if and only if $\theta = \frac{1}{4}$. -/
theorem boltzmannShannonEntropy_eq_two_mul_log_two_iff (θ : ℝ) :
    boltzmannShannonEntropy θ = 2 * Real.log 2 ↔ θ = 1 / 4 := by
  rw [boltzmannShannonEntropy_eq_binEntropy_add_log_two]
  constructor
  · intro h
    have hb : Real.binEntropy (2 * θ) = Real.log 2 := by linarith
    have hp : 2 * θ = (2 : ℝ)⁻¹ := Real.binEntropy_eq_log_two.mp hb
    linarith
  · rintro rfl
    have hb : Real.binEntropy (2 * (1 / 4 : ℝ)) = Real.log 2 :=
      Real.binEntropy_eq_log_two.mpr (by norm_num)
    linarith

/-- On any Bell state $\psi_{s,t}$, the Shannon entropy of the joint outcome distribution
$S(\psi_{s,t}; \mathcal{A}_{\mu,\eta}, \mathcal{B}_{\nu,\zeta})$ equals $E(p_{k,k})$. -/
theorem pmfShannonEntropyReal_jointOutcomePMF_bellState
    (μ η ν ζ : ℝ) (s t k : ZMod 2) :
    pmfShannonEntropyReal
        (jointOutcomePMF μ η ν ζ (bellState s t) (isNormalizedState_bellState s t)) =
      boltzmannShannonEntropy (jointOutcomeProb μ η ν ζ (bellState s t) k k) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two]
  simp only [jointOutcomePMF_apply_toReal]
  have hd :
      jointOutcomeProb μ η ν ζ (bellState s t) 1 1 =
        jointOutcomeProb μ η ν ζ (bellState s t) 0 0 :=
    (jointOutcomeProb_bellState_zero_zero_eq_one_one μ η ν ζ s t).symm
  have ho1 :
      jointOutcomeProb μ η ν ζ (bellState s t) 0 1 =
        1 / 2 - jointOutcomeProb μ η ν ζ (bellState s t) 0 0 := by
    have h := jointOutcomeProb_bellState_offDiag μ η ν ζ s t 0
    simpa only [zero_add] using h
  have ho2 :
      jointOutcomeProb μ η ν ζ (bellState s t) 1 0 =
        1 / 2 - jointOutcomeProb μ η ν ζ (bellState s t) 0 0 := by
    rw [← jointOutcomeProb_bellState_zero_one_eq_one_zero, ho1]
  have hk :
      jointOutcomeProb μ η ν ζ (bellState s t) k k =
        jointOutcomeProb μ η ν ζ (bellState s t) 0 0 :=
    jointOutcomeProb_bellState_diag μ η ν ζ s t k
  rw [hd, ho1, ho2, hk, boltzmannShannonEntropy_eq_negMulLog]
  ring

/-- The crosstalk (mutual information) between the two binary measurement experiments on a Bell
state as a function of $\theta = p_{k,k}$:
$$I(\theta) = 2\ln 2 - E(\theta).$$ -/
noncomputable def crosstalkInfo (θ : ℝ) : ℝ :=
  2 * Real.log 2 - boltzmannShannonEntropy θ

/-- On any Bell state $\psi_{s,t}$, the mutual information of the joint outcome measure equals
$2\ln 2 - E(p_{k,k})$. -/
theorem toReal_mutualInfo_jointOutcomePMF_bellState
    (μ η ν ζ : ℝ) (s t k : ZMod 2) :
    (mutualInfo
        (jointOutcomePMF μ η ν ζ (bellState s t)
          (isNormalizedState_bellState s t)).toMeasure).toReal =
      crosstalkInfo (jointOutcomeProb μ η ν ζ (bellState s t) k k) := by
  let P := jointOutcomePMF μ η ν ζ (bellState s t) (isNormalizedState_bellState s t)
  change (mutualInfo P.toMeasure).toReal = _
  have hmi := toReal_mutualInfo_eq P.toMeasure
  have hfst : P.toMeasure.fst = (P.map Prod.fst).toMeasure :=
    PMF.toMeasure_map Prod.fst P measurable_fst
  have hsnd : P.toMeasure.snd = (P.map Prod.snd).toMeasure :=
    PMF.toMeasure_map Prod.snd P measurable_snd
  rw [hfst, hsnd, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure] at hmi
  have hhalf : 2 * Real.negMulLog (1 / 2) = Real.log 2 := by
    rw [Real.negMulLog, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hent1 : pmfShannonEntropyReal (P.map Prod.fst) = Real.log 2 := by
    rw [pmfShannonEntropyReal_def, sum_zmod_two, ← leftMarginalProb_eq_map_fst_toReal,
      ← leftMarginalProb_eq_map_fst_toReal, bellState_leftMarginalProb_eq_half,
      bellState_leftMarginalProb_eq_half]
    linarith
  have hent2 : pmfShannonEntropyReal (P.map Prod.snd) = Real.log 2 := by
    rw [pmfShannonEntropyReal_def, sum_zmod_two, ← rightMarginalProb_eq_map_snd_toReal,
      ← rightMarginalProb_eq_map_snd_toReal, bellState_rightMarginalProb_eq_half,
      bellState_rightMarginalProb_eq_half]
    linarith
  rw [hent1, hent2, pmfShannonEntropyReal_jointOutcomePMF_bellState μ η ν ζ s t k] at hmi
  rw [hmi, crosstalkInfo]
  linarith

/-- The normalized degree of dependence function $e(\theta) = \frac{2\ln 2 - E(\theta)}{\ln 2}$
(Section 3, `\label{10}`, following Iliev 2021/2024). -/
noncomputable def degreeOfDependence (θ : ℝ) : ℝ :=
  crosstalkInfo θ / Real.log 2

/-- For $\theta \in [0, \frac{1}{2}]$, the degree of dependence satisfies $0 \le e(\theta) \le 1$.
-/
theorem degreeOfDependence_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    degreeOfDependence θ ∈ Set.Icc (0 : ℝ) 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := log_two_le_boltzmannShannonEntropy h0 h1
  have hhi := boltzmannShannonEntropy_le_two_mul_log_two θ
  refine ⟨div_nonneg ?_ hlog.le, (div_le_one hlog).mpr ?_⟩
  · simp only [crosstalkInfo]; linarith
  · simp only [crosstalkInfo]; linarith

/-- $e(\theta) = 0$ if and only if $\theta = \frac{1}{4}$. -/
theorem degreeOfDependence_eq_zero_iff (θ : ℝ) :
    degreeOfDependence θ = 0 ↔ θ = 1 / 4 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [degreeOfDependence, crosstalkInfo, div_eq_zero_iff, hlog, or_false, sub_eq_zero]
  exact eq_comm.trans (boltzmannShannonEntropy_eq_two_mul_log_two_iff θ)

/-- **Informational independence** of the binary measurement experiments $\mathfrak{A}_{\mu,\eta}$
and $\mathfrak{B}_{\nu,\zeta}$ on the Bell state $\psi_{s,t}$ (Section 3, `\label{10}`):
every joint outcome probability $p_{k,\ell}$ factors as the product of the marginal
probabilities $\pr(\mathcal{A}_{\mu,\eta} = \lambda_k)\,\pr(\mathcal{B}_{\nu,\zeta} =
\lambda_\ell)$. -/
def IsInformationallyIndependent (μ η ν ζ : ℝ) (s t : ZMod 2) : Prop :=
  ∀ k l : ZMod 2,
    jointOutcomeProb μ η ν ζ (bellState s t) k l =
      leftMarginalProb μ η ν ζ (bellState s t) k *
        rightMarginalProb μ η ν ζ (bellState s t) l

/-- Informational independence on $\psi_{s,t}$ is equivalent to $p_{k,k} = \frac{1}{4}$ for any
(equivalently, every) $k \in \mathbb{Z}_2$ (Section 3, `\label{10}`). -/
theorem isInformationallyIndependent_iff_diag_eq_quarter
    (μ η ν ζ : ℝ) (s t k : ZMod 2) :
    IsInformationallyIndependent μ η ν ζ s t ↔
      jointOutcomeProb μ η ν ζ (bellState s t) k k = 1 / 4 := by
  constructor
  · intro hind
    have h := hind k k
    rw [bellState_leftMarginalProb_eq_half, bellState_rightMarginalProb_eq_half] at h
    linarith
  · intro hk a b
    rw [bellState_leftMarginalProb_eq_half, bellState_rightMarginalProb_eq_half]
    have h00 : jointOutcomeProb μ η ν ζ (bellState s t) 0 0 = 1 / 4 := by
      rw [← jointOutcomeProb_bellState_diag μ η ν ζ s t k]
      exact hk
    have h11' : jointOutcomeProb μ η ν ζ (bellState s t) 1 1 = 1 / 4 := by
      rw [← jointOutcomeProb_bellState_zero_zero_eq_one_one]
      exact h00
    have h01 : jointOutcomeProb μ η ν ζ (bellState s t) 0 1 = 1 / 4 := by
      have h := jointOutcomeProb_bellState_offDiag μ η ν ζ s t 0
      simp only [zero_add] at h
      linarith
    have h10 : jointOutcomeProb μ η ν ζ (bellState s t) 1 0 = 1 / 4 := by
      rw [← jointOutcomeProb_bellState_zero_one_eq_one_zero]
      exact h01
    rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith

/-- Informational independence on $\psi_{s,t}$ is equivalent to vanishing mutual information
`InformationTheory.mutualInfo P = 0` of the joint outcome distribution. -/
theorem isInformationallyIndependent_iff_mutualInfo_eq_zero
    (μ η ν ζ : ℝ) (s t : ZMod 2) :
    IsInformationallyIndependent μ η ν ζ s t ↔
      mutualInfo
        (jointOutcomePMF μ η ν ζ (bellState s t)
          (isNormalizedState_bellState s t)).toMeasure = 0 := by
  let P := jointOutcomePMF μ η ν ζ (bellState s t) (isNormalizedState_bellState s t)
  change IsInformationallyIndependent μ η ν ζ s t ↔ mutualInfo P.toMeasure = 0
  rw [mutualInfo_eq_zero_iff]
  have hfst : P.toMeasure.fst = (P.map Prod.fst).toMeasure :=
    PMF.toMeasure_map Prod.fst P measurable_fst
  have hsnd : P.toMeasure.snd = (P.map Prod.snd).toMeasure :=
    PMF.toMeasure_map Prod.snd P measurable_snd
  rw [hfst, hsnd, Measure.ext_iff_singleton]
  constructor
  · intro hind ⟨k, l⟩
    conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    rw [PMF.toMeasure_apply_singleton P (k, l) MeasurableSet.of_discrete,
      PMF.toMeasure_apply_singleton (P.map Prod.fst) k MeasurableSet.of_discrete,
      PMF.toMeasure_apply_singleton (P.map Prod.snd) l MeasurableSet.of_discrete,
      ← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, jointOutcomePMF_apply_toReal,
      ← leftMarginalProb_eq_map_fst_toReal, ← rightMarginalProb_eq_map_snd_toReal]
    exact hind k l
  · intro hprod k l
    have h := hprod (k, l)
    conv_rhs at h => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    rw [PMF.toMeasure_apply_singleton P (k, l) MeasurableSet.of_discrete,
      PMF.toMeasure_apply_singleton (P.map Prod.fst) k MeasurableSet.of_discrete,
      PMF.toMeasure_apply_singleton (P.map Prod.snd) l MeasurableSet.of_discrete] at h
    have hr := congrArg ENNReal.toReal h
    dsimp only [P] at hr
    simpa only [ENNReal.toReal_mul, jointOutcomePMF_apply_toReal,
      ← leftMarginalProb_eq_map_fst_toReal, ← rightMarginalProb_eq_map_snd_toReal] using hr

/-- Informational independence on $\psi_{s,t}$ is equivalent to probabilistic independence
`obsARV ⟂ᵢ[P] obsBRV` of the two observable random variables under the joint outcome measure. -/
theorem isInformationallyIndependent_iff_indepFun
    (μ η ν ζ : ℝ) (s t : ZMod 2) :
    IsInformationallyIndependent μ η ν ζ s t ↔
      obsARV ⟂ᵢ[(jointOutcomePMF μ η ν ζ (bellState s t)
        (isNormalizedState_bellState s t)).toMeasure] obsBRV := by
  let P := jointOutcomePMF μ η ν ζ (bellState s t) (isNormalizedState_bellState s t)
  change IsInformationallyIndependent μ η ν ζ s t ↔ obsARV ⟂ᵢ[P.toMeasure] obsBRV
  have hmi_iff :
      IsInformationallyIndependent μ η ν ζ s t ↔
        (Prod.fst : ZMod 2 × ZMod 2 → ZMod 2) ⟂ᵢ[P.toMeasure]
          (Prod.snd : ZMod 2 × ZMod 2 → ZMod 2) := by
    rw [isInformationallyIndependent_iff_mutualInfo_eq_zero,
      ← mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable measurable_snd.aemeasurable,
      mutualInfoRV_def]
    have hid :
        (fun x : ZMod 2 × ZMod 2 ↦ (x.1, x.2)) = (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) := by
      ext x <;> rfl
    rw [hid, Measure.map_id]
  rw [hmi_iff]
  constructor
  · intro hind
    exact hind.comp Measurable.of_discrete Measurable.of_discrete
  · intro hind
    have hleft :
        (fun x : ZMod 2 × ZMod 2 ↦ x.1) =
          (fun r : ℝ ↦ if r = 1 then (0 : ZMod 2) else 1) ∘ obsARV := by
      ext ⟨a, b⟩
      rcases zmod_two_cases a with rfl | rfl <;> simp [obsARV]
      norm_num
    have hright :
        (fun x : ZMod 2 × ZMod 2 ↦ x.2) =
          (fun r : ℝ ↦ if r = 1 then (0 : ZMod 2) else 1) ∘ obsBRV := by
      ext ⟨a, b⟩
      rcases zmod_two_cases b with rfl | rfl <;> simp [obsBRV]
      norm_num
    have hmeas : Measurable (fun r : ℝ ↦ if r = 1 then (0 : ZMod 2) else 1) :=
      Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
    change (fun x : ZMod 2 × ZMod 2 ↦ x.1) ⟂ᵢ[P.toMeasure] (fun x : ZMod 2 × ZMod 2 ↦ x.2)
    rw [hleft, hright]
    exact hind.comp hmeas hmeas

/-- Informational independence on $\psi_{s,t}$ is equivalent to vanishing degree of dependence
$e(p_{k,k}) = 0$ (Section 3, `\label{10}`). -/
theorem isInformationallyIndependent_iff_degreeOfDependence_eq_zero
    (μ η ν ζ : ℝ) (s t k : ZMod 2) :
    IsInformationallyIndependent μ η ν ζ s t ↔
      degreeOfDependence (jointOutcomeProb μ η ν ζ (bellState s t) k k) = 0 := by
  rw [isInformationallyIndependent_iff_diag_eq_quarter μ η ν ζ s t k,
    degreeOfDependence_eq_zero_iff]

/-- Informational independence on $\psi_{s,t}$ is equivalent to maximum Boltzmann–Shannon entropy
$E(p_{k,k}) = 2\ln 2$ (Section 3, `\label{10}`). -/
theorem isInformationallyIndependent_iff_boltzmannShannonEntropy_eq_two_mul_log_two
    (μ η ν ζ : ℝ) (s t k : ZMod 2) :
    IsInformationallyIndependent μ η ν ζ s t ↔
      boltzmannShannonEntropy (jointOutcomeProb μ η ν ζ (bellState s t) k k) =
        2 * Real.log 2 := by
  rw [isInformationallyIndependent_iff_diag_eq_quarter μ η ν ζ s t k,
    boltzmannShannonEntropy_eq_two_mul_log_two_iff]

/-- **Section 3 (`\label{10}`) — First trigonometric condition**: Informational independence on
$\psi_{s,t}$ is equivalent to
$$\frac{1}{2}\mathrm{tr}_t^2\frac{\mu+(-1)^s\nu}{2} +
2(-1)^{s+t}\mathrm{tr}_t^2\frac{\eta+(-1)^t\zeta}{2}P\left(\frac{\mu}{2},\frac{\nu}{2}\right)
= \frac{1}{4}.$$ -/
theorem isInformationallyIndependent_iff_trig_first
    (μ η ν ζ : ℝ) (s t : ZMod 2) :
    IsInformationallyIndependent μ η ν ζ s t ↔
      (1 / 2 : ℝ) * trigIdx t ((μ + spinEigenvalue s * ν) / 2) ^ 2 +
        2 * spinEigenvalue (s + t) *
          trigIdx t ((η + spinEigenvalue t * ζ) / 2) ^ 2 * trigProd (μ / 2) (ν / 2) = 1 / 4 := by
  rw [isInformationallyIndependent_iff_diag_eq_quarter μ η ν ζ s t 0,
    jointOutcomeProb_bellState_zero_zero_eq_first]

/-- **Section 3 (`\label{10}`) — Second trigonometric condition**: Informational independence on
$\psi_{s,t}$ is equivalent to
$$\frac{1}{2}\mathrm{tr}_t^2\frac{\mu+(-1)^{s+1}\nu}{2} +
2(-1)^{s+t+1}\mathrm{tr}_{t+1}^2\frac{\eta+(-1)^t\zeta}{2}P\left(\frac{\mu}{2},\frac{\nu}{2}\right)
= \frac{1}{4}.$$ -/
theorem isInformationallyIndependent_iff_trig_second
    (μ η ν ζ : ℝ) (s t : ZMod 2) :
    IsInformationallyIndependent μ η ν ζ s t ↔
      (1 / 2 : ℝ) * trigIdx t ((μ + spinEigenvalue (s + 1) * ν) / 2) ^ 2 +
        2 * spinEigenvalue (s + t + 1) *
          trigIdx (t + 1) ((η + spinEigenvalue t * ζ) / 2) ^ 2 *
            trigProd (μ / 2) (ν / 2) = 1 / 4 := by
  rw [isInformationallyIndependent_iff_diag_eq_quarter μ η ν ζ s t 0,
    jointOutcomeProb_bellState_zero_zero_eq_second]

end Papers.arxiv_2412_11903
