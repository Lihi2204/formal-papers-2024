module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hibatallah Alwazani, Anas Chaaban,
   "Disruptive RIS for Enhancing Key Generation and Secret Transmission in Low-Entropy
   Environments", arXiv:2409.15303 (v1), https://arxiv.org/abs/2409.15303. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2409_15303.ChannelModel
public import Papers.arxiv_2409_15303.PracticalKeyGen

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Secrecy Rate, Opportunistic Beamforming Scaling Law, and Benchmarks

This module formalizes the downlink secrecy rate, opportunistic RIS beamforming selection,
ergodic opportunistic information rate and its extreme-value scaling law, and the perfect-CSI
optimal RIS, direct key-based, and keyless Wyner wiretap benchmarks of H. Alwazani and A. Chaaban
(`arXiv:2409.15303v1`, Section V). All results are proved under standard Lean axioms.

## Main declarations

* `secrecyRate`, `secrecyRate_nonneg`, `secrecyRate_pos`, `instantaneousSNR`,
  `log_one_add_instantaneousSNR_eq_capacity`, `maxChannelNormSq`, `opportunisticIndex`,
  `norm_le_opportunisticIndex`, `norm_sq_opportunisticIndex_eq_maxChannelNormSq`,
  `ergodicOpportunisticRate`, `ergodicOpportunisticRate_nonneg`, `ergodicOpportunisticRate_pos`,
  `integrable_ergodicOpportunisticRate`, `ergodicOpportunisticRate_mono`: OTP-protected secrecy
  rate, downlink SNR, opportunistic RIS selection, and ergodic opportunistic rate.
* `hasLaw_norm_sq_complexGaussian1D`, `hasLaw_norm_sq_div_complexGaussian1D`, `sampleMax`,
  `max_expMeasure_div_log_tendsto_inProb`, `theorem4_ergodicOpportunisticRate_scaling`,
  `theorem4_ergodicOpportunisticRate_sup'_scaling`, `theorem4_ergodicRate_ris_scaling`:
  exponential squared-modulus law, normalized extreme-value convergence in probability, and
  asymptotic scaling $R_{\mathrm{I}}^{(L)} - \log_2(\log(L) \beta P / \sigma^2) \to 0$.
* `optimalRISPhase`, `norm_aggregateChannel_optimalRISPhase`,
  `norm_aggregateChannel_le_optimalRISPhase`, `optimalRISErgodicRate`,
  `corollary7_optimalRISRate_eq`, `corollary7_rate_le_optimalRISRate`, `optimalSecrecyRate`:
  coherent RIS phase alignment, phase-policy upper bound, and benchmark $R_{\mathrm{S}}^*$.
* `directErgodicRate`, `directErgodicRate_eq_integral_capacity`, `directErgodicRate_pos`,
  `integrable_directErgodicRate`, `corollary8_directChannelRate`, `directNoSwitchingESKR`,
  `directKeySecrecyRate`: direct-only rate $R_{\mathrm{I}}^{\mathrm{D}}$ and benchmark
  $R_{\mathrm{S}}^{\mathrm{D1}}$.
* `keylessWiretapSecrecyRate`, `lemma3_keylessWiretapSecrecyRate_eq_mutualInfo_diff`,
  `lemma3_keylessWiretapSecrecyRate_eq_integral_mutualInfo_sub`,
  `channelMutualInfo_complexAWGNKernel_le_of_norm_le`,
  `keylessWiretapSecrecyRate_const_eq_zero_of_norm_le`,
  `keylessWiretapSecrecyRate_eq_zero_of_le`, `keylessWiretapSecrecyRate_pos_of_lt`: keyless
  wiretap rate $R_{\mathrm{S}}^{\mathrm{D2}}$, mutual-information identity, degradation converse,
  and Rayleigh-fading vanishing ($\beta_{\mathrm{ab}} \le \beta_{\mathrm{ae}}$) vs. positivity.

## Source correspondence

Mapping to `main.tex` (`arXiv:2409.15303v1`, Section V):
* Section V (`main.tex:964–980`), `\eqref{secrecycap}`, `\eqref{inforateerogdic}`: `secrecyRate`,
  `instantaneousSNR`, `log_one_add_instantaneousSNR_eq_capacity`, `ergodicOpportunisticRate`.
* Section V.A (`main.tex:1002–1058`), `\eqref{eqRISmax}`, Theorem 4 `\label{eqravgscale}`:
  `maxChannelNormSq`, `opportunisticIndex`, `ergodicOpportunisticRate_mono`,
  `hasLaw_norm_sq_div_complexGaussian1D`, `max_expMeasure_div_log_tendsto_inProb`,
  `theorem4_ergodicOpportunisticRate_scaling`, `theorem4_ergodicRate_ris_scaling`.
* Section V.B (`main.tex:1074–1155`, `1364`), `\eqref{risaligned}`, Corollary 7
  `\label{eqravgoptim}`, Corollary 8 `\label{eqravgnr}`, `\eqref{secrecyd1}`, Lemma 3
  `\label{secrecyd2}`: `optimalRISPhase`, `norm_aggregateChannel_optimalRISPhase`,
  `corollary7_optimalRISRate_eq`, `corollary7_rate_le_optimalRISRate`, `optimalSecrecyRate`,
  `directErgodicRate`, `corollary8_directChannelRate`, `directNoSwitchingESKR`,
  `directKeySecrecyRate`, `keylessWiretapSecrecyRate`,
  `lemma3_keylessWiretapSecrecyRate_eq_mutualInfo_diff`,
  `channelMutualInfo_complexAWGNKernel_le_of_norm_le`,
  `keylessWiretapSecrecyRate_eq_zero_of_le`, `keylessWiretapSecrecyRate_pos_of_lt`.

## Formalization Notes

None in the new claims of this module (Theorem 3 `\label{corChannelDist}` is analyzed in
`Papers.«arxiv-2409.15303».ChannelModel`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2409_15303

/-! ### Secrecy Rate and Opportunistic Beamforming Ergodic Information Rate -/

section OpportunisticBeamforming

/-- Overall secret transmission rate per channel use over a frame of length `T` split into `Tk`
key-generation symbols (`RkBar` per probe) and `T - Tk` downlink data symbols (`RI`). -/
noncomputable def secrecyRate (T Tk RkBar RI : ℝ) : ℝ :=
  min (Tk / (2 * T) * RkBar) ((T - Tk) / T * RI)

/-- Definitional unfolding of `secrecyRate`. -/
theorem secrecyRate_def (T Tk RkBar RI : ℝ) :
    secrecyRate T Tk RkBar RI = min (Tk / (2 * T) * RkBar) ((T - Tk) / T * RI) := by rfl

/-- The secrecy rate is bounded above by the time-shared effective secret key rate term. -/
theorem secrecyRate_le_key_term (T Tk RkBar RI : ℝ) :
    secrecyRate T Tk RkBar RI ≤ Tk / (2 * T) * RkBar := min_le_left _ _

/-- The secrecy rate is bounded above by the time-shared downlink information rate term. -/
theorem secrecyRate_le_info_term (T Tk RkBar RI : ℝ) :
    secrecyRate T Tk RkBar RI ≤ (T - Tk) / T * RI := min_le_right _ _

/-- Nonnegativity of `secrecyRate` when `0 ≤ Tk ≤ T`, `0 < T`, and component rates are `≥ 0`. -/
theorem secrecyRate_nonneg {T Tk RkBar RI : ℝ} (hTk0 : 0 ≤ Tk) (hTkT : Tk ≤ T) (hT : 0 < T)
    (hRk : 0 ≤ RkBar) (hRI : 0 ≤ RI) : 0 ≤ secrecyRate T Tk RkBar RI := by
  rw [secrecyRate_def]; have := sub_nonneg.mpr hTkT; exact le_min (by positivity) (by positivity)

/-- Strict positivity of `secrecyRate` when `0 < Tk < T` and both component rates are positive. -/
theorem secrecyRate_pos {T Tk RkBar RI : ℝ} (hTk0 : 0 < Tk) (hTkT : Tk < T)
    (hRk : 0 < RkBar) (hRI : 0 < RI) : 0 < secrecyRate T Tk RkBar RI := by
  rw [secrecyRate_def]; have := lt_trans hTk0 hTkT; have := sub_pos.mpr hTkT
  exact lt_min (by positivity) (by positivity)

/-- Instantaneous received downlink SNR `P * ‖g‖ ^ 2 / σSq` for complex channel gain `g`. -/
noncomputable def instantaneousSNR (g : ℂ) (P σSq : ℝ) : ℝ := P * ‖g‖ ^ 2 / σSq

/-- Definitional unfolding of `instantaneousSNR`. -/
theorem instantaneousSNR_def (g : ℂ) (P σSq : ℝ) :
    instantaneousSNR g P σSq = P * ‖g‖ ^ 2 / σSq := by rfl

/-- Nonnegativity of `instantaneousSNR` for nonnegative power and noise variance. -/
theorem instantaneousSNR_nonneg (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    0 ≤ instantaneousSNR g P σSq := by rw [instantaneousSNR_def]; positivity

/-- Exact bridge between `Real.logb 2 (1 + instantaneousSNR g P σSq)` and
`InformationTheory.complexAWGNCapacityBits`. -/
theorem log_one_add_instantaneousSNR_eq_capacity (g : ℂ) (P σSq : ℝ) :
    Real.logb 2 (1 + instantaneousSNR g P σSq) =
      InformationTheory.complexAWGNCapacityBits g P σSq := by
  rw [instantaneousSNR_def, InformationTheory.complexAWGNCapacityBits_def]

/-- Maximum squared channel modulus across `L` candidate RIS configurations, defined totally for
all `L : ℕ` via `Finset.sup` on `ℝ≥0` (vanishing when `L = 0`). -/
noncomputable def maxChannelNormSq (L : ℕ) (g : Fin L → ℂ) : ℝ :=
  ((Finset.sup Finset.univ (fun l : Fin L ↦ (‖g l‖₊ ^ 2 : ℝ≥0)) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `maxChannelNormSq`. -/
theorem maxChannelNormSq_def (L : ℕ) (g : Fin L → ℂ) : maxChannelNormSq L g =
    ((Finset.sup Finset.univ (fun l : Fin L ↦ (‖g l‖₊ ^ 2 : ℝ≥0)) : ℝ≥0) : ℝ) := by rfl

/-- At `L = 0`, `maxChannelNormSq` vanishes identically. -/
@[simp, grind =]
theorem maxChannelNormSq_zero (g : Fin 0 → ℂ) : maxChannelNormSq 0 g = 0 := by
  simp [maxChannelNormSq_def]

/-- Nonnegativity of `maxChannelNormSq`. -/
theorem maxChannelNormSq_nonneg (L : ℕ) (g : Fin L → ℂ) : 0 ≤ maxChannelNormSq L g := by
  rw [maxChannelNormSq_def]; exact NNReal.coe_nonneg _

/-- Every candidate configuration `l : Fin L` has squared norm at most `maxChannelNormSq L g`. -/
theorem le_maxChannelNormSq {L : ℕ} (g : Fin L → ℂ) (l : Fin L) :
    ‖g l‖ ^ 2 ≤ maxChannelNormSq L g := by
  rw [maxChannelNormSq_def, ← coe_nnNorm, ← NNReal.coe_pow]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i : Fin L ↦ (‖g i‖₊ ^ 2 : ℝ≥0)) (Finset.mem_univ l))

/-- Upper-bound characterization of `maxChannelNormSq` for nonnegative thresholds. -/
theorem maxChannelNormSq_le_iff {L : ℕ} (g : Fin L → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    maxChannelNormSq L g ≤ c ↔ ∀ l : Fin L, ‖g l‖ ^ 2 ≤ c := by
  rw [maxChannelNormSq_def]; conv_lhs => rw [(Real.coe_toNNReal c hc).symm]
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h l ↦ ?_, fun h l _ ↦ ?_⟩
  · simpa [Real.coe_toNNReal c hc] using NNReal.coe_le_coe.mpr (h l (Finset.mem_univ l))
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc]; simpa using h l

/-- For `0 < L`, `maxChannelNormSq L g` equals `Finset.univ.sup'` of `l ↦ ‖g l‖ ^ 2`. -/
theorem maxChannelNormSq_eq_sup' {L : ℕ} (hL : 0 < L) (g : Fin L → ℂ) :
    have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    maxChannelNormSq L g = Finset.univ.sup' Finset.univ_nonempty (fun l : Fin L ↦ ‖g l‖ ^ 2) := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ le_maxChannelNormSq g l)
  obtain ⟨l₀⟩ := ‹Nonempty (Fin L)›
  rw [maxChannelNormSq_le_iff g (le_trans (sq_nonneg ‖g l₀‖)
    (Finset.le_sup' (fun i : Fin L ↦ ‖g i‖ ^ 2) (Finset.mem_univ l₀)))]
  exact fun l ↦ Finset.le_sup' (fun i : Fin L ↦ ‖g i‖ ^ 2) (Finset.mem_univ l)

/-- For `0 < L`, `maxChannelNormSq L g` is attained at some index `l : Fin L`. -/
theorem exists_eq_maxChannelNormSq {L : ℕ} (hL : 0 < L) (g : Fin L → ℂ) :
    ∃ l : Fin L, maxChannelNormSq L g = ‖g l‖ ^ 2 := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL; rw [maxChannelNormSq_eq_sup' hL g]
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin L ↦ ‖g i‖ ^ 2)
  exact ⟨l, hl⟩

/-- `maxChannelNormSq L g` is bounded above by the sum of squared channel norms. -/
theorem maxChannelNormSq_le_sum (L : ℕ) (g : Fin L → ℂ) :
    maxChannelNormSq L g ≤ ∑ l : Fin L, ‖g l‖ ^ 2 :=
  (maxChannelNormSq_le_iff g (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖g i‖)).mpr fun l ↦
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖g i‖) (Finset.mem_univ l)

/-- Continuity of `maxChannelNormSq L` on `Fin L → ℂ`. -/
theorem continuous_maxChannelNormSq (L : ℕ) : Continuous (maxChannelNormSq L) := by
  induction L with
  | zero =>
    rw [show maxChannelNormSq 0 = fun _ ↦ (0 : ℝ) from funext maxChannelNormSq_zero]
    exact continuous_const
  | succ n ih =>
    have heq : maxChannelNormSq (n + 1) = fun g : Fin (n + 1) → ℂ ↦
        max (‖g 0‖ ^ 2) (maxChannelNormSq n (fun i : Fin n ↦ g i.succ)) := by
      ext g; refine le_antisymm ?_ (max_le (le_maxChannelNormSq g 0)
        ((maxChannelNormSq_le_iff _ (maxChannelNormSq_nonneg _ _)).mpr fun i ↦
          le_maxChannelNormSq g i.succ))
      rw [maxChannelNormSq_le_iff g (le_max_of_le_left (sq_nonneg _))]
      exact fun l ↦ Fin.cases (le_max_left _ _)
        (fun i ↦ le_trans (le_maxChannelNormSq (fun j : Fin n ↦ g j.succ) i) (le_max_right _ _)) l
    rw [heq]
    exact ((continuous_apply 0).norm.pow 2).max
      (ih.comp (continuous_pi fun i ↦ continuous_apply i.succ))

/-- Opportunistic RIS configuration index maximizing `‖gBar l‖` across `L > 0` intervals. -/
noncomputable def opportunisticIndex {L : ℕ} (hL : 0 < L) (gBar : Fin L → ℂ) : Fin L :=
  let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  (Finset.exists_max_image Finset.univ (fun l : Fin L ↦ ‖gBar l‖) Finset.univ_nonempty).choose

/-- Definitional characterization of `opportunisticIndex`. -/
theorem opportunisticIndex_def {L : ℕ} (hL : 0 < L) (gBar : Fin L → ℂ) :
    have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    opportunisticIndex hL gBar =
      (Finset.exists_max_image Finset.univ (fun l : Fin L ↦ ‖gBar l‖)
        Finset.univ_nonempty).choose := by rfl

/-- `opportunisticIndex` maximizes `‖gBar l‖` over all `l : Fin L`. -/
theorem norm_le_opportunisticIndex {L : ℕ} (hL : 0 < L) (gBar : Fin L → ℂ) (l : Fin L) :
    ‖gBar l‖ ≤ ‖gBar (opportunisticIndex hL gBar)‖ := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  exact (Finset.exists_max_image Finset.univ (fun i : Fin L ↦ ‖gBar i‖)
    Finset.univ_nonempty).choose_spec.2 l (Finset.mem_univ l)

/-- The squared channel norm at `opportunisticIndex` equals `maxChannelNormSq L gBar`. -/
theorem norm_sq_opportunisticIndex_eq_maxChannelNormSq {L : ℕ} (hL : 0 < L) (gBar : Fin L → ℂ) :
    ‖gBar (opportunisticIndex hL gBar)‖ ^ 2 = maxChannelNormSq L gBar :=
  le_antisymm (le_maxChannelNormSq gBar _)
    ((maxChannelNormSq_le_iff gBar (sq_nonneg _)).mpr fun l ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_opportunisticIndex hL gBar l) 2)

/-- `opportunisticIndex` maximizes `instantaneousSNR` over `Fin L` when `0 ≤ P`, `0 ≤ σSq`. -/
theorem instantaneousSNR_le_opportunisticIndex {L : ℕ} (hL : 0 < L) (gBar : Fin L → ℂ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) (l : Fin L) :
    instantaneousSNR (gBar l) P σSq ≤
      instantaneousSNR (gBar (opportunisticIndex hL gBar)) P σSq := by
  rw [instantaneousSNR_def, instantaneousSNR_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_opportunisticIndex hL gBar l) 2) hP) hσ

/-- Ergodic opportunistic downlink information rate in bits per channel use across `L` candidate
RIS channel gains `G : Fin L → Ω → ℂ`. -/
noncomputable def ergodicOpportunisticRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : ℕ) (G : Fin L → Ω → ℂ) (P σSq : ℝ) : ℝ :=
  ∫ ω, Real.logb 2 (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) ∂μ

/-- Definitional unfolding of `ergodicOpportunisticRate`. -/
theorem ergodicOpportunisticRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : ℕ) (G : Fin L → Ω → ℂ) (P σSq : ℝ) : ergodicOpportunisticRate μ L G P σSq =
      ∫ ω, Real.logb 2 (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) ∂μ := by rfl

/-- At `L = 0`, `ergodicOpportunisticRate` vanishes. -/
@[simp, grind =]
theorem ergodicOpportunisticRate_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Fin 0 → Ω → ℂ) (P σSq : ℝ) :
    ergodicOpportunisticRate μ 0 G P σSq = 0 := by simp [ergodicOpportunisticRate_def]

/-- For `0 < L`, `ergodicOpportunisticRate` equals the expected complex AWGN capacity in bits
evaluated at `opportunisticIndex`. -/
theorem ergodicOpportunisticRate_eq_integral_capacity_opportunisticIndex {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ} (hL : 0 < L) (G : Fin L → Ω → ℂ) (P σSq : ℝ) :
    ergodicOpportunisticRate μ L G P σSq =
      ∫ ω, InformationTheory.complexAWGNCapacityBits
        (G (opportunisticIndex hL (fun l ↦ G l ω)) ω) P σSq ∂μ := by
  rw [ergodicOpportunisticRate_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [InformationTheory.complexAWGNCapacityBits_def,
    norm_sq_opportunisticIndex_eq_maxChannelNormSq hL (fun l ↦ G l ω)]

/-- Nonnegativity of `ergodicOpportunisticRate` for `0 ≤ P` and `0 ≤ σSq`. -/
theorem ergodicOpportunisticRate_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : ℕ) (G : Fin L → Ω → ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    0 ≤ ergodicOpportunisticRate μ L G P σSq := by
  rw [ergodicOpportunisticRate_def]
  refine integral_nonneg fun ω ↦ Real.logb_nonneg (by norm_num) ?_
  linarith [div_nonneg (mul_nonneg hP (maxChannelNormSq_nonneg L (fun l ↦ G l ω))) hσ]

private theorem log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  rw [Real.log_le_iff_le_exp (by linarith)]; linarith [Real.add_one_le_exp x]

private theorem integrable_norm_sq_of_hasLaw_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℂ} {β : ℝ}
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 β) μ) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by
  have hint := InformationTheory.integrable_norm_sq_complexGaussian1D 0 β
  rwa [← hZ.map_eq, integrable_map_measure hint.aestronglyMeasurable hZ.aemeasurable] at hint

private theorem integrable_log_maxChannelNormSq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ} {G : Fin L → Ω → ℂ} (hMeas : ∀ l : Fin L, AEMeasurable (G l) μ)
    (hInt : ∀ l : Fin L, Integrable (fun ω ↦ ‖G l ω‖ ^ 2) μ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    Integrable (fun ω ↦ Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq)) μ := by
  have hM_meas : AEMeasurable (fun ω ↦ maxChannelNormSq L (fun l ↦ G l ω)) μ :=
    (continuous_maxChannelNormSq L).measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr hMeas)
  have hf_meas : AEStronglyMeasurable
      (fun ω ↦ Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq)) μ :=
    (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add ((hM_meas.const_mul P).div_const σSq))).aestronglyMeasurable
  refine ((integrable_finsetSum Finset.univ fun l _ ↦ hInt l).const_mul (P / σSq)).mono'
    hf_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hx : 0 ≤ P * maxChannelNormSq L (fun l ↦ G l ω) / σSq :=
    div_nonneg (mul_nonneg hP (maxChannelNormSq_nonneg L _)) hσ.le
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  exact (log_one_add_le_self hx).trans ((by ring : P * maxChannelNormSq L (fun l ↦ G l ω) / σSq =
    (P / σSq) * maxChannelNormSq L (fun l ↦ G l ω)).trans_le
      (mul_le_mul_of_nonneg_left (maxChannelNormSq_le_sum L _) (div_nonneg hP hσ.le)))

/-- Integrability of the opportunistic rate integrand whenever each `G l` is `AEMeasurable` with
square-integrable norm, `0 ≤ P`, and `0 < σSq`. -/
theorem integrable_ergodicOpportunisticRate_of_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ} {G : Fin L → Ω → ℂ} (hMeas : ∀ l : Fin L, AEMeasurable (G l) μ)
    (hInt : ∀ l : Fin L, Integrable (fun ω ↦ ‖G l ω‖ ^ 2) μ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    Integrable (fun ω ↦ Real.logb 2 (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq)) μ := by
  simpa only [Real.logb] using
    (integrable_log_maxChannelNormSq hMeas hInt hP hσ).div_const (Real.log 2)

/-- Integrability of the opportunistic rate integrand when each candidate channel `G l` has law
`InformationTheory.complexGaussian1D 0 β` (`0 ≤ P`, `0 < σSq`). -/
theorem integrable_ergodicOpportunisticRate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ} {G : Fin L → Ω → ℂ} {β : ℝ}
    (hG : ∀ l : Fin L, HasLaw (G l) (InformationTheory.complexGaussian1D 0 β) μ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    Integrable (fun ω ↦ Real.logb 2 (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq)) μ :=
  integrable_ergodicOpportunisticRate_of_integrable_norm_sq (fun l ↦ (hG l).aemeasurable)
    (fun l ↦ integrable_norm_sq_of_hasLaw_complexGaussian1D (hG l)) hP hσ

/-- Monotonicity of `ergodicOpportunisticRate` in `L` for any `AEMeasurable`, square-integrable
channel sequence `G : ℕ → Ω → ℂ` (`0 ≤ P`, `0 < σSq`). -/
theorem ergodicOpportunisticRate_mono_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {G : ℕ → Ω → ℂ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (hMeas : ∀ l : Fin L₂, AEMeasurable (G l) μ)
    (hInt : ∀ l : Fin L₂, Integrable (fun ω ↦ ‖G l ω‖ ^ 2) μ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    ergodicOpportunisticRate μ L₁ (fun l ↦ G l) P σSq ≤
      ergodicOpportunisticRate μ L₂ (fun l ↦ G l) P σSq := by
  rw [ergodicOpportunisticRate_def, ergodicOpportunisticRate_def]
  refine integral_mono
    (integrable_ergodicOpportunisticRate_of_integrable_norm_sq
      (fun l ↦ hMeas (Fin.castLE hL l)) (fun l ↦ hInt (Fin.castLE hL l)) hP hσ)
    (integrable_ergodicOpportunisticRate_of_integrable_norm_sq hMeas hInt hP hσ) fun ω ↦ ?_
  have hmax : maxChannelNormSq L₁ (fun l ↦ G l ω) ≤ maxChannelNormSq L₂ (fun l ↦ G l ω) :=
    (maxChannelNormSq_le_iff _ (maxChannelNormSq_nonneg L₂ _)).mpr fun l ↦
      le_maxChannelNormSq (fun i : Fin L₂ ↦ G i ω) (Fin.castLE hL l)
  have hx0 : 0 < 1 + P * maxChannelNormSq L₁ (fun l ↦ G l ω) / σSq := by
    have := div_nonneg (mul_nonneg hP (maxChannelNormSq_nonneg L₁ (fun l ↦ G l ω))) hσ.le
    linarith
  have hxle :
      1 + P * maxChannelNormSq L₁ (fun l ↦ G l ω) / σSq ≤
        1 + P * maxChannelNormSq L₂ (fun l ↦ G l ω) / σSq := by
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hP) hσ.le
    linarith
  exact Real.logb_le_logb_of_le (by norm_num) hx0 hxle

/-- Monotonicity of `ergodicOpportunisticRate` in `L` for a channel sequence `G : ℕ → Ω → ℂ` whose
marginals are `InformationTheory.complexGaussian1D 0 β` (`0 ≤ P`, `0 < σSq`). -/
theorem ergodicOpportunisticRate_mono {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {G : ℕ → Ω → ℂ} {β : ℝ}
    (hG : ∀ n : ℕ, HasLaw (G n) (InformationTheory.complexGaussian1D 0 β) μ)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    ergodicOpportunisticRate μ L₁ (fun l ↦ G l) P σSq ≤
      ergodicOpportunisticRate μ L₂ (fun l ↦ G l) P σSq :=
  ergodicOpportunisticRate_mono_of_integrable hL (fun l ↦ (hG l).aemeasurable)
    (fun l ↦ integrable_norm_sq_of_hasLaw_complexGaussian1D (hG l)) hP hσ

end OpportunisticBeamforming

/-! ### Exponential Modulus Law and Extreme-Value Scaling of Ergodic Rate -/

section ScalingLaw

private theorem map_norm_sq_complexGaussian1D {β : ℝ} (hβ : 0 ≤ β) :
    (InformationTheory.complexGaussian1D 0 β).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
      (expMeasure 1).map (β * ·) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (β : ℂ)
  have hC : C.PosSemidef := by
    rw [show C = Matrix.diagonal (fun _ : Unit ↦ (β : ℂ)) by ext ⟨⟩ ⟨⟩; rfl]
    exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.mpr hβ
  have hmod := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) hC ()
  simp only [sub_zero, C, Matrix.of_apply, Complex.ofReal_re] at hmod
  rw [InformationTheory.complexGaussian1D_def]
  exact (Measure.map_map (measurable_norm.pow_const 2) (measurable_pi_apply ())).trans hmod

/-- If `Z` has centered circularly symmetric complex Gaussian law `complexGaussian1D 0 β` with
`0 ≤ β`, then `‖Z‖ ^ 2` has law `(expMeasure 1).map (β * ·)`. -/
theorem hasLaw_norm_sq_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℂ} {β : ℝ} (hβ : 0 ≤ β)
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 β) μ) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) ((expMeasure 1).map (β * ·)) μ := by
  refine ⟨(measurable_norm.pow_const 2).comp_aemeasurable hZ.aemeasurable, ?_⟩
  change μ.map ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ Z) = (expMeasure 1).map (β * ·)
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_norm.pow_const 2).aemeasurable
    hZ.aemeasurable, hZ.map_eq, map_norm_sq_complexGaussian1D hβ]

/-- For `Z ~ complexGaussian1D 0 β` (`0 < β`), `‖Z‖ ^ 2` has law `expMeasure (1 / β)`. -/
theorem hasLaw_norm_sq_expMeasure_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℂ} {β : ℝ} (hβ : 0 < β)
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 β) μ) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) (expMeasure (1 / β)) μ := by
  have h := hasLaw_norm_sq_complexGaussian1D hβ.le hZ
  rwa [TauCeti.Probability.expMeasure_map_const_mul hβ] at h

/-- If `Z` has law `complexGaussian1D 0 β` with `0 < β`, then the normalized squared modulus
`‖Z‖ ^ 2 / β` has unit-rate exponential law `expMeasure 1`. -/
theorem hasLaw_norm_sq_div_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℂ} {β : ℝ} (hβ : 0 < β)
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 β) μ) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2 / β) (expMeasure 1) μ := by
  have h := hasLaw_norm_sq_complexGaussian1D hβ.le hZ
  have hdiv : Measurable (fun x : ℝ ↦ x / β) := measurable_id.div_const β
  refine ⟨hdiv.comp_aemeasurable h.aemeasurable, ?_⟩
  change μ.map ((fun x : ℝ ↦ x / β) ∘ fun ω ↦ ‖Z ω‖ ^ 2) = expMeasure 1
  rw [← AEMeasurable.map_map_of_aemeasurable hdiv.aemeasurable h.aemeasurable, h.map_eq,
    Measure.map_map hdiv (measurable_const_mul β),
    show ((fun x : ℝ ↦ x / β) ∘ (β * ·)) = id by ext x; simp [mul_div_cancel_left₀ x hβ.ne'],
    Measure.map_id]

/-- Running sample maximum `\max_{0 \le l < L} u l` of `u : ℕ → ℝ` (`0` at `L = 0`). -/
noncomputable def sampleMax (L : ℕ) (u : ℕ → ℝ) : ℝ :=
  if hL : 0 < L then (Finset.range L).sup' (Finset.nonempty_range_iff.mpr hL.ne') u else 0

/-- Definitional unfolding of `sampleMax`. -/
theorem sampleMax_def (L : ℕ) (u : ℕ → ℝ) : sampleMax L u =
    if hL : 0 < L then (Finset.range L).sup' (Finset.nonempty_range_iff.mpr hL.ne') u else 0 := by
  rfl

/-- At `L = 0`, `sampleMax` is `0`. -/
@[simp, grind =]
theorem sampleMax_zero (u : ℕ → ℝ) : sampleMax 0 u = 0 := by simp [sampleMax_def]

/-- For `0 < L`, `sampleMax L u` equals `(Finset.range L).sup' ... u`. -/
theorem sampleMax_eq_sup' {L : ℕ} (hL : 0 < L) (u : ℕ → ℝ) :
    sampleMax L u = (Finset.range L).sup' (Finset.nonempty_range_iff.mpr hL.ne') u := by
  simp [sampleMax_def, hL]

/-- Pointwise bound `u l ≤ sampleMax L u` for every `l < L`. -/
theorem le_sampleMax {L l : ℕ} (hl : l < L) (u : ℕ → ℝ) : u l ≤ sampleMax L u := by
  rw [sampleMax_eq_sup' (lt_of_le_of_lt (Nat.zero_le l) hl)]
  exact Finset.le_sup' u (Finset.mem_range.mpr hl)

/-- For `0 < L`, `sampleMax L u ≤ c` holds if and only if `u l ≤ c` for all `l < L`. -/
theorem sampleMax_le_iff {L : ℕ} (hL : 0 < L) {u : ℕ → ℝ} {c : ℝ} :
    sampleMax L u ≤ c ↔ ∀ l < L, u l ≤ c := by
  rw [sampleMax_eq_sup' hL, Finset.sup'_le_iff]; simp only [Finset.mem_range]

/-- Measurability of `ω ↦ sampleMax L (fun l ↦ U l ω)` when each `U l` is measurable. -/
theorem measurable_sampleMax {Ω : Type*} [MeasurableSpace Ω] (L : ℕ) {U : ℕ → Ω → ℝ}
    (hU : ∀ l < L, Measurable (U l)) : Measurable (fun ω ↦ sampleMax L (fun l ↦ U l ω)) := by
  induction L with
  | zero => simp [sampleMax_zero]
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; rw [show (fun ω ↦ sampleMax 1 (fun l ↦ U l ω)) = U 0 by ext; simp [sampleMax_def]]
      exact hU 0 Nat.one_pos
    · have heq : (fun ω ↦ sampleMax (n + 1) (fun l ↦ U l ω)) =
          fun ω ↦ max (sampleMax n (fun l ↦ U l ω)) (U n ω) := by
        ext ω; refine le_antisymm ((sampleMax_le_iff (Nat.succ_pos n)).mpr fun l hl ↦ ?_)
          (max_le ((sampleMax_le_iff (Nat.pos_of_ne_zero hn)).mpr fun l hl ↦
            le_sampleMax (Nat.lt_succ_of_lt hl) (fun i ↦ U i ω))
            (le_sampleMax (Nat.lt_succ_self n) (fun i ↦ U i ω)))
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
        · exact le_trans (le_sampleMax hlt (fun i ↦ U i ω)) (le_max_left _ _)
        · exact le_max_right _ _
      rw [heq]; exact (ih fun l hl ↦ hU l (Nat.lt_succ_of_lt hl)).max (hU n (Nat.lt_succ_self n))

/-- Bridge relating `maxChannelNormSq` to `sampleMax` of squared norms for all `L : ℕ`. -/
theorem maxChannelNormSq_eq_sampleMax (L : ℕ) (g : ℕ → ℂ) :
    maxChannelNormSq L (fun l : Fin L ↦ g l) = sampleMax L (fun l ↦ ‖g l‖ ^ 2) := by
  by_cases hL : 0 < L
  · refine le_antisymm ?_ ((sampleMax_le_iff hL).mpr fun l hl ↦
      le_maxChannelNormSq (fun i : Fin L ↦ g i) ⟨l, hl⟩)
    rw [maxChannelNormSq_le_iff _ (le_trans (sq_nonneg ‖g 0‖)
      (le_sampleMax hL (fun l ↦ ‖g l‖ ^ 2)))]
    exact fun l ↦ le_sampleMax l.isLt (fun i ↦ ‖g i‖ ^ 2)
  · have h0 : L = 0 := Nat.eq_zero_of_not_pos hL; subst h0; simp

private theorem sampleMax_const_mul {L : ℕ} {β : ℝ} (hβ : 0 ≤ β) (u : ℕ → ℝ) :
    sampleMax L (fun l ↦ β * u l) = β * sampleMax L u := by
  by_cases hL : 0 < L
  · obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr hL.ne') u
    refine le_antisymm ((sampleMax_le_iff hL).mpr fun l hl ↦
      mul_le_mul_of_nonneg_left (le_sampleMax hl u) hβ) ?_
    rw [(sampleMax_eq_sup' hL u).trans hl₀_eq]
    exact le_sampleMax (Finset.mem_range.mp hl₀_mem) (fun l ↦ β * u l)
  · have h0 : L = 0 := Nat.eq_zero_of_not_pos hL; subst h0; simp

private theorem sampleMax_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U U' : ℕ → Ω → ℝ} (hEq : ∀ n : ℕ, U n =ᵐ[μ] U' n) (L : ℕ) :
    (fun ω ↦ sampleMax L (fun l ↦ U l ω)) =ᵐ[μ] fun ω ↦ sampleMax L (fun l ↦ U' l ω) := by
  by_cases hL : 0 < L
  · filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range L))).mpr
      fun l _ ↦ hEq l] with ω hω
    rw [sampleMax_eq_sup' hL, sampleMax_eq_sup' hL]
    exact Finset.sup'_congr (Finset.nonempty_range_iff.mpr hL.ne') rfl hω
  · have h0 : L = 0 := Nat.eq_zero_of_not_pos hL; subst h0; rfl

private theorem nat_pos_of_log_pos {L : ℕ} (h : 0 < Real.log (L : ℝ)) : 0 < L := by
  by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at h; simp at h

private theorem log_le_half_self {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have hr : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    (conv_lhs => rw [← Real.sq_sqrt hy.le, Real.log_pow]); ring
  linarith [Real.log_le_sub_one_of_pos hr, sq_nonneg (Real.sqrt y - 2), Real.sq_sqrt hy.le]

private theorem log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hr : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    (conv_lhs => rw [← Real.sq_sqrt hy.le, Real.log_pow]); ring
  linarith [Real.log_le_sub_one_of_pos hr]

private theorem tendsto_log_natCast_atTop : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun _ hy ↦ (le_max_right 0 b).trans
    ((Real.sqrt_sq (le_max_left 0 b)).symm.le.trans (Real.sqrt_le_sqrt hy))⟩

private theorem tendsto_log_div_self_atTop : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_sqrt_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact div_nonneg (Real.log_nonneg hy) (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hsqrt : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    calc Real.log y / y ≤ (2 * Real.sqrt y) / (Real.sqrt y ^ 2) := by
          rw [Real.sq_sqrt hy.le]; exact div_le_div_of_nonneg_right (log_le_two_mul_sqrt hy) hy.le
      _ = 2 / Real.sqrt y := by field_simp [hsqrt.ne']

private theorem integrable_max_zero_sub_expMeasure_one (s : ℝ) :
    Integrable (fun x : ℝ ↦ max 0 (x - s)) (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMeasure 1) :=
    (TauCeti.Probability.memLp_id_expMeasure zero_lt_one).integrable one_le_two
  refine (hint_id.norm.add (integrable_const |s|)).mono'
    (measurable_const.max (measurable_id.sub_const s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change |max 0 (x - s)| ≤ |x| + |s|
  by_cases hx : 0 ≤ x - s
  · rw [max_eq_right hx, abs_of_nonneg hx]; linarith [le_abs_self x, neg_le_abs s]
  · rw [max_eq_left (le_of_not_ge hx), abs_zero]; positivity

private theorem integral_max_zero_sub_expMeasure_one {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, max 0 (x - s) ∂(expMeasure 1) = Real.exp (-s) := by
  let μ₁ : Measure ℝ := expMeasure 1
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_expMeasure zero_lt_one
  have hind_eq : (fun x : ℝ ↦ max 0 (x - s)) = (Ioi s).indicator (fun x ↦ x - s) := by
    ext x; by_cases hx : s < x
    · rw [indicator_of_mem hx, max_eq_right (by linarith)]
    · rw [indicator_of_notMem hx, max_eq_left (by linarith)]
  have hcond_eq : cond μ₁ (Ioi s) = (μ₁ (Ioi s))⁻¹ • μ₁.restrict (Ioi s) := by
    ext t ht; rw [cond_apply' ht μ₁, smul_apply, Measure.restrict_apply ht, smul_eq_mul, inter_comm]
  have h1 : ∫ x, (x - s) ∂(cond μ₁ (Ioi s)) = 1 := by
    have hm := integral_map (μ := cond μ₁ (Ioi s)) (measurable_sub_const s).aemeasurable
      measurable_id.aestronglyMeasurable
    change ∫ y, y ∂((cond (expMeasure 1) (Ioi s)).map (fun x ↦ x - s)) =
      ∫ x, (x - s) ∂(cond μ₁ (Ioi s)) at hm
    rw [TauCeti.Probability.map_sub_cond_expMeasure (r := 1) zero_lt_one hs,
      TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one] at hm; exact hm.symm
  rw [hcond_eq, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv] at h1
  have hmeas_real : μ₁.real (Ioi s) = Real.exp (-s) := by
    have hm := TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one s
    rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), one_mul] at hm
  change (μ₁.real (Ioi s))⁻¹ * ∫ x in Ioi s, (x - s) ∂μ₁ = 1 at h1
  rw [hmeas_real] at h1; rw [hind_eq, integral_indicator measurableSet_Ioi]
  exact ((inv_mul_eq_one₀ (Real.exp_pos (-s)).ne').mp h1).symm

private theorem measureReal_sampleMax_le_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : ℕ → Ω → ℝ}
    (hIndep : iIndepFun U μ) (hLaw : ∀ n : ℕ, HasLaw (U n) (expMeasure 1) μ)
    {L : ℕ} (hL : 0 < L) {c : ℝ} (hc : 0 ≤ c) :
    μ.real {ω | sampleMax L (fun l ↦ U l ω) ≤ c} ≤ Real.exp (-(L : ℝ) * Real.exp (-c)) := by
  have hset : {ω | sampleMax L (fun l ↦ U l ω) ≤ c} =
      ⋂ l ∈ Finset.range L, {ω | U l ω ≤ c} := by ext ω; simp [sampleMax_le_iff hL]
  have hmeas_comap : ∀ l ∈ Finset.range L,
      MeasurableSet[MeasurableSpace.comap (U l) inferInstance] {ω | U l ω ≤ c} :=
    fun l _ ↦ ⟨Iic c, measurableSet_Iic, rfl⟩
  have hprod : μ.real {ω | sampleMax L (fun l ↦ U l ω) ≤ c} =
      ∏ l ∈ Finset.range L, μ.real {ω | U l ω ≤ c} := by
    rw [hset, Measure.real, hIndep.meas_biInter hmeas_comap, ENNReal.toReal_prod]; rfl
  have hterm : ∀ l : ℕ, μ.real {ω | U l ω ≤ c} = 1 - Real.exp (-c) := fun l ↦ by
    have hl : μ.real (U l ⁻¹' Iic c) = (expMeasure 1).real (Iic c) := by
      rw [← (hLaw l).map_eq, Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable (hLaw l).aemeasurable measurableSet_Iic]
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    exact hl.trans (by rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one c,
      ite_eq_left_iff.mpr (fun h ↦ absurd hc h), one_mul])
  rw [hprod]; simp_rw [hterm]; rw [Finset.prod_const, Finset.card_range]
  calc (1 - Real.exp (-c)) ^ L ≤ (Real.exp (-Real.exp (-c))) ^ L :=
        pow_le_pow_left₀ (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)])
          (by linarith [Real.add_one_le_exp (-Real.exp (-c))]) L
    _ = Real.exp (-(L : ℝ) * Real.exp (-c)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Normalized extreme-value law in probability for i.i.d. unit-rate exponential random variables:
`sampleMax L (fun l ↦ U l ω) / Real.log L → 1` in `μ`-probability as `L → ∞`. -/
theorem max_expMeasure_div_log_tendsto_inProb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hIndep : iIndepFun U μ) (hLaw : ∀ n : ℕ, HasLaw (U n) (expMeasure 1) μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℕ ↦
      μ.real {ω | ε ≤ |sampleMax L (fun l ↦ U l ω) / Real.log (L : ℝ) - 1|}) atTop (𝓝 0) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let U' : ℕ → Ω → ℝ := fun n ↦ (hLaw n).aemeasurable.mk (U n)
  have hU'_meas : ∀ n : ℕ, Measurable (U' n) := fun n ↦ (hLaw n).aemeasurable.measurable_mk
  have hU'_ae : ∀ n : ℕ, U n =ᵐ[μ] U' n := fun n ↦ (hLaw n).aemeasurable.ae_eq_mk
  have hupper : Tendsto (fun L : ℕ ↦ Real.exp (-(δ / 2) * Real.log (L : ℝ)) +
      Real.exp (-Real.exp (δ * Real.log (L : ℝ)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 + 0 by ring]
    exact (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_log_natCast_atTop)).add
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hδ_pos tendsto_log_natCast_atTop))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop 1] with L hlogL
  have hlog_pos : 0 < Real.log (L : ℝ) := by linarith
  have hL_pos : 0 < L := nat_pos_of_log_pos hlog_pos
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  rw [measureReal_congr (by filter_upwards [sampleMax_ae_eq hU'_ae L] with ω hω; rw [hω] :
    {ω | ε ≤ |sampleMax L (fun l ↦ U l ω) / Real.log (L : ℝ) - 1|} =ᵐ[μ]
      {ω | ε ≤ |sampleMax L (fun l ↦ U' l ω) / Real.log (L : ℝ) - 1|})]
  let hi : ℝ := (1 + δ / 2) * Real.log (L : ℝ)
  let lo : ℝ := (1 - δ) * Real.log (L : ℝ)
  have hsub : {ω | ε ≤ |sampleMax L (fun l ↦ U' l ω) / Real.log (L : ℝ) - 1|} ⊆
      (⋃ l ∈ Finset.range L, {ω | hi < U' l ω}) ∪ {ω | sampleMax L (fun l ↦ U' l ω) ≤ lo} :=
    fun ω hω ↦ by
      rcases le_abs.mp (le_trans hδ_le_ε hω) with hge | hle
      · left
        have hgt : hi < sampleMax L (fun l ↦ U' l ω) := by
          have := (le_div_iff₀ hlog_pos).mp (by linarith : 1 + δ ≤
            sampleMax L (fun l ↦ U' l ω) / Real.log (L : ℝ))
          dsimp only [hi]; nlinarith
        by_contra hnot
        simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists, not_lt] at hnot
        linarith [(sampleMax_le_iff hL_pos).mpr hnot]
      · right; rw [mem_ofPred_eq]; exact (div_le_iff₀ hlog_pos).mp (by linarith)
  have hle_union : μ.real {ω | ε ≤ |sampleMax L (fun l ↦ U' l ω) / Real.log (L : ℝ) - 1|} ≤
      (∑ l ∈ Finset.range L, μ.real {ω | hi < U' l ω}) +
        μ.real {ω | sampleMax L (fun l ↦ U' l ω) ≤ lo} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_biUnion_finset_le _ _) le_rfl))
  have hhi_nn : 0 ≤ hi := by dsimp only [hi]; positivity
  have hsum_eq : (∑ l ∈ Finset.range L, μ.real {ω | hi < U' l ω}) =
      Real.exp (-(δ / 2) * Real.log (L : ℝ)) := by
    have hterm : ∀ l : ℕ, μ.real {ω | hi < U' l ω} = Real.exp (-hi) := fun l ↦ by
      have hl_law : HasLaw (U' l) (expMeasure 1) μ := (hLaw l).congr (hU'_ae l).symm
      have hm : μ.real (U' l ⁻¹' Ioi hi) = (expMeasure 1).real (Ioi hi) := by
        rw [← hl_law.map_eq, Measure.real, Measure.real,
          Measure.map_apply (hU'_meas l) measurableSet_Ioi]
      rwa [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one hi,
        ite_eq_left_iff.mpr (fun h ↦ absurd hhi_nn h), one_mul] at hm
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [show Real.exp (-hi) = (L : ℝ)⁻¹ * Real.exp (-(δ / 2) * Real.log (L : ℝ)) by
      dsimp only [hi]; rw [show -((1 + δ / 2) * Real.log (L : ℝ)) =
        -Real.log (L : ℝ) + -(δ / 2) * Real.log (L : ℝ) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hL_pos)],
      ← mul_assoc, mul_inv_cancel₀ hL_ne, one_mul]
  have hlo_bound : μ.real {ω | sampleMax L (fun l ↦ U' l ω) ≤ lo} ≤
      Real.exp (-Real.exp (δ * Real.log (L : ℝ))) := by
    rw [measureReal_congr (by filter_upwards [sampleMax_ae_eq hU'_ae L] with ω hω; rw [hω] :
      {ω | sampleMax L (fun l ↦ U' l ω) ≤ lo} =ᵐ[μ] {ω | sampleMax L (fun l ↦ U l ω) ≤ lo})]
    have hlo : 0 ≤ lo := by dsimp only [lo]; nlinarith
    have hb := measureReal_sampleMax_le_exp_neg hIndep hLaw hL_pos hlo
    have hprod_lo : (L : ℝ) * Real.exp (-lo) = Real.exp (δ * Real.log (L : ℝ)) := by
      calc (L : ℝ) * Real.exp (-lo)
          = Real.exp (Real.log (L : ℝ)) * Real.exp (-((1 - δ) * Real.log (L : ℝ))) := by
            dsimp only [lo]; rw [Real.exp_log (Nat.cast_pos.mpr hL_pos)]
        _ = Real.exp (δ * Real.log (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    rwa [show -(L : ℝ) * Real.exp (-lo) = -Real.exp (δ * Real.log (L : ℝ)) by linarith] at hb
  linarith

private theorem ergodicOpportunisticRate_nats_scaling {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : ℕ → Ω → ℂ} (hIndep : iIndepFun G μ)
    {β P σSq : ℝ} (hβ : 0 < β) (hP : 0 < P) (hσ : 0 < σSq)
    (hG : ∀ n : ℕ, HasLaw (G n) (InformationTheory.complexGaussian1D 0 β) μ) :
    Tendsto (fun L : ℕ ↦
      (∫ ω, Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) ∂μ) -
        Real.log (Real.log (L : ℝ) * β * P / σSq)) atTop (𝓝 0) := by
  let a : ℝ := β * P / σSq
  have ha : 0 < a := by positivity
  let U : ℕ → Ω → ℝ := fun n ω ↦ ‖G n ω‖ ^ 2 / β
  have hU_law : ∀ n : ℕ, HasLaw (U n) (expMeasure 1) μ :=
    fun n ↦ hasLaw_norm_sq_div_complexGaussian1D hβ (hG n)
  have hU_indep : iIndepFun U μ :=
    hIndep.comp (fun _ z ↦ ‖z‖ ^ 2 / β) (fun _ ↦ (measurable_norm.pow_const 2).div_const β)
  let U' : ℕ → Ω → ℝ := fun n ↦ (hU_law n).aemeasurable.mk (U n)
  have hU'_meas : ∀ n : ℕ, Measurable (U' n) := fun n ↦ (hU_law n).aemeasurable.measurable_mk
  have hU'_ae : ∀ n : ℕ, U n =ᵐ[μ] U' n := fun n ↦ (hU_law n).aemeasurable.ae_eq_mk
  have hupper_tend : Tendsto (fun L : ℕ ↦ (1 + a) / (a * Real.log (L : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop ha tendsto_log_natCast_atTop)
  have hlower_tend : Tendsto (fun L : ℕ ↦
      Real.log (1 - Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ)) -
        (L : ℝ)⁻¹ * (Real.log a + Real.log (Real.log (L : ℝ)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = Real.log (1 - 0) - 0 by simp]
    refine Filter.Tendsto.sub ((Real.continuousAt_log (by norm_num)).tendsto.comp
      (tendsto_const_nhds.sub (tendsto_log_div_self_atTop.comp tendsto_log_natCast_atTop))) ?_
    have h1 : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * Real.log a) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log a)
    have h2 : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * Real.log (Real.log (L : ℝ))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_log_div_self_atTop.comp tendsto_natCast_atTop_atTop) ?_ ?_
      · filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1] with L hlog
        exact mul_nonneg (by positivity) (Real.log_nonneg hlog)
      · filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop 1] with L hlog
        have hle : Real.log (Real.log (L : ℝ)) ≤ Real.log (L : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
          (show (L : ℝ)⁻¹ * Real.log (L : ℝ) = Real.log (L : ℝ) / (L : ℝ) by ring)
    simpa [mul_add] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tend hupper_tend ?_ ?_
  · filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop (max 2 (2 / a))] with L hlogL
    have hlog2 : 2 < Real.log (L : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogL
    have hloga : 2 / a < Real.log (L : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogL
    let y : ℝ := Real.log (L : ℝ); let s : ℝ := y - Real.log y
    have hy_pos : 0 < y := by dsimp only [y]; linarith
    have hL_pos : 0 < L := nat_pos_of_log_pos hy_pos
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    have hs_ge_half : y / 2 ≤ s := by dsimp only [s]; linarith [log_le_half_self hy_pos]
    have hs_pos : 0 < s := by linarith
    have has_ge_one : 1 ≤ a * s := by
      have := (div_lt_iff₀ ha).mp hloga; dsimp only [y] at hs_ge_half; nlinarith
    have hs_le_y : s ≤ y := by
      dsimp only [s]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ y)]
    let B' : Set Ω := {ω | sampleMax L (fun l ↦ U' l ω) ≤ s}; let A' : Set Ω := B'ᶜ
    have hB'_meas : MeasurableSet B' :=
      measurableSet_le (measurable_sampleMax L fun l _ ↦ hU'_meas l) measurable_const
    have hA'_meas : MeasurableSet A' := hB'_meas.compl
    have hB_le : μ.real B' ≤ (L : ℝ)⁻¹ := by
      rw [measureReal_congr (by
        filter_upwards [sampleMax_ae_eq hU'_ae L] with ω hω
        change (sampleMax L (fun l ↦ U' l ω) ≤ s) ↔ (sampleMax L (fun l ↦ U l ω) ≤ s)
        rw [hω] :
          B' =ᵐ[μ] {ω | sampleMax L (fun l ↦ U l ω) ≤ s})]
      have hb := measureReal_sampleMax_le_exp_neg hU_indep hU_law hL_pos hs_pos.le
      have hexp_s : -(L : ℝ) * Real.exp (-s) = -Real.log (L : ℝ) := by
        have hes : Real.exp (-s) = y / (L : ℝ) := by
          dsimp only [s]; rw [show -(y - Real.log y) = Real.log y - y by ring,
            Real.exp_sub, Real.exp_log hy_pos, Real.exp_log (Nat.cast_pos.mpr hL_pos)]
        rw [hes]; dsimp only [y]; field_simp [hL_ne]
      rwa [hexp_s, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hL_pos)] at hb
    have hA'_ge : 1 - (L : ℝ)⁻¹ ≤ μ.real A' := by
      linarith [show μ.real A' = 1 - μ.real B' by rw [measureReal_compl hB'_meas, probReal_univ]]
    have hint_rate := integrable_log_maxChannelNormSq (G := fun l : Fin L ↦ G l)
      (fun l ↦ (hG l).aemeasurable)
      (fun l ↦ integrable_norm_sq_of_hasLaw_complexGaussian1D (hG l)) hP.le hσ
    have hae_lower : A'.indicator (fun _ ↦ Real.log (a * s)) ≤ᵐ[μ]
        fun ω ↦ Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) := by
      filter_upwards [sampleMax_ae_eq hU'_ae L, hU'_ae 0] with ω hω h0_eq
      have hu : (fun l ↦ ‖G l ω‖ ^ 2) = fun l ↦ β * U l ω := by
        ext l; dsimp only [U]; field_simp [hβ.ne']
      rw [maxChannelNormSq_eq_sampleMax L (fun l ↦ G l ω), hu, sampleMax_const_mul hβ.le, hω,
        show P * (β * sampleMax L (fun l ↦ U' l ω)) / σSq = a * sampleMax L (fun l ↦ U' l ω) by
          dsimp only [a]; ring]
      by_cases hmem : ω ∈ A'
      · rw [indicator_of_mem hmem]
        have hgt : s < sampleMax L (fun l ↦ U' l ω) :=
          not_le.mp (by simpa [A', B'] using hmem)
        exact Real.log_le_log (by positivity) (by nlinarith)
      · rw [indicator_of_notMem hmem]
        have hU0_nn : 0 ≤ U' 0 ω := by rw [← h0_eq]; dsimp only [U]; positivity
        have hM_nn := le_trans hU0_nn (le_sampleMax hL_pos (fun l ↦ U' l ω))
        exact Real.log_nonneg (by nlinarith)
    have hint_ge : (1 - (L : ℝ)⁻¹) * Real.log (a * s) ≤
        ∫ ω, Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) ∂μ := by
      calc (1 - (L : ℝ)⁻¹) * Real.log (a * s)
          ≤ μ.real A' * Real.log (a * s) :=
            mul_le_mul_of_nonneg_right hA'_ge (Real.log_nonneg has_ge_one)
        _ = ∫ ω, A'.indicator (fun _ ↦ Real.log (a * s)) ω ∂μ := by
            rw [integral_indicator hA'_meas, setIntegral_const, smul_eq_mul]
        _ ≤ ∫ ω, Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) ∂μ :=
            integral_mono_ae ((integrable_const _).indicator hA'_meas) hint_rate hae_lower
    have htarget_eq : Real.log (Real.log (L : ℝ) * β * P / σSq) = Real.log (a * y) := by
      dsimp only [a, y]; congr 1; ring
    have hdiff_id : (1 - (L : ℝ)⁻¹) * Real.log (a * s) - Real.log (a * y) =
        Real.log (1 - Real.log y / y) - (L : ℝ)⁻¹ * Real.log (a * s) := by
      have hlog_sub : Real.log (a * s) - Real.log (a * y) = Real.log (1 - Real.log y / y) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; dsimp only [s]; field_simp [ha.ne', hy_pos.ne']
      linarith
    have hpen : (L : ℝ)⁻¹ * Real.log (a * s) ≤ (L : ℝ)⁻¹ * (Real.log a + Real.log y) :=
      mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hs_le_y ha.le)).trans_eq
          (Real.log_mul ha.ne' hy_pos.ne')) (by positivity)
    rw [htarget_eq]; dsimp only [y] at hdiff_id hpen ⊢; linarith
  · filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop 0] with L hy_pos
    have hL_pos : 0 < L := nat_pos_of_log_pos hy_pos
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    let y : ℝ := Real.log (L : ℝ)
    have htarget_eq : Real.log (Real.log (L : ℝ) * β * P / σSq) = Real.log (a * y) := by
      dsimp only [a, y]; congr 1; ring
    have hint_rate := integrable_log_maxChannelNormSq (G := fun l : Fin L ↦ G l)
      (fun l ↦ (hG l).aemeasurable)
      (fun l ↦ integrable_norm_sq_of_hasLaw_complexGaussian1D (hG l)) hP.le hσ
    have hint_term : ∀ l ∈ Finset.range L, Integrable (fun ω ↦ max 0 (U l ω - y)) μ := fun l _ ↦ by
      have hint_exp := integrable_max_zero_sub_expMeasure_one y
      rwa [← (hU_law l).map_eq,
        integrable_map_measure hint_exp.aestronglyMeasurable (hU_law l).aemeasurable] at hint_exp
    have hint_sum := integrable_finsetSum (Finset.range L) hint_term
    have hint_lin : Integrable (fun ω ↦ 1 + a * (y + ∑ l ∈ Finset.range L, max 0 (U l ω - y))) μ :=
      (integrable_const (1 : ℝ)).add (((integrable_const y).add hint_sum).const_mul a)
    have hpt : ∀ ω : Ω,
        Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) - Real.log (a * y) ≤
          (1 + a * (y + ∑ l ∈ Finset.range L, max 0 (U l ω - y))) / (a * y) - 1 := fun ω ↦ by
      have hu : (fun l ↦ ‖G l ω‖ ^ 2) = fun l ↦ β * U l ω := by
        ext l; dsimp only [U]; field_simp [hβ.ne']
      have hM_eq : P * maxChannelNormSq L (fun l ↦ G l ω) / σSq =
          a * sampleMax L (fun l ↦ U l ω) := by
        rw [maxChannelNormSq_eq_sampleMax L (fun l ↦ G l ω), hu, sampleMax_const_mul hβ.le]
        dsimp only [a]; ring
      have hM_le : sampleMax L (fun l ↦ U l ω) ≤ y + ∑ l ∈ Finset.range L, max 0 (U l ω - y) :=
        (sampleMax_le_iff hL_pos).mpr fun l hl ↦ by
          have hsum := Finset.single_le_sum (fun i _ ↦ le_max_left (0 : ℝ) (U i ω - y))
            (Finset.mem_range.mpr hl)
          linarith [le_max_right (0 : ℝ) (U l ω - y)]
      have hM_nn : 0 ≤ sampleMax L (fun l ↦ U l ω) :=
        le_trans (by dsimp only [U]; positivity) (le_sampleMax hL_pos (fun l ↦ U l ω))
      rw [hM_eq, ← Real.log_div (by positivity) (by positivity)]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans
        (sub_le_sub_right (div_le_div_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_left hM_le ha.le]) (by positivity)) 1)
    have hint_diff : (∫ ω, Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) ∂μ) -
        Real.log (a * y) = ∫ ω,
          (Real.log (1 + P * maxChannelNormSq L (fun l ↦ G l ω) / σSq) - Real.log (a * y)) ∂μ := by
      rw [integral_sub hint_rate (integrable_const _), integral_const, probReal_univ, one_smul]
    have hsum_int : ∫ ω, (∑ l ∈ Finset.range L, max 0 (U l ω - y)) ∂μ = 1 := by
      rw [integral_finsetSum (Finset.range L) hint_term]
      have hterm_eq : ∀ l : ℕ, ∫ ω, max 0 (U l ω - y) ∂μ = (L : ℝ)⁻¹ := fun l ↦ by
        have hm := integral_map (f := fun x : ℝ ↦ max 0 (x - y)) (hU_law l).aemeasurable
          (measurable_const.max (measurable_sub_const y)).aestronglyMeasurable
        change ∫ x, max 0 (x - y) ∂(μ.map (U l)) = ∫ ω, max 0 (U l ω - y) ∂μ at hm
        rw [(hU_law l).map_eq, integral_max_zero_sub_expMeasure_one hy_pos.le] at hm
        rw [← hm, show -y = -Real.log (L : ℝ) from rfl,
          Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hL_pos)]
      simp_rw [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hL_ne]
    have hdom_eval :
        ∫ ω, ((1 + a * (y + ∑ l ∈ Finset.range L, max 0 (U l ω - y))) / (a * y) - 1) ∂μ =
          (1 + a) / (a * y) := by
      have hlin_eval :
          ∫ ω, (1 + a * (y + ∑ l ∈ Finset.range L, max 0 (U l ω - y))) ∂μ = 1 + a * (y + 1) := by
        rw [show (fun ω ↦ 1 + a * (y + ∑ l ∈ Finset.range L, max 0 (U l ω - y))) =
            fun ω ↦ (1 + a * y) + a * ∑ l ∈ Finset.range L, max 0 (U l ω - y) by ext ω; ring,
          integral_add (integrable_const _) (hint_sum.const_mul a), integral_const, probReal_univ,
          one_smul, integral_const_mul, hsum_int]; ring
      rw [integral_sub (hint_lin.div_const (a * y)) (integrable_const 1), integral_div,
        hlin_eval, integral_const, probReal_univ, one_smul,
        div_sub_one (mul_ne_zero ha.ne' hy_pos.ne')]; congr 1; ring
    rw [htarget_eq, hint_diff]
    exact (integral_mono (hint_rate.sub (integrable_const _))
      ((hint_lin.div_const (a * y)).sub (integrable_const 1)) hpt).trans_eq hdom_eval

/-- Asymptotic opportunistic RIS beamforming scaling law: for an i.i.d. sequence `G : ℕ → Ω → ℂ`
with marginal law `complexGaussian1D 0 β` (`0 < β`, `0 < P`, `0 < σSq`), the ergodic opportunistic
information rate in bits per channel use satisfies
`ergodicOpportunisticRate μ L (fun l ↦ G l) P σSq - Real.logb 2 (Real.log L * β * P / σSq) → 0`
as `L → ∞`. -/
theorem theorem4_ergodicOpportunisticRate_scaling {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : ℕ → Ω → ℂ} (hIndep : iIndepFun G μ)
    {β P σSq : ℝ} (hβ : 0 < β) (hP : 0 < P) (hσ : 0 < σSq)
    (hG : ∀ n : ℕ, HasLaw (G n) (InformationTheory.complexGaussian1D 0 β) μ) :
    Tendsto (fun L : ℕ ↦
      ergodicOpportunisticRate μ L (fun l ↦ G l) P σSq -
        Real.logb 2 (Real.log (L : ℝ) * β * P / σSq)) atTop (𝓝 0) := by
  have hdiv := (ergodicOpportunisticRate_nats_scaling hIndep hβ hP hσ hG).div_const (Real.log 2)
  rw [zero_div] at hdiv
  refine hdiv.congr fun L ↦ ?_
  rw [ergodicOpportunisticRate_def, Real.logb, sub_div, ← integral_div]; rfl

/-- Equivalent `Finset.sup'` supremum formulation of `theorem4_ergodicOpportunisticRate_scaling`
over nonempty index sets `Fin (L + 1)`. -/
theorem theorem4_ergodicOpportunisticRate_sup'_scaling {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : ℕ → Ω → ℂ} (hIndep : iIndepFun G μ)
    {β P σSq : ℝ} (hβ : 0 < β) (hP : 0 < P) (hσ : 0 < σSq)
    (hG : ∀ n : ℕ, HasLaw (G n) (InformationTheory.complexGaussian1D 0 β) μ) :
    Tendsto (fun L : ℕ ↦
      have : Nonempty (Fin (L + 1)) := inferInstance
      (∫ ω, Real.logb 2 (1 + P * Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin (L + 1) ↦ ‖G l ω‖ ^ 2) / σSq) ∂μ) -
        Real.logb 2 (Real.log ((L + 1 : ℕ) : ℝ) * β * P / σSq)) atTop (𝓝 0) := by
  refine ((theorem4_ergodicOpportunisticRate_scaling hIndep hβ hP hσ hG).comp
    (tendsto_add_atTop_nat 1)).congr fun L ↦ ?_
  dsimp only [Function.comp_def]; rw [ergodicOpportunisticRate_def]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [maxChannelNormSq_eq_sup' (Nat.succ_pos L) (fun l : Fin (L + 1) ↦ G l ω)]

/-- Specialization of the opportunistic beamforming scaling law to the aggregate RIS channel
variance `rhoAB βab βar βrb (frobeniusNormSq R) = βab + βar * βrb * frobeniusNormSq R`. -/
theorem theorem4_ergodicRate_ris_scaling {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} {βab βar βrb P σSq : ℝ}
    (hρ : 0 < rhoAB βab βar βrb (frobeniusNormSq R)) (hP : 0 < P) (hσ : 0 < σSq)
    {G : ℕ → Ω → ℂ} (hIndep : iIndepFun G μ)
    (hG : ∀ n : ℕ, HasLaw (G n)
      (InformationTheory.complexGaussian1D 0 (rhoAB βab βar βrb (frobeniusNormSq R))) μ) :
    Tendsto (fun L : ℕ ↦
      ergodicOpportunisticRate μ L (fun l ↦ G l) P σSq -
        Real.logb 2 (Real.log (L : ℝ) * (βab + βar * βrb * frobeniusNormSq R) * P / σSq))
      atTop (𝓝 0) := by
  simpa [rhoAB_def] using theorem4_ergodicOpportunisticRate_scaling hIndep hρ hP hσ hG

end ScalingLaw

/-! ### Benchmarks: Optimal RIS Phase Alignment, Direct Channel, and Keyless Wiretap Rate -/

section Benchmarks

/-- Optimal elementwise RIS phase-shift vector under perfect CSI that coherently aligns all `N`
reflected paths with the direct Alice–Bob link `h_ab`. -/
noncomputable def optimalRISPhase {N : ℕ} (h_ab : ℂ) (h_ar h_rb : Fin N → ℂ) : Fin N → ℝ :=
  fun n ↦ (h_ar n).arg - (h_rb n).arg + h_ab.arg

/-- Definitional unfolding of `optimalRISPhase`. -/
theorem optimalRISPhase_def {N : ℕ} (h_ab : ℂ) (h_ar h_rb : Fin N → ℂ) :
    optimalRISPhase h_ab h_ar h_rb = fun n ↦ (h_ar n).arg - (h_rb n).arg + h_ab.arg := by rfl

/-- Entrywise evaluation of `optimalRISPhase`. -/
@[simp, grind =]
theorem optimalRISPhase_apply {N : ℕ} (h_ab : ℂ) (h_ar h_rb : Fin N → ℂ) (n : Fin N) :
    optimalRISPhase h_ab h_ar h_rb n = (h_ar n).arg - (h_rb n).arg + h_ab.arg := by rfl

/-- Borel measurability of `optimalRISPhase` on `ℂ × (Fin N → ℂ) × (Fin N → ℂ)`. -/
theorem measurable_optimalRISPhase (N : ℕ) :
    Measurable fun p : ℂ × (Fin N → ℂ) × (Fin N → ℂ) ↦ optimalRISPhase p.1 p.2.1 p.2.2 :=
  measurable_pi_iff.mpr fun n ↦
    ((Complex.measurable_arg.comp ((measurable_pi_apply n).comp measurable_snd.fst)).sub
      (Complex.measurable_arg.comp ((measurable_pi_apply n).comp measurable_snd.snd))).add
      (Complex.measurable_arg.comp measurable_fst)

/-- Coherent magnitude identity for `optimalRISPhase`: for all complex gains `h_ab` and vectors
`h_ar, h_rb` (including zeros), `optimalRISPhase` achieves the full sum of path magnitudes. -/
theorem norm_aggregateChannel_optimalRISPhase {N : ℕ} (h_ab : ℂ) (h_ar h_rb : Fin N → ℂ) :
    ‖aggregateChannel h_ab h_ar h_rb (optimalRISPhase h_ab h_ar h_rb)‖ =
      ‖h_ab‖ + ∑ n : Fin N, ‖h_ar n‖ * ‖h_rb n‖ := by
  let u : ℂ := Complex.exp ((h_ab.arg : ℂ) * Complex.I)
  have hterm : ∀ n : Fin N,
      star (h_ar n) * Complex.exp ((optimalRISPhase h_ab h_ar h_rb n : ℂ) * Complex.I) *
        h_rb n = ((‖h_ar n‖ * ‖h_rb n‖ : ℝ) : ℂ) * u := fun n ↦ by
    have har : star (h_ar n) =
        (‖h_ar n‖ : ℂ) * Complex.exp ((-((h_ar n).arg) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (h_ar n)]
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
    conv_lhs => rw [har, (Complex.norm_mul_exp_arg_mul_I (h_rb n)).symm, optimalRISPhase_apply]
    have hexp : Complex.exp ((-((h_ar n).arg) : ℂ) * Complex.I) *
        Complex.exp ((((h_ar n).arg - (h_rb n).arg + h_ab.arg : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((h_rb n).arg : ℂ) * Complex.I) = u := by
      dsimp only [u]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [show (‖h_ar n‖ : ℂ) * Complex.exp ((-((h_ar n).arg) : ℂ) * Complex.I) *
          Complex.exp ((((h_ar n).arg - (h_rb n).arg + h_ab.arg : ℝ) : ℂ) * Complex.I) *
          ((‖h_rb n‖ : ℂ) * Complex.exp (((h_rb n).arg : ℂ) * Complex.I)) =
        ((‖h_ar n‖ : ℂ) * (‖h_rb n‖ : ℂ)) *
          (Complex.exp ((-((h_ar n).arg) : ℂ) * Complex.I) *
            Complex.exp ((((h_ar n).arg - (h_rb n).arg + h_ab.arg : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((h_rb n).arg : ℂ) * Complex.I)) by ring, hexp, Complex.ofReal_mul]
  have hagg : aggregateChannel h_ab h_ar h_rb (optimalRISPhase h_ab h_ar h_rb) =
      ((‖h_ab‖ + ∑ n : Fin N, ‖h_ar n‖ * ‖h_rb n‖ : ℝ) : ℂ) * u := by
    rw [aggregateChannel_eq_sum]; simp_rw [hterm]
    conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I h_ab).symm]
    rw [← Finset.sum_mul, ← add_mul]; push_cast; rfl
  rw [hagg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity))]

/-- Triangle-inequality optimality of `optimalRISPhase`: every RIS phase vector `θ` yields an
aggregate channel gain magnitude at most that of `optimalRISPhase`. -/
theorem norm_aggregateChannel_le_optimalRISPhase {N : ℕ} (h_ab : ℂ) (h_ar h_rb : Fin N → ℂ)
    (θ : Fin N → ℝ) : ‖aggregateChannel h_ab h_ar h_rb θ‖ ≤
      ‖aggregateChannel h_ab h_ar h_rb (optimalRISPhase h_ab h_ar h_rb)‖ := by
  rw [norm_aggregateChannel_optimalRISPhase, aggregateChannel_eq_sum]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans_eq ?_)
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Optimal perfect-CSI RIS benchmark ergodic information rate `R_I^*` in bits per channel use. -/
noncomputable def optimalRISErgodicRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (h_ab : Ω → ℂ) (h_ar h_rb : Ω → Fin N → ℂ) (P σSq : ℝ) : ℝ :=
  ∫ ω, Real.logb 2 (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω)
    (optimalRISPhase (h_ab ω) (h_ar ω) (h_rb ω))‖ ^ 2 / σSq) ∂μ

/-- Definitional unfolding of `optimalRISErgodicRate`. -/
theorem optimalRISErgodicRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (h_ab : Ω → ℂ) (h_ar h_rb : Ω → Fin N → ℂ) (P σSq : ℝ) :
    optimalRISErgodicRate μ h_ab h_ar h_rb P σSq =
      ∫ ω, Real.logb 2 (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω)
        (optimalRISPhase (h_ab ω) (h_ar ω) (h_rb ω))‖ ^ 2 / σSq) ∂μ := by rfl

/-- Closed-form magnitude-sum representation of the ergodic information rate under optimal RIS
phase alignment. -/
theorem corollary7_optimalRISRate_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (h_ab : Ω → ℂ) (h_ar h_rb : Ω → Fin N → ℂ) (P σSq : ℝ) :
    (∫ ω, Real.logb 2 (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω)
        (optimalRISPhase (h_ab ω) (h_ar ω) (h_rb ω))‖ ^ 2 / σSq) ∂μ) =
      ∫ ω, Real.logb 2 (1 + P *
        (‖h_ab ω‖ + ∑ n : Fin N, ‖star (h_ar ω n)‖ * ‖h_rb ω n‖) ^ 2 / σSq) ∂μ := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [norm_aggregateChannel_optimalRISPhase]; simp only [norm_star])

private theorem integrable_aggregateChannel_rate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {h_ab : Ω → ℂ} {h_ar h_rb : Ω → Fin N → ℂ} {θ : Ω → Fin N → ℝ}
    (hab_meas : AEMeasurable h_ab μ) (har_meas : AEMeasurable h_ar μ)
    (hrb_meas : AEMeasurable h_rb μ) (hθ_meas : AEMeasurable θ μ)
    (hab_int : Integrable (fun ω ↦ ‖h_ab ω‖ ^ 2) μ)
    (har_int : ∀ n : Fin N, Integrable (fun ω ↦ ‖h_ar ω n‖ ^ 2) μ)
    (hrb_int : ∀ n : Fin N, Integrable (fun ω ↦ ‖h_rb ω n‖ ^ 2) μ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    Integrable (fun ω ↦
      Real.logb 2 (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)‖ ^ 2 / σSq)) μ := by
  suffices hlog : Integrable (fun ω ↦
      Real.log (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)‖ ^ 2 / σSq)) μ by
    simpa only [Real.logb] using hlog.div_const (Real.log 2)
  let c : ℝ := P / σSq
  have hc : 0 ≤ c := div_nonneg hP hσ.le
  have hagg_meas : AEMeasurable
      (fun ω ↦ aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)) μ := by
    rw [show (fun ω ↦ aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)) = fun ω ↦ h_ab ω +
      ∑ n : Fin N, star (h_ar ω n) * Complex.exp ((θ ω n : ℂ) * Complex.I) * h_rb ω n
      from funext fun ω ↦ aggregateChannel_eq_sum _ _ _ _]
    refine hab_meas.add (Finset.aemeasurable_fun_sum Finset.univ fun n _ ↦ ?_)
    have har_n := continuous_star.measurable.comp_aemeasurable
      ((measurable_pi_apply n).comp_aemeasurable har_meas)
    have hθ_n : AEMeasurable (fun ω ↦ Complex.exp ((θ ω n : ℂ) * Complex.I)) μ :=
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).measurable.comp_aemeasurable
        ((measurable_pi_apply n).comp_aemeasurable hθ_meas)
    exact (har_n.mul hθ_n).mul ((measurable_pi_apply n).comp_aemeasurable hrb_meas)
  have hf_meas : AEStronglyMeasurable (fun ω ↦
      Real.log (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)‖ ^ 2 / σSq)) μ :=
    (Real.measurable_log.comp_aemeasurable (aemeasurable_const.add
      (((measurable_norm.pow_const 2).comp_aemeasurable hagg_meas |>.const_mul P).div_const
        σSq))).aestronglyMeasurable
  refine ((((hab_int.add (integrable_const 1)).div_const 2).add
      (integrable_finsetSum Finset.univ fun n _ ↦
        ((har_int n).add (hrb_int n)).div_const 2)).const_mul (2 * Real.sqrt c)).mono' hf_meas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  let g : ℂ := aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)
  let S : ℝ := ‖h_ab ω‖ + ∑ n : Fin N, ‖h_ar ω n‖ * ‖h_rb ω n‖
  have hg_le_S : ‖g‖ ≤ S := by
    have h := norm_aggregateChannel_le_optimalRISPhase (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)
    rwa [norm_aggregateChannel_optimalRISPhase] at h
  have hS_nn : 0 ≤ S := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hnn_log : 0 ≤ Real.log (1 + P * ‖g‖ ^ 2 / σSq) :=
    Real.log_nonneg (by linarith [div_nonneg (mul_nonneg hP (sq_nonneg ‖g‖)) hσ.le])
  change ‖Real.log (1 + P * ‖g‖ ^ 2 / σSq)‖ ≤ 2 * Real.sqrt c *
    ((‖h_ab ω‖ ^ 2 + 1) / 2 + ∑ n : Fin N, (‖h_ar ω n‖ ^ 2 + ‖h_rb ω n‖ ^ 2) / 2)
  rw [Real.norm_of_nonneg hnn_log]
  have hsq_bound : 1 + P * ‖g‖ ^ 2 / σSq ≤ (1 + Real.sqrt c * S) ^ 2 := by
    have hc_eq : P * ‖g‖ ^ 2 / σSq = c * ‖g‖ ^ 2 := by dsimp only [c]; ring
    have hcsq : (Real.sqrt c * S) ^ 2 = c * S ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]
    nlinarith [show 0 ≤ 2 * (Real.sqrt c * S) by positivity,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg g) hg_le_S 2) hc]
  have hlog_sq : Real.log (1 + P * ‖g‖ ^ 2 / σSq) ≤ 2 * Real.sqrt c * S :=
    (Real.log_le_log (by positivity) hsq_bound).trans
      ((by rw [Real.log_pow]; ring : Real.log ((1 + Real.sqrt c * S) ^ 2) =
        2 * Real.log (1 + Real.sqrt c * S)).trans_le
        ((mul_le_mul_of_nonneg_left (log_one_add_le_self (by positivity)) (by norm_num)).trans_eq
          (by ring)))
  have hS_amgm : S ≤ (‖h_ab ω‖ ^ 2 + 1) / 2 +
      ∑ n : Fin N, (‖h_ar ω n‖ ^ 2 + ‖h_rb ω n‖ ^ 2) / 2 := by
    have h0 : ‖h_ab ω‖ ≤ (‖h_ab ω‖ ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (‖h_ab ω‖ - 1)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun n : Fin N ↦ fun _ ↦
      (by nlinarith [sq_nonneg (‖h_ar ω n‖ - ‖h_rb ω n‖)] :
        ‖h_ar ω n‖ * ‖h_rb ω n‖ ≤ (‖h_ar ω n‖ ^ 2 + ‖h_rb ω n‖ ^ 2) / 2)
    dsimp only [S]; linarith
  exact hlog_sq.trans (mul_le_mul_of_nonneg_left hS_amgm (by positivity))

/-- `optimalRISErgodicRate` upper-bounds the ergodic information rate achieved by any
`AEMeasurable` RIS phase-shift policy `θ : Ω → Fin N → ℝ` (`0 ≤ P`, `0 < σSq`). -/
theorem corollary7_rate_le_optimalRISRate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {h_ab : Ω → ℂ} {h_ar h_rb : Ω → Fin N → ℂ} {θ : Ω → Fin N → ℝ}
    (hab_meas : AEMeasurable h_ab μ) (har_meas : AEMeasurable h_ar μ)
    (hrb_meas : AEMeasurable h_rb μ) (hθ_meas : AEMeasurable θ μ)
    (hab_int : Integrable (fun ω ↦ ‖h_ab ω‖ ^ 2) μ)
    (har_int : ∀ n : Fin N, Integrable (fun ω ↦ ‖h_ar ω n‖ ^ 2) μ)
    (hrb_int : ∀ n : Fin N, Integrable (fun ω ↦ ‖h_rb ω n‖ ^ 2) μ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    (∫ ω, Real.logb 2 (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)‖ ^ 2 / σSq)
      ∂μ) ≤ optimalRISErgodicRate μ h_ab h_ar h_rb P σSq := by
  have hopt_meas := (measurable_optimalRISPhase N).comp_aemeasurable
    (hab_meas.prodMk (har_meas.prodMk hrb_meas))
  rw [optimalRISErgodicRate_def]
  refine integral_mono
    (integrable_aggregateChannel_rate hab_meas har_meas hrb_meas hθ_meas
      hab_int har_int hrb_int hP hσ)
    (integrable_aggregateChannel_rate hab_meas har_meas hrb_meas hopt_meas
      hab_int har_int hrb_int hP hσ) fun ω ↦ ?_
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_aggregateChannel_le_optimalRISPhase (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)) 2
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (by linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hP) hσ.le])

/-- Benchmark secrecy rate `R_S^*` combining `RkBar` with `optimalRISErgodicRate`. -/
noncomputable def optimalSecrecyRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (T Tk RkBar : ℝ) (h_ab : Ω → ℂ) (h_ar h_rb : Ω → Fin N → ℂ) (P σSq : ℝ) : ℝ :=
  secrecyRate T Tk RkBar (optimalRISErgodicRate μ h_ab h_ar h_rb P σSq)

/-- Definitional unfolding of `optimalSecrecyRate`. -/
theorem optimalSecrecyRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (T Tk RkBar : ℝ) (h_ab : Ω → ℂ) (h_ar h_rb : Ω → Fin N → ℂ) (P σSq : ℝ) :
    optimalSecrecyRate μ T Tk RkBar h_ab h_ar h_rb P σSq =
      secrecyRate T Tk RkBar (optimalRISErgodicRate μ h_ab h_ar h_rb P σSq) := by rfl

/-- `optimalSecrecyRate` upper-bounds `secrecyRate` under any `AEMeasurable` RIS phase policy `θ`
when `Tk ≤ T` and `0 < T`. -/
theorem secrecyRate_le_optimalSecrecyRate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {T Tk : ℝ} (hTkT : Tk ≤ T) (hT : 0 < T) (RkBar : ℝ)
    {h_ab : Ω → ℂ} {h_ar h_rb : Ω → Fin N → ℂ} {θ : Ω → Fin N → ℝ}
    (hab_meas : AEMeasurable h_ab μ) (har_meas : AEMeasurable h_ar μ)
    (hrb_meas : AEMeasurable h_rb μ) (hθ_meas : AEMeasurable θ μ)
    (hab_int : Integrable (fun ω ↦ ‖h_ab ω‖ ^ 2) μ)
    (har_int : ∀ n : Fin N, Integrable (fun ω ↦ ‖h_ar ω n‖ ^ 2) μ)
    (hrb_int : ∀ n : Fin N, Integrable (fun ω ↦ ‖h_rb ω n‖ ^ 2) μ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    secrecyRate T Tk RkBar
        (∫ ω, Real.logb 2 (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)‖ ^ 2 / σSq)
          ∂μ) ≤ optimalSecrecyRate μ T Tk RkBar h_ab h_ar h_rb P σSq := by
  rw [optimalSecrecyRate_def, secrecyRate_def, secrecyRate_def]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (corollary7_rate_le_optimalRISRate hab_meas har_meas hrb_meas hθ_meas
      hab_int har_int hrb_int hP hσ) (div_nonneg (sub_nonneg.mpr hTkT) hT.le))

/-- Direct-channel-only ergodic information rate `∫ ω, log₂(1 + ‖h_ab ω‖² P / σ²) ∂μ` (in bits). -/
noncomputable def directErgodicRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab : Ω → ℂ) (P σSq : ℝ) : ℝ :=
  ∫ ω, Real.logb 2 (1 + ‖h_ab ω‖ ^ 2 * P / σSq) ∂μ

/-- Definitional unfolding of `directErgodicRate`. -/
theorem directErgodicRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab : Ω → ℂ) (P σSq : ℝ) :
    directErgodicRate μ h_ab P σSq = ∫ ω, Real.logb 2 (1 + ‖h_ab ω‖ ^ 2 * P / σSq) ∂μ := by rfl

/-- `directErgodicRate` equals the expected complex AWGN capacity `complexAWGNCapacityBits`. -/
theorem directErgodicRate_eq_integral_capacity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab : Ω → ℂ) (P σSq : ℝ) : directErgodicRate μ h_ab P σSq =
      ∫ ω, InformationTheory.complexAWGNCapacityBits (h_ab ω) P σSq ∂μ := by
  rw [directErgodicRate_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [InformationTheory.complexAWGNCapacityBits_def, mul_comm]

/-- Nonnegativity of `directErgodicRate` for `0 ≤ P` and `0 ≤ σSq`. -/
theorem directErgodicRate_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab : Ω → ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    0 ≤ directErgodicRate μ h_ab P σSq := by
  rw [directErgodicRate_def]
  refine integral_nonneg fun ω ↦ Real.logb_nonneg (by norm_num) ?_
  linarith [div_nonneg (mul_nonneg (sq_nonneg ‖h_ab ω‖) hP) hσ]

/-- Integrability of the direct-channel rate integrand for `h_ab ~ complexGaussian1D 0 βab`
(`0 ≤ P`, `0 < σSq`). -/
theorem integrable_directErgodicRate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h_ab : Ω → ℂ} {βab : ℝ}
    (hLaw : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) μ)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    Integrable (fun ω ↦ Real.logb 2 (1 + ‖h_ab ω‖ ^ 2 * P / σSq)) μ := by
  refine (integrable_ergodicOpportunisticRate
    (L := 1) (G := fun _ ↦ h_ab) (fun _ ↦ hLaw) hP hσ).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [maxChannelNormSq_eq_sup' Nat.one_pos]; simp [mul_comm P]

/-- Specialization of the RIS ergodic information rate to the direct channel only (`N = 0` RIS
elements or vanishing RIS link `h_ar = 0`). -/
theorem corollary8_directChannelRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab : Ω → ℂ) (P σSq : ℝ) :
    (∀ (h_ar h_rb : Ω → Fin 0 → ℂ) (θ : Ω → Fin 0 → ℝ),
      (∫ ω, Real.logb 2 (1 + P * ‖aggregateChannel (h_ab ω) (h_ar ω) (h_rb ω) (θ ω)‖ ^ 2 / σSq)
        ∂μ) = directErgodicRate μ h_ab P σSq) ∧
    (∀ (N : ℕ) (h_rb : Ω → Fin N → ℂ) (θ : Ω → Fin N → ℝ),
      (∫ ω, Real.logb 2 (1 + P * ‖aggregateChannel (h_ab ω) 0 (h_rb ω) (θ ω)‖ ^ 2 / σSq) ∂μ) =
        directErgodicRate μ h_ab P σSq) := by
  refine ⟨fun h_ar h_rb θ ↦ ?_, fun N h_rb θ ↦ ?_⟩ <;>
  · rw [directErgodicRate_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [aggregateChannel_eq_sum]; simp [mul_comm P]

/-- Direct-channel effective secret key rate without RIS switching (`Ts = Tk`). -/
noncomputable def directNoSwitchingESKR (p₀ : ℝ) (Q : ℕ) (Tk : ℝ) : ℝ := effectiveSKR p₀ Q Tk

/-- Definitional unfolding of `directNoSwitchingESKR`. -/
theorem directNoSwitchingESKR_def (p₀ : ℝ) (Q : ℕ) (Tk : ℝ) :
    directNoSwitchingESKR p₀ Q Tk =
      (1 - Real.qaryEntropyBase 2 p₀) * Real.logb 2 (Q : ℝ) / (Tk / 2) :=
  effectiveSKR_def p₀ Q Tk

/-- Direct-channel key-based benchmark secrecy rate `R_S^{D1}` without an RIS. -/
noncomputable def directKeySecrecyRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T Tk p₀ : ℝ) (Q : ℕ) (h_ab : Ω → ℂ) (P σSq : ℝ) : ℝ :=
  secrecyRate T Tk (directNoSwitchingESKR p₀ Q Tk) (directErgodicRate μ h_ab P σSq)

/-- Definitional unfolding of `directKeySecrecyRate`. -/
theorem directKeySecrecyRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T Tk p₀ : ℝ) (Q : ℕ) (h_ab : Ω → ℂ) (P σSq : ℝ) :
    directKeySecrecyRate μ T Tk p₀ Q h_ab P σSq =
      secrecyRate T Tk (directNoSwitchingESKR p₀ Q Tk) (directErgodicRate μ h_ab P σSq) := by rfl

/-- Without RIS switching (`Ts = Tk ≠ 0`), `(Tk / (2 * T)) * directNoSwitchingESKR p₀ Q Tk`
simplifies to `(1 - H_b(p₀)) * log₂(Q) / T` (one key extraction per frame). -/
theorem directKeySecrecyRate_key_term_eq {T Tk : ℝ} (hTk : Tk ≠ 0) (p₀ : ℝ) (Q : ℕ) :
    Tk / (2 * T) * directNoSwitchingESKR p₀ Q Tk =
      (1 - Real.qaryEntropyBase 2 p₀) * Real.logb 2 (Q : ℝ) / T := by
  rw [directNoSwitchingESKR_def]
  by_cases hT : T = 0
  · subst hT; simp
  · field_simp [hTk, hT]

/-- Keyless direct-channel Wyner wiretap secrecy rate `R_S^{D2}` in bits per channel use, defined
as the positive part of the difference between Bob's and Eve's direct ergodic rates. -/
noncomputable def keylessWiretapSecrecyRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab h_ae : Ω → ℂ) (P σSq : ℝ) : ℝ :=
  max 0 (directErgodicRate μ h_ab P σSq - directErgodicRate μ h_ae P σSq)

/-- Definitional unfolding of `keylessWiretapSecrecyRate` in terms of `directErgodicRate`. -/
theorem keylessWiretapSecrecyRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab h_ae : Ω → ℂ) (P σSq : ℝ) : keylessWiretapSecrecyRate μ h_ab h_ae P σSq =
      max 0 (directErgodicRate μ h_ab P σSq - directErgodicRate μ h_ae P σSq) := by rfl

/-- Integral representation of `keylessWiretapSecrecyRate`. -/
theorem keylessWiretapSecrecyRate_eq_max_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab h_ae : Ω → ℂ) (P σSq : ℝ) : keylessWiretapSecrecyRate μ h_ab h_ae P σSq =
      max 0 ((∫ ω, Real.logb 2 (1 + ‖h_ab ω‖ ^ 2 * P / σSq) ∂μ) -
        (∫ ω, Real.logb 2 (1 + ‖h_ae ω‖ ^ 2 * P / σSq) ∂μ)) := by rfl

/-- Nonnegativity of `keylessWiretapSecrecyRate`. -/
theorem keylessWiretapSecrecyRate_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h_ab h_ae : Ω → ℂ) (P σSq : ℝ) :
    0 ≤ keylessWiretapSecrecyRate μ h_ab h_ae P σSq := le_max_left 0 _

/-- Under Gaussian input signaling `complexGaussian1D 0 P` (`0 ≤ P`, `0 < σSq`), the positive part
of the difference of expected per-state mutual informations in bits across the complex AWGN main
and wiretap kernels equals `keylessWiretapSecrecyRate`. -/
theorem lemma3_keylessWiretapSecrecyRate_eq_mutualInfo_diff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h_ab h_ae : Ω → ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    max 0
      ((∫ ω, (InformationTheory.channelMutualInfo (InformationTheory.complexGaussian1D 0 P)
          (InformationTheory.complexAWGNKernel (h_ab ω) σSq)).toReal / Real.log 2 ∂μ) -
        (∫ ω, (InformationTheory.channelMutualInfo (InformationTheory.complexGaussian1D 0 P)
          (InformationTheory.complexAWGNKernel (h_ae ω) σSq)).toReal / Real.log 2 ∂μ)) =
      keylessWiretapSecrecyRate μ h_ab h_ae P σSq := by
  have hpt : ∀ h : Ω → ℂ,
      (∫ ω, (InformationTheory.channelMutualInfo (InformationTheory.complexGaussian1D 0 P)
        (InformationTheory.complexAWGNKernel (h ω) σSq)).toReal / Real.log 2 ∂μ) =
        directErgodicRate μ h P σSq := fun h ↦ by
    rw [directErgodicRate_eq_integral_capacity]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      InformationTheory.toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two
        (h ω) hP hσ)
  rw [hpt h_ab, hpt h_ae, keylessWiretapSecrecyRate_def]

/-- Single-expectation mutual-information difference identity (in bits) for
`keylessWiretapSecrecyRate` under complex Gaussian fading laws `h_ab ~ CN(0, βab)` and
`h_ae ~ CN(0, βae)` (`0 ≤ P`, `0 < σSq`). -/
theorem lemma3_keylessWiretapSecrecyRate_eq_integral_mutualInfo_sub {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {h_ab h_ae : Ω → ℂ} {βab βae P σSq : ℝ}
    (hab : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) μ)
    (hae : HasLaw h_ae (InformationTheory.complexGaussian1D 0 βae) μ)
    (hP : 0 ≤ P) (hσ : 0 < σSq) :
    max 0
      (∫ ω, ((InformationTheory.channelMutualInfo (InformationTheory.complexGaussian1D 0 P)
          (InformationTheory.complexAWGNKernel (h_ab ω) σSq)).toReal / Real.log 2 -
        (InformationTheory.channelMutualInfo (InformationTheory.complexGaussian1D 0 P)
          (InformationTheory.complexAWGNKernel (h_ae ω) σSq)).toReal / Real.log 2) ∂μ) =
      keylessWiretapSecrecyRate μ h_ab h_ae P σSq := by
  have hfun : ∀ h : Ω → ℂ,
      (fun ω ↦ (InformationTheory.channelMutualInfo (InformationTheory.complexGaussian1D 0 P)
        (InformationTheory.complexAWGNKernel (h ω) σSq)).toReal / Real.log 2) =
      fun ω ↦ Real.logb 2 (1 + ‖h ω‖ ^ 2 * P / σSq) := fun h ↦ by
    ext ω
    rw [InformationTheory.toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two
      (h ω) hP hσ, InformationTheory.complexAWGNCapacityBits_def, mul_comm]
  have hint_ab : Integrable (fun ω ↦ (InformationTheory.channelMutualInfo
      (InformationTheory.complexGaussian1D 0 P)
      (InformationTheory.complexAWGNKernel (h_ab ω) σSq)).toReal / Real.log 2) μ := by
    rw [hfun h_ab]; exact integrable_directErgodicRate hab hP hσ
  have hint_ae : Integrable (fun ω ↦ (InformationTheory.channelMutualInfo
      (InformationTheory.complexGaussian1D 0 P)
      (InformationTheory.complexAWGNKernel (h_ae ω) σSq)).toReal / Real.log 2) μ := by
    rw [hfun h_ae]; exact integrable_directErgodicRate hae hP hσ
  rw [integral_sub hint_ab hint_ae,
    lemma3_keylessWiretapSecrecyRate_eq_mutualInfo_diff μ h_ab h_ae hP hσ]

/-- Stochastic-degradation converse for complex AWGN wiretap channels: whenever `‖g_ab‖ ≤ ‖g_ae‖`
and `0 ≤ σSq`, Bob's channel is a Markov post-processing of Eve's channel, so for *every* input
probability measure `ν` on `ℂ`, Bob's mutual information is at most Eve's mutual information. -/
theorem channelMutualInfo_complexAWGNKernel_le_of_norm_le (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {g_ab g_ae : ℂ} (hg : ‖g_ab‖ ≤ ‖g_ae‖) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    InformationTheory.channelMutualInfo ν (InformationTheory.complexAWGNKernel g_ab σSq) ≤
      InformationTheory.channelMutualInfo ν (InformationTheory.complexAWGNKernel g_ae σSq) := by
  by_cases h0 : g_ae = 0
  · have hab0 : g_ab = 0 := norm_le_zero_iff.mp (by rwa [h0, norm_zero] at hg); rw [h0, hab0]
  · let α : ℂ := g_ab / g_ae
    have hα_norm : ‖α‖ ≤ 1 := by
      dsimp only [α]; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr h0)).mpr hg
    let σDeg : ℝ := (1 - ‖α‖ ^ 2) * σSq
    have hσDeg : 0 ≤ σDeg := mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg α])) hσ
    let η : Kernel ℂ ℂ := InformationTheory.complexAWGNKernel α σDeg
    let κ_ae : Kernel ℂ ℂ := InformationTheory.complexAWGNKernel g_ae σSq
    let κ_ab : Kernel ℂ ℂ := InformationTheory.complexAWGNKernel g_ab σSq
    have hdeg_pt : ∀ x : ℂ, η ∘ₘ (κ_ae x) = κ_ab x := fun x ↦ by
      dsimp only [η, κ_ae, κ_ab]
      rw [InformationTheory.complexAWGNKernel_apply, InformationTheory.complexAWGNKernel_apply,
        InformationTheory.comp_complexAWGNKernel_complexGaussian1D α (g_ae * x) hσ hσDeg]
      congr 1; · rw [← mul_assoc, div_mul_cancel₀ g_ab h0]
      · dsimp only [σDeg]; ring
    have hdeg_kern : η ∘ₖ κ_ae = κ_ab := by ext x : 1; rw [Kernel.comp_apply]; exact hdeg_pt x
    rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv ν κ_ab,
      InformationTheory.channelMutualInfo_eq_lintegral_klDiv ν κ_ae,
      show κ_ab ∘ₘ ν = η ∘ₘ (κ_ae ∘ₘ ν) by rw [Measure.comp_assoc, hdeg_kern]]
    exact lintegral_mono fun x ↦ (hdeg_pt x) ▸
      InformationTheory.klDiv_comp_right_le (μ := κ_ae x) (ν := κ_ae ∘ₘ ν) η

/-- For deterministic channel gains with `‖g_ab‖ ≤ ‖g_ae‖` (`0 ≤ P`, `0 ≤ σSq`), the keyless
wiretap secrecy rate vanishes identically. -/
theorem keylessWiretapSecrecyRate_const_eq_zero_of_norm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {g_ab g_ae : ℂ} (hg : ‖g_ab‖ ≤ ‖g_ae‖)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    keylessWiretapSecrecyRate μ (fun _ ↦ g_ab) (fun _ ↦ g_ae) P σSq = 0 := by
  rw [keylessWiretapSecrecyRate_eq_max_integral, integral_const, integral_const, smul_eq_mul,
    smul_eq_mul]
  have hdiv : ‖g_ab‖ ^ 2 * P / σSq ≤ ‖g_ae‖ ^ 2 * P / σSq :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hg 2) hP) hσ
  have hlog : Real.logb 2 (1 + ‖g_ab‖ ^ 2 * P / σSq) ≤ Real.logb 2 (1 + ‖g_ae‖ ^ 2 * P / σSq) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  exact max_eq_left
    (by linarith [mul_le_mul_of_nonneg_left hlog (measureReal_nonneg (μ := μ) (s := Set.univ))])

private theorem directErgodicRate_eq_integral_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℂ} {β : ℝ} (hβ : 0 ≤ β)
    (hLaw : HasLaw h (InformationTheory.complexGaussian1D 0 β) μ) (P σSq : ℝ) :
    directErgodicRate μ h P σSq =
      (∫ x, Real.log (1 + (β * max 0 x) * P / σSq) ∂(expMeasure 1)) / Real.log 2 := by
  have hnorm_law := hasLaw_norm_sq_complexGaussian1D hβ hLaw
  let φ : ℝ → ℝ := fun y ↦ Real.log (1 + max 0 y * P / σSq)
  have hφ_meas : Measurable φ := Real.measurable_log.comp
    (measurable_const.add (((measurable_const.max measurable_id).mul_const P).div_const σSq))
  have h1 : directErgodicRate μ h P σSq = (∫ ω, φ (‖h ω‖ ^ 2) ∂μ) / Real.log 2 := by
    rw [directErgodicRate_def, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [φ]; rw [Real.logb, max_eq_right (sq_nonneg ‖h ω‖)]
  rw [h1, ← integral_map hnorm_law.aemeasurable hφ_meas.aestronglyMeasurable, hnorm_law.map_eq,
    integral_map (measurable_const_mul β).aemeasurable hφ_meas.aestronglyMeasurable]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only [φ]
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx, max_eq_right (mul_nonneg hβ hx)]
  · have hle : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_left hle, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hβ hle)]

private theorem integrable_log_expMeasure_snr {β P σSq : ℝ}
    (hβ : 0 ≤ β) (hP : 0 ≤ P) (hσ : 0 < σSq) :
    Integrable (fun x : ℝ ↦ Real.log (1 + (β * max 0 x) * P / σSq)) (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMeasure 1) :=
    (TauCeti.Probability.memLp_id_expMeasure zero_lt_one).integrable one_le_two
  refine (hint_id.norm.const_mul (β * P / σSq)).mono'
    (Real.measurable_log.comp (measurable_const.add
      ((((measurable_const.max measurable_id).const_mul β).mul_const P).div_const
        σSq))).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx : 0 ≤ (β * max 0 x) * P / σSq := by positivity
  change ‖Real.log (1 + (β * max 0 x) * P / σSq)‖ ≤ (β * P / σSq) * |x|
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  exact (log_one_add_le_self hx).trans ((by ring : (β * max 0 x) * P / σSq =
    (β * P / σSq) * max 0 x).trans_le
      (mul_le_mul_of_nonneg_left (max_le (abs_nonneg x) (le_abs_self x)) (by positivity)))

/-- Under Rayleigh fading (`h_ab ~ CN(0, βab)` and `h_ae ~ CN(0, βae)`), whenever Eve's average
channel power is at least Bob's (`βab ≤ βae`, `0 ≤ P`, `0 < σSq`), the keyless wiretap secrecy
rate vanishes identically (`R_S^{D2} = 0`). -/
theorem keylessWiretapSecrecyRate_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h_ab h_ae : Ω → ℂ} {βab βae P σSq : ℝ}
    (hab : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) μ)
    (hae : HasLaw h_ae (InformationTheory.complexGaussian1D 0 βae) μ)
    (hβ : βab ≤ βae) (hP : 0 ≤ P) (hσ : 0 < σSq) :
    keylessWiretapSecrecyRate μ h_ab h_ae P σSq = 0 := by
  by_cases hβab : 0 ≤ βab
  · have hβae : 0 ≤ βae := le_trans hβab hβ
    have hle : directErgodicRate μ h_ab P σSq ≤ directErgodicRate μ h_ae P σSq := by
      rw [directErgodicRate_eq_integral_expMeasure hβab hab P σSq,
        directErgodicRate_eq_integral_expMeasure hβae hae P σSq]
      refine div_le_div_of_nonneg_right (integral_mono (integrable_log_expMeasure_snr hβab hP hσ)
        (integrable_log_expMeasure_snr hβae hP hσ) fun x ↦ ?_) (Real.log_pos (by norm_num)).le
      have h1 := mul_le_mul_of_nonneg_right hβ (le_max_left 0 x)
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hP) hσ.le
      exact Real.log_le_log (by positivity) (by linarith)
    rw [keylessWiretapSecrecyRate_def]; exact max_eq_left (sub_nonpos.mpr hle)
  · push Not at hβab
    have h0 : directErgodicRate μ h_ab P σSq = 0 := by
      let φ : ℂ → ℝ := fun z ↦ Real.logb 2 (1 + ‖z‖ ^ 2 * P / σSq)
      have hφ_meas : Measurable φ := (Real.measurable_log.comp
        (measurable_const.add (((measurable_norm.pow_const 2).mul_const P).div_const
          σSq))).div_const (Real.log 2)
      rw [directErgodicRate_def]; change ∫ ω, φ (h_ab ω) ∂μ = 0
      rw [← integral_map hab.aemeasurable hφ_meas.aestronglyMeasurable, hab.map_eq,
        InformationTheory.complexGaussian1D_of_nonpos 0 hβab.le, integral_dirac]; simp [φ]
    rw [keylessWiretapSecrecyRate_def, h0]
    exact max_eq_left (by linarith [directErgodicRate_nonneg μ h_ae hP hσ.le])

/-- Under Rayleigh fading (`h_ab ~ CN(0, βab)` and `h_ae ~ CN(0, βae)`), whenever Bob's average
channel power strictly exceeds Eve's (`0 ≤ βae < βab`, `0 < P`, `0 < σSq`), the keyless wiretap
secrecy rate is strictly positive (`0 < R_S^{D2}`). -/
theorem keylessWiretapSecrecyRate_pos_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h_ab h_ae : Ω → ℂ} {βab βae P σSq : ℝ}
    (hab : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) μ)
    (hae : HasLaw h_ae (InformationTheory.complexGaussian1D 0 βae) μ)
    (hβae : 0 ≤ βae) (hβ : βae < βab) (hP : 0 < P) (hσ : 0 < σSq) :
    0 < keylessWiretapSecrecyRate μ h_ab h_ae P σSq := by
  have hβab : 0 ≤ βab := le_trans hβae hβ.le
  let f : ℝ → ℝ := fun x ↦
    Real.log (1 + (βab * max 0 x) * P / σSq) - Real.log (1 + (βae * max 0 x) * P / σSq)
  have hf_int : Integrable f (expMeasure 1) :=
    (integrable_log_expMeasure_snr hβab hP.le hσ).sub
      (integrable_log_expMeasure_snr hβae hP.le hσ)
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hβ.le (le_max_left 0 x)) hP.le) hσ.le
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  have hpos_on_Ioi : Ioi (0 : ℝ) ⊆ Function.support f := fun x (hx : 0 < x) ↦ by
    rw [Function.mem_support]; dsimp only [f]; rw [max_eq_right hx.le]
    have hlt_snr : (βae * x) * P / σSq < (βab * x) * P / σSq :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hβ hx) hP) hσ
    exact ne_of_gt (sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith)))
  have hsupp_pos : 0 < (expMeasure 1) (Function.support f) := by
    refine lt_of_lt_of_le ?_ (measure_mono hpos_on_Ioi)
    rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one 0]; simp
  have hdiff_eq : directErgodicRate μ h_ab P σSq - directErgodicRate μ h_ae P σSq =
      (∫ x, f x ∂(expMeasure 1)) / Real.log 2 := by
    rw [directErgodicRate_eq_integral_expMeasure hβab hab P σSq,
      directErgodicRate_eq_integral_expMeasure hβae hae P σSq, ← sub_div,
      ← integral_sub (integrable_log_expMeasure_snr hβab hP.le hσ)
        (integrable_log_expMeasure_snr hβae hP.le hσ)]
  rw [keylessWiretapSecrecyRate_def, hdiff_eq]
  exact lt_max_of_lt_right (div_pos
    ((integral_pos_iff_support_of_nonneg hf_nn hf_int).mpr hsupp_pos) (Real.log_pos (by norm_num)))

/-- Strict positivity of `directErgodicRate` under non-degenerate Rayleigh fading (`0 < βab`,
`0 < P`, `0 < σSq`). -/
theorem directErgodicRate_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h_ab : Ω → ℂ} {βab P σSq : ℝ}
    (hab : HasLaw h_ab (InformationTheory.complexGaussian1D 0 βab) μ)
    (hβ : 0 < βab) (hP : 0 < P) (hσ : 0 < σSq) :
    0 < directErgodicRate μ h_ab P σSq := by
  rw [directErgodicRate_eq_integral_expMeasure hβ.le hab P σSq]
  have hnn : ∀ x : ℝ, 0 ≤ Real.log (1 + (βab * max 0 x) * P / σSq) := fun x ↦
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine div_pos ((integral_pos_iff_support_of_nonneg hnn
    (integrable_log_expMeasure_snr hβ.le hP.le hσ)).mpr ?_) (Real.log_pos (by norm_num))
  have hsub : Ioi (0 : ℝ) ⊆ Function.support
      (fun x : ℝ ↦ Real.log (1 + (βab * max 0 x) * P / σSq)) := fun x (hx : 0 < x) ↦ by
    rw [Function.mem_support, max_eq_right hx.le]
    exact ne_of_gt (Real.log_pos (by linarith [div_pos (mul_pos (mul_pos hβ hx) hP) hσ]))
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one 0]; simp

/-- Strict positivity of `ergodicOpportunisticRate` when `0 < L`, `0 < β`, `0 < P`, `0 < σSq`, and
each candidate channel `G l` has law `complexGaussian1D 0 β`. -/
theorem ergodicOpportunisticRate_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ} (hL : 0 < L)
    {G : Fin L → Ω → ℂ} {β P σSq : ℝ}
    (hG : ∀ l : Fin L, HasLaw (G l) (InformationTheory.complexGaussian1D 0 β) μ)
    (hβ : 0 < β) (hP : 0 < P) (hσ : 0 < σSq) :
    0 < ergodicOpportunisticRate μ L G P σSq := by
  let l₀ : Fin L := ⟨0, hL⟩
  refine lt_of_lt_of_le (directErgodicRate_pos (hG l₀) hβ hP hσ) ?_
  rw [directErgodicRate_def, ergodicOpportunisticRate_def]
  refine integral_mono (integrable_directErgodicRate (hG l₀) hP.le hσ)
    (integrable_ergodicOpportunisticRate hG hP.le hσ) fun ω ↦
      Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  have hmul : ‖G l₀ ω‖ ^ 2 * P ≤ P * maxChannelNormSq L (fun l ↦ G l ω) := by
    nlinarith [mul_le_mul_of_nonneg_left (le_maxChannelNormSq (fun l ↦ G l ω) l₀) hP.le]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hmul hσ.le)

end Benchmarks

end Papers.arxiv_2409_15303
