module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00294.PointPatterns
public import Papers.arxiv_2404_00294.TsallisDivergence

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2404_00294.LikelihoodRatios

/-!
# Information Divergences, Absolute Continuity, Kakutani's Dichotomy, and Dominating Poisson PPs

This module formalizes Rényi divergences, Kullback–Leibler divergences, Hellinger distances,
Tsallis and Hellinger characterizations of absolute continuity and mutual singularity, Kakutani's
dichotomy, and the existence of common dominating Poisson point pattern distributions from Lasse
Leskelä, *Information divergences and likelihood ratios of Poisson processes and point patterns*
(`MemoWithLeftovers-v2.01-clean.tex`,
`arXiv:2404.00294v2`, Section 5 and Section 7.5).

## Main declarations

- **Finite-intensity absolute continuity and Rényi divergence**:
  - `absolutelyContinuous_of_poissonPPLaw_absolutelyContinuous`,
    `poissonPPLaw_absolutelyContinuous_iff_of_isFiniteMeasure`: necessity of
    intensity absolute continuity $\lambda \ll \mu$ for $P_\lambda \ll P_\mu$, and equivalence for
    finite intensity measures.
  - `renyiDiv_poissonPPLaw_of_isFiniteMeasure`: exact identity
    $D_\alpha(P_\lambda \Vert P_\mu) = T_\alpha(\lambda \Vert \mu)$ across all orders
    $\alpha \in \mathbb{R}_+$ for finite intensity measures.
- **Sigma-finite Rényi, Kullback–Leibler, and Hellinger closed forms**:
  - `renyiDiv_poissonPPLaw`,
    `renyiDiv_zero_poissonPPLaw_of_tsallisDiv_lt_top`,
    `renyiDiv_zero_poissonPPLaw_of_exists_lt_top`:
    $D_\alpha(P_\lambda \Vert P_\mu) = T_\alpha(\lambda \Vert \mu)$ for $\sigma$-finite intensities
    at all orders $\alpha > 0$, and at $\alpha = 0$ whenever $T_\beta(\lambda \Vert \mu) < \infty$
    for some $\beta > 0$.
  - `klDiv_poissonPPLaw`,
    `klDiv_poissonPPLaw_of_densities`: Kullback–Leibler divergence formula
    $\mathrm{KL}(P_\lambda \Vert P_\mu) = T_1(\lambda \Vert \mu) =
    \int_S (f \log(f/g) + g - f) \, \mathrm{d}\nu$ relative to any reference measure $\nu$ (without
    requiring $\sigma$-finiteness of $\nu$).
  - `ehellingerSq_poissonPPLaw`,
    `ehellingerSq_poissonPPLaw_eq_sub_expNeg`,
    `ehellingerDist_poissonPPLaw`: squared and unsquared Hellinger distance
    identities $H^2(P_\lambda, P_\mu) = 1 - e^{-H^2(\lambda, \mu)}$.
- **Tsallis characterizations of absolute continuity and source erratum**:
  - `poissonPPLaw_absolutelyContinuous_iff_exists_tsallisDiv_lt_top`: exact
    equivalence $P_\lambda \ll P_\mu \iff T_0(\mu \Vert \lambda) = 0 \land \exists \alpha > 0,\;
    T_\alpha(\mu \Vert \lambda) < \infty$.
  - `poissonPPLaw_absolutelyContinuous_iff_forall_lt_one_tsallisDiv_lt_top`:
    sharp subcritical characterization $P_\lambda \ll P_\mu \iff T_0(\mu \Vert \lambda) = 0 \land
    \forall \alpha < 1,\; T_\alpha(\mu \Vert \lambda) < \infty$.
  - `exists_poissonPPLaw_ac_and_tsallisDiv_ge_one_eq_top`,
    `exists_mutuallyAC_finite_poissonPPLaw_and_tsallisDiv_ge_one_eq_top`,
    `not_forall_tsallisDiv_lt_top_of_poissonPPLaw_ac`: counterexamples refuting
    the supercritical range $\alpha \ge 1$ in condition (ii) of Theorem 5.4.
- **Hellinger absolute continuity, Kakutani's dichotomy, and dominating Poisson PPs**:
  - `poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top`,
    `poissonPPLaw_mutuallySingular_iff_ehellingerDist_eq_top`,
    `poissonPPLaw_kakutani_dichotomy`: Hellinger criteria for $P_\lambda \ll
    P_\mu$ and $P_\lambda \perp P_\mu$, and Kakutani's dichotomy for mutually absolutely continuous
    $\sigma$-finite intensities.
  - `exists_dominating_poissonPPLaw_iff`: existence of a $\sigma$-finite
    intensity $\xi$ with $P_\lambda \ll P_\xi$ and $P_\mu \ll P_\xi$ if and only if
    $H(\lambda, \mu) < \infty$.
  - `poissonPPLaw_ac_add_iff`,
    `ehellingerSq_two_smul`,
    `not_poissonPPLaw_ac_add_self_of_measure_univ_eq_top`,
    `poissonPPLaw_ac_add_of_isFiniteMeasure`,
    `exists_dominating_poissonPPLaw_volume_real`: analysis of $P_{\lambda + \mu}$
    domination and infinite-intensity benchmark on $(\mathbb{R}, \mathrm{Leb})$.

## Source correspondence

- `MemoWithLeftovers-v2.01-clean.tex`:
  - `\label{the:PoissonACFinite}` (Lemma 7.4, `lines 2416–2435`):
    `absolutelyContinuous_of_poissonPPLaw_absolutelyContinuous`,
    `poissonPPLaw_absolutelyContinuous_iff_of_isFiniteMeasure`.
  - `\label{the:PoissonRenyiFinite}` (Lemma 7.5, `lines 2437–2563`):
    `renyiDiv_poissonPPLaw_of_isFiniteMeasure`.
  - `\label{the:PPPRenyi}`, `\label{eq:PoissonRenyi}` (Theorem 5.1, `lines 939–953`, `2570–2638`):
    `renyiDiv_poissonPPLaw`,
    `renyiDiv_zero_poissonPPLaw_of_tsallisDiv_lt_top`,
    `renyiDiv_zero_poissonPPLaw_of_exists_lt_top`.
  - `\label{the:PoissonKL}`, `\label{eq:PoissonKL}` (Theorem 5.2, `lines 956–970`):
    `klDiv_poissonPPLaw`,
    `klDiv_poissonPPLaw_of_densities`.
  - `\label{the:PoissonHellinger}` (Theorem 5.3, `lines 982–999`):
    `ehellingerSq_poissonPPLaw`,
    `ehellingerSq_poissonPPLaw_eq_sub_expNeg`,
    `ehellingerDist_poissonPPLaw`.
  - `\label{the:AbsoluteContinuityPoissonTsallis}` (Theorem 5.4, `lines 1008–1039`):
    `poissonPPLaw_absolutelyContinuous_iff_exists_tsallisDiv_lt_top`,
    `poissonPPLaw_absolutelyContinuous_iff_forall_lt_one_tsallisDiv_lt_top`,
    `exists_poissonPPLaw_ac_and_tsallisDiv_ge_one_eq_top`,
    `exists_mutuallyAC_finite_poissonPPLaw_and_tsallisDiv_ge_one_eq_top`,
    `not_forall_tsallisDiv_lt_top_of_poissonPPLaw_ac`.
  - `\label{the:AbsoluteContinuityPoissonHellinger}` (Theorem 5.5, `lines 1044–1062`):
    `poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top`.
  - `\label{the:PoissonKakutani}` (Theorem 5.6, `lines 1125–1147`):
    `poissonPPLaw_mutuallySingular_iff_ehellingerDist_eq_top`,
    `poissonPPLaw_kakutani_dichotomy`.
  - `\label{the:DominatingPPP}` (Theorem 5.7, `lines 1163–1197`):
    `exists_dominating_poissonPPLaw_iff`.
  - `\label{rem:IntensitySum}` (Remark 5.8, `lines 1199–1213`):
    `poissonPPLaw_ac_add_iff`,
    `ehellingerSq_two_smul`,
    `not_poissonPPLaw_ac_add_self_of_measure_univ_eq_top`,
    `poissonPPLaw_ac_add_of_isFiniteMeasure`,
    `exists_dominating_poissonPPLaw_volume_real`.

## Formalization notes

- **Section 5.2, Theorem 5.4 (`\label{the:AbsoluteContinuityPoissonTsallis}`, lines 1011–1029)**:
  Condition (ii) states that $P_\lambda \ll P_\mu$ is equivalent to $T_0(\mu \Vert \lambda) = 0$
  and $T_\alpha(\mu \Vert \lambda) < \infty$ for all $\alpha \in \mathbb{R}_+$, citing Van Erven and
  Harremoës [Theorem 24, *IEEE Trans. Inform. Theory*, 2014] on line 1027 to infer
  $D_\alpha(P_\mu \Vert P_\lambda) < \infty$ for all $\alpha \in \mathbb{R}_+$ from non-singularity
  of $P_\lambda$ and $P_\mu$. However, Van Erven and Harremoës Theorem 24 holds only for subcritical
  orders $\alpha \in [0, 1)$, not for $\alpha \ge 1$:
  1. When $\lambda = 0$ and $\mu = \delta_{()}$ on a one-point space, $\lambda$ and $\mu$ are finite
     measures with $P_\lambda \ll P_\mu$ and $T_0(\mu \Vert \lambda) = 0$, yet
     $T_\alpha(\mu \Vert \lambda) = \infty$ for every $\alpha \ge 1$
     (`exists_poissonPPLaw_ac_and_tsallisDiv_ge_one_eq_top`).
  2. Even for nonzero mutually absolutely continuous finite intensity measures on $\mathbb{N}$,
     taking $\mu(\{n\}) = 2^{-(n+1)}$ and $\lambda(\{n\}) = 2^{-(n+1)} \exp(-2^{n+2})$ gives
     $P_\lambda \ll P_\mu$, $P_\mu \ll P_\lambda$, and $T_0(\mu \Vert \lambda) = 0$, while
     $T_\alpha(\mu \Vert \lambda) = \infty$ for all $\alpha \ge 1$
     (`exists_mutuallyAC_finite_poissonPPLaw_and_tsallisDiv_ge_one_eq_top`,
     `not_forall_tsallisDiv_lt_top_of_poissonPPLaw_ac`).
  Meanwhile, the equivalence `(i) ↔ (iii)` holds verbatim
  (`poissonPPLaw_absolutelyContinuous_iff_exists_tsallisDiv_lt_top`), and restricting condition (ii)
  to $\alpha \in [0, 1)$ yields the sharp repaired equivalence
  `poissonPPLaw_absolutelyContinuous_iff_forall_lt_one_tsallisDiv_lt_top`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open Filter Function InformationTheory MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology


/-! ### 1. Void probabilities and finite-intensity absolute continuity -/

section FiniteAC

variable {S : Type*} [MeasurableSpace S]

private lemma poissonPPLaw_void (la : Measure S) [SigmaFinite la] {B : Set S}
    (hB : MeasurableSet B) :
    poissonPPLaw la {η | η.1 B = 0} = (ENNReal.expNeg (la B) : ℝ≥0∞) := by
  have h := poissonPPLaw_inter_compl_eq_zero la hB.compl MeasurableSet.univ
  simpa only [mem_univ, true_and, compl_compl, measure_univ, mul_one] using h

/-- If the Poisson point pattern distribution `poissonPPLaw la` is absolutely continuous with
respect to `poissonPPLaw μ` for $\sigma$-finite intensity measures `la` and `μ`, then `la ≪ μ`. -/
theorem absolutelyContinuous_of_poissonPPLaw_absolutelyContinuous {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (h : poissonPPLaw la ≪ poissonPPLaw μ) :
    la ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hμB ↦ ?_
  have hV : MeasurableSet {η : PointPattern S | η.1 B = 0} := by
    simp_rw [← PointPattern.eval_def]
    exact measurableSet_eq_fun (measurable_eval hB) measurable_const
  have hμVc : poissonPPLaw μ {η : PointPattern S | η.1 B = 0}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub hV, poissonPPLaw_void μ hB, hμB, ENNReal.expNeg_zero,
      ENNReal.coe_one, tsub_self]
  have hlaVc : poissonPPLaw la {η : PointPattern S | η.1 B = 0}ᶜ = 0 := h hμVc
  rw [prob_compl_eq_one_sub hV, poissonPPLaw_void la hB] at hlaVc
  by_contra hlaB
  exact (tsub_pos_of_lt (ENNReal.expNeg_lt_one hlaB)).ne' hlaVc

/-- For finite intensity measures `la` and `μ`, `poissonPPLaw la ≪ poissonPPLaw μ` holds if and
only if `la ≪ μ`. -/
theorem poissonPPLaw_absolutelyContinuous_iff_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] :
    poissonPPLaw la ≪ poissonPPLaw μ ↔ la ≪ μ :=
  ⟨absolutelyContinuous_of_poissonPPLaw_absolutelyContinuous,
    poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure⟩

end FiniteAC

/-! ### 2. Rényi divergence of finite-intensity Poisson point pattern distributions -/

section FiniteRenyi

variable {S : Type*} [MeasurableSpace S]

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {r : ℝ}
    (hr : 0 ≤ r) : (∏ i ∈ s, a i) ^ r = ∏ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

private lemma withDensity_rnDeriv_nnreal_of_ac {la ν : Measure S} [SigmaFinite la] [SigmaFinite ν]
    (hla : la ≪ ν) :
    la = ν.withDensity (fun x ↦ ((la.rnDeriv ν x).toNNReal : ℝ≥0∞)) := by
  refine (Measure.withDensity_rnDeriv_eq la ν hla).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_ne_top la ν] with x hx
  exact (ENNReal.coe_toNNReal hx).symm

private lemma exists_add_nnreal_densities (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    ∃ f g : S → ℝ≥0, Measurable f ∧ Measurable g ∧
      la = (la + μ).withDensity (fun x ↦ (f x : ℝ≥0∞)) ∧
      μ = (la + μ).withDensity (fun x ↦ (g x : ℝ≥0∞)) :=
  ⟨fun x ↦ (la.rnDeriv (la + μ) x).toNNReal, fun x ↦ (μ.rnDeriv (la + μ) x).toNNReal,
    (Measure.measurable_rnDeriv la (la + μ)).ennreal_toNNReal,
    (Measure.measurable_rnDeriv μ (la + μ)).ennreal_toNNReal,
    withDensity_rnDeriv_nnreal_of_ac (Measure.AbsolutelyContinuous.rfl.add_right μ),
    withDensity_rnDeriv_nnreal_of_ac (Measure.AbsolutelyContinuous.rfl.add_right' la)⟩

private lemma poissonPPLaw_eq_withDensity_nnreal {la ν : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure ν] {φ : S → ℝ≥0} (hφ : Measurable φ)
    (hla : la = ν.withDensity (fun x ↦ (φ x : ℝ≥0∞))) :
    poissonPPLaw la =
      (poissonPPLaw ν).withDensity (poissonFiniteLikelihoodRatio (fun x ↦ (φ x : ℝ)) ν) := by
  have hla_real : la = ν.withDensity (fun x ↦ ENNReal.ofReal (φ x : ℝ)) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hla
  exact poissonPPLaw_eq_withDensity_of_isFiniteMeasure
    (NNReal.continuous_coe.measurable.comp hφ) (fun x ↦ (φ x).coe_nonneg) hla_real

private lemma measure_rnDeriv_pos_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P Q R : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {F G : Ω → ℝ≥0∞} (hF : Measurable F)
    (hP : P = R.withDensity F) (hQ : Q = R.withDensity G) :
    Q {ω | 0 < P.rnDeriv Q ω} = Q {ω | 0 < F ω} := by
  have hQR : Q ≪ R := hQ ▸ withDensity_absolutelyContinuous R G
  have hPE0 : P {ω | F ω = 0} = 0 := hP ▸ withDensity_apply_eq_zero_set hF
  have h1 : Q ({ω | 0 < P.rnDeriv Q ω} \ {ω | 0 < F ω}) = 0 := by
    have hae := Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := Q) hPE0
    rw [ae_iff] at hae
    refine measure_mono_null (fun ω ⟨hpos, hnF⟩ ↦ ?_) hae
    exact fun h ↦ hpos.ne' (h (nonpos_iff_eq_zero.mp (not_lt.mp hnF)))
  obtain ⟨T, hT, hPT, hQTc⟩ := Measure.mutuallySingular_singularPart P Q
  let Z : Set Ω := {ω | P.rnDeriv Q ω = 0} ∩ T
  have hZ : MeasurableSet Z :=
    (measurableSet_eq_fun (Measure.measurable_rnDeriv P Q) measurable_const).inter hT
  have hPZ : P Z = 0 := by
    have hdec := congrArg (fun m : Measure Ω ↦ m Z) (P.haveLebesgueDecomposition_add Q)
    rw [hdec, add_apply, add_eq_zero]
    refine ⟨measure_mono_null inter_subset_right hPT, ?_⟩
    rw [withDensity_apply _ hZ, setLIntegral_eq_zero_iff hZ (Measure.measurable_rnDeriv P Q)]
    exact Eventually.of_forall fun _ hω ↦ hω.1
  have hPZ_wd : R.withDensity F Z = 0 := hP ▸ hPZ
  have hRZ : R ({ω | 0 < F ω} ∩ Z) = 0 := (withDensity_measure_eq_zero_iff hF hZ).mp hPZ_wd
  have h2 : Q ({ω | 0 < F ω} \ {ω | 0 < P.rnDeriv Q ω}) = 0 := by
    have hsub : {ω : Ω | 0 < F ω} \ {ω | 0 < P.rnDeriv Q ω} ⊆ ({ω | 0 < F ω} ∩ Z) ∪ Tᶜ :=
      fun ω ⟨hFω, hnpos⟩ ↦ by
        by_cases hωT : ω ∈ T
        · exact Or.inl ⟨hFω, nonpos_iff_eq_zero.mp (not_lt.mp hnpos), hωT⟩
        · exact Or.inr hωT
    exact measure_mono_null hsub (measure_union_null (hQR hRZ) hQTc)
  exact measure_congr (ae_eq_set.mpr ⟨h1, h2⟩)

private lemma integrable_dirac_real {g : S → ℝ} (hg : Measurable g) (a : S) :
    Integrable g (Measure.dirac a) ∧ ∫ x, g x ∂Measure.dirac a = g a := by
  have hint : Integrable g (Measure.dirac a) :=
    ⟨hg.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, lintegral_dirac' a hg.eNorm]; exact eNorm_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    lintegral_dirac' a hg.ennreal_ofReal,
    lintegral_dirac' a (f := fun x ↦ ENNReal.ofReal (-g x)) hg.neg.ennreal_ofReal]
  rcases le_total 0 (g a) with h | h
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), ENNReal.toReal_zero, sub_zero,
      ENNReal.toReal_ofReal h]
  · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, zero_sub,
      ENNReal.toReal_ofReal (neg_nonneg.mpr h), neg_neg]

private lemma integral_finsetSum_dirac {ι : Type*} (s : Finset ι) {g : S → ℝ}
    (hg : Measurable g) (xs : ι → S) :
    Integrable g (∑ i ∈ s, Measure.dirac (xs i)) ∧
      ∫ x, g x ∂(∑ i ∈ s, Measure.dirac (xs i)) = ∑ i ∈ s, g (xs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    obtain ⟨hdir, hval⟩ := integrable_dirac_real hg (xs i)
    exact ⟨hdir.add_measure ih.1, by rw [integral_add_measure hdir ih.1, hval, ih.2]⟩

private lemma poissonFiniteLikelihoodRatio_embed_nnreal {la ν : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure ν] {φ : S → ℝ≥0} (hφ : Measurable φ)
    (hla : la = ν.withDensity (fun x ↦ (φ x : ℝ≥0∞))) (n : ℕ) (xs : Fin n → S) :
    poissonFiniteLikelihoodRatio (fun x ↦ (φ x : ℝ)) ν (pointPatternEmbed n xs) =
      ENNReal.ofReal (Real.exp ((ν Set.univ).toReal - (la Set.univ).toReal)) *
        ∏ i : Fin n, (φ (xs i) : ℝ≥0∞) := by
  have hφ_real : Measurable (fun x ↦ (φ x : ℝ)) := NNReal.continuous_coe.measurable.comp hφ
  have hl_univ : ∫⁻ x, ENNReal.ofReal (φ x : ℝ) ∂ν = la Set.univ := by
    simp_rw [ENNReal.ofReal_coe_nnreal]
    rw [hla, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hφ_int : Integrable (fun x ↦ (φ x : ℝ)) ν :=
    ⟨hφ_real.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (φ x).coe_nonneg), hl_univ]
      exact measure_lt_top la Set.univ⟩
  have h1φ_val : ∫ x, (1 - (φ x : ℝ)) ∂ν = (ν Set.univ).toReal - (la Set.univ).toReal := by
    rw [integral_sub (integrable_const 1) hφ_int, integral_const, Measure.real_def, smul_eq_mul,
      mul_one, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x ↦ (φ x).coe_nonneg) hφ_real.aestronglyMeasurable, hl_univ]
  have hZ : MeasurableSet {x : S | (φ x : ℝ) = 0} := measurableSet_eq_fun hφ_real measurable_const
  have hmem_iff : pointPatternEmbed n xs ∈ poissonNoZeroSet (fun x ↦ (φ x : ℝ)) ↔
      ∀ i : Fin n, 0 < φ (xs i) := by
    rw [mem_poissonNoZeroSet_iff, coe_pointPatternEmbed, sum_apply]
    simp_rw [Measure.dirac_apply' _ hZ]; rw [Finset.sum_eq_zero_iff]
    refine forall_congr' fun i ↦ ?_
    by_cases h0 : φ (xs i) = 0 <;> simp [h0, pos_iff_ne_zero]
  rw [poissonFiniteLikelihoodRatio_def]
  by_cases hmem : pointPatternEmbed n xs ∈ poissonNoZeroSet (fun x ↦ (φ x : ℝ))
  · have hlog_sum := (integral_finsetSum_dirac (g := fun x ↦ Real.log (φ x : ℝ))
      Finset.univ (Real.measurable_log.comp hφ_real) xs).2
    rw [indicator_of_mem hmem, h1φ_val, coe_pointPatternEmbed, hlog_sum,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Real.exp_log (NNReal.coe_pos.mpr ((hmem_iff.mp hmem) i)), ENNReal.ofReal_coe_nnreal]
  · rw [indicator_of_notMem hmem]
    have hnot := mt hmem_iff.mpr hmem
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [nonpos_iff_eq_zero.mp hi]), mul_zero]

private lemma lintegral_fin_prod_const {n : ℕ} (ν : Measure S) [SigmaFinite ν]
    {w : S → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ xs : Fin n → S, (∏ i : Fin n, w (xs i)) ∂Measure.pi (fun _ : Fin n ↦ ν) =
      (∫⁻ x, w x ∂ν) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∫⁻ xs : Fin (n + 1) → S, (∏ i : Fin (n + 1), w (xs i))
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν) =
        ∫⁻ p : S × (Fin n → S), w p.1 * (∏ i : Fin n, w (p.2 i))
          ∂(ν.prod (Measure.pi fun _ : Fin n ↦ ν)) := by
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm.lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)]
      exact lintegral_congr fun p ↦ by
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    have hm_tail : Measurable fun ys : Fin n → S ↦ ∏ i : Fin n, w (ys i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ hw.comp (measurable_pi_apply i)
    rw [h1, lintegral_prod_mul hw.aemeasurable hm_tail.aemeasurable, ih, pow_succ']

private lemma pi_smul_const_finite (n : ℕ) {c : ℝ≥0∞} (hc : c ≠ ∞) (ν : Measure S)
    [IsFiniteMeasure ν] :
    (Measure.pi fun _ : Fin n ↦ c • ν) = (c ^ n) • Measure.pi (fun _ : Fin n ↦ ν) := by
  have _ : IsFiniteMeasure (c • ν) := ⟨ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν _)⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]; simp_rw [smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma lintegral_exp_mul_prod_poissonPPLaw_finite (ν : Measure S) [IsFiniteMeasure ν]
    {H : PointPattern S → ℝ≥0∞} (hH : Measurable H) {w : S → ℝ≥0∞} (hw : Measurable w) (c : ℝ)
    (hembed : ∀ (n : ℕ) (xs : Fin n → S),
      H (pointPatternEmbed n xs) = ENNReal.ofReal (Real.exp c) * ∏ i : Fin n, w (xs i)) :
    ∫⁻ η, H η ∂poissonPPLaw ν =
      if ∫⁻ x, w x ∂ν = ∞ then ∞
      else ENNReal.ofReal (Real.exp (c - (ν Set.univ).toReal + (∫⁻ x, w x ∂ν).toReal)) := by
  have hseries : ∫⁻ η, H η ∂poissonPPLaw ν =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (c - (ν Set.univ).toReal) / (n.factorial : ℝ)) *
        (∫⁻ x, w x ∂ν) ^ n := by
    by_cases hν : ν = 0
    · subst hν
      rw [lintegral_poissonPPLaw_zero hH, tsum_eq_single 0]
      · have h0 := hembed 0 isEmptyElim; rw [pointPatternEmbed_zero] at h0; simp [h0]
      · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp
    · have huniv_ne0 : ν Set.univ ≠ 0 := by rwa [ne_eq, Measure.measure_univ_eq_zero]
      have huniv_lt : ν Set.univ < ∞ := measure_lt_top ν Set.univ
      rw [lintegral_poissonPPLaw_finite ν hH]
      refine tsum_congr fun n ↦ ?_
      have hm_prod : Measurable fun xs : Fin n → S ↦ ∏ i : Fin n, w (xs i) :=
        Finset.measurable_prod Finset.univ fun i _ ↦ hw.comp (measurable_pi_apply i)
      rw [pi_smul_const_finite n (ENNReal.inv_ne_top.mpr huniv_ne0) ν, lintegral_smul_measure,
        smul_eq_mul, lintegral_congr (hembed n), lintegral_const_mul _ hm_prod,
        lintegral_fin_prod_const ν hw, ← mul_assoc, ← mul_assoc]
      congr 1
      let r : ℝ≥0 := (ν Set.univ).toNNReal
      have hr_coe : (r : ℝ≥0∞) = ν Set.univ := ENNReal.coe_toNNReal huniv_lt.ne
      have hr_pos : 0 < (r : ℝ) := ENNReal.toReal_pos huniv_ne0 huniv_lt.ne
      have hinv_pow : ((ν Set.univ)⁻¹) ^ n = ENNReal.ofReal (((r : ℝ)⁻¹) ^ n) := by
        rw [← hr_coe, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_pow (by positivity)]
      rw [poissonMeasure_singleton, hinv_pow, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have htr : (r : ℝ) = (ν Set.univ).toReal := rfl
      rw [inv_pow, div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr_pos.ne'),
        mul_one, div_mul_eq_mul_div, ← Real.exp_add, htr]
      ring_nf
  rw [hseries]
  let W : ℝ≥0∞ := ∫⁻ x, w x ∂ν
  by_cases hW : W = ∞
  · rw [ite_eq_left hW]
    refine top_le_iff.mp ?_
    have h1 : ENNReal.ofReal (Real.exp (c - (ν Set.univ).toReal) / ((1 : ℕ).factorial : ℝ)) *
        W ^ 1 = ∞ := by
      rw [pow_one, hW, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact h1 ▸ le_tsum (fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (c - (ν Set.univ).toReal) / (n.factorial : ℝ)) * W ^ n) 1
  · rw [ite_eq_right hW]
    have hW_eq : W = ENNReal.ofReal W.toReal := (ENNReal.ofReal_toReal hW).symm
    have hhas : HasSum (fun n : ℕ ↦
        Real.exp (c - (ν Set.univ).toReal) * (W.toReal ^ n / (n.factorial : ℝ)))
        (Real.exp (c - (ν Set.univ).toReal + W.toReal)) := by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp W.toReal).mul_left
        (Real.exp (c - (ν Set.univ).toReal))
      rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at hexp
    rw [← hhas.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhas.summable]
    refine tsum_congr fun n ↦ ?_
    change ENNReal.ofReal (Real.exp (c - (ν Set.univ).toReal) / (n.factorial : ℝ)) * W ^ n = _
    conv_lhs => rw [hW_eq]
    rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

private lemma renyiDiv_zero_poissonPPLaw_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] :
    renyiDiv 0 (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv 0 la μ := by
  let ν : Measure S := la + μ
  obtain ⟨f, g, hf, hg, hla_nn, hmu_nn⟩ := exists_add_nnreal_densities la μ
  let F := poissonFiniteLikelihoodRatio (fun x ↦ (f x : ℝ)) ν
  let G := poissonFiniteLikelihoodRatio (fun x ↦ (g x : ℝ)) ν
  have hF_meas : Measurable F :=
    measurable_poissonFiniteLikelihoodRatio (NNReal.continuous_coe.measurable.comp hf) ν
  have hPla := poissonPPLaw_eq_withDensity_nnreal hf hla_nn
  have hPμ := poissonPPLaw_eq_withDensity_nnreal hg hmu_nn
  have hset_F : {η : PointPattern S | 0 < F η} = {η | η.1 {x | f x = 0} = 0} := by
    ext η
    simp only [mem_ofPred_eq, F, poissonFiniteLikelihoodRatio_def]
    by_cases hmem : η ∈ poissonNoZeroSet (fun x ↦ (f x : ℝ))
    · rw [indicator_of_mem hmem]
      rw [mem_poissonNoZeroSet_iff] at hmem
      simp only [NNReal.coe_eq_zero] at hmem
      exact ⟨fun _ ↦ hmem, fun _ ↦ ENNReal.ofReal_pos.mpr (Real.exp_pos _)⟩
    · rw [indicator_of_notMem hmem]
      rw [mem_poissonNoZeroSet_iff] at hmem
      simp only [NNReal.coe_eq_zero] at hmem
      exact ⟨fun h ↦ False.elim ((lt_irrefl 0) h), fun h ↦ False.elim (hmem h)⟩
  have hH0 : hellingerIntegral 0 (poissonPPLaw la) (poissonPPLaw μ) =
      (ENNReal.expNeg (μ {x | f x = 0}) : ℝ≥0∞) := by
    rw [hellingerIntegral_zero, measure_rnDeriv_pos_of_withDensity hF_meas hPla hPμ, hset_F,
      poissonPPLaw_void μ (measurableSet_eq_fun hf measurable_const)]
  rw [renyiDiv_zero, hH0, ENNReal.coe_expNeg, EReal.log_exp, neg_neg, EReal.toENNReal_coe,
    tsallisDiv_zero_eq_measure hf hg hla_nn hmu_nn]

private lemma renyiDiv_lt_one_poissonPPLaw_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    renyiDiv (α : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv α la μ := by
  let ν : Measure S := la + μ
  obtain ⟨f, g, hf, hg, hla_nn, hmu_nn⟩ := exists_add_nnreal_densities la μ
  let F := poissonFiniteLikelihoodRatio (fun x ↦ (f x : ℝ)) ν
  let G := poissonFiniteLikelihoodRatio (fun x ↦ (g x : ℝ)) ν
  have hF_meas : Measurable F :=
    measurable_poissonFiniteLikelihoodRatio (NNReal.continuous_coe.measurable.comp hf) ν
  have hG_meas : Measurable G :=
    measurable_poissonFiniteLikelihoodRatio (NNReal.continuous_coe.measurable.comp hg) ν
  have hPla := poissonPPLaw_eq_withDensity_nnreal hf hla_nn
  have hPμ := poissonPPLaw_eq_withDensity_nnreal hg hmu_nn
  have ha_pos : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα0
  have ha_lt1 : (α : ℝ) < 1 := NNReal.coe_lt_coe.mpr hα1
  have h1a_pos : 0 < 1 - (α : ℝ) := sub_pos.mpr ha_lt1
  let w : S → ℝ≥0∞ := fun x ↦ (f x : ℝ≥0∞) ^ (α : ℝ) * (g x : ℝ≥0∞) ^ (1 - (α : ℝ))
  have hw_meas : Measurable w :=
    (hf.coe_nnreal_ennreal.pow_const _).mul (hg.coe_nnreal_ennreal.pow_const _)
  let H : PointPattern S → ℝ≥0∞ := fun η ↦ F η ^ (α : ℝ) * G η ^ (1 - (α : ℝ))
  have hH_meas : Measurable H := (hF_meas.pow_const _).mul (hG_meas.pow_const _)
  have hH_int : hellingerIntegral (α : ℝ) (poissonPPLaw la) (poissonPPLaw μ) =
      ∫⁻ η, H η ∂poissonPPLaw ν := by
    have hPμ_ac : poissonPPLaw μ ≪ poissonPPLaw ν := hPμ ▸ withDensity_absolutelyContinuous _ _
    rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hPμ_ac ha_pos ha_lt1]
    refine lintegral_congr_ae ?_
    filter_upwards [hPla ▸ Measure.rnDeriv_withDensity (poissonPPLaw ν) hF_meas,
      hPμ ▸ Measure.rnDeriv_withDensity (poissonPPLaw ν) hG_meas] with η h1 h2
    dsimp only [H]; rw [h1, h2]
  let c : ℝ := (ν Set.univ).toReal - (α : ℝ) * (la Set.univ).toReal -
    (1 - (α : ℝ)) * (μ Set.univ).toReal
  have hembed (n : ℕ) (xs : Fin n → S) :
      H (pointPatternEmbed n xs) = ENNReal.ofReal (Real.exp c) * ∏ i : Fin n, w (xs i) := by
    dsimp only [H, F, G, w]
    rw [poissonFiniteLikelihoodRatio_embed_nnreal hf hla_nn n xs,
      poissonFiniteLikelihoodRatio_embed_nnreal hg hmu_nn n xs,
      ENNReal.mul_rpow_of_nonneg _ _ ha_pos.le, ENNReal.mul_rpow_of_nonneg _ _ h1a_pos.le,
      finset_prod_rpow_of_nonneg _ _ ha_pos.le, finset_prod_rpow_of_nonneg _ _ h1a_pos.le,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← Real.exp_mul, ← Real.exp_mul]
    rw [show ∀ a b d e : ℝ≥0∞, (a * b) * (d * e) = (a * d) * (b * e) by intros; ring,
      ← Finset.prod_mul_distrib, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; dsimp only [c]; ring
  have hts_meas : Measurable fun x ↦ tsallisIntegrand α (f x) (g x) :=
    (measurable_tsallisIntegrand α).comp (hf.prodMk hg)
  have hmaster : ENNReal.ofReal (1 - (α : ℝ)) * tsallisDiv α la μ + ∫⁻ x, w x ∂ν =
      (α : ℝ≥0∞) * la Set.univ + ENNReal.ofReal (1 - (α : ℝ)) * μ Set.univ := by
    have hla_int : ∫⁻ x, (f x : ℝ≥0∞) ∂ν = la Set.univ := by
      rw [hla_nn, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hmu_int : ∫⁻ x, (g x : ℝ≥0∞) ∂ν = μ Set.univ := by
      rw [hmu_nn, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [tsallisDiv_eq_lintegral_of_densities α hf hg hla_nn hmu_nn,
      ← lintegral_const_mul _ hts_meas,
      ← lintegral_add_left (hts_meas.const_mul _),
      ← hla_int, ← hmu_int, ← lintegral_const_mul _ hf.coe_nnreal_ennreal,
      ← lintegral_const_mul _ hg.coe_nnreal_ennreal,
      ← lintegral_add_left (hf.coe_nnreal_ennreal.const_mul _)]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [w]
    have hnum_nn : 0 ≤ (α : ℝ) * (f x : ℝ) + (1 - (α : ℝ)) * (g x : ℝ) -
        (f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ)) := by
      have h := mul_nonneg h1a_pos.le (tsallisReal_nonneg_of_lt_one hα1 (f x) (g x))
      rwa [mul_div_cancel₀ _ h1a_pos.ne'] at h
    rw [tsallisIntegrand_of_lt_one hα0 hα1, ← ENNReal.ofReal_mul h1a_pos.le,
      mul_div_cancel₀ _ h1a_pos.ne', ← ENNReal.ofReal_coe_nnreal (p := f x),
      ← ENNReal.ofReal_coe_nnreal (p := g x), ← ENNReal.ofReal_coe_nnreal (p := α),
      ENNReal.ofReal_rpow_of_nonneg (f x).coe_nonneg ha_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (g x).coe_nonneg h1a_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (f x).coe_nonneg _),
      ← ENNReal.ofReal_add hnum_nn
        (mul_nonneg (Real.rpow_nonneg (f x).coe_nonneg _) (Real.rpow_nonneg (g x).coe_nonneg _)),
      ← ENNReal.ofReal_mul α.coe_nonneg, ← ENNReal.ofReal_mul h1a_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg α.coe_nonneg (f x).coe_nonneg)
        (mul_nonneg h1a_pos.le (g x).coe_nonneg)]
    congr 1; ring
  have hrhs_lt : (α : ℝ≥0∞) * la Set.univ + ENNReal.ofReal (1 - (α : ℝ)) * μ Set.univ < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top (measure_lt_top la _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩
  have hlhs_lt := hmaster.trans_lt hrhs_lt
  have hW_lt : ∫⁻ x, w x ∂ν < ∞ := (ENNReal.add_lt_top.mp hlhs_lt).2
  have hT_lt : tsallisDiv α la μ < ∞ := by
    have hmul_lt := (ENNReal.add_lt_top.mp hlhs_lt).1
    by_contra htop
    rw [not_lt_top_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1a_pos).ne'] at hmul_lt
    exact lt_irrefl ∞ hmul_lt
  have htr := congrArg ENNReal.toReal hmaster
  rw [ENNReal.toReal_add (ENNReal.add_lt_top.mp hlhs_lt).1.ne hW_lt.ne,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top la _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h1a_pos.le, ENNReal.coe_toReal] at htr
  rw [renyiDiv_of_ne (ENNReal.coe_ne_zero.mpr hα0.ne') (ENNReal.coe_ne_one.mpr hα1.ne)
      ENNReal.coe_ne_top,
    ENNReal.coe_toReal, hH_int,
    lintegral_exp_mul_prod_poissonPPLaw_finite ν hH_meas hw_meas c hembed,
    ite_eq_right hW_lt.ne, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_mul, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hT_lt.ne]
  congr 1; dsimp only [c]
  field_simp [h1a_pos.ne', sub_ne_zero.mpr ha_lt1.ne]; linarith

private lemma renyiDiv_one_lt_poissonPPLaw_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] {α : ℝ≥0} (hα1 : 1 < α) :
    renyiDiv (α : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv α la μ := by
  have ha_gt1 : 1 < (α : ℝ) := NNReal.coe_lt_coe.mpr hα1
  have ha_pos : 0 < (α : ℝ) := zero_lt_one.trans ha_gt1
  have ha1_pos : 0 < (α : ℝ) - 1 := sub_pos.mpr ha_gt1
  by_cases hla : la ≪ μ
  · let φ : S → ℝ≥0 := fun x ↦ (la.rnDeriv μ x).toNNReal
    have hφ : Measurable φ := (Measure.measurable_rnDeriv la μ).ennreal_toNNReal
    have hla_nn : la = μ.withDensity (fun x ↦ (φ x : ℝ≥0∞)) :=
      withDensity_rnDeriv_nnreal_of_ac hla
    let F := poissonFiniteLikelihoodRatio (fun x ↦ (φ x : ℝ)) μ
    have hF_meas : Measurable F :=
      measurable_poissonFiniteLikelihoodRatio (NNReal.continuous_coe.measurable.comp hφ) μ
    have hPla := poissonPPLaw_eq_withDensity_nnreal hφ hla_nn
    let w : S → ℝ≥0∞ := fun x ↦ (φ x : ℝ≥0∞) ^ (α : ℝ)
    have hw_meas : Measurable w := hφ.coe_nnreal_ennreal.pow_const _
    let H : PointPattern S → ℝ≥0∞ := fun η ↦ F η ^ (α : ℝ)
    have hH_meas : Measurable H := hF_meas.pow_const _
    have hH_int : hellingerIntegral (α : ℝ) (poissonPPLaw la) (poissonPPLaw μ) =
        ∫⁻ η, H η ∂poissonPPLaw μ := by
      rw [hPla, hellingerIntegral_withDensity hF_meas.aemeasurable ha_pos]
    let c : ℝ := (α : ℝ) * ((μ Set.univ).toReal - (la Set.univ).toReal)
    have hembed (n : ℕ) (xs : Fin n → S) :
        H (pointPatternEmbed n xs) = ENNReal.ofReal (Real.exp c) * ∏ i : Fin n, w (xs i) := by
      dsimp only [H, F, w, c]
      rw [poissonFiniteLikelihoodRatio_embed_nnreal hφ hla_nn n xs,
        ENNReal.mul_rpow_of_nonneg _ _ ha_pos.le, finset_prod_rpow_of_nonneg _ _ ha_pos.le,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        mul_comm ((μ Set.univ).toReal - (la Set.univ).toReal) (α : ℝ)]
    have hts_meas : Measurable fun x ↦ tsallisIntegrand α (φ x) 1 :=
      (measurable_tsallisIntegrand α).comp (hφ.prodMk measurable_const)
    have hmaster : ENNReal.ofReal ((α : ℝ) - 1) * tsallisDiv α la μ + (α : ℝ≥0∞) * la Set.univ =
        (∫⁻ x, w x ∂μ) + ENNReal.ofReal ((α : ℝ) - 1) * μ Set.univ := by
      have hla_int : ∫⁻ x, (φ x : ℝ≥0∞) ∂μ = la Set.univ := by
        rw [hla_nn, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rw [tsallisDiv_eq_lintegral_of_ac α hφ hla_nn,
        ← lintegral_const_mul _ hts_meas, ← hla_int,
        ← lintegral_const_mul _ hφ.coe_nnreal_ennreal,
        ← lintegral_add_left (hts_meas.const_mul _),
        show ENNReal.ofReal ((α : ℝ) - 1) * μ Set.univ =
          ∫⁻ _ : S, ENNReal.ofReal ((α : ℝ) - 1) ∂μ by rw [lintegral_const, mul_comm],
        ← lintegral_add_left hw_meas]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [w]
      rcases eq_or_ne (φ x) 0 with hx0 | hx0
      · simp [hx0, tsallisIntegrand_of_one_lt hα1, ENNReal.zero_rpow_of_pos ha_pos]
      · rw [tsallisIntegrand_of_one_lt hα1, ite_eq_right hx0, ite_eq_right one_ne_zero,
          ← ENNReal.ofReal_mul ha1_pos.le, ← ENNReal.ofReal_coe_nnreal (p := α),
          ← ENNReal.ofReal_coe_nnreal (p := φ x),
          ENNReal.ofReal_rpow_of_nonneg (φ x).coe_nonneg ha_pos.le,
          ← ENNReal.ofReal_mul α.coe_nonneg,
          ← ENNReal.ofReal_add
            (mul_nonneg ha1_pos.le (tsallisReal_nonneg_of_one_lt hα1 zero_lt_one))
            (mul_nonneg α.coe_nonneg (φ x).coe_nonneg),
          ← ENNReal.ofReal_add (Real.rpow_nonneg (φ x).coe_nonneg _) ha1_pos.le]
        congr 1
        simp only [NNReal.coe_one, mul_one, Real.one_rpow]
        field_simp [sub_ne_zero.mpr ha_gt1.ne]; ring
    rw [renyiDiv_of_ne (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans hα1).ne')
        (ENNReal.coe_ne_one.mpr hα1.ne') ENNReal.coe_ne_top,
      ENNReal.coe_toReal, hH_int,
      lintegral_exp_mul_prod_poissonPPLaw_finite μ hH_meas hw_meas c hembed]
    by_cases hW : ∫⁻ x, w x ∂μ = ∞
    · rw [ite_eq_left hW, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr ha1_pos),
        EReal.toENNReal_top]
      rw [hW, top_add] at hmaster
      symm; by_contra hT_ne
      have hlhs_lt : ENNReal.ofReal ((α : ℝ) - 1) * tsallisDiv α la μ +
          (α : ℝ≥0∞) * la Set.univ < ∞ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lt_top_iff_ne_top.mpr hT_ne),
          ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top (measure_lt_top la _)⟩
      exact hlhs_lt.ne hmaster
    · rw [ite_eq_right hW, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
        ← EReal.coe_mul, EReal.real_coe_toENNReal]
      have hrhs_lt : (∫⁻ x, w x ∂μ) + ENNReal.ofReal ((α : ℝ) - 1) * μ Set.univ < ∞ :=
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hW,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩
      have hlhs_lt := hmaster.trans_lt hrhs_lt
      have hT_lt : tsallisDiv α la μ < ∞ := by
        have hmul_lt := (ENNReal.add_lt_top.mp hlhs_lt).1
        by_contra htop
        rw [not_lt_top_iff.mp htop,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha1_pos).ne'] at hmul_lt
        exact lt_irrefl ∞ hmul_lt
      have htr := congrArg ENNReal.toReal hmaster
      rw [ENNReal.toReal_add (ENNReal.add_lt_top.mp hlhs_lt).1.ne
          (ENNReal.add_lt_top.mp hlhs_lt).2.ne,
        ENNReal.toReal_add hW (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ha1_pos.le, ENNReal.coe_toReal] at htr
      rw [← ENNReal.ofReal_toReal hT_lt.ne]
      congr 1; dsimp only [c]; field_simp [ha1_pos.ne']; linarith
  · have hP_not_ac : ¬ poissonPPLaw la ≪ poissonPPLaw μ :=
      mt absolutelyContinuous_of_poissonPPLaw_absolutelyContinuous hla
    rw [renyiDiv_of_ne (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans hα1).ne')
        (ENNReal.coe_ne_one.mpr hα1.ne') ENNReal.coe_ne_top,
      ENNReal.coe_toReal, hellingerIntegral_of_one_lt_of_not_ac ha_gt1 hP_not_ac,
      ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr ha1_pos), EReal.toENNReal_top]
    symm
    let ν : Measure S := la + μ
    obtain ⟨f, g, hf, hg, hla_nn, hmu_nn⟩ := exists_add_nnreal_densities la μ
    have hE_ne0 : ν {x | 0 < f x ∧ g x = 0} ≠ 0 := fun h0 ↦ by
      have hac_wd := (withDensity_coe_absolutelyContinuous_iff_ref_null hf hg).mpr h0
      rw [← hla_nn, ← hmu_nn] at hac_wd
      exact hla hac_wd
    have hE_meas : MeasurableSet {x : S | 0 < f x ∧ g x = 0} :=
      (measurableSet_lt measurable_const hf).inter (measurableSet_eq_fun hg measurable_const)
    rw [tsallisDiv_eq_lintegral_of_densities α hf hg hla_nn hmu_nn, ← top_le_iff]
    calc
      ∞ = ∞ * ν {x | 0 < f x ∧ g x = 0} := (ENNReal.top_mul hE_ne0).symm
      _ = ∫⁻ _ in {x | 0 < f x ∧ g x = 0}, ∞ ∂ν := (setLIntegral_const _ ∞).symm
      _ = ∫⁻ x in {x | 0 < f x ∧ g x = 0}, tsallisIntegrand α (f x) (g x) ∂ν :=
          setLIntegral_congr_fun hE_meas fun x ⟨hfx, hgx⟩ ↦ by
            rw [tsallisIntegrand_of_one_lt hα1, ite_eq_right hfx.ne', ite_eq_left hgx]
      _ ≤ ∫⁻ x, tsallisIntegrand α (f x) (g x) ∂ν := setLIntegral_le_lintegral _ _

private lemma renyiDiv_one_poissonPPLaw_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] :
    renyiDiv 1 (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv 1 la μ := by
  let a : ℕ → ℝ≥0 := fun k ↦ 1 - ((k : ℝ≥0) + 2)⁻¹
  have ha_pos (k : ℕ) : 0 < a k := by
    dsimp only [a]
    refine tsub_pos_iff_lt.mpr (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (show (1 : ℝ) < (k : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ha_lt1 (k : ℕ) : a k < 1 :=
    tsub_lt_self zero_lt_one (inv_pos.mpr (by positivity))
  have ha_mono : Monotone a := fun j k hjk ↦
    tsub_le_tsub_left (inv_anti₀ (by positivity) (by gcongr)) 1
  have ha_tendsto : Tendsto (fun k ↦ (a k : ℝ≥0∞)) atTop (𝓝[<] (1 : ℝ≥0∞)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ ENNReal.coe_lt_one_iff.mpr (ha_lt1 k))
    have hreal : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have hcoe : (fun k : ℕ ↦ (a k : ℝ≥0∞)) =
        fun k : ℕ ↦ ENNReal.ofReal ((1 : ℝ) - ((k : ℝ) + 2)⁻¹) := by
      ext k
      have hk_le : (((k : ℝ≥0) + 2)⁻¹ : ℝ≥0) ≤ 1 := (tsub_pos_iff_lt.mp (ha_pos k)).le
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1; dsimp only [a]; rw [NNReal.coe_sub hk_le]; simp
    rw [hcoe, ← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  have hlhs : Tendsto (fun k ↦ renyiDiv (a k : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ))
      atTop (𝓝 (renyiDiv 1 (poissonPPLaw la) (poissonPPLaw μ))) :=
    tendsto_renyiDiv_nhdsLT_one.comp ha_tendsto
  let f : S → ℝ≥0 := fun x ↦ (la.rnDeriv (la + μ) x).toNNReal
  let g : S → ℝ≥0 := fun x ↦ (μ.rnDeriv (la + μ) x).toNNReal
  have hf : Measurable f := (Measure.measurable_rnDeriv la (la + μ)).ennreal_toNNReal
  have hg : Measurable g := (Measure.measurable_rnDeriv μ (la + μ)).ennreal_toNNReal
  let Φ : ℕ → S → ℝ≥0∞ :=
    fun k x ↦ renyiDiv (a k : ℝ≥0∞) (poissonMeasure (f x)) (poissonMeasure (g x))
  have hΦ_meas (k : ℕ) : Measurable (Φ k) := by
    rw [show Φ k = fun x ↦ tsallisIntegrand (a k) (f x) (g x) from
      funext fun x ↦ renyiDiv_poissonMeasure (a k) (f x) (g x)]
    exact (measurable_tsallisIntegrand (a k)).comp (hf.prodMk hg)
  have hΦ_mono : Monotone Φ := fun j k hjk x ↦
    renyiDiv_mono (ENNReal.coe_le_coe.mpr (ha_mono hjk))
  have hts_sup : tsallisDiv 1 la μ = ⨆ k, tsallisDiv (a k) la μ := by
    rw [tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure_add 1 la μ]
    have hpt (x : S) : renyiDiv (1 : ℝ≥0∞) (poissonMeasure (f x)) (poissonMeasure (g x)) =
        ⨆ k, Φ k x :=
      tendsto_nhds_unique (tendsto_renyiDiv_nhdsLT_one.comp ha_tendsto)
        (tendsto_atTop_iSup fun j k hjk ↦ hΦ_mono hjk x)
    simp_rw [ENNReal.coe_one]
    change (∫⁻ x, renyiDiv (1 : ℝ≥0∞) (poissonMeasure (f x)) (poissonMeasure (g x)) ∂(la + μ)) = _
    rw [lintegral_congr hpt, lintegral_iSup hΦ_meas hΦ_mono]
    congr 1; ext k
    exact (tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure_add (a k) la μ).symm
  have hrhs : Tendsto (fun k ↦ tsallisDiv (a k) la μ) atTop (𝓝 (tsallisDiv 1 la μ)) :=
    hts_sup ▸ tendsto_atTop_iSup fun j k hjk ↦ tsallisDiv_mono (ha_mono hjk)
  have heq_seq : (fun k ↦ renyiDiv (a k : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ)) =
      fun k ↦ tsallisDiv (a k) la μ :=
    funext fun k ↦ renyiDiv_lt_one_poissonPPLaw_of_isFiniteMeasure (ha_pos k) (ha_lt1 k)
  rw [heq_seq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- For any finite intensity measures `la` and `μ` on `S` and every order `α : ℝ≥0`, the Rényi
divergence of `poissonPPLaw la` and `poissonPPLaw μ` equals the Tsallis divergence
`tsallisDiv α la μ`. -/
theorem renyiDiv_poissonPPLaw_of_isFiniteMeasure {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] (α : ℝ≥0) :
    renyiDiv (α : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv α la μ := by
  rcases eq_or_ne α 0 with rfl | hα0
  · simpa only [ENNReal.coe_zero] using renyiDiv_zero_poissonPPLaw_of_isFiniteMeasure
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact renyiDiv_lt_one_poissonPPLaw_of_isFiniteMeasure (pos_iff_ne_zero.mpr hα0) hlt
  · simpa only [ENNReal.coe_one] using renyiDiv_one_poissonPPLaw_of_isFiniteMeasure
  · exact renyiDiv_one_lt_poissonPPLaw_of_isFiniteMeasure hgt

end FiniteRenyi

/-! ### 3. Rényi, Kullback–Leibler, and Hellinger formulas for $\sigma$-finite Poisson PPs -/

section SigmaFiniteDivergences

variable {S : Type*} [MeasurableSpace S]

/-- For $\sigma$-finite intensity measures `la` and `μ` on `S` and any positive finite order
`0 < α`, the Rényi divergence `renyiDiv α (poissonPPLaw la) (poissonPPLaw μ)` equals the Tsallis
divergence `tsallisDiv α la μ`. -/
theorem renyiDiv_poissonPPLaw {la μ : Measure S} [SigmaFinite la] [SigmaFinite μ]
    {α : ℝ≥0} (hα : 0 < α) :
    renyiDiv (α : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv α la μ := by
  let ν : Measure S := la + μ
  obtain ⟨Sseq, hmeas, hdisj, hunion, hfin⟩ := exists_measurable_partition_measure_lt_top ν
  let e := partitionDecompEquiv hmeas hdisj hunion
  rw [← renyiDiv_map_measurableEquiv (α : ℝ≥0∞) e,
    map_partitionDecompEquiv_poissonPPLaw la hmeas hdisj hunion,
    map_partitionDecompEquiv_poissonPPLaw μ hmeas hdisj hunion,
    renyiDiv_infinitePi _ _ (ENNReal.coe_pos.mpr hα) ENNReal.coe_ne_top]
  obtain ⟨f, g, hf, hg, hla_nn, hmu_nn⟩ := exists_add_nnreal_densities la μ
  have hpiece (n : ℕ) :
      renyiDiv (α : ℝ≥0∞) (poissonPPLawOn la (hmeas n)) (poissonPPLawOn μ (hmeas n)) =
        ∫⁻ x in Sseq n, tsallisIntegrand α (f x) (g x) ∂ν := by
    let _ : IsFiniteMeasure (la.restrict (Sseq n)) :=
      isFiniteMeasure_restrict.mpr (le_self_add.trans_lt (hfin n)).ne
    let _ : IsFiniteMeasure (μ.restrict (Sseq n)) :=
      isFiniteMeasure_restrict.mpr (le_add_self.trans_lt (hfin n)).ne
    let _ : IsFiniteMeasure (ν.restrict (Sseq n)) := isFiniteMeasure_restrict.mpr (hfin n).ne
    have hla_res : la.restrict (Sseq n) =
        (ν.restrict (Sseq n)).withDensity (fun x ↦ (f x : ℝ≥0∞)) := by
      rw [hla_nn, restrict_withDensity (hmeas n)]
    have hmu_res : μ.restrict (Sseq n) =
        (ν.restrict (Sseq n)).withDensity (fun x ↦ (g x : ℝ≥0∞)) := by
      rw [hmu_nn, restrict_withDensity (hmeas n)]
    rw [← renyiDiv_map_of_comap (α : ℝ≥0∞) (f := Subtype.val) rfl,
      map_val_poissonPPLawOn, map_val_poissonPPLawOn,
      renyiDiv_poissonPPLaw_of_isFiniteMeasure α,
      tsallisDiv_eq_lintegral_of_densities α hf hg hla_res hmu_res]
  simp_rw [hpiece]
  rw [← lintegral_iUnion hmeas hdisj, hunion, setLIntegral_univ,
    tsallisDiv_eq_lintegral_of_densities α hf hg hla_nn hmu_nn]

/-- If `tsallisDiv β la μ < ∞` for some `0 < β`, then the order-zero Rényi divergence
`renyiDiv 0 (poissonPPLaw la) (poissonPPLaw μ)` also equals `tsallisDiv 0 la μ`. -/
theorem renyiDiv_zero_poissonPPLaw_of_tsallisDiv_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] {β : ℝ≥0} (hβ : 0 < β) (hfin : tsallisDiv β la μ < ∞) :
    renyiDiv 0 (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv 0 la μ := by
  let u : ℕ → ℝ≥0 := fun k ↦ β * ((k : ℝ≥0) + 2)⁻¹
  have hu_pos (k : ℕ) : 0 < u k := mul_pos hβ (inv_pos.mpr (by positivity))
  have hu_le (k : ℕ) : u k ≤ β :=
    mul_le_of_le_one_right zero_le (inv_le_one_of_one_le₀
      (by exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have hu_nnreal : Tendsto u atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [u] using hinv.const_mul (β : ℝ)
  have hu_ennreal : Tendsto (fun k ↦ (u k : ℝ≥0∞)) atTop (𝓝[>] (0 : ℝ≥0∞)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((ENNReal.continuous_coe.tendsto 0).comp hu_nnreal)
      (Eventually.of_forall fun k ↦ ENNReal.coe_pos.mpr (hu_pos k))
  have hlhs : Tendsto (fun k ↦ renyiDiv (u k : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ))
      atTop (𝓝 (renyiDiv 0 (poissonPPLaw la) (poissonPPLaw μ))) :=
    tendsto_renyiDiv_nhdsGT_zero.comp hu_ennreal
  have h0_fin : tsallisDiv 0 la μ < ∞ := (tsallisDiv_mono zero_le).trans_lt hfin
  have hu_fin (k : ℕ) : tsallisDiv (u k) la μ < ∞ := (tsallisDiv_mono (hu_le k)).trans_lt hfin
  have hrhs : Tendsto (fun k ↦ tsallisDiv (u k) la μ) atTop (𝓝 (tsallisDiv 0 la μ)) :=
    ((continuousOn_tsallisDiv la μ 0 h0_fin).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_nnreal
        (Eventually.of_forall hu_fin))
  have heq : (fun k ↦ renyiDiv (u k : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ)) =
      fun k ↦ tsallisDiv (u k) la μ :=
    funext fun k ↦ renyiDiv_poissonPPLaw (hu_pos k)
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Existential wrapper for `renyiDiv_zero_poissonPPLaw_of_tsallisDiv_lt_top`: if there exists
`β > 0` with `tsallisDiv β la μ < ∞`, then `renyiDiv 0 (poissonPPLaw la) (poissonPPLaw μ) =
tsallisDiv 0 la μ`. -/
theorem renyiDiv_zero_poissonPPLaw_of_exists_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (h : ∃ β : ℝ≥0, 0 < β ∧ tsallisDiv β la μ < ∞) :
    renyiDiv 0 (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv 0 la μ := by
  obtain ⟨β, hβ, hfin⟩ := h
  exact renyiDiv_zero_poissonPPLaw_of_tsallisDiv_lt_top hβ hfin

/-- For $\sigma$-finite intensity measures `la` and `μ` on `S`, the Kullback–Leibler divergence
`klDiv (poissonPPLaw la) (poissonPPLaw μ)` equals the unit-order Tsallis divergence
`tsallisDiv 1 la μ`. -/
theorem klDiv_poissonPPLaw (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    klDiv (poissonPPLaw la) (poissonPPLaw μ) = tsallisDiv 1 la μ := by
  rw [← renyiDiv_one, ← ENNReal.coe_one, renyiDiv_poissonPPLaw zero_lt_one]

/-- Explicit density integral formula for the Kullback–Leibler divergence of $\sigma$-finite
Poisson point pattern distributions `poissonPPLaw la` and `poissonPPLaw μ` with measurable
densities `f, g : S → ℝ≥0` relative to an arbitrary reference measure `ν` on `S` (without
requiring `ν` itself to be $\sigma$-finite). -/
theorem klDiv_poissonPPLaw_of_densities {la μ : Measure S} [SigmaFinite la] [SigmaFinite μ]
    {ν : Measure S} {f g : S → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    klDiv (poissonPPLaw la) (poissonPPLaw μ) =
      ∫⁻ x, (if f x = 0 then (g x : ℝ≥0∞) else if g x = 0 then ∞
        else ENNReal.ofReal ((f x : ℝ) * Real.log ((f x : ℝ) / (g x : ℝ)) +
          (g x : ℝ) - (f x : ℝ))) ∂ν := by
  let U : Set S := {x | 0 < f x + g x}
  have hU : MeasurableSet U := measurableSet_lt measurable_const (hf.add hg)
  have hsum_wd : la + μ = ν.withDensity (fun x ↦ ((f x + g x : ℝ≥0) : ℝ≥0∞)) := by
    rw [hla, hmu, ← withDensity_add_left hf.coe_nnreal_ennreal]
    exact withDensity_congr_ae (Eventually.of_forall fun x ↦ (ENNReal.coe_add (f x) (g x)).symm)
  let B : ℕ → Set S :=
    fun n ↦ spanningSets (la + μ) n ∩ {x | ((n : ℝ≥0) + 1)⁻¹ ≤ f x + g x}
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_spanningSets (la + μ) n).inter (measurableSet_le measurable_const (hf.add hg))
  have hB_fin (n : ℕ) : ν (B n) < ∞ := by
    have hn_ne0 : ((n : ℝ≥0) + 1) ≠ 0 :=
      (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'
    have hc_ne0 : ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (inv_ne_zero hn_ne0)
    have hmul_le : ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) * ν (B n) ≤
        (la + μ) (spanningSets (la + μ) n) := by
      calc
        ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) * ν (B n) =
            ∫⁻ _ in B n, ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) ∂ν :=
          (setLIntegral_const (B n) _).symm
        _ ≤ ∫⁻ x in B n, ((f x + g x : ℝ≥0) : ℝ≥0∞) ∂ν :=
            setLIntegral_mono' (hB_meas n) fun x hx ↦ ENNReal.coe_le_coe.mpr hx.2
        _ = (la + μ) (B n) := by rw [hsum_wd, withDensity_apply _ (hB_meas n)]
        _ ≤ (la + μ) (spanningSets (la + μ) n) := measure_mono inter_subset_left
    have hmul_lt := hmul_le.trans_lt (measure_spanningSets_lt_top (la + μ) n)
    by_contra htop
    rw [not_lt_top_iff.mp htop, ENNReal.mul_top hc_ne0] at hmul_lt
    exact lt_irrefl ∞ hmul_lt
  have hνU_sf : SigmaFinite (ν.restrict U) := ⟨⟨{
    set := fun n ↦ B n ∪ Uᶜ
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.restrict_apply ((hB_meas n).union hU.compl)]
      have hsub : (B n ∪ Uᶜ) ∩ U ⊆ B n := fun x ⟨hx1, hxU⟩ ↦
        hx1.elim id (fun hxUc ↦ False.elim (hxUc hxU))
      exact (measure_mono hsub).trans_lt (hB_fin n)
    spanning := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hxU : x ∈ U
      · have hx_pos : 0 < (f x + g x : ℝ) := NNReal.coe_pos.mpr hxU
        obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp (iUnion_spanningSets (la + μ) ▸ mem_univ x)
        obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((f x + g x : ℝ)⁻¹)
        let n := max k₁ k₂
        refine ⟨n, Or.inl ⟨monotone_spanningSets (la + μ) (le_max_left k₁ k₂) hk₁, ?_⟩⟩
        change ((n : ℝ≥0) + 1)⁻¹ ≤ f x + g x
        rw [← NNReal.coe_le_coe]
        have hk₂_lt : ((f x + g x : ℝ)⁻¹) < (n : ℝ) + 1 := by
          have : (k₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right k₁ k₂)
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        simpa using (inv_le_comm₀ hn_pos hx_pos).mpr hk₂_lt.le
      · exact ⟨0, Or.inr hxU⟩
  }⟩⟩
  have hwd_restrict (h : S → ℝ≥0) (hle : ∀ x, h x ≤ f x + g x) :
      ν.withDensity (fun x ↦ (h x : ℝ≥0∞)) =
        (ν.restrict U).withDensity (fun x ↦ (h x : ℝ≥0∞)) := by
    rw [← restrict_withDensity hU]
    ext A hA
    rw [Measure.restrict_apply hA, withDensity_apply _ hA, withDensity_apply _ (hA.inter hU),
      ← lintegral_indicator hA, ← lintegral_indicator (hA.inter hU)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxA : x ∈ A
    · by_cases hxU : x ∈ U
      · simp [hxA, hxU]
      · have hfg0 : f x + g x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hxU)
        have h0 : h x = 0 := nonpos_iff_eq_zero.mp (hfg0 ▸ hle x)
        simp [hxA, hxU, h0]
    · simp [hxA]
  have hlaU := hla.trans (hwd_restrict f fun _ ↦ le_self_add)
  have hmuU := hmu.trans (hwd_restrict g fun _ ↦ le_add_self)
  rw [klDiv_poissonPPLaw, tsallisDiv_one_of_densities hf hg hlaU hmuU, ← lintegral_indicator hU]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxU : x ∈ U
  · exact indicator_of_mem hxU _
  · have hfg0 : f x + g x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hxU)
    simp [hxU, (add_eq_zero.mp hfg0).1, (add_eq_zero.mp hfg0).2]

/-- Squared Hellinger distance formula for $\sigma$-finite Poisson point pattern distributions:
$H^2(P_\lambda, P_\mu) = 1 - \exp(-H^2(\lambda, \mu))$. -/
theorem ehellingerSq_poissonPPLaw (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    ehellingerSq (poissonPPLaw la) (poissonPPLaw μ) =
      1 - EReal.exp (-(ehellingerSq la μ : EReal)) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by norm_num
  rw [ehellingerSq_eq_one_sub_exp_half_renyiDiv, h12,
    renyiDiv_poissonPPLaw (by norm_num : (0 : ℝ≥0) < 1 / 2),
    tsallisDiv_half_eq_two_mul_ehellingerSq, ← h12, ← mul_assoc, one_div,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- `ENNReal.expNeg` form of `ehellingerSq_poissonPPLaw`:
`ehellingerSq (poissonPPLaw la) (poissonPPLaw μ) = 1 - (ENNReal.expNeg (ehellingerSq la μ) : ℝ≥0∞)`.
-/
theorem ehellingerSq_poissonPPLaw_eq_sub_expNeg (la μ : Measure S)
    [SigmaFinite la] [SigmaFinite μ] :
    ehellingerSq (poissonPPLaw la) (poissonPPLaw μ) =
      1 - (ENNReal.expNeg (ehellingerSq la μ) : ℝ≥0∞) := by
  rw [ehellingerSq_poissonPPLaw, ENNReal.coe_expNeg]

/-- Extended Hellinger distance formula for $\sigma$-finite Poisson point pattern distributions:
$H(P_\lambda, P_\mu) = (1 - \exp(-H^2(\lambda, \mu)))^{1/2}$. -/
theorem ehellingerDist_poissonPPLaw (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    ehellingerDist (poissonPPLaw la) (poissonPPLaw μ) =
      (1 - EReal.exp (-(ehellingerSq la μ : EReal))) ^ (1 / 2 : ℝ) := by
  rw [ehellingerDist_def, ehellingerSq_poissonPPLaw]

end SigmaFiniteDivergences

/-! ### 4. Absolute continuity via Tsallis divergences and source erratum disproofs -/

section TsallisACAndErratum

variable {S : Type*} [MeasurableSpace S]

private lemma not_mutuallySingular_of_prob_ac {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] (hac : P ≪ Q) :
    ¬ Q ⟂ₘ P := by
  rintro ⟨B, _, hQB, hPBc⟩
  have h1 : P Set.univ = 0 := union_compl_self B ▸ measure_union_null (hac hQB) hPBc
  exact one_ne_zero (measure_univ.symm.trans h1)

/-- Existential Tsallis characterization of absolute continuity for $\sigma$-finite Poisson point
pattern distributions: `poissonPPLaw la ≪ poissonPPLaw μ` holds if and only if
`tsallisDiv 0 μ la = 0` and there exists `0 < α < ∞` with `tsallisDiv α μ la < ∞`. -/
theorem poissonPPLaw_absolutelyContinuous_iff_exists_tsallisDiv_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] :
    poissonPPLaw la ≪ poissonPPLaw μ ↔
      tsallisDiv 0 μ la = 0 ∧ ∃ α : ℝ≥0, 0 < α ∧ tsallisDiv α μ la < ∞ := by
  refine ⟨fun hac ↦ ?_, fun ⟨h0, α, hα, hfin⟩ ↦ ?_⟩
  · have h0 : tsallisDiv 0 μ la = 0 :=
      absolutelyContinuous_iff_tsallisDiv_zero.mp
        (absolutelyContinuous_of_poissonPPLaw_absolutelyContinuous hac)
    have hrenyi_ne : renyiDiv ((1 / 2 : ℝ≥0) : ℝ≥0∞) (poissonPPLaw μ) (poissonPPLaw la) ≠ ∞ :=
      mt (renyiDiv_eq_top_iff_mutuallySingular (by norm_num)).mp
        (not_mutuallySingular_of_prob_ac hac)
    rw [renyiDiv_poissonPPLaw (by norm_num : (0 : ℝ≥0) < 1 / 2)] at hrenyi_ne
    exact ⟨h0, 1 / 2, by norm_num, hrenyi_ne.lt_top⟩
  · rw [← renyiDiv_zero_eq_zero_iff,
      renyiDiv_zero_poissonPPLaw_of_tsallisDiv_lt_top hα hfin]
    exact h0

/-- Subcritical Tsallis characterization of absolute continuity for $\sigma$-finite Poisson point
pattern distributions: `poissonPPLaw la ≪ poissonPPLaw μ` holds if and only if
`tsallisDiv 0 μ la = 0` and `tsallisDiv α μ la < ∞` for every `α < 1`. -/
theorem poissonPPLaw_absolutelyContinuous_iff_forall_lt_one_tsallisDiv_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] :
    poissonPPLaw la ≪ poissonPPLaw μ ↔
      tsallisDiv 0 μ la = 0 ∧ ∀ α : ℝ≥0, α < 1 → tsallisDiv α μ la < ∞ := by
  refine ⟨fun hac ↦ ?_, fun ⟨h0, hall⟩ ↦
    poissonPPLaw_absolutelyContinuous_iff_exists_tsallisDiv_lt_top.mpr
      ⟨h0, 1 / 2, by norm_num, hall (1 / 2) (by norm_num)⟩⟩
  have h0 : tsallisDiv 0 μ la = 0 :=
    absolutelyContinuous_iff_tsallisDiv_zero.mp
      (absolutelyContinuous_of_poissonPPLaw_absolutelyContinuous hac)
  refine ⟨h0, fun α hα1 ↦ ?_⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · simp [h0]
  · have hne : renyiDiv (α : ℝ≥0∞) (poissonPPLaw μ) (poissonPPLaw la) ≠ ∞ :=
      mt (renyiDiv_eq_top_iff_mutuallySingular (ENNReal.coe_lt_one_iff.mpr hα1)).mp
        (not_mutuallySingular_of_prob_ac hac)
    rw [renyiDiv_poissonPPLaw (pos_iff_ne_zero.mpr hα0)] at hne
    exact hne.lt_top

/-- **Supercritical Tsallis divergence counterexample on `Unit`**: taking `la = 0` and
`μ = Measure.dirac ()` gives finite intensity measures satisfying
`poissonPPLaw la ≪ poissonPPLaw μ` and `tsallisDiv 0 μ la = 0`, while `tsallisDiv α μ la = ∞` for
every supercritical order `1 ≤ α`. -/
theorem exists_poissonPPLaw_ac_and_tsallisDiv_ge_one_eq_top :
    ∃ (la μ : Measure Unit) (_ : IsFiniteMeasure la) (_ : IsFiniteMeasure μ),
      poissonPPLaw la ≪ poissonPPLaw μ ∧ tsallisDiv 0 μ la = 0 ∧
        ∀ α : ℝ≥0, 1 ≤ α → tsallisDiv α μ la = ∞ := by
  let la : Measure Unit := 0
  let μ : Measure Unit := Measure.dirac ()
  refine ⟨la, μ, inferInstance, inferInstance,
    poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure (Measure.AbsolutelyContinuous.zero μ),
    tsallisDiv_zero_right μ, fun α hα ↦ ?_⟩
  have hmu_wd : μ = μ.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) := by simp
  have hla_wd : la = μ.withDensity (fun _ ↦ ((0 : ℝ≥0) : ℝ≥0∞)) := by simp [la]
  rw [tsallisDiv_eq_lintegral_of_densities α measurable_const measurable_const hmu_wd hla_wd,
    lintegral_const, show μ Set.univ = 1 from measure_univ, mul_one]
  rcases eq_or_lt_of_le hα with rfl | hgt
  · simp
  · simp [tsallisIntegrand_of_one_lt hgt]

/-- **Mutually absolutely continuous supercritical Tsallis divergence counterexample on `ℕ`**:
there exist nonzero, mutually absolutely continuous finite intensity measures `la` and `μ` on `ℕ`
such that both `poissonPPLaw la ≪ poissonPPLaw μ` and `poissonPPLaw μ ≪ poissonPPLaw la` hold with
`tsallisDiv 0 μ la = 0`, yet `tsallisDiv α μ la = ∞` for every order `1 ≤ α`. -/
theorem exists_mutuallyAC_finite_poissonPPLaw_and_tsallisDiv_ge_one_eq_top :
    ∃ (la μ : Measure ℕ) (_ : IsFiniteMeasure la) (_ : IsFiniteMeasure μ),
      la ≠ 0 ∧ μ ≠ 0 ∧ la ≪ μ ∧ μ ≪ la ∧
        poissonPPLaw la ≪ poissonPPLaw μ ∧ poissonPPLaw μ ≪ poissonPPLaw la ∧
        tsallisDiv 0 μ la = 0 ∧ ∀ α : ℝ≥0, 1 ≤ α → tsallisDiv α μ la = ∞ := by
  let g : ℕ → ℝ≥0 := fun n ↦ (2⁻¹ : ℝ≥0) ^ (n + 1)
  let f : ℕ → ℝ≥0 := fun n ↦ g n * ⟨Real.exp (-((2 : ℝ) ^ (n + 2))), (Real.exp_pos _).le⟩
  have hg_pos (n : ℕ) : 0 < g n := pow_pos (by norm_num) _
  have hf_pos (n : ℕ) : 0 < f n :=
    mul_pos (hg_pos n) (Subtype.mk_lt_mk.mpr (Real.exp_pos _))
  have hf_le_g (n : ℕ) : f n ≤ g n :=
    mul_le_of_le_one_right zero_le
      (Subtype.mk_le_mk.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hg_tsum : ∑' n : ℕ, (g n : ℝ≥0∞) = 1 := by
    have hcoe (n : ℕ) : (g n : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      dsimp only [g]; rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    simp_rw [hcoe]
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel (by simp) (by simp)]
  let la : Measure ℕ := Measure.count.withDensity (fun n ↦ (f n : ℝ≥0∞))
  let μ : Measure ℕ := Measure.count.withDensity (fun n ↦ (g n : ℝ≥0∞))
  have hμ_univ : μ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, hg_tsum]
  have hμ_fin : IsFiniteMeasure μ := ⟨hμ_univ.trans_lt ENNReal.one_lt_top⟩
  have hla_fin : IsFiniteMeasure la := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
    exact (tsum_le_tsum fun n ↦ ENNReal.coe_le_coe.mpr (hf_le_g n)).trans_lt
      (hg_tsum.trans_lt ENNReal.one_lt_top)⟩
  have hla_ne0 : la ≠ 0 := fun h ↦ by
    have h0 : la Set.univ = 0 := by simp [h]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count] at h0
    exact ((ENNReal.coe_pos.mpr (hf_pos 0)).trans_le
      (le_tsum (fun n : ℕ ↦ (f n : ℝ≥0∞)) 0)).ne' h0
  have hμ_ne0 : μ ≠ 0 := fun h ↦ one_ne_zero (hμ_univ.symm.trans (by simp [h]))
  have hla_ac : la ≪ μ := by
    rw [withDensity_coe_absolutelyContinuous_iff_ref_null .of_discrete .of_discrete]
    have hempty : {n : ℕ | 0 < f n ∧ g n = 0} = ∅ :=
      eq_empty_of_forall_notMem fun n ⟨_, hgn⟩ ↦ (hg_pos n).ne' hgn
    simp [hempty]
  have hμ_ac : μ ≪ la := by
    rw [withDensity_coe_absolutelyContinuous_iff_ref_null .of_discrete .of_discrete]
    have hempty : {n : ℕ | 0 < g n ∧ f n = 0} = ∅ :=
      eq_empty_of_forall_notMem fun n ⟨_, hfn⟩ ↦ (hf_pos n).ne' hfn
    simp [hempty]
  have hts1_top : tsallisDiv 1 μ la = ∞ := by
    rw [tsallisDiv_eq_lintegral_of_densities 1 .of_discrete .of_discrete rfl rfl, lintegral_count]
    refine top_le_iff.mp <|
      (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.trans_le (tsum_le_tsum fun n ↦ ?_)
    rw [tsallisIntegrand_one, ite_eq_right (hg_pos n).ne', ite_eq_right (hf_pos n).ne',
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgn_pos : 0 < (g n : ℝ) := NNReal.coe_pos.mpr (hg_pos n)
    have hratio : (g n : ℝ) / (f n : ℝ) = Real.exp ((2 : ℝ) ^ (n + 2)) := by
      have hf_coe : (f n : ℝ) = (g n : ℝ) * Real.exp (-((2 : ℝ) ^ (n + 2))) := rfl
      rw [hf_coe, div_mul_eq_div_div, div_self hgn_pos.ne', one_div, ← Real.exp_neg, neg_neg]
    have hg_coe : (g n : ℝ) = (2⁻¹ : ℝ) ^ (n + 1) := by simp [g]
    have hg_mul : (g n : ℝ) * (2 : ℝ) ^ (n + 2) = 2 := by
      rw [hg_coe, show n + 2 = (n + 1) + 1 by omega, pow_succ (2 : ℝ) (n + 1), ← mul_assoc,
        ← mul_pow]; norm_num
    have hg_le1 : (g n : ℝ) ≤ 1 := hg_coe ▸ pow_le_one₀ (by norm_num) (by norm_num)
    rw [hratio, Real.log_exp, hg_mul]
    linarith [(f n).coe_nonneg]
  exact ⟨la, μ, hla_fin, hμ_fin, hla_ne0, hμ_ne0, hla_ac, hμ_ac,
    poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure hla_ac,
    poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure hμ_ac,
    absolutelyContinuous_iff_tsallisDiv_zero.mp hla_ac,
    fun α hα ↦ top_le_iff.mp (hts1_top ▸ tsallisDiv_mono hα)⟩

/-- Absolute continuity `poissonPPLaw la ≪ poissonPPLaw μ` for $\sigma$-finite intensity measures
`la` and `μ` does not in general imply `tsallisDiv 0 μ la = 0` together with finiteness of
`tsallisDiv α μ la` for all orders `α : ℝ≥0`. -/
theorem not_forall_tsallisDiv_lt_top_of_poissonPPLaw_ac :
    ¬ (∀ (la μ : Measure ℕ) [SigmaFinite la] [SigmaFinite μ],
      poissonPPLaw la ≪ poissonPPLaw μ →
        tsallisDiv 0 μ la = 0 ∧ ∀ α : ℝ≥0, tsallisDiv α μ la < ∞) := by
  intro hall
  obtain ⟨la, μ, _, _, _, _, _, _, hPac, _, _, htop⟩ :=
    exists_mutuallyAC_finite_poissonPPLaw_and_tsallisDiv_ge_one_eq_top
  exact ((hall la μ hPac).2 1).ne (htop 1 le_rfl)

end TsallisACAndErratum

/-! ### 5. Hellinger absolute continuity, Kakutani's dichotomy, and dominating Poisson PPs -/

section HellingerKakutaniAndDomination

variable {S : Type*} [MeasurableSpace S]

private lemma ehellingerDist_lt_top_iff_sq {la μ : Measure S} :
    ehellingerDist la μ < ∞ ↔ ehellingerSq la μ < ∞ := by
  rw [ehellingerDist_def, lt_top_iff_ne_top, lt_top_iff_ne_top, not_iff_not,
    ENNReal.rpow_eq_top_iff]; simp

private lemma ehellingerDist_eq_top_iff_sq {la μ : Measure S} :
    ehellingerDist la μ = ∞ ↔ ehellingerSq la μ = ∞ := by
  rw [ehellingerDist_def, ENNReal.rpow_eq_top_iff]; simp

/-- Hellinger characterization of absolute continuity for $\sigma$-finite Poisson point pattern
distributions: `poissonPPLaw la ≪ poissonPPLaw μ` holds if and only if `la ≪ μ` and
`ehellingerDist la μ < ∞`. -/
theorem poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] :
    poissonPPLaw la ≪ poissonPPLaw μ ↔ la ≪ μ ∧ ehellingerDist la μ < ∞ := by
  have hhalf : tsallisDiv (1 / 2) μ la < ∞ ↔ ehellingerDist la μ < ∞ := by
    rw [tsallisDiv_half_eq_two_mul_ehellingerSq, ehellingerSq_comm, ehellingerDist_lt_top_iff_sq]
    refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top h⟩
    by_contra htop
    rw [not_lt_top_iff.mp htop, ENNReal.mul_top two_ne_zero] at h
    exact lt_irrefl ∞ h
  refine ⟨fun hac ↦ ?_, fun ⟨hla, hH⟩ ↦ ?_⟩
  · obtain ⟨h0, hall⟩ :=
      poissonPPLaw_absolutelyContinuous_iff_forall_lt_one_tsallisDiv_lt_top.mp hac
    exact ⟨absolutelyContinuous_iff_tsallisDiv_zero.mpr h0,
      hhalf.mp (hall (1 / 2) (by norm_num))⟩
  · exact poissonPPLaw_absolutelyContinuous_iff_exists_tsallisDiv_lt_top.mpr
      ⟨absolutelyContinuous_iff_tsallisDiv_zero.mp hla, 1 / 2, by norm_num, hhalf.mpr hH⟩

/-- Hellinger characterization of mutual singularity for $\sigma$-finite Poisson point pattern
distributions: `poissonPPLaw la ⟂ₘ poissonPPLaw μ` holds if and only if
`ehellingerDist la μ = ∞`. -/
theorem poissonPPLaw_mutuallySingular_iff_ehellingerDist_eq_top {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] :
    poissonPPLaw la ⟂ₘ poissonPPLaw μ ↔ ehellingerDist la μ = ∞ := by
  rw [← renyiDiv_eq_top_iff_mutuallySingular (α := ((1 / 2 : ℝ≥0) : ℝ≥0∞)) (by norm_num),
    renyiDiv_poissonPPLaw (by norm_num : (0 : ℝ≥0) < 1 / 2),
    tsallisDiv_half_eq_two_mul_ehellingerSq, ehellingerDist_eq_top_iff_sq, ENNReal.mul_eq_top]
  simp

/-- **Kakutani's dichotomy for Poisson point pattern distributions**: if $\sigma$-finite intensity
measures `la` and `μ` are mutually absolutely continuous, then `poissonPPLaw la` and
`poissonPPLaw μ` are mutually absolutely continuous when `ehellingerDist la μ < ∞` and mutually
singular when `ehellingerDist la μ = ∞`, so in particular they are always either mutually
absolutely continuous or mutually singular. -/
theorem poissonPPLaw_kakutani_dichotomy {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ) (hμ : μ ≪ la) :
    ((poissonPPLaw la ≪ poissonPPLaw μ ∧ poissonPPLaw μ ≪ poissonPPLaw la) ↔
        ehellingerDist la μ < ∞) ∧
      (poissonPPLaw la ⟂ₘ poissonPPLaw μ ↔ ehellingerDist la μ = ∞) ∧
      ((poissonPPLaw la ≪ poissonPPLaw μ ∧ poissonPPLaw μ ≪ poissonPPLaw la) ∨
        poissonPPLaw la ⟂ₘ poissonPPLaw μ) := by
  have hac_iff : (poissonPPLaw la ≪ poissonPPLaw μ ∧ poissonPPLaw μ ≪ poissonPPLaw la) ↔
      ehellingerDist la μ < ∞ := by
    rw [poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top,
      poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top, ehellingerDist_comm μ la]
    exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hla, h⟩, ⟨hμ, h⟩⟩⟩
  refine ⟨hac_iff, poissonPPLaw_mutuallySingular_iff_ehellingerDist_eq_top, ?_⟩
  rcases lt_or_eq_of_le (le_top : ehellingerDist la μ ≤ ∞) with hlt | heq
  · exact Or.inl (hac_iff.mpr hlt)
  · exact Or.inr (poissonPPLaw_mutuallySingular_iff_ehellingerDist_eq_top.mpr heq)

private lemma dominating_midpoint_ac_and_sq {la μ ν : Measure S}
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {f g h : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞)))
    (hh_val : ∀ x, (h x : ℝ) = (1 / 4 : ℝ) * (Real.sqrt (f x : ℝ) + Real.sqrt (g x : ℝ)) ^ 2) :
    la ≪ ν.withDensity (fun x ↦ (h x : ℝ≥0∞)) ∧
      ehellingerSq la (ν.withDensity (fun x ↦ (h x : ℝ≥0∞))) = 4⁻¹ * ehellingerSq la μ := by
  have hla_ξ : la ≪ ν.withDensity (fun x ↦ (h x : ℝ≥0∞)) := by
    rw [hla, withDensity_coe_absolutelyContinuous_iff_ref_null hf hh]
    have hempty : {x : S | 0 < f x ∧ h x = 0} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hfx, hhx⟩ ↦ by
        have hpos : 0 < (h x : ℝ) := by
          rw [hh_val x]
          have hsf : 0 < Real.sqrt (f x : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hfx)
          have hsg : 0 ≤ Real.sqrt (g x : ℝ) := Real.sqrt_nonneg _
          positivity
        exact hpos.ne' (NNReal.coe_eq_zero.mpr hhx)
    simp [hempty]
  refine ⟨hla_ξ, ?_⟩
  rw [ehellingerSq_eq_lintegral_of_densities hf hh hla rfl,
    ehellingerSq_eq_lintegral_of_densities hf hg hla hmu, ← mul_assoc,
    mul_comm (4⁻¹ : ℝ≥0∞) 2⁻¹, mul_assoc, ← lintegral_const_mul (4⁻¹ : ℝ≥0∞) (by fun_prop)]
  congr 1; refine lintegral_congr fun x ↦ ?_
  have hsqrt_h :
      Real.sqrt (h x : ℝ) = (1 / 2 : ℝ) * (Real.sqrt (f x : ℝ) + Real.sqrt (g x : ℝ)) := by
    rw [hh_val x, show (1 / 4 : ℝ) * (Real.sqrt (f x : ℝ) + Real.sqrt (g x : ℝ)) ^ 2 =
        ((1 / 2 : ℝ) * (Real.sqrt (f x : ℝ) + Real.sqrt (g x : ℝ))) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt_h, show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **Existence of a common dominating Poisson point pattern distribution**: for $\sigma$-finite
intensity measures `la` and `μ` on `S`, there exists a $\sigma$-finite intensity measure `ξ` on `S`
such that `poissonPPLaw la ≪ poissonPPLaw ξ` and `poissonPPLaw μ ≪ poissonPPLaw ξ` if and only if
`ehellingerDist la μ < ∞`. -/
theorem exists_dominating_poissonPPLaw_iff {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] :
    (∃ (ξ : Measure S) (_ : SigmaFinite ξ),
      poissonPPLaw la ≪ poissonPPLaw ξ ∧ poissonPPLaw μ ≪ poissonPPLaw ξ) ↔
      ehellingerDist la μ < ∞ := by
  refine ⟨fun ⟨ξ, _, hlaξ, hμξ⟩ ↦ ?_, fun hH ↦ ?_⟩
  · have h1 := (poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top.mp hlaξ).2
    have h2 := (poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top.mp hμξ).2
    rw [ehellingerDist_comm μ ξ] at h2
    exact (ehellingerDist_triangle la ξ μ).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  · let ν : Measure S := la + μ
    obtain ⟨f, g, hf, hg, hla_nn, hmu_nn⟩ := exists_add_nnreal_densities la μ
    let h : S → ℝ≥0 := fun x ↦
      ⟨(1 / 4 : ℝ) * (Real.sqrt (f x : ℝ) + Real.sqrt (g x : ℝ)) ^ 2, by positivity⟩
    have hh : Measurable h :=
      (measurable_const.mul
        (((Real.continuous_sqrt.measurable.comp (NNReal.continuous_coe.measurable.comp hf)).add
          (Real.continuous_sqrt.measurable.comp
            (NNReal.continuous_coe.measurable.comp hg))).pow_const 2)).subtype_mk
    let ξ : Measure S := ν.withDensity (fun x ↦ (h x : ℝ≥0∞))
    obtain ⟨hla_ξ, hSq_laξ⟩ := dominating_midpoint_ac_and_sq hf hg hh hla_nn hmu_nn fun _ ↦ rfl
    obtain ⟨hμ_ξ, hSq_μξ⟩ := dominating_midpoint_ac_and_sq hg hf hh hmu_nn hla_nn fun x ↦ by
      change (1 / 4 : ℝ) * (Real.sqrt (f x : ℝ) + Real.sqrt (g x : ℝ)) ^ 2 = _
      ring
    have h4_lt : 4⁻¹ * ehellingerSq la μ < ∞ :=
      ENNReal.mul_lt_top (by simp) (ehellingerDist_lt_top_iff_sq.mp hH)
    rw [ehellingerSq_comm μ la] at hSq_μξ
    exact ⟨ξ, inferInstance,
      poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top.mpr
        ⟨hla_ξ, ehellingerDist_lt_top_iff_sq.mpr (hSq_laξ.trans_lt h4_lt)⟩,
      poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top.mpr
        ⟨hμ_ξ, ehellingerDist_lt_top_iff_sq.mpr (hSq_μξ.trans_lt h4_lt)⟩⟩

/-- Both `poissonPPLaw la` and `poissonPPLaw μ` are absolutely continuous with respect to
`poissonPPLaw (la + μ)` if and only if
`ehellingerDist la (la + μ) + ehellingerDist μ (la + μ) < ∞`. -/
theorem poissonPPLaw_ac_add_iff {la μ : Measure S} [SigmaFinite la] [SigmaFinite μ] :
    poissonPPLaw la ≪ poissonPPLaw (la + μ) ∧ poissonPPLaw μ ≪ poissonPPLaw (la + μ) ↔
      ehellingerDist la (la + μ) + ehellingerDist μ (la + μ) < ∞ := by
  have hla : la ≪ la + μ := Measure.AbsolutelyContinuous.rfl.add_right μ
  have hμ : μ ≪ la + μ := Measure.AbsolutelyContinuous.rfl.add_right' la
  rw [poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top,
    poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top, ENNReal.add_lt_top]
  exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨hla, h.1⟩, ⟨hμ, h.2⟩⟩⟩

/-- Closed-form squared Hellinger distance between a $\sigma$-finite measure `la` and `2 • la`:
$H^2(\lambda, 2\lambda) = \frac{1}{2}(\sqrt{2} - 1)^2 \lambda(S)$. -/
theorem ehellingerSq_two_smul (la : Measure S) [SigmaFinite la] :
    ehellingerSq la ((2 : ℝ≥0∞) • la) =
      2⁻¹ * ENNReal.ofReal ((Real.sqrt 2 - 1) ^ 2) * la Set.univ := by
  have hla_wd : la = la.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) := by simp
  have h2_wd : (2 : ℝ≥0∞) • la = la.withDensity (fun _ ↦ ((2 : ℝ≥0) : ℝ≥0∞)) := by
    ext A hA
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hA, setLIntegral_const]; rfl
  let _ : SigmaFinite ((2 : ℝ≥0∞) • la) := h2_wd ▸ inferInstance
  rw [ehellingerSq_eq_lintegral_of_densities measurable_const measurable_const hla_wd h2_wd,
    lintegral_const, ← mul_assoc]
  congr 3
  simp only [NNReal.coe_one, Real.sqrt_one, NNReal.coe_ofNat]; ring

/-- For any infinite $\sigma$-finite measure `la` (`la Set.univ = ∞`), `ehellingerDist la la = 0`
yet `¬ poissonPPLaw la ≪ poissonPPLaw (la + la)`, showing that `ehellingerDist la μ < ∞` is
strictly weaker than domination by `poissonPPLaw (la + μ)`. -/
theorem not_poissonPPLaw_ac_add_self_of_measure_univ_eq_top {la : Measure S}
    [SigmaFinite la] (htop : la Set.univ = ∞) :
    ehellingerDist la la = 0 ∧ ¬ poissonPPLaw la ≪ poissonPPLaw (la + la) := by
  refine ⟨ehellingerDist_self la, fun hac ↦ ?_⟩
  have hSq_lt := ehellingerDist_lt_top_iff_sq.mp
    (poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top.mp hac).2
  rw [← two_smul ℝ≥0∞ la, ehellingerSq_two_smul la, htop] at hSq_lt
  have hsqrt : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hc_ne0 : 2⁻¹ * ENNReal.ofReal ((Real.sqrt 2 - 1) ^ 2) ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (sub_pos.mpr hsqrt))).ne'
  rw [ENNReal.mul_top hc_ne0] at hSq_lt
  exact lt_irrefl ∞ hSq_lt

/-- For finite intensity measures `la` and `μ`, `poissonPPLaw (la + μ)` always dominates both
`poissonPPLaw la` and `poissonPPLaw μ`. -/
theorem poissonPPLaw_ac_add_of_isFiniteMeasure (la μ : Measure S)
    [IsFiniteMeasure la] [IsFiniteMeasure μ] :
    poissonPPLaw la ≪ poissonPPLaw (la + μ) ∧ poissonPPLaw μ ≪ poissonPPLaw (la + μ) :=
  ⟨poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure
      (Measure.AbsolutelyContinuous.rfl.add_right μ),
    poissonPPLaw_absolutelyContinuous_of_isFiniteMeasure
      (Measure.AbsolutelyContinuous.rfl.add_right' la)⟩

/-- **Intended-domain infinite-intensity witness on $(\mathbb{R}, \mathrm{Leb})$**: taking
$\lambda = \mathrm{Leb}$ and $\mu = (1 + e^{-x^2}) \, \mathrm{Leb}$ yields distinct infinite
$\sigma$-finite intensity measures on $\mathbb{R}$ with $0 < H(\lambda, \mu) < \infty$ and
$0 < \mathrm{KL}(P_\lambda \Vert P_\mu) < \infty$ that admit a common dominating Poisson point
pattern distribution $P_\xi$, whereas $P_\lambda$ is mutually singular (and hence not absolutely
continuous) with respect to $P_{\lambda + \mu}$. -/
theorem exists_dominating_poissonPPLaw_volume_real :
    ∃ (la μ : Measure ℝ) (_ : SigmaFinite la) (_ : SigmaFinite μ),
      la Set.univ = ∞ ∧ μ Set.univ = ∞ ∧ la ≠ μ ∧
        0 < ehellingerDist la μ ∧ ehellingerDist la μ < ∞ ∧
        0 < klDiv (poissonPPLaw la) (poissonPPLaw μ) ∧
        klDiv (poissonPPLaw la) (poissonPPLaw μ) < ∞ ∧
        (∃ (ξ : Measure ℝ) (_ : SigmaFinite ξ),
          poissonPPLaw la ≪ poissonPPLaw ξ ∧ poissonPPLaw μ ≪ poissonPPLaw ξ) ∧
        ¬ poissonPPLaw la ≪ poissonPPLaw (la + μ) ∧
        poissonPPLaw la ⟂ₘ poissonPPLaw (la + μ) := by
  let φ : ℝ → ℝ≥0 := fun x ↦ ⟨1 + Real.exp (-(x ^ 2)), by positivity⟩
  have hφ_meas : Measurable φ :=
    (continuous_const.add (Real.continuous_exp.comp (continuous_pow 2).neg)).measurable.subtype_mk
  let la : Measure ℝ := volume
  let μ : Measure ℝ := volume.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  have hla_top : la Set.univ = ∞ := by simp [la]
  have hla_le_μ : la ≤ μ := Measure.le_iff.mpr fun B hB ↦ by
    rw [← setLIntegral_one B, withDensity_apply _ hB]
    exact setLIntegral_mono' hB fun x _ ↦ by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hμ_top : μ Set.univ = ∞ := top_le_iff.mp (hla_top ▸ hla_le_μ Set.univ)
  have hla_ne_μ : la ≠ μ := fun heq ↦ by
    have hB : μ (Icc (0 : ℝ) 1) = la (Icc (0 : ℝ) 1) := by rw [heq]
    have hμB : μ (Icc (0 : ℝ) 1) =
        la (Icc (0 : ℝ) 1) + ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂la := by
      rw [withDensity_apply _ measurableSet_Icc, ← setLIntegral_one (Icc (0 : ℝ) 1),
        ← lintegral_add_left measurable_const]
      refine setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]; rfl
    rw [hμB] at hB
    have h0_int : ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂la = 0 :=
      (ENNReal.add_right_inj (by simp [la] : la (Icc (0 : ℝ) 1) ≠ ∞)).mp
        (hB.trans (add_zero _).symm)
    have hlow : ENNReal.ofReal (Real.exp (-1)) * la (Icc (0 : ℝ) 1) ≤
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂la := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Icc fun x ⟨hx0, hx1⟩ ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
    exact ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (by simp [la] : (0 : ℝ≥0∞) < la (Icc (0 : ℝ) 1)).ne').trans_le hlow).ne' h0_int
  have hgauss_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂la < ∞ := by
    rw [show (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2)))) =
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-1 * x ^ 2)) from funext fun _ ↦ by ring_nf,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq zero_lt_one)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hla_wd : la = la.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) := by simp [la]
  have hSq_lt_top : ehellingerSq la μ < ∞ := by
    rw [ehellingerSq_eq_lintegral_of_densities measurable_const hφ_meas hla_wd rfl]
    refine ENNReal.mul_lt_top (by simp)
      ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt hgauss_lt_top)
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + Real.exp (-(x ^ 2))) :=
      Real.one_le_sqrt.mpr (by linarith [(Real.exp_pos (-(x ^ 2))).le])
    have hprod : (1 - Real.sqrt (1 + Real.exp (-(x ^ 2)))) ^ 2 ≤
        (Real.sqrt (1 + Real.exp (-(x ^ 2))) - 1) *
          (Real.sqrt (1 + Real.exp (-(x ^ 2))) + 1) := by
      rw [show (1 - Real.sqrt (1 + Real.exp (-(x ^ 2)))) ^ 2 =
          (Real.sqrt (1 + Real.exp (-(x ^ 2))) - 1) *
            (Real.sqrt (1 + Real.exp (-(x ^ 2))) - 1) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsqrt_ge)
    simp only [NNReal.coe_one, Real.sqrt_one]
    exact hprod.trans_eq
      (by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.exp (-(x ^ 2)))])
  have hH_lt_top : ehellingerDist la μ < ∞ := ehellingerDist_lt_top_iff_sq.mpr hSq_lt_top
  have hH_pos : 0 < ehellingerDist la μ :=
    pos_iff_ne_zero.mpr (mt ehellingerDist_eq_zero_iff.mp hla_ne_μ)
  have hSq_ne0 : ehellingerSq la μ ≠ 0 := mt ehellingerSq_eq_zero_iff.mp hla_ne_μ
  have hP_ne : poissonPPLaw la ≠ poissonPPLaw μ := fun hPeq ↦ by
    have h0 : ehellingerSq (poissonPPLaw la) (poissonPPLaw μ) = 0 := by simp [hPeq]
    rw [ehellingerSq_poissonPPLaw_eq_sub_expNeg] at h0
    exact (tsub_pos_of_lt (ENNReal.expNeg_lt_one hSq_ne0)).ne' h0
  have hkl_pos : 0 < klDiv (poissonPPLaw la) (poissonPPLaw μ) := by
    rw [← renyiDiv_one]
    exact pos_iff_ne_zero.mpr (mt (renyiDiv_eq_zero_iff one_ne_zero).mp hP_ne)
  have hkl_lt_top : klDiv (poissonPPLaw la) (poissonPPLaw μ) < ∞ := by
    rw [klDiv_poissonPPLaw_of_densities measurable_const hφ_meas hla_wd rfl]
    refine (lintegral_mono fun x ↦ ?_).trans_lt hgauss_lt_top
    have hφ_pos : 0 < (φ x : ℝ) := by change 0 < 1 + Real.exp (-(x ^ 2)); positivity
    rw [ite_eq_right (one_ne_zero : (1 : ℝ≥0) ≠ 0), ite_eq_right (NNReal.coe_ne_zero.mp hφ_pos.ne')]
    refine ENNReal.ofReal_le_ofReal ?_
    change (1 : ℝ) * Real.log ((1 : ℝ) / (1 + Real.exp (-(x ^ 2)))) +
      (1 + Real.exp (-(x ^ 2))) - (1 : ℝ) ≤ Real.exp (-(x ^ 2))
    rw [one_mul, one_div, Real.log_inv]
    linarith [Real.log_nonneg (by linarith [(Real.exp_pos (-(x ^ 2))).le] :
      1 ≤ 1 + Real.exp (-(x ^ 2)))]
  have hsum_wd : la + μ = la.withDensity (fun x ↦ ((1 + φ x : ℝ≥0) : ℝ≥0∞)) := by
    conv_lhs => rw [hla_wd]
    rw [← withDensity_add_left measurable_const]
    exact withDensity_congr_ae (Eventually.of_forall fun x ↦ (ENNReal.coe_add 1 (φ x)).symm)
  have hSq_add_top : ehellingerSq la (la + μ) = ∞ := by
    rw [ehellingerSq_eq_lintegral_of_densities measurable_const
      (measurable_const.add hφ_meas) hla_wd hsum_wd]
    have hsqrt2 : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hpt (x : ℝ) : ENNReal.ofReal ((Real.sqrt 2 - 1) ^ 2) ≤
        ENNReal.ofReal
          ((Real.sqrt ((1 : ℝ≥0) : ℝ) - Real.sqrt ((1 + φ x : ℝ≥0) : ℝ)) ^ 2) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hφ_coe : (φ x : ℝ) = 1 + Real.exp (-(x ^ 2)) := rfl
      simp only [NNReal.coe_one, NNReal.coe_add, Real.sqrt_one, hφ_coe]
      have hge2 : Real.sqrt 2 ≤ Real.sqrt (1 + (1 + Real.exp (-(x ^ 2)))) :=
        Real.sqrt_le_sqrt (by linarith [(Real.exp_pos (-(x ^ 2))).le])
      rw [show (1 - Real.sqrt (1 + (1 + Real.exp (-(x ^ 2))))) ^ 2 =
          (Real.sqrt (1 + (1 + Real.exp (-(x ^ 2)))) - 1) ^ 2 by ring]
      exact pow_le_pow_left₀ (sub_pos.mpr hsqrt2).le (by linarith) 2
    have hlow : 2⁻¹ * (ENNReal.ofReal ((Real.sqrt 2 - 1) ^ 2) * la Set.univ) ≤
        2⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal
          ((Real.sqrt ((1 : ℝ≥0) : ℝ) - Real.sqrt ((1 + φ x : ℝ≥0) : ℝ)) ^ 2) ∂la := by
      gcongr; rw [← lintegral_const]; exact lintegral_mono hpt
    refine top_le_iff.mp (le_trans ?_ hlow)
    rw [hla_top, ENNReal.mul_top
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (sub_pos.mpr hsqrt2))).ne',
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)]
  have hH_add_top : ehellingerDist la (la + μ) = ∞ := ehellingerDist_eq_top_iff_sq.mpr hSq_add_top
  exact ⟨la, μ, inferInstance, inferInstance, hla_top, hμ_top, hla_ne_μ, hH_pos, hH_lt_top,
    hkl_pos, hkl_lt_top, exists_dominating_poissonPPLaw_iff.mpr hH_lt_top,
    fun hac ↦ hH_add_top.not_lt
      (poissonPPLaw_absolutelyContinuous_iff_ehellingerDist_lt_top.mp hac).2,
    poissonPPLaw_mutuallySingular_iff_ehellingerDist_eq_top.mpr hH_add_top⟩

end HellingerKakutaniAndDomination

end Papers.arxiv_2404_00294

end
