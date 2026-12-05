module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00709.ODEComparisonHelpers
public import Papers.arxiv_2404_00709.ResiduumSDE
public import Papers.arxiv_2404_00709.ShellQuadraticVariations

/-!
# Second-Moment Evolution and A Priori Bounds for $\tilde\phi$ and $\tilde\sigma$

Formalizes Steps 1 and 2 of Section 3 (`\label{sec:proofs}`, revisiting Lemma 4 of
Chatzigeorgiou–Morfe–Otto–Wang) of Morfe–Otto–Wagner:
1. **Step 1 (`\label{adda01}`, `\label{adda02}`)**:
   - `proxyCorrector_secondMoment_eq`: exact evolution identity
     $$\mathbb{E}|\tilde\phi_t|^2 - \mathbb{E}|\tilde\phi_s|^2
       = \int_s^t \left(\frac{\varepsilon^2}{2\tilde\lambda(v)^2}\mathbb{E}|\tilde\phi_v|^2 +
         \frac{\varepsilon^2 L(v)^2}{\tilde\lambda(v)^2}\right) dv.$$
   - `proxyCorrector_secondMoment_le`: integrating-factor bound
     $\mathbb{E}|\tilde\phi_s|^2 \le 8\varepsilon^2 L(s)^2 / \tilde\lambda(s)^2$ for
     $\varepsilon^2 \le 1$.
2. **Step 2 (`\label{adda04}`, `\label{adda05}`)**:
   - `proxyFluxCorrector_secondMoment_eq`: exact evolution identity
     $$\mathbb{E}|\tilde\sigma_t|^2 - \mathbb{E}|\tilde\sigma_s|^2
       = \int_s^t \left(\frac{\varepsilon^2}{2\tilde\lambda(v)^2}\mathbb{E}|\tilde\sigma_v|^2 +
         2\varepsilon^2 \frac{\mathbb{E}[\tilde\sigma_v \cdot J\tilde\phi_v]}{\tilde\lambda(v)} +
         \varepsilon^2 L(v)^2 + \varepsilon^2 \mathbb{E}|\tilde\phi_v|^2\right) dv.$$
   - `proxyFluxCorrector_secondMoment_le`: Young's inequality + integrating-factor bound
     $\mathbb{E}|\tilde\sigma_s|^2 \le 75\varepsilon^2 L(s)^2$ for $\varepsilon^2 \le 1$.

## Main declarations

* `Papers.«arxiv-2404.00709».proxyCorrector_secondMoment_eq`,
  `Papers.«arxiv-2404.00709».proxyCorrector_secondMoment_le`,
  `Papers.«arxiv-2404.00709».proxyFluxCorrector_secondMoment_eq`,
  `Papers.«arxiv-2404.00709».proxyFluxCorrector_secondMoment_le`.

## Source correspondence

* `7009527.tex`: Section 3 (`\label{wr36}`, `\label{adda01}`,
  `\label{adda02}`, `\label{adda04}`, `\label{adda05}`).

## Notes

* In `7009527.tex` (`\label{adda04}`, line 858), the final term is
  printed as `+ \varepsilon^2 \mathbb{E}|\phi|^2 ds` instead of
  `+ \varepsilon^2 \mathbb{E}|\tilde\phi|^2 ds` as derived in line 911;
  `proxyFluxCorrector_secondMoment_eq` formalizes the derived identity with $\tilde\phi$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2404_00709

/-! ### 1. Step 1 (`\label{adda01}`, `\label{adda02}`): Second moment of $\tilde\phi$ -/

section StepOne

private lemma proxyCorrector_sq_drift_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (φ : Fin 2 → ℝ) (v : ℝ≥0) :
    (2 * φ 0 * 0 + ∑ k : κ, (ε * (dφ 0 k v + ∑ i : Fin 2, φ i * gradDφ k v i 0)) ^ 2) +
      (2 * φ 1 * 0 + ∑ k : κ, (ε * (dφ 1 k v + ∑ i : Fin 2, φ i * gradDφ k v i 1)) ^ 2) =
      ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq φ +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
  obtain ⟨_, _, hpar_dφ, _, _, _, _⟩ := hIso v
  have h18b00 := quadVar_partialDφ_eq hH hIso hSh v 0 0
  have h18b01 := quadVar_partialDφ_eq hH hIso hSh v 0 1
  have h18b11 := quadVar_partialDφ_eq hH hIso hSh v 1 1
  have h18c := quadVar_dφ_eq hH hIso hSh v
  have hlam_ne : (effDiffProxy ε (v : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
  have hsum_dφ : ∑ k : κ, (dφ 0 k v ^ 2 + dφ 1 k v ^ 2) =
      (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
    rw [eq_div_iff hlam_ne, ← h18c]
    simp only [Fin.sum_univ_two, covRate_apply, sq]
    rw [← Finset.sum_add_distrib, mul_comm]
  have hg00 : ∑ k : κ, (gradDφ k v 0 0 ^ 2 + gradDφ k v 0 1 ^ 2) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hlam_ne), mul_comm]
    simpa only [Fin.sum_univ_two, sq, ite_true] using h18b00
  have hg11 : ∑ k : κ, (gradDφ k v 1 0 ^ 2 + gradDφ k v 1 1 ^ 2) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hlam_ne), mul_comm]
    simpa only [Fin.sum_univ_two, sq, ite_true] using h18b11
  have hg01 : ∑ k : κ, (gradDφ k v 0 0 * gradDφ k v 1 0 + gradDφ k v 0 1 * gradDφ k v 1 1) = 0 := by
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    have h := h18b01
    simp only [Fin.sum_univ_two, h0, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hlam_ne)
  have hp00 : ∑ k : κ, dφ 0 k v * gradDφ k v 0 0 = 0 := by
    simpa only [covRate_apply] using hpar_dφ 0 0 0
  have hp01 : ∑ k : κ, dφ 1 k v * gradDφ k v 0 1 = 0 := by
    simpa only [covRate_apply] using hpar_dφ 1 0 1
  have hp10 : ∑ k : κ, dφ 0 k v * gradDφ k v 1 0 = 0 := by
    simpa only [covRate_apply] using hpar_dφ 0 1 0
  have hp11 : ∑ k : κ, dφ 1 k v * gradDφ k v 1 1 = 0 := by
    simpa only [covRate_apply] using hpar_dφ 1 1 1
  have hexp :
      (2 * φ 0 * 0 + ∑ k : κ, (ε * (dφ 0 k v + ∑ i : Fin 2, φ i * gradDφ k v i 0)) ^ 2) +
      (2 * φ 1 * 0 + ∑ k : κ, (ε * (dφ 1 k v + ∑ i : Fin 2, φ i * gradDφ k v i 1)) ^ 2) =
      ε ^ 2 * ∑ k : κ, (dφ 0 k v ^ 2 + dφ 1 k v ^ 2) +
      2 * ε ^ 2 * φ 0 * (∑ k : κ, dφ 0 k v * gradDφ k v 0 0 +
        ∑ k : κ, dφ 1 k v * gradDφ k v 0 1) +
      2 * ε ^ 2 * φ 1 * (∑ k : κ, dφ 0 k v * gradDφ k v 1 0 +
        ∑ k : κ, dφ 1 k v * gradDφ k v 1 1) +
      ε ^ 2 * (φ 0) ^ 2 * ∑ k : κ, (gradDφ k v 0 0 ^ 2 + gradDφ k v 0 1 ^ 2) +
      ε ^ 2 * (φ 1) ^ 2 * ∑ k : κ, (gradDφ k v 1 0 ^ 2 + gradDφ k v 1 1 ^ 2) +
      2 * ε ^ 2 * φ 0 * φ 1 *
        ∑ k : κ, (gradDφ k v 0 0 * gradDφ k v 1 0 + gradDφ k v 0 1 * gradDφ k v 1 1) := by
    simp only [mul_zero, zero_add, mul_add, Fin.sum_univ_two, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, hsum_dφ, hg00, hg11, hg01, hp00, hp01, hp10, hp11]
  simp only [vecNormSq_apply]
  ring

private lemma isMultiItoProcess_vecNormSq_proxyCorrector {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    {φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hφ : IsProxyCorrectorSDE ε dφ gradDφ φTil)
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hφ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * φTil s ω j *
          (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j)))) :
    IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun v ω ↦ vecNormSq (φTil v ω))
      (fun _ ↦ 0 ^ 2 + 0 ^ 2)
      (fun v ω ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2)
      (fun k v ω ↦ ∑ j : Fin 2, 2 * φTil v ω j *
        (ε * (dφ j k v + ∑ i : Fin 2, φTil v ω i * gradDφ k v i j))) := by
  let P := multiWienerMeasure κ
  have hsq_loc := (isMultiLocalItoProcess_sq (hφ 0)).add (isMultiLocalItoProcess_sq (hφ 1))
  have hpred_x : IsStronglyPredictable (multiWienerFiltration κ)
      (fun v ω ↦ vecNormSq (φTil v ω)) := by
    convert hsq_loc.isStronglyPredictable_X using 1
    ext v ω; rw [vecNormSq_apply]; dsimp only [Pi.add_apply]
  have hpred_drift : IsStronglyPredictable (multiWienerFiltration κ)
      (fun v ω ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) := by
    convert hsq_loc.isStronglyPredictable_drift using 1
    ext v ω
    exact (proxyCorrector_sq_drift_eq hH hIso hSh (φTil v ω) v).symm
  have hsq_congr := hsq_loc.congr_ae hpred_x hpred_drift
    (fun k ↦ (hφ_diff_bi k).isStronglyPredictable)
    (.of_forall fun ω v ↦ by dsimp only [Pi.add_apply]; rw [vecNormSq_apply])
    (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun v ↦
      proxyCorrector_sq_drift_eq hH hIso hSh (φTil v _) v)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp only [Fin.sum_univ_two])
  refine isMultiLocalItoProcess_to_isMultiItoProcess hsq_congr
    stronglyMeasurable_const (memLp_const _) hφ2_lp ?_ hφ_diff_bi
  refine ⟨hpred_drift, fun T ↦ ?_⟩
  have hterm1 := (hφ2_bi.const_mul (ε ^ 2 / 2)).memLp_timeMeasure T
  have hterm2 := ((brownianIntegrable_const_iff (ℱ := multiWienerFiltration κ) (P := P)).mpr
    ⟨stronglyMeasurable_const, memLp_const (ε ^ 2 * (scaleL (T : ℝ)) ^ 2)⟩).memLp_timeMeasure T
  have hsum_mem := hterm1.add hterm2
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine hsum_mem.mono
    ((hpred_drift.mono (Filtration.predictable_le_prod _)).aestronglyMeasurable) ?_
  filter_upwards
    [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
    with ⟨v, ω⟩ hv
  dsimp only [Function.uncurry, Pi.add_apply]
  have h1_le : 1 ≤ (effDiffProxy ε (v : ℝ)) ^ 2 := one_le_effDiffProxy_sq v.coe_nonneg
  have hv_nn : 0 ≤ vecNormSq (φTil v ω) := vecNormSq_nonneg _
  have hpos1 : 0 ≤ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) :=
    mul_nonneg (div_nonneg (sq_nonneg ε) (by linarith)) hv_nn
  have hpos2 : 0 ≤ ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg _)) (by linarith)
  rw [Real.norm_of_nonneg (add_nonneg hpos1 hpos2), Real.norm_of_nonneg (by positivity)]
  have hb1 : ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) ≤
      ε ^ 2 / 2 * vecNormSq (φTil v ω) := by
    have hdiv : ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) ≤ ε ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg ε) zero_lt_two (by linarith)
    exact mul_le_mul_of_nonneg_right hdiv hv_nn
  have hb2 : ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 ≤
      ε ^ 2 * (scaleL (T : ℝ)) ^ 2 := by
    have hL_le : scaleL (v : ℝ) ≤ scaleL (T : ℝ) :=
      Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr hv.2)
    have hL_sq : (scaleL (v : ℝ)) ^ 2 ≤ (scaleL (T : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (scaleL_pos _).le hL_le 2
    calc ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2
        ≤ ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg ε) (sq_nonneg _)) zero_lt_one h1_le
      _ = ε ^ 2 * (scaleL (v : ℝ)) ^ 2 := div_one _
      _ ≤ ε ^ 2 * (scaleL (T : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hL_sq (sq_nonneg ε)
  linarith

/-- **Step 1 evolution identity (`\label{adda01}`)**: for the proxy corrector $\tilde\phi$ solving
$d\tilde\phi = \varepsilon(1 + \tilde\phi^i\partial_i)d\phi$, $\tilde\phi|_{s=0} = 0$
(`\label{wr04}`),
$$\mathbb{E}|\tilde\phi_t|^2 - \mathbb{E}|\tilde\phi_s|^2
  = \int_s^t \left(\frac{\varepsilon^2}{2\tilde\lambda(v)^2}\mathbb{E}|\tilde\phi_v|^2 +
    \frac{\varepsilon^2 L(v)^2}{\tilde\lambda(v)^2}\right) dv.$$ -/
theorem proxyCorrector_secondMoment_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    {φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hφ : IsProxyCorrectorSDE ε dφ gradDφ φTil)
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hφ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * φTil s ω j *
          (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, vecNormSq (φTil t ω) ∂multiWienerMeasure κ) -
      (∫ ω, vecNormSq (φTil s ω) ∂multiWienerMeasure κ) =
      ∫ v in Ioc s t,
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) *
            (∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ) +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) ∂nnvolume := by
  let P := multiWienerMeasure κ
  have hito := isMultiItoProcess_vecNormSq_proxyCorrector hH hIso hSh hφ hφ2_lp hφ2_bi hφ_diff_bi
  rw [integral_sub_eq_of_isMultiItoProcess hito hst]
  refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
  have hint_v : Integrable (fun ω ↦ vecNormSq (φTil v ω)) P := (hφ2_lp v).integrable one_le_two
  rw [integral_add (hint_v.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

/-- **Step 1 a priori bound (`\label{adda02}`)**: for $0 \le \varepsilon^2 \le 1$ and all $s \ge 0$,
$$\mathbb{E}|\tilde\phi_s|^2 \le 8 \varepsilon^2 \frac{L(s)^2}{\tilde\lambda(s)^2}.$$ -/
theorem proxyCorrector_secondMoment_le {κ : Type*} [Fintype κ] {ε : ℝ} (hε : ε ^ 2 ≤ 1)
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    {φTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hφ : IsProxyCorrectorSDE ε dφ gradDφ φTil)
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hφ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * φTil s ω j *
          (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))))
    (s : ℝ≥0) :
    (∫ ω, vecNormSq (φTil s ω) ∂multiWienerMeasure κ) ≤
      8 * ε ^ 2 * (scaleL (s : ℝ)) ^ 2 / (effDiffProxy ε (s : ℝ)) ^ 2 := by
  let P := multiWienerMeasure κ
  have hito := isMultiItoProcess_vecNormSq_proxyCorrector hH hIso hSh hφ hφ2_lp hφ2_bi hφ_diff_bi
  have hW_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hM0 : ∫ ω, vecNormSq (φTil 0 ω) ∂P = 0 := by
    have heq := hito.integral_eq hW_cont 0
    rw [Set.Ioc_self, setIntegral_empty] at heq
    simpa only [zero_add, add_zero, sq, zero_mul, integral_zero] using heq
  rcases eq_or_ne ε 0 with rfl | hε_ne
  · have hsub := proxyCorrector_secondMoment_eq hH hIso hSh hφ hφ2_lp hφ2_bi hφ_diff_bi
      (zero_le (a := s))
    change (∫ ω, vecNormSq (φTil s ω) ∂P) - (∫ ω, vecNormSq (φTil 0 ω) ∂P) = _ at hsub
    rw [hM0, sub_zero] at hsub
    simpa only [sq, zero_mul, mul_zero, zero_div, zero_add, integral_zero] using hsub.le
  let M (r : ℝ) : ℝ := ∫ ω, vecNormSq (φTil r.toNNReal ω) ∂P
  let R (r : ℝ) : ℝ := ε ^ 2 * (scaleL r) ^ 2 / (effDiffProxy ε r) ^ 2
  have hM_cont : ContinuousOn M (Ici 0) :=
    ((continuous_integral_of_isMultiItoProcess hito).comp continuous_real_toNNReal).continuousOn
  have hR_cont : ContinuousOn R (Ici 0) := by
    refine (continuousOn_const.mul (Real.continuous_exp.continuousOn.pow 2)).div ?_ fun r hr ↦
      pow_ne_zero 2 (effDiffProxy_ne_zero hr)
    exact (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.pow 2
  have hM_eq : ∀ t : ℝ, 0 ≤ t →
      M t = ∫ v in (0 : ℝ)..t, ((1 / 2) * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v) := by
    intro t ht
    have hsub := proxyCorrector_secondMoment_eq hH hIso hSh hφ hφ2_lp hφ2_bi hφ_diff_bi
      (zero_le (a := t.toNNReal))
    change (∫ ω, vecNormSq (φTil t.toNNReal ω) ∂P) -
      (∫ ω, vecNormSq (φTil 0 ω) ∂P) = _ at hsub
    rw [hM0, sub_zero] at hsub
    have hcont_g : ContinuousOn (fun v : ℝ ↦
        (1 / 2) * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v) (Icc 0 (t.toNNReal : ℝ)) := by
      refine ((continuousOn_const.div ?_ fun v (hv : v ∈ Icc 0 (t.toNNReal : ℝ)) ↦
        (one_add_sq_mul_pos hv.1).ne').mul (hM_cont.mono Icc_subset_Ici_self)).add
        (hR_cont.mono Icc_subset_Ici_self)
      fun_prop
    have hint_eq := setIntegral_Ioc_nnvolume_eq_intervalIntegral t.toNNReal hcont_g
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
    have hfn_eq : ∀ v : ℝ≥0,
        ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, vecNormSq (φTil v ω) ∂P) +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 =
        (1 / 2) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ) := by
      intro v
      dsimp only [M, R]
      rw [Real.toNNReal_coe, effDiffProxy_sq v.coe_nonneg]
      have hne : 1 + ε ^ 2 * (v : ℝ) ≠ 0 := (one_add_sq_mul_pos v.coe_nonneg).ne'
      field_simp [hne]
    have hsub' : M (t.toNNReal : ℝ) =
        ∫ v in Ioc 0 t.toNNReal,
          (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, vecNormSq (φTil v ω) ∂P) +
            ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) ∂nnvolume := by
      dsimp only [M]
      rw [Real.toNNReal_coe]
      exact hsub
    rw [← hcoe, hsub']
    simp_rw [hfn_eq]
    exact hint_eq
  have hcomp := rpow_ode_integral_eq_bound hε_ne hM_cont hR_cont hM_eq (s : ℝ) s.coe_nonneg
  have hM_s : M (s : ℝ) = ∫ ω, vecNormSq (φTil s ω) ∂P := by
    dsimp only [M]; rw [Real.toNNReal_coe]
  rw [hM_s] at hcomp
  let x : ℝ := (effDiffProxy ε (s : ℝ)) ^ 2
  have hx1 : 1 ≤ x := one_le_effDiffProxy_sq s.coe_nonneg
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
  have hα_ge : 2 ≤ 2 / ε ^ 2 := by
    rw [le_div_iff₀ hε2_pos]; linarith
  have hL_x : (scaleL (s : ℝ)) ^ 2 = Real.exp (2 / ε ^ 2 * (x - 1)) :=
    scaleL_sq_eq_exp_effDiffProxy_sq hε_ne s.coe_nonneg
  have hint_rew :
      x ^ (1 / 2 : ℝ) * ∫ y in (1 : ℝ)..x, y ^ (-(1 / 2 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) =
      ((scaleL (s : ℝ)) ^ 2 / x) *
        ∫ y in (1 : ℝ)..x, (x / y) ^ (3 / 2 : ℝ) * Real.exp ((2 / ε ^ 2) * (y - x)) := by
    have hcoeff_out :
        ∫ y in (1 : ℝ)..x, y ^ (-(1 / 2 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) =
        ((scaleL (s : ℝ)) ^ 2 / x ^ (3 / 2 : ℝ)) *
          ∫ y in (1 : ℝ)..x, (x / y) ^ (3 / 2 : ℝ) * Real.exp ((2 / ε ^ 2) * (y - x)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx1] at hy
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      have hsub_nn : 0 ≤ (y - 1) / ε ^ 2 := div_nonneg (sub_nonneg.mpr hy.1) hε2_pos.le
      dsimp only [R]
      rw [effDiffProxy_sq hsub_nn]
      have hy_eq : 1 + ε ^ 2 * ((y - 1) / ε ^ 2) = y := by
        field_simp [hε2_pos.ne']; ring
      have hL_y : (scaleL ((y - 1) / ε ^ 2)) ^ 2 = Real.exp (2 / ε ^ 2 * (y - 1)) := by
        rw [scaleL_sq]; congr 1; field_simp [hε2_pos.ne']
      rw [hy_eq, hL_y, hL_x]
      have hrpow_div : (x / y) ^ (3 / 2 : ℝ) = x ^ (3 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.mpr hy_pos.le),
          Real.inv_rpow hy_pos.le, ← Real.rpow_neg hy_pos.le]
      have hy_pow_split : y ^ (-(3 / 2 : ℝ)) = y ^ (-(1 / 2 : ℝ)) * y⁻¹ := by
        have h : -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + (-1 : ℝ) := by norm_num
        rw [h, Real.rpow_add hy_pos, Real.rpow_neg_one]
      have hexp_split : Real.exp (2 / ε ^ 2 * (x - 1)) * Real.exp (2 / ε ^ 2 * (y - x)) =
          Real.exp (2 / ε ^ 2 * (y - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hx32_ne : x ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      rw [hrpow_div, hy_pow_split]
      calc y ^ (-(1 / 2 : ℝ)) * ((ε ^ 2)⁻¹ * (ε ^ 2 * Real.exp (2 / ε ^ 2 * (y - 1)) / y))
          = y ^ (-(1 / 2 : ℝ)) * y⁻¹ * Real.exp (2 / ε ^ 2 * (y - 1)) := by
            field_simp [hε2_pos.ne', hy_pos.ne']
        _ = y ^ (-(1 / 2 : ℝ)) * y⁻¹ *
              (Real.exp (2 / ε ^ 2 * (x - 1)) * Real.exp (2 / ε ^ 2 * (y - x))) := by
            rw [hexp_split]
        _ = (Real.exp (2 / ε ^ 2 * (x - 1)) / x ^ (3 / 2 : ℝ)) *
              (x ^ (3 / 2 : ℝ) * (y ^ (-(1 / 2 : ℝ)) * y⁻¹) * Real.exp (2 / ε ^ 2 * (y - x))) := by
            field_simp [hx32_ne]
    rw [hcoeff_out, ← mul_assoc]
    congr 1
    have hx32_split : x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x := by
      have h : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h, Real.rpow_add hx_pos, Real.rpow_one]
    have hx12_ne : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [hx32_split]
    field_simp [hx12_ne, hx_pos.ne']
  have hker := integral_rpow_three_halves_mul_exp_le hα_ge hx1
  have hinv_eq : 16 * (2 / ε ^ 2)⁻¹ = 8 * ε ^ 2 := by
    field_simp [hε2_pos.ne']; ring
  rw [hinv_eq] at hker
  have hpref_nn : 0 ≤ (scaleL (s : ℝ)) ^ 2 / x := div_nonneg (sq_nonneg _) hx_pos.le
  calc (∫ ω, vecNormSq (φTil s ω) ∂P)
      ≤ ((scaleL (s : ℝ)) ^ 2 / x) *
          ∫ y in (1 : ℝ)..x, (x / y) ^ (3 / 2 : ℝ) * Real.exp ((2 / ε ^ 2) * (y - x)) := by
        change (∫ ω, vecNormSq (φTil s ω) ∂P) ≤
          x ^ (1 / 2 : ℝ) *
            ∫ y in (1 : ℝ)..x, y ^ (-(1 / 2 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) at hcomp
        rw [hint_rew] at hcomp
        exact hcomp
    _ ≤ ((scaleL (s : ℝ)) ^ 2 / x) * (8 * ε ^ 2) := mul_le_mul_of_nonneg_left hker hpref_nn
    _ = 8 * ε ^ 2 * (scaleL (s : ℝ)) ^ 2 / (effDiffProxy ε (s : ℝ)) ^ 2 := by
        dsimp only [x]; ring

end StepOne

/-! ### 2. Step 2 (`\label{adda04}`, `\label{adda05}`): Second moment of $\tilde\sigma$ -/

section StepTwo

private lemma proxyFluxCorrector_sq_drift_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (hpar_dσ : ∀ (v : ℝ≥0) (i m j : Fin 2), covRate (dσ i) (fun k u ↦ gradDφ k u m j) v = 0)
    (φ σ : Fin 2 → ℝ) (v : ℝ≥0) :
    (2 * σ 0 * ((rot90.mulVec φ) 0 * (ε ^ 2 / (2 * effDiffProxy ε (v : ℝ)))) +
        ∑ k : κ, (ε * (dσ 0 k v + ∑ i : Fin 2, σ i * gradDφ k v i 0 + dψ k v * φ 0)) ^ 2) +
      (2 * σ 1 * ((rot90.mulVec φ) 1 * (ε ^ 2 / (2 * effDiffProxy ε (v : ℝ)))) +
        ∑ k : κ, (ε * (dσ 1 k v + ∑ i : Fin 2, σ i * gradDφ k v i 1 + dψ k v * φ 1)) ^ 2) =
      ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq σ +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2 + ε ^ 2 * vecNormSq φ := by
  obtain ⟨hψ_norm, _, _, _, _, hpar_ψσ, _⟩ := hIso v
  have h18b00 := quadVar_partialDφ_eq hH hIso hSh v 0 0
  have h18b01 := quadVar_partialDφ_eq hH hIso hSh v 0 1
  have h18b11 := quadVar_partialDφ_eq hH hIso hSh v 1 1
  have hdσ_qv := quadVar_dσ_eq hH hIso hSh v
  have hwr14 := covRate_dψ_gradDφ_eq hH hIso v
  have hlam_ne : (effDiffProxy ε (v : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
  have hsum_dσ : ∑ k : κ, (dσ 0 k v ^ 2 + dσ 1 k v ^ 2) = (scaleL (v : ℝ)) ^ 2 := by
    rw [← hdσ_qv]
    simp only [Fin.sum_univ_two, covRate_apply, sq]
    rw [← Finset.sum_add_distrib]
  have hsum_dψ : ∑ k : κ, dψ k v ^ 2 = 1 := by
    simpa only [covRate_apply, ← sq] using hψ_norm
  have hg00 : ∑ k : κ, (gradDφ k v 0 0 ^ 2 + gradDφ k v 0 1 ^ 2) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hlam_ne), mul_comm]
    simpa only [Fin.sum_univ_two, sq, ite_true] using h18b00
  have hg11 : ∑ k : κ, (gradDφ k v 1 0 ^ 2 + gradDφ k v 1 1 ^ 2) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hlam_ne), mul_comm]
    simpa only [Fin.sum_univ_two, sq, ite_true] using h18b11
  have hg01 : ∑ k : κ, (gradDφ k v 0 0 * gradDφ k v 1 0 + gradDφ k v 0 1 * gradDφ k v 1 1) = 0 := by
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    have h := h18b01
    simp only [Fin.sum_univ_two, h0, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hlam_ne)
  have hpσ00 : ∑ k : κ, dσ 0 k v * gradDφ k v 0 0 = 0 := by
    simpa only [covRate_apply] using hpar_dσ v 0 0 0
  have hpσ01 : ∑ k : κ, dσ 1 k v * gradDφ k v 0 1 = 0 := by
    simpa only [covRate_apply] using hpar_dσ v 1 0 1
  have hpσ10 : ∑ k : κ, dσ 0 k v * gradDφ k v 1 0 = 0 := by
    simpa only [covRate_apply] using hpar_dσ v 0 1 0
  have hpσ11 : ∑ k : κ, dσ 1 k v * gradDφ k v 1 1 = 0 := by
    simpa only [covRate_apply] using hpar_dσ v 1 1 1
  have hpψσ0 : ∑ k : κ, dψ k v * dσ 0 k v = 0 := by
    simpa only [covRate_apply] using hpar_ψσ 0
  have hpψσ1 : ∑ k : κ, dψ k v * dσ 1 k v = 0 := by
    simpa only [covRate_apply] using hpar_ψσ 1
  have hB (a b : Fin 2) : ∑ k : κ, dψ k v * gradDφ k v a b =
      -(1 / (2 * effDiffProxy ε (v : ℝ))) * rot90 a b := by
    have h := congrFun (congrFun hwr14 a) b
    simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, covRate_apply] using h
  have hB00 := hB 0 0
  have hB01 := hB 0 1
  have hB10 := hB 1 0
  have hB11 := hB 1 1
  have hexp :
      (2 * σ 0 * ((rot90.mulVec φ) 0 * (ε ^ 2 / (2 * effDiffProxy ε (v : ℝ)))) +
        ∑ k : κ, (ε * (dσ 0 k v + ∑ i : Fin 2, σ i * gradDφ k v i 0 + dψ k v * φ 0)) ^ 2) +
      (2 * σ 1 * ((rot90.mulVec φ) 1 * (ε ^ 2 / (2 * effDiffProxy ε (v : ℝ)))) +
        ∑ k : κ, (ε * (dσ 1 k v + ∑ i : Fin 2, σ i * gradDφ k v i 1 + dψ k v * φ 1)) ^ 2) =
      2 * σ 0 * ((rot90.mulVec φ) 0 * (ε ^ 2 / (2 * effDiffProxy ε (v : ℝ)))) +
      2 * σ 1 * ((rot90.mulVec φ) 1 * (ε ^ 2 / (2 * effDiffProxy ε (v : ℝ)))) +
      ε ^ 2 * ∑ k : κ, (dσ 0 k v ^ 2 + dσ 1 k v ^ 2) +
      ε ^ 2 * (σ 0) ^ 2 * ∑ k : κ, (gradDφ k v 0 0 ^ 2 + gradDφ k v 0 1 ^ 2) +
      ε ^ 2 * (σ 1) ^ 2 * ∑ k : κ, (gradDφ k v 1 0 ^ 2 + gradDφ k v 1 1 ^ 2) +
      2 * ε ^ 2 * σ 0 * σ 1 *
        ∑ k : κ, (gradDφ k v 0 0 * gradDφ k v 1 0 + gradDφ k v 0 1 * gradDφ k v 1 1) +
      ε ^ 2 * ((φ 0) ^ 2 + (φ 1) ^ 2) * ∑ k : κ, dψ k v ^ 2 +
      2 * ε ^ 2 * σ 0 * (∑ k : κ, dσ 0 k v * gradDφ k v 0 0 +
        ∑ k : κ, dσ 1 k v * gradDφ k v 0 1) +
      2 * ε ^ 2 * σ 1 * (∑ k : κ, dσ 0 k v * gradDφ k v 1 0 +
        ∑ k : κ, dσ 1 k v * gradDφ k v 1 1) +
      2 * ε ^ 2 * φ 0 * ∑ k : κ, dψ k v * dσ 0 k v +
      2 * ε ^ 2 * φ 1 * ∑ k : κ, dψ k v * dσ 1 k v +
      2 * ε ^ 2 * σ 0 * φ 0 * ∑ k : κ, dψ k v * gradDφ k v 0 0 +
      2 * ε ^ 2 * σ 0 * φ 1 * ∑ k : κ, dψ k v * gradDφ k v 0 1 +
      2 * ε ^ 2 * σ 1 * φ 0 * ∑ k : κ, dψ k v * gradDφ k v 1 0 +
      2 * ε ^ 2 * σ 1 * φ 1 * ∑ k : κ, dψ k v * gradDφ k v 1 1 := by
    simp only [Fin.sum_univ_two, mul_add, Finset.mul_sum, add_assoc]
    refine congrArg
      (fun S ↦ 2 * σ 0 * ((rot90.mulVec φ) 0 * (ε ^ 2 / (2 * effDiffProxy ε (v : ℝ)))) + S) ?_
    rw [add_left_comm]
    refine congrArg
      (fun S ↦ 2 * σ 1 * ((rot90.mulVec φ) 1 * (ε ^ 2 / (2 * effDiffProxy ε (v : ℝ)))) + S) ?_
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, hsum_dσ, hg00, hg11, hg01, hsum_dψ, hpσ00, hpσ01, hpσ10, hpσ11, hpψσ0, hpψσ1,
    hB00, hB01, hB10, hB11]
  simp only [vecNormSq_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot90_zero_zero,
    rot90_zero_one, rot90_one_zero, rot90_one_one]
  ring

private lemma isMultiItoProcess_vecNormSq_proxyFluxCorrector {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (hpar_dσ : ∀ (v : ℝ≥0) (i m j : Fin 2), covRate (dσ i) (fun k u ↦ gradDφ k u m j) v = 0)
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hσ : IsProxyFluxCorrectorSDE ε dψ gradDφ dσ φTil σTil)
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hσ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (σTil s ω)) 2 (multiWienerMeasure κ))
    (hσ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (σTil s ω)))
    (hσ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * σTil s ω j *
          (ε * (dσ j k s + ∑ i : Fin 2, σTil s ω i * gradDφ k s i j +
            dψ k s * φTil s ω j)))) :
    IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun v ω ↦ vecNormSq (σTil v ω))
      (fun _ ↦ 0 ^ 2 + 0 ^ 2)
      (fun v ω ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (σTil v ω) +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2 + ε ^ 2 * vecNormSq (φTil v ω))
      (fun k v ω ↦ ∑ j : Fin 2, 2 * σTil v ω j *
        (ε * (dσ j k v + ∑ i : Fin 2, σTil v ω i * gradDφ k v i j +
          dψ k v * φTil v ω j))) := by
  let P := multiWienerMeasure κ
  have hsq_loc := (isMultiLocalItoProcess_sq (hσ 0)).add (isMultiLocalItoProcess_sq (hσ 1))
  have hpred_x : IsStronglyPredictable (multiWienerFiltration κ)
      (fun v ω ↦ vecNormSq (σTil v ω)) := by
    convert hsq_loc.isStronglyPredictable_X using 1
    ext v ω; rw [vecNormSq_apply]; dsimp only [Pi.add_apply]
  have hpred_drift : IsStronglyPredictable (multiWienerFiltration κ)
      (fun v ω ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (σTil v ω) +
        ε ^ 2 * (scaleL (v : ℝ)) ^ 2 + ε ^ 2 * vecNormSq (φTil v ω)) := by
    convert hsq_loc.isStronglyPredictable_drift using 1
    ext v ω
    exact (proxyFluxCorrector_sq_drift_eq hH hIso hSh hpar_dσ (φTil v ω) (σTil v ω) v).symm
  have hsq_congr := hsq_loc.congr_ae hpred_x hpred_drift
    (fun k ↦ (hσ_diff_bi k).isStronglyPredictable)
    (.of_forall fun ω v ↦ by dsimp only [Pi.add_apply]; rw [vecNormSq_apply])
    (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun v ↦
      proxyFluxCorrector_sq_drift_eq hH hIso hSh hpar_dσ (φTil v _) (σTil v _) v)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp only [Fin.sum_univ_two])
  refine isMultiLocalItoProcess_to_isMultiItoProcess hsq_congr
    stronglyMeasurable_const (memLp_const _) hσ2_lp ?_ hσ_diff_bi
  refine ⟨hpred_drift, fun T ↦ ?_⟩
  have hterm1 := (hσ2_bi.const_mul (ε ^ 2 / 2)).memLp_timeMeasure T
  have hterm2 := (hφ2_bi.const_mul (ε ^ 2)).memLp_timeMeasure T
  have hterm3 := ((brownianIntegrable_const_iff (ℱ := multiWienerFiltration κ) (P := P)).mpr
    ⟨stronglyMeasurable_const, memLp_const (ε ^ 2 * (scaleL (T : ℝ)) ^ 2)⟩).memLp_timeMeasure T
  have hsum_mem := (hterm1.add hterm3).add hterm2
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine hsum_mem.mono
    ((hpred_drift.mono (Filtration.predictable_le_prod _)).aestronglyMeasurable) ?_
  filter_upwards
    [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
    with ⟨v, ω⟩ hv
  dsimp only [Function.uncurry, Pi.add_apply]
  have h1_le_lam2 : 1 ≤ (effDiffProxy ε (v : ℝ)) ^ 2 := one_le_effDiffProxy_sq v.coe_nonneg
  have hσ_nn : 0 ≤ vecNormSq (σTil v ω) := vecNormSq_nonneg _
  have hφ_nn : 0 ≤ vecNormSq (φTil v ω) := vecNormSq_nonneg _
  have hL_le : ε ^ 2 * (scaleL (v : ℝ)) ^ 2 ≤ ε ^ 2 * (scaleL (T : ℝ)) ^ 2 := by
    have hL : scaleL (v : ℝ) ≤ scaleL (T : ℝ) := Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr hv.2)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scaleL_pos _).le hL 2) (sq_nonneg ε)
  have h1_bd : ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (σTil v ω) ≤
      (ε ^ 2 / 2) * vecNormSq (σTil v ω) := by
    have hdiv : ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) ≤ ε ^ 2 / 2 := by
      have hle : 2 * (1 : ℝ) ≤ 2 * (effDiffProxy ε (v : ℝ)) ^ 2 := by linarith
      exact div_le_div_of_nonneg_left (sq_nonneg ε) two_pos (by linarith)
    exact mul_le_mul_of_nonneg_right hdiv hσ_nn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith [h1_bd, hL_le]

/-- **Step 2 evolution identity (`\label{adda04}`)**: for the proxy flux corrector $\tilde\sigma$
solving $d\tilde\sigma = \varepsilon(d\sigma + \tilde\sigma^i\partial_i d\phi + d\psi\,\tilde\phi)
+ J\tilde\phi \frac{\varepsilon^2}{2\tilde\lambda}\,ds$, $\tilde\sigma|_{s=0} = 0$
(`\label{wr02}`), the two cross-terms
$+\varepsilon^2 \mathbb{E}[\tilde\sigma \cdot J\tilde\phi]/\tilde\lambda$
(from $2\tilde\sigma \cdot J\tilde\phi \frac{\varepsilon^2}{2\tilde\lambda}$) and
$-\varepsilon^2 \mathbb{E}[\tilde\sigma \cdot J\tilde\phi]/\tilde\lambda$
(from $2\varepsilon^2 \tilde\sigma^i \tilde\phi^j [d\psi\,\partial_i d\phi_j]$ via `\label{wr14}`)
cancel identically, yielding
$$\mathbb{E}|\tilde\sigma_t|^2 - \mathbb{E}|\tilde\sigma_s|^2
  = \int_s^t \left(\frac{\varepsilon^2}{2\tilde\lambda(v)^2}\mathbb{E}|\tilde\sigma_v|^2 +
    \varepsilon^2 L(v)^2 + \varepsilon^2 \mathbb{E}|\tilde\phi_v|^2\right) dv.$$ -/
theorem proxyFluxCorrector_secondMoment_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (hpar_dσ : ∀ (v : ℝ≥0) (i m j : Fin 2), covRate (dσ i) (fun k u ↦ gradDφ k u m j) v = 0)
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hσ : IsProxyFluxCorrectorSDE ε dψ gradDφ dσ φTil σTil)
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hσ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (σTil s ω)) 2 (multiWienerMeasure κ))
    (hσ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (σTil s ω)))
    (hσ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * σTil s ω j *
          (ε * (dσ j k s + ∑ i : Fin 2, σTil s ω i * gradDφ k s i j +
            dψ k s * φTil s ω j))))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, vecNormSq (σTil t ω) ∂multiWienerMeasure κ) -
      (∫ ω, vecNormSq (σTil s ω) ∂multiWienerMeasure κ) =
      ∫ v in Ioc s t,
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) *
            (∫ ω, vecNormSq (σTil v ω) ∂multiWienerMeasure κ) +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 +
          ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ)) ∂nnvolume := by
  let P := multiWienerMeasure κ
  have hito := isMultiItoProcess_vecNormSq_proxyFluxCorrector hH hIso hSh hpar_dσ hσ
    hφ2_bi hσ2_lp hσ2_bi hσ_diff_bi
  rw [integral_sub_eq_of_isMultiItoProcess hito hst]
  refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
  have hint_σ : Integrable (fun ω ↦ vecNormSq (σTil v ω)) P := (hσ2_lp v).integrable one_le_two
  have hint_φ : Integrable (fun ω ↦ vecNormSq (φTil v ω)) P := (hφ2_lp v).integrable one_le_two
  have h12 : Integrable (fun ω ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) *
      vecNormSq (σTil v ω) + ε ^ 2 * (scaleL (v : ℝ)) ^ 2) P :=
    (hint_σ.const_mul _).add (integrable_const _)
  have h3 : Integrable (fun ω ↦ ε ^ 2 * vecNormSq (φTil v ω)) P := hint_φ.const_mul _
  have hadd123 := integral_add h12 h3
  have hadd12 := integral_add
    (hint_σ.const_mul (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2)))
    (integrable_const (ε ^ 2 * (scaleL (v : ℝ)) ^ 2))
  change ∫ ω, (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (σTil v ω) +
      ε ^ 2 * (scaleL (v : ℝ)) ^ 2 + ε ^ 2 * vecNormSq (φTil v ω)) ∂P =
    ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, vecNormSq (σTil v ω) ∂P) +
      ε ^ 2 * (scaleL (v : ℝ)) ^ 2 + ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P)
  rw [hadd123, hadd12,
    integral_const_mul (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2)) (fun ω ↦ vecNormSq (σTil v ω)),
    integral_const_mul (ε ^ 2) (fun ω ↦ vecNormSq (φTil v ω)),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

/-- **Step 2 a priori bound (`\label{adda05}`)**: for $0 \le \varepsilon^2 \le 1$ and all $s \ge 0$,
$$\mathbb{E}|\tilde\sigma_s|^2 \le 27 \varepsilon^2 L(s)^2 \le 75 \varepsilon^2 L(s)^2.$$ -/
theorem proxyFluxCorrector_secondMoment_le {κ : Type*} [Fintype κ] {ε : ℝ} (hε : ε ^ 2 ≤ 1)
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (hpar_dσ : ∀ (v : ℝ≥0) (i m j : Fin 2), covRate (dσ i) (fun k u ↦ gradDφ k u m j) v = 0)
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    (hφ : IsProxyCorrectorSDE ε dφ gradDφ φTil)
    (hσ : IsProxyFluxCorrectorSDE ε dψ gradDφ dσ φTil σTil)
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hφ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * φTil s ω j *
          (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))))
    (hσ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (σTil s ω)) 2 (multiWienerMeasure κ))
    (hσ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (σTil s ω)))
    (hσ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * σTil s ω j *
          (ε * (dσ j k s + ∑ i : Fin 2, σTil s ω i * gradDφ k s i j +
            dψ k s * φTil s ω j))))
    (s : ℝ≥0) :
    (∫ ω, vecNormSq (σTil s ω) ∂multiWienerMeasure κ) ≤
      27 * ε ^ 2 * (scaleL (s : ℝ)) ^ 2 := by
  let P := multiWienerMeasure κ
  have hito_σ := isMultiItoProcess_vecNormSq_proxyFluxCorrector hH hIso hSh hpar_dσ hσ
    hφ2_bi hσ2_lp hσ2_bi hσ_diff_bi
  have hW_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hM0_val : ∫ ω, vecNormSq (σTil 0 ω) ∂P = 0 := by
    have heq := hito_σ.integral_eq hW_cont 0
    rw [Set.Ioc_self, setIntegral_empty] at heq
    simpa only [zero_add, add_zero, sq, zero_mul, integral_zero] using heq
  rcases eq_or_ne ε 0 with rfl | hε_ne
  · have hsub := proxyFluxCorrector_secondMoment_eq hH hIso hSh hpar_dσ hσ
      hφ2_lp hφ2_bi hσ2_lp hσ2_bi hσ_diff_bi (zero_le (a := s))
    change (∫ ω, vecNormSq (σTil s ω) ∂P) - (∫ ω, vecNormSq (σTil 0 ω) ∂P) = _ at hsub
    rw [hM0_val, sub_zero] at hsub
    simp only [sq, zero_mul, zero_div, zero_add, integral_zero] at hsub ⊢
    change (∫ ω, vecNormSq (σTil s ω) ∂P) ≤ 27 * 0 * (scaleL (s : ℝ) * scaleL (s : ℝ))
    simpa only [zero_mul, mul_zero] using hsub.le
  let M (r : ℝ) : ℝ := ∫ ω, vecNormSq (σTil r.toNNReal ω) ∂P
  let R (r : ℝ) : ℝ := 9 * ε ^ 2 * (scaleL r) ^ 2
  have hM0 : M 0 = 0 := by dsimp only [M]; rw [Real.toNNReal_zero]; exact hM0_val
  have hM_cont : ContinuousOn M (Ici 0) :=
    ((continuous_integral_of_isMultiItoProcess hito_σ).comp continuous_real_toNNReal).continuousOn
  have hR_cont : ContinuousOn R (Ici 0) :=
    (continuousOn_const.mul (Real.continuous_exp.continuousOn.pow 2))
  have hM_le : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ →
      M r₂ - M r₁ ≤ ∫ v in r₁..r₂, ((1 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v) := by
    intro r₁ r₂ hr₁ hr₁₂
    have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂
    let s₁ : ℝ≥0 := r₁.toNNReal
    let s₂ : ℝ≥0 := r₂.toNNReal
    have hs₁₂ : s₁ ≤ s₂ := Real.toNNReal_le_toNNReal hr₁₂
    have hsub := proxyFluxCorrector_secondMoment_eq hH hIso hSh hpar_dσ hσ
      hφ2_lp hφ2_bi hσ2_lp hσ2_bi hσ_diff_bi hs₁₂
    have hpt_le : ∀ v ∈ Ioc s₁ s₂,
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, vecNormSq (σTil v ω) ∂P) +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 +
          ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P)) ≤
        (1 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ) := by
      intro v _
      have hlam2_sq : (effDiffProxy ε (v : ℝ)) ^ 2 = 1 + ε ^ 2 * (v : ℝ) :=
        effDiffProxy_sq v.coe_nonneg
      have h1_le_lam2 : 1 ≤ (effDiffProxy ε (v : ℝ)) ^ 2 := one_le_effDiffProxy_sq v.coe_nonneg
      have hφ_bd := proxyCorrector_secondMoment_le hε hH hIso hSh hφ hφ2_lp hφ2_bi hφ_diff_bi v
      have hφ_le_8L : (∫ ω, vecNormSq (φTil v ω) ∂P) ≤ 8 * (scaleL (v : ℝ)) ^ 2 := by
        have h1 : 8 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 ≤
            8 * 1 * (scaleL (v : ℝ)) ^ 2 / 1 := by gcongr
        linarith
      have h1φ : ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P) ≤ 8 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 := by
        have hnonneg : 0 ≤ ε ^ 2 := sq_nonneg ε
        nlinarith
      dsimp only [M, R]
      rw [Real.toNNReal_coe]
      have hcoeff_σ :
          ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, vecNormSq (σTil v ω) ∂P) ≤
          1 * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * (∫ ω, vecNormSq (σTil v ω) ∂P) := by
        rw [hlam2_sq]
        have hpos_d : 0 < 1 + ε ^ 2 * (v : ℝ) := one_add_sq_mul_pos v.coe_nonneg
        have hdiv_le : ε ^ 2 / (2 * (1 + ε ^ 2 * (v : ℝ))) ≤
            1 * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) hpos_d]
          nlinarith [sq_nonneg ε]
        exact mul_le_mul_of_nonneg_right hdiv_le
          (integral_nonneg fun ω ↦ vecNormSq_nonneg (σTil v ω))
      linarith [hcoeff_σ, h1φ]
    have hint_lhs_int : IntegrableOn
        (fun v : ℝ≥0 ↦
          ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, vecNormSq (σTil v ω) ∂P) +
            ε ^ 2 * (scaleL (v : ℝ)) ^ 2 +
            ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P)) (Ioc s₁ s₂) nnvolume := by
      have hm := (hito_σ.brownianIntegrable_drift.memLp_timeMeasure s₂).integrable one_le_two
      rw [timeMeasure_eq_nnvolume_restrict] at hm
      have h1 : IntegrableOn
          (fun v : ℝ≥0 ↦ ∫ ω,
            (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (σTil v ω) +
              ε ^ 2 * (scaleL (v : ℝ)) ^ 2 +
              ε ^ 2 * vecNormSq (φTil v ω)) ∂P) (Ioc s₁ s₂) nnvolume := by
        rw [IntegrableOn,
          ← Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_left (zero_le (a := s₁)))]
        exact (hm.integral_prod_left.integrableOn (s := Ioc 0 s₂)).mono_set
          (Set.Ioc_subset_Ioc_left (zero_le (a := s₁)))
      refine h1.congr_fun (fun v _ ↦ ?_) measurableSet_Ioc
      have hint_σ : Integrable (fun ω ↦ vecNormSq (σTil v ω)) P := (hσ2_lp v).integrable one_le_two
      have hint_φ : Integrable (fun ω ↦ vecNormSq (φTil v ω)) P := (hφ2_lp v).integrable one_le_two
      have hint_t1 : Integrable
          (fun ω ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (σTil v ω) +
            ε ^ 2 * (scaleL (v : ℝ)) ^ 2) P :=
        (hint_σ.const_mul _).add (integrable_const _)
      have hadd123 := integral_add hint_t1 (hint_φ.const_mul (ε ^ 2))
      have hadd12 := integral_add
        (hint_σ.const_mul (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2)))
        (integrable_const (ε ^ 2 * (scaleL (v : ℝ)) ^ 2))
      change ∫ ω, (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * vecNormSq (σTil v ω) +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 + ε ^ 2 * vecNormSq (φTil v ω)) ∂P =
        ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, vecNormSq (σTil v ω) ∂P) +
          ε ^ 2 * (scaleL (v : ℝ)) ^ 2 + ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P)
      rw [hadd123, hadd12,
        integral_const_mul (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2))
          (fun ω ↦ vecNormSq (σTil v ω)),
        integral_const_mul (ε ^ 2) (fun ω ↦ vecNormSq (φTil v ω)),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    have hcont_rhs : ContinuousOn (fun v : ℝ ↦
        (1 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v) (Icc 0 (s₂ : ℝ)) := by
      refine ((continuousOn_const.div ?_ fun v (hv : v ∈ Icc 0 (s₂ : ℝ)) ↦
        (one_add_sq_mul_pos hv.1).ne').mul (hM_cont.mono Icc_subset_Ici_self)).add
        (hR_cont.mono Icc_subset_Ici_self)
      fun_prop
    have hint_rhs_int : IntegrableOn
        (fun v : ℝ≥0 ↦ (1 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ))
        (Ioc s₁ s₂) nnvolume := by
      have hc_nn : ContinuousOn
          (fun v : ℝ≥0 ↦ (1 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ))
          (Icc 0 s₂) :=
        hcont_rhs.comp NNReal.continuous_coe.continuousOn fun v hv ↦
          ⟨v.coe_nonneg, NNReal.coe_le_coe.mpr hv.2⟩
      exact hc_nn.integrableOn_Icc.mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left zero_le))
    have hmono := setIntegral_mono_on hint_lhs_int hint_rhs_int measurableSet_Ioc hpt_le
    have hconv := setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le hs₁₂ hcont_rhs
    dsimp only [M, s₁, s₂] at hmono hconv ⊢
    rw [Real.coe_toNNReal r₁ hr₁, Real.coe_toNNReal r₂ hr₂] at hconv
    have hsub' : (∫ ω, vecNormSq (σTil r₂.toNNReal ω) ∂P) -
        (∫ ω, vecNormSq (σTil r₁.toNNReal ω) ∂P) =
        ∫ v in Ioc r₁.toNNReal r₂.toNNReal,
          (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, vecNormSq (σTil v ω) ∂P) +
            ε ^ 2 * (scaleL (v : ℝ)) ^ 2 +
            ε ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P)) ∂nnvolume := hsub
    linarith [hsub', hmono, hconv]
  have hcomp := rpow_ode_integral_le_bound hε_ne zero_le_one hM0 hM_cont hR_cont hM_le
    (s : ℝ) s.coe_nonneg
  have hM_s : M (s : ℝ) = ∫ ω, vecNormSq (σTil s ω) ∂P := by
    dsimp only [M]; rw [Real.toNNReal_coe]
  rw [hM_s] at hcomp
  let x : ℝ := (effDiffProxy ε (s : ℝ)) ^ 2
  have hx1 : 1 ≤ x := one_le_effDiffProxy_sq s.coe_nonneg
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
  have hα_ge : 2 ≤ 2 / ε ^ 2 := by
    rw [le_div_iff₀ hε2_pos]; linarith
  have hL_x : (scaleL (s : ℝ)) ^ 2 = Real.exp (2 / ε ^ 2 * (x - 1)) :=
    scaleL_sq_eq_exp_effDiffProxy_sq hε_ne s.coe_nonneg
  have hint_rew :
      x ^ (1 : ℝ) * ∫ y in (1 : ℝ)..x, y ^ (-(1 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) =
      (9 * (scaleL (s : ℝ)) ^ 2) *
        ∫ y in (1 : ℝ)..x, (x / y) * Real.exp ((2 / ε ^ 2) * (y - x)) := by
    rw [Real.rpow_one, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx1] at hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    dsimp only [R]
    have hL_y : (scaleL ((y - 1) / ε ^ 2)) ^ 2 = Real.exp (2 / ε ^ 2 * (y - 1)) := by
      rw [scaleL_sq]; congr 1; field_simp [hε2_pos.ne']
    rw [hL_y, hL_x, Real.rpow_neg_one]
    have hexp_split : Real.exp (2 / ε ^ 2 * (x - 1)) * Real.exp (2 / ε ^ 2 * (y - x)) =
        Real.exp (2 / ε ^ 2 * (y - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_split]
    field_simp [hε2_pos.ne', hy_pos.ne']
  have hker := integral_div_mul_exp_le hα_ge hx1
  have hinv_eq : 6 * (2 / ε ^ 2)⁻¹ = 3 * ε ^ 2 := by
    field_simp [hε2_pos.ne']; ring
  rw [hinv_eq] at hker
  have hpref_nn : 0 ≤ 9 * (scaleL (s : ℝ)) ^ 2 := by positivity
  calc (∫ ω, vecNormSq (σTil s ω) ∂P)
      ≤ (9 * (scaleL (s : ℝ)) ^ 2) *
          ∫ y in (1 : ℝ)..x, (x / y) * Real.exp ((2 / ε ^ 2) * (y - x)) := by
        change (∫ ω, vecNormSq (σTil s ω) ∂P) ≤
          x ^ (1 : ℝ) *
            ∫ y in (1 : ℝ)..x, y ^ (-(1 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) at hcomp
        rw [hint_rew] at hcomp
        exact hcomp
    _ ≤ (9 * (scaleL (s : ℝ)) ^ 2) * (3 * ε ^ 2) := mul_le_mul_of_nonneg_left hker hpref_nn
    _ = 27 * ε ^ 2 * (scaleL (s : ℝ)) ^ 2 := by ring

end StepTwo

end Papers.arxiv_2404_00709
