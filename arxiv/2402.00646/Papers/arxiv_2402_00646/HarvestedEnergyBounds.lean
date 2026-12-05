module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO SWIPT with Beyond Diagonal
   Reconfigurable Intelligent Surfaces", arXiv:2402.00646 (v1),
   https://arxiv.org/abs/2402.00646, DOI: https://doi.org/10.1109/WCNC57260.2024.10571002.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianProjectionCovariance
public import Papers.arxiv_2402_00646.ChannelLmmseMoments
public import Papers.arxiv_2402_00646.Counterexamples
public import Papers.arxiv_2402_00646.PrecodingAndSE
import PaperLib.Probability.RandomMatrix.ComplexGaussianQuartic
public import Papers.arxiv_2402_00646.HarvestedEnergy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Closed-Form Average Harvested Energy and Non-Linear EH Bounds (Proposition 2)

Formalizes Proposition 2 (`Theorem:RF:PPZF`, `eq:NLEH:av_bound`, `eq:El_average:PPZF`) for
`arXiv:2402.00646v1` (Section III.B, lines 754–784), including the closed-form expected received RF
energy under PZF/PMRT precoding in the paper's Gaussian channel estimate model, the exact
non-Gaussian cascaded BD-RIS LMMSE expected RF energy formula, repaired Jensen lower and upper
bounds for average harvested energy on the sub-threshold `(-\infty, \chi]` (under general
second-moment / bounded-fading hypotheses) and super-threshold `[\chi, \infty)` regimes, concrete
non-vacuity witnesses on the Section IV parameters for both bounds, and a concrete disproof of the
omitted Appendix B estimation-error and cascaded non-Gaussian terms. The analytical logistic EH
properties, received RF energy decomposition `integral_euReceivedRfEnergy_eq`, and Appendix B
second-moment identities reside in `Papers.arxiv_2402_00646.HarvestedEnergy`.

## Main declarations

* `Papers.arxiv_2402_00646.ppzf_expectedRfEnergy_eq`:
  Proposition 2 (`Theorem:RF:PPZF`, `eq:El_average:PPZF`, lines 766–779) closed-form expected RF
  energy `Q_j^{\mathrm{PZF}}(a, \eta^I, \eta^E)` under PZF precoding at I-APs and PMRT precoding at
  E-APs in the paper's Gaussian channel estimate model.
* `Papers.arxiv_2402_00646.ppzf_expectedRfEnergy_exact_eq`:
  exact expected RF energy on the true non-Gaussian cascaded BD-RIS channel and its LMMSE
  estimator, retaining the estimation-error variance `\delta_{mj} - \gamma_{mj}^E` and the
  fourth-order cascaded trace term `\mathrm{tr}((\bar{\Theta}_{mj})^2)`.
* `Papers.arxiv_2402_00646.ppzf_averageHarvestedEnergy_ge`:
  repaired Proposition 2 lower bound `\Phi_j(Q_j^{\mathrm{PZF}}) \le \mathbb{E}[\Phi_j(E_j)]` for
  any probability space and fading/precoding distribution matching the Proposition 2 second moments
  in the sub-threshold convexity regime `E_j \le \chi` a.s.
* `Papers.arxiv_2402_00646.ppzf_averageHarvestedEnergy_le`:
  complementary upper bound `\mathbb{E}[\Phi_j(E_j)] \le \Phi_j(Q_j^{\mathrm{PZF}})` in the
  super-threshold concavity regime `E_j \ge \chi` a.s. under the Gaussian channel estimate model.
* `Papers.arxiv_2402_00646.exists_ppzf_averageHarvestedEnergy_ge_witness`:
  unconditional non-degenerate two-point bounded-fading witness (`M = 2, K = 2, J = 2, L = 4`) on
  the Section IV circuit parameters (`\phi = 0.024`, `\xi = 150`, `\chi = 0.014`) instantiating
  `ppzf_averageHarvestedEnergy_ge` with strictly distinct sub-threshold RF energies.
* `Papers.arxiv_2402_00646.exists_ppzf_harvestedEnergy_witness`:
  concrete product probability space witness (`M = 2, K = 2, J = 2, L = 4`) on the Section IV
  circuit parameters verifying joint satisfiability of `ppzf_expectedRfEnergy_eq`,
  `ppzf_averageHarvestedEnergy_le`, and per-AP power constraints with strictly positive RF and
  harvested energy.
* `Papers.arxiv_2402_00646.counterexample_appendixB_error_and_nongaussian_terms`:
  concrete standard-Lean-axioms disproof on non-degenerate BD-RIS parameters demonstrating that
  both the exact single-AP PMRT moment (`267/25 > 216/25`) and the exact full-network expected RF
  energy (`542/25 > 491/25`) strictly exceed the printed Appendix B Gaussian-estimate expressions.

## Source correspondence

* `main.tex` (`arXiv:2402.00646v1`, Section III.B, lines 754–784;
  Section IV, lines 880–892; Appendix B, lines 1082–1086):
  * Proposition 2, Eq. (29)–(30) (`Theorem:RF:PPZF`, `eq:NLEH:av_bound`, `eq:El_average:PPZF`,
    lines 754–784): `ppzf_expectedRfEnergy_eq`, `ppzf_expectedRfEnergy_exact_eq`,
    `ppzf_averageHarvestedEnergy_ge`, `ppzf_averageHarvestedEnergy_le`.
  * Section IV circuit constants and power feasibility (lines 880–892):
    `exists_ppzf_averageHarvestedEnergy_ge_witness`, `exists_ppzf_harvestedEnergy_witness`.
  * Appendix B omitted estimation-error and cascaded non-Gaussian terms (lines 1082–1086):
    `counterexample_appendixB_error_and_nongaussian_terms`.

## Formalization Notes

* **Convexity domain of the logistic EH function (Section III.B, line 699, `eq:Jensen`, and
  Proposition 2 `eq:NLEH:av_bound`)**: `\Lambda(E)` is convex only on `(-\infty, \chi]` and
  concave on `[\chi, \infty)` (`counterexample_logistic_jensen_global_convexity` in
  `Counterexamples.lean`). Because unbounded Gaussian fading cannot satisfy `E_j \le \chi` a.s. on
  an active SWIPT link, `ppzf_averageHarvestedEnergy_ge` is stated for any second-moment-matching
  bounded fading distribution with `E_j \le \chi` a.s. (witnessed by
  `exists_ppzf_averageHarvestedEnergy_ge_witness`), while `ppzf_averageHarvestedEnergy_le` provides
  the complementary Gaussian-model upper bound when `E_j \ge \chi` a.s. (witnessed by
  `exists_ppzf_harvestedEnergy_witness`).
* **Omitted estimation-error power and cascaded non-Gaussianity (Section II.B, `eq:El_average:PPZF`,
  and Appendix B lines 1082–1086)**: Appendix B drops `\tilde{g}_{mj}^E` in Eq. (41) and treats
  `\hat{g}_{mj}^E` as proper complex Gaussian. `ppzf_expectedRfEnergy_eq` recovers
  `eq:El_average:PPZF` under the paper's Gaussian-estimate model, `ppzf_expectedRfEnergy_exact_eq`
  retains the exact LMMSE estimation-error variance `\delta_{mj} - \gamma_{mj}^E` and the
  fourth-order cascaded trace term `\mathrm{tr}((\bar{\Theta}_{mj})^2)`, and
  `counterexample_appendixB_error_and_nongaussian_terms` proves strict separation on concrete
  BD-RIS parameters.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2402_00646

/-! ### 3. Proposition 2 (`Theorem:RF:PPZF`, `eq:NLEH:av_bound`, `eq:El_average:PPZF`) -/

private lemma pmrtProjMatrix_def' {L K : ℕ} (Ghmu : Matrix (Fin L) (Fin K) ℂ) :
    pmrtProjMatrix Ghmu = Matrix.orthProjCompl Ghmu := rfl

private lemma pmrtPrecoder_def' (L K : ℕ) (γmjE : ℝ)
    (Ghmu : Matrix (Fin L) (Fin K) ℂ) (ghmjE : Fin L → ℂ) :
    pmrtPrecoder L K γmjE Ghmu ghmjE =
      (pmrtNormFactor L K γmjE : ℂ) • (pmrtProjMatrix Ghmu *ᵥ ghmjE) := rfl

private lemma apAvgPowerConstraint_def' {M K J : ℕ} (a : Fin M → ℝ)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ) (m : Fin M) :
    apAvgPowerConstraint a ηI ηE m ↔
      a m * ∑ k : Fin K, ηI m k + (1 - a m) * ∑ j : Fin J, ηE m j ≤ 1 := Iff.rfl

private lemma euReceivedRfEnergy_def' {Ω : Type*} {M K J L : ℕ} (τ τc σnSq : ℝ)
    (a : Fin M → ℝ) (ρd : ℝ) (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (gE_sig gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (wE : Ω → Fin M → Fin J → Fin L → ℂ)
    (j : Fin J) (ω : Ω) :
    euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j ω =
      (τc - τ) * σnSq *
        (ρd * ∑ m : Fin M, (1 - a m) * ηE m j * ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2 +
          ρd * ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' *
            ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 +
          ρd * ∑ k : Fin K, ∑ m : Fin M, a m * ηI m k *
            ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 + 1) := rfl

private lemma euExpectedRfEnergy_def' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M K J L : ℕ} (τ τc σnSq : ℝ) (a : Fin M → ℝ) (ρd : ℝ)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (gE_sig gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (wE : Ω → Fin M → Fin J → Fin L → ℂ)
    (j : Fin J) :
    euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j =
      ∫ ω, euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j ω ∂μ := rfl

private lemma ppzfClosedFormRfEnergy_def' {M K J : ℕ} (L : ℕ) (τ τc σnSq : ℝ)
    (a : Fin M → ℝ) (ρd : ℝ) (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (δE γE : Fin M → Fin J → ℝ) (j : Fin J) :
    ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE j =
      (τc - τ) * σnSq * ρd *
        (((L : ℝ) - (K : ℝ) + 1) * ∑ m : Fin M, (1 - a m) * ηE m j * γE m j +
          (∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' * δE m j) +
          (∑ k : Fin K, ∑ m : Fin M, a m * ηI m k * δE m j) + 1 / ρd) := rfl

private lemma measurable_channelNormSq' {L : ℕ} :
    Measurable (channelNormSq : (Fin L → ℂ) → ℝ) := by
  rw [funext channelNormSq_def]
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    (continuous_norm.measurable.comp (measurable_pi_apply l)).pow_const 2

private lemma memLp_euAggregatedChannel_apply' (L N : ℕ) (βmj : ℝ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (Ωm : Matrix (Fin N) (Fin N) ℂ)
    (Ψj : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    MemLp (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ r.1 r.2.1 r.2.2 l) 2
      (euChannelProductLaw L N βmj Ωm Ψj) := by
  have hm : Measurable (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ r.1 r.2.1 r.2.2 l) :=
    (measurable_pi_apply l).comp (measurable_euAggregatedChannel Θ)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine (integrable_channelNormSq_euAggregatedChannel L N βmj Θ Ωm Ψj).mono'
    ((continuous_norm.measurable.comp hm).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), channelNormSq_def]
  exact Finset.single_le_sum (fun l' _ ↦ sq_nonneg (‖euAggregatedChannel Θ r.1 r.2.1 r.2.2 l'‖))
    (Finset.mem_univ l)

private lemma posDef_diagonal_ofReal' {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    (Matrix.diagonal fun k : Fin K ↦ (γ k : ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; by_cases hij : i = j <;> simp [hij, eq_comm], fun x hx ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, x k ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  have hdot : star x ⬝ᵥ (Matrix.diagonal fun k : Fin K ↦ (γ k : ℂ)) *ᵥ x =
      ((∑ k : Fin K, γ k * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : star (x k) * ((γ k : ℂ) * x k) = (γ k : ℂ) * (x k * star (x k)) := by ring
    rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hdot]
  have hpos : (0 : ℝ) < ∑ k : Fin K, γ k * ‖x k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (hγ k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hγ k₀) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))⟩
  exact_mod_cast hpos

private lemma posSemidef_ofReal_smul_one' {L : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef := by
  have heq : (c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) = c • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]; exact Matrix.PosSemidef.one.smul hc

private lemma measurableSet_isUnit_det_gram' {L K : ℕ} :
    MeasurableSet {G : Matrix (Fin L) (Fin K) ℂ | IsUnit (Gᴴ * G).det} := by
  have hgram : Measurable (fun G : Matrix (Fin L) (Fin K) ℂ ↦ Gᴴ * G) := by
    refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦
      (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply
  rw [show {G : Matrix (Fin L) (Fin K) ℂ | IsUnit (Gᴴ * G).det} =
    (fun G : Matrix (Fin L) (Fin K) ℂ ↦ (Gᴴ * G).det) ⁻¹' {0}ᶜ by ext G; simp [isUnit_iff_ne_zero]]
  exact (continuous_id.matrix_det.measurable.comp hgram) (measurableSet_singleton 0).compl

private lemma memLp_eval_of_hasLaw_properComplexGaussian' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ} {g : Ω → Fin L → ℂ} {Sigma : Matrix (Fin L) (Fin L) ℂ}
    (hg_law : HasLaw g (properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma) μ) (l : Fin L) :
    MemLp (fun ω ↦ g ω l) 2 μ := by
  have h1 := memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma l 2 (by simp)
  rw [← hg_law.map_eq] at h1
  exact (memLp_map_measure_iff h1.aestronglyMeasurable hg_law.aemeasurable).mp h1

private lemma integral_mul_conj_of_hasLaw_isotropic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ} {g : Ω → Fin L → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg_law : HasLaw g (properComplexGaussianMeasure (0 : Fin L → ℂ) ((δ : ℂ) • 1)) μ)
    (l₁ l₂ : Fin L) :
    ∫ ω, g ω l₁ * star (g ω l₂) ∂μ = if l₁ = l₂ then (δ : ℂ) else 0 := by
  let Sigma := (δ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)
  have hSigma : Sigma.PosSemidef := posSemidef_ofReal_smul_one' hδ
  have hmeas : Measurable (fun z : Fin L → ℂ ↦ z l₁ * star (z l₂)) :=
    ((continuous_apply l₁).mul (continuous_star.comp (continuous_apply l₂))).measurable
  have hcov := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ) hSigma l₁ l₂
  simp only [Pi.zero_apply, sub_zero, Sigma, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    at hcov
  calc ∫ ω, g ω l₁ * star (g ω l₂) ∂μ
      = ∫ z : Fin L → ℂ, z l₁ * star (z l₂) ∂properComplexGaussianMeasure 0 Sigma :=
        hg_law.integral_comp hmeas.aestronglyMeasurable
    _ = if l₁ = l₂ then (δ : ℂ) else 0 := by
        rw [hcov]
        by_cases hl : l₁ = l₂
        · subst hl; simp
        · simp [hl]

/-- **Proposition 2 (`Theorem:RF:PPZF`, `eq:El_average:PPZF`, lines 766–779)**: under PZF precoding
at I-APs and PMRT precoding at E-APs (`1 < L`, `K < L`) in the paper's Gaussian channel estimate
model (with Appendix B Eq. (41) dropping the `\tilde{g}_{mj}^E` estimation-error variance in the
desired EU beamforming term), `euExpectedRfEnergy` equals `ppzfClosedFormRfEnergy`. -/
theorem ppzf_expectedRfEnergy_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M K J L : ℕ} (hL : 1 < L) (hKL : K < L)
    (τ τc σnSq : ℝ) (a : Fin M → ℝ) {ρd : ℝ} (hρd : 0 < ρd)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    {γI : Fin M → Fin K → ℝ} (hγI_pos : ∀ m k, 0 < γI m k)
    {δE γE : Fin M → Fin J → ℝ} (hδE : ∀ m j, 0 ≤ δE m j) (hγE_pos : ∀ m j, 0 < γE m j)
    (gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (ghatI : Ω → Fin M → Fin K → Fin L → ℂ) (ghatE : Ω → Fin M → Fin J → Fin L → ℂ)
    (hgE_meas : ∀ m j l, Measurable fun ω ↦ gE ω m j l)
    (hghatI_meas : ∀ m, Measurable fun ω ↦ iuEstMatrix (ghatI ω m))
    (hghatE_meas : ∀ m j, Measurable fun ω ↦ ghatE ω m j)
    (hgE_law : ∀ m j, HasLaw (fun ω ↦ gE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((δE m j : ℂ) • 1)) μ)
    (hghatI_law : ∀ m, HasLaw (fun ω ↦ iuEstMatrix (ghatI ω m))
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))) μ)
    (hghatE_law : ∀ m j, HasLaw (fun ω ↦ ghatE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)) μ)
    (hindep_estIE : ∀ m j, IndepFun (fun ω ↦ iuEstMatrix (ghatI ω m))
      (fun ω ↦ ghatE ω m j) μ)
    (hindep_gE_wE : ∀ m j j', j' ≠ j → IndepFun (fun ω ↦ gE ω m j)
      (fun ω ↦ (iuEstMatrix (ghatI ω m), ghatE ω m j')) μ)
    (hindep_gE_wI : ∀ m j, IndepFun (fun ω ↦ gE ω m j)
      (fun ω ↦ iuEstMatrix (ghatI ω m)) μ) (j : Fin J) :
    let wI : Ω → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k ↦ pzfPrecoder L K (γI m k) (iuEstMatrix (ghatI ω m)) k
    let wE : Ω → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j' ↦ pmrtPrecoder L K (γE m j') (iuEstMatrix (ghatI ω m)) (ghatE ω m j')
    euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE ghatE gE wI wE j =
      ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE j := by
  intro wI wE
  have hm_wI : ∀ m k, Measurable fun G : Matrix (Fin L) (Fin K) ℂ ↦
      vecNormSq (pzfPrecoder L K (γI m k) G k) :=
    fun m k ↦ measurable_vecNormSq.comp (measurable_pzfPrecoder L K (γI m k) k)
  have hm_wE : ∀ m j', Measurable fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
      vecNormSq (pmrtPrecoder L K (γE m j') p.1 p.2) :=
    fun m j' ↦ measurable_vecNormSq.comp (measurable_pmrtPrecoder L K (γE m j'))
  have hwI_meas : ∀ m k, Measurable fun ω ↦ wI ω m k :=
    fun m k ↦ (measurable_pzfPrecoder L K (γI m k) k).comp (hghatI_meas m)
  have hwE_meas : ∀ m j', Measurable fun ω ↦ wE ω m j' :=
    fun m j' ↦ (measurable_pmrtPrecoder L K (γE m j')).comp
      ((hghatI_meas m).prodMk (hghatE_meas m j'))
  have hwI_int : ∀ m k, Integrable (fun ω ↦ vecNormSq (wI ω m k)) μ := fun m k ↦ by
    have h1 := integrable_normSq_pzfPrecoder hKL (hγI_pos m) k
    rw [← (hghatI_law m).map_eq] at h1
    exact (integrable_map_measure (hm_wI m k).aestronglyMeasurable
      (hghatI_law m).aemeasurable).mp h1
  have hwI_norm : ∀ m k, ∫ ω, vecNormSq (wI ω m k) ∂μ = 1 := fun m k ↦
    ((hghatI_law m).integral_comp (hm_wI m k).aestronglyMeasurable).trans
      (integral_normSq_pzfPrecoder hKL (hγI_pos m) k)
  have hwE_int : ∀ m j', Integrable (fun ω ↦ vecNormSq (wE ω m j')) μ := fun m j' ↦ by
    have hprod_law := (hindep_estIE m j').hasLaw_prod (hghatI_law m) (hghatE_law m j')
    have h1 := integrable_normSq_pmrtPrecoder hKL (hγI_pos m) (hγE_pos m j')
    rw [← hprod_law.map_eq] at h1
    exact (integrable_map_measure (hm_wE m j').aestronglyMeasurable hprod_law.aemeasurable).mp h1
  have hwE_norm : ∀ m j', ∫ ω, vecNormSq (wE ω m j') ∂μ = 1 := fun m j' ↦
    (((hindep_estIE m j').hasLaw_prod (hghatI_law m) (hghatE_law m j')).integral_comp
      (hm_wE m j').aestronglyMeasurable).trans
      (integral_normSq_pmrtPrecoder hKL (hγI_pos m) (hγE_pos m j'))
  have hterm1 : ∀ m : Fin M,
      Integrable (fun ω ↦ ‖star (ghatE ω m j) ⬝ᵥ wE ω m j‖ ^ 2) μ ∧
        ∫ ω, ‖star (ghatE ω m j) ⬝ᵥ wE ω m j‖ ^ 2 ∂μ = ((L : ℝ) - (K : ℝ) + 1) * γE m j :=
    fun m ↦ integral_normSq_dotProduct_euChannelEst_pmrtPrecoder hL hKL (hγI_pos m)
      (hγE_pos m j) (fun ω ↦ iuEstMatrix (ghatI ω m)) (fun ω ↦ ghatE ω m j)
      (hghatI_law m) (hghatE_law m j) (hindep_estIE m j)
  have hterm2 : ∀ j' ∈ Finset.univ.erase j, ∀ m : Fin M,
      Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2) μ ∧
        ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ = δE m j := fun j' hj' m ↦
    integral_normSq_dotProduct_indep_unitPrecoder (hgE_meas m j)
      (fun l ↦ (measurable_pi_apply l).comp (hwE_meas m j'))
      (memLp_eval_of_hasLaw_properComplexGaussian' (hgE_law m j)) (hwE_int m j')
      (integral_mul_conj_of_hasLaw_isotropic (hδE m j) (hgE_law m j)) (hwE_norm m j')
      ((hindep_gE_wE m j j' (Finset.ne_of_mem_erase hj')).comp measurable_id
        (measurable_pmrtPrecoder L K (γE m j')))
  have hterm3 : ∀ k : Fin K, ∀ m : Fin M,
      Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2) μ ∧
        ∫ ω, ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ = δE m j := fun k m ↦
    integral_normSq_dotProduct_indep_unitPrecoder (hgE_meas m j)
      (fun l ↦ (measurable_pi_apply l).comp (hwI_meas m k))
      (memLp_eval_of_hasLaw_properComplexGaussian' (hgE_law m j)) (hwI_int m k)
      (integral_mul_conj_of_hasLaw_isotropic (hδE m j) (hgE_law m j)) (hwI_norm m k)
      ((hindep_gE_wI m j).comp measurable_id (measurable_pzfPrecoder L K (γI m k) k))
  rw [integral_euReceivedRfEnergy_eq τ τc σnSq a ρd ηI ηE ghatE gE wI wE j
    (fun m ↦ (hterm1 m).1) (fun j' hj' m ↦ (hterm2 j' hj' m).1)
    (fun k m ↦ (hterm3 k m).1)]
  have hs1 : (∑ m : Fin M, (1 - a m) * ηE m j *
      ∫ ω, ‖star (ghatE ω m j) ⬝ᵥ wE ω m j‖ ^ 2 ∂μ) =
      ∑ m : Fin M, (1 - a m) * ηE m j * (((L : ℝ) - (K : ℝ) + 1) * γE m j) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [(hterm1 m).2]
  have hs2 : (∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' *
      ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ) =
      ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' * δE m j :=
    Finset.sum_congr rfl fun j' hj' ↦ Finset.sum_congr rfl fun m _ ↦ by rw [(hterm2 j' hj' m).2]
  have hs3 : (∑ k : Fin K, ∑ m : Fin M, a m * ηI m k *
      ∫ ω, ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ) =
      ∑ k : Fin K, ∑ m : Fin M, a m * ηI m k * δE m j :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [(hterm3 k m).2]
  rw [hs1, hs2, hs3]
  simp only [ppzfClosedFormRfEnergy_def']
  have hsum1 : (∑ m : Fin M, (1 - a m) * ηE m j * (((L : ℝ) - (K : ℝ) + 1) * γE m j)) =
      ((L : ℝ) - (K : ℝ) + 1) * ∑ m : Fin M, (1 - a m) * ηE m j * γE m j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum1]
  have hρ0 : ρd ≠ 0 := hρd.ne'
  field_simp [hρ0]

private lemma indepFun_prod_fst_snd' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rw [show (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t from rfl,
    show (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ Set.univ by ext ⟨a, b⟩; simp,
    show (Prod.snd : α × β → β) ⁻¹' t = Set.univ ×ˢ t by ext ⟨a, b⟩; simp,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, one_mul]

private lemma indepFun_precomp_mp' {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {ν : Measure α}
    {φ : Ω → α} (hmp : MeasurePreserving φ μ ν) {f : α → β} {g : α → γ}
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g ν) :
    IndepFun (f ∘ φ) (g ∘ φ) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢; intro s t hs ht
  rw [show ((f ∘ φ) ⁻¹' s) ∩ ((g ∘ φ) ⁻¹' t) = φ ⁻¹' ((f ⁻¹' s) ∩ (g ⁻¹' t)) from rfl,
    show (f ∘ φ) ⁻¹' s = φ ⁻¹' (f ⁻¹' s) from rfl,
    show (g ∘ φ) ⁻¹' t = φ ⁻¹' (g ⁻¹' t) from rfl,
    hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hmp.measure_preimage (hf hs).nullMeasurableSet,
    hmp.measure_preimage (hg ht).nullMeasurableSet]
  exact hind s t hs ht

/-- **Exact Non-Gaussian Cascaded BD-RIS Expected RF Energy**: on the true non-Gaussian BD-RIS
aggregated channel `g_{mj}^E = h_{mj}^E + H_m^H \Theta z_j` and its LMMSE estimator
`\hat{g}_{mj}^E`, `euExpectedRfEnergy` with the true channel `g_{mj}^E` in all terms equals
`ppzfClosedFormRfEnergy` plus the exact LMMSE estimation-error contribution
`\delta_{mj} - \gamma_{mj}^E` and the fourth-order cascaded trace term
`((L - K + 1)/\gamma_{mj}^E)(c s)^2 \mathrm{tr}((\bar{\Theta}_{mj})^2)`. -/
theorem ppzf_expectedRfEnergy_exact_eq {M K J L N : ℕ} (hL : 1 < L) (hKL : K < L)
    (τ τc σnSq ρu : ℝ) (hτ : 0 < τ) (hρu : 0 < ρu)
    (a : Fin M → ℝ) {ρd : ℝ} (hρd : 0 < ρd)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    {βE : Fin M → Fin J → ℝ} (hβE : ∀ m j, 0 < βE m j)
    {γI : Fin M → Fin K → ℝ} (hγI : ∀ m k, 0 < γI m k)
    (Ω : Fin M → Matrix (Fin N) (Fin N) ℂ) (Ψ : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (hΩ : ∀ m, (Ω m).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (j : Fin J) :
    let δE : Fin M → Fin J → ℝ := fun m j' ↦ effectiveEuGain (βE m j') Θ (Ω m) (Ψ j')
    let γE : Fin M → Fin J → ℝ := fun m j' ↦ estVariance τ ρu (δE m j')
    let ApSpace := (Fin K → Fin L → ℂ) × Matrix (Fin L) (Fin K) ℂ ×
      (Fin J → ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ))
    let μAp : Fin M → Measure ApSpace := fun m ↦
      (Measure.pi fun _k : Fin K ↦
          properComplexGaussianMeasure (0 : Fin L → ℂ)
            (((βE m j - γE m j) : ℂ) • 1)).prod
        ((complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))).prod
          (Measure.pi fun j' : Fin J ↦
            (euChannelProductLaw L N (βE m j') (Ω m) (Ψ j')).prod
              (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)))
    let μ : Measure (Fin M → ApSpace) := Measure.pi μAp
    let gE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ := fun ω m j' ↦
      euAggregatedChannel Θ ((ω m).2.2 j').1.1 ((ω m).2.2 j').1.2.1 ((ω m).2.2 j').1.2.2
    let ghatE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ := fun ω m j' ↦
      channelEstimate τ ρu (δE m j') (gE ω m j') ((ω m).2.2 j').2
    let wI : (Fin M → ApSpace) → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k ↦ pzfPrecoder L K (γI m k) (ω m).2.1 k
    let wE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j' ↦ pmrtPrecoder L K (γE m j') (ω m).2.1 (ghatE ω m j')
    euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE gE gE wI wE j =
      ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE j +
        (τc - τ) * σnSq * ρd *
          ∑ m : Fin M, (1 - a m) * ηE m j *
            ((δE m j - γE m j) +
              ((L : ℝ) - (K : ℝ) + 1) / γE m j *
                (lmmseScale τ ρu (δE m j) * Real.sqrt (τ * ρu)) ^ 2 *
                (effectiveCascadedCov Θ (Ω m) (Ψ j) *
                  effectiveCascadedCov Θ (Ω m) (Ψ j)).trace.re) := by
  intro δE γE ApSpace μAp μ gE ghatE wI wE
  have hprob_ap : ∀ m : Fin M, IsProbabilityMeasure (μAp m) := fun m ↦ by
    dsimp [μAp]; infer_instance
  let _ : ∀ m : Fin M, IsProbabilityMeasure (μAp m) := hprob_ap
  have hmp_m : ∀ m : Fin M, MeasurePreserving (fun ω : Fin M → ApSpace ↦ ω m) μ (μAp m) :=
    measurePreserving_eval μAp
  have hδE_pos : ∀ m j', 0 < δE m j' := fun m j' ↦ lt_of_lt_of_le (hβE m j') (by
    dsimp only [δE]; rw [effectiveEuGain_def]
    linarith [effectiveCascadedCov_trace_re_nonneg (hΩ m) (hΨ j') Θ])
  have hγE_pos : ∀ m j', 0 < γE m j' := fun m j' ↦ estVariance_pos hτ hρu (hδE_pos m j')
  have hmeas_eval : ∀ m : Fin M, Measurable (fun ω : Fin M → ApSpace ↦ ω m) := measurable_pi_apply
  have hmeas_Ghmu : ∀ m : Fin M, Measurable (fun ω : Fin M → ApSpace ↦ (ω m).2.1) :=
    fun m ↦ measurable_fst.comp (measurable_snd.comp (hmeas_eval m))
  have hmeas_q : ∀ m j', Measurable (fun ω : Fin M → ApSpace ↦ (ω m).2.2 j') := fun m j' ↦
    (measurable_pi_apply j').comp (measurable_snd.comp (measurable_snd.comp (hmeas_eval m)))
  have hmeas_gE : ∀ m j', Measurable (fun ω : Fin M → ApSpace ↦ gE ω m j') := fun m j' ↦
    (measurable_euAggregatedChannel Θ).comp (measurable_fst.comp (hmeas_q m j'))
  have hmeas_ghatE : ∀ m j', Measurable (fun ω : Fin M → ApSpace ↦ ghatE ω m j') := fun m j' ↦
    (measurable_channelEstimate τ ρu (δE m j')).comp ((hmeas_gE m j').prodMk
      (measurable_snd.comp (hmeas_q m j')))
  have hmeas_wI : ∀ m k, Measurable (fun ω : Fin M → ApSpace ↦ wI ω m k) := fun m k ↦
    (measurable_pzfPrecoder L K (γI m k) k).comp (hmeas_Ghmu m)
  have hmeas_wE : ∀ m j', Measurable (fun ω : Fin M → ApSpace ↦ wE ω m j') := fun m j' ↦
    (measurable_pmrtPrecoder L K (γE m j')).comp ((hmeas_Ghmu m).prodMk (hmeas_ghatE m j'))
  let μ_q := fun m j' ↦ (euChannelProductLaw L N (βE m j') (Ω m) (Ψ j')).prod
    (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
  let μI := fun m ↦ complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))
  have hmp_qG : ∀ m j', MeasurePreserving (fun ω : Fin M → ApSpace ↦ ((ω m).2.2 j', (ω m).2.1))
      μ ((μ_q m j').prod (μI m)) := fun m j' ↦
    (((measurePreserving_eval (fun j'' : Fin J ↦ μ_q m j'') j').prod (MeasurePreserving.id _))
      |>.comp Measure.measurePreserving_swap |>.comp measurePreserving_snd).comp (hmp_m m)
  have hmp_q : ∀ m j', MeasurePreserving (fun ω : Fin M → ApSpace ↦ (ω m).2.2 j') μ (μ_q m j') :=
    fun m j' ↦ measurePreserving_fst.comp (hmp_qG m j')
  have hmp_G : ∀ m, MeasurePreserving (fun ω : Fin M → ApSpace ↦ (ω m).2.1) μ (μI m) :=
    fun m ↦ (measurePreserving_fst.comp measurePreserving_snd).comp (hmp_m m)
  have hterm1 : ∀ m : Fin M,
      Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wE ω m j‖ ^ 2) μ ∧
        ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j‖ ^ 2 ∂μ =
          ((L : ℝ) - (K : ℝ) + 1) * γE m j + (δE m j - γE m j) +
            (((L : ℝ) - (K : ℝ) + 1) / γE m j) *
              (lmmseScale τ ρu (δE m j) * Real.sqrt (τ * ρu)) ^ 2 *
              (effectiveCascadedCov Θ (Ω m) (Ψ j) *
                effectiveCascadedCov Θ (Ω m) (Ψ j)).trace.re := by
    intro m
    let F : (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) ×
        Matrix (Fin L) (Fin K) ℂ → ℝ := fun z ↦
      ‖star (euAggregatedChannel Θ z.1.1.1 z.1.1.2.1 z.1.1.2.2) ⬝ᵥ
        pmrtPrecoder L K (γE m j) z.2 (channelEstimate τ ρu (δE m j)
          (euAggregatedChannel Θ z.1.1.1 z.1.1.2.1 z.1.1.2.2) z.1.2)‖ ^ 2
    have hF_meas : Measurable F := by
      refine (continuous_norm.measurable.comp ?_).pow_const 2
      simp only [dotProduct, Pi.star_apply]
      have hg : Measurable (fun z :
          (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) ×
            Matrix (Fin L) (Fin K) ℂ ↦ euAggregatedChannel Θ z.1.1.1 z.1.1.2.1 z.1.1.2.2) :=
        (measurable_euAggregatedChannel Θ).comp (measurable_fst.comp measurable_fst)
      have hce := (measurable_channelEstimate τ ρu (δE m j)).comp
        (hg.prodMk (measurable_snd.comp measurable_fst))
      refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
      have hf1 := continuous_star.measurable.comp ((measurable_pi_apply l).comp hg)
      have hf2 := (measurable_pi_apply l).comp
        ((measurable_pmrtPrecoder L K (γE m j)).comp (measurable_snd.prodMk hce))
      exact hf1.mul hf2
    have hval := integral_normSq_dotProduct_trueEuChannel_pmrtPrecoder hL hKL hτ hρu
      (hβE m j) (hΩ m) (hΨ j) Θ (hγI m)
    refine ⟨?_, ?_⟩
    · have hint_F : Integrable F ((μ_q m j).prod (μI m)) := by
        by_contra hnot
        change ∫ ω, F ω ∂((μ_q m j).prod (μI m)) = _ at hval
        rw [integral_undef hnot] at hval
        have hLK : (0 : ℝ) < (L : ℝ) - (K : ℝ) + 1 := by
          have : (K : ℝ) < (L : ℝ) := by exact_mod_cast hKL
          linarith
        have herr : 0 ≤ δE m j - γE m j :=
          sub_nonneg.mpr (estVariance_le hτ.le hρu.le (hδE_pos m j).le)
        have htr := effectiveCascadedCov_sq_trace_re_nonneg (hΩ m) (hΨ j) Θ
        have hγ0 := hγE_pos m j
        linarith [show 0 < ((L : ℝ) - (K : ℝ) + 1) * γE m j + (δE m j - γE m j) +
          (((L : ℝ) - (K : ℝ) + 1) / γE m j) *
            (lmmseScale τ ρu (δE m j) * Real.sqrt (τ * ρu)) ^ 2 *
            (effectiveCascadedCov Θ (Ω m) (Ψ j) *
              effectiveCascadedCov Θ (Ω m) (Ψ j)).trace.re by positivity]
      exact (hmp_qG m j).integrable_comp_of_integrable hint_F
    · change ∫ ω, F ((ω m).2.2 j, (ω m).2.1) ∂μ = _
      have hm_eq := (hmp_qG m j).map_eq
      rw [← integral_map ((hmeas_q m j).prodMk (hmeas_Ghmu m)).aemeasurable
        hF_meas.aestronglyMeasurable, hm_eq]
      exact hval
  have hgE_mem : ∀ m j' l, MemLp (fun ω : Fin M → ApSpace ↦ gE ω m j' l) 2 μ := fun m j' l ↦
    MemLp.comp_measurePreserving
      ((memLp_euAggregatedChannel_apply' L N (βE m j') Θ (Ω m) (Ψ j') l).comp_fst _)
      (hmp_q m j')
  have hgE_cov : ∀ m j' l₁ l₂,
      ∫ ω : Fin M → ApSpace, gE ω m j' l₁ * star (gE ω m j' l₂) ∂μ =
        if l₁ = l₂ then (δE m j' : ℂ) else 0 := by
    intro m j' l₁ l₂
    have hmeas : Measurable (fun q :
        ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
        euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) :=
      (((measurable_pi_apply l₁).comp ((measurable_euAggregatedChannel Θ).comp
        measurable_fst)).mul (continuous_star.measurable.comp ((measurable_pi_apply l₂).comp
          ((measurable_euAggregatedChannel Θ).comp measurable_fst))))
    change ∫ ω, (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) ((ω m).2.2 j') ∂μ = _
    rw [← integral_map (hmeas_q m j').aemeasurable hmeas.aestronglyMeasurable,
      (hmp_q m j').map_eq,
      show (∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂) ∂μ_q m j') =
        ∫ r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
          euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁ *
            star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂)
          ∂euChannelProductLaw L N (βE m j') (Ω m) (Ψ j') by
        dsimp only [μ_q]
        rw [integral_fun_fst (f := fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
            euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁ *
              star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂)),
          probReal_univ, one_smul],
      integral_euAggregatedChannel_mul_conj L N (hβE m j').le (hΩ m) (hΨ j') Θ l₁ l₂]
  have hwI_int : ∀ m k, Integrable (fun ω : Fin M → ApSpace ↦ vecNormSq (wI ω m k)) μ := fun m k ↦
    (hmp_G m).integrable_comp_of_integrable (integrable_normSq_pzfPrecoder hKL (hγI m) k)
  have hwI_norm : ∀ m k, ∫ ω : Fin M → ApSpace, vecNormSq (wI ω m k) ∂μ = 1 := fun m k ↦ by
    change ∫ ω, (vecNormSq ∘ fun G ↦ pzfPrecoder L K (γI m k) G k) ((ω m).2.1) ∂μ = 1
    rw [← integral_map (hmeas_Ghmu m).aemeasurable
        (measurable_vecNormSq.comp (measurable_pzfPrecoder L K (γI m k) k)).aestronglyMeasurable,
      (hmp_G m).map_eq]
    dsimp only [Function.comp_apply, μI]
    exact integral_normSq_pzfPrecoder hKL (hγI m) k
  have hwE_int_norm : ∀ m j',
      Integrable (fun ω : Fin M → ApSpace ↦ vecNormSq (wE ω m j')) μ ∧
        ∫ ω : Fin M → ApSpace, vecNormSq (wE ω m j') ∂μ = 1 := by
    intro m j'
    have hSigmaI : (Matrix.diagonal fun k : Fin K ↦ (γI m k : ℂ)).PosDef :=
      posDef_diagonal_ofReal' (hγI m)
    let ghat : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) →
        Fin L → ℂ := fun q ↦
      channelEstimate τ ρu (δE m j') (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2
    have hghat_meas : Measurable ghat :=
      (measurable_channelEstimate τ ρu (δE m j')).comp
        ((measurable_euAggregatedChannel Θ).comp measurable_fst |>.prodMk measurable_snd)
    let W : (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) ×
        Matrix (Fin L) (Fin K) ℂ → ℝ := fun z ↦
      vecNormSq (pmrtPrecoder L K (γE m j') z.2 (ghat z.1))
    have hW_meas : Measurable W :=
      measurable_vecNormSq.comp
        ((measurable_pmrtPrecoder L K (γE m j')).comp (measurable_snd.prodMk
          (hghat_meas.comp measurable_fst)))
    have hW_eq : W = fun z ↦ pmrtNormFactor L K (γE m j') ^ 2 *
        vecNormSq (Matrix.orthProjCompl z.2 *ᵥ ghat z.1) := by
      funext z; simp only [W, pmrtPrecoder_def', pmrtProjMatrix_def', vecNormSq_smul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hghat2 : Integrable (fun q ↦ channelNormSq (ghat q)) (μ_q m j') := by
      let c := lmmseScale τ ρu (δE m j'); let s := Real.sqrt (τ * ρu)
      have h1 := (integrable_channelNormSq_euAggregatedChannel L N (βE m j') Θ (Ω m)
        (Ψ j')).comp_fst
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
      have h2 := (integrable_channelNormSq_properComplexGaussian L 1).comp_snd
        (euChannelProductLaw L N (βE m j') (Ω m) (Ψ j'))
      refine ((h1.const_mul (2 * (c * s) ^ 2)).add (h2.const_mul (2 * c ^ 2))).mono'
        (measurable_channelNormSq'.comp hghat_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (channelNormSq_nonneg _)]
      simp only [ghat, channelNormSq_def, channelEstimate_apply, Finset.mul_sum,
        Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hl : (lmmseScale τ ρu (δE m j') : ℂ) *
          (((Real.sqrt (τ * ρu) : ℝ) : ℂ) *
            euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l + q.2 l) =
          ((c * s : ℝ) : ℂ) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l +
            (c : ℂ) * q.2 l := by simp only [c, s]; push_cast; ring
      rw [hl]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
        (((c * s : ℝ) : ℂ) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l)
        ((c : ℂ) * q.2 l)) 2
      have h2ab : (‖((c * s : ℝ) : ℂ) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l‖ +
          ‖(c : ℂ) * q.2 l‖) ^ 2 ≤
          2 * (‖((c * s : ℝ) : ℂ) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l‖ ^ 2 +
            ‖(c : ℂ) * q.2 l‖ ^ 2) := by
        nlinarith [sq_nonneg (‖((c * s : ℝ) : ℂ) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l‖ -
          ‖(c : ℂ) * q.2 l‖)]
      calc ‖((c * s : ℝ) : ℂ) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l +
              (c : ℂ) * q.2 l‖ ^ 2
          ≤ 2 * (‖((c * s : ℝ) : ℂ) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l‖ ^ 2 +
              ‖(c : ℂ) * q.2 l‖ ^ 2) := hsq.trans h2ab
        _ = 2 * (c * s) ^ 2 * ‖euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l‖ ^ 2 +
              2 * c ^ 2 * ‖q.2 l‖ ^ 2 := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hint_unnorm : Integrable (fun z : _ × Matrix (Fin L) (Fin K) ℂ ↦
        vecNormSq (Matrix.orthProjCompl z.2 *ᵥ ghat z.1)) ((μ_q m j').prod (μI m)) := by
      have hm : Measurable (fun z : _ × Matrix (Fin L) (Fin K) ℂ ↦
          vecNormSq (Matrix.orthProjCompl z.2 *ᵥ ghat z.1)) := by
        refine measurable_vecNormSq.comp (Measurable.of_eval fun l ↦ ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun l' _ ↦
          ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
            (measurable_orthProjCompl.comp measurable_snd)).mul
            ((measurable_pi_apply l').comp (hghat_meas.comp measurable_fst))
      refine ((hghat2.const_mul (L : ℝ)).const_mul (L : ℝ) |>.comp_fst (μI m)).mono'
        hm.aestronglyMeasurable ?_
      have hset : MeasurableSet
          {z : (((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) ×
            Matrix (Fin L) (Fin K) ℂ | IsUnit (z.2ᴴ * z.2).det} :=
        measurable_snd measurableSet_isUnit_det_gram'
      have hae : ∀ᵐ z ∂((μ_q m j').prod (μI m)), IsUnit (z.2ᴴ * z.2).det := by
        rw [Measure.ae_prod_iff_ae_ae hset]
        exact Filter.Eventually.of_forall fun _ ↦
          ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le (hγI m)
      filter_upwards [hae] with z hz
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      simp only [vecNormSq_apply, channelNormSq_def, Matrix.mulVec, dotProduct]
      calc ∑ l : Fin L, ‖∑ l' : Fin L, Matrix.orthProjCompl z.2 l l' * ghat z.1 l'‖ ^ 2
          ≤ ∑ _l : Fin L, (L : ℝ) * ∑ l' : Fin L, ‖ghat z.1 l'‖ ^ 2 := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have h1 : ‖∑ l' : Fin L, Matrix.orthProjCompl z.2 l l' * ghat z.1 l'‖ ≤
                ∑ l' : Fin L, ‖ghat z.1 l'‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ ↦ by
                rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
                  (Matrix.norm_orthProjCompl_apply_le_one hz l l'))
            calc ‖∑ l' : Fin L, Matrix.orthProjCompl z.2 l l' * ghat z.1 l'‖ ^ 2
                ≤ (∑ l' : Fin L, ‖ghat z.1 l'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ ≤ (L : ℝ) * ∑ l' : Fin L, ‖ghat z.1 l'‖ ^ 2 := by
                  simpa [Finset.card_univ, Fintype.card_fin, mul_comm] using
                    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
                      (fun l' ↦ ‖ghat z.1 l'‖) (fun _ ↦ (1 : ℝ))
        _ = (L : ℝ) * ((L : ℝ) * ∑ l' : Fin L, ‖ghat z.1 l'‖ ^ 2) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hint_W : Integrable W ((μ_q m j').prod (μI m)) := by
      rw [hW_eq]; exact hint_unnorm.const_mul _
    refine ⟨(hmp_qG m j').integrable_comp_of_integrable hint_W, ?_⟩
    change ∫ ω, W ((ω m).2.2 j', (ω m).2.1) ∂μ = 1
    rw [← integral_map ((hmeas_q m j').prodMk (hmeas_Ghmu m)).aemeasurable
        hW_meas.aestronglyMeasurable, (hmp_qG m j').map_eq, hW_eq, integral_const_mul,
      integral_prod _ hint_unnorm]
    have hinner : ∀ q,
        (∫ G : Matrix (Fin L) (Fin K) ℂ, vecNormSq (Matrix.orthProjCompl G *ᵥ ghat q) ∂μI m) =
          (((L : ℝ) - (K : ℝ)) / (L : ℝ)) * channelNormSq (ghat q) := by
      intro q
      have hae : (fun G : Matrix (Fin L) (Fin K) ℂ ↦
          vecNormSq (Matrix.orthProjCompl G *ᵥ ghat q)) =ᵐ[μI m]
          fun G ↦ (star (ghat q) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ ghat q)).re := by
        filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le (hγI m)] with G hG
        rw [vecNormSq_eq_dotProduct_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, Matrix.orthProjCompl_conjTranspose,
          Matrix.orthProjCompl_mul_orthProjCompl hG]
      rw [integral_congr_ae hae]
      have hint_entry (l l' : Fin L) :
          Integrable (fun Z : Matrix (Fin L) (Fin K) ℂ ↦ Matrix.orthProjCompl Z l l') (μI m) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
            measurable_orthProjCompl).aestronglyMeasurable ?_
        filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le (hγI m)] with Z hZ
        exact Matrix.norm_orthProjCompl_apply_le_one hZ l l'
      have hint_qf : Integrable (fun G : Matrix (Fin L) (Fin K) ℂ ↦
          star (ghat q) ⬝ᵥ (Matrix.orthProjCompl G *ᵥ ghat q)) (μI m) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        exact integrable_finsetSum Finset.univ fun l _ ↦
          (integrable_finsetSum Finset.univ fun l' _ ↦ (hint_entry l l').mul_const _).const_mul _
      have hre := RCLike.reCLM.integral_comp_comm hint_qf
      simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
      rw [hre, integral_quadForm_orthProjCompl_complexGaussianMatrix hKL.le hSigmaI _ _,
        ← ofReal_channelNormSq_eq_dotProduct, Nat.cast_sub hKL.le, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hinner]
    rw [integral_const_mul, integral_channelNormSq_euChannelEst L N hτ.le hρu.le (hβE m j').le
      (hΩ m) (hΨ j') Θ, pmrtNormFactor_sq hKL.le (hγE_pos m j').le]
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLK : (L : ℝ) - (K : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : L ≠ K))
    have hγ0 : γE m j' ≠ 0 := (hγE_pos m j').ne'
    field_simp [hL0, hLK, hγ0]
    rfl
  have hind_gE_wE : ∀ m j', j' ≠ j →
      IndepFun (fun ω : Fin M → ApSpace ↦ gE ω m j) (fun ω : Fin M → ApSpace ↦ wE ω m j') μ := by
    intro m j' hjne
    let φ1 : (Fin J → ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) →
        Fin L → ℂ := fun x ↦ euAggregatedChannel Θ (x j).1.1 (x j).1.2.1 (x j).1.2.2
    let φ2 : (Fin J → ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) →
        Fin L → ℂ := fun x ↦ channelEstimate τ ρu (δE m j')
      (euAggregatedChannel Θ (x j').1.1 (x j').1.2.1 (x j').1.2.2) (x j').2
    have hφ1_meas : Measurable φ1 :=
      (measurable_euAggregatedChannel Θ).comp (measurable_fst.comp (measurable_pi_apply j))
    have hφ2_meas : Measurable φ2 := by
      have harg : Measurable (fun x : Fin J →
          ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
          (euAggregatedChannel Θ (x j').1.1 (x j').1.2.1 (x j').1.2.2, (x j').2)) :=
        ((measurable_euAggregatedChannel Θ).comp (measurable_fst.comp (measurable_pi_apply j')))
          |>.prodMk (measurable_snd.comp (measurable_pi_apply j'))
      exact (measurable_channelEstimate τ ρu (δE m j')).comp harg
    have hind_12 : IndepFun φ1 φ2 (Measure.pi fun j'' : Fin J ↦ μ_q m j'') :=
      ((iIndepFun_pi (μ := fun j'' : Fin J ↦ μ_q m j'') (X := fun _ x ↦ x)
        fun _ ↦ aemeasurable_id).indepFun hjne.symm).comp
        ((measurable_euAggregatedChannel Θ).comp measurable_fst)
        ((measurable_channelEstimate (L := L) τ ρu (δE m j')).comp
          (((measurable_euAggregatedChannel Θ).comp measurable_fst).prodMk measurable_snd))
    let μ_pi := Measure.pi fun j'' : Fin J ↦ μ_q m j''
    have hind_triple : IndepFun (fun y : Matrix (Fin L) (Fin K) ℂ × (Fin J → _) ↦ φ1 y.2)
        (fun y : Matrix (Fin L) (Fin K) ℂ × (Fin J → _) ↦ (y.1, φ2 y.2)) ((μI m).prod μ_pi) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
      let h_ind : Matrix (Fin L) (Fin K) ℂ × (Fin J → _) → ℝ := fun y ↦
        (s.indicator (fun _ ↦ (1 : ℝ)) (φ1 y.2)) * (t.indicator (fun _ ↦ (1 : ℝ)) (y.1, φ2 y.2))
      have h1_int : Integrable (fun x : Fin J → _ ↦ s.indicator (fun _ ↦ (1 : ℝ)) (φ1 x)) μ_pi :=
        (integrable_const (1 : ℝ)).indicator (hφ1_meas hs)
      have h2_int : Integrable (fun y : Matrix (Fin L) (Fin K) ℂ × (Fin J → _) ↦
          t.indicator (fun _ ↦ (1 : ℝ)) (y.1, φ2 y.2)) ((μI m).prod μ_pi) :=
        (integrable_const (1 : ℝ)).indicator
          ((measurable_fst.prodMk (hφ2_meas.comp measurable_snd)) ht)
      have hprod_int : Integrable h_ind ((μI m).prod μ_pi) := by
        refine (integrable_const (1 : ℝ)).mono'
          (((h1_int.comp_snd (μI m)).aestronglyMeasurable).mul h2_int.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [h_ind]; rw [Real.norm_eq_abs, abs_mul]
        have ha : |s.indicator (fun _ ↦ (1 : ℝ)) (φ1 y.2)| ≤ 1 := by
          by_cases hx : φ1 y.2 ∈ s <;> simp [hx]
        have hb : |t.indicator (fun _ ↦ (1 : ℝ)) (y.1, φ2 y.2)| ≤ 1 := by
          by_cases hy : (y.1, φ2 y.2) ∈ t <;> simp [hy]
        calc |s.indicator (fun _ ↦ (1 : ℝ)) (φ1 y.2)| *
              |t.indicator (fun _ ↦ (1 : ℝ)) (y.1, φ2 y.2)|
            ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      have h_lhs : (((μI m).prod μ_pi) ((fun y ↦ φ1 y.2) ⁻¹' s ∩
          (fun y ↦ (y.1, φ2 y.2)) ⁻¹' t)).toReal = ∫ y, h_ind y ∂((μI m).prod μ_pi) := by
        have hind_set : (fun y : Matrix (Fin L) (Fin K) ℂ × (Fin J → _) ↦ h_ind y) =
            ((fun y ↦ φ1 y.2) ⁻¹' s ∩ (fun y ↦ (y.1, φ2 y.2)) ⁻¹' t).indicator
              (fun _ ↦ (1 : ℝ)) := by
          ext y; by_cases h1 : φ1 y.2 ∈ s <;> by_cases h2 : (y.1, φ2 y.2) ∈ t <;> simp [h_ind, h1,
            h2]
        have hm_st : MeasurableSet ((fun y : Matrix (Fin L) (Fin K) ℂ × (Fin J →
          _) ↦ φ1 y.2) ⁻¹' s ∩
            (fun y ↦ (y.1, φ2 y.2)) ⁻¹' t) :=
          ((hφ1_meas.comp measurable_snd) hs).inter
            ((measurable_fst.prodMk (hφ2_meas.comp measurable_snd)) ht)
        rw [hind_set, integral_indicator hm_st]
        simp [Measure.real]
      have h_fub : ∫ y, h_ind y ∂((μI m).prod μ_pi) =
          ∫ G : Matrix (Fin L) (Fin K) ℂ,
            (∫ x : Fin J → _, s.indicator (fun _ ↦ (1 : ℝ)) (φ1 x) *
              t.indicator (fun _ ↦ (1 : ℝ)) (G, φ2 x) ∂μ_pi) ∂μI m := integral_prod _ hprod_int
      have h_inner_ind : ∀ G : Matrix (Fin L) (Fin K) ℂ,
          (∫ x : Fin J → _, s.indicator (fun _ ↦ (1 : ℝ)) (φ1 x) *
            t.indicator (fun _ ↦ (1 : ℝ)) (G, φ2 x) ∂μ_pi) =
          (∫ x : Fin J → _, s.indicator (fun _ ↦ (1 : ℝ)) (φ1 x) ∂μ_pi) *
            (∫ x : Fin J → _, t.indicator (fun _ ↦ (1 : ℝ)) (G, φ2 x) ∂μ_pi) := by
        intro G
        have hG_meas : Measurable (fun z : Fin L → ℂ ↦ (G, z)) :=
          measurable_const.prodMk measurable_id
        have hind_ind : (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) (φ1 x)) ⟂ᵢ[μ_pi]
            (fun x ↦ t.indicator (fun _ ↦ (1 : ℝ)) (G, φ2 x)) :=
          hind_12.comp (measurable_const.indicator hs)
            ((measurable_const.indicator ht).comp hG_meas)
        exact hind_ind.integral_fun_mul_eq_mul_integral
          h1_int.aestronglyMeasurable
          ((integrable_const (1 : ℝ)).indicator ((hG_meas.comp hφ2_meas) ht)).aestronglyMeasurable
      simp_rw [h_inner_ind] at h_fub; rw [integral_const_mul] at h_fub
      have h_rhs1 : (μ_pi (φ1 ⁻¹' s)).toReal =
          ∫ x : Fin J → _, s.indicator (fun _ ↦ (1 : ℝ)) (φ1 x) ∂μ_pi := by
        have heq : (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ)) (φ1 x)) =
            (φ1 ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
          ext x; by_cases hx : φ1 x ∈ s <;> simp [hx]
        rw [heq, integral_indicator (hφ1_meas hs)]; simp [Measure.real]
      have h_rhs2 : (((μI m).prod μ_pi) ((fun y ↦ (y.1, φ2 y.2)) ⁻¹' t)).toReal =
          ∫ G : Matrix (Fin L) (Fin K) ℂ,
            (∫ x : Fin J → _, t.indicator (fun _ ↦ (1 : ℝ)) (G, φ2 x) ∂μ_pi) ∂μI m := by
        have heq : (fun y : Matrix (Fin L) (Fin K) ℂ × (Fin J → _) ↦
            t.indicator (fun _ ↦ (1 : ℝ)) (y.1, φ2 y.2)) =
            ((fun y ↦ (y.1, φ2 y.2)) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) := by
          ext y; by_cases hy : (y.1, φ2 y.2) ∈ t <;> simp [hy]
        have hm_t : MeasurableSet
            ((fun y : Matrix (Fin L) (Fin K) ℂ × (Fin J → _) ↦ (y.1, φ2 y.2)) ⁻¹' t) :=
          (measurable_fst.prodMk (hφ2_meas.comp measurable_snd)) ht
        have h_int_eq : ∫ y : Matrix (Fin L) (Fin K) ℂ × (Fin J → _),
            t.indicator (fun _ ↦ (1 : ℝ)) (y.1, φ2 y.2) ∂((μI m).prod μ_pi) =
            (((μI m).prod μ_pi) ((fun y ↦ (y.1, φ2 y.2)) ⁻¹' t)).toReal := by
          rw [heq, integral_indicator hm_t]
          simp [Measure.real]
        rw [← h_int_eq, integral_prod _ h2_int]
      have h_m1 : (((μI m).prod μ_pi) ((fun y ↦ φ1 y.2) ⁻¹' s)).toReal =
          (μ_pi (φ1 ⁻¹' s)).toReal := by
        rw [show (fun y : Matrix (Fin L) (Fin K) ℂ × (Fin J → _) ↦ φ1 y.2) ⁻¹' s =
          Set.univ ×ˢ (φ1 ⁻¹' s) by ext y; simp, Measure.prod_prod, measure_univ, one_mul]
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top
        (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul, h_lhs, h_fub, h_m1,
        h_rhs1, h_rhs2]
    exact (indepFun_precomp_mp' (measurePreserving_snd.comp (hmp_m m))
      (hφ1_meas.comp measurable_snd) (measurable_fst.prodMk (hφ2_meas.comp measurable_snd))
      hind_triple).comp measurable_id (measurable_pmrtPrecoder L K (γE m j'))
  have hind_gE_wI : ∀ m k,
      IndepFun (fun ω : Fin M → ApSpace ↦ gE ω m j) (fun ω : Fin M → ApSpace ↦ wI ω m k) μ := by
    intro m k
    exact (indepFun_precomp_mp' (measurePreserving_snd.comp (hmp_m m))
      measurable_snd measurable_fst (indepFun_prod_fst_snd' _ _).symm).comp
      ((measurable_euAggregatedChannel Θ).comp (measurable_fst.comp (measurable_pi_apply j)))
      (measurable_pzfPrecoder L K (γI m k) k)
  have hterm2 : ∀ j' ∈ Finset.univ.erase j, ∀ m : Fin M,
      Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2) μ ∧
        ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ = δE m j := fun j' hj' m ↦
    integral_normSq_dotProduct_indep_unitPrecoder
      (fun l ↦ (measurable_pi_apply l).comp (hmeas_gE m j))
      (fun l ↦ (measurable_pi_apply l).comp (hmeas_wE m j'))
      (hgE_mem m j) (hwE_int_norm m j').1 (hgE_cov m j) (hwE_int_norm m j').2
      (hind_gE_wE m j' (Finset.ne_of_mem_erase hj'))
  have hterm3 : ∀ k : Fin K, ∀ m : Fin M,
      Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2) μ ∧
        ∫ ω, ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ = δE m j := fun k m ↦
    integral_normSq_dotProduct_indep_unitPrecoder
      (fun l ↦ (measurable_pi_apply l).comp (hmeas_gE m j))
      (fun l ↦ (measurable_pi_apply l).comp (hmeas_wI m k))
      (hgE_mem m j) (hwI_int m k) (hgE_cov m j) (hwI_norm m k) (hind_gE_wI m k)
  rw [integral_euReceivedRfEnergy_eq τ τc σnSq a ρd ηI ηE gE gE wI wE j
    (fun m ↦ (hterm1 m).1) (fun j' hj' m ↦ (hterm2 j' hj' m).1)
    (fun k m ↦ (hterm3 k m).1)]
  have hs1 : (∑ m : Fin M, (1 - a m) * ηE m j *
      ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j‖ ^ 2 ∂μ) =
      ((L : ℝ) - (K : ℝ) + 1) * (∑ m : Fin M, (1 - a m) * ηE m j * γE m j) +
        ∑ m : Fin M, (1 - a m) * ηE m j *
          ((δE m j - γE m j) +
            (((L : ℝ) - (K : ℝ) + 1) / γE m j) *
              (lmmseScale τ ρu (δE m j) * Real.sqrt (τ * ρu)) ^ 2 *
              (effectiveCascadedCov Θ (Ω m) (Ψ j) *
                effectiveCascadedCov Θ (Ω m) (Ψ j)).trace.re) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [(hterm1 m).2]
    ring
  have hs2 : (∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' *
      ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ) =
      ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' * δE m j :=
    Finset.sum_congr rfl fun j' hj' ↦ Finset.sum_congr rfl fun m _ ↦ by rw [(hterm2 j' hj' m).2]
  have hs3 : (∑ k : Fin K, ∑ m : Fin M, a m * ηI m k *
      ∫ ω, ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ) =
      ∑ k : Fin K, ∑ m : Fin M, a m * ηI m k * δE m j :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [(hterm3 k m).2]
  rw [hs1, hs2, hs3]
  simp only [ppzfClosedFormRfEnergy_def']
  simp_rw [mul_pow, mul_comm (lmmseScale τ ρu _ ^ 2) (Real.sqrt (τ * ρu) ^ 2)]
  have hρ0 : ρd ≠ 0 := hρd.ne'
  field_simp [hρ0]
  ring

private lemma measurable_and_integrable_euReceivedRfEnergy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M K J L : ℕ} (hL : 1 < L) (hKL : K < L)
    (τ τc σnSq : ℝ) (a : Fin M → ℝ) (ρd : ℝ)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    {γI : Fin M → Fin K → ℝ} (hγI_pos : ∀ m k, 0 < γI m k)
    {δE γE : Fin M → Fin J → ℝ} (hδE : ∀ m j, 0 ≤ δE m j) (hγE_pos : ∀ m j, 0 < γE m j)
    (gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (ghatI : Ω → Fin M → Fin K → Fin L → ℂ) (ghatE : Ω → Fin M → Fin J → Fin L → ℂ)
    (hgE_meas : ∀ m j l, Measurable fun ω ↦ gE ω m j l)
    (hghatI_meas : ∀ m, Measurable fun ω ↦ iuEstMatrix (ghatI ω m))
    (hghatE_meas : ∀ m j, Measurable fun ω ↦ ghatE ω m j)
    (hgE_law : ∀ m j, HasLaw (fun ω ↦ gE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((δE m j : ℂ) • 1)) μ)
    (hghatI_law : ∀ m, HasLaw (fun ω ↦ iuEstMatrix (ghatI ω m))
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))) μ)
    (hghatE_law : ∀ m j, HasLaw (fun ω ↦ ghatE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)) μ)
    (hindep_estIE : ∀ m j, IndepFun (fun ω ↦ iuEstMatrix (ghatI ω m))
      (fun ω ↦ ghatE ω m j) μ)
    (hindep_gE_wE : ∀ m j j', j' ≠ j → IndepFun (fun ω ↦ gE ω m j)
      (fun ω ↦ (iuEstMatrix (ghatI ω m), ghatE ω m j')) μ)
    (hindep_gE_wI : ∀ m j, IndepFun (fun ω ↦ gE ω m j)
      (fun ω ↦ iuEstMatrix (ghatI ω m)) μ) (j : Fin J) :
    let wI : Ω → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k ↦ pzfPrecoder L K (γI m k) (iuEstMatrix (ghatI ω m)) k
    let wE : Ω → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j' ↦ pmrtPrecoder L K (γE m j') (iuEstMatrix (ghatI ω m)) (ghatE ω m j')
    Measurable (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE ghatE gE wI wE j) ∧
      Integrable (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE ghatE gE wI wE j) μ := by
  intro wI wE
  rw [funext (euReceivedRfEnergy_def' τ τc σnSq a ρd ηI ηE ghatE gE wI wE j)]
  have hdot_meas : ∀ (u v : Ω → Fin L → ℂ),
      (∀ l, Measurable fun ω ↦ u ω l) → (∀ l, Measurable fun ω ↦ v ω l) →
      Measurable fun ω ↦ ‖star (u ω) ⬝ᵥ v ω‖ ^ 2 := by
    intro u v hu hv
    refine (continuous_norm.measurable.comp ?_).pow_const 2
    simp only [dotProduct, Pi.star_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      (continuous_star.measurable.comp (hu l)).mul (hv l)
  have hwI_m : ∀ m k l, Measurable fun ω ↦ wI ω m k l := fun m k l ↦
    (measurable_pi_apply l).comp ((measurable_pzfPrecoder L K (γI m k) k).comp (hghatI_meas m))
  have hwE_m : ∀ m j' l, Measurable fun ω ↦ wE ω m j' l := fun m j' l ↦
    (measurable_pi_apply l).comp
      ((measurable_pmrtPrecoder L K (γE m j')).comp ((hghatI_meas m).prodMk (hghatE_meas m j')))
  refine ⟨?_, ?_⟩
  · refine measurable_const.mul (Measurable.add
      (((measurable_const.mul (Finset.measurable_sum Finset.univ
        fun m _ ↦ measurable_const.mul (hdot_meas _ _
          (fun l ↦ (measurable_pi_apply l).comp (hghatE_meas m j)) (hwE_m m j)))).add
      (measurable_const.mul (Finset.measurable_sum _ fun j' _ ↦ Finset.measurable_sum Finset.univ
        fun m _ ↦ measurable_const.mul (hdot_meas _ _ (hgE_meas m j) (hwE_m m j'))))).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum
        Finset.univ fun m _ ↦ measurable_const.mul (hdot_meas _ _ (hgE_meas m j) (hwI_m m k)))))
      measurable_const)
  · have h1 : Integrable (fun ω ↦ ρd * ∑ m : Fin M, (1 - a m) * ηE m j *
        ‖star (ghatE ω m j) ⬝ᵥ wE ω m j‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun m _ ↦
        (integral_normSq_dotProduct_euChannelEst_pmrtPrecoder hL hKL (hγI_pos m) (hγE_pos m j)
          (fun ω ↦ iuEstMatrix (ghatI ω m)) (fun ω ↦ ghatE ω m j)
          (hghatI_law m) (hghatE_law m j) (hindep_estIE m j)).1.const_mul _).const_mul _
    have h2 : Integrable (fun ω ↦ ρd * ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M,
        (1 - a m) * ηE m j' * ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2) μ :=
      (integrable_finsetSum _ fun j' hj' ↦ integrable_finsetSum Finset.univ fun m _ ↦ by
        have hwE_int : Integrable (fun ω ↦ vecNormSq (wE ω m j')) μ := by
          have hpl := (hindep_estIE m j').hasLaw_prod (hghatI_law m) (hghatE_law m j')
          have h0 := integrable_normSq_pmrtPrecoder hKL (hγI_pos m) (hγE_pos m j')
          rw [← hpl.map_eq] at h0
          exact (integrable_map_measure (measurable_vecNormSq.comp
            (measurable_pmrtPrecoder L K (γE m j'))).aestronglyMeasurable
            hpl.aemeasurable).mp h0
        have hwE_norm : ∫ ω, vecNormSq (wE ω m j') ∂μ = 1 :=
          (((hindep_estIE m j').hasLaw_prod (hghatI_law m) (hghatE_law m j')).integral_comp
            (measurable_vecNormSq.comp
              (measurable_pmrtPrecoder L K (γE m j'))).aestronglyMeasurable).trans
            (integral_normSq_pmrtPrecoder hKL (hγI_pos m) (hγE_pos m j'))
        exact (integral_normSq_dotProduct_indep_unitPrecoder (hgE_meas m j) (hwE_m m j')
          (memLp_eval_of_hasLaw_properComplexGaussian' (hgE_law m j)) hwE_int
          (integral_mul_conj_of_hasLaw_isotropic (hδE m j) (hgE_law m j)) hwE_norm
          ((hindep_gE_wE m j j' (Finset.ne_of_mem_erase hj')).comp measurable_id
            (measurable_pmrtPrecoder L K (γE m j')))).1.const_mul _).const_mul _
    have h3 : Integrable (fun ω ↦ ρd * ∑ k : Fin K, ∑ m : Fin M,
        a m * ηI m k * ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun m _ ↦ by
        have hwI_int : Integrable (fun ω ↦ vecNormSq (wI ω m k)) μ := by
          have h0 := integrable_normSq_pzfPrecoder hKL (hγI_pos m) k
          rw [← (hghatI_law m).map_eq] at h0
          exact (integrable_map_measure (measurable_vecNormSq.comp
            (measurable_pzfPrecoder L K (γI m k) k)).aestronglyMeasurable
            (hghatI_law m).aemeasurable).mp h0
        have hwI_norm : ∫ ω, vecNormSq (wI ω m k) ∂μ = 1 :=
          ((hghatI_law m).integral_comp (measurable_vecNormSq.comp
            (measurable_pzfPrecoder L K (γI m k) k)).aestronglyMeasurable).trans
            (integral_normSq_pzfPrecoder hKL (hγI_pos m) k)
        exact (integral_normSq_dotProduct_indep_unitPrecoder (hgE_meas m j) (hwI_m m k)
          (memLp_eval_of_hasLaw_properComplexGaussian' (hgE_law m j)) hwI_int
          (integral_mul_conj_of_hasLaw_isotropic (hδE m j) (hgE_law m j)) hwI_norm
          ((hindep_gE_wI m j).comp measurable_id
            (measurable_pzfPrecoder L K (γI m k) k))).1.const_mul _).const_mul _
    exact (((h1.add h2).add h3).add (integrable_const (1 : ℝ))).const_mul _

/-- **Proposition 2 Lower Bound (`Theorem:RF:PPZF`, `eq:NLEH:av_bound`, line 759)**: for any
probability space and fading/precoding distribution satisfying the Proposition 2 second-moment
identities and the sub-threshold convexity condition `E_j \le \chi` almost surely (`\phi \ge 0`,
`\xi \ge 0`), `\Phi_j(Q_j^{\mathrm{PZF}}) \le \mathbb{E}[\Phi_j(E_j)]`. -/
theorem ppzf_averageHarvestedEnergy_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M K J L : ℕ}
    (τ τc σnSq φ ξ χ : ℝ) (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ)
    (a : Fin M → ℝ) {ρd : ℝ} (hρd : 0 < ρd)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (δE γE : Fin M → Fin J → ℝ)
    (gE_sig gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ)
    (wE : Ω → Fin M → Fin J → Fin L → ℂ) (j : Fin J)
    (hE_meas : Measurable (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j))
    (hint_sig : ∀ m, Integrable (fun ω ↦ ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2) μ)
    (hint_wE : ∀ m, ∀ j' ∈ Finset.univ.erase j,
      Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2) μ)
    (hint_wI : ∀ m k, Integrable (fun ω ↦ ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2) μ)
    (hsig : ∀ m, ∫ ω, ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2 ∂μ =
      ((L : ℝ) - (K : ℝ) + 1) * γE m j)
    (hwE : ∀ m, ∀ j' ∈ Finset.univ.erase j,
      ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ = δE m j)
    (hwI : ∀ m k, ∫ ω, ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ = δE m j)
    (hae_le : ∀ᵐ ω ∂μ, euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j ω ≤ χ) :
    normalizedHarvestedEnergy φ ξ χ
        (ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE j) ≤
      ∫ ω, normalizedHarvestedEnergy φ ξ χ
        (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j ω) ∂μ := by
  have hE_int : Integrable (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j) μ := by
    rw [funext (euReceivedRfEnergy_def' τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j)]
    have h1 : Integrable (fun ω ↦ ρd * ∑ m : Fin M, (1 - a m) * ηE m j *
        ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun m _ ↦ (hint_sig m).const_mul _).const_mul _
    have h2 : Integrable (fun ω ↦ ρd * ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M,
        (1 - a m) * ηE m j' * ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2) μ :=
      (integrable_finsetSum _ fun j' hj' ↦
        integrable_finsetSum Finset.univ fun m _ ↦ (hint_wE m j' hj').const_mul _).const_mul _
    have h3 : Integrable (fun ω ↦ ρd * ∑ k : Fin K, ∑ m : Fin M,
        a m * ηI m k * ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦ (hint_wI m k).const_mul _).const_mul _
    exact (((h1.add h2).add h3).add (integrable_const (1 : ℝ))).const_mul _
  have hmean : euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j =
      ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE j := by
    rw [integral_euReceivedRfEnergy_eq τ τc σnSq a ρd ηI ηE gE_sig gE wI wE j hint_sig
      (fun j' hj' m ↦ hint_wE m j' hj') (fun k m ↦ hint_wI m k)]
    have hs1 : (∑ m : Fin M, (1 - a m) * ηE m j *
        ∫ ω, ‖star (gE_sig ω m j) ⬝ᵥ wE ω m j‖ ^ 2 ∂μ) =
        ((L : ℝ) - (K : ℝ) + 1) * ∑ m : Fin M, (1 - a m) * ηE m j * γE m j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hsig m]; ring
    have hs2 : (∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' *
        ∫ ω, ‖star (gE ω m j) ⬝ᵥ wE ω m j'‖ ^ 2 ∂μ) =
        ∑ j' ∈ Finset.univ.erase j, ∑ m : Fin M, (1 - a m) * ηE m j' * δE m j :=
      Finset.sum_congr rfl fun j' hj' ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hwE m j' hj']
    have hs3 : (∑ k : Fin K, ∑ m : Fin M, a m * ηI m k *
        ∫ ω, ‖star (gE ω m j) ⬝ᵥ wI ω m k‖ ^ 2 ∂μ) =
        ∑ k : Fin K, ∑ m : Fin M, a m * ηI m k * δE m j :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hwI m k]
    rw [hs1, hs2, hs3, ppzfClosedFormRfEnergy_def']
    have hρ0 : ρd ≠ 0 := hρd.ne'
    field_simp [hρ0]
  rw [← hmean, euExpectedRfEnergy_def']
  exact integral_normalizedHarvestedEnergy_ge_of_ae_le hφ hξ hE_meas.aemeasurable hE_int hae_le

/-- **Proposition 2 Complementary Upper Bound (`Theorem:RF:PPZF`)**: in the super-threshold
concavity regime `\chi \le E_j` almost surely (`\phi \ge 0`, `\xi \ge 0`),
`\mathbb{E}[\Phi_j(E_j)] \le \Phi_j(Q_j^{\mathrm{PZF}})`. -/
theorem ppzf_averageHarvestedEnergy_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M K J L : ℕ} (hL : 1 < L) (hKL : K < L)
    (τ τc σnSq φ ξ χ : ℝ) (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ)
    (a : Fin M → ℝ) {ρd : ℝ} (hρd : 0 < ρd)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    {γI : Fin M → Fin K → ℝ} (hγI_pos : ∀ m k, 0 < γI m k)
    {δE γE : Fin M → Fin J → ℝ} (hδE : ∀ m j, 0 ≤ δE m j) (hγE_pos : ∀ m j, 0 < γE m j)
    (gE : Ω → Fin M → Fin J → Fin L → ℂ)
    (ghatI : Ω → Fin M → Fin K → Fin L → ℂ) (ghatE : Ω → Fin M → Fin J → Fin L → ℂ)
    (hgE_meas : ∀ m j l, Measurable fun ω ↦ gE ω m j l)
    (hghatI_meas : ∀ m, Measurable fun ω ↦ iuEstMatrix (ghatI ω m))
    (hghatE_meas : ∀ m j, Measurable fun ω ↦ ghatE ω m j)
    (hgE_law : ∀ m j, HasLaw (fun ω ↦ gE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((δE m j : ℂ) • 1)) μ)
    (hghatI_law : ∀ m, HasLaw (fun ω ↦ iuEstMatrix (ghatI ω m))
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))) μ)
    (hghatE_law : ∀ m j, HasLaw (fun ω ↦ ghatE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)) μ)
    (hindep_estIE : ∀ m j, IndepFun (fun ω ↦ iuEstMatrix (ghatI ω m))
      (fun ω ↦ ghatE ω m j) μ)
    (hindep_gE_wE : ∀ m j j', j' ≠ j → IndepFun (fun ω ↦ gE ω m j)
      (fun ω ↦ (iuEstMatrix (ghatI ω m), ghatE ω m j')) μ)
    (hindep_gE_wI : ∀ m j, IndepFun (fun ω ↦ gE ω m j)
      (fun ω ↦ iuEstMatrix (ghatI ω m)) μ) (j : Fin J)
    (hae_ge : ∀ᵐ ω ∂μ, χ ≤ euReceivedRfEnergy τ τc σnSq a ρd ηI ηE ghatE gE
      (fun ω' m k ↦ pzfPrecoder L K (γI m k) (iuEstMatrix (ghatI ω' m)) k)
      (fun ω' m j' ↦ pmrtPrecoder L K (γE m j') (iuEstMatrix (ghatI ω' m)) (ghatE ω' m j'))
      j ω) :
    let wI : Ω → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k ↦ pzfPrecoder L K (γI m k) (iuEstMatrix (ghatI ω m)) k
    let wE : Ω → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j' ↦ pmrtPrecoder L K (γE m j') (iuEstMatrix (ghatI ω m)) (ghatE ω m j')
    ∫ ω, normalizedHarvestedEnergy φ ξ χ
        (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE ghatE gE wI wE j ω) ∂μ ≤
      normalizedHarvestedEnergy φ ξ χ
        (ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE j) := by
  intro wI wE
  obtain ⟨hE_meas, hE_int⟩ := measurable_and_integrable_euReceivedRfEnergy hL hKL τ τc σnSq a ρd
    ηI ηE hγI_pos hδE hγE_pos gE ghatI ghatE hgE_meas hghatI_meas hghatE_meas hgE_law
    hghatI_law hghatE_law hindep_estIE hindep_gE_wE hindep_gE_wI j
  have hmean := ppzf_expectedRfEnergy_eq hL hKL τ τc σnSq a hρd ηI ηE hγI_pos hδE hγE_pos
    gE ghatI ghatE hgE_meas hghatI_meas hghatE_meas hgE_law hghatI_law hghatE_law
    hindep_estIE hindep_gE_wE hindep_gE_wI j
  change ∫ ω, normalizedHarvestedEnergy φ ξ χ
      (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE ghatE gE wI wE j ω) ∂μ ≤
    normalizedHarvestedEnergy φ ξ χ (ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE j)
  rw [← hmean, euExpectedRfEnergy_def']
  exact integral_normalizedHarvestedEnergy_le_of_ae_ge hφ hξ hE_meas.aemeasurable hE_int hae_ge

/-! ### 4. Non-Vacuity Witnesses for Proposition 2 -/

/-- Unconditional non-degenerate joint-hypothesis witness for the sub-threshold Proposition 2
lower bound `ppzf_averageHarvestedEnergy_ge` on `M = 2, K = 2, J = 2, L = 4` with the Section IV
circuit parameters (`\phi = 0.024`, `\xi = 150`, `\chi = 0.014`) and non-constant bounded fading
on a two-point probability space. -/
theorem exists_ppzf_averageHarvestedEnergy_ge_witness :
    let M := 2; let K := 2; let J := 2; let L := 4
    let τ : ℝ := 2; let τc : ℝ := 10; let σnSq : ℝ := 1 / 10000
    let φ : ℝ := 0.024; let ξ : ℝ := 150; let χ : ℝ := 0.014
    let a : Fin M → ℝ := ![1, 0]; let ρd : ℝ := 1
    let ηI : Fin M → Fin K → ℝ := fun _ _ ↦ 1 / 2; let ηE : Fin M → Fin J → ℝ := fun _ _ ↦ 1 / 2
    let δE : Fin M → Fin J → ℝ := fun _ _ ↦ 1; let γE : Fin M → Fin J → ℝ := fun _ _ ↦ 1 / 2
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let wI : Bool → Fin M → Fin K → Fin L → ℂ := fun _ _ _ ↦ Pi.single 0 1
    let wE : Bool → Fin M → Fin J → Fin L → ℂ := fun _ _ _ ↦ Pi.single 0 1
    let gE_sig : Bool → Fin M → Fin J → Fin L → ℂ :=
      fun ω _ _ ↦ ((if ω then (1 : ℝ) else Real.sqrt 2 : ℝ) : ℂ) • (Pi.single 0 1 : Fin L → ℂ)
    let gE : Bool → Fin M → Fin J → Fin L → ℂ :=
      fun ω _ _ ↦ ((if ω then (1 / 2 : ℝ) else Real.sqrt (7 / 4) : ℝ) : ℂ) •
        (Pi.single 0 1 : Fin L → ℂ)
    IsProbabilityMeasure μ ∧
      (∀ m, apAvgPowerConstraint a ηI ηE m) ∧
      (∀ ω, euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 ω ≤ χ) ∧
      euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 false ≠
        euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 true ∧
      0 < ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 ∧
      normalizedHarvestedEnergy φ ξ χ
          (ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0) ≤
        ∫ ω, normalizedHarvestedEnergy φ ξ χ
          (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 ω) ∂μ := by
  intro M K J L τ τc σnSq φ ξ χ a ρd ηI ηE δE γE μ wI wE gE_sig gE
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let _ : IsProbabilityMeasure μ := hprob
  have hint_bool : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
    intro f
    have hf_f : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hf_t : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    simp only [μ]
    rw [integral_add_measure hf_f hf_t, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [smul_eq_mul]
  have hdot_single : ∀ (r : ℝ), 0 ≤ r →
      ‖star (((r : ℝ) : ℂ) • (Pi.single 0 1 : Fin L → ℂ)) ⬝ᵥ (Pi.single 0 1 : Fin L → ℂ)‖ ^ 2 =
        r ^ 2 := by
    intro r hr
    rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have h1 : star (Pi.single 0 1 : Fin L → ℂ) ⬝ᵥ (Pi.single 0 1 : Fin L → ℂ) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [h1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  have hsig_val : ∀ (ω : Bool) (m : Fin M),
      ‖star (gE_sig ω m 0) ⬝ᵥ wE ω m 0‖ ^ 2 = if ω then 1 else 2 := by
    intro ω m
    cases ω
    · simp only [gE_sig, wE, Bool.false_eq_true, ↓reduceIte]
      rw [hdot_single (Real.sqrt 2) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
    · simp only [gE_sig, wE, ↓reduceIte]
      rw [hdot_single 1 (by norm_num)]; norm_num
  have hgE_wE_val : ∀ (ω : Bool) (m : Fin M) (j' : Fin J),
      ‖star (gE ω m 0) ⬝ᵥ wE ω m j'‖ ^ 2 = if ω then 1 / 4 else 7 / 4 := by
    intro ω m j'
    cases ω
    · simp only [gE, wE, Bool.false_eq_true, ↓reduceIte]
      rw [hdot_single (Real.sqrt (7 / 4)) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    · simp only [gE, wE, ↓reduceIte]
      rw [hdot_single (1 / 2) (by norm_num)]; norm_num
  have hgE_wI_val : ∀ (ω : Bool) (m : Fin M) (k : Fin K),
      ‖star (gE ω m 0) ⬝ᵥ wI ω m k‖ ^ 2 = if ω then 1 / 4 else 7 / 4 := by
    intro ω m k
    cases ω
    · simp only [gE, wI, Bool.false_eq_true, ↓reduceIte]
      rw [hdot_single (Real.sqrt (7 / 4)) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    · simp only [gE, wI, ↓reduceIte]
      rw [hdot_single (1 / 2) (by norm_num)]; norm_num
  have hE_true : euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 true = 3 / 2000 := by
    rw [euReceivedRfEnergy_def']
    have herase : Finset.univ.erase (0 : Fin J) = {1} := by decide
    rw [herase]
    simp only [hsig_val, hgE_wE_val, hgE_wI_val, ↓reduceIte, Finset.sum_singleton]
    dsimp only [M, K, J]
    norm_num [τ, τc, σnSq, a, ρd, ηI, ηE, Fin.sum_univ_two]
  have hE_false : euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 false = 37 / 10000 := by
    rw [euReceivedRfEnergy_def']
    have herase : Finset.univ.erase (0 : Fin J) = {1} := by decide
    rw [herase]
    simp only [hsig_val, hgE_wE_val, hgE_wI_val, Bool.false_eq_true, ↓reduceIte,
      Finset.sum_singleton]
    dsimp only [M, K, J]
    norm_num [τ, τc, σnSq, a, ρd, ηI, ηE, Fin.sum_univ_two]
  have hle : ∀ ω : Bool, euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 ω ≤ χ := by
    intro ω; cases ω
    · rw [hE_false]; norm_num [χ]
    · rw [hE_true]; norm_num [χ]
  have hne : euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 false ≠
      euReceivedRfEnergy τ τc σnSq a ρd ηI ηE gE_sig gE wI wE 0 true := by
    rw [hE_false, hE_true]; norm_num
  have hQ_pos : 0 < ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 := by
    dsimp only [M, K, J, L]
    norm_num [ppzfClosedFormRfEnergy_def', τ, τc, σnSq, a, ρd, ηI, ηE, δE, γE, Fin.sum_univ_two]
  have hge := ppzf_averageHarvestedEnergy_ge (μ := μ) (L := L) τ τc σnSq φ ξ χ
    (by norm_num [φ]) (by norm_num [ξ]) a (by norm_num [ρd]) ηI ηE δE γE gE_sig gE wI wE 0
    (measurable_of_countable _)
    (fun _ ↦ Integrable.of_finite)
    (fun _ _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun m ↦ by rw [hint_bool]; simp only [hsig_val]; dsimp only [L, K]; norm_num [γE])
    (fun m j' _ ↦ by rw [hint_bool]; simp only [hgE_wE_val]; norm_num [δE])
    (fun m k ↦ by rw [hint_bool]; simp only [hgE_wI_val]; norm_num [δE])
    (Filter.Eventually.of_forall hle)
  refine ⟨hprob, fun m ↦ ?_, hle, hne, hQ_pos, hge⟩
  fin_cases m <;> norm_num [apAvgPowerConstraint_def', a, ηI, ηE, Fin.sum_univ_two]

/-- Concrete product probability space witness (`M = 2, K = 2, J = 2, L = 4`) on the Section IV
circuit parameters (`\phi = 0.024`, `\xi = 150`, `\chi = 0.014`) verifying that all Gaussian
marginal, independence, and super-threshold hypotheses of Proposition 2 (`ppzf_expectedRfEnergy_eq`
and `ppzf_averageHarvestedEnergy_le`) hold jointly alongside the per-AP power constraint and yield
strictly positive closed-form RF energy and harvested energy. -/
theorem exists_ppzf_harvestedEnergy_witness :
    let M := 2; let K := 2; let J := 2; let L := 4
    let τ : ℝ := 2; let τc : ℝ := 10; let σnSq : ℝ := 1
    let φ : ℝ := 0.024; let ξ : ℝ := 150; let χ : ℝ := 0.014
    let a : Fin M → ℝ := ![1, 0]; let ρd : ℝ := 1
    let ηI : Fin M → Fin K → ℝ := fun _ _ ↦ 1 / 2; let ηE : Fin M → Fin J → ℝ := fun _ _ ↦ 1 / 2
    let δE : Fin M → Fin J → ℝ := fun _ _ ↦ 1
    let γI : Fin M → Fin K → ℝ := fun _ _ ↦ 1 / 2; let γE : Fin M → Fin J → ℝ := fun _ _ ↦ 1 / 2
    let ApSpace := (Fin J → Fin L → ℂ) × Matrix (Fin L) (Fin K) ℂ × (Fin J → Fin L → ℂ)
    let μAp : Fin M → Measure ApSpace := fun m ↦
      (Measure.pi fun j : Fin J ↦
          properComplexGaussianMeasure (0 : Fin L → ℂ) ((δE m j : ℂ) • 1)).prod
        ((complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))).prod
          (Measure.pi fun j : Fin J ↦
            properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)))
    let μ : Measure (Fin M → ApSpace) := Measure.pi μAp
    let gE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ := fun ω m j ↦ (ω m).1 j
    let ghatI : (Fin M → ApSpace) → Fin M → Fin K → Fin L → ℂ := fun ω m k l ↦ (ω m).2.1 l k
    let ghatE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ := fun ω m j ↦ (ω m).2.2 j
    let wI : (Fin M → ApSpace) → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k ↦ pzfPrecoder L K (γI m k) (iuEstMatrix (ghatI ω m)) k
    let wE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j' ↦ pmrtPrecoder L K (γE m j') (iuEstMatrix (ghatI ω m)) (ghatE ω m j')
    (∀ m, apAvgPowerConstraint a ηI ηE m) ∧
      euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE ghatE gE wI wE 0 =
        ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 ∧
      0 < ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 ∧
      0 < normalizedHarvestedEnergy φ ξ χ
        (ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0) ∧
      (∀ ω, χ ≤ euReceivedRfEnergy τ τc σnSq a ρd ηI ηE ghatE gE wI wE 0 ω) ∧
      ∫ ω, normalizedHarvestedEnergy φ ξ χ
          (euReceivedRfEnergy τ τc σnSq a ρd ηI ηE ghatE gE wI wE 0 ω) ∂μ ≤
        normalizedHarvestedEnergy φ ξ χ
          (ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0) := by
  intro M K J L τ τc σnSq φ ξ χ a ρd ηI ηE δE γI γE ApSpace μAp μ gE ghatI ghatE wI wE
  have hprob_ap : ∀ m : Fin M, IsProbabilityMeasure (μAp m) :=
    fun m ↦ by dsimp [μAp]; infer_instance
  let _ : ∀ m : Fin M, IsProbabilityMeasure (μAp m) := hprob_ap
  have hiu_eq : ∀ ω m, iuEstMatrix (ghatI ω m) = (ω m).2.1 := fun _ _ ↦ by ext _ _; rfl
  have hmeas_eval : ∀ m : Fin M, Measurable (fun ω : Fin M → ApSpace ↦ ω m) := measurable_pi_apply
  have hmp_m : ∀ m : Fin M, MeasurePreserving (fun ω : Fin M → ApSpace ↦ ω m) μ (μAp m) :=
    measurePreserving_eval μAp
  have hgE_meas : ∀ m j l, Measurable fun ω ↦ gE ω m j l := fun m j l ↦
    (measurable_pi_apply l).comp ((measurable_pi_apply j).comp
      (measurable_fst.comp (hmeas_eval m)))
  have hghatI_meas : ∀ m, Measurable fun ω ↦ iuEstMatrix (ghatI ω m) := by
    intro m; simp_rw [hiu_eq]; exact measurable_fst.comp (measurable_snd.comp (hmeas_eval m))
  have hghatE_meas : ∀ m j, Measurable fun ω ↦ ghatE ω m j := fun m j ↦
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp (hmeas_eval m)))
  have hgE_law : ∀ m j, HasLaw (fun ω ↦ gE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((δE m j : ℂ) • 1)) μ :=
    fun m j ↦ ⟨((measurable_pi_apply j).comp (measurable_fst.comp (hmeas_eval m))).aemeasurable,
      ((measurePreserving_eval _ j).comp (measurePreserving_fst.comp (hmp_m m))).map_eq⟩
  have hghatI_law : ∀ m, HasLaw (fun ω ↦ iuEstMatrix (ghatI ω m))
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))) μ := by
    intro m; simp_rw [hiu_eq]
    exact ⟨(measurable_fst.comp (measurable_snd.comp (hmeas_eval m))).aemeasurable,
      ((measurePreserving_fst.comp measurePreserving_snd).comp (hmp_m m)).map_eq⟩
  have hghatE_law : ∀ m j, HasLaw (fun ω ↦ ghatE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)) μ :=
    fun m j ↦ ⟨(hghatE_meas m j).aemeasurable,
      ((measurePreserving_eval _ j).comp
        ((measurePreserving_snd.comp measurePreserving_snd).comp (hmp_m m))).map_eq⟩
  have hindep_estIE : ∀ m j, IndepFun (fun ω ↦ iuEstMatrix (ghatI ω m))
      (fun ω ↦ ghatE ω m j) μ := by
    intro m j; simp_rw [hiu_eq]
    exact indepFun_precomp_mp' (measurePreserving_snd.comp (hmp_m m)) measurable_fst
      ((measurable_pi_apply j).comp measurable_snd)
      ((indepFun_prod_fst_snd' _ _).comp measurable_id (measurable_pi_apply j))
  have hindep_gE_wE : ∀ m j j', j' ≠ j → IndepFun (fun ω ↦ gE ω m j)
      (fun ω ↦ (iuEstMatrix (ghatI ω m), ghatE ω m j')) μ := by
    intro m j j' _; simp_rw [hiu_eq]
    exact indepFun_precomp_mp' (hmp_m m) ((measurable_pi_apply j).comp measurable_fst)
      (measurable_fst.prodMk ((measurable_pi_apply j').comp measurable_snd) |>.comp measurable_snd)
      ((indepFun_prod_fst_snd' _ _).comp (measurable_pi_apply j)
        (measurable_fst.prodMk ((measurable_pi_apply j').comp measurable_snd)))
  have hindep_gE_wI : ∀ m j, IndepFun (fun ω ↦ gE ω m j)
      (fun ω ↦ iuEstMatrix (ghatI ω m)) μ := by
    intro m j; simp_rw [hiu_eq]
    exact indepFun_precomp_mp' (hmp_m m) ((measurable_pi_apply j).comp measurable_fst)
      (measurable_fst.comp measurable_snd)
      ((indepFun_prod_fst_snd' _ _).comp (measurable_pi_apply j) measurable_fst)
  have hQ_eq : euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE ghatE gE wI wE 0 =
      ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 :=
    ppzf_expectedRfEnergy_eq (by norm_num : 1 < L) (by norm_num : K < L)
      τ τc σnSq a (by norm_num : (0 : ℝ) < ρd) ηI ηE
      (fun _ _ ↦ by norm_num [γI]) (fun _ _ ↦ by norm_num [δE]) (fun _ _ ↦ by norm_num [γE])
      gE ghatI ghatE hgE_meas hghatI_meas hghatE_meas hgE_law hghatI_law hghatE_law
      hindep_estIE hindep_gE_wE hindep_gE_wI 0
  have hQ_pos : 0 < ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 := by
    dsimp only [M, K, J, L]
    norm_num [ppzfClosedFormRfEnergy_def', τ, τc, σnSq, a, ρd, ηI, ηE, δE, γE, Fin.sum_univ_two]
  have hge : ∀ ω, χ ≤ euReceivedRfEnergy τ τc σnSq a ρd ηI ηE ghatE gE wI wE 0 ω := by
    intro ω
    rw [euReceivedRfEnergy_def']
    have ha0 : ∀ m : Fin M, 0 ≤ a m := fun m ↦ by fin_cases m <;> norm_num [a]
    have h1a : ∀ m : Fin M, 0 ≤ 1 - a m := fun m ↦ by fin_cases m <;> norm_num [a]
    have hS1 : 0 ≤ ∑ m : Fin M, (1 - a m) * ηE m 0 *
        ‖star (ghatE ω m 0) ⬝ᵥ wE ω m 0‖ ^ 2 :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (h1a m) (by norm_num [ηE])) (sq_nonneg _)
    have hS2 : 0 ≤ ∑ j' ∈ Finset.univ.erase (0 : Fin J), ∑ m : Fin M, (1 - a m) * ηE m j' *
        ‖star (gE ω m 0) ⬝ᵥ wE ω m j'‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (h1a m) (by norm_num [ηE])) (sq_nonneg _)
    have hS3 : 0 ≤ ∑ k : Fin K, ∑ m : Fin M, a m * ηI m k *
        ‖star (gE ω m 0) ⬝ᵥ wI ω m k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (ha0 m) (by norm_num [ηI])) (sq_nonneg _)
    have hcoeff : (τc - τ) * σnSq = 8 := by norm_num [τc, τ, σnSq]
    have hρ1 : ρd = 1 := rfl
    have hχ : χ ≤ 8 := by norm_num [χ]
    rw [hcoeff, hρ1]
    linarith
  have hle_jensen := ppzf_averageHarvestedEnergy_le (by norm_num : 1 < L) (by norm_num : K < L)
    τ τc σnSq φ ξ χ (by norm_num [φ]) (by norm_num [ξ]) a (by norm_num [ρd]) ηI ηE
    (fun _ _ ↦ by norm_num [γI]) (fun _ _ ↦ by norm_num [δE]) (fun _ _ ↦ by norm_num [γE])
    gE ghatI ghatE hgE_meas hghatI_meas hghatE_meas hgE_law hghatI_law hghatE_law
    hindep_estIE hindep_gE_wE hindep_gE_wI 0 (Filter.Eventually.of_forall hge)
  refine ⟨fun m ↦ ?_, hQ_eq, hQ_pos, ?_, hge, hle_jensen⟩
  · fin_cases m <;> norm_num [apAvgPowerConstraint_def', a, ηI, ηE, Fin.sum_univ_two]
  · rw [← normalizedHarvestedEnergy_zero φ ξ χ]
    simp only [normalizedHarvestedEnergy_def]
    refine div_lt_div_of_pos_right (sub_lt_sub_right ?_ _)
      (sub_pos.mpr (logisticZeroInputOffset_lt_one ξ χ))
    simp only [logisticHarvestedPower_def]
    refine div_lt_div_of_pos_left (by norm_num [φ]) (by positivity)
      (add_lt_add_right (Real.exp_lt_exp.mpr ?_) 1)
    nlinarith [show (0 : ℝ) < ξ by norm_num [ξ]]

/-! ### 5. Disproof of the Omitted Appendix B Terms on the True Cascaded BD-RIS Channel -/

/-- Concrete standard-Lean-axioms disproof of the Appendix B high-SNR Gaussian-estimate
approximation (`eq:El_average:PPZF`, `main.tex:768`, and Appendix B, `main.tex:1082-1086`) on
non-degenerate BD-RIS parameters (`M = 2, K = 2, J = 2, L = 4, N = 2`, `\Theta = \Omega_m = \Psi_j
= I_2`, `\tau = 8`, `\tau_c = 10`, `\rho_u = \rho_d = \sigma_n^2 = \beta_{mj}^E = 1`): both the
single-AP PMRT moment (`267/25 > 216/25`, with omitted estimation-error variance `3/25` and
non-Gaussian fourth-order trace term `48/25`) and the full-network expected RF energy
(`542/25 > 491/25`) are strictly larger than the printed closed-form expressions. -/
theorem counterexample_appendixB_error_and_nongaussian_terms :
    let M := 2; let K := 2; let J := 2; let L := 4; let N := 2
    let τ : ℝ := 8; let τc : ℝ := 10; let σnSq : ℝ := 1; let ρu : ℝ := 1; let ρd : ℝ := 1
    let βmjE : ℝ := 1
    let Ωm : Matrix (Fin N) (Fin N) ℂ := 1
    let Ψj : Matrix (Fin N) (Fin N) ℂ := 1
    let Θ : Matrix (Fin N) (Fin N) ℂ := 1
    let γI_ap : Fin K → ℝ := fun _ ↦ 1 / 2
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let γmjE := estVariance τ ρu δmj
    let μ_ap := ((euChannelProductLaw L N βmjE Ωm Ψj).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)).prod
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI_ap k : ℂ)))
    let a : Fin M → ℝ := ![1, 0]
    let ηI : Fin M → Fin K → ℝ := fun _ _ ↦ 1 / 2
    let ηE : Fin M → Fin J → ℝ := fun _ _ ↦ 1 / 2
    let βE : Fin M → Fin J → ℝ := fun _ _ ↦ 1
    let Ω : Fin M → Matrix (Fin N) (Fin N) ℂ := fun _ ↦ 1
    let Ψ : Fin J → Matrix (Fin N) (Fin N) ℂ := fun _ ↦ 1
    let γI : Fin M → Fin K → ℝ := fun _ _ ↦ 1 / 2
    let δE : Fin M → Fin J → ℝ := fun m j' ↦ effectiveEuGain (βE m j') Θ (Ω m) (Ψ j')
    let γE : Fin M → Fin J → ℝ := fun m j' ↦ estVariance τ ρu (δE m j')
    let ApSpace := (Fin K → Fin L → ℂ) × Matrix (Fin L) (Fin K) ℂ ×
      (Fin J → ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ))
    let μAp : Fin M → Measure ApSpace := fun m ↦
      (Measure.pi fun _k : Fin K ↦
          properComplexGaussianMeasure (0 : Fin L → ℂ)
            (((βE m 0 - γE m 0) : ℂ) • 1)).prod
        ((complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))).prod
          (Measure.pi fun j' : Fin J ↦
            (euChannelProductLaw L N (βE m j') (Ω m) (Ψ j')).prod
              (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)))
    let μ : Measure (Fin M → ApSpace) := Measure.pi μAp
    let gE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ := fun ω m j' ↦
      euAggregatedChannel Θ ((ω m).2.2 j').1.1 ((ω m).2.2 j').1.2.1 ((ω m).2.2 j').1.2.2
    let ghatE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ := fun ω m j' ↦
      channelEstimate τ ρu (δE m j') (gE ω m j') ((ω m).2.2 j').2
    let wI : (Fin M → ApSpace) → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k ↦ pzfPrecoder L K (γI m k) (ω m).2.1 k
    let wE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j' ↦ pmrtPrecoder L K (γE m j') (ω m).2.1 (ghatE ω m j')
    (isBdRisScatteringMatrix Θ ∧ Ωm.PosSemidef ∧ Ψj.PosSemidef ∧ 0 < βmjE) ∧
      (∫ ω, ‖star (euAggregatedChannel Θ ω.1.1.1 ω.1.1.2.1 ω.1.1.2.2) ⬝ᵥ
            pmrtPrecoder L K γmjE ω.2
              (channelEstimate τ ρu δmj
                (euAggregatedChannel Θ ω.1.1.1 ω.1.1.2.1 ω.1.1.2.2) ω.1.2)‖ ^ 2 ∂μ_ap =
          267 / 25 ∧
        ((L : ℝ) - (K : ℝ) + 1) * γmjE = 216 / 25 ∧
        δmj - γmjE = 3 / 25 ∧
        (((L : ℝ) - (K : ℝ) + 1) / γmjE) * (lmmseScale τ ρu δmj * Real.sqrt (τ * ρu)) ^ 2 *
            (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re = 48 / 25 ∧
        ((L : ℝ) - (K : ℝ) + 1) * γmjE <
          ∫ ω, ‖star (euAggregatedChannel Θ ω.1.1.1 ω.1.1.2.1 ω.1.1.2.2) ⬝ᵥ
            pmrtPrecoder L K γmjE ω.2
              (channelEstimate τ ρu δmj
                (euAggregatedChannel Θ ω.1.1.1 ω.1.1.2.1 ω.1.1.2.2) ω.1.2)‖ ^ 2 ∂μ_ap) ∧
      (ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 = 491 / 25 ∧
        euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE gE gE wI wE 0 = 542 / 25 ∧
        ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 <
          euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE gE gE wI wE 0) := by
  intro M K J L N τ τc σnSq ρu ρd βmjE Ωm Ψj Θ γI_ap δmj γmjE μ_ap
    a ηI ηE βE Ω Ψ γI δE γE ApSpace μAp μ gE ghatE wI wE
  have hcov : effectiveCascadedCov Θ Ωm Ψj = 1 := by
    ext i j; simp [Θ, Ωm, Ψj]
  have htr1 : (effectiveCascadedCov Θ Ωm Ψj).trace.re = 2 := by
    rw [hcov]; dsimp only [N]; simp [Matrix.trace]
  have htr2 : (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re = 2 := by
    rw [hcov, Matrix.one_mul]; dsimp only [N]; simp [Matrix.trace]
  have hδmj : δmj = 3 := by
    dsimp only [δmj]; rw [effectiveEuGain_def, htr1]; norm_num [βmjE]
  have hγmjE : γmjE = 72 / 25 := by
    dsimp only [γmjE]; rw [estVariance_def, hδmj]; norm_num [τ, ρu]
  have hcs_sq : (lmmseScale τ ρu δmj * Real.sqrt (τ * ρu)) ^ 2 = 576 / 625 := by
    have hlmmse : lmmseScale τ ρu δmj = Real.sqrt (τ * ρu) * δmj / (τ * ρu * δmj + 1) := rfl
    rw [hlmmse, hδmj]
    have hmul : Real.sqrt (τ * ρu) * 3 / (τ * ρu * 3 + 1) * Real.sqrt (τ * ρu) =
        (Real.sqrt (τ * ρu)) ^ 2 * 3 / (τ * ρu * 3 + 1) := by ring
    rw [hmul, Real.sq_sqrt (by norm_num [τ, ρu])]
    norm_num [τ, ρu]
  have hprinted : ((L : ℝ) - (K : ℝ) + 1) * γmjE = 216 / 25 := by
    rw [hγmjE]; dsimp only [L, K]; norm_num
  have herr : δmj - γmjE = 3 / 25 := by rw [hδmj, hγmjE]; norm_num
  have hng : (((L : ℝ) - (K : ℝ) + 1) / γmjE) *
      (lmmseScale τ ρu δmj * Real.sqrt (τ * ρu)) ^ 2 *
      (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re = 48 / 25 := by
    rw [hγmjE, hcs_sq, htr2]; dsimp only [L, K]; norm_num
  have hpmrt_eq := integral_normSq_dotProduct_trueEuChannel_pmrtPrecoder
    (by norm_num : 1 < L) (by norm_num : K < L)
    (by norm_num : (0 : ℝ) < τ) (by norm_num : (0 : ℝ) < ρu) (by norm_num : (0 : ℝ) < βmjE)
    (Matrix.PosSemidef.one : Ωm.PosSemidef) (Matrix.PosSemidef.one : Ψj.PosSemidef)
    Θ (γI := γI_ap) (fun _ ↦ by norm_num [γI_ap])
  have hpmrt_val :
      ∫ ω, ‖star (euAggregatedChannel Θ ω.1.1.1 ω.1.1.2.1 ω.1.1.2.2) ⬝ᵥ
          pmrtPrecoder L K γmjE ω.2
            (channelEstimate τ ρu δmj
              (euAggregatedChannel Θ ω.1.1.1 ω.1.1.2.1 ω.1.1.2.2) ω.1.2)‖ ^ 2 ∂μ_ap =
        267 / 25 := by
    rw [hpmrt_eq, hprinted, herr, hng]; norm_num
  have hδE_val : ∀ m j', δE m j' = 3 := fun m j' ↦ hδmj
  have hγE_val : ∀ m j', γE m j' = 72 / 25 := fun m j' ↦ by
    dsimp only [γE]; rw [estVariance_def, hδE_val m j']; norm_num [τ, ρu]
  have hQ_closed : ppzfClosedFormRfEnergy L τ τc σnSq a ρd ηI ηE δE γE 0 = 491 / 25 := by
    rw [ppzfClosedFormRfEnergy_def']
    have herase : Finset.univ.erase (0 : Fin J) = {1} := by decide
    rw [herase]
    simp only [Finset.sum_singleton, hδE_val, hγE_val]
    dsimp only [M, K, J, L]
    norm_num [τ, τc, σnSq, a, ρd, ηI, ηE, Fin.sum_univ_two]
  have hQ_exact := ppzf_expectedRfEnergy_exact_eq (by norm_num : 1 < L) (by norm_num : K < L)
    τ τc σnSq ρu (by norm_num : (0 : ℝ) < τ) (by norm_num : (0 : ℝ) < ρu)
    a (by norm_num : (0 : ℝ) < ρd) ηI ηE
    (βE := βE) (fun _ _ ↦ by norm_num [βE]) (γI := γI) (fun _ _ ↦ by norm_num [γI])
    Ω Ψ (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.PosSemidef.one) Θ (0 : Fin J)
  have hQ_exact_val : euExpectedRfEnergy μ τ τc σnSq a ρd ηI ηE gE gE wI wE 0 = 542 / 25 := by
    rw [hQ_exact, hQ_closed]
    have hsum : (∑ m : Fin M, (1 - a m) * ηE m 0 *
        ((δE m 0 - γE m 0) +
          ((L : ℝ) - (K : ℝ) + 1) / γE m 0 *
            (lmmseScale τ ρu (δE m 0) * Real.sqrt (τ * ρu)) ^ 2 *
            (effectiveCascadedCov Θ (Ω m) (Ψ 0) *
              effectiveCascadedCov Θ (Ω m) (Ψ 0)).trace.re)) = 51 / 50 := by
      have hterm : ∀ m : Fin M,
          (δE m 0 - γE m 0) +
            ((L : ℝ) - (K : ℝ) + 1) / γE m 0 *
              (lmmseScale τ ρu (δE m 0) * Real.sqrt (τ * ρu)) ^ 2 *
              (effectiveCascadedCov Θ (Ω m) (Ψ 0) *
                effectiveCascadedCov Θ (Ω m) (Ψ 0)).trace.re = 51 / 25 := fun m ↦ by
        have h1 : δE m 0 - γE m 0 = 3 / 25 := herr
        have h2 : ((L : ℝ) - (K : ℝ) + 1) / γE m 0 *
            (lmmseScale τ ρu (δE m 0) * Real.sqrt (τ * ρu)) ^ 2 *
            (effectiveCascadedCov Θ (Ω m) (Ψ 0) *
              effectiveCascadedCov Θ (Ω m) (Ψ 0)).trace.re = 48 / 25 := hng
        rw [h1, h2]; norm_num
      simp only [hterm]
      dsimp only [M]
      norm_num [a, ηE, Fin.sum_univ_two]
    rw [hsum]
    norm_num [τc, τ, σnSq, ρd]
  refine ⟨⟨isBdRisScatteringMatrix_one N, Matrix.PosSemidef.one, Matrix.PosSemidef.one,
      by norm_num [βmjE]⟩,
    ⟨hpmrt_val, hprinted, herr, hng, by rw [hprinted, hpmrt_val]; norm_num⟩,
    ⟨hQ_closed, hQ_exact_val, by rw [hQ_closed, hQ_exact_val]; norm_num⟩⟩

end Papers.arxiv_2402_00646
