module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.FreeEnergy

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Planted/Null Radon–Nikodym Identity, Exponential Contiguity, and Typical Energy Concentration

Formalization (under standard Lean axioms) of Section 2 (`sec:prelim`) of Ahmed El Alaoui,
*Near-optimal shattering in the Ising pure $p$-spin and rarity of solutions returned by stable
algorithms* (`arXiv:2412.03511`):
- the planted/null likelihood ratio identity (Eq. (2.3)),
- exponential concentration of $\frac{1}{N} \log L_N$ around $0$ for $\beta < \beta_c$
  (Eq. (2.4)),
- Lemma 2.1 (`lem:contig0`): contiguity at the exponential scale between $\nu_{\mathrm{pl}}$ and
  $\nu_{\mathrm{rd}}$ (including both general finite-rate exponential sequences and explicit
  per-rate constants), and
- Lemma 2.2 (`lem:typical`) & Eq. (1.5): exponential concentration of $\mu_{\beta, \mathbf{G}}$ on
  $S_{\beta, \varepsilon}(\mathbf{G})$ and $S_{(1-\varepsilon)\beta}(\mathbf{G})$ for
  $\beta < \beta_c$.

## Main declarations

- `Papers.arxiv_2412_03511.plantedLikelihoodRatio`:
  exact Radon–Nikodym likelihood ratio
  $L_N(\mathbf{G}) = 2^{-N} \sum_{\sigma'} \exp(\beta H_N(\sigma'; \mathbf{G}) -
  \beta^2 N \xi(1) / 2)$.
- `Papers.arxiv_2412_03511.plantedMeasure_eq_withDensity_nullMeasure`:
  measure-theoretic identity $\nu_{\mathrm{pl}} = \nu_{\mathrm{rd}}.\mathrm{withDensity}(L_N)$
  (Eq. (2.3)).
- `Papers.arxiv_2412_03511.nullMeasure_real_abs_log_likelihoodRatio_ge_le`:
  Gaussian concentration bound for $\frac{1}{N}|\log L_N|$ around $0$ for $\beta < \beta_c$
  (Eq. (2.4)).
- `Papers.arxiv_2412_03511.exponential_contiguity_of_plantedMeasure_le`,
  `Papers.arxiv_2412_03511.planted_to_null_exponential_bound`:
  Lemma 2.1 (`lem:contig0`), exponential contiguity transferring $\nu_{\mathrm{pl}}(E_N) \le
  e^{-cN}$ to $\nu_{\mathrm{rd}}(E_N) \le e^{-c'N}$ for $\beta < \beta_c$, and explicit
  $N$-wise bound.
- `Papers.arxiv_2412_03511.expected_gibbsMeasure_energyNearLevelSet_ge`,
  `Papers.arxiv_2412_03511.expected_gibbsMeasure_energySuperLevelSet_ge`:
  Lemma 2.2 (`lem:typical`) and Eq. (1.5).

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 2, Equation (2.3), lines 272–275: `plantedLikelihoodRatio`,
    `plantedMeasure_eq_withDensity_nullMeasure`.
  - Section 2, Equation (2.4), lines 278–281: `nullMeasure_real_abs_log_likelihoodRatio_ge_le`.
  - Section 2, Lemma 2.1 (`lem:contig0`), lines 268–286:
    `exponential_contiguity_of_plantedMeasure_le`, `planted_to_null_exponential_bound`.
  - Section 2, Lemma 2.2 (`lem:typical`) & Section 1, Equation (1.5), lines 191–194, 291–303:
    `expected_gibbsMeasure_energyNearLevelSet_ge`, `expected_gibbsMeasure_energySuperLevelSet_ge`.

## Formalization Notes

None in this module. (Equation (2.4) prints $e^{-\beta^2\xi(1)(t - o_N(1))^2 N / 2}$ in place of
$2 e^{-N(t - o_N(1))_+^2 / (2\beta^2 \xi(1))}$ — an arithmetic inversion of $\beta^2\xi(1)$ and
omitted prefactor $2$; `nullMeasure_real_abs_log_likelihoodRatio_ge_le` establishes the true
Gaussian Lipschitz concentration bound with denominator $2\beta^2\xi(1)$, which suffices unchanged
for Lemma 2.1.)
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Likelihood ratio (Eq. (2.3)) and Radon–Nikodym identity $\nu_{\mathrm{pl}} =
\nu_{\mathrm{rd}}.\mathrm{withDensity}(L_N)$ -/

/-- Planted/null likelihood ratio on `TripleSpace N P`:
$L_N(\mathbf{G}, \mathbf{G}_\tau, \sigma) =
2^{-N} \sum_{\sigma'} \exp(\beta H_N(\sigma'; \mathbf{G}) - \beta^2 N \xi(1) / 2)$,
which depends only on the first disorder coordinate $\mathbf{G}$. -/
def plantedLikelihoodRatio {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (t : TripleSpace N P) : ℝ :=
  (2 : ℝ)⁻¹ ^ N *
    (partitionFn γ β t.1 * Real.exp (-(β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2)))

lemma plantedLikelihoodRatio_def {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (t : TripleSpace N P) :
    plantedLikelihoodRatio γ β t =
      (2 : ℝ)⁻¹ ^ N *
        (partitionFn γ β t.1 * Real.exp (-(β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2))) := by
  rfl

lemma plantedLikelihoodRatio_eq_sum {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (t : TripleSpace N P) :
    plantedLikelihoodRatio γ β t =
      (2 : ℝ)⁻¹ ^ N * ∑ σ' : Fin N → Bool,
        Real.exp (β * hamiltonian γ t.1 σ' - β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) := by
  rw [plantedLikelihoodRatio_def, partitionFn_def, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [← Real.exp_add, sub_eq_add_neg]

theorem plantedLikelihoodRatio_pos {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (t : TripleSpace N P) :
    0 < plantedLikelihoodRatio γ β t :=
  mul_pos (pow_pos (by norm_num) N) (mul_pos (partitionFn_pos γ β t.1) (Real.exp_pos _))

private lemma measurable_partitionFn {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    Measurable (partitionFn (N := N) (P := P) γ β) := by
  have hcont : Continuous (fun G : DisorderSpace N P ↦ partitionFn γ β G) := by
    have heq : (fun G : DisorderSpace N P ↦ partitionFn γ β G) =
        fun G ↦ ∑ σ : Fin N → Bool, Real.exp (β * ⟪spinFeature (P := P) γ σ, G⟫) := by
      funext G; simp [partitionFn_def, hamiltonian_eq_inner_spinFeature]
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous)
  exact hcont.measurable

theorem measurable_plantedLikelihoodRatio {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    Measurable (plantedLikelihoodRatio (N := N) (P := P) γ β) :=
  measurable_const.mul
    (((measurable_partitionFn γ β).comp measurable_fst).mul measurable_const)

private lemma plantedMap_measurable {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) :
    Measurable (fun s : (Fin N → Bool) × (DisorderSpace N P × DisorderSpace N P) ↦
      let G := β • spinFeature (P := P) γ s.1 + s.2.1
      (G, gaussianCorrInterp τ G s.2.2, s.1)) := by
  have hfeat_cont : Continuous (fun σ : Fin N → Bool ↦ β • spinFeature (P := P) γ σ) :=
    continuous_of_discreteTopology
  have hG : Continuous (fun s : (Fin N → Bool) × (DisorderSpace N P × DisorderSpace N P) ↦
      β • spinFeature (P := P) γ s.1 + s.2.1) :=
    (hfeat_cont.comp continuous_fst).add (continuous_fst.comp continuous_snd)
  exact (hG.prodMk (((continuous_gaussianCorrInterp τ).comp
    (hG.prodMk (continuous_snd.comp continuous_snd))).prodMk continuous_fst)).measurable

private lemma measurable_gaussianCorrInterpTriple {N P : ℕ} (τ : ℝ) (σ : Fin N → Bool) :
    Measurable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (p.1, gaussianCorrInterp τ p.1 p.2, σ)) :=
  (continuous_fst.prodMk ((continuous_gaussianCorrInterp τ).prodMk continuous_const)).measurable

private lemma measurable_gaussianCorrInterpTriple_snd {N P : ℕ} (τ : ℝ)
    (G : DisorderSpace N P) (σ : Fin N → Bool) :
    Measurable (fun G' : DisorderSpace N P ↦ (G, gaussianCorrInterp τ G G', σ)) :=
  (continuous_const.prodMk (((continuous_gaussianCorrInterp τ).comp
    (continuous_const.prodMk continuous_id)).prodMk continuous_const)).measurable

private lemma measurable_gibbsMeasure_real_pred {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G}) :
    Measurable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G)) := by
  classical
  have hsum : (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G)) =
      fun G ↦ ∑ σ : Fin N → Bool, if σ ∈ S G then (gibbsMeasure γ β G).real {σ} else 0 := by
    ext G
    rw [gibbsMeasure_real_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hmem : σ ∈ S G <;> simp [hmem]
  rw [hsum]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.ite (hS σ) ?_ measurable_const
  simp_rw [gibbsMeasure_real_singleton, hamiltonian_eq_inner_spinFeature]
  exact Measurable.div (Real.measurable_exp.comp
    (measurable_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable))
    (measurable_partitionFn γ β)

private lemma integrable_gibbsMeasure_real_pred {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G}) :
    Integrable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G))
      (stdGaussian (DisorderSpace N P)) :=
  (integrable_const (1 : ℝ)).mono'
    (measurable_gibbsMeasure_real_pred γ β S hS).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma nullKernel_measurable {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) :
    Measurable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
        (p.1, gaussianCorrInterp τ p.1 p.2, σ))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsum : (fun p : DisorderSpace N P × DisorderSpace N P ↦
      ((gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
        (p.1, gaussianCorrInterp τ p.1 p.2, σ))) s) =
      fun p ↦ ∑ σ : Fin N → Bool,
        ENNReal.ofReal (Real.exp (β * hamiltonian γ p.1 σ) / partitionFn γ β p.1) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, gaussianCorrInterp τ p.1 p.2, σ) := by
    ext p
    rw [Measure.map_apply (measurable_of_countable _) hs, gibbsMeasure_def, ← Measure.sum_fintype,
      Measure.sum_apply_of_countable, tsum_fintype]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ ((measurable_of_countable _) hs), smul_eq_mul]
    by_cases hmem : (p.1, gaussianCorrInterp τ p.1 p.2, σ) ∈ s <;> simp [hmem]
  rw [hsum]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.mul ?_ ?_
  · refine Measurable.ennreal_ofReal (Measurable.div ?_ ((measurable_partitionFn γ β).comp
      measurable_fst))
    simp_rw [hamiltonian_eq_inner_spinFeature]
    exact Real.measurable_exp.comp
      (measurable_const.mul ((innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable.comp
        measurable_fst))
  · exact (measurable_const.indicator hs).comp (measurable_gaussianCorrInterpTriple τ σ)

private lemma cameronMartin_stdGaussian_shift {N P : ℕ} (v : DisorderSpace N P) :
    (stdGaussian (DisorderSpace N P)).map (fun G : DisorderSpace N P ↦ v + G) =
      (stdGaussian (DisorderSpace N P)).withDensity
        (fun G : DisorderSpace N P ↦
          ENNReal.ofReal (Real.exp (⟪v, G⟫ - ‖v‖ ^ 2 / 2))) := by
  let A : DisorderSpace N P ≃L[ℝ] DisorderSpace N P := ContinuousLinearEquiv.refl ℝ _
  have hdet : LinearMap.det (A : DisorderSpace N P →ₗ[ℝ] DisorderSpace N P) = 1 :=
    LinearMap.det_id
  have hexp_eq : ∀ G : DisorderSpace N P,
      Real.exp (-‖G - v‖ ^ 2 / 2) =
        Real.exp (⟪v, G⟫ - ‖v‖ ^ 2 / 2) * Real.exp (-‖G‖ ^ 2 / 2) := by
    intro G
    rw [← Real.exp_add]
    congr 1
    rw [norm_sub_sq_real, real_inner_comm]
    ring
  rw [TauCeti.Probability.stdGaussian_eq_withDensity,
    show (fun G : DisorderSpace N P ↦ v + G) = fun G ↦ v + A G from rfl,
    Measure.map_affine_withDensity volume A v,
    ← MeasureTheory.withDensity_mul volume
      (by fun_prop : Measurable fun G : DisorderSpace N P ↦
        ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (DisorderIndex N P) : ℝ) / 2) *
          Real.exp (-‖G‖ ^ 2 / 2)))
      (by fun_prop : Measurable fun G : DisorderSpace N P ↦
        ENNReal.ofReal (Real.exp (⟪v, G⟫ - ‖v‖ ^ 2 / 2)))]
  refine withDensity_congr_ae (ae_of_all _ fun G ↦ ?_)
  dsimp only [Pi.mul_apply]
  have hA_symm : A.symm (G - v) = G - v := rfl
  rw [hA_symm, hdet, inv_one, abs_one, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (by positivity), hexp_eq G]
  congr 1; ring

private lemma lintegral_plantedMeasure {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β τ : ℝ) {f : TripleSpace N P → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t : TripleSpace N P, f t ∂plantedMeasure γ β τ =
      (2 : ℝ≥0∞)⁻¹ ^ N *
        ∑ σ : Fin N → Bool,
          ∫⁻ G : DisorderSpace N P,
            ENNReal.ofReal
              (Real.exp (β * hamiltonian γ G σ - β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2)) *
              ∫⁻ G' : DisorderSpace N P, f (G, gaussianCorrInterp τ G G', σ)
                ∂stdGaussian (DisorderSpace N P)
            ∂stdGaussian (DisorderSpace N P) := by
  let Ψ := fun s : (Fin N → Bool) × (DisorderSpace N P × DisorderSpace N P) ↦
    let G := β • spinFeature (P := P) γ s.1 + s.2.1
    (G, gaussianCorrInterp τ G s.2.2, s.1)
  have hΨ_meas : Measurable Ψ := plantedMap_measurable γ β τ
  rw [plantedMeasure_def, lintegral_map hf hΨ_meas, lintegral_prod]
  swap
  · exact (hf.comp hΨ_meas).aemeasurable
  have huni (g : (Fin N → Bool) → ℝ≥0∞) :
      ∫⁻ σ : Fin N → Bool, g σ ∂uniformSpinMeasure N =
        (2 : ℝ≥0∞)⁻¹ ^ N * ∑ σ : Fin N → Bool, g σ := by
    rw [uniformSpinMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, ENNReal.inv_pow, smul_eq_mul]
  rw [huni]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod_in :
      ∫⁻ p : DisorderSpace N P × DisorderSpace N P, f (Ψ (σ, p))
          ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) =
        ∫⁻ G₁ : DisorderSpace N P,
          ∫⁻ G₂ : DisorderSpace N P, f (Ψ (σ, (G₁, G₂)))
            ∂stdGaussian (DisorderSpace N P)
          ∂stdGaussian (DisorderSpace N P) :=
    lintegral_prod _ (hf.comp (hΨ_meas.comp (measurable_const.prodMk measurable_id))).aemeasurable
  rw [hprod_in]
  let hfun : DisorderSpace N P → ℝ≥0∞ :=
    fun G ↦ ∫⁻ G' : DisorderSpace N P, f (G, gaussianCorrInterp τ G G', σ)
      ∂stdGaussian (DisorderSpace N P)
  have hhfun_meas : Measurable hfun :=
    (hf.comp (measurable_gaussianCorrInterpTriple τ σ)).lintegral_prod_right'
  let v : DisorderSpace N P := β • spinFeature (P := P) γ σ
  have hshift_lint :
      (∫⁻ G₁ : DisorderSpace N P, hfun (v + G₁) ∂stdGaussian (DisorderSpace N P)) =
        ∫⁻ G : DisorderSpace N P, hfun G
          ∂((stdGaussian (DisorderSpace N P)).map (fun G₁ ↦ v + G₁)) := by
    symm
    exact lintegral_map hhfun_meas (measurable_const.add measurable_id)
  change (∫⁻ G₁ : DisorderSpace N P, hfun (v + G₁) ∂stdGaussian (DisorderSpace N P)) = _
  rw [hshift_lint, cameronMartin_stdGaussian_shift v,
    lintegral_withDensity_eq_lintegral_mul (stdGaussian (DisorderSpace N P))
      (by fun_prop : Measurable fun G : DisorderSpace N P ↦
        ENNReal.ofReal (Real.exp (⟪v, G⟫ - ‖v‖ ^ 2 / 2))) hhfun_meas]
  refine lintegral_congr_ae (ae_of_all _ fun G ↦ ?_)
  dsimp only [Pi.mul_apply, hfun]
  congr 2
  have hinner : ⟪v, G⟫ - ‖v‖ ^ 2 / 2 =
      β * hamiltonian γ G σ - β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2 := by
    dsimp [v]
    rw [real_inner_smul_left, ← hamiltonian_eq_inner_spinFeature, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_spinFeature_sq hN hγ σ]
    ring
  rw [hinner]

private lemma lintegral_nullMeasure {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ)
    {f : TripleSpace N P → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t : TripleSpace N P, f t ∂nullMeasure γ β τ =
      ∫⁻ G : DisorderSpace N P,
        (∑ σ : Fin N → Bool,
          ENNReal.ofReal (Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G) *
            ∫⁻ G' : DisorderSpace N P, f (G, gaussianCorrInterp τ G G', σ)
              ∂stdGaussian (DisorderSpace N P))
        ∂stdGaussian (DisorderSpace N P) := by
  let K : DisorderSpace N P × DisorderSpace N P → Measure (TripleSpace N P) :=
    fun p ↦ (gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
      (p.1, gaussianCorrInterp τ p.1 p.2, σ))
  have hK_meas : Measurable K := nullKernel_measurable γ β τ
  have hinner_eq (p : DisorderSpace N P × DisorderSpace N P) :
      ∫⁻ t : TripleSpace N P, f t ∂K p =
        ∑ σ : Fin N → Bool,
          ENNReal.ofReal (Real.exp (β * hamiltonian γ p.1 σ) / partitionFn γ β p.1) *
            f (p.1, gaussianCorrInterp τ p.1 p.2, σ) := by
    dsimp [K]
    rw [lintegral_map hf (measurable_of_countable _), gibbsMeasure_def, ← Measure.sum_fintype,
      lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [nullMeasure_def, Measure.lintegral_bind hK_meas.aemeasurable hf.aemeasurable]
  simp_rw [hinner_eq]
  have houter : Measurable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      ∑ σ : Fin N → Bool,
        ENNReal.ofReal (Real.exp (β * hamiltonian γ p.1 σ) / partitionFn γ β p.1) *
          f (p.1, gaussianCorrInterp τ p.1 p.2, σ)) := by
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.mul ?_ ?_
    · refine Measurable.ennreal_ofReal (Measurable.div ?_ ((measurable_partitionFn γ β).comp
        measurable_fst))
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact Real.measurable_exp.comp
        (measurable_const.mul ((innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable.comp
          measurable_fst))
    · exact hf.comp (measurable_gaussianCorrInterpTriple τ σ)
  rw [lintegral_prod _ houter.aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun G ↦ ?_)
  dsimp only
  have hm (σ : Fin N → Bool) :
      Measurable (fun G' : DisorderSpace N P ↦
        ENNReal.ofReal (Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G) *
          f (G, gaussianCorrInterp τ G G', σ)) :=
    measurable_const.mul (hf.comp (measurable_gaussianCorrInterpTriple_snd τ G σ))
  rw [lintegral_finsetSum _ fun σ _ ↦ hm σ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact MeasureTheory.lintegral_const_mul _
    (hf.comp (measurable_gaussianCorrInterpTriple_snd τ G σ))

/-- Exact Radon–Nikodym identity (Eq. (2.3)): for $N \ge 1$ and any finite mixture $\gamma$,
$\nu_{\mathrm{pl}}$ equals $\nu_{\mathrm{rd}}$ weighted by `plantedLikelihoodRatio γ β`. -/
theorem plantedMeasure_eq_withDensity_nullMeasure {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β τ : ℝ) :
    plantedMeasure (N := N) (P := P) γ β τ =
      (nullMeasure (N := N) (P := P) γ β τ).withDensity
        (fun t ↦ ENNReal.ofReal (plantedLikelihoodRatio γ β t)) := by
  ext s hs
  rw [withDensity_apply _ hs]
  have hlhs : ∫⁻ t : TripleSpace N P, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) t
      ∂plantedMeasure (N := N) (P := P) γ β τ =
      plantedMeasure (N := N) (P := P) γ β τ s := by
    rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
  have hrhs : ∫⁻ t : TripleSpace N P,
      s.indicator (fun x ↦ ENNReal.ofReal (plantedLikelihoodRatio γ β x)) t
      ∂nullMeasure (N := N) (P := P) γ β τ =
      ∫⁻ x in s, ENNReal.ofReal (plantedLikelihoodRatio γ β x)
        ∂nullMeasure (N := N) (P := P) γ β τ := by
    rw [lintegral_indicator hs]
  rw [← hlhs, ← hrhs, lintegral_plantedMeasure hN hγ β τ (measurable_const.indicator hs),
    lintegral_nullMeasure γ β τ
      ((measurable_plantedLikelihoodRatio γ β).ennreal_ofReal.indicator hs)]
  have hm (σ : Fin N → Bool) :
      Measurable (fun G : DisorderSpace N P ↦
        ENNReal.ofReal
          (Real.exp (β * hamiltonian γ G σ - β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2)) *
          ∫⁻ G' : DisorderSpace N P,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G, gaussianCorrInterp τ G G', σ)
            ∂stdGaussian (DisorderSpace N P)) := by
    refine Measurable.mul ?_ ?_
    · simp_rw [hamiltonian_eq_inner_spinFeature]
      exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
        ((measurable_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable).sub
          measurable_const))
    · exact ((measurable_const.indicator hs).comp
        (measurable_gaussianCorrInterpTriple τ σ)).lintegral_prod_right'
  have hsum_lint :
      (∑ σ : Fin N → Bool, ∫⁻ G : DisorderSpace N P,
        ENNReal.ofReal
          (Real.exp (β * hamiltonian γ G σ - β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2)) *
          ∫⁻ G' : DisorderSpace N P,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G, gaussianCorrInterp τ G G', σ)
            ∂stdGaussian (DisorderSpace N P)
        ∂stdGaussian (DisorderSpace N P)) =
      ∫⁻ G : DisorderSpace N P, ∑ σ : Fin N → Bool,
        ENNReal.ofReal
          (Real.exp (β * hamiltonian γ G σ - β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2)) *
          ∫⁻ G' : DisorderSpace N P,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G, gaussianCorrInterp τ G G', σ)
            ∂stdGaussian (DisorderSpace N P)
        ∂stdGaussian (DisorderSpace N P) :=
    (lintegral_finsetSum _ fun σ _ ↦ hm σ).symm
  rw [hsum_lint, ← MeasureTheory.lintegral_const_mul _ (Finset.measurable_sum _ fun σ _ ↦ hm σ)]
  refine lintegral_congr_ae (ae_of_all _ fun G ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hconst : ∀ G' : DisorderSpace N P,
      s.indicator (fun x ↦ ENNReal.ofReal (plantedLikelihoodRatio γ β x))
        (G, gaussianCorrInterp τ G G', σ) =
        ENNReal.ofReal (plantedLikelihoodRatio γ β (G, 0, σ)) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G, gaussianCorrInterp τ G G', σ) := by
    intro G'
    by_cases hmem : (G, gaussianCorrInterp τ G G', σ) ∈ s
    · simp [hmem, plantedLikelihoodRatio_def]
    · simp [hmem]
  simp_rw [hconst]
  have hlint_mul :
      (∫⁻ G' : DisorderSpace N P,
        ENNReal.ofReal (plantedLikelihoodRatio γ β (G, 0, σ)) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G, gaussianCorrInterp τ G G', σ)
        ∂stdGaussian (DisorderSpace N P)) =
      ENNReal.ofReal (plantedLikelihoodRatio γ β (G, 0, σ)) *
        ∫⁻ G' : DisorderSpace N P,
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G, gaussianCorrInterp τ G G', σ)
        ∂stdGaussian (DisorderSpace N P) :=
    MeasureTheory.lintegral_const_mul _
      ((measurable_const.indicator hs).comp (measurable_gaussianCorrInterpTriple_snd τ G σ))
  rw [hlint_mul]
  have hwt :
      (2 : ℝ≥0∞)⁻¹ ^ N *
        ENNReal.ofReal
          (Real.exp (β * hamiltonian γ G σ - β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2)) =
        ENNReal.ofReal (Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G) *
          ENNReal.ofReal (plantedLikelihoodRatio γ β (G, 0, σ)) := by
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ N = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    rw [hpow, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (partitionFn_pos γ β G).le)]
    congr 1
    rw [plantedLikelihoodRatio_def]
    dsimp only
    have hZne : partitionFn γ β G ≠ 0 := partitionFn_ne_zero γ β G
    rw [sub_eq_add_neg, Real.exp_add]
    field_simp [hZne]
  rw [← mul_assoc, ← mul_assoc, hwt]

instance instIsProbabilityMeasurePlantedMeasure {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) :
    IsProbabilityMeasure (plantedMeasure (N := N) (P := P) γ β τ) := by
  refine ⟨?_⟩
  rw [plantedMeasure_def, Measure.map_apply (plantedMap_measurable γ β τ) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

instance instIsProbabilityMeasureNullMeasure {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) :
    IsProbabilityMeasure (nullMeasure (N := N) (P := P) γ β τ) := by
  refine ⟨?_⟩
  let K : DisorderSpace N P × DisorderSpace N P → Measure (TripleSpace N P) :=
    fun p ↦ (gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
      (p.1, gaussianCorrInterp τ p.1 p.2, σ))
  have hK_meas : Measurable K := nullKernel_measurable γ β τ
  have hKu (p : DisorderSpace N P × DisorderSpace N P) : K p Set.univ = 1 := by
    dsimp [K]
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [nullMeasure_def, Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
  simp_rw [hKu]
  norm_num

/-- Marginal law of the first coordinate $\mathbf{G}$ under $\nu_{\mathrm{rd}}$ is standard
Gaussian. -/
theorem map_fst_nullMeasure {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) :
    (nullMeasure (N := N) (P := P) γ β τ).map Prod.fst = stdGaussian (DisorderSpace N P) := by
  ext s hs
  let f : TripleSpace N P → ℝ≥0∞ := (Prod.fst ⁻¹' s).indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator (measurable_fst hs)
  have hlhs : ∫⁻ t : TripleSpace N P, f t ∂nullMeasure γ β τ =
      ((nullMeasure (N := N) (P := P) γ β τ).map Prod.fst) s := by
    rw [lintegral_indicator (measurable_fst hs), lintegral_one, Measure.restrict_apply_univ,
      Measure.map_apply measurable_fst hs]
  rw [← hlhs, lintegral_nullMeasure γ β τ hf]
  have hinner (G : DisorderSpace N P) :
      (∑ σ : Fin N → Bool,
        ENNReal.ofReal (Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G) *
          ∫⁻ G' : DisorderSpace N P, f (G, gaussianCorrInterp τ G G', σ)
            ∂stdGaussian (DisorderSpace N P)) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) G := by
    by_cases hGs : G ∈ s
    · have hf1 (σ : Fin N → Bool) (G' : DisorderSpace N P) :
          f (G, gaussianCorrInterp τ G G', σ) = 1 :=
        Set.indicator_of_mem (s := Prod.fst ⁻¹' s) hGs _
      simp_rw [hf1, lintegral_one, measure_univ, mul_one, Set.indicator_of_mem hGs]
      have hnonneg : ∀ σ ∈ (Finset.univ : Finset (Fin N → Bool)),
          0 ≤ Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G := fun σ _ ↦
        div_nonneg (Real.exp_pos _).le (partitionFn_pos γ β G).le
      rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.sum_div, ← partitionFn_def,
        div_self (partitionFn_ne_zero γ β G), ENNReal.ofReal_one]
    · have hf0 (σ : Fin N → Bool) (G' : DisorderSpace N P) :
          f (G, gaussianCorrInterp τ G G', σ) = 0 :=
        Set.indicator_of_notMem (s := Prod.fst ⁻¹' s) hGs _
      simp_rw [hf0, lintegral_zero, mul_zero, Finset.sum_const_zero,
        Set.indicator_of_notMem hGs]
  simp_rw [hinner]
  rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]

/-- Marginal expectation identity under $\nu_{\mathrm{rd}}$:
$\nu_{\mathrm{rd}}\big(\{(\mathbf{G}, \mathbf{G}_\tau, \sigma) : (\mathbf{G}, \sigma) \in E\}\big) =
\mathbb{E}_{\mathbf{G} \sim \mathcal{N}(0, I_M)}\big[\mu_{\beta, \mathbf{G}}(\{\sigma :
(\mathbf{G}, \sigma) \in E\})\big]$. -/
theorem nullMeasure_real_fst_snd_snd {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ)
    (E : Set (DisorderSpace N P × (Fin N → Bool))) (hE : MeasurableSet E) :
    (nullMeasure (N := N) (P := P) γ β τ).real
        {t : TripleSpace N P | (t.1, t.2.2) ∈ E} =
      ∫ G : DisorderSpace N P, (gibbsMeasure γ β G).real {σ : Fin N → Bool | (G, σ) ∈ E}
        ∂stdGaussian (DisorderSpace N P) := by
  let S : Set (TripleSpace N P) := {t : TripleSpace N P | (t.1, t.2.2) ∈ E}
  have hS : MeasurableSet S := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hE
  let K : DisorderSpace N P × DisorderSpace N P → Measure (TripleSpace N P) :=
    fun p ↦ (gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
      (p.1, gaussianCorrInterp τ p.1 p.2, σ))
  have hK_meas : Measurable K := nullKernel_measurable γ β τ
  have (p : DisorderSpace N P × DisorderSpace N P) : K p S ≠ ⊤ := measure_ne_top _ _
  have hbind : (nullMeasure (N := N) (P := P) γ β τ).real S =
      ∫ p : DisorderSpace N P × DisorderSpace N P, (K p).real S
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) := by
    rw [nullMeasure_def]
    exact Measure.bind_apply_real hK_meas.aemeasurable hS (ae_of_all _ this)
  have hKp (p : DisorderSpace N P × DisorderSpace N P) :
      (K p).real S = (gibbsMeasure γ β p.1).real {σ : Fin N → Bool | (p.1, σ) ∈ E} := by
    dsimp [K]
    rw [Measure.real_def, Measure.real_def, Measure.map_apply (measurable_of_countable _) hS]
    rfl
  rw [hbind]
  simp_rw [hKp]
  let g : DisorderSpace N P → ℝ :=
    fun G ↦ (gibbsMeasure γ β G).real {σ : Fin N → Bool | (G, σ) ∈ E}
  have hg_int : Integrable g (stdGaussian (DisorderSpace N P)) :=
    integrable_gibbsMeasure_real_pred γ β (fun G ↦ {σ : Fin N → Bool | (G, σ) ∈ E})
      fun σ ↦ (measurable_id.prodMk measurable_const) hE
  have hcomp : Integrable (fun p : DisorderSpace N P × DisorderSpace N P ↦ g p.1)
      ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) :=
    hg_int.comp_fst (stdGaussian (DisorderSpace N P))
  change ∫ p : DisorderSpace N P × DisorderSpace N P, g p.1
      ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) = _
  rw [integral_prod _ hcomp]
  simp [g]

/-- Marginal law under $\nu_{\mathrm{pl}}$ of the planted pair $(\tilde{\mathbf{G}}, \sigma)$:
for any measurable event $E \subset \Omega$, expressing $\nu_{\mathrm{pl}}(E)$ via
$\tilde{\mathbf{G}}, \mathbf{G}' \sim \mathcal{N}(0, I_M)$ and uniform
$\sigma \in \{-1, +1\}^N$. -/
theorem plantedMeasure_real_eq_integral_uniform {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ)
    {E : Set (TripleSpace N P)} (hE : MeasurableSet E) :
    (plantedMeasure (N := N) (P := P) γ β τ).real E =
      (2 : ℝ)⁻¹ ^ N *
        ∑ σ : Fin N → Bool,
          ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).real
            {p : DisorderSpace N P × DisorderSpace N P |
              let G := β • spinFeature (P := P) γ σ + p.1
              (G, gaussianCorrInterp τ G p.2, σ) ∈ E} := by
  let Ψ := fun s : (Fin N → Bool) × (DisorderSpace N P × DisorderSpace N P) ↦
    let G := β • spinFeature (P := P) γ s.1 + s.2.1
    (G, gaussianCorrInterp τ G s.2.2, s.1)
  have hΨ_meas : Measurable Ψ := plantedMap_measurable γ β τ
  have hpre : MeasurableSet (Ψ ⁻¹' E) := hE.preimage hΨ_meas
  rw [plantedMeasure_def, Measure.real_def, Measure.map_apply hΨ_meas hE,
    Measure.prod_apply hpre]
  have huni :
      (∫⁻ σ : Fin N → Bool,
        ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P)))
          (Prod.mk σ ⁻¹' (Ψ ⁻¹' E)) ∂uniformSpinMeasure N) =
        (2 : ℝ≥0∞)⁻¹ ^ N *
          ∑ σ : Fin N → Bool,
            ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P)))
              (Prod.mk σ ⁻¹' (Ψ ⁻¹' E)) := by
    rw [uniformSpinMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, ENNReal.inv_pow, smul_eq_mul]
  rw [huni, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

/-! ### Concentration of $\frac{1}{N} \log L_N$ (Eq. (2.4)) and exponential contiguity
(Lemma 2.1) -/

private lemma log_plantedLikelihoodRatio_eq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (β : ℝ)
    (t : TripleSpace N P) :
    (1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β t) =
      (1 / (N : ℝ)) * Real.log (partitionFn γ β t.1) -
        (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [plantedLikelihoodRatio_def,
    Real.log_mul (pow_pos (by norm_num) N).ne'
      (mul_pos (partitionFn_pos γ β t.1) (Real.exp_pos _)).ne',
    Real.log_mul (partitionFn_ne_zero γ β t.1) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_inv, Real.log_exp]
  field_simp [hNne]
  ring

/-- Concentration of the normalized log-likelihood ratio $\frac{1}{N}\log
\frac{\mathrm{d}\nu_{\mathrm{pl}}}{\mathrm{d}\nu_{\mathrm{rd}}}$ around $0$ under
$\nu_{\mathrm{rd}}$ for $\beta < \beta_c$ (Eq. (2.4)): writing $\delta_N =
\big|F_N(\beta) - (\beta^2 \xi(1)/2 + \log 2)\big| \to 0$, for every $t \ge \delta_N$,
$\nu_{\mathrm{rd}}\big(\big|\frac{1}{N}\log L_N\big| \ge t\big) \le
2 \exp\big(-N(t - \delta_N)^2 / (2 \beta^2 \xi(1))\big)$, and consequently for any $t > 0$
the tail decays exponentially for all sufficiently large $N$. -/
theorem nullMeasure_real_abs_log_likelihoodRatio_ge_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ : 0 < β) (τ : ℝ) {t : ℝ}
    (ht : |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)| ≤ t) :
    (nullMeasure (N := N) (P := P) γ β τ).real
        {x : TripleSpace N P | t ≤ |(1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x)|} ≤
      2 * Real.exp
        (-(N : ℝ) *
            (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2 /
          (2 * β ^ 2 * pSpinCovSeries γ 1)) := by
  set δ : ℝ := |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|
  have hsub_s : t - δ ≥ 0 := sub_nonneg.mpr ht
  let A : Set (DisorderSpace N P) :=
    {G : DisorderSpace N P |
      t - δ ≤ |(1 / (N : ℝ)) * Real.log (partitionFn γ β G) - freeEnergy N P γ β|}
  have hsub : {x : TripleSpace N P | t ≤ |(1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x)|}
      ⊆ Prod.fst ⁻¹' A := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [Set.mem_ofPred_eq, log_plantedLikelihoodRatio_eq hN β x] at hx
    have htri : |(1 / (N : ℝ)) * Real.log (partitionFn γ β x.1) -
          (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)| ≤
        |(1 / (N : ℝ)) * Real.log (partitionFn γ β x.1) - freeEnergy N P γ β| + δ := by
      have heq : (1 / (N : ℝ)) * Real.log (partitionFn γ β x.1) -
            (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) =
          ((1 / (N : ℝ)) * Real.log (partitionFn γ β x.1) - freeEnergy N P γ β) +
            (freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  have hA_meas : MeasurableSet A := by
    refine measurableSet_le measurable_const (Continuous.measurable ?_)
    have hcont : Continuous (fun G : DisorderSpace N P ↦ partitionFn γ β G) := by
      have heq : (fun G : DisorderSpace N P ↦ partitionFn γ β G) =
          fun G ↦ ∑ σ : Fin N → Bool, Real.exp (β * ⟪spinFeature (P := P) γ σ, G⟫) := by
        funext G; simp [partitionFn_def, hamiltonian_eq_inner_spinFeature]
      rw [heq]
      exact continuous_finsetSum _ fun σ _ ↦
        Real.continuous_exp.comp
          (continuous_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous)
    exact ((continuous_const.mul (hcont.log (partitionFn_ne_zero γ β))).sub
      continuous_const).abs
  have hmap : ((nullMeasure (N := N) (P := P) γ β τ).real (Prod.fst ⁻¹' A)) =
      (stdGaussian (DisorderSpace N P)).real A := by
    rw [Measure.real_def, Measure.real_def, ← Measure.map_apply measurable_fst hA_meas,
      map_fst_nullMeasure]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hmap.le.trans (measureReal_abs_log_partitionFn_sub_freeEnergy_ge_le hN hγ hβ hsub_s))

/-- Quantitative exponential contiguity (Eq. (2.4) + Bayes transfer): for $N \ge 1$, $\beta > 0$,
and any measurable event $E \subset \Omega$ and threshold $t \ge 0$,
$\nu_{\mathrm{rd}}(E) \le e^{N t} \nu_{\mathrm{pl}}(E) +
\nu_{\mathrm{rd}}\big(\{L_N \le e^{-N t}\}\big)$. -/
theorem nullMeasure_real_le_exp_mul_plantedMeasure_add {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β τ t : ℝ) {E : Set (TripleSpace N P)} (hE : MeasurableSet E) :
    (nullMeasure (N := N) (P := P) γ β τ).real E ≤
      Real.exp ((N : ℝ) * t) * (plantedMeasure (N := N) (P := P) γ β τ).real E +
        (nullMeasure (N := N) (P := P) γ β τ).real
          {x : TripleSpace N P | plantedLikelihoodRatio γ β x ≤ Real.exp (-(N : ℝ) * t)} := by
  let B : Set (TripleSpace N P) :=
    {x : TripleSpace N P | Real.exp (-(N : ℝ) * t) < plantedLikelihoodRatio γ β x}
  let C : Set (TripleSpace N P) :=
    {x : TripleSpace N P | plantedLikelihoodRatio γ β x ≤ Real.exp (-(N : ℝ) * t)}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_plantedLikelihoodRatio γ β)
  have hC : MeasurableSet C :=
    measurableSet_le (measurable_plantedLikelihoodRatio γ β) measurable_const
  have hunion : E ⊆ (E ∩ B) ∪ C := by
    intro x hx
    by_cases hbx : Real.exp (-(N : ℝ) * t) < plantedLikelihoodRatio γ β x
    · exact Or.inl ⟨hx, hbx⟩
    · exact Or.inr (not_lt.mp hbx)
  have hsplit : (nullMeasure (N := N) (P := P) γ β τ).real E ≤
      (nullMeasure (N := N) (P := P) γ β τ).real (E ∩ B) +
        (nullMeasure (N := N) (P := P) γ β τ).real C :=
    (measureReal_mono hunion (measure_ne_top _ _)).trans
      (measureReal_union_le (E ∩ B) C)
  have hEB : (nullMeasure (N := N) (P := P) γ β τ).real (E ∩ B) ≤
      Real.exp ((N : ℝ) * t) * (plantedMeasure (N := N) (P := P) γ β τ).real E := by
    rw [Measure.real_def, Measure.real_def,
      plantedMeasure_eq_withDensity_nullMeasure hN hγ β τ, withDensity_apply _ hE]
    have hmul_en :
        (ENNReal.ofReal (Real.exp ((N : ℝ) * t)) *
            ∫⁻ x in E, ENNReal.ofReal (plantedLikelihoodRatio γ β x)
              ∂nullMeasure (N := N) (P := P) γ β τ) =
          ∫⁻ x in E, ENNReal.ofReal (Real.exp ((N : ℝ) * t) * plantedLikelihoodRatio γ β x)
            ∂nullMeasure (N := N) (P := P) γ β τ := by
      rw [← MeasureTheory.lintegral_const_mul _
        (measurable_plantedLikelihoodRatio γ β).ennreal_ofReal]
      refine setLIntegral_congr_fun hE fun x _ ↦ ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hpt : (nullMeasure (N := N) (P := P) γ β τ) (E ∩ B) ≤
        ∫⁻ x in E, ENNReal.ofReal (Real.exp ((N : ℝ) * t) * plantedLikelihoodRatio γ β x)
          ∂nullMeasure (N := N) (P := P) γ β τ := by
      calc (nullMeasure (N := N) (P := P) γ β τ) (E ∩ B)
          = ∫⁻ x in E ∩ B, (1 : ℝ≥0∞) ∂nullMeasure (N := N) (P := P) γ β τ := by
              rw [setLIntegral_one]
        _ ≤ ∫⁻ x in E ∩ B,
              ENNReal.ofReal (Real.exp ((N : ℝ) * t) * plantedLikelihoodRatio γ β x)
              ∂nullMeasure (N := N) (P := P) γ β τ := by
              refine setLIntegral_mono' (hE.inter hB) fun x hx ↦ ?_
              have hlt : Real.exp (-(N : ℝ) * t) < plantedLikelihoodRatio γ β x := hx.2
              have hinv : Real.exp ((N : ℝ) * t) * Real.exp (-(N : ℝ) * t) = 1 := by
                rw [← Real.exp_add, show (N : ℝ) * t + -(N : ℝ) * t = 0 by ring, Real.exp_zero]
              have hmul : Real.exp ((N : ℝ) * t) * Real.exp (-(N : ℝ) * t) ≤
                  Real.exp ((N : ℝ) * t) * plantedLikelihoodRatio γ β x :=
                mul_le_mul_of_nonneg_left hlt.le (Real.exp_pos _).le
              have h1 : 1 ≤ Real.exp ((N : ℝ) * t) * plantedLikelihoodRatio γ β x := by
                calc (1 : ℝ) = Real.exp ((N : ℝ) * t) * Real.exp (-(N : ℝ) * t) := hinv.symm
                  _ ≤ Real.exp ((N : ℝ) * t) * plantedLikelihoodRatio γ β x := hmul
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal h1
        _ ≤ ∫⁻ x in E,
              ENNReal.ofReal (Real.exp ((N : ℝ) * t) * plantedLikelihoodRatio γ β x)
              ∂nullMeasure (N := N) (P := P) γ β τ :=
              lintegral_mono_set Set.inter_subset_left
    have htoReal := ENNReal.toReal_mono (by
      have hfin : (plantedMeasure (N := N) (P := P) γ β τ) E ≠ ⊤ := measure_ne_top _ _
      rw [plantedMeasure_eq_withDensity_nullMeasure hN hγ β τ, withDensity_apply _ hE] at hfin
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hpt.trans_eq hmul_en.symm)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using htoReal
  exact hsplit.trans (add_le_add_left hEB _)

private lemma tendsto_nat_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (-c * (N : ℝ))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  have h2 : (fun x : ℝ ↦ x * Real.exp (-c * x)) = fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-c * x) := by
    ext x; simp
  rw [← h2] at h1
  exact h1.comp tendsto_natCast_atTop_atTop

/-- **Lemma 2.1 (`lem:contig0`, explicit-rate version)**: if $\beta \in [0, \beta_c)$ and a sequence
of measurable events $E_N \subset \Omega_N$ satisfies $\nu_{\mathrm{pl}}(E_N) \le
M_0 (N + 1) e^{-c N}$ for $N \ge N_0$ with $c > 0$, then there exist $c' > 0$ and $N_0' \ge 1$
such that $\nu_{\mathrm{rd}}(E_N) \le e^{-c' N}$ for all $N \ge N_0'$. -/
theorem planted_to_null_exponential_bound {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < criticalInvTemp P γ) (τ : ℝ)
    {E : (N : ℕ) → Set (TripleSpace N P)} (hE : ∀ N : ℕ, MeasurableSet (E N))
    {c M₀ : ℝ} (hc : 0 < c) (_hM₀ : 0 ≤ M₀) {N₀ : ℕ}
    (hpl : ∀ N : ℕ, N₀ ≤ N →
      (plantedMeasure (N := N) (P := P) γ β τ).real (E N) ≤
        M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ))) :
    ∃ c' > 0, ∃ N₀' : ℕ, 1 ≤ N₀' ∧ ∀ N : ℕ, N₀' ≤ N →
      (nullMeasure (N := N) (P := P) γ β τ).real (E N) ≤ Real.exp (-c' * (N : ℝ)) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · have hpl_eq (N : ℕ) (hN : 1 ≤ N) :
        (plantedMeasure (N := N) (P := P) γ 0 τ).real (E N) =
          (nullMeasure (N := N) (P := P) γ 0 τ).real (E N) := by
      have hmeas_eq : plantedMeasure (N := N) (P := P) γ 0 τ =
          nullMeasure (N := N) (P := P) γ 0 τ := by
        rw [plantedMeasure_eq_withDensity_nullMeasure hN hγ 0 τ]
        have h1 : (fun t : TripleSpace N P ↦ ENNReal.ofReal (plantedLikelihoodRatio γ 0 t)) =
            fun _ ↦ (1 : ℝ≥0∞) := by
          ext t
          simp [plantedLikelihoodRatio_def]
        rw [h1]
        exact withDensity_one
      rw [hmeas_eq]
    have hpoly_lim : Tendsto (fun N : ℕ ↦ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 2) * (N : ℝ)))
        atTop (𝓝 0) := by
      have h1 := tendsto_nat_mul_exp_neg_mul (half_pos hc)
      have h0 : Tendsto (fun N : ℕ ↦ Real.exp (-(c / 2) * (N : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
          (neg_lt_zero.mpr (half_pos hc)) tendsto_natCast_atTop_atTop)
      have heq : (fun N : ℕ ↦ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 2) * (N : ℝ))) =
          fun N : ℕ ↦ M₀ * ((N : ℝ) * Real.exp (-(c / 2) * (N : ℝ))) +
            M₀ * Real.exp (-(c / 2) * (N : ℝ)) := by
        ext N; push_cast; ring
      rw [heq]
      simpa using ((tendsto_const_nhds (x := M₀)).mul h1).add
        ((tendsto_const_nhds (x := M₀)).mul h0)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpoly_lim.eventually (gt_mem_nhds zero_lt_one))
    refine ⟨c / 2, half_pos hc, max (max N₀ N₁) 1, le_max_right _ _, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN₁' : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    rw [← hpl_eq N hN1]
    have hle1 : M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 2) * (N : ℝ)) ≤ 1 := (hN₁ N hN₁').le
    calc (plantedMeasure (N := N) (P := P) γ 0 τ).real (E N)
        ≤ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ)) := hpl N hN0
      _ = (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 2) * (N : ℝ))) *
            Real.exp (-(c / 2) * (N : ℝ)) := by
          have hexp : Real.exp (-c * (N : ℝ)) =
              Real.exp (-(c / 2) * (N : ℝ)) * Real.exp (-(c / 2) * (N : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp, mul_assoc (M₀ * ((N + 1 : ℕ) : ℝ))]
      _ ≤ 1 * Real.exp (-(c / 2) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * (N : ℝ)) := one_mul _
  · have hlim := hasAnnealedFreeEnergyLimit_iff.mp
      (hasAnnealedFreeEnergyLimit_of_lt_criticalInvTemp hγ hβ0 hβ)
    set t : ℝ := c / 2
    have ht_pos : 0 < t := half_pos hc
    set α : ℝ := min (c / 4) (t ^ 2 / (8 * β ^ 2 * pSpinCovSeries γ 1))
    have hα_pos : 0 < α :=
      lt_min (by positivity) (div_pos (sq_pos_of_pos ht_pos)
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hβ_pos)) hγ.covSeries_one_pos))
    set c' : ℝ := α / 2
    have hc'_pos : 0 < c' := half_pos hα_pos
    have hδ_lim : Tendsto (fun N : ℕ ↦
        |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) atTop (𝓝 0) := by
      have h1 := (hlim.sub_const (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)).abs
      simpa [sub_self, abs_zero] using h1
    have hδ_ev : ∀ᶠ N : ℕ in atTop,
        |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)| ≤ t / 2 :=
      (hδ_lim.eventually (gt_mem_nhds (half_pos ht_pos))).mono fun _ h ↦ h.le
    have hpoly_ev : ∀ᶠ N : ℕ in atTop,
        M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ)) ≤ 1 := by
      have h1 := tendsto_nat_mul_exp_neg_mul (by positivity : 0 < c / 4)
      have h0 : Tendsto (fun N : ℕ ↦ Real.exp (-(c / 4) * (N : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
          (neg_lt_zero.mpr (by positivity : 0 < c / 4)) tendsto_natCast_atTop_atTop)
      have heq : (fun N : ℕ ↦ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) =
          fun N : ℕ ↦ M₀ * ((N : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) +
            M₀ * Real.exp (-(c / 4) * (N : ℝ)) := by
        ext N; push_cast; ring
      have hlim_p : Tendsto (fun N : ℕ ↦ M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ)))
          atTop (𝓝 0) := by
        rw [heq]
        simpa using ((tendsto_const_nhds (x := M₀)).mul h1).add
          ((tendsto_const_nhds (x := M₀)).mul h0)
      exact (hlim_p.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    have hthree_ev : ∀ᶠ N : ℕ in atTop, 3 * Real.exp (-(α / 2) * (N : ℝ)) ≤ 1 := by
      have h0 : Tendsto (fun N : ℕ ↦ 3 * Real.exp (-(α / 2) * (N : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
          (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
            (neg_lt_zero.mpr (half_pos hα_pos)) tendsto_natCast_atTop_atTop))
      exact (h0.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hδ_ev.and (hpoly_ev.and hthree_ev))
    refine ⟨c', hc'_pos, max (max N₀ N₁) 1, le_max_right _ _, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have hN₁' : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    obtain ⟨hδN, hpolyN, hthreeN⟩ := hN₁ N hN₁'
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hbayes := nullMeasure_real_le_exp_mul_plantedMeasure_add hN1 hγ β τ t (hE N)
    have hplN := hpl N hN0
    have hterm1 : Real.exp ((N : ℝ) * t) * (plantedMeasure (N := N) (P := P) γ β τ).real (E N) ≤
        Real.exp (-α * (N : ℝ)) := by
      have hexp_le :
          Real.exp ((N : ℝ) * t) * (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ))) =
          (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) *
            Real.exp (-(c / 4) * (N : ℝ)) := by
        have h1 : Real.exp ((N : ℝ) * t) * Real.exp (-c * (N : ℝ)) =
            Real.exp (-(c / 4) * (N : ℝ)) * Real.exp (-(c / 4) * (N : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          dsimp [t]
          congr 1
          ring
        calc Real.exp ((N : ℝ) * t) * (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ)))
            = (M₀ * ((N + 1 : ℕ) : ℝ)) * (Real.exp ((N : ℝ) * t) * Real.exp (-c * (N : ℝ))) := by
                ring
          _ = (M₀ * ((N + 1 : ℕ) : ℝ)) *
                (Real.exp (-(c / 4) * (N : ℝ)) * Real.exp (-(c / 4) * (N : ℝ))) := by rw [h1]
          _ = (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) *
                Real.exp (-(c / 4) * (N : ℝ)) := by ring
      have hα_c4 : α ≤ c / 4 := min_le_left _ _
      calc Real.exp ((N : ℝ) * t) * (plantedMeasure (N := N) (P := P) γ β τ).real (E N)
          ≤ Real.exp ((N : ℝ) * t) * (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-c * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hplN (Real.exp_pos _).le
        _ = (M₀ * ((N + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * (N : ℝ))) *
              Real.exp (-(c / 4) * (N : ℝ)) := hexp_le
        _ ≤ 1 * Real.exp (-(c / 4) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpolyN (Real.exp_pos _).le
        _ = Real.exp (-(c / 4) * (N : ℝ)) := one_mul _
        _ ≤ Real.exp (-α * (N : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hNnn)
    have hterm2 : (nullMeasure (N := N) (P := P) γ β τ).real
        {x : TripleSpace N P | plantedLikelihoodRatio γ β x ≤ Real.exp (-(N : ℝ) * t)} ≤
        2 * Real.exp (-α * (N : ℝ)) := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hinc :
          {x : TripleSpace N P | plantedLikelihoodRatio γ β x ≤ Real.exp (-(N : ℝ) * t)} ⊆
            {x : TripleSpace N P | t ≤ |(1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x)|} :=
        fun x hx ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢
        have hlog := Real.log_le_log (plantedLikelihoodRatio_pos γ β x) hx
        rw [Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hNpos.le)
        have hneg : (1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x) ≤ -t := by
          refine hmul.trans_eq ?_
          field_simp [hNpos.ne']
        exact (le_neg.mp hneg).trans (neg_le_abs _)
      have ht_ge_δ :
          |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)| ≤ t :=
        hδN.trans (by linarith)
      have hconc := nullMeasure_real_abs_log_likelihoodRatio_ge_le hN1 hγ hβ_pos τ ht_ge_δ
      have hsub_t : t / 2 ≤
          t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)| := by
        linarith
      have hexp_le :
          -(N : ℝ) * (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2
              / (2 * β ^ 2 * pSpinCovSeries γ 1) ≤
            -α * (N : ℝ) := by
        have hsq : (t / 2) ^ 2 ≤
            (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsub_t 2
        have hden : 0 < 2 * β ^ 2 * pSpinCovSeries γ 1 :=
          mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hβ_pos)) hγ.covSeries_one_pos
        have hdiv : (t / 2) ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1) =
            t ^ 2 / (8 * β ^ 2 * pSpinCovSeries γ 1) := by ring
        have hα_bd : α ≤ t ^ 2 / (8 * β ^ 2 * pSpinCovSeries γ 1) := min_le_right _ _
        have h1 : α ≤
            (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2 /
              (2 * β ^ 2 * pSpinCovSeries γ 1) := by
          calc α ≤ t ^ 2 / (8 * β ^ 2 * pSpinCovSeries γ 1) := hα_bd
            _ = (t / 2) ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1) := hdiv.symm
            _ ≤ (t - |freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)|) ^ 2 /
                  (2 * β ^ 2 * pSpinCovSeries γ 1) :=
                div_le_div_of_nonneg_right hsq hden.le
        have h2 := mul_le_mul_of_nonneg_right (neg_le_neg h1) hNnn
        refine le_of_eq_of_le ?_ h2
        ring
      exact (measureReal_mono hinc (measure_ne_top _ _)).trans
        (hconc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))
    calc (nullMeasure (N := N) (P := P) γ β τ).real (E N)
        ≤ Real.exp (-α * (N : ℝ)) + 2 * Real.exp (-α * (N : ℝ)) :=
          hbayes.trans (add_le_add hterm1 hterm2)
      _ = (3 * Real.exp (-(α / 2) * (N : ℝ))) * Real.exp (-c' * (N : ℝ)) := by
          dsimp [c']; rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 1 * Real.exp (-c' * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hthreeN (Real.exp_pos _).le
      _ = Real.exp (-c' * (N : ℝ)) := one_mul _

/-- **Lemma 2.1 (`lem:contig0`)**: exponential contiguity between $\nu_{\mathrm{pl}}$ and
$\nu_{\mathrm{rd}}$ for $\beta \in [0, \beta_c)$: if $(E_N)$ is a sequence of measurable events
with $\nu_{\mathrm{pl}}(E_N) \le e^{-cN}$ for all $N \ge N_0$ ($c > 0$), then there exist
$c' > 0$ and $N_0' \ge 1$ such that $\nu_{\mathrm{rd}}(E_N) \le e^{-c' N}$ for all $N \ge N_0'$.
-/
theorem exponential_contiguity_of_plantedMeasure_le {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < criticalInvTemp P γ) (τ : ℝ)
    {E : (N : ℕ) → Set (TripleSpace N P)} (hE : ∀ N : ℕ, MeasurableSet (E N))
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (hpl : ∀ N : ℕ, N₀ ≤ N →
      (plantedMeasure (N := N) (P := P) γ β τ).real (E N) ≤ Real.exp (-c * (N : ℝ))) :
    ∃ c' > 0, ∃ N₀' : ℕ, 1 ≤ N₀' ∧
      ∀ N : ℕ, N₀' ≤ N →
        (nullMeasure (N := N) (P := P) γ β τ).real (E N) ≤ Real.exp (-c' * (N : ℝ)) := by
  refine planted_to_null_exponential_bound hγ hβ0 hβ τ hE hc zero_le_one (N₀ := N₀) fun N hN ↦ ?_
  have hge1 : (1 : ℝ) ≤ 1 * ((N + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    linarith
  calc (plantedMeasure (N := N) (P := P) γ β τ).real (E N)
      ≤ Real.exp (-c * (N : ℝ)) := hpl N hN
    _ ≤ (1 * ((N + 1 : ℕ) : ℝ)) * Real.exp (-c * (N : ℝ)) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hge1

/-! ### Lemma 2.2 (`lem:typical`) and Eq. (1.5): Typical energy concentration -/

private lemma planted_energyNearLevelSet_compl_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    (plantedMeasure (N := N) (P := P) γ β 0).real
        {t : TripleSpace N P | t.2.2 ∉ energyNearLevelSet γ β ε t.1} ≤
      2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2) := by
  let E : Set (TripleSpace N P) :=
    {t : TripleSpace N P | t.2.2 ∉ energyNearLevelSet γ β ε t.1}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ σ : Fin N → Bool,
        ({t : TripleSpace N P | ε < |hamiltonian γ t.1 σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) - 1|}
          ∩ {t : TripleSpace N P | t.2.2 = σ}) := by
      ext t; simp [E]
    rw [heq]
    refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.inter ?_ ?_
    · refine measurableSet_lt measurable_const (Continuous.measurable ?_)
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (((((innerSL ℝ (spinFeature (P := P) γ σ)).continuous.comp continuous_fst).div_const
        ((N : ℝ) * pSpinCovSeries γ 1 * β)).sub continuous_const)).abs
    · exact (measurable_snd.comp measurable_snd) (MeasurableSet.singleton σ)
  rw [plantedMeasure_real_eq_integral_uniform γ β 0 hE_meas]
  have hterm (σ : Fin N → Bool) :
      ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).real
          {p : DisorderSpace N P × DisorderSpace N P |
            let G := β • spinFeature (P := P) γ σ + p.1
            (G, gaussianCorrInterp 0 G p.2, σ) ∈ E} ≤
        2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hden_pos : 0 < (N : ℝ) * pSpinCovSeries γ 1 * β :=
      mul_pos (mul_pos hNpos hγ.covSeries_one_pos) hβ
    have hsub :
        {p : DisorderSpace N P × DisorderSpace N P |
            let G := β • spinFeature (P := P) γ σ + p.1
            (G, gaussianCorrInterp 0 G p.2, σ) ∈ E} ⊆
          Prod.fst ⁻¹' {G₁ : DisorderSpace N P |
            (N : ℝ) * pSpinCovSeries γ 1 * β * ε ≤ |hamiltonian γ G₁ σ|} := by
      intro ⟨G₁, G₂⟩ hmem
      dsimp [E] at hmem
      rw [Set.mem_preimage, Set.mem_ofPred_eq]
      change ¬ σ ∈ energyNearLevelSet γ β ε (β • spinFeature (P := P) γ σ + G₁) at hmem
      rw [mem_energyNearLevelSet_iff, not_le] at hmem
      have hH_eq : hamiltonian γ (β • spinFeature (P := P) γ σ + G₁) σ =
          (N : ℝ) * pSpinCovSeries γ 1 * β + hamiltonian γ G₁ σ := by
        rw [hamiltonian_add, hamiltonian_smul, hamiltonian_eq_inner_spinFeature,
          real_inner_comm, inner_spinFeature_eq hN hγ, pSpinOverlap_self hN]
        ring
      rw [hH_eq] at hmem
      have hrew : ((N : ℝ) * pSpinCovSeries γ 1 * β + hamiltonian γ G₁ σ) /
            ((N : ℝ) * pSpinCovSeries γ 1 * β) - 1 =
          hamiltonian γ G₁ σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) := by
        have hξne : pSpinCovSeries γ 1 ≠ 0 := hγ.covSeries_one_pos.ne'
        field_simp [hNpos.ne', hβ.ne', hξne]
        ring
      rw [hrew, abs_div, abs_of_pos hden_pos, lt_div_iff₀ hden_pos] at hmem
      linarith
    have hmeas_G : MeasurableSet {G₁ : DisorderSpace N P |
        (N : ℝ) * pSpinCovSeries γ 1 * β * ε ≤ |hamiltonian γ G₁ σ|} := by
      refine measurableSet_le measurable_const (Continuous.measurable ?_)
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.abs
    have hmap_fst : ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).real
        (Prod.fst ⁻¹' {G₁ : DisorderSpace N P |
          (N : ℝ) * pSpinCovSeries γ 1 * β * ε ≤ |hamiltonian γ G₁ σ|}) =
        (stdGaussian (DisorderSpace N P)).real
          {G₁ : DisorderSpace N P |
            (N : ℝ) * pSpinCovSeries γ 1 * β * ε ≤ |hamiltonian γ G₁ σ|} := by
      rw [Measure.real_def, Measure.real_def, ← Measure.map_apply measurable_fst hmeas_G,
        Measure.map_fst_prod]
      simp
    have hconc : (stdGaussian (DisorderSpace N P)).real
        {G₁ : DisorderSpace N P |
          (N : ℝ) * pSpinCovSeries γ 1 * β * ε ≤ |hamiltonian γ G₁ σ|} ≤
        2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2) := by
      have hsub_int : {G₁ : DisorderSpace N P |
          (N : ℝ) * pSpinCovSeries γ 1 * β * ε ≤ |hamiltonian γ G₁ σ|} =
          {G₁ : DisorderSpace N P |
            (N : ℝ) * pSpinCovSeries γ 1 * β * ε ≤
              |hamiltonian γ G₁ σ - ∫ y, hamiltonian γ y σ ∂stdGaussian (DisorderSpace N P)|} := by
        have hint0 :
            ∫ y : DisorderSpace N P, hamiltonian γ y σ ∂stdGaussian (DisorderSpace N P) = 0 := by
          simp_rw [hamiltonian_eq_inner_spinFeature]
          exact integral_strongDual_stdGaussian (innerSL ℝ (spinFeature (P := P) γ σ))
        simp [hint0]
      rw [hsub_int]
      have hlip := lipschitzWith_hamiltonian hN hγ σ
      refine (ProbabilityTheory.measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hlip
        (by positivity : 0 ≤ (N : ℝ) * pSpinCovSeries γ 1 * β * ε)).trans_eq ?_
      congr 2
      have hξne : pSpinCovSeries γ 1 ≠ 0 := hγ.covSeries_one_pos.ne'
      have hKsq : (Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1)) ^ 2 = (N : ℝ) * pSpinCovSeries γ 1 :=
        Real.sq_sqrt (mul_nonneg hNpos.le hγ.covSeries_one_pos.le)
      change -(((N : ℝ) * pSpinCovSeries γ 1 * β * ε) ^ 2) /
          (2 * (Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1)) ^ 2) = _
      rw [hKsq]
      field_simp [hNpos.ne', hξne, hβ.ne']
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hmap_fst.le.trans hconc)
  calc (2 : ℝ)⁻¹ ^ N *
        ∑ σ : Fin N → Bool,
          ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).real
            {p : DisorderSpace N P × DisorderSpace N P |
              let G := β • spinFeature (P := P) γ σ + p.1
              (G, gaussianCorrInterp 0 G p.2, σ) ∈ E}
      ≤ (2 : ℝ)⁻¹ ^ N *
          ∑ _σ : Fin N → Bool, 2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by positivity)
    _ = 2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hcancel : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
        calc (2 : ℝ)⁻¹ ^ N *
              ((2 : ℝ) ^ N * (2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2)))
            = ((2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N) *
                (2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2)) := by ring
          _ = 2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2) := by
              rw [hcancel, one_mul]

/-- **Lemma 2.2 (`lem:typical`)**: for all $\beta \in (0, \beta_c)$ and $\varepsilon > 0$, there
exist $c = c(\beta, \varepsilon) > 0$ and $N_0 \ge 1$ such that for all $N \ge N_0$,
$\mathbb{E}\mu_{\beta, \mathbf{G}}(S_{\beta, \varepsilon}(\mathbf{G})) \ge 1 - e^{-c N}$. -/
theorem expected_gibbsMeasure_energyNearLevelSet_ge {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ0 : 0 < β) (hβ : β < criticalInvTemp P γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 - Real.exp (-c * (N : ℝ)) ≤
        ∫ G : DisorderSpace N P, (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)
          ∂stdGaussian (DisorderSpace N P) := by
  let E : (N : ℕ) → Set (TripleSpace N P) :=
    fun N ↦ {t : TripleSpace N P | t.2.2 ∉ energyNearLevelSet γ β ε t.1}
  have hE : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦ by
    have heq : E N = ⋃ σ : Fin N → Bool,
        ({t : TripleSpace N P | ε < |hamiltonian γ t.1 σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) - 1|}
          ∩ {t : TripleSpace N P | t.2.2 = σ}) := by
      ext t; simp [E]
    rw [heq]
    refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.inter ?_ ?_
    · refine measurableSet_lt measurable_const (Continuous.measurable ?_)
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (((((innerSL ℝ (spinFeature (P := P) γ σ)).continuous.comp continuous_fst).div_const
        ((N : ℝ) * pSpinCovSeries γ 1 * β)).sub continuous_const)).abs
    · exact (measurable_snd.comp measurable_snd) (MeasurableSet.singleton σ)
  set c₁ : ℝ := β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2
  have hc₁ : 0 < c₁ := by
    have := hγ.covSeries_one_pos
    positivity
  obtain ⟨c, hc, N₀, hN₀, hnull⟩ :=
    planted_to_null_exponential_bound hγ hβ0.le hβ 0 hE hc₁ (by norm_num : (0 : ℝ) ≤ 2) (N₀ := 1)
      fun N hN ↦ by
        have h1 : (2 : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
          linarith
        calc (plantedMeasure (N := N) (P := P) γ β 0).real (E N)
            ≤ 2 * Real.exp (-(N : ℝ) * β ^ 2 * pSpinCovSeries γ 1 * ε ^ 2 / 2) :=
              planted_energyNearLevelSet_compl_le hN hγ hβ0 hε
          _ = 2 * Real.exp (-c₁ * (N : ℝ)) := by congr 2; dsimp [c₁]; ring
          _ ≤ (2 * ((N + 1 : ℕ) : ℝ)) * Real.exp (-c₁ * (N : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  refine ⟨c, hc, N₀, hN₀, fun N hN ↦ ?_⟩
  let F : Set (DisorderSpace N P × (Fin N → Bool)) :=
    {p | p.2 ∉ energyNearLevelSet γ β ε p.1}
  have hF : MeasurableSet F := by
    have heq : F = ⋃ σ : Fin N → Bool,
        ({p : DisorderSpace N P × (Fin N → Bool) |
            ε < |hamiltonian γ p.1 σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) - 1|} ∩
          {p : DisorderSpace N P × (Fin N → Bool) | p.2 = σ}) := by
      ext ⟨G, τ⟩; simp [F]
    rw [heq]
    refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.inter ?_ ?_
    · refine measurableSet_lt measurable_const (Continuous.measurable ?_)
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (((((innerSL ℝ (spinFeature (P := P) γ σ)).continuous.comp continuous_fst).div_const
        ((N : ℝ) * pSpinCovSeries γ 1 * β)).sub continuous_const)).abs
    · exact measurable_snd (MeasurableSet.singleton σ)
  have hnull_eq := nullMeasure_real_fst_snd_snd γ β 0 F hF
  have hsub_compl : ∫ G : DisorderSpace N P,
        (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)ᶜ ∂stdGaussian (DisorderSpace N P) ≤
      Real.exp (-c * (N : ℝ)) := by
    have hset : ∀ G : DisorderSpace N P,
        {σ : Fin N → Bool | (G, σ) ∈ F} = (energyNearLevelSet γ β ε G)ᶜ := by
      intro G; ext σ; rfl
    simp_rw [hset] at hnull_eq
    rw [← hnull_eq]
    exact hnull N hN
  have hG_int : Integrable (fun G : DisorderSpace N P ↦
      (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G))
      (stdGaussian (DisorderSpace N P)) := by
    refine integrable_gibbsMeasure_real_pred γ β (energyNearLevelSet γ β ε) fun σ ↦ ?_
    simp_rw [mem_energyNearLevelSet_iff, hamiltonian_eq_inner_spinFeature]
    exact measurableSet_le (Continuous.measurable ((((innerSL ℝ
      (spinFeature (P := P) γ σ)).continuous.div_const
      ((N : ℝ) * pSpinCovSeries γ 1 * β)).sub continuous_const)).abs) measurable_const
  have hGc_int : Integrable (fun G : DisorderSpace N P ↦
      (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)ᶜ)
      (stdGaussian (DisorderSpace N P)) := by
    have heq : (fun G : DisorderSpace N P ↦
          (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)ᶜ) =
        fun G ↦ 1 - (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G) := by
      ext G
      have := probReal_add_probReal_compl (μ := gibbsMeasure γ β G)
        (s := energyNearLevelSet γ β ε G) MeasurableSet.of_discrete
      linarith
    rw [heq]
    exact (integrable_const (1 : ℝ)).sub hG_int
  have hadd_int : (∫ G : DisorderSpace N P,
        (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)
          ∂stdGaussian (DisorderSpace N P)) +
      (∫ G : DisorderSpace N P,
        (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G)ᶜ
          ∂stdGaussian (DisorderSpace N P)) = 1 := by
    rw [← integral_add hG_int hGc_int]
    simp_rw [probReal_add_probReal_compl (μ := _) MeasurableSet.of_discrete]
    simp
  linarith

/-- Equation (1.5) & Lemma 2.2 consequence: for all $\beta \in (0, \beta_c)$ and $\varepsilon > 0$,
there exist $c = c(\beta, \varepsilon) > 0$ and $N_0 \ge 1$ such that for all $N \ge N_0$,
$\mathbb{E}\mu_{\beta, \mathbf{G}}(S_{(1-\varepsilon)\beta}(\mathbf{G})) \ge 1 - e^{-c N}$. -/
theorem expected_gibbsMeasure_energySuperLevelSet_ge {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ0 : 0 < β) (hβ : β < criticalInvTemp P γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 - Real.exp (-c * (N : ℝ)) ≤
        ∫ G : DisorderSpace N P, (gibbsMeasure γ β G).real (energySuperLevelSet γ ((1 - ε) * β) G)
          ∂stdGaussian (DisorderSpace N P) := by
  obtain ⟨c, hc, N₀, hN₀, hnear⟩ := expected_gibbsMeasure_energyNearLevelSet_ge hγ hβ0 hβ hε
  refine ⟨c, hc, N₀, hN₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀.trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsub (G : DisorderSpace N P) :
      energyNearLevelSet γ β ε G ⊆ energySuperLevelSet γ ((1 - ε) * β) G := by
    intro σ hσ
    rw [mem_energyNearLevelSet_iff] at hσ
    rw [mem_energySuperLevelSet_iff]
    have hden_pos : 0 < (N : ℝ) * pSpinCovSeries γ 1 * β :=
      mul_pos (mul_pos hNpos hγ.covSeries_one_pos) hβ0
    have h1 := (abs_le.mp hσ).1
    have hmul : (1 - ε) * ((N : ℝ) * pSpinCovSeries γ 1 * β) ≤ hamiltonian γ G σ := by
      have h2 : 1 - ε ≤ hamiltonian γ G σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) := by linarith
      exact (le_div_iff₀ hden_pos).mp h2
    linarith
  have hmono : ∀ G : DisorderSpace N P,
      (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G) ≤
        (gibbsMeasure γ β G).real (energySuperLevelSet γ ((1 - ε) * β) G) :=
    fun G ↦ measureReal_mono (hsub G) (measure_ne_top _ _)
  have hG_int : Integrable (fun G : DisorderSpace N P ↦
      (gibbsMeasure γ β G).real (energyNearLevelSet γ β ε G))
      (stdGaussian (DisorderSpace N P)) := by
    refine integrable_gibbsMeasure_real_pred γ β (energyNearLevelSet γ β ε) fun σ ↦ ?_
    simp_rw [mem_energyNearLevelSet_iff, hamiltonian_eq_inner_spinFeature]
    exact measurableSet_le (Continuous.measurable ((((innerSL ℝ
      (spinFeature (P := P) γ σ)).continuous.div_const
      ((N : ℝ) * pSpinCovSeries γ 1 * β)).sub continuous_const)).abs) measurable_const
  have hG_int2 : Integrable (fun G : DisorderSpace N P ↦
      (gibbsMeasure γ β G).real (energySuperLevelSet γ ((1 - ε) * β) G))
      (stdGaussian (DisorderSpace N P)) := by
    refine integrable_gibbsMeasure_real_pred γ β (energySuperLevelSet γ ((1 - ε) * β)) fun σ ↦ ?_
    simp_rw [mem_energySuperLevelSet_iff, hamiltonian_eq_inner_spinFeature]
    exact measurableSet_le measurable_const
      (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable
  exact (hnear N hN).trans (integral_mono hG_int hG_int2 hmono)

end Papers.arxiv_2412_03511
