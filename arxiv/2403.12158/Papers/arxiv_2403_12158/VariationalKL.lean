module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samyajoy Pal, Christian Heumann,
   "Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models",
   arXiv:2403.12158 (v1), https://arxiv.org/abs/2403.12158. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2403_12158.MixtureEstimation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Variational KL Divergence Approximation for Dirichlet Mixture Models (`arXiv:2403.12158v1`)

Formalization of Section 2.3 (Theorem 1, Proposition 1, and remarks on self-similarity,
non-positivity, and self-identification) of Samyajoy Pal and Christian Heumann,
*"Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models"*
(`arXiv:2403.12158v1`, 2024).

## Main declarations

* Theorem 1 (closed-form Dirichlet KL divergence; `main.tex:127-165`):
  `Papers.arxiv_2403_12158.klDiv_dirichletMixture_single`,
  `Papers.arxiv_2403_12158.toReal_klDiv_dirichletMixture_single`
  (bridging `dirichletMixtureMeasure` at `StdSimplex.single` with
  `InformationTheory.klDiv_dirichletMeasure` and `InformationTheory.toReal_klDiv_dirichletMeasure`).
* Proposition 1 (variational KL lower bound and optimal parameters; `main.tex:168-217`):
  `Papers.arxiv_2403_12158.toReal_klDiv_dmm_eq_sub_crossLogLikelihood`,
  `Papers.arxiv_2403_12158.variationalLowerBound_le_crossLogLikelihood`,
  `Papers.arxiv_2403_12158.variationalLowerBound_eq_sum_sub_kl`,
  `Papers.arxiv_2403_12158.variationalLowerBound_optimalPhi_eq`,
  `Papers.arxiv_2403_12158.variationalLowerBound_le_optimalPhi`,
  `Papers.arxiv_2403_12158.variationalLowerBound_eq_optimalPhi_iff`,
  `Papers.arxiv_2403_12158.variationalKLDMM_eq_optimal_diff`.
* Section 2.3 remarks, errata witnesses, and Case-2 refutation (`main.tex:199, 218`):
  `Papers.arxiv_2403_12158.optimalPhi_pi_denom_not_normalized` (counterexample to `main.tex:199`
  denominator typo),
  `Papers.arxiv_2403_12158.variationalKLDMM_self` (self-similarity),
  `Papers.arxiv_2403_12158.variationalKLDMM_not_nonneg` (failure of positivity),
  `Papers.arxiv_2403_12158.variationalKLDMM_pos_witness` (positivity witness),
  `Papers.arxiv_2403_12158.variationalKLDMM_not_self_identifying` (formal refutation of the
  self-identification claim at `main.tex:218` under all standing DMM hypotheses),
  `Papers.arxiv_2403_12158.variationalKLDMM_non_vacuity` (joint non-vacuity witness).

## Source correspondence

* `main.tex` (`arXiv:2403.12158v1`), Section 2.3:
  - Theorem 1 (`main.tex:127-165`): `InformationTheory.klDiv_dirichletMeasure`,
    `InformationTheory.toReal_klDiv_dirichletMeasure`, `toReal_klDiv_dirichletMixture_single`.
  - Eq. `(kl_loglike)` (`main.tex:184`): `toReal_klDiv_dmm_eq_sub_crossLogLikelihood`.
  - Jensen bound (`main.tex:190-195`): `variationalLowerBound_le_crossLogLikelihood`.
  - Optimal variational parameters (`main.tex:196-210`): `variationalLowerBound_eq_sum_sub_kl`,
    `variationalLowerBound_optimalPhi_eq`, `variationalLowerBound_le_optimalPhi`,
    `variationalLowerBound_eq_optimalPhi_iff`.
  - Proposition 1 formula (`main.tex:176-178, 211-216`): `variationalKLDMM_eq_optimal_diff`.
  - Remarks (`main.tex:218`): `variationalKLDMM_self`, `variationalKLDMM_not_nonneg`,
    `variationalKLDMM_not_self_identifying`.

## Formalization Notes

* In `main.tex:199`, the denominator of `φ̂_{b|a}` writes `π_{b'}` instead of `ω_{b'}`, which fails
  to sum to `1` (`optimalPhi_pi_denom_not_normalized`); `optimalPhi` uses `ω_{b'}`.
* In `main.tex:218`, the claim that `D_variational(f ‖ g)` satisfies the self-identification
  property (`D_variational(f ‖ g) = 0 ↔ f = g`) is false: `variationalKLDMM_not_self_identifying`
  constructs distinct 2-component, 2-dimensional positive-parameter DMMs with strictly positive
  weights in `(0, 1)` for which `variationalKLDMM f g = 0`.

See `README.md#formalization-notes` for full details.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_12158

section SharedHelpers

private lemma integrable_sum_fun {κ X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset κ) (f : κ → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_fun {κ X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset κ) (f : κ → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_fun s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_dirichletChartPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i₀ : ι) :
    ∫ x : {i // i ≠ i₀} → ℝ, TauCeti.Probability.dirichletChartPDFReal a i₀ x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x)
      (TauCeti.Probability.measurable_dirichletChartPDFReal a i₀).aestronglyMeasurable]
  have hcongr : (fun x ↦ ENNReal.ofReal (TauCeti.Probability.dirichletChartPDFReal a i₀ x)) =
      TauCeti.Probability.dirichletChartPDF a i₀ :=
    funext fun x ↦ (TauCeti.Probability.dirichletChartPDF_eq_ofReal a i₀ x).symm
  rw [hcongr, TauCeti.Probability.lintegral_dirichletChartPDF_eq_one ha i₀, ENNReal.toReal_one]

private lemma dmmZ_pos {B ι : Type*} [Fintype B] [Fintype ι]
    (aVec : ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) :
    0 < ∑ b : B, (ω.weights b : ℝ) * Real.exp (-dirichletKL aVec (β b)) := by
  obtain ⟨b₀, hb₀⟩ := ω.support_weights_nonempty
  have hb₀_pos : 0 < (ω.weights b₀ : ℝ) := Finsupp.mem_support_iff.mp hb₀ |>.bot_lt
  exact Finset.sum_pos' (fun b _ ↦ mul_nonneg (ω.weights b).coe_nonneg (Real.exp_pos _).le)
    ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀_pos (Real.exp_pos _)⟩

private lemma discreteKLDiv_eq_zero_iff_of_simplex {B : Type*} [Fintype B]
    (p q : StdSimplex ℝ≥0 B)
    (hsupp : ∀ b : B, (q.weights b : ℝ) = 0 → (p.weights b : ℝ) = 0) :
    discreteKLDiv (fun b ↦ (p.weights b : ℝ)) (fun b ↦ (q.weights b : ℝ)) = 0 ↔
      p = q := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ by subst heq; exact discreteKLDiv_self _⟩
  let d : B → ℝ := fun b ↦
    (p.weights b : ℝ) * Real.log ((p.weights b : ℝ) / (q.weights b : ℝ)) -
      ((p.weights b : ℝ) - (q.weights b : ℝ))
  have hd_nn : ∀ b : B, 0 ≤ d b := fun b ↦ by
    dsimp only [d]
    by_cases hp0 : (p.weights b : ℝ) = 0
    · simp [hp0]
    · have hp_pos : 0 < (p.weights b : ℝ) :=
        lt_of_le_of_ne (p.weights b).coe_nonneg (Ne.symm hp0)
      have hq_pos : 0 < (q.weights b : ℝ) :=
        lt_of_le_of_ne (q.weights b).coe_nonneg fun hq0 ↦ hp0 (hsupp b hq0.symm)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [show Real.log ((q.weights b : ℝ) / (p.weights b : ℝ)) =
          -Real.log ((p.weights b : ℝ) / (q.weights b : ℝ)) by
        rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : (p.weights b : ℝ) * ((q.weights b : ℝ) / (p.weights b : ℝ) - 1) =
          (q.weights b : ℝ) - (p.weights b : ℝ) := by field_simp [hp_pos.ne']
      linarith
  have hd_sum : ∑ b : B, d b = 0 := by
    simp_rw [d]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum]
    have hp1 : ∑ b : B, (p.weights b : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    have hq1 : ∑ b : B, (q.weights b : ℝ) = 1 := by exact_mod_cast q.total_of_fintype
    linarith
  have hd_zero := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hd_nn b).mp hd_sum
  refine StdSimplex.ext (Finsupp.ext fun b ↦ NNReal.coe_injective ?_)
  have hdb : d b = 0 := hd_zero b (Finset.mem_univ b)
  dsimp only [d] at hdb
  by_cases hp0 : (p.weights b : ℝ) = 0
  · simp only [hp0, zero_mul, zero_sub, neg_neg] at hdb
    exact hp0.trans hdb.symm
  · have hp_pos : 0 < (p.weights b : ℝ) := lt_of_le_of_ne (p.weights b).coe_nonneg (Ne.symm hp0)
    have hq_pos : 0 < (q.weights b : ℝ) :=
      lt_of_le_of_ne (q.weights b).coe_nonneg fun hq0 ↦ hp0 (hsupp b hq0.symm)
    let r : ℝ := (q.weights b : ℝ) / (p.weights b : ℝ)
    have hr_pos : 0 < r := div_pos hq_pos hp_pos
    have hlog_eq : Real.log r = r - 1 := by
      have h1 : (p.weights b : ℝ) *
          (Real.log ((p.weights b : ℝ) / (q.weights b : ℝ)) -
            (1 - (q.weights b : ℝ) / (p.weights b : ℝ))) = 0 := by
        have : (p.weights b : ℝ) * (1 - (q.weights b : ℝ) / (p.weights b : ℝ)) =
            (p.weights b : ℝ) - (q.weights b : ℝ) := by field_simp [hp_pos.ne']
        linarith
      have h2 := (mul_eq_zero.mp h1).resolve_left hp_pos.ne'
      have h3 : Real.log r = -Real.log ((p.weights b : ℝ) / (q.weights b : ℝ)) := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']
        ring
      linarith
    have hr1 : r = 1 := by
      by_contra hne1
      have hlog_ne : Real.log r ≠ 0 := fun hl ↦ hne1 (by
        calc r = Real.exp (Real.log r) := (Real.exp_log hr_pos).symm
          _ = Real.exp 0 := by rw [hl]
          _ = 1 := Real.exp_zero)
      have hstrict := Real.add_one_lt_exp hlog_ne
      rw [Real.exp_log hr_pos] at hstrict
      linarith
    exact ((div_eq_one_iff_eq hp_pos.ne').mp hr1).symm

private lemma optimalPhi_supp {A B ι : Type*} [Fintype B] [Fintype ι]
    (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) :
    ∀ a b, 0 < ((optimalPhi α ω β a).weights b : ℝ) → 0 < (ω.weights b : ℝ) := by
  intro a b hpos
  rw [optimalPhi_weights_apply] at hpos
  by_contra hle
  push Not at hle
  have hω0 : (ω.weights b : ℝ) = 0 := le_antisymm hle (ω.weights b).coe_nonneg
  simp [hω0] at hpos

end SharedHelpers

section Theorem1Bridge

variable {ι : Type*} [Fintype ι]

/-- **Theorem 1 (`main.tex:127-138`)**: Closed-form `ℝ≥0∞`-valued KL divergence for
single-component `dirichletMixtureMeasure` distributions, bridging `dirichletMixtureMeasure`
at `StdSimplex.single` with `InformationTheory.klDiv_dirichletMeasure`. -/
theorem klDiv_dirichletMixture_single [Nonempty ι] {A B : Type*} [Fintype A] [Fintype B]
    (a₀ : A) (b₀ : B) (α : A → ι → ℝ) (β : B → ι → ℝ)
    (hα : ∀ i, 0 < α a₀ i) (hβ : ∀ i, 0 < β b₀ i) :
    klDiv (dirichletMixtureMeasure (StdSimplex.single a₀) α)
        (dirichletMixtureMeasure (StdSimplex.single b₀) β) =
      ENNReal.ofReal (dirichletKL (α a₀) (β b₀)) := by
  classical
  have hsingle₁ : dirichletMixtureMeasure (StdSimplex.single a₀) α =
      TauCeti.Probability.dirichletMeasure (α a₀) := by
    rw [dirichletMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def,
      Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [StdSimplex.single, ha])
        (fun h ↦ absurd (Finset.mem_univ a₀) h)]
    simp [StdSimplex.single]
  have hsingle₂ : dirichletMixtureMeasure (StdSimplex.single b₀) β =
      TauCeti.Probability.dirichletMeasure (β b₀) := by
    rw [dirichletMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def,
      Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [StdSimplex.single, hb])
        (fun h ↦ absurd (Finset.mem_univ b₀) h)]
    simp [StdSimplex.single]
  rw [hsingle₁, hsingle₂]
  exact klDiv_dirichletMeasure hα hβ

/-- **Theorem 1 closed-form expansion (`main.tex:137`)**: real-valued KL divergence between
single-component `dirichletMixtureMeasure` distributions in terms of `Real.Gamma` and
`Real.digamma`. -/
theorem toReal_klDiv_dirichletMixture_single [Nonempty ι] {A B : Type*} [Fintype A] [Fintype B]
    (a₀ : A) (b₀ : B) (α : A → ι → ℝ) (β : B → ι → ℝ)
    (hα : ∀ i, 0 < α a₀ i) (hβ : ∀ i, 0 < β b₀ i) :
    (klDiv (dirichletMixtureMeasure (StdSimplex.single a₀) α)
        (dirichletMixtureMeasure (StdSimplex.single b₀) β)).toReal =
      Real.log (Real.Gamma (∑ i, α a₀ i) / Real.Gamma (∑ i, β b₀ i)) +
        (∑ i, Real.log (Real.Gamma (β b₀ i) / Real.Gamma (α a₀ i))) +
        ∑ i, (α a₀ i - β b₀ i) * (Real.digamma (α a₀ i) - Real.digamma (∑ j, α a₀ j)) := by
  rw [klDiv_dirichletMixture_single a₀ b₀ α β hα hβ,
    ENNReal.toReal_ofReal (dirichletKL_nonneg hα hβ), dirichletKL_def]

end Theorem1Bridge

section Proposition1Variational

variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

/-- **Log-likelihood decomposition (`main.tex:184`)**:
`D(f ‖ g) = L_f(f) - L_f(g)` for any two positive-parameter Dirichlet Mixture Models. -/
theorem toReal_klDiv_dmm_eq_sub_crossLogLikelihood
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal =
      dmmCrossLogLikelihood pi α pi α i₀ - dmmCrossLogLikelihood pi α ω β i₀ := by
  rw [toReal_klDiv_dmm_eq_chart_integral pi hα ω hβ i₀, dmmCrossLogLikelihood_def,
    dmmCrossLogLikelihood_def, ← integral_sub
      (integrable_dmmChartPDFReal_mul_log_other pi hα pi hα i₀)
      (integrable_dmmChartPDFReal_mul_log_other pi hα ω hβ i₀)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · have hf : 0 < dmmChartPDFReal pi α i₀ x := dmmChartPDFReal_pos_of_mem pi hα i₀ hx
    have hg : 0 < dmmChartPDFReal ω β i₀ x := dmmChartPDFReal_pos_of_mem ω hβ i₀ hx
    dsimp only
    rw [Real.log_div hf.ne' hg.ne']
    ring
  · dsimp only
    rw [dmmChartPDFReal_of_notMem pi α i₀ hx, zero_mul, zero_mul, zero_mul, sub_zero]

private lemma integrable_dirichletChartPDFReal_mul_log_dmm
    {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    Integrable (fun x : {i // i ≠ i₀} → ℝ ↦
      TauCeti.Probability.dirichletChartPDFReal a i₀ x * Real.log (dmmChartPDFReal ω β i₀ x))
      volume := by
  have hint := integrable_dmmChartPDFReal_mul_log_other
    (StdSimplex.single (0 : Fin 1)) (fun _ ↦ ha) ω hβ i₀
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [dmmChartPDFReal_apply, Fin.sum_univ_one]
  simp [StdSimplex.single]

private lemma integrable_variational_term
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (i₀ : ι)
    {w φval : ℝ} (hw : 0 < w) (hφ : 0 < φval) :
    Integrable (fun x : {i // i ≠ i₀} → ℝ ↦
      TauCeti.Probability.dirichletChartPDFReal a i₀ x *
        Real.log (w * TauCeti.Probability.dirichletChartPDFReal b i₀ x / φval)) volume := by
  have h1 : Integrable (fun x : {i // i ≠ i₀} → ℝ ↦
      Real.log (w / φval) * TauCeti.Probability.dirichletChartPDFReal a i₀ x) volume :=
    (TauCeti.Probability.integrable_dirichletChartPDFReal ha i₀).const_mul _
  have h2 := integrable_dirichletChartPDFReal_mul_log_other ha hb i₀
  refine (h1.add h2).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · have hg : 0 < TauCeti.Probability.dirichletChartPDFReal b i₀ x :=
      dirichletChartPDFReal_pos_of_mem hb i₀ hx
    rw [mul_div_right_comm, Real.log_mul (div_pos hw hφ).ne' hg.ne']
    ring
  · rw [TauCeti.Probability.dirichletChartPDFReal_of_notMem a hx, zero_mul, mul_zero, zero_mul,
      add_zero]

/-- **Jensen variational lower bound (`main.tex:193`)**:
`𝓛_f(g, φ) ≤ L_f(g)` for any variational parameters `φ : A → StdSimplex ℝ≥0 B` supported on
positive-weight components of `g`. -/
theorem variationalLowerBound_le_crossLogLikelihood
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i)
    (φ : A → StdSimplex ℝ≥0 B) (hsupp : ∀ a b, 0 < ((φ a).weights b : ℝ) → 0 < (ω.weights b : ℝ))
    (i₀ : ι) :
    variationalLowerBound pi α ω β φ i₀ ≤ dmmCrossLogLikelihood pi α ω β i₀ := by
  have hcross_eq : dmmCrossLogLikelihood pi α ω β i₀ =
      ∑ a : A, (pi.weights a : ℝ) * ∫ x : {i // i ≠ i₀} → ℝ,
        TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
          Real.log (dmmChartPDFReal ω β i₀ x) := by
    rw [dmmCrossLogLikelihood_def]
    have hsum_fn : (fun x : {i // i ≠ i₀} → ℝ ↦
        dmmChartPDFReal pi α i₀ x * Real.log (dmmChartPDFReal ω β i₀ x)) =
        fun x ↦ ∑ a : A, (pi.weights a : ℝ) *
          (TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
            Real.log (dmmChartPDFReal ω β i₀ x)) := by
      ext x
      rw [dmmChartPDFReal_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hsum_fn, integral_sum_fun Finset.univ _ fun a _ ↦
      (integrable_dirichletChartPDFReal_mul_log_dmm (hα a) ω hβ i₀).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
  rw [variationalLowerBound_def, hcross_eq]
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (pi.weights a).coe_nonneg
  let term : B → ({i // i ≠ i₀} → ℝ) → ℝ := fun b x ↦
    ((φ a).weights b : ℝ) *
      (TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
        Real.log ((ω.weights b : ℝ) *
          TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ)))
  have hterm_int : ∀ b : B, Integrable (term b) volume := fun b ↦ by
    dsimp only [term]
    by_cases hφ0 : ((φ a).weights b : ℝ) = 0
    · simp [hφ0]
    · have hφ_pos : 0 < ((φ a).weights b : ℝ) :=
        lt_of_le_of_ne ((φ a).weights b).coe_nonneg (Ne.symm hφ0)
      exact (integrable_variational_term (hα a) (hβ b) i₀ (hsupp a b hφ_pos) hφ_pos).const_mul _
  have hswap : (∑ b : B, ((φ a).weights b : ℝ) * ∫ x,
      TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
        Real.log ((ω.weights b : ℝ) *
          TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ))) =
      ∫ x, ∑ b : B, term b x := by
    rw [integral_sum_fun Finset.univ term fun b _ ↦ hterm_int b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [term]
    rw [integral_const_mul]
  rw [hswap]
  refine integral_mono (integrable_sum_fun Finset.univ term fun b _ ↦ hterm_int b)
    (integrable_dirichletChartPDFReal_mul_log_dmm (hα a) ω hβ i₀) fun x ↦ ?_
  dsimp only
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · let G : ℝ := dmmChartPDFReal ω β i₀ x
    have hG_pos : 0 < G := dmmChartPDFReal_pos_of_mem ω hβ i₀ hx
    have hpt : ∑ b : B, ((φ a).weights b : ℝ) *
        Real.log ((ω.weights b : ℝ) *
          TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ)) ≤
        Real.log G := by
      have hterm_le : ∀ b : B,
          ((φ a).weights b : ℝ) * Real.log ((ω.weights b : ℝ) *
            TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ)) -
            ((φ a).weights b : ℝ) * Real.log G ≤
          (ω.weights b : ℝ) * TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / G -
            ((φ a).weights b : ℝ) := fun b ↦ by
        by_cases hφ0 : ((φ a).weights b : ℝ) = 0
        · simp only [hφ0, zero_mul, sub_zero]
          exact div_nonneg (mul_nonneg (ω.weights b).coe_nonneg
            (TauCeti.Probability.dirichletChartPDFReal_nonneg (hβ b) i₀ x)) hG_pos.le
        · have hφ_pos : 0 < ((φ a).weights b : ℝ) :=
            lt_of_le_of_ne ((φ a).weights b).coe_nonneg (Ne.symm hφ0)
          have hω_pos : 0 < (ω.weights b : ℝ) := hsupp a b hφ_pos
          have hg_pos : 0 < TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x :=
            dirichletChartPDFReal_pos_of_mem (hβ b) i₀ hx
          let q : ℝ := (ω.weights b : ℝ) *
            TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ)
          have hq_pos : 0 < q := div_pos (mul_pos hω_pos hg_pos) hφ_pos
          have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hG_pos)
          rw [Real.log_div hq_pos.ne' hG_pos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hφ_pos.le
          have hrhs : ((φ a).weights b : ℝ) * (q / G - 1) =
              (ω.weights b : ℝ) * TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / G -
                ((φ a).weights b : ℝ) := by
            dsimp only [q]
            field_simp [hφ_pos.ne', hG_pos.ne']
          linarith
      have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hterm_le b
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
        at hsum
      have hφ1 : ∑ b : B, ((φ a).weights b : ℝ) = 1 := by
        exact_mod_cast (φ a).total_of_fintype
      have hG_sum : ∑ b : B, (ω.weights b : ℝ) *
          TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x = G :=
        (dmmChartPDFReal_apply ω β i₀ x).symm
      rw [hφ1, one_mul, hG_sum, div_self hG_pos.ne', sub_self] at hsum
      linarith
    have hmul_pt := mul_le_mul_of_nonneg_left hpt
      (TauCeti.Probability.dirichletChartPDFReal_nonneg (hα a) i₀ x)
    refine le_of_eq_of_le ?_ hmul_pt
    simp_rw [term, ← mul_assoc, mul_comm ((φ a).weights _ : ℝ) _, mul_assoc, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  · simp [term, TauCeti.Probability.dirichletChartPDFReal_of_notMem (α a) hx]

/-- **Exact variational-gap identity (`main.tex:196-210`)**:
`𝓛_f(g, φ) = ∑_a π_a (-h(f_a) + log Z_a) - ∑_a π_a D(φ_{·|a} ‖ φ̂_{·|a})`. -/
theorem variationalLowerBound_eq_sum_sub_kl
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i)
    (φ : A → StdSimplex ℝ≥0 B) (hsupp : ∀ a b, 0 < ((φ a).weights b : ℝ) → 0 < (ω.weights b : ℝ))
    (i₀ : ι) :
    variationalLowerBound pi α ω β φ i₀ =
      (∑ a : A, (pi.weights a : ℝ) *
        (-dirichletDiffEntropy (α a) +
          Real.log (∑ b : B, (ω.weights b : ℝ) * Real.exp (-dirichletKL (α a) (β b))))) -
        ∑ a : A, (pi.weights a : ℝ) *
          discreteKLDiv (fun b ↦ ((φ a).weights b : ℝ))
            (fun b ↦ ((optimalPhi α ω β a).weights b : ℝ)) := by
  rw [variationalLowerBound_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let Z : ℝ := ∑ b : B, (ω.weights b : ℝ) * Real.exp (-dirichletKL (α a) (β b))
  have hZ_pos : 0 < Z := dmmZ_pos (α a) ω β
  have hφ1 : ∑ b : B, ((φ a).weights b : ℝ) = 1 := by exact_mod_cast (φ a).total_of_fintype
  have hterm : ∀ b : B,
      ((φ a).weights b : ℝ) *
        ∫ x : {i // i ≠ i₀} → ℝ,
          TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
            Real.log ((ω.weights b : ℝ) *
              TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ)) =
      ((φ a).weights b : ℝ) * (-dirichletDiffEntropy (α a) + Real.log Z) -
        ((φ a).weights b : ℝ) *
          Real.log (((φ a).weights b : ℝ) / ((optimalPhi α ω β a).weights b : ℝ)) := fun b ↦ by
    by_cases hφ0 : ((φ a).weights b : ℝ) = 0
    · simp [hφ0]
    · have hφ_pos : 0 < ((φ a).weights b : ℝ) :=
        lt_of_le_of_ne ((φ a).weights b).coe_nonneg (Ne.symm hφ0)
      have hω_pos : 0 < (ω.weights b : ℝ) := hsupp a b hφ_pos
      have hsplit_fn : (fun x : {i // i ≠ i₀} → ℝ ↦
          TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
            Real.log ((ω.weights b : ℝ) *
              TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ))) =
          fun x ↦ Real.log ((ω.weights b : ℝ) / ((φ a).weights b : ℝ)) *
            TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x +
            TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
              Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x) := by
        ext x
        by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
        · have hg : 0 < TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x :=
            dirichletChartPDFReal_pos_of_mem (hβ b) i₀ hx
          rw [mul_div_right_comm, Real.log_mul (div_pos hω_pos hφ_pos).ne' hg.ne']
          ring
        · rw [TauCeti.Probability.dirichletChartPDFReal_of_notMem (α a) hx, zero_mul, mul_zero,
            zero_mul, add_zero]
      have hint_eq : (∫ x : {i // i ≠ i₀} → ℝ,
          TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
            Real.log ((ω.weights b : ℝ) *
              TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ))) =
          Real.log ((ω.weights b : ℝ) / ((φ a).weights b : ℝ)) +
            (-dirichletDiffEntropy (α a) - dirichletKL (α a) (β b)) := by
        rw [hsplit_fn, integral_add
          ((TauCeti.Probability.integrable_dirichletChartPDFReal (hα a) i₀).const_mul _)
          (integrable_dirichletChartPDFReal_mul_log_other (hα a) (hβ b) i₀),
          integral_const_mul, integral_dirichletChartPDFReal (hα a) i₀, mul_one,
          integral_dirichletChartPDFReal_mul_log_other (hα a) (hβ b) i₀]
      have hω_pos_nn : 0 < ω.weights b := by exact_mod_cast hω_pos
      have _ : 0 < ((optimalPhi α ω β a).weights b : ℝ) := optimalPhi_pos α ω β hω_pos_nn
      have hlog_ratio : Real.log (((φ a).weights b : ℝ) / ((optimalPhi α ω β a).weights b : ℝ)) =
          Real.log Z - Real.log ((ω.weights b : ℝ) / ((φ a).weights b : ℝ)) +
            dirichletKL (α a) (β b) := by
        have hopt := optimalPhi_weights_apply α ω β a b
        have hZ_eq : (∑ b' : B, (ω.weights b' : ℝ) * Real.exp (-dirichletKL (α a) (β b'))) = Z :=
          rfl
        rw [hZ_eq] at hopt
        have hratio : ((φ a).weights b : ℝ) / ((optimalPhi α ω β a).weights b : ℝ) =
            (Z * ((φ a).weights b : ℝ) / (ω.weights b : ℝ)) *
              Real.exp (dirichletKL (α a) (β b)) := by
          rw [hopt, Real.exp_neg]
          field_simp [hω_pos.ne', hZ_pos.ne']
        have hz_fac_pos : 0 < Z * ((φ a).weights b : ℝ) / (ω.weights b : ℝ) :=
          div_pos (mul_pos hZ_pos hφ_pos) hω_pos
        rw [hratio, Real.log_mul hz_fac_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
          mul_div_assoc, Real.log_mul hZ_pos.ne' (div_pos hφ_pos hω_pos).ne',
          ← inv_div (ω.weights b : ℝ) ((φ a).weights b : ℝ), Real.log_inv]
        ring
      rw [hint_eq]
      linear_combination ((φ a).weights b : ℝ) * hlog_ratio
  calc (pi.weights a : ℝ) * ∑ b : B, ((φ a).weights b : ℝ) *
          ∫ x : {i // i ≠ i₀} → ℝ,
            TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
              Real.log ((ω.weights b : ℝ) *
                TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ))
      = (pi.weights a : ℝ) * ∑ b : B,
          (((φ a).weights b : ℝ) * (-dirichletDiffEntropy (α a) + Real.log Z) -
            ((φ a).weights b : ℝ) *
              Real.log (((φ a).weights b : ℝ) / ((optimalPhi α ω β a).weights b : ℝ))) := by
        congr 1
        exact Finset.sum_congr rfl fun b _ ↦ hterm b
    _ = (pi.weights a : ℝ) * (-dirichletDiffEntropy (α a) + Real.log Z) -
          (pi.weights a : ℝ) *
            discreteKLDiv (fun b ↦ ((φ a).weights b : ℝ))
              (fun b ↦ ((optimalPhi α ω β a).weights b : ℝ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hφ1, one_mul,
          ← discreteKLDiv_eq_sum]
        ring

/-- Closed-form evaluation of `variationalLowerBound` at the optimal parameters
`optimalPhi α ω β`. -/
theorem variationalLowerBound_optimalPhi_eq
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    variationalLowerBound pi α ω β (optimalPhi α ω β) i₀ =
      ∑ a : A, (pi.weights a : ℝ) *
        (-dirichletDiffEntropy (α a) +
          Real.log (∑ b : B, (ω.weights b : ℝ) * Real.exp (-dirichletKL (α a) (β b)))) := by
  rw [variationalLowerBound_eq_sum_sub_kl pi hα ω hβ (optimalPhi α ω β)
    (optimalPhi_supp α ω β) i₀]
  simp [discreteKLDiv_self]

/-- **Optimality of `optimalPhi` (`main.tex:196-200`)**: `optimalPhi α ω β` maximizes the
variational lower bound `𝓛_f(g, φ)` among all variational parameters `φ` supported on positive
components of `g`. -/
theorem variationalLowerBound_le_optimalPhi
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i)
    (φ : A → StdSimplex ℝ≥0 B) (hsupp : ∀ a b, 0 < ((φ a).weights b : ℝ) → 0 < (ω.weights b : ℝ))
    (i₀ : ι) :
    variationalLowerBound pi α ω β φ i₀ ≤
      variationalLowerBound pi α ω β (optimalPhi α ω β) i₀ := by
  rw [variationalLowerBound_eq_sum_sub_kl pi hα ω hβ φ hsupp i₀,
    variationalLowerBound_optimalPhi_eq pi hα ω hβ i₀]
  refine sub_le_self _ (Finset.sum_nonneg fun a _ ↦ mul_nonneg (pi.weights a).coe_nonneg ?_)
  refine discreteKLDiv_nonneg
    (fun b ↦ ((φ a).weights b).coe_nonneg)
    (fun b ↦ ((optimalPhi α ω β a).weights b).coe_nonneg)
    (by exact_mod_cast (φ a).total_of_fintype)
    (by exact_mod_cast (optimalPhi α ω β a).total_of_fintype)
    (fun b hopt0 ↦ ?_)
  by_contra hφ0
  have hφ_pos : 0 < ((φ a).weights b : ℝ) :=
    lt_of_le_of_ne ((φ a).weights b).coe_nonneg (Ne.symm hφ0)
  have hω_pos : 0 < ω.weights b := by exact_mod_cast hsupp a b hφ_pos
  exact (optimalPhi_pos α ω β hω_pos).ne' hopt0

/-- **Uniqueness of the optimal variational parameter (`main.tex:196-200`)**: equality holds in
`variationalLowerBound_le_optimalPhi` if and only if `φ a = optimalPhi α ω β a` for every
positive-weight component `a` of `f`. -/
theorem variationalLowerBound_eq_optimalPhi_iff
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i)
    (φ : A → StdSimplex ℝ≥0 B) (hsupp : ∀ a b, 0 < ((φ a).weights b : ℝ) → 0 < (ω.weights b : ℝ))
    (i₀ : ι) :
    variationalLowerBound pi α ω β φ i₀ =
        variationalLowerBound pi α ω β (optimalPhi α ω β) i₀ ↔
      ∀ a : A, 0 < (pi.weights a : ℝ) → φ a = optimalPhi α ω β a := by
  rw [variationalLowerBound_eq_sum_sub_kl pi hα ω hβ φ hsupp i₀,
    variationalLowerBound_optimalPhi_eq pi hα ω hβ i₀, sub_eq_self]
  have hopt_supp : ∀ a b, ((optimalPhi α ω β a).weights b : ℝ) = 0 →
      ((φ a).weights b : ℝ) = 0 := fun a b hopt0 ↦ by
    by_contra hφ0
    have hφ_pos : 0 < ((φ a).weights b : ℝ) :=
      lt_of_le_of_ne ((φ a).weights b).coe_nonneg (Ne.symm hφ0)
    have hω_pos : 0 < ω.weights b := by exact_mod_cast hsupp a b hφ_pos
    exact (optimalPhi_pos α ω β hω_pos).ne' hopt0
  have hterm_nn : ∀ a : A, 0 ≤ (pi.weights a : ℝ) *
      discreteKLDiv (fun b ↦ ((φ a).weights b : ℝ))
        (fun b ↦ ((optimalPhi α ω β a).weights b : ℝ)) := fun a ↦
    mul_nonneg (pi.weights a).coe_nonneg (discreteKLDiv_nonneg
      (fun b ↦ ((φ a).weights b).coe_nonneg)
      (fun b ↦ ((optimalPhi α ω β a).weights b).coe_nonneg)
      (by exact_mod_cast (φ a).total_of_fintype)
      (by exact_mod_cast (optimalPhi α ω β a).total_of_fintype)
      (hopt_supp a))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hterm_nn a]
  refine ⟨fun h a ha ↦ ?_, fun h a _ ↦ ?_⟩
  · have ha0 := (mul_eq_zero.mp (h a (Finset.mem_univ a))).resolve_left ha.ne'
    exact (discreteKLDiv_eq_zero_iff_of_simplex (φ a) (optimalPhi α ω β a) (hopt_supp a)).mp ha0
  · by_cases ha0 : (pi.weights a : ℝ) = 0
    · simp [ha0]
    · have ha_pos : 0 < (pi.weights a : ℝ) :=
        lt_of_le_of_ne (pi.weights a).coe_nonneg (Ne.symm ha0)
      rw [h a ha_pos, discreteKLDiv_self, mul_zero]

/-- **Proposition 1 closed-form variational KL (`main.tex:176-178, 211-216`)**:
`D_variational(f ‖ g) = 𝓛_f(f, ψ̂) - 𝓛_f(g, φ̂)`. -/
theorem variationalKLDMM_eq_optimal_diff
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    variationalKLDMM pi α ω β =
      variationalLowerBound pi α pi α (optimalPhi α pi α) i₀ -
        variationalLowerBound pi α ω β (optimalPhi α ω β) i₀ := by
  rw [variationalKLDMM_def, variationalLowerBound_optimalPhi_eq pi hα pi hα i₀,
    variationalLowerBound_optimalPhi_eq pi hα ω hβ i₀, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hnum : 0 < ∑ a' : A, (pi.weights a' : ℝ) * Real.exp (-dirichletKL (α a) (α a')) :=
    dmmZ_pos (α a) pi α
  have hden : 0 < ∑ b : B, (ω.weights b : ℝ) * Real.exp (-dirichletKL (α a) (β b)) :=
    dmmZ_pos (α a) ω β
  rw [Real.log_div hnum.ne' hden.ne']
  ring

end Proposition1Variational

section VariationalRemarksAndCounterexamples

/-- **Self-similarity of `variationalKLDMM` (`main.tex:218`)**: `D_variational(f ‖ f) = 0`. -/
@[simp]
theorem variationalKLDMM_self {A ι : Type*} [Fintype A] [Fintype ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) :
    variationalKLDMM pi α pi α = 0 := by
  rw [variationalKLDMM_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hpos := dmmZ_pos (α a) pi α
  rw [div_self hpos.ne', Real.log_one, mul_zero]

private def counterexPi : StdSimplex ℝ≥0 (Fin 2) :=
  StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ≥0)) (t := (1 / 2 : ℝ≥0))
    bot_le bot_le (by ext; norm_num)

private lemma counterexPi_weights_apply (a : Fin 2) : (counterexPi.weights a : ℝ) = 1 / 2 := by
  fin_cases a <;> simp [counterexPi, StdSimplex.duple]

private def counterexAlpha : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![1, 3]]

private def counterexBeta (s : ℝ) : Fin 2 → Fin 2 → ℝ := ![![s, s + 1], ![s + 1, s]]

private lemma dirichletKL_fin_two_symm (a₁ b₁ a₂ b₂ : ℝ) :
    dirichletKL (![a₁, b₁] : Fin 2 → ℝ) (![a₂, b₂] : Fin 2 → ℝ) =
      dirichletKL (![b₁, a₁] : Fin 2 → ℝ) (![b₂, a₂] : Fin 2 → ℝ) := by
  rw [dirichletKL_fin_two, dirichletKL_fin_two, add_comm b₁ a₁, add_comm b₂ a₂]
  ring

private lemma digamma_gamma_values :
    Real.digamma 2 = Real.digamma 1 + 1 ∧
    Real.digamma 3 = Real.digamma 2 + 1 / 2 ∧
    Real.digamma 4 = Real.digamma 3 + 1 / 3 ∧
    Real.Gamma 3 = 2 ∧ Real.Gamma 4 = 6 ∧ Real.Gamma 7 = 720 := by
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : ∀ m : ℕ, (3 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd2 : Real.digamma 2 = Real.digamma 1 + 1 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using Real.digamma_apply_add_one h1
  have hd3 : Real.digamma 3 = Real.digamma 2 + 1 / 2 := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using Real.digamma_apply_add_one h2
  have hd4 : Real.digamma 4 = Real.digamma 3 + 1 / 3 := by
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using Real.digamma_apply_add_one h3
  have hG3 : Real.Gamma 3 = 2 := by simp
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hG7 : Real.Gamma 7 = 720 := by
    rw [show (7 : ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  exact ⟨hd2, hd3, hd4, hG3, hG4, hG7⟩

private lemma dirichletKL_three_one_one_three :
    dirichletKL (![3, 1] : Fin 2 → ℝ) (![1, 3] : Fin 2 → ℝ) = 3 := by
  obtain ⟨hd2, hd3, hd4, hG3, hG4, _⟩ := digamma_gamma_values
  rw [dirichletKL_fin_two]
  norm_num [Real.Gamma_one, hG3, hG4, hd4, hd3, hd2]
  rw [one_div, Real.log_inv]
  ring

private lemma dirichletKL_three_one_one_two :
    dirichletKL (![3, 1] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ) = Real.log (3 / 2) + 7 / 6 := by
  obtain ⟨hd2, hd3, hd4, hG3, hG4, _⟩ := digamma_gamma_values
  rw [dirichletKL_fin_two]
  norm_num [Real.Gamma_one, hG3, hG4, hd4, hd3, hd2]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
    Real.log_div (by norm_num) (by norm_num)]
  ring

private lemma dirichletKL_three_one_two_one :
    dirichletKL (![3, 1] : Fin 2 → ℝ) (![2, 1] : Fin 2 → ℝ) = Real.log (3 / 2) - 1 / 3 := by
  obtain ⟨hd2, hd3, hd4, hG3, hG4, _⟩ := digamma_gamma_values
  rw [dirichletKL_fin_two]
  norm_num [Real.Gamma_one, hG3, hG4, hd4, hd3, hd2]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
    Real.log_div (by norm_num) (by norm_num)]
  ring

private lemma dirichletKL_three_one_three_four :
    dirichletKL (![3, 1] : Fin 2 → ℝ) (![3, 4] : Fin 2 → ℝ) = -Real.log 20 + 11 / 2 := by
  obtain ⟨hd2, hd3, hd4, hG3, hG4, hG7⟩ := digamma_gamma_values
  rw [dirichletKL_fin_two]
  norm_num [Real.Gamma_one, hG3, hG4, hG7, hd4, hd3, hd2]
  have hlog : Real.log (1 / 120) + Real.log 6 = -Real.log 20 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    rw [one_div, Real.log_inv]
  linarith

private lemma dirichletKL_three_one_four_three :
    dirichletKL (![3, 1] : Fin 2 → ℝ) (![4, 3] : Fin 2 → ℝ) = -Real.log 20 + 4 := by
  obtain ⟨hd2, hd3, hd4, hG3, hG4, hG7⟩ := digamma_gamma_values
  rw [dirichletKL_fin_two]
  norm_num [Real.Gamma_one, hG3, hG4, hG7, hd4, hd3, hd2]
  have hlog : Real.log (1 / 120) + Real.log 3 + Real.log 2 = -Real.log 20 := by
    rw [add_assoc, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    rw [one_div, Real.log_inv]
  linarith

private lemma integral_sq_zero_dirichletMeasure {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    (∫ p : EuclideanSpace ℝ (Fin 2), p 0 ^ 2 ∂TauCeti.Probability.dirichletMeasure a) =
      a 0 * (a 0 + 1) / ((a 0 + a 1) * (a 0 + a 1 + 1)) := by
  have hprod_eq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2) =
      fun p ↦ ∏ i : Fin 2, p i ^ (![2, 0] i) := by
    ext p
    rw [Fin.prod_univ_two]
    simp
  rw [hprod_eq, TauCeti.Probability.integral_prod_pow_dirichletMeasure ha ![2, 0],
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_zero, add_zero]
  set S : ℝ := a 0 + a 1
  have hS_pos : 0 < S := add_pos (ha 0) (ha 1)
  have ha0_ne : a 0 ≠ 0 := (ha 0).ne'
  have ha01_ne : a 0 + 1 ≠ 0 := (add_pos (ha 0) zero_lt_one).ne'
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hS1_ne : S + 1 ≠ 0 := (add_pos hS_pos zero_lt_one).ne'
  have hGa0 : Real.Gamma (a 0 + 2) = (a 0 + 1) * a 0 * Real.Gamma (a 0) := by
    rw [show a 0 + 2 = a 0 + 1 + 1 by ring, Real.Gamma_add_one ha01_ne,
      Real.Gamma_add_one ha0_ne]
    ring
  have hGS : Real.Gamma (S + 2) = (S + 1) * S * Real.Gamma S := by
    rw [show S + 2 = S + 1 + 1 by ring, Real.Gamma_add_one hS1_ne, Real.Gamma_add_one hS_ne]
    ring
  have hGa0_pos : Real.Gamma (a 0) ≠ 0 := (Real.Gamma_pos_of_pos (ha 0)).ne'
  have hGa1_pos : Real.Gamma (a 1) ≠ 0 := (Real.Gamma_pos_of_pos (ha 1)).ne'
  have hGS_pos : Real.Gamma S ≠ 0 := (Real.Gamma_pos_of_pos hS_pos).ne'
  rw [hGa0, hGS]
  field_simp [hGa0_pos, hGa1_pos, hGS_pos, hS_ne, hS1_ne]

private lemma counterex_props {s : ℝ} (hs : 1 ≤ s) :
    (∀ a, 0 < (counterexPi.weights a : ℝ) ∧ (counterexPi.weights a : ℝ) < 1) ∧
    (∀ a i, 0 < counterexAlpha a i) ∧
    (∀ b i, 0 < counterexBeta s b i) ∧
    counterexAlpha 0 ≠ counterexAlpha 1 ∧
    counterexBeta s 0 ≠ counterexBeta s 1 ∧
    dirichletMixtureMeasure counterexPi counterexAlpha ≠
      dirichletMixtureMeasure counterexPi (counterexBeta s) ∧
    variationalKLDMM counterexPi counterexAlpha counterexPi (counterexBeta s) =
      Real.log (((1 + Real.exp (-3)) / 2) /
        ((1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![s, s + 1] : Fin 2 → ℝ)) +
          (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![s + 1, s] : Fin 2 → ℝ)))) := by
  have hpi : ∀ a : Fin 2, 0 < (counterexPi.weights a : ℝ) ∧ (counterexPi.weights a : ℝ) < 1 :=
    fun a ↦ by rw [counterexPi_weights_apply a]; norm_num
  have hα : ∀ a i : Fin 2, 0 < counterexAlpha a i := fun a i ↦ by
    fin_cases a <;> fin_cases i <;> norm_num [counterexAlpha]
  have hβ : ∀ b i : Fin 2, 0 < counterexBeta s b i := fun b i ↦ by
    fin_cases b <;> fin_cases i <;> dsimp [counterexBeta] <;> linarith
  have hα_ne : counterexAlpha 0 ≠ counterexAlpha 1 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [counterexAlpha] at h0
  have hβ_ne : counterexBeta s 0 ≠ counterexBeta s 1 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [counterexBeta, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  have hmeas_ne : dirichletMixtureMeasure counterexPi counterexAlpha ≠
      dirichletMixtureMeasure counterexPi (counterexBeta s) := by
    intro heq
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0 ^ 2
    have hpow_eq : ∀ a : Fin 2 → ℝ,
        Integrable f (TauCeti.Probability.dirichletMeasure a) := fun a ↦ by
      have h1 : f = fun p ↦ ∏ i : Fin 2, p i ^ (![2, 0] i) := by
        ext p; rw [Fin.prod_univ_two]; simp [f]
      rw [h1]
      exact TauCeti.Probability.integrable_prod_pow_dirichletMeasure a ![2, 0]
    have hint₁ : Integrable f (dirichletMixtureMeasure counterexPi counterexAlpha) := by
      rw [dirichletMixtureMeasure_def]
      exact TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun a _ ↦ hpow_eq _
    have hint₂ : Integrable f (dirichletMixtureMeasure counterexPi (counterexBeta s)) := by
      rw [dirichletMixtureMeasure_def]
      exact TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun b _ ↦ hpow_eq _
    have hm₁ : (∫ p, f p ∂dirichletMixtureMeasure counterexPi counterexAlpha) = 7 / 20 := by
      rw [dirichletMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure
        (by rwa [← dirichletMixtureMeasure_def]), Fin.sum_univ_two]
      dsimp only [f]
      simp_rw [smul_eq_mul, counterexPi_weights_apply, integral_sq_zero_dirichletMeasure (hα _)]
      norm_num [counterexAlpha]
    have hm₂ : (∫ p, f p ∂dirichletMixtureMeasure counterexPi (counterexBeta s)) =
        (s + 1) / (4 * s + 2) := by
      rw [dirichletMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure
        (by rwa [← dirichletMixtureMeasure_def]), Fin.sum_univ_two]
      dsimp only [f]
      simp_rw [smul_eq_mul, counterexPi_weights_apply, integral_sq_zero_dirichletMeasure (hβ _)]
      dsimp only [counterexBeta]
      norm_num
      field_simp
      ring
    rw [heq, hm₂] at hm₁
    have h4s : (0 : ℝ) < 4 * s + 2 := by linarith
    have hdiv_le : (s + 1) / (4 * s + 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ h4s (by norm_num)]
      linarith
    linarith
  have hval : variationalKLDMM counterexPi counterexAlpha counterexPi (counterexBeta s) =
      Real.log (((1 + Real.exp (-3)) / 2) /
        ((1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![s, s + 1] : Fin 2 → ℝ)) +
          (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![s + 1, s] : Fin 2 → ℝ)))) := by
    rw [variationalKLDMM_def, Fin.sum_univ_two]
    have hkl01 : dirichletKL (counterexAlpha 0) (counterexAlpha 1) = 3 :=
      dirichletKL_three_one_one_three
    have hkl10 : dirichletKL (counterexAlpha 1) (counterexAlpha 0) = 3 := by
      calc dirichletKL (counterexAlpha 1) (counterexAlpha 0)
          = dirichletKL (![3, 1] : Fin 2 → ℝ) (![1, 3] : Fin 2 → ℝ) := by
            rw [show counterexAlpha 1 = (![1, 3] : Fin 2 → ℝ) from rfl,
              show counterexAlpha 0 = (![3, 1] : Fin 2 → ℝ) from rfl, dirichletKL_fin_two_symm]
        _ = 3 := dirichletKL_three_one_one_three
    have hβ10 : dirichletKL (counterexAlpha 1) (counterexBeta s 0) =
        dirichletKL (![3, 1] : Fin 2 → ℝ) (![s + 1, s] : Fin 2 → ℝ) := by
      rw [show counterexAlpha 1 = (![1, 3] : Fin 2 → ℝ) from rfl,
        show counterexBeta s 0 = (![s, s + 1] : Fin 2 → ℝ) from rfl, dirichletKL_fin_two_symm]
    have hβ11 : dirichletKL (counterexAlpha 1) (counterexBeta s 1) =
        dirichletKL (![3, 1] : Fin 2 → ℝ) (![s, s + 1] : Fin 2 → ℝ) := by
      rw [show counterexAlpha 1 = (![1, 3] : Fin 2 → ℝ) from rfl,
        show counterexBeta s 1 = (![s + 1, s] : Fin 2 → ℝ) from rfl, dirichletKL_fin_two_symm]
    simp only [Fin.sum_univ_two, dirichletKL_self, neg_zero, Real.exp_zero, hkl01, hkl10,
      hβ10, hβ11, counterexPi_weights_apply]
    rw [show counterexAlpha 0 = (![3, 1] : Fin 2 → ℝ) from rfl,
      show counterexBeta s 0 = (![s, s + 1] : Fin 2 → ℝ) from rfl,
      show counterexBeta s 1 = (![s + 1, s] : Fin 2 → ℝ) from rfl]
    ring_nf
  exact ⟨hpi, hα, hβ, hα_ne, hβ_ne, hmeas_ne, hval⟩

private lemma exp_neg_three_lt_one_twentieth : Real.exp (-3) < 1 / 20 := by
  have hexp1 := Real.exp_one_gt_d9
  have hpow : (20 : ℝ) < Real.exp 3 := by
    have heq : Real.exp 3 = (Real.exp 1) ^ 3 := by simp [← Real.exp_nat_mul]
    have h27 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    rw [heq]
    linarith [show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

/-- **Errata witness for `main.tex:199`**: using the source weights `π_{b'}` instead of the
target weights `ω_{b'}` in the denominator of `φ̂_{b|a}` fails to produce normalized weights
summing to `1` on genuine 2-component, 2-dimensional positive-parameter DMMs. -/
theorem optimalPhi_pi_denom_not_normalized :
    ∃ (pi : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → Fin 2 → ℝ)
      (ω : StdSimplex ℝ≥0 (Fin 2)) (β : Fin 2 → Fin 2 → ℝ),
      (∀ a, 0 < (pi.weights a : ℝ) ∧ (pi.weights a : ℝ) < 1) ∧
      (∀ b, 0 < (ω.weights b : ℝ) ∧ (ω.weights b : ℝ) < 1) ∧
      (∀ a i, 0 < α a i) ∧ (∀ b i, 0 < β b i) ∧
      dirichletMixtureMeasure pi α ≠ dirichletMixtureMeasure ω β ∧
      (∑ b : Fin 2,
        ((ω.weights b : ℝ) * Real.exp (-dirichletKL (α 0) (β b)) /
          ∑ b' : Fin 2, (pi.weights b' : ℝ) * Real.exp (-dirichletKL (α 0) (β b')))) ≠ 1 := by
  let pi1 : StdSimplex ℝ≥0 (Fin 2) :=
    StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 4 : ℝ≥0)) (t := (3 / 4 : ℝ≥0))
      bot_le bot_le (by ext; norm_num)
  let ω1 : StdSimplex ℝ≥0 (Fin 2) :=
    StdSimplex.duple (0 : Fin 2) 1 (s := (3 / 4 : ℝ≥0)) (t := (1 / 4 : ℝ≥0))
      bot_le bot_le (by ext; norm_num)
  have hpi1 : ∀ a : Fin 2, 0 < (pi1.weights a : ℝ) ∧ (pi1.weights a : ℝ) < 1 := fun a ↦ by
    fin_cases a <;> simp [pi1, StdSimplex.duple] <;> norm_num
  have hω1 : ∀ b : Fin 2, 0 < (ω1.weights b : ℝ) ∧ (ω1.weights b : ℝ) < 1 := fun b ↦ by
    fin_cases b <;> simp [ω1, StdSimplex.duple] <;> norm_num
  have hα : ∀ a i : Fin 2, 0 < counterexAlpha a i := fun a i ↦ by
    fin_cases a <;> fin_cases i <;> norm_num [counterexAlpha]
  have hmeas_ne : dirichletMixtureMeasure pi1 counterexAlpha ≠
      dirichletMixtureMeasure ω1 counterexAlpha := by
    intro heq
    have hint : ∀ (p : StdSimplex ℝ≥0 (Fin 2)),
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
          (TauCeti.Probability.finiteMixtureMeasure p fun a ↦
            TauCeti.Probability.dirichletMeasure (counterexAlpha a)) := fun p ↦
      TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun a _ ↦ by
        have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (hα a)
        exact (TauCeti.Probability.memLp_eval_dirichletMeasure 0 1).integrable le_rfl
    have hm1 : (∫ x : EuclideanSpace ℝ (Fin 2), x 0 ∂dirichletMixtureMeasure pi1 counterexAlpha) =
        3 / 8 := by
      rw [dirichletMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure (hint pi1)]
      simp_rw [smul_eq_mul, TauCeti.Probability.integral_eval_dirichletMeasure (hα _)]
      simp [pi1, counterexAlpha, StdSimplex.duple, Fin.sum_univ_two]
      norm_num
    have hm2 : (∫ x : EuclideanSpace ℝ (Fin 2), x 0 ∂dirichletMixtureMeasure ω1 counterexAlpha) =
        5 / 8 := by
      rw [dirichletMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure (hint ω1)]
      simp_rw [smul_eq_mul, TauCeti.Probability.integral_eval_dirichletMeasure (hα _)]
      simp [ω1, counterexAlpha, StdSimplex.duple, Fin.sum_univ_two]
      norm_num
    rw [heq, hm2] at hm1
    norm_num at hm1
  refine ⟨pi1, counterexAlpha, ω1, counterexAlpha, hpi1, hω1, hα, hα, hmeas_ne, ?_⟩
  rw [← Finset.sum_div, Fin.sum_univ_two, Fin.sum_univ_two]
  have hpi_w0 : (pi1.weights 0 : ℝ) = 1 / 4 := by simp [pi1, StdSimplex.duple]
  have hpi_w1 : (pi1.weights 1 : ℝ) = 3 / 4 := by simp [pi1, StdSimplex.duple]
  have hω_w0 : (ω1.weights 0 : ℝ) = 3 / 4 := by simp [ω1, StdSimplex.duple]
  have hω_w1 : (ω1.weights 1 : ℝ) = 1 / 4 := by simp [ω1, StdSimplex.duple]
  rw [hpi_w0, hpi_w1, hω_w0, hω_w1, dirichletKL_self, neg_zero, Real.exp_zero,
    show counterexAlpha 0 = (![3, 1] : Fin 2 → ℝ) from rfl,
    show counterexAlpha 1 = (![1, 3] : Fin 2 → ℝ) from rfl, dirichletKL_three_one_one_three]
  have hexp3_lt : Real.exp (-3) < 1 / 20 := exp_neg_three_lt_one_twentieth
  have hden_pos : (0 : ℝ) < 1 / 4 * 1 + 3 / 4 * Real.exp (-3) := by positivity
  intro hdiv
  rw [div_eq_one_iff_eq hden_pos.ne'] at hdiv
  linarith

private lemma counterex_neg_at_one :
    variationalKLDMM counterexPi counterexAlpha counterexPi (counterexBeta 1) < 0 := by
  obtain ⟨_, _, _, _, _, _, hval⟩ := counterex_props (s := 1) le_rfl
  have hexp_12 : Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)) =
      (2 / 3) * Real.exp (-7 / 6) := by
    rw [dirichletKL_three_one_one_two, neg_add, Real.exp_add, Real.exp_neg,
      Real.exp_log (by norm_num), show -(7 / 6 : ℝ) = -7 / 6 by ring]
    ring
  have hexp_21 : Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![2, 1] : Fin 2 → ℝ)) =
      (2 / 3) * Real.exp (1 / 3) := by
    rw [dirichletKL_three_one_two_one, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
      Real.exp_log (by norm_num)]
    ring
  have hbound_third : (1.39 : ℝ) < Real.exp (1 / 3) := by
    have hpow : (1.39 : ℝ) ^ 3 < (Real.exp (1 / 3)) ^ 3 := by
      have heq : (Real.exp (1 / 3)) ^ 3 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [heq]; linarith [Real.exp_one_gt_d9]
    exact lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le hpow
  have hbound_seven_six : (4 / 13 : ℝ) < Real.exp (-7 / 6) := by
    have hpow : (Real.exp (7 / 6)) ^ 6 < (13 / 4 : ℝ) ^ 6 := by
      have heq1 : (Real.exp (7 / 6)) ^ 6 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h7 : (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le (by norm_num)
      rw [heq1]
      linarith [h7, show (2.72 : ℝ) ^ 7 < (13 / 4 : ℝ) ^ 6 by norm_num]
    have hlt : Real.exp (7 / 6) < 13 / 4 := lt_of_pow_lt_pow_left₀ 6 (by norm_num) hpow
    rw [show (-7 / 6 : ℝ) = -(7 / 6 : ℝ) by ring, Real.exp_neg]
    exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos (7 / 6))).mpr (by linarith)
  have hnum_lt : (1 + Real.exp (-3)) / 2 < 21 / 40 := by
    linarith [exp_neg_three_lt_one_twentieth]
  have hden_gt : (21 / 40 : ℝ) <
      (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)) +
        (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![2, 1] : Fin 2 → ℝ)) := by
    rw [hexp_12, hexp_21]
    linarith
  have hden_pos : 0 <
      (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)) +
        (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![2, 1] : Fin 2 → ℝ)) := by
    linarith
  rw [hval, show (1 : ℝ) + 1 = 2 by norm_num]
  exact Real.log_neg (div_pos (by linarith [Real.exp_pos (-3)]) hden_pos)
    ((div_lt_one hden_pos).mpr (hnum_lt.trans hden_gt))

private lemma counterex_pos_at_three :
    0 < variationalKLDMM counterexPi counterexAlpha counterexPi (counterexBeta 3) := by
  obtain ⟨_, _, _, _, _, _, hval⟩ := counterex_props (s := 3) (by norm_num)
  have hexp_34 : Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![3, 4] : Fin 2 → ℝ)) =
      20 * Real.exp (-11 / 2) := by
    rw [dirichletKL_three_one_three_four, neg_add, neg_neg, Real.exp_add,
      Real.exp_log (by norm_num)]
    ring_nf
  have hexp_43 : Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![4, 3] : Fin 2 → ℝ)) =
      20 * Real.exp (-4) := by
    rw [dirichletKL_three_one_four_three, neg_add, neg_neg, Real.exp_add,
      Real.exp_log (by norm_num)]
  have hexp_neg4_lt : Real.exp (-4) < 1 / 54 := by
    have hpow : (54 : ℝ) < Real.exp 4 := by
      have heq : Real.exp 4 = (Real.exp 1) ^ 4 := by simp [← Real.exp_nat_mul]
      have h54 : (2.718 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      rw [heq]
      linarith [show (54 : ℝ) < (2.718 : ℝ) ^ 4 by norm_num]
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hexp_112_le : Real.exp (-11 / 2) ≤ Real.exp (-4) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hden_lt :
      (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![3, 4] : Fin 2 → ℝ)) +
        (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![4, 3] : Fin 2 → ℝ)) < 1 / 2 := by
    rw [hexp_34, hexp_43]
    linarith
  have hden_pos : 0 <
      (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![3, 4] : Fin 2 → ℝ)) +
        (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![4, 3] : Fin 2 → ℝ)) := by
    positivity
  have hnum_gt : (1 / 2 : ℝ) < (1 + Real.exp (-3)) / 2 := by linarith [Real.exp_pos (-3)]
  rw [hval, show (3 : ℝ) + 1 = 4 by norm_num]
  exact Real.log_pos ((one_lt_div hden_pos).mpr (hden_lt.trans hnum_gt))

/-- **Failure of positivity for `variationalKLDMM` (`main.tex:218`)**: there exist distinct
2-component, 2-dimensional positive-parameter DMMs with strictly positive weights in `(0, 1)` and
distinct components for which `variationalKLDMM < 0`. -/
theorem variationalKLDMM_not_nonneg :
    ∃ (pi : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → Fin 2 → ℝ)
      (ω : StdSimplex ℝ≥0 (Fin 2)) (β : Fin 2 → Fin 2 → ℝ),
      (∀ a, 0 < (pi.weights a : ℝ) ∧ (pi.weights a : ℝ) < 1) ∧
      (∀ b, 0 < (ω.weights b : ℝ) ∧ (ω.weights b : ℝ) < 1) ∧
      (∀ a i, 0 < α a i) ∧ (∀ b i, 0 < β b i) ∧
      α 0 ≠ α 1 ∧ β 0 ≠ β 1 ∧
      dirichletMixtureMeasure pi α ≠ dirichletMixtureMeasure ω β ∧
      variationalKLDMM pi α ω β < 0 := by
  obtain ⟨hpi, hα, hβ, hα_ne, hβ_ne, hmeas_ne, _⟩ := counterex_props (s := 1) le_rfl
  exact ⟨counterexPi, counterexAlpha, counterexPi, counterexBeta 1,
    hpi, hpi, hα, hβ, hα_ne, hβ_ne, hmeas_ne, counterex_neg_at_one⟩

/-- Positivity witness for `variationalKLDMM` on distinct 2-component, 2-dimensional DMMs. -/
theorem variationalKLDMM_pos_witness :
    ∃ (pi : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → Fin 2 → ℝ)
      (ω : StdSimplex ℝ≥0 (Fin 2)) (β : Fin 2 → Fin 2 → ℝ),
      (∀ a, 0 < (pi.weights a : ℝ) ∧ (pi.weights a : ℝ) < 1) ∧
      (∀ b, 0 < (ω.weights b : ℝ) ∧ (ω.weights b : ℝ) < 1) ∧
      (∀ a i, 0 < α a i) ∧ (∀ b i, 0 < β b i) ∧
      α 0 ≠ α 1 ∧ β 0 ≠ β 1 ∧
      dirichletMixtureMeasure pi α ≠ dirichletMixtureMeasure ω β ∧
      0 < variationalKLDMM pi α ω β := by
  obtain ⟨hpi, hα, hβ, hα_ne, hβ_ne, hmeas_ne, _⟩ := counterex_props (s := 3) (by norm_num)
  exact ⟨counterexPi, counterexAlpha, counterexPi, counterexBeta 3,
    hpi, hpi, hα, hβ, hα_ne, hβ_ne, hmeas_ne, counterex_pos_at_three⟩

private lemma continuousOn_dirichletKL_fin_two_right
    {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) {u v : ℝ → ℝ} {S : Set ℝ}
    (hu_cont : ContinuousOn u S) (hv_cont : ContinuousOn v S)
    (hu_pos : ∀ s ∈ S, 0 < u s) (hv_pos : ∀ s ∈ S, 0 < v s) :
    ContinuousOn (fun s ↦ dirichletKL (![a₁, b₁] : Fin 2 → ℝ) (![u s, v s] : Fin 2 → ℝ)) S := by
  have heq : (fun s ↦ dirichletKL (![a₁, b₁] : Fin 2 → ℝ) (![u s, v s] : Fin 2 → ℝ)) =
      fun s ↦
        Real.log (Real.Gamma (a₁ + b₁) / Real.Gamma (u s + v s)) +
          Real.log (Real.Gamma (u s) / Real.Gamma a₁) +
          Real.log (Real.Gamma (v s) / Real.Gamma b₁) +
          ((a₁ - u s) * (Real.digamma a₁ - Real.digamma (a₁ + b₁)) +
            (b₁ - v s) * (Real.digamma b₁ - Real.digamma (a₁ + b₁))) := by
    ext s
    exact dirichletKL_fin_two a₁ b₁ (u s) (v s)
  rw [heq]
  have hΓ_cont : ∀ (g : ℝ → ℝ), ContinuousOn g S → (∀ s ∈ S, 0 < g s) →
      ContinuousOn (fun s ↦ Real.Gamma (g s)) S := fun g hg_cont hg_pos s hs ↦
    (Real.differentiableAt_Gamma fun m h ↦ by
      linarith [hg_pos s hs, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt.comp
      (hg_cont s hs) (fun _ _ ↦ Set.mem_univ _)
  have hΓ_uv : ContinuousOn (fun s ↦ Real.Gamma (u s + v s)) S :=
    hΓ_cont (fun s ↦ u s + v s) (hu_cont.add hv_cont) fun s hs ↦ add_pos (hu_pos s hs) (hv_pos s hs)
  have hΓ_u : ContinuousOn (fun s ↦ Real.Gamma (u s)) S := hΓ_cont u hu_cont hu_pos
  have hΓ_v : ContinuousOn (fun s ↦ Real.Gamma (v s)) S := hΓ_cont v hv_cont hv_pos
  have hΓab : Real.Gamma (a₁ + b₁) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha₁ hb₁)).ne'
  have hΓa : Real.Gamma a₁ ≠ 0 := (Real.Gamma_pos_of_pos ha₁).ne'
  have hΓb : Real.Gamma b₁ ≠ 0 := (Real.Gamma_pos_of_pos hb₁).ne'
  refine (((ContinuousOn.log (continuousOn_const.div hΓ_uv fun s hs ↦
      (Real.Gamma_pos_of_pos (add_pos (hu_pos s hs) (hv_pos s hs))).ne') fun s hs ↦
      div_ne_zero hΓab (Real.Gamma_pos_of_pos (add_pos (hu_pos s hs) (hv_pos s hs))).ne').add
      (ContinuousOn.log (hΓ_u.div_const _) fun s hs ↦
        div_ne_zero (Real.Gamma_pos_of_pos (hu_pos s hs)).ne' hΓa)).add
      (ContinuousOn.log (hΓ_v.div_const _) fun s hs ↦
        div_ne_zero (Real.Gamma_pos_of_pos (hv_pos s hs)).ne' hΓb)).add ?_
  exact ((continuousOn_const.sub hu_cont).mul continuousOn_const).add
    ((continuousOn_const.sub hv_cont).mul continuousOn_const)

/-- **Case-2 refutation of self-identification for `variationalKLDMM` (`main.tex:218`)**:
under all standing DMM hypotheses (2 dimensions, 2 components each, strictly positive weights in
`(0, 1)`, strictly positive and distinct component concentration vectors, and distinct mixture
distributions `f ≠ g`), `variationalKLDMM f g` can vanish (`variationalKLDMM f g = 0`). -/
theorem variationalKLDMM_not_self_identifying :
    ∃ (pi : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → Fin 2 → ℝ)
      (ω : StdSimplex ℝ≥0 (Fin 2)) (β : Fin 2 → Fin 2 → ℝ),
      (∀ a, 0 < (pi.weights a : ℝ) ∧ (pi.weights a : ℝ) < 1) ∧
      (∀ b, 0 < (ω.weights b : ℝ) ∧ (ω.weights b : ℝ) < 1) ∧
      (∀ a i, 0 < α a i) ∧ (∀ b i, 0 < β b i) ∧
      α 0 ≠ α 1 ∧ β 0 ≠ β 1 ∧
      dirichletMixtureMeasure pi α ≠ dirichletMixtureMeasure ω β ∧
      variationalKLDMM pi α ω β = 0 := by
  let F : ℝ → ℝ := fun s ↦ variationalKLDMM counterexPi counterexAlpha counterexPi (counterexBeta s)
  have hF1 : F 1 < 0 := counterex_neg_at_one
  have hF3 : 0 < F 3 := counterex_pos_at_three
  have hF_cont : ContinuousOn F (Icc (1 : ℝ) 3) := by
    have hF_eq : Set.EqOn F (fun s ↦
        Real.log (((1 + Real.exp (-3)) / 2) /
          ((1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![s, s + 1] : Fin 2 → ℝ)) +
            (1 / 2) *
              Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![s + 1, s] : Fin 2 → ℝ)))))
        (Icc (1 : ℝ) 3) := fun s hs ↦ (counterex_props hs.1).2.2.2.2.2.2
    refine ContinuousOn.congr ?_ hF_eq
    have hkl₁ : ContinuousOn
        (fun s ↦ dirichletKL (![3, 1] : Fin 2 → ℝ) (![s, s + 1] : Fin 2 → ℝ)) (Icc (1 : ℝ) 3) :=
      continuousOn_dirichletKL_fin_two_right (by norm_num) (by norm_num) continuousOn_id
        (continuousOn_id.add continuousOn_const) (fun s hs ↦ by linarith [hs.1])
        (fun s hs ↦ by linarith [hs.1])
    have hkl₂ : ContinuousOn
        (fun s ↦ dirichletKL (![3, 1] : Fin 2 → ℝ) (![s + 1, s] : Fin 2 → ℝ)) (Icc (1 : ℝ) 3) :=
      continuousOn_dirichletKL_fin_two_right (by norm_num) (by norm_num)
        (continuousOn_id.add continuousOn_const) continuousOn_id (fun s hs ↦ by linarith [hs.1])
        (fun s hs ↦ by linarith [hs.1])
    have hden_cont : ContinuousOn (fun s ↦
        (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![s, s + 1] : Fin 2 → ℝ)) +
          (1 / 2) * Real.exp (-dirichletKL (![3, 1] : Fin 2 → ℝ) (![s + 1, s] : Fin 2 → ℝ)))
        (Icc (1 : ℝ) 3) :=
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hkl₁.neg)).add
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hkl₂.neg))
    refine ContinuousOn.log (continuousOn_const.div hden_cont fun s _ ↦ ?_) fun s _ ↦ ?_
    · positivity
    · exact (div_pos (by positivity) (by positivity)).ne'
  obtain ⟨s₀, hs₀, hF_zero⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3) hF_cont
    ⟨hF1.le, hF3.le⟩
  obtain ⟨hpi, hα, hβ, hα_ne, hβ_ne, hmeas_ne, _⟩ := counterex_props hs₀.1
  exact ⟨counterexPi, counterexAlpha, counterexPi, counterexBeta s₀,
    hpi, hpi, hα, hβ, hα_ne, hβ_ne, hmeas_ne, hF_zero⟩

/-- Joint non-vacuity witness on genuine 2-component, 2-dimensional positive-parameter DMMs with a
strictly positive-weight suboptimal variational family `φ`, confirming strict optimality gap,
`variationalLowerBound < variationalLowerBound optimalPhi ≤ dmmCrossLogLikelihood`,
`0 < variationalKLDMM`, and `0 < (klDiv f g).toReal`. -/
theorem variationalKLDMM_non_vacuity :
    ∃ (pi : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → Fin 2 → ℝ)
      (ω : StdSimplex ℝ≥0 (Fin 2)) (β : Fin 2 → Fin 2 → ℝ)
      (φ : Fin 2 → StdSimplex ℝ≥0 (Fin 2)),
      (∀ a, 0 < (pi.weights a : ℝ) ∧ (pi.weights a : ℝ) < 1) ∧
      (∀ b, 0 < (ω.weights b : ℝ) ∧ (ω.weights b : ℝ) < 1) ∧
      (∀ a i, 0 < α a i) ∧ (∀ b i, 0 < β b i) ∧
      (∀ a b, 0 < ((φ a).weights b : ℝ)) ∧
      α 0 ≠ α 1 ∧ β 0 ≠ β 1 ∧
      dirichletMixtureMeasure pi α ≠ dirichletMixtureMeasure ω β ∧
      variationalLowerBound pi α ω β φ 0 <
        variationalLowerBound pi α ω β (optimalPhi α ω β) 0 ∧
      variationalLowerBound pi α ω β (optimalPhi α ω β) 0 ≤
        dmmCrossLogLikelihood pi α ω β 0 ∧
      0 < variationalKLDMM pi α ω β ∧
      0 < (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal := by
  obtain ⟨hpi, hα, hβ, hα_ne, hβ_ne, hmeas_ne, _⟩ := counterex_props (s := 3) (by norm_num)
  let φ : Fin 2 → StdSimplex ℝ≥0 (Fin 2) := fun _ ↦ counterexPi
  have hφ_pos : ∀ a b, 0 < ((φ a).weights b : ℝ) := fun a b ↦ (hpi b).1
  have hsupp : ∀ a b, 0 < ((φ a).weights b : ℝ) → 0 < (counterexPi.weights b : ℝ) :=
    fun _ b _ ↦ (hpi b).1
  have hopt_supp :
      ∀ a b, 0 < ((optimalPhi counterexAlpha counterexPi (counterexBeta 3) a).weights b : ℝ) →
        0 < (counterexPi.weights b : ℝ) :=
    optimalPhi_supp counterexAlpha counterexPi (counterexBeta 3)
  have hle_opt := variationalLowerBound_le_optimalPhi counterexPi hα counterexPi hβ φ hsupp 0
  have hopt_le_cross := variationalLowerBound_le_crossLogLikelihood
    counterexPi hα counterexPi hβ (optimalPhi counterexAlpha counterexPi (counterexBeta 3))
    hopt_supp 0
  have hne_opt :
      variationalLowerBound counterexPi counterexAlpha counterexPi (counterexBeta 3) φ 0 ≠
      variationalLowerBound counterexPi counterexAlpha counterexPi (counterexBeta 3)
        (optimalPhi counterexAlpha counterexPi (counterexBeta 3)) 0 := by
    intro heq
    have hiff := (variationalLowerBound_eq_optimalPhi_iff
      counterexPi hα counterexPi hβ φ hsupp 0).mp heq
    have h0 := hiff 0 (hpi 0).1
    have hwt := congrArg (fun p : StdSimplex ℝ≥0 (Fin 2) ↦ (p.weights 0 : ℝ)) h0
    rw [optimalPhi_weights_apply, Fin.sum_univ_two] at hwt
    dsimp only [φ] at hwt
    rw [counterexPi_weights_apply 0, counterexPi_weights_apply 1] at hwt
    have hden_pos :
        0 < (1 / 2 : ℝ) * Real.exp (-dirichletKL (counterexAlpha 0) (counterexBeta 3 0)) +
          (1 / 2 : ℝ) * Real.exp (-dirichletKL (counterexAlpha 0) (counterexBeta 3 1)) := by
      positivity
    rw [eq_div_iff hden_pos.ne'] at hwt
    have hexp_eq : Real.exp (-dirichletKL (counterexAlpha 0) (counterexBeta 3 0)) =
        Real.exp (-dirichletKL (counterexAlpha 0) (counterexBeta 3 1)) := by linarith
    have hkl_eq : dirichletKL (counterexAlpha 0) (counterexBeta 3 0) =
        dirichletKL (counterexAlpha 0) (counterexBeta 3 1) := by
      linarith [Real.exp_injective hexp_eq]
    rw [show counterexAlpha 0 = (![3, 1] : Fin 2 → ℝ) from rfl,
      show counterexBeta 3 0 = (![3, 3 + 1] : Fin 2 → ℝ) from rfl,
      show counterexBeta 3 1 = (![3 + 1, 3] : Fin 2 → ℝ) from rfl,
      show (3 : ℝ) + 1 = 4 by norm_num,
      dirichletKL_three_one_three_four, dirichletKL_three_one_four_three] at hkl_eq
    norm_num at hkl_eq
  have hkl_pos : 0 < (klDiv (dirichletMixtureMeasure counterexPi counterexAlpha)
      (dirichletMixtureMeasure counterexPi (counterexBeta 3))).toReal := by
    have hkl_ne0 : klDiv (dirichletMixtureMeasure counterexPi counterexAlpha)
        (dirichletMixtureMeasure counterexPi (counterexBeta 3)) ≠ 0 :=
      mt (dmmKL_eq_zero_iff counterexPi hα counterexPi hβ).mp hmeas_ne
    have hkl_ne_top := dmmKL_ne_top counterexPi hα counterexPi hβ
    exact ENNReal.toReal_pos hkl_ne0 hkl_ne_top
  exact ⟨counterexPi, counterexAlpha, counterexPi, counterexBeta 3, φ,
    hpi, hpi, hα, hβ, hφ_pos, hα_ne, hβ_ne, hmeas_ne,
    lt_of_le_of_ne hle_opt hne_opt, hopt_le_cross, counterex_pos_at_three, hkl_pos⟩

end VariationalRemarksAndCounterexamples

end Papers.arxiv_2403_12158
