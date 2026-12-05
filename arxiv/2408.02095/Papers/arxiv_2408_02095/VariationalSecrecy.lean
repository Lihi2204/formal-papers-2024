module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongkang Li, Zheng Shi, Han Hu, Yaru Fu,
   Hong Wang, Hongjiang Lei, "Secure Semantic Communications: From Perspective of Physical Layer
   Security", arXiv:2408.02095 (v1), https://arxiv.org/abs/2408.02095. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Papers.arxiv_2408_02095.Metrics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Inference Mutual Information Bound, Secrecy Capacity, and Training Objectives

This module formalizes Section III of Li et al. (`arXiv:2408.02095v1`): the variational inference
lower bound on conditional mutual information (Theorem 1), the Phase II ergodic secrecy capacity
and unified two-phase training loss identities, the backpropagation gradient chain rule through
the block-fading channel, and a concrete binary wire-tap semantic channel witness.

## Main declarations

- `Papers.arxiv_2408_02095.posteriorPMF`, `Papers.arxiv_2408_02095.condCrossEntropyReal`,
  `Papers.arxiv_2408_02095.expectedCrossEntropyReal`,
  `Papers.arxiv_2408_02095.expectedCondKLDivReal`: true posterior distribution, conditional
  cross-entropy $\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_\kappa)$, and expected
  conditional Kullback–Leibler divergence.
- `Papers.arxiv_2408_02095.variational_mutualInfo_eq_sub_crossEntropy_add_klDiv`,
  `Papers.arxiv_2408_02095.variational_mutualInfo_lower_bound`,
  `Papers.arxiv_2408_02095.variational_mutualInfo_eq_lower_bound_iff`,
  `Papers.arxiv_2408_02095.ergodic_variational_mutualInfo_lower_bound`:
  Theorem 1 variational decomposition, lower bound $I(\mathbf{s}; \mathbf{y}_\kappa \mid
  h_\kappa) \ge H(\mathbf{s}) - \mathbb{E}[\mathcal{L}_{\mathrm{CE}}]$, equality
  characterization, and fading-averaged bound.
- `Papers.arxiv_2408_02095.sscLoss`, `Papers.arxiv_2408_02095.integratedLoss`,
  `Papers.arxiv_2408_02095.integratedLoss_eq_weighted_sum`,
  `Papers.arxiv_2408_02095.mutualInfo_diff_eq_neg_sscLoss_add_klDiv`,
  `Papers.arxiv_2408_02095.ergodicSecrecyCapacity`,
  `Papers.arxiv_2408_02095.ergodicSecrecyCapacity_eq_negPart_of_tight`,
  `Papers.arxiv_2408_02095.ergodicSecrecyCapacity_le_expected_negPart_sscLoss`:
  Phase II secrecy loss $L_{\mathrm{SSC}}$, unified two-phase loss $L_{\mathrm{INT}}$, mutual
  information difference identity, and ergodic secrecy capacity $C_s$.
- `Papers.arxiv_2408_02095.hasFDerivAt_wiretapChannelOutput`,
  `Papers.arxiv_2408_02095.hasFDerivAt_semanticLoss_encoder`,
  `Papers.arxiv_2408_02095.hasFDerivAt_semanticLoss_encoder_unitPower`:
  backpropagation Fréchet derivative chain rule across the fading channel.
- `Papers.arxiv_2408_02095.exists_wiretap_variational_secrecy_witness`: non-vacuity witness on a
  binary wire-tap semantic channel with strictly positive KL gap and secrecy capacity.

## Source correspondence

In `manuscript_revised.tex` (`arXiv:2408.02095v1`, Section III):
- Section III-A.1, Eq.: `ergodic_variational_mutualInfo_lower_bound`.
- Section III-A.1, Theorem 1:
  `variational_mutualInfo_eq_sub_crossEntropy_add_klDiv`, `variational_mutualInfo_lower_bound`,
  `variational_mutualInfo_eq_lower_bound_iff`.
- Section III-A.1, Eq. (10) (lines 478–480): `hasFDerivAt_wiretapChannelOutput`,
  `hasFDerivAt_semanticLoss_encoder`, `hasFDerivAt_semanticLoss_encoder_unitPower`.
- Section III-A.2, Eqs. (11)–(13): `sscLoss`,
  `integratedLoss`, `integratedLoss_eq_weighted_sum`, `mutualInfo_diff_eq_neg_sscLoss_add_klDiv`,
  `ergodicSecrecyCapacity`, `ergodicSecrecyCapacity_nonneg`,
  `ergodicSecrecyCapacity_eq_negPart_of_tight`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2408_02095

/-! ### Variational Inference Lower Bound on Conditional Mutual Information (Theorem 1) -/

section VariationalBound

private lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, htsum, ENNReal.toReal_one]

section Posterior

variable {S Y : Type*}

/-- True Bayesian posterior distribution $p(\mathbf{s} \mid \mathbf{y}_\kappa = y, h_\kappa)$
induced by a joint distribution `pSY : PMF (S × Y)` at an observation `y` with positive marginal
mass `(pSY.map Prod.snd) y ≠ 0`. -/
noncomputable def posteriorPMF (pSY : PMF (S × Y)) (y : Y)
    (hy : pSY.map Prod.snd y ≠ 0) : PMF S :=
  (pSY.fiberCond Prod.snd y hy).map Prod.fst

/-- Pointwise evaluation of `posteriorPMF pSY y hy` at `s : S` equals
`pSY (s, y) * (pSY.map Prod.snd y)⁻¹`. -/
@[simp] theorem posteriorPMF_apply (pSY : PMF (S × Y)) (y : Y)
    (hy : pSY.map Prod.snd y ≠ 0) (s : S) :
    posteriorPMF pSY y hy s = pSY (s, y) * (pSY.map Prod.snd y)⁻¹ := by
  classical
  rw [posteriorPMF, PMF.map_apply,
    tsum_eq_single (s, y) fun z hz ↦ by
      rcases eq_or_ne z.2 y with hy' | hy'
      · have hs' : z.1 ≠ s := fun hs' ↦ hz (Prod.ext hs' hy')
        simp [hs'.symm]
      · simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff, hy']]
  simp [PMF.fiberCond_apply]

/-- Real-valued pointwise evaluation of `posteriorPMF pSY y hy`. -/
theorem toReal_posteriorPMF_apply (pSY : PMF (S × Y)) (y : Y)
    (hy : pSY.map Prod.snd y ≠ 0) (s : S) :
    (posteriorPMF pSY y hy s).toReal =
      (pSY (s, y)).toReal / ((pSY.map Prod.snd) y).toReal := by
  rw [posteriorPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]

private lemma pmf_kl_term_nonneg {p r : PMF S} (hsub : ∀ s, p s ≠ 0 → r s ≠ 0) (s : S) :
    0 ≤ (p s).toReal * Real.log ((p s).toReal / (r s).toReal) +
      (r s).toReal - (p s).toReal := by
  by_cases hps : p s = 0
  · simp [hps]
  · have hrs : r s ≠ 0 := hsub s hps
    have hp_pos : 0 < (p s).toReal := ENNReal.toReal_pos hps (p.apply_ne_top s)
    have hr_pos : 0 < (r s).toReal := ENNReal.toReal_pos hrs (r.apply_ne_top s)
    have hkl : 0 ≤ (r s).toReal * InformationTheory.klFun ((p s).toReal / (r s).toReal) :=
      mul_nonneg hr_pos.le (InformationTheory.klFun_nonneg (div_nonneg hp_pos.le hr_pos.le))
    rw [InformationTheory.klFun_apply] at hkl
    have hr_ne : (r s).toReal ≠ 0 := hr_pos.ne'
    have hid : (r s).toReal * ((p s).toReal / (r s).toReal *
        Real.log ((p s).toReal / (r s).toReal) + 1 - (p s).toReal / (r s).toReal) =
        (p s).toReal * Real.log ((p s).toReal / (r s).toReal) + (r s).toReal - (p s).toReal := by
      field_simp
    linarith

private lemma pmf_kl_sum_nonneg [Fintype S] {p r : PMF S} (hsub : ∀ s, p s ≠ 0 → r s ≠ 0) :
    0 ≤ ∑ s : S, (p s).toReal * Real.log ((p s).toReal / (r s).toReal) := by
  have hsum : 0 ≤ ∑ s : S, ((p s).toReal * Real.log ((p s).toReal / (r s).toReal) +
      (r s).toReal - (p s).toReal) :=
    Finset.sum_nonneg fun s _ ↦ pmf_kl_term_nonneg hsub s
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal_pmf_eq_one r,
    sum_toReal_pmf_eq_one p] at hsum
  linarith

private lemma pmf_kl_sum_eq_zero_iff [Fintype S] {p r : PMF S}
    (hsub : ∀ s, p s ≠ 0 → r s ≠ 0) :
    (∑ s : S, (p s).toReal * Real.log ((p s).toReal / (r s).toReal)) = 0 ↔ r = p := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsum : (∑ s : S, ((p s).toReal * Real.log ((p s).toReal / (r s).toReal) +
      (r s).toReal - (p s).toReal)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal_pmf_eq_one r,
      sum_toReal_pmf_eq_one p, heq]
    ring
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ pmf_kl_term_nonneg hsub s).1 hsum
  ext s
  have h0 := hterm0 s (Finset.mem_univ s)
  by_cases hrs : r s = 0
  · have hps : p s = 0 := by
      by_contra hne
      exact hsub s hne hrs
    rw [hrs, hps]
  · have hr_pos : 0 < (r s).toReal := ENNReal.toReal_pos hrs (r.apply_ne_top s)
    have hr_ne : (r s).toReal ≠ 0 := hr_pos.ne'
    have hkl0 : (r s).toReal * InformationTheory.klFun ((p s).toReal / (r s).toReal) = 0 := by
      rw [InformationTheory.klFun_apply]
      have hid : (r s).toReal * ((p s).toReal / (r s).toReal *
          Real.log ((p s).toReal / (r s).toReal) + 1 - (p s).toReal / (r s).toReal) =
          (p s).toReal * Real.log ((p s).toReal / (r s).toReal) + (r s).toReal - (p s).toReal := by
        field_simp
      linarith
    have hk :=
      (InformationTheory.klFun_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg hr_pos.le)).1
        ((mul_eq_zero.mp hkl0).resolve_left hr_ne)
    have hreal : (p s).toReal = (r s).toReal := (div_eq_one_iff_eq hr_ne).1 hk
    exact ((ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top s) (r.apply_ne_top s)).1 hreal).symm

/-- Pointwise conditional cross-entropy
$\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_\kappa \mid \mathbf{y}_\kappa = y) =
-\sum_{\mathbf{s}} p(\mathbf{s} \mid y, h_\kappa) \log q(\mathbf{s} \mid y, h_\kappa)$
of a variational decoder `q : DiscreteChannel Y S` relative to the true posterior of `pSY` at `y`
(and `0` when `(pSY.map Prod.snd) y = 0`). -/
noncomputable def condCrossEntropyReal [Fintype S] (pSY : PMF (S × Y))
    (q : DiscreteChannel Y S) (y : Y) : ℝ :=
  if hy : pSY.map Prod.snd y ≠ 0 then
    -∑ s : S, (posteriorPMF pSY y hy s).toReal * Real.log (q y s).toReal
  else
    0

/-- Conditional cross-entropy decomposes into conditional Shannon entropy plus KL divergence
(Step (b) of Theorem 1). -/
theorem condCrossEntropyReal_eq_entropy_add_kl [Fintype S] (pSY : PMF (S × Y))
    (q : DiscreteChannel Y S) (hsupp : ∀ s y, pSY (s, y) ≠ 0 → q y s ≠ 0)
    (y : Y) (hy : pSY.map Prod.snd y ≠ 0) :
    condCrossEntropyReal pSY q y =
      pmfShannonEntropyReal (posteriorPMF pSY y hy) +
        ∑ s : S, (posteriorPMF pSY y hy s).toReal *
          Real.log ((posteriorPMF pSY y hy s).toReal / (q y s).toReal) := by
  rw [condCrossEntropyReal, dite_eq_left hy, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : posteriorPMF pSY y hy s = 0
  · simp [hps]
  · have hps_sy : pSY (s, y) ≠ 0 := by
      rw [posteriorPMF_apply] at hps
      exact left_ne_zero_of_mul hps
    have hqs : q y s ≠ 0 := hsupp s y hps_sy
    have hp_pos : 0 < (posteriorPMF pSY y hy s).toReal :=
      ENNReal.toReal_pos hps ((posteriorPMF pSY y hy).apply_ne_top s)
    have hq_pos : 0 < (q y s).toReal := ENNReal.toReal_pos hqs ((q y).apply_ne_top s)
    rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.negMulLog]
    ring

end Posterior

section FiniteAlphabets

variable {S Y : Type*} [Fintype S] [Fintype Y]

/-- Expected cross-entropy
$\mathbb{E}_{p(\mathbf{y}_\kappa \mid h_\kappa)}[\mathcal{L}_{\mathrm{CE}}(\mathbf{s},
\hat{\mathbf{s}}_\kappa)]$ over received symbols $\mathbf{y}_\kappa$. -/
noncomputable def expectedCrossEntropyReal (pSY : PMF (S × Y)) (q : DiscreteChannel Y S) : ℝ :=
  ∑ y : Y, ((pSY.map Prod.snd) y).toReal * condCrossEntropyReal pSY q y

/-- Definitional unfolding of `expectedCrossEntropyReal`. -/
lemma expectedCrossEntropyReal_def (pSY : PMF (S × Y)) (q : DiscreteChannel Y S) :
    expectedCrossEntropyReal pSY q =
      ∑ y : Y, ((pSY.map Prod.snd) y).toReal * condCrossEntropyReal pSY q y := rfl

/-- Joint-expectation form of `expectedCrossEntropyReal`:
$\mathbb{E}_{p(\mathbf{y}_\kappa \mid h_\kappa)}[\mathcal{L}_{\mathrm{CE}}] =
-\sum_{(\mathbf{s}, y)} p(\mathbf{s}, y \mid h_\kappa) \log q(\mathbf{s} \mid y, h_\kappa)$. -/
theorem expectedCrossEntropyReal_eq_neg_sum_joint (pSY : PMF (S × Y))
    (q : DiscreteChannel Y S) :
    expectedCrossEntropyReal pSY q =
      -∑ s : S, ∑ y : Y, (pSY (s, y)).toReal * Real.log (q y s).toReal := by
  rw [expectedCrossEntropyReal_def, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : pSY.map Prod.snd y = 0
  · have hsy0 : ∀ s : S, pSY (s, y) = 0 := fun s ↦ by
      classical
      have hle : pSY (s, y) ≤ pSY.map Prod.snd y := by
        rw [PMF.map_apply, tsum_fintype]
        have h := Finset.single_le_sum (f := fun b : S × Y ↦ if y = b.2 then pSY b else 0)
          (fun _ _ ↦ zero_le) (Finset.mem_univ (s, y))
        simpa using h
      exact le_antisymm (hle.trans_eq hy) zero_le
    simp [hy, hsy0]
  · rw [condCrossEntropyReal, dite_eq_left hy, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [toReal_posteriorPMF_apply]
    have hy_pos : 0 < ((pSY.map Prod.snd) y).toReal :=
      ENNReal.toReal_pos hy ((pSY.map Prod.snd).apply_ne_top y)
    have hy_ne : ((pSY.map Prod.snd) y).toReal ≠ 0 := hy_pos.ne'
    field_simp

/-- Expected conditional Kullback–Leibler divergence
$\mathbb{E}_{p(\mathbf{y}_\kappa \mid h_\kappa)}[D_{\mathrm{KL}}(p(\cdot \mid \mathbf{y}_\kappa,
h_\kappa) \,\Vert\, q(\cdot \mid \mathbf{y}_\kappa))]$ between the true posterior and the
variational decoder `q`. -/
noncomputable def expectedCondKLDivReal (pSY : PMF (S × Y)) (q : DiscreteChannel Y S) : ℝ :=
  ∑ y : Y, if hy : pSY.map Prod.snd y ≠ 0 then
    ((pSY.map Prod.snd) y).toReal *
      ∑ s : S, (posteriorPMF pSY y hy s).toReal *
        Real.log ((posteriorPMF pSY y hy s).toReal / (q y s).toReal)
  else
    0

/-- Definitional unfolding of `expectedCondKLDivReal`. -/
lemma expectedCondKLDivReal_def (pSY : PMF (S × Y)) (q : DiscreteChannel Y S) :
    expectedCondKLDivReal pSY q =
      ∑ y : Y, if hy : pSY.map Prod.snd y ≠ 0 then
        ((pSY.map Prod.snd) y).toReal *
          ∑ s : S, (posteriorPMF pSY y hy s).toReal *
            Real.log ((posteriorPMF pSY y hy s).toReal / (q y s).toReal)
      else 0 := rfl

/-- Nonnegativity of expected conditional KL divergence (Step (a) of Theorem 1). -/
theorem expectedCondKLDivReal_nonneg (pSY : PMF (S × Y)) (q : DiscreteChannel Y S)
    (hsupp : ∀ s y, pSY (s, y) ≠ 0 → q y s ≠ 0) :
    0 ≤ expectedCondKLDivReal pSY q := by
  rw [expectedCondKLDivReal_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs with hy
  · refine mul_nonneg ENNReal.toReal_nonneg (pmf_kl_sum_nonneg fun s hps ↦ ?_)
    rw [posteriorPMF_apply] at hps
    exact hsupp s y (left_ne_zero_of_mul hps)
  · exact le_rfl

private lemma condEntropyReal_toMeasure_eq (pSY : PMF (S × Y))
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    condEntropyReal pSY.toMeasure =
      ∑ y : Y, if hy : pSY.map Prod.snd y ≠ 0 then
        ((pSY.map Prod.snd) y).toReal * pmfShannonEntropyReal (posteriorPMF pSY y hy)
      else 0 := by
  have h1 : shannonEntropyReal pSY.toMeasure = pmfShannonEntropyReal pSY :=
    shannonEntropyReal_toMeasure pSY
  have h2 : shannonEntropyReal pSY.toMeasure.snd = pmfShannonEntropyReal (pSY.map Prod.snd) := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, shannonEntropyReal_toMeasure]
  have hfiber : ∀ (y : Y) (hy : pSY.map Prod.snd y ≠ 0),
      pmfShannonEntropyReal (pSY.fiberCond Prod.snd y hy) =
        pmfShannonEntropyReal (posteriorPMF pSY y hy) := by
    intro y hy
    have hinj : Function.Injective (fun s : S ↦ (s, y)) := fun s₁ s₂ h ↦ (Prod.mk.inj h).1
    have hmap : (pSY.fiberCond Prod.snd y hy) = (posteriorPMF pSY y hy).map (fun s ↦ (s, y)) := by
      ext ⟨s, y'⟩
      classical
      rw [posteriorPMF, PMF.map_comp, PMF.map_apply, tsum_fintype]
      by_cases hyy : y' = y
      · subst hyy
        rw [Finset.sum_eq_single (s, y')
          (fun z _ hz ↦ by
            rcases eq_or_ne z.2 y' with hz2 | hz2
            · have hs1 : z.1 ≠ s := fun hs1 ↦ hz (Prod.ext hs1 hz2)
              simp [hs1.symm]
            · simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff, hz2])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
        simp [PMF.fiberCond_apply]
      · simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff, hyy]
    rw [hmap, pmfShannonEntropyReal_map_of_injective (p := posteriorPMF pSY y hy)
      (f := fun s ↦ (s, y)) hinj]
  have hgroup := pmfShannonEntropyReal_grouping pSY Prod.snd
  simp_rw [hfiber] at hgroup
  linarith [shannonEntropyReal_eq_snd_add_condEntropyReal pSY.toMeasure]

/-- **Theorem 1 (Exact Variational Decomposition Identity)**: for any
conditional joint distribution $p(\mathbf{s}, \mathbf{y}_\kappa \mid h_\kappa)$ on finite
measurable singleton spaces `S` and `Y`, and any variational decoder `q : DiscreteChannel Y S`
whose support covers the true posterior (`hsupp`),
$$I(\mathbf{s}; \mathbf{y}_\kappa \mid h_\kappa) = H(\mathbf{s}) -
\mathbb{E}_{p(\mathbf{y}_\kappa \mid h_\kappa)}[\mathcal{L}_{\mathrm{CE}}(\mathbf{s},
\hat{\mathbf{s}}_\kappa)] + \mathbb{E}_{p(\mathbf{y}_\kappa \mid h_\kappa)}
[D_{\mathrm{KL}}(p(\cdot \mid \mathbf{y}_\kappa, h_\kappa) \,\Vert\, q(\cdot \mid
\mathbf{y}_\kappa))].$$ -/
theorem variational_mutualInfo_eq_sub_crossEntropy_add_klDiv (pSY : PMF (S × Y))
    (q : DiscreteChannel Y S) (hsupp : ∀ s y, pSY (s, y) ≠ 0 → q y s ≠ 0)
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    (mutualInfo pSY.toMeasure).toReal =
      pmfShannonEntropyReal (pSY.map Prod.fst) -
        expectedCrossEntropyReal pSY q + expectedCondKLDivReal pSY q := by
  have hmi : (mutualInfo pSY.toMeasure).toReal =
      pmfShannonEntropyReal (pSY.map Prod.fst) - condEntropyReal pSY.toMeasure := by
    have hfst :
        shannonEntropyReal pSY.toMeasure.fst = pmfShannonEntropyReal (pSY.map Prod.fst) := by
      rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, shannonEntropyReal_toMeasure]
    linarith [toReal_mutualInfo_eq pSY.toMeasure,
      shannonEntropyReal_eq_snd_add_condEntropyReal pSY.toMeasure]
  rw [hmi, condEntropyReal_toMeasure_eq, expectedCrossEntropyReal_def, expectedCondKLDivReal_def]
  have hsum :
      (∑ y : Y, ((pSY.map Prod.snd) y).toReal * condCrossEntropyReal pSY q y) =
        (∑ y : Y, if hy : pSY.map Prod.snd y ≠ 0 then
          ((pSY.map Prod.snd) y).toReal * pmfShannonEntropyReal (posteriorPMF pSY y hy)
        else 0) +
        (∑ y : Y, if hy : pSY.map Prod.snd y ≠ 0 then
          ((pSY.map Prod.snd) y).toReal *
            ∑ s : S, (posteriorPMF pSY y hy s).toReal *
              Real.log ((posteriorPMF pSY y hy s).toReal / (q y s).toReal)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : pSY.map Prod.snd y = 0
    · simp [hy]
    · rw [dite_eq_left hy, dite_eq_left hy, condCrossEntropyReal_eq_entropy_add_kl pSY q hsupp y hy]
      ring
  linarith

/-- **Theorem 1 (Variational Inference Lower Bound)**: under the hypotheses
of `variational_mutualInfo_eq_sub_crossEntropy_add_klDiv`,
$$I(\mathbf{s}; \mathbf{y}_\kappa \mid h_\kappa) \ge H(\mathbf{s}) -
\mathbb{E}_{p(\mathbf{y}_\kappa \mid h_\kappa)}[\mathcal{L}_{\mathrm{CE}}(\mathbf{s},
\hat{\mathbf{s}}_\kappa)].$$ -/
theorem variational_mutualInfo_lower_bound (pSY : PMF (S × Y)) (q : DiscreteChannel Y S)
    (hsupp : ∀ s y, pSY (s, y) ≠ 0 → q y s ≠ 0)
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    pmfShannonEntropyReal (pSY.map Prod.fst) - expectedCrossEntropyReal pSY q ≤
      (mutualInfo pSY.toMeasure).toReal := by
  linarith [variational_mutualInfo_eq_sub_crossEntropy_add_klDiv pSY q hsupp,
    expectedCondKLDivReal_nonneg pSY q hsupp]

/-- **Theorem 1 (Tightness / Equality Characterization)**: the variational
inference lower bound is tight if and only if the variational decoder `q y` coincides with the
true posterior `posteriorPMF pSY y hy` for every observation `y` with positive marginal mass. -/
theorem variational_mutualInfo_eq_lower_bound_iff (pSY : PMF (S × Y)) (q : DiscreteChannel Y S)
    (hsupp : ∀ s y, pSY (s, y) ≠ 0 → q y s ≠ 0)
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    (mutualInfo pSY.toMeasure).toReal =
      pmfShannonEntropyReal (pSY.map Prod.fst) - expectedCrossEntropyReal pSY q ↔
        ∀ (y : Y) (hy : pSY.map Prod.snd y ≠ 0), q y = posteriorPMF pSY y hy := by
  rw [variational_mutualInfo_eq_sub_crossEntropy_add_klDiv pSY q hsupp]
  have hiff0 :
      pmfShannonEntropyReal (pSY.map Prod.fst) - expectedCrossEntropyReal pSY q +
        expectedCondKLDivReal pSY q =
          pmfShannonEntropyReal (pSY.map Prod.fst) - expectedCrossEntropyReal pSY q ↔
        expectedCondKLDivReal pSY q = 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff0, expectedCondKLDivReal_def, Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
    split_ifs with hy
    · refine mul_nonneg ENNReal.toReal_nonneg (pmf_kl_sum_nonneg fun s hps ↦ ?_)
      rw [posteriorPMF_apply, mul_ne_zero_iff] at hps
      exact hsupp s y hps.1
    · exact le_rfl]
  refine ⟨fun h y hy ↦ ?_, fun h y _ ↦ ?_⟩
  · have h0 := h y (Finset.mem_univ y)
    rw [dite_eq_left hy, mul_eq_zero] at h0
    have hy_pos : 0 < ((pSY.map Prod.snd) y).toReal :=
      ENNReal.toReal_pos hy ((pSY.map Prod.snd).apply_ne_top y)
    have hkl := h0.resolve_left hy_pos.ne'
    exact (pmf_kl_sum_eq_zero_iff fun s hps ↦ by
      rw [posteriorPMF_apply, mul_ne_zero_iff] at hps
      exact hsupp s y hps.1).1 hkl
  · split_ifs with hy
    · rw [h y hy, pmf_kl_sum_eq_zero_iff (fun _ h ↦ h) |>.2 rfl, mul_zero]
    · rfl

/-- Ergodic (fading-averaged) variational lower bound on
$\mathbb{E}_{p(h_\kappa)}[I(\mathbf{s}; \mathbf{y}_\kappa \mid h_\kappa)]$ from Eq. (8) when the
source distribution `pS` is independent of the channel realization
`h : H`. -/
theorem ergodic_variational_mutualInfo_lower_bound {H : Type*} [Fintype H]
    (pH : PMF H) (pS : PMF S) (pSY : H → PMF (S × Y))
    (hmarg : ∀ h, (pSY h).map Prod.fst = pS)
    (q : H → DiscreteChannel Y S)
    (hsupp : ∀ h s y, pSY h (s, y) ≠ 0 → q h y s ≠ 0)
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    pmfShannonEntropyReal pS -
      ∑ h : H, (pH h).toReal * expectedCrossEntropyReal (pSY h) (q h) ≤
        ∑ h : H, (pH h).toReal * (mutualInfo (pSY h).toMeasure).toReal := by
  have hsum_ent : (∑ h : H, (pH h).toReal * pmfShannonEntropyReal pS) =
      pmfShannonEntropyReal pS := by
    rw [← Finset.sum_mul, sum_toReal_pmf_eq_one pH, one_mul]
  rw [← hsum_ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hlb := variational_mutualInfo_lower_bound (pSY h) (q h) (hsupp h)
  rwa [hmarg h] at hlb

end FiniteAlphabets

end VariationalBound

/-! ### Phase II Secrecy Capacity and Two-Phase Loss Identities (Eqs. 11–13) -/

section SecrecyObjective

/-- Phase II secure semantic communication loss
$L_{\mathrm{SSC}}(\mathbf{s}, \hat{\mathbf{s}}_\kappa) =
\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_B) -
\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_E)$. -/
def sscLoss (lceB lceE : ℝ) : ℝ := lceB - lceE

/-- Definitional unfolding of `sscLoss`. -/
lemma sscLoss_def (lceB lceE : ℝ) : sscLoss lceB lceE = lceB - lceE := rfl

/-- Unified two-phase training loss
$L_{\mathrm{INT}}(\mathbf{s}, \hat{\mathbf{s}}_\kappa) =
(w_1 + w_2)\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_B) -
w_2\mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_E)$ from Eq. (13). -/
def integratedLoss (w₁ w₂ lceB lceE : ℝ) : ℝ := (w₁ + w₂) * lceB - w₂ * lceE

/-- Definitional unfolding of `integratedLoss`. -/
lemma integratedLoss_def (w₁ w₂ lceB lceE : ℝ) :
    integratedLoss w₁ w₂ lceB lceE = (w₁ + w₂) * lceB - w₂ * lceE := rfl

/-- Exact algebraic decomposition of `integratedLoss` into the weighted sum of the Phase I
cross-entropy loss and the Phase II secrecy loss:
$w_1 \mathcal{L}_{\mathrm{CE}}(\mathbf{s}, \hat{\mathbf{s}}_B) +
w_2 L_{\mathrm{SSC}}(\mathbf{s}, \hat{\mathbf{s}}_\kappa) = L_{\mathrm{INT}}$. -/
theorem integratedLoss_eq_weighted_sum (w₁ w₂ lceB lceE : ℝ) :
    w₁ * lceB + w₂ * sscLoss lceB lceE = integratedLoss w₁ w₂ lceB lceE := by
  rw [sscLoss_def, integratedLoss_def]
  ring

/-- Cancellation of source entropy $H(\mathbf{s})$ in the mutual information gap
$I(\mathbf{s}; \mathbf{y}_B \mid h_B) - I(\mathbf{s}; \mathbf{y}_E \mid h_E)$ between Bob and
Eve when both observe the same source law. -/
theorem mutualInfo_diff_eq_neg_sscLoss_add_klDiv {S YB YE : Type*}
    [Fintype S] [Fintype YB] [Fintype YE]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace YB] [MeasurableSingletonClass YB]
    [MeasurableSpace YE] [MeasurableSingletonClass YE]
    (pSY_B : PMF (S × YB)) (pSY_E : PMF (S × YE))
    (hsame : pSY_B.map Prod.fst = pSY_E.map Prod.fst)
    (qB : DiscreteChannel YB S) (qE : DiscreteChannel YE S)
    (hsuppB : ∀ s y, pSY_B (s, y) ≠ 0 → qB y s ≠ 0)
    (hsuppE : ∀ s y, pSY_E (s, y) ≠ 0 → qE y s ≠ 0) :
    (mutualInfo pSY_B.toMeasure).toReal - (mutualInfo pSY_E.toMeasure).toReal =
      -sscLoss (expectedCrossEntropyReal pSY_B qB) (expectedCrossEntropyReal pSY_E qE) +
        expectedCondKLDivReal pSY_B qB - expectedCondKLDivReal pSY_E qE := by
  have hB := variational_mutualInfo_eq_sub_crossEntropy_add_klDiv pSY_B qB hsuppB
  have hE := variational_mutualInfo_eq_sub_crossEntropy_add_klDiv pSY_E qE hsuppE
  rw [hsame] at hB
  rw [sscLoss_def]
  linarith

/-- Ergodic secrecy capacity
$C_s = \mathbb{E}_{p(h_B, h_E)}\{[C_B(h_B) - C_E(h_E)]^+\}$ from Eq. (11) over discrete fading
states `(hB, hE) : HB × HE`. -/
noncomputable def ergodicSecrecyCapacity {HB HE : Type*} [Fintype HB] [Fintype HE]
    (pH : PMF (HB × HE)) (cB : HB → ℝ) (cE : HE → ℝ) : ℝ :=
  ∑ h : HB × HE, (pH h).toReal * posPart (cB h.1 - cE h.2)

/-- Definitional unfolding of `ergodicSecrecyCapacity`. -/
lemma ergodicSecrecyCapacity_def {HB HE : Type*} [Fintype HB] [Fintype HE]
    (pH : PMF (HB × HE)) (cB : HB → ℝ) (cE : HE → ℝ) :
    ergodicSecrecyCapacity pH cB cE =
      ∑ h : HB × HE, (pH h).toReal * posPart (cB h.1 - cE h.2) := rfl

/-- Ergodic secrecy capacity is always nonnegative. -/
theorem ergodicSecrecyCapacity_nonneg {HB HE : Type*} [Fintype HB] [Fintype HE]
    (pH : PMF (HB × HE)) (cB : HB → ℝ) (cE : HE → ℝ) :
    0 ≤ ergodicSecrecyCapacity pH cB cE := by
  rw [ergodicSecrecyCapacity_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_max_right _ 0)

/-- When Bob's and Eve's variational decoders coincide with their respective true posteriors,
each state's secrecy rate $[C_B(h_B) - C_E(h_E)]^+$ equals
$-[\mathbb{E}[L_{\mathrm{SSC}}]]^-$. -/
theorem ergodicSecrecyCapacity_eq_negPart_of_tight {S YB YE HB HE : Type*}
    [Fintype S] [Fintype YB] [Fintype YE] [Fintype HB] [Fintype HE]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace YB] [MeasurableSingletonClass YB]
    [MeasurableSpace YE] [MeasurableSingletonClass YE]
    (pH : PMF (HB × HE)) (pS : PMF S)
    (pSY_B : HB → PMF (S × YB)) (pSY_E : HE → PMF (S × YE))
    (hmargB : ∀ hB, (pSY_B hB).map Prod.fst = pS)
    (hmargE : ∀ hE, (pSY_E hE).map Prod.fst = pS)
    (qB : HB → DiscreteChannel YB S) (qE : HE → DiscreteChannel YE S)
    (hsuppB : ∀ hB s y, pSY_B hB (s, y) ≠ 0 → qB hB y s ≠ 0)
    (hsuppE : ∀ hE s y, pSY_E hE (s, y) ≠ 0 → qE hE y s ≠ 0)
    (htightB : ∀ hB y (hy : (pSY_B hB).map Prod.snd y ≠ 0),
      qB hB y = posteriorPMF (pSY_B hB) y hy)
    (htightE : ∀ hE y (hy : (pSY_E hE).map Prod.snd y ≠ 0),
      qE hE y = posteriorPMF (pSY_E hE) y hy) :
    ergodicSecrecyCapacity pH
        (fun hB ↦ (mutualInfo (pSY_B hB).toMeasure).toReal)
        (fun hE ↦ (mutualInfo (pSY_E hE).toMeasure).toReal) =
      ∑ h : HB × HE, (pH h).toReal *
        (-negPart (sscLoss
          (expectedCrossEntropyReal (pSY_B h.1) (qB h.1))
          (expectedCrossEntropyReal (pSY_E h.2) (qE h.2)))) := by
  rw [ergodicSecrecyCapacity_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hB := (variational_mutualInfo_eq_lower_bound_iff (pSY_B h.1) (qB h.1) (hsuppB h.1)).2
    (htightB h.1)
  have hE := (variational_mutualInfo_eq_lower_bound_iff (pSY_E h.2) (qE h.2) (hsuppE h.2)).2
    (htightE h.2)
  rw [hmargB h.1] at hB
  rw [hmargE h.2] at hE
  have hdiff : (mutualInfo (pSY_B h.1).toMeasure).toReal -
      (mutualInfo (pSY_E h.2).toMeasure).toReal =
      -sscLoss (expectedCrossEntropyReal (pSY_B h.1) (qB h.1))
        (expectedCrossEntropyReal (pSY_E h.2) (qE h.2)) := by
    rw [sscLoss_def]
    linarith
  rw [hdiff, posPart_eq_neg_negPart_neg, neg_neg]

end SecrecyObjective

/-! ### Backpropagation Gradient Chain Rule Across the Fading Channel (Eq. 10) -/

section BackpropGradient

/-- Fréchet derivative of the block-fading channel map $\mathbf{x} \mapsto \sqrt{P} h_\kappa
\mathbf{x} + \mathbf{w}_\kappa$ at any symbol vector `x : Fin M → ℂ` is scalar multiplication by
$\sqrt{P} h_\kappa$. -/
theorem hasFDerivAt_wiretapChannelOutput {M : ℕ} (P : ℝ) (h : ℂ) (w : Fin M → ℂ)
    (x : Fin M → ℂ) :
    HasFDerivAt (fun x' ↦ wiretapChannelOutput P h x' w)
      (((Real.sqrt P : ℂ) * h) • ContinuousLinearMap.id ℂ (Fin M → ℂ)) x := by
  have hid : HasFDerivAt (fun x' : Fin M → ℂ ↦ x') (ContinuousLinearMap.id ℂ (Fin M → ℂ)) x :=
    hasFDerivAt_id x
  simp_rw [wiretapChannelOutput_def]
  simpa using (hid.const_smul ((Real.sqrt P : ℂ) * h)).add_const w

/-- Chain rule for the encoder parameter derivative of the composite semantic loss
$\bm{\alpha} \mapsto \mathcal{L}(\hat{\mathbf{s}}_\kappa(\sqrt{P} h_\kappa \mathbf{x}(\bm{\alpha})
+ \mathbf{w}_\kappa))$ across the block-fading channel (Eq. 10). -/
theorem hasFDerivAt_semanticLoss_encoder {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℂ Θ]
    {M : ℕ} (P : ℝ) (h : ℂ) (w : Fin M → ℂ)
    (enc : Θ → (Fin M → ℂ)) (decLoss : (Fin M → ℂ) → ℂ)
    {α : Θ} {fEnc : Θ →L[ℂ] (Fin M → ℂ)} {fDec : (Fin M → ℂ) →L[ℂ] ℂ}
    (henc : HasFDerivAt enc fEnc α)
    (hdec : HasFDerivAt decLoss fDec (wiretapChannelOutput P h (enc α) w)) :
    HasFDerivAt (fun α' ↦ decLoss (wiretapChannelOutput P h (enc α') w))
      (((Real.sqrt P : ℂ) * h) • (fDec.comp fEnc)) α := by
  have hchan := (hasFDerivAt_wiretapChannelOutput P h w (enc α)).comp α henc
  have hcomp := hdec.comp α hchan
  refine hcomp.congr_fderiv ?_
  ext v
  simp

/-- Unit-power (`P = 1`) specialization of `hasFDerivAt_semanticLoss_encoder`, recovering the
factor $h_\kappa$ in Eq. (10) verbatim. -/
theorem hasFDerivAt_semanticLoss_encoder_unitPower {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℂ Θ] {M : ℕ} (h : ℂ) (w : Fin M → ℂ)
    (enc : Θ → (Fin M → ℂ)) (decLoss : (Fin M → ℂ) → ℂ)
    {α : Θ} {fEnc : Θ →L[ℂ] (Fin M → ℂ)} {fDec : (Fin M → ℂ) →L[ℂ] ℂ}
    (henc : HasFDerivAt enc fEnc α)
    (hdec : HasFDerivAt decLoss fDec (wiretapChannelOutput 1 h (enc α) w)) :
    HasFDerivAt (fun α' ↦ decLoss (wiretapChannelOutput 1 h (enc α') w))
      (h • (fDec.comp fEnc)) α := by
  simpa using hasFDerivAt_semanticLoss_encoder 1 h w enc decLoss henc hdec

end BackpropGradient

/-! ### Intended-Domain Non-Vacuity Witness on a Binary Wire-Tap Semantic Channel -/

section NonVacuity

private lemma ennreal_eq_of_toReal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : a.toReal = b.toReal) : a = b :=
  (ENNReal.toReal_eq_toReal_iff' ha hb).1 h

private noncomputable def witnessJointBob : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun z : Bool × Bool ↦
      match z with
      | (true, true) => (3 : ℝ≥0∞) / 8
      | (true, false) => (1 : ℝ≥0∞) / 8
      | (false, true) => (1 : ℝ≥0∞) / 8
      | (false, false) => (3 : ℝ≥0∞) / 8)
    (by
      apply ennreal_eq_of_toReal (ENNReal.sum_ne_top.mpr fun z _ ↦ by
        rcases z with ⟨_ | _, _ | _⟩ <;> simp [ENNReal.div_eq_top]) ENNReal.one_ne_top
      rw [ENNReal.toReal_sum fun z _ ↦ by
        rcases z with ⟨_ | _, _ | _⟩ <;> simp [ENNReal.div_eq_top],
        Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num)

private noncomputable def witnessJointEve : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun _ : Bool × Bool ↦ (1 : ℝ≥0∞) / 4)
    (by
      apply ennreal_eq_of_toReal (ENNReal.sum_ne_top.mpr fun _ _ ↦ by simp) ENNReal.one_ne_top
      rw [ENNReal.toReal_sum fun _ _ ↦ by simp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num)

private noncomputable def witnessVariationalDecoder : DiscreteChannel Bool Bool :=
  fun y ↦ PMF.ofFintype
    (fun s : Bool ↦ if s = y then (2 : ℝ≥0∞) / 3 else (1 : ℝ≥0∞) / 3)
    (by
      apply ennreal_eq_of_toReal (ENNReal.sum_ne_top.mpr fun s _ ↦ by
        by_cases h : s = y <;> simp [h, ENNReal.div_eq_top]) ENNReal.one_ne_top
      rw [ENNReal.toReal_sum fun s _ ↦ by by_cases h : s = y <;> simp [h, ENNReal.div_eq_top]]
      cases y <;>
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one] <;>
        norm_num)

private lemma witnessJointBob_snd_apply (y : Bool) :
    witnessJointBob.map Prod.snd y = (1 : ℝ≥0∞) / 2 := by
  apply ennreal_eq_of_toReal ((witnessJointBob.map Prod.snd).apply_ne_top y) (by simp)
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases y <;>
    · simp only [Fintype.sum_bool, witnessJointBob, PMF.ofFintype_apply, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, zero_add, add_zero]
      rw [ENNReal.toReal_add (by simp [ENNReal.div_eq_top]) (by simp [ENNReal.div_eq_top])]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num

private lemma witnessJointBob_fst_apply (s : Bool) :
    witnessJointBob.map Prod.fst s = (1 : ℝ≥0∞) / 2 := by
  apply ennreal_eq_of_toReal ((witnessJointBob.map Prod.fst).apply_ne_top s) (by simp)
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases s <;>
    · simp only [Fintype.sum_bool, witnessJointBob, PMF.ofFintype_apply, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, zero_add, add_zero]
      rw [ENNReal.toReal_add (by simp [ENNReal.div_eq_top]) (by simp [ENNReal.div_eq_top])]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num

private lemma witnessJointEve_fst_apply (s : Bool) :
    witnessJointEve.map Prod.fst s = (1 : ℝ≥0∞) / 2 := by
  apply ennreal_eq_of_toReal ((witnessJointEve.map Prod.fst).apply_ne_top s) (by simp)
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases s <;>
    · simp only [Fintype.sum_bool, witnessJointEve, PMF.ofFintype_apply, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, zero_add, add_zero]
      rw [ENNReal.toReal_add (by simp) (by simp)]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num

private lemma expectedCondKLDivReal_witnessJointBob_pos :
    0 < expectedCondKLDivReal witnessJointBob witnessVariationalDecoder := by
  rw [expectedCondKLDivReal_def, Fintype.sum_bool]
  have hyT : witnessJointBob.map Prod.snd true ≠ 0 := by
    rw [witnessJointBob_snd_apply]; simp
  have hyF : witnessJointBob.map Prod.snd false ≠ 0 := by
    rw [witnessJointBob_snd_apply]; simp
  rw [dite_eq_left hyT, dite_eq_left hyF, Fintype.sum_bool, Fintype.sum_bool]
  have hmT : (witnessJointBob.map Prod.snd true).toReal = 1 / 2 := by
    rw [witnessJointBob_snd_apply]; norm_num
  have hmF : (witnessJointBob.map Prod.snd false).toReal = 1 / 2 := by
    rw [witnessJointBob_snd_apply]; norm_num
  have hpTT : (posteriorPMF witnessJointBob true hyT true).toReal = 3 / 4 := by
    rw [toReal_posteriorPMF_apply, hmT]; simp [witnessJointBob]; norm_num
  have hpFT : (posteriorPMF witnessJointBob true hyT false).toReal = 1 / 4 := by
    rw [toReal_posteriorPMF_apply, hmT]; simp [witnessJointBob]; norm_num
  have hpTF : (posteriorPMF witnessJointBob false hyF true).toReal = 1 / 4 := by
    rw [toReal_posteriorPMF_apply, hmF]; simp [witnessJointBob]; norm_num
  have hpFF : (posteriorPMF witnessJointBob false hyF false).toReal = 3 / 4 := by
    rw [toReal_posteriorPMF_apply, hmF]; simp [witnessJointBob]; norm_num
  have hqTT : (witnessVariationalDecoder true true).toReal = 2 / 3 := by
    simp [witnessVariationalDecoder]
  have hqFT : (witnessVariationalDecoder true false).toReal = 1 / 3 := by
    simp [witnessVariationalDecoder]
  have hqTF : (witnessVariationalDecoder false true).toReal = 1 / 3 := by
    simp [witnessVariationalDecoder]
  have hqFF : (witnessVariationalDecoder false false).toReal = 2 / 3 := by
    simp [witnessVariationalDecoder]
  rw [hmT, hmF, hpTT, hpFT, hpTF, hpFF, hqTT, hqFT, hqTF, hqFF]
  have hsub : ∀ s : Bool, (posteriorPMF witnessJointBob true hyT) s ≠ 0 →
      witnessVariationalDecoder true s ≠ 0 := fun s _ ↦ by
    cases s <;> simp [witnessVariationalDecoder]
  have hne : witnessVariationalDecoder true ≠ posteriorPMF witnessJointBob true hyT := by
    intro heq
    have h := congrArg (fun p : PMF Bool ↦ (p true).toReal) heq
    rw [hqTT, hpTT] at h
    norm_num at h
  have hge := pmf_kl_sum_nonneg hsub
  have hne0 : (∑ s : Bool, (posteriorPMF witnessJointBob true hyT s).toReal *
      Real.log ((posteriorPMF witnessJointBob true hyT s).toReal /
        (witnessVariationalDecoder true s).toReal)) ≠ 0 := by
    rwa [ne_eq, pmf_kl_sum_eq_zero_iff hsub]
  rw [Fintype.sum_bool, hpTT, hpFT, hqTT, hqFT] at hge hne0
  have hkl1 := lt_of_le_of_ne hge (Ne.symm hne0)
  linarith

private lemma mutualInfo_witnessJointEve_eq_zero :
    (mutualInfo witnessJointEve.toMeasure).toReal = 0 := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    apply ennreal_eq_of_toReal (by simp) (ENNReal.mul_ne_top (by simp) (by simp))
    simp
    norm_num
  have hprod : witnessJointEve.toMeasure =
      (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure := by
    refine Measure.prod_eq (fun s t hs ht ↦ ?_) |>.symm
    rw [witnessJointEve.toMeasure_apply (hs.prod ht),
      (PMF.uniformFintype Bool).toMeasure_apply hs,
      (PMF.uniformFintype Bool).toMeasure_apply ht,
      tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    by_cases hsT : true ∈ s <;> by_cases hsF : false ∈ s <;>
      by_cases htT : true ∈ t <;> by_cases htF : false ∈ t <;>
      simp [witnessJointEve, hsT, hsF, htT, htF, h4] <;> ring
  rw [hprod, mutualInfo_prod, ENNReal.toReal_zero]

/-- Concrete intended-domain non-vacuity witness on a binary wire-tap semantic channel (`Bool`
messages and observations, main channel crossover `1/4`, completely noisy eavesdropper channel
crossover `1/2`, and imperfect variational decoder crossover `1/3`):
1. Bob and Eve observe the same uniform source law `PMF.uniformFintype Bool`;
2. Every hypothesis of `variational_mutualInfo_lower_bound` holds for Bob's variational decoder,
   with a strictly positive variational KL gap `0 < expectedCondKLDivReal`;
3. Eve's mutual information vanishes (`0`) while Bob's mutual information and single-state
   secrecy capacity are strictly positive. -/
theorem exists_wiretap_variational_secrecy_witness :
    ∃ (pSY_B pSY_E : PMF (Bool × Bool)) (qB : DiscreteChannel Bool Bool),
      pSY_B.map Prod.fst = pSY_E.map Prod.fst ∧
      (∀ s y, pSY_B (s, y) ≠ 0 → qB y s ≠ 0) ∧
      0 < expectedCondKLDivReal pSY_B qB ∧
      pmfShannonEntropyReal (pSY_B.map Prod.fst) - expectedCrossEntropyReal pSY_B qB <
        (mutualInfo pSY_B.toMeasure).toReal ∧
      (mutualInfo pSY_E.toMeasure).toReal = 0 ∧
      0 < posPart ((mutualInfo pSY_B.toMeasure).toReal - (mutualInfo pSY_E.toMeasure).toReal) := by
  refine ⟨witnessJointBob, witnessJointEve, witnessVariationalDecoder, ?_, ?_,
    expectedCondKLDivReal_witnessJointBob_pos, ?_, mutualInfo_witnessJointEve_eq_zero, ?_⟩
  · ext s
    rw [witnessJointBob_fst_apply, witnessJointEve_fst_apply]
  · intro s y _
    cases s <;> cases y <;> simp [witnessVariationalDecoder]
  · have heq := variational_mutualInfo_eq_sub_crossEntropy_add_klDiv witnessJointBob
      witnessVariationalDecoder (fun s y _ ↦ by
        cases s <;> cases y <;> simp [witnessVariationalDecoder])
    linarith [expectedCondKLDivReal_witnessJointBob_pos]
  · rw [mutualInfo_witnessJointEve_eq_zero, sub_zero, posPart_def, lt_max_iff]
    left
    have hnot : witnessJointBob.toMeasure ≠
        witnessJointBob.toMeasure.fst.prod witnessJointBob.toMeasure.snd := by
      intro heq
      have h1 := congrArg (fun m : Measure (Bool × Bool) ↦ m {(true, true)}) heq
      rw [← Set.singleton_prod_singleton, Measure.prod_prod,
        Measure.fst_apply (measurableSet_singleton _),
        Measure.snd_apply (measurableSet_singleton _), Set.singleton_prod_singleton] at h1
      have hm1 : witnessJointBob.toMeasure {(true, true)} = 3 / 8 := by
        rw [witnessJointBob.toMeasure_apply_singleton _ (measurableSet_singleton _)]
        simp [witnessJointBob]
      have hfst : witnessJointBob.toMeasure (Prod.fst ⁻¹' {true}) = 1 / 2 := by
        rw [Measure.fst_apply (measurableSet_singleton _) |>.symm, Measure.fst,
          PMF.toMeasure_map _ _ measurable_fst,
          (witnessJointBob.map Prod.fst).toMeasure_apply_singleton _ (measurableSet_singleton _),
          witnessJointBob_fst_apply]
      have hsnd : witnessJointBob.toMeasure (Prod.snd ⁻¹' {true}) = 1 / 2 := by
        rw [Measure.snd_apply (measurableSet_singleton _) |>.symm, Measure.snd,
          PMF.toMeasure_map _ _ measurable_snd,
          (witnessJointBob.map Prod.snd).toMeasure_apply_singleton _ (measurableSet_singleton _),
          witnessJointBob_snd_apply]
      rw [hm1, hfst, hsnd] at h1
      have hneq := congrArg ENNReal.toReal h1
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hneq
      norm_num at hneq
    have hmi_ne : mutualInfo witnessJointBob.toMeasure ≠ 0 := by
      rwa [ne_eq, mutualInfo_eq_zero_iff]
    exact ENNReal.toReal_pos hmi_ne (mutualInfo_ne_top_of_fintype witnessJointBob.toMeasure)

end NonVacuity

end Papers.arxiv_2408_02095
