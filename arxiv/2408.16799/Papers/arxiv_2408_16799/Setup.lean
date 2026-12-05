module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takashi Takahashi, "Replica Analysis for Ensemble Techniques in Variable Selection",
arXiv:2408.16799 (v1), https://arxiv.org/abs/2408.16799 (published in J. Phys. Soc. Jpn. 94,
031011 (2025), DOI: 10.7566/JPSJ.94.031011). Original paper copyright (c) 2024 Takashi Takahashi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-!
# Problem Setup for Ensemble Variable Selection (SS and dKO)

Formalizes Section 2 (`\label{section: setup}`, lines 149–242) of Takashi Takahashi,
*Replica Analysis for Ensemble Techniques in Variable Selection* (`arXiv:2408.16799v1`): the
Gauss-Bernoulli prior and linear observation model, stability selection (SS) via
$\ell_1$-regularized bootstrap regression, derandomized knockoff (dKO) regression and knockoff
symmetries, randomized selection probabilities, and empirical true-positive and false-discovery
rates.

## Main declarations

- **Data generation process**: `Papers.arxiv_2408_16799.gaussBernoulliMeasure`,
  `Papers.arxiv_2408_16799.isProbabilityMeasure_gaussBernoulliMeasure`,
  `Papers.arxiv_2408_16799.integral_gaussBernoulliMeasure`,
  `Papers.arxiv_2408_16799.integral_id_gaussBernoulliMeasure`,
  `Papers.arxiv_2408_16799.integral_sq_gaussBernoulliMeasure`,
  `Papers.arxiv_2408_16799.measureReal_ne_zero_gaussBernoulliMeasure`,
  `Papers.arxiv_2408_16799.measureReal_singleton_zero_gaussBernoulliMeasure`,
  `Papers.arxiv_2408_16799.linearResponse`, `Papers.arxiv_2408_16799.trueSupport`,
  `Papers.arxiv_2408_16799.selectedSupport`, `Papers.arxiv_2408_16799.selectedSupport_antitone`.
- **Stability selection (SS)**: `Papers.arxiv_2408_16799.ssCost`,
  `Papers.arxiv_2408_16799.ssCost_resample_eq_sum_resampleCount`,
  `Papers.arxiv_2408_16799.ssCost_nonneg`, `Papers.arxiv_2408_16799.convexOn_ssCost`,
  `Papers.arxiv_2408_16799.exists_isMinOn_ssCost`, `Papers.arxiv_2408_16799.ssCostSource`,
  `Papers.arxiv_2408_16799.erratum_ssCost_sum_limit_ne`,
  `Papers.arxiv_2408_16799.measureReal_one_le_resampleCount_fin`,
  `Papers.arxiv_2408_16799.one_sub_exp_neg_div_le_one_sub_pow`,
  `Papers.arxiv_2408_16799.tendsto_one_sub_one_sub_inv_pow`.
- **Derandomized knockoff (dKO) and selection probability**: `Papers.arxiv_2408_16799.dkoCost`,
  `Papers.arxiv_2408_16799.dkoCost_nonneg`, `Papers.arxiv_2408_16799.convexOn_dkoCost`,
  `Papers.arxiv_2408_16799.exists_isMinOn_dkoCost`,
  `Papers.arxiv_2408_16799.dkoCost_neg_knockoff`, `Papers.arxiv_2408_16799.dkoCost_swap_coord`,
  `Papers.arxiv_2408_16799.lcdStat`, `Papers.arxiv_2408_16799.vanillaKnockoffSupport`,
  `selectionProb`, `selectionProb_eq_measureReal`,
  `selectionProb_nonneg`, `selectionProb_le_one`,
  `Papers.arxiv_2408_16799.selectionProb_mem_Icc`.
- **Empirical TPR and FDR**: `Papers.arxiv_2408_16799.empiricalTPR`,
  `Papers.arxiv_2408_16799.empiricalFDR`,
  `Papers.arxiv_2408_16799.selectedSupport_eq_disjointUnion`,
  `Papers.arxiv_2408_16799.card_selectedSupport_eq_add`,
  `Papers.arxiv_2408_16799.empiricalTPR_nonneg`, `Papers.arxiv_2408_16799.empiricalTPR_le_one`,
  `Papers.arxiv_2408_16799.empiricalFDR_nonneg`, `Papers.arxiv_2408_16799.empiricalFDR_le_one`,
  `Papers.arxiv_2408_16799.empiricalTPR_anti_threshold`,
  `Papers.arxiv_2408_16799.one_sub_empiricalFDR_eq_precision`,
  `Papers.arxiv_2408_16799.exists_nontrivial_empiricalFDR_fin_two`,
  `Papers.arxiv_2408_16799.exists_nontrivial_empiricalTPR_fin_two`.

## Source correspondence

Source: `main.tex` (Section 2,
lines 149–242):

- Eqs. (156)–(165): `gaussBernoulliMeasure`, `linearResponse`, `trueSupport`.
- Eq. (171): `selectedSupport`.
- Eqs. `\eqref{eq: estimator SS}`–`\eqref{eq: cost function SS}` (lines 177–192): `ssCost`,
  `ssCost_resample_eq_sum_resampleCount`, `convexOn_ssCost`, `exists_isMinOn_ssCost`,
  `selectionProb`, `measureReal_one_le_resampleCount_fin`, `one_sub_exp_neg_div_le_one_sub_pow`,
  `tendsto_one_sub_one_sub_inv_pow`.
- Eqs. `\eqref{eq: estimator dKO}`–`\eqref{eq: cost function dKO}` (lines 197–217): `dkoCost`,
  `convexOn_dkoCost`, `exists_isMinOn_dkoCost`, `dkoCost_neg_knockoff`, `dkoCost_swap_coord`,
  `lcdStat`, `vanillaKnockoffSupport`, `selectionProb`.
- Eqs. (225)–(241): `empiricalTPR`, `empiricalFDR`.

## Formalization Notes

- **Line 182**: The source formula writes the upper summation
  index of the bootstrap loss as `M` rather than the bootstrap sample size `M_B` introduced on
  line 177. When `M < M_B`, the `M`-term sum (`ssCostSource`) drops the remaining `M_B - M`
  bootstrap observations and shifts the unique lasso minimizer (`erratum_ssCost_sum_limit_ne`
  on `N = 1, M = 1, M_B = 2`).
-/

@[expose] public section

namespace Papers.arxiv_2408_16799

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## Section 2.1: Data Generation Process -/

section DataGeneration

/-- The Gauss-Bernoulli prior measure $\rho\,\mathcal{N}(0, 1) + (1 - \rho)\,\delta_0$ on
$\mathbb{R}$ with sparsity parameter $\rho$. -/
noncomputable def gaussBernoulliMeasure (ρ : ℝ) : Measure ℝ :=
  ENNReal.ofReal ρ • gaussianReal 0 1 + ENNReal.ofReal (1 - ρ) • Measure.dirac 0

/-- Defining formula for `Papers.arxiv_2408_16799.gaussBernoulliMeasure`. -/
lemma gaussBernoulliMeasure_def (ρ : ℝ) :
    gaussBernoulliMeasure ρ =
      ENNReal.ofReal ρ • gaussianReal 0 1 + ENNReal.ofReal (1 - ρ) • Measure.dirac 0 :=
  rfl

/-- For $\rho \in [0, 1]$, `Papers.arxiv_2408_16799.gaussBernoulliMeasure` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_gaussBernoulliMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (gaussBernoulliMeasure ρ) := by
  refine ⟨?_⟩
  have h1 : 0 ≤ ρ := hρ.1
  have h2 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  rw [gaussBernoulliMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h1 h2]
  simp

/-- Integration of a `gaussianReal 0 1`-integrable real function against
`Papers.arxiv_2408_16799.gaussBernoulliMeasure` for $\rho \in [0, 1]$. -/
theorem integral_gaussBernoulliMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    ∫ x, f x ∂gaussBernoulliMeasure ρ =
      ρ * ∫ x, f x ∂gaussianReal 0 1 + (1 - ρ) * f 0 := by
  have hdirac : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  rw [gaussBernoulliMeasure_def,
    integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
      (hdirac.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hρ.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hρ.2)]

/-- The first moment of `Papers.arxiv_2408_16799.gaussBernoulliMeasure` vanishes for
$\rho \in [0, 1]$. -/
theorem integral_id_gaussBernoulliMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    ∫ x, x ∂gaussBernoulliMeasure ρ = 0 := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_gaussBernoulliMeasure hρ hid, integral_id_gaussianReal]
  ring

/-- The second moment of `Papers.arxiv_2408_16799.gaussBernoulliMeasure` equals $\rho$ for
$\rho \in [0, 1]$. -/
theorem integral_sq_gaussBernoulliMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    ∫ x, x ^ 2 ∂gaussBernoulliMeasure ρ = ρ := by
  have hmem2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
  have hvar : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
  rw [integral_gaussBernoulliMeasure hρ hsq, hvar]
  ring

/-- Under `Papers.arxiv_2408_16799.gaussBernoulliMeasure`, the event $\{w \neq 0\}$ has
probability $\rho$ for $\rho \in [0, 1]$. -/
theorem measureReal_ne_zero_gaussBernoulliMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    (gaussBernoulliMeasure ρ).real {w : ℝ | w ≠ 0} = ρ := by
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hmeas0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hcomp : {w : ℝ | w ≠ 0} = ({0} : Set ℝ)ᶜ := by ext w; simp
  have hgauss_ne : (gaussianReal 0 1) {w : ℝ | w ≠ 0} = 1 := by
    rw [hcomp, measure_compl hmeas0 (measure_ne_top _ _), measure_univ, measure_singleton,
      tsub_zero]
  have hdirac_ne : (Measure.dirac (0 : ℝ)) {w : ℝ | w ≠ 0} = 0 := by
    rw [hcomp, Measure.dirac_apply' _ hmeas0.compl]
    simp
  rw [gaussBernoulliMeasure_def, Measure.real, add_apply, smul_apply, smul_apply, hgauss_ne,
    hdirac_ne, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hρ.1]

/-- Under `Papers.arxiv_2408_16799.gaussBernoulliMeasure`, the atom $\{0\}$ has probability
$1 - \rho$ for $\rho \in [0, 1]$. -/
theorem measureReal_singleton_zero_gaussBernoulliMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    (gaussBernoulliMeasure ρ).real {0} = 1 - ρ := by
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hgauss0 : (gaussianReal 0 1) {0} = 0 := measure_singleton 0
  have hdirac0 : (Measure.dirac (0 : ℝ)) {0} = 1 := by simp
  rw [gaussBernoulliMeasure_def, Measure.real, add_apply, smul_apply, smul_apply, hgauss0,
    hdirac0, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hρ.2)]

/-- Linear measurement response $y_\mu = \bm{x}_\mu \cdot \bm{w}_0 + \varepsilon_\mu$. -/
noncomputable def linearResponse {M N : ℕ} (X : Fin M → Fin N → ℝ) (w₀ : Fin N → ℝ)
    (ε : Fin M → ℝ) (μ : Fin M) : ℝ :=
  dotProduct (X μ) w₀ + ε μ

/-- Defining formula for `Papers.arxiv_2408_16799.linearResponse`. -/
lemma linearResponse_def {M N : ℕ} (X : Fin M → Fin N → ℝ) (w₀ : Fin N → ℝ) (ε : Fin M → ℝ)
    (μ : Fin M) : linearResponse X w₀ ε μ = dotProduct (X μ) w₀ + ε μ := rfl

/-- The true active support $\mathcal{S} = \{i \in [N] \mid w_{0,i} \neq 0\}$. -/
noncomputable def trueSupport {N : ℕ} (w₀ : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i ↦ w₀ i ≠ 0)

/-- Defining formula for `Papers.arxiv_2408_16799.trueSupport`. -/
lemma trueSupport_def {N : ℕ} (w₀ : Fin N → ℝ) :
    trueSupport w₀ = Finset.univ.filter (fun i ↦ w₀ i ≠ 0) := rfl

/-- Membership characterization for `Papers.arxiv_2408_16799.trueSupport`. -/
@[simp]
lemma mem_trueSupport {N : ℕ} {w₀ : Fin N → ℝ} {i : Fin N} : i ∈ trueSupport w₀ ↔ w₀ i ≠ 0 := by
  simp [trueSupport_def]

/-- The selected variable support $\widehat{\mathcal{S}} = \{i \in [N] \mid \Pi_i >
\Pi_{\mathrm{th}}\}$ for a selection probability vector and threshold. -/
noncomputable def selectedSupport {N : ℕ} (selProb : Fin N → ℝ) (piTh : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i ↦ piTh < selProb i)

/-- Defining formula for `Papers.arxiv_2408_16799.selectedSupport`. -/
lemma selectedSupport_def {N : ℕ} (selProb : Fin N → ℝ) (piTh : ℝ) :
    selectedSupport selProb piTh = Finset.univ.filter (fun i ↦ piTh < selProb i) := rfl

/-- Membership characterization for `Papers.arxiv_2408_16799.selectedSupport`. -/
@[simp]
lemma mem_selectedSupport {N : ℕ} {selProb : Fin N → ℝ} {piTh : ℝ} {i : Fin N} :
    i ∈ selectedSupport selProb piTh ↔ piTh < selProb i := by
  simp [selectedSupport_def]

/-- Increasing the selection threshold shrinks `Papers.arxiv_2408_16799.selectedSupport`. -/
theorem selectedSupport_antitone {N : ℕ} (selProb : Fin N → ℝ) {piTh₁ piTh₂ : ℝ}
    (h : piTh₁ ≤ piTh₂) :
    selectedSupport selProb piTh₂ ⊆ selectedSupport selProb piTh₁ := by
  intro i hi
  rw [mem_selectedSupport] at hi ⊢
  exact lt_of_le_of_lt h hi

end DataGeneration

/-! ## Section 2.2: Stability Selection Cost, Multiplicity, and Bootstrap Inclusion -/

section ConvexityHelpers

private lemma convexOn_univ_add {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f g : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x ↦ f x + g x) :=
  ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    have h1 := hf.2 hx hy ha hb hab
    have h2 := hg.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    linarith⟩

private lemma convexOn_univ_smul {E : Type*} [AddCommMonoid E] [SMul ℝ E] {c : ℝ} (hc : 0 ≤ c)
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) : ConvexOn ℝ Set.univ (fun x ↦ c * f x) :=
  ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    have h1 := hf.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith⟩

private lemma convexOn_univ_finset_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hadd]
    exact convexOn_univ_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_univ_sub_affine_sq {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (c : ℝ) {ℓ : E → ℝ}
    (hℓ : ∀ a b : ℝ, ∀ x y : E, a + b = 1 → ℓ (a • x + b • y) = a * ℓ x + b * ℓ y) :
    ConvexOn ℝ Set.univ (fun x ↦ (c - ℓ x) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : c - ℓ (a • x + b • y) = a * (c - ℓ x) + b * (c - ℓ y) := by
    rw [hℓ a b x y hab]
    calc c - (a * ℓ x + b * ℓ y)
        = (a + b) * c - (a * ℓ x + b * ℓ y) := by rw [hab, one_mul]
      _ = a * (c - ℓ x) + b * (c - ℓ y) := by ring
  have hsq := (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).2
    (Set.mem_univ (c - ℓ x)) (Set.mem_univ (c - ℓ y)) ha hb hab
  simpa only [smul_eq_mul, hlin] using hsq

private lemma convexOn_univ_abs_affine {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {ℓ : E → ℝ} (hℓ : ∀ a b : ℝ, ∀ x y : E, ℓ (a • x + b • y) = a * ℓ x + b * ℓ y) :
    ConvexOn ℝ Set.univ (fun x ↦ |ℓ x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  dsimp only
  rw [hℓ a b x y]
  simp only [smul_eq_mul]
  calc |a * ℓ x + b * ℓ y|
      ≤ |a * ℓ x| + |b * ℓ y| := abs_add_le _ _
    _ = a * |ℓ x| + b * |ℓ y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

end ConvexityHelpers

section StabilitySelection

/-- Stability selection $\ell_1$-regularized least-squares cost function over a bootstrap sample
$(x^\ast, y^\ast)$ of size $M_B$:
$$\mathcal{L}_{\mathrm{SS}}(\bm{w}) =
\sum_{\mu=1}^{M_B} \frac{1}{2}(y_\mu^\ast - \bm{x}_\mu^\ast \cdot \bm{w})^2
+ \lambda \sum_{i=1}^N |w_i|.$$ -/
noncomputable def ssCost {M_B N : ℕ} (xStar : Fin M_B → Fin N → ℝ) (yStar : Fin M_B → ℝ)
    (lam : ℝ) (w : Fin N → ℝ) : ℝ :=
  ∑ μ : Fin M_B, (1 / 2 : ℝ) * (yStar μ - dotProduct (xStar μ) w) ^ 2 +
    lam * ∑ i : Fin N, |w i|

/-- Defining formula for `Papers.arxiv_2408_16799.ssCost`. -/
lemma ssCost_def {M_B N : ℕ} (xStar : Fin M_B → Fin N → ℝ) (yStar : Fin M_B → ℝ)
    (lam : ℝ) (w : Fin N → ℝ) :
    ssCost xStar yStar lam w =
      ∑ μ : Fin M_B, (1 / 2 : ℝ) * (yStar μ - dotProduct (xStar μ) w) ^ 2 +
        lam * ∑ i : Fin N, |w i| :=
  rfl

/-- Resampling multiplicity representation of `Papers.arxiv_2408_16799.ssCost` for a bootstrap
selection map $k : \mathrm{Fin}\,M_B \to \mathrm{Fin}\,M$. -/
theorem ssCost_resample_eq_sum_resampleCount {M M_B N : ℕ} (X : Fin M → Fin N → ℝ)
    (y : Fin M → ℝ) (k : Fin M_B → Fin M) (lam : ℝ) (w : Fin N → ℝ) :
    ssCost (fun μ ↦ X (k μ)) (fun μ ↦ y (k μ)) lam w =
      ∑ μ : Fin M, (resampleCount k μ : ℝ) * ((1 / 2 : ℝ) * (y μ - dotProduct (X μ) w) ^ 2) +
        lam * ∑ i : Fin N, |w i| := by
  rw [ssCost_def]
  congr 1
  simpa only [nsmul_eq_mul] using
    sum_comp_eq_sum_resampleCount_smul k (fun μ ↦ (1 / 2 : ℝ) * (y μ - dotProduct (X μ) w) ^ 2)

/-- For $\lambda \ge 0$, `Papers.arxiv_2408_16799.ssCost` is everywhere nonnegative. -/
theorem ssCost_nonneg {M_B N : ℕ} (xStar : Fin M_B → Fin N → ℝ) (yStar : Fin M_B → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (w : Fin N → ℝ) : 0 ≤ ssCost xStar yStar lam w := by
  rw [ssCost_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ ?_)
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  positivity

/-- For $\lambda \ge 0$, `Papers.arxiv_2408_16799.ssCost` is convex on $\mathbb{R}^N$. -/
theorem convexOn_ssCost {M_B N : ℕ} (xStar : Fin M_B → Fin N → ℝ) (yStar : Fin M_B → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) : ConvexOn ℝ Set.univ (ssCost xStar yStar lam) := by
  have hquad : ConvexOn ℝ Set.univ
      (fun w : Fin N → ℝ ↦ ∑ μ : Fin M_B, (1 / 2 : ℝ) * (yStar μ - dotProduct (xStar μ) w) ^ 2) :=
    convexOn_univ_finset_sum Finset.univ fun μ _ ↦
      convexOn_univ_smul (by norm_num) (convexOn_univ_sub_affine_sq (yStar μ) fun a b x y _ ↦ by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul])
  have hl1 : ConvexOn ℝ Set.univ (fun w : Fin N → ℝ ↦ lam * ∑ i : Fin N, |w i|) :=
    convexOn_univ_smul hlam (convexOn_univ_finset_sum Finset.univ fun i _ ↦
      convexOn_univ_abs_affine fun a b x y ↦ rfl)
  exact (convexOn_univ_add hquad hl1).congr fun w _ ↦ (ssCost_def _ _ _ w).symm

/-- For $\lambda > 0$, `Papers.arxiv_2408_16799.ssCost` attains a global minimum on
$\mathbb{R}^N$. -/
theorem exists_isMinOn_ssCost {M_B N : ℕ} (xStar : Fin M_B → Fin N → ℝ) (yStar : Fin M_B → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ w : Fin N → ℝ, IsMinOn (ssCost xStar yStar lam) Set.univ w := by
  have hcont : Continuous (ssCost xStar yStar lam) := by unfold ssCost dotProduct; fun_prop
  have hle : ∀ w : Fin N → ℝ, lam * ‖w‖ ≤ ssCost xStar yStar lam w := by
    intro w
    have hnorm : ‖w‖ ≤ ∑ i : Fin N, |w i| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i))).2 fun i ↦ ?_
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun j ↦ |w j|) (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i)
    have hquad : 0 ≤ ∑ μ : Fin M_B, (1 / 2 : ℝ) * (yStar μ - dotProduct (xStar μ) w) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc lam * ‖w‖
        ≤ lam * ∑ i : Fin N, |w i| := mul_le_mul_of_nonneg_left hnorm hlam.le
      _ ≤ ∑ μ : Fin M_B, (1 / 2 : ℝ) * (yStar μ - dotProduct (xStar μ) w) ^ 2 +
            lam * ∑ i : Fin N, |w i| := le_add_of_nonneg_left hquad
      _ = ssCost xStar yStar lam w := (ssCost_def _ _ _ _).symm
  have hcoerc : Tendsto (ssCost xStar yStar lam) (cocompact (Fin N → ℝ)) atTop :=
    tendsto_atTop_mono hle ((tendsto_norm_cocompact_atTop (E := Fin N → ℝ)).const_mul_atTop hlam)
  obtain ⟨w, hw⟩ := hcont.exists_forall_le hcoerc
  exact ⟨w, fun z _ ↦ hw z⟩

/-- Bootstrap regression cost truncated to the first $M \le M_B$ resampled observations instead
of summing over all $M_B$ bootstrap points. -/
noncomputable def ssCostSource {M M_B N : ℕ} (hM : M ≤ M_B) (xStar : Fin M_B → Fin N → ℝ)
    (yStar : Fin M_B → ℝ) (lam : ℝ) (w : Fin N → ℝ) : ℝ :=
  ∑ μ : Fin M,
      (1 / 2 : ℝ) * (yStar (Fin.castLE hM μ) - dotProduct (xStar (Fin.castLE hM μ)) w) ^ 2 +
    lam * ∑ i : Fin N, |w i|

/-- Defining formula for `Papers.arxiv_2408_16799.ssCostSource`. -/
lemma ssCostSource_def {M M_B N : ℕ} (hM : M ≤ M_B) (xStar : Fin M_B → Fin N → ℝ)
    (yStar : Fin M_B → ℝ) (lam : ℝ) (w : Fin N → ℝ) :
    ssCostSource hM xStar yStar lam w =
      ∑ μ : Fin M,
          (1 / 2 : ℝ) * (yStar (Fin.castLE hM μ) - dotProduct (xStar (Fin.castLE hM μ)) w) ^ 2 +
        lam * ∑ i : Fin N, |w i| := rfl

/-- Counterexample showing that the $M$-truncated bootstrap cost
`Papers.arxiv_2408_16799.ssCostSource` disagrees with the full $M_B$-point bootstrap cost
`Papers.arxiv_2408_16799.ssCost`: for $N = 1$, $M = 1$, and $M_B = 2$ with a genuine bootstrap
resample from a one-point dataset and $\lambda = 1 > 0$, their values differ and their unique
minimizers shift from $7/2$ to $3$. -/
theorem erratum_ssCost_sum_limit_ne :
    ∃ (X : Fin 1 → Fin 1 → ℝ) (y : Fin 1 → ℝ) (k : Fin 2 → Fin 1) (lam : ℝ)
      (w₁ w₂ : Fin 1 → ℝ),
      0 < lam ∧
      (let xStar : Fin 2 → Fin 1 → ℝ := fun μ ↦ X (k μ)
       let yStar : Fin 2 → ℝ := fun μ ↦ y (k μ)
       ssCostSource (by decide : 1 ≤ 2) xStar yStar lam w₁ ≠ ssCost xStar yStar lam w₁ ∧
       IsMinOn (ssCostSource (by decide : 1 ≤ 2) xStar yStar lam) Set.univ w₁ ∧
       (∀ w, IsMinOn (ssCostSource (by decide : 1 ≤ 2) xStar yStar lam) Set.univ w → w = w₁) ∧
       IsMinOn (ssCost xStar yStar lam) Set.univ w₂ ∧
       (∀ w, IsMinOn (ssCost xStar yStar lam) Set.univ w → w = w₂) ∧
       w₁ ≠ w₂) := by
  let X : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let y : Fin 1 → ℝ := fun _ ↦ 4
  let k : Fin 2 → Fin 1 := fun _ ↦ 0
  let lam : ℝ := 1
  let w₁ : Fin 1 → ℝ := fun _ ↦ 3
  let w₂ : Fin 1 → ℝ := fun _ ↦ 7 / 2
  let xStar : Fin 2 → Fin 1 → ℝ := fun μ ↦ X (k μ)
  let yStar : Fin 2 → ℝ := fun μ ↦ y (k μ)
  have hsrc_eval : ∀ w : Fin 1 → ℝ,
      ssCostSource (by decide : 1 ≤ 2) xStar yStar lam w = (1 / 2 : ℝ) * (4 - w 0) ^ 2 + |w 0| :=
    fun w ↦ by simp [ssCostSource_def, xStar, yStar, X, y, k, lam, dotProduct]
  have hss_eval : ∀ w : Fin 1 → ℝ, ssCost xStar yStar lam w = (4 - w 0) ^ 2 + |w 0| := fun w ↦ by
    simp only [ssCost_def, xStar, yStar, X, y, k, lam, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, one_mul]
    ring
  have hw1_0 : w₁ 0 = 3 := rfl
  have hw2_0 : w₂ 0 = 7 / 2 := rfl
  have hmin1 : IsMinOn (ssCostSource (by decide : 1 ≤ 2) xStar yStar lam) Set.univ w₁ := by
    rw [isMinOn_univ_iff]; intro w; rw [hsrc_eval w, hsrc_eval w₁, hw1_0]
    nlinarith [le_abs_self (w 0), sq_nonneg (w 0 - 3)]
  have huniq1 :
      ∀ w, IsMinOn (ssCostSource (by decide : 1 ≤ 2) xStar yStar lam) Set.univ w → w = w₁ := by
    intro w hw
    have hle := (isMinOn_univ_iff.mp hw) w₁
    rw [hsrc_eval w, hsrc_eval w₁, hw1_0, show |(3 : ℝ)| = 3 by norm_num] at hle
    have hsq : (w 0 - 3) ^ 2 ≤ 0 := by nlinarith [le_abs_self (w 0)]
    have hw0 : w 0 = 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    ext i; fin_cases i; exact hw0
  have hmin2 : IsMinOn (ssCost xStar yStar lam) Set.univ w₂ := by
    rw [isMinOn_univ_iff]
    intro w
    rw [hss_eval w, hss_eval w₂, hw2_0, show |(7 / 2 : ℝ)| = 7 / 2 by norm_num]
    nlinarith [le_abs_self (w 0), sq_nonneg (w 0 - 7 / 2)]
  have huniq2 : ∀ w, IsMinOn (ssCost xStar yStar lam) Set.univ w → w = w₂ := by
    intro w hw
    have hle := (isMinOn_univ_iff.mp hw) w₂
    rw [hss_eval w, hss_eval w₂, hw2_0, show |(7 / 2 : ℝ)| = 7 / 2 by norm_num] at hle
    have hsq : (w 0 - 7 / 2) ^ 2 ≤ 0 := by nlinarith [le_abs_self (w 0)]
    have hw0 : w 0 = 7 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    ext i; fin_cases i; exact hw0
  refine ⟨X, y, k, lam, w₁, w₂, zero_lt_one, ?_, hmin1, huniq1, hmin2, huniq2, ?_⟩
  · rw [hsrc_eval w₁, hss_eval w₁, hw1_0]; norm_num
  · intro heq; have h0 := congrFun heq 0; rw [hw1_0, hw2_0] at h0; norm_num at h0

/-- Exact inclusion probability $1 - (1 - M^{-1})^{M_B}$ that a sample point $\mu \in
\mathrm{Fin}\,M$ is drawn at least once in $M_B$ uniform bootstrap draws. -/
theorem measureReal_one_le_resampleCount_fin {M_B M : ℕ} [NeZero M] (μ : Fin M) :
    (uniformOn (Set.univ : Set (Fin M_B → Fin M))).real
        {k : Fin M_B → Fin M | 1 ≤ resampleCount k μ} =
      1 - (1 - (M : ℝ)⁻¹) ^ M_B := by
  simpa only [Fintype.card_fin] using
    measureReal_one_le_resampleCount_uniformOn (ι := Fin M_B) (κ := Fin M) μ

/-- Non-asymptotic inclusion lower bound $1 - \exp(-M_B / M) \le 1 - (1 - M^{-1})^{M_B}$ for
$M > 0$, obtained by specializing the bootstrap multiplicity bound. -/
theorem one_sub_exp_neg_div_le_one_sub_pow {M_B M : ℕ} (hM : 0 < M) :
    1 - Real.exp (-(M_B : ℝ) / (M : ℝ)) ≤ 1 - (1 - (M : ℝ)⁻¹) ^ M_B := by
  have hne : NeZero M := ⟨hM.ne'⟩
  have hbound :=
    one_sub_exp_neg_div_le_measureReal_one_le_resampleCount (ι := Fin M_B) (κ := Fin M) (0 : Fin M)
  rw [measureReal_one_le_resampleCount_uniformOn, Fintype.card_fin, Fintype.card_fin] at hbound
  exact hbound

/-- Asymptotic bootstrap unique-sample inclusion limit: if $M_B(M) / M \to \mu_B$ as
$M \to \infty$, then $1 - (1 - M^{-1})^{M_B(M)} \to 1 - e^{-\mu_B}$. -/
theorem tendsto_one_sub_one_sub_inv_pow {M_B : ℕ → ℕ} {μ_B : ℝ}
    (h : Tendsto (fun M : ℕ ↦ (M_B M : ℝ) / (M : ℝ)) atTop (𝓝 μ_B)) :
    Tendsto (fun M : ℕ ↦ 1 - (1 - (M : ℝ)⁻¹) ^ M_B M) atTop (𝓝 (1 - Real.exp (-μ_B))) := by
  have hlog :
      Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log (1 + (-1 : ℝ) / (M : ℝ))) atTop (𝓝 (-1)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (-1)).comp tendsto_natCast_atTop_atTop
  have hexponent :
      Tendsto (fun M : ℕ ↦ ((M_B M : ℝ) / (M : ℝ)) *
          ((M : ℝ) * Real.log (1 + (-1 : ℝ) / (M : ℝ)))) atTop (𝓝 (μ_B * (-1))) :=
    h.mul hlog
  have hexp :
      Tendsto (fun M : ℕ ↦ Real.exp (((M_B M : ℝ) / (M : ℝ)) *
          ((M : ℝ) * Real.log (1 + (-1 : ℝ) / (M : ℝ))))) atTop (𝓝 (Real.exp (-μ_B))) := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.continuous_exp.tendsto (μ_B * (-1))).comp hexponent
  have hpow : Tendsto (fun M : ℕ ↦ (1 - (M : ℝ)⁻¹) ^ M_B M) atTop (𝓝 (Real.exp (-μ_B))) := by
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase : 0 < 1 - (M : ℝ)⁻¹ := by
      have hinv : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < M))
      linarith
    have h1 : 1 + (-1 : ℝ) / (M : ℝ) = 1 - (M : ℝ)⁻¹ := by ring
    have hexp_eq :
        ((M_B M : ℝ) / (M : ℝ)) * ((M : ℝ) * Real.log (1 - (M : ℝ)⁻¹)) =
          (M_B M : ℝ) * Real.log (1 - (M : ℝ)⁻¹) := by field_simp [hMpos.ne']
    rw [h1, hexp_eq, Real.exp_nat_mul, Real.exp_log hbase]
  exact tendsto_const_nhds.sub hpow

end StabilitySelection

/-! ## Section 2.2 (continued): Derandomized Knockoff, LCD, and Selection Probability -/

section DerandomizedKnockoff

/-- Derandomized knockoff $\ell_1$-regularized regression cost function over design matrix $X$,
knockoff matrix $\widetilde{X}$, and response $y$:
$$\mathcal{L}_{\mathrm{dKO}}((\bm{w}, \tilde{\bm{w}}); D, \widetilde{X}) =
\sum_{\mu=1}^M \frac{1}{2}(y_\mu - \bm{x}_\mu \cdot \bm{w} - \tilde{\bm{x}}_\mu \cdot
\tilde{\bm{w}})^2 + \lambda \sum_{i=1}^N (|w_i| + |\tilde{w}_i|).$$ -/
noncomputable def dkoCost {M N : ℕ} (X Xtilde : Fin M → Fin N → ℝ) (y : Fin M → ℝ)
    (lam : ℝ) (w wtilde : Fin N → ℝ) : ℝ :=
  ∑ μ : Fin M, (1 / 2 : ℝ) * (y μ - dotProduct (X μ) w - dotProduct (Xtilde μ) wtilde) ^ 2 +
    lam * ∑ i : Fin N, (|w i| + |wtilde i|)

/-- Defining formula for `Papers.arxiv_2408_16799.dkoCost`. -/
lemma dkoCost_def {M N : ℕ} (X Xtilde : Fin M → Fin N → ℝ) (y : Fin M → ℝ)
    (lam : ℝ) (w wtilde : Fin N → ℝ) :
    dkoCost X Xtilde y lam w wtilde =
      ∑ μ : Fin M, (1 / 2 : ℝ) * (y μ - dotProduct (X μ) w - dotProduct (Xtilde μ) wtilde) ^ 2 +
        lam * ∑ i : Fin N, (|w i| + |wtilde i|) := rfl

/-- For $\lambda \ge 0$, `Papers.arxiv_2408_16799.dkoCost` is everywhere nonnegative. -/
theorem dkoCost_nonneg {M N : ℕ} (X Xtilde : Fin M → Fin N → ℝ) (y : Fin M → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (w wtilde : Fin N → ℝ) : 0 ≤ dkoCost X Xtilde y lam w wtilde := by
  rw [dkoCost_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ ?_)
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)))
  positivity

/-- For $\lambda \ge 0$, `Papers.arxiv_2408_16799.dkoCost` is jointly convex in
$(\bm{w}, \tilde{\bm{w}}) \in \mathbb{R}^N \times \mathbb{R}^N$. -/
theorem convexOn_dkoCost {M N : ℕ} (X Xtilde : Fin M → Fin N → ℝ) (y : Fin M → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ dkoCost X Xtilde y lam p.1 p.2) := by
  have hquad : ConvexOn ℝ Set.univ
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        ∑ μ : Fin M,
          (1 / 2 : ℝ) * (y μ - dotProduct (X μ) p.1 - dotProduct (Xtilde μ) p.2) ^ 2) :=
    convexOn_univ_finset_sum Finset.univ fun μ _ ↦ by
      have hconv := convexOn_univ_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (convexOn_univ_sub_affine_sq (y μ)
          (ℓ := fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
            dotProduct (X μ) p.1 + dotProduct (Xtilde μ) p.2)
          fun a b p q _ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
              dotProduct_smul, smul_eq_mul]
            ring)
      refine hconv.congr fun p _ ↦ ?_
      simp [sub_sub]
  have hl1 : ConvexOn ℝ Set.univ
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ lam * ∑ i : Fin N, (|p.1 i| + |p.2 i|)) :=
    convexOn_univ_smul hlam (convexOn_univ_finset_sum Finset.univ fun i _ ↦
      convexOn_univ_add (convexOn_univ_abs_affine fun a b p q ↦ rfl)
        (convexOn_univ_abs_affine fun a b p q ↦ rfl))
  simpa only [dkoCost_def] using convexOn_univ_add hquad hl1

/-- For $\lambda > 0$, `Papers.arxiv_2408_16799.dkoCost` attains a global minimum on
$\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem exists_isMinOn_dkoCost {M N : ℕ} (X Xtilde : Fin M → Fin N → ℝ) (y : Fin M → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ p : (Fin N → ℝ) × (Fin N → ℝ),
      IsMinOn (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ dkoCost X Xtilde y lam q.1 q.2)
        Set.univ p := by
  have hcont : Continuous (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ dkoCost X Xtilde y lam q.1 q.2) := by
    unfold dkoCost dotProduct; fun_prop
  have hle : ∀ q : (Fin N → ℝ) × (Fin N → ℝ),
      lam * ‖q‖ ≤ dkoCost X Xtilde y lam q.1 q.2 := by
    intro q
    have hsum_nn : 0 ≤ ∑ i : Fin N, (|q.1 i| + |q.2 i|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h1 : ‖q.1‖ ≤ ∑ i : Fin N, (|q.1 i| + |q.2 i|) :=
      (pi_norm_le_iff_of_nonneg hsum_nn).2 fun i ↦ by
        simpa only [Real.norm_eq_abs] using (le_add_of_nonneg_right (abs_nonneg (q.2 i))).trans
          (Finset.single_le_sum (f := fun j ↦ |q.1 j| + |q.2 j|)
            (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
    have h2 : ‖q.2‖ ≤ ∑ i : Fin N, (|q.1 i| + |q.2 i|) :=
      (pi_norm_le_iff_of_nonneg hsum_nn).2 fun i ↦ by
        simpa only [Real.norm_eq_abs] using (le_add_of_nonneg_left (abs_nonneg (q.1 i))).trans
          (Finset.single_le_sum (f := fun j ↦ |q.1 j| + |q.2 j|)
            (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
    have hnorm : ‖q‖ ≤ ∑ i : Fin N, (|q.1 i| + |q.2 i|) := by rw [Prod.norm_def]; exact max_le h1 h2
    have hquad : 0 ≤ ∑ μ : Fin M,
        (1 / 2 : ℝ) * (y μ - dotProduct (X μ) q.1 - dotProduct (Xtilde μ) q.2) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc lam * ‖q‖
        ≤ lam * ∑ i : Fin N, (|q.1 i| + |q.2 i|) := mul_le_mul_of_nonneg_left hnorm hlam.le
      _ ≤ ∑ μ : Fin M,
            (1 / 2 : ℝ) * (y μ - dotProduct (X μ) q.1 - dotProduct (Xtilde μ) q.2) ^ 2 +
            lam * ∑ i : Fin N, (|q.1 i| + |q.2 i|) := le_add_of_nonneg_left hquad
      _ = dkoCost X Xtilde y lam q.1 q.2 := (dkoCost_def _ _ _ _ _ _).symm
  have hcoerc : Tendsto (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ dkoCost X Xtilde y lam q.1 q.2)
      (cocompact ((Fin N → ℝ) × (Fin N → ℝ))) atTop :=
    tendsto_atTop_mono hle
      ((tendsto_norm_cocompact_atTop (E := (Fin N → ℝ) × (Fin N → ℝ))).const_mul_atTop hlam)
  obtain ⟨p, hp⟩ := hcont.exists_forall_le hcoerc
  exact ⟨p, fun q _ ↦ hp q⟩

/-- Exact sign-flip equivariance of `Papers.arxiv_2408_16799.dkoCost`: negating the knockoff
matrix $\widetilde{X} \mapsto -\widetilde{X}$ and the knockoff coefficients $\tilde{\bm{w}}
\mapsto -\tilde{\bm{w}}$ leaves the cost invariant. -/
theorem dkoCost_neg_knockoff {M N : ℕ} (X Xtilde : Fin M → Fin N → ℝ) (y : Fin M → ℝ)
    (lam : ℝ) (w wtilde : Fin N → ℝ) :
    dkoCost X (-Xtilde) y lam w (-wtilde) = dkoCost X Xtilde y lam w wtilde := by
  simp only [dkoCost_def, Pi.neg_apply, neg_dotProduct_neg, abs_neg]

/-- Single-column swap equivariance of `Papers.arxiv_2408_16799.dkoCost`: exchanging column $j$
between $X$ and $\widetilde{X}$ while exchanging coordinate $j$ between $\bm{w}$ and
$\tilde{\bm{w}}$ leaves the cost unchanged. -/
theorem dkoCost_swap_coord {M N : ℕ} (X Xtilde : Fin M → Fin N → ℝ) (y : Fin M → ℝ)
    (lam : ℝ) (w wtilde : Fin N → ℝ) (j : Fin N) :
    dkoCost (fun μ ↦ Function.update (X μ) j (Xtilde μ j))
      (fun μ ↦ Function.update (Xtilde μ) j (X μ j)) y lam
      (Function.update w j (wtilde j)) (Function.update wtilde j (w j)) =
      dkoCost X Xtilde y lam w wtilde := by
  have hdot : ∀ μ : Fin M,
      dotProduct (Function.update (X μ) j (Xtilde μ j)) (Function.update w j (wtilde j)) +
          dotProduct (Function.update (Xtilde μ) j (X μ j)) (Function.update wtilde j (w j)) =
        dotProduct (X μ) w + dotProduct (Xtilde μ) wtilde := by
    intro μ
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = j <;> simp [hi, add_comm]
  have hquad : ∀ μ : Fin M,
      y μ - dotProduct (Function.update (X μ) j (Xtilde μ j)) (Function.update w j (wtilde j)) -
          dotProduct (Function.update (Xtilde μ) j (X μ j)) (Function.update wtilde j (w j)) =
        y μ - dotProduct (X μ) w - dotProduct (Xtilde μ) wtilde := fun μ ↦ by linarith [hdot μ]
  have hl1 :
      ∑ i : Fin N, (|Function.update w j (wtilde j) i| + |Function.update wtilde j (w j) i|) =
        ∑ i : Fin N, (|w i| + |wtilde i|) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = j <;> simp [hi, add_comm]
  simp only [dkoCost_def, hquad, hl1]

/-- Lasso coefficient difference (LCD) statistic $Z_i = |w_i| - |\tilde{w}_i|$. -/
noncomputable def lcdStat {N : ℕ} (w wtilde : Fin N → ℝ) (i : Fin N) : ℝ :=
  |w i| - |wtilde i|

/-- Defining formula for `Papers.arxiv_2408_16799.lcdStat`. -/
lemma lcdStat_def {N : ℕ} (w wtilde : Fin N → ℝ) (i : Fin N) :
    lcdStat w wtilde i = |w i| - |wtilde i| := rfl

/-- Sign-flip invariance of `Papers.arxiv_2408_16799.lcdStat` in the knockoff component. -/
@[simp]
lemma lcdStat_neg_right {N : ℕ} (w wtilde : Fin N → ℝ) (i : Fin N) :
    lcdStat w (-wtilde) i = lcdStat w wtilde i := by
  simp [lcdStat_def]

/-- Swapping coordinate $j$ between $\bm{w}$ and $\tilde{\bm{w}}$ negates
`Papers.arxiv_2408_16799.lcdStat` at coordinate $j$. -/
@[simp]
lemma lcdStat_swap_self {N : ℕ} (w wtilde : Fin N → ℝ) (j : Fin N) :
    lcdStat (Function.update w j (wtilde j)) (Function.update wtilde j (w j)) j =
      -lcdStat w wtilde j := by
  simp [lcdStat_def]

/-- Swapping coordinate $j$ between $\bm{w}$ and $\tilde{\bm{w}}$ preserves
`Papers.arxiv_2408_16799.lcdStat` at all other coordinates $i \neq j$. -/
lemma lcdStat_swap_of_ne {N : ℕ} (w wtilde : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    lcdStat (Function.update w j (wtilde j)) (Function.update wtilde j (w j)) i =
      lcdStat w wtilde i := by
  simp [lcdStat_def, Function.update_of_ne hij]

/-- Vanilla knockoff active-set estimator $\{i \in [N] \mid Z_i > Z_{\mathrm{th}}\}$. -/
noncomputable def vanillaKnockoffSupport {N : ℕ} (Z : Fin N → ℝ) (Zth : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i ↦ Zth < Z i)

/-- Defining formula for `Papers.arxiv_2408_16799.vanillaKnockoffSupport`. -/
lemma vanillaKnockoffSupport_def {N : ℕ} (Z : Fin N → ℝ) (Zth : ℝ) :
    vanillaKnockoffSupport Z Zth = Finset.univ.filter (fun i ↦ Zth < Z i) := rfl

/-- Membership characterization for `Papers.arxiv_2408_16799.vanillaKnockoffSupport`. -/
@[simp]
lemma mem_vanillaKnockoffSupport {N : ℕ} {Z : Fin N → ℝ} {Zth : ℝ} {i : Fin N} :
    i ∈ vanillaKnockoffSupport Z Zth ↔ Zth < Z i := by
  simp [vanillaKnockoffSupport_def]

/-- Randomized selection probability $\mathbb{E}_\mu[\mathbf{1}(P(\omega))]$ under an
algorithmic randomness measure $\mu$. -/
noncomputable def selectionProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Ω → Prop) : ℝ :=
  ∫ ω, @ite ℝ (P ω) (Classical.propDecidable _) 1 0 ∂μ

/-- Defining formula for `Papers.arxiv_2408_16799.selectionProb`. -/
lemma selectionProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → Prop) :
    selectionProb μ P = ∫ ω, @ite ℝ (P ω) (Classical.propDecidable _) 1 0 ∂μ := rfl

/-- When the selection event $\{\omega \mid P(\omega)\}$ is measurable,
`Papers.arxiv_2408_16799.selectionProb` equals its real measure $\mu_{\mathbb{R}}(\{\omega \mid
P(\omega)\})$. -/
theorem selectionProb_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P : Ω → Prop} (hP : MeasurableSet {ω | P ω}) :
    selectionProb μ P = μ.real {ω | P ω} := by
  have hind :
      (fun ω ↦ @ite ℝ (P ω) (Classical.propDecidable _) 1 0) =
        ({ω | P ω}.indicator (1 : Ω → ℝ)) := by
    ext ω
    by_cases hω : P ω <;> simp [hω]
  rw [selectionProb_def, hind, integral_indicator_one hP]

/-- `Papers.arxiv_2408_16799.selectionProb` is always nonnegative. -/
theorem selectionProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → Prop) :
    0 ≤ selectionProb μ P := by
  rw [selectionProb_def]
  refine integral_nonneg fun ω ↦ ?_
  split_ifs <;> norm_num

/-- Under any probability measure $\mu$, `selectionProb` is at most $1$. -/
theorem selectionProb_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Ω → Prop) :
    selectionProb μ P ≤ 1 := by
  rw [selectionProb_def]
  by_cases hint : Integrable (fun ω ↦ @ite ℝ (P ω) (Classical.propDecidable _) 1 0) μ
  · calc ∫ ω, @ite ℝ (P ω) (Classical.propDecidable _) 1 0 ∂μ
        ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
          integral_mono hint (integrable_const 1) fun ω ↦ by split_ifs <;> norm_num
      _ = 1 := by simp
  · rw [integral_undef hint]
    norm_num

/-- Under any probability measure $\mu$, `Papers.arxiv_2408_16799.selectionProb` lies in $[0, 1]$.
-/
theorem selectionProb_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Ω → Prop) :
    selectionProb μ P ∈ Set.Icc 0 1 :=
  ⟨selectionProb_nonneg μ P, selectionProb_le_one μ P⟩

end DerandomizedKnockoff

/-! ## Section 2.2 (continued): Empirical TPR and FDR -/

section EmpiricalPerformance

/-- Empirical true positive rate $\mathrm{TPR} =
|\{i \in [N] \mid \Pi_i > \Pi_{\mathrm{th}}, w_{0,i} \neq 0\}| /
|\{i \in [N] \mid w_{0,i} \neq 0\}|$. -/
noncomputable def empiricalTPR {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) : ℝ :=
  ((selectedSupport selProb piTh ∩ trueSupport w₀).card : ℝ) / ((trueSupport w₀).card : ℝ)

/-- Defining formula for `Papers.arxiv_2408_16799.empiricalTPR`. -/
lemma empiricalTPR_def {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    empiricalTPR w₀ selProb piTh =
      ((selectedSupport selProb piTh ∩ trueSupport w₀).card : ℝ) /
        ((trueSupport w₀).card : ℝ) := rfl

/-- Empirical false discovery rate $\mathrm{FDR} =
|\{i \in [N] \mid \Pi_i > \Pi_{\mathrm{th}}, w_{0,i} = 0\}| /
|\widehat{\mathcal{S}}|$. -/
noncomputable def empiricalFDR {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) : ℝ :=
  ((selectedSupport selProb piTh \ trueSupport w₀).card : ℝ) /
    ((selectedSupport selProb piTh).card : ℝ)

/-- Defining formula for `Papers.arxiv_2408_16799.empiricalFDR`. -/
lemma empiricalFDR_def {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    empiricalFDR w₀ selProb piTh =
      ((selectedSupport selProb piTh \ trueSupport w₀).card : ℝ) /
        ((selectedSupport selProb piTh).card : ℝ) := rfl

/-- Identification of true positives with the explicit filter
$\{i \in [N] \mid \Pi_i > \Pi_{\mathrm{th}} \land w_{0,i} \neq 0\}$. -/
theorem selectedSupport_inter_trueSupport_eq_filter {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    selectedSupport selProb piTh ∩ trueSupport w₀ =
      Finset.univ.filter (fun i ↦ piTh < selProb i ∧ w₀ i ≠ 0) := by
  ext i; simp

/-- Identification of false discoveries with the explicit filter
$\{i \in [N] \mid \Pi_i > \Pi_{\mathrm{th}} \land w_{0,i} = 0\}$. -/
theorem selectedSupport_sdiff_trueSupport_eq_filter {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    selectedSupport selProb piTh \ trueSupport w₀ =
      Finset.univ.filter (fun i ↦ piTh < selProb i ∧ w₀ i = 0) := by
  ext i; simp

/-- Exact partition of `Papers.arxiv_2408_16799.selectedSupport` into true positives and false
discoveries. -/
theorem selectedSupport_eq_disjointUnion {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    selectedSupport selProb piTh =
      (selectedSupport selProb piTh ∩ trueSupport w₀) ∪
        (selectedSupport selProb piTh \ trueSupport w₀) := by
  rw [Finset.union_comm]
  exact (Finset.sdiff_union_inter (selectedSupport selProb piTh) (trueSupport w₀)).symm

/-- True positives and false discoveries are disjoint. -/
theorem disjoint_selectedSupport_inter_sdiff {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    Disjoint (selectedSupport selProb piTh ∩ trueSupport w₀)
      (selectedSupport selProb piTh \ trueSupport w₀) :=
  (Finset.disjoint_sdiff_inter (selectedSupport selProb piTh) (trueSupport w₀)).symm

/-- Exact cardinality decomposition of `Papers.arxiv_2408_16799.selectedSupport` into true
positives plus false discoveries. -/
theorem card_selectedSupport_eq_add {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    (selectedSupport selProb piTh).card =
      (selectedSupport selProb piTh ∩ trueSupport w₀).card +
        (selectedSupport selProb piTh \ trueSupport w₀).card :=
  (Finset.card_inter_add_card_sdiff (selectedSupport selProb piTh) (trueSupport w₀)).symm

/-- `Papers.arxiv_2408_16799.empiricalTPR` is always nonnegative. -/
theorem empiricalTPR_nonneg {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    0 ≤ empiricalTPR w₀ selProb piTh := by
  rw [empiricalTPR_def]; positivity

/-- `Papers.arxiv_2408_16799.empiricalTPR` is at most $1$. -/
theorem empiricalTPR_le_one {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    empiricalTPR w₀ selProb piTh ≤ 1 := by
  rw [empiricalTPR_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
    (Nat.cast_nonneg _)

/-- `Papers.arxiv_2408_16799.empiricalFDR` is always nonnegative. -/
theorem empiricalFDR_nonneg {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    0 ≤ empiricalFDR w₀ selProb piTh := by
  rw [empiricalFDR_def]; positivity

/-- `Papers.arxiv_2408_16799.empiricalFDR` is at most $1$. -/
theorem empiricalFDR_le_one {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ) :
    empiricalFDR w₀ selProb piTh ≤ 1 := by
  rw [empiricalFDR_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
    (Nat.cast_nonneg _)

/-- `Papers.arxiv_2408_16799.empiricalTPR` is antitone in the threshold $\Pi_{\mathrm{th}}$:
raising the threshold cannot increase the true positive rate. -/
theorem empiricalTPR_anti_threshold {N : ℕ} (w₀ selProb : Fin N → ℝ) {piTh₁ piTh₂ : ℝ}
    (h : piTh₁ ≤ piTh₂) :
    empiricalTPR w₀ selProb piTh₂ ≤ empiricalTPR w₀ selProb piTh₁ := by
  rw [empiricalTPR_def, empiricalTPR_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card
    (Finset.inter_subset_inter (selectedSupport_antitone selProb h) Finset.Subset.rfl))

/-- Whenever the selected support is nonempty, $1 - \mathrm{FDR}$ equals the empirical precision
(true positives divided by total selections). -/
theorem one_sub_empiricalFDR_eq_precision {N : ℕ} (w₀ selProb : Fin N → ℝ) (piTh : ℝ)
    (hne : (selectedSupport selProb piTh).Nonempty) :
    1 - empiricalFDR w₀ selProb piTh =
      ((selectedSupport selProb piTh ∩ trueSupport w₀).card : ℝ) /
        ((selectedSupport selProb piTh).card : ℝ) := by
  have hpos : ((selectedSupport selProb piTh).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  have hcard :
      ((selectedSupport selProb piTh).card : ℝ) =
        ((selectedSupport selProb piTh ∩ trueSupport w₀).card : ℝ) +
          ((selectedSupport selProb piTh \ trueSupport w₀).card : ℝ) := by
    exact_mod_cast card_selectedSupport_eq_add w₀ selProb piTh
  rw [empiricalFDR_def]
  field_simp [hpos]
  linarith

/-- Non-vacuity witness on $\mathrm{Fin}\,2$: explicit signal and selection vector with nonempty
true and selected supports where $\mathrm{FDR} = 1/2 \in (0, 1)$ and $\mathrm{TPR} = 1$. -/
theorem exists_nontrivial_empiricalFDR_fin_two :
    ∃ (w₀ selProb : Fin 2 → ℝ) (piTh : ℝ),
      (trueSupport w₀).Nonempty ∧ (selectedSupport selProb piTh).Nonempty ∧
      0 < empiricalFDR w₀ selProb piTh ∧ empiricalFDR w₀ selProb piTh < 1 ∧
      empiricalFDR w₀ selProb piTh = 1 / 2 ∧ empiricalTPR w₀ selProb piTh = 1 := by
  let w₀ : Fin 2 → ℝ := ![1, 0]
  let selProb : Fin 2 → ℝ := ![4 / 5, 3 / 5]
  let piTh : ℝ := 1 / 2
  have htrue : trueSupport w₀ = {0} := by ext i; fin_cases i <;> simp [w₀]
  have hsel : selectedSupport selProb piTh = Finset.univ := by
    ext i; fin_cases i <;> simp [selProb, piTh] <;> norm_num
  have hinter : selectedSupport selProb piTh ∩ trueSupport w₀ = {0} := by
    rw [hsel, htrue, Finset.univ_inter]
  have hsdiff : selectedSupport selProb piTh \ trueSupport w₀ = {1} := by
    rw [hsel, htrue]; decide
  have hfdr : empiricalFDR w₀ selProb piTh = 1 / 2 := by
    rw [empiricalFDR_def, hsdiff, hsel]; norm_num
  have htpr : empiricalTPR w₀ selProb piTh = 1 := by
    rw [empiricalTPR_def, hinter, htrue]; norm_num
  refine ⟨w₀, selProb, piTh, ?_, ?_, ?_, ?_, hfdr, htpr⟩
  · rw [htrue]; exact Finset.singleton_nonempty 0
  · rw [hsel]; exact ⟨0, Finset.mem_univ 0⟩
  · rw [hfdr]; norm_num
  · rw [hfdr]; norm_num

/-- Non-vacuity witness on $\mathrm{Fin}\,2$: explicit signal and selection vector with nonempty
true and selected supports where $\mathrm{TPR} = 1/2 \in (0, 1)$ and $\mathrm{FDR} = 0$. -/
theorem exists_nontrivial_empiricalTPR_fin_two :
    ∃ (w₀ selProb : Fin 2 → ℝ) (piTh : ℝ),
      (trueSupport w₀).Nonempty ∧ (selectedSupport selProb piTh).Nonempty ∧
      0 < empiricalTPR w₀ selProb piTh ∧ empiricalTPR w₀ selProb piTh < 1 ∧
      empiricalTPR w₀ selProb piTh = 1 / 2 ∧ empiricalFDR w₀ selProb piTh = 0 := by
  let w₀ : Fin 2 → ℝ := ![1, 2]
  let selProb : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let piTh : ℝ := 1 / 2
  have htrue : trueSupport w₀ = Finset.univ := by ext i; fin_cases i <;> simp [w₀]
  have hsel : selectedSupport selProb piTh = {0} := by
    ext i; fin_cases i <;> simp [selProb, piTh] <;> norm_num
  have hinter : selectedSupport selProb piTh ∩ trueSupport w₀ = {0} := by
    rw [hsel, htrue, Finset.inter_univ]
  have hsdiff : selectedSupport selProb piTh \ trueSupport w₀ = ∅ := by
    ext i; simp [hsel, htrue]
  have htpr : empiricalTPR w₀ selProb piTh = 1 / 2 := by
    rw [empiricalTPR_def, hinter, htrue]; norm_num
  have hfdr : empiricalFDR w₀ selProb piTh = 0 := by
    rw [empiricalFDR_def, hsdiff, hsel]; norm_num
  refine ⟨w₀, selProb, piTh, ?_, ?_, ?_, ?_, htpr, hfdr⟩
  · rw [htrue]; exact ⟨0, Finset.mem_univ 0⟩
  · rw [hsel]; exact Finset.singleton_nonempty 0
  · rw [htpr]; norm_num
  · rw [htpr]; norm_num

end EmpiricalPerformance

end Papers.arxiv_2408_16799
