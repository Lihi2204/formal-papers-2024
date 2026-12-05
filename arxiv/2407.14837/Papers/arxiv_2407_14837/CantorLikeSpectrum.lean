module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanzhe Li, Jun Li, Shuang Liang, Manli Lou,
   "Assouad type dimensions of homogeneous Moran sets and Cantor-like sets", arXiv:2407.14837 (v1),
   https://arxiv.org/abs/2407.14837v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.AssouadSpectrum.ScaleFunction
public import Papers.arxiv_2407_14837.CantorLikeMeasure

import PaperLib.Topology.MetricSpace.BiLipschitz
import Mathlib.Order.Filter.ENNReal

/-!
# Assouad Spectrum and Lower Spectrum of Cantor-Like Sets

This module formalizes Section 5 (together with Theorems 3, 4, and Remark 5 of Section 3) of
*Assouad type dimensions of homogeneous Moran sets and Cantor-like sets* (`arXiv:2407.14837v1`),
under standard Lean axioms.

Building on the scale-function framework (`PaperLib.Topology.MetricSpace.AssouadSpectrum`) and
the Cantor-like probability measure and scale function (`CantorLikeMeasure`), we establish:

1. **Scale-function spectrum formulas** (Propositions 1 and 2): `Filter.limsup` and `Filter.liminf`
   formulas for $\dim_{\mathrm{A}}^{\theta}(E)$ and $\dim_{\mathrm{L}}^{\theta}(E)$ in terms of a
   scale function $h$ on any metric or pseudometric space.
2. **Spectrum index functions**: the discrete index $l(\theta, k) = \max\{l \in \mathbb{Z}^+ :
   \delta_l \ge (\delta_k)^{1/\theta}\}$ (`spectrumIndex`) and the continuous-scale indices
   $l^*(\theta, r)$ (`spectrumIndexStar`) and $l^{**}(\theta, r)$ (`spectrumIndexDoubleStar`),
   together with their bracketing inequalities, monotonicity, bounded step size
   $\sup_{k \ge 1} (l(\theta, k) - l(\theta, k - 1)) < \infty$, and uniform boundedness of
   $|l^{**}(\theta, r) - l^*(\theta, r)|$ on $(0, \min\{1, |J|\})$.
3. **Exact Assouad and lower spectra of Cantor-like sets** (Theorems 3 and 4): for every
   $E \in \mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$ and $\theta \in (0, 1)$,
   $$\dim_{\mathrm{A}}^{\theta}(E) = \limsup_{k \to \infty}
     \frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}, \qquad
     \dim_{\mathrm{L}}^{\theta}(E) = \liminf_{k \to \infty}
     \frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}.$$
4. **Homogeneous Moran sets with $\inf_k c_k > 0$** (Remark 5): isometric reduction from
   $\mathcal{M}(I, \{n_k\}, \{c_k\})$ in $\mathbb{R}$ to $\mathcal{C}(I, \{c_k\}, \{n_k\}, \{0\})$
   in $\mathbb{R}^1$.
5. **Concrete intended-domain evaluations**: closed-form evaluation for constant sequences and exact
   spectra $\log 2 / \log 3$ on the middle-third Cantor set in $\mathbb{R}$ and $\log 4 / \log 3$
   on the four-corner Cantor-like set in $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2407_14837.proposition1_assouadSpectrum_scaleFunction`,
  `Papers.arxiv_2407_14837.proposition2_lowerSpectrum_scaleFunction` (and `_of_totallyBounded`
  variants): scale-function representations of $\dim_{\mathrm{A}}^{\theta}(E)$ and
  $\dim_{\mathrm{L}}^{\theta}(E)$.
- `Papers.arxiv_2407_14837.spectrumIndex`, `Papers.arxiv_2407_14837.spectrumIndexStar`,
  `Papers.arxiv_2407_14837.spectrumIndexDoubleStar`,
  `Papers.arxiv_2407_14837.spectrumIndex_eq_isGreatest`,
  `Papers.arxiv_2407_14837.exists_spectrumIndex_sub_le`,
  `Papers.arxiv_2407_14837.spectrumIndex_pred_le_star_le`,
  `Papers.arxiv_2407_14837.exists_spectrumIndexDoubleStar_sub_star_le`: spectrum index functions
  and uniform comparison bounds.
- `Papers.arxiv_2407_14837.cantorLikeSpectrumRatio`,
  `Papers.arxiv_2407_14837.cantorLikeAssouadSpectrumFormula`,
  `Papers.arxiv_2407_14837.cantorLikeLowerSpectrumFormula`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.assouadSpectrum_limitSet`,
  `Papers.arxiv_2407_14837.assouadSpectrum_eq_of_isCantorLikeSet`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.lowerSpectrum_limitSet`,
  `Papers.arxiv_2407_14837.lowerSpectrum_eq_of_isCantorLikeSet`: exact Assouad and lower spectrum
  formulas on Cantor-like sets.
- `Papers.arxiv_2407_14837.assouadSpectrum_eq_of_isHomogeneousMoranSet_of_inf_c_pos`,
  `Papers.arxiv_2407_14837.lowerSpectrum_eq_of_isHomogeneousMoranSet_of_inf_c_pos`: exact spectra
  for homogeneous Moran sets with $\inf_k c_k > 0$.
- `Papers.arxiv_2407_14837.cantorLikeAssouadSpectrumFormula_const`,
  `Papers.arxiv_2407_14837.cantorLikeLowerSpectrumFormula_const`,
  `Papers.arxiv_2407_14837.assouadSpectrum_middleThirdMoranSet`,
  `Papers.arxiv_2407_14837.lowerSpectrum_middleThirdMoranSet`,
  `Papers.arxiv_2407_14837.assouadSpectrum_planarFourCorner`,
  `Papers.arxiv_2407_14837.lowerSpectrum_planarFourCorner`: constant-parameter and concrete
  witness evaluations in $\mathbb{R}$ and $\mathbb{R}^2$.

## Source correspondence

- `main.tex` (Sections 3 & 5, `arXiv:2407.14837v1`):
  Theorem `\label{thm3}` (`main.tex:343-350`), Theorem `\label{thm4}` (`main.tex:353-360`),
  Remark 5 (`main.tex:362-364`), Proposition `\label{pro1}` (`main.tex:545-552`),
  Proposition `\label{pro2}` (`main.tex:553-558`), and the proofs of Theorems `\ref{thm3}` and
  `\ref{thm4}` (`main.tex:577-616`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_14837

open Bornology Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Propositions 1 and 2: Scale-Function Formulas for Assouad and Lower Spectra -/

section ScaleFunctionPropositions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {E : Set X} {h : ℝ → ℝ} {lam a α β R₀ R₀' ε c θ : ℝ}

/-- Scale-function formula for the Assouad spectrum of a finite Borel measure: if $E \subseteq X$
is nonempty with $\mu((\overline{E})^c) = 0$ and $\mu$ satisfies ball-mass homogeneity, two-sided
geometric ball-doubling ratios, and scale-function bounds with $h$, then for $\theta \in (0, 1)$,
$$\dim_{\mathrm{A}}^{\theta}(E) = \limsup_{r \to 0^+}
  \left|\frac{h(r) \log r - h(r^{\theta^{-1}}) \log(r^{\theta^{-1}})}{(1 - \theta^{-1}) \log r}
  \right|.$$ -/
theorem proposition1_assouadSpectrum_scaleFunction [IsFiniteMeasure μ]
    (hE_ne : E.Nonempty) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.assouadSpectrum θ E =
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal
        |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
          ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) :=
  Metric.assouadSpectrum_eq_limsup_scaleFunction_of_isFiniteMeasure
    hE_ne hnull hhom hdoub hscale hθ

/-- Scale-function formula for the Assouad spectrum on an arbitrary totally bounded set $E$
without assuming global finiteness of $\mu$. -/
theorem proposition1_assouadSpectrum_scaleFunction_of_totallyBounded
    (hE_ne : E.Nonempty) (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.assouadSpectrum θ E =
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal
        |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
          ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) :=
  Metric.assouadSpectrum_eq_limsup_scaleFunction hE_ne hE_tb hnull hhom hdoub hscale hθ

/-- Scale-function formula for the lower spectrum of a finite Borel measure: if $E \subseteq X$
is nonempty with $\mu((\overline{E})^c) = 0$ and $\mu$ satisfies ball-mass homogeneity, two-sided
geometric ball-doubling ratios, and scale-function bounds with $h$, then for $\theta \in (0, 1)$,
$$\dim_{\mathrm{L}}^{\theta}(E) = \liminf_{r \to 0^+}
  \left|\frac{h(r) \log r - h(r^{\theta^{-1}}) \log(r^{\theta^{-1}})}{(1 - \theta^{-1}) \log r}
  \right|.$$ -/
theorem proposition2_lowerSpectrum_scaleFunction [IsFiniteMeasure μ]
    (hE_ne : E.Nonempty) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.lowerSpectrum θ E =
      Filter.liminf (fun r : ℝ ↦ ENNReal.ofReal
        |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
          ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) :=
  Metric.lowerSpectrum_eq_liminf_scaleFunction_of_isFiniteMeasure
    hE_ne hnull hhom hdoub hscale hθ

/-- Scale-function formula for the lower spectrum on an arbitrary totally bounded set $E$
without assuming global finiteness of $\mu$. -/
theorem proposition2_lowerSpectrum_scaleFunction_of_totallyBounded
    (hE_ne : E.Nonempty) (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.lowerSpectrum θ E =
      Filter.liminf (fun r : ℝ ↦ ENNReal.ofReal
        |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
          ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) :=
  Metric.lowerSpectrum_eq_liminf_scaleFunction hE_ne hE_tb hnull hhom hdoub hscale hθ

end ScaleFunctionPropositions

/-! ### Spectrum Index Functions $l(\theta, k)$, $l^*(\theta, r)$, and $l^{**}(\theta, r)$ -/

section SpectrumIndices

/-- Discrete spectrum index $l(\theta, k)$, defined via classical `Nat.find` on
$\exists m \in \mathbb{N},\; \delta_m < (\delta_k)^{\theta^{-1}}$ as $m_0 - 1$ (with fallback $0$).
For $k \ge 1$ and $\theta \in (0, 1)$, this equals
$\max\{l \in \mathbb{Z}^+ : \delta_l \ge (\delta_k)^{\theta^{-1}}\}$. -/
noncomputable def spectrumIndex (c : ℕ → ℝ) (θ : ℝ) (k : ℕ) : ℕ :=
  @dite _ (∃ m : ℕ, scaleProd c m < (scaleProd c k) ^ θ⁻¹) (Classical.propDecidable _)
    (fun hex ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1)
    (fun _ ↦ 0)

/-- Definitional unfolding of `spectrumIndex`. -/
theorem spectrumIndex_def (c : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    spectrumIndex c θ k =
      @dite _ (∃ m : ℕ, scaleProd c m < (scaleProd c k) ^ θ⁻¹) (Classical.propDecidable _)
        (fun hex ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1)
        (fun _ ↦ 0) := by
  rfl

/-- Normalized continuous-scale spectrum index $l^*(\theta, r)$, satisfying
$\delta_{l^*(\theta, r) + 1} < (r / D)^{\theta^{-1}} \le \delta_{l^*(\theta, r)}$. -/
noncomputable def spectrumIndexStar (c : ℕ → ℝ) (D θ r : ℝ) : ℕ :=
  @dite _ (∃ m : ℕ, scaleProd c m < (r / D) ^ θ⁻¹) (Classical.propDecidable _)
    (fun hex ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1)
    (fun _ ↦ 0)

/-- Definitional unfolding of `spectrumIndexStar`. -/
theorem spectrumIndexStar_def (c : ℕ → ℝ) (D θ r : ℝ) :
    spectrumIndexStar c D θ r =
      @dite _ (∃ m : ℕ, scaleProd c m < (r / D) ^ θ⁻¹) (Classical.propDecidable _)
        (fun hex ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1)
        (fun _ ↦ 0) := by
  rfl

/-- Unnormalized continuous-scale spectrum index $l^{**}(\theta, r)$, satisfying
$\delta_{l^{**}(\theta, r) + 1} D < r^{\theta^{-1}} \le \delta_{l^{**}(\theta, r)} D$. -/
noncomputable def spectrumIndexDoubleStar (c : ℕ → ℝ) (D θ r : ℝ) : ℕ :=
  @dite _ (∃ m : ℕ, scaleProd c m * D < r ^ θ⁻¹) (Classical.propDecidable _)
    (fun hex ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1)
    (fun _ ↦ 0)

/-- Definitional unfolding of `spectrumIndexDoubleStar`. -/
theorem spectrumIndexDoubleStar_def (c : ℕ → ℝ) (D θ r : ℝ) :
    spectrumIndexDoubleStar c D θ r =
      @dite _ (∃ m : ℕ, scaleProd c m * D < r ^ θ⁻¹) (Classical.propDecidable _)
        (fun hex ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1)
        (fun _ ↦ 0) := by
  rfl

private lemma exists_scaleProd_lt {c : ℕ → ℝ} {cSup t : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (ht : 0 < t) :
    ∃ m : ℕ, scaleProd c m < t := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((tendsto_scaleProd_zero_of_le hc0 hcSup hcSup1).eventually (eventually_lt_nhds ht))
  exact ⟨m, hm m le_rfl⟩

private lemma nat_find_scaleProd_spec {c : ℕ → ℝ} {t : ℝ} (ht1 : t ≤ 1)
    (hex : ∃ m : ℕ, scaleProd c m < t) :
    scaleProd c (@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1 + 1) < t ∧
      t ≤ scaleProd c (@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1) := by
  let m₀ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
  have hlt : scaleProd c m₀ < t := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0
    have hz : m₀ = 0 := by omega
    rw [hz, scaleProd_zero] at hlt
    exact ht1.not_gt hlt
  have hge : t ≤ scaleProd c (m₀ - 1) :=
    not_lt.mp (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex (m₀ - 1) (by omega))
  exact ⟨(Nat.sub_add_cancel hm₀_pos).symm ▸ hlt, hge⟩

/-- At level $k = 0$, $l(\theta, 0) = 0$ whenever $c_1 < 1$. -/
theorem spectrumIndex_zero {c : ℕ → ℝ} (hc1 : ∀ k ≥ 1, c k < 1) (θ : ℝ) :
    spectrumIndex c θ 0 = 0 := by
  have h1 : scaleProd c 1 < (scaleProd c 0) ^ θ⁻¹ := by
    rw [scaleProd_succ, scaleProd_zero, one_mul, Real.one_rpow]
    exact hc1 1 le_rfl
  have hex : ∃ m : ℕ, scaleProd c m < (scaleProd c 0) ^ θ⁻¹ := ⟨1, h1⟩
  have heq : spectrumIndex c θ 0 =
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1 :=
    dite_eq_left_of_eq_true (eq_true hex)
  have hle : @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex ≤ 1 :=
    @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex 1 h1
  omega

private lemma spectrumIndex_bracket {c : ℕ → ℝ} {cSup θ : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    scaleProd c (spectrumIndex c θ k + 1) < (scaleProd c k) ^ θ⁻¹ ∧
      (scaleProd c k) ^ θ⁻¹ ≤ scaleProd c (spectrumIndex c θ k) := by
  have hc1 : ∀ m ≥ 1, c m ≤ 1 := fun m hm ↦ (hcSup m hm).trans hcSup1.le
  have hδk0 : 0 < scaleProd c k := scaleProd_pos hc0 k
  have hδk1 : scaleProd c k ≤ 1 := scaleProd_le_one hc0 hc1 k
  have ht0 : 0 < (scaleProd c k) ^ θ⁻¹ := Real.rpow_pos_of_pos hδk0 _
  have ht1 : (scaleProd c k) ^ θ⁻¹ ≤ 1 :=
    Real.rpow_le_one hδk0.le hδk1 (inv_pos.mpr hθ.1).le
  have hex := exists_scaleProd_lt hc0 hcSup hcSup1 ht0
  have heq : spectrumIndex c θ k =
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1 :=
    dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact nat_find_scaleProd_spec ht1 hex

/-- Strict upper bracket $\delta_{l(\theta, k) + 1} < (\delta_k)^{\theta^{-1}}$. -/
theorem scaleProd_spectrumIndex_succ_lt {c : ℕ → ℝ} {cSup θ : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    scaleProd c (spectrumIndex c θ k + 1) < (scaleProd c k) ^ θ⁻¹ :=
  (spectrumIndex_bracket hc0 hcSup hcSup1 hθ k).1

/-- Lower bracket $(\delta_k)^{\theta^{-1}} \le \delta_{l(\theta, k)}$. -/
theorem rpow_le_scaleProd_spectrumIndex {c : ℕ → ℝ} {cSup θ : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (scaleProd c k) ^ θ⁻¹ ≤ scaleProd c (spectrumIndex c θ k) :=
  (spectrumIndex_bracket hc0 hcSup hcSup1 hθ k).2

/-- Lower bound $k \le l(\theta, k)$ for all $k \in \mathbb{N}$. -/
theorem le_spectrumIndex {c : ℕ → ℝ} {cSup θ : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    k ≤ spectrumIndex c θ k := by
  have hc1 : ∀ m ≥ 1, c m ≤ 1 := fun m hm ↦ (hcSup m hm).trans hcSup1.le
  have hδk0 : 0 < scaleProd c k := scaleProd_pos hc0 k
  have hδk1 : scaleProd c k ≤ 1 := scaleProd_le_one hc0 hc1 k
  have hrpow_le : (scaleProd c k) ^ θ⁻¹ ≤ scaleProd c k :=
    (Real.rpow_le_rpow_of_exponent_ge hδk0 hδk1 ((one_le_inv₀ hθ.1).mpr hθ.2.le)).trans_eq
      (Real.rpow_one _)
  have hlt := (scaleProd_spectrumIndex_succ_lt hc0 hcSup hcSup1 hθ k).trans_le hrpow_le
  by_contra hnot
  exact hlt.not_ge (scaleProd_antitone hc0 hc1 (by omega))

/-- Exact characterization $l(\theta, k) = \max\{l \in \mathbb{Z}^+ : \delta_l \ge
(\delta_k)^{1/\theta}\}$ for all $k \ge 1$. -/
theorem spectrumIndex_eq_isGreatest {c : ℕ → ℝ} {cSup θ : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {l : ℕ | 1 ≤ l ∧ (scaleProd c k) ^ θ⁻¹ ≤ scaleProd c l}
      (spectrumIndex c θ k) := by
  have hc1 : ∀ m ≥ 1, c m ≤ 1 := fun m hm ↦ (hcSup m hm).trans hcSup1.le
  refine ⟨⟨hk.trans (le_spectrumIndex hc0 hcSup hcSup1 hθ k),
    rpow_le_scaleProd_spectrumIndex hc0 hcSup hcSup1 hθ k⟩, fun l hl ↦ ?_⟩
  by_contra hlt
  have hle : spectrumIndex c θ k + 1 ≤ l := by omega
  have hcon := (scaleProd_antitone hc0 hc1 hle).trans_lt
    (scaleProd_spectrumIndex_succ_lt hc0 hcSup hcSup1 hθ k)
  exact hcon.not_ge hl.2

/-- Monotonicity of $k \mapsto l(\theta, k)$ for $\theta \in (0, 1)$. -/
theorem spectrumIndex_mono {c : ℕ → ℝ} {cSup θ : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Monotone (spectrumIndex c θ) := by
  have hc1 : ∀ m ≥ 1, c m ≤ 1 := fun m hm ↦ (hcSup m hm).trans hcSup1.le
  intro k₁ k₂ hk
  have hrpow : (scaleProd c k₂) ^ θ⁻¹ ≤ (scaleProd c k₁) ^ θ⁻¹ :=
    Real.rpow_le_rpow (scaleProd_pos hc0 k₂).le (scaleProd_antitone hc0 hc1 hk)
      (inv_pos.mpr hθ.1).le
  have hlt := ((scaleProd_spectrumIndex_succ_lt hc0 hcSup hcSup1 hθ k₂).trans_le hrpow).trans_le
    (rpow_le_scaleProd_spectrumIndex hc0 hcSup hcSup1 hθ k₁)
  by_contra hnot
  exact hlt.not_ge (scaleProd_antitone hc0 hc1 (by omega))

private lemma exists_index_gap_bound {c : ℕ → ℝ} {cStar cSup : ℝ} (hcStar : 0 < cStar)
    (hcLo : ∀ k ≥ 1, cStar ≤ c k) (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1)
    {K : ℝ} (hK : 0 < K) :
    ∃ B : ℕ, ∀ (i j : ℕ) (u v : ℝ), 0 < u → v ≤ K * u →
      u ≤ scaleProd c j → scaleProd c (i + 1) < v → j - i ≤ B := by
  have hc0 : ∀ k ≥ 1, 0 < c k := fun k hk ↦ hcStar.trans_le (hcLo k hk)
  have hcSup0 : 0 < cSup := (hc0 1 le_rfl).trans_le (hcSup 1 le_rfl)
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hcSup0.le hcSup1).eventually
      (eventually_le_nhds (div_pos hcStar hK)))
  refine ⟨B, fun i j u v hu hvu huj hiv ↦ ?_⟩
  by_cases hij : j ≤ i
  · omega
  · let m : ℕ := j - i
    have hij_eq : i + m = j := by omega
    have hprod_le : ∏ p ∈ Finset.Ioc i (i + m), c p ≤ cSup ^ m :=
      (Finset.prod_le_prod₀ (fun p hp ↦ (hc0 p (by rw [Finset.mem_Ioc] at hp; omega)).le)
        (fun p hp ↦ hcSup p (by rw [Finset.mem_Ioc] at hp; omega))).trans_eq (by simp)
    have hδj_le : scaleProd c j ≤ scaleProd c i * cSup ^ m := by
      rw [← hij_eq, scaleProd_add]
      exact mul_le_mul_of_nonneg_left hprod_le (scaleProd_pos hc0 i).le
    have hδi_lt : scaleProd c i * cStar < v :=
      (mul_le_mul_of_nonneg_left (hcLo (i + 1) (Nat.succ_pos i))
        (scaleProd_pos hc0 i).le).trans_lt (scaleProd_succ c i ▸ hiv)
    have hchain : cStar * u < K * u * cSup ^ m := calc
      cStar * u ≤ cStar * (scaleProd c i * cSup ^ m) :=
          mul_le_mul_of_nonneg_left (huj.trans hδj_le) hcStar.le
      _ = (scaleProd c i * cStar) * cSup ^ m := by ring
      _ < v * cSup ^ m := mul_lt_mul_of_pos_right hδi_lt (pow_pos hcSup0 m)
      _ ≤ K * u * cSup ^ m := mul_le_mul_of_nonneg_right hvu (pow_pos hcSup0 m).le
    have hdiv_lt : cStar / K < cSup ^ m := by
      rw [div_lt_iff₀' hK]
      nlinarith
    by_contra hgt
    exact hdiv_lt.not_ge (hB m (by omega))

/-- Uniform step bound $\sup_{k \ge 1} (l(\theta, k) - l(\theta, k - 1)) < +\infty$. -/
theorem exists_spectrumIndex_sub_le {c : ℕ → ℝ} {cStar cSup θ : ℝ} (hcStar : 0 < cStar)
    (hcLo : ∀ k ≥ 1, cStar ≤ c k) (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ B : ℕ, ∀ k ≥ 1, spectrumIndex c θ k - spectrumIndex c θ (k - 1) ≤ B := by
  have hc0 : ∀ k ≥ 1, 0 < c k := fun k hk ↦ hcStar.trans_le (hcLo k hk)
  let K : ℝ := (cStar⁻¹) ^ θ⁻¹
  have hK : 0 < K := Real.rpow_pos_of_pos (inv_pos.mpr hcStar) _
  obtain ⟨B, hB⟩ := exists_index_gap_bound hcStar hcLo hcSup hcSup1 hK
  refine ⟨B, fun k hk ↦ ?_⟩
  have hkeq : k - 1 + 1 = k := by omega
  have hsp_mul : scaleProd c (k - 1) * cStar ≤ scaleProd c k := by
    have h1 : scaleProd c (k - 1) * cStar ≤ scaleProd c (k - 1 + 1) := by
      rw [scaleProd_succ]
      exact mul_le_mul_of_nonneg_left (hcLo (k - 1 + 1) (by omega))
        (scaleProd_pos hc0 (k - 1)).le
    rwa [hkeq] at h1
  have hsp : scaleProd c (k - 1) ≤ cStar⁻¹ * scaleProd c k :=
    (le_inv_mul_iff₀' hcStar).mpr hsp_mul
  have hrpow : (scaleProd c (k - 1)) ^ θ⁻¹ ≤ K * (scaleProd c k) ^ θ⁻¹ := by
    calc (scaleProd c (k - 1)) ^ θ⁻¹
      _ ≤ (cStar⁻¹ * scaleProd c k) ^ θ⁻¹ :=
          Real.rpow_le_rpow (scaleProd_pos hc0 (k - 1)).le hsp (inv_pos.mpr hθ.1).le
      _ = K * (scaleProd c k) ^ θ⁻¹ :=
          Real.mul_rpow (inv_pos.mpr hcStar).le (scaleProd_pos hc0 k).le
  exact hB (spectrumIndex c θ (k - 1)) (spectrumIndex c θ k) ((scaleProd c k) ^ θ⁻¹)
    ((scaleProd c (k - 1)) ^ θ⁻¹) (Real.rpow_pos_of_pos (scaleProd_pos hc0 k) _) hrpow
    (rpow_le_scaleProd_spectrumIndex hc0 hcSup hcSup1 hθ k)
    (scaleProd_spectrumIndex_succ_lt hc0 hcSup hcSup1 hθ (k - 1))

private lemma spectrumIndexStar_bracket {c : ℕ → ℝ} {cSup D θ r : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hD : 0 < D)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc 0 D) :
    scaleProd c (spectrumIndexStar c D θ r + 1) < (r / D) ^ θ⁻¹ ∧
      (r / D) ^ θ⁻¹ ≤ scaleProd c (spectrumIndexStar c D θ r) := by
  have ht0 : 0 < (r / D) ^ θ⁻¹ := Real.rpow_pos_of_pos (div_pos hr.1 hD) _
  have ht1 : (r / D) ^ θ⁻¹ ≤ 1 :=
    Real.rpow_le_one (div_nonneg hr.1.le hD.le) ((div_le_one hD).mpr hr.2) (inv_pos.mpr hθ.1).le
  have hex := exists_scaleProd_lt hc0 hcSup hcSup1 ht0
  have heq : spectrumIndexStar c D θ r =
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex - 1 :=
    dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact nat_find_scaleProd_spec ht1 hex

/-- Strict upper bracket $\delta_{l^*(\theta, r) + 1} < (r / D)^{\theta^{-1}}$. -/
theorem scaleProd_spectrumIndexStar_succ_lt {c : ℕ → ℝ} {cSup D θ r : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hD : 0 < D)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc 0 D) :
    scaleProd c (spectrumIndexStar c D θ r + 1) < (r / D) ^ θ⁻¹ :=
  (spectrumIndexStar_bracket hc0 hcSup hcSup1 hD hθ hr).1

/-- Lower bracket $(r / D)^{\theta^{-1}} \le \delta_{l^*(\theta, r)}$. -/
theorem rpow_div_le_scaleProd_spectrumIndexStar {c : ℕ → ℝ} {cSup D θ r : ℝ}
    (hc0 : ∀ k ≥ 1, 0 < c k) (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hD : 0 < D)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc 0 D) :
    (r / D) ^ θ⁻¹ ≤ scaleProd c (spectrumIndexStar c D θ r) :=
  (spectrumIndexStar_bracket hc0 hcSup hcSup1 hD hθ hr).2

/-- Sandwich $l(\theta, k - 1) \le l^*(\theta, r) \le l(\theta, k)$ whenever
$\delta_k D < r \le \delta_{k-1} D$. -/
theorem spectrumIndex_pred_le_star_le {c : ℕ → ℝ} {cSup D θ r : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hD : 0 < D)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hr : r ∈ Set.Ioc (scaleProd c k * D) (scaleProd c (k - 1) * D)) :
    spectrumIndex c θ (k - 1) ≤ spectrumIndexStar c D θ r ∧
      spectrumIndexStar c D θ r ≤ spectrumIndex c θ k := by
  have hc1 : ∀ m ≥ 1, c m ≤ 1 := fun m hm ↦ (hcSup m hm).trans hcSup1.le
  have hrI : r ∈ Set.Ioc 0 D :=
    ⟨(mul_pos (scaleProd_pos hc0 k) hD).trans hr.1,
      hr.2.trans (mul_le_of_le_one_left hD.le (scaleProd_le_one hc0 hc1 (k - 1)))⟩
  have hr_lo : (scaleProd c k) ^ θ⁻¹ < (r / D) ^ θ⁻¹ :=
    Real.rpow_lt_rpow (scaleProd_pos hc0 k).le ((lt_div_iff₀ hD).mpr hr.1) (inv_pos.mpr hθ.1)
  have hr_hi : (r / D) ^ θ⁻¹ ≤ (scaleProd c (k - 1)) ^ θ⁻¹ :=
    Real.rpow_le_rpow (div_nonneg hrI.1.le hD.le) ((div_le_iff₀ hD).mpr hr.2) (inv_pos.mpr hθ.1).le
  constructor
  · have hlt := ((scaleProd_spectrumIndexStar_succ_lt hc0 hcSup hcSup1 hD hθ hrI).trans_le
      hr_hi).trans_le (rpow_le_scaleProd_spectrumIndex hc0 hcSup hcSup1 hθ (k - 1))
    by_contra hnot
    exact hlt.not_ge (scaleProd_antitone hc0 hc1 (by omega))
  · have hlt := ((scaleProd_spectrumIndex_succ_lt hc0 hcSup hcSup1 hθ k).trans hr_lo).trans_le
      (rpow_div_le_scaleProd_spectrumIndexStar hc0 hcSup hcSup1 hD hθ hrI)
    by_contra hnot
    exact hlt.not_ge (scaleProd_antitone hc0 hc1 (by omega))

private lemma spectrumIndexDoubleStar_bracket {c : ℕ → ℝ} {cSup D θ r : ℝ}
    (hc0 : ∀ k ≥ 1, 0 < c k) (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hD : 0 < D)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo 0 (min 1 D)) :
    scaleProd c (spectrumIndexDoubleStar c D θ r + 1) * D < r ^ θ⁻¹ ∧
      r ^ θ⁻¹ ≤ scaleProd c (spectrumIndexDoubleStar c D θ r) * D := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2.trans_le (min_le_left 1 D)
  have hrD : r < D := hr.2.trans_le (min_le_right 1 D)
  have hrpow_lt : r ^ θ⁻¹ < D :=
    ((Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 ((one_lt_inv₀ hθ.1).mpr hθ.2)).trans_eq
      (Real.rpow_one r)).trans hrD
  have ht0 : 0 < r ^ θ⁻¹ / D := div_pos (Real.rpow_pos_of_pos hr0 _) hD
  have hex_div := exists_scaleProd_lt hc0 hcSup hcSup1 ht0
  have hex : ∃ m : ℕ, scaleProd c m * D < r ^ θ⁻¹ :=
    let ⟨m, hm⟩ := hex_div
    ⟨m, (lt_div_iff₀ hD).mp hm⟩
  let m₀ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
  have heq : spectrumIndexDoubleStar c D θ r = m₀ - 1 :=
    dite_eq_left_of_eq_true (eq_true hex)
  have hlt : scaleProd c m₀ * D < r ^ θ⁻¹ :=
    @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0
    have hz : m₀ = 0 := by omega
    rw [hz, scaleProd_zero, one_mul] at hlt
    exact hrpow_lt.not_gt hlt
  have hge : r ^ θ⁻¹ ≤ scaleProd c (m₀ - 1) * D :=
    not_lt.mp (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex (m₀ - 1) (by omega))
  rw [heq, Nat.sub_add_cancel hm₀_pos]
  exact ⟨hlt, hge⟩

/-- Strict upper bracket $\delta_{l^{**}(\theta, r) + 1} D < r^{\theta^{-1}}$. -/
theorem scaleProd_spectrumIndexDoubleStar_succ_lt {c : ℕ → ℝ} {cSup D θ r : ℝ}
    (hc0 : ∀ k ≥ 1, 0 < c k) (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hD : 0 < D)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo 0 (min 1 D)) :
    scaleProd c (spectrumIndexDoubleStar c D θ r + 1) * D < r ^ θ⁻¹ :=
  (spectrumIndexDoubleStar_bracket hc0 hcSup hcSup1 hD hθ hr).1

/-- Lower bracket $r^{\theta^{-1}} \le \delta_{l^{**}(\theta, r)} D$. -/
theorem rpow_le_scaleProd_spectrumIndexDoubleStar {c : ℕ → ℝ} {cSup D θ r : ℝ}
    (hc0 : ∀ k ≥ 1, 0 < c k) (hcSup : ∀ k ≥ 1, c k ≤ cSup) (hcSup1 : cSup < 1) (hD : 0 < D)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo 0 (min 1 D)) :
    r ^ θ⁻¹ ≤ scaleProd c (spectrumIndexDoubleStar c D θ r) * D :=
  (spectrumIndexDoubleStar_bracket hc0 hcSup hcSup1 hD hθ hr).2

/-- Uniform bound $\sup_{0 < r < \min\{1, D\}} |l^{**}(\theta, r) - l^*(\theta, r)| < +\infty$. -/
theorem exists_spectrumIndexDoubleStar_sub_star_le {c : ℕ → ℝ} {cStar cSup D θ : ℝ}
    (hcStar : 0 < cStar) (hcLo : ∀ k ≥ 1, cStar ≤ c k) (hcSup : ∀ k ≥ 1, c k ≤ cSup)
    (hcSup1 : cSup < 1) (hD : 0 < D) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ B : ℕ, ∀ r ∈ Set.Ioo 0 (min 1 D),
      |(spectrumIndexDoubleStar c D θ r : ℤ) - (spectrumIndexStar c D θ r : ℤ)| ≤ B := by
  have hc0 : ∀ k ≥ 1, 0 < c k := fun k hk ↦ hcStar.trans_le (hcLo k hk)
  have hDθ : 0 < D ^ θ⁻¹ := Real.rpow_pos_of_pos hD _
  let K : ℝ := max (D / D ^ θ⁻¹) (D ^ θ⁻¹ / D)
  have hK : 0 < K := (div_pos hD hDθ).trans_le (le_max_left _ _)
  obtain ⟨B, hB⟩ := exists_index_gap_bound hcStar hcLo hcSup hcSup1 hK
  refine ⟨B, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hrI : r ∈ Set.Ioc 0 D := ⟨hr0, (hr.2.trans_le (min_le_right 1 D)).le⟩
  let u₁ : ℝ := r ^ θ⁻¹ / D
  let u₂ : ℝ := (r / D) ^ θ⁻¹
  have hu₁_pos : 0 < u₁ := div_pos (Real.rpow_pos_of_pos hr0 _) hD
  have hu₂_pos : 0 < u₂ := Real.rpow_pos_of_pos (div_pos hr0 hD) _
  have hu₂_eq : u₂ = r ^ θ⁻¹ / D ^ θ⁻¹ := Real.div_rpow hr0.le hD.le θ⁻¹
  have hu₂_le : u₂ ≤ K * u₁ := by
    have h1 : u₂ = (D / D ^ θ⁻¹) * u₁ := by
      rw [hu₂_eq]; dsimp [u₁]; field_simp [hD.ne', hDθ.ne']
    exact h1.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hu₁_pos.le)
  have hu₁_le : u₁ ≤ K * u₂ := by
    have h1 : u₁ = (D ^ θ⁻¹ / D) * u₂ := by
      rw [hu₂_eq]; dsimp [u₁]; field_simp [hD.ne', hDθ.ne']
    exact h1.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hu₂_pos.le)
  have hds_lo : scaleProd c (spectrumIndexDoubleStar c D θ r + 1) < u₁ :=
    (lt_div_iff₀ hD).mpr (scaleProd_spectrumIndexDoubleStar_succ_lt hc0 hcSup hcSup1 hD hθ hr)
  have hds_hi : u₁ ≤ scaleProd c (spectrumIndexDoubleStar c D θ r) :=
    (div_le_iff₀ hD).mpr (rpow_le_scaleProd_spectrumIndexDoubleStar hc0 hcSup hcSup1 hD hθ hr)
  have hd1 : spectrumIndexDoubleStar c D θ r - spectrumIndexStar c D θ r ≤ B :=
    hB _ _ u₁ u₂ hu₁_pos hu₂_le hds_hi
      (scaleProd_spectrumIndexStar_succ_lt hc0 hcSup hcSup1 hD hθ hrI)
  have hd2 : spectrumIndexStar c D θ r - spectrumIndexDoubleStar c D θ r ≤ B :=
    hB _ _ u₂ u₁ hu₂_pos hu₁_le
      (rpow_div_le_scaleProd_spectrumIndexStar hc0 hcSup hcSup1 hD hθ hrI) hds_lo
  exact abs_le.mpr ⟨by omega, by omega⟩

namespace CantorLikeStructure

variable {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}

/-- Level-$0$ evaluation $l(\theta, 0) = 0$ for any Cantor-like structure. -/
theorem spectrumIndex_zero (G : CantorLikeStructure d c n a) (θ : ℝ) :
    Papers.arxiv_2407_14837.spectrumIndex c θ 0 = 0 :=
  Papers.arxiv_2407_14837.spectrumIndex_zero G.c_lt_one θ

/-- Lower bound $k \le l(\theta, k)$ on any Cantor-like structure. -/
theorem le_spectrumIndex (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    k ≤ Papers.arxiv_2407_14837.spectrumIndex c θ k :=
  Papers.arxiv_2407_14837.le_spectrumIndex (c := c) (fun _ hk ↦ G.c_pos hk)
    (fun _ hk ↦ G.c_le_cSup hk) G.cSup_lt_one hθ k

/-- Strict upper bracket $\delta_{l(\theta, k) + 1} < (\delta_k)^{\theta^{-1}}$ on any Cantor-like
structure. -/
theorem scaleProd_spectrumIndex_succ_lt (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    scaleProd c (Papers.arxiv_2407_14837.spectrumIndex c θ k + 1) < (scaleProd c k) ^ θ⁻¹ :=
  Papers.arxiv_2407_14837.scaleProd_spectrumIndex_succ_lt (c := c) (fun _ hk ↦ G.c_pos hk)
    (fun _ hk ↦ G.c_le_cSup hk) G.cSup_lt_one hθ k

/-- Lower bracket $(\delta_k)^{\theta^{-1}} \le \delta_{l(\theta, k)}$ on any Cantor-like
structure. -/
theorem rpow_le_scaleProd_spectrumIndex (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (scaleProd c k) ^ θ⁻¹ ≤ scaleProd c (Papers.arxiv_2407_14837.spectrumIndex c θ k) :=
  Papers.arxiv_2407_14837.rpow_le_scaleProd_spectrumIndex (c := c) (fun _ hk ↦ G.c_pos hk)
    (fun _ hk ↦ G.c_le_cSup hk) G.cSup_lt_one hθ k

/-- `IsGreatest` characterization of $l(\theta, k)$ ($k \ge 1$) on any Cantor-like structure. -/
theorem spectrumIndex_eq_isGreatest (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {l : ℕ | 1 ≤ l ∧ (scaleProd c k) ^ θ⁻¹ ≤ scaleProd c l}
      (Papers.arxiv_2407_14837.spectrumIndex c θ k) :=
  Papers.arxiv_2407_14837.spectrumIndex_eq_isGreatest (c := c) (fun _ hm ↦ G.c_pos hm)
    (fun _ hm ↦ G.c_le_cSup hm) G.cSup_lt_one hθ hk

/-- Monotonicity of $k \mapsto l(\theta, k)$ on any Cantor-like structure. -/
theorem spectrumIndex_mono (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Monotone (Papers.arxiv_2407_14837.spectrumIndex c θ) :=
  Papers.arxiv_2407_14837.spectrumIndex_mono (c := c) (fun _ hm ↦ G.c_pos hm)
    (fun _ hm ↦ G.c_le_cSup hm) G.cSup_lt_one hθ

/-- Uniform bound on $l(\theta, k) - l(\theta, k - 1)$ on any Cantor-like structure. -/
theorem exists_spectrumIndex_sub_le (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ B : ℕ, ∀ k ≥ 1,
      Papers.arxiv_2407_14837.spectrumIndex c θ k -
        Papers.arxiv_2407_14837.spectrumIndex c θ (k - 1) ≤ B :=
  Papers.arxiv_2407_14837.exists_spectrumIndex_sub_le G.cStar_pos G.cStar_le_c
    (fun _ hk ↦ G.c_le_cSup hk) G.cSup_lt_one hθ

/-- Uniform bound on $|l^{**}(\theta, r) - l^*(\theta, r)|$ over $0 < r < \min\{1, |J|\}$ on any
Cantor-like structure. -/
theorem exists_spectrumIndexDoubleStar_sub_star_le (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ B : ℕ, ∀ r ∈ Set.Ioo 0 (min 1 (Metric.diam G.baseSet)),
      |(spectrumIndexDoubleStar c (Metric.diam G.baseSet) θ r : ℤ) -
        (spectrumIndexStar c (Metric.diam G.baseSet) θ r : ℤ)| ≤ B :=
  Papers.arxiv_2407_14837.exists_spectrumIndexDoubleStar_sub_star_le G.cStar_pos G.cStar_le_c
    (fun _ hk ↦ G.c_le_cSup hk) G.cSup_lt_one G.diam_baseSet_pos hθ

end CantorLikeStructure

end SpectrumIndices

/-! ### Spectrum Ratios and Main Spectrum Formulas -/

section MainSpectrumTheorems

/-- The level-$k$ Cantor-like spectrum ratio
$$\frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}.$$ -/
noncomputable def cantorLikeSpectrumRatio (c : ℕ → ℝ) (n : ℕ → ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  Real.log (∏ i ∈ Finset.Ioc k (spectrumIndex c θ k), (n i : ℝ)) /
    ((1 - θ⁻¹) * Real.log (scaleProd c k))

/-- Definitional unfolding of `cantorLikeSpectrumRatio`. -/
theorem cantorLikeSpectrumRatio_def (c : ℕ → ℝ) (n : ℕ → ℕ) (θ : ℝ) (k : ℕ) :
    cantorLikeSpectrumRatio c n θ k =
      Real.log (∏ i ∈ Finset.Ioc k (spectrumIndex c θ k), (n i : ℝ)) /
        ((1 - θ⁻¹) * Real.log (scaleProd c k)) := by
  rfl

/-- Natural-number product cast representation of `cantorLikeSpectrumRatio`. -/
theorem cantorLikeSpectrumRatio_eq_natCast_prod (c : ℕ → ℝ) (n : ℕ → ℕ) (θ : ℝ) (k : ℕ) :
    cantorLikeSpectrumRatio c n θ k =
      Real.log (((∏ i ∈ Finset.Ioc k (spectrumIndex c θ k), n i : ℕ) : ℝ)) /
        ((1 - θ⁻¹) * Real.log (scaleProd c k)) := by
  rw [cantorLikeSpectrumRatio_def, Nat.cast_prod]

/-- Asymptotic `ℝ≥0∞`-valued Assouad spectrum formula
$$\limsup_{k \to \infty}
  \frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}$$
for Cantor-like sets. -/
noncomputable def cantorLikeAssouadSpectrumFormula (c : ℕ → ℝ) (n : ℕ → ℕ) (θ : ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (cantorLikeSpectrumRatio c n θ k)) Filter.atTop

/-- Definitional unfolding of `cantorLikeAssouadSpectrumFormula`. -/
theorem cantorLikeAssouadSpectrumFormula_def (c : ℕ → ℝ) (n : ℕ → ℕ) (θ : ℝ) :
    cantorLikeAssouadSpectrumFormula c n θ =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (cantorLikeSpectrumRatio c n θ k))
        Filter.atTop := by
  rfl

/-- Asymptotic `ℝ≥0∞`-valued lower spectrum formula
$$\liminf_{k \to \infty}
  \frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}$$
for Cantor-like sets. -/
noncomputable def cantorLikeLowerSpectrumFormula (c : ℕ → ℝ) (n : ℕ → ℕ) (θ : ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (cantorLikeSpectrumRatio c n θ k)) Filter.atTop

/-- Definitional unfolding of `cantorLikeLowerSpectrumFormula`. -/
theorem cantorLikeLowerSpectrumFormula_def (c : ℕ → ℝ) (n : ℕ → ℕ) (θ : ℝ) :
    cantorLikeLowerSpectrumFormula c n θ =
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (cantorLikeSpectrumRatio c n θ k))
        Filter.atTop := by
  rfl

private lemma scaleProd_lt_one_of_pos {c : ℕ → ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hc1 : ∀ k ≥ 1, c k < 1) {k : ℕ} (hk : 1 ≤ k) : scaleProd c k < 1 := by
  simpa only [scaleProd_zero] using
    scaleProd_strictAnti hc0 hc1 (Nat.pos_iff_ne_zero.mpr (by omega))

private lemma spectrum_denom_pos {c : ℕ → ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hc1 : ∀ k ≥ 1, c k < 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < (1 - θ⁻¹) * Real.log (scaleProd c k) :=
  mul_pos_of_neg_of_neg (sub_neg.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2))
    (Real.log_neg (scaleProd_pos hc0 k) (scaleProd_lt_one_of_pos hc0 hc1 hk))

/-- Nonnegativity of `cantorLikeSpectrumRatio c n θ k` for $k \ge 1$ and $\theta \in (0, 1)$. -/
theorem cantorLikeSpectrumRatio_nonneg {c : ℕ → ℝ} {n : ℕ → ℕ} (hn : ∀ k ≥ 1, 2 ≤ n k)
    (hc0 : ∀ k ≥ 1, 0 < c k) (hc1 : ∀ k ≥ 1, c k < 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ cantorLikeSpectrumRatio c n θ k := by
  have hprod_nat : 1 ≤ ∏ i ∈ Finset.Ioc k (spectrumIndex c θ k), n i :=
    Finset.one_le_prod fun i hi ↦ by
      have hi1 : 1 ≤ i := by rw [Finset.mem_Ioc] at hi; omega
      exact le_trans (by norm_num : 1 ≤ 2) (hn i hi1)
  have hprod_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.Ioc k (spectrumIndex c θ k), (n i : ℝ) := by
    exact_mod_cast hprod_nat
  exact div_nonneg (Real.log_nonneg hprod_ge1) (spectrum_denom_pos hc0 hc1 hθ hk).le

private lemma ofReal_liminf_atTop_of_bdd {u : ℕ → ℝ} {B : ℝ}
    (hu0 : ∀ᶠ k in Filter.atTop, 0 ≤ u k) (huB : ∀ᶠ k in Filter.atTop, u k ≤ B) :
    ENNReal.ofReal (Filter.liminf u Filter.atTop) =
      Filter.liminf (fun k ↦ ENNReal.ofReal (u k)) Filter.atTop ∧
      0 ≤ Filter.liminf u Filter.atTop := by
  have hbd : Filter.atTop.IsBoundedUnder (· ≥ ·) u := ⟨0, eventually_map.mpr hu0⟩
  have hcob : Filter.atTop.IsCoboundedUnder (· ≥ ·) u :=
    ⟨B, fun a ha ↦ let ⟨_, hax, hxB⟩ := ((eventually_map.mp ha).and huB).exists; hax.trans hxB⟩
  refine ⟨le_antisymm ?_ ?_, le_liminf_of_le hcob hu0⟩
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_lt_of_lt_liminf (not_le.mp fun hle ↦
      hb.not_ge (ENNReal.ofReal_le_of_le_toReal hle)) hbd] with k hk
    exact ENNReal.ofReal_toReal hb.ne_top ▸ ENNReal.ofReal_le_ofReal hk.le
  · refine le_of_forall_gt fun b hb ↦ ?_
    obtain ⟨s, hbs, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    exact (liminf_le_of_frequently_le' ((frequently_lt_of_liminf_lt hcob (not_le.mp fun hge ↦
      hbs.not_ge ((ENNReal.ofReal_le_ofReal hge).trans_eq' ENNReal.ofReal_coe_nnreal))).mono
      fun k hk ↦ ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hk.le)).trans_lt hs_lt

namespace CantorLikeStructure

variable {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}

/-- Uniform upper bound `cantorLikeSpectrumRatio c n θ k ≤ log M / (-log cSup)` on any Cantor-like
structure for $k \ge 1$ and $\theta \in (0, 1)$. -/
theorem cantorLikeSpectrumRatio_le (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    cantorLikeSpectrumRatio c n θ k ≤ Real.log (G.branchBound : ℝ) / (-Real.log G.cSup) := by
  let l : ℕ := Papers.arxiv_2407_14837.spectrumIndex c θ k
  have hkl : k ≤ l := G.le_spectrumIndex hθ k
  have hlogM_nn : 0 ≤ Real.log (G.branchBound : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) G.two_le_branchBound)
  have hlogc_pos : 0 < -Real.log G.cSup := neg_pos.mpr (Real.log_neg G.cSup_pos G.cSup_lt_one)
  rcases eq_or_lt_of_le hkl with h_eq | h_lt
  · rw [cantorLikeSpectrumRatio_def, show Papers.arxiv_2407_14837.spectrumIndex c θ k = k from
      h_eq.symm]
    simp [div_nonneg hlogM_nn hlogc_pos.le]
  · have hlk_pos : (0 : ℝ) < (l - k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hprod_n : ∏ i ∈ Finset.Ioc k l, (n i : ℝ) ≤ (G.branchBound : ℝ) ^ (l - k) := by
      calc ∏ i ∈ Finset.Ioc k l, (n i : ℝ)
        _ ≤ ∏ _i ∈ Finset.Ioc k l, (G.branchBound : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
              (fun i hi ↦ by
                exact_mod_cast G.n_le_branchBound (by rw [Finset.mem_Ioc] at hi; omega))
        _ = (G.branchBound : ℝ) ^ (l - k) := by simp
    have hprod_n_pos : 0 < ∏ i ∈ Finset.Ioc k l, (n i : ℝ) :=
      Finset.prod_pos fun i hi ↦ by
        have := G.two_le_n i (by rw [Finset.mem_Ioc] at hi; omega)
        exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) this
    have hnum_le : Real.log (∏ i ∈ Finset.Ioc k l, (n i : ℝ)) ≤
        ((l - k : ℕ) : ℝ) * Real.log (G.branchBound : ℝ) :=
      (Real.log_le_log hprod_n_pos hprod_n).trans_eq (Real.log_pow _ _)
    have hδk_pos : 0 < scaleProd c k := scaleProd_pos (fun _ hm ↦ G.c_pos hm) k
    have hδl_le : scaleProd c l ≤ scaleProd c k * G.cSup ^ (l - k) := by
      have hl_add : k + (l - k) = l := by omega
      rw [← hl_add, scaleProd_add]
      refine mul_le_mul_of_nonneg_left ?_ hδk_pos.le
      exact (Finset.prod_le_prod₀
        (fun i hi ↦ (G.c_pos (by rw [Finset.mem_Ioc] at hi; omega)).le)
        (fun i hi ↦ G.c_le_cSup (by rw [Finset.mem_Ioc] at hi; omega))).trans_eq (by simp)
    have hrpow_le := (G.rpow_le_scaleProd_spectrumIndex hθ k).trans hδl_le
    have hlog_ineq := Real.log_le_log (Real.rpow_pos_of_pos hδk_pos _) hrpow_le
    rw [Real.log_rpow hδk_pos, Real.log_mul hδk_pos.ne' (pow_pos G.cSup_pos _).ne',
      Real.log_pow] at hlog_ineq
    have hden_ge : ((l - k : ℕ) : ℝ) * (-Real.log G.cSup) ≤
        (1 - θ⁻¹) * Real.log (scaleProd c k) := by linarith
    have hden_pos := spectrum_denom_pos (c := c) (fun _ hm ↦ G.c_pos hm) G.c_lt_one hθ hk
    rw [cantorLikeSpectrumRatio_def,
      ← mul_div_mul_left (Real.log (G.branchBound : ℝ)) (-Real.log G.cSup) hlk_pos.ne']
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hlk_pos.le hlogM_nn)
        (mul_pos hlk_pos hlogc_pos) hden_ge)

/-- Real-valued `Filter.limsup` representation of `cantorLikeAssouadSpectrumFormula` via
`ENNReal.ofReal` on any Cantor-like structure. -/
theorem cantorLikeAssouadSpectrumFormula_eq_ofReal (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    cantorLikeAssouadSpectrumFormula c n θ =
      ENNReal.ofReal (Filter.limsup (cantorLikeSpectrumRatio c n θ) Filter.atTop) := by
  have hu0 : ∀ᶠ k in Filter.atTop, 0 ≤ cantorLikeSpectrumRatio c n θ k :=
    eventually_atTop.mpr ⟨1, fun _ hk ↦
      cantorLikeSpectrumRatio_nonneg G.two_le_n (fun _ hm ↦ G.c_pos hm) G.c_lt_one hθ hk⟩
  have hbd : Filter.atTop.IsBoundedUnder (· ≤ ·) (cantorLikeSpectrumRatio c n θ) :=
    ⟨Real.log (G.branchBound : ℝ) / (-Real.log G.cSup),
      eventually_map.mpr (eventually_atTop.mpr ⟨1, fun _ hk ↦ G.cantorLikeSpectrumRatio_le hθ hk⟩)⟩
  rw [cantorLikeAssouadSpectrumFormula_def]
  exact (ENNReal.ofReal_limsup (IsCoboundedUnder.of_frequently_ge hu0.frequently) hbd).symm

/-- `toReal` evaluation of `cantorLikeAssouadSpectrumFormula` on any Cantor-like structure. -/
theorem toReal_cantorLikeAssouadSpectrumFormula (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (cantorLikeAssouadSpectrumFormula c n θ).toReal =
      Filter.limsup (cantorLikeSpectrumRatio c n θ) Filter.atTop := by
  have hu0 : ∀ᶠ k in Filter.atTop, 0 ≤ cantorLikeSpectrumRatio c n θ k :=
    eventually_atTop.mpr ⟨1, fun _ hk ↦
      cantorLikeSpectrumRatio_nonneg G.two_le_n (fun _ hm ↦ G.c_pos hm) G.c_lt_one hθ hk⟩
  have hbd : Filter.atTop.IsBoundedUnder (· ≤ ·) (cantorLikeSpectrumRatio c n θ) :=
    ⟨Real.log (G.branchBound : ℝ) / (-Real.log G.cSup),
      eventually_map.mpr (eventually_atTop.mpr ⟨1, fun _ hk ↦ G.cantorLikeSpectrumRatio_le hθ hk⟩)⟩
  rw [G.cantorLikeAssouadSpectrumFormula_eq_ofReal hθ,
    ENNReal.toReal_ofReal (le_limsup_of_frequently_le hu0.frequently hbd)]

/-- Real-valued `Filter.liminf` representation of `cantorLikeLowerSpectrumFormula` via
`ENNReal.ofReal` on any Cantor-like structure. -/
theorem cantorLikeLowerSpectrumFormula_eq_ofReal (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    cantorLikeLowerSpectrumFormula c n θ =
      ENNReal.ofReal (Filter.liminf (cantorLikeSpectrumRatio c n θ) Filter.atTop) := by
  have hu0 : ∀ᶠ k in Filter.atTop, 0 ≤ cantorLikeSpectrumRatio c n θ k :=
    eventually_atTop.mpr ⟨1, fun _ hk ↦
      cantorLikeSpectrumRatio_nonneg G.two_le_n (fun _ hm ↦ G.c_pos hm) G.c_lt_one hθ hk⟩
  have huB : ∀ᶠ k in Filter.atTop,
      cantorLikeSpectrumRatio c n θ k ≤ Real.log (G.branchBound : ℝ) / (-Real.log G.cSup) :=
    eventually_atTop.mpr ⟨1, fun _ hk ↦ G.cantorLikeSpectrumRatio_le hθ hk⟩
  rw [cantorLikeLowerSpectrumFormula_def]
  exact (ofReal_liminf_atTop_of_bdd hu0 huB).1.symm

/-- `toReal` evaluation of `cantorLikeLowerSpectrumFormula` on any Cantor-like structure. -/
theorem toReal_cantorLikeLowerSpectrumFormula (G : CantorLikeStructure d c n a) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (cantorLikeLowerSpectrumFormula c n θ).toReal =
      Filter.liminf (cantorLikeSpectrumRatio c n θ) Filter.atTop := by
  have hu0 : ∀ᶠ k in Filter.atTop, 0 ≤ cantorLikeSpectrumRatio c n θ k :=
    eventually_atTop.mpr ⟨1, fun _ hk ↦
      cantorLikeSpectrumRatio_nonneg G.two_le_n (fun _ hm ↦ G.c_pos hm) G.c_lt_one hθ hk⟩
  have huB : ∀ᶠ k in Filter.atTop,
      cantorLikeSpectrumRatio c n θ k ≤ Real.log (G.branchBound : ℝ) / (-Real.log G.cSup) :=
    eventually_atTop.mpr ⟨1, fun _ hk ↦ G.cantorLikeSpectrumRatio_le hθ hk⟩
  obtain ⟨heq, hnn⟩ := ofReal_liminf_atTop_of_bdd hu0 huB
  rw [cantorLikeLowerSpectrumFormula_def, ← heq, ENNReal.toReal_ofReal hnn]

end CantorLikeStructure

private lemma scaleFun_mul_log_error {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}
    (G : CantorLikeStructure d c n a) {M_h : ℝ}
    (hM_h : ∀ r : ℝ, 0 < G.scaleFun r ∧ G.scaleFun r ≤ M_h)
    {p : ℕ} (hp : 1 ≤ p) {s : ℝ}
    (hlo : scaleProd c p * Metric.diam G.baseSet < s)
    (hhi : s ≤ scaleProd c (p - 1) * Metric.diam G.baseSet) :
    |Real.log s - Real.log (scaleProd c p)| ≤
        |Real.log (Metric.diam G.baseSet)| + (-Real.log G.cStar) ∧
      |G.scaleFun s * Real.log s + Real.log (wordCount n p : ℝ)| ≤
        M_h * (|Real.log (Metric.diam G.baseSet)| + (-Real.log G.cStar)) := by
  let D : ℝ := Metric.diam G.baseSet
  have hD : 0 < D := G.diam_baseSet_pos
  have hδp_pos : 0 < scaleProd c p := scaleProd_pos (fun _ hm ↦ G.c_pos hm) p
  have hδp_lt1 : scaleProd c p < 1 :=
    scaleProd_lt_one_of_pos (fun _ hm ↦ G.c_pos hm) G.c_lt_one hp
  have hs0 : 0 < s := (mul_pos hδp_pos hD).trans hlo
  have hs_hi : s ≤ (scaleProd c p / G.cStar) * D := by
    have hpeq : p - 1 + 1 = p := by omega
    have h1 : scaleProd c (p - 1) * G.cStar ≤ scaleProd c p := by
      rw [← hpeq, scaleProd_succ]
      exact mul_le_mul_of_nonneg_left (G.cStar_le_c (p - 1 + 1) (by omega))
        (scaleProd_pos (fun _ hm ↦ G.c_pos hm) (p - 1)).le
    exact hhi.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ G.cStar_pos).mpr h1) hD.le)
  have hlog_lo : Real.log D ≤ Real.log s - Real.log (scaleProd c p) := by
    have h := (Real.log_lt_log_iff (mul_pos hδp_pos hD) hs0).mpr hlo
    rw [Real.log_mul hδp_pos.ne' hD.ne'] at h; linarith
  have hlog_hi : Real.log s - Real.log (scaleProd c p) ≤ Real.log D - Real.log G.cStar := by
    have h := Real.log_le_log hs0 hs_hi
    rw [Real.log_mul (div_pos hδp_pos G.cStar_pos).ne' hD.ne',
      Real.log_div hδp_pos.ne' G.cStar_pos.ne'] at h; linarith
  have habs_log : |Real.log s - Real.log (scaleProd c p)| ≤ |Real.log D| + (-Real.log G.cStar) :=
    abs_le.mpr ⟨by linarith [neg_abs_le (Real.log D)], by linarith [le_abs_self (Real.log D)]⟩
  have hh_mul : G.scaleFun s * Real.log (scaleProd c p) = -Real.log (wordCount n p : ℝ) := by
    rw [G.scaleFun_eq_of_mem_Ioc hp hlo hhi, div_mul_eq_mul_div, div_neg,
      mul_div_cancel_right₀ _ (Real.log_neg hδp_pos hδp_lt1).ne]
  refine ⟨habs_log, ?_⟩
  have hrew : G.scaleFun s * Real.log s + Real.log (wordCount n p : ℝ) =
      G.scaleFun s * (Real.log s - Real.log (scaleProd c p)) := by
    rw [mul_sub, hh_mul]; ring
  rw [hrew, abs_mul, abs_of_pos (hM_h s).1]
  exact mul_le_mul (hM_h s).2 habs_log (abs_nonneg _) ((hM_h s).1.le.trans (hM_h s).2)

private lemma abs_log_wordCount_sub_le {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}
    (G : CantorLikeStructure d c n a) {B p q : ℕ} (hpq : p - q ≤ B) (hqp : q - p ≤ B) :
    |Real.log (wordCount n p : ℝ) - Real.log (wordCount n q : ℝ)| ≤
      (B : ℝ) * Real.log (G.branchBound : ℝ) := by
  have hbr_pos : (0 : ℝ) < G.branchBound := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) G.two_le_branchBound
  have hbound : ∀ {u v : ℕ}, u ≤ v → v - u ≤ B →
      |Real.log (wordCount n u : ℝ) - Real.log (wordCount n v : ℝ)| ≤
        (B : ℝ) * Real.log (G.branchBound : ℝ) := fun {u v} huv hvB ↦ by
    have hvu_eq : u + (v - u) = v := by omega
    have hw_lo : wordCount n u ≤ wordCount n v := by
      rw [← hvu_eq, wordCount_add]
      exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i hi ↦
        lt_of_lt_of_le (by norm_num : 0 < 2) (G.two_le_n i (by rw [Finset.mem_Ioc] at hi; omega)))
    have hw_hi : wordCount n v ≤ wordCount n u * G.branchBound ^ B := by
      rw [← hvu_eq, wordCount_add]
      refine Nat.mul_le_mul_left _ ((Finset.prod_le_prod fun i hi ↦
        G.n_le_branchBound (by rw [Finset.mem_Ioc] at hi; omega)).trans ?_)
      rw [Finset.prod_const, Nat.card_Ioc, Nat.add_sub_cancel_left]
      exact Nat.pow_le_pow_right (by linarith [G.two_le_branchBound]) hvB
    have hpos_u : (0 : ℝ) < wordCount n u := by exact_mod_cast wordCount_pos G.two_le_n u
    have hpos_v : (0 : ℝ) < wordCount n v := by exact_mod_cast wordCount_pos G.two_le_n v
    have hlog_le : Real.log (wordCount n u : ℝ) ≤ Real.log (wordCount n v : ℝ) :=
      Real.log_le_log hpos_u (by exact_mod_cast hw_lo)
    have hlog_hi : Real.log (wordCount n v : ℝ) ≤
        Real.log (wordCount n u : ℝ) + (B : ℝ) * Real.log (G.branchBound : ℝ) := by
      have hcast : (wordCount n v : ℝ) ≤ (wordCount n u : ℝ) * (G.branchBound : ℝ) ^ B := by
        exact_mod_cast hw_hi
      have h := Real.log_le_log hpos_v hcast
      rwa [Real.log_mul hpos_u.ne' (pow_pos hbr_pos B).ne', Real.log_pow] at h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlog_le)]
    linarith
  rcases le_total p q with hle | hle
  · exact hbound hle hqp
  · rw [abs_sub_comm]; exact hbound hle hpq

private lemma exists_scaleFun_spectrumRatio_diff_bound {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ}
    {a : ℕ → ℝ} (G : CantorLikeStructure d c n a) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ ⦃r : ℝ⦄, r ∈ Set.Ioo 0 (min 1 (Metric.diam G.baseSet)) →
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        scaleProd c k * Metric.diam G.baseSet < r →
        r ≤ scaleProd c (k - 1) * Metric.diam G.baseSet →
        |(|(G.scaleFun r * Real.log r - G.scaleFun (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
            ((1 - θ⁻¹) * Real.log r)|) - cantorLikeSpectrumRatio c n θ k| ≤
          C_err / ((1 - θ⁻¹) * Real.log r) := by
  have hD : 0 < Metric.diam G.baseSet := G.diam_baseSet_pos
  obtain ⟨m_h, M_h, hm_h, hbd_h⟩ := G.exists_scaleFun_bounds
  have hM_spec : ∀ s : ℝ, 0 < G.scaleFun s ∧ G.scaleFun s ≤ M_h :=
    fun s ↦ ⟨hm_h.trans_le (hbd_h s).1, (hbd_h s).2⟩
  have hM_nn : 0 ≤ M_h := (hM_spec 1).1.le.trans (hM_spec 1).2
  obtain ⟨B₁, hB₁⟩ := G.exists_spectrumIndexDoubleStar_sub_star_le hθ
  obtain ⟨B₂, hB₂⟩ := G.exists_spectrumIndex_sub_le hθ
  let B : ℕ := B₁ + B₂ + 1
  have hcStar_lt1 : G.cStar < 1 := (G.cStar_le_c 1 le_rfl).trans_lt (G.c_lt_one 1 le_rfl)
  let L_rad : ℝ := |Real.log (Metric.diam G.baseSet)| + (-Real.log G.cStar)
  have hL_nn : 0 ≤ L_rad :=
    add_nonneg (abs_nonneg _) (neg_pos.mpr (Real.log_neg G.cStar_pos hcStar_lt1)).le
  let S_max : ℝ := Real.log (G.branchBound : ℝ) / (-Real.log G.cSup)
  have hlogM_nn : 0 ≤ Real.log (G.branchBound : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) G.two_le_branchBound)
  have hS_nn : 0 ≤ S_max :=
    div_nonneg hlogM_nn (neg_pos.mpr (Real.log_neg G.cSup_pos G.cSup_lt_one)).le
  have h1θ_pos : 0 < θ⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2)
  let K_num : ℝ := 2 * (M_h * L_rad) + (B : ℝ) * Real.log (G.branchBound : ℝ)
  let K_den : ℝ := (θ⁻¹ - 1) * L_rad
  refine ⟨K_num + S_max * K_den, by positivity, fun r hr k hk hlo hhi ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2.trans_le (min_le_left 1 (Metric.diam G.baseSet))
  obtain ⟨hlog_r, herr_r⟩ := scaleFun_mul_log_error G hM_spec hk hlo hhi
  let l_ds : ℕ := spectrumIndexDoubleStar c (Metric.diam G.baseSet) θ r
  let j : ℕ := l_ds + 1
  have hj_lo : scaleProd c j * Metric.diam G.baseSet < r ^ θ⁻¹ :=
    scaleProd_spectrumIndexDoubleStar_succ_lt (c := c) (fun _ hm ↦ G.c_pos hm)
      (fun _ hm ↦ G.c_le_cSup hm) G.cSup_lt_one hD hθ hr
  have hj_hi : r ^ θ⁻¹ ≤ scaleProd c (j - 1) * Metric.diam G.baseSet :=
    rpow_le_scaleProd_spectrumIndexDoubleStar (c := c) (fun _ hm ↦ G.c_pos hm)
      (fun _ hm ↦ G.c_le_cSup hm) G.cSup_lt_one hD hθ hr
  obtain ⟨-, herr_rθ⟩ := scaleFun_mul_log_error G hM_spec (Nat.succ_pos l_ds) hj_lo hj_hi
  let l : ℕ := spectrumIndex c θ k
  have hstar := spectrumIndex_pred_le_star_le (c := c) (fun _ hm ↦ G.c_pos hm)
    (fun _ hm ↦ G.c_le_cSup hm) G.cSup_lt_one hD hθ ⟨hlo, hhi⟩
  have hds_diff := abs_le.mp (hB₁ r hr)
  have hstep_diff := hB₂ k hk
  have hjl_diff : |Real.log (wordCount n j : ℝ) - Real.log (wordCount n l : ℝ)| ≤
      (B : ℝ) * Real.log (G.branchBound : ℝ) :=
    abs_log_wordCount_sub_le G (B := B) (by omega) (by omega)
  have hkl : k ≤ l := G.le_spectrumIndex hθ k
  have hAk_eq : Real.log (∏ i ∈ Finset.Ioc k l, (n i : ℝ)) =
      Real.log (wordCount n l : ℝ) - Real.log (wordCount n k : ℝ) := by
    have hl_add : k + (l - k) = l := by omega
    have hw_add := wordCount_add n k (l - k)
    rw [hl_add] at hw_add
    have hw_cast : (wordCount n l : ℝ) =
        (wordCount n k : ℝ) * ∏ i ∈ Finset.Ioc k l, (n i : ℝ) := by
      rw [hw_add, Nat.cast_mul, Nat.cast_prod]
    have hwk_pos : (0 : ℝ) < wordCount n k := by exact_mod_cast wordCount_pos G.two_le_n k
    have hpr_pos : (0 : ℝ) < ∏ i ∈ Finset.Ioc k l, (n i : ℝ) :=
      Finset.prod_pos fun i hi ↦ by
        exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2)
          (G.two_le_n i (by rw [Finset.mem_Ioc] at hi; omega))
    rw [hw_cast, Real.log_mul hwk_pos.ne' hpr_pos.ne', add_sub_cancel_left]
  let N_num : ℝ := G.scaleFun r * Real.log r - G.scaleFun (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)
  let A_k : ℝ := Real.log (∏ i ∈ Finset.Ioc k l, (n i : ℝ))
  have hnum_id : N_num - A_k =
      (G.scaleFun r * Real.log r + Real.log (wordCount n k : ℝ)) -
        (G.scaleFun (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹) + Real.log (wordCount n j : ℝ)) +
        (Real.log (wordCount n j : ℝ) - Real.log (wordCount n l : ℝ)) := by
    dsimp [N_num, A_k]; rw [hAk_eq]; ring
  have hnum_err : |N_num - A_k| ≤ K_num := by
    rw [hnum_id]
    calc |((G.scaleFun r * Real.log r + Real.log (wordCount n k : ℝ)) -
            (G.scaleFun (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹) + Real.log (wordCount n j : ℝ))) +
            (Real.log (wordCount n j : ℝ) - Real.log (wordCount n l : ℝ))|
      _ ≤ |(G.scaleFun r * Real.log r + Real.log (wordCount n k : ℝ)) -
            (G.scaleFun (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹) + Real.log (wordCount n j : ℝ))| +
            |Real.log (wordCount n j : ℝ) - Real.log (wordCount n l : ℝ)| := abs_add_le _ _
      _ ≤ (|G.scaleFun r * Real.log r + Real.log (wordCount n k : ℝ)| +
            |G.scaleFun (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹) + Real.log (wordCount n j : ℝ)|) +
            |Real.log (wordCount n j : ℝ) - Real.log (wordCount n l : ℝ)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (M_h * L_rad + M_h * L_rad) + (B : ℝ) * Real.log (G.branchBound : ℝ) :=
          add_le_add (add_le_add herr_r herr_rθ) hjl_diff
      _ = K_num := by dsimp [K_num]; ring
  let U : ℝ := (1 - θ⁻¹) * Real.log r
  let V : ℝ := (1 - θ⁻¹) * Real.log (scaleProd c k)
  have hU_pos : 0 < U :=
    mul_pos_of_neg_of_neg (sub_neg.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2)) (Real.log_neg hr0 hr1)
  have hV_pos : 0 < V := spectrum_denom_pos (c := c) (fun _ hm ↦ G.c_pos hm) G.c_lt_one hθ hk
  let R_k : ℝ := cantorLikeSpectrumRatio c n θ k
  have hRk_nn : 0 ≤ R_k :=
    cantorLikeSpectrumRatio_nonneg G.two_le_n (fun _ hm ↦ G.c_pos hm) G.c_lt_one hθ hk
  have hRk_le : R_k ≤ S_max := G.cantorLikeSpectrumRatio_le hθ hk
  have hAk_mul : R_k * V = A_k := div_mul_cancel₀ A_k hV_pos.ne'
  have hVU_err : |V - U| ≤ K_den := by
    have hrew : V - U = (1 - θ⁻¹) * (Real.log (scaleProd c k) - Real.log r) := by
      dsimp [U, V]; ring
    rw [hrew, abs_mul, show |1 - θ⁻¹| = θ⁻¹ - 1 by rw [abs_of_neg (by linarith)]; ring,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hlog_r h1θ_pos.le
  have hquot_id : N_num / U - R_k = ((N_num - A_k) + R_k * (V - U)) / U := by
    rw [← hAk_mul]; field_simp [hU_pos.ne']; ring
  refine (abs_of_nonneg hRk_nn ▸ abs_abs_sub_abs_le_abs_sub (N_num / U) R_k).trans ?_
  rw [hquot_id, abs_div, abs_of_pos hU_pos]
  refine div_le_div_of_nonneg_right ?_ hU_pos.le
  calc |(N_num - A_k) + R_k * (V - U)|
    _ ≤ |N_num - A_k| + |R_k * (V - U)| := abs_add_le _ _
    _ = |N_num - A_k| + R_k * |V - U| := by rw [abs_mul, abs_of_nonneg hRk_nn]
    _ ≤ K_num + S_max * K_den :=
        add_le_add hnum_err (mul_le_mul hRk_le hVU_err (abs_nonneg _) hS_nn)

private lemma limsup_ofReal_le_of_tendsto_abs_sub {α β : Type*} {f : Filter α} {g : Filter β}
    {u : α → ℝ} {v : β → ℝ} {φ : α → β}
    (hφ : Tendsto φ f g) (hdiff : Tendsto (fun x ↦ |u x - v (φ x)|) f (𝓝 0)) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (u x)) f ≤
      Filter.limsup (fun y ↦ ENNReal.ofReal (v y)) g := by
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨s, hs_gt, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨s₁, hs₁_gt, hs₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs_gt
  have hev_v : ∀ᶠ y in g, v y < (s₁ : ℝ) := by
    filter_upwards [eventually_lt_of_limsup_lt hs₁_gt (by isBoundedDefault)] with y hy
    exact not_le.mp fun hge ↦ hy.not_ge (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hge)
  have hev_d : ∀ᶠ x in f, |u x - v (φ x)| < (s : ℝ) - (s₁ : ℝ) :=
    hdiff.eventually (eventually_lt_nhds (sub_pos.mpr (by exact_mod_cast hs₁_lt)))
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt hs_lt
  filter_upwards [hφ.eventually hev_v, hev_d] with x hvx hdx
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hdx).2])

private lemma le_liminf_ofReal_of_tendsto_abs_sub {α β : Type*} {f : Filter α} {g : Filter β}
    {u : α → ℝ} {v : β → ℝ} {φ : α → β}
    (hφ : Tendsto φ f g) (hdiff : Tendsto (fun x ↦ |u x - v (φ x)|) f (𝓝 0)) :
    Filter.liminf (fun y ↦ ENNReal.ofReal (v y)) g ≤
      Filter.liminf (fun x ↦ ENNReal.ofReal (u x)) f := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  obtain ⟨s, hbs, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨s₁, hs₁_gt, hs₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs_lt
  have hev_v : ∀ᶠ y in g, (s₁ : ℝ) < v y := by
    filter_upwards [eventually_lt_of_lt_liminf hs₁_lt (by isBoundedDefault)] with y hy
    exact not_le.mp fun hle ↦ hy.not_ge (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hle)
  have hev_d : ∀ᶠ x in f, |u x - v (φ x)| < (s₁ : ℝ) - (s : ℝ) :=
    hdiff.eventually (eventually_lt_nhds (sub_pos.mpr (by exact_mod_cast hs₁_gt)))
  refine hbs.le.trans (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hφ.eventually hev_v, hev_d] with x hvx hdx
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hdx).1])

private lemma error_div_log_tendsto_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (C : ℝ) :
    Tendsto (fun r : ℝ ↦ C / ((1 - θ⁻¹) * Real.log r)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (((tendsto_neg_atTop_iff.mpr
    Real.tendsto_log_nhdsGT_zero).const_mul_atTop
    (sub_pos.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2))).congr fun _ ↦ by ring)

private lemma scaleFun_limsup_and_liminf_eq {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}
    (G : CantorLikeStructure d c n a) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let Φ : ℝ → ℝ := fun r ↦
      |(G.scaleFun r * Real.log r - G.scaleFun (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
        ((1 - θ⁻¹) * Real.log r)|
    Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Φ r)) (𝓝[>] 0) =
        cantorLikeAssouadSpectrumFormula c n θ ∧
      Filter.liminf (fun r : ℝ ↦ ENNReal.ofReal (Φ r)) (𝓝[>] 0) =
        cantorLikeLowerSpectrumFormula c n θ := by
  intro Φ
  let D : ℝ := Metric.diam G.baseSet
  have hD : 0 < D := G.diam_baseSet_pos
  have hmin_pos : 0 < min 1 D := lt_min zero_lt_one hD
  obtain ⟨C_err, _, hC_err⟩ := exists_scaleFun_spectrumRatio_diff_bound G hθ
  let φ : ℝ → ℕ := fun r ↦
    @dite _ (0 < r ∧ r ≤ D) (Classical.propDecidable _)
      (fun hr ↦ Classical.choose (G.exists_mem_Ioc_scaleProd_mul_diam hr.1 hr.2))
      (fun _ ↦ 1)
  have hφ_spec : ∀ {r : ℝ}, r ∈ Set.Ioo 0 (min 1 D) →
      1 ≤ φ r ∧ scaleProd c (φ r) * D < r ∧ r ≤ scaleProd c (φ r - 1) * D := fun {r} hr ↦ by
    have hr' : 0 < r ∧ r ≤ D := ⟨hr.1, (hr.2.trans_le (min_le_right 1 D)).le⟩
    have heq : φ r = Classical.choose (G.exists_mem_Ioc_scaleProd_mul_diam hr'.1 hr'.2) :=
      dite_eq_left_of_eq_true (eq_true hr')
    simpa only [← heq] using Classical.choose_spec (G.exists_mem_Ioc_scaleProd_mul_diam hr'.1 hr'.2)
  have hφ_tendsto : Tendsto φ (𝓝[>] 0) Filter.atTop := by
    rw [tendsto_atTop]
    intro K
    let δ : ℝ := min (min 1 D) (scaleProd c K * D)
    have hδ_pos : 0 < δ := lt_min hmin_pos (mul_pos (scaleProd_pos (fun _ hm ↦ G.c_pos hm) K) hD)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
    have hr_min : r ∈ Set.Ioo 0 (min 1 D) := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hr_sp : r < scaleProd c K * D := hr.2.trans_le (min_le_right _ _)
    obtain ⟨_, hlo, -⟩ := hφ_spec hr_min
    by_contra hlt
    have hanti := scaleProd_antitone (fun _ hm ↦ G.c_pos hm)
      (fun _ hm ↦ (G.c_lt_one _ hm).le) (by omega : φ r ≤ K)
    exact (hlo.trans hr_sp).not_ge (mul_le_mul_of_nonneg_right hanti hD.le)
  have hφ_diff : Tendsto (fun r ↦ |Φ r - cantorLikeSpectrumRatio c n θ (φ r)|)
      (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by
        filter_upwards [Ioo_mem_nhdsGT hmin_pos] with r hr
        obtain ⟨hk, hlo, hhi⟩ := hφ_spec hr
        exact hC_err hr hk hlo hhi)
      (error_div_log_tendsto_zero hθ C_err)
  let ψ : ℕ → ℝ := fun k ↦ scaleProd c (k - 1) * D
  have hψ_tendsto_zero : Tendsto ψ Filter.atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ k - 1) Filter.atTop Filter.atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + 1, fun k hk ↦ by omega⟩
    simpa [ψ] using (G.tendsto_scaleProd_zero.comp hsub).mul_const D
  have hψ_tendsto : Tendsto ψ Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hψ_tendsto_zero,
      Eventually.of_forall fun k ↦ mul_pos (scaleProd_pos (fun _ hm ↦ G.c_pos hm) (k - 1)) hD⟩
  have hψ_diff : Tendsto (fun k ↦ |cantorLikeSpectrumRatio c n θ k - Φ (ψ k)|)
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      ((error_div_log_tendsto_zero hθ C_err).comp hψ_tendsto)
    filter_upwards [eventually_ge_atTop 1, hψ_tendsto.eventually (Ioo_mem_nhdsGT hmin_pos)]
      with k hk hψk
    rw [abs_sub_comm]
    have hstrict : scaleProd c k * D < ψ k :=
      mul_lt_mul_of_pos_right (scaleProd_strictAnti (fun _ hm ↦ G.c_pos hm) G.c_lt_one (by omega))
        hD
    exact hC_err hψk hk hstrict le_rfl
  exact ⟨le_antisymm (limsup_ofReal_le_of_tendsto_abs_sub hφ_tendsto hφ_diff)
      (limsup_ofReal_le_of_tendsto_abs_sub hψ_tendsto hψ_diff),
    le_antisymm (le_liminf_ofReal_of_tendsto_abs_sub hψ_tendsto hψ_diff)
      (le_liminf_ofReal_of_tendsto_abs_sub hφ_tendsto hφ_diff)⟩

/-- Exact Assouad spectrum formula for the limit set of a Cantor-like structure: for every
$\theta \in (0, 1)$,
$$\dim_{\mathrm{A}}^{\theta}(E) = \limsup_{k \to \infty}
  \frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}.$$ -/
theorem CantorLikeStructure.assouadSpectrum_limitSet {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}
    (G : CantorLikeStructure d c n a) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.assouadSpectrum θ G.limitSet = cantorLikeAssouadSpectrumFormula c n θ := by
  obtain ⟨lam, hhom⟩ := G.isBallMassHomogeneousOn_diam
  obtain ⟨a₀, α, β, hdoub⟩ := G.isBallDoublingRatioOn_diam
  obtain ⟨c_err, hscale⟩ := G.isScaleFunctionOn_diam
  rw [proposition1_assouadSpectrum_scaleFunction G.limitSet_nonempty
    G.cantorLikeMeasure_compl_closure hhom hdoub hscale hθ]
  exact (scaleFun_limsup_and_liminf_eq G hθ).1

/-- Exact Assouad spectrum formula for Cantor-like sets: for every
$E \in \mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$ and $\theta \in (0, 1)$,
$$\dim_{\mathrm{A}}^{\theta}(E) = \limsup_{k \to \infty}
  \frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}.$$ -/
theorem assouadSpectrum_eq_of_isCantorLikeSet {d : ℕ} {J E : Set (EuclideanSpace ℝ (Fin d))}
    {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ} (hE : IsCantorLikeSet J c n a E)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.assouadSpectrum θ E = cantorLikeAssouadSpectrumFormula c n θ := by
  rw [isCantorLikeSet_iff] at hE
  obtain ⟨G, -, rfl⟩ := hE
  exact G.assouadSpectrum_limitSet hθ

/-- Exact lower spectrum formula for the limit set of a Cantor-like structure: for every
$\theta \in (0, 1)$,
$$\dim_{\mathrm{L}}^{\theta}(E) = \liminf_{k \to \infty}
  \frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}.$$ -/
theorem CantorLikeStructure.lowerSpectrum_limitSet {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}
    (G : CantorLikeStructure d c n a) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.lowerSpectrum θ G.limitSet = cantorLikeLowerSpectrumFormula c n θ := by
  obtain ⟨lam, hhom⟩ := G.isBallMassHomogeneousOn_diam
  obtain ⟨a₀, α, β, hdoub⟩ := G.isBallDoublingRatioOn_diam
  obtain ⟨c_err, hscale⟩ := G.isScaleFunctionOn_diam
  rw [proposition2_lowerSpectrum_scaleFunction G.limitSet_nonempty
    G.cantorLikeMeasure_compl_closure hhom hdoub hscale hθ]
  exact (scaleFun_limsup_and_liminf_eq G hθ).2

/-- Exact lower spectrum formula for Cantor-like sets: for every
$E \in \mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$ and $\theta \in (0, 1)$,
$$\dim_{\mathrm{L}}^{\theta}(E) = \liminf_{k \to \infty}
  \frac{\log(n_{k+1} \cdots n_{l(\theta, k)})}{(1 - \theta^{-1}) \log \delta_k}.$$ -/
theorem lowerSpectrum_eq_of_isCantorLikeSet {d : ℕ} {J E : Set (EuclideanSpace ℝ (Fin d))}
    {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ} (hE : IsCantorLikeSet J c n a E)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.lowerSpectrum θ E = cantorLikeLowerSpectrumFormula c n θ := by
  rw [isCantorLikeSet_iff] at hE
  obtain ⟨G, -, rfl⟩ := hE
  exact G.lowerSpectrum_limitSet hθ

end MainSpectrumTheorems

/-! ### Homogeneous Moran Sets with $\inf_k c_k > 0$ -/

section HomogeneousMoranSpectra

/-- For any homogeneous Moran set $E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ with
$c_* = \inf_{k \ge 1} c_k > 0$ and any $\theta \in (0, 1)$, $\dim_{\mathrm{A}}^{\theta}(E)$ is
given by `cantorLikeAssouadSpectrumFormula c n θ`. -/
theorem assouadSpectrum_eq_of_isHomogeneousMoranSet_of_inf_c_pos {I E : Set ℝ} {n : ℕ → ℕ}
    {c : ℕ → ℝ} {cStar θ : ℝ} (hE : IsHomogeneousMoranSet I n c E) (hcStar : 0 < cStar)
    (hc : ∀ k ≥ 1, cStar ≤ c k) (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.assouadSpectrum θ E = cantorLikeAssouadSpectrumFormula c n θ := by
  rw [← (realToEuclid1.isometry.biLipschitzOnWith (s := E)).assouadSpectrum_image hθ]
  exact assouadSpectrum_eq_of_isCantorLikeSet
    (isCantorLikeSet_of_isHomogeneousMoranSet hE hcStar hc) hθ

/-- For any homogeneous Moran set $E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ with
$c_* = \inf_{k \ge 1} c_k > 0$ and any $\theta \in (0, 1)$, $\dim_{\mathrm{L}}^{\theta}(E)$ is
given by `cantorLikeLowerSpectrumFormula c n θ`. -/
theorem lowerSpectrum_eq_of_isHomogeneousMoranSet_of_inf_c_pos {I E : Set ℝ} {n : ℕ → ℕ}
    {c : ℕ → ℝ} {cStar θ : ℝ} (hE : IsHomogeneousMoranSet I n c E) (hcStar : 0 < cStar)
    (hc : ∀ k ≥ 1, cStar ≤ c k) (hθ : θ ∈ Set.Ioo 0 1) :
    Metric.lowerSpectrum θ E = cantorLikeLowerSpectrumFormula c n θ := by
  rw [← (realToEuclid1.isometry.biLipschitzOnWith (s := E)).lowerSpectrum_image hθ.1 hθ.2]
  exact lowerSpectrum_eq_of_isCantorLikeSet
    (isCantorLikeSet_of_isHomogeneousMoranSet hE hcStar hc) hθ

end HomogeneousMoranSpectra

/-! ### Concrete Intended-Domain Evaluations in $\mathbb{R}$ and $\mathbb{R}^2$ -/

section ConcreteEvaluations

private lemma scaleProd_const_eq (q : ℝ) : ∀ k : ℕ, scaleProd (fun _ ↦ q) k = q ^ k
  | 0 => by simp
  | k + 1 => by rw [scaleProd_succ, scaleProd_const_eq q k, pow_succ]

/-- For a constant contraction sequence $c_k = q \in (0, 1)$ and $\theta \in (0, 1)$, the spectrum
index evaluates explicitly to $l(\theta, k) = \lfloor k / \theta \rfloor$. -/
theorem spectrumIndex_const {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (k : ℕ) :
    spectrumIndex (fun _ ↦ q) θ k = ⌊(k : ℝ) / θ⌋₊ := by
  let l : ℕ := spectrumIndex (fun _ ↦ q) θ k
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlo := rpow_le_scaleProd_spectrumIndex (fun _ _ ↦ hq0) (fun _ _ ↦ le_rfl) hq1 hθ k
  have hhi := scaleProd_spectrumIndex_succ_lt (fun _ _ ↦ hq0) (fun _ _ ↦ le_rfl) hq1 hθ k
  rw [scaleProd_const_eq, scaleProd_const_eq] at hlo hhi
  have hlog_lo := Real.log_le_log (Real.rpow_pos_of_pos (pow_pos hq0 k) _) hlo
  have hlog_hi := (Real.log_lt_log_iff (pow_pos hq0 (l + 1))
    (Real.rpow_pos_of_pos (pow_pos hq0 k) _)).mpr hhi
  rw [Real.log_rpow (pow_pos hq0 k), Real.log_pow, Real.log_pow] at hlog_lo
  rw [Real.log_rpow (pow_pos hq0 k), Real.log_pow, Real.log_pow, Nat.cast_add,
    Nat.cast_one] at hlog_hi
  have hl_le : (l : ℝ) ≤ (k : ℝ) / θ := by rw [div_eq_inv_mul]; nlinarith
  have hl_gt : (k : ℝ) / θ < (l : ℝ) + 1 := by rw [div_eq_inv_mul]; nlinarith
  exact ((Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg k) hθ.1.le)).mpr ⟨hl_le, hl_gt⟩).symm

private lemma tendsto_cantorLikeSpectrumRatio_const {m : ℕ} {q θ : ℝ} (_hm : 2 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (cantorLikeSpectrumRatio (fun _ ↦ q) (fun _ ↦ m) θ) Filter.atTop
      (𝓝 (Real.log m / (-Real.log q))) := by
  have h1θ_pos : 0 < θ⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2)
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  let f : ℕ → ℝ := fun k ↦
    ((↑(spectrumIndex (fun _ ↦ q) θ k) : ℝ) - (k : ℝ)) / ((θ⁻¹ - 1) * (k : ℝ))
  have hf_tendsto : Tendsto f Filter.atTop (𝓝 1) := by
    have hinv_zero : Tendsto (fun k : ℕ ↦ 1 - ((θ⁻¹ - 1) * (k : ℝ))⁻¹) Filter.atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((θ⁻¹ - 1) * (k : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h1θ_pos)).congr
          fun _ ↦ rfl
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_zero tendsto_const_nhds
      (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hden_pos : 0 < (θ⁻¹ - 1) * (k : ℝ) := mul_pos h1θ_pos hk_pos
      have hfl : (k : ℝ) / θ - 1 < (⌊(k : ℝ) / θ⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hkθ : (k : ℝ) / θ = θ⁻¹ * (k : ℝ) := div_eq_inv_mul (k : ℝ) θ
      dsimp [f]
      rw [spectrumIndex_const hq0 hq1 hθ k, le_div_iff₀ hden_pos]
      have hmul : (1 - ((θ⁻¹ - 1) * (k : ℝ))⁻¹) * ((θ⁻¹ - 1) * (k : ℝ)) =
          (θ⁻¹ - 1) * (k : ℝ) - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hden_pos.ne']
      linarith
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hden_pos : 0 < (θ⁻¹ - 1) * (k : ℝ) := mul_pos h1θ_pos hk_pos
      have hfl : (⌊(k : ℝ) / θ⌋₊ : ℝ) ≤ (k : ℝ) / θ :=
        Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hθ.1.le)
      have hkθ : (k : ℝ) / θ = θ⁻¹ * (k : ℝ) := div_eq_inv_mul (k : ℝ) θ
      dsimp [f]
      rw [spectrumIndex_const hq0 hq1 hθ k, div_le_one hden_pos]
      linarith
  have hmul : Tendsto (fun k ↦ f k * (Real.log m / (-Real.log q))) Filter.atTop
      (𝓝 (Real.log m / (-Real.log q))) := by
    simpa only [one_mul] using hf_tendsto.mul_const (Real.log m / (-Real.log q))
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  let l : ℕ := spectrumIndex (fun _ ↦ q) θ k
  have hkl : k ≤ l :=
    le_spectrumIndex (fun _ _ ↦ hq0) (fun _ _ ↦ le_rfl) hq1 hθ k
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : 1 - θ⁻¹ ≠ 0 := (sub_neg.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2)).ne
  rw [cantorLikeSpectrumRatio_def, scaleProd_const_eq, Finset.prod_const, Nat.card_Ioc,
    Real.log_pow, Real.log_pow, Nat.cast_sub hkl]
  dsimp [f, l]
  field_simp [h1θ_pos.ne', hsub_ne, hk_ne, hlogq_neg.ne]
  ring

/-- For constant sequences $n_k = m$ ($m \ge 2$) and $c_k = q \in (0, 1)$, the Cantor-like Assouad
spectrum formula evaluates to $\log m / (-\log q)$ for every $\theta \in (0, 1)$. -/
theorem cantorLikeAssouadSpectrumFormula_const {m : ℕ} {q θ : ℝ} (hm : 2 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    cantorLikeAssouadSpectrumFormula (fun _ ↦ q) (fun _ ↦ m) θ =
      ENNReal.ofReal (Real.log m / (-Real.log q)) :=
  ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_cantorLikeSpectrumRatio_const hm hq0 hq1 hθ)).limsup_eq

/-- For constant sequences $n_k = m$ ($m \ge 2$) and $c_k = q \in (0, 1)$, the Cantor-like lower
spectrum formula evaluates to $\log m / (-\log q)$ for every $\theta \in (0, 1)$. -/
theorem cantorLikeLowerSpectrumFormula_const {m : ℕ} {q θ : ℝ} (hm : 2 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    cantorLikeLowerSpectrumFormula (fun _ ↦ q) (fun _ ↦ m) θ =
      ENNReal.ofReal (Real.log m / (-Real.log q)) :=
  ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_cantorLikeSpectrumRatio_const hm hq0 hq1 hθ)).liminf_eq

/-- Assouad spectrum of the classical middle-third Cantor set in $\mathbb{R}$:
$\dim_{\mathrm{A}}^{\theta}(E) = \log 2 / \log 3$ for every $\theta \in (0, 1)$. -/
theorem assouadSpectrum_middleThirdMoranSet {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.assouadSpectrum θ middleThirdMoranStructure.limitSet =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [assouadSpectrum_eq_of_isHomogeneousMoranSet_of_inf_c_pos isHomogeneousMoranSet_middleThird
    (cStar := 1 / 3) (by norm_num) (fun _ _ ↦ le_rfl) hθ,
    cantorLikeAssouadSpectrumFormula_const (le_rfl : 2 ≤ 2) (by norm_num) (by norm_num) hθ,
    one_div, Real.log_inv, neg_neg, Nat.cast_ofNat]

/-- Lower spectrum of the classical middle-third Cantor set in $\mathbb{R}$:
$\dim_{\mathrm{L}}^{\theta}(E) = \log 2 / \log 3$ for every $\theta \in (0, 1)$. -/
theorem lowerSpectrum_middleThirdMoranSet {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.lowerSpectrum θ middleThirdMoranStructure.limitSet =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [lowerSpectrum_eq_of_isHomogeneousMoranSet_of_inf_c_pos isHomogeneousMoranSet_middleThird
    (cStar := 1 / 3) (by norm_num) (fun _ _ ↦ le_rfl) hθ,
    cantorLikeLowerSpectrumFormula_const (le_rfl : 2 ≤ 2) (by norm_num) (by norm_num) hθ,
    one_div, Real.log_inv, neg_neg, Nat.cast_ofNat]

/-- Assouad spectrum of the planar four-corner Cantor-like set in $\mathbb{R}^2$:
$\dim_{\mathrm{A}}^{\theta}(E) = \log 4 / \log 3$ for every $\theta \in (0, 1)$. -/
theorem assouadSpectrum_planarFourCorner {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.assouadSpectrum θ planarFourCornerCantorLikeStructure.limitSet =
      ENNReal.ofReal (Real.log 4 / Real.log 3) := by
  rw [assouadSpectrum_eq_of_isCantorLikeSet isCantorLikeSet_planarFourCorner hθ,
    cantorLikeAssouadSpectrumFormula_const (by norm_num : 2 ≤ 4) (by norm_num) (by norm_num) hθ,
    one_div, Real.log_inv, neg_neg, Nat.cast_ofNat]

/-- Lower spectrum of the planar four-corner Cantor-like set in $\mathbb{R}^2$:
$\dim_{\mathrm{L}}^{\theta}(E) = \log 4 / \log 3$ for every $\theta \in (0, 1)$. -/
theorem lowerSpectrum_planarFourCorner {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.lowerSpectrum θ planarFourCornerCantorLikeStructure.limitSet =
      ENNReal.ofReal (Real.log 4 / Real.log 3) := by
  rw [lowerSpectrum_eq_of_isCantorLikeSet isCantorLikeSet_planarFourCorner hθ,
    cantorLikeLowerSpectrumFormula_const (by norm_num : 2 ≤ 4) (by norm_num) (by norm_num) hθ,
    one_div, Real.log_inv, neg_neg, Nat.cast_ofNat]

end ConcreteEvaluations

end Papers.arxiv_2407_14837

end
