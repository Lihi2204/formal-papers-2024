module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Simultaneous Information and Energy Transmission with Short
   Packets and Finite Constellations", arXiv:2408.07807 (v1), https://arxiv.org/abs/2408.07807.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# System Model, Block Codes, and Empirical Types for Short-Packet SIET

This module formalizes the system model, channel waveforms, discrete-time complex additive white
Gaussian noise (AWGN) channel law, finite-constellation block codes, decoding error probability
(DEP), information transmission rate, non-linear energy harvesting, energy outage probability
(EOP), and empirical codeword and code types for `arXiv:2408.07807v1`.

## Main declarations

- `Papers.arxiv_2408_07807.normSinc`: normalized sinc function $\mathrm{sinc}(t) =
  \frac{\sin(\pi t)}{\pi t}$.
- `Papers.arxiv_2408_07807.basebandSignal`, `Papers.arxiv_2408_07807.rfSignal`: continuous-time
  complex baseband and up-converted radio-frequency transmit waveforms.
- `Papers.arxiv_2408_07807.awgnSymbolPDF`, `Papers.arxiv_2408_07807.awgnBlockPDF`,
  `Papers.arxiv_2408_07807.awgnChannelMeasure`: discrete-time circularly symmetric complex AWGN
  channel density and canonical proper complex Gaussian measure.
- `Papers.arxiv_2408_07807.NMXCode`: finite-blocklength $(n, M, \mathcal{X})$-code with distinct
  codewords in $\mathcal{X}^n$ and pairwise disjoint measurable decoding regions in $\mathbb{C}^n$.
- `Papers.arxiv_2408_07807.messageDEP`, `Papers.arxiv_2408_07807.avgDEP`,
  `Papers.arxiv_2408_07807.infoRate`: per-message and average decoding error probability and
  information rate in bits per channel use.
- `Papers.arxiv_2408_07807.codewordEnergy`, `Papers.arxiv_2408_07807.harvestedEnergyPMF`,
  `Papers.arxiv_2408_07807.eop`: non-linear harvested energy $k_1 \sum |u_m|^2 +
  k_2 \sum |u_m|^4$, its discrete probability mass function under a uniform message source, and
  energy outage probability.
- `Papers.arxiv_2408_07807.IsNMEDCode`: $(n, M, \mathcal{X}, \epsilon, B, \delta)$-code
  reliability and energy-outage predicate.
- `Papers.arxiv_2408_07807.codewordSymbolCount`, `Papers.arxiv_2408_07807.codewordType`,
  `Papers.arxiv_2408_07807.codeType`, `Papers.arxiv_2408_07807.codeTypePMF`: empirical symbol
  counts and types induced by individual codewords and by the full code.
- `Papers.arxiv_2408_07807.IsConstantComposition`,
  `Papers.arxiv_2408_07807.constCompEnergy`: constant-composition codes and their invariant
  per-codeword harvested energy $e_{\mathscr{C}}$.

## Source correspondence

- `introduction.tex`: `\label{EqSinc}` (`normSinc`), `\label{DefQfunc}`
  (`ProbabilityTheory.gaussianQ`).
- `system_model.tex`: `\label{EqCIsymbols}`, `\label{Eq4}` (`basebandSignal`), `\label{EqXrf}`
  (`rfSignal`), `\label{EqYt}` (`irChannelOutput`), `\label{Eq7b}` (`ehChannelOutput`),
  `\label{EqChannelModel}` (`awgnChannelMeasure`), `\label{EqYXdistribution}` (`awgnBlockPDF`),
  `\label{Eq4a}` / `\label{EqDensities}` (`awgnSymbolPDF`), `\label{DefNmCode}` (`NMXCode`),
  `\label{Eqprior}` (`sourcePriorPMF`), `\label{EqDEPi}` (`messageDEP`), `\label{eq:gamma}`
  (`avgDEP`), `\label{EqR}` (`infoRate`), `\label{Eq37}` / `\label{Eq39}` / `\label{Eq38}`
  (`codewordRFSignal`, `ehCodewordOutput`), `\label{Eqei}` (`codewordEnergy`), `\label{Eq34}`
  (`condEnergyPMF`), `\label{Eq35}` / `\label{Eq35b}` (`harvestedEnergyPMF`),
  `\label{eq:theta_def}` / `\label{Eq25}` (`eop`), `\label{def:nmed_code}` (`IsNMEDCode`).
- `impossibility.tex`: `\label{eq:u_measure}` (`codewordType`), `\label{eq:p_bar}` (`codeType`),
  `\label{DefHC}` / `\label{EqHomogeneousCodes}` (`IsConstantComposition`),
  `\label{EqeiHomogeneous}` / `\label{EqeiHomogeneousb}` (`constCompEnergy`,
  `codewordEnergy_eq_constCompEnergy`).

## Formalization Notes

None in the definitions of this module. Note that in the intermediate display step of `Eq37b`
(`system_model.tex`, lines 184-185), summing $P_E(e_i)$ over message indices $i$ rather than
distinct energy levels $e < B$ would double-count tied codeword energies; the final formula `Eq25`
($\theta(\mathscr{C}, B) = \frac{1}{M} \sum_{i=1}^M \mathbf{1}_{\{e_i < B\}}$) equals the exact
outage probability $\mathbb{P}(E < B)$ under `harvestedEnergyPMF`, proved here as
`eop_eq_harvestedEnergyPMF_measureReal_Iio`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_07807

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal Matrix

/-! ### Waveforms and Normalized Sinc -/

/-- Normalized sinc function $\mathrm{sinc}(t) = \frac{\sin(\pi t)}{\pi t}$ with value $1$ at
$t = 0$. -/
def normSinc (t : ℝ) : ℝ :=
  Real.sinc (Real.pi * t)

lemma normSinc_def (t : ℝ) : normSinc t = Real.sinc (Real.pi * t) := by rfl

@[simp]
theorem normSinc_zero : normSinc 0 = 1 := by
  simp [normSinc]

/-- For nonzero $t$, `normSinc t` equals $\sin(\pi t) / (\pi t)$. -/
theorem normSinc_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    normSinc t = Real.sin (Real.pi * t) / (Real.pi * t) := by
  have hpi : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
  exact Real.sinc_of_ne_zero hpi

/-- Continuous-time complex baseband signal $x(t) = \sum_{m=0}^{n-1} \nu_m \mathrm{sinc}(f_w (t -
m / f_w))$ over $n$ channel uses at baseband bandwidth $f_w / 2$. -/
def basebandSignal {n : ℕ} (fw : ℝ) (ν : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∑ m : Fin n, ν m * (normSinc (fw * (t - (m : ℝ) * (1 / fw))) : ℂ)

lemma basebandSignal_def {n : ℕ} (fw : ℝ) (ν : Fin n → ℂ) (t : ℝ) :
    basebandSignal fw ν t =
      ∑ m : Fin n, ν m * (normSinc (fw * (t - (m : ℝ) * (1 / fw))) : ℂ) := by rfl

/-- Up-converted radio-frequency transmit signal $\tilde{x}(t) = \mathrm{Re}(x(t) \sqrt{2}
\exp(\mathrm{i} 2 \pi f_c t))$ at carrier frequency $f_c$. -/
def rfSignal {n : ℕ} (fw fc : ℝ) (ν : Fin n → ℂ) (t : ℝ) : ℝ :=
  (basebandSignal fw ν t * (Real.sqrt 2 : ℂ) *
    Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ) * (t : ℂ)))).re

lemma rfSignal_def {n : ℕ} (fw fc : ℝ) (ν : Fin n → ℂ) (t : ℝ) :
    rfSignal fw fc ν t =
      (basebandSignal fw ν t * (Real.sqrt 2 : ℂ) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (fc : ℂ) * (t : ℂ)))).re := by rfl

/-- Continuous-time RF signal $Y(t) = \tilde{x}(t) + N_1(t)$ at the information receiver. -/
def irChannelOutput {n : ℕ} (fw fc : ℝ) (ν : Fin n → ℂ) (N₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  rfSignal fw fc ν t + N₁ t

@[simp]
lemma irChannelOutput_apply {n : ℕ} (fw fc : ℝ) (ν : Fin n → ℂ) (N₁ : ℝ → ℝ) (t : ℝ) :
    irChannelOutput fw fc ν N₁ t = rfSignal fw fc ν t + N₁ t := by rfl

/-- Continuous-time RF signal $Z(t) = \tilde{x}(t) + N_2(t)$ at the energy harvester. -/
def ehChannelOutput {n : ℕ} (fw fc : ℝ) (ν : Fin n → ℂ) (N₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  rfSignal fw fc ν t + N₂ t

@[simp]
lemma ehChannelOutput_apply {n : ℕ} (fw fc : ℝ) (ν : Fin n → ℂ) (N₂ : ℝ → ℝ) (t : ℝ) :
    ehChannelOutput fw fc ν N₂ t = rfSignal fw fc ν t + N₂ t := by rfl

/-! ### Discrete-Time Circularly Symmetric Complex AWGN Channel -/

/-- Single-use conditional probability density $f_{Y|X}(y \mid \nu) = \frac{1}{\pi \sigma^2}
\exp(-|y - \nu|^2 / \sigma^2)$ of a circularly symmetric complex AWGN channel with variance
$\sigma^2$. -/
def awgnSymbolPDF (σ : ℝ) (ν y : ℂ) : ℝ :=
  (Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖y - ν‖ ^ 2 / σ ^ 2)

lemma awgnSymbolPDF_def (σ : ℝ) (ν y : ℂ) :
    awgnSymbolPDF σ ν y = (Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖y - ν‖ ^ 2 / σ ^ 2) := by rfl

/-- Nonnegativity of `awgnSymbolPDF`. -/
theorem awgnSymbolPDF_nonneg (σ : ℝ) (ν y : ℂ) : 0 ≤ awgnSymbolPDF σ ν y := by
  rw [awgnSymbolPDF]
  have hpi : 0 ≤ Real.pi * σ ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg σ)
  exact mul_nonneg (inv_nonneg.mpr hpi) (Real.exp_pos _).le

/-- Strict positivity of `awgnSymbolPDF` for $\sigma > 0$. -/
theorem awgnSymbolPDF_pos {σ : ℝ} (hσ : 0 < σ) (ν y : ℂ) : 0 < awgnSymbolPDF σ ν y := by
  rw [awgnSymbolPDF]
  positivity

/-- Memoryless $n$-use conditional probability density $f_{\boldsymbol{Y}|\boldsymbol{X}}(
\boldsymbol{y} \mid \boldsymbol{\nu}) = \prod_{m=0}^{n-1} f_{Y|X}(y_m \mid \nu_m)$. -/
def awgnBlockPDF {n : ℕ} (σ : ℝ) (ν y : Fin n → ℂ) : ℝ :=
  ∏ m : Fin n, awgnSymbolPDF σ (ν m) (y m)

lemma awgnBlockPDF_def {n : ℕ} (σ : ℝ) (ν y : Fin n → ℂ) :
    awgnBlockPDF σ ν y = ∏ m : Fin n, awgnSymbolPDF σ (ν m) (y m) := by rfl

/-- Nonnegativity of `awgnBlockPDF`. -/
theorem awgnBlockPDF_nonneg {n : ℕ} (σ : ℝ) (ν y : Fin n → ℂ) : 0 ≤ awgnBlockPDF σ ν y :=
  Finset.prod_nonneg fun m _ ↦ awgnSymbolPDF_nonneg σ (ν m) (y m)

/-- Strict positivity of `awgnBlockPDF` for $\sigma > 0$. -/
theorem awgnBlockPDF_pos {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (ν y : Fin n → ℂ) :
    0 < awgnBlockPDF σ ν y :=
  Finset.prod_pos fun m _ ↦ awgnSymbolPDF_pos hσ (ν m) (y m)

/-- Isotropic complex covariance matrix $\sigma^2 I_n$ on $\mathbb{C}^n$. -/
def awgnCovMatrix (n : ℕ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

lemma awgnCovMatrix_def (n : ℕ) (σ : ℝ) :
    awgnCovMatrix n σ = ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by rfl

/-- Canonical proper complex Gaussian channel output law $\mathcal{CN}(\boldsymbol{\nu}, \sigma^2
I_n)$ on $\mathbb{C}^n$. -/
def awgnChannelMeasure {n : ℕ} (σ : ℝ) (ν : Fin n → ℂ) : Measure (Fin n → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure ν (awgnCovMatrix n σ)

lemma awgnChannelMeasure_def {n : ℕ} (σ : ℝ) (ν : Fin n → ℂ) :
    awgnChannelMeasure σ ν =
      TauCeti.Probability.properComplexGaussianMeasure ν (awgnCovMatrix n σ) := by rfl

/-- Positive definiteness of the isotropic complex covariance matrix $\sigma^2 I_n$ for $\sigma >
0$. -/
theorem posDef_awgnCovMatrix {n : ℕ} {σ : ℝ} (hσ : 0 < σ) : (awgnCovMatrix n σ).PosDef := by
  have heq : awgnCovMatrix n σ = (σ ^ 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [awgnCovMatrix]
  rw [heq]
  exact Matrix.PosDef.smul Matrix.PosDef.one (sq_pos_of_pos hσ)

/-- Positive semidefiniteness of the isotropic complex covariance matrix $\sigma^2 I_n$. -/
theorem posSemidef_awgnCovMatrix (n : ℕ) (σ : ℝ) : (awgnCovMatrix n σ).PosSemidef := by
  have heq : awgnCovMatrix n σ = (σ ^ 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [awgnCovMatrix]
  rw [heq]
  exact Matrix.PosDef.one.posSemidef.smul (sq_nonneg σ)

/-- The product conditional density `awgnBlockPDF` agrees identically with the density of the
canonical proper complex Gaussian law $\mathcal{CN}(\boldsymbol{\nu}, \sigma^2 I_n)$. -/
theorem awgnBlockPDF_eq_properComplexGaussianPDFReal {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ν y : Fin n → ℂ) :
    awgnBlockPDF σ ν y =
      TauCeti.Probability.properComplexGaussianPDFReal ν (awgnCovMatrix n σ) y := by
  have hPD : (awgnCovMatrix n σ).PosDef := posDef_awgnCovMatrix hσ
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef ν y hPD]
  have hσ2 : (σ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hinv : (awgnCovMatrix n σ)⁻¹ =
      (((σ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [awgnCovMatrix, smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hσ2, Complex.ofReal_one, one_smul]
  have hdet : (awgnCovMatrix n σ).det.re = (σ ^ 2) ^ n := by
    rw [awgnCovMatrix, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hquad : (star (y - ν) ⬝ᵥ (awgnCovMatrix n σ)⁻¹ *ᵥ (y - ν)).re =
      ∑ m : Fin n, ‖y m - ν m‖ ^ 2 / σ ^ 2 := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, RCLike.star_def]
    have hterm : ∀ m : Fin n, (starRingEnd ℂ) (y m - ν m) * (y m - ν m) =
        ((‖y m - ν m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re,
      Finset.mul_sum, div_eq_inv_mul]
  rw [awgnBlockPDF, hdet, hquad, Fintype.card_fin]
  simp only [awgnSymbolPDF, mul_inv]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum :
      (∑ m : Fin n, -‖y m - ν m‖ ^ 2 / σ ^ 2) = -(∑ m : Fin n, ‖y m - ν m‖ ^ 2 / σ ^ 2) := by
    simp [neg_div, Finset.sum_neg_distrib]
  rw [hsum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Set probability under `awgnChannelMeasure` equals the Lebesgue set integral of
`awgnBlockPDF`. -/
theorem awgnChannelMeasure_real_apply {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (ν : Fin n → ℂ)
    (s : Set (Fin n → ℂ)) :
    (awgnChannelMeasure σ ν).real s = ∫ y in s, awgnBlockPDF σ ν y := by
  have hPD : (awgnCovMatrix n σ).PosDef := posDef_awgnCovMatrix hσ
  have hInt :
      Integrable (TauCeti.Probability.properComplexGaussianPDFReal ν (awgnCovMatrix n σ)) :=
    TauCeti.Probability.integrable_properComplexGaussianPDFReal ν (awgnCovMatrix n σ)
  have hNonneg : 0 ≤ᵐ[volume]
      TauCeti.Probability.properComplexGaussianPDFReal ν (awgnCovMatrix n σ) :=
    Filter.Eventually.of_forall
      (TauCeti.Probability.properComplexGaussianPDFReal_nonneg ν (awgnCovMatrix n σ))
  rw [awgnChannelMeasure, TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity ν hPD,
    Measure.real, withDensity_apply' _ s, TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hNonneg)
      hInt.integrableOn.aestronglyMeasurable]
  congr 1
  ext y
  exact (awgnBlockPDF_eq_properComplexGaussianPDFReal hσ ν y).symm

/-- Integrability of `awgnBlockPDF` over $\mathbb{C}^n$ for $\sigma > 0$. -/
theorem integrable_awgnBlockPDF {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (ν : Fin n → ℂ) :
    Integrable (awgnBlockPDF σ ν) :=
  (TauCeti.Probability.integrable_properComplexGaussianPDFReal ν (awgnCovMatrix n σ)).congr
    (Filter.Eventually.of_forall fun y ↦
      (awgnBlockPDF_eq_properComplexGaussianPDFReal hσ ν y).symm)

/-- Normalization $\int_{\mathbb{C}^n} f_{\boldsymbol{Y}|\boldsymbol{X}}(\boldsymbol{y} \mid
\boldsymbol{\nu}) \, \mathrm{d}\boldsymbol{y} = 1$ for $\sigma > 0$. -/
theorem integral_awgnBlockPDF_eq_one {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (ν : Fin n → ℂ) :
    ∫ y, awgnBlockPDF σ ν y = 1 := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    awgnBlockPDF_eq_properComplexGaussianPDFReal hσ ν y)]
  exact TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one ν (posDef_awgnCovMatrix hσ)

/-! ### Finite-Constellation Block Codes and Performance Metrics -/

/-- An $(n, M, \mathcal{X})$-code over a finite complex input constellation $\mathcal{X} \subset
\mathbb{C}$ consists of $M$ distinct codewords $\boldsymbol{u}(i) \in \mathcal{X}^n$ paired with
pairwise disjoint measurable decoding regions $\mathcal{D}_i \subseteq \mathbb{C}^n$. -/
@[ext]
structure NMXCode (n M : ℕ) (X : Finset ℂ) where
  /-- Codeword assignment $i \mapsto \boldsymbol{u}(i) \in \mathbb{C}^n$. -/
  codeword : Fin M → Fin n → ℂ
  /-- Every coordinate symbol belongs to the constellation $\mathcal{X}$. -/
  codeword_mem : ∀ (i : Fin M) (m : Fin n), codeword i m ∈ X
  /-- Distinct message indices map to distinct codewords. -/
  codeword_injective : Function.Injective codeword
  /-- Decoding region assignment $i \mapsto \mathcal{D}_i \subseteq \mathbb{C}^n$. -/
  decodingRegion : Fin M → Set (Fin n → ℂ)
  /-- Each decoding region $\mathcal{D}_i$ is Borel measurable. -/
  measurableSet_decodingRegion : ∀ i : Fin M, MeasurableSet (decodingRegion i)
  /-- Decoding regions for distinct messages are disjoint. -/
  disjoint_decodingRegion : Pairwise fun i j ↦ Disjoint (decodingRegion i) (decodingRegion j)

/-- Uniform prior probability mass function $P_W(i) = 1 / M$ over message indices. -/
def sourcePriorPMF (M : ℕ) [NeZero M] : PMF (Fin M) :=
  PMF.ofFintype (fun _ : Fin M ↦ ((M : ℝ≥0∞))⁻¹) (by
    have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
    simp [ENNReal.mul_inv_cancel hM0 hMtop])

lemma sourcePriorPMF_def (M : ℕ) [NeZero M] :
    sourcePriorPMF M = PMF.ofFintype (fun _ : Fin M ↦ ((M : ℝ≥0∞))⁻¹) (by
      have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
      simp [ENNReal.mul_inv_cancel hM0 hMtop]) := by rfl

@[simp]
theorem toReal_sourcePriorPMF_apply (M : ℕ) [NeZero M] (i : Fin M) :
    (sourcePriorPMF M i).toReal = (M : ℝ)⁻¹ := by
  simp [sourcePriorPMF]

/-- Per-message decoding error probability
$\gamma_i(\mathscr{C}) = 1 - \int_{\mathcal{D}_i}
f_{\boldsymbol{Y}|\boldsymbol{X}}(\boldsymbol{y} \mid \boldsymbol{u}(i)) \, \mathrm{d}
\boldsymbol{y}$. -/
def messageDEP {n M : ℕ} {X : Finset ℂ} (σ : ℝ) (C : NMXCode n M X) (i : Fin M) : ℝ :=
  1 - ∫ y in C.decodingRegion i, awgnBlockPDF σ (C.codeword i) y

lemma messageDEP_def {n M : ℕ} {X : Finset ℂ} (σ : ℝ) (C : NMXCode n M X) (i : Fin M) :
    messageDEP σ C i = 1 - ∫ y in C.decodingRegion i, awgnBlockPDF σ (C.codeword i) y := by rfl

/-- For $\sigma > 0$, `messageDEP` equals the conditional channel probability that the output falls
outside $\mathcal{D}_i$. -/
theorem messageDEP_eq_measureReal_compl {n M : ℕ} {X : Finset ℂ} {σ : ℝ} (hσ : 0 < σ)
    (C : NMXCode n M X) (i : Fin M) :
    messageDEP σ C i = (awgnChannelMeasure σ (C.codeword i)).real (C.decodingRegion i)ᶜ := by
  have : IsProbabilityMeasure (awgnChannelMeasure σ (C.codeword i)) := by
    rw [awgnChannelMeasure]
    infer_instance
  rw [messageDEP, ← awgnChannelMeasure_real_apply hσ,
    probReal_compl_eq_one_sub (C.measurableSet_decodingRegion i)]

/-- Nonnegativity of `messageDEP` for $\sigma > 0$. -/
theorem messageDEP_nonneg {n M : ℕ} {X : Finset ℂ} {σ : ℝ} (hσ : 0 < σ)
    (C : NMXCode n M X) (i : Fin M) : 0 ≤ messageDEP σ C i := by
  rw [messageDEP_eq_measureReal_compl hσ]
  exact measureReal_nonneg

/-- Upper bound `messageDEP σ C i ≤ 1` for $\sigma > 0$. -/
theorem messageDEP_le_one {n M : ℕ} {X : Finset ℂ} {σ : ℝ} (hσ : 0 < σ)
    (C : NMXCode n M X) (i : Fin M) : messageDEP σ C i ≤ 1 := by
  rw [messageDEP_eq_measureReal_compl hσ]
  have : IsProbabilityMeasure (awgnChannelMeasure σ (C.codeword i)) := by
    rw [awgnChannelMeasure]
    infer_instance
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Average decoding error probability $\gamma(\mathscr{C}) = \frac{1}{M} \sum_{i=1}^M
\gamma_i(\mathscr{C})$. -/
def avgDEP {n M : ℕ} {X : Finset ℂ} (σ : ℝ) (C : NMXCode n M X) : ℝ :=
  (∑ i : Fin M, messageDEP σ C i) / (M : ℝ)

lemma avgDEP_def {n M : ℕ} {X : Finset ℂ} (σ : ℝ) (C : NMXCode n M X) :
    avgDEP σ C = (∑ i : Fin M, messageDEP σ C i) / (M : ℝ) := by rfl

/-- Nonnegativity of `avgDEP` for $\sigma > 0$. -/
theorem avgDEP_nonneg {n M : ℕ} {X : Finset ℂ} {σ : ℝ} (hσ : 0 < σ) (C : NMXCode n M X) :
    0 ≤ avgDEP σ C :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ messageDEP_nonneg hσ C i) (Nat.cast_nonneg M)

/-- Upper bound `avgDEP σ C ≤ 1` for $\sigma > 0$. -/
theorem avgDEP_le_one {n M : ℕ} {X : Finset ℂ} {σ : ℝ} (hσ : 0 < σ) (C : NMXCode n M X) :
    avgDEP σ C ≤ 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [avgDEP]
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [avgDEP, div_le_one hMpos]
    calc
      ∑ i : Fin M, messageDEP σ C i ≤ ∑ _i : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ messageDEP_le_one hσ C i
      _ = (M : ℝ) := by simp

/-- Information transmission rate $R(\mathscr{C}) = \frac{\log_2 M}{n}$ in bits per channel use. -/
def infoRate {n M : ℕ} {X : Finset ℂ} (_C : NMXCode n M X) : ℝ :=
  Real.logb 2 (M : ℝ) / (n : ℝ)

lemma infoRate_def {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) :
    infoRate C = Real.logb 2 (M : ℝ) / (n : ℝ) := by rfl

/-- Continuous-time RF waveform $x_i(t)$ transmitted for codeword $\boldsymbol{u}(i)$. -/
def codewordRFSignal {n M : ℕ} {X : Finset ℂ} (fw fc : ℝ) (C : NMXCode n M X)
    (i : Fin M) (t : ℝ) : ℝ :=
  rfSignal fw fc (C.codeword i) t

@[simp]
lemma codewordRFSignal_apply {n M : ℕ} {X : Finset ℂ} (fw fc : ℝ) (C : NMXCode n M X)
    (i : Fin M) (t : ℝ) :
    codewordRFSignal fw fc C i t = rfSignal fw fc (C.codeword i) t := by rfl

/-- Continuous-time RF signal $Z_i(t) = x_i(t) + N_2(t)$ observed at the energy harvester when
codeword $\boldsymbol{u}(i)$ is transmitted. -/
def ehCodewordOutput {n M : ℕ} {X : Finset ℂ} (fw fc : ℝ) (C : NMXCode n M X)
    (i : Fin M) (N₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ehChannelOutput fw fc (C.codeword i) N₂ t

@[simp]
lemma ehCodewordOutput_apply {n M : ℕ} {X : Finset ℂ} (fw fc : ℝ) (C : NMXCode n M X)
    (i : Fin M) (N₂ : ℝ → ℝ) (t : ℝ) :
    ehCodewordOutput fw fc C i N₂ t = codewordRFSignal fw fc C i t + N₂ t := by rfl

/-- Harvested energy $e_i = k_1 \sum_{m=0}^{n-1} |u_m(i)|^2 + k_2 \sum_{m=0}^{n-1} |u_m(i)|^4$
associated with codeword $\boldsymbol{u}(i)$ under the non-linear energy harvesting model. -/
def codewordEnergy {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) (i : Fin M) : ℝ :=
  k₁ * (∑ m : Fin n, ‖C.codeword i m‖ ^ 2) + k₂ * (∑ m : Fin n, ‖C.codeword i m‖ ^ 4)

lemma codewordEnergy_def {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) (i : Fin M) :
    codewordEnergy k₁ k₂ C i =
      k₁ * (∑ m : Fin n, ‖C.codeword i m‖ ^ 2) +
        k₂ * (∑ m : Fin n, ‖C.codeword i m‖ ^ 4) := by rfl

/-- Nonnegativity of `codewordEnergy` for $k_1, k_2 \ge 0$. -/
theorem codewordEnergy_nonneg {n M : ℕ} {X : Finset ℂ} {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (C : NMXCode n M X) (i : Fin M) : 0 ≤ codewordEnergy k₁ k₂ C i := by
  rw [codewordEnergy]
  positivity

/-- Conditional probability mass function $P_{E|W}(e \mid i) = \mathbf{1}_{\{e = e_i\}}$ of
harvested energy given message index $i$. -/
def condEnergyPMF {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) (i : Fin M) : PMF ℝ :=
  PMF.pure (codewordEnergy k₁ k₂ C i)

@[simp]
theorem condEnergyPMF_apply {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X)
    (i : Fin M) (e : ℝ) :
    (condEnergyPMF k₁ k₂ C i e).toReal = if e = codewordEnergy k₁ k₂ C i then 1 else 0 := by
  by_cases h : e = codewordEnergy k₁ k₂ C i <;> simp [condEnergyPMF, h]

/-- Marginal probability mass function $P_E(e) = \frac{1}{M} \sum_{i=1}^M \mathbf{1}_{\{e = e_i\}}$
of harvested energy under a uniform message prior. -/
def harvestedEnergyPMF {n M : ℕ} {X : Finset ℂ} [NeZero M] (k₁ k₂ : ℝ) (C : NMXCode n M X) :
    PMF ℝ :=
  (sourcePriorPMF M).bind (condEnergyPMF k₁ k₂ C)

/-- Pointwise evaluation of `(harvestedEnergyPMF k₁ k₂ C e).toReal`. -/
theorem toReal_harvestedEnergyPMF_apply {n M : ℕ} {X : Finset ℂ} [NeZero M] (k₁ k₂ : ℝ)
    (C : NMXCode n M X) (e : ℝ) :
    (harvestedEnergyPMF k₁ k₂ C e).toReal =
      (∑ i : Fin M, if e = codewordEnergy k₁ k₂ C i then (1 : ℝ) else 0) / (M : ℝ) := by
  classical
  have hne : ∀ i : Fin M, sourcePriorPMF M i * condEnergyPMF k₁ k₂ C i e ≠ ⊤ := fun i ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [harvestedEnergyPMF, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ ↦ hne i]
  simp only [ENNReal.toReal_mul, toReal_sourcePriorPMF_apply, condEnergyPMF_apply]
  rw [← Finset.mul_sum, mul_comm, div_eq_mul_inv]

/-- Energy outage probability $\theta(\mathscr{C}, B) = \frac{1}{M} \sum_{i=1}^M
\mathbf{1}_{\{e_i < B\}}$. -/
def eop {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) (B : ℝ) : ℝ :=
  (∑ i : Fin M, if codewordEnergy k₁ k₂ C i < B then (1 : ℝ) else 0) / (M : ℝ)

lemma eop_def {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) (B : ℝ) :
    eop k₁ k₂ C B =
      (∑ i : Fin M, if codewordEnergy k₁ k₂ C i < B then (1 : ℝ) else 0) / (M : ℝ) := by rfl

/-- Cardinality-ratio representation of `eop`. -/
theorem eop_eq_card_filter_div {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) (B : ℝ) :
    eop k₁ k₂ C B =
      ((Finset.univ.filter fun i : Fin M ↦ codewordEnergy k₁ k₂ C i < B).card : ℝ) / (M : ℝ) := by
  rw [eop, Finset.sum_boole]

/-- The energy outage probability `eop` equals $\mathbb{P}(E < B)$ under `harvestedEnergyPMF`. -/
theorem eop_eq_harvestedEnergyPMF_measureReal_Iio {n M : ℕ} {X : Finset ℂ} [NeZero M]
    (k₁ k₂ : ℝ) (C : NMXCode n M X) (B : ℝ) :
    eop k₁ k₂ C B = ((harvestedEnergyPMF k₁ k₂ C).toMeasure).real (Set.Iio B) := by
  rw [Measure.real, harvestedEnergyPMF,
    (sourcePriorPMF M).toMeasure_bind_apply (condEnergyPMF k₁ k₂ C) (Set.Iio B) measurableSet_Iio,
    tsum_fintype]
  have hne : ∀ i : Fin M,
      sourcePriorPMF M i * (condEnergyPMF k₁ k₂ C i).toMeasure (Set.Iio B) ≠ ⊤ := fun i ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _)
  rw [ENNReal.toReal_sum fun i _ ↦ hne i]
  have hpure : ∀ i : Fin M,
      (condEnergyPMF k₁ k₂ C i).toMeasure (Set.Iio B) =
        if codewordEnergy k₁ k₂ C i < B then 1 else 0 := fun i ↦ by
    rw [condEnergyPMF, PMF.toMeasure_pure, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_apply, Pi.one_apply]
    simp [Set.mem_Iio]
  simp only [ENNReal.toReal_mul, toReal_sourcePriorPMF_apply, hpure]
  have hval : ∀ i : Fin M,
      (if codewordEnergy k₁ k₂ C i < B then (1 : ℝ≥0∞) else 0).toReal =
        if codewordEnergy k₁ k₂ C i < B then (1 : ℝ) else 0 := fun i ↦ by
    by_cases h : codewordEnergy k₁ k₂ C i < B
    · rw [ite_eq_left h, ite_eq_left h, ENNReal.toReal_one]
    · rw [ite_eq_right h, ite_eq_right h, ENNReal.toReal_zero]
  simp_rw [hval, ← Finset.mul_sum]
  rw [eop, mul_comm, div_eq_mul_inv]

/-- Nonnegativity of `eop`. -/
theorem eop_nonneg {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) (B : ℝ) :
    0 ≤ eop k₁ k₂ C B := by
  rw [eop_eq_card_filter_div]
  positivity

/-- Upper bound `eop k₁ k₂ C B ≤ 1`. -/
theorem eop_le_one {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) (B : ℝ) :
    eop k₁ k₂ C B ≤ 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [eop]
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [eop_eq_card_filter_div, div_le_one hMpos]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)

/-- An $(n, M, \mathcal{X})$-code $\mathscr{C}$ is an $(n, M, \mathcal{X}, \epsilon, B,
\delta)$-code if its average decoding error probability satisfies $\gamma(\mathscr{C}) \le
\epsilon$ and its energy outage probability satisfies $\theta(\mathscr{C}, B) \le \delta$. -/
def IsNMEDCode {n M : ℕ} {X : Finset ℂ} (σ k₁ k₂ : ℝ) (C : NMXCode n M X)
    (ε B δ : ℝ) : Prop :=
  avgDEP σ C ≤ ε ∧ eop k₁ k₂ C B ≤ δ

lemma isNMEDCode_def {n M : ℕ} {X : Finset ℂ} (σ k₁ k₂ : ℝ) (C : NMXCode n M X) (ε B δ : ℝ) :
    IsNMEDCode σ k₁ k₂ C ε B δ = (avgDEP σ C ≤ ε ∧ eop k₁ k₂ C B ≤ δ) := by rfl

@[simp]
theorem isNMEDCode_iff {n M : ℕ} {X : Finset ℂ} (σ k₁ k₂ : ℝ) (C : NMXCode n M X) (ε B δ : ℝ) :
    IsNMEDCode σ k₁ k₂ C ε B δ ↔ avgDEP σ C ≤ ε ∧ eop k₁ k₂ C B ≤ δ := by rfl

/-! ### Empirical Types and Constant-Composition Codes -/

/-- Number of occurrences of symbol $x \in \mathbb{C}$ in codeword $\boldsymbol{u}(i)$. -/
def codewordSymbolCount {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (i : Fin M) (x : ℂ) : ℕ :=
  (Finset.univ.filter fun m : Fin n ↦ C.codeword i m = x).card

lemma codewordSymbolCount_def {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (i : Fin M) (x : ℂ) :
    codewordSymbolCount C i x =
      (Finset.univ.filter fun m : Fin n ↦ C.codeword i m = x).card := by rfl

/-- The symbol counts of any codeword over $\mathcal{X}$ sum to the blocklength $n$. -/
theorem sum_codewordSymbolCount {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (i : Fin M) :
    ∑ x ∈ X, codewordSymbolCount C i x = n := by
  simpa [codewordSymbolCount] using
    (Finset.card_eq_sum_card_fiberwise (f := C.codeword i) (s := Finset.univ) (t := X)
      fun m _ ↦ C.codeword_mem i m).symm.trans (by simp)

/-- Symbols outside $\mathcal{X}$ have zero count in every codeword. -/
theorem codewordSymbolCount_eq_zero_of_notMem {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X)
    (i : Fin M) {x : ℂ} (hx : x ∉ X) : codewordSymbolCount C i x = 0 := by
  rw [codewordSymbolCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hmx
  exact hx (hmx ▸ C.codeword_mem i m)

/-- Empirical type $P_{\boldsymbol{u}(i)}(x) = \frac{1}{n} \sum_{m=1}^n \mathbf{1}_{\{u_m(i) = x\}}$
induced by codeword $\boldsymbol{u}(i)$. -/
def codewordType {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (i : Fin M) (x : ℂ) : ℝ :=
  (codewordSymbolCount C i x : ℝ) / (n : ℝ)

lemma codewordType_def {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (i : Fin M) (x : ℂ) :
    codewordType C i x = (codewordSymbolCount C i x : ℝ) / (n : ℝ) := by rfl

/-- Indicator-sum formula for `codewordType`. -/
theorem codewordType_eq_sum_boole {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (i : Fin M)
    (x : ℂ) :
    codewordType C i x = (∑ m : Fin n, if C.codeword i m = x then (1 : ℝ) else 0) / (n : ℝ) := by
  rw [codewordType, codewordSymbolCount, Finset.sum_boole]

/-- Nonnegativity of `codewordType`. -/
theorem codewordType_nonneg {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (i : Fin M) (x : ℂ) :
    0 ≤ codewordType C i x := by
  rw [codewordType]
  positivity

/-- Scaling `codewordType` by $n > 0$ recovers the integer occurrence count. -/
theorem mul_codewordType_eq_count {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (C : NMXCode n M X)
    (i : Fin M) (x : ℂ) :
    (n : ℝ) * codewordType C i x = (codewordSymbolCount C i x : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [codewordType, mul_div_cancel₀ _ hn']

/-- The empirical type of each codeword sums to $1$ over $\mathcal{X}$ when $n > 0$. -/
theorem sum_codewordType {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (C : NMXCode n M X) (i : Fin M) :
    ∑ x ∈ X, codewordType C i x = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [codewordType, ← Finset.sum_div]
  rw [← Nat.cast_sum, sum_codewordSymbolCount, div_self hn']

/-- Fiberwise summation over coordinates of a codeword in terms of its empirical type. -/
theorem sum_codeword_eq_sum_type {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (C : NMXCode n M X)
    (i : Fin M) (g : ℂ → ℝ) :
    ∑ m : Fin n, g (C.codeword i m) = ∑ x ∈ X, (n : ℝ) * codewordType C i x * g x := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := X) (g := C.codeword i)
    (f := fun m ↦ g (C.codeword i m)) (fun m _ ↦ C.codeword_mem i m)
  rw [← hfib]
  refine Finset.sum_congr rfl fun x _hx ↦ ?_
  have hconst :
      ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ C.codeword i m = x), g (C.codeword i m) =
        ∑ _m ∈ Finset.univ.filter (fun m : Fin n ↦ C.codeword i m = x), g x :=
    Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, ← codewordSymbolCount_def,
    mul_codewordType_eq_count hn]

/-- Expression of harvested codeword energy $e_i$ in terms of the codeword type
$P_{\boldsymbol{u}(i)}$. -/
theorem codewordEnergy_eq_sum_type {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (k₁ k₂ : ℝ)
    (C : NMXCode n M X) (i : Fin M) :
    codewordEnergy k₁ k₂ C i =
      k₁ * (∑ x ∈ X, (n : ℝ) * codewordType C i x * ‖x‖ ^ 2) +
        k₂ * (∑ x ∈ X, (n : ℝ) * codewordType C i x * ‖x‖ ^ 4) := by
  rw [codewordEnergy, sum_codeword_eq_sum_type hn C i (fun x ↦ ‖x‖ ^ 2),
    sum_codeword_eq_sum_type hn C i (fun x ↦ ‖x‖ ^ 4)]

/-- Average code type $P_{\mathscr{C}}(x) = \frac{1}{M} \sum_{i=1}^M P_{\boldsymbol{u}(i)}(x)$
induced across all codewords of $\mathscr{C}$. -/
def codeType {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (x : ℂ) : ℝ :=
  (∑ i : Fin M, codewordType C i x) / (M : ℝ)

lemma codeType_def {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (x : ℂ) :
    codeType C x = (∑ i : Fin M, codewordType C i x) / (M : ℝ) := by rfl

/-- Nonnegativity of `codeType`. -/
theorem codeType_nonneg {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) (x : ℂ) :
    0 ≤ codeType C x :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ codewordType_nonneg C i x) (Nat.cast_nonneg M)

/-- The average code type sums to $1$ over $\mathcal{X}$ when $n > 0$ and $M > 0$. -/
theorem sum_codeType {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M) (C : NMXCode n M X) :
    ∑ x ∈ X, codeType C x = 1 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [codeType, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [sum_codewordType hn]
  simp [div_self hM']

/-- Canonical `PMF` over the finite constellation $\mathcal{X}$ induced by `codeType`. -/
def codeTypePMF {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M) (C : NMXCode n M X) :
    PMF X :=
  PMF.ofFintype (fun x : X ↦ ENNReal.ofReal (codeType C x.1)) (by
    have hsum : ∑ x : X, ENNReal.ofReal (codeType C x.1) =
        ENNReal.ofReal (∑ x : X, codeType C x.1) :=
      (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ codeType_nonneg C x.1).symm
    rw [hsum, Finset.sum_coe_sort X (codeType C), sum_codeType hn hM C, ENNReal.ofReal_one])

@[simp]
theorem toReal_codeTypePMF_apply {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    (C : NMXCode n M X) (x : X) :
    (codeTypePMF hn hM C x).toReal = codeType C x.1 := by
  simp [codeTypePMF, ENNReal.toReal_ofReal (codeType_nonneg C x.1)]

/-- An $(n, M, \mathcal{X})$-code is a constant-composition code if every codeword induces the same
empirical type $P_{\boldsymbol{u}(i)}(x) = P_{\mathscr{C}}(x)$ on $\mathcal{X}$. -/
def IsConstantComposition {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) : Prop :=
  ∀ (i : Fin M), ∀ x ∈ X, codewordType C i x = codeType C x

lemma isConstantComposition_def {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) :
    IsConstantComposition C = (∀ (i : Fin M), ∀ x ∈ X, codewordType C i x = codeType C x) := by rfl

@[simp]
theorem isConstantComposition_iff {n M : ℕ} {X : Finset ℂ} (C : NMXCode n M X) :
    IsConstantComposition C ↔ ∀ (i : Fin M), ∀ x ∈ X, codewordType C i x = codeType C x := by rfl

/-- In a constant-composition code, $n P_{\mathscr{C}}(x)$ equals the integer count of $x$ in every
codeword, recovered canonically by `⌊(n : ℝ) * codeType C x⌋₊`. -/
theorem floor_mul_codeType_eq_count {n M : ℕ} {X : Finset ℂ} (hn : 0 < n)
    {C : NMXCode n M X} (hcc : IsConstantComposition C) (i : Fin M) {x : ℂ} (hx : x ∈ X) :
    ⌊(n : ℝ) * codeType C x⌋₊ = codewordSymbolCount C i x := by
  rw [← hcc i x hx, mul_codewordType_eq_count hn C i x, Nat.floor_natCast]

/-- Real cast of `⌊(n : ℝ) * codeType C x⌋₊` equals `(n : ℝ) * codeType C x` for any
constant-composition code with $n > 0$ and $M > 0$. -/
theorem cast_floor_mul_codeType {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    {C : NMXCode n M X} (hcc : IsConstantComposition C) {x : ℂ} (hx : x ∈ X) :
    ((⌊(n : ℝ) * codeType C x⌋₊ : ℕ) : ℝ) = (n : ℝ) * codeType C x := by
  let i₀ : Fin M := ⟨0, hM⟩
  rw [floor_mul_codeType_eq_count hn hcc i₀ hx, ← mul_codewordType_eq_count hn C i₀ x,
    hcc i₀ x hx]

/-- Common per-codeword harvested energy $e_{\mathscr{C}} = k_1 \sum_{x \in \mathcal{X}} n
P_{\mathscr{C}}(x) |x|^2 + k_2 \sum_{x \in \mathcal{X}} n P_{\mathscr{C}}(x) |x|^4$ of a
constant-composition code. -/
def constCompEnergy {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) : ℝ :=
  k₁ * (∑ x ∈ X, (n : ℝ) * codeType C x * ‖x‖ ^ 2) +
    k₂ * (∑ x ∈ X, (n : ℝ) * codeType C x * ‖x‖ ^ 4)

lemma constCompEnergy_def {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) :
    constCompEnergy k₁ k₂ C =
      k₁ * (∑ x ∈ X, (n : ℝ) * codeType C x * ‖x‖ ^ 2) +
        k₂ * (∑ x ∈ X, (n : ℝ) * codeType C x * ‖x‖ ^ 4) := by rfl

/-- Nonnegativity of `constCompEnergy` for $k_1, k_2 \ge 0$. -/
theorem constCompEnergy_nonneg {n M : ℕ} {X : Finset ℂ} {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (C : NMXCode n M X) : 0 ≤ constCompEnergy k₁ k₂ C := by
  rw [constCompEnergy]
  have h1 : 0 ≤ ∑ x ∈ X, (n : ℝ) * codeType C x * ‖x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (codeType_nonneg C x)) (sq_nonneg _)
  have h2 : 0 ≤ ∑ x ∈ X, (n : ℝ) * codeType C x * ‖x‖ ^ 4 :=
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (codeType_nonneg C x)) (by positivity)
  positivity

/-- For any constant-composition code, every codeword harvests the exact same energy $e_i =
e_{\mathscr{C}}$. -/
theorem codewordEnergy_eq_constCompEnergy {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (k₁ k₂ : ℝ)
    {C : NMXCode n M X} (hcc : IsConstantComposition C) (i : Fin M) :
    codewordEnergy k₁ k₂ C i = constCompEnergy k₁ k₂ C := by
  rw [codewordEnergy_eq_sum_type hn, constCompEnergy]
  congr 2 <;> refine Finset.sum_congr rfl fun x hx ↦ ?_ <;> rw [hcc i x hx]

end Papers.arxiv_2408_07807

end
