module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Obermüller, Jannis Clausius, Marvin
   Geiselhart, Stephan ten Brink, "Bounds for Joint Detection and Decoding on the Binary-Input
   AWGN Channel", arXiv:2409.01119 (v2), https://arxiv.org/abs/2409.01119v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.NormalApprox
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Slotted Asynchronous BI-AWGN System Model, Gaussian $Q$-Function, and JDD Decision Rules

This module formalizes Section I (Notation) and Section II (Preliminaries) of
Simon Obermüller, Jannis Clausius, Marvin Geiselhart (Rübenacke), and Stephan ten Brink,
*Bounds for Joint Detection and Decoding on the Binary-Input AWGN Channel* (`arXiv:2409.01119v2`):

1. **Standard Gaussian $Q$-function and its inverse $Q^{-1}$** (`qFunc`, `qFuncInv`):
   aliased directly to the canonical shared definitions `InformationTheory.qFunc` and
   `InformationTheory.qInv` from `PaperLib.InformationTheory.GaussianMIMO.NormalApprox`,
   together with Gaussian tail standardization formulas for `gaussianReal m v` and the
   nonnegativity criterion $0 \le Q^{-1}(u) - Q^{-1}(1 - v) \iff u + v \le 1$.
2. **Slotted asynchronous BI-AWGN channel model**:
   BPSK symbol modulation `bpskBit` and `bpskModulate`, BPSK vector predicate `IsBPSKVector`
   with unit-norm-per-symbol identities $x_i^2 = 1$ and $\mathbf{x}^\mathrm{T}\mathbf{x} = n$,
   idle channel input $\mathbf{x}_{\O} = \mathbf{0}$, BPSK codebooks `BPSKCodebook n M`,
   information rate $R = \log_2(M) / n$, linear signal-to-noise ratio
   $E_{\mathrm{S}} / N_0 = 1 / (2\sigma^2)$, and the $n$-dimensional AWGN output law `awgnLaw`
   (aliased directly to `InformationTheory.awgnKernel (Fin n) v x`) with joint conditional
   density `awgnPDFReal`.
3. **Detection and decoding performance metrics**:
   false alarm rate $P_{\mathrm{FA}}$, missed detection rate $P_{\mathrm{MD}}$, conditional
   codeword error rate $P_{\mathrm{CW}}$ (Equation (2)), synchronous codeword
   error rate `syncCodewordErrorRate`, and inclusive error rate $P_{\mathrm{IE}}$ (Equation (3))
   for joint detection and decoding rules
   $\hat{m} : \mathbb{R}^n \to \mathrm{Option}\,(\mathrm{Fin}\,M)$, including the exact
   conditional decomposition and two-sided sandwich bound
   $\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}\} \le P_{\mathrm{IE}} \le P_{\mathrm{MD}} +
   P_{\mathrm{CW}}$ for arbitrary measurable rules.
4. **Likelihood ratios and JDD decision rules**:
   single-codeword likelihood ratio `codewordLR` with exact BI-AWGN correlation formula
   $\exp((2 \mathbf{x}^\mathrm{T}\mathbf{y} - n) / (2\sigma^2))$, codebook likelihood ratio
   `codebookLR` (Equation (1)), Weinberger–Merhav optimal JDD statistic
   `optimalJDDStat` (Equation (4)), decoder-aided detection (DAD)
   likelihood-ratio and maximum-correlation statistics `dadLRStat` and `dadCorrStat` with their
   exact BI-AWGN threshold equivalence (Equation (5)), and Wang's
   heuristic hybrid preamble-energy detection (HyPED) statistic `heuristicHyPEDStat` (Equation (7)).

## Main declarations

- `Papers.arxiv_2409_01119.qFunc`, `Papers.arxiv_2409_01119.qFuncInv`
- `Papers.arxiv_2409_01119.bpskBit`, `Papers.arxiv_2409_01119.bpskModulate`,
  `Papers.arxiv_2409_01119.IsBPSKVector`, `Papers.arxiv_2409_01119.BPSKCodebook`
- `Papers.arxiv_2409_01119.idleInput`, `Papers.arxiv_2409_01119.infoRate`,
  `Papers.arxiv_2409_01119.snrLinear`, `Papers.arxiv_2409_01119.awgnLaw`,
  `Papers.arxiv_2409_01119.awgnPDFReal`
- `Papers.arxiv_2409_01119.JDDDecisionRule`, `Papers.arxiv_2409_01119.jddRuleOfPair`,
  `Papers.arxiv_2409_01119.falseAlarmRate`, `Papers.arxiv_2409_01119.missedDetectionRate`,
  `Papers.arxiv_2409_01119.syncCodewordErrorRate`,
  `Papers.arxiv_2409_01119.condCodewordErrorRate`,
  `Papers.arxiv_2409_01119.inclusiveErrorRate`,
  `Papers.arxiv_2409_01119.inclusiveErrorRate_condCodewordErrorRate_sandwich`
- `Papers.arxiv_2409_01119.codewordLR`, `Papers.arxiv_2409_01119.codebookLR`,
  `Papers.arxiv_2409_01119.optimalJDDStat`, `Papers.arxiv_2409_01119.dadLRStat`,
  `Papers.arxiv_2409_01119.dadCorrStat`, `Papers.arxiv_2409_01119.dadDecisionRule`,
  `Papers.arxiv_2409_01119.heuristicHyPEDStat`

## Source correspondence

- Section I, Notation (`main.tex`, lines 123–129):
  `qFunc`, `qFuncInv`, `measureReal_Ioi_gaussianReal_eq_qFunc`,
  `measureReal_Ici_gaussianReal_eq_qFunc`, `measureReal_Iic_gaussianReal_eq_one_sub_qFunc`,
  `measureReal_Iio_gaussianReal_eq_one_sub_qFunc`, `qFuncInv_sub_qFuncInv_one_sub_nonneg_iff`.
- Section II.A, System Model and Performance Metrics (`main.tex`, lines 140–189,
  Eq. (1) `\label{eq:np_l_test}`, Eq. (2) `\label{eq:pcw}`, Eq. (3) `\label{eq:pie}`):
  `bpskBit`, `bpskModulate`, `IsBPSKVector`, `BPSKCodebook`, `idleInput`, `infoRate`, `snrLinear`,
  `awgnLaw`, `awgnPDFReal`, `falseAlarmRate`, `missedDetectionRate`, `codebookLR`,
  `syncCodewordErrorRate`, `condCodewordErrorRate`, `inclusiveErrorRate`,
  `inclusiveErrorRate_condCodewordErrorRate_sandwich`.
- Section II.B, Decoder-aided Detection and Decoding (`main.tex`, lines 190–239,
  Eq. (4) `\label{eq:optimal_det_dec}`, Eq. (5) `\label{eq:dad_sub_optimal_JDD}`):
  `codewordLR`, `codewordLR_eq_exp_dotProduct`, `log_codewordLR_eq`, `optimalJDDStat`,
  `dadLRStat`, `dadCorrStat`, `optimalJDDStat_zero_eq_dadLRStat`, `dadLRStat_eq_exp_dadCorrStat`,
  `dadLRStat_ge_iff_dadCorrStat_ge`, `dadDecisionRule`.
- Section II.C, Heuristic Hybrid Preamble and Energy Detection (`main.tex`, lines 254–266,
  Eq. (7) `\label{eq:wang_heuristic_jdd_peramble_energy}`):
  `heuristicHyPEDStat`, `heuristicHyPEDStat_eq_euclideanNorm`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for the non-degenerate regime
condition $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$ when squaring the blocklength
converse in Section III.A).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2409_01119

/-! ### 1. Standard Gaussian $Q$-function and its inverse $Q^{-1}$ -/

/-- The complementary cumulative distribution function $Q(x) = \mathcal{N}(0, 1)((x, \infty))$ of
the standard normal distribution, aliased to the canonical `InformationTheory.qFunc`. -/
abbrev qFunc : ℝ → ℝ :=
  PaperLib.InformationTheory.qFunc

/-- The inverse $Q$-function $Q^{-1}(u) = \Phi^{-1}(1 - u)$ on $(0, 1)$, aliased to the
canonical `InformationTheory.qInv`. -/
abbrev qFuncInv : ℝ → ℝ :=
  PaperLib.InformationTheory.qInv

/-- Standardizing the upper open tail `(x, ∞)` of `gaussianReal m v` (`v ≠ 0`) via `qFunc`. -/
theorem measureReal_Ioi_gaussianReal_eq_qFunc (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Ioi x) = qFunc ((x - m) / √(v : ℝ)) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv x,
    qFunc, PaperLib.InformationTheory.qFunc_eq_cdf_neg, ← neg_div, neg_sub]

/-- Standardizing the upper closed tail `[x, ∞)` of `gaussianReal m v` (`v ≠ 0`) via `qFunc`. -/
theorem measureReal_Ici_gaussianReal_eq_qFunc (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Ici x) = qFunc ((x - m) / √(v : ℝ)) := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  rw [← Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton x),
    show (gaussianReal m v).real {x} = 0 by simp [measureReal_def], add_zero,
    measureReal_Ioi_gaussianReal_eq_qFunc m hv x]

/-- Standardizing the lower closed tail `(-∞, x]` of `gaussianReal m v` (`v ≠ 0`) via `qFunc`. -/
theorem measureReal_Iic_gaussianReal_eq_one_sub_qFunc (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Iic x) = 1 - qFunc ((x - m) / √(v : ℝ)) := by
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
    measureReal_Ioi_gaussianReal_eq_qFunc m hv x]

/-- Standardizing the lower open tail `(-∞, x)` of `gaussianReal m v` (`v ≠ 0`) via `qFunc`. -/
theorem measureReal_Iio_gaussianReal_eq_one_sub_qFunc (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Iio x) = 1 - qFunc ((x - m) / √(v : ℝ)) := by
  rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici,
    measureReal_Ici_gaussianReal_eq_qFunc m hv x]

/-- For $u, v \in (0, 1)$, $Q^{-1}(u) - Q^{-1}(1 - v) = Q^{-1}(u) + Q^{-1}(v)$. -/
theorem qFuncInv_sub_qFuncInv_one_sub {u v : ℝ} (hv : v ∈ Ioo 0 1) :
    qFuncInv u - qFuncInv (1 - v) = qFuncInv u + qFuncInv v := by
  rw [qFuncInv, PaperLib.InformationTheory.qInv_one_sub hv, sub_neg_eq_add]

/-- Nonnegativity criterion for $Q^{-1}(u) - Q^{-1}(1 - v)$ when $u, v \in (0, 1)$:
$0 \le Q^{-1}(u) - Q^{-1}(1 - v) \leftrightarrow u + v \le 1$. -/
theorem qFuncInv_sub_qFuncInv_one_sub_nonneg_iff {u v : ℝ}
    (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    0 ≤ qFuncInv u - qFuncInv (1 - v) ↔ u + v ≤ 1 := by
  have hv' : 1 - v ∈ Ioo 0 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [sub_nonneg, PaperLib.InformationTheory.qInv_le_qInv_iff hv' hu]
  constructor <;> intro h <;> linarith

/-! ### 2. Slotted asynchronous BI-AWGN system model -/

/-- Binary phase-shift keying (BPSK) modulation of a single bit `b : Bool`, mapping `true ↦ 1`
and `false ↦ -1`. -/
def bpskBit (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `bpskBit`. -/
lemma bpskBit_def (b : Bool) : bpskBit b = if b then 1 else -1 := by rw [bpskBit]

/-- Evaluation of `bpskBit` at `true`. -/
@[simp, grind =]
theorem bpskBit_true : bpskBit true = 1 := by rw [bpskBit]; rfl

/-- Evaluation of `bpskBit` at `false`. -/
@[simp, grind =]
theorem bpskBit_false : bpskBit false = -1 := by rw [bpskBit]; rfl

/-- Every BPSK symbol equals `1` or `-1`. -/
theorem bpskBit_eq_one_or_neg_one (b : Bool) : bpskBit b = 1 ∨ bpskBit b = -1 := by
  cases b <;> simp

/-- Every BPSK symbol has unit square: `(bpskBit b) ^ 2 = 1`. -/
@[simp, grind =]
theorem bpskBit_sq (b : Bool) : bpskBit b ^ 2 = 1 := by
  cases b <;> norm_num [bpskBit_def]

/-- `bpskBit` is injective on `Bool`. -/
theorem injective_bpskBit : Function.Injective bpskBit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [bpskBit_def] at h

/-- Coordinatewise BPSK modulation mapping a binary codeword `c : Fin n → Bool` to
$\mathbf{x} \in \{-1, +1\}^n \subset \mathbb{R}^n$. -/
def bpskModulate {n : ℕ} (c : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ bpskBit (c i)

/-- Definitional unfolding of `bpskModulate`. -/
lemma bpskModulate_def {n : ℕ} (c : Fin n → Bool) :
    bpskModulate c = fun i ↦ bpskBit (c i) := by funext i; rw [bpskModulate]

/-- Coordinate evaluation of `bpskModulate`. -/
@[simp, grind =]
theorem bpskModulate_apply {n : ℕ} (c : Fin n → Bool) (i : Fin n) :
    bpskModulate c i = bpskBit (c i) := by rw [bpskModulate]

/-- A vector $\mathbf{x} \in \mathbb{R}^n$ is a BPSK vector if every coordinate lies in
$\{-1, +1\}$. -/
def IsBPSKVector {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, x i = 1 ∨ x i = -1

/-- Definitional unfolding of `IsBPSKVector`. -/
lemma isBPSKVector_def {n : ℕ} (x : Fin n → ℝ) :
    IsBPSKVector x = (∀ i : Fin n, x i = 1 ∨ x i = -1) := by rw [IsBPSKVector]

/-- Equivalence characterization of `IsBPSKVector`. -/
@[simp, grind =]
theorem isBPSKVector_iff {n : ℕ} {x : Fin n → ℝ} :
    IsBPSKVector x ↔ ∀ i : Fin n, x i = 1 ∨ x i = -1 := Iff.rfl

/-- Every BPSK-modulated binary word `bpskModulate c` satisfies `IsBPSKVector`. -/
theorem isBPSKVector_bpskModulate {n : ℕ} (c : Fin n → Bool) :
    IsBPSKVector (bpskModulate c) :=
  fun i ↦ bpskBit_eq_one_or_neg_one (c i)

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^n$ is a BPSK vector. -/
theorem isBPSKVector_ones (n : ℕ) :
    IsBPSKVector (fun _ : Fin n ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inl rfl

/-- Every coordinate of a BPSK vector has square equal to `1`. -/
theorem IsBPSKVector.sq_eq_one {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x) (i : Fin n) :
    x i ^ 2 = 1 := by
  rcases hx i with h | h <;> rw [h] <;> norm_num

/-- Every coordinate of a BPSK vector satisfies `x i * x i = 1`. -/
theorem IsBPSKVector.mul_self_eq_one {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x) (i : Fin n) :
    x i * x i = 1 := by
  simpa [sq] using hx.sq_eq_one i

/-- The sum of squared coordinates of a length-`n` BPSK vector equals `n`. -/
theorem IsBPSKVector.sum_sq_eq {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x) :
    (∑ i : Fin n, x i ^ 2) = (n : ℝ) := by
  simp [hx.sq_eq_one]

/-- The Euclidean dot product $\mathbf{x}^\mathrm{T}\mathbf{x}$ of a length-`n` BPSK vector with
itself equals `n`. -/
theorem IsBPSKVector.dotProduct_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x) :
    x ⬝ᵥ x = (n : ℝ) := by
  simp [dotProduct, hx.mul_self_eq_one]

/-- A BPSK codebook of blocklength `n` and size `M`, mapping each message `m : Fin M` to a BPSK
modulated codeword $\mathbf{x}_m \in \{-1, +1\}^n$. -/
@[ext]
structure BPSKCodebook (n M : ℕ) where
  /-- Modulated codeword $\mathbf{x}_m \in \mathbb{R}^n$ for each message $m \in \mathcal{M}$. -/
  codewords : Fin M → Fin n → ℝ
  /-- Every codeword in the codebook is BPSK-modulated ($\mathbf{x}_m \in \{-1, +1\}^n$). -/
  isBPSK : ∀ m : Fin M, IsBPSKVector (codewords m)

/-- Construct a `BPSKCodebook n M` from a binary codebook `c : Fin M → Fin n → Bool` via
coordinatewise BPSK modulation. -/
def BPSKCodebook.ofBinary {n M : ℕ} (c : Fin M → Fin n → Bool) : BPSKCodebook n M where
  codewords m := bpskModulate (c m)
  isBPSK m := isBPSKVector_bpskModulate (c m)

/-- Codeword lookup on `BPSKCodebook.ofBinary c`. -/
@[simp, grind =]
theorem BPSKCodebook.ofBinary_codewords {n M : ℕ} (c : Fin M → Fin n → Bool) (m : Fin M) :
    (BPSKCodebook.ofBinary c).codewords m = bpskModulate (c m) := by rw [BPSKCodebook.ofBinary]

/-- The idle channel input $\mathbf{x}_{\O} = \mathbf{0} \in \mathbb{R}^n$ transmitted during an
empty slot ($m = \O$). -/
def idleInput (n : ℕ) : Fin n → ℝ := 0

/-- Definitional unfolding of `idleInput`. -/
lemma idleInput_def (n : ℕ) : idleInput n = (0 : Fin n → ℝ) := by rw [idleInput]

/-- Coordinate evaluation of `idleInput`. -/
@[simp, grind =]
theorem idleInput_apply (n : ℕ) (i : Fin n) : idleInput n i = 0 := by rw [idleInput]; rfl

/-- The information rate $R = \log_2(M) / n$ in bits per channel use for a codebook of size `M` and
blocklength `n`. -/
def infoRate (n M : ℕ) : ℝ :=
  Real.logb 2 (M : ℝ) / (n : ℝ)

/-- Definitional unfolding of `infoRate`. -/
lemma infoRate_def (n M : ℕ) :
    infoRate n M = Real.logb 2 (M : ℝ) / (n : ℝ) := by rw [infoRate]

/-- For $M \ge 1$, the information rate `infoRate n M` is nonnegative. -/
theorem infoRate_nonneg (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ infoRate n M := by
  rw [infoRate_def]
  exact div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hM)) (Nat.cast_nonneg n)

/-- For $M = 2^k$, the information rate of an $(n, k)$ binary code equals $k / n$. -/
@[simp, grind =]
theorem infoRate_two_pow (n k : ℕ) :
    infoRate n (2 ^ k) = (k : ℝ) / (n : ℝ) := by
  rw [infoRate_def, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]

/-- The linear signal-to-noise ratio (SNR) $E_{\mathrm{S}} / N_0 = \frac{1}{2\sigma^2}$ of a
unit-energy BPSK system over AWGN with noise standard deviation $\sigma$. -/
def snrLinear (σ : ℝ) : ℝ :=
  1 / (2 * σ ^ 2)

/-- Definitional unfolding of `snrLinear`. -/
lemma snrLinear_def (σ : ℝ) : snrLinear σ = 1 / (2 * σ ^ 2) := by rw [snrLinear]

/-- When $\sigma > 0$, `snrLinear σ` is strictly positive. -/
theorem snrLinear_pos {σ : ℝ} (hσ : 0 < σ) : 0 < snrLinear σ := by
  rw [snrLinear_def]; positivity

/-- Expressing $\sigma^2$ in terms of `snrLinear σ` when $\sigma \ne 0$:
$\sigma^2 = 1 / (2 \cdot \mathrm{snrLinear}(\sigma))$. -/
theorem sq_eq_one_div_two_mul_snrLinear {σ : ℝ} (hσ : σ ≠ 0) :
    σ ^ 2 = 1 / (2 * snrLinear σ) := by
  rw [snrLinear_def]; field_simp [pow_ne_zero 2 hσ]

/-- The $n$-dimensional memoryless AWGN channel output law
$\mathrm{P}(\cdot \mid \mathbf{x}) = \bigotimes_{i=0}^{n-1} \mathcal{N}(x_i, v)$ on $\mathbb{R}^n$,
aliased to the canonical Markov kernel `InformationTheory.awgnKernel (Fin n) v x`. -/
abbrev awgnLaw {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  InformationTheory.awgnKernel (Fin n) v x

/-- Product-measure unfolding of `awgnLaw`. -/
lemma awgnLaw_eq_pi {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    awgnLaw x v = Measure.pi (fun i : Fin n ↦ gaussianReal (x i) v) := rfl

/-- The joint conditional probability density function
$\mathrm{p}(\mathbf{y} \mid \mathbf{x}) = \prod_{i=0}^{n-1} \mathrm{gaussianPDFReal}(x_i, v, y_i)$
of the $n$-dimensional AWGN channel. -/
def awgnPDFReal {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPDFReal (x i) v (y i)

/-- Definitional unfolding of `awgnPDFReal`. -/
lemma awgnPDFReal_def {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) :
    awgnPDFReal x v y = ∏ i : Fin n, gaussianPDFReal (x i) v (y i) := by rw [awgnPDFReal]

/-- `awgnPDFReal x v y` is always nonnegative. -/
theorem awgnPDFReal_nonneg {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) :
    0 ≤ awgnPDFReal x v y :=
  Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg (x i) v (y i)

/-- When `v ≠ 0`, `awgnPDFReal x v y` is strictly positive everywhere on `Fin n → ℝ`. -/
theorem awgnPDFReal_pos {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    0 < awgnPDFReal x v y :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos (x i) v (y i) hv

/-- `awgnPDFReal x v` is measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_awgnPDFReal {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    Measurable (awgnPDFReal x v) := by
  rw [show awgnPDFReal x v = fun y ↦ ∏ i : Fin n, gaussianPDFReal (x i) v (y i) from rfl]
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_gaussianPDFReal (x i) v).comp (measurable_pi_apply i)

/-- Closed-form exponential representation of the $n$-dimensional AWGN conditional density:
$\mathrm{p}(\mathbf{y} \mid \mathbf{x})
= (\sqrt{2\pi v})^{-n} \exp(-\sum_{i=0}^{n-1} (y_i - x_i)^2 / (2v))$. -/
theorem awgnPDFReal_eq_exp {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) :
    awgnPDFReal x v y =
      (√(2 * π * (v : ℝ)))⁻¹ ^ n *
        Real.exp (-(∑ i : Fin n, (y i - x i) ^ 2) / (2 * (v : ℝ))) := by
  rw [awgnPDFReal_def]
  simp_rw [gaussianPDFReal_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- When `v ≠ 0`, `awgnLaw x v` is Lebesgue measure on `Fin n → ℝ` weighted by `awgnPDFReal x v`. -/
theorem awgnLaw_eq_withDensity {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    awgnLaw x v =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (awgnPDFReal x v y)) := by
  have hfac : ∀ i : Fin n,
      gaussianReal (x i) v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal (x i) v t)) := fun i ↦ by
    rw [gaussianReal_of_var_ne_zero (x i) hv, gaussianPDF_def]
  have : ∀ i : Fin n,
      IsProbabilityMeasure
        (volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal (x i) v t))) := fun i ↦ by
    rw [← hfac i]; infer_instance
  rw [awgnLaw_eq_pi, show (fun i : Fin n ↦ gaussianReal (x i) v) =
      fun i : Fin n ↦ volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal (x i) v t)) from
    funext hfac,
    TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun i ↦ (measurable_gaussianPDFReal (x i) v).ennreal_ofReal)]
  exact withDensity_congr_ae (Eventually.of_forall fun y ↦
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg (x i) v (y i)).symm)

/-! ### 3. Performance metrics
($P_{\mathrm{FA}}, P_{\mathrm{MD}}, P_{\mathrm{CW}}, P_{\mathrm{IE}}$) -/

/-- A joint detection and decoding (JDD) decision rule for blocklength `n` and codebook size `M`
maps each received observation $\mathbf{y} \in \mathbb{R}^n$ either to `none` (idle estimate
$\hat{m} = \O$) or to `some m` (active message estimate $\hat{m} = m \in \mathcal{M}$). -/
abbrev JDDDecisionRule (n M : ℕ) : Type :=
  (Fin n → ℝ) → Option (Fin M)

/-- Construct a `JDDDecisionRule n M` from a detection region `D : Set (Fin n → ℝ)` and a
synchronous channel decoder `dec : (Fin n → ℝ) → Fin M`, outputting `some (dec y)` on `D` and
`none` ($\O$) on `Dᶜ`. -/
def jddRuleOfPair {n M : ℕ} (D : Set (Fin n → ℝ)) (dec : (Fin n → ℝ) → Fin M)
    [DecidablePred (· ∈ D)] : JDDDecisionRule n M :=
  fun y ↦ if y ∈ D then some (dec y) else none

/-- Definitional unfolding of `jddRuleOfPair`. -/
lemma jddRuleOfPair_apply {n M : ℕ} (D : Set (Fin n → ℝ)) (dec : (Fin n → ℝ) → Fin M)
    [DecidablePred (· ∈ D)] (y : Fin n → ℝ) :
    jddRuleOfPair D dec y = if y ∈ D then some (dec y) else none := by rw [jddRuleOfPair]

/-- `jddRuleOfPair D dec y = none` if and only if `y ∉ D`. -/
@[simp, grind =]
theorem jddRuleOfPair_eq_none_iff {n M : ℕ} (D : Set (Fin n → ℝ)) (dec : (Fin n → ℝ) → Fin M)
    [DecidablePred (· ∈ D)] (y : Fin n → ℝ) :
    jddRuleOfPair D dec y = none ↔ y ∉ D := by
  rw [jddRuleOfPair_apply]
  split_ifs with hy <;> simp [hy]

/-- `jddRuleOfPair D dec y = some m` if and only if `y ∈ D` and `dec y = m`. -/
@[simp, grind =]
theorem jddRuleOfPair_eq_some_iff {n M : ℕ} (D : Set (Fin n → ℝ)) (dec : (Fin n → ℝ) → Fin M)
    [DecidablePred (· ∈ D)] (y : Fin n → ℝ) (m : Fin M) :
    jddRuleOfPair D dec y = some m ↔ y ∈ D ∧ dec y = m := by
  rw [jddRuleOfPair_apply]
  split_ifs with hy <;> simp [hy]

/-- The **false alarm rate**
$P_{\mathrm{FA}} \triangleq \sum_{m=1}^M \mathrm{Pr}\{\hat{m} = m \mid \mathbf{x}_{\O}\}$
of a JDD decision rule `rule : JDDDecisionRule n M` under AWGN variance `v`. -/
def falseAlarmRate {n M : ℕ} (v : ℝ≥0) (rule : JDDDecisionRule n M) : ℝ :=
  ∑ m : Fin M, (awgnLaw (idleInput n) v).real {y | rule y = some m}

/-- Definitional unfolding of `falseAlarmRate`. -/
lemma falseAlarmRate_def {n M : ℕ} (v : ℝ≥0) (rule : JDDDecisionRule n M) :
    falseAlarmRate v rule =
      ∑ m : Fin M, (awgnLaw (idleInput n) v).real {y | rule y = some m} := by rw [falseAlarmRate]

/-- When the active decision fibers `{y | rule y = some m}` are measurable, `falseAlarmRate v rule`
equals the probability `(awgnLaw (idleInput n) v).real {y | rule y ≠ none}` that the receiver
detects an active transmission during an empty slot. -/
theorem falseAlarmRate_eq_measureReal_ne_none {n M : ℕ} (v : ℝ≥0) (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m}) :
    falseAlarmRate v rule = (awgnLaw (idleInput n) v).real {y | rule y ≠ none} := by
  have hunion : (⋃ m ∈ (Finset.univ : Finset (Fin M)), {y | rule y = some m}) =
      {y | rule y ≠ none} := by
    ext y
    simp [Option.ne_none_iff_exists']
  rw [falseAlarmRate_def, ← hunion, measureReal_biUnion_finset]
  · intro m₁ _ m₂ _ hne
    exact Set.disjoint_left.mpr fun y hm₁ hm₂ ↦ hne (Option.some_injective _ (hm₁.symm.trans hm₂))
  · intro m _; exact hmeas m

/-- For a factored detector-decoder pair `jddRuleOfPair D dec`, the false alarm rate equals the
idle probability of the detection region `D`. -/
theorem falseAlarmRate_jddRuleOfPair {n M : ℕ} (v : ℝ≥0) (D : Set (Fin n → ℝ))
    (dec : (Fin n → ℝ) → Fin M) [DecidablePred (· ∈ D)] (hD : MeasurableSet D)
    (hdec : ∀ m : Fin M, MeasurableSet {y | dec y = m}) :
    falseAlarmRate v (jddRuleOfPair D dec) = (awgnLaw (idleInput n) v).real D := by
  have hmeas : ∀ m : Fin M, MeasurableSet {y | jddRuleOfPair D dec y = some m} := fun m ↦ by
    simp only [jddRuleOfPair_eq_some_iff]
    exact hD.inter (hdec m)
  rw [falseAlarmRate_eq_measureReal_ne_none v _ hmeas]
  congr 1
  ext y
  simp [jddRuleOfPair_eq_none_iff]

/-- The **missed detection rate**
$P_{\mathrm{MD}} \triangleq \frac{1}{M} \sum_{m=1}^M \mathrm{Pr}\{\hat{m} = \O \mid \mathbf{x}_m\}$
averaged uniformly over all active messages $m \in \mathcal{M}$. -/
def missedDetectionRate {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) : ℝ :=
  (∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | rule y = none}) / (M : ℝ)

/-- Definitional unfolding of `missedDetectionRate`. -/
lemma missedDetectionRate_def {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) :
    missedDetectionRate C v rule =
      (∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | rule y = none}) / (M : ℝ) := by
  rw [missedDetectionRate]

/-- For a factored detector-decoder pair `jddRuleOfPair D dec`, the missed detection rate equals
$\frac{1}{M} \sum_{m=1}^M \mathrm{P}(\mathbf{y} \notin D \mid \mathbf{x}_m)$. -/
theorem missedDetectionRate_jddRuleOfPair {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (D : Set (Fin n → ℝ)) (dec : (Fin n → ℝ) → Fin M) [DecidablePred (· ∈ D)] :
    missedDetectionRate C v (jddRuleOfPair D dec) =
      (∑ m : Fin M, (awgnLaw (C.codewords m) v).real Dᶜ) / (M : ℝ) := by
  simp only [missedDetectionRate_def, jddRuleOfPair_eq_none_iff]
  rfl

/-- The **synchronous codeword error rate**
$P_{\mathrm{CW}} =
\frac{1}{M} \sum_{m=1}^M \mathrm{Pr}\{\hat{m}_{\mathrm{dec}}(\mathbf{y}) \ne m \mid \mathbf{x}_m\}$
of a channel decoder `dec : (Fin n → ℝ) → Fin M` given active transmission. -/
def syncCodewordErrorRate {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (dec : (Fin n → ℝ) → Fin M) : ℝ :=
  (∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | dec y ≠ m}) / (M : ℝ)

/-- Definitional unfolding of `syncCodewordErrorRate`. -/
lemma syncCodewordErrorRate_def {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (dec : (Fin n → ℝ) → Fin M) :
    syncCodewordErrorRate C v dec =
      (∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | dec y ≠ m}) / (M : ℝ) := by
  rw [syncCodewordErrorRate]

/-- The **conditional codeword error rate** (Equation (2))
$\frac{1}{M} \sum_{m=1}^M \mathrm{Pr}\{\hat{m} \ne m \mid \mathbf{x}_m, \hat{m} \ne \O\}$
of a general JDD decision rule `rule : JDDDecisionRule n M`, conditioning each message's
wrong-decode event on the detection event $\{\hat{m} \ne \O\}$. -/
def condCodewordErrorRate {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) : ℝ :=
  (∑ m : Fin M,
    (awgnLaw (C.codewords m) v).real {y | rule y ≠ some m ∧ rule y ≠ none} /
      (awgnLaw (C.codewords m) v).real {y | rule y ≠ none}) / (M : ℝ)

/-- Definitional unfolding of `condCodewordErrorRate`. -/
lemma condCodewordErrorRate_def {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) :
    condCodewordErrorRate C v rule =
      (∑ m : Fin M,
        (awgnLaw (C.codewords m) v).real {y | rule y ≠ some m ∧ rule y ≠ none} /
          (awgnLaw (C.codewords m) v).real {y | rule y ≠ none}) / (M : ℝ) := by
  rw [condCodewordErrorRate]

/-- Identification of `condCodewordErrorRate` with Mathlib's canonical conditional probability
measure `ProbabilityTheory.cond`:
$P_{\mathrm{CW}} = \frac{1}{M} \sum_{m=1}^M
(\mathrm{P}(\cdot \mid \mathbf{x}_m))[\{\hat{m} \ne m\} \mid \{\hat{m} \ne \O\}]$. -/
theorem condCodewordErrorRate_eq_cond {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m}) :
    condCodewordErrorRate C v rule =
      (∑ m : Fin M,
        ((awgnLaw (C.codewords m) v)[|{y | rule y ≠ none}]).real {y | rule y ≠ some m}) /
        (M : ℝ) := by
  have hne_none : MeasurableSet {y | rule y ≠ none} := by
    have hunion : (⋃ m' ∈ (Finset.univ : Finset (Fin M)), {y | rule y = some m'}) =
        {y | rule y ≠ none} := by
      ext y; simp [Option.ne_none_iff_exists']
    rw [← hunion]
    exact Finset.measurableSet_biUnion _ fun m' _ ↦ hmeas m'
  rw [condCodewordErrorRate_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [measureReal_def, measureReal_def, measureReal_def, cond_apply hne_none, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← div_eq_inv_mul]
  congr 3
  ext y
  simp [and_comm]

/-- The **inclusive error rate** (Equation (3))
$P_{\mathrm{IE}} \triangleq \frac{1}{M} \sum_{m=1}^M \mathrm{Pr}\{\hat{m} \ne m \mid \mathbf{x}_m\}$
measuring the joint probability of either a missed detection ($\hat{m} = \O$) or an incorrect
codeword decision ($\hat{m} \in \mathcal{M} \setminus \{m\}$). -/
def inclusiveErrorRate {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) : ℝ :=
  (∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | rule y ≠ some m}) / (M : ℝ)

/-- Definitional unfolding of `inclusiveErrorRate`. -/
lemma inclusiveErrorRate_def {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) :
    inclusiveErrorRate C v rule =
      (∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | rule y ≠ some m}) / (M : ℝ) := by
  rw [inclusiveErrorRate]

/-- For any JDD decision rule `rule`, the inclusive error event `{y | rule y ≠ some m}` decomposes
into the disjoint union of the missed-detection event `{y | rule y = none}` and the wrong-active-
decode event `{y | rule y ≠ some m ∧ rule y ≠ none}`. -/
theorem inclusiveErrorEvent_eq_disjoint_union {n M : ℕ} (rule : JDDDecisionRule n M) (m : Fin M) :
    {y | rule y ≠ some m} =
      {y | rule y = none} ∪ {y | rule y ≠ some m ∧ rule y ≠ none} := by
  ext y
  simp only [mem_ofPred_eq, mem_union]
  by_cases h : rule y = none
  · simp [h]
  · simp [h]

/-- Exact per-message probability decomposition of the inclusive error event in terms of the
missed-detection probability and the conditional codeword error probability. -/
theorem measureReal_inclusiveErrorEvent_eq_add_mul {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m})
    (m : Fin M) :
    let μ := awgnLaw (C.codewords m) v
    μ.real {y | rule y ≠ some m} =
      μ.real {y | rule y = none} +
        (1 - μ.real {y | rule y = none}) *
          (μ.real {y | rule y ≠ some m ∧ rule y ≠ none} / μ.real {y | rule y ≠ none}) := by
  intro μ
  have hne_none : MeasurableSet {y | rule y ≠ none} := by
    have hunion : (⋃ m' ∈ (Finset.univ : Finset (Fin M)), {y | rule y = some m'}) =
        {y | rule y ≠ none} := by
      ext y; simp [Option.ne_none_iff_exists']
    rw [← hunion]
    exact Finset.measurableSet_biUnion _ fun m' _ ↦ hmeas m'
  have hnone : MeasurableSet {y | rule y = none} := by
    convert hne_none.compl using 1
    ext y; simp
  have hwrong : MeasurableSet {y | rule y ≠ some m ∧ rule y ≠ none} :=
    (hmeas m).compl.inter hne_none
  have hdisj : Disjoint {y | rule y = none} {y | rule y ≠ some m ∧ rule y ≠ none} :=
    Set.disjoint_left.mpr fun y h1 h2 ↦ h2.2 h1
  have hadd : μ.real {y | rule y ≠ some m} =
      μ.real {y | rule y = none} + μ.real {y | rule y ≠ some m ∧ rule y ≠ none} := by
    rw [inclusiveErrorEvent_eq_disjoint_union, measureReal_union hdisj hwrong]
  have hcompl : 1 - μ.real {y | rule y = none} = μ.real {y | rule y ≠ none} := by
    have hset : {y | rule y = none} = {y | rule y ≠ none}ᶜ := by ext y; simp
    rw [hset, probReal_compl_eq_one_sub hne_none]
    ring
  rw [hadd, hcompl]
  by_cases hzero : μ.real {y | rule y ≠ none} = 0
  · have hsub : μ.real {y | rule y ≠ some m ∧ rule y ≠ none} ≤ μ.real {y | rule y ≠ none} :=
      measureReal_mono fun _ hy ↦ hy.2
    have hw0 : μ.real {y | rule y ≠ some m ∧ rule y ≠ none} = 0 :=
      le_antisymm (hsub.trans_eq hzero) measureReal_nonneg
    simp [hzero, hw0]
  · rw [mul_div_cancel₀ _ hzero]

/-- **Two-Sided Inclusive Error Rate Sandwich Bound for General JDD Rules** (linking Equations (2),
(3), and (12)): for any measurable JDD decision rule `rule : JDDDecisionRule n M`,
$\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}^{\mathrm{cond}}\} \le P_{\mathrm{IE}} \le
P_{\mathrm{MD}} + P_{\mathrm{CW}}^{\mathrm{cond}}$. -/
theorem inclusiveErrorRate_condCodewordErrorRate_sandwich {n M : ℕ} (C : BPSKCodebook n M)
    (v : ℝ≥0) (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m}) :
    max (missedDetectionRate C v rule) (condCodewordErrorRate C v rule) ≤
        inclusiveErrorRate C v rule ∧
      inclusiveErrorRate C v rule ≤
        missedDetectionRate C v rule + condCodewordErrorRate C v rule := by
  have hpt : ∀ m : Fin M,
      let μ := awgnLaw (C.codewords m) v
      let pMD := μ.real {y | rule y = none}
      let pCW := μ.real {y | rule y ≠ some m ∧ rule y ≠ none} / μ.real {y | rule y ≠ none}
      let pIE := μ.real {y | rule y ≠ some m}
      pMD ≤ pIE ∧ pCW ≤ pIE ∧ pIE ≤ pMD + pCW := fun m ↦ by
    intro μ pMD pCW pIE
    have hdecomp := measureReal_inclusiveErrorEvent_eq_add_mul C v rule hmeas m
    have hpMD_nonneg : 0 ≤ pMD := measureReal_nonneg
    have hpMD_le : pMD ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
    have hpCW_nonneg : 0 ≤ pCW := div_nonneg measureReal_nonneg measureReal_nonneg
    have hpCW_le : pCW ≤ 1 := by
      by_cases h0 : μ.real {y | rule y ≠ none} = 0
      · simp [pCW, h0]
      · have hpos : 0 < μ.real {y | rule y ≠ none} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
        exact (div_le_one hpos).mpr (measureReal_mono fun _ hy ↦ hy.2)
    refine ⟨?_, ?_, ?_⟩
    · have hterm : 0 ≤ (1 - pMD) * pCW := mul_nonneg (sub_nonneg.mpr hpMD_le) hpCW_nonneg
      linarith
    · have hterm : 0 ≤ pMD * (1 - pCW) := mul_nonneg hpMD_nonneg (sub_nonneg.mpr hpCW_le)
      linarith
    · have hterm : 0 ≤ pMD * pCW := mul_nonneg hpMD_nonneg hpCW_nonneg
      linarith
  refine ⟨max_le ?_ ?_, ?_⟩
  · rw [missedDetectionRate_def, inclusiveErrorRate_def]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ (hpt m).1) (Nat.cast_nonneg M)
  · rw [condCodewordErrorRate_def, inclusiveErrorRate_def]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ (hpt m).2.1) (Nat.cast_nonneg M)
  · rw [inclusiveErrorRate_def, missedDetectionRate_def, condCodewordErrorRate_def,
      ← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ (hpt m).2.2) (Nat.cast_nonneg M)

/-- For any JDD decision rule `rule : JDDDecisionRule n M`, the missed detection rate is bounded
above by the inclusive error rate: $P_{\mathrm{MD}} \le P_{\mathrm{IE}}$. -/
theorem missedDetectionRate_le_inclusiveErrorRate {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) :
    missedDetectionRate C v rule ≤ inclusiveErrorRate C v rule := by
  rw [missedDetectionRate_def, inclusiveErrorRate_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg M)
  refine measureReal_mono fun y hy ↦ ?_
  simp only [mem_ofPred_eq, ne_eq] at hy ⊢
  simp [hy]

/-- For a factored detector-decoder pair `jddRuleOfPair D dec`, the inclusive error event
`{y | jddRuleOfPair D dec y ≠ some m}` is the union `Dᶜ ∪ {y | dec y ≠ m}` of the missed-detection
event and the synchronous decoding-error event. -/
theorem inclusiveErrorEvent_jddRuleOfPair {n M : ℕ} (D : Set (Fin n → ℝ))
    (dec : (Fin n → ℝ) → Fin M) [DecidablePred (· ∈ D)] (m : Fin M) :
    {y | jddRuleOfPair D dec y ≠ some m} = Dᶜ ∪ {y | dec y ≠ m} := by
  ext y
  simp only [mem_ofPred_eq, ne_eq, jddRuleOfPair_eq_some_iff, not_and_or, mem_union, mem_compl_iff]

/-- For any factored detector-decoder pair `jddRuleOfPair D dec`, the inclusive error rate is
bounded above by the sum of the missed-detection rate and the synchronous codeword error rate:
$P_{\mathrm{IE}} \le P_{\mathrm{MD}} + P_{\mathrm{CW}}$. -/
theorem inclusiveErrorRate_jddRuleOfPair_le {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (D : Set (Fin n → ℝ)) (dec : (Fin n → ℝ) → Fin M) [DecidablePred (· ∈ D)] :
    inclusiveErrorRate C v (jddRuleOfPair D dec) ≤
      missedDetectionRate C v (jddRuleOfPair D dec) + syncCodewordErrorRate C v dec := by
  rw [inclusiveErrorRate_def, missedDetectionRate_jddRuleOfPair, syncCodewordErrorRate_def,
    ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg M)
  rw [inclusiveErrorEvent_jddRuleOfPair D dec m]
  exact measureReal_union_le Dᶜ {y | dec y ≠ m}

/-- For any factored detector-decoder pair `jddRuleOfPair D dec`, the inclusive error rate is
bounded below by $\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}\}$. -/
theorem max_le_inclusiveErrorRate_jddRuleOfPair {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (D : Set (Fin n → ℝ)) (dec : (Fin n → ℝ) → Fin M) [DecidablePred (· ∈ D)] :
    max (missedDetectionRate C v (jddRuleOfPair D dec)) (syncCodewordErrorRate C v dec) ≤
      inclusiveErrorRate C v (jddRuleOfPair D dec) := by
  refine max_le (missedDetectionRate_le_inclusiveErrorRate C v (jddRuleOfPair D dec)) ?_
  rw [syncCodewordErrorRate_def, inclusiveErrorRate_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg M)
  rw [inclusiveErrorEvent_jddRuleOfPair D dec m]
  exact measureReal_mono subset_union_right

/-- **Two-Sided Inclusive Error Rate Sandwich Bound** (Equation (12)): for any factored
detector-decoder JDD decision rule
`jddRuleOfPair D dec`,
$\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}\} \le P_{\mathrm{IE}}
\le P_{\mathrm{MD}} + P_{\mathrm{CW}}$. -/
theorem inclusiveErrorRate_jddRuleOfPair_sandwich {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (D : Set (Fin n → ℝ)) (dec : (Fin n → ℝ) → Fin M) [DecidablePred (· ∈ D)] :
    max (missedDetectionRate C v (jddRuleOfPair D dec)) (syncCodewordErrorRate C v dec) ≤
        inclusiveErrorRate C v (jddRuleOfPair D dec) ∧
      inclusiveErrorRate C v (jddRuleOfPair D dec) ≤
        missedDetectionRate C v (jddRuleOfPair D dec) + syncCodewordErrorRate C v dec :=
  ⟨max_le_inclusiveErrorRate_jddRuleOfPair C v D dec,
   inclusiveErrorRate_jddRuleOfPair_le C v D dec⟩

/-- Every false alarm rate is nonnegative. -/
theorem falseAlarmRate_nonneg {n M : ℕ} (v : ℝ≥0) (rule : JDDDecisionRule n M) :
    0 ≤ falseAlarmRate v rule :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Every missed detection rate is nonnegative. -/
theorem missedDetectionRate_nonneg {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) :
    0 ≤ missedDetectionRate C v rule :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg M)

/-- Every synchronous codeword error rate is nonnegative. -/
theorem syncCodewordErrorRate_nonneg {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (dec : (Fin n → ℝ) → Fin M) :
    0 ≤ syncCodewordErrorRate C v dec :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg M)

/-- Every inclusive error rate is nonnegative. -/
theorem inclusiveErrorRate_nonneg {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (rule : JDDDecisionRule n M) :
    0 ≤ inclusiveErrorRate C v rule :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg M)

/-! ### 4. Likelihood ratios and JDD decision rules (DAD, optimal JDD, heuristic HyPED) -/

/-- The single-codeword likelihood ratio
$\Lambda(\mathbf{y}; \mathbf{x}) =
\frac{\mathrm{p}(\mathbf{y} \mid \mathbf{x})}{\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})}$
comparing active input $\mathbf{x} \in \mathbb{R}^n$ against the idle input
$\mathbf{x}_{\O} = \mathbf{0}$. -/
def codewordLR {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  awgnPDFReal x v y / awgnPDFReal (idleInput n) v y

/-- Definitional unfolding of `codewordLR`. -/
lemma codewordLR_def {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) :
    codewordLR x v y = awgnPDFReal x v y / awgnPDFReal (idleInput n) v y := by rw [codewordLR]

/-- Closed-form exponential formula for the single-codeword likelihood ratio of any vector
$\mathbf{x} \in \mathbb{R}^n$ over the AWGN channel with variance $v \ne 0$:
$\frac{\mathrm{p}(\mathbf{y} \mid \mathbf{x})}{\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})}$
equals $\exp((2 \mathbf{x}^\mathrm{T}\mathbf{y} - \mathbf{x}^\mathrm{T}\mathbf{x}) / (2v))$. -/
theorem codewordLR_eq_exp_general {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (y : Fin n → ℝ) :
    codewordLR x v y = Real.exp ((2 * (x ⬝ᵥ y) - (x ⬝ᵥ x)) / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hconst : (√(2 * π * (v : ℝ)))⁻¹ ^ n ≠ 0 := by positivity
  rw [codewordLR_def, awgnPDFReal_eq_exp, awgnPDFReal_eq_exp,
    mul_div_mul_left _ _ hconst, ← Real.exp_sub]
  congr 1
  simp only [idleInput_apply, sub_zero, dotProduct]
  rw [← sub_div]
  congr 1
  have hsum : (∑ i : Fin n, y i ^ 2) - (∑ i : Fin n, (y i - x i) ^ 2) =
      2 * (∑ i : Fin n, x i * y i) - ∑ i : Fin n, x i * x i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- For any BPSK vector $\mathbf{x} \in \{-1, +1\}^n$ and $v \ne 0$, the single-codeword
likelihood ratio simplifies to
$\frac{\mathrm{p}(\mathbf{y} \mid \mathbf{x})}{\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})}
= \exp\left(\frac{2 \mathbf{x}^\mathrm{T}\mathbf{y} - n}{2v}\right)$. -/
theorem codewordLR_eq_exp_dotProduct {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    codewordLR x v y = Real.exp ((2 * (x ⬝ᵥ y) - (n : ℝ)) / (2 * (v : ℝ))) := by
  rw [codewordLR_eq_exp_general x hv y, hx.dotProduct_self]

/-- When $v \ne 0$, `codewordLR x v y` is strictly positive. -/
theorem codewordLR_pos {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    0 < codewordLR x v y :=
  div_pos (awgnPDFReal_pos x hv y) (awgnPDFReal_pos (idleInput n) hv y)

/-- For any BPSK vector $\mathbf{x} \in \{-1, +1\}^n$ and $v \ne 0$, the log-likelihood ratio
$\ln \frac{\mathrm{p}(\mathbf{y} \mid \mathbf{x})}{\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})}$
is the affine linear correlation functional
$\frac{2 \mathbf{x}^\mathrm{T}\mathbf{y} - n}{2v}
= \frac{\mathbf{x}^\mathrm{T}\mathbf{y}}{v} - \frac{n}{2v}$. -/
theorem log_codewordLR_eq {n : ℕ} {x : Fin n → ℝ} (hx : IsBPSKVector x)
    {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    Real.log (codewordLR x v y) = (2 * (x ⬝ᵥ y) - (n : ℝ)) / (2 * (v : ℝ)) := by
  rw [codewordLR_eq_exp_dotProduct hx hv y, Real.log_exp]

/-- The **codebook likelihood ratio** (Equation (1))
$(\sum_{m'=1}^M \mathrm{p}(\mathbf{y} \mid \mathbf{x}_{m'})) /
\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})$
governing the Neyman–Pearson detection test. -/
def codebookLR {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  (∑ m' : Fin M, awgnPDFReal (C.codewords m') v y) / awgnPDFReal (idleInput n) v y

/-- Definitional unfolding of `codebookLR`. -/
lemma codebookLR_def {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0) (y : Fin n → ℝ) :
    codebookLR C v y =
      (∑ m' : Fin M, awgnPDFReal (C.codewords m') v y) / awgnPDFReal (idleInput n) v y := by
  rw [codebookLR]

/-- `codebookLR C v y` is the sum of the individual codeword likelihood ratios
$\sum_{m'=1}^M \Lambda(\mathbf{y}; \mathbf{x}_{m'})$. -/
theorem codebookLR_eq_sum_codewordLR {n M : ℕ} (C : BPSKCodebook n M) (v : ℝ≥0)
    (y : Fin n → ℝ) :
    codebookLR C v y = ∑ m' : Fin M, codewordLR (C.codewords m') v y := by
  rw [codebookLR_def, Finset.sum_div]
  rfl

/-- The maximum codeword likelihood
$\max_{m' \in \mathcal{M}} \mathrm{p}(\mathbf{y} \mid \mathbf{x}_{m'})$ across a nonempty codebook
`C : BPSKCodebook n M` (`0 < M`). -/
def maxCodewordPDF {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (y : Fin n → ℝ) : ℝ :=
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  Finset.univ.sup' Finset.univ_nonempty (fun m' : Fin M ↦ awgnPDFReal (C.codewords m') v y)

/-- Definitional unfolding of `maxCodewordPDF`. -/
lemma maxCodewordPDF_def {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (y : Fin n → ℝ) :
    maxCodewordPDF C hM v y =
      have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      Finset.univ.sup' Finset.univ_nonempty
        (fun m' : Fin M ↦ awgnPDFReal (C.codewords m') v y) := by rw [maxCodewordPDF]

/-- The **Weinberger–Merhav optimal JDD decision statistic** (Equation (4))
$(\gamma_a \sum_{m'=1}^M \mathrm{p}(\mathbf{y} \mid \mathbf{x}_{m'})
+ \max_{m' \in \mathcal{M}} \mathrm{p}(\mathbf{y} \mid \mathbf{x}_{m'})) /
\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})$. -/
def optimalJDDStat {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (γa : ℝ) (y : Fin n → ℝ) : ℝ :=
  (γa * (∑ m' : Fin M, awgnPDFReal (C.codewords m') v y) + maxCodewordPDF C hM v y) /
    awgnPDFReal (idleInput n) v y

/-- Definitional unfolding of `optimalJDDStat`. -/
lemma optimalJDDStat_def {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (γa : ℝ) (y : Fin n → ℝ) :
    optimalJDDStat C hM v γa y =
      (γa * (∑ m' : Fin M, awgnPDFReal (C.codewords m') v y) + maxCodewordPDF C hM v y) /
        awgnPDFReal (idleInput n) v y := by rw [optimalJDDStat]

/-- The **decoder-aided detection (DAD) likelihood-ratio statistic** (Equation (5))
$(\max_{m' \in \mathcal{M}} \mathrm{p}(\mathbf{y} \mid \mathbf{x}_{m'})) /
\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})$. -/
def dadLRStat {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (y : Fin n → ℝ) : ℝ :=
  maxCodewordPDF C hM v y / awgnPDFReal (idleInput n) v y

/-- Definitional unfolding of `dadLRStat`. -/
lemma dadLRStat_def {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (y : Fin n → ℝ) :
    dadLRStat C hM v y = maxCodewordPDF C hM v y / awgnPDFReal (idleInput n) v y := by
  rw [dadLRStat]

/-- Setting $\gamma_a = 0$ in the Weinberger–Merhav optimal JDD statistic `optimalJDDStat`
recovers the DAD likelihood-ratio statistic `dadLRStat` exactly. -/
@[simp, grind =]
theorem optimalJDDStat_zero_eq_dadLRStat {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (v : ℝ≥0) (y : Fin n → ℝ) :
    optimalJDDStat C hM v 0 y = dadLRStat C hM v y := by
  simp [optimalJDDStat_def, dadLRStat_def]

/-- Linear decomposition of `optimalJDDStat`:
`optimalJDDStat C hM v γa y = γa * codebookLR C v y + dadLRStat C hM v y`. -/
theorem optimalJDDStat_eq_add {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (v : ℝ≥0)
    (γa : ℝ) (y : Fin n → ℝ) :
    optimalJDDStat C hM v γa y = γa * codebookLR C v y + dadLRStat C hM v y := by
  rw [optimalJDDStat_def, codebookLR_def, dadLRStat_def, add_div, mul_div_assoc]

/-- `dadLRStat C hM v y` equals the maximum of `codewordLR (C.codewords m') v y` over
$m' \in \mathcal{M}$. -/
theorem dadLRStat_eq_sup'_codewordLR {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    dadLRStat C hM v y =
      Finset.univ.sup' Finset.univ_nonempty (fun m' : Fin M ↦ codewordLR (C.codewords m') v y) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hpos : 0 < awgnPDFReal (idleInput n) v y := awgnPDFReal_pos (idleInput n) hv y
  rw [dadLRStat_def, maxCodewordPDF_def]
  refine le_antisymm ?_ ?_
  · rw [div_le_iff₀ hpos, Finset.sup'_le_iff]
    intro m' hm'
    rw [← div_le_iff₀ hpos]
    exact Finset.le_sup' (f := fun m : Fin M ↦ codewordLR (C.codewords m) v y) hm'
  · rw [Finset.sup'_le_iff]
    intro m' hm'
    rw [codewordLR_def]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (f := fun m : Fin M ↦ awgnPDFReal (C.codewords m) v y) hm') hpos.le

/-- The **decoder-aided detection (DAD) maximum-correlation statistic**
$\max_{m' \in \mathcal{M}} \mathbf{x}_{m'}^\mathrm{T}\mathbf{y}$. -/
def dadCorrStat {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (y : Fin n → ℝ) : ℝ :=
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  Finset.univ.sup' Finset.univ_nonempty (fun m' : Fin M ↦ C.codewords m' ⬝ᵥ y)

/-- Definitional unfolding of `dadCorrStat`. -/
lemma dadCorrStat_def {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (y : Fin n → ℝ) :
    dadCorrStat C hM y =
      have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      Finset.univ.sup' Finset.univ_nonempty (fun m' : Fin M ↦ C.codewords m' ⬝ᵥ y) := by
  rw [dadCorrStat]

/-- For every message $m \in \mathcal{M}$, the individual codeword correlation
$\mathbf{x}_m^\mathrm{T}\mathbf{y}$ is bounded above by `dadCorrStat C hM y`. -/
theorem dotProduct_le_dadCorrStat {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (m : Fin M) (y : Fin n → ℝ) :
    C.codewords m ⬝ᵥ y ≤ dadCorrStat C hM y := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [dadCorrStat_def]
  exact Finset.le_sup' (f := fun m' : Fin M ↦ C.codewords m' ⬝ᵥ y) (Finset.mem_univ m)

/-- Exact threshold characterization of `dadCorrStat C hM y < γ`: all codewords satisfy
$\mathbf{x}_{m'}^\mathrm{T}\mathbf{y} < \gamma$. -/
@[simp, grind =]
theorem dadCorrStat_lt_iff {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (y : Fin n → ℝ) (γ : ℝ) :
    dadCorrStat C hM y < γ ↔ ∀ m' : Fin M, C.codewords m' ⬝ᵥ y < γ := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [dadCorrStat_def, Finset.sup'_lt_iff]
  simp

/-- Exact threshold characterization of `γ ≤ dadCorrStat C hM y`: there exists a codeword
$m' \in \mathcal{M}$ with $\gamma \le \mathbf{x}_{m'}^\mathrm{T}\mathbf{y}$. -/
@[simp, grind =]
theorem le_dadCorrStat_iff {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (y : Fin n → ℝ) (γ : ℝ) :
    γ ≤ dadCorrStat C hM y ↔ ∃ m' : Fin M, γ ≤ C.codewords m' ⬝ᵥ y := by
  rw [← not_lt, dadCorrStat_lt_iff, not_forall]
  simp

/-- `dadCorrStat C hM` is measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_dadCorrStat {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) :
    Measurable (dadCorrStat C hM) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have heq : dadCorrStat C hM =
      Finset.univ.sup' Finset.univ_nonempty (fun m' : Fin M ↦ fun y : Fin n → ℝ ↦
        C.codewords m' ⬝ᵥ y) := by
    ext y
    simp [dadCorrStat_def]
  rw [heq]
  refine Finset.measurable_sup' _ fun m' _ ↦ ?_
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

/-- Over the BI-AWGN channel ($v \ne 0$), the DAD likelihood-ratio statistic is an exact
exponential function of the maximum-correlation statistic:
`dadLRStat C hM v y = exp ((2 * dadCorrStat C hM y - n) / (2 * v))`. -/
theorem dadLRStat_eq_exp_dadCorrStat {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    dadLRStat C hM v y = Real.exp ((2 * dadCorrStat C hM y - (n : ℝ)) / (2 * (v : ℝ))) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hv_pos : (0 : ℝ) < 2 * (v : ℝ) := by
    have : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    positivity
  rw [dadLRStat_eq_sup'_codewordLR C hM hv y]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro m' _
    rw [codewordLR_eq_exp_dotProduct (C.isBPSK m') hv y, Real.exp_le_exp,
      div_le_div_iff_of_pos_right hv_pos]
    linarith [dotProduct_le_dadCorrStat C hM m' y]
  · obtain ⟨m₀, _, hm₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m' : Fin M ↦ C.codewords m' ⬝ᵥ y)
    have hcorr : dadCorrStat C hM y = C.codewords m₀ ⬝ᵥ y := hm₀
    rw [hcorr, ← codewordLR_eq_exp_dotProduct (C.isBPSK m₀) hv y]
    exact Finset.le_sup' (f := fun m' : Fin M ↦ codewordLR (C.codewords m') v y)
      (Finset.mem_univ m₀)

/-- **BI-AWGN Equivalence of DAD Likelihood-Ratio and Maximum-Correlation Tests** (Equation
(5)): for $\gamma' = \exp((2\gamma - n) / (2v))$ with $v \ne 0$, the
likelihood-ratio threshold test
$(\max_{m'} \mathrm{p}(\mathbf{y} \mid \mathbf{x}_{m'})) /
\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O}) \ge \gamma'$
holds if and only if the maximum-correlation threshold test
$\max_{m' \in \mathcal{M}} \mathbf{x}_{m'}^\mathrm{T}\mathbf{y} \ge \gamma$ holds. -/
theorem dadLRStat_ge_iff_dadCorrStat_ge {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) (y : Fin n → ℝ) :
    Real.exp ((2 * γ - (n : ℝ)) / (2 * (v : ℝ))) ≤ dadLRStat C hM v y ↔
      γ ≤ dadCorrStat C hM y := by
  have hv_pos : (0 : ℝ) < 2 * (v : ℝ) := by
    have : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    positivity
  rw [dadLRStat_eq_exp_dadCorrStat C hM hv y, Real.exp_le_exp,
    div_le_div_iff_of_pos_right hv_pos]
  constructor <;> intro h <;> linarith

/-- A decoder `dec : (Fin n → ℝ) → Fin M` is a **maximum-correlation (ML) decoder** for BPSK
codebook `C` if for every observation `y` and every message `m : Fin M`,
`C.codewords m ⬝ᵥ y ≤ C.codewords (dec y) ⬝ᵥ y`. -/
def IsMaxCorrDecoder {n M : ℕ} (C : BPSKCodebook n M) (dec : (Fin n → ℝ) → Fin M) : Prop :=
  ∀ (y : Fin n → ℝ) (m : Fin M), C.codewords m ⬝ᵥ y ≤ C.codewords (dec y) ⬝ᵥ y

/-- Definitional unfolding of `IsMaxCorrDecoder`. -/
lemma isMaxCorrDecoder_def {n M : ℕ} (C : BPSKCodebook n M) (dec : (Fin n → ℝ) → Fin M) :
    IsMaxCorrDecoder C dec =
      (∀ (y : Fin n → ℝ) (m : Fin M), C.codewords m ⬝ᵥ y ≤ C.codewords (dec y) ⬝ᵥ y) := by
  rw [IsMaxCorrDecoder]

/-- For any maximum-correlation decoder `dec`, the selected codeword achieves `dadCorrStat`:
`C.codewords (dec y) ⬝ᵥ y = dadCorrStat C hM y`. -/
theorem IsMaxCorrDecoder.dotProduct_eq_dadCorrStat {n M : ℕ} {C : BPSKCodebook n M}
    (hM : 0 < M) {dec : (Fin n → ℝ) → Fin M} (hdec : IsMaxCorrDecoder C dec)
    (y : Fin n → ℝ) :
    C.codewords (dec y) ⬝ᵥ y = dadCorrStat C hM y := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  refine le_antisymm (dotProduct_le_dadCorrStat C hM (dec y) y) ?_
  rw [dadCorrStat_def, Finset.sup'_le_iff]
  intro m' _
  exact hdec y m'

/-- For any maximum-correlation (ML) decoder `dec` over BI-AWGN ($v \ne 0$), the likelihood ratio
of the decoded codeword $\mathbf{x}_{\hat{m}}$ equals the DAD likelihood-ratio statistic
`dadLRStat C hM v y` (the equality in Equation (5)). -/
theorem IsMaxCorrDecoder.codewordLR_eq_dadLRStat {n M : ℕ} {C : BPSKCodebook n M}
    (hM : 0 < M) {v : ℝ≥0} (hv : v ≠ 0) {dec : (Fin n → ℝ) → Fin M}
    (hdec : IsMaxCorrDecoder C dec) (y : Fin n → ℝ) :
    codewordLR (C.codewords (dec y)) v y = dadLRStat C hM v y := by
  rw [codewordLR_eq_exp_dotProduct (C.isBPSK (dec y)) hv y,
    hdec.dotProduct_eq_dadCorrStat hM y, dadLRStat_eq_exp_dadCorrStat C hM hv y]

/-- Over the BI-AWGN channel ($v \ne 0$), a decoder `dec` maximizes the BPSK correlation
$\mathbf{x}_{m'}^\mathrm{T}\mathbf{y}$ if and only if it maximizes the conditional Gaussian PDF
$\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{m'})$. -/
theorem isMaxCorrDecoder_iff_forall_awgnPDFReal_le {n M : ℕ} (C : BPSKCodebook n M)
    {v : ℝ≥0} (hv : v ≠ 0) (dec : (Fin n → ℝ) → Fin M) :
    IsMaxCorrDecoder C dec ↔
      ∀ (y : Fin n → ℝ) (m : Fin M),
        awgnPDFReal (C.codewords m) v y ≤ awgnPDFReal (C.codewords (dec y)) v y := by
  have hv_pos : (0 : ℝ) < 2 * (v : ℝ) := by
    have : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    positivity
  refine ⟨fun h y m ↦ ?_, fun h y m ↦ ?_⟩
  · have hpos := awgnPDFReal_pos (idleInput n) hv y
    rw [← div_le_div_iff_of_pos_right hpos, ← codewordLR_def, ← codewordLR_def,
      codewordLR_eq_exp_dotProduct (C.isBPSK m) hv y,
      codewordLR_eq_exp_dotProduct (C.isBPSK (dec y)) hv y, Real.exp_le_exp,
      div_le_div_iff_of_pos_right hv_pos]
    linarith [h y m]
  · have hpos := awgnPDFReal_pos (idleInput n) hv y
    have hdiv := (div_le_div_iff_of_pos_right hpos).mpr (h y m)
    rw [← codewordLR_def, ← codewordLR_def,
      codewordLR_eq_exp_dotProduct (C.isBPSK m) hv y,
      codewordLR_eq_exp_dotProduct (C.isBPSK (dec y)) hv y, Real.exp_le_exp,
      div_le_div_iff_of_pos_right hv_pos] at hdiv
    linarith

/-- The **decoder-aided detection (DAD) decision rule** at correlation threshold
$\gamma \in \mathbb{R}$, which outputs `some (dec y)` when
$\max_{m' \in \mathcal{M}} \mathbf{x}_{m'}^\mathrm{T}\mathbf{y} \ge \gamma$ and `none` ($\O$) when
$\max_{m' \in \mathcal{M}} \mathbf{x}_{m'}^\mathrm{T}\mathbf{y} < \gamma$. -/
def dadDecisionRule {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (dec : (Fin n → ℝ) → Fin M) (γ : ℝ) : JDDDecisionRule n M :=
  let : DecidablePred (· ∈ {y : Fin n → ℝ | γ ≤ dadCorrStat C hM y}) :=
    fun _ ↦ Classical.propDecidable _
  jddRuleOfPair {y : Fin n → ℝ | γ ≤ dadCorrStat C hM y} dec

/-- Definitional unfolding of `dadDecisionRule`. -/
lemma dadDecisionRule_def {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (dec : (Fin n → ℝ) → Fin M) (γ : ℝ) :
    dadDecisionRule C hM dec γ =
      let : DecidablePred (· ∈ {y : Fin n → ℝ | γ ≤ dadCorrStat C hM y}) :=
        fun _ ↦ Classical.propDecidable _
      jddRuleOfPair {y : Fin n → ℝ | γ ≤ dadCorrStat C hM y} dec := by
  rw [dadDecisionRule]

/-- Pointwise evaluation of `dadDecisionRule`. -/
theorem dadDecisionRule_apply {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (dec : (Fin n → ℝ) → Fin M) (γ : ℝ) (y : Fin n → ℝ) :
    dadDecisionRule C hM dec γ y =
      if γ ≤ dadCorrStat C hM y then some (dec y) else none := by
  classical
  rfl

/-- `dadDecisionRule C hM dec γ y = none` if and only if `dadCorrStat C hM y < γ`. -/
@[simp, grind =]
theorem dadDecisionRule_eq_none_iff {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (dec : (Fin n → ℝ) → Fin M) (γ : ℝ) (y : Fin n → ℝ) :
    dadDecisionRule C hM dec γ y = none ↔ dadCorrStat C hM y < γ := by
  rw [dadDecisionRule_apply]
  split_ifs with h <;> [simp [not_lt.mpr h]; simp [not_le.mp h]]

/-- `dadDecisionRule C hM dec γ y = some m` iff `γ ≤ dadCorrStat C hM y` and `dec y = m`. -/
@[simp, grind =]
theorem dadDecisionRule_eq_some_iff {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (dec : (Fin n → ℝ) → Fin M) (γ : ℝ) (y : Fin n → ℝ) (m : Fin M) :
    dadDecisionRule C hM dec γ y = some m ↔ γ ≤ dadCorrStat C hM y ∧ dec y = m := by
  rw [dadDecisionRule_apply]
  split_ifs with h <;> simp [h]

/-- Wang's **heuristic hybrid preamble and energy detection (HyPED) test statistic** (Equation (7))
$\gamma_a \mathbf{y}_{\mathrm{p}}^\mathrm{T}\mathbf{x}_{\mathrm{p}}
+ \Vert \mathbf{y}_{\mathrm{c}} \Vert$,
combining linear correlation with a known preamble
$\mathbf{x}_{\mathrm{p}} \in \mathbb{R}^{n_{\mathrm{p}}}$ and the Euclidean norm
$\Vert \mathbf{y}_{\mathrm{c}} \Vert = \sqrt{\sum_{i=0}^{n_{\mathrm{c}}-1} y_{\mathrm{c},i}^2}$
of the codeword observation $\mathbf{y}_{\mathrm{c}} \in \mathbb{R}^{n_{\mathrm{c}}}$. -/
def heuristicHyPEDStat {np nc : ℕ} (γa : ℝ) (xp yp : Fin np → ℝ) (yc : Fin nc → ℝ) : ℝ :=
  γa * (yp ⬝ᵥ xp) + √(∑ i : Fin nc, yc i ^ 2)

/-- Definitional unfolding of `heuristicHyPEDStat`. -/
lemma heuristicHyPEDStat_def {np nc : ℕ} (γa : ℝ) (xp yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    heuristicHyPEDStat γa xp yp yc = γa * (yp ⬝ᵥ xp) + √(∑ i : Fin nc, yc i ^ 2) := by
  rw [heuristicHyPEDStat]

/-- Identification of the energy term in `heuristicHyPEDStat` with the canonical `EuclideanSpace`
norm $\Vert \mathbf{y}_{\mathrm{c}} \Vert_2$. -/
theorem heuristicHyPEDStat_eq_euclideanNorm {np nc : ℕ} (γa : ℝ) (xp yp : Fin np → ℝ)
    (yc : Fin nc → ℝ) :
    heuristicHyPEDStat γa xp yp yc =
      γa * (yp ⬝ᵥ xp) + ‖(EuclideanSpace.equiv (Fin nc) ℝ).symm yc‖ := by
  rw [heuristicHyPEDStat_def, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- When the codeword length is $n_{\mathrm{c}} = 0$, `heuristicHyPEDStat` reduces to pure preamble
correlation $\gamma_a \mathbf{y}_{\mathrm{p}}^\mathrm{T}\mathbf{x}_{\mathrm{p}}$. -/
@[simp, grind =]
theorem heuristicHyPEDStat_zero_codeword {np : ℕ} (γa : ℝ) (xp yp : Fin np → ℝ)
    (yc : Fin 0 → ℝ) :
    heuristicHyPEDStat γa xp yp yc = γa * (yp ⬝ᵥ xp) := by
  simp [heuristicHyPEDStat_def]

/-- When $\gamma_a = 0$ (or $n_{\mathrm{p}} = 0$), `heuristicHyPEDStat` reduces to pure energy
detection $\Vert \mathbf{y}_{\mathrm{c}} \Vert$. -/
@[simp, grind =]
theorem heuristicHyPEDStat_zero_weight {np nc : ℕ} (xp yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    heuristicHyPEDStat 0 xp yp yc = √(∑ i : Fin nc, yc i ^ 2) := by
  simp [heuristicHyPEDStat_def]

end Papers.arxiv_2409_01119
