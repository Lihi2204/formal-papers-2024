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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Multiset.FinsetOps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wire-Tap Semantic Communication Model, BLEU, and Secure BLEU (S-BLEU)

This module formalizes Section II of Li et al. (`arXiv:2408.02095v1`): the block-fading wire-tap
semantic communication channel equations, contiguous $n$-gram clipped precision, the BLEU
reliability metric, and the Secure BLEU (S-BLEU) metric measuring semantic information not
intercepted by an eavesdropper.

## Main declarations

- `Papers.arxiv_2408_02095.encodedSymbols`, `Papers.arxiv_2408_02095.wiretapChannelOutput`,
  `Papers.arxiv_2408_02095.decodedSentence`, `Papers.arxiv_2408_02095.endToEndSentence`:
  semantic encoder-channel-decoder pipeline over a block-fading wire-tap channel.
- `Papers.arxiv_2408_02095.ngramsList`, `Papers.arxiv_2408_02095.ngrams`,
  `Papers.arxiv_2408_02095.clippedNGramCount`, `Papers.arxiv_2408_02095.totalNGramCount`,
  `Papers.arxiv_2408_02095.ngramPrecision`: contiguous $n$-gram extraction and clipped $n$-gram
  precision $f_n$.
- `Papers.arxiv_2408_02095.brevityPenaltyLog`, `Papers.arxiv_2408_02095.bleuScore`,
  `Papers.arxiv_2408_02095.log_bleuScore_eq`, `Papers.arxiv_2408_02095.bleuScore_nonneg`,
  `Papers.arxiv_2408_02095.bleuScore_le_one`, `Papers.arxiv_2408_02095.bleuScore_self`:
  BLEU score, logarithmic representation, unit interval bounds, and self-similarity.
- `Papers.arxiv_2408_02095.secureClippedNGramCount`,
  `Papers.arxiv_2408_02095.secureNGramPrecision`, `Papers.arxiv_2408_02095.sBleuScore`,
  `Papers.arxiv_2408_02095.log_sBleuScore_eq`,
  `Papers.arxiv_2408_02095.sBleuScore_le_bleuScore`,
  `Papers.arxiv_2408_02095.sBleuScore_anti_eavesdropper`,
  `Papers.arxiv_2408_02095.sBleuScore_eq_bleuScore_of_nil_eavesdropper`,
  `Papers.arxiv_2408_02095.sBleuScore_eq_zero_of_full_eavesdrop`:
  S-BLEU metric, comparison with BLEU, anti-monotonicity in eavesdropper interception, and
  boundary regimes.
- `Papers.arxiv_2408_02095.example_bleuScore_eq`,
  `Papers.arxiv_2408_02095.example_sBleuScore_eq`: verification of the paper's worked example
  yielding $\mathrm{BLEU} = 3/4$ and $\mathrm{S\text{-}BLEU} = 1/2$.

## Source correspondence

In `manuscript_revised.tex` (`arXiv:2408.02095v1`, Section II):
- Section II-A, Eq. (1): `encodedSymbols`.
- Section II-A, Eq. (2): `wiretapChannelOutput`,
  `wiretapChannelOutput_eq_noise_of_nonpos`, `wiretapChannelOutput_zero_gain`,
  `wiretapChannelOutput_sub_eq`.
- Section II-A, Eq. (3): `decodedSentence`, `endToEndSentence`.
- Section II-B.1, Eqs. (4)–(5): `negPart`,
  `brevityPenaltyLog`, `ngramPrecision`, `bleuScore`, `log_bleuScore_eq`.
- Section II-B.2, Eqs. (6)–(7): `posPart`, `secureNGramPrecision`,
  `sBleuScore`, `log_sBleuScore_eq`.
- Section II-B.2, worked example (line 247): `example_bleuScore_eq`, `example_sBleuScore_eq`.
- Section IV, average SNR definition (line 734): `averageSNR`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2408_02095

/-! ### Wire-Tap Block Fading Channel Model -/

section WiretapChannel

/-- Transmitted complex symbol sequence $\mathbf{x} = T^C(T^S(\mathbf{s}; \bm{\alpha});
\bm{\beta}) \in \mathbb{C}^M$ produced by composing the semantic encoder `tS` and channel
encoder `tC` on a source sentence `s`. -/
def encodedSymbols {W S : Type*} {M : ℕ} (tS : List W → S) (tC : S → (Fin M → ℂ))
    (s : List W) : Fin M → ℂ :=
  tC (tS s)

/-- Definitional unfolding of `encodedSymbols`. -/
lemma encodedSymbols_def {W S : Type*} {M : ℕ} (tS : List W → S) (tC : S → (Fin M → ℂ))
    (s : List W) : encodedSymbols tS tC s = tC (tS s) := rfl

/-- Block-fading wire-tap channel output $\mathbf{y}_\kappa = \sqrt{P} h_\kappa \mathbf{x} +
\mathbf{w}_\kappa \in \mathbb{C}^M$ at receiver $\kappa \in \{B, E\}$ for transmit power
`P : ℝ`, channel coefficient `h : ℂ`, transmitted symbol vector `x`, and noise vector `w`. -/
noncomputable def wiretapChannelOutput {M : ℕ} (P : ℝ) (h : ℂ) (x w : Fin M → ℂ) :
    Fin M → ℂ :=
  fun m ↦ (Real.sqrt P : ℂ) * h * x m + w m

/-- Definitional unfolding of `wiretapChannelOutput`. -/
lemma wiretapChannelOutput_def {M : ℕ} (P : ℝ) (h : ℂ) (x w : Fin M → ℂ) :
    wiretapChannelOutput P h x w = fun m ↦ (Real.sqrt P : ℂ) * h * x m + w m := rfl

/-- Pointwise evaluation of `wiretapChannelOutput`. -/
@[simp] lemma wiretapChannelOutput_apply {M : ℕ} (P : ℝ) (h : ℂ) (x w : Fin M → ℂ)
    (m : Fin M) : wiretapChannelOutput P h x w m = (Real.sqrt P : ℂ) * h * x m + w m := rfl

/-- Receiver recovery $\hat{\mathbf{s}}_\kappa = R_\kappa^S(R_\kappa^C(\mathbf{y}_\kappa;
\bm{\chi}_\kappa); \bm{\delta}_\kappa)$ composing the channel decoder `rC` and semantic
decoder `rS`. -/
def decodedSentence {W S : Type*} {M : ℕ} (rC : (Fin M → ℂ) → S) (rS : S → List W)
    (y : Fin M → ℂ) : List W :=
  rS (rC y)

/-- Definitional unfolding of `decodedSentence`. -/
lemma decodedSentence_def {W S : Type*} {M : ℕ} (rC : (Fin M → ℂ) → S) (rS : S → List W)
    (y : Fin M → ℂ) : decodedSentence rC rS y = rS (rC y) := rfl

/-- End-to-end recovered sentence at receiver $\kappa \in \{B, E\}$ over the wire-tap channel. -/
noncomputable def endToEndSentence {W S₁ S₂ : Type*} {M : ℕ}
    (tS : List W → S₁) (tC : S₁ → (Fin M → ℂ)) (P : ℝ) (h : ℂ) (w : Fin M → ℂ)
    (rC : (Fin M → ℂ) → S₂) (rS : S₂ → List W) (s : List W) : List W :=
  decodedSentence rC rS (wiretapChannelOutput P h (encodedSymbols tS tC s) w)

/-- When transmit power satisfies `P ≤ 0`, the received signal reduces to pure channel noise. -/
theorem wiretapChannelOutput_eq_noise_of_nonpos {M : ℕ} {P : ℝ} (hP : P ≤ 0) (h : ℂ)
    (x w : Fin M → ℂ) : wiretapChannelOutput P h x w = w := by
  ext m
  simp [Real.sqrt_eq_zero_of_nonpos hP]

/-- When the channel coefficient `h` vanishes, the received signal reduces to pure noise. -/
@[simp] theorem wiretapChannelOutput_zero_gain {M : ℕ} (P : ℝ) (x w : Fin M → ℂ) :
    wiretapChannelOutput P 0 x w = w := by
  ext m
  simp

/-- Under common additive noise `w`, the difference of two received signals scales linearly by
$\sqrt{P} h$. -/
theorem wiretapChannelOutput_sub_eq {M : ℕ} (P : ℝ) (h : ℂ) (x₁ x₂ w : Fin M → ℂ) (m : Fin M) :
    wiretapChannelOutput P h x₁ w m - wiretapChannelOutput P h x₂ w m =
      (Real.sqrt P : ℂ) * h * (x₁ m - x₂ m) := by
  simp only [wiretapChannelOutput_apply]
  ring

/-- Average main-channel SNR $\gamma_T = \mu d_B^2 P / \mathcal{N}$ from Section IV. -/
noncomputable def averageSNR (μ dB P noisePower : ℝ) : ℝ :=
  μ * dB ^ 2 * P / noisePower

/-- Definitional unfolding of `averageSNR`. -/
lemma averageSNR_def (μ dB P noisePower : ℝ) :
    averageSNR μ dB P noisePower = μ * dB ^ 2 * P / noisePower := rfl

/-- `averageSNR` is strictly positive when path-loss reference `μ`, distance `dB`, transmit
power `P`, and noise power `noisePower` are positive. -/
theorem averageSNR_pos {μ dB P noisePower : ℝ} (hμ : 0 < μ) (hd : 0 < dB) (hP : 0 < P)
    (hN : 0 < noisePower) : 0 < averageSNR μ dB P noisePower := by
  rw [averageSNR_def]
  positivity

end WiretapChannel

/-! ### Contiguous $n$-Grams, BLEU, and Secure BLEU (S-BLEU) -/

section Metrics

/-- Negative part $[x]^- = \min(x, 0)$ used in the brevity penalty and secrecy objective. -/
def negPart (x : ℝ) : ℝ := min x 0

/-- Definitional unfolding of `negPart`. -/
lemma negPart_def (x : ℝ) : negPart x = min x 0 := rfl

/-- Positive part $[x]^+ = \max(x, 0)$ used in S-BLEU $n$-gram subtraction and secrecy capacity. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max x 0 := rfl

/-- Algebraic duality $[x]^+ = -[-x]^-$. -/
theorem posPart_eq_neg_negPart_neg (x : ℝ) : posPart x = -negPart (-x) := by
  rw [posPart_def, negPart_def]
  rcases le_total x 0 with hx | hx
  · have hx' : 0 ≤ -x := neg_nonneg.mpr hx
    simp [max_eq_right hx, min_eq_right hx']
  · have hx' : -x ≤ 0 := neg_nonpos.mpr hx
    simp [max_eq_left hx, min_eq_left hx']

/-- Ordered list of all contiguous $n$-grams of a sentence `s : List W` for `1 ≤ n ≤ s.length`,
and `[]` when `n = 0` or `s.length < n`. -/
def ngramsList {W : Type*} (n : ℕ) (s : List W) : List (List W) :=
  if 1 ≤ n ∧ n ≤ s.length then
    (List.range (s.length + 1 - n)).map fun i ↦ (s.drop i).take n
  else
    []

/-- Definitional unfolding of `ngramsList`. -/
lemma ngramsList_def {W : Type*} (n : ℕ) (s : List W) :
    ngramsList n s =
      if 1 ≤ n ∧ n ≤ s.length then
        (List.range (s.length + 1 - n)).map fun i ↦ (s.drop i).take n
      else [] := rfl

/-- Multiset of contiguous $n$-grams of `s`, whose multiplicity `Multiset.count g (ngrams n s)`
gives the $n$-gram frequency count $C_g(\mathbf{s})$. -/
def ngrams {W : Type*} (n : ℕ) (s : List W) : Multiset (List W) :=
  ↑(ngramsList n s)

/-- Definitional unfolding of `ngrams`. -/
lemma ngrams_def {W : Type*} (n : ℕ) (s : List W) : ngrams n s = ↑(ngramsList n s) := rfl

/-- When `n = 0`, `ngrams 0 s` is empty. -/
@[simp] lemma ngrams_zero {W : Type*} (s : List W) : ngrams 0 s = 0 := by
  simp [ngrams_def, ngramsList_def]

/-- When `s.length < n`, `ngrams n s` is empty. -/
lemma ngrams_eq_zero_of_length_lt {W : Type*} {n : ℕ} {s : List W} (h : s.length < n) :
    ngrams n s = 0 := by
  have hnot : ¬ (1 ≤ n ∧ n ≤ s.length) := fun h' ↦ Nat.not_le_of_gt h h'.2
  simp [ngrams_def, ngramsList_def, hnot]

/-- Logarithmic brevity penalty $[1 - l_{\mathbf{s}} / l_{\hat{\mathbf{s}}}]^-$ for reference
length `lRef` and candidate length `lCand`. -/
noncomputable def brevityPenaltyLog (lRef lCand : ℕ) : ℝ :=
  negPart (1 - (lRef : ℝ) / (lCand : ℝ))

/-- Definitional unfolding of `brevityPenaltyLog`. -/
lemma brevityPenaltyLog_def (lRef lCand : ℕ) :
    brevityPenaltyLog lRef lCand = negPart (1 - (lRef : ℝ) / (lCand : ℝ)) := rfl

/-- The logarithmic brevity penalty is always nonpositive. -/
theorem brevityPenaltyLog_nonpos (lRef lCand : ℕ) : brevityPenaltyLog lRef lCand ≤ 0 :=
  min_le_right _ 0

/-- When `0 < lCand` and `lRef ≤ lCand`, the brevity penalty exponent vanishes. -/
theorem brevityPenaltyLog_eq_zero_of_le {lRef lCand : ℕ} (hCand : 0 < lCand)
    (hle : lRef ≤ lCand) : brevityPenaltyLog lRef lCand = 0 := by
  rw [brevityPenaltyLog_def, negPart_def]
  have hCandPos : (0 : ℝ) < (lCand : ℝ) := Nat.cast_pos.mpr hCand
  have hdiv : (lRef : ℝ) / (lCand : ℝ) ≤ 1 :=
    (div_le_one hCandPos).mpr (Nat.cast_le.mpr hle)
  exact min_eq_right (by linarith)

/-- The exponential brevity penalty lies in `(0, 1]`. -/
theorem exp_brevityPenaltyLog_pos (lRef lCand : ℕ) :
    0 < Real.exp (brevityPenaltyLog lRef lCand) :=
  Real.exp_pos _

/-- The exponential brevity penalty is at most `1`. -/
theorem exp_brevityPenaltyLog_le_one (lRef lCand : ℕ) :
    Real.exp (brevityPenaltyLog lRef lCand) ≤ 1 :=
  Real.exp_le_one_iff.mpr (brevityPenaltyLog_nonpos lRef lCand)

/-- Numerator $\sum_k \min(C_k(\hat{\mathbf{s}}), C_k(\mathbf{s}))$ of the clipped $n$-gram
precision $f_n$. -/
def clippedNGramCount {W : Type*} [DecidableEq W] (n : ℕ) (sRef sCand : List W) : ℕ :=
  ∑ g ∈ (ngrams n sCand).toFinset, min ((ngrams n sCand).count g) ((ngrams n sRef).count g)

/-- Definitional unfolding of `clippedNGramCount`. -/
lemma clippedNGramCount_def {W : Type*} [DecidableEq W] (n : ℕ) (sRef sCand : List W) :
    clippedNGramCount n sRef sCand =
      ∑ g ∈ (ngrams n sCand).toFinset, min ((ngrams n sCand).count g) ((ngrams n sRef).count g) :=
  rfl

/-- Denominator $\sum_k C_k(\hat{\mathbf{s}})$ of the clipped $n$-gram precision $f_n$. -/
def totalNGramCount {W : Type*} [DecidableEq W] (n : ℕ) (sCand : List W) : ℕ :=
  ∑ g ∈ (ngrams n sCand).toFinset, (ngrams n sCand).count g

/-- Definitional unfolding of `totalNGramCount`. -/
lemma totalNGramCount_def {W : Type*} [DecidableEq W] (n : ℕ) (sCand : List W) :
    totalNGramCount n sCand = ∑ g ∈ (ngrams n sCand).toFinset, (ngrams n sCand).count g := rfl

/-- `totalNGramCount n sCand` equals the cardinality `(ngrams n sCand).card`. -/
lemma totalNGramCount_eq_card {W : Type*} [DecidableEq W] (n : ℕ) (sCand : List W) :
    totalNGramCount n sCand = (ngrams n sCand).card := by
  rw [totalNGramCount_def, Multiset.sum_count_eq_card]
  intro g hg
  exact Multiset.mem_toFinset.mpr hg

/-- `clippedNGramCount n sRef sCand` never exceeds `totalNGramCount n sCand`. -/
theorem clippedNGramCount_le_totalNGramCount {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sCand : List W) : clippedNGramCount n sRef sCand ≤ totalNGramCount n sCand := by
  rw [clippedNGramCount_def, totalNGramCount_def]
  exact Finset.sum_le_sum fun g _ ↦ Nat.min_le_left _ _

/-- Clipped $n$-gram precision
$f_n = \frac{\sum_k \min(C_k(\hat{\mathbf{s}}), C_k(\mathbf{s}))}{\sum_k C_k(\hat{\mathbf{s}})}$
of candidate sentence `sCand` against reference `sRef`. -/
noncomputable def ngramPrecision {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sCand : List W) : ℝ :=
  (clippedNGramCount n sRef sCand : ℝ) / (totalNGramCount n sCand : ℝ)

/-- Definitional unfolding of `ngramPrecision`. -/
lemma ngramPrecision_def {W : Type*} [DecidableEq W] (n : ℕ) (sRef sCand : List W) :
    ngramPrecision n sRef sCand =
      (clippedNGramCount n sRef sCand : ℝ) / (totalNGramCount n sCand : ℝ) := rfl

/-- Clipped $n$-gram precision is nonnegative. -/
theorem ngramPrecision_nonneg {W : Type*} [DecidableEq W] (n : ℕ) (sRef sCand : List W) :
    0 ≤ ngramPrecision n sRef sCand := by
  rw [ngramPrecision_def]
  positivity

/-- Clipped $n$-gram precision is at most `1`. -/
theorem ngramPrecision_le_one {W : Type*} [DecidableEq W] (n : ℕ) (sRef sCand : List W) :
    ngramPrecision n sRef sCand ≤ 1 := by
  rw [ngramPrecision_def]
  by_cases htot : totalNGramCount n sCand = 0
  · simp [htot]
  · have hpos : (0 : ℝ) < (totalNGramCount n sCand : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero htot)
    exact (div_le_one hpos).mpr
      (Nat.cast_le.mpr (clippedNGramCount_le_totalNGramCount n sRef sCand))

/-- When `1 ≤ n ≤ s.length`, the self-precision `ngramPrecision n s s` equals `1`. -/
theorem ngramPrecision_self {W : Type*} [DecidableEq W] {n : ℕ} {s : List W}
    (hn1 : 1 ≤ n) (hns : n ≤ s.length) : ngramPrecision n s s = 1 := by
  rw [ngramPrecision_def, clippedNGramCount_def, totalNGramCount_def]
  have hsum :
      (∑ g ∈ (ngrams n s).toFinset, min ((ngrams n s).count g) ((ngrams n s).count g)) =
        ∑ g ∈ (ngrams n s).toFinset, (ngrams n s).count g :=
    Finset.sum_congr rfl fun g _ ↦ Nat.min_self _
  rw [hsum]
  have hcard : (ngrams n s).card = s.length + 1 - n := by
    simp [ngrams_def, ngramsList_def, hn1, hns]
  have htot : (∑ g ∈ (ngrams n s).toFinset, (ngrams n s).count g) ≠ 0 := by
    rw [← totalNGramCount_def, totalNGramCount_eq_card, hcard]
    omega
  exact div_self (Nat.cast_ne_zero.mpr htot)

/-- BLEU score $\mathrm{BLEU}(\mathbf{s}, \hat{\mathbf{s}}) =
\exp([1 - l_{\mathbf{s}}/l_{\hat{\mathbf{s}}}]^-) \prod_{n=1}^{\mathfrak{N}} f_n^{u_n}$
with maximum $n$-gram order `N` and weights `u : ℕ → ℝ`. -/
noncomputable def bleuScore {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ)
    (sRef sCand : List W) : ℝ :=
  Real.exp (brevityPenaltyLog sRef.length sCand.length) *
    ∏ n ∈ Finset.Icc 1 N, (ngramPrecision n sRef sCand) ^ (u n)

/-- Definitional unfolding of `bleuScore`. -/
lemma bleuScore_def {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ) (sRef sCand : List W) :
    bleuScore N u sRef sCand =
      Real.exp (brevityPenaltyLog sRef.length sCand.length) *
        ∏ n ∈ Finset.Icc 1 N, (ngramPrecision n sRef sCand) ^ (u n) := rfl

/-- Logarithmic BLEU formula $\log \mathrm{BLEU} = [1 - l_{\mathbf{s}}/l_{\hat{\mathbf{s}}}]^- +
\sum_{n=1}^{\mathfrak{N}} u_n \log f_n$ whenever every active precision (`u n ≠ 0`) is positive. -/
theorem log_bleuScore_eq {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ)
    (sRef sCand : List W)
    (hpos : ∀ n ∈ Finset.Icc 1 N, u n ≠ 0 → 0 < ngramPrecision n sRef sCand) :
    Real.log (bleuScore N u sRef sCand) =
      brevityPenaltyLog sRef.length sCand.length +
        ∑ n ∈ Finset.Icc 1 N, u n * Real.log (ngramPrecision n sRef sCand) := by
  have hprod_ne : (∏ n ∈ Finset.Icc 1 N, (ngramPrecision n sRef sCand) ^ (u n)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro n hn
    by_cases hun : u n = 0
    · simp [hun]
    · exact (Real.rpow_pos_of_pos (hpos n hn hun) _).ne'
  rw [bleuScore_def, Real.log_mul (exp_brevityPenaltyLog_pos _ _).ne' hprod_ne, Real.log_exp,
    Real.log_prod fun n hn ↦ by
      by_cases hun : u n = 0
      · simp [hun]
      · exact (Real.rpow_pos_of_pos (hpos n hn hun) _).ne']
  refine congrArg _ (Finset.sum_congr rfl fun n hn ↦ ?_)
  by_cases hun : u n = 0
  · simp [hun]
  · exact Real.log_rpow (hpos n hn hun) _

/-- BLEU score is always nonnegative. -/
theorem bleuScore_nonneg {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ)
    (sRef sCand : List W) : 0 ≤ bleuScore N u sRef sCand := by
  rw [bleuScore_def]
  exact mul_nonneg (exp_brevityPenaltyLog_pos _ _).le
    (Finset.prod_nonneg fun n _ ↦ Real.rpow_nonneg (ngramPrecision_nonneg n sRef sCand) _)

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

/-- For nonnegative $n$-gram weights `0 ≤ u n`, BLEU score is bounded above by `1`. -/
theorem bleuScore_le_one {W : Type*} [DecidableEq W] (N : ℕ) {u : ℕ → ℝ}
    (hu : ∀ n ∈ Finset.Icc 1 N, 0 ≤ u n) (sRef sCand : List W) :
    bleuScore N u sRef sCand ≤ 1 := by
  rw [bleuScore_def]
  have hprod : (∏ n ∈ Finset.Icc 1 N, (ngramPrecision n sRef sCand) ^ (u n)) ≤ 1 := by
    calc
      (∏ n ∈ Finset.Icc 1 N, (ngramPrecision n sRef sCand) ^ (u n))
        ≤ ∏ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
          finset_prod_le_prod_nonneg (Finset.Icc 1 N) _ _
            (fun n _ ↦ Real.rpow_nonneg (ngramPrecision_nonneg n sRef sCand) _)
            (fun n hn ↦ Real.rpow_le_one (ngramPrecision_nonneg n sRef sCand)
              (ngramPrecision_le_one n sRef sCand) (hu n hn))
      _ = 1 := Finset.prod_const_one
  calc
    Real.exp (brevityPenaltyLog sRef.length sCand.length) *
        ∏ n ∈ Finset.Icc 1 N, (ngramPrecision n sRef sCand) ^ (u n)
      ≤ 1 * 1 := mul_le_mul (exp_brevityPenaltyLog_le_one _ _) hprod
        (Finset.prod_nonneg fun n _ ↦ Real.rpow_nonneg (ngramPrecision_nonneg n sRef sCand) _)
        zero_le_one
    _ = 1 := mul_one 1

/-- Self-similarity of BLEU: when `N ≤ s.length`, `bleuScore N u s s = 1`. -/
theorem bleuScore_self {W : Type*} [DecidableEq W] {N : ℕ} (u : ℕ → ℝ) {s : List W}
    (hNs : N ≤ s.length) : bleuScore N u s s = 1 := by
  rw [bleuScore_def]
  have hbp : brevityPenaltyLog s.length s.length = 0 := by
    cases hlen : s.length with
    | zero => simp [brevityPenaltyLog_def, negPart_def]
    | succ m => exact brevityPenaltyLog_eq_zero_of_le (Nat.succ_pos m) le_rfl
  rw [hbp, Real.exp_zero, one_mul]
  refine Finset.prod_eq_one fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  rw [ngramPrecision_self hn.1 (hn.2.trans hNs), Real.one_rpow]

/-- Numerator $\sum_k \min([C_k(\hat{\mathbf{s}}_B) - C_k(\hat{\mathbf{s}}_E)]^+,
C_k(\mathbf{s}))$ of the secure $n$-gram precision $\bar{f}_n$ in S-BLEU. -/
def secureClippedNGramCount {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sBob sEve : List W) : ℕ :=
  ∑ g ∈ (ngrams n sBob).toFinset,
    min ((ngrams n sBob).count g - (ngrams n sEve).count g) ((ngrams n sRef).count g)

/-- Definitional unfolding of `secureClippedNGramCount`. -/
lemma secureClippedNGramCount_def {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sBob sEve : List W) :
    secureClippedNGramCount n sRef sBob sEve =
      ∑ g ∈ (ngrams n sBob).toFinset,
        min ((ngrams n sBob).count g - (ngrams n sEve).count g) ((ngrams n sRef).count g) :=
  rfl

/-- Secure $n$-gram precision
$\bar{f}_n = \frac{\sum_k \min([C_k(\hat{\mathbf{s}}_B) - C_k(\hat{\mathbf{s}}_E)]^+,
C_k(\mathbf{s}))}{\sum_k C_k(\hat{\mathbf{s}}_B)}$
measuring $n$-grams recovered by Bob that were not eavesdropped by Eve. -/
noncomputable def secureNGramPrecision {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sBob sEve : List W) : ℝ :=
  (secureClippedNGramCount n sRef sBob sEve : ℝ) / (totalNGramCount n sBob : ℝ)

/-- Definitional unfolding of `secureNGramPrecision`. -/
lemma secureNGramPrecision_def {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sBob sEve : List W) :
    secureNGramPrecision n sRef sBob sEve =
      (secureClippedNGramCount n sRef sBob sEve : ℝ) / (totalNGramCount n sBob : ℝ) := rfl

/-- Secure $n$-gram precision is nonnegative. -/
theorem secureNGramPrecision_nonneg {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sBob sEve : List W) : 0 ≤ secureNGramPrecision n sRef sBob sEve := by
  rw [secureNGramPrecision_def]
  positivity

/-- Secure $n$-gram precision never exceeds Bob's clipped $n$-gram precision:
$\bar{f}_n(\mathbf{s}, \hat{\mathbf{s}}_B, \hat{\mathbf{s}}_E) \le
f_n(\mathbf{s}, \hat{\mathbf{s}}_B)$. -/
theorem secureNGramPrecision_le_ngramPrecision {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sBob sEve : List W) :
    secureNGramPrecision n sRef sBob sEve ≤ ngramPrecision n sRef sBob := by
  rw [secureNGramPrecision_def, ngramPrecision_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  rw [secureClippedNGramCount_def, clippedNGramCount_def]
  exact Finset.sum_le_sum fun g _ ↦ min_le_min_right _ (Nat.sub_le _ _)

/-- Secure $n$-gram precision is bounded above by `1`. -/
theorem secureNGramPrecision_le_one {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sBob sEve : List W) : secureNGramPrecision n sRef sBob sEve ≤ 1 :=
  (secureNGramPrecision_le_ngramPrecision n sRef sBob sEve).trans
    (ngramPrecision_le_one n sRef sBob)

/-- Secure BLEU (S-BLEU) metric
$\mathrm{S\text{-}BLEU}(\mathbf{s}, \hat{\mathbf{s}}_B, \hat{\mathbf{s}}_E) =
\exp([1 - l_{\mathbf{s}}/l_{\hat{\mathbf{s}}_B}]^-) \prod_{n=1}^N \bar{f}_n^{u_n}$. -/
noncomputable def sBleuScore {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ)
    (sRef sBob sEve : List W) : ℝ :=
  Real.exp (brevityPenaltyLog sRef.length sBob.length) *
    ∏ n ∈ Finset.Icc 1 N, (secureNGramPrecision n sRef sBob sEve) ^ (u n)

/-- Definitional unfolding of `sBleuScore`. -/
lemma sBleuScore_def {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ)
    (sRef sBob sEve : List W) :
    sBleuScore N u sRef sBob sEve =
      Real.exp (brevityPenaltyLog sRef.length sBob.length) *
        ∏ n ∈ Finset.Icc 1 N, (secureNGramPrecision n sRef sBob sEve) ^ (u n) := rfl

/-- Logarithmic S-BLEU formula $\log \mathrm{S\text{-}BLEU} =
[1 - l_{\mathbf{s}}/l_{\hat{\mathbf{s}}_B}]^- + \sum_{n=1}^N u_n \log \bar{f}_n$ whenever
every active secure precision (`u n ≠ 0`) is positive. -/
theorem log_sBleuScore_eq {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ)
    (sRef sBob sEve : List W)
    (hpos : ∀ n ∈ Finset.Icc 1 N, u n ≠ 0 → 0 < secureNGramPrecision n sRef sBob sEve) :
    Real.log (sBleuScore N u sRef sBob sEve) =
      brevityPenaltyLog sRef.length sBob.length +
        ∑ n ∈ Finset.Icc 1 N, u n * Real.log (secureNGramPrecision n sRef sBob sEve) := by
  have hprod_ne :
      (∏ n ∈ Finset.Icc 1 N, (secureNGramPrecision n sRef sBob sEve) ^ (u n)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro n hn
    by_cases hun : u n = 0
    · simp [hun]
    · exact (Real.rpow_pos_of_pos (hpos n hn hun) _).ne'
  rw [sBleuScore_def, Real.log_mul (exp_brevityPenaltyLog_pos _ _).ne' hprod_ne, Real.log_exp,
    Real.log_prod fun n hn ↦ by
      by_cases hun : u n = 0
      · simp [hun]
      · exact (Real.rpow_pos_of_pos (hpos n hn hun) _).ne']
  refine congrArg _ (Finset.sum_congr rfl fun n hn ↦ ?_)
  by_cases hun : u n = 0
  · simp [hun]
  · exact Real.log_rpow (hpos n hn hun) _

/-- S-BLEU is always nonnegative. -/
theorem sBleuScore_nonneg {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ)
    (sRef sBob sEve : List W) : 0 ≤ sBleuScore N u sRef sBob sEve := by
  rw [sBleuScore_def]
  exact mul_nonneg (exp_brevityPenaltyLog_pos _ _).le
    (Finset.prod_nonneg fun n _ ↦ Real.rpow_nonneg (secureNGramPrecision_nonneg n sRef sBob sEve) _)

/-- For nonnegative weights `0 ≤ u n`, S-BLEU never exceeds Bob's BLEU score:
$\mathrm{S\text{-}BLEU}(\mathbf{s}, \hat{\mathbf{s}}_B, \hat{\mathbf{s}}_E) \le
\mathrm{BLEU}(\mathbf{s}, \hat{\mathbf{s}}_B)$. -/
theorem sBleuScore_le_bleuScore {W : Type*} [DecidableEq W] (N : ℕ) {u : ℕ → ℝ}
    (hu : ∀ n ∈ Finset.Icc 1 N, 0 ≤ u n) (sRef sBob sEve : List W) :
    sBleuScore N u sRef sBob sEve ≤ bleuScore N u sRef sBob := by
  rw [sBleuScore_def, bleuScore_def]
  refine mul_le_mul_of_nonneg_left ?_ (exp_brevityPenaltyLog_pos _ _).le
  exact finset_prod_le_prod_nonneg (Finset.Icc 1 N) _ _
    (fun n _ ↦ Real.rpow_nonneg (secureNGramPrecision_nonneg n sRef sBob sEve) _)
    (fun n hn ↦ Real.rpow_le_rpow (secureNGramPrecision_nonneg n sRef sBob sEve)
      (secureNGramPrecision_le_ngramPrecision n sRef sBob sEve) (hu n hn))

/-- For nonnegative weights `0 ≤ u n`, S-BLEU lies in `[0, 1]`. -/
theorem sBleuScore_le_one {W : Type*} [DecidableEq W] (N : ℕ) {u : ℕ → ℝ}
    (hu : ∀ n ∈ Finset.Icc 1 N, 0 ≤ u n) (sRef sBob sEve : List W) :
    sBleuScore N u sRef sBob sEve ≤ 1 :=
  (sBleuScore_le_bleuScore N hu sRef sBob sEve).trans (bleuScore_le_one N hu sRef sBob)

/-- Anti-monotonicity of secure $n$-gram precision with respect to Eve's intercepted $n$-gram
counts: if `C_g(sEve₁) ≤ C_g(sEve₂)` for every $n$-gram `g`, then
`secureNGramPrecision n sRef sBob sEve₂ ≤ secureNGramPrecision n sRef sBob sEve₁`. -/
theorem secureNGramPrecision_anti_eavesdropper {W : Type*} [DecidableEq W] (n : ℕ)
    (sRef sBob sEve₁ sEve₂ : List W)
    (hle : ∀ g, (ngrams n sEve₁).count g ≤ (ngrams n sEve₂).count g) :
    secureNGramPrecision n sRef sBob sEve₂ ≤ secureNGramPrecision n sRef sBob sEve₁ := by
  rw [secureNGramPrecision_def, secureNGramPrecision_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  rw [secureClippedNGramCount_def, secureClippedNGramCount_def]
  exact Finset.sum_le_sum fun g _ ↦ min_le_min_right _ (Nat.sub_le_sub_left (hle g) _)

/-- Anti-monotonicity of S-BLEU with respect to Eve's intercepted $n$-gram counts: more
eavesdropped $n$-grams yield a smaller or equal S-BLEU score. -/
theorem sBleuScore_anti_eavesdropper {W : Type*} [DecidableEq W] (N : ℕ) {u : ℕ → ℝ}
    (hu : ∀ n ∈ Finset.Icc 1 N, 0 ≤ u n) (sRef sBob sEve₁ sEve₂ : List W)
    (hle : ∀ n ∈ Finset.Icc 1 N, ∀ g, (ngrams n sEve₁).count g ≤ (ngrams n sEve₂).count g) :
    sBleuScore N u sRef sBob sEve₂ ≤ sBleuScore N u sRef sBob sEve₁ := by
  rw [sBleuScore_def, sBleuScore_def]
  refine mul_le_mul_of_nonneg_left ?_ (exp_brevityPenaltyLog_pos _ _).le
  exact finset_prod_le_prod_nonneg (Finset.Icc 1 N) _ _
    (fun n _ ↦ Real.rpow_nonneg (secureNGramPrecision_nonneg n sRef sBob sEve₂) _)
    (fun n hn ↦ Real.rpow_le_rpow (secureNGramPrecision_nonneg n sRef sBob sEve₂)
      (secureNGramPrecision_anti_eavesdropper n sRef sBob sEve₁ sEve₂ (hle n hn)) (hu n hn))

/-- Zero-eavesdropping recovery: if Eve intercepts zero $n$-grams (`sEve = []`), then S-BLEU
coincides identically with Bob's BLEU score. -/
theorem sBleuScore_eq_bleuScore_of_nil_eavesdropper {W : Type*} [DecidableEq W] (N : ℕ)
    (u : ℕ → ℝ) (sRef sBob : List W) :
    sBleuScore N u sRef sBob [] = bleuScore N u sRef sBob := by
  have hprec : ∀ n, secureNGramPrecision n sRef sBob [] = ngramPrecision n sRef sBob := by
    intro n
    rw [secureNGramPrecision_def, ngramPrecision_def, secureClippedNGramCount_def,
      clippedNGramCount_def]
    have hnil : ngrams n ([] : List W) = 0 := by
      cases n with
      | zero => simp
      | succ m => simp [ngrams_def, ngramsList_def]
    simp [hnil]
  simp_rw [sBleuScore_def, bleuScore_def, hprec]

/-- Full-eavesdropping collapse: if for some `n₀ ∈ [1, N]` with positive weight `0 < u n₀`, Eve
intercepts at least Bob's multiplicity on every $n_0$-gram, then `sBleuScore = 0`. -/
theorem sBleuScore_eq_zero_of_full_eavesdrop {W : Type*} [DecidableEq W] (N : ℕ) (u : ℕ → ℝ)
    (sRef sBob sEve : List W) {n₀ : ℕ} (hn₀ : n₀ ∈ Finset.Icc 1 N) (hu₀ : 0 < u n₀)
    (hcov : ∀ g ∈ (ngrams n₀ sBob).toFinset, (ngrams n₀ sBob).count g ≤ (ngrams n₀ sEve).count g) :
    sBleuScore N u sRef sBob sEve = 0 := by
  have hzero : secureNGramPrecision n₀ sRef sBob sEve = 0 := by
    rw [secureNGramPrecision_def, secureClippedNGramCount_def]
    have hsum :
        (∑ g ∈ (ngrams n₀ sBob).toFinset,
          min ((ngrams n₀ sBob).count g - (ngrams n₀ sEve).count g)
            ((ngrams n₀ sRef).count g)) = 0 :=
      Finset.sum_eq_zero fun g hg ↦ by
        rw [Nat.sub_eq_zero_of_le (hcov g hg), Nat.zero_min]
    simp [hsum]
  rw [sBleuScore_def]
  have hprod : (∏ n ∈ Finset.Icc 1 N, (secureNGramPrecision n sRef sBob sEve) ^ (u n)) = 0 :=
    Finset.prod_eq_zero hn₀ (by rw [hzero, Real.zero_rpow hu₀.ne'])
  rw [hprod, mul_zero]

/-! ### Worked Example from Section II-B.2 -/

/-- Standard $1$-gram weight schedule `u 1 = 1` and `u n = 0` for `n ≠ 1` used in the worked
example and simulations. -/
def unigramWeights (n : ℕ) : ℝ := if n = 1 then 1 else 0

/-- Verification of the worked example in Section II-B.2 (line 247): when Alice sends
`"weather is good today"` and Bob receives `"weather is nice today"`, the $1$-gram BLEU score
equals `3 / 4`. -/
theorem example_bleuScore_eq :
    bleuScore 1 unigramWeights
      ["weather", "is", "good", "today"]
      ["weather", "is", "nice", "today"] = 3 / 4 := by
  have hbp : brevityPenaltyLog 4 4 = 0 :=
    brevityPenaltyLog_eq_zero_of_le (by omega) le_rfl
  have hprec :
      ngramPrecision 1
        ["weather", "is", "good", "today"]
        ["weather", "is", "nice", "today"] = 3 / 4 := by
    rw [ngramPrecision_def]
    have hclip :
        clippedNGramCount 1
          ["weather", "is", "good", "today"]
          ["weather", "is", "nice", "today"] = 3 := by
      decide
    have htot :
        totalNGramCount 1 ["weather", "is", "nice", "today"] = 4 := by
      decide
    rw [hclip, htot]
    norm_num
  rw [bleuScore_def]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
  rw [hbp, Real.exp_zero, one_mul, Finset.Icc_self, Finset.prod_singleton,
    unigramWeights, ite_eq_left (by simp), Real.rpow_one, hprec]

/-- Verification of the worked example in Section II-B.2 (line 247): when Alice sends
`"weather is good today"`, Bob receives `"weather is nice today"`, and Eve eavesdrops
`"weather good"`, the $1$-gram S-BLEU score equals `1 / 2`. -/
theorem example_sBleuScore_eq :
    sBleuScore 1 unigramWeights
      ["weather", "is", "good", "today"]
      ["weather", "is", "nice", "today"]
      ["weather", "good"] = 1 / 2 := by
  have hbp : brevityPenaltyLog 4 4 = 0 :=
    brevityPenaltyLog_eq_zero_of_le (by omega) le_rfl
  have hprec :
      secureNGramPrecision 1
        ["weather", "is", "good", "today"]
        ["weather", "is", "nice", "today"]
        ["weather", "good"] = 1 / 2 := by
    rw [secureNGramPrecision_def]
    have hclip :
        secureClippedNGramCount 1
          ["weather", "is", "good", "today"]
          ["weather", "is", "nice", "today"]
          ["weather", "good"] = 2 := by
      decide
    have htot :
        totalNGramCount 1 ["weather", "is", "nice", "today"] = 4 := by
      decide
    rw [hclip, htot]
    norm_num
  rw [sBleuScore_def]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
  rw [hbp, Real.exp_zero, one_mul, Finset.Icc_self, Finset.prod_singleton,
    unigramWeights, ite_eq_left (by simp), Real.rpow_one, hprec]

end Metrics

end Papers.arxiv_2408_02095
