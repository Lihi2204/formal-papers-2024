module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Obermüller, Jannis Clausius, Marvin
   Geiselhart, Stephan ten Brink, "Bounds for Joint Detection and Decoding on the Binary-Input
   AWGN Channel", arXiv:2409.01119 (v1), https://arxiv.org/abs/2409.01119v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01119.DAD

/-!
# Hybrid Preamble-Energy Detection (HyPED) and Neyman–Pearson Optimality

This module formalizes Section III.C (Preamble-Energy Detection) of Simon Obermüller, Jannis
Clausius, Marvin Geiselhart (Rübenacke), and Stephan ten Brink, *Bounds for Joint Detection and
Decoding on the Binary-Input AWGN Channel* (`arXiv:2409.01119v1`):

1. **Preamble-codeword frame splitting and product likelihood decomposition**:
   frame projections `preamblePart` and `codewordPart`, frame concatenation `joinFrame`,
   multiplicative decomposition of the AWGN conditional density `awgnPDFReal_joinFrame` and
   single-codeword likelihood ratio `codewordLR_joinFrame`, preamble-prefixed codebooks
   `prependPreamble` with the multiplicative and logarithmic DAD factorization
   (`dadLRStat_prependPreamble`, `log_dadLRStat_prependPreamble`), and the coordinatewise and total
   preamble log-likelihood ratio (`preambleSymbolLLR`, `preambleLLR`) for the all-ones preamble
   `onesPreamble`.
2. **i.i.d. BPSK payload energy detection and HyPED log-likelihood ratio**:
   single-symbol BPSK mixture density `iidSymbolMixturePDF`, likelihood ratio `iidSymbolLR`, and
   log-likelihood ratio `iidSymbolLLR` with prior $\mathrm{Pr}\{x_{\mathrm{c},i} = +1\} = p$,
   exact derivation of the skewed-prior and symmetric-prior ($p = 1 / 2$) HyPED log-likelihood
   ratios `skewedHyPEDLLR` and `hypedLLR`, symmetry and nonnegativity properties of the hyperbolic
   cosine payload contribution $\ln \cosh(y_{\mathrm{c},i} / \sigma^2)$, and the HyPED JDD decision
   rule `hypedDecisionRule` with its false alarm, missed detection, and inclusive error rate
   expressions.
3. **Neyman–Pearson optimality of HyPED and inclusive error rate sandwich bounds**:
   mixture expansion `skewedHyPEDPDF_eq_sum_awgnPDFReal` over all $2^{n_{\mathrm{c}}}$ BPSK
   payloads, Neyman–Pearson optimality `neymanPearson_skewedHyPEDLLR_ge` under arbitrary i.i.d.
   symbol prior $p \in [0, 1]$, exact identification `codebookLR_fullBPSK_eq_exp_hypedLLR` of the
   symmetric ($p = 1 / 2$) HyPED LLR with the codebook likelihood ratio of the full BPSK payload
   codebook, Neyman–Pearson optimality `neymanPearson_hypedDecisionRule` of `hypedDecisionRule`,
   dominance over pure preamble-based detection `neymanPearson_hypedDecisionRule_le_preamble`,
   and specialization of the Equation (12) sandwich bound
   $\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}\} \le P_{\mathrm{IE}} \le P_{\mathrm{MD}} +
   P_{\mathrm{CW}}$ to HyPED and DAD rules.

## Main declarations

- `Papers.arxiv_2409_01119.preamblePart`, `Papers.arxiv_2409_01119.codewordPart`,
  `Papers.arxiv_2409_01119.joinFrame`, `Papers.arxiv_2409_01119.prependPreamble`
- `Papers.arxiv_2409_01119.awgnPDFReal_joinFrame`,
  `Papers.arxiv_2409_01119.codewordLR_joinFrame`,
  `Papers.arxiv_2409_01119.dadLRStat_prependPreamble`,
  `Papers.arxiv_2409_01119.log_dadLRStat_prependPreamble`
- `Papers.arxiv_2409_01119.onesPreamble`, `Papers.arxiv_2409_01119.preambleSymbolLLR`,
  `Papers.arxiv_2409_01119.preambleLLR`, `Papers.arxiv_2409_01119.log_codewordLR_onesPreamble`
- `Papers.arxiv_2409_01119.iidSymbolMixturePDF`, `Papers.arxiv_2409_01119.iidSymbolLR`,
  `Papers.arxiv_2409_01119.iidSymbolLLR`, `Papers.arxiv_2409_01119.skewedHyPEDLLR`,
  `Papers.arxiv_2409_01119.hypedLLR`, `Papers.arxiv_2409_01119.hypedDecisionRule`
- `Papers.arxiv_2409_01119.skewedHyPEDPDF`,
  `Papers.arxiv_2409_01119.neymanPearson_skewedHyPEDLLR_ge`,
  `Papers.arxiv_2409_01119.binaryIndexedCodebook`,
  `Papers.arxiv_2409_01119.codebookLR_fullBPSK_eq_exp_hypedLLR`,
  `Papers.arxiv_2409_01119.neymanPearson_hypedDecisionRule`,
  `Papers.arxiv_2409_01119.neymanPearson_hypedDecisionRule_le_preamble`
- `Papers.arxiv_2409_01119.inclusiveErrorRate_hypedDecisionRule_sandwich`,
  `Papers.arxiv_2409_01119.inclusiveErrorRate_dadDecisionRule_sandwich`

## Source correspondence

- Section II.C & Section III.C, Preamble-Codeword Splitting and DAD Factorization
  (`main.tex`, lines 254–265, 438–475):
  `preamblePart`, `codewordPart`, `joinFrame`, `prependPreamble`, `awgnPDFReal_joinFrame`,
  `codewordLR_joinFrame`, `dadLRStat_prependPreamble`, `log_dadLRStat_prependPreamble`,
  `onesPreamble`, `preambleSymbolLLR`, `preambleLLR`, `log_codewordLR_onesPreamble`,
  `preambleLLR_eq_sum_sub`.
- Section III.C, i.i.d. BPSK Payload Energy Detection and HyPED Decision Rule
  (`main.tex`, lines 475–497, 504–510):
  `iidSymbolMixturePDF`, `iidSymbolLR`, `iidSymbolLLR`, `iidSymbolLR_eq_exp`,
  `log_iidSymbolLR_eq_iidSymbolLLR`, `skewedHyPEDLLR`,
  `skewedHyPEDLLR_eq_preambleLLR_add_sum_iidSymbolLLR`, `hypedLLR`, `skewedHyPEDLLR_half`,
  `one_le_cosh`, `log_cosh_nonneg`, `preambleLLR_sub_le_hypedLLR`, `hypedDecisionRule`,
  `falseAlarmRate_hypedDecisionRule`, `missedDetectionRate_hypedDecisionRule`,
  `inclusiveErrorRate_hypedDecisionRule`, `skewedHyPEDPDF`,
  `neymanPearson_skewedHyPEDLLR_ge`, `codebookLR_fullBPSK_eq_exp_hypedLLR`,
  `neymanPearson_hypedDecisionRule`, `neymanPearson_hypedDecisionRule_le_preamble`.
- Section III.C, Two-Sided Inclusive Error Rate Bound
  (`main.tex`, lines 498–502, Eq. (12) `\label{eq:pie_bound_lower_upper}`):
  `inclusiveErrorRate_hypedDecisionRule_sandwich`,
  `inclusiveErrorRate_dadDecisionRule_sandwich`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2409_01119

/-! ### 1. Preamble-codeword frame splitting and product likelihood decomposition -/

/-- Projection of a length-$(n_{\mathrm{p}} + n_{\mathrm{c}})$ frame $\mathbf{y}$ onto its preamble
part $\mathbf{y}_{\mathrm{p}} \in \mathbb{R}^{n_{\mathrm{p}}}$ (the first $n_{\mathrm{p}}$
coordinates). -/
def preamblePart {np nc : ℕ} (y : Fin (np + nc) → ℝ) : Fin np → ℝ :=
  fun i ↦ y (Fin.castAdd nc i)

/-- Definitional unfolding of `preamblePart`. -/
lemma preamblePart_def {np nc : ℕ} (y : Fin (np + nc) → ℝ) :
    preamblePart y = fun i ↦ y (Fin.castAdd nc i) := by rfl

/-- Coordinate evaluation of `preamblePart`. -/
@[simp, grind =]
theorem preamblePart_apply {np nc : ℕ} (y : Fin (np + nc) → ℝ) (i : Fin np) :
    preamblePart y i = y (Fin.castAdd nc i) := by rfl

/-- Projection of a length-$(n_{\mathrm{p}} + n_{\mathrm{c}})$ frame $\mathbf{y}$ onto its codeword
part $\mathbf{y}_{\mathrm{c}} \in \mathbb{R}^{n_{\mathrm{c}}}$ (the last $n_{\mathrm{c}}$
coordinates). -/
def codewordPart {np nc : ℕ} (y : Fin (np + nc) → ℝ) : Fin nc → ℝ :=
  fun i ↦ y (Fin.natAdd np i)

/-- Definitional unfolding of `codewordPart`. -/
lemma codewordPart_def {np nc : ℕ} (y : Fin (np + nc) → ℝ) :
    codewordPart y = fun i ↦ y (Fin.natAdd np i) := by rfl

/-- Coordinate evaluation of `codewordPart`. -/
@[simp, grind =]
theorem codewordPart_apply {np nc : ℕ} (y : Fin (np + nc) → ℝ) (i : Fin nc) :
    codewordPart y i = y (Fin.natAdd np i) := by rfl

/-- Concatenation of a preamble vector $\mathbf{x}_{\mathrm{p}} \in \mathbb{R}^{n_{\mathrm{p}}}$
and a codeword vector $\mathbf{x}_{\mathrm{c}} \in \mathbb{R}^{n_{\mathrm{c}}}$ into a full frame
$\mathbf{x} \in \mathbb{R}^{n_{\mathrm{p}} + n_{\mathrm{c}}}$. -/
def joinFrame {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) : Fin (np + nc) → ℝ :=
  Fin.append xp xc

/-- Definitional unfolding of `joinFrame`. -/
lemma joinFrame_def {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) :
    joinFrame xp xc = Fin.append xp xc := by rw [joinFrame]

/-- Evaluating `joinFrame xp xc` on a preamble index `Fin.castAdd nc i` returns `xp i`. -/
@[simp, grind =]
theorem joinFrame_castAdd {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) (i : Fin np) :
    joinFrame xp xc (Fin.castAdd nc i) = xp i := by
  simp [joinFrame_def]

/-- Evaluating `joinFrame xp xc` on a codeword index `Fin.natAdd np i` returns `xc i`. -/
@[simp, grind =]
theorem joinFrame_natAdd {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) (i : Fin nc) :
    joinFrame xp xc (Fin.natAdd np i) = xc i := by
  simp [joinFrame_def]

/-- Projecting `joinFrame xp xc` onto the preamble part recovers `xp`. -/
@[simp, grind =]
theorem preamblePart_joinFrame {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) :
    preamblePart (joinFrame xp xc) = xp := by
  ext i
  simp

/-- Projecting `joinFrame xp xc` onto the codeword part recovers `xc`. -/
@[simp, grind =]
theorem codewordPart_joinFrame {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) :
    codewordPart (joinFrame xp xc) = xc := by
  ext i
  simp

/-- Rejoining the preamble and codeword parts of any frame `y : Fin (np + nc) → ℝ` recovers `y`. -/
@[simp, grind =]
theorem joinFrame_preamblePart_codewordPart {np nc : ℕ} (y : Fin (np + nc) → ℝ) :
    joinFrame (preamblePart y) (codewordPart y) = y := by
  ext i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i
  · simp
  · simp

/-- `preamblePart` is measurable on `Fin (np + nc) → ℝ`. -/
@[fun_prop]
theorem measurable_preamblePart {np nc : ℕ} :
    Measurable (preamblePart (np := np) (nc := nc)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd nc i)

/-- `codewordPart` is measurable on `Fin (np + nc) → ℝ`. -/
@[fun_prop]
theorem measurable_codewordPart {np nc : ℕ} :
    Measurable (codewordPart (np := np) (nc := nc)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.natAdd np i)

/-- A concatenated frame `joinFrame xp xc` is a BPSK vector if and only if both `xp` and `xc` are
BPSK vectors. -/
@[grind =]
theorem isBPSKVector_joinFrame {np nc : ℕ} {xp : Fin np → ℝ} {xc : Fin nc → ℝ} :
    IsBPSKVector (joinFrame xp xc) ↔ IsBPSKVector xp ∧ IsBPSKVector xc := by
  simp only [isBPSKVector_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hp, hc⟩ i ↦ ?_⟩
  · simpa using h (Fin.castAdd nc i)
  · simpa using h (Fin.natAdd np i)
  · refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i
    · simpa using hp i₀
    · simpa using hc i₁

/-- The idle input of length `np + nc` is the concatenation of the idle inputs of lengths `np` and
`nc`. -/
@[simp, grind =]
theorem idleInput_add_eq_joinFrame (np nc : ℕ) :
    idleInput (np + nc) = joinFrame (idleInput np) (idleInput nc) := by
  ext i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i <;> simp

/-- Dot product decomposition across the preamble-codeword split:
`(joinFrame xp xc) ⬝ᵥ y = (xp ⬝ᵥ preamblePart y) + (xc ⬝ᵥ codewordPart y)`. -/
theorem dotProduct_joinFrame {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ)
    (y : Fin (np + nc) → ℝ) :
    joinFrame xp xc ⬝ᵥ y = (xp ⬝ᵥ preamblePart y) + (xc ⬝ᵥ codewordPart y) := by
  simp only [dotProduct]
  rw [Fin.sum_univ_add]
  simp

/-- Multiplicative decomposition of the AWGN conditional density across the preamble-codeword
frame split:
$\mathrm{p}(\mathbf{y} \mid [\mathbf{x}_{\mathrm{p}}, \mathbf{x}_{\mathrm{c}}]) =
\mathrm{p}(\mathbf{y}_{\mathrm{p}} \mid \mathbf{x}_{\mathrm{p}}) \cdot
\mathrm{p}(\mathbf{y}_{\mathrm{c}} \mid \mathbf{x}_{\mathrm{c}})$. -/
theorem awgnPDFReal_joinFrame {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) (v : ℝ≥0)
    (y : Fin (np + nc) → ℝ) :
    awgnPDFReal (joinFrame xp xc) v y =
      awgnPDFReal xp v (preamblePart y) * awgnPDFReal xc v (codewordPart y) := by
  simp only [awgnPDFReal_def]
  rw [Fin.prod_univ_add]
  simp

/-- Multiplicative decomposition of the single-codeword likelihood ratio across the
preamble-codeword frame split:
$\Lambda(\mathbf{y}; [\mathbf{x}_{\mathrm{p}}, \mathbf{x}_{\mathrm{c}}]) =
\Lambda(\mathbf{y}_{\mathrm{p}}; \mathbf{x}_{\mathrm{p}}) \cdot
\Lambda(\mathbf{y}_{\mathrm{c}}; \mathbf{x}_{\mathrm{c}})$. -/
theorem codewordLR_joinFrame {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) (v : ℝ≥0)
    (y : Fin (np + nc) → ℝ) :
    codewordLR (joinFrame xp xc) v y =
      codewordLR xp v (preamblePart y) * codewordLR xc v (codewordPart y) := by
  rw [codewordLR_def, codewordLR_def, codewordLR_def, idleInput_add_eq_joinFrame,
    awgnPDFReal_joinFrame, awgnPDFReal_joinFrame, mul_div_mul_comm]

/-- Prepend a known BPSK preamble $\mathbf{x}_{\mathrm{p}} \in \{-1, +1\}^{n_{\mathrm{p}}}$ to every
codeword of a payload codebook `C : BPSKCodebook nc M`, producing a framed codebook of total
blocklength $n_{\mathrm{p}} + n_{\mathrm{c}}$. -/
def prependPreamble {np nc M : ℕ} (xp : Fin np → ℝ) (hxp : IsBPSKVector xp)
    (C : BPSKCodebook nc M) : BPSKCodebook (np + nc) M where
  codewords m := joinFrame xp (C.codewords m)
  isBPSK m := isBPSKVector_joinFrame.mpr ⟨hxp, C.isBPSK m⟩

/-- Codeword lookup in `prependPreamble xp hxp C`. -/
@[simp, grind =]
theorem prependPreamble_codewords {np nc M : ℕ} (xp : Fin np → ℝ) (hxp : IsBPSKVector xp)
    (C : BPSKCodebook nc M) (m : Fin M) :
    (prependPreamble xp hxp C).codewords m = joinFrame xp (C.codewords m) := by
  rw [prependPreamble]

/-- The preamble part of any codeword in `prependPreamble xp hxp C` is `xp`. -/
@[grind =]
theorem preamblePart_prependPreamble_codewords {np nc M : ℕ} (xp : Fin np → ℝ)
    (hxp : IsBPSKVector xp) (C : BPSKCodebook nc M) (m : Fin M) :
    preamblePart ((prependPreamble xp hxp C).codewords m) = xp := by
  simp

/-- The codeword part of the $m$-th codeword in `prependPreamble xp hxp C` is `C.codewords m`. -/
@[grind =]
theorem codewordPart_prependPreamble_codewords {np nc M : ℕ} (xp : Fin np → ℝ)
    (hxp : IsBPSKVector xp) (C : BPSKCodebook nc M) (m : Fin M) :
    codewordPart ((prependPreamble xp hxp C).codewords m) = C.codewords m := by
  simp

/-- Additive decomposition of the DAD maximum-correlation statistic for a preamble-prefixed
codebook:
$\max_{m'} [\mathbf{x}_{\mathrm{p}}, \mathbf{x}_{\mathrm{c},m'}]^\mathrm{T}\mathbf{y} =
\mathbf{x}_{\mathrm{p}}^\mathrm{T}\mathbf{y}_{\mathrm{p}} +
\max_{m'} \mathbf{x}_{\mathrm{c},m'}^\mathrm{T}\mathbf{y}_{\mathrm{c}}$. -/
theorem dadCorrStat_prependPreamble {np nc M : ℕ} (xp : Fin np → ℝ) (hxp : IsBPSKVector xp)
    (C : BPSKCodebook nc M) (hM : 0 < M) (y : Fin (np + nc) → ℝ) :
    dadCorrStat (prependPreamble xp hxp C) hM y =
      (xp ⬝ᵥ preamblePart y) + dadCorrStat C hM (codewordPart y) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  refine le_antisymm ?_ ?_
  · rw [dadCorrStat_def, Finset.sup'_le_iff]
    intro m' _
    rw [prependPreamble_codewords, dotProduct_joinFrame]
    exact add_le_add_right (dotProduct_le_dadCorrStat C hM m' (codewordPart y)) _
  · obtain ⟨m₀, _, hm₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun m' : Fin M ↦ C.codewords m' ⬝ᵥ codewordPart y)
    have hcorr : dadCorrStat C hM (codewordPart y) = C.codewords m₀ ⬝ᵥ codewordPart y := by
      rw [dadCorrStat_def]
      exact hm₀
    rw [hcorr, ← dotProduct_joinFrame, ← prependPreamble_codewords xp hxp C m₀]
    exact dotProduct_le_dadCorrStat (prependPreamble xp hxp C) hM m₀ y

/-- Multiplicative factorization of the DAD likelihood-ratio statistic across a known preamble and
coded payload:
$\frac{\max_{m'} \mathrm{p}(\mathbf{y} \mid [\mathbf{x}_{\mathrm{p}}, \mathbf{x}_{\mathrm{c},m'}])}
{\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})} =
\frac{\mathrm{p}(\mathbf{y}_{\mathrm{p}} \mid \mathbf{x}_{\mathrm{p}})}
{\mathrm{p}(\mathbf{y}_{\mathrm{p}} \mid \mathbf{x}_{\O})} \cdot
\frac{\max_{m'} \mathrm{p}(\mathbf{y}_{\mathrm{c}} \mid \mathbf{x}_{\mathrm{c},m'})}
{\mathrm{p}(\mathbf{y}_{\mathrm{c}} \mid \mathbf{x}_{\O})}$. -/
theorem dadLRStat_prependPreamble {np nc M : ℕ} (xp : Fin np → ℝ) (hxp : IsBPSKVector xp)
    (C : BPSKCodebook nc M) (hM : 0 < M) (v : ℝ≥0) (y : Fin (np + nc) → ℝ) :
    dadLRStat (prependPreamble xp hxp C) hM v y =
      codewordLR xp v (preamblePart y) * dadLRStat C hM v (codewordPart y) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hpdf : maxCodewordPDF (prependPreamble xp hxp C) hM v y =
      awgnPDFReal xp v (preamblePart y) * maxCodewordPDF C hM v (codewordPart y) := by
    rw [maxCodewordPDF_def, maxCodewordPDF_def]
    have hnonneg : 0 ≤ awgnPDFReal xp v (preamblePart y) :=
      awgnPDFReal_nonneg xp v (preamblePart y)
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro m' hm'
      rw [prependPreamble_codewords, awgnPDFReal_joinFrame]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun m : Fin M ↦ awgnPDFReal (C.codewords m) v (codewordPart y)) hm')
        hnonneg
    · obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun m' : Fin M ↦ awgnPDFReal (C.codewords m') v (codewordPart y))
      rw [hsup, ← awgnPDFReal_joinFrame, ← prependPreamble_codewords xp hxp C m₀]
      exact Finset.le_sup'
        (f := fun m : Fin M ↦ awgnPDFReal ((prependPreamble xp hxp C).codewords m) v y) hm₀
  rw [dadLRStat_def, dadLRStat_def, codewordLR_def, hpdf, idleInput_add_eq_joinFrame,
    awgnPDFReal_joinFrame, mul_div_mul_comm]

/-- When $v \ne 0$, `dadLRStat C hM v y` is strictly positive. -/
theorem dadLRStat_pos {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) {v : ℝ≥0} (hv : v ≠ 0)
    (y : Fin n → ℝ) :
    0 < dadLRStat C hM v y := by
  rw [dadLRStat_eq_exp_dadCorrStat C hM hv y]
  exact Real.exp_pos _

/-- Logarithmic (LLR) decomposition of the DAD statistic across the preamble and codeword parts
when $v \ne 0$:
$\ln \mathrm{dadLRStat}([\mathbf{x}_{\mathrm{p}}, \mathcal{C}], \mathbf{y}) =
\ln \Lambda(\mathbf{y}_{\mathrm{p}}; \mathbf{x}_{\mathrm{p}}) +
\ln \mathrm{dadLRStat}(\mathcal{C}, \mathbf{y}_{\mathrm{c}})$. -/
theorem log_dadLRStat_prependPreamble {np nc M : ℕ} (xp : Fin np → ℝ) (hxp : IsBPSKVector xp)
    (C : BPSKCodebook nc M) (hM : 0 < M) {v : ℝ≥0} (hv : v ≠ 0) (y : Fin (np + nc) → ℝ) :
    Real.log (dadLRStat (prependPreamble xp hxp C) hM v y) =
      Real.log (codewordLR xp v (preamblePart y)) +
        Real.log (dadLRStat C hM v (codewordPart y)) := by
  rw [dadLRStat_prependPreamble,
    Real.log_mul (codewordLR_pos xp hv (preamblePart y)).ne'
      (dadLRStat_pos C hM hv (codewordPart y)).ne']

/-- The canonical all-ones BPSK preamble $\mathbf{x}_{\mathrm{p}} = \mathbf{1} \in
\{-1, +1\}^{n_{\mathrm{p}}}$. -/
def onesPreamble (np : ℕ) : Fin np → ℝ :=
  fun _ ↦ 1

/-- Definitional unfolding of `onesPreamble`. -/
lemma onesPreamble_def (np : ℕ) : onesPreamble np = fun _ : Fin np ↦ (1 : ℝ) := by rfl

/-- Coordinate evaluation of `onesPreamble`. -/
@[simp, grind =]
theorem onesPreamble_apply (np : ℕ) (i : Fin np) : onesPreamble np i = 1 := by rfl

/-- `onesPreamble np` is a BPSK vector. -/
theorem isBPSKVector_onesPreamble (np : ℕ) : IsBPSKVector (onesPreamble np) :=
  isBPSKVector_ones np

/-- The dot product of `onesPreamble np` with any preamble observation `yp : Fin np → ℝ` is the
coordinate sum $\sum_{i=0}^{n_{\mathrm{p}}-1} y_{\mathrm{p},i}$. -/
@[simp, grind =]
theorem onesPreamble_dotProduct {np : ℕ} (yp : Fin np → ℝ) :
    onesPreamble np ⬝ᵥ yp = ∑ i : Fin np, yp i := by
  simp [dotProduct]

/-- Single-symbol preamble log-likelihood ratio
$\ell(y_{\mathrm{p},i}) = \frac{2 y_{\mathrm{p},i} - 1}{2\sigma^2}$ for the all-ones preamble symbol
$x_{\mathrm{p},i} = +1$ over BI-AWGN with variance $v = \sigma^2$. -/
def preambleSymbolLLR (v : ℝ≥0) (yp_i : ℝ) : ℝ :=
  (2 * yp_i - 1) / (2 * (v : ℝ))

/-- Definitional unfolding of `preambleSymbolLLR`. -/
lemma preambleSymbolLLR_def (v : ℝ≥0) (yp_i : ℝ) :
    preambleSymbolLLR v yp_i = (2 * yp_i - 1) / (2 * (v : ℝ)) := by
  rw [preambleSymbolLLR]

/-- Algebraic rearrangement of `preambleSymbolLLR`:
$\frac{2 y_{\mathrm{p},i} - 1}{2v} = \frac{y_{\mathrm{p},i}}{v} - \frac{1}{2v}$. -/
theorem preambleSymbolLLR_eq_sub (v : ℝ≥0) (yp_i : ℝ) :
    preambleSymbolLLR v yp_i = yp_i / (v : ℝ) - 1 / (2 * (v : ℝ)) := by
  rw [preambleSymbolLLR_def, sub_div, mul_div_mul_left yp_i (v : ℝ) two_ne_zero]

/-- Total preamble log-likelihood ratio
$\ell(\mathbf{y}_{\mathrm{p}}) = \sum_{i=0}^{n_{\mathrm{p}}-1} \ell(y_{\mathrm{p},i}) =
\sum_{i=0}^{n_{\mathrm{p}}-1} \frac{2 y_{\mathrm{p},i} - 1}{2\sigma^2}$ for the all-ones preamble
$\mathbf{x}_{\mathrm{p}} = \mathbf{1}$. -/
def preambleLLR {np : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) : ℝ :=
  ∑ i : Fin np, preambleSymbolLLR v (yp i)

/-- Definitional unfolding of `preambleLLR`. -/
lemma preambleLLR_def {np : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) :
    preambleLLR v yp = ∑ i : Fin np, preambleSymbolLLR v (yp i) := by
  rw [preambleLLR]

/-- Expansion of `preambleLLR`:
$\ell(\mathbf{y}_{\mathrm{p}}) =
\sum_{i=0}^{n_{\mathrm{p}}-1} \frac{y_{\mathrm{p},i}}{v} - \frac{n_{\mathrm{p}}}{2v}$. -/
theorem preambleLLR_eq_sum_sub {np : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) :
    preambleLLR v yp = (∑ i : Fin np, yp i / (v : ℝ)) - (np : ℝ) / (2 * (v : ℝ)) := by
  rw [preambleLLR_def]
  simp_rw [preambleSymbolLLR_eq_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div]

/-- For the all-ones preamble $\mathbf{x}_{\mathrm{p}} = \mathbf{1}$ and $v \ne 0$, the exact
preamble log-likelihood ratio $\ln \frac{\mathrm{p}(\mathbf{y}_{\mathrm{p}} \mid \mathbf{1})}
{\mathrm{p}(\mathbf{y}_{\mathrm{p}} \mid \mathbf{x}_{\O})}$ equals `preambleLLR v yp`. -/
theorem log_codewordLR_onesPreamble {np : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (yp : Fin np → ℝ) :
    Real.log (codewordLR (onesPreamble np) v yp) = preambleLLR v yp := by
  rw [log_codewordLR_eq (isBPSKVector_onesPreamble np) hv yp, onesPreamble_dotProduct,
    preambleLLR_eq_sum_sub, sub_div, ← Finset.sum_div,
    mul_div_mul_left _ (v : ℝ) two_ne_zero]

/-! ### 2. i.i.d. BPSK payload energy detection and HyPED log-likelihood ratio -/

/-- The single-symbol BPSK mixture conditional density
$p\,\mathrm{p}(y_{\mathrm{c},i} \mid +1) + (1 - p)\,\mathrm{p}(y_{\mathrm{c},i} \mid -1)$
under i.i.d. symbol prior $\mathrm{Pr}\{x_{\mathrm{c},i} = +1\} = p$ and
$\mathrm{Pr}\{x_{\mathrm{c},i} = -1\} = 1 - p$. -/
def iidSymbolMixturePDF (p : ℝ) (v : ℝ≥0) (yc_i : ℝ) : ℝ :=
  p * gaussianPDFReal 1 v yc_i + (1 - p) * gaussianPDFReal (-1) v yc_i

/-- Definitional unfolding of `iidSymbolMixturePDF`. -/
lemma iidSymbolMixturePDF_def (p : ℝ) (v : ℝ≥0) (yc_i : ℝ) :
    iidSymbolMixturePDF p v yc_i =
      p * gaussianPDFReal 1 v yc_i + (1 - p) * gaussianPDFReal (-1) v yc_i := by
  rw [iidSymbolMixturePDF]

/-- The single-symbol i.i.d. BPSK likelihood ratio against the idle symbol $0$:
$\Lambda_p(y_{\mathrm{c},i}) =
\frac{p\,\mathrm{p}(y_{\mathrm{c},i} \mid +1) + (1 - p)\,\mathrm{p}(y_{\mathrm{c},i} \mid -1)}
{\mathrm{p}(y_{\mathrm{c},i} \mid 0)}$. -/
def iidSymbolLR (p : ℝ) (v : ℝ≥0) (yc_i : ℝ) : ℝ :=
  iidSymbolMixturePDF p v yc_i / gaussianPDFReal 0 v yc_i

/-- Definitional unfolding of `iidSymbolLR`. -/
lemma iidSymbolLR_def (p : ℝ) (v : ℝ≥0) (yc_i : ℝ) :
    iidSymbolLR p v yc_i = iidSymbolMixturePDF p v yc_i / gaussianPDFReal 0 v yc_i := by
  rw [iidSymbolLR]

/-- The single-symbol i.i.d. BPSK log-likelihood ratio
$\ell(y_{\mathrm{c},i}) = \ln\left[p \exp\left(\frac{y_{\mathrm{c},i}}{\sigma^2}\right) +
(1 - p) \exp\left(-\frac{y_{\mathrm{c},i}}{\sigma^2}\right)\right] - \frac{1}{2\sigma^2}$. -/
def iidSymbolLLR (p : ℝ) (v : ℝ≥0) (yc_i : ℝ) : ℝ :=
  Real.log (p * Real.exp (yc_i / (v : ℝ)) + (1 - p) * Real.exp (-yc_i / (v : ℝ))) -
    1 / (2 * (v : ℝ))

/-- Definitional unfolding of `iidSymbolLLR`. -/
lemma iidSymbolLLR_def (p : ℝ) (v : ℝ≥0) (yc_i : ℝ) :
    iidSymbolLLR p v yc_i =
      Real.log (p * Real.exp (yc_i / (v : ℝ)) + (1 - p) * Real.exp (-yc_i / (v : ℝ))) -
        1 / (2 * (v : ℝ)) := by
  rw [iidSymbolLLR]

/-- Ratio of the 1D Gaussian density at mean $\mu$ to the idle 1D Gaussian density at mean $0$
when $v \ne 0$:
$\frac{\mathrm{gaussianPDFReal}(\mu, v, y)}{\mathrm{gaussianPDFReal}(0, v, y)} =
\exp\left(\frac{\mu y}{v}\right) \exp\left(-\frac{\mu^2}{2v}\right)$. -/
theorem gaussianPDFReal_div_gaussianPDFReal_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    gaussianPDFReal μ v y / gaussianPDFReal 0 v y =
      Real.exp (μ * y / (v : ℝ)) * Real.exp (-μ ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hconst : (√(2 * π * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_def, mul_div_mul_left _ _ hconst, ← Real.exp_sub,
    ← Real.exp_add]
  congr 1
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  field_simp [hv_ne]
  ring

/-- Closed-form exponential representation of the single-symbol i.i.d. BPSK likelihood ratio
`iidSymbolLR p v yc_i` for $v \ne 0$:
$\Lambda_p(y_{\mathrm{c},i}) =
\left(p \exp\left(\frac{y_{\mathrm{c},i}}{v}\right) +
(1 - p) \exp\left(-\frac{y_{\mathrm{c},i}}{v}\right)\right) \exp\left(-\frac{1}{2v}\right)$. -/
theorem iidSymbolLR_eq_exp (p : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (yc_i : ℝ) :
    iidSymbolLR p v yc_i =
      (p * Real.exp (yc_i / (v : ℝ)) + (1 - p) * Real.exp (-yc_i / (v : ℝ))) *
        Real.exp (-1 / (2 * (v : ℝ))) := by
  rw [iidSymbolLR_def, iidSymbolMixturePDF_def, add_div, mul_div_assoc, mul_div_assoc,
    gaussianPDFReal_div_gaussianPDFReal_zero 1 hv yc_i,
    gaussianPDFReal_div_gaussianPDFReal_zero (-1) hv yc_i]
  ring_nf

/-- For any prior probability $p \in [0, 1]$, the mixture exponential factor
$p \exp(y / v) + (1 - p) \exp(-y / v)$ is strictly positive. -/
theorem iidSymbolExpMixture_pos {p : ℝ} (hp : p ∈ Icc 0 1) (v : ℝ≥0) (yc_i : ℝ) :
    0 < p * Real.exp (yc_i / (v : ℝ)) + (1 - p) * Real.exp (-yc_i / (v : ℝ)) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · simp [Real.exp_pos]
  · exact add_pos_of_pos_of_nonneg (mul_pos hp_pos (Real.exp_pos _))
      (mul_nonneg (sub_nonneg.mpr hp.2) (Real.exp_nonneg _))

/-- For $v \ne 0$ and $p \in [0, 1]$, `iidSymbolLR p v yc_i` is strictly positive. -/
theorem iidSymbolLR_pos {p : ℝ} (hp : p ∈ Icc 0 1) {v : ℝ≥0} (hv : v ≠ 0) (yc_i : ℝ) :
    0 < iidSymbolLR p v yc_i := by
  rw [iidSymbolLR_eq_exp p hv yc_i]
  exact mul_pos (iidSymbolExpMixture_pos hp v yc_i) (Real.exp_pos _)

/-- Exact derivation of the single-symbol i.i.d. BPSK log-likelihood ratio formula
$\ln \Lambda_p(y_{\mathrm{c},i}) = \ell(y_{\mathrm{c},i})$ when $v \ne 0$ and the mixture
exponential sum is positive. -/
theorem log_iidSymbolLR_eq_of_pos {p : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {yc_i : ℝ}
    (hpos : 0 < p * Real.exp (yc_i / (v : ℝ)) + (1 - p) * Real.exp (-yc_i / (v : ℝ))) :
    Real.log (iidSymbolLR p v yc_i) = iidSymbolLLR p v yc_i := by
  rw [iidSymbolLR_eq_exp p hv yc_i, Real.log_mul hpos.ne' (Real.exp_pos _).ne',
    Real.log_exp, iidSymbolLLR_def]
  ring

/-- Exact derivation of the single-symbol i.i.d. BPSK log-likelihood ratio formula
$\ln \Lambda_p(y_{\mathrm{c},i}) =
\ln\left[p \exp\left(\frac{y_{\mathrm{c},i}}{v}\right) +
(1 - p) \exp\left(-\frac{y_{\mathrm{c},i}}{v}\right)\right] - \frac{1}{2v}$
for every valid prior $p \in [0, 1]$ and $v \ne 0$. -/
theorem log_iidSymbolLR_eq_iidSymbolLLR {p : ℝ} (hp : p ∈ Icc 0 1) {v : ℝ≥0} (hv : v ≠ 0)
    (yc_i : ℝ) :
    Real.log (iidSymbolLR p v yc_i) = iidSymbolLLR p v yc_i :=
  log_iidSymbolLR_eq_of_pos hv (iidSymbolExpMixture_pos hp v yc_i)

/-- The $n_{\mathrm{c}}$-symbol i.i.d. BPSK payload likelihood ratio
$\prod_{i=0}^{n_{\mathrm{c}}-1} \Lambda_p(y_{\mathrm{c},i})$ under independent symbol priors
$\mathrm{Pr}\{\mathbf{x}_{\mathrm{c}}\} = \prod_i \mathrm{Pr}\{x_{\mathrm{c},i}\}$. -/
def iidCodewordLR {nc : ℕ} (p : ℝ) (v : ℝ≥0) (yc : Fin nc → ℝ) : ℝ :=
  ∏ i : Fin nc, iidSymbolLR p v (yc i)

/-- Definitional unfolding of `iidCodewordLR`. -/
lemma iidCodewordLR_def {nc : ℕ} (p : ℝ) (v : ℝ≥0) (yc : Fin nc → ℝ) :
    iidCodewordLR p v yc = ∏ i : Fin nc, iidSymbolLR p v (yc i) := by
  rw [iidCodewordLR]

/-- For $p \in [0, 1]$ and $v \ne 0$, the log-likelihood ratio of the i.i.d. BPSK payload equals
the sum of the coordinatewise symbol LLRs $\sum_{i=0}^{n_{\mathrm{c}}-1} \ell(y_{\mathrm{c},i})$. -/
theorem log_iidCodewordLR_eq_sum {nc : ℕ} {p : ℝ} (hp : p ∈ Icc 0 1) {v : ℝ≥0} (hv : v ≠ 0)
    (yc : Fin nc → ℝ) :
    Real.log (iidCodewordLR p v yc) = ∑ i : Fin nc, iidSymbolLLR p v (yc i) := by
  rw [iidCodewordLR_def,
    Real.log_prod fun i _ ↦ (iidSymbolLR_pos hp hv (yc i)).ne']
  exact Finset.sum_congr rfl fun i _ ↦ log_iidSymbolLR_eq_iidSymbolLLR hp hv (yc i)

/-- The **skewed-prior HyPED total log-likelihood ratio**
$\ell(\mathbf{y}) = \sum_{i=0}^{n_{\mathrm{c}}-1}
\ln\left[p \exp\left(\frac{y_{\mathrm{c},i}}{\sigma^2}\right) +
(1 - p) \exp\left(-\frac{y_{\mathrm{c},i}}{\sigma^2}\right)\right] +
\sum_{i=0}^{n_{\mathrm{p}}-1} \frac{y_{\mathrm{p},i}}{\sigma^2} - \frac{n}{2\sigma^2}$
with $n = n_{\mathrm{p}} + n_{\mathrm{c}}$. -/
def skewedHyPEDLLR {np nc : ℕ} (p : ℝ) (v : ℝ≥0) (yp : Fin np → ℝ) (yc : Fin nc → ℝ) : ℝ :=
  (∑ i : Fin nc,
    Real.log (p * Real.exp (yc i / (v : ℝ)) + (1 - p) * Real.exp (-yc i / (v : ℝ)))) +
    (∑ i : Fin np, yp i / (v : ℝ)) - ((np + nc : ℕ) : ℝ) / (2 * (v : ℝ))

/-- Definitional unfolding of `skewedHyPEDLLR`. -/
lemma skewedHyPEDLLR_def {np nc : ℕ} (p : ℝ) (v : ℝ≥0) (yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    skewedHyPEDLLR p v yp yc =
      (∑ i : Fin nc,
        Real.log (p * Real.exp (yc i / (v : ℝ)) + (1 - p) * Real.exp (-yc i / (v : ℝ)))) +
        (∑ i : Fin np, yp i / (v : ℝ)) - ((np + nc : ℕ) : ℝ) / (2 * (v : ℝ)) := by
  rw [skewedHyPEDLLR]

/-- Exact decomposition of `skewedHyPEDLLR` into the sum of the all-ones preamble LLR
`preambleLLR v yp` and the coordinatewise i.i.d. payload symbol LLRs
$\sum_{i=0}^{n_{\mathrm{c}}-1} \ell(y_{\mathrm{c},i})$. -/
theorem skewedHyPEDLLR_eq_preambleLLR_add_sum_iidSymbolLLR {np nc : ℕ} (p : ℝ) (v : ℝ≥0)
    (yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    skewedHyPEDLLR p v yp yc = preambleLLR v yp + ∑ i : Fin nc, iidSymbolLLR p v (yc i) := by
  rw [skewedHyPEDLLR_def, preambleLLR_eq_sum_sub]
  simp_rw [iidSymbolLLR_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div, Nat.cast_add, add_div]
  ring

/-- For $p \in [0, 1]$ and $v \ne 0$, `skewedHyPEDLLR p v yp yc` is the exact log-likelihood ratio
of the product likelihood `codewordLR (onesPreamble np) v yp * iidCodewordLR p v yc`. -/
theorem log_onesPreamble_mul_iidCodewordLR_eq_skewedHyPEDLLR {np nc : ℕ} {p : ℝ}
    (hp : p ∈ Icc 0 1) {v : ℝ≥0} (hv : v ≠ 0) (yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    Real.log (codewordLR (onesPreamble np) v yp * iidCodewordLR p v yc) =
      skewedHyPEDLLR p v yp yc := by
  have hpos_c : 0 < iidCodewordLR p v yc :=
    Finset.prod_pos fun i _ ↦ iidSymbolLR_pos hp hv (yc i)
  rw [Real.log_mul (codewordLR_pos (onesPreamble np) hv yp).ne' hpos_c.ne',
    log_codewordLR_onesPreamble hv yp, log_iidCodewordLR_eq_sum hp hv yc,
    skewedHyPEDLLR_eq_preambleLLR_add_sum_iidSymbolLLR]

/-- The **symmetric-prior ($p = 1 / 2$) HyPED total log-likelihood ratio**
$\ell(\mathbf{y}) = \sum_{i=0}^{n_{\mathrm{c}}-1}
\ln\left[\cosh\left(\frac{y_{\mathrm{c},i}}{\sigma^2}\right)\right] +
\sum_{i=0}^{n_{\mathrm{p}}-1} \frac{y_{\mathrm{p},i}}{\sigma^2} - \frac{n}{2\sigma^2}$
with $n = n_{\mathrm{p}} + n_{\mathrm{c}}$. -/
def hypedLLR {np nc : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) (yc : Fin nc → ℝ) : ℝ :=
  (∑ i : Fin nc, Real.log (Real.cosh (yc i / (v : ℝ)))) +
    (∑ i : Fin np, yp i / (v : ℝ)) - ((np + nc : ℕ) : ℝ) / (2 * (v : ℝ))

/-- Definitional unfolding of `hypedLLR`. -/
lemma hypedLLR_def {np nc : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    hypedLLR v yp yc =
      (∑ i : Fin nc, Real.log (Real.cosh (yc i / (v : ℝ)))) +
        (∑ i : Fin np, yp i / (v : ℝ)) - ((np + nc : ℕ) : ℝ) / (2 * (v : ℝ)) := by
  rw [hypedLLR]

/-- For equal priors $p = 1 / 2$, the mixture exponential sum
$\frac{1}{2} \exp(x) + \left(1 - \frac{1}{2}\right) \exp(-x)$ simplifies to $\cosh(x)$. -/
theorem half_exp_add_half_exp_neg (x : ℝ) :
    (1 / 2 : ℝ) * Real.exp x + (1 - 1 / 2) * Real.exp (-x) = Real.cosh x := by
  rw [Real.cosh_eq]
  ring

/-- For equal priors $p = 1 / 2$, the single-symbol i.i.d. BPSK log-likelihood ratio simplifies to
$\ln[\cosh(y_{\mathrm{c},i} / \sigma^2)] - \frac{1}{2\sigma^2}$. -/
@[grind =]
theorem iidSymbolLLR_half (v : ℝ≥0) (yc_i : ℝ) :
    iidSymbolLLR (1 / 2) v yc_i =
      Real.log (Real.cosh (yc_i / (v : ℝ))) - 1 / (2 * (v : ℝ)) := by
  rw [iidSymbolLLR_def, neg_div, half_exp_add_half_exp_neg]

/-- Setting $p = 1 / 2$ in `skewedHyPEDLLR` yields `hypedLLR` exactly. -/
@[grind =]
theorem skewedHyPEDLLR_half {np nc : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    skewedHyPEDLLR (1 / 2) v yp yc = hypedLLR v yp yc := by
  rw [skewedHyPEDLLR_def, hypedLLR_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_div, half_exp_add_half_exp_neg]

/-- Decomposition of `hypedLLR` into the all-ones preamble LLR plus the sum of symmetric-prior
codeword symbol LLRs. -/
theorem hypedLLR_eq_preambleLLR_add_sum {np nc : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ)
    (yc : Fin nc → ℝ) :
    hypedLLR v yp yc =
      preambleLLR v yp +
        ∑ i : Fin nc, (Real.log (Real.cosh (yc i / (v : ℝ))) - 1 / (2 * (v : ℝ))) := by
  rw [← skewedHyPEDLLR_half, skewedHyPEDLLR_eq_preambleLLR_add_sum_iidSymbolLLR]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ iidSymbolLLR_half v (yc i)

/-- Decomposition of `hypedLLR` isolating the non-negative payload energy contribution
$\sum_{i=0}^{n_{\mathrm{c}}-1} \ln[\cosh(y_{\mathrm{c},i} / v)]$. -/
theorem hypedLLR_eq_preambleLLR_add {np nc : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ)
    (yc : Fin nc → ℝ) :
    hypedLLR v yp yc =
      preambleLLR v yp + (∑ i : Fin nc, Real.log (Real.cosh (yc i / (v : ℝ)))) -
        (nc : ℝ) / (2 * (v : ℝ)) := by
  rw [hypedLLR_def, preambleLLR_eq_sum_sub, Nat.cast_add, add_div]
  ring

/-- For every real `x`, $1 \le \cosh(x)$ (by AM-GM on $\exp(x)$ and $\exp(-x)$). -/
theorem one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [le_div_iff₀ (by norm_num), ← sub_nonneg]
  have hident : Real.exp x + (Real.exp x)⁻¹ - 1 * 2 = (Real.exp x - 1) ^ 2 / Real.exp x := by
    field_simp [hpos.ne']
    ring
  rw [hident]
  positivity

/-- For every real `x`, $0 \le \ln(\cosh(x))$. -/
theorem log_cosh_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) :=
  Real.log_nonneg (one_le_cosh x)

/-- Because $\ln \cosh(y_{\mathrm{c},i} / v) \ge 0$ for every codeword symbol, `hypedLLR` is always
bounded below by `preambleLLR v yp - nc / (2 * v)`. -/
theorem preambleLLR_sub_le_hypedLLR {np nc : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ)
    (yc : Fin nc → ℝ) :
    preambleLLR v yp - (nc : ℝ) / (2 * (v : ℝ)) ≤ hypedLLR v yp yc := by
  rw [hypedLLR_eq_preambleLLR_add]
  have hsum : 0 ≤ ∑ i : Fin nc, Real.log (Real.cosh (yc i / (v : ℝ))) :=
    Finset.sum_nonneg fun i _ ↦ log_cosh_nonneg _
  linarith

/-- `hypedLLR` is invariant under sign inversion of the codeword observation vector
$\mathbf{y}_{\mathrm{c}} \mapsto -\mathbf{y}_{\mathrm{c}}$. -/
@[simp, grind =]
theorem hypedLLR_neg_codeword {np nc : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    hypedLLR v yp (-yc) = hypedLLR v yp yc := by
  simp only [hypedLLR_def, Pi.neg_apply, neg_div, Real.cosh_neg]

/-- `hypedLLR` depends on each codeword symbol $y_{\mathrm{c},i}$ only through its magnitude
$|y_{\mathrm{c},i}|$. -/
@[simp]
theorem hypedLLR_abs_codeword {np nc : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) (yc : Fin nc → ℝ) :
    hypedLLR v yp (fun i ↦ |yc i|) = hypedLLR v yp yc := by
  rw [hypedLLR_def, hypedLLR_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (yc i) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_div, Real.cosh_neg]

/-- When $n_{\mathrm{c}} = 0$, `hypedLLR` reduces to the pure preamble LLR `preambleLLR v yp`. -/
@[simp, grind =]
theorem hypedLLR_zero_codeword {np : ℕ} (v : ℝ≥0) (yp : Fin np → ℝ) (yc : Fin 0 → ℝ) :
    hypedLLR v yp yc = preambleLLR v yp := by
  rw [hypedLLR_eq_preambleLLR_add]
  simp

/-- The composite skewed-prior HyPED log-likelihood ratio statistic
`fun y : Fin (np + nc) → ℝ ↦ skewedHyPEDLLR p v (preamblePart y) (codewordPart y)` is measurable. -/
@[fun_prop]
theorem measurable_skewedHyPEDLLR_frame {np nc : ℕ} (p : ℝ) (v : ℝ≥0) :
    Measurable (fun y : Fin (np + nc) → ℝ ↦
      skewedHyPEDLLR p v (preamblePart y) (codewordPart y)) := by
  simp_rw [skewedHyPEDLLR_def]
  refine ((Finset.measurable_sum _ fun i _ ↦ ?_).add
    (Finset.measurable_sum _ fun i _ ↦ ?_)).sub measurable_const
  · have hy : Measurable (fun y : Fin (np + nc) → ℝ ↦ codewordPart y i) :=
      (measurable_pi_apply i).comp measurable_codewordPart
    exact Real.measurable_log.comp
      ((measurable_const.mul (Real.measurable_exp.comp (hy.div_const _))).add
        (measurable_const.mul (Real.measurable_exp.comp (hy.neg.div_const _))))
  · exact ((measurable_pi_apply i).comp measurable_preamblePart).div_const _

/-- The composite HyPED log-likelihood ratio statistic
`fun y : Fin (np + nc) → ℝ ↦ hypedLLR v (preamblePart y) (codewordPart y)` is measurable. -/
@[fun_prop]
theorem measurable_hypedLLR_frame {np nc : ℕ} (v : ℝ≥0) :
    Measurable (fun y : Fin (np + nc) → ℝ ↦ hypedLLR v (preamblePart y) (codewordPart y)) := by
  simp_rw [hypedLLR_def]
  refine ((Finset.measurable_sum _ fun i _ ↦ ?_).add
    (Finset.measurable_sum _ fun i _ ↦ ?_)).sub measurable_const
  · exact Real.measurable_log.comp (Real.continuous_cosh.measurable.comp
      (((measurable_pi_apply i).comp measurable_codewordPart).div_const _))
  · exact ((measurable_pi_apply i).comp measurable_preamblePart).div_const _

/-- The **HyPED joint detection and decoding (JDD) decision rule** at LLR threshold
$\gamma \in \mathbb{R}$, which outputs `some (dec y)` when
$\ell(\mathbf{y}) =
\mathrm{hypedLLR}(v, \mathbf{y}_{\mathrm{p}}, \mathbf{y}_{\mathrm{c}}) \ge \gamma$
and `none` ($\O$) when $\ell(\mathbf{y}) < \gamma$. -/
def hypedDecisionRule {np nc M : ℕ} (v : ℝ≥0) (dec : (Fin (np + nc) → ℝ) → Fin M)
    (γ : ℝ) : JDDDecisionRule (np + nc) M :=
  let _ : DecidablePred
      (· ∈ {y : Fin (np + nc) → ℝ | γ ≤ hypedLLR v (preamblePart y) (codewordPart y)}) :=
    fun _ ↦ Classical.propDecidable _
  jddRuleOfPair {y : Fin (np + nc) → ℝ | γ ≤ hypedLLR v (preamblePart y) (codewordPart y)} dec

/-- Pointwise evaluation of `hypedDecisionRule`. -/
theorem hypedDecisionRule_apply {np nc M : ℕ} (v : ℝ≥0) (dec : (Fin (np + nc) → ℝ) → Fin M)
    (γ : ℝ) (y : Fin (np + nc) → ℝ) :
    hypedDecisionRule v dec γ y =
      if γ ≤ hypedLLR v (preamblePart y) (codewordPart y) then some (dec y) else none := by
  classical
  simp only [hypedDecisionRule, jddRuleOfPair_apply, mem_ofPred_eq]

/-- `hypedDecisionRule v dec γ y = none` if and only if
`hypedLLR v (preamblePart y) (codewordPart y) < γ`. -/
@[simp, grind =]
theorem hypedDecisionRule_eq_none_iff {np nc M : ℕ} (v : ℝ≥0)
    (dec : (Fin (np + nc) → ℝ) → Fin M) (γ : ℝ) (y : Fin (np + nc) → ℝ) :
    hypedDecisionRule v dec γ y = none ↔
      hypedLLR v (preamblePart y) (codewordPart y) < γ := by
  rw [hypedDecisionRule_apply]
  split_ifs with h <;> [simp [not_lt.mpr h]; simp [not_le.mp h]]

/-- `hypedDecisionRule v dec γ y = some m` if and only if
`γ ≤ hypedLLR v (preamblePart y) (codewordPart y)` and `dec y = m`. -/
@[simp, grind =]
theorem hypedDecisionRule_eq_some_iff {np nc M : ℕ} (v : ℝ≥0)
    (dec : (Fin (np + nc) → ℝ) → Fin M) (γ : ℝ) (y : Fin (np + nc) → ℝ) (m : Fin M) :
    hypedDecisionRule v dec γ y = some m ↔
      γ ≤ hypedLLR v (preamblePart y) (codewordPart y) ∧ dec y = m := by
  rw [hypedDecisionRule_apply]
  split_ifs with h <;> simp [h]

/-- Exact false alarm rate of the HyPED decision rule:
$P_{\mathrm{FA}} = \mathrm{Pr}\{\ell(\mathbf{y}) \ge \gamma \mid \mathbf{x}_{\O}\}$. -/
theorem falseAlarmRate_hypedDecisionRule {np nc M : ℕ} (v : ℝ≥0)
    (dec : (Fin (np + nc) → ℝ) → Fin M) (γ : ℝ)
    (hdec : ∀ m : Fin M, MeasurableSet {y | dec y = m}) :
    falseAlarmRate v (hypedDecisionRule v dec γ) =
      (awgnLaw (idleInput (np + nc)) v).real
        {y | γ ≤ hypedLLR v (preamblePart y) (codewordPart y)} := by
  have hD : MeasurableSet
      {y : Fin (np + nc) → ℝ | γ ≤ hypedLLR v (preamblePart y) (codewordPart y)} :=
    measurableSet_Ici.preimage (measurable_hypedLLR_frame v)
  exact falseAlarmRate_jddRuleOfPair v _ dec hD hdec

/-- Exact missed detection rate of the HyPED decision rule:
$P_{\mathrm{MD}} = \frac{1}{M} \sum_{m=1}^M
\mathrm{Pr}\{\ell(\mathbf{y}) < \gamma \mid \mathbf{x}_m\}$. -/
theorem missedDetectionRate_hypedDecisionRule {np nc M : ℕ} (C : BPSKCodebook (np + nc) M)
    (v : ℝ≥0) (dec : (Fin (np + nc) → ℝ) → Fin M) (γ : ℝ) :
    missedDetectionRate C v (hypedDecisionRule v dec γ) =
      (∑ m : Fin M,
        (awgnLaw (C.codewords m) v).real
          {y | hypedLLR v (preamblePart y) (codewordPart y) < γ}) / (M : ℝ) := by
  simp only [missedDetectionRate_def, hypedDecisionRule_eq_none_iff]

/-- Exact inclusive error rate of the HyPED decision rule:
$P_{\mathrm{IE}} = \frac{1}{M} \sum_{m=1}^M
\mathrm{Pr}\{\ell(\mathbf{y}) < \gamma \lor \hat{m}(\mathbf{y}) \ne m \mid \mathbf{x}_m\}$. -/
theorem inclusiveErrorRate_hypedDecisionRule {np nc M : ℕ} (C : BPSKCodebook (np + nc) M)
    (v : ℝ≥0) (dec : (Fin (np + nc) → ℝ) → Fin M) (γ : ℝ) :
    inclusiveErrorRate C v (hypedDecisionRule v dec γ) =
      (∑ m : Fin M,
        (awgnLaw (C.codewords m) v).real
          {y | hypedLLR v (preamblePart y) (codewordPart y) < γ ∨ dec y ≠ m}) / (M : ℝ) := by
  simp only [inclusiveErrorRate_def, ne_eq, hypedDecisionRule_eq_some_iff, not_and_or, not_le]

/-! ### 3. Neyman–Pearson optimality of HyPED and $P_{\mathrm{IE}}$ sandwich bounds -/

/-- Joint active-frame probability density under the HyPED i.i.d. payload model: all-ones preamble
`onesPreamble np` followed by $n_{\mathrm{c}}$ i.i.d. BPSK symbols with
$\mathrm{Pr}\{x_{\mathrm{c},i} = +1\} = p$ and $\mathrm{Pr}\{x_{\mathrm{c},i} = -1\} = 1 - p$. -/
def skewedHyPEDPDF {np nc : ℕ} (p : ℝ) (v : ℝ≥0) (y : Fin (np + nc) → ℝ) : ℝ :=
  awgnPDFReal (onesPreamble np) v (preamblePart y) *
    ∏ i : Fin nc, iidSymbolMixturePDF p v (codewordPart y i)

/-- Definitional unfolding of `skewedHyPEDPDF`. -/
lemma skewedHyPEDPDF_def {np nc : ℕ} (p : ℝ) (v : ℝ≥0) (y : Fin (np + nc) → ℝ) :
    skewedHyPEDPDF p v y =
      awgnPDFReal (onesPreamble np) v (preamblePart y) *
        ∏ i : Fin nc, iidSymbolMixturePDF p v (codewordPart y i) := by
  rw [skewedHyPEDPDF]

/-- Exact likelihood-ratio factorization of `skewedHyPEDPDF` against the idle AWGN density:
$\mathrm{skewedHyPEDPDF}_p(\mathbf{y}) = \exp(\ell_p(\mathbf{y})) \cdot
\mathrm{p}(\mathbf{y} \mid \mathbf{x}_{\O})$ for $p \in [0, 1]$ and $v \ne 0$. -/
theorem skewedHyPEDPDF_eq_exp_mul_idle {np nc : ℕ} {p : ℝ} (hp : p ∈ Icc 0 1) {v : ℝ≥0}
    (hv : v ≠ 0) (y : Fin (np + nc) → ℝ) :
    skewedHyPEDPDF p v y =
      Real.exp (skewedHyPEDLLR p v (preamblePart y) (codewordPart y)) *
        awgnPDFReal (idleInput (np + nc)) v y := by
  have hpos_c : 0 < iidCodewordLR p v (codewordPart y) :=
    Finset.prod_pos fun i _ ↦ iidSymbolLR_pos hp hv (codewordPart y i)
  have hpos_prod : 0 < codewordLR (onesPreamble np) v (preamblePart y) *
      iidCodewordLR p v (codewordPart y) :=
    mul_pos (codewordLR_pos (onesPreamble np) hv (preamblePart y)) hpos_c
  rw [← log_onesPreamble_mul_iidCodewordLR_eq_skewedHyPEDLLR hp hv (preamblePart y)
      (codewordPart y),
    Real.exp_log hpos_prod, idleInput_add_eq_joinFrame, awgnPDFReal_joinFrame, skewedHyPEDPDF_def,
    codewordLR_def, iidCodewordLR_def]
  have hidle_p : awgnPDFReal (idleInput np) v (preamblePart y) ≠ 0 :=
    (awgnPDFReal_pos (idleInput np) hv (preamblePart y)).ne'
  have hprod_div :
      (∏ i : Fin nc, iidSymbolLR p v (codewordPart y i)) *
          awgnPDFReal (idleInput nc) v (codewordPart y) =
        ∏ i : Fin nc, iidSymbolMixturePDF p v (codewordPart y i) := by
    rw [awgnPDFReal_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [iidSymbolLR_def, idleInput_apply,
      div_mul_cancel₀ _ (gaussianPDFReal_pos 0 v (codewordPart y i) hv).ne']
  symm
  calc (awgnPDFReal (onesPreamble np) v (preamblePart y) /
          awgnPDFReal (idleInput np) v (preamblePart y) *
          ∏ i : Fin nc, iidSymbolLR p v (codewordPart y i)) *
        (awgnPDFReal (idleInput np) v (preamblePart y) *
          awgnPDFReal (idleInput nc) v (codewordPart y))
      = (awgnPDFReal (onesPreamble np) v (preamblePart y) /
          awgnPDFReal (idleInput np) v (preamblePart y) *
          awgnPDFReal (idleInput np) v (preamblePart y)) *
        ((∏ i : Fin nc, iidSymbolLR p v (codewordPart y i)) *
          awgnPDFReal (idleInput nc) v (codewordPart y)) := by ring
    _ = awgnPDFReal (onesPreamble np) v (preamblePart y) *
        ∏ i : Fin nc, iidSymbolMixturePDF p v (codewordPart y i) := by
        rw [div_mul_cancel₀ _ hidle_p, hprod_div]

/-- Exact finite-mixture expansion of `skewedHyPEDPDF` over all $2^{n_{\mathrm{c}}}$ binary
payload vectors `b : Fin nc → Bool` weighted by the i.i.d. Bernoulli($p$) symbol prior. -/
theorem skewedHyPEDPDF_eq_sum_awgnPDFReal {np nc : ℕ} (p : ℝ) (v : ℝ≥0)
    (y : Fin (np + nc) → ℝ) :
    skewedHyPEDPDF p v y =
      ∑ b : Fin nc → Bool,
        (∏ i : Fin nc, if b i then p else 1 - p) *
          awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v y := by
  let f : Fin nc → Bool → ℝ := fun i t ↦
    if t then p * gaussianPDFReal 1 v (codewordPart y i)
    else (1 - p) * gaussianPDFReal (-1) v (codewordPart y i)
  have hprod : ∏ i : Fin nc, iidSymbolMixturePDF p v (codewordPart y i) =
      ∑ b : Fin nc → Bool,
        (∏ i : Fin nc, if b i then p else 1 - p) *
          awgnPDFReal (bpskModulate b) v (codewordPart y) := by
    have hsum : ∀ i : Fin nc,
        iidSymbolMixturePDF p v (codewordPart y i) = ∑ t : Bool, f i t := fun i ↦ by
      rw [iidSymbolMixturePDF_def, Fintype.sum_bool]
      simp [f]
    simp_rw [hsum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [awgnPDFReal_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hbi : b i <;> simp [f, bpskModulate_apply, bpskBit_def, hbi]
  rw [skewedHyPEDPDF_def, hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [awgnPDFReal_joinFrame]
  ring

/-- **Neyman–Pearson Optimality of the Skewed-Prior HyPED Detector** (Section III.C, `main.tex`
lines 476–497): for any prior $p \in [0, 1]$, noise variance $v \ne 0$, threshold $\gamma \in
\mathbb{R}$, and measurable detection region $D \subseteq \mathbb{R}^{n_{\mathrm{p}} +
n_{\mathrm{c}}}$ whose false-alarm probability under $\mathbf{x}_{\O}$ does not exceed that of
the HyPED threshold region $D_{\mathrm{HyPED}} = \{\mathbf{y} \mid \gamma \le
\ell_p(\mathbf{y})\}$, the region $D_{\mathrm{HyPED}}$ minimizes the i.i.d. Bernoulli($p$)-
averaged missed-detection probability. -/
theorem neymanPearson_skewedHyPEDLLR_ge {np nc : ℕ} {p : ℝ} (hp : p ∈ Icc 0 1) {v : ℝ≥0}
    (hv : v ≠ 0) (γ : ℝ) {D : Set (Fin (np + nc) → ℝ)} (hD : MeasurableSet D)
    (hFA : (awgnLaw (idleInput (np + nc)) v).real D ≤
      (awgnLaw (idleInput (np + nc)) v).real
        {y | γ ≤ skewedHyPEDLLR p v (preamblePart y) (codewordPart y)}) :
    ∑ b : Fin nc → Bool,
        (∏ i : Fin nc, if b i then p else 1 - p) *
          (awgnLaw (joinFrame (onesPreamble np) (bpskModulate b)) v).real
            {y | skewedHyPEDLLR p v (preamblePart y) (codewordPart y) < γ} ≤
      ∑ b : Fin nc → Bool,
        (∏ i : Fin nc, if b i then p else 1 - p) *
          (awgnLaw (joinFrame (onesPreamble np) (bpskModulate b)) v).real Dᶜ := by
  let μ₀ := Measure.pi fun _ : Fin (np + nc) ↦ (volume : Measure ℝ)
  let L : (Fin (np + nc) → ℝ) → ℝ := fun y ↦
    Real.exp (skewedHyPEDLLR p v (preamblePart y) (codewordPart y))
  let D_NP : Set (Fin (np + nc) → ℝ) :=
    {y | γ ≤ skewedHyPEDLLR p v (preamblePart y) (codewordPart y)}
  have hD_NP : MeasurableSet D_NP :=
    measurableSet_le measurable_const (measurable_skewedHyPEDLLR_frame p v)
  have hD_NP_exp : D_NP = {y | Real.exp γ ≤ L y} := by
    ext y
    simp only [mem_ofPred_eq, D_NP, L, Real.exp_le_exp]
  let w : (Fin nc → Bool) → ℝ := fun b ↦ ∏ i : Fin nc, if b i then p else 1 - p
  have hcompl_NP : {y : Fin (np + nc) → ℝ |
      skewedHyPEDLLR p v (preamblePart y) (codewordPart y) < γ} = D_NPᶜ := by
    ext y; simp [D_NP]
  have hint_s : ∀ s : Finset (Fin nc → Bool),
      Integrable (fun y ↦ ∑ b ∈ s,
        w b * awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v y) μ₀ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((integrable_awgnPDFReal _ hv).const_mul (w a)).add ih
  have hint_pdf : Integrable (skewedHyPEDPDF p v) μ₀ := by
    have heq : skewedHyPEDPDF p v = fun y ↦ ∑ b ∈ (Finset.univ : Finset (Fin nc → Bool)),
        w b * awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v y := by
      ext y; exact skewedHyPEDPDF_eq_sum_awgnPDFReal p v y
    rw [heq]
    exact hint_s Finset.univ
  have hsum_int : ∀ (S : Set (Fin (np + nc) → ℝ)), MeasurableSet S →
      ∀ s : Finset (Fin nc → Bool),
        ∫ y, S.indicator (fun z ↦ ∑ b ∈ s,
            w b * awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v z) y ∂μ₀ =
          ∑ b ∈ s, w b * (awgnLaw (joinFrame (onesPreamble np) (bpskModulate b)) v).real S := by
    intro S hS s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      let g₁ : (Fin (np + nc) → ℝ) → ℝ := fun z ↦
        S.indicator (fun u ↦ w a *
          awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate a)) v u) z
      let g₂ : (Fin (np + nc) → ℝ) → ℝ := fun z ↦
        S.indicator (fun u ↦ ∑ b ∈ t,
          w b * awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v u) z
      have hg₁_int : Integrable g₁ μ₀ :=
        ((integrable_awgnPDFReal _ hv).const_mul (w a)).indicator hS
      have hg₂_int : Integrable g₂ μ₀ := (hint_s t).indicator hS
      have hind_add : ∀ y, S.indicator (fun z ↦ ∑ b ∈ insert a t,
            w b * awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v z) y =
          g₁ y + g₂ y := fun y ↦ by
        by_cases hy : y ∈ S <;> simp [g₁, g₂, hy, Finset.sum_insert ha]
      have hg₁_eq : g₁ = fun z ↦ w a * S.indicator
            (awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate a)) v) z := by
        ext y
        by_cases hy : y ∈ S <;> simp [g₁, hy]
      simp_rw [hind_add]
      rw [integral_add hg₁_int hg₂_int, hg₁_eq, integral_const_mul, Finset.sum_insert ha,
        ← measureReal_awgnLaw_eq_integral_indicator _ hv S hS, ih]
  have hle_int : ∫ y, D.indicator (skewedHyPEDPDF p v) y ∂μ₀ ≤
      ∫ y, D_NP.indicator (skewedHyPEDPDF p v) y ∂μ₀ := by
    refine integral_indicator_le_of_pointwise hv hint_pdf (Real.exp_pos γ).le hD hD_NP
      (fun y ↦ ?_) hFA
    rw [hD_NP_exp]
    exact indicator_sub_le_of_ge L (awgnPDFReal (idleInput (np + nc)) v) (skewedHyPEDPDF p v)
      (Real.exp γ) D y (awgnPDFReal_nonneg (idleInput (np + nc)) v y)
      (skewedHyPEDPDF_eq_exp_mul_idle hp hv y)
  have hEq : skewedHyPEDPDF p v = fun z ↦ ∑ b ∈ (Finset.univ : Finset (Fin nc → Bool)),
      w b * awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v z := by
    ext y; exact skewedHyPEDPDF_eq_sum_awgnPDFReal p v y
  rw [hEq, hsum_int D hD Finset.univ, hsum_int D_NP hD_NP Finset.univ] at hle_int
  have hcompl_eq : ∀ S : Set (Fin (np + nc) → ℝ), MeasurableSet S →
      ∑ b : Fin nc → Bool,
          w b * (awgnLaw (joinFrame (onesPreamble np) (bpskModulate b)) v).real Sᶜ =
        (∑ b : Fin nc → Bool, w b) -
          ∑ b : Fin nc → Bool,
            w b * (awgnLaw (joinFrame (onesPreamble np) (bpskModulate b)) v).real S := by
    intro S hS
    simp_rw [probReal_compl_eq_one_sub hS, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hcompl_NP, hcompl_eq D_NP hD_NP, hcompl_eq D hD, sub_le_sub_iff_left]
  exact hle_int

/-- Two-sided inclusive error rate sandwich bound (Equation (12)) specialized to the HyPED
decision rule
`hypedDecisionRule v dec γ`:
$\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}\} \le P_{\mathrm{IE}}
\le P_{\mathrm{MD}} + P_{\mathrm{CW}}$. -/
theorem inclusiveErrorRate_hypedDecisionRule_sandwich {np nc M : ℕ}
    (C : BPSKCodebook (np + nc) M) (v : ℝ≥0) (dec : (Fin (np + nc) → ℝ) → Fin M) (γ : ℝ) :
    max (missedDetectionRate C v (hypedDecisionRule v dec γ)) (syncCodewordErrorRate C v dec) ≤
        inclusiveErrorRate C v (hypedDecisionRule v dec γ) ∧
      inclusiveErrorRate C v (hypedDecisionRule v dec γ) ≤
        missedDetectionRate C v (hypedDecisionRule v dec γ) + syncCodewordErrorRate C v dec :=
  inclusiveErrorRate_jddRuleOfPair_sandwich C v _ dec

/-- Two-sided inclusive error rate sandwich bound (Equation (12)) specialized to the DAD
decision rule
`dadDecisionRule C hM dec γ`:
$\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}\} \le P_{\mathrm{IE}}
\le P_{\mathrm{MD}} + P_{\mathrm{CW}}$. -/
theorem inclusiveErrorRate_dadDecisionRule_sandwich {n M : ℕ} (C : BPSKCodebook n M)
    (hM : 0 < M) (v : ℝ≥0) (dec : (Fin n → ℝ) → Fin M) (γ : ℝ) :
    max (missedDetectionRate C v (dadDecisionRule C hM dec γ)) (syncCodewordErrorRate C v dec) ≤
        inclusiveErrorRate C v (dadDecisionRule C hM dec γ) ∧
      inclusiveErrorRate C v (dadDecisionRule C hM dec γ) ≤
        missedDetectionRate C v (dadDecisionRule C hM dec γ) + syncCodewordErrorRate C v dec := by
  rw [dadDecisionRule_def]
  exact inclusiveErrorRate_jddRuleOfPair_sandwich C v _ dec

/-! ### 4. Full BPSK codebook equivalence and Section IV operating points -/

/-- Explicit $(n, k)$ BPSK codebook of size $M = 2^k$ that modulates the $i$-th binary digit
`Nat.testBit m.val i` of each message $m \in \mathrm{Fin}(2^k)$ into BPSK symbols
$\{-1, +1\}^n$. When $k \le n$, all $2^k$ codewords are pairwise distinct. -/
def binaryIndexedCodebook (n k : ℕ) : BPSKCodebook n (2 ^ k) :=
  BPSKCodebook.ofBinary (fun (m : Fin (2 ^ k)) (i : Fin n) ↦ m.val.testBit i.val)

/-- Coordinate evaluation of `binaryIndexedCodebook`. -/
@[simp, grind =]
theorem binaryIndexedCodebook_codewords_apply (n k : ℕ) (m : Fin (2 ^ k)) (i : Fin n) :
    (binaryIndexedCodebook n k).codewords m i = bpskBit (m.val.testBit i.val) := by
  simp [binaryIndexedCodebook, BPSKCodebook.ofBinary_codewords]

/-- When $k \le n$, `binaryIndexedCodebook n k` has $2^k$ pairwise distinct BPSK codewords in
$\{-1, +1\}^n$. -/
theorem injective_binaryIndexedCodebook_codewords {n k : ℕ} (hkn : k ≤ n) :
    Function.Injective (binaryIndexedCodebook n k).codewords := by
  intro m₁ m₂ h
  ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · have hjn : j < n := lt_of_lt_of_le hj hkn
    have hcoord := congr_fun h ⟨j, hjn⟩
    rw [binaryIndexedCodebook_codewords_apply, binaryIndexedCodebook_codewords_apply] at hcoord
    exact injective_bpskBit hcoord
  · have hge : k ≤ j := not_lt.mp hj
    have h1 : m₁.val < 2 ^ j := lt_of_lt_of_le m₁.isLt (Nat.pow_le_pow_right (by norm_num) hge)
    have h2 : m₂.val < 2 ^ j := lt_of_lt_of_le m₂.isLt (Nat.pow_le_pow_right (by norm_num) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Exact identification of the symmetric ($p = 1/2$) HyPED LLR with the codebook likelihood ratio
of the full $2^{n_{\mathrm{c}}}$-codeword framed BPSK codebook
`prependPreamble (onesPreamble np) _ (binaryIndexedCodebook nc nc)`:
$\Lambda_{\mathcal{C}}(\mathbf{y}) = 2^{n_{\mathrm{c}}} \exp(\mathrm{hypedLLR}(v,
\mathbf{y}_{\mathrm{p}}, \mathbf{y}_{\mathrm{c}}))$. -/
theorem codebookLR_fullBPSK_eq_exp_hypedLLR {np nc : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (y : Fin (np + nc) → ℝ) :
    codebookLR (prependPreamble (onesPreamble np) (isBPSKVector_onesPreamble np)
        (binaryIndexedCodebook nc nc)) v y =
      (2 : ℝ) ^ nc * Real.exp (hypedLLR v (preamblePart y) (codewordPart y)) := by
  let bitMap : Fin (2 ^ nc) → (Fin nc → Bool) := fun m i ↦ m.val.testBit i.val
  have hbit_inj : Function.Injective bitMap := by
    intro m₁ m₂ h
    apply injective_binaryIndexedCodebook_codewords (le_refl nc)
    ext i
    rw [binaryIndexedCodebook_codewords_apply, binaryIndexedCodebook_codewords_apply]
    exact congr_arg bpskBit (congr_fun h i)
  have hbit_bij : Function.Bijective bitMap := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hbit_inj, by simp⟩
  have hsum_eq :
      (∑ m : Fin (2 ^ nc),
          awgnPDFReal ((prependPreamble (onesPreamble np) (isBPSKVector_onesPreamble np)
            (binaryIndexedCodebook nc nc)).codewords m) v y) =
        (2 : ℝ) ^ nc * skewedHyPEDPDF (1 / 2) v y := by
    rw [skewedHyPEDPDF_eq_sum_awgnPDFReal (1 / 2) v y, Finset.mul_sum]
    have hweight : ∀ b : Fin nc → Bool,
        (2 : ℝ) ^ nc * (∏ i : Fin nc, if b i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 := fun b ↦ by
      have hhalf : ∀ i : Fin nc, (if b i then (1 / 2 : ℝ) else 1 - 1 / 2) = (1 / 2 : ℝ) := by
        intro i; cases b i <;> norm_num
      simp_rw [hhalf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    have hreidx := Fintype.sum_bijective bitMap hbit_bij
      (fun m : Fin (2 ^ nc) ↦ awgnPDFReal (joinFrame (onesPreamble np)
        ((binaryIndexedCodebook nc nc).codewords m)) v y)
      (fun b : Fin nc → Bool ↦
        awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v y)
      (fun m ↦ by
        congr 2
        ext i
        simp [bitMap, bpskModulate_apply])
    calc ∑ m : Fin (2 ^ nc),
            awgnPDFReal ((prependPreamble (onesPreamble np) (isBPSKVector_onesPreamble np)
              (binaryIndexedCodebook nc nc)).codewords m) v y
        = ∑ b : Fin nc → Bool,
            awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v y := by
          simpa only [prependPreamble_codewords] using hreidx
      _ = ∑ b : Fin nc → Bool, (2 : ℝ) ^ nc *
            ((∏ i : Fin nc, if b i then (1 / 2 : ℝ) else 1 - 1 / 2) *
              awgnPDFReal (joinFrame (onesPreamble np) (bpskModulate b)) v y) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← mul_assoc, hweight b, one_mul]
  have hp_half : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  rw [codebookLR_def, hsum_eq, skewedHyPEDPDF_eq_exp_mul_idle hp_half hv y, skewedHyPEDLLR_half,
    ← mul_assoc, mul_div_cancel_right₀ _ (awgnPDFReal_pos (idleInput (np + nc)) hv y).ne']

/-- **Neyman–Pearson Optimality of the Symmetric HyPED Decision Rule** (Section III.C, `main.tex`
lines 488–497): for the full uniform BPSK payload codebook
`C := prependPreamble (onesPreamble np) _ (binaryIndexedCodebook nc nc)` of size
$2^{n_{\mathrm{c}}}$, `hypedDecisionRule v dec γ` minimizes `missedDetectionRate C v` over all
measurable JDD decision rules `rule` whose `falseAlarmRate v rule` does not exceed
`falseAlarmRate v (hypedDecisionRule v dec γ)`. -/
theorem neymanPearson_hypedDecisionRule {np nc : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ)
    (dec : (Fin (np + nc) → ℝ) → Fin (2 ^ nc))
    (hdec : ∀ m : Fin (2 ^ nc), MeasurableSet {y | dec y = m})
    (rule : JDDDecisionRule (np + nc) (2 ^ nc))
    (hmeas : ∀ m : Fin (2 ^ nc), MeasurableSet {y | rule y = some m})
    (hFA : falseAlarmRate v rule ≤ falseAlarmRate v (hypedDecisionRule v dec γ)) :
    let C := prependPreamble (onesPreamble np) (isBPSKVector_onesPreamble np)
      (binaryIndexedCodebook nc nc)
    missedDetectionRate C v (hypedDecisionRule v dec γ) ≤ missedDetectionRate C v rule := by
  intro C
  let γ_lr : ℝ := (2 : ℝ) ^ nc * Real.exp γ
  have hγ_lr : 0 ≤ γ_lr := by positivity
  let _ : DecidablePred (· ∈ {y : Fin (np + nc) → ℝ | γ_lr ≤ codebookLR C v y}) :=
    fun _ ↦ Classical.propDecidable _
  have hiff : ∀ y : Fin (np + nc) → ℝ,
      y ∈ {y : Fin (np + nc) → ℝ | γ_lr ≤ codebookLR C v y} ↔
        γ ≤ hypedLLR v (preamblePart y) (codewordPart y) := fun y ↦ by
    simp only [mem_ofPred_eq, γ_lr, C, codebookLR_fullBPSK_eq_exp_hypedLLR hv y]
    rw [mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ nc), Real.exp_le_exp]
  have hrule_eq : jddRuleOfPair {y | γ_lr ≤ codebookLR C v y} dec =
      hypedDecisionRule v dec γ := by
    funext y
    rw [jddRuleOfPair_apply, hypedDecisionRule_apply]
    by_cases h : γ ≤ hypedLLR v (preamblePart y) (codewordPart y)
    · have hy : y ∈ {y : Fin (np + nc) → ℝ | γ_lr ≤ codebookLR C v y} := (hiff y).mpr h
      simp [h, hy]
    · have hy : y ∉ {y : Fin (np + nc) → ℝ | γ_lr ≤ codebookLR C v y} := fun hmem ↦
        h ((hiff y).mp hmem)
      simp [h, hy]
  have hFA_lr : falseAlarmRate v rule ≤
      falseAlarmRate v (jddRuleOfPair {y | γ_lr ≤ codebookLR C v y} dec) := by
    rwa [hrule_eq]
  have hNP : missedDetectionRate C v (jddRuleOfPair {y | γ_lr ≤ codebookLR C v y} dec) ≤
      missedDetectionRate C v rule :=
    neymanPearson_codebookLR_jddDecisionRule C hv hγ_lr dec hdec rule hmeas hFA_lr
  rwa [hrule_eq] at hNP

/-- **HyPED Dominates Pure Preamble-Based Detection** (Section III.C, third remark, `main.tex`
line 509): for the full uniform BPSK payload codebook
`C := prependPreamble (onesPreamble np) _ (binaryIndexedCodebook nc nc)`, any preamble-only
measurable detection region `Dp : Set (Fin np → ℝ)` lifted to the full frame via `preamblePart`
cannot achieve a strictly lower missed-detection rate than `hypedDecisionRule v dec γ` at the same
or lower false-alarm rate. -/
theorem neymanPearson_hypedDecisionRule_le_preamble {np nc : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ)
    (dec : (Fin (np + nc) → ℝ) → Fin (2 ^ nc))
    (hdec : ∀ m : Fin (2 ^ nc), MeasurableSet {y | dec y = m})
    (Dp : Set (Fin np → ℝ)) (hDp : MeasurableSet Dp)
    (hFA :
      let _ : DecidablePred (· ∈ (preamblePart (np := np) (nc := nc) ⁻¹' Dp)) :=
        fun _ ↦ Classical.propDecidable _
      falseAlarmRate v (jddRuleOfPair (preamblePart (np := np) (nc := nc) ⁻¹' Dp) dec) ≤
        falseAlarmRate v (hypedDecisionRule v dec γ)) :
    let _ : DecidablePred (· ∈ (preamblePart (np := np) (nc := nc) ⁻¹' Dp)) :=
      fun _ ↦ Classical.propDecidable _
    let C := prependPreamble (onesPreamble np) (isBPSKVector_onesPreamble np)
      (binaryIndexedCodebook nc nc)
    missedDetectionRate C v (hypedDecisionRule v dec γ) ≤
      missedDetectionRate C v (jddRuleOfPair (preamblePart (np := np) (nc := nc) ⁻¹' Dp) dec) := by
  classical
  let rulePre := jddRuleOfPair (preamblePart (np := np) (nc := nc) ⁻¹' Dp) dec
  have hmeas_pre : ∀ m : Fin (2 ^ nc), MeasurableSet {y | rulePre y = some m} := fun m ↦ by
    simp only [rulePre, jddRuleOfPair_eq_some_iff]
    exact (hDp.preimage measurable_preamblePart).inter (hdec m)
  exact neymanPearson_hypedDecisionRule hv γ dec hdec rulePre hmeas_pre hFA

end Papers.arxiv_2409_01119
