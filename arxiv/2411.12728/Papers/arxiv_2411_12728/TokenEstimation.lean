module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Sivan, Misha Tsodyks, "Information
   Theory of Meaningful Communication", arXiv:2411.12728 (v1), https://arxiv.org/abs/2411.12728v1,
   DOI: https://doi.org/10.1073/pnas.2502353122. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12728.SemanticDecomposition

/-!
# Token-Level Autoregressive Factorization and Prompt-Conditioned Estimation

Formalization of token-level autoregressive factorization, clause token-span probabilities and
token-to-clause information additivity, prompt-conditioned wording and semantic information
estimators, exact sign characterizations for negative semantic information estimates, expected
fixed-prompt KL divergence versus meaning-fiber conditioning contrast, and an explicit 2-token
negative-estimate witness.

## Main declarations

- `tokenSeqPMF`, `tokenSeqPMF_def`, `tokenSeqPMF_apply`, `tokenInfo`, `tokenInfo_def`,
  `tokenInfo_nonneg`, `tokenSeqInfo_eq_sum`: token-level autoregressive sequence distribution,
  conditional token information, and token-level chain rule.
- `spanProb`, `spanProb_def`, `spanProb_empty`, `spanProb_ne_zero`, `spanProb_le_one`,
  `spanProb_ne_top`, `clauseTokenInfo`, `clauseTokenInfo_def`, `clauseTokenInfo_nonneg`,
  `clauseTokenInfo_eq_probInfo_spanProb`, `sum_clauseTokenInfo_eq_tokenSeqInfo`: clause token
  spans, span probability bounds, and token-to-clause additivity across partitions.
- `estimatedWordingInfo`, `estimatedWordingInfo_def`, `estimatedSemanticInfo`,
  `estimatedSemanticInfo_def`, `estimatedSemanticInfo_eq_logb_div`,
  `estimatedSemanticInfo_nonneg_iff`, `estimatedSemanticInfo_neg_iff`,
  `estimatedSemanticInfo_eq_zero_iff`, `sum_estimatedSemanticInfo_eq_sub`: prompt-conditioned
  wording and semantic information estimators and exact log-ratio sign characterizations.
- `expected_fixedPrompt_diff_eq_neg_kl`, `expected_fixedPrompt_diff_nonpos`,
  `expected_meaning_fiber_diff_nonneg`: expected fixed-prompt negative KL divergence identity
  versus nonnegative meaning-fiber conditioning contrast.
- `exists_negative_estimatedSemanticInfo_witness`: explicit 2-token autoregressive witness where
  paraphrase-prompt conditioning decreases token `1` probability from `3 / 4` to `1 / 2` and
  produces strictly negative estimated semantic information.

## Source correspondence

In `info_narrative.tex` (`arXiv:2411.12728v1`, Appendix B,
`\label{si:sem_info}` and `\label{sec:cond_probs}`):
- `\label{sec:cond_probs}`: `tokenSeqPMF`, `tokenInfo`, `tokenSeqInfo_eq_sum`, `spanProb`,
  `clauseTokenInfo`, `clauseTokenInfo_eq_probInfo_spanProb`,
  `sum_clauseTokenInfo_eq_tokenSeqInfo`.
- `\label{si:sem_info}`: `estimatedWordingInfo`, `estimatedSemanticInfo`,
  `estimatedSemanticInfo_eq_logb_div`, `estimatedSemanticInfo_nonneg_iff`,
  `estimatedSemanticInfo_neg_iff`, `estimatedSemanticInfo_eq_zero_iff`,
  `sum_estimatedSemanticInfo_eq_sub`, `expected_fixedPrompt_diff_eq_neg_kl`,
  `expected_fixedPrompt_diff_nonpos`, `expected_meaning_fiber_diff_nonneg`,
  `exists_negative_estimatedSemanticInfo_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2411_12728

/-! ### 1. Autoregressive token factorization -/

section TokenFactorization

variable {Token : Type*} {K : ℕ}

/-- Joint token-sequence probability mass function induced by an autoregressive token transition
kernel `tokStep` starting from begin-of-sequence token `bos`. -/
def tokenSeqPMF
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token) :
    PMF (Fin K → Token) :=
  autoregressiveNarrativePMF (fun j h ↦ tokStep j bos h)

/-- Definitional unfolding of `tokenSeqPMF`. -/
lemma tokenSeqPMF_def
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token) :
    tokenSeqPMF tokStep bos = autoregressiveNarrativePMF (fun j h ↦ tokStep j bos h) := rfl

/-- Pointwise product factorization of `tokenSeqPMF tokStep bos` at token sequence `tokens`. -/
@[simp, grind =] lemma tokenSeqPMF_apply
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) :
    tokenSeqPMF tokStep bos tokens =
      ∏ j : Fin K, tokStep j bos (prefixTuple tokens j) (tokens j) :=
  autoregressiveNarrativePMF_apply (fun j h ↦ tokStep j bos h) tokens

/-- Base-`b` conditional token information $-\log_b P(x_j \mid \mathrm{bos}, x_{<j})$ at token
index `j : Fin K` in token sequence `tokens`. -/
def tokenInfo (b : ℝ)
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (j : Fin K) : ℝ :=
  probInfo b (tokStep j bos (prefixTuple tokens j) (tokens j))

/-- Definitional unfolding of `tokenInfo`. -/
lemma tokenInfo_def (b : ℝ)
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (j : Fin K) :
    tokenInfo b tokStep bos tokens j =
      probInfo b (tokStep j bos (prefixTuple tokens j) (tokens j)) := rfl

/-- Conditional token information is nonnegative for `1 < b` when the conditional token mass is
nonzero. -/
lemma tokenInfo_nonneg {b : ℝ}
    {tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token}
    {bos : Token} {tokens : Fin K → Token} {j : Fin K} (hb : 1 < b)
    (hj : tokStep j bos (prefixTuple tokens j) (tokens j) ≠ 0) :
    0 ≤ tokenInfo b tokStep bos tokens j :=
  probInfo_nonneg hb hj ((tokStep j bos (prefixTuple tokens j)).coe_le_one (tokens j))

/-- **Token-level autoregressive chain rule**: for `1 < b` and a token sequence `tokens` whose
conditional token probabilities are all nonzero, total sequence information equals the sum of
conditional token informations. -/
theorem tokenSeqInfo_eq_sum {b : ℝ} (hb : 1 < b)
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token)
    (htokens : ∀ j : Fin K, tokStep j bos (prefixTuple tokens j) (tokens j) ≠ 0) :
    narrativeInfo b (tokenSeqPMF tokStep bos) tokens =
      ∑ j : Fin K, tokenInfo b tokStep bos tokens j := by
  rw [tokenSeqPMF_def,
    narrativeInfo_autoregressive_eq_sum hb (fun j h ↦ tokStep j bos h) tokens htokens]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [clauseInfo_def, tokenInfo_def]

end TokenFactorization

/-! ### 2. Clause token spans and token-to-clause additivity -/

section ClauseTokenSpans

variable {Token : Type*} {K : ℕ}

/-- Conditional span probability $\prod_{j \in S} P(x_j \mid \mathrm{bos}, x_{<j})$ of a token
index span `S : Finset (Fin K)` in `tokens`. -/
def spanProb
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K)) : ℝ≥0∞ :=
  ∏ j ∈ S, tokStep j bos (prefixTuple tokens j) (tokens j)

/-- Definitional unfolding of `spanProb`. -/
lemma spanProb_def
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K)) :
    spanProb tokStep bos tokens S =
      ∏ j ∈ S, tokStep j bos (prefixTuple tokens j) (tokens j) := rfl

/-- Span probability over the empty token span `∅` equals `1`. -/
@[simp] lemma spanProb_empty
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) :
    spanProb tokStep bos tokens ∅ = 1 := by
  simp [spanProb_def]

/-- Span probability `spanProb tokStep bos tokens S` is nonzero whenever every token in `S` has
nonzero conditional probability. -/
lemma spanProb_ne_zero
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K))
    (hS : ∀ j ∈ S, tokStep j bos (prefixTuple tokens j) (tokens j) ≠ 0) :
    spanProb tokStep bos tokens S ≠ 0 := by
  rw [spanProb_def, Finset.prod_ne_zero_iff]
  exact hS

/-- Span probability `spanProb tokStep bos tokens S` never exceeds `1`. -/
lemma spanProb_le_one
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K)) :
    spanProb tokStep bos tokens S ≤ 1 := by
  rw [spanProb_def]
  exact Finset.prod_le_one fun j _ ↦ (tokStep j bos (prefixTuple tokens j)).coe_le_one (tokens j)

/-- Span probability `spanProb tokStep bos tokens S` is finite (`≠ ⊤`). -/
lemma spanProb_ne_top
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K)) :
    spanProb tokStep bos tokens S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (spanProb_le_one tokStep bos tokens S)

/-- Base-`b` token-span clause information $\sum_{j \in S} I_{x,j}$ summed over token indices `S`
belonging to a clause. -/
def clauseTokenInfo (b : ℝ)
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K)) : ℝ :=
  ∑ j ∈ S, tokenInfo b tokStep bos tokens j

/-- Definitional unfolding of `clauseTokenInfo`. -/
lemma clauseTokenInfo_def (b : ℝ)
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K)) :
    clauseTokenInfo b tokStep bos tokens S = ∑ j ∈ S, tokenInfo b tokStep bos tokens j := rfl

/-- Token-span clause information is nonnegative for `1 < b` when every token in `S` has nonzero
conditional probability. -/
lemma clauseTokenInfo_nonneg {b : ℝ} (hb : 1 < b)
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K))
    (hS : ∀ j ∈ S, tokStep j bos (prefixTuple tokens j) (tokens j) ≠ 0) :
    0 ≤ clauseTokenInfo b tokStep bos tokens S := by
  rw [clauseTokenInfo_def]
  exact Finset.sum_nonneg fun j hj ↦ tokenInfo_nonneg hb (hS j hj)

/-- For `1 < b` and nonzero conditional token probabilities on `S`, summing conditional token
informations over `S` equals `probInfo b (spanProb tokStep bos tokens S)`. -/
theorem clauseTokenInfo_eq_probInfo_spanProb {b : ℝ} (hb : 1 < b)
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K))
    (hS : ∀ j ∈ S, tokStep j bos (prefixTuple tokens j) (tokens j) ≠ 0) :
    clauseTokenInfo b tokStep bos tokens S = probInfo b (spanProb tokStep bos tokens S) := by
  rw [clauseTokenInfo_def, spanProb_def,
    probInfo_prod hb S (fun j ↦ tokStep j bos (prefixTuple tokens j) (tokens j))
      hS fun j _ ↦ (tokStep j bos (prefixTuple tokens j)).apply_ne_top (tokens j)]
  exact Finset.sum_congr rfl fun j _ ↦ (tokenInfo_def b tokStep bos tokens j).symm

/-- **Token-to-clause additivity**: for any disjoint partition `span : Fin L → Finset (Fin K)`
covering all `K` token positions, summing `clauseTokenInfo` across all `L` clause spans recovers
total sequence information `narrativeInfo b (tokenSeqPMF tokStep bos) tokens`. -/
theorem sum_clauseTokenInfo_eq_tokenSeqInfo {L : ℕ} {b : ℝ} (hb : 1 < b)
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token)
    (htokens : ∀ j : Fin K, tokStep j bos (prefixTuple tokens j) (tokens j) ≠ 0)
    (span : Fin L → Finset (Fin K)) (hdisj : Pairwise (Disjoint on span))
    (huniv : Finset.univ.biUnion span = Finset.univ) :
    ∑ i : Fin L, clauseTokenInfo b tokStep bos tokens (span i) =
      narrativeInfo b (tokenSeqPMF tokStep bos) tokens := by
  simp_rw [clauseTokenInfo_def]
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij), huniv,
    tokenSeqInfo_eq_sum hb tokStep bos tokens htokens]

end ClauseTokenSpans

/-! ### 3. Prompt-conditioned wording estimator and negative-estimate characterization -/

section PromptEstimator

variable {Token : Type*} {K : ℕ}

/-- Prompt-conditioned token-span wording information estimator
$\hat{I}_W(S) = \sum_{j \in S} I_{x,j}^{\mathrm{prompt}}$ computed from conditional token
probabilities under a paraphrase-constraining prompt kernel `tokStepPrompt` and initial token
`promptPrefix`. -/
def estimatedWordingInfo (b : ℝ)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token) (S : Finset (Fin K)) : ℝ :=
  clauseTokenInfo b tokStepPrompt promptPrefix tokens S

/-- Definitional unfolding of `estimatedWordingInfo`. -/
lemma estimatedWordingInfo_def (b : ℝ)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token) (S : Finset (Fin K)) :
    estimatedWordingInfo b tokStepPrompt promptPrefix tokens S =
      clauseTokenInfo b tokStepPrompt promptPrefix tokens S := rfl

/-- Prompt-conditioned token-span semantic information estimator
$\hat{I}_M(S) = I_{\mathrm{orig}}(S) - \hat{I}_W(S)$ comparing original-context token-span
information against prompt-conditioned wording information. -/
def estimatedSemanticInfo (b : ℝ)
    (tokStepOrig : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (origPrefix : Token)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token) (S : Finset (Fin K)) : ℝ :=
  clauseTokenInfo b tokStepOrig origPrefix tokens S -
    estimatedWordingInfo b tokStepPrompt promptPrefix tokens S

/-- Definitional unfolding of `estimatedSemanticInfo`. -/
lemma estimatedSemanticInfo_def (b : ℝ)
    (tokStepOrig : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (origPrefix : Token)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token) (S : Finset (Fin K)) :
    estimatedSemanticInfo b tokStepOrig origPrefix tokStepPrompt promptPrefix tokens S =
      clauseTokenInfo b tokStepOrig origPrefix tokens S -
        estimatedWordingInfo b tokStepPrompt promptPrefix tokens S := rfl

private lemma spanProb_toReal_pos
    (tokStep : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token) (bos : Token)
    (tokens : Fin K → Token) (S : Finset (Fin K))
    (hS : ∀ j ∈ S, tokStep j bos (prefixTuple tokens j) (tokens j) ≠ 0) :
    0 < (spanProb tokStep bos tokens S).toReal :=
  ENNReal.toReal_pos (spanProb_ne_zero tokStep bos tokens S hS)
    (spanProb_ne_top tokStep bos tokens S)

/-- Log-likelihood-ratio formula for the prompt-conditioned semantic information estimator on span
`S`: $\hat{I}_M(S) = \log_b \bigl(P_{\mathrm{prompt}}(S) / P_{\mathrm{orig}}(S)\bigr)$ for
`1 < b` and nonzero conditional token probabilities on `S`. -/
theorem estimatedSemanticInfo_eq_logb_div {b : ℝ} (hb : 1 < b)
    (tokStepOrig : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (origPrefix : Token)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token) (S : Finset (Fin K))
    (hOrig : ∀ j ∈ S, tokStepOrig j origPrefix (prefixTuple tokens j) (tokens j) ≠ 0)
    (hPrompt : ∀ j ∈ S, tokStepPrompt j promptPrefix (prefixTuple tokens j) (tokens j) ≠ 0) :
    estimatedSemanticInfo b tokStepOrig origPrefix tokStepPrompt promptPrefix tokens S =
      Real.logb b
        ((spanProb tokStepPrompt promptPrefix tokens S).toReal /
          (spanProb tokStepOrig origPrefix tokens S).toReal) := by
  have hp0 : 0 < (spanProb tokStepOrig origPrefix tokens S).toReal :=
    spanProb_toReal_pos tokStepOrig origPrefix tokens S hOrig
  have hp1 : 0 < (spanProb tokStepPrompt promptPrefix tokens S).toReal :=
    spanProb_toReal_pos tokStepPrompt promptPrefix tokens S hPrompt
  have hlogb : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [estimatedSemanticInfo_def, estimatedWordingInfo_def,
    clauseTokenInfo_eq_probInfo_spanProb hb tokStepOrig origPrefix tokens S hOrig,
    clauseTokenInfo_eq_probInfo_spanProb hb tokStepPrompt promptPrefix tokens S hPrompt,
    probInfo_def, probInfo_def, Real.logb, Real.logb, Real.logb,
    Real.log_div hp1.ne' hp0.ne']
  field_simp [hlogb]
  ring

/-- Nonnegativity characterization of `estimatedSemanticInfo`: for `1 < b` and nonzero token
probabilities on `S`, `0 ≤ estimatedSemanticInfo ...` holds iff the prompt-conditioned span
probability is at least the original span probability. -/
theorem estimatedSemanticInfo_nonneg_iff {b : ℝ} (hb : 1 < b)
    (tokStepOrig : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (origPrefix : Token)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token) (S : Finset (Fin K))
    (hOrig : ∀ j ∈ S, tokStepOrig j origPrefix (prefixTuple tokens j) (tokens j) ≠ 0)
    (hPrompt : ∀ j ∈ S, tokStepPrompt j promptPrefix (prefixTuple tokens j) (tokens j) ≠ 0) :
    0 ≤ estimatedSemanticInfo b tokStepOrig origPrefix tokStepPrompt promptPrefix tokens S ↔
      spanProb tokStepOrig origPrefix tokens S ≤
        spanProb tokStepPrompt promptPrefix tokens S := by
  have hp0 : 0 < (spanProb tokStepOrig origPrefix tokens S).toReal :=
    spanProb_toReal_pos tokStepOrig origPrefix tokens S hOrig
  have hp1 : 0 < (spanProb tokStepPrompt promptPrefix tokens S).toReal :=
    spanProb_toReal_pos tokStepPrompt promptPrefix tokens S hPrompt
  rw [estimatedSemanticInfo_eq_logb_div hb tokStepOrig origPrefix tokStepPrompt promptPrefix
    tokens S hOrig hPrompt, Real.logb, le_div_iff₀ (Real.log_pos hb), zero_mul,
    Real.log_nonneg_iff (div_pos hp1 hp0), one_le_div hp0,
    ENNReal.toReal_le_toReal (spanProb_ne_top tokStepOrig origPrefix tokens S)
      (spanProb_ne_top tokStepPrompt promptPrefix tokens S)]

/-- Strict negativity characterization of `estimatedSemanticInfo`: for `1 < b` and nonzero token
probabilities on `S`, `estimatedSemanticInfo ... < 0` holds iff conditioning on the prompt
strictly decreases the span probability (`spanProb_prompt < spanProb_orig`). -/
theorem estimatedSemanticInfo_neg_iff {b : ℝ} (hb : 1 < b)
    (tokStepOrig : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (origPrefix : Token)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token) (S : Finset (Fin K))
    (hOrig : ∀ j ∈ S, tokStepOrig j origPrefix (prefixTuple tokens j) (tokens j) ≠ 0)
    (hPrompt : ∀ j ∈ S, tokStepPrompt j promptPrefix (prefixTuple tokens j) (tokens j) ≠ 0) :
    estimatedSemanticInfo b tokStepOrig origPrefix tokStepPrompt promptPrefix tokens S < 0 ↔
      spanProb tokStepPrompt promptPrefix tokens S <
        spanProb tokStepOrig origPrefix tokens S := by
  have hp0 : 0 < (spanProb tokStepOrig origPrefix tokens S).toReal :=
    spanProb_toReal_pos tokStepOrig origPrefix tokens S hOrig
  have hp1 : 0 < (spanProb tokStepPrompt promptPrefix tokens S).toReal :=
    spanProb_toReal_pos tokStepPrompt promptPrefix tokens S hPrompt
  rw [estimatedSemanticInfo_eq_logb_div hb tokStepOrig origPrefix tokStepPrompt promptPrefix
    tokens S hOrig hPrompt, Real.logb, div_lt_iff₀ (Real.log_pos hb), zero_mul,
    Real.log_neg_iff (div_pos hp1 hp0), div_lt_one hp0,
    ENNReal.toReal_lt_toReal (spanProb_ne_top tokStepPrompt promptPrefix tokens S)
      (spanProb_ne_top tokStepOrig origPrefix tokens S)]

/-- Vanishing characterization of `estimatedSemanticInfo`: for `1 < b` and nonzero token
probabilities on `S`, `estimatedSemanticInfo ... = 0` holds iff the original and
prompt-conditioned span probabilities are equal. -/
theorem estimatedSemanticInfo_eq_zero_iff {b : ℝ} (hb : 1 < b)
    (tokStepOrig : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (origPrefix : Token)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token) (S : Finset (Fin K))
    (hOrig : ∀ j ∈ S, tokStepOrig j origPrefix (prefixTuple tokens j) (tokens j) ≠ 0)
    (hPrompt : ∀ j ∈ S, tokStepPrompt j promptPrefix (prefixTuple tokens j) (tokens j) ≠ 0) :
    estimatedSemanticInfo b tokStepOrig origPrefix tokStepPrompt promptPrefix tokens S = 0 ↔
      spanProb tokStepOrig origPrefix tokens S =
        spanProb tokStepPrompt promptPrefix tokens S := by
  have hp0 : 0 < (spanProb tokStepOrig origPrefix tokens S).toReal :=
    spanProb_toReal_pos tokStepOrig origPrefix tokens S hOrig
  have hp1 : 0 < (spanProb tokStepPrompt promptPrefix tokens S).toReal :=
    spanProb_toReal_pos tokStepPrompt promptPrefix tokens S hPrompt
  have hdiv_pos : 0 < (spanProb tokStepPrompt promptPrefix tokens S).toReal /
      (spanProb tokStepOrig origPrefix tokens S).toReal := div_pos hp1 hp0
  rw [estimatedSemanticInfo_eq_logb_div hb tokStepOrig origPrefix tokStepPrompt promptPrefix
    tokens S hOrig hPrompt, Real.logb, div_eq_zero_iff, or_iff_left (Real.log_pos hb).ne',
    Real.log_eq_zero]
  simp only [hdiv_pos.ne', show _ ≠ (-1 : ℝ) by linarith, false_or, or_false,
    div_eq_one_iff_eq hp0.ne',
    ENNReal.toReal_eq_toReal_iff' (spanProb_ne_top tokStepPrompt promptPrefix tokens S)
      (spanProb_ne_top tokStepOrig origPrefix tokens S),
    eq_comm]

/-- Across any disjoint partition `span : Fin L → Finset (Fin K)` covering all `K` token
positions, summing `estimatedSemanticInfo` over all `L` clause spans equals total original
sequence information minus total prompt-conditioned sequence information. -/
theorem sum_estimatedSemanticInfo_eq_sub {L : ℕ} {b : ℝ} (hb : 1 < b)
    (tokStepOrig : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (origPrefix : Token)
    (tokStepPrompt : ∀ j : Fin K, Token → (Fin j.1 → Token) → PMF Token)
    (promptPrefix : Token) (tokens : Fin K → Token)
    (hOrig : ∀ j : Fin K, tokStepOrig j origPrefix (prefixTuple tokens j) (tokens j) ≠ 0)
    (hPrompt : ∀ j : Fin K, tokStepPrompt j promptPrefix (prefixTuple tokens j) (tokens j) ≠ 0)
    (span : Fin L → Finset (Fin K)) (hdisj : Pairwise (Disjoint on span))
    (huniv : Finset.univ.biUnion span = Finset.univ) :
    ∑ i : Fin L, estimatedSemanticInfo b tokStepOrig origPrefix tokStepPrompt promptPrefix
        tokens (span i) =
      narrativeInfo b (tokenSeqPMF tokStepOrig origPrefix) tokens -
        narrativeInfo b (tokenSeqPMF tokStepPrompt promptPrefix) tokens := by
  simp_rw [estimatedSemanticInfo_def, estimatedWordingInfo_def]
  rw [Finset.sum_sub_distrib,
    sum_clauseTokenInfo_eq_tokenSeqInfo hb tokStepOrig origPrefix tokens hOrig span hdisj huniv,
    sum_clauseTokenInfo_eq_tokenSeqInfo hb tokStepPrompt promptPrefix tokens hPrompt span hdisj
      huniv]

end PromptEstimator

/-! ### 4. Expected fixed-prompt KL divergence versus meaning-fiber conditioning contrast -/

section FixedPromptVsMeaningFiber

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ i, (μ i).toReal = 1 := by
  have h : ∑ i, μ i = 1 := (tsum_fintype fun i ↦ μ i).symm.trans μ.tsum_coe
  rw [← ENNReal.toReal_sum fun i _ ↦ μ.apply_ne_top i, h, ENNReal.toReal_one]

/-- **Expected fixed-prompt information difference**: for a finite clause alphabet `Clause`, base
`1 < b`, and distributions `p q : PMF Clause` with `p.support ⊆ q.support`, the `p`-expected
difference between `probInfo b (p C)` and `probInfo b (q C)` equals
`-discreteKLDiv p q / log b`. -/
theorem expected_fixedPrompt_diff_eq_neg_kl {Clause : Type*} [Fintype Clause]
    {b : ℝ} (hb : 1 < b) (p q : PMF Clause) (hsupp : ∀ C, q C = 0 → p C = 0) :
    ∑ C : Clause, (p C).toReal * (probInfo b (p C) - probInfo b (q C)) =
      -(InformationTheory.discreteKLDiv (fun C ↦ (p C).toReal) (fun C ↦ (q C).toReal)) /
        Real.log b := by
  have hb_log : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hp0 : p C = 0
  · simp [hp0]
  · have hq0 : q C ≠ 0 := mt (hsupp C) hp0
    have hp_pos : 0 < (p C).toReal := ENNReal.toReal_pos hp0 (p.apply_ne_top C)
    have hq_pos : 0 < (q C).toReal := ENNReal.toReal_pos hq0 (q.apply_ne_top C)
    rw [probInfo_def, probInfo_def, Real.logb, Real.logb,
      Real.log_div hp_pos.ne' hq_pos.ne']
    field_simp [hb_log]
    ring

/-- **Nonpositivity of expected fixed-prompt information difference**: conditioning on any fixed
external clause distribution `q` (with `p.support ⊆ q.support`) yields a nonpositive expected
information difference for `1 < b`. -/
theorem expected_fixedPrompt_diff_nonpos {Clause : Type*} [Fintype Clause]
    {b : ℝ} (hb : 1 < b) (p q : PMF Clause) (hsupp : ∀ C, q C = 0 → p C = 0) :
    ∑ C : Clause, (p C).toReal * (probInfo b (p C) - probInfo b (q C)) ≤ 0 := by
  have hsupp_real : ∀ C, (q C).toReal = 0 → (p C).toReal = 0 := fun C hqC ↦ by
    have hq0 : q C = 0 :=
      ((ENNReal.toReal_eq_zero_iff (q C)).1 hqC).resolve_right (q.apply_ne_top C)
    simp [hsupp C hq0]
  rw [expected_fixedPrompt_diff_eq_neg_kl hb p q hsupp, neg_div, neg_nonpos]
  exact div_nonneg
    (InformationTheory.discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal_eq_one p) (pmf_sum_toReal_eq_one q)
      hsupp_real)
    (Real.log_pos hb).le

/-- **Nonnegativity of expected meaning-fiber information difference**: in contrast to fixed-prompt
conditioning, conditioning each clause `C` on its own meaning fiber `meaningOf C` yields a
nonnegative expected information difference for `1 < b`. -/
theorem expected_meaning_fiber_diff_nonneg {Clause Meaning : Type*} [Fintype Clause]
    {b : ℝ} (hb : 1 < b) (p : PMF Clause) (meaningOf : Clause → Meaning) :
    0 ≤ ∑ C : Clause, (p C).toReal * (probInfo b (p C) - wordingInfo b p meaningOf C) := by
  refine Finset.sum_nonneg fun C _ ↦ ?_
  by_cases hC : p C = 0
  · simp [hC]
  · rw [← semanticInfo_eq_sub hb p meaningOf hC]
    exact mul_nonneg ENNReal.toReal_nonneg (semanticInfo_nonneg hb p meaningOf hC)

end FixedPromptVsMeaningFiber

/-! ### 5. Non-degenerate negative-estimator token witness -/

section Witness

private def witnessStep0Weights (t : Fin 2) : ℝ :=
  if t = 0 then 1 / 2 else 1 / 2

private lemma witnessStep0Weights_nonneg (t : Fin 2) : 0 ≤ witnessStep0Weights t := by
  fin_cases t <;> norm_num [witnessStep0Weights]

private def witnessStep0PMF : PMF (Fin 2) :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal (witnessStep0Weights t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ witnessStep0Weights_nonneg t,
      Fin.sum_univ_two]
    norm_num [witnessStep0Weights])

private def witnessStep1Weights (prefixTok : Fin 2) (h : Fin 1 → Fin 2) (t : Fin 2) : ℝ :=
  if prefixTok = 0 then
    if h 0 = 0 then (if t = 0 then 1 / 4 else 3 / 4) else (if t = 0 then 1 / 2 else 1 / 2)
  else
    if h 0 = 0 then (if t = 0 then 1 / 2 else 1 / 2) else (if t = 0 then 3 / 4 else 1 / 4)

private lemma witnessStep1Weights_nonneg (prefixTok : Fin 2) (h : Fin 1 → Fin 2) (t : Fin 2) :
    0 ≤ witnessStep1Weights prefixTok h t := by
  dsimp only [witnessStep1Weights]
  split_ifs <;> norm_num

private def witnessStep1PMF (prefixTok : Fin 2) (h : Fin 1 → Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal (witnessStep1Weights prefixTok h t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ witnessStep1Weights_nonneg prefixTok h t,
      Fin.sum_univ_two]
    dsimp only [witnessStep1Weights]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    split_ifs <;> norm_num)

private def witnessTokStep : ∀ j : Fin 2, Fin 2 → (Fin j.1 → Fin 2) → PMF (Fin 2)
  | 0, _, _ => witnessStep0PMF
  | 1, prefixTok, h => witnessStep1PMF prefixTok h

private def witnessTokens : Fin 2 → Fin 2
  | 0 => 0
  | 1 => 1

/-- Explicit 2-token (`K = 2`) autoregressive witness over `Fin 2` tokens where conditioning on a
paraphrase prompt decreases the conditional probability of token `1` from `3 / 4` to `1 / 2`,
producing strictly negative `estimatedSemanticInfo` in base `2`. -/
theorem exists_negative_estimatedSemanticInfo_witness :
    ∃ (tokStepOrig : ∀ j : Fin 2, Fin 2 → (Fin j.1 → Fin 2) → PMF (Fin 2))
      (origPrefix : Fin 2)
      (tokStepPrompt : ∀ j : Fin 2, Fin 2 → (Fin j.1 → Fin 2) → PMF (Fin 2))
      (promptPrefix : Fin 2)
      (tokens : Fin 2 → Fin 2)
      (S : Finset (Fin 2)),
      (tokStepOrig 0 origPrefix (prefixTuple tokens 0) (tokens 0)).toReal = 1 / 2 ∧
      (tokStepPrompt 0 promptPrefix (prefixTuple tokens 0) (tokens 0)).toReal = 1 / 2 ∧
      (tokStepOrig 1 origPrefix (prefixTuple tokens 1) (tokens 1)).toReal = 3 / 4 ∧
      (tokStepPrompt 1 promptPrefix (prefixTuple tokens 1) (tokens 1)).toReal = 1 / 2 ∧
      (∀ j ∈ S, tokStepOrig j origPrefix (prefixTuple tokens j) (tokens j) ≠ 0) ∧
      (∀ j ∈ S, tokStepPrompt j promptPrefix (prefixTuple tokens j) (tokens j) ≠ 0) ∧
      spanProb tokStepPrompt promptPrefix tokens S <
        spanProb tokStepOrig origPrefix tokens S ∧
      estimatedSemanticInfo 2 tokStepOrig origPrefix tokStepPrompt promptPrefix tokens S < 0 := by
  refine ⟨witnessTokStep, 0, witnessTokStep, 1, witnessTokens, Finset.univ, ?_⟩
  have h0_orig :
      (witnessTokStep 0 0 (prefixTuple witnessTokens 0) (witnessTokens 0)).toReal = 1 / 2 := by
    simp [witnessTokStep, witnessStep0PMF, witnessStep0Weights, witnessTokens]
  have h0_prompt :
      (witnessTokStep 0 1 (prefixTuple witnessTokens 0) (witnessTokens 0)).toReal = 1 / 2 := by
    simp [witnessTokStep, witnessStep0PMF, witnessStep0Weights, witnessTokens]
  have h1_orig :
      (witnessTokStep 1 0 (prefixTuple witnessTokens 1) (witnessTokens 1)).toReal = 3 / 4 := by
    simp [witnessTokStep, witnessStep1PMF, witnessStep1Weights, witnessTokens, prefixTuple_apply]
    norm_num
  have h1_prompt :
      (witnessTokStep 1 1 (prefixTuple witnessTokens 1) (witnessTokens 1)).toReal = 1 / 2 := by
    simp [witnessTokStep, witnessStep1PMF, witnessStep1Weights, witnessTokens, prefixTuple_apply]
  have hOrig_nz : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      witnessTokStep j 0 (prefixTuple witnessTokens j) (witnessTokens j) ≠ 0 := by
    intro j _
    fin_cases j
    · intro h0
      have h := congrArg ENNReal.toReal h0
      simp [h0_orig] at h
    · intro h0
      have h := congrArg ENNReal.toReal h0
      simp [h1_orig] at h
  have hPrompt_nz : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      witnessTokStep j 1 (prefixTuple witnessTokens j) (witnessTokens j) ≠ 0 := by
    intro j _
    fin_cases j
    · intro h0
      have h := congrArg ENNReal.toReal h0
      simp [h0_prompt] at h
    · intro h0
      have h := congrArg ENNReal.toReal h0
      simp [h1_prompt] at h
  have hspan_orig :
      (spanProb witnessTokStep 0 witnessTokens Finset.univ).toReal = 3 / 8 := by
    rw [spanProb_def, Fin.prod_univ_two,
      ENNReal.toReal_mul, h0_orig, h1_orig]
    norm_num
  have hspan_prompt :
      (spanProb witnessTokStep 1 witnessTokens Finset.univ).toReal = 1 / 4 := by
    rw [spanProb_def, Fin.prod_univ_two,
      ENNReal.toReal_mul, h0_prompt, h1_prompt]
    norm_num
  have hspan_lt :
      spanProb witnessTokStep 1 witnessTokens Finset.univ <
        spanProb witnessTokStep 0 witnessTokens Finset.univ := by
    rw [← ENNReal.toReal_lt_toReal
      (spanProb_ne_top witnessTokStep 1 witnessTokens Finset.univ)
      (spanProb_ne_top witnessTokStep 0 witnessTokens Finset.univ),
      hspan_prompt, hspan_orig]
    norm_num
  have hest_neg :
      estimatedSemanticInfo 2 witnessTokStep 0 witnessTokStep 1 witnessTokens Finset.univ < 0 :=
    (estimatedSemanticInfo_neg_iff (by norm_num : (1 : ℝ) < 2)
      witnessTokStep 0 witnessTokStep 1 witnessTokens Finset.univ hOrig_nz hPrompt_nz).2 hspan_lt
  exact ⟨h0_orig, h0_prompt, h1_orig, h1_prompt, hOrig_nz, hPrompt_nz, hspan_lt, hest_neg⟩

end Witness

end Papers.arxiv_2411_12728

end
