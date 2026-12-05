module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12199.CylinderPCA
public import Papers.arxiv_2405_12199.GenPolyBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Percolation Game Pushforward Formulas and Lower Bounds

Section 8 (`§8.3`) pushforward formulas and bounds for the
three-parameter envelope PCA $\widehat{G}_{p,q,r}$ (`arXiv:2405.12199`).

## Main declarations

- `Papers.«arxiv-2405.12199».genEnvPCA_cylProb_D`,
  `Papers.«arxiv-2405.12199».genEnvPCA_cylProb_WD`,
  `Papers.«arxiv-2405.12199».genEnvPCA_cylProb_LWD_eq_sum_blocks`,
  `Papers.«arxiv-2405.12199».genEnvPCA_cylProb_LWD_le`: pushforward expansions and bounds for
  $\widehat{G}_{p,q,r}\mu(D)$, $\widehat{G}_{p,q,r}\mu(WD)$, and $\widehat{G}_{p,q,r}\mu(LWD)$.
- `Papers.«arxiv-2405.12199».not_genLWDBlock5_literal_eq`: explicit 6-periodic counterexample
  refuting the literal equality printed in Lemma 8.5 Eq. `(8.22)` (`\label{bound_A_{5}}`, `L932`).
- `Papers.«arxiv-2405.12199».genEnvPCA_cylProb_LD_ge`,
  `Papers.«arxiv-2405.12199».genEnvPCA_cylProb_LDW_ge`,
  `Papers.«arxiv-2405.12199».genEnvPCA_cylProb_LDL_ge`,
  `Papers.«arxiv-2405.12199».genEnvPCA_cylProb_LWD_ge`: pushforward lower bounds (Lemma 8.6).

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{sec:generalized_weight_function}`, `\label{lem:pushforward_D}`,
  `\label{lem:pushforward_WD}`, `\label{lem:pushforward_LWD}`, `\label{bound_A_{5}}`,
  `\label{lem:pushforward_inequalities}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_12199

/-! ### 1. Cylinder Splitting and Reversal Helpers -/

/-- Upper bound `(8.59)` decomposing $\mu(WD) = \mu(WWD) + \mu(DWD) + \mu(LWD)$. -/
theorem cylProb_WWWD_add_DWDD_add_LWD_le_WD {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hT : IsTransInvariant μ) :
    cylProb μ [.W, .W, .W, .D] + cylProb μ [.D, .W, .D, .D] + cylProb μ [.L, .W, .D] ≤
      cylProb μ [.W, .D] := by
  have h1 : cylProb μ [.W, .W, .W, .D] ≤ cylProb μ [.W, .W, .D] :=
    cylProb_cons_le hT .W [.W, .W, .D]
  have h2 : cylProb μ [.D, .W, .D, .D] ≤ cylProb μ [.D, .W, .D] :=
    cylProb_append_le μ [.D, .W, .D] .D
  have hsplit : cylProb μ [.W, .D] =
      cylProb μ [.W, .W, .D] + cylProb μ [.D, .W, .D] + cylProb μ [.L, .W, .D] :=
    cylProb_eq_add_cons hT [.W, .D]
  linarith

/-- Regime 4 half-splitting bound:
$\mu(WWDW) + \mu(WWDD) + \mu(WWWD) \le 2\,\mu(WWD)$. -/
theorem cylProb_WWDW_add_WWDD_add_WWWD_le_two_mul_WWD
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D] + cylProb μ [.W, .W, .W, .D] ≤
      2 * cylProb μ [.W, .W, .D] := by
  have h1 : cylProb μ [.W, .W, .D] =
      cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D] + cylProb μ [.W, .W, .D, .L] :=
    cylProb_eq_add_append μ [.W, .W, .D]
  have h2 : cylProb μ [.W, .W, .W, .D] ≤ cylProb μ [.W, .W, .D] :=
    cylProb_cons_le hT .W [.W, .W, .D]
  have hnn : 0 ≤ cylProb μ [.W, .W, .D, .L] := cylProb_nonneg μ _
  linarith

private lemma pair_step_term_nonneg {p q r : ℝ} (hpqr : GenProbBounds p q r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ b₀ b₁ b₂ : EnvelopeState) :
    0 ≤ ((genEnvPCA p q r hpqr).φ b₀ b₁ a₀ * (genEnvPCA p q r hpqr).φ b₁ b₂ a₁) *
      cylProb μ [b₀, b₁, b₂] :=
  mul_nonneg (mul_nonneg (genEnvTrans_nonneg hpqr _ _ _) (genEnvTrans_nonneg hpqr _ _ _))
    (cylProb_nonneg μ _)

private lemma triple_step_term_nonneg {p q r : ℝ} (hpqr : GenProbBounds p q r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState))
    (a₀ a₁ a₂ b₀ b₁ b₂ b₃ : EnvelopeState) :
    0 ≤ ((genEnvPCA p q r hpqr).φ b₀ b₁ a₀ * (genEnvPCA p q r hpqr).φ b₁ b₂ a₁ *
        (genEnvPCA p q r hpqr).φ b₂ b₃ a₂) * cylProb μ [b₀, b₁, b₂, b₃] :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (genEnvTrans_nonneg hpqr _ _ _) (genEnvTrans_nonneg hpqr _ _ _))
      (genEnvTrans_nonneg hpqr _ _ _))
    (cylProb_nonneg μ _)

private lemma sum_univ_finset_three {M : Type*} [AddCommMonoid M] (f : EnvelopeState → M) :
    ∑ a : EnvelopeState, f a = f .W + f .D + f .L := EnvelopeState.sum_univ f

/-! ### 2. Pushforward Lemmas 8.3 and 8.4 -/

/-- Lemma 8.3: pushforward formula for $(\widehat{G}_{p,q,r}\mu)(D)$. -/
theorem genEnvPCA_cylProb_D {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((genEnvPCA p q r hpqr).step μ) [.D] =
      2 * (1 - p - q) * (1 - r) * cylProb μ [.W, .D] +
        2 * (1 - p - q) * r * (1 - r) * cylProb μ [.L, .D] +
        (1 - p - q) * (1 - r ^ 2) * cylProb μ [.D, .D] := by
  rw [cylProb_step_singleton]
  simp only [EnvelopeState.sum_univ, genEnvPCA_φ, genEnvTrans_W_W_D, genEnvTrans_W_D_D,
    genEnvTrans_W_L_D, genEnvTrans_D_W_D, genEnvTrans_D_D_D, genEnvTrans_D_L_D,
    genEnvTrans_L_W_D, genEnvTrans_L_D_D, genEnvTrans_L_L_D, zero_mul, zero_add, add_zero]
  have hdw : cylProb μ [.D, .W] = cylProb μ [.W, .D] := cylProb_reverse hTR [.W, .D]
  have hdl : cylProb μ [.D, .L] = cylProb μ [.L, .D] := cylProb_reverse hTR [.L, .D]
  rw [hdw, hdl]
  ring

private lemma genProbBounds_q_add_r2_le {p q r : ℝ} (hpqr : GenProbBounds p q r) :
    q + (1 - p - q) * r ^ 2 ≤ q + (1 - p - q) * r := by
  have hr2 : r ^ 2 ≤ r := by nlinarith [hpqr.r_nonneg, hpqr.r_le_one]
  linarith [mul_le_mul_of_nonneg_left hr2 hpqr.one_sub_p_sub_q_nonneg]

private lemma genProbBounds_one_sub_r_le_one_sub_r2 {p q r : ℝ} (hpqr : GenProbBounds p q r) :
    1 - r ≤ (1 - r) * (1 + r) ∧ r * (1 - r) ≤ (1 - r) * (1 + r) := by
  have hr0 := hpqr.r_nonneg; have hr1 := hpqr.r_le_one
  exact ⟨by nlinarith, by nlinarith⟩

/-- Lemma 8.4: pushforward identity `(8.13)` for $(\widehat{G}_{p,q,r}\mu)(WD)$. -/
theorem genEnvPCA_cylProb_WD {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((genEnvPCA p q r hpqr).step μ) [.W, .D] =
      2 * p * (1 - p - q) * (1 - r) * cylProb μ [.W, .D] +
        p * (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.D, .D] +
        (1 - p - q + r + p * r - q * r - r ^ 2 + p * r ^ 2 + q * r ^ 2 - r ^ 3 +
            p * r ^ 3 + q * r ^ 3) * (1 - p - q) * (1 - r) * cylProb μ [.L, .D] -
        r * (1 - p - q) ^ 2 * (1 - r) ^ 2 * cylProb μ [.L, .D, .W] -
        (1 - r) ^ 2 * (1 - p - q) ^ 2 * cylProb μ [.L, .D, .L] +
        (1 - p - q) ^ 2 * (1 - r) ^ 2 * cylProb μ [.L, .W, .D] -
        r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 * cylProb μ [.W, .L, .D] -
        r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 * cylProb μ [.D, .L, .D] := by
  have hdw : cylProb μ [.D, .W] = cylProb μ [.W, .D] := cylProb_reverse hTR [.W, .D]
  have hddw : cylProb μ [.D, .D, .W] = cylProb μ [.W, .D, .D] :=
    cylProb_reverse hTR [.W, .D, .D]
  have hddl : cylProb μ [.D, .D, .L] = cylProb μ [.L, .D, .D] :=
    cylProb_reverse hTR [.L, .D, .D]
  have hwdl : cylProb μ [.W, .D, .L] = cylProb μ [.L, .D, .W] :=
    cylProb_reverse hTR [.L, .D, .W]
  have hexp_wd : cylProb μ [.W, .D] =
      cylProb μ [.W, .W, .D] + cylProb μ [.D, .W, .D] + cylProb μ [.L, .W, .D] :=
    cylProb_eq_add_cons hTR.1 [.W, .D]
  have hexp_dw : cylProb μ [.D, .W] =
      cylProb μ [.W, .D, .W] + cylProb μ [.D, .D, .W] + cylProb μ [.L, .D, .W] :=
    cylProb_eq_add_cons hTR.1 [.D, .W]
  have hexp_dd : cylProb μ [.D, .D] =
      cylProb μ [.W, .D, .D] + cylProb μ [.D, .D, .D] + cylProb μ [.L, .D, .D] :=
    cylProb_eq_add_cons hTR.1 [.D, .D]
  have hexp_ld1 : cylProb μ [.L, .D] =
      cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] + cylProb μ [.L, .D, .L] :=
    cylProb_eq_add_append μ [.L, .D]
  have hexp_ld2 : cylProb μ [.L, .D] =
      cylProb μ [.W, .L, .D] + cylProb μ [.D, .L, .D] + cylProb μ [.L, .L, .D] :=
    cylProb_eq_add_cons hTR.1 [.L, .D]
  have h2wd : 2 * p * (1 - p - q) * (1 - r) * cylProb μ [.W, .D] =
      p * (1 - p - q) * (1 - r) * cylProb μ [.W, .D] +
        p * (1 - p - q) * (1 - r) * cylProb μ [.D, .W] := by rw [hdw]; ring
  have hld_split :
      (1 - p - q + r + p * r - q * r - r ^ 2 + p * r ^ 2 + q * r ^ 2 - r ^ 3 +
          p * r ^ 3 + q * r ^ 3) * (1 - p - q) * (1 - r) * cylProb μ [.L, .D] =
        (1 - p - q - r ^ 2 + p * r + p * r ^ 2 + q * r ^ 2) * (1 - p - q) * (1 - r) *
            (cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] + cylProb μ [.L, .D, .L]) +
          (1 - q - r ^ 2 + p * r ^ 2 + q * r ^ 2) * (1 - p - q) * r * (1 - r) *
            (cylProb μ [.W, .L, .D] + cylProb μ [.D, .L, .D] + cylProb μ [.L, .L, .D]) := by
    rw [← hexp_ld1, ← hexp_ld2]; ring
  rw [cylProb_step_pair]
  simp only [EnvelopeState.sum_univ, genEnvPCA_φ, genEnvTrans_W_W_W, genEnvTrans_W_W_D,
    genEnvTrans_W_L_W, genEnvTrans_W_L_D, genEnvTrans_L_W_W, genEnvTrans_L_W_D,
    genEnvTrans_L_L_W, genEnvTrans_L_L_D, genEnvTrans_W_D_W, genEnvTrans_W_D_D,
    genEnvTrans_D_W_W, genEnvTrans_D_W_D, genEnvTrans_L_D_W, genEnvTrans_L_D_D,
    genEnvTrans_D_L_W, genEnvTrans_D_L_D, genEnvTrans_D_D_W, genEnvTrans_D_D_D,
    mul_zero, zero_mul, zero_add, add_zero]
  rw [hddw, hddl, hwdl, h2wd, hld_split, hexp_wd, hexp_dw, hexp_dd, hddw]
  set A := 1 - p - q - r ^ 2 + p * r + p * r ^ 2 + q * r ^ 2
  set B := 1 - q - r ^ 2 + p * r ^ 2 + q * r ^ 2
  have h1 : p * ((1 - p - q) * (1 - r)) = p * (1 - p - q) * (1 - r) := by ring
  have h2 : p * ((1 - p - q) * (1 - r ^ 2)) + p * ((1 - p - q) * (1 - r)) =
      p * (1 - p - q) * (1 - r) + p * (1 - p - q) * (1 - r) * (1 + r) := by ring
  have h3 : p * ((1 - p - q) * r * (1 - r)) +
      (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r)) =
      p * (1 - p - q) * (1 - r) + A * (1 - p - q) * (1 - r) -
        r * (1 - p - q) ^ 2 * (1 - r) ^ 2 := by dsimp [A]; ring
  have h4 : (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) =
      B * (1 - p - q) * r * (1 - r) - r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 := by dsimp [B]; ring
  have h5 : (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r)) =
      p * (1 - p - q) * (1 - r) + (1 - p - q) ^ 2 * (1 - r) ^ 2 := by ring
  have h6 : p * ((1 - p - q) * r * (1 - r)) +
      (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r ^ 2)) =
      p * (1 - p - q) * (1 - r) * (1 + r) + A * (1 - p - q) * (1 - r) := by dsimp [A]; ring
  have h7 : (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) =
      A * (1 - p - q) * (1 - r) - (1 - r) ^ 2 * (1 - p - q) ^ 2 := by dsimp [A]; ring
  have h8 : (p + (1 - p - q) * (1 - r ^ 2)) * ((1 - p - q) * r * (1 - r)) =
      B * (1 - p - q) * r * (1 - r) := by dsimp [B]; ring
  linarith [congrArg (· * cylProb μ [.W, .W, .D]) h1,
    congrArg (· * cylProb μ [.W, .D, .W]) h1,
    congrArg (· * cylProb μ [.W, .D, .D]) h2,
    congrArg (· * cylProb μ [.L, .D, .W]) h3,
    congrArg (· * cylProb μ [.W, .L, .D]) h4,
    congrArg (· * cylProb μ [.D, .W, .D]) h1,
    congrArg (· * cylProb μ [.D, .D, .D]) h2,
    congrArg (· * cylProb μ [.L, .D, .D]) h6,
    congrArg (· * cylProb μ [.D, .L, .D]) h4,
    congrArg (· * cylProb μ [.L, .W, .D]) h5,
    congrArg (· * cylProb μ [.L, .D, .L]) h7,
    congrArg (· * cylProb μ [.L, .L, .D]) h8]

/-! ### 3. Pushforward Lemma 8.5: Blocks $A_1 \dots A_9$ for $(\widehat{G}_{p,q,r}\mu)(LWD)$ -/

/-- Block $A_1$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$
($\mathcal{D} \in \{W, L, D\}^2 \times \{L\} \times \{D\}$). -/
noncomputable def genLWDBlock1 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState,
    (genEnvTrans p q r b₀ b₁ .L * genEnvTrans p q r b₁ .L .W * genEnvTrans p q r .L .D .D) *
      cylProb μ [b₀, b₁, .L, .D]

/-- Block $A_2$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$
($\mathcal{D} \in \{W, L, D\} \times \{D\}^2 \times \{W, L, D\}$). -/
noncomputable def genLWDBlock2 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  ∑ b₀ : EnvelopeState, ∑ b₃ : EnvelopeState,
    (genEnvTrans p q r b₀ .D .L * genEnvTrans p q r .D .D .W * genEnvTrans p q r .D b₃ .D) *
      cylProb μ [b₀, .D, .D, b₃]

/-- Block $A_3$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$. -/
noncomputable def genLWDBlock3 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  (∑ b₀ : EnvelopeState,
    (genEnvTrans p q r b₀ .L .L * genEnvTrans p q r .L .W .W * genEnvTrans p q r .W .D .D) *
      cylProb μ [b₀, .L, .W, .D]) +
  (∑ b₃ : EnvelopeState,
    (genEnvTrans p q r .L .W .L * genEnvTrans p q r .W .D .W * genEnvTrans p q r .D b₃ .D) *
      cylProb μ [.L, .W, .D, b₃])

/-- Block $A_4$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$
($\mathcal{D} \in \{W, L, D\} \times \{L\} \times \{D\} \times \{L\}$). -/
noncomputable def genLWDBlock4 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  ∑ b₀ : EnvelopeState,
    (genEnvTrans p q r b₀ .L .L * genEnvTrans p q r .L .D .W * genEnvTrans p q r .D .L .D) *
      cylProb μ [b₀, .L, .D, .L]

/-- Block $A_5$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$
($\mathcal{D} \in \{W, D\} \times \{W\} \times \{D\} \times \{L\}$). -/
noncomputable def genLWDBlock5 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  (genEnvTrans p q r .W .W .L * genEnvTrans p q r .W .D .W * genEnvTrans p q r .D .L .D) *
    cylProb μ [.W, .W, .D, .L] +
  (genEnvTrans p q r .D .W .L * genEnvTrans p q r .W .D .W * genEnvTrans p q r .D .L .D) *
    cylProb μ [.D, .W, .D, .L]

/-- Block $A_6$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$. -/
noncomputable def genLWDBlock6 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  (∑ b₀ : EnvelopeState,
    (genEnvTrans p q r b₀ .L .L * genEnvTrans p q r .L .D .W * genEnvTrans p q r .D .W .D) *
      cylProb μ [b₀, .L, .D, .W]) +
  ((genEnvTrans p q r .W .W .L * genEnvTrans p q r .W .D .W * genEnvTrans p q r .D .W .D) *
    cylProb μ [.W, .W, .D, .W] +
   (genEnvTrans p q r .D .W .L * genEnvTrans p q r .W .D .W * genEnvTrans p q r .D .W .D) *
    cylProb μ [.D, .W, .D, .W])

/-- Block $A_7$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$
($\mathcal{D} \in \{W, L, D\} \times \{W, D\} \times \{W\} \times \{D\}$). -/
noncomputable def genLWDBlock7 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  (∑ b₀ : EnvelopeState,
    (genEnvTrans p q r b₀ .W .L * genEnvTrans p q r .W .W .W * genEnvTrans p q r .W .D .D) *
      cylProb μ [b₀, .W, .W, .D]) +
  (∑ b₀ : EnvelopeState,
    (genEnvTrans p q r b₀ .D .L * genEnvTrans p q r .D .W .W * genEnvTrans p q r .W .D .D) *
      cylProb μ [b₀, .D, .W, .D])

/-- Block $A_8$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$
($\mathcal{D} \in \{W, L, D\} \times \{L\} \times \{D\}^2$). -/
noncomputable def genLWDBlock8 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  ∑ b₀ : EnvelopeState,
    (genEnvTrans p q r b₀ .L .L * genEnvTrans p q r .L .D .W * genEnvTrans p q r .D .D .D) *
      cylProb μ [b₀, .L, .D, .D]

/-- Block $A_9$ in the expansion of $(\widehat{G}_{p,q,r}\mu)(LWD)$
($\mathcal{D} \in \{W, D\} \times \{W\} \times \{D\}^2$). -/
noncomputable def genLWDBlock9 (p q r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  (genEnvTrans p q r .W .W .L * genEnvTrans p q r .W .D .W * genEnvTrans p q r .D .D .D) *
    cylProb μ [.W, .W, .D, .D] +
  (genEnvTrans p q r .D .W .L * genEnvTrans p q r .W .D .W * genEnvTrans p q r .D .D .D) *
    cylProb μ [.D, .W, .D, .D]

/-- Exact 9-block decomposition $(\widehat{G}_{p,q,r}\mu)(LWD) = \sum_{i=1}^9 A_i$
(Lemma 8.5). -/
theorem genEnvPCA_cylProb_LWD_eq_sum_blocks {p q r : ℝ} (hpqr : GenProbBounds p q r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    cylProb ((genEnvPCA p q r hpqr).step μ) [.L, .W, .D] =
      genLWDBlock1 p q r μ + genLWDBlock2 p q r μ + genLWDBlock3 p q r μ +
        genLWDBlock4 p q r μ + genLWDBlock5 p q r μ + genLWDBlock6 p q r μ +
        genLWDBlock7 p q r μ + genLWDBlock8 p q r μ + genLWDBlock9 p q r μ := by
  rw [cylProb_step_triple]
  simp only [genEnvPCA_φ]
  simp only [genLWDBlock1, genLWDBlock2, genLWDBlock3, genLWDBlock4, genLWDBlock5,
    genLWDBlock6, genLWDBlock7, genLWDBlock8, genLWDBlock9]
  simp only [EnvelopeState.sum_univ, genEnvTrans_W_W_D, genEnvTrans_W_L_D,
    genEnvTrans_L_W_D, genEnvTrans_L_L_D, mul_zero, zero_mul, zero_add, add_zero]
  abel

/-- Vanishing of block $A_1$ at $r = 0$. -/
theorem genLWDBlock1_r_zero (p q : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    genLWDBlock1 p q 0 μ = 0 := by
  simp [genLWDBlock1]

/-- Vanishing of block $A_4$ at $r = 0$. -/
theorem genLWDBlock4_r_zero (p q : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    genLWDBlock4 p q 0 μ = 0 := by
  simp [genLWDBlock4]

/-- Vanishing of block $A_5$ at $r = 0$. -/
theorem genLWDBlock5_r_zero (p q : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    genLWDBlock5 p q 0 μ = 0 := by
  simp [genLWDBlock5]

/-- Exact formula for block $A_9$ when $q = 0$. -/
theorem genLWDBlock9_eq_q_zero (p r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    genLWDBlock9 p 0 r μ =
      p * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.W, .W, .D, .D] +
        p * r * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.D, .W, .D, .D] := by
  simp only [genLWDBlock9, genEnvTrans_W_W_L, genEnvTrans_W_D_W, genEnvTrans_D_D_D,
    genEnvTrans_D_W_L]
  ring

/-- Upper bound for block $A_1$ on $[0, 1/50]^3$ (Lemma 8.5 `(8.18)`). -/
theorem genLWDBlock1_le {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpqr : GenProbBounds p q r) {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hT : IsTransInvariant μ) :
    genLWDBlock1 p q r μ ≤
      (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) *
        cylProb μ [.L, .D] := by
  have hpq := hpqr.one_sub_p_sub_q_nonneg
  have hr0 := hpqr.r_nonneg
  have hr1 := hpqr.r_le_one
  have hor := hpqr.one_sub_r_nonneg
  have hA1 := bound_A1_max hp hq hr
  have hq_le := genProbBounds_q_add_r2_le hpqr
  have hp_le : p + (1 - p - q) * (1 - r) ≤ p + (1 - p - q) * (1 - r ^ 2) := by nlinarith
  have hp_nn : 0 ≤ p + (1 - p - q) * (1 - r) := add_nonneg hp.1 (mul_nonneg hpq hor)
  have hp2_nn : 0 ≤ p + (1 - p - q) * (1 - r ^ 2) := by nlinarith [hp.1]
  have h_fac_nn : 0 ≤ (1 - p - q) * r * (1 - r) := by positivity
  have h_wll :
      (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r ^ 2)) * ((1 - p - q) * r * (1 - r)) ≤
        (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) := by
    have hmul := mul_le_mul_of_nonneg_right hA1 h_fac_nn; linarith
  have h_lw :
      (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) ≤
        (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) := by
    have hqr_nn : 0 ≤ q + (1 - p - q) * r := add_nonneg hq.1 (mul_nonneg hpq hr0)
    have h1 := mul_le_mul_of_nonneg_left hp_le hqr_nn
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h1 h_fac_nn]) h_wll
  have h_lll :
      (q + (1 - p - q) * r ^ 2) * (p + (1 - p - q) * (1 - r ^ 2)) *
          ((1 - p - q) * r * (1 - r)) ≤
        (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) := by
    have h1 := mul_le_mul_of_nonneg_right hq_le hp2_nn
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h1 h_fac_nn]) h_wll
  have h_ldl :
      (q + (1 - p - q) * r ^ 2) * (p + (1 - p - q) * (1 - r)) *
          ((1 - p - q) * r * (1 - r)) ≤
        (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) := by
    have h1 := mul_le_mul_of_nonneg_right hq_le hp_nn
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h1 h_fac_nn]) h_lw
  have hm1 := cylProb_eq_add_cons hT [.L, .D]
  have hmW := cylProb_eq_add_cons hT [.W, .L, .D]
  have hmD := cylProb_eq_add_cons hT [.D, .L, .D]
  have hmL := cylProb_eq_add_cons hT [.L, .L, .D]
  have hnn : ∀ w : List EnvelopeState, 0 ≤ cylProb μ w := cylProb_nonneg μ
  rw [genLWDBlock1]
  simp only [EnvelopeState.sum_univ, genEnvTrans_W_W_L, genEnvTrans_W_L_W, genEnvTrans_W_L_L,
    genEnvTrans_L_D_D, genEnvTrans_D_W_L, genEnvTrans_L_W_L, genEnvTrans_W_D_L,
    genEnvTrans_D_L_W, genEnvTrans_D_L_L, genEnvTrans_D_D_L, genEnvTrans_L_L_W,
    genEnvTrans_L_L_L, genEnvTrans_L_D_L, add_comm ((1 - p - q) * r) q]
  set M := (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r)
  have h_wll' : (1 - p) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) = M := by
    dsimp [M]; ring
  have t1 :
      (1 - p) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) *
          cylProb μ [.W, .W, .L, .D] =
        M * cylProb μ [.W, .W, .L, .D] := congrArg (· * cylProb μ [.W, .W, .L, .D]) h_wll'
  have t2 := mul_le_mul_of_nonneg_right h_lw (hnn [.W, .D, .L, .D])
  have t3 := mul_le_mul_of_nonneg_right h_wll (hnn [.W, .L, .L, .D])
  have t4 := mul_le_mul_of_nonneg_right h_lw (hnn [.D, .W, .L, .D])
  have t5 := mul_le_mul_of_nonneg_right h_ldl (hnn [.D, .D, .L, .D])
  have t6 := mul_le_mul_of_nonneg_right h_lll (hnn [.D, .L, .L, .D])
  have t7 := mul_le_mul_of_nonneg_right h_lw (hnn [.L, .W, .L, .D])
  have t8 := mul_le_mul_of_nonneg_right h_ldl (hnn [.L, .D, .L, .D])
  have t9 := mul_le_mul_of_nonneg_right h_lll (hnn [.L, .L, .L, .D])
  have hsum :
      M * cylProb μ [.W, .W, .L, .D] + M * cylProb μ [.W, .D, .L, .D] +
          M * cylProb μ [.W, .L, .L, .D] +
        (M * cylProb μ [.D, .W, .L, .D] + M * cylProb μ [.D, .D, .L, .D] +
          M * cylProb μ [.D, .L, .L, .D]) +
        (M * cylProb μ [.L, .W, .L, .D] + M * cylProb μ [.L, .D, .L, .D] +
          M * cylProb μ [.L, .L, .L, .D]) = M * cylProb μ [.L, .D] := by
    rw [hm1, hmW, hmD, hmL]; ring
  linarith

/-- Upper bound for block $A_2$ under any `GenProbBounds p q r` (Lemma 8.5 `(8.19)`). -/
theorem genLWDBlock2_le {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    genLWDBlock2 p q r μ ≤
      (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.D, .D] := by
  have hq_le := genProbBounds_q_add_r2_le hpqr
  have ⟨h1r_le, hrr_le⟩ := genProbBounds_one_sub_r_le_one_sub_r2 hpqr
  have h_fac : 0 ≤ p * (1 - p - q) := mul_nonneg hpqr.p_nonneg hpqr.one_sub_p_sub_q_nonneg
  have h_1rr : 0 ≤ (1 - r) * (1 + r) := by nlinarith [hpqr.r_nonneg, hpqr.r_le_one]
  have hqr_nn : 0 ≤ q + (1 - p - q) * r :=
    add_nonneg hpqr.q_nonneg (mul_nonneg hpqr.one_sub_p_sub_q_nonneg hpqr.r_nonneg)
  have h1 : (q + (1 - p - q) * r) * p * ((1 - p - q) * (1 - r)) ≤
      (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r) := by
    have h := mul_le_mul_of_nonneg_left h1r_le (mul_nonneg hqr_nn h_fac); linarith
  have h2 : (q + (1 - p - q) * r) * p * ((1 - p - q) * r * (1 - r)) ≤
      (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r) := by
    have h := mul_le_mul_of_nonneg_left hrr_le (mul_nonneg hqr_nn h_fac); linarith
  have h4 : (q + (1 - p - q) * r ^ 2) * p * ((1 - p - q) * (1 - r ^ 2)) ≤
      (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r) := by
    have h := mul_le_mul_of_nonneg_right hq_le (mul_nonneg h_fac h_1rr); linarith
  have h3 : (q + (1 - p - q) * r ^ 2) * p * ((1 - p - q) * (1 - r)) ≤
      (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r) := by
    have h := mul_le_mul_of_nonneg_right hq_le (mul_nonneg h_fac hpqr.one_sub_r_nonneg); linarith
  have h5 : (q + (1 - p - q) * r ^ 2) * p * ((1 - p - q) * r * (1 - r)) ≤
      (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r) := by
    have h := mul_le_mul_of_nonneg_right hq_le
      (mul_nonneg h_fac (mul_nonneg hpqr.r_nonneg hpqr.one_sub_r_nonneg))
    linarith
  have hm1 := cylProb_eq_add_cons hT [.D, .D]
  have hmW : cylProb μ [.W, .D, .D] = cylProb μ [.W, .D, .D, .W] +
      cylProb μ [.W, .D, .D, .D] + cylProb μ [.W, .D, .D, .L] := by
    simpa only [List.cons_append, List.nil_append] using cylProb_eq_add_append μ [.W, .D, .D]
  have hmD : cylProb μ [.D, .D, .D] = cylProb μ [.D, .D, .D, .W] +
      cylProb μ [.D, .D, .D, .D] + cylProb μ [.D, .D, .D, .L] := by
    simpa only [List.cons_append, List.nil_append] using cylProb_eq_add_append μ [.D, .D, .D]
  have hmL : cylProb μ [.L, .D, .D] = cylProb μ [.L, .D, .D, .W] +
      cylProb μ [.L, .D, .D, .D] + cylProb μ [.L, .D, .D, .L] := by
    simpa only [List.cons_append, List.nil_append] using cylProb_eq_add_append μ [.L, .D, .D]
  have hnn : ∀ w : List EnvelopeState, 0 ≤ cylProb μ w := cylProb_nonneg μ
  rw [genLWDBlock2]
  simp only [EnvelopeState.sum_univ, genEnvTrans_W_D_L, genEnvTrans_D_D_W, genEnvTrans_D_W_D,
    genEnvTrans_D_D_D, genEnvTrans_D_L_D, genEnvTrans_D_D_L, genEnvTrans_L_D_L,
    add_comm ((1 - p - q) * r) q]
  set M := (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r)
  have hid : (q + (1 - p - q) * r) * p * ((1 - p - q) * (1 - r ^ 2)) = M := by dsimp [M]; ring
  have t1 : (q + (1 - p - q) * r) * p * ((1 - p - q) * (1 - r ^ 2)) *
      cylProb μ [.W, .D, .D, .D] = M * cylProb μ [.W, .D, .D, .D] :=
    congrArg (· * cylProb μ [.W, .D, .D, .D]) hid
  have t2 := mul_le_mul_of_nonneg_right h1 (hnn [.W, .D, .D, .W])
  have t3 := mul_le_mul_of_nonneg_right h2 (hnn [.W, .D, .D, .L])
  have t4 := mul_le_mul_of_nonneg_right h3 (hnn [.D, .D, .D, .W])
  have t5 := mul_le_mul_of_nonneg_right h4 (hnn [.D, .D, .D, .D])
  have t6 := mul_le_mul_of_nonneg_right h5 (hnn [.D, .D, .D, .L])
  have t7 := mul_le_mul_of_nonneg_right h3 (hnn [.L, .D, .D, .W])
  have t8 := mul_le_mul_of_nonneg_right h4 (hnn [.L, .D, .D, .D])
  have t9 := mul_le_mul_of_nonneg_right h5 (hnn [.L, .D, .D, .L])
  have hsum :
      M * cylProb μ [.W, .D, .D, .W] + M * cylProb μ [.W, .D, .D, .D] +
          M * cylProb μ [.W, .D, .D, .L] +
        (M * cylProb μ [.D, .D, .D, .W] + M * cylProb μ [.D, .D, .D, .D] +
          M * cylProb μ [.D, .D, .D, .L]) +
        (M * cylProb μ [.L, .D, .D, .W] + M * cylProb μ [.L, .D, .D, .D] +
          M * cylProb μ [.L, .D, .D, .L]) = M * cylProb μ [.D, .D] := by
    rw [hm1, hmW, hmD, hmL]; ring
  linarith

/-- Upper bound for block $A_3$ under any `GenProbBounds p q r` (Lemma 8.5 `(8.20)`). -/
theorem genLWDBlock3_le {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    genLWDBlock3 p q r μ ≤
      (q + (1 - p - q) * r) * (1 - p - q) * (1 - r) *
        (1 + p - q - r + 2 * p * r + q * r) * cylProb μ [.L, .W, .D] := by
  have ⟨hp, hq, hpq, hr0, hor⟩ : 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ 1 - p - q ∧ 0 ≤ r ∧ 0 ≤ 1 - r :=
    ⟨hpqr.p_nonneg, hpqr.q_nonneg, hpqr.one_sub_p_sub_q_nonneg, hpqr.r_nonneg,
      hpqr.one_sub_r_nonneg⟩
  have hq_le := genProbBounds_q_add_r2_le hpqr
  have ⟨h1r_le, hrr_le⟩ := genProbBounds_one_sub_r_le_one_sub_r2 hpqr
  have h_fac1 : 0 ≤ (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) := by positivity
  have h_sum1 :
      (q + (1 - p - q) * r ^ 2) * ((p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r))) ≤
        (q + (1 - p - q) * r) * ((p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r))) := by
    have h := mul_le_mul_of_nonneg_right hq_le h_fac1; linarith
  have h_fac2 : 0 ≤ (q + (1 - p - q) * r) * p * (1 - p - q) := by positivity
  have h_sum2a :
      (q + (1 - p - q) * r) * p * ((1 - p - q) * (1 - r)) ≤
        (q + (1 - p - q) * r) * p * ((1 - p - q) * (1 - r ^ 2)) := by
    have h := mul_le_mul_of_nonneg_left h1r_le h_fac2; linarith
  have h_sum2b :
      (q + (1 - p - q) * r) * p * ((1 - p - q) * r * (1 - r)) ≤
        (q + (1 - p - q) * r) * p * ((1 - p - q) * (1 - r ^ 2)) := by
    have h := mul_le_mul_of_nonneg_left hrr_le h_fac2; linarith
  have hmL := cylProb_eq_add_cons hT [.L, .W, .D]
  have hmR : cylProb μ [.L, .W, .D] = cylProb μ [.L, .W, .D, .W] +
      cylProb μ [.L, .W, .D, .D] + cylProb μ [.L, .W, .D, .L] := by
    simpa only [List.cons_append, List.nil_append] using cylProb_eq_add_append μ [.L, .W, .D]
  have hnn : ∀ w : List EnvelopeState, 0 ≤ cylProb μ w := cylProb_nonneg μ
  rw [genLWDBlock3]
  simp only [EnvelopeState.sum_univ, genEnvTrans_W_L_L, genEnvTrans_L_W_W, genEnvTrans_W_D_D,
    genEnvTrans_D_L_L, genEnvTrans_L_L_L, genEnvTrans_L_W_L, genEnvTrans_W_D_W,
    genEnvTrans_D_W_D, genEnvTrans_D_D_D, genEnvTrans_D_L_D]
  have hid :
      (q + (1 - p - q) * r) * ((p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r))) *
          (cylProb μ [.W, .L, .W, .D] + cylProb μ [.D, .L, .W, .D] +
            cylProb μ [.L, .L, .W, .D]) +
        (q + (1 - p - q) * r) * p * ((1 - p - q) * (1 - r ^ 2)) *
          (cylProb μ [.L, .W, .D, .W] + cylProb μ [.L, .W, .D, .D] +
            cylProb μ [.L, .W, .D, .L]) =
      (q + (1 - p - q) * r) * (1 - p - q) * (1 - r) *
        (1 + p - q - r + 2 * p * r + q * r) * cylProb μ [.L, .W, .D] := by
    rw [← hmL, ← hmR]; ring
  have h1 := mul_le_mul_of_nonneg_right h_sum1 (hnn [.D, .L, .W, .D])
  have h2 := mul_le_mul_of_nonneg_right h_sum1 (hnn [.L, .L, .W, .D])
  have h3 := mul_le_mul_of_nonneg_right h_sum2a (hnn [.L, .W, .D, .W])
  have h4 := mul_le_mul_of_nonneg_right h_sum2b (hnn [.L, .W, .D, .L])
  linarith

/-- Upper bound for block $A_4$ under any `GenProbBounds p q r` (Lemma 8.5 `(8.21)`). -/
theorem genLWDBlock4_le {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    genLWDBlock4 p q r μ ≤
      (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) *
        cylProb μ [.L, .D, .L] := by
  have ⟨hp, hpq, hr0, hor⟩ : 0 ≤ p ∧ 0 ≤ 1 - p - q ∧ 0 ≤ r ∧ 0 ≤ 1 - r :=
    ⟨hpqr.p_nonneg, hpqr.one_sub_p_sub_q_nonneg, hpqr.r_nonneg, hpqr.one_sub_r_nonneg⟩
  have hq_le := genProbBounds_q_add_r2_le hpqr
  have h_fac : 0 ≤ (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) := by positivity
  have h_le :
      (q + (1 - p - q) * r ^ 2) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) ≤
        (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) := by
    have h := mul_le_mul_of_nonneg_right hq_le h_fac; linarith
  have hm := cylProb_eq_add_cons hT [.L, .D, .L]
  have hnn : ∀ w : List EnvelopeState, 0 ≤ cylProb μ w := cylProb_nonneg μ
  rw [genLWDBlock4]
  simp only [EnvelopeState.sum_univ, genEnvTrans_W_L_L, genEnvTrans_L_D_W, genEnvTrans_D_L_D,
    genEnvTrans_D_L_L, genEnvTrans_L_L_L]
  set M := (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r)
  have hid :
      (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) = M := by
    dsimp [M]; ring
  have h0 :
      (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) *
          cylProb μ [.W, .L, .D, .L] = M * cylProb μ [.W, .L, .D, .L] :=
    congrArg (· * cylProb μ [.W, .L, .D, .L]) hid
  have h1 :
      (q + (1 - p - q) * r ^ 2) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) *
          cylProb μ [.D, .L, .D, .L] ≤ M * cylProb μ [.D, .L, .D, .L] := by
    rw [← hid]; exact mul_le_mul_of_nonneg_right h_le (hnn [.D, .L, .D, .L])
  have h2 :
      (q + (1 - p - q) * r ^ 2) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * r * (1 - r)) *
          cylProb μ [.L, .L, .D, .L] ≤ M * cylProb μ [.L, .L, .D, .L] := by
    rw [← hid]; exact mul_le_mul_of_nonneg_right h_le (hnn [.L, .L, .D, .L])
  have hsum :
      M * cylProb μ [.W, .L, .D, .L] + M * cylProb μ [.D, .L, .D, .L] +
          M * cylProb μ [.L, .L, .D, .L] = M * cylProb μ [.L, .D, .L] := by
    rw [hm]; ring
  linarith

/-- Upper bound for block $A_5$ under any `GenProbBounds p q r` (compiled Lemma 8.5 Eq. `(8.22)`
at `L932` prints `=`, while `L1012–1014` proves `≤`; literal `=` is refuted by
`not_genLWDBlock5_literal_eq`). -/
theorem genLWDBlock5_le {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    genLWDBlock5 p q r μ ≤
      (1 - p) * p * (1 - p - q) * r * (1 - r) * cylProb μ [.W, .D, .L] := by
  have hp := hpqr.p_nonneg; have hpq := hpqr.one_sub_p_sub_q_nonneg
  have hr0 := hpqr.r_nonneg; have hor := hpqr.one_sub_r_nonneg
  have h_le : q + (1 - p - q) * r ≤ 1 - p := by nlinarith [hpqr.r_le_one]
  have h_fac : 0 ≤ p * (1 - p - q) * r * (1 - r) := by positivity
  have h_prod : (q + (1 - p - q) * r) * p * (1 - p - q) * r * (1 - r) ≤
      (1 - p) * p * (1 - p - q) * r * (1 - r) := by
    have h := mul_le_mul_of_nonneg_right h_le h_fac; linarith
  have hm := cylProb_eq_add_cons hT [.W, .D, .L]
  have h1p : 0 ≤ 1 - p := by linarith [hpqr.p_le_one]
  have hnn1 : 0 ≤ cylProb μ [.D, .W, .D, .L] := cylProb_nonneg μ _
  have hnn2 : 0 ≤ cylProb μ [.L, .W, .D, .L] := cylProb_nonneg μ _
  have h_term' :
      ((1 - p - q) * r + q) * p * ((1 - p - q) * r * (1 - r)) *
          cylProb μ [.D, .W, .D, .L] ≤
        (1 - p) * p * ((1 - p - q) * r * (1 - r)) * cylProb μ [.D, .W, .D, .L] := by
    have h_p' : ((1 - p - q) * r + q) * p * ((1 - p - q) * r * (1 - r)) ≤
        (1 - p) * p * ((1 - p - q) * r * (1 - r)) := by linarith
    exact mul_le_mul_of_nonneg_right h_p' hnn1
  have h_drop :
      0 ≤ (1 - p) * p * (1 - p - q) * r * (1 - r) * cylProb μ [.L, .W, .D, .L] := by positivity
  have hid_rhs :
      (1 - p) * p * ((1 - p - q) * r * (1 - r)) * cylProb μ [.W, .W, .D, .L] +
          (1 - p) * p * ((1 - p - q) * r * (1 - r)) * cylProb μ [.D, .W, .D, .L] +
          (1 - p) * p * (1 - p - q) * r * (1 - r) * cylProb μ [.L, .W, .D, .L] =
        (1 - p) * p * (1 - p - q) * r * (1 - r) * cylProb μ [.W, .D, .L] := by
    rw [hm]; ring
  rw [genLWDBlock5]
  simp only [genEnvTrans_W_W_L, genEnvTrans_W_D_W, genEnvTrans_D_L_D, genEnvTrans_D_W_L]
  linarith [h_term', h_drop, hid_rhs]

/-- Upper bound for block $A_6$ under any `GenProbBounds p q r` (Lemma 8.5 `(8.23)`). -/
theorem genLWDBlock6_le {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    genLWDBlock6 p q r μ ≤
      (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) *
          cylProb μ [.D, .W] +
        (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
          (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .D, .W] := by
  have hp := hpqr.p_nonneg; have hq := hpqr.q_nonneg
  have hpq := hpqr.one_sub_p_sub_q_nonneg; have hr0 := hpqr.r_nonneg
  have hor := hpqr.one_sub_r_nonneg
  have hq_le := genProbBounds_q_add_r2_le hpqr
  have h_fac1 : 0 ≤ (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) := by positivity
  have h_c1_nn : 0 ≤ (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) *
      (1 - p - q) * (1 - r) := by positivity
  have h_le1 :
      (q + (1 - p - q) * r ^ 2) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) ≤
        (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) := by
    have h := mul_le_mul_of_nonneg_right hq_le h_fac1; linarith
  have h_le2 :
      (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) ≤
        (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) := by
    have hp_le : p ≤ p + (1 - p - q) * (1 - r) := by linarith [mul_nonneg hpq hor]
    have hqrf : 0 ≤ (q + (1 - p - q) * r) * (1 - p - q) * (1 - r) := by positivity
    have h := mul_le_mul_of_nonneg_left hp_le hqrf; linarith
  have hmDW := cylProb_eq_add_cons hT [.D, .W]
  have hmWDW := cylProb_eq_add_cons hT [.W, .D, .W]
  have hmLDW := cylProb_eq_add_cons hT [.L, .D, .W]
  have h_sub_le :
      cylProb μ [.W, .L, .D, .W] + cylProb μ [.D, .L, .D, .W] + cylProb μ [.L, .L, .D, .W] +
          cylProb μ [.W, .W, .D, .W] + cylProb μ [.D, .W, .D, .W] ≤
        cylProb μ [.D, .W] := by
    have hnn1 : 0 ≤ cylProb μ [.D, .D, .W] := cylProb_nonneg μ _
    have hnn2 : 0 ≤ cylProb μ [.L, .W, .D, .W] := cylProb_nonneg μ _
    linarith
  have hnn : ∀ w : List EnvelopeState, 0 ≤ cylProb μ w := cylProb_nonneg μ
  have h_mul_sub := mul_le_mul_of_nonneg_left h_sub_le h_c1_nn
  have t1 := mul_le_mul_of_nonneg_right h_le1 (hnn [.D, .L, .D, .W])
  have t2 := mul_le_mul_of_nonneg_right h_le1 (hnn [.L, .L, .D, .W])
  have t3 := mul_le_mul_of_nonneg_right h_le2 (hnn [.D, .W, .D, .W])
  rw [genLWDBlock6]
  simp only [EnvelopeState.sum_univ, genEnvTrans_W_L_L, genEnvTrans_L_D_W, genEnvTrans_D_W_D,
    genEnvTrans_D_L_L, genEnvTrans_L_L_L, genEnvTrans_W_W_L, genEnvTrans_W_D_W,
    genEnvTrans_D_W_L]
  have h_coeff_split :
      (1 - p) * p * ((1 - p - q) * (1 - r)) =
        (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) +
          (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
            (1 - p - q) * (1 - r) := by ring
  linarith

/-- Upper bound for block $A_7$ under any `GenProbBounds p q r` (Lemma 8.5 `(8.24)`). -/
theorem genLWDBlock7_le {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    genLWDBlock7 p q r μ ≤
      p * (1 - p - q) ^ 2 * (1 - r) ^ 2 * cylProb μ [.W, .W, .W, .D] +
        (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * cylProb μ [.W, .D] := by
  have hp := hpqr.p_nonneg; have hq := hpqr.q_nonneg; have hpq := hpqr.one_sub_p_sub_q_nonneg
  have hr0 := hpqr.r_nonneg; have hor := hpqr.one_sub_r_nonneg
  have hq_le := genProbBounds_q_add_r2_le hpqr
  have h_c2_nn : 0 ≤ (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) := by positivity
  have h_le1 :
      (q + (1 - p - q) * r ^ 2) * p * (1 - p - q) * (1 - r) ≤
        (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) := by
    have h := mul_le_mul_of_nonneg_right hq_le (by positivity : 0 ≤ p * (1 - p - q) * (1 - r))
    linarith
  have hmWD := cylProb_eq_add_cons hT [.W, .D]
  have hmWWD := cylProb_eq_add_cons hT [.W, .W, .D]
  have hmDWD := cylProb_eq_add_cons hT [.D, .W, .D]
  have h_sub_le :
      cylProb μ [.W, .W, .W, .D] + cylProb μ [.D, .W, .W, .D] + cylProb μ [.L, .W, .W, .D] +
          (cylProb μ [.W, .D, .W, .D] + cylProb μ [.D, .D, .W, .D] + cylProb μ [.L, .D, .W, .D]) ≤
        cylProb μ [.W, .D] := by
    have hnn1 : 0 ≤ cylProb μ [.L, .W, .D] := cylProb_nonneg μ _
    linarith
  have hnn : ∀ w : List EnvelopeState, 0 ≤ cylProb μ w := cylProb_nonneg μ
  have h_mul_sub := mul_le_mul_of_nonneg_left h_sub_le h_c2_nn
  have t1 := mul_le_mul_of_nonneg_right h_le1 (hnn [.D, .D, .W, .D])
  have t2 := mul_le_mul_of_nonneg_right h_le1 (hnn [.L, .D, .W, .D])
  rw [genLWDBlock7]
  simp only [EnvelopeState.sum_univ, genEnvTrans_W_W_L, genEnvTrans_W_W_W, genEnvTrans_W_D_D,
    genEnvTrans_D_W_L, genEnvTrans_L_W_L, genEnvTrans_W_D_L, genEnvTrans_D_W_W,
    genEnvTrans_D_D_L, genEnvTrans_L_D_L]
  have h_coeff_split :
      (1 - p) * p * ((1 - p - q) * (1 - r)) =
        (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) +
          p * (1 - p - q) ^ 2 * (1 - r) ^ 2 := by ring
  linarith

/-- Upper bound for block $A_8$ under any `GenProbBounds p q r` (Lemma 8.5 `(8.25)`). -/
theorem genLWDBlock8_le {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    genLWDBlock8 p q r μ ≤
      (q + r - p * r - q * r) * (1 - q - r + p * r + q * r) *
        (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.L, .D, .D] := by
  have hp := hpqr.p_nonneg; have hpq := hpqr.one_sub_p_sub_q_nonneg; have hr0 := hpqr.r_nonneg
  have hr1 := hpqr.r_le_one; have hor := hpqr.one_sub_r_nonneg
  have hq_le := genProbBounds_q_add_r2_le hpqr
  have h_fac : 0 ≤ (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r ^ 2) := by
    have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
    positivity
  have h_le :
      (q + (1 - p - q) * r ^ 2) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r ^ 2)) ≤
        (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right hq_le h_fac; linarith
  have hm := cylProb_eq_add_cons hT [.L, .D, .D]
  have hnn : ∀ w : List EnvelopeState, 0 ≤ cylProb μ w := cylProb_nonneg μ
  have t1 := mul_le_mul_of_nonneg_right h_le (hnn [.D, .L, .D, .D])
  have t2 := mul_le_mul_of_nonneg_right h_le (hnn [.L, .L, .D, .D])
  rw [genLWDBlock8]
  simp only [EnvelopeState.sum_univ, genEnvTrans_W_L_L, genEnvTrans_L_D_W, genEnvTrans_D_D_D,
    genEnvTrans_D_L_L, genEnvTrans_L_L_L]
  have h_id :
      (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r ^ 2)) =
        (q + r - p * r - q * r) * (1 - q - r + p * r + q * r) *
          (1 - p - q) * (1 - r) * (1 + r) := by ring
  have h_sum_id :
      (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * ((1 - p - q) * (1 - r ^ 2)) *
          (cylProb μ [.W, .L, .D, .D] + cylProb μ [.D, .L, .D, .D] +
            cylProb μ [.L, .L, .D, .D]) =
        (q + r - p * r - q * r) * (1 - q - r + p * r + q * r) *
          (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.L, .D, .D] := by
    rw [← hm, h_id]
  linarith

/-- Upper bound for block $A_9$ under any `GenProbBounds p q r` (Lemma 8.5 `(8.26)`). -/
theorem genLWDBlock9_le {p q r : ℝ} (hpqr : GenProbBounds p q r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ) :
    genLWDBlock9 p q r μ ≤
      q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) *
          cylProb μ [.W, .D, .D] +
        (p * (1 - p) - q * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r) * (1 + r) *
          cylProb μ [.W, .W, .D, .D] +
        (p * r + q * r - q) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) *
          cylProb μ [.D, .W, .D, .D] := by
  have hp := hpqr.p_nonneg; have hq := hpqr.q_nonneg; have hpq := hpqr.one_sub_p_sub_q_nonneg
  have hr0 := hpqr.r_nonneg; have hr1 := hpqr.r_le_one; have hor := hpqr.one_sub_r_nonneg
  have h_c3_nn : 0 ≤ q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) := by
    have h_mid : 1 - q - r + p * r + q * r = p + (1 - p - q) * (1 - r) := by ring
    rw [h_mid]
    positivity
  have hm : cylProb μ [.W, .D, .D] =
      cylProb μ [.W, .W, .D, .D] + cylProb μ [.D, .W, .D, .D] + cylProb μ [.L, .W, .D, .D] :=
    cylProb_eq_add_cons hT [.W, .D, .D]
  have hnn : 0 ≤ cylProb μ [.L, .W, .D, .D] := cylProb_nonneg μ _
  rw [genLWDBlock9]
  simp only [genEnvTrans_W_W_L, genEnvTrans_W_D_W, genEnvTrans_D_D_D, genEnvTrans_D_W_L]
  have hid :
      (1 - p) * p * ((1 - p - q) * (1 - r ^ 2)) * cylProb μ [.W, .W, .D, .D] +
          ((1 - p - q) * r + q) * p * ((1 - p - q) * (1 - r ^ 2)) *
            cylProb μ [.D, .W, .D, .D] =
        q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) *
            (cylProb μ [.W, .W, .D, .D] + cylProb μ [.D, .W, .D, .D] +
              cylProb μ [.L, .W, .D, .D]) +
          (p * (1 - p) - q * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r) * (1 + r) *
            cylProb μ [.W, .W, .D, .D] +
          (p * r + q * r - q) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) *
            cylProb μ [.D, .W, .D, .D] -
          q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) *
            cylProb μ [.L, .W, .D, .D] := by ring
  rw [hid, ← hm]
  linarith [mul_nonneg h_c3_nn hnn]

/-- Combined Lemma 8.5 upper bound on $(\widehat{G}_{p,q,r}\mu)(LWD)$ on $[0, 1/50]^3$. -/
theorem genEnvPCA_cylProb_LWD_le {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpqr : GenProbBounds p q r) {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hT : IsTransInvariant μ) :
    cylProb ((genEnvPCA p q r hpqr).step μ) [.L, .W, .D] ≤
      (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) * cylProb μ [.L, .D] +
        (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.D, .D] +
        (q + (1 - p - q) * r) * (1 - p - q) * (1 - r) *
          (1 + p - q - r + 2 * p * r + q * r) * cylProb μ [.L, .W, .D] +
        (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r) *
          cylProb μ [.L, .D, .L] +
        (1 - p) * p * (1 - p - q) * r * (1 - r) * cylProb μ [.W, .D, .L] +
        ((q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r) *
            cylProb μ [.D, .W] +
          (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
            (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .D, .W]) +
        (p * (1 - p - q) ^ 2 * (1 - r) ^ 2 * cylProb μ [.W, .W, .W, .D] +
          (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * cylProb μ [.W, .D]) +
        (q + r - p * r - q * r) * (1 - q - r + p * r + q * r) *
          (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.L, .D, .D] +
        (q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) *
            cylProb μ [.W, .D, .D] +
          (p * (1 - p) - q * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r) * (1 + r) *
            cylProb μ [.W, .W, .D, .D] +
          (p * r + q * r - q) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) *
            cylProb μ [.D, .W, .D, .D]) := by
  rw [genEnvPCA_cylProb_LWD_eq_sum_blocks hpqr μ]
  linarith [genLWDBlock1_le hp hq hr hpqr hT, genLWDBlock2_le hpqr hT,
    genLWDBlock3_le hpqr hT, genLWDBlock4_le hpqr hT, genLWDBlock5_le hpqr hT,
    genLWDBlock6_le hpqr hT, genLWDBlock7_le hpqr hT, genLWDBlock8_le hpqr hT,
    genLWDBlock9_le hpqr hT]

/-! ### 4. Pushforward Lower Bounds (Lemma 8.6) -/

/-- Lemma 8.6 `(i)`: lower bound on $(\widehat{G}_{p,q,r}\mu)(LD)$. -/
theorem genEnvPCA_cylProb_LD_ge {p q r : ℝ} (hpqr : GenProbBounds p q r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    (1 - p) * (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .D] ≤
      cylProb ((genEnvPCA p q r hpqr).step μ) [.L, .D] := by
  rw [cylProb_step_pair]
  have h1 :
      ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .D .D) *
          cylProb μ [.W, .W, .D] ≤
        ∑ b₂ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W b₂ .D) *
            cylProb μ [.W, .W, b₂] :=
    Finset.single_le_sum (fun b₂ _ ↦ pair_step_term_nonneg hpqr μ .L .D .W .W b₂)
      (Finset.mem_univ (.D : EnvelopeState))
  have h2 :
      (∑ b₂ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W b₂ .D) *
            cylProb μ [.W, .W, b₂]) ≤
        ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ .W b₁ .L * (genEnvPCA p q r hpqr).φ b₁ b₂ .D) *
            cylProb μ [.W, b₁, b₂] :=
    Finset.single_le_sum (fun b₁ _ ↦
      Finset.sum_nonneg fun b₂ _ ↦ pair_step_term_nonneg hpqr μ .L .D .W b₁ b₂)
      (Finset.mem_univ (.W : EnvelopeState))
  have h3 :
      (∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ .W b₁ .L * (genEnvPCA p q r hpqr).φ b₁ b₂ .D) *
            cylProb μ [.W, b₁, b₂]) ≤
        ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ b₀ b₁ .L * (genEnvPCA p q r hpqr).φ b₁ b₂ .D) *
            cylProb μ [b₀, b₁, b₂] :=
    Finset.single_le_sum (fun b₀ _ ↦ Finset.sum_nonneg fun b₁ _ ↦
      Finset.sum_nonneg fun b₂ _ ↦ pair_step_term_nonneg hpqr μ .L .D b₀ b₁ b₂)
      (Finset.mem_univ (.W : EnvelopeState))
  have heq :
      ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .D .D) *
          cylProb μ [.W, .W, .D] =
        (1 - p) * (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .D] := by
    simp only [genEnvPCA_φ, genEnvTrans_W_W_L, genEnvTrans_W_D_D]; ring
  linarith

/-- Lemma 8.6 `(ii)`: lower bound on $(\widehat{G}_{p,q,r}\mu)(LDW)$. -/
theorem genEnvPCA_cylProb_LDW_ge {p q r : ℝ} (hpqr : GenProbBounds p q r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    (1 - p) * (1 - p - q) * (1 - r) * p *
        (cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D]) ≤
      cylProb ((genEnvPCA p q r hpqr).step μ) [.L, .D, .W] := by
  rw [cylProb_step_triple]
  have h0 :
      (∑ b₃ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .D .D *
            (genEnvPCA p q r hpqr).φ .D b₃ .W) * cylProb μ [.W, .W, .D, b₃]) ≤
        ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ b₀ b₁ .L * (genEnvPCA p q r hpqr).φ b₁ b₂ .D *
            (genEnvPCA p q r hpqr).φ b₂ b₃ .W) * cylProb μ [b₀, b₁, b₂, b₃] := by
    refine le_trans ?_ (Finset.single_le_sum (fun b₀ _ ↦ Finset.sum_nonneg fun b₁ _ ↦
      Finset.sum_nonneg fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦
        triple_step_term_nonneg hpqr μ .L .D .W b₀ b₁ b₂ b₃) (Finset.mem_univ (.W : EnvelopeState)))
    refine le_trans ?_ (Finset.single_le_sum (fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦
      Finset.sum_nonneg fun b₃ _ ↦ triple_step_term_nonneg hpqr μ .L .D .W .W b₁ b₂ b₃)
      (Finset.mem_univ (.W : EnvelopeState)))
    exact Finset.single_le_sum (fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦
      triple_step_term_nonneg hpqr μ .L .D .W .W .W b₂ b₃) (Finset.mem_univ (.D : EnvelopeState))
  rw [EnvelopeState.sum_univ] at h0
  have hnn : 0 ≤ ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .D .D *
      (genEnvPCA p q r hpqr).φ .D .L .W) * cylProb μ [.W, .W, .D, .L] :=
    triple_step_term_nonneg hpqr μ .L .D .W .W .W .D .L
  simp only [genEnvPCA_φ, genEnvTrans_W_W_L, genEnvTrans_W_D_D, genEnvTrans_D_W_W,
    genEnvTrans_D_D_W] at h0 hnn ⊢
  have hid :
      (1 - p) * (1 - p - q) * (1 - r) * p *
          (cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D]) =
        (1 - p) * ((1 - p - q) * (1 - r)) * p * cylProb μ [.W, .W, .D, .W] +
          (1 - p) * ((1 - p - q) * (1 - r)) * p * cylProb μ [.W, .W, .D, .D] := by ring
  linarith

/-- Lemma 8.6 `(iii)`: lower bound on $(\widehat{G}_{p,q,r}\mu)(LDL)$. -/
theorem genEnvPCA_cylProb_LDL_ge {p q r : ℝ} (hpqr : GenProbBounds p q r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    (1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r) * cylProb μ [.W, .W, .D, .W] +
        (1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r ^ 2) *
          cylProb μ [.W, .W, .D, .D] ≤
      cylProb ((genEnvPCA p q r hpqr).step μ) [.L, .D, .L] := by
  rw [cylProb_step_triple]
  have h0 :
      (∑ b₃ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .D .D *
            (genEnvPCA p q r hpqr).φ .D b₃ .L) * cylProb μ [.W, .W, .D, b₃]) ≤
        ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ b₀ b₁ .L * (genEnvPCA p q r hpqr).φ b₁ b₂ .D *
            (genEnvPCA p q r hpqr).φ b₂ b₃ .L) * cylProb μ [b₀, b₁, b₂, b₃] := by
    refine le_trans ?_ (Finset.single_le_sum (fun b₀ _ ↦ Finset.sum_nonneg fun b₁ _ ↦
      Finset.sum_nonneg fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦
        triple_step_term_nonneg hpqr μ .L .D .L b₀ b₁ b₂ b₃) (Finset.mem_univ (.W : EnvelopeState)))
    refine le_trans ?_ (Finset.single_le_sum (fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦
      Finset.sum_nonneg fun b₃ _ ↦ triple_step_term_nonneg hpqr μ .L .D .L .W b₁ b₂ b₃)
      (Finset.mem_univ (.W : EnvelopeState)))
    exact Finset.single_le_sum (fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦
      triple_step_term_nonneg hpqr μ .L .D .L .W .W b₂ b₃) (Finset.mem_univ (.D : EnvelopeState))
  rw [EnvelopeState.sum_univ] at h0
  have hnn : 0 ≤ ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .D .D *
      (genEnvPCA p q r hpqr).φ .D .L .L) * cylProb μ [.W, .W, .D, .L] :=
    triple_step_term_nonneg hpqr μ .L .D .L .W .W .D .L
  simp only [genEnvPCA_φ, genEnvTrans_W_W_L, genEnvTrans_W_D_D, genEnvTrans_D_W_L,
    genEnvTrans_D_D_L] at h0 hnn ⊢
  have hid :
      (1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r) * cylProb μ [.W, .W, .D, .W] +
          (1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r ^ 2) *
            cylProb μ [.W, .W, .D, .D] =
        (1 - p) * ((1 - p - q) * (1 - r)) * ((1 - p - q) * r + q) *
            cylProb μ [.W, .W, .D, .W] +
          (1 - p) * ((1 - p - q) * (1 - r)) * (q + (1 - p - q) * r ^ 2) *
            cylProb μ [.W, .W, .D, .D] := by ring
  linarith

/-- Lemma 8.6 `(iv)`: lower bound on $(\widehat{G}_{p,q,r}\mu)(LWD)$. -/
theorem genEnvPCA_cylProb_LWD_ge {p q r : ℝ} (hpqr : GenProbBounds p q r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    (1 - p) * p * (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .D, .W] +
        (1 - p) * p * (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.W, .W, .D, .D] +
        (1 - p) * p * (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .W, .D] ≤
      cylProb ((genEnvPCA p q r hpqr).step μ) [.L, .W, .D] := by
  rw [cylProb_step_triple]
  have h0 :
      (∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W b₂ .W *
            (genEnvPCA p q r hpqr).φ b₂ b₃ .D) * cylProb μ [.W, .W, b₂, b₃]) ≤
        ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
          ((genEnvPCA p q r hpqr).φ b₀ b₁ .L * (genEnvPCA p q r hpqr).φ b₁ b₂ .W *
            (genEnvPCA p q r hpqr).φ b₂ b₃ .D) * cylProb μ [b₀, b₁, b₂, b₃] := by
    refine le_trans ?_ (Finset.single_le_sum (fun b₀ _ ↦ Finset.sum_nonneg fun b₁ _ ↦
      Finset.sum_nonneg fun b₂ _ ↦ Finset.sum_nonneg fun b₃ _ ↦
        triple_step_term_nonneg hpqr μ .L .W .D b₀ b₁ b₂ b₃) (Finset.mem_univ (.W : EnvelopeState)))
    exact Finset.single_le_sum (fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦
      Finset.sum_nonneg fun b₃ _ ↦ triple_step_term_nonneg hpqr μ .L .W .D .W b₁ b₂ b₃)
      (Finset.mem_univ (.W : EnvelopeState))
  refine le_trans ?_ h0
  rw [EnvelopeState.sum_univ]
  simp only [EnvelopeState.sum_univ]
  have hnn1 : 0 ≤ ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .W .W *
      (genEnvPCA p q r hpqr).φ .W .W .D) * cylProb μ [.W, .W, .W, .W] :=
    triple_step_term_nonneg hpqr μ .L .W .D .W .W .W .W
  have hnn2 : 0 ≤ ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .W .W *
      (genEnvPCA p q r hpqr).φ .W .L .D) * cylProb μ [.W, .W, .W, .L] :=
    triple_step_term_nonneg hpqr μ .L .W .D .W .W .W .L
  have hnn3 : 0 ≤ ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .D .W *
      (genEnvPCA p q r hpqr).φ .D .L .D) * cylProb μ [.W, .W, .D, .L] :=
    triple_step_term_nonneg hpqr μ .L .W .D .W .W .D .L
  have hnn4 : 0 ≤ ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .L .W *
      (genEnvPCA p q r hpqr).φ .L .W .D) * cylProb μ [.W, .W, .L, .W] :=
    triple_step_term_nonneg hpqr μ .L .W .D .W .W .L .W
  have hnn5 : 0 ≤ ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .L .W *
      (genEnvPCA p q r hpqr).φ .L .D .D) * cylProb μ [.W, .W, .L, .D] :=
    triple_step_term_nonneg hpqr μ .L .W .D .W .W .L .D
  have hnn6 : 0 ≤ ((genEnvPCA p q r hpqr).φ .W .W .L * (genEnvPCA p q r hpqr).φ .W .L .W *
      (genEnvPCA p q r hpqr).φ .L .L .D) * cylProb μ [.W, .W, .L, .L] :=
    triple_step_term_nonneg hpqr μ .L .W .D .W .W .L .L
  simp only [genEnvPCA_φ, genEnvTrans_W_W_L, genEnvTrans_W_W_W, genEnvTrans_W_D_D,
    genEnvTrans_W_D_W, genEnvTrans_D_W_D, genEnvTrans_D_D_D] at hnn1 hnn2 hnn3 hnn4 hnn5 hnn6 ⊢
  have hid :
      (1 - p) * p * (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .D, .W] +
          (1 - p) * p * (1 - p - q) * (1 - r) * (1 + r) * cylProb μ [.W, .W, .D, .D] +
          (1 - p) * p * (1 - p - q) * (1 - r) * cylProb μ [.W, .W, .W, .D] =
        (1 - p) * p * ((1 - p - q) * (1 - r)) * cylProb μ [.W, .W, .W, .D] +
          (1 - p) * p * ((1 - p - q) * (1 - r)) * cylProb μ [.W, .W, .D, .W] +
          (1 - p) * p * ((1 - p - q) * (1 - r ^ 2)) * cylProb μ [.W, .W, .D, .D] := by ring
  linarith

/-! ### 5. Disproof of the Literal Equality Printed in Lemma 8.5 Eq. `(8.22)` -/

private def block5CexWord : Fin 6 → EnvelopeState
  | 0 => .L | 1 => .W | 2 => .D | 3 => .L | 4 => .D | 5 => .W

private def block5CexSeq (k : Fin 6) (x : ℤ) : EnvelopeState :=
  block5CexWord ⟨((x + (k : ℤ)) % 6).toNat, by omega⟩

private def block5CexShift (y : ℤ) (k : Fin 6) : Fin 6 :=
  ⟨(((k : ℤ) + y) % 6).toNat, by omega⟩

private def block5CexRefl : Fin 6 → Fin 6
  | 0 => 0 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1

private lemma block5CexWord_neg (z : ℤ) :
    block5CexWord ⟨((-z) % 6).toNat, by omega⟩ =
      block5CexWord ⟨(z % 6).toNat, by omega⟩ := by
  have hz : z % 6 = 0 ∨ z % 6 = 1 ∨ z % 6 = 2 ∨ z % 6 = 3 ∨ z % 6 = 4 ∨ z % 6 = 5 := by
    omega
  rcases hz with h | h | h | h | h | h
  · have h' : (-z) % 6 = 0 := by omega
    simp [h, h', block5CexWord]
  · have h' : (-z) % 6 = 5 := by omega
    simp [h, h', block5CexWord]
  · have h' : (-z) % 6 = 4 := by omega
    simp [h, h', block5CexWord]
  · have h' : (-z) % 6 = 3 := by omega
    simp [h, h', block5CexWord]
  · have h' : (-z) % 6 = 2 := by omega
    simp [h, h', block5CexWord]
  · have h' : (-z) % 6 = 1 := by omega
    simp [h, h', block5CexWord]

private lemma shift1D_block5CexSeq (y : ℤ) (k : Fin 6) :
    shift1D y (block5CexSeq k) = block5CexSeq (block5CexShift y k) := by
  ext x; simp only [shift1D_apply, block5CexSeq, block5CexShift]; congr 2; omega

private lemma reflect1D_block5CexSeq (k : Fin 6) :
    reflect1D (block5CexSeq k) = block5CexSeq (block5CexRefl k) := by
  ext x
  simp only [reflect1D_apply, block5CexSeq]
  have hmod : (-x + (k : ℤ)) % 6 = (-(x + (block5CexRefl k : ℤ))) % 6 := by
    fin_cases k <;> simp [block5CexRefl] <;> omega
  have hfin :
      (⟨((-x + (k : ℤ)) % 6).toNat, by omega⟩ : Fin 6) =
        ⟨((-(x + (block5CexRefl k : ℤ))) % 6).toNat, by omega⟩ :=
    Fin.ext (by simp [hmod])
  rw [hfin]
  exact block5CexWord_neg (x + (block5CexRefl k : ℤ))

private noncomputable def block5CexMeasureRaw : Measure (ℤ → EnvelopeState) :=
  (1 / 6 : ENNReal) • Measure.sum (fun k : Fin 6 ↦ Measure.dirac (block5CexSeq k))

private lemma block5CexMeasureRaw_univ : block5CexMeasureRaw Set.univ = 1 := by
  rw [block5CexMeasureRaw, smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (ENNReal.natCast_ne_top 6)

private noncomputable def block5CexMeasure : ProbabilityMeasure (ℤ → EnvelopeState) :=
  ⟨block5CexMeasureRaw, ⟨block5CexMeasureRaw_univ⟩⟩

private lemma block5CexMeasure_map_equiv {f : (ℤ → EnvelopeState) → (ℤ → EnvelopeState)}
    (hf : Measurable f) (e : Fin 6 ≃ Fin 6)
    (he : ∀ k, f (block5CexSeq k) = block5CexSeq (e k)) :
    block5CexMeasure.map f = block5CexMeasure := by
  classical
  apply Subtype.ext
  change (block5CexMeasure.map f : Measure (ℤ → EnvelopeState)) = block5CexMeasureRaw
  rw [ProbabilityMeasure.toMeasure_map]
  ext s hs
  rw [Measure.map_apply hf hs]
  change block5CexMeasureRaw (f ⁻¹' s) = block5CexMeasureRaw s
  simp only [block5CexMeasureRaw, smul_apply, Measure.sum_apply _ (hf hs),
    Measure.sum_apply _ hs, smul_eq_mul, Measure.dirac_apply' _ (hf hs),
    Measure.dirac_apply' _ hs, tsum_fintype]
  congr 1
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, he, Pi.one_apply, Pi.one_apply]

private lemma block5CexMeasure_isTransReflInvariant :
    IsTransReflInvariant block5CexMeasure := by
  rw [isTransReflInvariant_iff, isTransInvariant_iff, isReflInvariant_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · exact block5CexMeasure_map_equiv (measurable_shift1D y)
      ⟨block5CexShift y, block5CexShift (-y),
        fun k ↦ by ext; simp only [block5CexShift]; omega,
        fun k ↦ by ext; simp only [block5CexShift]; omega⟩ (shift1D_block5CexSeq y)
  · exact block5CexMeasure_map_equiv measurable_reflect1D
      ⟨block5CexRefl, block5CexRefl,
        fun k ↦ by fin_cases k <;> rfl,
        fun k ↦ by fin_cases k <;> rfl⟩ reflect1D_block5CexSeq

private def block5CexCount (w : List EnvelopeState) : ℕ :=
  ∑ k : Fin 6, if ∀ i : Fin w.length, block5CexSeq k (i : ℤ) = w[i] then 1 else 0

private lemma block5CexMeasure_cylProb (w : List EnvelopeState) :
    cylProb block5CexMeasure w = (1 / 6 : ℝ) * (block5CexCount w : ℝ) := by
  rw [cylProb_def, measureReal_def]
  change (block5CexMeasureRaw (wordCyl 0 w)).toReal = _
  simp only [block5CexMeasureRaw, smul_apply, Measure.sum_apply _ (measurableSet_wordCyl 0 w),
    tsum_fintype, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have h16 : ((1 / 6 : ENNReal)).toReal = (1 / 6 : ℝ) := by norm_num
  rw [h16, block5CexCount, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_wordCyl 0 w)]
  by_cases hk : block5CexSeq k ∈ wordCyl 0 w
  · have hk' : ∀ i : Fin w.length, block5CexSeq k (i : ℤ) = w[i] := by
      simpa [mem_wordCyl_iff] using hk
    rw [Set.indicator_of_mem hk, Pi.one_apply, ENNReal.toReal_one]
    split_ifs with h
    · norm_num
    · exact absurd hk' h
  · have hk' : ¬ ∀ i : Fin w.length, block5CexSeq k (i : ℤ) = w[i] := by
      simpa [mem_wordCyl_iff] using hk
    rw [Set.indicator_of_notMem hk, ENNReal.toReal_zero]
    split_ifs with h
    · exact absurd h hk'
    · norm_num

/-- Counterexample on the 6-periodic reflection-invariant measure supported on cyclic shifts of
`(L, W, D, L, D, W)` at `(p, q, r) = (1/100, 1/100, 1/100) ∈ Θ ∩ (0, 1/50]^3` (satisfying
`GenUniversalCond` and `GenRegime2`) refuting the literal equality printed in Lemma 8.5
Eq. `(8.22)` (`Revised_version_25th_August_2025.tex:932`, `\label{bound_A_{5}}`). -/
theorem not_genLWDBlock5_literal_eq :
    ∃ (p q r : ℝ), InGenParamSpace p q r ∧
      (0 < p ∧ p ≤ 1 / 50) ∧ (0 < q ∧ q ≤ 1 / 50) ∧ (0 < r ∧ r ≤ 1 / 50) ∧
      GenUniversalCond p q r ∧ GenRegime2 p q r ∧
      ∃ (μ : ProbabilityMeasure (ℤ → EnvelopeState)),
        IsTransReflInvariant μ ∧
          genLWDBlock5 p q r μ <
            (1 - p) * p * (1 - p - q) * r * (1 - r) * cylProb μ [.W, .D, .L] := by
  have hΘ : InGenParamSpace (1 / 100) (1 / 100) (1 / 100) := by
    rw [inGenParamSpace_iff]; norm_num
  have huniv : GenUniversalCond (1 / 100) (1 / 100) (1 / 100) := by
    rw [genUniversalCond_iff]; norm_num
  have hreg2 : GenRegime2 (1 / 100) (1 / 100) (1 / 100) := by
    rw [genRegime2_iff]; norm_num
  refine ⟨1 / 100, 1 / 100, 1 / 100, hΘ, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, huniv, hreg2,
    block5CexMeasure, block5CexMeasure_isTransReflInvariant, ?_⟩
  have hcWWDL : block5CexCount [.W, .W, .D, .L] = 0 := by decide
  have hcDWDL : block5CexCount [.D, .W, .D, .L] = 0 := by decide
  have hcWDL : block5CexCount [.W, .D, .L] = 1 := by decide
  rw [genLWDBlock5, block5CexMeasure_cylProb, block5CexMeasure_cylProb, block5CexMeasure_cylProb,
    hcWWDL, hcDWDL, hcWDL]
  norm_num

end Papers.arxiv_2405_12199
