module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Edward D. Weinberger,
"Towards a Theory of Pragmatic Information", arXiv:2403.12324 (v8),
https://arxiv.org/abs/2403.12324. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_12324/README.md.
-/

public import Papers.arxiv_2403_12324.SingleMessage
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# The One-Armed Bandit Problem and Laplace's Rule of Succession

Formalization of Section 2.1 and the static trial-$(T + 1)$ model of Section 3.1 in Edward D.
Weinberger, *Towards a Theory of Pragmatic Information* (`arXiv:2403.12324v8`):

1. **Laplace's Rule of Succession and per-play / $T$-trial Shannon entropy (Section 2.1)**:
   - Posterior payout probability estimate $\hat{\pi}(w, T) = \frac{w + 1}{T + 2}$ after $w$
     wins in $T$ trials (`laplaceSuccession`), complement
     $1 - \hat{\pi}(w, T) = \frac{T - w + 1}{T + 2}$ (`one_sub_laplaceSuccession`), and strict
     bounds $0 < \hat{\pi}(w, T) < 1$ for $0 \le w \le T$ (`laplaceSuccession_pos`,
     `laplaceSuccession_lt_one`, `one_sub_laplaceSuccession_pos`).
   - Decreasing sensitivity to a single trial outcome as $T$ increases:
     $\hat{\pi}(w + 1, T + 1) - \hat{\pi}(w, T + 1) = \frac{1}{T + 3}$
     (`laplaceSuccession_win_sub_loss`), strict decrease in $T \ge 0$
     (`laplaceSuccession_win_sub_loss_strictAntiOn`), and vanishing limit as $T \to \infty$
     (`tendsto_laplaceSuccession_win_sub_loss`).
   - Per-play binary Shannon entropy
     $\mathcal{H}(\mathbf{1}_t) = -\pi \log_2 \pi - (1 - \pi) \log_2 (1 - \pi)$
     (`binaryTrialShannonEntropy`), non-negativity on $[0, 1]$
     (`binaryTrialShannonEntropy_nonneg`), strict negativity of the un-negated per-play and
     $T$-trial expressions on $(0, 1)$ (`binaryTrialShannonEntropy_literal_neg`,
     `binaryTrialShannonEntropy_literal_total_neg`), constancy across plays in a
     $\mathrm{Bernoulli}(\pi)$ trial process (`bernoulliTrialMeasure`, `bernoulliTrialPMF`,
     `bernoulliTrialPMF_toMeasure`, `pmfEntropyBase_bernoulliTrialPMF`,
     `shannonEntropyRVReal_bernoulliTrial`, `shannonEntropyRVReal_const_of_hasLaw_bernoulliTrial`,
     `exists_iid_bernoulliTrialProcess`, `exists_iid_bernoulliTrialProcess_iIndepFun`), and total
     $T$-trial Shannon entropy $T \mathcal{H}(\mathbf{1}_t)$ for independent
     $\mathrm{Bernoulli}(\pi)$ trials (`totalShannonEntropy_iid_bernoulliTrial_pmf`,
     `shannonEntropyRVReal_pi_bernoulliTrial`).

2. **One-armed bandit pragmatic information on trial $T + 1$ (Section 3.1)**:
   - Two-outcome state space $\Omega = \mathrm{Bool}$ (`true` = `PAYOUT`, `false` = `NO PAYOUT`) and
     trial-$(T+1)$ message ensemble $\mathcal{M}_{T+1} = \mathrm{Bool}$
     (`true` = `PAYOUT_{T+1}`, `false` = `NO PAYOUT_{T+1}`): prior $\mathbf{q}(w, T)$
     (`banditPrior`), win posterior $\boldsymbol{\pi}_1$ (`banditWinPosterior`), loss posterior
     $\boldsymbol{\pi}_0$ (`banditLossPosterior`, with mismatch disproof
     `laplaceSuccession_succ_ne_loss_formula`), message law $\varphi_\pi$ (`banditMessageDist`),
     and posterior family (`banditPosterior`).
   - Closed-form single-message and ensemble pragmatic information identities on trial $T + 1$
     (`pragmaticInfo_banditWinPosterior`, `pragmaticInfo_banditLossPosterior`,
     `ensemblePragmaticInfo_bandit`, `ensemblePragmaticInfo_bandit_eq_closed_form`), win–loss
     reflection symmetries (`pragmaticInfo_banditWinPosterior_sub`,
     `pragmaticInfo_banditLossPosterior_sub`, `ensemblePragmaticInfo_bandit_one_sub`,
     `ensemblePragmaticInfo_bandit_one_sub_mul`), and strict positivity
     (`pragmaticInfo_banditWinPosterior_pos`, `pragmaticInfo_banditLossPosterior_pos`,
     `ensemblePragmaticInfo_bandit_pos`).

## Main declarations

- Laplace succession: `laplaceSuccession`, `one_sub_laplaceSuccession`, `laplaceSuccession_pos`,
  `laplaceSuccession_lt_one`, `one_sub_laplaceSuccession_pos`, `laplaceSuccession_win_sub_loss`,
  `laplaceSuccession_win_sub_loss_strictAntiOn`, `tendsto_laplaceSuccession_win_sub_loss`.
- Binary trial entropy & Bernoulli process: `binaryTrialShannonEntropy`,
  `binaryTrialShannonEntropy_eq_binEntropy_div_log_two`, `binaryTrialShannonEntropy_nonneg`,
  `binaryTrialShannonEntropy_literal_neg`, `binaryTrialShannonEntropy_literal_total_neg`,
  `bernoulliTrialMeasure`, `bernoulliTrialPMF`, `bernoulliTrialPMF_toMeasure`,
  `pmfEntropyBase_bernoulliTrialPMF`, `totalShannonEntropy_iid_bernoulliTrial_pmf`,
  `shannonEntropyRVReal_bernoulliTrial`, `shannonEntropyRVReal_const_of_hasLaw_bernoulliTrial`,
  `shannonEntropyRVReal_pi_bernoulliTrial`, `exists_iid_bernoulliTrialProcess`,
  `exists_iid_bernoulliTrialProcess_iIndepFun`.
- Bandit model & pragmatic info: `banditPrior`, `banditWinPosterior`, `banditLossPosterior`,
  `laplaceSuccession_succ_ne_loss_formula`, `banditMessageDist`, `banditPosterior`,
  `pragmaticInfo_banditWinPosterior`, `pragmaticInfo_banditLossPosterior`,
  `ensemblePragmaticInfo_bandit`, `ensemblePragmaticInfo_bandit_eq_closed_form`,
  `pragmaticInfo_banditWinPosterior_sub`, `pragmaticInfo_banditLossPosterior_sub`,
  `ensemblePragmaticInfo_bandit_one_sub`, `ensemblePragmaticInfo_bandit_one_sub_mul`,
  `pragmaticInfo_banditWinPosterior_pos`, `pragmaticInfo_banditLossPosterior_pos`,
  `ensemblePragmaticInfo_bandit_pos`.

## Source correspondence

In `082526_first_prag_info_paper.tex`:
- Section 2.1, Equation (1) (`\label{eq: succession}`, lines 78–80): `laplaceSuccession`,
  `laplaceSuccession_def`, `one_sub_laplaceSuccession`, `laplaceSuccession_pos`,
  `laplaceSuccession_lt_one`, `one_sub_laplaceSuccession_pos`, `laplaceSuccession_win_sub_loss`,
  `laplaceSuccession_win_sub_loss_strictAntiOn`, `tendsto_laplaceSuccession_win_sub_loss`.
- Section 2.1, unnumbered displays (per-play binary Shannon entropy and $T$-trial total entropy
  of i.i.d. Bernoulli trials, lines 83–90): `binaryTrialShannonEntropy`,
  `binaryTrialShannonEntropy_def`, `binaryTrialShannonEntropy_eq_binEntropy_div_log_two`,
  `binaryTrialShannonEntropy_zero`, `binaryTrialShannonEntropy_one`,
  `binaryTrialShannonEntropy_one_sub`, `binaryTrialShannonEntropy_nonneg`,
  `binaryTrialShannonEntropy_literal_neg`, `binaryTrialShannonEntropy_literal_total_neg`,
  `bernoulliTrialMeasure`, `bernoulliTrialMeasure_def`,
  `instIsProbabilityMeasureBernoulliTrialMeasure`, `bernoulliTrialPMF`, `bernoulliTrialPMF_def`,
  `bernoulliTrialPMF_true`, `bernoulliTrialPMF_false`, `bernoulliTrialPMF_toMeasure`,
  `pmfEntropyBase_bernoulliTrialPMF`, `totalShannonEntropy_iid_bernoulliTrial_pmf`,
  `shannonEntropyRVReal_bernoulliTrial`, `shannonEntropyRVReal_const_of_hasLaw_bernoulliTrial`,
  `shannonEntropyRVReal_pi_bernoulliTrial`, `exists_iid_bernoulliTrialProcess`,
  `exists_iid_bernoulliTrialProcess_iIndepFun`.
- Section 3.1, One-Armed Bandit Problem (static trial-$(T+1)$ model, lines 276–326; Figure 1,
  lines 319–326): `banditPrior`, `banditWinPosterior`, `banditLossPosterior`,
  `laplaceSuccession_succ_ne_loss_formula`, `banditMessageDist`, `banditPosterior`,
  `pragmaticInfo_banditWinPosterior`, `pragmaticInfo_banditLossPosterior`,
  `ensemblePragmaticInfo_bandit`, `ensemblePragmaticInfo_bandit_eq_closed_form`,
  `pragmaticInfo_banditWinPosterior_sub`, `pragmaticInfo_banditLossPosterior_sub`,
  `ensemblePragmaticInfo_bandit_one_sub`, `ensemblePragmaticInfo_bandit_one_sub_mul`,
  `pragmaticInfo_banditWinPosterior_pos`, `pragmaticInfo_banditLossPosterior_pos`,
  `ensemblePragmaticInfo_bandit_pos`.

## Formalization notes

- **Section 2.1 (lines 85 and 88, per-play and $T$-trial Shannon entropy displays)**: In `v8`, line
  85 fixed the earlier `(1 - p)` typo to `(1 - \pi)`, while the omitted leading minus signs
  remain on both $\mathcal{H}(\mathbf{1}_t) = \pi \log_2 \pi + (1 - \pi) \log_2 (1 - \pi)$
  (line 85) and $T \mathcal{H}(\mathbf{1}_t) = T[\pi \log_2 \pi + (1 - \pi) \log_2 (1 - \pi)]$
  (line 88); `binaryTrialShannonEntropy` formalizes the standard nonnegative binary Shannon
  entropy $-\pi \log_2 \pi - (1 - \pi) \log_2 (1 - \pi)$, while
  `binaryTrialShannonEntropy_literal_neg` and `binaryTrialShannonEntropy_literal_total_neg` show
  the un-negated expressions are strictly negative on $(0, 1)$ (for $T \ge 1$).
- **Section 3.1 (lines 289–290, $\boldsymbol{\pi}_0$ display)**: Line 289 of the display for
  $\boldsymbol{\pi}_0$ after receiving $\mathtt{NO\ PAYOUT}_{T+1}$ has a copy-paste typo
  $\big(\hat{\pi}(w+1, T+1), 1 - \hat{\pi}(w+1, T+1)\big)$, whereas the immediately following
  line 290 $\big(\frac{w+1}{T+3}, \frac{T-w+2}{T+3}\big)$ and the derivation at line 302 use the
  true loss posterior $\big(\hat{\pi}(w, T+1), 1 - \hat{\pi}(w, T+1)\big)$, formalized in
  `banditLossPosterior`, while `laplaceSuccession_succ_ne_loss_formula` proves
  $\hat{\pi}(w + 1, T + 1) \ne \frac{w + 1}{T + 3}$ when $T \ge 0$.
-/

public section

noncomputable section

open scoped BigOperators unitInterval
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2403_12324

/-! ### Laplace's Rule of Succession and per-play Shannon entropy -/

section LaplaceSuccession

/-- **Laplace's Rule of Succession** $\hat{\pi}(w, T) = \frac{w + 1}{T + 2}$, estimating the
payout probability $\pi$ after observing $w$ wins in $T$ independent trials. -/
def laplaceSuccession (w T : ℝ) : ℝ :=
  (w + 1) / (T + 2)

/-- Definitional unfolding of `laplaceSuccession`. -/
lemma laplaceSuccession_def (w T : ℝ) :
    laplaceSuccession w T = (w + 1) / (T + 2) := by rfl

/-- The complementary no-payout probability estimate under Laplace's Rule of Succession is
$1 - \hat{\pi}(w, T) = \frac{T - w + 1}{T + 2}$ for $T \ge 0$. -/
theorem one_sub_laplaceSuccession {w T : ℝ} (hT : 0 ≤ T) :
    1 - laplaceSuccession w T = (T - w + 1) / (T + 2) := by
  have hT2 : T + 2 ≠ 0 := by linarith
  rw [laplaceSuccession_def]
  field_simp [hT2]
  ring

/-- For $w \ge 0$ and $T \ge 0$, Laplace's succession estimate is strictly positive:
$0 < \hat{\pi}(w, T)$. -/
theorem laplaceSuccession_pos {w T : ℝ} (hw : 0 ≤ w) (hT : 0 ≤ T) :
    0 < laplaceSuccession w T := by
  rw [laplaceSuccession_def]
  exact div_pos (by linarith) (by linarith)

/-- For $w \le T$ and $T \ge 0$, Laplace's succession estimate is strictly less than $1$:
$\hat{\pi}(w, T) < 1$. -/
theorem laplaceSuccession_lt_one {w T : ℝ} (hwT : w ≤ T) (hT : 0 ≤ T) :
    laplaceSuccession w T < 1 := by
  rw [laplaceSuccession_def, div_lt_iff₀ (by linarith)]
  linarith

/-- For $w \le T$ and $T \ge 0$, the complementary no-payout estimate is strictly positive:
$0 < 1 - \hat{\pi}(w, T)$. -/
theorem one_sub_laplaceSuccession_pos {w T : ℝ} (hwT : w ≤ T) (hT : 0 ≤ T) :
    0 < 1 - laplaceSuccession w T :=
  sub_pos.mpr (laplaceSuccession_lt_one hwT hT)

/-- **Single-trial sensitivity of Laplace's Rule of Succession**: the difference between the
updated payout probability estimates after a win versus after a loss on trial $T + 1$ is
$\hat{\pi}(w + 1, T + 1) - \hat{\pi}(w, T + 1) = \frac{1}{T + 3}$, independent of $w$. -/
theorem laplaceSuccession_win_sub_loss {w T : ℝ} (hT : 0 ≤ T) :
    laplaceSuccession (w + 1) (T + 1) - laplaceSuccession w (T + 1) = 1 / (T + 3) := by
  have hT3 : T + 1 + 2 ≠ 0 := by linarith
  rw [laplaceSuccession_def, laplaceSuccession_def]
  field_simp [hT3]
  ring

/-- The sensitivity $\hat{\pi}(w(T) + 1, T + 1) - \hat{\pi}(w(T), T + 1) = \frac{1}{T + 3}$ of
Laplace's Rule of Succession to an individual trial outcome is strictly decreasing on
$[0, \infty)$. -/
theorem laplaceSuccession_win_sub_loss_strictAntiOn (w : ℝ → ℝ) :
    StrictAntiOn
      (fun T : ℝ ↦ laplaceSuccession (w T + 1) (T + 1) - laplaceSuccession (w T) (T + 1))
      (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [Set.mem_Ici] at hT₁ hT₂
  dsimp only
  rw [laplaceSuccession_win_sub_loss hT₁, laplaceSuccession_win_sub_loss hT₂]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- As the number of prior trials $T \to \infty$, the sensitivity
$\hat{\pi}(w(T) + 1, T + 1) - \hat{\pi}(w(T), T + 1)$ of Laplace's estimate to a single trial
outcome converges to $0$ for any win-count trajectory $w : \mathbb{N} \to \mathbb{R}$. -/
theorem tendsto_laplaceSuccession_win_sub_loss (w : ℕ → ℝ) :
    Filter.Tendsto
      (fun T : ℕ ↦ laplaceSuccession (w T + 1) ((T : ℝ) + 1) -
        laplaceSuccession (w T) ((T : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  have hcongr :
      (fun T : ℕ ↦ laplaceSuccession (w T + 1) ((T : ℝ) + 1) -
        laplaceSuccession (w T) ((T : ℝ) + 1)) =
      fun T : ℕ ↦ ((T : ℝ) + 3)⁻¹ := by
    ext T
    rw [laplaceSuccession_win_sub_loss (Nat.cast_nonneg T), one_div]
  rw [hcongr]
  have hlin : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ) + 3) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp hlin

/-- **Per-play binary Shannon entropy**
$\mathcal{H}(\mathbf{1}_t) = -\pi \log_2 \pi - (1 - \pi) \log_2 (1 - \pi)$ of an independent
Bernoulli trial with win probability $\pi$. -/
def binaryTrialShannonEntropy (π : ℝ) : ℝ :=
  -π * Real.logb 2 π - (1 - π) * Real.logb 2 (1 - π)

/-- Definitional unfolding of `binaryTrialShannonEntropy`. -/
lemma binaryTrialShannonEntropy_def (π : ℝ) :
    binaryTrialShannonEntropy π =
      -π * Real.logb 2 π - (1 - π) * Real.logb 2 (1 - π) := by rfl

/-- `binaryTrialShannonEntropy π` equals Mathlib's natural-logarithm binary entropy
`Real.binEntropy π` divided by `Real.log 2`. -/
lemma binaryTrialShannonEntropy_eq_binEntropy_div_log_two (π : ℝ) :
    binaryTrialShannonEntropy π = Real.binEntropy π / Real.log 2 := by
  rw [binaryTrialShannonEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

/-- `binaryTrialShannonEntropy 0 = 0`. -/
@[simp, grind =] lemma binaryTrialShannonEntropy_zero : binaryTrialShannonEntropy 0 = 0 := by
  simp [binaryTrialShannonEntropy_def]

/-- `binaryTrialShannonEntropy 1 = 0`. -/
@[simp, grind =] lemma binaryTrialShannonEntropy_one : binaryTrialShannonEntropy 1 = 0 := by
  simp [binaryTrialShannonEntropy_def]

/-- Symmetry of binary trial Shannon entropy under $\pi \mapsto 1 - \pi$. -/
lemma binaryTrialShannonEntropy_one_sub (π : ℝ) :
    binaryTrialShannonEntropy (1 - π) = binaryTrialShannonEntropy π := by
  rw [binaryTrialShannonEntropy_eq_binEntropy_div_log_two, Real.binEntropy_one_sub,
    ← binaryTrialShannonEntropy_eq_binEntropy_div_log_two]

/-- For $\pi \in [0, 1]$, the per-play binary Shannon entropy is nonnegative:
$0 \le \mathcal{H}(\mathbf{1}_t)$. -/
theorem binaryTrialShannonEntropy_nonneg {π : ℝ} (hπ : π ∈ Set.Icc 0 1) :
    0 ≤ binaryTrialShannonEntropy π := by
  rw [binaryTrialShannonEntropy_eq_binEntropy_div_log_two]
  exact div_nonneg (Real.binEntropy_nonneg hπ.1 hπ.2) (Real.log_pos one_lt_two).le

/-- For $\pi \in (0, 1)$, the un-negated expression
$\pi \log_2 \pi + (1 - \pi) \log_2 (1 - \pi)$ is strictly negative. -/
theorem binaryTrialShannonEntropy_literal_neg {π : ℝ} (hπ : π ∈ Set.Ioo 0 1) :
    π * Real.logb 2 π + (1 - π) * Real.logb 2 (1 - π) < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : π * Real.logb 2 π < 0 := by
    rw [Real.logb]
    exact mul_neg_of_pos_of_neg hπ.1 (div_neg_of_neg_of_pos (Real.log_neg hπ.1 hπ.2) hlog2)
  have h2 : (1 - π) * Real.logb 2 (1 - π) < 0 := by
    rw [Real.logb]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hπ.2)
      (div_neg_of_neg_of_pos (Real.log_neg (sub_pos.mpr hπ.2) (by linarith [hπ.1])) hlog2)
  exact add_neg h1 h2

/-- For $T \ge 1$ and $\pi \in (0, 1)$, the un-negated $T$-trial expression
$T \big[\pi \log_2 \pi + (1 - \pi) \log_2 (1 - \pi)\big]$ is strictly negative. -/
theorem binaryTrialShannonEntropy_literal_total_neg {T : ℕ} (hT : 1 ≤ T) {π : ℝ}
    (hπ : π ∈ Set.Ioo 0 1) :
    (T : ℝ) * (π * Real.logb 2 π + (1 - π) * Real.logb 2 (1 - π)) < 0 := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  exact mul_neg_of_pos_of_neg hT_pos (binaryTrialShannonEntropy_literal_neg hπ)

/-- Single-play $\mathrm{Bernoulli}(\pi)$ payout distribution on $\mathrm{Bool}$ (`true` = win
$1$, `false` = loss $0$) for a payout probability $\pi \in [0, 1]$. -/
def bernoulliTrialMeasure (π : I) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false π

/-- Definitional unfolding of `bernoulliTrialMeasure`. -/
lemma bernoulliTrialMeasure_def (π : I) :
    bernoulliTrialMeasure π = ProbabilityTheory.bernoulliMeasure true false π := by rfl

/-- `bernoulliTrialMeasure π` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliTrialMeasure (π : I) :
    IsProbabilityMeasure (bernoulliTrialMeasure π) := by
  rw [bernoulliTrialMeasure_def]
  infer_instance

/-- Single-play $\mathrm{Bernoulli}(\pi)$ payout probability mass function on $\mathrm{Bool}$
(`true` = win $1$, `false` = loss $0$) for a payout probability $\pi \in [0, 1]$. -/
def bernoulliTrialPMF (π : I) : PMF Bool :=
  (bernoulliTrialMeasure π).toPMF

/-- Definitional unfolding of `bernoulliTrialPMF`. -/
lemma bernoulliTrialPMF_def (π : I) :
    bernoulliTrialPMF π = (bernoulliTrialMeasure π).toPMF := by rfl

/-- Probability mass of a win (`true`) under `bernoulliTrialPMF π`. -/
@[simp, grind =] lemma bernoulliTrialPMF_true (π : I) :
    bernoulliTrialPMF π true = ENNReal.ofReal (π : ℝ) := by
  rw [bernoulliTrialPMF_def, Measure.toPMF_apply, bernoulliTrialMeasure_def,
    bernoulliMeasure_apply_of_mem_of_notMem π (measurableSet_singleton true) rfl (by simp),
    ENNReal.ofReal_eq_coe_nnreal π.2.1]
  rfl

/-- Probability mass of a loss (`false`) under `bernoulliTrialPMF π`. -/
@[simp, grind =] lemma bernoulliTrialPMF_false (π : I) :
    bernoulliTrialPMF π false = ENNReal.ofReal (1 - (π : ℝ)) := by
  rw [bernoulliTrialPMF_def, Measure.toPMF_apply, bernoulliTrialMeasure_def,
    bernoulliMeasure_apply_of_notMem_of_mem π (measurableSet_singleton false) (by simp) rfl,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr π.2.2)]
  rfl

/-- Converting `bernoulliTrialPMF π` to a measure recovers `bernoulliTrialMeasure π`. -/
theorem bernoulliTrialPMF_toMeasure (π : I) :
    (bernoulliTrialPMF π).toMeasure = bernoulliTrialMeasure π := by
  rw [bernoulliTrialPMF_def, Measure.toPMF_toMeasure]

/-- Base-2 Shannon entropy of `bernoulliTrialPMF π` equals `binaryTrialShannonEntropy (π : ℝ)`. -/
theorem pmfEntropyBase_bernoulliTrialPMF (π : I) :
    pmfEntropyBase 2 (bernoulliTrialPMF π) = binaryTrialShannonEntropy (π : ℝ) := by
  rw [pmfEntropyBase_def, Fintype.sum_bool, bernoulliTrialPMF_true, bernoulliTrialPMF_false,
    ENNReal.toReal_ofReal π.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr π.2.2),
    ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    binaryTrialShannonEntropy_eq_binEntropy_div_log_two, Nat.cast_ofNat]

/-- **Total $T$-trial Shannon entropy for i.i.d. $\mathrm{Bernoulli}(\pi)$ `PMF`s**:
the base-2 Shannon entropy of the $T$-fold independent product
`PMF.pi fun _ : Fin T ↦ bernoulliTrialPMF π` equals $T \mathcal{H}(\mathbf{1}_t)$. -/
theorem totalShannonEntropy_iid_bernoulliTrial_pmf (T : ℕ) (π : I) :
    pmfEntropyBase 2 (PMF.pi fun _ : Fin T ↦ bernoulliTrialPMF π) =
      (T : ℝ) * binaryTrialShannonEntropy (π : ℝ) := by
  rw [pmfEntropyBase_pi_const, pmfEntropyBase_bernoulliTrialPMF]

/-- For any $\mathrm{Bernoulli}(\pi)$-distributed play outcome random variable
$X : S \to \mathrm{Bool}$, the base-2 Shannon entropy `shannonEntropyRVReal X P / Real.log 2`
equals `binaryTrialShannonEntropy (π : ℝ)`. -/
theorem shannonEntropyRVReal_bernoulliTrial {S : Type*} [MeasurableSpace S]
    {P : Measure S} {X : S → Bool} {π : I}
    (hX : HasLaw X (bernoulliTrialMeasure π) P) :
    shannonEntropyRVReal X P / Real.log 2 = binaryTrialShannonEntropy (π : ℝ) := by
  rw [shannonEntropyRVReal_def, hX.map_eq, bernoulliTrialMeasure_def, shannonEntropyReal_def,
    Fintype.sum_bool]
  have htrue :
      (ProbabilityTheory.bernoulliMeasure true false π).real ({true} : Set Bool) = (π : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem π (measurableSet_singleton true) rfl (by simp)
  have hfalse :
      (ProbabilityTheory.bernoulliMeasure true false π).real ({false} : Set Bool) =
        1 - (π : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem π (measurableSet_singleton false) (by simp) rfl
  rw [htrue, hfalse, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    binaryTrialShannonEntropy_eq_binEntropy_div_log_two]

/-- **Constancy of per-play Shannon entropy**: for any play sequence
$X : \mathbb{N} \to S \to \mathrm{Bool}$ whose marginals all have law
`bernoulliTrialMeasure π`, the base-2 Shannon entropy of play $t$ equals
`binaryTrialShannonEntropy (π : ℝ)` and is invariant across plays $t_1, t_2 \in \mathbb{N}$. -/
theorem shannonEntropyRVReal_const_of_hasLaw_bernoulliTrial {S : Type*} [MeasurableSpace S]
    {P : Measure S} {X : ℕ → S → Bool} {π : I}
    (hX : ∀ t : ℕ, HasLaw (X t) (bernoulliTrialMeasure π) P) :
    ∀ t₁ t₂ : ℕ,
      shannonEntropyRVReal (X t₁) P / Real.log 2 = binaryTrialShannonEntropy (π : ℝ) ∧
        shannonEntropyRVReal (X t₁) P / Real.log 2 =
          shannonEntropyRVReal (X t₂) P / Real.log 2 :=
  fun t₁ t₂ ↦
    ⟨shannonEntropyRVReal_bernoulliTrial (hX t₁),
      (shannonEntropyRVReal_bernoulliTrial (hX t₁)).trans
        (shannonEntropyRVReal_bernoulliTrial (hX t₂)).symm⟩

private lemma toMeasure_pi_bernoulliTrialPMF (T : ℕ) (π : I) :
    (PMF.pi fun _ : Fin T ↦ bernoulliTrialPMF π).toMeasure =
      Measure.pi fun _ : Fin T ↦ bernoulliTrialMeasure π := by
  rw [Measure.ext_iff_singleton]
  intro f
  have hset : ({f} : Set (Fin T → Bool)) = Set.pi Set.univ fun t ↦ {f t} := by
    ext g
    simp [funext_iff]
  rw [(PMF.pi fun _ : Fin T ↦ bernoulliTrialPMF π).toMeasure_apply_singleton f
        (measurableSet_singleton f),
      PMF.pi_apply, hset, Measure.pi_pi]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← bernoulliTrialPMF_toMeasure,
    (bernoulliTrialPMF π).toMeasure_apply_singleton (f t) (measurableSet_singleton (f t))]

/-- **Total $T$-trial Shannon entropy for independent $\mathrm{Bernoulli}(\pi)$ plays**:
for any independent sequence $X : \mathbb{N} \to S \to \mathrm{Bool}$ of
$\mathrm{Bernoulli}(\pi)$ play outcomes on a probability space $(S, P)$, the joint base-2
Shannon entropy of the first $T$ trials equals $T \mathcal{H}(\mathbf{1}_t)$. -/
theorem shannonEntropyRVReal_pi_bernoulliTrial {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {X : ℕ → S → Bool} {π : I} (T : ℕ)
    (hindep : iIndepFun X P) (hX : ∀ t : ℕ, HasLaw (X t) (bernoulliTrialMeasure π) P) :
    shannonEntropyRVReal (fun s (t : Fin T) ↦ X t s) P / Real.log 2 =
      (T : ℝ) * binaryTrialShannonEntropy (π : ℝ) := by
  have hindepFin : iIndepFun (fun t : Fin T ↦ X t) P := hindep.precomp Fin.val_injective
  have hXFin : ∀ t : Fin T, HasLaw (X t) (bernoulliTrialMeasure π) P := fun t ↦ hX t
  have hmap : P.map (fun s (t : Fin T) ↦ X t s) =
      Measure.pi fun _ : Fin T ↦ bernoulliTrialMeasure π :=
    ((iIndepFun_iff_hasLaw_pi_pi hXFin).mp hindepFin).map_eq
  rw [shannonEntropyRVReal_def, hmap, ← toMeasure_pi_bernoulliTrialPMF,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def,
    ← totalShannonEntropy_iid_bernoulliTrial_pmf T π, pmfEntropyBase_def, Nat.cast_ofNat]

/-- Non-vacuity witness for an i.i.d. $\mathrm{Bernoulli}(\pi)$ play process on the infinite
product space `ℕ → Bool` equipped with `Measure.infinitePi (fun _ : ℕ ↦ bernoulliTrialMeasure π)`
and coordinate projections `X t ω := ω t`. -/
theorem exists_iid_bernoulliTrialProcess (π : I) :
    ∃ (P : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool),
      IsProbabilityMeasure P ∧
      Pairwise (fun i j ↦ IndepFun (X i) (X j) P) ∧
      (∀ t : ℕ, HasLaw (X t) (bernoulliTrialMeasure π) P) := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ bernoulliTrialMeasure π)
  let X : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ ω t
  have hP : IsProbabilityMeasure P := inferInstance
  refine ⟨P, X, hP, ?_, ?_⟩
  · exact fun _ _ hij ↦
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliTrialMeasure π)
        (X := fun _ : ℕ ↦ (id : Bool → Bool)) fun _ ↦ measurable_id).indepFun hij
  · exact fun t ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ bernoulliTrialMeasure π) t).hasLaw

/-- Non-vacuity witness for an i.i.d. $\mathrm{Bernoulli}(\pi)$ play process with joint
independence `iIndepFun X P` on `ℕ → Bool` equipped with
`Measure.infinitePi (fun _ : ℕ ↦ bernoulliTrialMeasure π)`. -/
theorem exists_iid_bernoulliTrialProcess_iIndepFun (π : I) :
    ∃ (P : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool),
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ t : ℕ, HasLaw (X t) (bernoulliTrialMeasure π) P) := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ bernoulliTrialMeasure π)
  let X : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ ω t
  have hP : IsProbabilityMeasure P := inferInstance
  refine ⟨P, X, hP, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliTrialMeasure π)
      (X := fun _ : ℕ ↦ (id : Bool → Bool)) fun _ ↦ measurable_id
  · exact fun t ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ bernoulliTrialMeasure π) t).hasLaw

end LaplaceSuccession

/-! ### One-armed bandit pragmatic information on trial $T + 1$ -/

section OneArmedBandit

/-- **One-armed bandit prior distribution** $\mathbf{q}(w, T)$ on $\Omega = \mathrm{Bool}$
(`true` = `PAYOUT`, `false` = `NO PAYOUT`) after $w$ wins in $T$ trials, defined via Laplace's Rule
of Succession by $q_{\mathtt{PAYOUT}} = \hat{\pi}(w, T)$ and
$q_{\mathtt{NO\ PAYOUT}} = 1 - \hat{\pi}(w, T)$. -/
def banditPrior (w T : ℝ) (b : Bool) : ℝ :=
  if b then laplaceSuccession w T else 1 - laplaceSuccession w T

/-- Definitional unfolding of `banditPrior`. -/
lemma banditPrior_def (w T : ℝ) :
    banditPrior w T =
      fun b ↦ if b then laplaceSuccession w T else 1 - laplaceSuccession w T := by rfl

/-- Prior probability of `PAYOUT` (`true`). -/
@[simp, grind =] lemma banditPrior_true (w T : ℝ) :
    banditPrior w T true = laplaceSuccession w T := by rfl

/-- Prior probability of `NO PAYOUT` (`false`). -/
@[simp, grind =] lemma banditPrior_false (w T : ℝ) :
    banditPrior w T false = 1 - laplaceSuccession w T := by rfl

/-- Explicit rational formula for `banditPrior w T true`. -/
lemma banditPrior_true_eq (w T : ℝ) :
    banditPrior w T true = (w + 1) / (T + 2) := by rfl

/-- Explicit rational formula for `banditPrior w T false` when $T \ge 0$. -/
lemma banditPrior_false_eq {w T : ℝ} (hT : 0 ≤ T) :
    banditPrior w T false = (T - w + 1) / (T + 2) := by
  rw [banditPrior_false, one_sub_laplaceSuccession hT]

/-- For $0 \le w \le T$, the bandit prior distribution $\mathbf{q}(w, T)$ is strictly positive on
both outcomes. -/
theorem banditPrior_pos {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) (b : Bool) :
    0 < banditPrior w T b := by
  have hT : 0 ≤ T := hw.trans hwT
  cases b
  · exact one_sub_laplaceSuccession_pos hwT hT
  · exact laplaceSuccession_pos hw hT

/-- For $0 \le w \le T$, the bandit prior distribution $\mathbf{q}(w, T)$ is nonnegative on both
outcomes. -/
theorem banditPrior_nonneg {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) (b : Bool) :
    0 ≤ banditPrior w T b :=
  (banditPrior_pos hw hwT b).le

/-- The bandit prior probabilities sum to $1$ over $\Omega = \mathrm{Bool}$. -/
theorem sum_banditPrior (w T : ℝ) :
    ∑ b : Bool, banditPrior w T b = 1 := by
  rw [Fintype.sum_bool, banditPrior_true, banditPrior_false, add_sub_cancel]

/-- **Updated posterior distribution on a win** ($\boldsymbol{\pi}_1$, upon receiving message
$\mathtt{PAYOUT}_{T+1}$), given by $\mathbf{q}(w + 1, T + 1)$. -/
def banditWinPosterior (w T : ℝ) (b : Bool) : ℝ :=
  banditPrior (w + 1) (T + 1) b

/-- Definitional unfolding of `banditWinPosterior`. -/
lemma banditWinPosterior_def (w T : ℝ) :
    banditWinPosterior w T = banditPrior (w + 1) (T + 1) := by rfl

/-- On a win in trial $T + 1$, the posterior payout probability is $\frac{w + 2}{T + 3}$. -/
theorem banditWinPosterior_true_eq (w T : ℝ) :
    banditWinPosterior w T true = (w + 2) / (T + 3) := by
  rw [banditWinPosterior_def, banditPrior_true, laplaceSuccession_def]
  ring

/-- On a win in trial $T + 1$ with $T \ge 0$, the posterior no-payout probability is
$\frac{T - w + 1}{T + 3}$. -/
theorem banditWinPosterior_false_eq {w T : ℝ} (hT : 0 ≤ T) :
    banditWinPosterior w T false = (T - w + 1) / (T + 3) := by
  rw [banditWinPosterior_def, banditPrior_false, one_sub_laplaceSuccession (by linarith)]
  ring

/-- For $0 \le w \le T$, the win posterior $\boldsymbol{\pi}_1$ is strictly positive on both
outcomes. -/
theorem banditWinPosterior_pos {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) (b : Bool) :
    0 < banditWinPosterior w T b := by
  rw [banditWinPosterior_def]
  exact banditPrior_pos (by linarith) (by linarith) b

/-- For $0 \le w \le T$, the win posterior $\boldsymbol{\pi}_1$ is nonnegative on both outcomes. -/
theorem banditWinPosterior_nonneg {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) (b : Bool) :
    0 ≤ banditWinPosterior w T b :=
  (banditWinPosterior_pos hw hwT b).le

/-- The win posterior probabilities sum to $1$ over $\Omega = \mathrm{Bool}$. -/
theorem sum_banditWinPosterior (w T : ℝ) :
    ∑ b : Bool, banditWinPosterior w T b = 1 := by
  rw [banditWinPosterior_def, sum_banditPrior]

/-- For $w \le T$ and $T \ge 0$, the win posterior $\boldsymbol{\pi}_1$ strictly differs from the
prior $\mathbf{q}(w, T)$. -/
theorem banditWinPosterior_ne_banditPrior {w T : ℝ} (hwT : w ≤ T) (hT : 0 ≤ T) :
    banditWinPosterior w T ≠ banditPrior w T := by
  intro heq
  have htrue : banditWinPosterior w T true = banditPrior w T true := congrFun heq true
  rw [banditWinPosterior_true_eq, banditPrior_true_eq] at htrue
  have hT2 : T + 2 ≠ 0 := by linarith
  have hT3 : T + 3 ≠ 0 := by linarith
  rw [div_eq_div_iff hT3 hT2] at htrue
  linarith

/-- **Updated posterior distribution on a loss** ($\boldsymbol{\pi}_0$, upon receiving message
$\mathtt{NO\ PAYOUT}_{T+1}$), given by $\mathbf{q}(w, T + 1)$. -/
def banditLossPosterior (w T : ℝ) (b : Bool) : ℝ :=
  banditPrior w (T + 1) b

/-- Definitional unfolding of `banditLossPosterior`. -/
lemma banditLossPosterior_def (w T : ℝ) :
    banditLossPosterior w T = banditPrior w (T + 1) := by rfl

/-- On a loss in trial $T + 1$, the posterior payout probability is $\frac{w + 1}{T + 3}$. -/
theorem banditLossPosterior_true_eq (w T : ℝ) :
    banditLossPosterior w T true = (w + 1) / (T + 3) := by
  rw [banditLossPosterior_def, banditPrior_true, laplaceSuccession_def]
  ring

/-- The first-line expression $\hat{\pi}(w + 1, T + 1)$ does not equal the loss posterior
payout probability $\frac{w + 1}{T + 3}$ when $T \ge 0$. -/
theorem laplaceSuccession_succ_ne_loss_formula {w T : ℝ} (hT : 0 ≤ T) :
    laplaceSuccession (w + 1) (T + 1) ≠ (w + 1) / (T + 3) := by
  have hT3 : T + 3 ≠ 0 := by linarith
  have hden : T + 1 + 2 = T + 3 := by ring
  rw [laplaceSuccession_def, hden, ne_eq, div_left_inj₀ hT3]
  linarith

/-- On a loss in trial $T + 1$ with $T \ge 0$, the posterior no-payout probability is
$\frac{T - w + 2}{T + 3}$. -/
theorem banditLossPosterior_false_eq {w T : ℝ} (hT : 0 ≤ T) :
    banditLossPosterior w T false = (T - w + 2) / (T + 3) := by
  rw [banditLossPosterior_def, banditPrior_false, one_sub_laplaceSuccession (by linarith)]
  ring

/-- For $0 \le w \le T$, the loss posterior $\boldsymbol{\pi}_0$ is strictly positive on both
outcomes. -/
theorem banditLossPosterior_pos {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) (b : Bool) :
    0 < banditLossPosterior w T b := by
  rw [banditLossPosterior_def]
  exact banditPrior_pos hw (by linarith) b

/-- For $0 \le w \le T$, the loss posterior $\boldsymbol{\pi}_0$ is nonnegative on both outcomes. -/
theorem banditLossPosterior_nonneg {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) (b : Bool) :
    0 ≤ banditLossPosterior w T b :=
  (banditLossPosterior_pos hw hwT b).le

/-- The loss posterior probabilities sum to $1$ over $\Omega = \mathrm{Bool}$. -/
theorem sum_banditLossPosterior (w T : ℝ) :
    ∑ b : Bool, banditLossPosterior w T b = 1 := by
  rw [banditLossPosterior_def, sum_banditPrior]

/-- For $w \ge 0$ and $T \ge 0$, the loss posterior $\boldsymbol{\pi}_0$ strictly differs from the
prior $\mathbf{q}(w, T)$. -/
theorem banditLossPosterior_ne_banditPrior {w T : ℝ} (hw : 0 ≤ w) (hT : 0 ≤ T) :
    banditLossPosterior w T ≠ banditPrior w T := by
  intro heq
  have htrue : banditLossPosterior w T true = banditPrior w T true := congrFun heq true
  rw [banditLossPosterior_true_eq, banditPrior_true_eq] at htrue
  have hT2 : T + 2 ≠ 0 := by linarith
  have hT3 : T + 3 ≠ 0 := by linarith
  rw [div_eq_div_iff hT3 hT2] at htrue
  linarith

/-- **Trial-$(T+1)$ message distribution** $\varphi_\pi$ on $\mathcal{M}_{T+1} = \mathrm{Bool}$,
assigning probability $\pi$ to $\mathtt{PAYOUT}_{T+1}$ (`true`) and $1 - \pi$ to
$\mathtt{NO\ PAYOUT}_{T+1}$ (`false`). -/
def banditMessageDist (π : ℝ) (m : Bool) : ℝ :=
  if m then π else 1 - π

/-- Definitional unfolding of `banditMessageDist`. -/
lemma banditMessageDist_def (π : ℝ) :
    banditMessageDist π = fun m ↦ if m then π else 1 - π := by rfl

/-- Message probability of $\mathtt{PAYOUT}_{T+1}$ (`true`). -/
@[simp, grind =] lemma banditMessageDist_true (π : ℝ) :
    banditMessageDist π true = π := by rfl

/-- Message probability of $\mathtt{NO\ PAYOUT}_{T+1}$ (`false`). -/
@[simp, grind =] lemma banditMessageDist_false (π : ℝ) :
    banditMessageDist π false = 1 - π := by rfl

/-- The message probabilities sum to $1$ over $\mathcal{M}_{T+1} = \mathrm{Bool}$. -/
theorem sum_banditMessageDist (π : ℝ) :
    ∑ m : Bool, banditMessageDist π m = 1 := by
  rw [Fintype.sum_bool, banditMessageDist_true, banditMessageDist_false, add_sub_cancel]

/-- The per-play binary Shannon entropy $\mathcal{H}(\mathbf{1}_t)$ equals the base-2 Shannon sum of
the message distribution `banditMessageDist π`. -/
theorem binaryTrialShannonEntropy_eq_sum_banditMessageDist (π : ℝ) :
    binaryTrialShannonEntropy π =
      ∑ m : Bool, -banditMessageDist π m * Real.logb 2 (banditMessageDist π m) := by
  rw [Fintype.sum_bool, banditMessageDist_true, banditMessageDist_false,
    binaryTrialShannonEntropy_def]
  ring

/-- **Conditional posterior family** $m \mapsto \mathbf{p}_m$ on trial $T + 1$, mapping
$\mathtt{PAYOUT}_{T+1}$ (`true`) to `banditWinPosterior w T` ($\boldsymbol{\pi}_1$) and
$\mathtt{NO\ PAYOUT}_{T+1}$ (`false`) to `banditLossPosterior w T` ($\boldsymbol{\pi}_0$). -/
def banditPosterior (w T : ℝ) (m : Bool) : Bool → ℝ :=
  if m then banditWinPosterior w T else banditLossPosterior w T

/-- Definitional unfolding of `banditPosterior`. -/
lemma banditPosterior_def (w T : ℝ) :
    banditPosterior w T =
      fun m ↦ if m then banditWinPosterior w T else banditLossPosterior w T := by rfl

/-- Posterior distribution on $\mathtt{PAYOUT}_{T+1}$ (`true`). -/
@[simp, grind =] lemma banditPosterior_true (w T : ℝ) :
    banditPosterior w T true = banditWinPosterior w T := by rfl

/-- Posterior distribution on $\mathtt{NO\ PAYOUT}_{T+1}$ (`false`). -/
@[simp, grind =] lemma banditPosterior_false (w T : ℝ) :
    banditPosterior w T false = banditLossPosterior w T := by rfl

/-! ### Closed-form pragmatic information identities and strict positivity -/

/-- **Closed-form pragmatic information of a win on trial $T + 1$**:
$$D_\Delta(\boldsymbol{\pi}_1 \Vert \mathbf{q}) =
\frac{w + 2}{T + 3} \log_2 \left[\frac{(w + 2)(T + 2)}{(T + 3)(w + 1)}\right] +
\frac{T - w + 1}{T + 3} \log_2 \left[\frac{T + 2}{T + 3}\right].$$ -/
theorem pragmaticInfo_banditWinPosterior {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) :
    pragmaticInfo (banditWinPosterior w T) (banditPrior w T) =
      (w + 2) / (T + 3) * Real.logb 2 (((w + 2) * (T + 2)) / ((T + 3) * (w + 1))) +
        (T - w + 1) / (T + 3) * Real.logb 2 ((T + 2) / (T + 3)) := by
  have hT : 0 ≤ T := hw.trans hwT
  have hT2 : T + 2 ≠ 0 := by linarith
  have hT3 : T + 3 ≠ 0 := by linarith
  have hw1 : w + 1 ≠ 0 := by linarith
  have hTw1 : T - w + 1 ≠ 0 := by linarith
  rw [pragmaticInfo_def, Fintype.sum_bool, banditWinPosterior_true_eq,
    banditWinPosterior_false_eq hT, banditPrior_true_eq, banditPrior_false_eq hT]
  congr 2
  · congr 1
    field_simp [hT2, hT3, hw1]
  · congr 1
    field_simp [hT2, hT3, hTw1]

/-- **Closed-form pragmatic information of a loss on trial $T + 1$**:
$$D_\Delta(\boldsymbol{\pi}_0 \Vert \mathbf{q}) =
\frac{w + 1}{T + 3} \log_2 \left[\frac{T + 2}{T + 3}\right] +
\frac{T - w + 2}{T + 3} \log_2 \left[\frac{(T - w + 2)(T + 2)}{(T + 3)(T - w + 1)}\right].
$$ -/
theorem pragmaticInfo_banditLossPosterior {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) :
    pragmaticInfo (banditLossPosterior w T) (banditPrior w T) =
      (w + 1) / (T + 3) * Real.logb 2 ((T + 2) / (T + 3)) +
        (T - w + 2) / (T + 3) *
          Real.logb 2 (((T - w + 2) * (T + 2)) / ((T + 3) * (T - w + 1))) := by
  have hT : 0 ≤ T := hw.trans hwT
  have hT2 : T + 2 ≠ 0 := by linarith
  have hT3 : T + 3 ≠ 0 := by linarith
  have hw1 : w + 1 ≠ 0 := by linarith
  have hTw1 : T - w + 1 ≠ 0 := by linarith
  rw [pragmaticInfo_def, Fintype.sum_bool, banditLossPosterior_true_eq,
    banditLossPosterior_false_eq hT, banditPrior_true_eq, banditPrior_false_eq hT]
  congr 2
  · congr 1
    field_simp [hT2, hT3, hw1]
  · congr 1
    field_simp [hT2, hT3, hTw1]

/-- **Ensemble pragmatic information on trial $T + 1$**:
$\Phi_\Delta(\mathcal{M}_{T+1}; \Omega) =
\pi D_\Delta(\boldsymbol{\pi}_1 \Vert \mathbf{q}) +
(1 - \pi) D_\Delta(\boldsymbol{\pi}_0 \Vert \mathbf{q})$. -/
theorem ensemblePragmaticInfo_bandit (π w T : ℝ) :
    ensemblePragmaticInfo (banditMessageDist π) (banditPosterior w T) (banditPrior w T) =
      π * pragmaticInfo (banditWinPosterior w T) (banditPrior w T) +
        (1 - π) * pragmaticInfo (banditLossPosterior w T) (banditPrior w T) := by
  rw [ensemblePragmaticInfo_def, Fintype.sum_bool, banditMessageDist_true,
    banditMessageDist_false, banditPosterior_true, banditPosterior_false]

/-- **Expanded closed-form ensemble pragmatic information on trial $T + 1$**. -/
theorem ensemblePragmaticInfo_bandit_eq_closed_form {π w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) :
    ensemblePragmaticInfo (banditMessageDist π) (banditPosterior w T) (banditPrior w T) =
      π *
          ((w + 2) / (T + 3) * Real.logb 2 (((w + 2) * (T + 2)) / ((T + 3) * (w + 1))) +
            (T - w + 1) / (T + 3) * Real.logb 2 ((T + 2) / (T + 3))) +
        (1 - π) *
          ((w + 1) / (T + 3) * Real.logb 2 ((T + 2) / (T + 3)) +
            (T - w + 2) / (T + 3) *
              Real.logb 2 (((T - w + 2) * (T + 2)) / ((T + 3) * (T - w + 1)))) := by
  rw [ensemblePragmaticInfo_bandit, pragmaticInfo_banditWinPosterior hw hwT,
    pragmaticInfo_banditLossPosterior hw hwT]

/-- **Win–loss reflection duality**: replacing $w$ wins by $T - w$ losses exchanges the win
pragmatic information with the loss pragmatic information:
$D_\Delta(\boldsymbol{\pi}_1(T - w, T) \Vert \mathbf{q}(T - w, T)) =
D_\Delta(\boldsymbol{\pi}_0(w, T) \Vert \mathbf{q}(w, T))$. -/
theorem pragmaticInfo_banditWinPosterior_sub {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) :
    pragmaticInfo (banditWinPosterior (T - w) T) (banditPrior (T - w) T) =
      pragmaticInfo (banditLossPosterior w T) (banditPrior w T) := by
  rw [pragmaticInfo_banditWinPosterior (sub_nonneg.mpr hwT) (by linarith),
    pragmaticInfo_banditLossPosterior hw hwT]
  ring_nf

/-- **Loss–win reflection duality**: replacing $w$ wins by $T - w$ losses exchanges the loss
pragmatic information with the win pragmatic information:
$D_\Delta(\boldsymbol{\pi}_0(T - w, T) \Vert \mathbf{q}(T - w, T)) =
D_\Delta(\boldsymbol{\pi}_1(w, T) \Vert \mathbf{q}(w, T))$. -/
theorem pragmaticInfo_banditLossPosterior_sub {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) :
    pragmaticInfo (banditLossPosterior (T - w) T) (banditPrior (T - w) T) =
      pragmaticInfo (banditWinPosterior w T) (banditPrior w T) := by
  rw [pragmaticInfo_banditLossPosterior (sub_nonneg.mpr hwT) (by linarith),
    pragmaticInfo_banditWinPosterior hw hwT]
  ring_nf

/-- **Win–loss reflection symmetry of ensemble pragmatic information**: simultaneously reflecting
the payout probability $\pi \mapsto 1 - \pi$ and the win count $w \mapsto T - w$ leaves the
trial-$(T+1)$ ensemble pragmatic information invariant. -/
theorem ensemblePragmaticInfo_bandit_one_sub {π w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) :
    ensemblePragmaticInfo (banditMessageDist (1 - π)) (banditPosterior (T - w) T)
        (banditPrior (T - w) T) =
      ensemblePragmaticInfo (banditMessageDist π) (banditPosterior w T) (banditPrior w T) := by
  rw [ensemblePragmaticInfo_bandit, ensemblePragmaticInfo_bandit,
    pragmaticInfo_banditWinPosterior_sub hw hwT, pragmaticInfo_banditLossPosterior_sub hw hwT]
  ring

/-- **Symmetry around $\pi = 1/2$ along the expected trajectory $w = \pi T$**: along $w = \pi T$,
the trial-$(T+1)$ ensemble pragmatic information is invariant under $\pi \mapsto 1 - \pi$. -/
theorem ensemblePragmaticInfo_bandit_one_sub_mul {π T : ℝ}
    (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) (hT : 0 ≤ T) :
    ensemblePragmaticInfo (banditMessageDist (1 - π))
        (banditPosterior ((1 - π) * T) T) (banditPrior ((1 - π) * T) T) =
      ensemblePragmaticInfo (banditMessageDist π)
        (banditPosterior (π * T) T) (banditPrior (π * T) T) := by
  have hw : 0 ≤ π * T := mul_nonneg hπ₀ hT
  have hwT : π * T ≤ T := by nlinarith
  rw [show (1 - π) * T = T - π * T by ring]
  exact ensemblePragmaticInfo_bandit_one_sub hw hwT

/-- For $0 \le w \le T$, receiving a win on trial $T + 1$ conveys strictly positive pragmatic
information: $0 < D_\Delta(\boldsymbol{\pi}_1 \Vert \mathbf{q})$. -/
theorem pragmaticInfo_banditWinPosterior_pos {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) :
    0 < pragmaticInfo (banditWinPosterior w T) (banditPrior w T) := by
  rw [pragmaticInfo_pos_iff_ne (banditWinPosterior_nonneg hw hwT) (banditPrior_pos hw hwT)
    (sum_banditWinPosterior w T) (sum_banditPrior w T)]
  exact banditWinPosterior_ne_banditPrior hwT (hw.trans hwT)

/-- For $0 \le w \le T$, receiving a loss on trial $T + 1$ conveys strictly positive pragmatic
information: $0 < D_\Delta(\boldsymbol{\pi}_0 \Vert \mathbf{q})$. -/
theorem pragmaticInfo_banditLossPosterior_pos {w T : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T) :
    0 < pragmaticInfo (banditLossPosterior w T) (banditPrior w T) := by
  rw [pragmaticInfo_pos_iff_ne (banditLossPosterior_nonneg hw hwT) (banditPrior_pos hw hwT)
    (sum_banditLossPosterior w T) (sum_banditPrior w T)]
  exact banditLossPosterior_ne_banditPrior hw (hw.trans hwT)

/-- For $\pi \in [0, 1]$ and $0 \le w \le T$, the ensemble pragmatic information
$\Phi_\Delta(\mathcal{M}_{T+1}; \Omega)$ on trial $T + 1$ is strictly positive. -/
theorem ensemblePragmaticInfo_bandit_pos {π w T : ℝ} (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1)
    (hw : 0 ≤ w) (hwT : w ≤ T) :
    0 < ensemblePragmaticInfo (banditMessageDist π) (banditPosterior w T)
      (banditPrior w T) := by
  have hwin := pragmaticInfo_banditWinPosterior_pos hw hwT
  have hloss := pragmaticInfo_banditLossPosterior_pos hw hwT
  rw [ensemblePragmaticInfo_bandit]
  rcases hπ₀.eq_or_lt with rfl | hπ_pos
  · simp [hloss]
  · exact add_pos_of_pos_of_nonneg (mul_pos hπ_pos hwin)
      (mul_nonneg (sub_nonneg.mpr hπ₁) hloss.le)

end OneArmedBandit

end Papers.arxiv_2403_12324

end
