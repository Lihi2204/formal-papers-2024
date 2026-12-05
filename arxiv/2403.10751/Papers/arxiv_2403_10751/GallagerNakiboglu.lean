module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, Krishna Narayanan,
   Hyeji Kim, "LightCode: Light Analytical and Neural Codes for Channels with Feedback",
   arXiv:2403.10751 (v1), https://arxiv.org/abs/2403.10751v1, DOI:
   https://doi.org/10.1109/JSAC.2025.3531411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FeedbackChannel.GaussianFeedback
public import PaperLib.InformationTheory.FeedbackChannel.PamConstellation
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import Mathlib.MeasureTheory.Constructions.Pi

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gallager–Nakiboğlu Two-Phase Feedback Scheme

Formalization of the Gallager–Nakiboğlu (GN) two-phase feedback coding scheme and its error
probability analysis from Section III-B (Eqs. (9)–(12)) and Appendix C (Algorithm 4) of
Ankireddy, Narayanan, and Kim, *LightCode: Light Analytical and Neural Codes for Channels with
Feedback* (`arXiv:2403.10751v1`).

## Main declarations

- **Two-phase power allocations**:
  - Phase-1 `(D - 1)`-round power allocation `gnPhase1Round1Power`, `gnPhase1EliasPower`,
    budget conservation `gnPhase1_power_budget`, power offset `gnPhase1_power_diff`, and exact
    effective SNR identity `gnPhase1_effSnr_eq`.
  - Total `D`-round power allocation `gnTotalRound1Power`, `gnTotalEliasPower`, budget
    conservation `gnTotal_power_budget`, effective SNR identity `gnTotal_effSnr_eq`, strict
    dominance `gnPhase1_effSnr_lt_gnTotal_effSnr`, and budget overshoot
    `gnTotal_plus_roundD_power_gt`.
- **Elias noise-refinement trajectory and Phase-1 Gaussian pushforward**:
  - Recursive LMMSE residual `eliasResidual`, LMMSE noise estimate `eliasNoiseEst`,
    alternating-sign error relation `sub_eliasNoiseEst_eq`, Round-0 transmission `gnRound0Tx` and
    channel observation `gnRound0Rx`, and Phase-1 symbol estimate `gnPhase1Estimate`.
  - Exact Gaussian pushforward `gnPhase1Estimate_map_pi` showing that pushing the `(D - 1)`-fold
    standard normal product measure forward through `gnPhase1Estimate P₁ P₂ D m` yields
    $\mathcal{N}(\Theta_m, (P_1 (1 + P_2)^{D - 2})^{-1})$ for all $P_1 > 0$ and $P_2 \ge 0$.
  - Exact Phase-1 nearest-neighbor $2^K$-PAM symbol error probability `gnPhase1ErrProb`,
    `gnPhase1_error_prob_eq`, and strict improvement `gnPhase1_totalAlloc_error_prob_lt` under the
    $D$-round power allocation.
- **Phase-2 ternary MAP error probability and threshold comparison**:
  - Ternary MAP threshold `gnThreshold` and true Phase-2 MAP error probability `gnMapErrProb`
    with exact Gaussian-tail formula `gnMapErrProb_eq` and `gnMapErrProb_eq_of_le_two_thirds`.
  - General strict underestimation `ternaryMapErrProb_inv_arg_lt` (replacing `1 / √p` by `1 / p`),
    expression `printedGnErrProb`, strict underestimation `printedGnErrProb_lt_gnMapErrProb`, and
    concrete rate-`3/9` (`K = 3, D = 9, S = 1`) witness `printedGnErrProb_lt_gnMapErrProb_rate_3_9`.
  - General forward noise variance LMMSE gain and posterior variance identities
    `gnEliasLmmseGain_general`, `gnEliasLmmsePostVar_general`,
    `gnEliasLmmseGain_general_ne_printed`, and un-alternated noise accumulation counterexample
    `alg3_unalternated_sum_ne_eliasNoiseEst` (for Appendix C, Algorithm 4).

## Source correspondence

- Section III-B (`analytical.tex`, line 202, Round-1 Eq. (9), & Phase-1 Eq. (10)):
  `gnPhase1Round1Power`, `gnPhase1EliasPower`, `gnPhase1_power_budget`, `gnPhase1_power_diff`,
  `gnPhase1_effSnr_eq`, `gnTotalRound1Power`, `gnTotalEliasPower`, `gnTotal_power_budget`,
  `gnTotal_effSnr_eq`, `gnPhase1_effSnr_lt_gnTotal_effSnr`, `gnTotal_plus_roundD_power_gt`.
- Appendix C (`appendix.tex`, Algorithm 4 `\label{alg:GN}`, lines 71–103) & Section III-B
  (Eqs. (9)–(10)): `eliasResidual`, `eliasNoiseEst`, `sub_eliasNoiseEst_eq`, `gnRound0Tx`,
  `gnRound0Rx`, `gnPhase1NoiseEst`, `gnPhase1Estimate`, `gnPhase1Estimate_map_pi`,
  `gnPhase1ErrProb`, `gnPhase1_error_prob_eq`, `gnPhase1_totalAlloc_error_prob_lt`.
- Section III-B (`analytical.tex`, Phase-2 Eq. (11) & threshold Eq. (12)) & Appendix C
  (`appendix.tex`, Algorithm 4, lines 86, 88, 98, 100): `gnThreshold`, `gnMapErrProb`,
  `printedGnErrProb`, `gnMapErrProb_eq`, `gnMapErrProb_eq_of_le_two_thirds`,
  `ternaryMapErrProb_inv_arg_lt`, `printedGnErrProb_lt_gnMapErrProb`,
  `printedGnErrProb_lt_gnMapErrProb_rate_3_9`, `gnEliasLmmseGain_general`,
  `gnEliasLmmsePostVar_general`, `gnEliasLmmseGain_general_ne_printed`,
  `alg3_unalternated_sum_ne_eliasNoiseEst`.

## Formalization Notes

1. **Phase-1 power split vs. $D$-round power split (`analytical.tex`, line 202 vs. Eq. (10))**:
   Line 202 writes $P_1 + (D - 1)P_2 = D P$ with $P_1 = P_2 + 1$ (`gnTotalRound1Power`,
   `gnTotalEliasPower`), which allocates the entire $D$-round budget $D S$ to Phase 1 and yields
   Phase-1 effective SNR $(1 + S - 1/D)^{D - 1}$ (`gnTotal_effSnr_eq`), whereas Eq. (10) uses the
   $(D - 1)$-round Phase-1 budget $P_1 + (D - 2)P_2 = (D - 1)S$ (`gnPhase1Round1Power`,
   `gnPhase1EliasPower`) with effective SNR $(1 + S - 1/(D - 1))^{D - 1}$ (`gnPhase1_effSnr_eq`),
   leaving average power $S$ for the Phase-2 discrete-symbol round.
2. **Phase-2 MAP error formula (`analytical.tex`, Eq. (11))**:
   Eq. (11) prints $\left(\frac{1}{p_{GN1}} - \gamma\right)\sqrt{S}$ (`printedGnErrProb`) in place
   of $\left(\frac{1}{\sqrt{p_{GN1}}} - \gamma\right)\sqrt{S}$ (`gnMapErrProb_eq`), strictly
   underestimating the ternary MAP error probability whenever $0 < p_{GN1} < 1$ and $\gamma > 0$
   (`ternaryMapErrProb_inv_arg_lt`, `printedGnErrProb_lt_gnMapErrProb`).
3. **Algorithm 4 LMMSE denominator and estimate accumulation (`appendix.tex`, Algorithm 4, lines
   86, 88, 98, 100)**:
   Lines 86 and 98 write the LMMSE denominator as $1 + P_2$ rather than $P_2 + \sigma_{ff}^2$
   when $\sigma_{ff}^2 \neq 1$ (`gnEliasLmmseGain_general_ne_printed`), and lines 88 and 100 write
   $\hat{X}_1 = X_1 - \sum_{j=2}^i \mathbb{E}[U_j \mid Y_j]$ instead of subtracting the
   alternating-sign sum $\sum_{j=2}^i (-1)^j \mathbb{E}[U_j \mid Y_j]$ from $Y_1$
   (`sub_eliasNoiseEst_eq`, `alg3_unalternated_sum_ne_eliasNoiseEst`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2403_10751

/-! ### Two-phase power allocations -/

/-- Round-0 transmit power $P_1 = S + 1 - \frac{1}{D - 1}$ for the $(D - 1)$-round Phase 1 of
the Gallager–Nakiboğlu scheme at average SNR $S$. -/
noncomputable def gnPhase1Round1Power (S : ℝ) (D : ℕ) : ℝ :=
  S + 1 - 1 / ((D : ℝ) - 1)

/-- Definitional unfolding of `gnPhase1Round1Power`. -/
theorem gnPhase1Round1Power_def (S : ℝ) (D : ℕ) :
    gnPhase1Round1Power S D = S + 1 - 1 / ((D : ℝ) - 1) := rfl

/-- Per-round Elias noise-refinement power $P_2 = S - \frac{1}{D - 1}$ for rounds $1$ through
$D - 2$ in Phase 1 of the Gallager–Nakiboğlu scheme at average SNR $S$. -/
noncomputable def gnPhase1EliasPower (S : ℝ) (D : ℕ) : ℝ :=
  S - 1 / ((D : ℝ) - 1)

/-- Definitional unfolding of `gnPhase1EliasPower`. -/
theorem gnPhase1EliasPower_def (S : ℝ) (D : ℕ) :
    gnPhase1EliasPower S D = S - 1 / ((D : ℝ) - 1) := rfl

/-- The Phase-1 Round-0 power exceeds the Elias per-round power by $1$: $P_1 = P_2 + 1$. -/
theorem gnPhase1_power_diff (S : ℝ) (D : ℕ) :
    gnPhase1Round1Power S D = gnPhase1EliasPower S D + 1 := by
  rw [gnPhase1Round1Power_def, gnPhase1EliasPower_def]
  ring

/-- Total power conservation $P_1 + (D - 2) P_2 = (D - 1) S$ across the $D - 1$ rounds of
Phase 1 for $D \ge 2$. -/
theorem gnPhase1_power_budget (S : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    gnPhase1Round1Power S D + ((D : ℝ) - 2) * gnPhase1EliasPower S D = ((D : ℝ) - 1) * S := by
  rw [gnPhase1Round1Power_def, gnPhase1EliasPower_def]
  have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hden : (D : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Natural-cast form of `gnPhase1_power_budget` for $D \ge 2$. -/
theorem gnPhase1_power_budget_nat (S : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    gnPhase1Round1Power S D + ((D - 2 : ℕ) : ℝ) * gnPhase1EliasPower S D =
      ((D - 1 : ℕ) : ℝ) * S := by
  rw [Nat.cast_sub hD, Nat.cast_sub (by omega : 1 ≤ D)]
  push_cast
  exact gnPhase1_power_budget S hD

/-- Strict positivity of `gnPhase1EliasPower S D` when $S > \frac{1}{D - 1}$. -/
theorem gnPhase1EliasPower_pos {S : ℝ} (D : ℕ) (hS : 1 / ((D : ℝ) - 1) < S) :
    0 < gnPhase1EliasPower S D := by
  rw [gnPhase1EliasPower_def]
  exact sub_pos.mpr hS

/-- Strict positivity of `gnPhase1Round1Power S D` when $S > \frac{1}{D - 1}$. -/
theorem gnPhase1Round1Power_pos {S : ℝ} (D : ℕ) (hS : 1 / ((D : ℝ) - 1) < S) :
    0 < gnPhase1Round1Power S D := by
  rw [gnPhase1_power_diff]
  linarith [gnPhase1EliasPower_pos D hS]

/-- Exact Phase-1 effective SNR identity
$P_1 (1 + P_2)^{D - 2} = \left(1 + S - \frac{1}{D - 1}\right)^{D - 1}$ for $D \ge 2$. -/
theorem gnPhase1_effSnr_eq (S : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    gnPhase1Round1Power S D * (1 + gnPhase1EliasPower S D) ^ (D - 2) =
      (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) := by
  rw [gnPhase1Round1Power_def, gnPhase1EliasPower_def]
  have h1 : S + 1 - 1 / ((D : ℝ) - 1) = 1 + S - 1 / ((D : ℝ) - 1) := by ring
  have h2 : 1 + (S - 1 / ((D : ℝ) - 1)) = 1 + S - 1 / ((D : ℝ) - 1) := by ring
  have hexp : D - 1 = (D - 2) + 1 := by omega
  rw [h1, h2, hexp, pow_succ']

/-- Round-0 transmit power $P_1 = S + 1 - \frac{1}{D}$ under the $D$-round budget split
$P_1 + (D - 1) P_2 = D S$, $P_1 = P_2 + 1$. -/
noncomputable def gnTotalRound1Power (S : ℝ) (D : ℕ) : ℝ :=
  S + 1 - 1 / (D : ℝ)

/-- Definitional unfolding of `gnTotalRound1Power`. -/
theorem gnTotalRound1Power_def (S : ℝ) (D : ℕ) :
    gnTotalRound1Power S D = S + 1 - 1 / (D : ℝ) := rfl

/-- Per-round Elias power $P_2 = S - \frac{1}{D}$ under the $D$-round budget split
$P_1 + (D - 1) P_2 = D S$, $P_1 = P_2 + 1$. -/
noncomputable def gnTotalEliasPower (S : ℝ) (D : ℕ) : ℝ :=
  S - 1 / (D : ℝ)

/-- Definitional unfolding of `gnTotalEliasPower`. -/
theorem gnTotalEliasPower_def (S : ℝ) (D : ℕ) :
    gnTotalEliasPower S D = S - 1 / (D : ℝ) := rfl

/-- The $D$-round Round-0 power exceeds the Elias per-round power by $1$: $P_1 = P_2 + 1$. -/
theorem gnTotal_power_diff (S : ℝ) (D : ℕ) :
    gnTotalRound1Power S D = gnTotalEliasPower S D + 1 := by
  rw [gnTotalRound1Power_def, gnTotalEliasPower_def]
  ring

/-- Total power conservation $P_1 + (D - 1) P_2 = D S$ across $D \ge 1$ rounds for the
$D$-round power split. -/
theorem gnTotal_power_budget (S : ℝ) {D : ℕ} (hD : 1 ≤ D) :
    gnTotalRound1Power S D + ((D : ℝ) - 1) * gnTotalEliasPower S D = (D : ℝ) * S := by
  rw [gnTotalRound1Power_def, gnTotalEliasPower_def]
  have hD_real : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hden : (D : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- Natural-cast form of `gnTotal_power_budget` for $D \ge 1$. -/
theorem gnTotal_power_budget_nat (S : ℝ) {D : ℕ} (hD : 1 ≤ D) :
    gnTotalRound1Power S D + ((D - 1 : ℕ) : ℝ) * gnTotalEliasPower S D = (D : ℝ) * S := by
  rw [Nat.cast_sub hD, Nat.cast_one]
  exact gnTotal_power_budget S hD

/-- Strict positivity of `gnTotalEliasPower S D` when $D \ge 2$ and $S > \frac{1}{D - 1}$. -/
theorem gnTotalEliasPower_pos {S : ℝ} {D : ℕ} (hD : 2 ≤ D) (hS : 1 / ((D : ℝ) - 1) < S) :
    0 < gnTotalEliasPower S D := by
  rw [gnTotalEliasPower_def]
  have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  have hinv_lt : 1 / (D : ℝ) < 1 / ((D : ℝ) - 1) :=
    one_div_lt_one_div_of_lt hDm1_pos (by linarith)
  linarith

/-- Strict positivity of `gnTotalRound1Power S D` when $D \ge 2$ and $S > \frac{1}{D - 1}$. -/
theorem gnTotalRound1Power_pos {S : ℝ} {D : ℕ} (hD : 2 ≤ D) (hS : 1 / ((D : ℝ) - 1) < S) :
    0 < gnTotalRound1Power S D := by
  rw [gnTotal_power_diff]
  linarith [gnTotalEliasPower_pos hD hS]

/-- Exact Phase-1 effective SNR identity
$P_1 (1 + P_2)^{D - 2} = \left(1 + S - \frac{1}{D}\right)^{D - 1}$ for $D \ge 2$ under the
$D$-round power allocation. -/
theorem gnTotal_effSnr_eq (S : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    gnTotalRound1Power S D * (1 + gnTotalEliasPower S D) ^ (D - 2) =
      (1 + S - 1 / (D : ℝ)) ^ (D - 1) := by
  rw [gnTotalRound1Power_def, gnTotalEliasPower_def]
  have h1 : S + 1 - 1 / (D : ℝ) = 1 + S - 1 / (D : ℝ) := by ring
  have h2 : 1 + (S - 1 / (D : ℝ)) = 1 + S - 1 / (D : ℝ) := by ring
  have hexp : D - 1 = (D - 2) + 1 := by omega
  rw [h1, h2, hexp, pow_succ']

/-- For $D \ge 2$ and $S > \frac{1}{D - 1}$, the $(D - 1)$-round Phase-1 power split yields a
strictly smaller Phase-1 effective SNR than the $D$-round power split. -/
theorem gnPhase1_effSnr_lt_gnTotal_effSnr {S : ℝ} {D : ℕ} (hD : 2 ≤ D)
    (hS : 1 / ((D : ℝ) - 1) < S) :
    gnPhase1Round1Power S D * (1 + gnPhase1EliasPower S D) ^ (D - 2) <
      gnTotalRound1Power S D * (1 + gnTotalEliasPower S D) ^ (D - 2) := by
  rw [gnPhase1_effSnr_eq S hD, gnTotal_effSnr_eq S hD]
  have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  have hinv_lt : 1 / (D : ℝ) < 1 / ((D : ℝ) - 1) :=
    one_div_lt_one_div_of_lt hDm1_pos (by linarith)
  have hbase_lt : 1 + S - 1 / ((D : ℝ) - 1) < 1 + S - 1 / (D : ℝ) := by linarith
  have hbase_nonneg : 0 ≤ 1 + S - 1 / ((D : ℝ) - 1) := by linarith
  exact pow_lt_pow_left₀ hbase_lt hbase_nonneg (by omega)

/-! ### Elias noise-refinement trajectory and Phase-1 Gaussian pushforward -/

/-- Recursive residual error symbol after `r` Elias LMMSE noise-refinement rounds on noise
trajectory `ω : Fin (r + 1) → ℝ` with per-round Elias power `P₂` and unit forward noise
variance. -/
noncomputable def eliasResidual (P₂ : ℝ) : (r : ℕ) → (Fin (r + 1) → ℝ) → ℝ
  | 0, ω => ω 0
  | r + 1, ω =>
    let v := InformationTheory.linearFeedbackVarLMMSE P₂ r
    let uPrev := eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc)
    let y := √(P₂ / v) * uPrev + ω (Fin.last (r + 1))
    InformationTheory.awgnLmmseGain (P₂ / v) v 1 * y - uPrev

/-- Base case of `eliasResidual` at `0` Elias rounds. -/
@[simp]
theorem eliasResidual_zero (P₂ : ℝ) (ω : Fin 1 → ℝ) :
    eliasResidual P₂ 0 ω = ω 0 := rfl

/-- Recursive step of `eliasResidual` at `r + 1` Elias rounds. -/
theorem eliasResidual_succ (P₂ : ℝ) (r : ℕ) (ω : Fin (r + 2) → ℝ) :
    eliasResidual P₂ (r + 1) ω =
      InformationTheory.awgnLmmseGain
          (P₂ / InformationTheory.linearFeedbackVarLMMSE P₂ r)
          (InformationTheory.linearFeedbackVarLMMSE P₂ r) 1 *
        (√(P₂ / InformationTheory.linearFeedbackVarLMMSE P₂ r) *
          eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc) +
          ω (Fin.last (r + 1))) -
      eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc) := rfl

/-- Measurability of `eliasResidual P₂ r` for every `r : ℕ`. -/
@[fun_prop]
theorem measurable_eliasResidual (P₂ : ℝ) (r : ℕ) :
    Measurable (eliasResidual P₂ r) := by
  induction r with
  | zero =>
    exact measurable_pi_apply (0 : Fin (0 + 1))
  | succ r ih =>
    have hfun : eliasResidual P₂ (r + 1) = fun ω : Fin (r + 2) → ℝ ↦
        InformationTheory.awgnLmmseGain
            (P₂ / InformationTheory.linearFeedbackVarLMMSE P₂ r)
            (InformationTheory.linearFeedbackVarLMMSE P₂ r) 1 *
          (√(P₂ / InformationTheory.linearFeedbackVarLMMSE P₂ r) *
            eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc) +
            ω (Fin.last (r + 1))) -
        eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc) :=
      funext (eliasResidual_succ P₂ r)
    rw [hfun]
    have hprefix : Measurable (fun ω : Fin (r + 2) → ℝ ↦ fun i : Fin (r + 1) ↦ ω i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hprev : Measurable
        (fun ω : Fin (r + 2) → ℝ ↦ eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc)) :=
      ih.comp hprefix
    have hlast : Measurable (fun ω : Fin (r + 2) → ℝ ↦ ω (Fin.last (r + 1))) :=
      measurable_pi_apply (Fin.last (r + 1))
    exact (((hprev.const_mul _).add hlast).const_mul _).sub hprev

/-- Receiver LMMSE estimate of the initial Round-0 channel noise `ω 0` after `r` Elias
refinement rounds on `ω : Fin (r + 1) → ℝ` with per-round power `P₂` and unit forward noise
variance. -/
noncomputable def eliasNoiseEst (P₂ : ℝ) : (r : ℕ) → (Fin (r + 1) → ℝ) → ℝ
  | 0, _ => 0
  | r + 1, ω =>
    let ωPrefix : Fin (r + 1) → ℝ := fun i ↦ ω i.castSucc
    let v := InformationTheory.linearFeedbackVarLMMSE P₂ r
    let uPrev := eliasResidual P₂ r ωPrefix
    let y := √(P₂ / v) * uPrev + ω (Fin.last (r + 1))
    eliasNoiseEst P₂ r ωPrefix +
      (-1 : ℝ) ^ r * (InformationTheory.awgnLmmseGain (P₂ / v) v 1 * y)

/-- Base case of `eliasNoiseEst` at `0` Elias rounds. -/
@[simp]
theorem eliasNoiseEst_zero (P₂ : ℝ) (ω : Fin 1 → ℝ) :
    eliasNoiseEst P₂ 0 ω = 0 := rfl

/-- Recursive step of `eliasNoiseEst` at `r + 1` Elias rounds. -/
theorem eliasNoiseEst_succ (P₂ : ℝ) (r : ℕ) (ω : Fin (r + 2) → ℝ) :
    eliasNoiseEst P₂ (r + 1) ω =
      eliasNoiseEst P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc) +
        (-1 : ℝ) ^ r *
          (InformationTheory.awgnLmmseGain
              (P₂ / InformationTheory.linearFeedbackVarLMMSE P₂ r)
              (InformationTheory.linearFeedbackVarLMMSE P₂ r) 1 *
            (√(P₂ / InformationTheory.linearFeedbackVarLMMSE P₂ r) *
              eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc) +
              ω (Fin.last (r + 1)))) := rfl

/-- Measurability of `eliasNoiseEst P₂ r` for every `r : ℕ`. -/
@[fun_prop]
theorem measurable_eliasNoiseEst (P₂ : ℝ) (r : ℕ) :
    Measurable (eliasNoiseEst P₂ r) := by
  induction r with
  | zero =>
    exact measurable_const
  | succ r ih =>
    have hfun : eliasNoiseEst P₂ (r + 1) = fun ω : Fin (r + 2) → ℝ ↦
        eliasNoiseEst P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc) +
          (-1 : ℝ) ^ r *
            (InformationTheory.awgnLmmseGain
                (P₂ / InformationTheory.linearFeedbackVarLMMSE P₂ r)
                (InformationTheory.linearFeedbackVarLMMSE P₂ r) 1 *
              (√(P₂ / InformationTheory.linearFeedbackVarLMMSE P₂ r) *
                eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc) +
                ω (Fin.last (r + 1)))) :=
      funext (eliasNoiseEst_succ P₂ r)
    rw [hfun]
    have hprefix : Measurable (fun ω : Fin (r + 2) → ℝ ↦ fun i : Fin (r + 1) ↦ ω i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hest : Measurable
        (fun ω : Fin (r + 2) → ℝ ↦ eliasNoiseEst P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc)) :=
      ih.comp hprefix
    have hprev : Measurable
        (fun ω : Fin (r + 2) → ℝ ↦ eliasResidual P₂ r (fun i : Fin (r + 1) ↦ ω i.castSucc)) :=
      (measurable_eliasResidual P₂ r).comp hprefix
    have hlast : Measurable (fun ω : Fin (r + 2) → ℝ ↦ ω (Fin.last (r + 1))) :=
      measurable_pi_apply (Fin.last (r + 1))
    exact hest.add ((((hprev.const_mul _).add hlast).const_mul _).const_mul _)

/-- Exact algebraic relation between the initial noise estimation error `ω 0 - eliasNoiseEst P₂ r ω`
and the `r`-th Elias residual symbol `eliasResidual P₂ r ω`. -/
theorem sub_eliasNoiseEst_eq (P₂ : ℝ) (r : ℕ) (ω : Fin (r + 1) → ℝ) :
    ω 0 - eliasNoiseEst P₂ r ω = (-1 : ℝ) ^ r * eliasResidual P₂ r ω := by
  induction r with
  | zero =>
    simp [eliasNoiseEst_zero, eliasResidual_zero]
  | succ r ih =>
    let ωPrefix : Fin (r + 1) → ℝ := fun i ↦ ω i.castSucc
    have h0 : ω 0 = ωPrefix 0 := rfl
    have ihPrefix := ih ωPrefix
    rw [eliasNoiseEst_succ, eliasResidual_succ, h0]
    change ωPrefix 0 - (eliasNoiseEst P₂ r ωPrefix + (-1 : ℝ) ^ r * _) =
      (-1 : ℝ) ^ (r + 1) * (_ - eliasResidual P₂ r ωPrefix)
    rw [pow_succ]
    linear_combination ihPrefix

/-- Round-0 transmitted signal `√P₁ * pamBinaryPoint K m` in the Gallager–Nakiboğlu scheme. -/
noncomputable def gnRound0Tx {K : ℕ} (P₁ : ℝ) (m : Fin (2 ^ K)) : ℝ :=
  √P₁ * InformationTheory.pamBinaryPoint K m

/-- Definitional unfolding of `gnRound0Tx`. -/
theorem gnRound0Tx_def {K : ℕ} (P₁ : ℝ) (m : Fin (2 ^ K)) :
    gnRound0Tx P₁ m = √P₁ * InformationTheory.pamBinaryPoint K m := rfl

/-- Round-0 received channel symbol `√P₁ * pamBinaryPoint K m + ω₀` over the unit-variance AWGN
channel. -/
noncomputable def gnRound0Rx {K : ℕ} (P₁ : ℝ) (m : Fin (2 ^ K)) (ω₀ : ℝ) : ℝ :=
  gnRound0Tx P₁ m + ω₀

/-- Definitional unfolding of `gnRound0Rx`. -/
theorem gnRound0Rx_def {K : ℕ} (P₁ : ℝ) (m : Fin (2 ^ K)) (ω₀ : ℝ) :
    gnRound0Rx P₁ m ω₀ = gnRound0Tx P₁ m + ω₀ := rfl

/-- Receiver LMMSE estimate of the Round-0 channel noise after `D - 2` Elias rounds on the
`(D - 1)`-round noise trajectory `ω : Fin (D - 1) → ℝ`. -/
noncomputable def gnPhase1NoiseEst (P₂ : ℝ) (D : ℕ) (ω : Fin (D - 1) → ℝ) : ℝ :=
  if hD : 2 ≤ D then
    eliasNoiseEst P₂ (D - 2) (fun i : Fin ((D - 2) + 1) ↦ ω ⟨i.1, by omega⟩)
  else 0

/-- Definitional unfolding of `gnPhase1NoiseEst`. -/
theorem gnPhase1NoiseEst_def (P₂ : ℝ) (D : ℕ) (ω : Fin (D - 1) → ℝ) :
    gnPhase1NoiseEst P₂ D ω =
      if hD : 2 ≤ D then
        eliasNoiseEst P₂ (D - 2) (fun i : Fin ((D - 2) + 1) ↦ ω ⟨i.1, by omega⟩)
      else 0 := rfl

/-- Evaluation of `gnPhase1NoiseEst` for `D ≥ 2`. -/
theorem gnPhase1NoiseEst_of_le (P₂ : ℝ) {D : ℕ} (hD : 2 ≤ D) (ω : Fin (D - 1) → ℝ) :
    gnPhase1NoiseEst P₂ D ω =
      eliasNoiseEst P₂ (D - 2) (fun i : Fin ((D - 2) + 1) ↦ ω ⟨i.1, by omega⟩) :=
  dite_eq_left hD

/-- Receiver Phase-1 estimate `(Y₀ - N̂₀) / √P₁` of the transmitted $2^K$-PAM symbol after
`D - 1` rounds (`1` uncoded PAM round followed by `D - 2` Elias noise-refinement rounds). -/
noncomputable def gnPhase1Estimate {K : ℕ} (P₁ P₂ : ℝ) (D : ℕ) (m : Fin (2 ^ K))
    (ω : Fin (D - 1) → ℝ) : ℝ :=
  if hD : 2 ≤ D then
    (gnRound0Rx P₁ m (ω ⟨0, by omega⟩) - gnPhase1NoiseEst P₂ D ω) / √P₁
  else 0

/-- Definitional unfolding of `gnPhase1Estimate`. -/
theorem gnPhase1Estimate_def {K : ℕ} (P₁ P₂ : ℝ) (D : ℕ) (m : Fin (2 ^ K))
    (ω : Fin (D - 1) → ℝ) :
    gnPhase1Estimate P₁ P₂ D m ω =
      if hD : 2 ≤ D then
        (gnRound0Rx P₁ m (ω ⟨0, by omega⟩) - gnPhase1NoiseEst P₂ D ω) / √P₁
      else 0 := rfl

/-- Evaluation of `gnPhase1Estimate` for `D ≥ 2`. -/
theorem gnPhase1Estimate_of_le {K : ℕ} (P₁ P₂ : ℝ) {D : ℕ} (hD : 2 ≤ D)
    (m : Fin (2 ^ K)) (ω : Fin (D - 1) → ℝ) :
    gnPhase1Estimate P₁ P₂ D m ω =
      (gnRound0Rx P₁ m (ω ⟨0, by omega⟩) -
        eliasNoiseEst P₂ (D - 2) (fun i : Fin ((D - 2) + 1) ↦ ω ⟨i.1, by omega⟩)) / √P₁ := by
  rw [gnPhase1Estimate_def, dite_eq_left hD, gnPhase1NoiseEst_of_le P₂ hD]

/-- Measurability of `gnPhase1Estimate P₁ P₂ D m` for all `D : ℕ` and `m : Fin (2 ^ K)`. -/
@[fun_prop]
theorem measurable_gnPhase1Estimate {K : ℕ} (P₁ P₂ : ℝ) (D : ℕ) (m : Fin (2 ^ K)) :
    Measurable (gnPhase1Estimate P₁ P₂ D m) := by
  by_cases hD : 2 ≤ D
  · have hfun : gnPhase1Estimate P₁ P₂ D m = fun ω : Fin (D - 1) → ℝ ↦
        (gnRound0Rx P₁ m (ω ⟨0, by omega⟩) -
          eliasNoiseEst P₂ (D - 2) (fun i : Fin ((D - 2) + 1) ↦ ω ⟨i.1, by omega⟩)) / √P₁ :=
      funext (gnPhase1Estimate_of_le P₁ P₂ hD m)
    rw [hfun]
    have hproj : Measurable
        (fun ω : Fin (D - 1) → ℝ ↦ fun i : Fin ((D - 2) + 1) ↦ ω ⟨i.1, by omega⟩) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (D - 1))
    have h0 : Measurable (fun ω : Fin (D - 1) → ℝ ↦ gnRound0Rx P₁ m (ω ⟨0, by omega⟩)) :=
      (measurable_pi_apply (⟨0, by omega⟩ : Fin (D - 1))).const_add _
    exact (h0.sub ((measurable_eliasNoiseEst P₂ (D - 2)).comp hproj)).div_const _
  · have hfun : gnPhase1Estimate P₁ P₂ D m = fun _ : Fin (D - 1) → ℝ ↦ 0 := by
      ext ω
      exact dite_eq_right hD
    rw [hfun]
    exact measurable_const

private lemma linearFeedbackVarLMMSE_pos {P₂ : ℝ} (hP₂ : 0 ≤ P₂) (r : ℕ) :
    0 < InformationTheory.linearFeedbackVarLMMSE P₂ r := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [InformationTheory.linearFeedbackVarLMMSE_succ]
    exact div_pos ih (by linarith)

private lemma map_eliasResidual {P₂ : ℝ} (hP₂ : 0 ≤ P₂) (r : ℕ) :
    (Measure.pi (fun _ : Fin (r + 1) ↦ gaussianReal 0 1)).map (eliasResidual P₂ r) =
      gaussianReal 0
        ⟨InformationTheory.linearFeedbackVarLMMSE P₂ r,
          (linearFeedbackVarLMMSE_pos hP₂ r).le⟩ := by
  induction r with
  | zero =>
    have heval := (measurePreserving_eval
      (fun _ : Fin (0 + 1) ↦ gaussianReal 0 1) (0 : Fin (0 + 1))).map_eq
    have hfun : eliasResidual P₂ 0 = fun ω : Fin (0 + 1) → ℝ ↦ ω 0 := rfl
    rw [hfun, heval]
    congr 1
  | succ r ih =>
    let μ : Fin (r + 2) → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let μPrefix : Fin (r + 1) → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let v : ℝ := InformationTheory.linearFeedbackVarLMMSE P₂ r
    have hv_pos : 0 < v := linearFeedbackVarLMMSE_pos hP₂ r
    let vNext : ℝ := InformationTheory.linearFeedbackVarLMMSE P₂ (r + 1)
    have hvNext_pos : 0 < vNext := linearFeedbackVarLMMSE_pos hP₂ (r + 1)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) ↦ ℝ) (Fin.last (r + 1))).symm
    have hmp : (Measure.pi μ).map (eliasResidual P₂ (r + 1)) =
        ((gaussianReal 0 1).prod (Measure.pi μPrefix)).map
          (fun p : ℝ × (Fin (r + 1) → ℝ) ↦ eliasResidual P₂ (r + 1) (e p)) := by
      have hpres := (measurePreserving_piFinSuccAbove μ (Fin.last (r + 1))).symm.map_eq
      change (Measure.pi μ).map (eliasResidual P₂ (r + 1)) = _
      rw [← hpres, Measure.map_map (measurable_eliasResidual P₂ (r + 1)) e.measurable]
      rfl
    have he_apply : ∀ p : ℝ × (Fin (r + 1) → ℝ),
        eliasResidual P₂ (r + 1) (e p) =
          InformationTheory.awgnLmmseGain (P₂ / v) v 1 *
            (√(P₂ / v) * eliasResidual P₂ r p.2 + p.1) - eliasResidual P₂ r p.2 := by
      intro p
      have hlast : e p (Fin.last (r + 1)) = p.1 :=
        @Fin.insertNth_apply_same (r + 1) (fun _ ↦ ℝ) (Fin.last (r + 1)) p.1 p.2
      have hcast : (fun i : Fin (r + 1) ↦ e p i.castSucc) = p.2 := by
        ext i
        have hsucc : (Fin.last (r + 1)).succAbove i = i.castSucc :=
          congrFun Fin.succAbove_last i
        rw [← hsucc]
        exact @Fin.insertNth_apply_succAbove (r + 1) (fun _ ↦ ℝ) (Fin.last (r + 1)) p.1 p.2 i
      rw [eliasResidual_succ, hlast, hcast]
    let step : ℝ × ℝ → ℝ := fun q ↦
      InformationTheory.awgnLmmseGain (P₂ / v) v 1 * (√(P₂ / v) * q.1 + q.2) - q.1
    have hstep_meas : Measurable step := by fun_prop
    have hcomp : (fun p : ℝ × (Fin (r + 1) → ℝ) ↦ eliasResidual P₂ (r + 1) (e p)) =
        step ∘ ((Prod.map (eliasResidual P₂ r) id) ∘ Prod.swap) := by
      ext p
      simp [step, he_apply]
    have hswap : (((gaussianReal 0 1).prod (Measure.pi μPrefix)).map Prod.swap) =
        (Measure.pi μPrefix).prod (gaussianReal 0 1) :=
      Measure.prod_swap
    have hprod_map : ((Measure.pi μPrefix).prod (gaussianReal 0 1)).map
        (Prod.map (eliasResidual P₂ r) id) =
        (gaussianReal 0 ⟨v, hv_pos.le⟩).prod (gaussianReal 0 1) := by
      rw [← Measure.map_prod_map (Measure.pi μPrefix) (gaussianReal 0 1)
        (measurable_eliasResidual P₂ r) measurable_id, ih, Measure.map_id]
    rw [hmp, hcomp, ← Measure.map_map hstep_meas
      (((measurable_eliasResidual P₂ r).prodMap measurable_id).comp measurable_swap),
      ← Measure.map_map ((measurable_eliasResidual P₂ r).prodMap measurable_id) measurable_swap,
      hswap, hprod_map]
    rcases eq_or_lt_of_le hP₂ with rfl | hP₂_pos
    · have hstep0 : step = (fun x : ℝ ↦ 0 + (-1 : ℝ) * x) ∘ Prod.fst := by
        ext q
        simp [step, InformationTheory.awgnLmmseGain_def]
      have haff0 := TauCeti.Probability.gaussianReal_map_const_add_const_mul
        (0 : ℝ) (⟨v, hv_pos.le⟩ : ℝ≥0) (0 : ℝ) (-1 : ℝ)
      rw [hstep0, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, haff0]
      congr 1
      · ring
      · apply NNReal.coe_injective
        change (-1 : ℝ) ^ 2 * v = InformationTheory.linearFeedbackVarLMMSE 0 (r + 1)
        rw [InformationTheory.linearFeedbackVarLMMSE_succ]
        ring
    · have hPeff_pos : 0 < P₂ / v := div_pos hP₂_pos hv_pos
      have hlmmse := InformationTheory.gaussianReal_lmmse_residual hPeff_pos hv_pos zero_lt_one
      have h1 : (⟨1, zero_lt_one.le⟩ : ℝ≥0) = 1 := rfl
      rw [h1] at hlmmse
      refine hlmmse.trans ?_
      congr 1
      apply NNReal.coe_injective
      change InformationTheory.awgnLmmsePostVar (P₂ / v) v 1 = vNext
      rw [InformationTheory.awgnLmmsePostVar_eq_div_snr (P₂ / v) v one_ne_zero,
        div_one, div_mul_cancel₀ _ hv_pos.ne']
      rfl

/-- Exact Gaussian pushforward of the `(D - 1)`-fold standard normal noise law under the
Gallager–Nakiboğlu Phase-1 symbol estimator `gnPhase1Estimate P₁ P₂ D m` for `D ≥ 2`, `P₁ > 0`,
and `P₂ ≥ 0`:
$$\hat{\Theta}_{D-1}^{\mathrm{GN}}(m, \cdot)_* \mathcal{N}(0, I_{D-1})
  = \mathcal{N}\!\left(\Theta_m,\, \bigl(P_1 (1 + P_2)^{D - 2}\bigr)^{-1}\right).$$ -/
theorem gnPhase1Estimate_map_pi {K D : ℕ} (hD : 2 ≤ D) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁)
    (hP₂ : 0 ≤ P₂) (m : Fin (2 ^ K)) :
    (Measure.pi (fun _ : Fin (D - 1) ↦ gaussianReal 0 1)).map (gnPhase1Estimate P₁ P₂ D m) =
      gaussianReal (InformationTheory.pamBinaryPoint K m)
        ⟨(P₁ * (1 + P₂) ^ (D - 2))⁻¹,
          inv_nonneg.mpr (mul_nonneg hP₁.le (pow_nonneg (by linarith) _))⟩ := by
  let r : ℕ := D - 2
  have hlen : r + 1 = D - 1 := by omega
  let eFin : Fin (r + 1) ≃ Fin (D - 1) := finCongr hlen
  let ePi : (Fin (r + 1) → ℝ) ≃ᵐ (Fin (D - 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFin
  have hfun : gnPhase1Estimate P₁ P₂ D m =
      (fun u : ℝ ↦ InformationTheory.pamBinaryPoint K m + ((-1 : ℝ) ^ r / √P₁) * u) ∘
        eliasResidual P₂ r ∘ ePi.symm := by
    ext ω
    rw [Function.comp_apply, Function.comp_apply, gnPhase1Estimate_of_le P₁ P₂ hD m ω,
      gnRound0Rx_def, gnRound0Tx_def]
    have hePi : ePi.symm ω = fun i : Fin (r + 1) ↦ ω ⟨i.1, by omega⟩ := by
      ext i
      rfl
    have h0 : (ePi.symm ω) 0 = ω ⟨0, by omega⟩ := rfl
    have hsP₁ : √P₁ ≠ 0 := (Real.sqrt_pos.mpr hP₁).ne'
    have herr : √P₁ * InformationTheory.pamBinaryPoint K m + ω ⟨0, by omega⟩ -
          eliasNoiseEst P₂ r (fun i : Fin (r + 1) ↦ ω ⟨i.1, by omega⟩) =
        √P₁ * InformationTheory.pamBinaryPoint K m +
          (-1 : ℝ) ^ r * eliasResidual P₂ r (ePi.symm ω) := by
      rw [← hePi, ← h0]
      linear_combination sub_eliasNoiseEst_eq P₂ r (ePi.symm ω)
    rw [herr]
    field_simp
  have hmp_pi : (Measure.pi (fun _ : Fin (D - 1) ↦ gaussianReal 0 1)).map ePi.symm =
      Measure.pi (fun _ : Fin (r + 1) ↦ gaussianReal 0 1) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (D - 1) ↦ gaussianReal 0 1) eFin).symm.map_eq
  have hres := map_eliasResidual hP₂ r
  have haff := TauCeti.Probability.gaussianReal_map_const_add_const_mul
    (0 : ℝ)
    (⟨InformationTheory.linearFeedbackVarLMMSE P₂ r,
      (linearFeedbackVarLMMSE_pos hP₂ r).le⟩ : ℝ≥0)
    (InformationTheory.pamBinaryPoint K m)
    ((-1 : ℝ) ^ r / √P₁)
  rw [hfun, ← Measure.map_map (by fun_prop)
      ((measurable_eliasResidual P₂ r).comp ePi.symm.measurable),
    ← Measure.map_map (measurable_eliasResidual P₂ r) ePi.symm.measurable, hmp_pi, hres, haff]
  congr 1
  · ring
  · apply NNReal.coe_injective
    change ((-1 : ℝ) ^ r / √P₁) ^ 2 * InformationTheory.linearFeedbackVarLMMSE P₂ r =
      (P₁ * (1 + P₂) ^ (D - 2))⁻¹
    have hsign : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm r 2, pow_mul]
      norm_num
    rw [InformationTheory.linearFeedbackVarLMMSE_eq, div_pow, hsign, Real.sq_sqrt hP₁.le,
      one_div, inv_pow, ← mul_inv]

/-- Closed-form Phase-1 symbol error probability expression
$$p_{GN1} = 2(1 - 2^{-K})\, Q\!\left(\sqrt{\frac{3(1 + S - \frac{1}{D - 1})^{D - 1}}
{2^{2K} - 1}}\right)$$
for rate-$K/D$ Gallager–Nakiboğlu coding at linear SNR $S$. -/
noncomputable def gnPhase1ErrProb (K D : ℕ) (S : ℝ) : ℝ :=
  2 * (1 - (2 : ℝ)⁻¹ ^ K) *
    gaussianQ (√(3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1)))

/-- Definitional unfolding of `gnPhase1ErrProb`. -/
theorem gnPhase1ErrProb_def (K D : ℕ) (S : ℝ) :
    gnPhase1ErrProb K D S =
      2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        gaussianQ
          (√(3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) := rfl

private lemma one_sub_inv_two_pow_pos {K : ℕ} (hK : 1 ≤ K) :
    0 < 1 - (2 : ℝ)⁻¹ ^ K := by
  have hpow : (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hK
  linarith

private lemma two_pow_two_mul_sub_one_pos {K : ℕ} (hK : 1 ≤ K) :
    0 < (2 : ℝ) ^ (2 * K) - 1 := by
  have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * K) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- Strict positivity of `gnPhase1ErrProb K D S` for all `K ≥ 1`, `D : ℕ`, and `S : ℝ`. -/
theorem gnPhase1ErrProb_pos {K : ℕ} (hK : 1 ≤ K) (D : ℕ) (S : ℝ) :
    0 < gnPhase1ErrProb K D S := by
  rw [gnPhase1ErrProb_def]
  exact mul_pos (mul_pos two_pos (one_sub_inv_two_pow_pos hK)) (gaussianQ_pos _)

/-- Strict upper bound `gnPhase1ErrProb K D S < 1` for all `K ≥ 1`, `D : ℕ`, and
`S > 1 / ((D : ℝ) - 1)`. -/
theorem gnPhase1ErrProb_lt_one {K : ℕ} (hK : 1 ≤ K) (D : ℕ) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) :
    gnPhase1ErrProb K D S < 1 := by
  rw [gnPhase1ErrProb_def]
  have hbase : 0 < 1 + S - 1 / ((D : ℝ) - 1) := by linarith
  have hden : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  have hrad_pos :
      0 < 3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1) := by
    positivity
  have harg_pos :
      0 < √(3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1)) :=
    Real.sqrt_pos.mpr hrad_pos
  have hq_lt :
      gaussianQ (√(3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) <
        1 / 2 := by
    rw [← gaussianQ_zero]
    exact strictAnti_gaussianQ harg_pos
  have hcoeff_pos : 0 < 2 * (1 - (2 : ℝ)⁻¹ ^ K) :=
    mul_pos two_pos (one_sub_inv_two_pow_pos hK)
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
  calc
    2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        gaussianQ (√(3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1)))
      < 2 * (1 - (2 : ℝ)⁻¹ ^ K) * (1 / 2) := mul_lt_mul_of_pos_left hq_lt hcoeff_pos
    _ = 1 - (2 : ℝ)⁻¹ ^ K := by ring
    _ < 1 := by linarith

/-- Exact Phase-1 nearest-neighbor $2^K$-PAM symbol error probability for arbitrary round-0
power $P_1 > 0$ and per-round Elias power $P_2 \ge 0$ across $D \ge 2$ rounds. -/
theorem gnPhase1_symbol_error_prob_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    (∑ m : Fin (2 ^ K),
        (Measure.pi (fun _ : Fin (D - 1) ↦ gaussianReal 0 1)).real
          {ω | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
            (gnPhase1Estimate P₁ P₂ D m ω) ≠ m}) / 2 ^ K =
      2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        gaussianQ (√(3 * (P₁ * (1 + P₂) ^ (D - 2)) / ((2 : ℝ) ^ (2 * K) - 1))) := by
  have hE_pos : 0 < P₁ * (1 + P₂) ^ (D - 2) := mul_pos hP₁ (pow_pos (by linarith) _)
  set v : ℝ≥0 := ⟨(P₁ * (1 + P₂) ^ (D - 2))⁻¹, (inv_pos.mpr hE_pos).le⟩
  have hv_pos : 0 < v := inv_pos.mpr hE_pos
  have hterm : ∀ m : Fin (2 ^ K),
      (Measure.pi (fun _ : Fin (D - 1) ↦ gaussianReal 0 1)).real
        {ω | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
          (gnPhase1Estimate P₁ P₂ D m ω) ≠ m} =
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
        {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} := by
    intro m
    have hpre : {ω : Fin (D - 1) → ℝ | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
        (gnPhase1Estimate P₁ P₂ D m ω) ≠ m} =
        (gnPhase1Estimate P₁ P₂ D m) ⁻¹'
          {y : ℝ | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} := rfl
    rw [hpre, ← map_measureReal_apply (measurable_gnPhase1Estimate P₁ P₂ D m)
      (InformationTheory.measurableSet_pamNearestIndex_ne (by positivity) m),
      gnPhase1Estimate_map_pi hD hP₁ hP₂ m]
  simp_rw [hterm]
  rw [InformationTheory.pamBinarySymbolErrProb_eq_gaussianQ hK hv_pos]
  congr 2
  rw [InformationTheory.pamScale_def, InformationTheory.pamSpacing_def]
  have hpow : (((2 ^ K : ℕ) : ℝ) ^ 2 - 1) = (2 : ℝ) ^ (2 * K) - 1 := by
    push_cast
    rw [← pow_mul, mul_comm K 2]
  have hv_coe : (v : ℝ) = (P₁ * (1 + P₂) ^ (D - 2))⁻¹ := rfl
  have hden_pos : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  rw [hpow, hv_coe, Real.sqrt_inv, div_inv_eq_mul,
    ← Real.sqrt_mul (div_nonneg (by norm_num) hden_pos.le), div_mul_eq_mul_div]

/-- Exact Phase-1 nearest-neighbor $2^K$-PAM symbol error probability under the Phase-1 power
allocation `(gnPhase1Round1Power S D, gnPhase1EliasPower S D)`. -/
theorem gnPhase1_error_prob_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) :
    (∑ m : Fin (2 ^ K),
        (Measure.pi (fun _ : Fin (D - 1) ↦ gaussianReal 0 1)).real
          {ω | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
            (gnPhase1Estimate (gnPhase1Round1Power S D) (gnPhase1EliasPower S D) D m ω) ≠
            m}) / 2 ^ K = gnPhase1ErrProb K D S := by
  rw [gnPhase1_symbol_error_prob_eq hK hD (gnPhase1Round1Power_pos D hS)
    (gnPhase1EliasPower_pos D hS).le, gnPhase1_effSnr_eq S hD, gnPhase1ErrProb_def]

/-- Under the $D$-round power allocation `(gnTotalRound1Power S D, gnTotalEliasPower S D)`, the
Phase-1 nearest-neighbor $2^K$-PAM error probability is strictly smaller than
`gnPhase1ErrProb K D S`. -/
theorem gnPhase1_totalAlloc_error_prob_lt {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) :
    (∑ m : Fin (2 ^ K),
        (Measure.pi (fun _ : Fin (D - 1) ↦ gaussianReal 0 1)).real
          {ω | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
            (gnPhase1Estimate (gnTotalRound1Power S D) (gnTotalEliasPower S D) D m ω) ≠
            m}) / 2 ^ K < gnPhase1ErrProb K D S := by
  rw [gnPhase1_symbol_error_prob_eq hK hD (gnTotalRound1Power_pos hD hS)
    (gnTotalEliasPower_pos hD hS).le, gnTotal_effSnr_eq S hD, gnPhase1ErrProb_def]
  have hcoeff_pos : 0 < 2 * (1 - (2 : ℝ)⁻¹ ^ K) :=
    mul_pos two_pos (one_sub_inv_two_pow_pos hK)
  have hden_pos : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  have hsnr_lt :
      (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) < (1 + S - 1 / (D : ℝ)) ^ (D - 1) := by
    rw [← gnPhase1_effSnr_eq S hD, ← gnTotal_effSnr_eq S hD]
    exact gnPhase1_effSnr_lt_gnTotal_effSnr hD hS
  have hrad_nonneg :
      0 ≤ 3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1) := by
    have hbase : 0 < 1 + S - 1 / ((D : ℝ) - 1) := by linarith
    positivity
  have hrad_lt :
      3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1) <
        3 * (1 + S - 1 / (D : ℝ)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsnr_lt (by norm_num)) hden_pos
  have hq_lt :
      gaussianQ (√(3 * (1 + S - 1 / (D : ℝ)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) <
        gaussianQ
          (√(3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) :=
    strictAnti_gaussianQ (Real.sqrt_lt_sqrt hrad_nonneg hrad_lt)
  exact mul_lt_mul_of_pos_left hq_lt hcoeff_pos

/-! ### Phase-2 ternary MAP error probability and threshold comparison -/

/-- Normalized Phase-2 ternary MAP decision threshold
$$\gamma = \frac{1}{2\sqrt{p_{GN1}}} + \frac{\sqrt{p_{GN1}}}{S}
  \log\!\left(\frac{2(1 - p_{GN1})}{p_{GN1}}\right)$$
for the Gallager–Nakiboğlu discrete-symbol round at average SNR $S$. -/
noncomputable def gnThreshold (K D : ℕ) (S : ℝ) : ℝ :=
  InformationTheory.ternaryMapThreshold (gnPhase1ErrProb K D S) S

/-- Definitional unfolding of `gnThreshold`. -/
theorem gnThreshold_def (K D : ℕ) (S : ℝ) :
    gnThreshold K D S = InformationTheory.ternaryMapThreshold (gnPhase1ErrProb K D S) S := rfl

private lemma gnSnr_pos {D : ℕ} (hD : 2 ≤ D) {S : ℝ} (hS : 1 / ((D : ℝ) - 1) < S) :
    0 < S := by
  have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hinv_pos : 0 < 1 / ((D : ℝ) - 1) := one_div_pos.mpr (by linarith)
  linarith

/-- Strict positivity of `gnThreshold K D S` when `K ≥ 1`, `D ≥ 2`, `S > 1 / ((D : ℝ) - 1)`,
and `gnPhase1ErrProb K D S ≤ 2 / 3`. -/
theorem gnThreshold_pos_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) (hp : gnPhase1ErrProb K D S ≤ 2 / 3) :
    0 < gnThreshold K D S :=
  InformationTheory.ternaryMapThreshold_pos_of_le_two_thirds
    (gnPhase1ErrProb_pos hK D S) hp (gnSnr_pos hD hS)

/-- True Phase-2 ternary MAP symbol error probability
`InformationTheory.ternaryMapErrProb (gnPhase1ErrProb K D S) S` in the final round of the
Gallager–Nakiboğlu scheme. -/
noncomputable def gnMapErrProb (K D : ℕ) (S : ℝ) : ℝ :=
  InformationTheory.ternaryMapErrProb (gnPhase1ErrProb K D S) S

/-- Definitional unfolding of `gnMapErrProb`. -/
theorem gnMapErrProb_def (K D : ℕ) (S : ℝ) :
    gnMapErrProb K D S = InformationTheory.ternaryMapErrProb (gnPhase1ErrProb K D S) S := rfl

/-- Nonnegativity of `gnMapErrProb K D S` for `K ≥ 1`, `D : ℕ`, and `S > 1 / ((D : ℝ) - 1)`. -/
theorem gnMapErrProb_nonneg {K : ℕ} (hK : 1 ≤ K) (D : ℕ) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) :
    0 ≤ gnMapErrProb K D S :=
  InformationTheory.ternaryMapErrProb_nonneg
    (gnPhase1ErrProb_pos hK D S).le (gnPhase1ErrProb_lt_one hK D hS).le S

/-- Upper bound `gnMapErrProb K D S ≤ 1` for `K ≥ 1`, `D : ℕ`, and `S > 1 / ((D : ℝ) - 1)`. -/
theorem gnMapErrProb_le_one {K : ℕ} (hK : 1 ≤ K) (D : ℕ) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) :
    gnMapErrProb K D S ≤ 1 :=
  InformationTheory.ternaryMapErrProb_le_one
    (gnPhase1ErrProb_pos hK D S).le (gnPhase1ErrProb_lt_one hK D hS).le S

/-- Alternative Phase-2 Gaussian-tail expression replacing `1 / √p_{GN1}` by `1 / p_{GN1}` in
the argument `(1 / p_{GN1} - γ) * √S`. -/
noncomputable def printedGnErrProb (K D : ℕ) (S : ℝ) : ℝ :=
  2 * (1 - gnPhase1ErrProb K D S) * gaussianQ (gnThreshold K D S * √S) +
    gnPhase1ErrProb K D S * gaussianQ ((1 / gnPhase1ErrProb K D S - gnThreshold K D S) * √S)

/-- Definitional unfolding of `printedGnErrProb`. -/
theorem printedGnErrProb_def (K D : ℕ) (S : ℝ) :
    printedGnErrProb K D S =
      2 * (1 - gnPhase1ErrProb K D S) * gaussianQ (gnThreshold K D S * √S) +
        gnPhase1ErrProb K D S *
          gaussianQ ((1 / gnPhase1ErrProb K D S - gnThreshold K D S) * √S) := rfl

/-- Exact Gaussian-tail formula for `gnMapErrProb K D S` whenever `0 < gnThreshold K D S`:
$$P_{GN} = 2(1 - p_{GN1})\, Q(\gamma \sqrt{S})
  + p_{GN1}\, Q\!\left(\left(\frac{1}{\sqrt{p_{GN1}}} - \gamma\right) \sqrt{S}\right).$$ -/
theorem gnMapErrProb_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) (hγ : 0 < gnThreshold K D S) :
    gnMapErrProb K D S =
      2 * (1 - gnPhase1ErrProb K D S) * gaussianQ (gnThreshold K D S * √S) +
        gnPhase1ErrProb K D S *
          gaussianQ ((1 / √(gnPhase1ErrProb K D S) - gnThreshold K D S) * √S) :=
  InformationTheory.ternaryMapErrProb_eq
    (gnPhase1ErrProb_pos hK D S) (gnPhase1ErrProb_lt_one hK D hS) (gnSnr_pos hD hS) hγ

/-- Exact Gaussian-tail formula for `gnMapErrProb K D S` in the regime
`gnPhase1ErrProb K D S ≤ 2 / 3`. -/
theorem gnMapErrProb_eq_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) (hp : gnPhase1ErrProb K D S ≤ 2 / 3) :
    gnMapErrProb K D S =
      2 * (1 - gnPhase1ErrProb K D S) * gaussianQ (gnThreshold K D S * √S) +
        gnPhase1ErrProb K D S *
          gaussianQ ((1 / √(gnPhase1ErrProb K D S) - gnThreshold K D S) * √S) :=
  gnMapErrProb_eq hK hD hS (gnThreshold_pos_of_le_two_thirds hK hD hS hp)

/-- Strict inequality showing that replacing the RMS amplitude scale `1 / √p` by `1 / p`
strictly decreases the Gaussian-tail error sum below `InformationTheory.ternaryMapErrProb p S`
whenever `0 < p < 1`, `0 < S`, and `0 < InformationTheory.ternaryMapThreshold p S`. -/
theorem ternaryMapErrProb_inv_arg_lt {p S : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hS : 0 < S)
    (hγ : 0 < InformationTheory.ternaryMapThreshold p S) :
    2 * (1 - p) * ProbabilityTheory.gaussianQ (InformationTheory.ternaryMapThreshold p S * √S) +
      p * ProbabilityTheory.gaussianQ ((1 / p - InformationTheory.ternaryMapThreshold p S) * √S) <
        InformationTheory.ternaryMapErrProb p S := by
  rw [InformationTheory.ternaryMapErrProb_eq hp0 hp1 hS hγ]
  have hsp_pos : 0 < √p := Real.sqrt_pos.mpr hp0
  have hsp_lt_one : √p < 1 := by
    calc
      √p < √1 := Real.sqrt_lt_sqrt hp0.le hp1
      _ = 1 := Real.sqrt_one
  have hp_lt_sp : p < √p := by
    calc
      p = √p * √p := (Real.mul_self_sqrt hp0.le).symm
      _ < 1 * √p := mul_lt_mul_of_pos_right hsp_lt_one hsp_pos
      _ = √p := one_mul _
  have hinv_lt : 1 / √p < 1 / p := one_div_lt_one_div_of_lt hp0 hp_lt_sp
  have harg_lt :
      (1 / √p - InformationTheory.ternaryMapThreshold p S) * √S <
        (1 / p - InformationTheory.ternaryMapThreshold p S) * √S :=
    mul_lt_mul_of_pos_right (sub_lt_sub_right hinv_lt _) (Real.sqrt_pos.mpr hS)
  have hq_lt := ProbabilityTheory.strictAnti_gaussianQ harg_lt
  exact add_lt_add_right (mul_lt_mul_of_pos_left hq_lt hp0) _

/-- Strict inequality showing that `printedGnErrProb K D S` (with `1 / p_{GN1}`) strictly
underestimates the true ternary MAP error probability `gnMapErrProb K D S` whenever
`0 < gnThreshold K D S`. -/
theorem printedGnErrProb_lt_gnMapErrProb {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) < S) (hγ : 0 < gnThreshold K D S) :
    printedGnErrProb K D S < gnMapErrProb K D S :=
  ternaryMapErrProb_inv_arg_lt
    (gnPhase1ErrProb_pos hK D S) (gnPhase1ErrProb_lt_one hK D hS) (gnSnr_pos hD hS) hγ

/-- Strict underestimation `printedGnErrProb K D S < gnMapErrProb K D S` whenever
`gnPhase1ErrProb K D S ≤ 2 / 3`. -/
theorem printedGnErrProb_lt_gnMapErrProb_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K)
    (hD : 2 ≤ D) {S : ℝ} (hS : 1 / ((D : ℝ) - 1) < S)
    (hp : gnPhase1ErrProb K D S ≤ 2 / 3) :
    printedGnErrProb K D S < gnMapErrProb K D S :=
  printedGnErrProb_lt_gnMapErrProb hK hD hS (gnThreshold_pos_of_le_two_thirds hK hD hS hp)

/-- At the canonical rate-`3/9` operating point (`K = 3`, `D = 9`, `S = 1`), the Phase-1 error
probability satisfies `gnPhase1ErrProb 3 9 1 ≤ 2 / 3`. -/
theorem gnPhase1ErrProb_rate_3_9_le :
    gnPhase1ErrProb 3 9 1 ≤ 2 / 3 := by
  rw [gnPhase1ErrProb_def]
  have hrad : (7 : ℝ) ≤
      3 * (1 + (1 : ℝ) - 1 / ((9 : ℝ) - 1)) ^ (9 - 1) / ((2 : ℝ) ^ (2 * 3) - 1) := by
    norm_num
  have hsqrt : √7 ≤
      √(3 * (1 + (1 : ℝ) - 1 / ((9 : ℝ) - 1)) ^ (9 - 1) / ((2 : ℝ) ^ (2 * 3) - 1)) :=
    Real.sqrt_le_sqrt hrad
  have hq_mono :
      gaussianQ
          (√(3 * (1 + (1 : ℝ) - 1 / ((9 : ℝ) - 1)) ^ (9 - 1) / ((2 : ℝ) ^ (2 * 3) - 1))) ≤
        gaussianQ (√7) :=
    antitone_gaussianQ hsqrt
  have hchernoff : gaussianQ (√7) ≤ (1 / 2) * Real.exp (-(√7) ^ 2 / 2) :=
    gaussianQ_le_half_mul_exp_neg_sq_div_two (Real.sqrt_nonneg 7)
  have hexp_lb : (85 : ℝ) / 8 ≤ Real.exp (7 / 2) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2)
    linarith
  have hexp_ub : Real.exp (-7 / 2) ≤ 8 / 85 := by
    have hprod : Real.exp (7 / 2) * Real.exp (-7 / 2) = 1 := by
      rw [← Real.exp_add, show (7 / 2 : ℝ) + (-7 / 2) = 0 by ring, Real.exp_zero]
    have he_pos : 0 < Real.exp (-7 / 2) := Real.exp_pos _
    nlinarith
  have hsq7 : (√7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [hsq7, show -(7 : ℝ) / 2 = -7 / 2 by ring] at hchernoff
  have hq_ub :
      gaussianQ
          (√(3 * (1 + (1 : ℝ) - 1 / ((9 : ℝ) - 1)) ^ (9 - 1) / ((2 : ℝ) ^ (2 * 3) - 1))) ≤
        4 / 85 := by
    linarith
  have hcoeff : 2 * (1 - (2 : ℝ)⁻¹ ^ 3) = 7 / 4 := by norm_num
  rw [hcoeff]
  linarith

/-- Strict positivity of the MAP decision threshold `gnThreshold 3 9 1` at rate `3/9` (`S = 1`). -/
theorem gnThreshold_rate_3_9_pos : 0 < gnThreshold 3 9 1 :=
  gnThreshold_pos_of_le_two_thirds (by decide) (by decide) (by norm_num)
    gnPhase1ErrProb_rate_3_9_le

/-- Concrete rate-`3/9` witness (`K = 3`, `D = 9`, `S = 1`) demonstrating that
`printedGnErrProb 3 9 1 < gnMapErrProb 3 9 1`. -/
theorem printedGnErrProb_lt_gnMapErrProb_rate_3_9 :
    printedGnErrProb 3 9 1 < gnMapErrProb 3 9 1 :=
  printedGnErrProb_lt_gnMapErrProb (by decide) (by decide) (by norm_num)
    gnThreshold_rate_3_9_pos

/-- Pairing the `D`-round Phase-1 power split `(gnTotalRound1Power S D, gnTotalEliasPower S D)`
across rounds `1, ..., D - 1` with a Phase-2 round of power `S` exceeds the `D`-round budget
`D * S` by `1 / D > 0` for every `D ≥ 2`. -/
theorem gnTotal_plus_roundD_power_gt (S : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    (D : ℝ) * S <
      gnTotalRound1Power S D + ((D : ℝ) - 2) * gnTotalEliasPower S D + S := by
  rw [gnTotalRound1Power_def, gnTotalEliasPower_def]
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hdiff :
      (S + 1 - 1 / (D : ℝ) + ((D : ℝ) - 2) * (S - 1 / (D : ℝ)) + S) - (D : ℝ) * S =
        1 / (D : ℝ) := by
    field_simp
    ring
  have hpos : (0 : ℝ) < 1 / (D : ℝ) := one_div_pos.mpr hD_pos
  linarith

/-- Exact scalar LMMSE gain $\sigma_i \sqrt{P_2} / (P_2 + v_{ff})$ for estimating a residual of
variance $\sigma_i^2 > 0$ transmitted at power $P_2 \ge 0$ over a forward AWGN channel of noise
variance $v_{ff}$. -/
theorem gnEliasLmmseGain_general {P₂ σᵢ vff : ℝ} (hP₂ : 0 ≤ P₂) (hσ : 0 < σᵢ) :
    InformationTheory.awgnLmmseGain (P₂ / σᵢ ^ 2) (σᵢ ^ 2) vff =
      σᵢ * √P₂ / (P₂ + vff) := by
  rw [InformationTheory.awgnLmmseGain_def, Real.sqrt_div hP₂, Real.sqrt_sq hσ.le]
  have hσ_ne : σᵢ ≠ 0 := hσ.ne'
  field_simp

/-- Exact scalar LMMSE posterior variance $\sigma_i^2 / (1 + P_2 / v_{ff})$ for forward AWGN
noise variance $v_{ff} > 0$. -/
theorem gnEliasLmmsePostVar_general (P₂ : ℝ) {σᵢ vff : ℝ} (hσ : 0 < σᵢ) (hvff : 0 < vff) :
    InformationTheory.awgnLmmsePostVar (P₂ / σᵢ ^ 2) (σᵢ ^ 2) vff =
      σᵢ ^ 2 / (1 + P₂ / vff) := by
  rw [InformationTheory.awgnLmmsePostVar_eq_div_snr (P₂ / σᵢ ^ 2) (σᵢ ^ 2) hvff.ne']
  have hσ_ne : σᵢ ≠ 0 := hσ.ne'
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hσ_ne)]

/-- Whenever forward noise variance $v_{ff} > 0$ differs from $1$ and $P_2 > 0$, $\sigma_i > 0$,
the true LMMSE gain $\sigma_i \sqrt{P_2} / (P_2 + v_{ff})$ differs from the unit-noise gain
$\sigma_i \sqrt{P_2} / (1 + P_2)$. -/
theorem gnEliasLmmseGain_general_ne_printed {P₂ σᵢ vff : ℝ} (hP₂ : 0 < P₂) (hσ : 0 < σᵢ)
    (hvff : 0 < vff) (hne : vff ≠ 1) :
    σᵢ * √P₂ / (P₂ + vff) ≠ σᵢ * √P₂ / (1 + P₂) := by
  intro heq
  have hden1 : P₂ + vff ≠ 0 := (add_pos hP₂ hvff).ne'
  have hden2 : 1 + P₂ ≠ 0 := (by linarith : 0 < 1 + P₂).ne'
  rw [div_eq_div_iff hden1 hden2] at heq
  have hnum_pos : 0 < σᵢ * √P₂ := mul_pos hσ (Real.sqrt_pos.mpr hP₂)
  have hden_eq : 1 + P₂ = P₂ + vff := mul_left_cancel₀ hnum_pos.ne' heq
  exact hne (by linarith)

/-- Concrete three-round counterexample (`P₂ = 1`, `vff = 1`, `ω = ![1, 0, 0]`) showing that
the un-alternated sum `E[U₂ | Y₂] + E[U₃ | Y₃] = 1 / 4` differs from `eliasNoiseEst 1 2 ω = 3 / 4`
and leaves strictly larger noise estimation error `|ω 0 - 1 / 4| > |ω 0 - eliasNoiseEst 1 2 ω|`. -/
theorem alg3_unalternated_sum_ne_eliasNoiseEst :
    let ω : Fin 3 → ℝ := ![1, 0, 0]
    let e2 := eliasNoiseEst 1 1 (fun i : Fin 2 ↦ ω i.castSucc)
    let e3 :=
      InformationTheory.awgnLmmseGain
          (1 / InformationTheory.linearFeedbackVarLMMSE 1 1)
          (InformationTheory.linearFeedbackVarLMMSE 1 1) 1 *
        (√(1 / InformationTheory.linearFeedbackVarLMMSE 1 1) *
          eliasResidual 1 1 (fun i : Fin 2 ↦ ω i.castSucc) + ω (Fin.last 2))
    eliasNoiseEst 1 2 ω = 3 / 4 ∧
      e2 + e3 = 1 / 4 ∧
      |ω 0 - eliasNoiseEst 1 2 ω| < |ω 0 - (e2 + e3)| := by
  intro ω e2 e3
  have hv0 : InformationTheory.linearFeedbackVarLMMSE 1 0 = 1 := rfl
  have hv1 : InformationTheory.linearFeedbackVarLMMSE 1 1 = 1 / 2 := by
    rw [InformationTheory.linearFeedbackVarLMMSE_succ, hv0]
    norm_num
  have hres0 : eliasResidual 1 0 (fun i : Fin 1 ↦ (fun j : Fin 2 ↦ ω j.castSucc) i.castSucc) = 1 :=
    rfl
  have hgain0 : InformationTheory.awgnLmmseGain (1 / (1 : ℝ)) 1 1 = 1 / 2 := by
    rw [InformationTheory.awgnLmmseGain_def]
    norm_num
  have hres1 : eliasResidual 1 1 (fun i : Fin 2 ↦ ω i.castSucc) = -(1 / 2) := by
    rw [eliasResidual_succ, hv0, hres0, hgain0]
    change (1 / 2 : ℝ) * (√(1 / 1) * 1 + ω 1) - 1 = -(1 / 2)
    have h1 : ω 1 = 0 := rfl
    rw [h1]
    norm_num
  have he2 : e2 = 1 / 2 := by
    dsimp only [e2]
    rw [eliasNoiseEst_succ, eliasNoiseEst_zero, hv0, hres0, hgain0]
    change (0 : ℝ) + (-1 : ℝ) ^ 0 * ((1 / 2 : ℝ) * (√(1 / 1) * 1 + ω 1)) = 1 / 2
    have h1 : ω 1 = 0 := rfl
    rw [h1]
    norm_num
  have hgain1 : InformationTheory.awgnLmmseGain (1 / (1 / 2 : ℝ)) (1 / 2) 1 = √2 / 4 := by
    rw [InformationTheory.awgnLmmseGain_def]
    norm_num
    ring
  have he3 : e3 = -(1 / 4) := by
    dsimp only [e3]
    have hdiv : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [hv1, hres1, hgain1, hdiv]
    have h2 : ω (Fin.last 2) = 0 := rfl
    rw [h2]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      √2 / 4 * (√2 * -(1 / 2) + 0) = -(√2 * √2) / 8 := by ring
      _ = -(1 / 4) := by rw [hsq]; norm_num
  have he_full : eliasNoiseEst 1 2 ω = e2 + (-1 : ℝ) ^ 1 * e3 := rfl
  rw [he_full, he2, he3]
  norm_num
  have h0 : ω 0 = 1 := rfl
  rw [h0]
  norm_num

end Papers.arxiv_2403_10751
