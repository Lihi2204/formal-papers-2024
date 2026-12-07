module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, Krishna Narayanan,
   Hyeji Kim, "LightCode: Light Analytical and Neural Codes for Channels with Feedback",
   arXiv:2403.10751 (v3), https://arxiv.org/abs/2403.10751v3, DOI:
   https://doi.org/10.1109/JSAC.2025.3531411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FeedbackChannel.GaussianFeedback
public import PaperLib.InformationTheory.FeedbackChannel.PamConstellation
public import Papers.arxiv_2403_10751.ChannelModel
public import Papers.arxiv_2403_10751.GallagerNakiboglu

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PowerBlast Phase-1 Analysis, Round-D Power Normalization, and Theorem 1

Formalization of Phase 1 (both the MVUE-initialized analysis of Theorem 1 Eq. (14) and Eqs.
(15)–(16), and Algorithm 2's LMMSE-initialized `(D - 1)`-round SK phase), Round-$D$ ternary
transmit power normalization, Theorem 1 (repaired exact ternary MAP formula, exponential Chernoff
bound, and discrepancy of the printed Eqs. (13) and (17) expression), and the rate-`3/9` witness
from Section IV (`powerblast.tex`) of Ankireddy, Narayanan, and Kim, *LightCode: Light Analytical
and Neural Codes for Channels with Feedback* (`arXiv:2403.10751v3`).

## Main declarations

- **PowerBlast Phase 1 (`D - 1` rounds of SK, Algorithm 2, Eq. (14), & Eqs. (15)–(16))**:
  - MVUE-initialized Phase-1 error probability `powerBlastPhase1ErrProb`, positivity and unit upper
    bound `powerBlastPhase1ErrProb_pos`, `powerBlastPhase1ErrProb_lt_one`, and exact equivalence
    `powerBlastPhase1_error_prob_eq`, `powerBlastPhase1_mvueCode_blockErrorProb_eq` with
    `(skMvueCode K (D - 1) P vff)`.
  - LMMSE-initialized Phase-1 error probability `powerBlastPhase1LmmseErrProb`, exact equivalence
    `powerBlastPhase1_lmmse_error_prob_eq` with `(skLmmseCode K (D - 1) P vff)`, effective SNR
    identity `powerBlastPhase1_lmmse_effSnr_eq`, and strict improvement
    `powerBlastPhase1LmmseErrProb_lt_mvue`, `powerBlastPhase1_lmmseCode_error_prob_lt` over MVUE
    Phase 1 for `D ≥ 3` and `S > 0`.
- **Round-$D$ ternary power normalization (Algorithm 2, line 42)**:
  - Unit-variance ternary normalization `powerBlastRoundDTx` vs. printed `printedAlg2RoundDTx`,
    second-moment identities `powerBlastRoundDTx_second_moment` (`= P`) and
    `printedAlg2RoundDTx_second_moment` (`= (P / vff) * p₁`), and discrepancy
    `printedAlg2RoundDTx_second_moment_ne`, `printedAlg2RoundDTx_rate_3_9_second_moment_ne`.
- **Theorem 1 (Error Analysis, Chernoff Bound, Printed Formula, and LMMSE Counterpart)**:
  - `powerBlastThreshold`, `powerBlastMapErrProb`, `printedPowerBlastErrProb`,
    `powerBlast_theorem1_repaired`, `powerBlast_theorem1_repaired_of_le_two_thirds`,
    `powerBlast_chernoff_bound`, `powerBlast_chernoff_bound_of_le_two_thirds`.
  - Printed Eqs. (13), (17) underestimation `printedPowerBlastErrProb_lt_repaired`,
    `printedPowerBlastErrProb_lt_repaired_of_le_two_thirds`, and concrete rate-`3/9` witness
    `powerBlastPhase1ErrProb_rate_3_9_le`, `powerBlastThreshold_rate_3_9_pos`,
    `printedPowerBlastErrProb_lt_repaired_rate_3_9`.
  - LMMSE Phase-2 counterparts `powerBlastLmmseThreshold`, `powerBlastLmmseMapErrProb`,
    `powerBlast_lmmse_theorem1`, `powerBlast_lmmse_theorem1_of_le_two_thirds`, and
    `powerBlast_lmmse_chernoff_bound`.

## Source correspondence

- Section IV (`powerblast.tex`, Algorithm 2 `\label{alg:PB}`, Theorem 1 Eq. (14), & proof Eqs.
  (15)–(16)): `powerBlastPhase1ErrProb`, `powerBlastPhase1_error_prob_eq`,
  `powerBlastPhase1_mvueCode_blockErrorProb_eq`, `powerBlastPhase1LmmseErrProb`,
  `powerBlastPhase1_lmmse_error_prob_eq`, `powerBlastPhase1_lmmseCode_error_prob_lt`.
- Section IV (`powerblast.tex`, Algorithm 2, line 42): `powerBlastRoundDTx`, `printedAlg2RoundDTx`,
  `powerBlastRoundDTx_second_moment`, `printedAlg2RoundDTx_second_moment`,
  `printedAlg2RoundDTx_second_moment_ne`, `printedAlg2RoundDTx_rate_3_9_second_moment_ne`.
- Section IV (`powerblast.tex`, Theorem 1 Eqs. (13)–(14) & proof Eq. (17)): `powerBlastThreshold`,
  `powerBlastMapErrProb`, `printedPowerBlastErrProb`, `powerBlast_theorem1_repaired`,
  `powerBlast_chernoff_bound`, `printedPowerBlastErrProb_lt_repaired`,
  `printedPowerBlastErrProb_lt_repaired_rate_3_9`, `powerBlastLmmseThreshold`,
  `powerBlastLmmseMapErrProb`, `powerBlast_lmmse_theorem1`, `powerBlast_lmmse_chernoff_bound`.

## Formalization Notes

1. **Theorem 1 (`powerblast.tex`, Eq. (13) & proof Eq. (17))**: Eqs. (13) and (17) print
   $\left(\frac{1}{p_{SK}} - \gamma\right)\sqrt{S}$ (`printedPowerBlastErrProb`) instead of
   $\left(\frac{1}{\sqrt{p_{SK}}} - \gamma\right)\sqrt{S}$ (`powerBlast_theorem1_repaired`),
   strictly underestimating the ternary MAP error probability whenever $0 < p_{SK} < 1$ and
   $\gamma > 0$ (`printedPowerBlastErrProb_lt_repaired`,
   `printedPowerBlastErrProb_lt_repaired_rate_3_9`).
2. **Algorithm 2 Round-$D$ power normalization (`powerblast.tex`, Algorithm 2, line 42)**: Line 42
   prints $x_D = \frac{\sqrt{P} U}{\sigma_{ff}}$ (`printedAlg2RoundDTx`), which has second moment
   $(P / \sigma_{ff}^2) p_{SK}$ (`printedAlg2RoundDTx_second_moment`) rather than $P$ whenever
   $p_{SK} \ne \sigma_{ff}^2$ (`printedAlg2RoundDTx_second_moment_ne`); normalizing by
   $\sqrt{p_{SK}}$ via $x_D = \sqrt{P / p_{SK}}\, U$ (`powerBlastRoundDTx`) achieves exact round
   power $P$ (`powerBlastRoundDTx_second_moment`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2403_10751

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

/-! ### Phase 1: MVUE-approximated and LMMSE-initialized (D - 1)-round SK -/

/-- Closed-form MVUE-approximated Phase-1 symbol error probability expression
$$p_{SK} = 2(1 - 2^{-K})\, Q\!\left(\sqrt{\frac{3 S (1 + S)^{D - 2}}{2^{2K} - 1}}\right)$$
for rate-$K/D$ PowerBlast at linear SNR $S$. -/
noncomputable def powerBlastPhase1ErrProb (K D : ℕ) (S : ℝ) : ℝ :=
  2 * (1 - (2 : ℝ)⁻¹ ^ K) *
    ProbabilityTheory.gaussianQ
      (√(3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1)))

/-- Definitional unfolding of `powerBlastPhase1ErrProb`. -/
theorem powerBlastPhase1ErrProb_def (K D : ℕ) (S : ℝ) :
    powerBlastPhase1ErrProb K D S =
      2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ
          (√(3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1))) := rfl

/-- Strict positivity of `powerBlastPhase1ErrProb K D S` for all `K ≥ 1`, `D : ℕ`, and
`S : ℝ`. -/
theorem powerBlastPhase1ErrProb_pos {K : ℕ} (hK : 1 ≤ K) (D : ℕ) (S : ℝ) :
    0 < powerBlastPhase1ErrProb K D S := by
  rw [powerBlastPhase1ErrProb_def]
  exact mul_pos (mul_pos two_pos (one_sub_inv_two_pow_pos hK)) (gaussianQ_pos _)

/-- Strict upper bound `powerBlastPhase1ErrProb K D S < 1` for all `K ≥ 1`, `D : ℕ`, and
`S > 0`. -/
theorem powerBlastPhase1ErrProb_lt_one {K : ℕ} (hK : 1 ≤ K) (D : ℕ) {S : ℝ} (hS : 0 < S) :
    powerBlastPhase1ErrProb K D S < 1 := by
  rw [powerBlastPhase1ErrProb_def]
  have hden : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  have hrad_pos : 0 < 3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1) := by positivity
  have harg_pos : 0 < √(3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1)) :=
    Real.sqrt_pos.mpr hrad_pos
  have hq_lt :
      gaussianQ (√(3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1))) < 1 / 2 := by
    rw [← gaussianQ_zero]
    exact strictAnti_gaussianQ harg_pos
  have hcoeff_pos : 0 < 2 * (1 - (2 : ℝ)⁻¹ ^ K) :=
    mul_pos two_pos (one_sub_inv_two_pow_pos hK)
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
  calc
    2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        gaussianQ (√(3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1)))
      < 2 * (1 - (2 : ℝ)⁻¹ ^ K) * (1 / 2) := mul_lt_mul_of_pos_left hq_lt hcoeff_pos
    _ = 1 - (2 : ℝ)⁻¹ ^ K := by ring
    _ < 1 := by linarith

/-- Running `D - 1` rounds of MVUE-initialized SK (`skMvueEstimate` at `D - 1`) produces exact
Phase-1 nearest-neighbor $2^K$-PAM symbol error probability `powerBlastPhase1ErrProb K D (P / vff)`
for all `K ≥ 1`, `D ≥ 2`, `P > 0`, and `vff > 0`. -/
theorem powerBlastPhase1_error_prob_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (∑ m : Fin (2 ^ K),
        (awgnNoiseMeasure (D - 1) vff).real
          {ω | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
            (skMvueEstimate P vff (D - 1) m ω) ≠ m}) / 2 ^ K =
      powerBlastPhase1ErrProb K D (P / vff) := by
  rw [skMvue_error_prob_eq hK (by omega : 1 ≤ D - 1) hP hvff, powerBlastPhase1ErrProb_def]
  have hsub : (D - 1) - 1 = D - 2 := by omega
  rw [hsub]

/-- Equivalence between `(skMvueCode K (D - 1) P vff).blockErrorProb vff` and
`powerBlastPhase1ErrProb K D (P / vff)` for all `K ≥ 1`, `D ≥ 2`, `P > 0`, and `vff > 0`. -/
theorem powerBlastPhase1_mvueCode_blockErrorProb_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (skMvueCode K (D - 1) P vff).blockErrorProb vff =
      powerBlastPhase1ErrProb K D (P / vff) := by
  rw [skMvueCode_blockErrorProb_eq hK (by omega : 1 ≤ D - 1) hP hvff, powerBlastPhase1ErrProb_def]
  have hsub : (D - 1) - 1 = D - 2 := by omega
  rw [hsub]

/-- Closed-form Phase-1 symbol error probability for the LMMSE-initialized `(D - 1)`-round
Schalkwijk–Kailath phase:
$$p_{PB1}^{\mathrm{LMMSE}} = 2(1 - 2^{-K})\,
  Q\!\left(\sqrt{\frac{3 ((1 + S)^{D - 1} - 1)}{2^{2K} - 1}}\right).$$ -/
noncomputable def powerBlastPhase1LmmseErrProb (K D : ℕ) (S : ℝ) : ℝ :=
  2 * (1 - (2 : ℝ)⁻¹ ^ K) *
    ProbabilityTheory.gaussianQ
      (√(3 * ((1 + S) ^ (D - 1) - 1) / ((2 : ℝ) ^ (2 * K) - 1)))

/-- Definitional unfolding of `powerBlastPhase1LmmseErrProb`. -/
theorem powerBlastPhase1LmmseErrProb_def (K D : ℕ) (S : ℝ) :
    powerBlastPhase1LmmseErrProb K D S =
      2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ
          (√(3 * ((1 + S) ^ (D - 1) - 1) / ((2 : ℝ) ^ (2 * K) - 1))) := rfl

/-- Strict positivity of `powerBlastPhase1LmmseErrProb K D S` for all `K ≥ 1`, `D : ℕ`, and
`S : ℝ`. -/
theorem powerBlastPhase1LmmseErrProb_pos {K : ℕ} (hK : 1 ≤ K) (D : ℕ) (S : ℝ) :
    0 < powerBlastPhase1LmmseErrProb K D S := by
  rw [powerBlastPhase1LmmseErrProb_def]
  exact mul_pos (mul_pos two_pos (one_sub_inv_two_pow_pos hK)) (gaussianQ_pos _)

private lemma powerBlastPhase1LmmseErrProb_lt_one_all {K : ℕ} (hK : 1 ≤ K) (D : ℕ) (S : ℝ) :
    powerBlastPhase1LmmseErrProb K D S < 1 := by
  rw [powerBlastPhase1LmmseErrProb_def]
  have hq_le :
      gaussianQ (√(3 * ((1 + S) ^ (D - 1) - 1) / ((2 : ℝ) ^ (2 * K) - 1))) ≤ 1 / 2 := by
    rw [← gaussianQ_zero]
    exact antitone_gaussianQ (Real.sqrt_nonneg _)
  have hcoeff_pos : 0 < 2 * (1 - (2 : ℝ)⁻¹ ^ K) :=
    mul_pos two_pos (one_sub_inv_two_pow_pos hK)
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
  calc
    2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        gaussianQ (√(3 * ((1 + S) ^ (D - 1) - 1) / ((2 : ℝ) ^ (2 * K) - 1)))
      ≤ 2 * (1 - (2 : ℝ)⁻¹ ^ K) * (1 / 2) := mul_le_mul_of_nonneg_left hq_le hcoeff_pos.le
    _ = 1 - (2 : ℝ)⁻¹ ^ K := by ring
    _ < 1 := by linarith

/-- Strict upper bound `powerBlastPhase1LmmseErrProb K D S < 1` for all `K ≥ 1`, `D ≥ 2`, and
`S > 0`. -/
theorem powerBlastPhase1LmmseErrProb_lt_one {K D : ℕ} (hK : 1 ≤ K) (_hD : 2 ≤ D)
    {S : ℝ} (_hS : 0 < S) :
    powerBlastPhase1LmmseErrProb K D S < 1 :=
  powerBlastPhase1LmmseErrProb_lt_one_all hK D S

/-- The LMMSE-initialized `(D - 1)`-round Schalkwijk–Kailath phase achieves effective SNR
`(1 + S) ^ (D - 1) - 1`. -/
theorem powerBlastPhase1_lmmse_effSnr_eq (S : ℝ) (D : ℕ) :
    InformationTheory.effectiveSnrLMMSE S (D - 1) = (1 + S) ^ (D - 1) - 1 :=
  InformationTheory.effectiveSnrLMMSE_def S (D - 1)

/-- The LMMSE-initialized `(D - 1)`-round Phase 1 (`skLmmseCode` at `D - 1`) achieves exact
block error probability `powerBlastPhase1LmmseErrProb K D (P / vff)` with effective SNR
`(1 + P / vff) ^ (D - 1) - 1`. -/
theorem powerBlastPhase1_lmmse_error_prob_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (skLmmseCode K (D - 1) P vff).blockErrorProb vff =
      powerBlastPhase1LmmseErrProb K D (P / vff) := by
  rw [skLmmse_rescaled_error_prob_eq hK (by omega : 1 ≤ D - 1) hP hvff,
    powerBlastPhase1LmmseErrProb_def]

/-- For `D ≥ 3` and `S > 0`, the LMMSE-initialized Phase 1 achieves strictly lower symbol error
probability than the MVUE-initialized Phase-1 approximation `powerBlastPhase1ErrProb K D S`. -/
theorem powerBlastPhase1LmmseErrProb_lt_mvue {K D : ℕ} (hK : 1 ≤ K) (hD : 3 ≤ D)
    {S : ℝ} (hS : 0 < S) :
    powerBlastPhase1LmmseErrProb K D S < powerBlastPhase1ErrProb K D S := by
  rw [powerBlastPhase1LmmseErrProb_def, powerBlastPhase1ErrProb_def]
  have hsnr : S * (1 + S) ^ (D - 2) < (1 + S) ^ (D - 1) - 1 := by
    have hlt := InformationTheory.effectiveSnrMVUE_lt_effectiveSnrLMMSE hS (by omega : 2 ≤ D - 1)
    rw [InformationTheory.effectiveSnrMVUE_def, InformationTheory.effectiveSnrLMMSE_def] at hlt
    have hsub : (D - 1) - 1 = D - 2 := by omega
    rwa [hsub] at hlt
  have hden : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  have hrad_nonneg : 0 ≤ 3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1) := by positivity
  have hrad_lt :
      3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1) <
        3 * ((1 + S) ^ (D - 1) - 1) / ((2 : ℝ) ^ (2 * K) - 1) := by
    have hmul : 3 * (S * (1 + S) ^ (D - 2)) < 3 * ((1 + S) ^ (D - 1) - 1) :=
      mul_lt_mul_of_pos_left hsnr (by norm_num)
    simpa [mul_assoc] using div_lt_div_of_pos_right hmul hden
  have hq_lt :
      gaussianQ (√(3 * ((1 + S) ^ (D - 1) - 1) / ((2 : ℝ) ^ (2 * K) - 1))) <
        gaussianQ (√(3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1))) :=
    strictAnti_gaussianQ (Real.sqrt_lt_sqrt hrad_nonneg hrad_lt)
  exact mul_lt_mul_of_pos_left hq_lt (mul_pos two_pos (one_sub_inv_two_pow_pos hK))

/-- For `D ≥ 3`, `K ≥ 1`, `P > 0`, and `vff > 0`, the LMMSE-initialized `(D - 1)`-round Phase 1
(`skLmmseCode K (D - 1) P vff`) achieves strictly lower block error probability than
`powerBlastPhase1ErrProb K D (P / vff)`. -/
theorem powerBlastPhase1_lmmseCode_error_prob_lt {K D : ℕ} (hK : 1 ≤ K) (hD : 3 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (skLmmseCode K (D - 1) P vff).blockErrorProb vff <
      powerBlastPhase1ErrProb K D (P / vff) := by
  rw [powerBlastPhase1_lmmse_error_prob_eq hK (by omega : 2 ≤ D) hP hvff]
  exact powerBlastPhase1LmmseErrProb_lt_mvue hK hD (div_pos hP (NNReal.coe_pos.mpr hvff))

/-! ### Final-round ternary transmit power normalization -/

/-- Unit-variance ternary final-round transmit signal `x_D = √(P / p₁) * u` for integer index
difference `u : ℤ`. -/
noncomputable def powerBlastRoundDTx (P p₁ : ℝ) (u : ℤ) : ℝ :=
  √(P / p₁) * u

/-- Definitional unfolding of `powerBlastRoundDTx`. -/
theorem powerBlastRoundDTx_def (P p₁ : ℝ) (u : ℤ) :
    powerBlastRoundDTx P p₁ u = √(P / p₁) * u := rfl

/-- Unnormalized final-round ternary transmit signal `x_D = √P * u / √vff` scaled by forward
noise standard deviation `√vff` rather than prior standard deviation `√p₁`. -/
noncomputable def printedAlg2RoundDTx (P vff : ℝ) (u : ℤ) : ℝ :=
  √P * u / √vff

/-- Definitional unfolding of `printedAlg2RoundDTx`. -/
theorem printedAlg2RoundDTx_def (P vff : ℝ) (u : ℤ) :
    printedAlg2RoundDTx P vff u = √P * u / √vff := rfl

/-- Under the symmetric ternary prior `{p₁ / 2, 1 - p₁, p₁ / 2}`, `powerBlastRoundDTx`
achieves exact second moment `P` for all `0 ≤ P` and `0 < p₁`. -/
theorem powerBlastRoundDTx_second_moment {P p₁ : ℝ} (hP : 0 ≤ P) (hp₁ : 0 < p₁) :
    (1 - p₁) * powerBlastRoundDTx P p₁ 0 ^ 2 +
      (p₁ / 2) * powerBlastRoundDTx P p₁ 1 ^ 2 +
      (p₁ / 2) * powerBlastRoundDTx P p₁ (-1) ^ 2 = P := by
  simp only [powerBlastRoundDTx_def, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Int.cast_one, mul_one, Int.cast_neg, mul_neg, neg_sq]
  rw [Real.sq_sqrt (div_nonneg hP hp₁.le)]
  have hp₁_ne : p₁ ≠ 0 := hp₁.ne'
  field_simp
  ring

/-- Under the symmetric ternary prior `{p₁ / 2, 1 - p₁, p₁ / 2}`, the signal
`printedAlg2RoundDTx P vff u` has second moment `(P / vff) * p₁`. -/
theorem printedAlg2RoundDTx_second_moment {P vff : ℝ} (hP : 0 ≤ P) (hvff : 0 ≤ vff) (p₁ : ℝ) :
    (1 - p₁) * printedAlg2RoundDTx P vff 0 ^ 2 +
      (p₁ / 2) * printedAlg2RoundDTx P vff 1 ^ 2 +
      (p₁ / 2) * printedAlg2RoundDTx P vff (-1) ^ 2 = (P / vff) * p₁ := by
  simp only [printedAlg2RoundDTx_def, Int.cast_zero, mul_zero, zero_div, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Int.cast_one, mul_one, Int.cast_neg,
    mul_neg, neg_div, neg_sq, div_pow, Real.sq_sqrt hP, Real.sq_sqrt hvff]
  ring

/-- Whenever `P > 0`, `vff > 0`, and `p₁ ≠ vff`, the signal `printedAlg2RoundDTx P vff` violates
the per-round power budget `P` under the symmetric ternary prior `{p₁ / 2, 1 - p₁, p₁ / 2}`. -/
theorem printedAlg2RoundDTx_second_moment_ne {P vff p₁ : ℝ} (hP : 0 < P) (hvff : 0 < vff)
    (hne : p₁ ≠ vff) :
    (1 - p₁) * printedAlg2RoundDTx P vff 0 ^ 2 +
      (p₁ / 2) * printedAlg2RoundDTx P vff 1 ^ 2 +
      (p₁ / 2) * printedAlg2RoundDTx P vff (-1) ^ 2 ≠ P := by
  rw [printedAlg2RoundDTx_second_moment hP.le hvff.le p₁]
  intro heq
  have hvff_ne : vff ≠ 0 := hvff.ne'
  have hmul : P * p₁ = P * vff := by
    calc
      P * p₁ = (P / vff) * p₁ * vff := by field_simp
      _ = P * vff := by rw [heq]
  exact hne (mul_left_cancel₀ hP.ne' hmul)

/-! ### Phase-2 ternary MAP error probability and Chernoff bound -/

/-- Normalized Phase-2 ternary MAP decision threshold
$$\gamma = \frac{1}{2\sqrt{p_{SK}}} + \frac{\sqrt{p_{SK}}}{S}
  \log\!\left(\frac{2(1 - p_{SK})}{p_{SK}}\right)$$
for rate-$K/D$ PowerBlast at average linear SNR $S$. -/
noncomputable def powerBlastThreshold (K D : ℕ) (S : ℝ) : ℝ :=
  InformationTheory.ternaryMapThreshold (powerBlastPhase1ErrProb K D S) S

/-- Definitional unfolding of `powerBlastThreshold`. -/
theorem powerBlastThreshold_def (K D : ℕ) (S : ℝ) :
    powerBlastThreshold K D S =
      InformationTheory.ternaryMapThreshold (powerBlastPhase1ErrProb K D S) S := rfl

/-- Strict positivity of `powerBlastThreshold K D S` when `K ≥ 1`, `S > 0`, and
`powerBlastPhase1ErrProb K D S ≤ 2 / 3`. -/
theorem powerBlastThreshold_pos_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K) {S : ℝ} (hS : 0 < S)
    (hp : powerBlastPhase1ErrProb K D S ≤ 2 / 3) :
    0 < powerBlastThreshold K D S :=
  InformationTheory.ternaryMapThreshold_pos_of_le_two_thirds
    (powerBlastPhase1ErrProb_pos hK D S) hp hS

/-- True Phase-2 ternary MAP symbol error probability
`InformationTheory.ternaryMapErrProb (powerBlastPhase1ErrProb K D S) S` in the final round of
MVUE-approximated PowerBlast. -/
noncomputable def powerBlastMapErrProb (K D : ℕ) (S : ℝ) : ℝ :=
  InformationTheory.ternaryMapErrProb (powerBlastPhase1ErrProb K D S) S

/-- Definitional unfolding of `powerBlastMapErrProb`. -/
theorem powerBlastMapErrProb_def (K D : ℕ) (S : ℝ) :
    powerBlastMapErrProb K D S =
      InformationTheory.ternaryMapErrProb (powerBlastPhase1ErrProb K D S) S := rfl

/-- Alternative Phase-2 Gaussian-tail expression replacing `1 / √p_{SK}` by `1 / p_{SK}` in
the argument `(1 / p_{SK} - γ) * √S`. -/
noncomputable def printedPowerBlastErrProb (K D : ℕ) (S : ℝ) : ℝ :=
  2 * (1 - powerBlastPhase1ErrProb K D S) * gaussianQ (powerBlastThreshold K D S * √S) +
    powerBlastPhase1ErrProb K D S *
      gaussianQ ((1 / powerBlastPhase1ErrProb K D S - powerBlastThreshold K D S) * √S)

/-- Definitional unfolding of `printedPowerBlastErrProb`. -/
theorem printedPowerBlastErrProb_def (K D : ℕ) (S : ℝ) :
    printedPowerBlastErrProb K D S =
      2 * (1 - powerBlastPhase1ErrProb K D S) * gaussianQ (powerBlastThreshold K D S * √S) +
        powerBlastPhase1ErrProb K D S *
          gaussianQ ((1 / powerBlastPhase1ErrProb K D S - powerBlastThreshold K D S) * √S) :=
  rfl

/-- Exact Phase-2 ternary MAP symbol error probability for rate-$K/D$ MVUE-approximated
PowerBlast: for `K ≥ 1`, `D : ℕ`, `S > 0`, and `0 < powerBlastThreshold K D S`,
$$p_{PB} = 2(1 - p_{SK})\, Q(\gamma \sqrt{S})
  + p_{SK}\, Q\!\left(\left(\frac{1}{\sqrt{p_{SK}}} - \gamma\right) \sqrt{S}\right).$$ -/
theorem powerBlast_theorem1_repaired {K D : ℕ} (hK : 1 ≤ K) {S : ℝ} (hS : 0 < S)
    (hγ : 0 < powerBlastThreshold K D S) :
    powerBlastMapErrProb K D S =
      2 * (1 - powerBlastPhase1ErrProb K D S) * gaussianQ (powerBlastThreshold K D S * √S) +
        powerBlastPhase1ErrProb K D S *
          gaussianQ ((1 / √(powerBlastPhase1ErrProb K D S) - powerBlastThreshold K D S) * √S) :=
  InformationTheory.ternaryMapErrProb_eq
    (powerBlastPhase1ErrProb_pos hK D S) (powerBlastPhase1ErrProb_lt_one hK D hS) hS hγ

/-- Exact Phase-2 ternary MAP symbol error probability in the regime
`powerBlastPhase1ErrProb K D S ≤ 2 / 3`, where threshold positivity holds automatically. -/
theorem powerBlast_theorem1_repaired_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K)
    {S : ℝ} (hS : 0 < S) (hp : powerBlastPhase1ErrProb K D S ≤ 2 / 3) :
    powerBlastMapErrProb K D S =
      2 * (1 - powerBlastPhase1ErrProb K D S) * gaussianQ (powerBlastThreshold K D S * √S) +
        powerBlastPhase1ErrProb K D S *
          gaussianQ ((1 / √(powerBlastPhase1ErrProb K D S) - powerBlastThreshold K D S) * √S) :=
  powerBlast_theorem1_repaired hK hS (powerBlastThreshold_pos_of_le_two_thirds hK hS hp)

private lemma ternaryMapErrProb_chernoff_aux {p S : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hS : 0 < S)
    (hγ0 : 0 < InformationTheory.ternaryMapThreshold p S)
    (hγ1 : InformationTheory.ternaryMapThreshold p S ≤ 1 / √p) :
    InformationTheory.ternaryMapErrProb p S ≤
      √(2 * p * (1 - p)) * Real.exp (-S / (8 * p)) := by
  rw [InformationTheory.ternaryMapErrProb_eq hp0 hp1 hS hγ0]
  set γ : ℝ := InformationTheory.ternaryMapThreshold p S
  have hsS_pos : 0 < √S := Real.sqrt_pos.mpr hS
  have hsp_pos : 0 < √p := Real.sqrt_pos.mpr hp0
  have harg1 : 0 ≤ γ * √S := mul_nonneg hγ0.le hsS_pos.le
  have harg2 : 0 ≤ (1 / √p - γ) * √S := mul_nonneg (sub_nonneg.mpr hγ1) hsS_pos.le
  have hq1 := gaussianQ_le_half_mul_exp_neg_sq_div_two harg1
  have hq2 := gaussianQ_le_half_mul_exp_neg_sq_div_two harg2
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set L : ℝ := Real.log (2 * (1 - p) / p)
  set δ : ℝ := (√p / S) * L
  have hγ_eq : γ = 1 / (2 * √p) + δ := by
    dsimp only [γ, δ, L]
    rw [InformationTheory.ternaryMapThreshold_def]
  have hcomp_eq : 1 / √p - γ = 1 / (2 * √p) - δ := by
    rw [hγ_eq]
    ring
  have hsS_sq : √S ^ 2 = S := Real.sq_sqrt hS.le
  have hsp_sq : √p ^ 2 = p := Real.sq_sqrt hp0.le
  have hcross : (δ / √p) * S / 2 = L / 2 := by
    dsimp only [δ]
    have hS_ne : S ≠ 0 := hS.ne'
    have hsp_ne : √p ≠ 0 := hsp_pos.ne'
    field_simp
  have hexp1 : -(γ * √S) ^ 2 / 2 = -S / (8 * p) + (-L / 2) + (-S * δ ^ 2 / 2) := by
    rw [hγ_eq, mul_pow, hsS_sq]
    have h1 : (1 / (2 * √p) + δ) ^ 2 = 1 / (4 * √p ^ 2) + δ / √p + δ ^ 2 := by ring
    rw [h1, hsp_sq]
    calc
      -((1 / (4 * p) + δ / √p + δ ^ 2) * S) / 2
        = -S / (8 * p) - (δ / √p) * S / 2 + (-S * δ ^ 2 / 2) := by ring
      _ = -S / (8 * p) + (-L / 2) + (-S * δ ^ 2 / 2) := by rw [hcross]; ring
  have hexp2 : -((1 / √p - γ) * √S) ^ 2 / 2 = -S / (8 * p) + (L / 2) + (-S * δ ^ 2 / 2) := by
    rw [hcomp_eq, mul_pow, hsS_sq]
    have h1 : (1 / (2 * √p) - δ) ^ 2 = 1 / (4 * √p ^ 2) - δ / √p + δ ^ 2 := by ring
    rw [h1, hsp_sq]
    calc
      -((1 / (4 * p) - δ / √p + δ ^ 2) * S) / 2
        = -S / (8 * p) + (δ / √p) * S / 2 + (-S * δ ^ 2 / 2) := by ring
      _ = -S / (8 * p) + (L / 2) + (-S * δ ^ 2 / 2) := by rw [hcross]
  set E : ℝ := Real.exp (L / 2)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_sq : E ^ 2 = 2 * (1 - p) / p := by
    dsimp only [E, L]
    rw [sq, ← Real.exp_add, show Real.log (2 * (1 - p) / p) / 2 +
      Real.log (2 * (1 - p) / p) / 2 = Real.log (2 * (1 - p) / p) by ring]
    exact Real.exp_log (by positivity)
  have hE_inv : Real.exp (-L / 2) = E⁻¹ := by
    dsimp only [E]
    rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg]
  have hpre1 : (1 - p) * E⁻¹ = √(p * (1 - p) / 2) := by
    have hnn : 0 ≤ (1 - p) * E⁻¹ := mul_nonneg h1p.le (inv_nonneg.mpr hE_pos.le)
    rw [← Real.sqrt_sq hnn, mul_pow, inv_pow, hE_sq]
    congr 1
    have hp_ne : p ≠ 0 := hp0.ne'
    have h1p_ne : 1 - p ≠ 0 := h1p.ne'
    field_simp
  have hpre2 : (p / 2) * E = √(p * (1 - p) / 2) := by
    have hnn : 0 ≤ (p / 2) * E := mul_nonneg (by positivity) hE_pos.le
    rw [← Real.sqrt_sq hnn, mul_pow, hE_sq]
    congr 1
    have hp_ne : p ≠ 0 := hp0.ne'
    field_simp
  have htail_le : Real.exp (-S * δ ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg δ])
  have hdouble : 2 * √(p * (1 - p) / 2) = √(2 * p * (1 - p)) := by
    have hnn : 0 ≤ 2 * √(p * (1 - p) / 2) := by positivity
    rw [← Real.sqrt_sq hnn, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  have hbound :
      2 * (1 - p) * gaussianQ (γ * √S) + p * gaussianQ ((1 / √p - γ) * √S) ≤
        2 * (1 - p) * ((1 / 2) * Real.exp (-(γ * √S) ^ 2 / 2)) +
          p * ((1 / 2) * Real.exp (-((1 / √p - γ) * √S) ^ 2 / 2)) := by
    have h1 : 2 * (1 - p) * gaussianQ (γ * √S) ≤
        2 * (1 - p) * ((1 / 2) * Real.exp (-(γ * √S) ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hq1 (by linarith)
    have h2 : p * gaussianQ ((1 / √p - γ) * √S) ≤
        p * ((1 / 2) * Real.exp (-((1 / √p - γ) * √S) ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hq2 hp0.le
    linarith
  refine hbound.trans ?_
  rw [hexp1, hexp2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, hE_inv]
  have hfact :
      2 * (1 - p) * ((1 / 2) * (Real.exp (-S / (8 * p)) * E⁻¹ * Real.exp (-S * δ ^ 2 / 2))) +
        p * ((1 / 2) * (Real.exp (-S / (8 * p)) * E * Real.exp (-S * δ ^ 2 / 2))) =
        ((1 - p) * E⁻¹ + (p / 2) * E) * Real.exp (-S / (8 * p)) * Real.exp (-S * δ ^ 2 / 2) := by
    ring
  rw [hfact, hpre1, hpre2, ← two_mul, hdouble]
  have hprod_nn : 0 ≤ √(2 * p * (1 - p)) * Real.exp (-S / (8 * p)) := by positivity
  calc
    √(2 * p * (1 - p)) * Real.exp (-S / (8 * p)) * Real.exp (-S * δ ^ 2 / 2)
      ≤ √(2 * p * (1 - p)) * Real.exp (-S / (8 * p)) * 1 :=
        mul_le_mul_of_nonneg_left htail_le hprod_nn
    _ = √(2 * p * (1 - p)) * Real.exp (-S / (8 * p)) := mul_one _

/-- Exponential Chernoff bound for MVUE-approximated PowerBlast: for `K ≥ 1`, `D : ℕ`, `S > 0`,
and `0 < powerBlastThreshold K D S < 1 / √(powerBlastPhase1ErrProb K D S)`,
$$p_{PB} \le \sqrt{2 p_{SK}(1 - p_{SK})} \exp\!\left(-\frac{S}{8 p_{SK}}\right).$$ -/
theorem powerBlast_chernoff_bound {K D : ℕ} (hK : 1 ≤ K) {S : ℝ} (hS : 0 < S)
    (hγ0 : 0 < powerBlastThreshold K D S)
    (hγ1 : powerBlastThreshold K D S < 1 / √(powerBlastPhase1ErrProb K D S)) :
    powerBlastMapErrProb K D S ≤
      √(2 * powerBlastPhase1ErrProb K D S * (1 - powerBlastPhase1ErrProb K D S)) *
        Real.exp (-S / (8 * powerBlastPhase1ErrProb K D S)) :=
  ternaryMapErrProb_chernoff_aux
    (powerBlastPhase1ErrProb_pos hK D S) (powerBlastPhase1ErrProb_lt_one hK D hS) hS hγ0 hγ1.le

/-- Exponential Chernoff bound for MVUE-approximated PowerBlast in the `p_{SK} ≤ 2 / 3` regime:
when `powerBlastPhase1ErrProb K D S ≤ 2 / 3` and
`powerBlastThreshold K D S ≤ 1 / √(powerBlastPhase1ErrProb K D S)`, threshold positivity holds
automatically and the Chernoff bound holds unconditionally on the lower threshold endpoint. -/
theorem powerBlast_chernoff_bound_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K)
    {S : ℝ} (hS : 0 < S) (hp : powerBlastPhase1ErrProb K D S ≤ 2 / 3)
    (hγ1 : powerBlastThreshold K D S ≤ 1 / √(powerBlastPhase1ErrProb K D S)) :
    powerBlastMapErrProb K D S ≤
      √(2 * powerBlastPhase1ErrProb K D S * (1 - powerBlastPhase1ErrProb K D S)) *
        Real.exp (-S / (8 * powerBlastPhase1ErrProb K D S)) :=
  ternaryMapErrProb_chernoff_aux
    (powerBlastPhase1ErrProb_pos hK D S) (powerBlastPhase1ErrProb_lt_one hK D hS) hS
    (powerBlastThreshold_pos_of_le_two_thirds hK hS hp) hγ1

/-- Strict underestimation showing that `printedPowerBlastErrProb K D S` (with `1 / p_{SK}`)
strictly underestimates the true ternary MAP error probability `powerBlastMapErrProb K D S`
whenever `K ≥ 1`, `D : ℕ`, `S > 0`, and `0 < powerBlastThreshold K D S`. -/
theorem printedPowerBlastErrProb_lt_repaired {K D : ℕ} (hK : 1 ≤ K)
    {S : ℝ} (hS : 0 < S) (hγ : 0 < powerBlastThreshold K D S) :
    printedPowerBlastErrProb K D S < powerBlastMapErrProb K D S :=
  ternaryMapErrProb_inv_arg_lt
    (powerBlastPhase1ErrProb_pos hK D S) (powerBlastPhase1ErrProb_lt_one hK D hS) hS hγ

/-- Strict underestimation `printedPowerBlastErrProb K D S < powerBlastMapErrProb K D S` in the
regime `powerBlastPhase1ErrProb K D S ≤ 2 / 3`. -/
theorem printedPowerBlastErrProb_lt_repaired_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K)
    {S : ℝ} (hS : 0 < S) (hp : powerBlastPhase1ErrProb K D S ≤ 2 / 3) :
    printedPowerBlastErrProb K D S < powerBlastMapErrProb K D S :=
  printedPowerBlastErrProb_lt_repaired hK hS (powerBlastThreshold_pos_of_le_two_thirds hK hS hp)

/-- At the canonical rate-`3/9` operating point (`K = 3`, `D = 9`, `S = 1`), the Phase-1 error
probability satisfies `powerBlastPhase1ErrProb 3 9 1 ≤ 2 / 3`. -/
theorem powerBlastPhase1ErrProb_rate_3_9_le :
    powerBlastPhase1ErrProb 3 9 1 ≤ 2 / 3 := by
  rw [powerBlastPhase1ErrProb_def]
  have hrad : (6 : ℝ) ≤
      3 * (1 : ℝ) * (1 + (1 : ℝ)) ^ (9 - 2) / ((2 : ℝ) ^ (2 * 3) - 1) := by
    norm_num
  have hsqrt : √6 ≤
      √(3 * (1 : ℝ) * (1 + (1 : ℝ)) ^ (9 - 2) / ((2 : ℝ) ^ (2 * 3) - 1)) :=
    Real.sqrt_le_sqrt hrad
  have hq_mono :
      gaussianQ (√(3 * (1 : ℝ) * (1 + (1 : ℝ)) ^ (9 - 2) / ((2 : ℝ) ^ (2 * 3) - 1))) ≤
        gaussianQ (√6) :=
    antitone_gaussianQ hsqrt
  have hchernoff : gaussianQ (√6) ≤ (1 / 2) * Real.exp (-(√6) ^ 2 / 2) :=
    gaussianQ_le_half_mul_exp_neg_sq_div_two (Real.sqrt_nonneg 6)
  have hexp_lb : (17 : ℝ) / 2 ≤ Real.exp 3 := by
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  have hexp_ub : Real.exp (-3) ≤ 2 / 17 := by
    have hprod : Real.exp 3 * Real.exp (-3) = 1 := by
      rw [← Real.exp_add, show (3 : ℝ) + (-3) = 0 by ring, Real.exp_zero]
    have he_pos : 0 < Real.exp (-3) := Real.exp_pos _
    nlinarith
  have hsq6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [hsq6, show -(6 : ℝ) / 2 = -3 by ring] at hchernoff
  have hq_ub :
      gaussianQ (√(3 * (1 : ℝ) * (1 + (1 : ℝ)) ^ (9 - 2) / ((2 : ℝ) ^ (2 * 3) - 1))) ≤
        1 / 17 := by
    linarith
  have hcoeff : 2 * (1 - (2 : ℝ)⁻¹ ^ 3) = 7 / 4 := by norm_num
  rw [hcoeff]
  linarith

/-- Strict positivity of the MAP decision threshold `powerBlastThreshold 3 9 1` at rate `3/9`
(`S = 1`). -/
theorem powerBlastThreshold_rate_3_9_pos : 0 < powerBlastThreshold 3 9 1 :=
  powerBlastThreshold_pos_of_le_two_thirds (by decide) one_pos powerBlastPhase1ErrProb_rate_3_9_le

/-- Concrete rate-`3/9` witness (`K = 3`, `D = 9`, `S = 1`) demonstrating that
`printedPowerBlastErrProb 3 9 1 < powerBlastMapErrProb 3 9 1`. -/
theorem printedPowerBlastErrProb_lt_repaired_rate_3_9 :
    printedPowerBlastErrProb 3 9 1 < powerBlastMapErrProb 3 9 1 :=
  printedPowerBlastErrProb_lt_repaired (by decide) one_pos powerBlastThreshold_rate_3_9_pos

/-- Concrete rate-`3/9` witness (`K = 3`, `D = 9`, `P = 1`, `vff = 1`) demonstrating that
`printedAlg2RoundDTx 1 1` fails to have unit second moment under the canonical Phase-1 error
probability `powerBlastPhase1ErrProb 3 9 1`. -/
theorem printedAlg2RoundDTx_rate_3_9_second_moment_ne :
    let p₁ := powerBlastPhase1ErrProb 3 9 1
    (1 - p₁) * printedAlg2RoundDTx 1 1 0 ^ 2 +
      (p₁ / 2) * printedAlg2RoundDTx 1 1 1 ^ 2 +
      (p₁ / 2) * printedAlg2RoundDTx 1 1 (-1) ^ 2 ≠ 1 :=
  printedAlg2RoundDTx_second_moment_ne one_pos one_pos
    (by linarith [powerBlastPhase1ErrProb_rate_3_9_le])

/-! ### LMMSE-initialized PowerBlast Phase-2 MAP error probability -/

/-- Normalized Phase-2 ternary MAP decision threshold for LMMSE-initialized PowerBlast with
Phase-1 error probability `powerBlastPhase1LmmseErrProb K D S`. -/
noncomputable def powerBlastLmmseThreshold (K D : ℕ) (S : ℝ) : ℝ :=
  InformationTheory.ternaryMapThreshold (powerBlastPhase1LmmseErrProb K D S) S

/-- Definitional unfolding of `powerBlastLmmseThreshold`. -/
theorem powerBlastLmmseThreshold_def (K D : ℕ) (S : ℝ) :
    powerBlastLmmseThreshold K D S =
      InformationTheory.ternaryMapThreshold (powerBlastPhase1LmmseErrProb K D S) S := rfl

/-- Strict positivity of `powerBlastLmmseThreshold K D S` when `K ≥ 1`, `S > 0`, and
`powerBlastPhase1LmmseErrProb K D S ≤ 2 / 3`. -/
theorem powerBlastLmmseThreshold_pos_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K) {S : ℝ} (hS : 0 < S)
    (hp : powerBlastPhase1LmmseErrProb K D S ≤ 2 / 3) :
    0 < powerBlastLmmseThreshold K D S :=
  InformationTheory.ternaryMapThreshold_pos_of_le_two_thirds
    (powerBlastPhase1LmmseErrProb_pos hK D S) hp hS

/-- Phase-2 ternary MAP symbol error probability for LMMSE-initialized PowerBlast. -/
noncomputable def powerBlastLmmseMapErrProb (K D : ℕ) (S : ℝ) : ℝ :=
  InformationTheory.ternaryMapErrProb (powerBlastPhase1LmmseErrProb K D S) S

/-- Definitional unfolding of `powerBlastLmmseMapErrProb`. -/
theorem powerBlastLmmseMapErrProb_def (K D : ℕ) (S : ℝ) :
    powerBlastLmmseMapErrProb K D S =
      InformationTheory.ternaryMapErrProb (powerBlastPhase1LmmseErrProb K D S) S := rfl

/-- Exact Gaussian-tail Phase-2 error formula for LMMSE-initialized PowerBlast whenever
`0 < powerBlastLmmseThreshold K D S`. -/
theorem powerBlast_lmmse_theorem1 {K D : ℕ} (hK : 1 ≤ K) {S : ℝ} (hS : 0 < S)
    (hγ : 0 < powerBlastLmmseThreshold K D S) :
    powerBlastLmmseMapErrProb K D S =
      2 * (1 - powerBlastPhase1LmmseErrProb K D S) *
          gaussianQ (powerBlastLmmseThreshold K D S * √S) +
        powerBlastPhase1LmmseErrProb K D S *
          gaussianQ ((1 / √(powerBlastPhase1LmmseErrProb K D S) -
            powerBlastLmmseThreshold K D S) * √S) :=
  InformationTheory.ternaryMapErrProb_eq
    (powerBlastPhase1LmmseErrProb_pos hK D S)
    (powerBlastPhase1LmmseErrProb_lt_one_all hK D S) hS hγ

/-- Exact Gaussian-tail Phase-2 error formula for LMMSE-initialized PowerBlast in the regime
`powerBlastPhase1LmmseErrProb K D S ≤ 2 / 3`. -/
theorem powerBlast_lmmse_theorem1_of_le_two_thirds {K D : ℕ} (hK : 1 ≤ K)
    {S : ℝ} (hS : 0 < S) (hp : powerBlastPhase1LmmseErrProb K D S ≤ 2 / 3) :
    powerBlastLmmseMapErrProb K D S =
      2 * (1 - powerBlastPhase1LmmseErrProb K D S) *
          gaussianQ (powerBlastLmmseThreshold K D S * √S) +
        powerBlastPhase1LmmseErrProb K D S *
          gaussianQ ((1 / √(powerBlastPhase1LmmseErrProb K D S) -
            powerBlastLmmseThreshold K D S) * √S) :=
  powerBlast_lmmse_theorem1 hK hS (powerBlastLmmseThreshold_pos_of_le_two_thirds hK hS hp)

/-- Exponential Chernoff upper bound for LMMSE-initialized PowerBlast. -/
theorem powerBlast_lmmse_chernoff_bound {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) {S : ℝ} (hS : 0 < S)
    (hγ0 : 0 < powerBlastLmmseThreshold K D S)
    (hγ1 : powerBlastLmmseThreshold K D S ≤ 1 / √(powerBlastPhase1LmmseErrProb K D S)) :
    powerBlastLmmseMapErrProb K D S ≤
      √(2 * powerBlastPhase1LmmseErrProb K D S * (1 - powerBlastPhase1LmmseErrProb K D S)) *
        Real.exp (-S / (8 * powerBlastPhase1LmmseErrProb K D S)) :=
  ternaryMapErrProb_chernoff_aux
    (powerBlastPhase1LmmseErrProb_pos hK D S) (powerBlastPhase1LmmseErrProb_lt_one hK hD hS)
    hS hγ0 hγ1

end Papers.arxiv_2403_10751
