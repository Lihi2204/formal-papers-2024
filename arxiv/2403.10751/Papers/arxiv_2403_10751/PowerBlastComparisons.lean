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
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2403_10751.GallagerNakiboglu
public import Papers.arxiv_2403_10751.PowerBlast

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PowerBlast Comparisons Against SK and Gallager–Nakiboğlu Schemes

Formalization of the Section IV (`powerblast.tex`) analytical comparisons between PowerBlast,
Schalkwijk–Kailath (SK), and Gallager–Nakiboğlu (GN) from Ankireddy, Narayanan, and Kim,
*LightCode: Light Analytical and Neural Codes for Channels with Feedback* (`arXiv:2403.10751v1`).

## Main declarations

- **Linear-feedback effective SNR comparison**: `powerBlast_effectiveSnr_sub_gn` and
  `powerBlast_effectiveSnr_gt_gn` (`D`-round LMMSE `(1 + S) ^ D - 1` vs. MVUE
  `S * (1 + S) ^ (D - 1)`).
- **Phase-1 comparison between PowerBlast and GN**:
  - At `D = 2`: `powerBlast_phase1_eq_gnPhase1_two` (all three Phase-1 expressions agree).
  - For `D ≥ 3`, `S > 0`: `gnPhase1_effSnr_gt_mvue` and `gnPhase1_lt_powerBlast_mvue_phase1`
    showing that GN's `(D - 1)`-round Phase 1 strictly outperforms the MVUE-approximated SK
    Phase 1 of Theorem 1 Eq. (14) and Eq. (16).
  - For `D ≥ 3`, `1 / ((D : ℝ) - 1) ≤ S`: `gnPhase1_effSnr_lt_lmmse` and
    `powerBlast_lmmse_phase1_lt_gnPhase1` showing that Algorithm 2's LMMSE-initialized SK Phase 1
    strictly outperforms GN's Phase 1 throughout the positive Elias-power regime.
- **High-SNR error-exponent dominance over SK**: `powerBlast_exponent_dominates_sk` and
  `powerBlast_exponent_sub_sk_tendsto_atTop` showing that PowerBlast's Phase-2 exponent
  `S / (8 * p_{SK})` dominates $D$-round SK's Gaussian exponent
  `3 * S * (1 + S)^(D - 1) / (2 * (2^(2K) - 1))` both in ratio and difference as `S → +∞`.

## Source correspondence

- Section IV (`powerblast.tex`, Theorem 1 Eqs. (13)–(14) at lines 88–93, proof Eqs. (15)–(17),
  comparison remarks at lines 128–139, & Fig. 2 `\label{fig:bler_gn_vs_pb}`):
  `powerBlast_effectiveSnr_sub_gn`, `powerBlast_effectiveSnr_gt_gn`,
  `powerBlast_phase1_eq_gnPhase1_two`, `gnPhase1_effSnr_gt_mvue`,
  `gnPhase1_lt_powerBlast_mvue_phase1`, `gnPhase1_effSnr_lt_lmmse`,
  `powerBlast_lmmse_phase1_lt_gnPhase1`, `powerBlast_exponent_dominates_sk`,
  `powerBlast_exponent_sub_sk_tendsto_atTop`.

## Formalization Notes

- **Section IV (`powerblast.tex`, Theorem 1 Eq. (14) at line 92 vs. comparison remarks at line
  131)**:
  Line 131 compares $D$-round effective SNRs $S(1 + S)^{D - 1}$ for GN versus $(1 + S)^D - 1$ for
  PowerBlast (`powerBlast_effectiveSnr_sub_gn`, `powerBlast_effectiveSnr_gt_gn`), whereas Theorem 1
  Eq. (14) (`powerblast.tex`, line 92) and Eq. (16) analyze PowerBlast's $(D - 1)$-round Phase 1
  via $p_{\mathrm{SK}}$ with MVUE effective SNR $S(1 + S)^{D - 2}$. For every $D \ge 3$, $K \ge 1$,
  and $S > 0$, GN's $(D - 1)$-round Phase-1 formula $p_{\mathrm{GN1}}$ (Section III-B, Eq. (10))
  has strictly higher effective SNR $(1 + S - 1/(D - 1))^{D - 1}$ and strictly lower error
  probability than $p_{\mathrm{SK}}$ (`gnPhase1_effSnr_gt_mvue`,
  `gnPhase1_lt_powerBlast_mvue_phase1`). When Algorithm 2's LMMSE-initialized $(D - 1)$-round SK
  Phase 1 (effective SNR $(1 + S)^{D - 1} - 1$) is used instead, PowerBlast strictly outperforms
  GN's Phase 1 for every $D \ge 3$, $K \ge 1$, and $S \ge 1 / (D - 1)$
  (`gnPhase1_effSnr_lt_lmmse`, `powerBlast_lmmse_phase1_lt_gnPhase1`).
-/

public section

open ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2403_10751

private lemma one_sub_inv_two_pow_pos {K : ℕ} (hK : 1 ≤ K) :
    0 < 1 - (2 : ℝ)⁻¹ ^ K := by
  have hlt : (2 : ℝ)⁻¹ ^ K < 1 := by
    calc
      (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hK
      _ < 1 := by norm_num
  linarith

private lemma two_pow_two_mul_sub_one_pos {K : ℕ} (hK : 1 ≤ K) :
    0 < (2 : ℝ) ^ (2 * K) - 1 := by
  have hlt : (1 : ℝ) < (2 : ℝ) ^ (2 * K) := one_lt_pow₀ (by norm_num) (by omega)
  linarith

/-- Exact effective-SNR gap between LMMSE-initialized feedback (used in PowerBlast's Phase 1) and
MVUE-initialized feedback over `D ≥ 1` rounds:
`effectiveSnrLMMSE S D - effectiveSnrMVUE S D = (1 + S) ^ (D - 1) - 1`. -/
theorem powerBlast_effectiveSnr_sub_gn (S : ℝ) {D : ℕ} (hD : 1 ≤ D) :
    InformationTheory.effectiveSnrLMMSE S D - InformationTheory.effectiveSnrMVUE S D =
      (1 + S) ^ (D - 1) - 1 :=
  InformationTheory.effectiveSnrLMMSE_sub_effectiveSnrMVUE S hD

/-- For `D ≥ 2` and `S > 0`, LMMSE-initialized linear feedback achieves strictly greater
effective SNR than MVUE-initialized feedback (`effectiveSnrMVUE S D < effectiveSnrLMMSE S D`). -/
theorem powerBlast_effectiveSnr_gt_gn {D : ℕ} (hD : 2 ≤ D) {S : ℝ} (hS : 0 < S) :
    InformationTheory.effectiveSnrMVUE S D < InformationTheory.effectiveSnrLMMSE S D :=
  InformationTheory.effectiveSnrMVUE_lt_effectiveSnrLMMSE hS hD

/-- At `D = 2` rounds (a 1-round Phase 1), MVUE-approximated PowerBlast Phase 1,
LMMSE-initialized PowerBlast Phase 1, and GN Phase 1 all have identical error probability. -/
theorem powerBlast_phase1_eq_gnPhase1_two (K : ℕ) (S : ℝ) :
    powerBlastPhase1ErrProb K 2 S = gnPhase1ErrProb K 2 S ∧
      powerBlastPhase1LmmseErrProb K 2 S = gnPhase1ErrProb K 2 S := by
  rw [powerBlastPhase1ErrProb_def, powerBlastPhase1LmmseErrProb_def, gnPhase1ErrProb_def]
  push_cast
  have h1 : 1 + S - 1 / ((2 : ℝ) - 1) = S := by ring
  have h2 : (1 + S) ^ (2 - 1) - 1 = S := by ring
  have h0 : 3 * S * (1 + S) ^ (2 - 2) = 3 * S := by norm_num
  rw [h0, h1, h2]
  norm_num

private lemma strict_bernoulli_ge_two {a : ℝ} (ha_ge : -1 ≤ a) (ha_ne : a ≠ 0) :
    ∀ k : ℕ, 1 + ((k + 2 : ℕ) : ℝ) * a < (1 + a) ^ (k + 2)
  | 0 => by
    have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
    push_cast
    nlinarith
  | k + 1 => by
    have ih := strict_bernoulli_ge_two ha_ge ha_ne k
    have hexp : (1 + a) ^ (k + 1 + 2) = (1 + a) ^ (k + 2) * (1 + a) := pow_succ (1 + a) (k + 2)
    rw [hexp]
    rcases lt_or_eq_of_le (by linarith : 0 ≤ 1 + a) with hpos | hzero
    · have hmul : (1 + ((k + 2 : ℕ) : ℝ) * a) * (1 + a) < (1 + a) ^ (k + 2) * (1 + a) :=
        mul_lt_mul_of_pos_right ih hpos
      have hsq : 0 ≤ ((k + 2 : ℕ) : ℝ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg a)
      push_cast at hmul hsq ⊢
      nlinarith
    · have ha_neg1 : a = -1 := by linarith
      subst ha_neg1
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      linarith

/-- For `D ≥ 3` and `S > 0`, GN's `(D - 1)`-round Phase-1 effective SNR
`(1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1)` strictly exceeds the MVUE-initialized SK Phase-1
effective SNR `S * (1 + S) ^ (D - 2)` by Bernoulli's inequality. -/
theorem gnPhase1_effSnr_gt_mvue {D : ℕ} (hD : 3 ≤ D) {S : ℝ} (hS : 0 < S) :
    S * (1 + S) ^ (D - 2) < (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) := by
  set n : ℕ := D - 1
  have hn : 2 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD_sub : (D : ℝ) - 1 = n := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  have h1S : 0 < 1 + S := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  set a : ℝ := -(1 / ((n : ℝ) * (1 + S)))
  have ha_ge : -1 ≤ a := by
    dsimp only [a]
    have hmul : (1 : ℝ) ≤ (n : ℝ) * (1 + S) := by nlinarith
    have hle : 1 / ((n : ℝ) * (1 + S)) ≤ 1 := (div_le_one (by positivity)).mpr hmul
    linarith
  have ha_ne : a ≠ 0 := by
    dsimp only [a]
    exact neg_ne_zero.mpr (by positivity)
  have hbern : 1 + (n : ℝ) * a < (1 + a) ^ n := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    rw [hk]
    exact strict_bernoulli_ge_two ha_ge ha_ne k
  have hbase_eq : 1 + a = (1 + S - 1 / ((D : ℝ) - 1)) / (1 + S) := by
    dsimp only [a]
    rw [hD_sub]
    field_simp
    ring
  have hrhs_eq : 1 + (n : ℝ) * a = S / (1 + S) := by
    dsimp only [a]
    field_simp
    ring
  rw [hbase_eq, hrhs_eq, div_pow] at hbern
  have hpow_pos : 0 < (1 + S) ^ n := pow_pos h1S n
  have hmul_lt : S * (1 + S) ^ (n - 1) < (1 + S - 1 / ((D : ℝ) - 1)) ^ n :=
    (div_lt_div_iff_of_pos_right hpow_pos).mp <| by
      calc
        S * (1 + S) ^ (n - 1) / (1 + S) ^ n = S / (1 + S) := by
          have hpow_succ : (1 + S) ^ n = (1 + S) ^ (n - 1) * (1 + S) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow_succ]
          field_simp
        _ < (1 + S - 1 / ((D : ℝ) - 1)) ^ n / (1 + S) ^ n := hbern
  have hn1 : n - 1 = D - 2 := by omega
  rwa [hn1] at hmul_lt

/-- For `D ≥ 3`, `K ≥ 1`, and `S > 0`, GN's `(D - 1)`-round Phase-1 error probability is strictly
smaller than the MVUE-approximated `powerBlastPhase1ErrProb K D S`. -/
theorem gnPhase1_lt_powerBlast_mvue_phase1 {K D : ℕ} (hK : 1 ≤ K) (hD : 3 ≤ D)
    {S : ℝ} (hS : 0 < S) :
    gnPhase1ErrProb K D S < powerBlastPhase1ErrProb K D S := by
  rw [gnPhase1ErrProb_def, powerBlastPhase1ErrProb_def]
  have hsnr := gnPhase1_effSnr_gt_mvue hD hS
  have hden : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  have hrad_nonneg : 0 ≤ 3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1) := by positivity
  have hrad_lt :
      3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1) <
        3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1) := by
    have hmul : 3 * (S * (1 + S) ^ (D - 2)) < 3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) :=
      mul_lt_mul_of_pos_left hsnr (by norm_num)
    simpa [mul_assoc] using div_lt_div_of_pos_right hmul hden
  have hq_lt :
      gaussianQ (√(3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) <
        gaussianQ (√(3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1))) :=
    strictAnti_gaussianQ (Real.sqrt_lt_sqrt hrad_nonneg hrad_lt)
  exact mul_lt_mul_of_pos_left hq_lt (mul_pos two_pos (one_sub_inv_two_pow_pos hK))

private lemma pow_add_mul_lt_add_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : ℕ, a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * b < (a + b) ^ (k + 2)
  | 0 => by
    have hsq : 0 < b ^ 2 := sq_pos_of_pos hb
    push_cast
    nlinarith
  | k + 1 => by
    have ih := pow_add_mul_lt_add_pow ha hb k
    have hmul :
        (a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * b) * (a + b) <
          (a + b) ^ (k + 2) * (a + b) :=
      mul_lt_mul_of_pos_right ih (add_pos ha hb)
    have ha_k2 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have ha_k3 : a ^ (k + 1 + 2) = a ^ (k + 1) * a * a := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, ha_k2]
    have hexp_lhs :
        (a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * b) * (a + b) =
          a ^ (k + 1 + 2) + ((k + 1 + 2 : ℕ) : ℝ) * a ^ (k + 1 + 1) * b +
            ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * b ^ 2 := by
      rw [ha_k3, show k + 1 + 1 = k + 2 by omega, ha_k2]
      push_cast
      ring
    have hextra : 0 ≤ ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * b ^ 2 := by positivity
    rw [pow_succ (a + b) (k + 2)]
    linarith

/-- For `D ≥ 3` and `1 / ((D : ℝ) - 1) ≤ S`, the LMMSE-initialized `(D - 1)`-round Phase-1
effective SNR `(1 + S) ^ (D - 1) - 1` strictly exceeds GN's Phase-1 effective SNR
`(1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1)`. -/
theorem gnPhase1_effSnr_lt_lmmse {D : ℕ} (hD : 3 ≤ D) {S : ℝ}
    (hS : 1 / ((D : ℝ) - 1) ≤ S) :
    (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) < (1 + S) ^ (D - 1) - 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, D - 1 = k + 2 := ⟨D - 3, by omega⟩
  have hD_sub : (D : ℝ) - 1 = ((k + 2 : ℕ) : ℝ) := by
    rw [← hk, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  set a : ℝ := 1 + S - 1 / ((D : ℝ) - 1)
  set b : ℝ := 1 / ((D : ℝ) - 1)
  have ha_ge1 : 1 ≤ a := by
    dsimp only [a]
    linarith
  have ha_pos : 0 < a := by linarith
  have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hb_pos : 0 < b := by
    dsimp only [b]
    rw [hD_sub]
    positivity
  have hnb : ((k + 2 : ℕ) : ℝ) * b = 1 := by
    dsimp only [b]
    rw [hD_sub]
    exact mul_one_div_cancel hn_pos.ne'
  have hab : a + b = 1 + S := by
    dsimp only [a, b]
    ring
  have ha_pow : 1 ≤ a ^ (k + 1) := one_le_pow₀ ha_ge1
  have hlt := pow_add_mul_lt_add_pow ha_pos hb_pos k
  have hterm : ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * b = a ^ (k + 1) := by
    calc
      ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * b = (((k + 2 : ℕ) : ℝ) * b) * a ^ (k + 1) := by ring
      _ = 1 * a ^ (k + 1) := by rw [hnb]
      _ = a ^ (k + 1) := one_mul _
  rw [hterm, hab] at hlt
  rw [hk]
  linarith

/-- For `D ≥ 3`, `K ≥ 1`, and `1 / ((D : ℝ) - 1) ≤ S`, the LMMSE-initialized Phase-1 error
probability `powerBlastPhase1LmmseErrProb K D S` is strictly smaller than GN's Phase-1 error
probability `gnPhase1ErrProb K D S`. -/
theorem powerBlast_lmmse_phase1_lt_gnPhase1 {K D : ℕ} (hK : 1 ≤ K) (hD : 3 ≤ D)
    {S : ℝ} (hS : 1 / ((D : ℝ) - 1) ≤ S) :
    powerBlastPhase1LmmseErrProb K D S < gnPhase1ErrProb K D S := by
  rw [powerBlastPhase1LmmseErrProb_def, gnPhase1ErrProb_def]
  have hsnr := gnPhase1_effSnr_lt_lmmse hD hS
  have hden : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  have hbase_pos : 0 < 1 + S - 1 / ((D : ℝ) - 1) := by linarith
  have hrad_nonneg :
      0 ≤ 3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1) := by positivity
  have hrad_lt :
      3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1) <
        3 * ((1 + S) ^ (D - 1) - 1) / ((2 : ℝ) ^ (2 * K) - 1) := by
    have hmul : 3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) < 3 * ((1 + S) ^ (D - 1) - 1) :=
      mul_lt_mul_of_pos_left hsnr (by norm_num)
    simpa [mul_assoc] using div_lt_div_of_pos_right hmul hden
  have hq_lt :
      gaussianQ (√(3 * ((1 + S) ^ (D - 1) - 1) / ((2 : ℝ) ^ (2 * K) - 1))) <
        gaussianQ (√(3 * (1 + S - 1 / ((D : ℝ) - 1)) ^ (D - 1) / ((2 : ℝ) ^ (2 * K) - 1))) :=
    strictAnti_gaussianQ (Real.sqrt_lt_sqrt hrad_nonneg hrad_lt)
  exact mul_lt_mul_of_pos_left hq_lt (mul_pos two_pos (one_sub_inv_two_pow_pos hK))

/-- **Asymptotic high-SNR error-exponent dominance over SK**: for every `K ≥ 1` and `D ≥ 2`,
the ratio of PowerBlast's Phase-2 exponent `S / (8 * powerBlastPhase1ErrProb K D S)` to
$D$-round SK's Gaussian exponent `3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1))`
diverges to `atTop` as `S → atTop`. -/
theorem powerBlast_exponent_dominates_sk {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) :
    Filter.Tendsto
      (fun S : ℝ ↦
        (S / (8 * powerBlastPhase1ErrProb K D S)) /
          (3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1))))
      Filter.atTop Filter.atTop := by
  set c : ℝ := 3 / (2 * ((2 : ℝ) ^ (2 * K) - 1))
  have hden_pos : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  have hc_pos : 0 < c := by positivity
  set α : ℝ := 1 - (2 : ℝ)⁻¹ ^ K
  have hα_pos : 0 < α := one_sub_inv_two_pow_pos hK
  let u : ℝ → ℝ := fun S ↦ c * S * (1 + S) ^ (D - 2)
  have hu_tendsto : Filter.Tendsto u Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (Filter.Tendsto.const_mul_atTop hc_pos Filter.tendsto_id)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    dsimp only [u, id]
    have hpow : 1 ≤ (1 + S) ^ (D - 2) := one_le_pow₀ (by linarith)
    calc
      c * S = c * S * 1 := (mul_one _).symm
      _ ≤ c * S * (1 + S) ^ (D - 2) := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc_pos.le hS)
  have hexp_div : Filter.Tendsto (fun x : ℝ ↦ Real.exp x / x) Filter.atTop Filter.atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  have hcomp :
      Filter.Tendsto (fun S : ℝ ↦ (1 / (16 * α)) * (Real.exp (u S) / u S))
        Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (hexp_div.comp hu_tendsto)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hcomp
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with S hS
  have hS_pos : 0 < S := by linarith
  have hrad_eq : 3 * S * (1 + S) ^ (D - 2) / ((2 : ℝ) ^ (2 * K) - 1) = 2 * u S := by
    dsimp only [u, c]
    field_simp [hden_pos.ne']
  have hrad_nn : 0 ≤ √(2 * u S) := Real.sqrt_nonneg _
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two hrad_nn
  rw [Real.sq_sqrt (by dsimp only [u]; positivity),
    show -(2 * u S) / 2 = -u S by ring] at hq
  have hp_pos : 0 < powerBlastPhase1ErrProb K D S := powerBlastPhase1ErrProb_pos hK D S
  have hp_le : powerBlastPhase1ErrProb K D S ≤ α * Real.exp (-u S) := by
    rw [powerBlastPhase1ErrProb_def, hrad_eq]
    change 2 * α * gaussianQ (√(2 * u S)) ≤ α * Real.exp (-u S)
    calc
      2 * α * gaussianQ (√(2 * u S))
        ≤ 2 * α * ((1 / 2) * Real.exp (-u S)) :=
          mul_le_mul_of_nonneg_left hq (by linarith)
      _ = α * Real.exp (-u S) := by ring
  have hpow_le : (1 + S) ^ (D - 1) ≤ (2 / c) * u S := by
    have hexp : D - 1 = (D - 2) + 1 := by omega
    rw [hexp, pow_succ']
    have h1S : 1 + S ≤ 2 * S := by linarith
    have hpow_nn : 0 ≤ (1 + S) ^ (D - 2) := pow_nonneg (by linarith) _
    have hmul : (1 + S) ^ (D - 2) * (1 + S) ≤ (1 + S) ^ (D - 2) * (2 * S) :=
      mul_le_mul_of_nonneg_left h1S hpow_nn
    have hrhs : (2 / c) * u S = (1 + S) ^ (D - 2) * (2 * S) := by
      dsimp only [u]
      field_simp [hc_pos.ne']
    linarith
  have hsk_eq :
      3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1)) = c * S * (1 + S) ^ (D - 1) := by
    dsimp only [c]
    field_simp [hden_pos.ne']
  rw [hsk_eq]
  have hsk_pos : 0 < c * S * (1 + S) ^ (D - 1) := by positivity
  have hinv_p : (α * Real.exp (-u S))⁻¹ ≤ (powerBlastPhase1ErrProb K D S)⁻¹ :=
    inv_anti₀ hp_pos hp_le
  have hinv_sk : ((2 / c) * u S)⁻¹ ≤ ((1 + S) ^ (D - 1))⁻¹ :=
    inv_anti₀ (by positivity) hpow_le
  have huS_pos : 0 < u S := by
    dsimp only [u]
    positivity
  have hrew1 :
      (S / (8 * powerBlastPhase1ErrProb K D S)) / (c * S * (1 + S) ^ (D - 1)) =
        (1 / (8 * c)) * (powerBlastPhase1ErrProb K D S)⁻¹ * ((1 + S) ^ (D - 1))⁻¹ := by
    field_simp [hS_pos.ne', hc_pos.ne']
  have hrew2 :
      (1 / (16 * α)) * (Real.exp (u S) / u S) =
        (1 / (8 * c)) * (α * Real.exp (-u S))⁻¹ * ((2 / c) * u S)⁻¹ := by
    rw [Real.exp_neg]
    field_simp [hα_pos.ne', hc_pos.ne', huS_pos.ne']
    ring
  rw [hrew1, hrew2]
  have h1 : (1 / (8 * c)) * (α * Real.exp (-u S))⁻¹ ≤
      (1 / (8 * c)) * (powerBlastPhase1ErrProb K D S)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv_p (by positivity)
  exact mul_le_mul h1 hinv_sk (by positivity) (by positivity)

/-- Excess of PowerBlast's Phase-2 exponent `S / (8 * powerBlastPhase1ErrProb K D S)` over
$D$-round SK's Gaussian exponent `3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1))`
diverges to `atTop` as `S → atTop`. -/
theorem powerBlast_exponent_sub_sk_tendsto_atTop {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D) :
    Filter.Tendsto
      (fun S : ℝ ↦
        S / (8 * powerBlastPhase1ErrProb K D S) -
          3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1)))
      Filter.atTop Filter.atTop := by
  have hdom := powerBlast_exponent_dominates_sk hK hD
  have hden_pos : 0 < (2 : ℝ) ^ (2 * K) - 1 := two_pow_two_mul_sub_one_pos hK
  set c : ℝ := 3 / (2 * ((2 : ℝ) ^ (2 * K) - 1))
  have hc_pos : 0 < c := by positivity
  have hsk_tendsto :
      Filter.Tendsto
        (fun S : ℝ ↦ 3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1)))
        Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (Filter.Tendsto.const_mul_atTop hc_pos Filter.tendsto_id)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    dsimp only [id]
    have hpow : 1 ≤ (1 + S) ^ (D - 1) := one_le_pow₀ (by linarith)
    have hrew : 3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1)) =
        c * S * (1 + S) ^ (D - 1) := by
      dsimp only [c]
      field_simp [hden_pos.ne']
    rw [hrew]
    calc
      c * S = c * S * 1 := (mul_one _).symm
      _ ≤ c * S * (1 + S) ^ (D - 1) := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc_pos.le hS)
  have hsub1 :
      Filter.Tendsto
        (fun S : ℝ ↦
          (S / (8 * powerBlastPhase1ErrProb K D S)) /
            (3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1))) - 1)
        Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [Filter.tendsto_atTop.mp hdom (b + 1)] with S hS
    linarith
  have hmul := hsk_tendsto.atTop_mul_atTop₀ hsub1
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with S hS
  have hsk_ne : 3 * S * (1 + S) ^ (D - 1) / (2 * ((2 : ℝ) ^ (2 * K) - 1)) ≠ 0 := by
    have hS_pos : 0 < S := by linarith
    positivity
  field_simp

end Papers.arxiv_2403_10751
