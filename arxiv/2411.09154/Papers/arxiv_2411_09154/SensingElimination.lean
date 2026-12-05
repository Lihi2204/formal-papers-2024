module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.ActiveSdr

/-!
# Dedicated Sensing Covariance Elimination and Rank-One Preservation

Formalization of the dedicated sensing covariance elimination map $\overline{\mathbf{W}}_c =
\widehat{\mathbf{W}}_c + \zeta_c \widehat{\mathbf{W}}_0$, $\overline{\mathbf{W}}_{\mathrm{p},k} =
\widehat{\mathbf{W}}_{\mathrm{p},k} + \zeta_k \widehat{\mathbf{W}}_0$, $\overline{\mathbf{W}}_0 = 0$
from Section III-B and Appendix A of `arXiv:2411.09154v1`, proving:
1. the SDR elimination theorem under $\zeta_c \ge 0$, $\zeta_k \ge 0$, and
   $\zeta_c + \sum_{k=1}^K \zeta_k = 1$ (preserving transmit covariance $\mathbf{Q}$, total power,
   sensing SINR, positive semidefiniteness, and both physical and literal rate constraints); and
2. exact rank-$\le 1$ (and rank-$1$) preservation whenever $\widehat{\mathbf{W}}_0$ is collinear
   with the receiving communication covariance (absorbing $\widehat{\mathbf{W}}_0$ with weight $1$
   into that stream).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.SdrPrecoders.eliminateW0`: affine elimination of $\mathbf{W}_0$.
- `Papers.arxiv_2411_09154.eliminateW0_transmitCov`,
  `Papers.arxiv_2411_09154.eliminateW0_totalPower_and_sinr`,
  `Papers.arxiv_2411_09154.eliminateW0_isPsd`: covariance, power, SINR, and PSD preservation.
- `Papers.arxiv_2411_09154.sdrCommonRate_le_eliminateW0`,
  `Papers.arxiv_2411_09154.sdrPrivateRate_le_eliminateW0`,
  `Papers.arxiv_2411_09154.sdrRatesLit_le_eliminateW0`: Appendix A rate monotonicity inequalities.
- `Papers.arxiv_2411_09154.eliminateW0_feasiblePB1Sdr`,
  `Papers.arxiv_2411_09154.eliminateW0_feasiblePB1Sdr_default`,
  `Papers.arxiv_2411_09154.eliminateW0_feasiblePB1RankLeOne_of_collinear`: repaired SDR and
  collinear rank-one elimination theorems.

## Source correspondence

- Theorem 1 (`\label{thm:my1}`, `TCCN-double_column.tex:811-831`), Eq. `(10)`,
  and Appendix A (`\label{App:T1}`, `TCCN-double_column.tex:1974-2062`):
  `SdrPrecoders.eliminateW0`, `sdrCommonRate_le_eliminateW0`, `sdrPrivateRate_le_eliminateW0`,
  `eliminateW0_feasiblePB1Sdr`, `eliminateW0_feasiblePB1Sdr_default`,
  `eliminateW0_feasiblePB1RankLeOne_of_collinear`.

## Source notes

- Theorem 1 omits $\zeta_c, \zeta_k \ge 0$ and claims preservation of rank-one constraints in
  $\mathbf{P_{B1}}$ without collinearity; see `ActiveErrata.lean` for compiling counterexamples and
  this module for the sharp SDR and collinear rank-$\le 1$ repairs.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section EliminateW0

variable {N M K I : ℕ}

/-- Elimination of dedicated sensing covariance $\mathbf{W}_0$:
$\overline{\mathbf{W}}_c = \widehat{\mathbf{W}}_c + \zeta_c \widehat{\mathbf{W}}_0$,
$\overline{\mathbf{W}}_{\mathrm{p},k} = \widehat{\mathbf{W}}_{\mathrm{p},k} +
\zeta_k \widehat{\mathbf{W}}_0$, $\overline{\mathbf{W}}_0 = 0$. -/
noncomputable def SdrPrecoders.eliminateW0 (sdr : SdrPrecoders N K) (ζc : ℝ) (ζ : Fin K → ℝ) :
    SdrPrecoders N K where
  wC := sdr.wC + (ζc : ℂ) • sdr.w0
  wP k := sdr.wP k + (ζ k : ℂ) • sdr.w0
  w0 := 0
  c := sdr.c

lemma SdrPrecoders.eliminateW0_def (sdr : SdrPrecoders N K) (ζc : ℝ) (ζ : Fin K → ℝ) :
    sdr.eliminateW0 ζc ζ = {
      wC := sdr.wC + (ζc : ℂ) • sdr.w0
      wP := fun k ↦ sdr.wP k + (ζ k : ℂ) • sdr.w0
      w0 := 0
      c := sdr.c
    } := by
  rfl

@[simp, grind =] lemma SdrPrecoders.eliminateW0_wC (sdr : SdrPrecoders N K) (ζc : ℝ)
    (ζ : Fin K → ℝ) :
    (sdr.eliminateW0 ζc ζ).wC = sdr.wC + (ζc : ℂ) • sdr.w0 := by
  rfl

@[simp, grind =] lemma SdrPrecoders.eliminateW0_wP (sdr : SdrPrecoders N K) (ζc : ℝ)
    (ζ : Fin K → ℝ) (k : Fin K) :
    (sdr.eliminateW0 ζc ζ).wP k = sdr.wP k + (ζ k : ℂ) • sdr.w0 := by
  rfl

@[simp, grind =] lemma SdrPrecoders.eliminateW0_w0 (sdr : SdrPrecoders N K) (ζc : ℝ)
    (ζ : Fin K → ℝ) :
    (sdr.eliminateW0 ζc ζ).w0 = 0 := by
  rfl

@[simp, grind =] lemma SdrPrecoders.eliminateW0_c (sdr : SdrPrecoders N K) (ζc : ℝ)
    (ζ : Fin K → ℝ) :
    (sdr.eliminateW0 ζc ζ).c = sdr.c := by
  rfl

/-- When $\zeta_c + \sum_{k=1}^K \zeta_k = 1$, `eliminateW0` preserves the total transmit
covariance $\mathbf{Q}$ identically. -/
theorem eliminateW0_transmitCov (sdr : SdrPrecoders N K) (ζc : ℝ) (ζ : Fin K → ℝ)
    (hsum : ζc + ∑ k : Fin K, ζ k = 1) :
    (sdr.eliminateW0 ζc ζ).transmitCov = sdr.transmitCov := by
  rw [SdrPrecoders.transmitCov_def, SdrPrecoders.transmitCov_def]
  simp only [SdrPrecoders.eliminateW0_wC, SdrPrecoders.eliminateW0_wP, SdrPrecoders.eliminateW0_w0,
    add_zero, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hcomb : (ζc : ℂ) • sdr.w0 + (∑ k : Fin K, (ζ k : ℂ)) • sdr.w0 = sdr.w0 := by
    rw [← add_smul, ← Complex.ofReal_sum, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_smul]
  calc (sdr.wC + (ζc : ℂ) • sdr.w0) +
        ((∑ x : Fin K, sdr.wP x) + (∑ x : Fin K, (ζ x : ℂ)) • sdr.w0)
      = sdr.wC + (∑ x : Fin K, sdr.wP x) +
          ((ζc : ℂ) • sdr.w0 + (∑ x : Fin K, (ζ x : ℂ)) • sdr.w0) := by abel
    _ = sdr.wC + (∑ x : Fin K, sdr.wP x) + sdr.w0 := by rw [hcomb]

/-- When $\zeta_c + \sum_{k=1}^K \zeta_k = 1$, `eliminateW0` preserves total transmit power and
output sensing SINR. -/
theorem eliminateW0_totalPower_and_sinr (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (ζc : ℝ) (ζ : Fin K → ℝ) (hsum : ζc + ∑ k : Fin K, ζ k = 1) :
    (sdr.eliminateW0 ζc ζ).totalPower = sdr.totalPower ∧
      sensingSinrCov net Φ (sdr.eliminateW0 ζc ζ).transmitCov =
        sensingSinrCov net Φ sdr.transmitCov := by
  rw [SdrPrecoders.totalPower_def, SdrPrecoders.totalPower_def,
    eliminateW0_transmitCov sdr ζc ζ hsum]
  exact ⟨rfl, rfl⟩

/-- When $\zeta_c \ge 0$ and $\zeta_k \ge 0$, `eliminateW0` preserves positive semidefiniteness. -/
theorem eliminateW0_isPsd {sdr : SdrPrecoders N K} (hsdr : sdr.IsPsd) {ζc : ℝ} {ζ : Fin K → ℝ}
    (hζc : 0 ≤ ζc) (hζ : ∀ k : Fin K, 0 ≤ ζ k) :
    (sdr.eliminateW0 ζc ζ).IsPsd := by
  rw [SdrPrecoders.isPsd_iff] at hsdr ⊢
  refine ⟨?_, fun k ↦ ?_, ?_⟩
  · rw [SdrPrecoders.eliminateW0_wC]
    exact hsdr.1.add (hsdr.2.2.smul (by exact_mod_cast hζc))
  · rw [SdrPrecoders.eliminateW0_wP]
    exact (hsdr.2.1 k).add (hsdr.2.2.smul (by exact_mod_cast hζ k))
  · rw [SdrPrecoders.eliminateW0_w0]
    exact Matrix.PosSemidef.zero

private lemma trace_smul_real_re (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (((r : ℂ) • M).trace).re = r * (M.trace).re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma sinr_fraction_monotone {a b x t s σ : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hσ : 0 < σ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : s ≤ 1) :
    a / (b + x + σ) ≤ (a + t * x) / (b + s * x + σ) := by
  have hden1 : 0 < b + x + σ := by linarith
  have hden2 : 0 < b + s * x + σ := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : 0 ≤ a * x * (1 - s) := mul_nonneg (mul_nonneg ha hx) (sub_nonneg.mpr hts)
  have h2 : 0 ≤ t * x * (b + x + σ) := mul_nonneg (mul_nonneg ht hx) hden1.le
  linarith

/-- Under `0 ≤ ζc`, `0 ≤ ζ k`, `ζc + ∑ k, ζ k = 1`, and `0 < net.sigmaSq k`, `eliminateW0` does not
decrease any GT's common rate `sdrCommonRate` (Appendix A, first derivation). -/
theorem sdrCommonRate_le_eliminateW0 (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    {sdr : SdrPrecoders N K} (hsdr : sdr.IsPsd) {ζc : ℝ} {ζ : Fin K → ℝ}
    (hζc : 0 ≤ ζc) (hζ : ∀ k : Fin K, 0 ≤ ζ k) (hsum : ζc + ∑ k : Fin K, ζ k = 1)
    (k : Fin K) (hσ : 0 < net.sigmaSq k) :
    sdrCommonRate net Φ sdr k ≤ sdrCommonRate net Φ (sdr.eliminateW0 ζc ζ) k := by
  rw [SdrPrecoders.isPsd_iff] at hsdr
  rw [sdrCommonRate_def, sdrCommonRate_def]
  set Hk := gtChannelOuter net Φ k
  set a := ((Hk * sdr.wC).trace).re
  set b := ∑ i : Fin K, ((Hk * sdr.wP i).trace).re
  set x := ((Hk * sdr.w0).trace).re
  set s := ∑ i : Fin K, ζ i
  have ha : 0 ≤ a := trace_gtChannelOuter_mul_nonneg net Φ k hsdr.1
  have hb : 0 ≤ b :=
    Finset.sum_nonneg fun i _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hsdr.2.1 i)
  have hx : 0 ≤ x := trace_gtChannelOuter_mul_nonneg net Φ k hsdr.2.2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hζ i
  have hs1 : s ≤ 1 := by linarith
  have hnum_eq : ((Hk * (sdr.eliminateW0 ζc ζ).wC).trace).re = a + ζc * x := by
    simp only [SdrPrecoders.eliminateW0_wC, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      Matrix.mul_smul, trace_smul_real_re, a, x]
  have hden_eq : (∑ i : Fin K, ((Hk * (sdr.eliminateW0 ζc ζ).wP i).trace).re) +
      ((Hk * (sdr.eliminateW0 ζc ζ).w0).trace).re + net.sigmaSq k =
      b + s * x + net.sigmaSq k := by
    simp only [SdrPrecoders.eliminateW0_wP, SdrPrecoders.eliminateW0_w0, Matrix.mul_zero,
      Matrix.trace_zero, Complex.zero_re, add_zero, Matrix.mul_add, Matrix.trace_add,
      Complex.add_re, Matrix.mul_smul, trace_smul_real_re, Finset.sum_add_distrib,
      ← Finset.sum_mul, b, s, x]
  rw [hnum_eq, hden_eq]
  have hpos1 : 0 < 1 + a / (b + x + net.sigmaSq k) := by
    linarith [div_nonneg ha (by linarith : 0 ≤ b + x + net.sigmaSq k)]
  refine Real.logb_le_logb_of_le (by norm_num) hpos1 ?_
  linarith [sinr_fraction_monotone ha hx hσ hb hζc hs0 hs1]

/-- Under `0 ≤ ζc`, `0 ≤ ζ k`, `ζc + ∑ k, ζ k = 1`, and `0 < net.sigmaSq k`, `eliminateW0` does not
decrease any GT's private rate `sdrPrivateRate` (Appendix A, second derivation). -/
theorem sdrPrivateRate_le_eliminateW0 (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    {sdr : SdrPrecoders N K} (hsdr : sdr.IsPsd) {ζc : ℝ} {ζ : Fin K → ℝ}
    (hζc : 0 ≤ ζc) (hζ : ∀ k : Fin K, 0 ≤ ζ k) (hsum : ζc + ∑ k : Fin K, ζ k = 1)
    (k : Fin K) (hσ : 0 < net.sigmaSq k) :
    sdrPrivateRate net Φ sdr k ≤ sdrPrivateRate net Φ (sdr.eliminateW0 ζc ζ) k := by
  rw [SdrPrecoders.isPsd_iff] at hsdr
  rw [sdrPrivateRate_def, sdrPrivateRate_def]
  set Hk := gtChannelOuter net Φ k
  set a := ((Hk * sdr.wP k).trace).re
  set b := ∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re
  set x := ((Hk * sdr.w0).trace).re
  set s := ∑ j ∈ Finset.univ.erase k, ζ j
  have ha : 0 ≤ a := trace_gtChannelOuter_mul_nonneg net Φ k (hsdr.2.1 k)
  have hb : 0 ≤ b :=
    Finset.sum_nonneg fun j _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hsdr.2.1 j)
  have hx : 0 ≤ x := trace_gtChannelOuter_mul_nonneg net Φ k hsdr.2.2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hζ j
  have hs_le_sum : s ≤ ∑ i : Fin K, ζ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
      fun i _ _ ↦ hζ i
  have hs1 : s ≤ 1 := by linarith
  have hnum_eq : ((Hk * (sdr.eliminateW0 ζc ζ).wP k).trace).re = a + ζ k * x := by
    simp only [SdrPrecoders.eliminateW0_wP, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      Matrix.mul_smul, trace_smul_real_re, a, x]
  have hden_eq : (∑ j ∈ Finset.univ.erase k, ((Hk * (sdr.eliminateW0 ζc ζ).wP j).trace).re) +
      ((Hk * (sdr.eliminateW0 ζc ζ).w0).trace).re + net.sigmaSq k =
      b + s * x + net.sigmaSq k := by
    simp only [SdrPrecoders.eliminateW0_wP, SdrPrecoders.eliminateW0_w0, Matrix.mul_zero,
      Matrix.trace_zero, Complex.zero_re, add_zero, Matrix.mul_add, Matrix.trace_add,
      Complex.add_re, Matrix.mul_smul, trace_smul_real_re, Finset.sum_add_distrib,
      ← Finset.sum_mul, b, s, x]
  rw [hnum_eq, hden_eq]
  have hpos1 : 0 < 1 + a / (b + x + net.sigmaSq k) := by
    linarith [div_nonneg ha (by linarith : 0 ≤ b + x + net.sigmaSq k)]
  refine Real.logb_le_logb_of_le (by norm_num) hpos1 ?_
  linarith [sinr_fraction_monotone ha hx hσ hb (hζ k) hs0 hs1]

/-- Under `0 ≤ ζc`, `0 ≤ ζ k`, `ζc + ∑ k, ζ k = 1`, and `0 < net.sigmaSq k`, `eliminateW0` also
preserves the literal rate inequalities `sdrCommonRateLit` and `sdrPrivateRateLit`. -/
theorem sdrRatesLit_le_eliminateW0 (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    {sdr : SdrPrecoders N K} (hsdr : sdr.IsPsd) {ζc : ℝ} {ζ : Fin K → ℝ}
    (hζc : 0 ≤ ζc) (hζ : ∀ k : Fin K, 0 ≤ ζ k) (hsum : ζc + ∑ k : Fin K, ζ k = 1)
    (k : Fin K) (hσ : 0 < net.sigmaSq k) :
    sdrCommonRateLit net Φ sdr k ≤ sdrCommonRateLit net Φ (sdr.eliminateW0 ζc ζ) k ∧
      sdrPrivateRateLit net Φ sdr k ≤ sdrPrivateRateLit net Φ (sdr.eliminateW0 ζc ζ) k := by
  have hsdr' := hsdr
  rw [SdrPrecoders.isPsd_iff] at hsdr'
  have hk_mem : k ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ k
  have hK1 : 1 ≤ K := by rw [← Fintype.card_fin K]; exact Finset.one_le_card.mpr ⟨k, hk_mem⟩
  set Hk := gtChannelOuter net Φ k
  set x := ((Hk * sdr.w0).trace).re
  have hx : 0 ≤ x := trace_gtChannelOuter_mul_nonneg net Φ k hsdr'.2.2
  have hc_lit : sdrCommonRateLit net Φ sdr k ≤ sdrCommonRate net Φ sdr k := by
    rw [sdrCommonRateLit_def, sdrCommonRate_def]
    have ha : 0 ≤ ((Hk * sdr.wC).trace).re := trace_gtChannelOuter_mul_nonneg net Φ k hsdr'.1
    have hcommon_den :
        ((∑ i : Fin K, ((Hk * sdr.wP i).trace).re) + x + net.sigmaSq k) ≤
          ((∑ i : Fin K, ((Hk * (sdr.wP i + sdr.w0)).trace).re) + net.sigmaSq k) := by
      simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, x]
      have hKx : x ≤ (K : ℝ) * x := le_mul_of_one_le_left hx (by exact_mod_cast hK1)
      linarith
    have hden_unlit : 0 < (∑ i : Fin K, ((Hk * sdr.wP i).trace).re) + x + net.sigmaSq k := by
      have : 0 ≤ ∑ i : Fin K, ((Hk * sdr.wP i).trace).re :=
        Finset.sum_nonneg fun i _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hsdr'.2.1 i)
      linarith
    have hpos1 : 0 < 1 + ((Hk * sdr.wC).trace).re /
        ((∑ i : Fin K, ((Hk * (sdr.wP i + sdr.w0)).trace).re) + net.sigmaSq k) := by
      have : 0 ≤ ∑ i : Fin K, ((Hk * (sdr.wP i + sdr.w0)).trace).re :=
        Finset.sum_nonneg fun i _ ↦
          trace_gtChannelOuter_mul_nonneg net Φ k ((hsdr'.2.1 i).add hsdr'.2.2)
      linarith [div_nonneg ha (by linarith :
        0 ≤ (∑ i : Fin K, ((Hk * (sdr.wP i + sdr.w0)).trace).re) + net.sigmaSq k)]
    refine Real.logb_le_logb_of_le (by norm_num) hpos1 ?_
    linarith [div_le_div_of_nonneg_left ha hden_unlit hcommon_den]
  have hp_lit : sdrPrivateRateLit net Φ sdr k ≤
      sdrPrivateRateLit net Φ (sdr.eliminateW0 ζc ζ) k := by
    rcases eq_or_lt_of_le hK1 with hK_eq1 | hK2
    · have hempty : (Finset.univ.erase k : Finset (Fin K)) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hk_mem, Finset.card_univ,
          Fintype.card_fin, ← hK_eq1]
      rw [sdrPrivateRateLit_def, sdrPrivateRateLit_def, hempty]
      simp only [Finset.sum_empty, zero_add, SdrPrecoders.eliminateW0_wP, Matrix.mul_add,
        Matrix.trace_add, Complex.add_re, Matrix.mul_smul, trace_smul_real_re]
      have ha : 0 ≤ ((Hk * sdr.wP k).trace).re :=
        trace_gtChannelOuter_mul_nonneg net Φ k (hsdr'.2.1 k)
      have hpos1 : 0 < 1 + ((Hk * sdr.wP k).trace).re / net.sigmaSq k := by
        linarith [div_nonneg ha hσ.le]
      refine Real.logb_le_logb_of_le (by norm_num) hpos1 ?_
      have hle_num : ((Hk * sdr.wP k).trace).re ≤
          ((Hk * sdr.wP k).trace).re + ζ k * ((Hk * sdr.w0).trace).re := by
        linarith [mul_nonneg (hζ k) hx]
      linarith [div_le_div_of_nonneg_right hle_num hσ.le]
    · have hp1 : sdrPrivateRateLit net Φ sdr k ≤ sdrPrivateRate net Φ sdr k := by
        rw [sdrPrivateRateLit_def, sdrPrivateRate_def]
        have ha : 0 ≤ ((Hk * sdr.wP k).trace).re :=
          trace_gtChannelOuter_mul_nonneg net Φ k (hsdr'.2.1 k)
        have hK1' : (1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - 1)
        have hden_le :
            ((∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re) + x + net.sigmaSq k) ≤
              ((∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j + Hk * sdr.w0).trace).re) +
                net.sigmaSq k) := by
          simp only [Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem hk_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, x]
          have hKx : x ≤ ((K - 1 : ℕ) : ℝ) * x := le_mul_of_one_le_left hx hK1'
          linarith
        have hden_unlit : 0 < (∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re) + x +
            net.sigmaSq k := by
          have : 0 ≤ ∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re :=
            Finset.sum_nonneg fun j _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hsdr'.2.1 j)
          linarith
        have hpos1 : 0 < 1 + ((Hk * sdr.wP k).trace).re /
            ((∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j + Hk * sdr.w0).trace).re) +
              net.sigmaSq k) := by
          have : 0 ≤ ∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j + Hk * sdr.w0).trace).re := by
            refine Finset.sum_nonneg fun j _ ↦ ?_
            rw [Matrix.trace_add, Complex.add_re]
            exact add_nonneg (trace_gtChannelOuter_mul_nonneg net Φ k (hsdr'.2.1 j)) hx
          linarith [div_nonneg ha (by linarith :
            0 ≤ (∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j + Hk * sdr.w0).trace).re) +
              net.sigmaSq k)]
        refine Real.logb_le_logb_of_le (by norm_num) hpos1 ?_
        linarith [div_le_div_of_nonneg_left ha hden_unlit hden_le]
      rw [sdrPrivateRateLit_eq_sdrPrivateRate_of_w0_zero net Φ _
        (SdrPrecoders.eliminateW0_w0 sdr ζc ζ) k]
      exact hp1.trans (sdrPrivateRate_le_eliminateW0 net Φ hsdr hζc hζ hsum k hσ)
  rw [sdrCommonRateLit_eq_sdrCommonRate_of_w0_zero net Φ _
    (SdrPrecoders.eliminateW0_w0 sdr ζc ζ) k]
  exact ⟨hc_lit.trans (sdrCommonRate_le_eliminateW0 net Φ hsdr hζc hζ hsum k hσ), hp_lit⟩

/-- Repaired SDR dedicated-sensing elimination theorem: for any SDR-feasible solution `sdr` of
$\mathbf{P_{B1}}$ and nonnegative weights $\zeta_c \ge 0$, $\zeta_k \ge 0$ with
$\zeta_c + \sum_{k=1}^K \zeta_k = 1$, the $\mathbf{W}_0$-eliminated solution `sdr.eliminateW0 ζc ζ`
remains SDR-feasible (with $\overline{\mathbf{W}}_0 = 0$) and achieves the exact same sensing SINR.
-/
theorem eliminateW0_feasiblePB1Sdr (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (hσ : ∀ k : Fin K, 0 < net.sigmaSq k) {sdr : SdrPrecoders N K}
    (hsdr : FeasiblePB1Sdr net Φ sdr) {ζc : ℝ} {ζ : Fin K → ℝ}
    (hζc : 0 ≤ ζc) (hζ : ∀ k : Fin K, 0 ≤ ζ k) (hsum : ζc + ∑ k : Fin K, ζ k = 1) :
    FeasiblePB1Sdr net Φ (sdr.eliminateW0 ζc ζ) ∧
      (sdr.eliminateW0 ζc ζ).w0 = 0 ∧
      sensingSinrCov net Φ (sdr.eliminateW0 ζc ζ).transmitCov =
        sensingSinrCov net Φ sdr.transmitCov := by
  rw [feasiblePB1Sdr_iff] at hsdr ⊢
  rcases hsdr with ⟨hp, hpsd, hrc, hrp, hc0⟩
  have hps : (sdr.eliminateW0 ζc ζ).totalPower = sdr.totalPower ∧
      sensingSinrCov net Φ (sdr.eliminateW0 ζc ζ).transmitCov =
        sensingSinrCov net Φ sdr.transmitCov :=
    eliminateW0_totalPower_and_sinr net Φ sdr ζc ζ hsum
  refine ⟨⟨hps.1 ▸ hp, eliminateW0_isPsd hpsd hζc hζ, ?_, ?_, ?_⟩,
    SdrPrecoders.eliminateW0_w0 sdr ζc ζ, hps.2⟩
  · intro k
    simp only [SdrPrecoders.eliminateW0_c]
    exact (hrc k).trans (sdrCommonRate_le_eliminateW0 net Φ hpsd hζc hζ hsum k (hσ k))
  · intro k
    have hle := sdrPrivateRate_le_eliminateW0 net Φ hpsd hζc hζ hsum k (hσ k)
    simp only [SdrPrecoders.eliminateW0_c]
    linarith [hrp k]
  · intro k
    simpa only [SdrPrecoders.eliminateW0_c] using hc0 k

/-- Canonical choice $\zeta_c = 1$, $\zeta_k = 0$ in the repaired SDR elimination theorem. -/
theorem eliminateW0_feasiblePB1Sdr_default (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (hσ : ∀ k : Fin K, 0 < net.sigmaSq k) {sdr : SdrPrecoders N K}
    (hsdr : FeasiblePB1Sdr net Φ sdr) :
    FeasiblePB1Sdr net Φ (sdr.eliminateW0 1 0) ∧
      (sdr.eliminateW0 1 0).w0 = 0 ∧
      sensingSinrCov net Φ (sdr.eliminateW0 1 0).transmitCov =
        sensingSinrCov net Φ sdr.transmitCov :=
  eliminateW0_feasiblePB1Sdr net Φ hσ hsdr zero_le_one (fun _ ↦ le_rfl) (by simp)

/-- Collinear rank-$\le 1$ preservation: when $\mathbf{W}_0 = \alpha \mathbf{W}_c$ (with
$\alpha \ge 0$) or $\mathbf{W}_c = 0$, absorbing $\mathbf{W}_0$ into $\mathbf{W}_c$ via
$\zeta_c = 1, \zeta_k = 0$ preserves `FeasiblePB1RankLeOne` and sensing SINR. -/
theorem eliminateW0_feasiblePB1RankLeOne_of_collinear (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (hσ : ∀ k : Fin K, 0 < net.sigmaSq k) {sdr : SdrPrecoders N K}
    (hsdr : FeasiblePB1RankLeOne net Φ sdr)
    (hcol : sdr.wC = 0 ∨ ∃ α : ℝ, 0 ≤ α ∧ sdr.w0 = (α : ℂ) • sdr.wC) :
    FeasiblePB1RankLeOne net Φ (sdr.eliminateW0 1 0) ∧
      (sdr.eliminateW0 1 0).w0 = 0 ∧
      sensingSinrCov net Φ (sdr.eliminateW0 1 0).transmitCov =
        sensingSinrCov net Φ sdr.transmitCov := by
  rw [feasiblePB1RankLeOne_iff] at hsdr ⊢
  rcases hsdr with ⟨hfeas, hrank⟩
  obtain ⟨hfeas', hw0', hsinr'⟩ := eliminateW0_feasiblePB1Sdr_default net Φ hσ hfeas
  rw [SdrPrecoders.isRankLeOne_iff] at hrank ⊢
  rcases hrank with ⟨hrC, hrP, hr0⟩
  refine ⟨⟨hfeas', ?_, ?_, ?_⟩, hw0', hsinr'⟩
  · rw [SdrPrecoders.eliminateW0_wC, Complex.ofReal_one, one_smul]
    rcases hcol with hwC0 | ⟨α, hα0, hα⟩
    · simpa [hwC0] using hr0
    · rw [hα, show sdr.wC + (α : ℂ) • sdr.wC = ((1 + α : ℝ) : ℂ) • sdr.wC by
        push_cast; rw [add_smul, one_smul]]
      have hne : ((1 + α : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith)
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne)]
      exact hrC
  · intro k
    simpa [SdrPrecoders.eliminateW0_wP] using hrP k
  · simp [SdrPrecoders.eliminateW0_w0]

end EliminateW0

end Papers.arxiv_2411_09154
