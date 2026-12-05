module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Legendre theorems for certain overpartitions and overpartition pairs", arXiv:2412.11508,
   https://arxiv.org/abs/2412.11508. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.BaileyChain
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Conjugate-Bailey Identity and Lovejoy and Slater Bailey Pairs

Formalization of Lemma 1 (`\label{thm ConjBailey}`, Equation `(7.1)`), Lovejoy's Bailey pair
relative to `q^2` (`\label{BP-D}`, Equation `(7.2)`), and Slater's Bailey pair relative to `1`
(`\label{BP-B}`, Equation `(8.1)`, with counterexample witness `slater_erratum_witness`) from
Sections 7 and 8 of Andrews and El Bachraoui (`arXiv:2412.11508v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11508.tsum_conj_bailey`: Lemma 1 (`\label{thm ConjBailey}`, Equation
  `(7.1)`) over arbitrary complete normed fields `𝕜` with `‖q‖ < 1` and `‖a^2 * q‖ < 1`.
- `Papers.arxiv_2412_11508.lovejoyBaileyAlpha`, `lovejoyBaileyBeta`, `isBaileyPair_lovejoy`:
  Lovejoy's Bailey pair relative to `q^2` (`\label{BP-D}`, Equation `(7.2)`).
- `Papers.arxiv_2412_11508.slaterBaileyAlpha`, `slaterBaileyBeta`, `isBaileyPair_slater`:
  Slater's Bailey pair relative to `1` (`\label{BP-B}`, Equation `(8.1)`).
- `Papers.arxiv_2412_11508.slater_erratum_witness`, `conj_bailey_lovejoy_real_witness`:
  counterexample to the literal `if n = 0` duplicate branch on line 772 and joint real witness.

## Source correspondence

Corresponds to Lemma 1 (`\label{thm ConjBailey}`, Equation `(7.1)` `\label{main id}`), Equation
`(7.2)`, and Equation `(8.1)` of
`main.tex` (`arXiv:2412.11508v1`).

## Formalization Notes

In Equation `(8.1)` (`\label{BP-B}`, line 772 of `main.tex`), both branches of the piecewise
definition of `\alpha_n` are printed as `"if n=0"`; the second branch is intended to be `"if n>0"`
(Slater 1951, H(1) p. 468), as disproved for literal `"if n=0"` by `slater_erratum_witness`.
-/

public section

namespace Papers.arxiv_2412_11508

open TauCeti (qPochhammer qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ_left qPochhammer_add qPochhammerInf)

section PrivateHelpers
private lemma norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
private lemma qPochhammer_ne_zero_le {F : Type*} [Field F] {a q : F} {k m : ℕ}
    (hkm : k ≤ m) (hm : qPochhammer a q m ≠ 0) : qPochhammer a q k ≠ 0 := by
  rw [show m = k + (m - k) by omega, qPochhammer_add] at hm; exact left_ne_zero_of_mul hm
private lemma norm_inv_qPochhammer_le_of_norm_le_half {𝕜 : Type*} [NormedField 𝕜]
    {w q : 𝕜} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1 / 2) (m : ℕ) :
    ‖(qPochhammer w q m)⁻¹‖ ≤ Real.exp ((1 - ‖q‖)⁻¹) := by
  rw [TauCeti.qPochhammer_def, ← Finset.prod_inv_distrib, norm_prod]
  calc (∏ k ∈ Finset.range m, ‖(1 - w * q ^ k)⁻¹‖)
      ≤ ∏ k ∈ Finset.range m, Real.exp (‖q‖ ^ k) := by
        gcongr with k; rw [norm_inv]; set x : ℝ := ‖w * q ^ k‖; have hx0 : 0 ≤ x := norm_nonneg _
        have hx_le : x ≤ (1 / 2) * ‖q‖ ^ k := by
          dsimp [x]; rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right hw (by positivity)
        have hx_half : x ≤ 1 / 2 :=
          hx_le.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg q) hq.le))
        have h1x : 1 - x ≤ ‖1 - w * q ^ k‖ := by
          simpa only [norm_one] using norm_sub_norm_le (1 : 𝕜) (w * q ^ k)
        have h1x_pos : 0 < 1 - x := by linarith
        have hinv2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [← one_div, div_le_iff₀ h1x_pos]; nlinarith
        exact (inv_anti₀ h1x_pos h1x).trans <| hinv2.trans <|
          ((add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)).trans
            (Real.exp_le_exp.mpr (by linarith))
    _ = Real.exp (∑ k ∈ Finset.range m, ‖q‖ ^ k) := (Real.exp_sum (Finset.range m) _).symm
    _ ≤ Real.exp ((1 - ‖q‖)⁻¹) := Real.exp_le_exp.mpr <| by
        rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq]
        exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _ fun k _ ↦
          pow_nonneg (norm_nonneg q) k
private lemma tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring, Nat.add_mul_div_left _ _ two_pos]
private lemma summable_norm_pow_tri {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (A : 𝕜) :
    Summable fun n : ℕ ↦ ‖A ^ n * q ^ (n * (n + 1) / 2)‖ := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖A‖ * ‖q‖ ^ (n + 1)) Filter.atTop (nhds 0) := by
    simpa [pow_succ] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖q‖).const_mul ‖A‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  rw [norm_norm, norm_norm, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
    show n + 1 + 1 = n + 2 by omega, tri_succ n, pow_succ ‖A‖ n, pow_add ‖q‖]
  exact (by ring : ‖A‖ ^ n * ‖A‖ * (‖q‖ ^ (n * (n + 1) / 2) * ‖q‖ ^ (n + 1)) =
    (‖A‖ * ‖q‖ ^ (n + 1)) * (‖A‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2))).trans_le
    (mul_le_mul_of_nonneg_right hn.le (by positivity))
private lemma tsum_pair_nat {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → E}
    (hf : Summable fun n : ℕ ↦ ‖f n‖) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
  have hpair : Summable fun k : ℕ ↦ ‖f (2 * k) + f (2 * k + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _)
      ((hf.comp_injective fun _ _ h ↦ by omega).add (hf.comp_injective fun _ _ h ↦ by omega))
  have hsum_eq (K : ℕ) : (∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1))) =
      ∑ n ∈ Finset.range (2 * K), f n := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  have hmul : Filter.Tendsto (fun K : ℕ ↦ 2 * K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      fun b ↦ ⟨b, by omega⟩
  exact ((hasSum_iff_tendsto_nat_of_summable_norm hpair).mpr
    ((hf.of_norm.hasSum.tendsto_sum_nat.comp hmul).congr fun K ↦ (hsum_eq K).symm)).tsum_eq.symm
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
private lemma qPochhammerInf_factors_ne_zero {q A : 𝕜} (hq : ‖q‖ < 1)
    (hA2q : qPochhammerInf (A ^ 2 * q) q ≠ 0) : qPochhammerInf (A ^ 2 * q) (q ^ 2) ≠ 0 ∧
      qPochhammerInf (A * q) q ≠ 0 ∧ qPochhammerInf (-A * q) q ≠ 0 := by
  have h := QCalculus.qPochhammerInf_eq_mul_even_odd (A ^ 2 * q) hq
  rw [show A ^ 2 * q * q = (A * q) ^ 2 by ring, QCalculus.qPochhammerInf_sq_eq_mul_neg (A * q) hq,
    show -(A * q) = -A * q by ring] at h
  exact ⟨left_ne_zero_of_mul (h ▸ hA2q), left_ne_zero_of_mul (right_ne_zero_of_mul (h ▸ hA2q)),
    right_ne_zero_of_mul (right_ne_zero_of_mul (h ▸ hA2q))⟩
private lemma one_sub_mul_pow_ne_zero {q a : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 1)
    (ha2q : qPochhammerInf (a ^ 2 * q) q ≠ 0) (r : ℕ) : 1 - a * q ^ r ≠ 0 := by
  cases r with
  | zero => rw [pow_zero, mul_one]; exact sub_ne_zero.mpr ha.symm
  | succ k =>
    have h := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
      (qPochhammerInf_factors_ne_zero hq ha2q).2.1 (k + 1)
    rw [qPochhammer_succ, mul_assoc, ← pow_succ'] at h; exact right_ne_zero_of_mul h
private lemma qPochhammerInf_shift_sq_ne_zero {q A : 𝕜} (hq : ‖q‖ < 1)
    (hA2q : qPochhammerInf (A ^ 2 * q) q ≠ 0) (k : ℕ) :
    qPochhammerInf ((A * q ^ k) ^ 2 * q) q ≠ 0 := by
  rw [show (A * q ^ k) ^ 2 * q = A ^ 2 * q * q ^ (2 * k) by ring]
  exact right_ne_zero_of_mul
    (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (A ^ 2 * q) (2 * k) ▸ hA2q)
private lemma tendsto_qPochhammer_pow_shift {q : 𝕜} (hq : ‖q‖ < 1) (A : 𝕜) :
    Filter.Tendsto (fun d : ℕ ↦ qPochhammer (A ^ 2 * q ^ (d + 3)) q (d + 1))
      Filter.atTop (nhds 1) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  let u : ℕ → 𝕜 := fun d ↦ A ^ 2 * q ^ (d + 3); let v : ℕ → 𝕜 := fun d ↦ u d * q ^ (d + 1)
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u, pow_add, mul_comm, mul_left_comm] using hpow.const_mul (A ^ 2 * q ^ 3)
  have hv0 : Filter.Tendsto v Filter.atTop (nhds 0) := by
    simpa [v] using hu0.mul (by simpa [pow_succ] using hpow.mul_const q)
  have hv := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq hv0
  have hdiv := (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq hu0).div hv
    (one_ne_zero : (1 : 𝕜) ≠ 0)
  rw [div_self (one_ne_zero : (1 : 𝕜) ≠ 0)] at hdiv
  refine hdiv.congr' ?_; filter_upwards [hv.eventually_ne (one_ne_zero : (1 : 𝕜) ≠ 0)] with d hd
  dsimp only [Pi.div_apply]
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (u d) (d + 1), mul_div_cancel_right₀ _ hd]
end PrivateHelpers

private def conjKernelTerm {F : Type*} [Field F] (q a : F) (m : ℕ) : F :=
  q ^ m * qPochhammer a q m * qPochhammer (a ^ 2 * q) (q ^ 2) m /
    (qPochhammer (-a * q) q m * qPochhammer q q m * qPochhammer (a ^ 2 * q) q m)
private def conjKernelRem {F : Type*} [Field F] (q A : F) (d : ℕ) : F :=
  (1 + A * q) * qPochhammer (A * q) q (d + 1) * qPochhammer (A ^ 2 * q ^ 3) (q ^ 2) (d + 1) /
    (qPochhammer q q (d + 1) * qPochhammer (-A * q ^ 2) q d * qPochhammer (A ^ 2 * q ^ 2) q (d + 1))
private lemma conjKernel_step {F : Type*} [Field F] (q A : F) (d : ℕ)
    (hqq : qPochhammer q q (d + 2) ≠ 0) (hnAq : qPochhammer (-A * q) q (d + 2) ≠ 0)
    (hA2q : qPochhammer (A ^ 2 * q) q (d + 3) ≠ 0) :
    (1 + A * q) ^ 2 * conjKernelTerm q A (d + 2) - A * q * conjKernelTerm q (A * q) (d + 1) =
      conjKernelRem q A (d + 1) - conjKernelRem q A d := by
  set P₁ := qPochhammer (A * q) q (d + 1); set P₂ := qPochhammer (A ^ 2 * q ^ 3) (q ^ 2) (d + 1)
  set Q₁ := qPochhammer q q (d + 1); set Q₂ := qPochhammer (-A * q ^ 2) q d
  set Q₃ := qPochhammer (A ^ 2 * q ^ 2) q (d + 1); set y := q ^ (d + 1)
  have hQ₁_s : qPochhammer q q (d + 2) = Q₁ * (1 - q * y) := qPochhammer_succ q q (d + 1)
  have hnAq2 : qPochhammer (-A * q ^ 2) q (d + 1) = Q₂ * (1 + A * q * y) := by
    rw [qPochhammer_succ]; dsimp [Q₂, y]; rw [pow_succ' q d]; ring
  have hnAq_s : qPochhammer (-A * q) q (d + 2) = (1 + A * q) * (Q₂ * (1 + A * q * y)) := by
    rw [qPochhammer_succ_left (-A * q) q (d + 1), show -A * q * q = -A * q ^ 2 by ring, hnAq2]; ring
  have hA2q_d2 : qPochhammer (A ^ 2 * q) q (d + 2) = (1 - A ^ 2 * q) * Q₃ := by
    rw [qPochhammer_succ_left (A ^ 2 * q) q (d + 1), show A ^ 2 * q * q = A ^ 2 * q ^ 2 by ring]
  have hA2q_d3 : qPochhammer (A ^ 2 * q) q (d + 3) =
      (1 - A ^ 2 * q) * (Q₃ * (1 - A ^ 2 * q ^ 2 * y)) := by
    rw [show d + 3 = (d + 2) + 1 by omega, qPochhammer_succ, hA2q_d2]; dsimp [y]
    rw [pow_succ' q (d + 1)]; ring
  have hQ₃ : Q₃ ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul (hA2q_d3 ▸ hA2q))
  have hfac : (1 - A * q) * (1 + A * q) ≠ 0 := by
    have hQ₃' : qPochhammer (A ^ 2 * q ^ 2) q (d + 1) ≠ 0 := hQ₃
    rw [qPochhammer_succ_left, show A ^ 2 * q ^ 2 = (A * q) ^ 2 by ring] at hQ₃'
    rw [show (1 - A * q) * (1 + A * q) = 1 - (A * q) ^ 2 by ring]; exact left_ne_zero_of_mul hQ₃'
  have hA2q3_sub : qPochhammer (A ^ 2 * q ^ 3) q (d + 1) =
      Q₃ * (1 - A ^ 2 * q ^ 2 * y) / ((1 - A * q) * (1 + A * q)) := by
    rw [eq_div_iff hfac]; have h1 := qPochhammer_succ_left (A ^ 2 * q ^ 2) q (d + 1)
    rw [show A ^ 2 * q ^ 2 * q = A ^ 2 * q ^ 3 by ring] at h1
    linear_combination h1.symm.trans (qPochhammer_succ (A ^ 2 * q ^ 2) q (d + 1))
  have hp2 : qPochhammer (A ^ 2 * q ^ 3) (q ^ 2) (d + 2) = P₂ * (1 - A ^ 2 * q ^ 3 * y ^ 2) := by
    rw [qPochhammer_succ]; dsimp [P₂, y]; rw [← pow_mul, mul_comm 2, pow_mul]
  dsimp only [conjKernelTerm, conjKernelRem]
  rw [pow_succ' q (d + 1), show q ^ (d + 1) = y from rfl, qPochhammer_succ_left A q (d + 1),
    qPochhammer_succ_left (A ^ 2 * q) (q ^ 2) (d + 1),
    show A ^ 2 * q * q ^ 2 = A ^ 2 * q ^ 3 by ring, show -(A * q) * q = -A * q ^ 2 by ring,
    show (A * q) ^ 2 * q = A ^ 2 * q ^ 3 by ring, hnAq_s, hQ₁_s, hA2q_d2, hnAq2, hA2q3_sub,
    qPochhammer_succ (A * q) q (d + 1), hp2, qPochhammer_succ (A ^ 2 * q ^ 2) q (d + 1)]
  change (1 + A * q) ^ 2 * (q * y * ((1 - A) * P₁) * ((1 - A ^ 2 * q) * P₂) /
        ((1 + A * q) * (Q₂ * (1 + A * q * y)) * (Q₁ * (1 - q * y)) * ((1 - A ^ 2 * q) * Q₃))) -
      A * q * (y * P₁ * P₂ / (Q₂ * (1 + A * q * y) * Q₁ *
        (Q₃ * (1 - A ^ 2 * q ^ 2 * y) / ((1 - A * q) * (1 + A * q))))) =
    (1 + A * q) * (P₁ * (1 - A * q * y)) * (P₂ * (1 - A ^ 2 * q ^ 3 * y ^ 2)) /
        (Q₁ * (1 - q * y) * (Q₂ * (1 + A * q * y)) * (Q₃ * (1 - A ^ 2 * q ^ 2 * y))) -
      (1 + A * q) * P₁ * P₂ / (Q₁ * Q₂ * Q₃)
  field_simp [left_ne_zero_of_mul (hnAq_s ▸ hnAq), left_ne_zero_of_mul hfac,
    left_ne_zero_of_mul (hA2q_d3 ▸ hA2q), left_ne_zero_of_mul (hQ₁_s ▸ hqq),
    left_ne_zero_of_mul (right_ne_zero_of_mul (hnAq_s ▸ hnAq)), hQ₃,
    right_ne_zero_of_mul (hQ₁_s ▸ hqq),
    right_ne_zero_of_mul (right_ne_zero_of_mul (hnAq_s ▸ hnAq)),
    right_ne_zero_of_mul (right_ne_zero_of_mul (hA2q_d3 ▸ hA2q))]; ring
private lemma conjKernel_partial_sum {F : Type*} [Field F] (q A : F) (d : ℕ)
    (hqq : qPochhammer q q (d + 1) ≠ 0) (hnAq : qPochhammer (-A * q) q (d + 1) ≠ 0)
    (hA2q : qPochhammer (A ^ 2 * q) q (d + 2) ≠ 0) :
    (1 + A * q) ^ 2 * (∑ m ∈ Finset.range (d + 2), conjKernelTerm q A m) -
        A * q * (∑ m ∈ Finset.range (d + 1), conjKernelTerm q (A * q) m) = conjKernelRem q A d := by
  induction d with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, conjKernelTerm,
      conjKernelRem, qPochhammer_zero, qPochhammer_one, pow_zero, pow_one, mul_one, div_one]
    have hsp : (1 - A ^ 2 * q) * (1 - A ^ 2 * q ^ 2) ≠ 0 := by
      rwa [qPochhammer_succ_left, qPochhammer_one,
        show A ^ 2 * q * q = A ^ 2 * q ^ 2 by ring] at hA2q
    rw [show 1 - -A * q = 1 + A * q by ring]
    field_simp [show 1 - q ≠ 0 by simpa using hqq,
      show 1 + A * q ≠ 0 by simpa [sub_neg_eq_add] using hnAq,
      left_ne_zero_of_mul hsp, right_ne_zero_of_mul hsp]; ring
  | succ d ih =>
    rw [show d + 1 + 2 = (d + 2) + 1 by omega, show d + 1 + 1 = (d + 1) + 1 by omega,
      Finset.sum_range_succ (conjKernelTerm q A) (d + 2),
      Finset.sum_range_succ (conjKernelTerm q (A * q)) (d + 1)]
    linear_combination ih (qPochhammer_ne_zero_le (by omega) hqq)
      (qPochhammer_ne_zero_le (by omega) hnAq) (qPochhammer_ne_zero_le (by omega) hA2q) +
      conjKernel_step q A d hqq hnAq hA2q
private lemma conjKernelRem_eq {F : Type*} [Field F] (q A : F) (d : ℕ)
    (hqq : qPochhammer q q (d + 1) ≠ 0) (hnAq : qPochhammer (-A * q) q (d + 1) ≠ 0)
    (hA2q : qPochhammer (A ^ 2 * q) q (d + 2) ≠ 0) :
    conjKernelRem q A d = qPochhammer (A ^ 2 * q ^ (d + 3)) q (d + 1) /
      (qPochhammer q q (d + 1) * qPochhammer (-A * q ^ 2) q d ^ 2) := by
  have h1 := QCalculus.qPochhammer_two_mul (A ^ 2 * q ^ 2) q (d + 1)
  rw [show A ^ 2 * q ^ 2 * q = A ^ 2 * q ^ 3 by ring, show A ^ 2 * q ^ 2 = (A * q) ^ 2 by ring,
    QCalculus.qPochhammer_sq_sq (A * q) q (d + 1), show -(A * q) = -A * q by ring,
    qPochhammer_succ_left (-A * q) q d, show -A * q * q = -A * q ^ 2 by ring,
    show 1 - -A * q = 1 + A * q by ring, show (A * q) ^ 2 = A ^ 2 * q ^ 2 by ring] at h1
  have h2 := qPochhammer_add (A ^ 2 * q ^ 2) q (d + 1) (d + 1)
  rw [show d + 1 + (d + 1) = 2 * (d + 1) by omega,
    show A ^ 2 * q ^ 2 * q ^ (d + 1) = A ^ 2 * q ^ (d + 3) by
      rw [show d + 3 = 2 + (d + 1) by omega, pow_add]; ring] at h2
  rw [qPochhammer_succ_left (-A * q) q d, show -A * q * q = -A * q ^ 2 by ring] at hnAq
  rw [qPochhammer_succ_left (A ^ 2 * q) q (d + 1),
    show A ^ 2 * q * q = A ^ 2 * q ^ 2 by ring] at hA2q
  dsimp [conjKernelRem]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hqq (right_ne_zero_of_mul hnAq))
      (right_ne_zero_of_mul hA2q)) (mul_ne_zero hqq (pow_ne_zero 2 (right_ne_zero_of_mul hnAq)))]
  linear_combination qPochhammer q q (d + 1) * qPochhammer (-A * q ^ 2) q d * (h1.symm.trans h2)

section AnalyticKernel
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
private noncomputable def conjKernelLHS (q A : 𝕜) : 𝕜 :=
  qPochhammerInf q q * qPochhammerInf (-A * q) q ^ 2 * ∑' m : ℕ, conjKernelTerm q A m
omit [CompleteSpace 𝕜] in
private lemma norm_conjKernelTerm_eq (q A : 𝕜) (m : ℕ) :
    ‖conjKernelTerm q A m‖ = ‖qPochhammer A q m‖ * ‖qPochhammer (A ^ 2 * q) (q ^ 2) m‖ *
      ‖(qPochhammer (-A * q) q m)⁻¹‖ * ‖(qPochhammer q q m)⁻¹‖ *
      ‖(qPochhammer (A ^ 2 * q) q m)⁻¹‖ * ‖q‖ ^ m := by
  dsimp only [conjKernelTerm]
  rw [div_eq_mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  ring

private lemma exists_conjKernel_slice_bound {q a : 𝕜} (hq : ‖q‖ < 1)
    (ha2q : qPochhammerInf (a ^ 2 * q) q ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r k m : ℕ,
      ‖qPochhammer a q (r + m)‖ * ‖qPochhammer (a ^ 2 * q) (q ^ 2) (r + m)‖ *
        ‖(qPochhammer (-a * q) q (r + m))⁻¹‖ * ‖(qPochhammer q q m)⁻¹‖ *
        ‖(qPochhammer (a ^ 2 * q) q k)⁻¹‖ ≤ K := by
  have hq2 := norm_sq_lt_one hq
  have hnaq := (qPochhammerInf_factors_ne_zero hq ha2q).2.2
  have hqq := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  refine ⟨Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (‖a ^ 2 * q‖ / (1 - ‖q ^ 2‖)) *
    ((1 + ‖-a * q‖) * Real.exp (‖-a * q‖ / (1 - ‖q‖)) / ‖qPochhammerInf (-a * q) q‖) *
    ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖) *
    ((1 + ‖a ^ 2 * q‖) * Real.exp (‖a ^ 2 * q‖ / (1 - ‖q‖)) / ‖qPochhammerInf (a ^ 2 * q) q‖),
    by positivity, fun r k m ↦ ?_⟩
  have b1 := QCalculus.norm_qPochhammer_le_exp a hq (r + m)
  have b2 := QCalculus.norm_qPochhammer_le_exp (a ^ 2 * q) hq2 (r + m)
  have b3 := QCalculus.norm_inv_qPochhammer_le hq hnaq (r + m)
  have b4 := QCalculus.norm_inv_qPochhammer_le hq hqq m
  have b5 := QCalculus.norm_inv_qPochhammer_le hq ha2q k
  gcongr

private lemma summable_norm_conjKernelTerm {q A : 𝕜} (hq : ‖q‖ < 1)
    (hA2q : qPochhammerInf (A ^ 2 * q) q ≠ 0) : Summable fun m : ℕ ↦ ‖conjKernelTerm q A m‖ := by
  obtain ⟨K, _, hK⟩ := exists_conjKernel_slice_bound hq hA2q
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left K)
  rw [norm_conjKernelTerm_eq]
  exact mul_le_mul_of_nonneg_right (by simpa using hK 0 m m) (by positivity)

private lemma exists_norm_conjKernelLHS_bound {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : 𝕜, ‖B‖ ≤ 1 / 2 → ‖conjKernelLHS q B‖ ≤ C := by
  have hq2 := norm_sq_lt_one hq
  have hqq := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  set Cq := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  set E := Real.exp ((1 - ‖q‖)⁻¹)
  set K := E * Real.exp ((1 - ‖q ^ 2‖)⁻¹) * E * Cq * E
  refine ⟨‖qPochhammerInf q q‖ * ((3 / 2) * E) ^ 2 * (K * (1 - ‖q‖)⁻¹),
    by positivity, fun B hB ↦ ?_⟩
  have hBq : ‖-B * q‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_neg]; exact (mul_le_of_le_one_right (norm_nonneg B) hq.le).trans hB
  have hB2q : ‖B ^ 2 * q‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) hq.le).trans (by nlinarith [norm_nonneg B])
  have hinf : ‖qPochhammerInf (-B * q) q‖ ≤ (3 / 2) * E :=
    (TauCeti.norm_qPochhammerInf_le hq (-B * q)).trans <| mul_le_mul
      ((norm_sub_le 1 (-B * q)).trans (by rw [norm_one]; linarith))
      (Real.exp_le_exp.mpr <| by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
          ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans (by linarith)))
      (by positivity) (by norm_num)
  have hterm (m : ℕ) : ‖conjKernelTerm q B m‖ ≤ K * ‖q‖ ^ m := by
    rw [norm_conjKernelTerm_eq]
    have b1 : ‖qPochhammer B q m‖ ≤ E :=
      (QCalculus.norm_qPochhammer_le_exp B hq m).trans <| Real.exp_le_exp.mpr <| by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith)
    have b2 : ‖qPochhammer (B ^ 2 * q) (q ^ 2) m‖ ≤ Real.exp ((1 - ‖q ^ 2‖)⁻¹) :=
      (QCalculus.norm_qPochhammer_le_exp (B ^ 2 * q) hq2 m).trans <| Real.exp_le_exp.mpr <| by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith)
    have b3 := norm_inv_qPochhammer_le_of_norm_le_half hq hBq m
    have b4 := QCalculus.norm_inv_qPochhammer_le hq hqq m
    have b5 := norm_inv_qPochhammer_le_of_norm_le_half hq hB2q m
    dsimp only [K, E]; gcongr
  have hsum := summable_norm_conjKernelTerm hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by linarith))
  have htsum : ‖∑' m : ℕ, conjKernelTerm q B m‖ ≤ K * (1 - ‖q‖)⁻¹ :=
    (norm_tsum_le_tsum_norm hsum).trans <| (hsum.tsum_le_tsum hterm
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left K)).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq])
  dsimp [conjKernelLHS]; rw [norm_mul, norm_mul, norm_pow]; gcongr

private lemma conjKernelLHS_recurrence {q A : 𝕜} (hq : ‖q‖ < 1)
    (hA2q : qPochhammerInf (A ^ 2 * q) q ≠ 0) :
    conjKernelLHS q A = 1 + A * q * conjKernelLHS q (A * q) := by
  have hqq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hnAq_inf := (qPochhammerInf_factors_ne_zero hq hA2q).2.2
  have hAq2_inf := qPochhammerInf_shift_sq_ne_zero hq hA2q 1
  rw [pow_one] at hAq2_inf
  have hnAq2_inf : qPochhammerInf (-A * q ^ 2) q ≠ 0 := by
    simpa [show -(A * q) * q = -A * q ^ 2 by ring] using
      (qPochhammerInf_factors_ne_zero hq hAq2_inf).2.2
  have s1 := (summable_norm_conjKernelTerm hq hA2q).of_norm.hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 2)
  have s2 := (summable_norm_conjKernelTerm hq hAq2_inf).of_norm.hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  have hden := mul_ne_zero hqq_inf (pow_ne_zero 2 hnAq2_inf)
  have hlim_rhs := (tendsto_qPochhammer_pow_shift hq A).div
    (((TauCeti.tendsto_qPochhammer hq q).comp (Filter.tendsto_add_atTop_nat 1)).mul
      ((TauCeti.tendsto_qPochhammer hq (-A * q ^ 2)).pow 2)) hden
  have hlim_eq := tendsto_nhds_unique
    ((s1.const_mul ((1 + A * q) ^ 2)).sub (s2.const_mul (A * q))) <| hlim_rhs.congr fun d ↦ by
      have hq1 := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqq_inf (d + 1)
      have hq2 := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hnAq_inf (d + 1)
      have hq3 := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hA2q (d + 2)
      exact ((conjKernel_partial_sum q A d hq1 hq2 hq3).trans
        (conjKernelRem_eq q A d hq1 hq2 hq3)).symm
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-A * q)
  rw [show 1 - -A * q = 1 + A * q by ring, show -A * q * q = -A * q ^ 2 by ring] at hshift
  have hmul := congr_arg (qPochhammerInf q q * qPochhammerInf (-A * q ^ 2) q ^ 2 * ·) hlim_eq
  rw [mul_div_cancel₀ _ hden] at hmul
  dsimp [conjKernelLHS]; rw [hshift, show -(A * q) * q = -A * q ^ 2 by ring]
  linear_combination hmul

private lemma conjKernelLHS_eq_tsum_tri {q A : 𝕜} (hq : ‖q‖ < 1)
    (hA2q : qPochhammerInf (A ^ 2 * q) q ≠ 0) :
    conjKernelLHS q A = ∑' n : ℕ, A ^ n * q ^ (n * (n + 1) / 2) := by
  have hiter (N : ℕ) : conjKernelLHS q A =
      (∑ n ∈ Finset.range N, A ^ n * q ^ (n * (n + 1) / 2)) +
        A ^ N * q ^ (N * (N + 1) / 2) * conjKernelLHS q (A * q ^ N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, conjKernelLHS_recurrence hq (qPochhammerInf_shift_sq_ne_zero hq hA2q N),
        Finset.sum_range_succ, show A * q ^ N * q = A * q ^ (N + 1) by rw [pow_succ]; ring,
        tri_succ N, pow_succ A N, pow_add q (N * (N + 1) / 2) (N + 1)]; ring
  obtain ⟨C, _, hC⟩ := exists_norm_conjKernelLHS_bound hq
  have hAqN : Filter.Tendsto (fun N : ℕ ↦ ‖A * q ^ N‖) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul A).norm
  have htri_sum := summable_norm_pow_tri hq A
  have hrem0 : Filter.Tendsto
      (fun N : ℕ ↦ A ^ N * q ^ (N * (N + 1) / 2) * conjKernelLHS q (A * q ^ N))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [zero_mul] using htri_sum.tendsto_atTop_zero.mul_const C)
    filter_upwards [hAqN.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _ hN.le) (norm_nonneg _)
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := conjKernelLHS q A)).congr hiter)
    (by simpa using htri_sum.of_norm.hasSum.tendsto_sum_nat.add hrem0)

/-- Analytic evaluation of the `r = 0` conjugate-Bailey kernel over any complete normed field `𝕜`
with `‖q‖ < 1` and `(A^2 q; q)_∞ ≠ 0`. -/
theorem conj_bailey_kernel_zero {q A : 𝕜} (hq : ‖q‖ < 1) (hA2q : qPochhammerInf (A ^ 2 * q) q ≠ 0) :
    qPochhammerInf q q * qPochhammerInf (-A * q) q ^ 2 *
      (∑' m : ℕ, q ^ m * qPochhammer A q m * qPochhammer (A ^ 2 * q) (q ^ 2) m /
        (qPochhammer (-A * q) q m * qPochhammer q q m * qPochhammer (A ^ 2 * q) q m)) =
      ∑' k : ℕ, (1 + A * q ^ (2 * k + 1)) * A ^ (2 * k) * q ^ (2 * k ^ 2 + k) := by
  change conjKernelLHS q A = _
  rw [conjKernelLHS_eq_tsum_tri hq hA2q, tsum_pair_nat (summable_norm_pow_tri hq A)]
  refine tsum_congr fun k ↦ ?_
  have heven : 2 * k * (2 * k + 1) / 2 = 2 * k ^ 2 + k := by
    rw [show 2 * k * (2 * k + 1) = 2 * (2 * k ^ 2 + k) by ring, Nat.mul_div_right _ two_pos]
  have hodd : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k ^ 2 + k) + (2 * k + 1) := by
    rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k ^ 2 + k) + (2 * k + 1)) by ring,
      Nat.mul_div_right _ two_pos]
  rw [heven, hodd, pow_succ A (2 * k), pow_add q (2 * k ^ 2 + k) (2 * k + 1)]; ring

/-- Shifted conjugate-Bailey kernel evaluation for arbitrary `r : ℕ` over any complete normed field
`𝕜` with `‖q‖ < 1`, `a ≠ 1`, and `(a^2 q; q)_∞ ≠ 0`. -/
theorem conj_bailey_kernel {q a : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 1)
    (ha2q : qPochhammerInf (a ^ 2 * q) q ≠ 0) (r : ℕ) :
    qPochhammerInf q q * qPochhammerInf (-a * q) q ^ 2 *
      (∑' m : ℕ, q ^ (r + m) * qPochhammer a q (r + m) * qPochhammer (a ^ 2 * q) (q ^ 2) (r + m) /
        (qPochhammer (-a * q) q (r + m) * qPochhammer q q m *
          qPochhammer (a ^ 2 * q) q (2 * r + m))) =
      (1 - a) * ∑' n : ℕ, (1 + a * q ^ (r + 2 * n + 1)) / (1 - a * q ^ r) *
        a ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n * r + n + r) := by
  set A : 𝕜 := a * q ^ r
  obtain ⟨ha2_ev, haq_inf, hnaq_inf⟩ := qPochhammerInf_factors_ne_zero hq ha2q
  have hA2q := qPochhammerInf_shift_sq_ne_zero hq ha2q r
  have h1ar := one_sub_mul_pow_ne_zero hq ha ha2q r
  have haq_r := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq haq_inf r
  have hnaq_r := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hnaq_inf r
  have ha2_r := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero (norm_sq_lt_one hq) ha2_ev r
  have ha_r := (qPochhammer_succ a q r).symm.trans (qPochhammer_succ_left a q r)
  have ha2q_2r : qPochhammer (a ^ 2 * q) q (2 * r) =
      qPochhammer (a ^ 2 * q) (q ^ 2) r * qPochhammer (a * q) q r * qPochhammer (-a * q) q r := by
    have h := QCalculus.qPochhammer_two_mul (a ^ 2 * q) q r
    rw [show a ^ 2 * q * q = (a * q) ^ 2 by ring, QCalculus.qPochhammer_sq_sq (a * q) q r,
      show -(a * q) = -a * q by ring] at h; linear_combination h
  have hterm (m : ℕ) : q ^ (r + m) * qPochhammer a q (r + m) *
        qPochhammer (a ^ 2 * q) (q ^ 2) (r + m) /
        (qPochhammer (-a * q) q (r + m) * qPochhammer q q m *
          qPochhammer (a ^ 2 * q) q (2 * r + m)) =
      ((1 - a) * q ^ r / ((1 - a * q ^ r) * qPochhammer (-a * q) q r ^ 2)) *
        conjKernelTerm q A m := by
    have hqq_m := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) m
    have hnAq_m := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
      (qPochhammerInf_factors_ne_zero hq hA2q).2.2 m
    have hA2q_m := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hA2q m
    rw [pow_add q r m, qPochhammer_add a q r m, show a * q ^ r = A from rfl,
      qPochhammer_add (a ^ 2 * q) (q ^ 2) r m,
      show a ^ 2 * q * (q ^ 2) ^ r = A ^ 2 * q by dsimp [A]; rw [← pow_mul]; ring,
      qPochhammer_add (-a * q) q r m, show -a * q * q ^ r = -A * q by dsimp [A]; ring,
      qPochhammer_add (a ^ 2 * q) q (2 * r) m,
      show a ^ 2 * q * q ^ (2 * r) = A ^ 2 * q by dsimp [A]; rw [pow_mul']; ring, ha2q_2r]
    dsimp only [conjKernelTerm]
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hnaq_r hnAq_m) hqq_m)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero ha2_r haq_r) hnaq_r) hA2q_m))
      (mul_ne_zero (mul_ne_zero h1ar (pow_ne_zero 2 hnaq_r))
        (mul_ne_zero (mul_ne_zero hnAq_m hqq_m) hA2q_m))]
    linear_combination q ^ r * q ^ m * qPochhammer A q m * qPochhammer (A ^ 2 * q) (q ^ 2) m *
      qPochhammer (a ^ 2 * q) (q ^ 2) r * qPochhammer (-a * q) q r ^ 2 *
      qPochhammer (-A * q) q m * qPochhammer q q m * qPochhammer (A ^ 2 * q) q m * ha_r
  have hcancel : qPochhammerInf q q * (qPochhammer (-a * q) q r * qPochhammerInf (-A * q) q) ^ 2 *
      (((1 - a) * q ^ r / ((1 - a * q ^ r) * qPochhammer (-a * q) q r ^ 2)) *
        ∑' m : ℕ, conjKernelTerm q A m) =
      (1 - a) * ((1 - a * q ^ r)⁻¹ * q ^ r * conjKernelLHS q A) := by
    dsimp [conjKernelLHS]; rw [div_eq_mul_inv, mul_inv, mul_pow]
    linear_combination (1 - a) * (1 - a * q ^ r)⁻¹ * q ^ r * qPochhammerInf q q *
      qPochhammerInf (-A * q) q ^ 2 * (∑' m : ℕ, conjKernelTerm q A m) *
      mul_inv_cancel₀ (pow_ne_zero 2 hnaq_r)
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-a * q) r,
    show -a * q * q ^ r = -A * q by dsimp [A]; ring, tsum_congr hterm, tsum_mul_left, hcancel,
    show conjKernelLHS q A = _ from conj_bailey_kernel_zero hq hA2q, ← tsum_mul_left]
  congr 1; refine tsum_congr fun n ↦ ?_
  dsimp [A]; rw [mul_pow, ← pow_mul, show r + 2 * n + 1 = r + (2 * n + 1) by omega,
    pow_add q r (2 * n + 1),
    show 2 * n ^ 2 + 2 * n * r + n + r = r * (2 * n) + (2 * n ^ 2 + n) + r by ring,
    pow_add, pow_add, div_eq_mul_inv]; ring

private lemma summable_conj_bailey_diag {a q : 𝕜} {α : ℕ → 𝕜} (hq : ‖q‖ < 1)
    (ha2q : qPochhammerInf (a ^ 2 * q) q ≠ 0) (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖q‖ ^ r) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ (p.1 + p.2) * qPochhammer a q (p.1 + p.2) *
          qPochhammer (a ^ 2 * q) (q ^ 2) (p.1 + p.2) / qPochhammer (-a * q) q (p.1 + p.2) *
        (α p.1 / (qPochhammer (a ^ 2 * q) q ((p.1 + p.2) + p.1) *
          qPochhammer q q ((p.1 + p.2) - p.1)))‖ := by
  obtain ⟨K, _, hK⟩ := exists_conjKernel_slice_bound hq ha2q
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨r, m⟩ ↦ ?_)
    (hα.mul_of_nonneg ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left K)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  dsimp only; rw [Nat.add_sub_cancel_left, div_eq_mul_inv, div_eq_mul_inv, mul_inv, pow_add,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  exact (by ring : _ = (‖α r‖ * ‖q‖ ^ r) * ((‖qPochhammer a q (r + m)‖ *
    ‖qPochhammer (a ^ 2 * q) (q ^ 2) (r + m)‖ * ‖(qPochhammer (-a * q) q (r + m))⁻¹‖ *
    ‖(qPochhammer q q m)⁻¹‖ * ‖(qPochhammer (a ^ 2 * q) q (r + m + r))⁻¹‖) * ‖q‖ ^ m)).trans_le
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hK r (r + m + r) m) (by positivity)) (by positivity))

private lemma summable_norm_conj_bailey_rhs {a q : 𝕜} {α : ℕ → 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 1)
    (ha2q : qPochhammerInf (a ^ 2 * q) q ≠ 0) (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖q‖ ^ r) :
    Summable fun p : ℕ × ℕ ↦ ‖(1 + a * q ^ (p.1 + 2 * p.2 + 1)) / (1 - a * q ^ p.1) *
      a ^ (2 * p.2) * q ^ (2 * p.2 ^ 2 + 2 * p.2 * p.1 + p.2 + p.1) * α p.1‖ := by
  have haq := (qPochhammerInf_factors_ne_zero hq ha2q).2.1
  set Cinv := max ‖(1 - a)⁻¹‖ (Real.exp (‖a * q‖ / (1 - ‖q‖)) *
    ((1 + ‖a * q‖) * Real.exp (‖a * q‖ / (1 - ‖q‖)) / ‖qPochhammerInf (a * q) q‖))
  have hCinv0 : 0 ≤ Cinv := le_max_of_le_left (norm_nonneg _)
  have hinv_le (r : ℕ) : ‖(1 - a * q ^ r)⁻¹‖ ≤ Cinv := by
    cases r with
    | zero => rw [pow_zero, mul_one]; exact le_max_left _ _
    | succ k =>
      have hk_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq haq k
      rw [show (1 - a * q ^ (k + 1))⁻¹ =
          qPochhammer (a * q) q k * (qPochhammer (a * q) q (k + 1))⁻¹ by
        rw [qPochhammer_succ (a * q) q k, mul_assoc a q (q ^ k), ← pow_succ' q k]
        field_simp [hk_ne, one_sub_mul_pow_ne_zero hq ha ha2q (k + 1)], norm_mul]
      exact (mul_le_mul (QCalculus.norm_qPochhammer_le_exp (a * q) hq k)
        (QCalculus.norm_inv_qPochhammer_le hq haq (k + 1)) (norm_nonneg _)
        (Real.exp_nonneg _)).trans (le_max_right _ _)
  have hn_sum : Summable fun n : ℕ ↦
      (1 + ‖a‖) * Cinv * (‖a‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2 + n)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_norm_pow_tri hq (a ^ 2)).mul_left ((1 + ‖a‖) * Cinv))
    gcongr; rw [norm_mul, norm_pow, norm_pow, norm_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq.le
      ((Nat.div_le_self _ 2).trans (by nlinarith))) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨r, n⟩ ↦ ?_)
    (hα.mul_of_nonneg hn_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  dsimp only; rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have hnum : ‖1 + a * q ^ (r + 2 * n + 1)‖ ≤ 1 + ‖a‖ := (norm_add_le 1 _).trans <| by
    rw [norm_one, norm_mul, norm_pow]
    exact add_le_add_right
      (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)) 1
  have hinv_r := hinv_le r
  have hqpow : ‖q‖ ^ (2 * n ^ 2 + 2 * n * r + n + r) ≤ ‖q‖ ^ (2 * n ^ 2 + n) * ‖q‖ ^ r := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  calc ‖1 + a * q ^ (r + 2 * n + 1)‖ * ‖(1 - a * q ^ r)⁻¹‖ * ‖a‖ ^ (2 * n) *
        ‖q‖ ^ (2 * n ^ 2 + 2 * n * r + n + r) * ‖α r‖
      ≤ (1 + ‖a‖) * Cinv * ‖a‖ ^ (2 * n) * (‖q‖ ^ (2 * n ^ 2 + n) * ‖q‖ ^ r) * ‖α r‖ := by gcongr
    _ = (‖α r‖ * ‖q‖ ^ r) * ((1 + ‖a‖) * Cinv * (‖a‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2 + n))) := by ring

/-- **Lemma 1** (`\label{thm ConjBailey}`, Equation `(7.1)` of Andrews–El Bachraoui,
`arXiv:2412.11508v1`): conjugate-Bailey identity for any Bailey pair `(α, β)` relative to `a^2`. -/
theorem tsum_conj_bailey {a q : 𝕜} {α β : ℕ → 𝕜}
    (hpair : QCalculus.IsBaileyPair (a ^ 2) q α β) (hq : ‖q‖ < 1) (ha : a ≠ 1)
    (ha2q : qPochhammerInf (a ^ 2 * q) q ≠ 0) (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖q‖ ^ r) :
    qPochhammerInf q q * qPochhammerInf (-a * q) q ^ 2 *
      (∑' n : ℕ, q ^ n * qPochhammer a q n * qPochhammer (a ^ 2 * q) (q ^ 2) n /
        qPochhammer (-a * q) q n * β n) =
      (1 - a) * ∑' r : ℕ, ∑' n : ℕ, (1 + a * q ^ (r + 2 * n + 1)) / (1 - a * q ^ r) *
        a ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n * r + n + r) * α r := by
  let F : ℕ → ℕ → 𝕜 := fun n r ↦
    q ^ n * qPochhammer a q n * qPochhammer (a ^ 2 * q) (q ^ 2) n / qPochhammer (-a * q) q n *
      (α r / (qPochhammer (a ^ 2 * q) q (n + r) * qPochhammer q q (n - r)))
  have hF_diag (r m : ℕ) : F (r + m) r =
      (q ^ (r + m) * qPochhammer a q (r + m) * qPochhammer (a ^ 2 * q) (q ^ 2) (r + m) /
        (qPochhammer (-a * q) q (r + m) * qPochhammer q q m *
          qPochhammer (a ^ 2 * q) q (2 * r + m))) * α r := by
    dsimp [F]; rw [Nat.add_sub_cancel_left, show r + m + r = 2 * r + m by omega]; ring
  rw [tsum_congr (fun n ↦ by rw [hpair n, Finset.mul_sum]),
    QCalculus.tsum_range_triangular (F := F) (summable_conj_bailey_diag hq ha2q hα).of_norm,
    ← tsum_mul_left]
  calc (∑' r : ℕ, qPochhammerInf q q * qPochhammerInf (-a * q) q ^ 2 * ∑' m : ℕ, F (r + m) r)
      = ∑' r : ℕ, ((1 - a) * ∑' n : ℕ, (1 + a * q ^ (r + 2 * n + 1)) / (1 - a * q ^ r) *
          a ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n * r + n + r)) * α r :=
          tsum_congr fun r ↦ by
            rw [tsum_congr (hF_diag r), tsum_mul_right,
              ← mul_assoc (qPochhammerInf q q * qPochhammerInf (-a * q) q ^ 2),
              conj_bailey_kernel hq ha ha2q r]
    _ = _ := by rw [← tsum_mul_left]; exact tsum_congr fun r ↦ by rw [mul_assoc, ← tsum_mul_right]

/-- Uncurried `ℕ × ℕ` double-series formulation of Lemma 1. -/
theorem tsum_conj_bailey_prod {a q : 𝕜} {α β : ℕ → 𝕜}
    (hpair : QCalculus.IsBaileyPair (a ^ 2) q α β) (hq : ‖q‖ < 1) (ha : a ≠ 1)
    (ha2q : qPochhammerInf (a ^ 2 * q) q ≠ 0) (hα : Summable fun r : ℕ ↦ ‖α r‖ * ‖q‖ ^ r) :
    qPochhammerInf q q * qPochhammerInf (-a * q) q ^ 2 *
      (∑' n : ℕ, q ^ n * qPochhammer a q n * qPochhammer (a ^ 2 * q) (q ^ 2) n /
        qPochhammer (-a * q) q n * β n) =
      (1 - a) * ∑' p : ℕ × ℕ, (1 + a * q ^ (p.1 + 2 * p.2 + 1)) / (1 - a * q ^ p.1) *
        a ^ (2 * p.2) * q ^ (2 * p.2 ^ 2 + 2 * p.2 * p.1 + p.2 + p.1) * α p.1 := by
  rw [tsum_conj_bailey hpair hq ha ha2q hα,
    (summable_norm_conj_bailey_rhs hq ha ha2q hα).of_norm.tsum_prod]

end AnalyticKernel

section BaileyPairs

variable {F : Type*} [Field F]

/-- Lovejoy's `α`-sequence relative to `q^2` (Equation `(7.2)`). -/
def lovejoyBaileyAlpha (q : F) (n : ℕ) : F := q ^ (n ^ 2 + n) * (1 - q ^ (2 * n + 2)) / (1 - q ^ 2)

/-- Defining formula for `lovejoyBaileyAlpha`. -/
theorem lovejoyBaileyAlpha_def (q : F) (n : ℕ) :
    lovejoyBaileyAlpha q n = q ^ (n ^ 2 + n) * (1 - q ^ (2 * n + 2)) / (1 - q ^ 2) := by rfl

/-- Value of `lovejoyBaileyAlpha q 0` when `1 - q^2 ≠ 0`. -/
theorem lovejoyBaileyAlpha_zero {q : F} (hq2 : 1 - q ^ 2 ≠ 0) : lovejoyBaileyAlpha q 0 = 1 := by
  simp [lovejoyBaileyAlpha_def, div_self hq2]

/-- Lovejoy's `β`-sequence relative to `q^2` (Equation `(7.2)`). -/
def lovejoyBaileyBeta (q : F) (n : ℕ) : F := (qPochhammer q q n * qPochhammer (q ^ 2) q n)⁻¹

/-- Defining formula for `lovejoyBaileyBeta`. -/
theorem lovejoyBaileyBeta_def (q : F) (n : ℕ) :
    lovejoyBaileyBeta q n = (qPochhammer q q n * qPochhammer (q ^ 2) q n)⁻¹ := by rfl

/-- At `n = 0`, `lovejoyBaileyBeta q 0 = 1`. -/
@[simp] theorem lovejoyBaileyBeta_zero (q : F) : lovejoyBaileyBeta q 0 = 1 := by
  simp [lovejoyBaileyBeta_def]

/-- Equation `(7.2)` (`\label{BP-D}`, Lovejoy 2012): `(lovejoyBaileyAlpha q, lovejoyBaileyBeta q)`
is a Bailey pair relative to `q^2` whenever `(q; q)_m ≠ 0` for all `m : ℕ`. -/
theorem isBaileyPair_lovejoy {q : F} (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) :
    QCalculus.IsBaileyPair (q ^ 2) q (lovejoyBaileyAlpha q) (lovejoyBaileyBeta q) := by
  have h1q2 : 1 - q ^ 2 ≠ 0 := by
    have h2 := hq 2; rw [qPochhammer_succ, qPochhammer_one, pow_one, ← sq] at h2
    exact right_ne_zero_of_mul h2
  have hq2_ne (m : ℕ) : qPochhammer (q ^ 2) q m ≠ 0 := by
    have hm := hq (m + 1); rw [qPochhammer_succ_left, ← sq] at hm; exact right_ne_zero_of_mul hm
  have hq3_ne (m : ℕ) : qPochhammer (q ^ 3) q m ≠ 0 := by
    have hm := hq2_ne (m + 1); rw [qPochhammer_succ_left, show q ^ 2 * q = q ^ 3 by ring] at hm
    exact right_ne_zero_of_mul hm
  intro n
  let W : ℕ → F := fun r ↦
    q ^ (r ^ 2 + r) / (qPochhammer q q (n - r) * qPochhammer (q ^ 2) q (n + r))
  have hstep : ∀ r ∈ Finset.range n,
      lovejoyBaileyAlpha q r / (qPochhammer (q ^ 2 * q) q (n + r) * qPochhammer q q (n - r)) =
      W r - W (r + 1) := fun r hr ↦ by
    have hrn := Finset.mem_range.mp hr
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    have hqq_s : qPochhammer q q (n - r) = qPochhammer q q (n - (r + 1)) * (1 - q ^ (n - r)) := by
      conv_lhs => rw [hsub, qPochhammer_succ]
      rw [← pow_succ', ← hsub]
    have hq2_s : qPochhammer (q ^ 2) q (n + (r + 1)) =
        qPochhammer (q ^ 2) q (n + r) * (1 - q ^ (n + r + 2)) := by
      rw [show n + (r + 1) = (n + r) + 1 by omega, qPochhammer_succ, ← pow_add,
        show 2 + (n + r) = n + r + 2 by omega]
    have hq3_rel : (1 - q ^ 2) * qPochhammer (q ^ 2 * q) q (n + r) =
        qPochhammer (q ^ 2) q (n + r) * (1 - q ^ (n + r + 2)) := by
      rw [← qPochhammer_succ_left (q ^ 2) q (n + r), show n + r + 1 = n + (r + 1) by omega, hq2_s]
    have hexp1 : q ^ ((r + 1) ^ 2 + (r + 1)) = q ^ (r ^ 2 + r) * q ^ (2 * r + 2) := by
      rw [← pow_add]; congr 1; ring
    have hexp2 : q ^ (2 * r + 2) * q ^ (n - r) = q ^ (n + r + 2) := by
      rw [← pow_add]; congr 1; omega
    dsimp [W, lovejoyBaileyAlpha]; rw [hqq_s, hq2_s, hexp1,
      show qPochhammer (q ^ 2 * q) q (n + r) =
        qPochhammer (q ^ 2) q (n + r) * (1 - q ^ (n + r + 2)) / (1 - q ^ 2) by
          rw [eq_div_iff h1q2]; linear_combination hq3_rel]
    field_simp [h1q2, right_ne_zero_of_mul (hqq_s ▸ hq (n - r)),
      right_ne_zero_of_mul (hq2_s ▸ hq2_ne (n + (r + 1))), hq (n - (r + 1)), hq2_ne (n + r)]
    linear_combination -q ^ (r ^ 2 + r) * hexp2
  have hlast : lovejoyBaileyAlpha q n /
      (qPochhammer (q ^ 2 * q) q (n + n) * qPochhammer q q (n - n)) = W n := by
    have hq3_rel : (1 - q ^ 2) * qPochhammer (q ^ 2 * q) q (n + n) =
        qPochhammer (q ^ 2) q (n + n) * (1 - q ^ (2 * n + 2)) := by
      rw [← qPochhammer_succ_left (q ^ 2) q (n + n), qPochhammer_succ, ← pow_add,
        show 2 + (n + n) = 2 * n + 2 by omega]
    dsimp [W, lovejoyBaileyAlpha]; rw [Nat.sub_self, qPochhammer_zero, mul_one, one_mul]
    have hq3_nn : qPochhammer (q ^ 2 * q) q (n + n) ≠ 0 := by
      rw [show q ^ 2 * q = q ^ 3 by ring]; exact hq3_ne (n + n)
    rw [div_div, div_eq_div_iff (mul_ne_zero h1q2 hq3_nn) (hq2_ne (n + n))]
    linear_combination -q ^ (n ^ 2 + n) * hq3_rel
  rw [Finset.sum_range_succ, Finset.sum_congr rfl hstep, Finset.sum_range_sub' W n, hlast,
    sub_add_cancel]; simp [W, lovejoyBaileyBeta]

/-- Slater's `α`-sequence relative to `1` (Equation `(8.1)`, Slater 1951 H(1),
repairing the duplicate `if n = 0` condition on line 772 of `arXiv:2412.11508v1`). -/
def slaterBaileyAlpha (q : F) (n : ℕ) : F :=
  if n = 0 then 1 else q ^ (n ^ 2) * (q ^ n - (q ^ n)⁻¹)

/-- Defining formula for `slaterBaileyAlpha`. -/
theorem slaterBaileyAlpha_def (q : F) (n : ℕ) :
    slaterBaileyAlpha q n = if n = 0 then 1 else q ^ (n ^ 2) * (q ^ n - (q ^ n)⁻¹) := by rfl

/-- At `n = 0`, `slaterBaileyAlpha q 0 = 1`. -/
@[simp] theorem slaterBaileyAlpha_zero (q : F) : slaterBaileyAlpha q 0 = 1 := by rfl

/-- For `r : ℕ`, `slaterBaileyAlpha q (r + 1) = q^{(r+1)^2} (q^{r+1} - (q^{r+1})⁻¹)`. -/
@[simp] theorem slaterBaileyAlpha_succ (q : F) (r : ℕ) :
    slaterBaileyAlpha q (r + 1) = q ^ ((r + 1) ^ 2) * (q ^ (r + 1) - (q ^ (r + 1))⁻¹) := by
  simp [slaterBaileyAlpha_def]

/-- Difference-of-powers rewrite of `slaterBaileyAlpha q (r + 1)` when `q ≠ 0`. -/
theorem slaterBaileyAlpha_succ_eq_sub {q : F} (hq0 : q ≠ 0) (r : ℕ) :
    slaterBaileyAlpha q (r + 1) = q ^ ((r + 1) ^ 2 + (r + 1)) - q ^ (r ^ 2 + r) := by
  have hexp : (r + 1) ^ 2 = (r ^ 2 + r) + (r + 1) := by ring
  conv_lhs => rw [slaterBaileyAlpha_succ, hexp, pow_add q (r ^ 2 + r) (r + 1), mul_sub,
    mul_inv_cancel_right₀ (pow_ne_zero (r + 1) hq0), ← pow_add, ← hexp, ← pow_add]

/-- Slater's `β`-sequence relative to `1` (Equation `(8.1)`). -/
def slaterBaileyBeta (q : F) (n : ℕ) : F := q ^ n / qPochhammer q q n ^ 2

/-- Defining formula for `slaterBaileyBeta`. -/
theorem slaterBaileyBeta_def (q : F) (n : ℕ) :
    slaterBaileyBeta q n = q ^ n / qPochhammer q q n ^ 2 := by rfl

/-- At `n = 0`, `slaterBaileyBeta q 0 = 1`. -/
@[simp] theorem slaterBaileyBeta_zero (q : F) : slaterBaileyBeta q 0 = 1 := by
  simp [slaterBaileyBeta_def]

/-- Equation `(8.1)` (`\label{BP-B}`, Slater 1951 H(1) p. 468): `(slaterBaileyAlpha q,
slaterBaileyBeta q)` is a Bailey pair relative to `1` whenever `q ≠ 0` and `(q; q)_m ≠ 0`. -/
theorem isBaileyPair_slater {q : F} (hq0 : q ≠ 0) (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) :
    QCalculus.IsBaileyPair 1 q (slaterBaileyAlpha q) (slaterBaileyBeta q) := by
  intro n
  let D : ℕ → F := fun r ↦ qPochhammer q q (n + r) * qPochhammer q q (n - r)
  let U : ℕ → F := fun r ↦ q ^ (r ^ 2 + r) / D r
  let Z : ℕ → F := fun r ↦ q ^ (n + r ^ 2) / D r
  simp_rw [show ∀ r, qPochhammer (1 * q) q (n + r) * qPochhammer q q (n - r) = D r from
    fun _ ↦ by dsimp [D]; rw [one_mul]]
  rw [Finset.sum_range_succ', show slaterBaileyAlpha q 0 / D 0 = U 0 by simp [U],
    Finset.sum_congr rfl (fun r _ ↦ by rw [slaterBaileyAlpha_succ_eq_sub hq0 r, sub_div] :
      ∀ r ∈ Finset.range n, slaterBaileyAlpha q (r + 1) / D (r + 1) =
        U (r + 1) - q ^ (r ^ 2 + r) / D (r + 1)),
    Finset.sum_sub_distrib, sub_add_eq_add_sub, ← Finset.sum_range_succ' U n,
    Finset.sum_range_succ U n, add_comm _ (U n), add_sub_assoc, ← Finset.sum_sub_distrib, add_comm]
  have htel : ∀ r ∈ Finset.range n,
      U r - q ^ (r ^ 2 + r) / D (r + 1) = Z r - Z (r + 1) := fun r hr ↦ by
    have hrn := Finset.mem_range.mp hr
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    have hnr_s : qPochhammer q q (n - r) = qPochhammer q q (n - (r + 1)) * (1 - q ^ (n - r)) := by
      conv_lhs => rw [hsub, qPochhammer_succ]
      rw [← pow_succ', ← hsub]
    have hnr_a : qPochhammer q q (n + (r + 1)) =
        qPochhammer q q (n + r) * (1 - q ^ (n + r + 1)) := by
      rw [show n + (r + 1) = (n + r) + 1 by omega, qPochhammer_succ, ← pow_succ']
    have hDr : D r ≠ 0 := mul_ne_zero (hq (n + r)) (hq (n - r))
    have hDr1 : D (r + 1) ≠ 0 := mul_ne_zero (hq (n + (r + 1))) (hq (n - (r + 1)))
    have hexp1 : q ^ (r ^ 2 + r) * q ^ (n - r) = q ^ (n + r ^ 2) := by
      rw [← pow_add]; congr 1; omega
    have hexp2 : q ^ (r ^ 2 + r) * q ^ (n + r + 1) = q ^ (n + (r + 1) ^ 2) := by
      rw [← pow_add]; congr 1; ring
    have hexp3 : q ^ (n + r ^ 2) * q ^ (n + r + 1) = q ^ (n + (r + 1) ^ 2) * q ^ (n - r) := by
      have hsq : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
      rw [← pow_add, ← pow_add]; congr 1; omega
    change q ^ (r ^ 2 + r) / D r - q ^ (r ^ 2 + r) / D (r + 1) =
      q ^ (n + r ^ 2) / D r - q ^ (n + (r + 1) ^ 2) / D (r + 1)
    rw [div_sub_div _ _ hDr hDr1, div_sub_div _ _ hDr hDr1]; congr 1
    dsimp [D]; rw [hnr_s, hnr_a]
    linear_combination qPochhammer q q (n + r) * qPochhammer q q (n - (r + 1)) *
      (hexp1 - hexp2 + hexp3)
  rw [Finset.sum_congr rfl htel, Finset.sum_range_sub' Z n,
    show U n = Z n by dsimp [U, Z]; rw [add_comm], sub_add_cancel]
  simp [Z, D, slaterBaileyBeta, sq]

end BaileyPairs

/-- Analytic summability condition `∑_r ‖lovejoyBaileyAlpha q r‖ ‖q‖^r < ∞` for `‖q‖ < 1`. -/
theorem summable_norm_lovejoyBaileyAlpha {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖lovejoyBaileyAlpha q r‖ * ‖q‖ ^ r := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 * ‖(1 - q ^ 2)⁻¹‖))
  dsimp [lovejoyBaileyAlpha]; rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  have h1 : ‖1 - q ^ (2 * r + 2)‖ ≤ 2 := (norm_sub_le 1 _).trans <| by
    rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 2)]
  have h2 : ‖q‖ ^ (r ^ 2 + r) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  calc ‖q‖ ^ (r ^ 2 + r) * ‖1 - q ^ (2 * r + 2)‖ * ‖(1 - q ^ 2)⁻¹‖ * ‖q‖ ^ r
      ≤ 1 * 2 * ‖(1 - q ^ 2)⁻¹‖ * ‖q‖ ^ r := by gcongr
    _ = 2 * ‖(1 - q ^ 2)⁻¹‖ * ‖q‖ ^ r := by ring

/-- Analytic summability condition `∑_r ‖slaterBaileyAlpha q r‖ ‖q‖^r < ∞` for `‖q‖ < 1`. -/
theorem summable_norm_slaterBaileyAlpha {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖slaterBaileyAlpha q r‖ * ‖q‖ ^ r := by
  by_cases hq0 : q = 0
  · subst hq0; refine (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun r ↦ ?_
    cases r with | zero => simp | succ r => simp [zero_pow (Nat.succ_ne_zero r)]
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
    rw [slaterBaileyAlpha_succ_eq_sub hq0 r]
    have h1 : ‖q ^ ((r + 1) ^ 2 + (r + 1)) - q ^ (r ^ 2 + r)‖ ≤ 2 := (norm_sub_le _ _).trans <| by
      rw [norm_pow, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := (r + 1) ^ 2 + (r + 1)),
        pow_le_one₀ (norm_nonneg q) hq.le (n := r ^ 2 + r)]
    exact mul_le_mul h1 (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_succ r))
      (by positivity) (by norm_num)

/-- Counterexample witness for the duplicate `if n = 0` misprint in Equation `(8.1)`
(`\label{BP-B}`, line 772 of `arXiv:2412.11508v1`). -/
theorem slater_erratum_witness :
    ¬ QCalculus.IsBaileyPair 1 (1 / 2 : ℚ) QCalculus.unitBaileyAlpha
        (slaterBaileyBeta (1 / 2 : ℚ)) := by
  intro h; have h1 := h 1
  simp only [slaterBaileyBeta_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    QCalculus.unitBaileyAlpha_zero, QCalculus.unitBaileyAlpha_succ, zero_div, add_zero,
    one_mul, Nat.sub_zero, qPochhammer_one] at h1
  norm_num at h1

/-- Joint non-vacuity witness on `ℝ` at `q = 1/2` and `a = -1/2` (`a = -q`, Section 7). -/
theorem conj_bailey_lovejoy_real_witness :
    let q : ℝ := 1 / 2
    let a : ℝ := -(1 / 2)
    qPochhammerInf q q * qPochhammerInf (-a * q) q ^ 2 *
      (∑' n : ℕ, q ^ n * qPochhammer a q n * qPochhammer (a ^ 2 * q) (q ^ 2) n /
        qPochhammer (-a * q) q n * lovejoyBaileyBeta q n) =
      (1 - a) * ∑' r : ℕ, ∑' n : ℕ, (1 + a * q ^ (r + 2 * n + 1)) / (1 - a * q ^ r) *
        a ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n * r + n + r) * lovejoyBaileyAlpha q r := by
  dsimp only
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have ha2q : qPochhammerInf ((-(1 / 2 : ℝ)) ^ 2 * (1 / 2 : ℝ)) (1 / 2 : ℝ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hqq (m : ℕ) : qPochhammer (1 / 2 : ℝ) (1 / 2 : ℝ) m ≠ 0 :=
    QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) m
  have hpair : QCalculus.IsBaileyPair ((-(1 / 2 : ℝ)) ^ 2) (1 / 2 : ℝ)
      (lovejoyBaileyAlpha (1 / 2 : ℝ)) (lovejoyBaileyBeta (1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2 by ring]; exact isBaileyPair_lovejoy hqq
  exact tsum_conj_bailey hpair hq (by norm_num) ha2q (summable_norm_lovejoyBaileyAlpha hq)

end Papers.arxiv_2412_11508
