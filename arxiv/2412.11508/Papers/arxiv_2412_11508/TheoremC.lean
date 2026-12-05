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

public import Papers.arxiv_2412_11508.ConjBailey
public import Papers.arxiv_2412_11508.TheoremFG

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Proof of the Companion Overpartition-Pair Identity for `C'`

Formalization of Section 7, Theorem 5, the concrete
counterexample witness for the `n = 0` lower-index misprint in the middle sum on the right-hand
side of Theorem 5, and the exact integer coefficient and sum-of-two-squares vanishing theorems for
`C'` from George E. Andrews and Mohamed El Bachraoui, *"Legendre theorems for certain
overpartitions and overpartition pairs"* (`arXiv:2412.11508v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11508.tsum_lovejoy_conj_bailey`: specialization of the conjugate-Bailey
  identity to Lovejoy's Bailey pair at `a = -q`,
  establishing Equation `(7.3)`.
- `Papers.arxiv_2412_11508.tsum_C'_qPochhammer_eq_double`,
  `Papers.arxiv_2412_11508.tsum_C'_eq_double`: `q`-Pochhammer product reduction via Euler's
  partition identity to the double series for `∑_{n ≥ 1} C'(n) q^n`.
- `Papers.arxiv_2412_11508.thm_C'_qPochhammer_tsum`,
  `Papers.arxiv_2412_11508.thm_C'_tsum`,
  `Papers.arxiv_2412_11508.thm_C'_tsum_prod`: repaired alternating-square series identities for
  `∑_{n ≥ 1} C'(n) q^{8n + 2}` over any complete normed field `𝕜` with `‖q‖ < 1`.
- `Papers.arxiv_2412_11508.thm_C'_literal_discrepancy`,
  `Papers.arxiv_2412_11508.thm_C'_literal_erratum_witness`: exact `-q^2` discrepancy of the
  literal `n = 0` lower index and concrete real counterexample at `q = 1 / 2`.
- `Papers.arxiv_2412_11508.C'_eq`,
  `Papers.arxiv_2412_11508.C'_eq_zero_of_eight_mul_add_two_not_sum_two_sq`: closed-form finite
  integer sum evaluation for `C'(n)` and vanishing whenever `8n + 2` is not a sum of two squares.

## Source correspondence

Corresponds to Theorem 5 (`\label{thm C'}`, `main.tex` lines
198–212) and Section 7 (`\label{sec proof C'}`, Equation `(7.3)` `\label{BP-D 1}`,
`main.tex` lines 678–765) of `arXiv:2412.11508v1`.

## Formalization Notes

In `main.tex` (`arXiv:2412.11508v1`), Theorem 5 (`\label{thm C'}`,
line 207) and the concluding lines of Section 7 (lines 758 and 762) write the middle series on the
right-hand side with lower summation index `n = 0`:
`∑_{n = 0}^∞ (-1)^{n + 1} q^{1 + (2n + 1)^2}`.
In passing from line 754 to line 758, splitting `r = 0` from
`-∑_{r, n = 0}^∞ q^{(2r + 1)^2 + (2r + 1 + 4n + 4)^2}` yields
`-∑_{n = 0}^∞ q^{1 + (4n + 5)^2} = -∑_{n = 1}^∞ q^{(4n + 1)^2 + 1}` (starting at `n = 1`, whereas
line 758 prints `n = 0`). Combining `+∑_{n = 0}^∞ q^{(4n + 3)^2 + 1}` with
`-∑_{n = 1}^∞ q^{(4n + 1)^2 + 1}` gives `+∑_{n = 1}^∞ (-1)^{n + 1} q^{1 + (2n + 1)^2}` starting at
`n = 1`. Including `n = 0` introduces the spurious term `-q^2` (whereas the left-hand side starts
at `q^{10}`), as witnessed on `ℝ` at `q = 1 / 2` by `thm_C'_literal_erratum_witness`.
-/

public section

namespace Papers.arxiv_2412_11508

open TauCeti (qPochhammer qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ_left qPochhammer_add qPochhammerInf)

section PrivateHelpers

private def triNat (a : ℕ) : ℕ := a * (a + 1) / 2

private lemma two_mul_triNat (a : ℕ) : 2 * triNat a = a * (a + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd

private lemma le_triNat (a : ℕ) : a ≤ triNat a := by
  have h := two_mul_triNat a
  cases a with
  | zero => simp [triNat]
  | succ m =>
    have hm : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
    omega

private lemma eight_mul_triNat_add_one (a : ℕ) : 8 * triNat a + 1 = (2 * a + 1) ^ 2 := by
  calc 8 * triNat a + 1
      = 4 * (2 * triNat a) + 1 := by ring
    _ = 4 * (a * (a + 1)) + 1 := by rw [two_mul_triNat]
    _ = (2 * a + 1) ^ 2 := by ring

private lemma eight_mul_add_triNat_add_two (a b : ℕ) :
    8 * (triNat a + triNat b) + 2 = (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 := by
  calc 8 * (triNat a + triNat b) + 2
      = (8 * triNat a + 1) + (8 * triNat b + 1) := by ring
    _ = (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 := by
        rw [eight_mul_triNat_add_one, eight_mul_triNat_add_one]

private lemma exp_E1_eq_triNat (r n : ℕ) :
    2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1 =
      triNat r + triNat (r + 2 * n + 1) := by
  have h1 : 8 * (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) + 2 =
      (2 * r + 1) ^ 2 + (2 * (r + 2 * n + 1) + 1) ^ 2 := by ring
  have h2 := eight_mul_add_triNat_add_two r (r + 2 * n + 1)
  omega

private lemma exp_E2_eq_triNat (r n : ℕ) :
    2 * n ^ 2 + 2 * n * r + r ^ 2 + 5 * n + 4 * r + 4 =
      triNat (r + 1) + triNat (r + 2 * n + 2) := by
  have h1 : 8 * (2 * n ^ 2 + 2 * n * r + r ^ 2 + 5 * n + 4 * r + 4) + 2 =
      (2 * (r + 1) + 1) ^ 2 + (2 * (r + 2 * n + 2) + 1) ^ 2 := by ring
  have h2 := eight_mul_add_triNat_add_two (r + 1) (r + 2 * n + 2)
  omega

private lemma exp_E3_eq_triNat (r n : ℕ) :
    2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 3 * r + 2 =
      triNat (r + 1) + triNat (r + 2 * n + 1) := by
  have h1 : 8 * (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 3 * r + 2) + 2 =
      (2 * (r + 1) + 1) ^ 2 + (2 * (r + 2 * n + 1) + 1) ^ 2 := by ring
  have h2 := eight_mul_add_triNat_add_two (r + 1) (r + 2 * n + 1)
  omega

private lemma exp_E4_eq_triNat (r n : ℕ) :
    2 * n ^ 2 + 2 * n * r + r ^ 2 + 5 * n + 3 * r + 3 =
      triNat r + triNat (r + 2 * n + 2) := by
  have h1 : 8 * (2 * n ^ 2 + 2 * n * r + r ^ 2 + 5 * n + 3 * r + 3) + 2 =
      (2 * r + 1) ^ 2 + (2 * (r + 2 * n + 2) + 1) ^ 2 := by ring
  have h2 := eight_mul_add_triNat_add_two r (r + 2 * n + 2)
  omega

private lemma norm_pow_lt_one_succ {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    ‖q ^ (m + 1)‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)

private lemma summable_norm_one_dim_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {c : ℕ → 𝕜} (hc : ∀ n, ‖c n‖ ≤ 1) {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    Summable fun n : ℕ ↦ ‖c n * q ^ e n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  calc ‖c n‖ * ‖q‖ ^ e n
      ≤ 1 * ‖q‖ ^ n := mul_le_mul (hc n)
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)) (by positivity) zero_le_one
    _ = ‖q‖ ^ n := one_mul _

private lemma summable_norm_two_dim_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {c : ℕ × ℕ → 𝕜} (hc : ∀ p, ‖c p‖ ≤ 1) {e : ℕ × ℕ → ℕ} (he : ∀ p, p.1 + p.2 ≤ e p) :
    Summable fun p : ℕ × ℕ ↦ ‖c p * q ^ e p‖ := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  rw [norm_mul, norm_pow]
  calc ‖c p‖ * ‖q‖ ^ e p
      ≤ 1 * ‖q‖ ^ (p.1 + p.2) := mul_le_mul (hc p)
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he p)) (by positivity) zero_le_one
    _ = ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by rw [one_mul, pow_add]

private lemma summable_norm_one_dim_unit_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) : Summable fun n : ℕ ↦ ‖q ^ e n‖ := by
  simpa only [one_mul] using
    summable_norm_one_dim_pow hq (c := fun _ ↦ (1 : 𝕜)) (fun _ ↦ by simp) he

private lemma summable_norm_two_dim_unit_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {e : ℕ × ℕ → ℕ} (he : ∀ p, p.1 + p.2 ≤ e p) : Summable fun p : ℕ × ℕ ↦ ‖q ^ e p‖ := by
  simpa only [one_mul] using
    summable_norm_two_dim_pow hq (c := fun _ ↦ (1 : 𝕜)) (fun _ ↦ by simp) he

private lemma summable_tsum_snd_of_norm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f : ℕ × ℕ → 𝕜} (hf : Summable fun p : ℕ × ℕ ↦ ‖f p‖) :
    Summable fun r : ℕ ↦ ∑' n : ℕ, f (r, n) := by
  obtain ⟨hrow, houter⟩ := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hf
  exact Summable.of_norm_bounded houter fun r ↦ norm_tsum_le_tsum_norm (hrow r)

private def boolProdNatEquivNatParity : Bool × ℕ ≃ ℕ where
  toFun p := 2 * p.2 + cond p.1 1 0
  invFun n := (n % 2 == 1, n / 2)
  left_inv := by
    rintro ⟨_ | _, k⟩
    · have hm : (2 * k) % 2 = 0 := by omega
      have hd : (2 * k) / 2 = k := by omega
      simp only [Bool.cond_false, add_zero, hm, hd]
      rfl
    · have hm : (2 * k + 1) % 2 = 1 := by omega
      have hd : (2 * k + 1) / 2 = k := by omega
      simp only [Bool.cond_true, hm, hd]
      rfl
  right_inv n := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private lemma tsum_even_add_odd_of_norm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f : ℕ → 𝕜} (hf : Summable fun n : ℕ ↦ ‖f n‖) :
    (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have hinj₀ : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hinj₁ : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hs₀ : Summable fun k : ℕ ↦ f (2 * k) := (hf.comp_injective hinj₀).of_norm
  have hs₁ : Summable fun k : ℕ ↦ f (2 * k + 1) := (hf.comp_injective hinj₁).of_norm
  let fEven : Bool × ℕ → 𝕜 := fun p ↦ if p.1 = false then f (2 * p.2) else 0
  let fOdd : Bool × ℕ → 𝕜 := fun p ↦ if p.1 = true then f (2 * p.2 + 1) else 0
  have hadd : ∀ p : Bool × ℕ, f (boolProdNatEquivNatParity p) = fEven p + fOdd p := by
    rintro ⟨_ | _, k⟩ <;> simp [fEven, fOdd, boolProdNatEquivNatParity]
  have hi₀ : Function.Injective (fun k : ℕ ↦ (false, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp₀ : ∀ p : Bool × ℕ, p ∉ Set.range (fun k : ℕ ↦ (false, k)) → fEven p = 0 := by
    rintro ⟨_ | _, k⟩ hp
    · exact (hp ⟨k, rfl⟩).elim
    · rfl
  have hi₁ : Function.Injective (fun k : ℕ ↦ (true, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp₁ : ∀ p : Bool × ℕ, p ∉ Set.range (fun k : ℕ ↦ (true, k)) → fOdd p = 0 := by
    rintro ⟨_ | _, k⟩ hp
    · rfl
    · exact (hp ⟨k, rfl⟩).elim
  have hse : Summable fEven := (hi₀.summable_iff hsupp₀).mp hs₀
  have hso : Summable fOdd := (hi₁.summable_iff hsupp₁).mp hs₁
  rw [← boolProdNatEquivNatParity.tsum_eq f, tsum_congr hadd, hse.tsum_add hso,
    ← hi₀.tsum_eq (fun p hp ↦ by_contra fun h ↦ hp (hsupp₀ p h)),
    ← hi₁.tsum_eq (fun p hp ↦ by_contra fun h ↦ hp (hsupp₁ p h))]
  simp [fEven, fOdd]

private lemma qPochhammer_neg_mul_odd_succ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammer (-q) q m * qPochhammer q (q ^ 2) (m + 1) =
      qPochhammer (q ^ (m + 1)) q (m + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_succ hq 1
  have h_neg : qPochhammerInf (-q) q = qPochhammer (-q) q m * qPochhammerInf (-q ^ (m + 1)) q := by
    simpa only [neg_mul, ← pow_succ'] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) m
  have h_odd : qPochhammerInf q (q ^ 2) =
      qPochhammer q (q ^ 2) (m + 1) * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q (m + 1)
    rwa [← pow_mul, ← pow_succ', show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h
  have h_euler := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have h_sq : qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) =
      qPochhammerInf (q ^ (m + 1)) q * qPochhammerInf (-q ^ (m + 1)) q := by
    have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ (m + 1)) hq
    rwa [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega] at h
  have h_eo : qPochhammerInf (q ^ (2 * m + 2)) q =
      qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) := by
    simpa only [← pow_succ] using QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ (2 * m + 2)) hq
  have h_shift : qPochhammerInf (q ^ (m + 1)) q =
      qPochhammer (q ^ (m + 1)) q (m + 1) * qPochhammerInf (q ^ (2 * m + 2)) q := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ (m + 1)) (m + 1)
    rwa [← pow_add, show m + 1 + (m + 1) = 2 * m + 2 by omega] at h
  have h_ineg : qPochhammerInf (-q ^ (m + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by rw [norm_neg]; exact norm_pow_lt_one_succ hq m)
  have h_i2m3 : qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (norm_pow_lt_one_succ hq (2 * m + 2))
  have h_ipos : qPochhammerInf (q ^ (m + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_lt_one_succ hq m)
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h_ineg h_i2m3) h_ipos) ?_
  calc qPochhammer (-q) q m * qPochhammer q (q ^ 2) (m + 1) *
          (qPochhammerInf (-q ^ (m + 1)) q * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) *
            qPochhammerInf (q ^ (m + 1)) q)
      = (qPochhammer (-q) q m * qPochhammerInf (-q ^ (m + 1)) q) *
          (qPochhammer q (q ^ 2) (m + 1) * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2)) *
          qPochhammerInf (q ^ (m + 1)) q := by ring
    _ = qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) *
          qPochhammerInf (q ^ (m + 1)) q := by rw [← h_neg, ← h_odd]
    _ = qPochhammerInf (q ^ (m + 1)) q := by rw [h_euler, one_mul]
    _ = qPochhammer (q ^ (m + 1)) q (m + 1) *
          ((qPochhammerInf (q ^ (m + 1)) q * qPochhammerInf (-q ^ (m + 1)) q) *
            qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2)) := by
          conv_lhs => rw [h_shift, h_eo, h_sq]
    _ = qPochhammer (q ^ (m + 1)) q (m + 1) *
          (qPochhammerInf (-q ^ (m + 1)) q * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) *
            qPochhammerInf (q ^ (m + 1)) q) := by ring

private lemma lovejoy_lhs_term_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m : ℕ) :
    (1 - q) * qPochhammerInf q q * qPochhammerInf (q ^ 2) q ^ 2 *
      (q ^ m * qPochhammer (-q) q m * qPochhammer (q ^ 3) (q ^ 2) m /
        (qPochhammer (q ^ 2) q m * qPochhammer q q m * qPochhammer (q ^ 2) q m)) =
      q ^ m * qPochhammerInf (q ^ (m + 2)) q ^ 2 * qPochhammerInf (q ^ (m + 1)) q *
        qPochhammer (q ^ (m + 1)) q (m + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_succ hq 1
  have h_qq : qPochhammerInf q q = qPochhammer q q m * qPochhammerInf (q ^ (m + 1)) q := by
    simpa only [← pow_succ'] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q m
  have h_q2q : qPochhammerInf (q ^ 2) q =
      qPochhammer (q ^ 2) q m * qPochhammerInf (q ^ (m + 2)) q := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ 2) m
    rwa [← pow_add, show 2 + m = m + 2 by omega] at h
  have h_q3 : (1 - q) * qPochhammer (q ^ 3) (q ^ 2) m = qPochhammer q (q ^ 2) (m + 1) := by
    rw [qPochhammer_succ_left, show q * q ^ 2 = q ^ 3 by ring]
  have h_qq_ne : qPochhammer q q m ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have h_q2q_ne : qPochhammer (q ^ 2) q m ≠ 0 :=
    left_ne_zero_of_mul (h_q2q ▸ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2)
  rw [h_qq, h_q2q, ← qPochhammer_neg_mul_odd_succ hq m, ← h_q3]
  field_simp [h_qq_ne, h_q2q_ne]

end PrivateHelpers

/-! ### Conjugate-Bailey Specialization to Lovejoy's Bailey Pair and Reduction to `C'` -/

/-- Specialization of the conjugate-Bailey identity to Lovejoy's Bailey pair relative to `q^2` at
`a = -q`, multiplied by `1 - q`, over any complete normed field `𝕜` with `‖q‖ < 1`. -/
theorem tsum_lovejoy_conj_bailey {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (1 - q) * qPochhammerInf q q * qPochhammerInf (q ^ 2) q ^ 2 *
      (∑' n : ℕ, q ^ n * qPochhammer (-q) q n * qPochhammer (q ^ 3) (q ^ 2) n /
        (qPochhammer (q ^ 2) q n * qPochhammer q q n * qPochhammer (q ^ 2) q n)) =
      ∑' r : ℕ, ∑' n : ℕ,
        q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r) *
          (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2)) := by
  have hpair : QCalculus.IsBaileyPair ((-q) ^ 2) q (lovejoyBaileyAlpha q)
      (lovejoyBaileyBeta q) := by
    rw [neg_sq]
    exact isBaileyPair_lovejoy fun m ↦ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have ha : -q ≠ 1 := fun h ↦ by
    have h1 : ‖(-q : 𝕜)‖ = ‖(1 : 𝕜)‖ := congrArg norm h
    rw [norm_neg, norm_one] at h1; linarith
  have ha2q : qPochhammerInf ((-q) ^ 2 * q) q ≠ 0 := by
    rw [show (-q) ^ 2 * q = q ^ (2 + 1) by ring]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_lt_one_succ hq 2)
  have hcb := congrArg ((1 - q) * ·)
    (tsum_conj_bailey hpair hq ha ha2q (summable_norm_lovejoyBaileyAlpha hq))
  have hlhs : (1 - q) * (qPochhammerInf q q * qPochhammerInf (-(-q) * q) q ^ 2 *
      ∑' n : ℕ, q ^ n * qPochhammer (-q) q n * qPochhammer ((-q) ^ 2 * q) (q ^ 2) n /
        qPochhammer (-(-q) * q) q n * lovejoyBaileyBeta q n) =
      (1 - q) * qPochhammerInf q q * qPochhammerInf (q ^ 2) q ^ 2 *
        ∑' n : ℕ, q ^ n * qPochhammer (-q) q n * qPochhammer (q ^ 3) (q ^ 2) n /
          (qPochhammer (q ^ 2) q n * qPochhammer q q n * qPochhammer (q ^ 2) q n) := by
    have hts :
        (∑' n : ℕ, q ^ n * qPochhammer (-q) q n * qPochhammer (q ^ 3) (q ^ 2) n /
          qPochhammer (q ^ 2) q n * lovejoyBaileyBeta q n) =
        ∑' n : ℕ, q ^ n * qPochhammer (-q) q n * qPochhammer (q ^ 3) (q ^ 2) n /
          (qPochhammer (q ^ 2) q n * qPochhammer q q n * qPochhammer (q ^ 2) q n) := by
      refine tsum_congr fun n ↦ ?_
      rw [lovejoyBaileyBeta_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
      ring
    rw [show -(-q) * q = q ^ 2 by ring, show (-q) ^ 2 * q = q ^ 3 by ring, hts]
    ring
  have h1q2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have h1 : ‖(1 : 𝕜)‖ = ‖q ^ 2‖ := congrArg norm h
    rw [norm_one] at h1; linarith [norm_pow_lt_one_succ hq 1]
  have hrhs : (1 - q) * ((1 - -q) * ∑' r : ℕ, ∑' n : ℕ,
      (1 + -q * q ^ (r + 2 * n + 1)) / (1 - -q * q ^ r) *
        (-q) ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n * r + n + r) * lovejoyBaileyAlpha q r) =
      ∑' r : ℕ, ∑' n : ℕ,
        q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r) *
          (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2)) := by
    rw [← mul_assoc, show (1 - q) * (1 - -q) = 1 - q ^ 2 by ring, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [← tsum_mul_left]
    have h1qr : 1 + q ^ (r + 1) ≠ 0 := fun h ↦ by
      have hneg : q ^ (r + 1) = -1 := eq_neg_of_add_eq_zero_right h
      have h1 : ‖q ^ (r + 1)‖ = ‖(-1 : 𝕜)‖ := congrArg norm hneg
      rw [norm_neg, norm_one] at h1; linarith [norm_pow_lt_one_succ hq r]
    refine tsum_congr fun n ↦ ?_
    rw [lovejoyBaileyAlpha_def, show 1 - -q * q ^ r = 1 + q ^ (r + 1) by rw [neg_mul,
        ← pow_succ', sub_neg_eq_add],
      show 1 + -q * q ^ (r + 2 * n + 1) = 1 - q ^ (2 * n + r + 2) by
        rw [neg_mul, ← pow_succ', sub_eq_add_neg, show r + 2 * n + 1 + 1 = 2 * n + r + 2 by omega],
      show (-q) ^ (2 * n) = q ^ (2 * n) by rw [pow_mul, neg_sq, ← pow_mul],
      show 1 - q ^ (2 * r + 2) = (1 - q ^ (r + 1)) * (1 + q ^ (r + 1)) by
        rw [show 2 * r + 2 = (r + 1) * 2 by omega, pow_mul]; ring]
    have hexp : q ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n * r + n + r) * q ^ (r ^ 2 + r) =
        q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    field_simp [h1q2, h1qr]
    linear_combination (1 - q ^ (2 * n + r + 2)) * (1 - q ^ (r + 1)) * hexp
  exact hlhs.symm.trans (hcb.trans hrhs)

/-- Reduction of the `q`-Pochhammer series for `C'` to the double series
`∑_{r, n ≥ 0} q^{2n^2 + 2nr + r^2 + 3n + 2r + 1} (1 - q^{r + 1})(1 - q^{2n + r + 2})` over any
complete normed field `𝕜` with `‖q‖ < 1`. -/
theorem tsum_C'_qPochhammer_eq_double {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 2)) q ^ 2 *
      qPochhammerInf (q ^ (m + 1)) q * qPochhammer (q ^ (m + 1)) q (m + 1)) =
      ∑' r : ℕ, ∑' n : ℕ,
        q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) *
          (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2)) := by
  have hcb := congrArg (q * ·) (tsum_lovejoy_conj_bailey hq)
  have hlhs : q * ((1 - q) * qPochhammerInf q q * qPochhammerInf (q ^ 2) q ^ 2 *
      ∑' m : ℕ, q ^ m * qPochhammer (-q) q m * qPochhammer (q ^ 3) (q ^ 2) m /
        (qPochhammer (q ^ 2) q m * qPochhammer q q m * qPochhammer (q ^ 2) q m)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 2)) q ^ 2 *
        qPochhammerInf (q ^ (m + 1)) q * qPochhammer (q ^ (m + 1)) q (m + 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [lovejoy_lhs_term_eq hq m, pow_succ' q m]
    ring
  have hrhs : q * (∑' r : ℕ, ∑' n : ℕ,
      q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r) *
        (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2))) =
      ∑' r : ℕ, ∑' n : ℕ,
        q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) *
          (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ' q (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r)]
    ring
  exact hlhs.symm.trans (hcb.trans hrhs)

/-- Double-series generating-function identity for `∑_{n ≥ 1} C'(n) q^n` over any complete normed
field `𝕜` with `‖q‖ < 1`. -/
theorem tsum_C'_eq_double {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (C' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' r : ℕ, ∑' n : ℕ,
        q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) *
          (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2)) :=
  (tsum_C' hq).2.trans (tsum_C'_qPochhammer_eq_double hq)

/-! ### Alternating Triangular and Odd-Square Series Identities for `C'` -/

private theorem tsum_double_eq_triNat_series {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' r : ℕ, ∑' n : ℕ,
      q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) *
        (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2))) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
        q ^ (triNat (r + 1) + triNat (r + n + 1))) +
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ triNat (n + 1)) +
      ∑' n : ℕ, q ^ (2 * triNat (n + 1)) := by
  have hs1 : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat p.1 + triNat (p.1 + 2 * p.2 + 1))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat p.1, le_triNat (p.1 + 2 * p.2 + 1)]
  have hs2 : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat (p.1 + 1) + triNat (p.1 + 2 * p.2 + 2))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat (p.1 + 1), le_triNat (p.1 + 2 * p.2 + 2)]
  have hs3 : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat (p.1 + 1) + triNat (p.1 + 2 * p.2 + 1))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat (p.1 + 1), le_triNat (p.1 + 2 * p.2 + 1)]
  have hs4 : Summable fun p : ℕ × ℕ ↦ ‖q ^ (triNat p.1 + triNat (p.1 + 2 * p.2 + 2))‖ :=
    summable_norm_two_dim_unit_pow hq fun p ↦ by
      linarith [le_triNat p.1, le_triNat (p.1 + 2 * p.2 + 2)]
  have h_s1p : Summable fun p : ℕ × ℕ ↦ q ^ (triNat p.1 + triNat (p.1 + 2 * p.2 + 1)) :=
    hs1.of_norm
  have h_s2p : Summable fun p : ℕ × ℕ ↦ q ^ (triNat (p.1 + 1) + triNat (p.1 + 2 * p.2 + 2)) :=
    hs2.of_norm
  have h_s3p : Summable fun p : ℕ × ℕ ↦ q ^ (triNat (p.1 + 1) + triNat (p.1 + 2 * p.2 + 1)) :=
    hs3.of_norm
  have h_s4p : Summable fun p : ℕ × ℕ ↦ q ^ (triNat p.1 + triNat (p.1 + 2 * p.2 + 2)) :=
    hs4.of_norm
  have h_expand : ∀ r n : ℕ,
      q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) *
        (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2)) =
        (q ^ (triNat r + triNat (r + 2 * n + 1)) +
          q ^ (triNat (r + 1) + triNat (r + 2 * n + 2))) -
        (q ^ (triNat (r + 1) + triNat (r + 2 * n + 1)) +
          q ^ (triNat r + triNat (r + 2 * n + 2))) := fun r n ↦ by
    have hmul : q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) *
        (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2)) =
        (q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) +
          q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 5 * n + 4 * r + 4)) -
        (q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 3 * r + 2) +
          q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 5 * n + 3 * r + 3)) := by
      have ha : q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) * q ^ (r + 1) *
          q ^ (2 * n + r + 2) = q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 5 * n + 4 * r + 4) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hb : q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) * q ^ (r + 1) =
          q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 3 * r + 2) := by
        rw [← pow_add]; congr 1; ring
      have hc : q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) * q ^ (2 * n + r + 2) =
          q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 5 * n + 3 * r + 3) := by
        rw [← pow_add]; congr 1; ring
      linear_combination ha - hb - hc
    rw [hmul, exp_E1_eq_triNat, exp_E2_eq_triNat, exp_E3_eq_triNat, exp_E4_eq_triNat]
  have h_lhs_split :
      (∑' r : ℕ, ∑' n : ℕ,
        q ^ (2 * n ^ 2 + 2 * n * r + r ^ 2 + 3 * n + 2 * r + 1) *
          (1 - q ^ (r + 1)) * (1 - q ^ (2 * n + r + 2))) =
        (∑' r : ℕ, ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n + 1))) +
        (∑' r : ℕ, ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 2))) -
        (∑' r : ℕ, ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 1))) -
        (∑' r : ℕ, ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n + 2))) := by
    have hp := ((h_s1p.add h_s2p).sub (h_s3p.add h_s4p)).tsum_prod
    rw [tsum_congr fun r ↦ tsum_congr (h_expand r), ← hp,
      ((h_s1p.add h_s2p).tsum_sub (h_s3p.add h_s4p)), h_s1p.tsum_add h_s2p, h_s3p.tsum_add h_s4p,
      h_s1p.tsum_prod, h_s2p.tsum_prod, h_s3p.tsum_prod, h_s4p.tsum_prod]
    ring
  have h_s1_r0 :
      (∑' r : ℕ, ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n + 1))) =
        (∑' n : ℕ, q ^ triNat (2 * n + 1)) +
          ∑' r : ℕ, ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 2)) := by
    rw [(summable_tsum_snd_of_norm hs1).tsum_eq_zero_add]
    congr 1
    · simp [triNat]
    · refine tsum_congr fun r ↦ tsum_congr fun n ↦ ?_
      rw [show r + 1 + 2 * n + 1 = r + 2 * n + 2 by omega]
  have h_alt_row : ∀ r : ℕ,
      (∑' m : ℕ, (-1 : 𝕜) ^ (m + 1) * q ^ (triNat (r + 1) + triNat (r + m + 1))) =
        (∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 2))) -
          ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 1)) := fun r ↦ by
    have hrow_norm : Summable fun m : ℕ ↦
        ‖(-1 : 𝕜) ^ (m + 1) * q ^ (triNat (r + 1) + triNat (r + m + 1))‖ :=
      summable_norm_one_dim_pow hq (fun m ↦ by simp) fun m ↦ by
        linarith [le_triNat (r + 1), le_triNat (r + m + 1)]
    rw [tsum_even_add_odd_of_norm hrow_norm]
    have hev : (∑' n : ℕ, (-1 : 𝕜) ^ (2 * n + 1) *
        q ^ (triNat (r + 1) + triNat (r + 2 * n + 1))) =
        -∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 1)) := by
      rw [← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      rw [pow_add (-1 : 𝕜) (2 * n) 1, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
    have hodd : (∑' n : ℕ, (-1 : 𝕜) ^ (2 * n + 1 + 1) *
        q ^ (triNat (r + 1) + triNat (r + (2 * n + 1) + 1))) =
        ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 2)) := by
      refine tsum_congr fun n ↦ ?_
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul,
        show r + (2 * n + 1) + 1 = r + 2 * n + 2 by omega]
    rw [hev, hodd, sub_eq_neg_add]
  have hs_alt_p : Summable fun p : ℕ × ℕ ↦
      (-1 : 𝕜) ^ (p.2 + 1) * q ^ (triNat (p.1 + 1) + triNat (p.1 + p.2 + 1)) :=
    (summable_norm_two_dim_pow hq (fun p ↦ by simp) fun p ↦ by
      linarith [le_triNat (p.1 + 1), le_triNat (p.1 + p.2 + 1)]).of_norm
  have h_alt_sum :
      (∑' r : ℕ, ∑' m : ℕ, (-1 : 𝕜) ^ (m + 1) * q ^ (triNat (r + 1) + triNat (r + m + 1))) =
        (∑' r : ℕ, ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 2))) -
          ∑' r : ℕ, ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 1)) := by
    rw [tsum_congr h_alt_row,
      (summable_tsum_snd_of_norm hs2).tsum_sub (summable_tsum_snd_of_norm hs3)]
  have h_u_split :
      (∑' r : ℕ, ∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 1))) =
        (∑' r : ℕ, q ^ (2 * triNat (r + 1))) +
          ∑' r : ℕ, ∑' m : ℕ, q ^ (triNat (r + 1) + triNat (r + 1 + 2 * m + 2)) := by
    have h_inner : ∀ r : ℕ,
        (∑' n : ℕ, q ^ (triNat (r + 1) + triNat (r + 2 * n + 1))) =
          q ^ (2 * triNat (r + 1)) +
            ∑' m : ℕ, q ^ (triNat (r + 1) + triNat (r + 1 + 2 * m + 2)) := fun r ↦ by
      rw [(h_s3p.prod_factor r).tsum_eq_zero_add]
      congr 1
      · rw [mul_zero, add_zero, two_mul]
      · refine tsum_congr fun m ↦ ?_
        rw [show r + 2 * (m + 1) + 1 = r + 1 + 2 * m + 2 by omega]
    have hs_diag : Summable fun r : ℕ ↦ q ^ (2 * triNat (r + 1)) :=
      (summable_norm_one_dim_unit_pow hq fun r ↦ by linarith [le_triNat (r + 1)]).of_norm
    have hs_tail : Summable fun p : ℕ × ℕ ↦
        ‖q ^ (triNat (p.1 + 1) + triNat (p.1 + 1 + 2 * p.2 + 2))‖ :=
      summable_norm_two_dim_unit_pow hq fun p ↦ by
        linarith [le_triNat (p.1 + 1), le_triNat (p.1 + 1 + 2 * p.2 + 2)]
    rw [tsum_congr h_inner, hs_diag.tsum_add (summable_tsum_snd_of_norm hs_tail)]
  have h_v_split :
      (∑' r : ℕ, ∑' n : ℕ, q ^ (triNat r + triNat (r + 2 * n + 2))) =
        (∑' n : ℕ, q ^ triNat (2 * n + 2)) +
          ∑' r : ℕ, ∑' m : ℕ, q ^ (triNat (r + 1) + triNat (r + 1 + 2 * m + 2)) := by
    rw [(summable_tsum_snd_of_norm hs4).tsum_eq_zero_add]
    congr 1; simp [triNat]
  have h_mid_alt :
      (∑' m : ℕ, (-1 : 𝕜) ^ (m + 2) * q ^ triNat (m + 1)) =
        (∑' n : ℕ, q ^ triNat (2 * n + 1)) - ∑' n : ℕ, q ^ triNat (2 * n + 2) := by
    have hm_norm : Summable fun m : ℕ ↦ ‖(-1 : 𝕜) ^ (m + 2) * q ^ triNat (m + 1)‖ :=
      summable_norm_one_dim_pow hq (fun _ ↦ by simp) fun m ↦ by linarith [le_triNat (m + 1)]
    rw [tsum_even_add_odd_of_norm hm_norm]
    have hev : (∑' n : ℕ, (-1 : 𝕜) ^ (2 * n + 2) * q ^ triNat (2 * n + 1)) =
        ∑' n : ℕ, q ^ triNat (2 * n + 1) := by
      refine tsum_congr fun n ↦ ?_
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
    have hodd : (∑' n : ℕ, (-1 : 𝕜) ^ (2 * n + 1 + 2) * q ^ triNat (2 * n + 1 + 1)) =
        -∑' n : ℕ, q ^ triNat (2 * n + 2) := by
      rw [← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, pow_add (-1 : 𝕜) (2 * (n + 1)) 1,
        pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul,
        show 2 * n + 1 + 1 = 2 * n + 2 by omega]
    rw [hev, hodd, sub_eq_add_neg]
  rw [h_lhs_split, h_s1_r0]
  linear_combination -2 * h_alt_sum + h_u_split - h_v_split - h_mid_alt

/-- Generating-series identity for `∑_{n ≥ 1} C'(n) q^n` in terms of triangular-number exponents
`m(m + 1) / 2` over any complete normed field `𝕜` with `‖q‖ < 1`. -/
theorem tsum_C'_eq_triangular {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (C' (n + 1) : 𝕜) * q ^ (n + 1)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
        q ^ ((r + 1) * (r + 2) / 2 + (r + n + 1) * (r + n + 2) / 2)) +
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ ((n + 1) * (n + 2) / 2)) +
      ∑' n : ℕ, q ^ (2 * ((n + 1) * (n + 2) / 2)) :=
  (tsum_C'_eq_double hq).trans (tsum_double_eq_triNat_series hq)

/-- Alternating odd-square evaluation of the `q`-Pochhammer series for
`∑_{n ≥ 1} C'(n) q^{8n + 2}` over any complete normed field `𝕜` with `‖q‖ < 1` (with the middle
series starting at `n = 1`, indexed by `n ↦ n + 1`). -/
theorem thm_C'_qPochhammer_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (8 * (n + 1) + 2) * qPochhammerInf (q ^ (8 * (n + 2))) (q ^ 8) ^ 2 *
      qPochhammerInf (q ^ (8 * (n + 1))) (q ^ 8) *
      qPochhammer (q ^ (8 * (n + 1))) (q ^ 8) (n + 1)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
        q ^ ((2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2)) +
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ (1 + (2 * (n + 1) + 1) ^ 2)) +
      ∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2) := by
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_succ hq 7
  have hbase := congrArg (q ^ 2 * ·)
    ((tsum_C'_qPochhammer_eq_double hq8).trans (tsum_double_eq_triNat_series hq8))
  have hlhs : q ^ 2 * (∑' n : ℕ, (q ^ 8) ^ (n + 1) *
      qPochhammerInf ((q ^ 8) ^ (n + 2)) (q ^ 8) ^ 2 *
      qPochhammerInf ((q ^ 8) ^ (n + 1)) (q ^ 8) *
      qPochhammer ((q ^ 8) ^ (n + 1)) (q ^ 8) (n + 1)) =
      ∑' n : ℕ, q ^ (8 * (n + 1) + 2) * qPochhammerInf (q ^ (8 * (n + 2))) (q ^ 8) ^ 2 *
        qPochhammerInf (q ^ (8 * (n + 1))) (q ^ 8) *
        qPochhammer (q ^ (8 * (n + 1))) (q ^ 8) (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← pow_mul q 8 (n + 2), ← pow_mul q 8 (n + 1)]
    have hp : q ^ 2 * q ^ (8 * (n + 1)) = q ^ (8 * (n + 1) + 2) := by
      rw [← pow_add, add_comm]
    linear_combination hp * qPochhammerInf (q ^ (8 * (n + 2))) (q ^ 8) ^ 2 *
      qPochhammerInf (q ^ (8 * (n + 1))) (q ^ 8) *
      qPochhammer (q ^ (8 * (n + 1))) (q ^ 8) (n + 1)
  have hrhs : q ^ 2 * (2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
        (q ^ 8) ^ (triNat (r + 1) + triNat (r + n + 1))) +
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * (q ^ 8) ^ triNat (n + 1)) +
      ∑' n : ℕ, (q ^ 8) ^ (2 * triNat (n + 1))) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
        q ^ ((2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2)) +
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ (1 + (2 * (n + 1) + 1) ^ 2)) +
      ∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2) := by
    have h1 : q ^ 2 * (2 * ∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
          (q ^ 8) ^ (triNat (r + 1) + triNat (r + n + 1))) =
        2 * ∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
          q ^ ((2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2) := by
      rw [mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun r ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hexp : 8 * (triNat (r + 1) + triNat (r + n + 1)) + 2 =
          (2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2 := by
        rw [eight_mul_add_triNat_add_two]
        ring
      rw [← pow_mul, mul_left_comm (q ^ 2), ← pow_add, add_comm 2, hexp]
    have h2 : q ^ 2 * (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * (q ^ 8) ^ triNat (n + 1)) =
        ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ (1 + (2 * (n + 1) + 1) ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hexp : 8 * triNat (n + 1) + 2 = 1 + (2 * (n + 1) + 1) ^ 2 := by
        have h := eight_mul_triNat_add_one (n + 1); omega
      rw [← pow_mul, mul_left_comm (q ^ 2), ← pow_add, add_comm 2, hexp]
    have h3 : q ^ 2 * (∑' n : ℕ, (q ^ 8) ^ (2 * triNat (n + 1))) =
        ∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hexp : 8 * (2 * triNat (n + 1)) + 2 = 2 * (2 * (n + 1) + 1) ^ 2 := by
        have h := eight_mul_triNat_add_one (n + 1); omega
      rw [← pow_mul, ← pow_add, add_comm 2, hexp]
    rw [mul_add, mul_add, h1, h2, h3]
  exact hlhs.symm.trans (hbase.trans hrhs)

/-- Repaired alternating odd-square identity for `∑_{n ≥ 1} C'(n) q^{8n + 2}` over any complete
normed field `𝕜` with `‖q‖ < 1`, with the middle series starting at `n = 1` (indexed by
`n ↦ n + 1`). -/
theorem thm_C'_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (C' (n + 1) : 𝕜) * q ^ (8 * (n + 1) + 2)) =
      2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
        q ^ ((2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2)) +
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ (1 + (2 * (n + 1) + 1) ^ 2)) +
      ∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2) := by
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_succ hq 7
  have hgen := congrArg (q ^ 2 * ·) (tsum_C' hq8).2
  have hlhs : q ^ 2 * (∑' n : ℕ, (C' (n + 1) : 𝕜) * (q ^ 8) ^ (n + 1)) =
      ∑' n : ℕ, (C' (n + 1) : 𝕜) * q ^ (8 * (n + 1) + 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← pow_mul, mul_left_comm (q ^ 2), ← pow_add, add_comm 2]
  have hrhs : q ^ 2 * (∑' m : ℕ, (q ^ 8) ^ (m + 1) *
      qPochhammerInf ((q ^ 8) ^ (m + 2)) (q ^ 8) ^ 2 *
      qPochhammerInf ((q ^ 8) ^ (m + 1)) (q ^ 8) *
      qPochhammer ((q ^ 8) ^ (m + 1)) (q ^ 8) (m + 1)) =
      ∑' m : ℕ, q ^ (8 * (m + 1) + 2) * qPochhammerInf (q ^ (8 * (m + 2))) (q ^ 8) ^ 2 *
        qPochhammerInf (q ^ (8 * (m + 1))) (q ^ 8) *
        qPochhammer (q ^ (8 * (m + 1))) (q ^ 8) (m + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← pow_mul q 8 (m + 2), ← pow_mul q 8 (m + 1)]
    have hp : q ^ 2 * q ^ (8 * (m + 1)) = q ^ (8 * (m + 1) + 2) := by
      rw [← pow_add, add_comm]
    linear_combination hp * qPochhammerInf (q ^ (8 * (m + 2))) (q ^ 8) ^ 2 *
      qPochhammerInf (q ^ (8 * (m + 1))) (q ^ 8) *
      qPochhammer (q ^ (8 * (m + 1))) (q ^ 8) (m + 1)
  exact (hlhs.symm.trans (hgen.trans hrhs)).trans (thm_C'_qPochhammer_tsum hq)

/-- Uncurried `ℕ × ℕ` double-series formulation of `thm_C'_tsum` over any complete normed field `𝕜`
with `‖q‖ < 1`. -/
theorem thm_C'_tsum_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (C' (n + 1) : 𝕜) * q ^ (8 * (n + 1) + 2)) =
      2 * (∑' p : ℕ × ℕ, (-1 : 𝕜) ^ (p.2 + 1) *
        q ^ ((2 * p.1 + 3) ^ 2 + (2 * p.1 + 3 + 2 * p.2) ^ 2)) +
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ (1 + (2 * (n + 1) + 1) ^ 2)) +
      ∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2) := by
  have hs : Summable fun p : ℕ × ℕ ↦
      (-1 : 𝕜) ^ (p.2 + 1) * q ^ ((2 * p.1 + 3) ^ 2 + (2 * p.1 + 3 + 2 * p.2) ^ 2) :=
    (summable_norm_two_dim_pow hq (fun _ ↦ by simp) fun p ↦ by nlinarith).of_norm
  rw [thm_C'_tsum hq, hs.tsum_prod]

/-! ### Exact Discrepancy and Counterexample for the Literal `n = 0` Lower Index -/

/-- Including `n = 0` in the middle series `∑_{n ≥ 0} (-1)^{n + 1} q^{1 + (2n + 1)^2}` subtracts
`q^2` from `∑_{n ≥ 1} C'(n) q^{8n + 2}` for every `q` with `‖q‖ < 1`. -/
theorem thm_C'_literal_discrepancy {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) *
        q ^ ((2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2)) +
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ (1 + (2 * n + 1) ^ 2)) +
      (∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2)) =
      (∑' n : ℕ, (C' (n + 1) : 𝕜) * q ^ (8 * (n + 1) + 2)) - q ^ 2 := by
  have hs : Summable fun n : ℕ ↦ (-1 : 𝕜) ^ (n + 1) * q ^ (1 + (2 * n + 1) ^ 2) :=
    (summable_norm_one_dim_pow hq (fun _ ↦ by simp) fun n ↦ by nlinarith).of_norm
  rw [hs.tsum_eq_zero_add, thm_C'_tsum hq]
  simp only [zero_add, pow_one, mul_zero, one_pow, show 1 + 1 = 2 from rfl]
  ring

/-- Concrete real counterexample at `q = 1 / 2` (`‖(1 / 2 : ℝ)‖ < 1`): with `n = 0` included in
`∑_{n ≥ 0} (-1)^{n + 1} q^{1 + (2n + 1)^2}`, the literal right-hand side differs from
`∑_{n ≥ 1} C'(n) q^{8n + 2}` by `-1 / 4` and is therefore unequal to it. -/
theorem thm_C'_literal_erratum_witness :
    let q : ℝ := 1 / 2
    (2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
          q ^ ((2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2)) +
        (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ (1 + (2 * n + 1) ^ 2)) +
        (∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2)) =
        (∑' n : ℕ, (C' (n + 1) : ℝ) * q ^ (8 * (n + 1) + 2)) - 1 / 4) ∧
      (∑' n : ℕ, (C' (n + 1) : ℝ) * q ^ (8 * (n + 1) + 2)) ≠
        2 * (∑' r : ℕ, ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
          q ^ ((2 * r + 3) ^ 2 + (2 * r + 3 + 2 * n) ^ 2)) +
        (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ (1 + (2 * n + 1) ^ 2)) +
        ∑' n : ℕ, q ^ (2 * (2 * (n + 1) + 1) ^ 2) := by
  dsimp only
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hdisc := thm_C'_literal_discrepancy hq
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hdisc
  exact ⟨hdisc, by linarith⟩

/-! ### Exact Integer Coefficient Formula and Vanishing Outside Sums of Two Squares -/

private theorem summable_abs_C'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(C' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_distinctOverpartitionPairs_mul_pow hr0 hr1)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  have hcard_univ : (Finset.univ : Finset (DistinctOverpartitionPair n)).card =
      (distinctOverpartitionPairs n).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  have h0 : (C₀ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h1 : (C₁ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h0_nn : (0 : ℝ) ≤ C₀ n := Nat.cast_nonneg _
  have h1_nn : (0 : ℝ) ≤ C₁ n := Nat.cast_nonneg _
  rw [C'_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  exact ⟨by linarith, by linarith⟩

private def rhsC'₁ (n : ℕ) : ℤ :=
  ∑ r ∈ Finset.range n, ∑ k ∈ Finset.range n,
    if 8 * n + 2 = (2 * r + 3) ^ 2 + (2 * r + 3 + 2 * k) ^ 2 then (-1 : ℤ) ^ (k + 1) else 0

private def rhsC'₂ (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n,
    if 8 * n + 2 = 1 + (2 * (k + 1) + 1) ^ 2 then (-1 : ℤ) ^ (k + 2) else 0

private def rhsC'₃ (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n,
    if 8 * n + 2 = 2 * (2 * (k + 1) + 1) ^ 2 then 1 else 0

private def rhsC' (n : ℕ) : ℤ := 2 * rhsC'₁ n + rhsC'₂ n + rhsC'₃ n

private lemma eight_mul_eq_double_sq_iff (n r k : ℕ) :
    8 * n + 2 = (2 * r + 3) ^ 2 + (2 * r + 3 + 2 * k) ^ 2 ↔
      n = triNat (r + 1) + triNat (r + k + 1) := by
  have h := eight_mul_add_triNat_add_two (r + 1) (r + k + 1)
  have hrw : (2 * (r + 1) + 1) ^ 2 + (2 * (r + k + 1) + 1) ^ 2 =
      (2 * r + 3) ^ 2 + (2 * r + 3 + 2 * k) ^ 2 := by ring
  rw [hrw] at h
  omega

private lemma eight_mul_eq_one_add_sq_iff (n k : ℕ) :
    8 * n + 2 = 1 + (2 * (k + 1) + 1) ^ 2 ↔ n = triNat (k + 1) := by
  have h := eight_mul_triNat_add_one (k + 1)
  omega

private lemma eight_mul_eq_two_mul_sq_iff (n k : ℕ) :
    8 * n + 2 = 2 * (2 * (k + 1) + 1) ^ 2 ↔ n = 2 * triNat (k + 1) := by
  have h := eight_mul_triNat_add_one (k + 1)
  omega

private lemma lt_triNat_succ (k : ℕ) : k < triNat (k + 1) := by
  have := le_triNat (k + 1); omega

private lemma triNat_succ_injective : Function.Injective (fun k : ℕ ↦ triNat (k + 1)) := by
  intro a b hab
  have ha := two_mul_triNat (a + 1)
  have hb := two_mul_triNat (b + 1)
  nlinarith

private lemma rhsC'₂_eval (k : ℕ) : rhsC'₂ (triNat (k + 1)) = (-1 : ℤ) ^ (k + 2) := by
  dsimp only [rhsC'₂]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left_iff]; intro h; exact (h ((eight_mul_eq_one_add_sq_iff _ k).mpr rfl)).elim
  · intro j _ hjk
    rw [ite_eq_right_iff]; intro h
    exact (hjk (triNat_succ_injective ((eight_mul_eq_one_add_sq_iff _ j).mp h).symm)).elim
  · intro hk; exact (hk (Finset.mem_range.mpr (lt_triNat_succ k))).elim

private lemma rhsC'₂_eq_zero {n : ℕ} (hn : ∀ k : ℕ, n ≠ triNat (k + 1)) : rhsC'₂ n = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
    (hn k ((eight_mul_eq_one_add_sq_iff n k).mp h)).elim

private lemma rhsC'₃_eval (k : ℕ) : rhsC'₃ (2 * triNat (k + 1)) = 1 := by
  dsimp only [rhsC'₃]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left_iff]; intro h; exact (h ((eight_mul_eq_two_mul_sq_iff _ k).mpr rfl)).elim
  · intro j _ hjk
    rw [ite_eq_right_iff]; intro h
    have heq := (eight_mul_eq_two_mul_sq_iff _ j).mp h
    exact (hjk (triNat_succ_injective (Nat.mul_left_cancel two_pos heq).symm)).elim
  · intro hk
    have hlt : k < 2 * triNat (k + 1) := by have := lt_triNat_succ k; omega
    exact (hk (Finset.mem_range.mpr hlt)).elim

private lemma rhsC'₃_eq_zero {n : ℕ} (hn : ∀ k : ℕ, n ≠ 2 * triNat (k + 1)) : rhsC'₃ n = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
    (hn k ((eight_mul_eq_two_mul_sq_iff n k).mp h)).elim

private lemma abs_rhsC'₁_le (n : ℕ) : |(rhsC'₁ n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  dsimp only [rhsC'₁]
  push_cast
  calc |∑ r ∈ Finset.range n, ∑ k ∈ Finset.range n,
          if 8 * n + 2 = (2 * r + 3) ^ 2 + (2 * r + 3 + 2 * k) ^ 2
          then (-1 : ℝ) ^ (k + 1) else 0|
      ≤ ∑ r ∈ Finset.range n, |∑ k ∈ Finset.range n,
          if 8 * n + 2 = (2 * r + 3) ^ 2 + (2 * r + 3 + 2 * k) ^ 2
          then (-1 : ℝ) ^ (k + 1) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range n, ∑ _k ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs <;> simp
    _ = (n : ℝ) ^ 2 := by simp [sq]

private lemma summable_abs_rhsC'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(rhsC' n : ℝ)| * r ^ n := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs1 : Summable fun n : ℕ ↦ |(rhsC'₁ n : ℝ)| * r ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_right (abs_rhsC'₁_le n) (pow_nonneg hr0 n))
      (summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm)
  have hs2 : Summable fun n : ℕ ↦ |(rhsC'₂ n : ℝ)| * r ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    have hle : |(rhsC'₂ n : ℝ)| ≤ 1 := by
      by_cases h : ∃ k : ℕ, n = triNat (k + 1)
      · obtain ⟨k, rfl⟩ := h; rw [rhsC'₂_eval]; simp
      · push Not at h; rw [rhsC'₂_eq_zero h]; simp
    nlinarith [pow_nonneg hr0 n]
  have hs3 : Summable fun n : ℕ ↦ |(rhsC'₃ n : ℝ)| * r ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    have hle : |(rhsC'₃ n : ℝ)| ≤ 1 := by
      by_cases h : ∃ k : ℕ, n = 2 * triNat (k + 1)
      · obtain ⟨k, rfl⟩ := h; rw [rhsC'₃_eval]; simp
      · push Not at h; rw [rhsC'₃_eq_zero h]; simp
    nlinarith [pow_nonneg hr0 n]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((hs1.mul_left 2).add hs2).add hs3)
  dsimp only [rhsC']
  push_cast
  have htri1 := abs_add_le (2 * (rhsC'₁ n : ℝ) + (rhsC'₂ n : ℝ)) (rhsC'₃ n : ℝ)
  have htri2 := abs_add_le (2 * (rhsC'₁ n : ℝ)) (rhsC'₂ n : ℝ)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
  nlinarith [pow_nonneg hr0 n]

private lemma tsum_rhsC'₁_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, (rhsC'₁ n : ℝ) * q ^ n) =
      ∑' r : ℕ, ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * q ^ (triNat (r + 1) + triNat (r + k + 1)) := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  let φ : ℕ × ℕ → ℕ := fun p ↦ triNat (p.1 + 1) + triNat (p.1 + p.2 + 1)
  let g : ℕ × ℕ → ℝ := fun p ↦ (-1 : ℝ) ^ (p.2 + 1) * q ^ φ p
  let F : ℕ → ℕ × ℕ → ℝ := fun n p ↦ if n = φ p then g p else 0
  have hg_sum : Summable g :=
    (summable_norm_two_dim_pow hq_norm (fun _ ↦ by simp) fun p ↦ by
      dsimp only [φ]; linarith [le_triNat (p.1 + 1), le_triNat (p.1 + p.2 + 1)]).of_norm
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (φ p, p)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp : ∀ x : ℕ × (ℕ × ℕ),
      x ∉ Set.range (fun p : ℕ × ℕ ↦ (φ p, p)) → Function.uncurry F x = 0 := by
    rintro ⟨n, p⟩ hx
    dsimp only [Function.uncurry, F]
    exact ite_eq_right_iff.mpr fun hn ↦ (hx ⟨p, Prod.ext hn.symm rfl⟩).elim
  have hF_sum : Summable (Function.uncurry F) :=
    (hinj.summable_iff hsupp).mp (hg_sum.congr fun p ↦ by simp [Function.uncurry, F])
  have hrow : ∀ n : ℕ, (rhsC'₁ n : ℝ) * q ^ n = ∑' p : ℕ × ℕ, F n p := fun n ↦ by
    have hfin : ∀ p ∉ Finset.range n ×ˢ Finset.range n, F n p = 0 := fun p hp ↦ by
      dsimp only [F]
      refine ite_eq_right_iff.mpr fun hn ↦ (hp (Finset.mem_product.mpr ⟨?_, ?_⟩)).elim
      · exact Finset.mem_range.mpr (by
          dsimp only [φ] at hn
          linarith [le_triNat (p.1 + 1), le_triNat (p.1 + p.2 + 1)])
      · exact Finset.mem_range.mpr (by
          dsimp only [φ] at hn
          linarith [le_triNat (p.1 + 1), le_triNat (p.1 + p.2 + 1)])
    rw [tsum_eq_sum hfin, Finset.sum_product]
    dsimp only [rhsC'₁, F, g, φ]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [eight_mul_eq_double_sq_iff]
    split_ifs with h
    · rw [h]
    · simp
  rw [tsum_congr hrow, ← hF_sum.tsum_comm]
  have hcol : ∀ p : ℕ × ℕ, (∑' n : ℕ, F n p) = g p := fun p ↦ by
    dsimp only [F]
    exact tsum_ite_eq (φ p) (fun _ ↦ g p)
  rw [tsum_congr hcol, hg_sum.tsum_prod]

/-- Closed-form finite integer sum formula for `C'(n)` deduced analytically from the generating
series identity for `C'`. -/
theorem C'_eq (n : ℕ) :
    C' n =
      2 * (∑ r ∈ Finset.range n, ∑ k ∈ Finset.range n,
        if 8 * n + 2 = (2 * r + 3) ^ 2 + (2 * r + 3 + 2 * k) ^ 2
        then (-1 : ℤ) ^ (k + 1) else 0) +
      (∑ k ∈ Finset.range n,
        if 8 * n + 2 = 1 + (2 * (k + 1) + 1) ^ 2 then (-1 : ℤ) ^ (k + 2) else 0) +
      ∑ k ∈ Finset.range n,
        if 8 * n + 2 = 2 * (2 * (k + 1) + 1) ^ 2 then 1 else 0 := by
  change C' n = rhsC' n
  refine int_eq_of_tsum_real_pow_eq (fun _ ↦ summable_abs_C'_mul_pow)
    (fun _ ↦ summable_abs_rhsC'_mul_pow) (fun q hq0 hq1 ↦ ?_) n
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hsC : Summable fun m : ℕ ↦ (C' m : ℝ) * q ^ m :=
    Summable.of_norm ((summable_abs_C'_mul_pow hq0.le hq1).congr fun m ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  rw [hsC.tsum_eq_zero_add, C'_zero, Int.cast_zero, zero_mul, zero_add,
    (tsum_C'_eq_double hq_norm).trans (tsum_double_eq_triNat_series hq_norm)]
  have hs1 : Summable fun m : ℕ ↦ (rhsC'₁ m : ℝ) * q ^ m :=
    Summable.of_norm ((Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ mul_le_mul_of_nonneg_right (abs_rhsC'₁_le m) (pow_nonneg hq0.le m))
      (summable_pow_mul_geometric_of_norm_lt_one 2 hq_norm)).congr fun m ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  have hs2_abs : Summable fun m : ℕ ↦ |(rhsC'₂ m : ℝ)| * q ^ m := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (summable_geometric_of_lt_one hq0.le hq1)
    have hle : |(rhsC'₂ m : ℝ)| ≤ 1 := by
      by_cases h : ∃ k : ℕ, m = triNat (k + 1)
      · obtain ⟨k, rfl⟩ := h; rw [rhsC'₂_eval]; simp
      · push Not at h; rw [rhsC'₂_eq_zero h]; simp
    nlinarith [pow_nonneg hq0.le m]
  have hs2 : Summable fun m : ℕ ↦ (rhsC'₂ m : ℝ) * q ^ m :=
    Summable.of_norm (hs2_abs.congr fun m ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  have hs3_abs : Summable fun m : ℕ ↦ |(rhsC'₃ m : ℝ)| * q ^ m := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (summable_geometric_of_lt_one hq0.le hq1)
    have hle : |(rhsC'₃ m : ℝ)| ≤ 1 := by
      by_cases h : ∃ k : ℕ, m = 2 * triNat (k + 1)
      · obtain ⟨k, rfl⟩ := h; rw [rhsC'₃_eval]; simp
      · push Not at h; rw [rhsC'₃_eq_zero h]; simp
    nlinarith [pow_nonneg hq0.le m]
  have hs3 : Summable fun m : ℕ ↦ (rhsC'₃ m : ℝ) * q ^ m :=
    Summable.of_norm (hs3_abs.congr fun m ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  have hsplit : (∑' m : ℕ, (rhsC' m : ℝ) * q ^ m) =
      2 * (∑' m : ℕ, (rhsC'₁ m : ℝ) * q ^ m) + (∑' m : ℕ, (rhsC'₂ m : ℝ) * q ^ m) +
        ∑' m : ℕ, (rhsC'₃ m : ℝ) * q ^ m := by
    have hrew : (fun m : ℕ ↦ (rhsC' m : ℝ) * q ^ m) = fun m ↦
        (2 * ((rhsC'₁ m : ℝ) * q ^ m) + (rhsC'₂ m : ℝ) * q ^ m) + (rhsC'₃ m : ℝ) * q ^ m :=
      funext fun m ↦ by dsimp only [rhsC']; push_cast; ring
    rw [hrew, ((hs1.mul_left 2).add hs2).tsum_add hs3, (hs1.mul_left 2).tsum_add hs2,
      tsum_mul_left]
  rw [hsplit, tsum_rhsC'₁_mul_pow hq0 hq1]
  congr 1
  · congr 1
    have hbij₂ := triNat_succ_injective.tsum_eq
      (f := fun m : ℕ ↦ (rhsC'₂ m : ℝ) * q ^ m) fun m hm ↦
      by_contra fun hnot ↦ hm (by
        dsimp only
        rw [rhsC'₂_eq_zero fun k hk ↦ hnot ⟨k, hk.symm⟩, Int.cast_zero, zero_mul])
    rw [← hbij₂]
    refine tsum_congr fun k ↦ ?_
    rw [rhsC'₂_eval, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · have hinj₃ : Function.Injective (fun k : ℕ ↦ 2 * triNat (k + 1)) := fun a b h ↦
      triNat_succ_injective (Nat.mul_left_cancel two_pos h)
    have hbij₃ := hinj₃.tsum_eq (f := fun m : ℕ ↦ (rhsC'₃ m : ℝ) * q ^ m) fun m hm ↦
      by_contra fun hnot ↦ hm (by
        dsimp only
        rw [rhsC'₃_eq_zero fun k hk ↦ hnot ⟨k, hk.symm⟩, Int.cast_zero, zero_mul])
    rw [← hbij₃]
    refine tsum_congr fun k ↦ ?_
    rw [rhsC'₃_eval, Int.cast_one, one_mul]

/-- For every positive integer `n` such that `8n + 2` is not the sum of two squares, `C'(n) = 0`. -/
theorem C'_eq_zero_of_eight_mul_add_two_not_sum_two_sq {n : ℕ} (hn : 0 < n)
    (hsq : ∀ x y : ℕ, 8 * n + 2 ≠ x ^ 2 + y ^ 2) : C' n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [C'_eq (m + 1)]
  have h1 : (∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
      if 8 * (m + 1) + 2 = (2 * r + 3) ^ 2 + (2 * r + 3 + 2 * k) ^ 2
      then (-1 : ℤ) ^ (k + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun k _ ↦
      ite_eq_right_iff.mpr fun h ↦ (hsq (2 * r + 3) (2 * r + 3 + 2 * k) h).elim
  have h2 : (∑ k ∈ Finset.range (m + 1),
      if 8 * (m + 1) + 2 = 1 + (2 * (k + 1) + 1) ^ 2 then (-1 : ℤ) ^ (k + 2) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
      (hsq 1 (2 * (k + 1) + 1) (by simpa only [one_pow] using h)).elim
  have h3 : (∑ k ∈ Finset.range (m + 1),
      if 8 * (m + 1) + 2 = 2 * (2 * (k + 1) + 1) ^ 2 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦
      (hsq (2 * (k + 1) + 1) (2 * (k + 1) + 1) (by rw [← two_mul]; exact h)).elim
  rw [h1, h2, h3, mul_zero, add_zero, add_zero]

/-- Equinumerosity `C₀ n = C₁ n` whenever `n > 0` and `8n + 2` is not a sum of two squares. -/
theorem C₀_eq_C₁_of_eight_mul_add_two_not_sum_two_sq {n : ℕ} (hn : 0 < n)
    (hsq : ∀ x y : ℕ, 8 * n + 2 ≠ x ^ 2 + y ^ 2) : C₀ n = C₁ n := by
  have hz := C'_eq_zero_of_eight_mul_add_two_not_sum_two_sq hn hsq
  rw [C'_def] at hz
  exact Int.ofNat.inj (sub_eq_zero.mp hz).symm

end Papers.arxiv_2412_11508
