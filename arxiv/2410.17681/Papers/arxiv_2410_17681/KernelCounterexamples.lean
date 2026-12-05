module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.ModifiedFejerDefs

import Papers.arxiv_2410_17681.BesselRemainder
import Papers.arxiv_2410_17681.BesselZeros
import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Modified Bessel--Fejér Kernels

Formal refutations of two claims from Acosta Babb, *A partial converse to the Riemann--Lebesgue
lemma for Bessel--Fourier series of order zero* (`arXiv:2410.17681v1`):

1. **`Papers.arxiv_2410_17681.not_besselFejerNonneg`**: refutes Conjecture 1
   (`\label{conj:KMpos}`, `sdthm.tex`, lines 34--36) at `α = 1 / 2` and `M = 2`. Using Taylor
   alternating-series enclosures for `J_0` and `J_1` together with mean-value bounds on `J_1`,
   we show that `K_2^{1/2}(1) = 0` and `(K_2^{1/2})'(1) > 0`, yielding `x ∈ [0, 1]` near `1`
   with `K_2^{1/2}(x) < 0`.
2. **`Papers.arxiv_2410_17681.not_exists_le_rpow_mul_besselFejerKernelEven`**: refutes the
   uniform pointwise lower bound `x^{α+1} K_M^{α,e}(x) ≥ -C` claimed for the even-frequency
   kernel (`wdthm.tex` line 115, `KMbounds.tex` lines 203--229) for every `0 ≤ α < 1 / 2`.
   Evaluating at `x_M = 1 - 1 / (4 * M)`, the main cosine phase shifts by `-π / 2`, making the
   block `M / 4 ≤ m ≤ M / 2` systematically negative of order `-M^{α + 1 / 2} → -∞`, while
   the remaining terms and the Hankel remainder remain `O(1)`.

## Source correspondence

* `sdthm.tex`, lines 34--36:
  `Papers.arxiv_2410_17681.not_besselFejerNonneg`.
* `wdthm.tex`, line 115 and `KMbounds.tex`, lines 203--229:
  `Papers.arxiv_2410_17681.not_exists_le_rpow_mul_besselFejerKernelEven`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### Alternating-series bounds and refutation of Conjecture 1 -/

private def besselTerm (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k + n) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))

private lemma besselTerm_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ besselTerm n x k := by
  dsimp only [besselTerm]
  positivity

private lemma besselTerm_antitone {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (N : ℕ)
    (hN : (x / 2) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * ((N + n + 1 : ℕ) : ℝ)) :
    Antitone (fun k : ℕ ↦ besselTerm n x (k + N)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hkN : (x / 2) ^ 2 ≤ ((k + N + 1 : ℕ) : ℝ) * ((k + N + n + 1 : ℕ) : ℝ) := by
    refine hN.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact_mod_cast (by omega : N + 1 ≤ k + N + 1)
    · exact_mod_cast (by omega : N + n + 1 ≤ k + N + n + 1)
  have hden : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) * ((k + N + n + 1 : ℕ) : ℝ) := by positivity
  have hratio : (x / 2) ^ 2 / (((k + N + 1 : ℕ) : ℝ) * ((k + N + n + 1 : ℕ) : ℝ)) ≤ 1 :=
    (div_le_one hden).mpr hkN
  have heq : besselTerm n x (k + 1 + N) = besselTerm n x (k + N) *
      ((x / 2) ^ 2 / (((k + N + 1 : ℕ) : ℝ) * ((k + N + n + 1 : ℕ) : ℝ))) := by
    dsimp only [besselTerm]
    rw [show k + 1 + N = (k + N) + 1 by omega, show (k + N + 1) + n = (k + N + n) + 1 by omega,
      Nat.factorial_succ (k + N), Nat.factorial_succ (k + N + n),
      show 2 * (k + N + 1) + n = (2 * (k + N) + n) + 2 by omega, pow_add]
    push_cast
    have hfac1 : (Nat.factorial (k + N) : ℝ) ≠ 0 := by positivity
    have hfac2 : (Nat.factorial (k + N + n) : ℝ) ≠ 0 := by positivity
    field_simp [hfac1, hfac2]
  rw [heq]
  exact mul_le_of_le_one_right (besselTerm_nonneg hx _) hratio

private lemma tsum_alt_nonneg {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hs : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * c k)) :
    0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * c k := by
  have hse : Summable (fun j : ℕ ↦ (-1 : ℝ) ^ (2 * j) * c (2 * j)) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun j : ℕ ↦ (-1 : ℝ) ^ (2 * j + 1) * c (2 * j + 1)) :=
    hs.comp_injective fun _ _ h ↦ by omega
  rw [← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
  refine tsum_nonneg fun j ↦ ?_
  have hev : (-1 : ℝ) ^ (2 * j) = 1 := by simp [pow_mul]
  have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hev, hodd, one_mul, neg_one_mul]
  linarith [hc_anti (by omega : 2 * j ≤ 2 * j + 1)]

private lemma abs_tsum_alt_le {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hs : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * c k)) :
    |∑' k : ℕ, (-1 : ℝ) ^ k * c k| ≤ c 0 := by
  have hlo : 0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * c k := tsum_alt_nonneg hc_anti hs
  have hs1_neg : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * c (k + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hs1 : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * c (k + 1)) := by
    have heq : (fun k : ℕ ↦ (-1 : ℝ) ^ k * c (k + 1)) =
        fun k ↦ -((-1 : ℝ) ^ (k + 1) * c (k + 1)) := by
      ext k; rw [pow_succ]; ring
    rw [heq]
    exact hs1_neg.neg
  have hc1_anti : Antitone (fun k : ℕ ↦ c (k + 1)) := fun _ _ h ↦ hc_anti (by omega)
  have h1_nn : 0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 1) := tsum_alt_nonneg hc1_anti hs1
  have hneg : ∑' b : ℕ, (-1 : ℝ) ^ (b + 1) * c (b + 1) =
      -∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 1) := by
    rw [← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ]; ring
  have hsplit : ∑' k : ℕ, (-1 : ℝ) ^ k * c k =
      c 0 - ∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 1) := by
    rw [hs.tsum_eq_zero_add, pow_zero, one_mul, hneg]
    ring
  rw [abs_of_nonneg hlo, hsplit]
  linarith

private lemma abs_besselJ_sub_sum_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (N : ℕ)
    (hN : (x / 2) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * ((N + n + 1 : ℕ) : ℝ)) :
    |besselJ (n : ℝ) x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * besselTerm n x k| ≤
      besselTerm n x N := by
  have hhas := (hasSum_nat_add_iff' N).mpr (hasSum_besselJ_natCast n x)
  have hterm_eq : ∀ k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (2 * k + n) /
      ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ)) =
      (-1 : ℝ) ^ k * besselTerm n x k := fun k ↦ by
    dsimp only [besselTerm]; ring
  have hhas' : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + N) * besselTerm n x (k + N))
      (besselJ (n : ℝ) x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * besselTerm n x k) := by
    convert hhas using 1
    · ext k; exact (hterm_eq (k + N)).symm
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ (hterm_eq k).symm
  have htail_eq : (fun k : ℕ ↦ (-1 : ℝ) ^ (k + N) * besselTerm n x (k + N)) =
      fun k ↦ (-1 : ℝ) ^ N * ((-1 : ℝ) ^ k * besselTerm n x (k + N)) := by
    ext k; rw [pow_add]; ring
  have hsumm : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * besselTerm n x (k + N)) := by
    have heq : (fun k : ℕ ↦ (-1 : ℝ) ^ k * besselTerm n x (k + N)) =
        fun k ↦ (-1 : ℝ) ^ N * ((-1 : ℝ) ^ (k + N) * besselTerm n x (k + N)) := by
      ext k
      calc (-1 : ℝ) ^ k * besselTerm n x (k + N)
          = (-1 : ℝ) ^ (2 * N) * ((-1 : ℝ) ^ k * besselTerm n x (k + N)) := by
            rw [show (-1 : ℝ) ^ (2 * N) = 1 by simp [pow_mul], one_mul]
        _ = (-1 : ℝ) ^ N * ((-1 : ℝ) ^ (k + N) * besselTerm n x (k + N)) := by
            rw [two_mul, pow_add, pow_add]; ring
    rw [heq]
    exact hhas'.summable.mul_left _
  rw [← hhas'.tsum_eq, htail_eq, tsum_mul_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  simpa only [zero_add] using abs_tsum_alt_le (besselTerm_antitone hx N hN) hsumm

private lemma besselJ_gt_of_sum_gt (n : ℕ) {x c : ℝ} (hx : 0 ≤ x) (N : ℕ)
    (hN : (x / 2) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * ((N + n + 1 : ℕ) : ℝ))
    (hval : besselTerm n x N + c < ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * besselTerm n x k) :
    c < besselJ (n : ℝ) x := by
  linarith [(abs_le.mp (abs_besselJ_sub_sum_le n hx N hN)).1]

private lemma besselJ_lt_of_sum_lt (n : ℕ) {x c : ℝ} (hx : 0 ≤ x) (N : ℕ)
    (hN : (x / 2) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * ((N + n + 1 : ℕ) : ℝ))
    (hval : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * besselTerm n x k + besselTerm n x N < c) :
    besselJ (n : ℝ) x < c := by
  linarith [(abs_le.mp (abs_besselJ_sub_sum_le n hx N hN)).2]

private lemma besselJ_zero_240_pos : 0 < besselJ 0 (2.40 : ℝ) := by
  simpa using besselJ_gt_of_sum_gt 0 (x := 2.40) (c := 0) (by norm_num) 6 (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, besselTerm]
    norm_num [Nat.factorial])

private lemma besselJ_zero_241_neg : besselJ 0 (2.41 : ℝ) < 0 := by
  simpa using besselJ_lt_of_sum_lt 0 (x := 2.41) (c := 0) (by norm_num) 5 (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, besselTerm]
    norm_num [Nat.factorial])

private lemma besselJ_zero_551_neg : besselJ 0 (5.51 : ℝ) < 0 := by
  simpa using besselJ_lt_of_sum_lt 0 (x := 5.51) (c := 0) (by norm_num) 9 (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, besselTerm]
    norm_num [Nat.factorial])

private lemma besselJ_zero_553_pos : 0 < besselJ 0 (5.53 : ℝ) := by
  simpa using besselJ_gt_of_sum_gt 0 (x := 5.53) (c := 0) (by norm_num) 9 (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, besselTerm]
    norm_num [Nat.factorial])

private lemma besselJ_one_2405_le : besselJ 1 (2.405 : ℝ) ≤ 0.525 := by
  simpa using (besselJ_lt_of_sum_lt 1 (x := 2.405) (c := 0.525) (by norm_num) 4 (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, besselTerm]
    norm_num [Nat.factorial])).le

private lemma besselJ_one_552_le : besselJ 1 (5.52 : ℝ) ≤ -0.335 := by
  simpa using (besselJ_lt_of_sum_lt 1 (x := 5.52) (c := -0.335) (by norm_num) 8 (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, besselTerm]
    norm_num [Nat.factorial])).le

private lemma besselJZero_mem_Ioo_of_opp_sign {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hlo : besselJZero (m - 1) < a) (hhi : b < besselJZero (m + 1))
    (hopp : besselJ 0 a * besselJ 0 b < 0) : a < besselJZero m ∧ besselJZero m < b := by
  have hcont : ContinuousOn (besselJ 0) (Icc a b) := by
    simpa using (continuous_besselJ_natCast 0).continuousOn
  have hex : ∃ c ∈ Icc a b, besselJ 0 c = 0 := by
    rcases mul_neg_iff.mp hopp with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hb_neg.le, ha_pos.le⟩
    · exact intermediate_value_Icc hab.le hcont ⟨ha_neg.le, hb_pos.le⟩
  obtain ⟨c, hc, hc0⟩ := hex
  have hc_ioo : c ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hc.1 fun h ↦ by subst h; simp [hc0] at hopp,
     lt_of_le_of_ne hc.2 fun h ↦ by subst h; simp [hc0] at hopp⟩
  obtain ⟨k, _, rfl⟩ := (besselJ_zero_eq_zero_iff_exists_besselJZero (ha0.trans hc_ioo.1)).mp hc0
  have hk_gt : m - 1 < k := strictMono_besselJZero.lt_iff_lt.mp (hlo.trans hc_ioo.1)
  have hk_lt : k < m + 1 := strictMono_besselJZero.lt_iff_lt.mp (hc_ioo.2.trans hhi)
  have hkm : k = m := by omega
  subst hkm; exact hc_ioo

private lemma besselJZero_one_bounds : 2.40 < besselJZero 1 ∧ besselJZero 1 < 2.41 := by
  have hj2 : (2.41 : ℝ) < besselJZero 2 := by
    have h := pi_mul_sub_pi_div_four_lt_besselJZero (m := 2) (by omega); nlinarith [pi_gt_three]
  exact besselJZero_mem_Ioo_of_opp_sign (m := 1) le_rfl (by norm_num) (by norm_num)
    (by simp [besselJZero_zero]; norm_num) hj2
    (mul_neg_of_pos_of_neg besselJ_zero_240_pos besselJ_zero_241_neg)

private lemma besselJZero_two_bounds : 5.51 < besselJZero 2 ∧ besselJZero 2 < 5.53 := by
  have hj3 : (5.53 : ℝ) < besselJZero 3 := by
    have h := pi_mul_sub_pi_div_four_lt_besselJZero (m := 3) (by omega); nlinarith [pi_gt_three]
  exact besselJZero_mem_Ioo_of_opp_sign (m := 2) (by omega) (by norm_num) (by norm_num)
    (besselJZero_one_bounds.2.trans (by norm_num)) hj3
    (mul_neg_of_neg_of_pos besselJ_zero_551_neg besselJ_zero_553_pos)

private lemma abs_besselJ_one_sub_le {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    |besselJ 1 a - besselJ 1 b| ≤ 2 * |a - b| := by
  have hdiff : ∀ x ∈ Ici (2 : ℝ), DifferentiableAt ℝ (besselJ 1) x := fun x _ ↦ by
    simpa using (analyticAt_besselJ_natCast 1 x).differentiableAt
  have hderiv : ∀ x ∈ Ici (2 : ℝ), ‖deriv (besselJ 1) x‖ ≤ 2 := fun x (hx : 2 ≤ x) ↦ by
    have hx0 : 0 < x := by linarith
    have hprod :=
      (hasDerivAt_mul_besselJ_one x).unique ((hasDerivAt_id' x).fun_mul (hdiff x hx).hasDerivAt)
    have hd1 : deriv (besselJ 1) x = besselJ 0 x - besselJ 1 x / x := by
      field_simp [hx0.ne']; linarith
    have hb0 : |besselJ 0 x| ≤ 1 := by simpa using abs_besselJ_natCast_le_one 0 x
    have hb1 : |besselJ 1 x| ≤ 1 := by simpa using abs_besselJ_natCast_le_one 1 x
    rw [Real.norm_eq_abs, hd1]; refine (abs_sub _ _).trans ?_; rw [abs_div, abs_of_pos hx0]
    have hdiv : |besselJ 1 x| / x ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right hb1 hx0.le).trans (one_div_le_one_div_of_le (by norm_num) hx)
    linarith
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (2 : ℝ)).norm_image_sub_le_of_norm_deriv_le hdiff hderiv hb ha

private lemma besselJ_one_besselJZero_one_le : besselJ 1 (besselJZero 1) ≤ 0.535 := by
  have h2 : (2 : ℝ) ≤ besselJZero 1 := by
    rw [← besselJOrderZero_zero_one_eq_besselJZero]; exact two_lt_besselJOrderZero_zero_one.le
  have hmvt := abs_besselJ_one_sub_le h2 (by norm_num : (2 : ℝ) ≤ 2.405)
  have hdist : |besselJZero 1 - 2.405| ≤ 0.005 :=
    abs_le.mpr ⟨by linarith [besselJZero_one_bounds.1], by linarith [besselJZero_one_bounds.2]⟩
  linarith [(abs_le.mp hmvt).2, besselJ_one_2405_le]

private lemma besselJ_one_besselJZero_two_le : besselJ 1 (besselJZero 2) ≤ -0.315 := by
  have hmvt := abs_besselJ_one_sub_le
    (by linarith [besselJZero_two_bounds.1] : (2 : ℝ) ≤ besselJZero 2)
    (by norm_num : (2 : ℝ) ≤ 5.52)
  have hdist : |besselJZero 2 - 5.52| ≤ 0.01 :=
    abs_le.mpr ⟨by linarith [besselJZero_two_bounds.1], by linarith [besselJZero_two_bounds.2]⟩
  linarith [(abs_le.mp hmvt).2, besselJ_one_552_le]

private lemma hasDerivAt_besselFejerKernel_half_two :
    HasDerivAt (besselFejerKernel (1 / 2) 2)
      (-((2 / 3 : ℝ) * (besselJZero 1) ^ (3 / 2 : ℝ) * besselJ 1 (besselJZero 1) +
        (1 / 3 : ℝ) * (besselJZero 2) ^ (3 / 2 : ℝ) * besselJ 1 (besselJZero 2))) 1 := by
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hfun : besselFejerKernel (1 / 2) 2 = fun x : ℝ ↦
      ((2 / 3 : ℝ) * (besselJZero 1) ^ (1 / 2 : ℝ)) * besselJ 0 (besselJZero 1 * x) +
        ((1 / 3 : ℝ) * (besselJZero 2) ^ (1 / 2 : ℝ)) * besselJ 0 (besselJZero 2 * x) := by
    ext x; rw [besselFejerKernel_of_pos (1 / 2) (by decide : 1 ≤ 2), hIcc2,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num
  have hd_mul : ∀ m : ℕ, 1 ≤ m →
      HasDerivAt (fun x : ℝ ↦ besselJ 0 (besselJZero m * x))
        (-(besselJZero m * besselJ 1 (besselJZero m))) 1 := fun m _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ besselJZero m * x) (besselJZero m) 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).const_mul (besselJZero m)
    refine ((hasDerivAt_besselJ_zero (besselJZero m * 1)).comp 1 h1).congr_deriv ?_
    rw [mul_one]; ring
  have hrpow : ∀ {y : ℝ}, 0 < y → y ^ (1 / 2 : ℝ) * y = y ^ (3 / 2 : ℝ) := fun {y} hy ↦ by
    nth_rw 2 [← rpow_one y]; rw [← rpow_add hy]; norm_num
  rw [hfun]
  refine (((hd_mul 1 le_rfl).const_mul ((2 / 3 : ℝ) * (besselJZero 1) ^ (1 / 2 : ℝ))).add
    ((hd_mul 2 (by omega)).const_mul ((1 / 3 : ℝ) * (besselJZero 2) ^ (1 / 2 : ℝ)))
    ).congr_deriv ?_
  rw [mul_neg, mul_neg,
    show (2 / 3 : ℝ) * (besselJZero 1) ^ (1 / 2 : ℝ) * (besselJZero 1 * besselJ 1 (besselJZero 1)) =
      (2 / 3 : ℝ) * ((besselJZero 1) ^ (1 / 2 : ℝ) * besselJZero 1) * besselJ 1 (besselJZero 1) by
      ring,
    show (1 / 3 : ℝ) * (besselJZero 2) ^ (1 / 2 : ℝ) * (besselJZero 2 * besselJ 1 (besselJZero 2)) =
      (1 / 3 : ℝ) * ((besselJZero 2) ^ (1 / 2 : ℝ) * besselJZero 2) * besselJ 1 (besselJZero 2) by
      ring,
    hrpow (besselJZero_pos le_rfl), hrpow (besselJZero_pos (by omega))]; ring

/-- Counterexample refuting Conjecture 1 (`\label{conj:KMpos}`, `sdthm.tex` lines 34--36):
`besselFejerKernel (1 / 2) 2` has strictly positive derivative at `1` where it vanishes, so it
takes strictly negative values in `[0, 1]`. -/
theorem not_besselFejerNonneg : ¬ BesselFejerNonneg := by
  intro hpos; rw [besselFejerNonneg_iff] at hpos
  let d : ℝ := -((2 / 3 : ℝ) * (besselJZero 1) ^ (3 / 2 : ℝ) * besselJ 1 (besselJZero 1) +
    (1 / 3 : ℝ) * (besselJZero 2) ^ (3 / 2 : ℝ) * besselJ 1 (besselJZero 2))
  have hj1_pos : 0 < besselJZero 1 := besselJZero_pos le_rfl
  have hj2_pos : 0 < besselJZero 2 := besselJZero_pos (by omega)
  have hr32 : ∀ {y : ℝ}, 0 < y → y ^ (3 / 2 : ℝ) = sqrt (y ^ 3) := fun {y} hy ↦ by
    rw [sqrt_eq_rpow, ← rpow_natCast y 3, ← rpow_mul hy.le]; norm_num
  have hcomp : 1.07 * (besselJZero 1) ^ (3 / 2 : ℝ) < 0.315 * (besselJZero 2) ^ (3 / 2 : ℝ) := by
    rw [hr32 hj1_pos, hr32 hj2_pos]
    have hsq : (1.07 * sqrt (besselJZero 1 ^ 3)) ^ 2 < (0.315 * sqrt (besselJZero 2 ^ 3)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt (pow_nonneg hj1_pos.le 3), sq_sqrt (pow_nonneg hj2_pos.le 3)]
      have h1_sq : besselJZero 1 ^ 2 < 2.41 ^ 2 := by nlinarith [besselJZero_one_bounds.2, hj1_pos]
      have h1 : besselJZero 1 ^ 3 < 14 := by nlinarith [besselJZero_one_bounds.2, hj1_pos, h1_sq]
      have h2_sq : 5.51 ^ 2 < besselJZero 2 ^ 2 := by nlinarith [besselJZero_two_bounds.1, hj2_pos]
      have h2 : 167.2 < besselJZero 2 ^ 3 := by nlinarith [besselJZero_two_bounds.1, hj2_pos, h2_sq]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hd_pos : 0 < d := by
    dsimp only [d]; linarith [mul_le_mul_of_nonneg_left besselJ_one_besselJZero_one_le
      (by positivity : 0 ≤ (2 / 3 : ℝ) * (besselJZero 1) ^ (3 / 2 : ℝ)),
      mul_le_mul_of_nonneg_left besselJ_one_besselJZero_two_le
        (by positivity : 0 ≤ (1 / 3 : ℝ) * (besselJZero 2) ^ (3 / 2 : ℝ))]
  have hslope_raw := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_besselFejerKernel_half_two
  have hslope : Tendsto (fun x : ℝ ↦ (x - 1)⁻¹ * (besselFejerKernel (1 / 2) 2 x -
      besselFejerKernel (1 / 2) 2 1)) (𝓝[≠] 1) (𝓝 d) := by
    refine hslope_raw.congr' (eventually_nhdsWithin_of_forall fun x _ ↦ ?_)
    rw [slope_def_field, div_eq_inv_mul]
  have hev_slope : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < (x - 1)⁻¹ * besselFejerKernel (1 / 2) 2 x := by
    have h0 := (hslope.mono_left
      (nhdsWithin_mono 1 fun _ hx ↦ (Set.mem_Iio.mp hx).ne)).eventually (Ioi_mem_nhds hd_pos)
    filter_upwards [h0] with x hx
    rwa [besselFejerKernel_one (1 / 2) (by decide : 1 ≤ 2), sub_zero] at hx
  have hev_Ioo : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
    nhdsWithin_mono 1 (fun _ hx ↦ hx) (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
  obtain ⟨x, hx_slope, hx_Ioo⟩ := (hev_slope.and hev_Ioo).exists
  have hneg : besselFejerKernel (1 / 2) 2 x < 0 := by
    have hinv_neg : (x - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [hx_Ioo.2])
    by_contra! hnn; linarith [mul_nonpos_of_nonpos_of_nonneg hinv_neg.le hnn]
  linarith [hpos (1 / 2) (by norm_num) (by norm_num) 2 (by decide) x ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩]

/-! ### Refutation of uniform pointwise lower bound for `K_M^{α,e}` -/

private lemma unit_sub_quarter_mem {M : ℕ} (hM : 1 ≤ M) :
    1 / 2 ≤ 1 - 1 / (4 * (M : ℝ)) ∧ 1 - 1 / (4 * (M : ℝ)) ≤ 1 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h4M : 1 / (4 * (M : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / (4 * (M : ℝ)) by positivity]⟩

private lemma cos_besselJZero_mul_sub_pi_div_four (m M : ℕ) (hM : 1 ≤ M) :
    cos (besselJZero (2 * m) * (1 - 1 / (4 * (M : ℝ))) - π / 4) =
      -sin ((m : ℝ) * π / (2 * (M : ℝ)) - π / (16 * (M : ℝ)) -
        (besselJZero (2 * m) - ((2 * m : ℕ) * π - π / 4)) * (1 - 1 / (4 * (M : ℝ)))) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ε : ℝ := besselJZero (2 * m) - ((2 * m : ℕ) * π - π / 4)
  let x : ℝ := 1 - 1 / (4 * (M : ℝ))
  let θ : ℝ := (m : ℝ) * π / (2 * (M : ℝ)) - π / (16 * (M : ℝ)) - ε * x
  have harg : besselJZero (2 * m) * x - π / 4 = (m : ℕ) * (2 * π) - (π / 2 + θ) := by
    dsimp only [ε, x, θ]; push_cast; field_simp [hM0]; ring
  rw [harg, cos_sub, show (m : ℝ) * (2 * π) = ((2 * m : ℕ) : ℝ) * π by push_cast; ring,
    cos_nat_mul_pi, sin_nat_mul_pi, (even_two_mul m).neg_one_pow, one_mul, zero_mul, add_zero,
    add_comm (π / 2) θ, cos_add_pi_div_two]

private lemma fejer_weight_bounds {m M : ℕ} (hmM : m ≤ M) :
    0 ≤ 1 - (m : ℝ) / ((M : ℝ) + 1) ∧ 1 - (m : ℝ) / ((M : ℝ) + 1) ≤ 1 := by
  have hm1 : (m : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ M + 1)
  have hle1 : (m : ℝ) / ((M : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mpr hm1
  exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ (m : ℝ) / ((M : ℝ) + 1) by positivity]⟩

private lemma abs_besselJZero_even_err_mul_le {C₀ : ℝ}
    (hC₀ : ∀ k : ℕ, 1 ≤ k → |besselJZero k - ((k : ℝ) * π - π / 4)| ≤ C₀ / (k : ℝ))
    {m₀ m M : ℕ} (hm₀ : 1 ≤ m₀) (hm_lo : m₀ ≤ m) (hM : 1 ≤ M) :
    |(besselJZero (2 * m) - ((2 * m : ℕ) * π - π / 4)) * (1 - 1 / (4 * (M : ℝ)))| ≤
      C₀ / (2 * (m : ℝ)) ∧ C₀ / (2 * (m : ℝ)) ≤ C₀ / (2 * (m₀ : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm₀.trans hm_lo
  have hC₀_nn : 0 ≤ C₀ := by
    have := (abs_nonneg _).trans (hC₀ 1 le_rfl); simpa using this
  have hx := unit_sub_quarter_mem hM
  have hε : |besselJZero (2 * m) - ((2 * m : ℕ) * π - π / 4)| ≤ C₀ / (2 * (m : ℝ)) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hC₀ (2 * m) (by omega)
  refine ⟨?_, div_le_div_of_nonneg_left hC₀_nn (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_lo) (by norm_num))⟩
  rw [abs_mul, abs_of_nonneg (by linarith [hx.1] : 0 ≤ 1 - 1 / (4 * (M : ℝ)))]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hε

private lemma cos_even_zero_upper {C₀ : ℝ}
    (hC₀ : ∀ k : ℕ, 1 ≤ k → |besselJZero k - ((k : ℝ) * π - π / 4)| ≤ C₀ / (k : ℝ))
    {m₀ M m : ℕ} (hm₀ : 1 ≤ m₀) (hm₀_bd : C₀ / (2 * (m₀ : ℝ)) ≤ π / 8)
    (hM : 1 ≤ M) (hm_lo : m₀ ≤ m) (hm_hi : m ≤ M) :
    cos (besselJZero (2 * m) * (1 - 1 / (4 * (M : ℝ))) - π / 4) ≤
      π / (16 * (M : ℝ)) + C₀ / (2 * (m : ℝ)) := by
  rw [cos_besselJZero_mul_sub_pi_div_four m M hM]
  set ε : ℝ := besselJZero (2 * m) - ((2 * m : ℕ) * π - π / 4)
  set x : ℝ := 1 - 1 / (4 * (M : ℝ))
  set θ : ℝ := (m : ℝ) * π / (2 * (M : ℝ)) - π / (16 * (M : ℝ)) - ε * x
  obtain ⟨hεx_raw, hε_le⟩ := abs_besselJZero_even_err_mul_le (M := M) hC₀ hm₀ hm_lo hM
  have hεx : |ε * x| ≤ C₀ / (2 * (m : ℝ)) := hεx_raw
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm₀.trans hm_lo
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hmain_le : (m : ℝ) * π / (2 * (M : ℝ)) ≤ π / 2 := by
    have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_hi
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  have h16M : π / (16 * (M : ℝ)) ≤ π / 16 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have hmain_nn : 0 ≤ (m : ℝ) * π / (2 * (M : ℝ)) := by positivity
  have h0 : 0 < π / (16 * (M : ℝ)) := by positivity
  by_cases hθ0 : 0 ≤ θ
  · have hsin := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [(abs_le.mp hεx).1])
    linarith [(abs_nonneg (ε * x)).trans hεx]
  · push Not at hθ0
    have hsin : sin (-θ) ≤ -θ := sin_le (by linarith)
    rw [sin_neg] at hsin
    linarith [(abs_le.mp hεx).2]

private lemma cos_even_zero_block_upper {C₀ : ℝ}
    (hC₀ : ∀ k : ℕ, 1 ≤ k → |besselJZero k - ((k : ℝ) * π - π / 4)| ≤ C₀ / (k : ℝ))
    {m₀ M m : ℕ} (hm₀ : 1 ≤ m₀) (hm₀_bd : C₀ / (2 * (m₀ : ℝ)) ≤ π / 64)
    (hM : 16 ≤ M) (hm₀_le : m₀ ≤ M / 4) (hm_lo : M / 4 ≤ m) (hm_hi : m ≤ M / 2) :
    cos (besselJZero (2 * m) * (1 - 1 / (4 * (M : ℝ))) - π / 4) ≤ -sin (π / 32) := by
  rw [cos_besselJZero_mul_sub_pi_div_four m M (by omega)]
  set ε : ℝ := besselJZero (2 * m) - ((2 * m : ℕ) * π - π / 4)
  set x : ℝ := 1 - 1 / (4 * (M : ℝ))
  set θ : ℝ := (m : ℝ) * π / (2 * (M : ℝ)) - π / (16 * (M : ℝ)) - ε * x
  obtain ⟨hεx1, hεx2⟩ :=
    abs_besselJZero_even_err_mul_le (M := M) hC₀ hm₀ (hm₀_le.trans hm_lo) (by omega)
  have hεx : |ε * x| ≤ π / 64 := hεx1.trans (hεx2.trans hm₀_bd)
  have hM16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hm_lo_real : (M : ℝ) / 8 ≤ (m : ℝ) := by
    have : (M : ℝ) ≤ 4 * (m : ℝ) + 3 := by exact_mod_cast (by omega : M ≤ 4 * m + 3)
    linarith
  have hm_hi_real : (m : ℝ) ≤ (M : ℝ) / 2 := by
    have : 2 * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ M)
    linarith
  have hmain_lo : π / 16 ≤ (m : ℝ) * π / (2 * (M : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [pi_pos]
  have hmain_hi : (m : ℝ) * π / (2 * (M : ℝ)) ≤ π / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  have h16M : π / (16 * (M : ℝ)) ≤ π / 256 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have h0 : 0 < π / (16 * (M : ℝ)) := by positivity
  have hθ_lo : π / 32 ≤ θ := by linarith [(abs_le.mp hεx).2]
  have hθ_hi : θ ≤ π / 2 := by linarith [(abs_le.mp hεx).1, pi_pos]
  have hsin_le := strictMonoOn_sin.monotoneOn
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], hθ_hi⟩ hθ_lo
  linarith

private lemma sum_rpow_sub_three_halves_le {α : ℝ} (hα1 : α < 1 / 2) {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (α - 3 / 2 : ℝ) ≤ 1 + 1 / (1 / 2 - α) := by
  have hden_pos : 0 < 1 / 2 - α := by linarith
  have hind : ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ (α - 3 / 2 : ℝ) ≤
        1 + (1 / (1 / 2 - α) - (n : ℝ) ^ (α - 1 / 2 : ℝ) / (1 / 2 - α)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_rpow]; linarith
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      let F : ℝ → ℝ := fun t ↦ -(t ^ (α - 1 / 2 : ℝ) / (1 / 2 - α))
      have hF_cont : ContinuousOn F (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
        ((continuousOn_id.rpow_const fun t ht ↦
          Or.inl (by linarith [ht.1] : t ≠ 0)).div_const _).neg
      have hF_deriv : ∀ t ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt F (t ^ (α - 3 / 2 : ℝ)) t := fun t ht ↦ by
        have ht_ne : t ≠ 0 := (by linarith [ht.1] : 0 < t).ne'
        refine (((hasDerivAt_rpow_const (p := α - 1 / 2) (Or.inl ht_ne)).div_const
          (1 / 2 - α)).neg).congr_deriv ?_
        rw [show (α - 1 / 2 : ℝ) - 1 = α - 3 / 2 by ring,
          show -((α - 1 / 2) * t ^ (α - 3 / 2) / (1 / 2 - α)) =
            t ^ (α - 3 / 2) * ((1 / 2 - α) / (1 / 2 - α)) by ring,
          div_self hden_pos.ne', mul_one]
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ t ^ (α - 3 / 2 : ℝ))
        hk1 hF_cont hF_deriv
      rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hc_eq
      have hmvt : ((k + 1 : ℕ) : ℝ) ^ (α - 3 / 2 : ℝ) ≤ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) := by
        rw [← hc_eq]; exact rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith)
      dsimp only [F] at hmvt; linarith
  have hnn : 0 ≤ (M : ℝ) ^ (α - 1 / 2 : ℝ) / (1 / 2 - α) :=
    div_nonneg (rpow_nonneg (Nat.cast_nonneg M) _) hden_pos.le
  linarith [hind M hM]

private lemma abs_kernelEven_rem_sum_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C_rem > 0, ∀ M : ℕ, 1 ≤ M →
      |∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * (1 - 1 / (4 * (M : ℝ))) ^ (α + 1) *
          (besselJZero m) ^ α *
            besselJRemainder0 (besselJZero (2 * m) * (1 - 1 / (4 * (M : ℝ))))| ≤ C_rem := by
  obtain ⟨C_R, hCR, hR⟩ := exists_abs_besselJRemainder0_le_rpow
  obtain ⟨C_Z, hCZ, hZ⟩ := besselJZero_le_mul
  refine ⟨C_Z ^ α * C_R * (1 + 1 / (1 / 2 - α)), by positivity, fun M hM ↦ ?_⟩
  let x : ℝ := 1 - 1 / (4 * (M : ℝ))
  have hx := unit_sub_quarter_mem hM
  have hx_nn : 0 ≤ x := by linarith [hx.1]
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      |(1 - (m : ℝ) / ((M : ℝ) + 1)) * x ^ (α + 1) * (besselJZero m) ^ α *
        besselJRemainder0 (besselJZero (2 * m) * x)| ≤
        C_Z ^ α * C_R * (m : ℝ) ^ (α - 3 / 2 : ℝ) := fun m hm ↦ by
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    obtain ⟨hw_nn, hw_le1⟩ := fejer_weight_bounds hmM
    have hx_le1 : x ^ (α + 1) ≤ 1 := rpow_le_one hx_nn hx.2 (by linarith)
    have hxp_nn : 0 ≤ x ^ (α + 1) := rpow_nonneg hx_nn _
    have hjm_nn : 0 ≤ (besselJZero m) ^ α := rpow_nonneg (besselJZero_pos hm1).le _
    have hjm_le : (besselJZero m) ^ α ≤ C_Z ^ α * (m : ℝ) ^ α := by
      rw [← mul_rpow hCZ.le hm_pos.le]; exact rpow_le_rpow (besselJZero_pos hm1).le (hZ m hm1) hα0
    have harg_ge : (m : ℝ) ≤ besselJZero (2 * m) * x := by
      have h2m : 2 * (m : ℝ) < besselJZero (2 * m) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using natCast_lt_besselJZero (by omega : 1 ≤ 2 * m)
      nlinarith [hx.1]
    have hrem_le : |besselJRemainder0 (besselJZero (2 * m) * x)| ≤
        C_R * (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (hR _ (hm_ge1.trans harg_ge)).trans <| mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hm_pos harg_ge (by norm_num)) hCR.le
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_nonneg hxp_nn,
      abs_of_nonneg hjm_nn]
    calc (1 - (m : ℝ) / ((M : ℝ) + 1)) * x ^ (α + 1) * (besselJZero m) ^ α *
          |besselJRemainder0 (besselJZero (2 * m) * x)|
        ≤ 1 * 1 * (C_Z ^ α * (m : ℝ) ^ α) * (C_R * (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul (mul_le_mul hw_le1 hx_le1 hxp_nn zero_le_one)
            hjm_le hjm_nn (mul_nonneg zero_le_one zero_le_one)) hrem_le (abs_nonneg _)
            (by positivity)
      _ = C_Z ^ α * C_R * (m : ℝ) ^ (α - 3 / 2 : ℝ) := by
          rw [one_mul, one_mul, show C_Z ^ α * (m : ℝ) ^ α * (C_R * (m : ℝ) ^ (-(3 / 2 : ℝ))) =
            C_Z ^ α * C_R * ((m : ℝ) ^ α * (m : ℝ) ^ (-(3 / 2 : ℝ))) by ring,
            ← rpow_add hm_pos, show α + -(3 / 2 : ℝ) = α - 3 / 2 by ring]
  calc |∑ m ∈ Finset.Icc 1 M, _|
      ≤ ∑ m ∈ Finset.Icc 1 M, |(1 - (m : ℝ) / ((M : ℝ) + 1)) * x ^ (α + 1) *
          (besselJZero m) ^ α * besselJRemainder0 (besselJZero (2 * m) * x)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ C_Z ^ α * C_R * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (α - 3 / 2 : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ C_Z ^ α * C_R * (1 + 1 / (1 / 2 - α)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_sub_three_halves_le hα1 hM) (by positivity)

private lemma kernelEven_cos_sum_upper {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ M₀ : ℕ, ∃ C_cos ≥ (0 : ℝ), ∃ c_neg > (0 : ℝ), 16 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      ∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * ((besselJZero m) ^ α / sqrt (besselJZero (2 * m))) *
          cos (besselJZero (2 * m) * (1 - 1 / (4 * (M : ℝ))) - π / 4) ≤
        C_cos - c_neg * (M : ℝ) ^ (α + 1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_besselJZero_sub_linear_le
  obtain ⟨C_Z, hCZ, hZ⟩ := besselJZero_le_mul
  have hC₀_lt : 0 < C₀ := hC₀_pos
  have hCZ_lt : 0 < C_Z := hCZ
  obtain ⟨m₀_raw, hm₀_raw⟩ := exists_nat_gt (64 * C₀ / (2 * π))
  let m₀ : ℕ := max m₀_raw 1
  have hm₀ : 1 ≤ m₀ := le_max_right _ _
  have hm₀_bd : C₀ / (2 * (m₀ : ℝ)) ≤ π / 64 := by
    have hm₀_gt : 64 * C₀ / (2 * π) < (m₀ : ℝ) :=
      hm₀_raw.trans_le (by exact_mod_cast le_max_left m₀_raw 1)
    rw [div_lt_iff₀ (by positivity)] at hm₀_gt
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm₀_bd8 : C₀ / (2 * (m₀ : ℝ)) ≤ π / 8 := hm₀_bd.trans (by linarith [pi_pos])
  let M₀ : ℕ := max 16 (4 * m₀)
  let C_head : ℝ := ∑ m ∈ Finset.Icc 1 (m₀ - 1), (besselJZero m) ^ α / sqrt (besselJZero (2 * m))
  have hC_head_nn : 0 ≤ C_head := Finset.sum_nonneg fun m hm ↦
    div_nonneg (rpow_nonneg (besselJZero_pos (Finset.mem_Icc.mp hm).1).le _) (sqrt_nonneg _)
  let C_tail : ℝ := (C_Z ^ α / sqrt 2) * (π / 16 + (C₀ / 2) * (1 + 1 / (1 / 2 - α)))
  have hC_tail_nn : 0 ≤ C_tail := by have : 0 ≤ C_Z ^ α := rpow_nonneg hCZ_lt.le _; positivity
  let c₀ : ℝ := sin (π / 32) / (2 * sqrt (2 * C_Z))
  have hsin_pos : 0 < sin (π / 32) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨M₀, C_head + C_tail, add_nonneg hC_head_nn hC_tail_nn, c₀ / 4, by positivity,
    le_max_left _ _, fun M hM ↦ ?_⟩
  have hM16 : 16 ≤ M := (le_max_left 16 (4 * m₀)).trans hM
  have hMm₀ : 4 * m₀ ≤ M := (le_max_right 16 (4 * m₀)).trans hM
  have hm₀_le : m₀ ≤ M / 4 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let x : ℝ := 1 - 1 / (4 * (M : ℝ))
  let w : ℕ → ℝ := fun m ↦
    (1 - (m : ℝ) / ((M : ℝ) + 1)) * ((besselJZero m) ^ α / sqrt (besselJZero (2 * m)))
  let f : ℕ → ℝ := fun m ↦ w m * cos (besselJZero (2 * m) * x - π / 4)
  have hw_nn : ∀ m ∈ Finset.Icc 1 M, 0 ≤ w m := fun m hm ↦
    mul_nonneg (fejer_weight_bounds (Finset.mem_Icc.mp hm).2).1
      (div_nonneg (rpow_nonneg (besselJZero_pos (Finset.mem_Icc.mp hm).1).le _) (sqrt_nonneg _))
  have hw_le : ∀ m ∈ Finset.Icc 1 M,
      w m ≤ (C_Z ^ α / sqrt 2) * (m : ℝ) ^ (α - 1 / 2 : ℝ) := fun m hm ↦ by
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hnum : (besselJZero m) ^ α ≤ C_Z ^ α * (m : ℝ) ^ α := by
      rw [← mul_rpow hCZ_lt.le hm_pos.le]
      exact rpow_le_rpow (besselJZero_pos hm1).le (hZ m hm1) hα0
    have hden : sqrt 2 * (m : ℝ) ^ (1 / 2 : ℝ) ≤ sqrt (besselJZero (2 * m)) := by
      rw [← sqrt_eq_rpow, ← sqrt_mul zero_le_two]; refine sqrt_le_sqrt ?_
      have h2m := natCast_lt_besselJZero (by omega : 1 ≤ 2 * m); push_cast at h2m; exact h2m.le
    have hdiv : (besselJZero m) ^ α / sqrt (besselJZero (2 * m)) ≤
        (C_Z ^ α * (m : ℝ) ^ α) / (sqrt 2 * (m : ℝ) ^ (1 / 2 : ℝ)) :=
      div_le_div₀ (mul_nonneg (rpow_nonneg hCZ_lt.le _) (rpow_nonneg hm_pos.le _))
        hnum (by positivity) hden
    calc w m ≤ 1 * ((besselJZero m) ^ α / sqrt (besselJZero (2 * m))) :=
          mul_le_mul_of_nonneg_right (fejer_weight_bounds hmM).2
            (div_nonneg (rpow_nonneg (besselJZero_pos hm1).le _) (sqrt_nonneg _))
      _ ≤ (C_Z ^ α * (m : ℝ) ^ α) / (sqrt 2 * (m : ℝ) ^ (1 / 2 : ℝ)) := by
          simpa [one_mul] using hdiv
      _ = (C_Z ^ α / sqrt 2) * (m : ℝ) ^ (α - 1 / 2 : ℝ) := by
          rw [show C_Z ^ α * (m : ℝ) ^ α / (sqrt 2 * (m : ℝ) ^ (1 / 2 : ℝ)) =
            (C_Z ^ α / sqrt 2) * ((m : ℝ) ^ α / (m : ℝ) ^ (1 / 2 : ℝ)) by ring, ← rpow_sub hm_pos]
  have hw_ge_block : ∀ m ∈ Finset.Icc (M / 4) (M / 2),
      1 / (2 * sqrt (2 * C_Z)) * (M : ℝ) ^ (α - 1 / 2 : ℝ) ≤ w m := fun m hm ↦ by
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hmM : (m : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast ((Finset.mem_Icc.mp hm).2.trans (Nat.div_le_self M 2))
    have hw1 : (1 / 2 : ℝ) ≤ 1 - (m : ℝ) / ((M : ℝ) + 1) := by
      have : 2 * (m : ℝ) ≤ (M : ℝ) + 1 := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hm).2; omega : 2 * m ≤ M + 1)
      have : (m : ℝ) / ((M : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hnum : (m : ℝ) ^ α ≤ (besselJZero m) ^ α :=
      rpow_le_rpow hm_pos.le (natCast_lt_besselJZero hm1).le hα0
    have hden : sqrt (besselJZero (2 * m)) ≤ sqrt (2 * C_Z) * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← sqrt_eq_rpow, ← sqrt_mul (by positivity)]; refine sqrt_le_sqrt ?_
      have h2m := hZ (2 * m) (by omega); push_cast at h2m; linarith
    have hdiv : (m : ℝ) ^ α / (sqrt (2 * C_Z) * (m : ℝ) ^ (1 / 2 : ℝ)) ≤
        (besselJZero m) ^ α / sqrt (besselJZero (2 * m)) :=
      div_le_div₀ (rpow_nonneg (besselJZero_pos hm1).le _) hnum
        (sqrt_pos.mpr (besselJZero_pos (by omega))) hden
    calc 1 / (2 * sqrt (2 * C_Z)) * (M : ℝ) ^ (α - 1 / 2 : ℝ)
        ≤ 1 / (2 * sqrt (2 * C_Z)) * (m : ℝ) ^ (α - 1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos hm_pos hmM (by linarith)) (by positivity)
      _ = (1 / 2 : ℝ) * ((m : ℝ) ^ α / (sqrt (2 * C_Z) * (m : ℝ) ^ (1 / 2 : ℝ))) := by
          rw [show (1 / 2 : ℝ) * ((m : ℝ) ^ α / (sqrt (2 * C_Z) * (m : ℝ) ^ (1 / 2 : ℝ))) =
            1 / (2 * sqrt (2 * C_Z)) * ((m : ℝ) ^ α / (m : ℝ) ^ (1 / 2 : ℝ)) by ring,
            ← rpow_sub hm_pos]
      _ ≤ w m := mul_le_mul hw1 hdiv
          (div_nonneg (rpow_nonneg hm_pos.le _) (by positivity)) (by linarith)
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 (m₀ - 1) ∪ Finset.Icc m₀ M := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (m₀ - 1)) (Finset.Icc m₀ M) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hhead_le : ∑ m ∈ Finset.Icc 1 (m₀ - 1), f m ≤ C_head := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := by have := (Finset.mem_Icc.mp hm).2; omega
    have hw1 : w m ≤ (besselJZero m) ^ α / sqrt (besselJZero (2 * m)) :=
      mul_le_of_le_one_left (div_nonneg (rpow_nonneg (besselJZero_pos hm1).le _) (sqrt_nonneg _))
        (fejer_weight_bounds hmM).2
    exact (mul_le_of_le_one_right
      (hw_nn m (Finset.mem_Icc.mpr ⟨hm1, hmM⟩)) (cos_le_one _)).trans hw1
  let err : ℕ → ℝ := fun m ↦ w m * (π / (16 * (M : ℝ)) + C₀ / (2 * (m : ℝ)))
  let neg : ℕ → ℝ := fun m ↦
    if m ∈ Finset.Icc (M / 4) (M / 2) then c₀ * (M : ℝ) ^ (α - 1 / 2 : ℝ) else 0
  have htail_point : ∀ m ∈ Finset.Icc m₀ M, f m ≤ err m - neg m := fun m hm ↦ by
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    have hmM : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hm₀.trans hm_lo, hm_hi⟩
    have herr_nn : 0 ≤ err m :=
      mul_nonneg (hw_nn m hmM) (add_nonneg (by positivity) (div_nonneg hC₀_lt.le (by positivity)))
    dsimp only [neg]
    split_ifs with hblk
    · have hcos_blk := cos_even_zero_block_upper hC₀ hm₀ hm₀_bd hM16 hm₀_le
        (Finset.mem_Icc.mp hblk).1 (Finset.mem_Icc.mp hblk).2
      have hmul := mul_le_mul (by linarith : sin (π / 32) ≤ -cos (besselJZero (2 * m) * x - π / 4))
        (hw_ge_block m hblk) (mul_nonneg (by positivity) (rpow_nonneg hM_pos.le _)) (by linarith)
      have hf_eq : f m = -((-cos (besselJZero (2 * m) * x - π / 4)) * w m) := by
        dsimp only [f]; ring
      have hc₀_eq : c₀ * (M : ℝ) ^ (α - 1 / 2 : ℝ) =
          sin (π / 32) * (1 / (2 * sqrt (2 * C_Z)) * (M : ℝ) ^ (α - 1 / 2 : ℝ)) := by
        dsimp only [c₀]; ring
      linarith
    · linarith [mul_le_mul_of_nonneg_left
        (cos_even_zero_upper hC₀ hm₀ hm₀_bd8 (by omega) hm_lo hm_hi) (hw_nn m hmM)]
  have herr_sum : ∑ m ∈ Finset.Icc m₀ M, err m ≤ C_tail := by
    have hpt : ∀ m ∈ Finset.Icc m₀ M, err m ≤ (C_Z ^ α / sqrt 2) *
        (π / (16 * (M : ℝ)) + (C₀ / 2) * (m : ℝ) ^ (α - 3 / 2 : ℝ)) := fun m hm ↦ by
      have hm1 : 1 ≤ m := hm₀.trans (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hmr_le1 : (m : ℝ) ^ (α - 1 / 2 : ℝ) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by linarith)
      have hpow_m : (m : ℝ) ^ (α - 1 / 2 : ℝ) * (1 / (2 * (m : ℝ))) =
          (1 / 2 : ℝ) * (m : ℝ) ^ (α - 3 / 2 : ℝ) := by
        rw [show (1 / (2 * (m : ℝ))) = (1 / 2 : ℝ) * (m : ℝ) ^ (-1 : ℝ) by
          rw [rpow_neg_one]; ring, mul_left_comm, ← rpow_add hm_pos]; congr 2; ring
      have hwm := hw_le m (Finset.mem_Icc.mpr ⟨hm1, (Finset.mem_Icc.mp hm).2⟩)
      dsimp only [err]
      calc w m * (π / (16 * (M : ℝ)) + C₀ / (2 * (m : ℝ)))
          ≤ ((C_Z ^ α / sqrt 2) * (m : ℝ) ^ (α - 1 / 2 : ℝ)) *
              (π / (16 * (M : ℝ)) + C₀ / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hwm (by positivity)
        _ = (C_Z ^ α / sqrt 2) * ((π / (16 * (M : ℝ))) * (m : ℝ) ^ (α - 1 / 2 : ℝ) +
              (C₀ / 2) * (m : ℝ) ^ (α - 3 / 2 : ℝ)) := by
            rw [mul_add, mul_assoc (C_Z ^ α / sqrt 2), mul_comm ((m : ℝ) ^ (α - 1 / 2 : ℝ))
              (π / (16 * (M : ℝ))), mul_assoc (C_Z ^ α / sqrt 2),
              show (m : ℝ) ^ (α - 1 / 2 : ℝ) * (C₀ / (2 * (m : ℝ))) =
                C₀ * ((m : ℝ) ^ (α - 1 / 2 : ℝ) * (1 / (2 * (m : ℝ)))) by ring, hpow_m]; ring
        _ ≤ (C_Z ^ α / sqrt 2) * (π / (16 * (M : ℝ)) + (C₀ / 2) * (m : ℝ) ^ (α - 3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_of_le_one_right (by positivity) hmr_le1) le_rfl) (by positivity)
    calc ∑ m ∈ Finset.Icc m₀ M, err m
        ≤ ∑ m ∈ Finset.Icc m₀ M, (C_Z ^ α / sqrt 2) *
            (π / (16 * (M : ℝ)) + (C₀ / 2) * (m : ℝ) ^ (α - 3 / 2 : ℝ)) := Finset.sum_le_sum hpt
      _ = (C_Z ^ α / sqrt 2) * ((∑ _ ∈ Finset.Icc m₀ M, π / (16 * (M : ℝ))) +
            (C₀ / 2) * ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (α - 3 / 2 : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ C_tail := by
          have hcard : ((Finset.Icc m₀ M).card : ℝ) ≤ (M : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : M + 1 - m₀ ≤ M)
          have hconst_sum : ∑ _ ∈ Finset.Icc m₀ M, π / (16 * (M : ℝ)) ≤ π / 16 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
              (by field_simp [hM_pos.ne'])
          have hrpow_sum : ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (α - 3 / 2 : ℝ) ≤
              1 + 1 / (1 / 2 - α) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_Icc.mpr
              ⟨hm₀.trans (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩) fun _ _ _ ↦
                rpow_nonneg (Nat.cast_nonneg _) _).trans
              (sum_rpow_sub_three_halves_le (M := M) hα1 (by omega))
          exact mul_le_mul_of_nonneg_left (add_le_add hconst_sum
            (mul_le_mul_of_nonneg_left hrpow_sum (by positivity))) (by positivity)
  have hneg_sum : (c₀ / 4) * (M : ℝ) ^ (α + 1 / 2 : ℝ) ≤ ∑ m ∈ Finset.Icc m₀ M, neg m := by
    have hsub : Finset.Icc (M / 4) (M / 2) ⊆ Finset.Icc m₀ M := fun m hm ↦ Finset.mem_Icc.mpr
      ⟨hm₀_le.trans (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (Nat.div_le_self M 2)⟩
    have hsum_neg : ∑ m ∈ Finset.Icc m₀ M, neg m =
        ((Finset.Icc (M / 4) (M / 2)).card : ℝ) * (c₀ * (M : ℝ) ^ (α - 1 / 2 : ℝ)) := by
      dsimp only [neg]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul]
    have hcard : (M : ℝ) / 4 ≤ ((Finset.Icc (M / 4) (M / 2)).card : ℝ) := by
      rw [Nat.card_Icc]; have : (M : ℝ) ≤ 4 * ((M / 2 + 1 - M / 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M ≤ 4 * (M / 2 + 1 - M / 4))
      linarith
    have hpow_M : (M : ℝ) * (M : ℝ) ^ (α - 1 / 2 : ℝ) = (M : ℝ) ^ (α + 1 / 2 : ℝ) := by
      nth_rw 1 [← rpow_one (M : ℝ)]; rw [← rpow_add hM_pos]; congr 1; ring
    rw [hsum_neg, show (c₀ / 4) * (M : ℝ) ^ (α + 1 / 2 : ℝ) =
        ((M : ℝ) / 4) * (c₀ * (M : ℝ) ^ (α - 1 / 2 : ℝ)) by rw [← hpow_M]; ring]
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hc₀_pos.le (rpow_nonneg hM_pos.le _))
  have htail_le : ∑ m ∈ Finset.Icc m₀ M, f m ≤ C_tail - (c₀ / 4) * (M : ℝ) ^ (α + 1 / 2 : ℝ) := by
    have h1 := Finset.sum_le_sum htail_point; rw [Finset.sum_sub_distrib] at h1; linarith
  rw [hsplit, Finset.sum_union hdisj]; linarith

/-- Refutation of the uniform pointwise lower-bound claim for `besselFejerKernelEven` (`wdthm.tex`
line 115, `KMbounds.tex` lines 203--229): for every `0 ≤ α < 1 / 2`, no constant `C` bounds
`x ^ (α + 1) * besselFejerKernelEven α M x` below uniformly over `1 ≤ M` and `x ∈ [0, 1]`. -/
theorem not_exists_le_rpow_mul_besselFejerKernelEven {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ¬ ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      -C ≤ x ^ (α + 1) * besselFejerKernelEven α M x := by
  rintro ⟨C, hC⟩
  obtain ⟨C_rem, _, hrem_bd⟩ := abs_kernelEven_rem_sum_le hα0 hα1
  obtain ⟨M₀, C_cos, hCcos_nn, c_neg, _, _, hcos_bd⟩ := kernelEven_cos_sum_upper hα0 hα1
  let c_eff : ℝ := sqrt (2 / π) * (1 / 2 : ℝ) ^ (α + 1 / 2 : ℝ) * c_neg
  have hc_eff_pos : 0 < c_eff := by positivity
  have hlim : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (α + 1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α + 1 / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM_gt, hM_ge⟩ :=
    ((hlim.eventually (eventually_gt_atTop ((sqrt (2 / π) * C_cos + C_rem + C + 1) / c_eff))).and
      (eventually_ge_atTop M₀)).exists
  have hM1 : 1 ≤ M := by omega
  let x : ℝ := 1 - 1 / (4 * (M : ℝ))
  have hx := unit_sub_quarter_mem hM1
  have hx_pos : 0 < x := by linarith [hx.1]
  have hsplit : x ^ (α + 1) * besselFejerKernelEven α M x =
      sqrt (2 / π) * x ^ (α + 1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 M,
        (1 - (m : ℝ) / ((M : ℝ) + 1)) * ((besselJZero m) ^ α / sqrt (besselJZero (2 * m))) *
          cos (besselJZero (2 * m) * x - π / 4)) +
      ∑ m ∈ Finset.Icc 1 M, (1 - (m : ℝ) / ((M : ℝ) + 1)) * x ^ (α + 1) *
        (besselJZero m) ^ α * besselJRemainder0 (besselJZero (2 * m) * x) := by
    rw [besselFejerKernelEven_of_pos α hM1, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hj_pos : 0 < besselJZero (2 * m) :=
      besselJZero_pos (by have := (Finset.mem_Icc.mp hm).1; omega)
    have hx_rpow : x ^ (α + 1) / sqrt x = x ^ (α + 1 / 2 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_sub hx_pos]; congr 1; ring
    rw [besselJ_zero_eq_cos_add_remainder, sqrt_mul hj_pos.le, ← hx_rpow]
    field_simp [(sqrt_pos.mpr hj_pos).ne', (sqrt_pos.mpr hx_pos).ne']
  have h1 := mul_le_mul_of_nonneg_left (hcos_bd M hM_ge)
    (by positivity : 0 ≤ sqrt (2 / π) * x ^ (α + 1 / 2 : ℝ))
  have h2 : sqrt (2 / π) * x ^ (α + 1 / 2 : ℝ) * C_cos ≤ sqrt (2 / π) * C_cos := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hCcos_nn (rpow_le_one hx_pos.le hx.2 (by linarith))) (sqrt_nonneg _)
  have h3 : c_eff * (M : ℝ) ^ (α + 1 / 2 : ℝ) ≤
      sqrt (2 / π) * x ^ (α + 1 / 2 : ℝ) * (c_neg * (M : ℝ) ^ (α + 1 / 2 : ℝ)) := by
    dsimp only [c_eff]
    nlinarith [mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by norm_num) hx.1 (by linarith) : (1 / 2 : ℝ) ^ (α + 1 / 2 : ℝ) ≤ _)
        (sqrt_nonneg (2 / π)), show 0 ≤ c_neg * (M : ℝ) ^ (α + 1 / 2 : ℝ) by positivity]
  have hrem := (abs_le.mp (hrem_bd M hM1)).2
  have hmul : sqrt (2 / π) * C_cos + C_rem + C + 1 < c_eff * (M : ℝ) ^ (α + 1 / 2 : ℝ) :=
    (div_lt_iff₀' hc_eff_pos).mp hM_gt
  have hsub :=
    mul_sub (sqrt (2 / π) * x ^ (α + 1 / 2 : ℝ)) C_cos (c_neg * (M : ℝ) ^ (α + 1 / 2 : ℝ))
  linarith [hC M hM1 x ⟨hx_pos.le, hx.2⟩]

end Papers.arxiv_2410_17681

end
