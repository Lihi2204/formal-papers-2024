module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter,
   "Diagonal poset Ramsey numbers", arXiv:2402.13423v1, https://arxiv.org/abs/2402.13423, DOI:
   https://doi.org/10.1016/j.disc.2025.114858. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2402_13423.DiamondsAndForks
public import Papers.arxiv_2402_13423.WeakCubeUpperBound

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Appendix Asymptotic Constant, $N^*(n) = (d + o(1)) \log_2 n$, and
$R(V_n, V_n) = (d + o(1)) \log_2 n$

Formalization of the Appendix and the asymptotic part of Theorem 4 of
*Diagonal poset Ramsey numbers* (`arXiv:2402.13423v1`) by Maria Axenovich and Christian Winter
under standard Lean axioms:

1. **Unique binary-entropy fixed point $c \in (0, 1)$ and asymptotic constant $d = 1 / (1 - c)$**:
   `existsUnique_binEntropyBase2_eq_one_sub`, `binEntropyBase2_eq_logb_rpow`,
   `existsUnique_logb_rpow_eq_one_sub`, `forkEntropyConst` ($0.22 < c < 0.23$), and
   `forkAsymptoticConst` ($1.28 < d < 1.30$).
2. **Uniform log-binomial entropy sandwich**:
   `abs_logb_two_choose_sub_mul_binEntropyBase2_le` derived directly from Robbins's factorial
   remainder bounds (`Real.robbinsRem`).
3. **Asymptotic thresholds and fork Ramsey asymptotic**: `q`, `q'`,
   `eventually_one_div_sixteen_le_qprime` ($q'(n) \ge 1 / 16$ eventually),
   `choose_forkBeta_succ_le_sixteen_mul`, `eventually_q_le_forkEntropyConst_add`,
   `eventually_forkEntropyConst_sub_le_qprime`, `forkThreshold_isEquivalent`
   ($N^*(n) \sim d \log_2 n$), `posetRamsey2_coFanPoset_isEquivalent`
   ($R(V_n, V_n) \sim d \log_2 n$), and `posetRamseyDiag_coFanPoset_isEquivalent`
   ($R_2(V_n) \sim d \log_2 n$).

## Main declarations

* `Papers.«arxiv-2402.13423».existsUnique_binEntropyBase2_eq_one_sub`,
  `Papers.«arxiv-2402.13423».binEntropyBase2_eq_logb_rpow`,
  `Papers.«arxiv-2402.13423».existsUnique_logb_rpow_eq_one_sub`,
  `Papers.«arxiv-2402.13423».forkEntropyConst`,
  `Papers.«arxiv-2402.13423».forkEntropyConst_spec`,
  `Papers.«arxiv-2402.13423».forkEntropyConst_bounds`,
  `Papers.«arxiv-2402.13423».forkAsymptoticConst`,
  `Papers.«arxiv-2402.13423».forkAsymptoticConst_bounds`.
* `Papers.«arxiv-2402.13423».abs_logb_two_choose_sub_mul_binEntropyBase2_le`.
* `Papers.«arxiv-2402.13423».q`, `Papers.«arxiv-2402.13423».q'`,
  `Papers.«arxiv-2402.13423».eventually_one_div_sixteen_le_qprime`,
  `Papers.«arxiv-2402.13423».choose_forkBeta_succ_le_sixteen_mul`,
  `Papers.«arxiv-2402.13423».eventually_q_le_forkEntropyConst_add`,
  `Papers.«arxiv-2402.13423».eventually_forkEntropyConst_sub_le_qprime`,
  `Papers.«arxiv-2402.13423».forkThreshold_isEquivalent`,
  `Papers.«arxiv-2402.13423».posetRamsey2_coFanPoset_isEquivalent`,
  `Papers.«arxiv-2402.13423».posetRamseyDiag_coFanPoset_isEquivalent`,
  `Papers.«arxiv-2402.13423».counterexample_appendix_reversed_entropy_implications`.

## Source correspondence

Corresponds to `Ramsey_Qn_Qn-preprint.tex` (`arXiv:2402.13423v1`):
* Theorem 4 (lines 256–257) and Appendix (lines 944–1005).

## Formalization notes

* **Appendix, lines 982 and 999 (reversed entropy inversion directions)**: line 982 deduces
  $q \le (1 + o(1)) c$ from $1 - q \le (1 + o(1)) H(q)$, whereas on $[0, 1 / 2]$ the inequality
  $1 - x \le H(x)$ implies $x \ge c$ (counterexample at $x = 1 / 3$ in
  `counterexample_appendix_reversed_entropy_implications`); symmetrically, line 999 deduces
  $q' \ge (1 + o(1)) c$ from $1 - q' \ge (1 + o(1)) H(q')$, whereas $1 - x \ge H(x)$ on $[0, 1 / 2]$
  implies $x \le c$ (counterexample at $x = 1 / 8$). Both bounds $q \le c + o(1)$ and
  $q' \ge c - o(1)$ remain true and are proved cleanly from the defining inequalities for
  `forkBeta`,
  `choose_forkBeta_succ_le_sixteen_mul`, and strict monotonicity of `binEntropyBase2` on
  `[0, 1 / 2]`.
-/

public section

namespace Papers.arxiv_2402_13423

open Order Filter Asymptotics
open scoped Topology

/-! ### 1. Unique Binary-Entropy Fixed Point $c \in (0, 1)$ and Constant $d = 1 / (1 - c)$ -/

section EntropyFixedPoint

private lemma binEntropyBase2_22_div_100_lt :
    binEntropyBase2 (22 / 100) < 1 - 22 / 100 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := (1 / 100 : ℝ)) (by norm_num) 2
  have h2 := Real.abs_log_sub_add_sum_range_le (x := (22 / 100 : ℝ)) (by norm_num) 4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] at h1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 22 / 100)] at h2
  have hlog99 := (abs_le.mp h1).1
  have hlog78 := (abs_le.mp h2).1
  norm_num [Finset.sum_range_succ] at hlog99 hlog78
  have h22_eq : Real.log (22 / 100 : ℝ) = Real.log 2 + Real.log (99 / 100) - 2 * Real.log 3 := by
    rw [show (22 / 100 : ℝ) = 2 * (99 / 100) / ((3 : ℝ) ^ (2 : ℕ)) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    ring
  have hl2 := Real.log_two_gt_d9
  have hl3 := Real.log_three_lt_d9
  norm_num at hl2 hl3
  rw [binEntropyBase2_def, div_lt_iff₀ (Real.log_pos (by norm_num)),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [show (1 - 22 / 100 : ℝ) = 78 / 100 by norm_num, h22_eq]
  linarith

private lemma lt_binEntropyBase2_23_div_100 :
    1 - 23 / 100 < binEntropyBase2 (23 / 100) := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := (1 / 24 : ℝ)) (by norm_num) 2
  have h2 := Real.abs_log_sub_add_sum_range_le (x := (23 / 100 : ℝ)) (by norm_num) 4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)] at h1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 23 / 100)] at h2
  have hlog23_24 := (abs_le.mp h1).2
  have hlog77 := (abs_le.mp h2).2
  norm_num [Finset.sum_range_succ] at hlog23_24 hlog77
  have h23_eq : Real.log (23 / 100 : ℝ) =
      Real.log (23 / 24) + Real.log 2 + Real.log 3 - 2 * Real.log 5 := by
    rw [show (23 / 100 : ℝ) = (23 / 24) * (2 * 3) / ((5 : ℝ) ^ (2 : ℕ)) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  have hl2 := Real.log_two_lt_d9
  have hl3 := Real.log_three_lt_d9
  have hl5 := Real.log_five_gt_d9
  norm_num at hl2 hl3 hl5
  rw [binEntropyBase2_def, lt_div_iff₀ (Real.log_pos (by norm_num)),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [show (1 - 23 / 100 : ℝ) = 77 / 100 by norm_num, h23_eq]
  linarith

private lemma strictMonoOn_binEntropyBase2_sub_one_sub :
    StrictMonoOn (fun x : ℝ ↦ binEntropyBase2 x - (1 - x)) (Set.Icc 0 (1 / 2)) :=
  fun _ ha _ hb hab ↦ sub_lt_sub (strictMonoOn_binEntropyBase2 ha hb hab) (sub_lt_sub_left hab 1)

private lemma one_sub_lt_binEntropyBase2_of_half_le {x : ℝ} (hx_ge : 1 / 2 ≤ x) (hx1 : x < 1) :
    1 - x < binEntropyBase2 x := by
  let u : ℝ := 1 - x
  have hu0 : 0 < u := sub_pos.mpr hx1
  have hlog_u : Real.logb 2 u ≤ -1 := by
    have hle :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) hu0 (by dsimp [u]; linarith : u ≤ 1 / 2)
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hle
    exact hle
  have hlog_1u : Real.logb 2 (1 - u) < 0 :=
    Real.logb_neg (by norm_num) (by linarith) (by linarith)
  have ht1 : u ≤ -(u * Real.logb 2 u) := by
    have := mul_le_mul_of_nonneg_left hlog_u hu0.le; linarith
  have ht2 : 0 < -((1 - u) * Real.logb 2 (1 - u)) := by
    have := mul_neg_of_pos_of_neg (by linarith : 0 < 1 - u) hlog_1u; linarith
  rw [← binEntropyBase2_one_sub x]
  change 1 - x < binEntropyBase2 u
  rw [binEntropyBase2_eq_neg_logb]
  dsimp [u] at ht1 ht2 ⊢; linarith

/-- There exists a unique `c ∈ (0, 1)` solving `binEntropyBase2 c = 1 - c`. -/
theorem existsUnique_binEntropyBase2_eq_one_sub :
    ∃! c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧ binEntropyBase2 c = 1 - c := by
  let f : ℝ → ℝ := fun x ↦ binEntropyBase2 x - (1 - x)
  have hf_cont : Continuous f :=
    continuous_binEntropyBase2.sub (continuous_const.sub continuous_id)
  obtain ⟨c, hc_sub, hfc⟩ :=
    intermediate_value_Icc (by norm_num : (22 / 100 : ℝ) ≤ 23 / 100) hf_cont.continuousOn
      ⟨(sub_neg.mpr binEntropyBase2_22_div_100_lt).le,
        (sub_pos.mpr lt_binEntropyBase2_23_div_100).le⟩
  have hc_eq : binEntropyBase2 c = 1 - c := sub_eq_zero.mp hfc
  have hc_half : c ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hc_sub.1], by linarith [hc_sub.2]⟩
  refine ⟨c, ⟨⟨by linarith [hc_sub.1], by linarith [hc_sub.2]⟩, hc_eq⟩, ?_⟩
  rintro y ⟨hy_Ioo, hy_eq⟩
  by_cases hy_half : 1 / 2 ≤ y
  · exact absurd hy_eq (one_sub_lt_binEntropyBase2_of_half_le hy_half hy_Ioo.2).ne'
  · have hy_Icc : y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hy_Ioo.1.le, le_of_not_ge hy_half⟩
    exact strictMonoOn_binEntropyBase2_sub_one_sub.injOn hy_Icc hc_half
      (by simp [hy_eq, hc_eq])

/-- Exponential-power identity for the binary entropy on `(0, 1)`:
`binEntropyBase2 c = logb 2 (c ^ (-c) * (1 - c) ^ (c - 1))`. -/
theorem binEntropyBase2_eq_logb_rpow {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    binEntropyBase2 c = Real.logb 2 (c ^ (-c) * (1 - c) ^ (c - 1)) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  rw [Real.logb_mul (Real.rpow_pos_of_pos hc0 _).ne' (Real.rpow_pos_of_pos h1c _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hc0, Real.logb_rpow_eq_mul_logb_of_pos h1c,
    binEntropyBase2_eq_neg_logb]
  ring

/-- Unique `c ∈ (0, 1)` solving `logb 2 (c ^ (-c) * (1 - c) ^ (c - 1)) = 1 - c`. -/
theorem existsUnique_logb_rpow_eq_one_sub :
    ∃! c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧
      Real.logb 2 (c ^ (-c) * (1 - c) ^ (c - 1)) = 1 - c := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_binEntropyBase2_eq_one_sub
  refine ⟨c, ⟨hc.1, (binEntropyBase2_eq_logb_rpow hc.1.1 hc.1.2).symm.trans hc.2⟩, ?_⟩
  intro y hy
  exact huniq y ⟨hy.1, (binEntropyBase2_eq_logb_rpow hy.1.1 hy.1.2).trans hy.2⟩

/-- The unique root `c ∈ (0, 1)` of `binEntropyBase2 c = 1 - c` (`c ≈ 0.2271`). -/
noncomputable def forkEntropyConst : ℝ := existsUnique_binEntropyBase2_eq_one_sub.choose

/-- Characterization of `forkEntropyConst` as a solution in `(0, 1)` to
`binEntropyBase2 c = 1 - c`. -/
theorem forkEntropyConst_spec :
    forkEntropyConst ∈ Set.Ioo (0 : ℝ) 1 ∧
      binEntropyBase2 forkEntropyConst = 1 - forkEntropyConst :=
  existsUnique_binEntropyBase2_eq_one_sub.choose_spec.1

/-- Numerical bounds `0.22 < forkEntropyConst < 0.23`. -/
theorem forkEntropyConst_bounds :
    (22 / 100 : ℝ) < forkEntropyConst ∧ forkEntropyConst < 23 / 100 := by
  have hc := forkEntropyConst_spec
  have hc_Icc : forkEntropyConst ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    refine ⟨hc.1.1.le, ?_⟩
    by_contra h
    exact absurd hc.2
      (one_sub_lt_binEntropyBase2_of_half_le (le_of_not_ge (by linarith)) hc.1.2).ne'
  have hval : binEntropyBase2 forkEntropyConst - (1 - forkEntropyConst) = 0 :=
    sub_eq_zero.mpr hc.2
  exact ⟨(strictMonoOn_binEntropyBase2_sub_one_sub.lt_iff_lt
      (by norm_num : (22 / 100 : ℝ) ∈ Set.Icc 0 (1 / 2)) hc_Icc).mp
      (by linarith [binEntropyBase2_22_div_100_lt]),
    (strictMonoOn_binEntropyBase2_sub_one_sub.lt_iff_lt hc_Icc
      (by norm_num : (23 / 100 : ℝ) ∈ Set.Icc 0 (1 / 2))).mp
      (by linarith [lt_binEntropyBase2_23_div_100])⟩

/-- The asymptotic constant `d = 1 / (1 - forkEntropyConst)` (`d ≈ 1.29`). -/
@[expose] noncomputable def forkAsymptoticConst : ℝ := 1 / (1 - forkEntropyConst)

theorem forkAsymptoticConst_def : forkAsymptoticConst = 1 / (1 - forkEntropyConst) := rfl

theorem forkAsymptoticConst_pos : 0 < forkAsymptoticConst := by
  have := forkEntropyConst_spec.1.2
  rw [forkAsymptoticConst_def]
  positivity

/-- Numerical bounds `1.28 < forkAsymptoticConst < 1.30`. -/
theorem forkAsymptoticConst_bounds :
    (128 / 100 : ℝ) < forkAsymptoticConst ∧ forkAsymptoticConst < 130 / 100 := by
  obtain ⟨hc22, hc23⟩ := forkEntropyConst_bounds
  rw [forkAsymptoticConst_def]
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith),
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩

end EntropyFixedPoint

/-! ### 2. Uniform Log-Binomial Entropy Sandwich via Stirling–Binet -/

section UniformBinomialEntropy

/-- Uniform non-asymptotic Stirling–entropy bound (`\eqref{eq:Hq}`): for all `1 ≤ N` and `k ≤ N`,
`|\log_2 \binom{N}{k} - N H(k / N)| \le \log_2 N + 4`. -/
theorem abs_logb_two_choose_sub_mul_binEntropyBase2_le {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    |Real.logb 2 (N.choose k : ℝ) - (N : ℝ) * binEntropyBase2 ((k : ℝ) / (N : ℝ))| ≤
      Real.logb 2 (N : ℝ) + 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [binEntropyBase2_zero]; linarith
  rcases eq_or_lt_of_le hk with rfl | hkN
  · simp [div_self hN_pos.ne', binEntropyBase2_one]; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hNk_ge : 1 ≤ N - k := by omega
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast hNk_ge
  have hch_pos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hfac_rel : (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
      (N.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hlog_ch : Real.log (N.choose k : ℝ) =
      Real.log (N.factorial : ℝ) - Real.log (k.factorial : ℝ) -
        Real.log ((N - k).factorial : ℝ) := by
    have hlog := congrArg Real.log hfac_rel
    rw [Real.log_mul (mul_pos hch_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
        (Nat.cast_pos.mpr (Nat.factorial_pos (N - k))).ne',
      Real.log_mul hch_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'] at hlog
    linarith
  have hN_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have hbin : (N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ)) =
      (N : ℝ) * Real.log (N : ℝ) - (k : ℝ) * Real.log (k : ℝ) -
        ((N - k : ℕ) : ℝ) * Real.log ((N - k : ℕ) : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    have h1sub : (1 : ℝ) - (k : ℝ) / (N : ℝ) = ((N - k : ℕ) : ℝ) / (N : ℝ) := by
      rw [hN_cast]; field_simp [hN_pos.ne']
    rw [h1sub, Real.log_div hk_pos.ne' hN_pos.ne', Real.log_div hNk_pos.ne' hN_pos.ne', hN_cast]
    field_simp [hN_pos.ne']; ring
  have hdiff_nat : Real.log (N.choose k : ℝ) - (N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ)) =
      (Real.log (N : ℝ) - Real.log (k : ℝ) - Real.log ((N - k : ℕ) : ℝ) -
        Real.log (2 * Real.pi)) / 2 +
      (Real.robbinsRem N - Real.robbinsRem k - Real.robbinsRem (N - k)) := by
    rw [hlog_ch, hbin]
    linarith [Real.robbinsRem_def N, Real.robbinsRem_def k, Real.robbinsRem_def (N - k),
      Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hN_pos.ne',
      Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hk_pos.ne',
      Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hNk_pos.ne', hN_cast]
  have hlog_k_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk0)
  have hlog_Nk_nn : 0 ≤ Real.log ((N - k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hNk_ge)
  have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast hk)
  have hlog_Nk_le : Real.log ((N - k : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hNk_pos (by exact_mod_cast Nat.sub_le N k)
  have hlog_2pi_pos : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by linarith [Real.pi_gt_three])
  have hlog_2pi_lt : Real.log (2 * Real.pi) < 3 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity)
      (by linarith [Real.pi_lt_four] : 2 * Real.pi < (2 : ℝ) ^ (3 : ℕ))
  have hrem_bd : ∀ m : ℕ, 1 ≤ m → 0 < Real.robbinsRem m ∧ Real.robbinsRem m < 1 / 12 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact ⟨lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem hm),
      (Real.robbinsRem_lt_one_div_twelve_mul hm).trans_le
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))⟩
  obtain ⟨hrN0, hrN1⟩ := hrem_bd N hN
  obtain ⟨hrk0, hrk1⟩ := hrem_bd k hk0
  obtain ⟨hrNk0, hrNk1⟩ := hrem_bd (N - k) hNk_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have habs_nat :
      |Real.log (N.choose k : ℝ) - (N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))| ≤
        (Real.log (N : ℝ) + 3 * Real.log 2) / 2 + 1 / 6 := by
    rw [hdiff_nat]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrew : Real.logb 2 (N.choose k : ℝ) - (N : ℝ) * binEntropyBase2 ((k : ℝ) / (N : ℝ)) =
      (Real.log (N.choose k : ℝ) - (N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) /
        Real.log 2 := by
    rw [← Real.log_div_log, binEntropyBase2_def]; ring
  rw [hrew, abs_div, abs_of_pos hlog2_pos, div_le_iff₀ hlog2_pos]
  have hlog_rewrite : Real.log (N : ℝ) = Real.logb 2 (N : ℝ) * Real.log 2 := by
    rw [← Real.log_div_log, div_mul_cancel₀ _ hlog2_pos.ne']
  calc |Real.log (N.choose k : ℝ) - (N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))|
      ≤ (Real.log (N : ℝ) + 3 * Real.log 2) / 2 + 1 / 6 := habs_nat
    _ ≤ (Real.log (N : ℝ) + 3 * Real.log 2) / 2 + (1 / 3 : ℝ) * Real.log 2 := by linarith
    _ = ((1 / 2) * Real.logb 2 (N : ℝ) + (3 / 2 + 1 / 3)) * Real.log 2 := by
        rw [hlog_rewrite]; ring
    _ ≤ (Real.logb 2 (N : ℝ) + 4) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hlog2_pos.le

end UniformBinomialEntropy

/-! ### 3. Appendix Proof of $N^*(n) = (d + o(1)) \log_2 n$ -/

section ForkAsymptoticProof

private lemma logb_two_le_mul_add {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Real.logb 2 x ≤ ε * x + (-1 - Real.log (ε * Real.log 2)) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < ε * Real.log 2 := mul_pos hε hlog2
  have hle := Real.log_le_sub_one_of_pos (mul_pos hδ hx)
  rw [Real.log_mul hδ.ne' hx.ne'] at hle
  rw [← Real.log_div_log, div_le_iff₀ hlog2]
  have hdiv : (-1 - Real.log (ε * Real.log 2)) / Real.log 2 * Real.log 2 =
      -1 - Real.log (ε * Real.log 2) := div_mul_cancel₀ _ hlog2.ne'
  linarith

private lemma eventually_logb_two_nat_ge (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M ≤ Real.logb 2 (n : ℝ) :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    |>.eventually_ge_atTop M

private lemma logb_two_le_spernerNumber {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (spernerNumber n : ℝ) := by
  have h1 : n ≤ (spernerNumber n).choose (spernerNumber n / 2) := le_choose_spernerNumber n
  have h2 : (spernerNumber n).choose (spernerNumber n / 2) ≤ 2 ^ spernerNumber n := by
    rw [← Nat.sum_range_choose (spernerNumber n)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ 2)))
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hn : (0 : ℝ) < n)
    (by exact_mod_cast h1.trans h2 : (n : ℝ) ≤ (2 : ℝ) ^ spernerNumber n)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

/-- The lower fork ratio `q n = β(N*(n), n) / N*(n)`. -/
@[expose] noncomputable def q (n : ℕ) : ℝ :=
  (forkBeta (forkThreshold n) n : ℝ) / (forkThreshold n : ℝ)

lemma q_def (n : ℕ) : q n = (forkBeta (forkThreshold n) n : ℝ) / (forkThreshold n : ℝ) := rfl

/-- The upper fork ratio `q' n = β(N*(n) + 1, n) / (N*(n) + 1)`. -/
@[expose] noncomputable def q' (n : ℕ) : ℝ :=
  (forkBeta (forkThreshold n + 1) n : ℝ) / (forkThreshold n + 1 : ℝ)

lemma q'_def (n : ℕ) :
    q' n = (forkBeta (forkThreshold n + 1) n : ℝ) / (forkThreshold n + 1 : ℝ) := rfl

private lemma forkThreshold_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ forkThreshold n :=
  (spernerNumber_two ▸ spernerNumber_mono hn).trans (spernerNumber_le_forkThreshold hn)

private lemma forkThreshold_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (forkThreshold n : ℝ) := by
  exact_mod_cast (by have := forkThreshold_ge_two hn; omega : 1 ≤ forkThreshold n)

private lemma forkBeta_le_forkThreshold {n : ℕ} (hn : 2 ≤ n) :
    forkBeta (forkThreshold n) n ≤ forkThreshold n :=
  have hαN := spernerNumber_le_forkThreshold hn
  (forkBeta_le_spernerNumber_div_two hαN).trans ((Nat.div_le_self _ 2).trans hαN)

private lemma forkBeta_succ_le_forkThreshold_succ {n : ℕ} (hn : 2 ≤ n) :
    forkBeta (forkThreshold n + 1) n ≤ forkThreshold n + 1 :=
  have hαN1 := (spernerNumber_le_forkThreshold hn).trans (Nat.le_succ _)
  (forkBeta_le_spernerNumber_div_two hαN1).trans ((Nat.div_le_self _ 2).trans hαN1)

private lemma one_sub_q_mul_forkThreshold_lt {n : ℕ} (hn : 2 ≤ n) :
    (1 - q n) * (forkThreshold n : ℝ) < (spernerNumber n : ℝ) := by
  have hN_pos := forkThreshold_pos hn
  have hcast : (forkThreshold n : ℝ) - (forkBeta (forkThreshold n) n : ℝ) <
      (spernerNumber n : ℝ) := by
    rw [← Nat.cast_sub (forkBeta_le_forkThreshold hn)]
    exact_mod_cast forkThreshold_sub_forkBeta_lt hn
  rw [q_def]; field_simp [hN_pos.ne']; linarith

private lemma spernerNumber_le_one_sub_qprime_mul {n : ℕ} (hn : 2 ≤ n) :
    (spernerNumber n : ℝ) ≤ (1 - q' n) * ((forkThreshold n : ℝ) + 1) := by
  have hN1_pos : (0 : ℝ) < (forkThreshold n : ℝ) + 1 := by positivity
  have hcast : (spernerNumber n : ℝ) ≤
      ((forkThreshold n + 1 : ℕ) : ℝ) - (forkBeta (forkThreshold n + 1) n : ℝ) := by
    rw [← Nat.cast_sub (forkBeta_succ_le_forkThreshold_succ hn)]
    exact_mod_cast spernerNumber_le_sub_forkBeta_of_forkThreshold_lt hn (Nat.lt_succ_self _)
  push_cast at hcast; rw [q'_def]; field_simp [hN1_pos.ne']; linarith

private lemma logb_forkThreshold_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 ((forkThreshold n : ℝ) + 1) ≤ Real.logb 2 (forkThreshold n : ℝ) + 1 := by
  have hN_pos := forkThreshold_pos hn
  have h1 : (1 : ℝ) ≤ (forkThreshold n : ℝ) := by
    exact_mod_cast (by have := forkThreshold_ge_two hn; omega : 1 ≤ forkThreshold n)
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (by linarith : (forkThreshold n : ℝ) + 1 ≤ 2 * (forkThreshold n : ℝ))
  rw [Real.logb_mul (by norm_num) hN_pos.ne', Real.logb_self_eq_one (by norm_num)] at hle
  linarith

private lemma choose_le_choose_of_le_half {n j m : ℕ} (hjm : j ≤ m) (hm : m ≤ n / 2) :
    n.choose j ≤ n.choose m := by
  induction m with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma logb_two_sixteen_div_fifteen_lt : Real.logb 2 (16 / 15) < 962 / 10000 := by
  rw [← Real.log_div_log, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hlog16 : Real.log (16 / 15 : ℝ) ≤ 1 / 15 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)]
  linarith [Real.log_two_gt_d9]

private lemma eventually_spernerNumber_div_logb_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, |(spernerNumber n : ℝ) / Real.logb 2 (n : ℝ) - 1| < ε := by
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_logb_two_nat_ge 1).mono fun _ h ↦ by linarith)).mp spernerNumber_isEquivalent
  simpa [Pi.div_apply, Real.dist_eq] using (Metric.tendsto_nhds.mp hlim) ε hε

/-- Eventually `1 / 16 ≤ q' n` for sufficiently large `n`. -/
theorem eventually_one_div_sixteen_le_qprime :
    ∀ᶠ n in Filter.atTop, (1 / 16 : ℝ) ≤ q' n := by
  filter_upwards [eventually_spernerNumber_div_logb_dist_lt (ε := 1 / 20) (by norm_num),
    eventually_logb_two_nat_ge 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hrat hlog1 hn2
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hα : (spernerNumber n : ℝ) ≤ (21 / 20 : ℝ) * Real.logb 2 (n : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < Real.logb 2 (n : ℝ))).mp (by linarith [(abs_lt.mp hrat).2])
  set N := forkThreshold n
  set k := (N + 1) / 16
  have hαN : spernerNumber n ≤ N := spernerNumber_le_forkThreshold hn
  have hk_le : k ≤ N + 1 := Nat.div_le_self (N + 1) 16
  have hk_cast : (k : ℝ) ≤ ((N : ℝ) + 1) / 16 := by
    have : (16 : ℝ) * (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_le (N + 1) 16
    push_cast at this; linarith
  have hN1_le : (N : ℝ) + 1 ≤ (21 / 10 : ℝ) * Real.logb 2 (n : ℝ) := by
    have hcast : (N : ℝ) + 1 ≤ 2 * (spernerNumber n : ℝ) := by
      exact_mod_cast forkThreshold_lt_two_mul_spernerNumber hn
    linarith
  have hlog_ch := logb_two_choose_le hk_le
  push_cast at hlog_ch
  have hch_lt_n : (N + 1).choose k < n := by
    have hbd : 4 * (k : ℝ) + Real.logb 2 (16 / 15) * ((N : ℝ) + 1 - (k : ℝ)) ≤
        (35 / 100 : ℝ) * ((N : ℝ) + 1) := by
      nlinarith only
        [hk_cast, logb_two_sixteen_div_fifteen_lt, (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    exact_mod_cast (Real.logb_lt_logb_iff (b := 2) (by norm_num)
      (Nat.cast_pos.mpr (Nat.choose_pos hk_le)) (by positivity)).mp (by linarith :
        Real.logb 2 ((N + 1).choose k : ℝ) < Real.logb 2 (n : ℝ))
  set β' := forkBeta (N + 1) n
  have hβ'_le : β' ≤ (N + 1) / 2 :=
    (forkBeta_le_spernerNumber_div_two (hαN.trans (Nat.le_succ N))).trans
      (Nat.div_le_div_right (hαN.trans (Nat.le_succ N)))
  have hle_n : n ≤ (N + 1).choose β' := le_choose_forkBeta (hαN.trans (Nat.le_succ N))
  have hk_lt_β' : k < β' := by
    by_contra hnot
    have hch_le := choose_le_choose_of_le_half (n := N + 1) (le_of_not_gt hnot) (by omega)
    omega
  have h16 : (N : ℝ) + 1 ≤ 16 * (forkBeta (forkThreshold n + 1) n : ℝ) := by
    exact_mod_cast (by omega : N + 1 ≤ 16 * β')
  rw [q'_def]; exact (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by linarith)

private lemma choose_le_sixteen_mul_choose_pred {M b : ℕ}
    (hb1 : 1 ≤ b) (_hbM : b ≤ M) (h16 : M ≤ 16 * b) :
    M.choose b ≤ 16 * M.choose (b - 1) := by
  have hsucc := Nat.choose_succ_right_eq M (b - 1)
  rw [Nat.sub_add_cancel hb1] at hsucc
  have hmul : M.choose b * b ≤ (16 * M.choose (b - 1)) * b := by
    rw [hsucc]
    calc M.choose (b - 1) * (M - (b - 1))
        ≤ M.choose (b - 1) * (16 * b) := Nat.mul_le_mul_left _ (by omega)
      _ = (16 * M.choose (b - 1)) * b := by ring
  exact Nat.le_of_mul_le_mul_right hmul hb1

/-- Step-down binomial bound at `forkThreshold n + 1` whenever `N*(n) + 1 ≤ 16 * β'`. -/
theorem choose_forkBeta_succ_le_sixteen_mul {n : ℕ} (hn : 2 ≤ n)
    (h16 : forkThreshold n + 1 ≤ 16 * forkBeta (forkThreshold n + 1) n) :
    (forkThreshold n + 1).choose (forkBeta (forkThreshold n + 1) n) ≤
      16 * (forkThreshold n + 1).choose (forkBeta (forkThreshold n + 1) n - 1) :=
  choose_le_sixteen_mul_choose_pred
    (one_le_forkBeta hn ((spernerNumber_le_forkThreshold hn).trans (Nat.le_succ _)))
    (forkBeta_succ_le_forkThreshold_succ hn) h16

private lemma forkThreshold_add_one_le_sixteen_mul {n : ℕ} (hq' : (1 / 16 : ℝ) ≤ q' n) :
    forkThreshold n + 1 ≤ 16 * forkBeta (forkThreshold n + 1) n := by
  have h1 : (1 / 16 : ℝ) ≤
      (forkBeta (forkThreshold n + 1) n : ℝ) / ((forkThreshold n : ℝ) + 1) := by
    simpa [q'_def] using hq'
  have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (forkThreshold n : ℝ) + 1)).mp h1
  have h3 : ((forkThreshold n + 1 : ℕ) : ℝ) ≤ 16 * (forkBeta (forkThreshold n + 1) n : ℝ) := by
    push_cast; linarith
  exact_mod_cast h3

private lemma logb_choose_lt_logb_add_four {M b n : ℕ} (hbM : b ≤ M) (hn : 1 ≤ n)
    (hch : M.choose b < 16 * n) :
    Real.logb 2 (M.choose b : ℝ) < Real.logb 2 (n : ℝ) + 4 := by
  have hcast : (M.choose b : ℝ) < (16 : ℝ) * (n : ℝ) := by exact_mod_cast hch
  have hlt := (Real.logb_lt_logb_iff (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (Nat.choose_pos hbM)) (by positivity)).mpr hcast
  rw [Real.logb_mul (by norm_num) (by positivity),
    show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlt
  norm_cast at hlt; linarith

private lemma logb_choose_forkBeta_succ_lt {n : ℕ} (hn : 2 ≤ n) (hq'16 : (1 / 16 : ℝ) ≤ q' n) :
    Real.logb 2 ((forkThreshold n + 1).choose (forkBeta (forkThreshold n + 1) n) : ℝ) <
      Real.logb 2 (n : ℝ) + 4 := by
  have hβ'1 := one_le_forkBeta hn ((spernerNumber_le_forkThreshold hn).trans (Nat.le_succ _))
  have h16 := forkThreshold_add_one_le_sixteen_mul hq'16
  have hch_lt : (forkThreshold n + 1).choose (forkBeta (forkThreshold n + 1) n) < 16 * n := by
    have h1 := choose_forkBeta_succ_le_sixteen_mul hn h16
    have h2 := choose_lt_of_lt_forkBeta (N := forkThreshold n + 1) (Nat.sub_lt hβ'1 zero_lt_one)
    omega
  exact logb_choose_lt_logb_add_four (forkBeta_succ_le_forkThreshold_succ hn) (by omega) hch_lt

private lemma eventually_logb_add_const_div_forkThreshold_lt {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.logb 2 (forkThreshold n : ℝ) + C) / (forkThreshold n : ℝ) < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  set K : ℝ := (-1 - Real.log ((ε / 2) * Real.log 2)) / Real.log 2
  set M : ℝ := max 2 ((K + C + 1) / (ε / 2))
  filter_upwards [eventually_logb_two_nat_ge M,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hM hn2
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hN_ge : M ≤ (forkThreshold n : ℝ) := by
    have h1 := logb_two_le_spernerNumber (by omega : 1 ≤ n)
    have h2 : (spernerNumber n : ℝ) ≤ (forkThreshold n : ℝ) := by
      exact_mod_cast spernerNumber_le_forkThreshold hn
    linarith
  have hN_pos := forkThreshold_pos hn
  have hlog_N := logb_two_le_mul_add hε2 hN_pos
  have hKC : K + C + 1 ≤ (ε / 2) * (forkThreshold n : ℝ) := by
    have := mul_le_mul_of_nonneg_left ((le_max_right (2 : ℝ) _).trans hN_ge) hε2.le
    rwa [mul_div_cancel₀ _ hε2.ne'] at this
  exact (div_lt_iff₀ hN_pos).mpr (by linarith)

private lemma eventually_binEntropyBase2_q_diff_lt {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      binEntropyBase2 (q n) - binEntropyBase2 (q' n) < η := by
  filter_upwards [eventually_one_div_sixteen_le_qprime,
    eventually_logb_add_const_div_forkThreshold_lt (C := 7) (half_pos hη),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hq'16 hdiv hn2
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hN_pos := forkThreshold_pos hn
  have hαN := spernerNumber_le_forkThreshold hn
  have hβ1 := one_le_forkBeta hn hαN
  have hβ_le := forkBeta_le_forkThreshold hn
  have hβ'_le := forkBeta_succ_le_forkThreshold_succ hn
  have hβ'_le_β := forkBeta_anti_left hαN (Nat.le_succ (forkThreshold n))
  rw [Nat.succ_eq_add_one] at hβ'_le_β
  have hch_N_lt : (forkThreshold n).choose (forkBeta (forkThreshold n) n) < 16 * n := by
    have h1 := choose_le_sixteen_mul_choose_pred hβ1 hβ_le
      (by have := forkThreshold_add_one_le_sixteen_mul hq'16; omega)
    have h2 := choose_lt_of_lt_forkBeta (N := forkThreshold n) (Nat.sub_lt hβ1 zero_lt_one)
    omega
  have hch_N_log := logb_choose_lt_logb_add_four hβ_le (by omega) hch_N_lt
  have hch_N1_log := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (by exact_mod_cast le_choose_forkBeta (hαN.trans (Nat.le_succ _)) :
      (n : ℝ) ≤ (forkThreshold n + 1).choose _)
  have hsand_N :=
    (abs_le.mp (abs_logb_two_choose_sub_mul_binEntropyBase2_le (by omega) hβ_le)).1
  have hsand_N1 :=
    (abs_le.mp (abs_logb_two_choose_sub_mul_binEntropyBase2_le (by omega) hβ'_le)).2
  rw [← q_def] at hsand_N; push_cast at hsand_N1; rw [← q'_def] at hsand_N1
  have hmul_lt : (forkThreshold n : ℝ) * (binEntropyBase2 (q n) - binEntropyBase2 (q' n)) <
      2 * (Real.logb 2 (forkThreshold n : ℝ) + 7) := by
    linarith [hch_N_log, hch_N1_log, hsand_N, hsand_N1, logb_forkThreshold_add_one_le hn,
      binEntropyBase2_le_one (q' n)]
  have hmul_div : 2 * (Real.logb 2 (forkThreshold n : ℝ) + 7) < (forkThreshold n : ℝ) * η := by
    have := (div_lt_iff₀ hN_pos).mp hdiv; linarith
  exact lt_of_mul_lt_mul_left (hmul_lt.trans hmul_div) hN_pos.le

private lemma q_mem_Icc_half {n : ℕ} (hn : 2 ≤ n) : q n ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hαN := spernerNumber_le_forkThreshold hn
  have hβ_le : forkBeta (forkThreshold n) n ≤ forkThreshold n / 2 :=
    (forkBeta_le_spernerNumber_div_two hαN).trans (Nat.div_le_div_right hαN)
  rw [q_def]; refine ⟨by positivity, (div_le_iff₀ (forkThreshold_pos hn)).mpr ?_⟩
  have h2 : (2 * forkBeta (forkThreshold n) n : ℝ) ≤ (forkThreshold n : ℝ) := by
    exact_mod_cast (by omega : 2 * forkBeta (forkThreshold n) n ≤ forkThreshold n)
  linarith

private lemma q'_mem_Icc_half {n : ℕ} (hn : 2 ≤ n) : q' n ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hαN := (spernerNumber_le_forkThreshold hn).trans (Nat.le_succ _)
  have hβ_le : forkBeta (forkThreshold n + 1) n ≤ (forkThreshold n + 1) / 2 :=
    (forkBeta_le_spernerNumber_div_two hαN).trans (Nat.div_le_div_right hαN)
  rw [q'_def]
  refine ⟨by positivity,
    (div_le_iff₀ (by positivity : (0 : ℝ) < (forkThreshold n : ℝ) + 1)).mpr ?_⟩
  have h2 : (2 * forkBeta (forkThreshold n + 1) n : ℝ) ≤ (forkThreshold n : ℝ) + 1 := by
    exact_mod_cast (by omega : 2 * forkBeta (forkThreshold n + 1) n ≤ forkThreshold n + 1)
  linarith

private lemma eventually_forkEntropyConst_sub_le_q {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop, forkEntropyConst - δ ≤ q n := by
  set y₀ : ℝ := max (forkEntropyConst - δ) 0
  have hc := forkEntropyConst_bounds
  have hy₀_Icc : y₀ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  have hc_Icc : forkEntropyConst ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  set f : ℝ → ℝ := fun x ↦ binEntropyBase2 x - (1 - x)
  have hfy₀_neg : f y₀ < 0 := by
    have hlt := strictMonoOn_binEntropyBase2_sub_one_sub hy₀_Icc hc_Icc
      (max_lt (by linarith) (by linarith))
    linarith [(sub_eq_zero.mpr forkEntropyConst_spec.2 : f forkEntropyConst = 0)]
  set ε : ℝ := -f y₀
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [eventually_spernerNumber_div_logb_dist_lt (half_pos hε),
    eventually_logb_add_const_div_forkThreshold_lt (C := 4) (half_pos hε),
    eventually_logb_two_nat_ge 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with
    n hrat hdiv hlog1 hn2
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hαN := spernerNumber_le_forkThreshold hn
  have hN_ge2 := forkThreshold_ge_two hn
  have hN_pos := forkThreshold_pos hn
  have hβ_le := forkBeta_le_forkThreshold hn
  have hlog_ch := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (by exact_mod_cast le_choose_forkBeta hαN : (n : ℝ) ≤ (forkThreshold n).choose _)
  have hsand :=
    (abs_le.mp (abs_logb_two_choose_sub_mul_binEntropyBase2_le (by omega) hβ_le)).2
  rw [← q_def] at hsand
  have hgap' : (spernerNumber n : ℝ) / (forkThreshold n : ℝ) -
      Real.logb 2 (n : ℝ) / (forkThreshold n : ℝ) < ε / 2 := by
    have hN_ge : Real.logb 2 (n : ℝ) ≤ (forkThreshold n : ℝ) :=
      (logb_two_le_spernerNumber (by omega : 1 ≤ n)).trans (by exact_mod_cast hαN)
    have h1 := div_le_div_of_nonneg_left
      (by linarith [logb_two_le_spernerNumber (by omega : 1 ≤ n)] :
        0 ≤ (spernerNumber n : ℝ) - Real.logb 2 (n : ℝ))
      (by linarith : 0 < Real.logb 2 (n : ℝ)) hN_ge
    have h2 : ((spernerNumber n : ℝ) - Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) =
        (spernerNumber n : ℝ) / Real.logb 2 (n : ℝ) - 1 := by
      field_simp [(by linarith : Real.logb 2 (n : ℝ) ≠ 0)]
    rw [← sub_div]; linarith [(abs_lt.mp hrat).2]
  have hf_qn : f y₀ < f (q n) := by
    have h1 : 1 - q n < (spernerNumber n : ℝ) / (forkThreshold n : ℝ) :=
      (lt_div_iff₀ hN_pos).mpr (one_sub_q_mul_forkThreshold_lt hn)
    have h2 : Real.logb 2 (n : ℝ) / (forkThreshold n : ℝ) ≤ binEntropyBase2 (q n) +
        (Real.logb 2 (forkThreshold n : ℝ) + 4) / (forkThreshold n : ℝ) := by
      rw [div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']; linarith [hlog_ch, hsand]
    change f y₀ < binEntropyBase2 (q n) - (1 - q n)
    linarith [hgap', hdiv]
  exact (le_max_left _ _).trans ((strictMonoOn_binEntropyBase2_sub_one_sub.lt_iff_lt hy₀_Icc
    (q_mem_Icc_half hn)).mp hf_qn).le

private lemma eventually_qprime_le_forkEntropyConst_add {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop, q' n ≤ forkEntropyConst + δ := by
  have hc := forkEntropyConst_bounds
  set x₀ : ℝ := min (forkEntropyConst + δ) (1 / 2)
  have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩
  have hc_Icc : forkEntropyConst ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  set f : ℝ → ℝ := fun x ↦ binEntropyBase2 x - (1 - x)
  have hfx₀_pos : 0 < f x₀ := by
    have hlt := strictMonoOn_binEntropyBase2_sub_one_sub hc_Icc hx₀_Icc
      (lt_min (by linarith) (by linarith))
    linarith [(sub_eq_zero.mpr forkEntropyConst_spec.2 : f forkEntropyConst = 0)]
  filter_upwards [eventually_one_div_sixteen_le_qprime,
    eventually_logb_add_const_div_forkThreshold_lt (C := 9) hfx₀_pos,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hq'16 hdiv hn2
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hN_ge2 := forkThreshold_ge_two hn
  have hN_pos := forkThreshold_pos hn
  have hN1_pos : (0 : ℝ) < (forkThreshold n : ℝ) + 1 := by positivity
  have hβ'_le := forkBeta_succ_le_forkThreshold_succ hn
  have hsand :=
    (abs_le.mp (abs_logb_two_choose_sub_mul_binEntropyBase2_le (by omega) hβ'_le)).1
  push_cast at hsand; rw [← q'_def] at hsand
  have hf_q'n : f (q' n) < f x₀ := by
    have h1 : (spernerNumber n : ℝ) / ((forkThreshold n : ℝ) + 1) ≤ 1 - q' n :=
      (div_le_iff₀ hN1_pos).mpr (spernerNumber_le_one_sub_qprime_mul hn)
    have h2 : ((forkThreshold n : ℝ) + 1) * binEntropyBase2 (q' n) <
        Real.logb 2 (n : ℝ) + Real.logb 2 (forkThreshold n : ℝ) + 9 := by
      linarith [logb_choose_forkBeta_succ_lt hn hq'16, hsand, logb_forkThreshold_add_one_le hn]
    have h3 : binEntropyBase2 (q' n) < Real.logb 2 (n : ℝ) / ((forkThreshold n : ℝ) + 1) +
        (Real.logb 2 (forkThreshold n : ℝ) + 9) / ((forkThreshold n : ℝ) + 1) := by
      have h3' := (lt_div_iff₀ hN1_pos).mpr (mul_comm ((forkThreshold n : ℝ) + 1) _ ▸ h2)
      rwa [add_assoc, add_div] at h3'
    have h4 := (div_le_div_of_nonneg_right (logb_two_le_spernerNumber (by omega))
      hN1_pos.le).trans h1
    have hN1 : (1 : ℝ) ≤ (forkThreshold n : ℝ) := by exact_mod_cast Nat.le_of_succ_le hN_ge2
    have h5 : (Real.logb 2 (forkThreshold n : ℝ) + 9) / ((forkThreshold n : ℝ) + 1) ≤
        (Real.logb 2 (forkThreshold n : ℝ) + 9) / (forkThreshold n : ℝ) :=
      div_le_div_of_nonneg_left
        (by linarith [Real.logb_nonneg (b := 2) (by norm_num) hN1] :
          0 ≤ Real.logb 2 (forkThreshold n : ℝ) + 9)
        hN_pos (by linarith)
    change binEntropyBase2 (q' n) - (1 - q' n) < f x₀; linarith [hdiv, h3, h4, h5]
  exact ((strictMonoOn_binEntropyBase2_sub_one_sub.lt_iff_lt
    (q'_mem_Icc_half hn) hx₀_Icc).mp hf_q'n).le.trans (min_le_left _ _)

/-- Upper asymptotic bound `q n ≤ forkEntropyConst + δ` eventually for every `δ > 0`. -/
theorem eventually_q_le_forkEntropyConst_add {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop, q n ≤ forkEntropyConst + δ := by
  have hc := forkEntropyConst_bounds
  set δ₁ : ℝ := min δ (1 / 2 - forkEntropyConst)
  have hδ₁ : 0 < δ₁ := lt_min hδ (by linarith)
  set x₁ : ℝ := forkEntropyConst + δ₁ / 2
  set x₂ : ℝ := forkEntropyConst + δ₁
  have hx₁_Icc : x₁ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    dsimp only [x₁]; constructor <;> linarith [min_le_right δ (1 / 2 - forkEntropyConst)]
  have hx₂_Icc : x₂ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    dsimp only [x₂]; constructor <;> linarith [min_le_right δ (1 / 2 - forkEntropyConst)]
  have hη : 0 < binEntropyBase2 x₂ - binEntropyBase2 x₁ := sub_pos.mpr
    (strictMonoOn_binEntropyBase2 hx₁_Icc hx₂_Icc (by dsimp only [x₁, x₂]; linarith))
  filter_upwards [eventually_qprime_le_forkEntropyConst_add (by positivity : 0 < δ₁ / 2),
    eventually_binEntropyBase2_q_diff_lt hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hq' hdiff hn2
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hHq' := strictMonoOn_binEntropyBase2.monotoneOn (q'_mem_Icc_half hn) hx₁_Icc hq'
  have hqn_lt := (strictMonoOn_binEntropyBase2.lt_iff_lt
    (q_mem_Icc_half hn) hx₂_Icc).mp (by linarith : binEntropyBase2 (q n) < binEntropyBase2 x₂)
  exact hqn_lt.le.trans (by dsimp only [x₂]; linarith [min_le_left δ (1 / 2 - forkEntropyConst)])

/-- Lower asymptotic bound `forkEntropyConst - δ ≤ q' n` eventually for every `δ > 0`. -/
theorem eventually_forkEntropyConst_sub_le_qprime {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop, forkEntropyConst - δ ≤ q' n := by
  have hc := forkEntropyConst_bounds
  set δ₁ : ℝ := min δ forkEntropyConst
  have hδ₁ : 0 < δ₁ := lt_min hδ (by linarith)
  set y₁ : ℝ := forkEntropyConst - δ₁
  set y₂ : ℝ := forkEntropyConst - δ₁ / 2
  have hy₁_Icc : y₁ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    dsimp only [y₁]; constructor <;> linarith [min_le_right δ forkEntropyConst]
  have hy₂_Icc : y₂ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    dsimp only [y₂]; constructor <;> linarith [min_le_right δ forkEntropyConst]
  have hη : 0 < binEntropyBase2 y₂ - binEntropyBase2 y₁ := sub_pos.mpr
    (strictMonoOn_binEntropyBase2 hy₁_Icc hy₂_Icc (by dsimp only [y₁, y₂]; linarith))
  filter_upwards [eventually_forkEntropyConst_sub_le_q (by positivity : 0 < δ₁ / 2),
    eventually_binEntropyBase2_q_diff_lt hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hq hdiff hn2
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hHq := strictMonoOn_binEntropyBase2.monotoneOn hy₂_Icc (q_mem_Icc_half hn) hq
  have hlt_q' := (strictMonoOn_binEntropyBase2.lt_iff_lt hy₁_Icc (q'_mem_Icc_half hn)).mp
    (by linarith : binEntropyBase2 y₁ < binEntropyBase2 (q' n))
  exact (by dsimp only [y₁]; linarith [min_le_left δ forkEntropyConst] :
    forkEntropyConst - δ ≤ y₁).trans hlt_q'.le

/-- Asymptotic formula $N^*(n) = (d + o(1)) \log_2 n$: `forkThreshold n` is asymptotically
equivalent to `forkAsymptoticConst * Real.logb 2 n` as `n → ∞`. -/
theorem forkThreshold_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (forkThreshold n : ℝ))
      (fun n : ℕ ↦ forkAsymptoticConst * Real.logb 2 n) := by
  refine Asymptotics.isEquivalent_of_tendsto_one (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  set ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_one : ε₀ ≤ 1 := min_le_right _ _
  have h1c : 0 < 1 - forkEntropyConst := by linarith [forkEntropyConst_bounds]
  set δ : ℝ := min ((1 - forkEntropyConst) / 2)
    (min (ε₀ / (2 * (1 + ε₀))) (ε₀ / 4) * (1 - forkEntropyConst))
  have hδ : 0 < δ := lt_min (by positivity) (mul_pos (lt_min (by positivity) (by positivity)) h1c)
  have hδ_half : δ ≤ (1 - forkEntropyConst) / 2 := min_le_left _ _
  have hδ_mul1 : δ ≤ ε₀ / (2 * (1 + ε₀)) * (1 - forkEntropyConst) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h1c.le)
  have hδ_mul2 : δ ≤ (ε₀ / 4) * (1 - forkEntropyConst) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h1c.le)
  filter_upwards [eventually_q_le_forkEntropyConst_add hδ,
    eventually_forkEntropyConst_sub_le_qprime hδ,
    eventually_spernerNumber_div_logb_dist_lt (ε := ε₀ / 4) (by positivity),
    eventually_logb_two_nat_ge (max 1 (4 / ε₀)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hq hq' hα hlog hn2
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hN_pos := forkThreshold_pos hn
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith [le_max_left (1 : ℝ) (4 / ε₀)]
  have hlog_inv : 1 / Real.logb 2 (n : ℝ) ≤ ε₀ / 4 := by
    rw [div_le_iff₀ hlog_pos]
    have := mul_le_mul_of_nonneg_left ((le_max_right (1 : ℝ) (4 / ε₀)).trans hlog) hε₀.le
    rw [mul_div_cancel₀ _ hε₀.ne'] at this; linarith
  rw [abs_lt] at hα
  have h1c_sub_pos : 0 < 1 - forkEntropyConst - δ := by linarith
  have h1c_add_pos : 0 < 1 - forkEntropyConst + δ := by linarith
  have hup_N : (1 - forkEntropyConst - δ) * (forkThreshold n : ℝ) < (spernerNumber n : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) hN_pos.le).trans_lt
      (one_sub_q_mul_forkThreshold_lt hn)
  have hlo_N :
      (spernerNumber n : ℝ) ≤ (1 - forkEntropyConst + δ) * ((forkThreshold n : ℝ) + 1) :=
    (spernerNumber_le_one_sub_qprime_mul hn).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hratio_eq : (forkThreshold n : ℝ) / (forkAsymptoticConst * Real.logb 2 (n : ℝ)) =
      (1 - forkEntropyConst) * (forkThreshold n : ℝ) / Real.logb 2 (n : ℝ) := by
    rw [forkAsymptoticConst_def]; field_simp [h1c.ne', hlog_pos.ne']
  have hdiv_up : (1 - forkEntropyConst) * (forkThreshold n : ℝ) / Real.logb 2 (n : ℝ) <
      ((1 - forkEntropyConst) / (1 - forkEntropyConst - δ)) *
        ((spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)) := by
    have h1 := (lt_div_iff₀ h1c_sub_pos).mpr (mul_comm (forkThreshold n : ℝ) _ ▸ hup_N)
    exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 h1c) hlog_pos).trans_eq (by ring)
  have hcoeff_up : (1 - forkEntropyConst) / (1 - forkEntropyConst - δ) ≤ 1 + ε₀ / 2 := by
    rw [div_le_iff₀ h1c_sub_pos]
    have hpos2 : (0 : ℝ) < 2 * (1 + ε₀) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hδ_mul1 hpos2.le
    have h2 : ε₀ / (2 * (1 + ε₀)) * (1 - forkEntropyConst) * (2 * (1 + ε₀)) =
        ε₀ * (1 - forkEntropyConst) := by field_simp [hpos2.ne']
    nlinarith only [(by linarith : δ * (2 * (1 + ε₀)) ≤ ε₀ * (1 - forkEntropyConst)), hε₀, hδ]
  have hprod_up : ((1 - forkEntropyConst) / (1 - forkEntropyConst - δ)) *
      ((spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)) < 1 + ε₀ := by
    have h1 : ((1 - forkEntropyConst) / (1 - forkEntropyConst - δ)) *
        ((spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)) < (1 + ε₀ / 2) * (1 + ε₀ / 4) := by
      calc _ ≤ (1 + ε₀ / 2) * ((spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff_up (by positivity)
        _ < _ := by gcongr; linarith
    nlinarith only [h1, hε₀, hε₀_one]
  have hdiv_lo : ((1 - forkEntropyConst) / (1 - forkEntropyConst + δ)) *
        ((spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)) -
      (1 - forkEntropyConst) / Real.logb 2 (n : ℝ) ≤
      (1 - forkEntropyConst) * (forkThreshold n : ℝ) / Real.logb 2 (n : ℝ) := by
    have h1 : (spernerNumber n : ℝ) / (1 - forkEntropyConst + δ) - 1 ≤ (forkThreshold n : ℝ) := by
      linarith [(div_le_iff₀ h1c_add_pos).mpr (mul_comm ((forkThreshold n : ℝ) + 1) _ ▸ hlo_N)]
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h1c.le) hlog_pos.le
    refine h2.trans_eq' ?_; field_simp [h1c_add_pos.ne', hlog_pos.ne']
  have hcoeff_lo : 1 - ε₀ / 4 ≤ (1 - forkEntropyConst) / (1 - forkEntropyConst + δ) := by
    rw [le_div_iff₀ h1c_add_pos]; nlinarith only [hδ_mul2, hε₀, hδ]
  have hprod_lo : 1 - ε₀ < ((1 - forkEntropyConst) / (1 - forkEntropyConst + δ)) *
      ((spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)) -
      (1 - forkEntropyConst) / Real.logb 2 (n : ℝ) := by
    have h1 : (1 - ε₀ / 4) * (1 - ε₀ / 4) <
        ((1 - forkEntropyConst) / (1 - forkEntropyConst + δ)) *
          ((spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)) := by
      calc (1 - ε₀ / 4) * (1 - ε₀ / 4)
          < (1 - ε₀ / 4) * ((spernerNumber n : ℝ) / Real.logb 2 (n : ℝ)) := by
            nlinarith only [hα.1, (by linarith only [hε₀_one] : 0 < 1 - ε₀ / 4)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff_lo (by positivity)
    have h2 : (1 - forkEntropyConst) / Real.logb 2 (n : ℝ) ≤ ε₀ / 4 := by
      have := mul_le_mul (by linarith [forkEntropyConst_bounds] : 1 - forkEntropyConst ≤ 1)
        hlog_inv (by positivity) zero_le_one
      linarith [show (1 - forkEntropyConst) * (1 / Real.logb 2 (n : ℝ)) =
        (1 - forkEntropyConst) / Real.logb 2 (n : ℝ) by ring]
    nlinarith only [h1, h2, hε₀, sq_nonneg ε₀]
  rw [Pi.div_apply, hratio_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left ε 1], by linarith [min_le_left ε 1]⟩

/-- Main asymptotic formula $R(V_n, V_n) = (d + o(1)) \log_2 n$ as $n \to \infty$, where
$d = 1 / (1 - c) \approx 1.29$. -/
theorem posetRamsey2_coFanPoset_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (posetRamsey2 (CoFanPoset n) (CoFanPoset n) : ℝ))
      (fun n : ℕ ↦ forkAsymptoticConst * Real.logb 2 n) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ forkAsymptoticConst * Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop forkAsymptoticConst_pos ?_
    exact (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hN_lim : Filter.Tendsto
      (fun n : ℕ ↦ (forkThreshold n : ℝ) / (forkAsymptoticConst * Real.logb 2 (n : ℝ)))
      Filter.atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_logb_two_nat_ge 1).mono fun _ h ↦
        (mul_pos forkAsymptoticConst_pos (by linarith)).ne')).mp forkThreshold_isEquivalent
  have hzero1 : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) / (forkAsymptoticConst * Real.logb 2 (n : ℝ)))
      Filter.atTop (𝓝 0) := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htend_log
  have hzero3 : Filter.Tendsto
      (fun n : ℕ ↦ (3 : ℝ) / (forkAsymptoticConst * Real.logb 2 (n : ℝ)))
      Filter.atTop (𝓝 0) := (tendsto_const_nhds (x := (3 : ℝ))).div_atTop htend_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hN_lim.add hzero1) (by simpa using hN_lim.add hzero3) ?_ ?_
  · filter_upwards [eventually_logb_two_nat_ge 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hlog hn2
    have hpos : 0 < forkAsymptoticConst * Real.logb 2 (n : ℝ) :=
      mul_pos forkAsymptoticConst_pos (by linarith)
    have hlb : ((forkThreshold n : ℝ) + 1) ≤
        (posetRamsey2 (CoFanPoset n) (CoFanPoset n) : ℝ) := by
      exact_mod_cast forkThreshold_add_one_le_posetRamsey2_coFanPoset (by exact_mod_cast hn2)
    simpa [Pi.div_apply, add_div] using div_le_div_of_nonneg_right hlb hpos.le
  · filter_upwards [eventually_logb_two_nat_ge 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with n hlog hn2
    have hpos : 0 < forkAsymptoticConst * Real.logb 2 (n : ℝ) :=
      mul_pos forkAsymptoticConst_pos (by linarith)
    have hub : (posetRamsey2 (CoFanPoset n) (CoFanPoset n) : ℝ) ≤
        (forkThreshold n : ℝ) + 3 := by
      exact_mod_cast posetRamsey2_coFanPoset_le_forkThreshold_add_three (by exact_mod_cast hn2)
    simpa [Pi.div_apply, add_div] using div_le_div_of_nonneg_right hub hpos.le

/-- Diagonal variant of the fork Ramsey asymptotic $R_2(V_n) = (d + o(1)) \log_2 n$. -/
theorem posetRamseyDiag_coFanPoset_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (posetRamseyDiag 2 (CoFanPoset n) : ℝ))
      (fun n : ℕ ↦ forkAsymptoticConst * Real.logb 2 n) := by
  simpa only [posetRamsey2_self] using posetRamsey2_coFanPoset_isEquivalent

/-- Counterexamples showing that on $[0, 1 / 2]$ the naive implications
$1 - q \le H(q) \Rightarrow q \le c$ and $1 - q' \ge H(q') \Rightarrow q' \ge c$ fail:
at $q = 1 / 3$, $1 - q \le H(q)$ holds while $q > c$; at $q' = 1 / 8$, $H(q') \le 1 - q'$ holds
while $q' < c$. -/
theorem counterexample_appendix_reversed_entropy_implications :
    (1 - (1 / 3 : ℝ) ≤ binEntropyBase2 (1 / 3) ∧ ¬ ((1 / 3 : ℝ) ≤ forkEntropyConst)) ∧
      (binEntropyBase2 (1 / 8) ≤ 1 - (1 / 8 : ℝ) ∧ ¬ (forkEntropyConst ≤ (1 / 8 : ℝ))) := by
  obtain ⟨hc22, hc23⟩ := forkEntropyConst_bounds
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 1 - (1 / 3 : ℝ) ≤ binEntropyBase2 (1 / 3) := by
    rw [binEntropyBase2_def, le_div_iff₀ hlog2,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num,
      show (1 / 3 : ℝ) = 3⁻¹ by norm_num,
      show (2 / 3 : ℝ) = 2 / 3 by rfl,
      Real.log_inv, Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have h8 : binEntropyBase2 (1 / 8) ≤ 1 - (1 / 8 : ℝ) := by
    have hlog7 : Real.log (8 / 7 : ℝ) ≤ 1 / 7 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
    have hlog7_eq : -Real.log (7 / 8 : ℝ) = Real.log (8 / 7 : ℝ) := by
      rw [show (7 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hlog8_eq : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      ring
    rw [binEntropyBase2_def, div_le_iff₀ hlog2,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [show (1 - 1 / 8 : ℝ) = 7 / 8 by norm_num, hlog8_eq]
    linarith [hlog7, hlog7_eq, Real.log_two_gt_d9]
  exact ⟨⟨h3, by linarith⟩, ⟨h8, by linarith⟩⟩

end ForkAsymptoticProof

end Papers.arxiv_2402_13423
