module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Hoang-Chau Luong, Boris S.
   Mordukhovich, Dat Ba Tran, "Fundamental Convergence Analysis of Sharpness-Aware
   Minimization", arXiv:2401.08060, https://arxiv.org/abs/2401.08060. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_08060/README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2401_08060.Algorithms
public import Papers.arxiv_2401_08060.DescentConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Parameter Constructions and Non-Vacuity for Normalized SAM

Formalization of Remarks 3.6, E.2, E.3, sharp numerical/index clarifications, and the joint
non-vacuity witness for Corollary 3.5 and Theorem 3.3 of `arXiv:2401.08060` (*Fundamental
Convergence Analysis of Sharpness-Aware Minimization* by Pham Duy Khanh, Hoang-Chau Luong, Boris S.
Mordukhovich, and Dat Ba Tran), proved under standard Lean axioms.

## Main declarations

- **Almost-constant perturbation radii (`Remark 3.6`)**:
  - `Papers.arxiv_2401_08060.remark_almost_constant_radii`
  - `Papers.arxiv_2401_08060.remark_almost_constant_radii_lt_ninety_nine`
- **Non-vanishing radii example (`Remark E.2`)**:
  - `Papers.arxiv_2401_08060.remark_radii_not_tendsto_zero`
- **Power KL desingularizing series (`Remark E.3`)**:
  - `Papers.arxiv_2401_08060.remark_kl_power_desingularizing_sum`
  - `Papers.arxiv_2401_08060.remark_e_3_p_zero_not_summable`
  - `Papers.arxiv_2401_08060.remark_e_3_k1_integral_counterexample`
- **Joint non-vacuity witness (`Theorem 3.3`, `Corollary 3.5`)**:
  - `Papers.arxiv_2401_08060.coro_general_nonvacuity_witness`

## Source correspondence

- `neurips_2024.tex` (`arXiv:2401.08060`):
  - Section 3.2 Remark 3.6: `remark_almost_constant_radii`,
    `remark_almost_constant_radii_lt_ninety_nine`.
  - Appendix E Remark E.2: `remark_radii_not_tendsto_zero`.
  - Appendix E Remark E.3 and Section 3.2 line 449:
    `remark_kl_power_desingularizing_sum`, `remark_e_3_p_zero_not_summable`,
    `remark_e_3_k1_integral_counterexample`.

## Formalization Notes

- Remark 3.6 states that `ρ_k = C / k ^ 0.001` remains strictly above
  `0.99 * C` after `C` million iterations; `remark_almost_constant_radii_lt_ninety_nine` proves
  that even after `10^6` iterations (`1` million), `ρ (10^6 - 1) < 0.99 * C` (`≈ 0.9863 * C`)
  and `ρ (10^6) < 0.99 * C`, while `remark_almost_constant_radii` proves the sharp bound
  `0.98 * C < ρ (10^6)`.
- Section 3.2 line 449 writes `p ≥ 0` whereas Remark E.3 line 1231 states `p > 0`
  (`remark_e_3_p_zero_not_summable`), and line 1233's unshifted integral bound fails at `k = 1`
  (`remark_e_3_k1_integral_counterexample`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_08060

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

private lemma limsup_ereal_lt_of_eventually_le {ε : ℕ → ℝ} {K B : ℝ} (hKB : K < B)
    (hε : ∀ᶠ k in atTop, ε k ≤ K) :
    Filter.limsup (fun k ↦ (ε k : EReal)) atTop < (B : EReal) := by
  have hle : Filter.limsup (fun k ↦ (ε k : EReal)) atTop ≤ (K : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (hε.mono fun _ hk ↦ EReal.coe_le_coe_iff.2 hk)
  exact hle.trans_lt (EReal.coe_lt_coe_iff.2 hKB)

private lemma not_summable_inv_nat_add_one :
    ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  intro h
  have h1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) :=
    h.congr fun k ↦ by rw [Nat.cast_add, Nat.cast_one]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1
    (h1.congr fun k ↦ by rw [Nat.add_comm]))

private lemma antitone_inv_nat_add_one :
    Antitone (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := fun i j hij ↦ by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
  exact one_div_le_one_div_of_le hi hij'

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma summable_one_div_nat_add_one_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ s) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 s).2 hs
  refine h.congr fun k ↦ ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]

private lemma tail_sum_pos {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a) (k : ℕ) :
    0 < ∑' i, a (k + i) := by
  have hshift : Summable (fun i ↦ a (k + i)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff k).2 ha_sum
  have h0 : a (k + 0) ≤ ∑' i, a (k + i) := hshift.le_tsum 0 (fun i _ ↦ (ha_pos _).le)
  simpa using lt_of_lt_of_le (ha_pos k) h0

/-- **Remark 3.6**: for `C > 0`, `L > 0`, `t k = 1 / (k + 1)`, and
`ρ k = C / (k + 1) ^ (1 / 1000)`, all conditions of Corollary 3.5 hold while `ρ 0 = C` and
`0.98 * C < ρ (10 ^ 6)`. -/
theorem remark_almost_constant_radii {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ρ : ℕ → ℝ := fun k ↦ C / ((k : ℝ) + 1) ^ (1 / 1000 : ℝ)
    ¬ Summable t ∧ Antitone t ∧ Tendsto t atTop (𝓝 0) ∧
      Summable (fun k ↦ t k * ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
      Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal) ∧
      ρ 0 = C ∧ (98 / 100 : ℝ) * C < ρ (10 ^ 6) := by
  intro t ρ
  have htρ : Summable (fun k ↦ t k * ρ k) := by
    have hs := (summable_one_div_nat_add_one_rpow (by norm_num : (1 : ℝ) < 1001 / 1000)).mul_left C
    refine hs.congr fun k ↦ ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [t, ρ]
    have hadd : ((k : ℝ) + 1) ^ (1001 / 1000 : ℝ) =
        ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 1000 : ℝ) := by
      rw [show (1001 / 1000 : ℝ) = 1 + 1 / 1000 by norm_num, Real.rpow_add hk, Real.rpow_one]
    rw [hadd]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 / 1000 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul := hbase.const_mul C
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [ρ]
    rw [Real.rpow_neg hk.le, ← div_eq_mul_inv]
  have hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal) := by
    have hev : ∀ᶠ k in atTop, ρ k ≤ 1 / L :=
      (hρ_lim.eventually (Iio_mem_nhds (one_div_pos.2 hL))).mono fun _ hk ↦ hk.le
    exact limsup_ereal_lt_of_eventually_le (div_lt_div_of_pos_right (by norm_num) hL) hev
  have hρ0 : ρ 0 = C := by dsimp [ρ]; simp
  have hρ_mil : (98 / 100 : ℝ) * C < ρ (10 ^ 6) := by
    have hbase_lt : (((10 ^ 6 : ℕ) : ℝ) + 1) ^ (1 / 1000 : ℝ) < 100 / 98 := by
      have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (1 / 49 : ℝ) ≤ (100 / 98 : ℝ) ^ m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.cast_succ, pow_succ, show (100 / 98 : ℝ) = 1 + 1 / 49 by norm_num]
          nlinarith [mul_nonneg (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) ≤ 1 / 49)]
      have h50 : (2 : ℝ) < (100 / 98 : ℝ) ^ (50 : ℕ) :=
        lt_of_lt_of_le (by norm_num : (2 : ℝ) < 1 + ((50 : ℕ) : ℝ) * (1 / 49 : ℝ)) (hbern 50)
      have h1000 : (((10 ^ 6 : ℕ) : ℝ) + 1) < (100 / 98 : ℝ) ^ (1000 : ℝ) := by
        have hpow : (2 : ℝ) ^ (20 : ℕ) < ((100 / 98 : ℝ) ^ (50 : ℕ)) ^ (20 : ℕ) := by gcongr
        have hpow' : ((100 / 98 : ℝ) ^ (50 : ℕ)) ^ (20 : ℕ) = (100 / 98 : ℝ) ^ (1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact ((by norm_num : (((10 ^ 6 : ℕ) : ℝ) + 1) < (2 : ℝ) ^ (20 : ℕ)).trans hpow).trans_eq
          hpow'
      have hlt_rpow := Real.rpow_lt_rpow (by positivity) h1000 (by norm_num : (0 : ℝ) < 1 / 1000)
      rwa [← Real.rpow_mul (by norm_num), show (1000 : ℝ) * (1 / 1000) = 1 by norm_num,
        Real.rpow_one] at hlt_rpow
    have hpos : (0 : ℝ) < (((10 ^ 6 : ℕ) : ℝ) + 1) ^ (1 / 1000 : ℝ) := by positivity
    have hinv : (98 / 100 : ℝ) < ((((10 ^ 6 : ℕ) : ℝ) + 1) ^ (1 / 1000 : ℝ))⁻¹ := by
      rw [← one_div, lt_div_iff₀ hpos]
      have hmul := mul_lt_mul_of_pos_left hbase_lt (by norm_num : (0 : ℝ) < 98 / 100)
      linarith
    have hCmul := mul_lt_mul_of_pos_right hinv hC
    have h10 : ((10 ^ 6 : ℕ) : ℝ) = 1000000 := by norm_num
    rw [h10] at hCmul
    dsimp [ρ]; rw [div_eq_mul_inv C, mul_comm C]; exact hCmul
  exact ⟨not_summable_inv_nat_add_one, antitone_inv_nat_add_one, tendsto_inv_nat_add_one,
    htρ, hρ_lim, hρ_limsup, hρ0, hρ_mil⟩

/-- **Refutation of the `> 0.99 C` numeric estimate in Remark 3.6**: for every `C > 0`, with
`ρ k = C / (k + 1) ^ (1 / 1000)` (`1`-based index `k + 1`), both at `1`-based iteration `10 ^ 6`
(`k = 10 ^ 6 - 1`) and at `k = 10 ^ 6`, the radius satisfies `ρ k < (99 / 100) * C`. -/
theorem remark_almost_constant_radii_lt_ninety_nine {C : ℝ} (hC : 0 < C) :
    let ρ : ℕ → ℝ := fun k ↦ C / ((k : ℝ) + 1) ^ (1 / 1000 : ℝ)
    ρ (10 ^ 6 - 1) < (99 / 100 : ℝ) * C ∧ ρ (10 ^ 6) < (99 / 100 : ℝ) * C := by
  intro ρ
  have h1000_lt : (100 / 99 : ℝ) ^ (1000 : ℝ) < (10 ^ 6 : ℝ) := by
    have h100 : (100 / 99 : ℝ) ^ (100 : ℕ) < 3 := by norm_num
    have hpow : ((100 / 99 : ℝ) ^ (100 : ℕ)) ^ (10 : ℕ) < (3 : ℝ) ^ (10 : ℕ) :=
      pow_lt_pow_left₀ h100 (by positivity) (by norm_num)
    have hpow_nat : (100 / 99 : ℝ) ^ (1000 : ℝ) = ((100 / 99 : ℝ) ^ (100 : ℕ)) ^ (10 : ℕ) := by
      rw [← pow_mul]
      norm_num
    rw [hpow_nat]
    exact hpow.trans (by norm_num)
  have hroot : (100 / 99 : ℝ) < ((10 ^ 6 : ℝ)) ^ (1 / 1000 : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity) h1000_lt (by norm_num : (0 : ℝ) < 1 / 1000)
    rwa [← Real.rpow_mul (by norm_num), show (1000 : ℝ) * (1 / 1000) = 1 by norm_num,
      Real.rpow_one] at h
  have h1000000 : (1000000 : ℝ) = (10 ^ 6 : ℝ) := by norm_num
  have hρ_pred : ρ (10 ^ 6 - 1) < (99 / 100 : ℝ) * C := by
    dsimp [ρ]
    norm_num only
    rw [h1000000, div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hroot (mul_pos (by norm_num : (0 : ℝ) < 99 / 100) hC)
    linarith
  have hρ_mono : ρ (10 ^ 6) ≤ ρ (10 ^ 6 - 1) := by
    dsimp [ρ]
    norm_num only
    exact div_le_div_of_nonneg_left hC.le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num))
  exact ⟨hρ_pred, hρ_mono.trans_lt hρ_pred⟩

/-- **Remark E.2**: for `0 < C < 2 / L` and `p > 0`, taking
`t k = 1 / (k + 1)` and `ρ k = C` on square 1-based indices `k + 1 = m ^ 2` (and `C / (k + 1) ^ p`
otherwise) guarantees `0 < L` and satisfies all four conditions of Corollary 3.5 while
`limsup ρ = C > 0` and `ρ ↛ 0`. -/
theorem remark_radii_not_tendsto_zero {L C p : ℝ} (hC : 0 < C) (hCL : C < 2 / L) (hp : 0 < p) :
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ρ : ℕ → ℝ := fun k ↦ if ∃ m < k + 2, k + 1 = m ^ 2 then C else C / ((k : ℝ) + 1) ^ p
    0 < L ∧ ¬ Summable t ∧ Antitone t ∧ Tendsto t atTop (𝓝 0) ∧
      Summable (fun k ↦ t k * ρ k) ∧
      Filter.limsup (fun k ↦ (ρ k : EReal)) atTop = (C : EReal) ∧
      Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal) ∧
      ¬ Tendsto ρ atTop (𝓝 0) := by
  intro t ρ
  have hL : 0 < L := by
    by_contra hle
    exact absurd hCL (not_lt.2 ((div_nonpos_of_nonneg_of_nonpos zero_le_two (not_lt.1 hle)).trans
      hC.le))
  have htρ : Summable (fun k ↦ t k * ρ k) := by
    let u : ℕ → ℝ := fun k ↦ if ∃ m < k + 2, k + 1 = m ^ 2 then C / ((k : ℝ) + 1) else 0
    let v : ℕ → ℝ := fun k ↦ C / ((k : ℝ) + 1) ^ (1 + p)
    have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by dsimp [u]; split_ifs <;> positivity
    have hv_sum : Summable v :=
      ((summable_one_div_nat_add_one_rpow (by linarith : 1 < 1 + p)).mul_left C).congr
        fun k ↦ by dsimp [v]; ring
    have hsq_sum : Summable (fun m : ℕ ↦ C / (((m : ℝ) + 1) ^ 2)) :=
      ((summable_one_div_nat_add_one_rpow (by norm_num : (1 : ℝ) < 2)).mul_left C).congr
        fun m ↦ by norm_cast; ring
    have hu_sum : Summable u := by
      let f_sq : ℕ → ℕ := fun m ↦ (m + 1) ^ 2 - 1
      have hf_inj : Function.Injective f_sq := fun a b hab ↦ by
        have ha : 1 ≤ (a + 1) ^ 2 := Nat.one_le_pow 2 (a + 1) (Nat.succ_pos a)
        have hb : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow 2 (b + 1) (Nat.succ_pos b)
        dsimp [f_sq] at hab
        have := Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by omega : (a + 1) ^ 2 = (b + 1) ^ 2)
        omega
      refine summable_of_sum_range_le (c := ∑' m : ℕ, C / (((m : ℝ) + 1) ^ 2)) hu_nn fun N ↦ ?_
      have hsub : (Finset.range N).filter (fun k ↦ ∃ m < k + 2, k + 1 = m ^ 2) ⊆
          (Finset.range (N + 1)).image f_sq := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rcases hk.2 with ⟨m, _, hm⟩
        have hm_pos : 1 ≤ m := by
          rcases m with _ | m
          · simp at hm
          · exact Nat.succ_le_succ (Nat.zero_le m)
        refine Finset.mem_image.2 ⟨m - 1, Finset.mem_range.2 ?_, ?_⟩
        · have hm_sq : m ≤ m ^ 2 := by nlinarith
          omega
        · dsimp [f_sq]; rw [Nat.sub_add_cancel hm_pos, ← hm, Nat.add_sub_cancel]
      have hsum_filt : ∑ k ∈ Finset.range N, u k =
          ∑ k ∈ (Finset.range N).filter (fun k ↦ ∃ m < k + 2, k + 1 = m ^ 2), u k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [u]; split_ifs <;> rfl
      have h1 : ∑ k ∈ Finset.range N, u k ≤ ∑ k ∈ (Finset.range (N + 1)).image f_sq, u k := by
        rw [hsum_filt]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hu_nn _
      have h2 : ∑ k ∈ (Finset.range (N + 1)).image f_sq, u k =
          ∑ m ∈ Finset.range (N + 1), C / (((m : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hle_sq : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by norm_num) (m + 1)
        have hex : ∃ j < f_sq m + 2, f_sq m + 1 = j ^ 2 :=
          ⟨m + 1, by dsimp [f_sq]; omega, by dsimp [f_sq]; omega⟩
        dsimp [u]; rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hex).elim]
        have hcast : ((f_sq m : ℝ) + 1) = (((m : ℝ) + 1) ^ 2) := by
          exact_mod_cast (by dsimp [f_sq]; omega : f_sq m + 1 = (m + 1) ^ 2)
        rw [hcast]
      exact (h1.trans_eq h2).trans (hsq_sum.sum_le_tsum _ fun _ _ ↦ by positivity)
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hu_sum.add hv_sum)
    · dsimp [t, ρ]; split_ifs <;> positivity
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      dsimp [t, ρ, u, v]
      split_ifs with h
      · rw [one_div_mul_eq_div, le_add_iff_nonneg_right]; positivity
      · have hadd : ((k : ℝ) + 1) ^ (1 + p) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ p := by
          rw [Real.rpow_add hk, Real.rpow_one]
        rw [zero_add, hadd]; apply le_of_eq
        simp only [div_eq_mul_inv, mul_inv]; ring
  have hρ_le : ∀ k, ρ k ≤ C := fun k ↦ by
    dsimp [ρ]; split_ifs
    · exact le_rfl
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact div_le_self hC.le (Real.one_le_rpow hk1 hp.le)
  have hρ_limsup_le : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop ≤ (C : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.2 (hρ_le k))
  have hρ_freq : ∃ᶠ k in atTop, (C : EReal) ≤ (ρ k : EReal) :=
    Filter.frequently_atTop.2 fun N ↦ ⟨(N + 1) ^ 2 - 1, by
      have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) (N + 1)
      omega, by
      have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) (N + 1)
      have hex : ∃ m < ((N + 1) ^ 2 - 1) + 2, ((N + 1) ^ 2 - 1) + 1 = m ^ 2 :=
        ⟨N + 1, by omega, by omega⟩
      dsimp [ρ]; rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hex).elim]⟩
  have hρ_limsup_eq : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop = (C : EReal) :=
    le_antisymm hρ_limsup_le (Filter.le_limsup_of_frequently_le hρ_freq (by isBoundedDefault))
  have hnot_lim : ¬ Tendsto ρ atTop (𝓝 0) := fun hlim ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hC))
    have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) (N + 1)
    have hlt := hN ((N + 1) ^ 2 - 1) (by omega)
    have hex : ∃ m < ((N + 1) ^ 2 - 1) + 2, ((N + 1) ^ 2 - 1) + 1 = m ^ 2 :=
      ⟨N + 1, by omega, by omega⟩
    dsimp [ρ] at hlt
    rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hex).elim] at hlt
    exact lt_irrefl C hlt
  exact ⟨hL, not_summable_inv_nat_add_one, antitone_inv_nat_add_one, tendsto_inv_nat_add_one,
    htρ, hρ_limsup_eq, hρ_limsup_eq.symm ▸ EReal.coe_lt_coe_iff.2 hCL, hnot_lim⟩

/-- **Remark E.3**: for `M > 0`, `q ∈ (0, 1)`, `p > 0`,
`t k = 1 / (k + 1)`, and `ε k = 1 / (k + 1) ^ p`, both `∑ t_k ε_k < ∞` and the Theorem 3.3(iii)
desingularizing series `∑ t_k / φ'(∑_{i ≥ k} t_i ε_i) < ∞` converge for
`φ = klPowerProfile M q`. -/
theorem remark_kl_power_desingularizing_sum {M q p : ℝ} (hM : 0 < M) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 0 < p) :
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ p
    Summable (fun k ↦ t k * ε k) ∧
      Summable (fun k ↦ t k * (deriv (klPowerProfile M q) (∑' i, t (k + i) * ε (k + i)))⁻¹) := by
  intro t ε
  have hte_sum : Summable (fun k ↦ t k * ε k) := by
    refine (summable_one_div_nat_add_one_rpow (by linarith : 1 < 1 + p)).congr fun k ↦ ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [t, ε]
    rw [show ((k : ℝ) + 1) ^ (1 + p) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ p by
      rw [Real.rpow_add hk, Real.rpow_one]]
    simp only [one_div, mul_inv]
  refine ⟨hte_sum, ?_⟩
  have hte_pos : ∀ k, 0 < t k * ε k := fun k ↦ by dsimp [t, ε]; positivity
  have htail_pos : ∀ k, 0 < ∑' i, t (k + i) * ε (k + i) := fun k ↦
    tail_sum_pos hte_pos hte_sum k
  have htail_le : ∀ k : ℕ, 1 ≤ k →
      ∑' i, t (k + i) * ε (k + i) ≤ (p * (k : ℝ) ^ p)⁻¹ := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    let g : ℝ → ℝ := fun x ↦ x ^ (-(1 + p))
    have hg_anti : AntitoneOn g (Set.Ici (k : ℝ)) := fun x hx y hy hxy ↦
      Real.rpow_le_rpow_of_nonpos (hk_pos.trans_le hx) hxy (by linarith)
    have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi (k : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hk_pos
    have hg_nn : ∀ x ∈ Set.Ioi (k : ℝ), 0 ≤ g x := fun x hx ↦
      Real.rpow_nonneg (hk_pos.trans hx).le _
    have hint := hg_anti.tsum_comp_add_le_integral k hg_int hg_nn
    have heval : ∫ x in Set.Ioi (k : ℝ), g x = (p * (k : ℝ) ^ p)⁻¹ := by
      dsimp [g]; rw [integral_Ioi_rpow_of_lt (by linarith) hk_pos]
      rw [show -(1 + p) + 1 = -p by ring, Real.rpow_neg hk_pos.le, neg_div, div_neg, neg_neg,
        inv_eq_one_div, div_div, mul_comm p]; ring
    have htsum_eq : (∑' i, t (k + i) * ε (k + i)) = ∑' i : ℕ, g ((i + k + 1 : ℕ) : ℝ) := by
      refine tsum_congr fun i ↦ ?_
      have hki : (0 : ℝ) < (k : ℝ) + (i : ℝ) + 1 := by positivity
      dsimp [t, ε, g]
      rw [show ((i + k + 1 : ℕ) : ℝ) = (k : ℝ) + (i : ℝ) + 1 by push_cast; ring,
        Real.rpow_neg hki.le, Real.rpow_add hki, Real.rpow_one, one_div_mul_one_div]
      simp [add_assoc]
    exact (htsum_eq ▸ hint).trans_eq heval
  have hbound : Summable (fun k : ℕ ↦
      (M * (1 - q) * p ^ q)⁻¹ * (1 / ((k : ℝ) + 1) ^ (1 + p * q))) :=
    (summable_one_div_nat_add_one_rpow (by nlinarith [hq.1] : 1 < 1 + p * q)).mul_left _
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hbound
  · have hpos := htail_pos (k + 1)
    have hd_pos : 0 < deriv (klPowerProfile M q) (∑' i, t (k + 1 + i) * ε (k + 1 + i)) := by
      rw [deriv_klPowerProfile hpos]
      exact mul_pos (mul_pos hM (sub_pos.2 hq.2)) (Real.rpow_pos_of_pos hpos (-q))
    exact mul_nonneg (by dsimp [t]; positivity) (inv_nonneg.2 hd_pos.le)
  · have hpos := htail_pos (k + 1)
    have hle := htail_le (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
    rw [deriv_klPowerProfile hpos, mul_inv_rev, Real.rpow_neg hpos.le, inv_inv]
    have hpow_le : (∑' i, t (k + 1 + i) * ε (k + 1 + i)) ^ q ≤
        (p * ((k + 1 : ℕ) : ℝ) ^ p)⁻¹ ^ q := Real.rpow_le_rpow hpos.le hle hq.1.le
    have hrhs_pow : (p * ((k + 1 : ℕ) : ℝ) ^ p)⁻¹ ^ q =
        p ^ (-q) * ((k + 1 : ℕ) : ℝ) ^ (-(p * q)) := by
      rw [Real.inv_rpow (by positivity), Real.mul_rpow hp.le (Real.rpow_nonneg hk1.le p),
        ← Real.rpow_mul hk1.le, Real.rpow_neg hp.le, Real.rpow_neg hk1.le, mul_inv]
    have ht_le : t (k + 1) ≤ (((k + 1 : ℕ) : ℝ))⁻¹ := by
      dsimp [t]; rw [one_div]; exact inv_anti₀ hk1 (by push_cast; linarith)
    have hC_nn : 0 ≤ (M * (1 - q))⁻¹ := inv_nonneg.2 (mul_pos hM (sub_pos.2 hq.2)).le
    have h1 : t (k + 1) * ((∑' i, t (k + 1 + i) * ε (k + 1 + i)) ^ q * (M * (1 - q))⁻¹) ≤
        (((k + 1 : ℕ) : ℝ))⁻¹ * ((p ^ (-q) * ((k + 1 : ℕ) : ℝ) ^ (-(p * q))) *
          (M * (1 - q))⁻¹) :=
      mul_le_mul ht_le (mul_le_mul_of_nonneg_right (hpow_le.trans_eq hrhs_pow) hC_nn)
        (by positivity) (by positivity)
    have hrhs_eq : (((k + 1 : ℕ) : ℝ))⁻¹ *
        ((p ^ (-q) * ((k + 1 : ℕ) : ℝ) ^ (-(p * q))) * (M * (1 - q))⁻¹) =
        (M * (1 - q) * p ^ q)⁻¹ * (1 / ((k : ℝ) + 1) ^ (1 + p * q)) := by
      have hk1_eq : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [hk1_eq, Real.rpow_neg hp.le, Real.rpow_neg hk_pos.le,
        Real.rpow_add hk_pos, Real.rpow_one]
      simp only [one_div, mul_inv_rev]; ring
    exact h1.trans_eq hrhs_eq

/-- Counterexample showing that `p = 0` (included in Section 3.2's `p ≥ 0` wording) fails
summability `∑ t_k ε_k < ∞` for `t k = 1 / (k + 1)` and `ε k = 1 / (k + 1) ^ p`. -/
theorem remark_e_3_p_zero_not_summable :
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ (0 : ℝ)
    ¬ Summable (fun k ↦ t k * ε k) := by
  intro t ε hsum
  apply not_summable_inv_nat_add_one
  refine hsum.congr fun k ↦ ?_
  dsimp [t, ε]
  rw [Real.rpow_zero, div_one, mul_one]

/-- Counterexample showing that the unshifted integral bound `∑_{i=1}^∞ 1 / i ^ (1 + p) ≤ 1 / p`
in Remark E.3 fails at `1`-based index `k = 1` for `p = 1`: `∑' i, 1 / (i + 1) ^ 2 ≥ 5 / 4 > 1`.
-/
theorem remark_e_3_k1_integral_counterexample :
    (1 : ℝ) / ((1 : ℝ) * (1 : ℝ) ^ (1 : ℝ)) < ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ ((1 : ℝ) + 1) := by
  have hs : Summable (fun i : ℕ ↦ 1 / ((i : ℝ) + 1) ^ ((1 : ℝ) + 1)) :=
    summable_one_div_nat_add_one_rpow (by norm_num)
  have hsum_le : ∑ i ∈ Finset.range 2, (1 / ((i : ℝ) + 1) ^ ((1 : ℝ) + 1)) ≤
      ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ ((1 : ℝ) + 1) :=
    hs.sum_le_tsum (Finset.range 2) fun i _ ↦ by positivity
  have hfin : (1 : ℝ) / ((1 : ℝ) * (1 : ℝ) ^ (1 : ℝ)) <
      ∑ i ∈ Finset.range 2, (1 / ((i : ℝ) + 1) ^ ((1 : ℝ) + 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  exact hfin.trans_le hsum_le

/-- **Non-vacuity witness for Corollary 3.5 and Theorem 3.3 (i)–(iii)**: on `ℝ²` with
`f z = (1 / 2) * ‖z‖ ^ 2`, `L = 1`, `t k = 1 / (k + 2)`, `ρ k = 1 / (k + 2) ^ 2`, and
`x₀ = 2 • e₀`, the generated `SAM` sequence satisfies all hypotheses of Corollary 3.5 and
Theorem 3.3 (i)–(iii) jointly, and converges to `0`. -/
theorem coro_general_nonvacuity_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ρ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
    let x := generateSAMSeq f t ρ x₀
    let d := fun k ↦ gradient f (x k)
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    let φ := klPowerProfile 2 (1 / 2)
    IsC1LipschitzGrad 1 f ∧ IsSAMSeq f t ρ x ∧ IsGeneralNormSAMSeq f t ρ d x ∧
      ¬ Summable t ∧ Antitone t ∧ Tendsto t atTop (𝓝 0) ∧
      Summable (fun k ↦ t k * ρ k) ∧
      Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / 1 : ℝ) : EReal) ∧
      BddBelow (Set.range (fun k ↦ f (x k))) ∧
      MapClusterPt xBar atTop x ∧ SatisfiesKLAtWith f xBar 1 φ ∧
      SatisfiesDesingularizingSumBound 1 φ ∧
      Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (1 * ρ (k + i))))⁻¹) ∧
      (∀ k, f xBar < f (x k)) ∧ Tendsto x atTop (𝓝 xBar) := by
  intro f t ρ x₀ x d xBar φ
  have hgrad_f : ∀ z : EuclideanSpace ℝ (Fin 2), gradient f z = z := fun z ↦ by
    have h : HasGradientAt f z z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp)
    exact h.gradient
  have hf_lip : IsC1LipschitzGrad 1 f := by
    rw [isC1LipschitzGrad_iff]
    refine ⟨zero_lt_one, contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ)), fun u v ↦ ?_⟩
    rw [hgrad_f u, hgrad_f v, one_mul]
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ by dsimp [ρ]; positivity
  have hSAM : IsSAMSeq f t ρ x :=
    isSAMSeq_generateSAMSeq f (fun k ↦ (ht_pos k).le) (fun k ↦ (hρ_pos k).le) x₀
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let r : ℕ → ℝ := fun k ↦ (2 - ∑ i ∈ Finset.range k, ρ i) / ((k : ℝ) + 1)
  have hsum_rho_lt : ∀ k, ∑ i ∈ Finset.range k, ρ i ≤ 1 - 1 / ((k : ℝ) + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hterm : ρ k ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        dsimp [ρ]; rw [div_sub_div _ _ hk1.ne' hk2.ne']
        rw [show (1 * ((k : ℝ) + 2) - ((k : ℝ) + 1) * 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
            1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by ring]
        exact one_div_le_one_div_of_le (mul_pos hk1 hk2) (by nlinarith)
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]; linarith
  have hr_pos : ∀ k : ℕ, 1 / ((k : ℝ) + 1) < r k := fun k ↦ by
    dsimp [r]
    have hlt := hsum_rho_lt k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ hk1, one_div, inv_mul_cancel₀ hk1.ne']
    linarith [one_div_pos.2 hk1]
  have hr_le : ∀ k, r k ≤ 2 / ((k : ℝ) + 1) := fun k ↦ by
    dsimp [r]
    have hnn : 0 ≤ ∑ i ∈ Finset.range k, ρ i := Finset.sum_nonneg fun i _ ↦ (hρ_pos i).le
    exact div_le_div_of_nonneg_right (by linarith) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  have hx_eq : ∀ k, x k = r k • e₀ := fun k ↦ by
    induction k with
    | zero => dsimp [x, r, x₀, e₀]; simp
    | succ k ih =>
      dsimp [x] at ih ⊢; rw [generateSAMSeq_succ, samStep_apply, ih, hgrad_f, hgrad_f]
      have hrk_pos : 0 < r k := lt_trans (by positivity) (hr_pos k)
      have hnorm_rk : ‖r k • e₀‖ = r k := by
        rw [norm_smul, Real.norm_of_nonneg hrk_pos.le, he₀, mul_one]
      rw [hnorm_rk, smul_smul, ← add_smul, smul_smul, ← sub_smul, div_mul_cancel₀ _ hrk_pos.ne']
      congr 1
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hr_rec : r (k + 1) = r k - t k * (r k + ρ k) := by
        dsimp [r, t]; rw [Finset.sum_range_succ]; push_cast; field_simp [hk1, hk2]; ring
      exact hr_rec.symm
  have hd_ne : ∀ k, d k ≠ 0 := fun k ↦ by
    dsimp [d]; rw [hgrad_f, hx_eq k]
    intro h0
    have hn : ‖r k • e₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (lt_trans (by positivity) (hr_pos k)).le, he₀, mul_one] at hn
    linarith [hr_pos k, (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
  have hgen : IsGeneralNormSAMSeq f t ρ d x := hSAM.isGeneralNormSAMSeq ht_pos hρ_pos hd_ne
  have ht_div : ¬ Summable t := fun hs ↦ not_summable_inv_nat_add_one
    ((summable_nat_add_iff 1).1 (hs.congr fun k ↦ by dsimp [t]; push_cast; ring))
  have ht_anti : Antitone t := fun i j hij ↦ by
    dsimp [t]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htρ_sum : Summable (fun k ↦ t k * ρ k) := by
    refine ((summable_nat_add_iff 1).2 (summable_one_div_nat_add_one_rpow
      (by norm_num : (1 : ℝ) < 3))).congr fun k ↦ ?_
    dsimp [t, ρ]; push_cast
    rw [show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]
  have hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / 1 : ℝ) : EReal) :=
    limsup_ereal_lt_of_eventually_le (by norm_num : (1 / 4 : ℝ) < 2 / 1)
      (Filter.Eventually.of_forall fun k ↦ by
        have hsq : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        dsimp [ρ]; exact one_div_le_one_div_of_le (by norm_num) hsq)
  have hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; dsimp [f]; positivity⟩
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (lt_trans (by positivity) (hr_pos k)).le) hr_le
      (by simpa [div_eq_mul_inv] using tendsto_inv_nat_add_one.const_mul 2)
  have hx_lim : Tendsto x atTop (𝓝 xBar) := by
    rw [show xBar = (0 : ℝ) • e₀ by simp [xBar]]
    exact (hr_lim.smul_const e₀).congr fun k ↦ (hx_eq k).symm
  have hKL : SatisfiesKLAtWith f xBar 1 φ := by
    refine satisfiesKLAtWith_iff.2 ⟨isDesingularizingOn_klPowerProfile zero_lt_one
      (by norm_num) ⟨by norm_num, by norm_num⟩, Set.univ, Filter.univ_mem, fun y _ hy_pos _ ↦ ?_⟩
    dsimp [f, xBar] at hy_pos ⊢
    have h0 : (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by simp
    rw [h0, sub_zero] at hy_pos ⊢
    dsimp [φ]; rw [deriv_klPowerProfile hy_pos, hgrad_f y]
    have hynz : ‖y‖ ≠ 0 := fun h ↦ by
      rw [h, sq, mul_zero, mul_zero] at hy_pos; exact lt_irrefl 0 hy_pos
    have hcalc : (2 : ℝ) * (1 - 1 / 2) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖y‖ =
        Real.sqrt 2 := by
      rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, one_mul,
        Real.rpow_neg hy_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (norm_nonneg y), one_div, Real.sqrt_inv, mul_inv, inv_inv]
      field_simp [hynz]
    rw [hcalc, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hdesing : SatisfiesDesingularizingSumBound 1 φ :=
    satisfiesDesingularizingSumBound_klPowerProfile (by norm_num) ⟨by norm_num, by norm_num⟩ 1
  have hsum_phi :
      Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (1 * ρ (k + i))))⁻¹) := by
    have hrem := (remark_kl_power_desingularizing_sum (M := 2) (q := 1 / 2) (p := 2)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)).2
    refine ((summable_nat_add_iff 1).2 hrem).congr fun k ↦ ?_
    have ht_eq : (1 : ℝ) / ((k + 1 : ℕ) + 1) = t k := by dsimp [t]; push_cast; ring
    have htsum_eq :
        (∑' i : ℕ, (1 / (((k + 1 + i : ℕ) : ℝ) + 1)) *
          (1 / (((k + 1 + i : ℕ) : ℝ) + 1) ^ (2 : ℝ))) =
        ∑' i : ℕ, t (k + i) * (1 * ρ (k + i)) := by
      refine tsum_congr fun i ↦ ?_
      dsimp [t, ρ]; push_cast
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    dsimp [φ]; rw [ht_eq, htsum_eq]
  have hf_gt : ∀ k, f xBar < f (x k) := fun k ↦ by
    dsimp [f, xBar]
    have h0 : (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by simp
    rw [h0, hx_eq k, norm_smul, Real.norm_of_nonneg (lt_trans (by positivity) (hr_pos k)).le,
      he₀, mul_one]
    have hrk : 0 < r k := lt_trans (by positivity) (hr_pos k)
    positivity
  exact ⟨hf_lip, hSAM, hgen, ht_div, ht_anti, ht_lim, htρ_sum, hρ_limsup, hf_bdd,
    hx_lim.mapClusterPt, hKL, hdesing, hsum_phi, hf_gt, hx_lim⟩

end Papers.arxiv_2401_08060
