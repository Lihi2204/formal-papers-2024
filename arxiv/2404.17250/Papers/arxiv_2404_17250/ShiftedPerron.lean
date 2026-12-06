module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import PaperLib.NumberTheory.LFunctions.DirichletLogDeriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Shifted Truncated Perron Bound for `-L'/L`

This module proves a uniform truncated Perron approximation for finite sums
`∑_{1 ≤ n ≤ Y} Λ(n) χ(n) n^{-σ - it}` in terms of the vertical segment integral of
`(-L'/L)(σ + c' + i(t + u)) * Y₀^{c' + iu} / (c' + iu)` at `Y₀ = ⌊Y⌋₊ + 1/2` and
`c' = 1 - σ + 1 / log Y₀`, used in Section 2 of Zhonghua Li and
Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the
$1$-Line* (`arXiv:2404.17250v1`).

## Main declarations

- `exists_shifted_perron_vonMangoldt_le`: uniform `O(Y^{-σ} (log Y)^2)` error bound for the
  shifted truncated Perron integral of `-L'/L`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 2, equation `\eqref{Perron}` (lines 255–265).

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2404_17250

private lemma summable_vonMangoldt_div_rpow {c : ℝ} (hc : 1 < c) :
    Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
  set eps : ℝ := (c - 1) / 2
  have heps : 0 < eps := by dsimp only [eps]; linarith
  refine ((Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + eps by linarith)).mul_left
    (1 / eps)).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [ArithmeticFunction.map_zero, CharP.cast_eq_zero, zero_div, one_div]; positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_le : Real.log (n : ℝ) ≤ (1 / eps) * (n : ℝ) ^ eps := by
      have h1 : eps * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ eps) := (Real.log_rpow hn_pos eps).symm
      have h2 : Real.log ((n : ℝ) ^ eps) ≤ (n : ℝ) ^ eps :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos eps)).trans (by linarith)
      rw [one_div, inv_mul_eq_div, le_div_iff₀' heps]; linarith
    calc (Λ n : ℝ) / (n : ℝ) ^ c
        ≤ Real.log (n : ℝ) / (n : ℝ) ^ c :=
          div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
      _ ≤ ((1 / eps) * (n : ℝ) ^ eps) / (n : ℝ) ^ c :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = (1 / eps) * (1 / (n : ℝ) ^ (1 + eps)) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
            one_div ((n : ℝ) ^ (1 + eps)), ← Real.rpow_neg hn_pos.le]
          congr 2; dsimp only [eps]; ring

private lemma exists_tsum_vonMangoldt_div_rpow_le :
    ∃ C_Λ : ℝ, 0 < C_Λ ∧ ∀ Y₀ : ℝ, (7 / 2 : ℝ) ≤ Y₀ →
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (1 + 1 / Real.log Y₀) ≤ C_Λ * Real.log Y₀ := by
  obtain ⟨C_Λ0, hΛ_pole⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  set C_Λ : ℝ := max C_Λ0 0 + 1
  refine ⟨C_Λ, by positivity, fun Y₀ hY₀ ↦ ?_⟩
  have hlogY₀_ge : 1 ≤ Real.log Y₀ := by
    have h1 : Real.exp 1 ≤ Y₀ := le_trans (by linarith [Real.exp_one_lt_d9]) hY₀
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogY₀_pos : 0 < Real.log Y₀ := by linarith
  set η : ℝ := 1 / Real.log Y₀
  have hη_pos : 0 < η := one_div_pos.mpr hlogY₀_pos
  have hη_le1 : η ≤ 1 := div_le_one_of_le₀ hlogY₀_ge hlogY₀_pos.le
  have hpole := hΛ_pole η hη_pos hη_le1
  have h1η : (1 : ℝ) < ((1 + η : ℝ) : ℂ).re := by simp [η, hlogY₀_pos]
  have hzeta_eq : -logDeriv riemannZeta ((1 + η : ℝ) : ℂ) =
      LSeries (fun n : ℕ ↦ (Λ n : ℂ)) ((1 + η : ℝ) : ℂ) := by
    have hL1 : ∀ z : ℂ, (1 : DirichletCharacter ℂ 1).LFunction z = riemannZeta z := fun z ↦
      congrFun (@DirichletCharacter.LFunction_modOne_eq 1) z
    have hlog := (1 : DirichletCharacter ℂ 1).logDeriv_LFunction_eq_neg_LSeries h1η
    rw [funext hL1] at hlog
    rw [hlog, neg_neg]
    refine tsum_congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn.ne', Pi.mul_apply, ArithmeticFunction.vonMangoldt_apply]
      have h1 : (1 : DirichletCharacter ℂ 1) n = 1 :=
        MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1))
      rw [h1, one_mul]
  have hre_LSeries : (-logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re =
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (1 + η) := by
    have hsum_real : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (1 + η) :=
      summable_vonMangoldt_div_rpow (by linarith)
    have hsum_cplx :
        Summable fun n : ℕ ↦ LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((1 + η : ℝ) : ℂ) n := by
      rw [← summable_norm_iff]
      refine hsum_real.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [LSeries.term_zero, ArithmeticFunction.map_zero]
      · rw [LSeries.norm_term_eq, ite_eq_right hn.ne',
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          ofReal_re]
    rw [hzeta_eq, LSeries, Complex.re_tsum hsum_cplx]
    refine tsum_congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero, ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      simp only [LSeries.term_of_ne_zero hn.ne', ArithmeticFunction.vonMangoldt_apply,
        ← ofReal_natCast, ← ofReal_cpow hn_pos.le, ← ofReal_div, ofReal_re]
  have hre_le : (-logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re - η⁻¹ ≤
      ‖-logDeriv riemannZeta (1 + (η : ℂ)) - (η : ℂ)⁻¹‖ := by
    have h1 : (-logDeriv riemannZeta (1 + (η : ℂ)) - (η : ℂ)⁻¹).re =
        (-logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re - η⁻¹ := by
      push_cast; simp
    rw [← h1]
    exact Complex.re_le_norm _
  have hη_inv : η⁻¹ = Real.log Y₀ := by simp [η]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log Y₀ := hlogY₀_ge
  have hC0 : C_Λ0 ≤ C_Λ - 1 := by simp [C_Λ]
  have hC1_nn : 0 ≤ C_Λ - 1 := by simp [C_Λ]
  have hbound1 : (-logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ Real.log Y₀ + C_Λ0 := by
    linarith [hpole, hre_le, hη_inv]
  have hbound2 : Real.log Y₀ + C_Λ0 ≤ C_Λ * Real.log Y₀ := by nlinarith
  exact hre_LSeries.symm.le.trans (hbound1.trans hbound2)

private lemma sum_inv_abs_half_int_le {Y₀ : ℝ} {m : ℕ} (hm3 : 3 ≤ m) (hY₀ : Y₀ = (m : ℝ) + 1 / 2) :
    ∑ n ∈ (Finset.Icc 1 (2 * m + 2)).filter
      (fun n : ℕ ↦ Y₀ / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y₀),
      (1 / |Y₀ - (n : ℝ)|) ≤ 12 * Real.log Y₀ := by
  have hm3_r : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm3
  have hY₀_lo : (7 / 2 : ℝ) ≤ Y₀ := by linarith
  have hY₀_pos : 0 < Y₀ := by linarith
  have hlogY₀_ge : 1 ≤ Real.log Y₀ := by
    have h1 : Real.exp 1 ≤ Y₀ := le_trans (by linarith [Real.exp_one_lt_d9]) hY₀_lo
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 2)).filter fun n : ℕ ↦
    Y₀ / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y₀
  have hsplit : S_near ⊆ Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m + 2) := fun n hn ↦ by
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
  have hharm : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1 / 2)) ≤ 2 + 2 * Real.log (N + 1) := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add]; positivity
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_add_one]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add]
        have : (1 : ℝ) ≤ Real.log 2 + Real.log 2 := by
          have h2 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
          have hlog4 := Real.log_le_log (Real.exp_pos 1) h2
          rw [Real.log_exp, show (4 : ℝ) = 2 * 2 by norm_num,
            Real.log_mul two_ne_zero two_ne_zero] at hlog4
          linarith
        linarith
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hk2_pos : (0 : ℝ) < (k : ℝ) + 1 + 1 := by linarith
        have hstep_log : 1 / ((k : ℝ) + 1 / 2) ≤
            2 * (Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1)) := by
          have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk2_pos hk_pos)
          rw [Real.log_div hk2_pos.ne' hk_pos.ne', inv_div] at h1
          have hdiff : 1 - ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) =
              1 / ((k : ℝ) + 2) := by
            field_simp [hk2_pos.ne']; ring
          rw [hdiff] at h1
          have hhalf : 1 / ((k : ℝ) + 1 / 2) ≤ 2 * (1 / ((k : ℝ) + 2)) := by
            rw [div_le_iff₀ (by linarith)]
            have : 2 * (1 / ((k : ℝ) + 2)) * ((k : ℝ) + 1 / 2) =
                (2 * (k : ℝ) + 1) / ((k : ℝ) + 2) := by ring
            rw [this, one_le_div (by linarith)]
            linarith
          linarith
        linarith
  have hleft : ∑ n ∈ Finset.Icc 1 m, (1 / |Y₀ - (n : ℝ)|) ≤ 6 * Real.log Y₀ := by
    have hbij : ∑ n ∈ Finset.Icc 1 m, (1 / |Y₀ - (n : ℝ)|) =
        ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1 / 2)) := by
      refine Finset.sum_nbij' (fun n ↦ m - n) (fun j ↦ m - j)
        (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun n hn ↦ by rw [Finset.mem_Icc] at hn; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
        (fun n hn ↦ ?_)
      have hn_le : n ≤ m := (Finset.mem_Icc.mp hn).2
      have hsub : Y₀ - (n : ℝ) = ((m - n : ℕ) : ℝ) + 1 / 2 := by
        rw [hY₀, Nat.cast_sub hn_le]; ring
      rw [hsub, abs_of_pos (by positivity)]
    rw [hbij]
    have hlogm1 : Real.log ((m : ℝ) + 1) ≤ Real.log Y₀ + 1 := by
      have h1 : (m : ℝ) + 1 ≤ 2 * Y₀ := by linarith
      calc Real.log ((m : ℝ) + 1) ≤ Real.log (2 * Y₀) := Real.log_le_log (by positivity) h1
        _ = Real.log 2 + Real.log Y₀ := Real.log_mul (by norm_num) hY₀_pos.ne'
        _ ≤ Real.log Y₀ + 1 := by linarith [Real.log_two_lt_d9]
    linarith [hharm m]
  have hright : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 2), (1 / |Y₀ - (n : ℝ)|) ≤ 6 * Real.log Y₀ := by
    have hbij : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 2), (1 / |Y₀ - (n : ℝ)|) =
        ∑ j ∈ Finset.range (m + 2), (1 / ((j : ℝ) + 1 / 2)) := by
      refine Finset.sum_nbij' (fun n ↦ n - (m + 1)) (fun j ↦ j + (m + 1))
        (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun n hn ↦ by rw [Finset.mem_Icc] at hn; omega)
        (fun j _ ↦ by omega)
        (fun n hn ↦ ?_)
      have hn_ge : m + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hsub : Y₀ - (n : ℝ) = -(((n - (m + 1) : ℕ) : ℝ) + 1 / 2) := by
        rw [hY₀, Nat.cast_sub hn_ge]; push_cast; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    rw [hbij]
    have hlogm3 : Real.log (((m + 2 : ℕ) : ℝ) + 1) ≤ Real.log Y₀ + 1 := by
      have h1 : ((m + 2 : ℕ) : ℝ) + 1 ≤ 2 * Y₀ := by push_cast; linarith
      calc Real.log (((m + 2 : ℕ) : ℝ) + 1) ≤ Real.log (2 * Y₀) :=
            Real.log_le_log (by positivity) h1
        _ = Real.log 2 + Real.log Y₀ := Real.log_mul (by norm_num) hY₀_pos.ne'
        _ ≤ Real.log Y₀ + 1 := by linarith [Real.log_two_lt_d9]
    linarith [hharm (m + 2)]
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m + 2)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  calc ∑ n ∈ S_near, (1 / |Y₀ - (n : ℝ)|)
      ≤ ∑ n ∈ Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m + 2), (1 / |Y₀ - (n : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ by positivity
    _ = (∑ n ∈ Finset.Icc 1 m, (1 / |Y₀ - (n : ℝ)|)) +
          ∑ n ∈ Finset.Icc (m + 1) (2 * m + 2), (1 / |Y₀ - (n : ℝ)|) :=
        Finset.sum_union hdisj
    _ ≤ 12 * Real.log Y₀ := by linarith

/-- Uniform shifted truncated Perron bound for `∑_{1 ≤ n ≤ Y} Λ(n) χ(n) n^{-σ - it}` at
`Y₀ = ⌊Y⌋₊ + 1/2` and `c' = 1 - σ + 1 / log Y₀`, valid for every Dirichlet character `χ`
(including the principal character modulo `1`), `Y ≥ 3`, and `0 < σ < 1`. -/
theorem exists_shifted_perron_vonMangoldt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {Y σ t : ℝ},
      3 ≤ Y → 0 < σ → σ < 1 →
      let Y₀ : ℝ := (⌊Y⌋₊ : ℝ) + 1 / 2
      let c' : ℝ := 1 - σ + 1 / Real.log Y₀
      ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (Λ n : ℂ) * χ n / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) -
        ((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ u in (-Y₀)..Y₀, (-logDeriv χ.LFunction (((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I)) *
            TauCeti.perronIntegrand Y₀ c' u)‖ ≤
        C * Y ^ (-σ) * (Real.log Y) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C_Λ, hC_Λ, hΛsum⟩ := exists_tsum_vonMangoldt_div_rpow_le
  set K : ℝ := 16 * Real.exp 1 * (4 / (π * Real.log 2) + 192 / π + C_Λ / (π * Real.log 2))
  refine ⟨K, by positivity, fun {q} _ χ {Y σ t} hY hσ0 hσ1 ↦ ?_⟩
  intro Y₀ c'
  set m : ℕ := ⌊Y⌋₊
  have hm3 : 3 ≤ m := Nat.le_floor (by exact_mod_cast hY)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY₀_lo : (7 / 2 : ℝ) ≤ Y₀ := by
    have hm3_r : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm3
    dsimp only [Y₀]; linarith
  have hY₀_pos : 0 < Y₀ := by linarith
  have hY₀_gt_Y_sub : Y - 1 / 2 ≤ Y₀ := by
    have : Y < (m : ℝ) + 1 := Nat.lt_floor_add_one Y
    dsimp only [Y₀]; linarith
  have hY₀_ge_half_Y : Y / 2 ≤ Y₀ := by linarith
  have hY₀_le_two_Y : Y₀ ≤ 2 * Y := by
    have : (m : ℝ) ≤ Y := Nat.floor_le (by linarith)
    dsimp only [Y₀]; linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogY₀_ge : 1 ≤ Real.log Y₀ := by
    have h1 : Real.exp 1 ≤ Y₀ := le_trans (by linarith [Real.exp_one_lt_d9]) hY₀_lo
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogY₀_pos : 0 < Real.log Y₀ := by linarith
  have hlogY₀_le : Real.log Y₀ ≤ 2 * Real.log Y := by
    have h1 : Real.log Y₀ ≤ Real.log (Y ^ 2) :=
      Real.log_le_log hY₀_pos (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  set c : ℝ := 1 + 1 / Real.log Y₀
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [one_div_pos.mpr hlogY₀_pos]
  have hc_le2 : c ≤ 2 := by
    have h1 : 1 / Real.log Y₀ ≤ 1 := div_le_one_of_le₀ hlogY₀_ge hlogY₀_pos.le
    dsimp only [c]; linarith
  have hc'_pos : 0 < c' := by dsimp only [c']; linarith [one_div_pos.mpr hlogY₀_pos]
  have hc'_le2 : c' ≤ 2 := by dsimp only [c']; linarith [hc_le2]
  have hY₀c : Y₀ ^ c = Y₀ * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hY₀_pos, Real.rpow_one, Real.rpow_def_of_pos hY₀_pos,
      mul_one_div_cancel hlogY₀_pos.ne']
  set s₀ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set f : ℕ → ℂ := fun n ↦ (Λ n : ℂ) * χ n / (n : ℂ) ^ s₀
  have hf0 : f 0 = 0 := by simp [f, ArithmeticFunction.map_zero]
  have hf_norm : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (Λ n : ℝ) * (n : ℝ) ^ (-σ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn, show s₀.re = σ by simp [s₀],
      Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
      (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le σ))
  have hf_sum : LSeriesSummable f (c' : ℂ) := by
    rw [LSeriesSummable, ← summable_norm_iff]
    refine (summable_vonMangoldt_div_rpow hc_gt1).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero, ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [LSeries.norm_term_eq, ite_eq_right hn.ne', Complex.ofReal_re]
      calc ‖f n‖ / (n : ℝ) ^ c' ≤ ((Λ n : ℝ) * (n : ℝ) ^ (-σ)) / (n : ℝ) ^ c' :=
            div_le_div_of_nonneg_right (hf_norm n hn) (Real.rpow_nonneg hn_pos.le c')
        _ = (Λ n : ℝ) / (n : ℝ) ^ c := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hn_pos.le,
              ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
            congr 2; dsimp only [c, c']; ring
  have hL_eq : ∀ u : ℝ,
      LSeries f ((c' : ℂ) + (u : ℂ) * I) =
        -logDeriv χ.LFunction (((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I) := fun u ↦ by
    set z : ℂ := ((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I
    have hz_re : 1 < z.re := by simp [z]; dsimp only [c'] at *; linarith [hc_gt1]
    have hlog := χ.logDeriv_LFunction_eq_neg_LSeries hz_re
    have hterm : ∀ n : ℕ, LSeries.term f ((c' : ℂ) + (u : ℂ) * I) n =
        LSeries.term (↗χ * ↗Λ) z n := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [LSeries.term_zero]
      · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne',
          Pi.mul_apply, mul_comm (↗χ n)]
        dsimp only [f]
        rw [div_div, ← Complex.cpow_add _ _ hn_ne]
        congr 2
        simp [s₀, z]; ring
    have htsum : LSeries f ((c' : ℂ) + (u : ℂ) * I) = LSeries (↗χ * ↗Λ) z :=
      tsum_congr hterm
    rw [htsum, hlog, neg_neg]
  have hperron := TauCeti.truncatedPerron_LSeries (f := f) hY₀_pos hc'_pos hY₀_pos.le hf_sum
  have hoff_any : ∀ n : ℕ, Y₀ ≠ (n : ℝ) := fun n hEq ↦ by
    dsimp only [Y₀] at hEq
    have h1 : (2 * m + 1 : ℕ) = 2 * n := by
      exact_mod_cast (by push_cast; linarith : ((2 * m + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ))
    omega
  have hoff : ∀ n : ℕ, f n ≠ 0 → Y₀ ≠ (n : ℝ) := fun n _ ↦ hoff_any n
  have hceil : ⌈Y₀⌉₊ = m + 1 := by
    rw [Nat.ceil_eq_iff (by omega : m + 1 ≠ 0)]
    dsimp only [Y₀]; push_cast; constructor <;> linarith
  have hIco : Finset.Ico 1 ⌈Y₀⌉₊ = Finset.Icc 1 m := by
    rw [hceil]; ext k; simp [Finset.mem_Ico, Finset.mem_Icc]
  have hstep := TauCeti.tsum_mul_perronStep_div f hoff
  rw [hIco] at hstep
  have hperron_diff :
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ u in (-Y₀)..Y₀, (-logDeriv χ.LFunction (((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I)) *
            TauCeti.perronIntegrand Y₀ c' u) -
        ∑ n ∈ Finset.Icc 1 m, f n‖ ≤
      ∑' n : ℕ, ‖f n‖ * ((Y₀ / (n : ℝ)) ^ c' / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|)) := by
    have hraw := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le hY₀_pos hc'_pos hY₀_pos hoff hf_sum
    rw [hIco] at hraw
    simpa only [← hL_eq] using hraw
  rw [norm_sub_rev]
  refine hperron_diff.trans ?_
  set M : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (Λ n : ℝ) * (n : ℝ) ^ (-σ) *
      ((Y₀ / (n : ℝ)) ^ c' / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|))
  have hterm_le : ∀ n : ℕ,
      ‖f n‖ * ((Y₀ / (n : ℝ)) ^ c' / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|)) ≤ M n := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [M, hf0]
    · simp only [M, hn.ne', ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (hf_norm n hn) (by positivity)
  have hM_eq : ∀ n : ℕ, 1 ≤ n →
      M n = Y₀ ^ (-σ) * ((Λ n : ℝ) * ((Y₀ / (n : ℝ)) ^ c / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|))) :=
    fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_ne : n ≠ 0 := by omega
      simp only [M, hn_ne, ↓reduceIte]
      rw [Real.div_rpow hY₀_pos.le hn_pos.le, Real.div_rpow hY₀_pos.le hn_pos.le]
      have hnum : Y₀ ^ (-σ) * Y₀ ^ c = Y₀ ^ c' := by
        rw [← Real.rpow_add hY₀_pos]; congr 1; dsimp only [c, c']; ring
      have hden : (n : ℝ) ^ (-σ) / (n : ℝ) ^ c' = 1 / (n : ℝ) ^ c := by
        rw [div_eq_mul_inv, one_div, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_add hn_pos]
        congr 1; dsimp only [c, c']; ring
      calc (Λ n : ℝ) * (n : ℝ) ^ (-σ) *
            (Y₀ ^ c' / (n : ℝ) ^ c' / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|))
          = Y₀ ^ c' * ((Λ n : ℝ) * ((n : ℝ) ^ (-σ) / (n : ℝ) ^ c') /
              (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|)) := by ring
        _ = (Y₀ ^ (-σ) * Y₀ ^ c) * ((Λ n : ℝ) * (1 / (n : ℝ) ^ c) /
              (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|)) := by rw [hnum, hden]
        _ = Y₀ ^ (-σ) * ((Λ n : ℝ) * ((Y₀ ^ c / (n : ℝ) ^ c) /
              (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|))) := by ring
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 2)).filter fun n ↦
    Y₀ / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y₀
  have hM_out : ∀ n : ℕ, n ∉ S_near →
      M n ≤ Y₀ ^ (-σ) * ((Y₀ * Real.exp 1 / (π * Y₀ * Real.log 2)) *
        ((Λ n : ℝ) / (n : ℝ) ^ c)) := fun n hn ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [M]
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hnot : ¬ (Y₀ / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y₀) := by
      intro h
      apply hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, ?_⟩, h⟩
      have hle_m : (n : ℝ) ≤ (2 * m + 2 : ℕ) := by
        dsimp only [Y₀] at h; push_cast; linarith [h.2]
      exact Nat.cast_le.mp hle_m
    have hlog_ge : Real.log 2 ≤ |Real.log (Y₀ / (n : ℝ))| := by
      rcases lt_or_ge (n : ℝ) (Y₀ / 2) with hlt | hge
      · have h2 : 2 ≤ Y₀ / (n : ℝ) := (le_div_iff₀ hn_rpos).mpr (by linarith)
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
      · have hgt : 2 * Y₀ < (n : ℝ) := by by_contra hle; exact hnot ⟨hge, le_of_not_gt hle⟩
        have h2 : 2 ≤ (n : ℝ) / Y₀ := (le_div_iff₀ hY₀_pos).mpr (by linarith)
        rw [show Real.log (Y₀ / (n : ℝ)) = -Real.log ((n : ℝ) / Y₀) by
              rw [← Real.log_inv, inv_div],
          abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
    rw [hM_eq n hn_pos, Real.div_rpow hY₀_pos.le hn_rpos.le, hY₀c]
    have hle1 : (Y₀ * Real.exp 1 / (n : ℝ) ^ c) / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|) ≤
        (Y₀ * Real.exp 1 / (n : ℝ) ^ c) / (π * Y₀ * Real.log 2) := by gcongr
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hY₀_pos.le _)
    exact (mul_le_mul_of_nonneg_left hle1 ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)
  have hLsum : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c :=
    summable_vonMangoldt_div_rpow hc_gt1
  have hfin : Summable fun n : ℕ ↦ if n ∈ S_near then M n else 0 :=
    summable_of_ne_finset_zero (s := S_near) fun n hn ↦ by simp [hn]
  have hM_sum : Summable M :=
    Summable.of_nonneg_of_le (fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [M]
      · simp only [M, hn.ne', ↓reduceIte]; positivity)
      (fun n ↦ by
        by_cases hn : n ∈ S_near
        · simp only [hn, ↓reduceIte]
          exact le_add_of_nonneg_left (by positivity)
        · simp only [hn, ↓reduceIte, add_zero]; exact hM_out n hn)
      ((hLsum.mul_left (Y₀ * Real.exp 1 / (π * Y₀ * Real.log 2))).mul_left (Y₀ ^ (-σ)) |>.add hfin)
  have hLHS_sum : Summable fun n : ℕ ↦
      ‖f n‖ * ((Y₀ / (n : ℝ)) ^ c' / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hM_sum
  have hM_split : ∑' n : ℕ, M n ≤ (∑ n ∈ S_near, M n) +
      Y₀ ^ (-σ) * ((Y₀ * Real.exp 1 / (π * Y₀ * Real.log 2)) *
        ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c) := by
    have hcomp : Summable fun n : ℕ ↦ if n ∈ S_near then 0 else M n :=
      (hM_sum.sub hfin).congr fun n ↦ by by_cases hn : n ∈ S_near <;> simp [hn]
    have hpart : ∑' n : ℕ, M n =
        (∑ n ∈ S_near, M n) + ∑' n : ℕ, (if n ∈ S_near then 0 else M n) := by
      have hite : ∑ n ∈ S_near, M n = ∑' n : ℕ, if n ∈ S_near then M n else 0 := by
        rw [tsum_eq_sum (s := S_near) (fun n hn ↦ by simp [hn])]
        exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
      rw [hite, ← hfin.tsum_add hcomp]
      exact tsum_congr fun n ↦ by by_cases hn : n ∈ S_near <;> simp [hn]
    rw [hpart]; gcongr; rw [← tsum_mul_left, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hcomp ((hLsum.mul_left _).mul_left _)
    by_cases hn : n ∈ S_near
    · simp only [hn, ↓reduceIte]; positivity
    · simp only [hn, ↓reduceIte]; exact hM_out n hn
  have hnear_bd : ∑ n ∈ S_near, M n ≤
      Y₀ ^ (-σ) * ((192 * Real.exp 1 / π) * (Real.log Y₀) ^ 2) := by
    have hS_sub : S_near ⊆ Finset.Icc 1 (2 * m + 2) := Finset.filter_subset _ _
    have hS_term : ∀ n ∈ S_near,
        M n ≤ Y₀ ^ (-σ) * ((16 * Real.exp 1 * Real.log Y₀ / π) * (1 / |Y₀ - (n : ℝ)|)) := by
      intro n hn
      obtain ⟨hIcc, hlo, hhi⟩ := Finset.mem_filter.mp hn
      have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hΛ : (Λ n : ℝ) ≤ 2 * Real.log Y₀ :=
        ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log hn_rpos hhi).trans
          (by rw [Real.log_mul (by norm_num) hY₀_pos.ne']; linarith [Real.log_two_lt_d9]))
      have hyn : (Y₀ / (n : ℝ)) ^ c ≤ 4 * Real.exp 1 := by
        have h1 : Y₀ / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_rpos).mpr (by linarith)
        calc (Y₀ / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
              Real.rpow_le_rpow (by positivity) h1 (zero_le_one.trans hc_gt1.le)
          _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc_le2
          _ = 4 := by norm_num
          _ ≤ 4 * Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
      have habs_pos : 0 < |Y₀ - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hoff_any n))
      have hlog_lo : |Y₀ - (n : ℝ)| / (2 * Y₀) ≤ |Real.log (Y₀ / (n : ℝ))| := by
        rcases le_or_gt (n : ℝ) Y₀ with hle | hgt
        · have hy1 : 1 ≤ Y₀ / (n : ℝ) := (one_le_div hn_rpos).mpr hle
          have hsub_nn : 0 ≤ Y₀ - (n : ℝ) := sub_nonneg.mpr hle
          rw [abs_of_nonneg (Real.log_nonneg hy1), abs_of_nonneg hsub_nn]
          have hinv : 1 - (n : ℝ) / Y₀ ≤ Real.log (Y₀ / (n : ℝ)) := by
            have := Real.one_sub_inv_le_log_of_pos (div_pos hY₀_pos hn_rpos)
            rwa [inv_div] at this
          have hdiv : (Y₀ - (n : ℝ)) / (2 * Y₀) ≤ 1 - (n : ℝ) / Y₀ := by
            rw [one_sub_div hY₀_pos.ne']
            exact div_le_div_of_nonneg_left hsub_nn hY₀_pos (by linarith)
          linarith
        · have hy1 : Y₀ / (n : ℝ) < 1 := (div_lt_one hn_rpos).mpr hgt
          have hsub_neg : Y₀ - (n : ℝ) < 0 := sub_neg.mpr hgt
          rw [abs_of_neg (Real.log_neg (div_pos hY₀_pos hn_rpos) hy1), abs_of_neg hsub_neg,
            ← Real.log_inv, inv_div]
          have hinv : 1 - Y₀ / (n : ℝ) ≤ Real.log ((n : ℝ) / Y₀) := by
            have := Real.one_sub_inv_le_log_of_pos (div_pos hn_rpos hY₀_pos)
            rwa [inv_div] at this
          have hdiv : -(Y₀ - (n : ℝ)) / (2 * Y₀) ≤ 1 - Y₀ / (n : ℝ) := by
            rw [one_sub_div hn_rpos.ne', show -(Y₀ - (n : ℝ)) = (n : ℝ) - Y₀ by ring]
            exact div_le_div_of_nonneg_left (by linarith) hn_rpos (by linarith)
          linarith
      rw [hM_eq n hn_pos]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hY₀_pos.le _)
      calc (Λ n : ℝ) * ((Y₀ / (n : ℝ)) ^ c / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|))
          ≤ (2 * Real.log Y₀) * ((4 * Real.exp 1) / (π * Y₀ * (|Y₀ - (n : ℝ)| / (2 * Y₀)))) :=
            mul_le_mul hΛ (div_le_div₀ (by positivity) hyn (by positivity) (by gcongr))
              (by positivity) (by positivity)
        _ = (16 * Real.exp 1 * Real.log Y₀ / π) * (1 / |Y₀ - (n : ℝ)|) := by
            field_simp [Real.pi_ne_zero, hY₀_pos.ne', habs_pos.ne']; ring
    have hinv_sum : ∑ n ∈ S_near, (1 / |Y₀ - (n : ℝ)|) ≤ 12 * Real.log Y₀ :=
      sum_inv_abs_half_int_le hm3 rfl
    calc ∑ n ∈ S_near, M n
        ≤ ∑ n ∈ S_near,
            Y₀ ^ (-σ) * ((16 * Real.exp 1 * Real.log Y₀ / π) * (1 / |Y₀ - (n : ℝ)|)) :=
          Finset.sum_le_sum hS_term
      _ = Y₀ ^ (-σ) * ((16 * Real.exp 1 * Real.log Y₀ / π) *
            ∑ n ∈ S_near, (1 / |Y₀ - (n : ℝ)|)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Y₀ ^ (-σ) * ((16 * Real.exp 1 * Real.log Y₀ / π) * (12 * Real.log Y₀)) := by gcongr
      _ = Y₀ ^ (-σ) * ((192 * Real.exp 1 / π) * (Real.log Y₀) ^ 2) := by ring
  have htail_bd : Y₀ ^ (-σ) * ((Y₀ * Real.exp 1 / (π * Y₀ * Real.log 2)) *
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c) ≤
      Y₀ ^ (-σ) * ((Real.exp 1 * C_Λ / (π * Real.log 2)) * (Real.log Y₀) ^ 2) := by
    have hΛ := hΛsum Y₀ hY₀_lo
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hY₀_pos.le _)
    calc (Y₀ * Real.exp 1 / (π * Y₀ * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c
        ≤ (Y₀ * Real.exp 1 / (π * Y₀ * Real.log 2)) * (C_Λ * Real.log Y₀) * 1 := by
          rw [mul_one]; gcongr
      _ ≤ (Y₀ * Real.exp 1 / (π * Y₀ * Real.log 2)) * (C_Λ * Real.log Y₀) *
            Real.log Y₀ := by gcongr
      _ = (Real.exp 1 * C_Λ / (π * Real.log 2)) * (Real.log Y₀) ^ 2 := by
          field_simp [hY₀_pos.ne', Real.pi_ne_zero, hlog2.ne']
  have hY₀_rpow_le : Y₀ ^ (-σ) ≤ 2 * Y ^ (-σ) := by
    have hY_pos : 0 < Y := by linarith
    have hYσ_pos : 0 < Y ^ σ := Real.rpow_pos_of_pos hY_pos σ
    have hY₀σ_nn : 0 ≤ Y₀ ^ σ := Real.rpow_nonneg hY₀_pos.le σ
    have h1 : (Y / 2) ^ σ ≤ Y₀ ^ σ := Real.rpow_le_rpow (by positivity) hY₀_ge_half_Y hσ0.le
    rw [Real.div_rpow hY_pos.le zero_le_two] at h1
    have h2 : (2 : ℝ) ^ σ ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hσ1.le).trans_eq (Real.rpow_one 2)
    have h3 : Y ^ σ ≤ 2 * Y₀ ^ σ := by
      have hmul : Y ^ σ ≤ Y₀ ^ σ * (2 : ℝ) ^ σ := (div_le_iff₀ (by positivity)).mp h1
      nlinarith
    rw [Real.rpow_neg hY₀_pos.le, Real.rpow_neg hY_pos.le]
    have hinv : (2 * Y₀ ^ σ)⁻¹ ≤ (Y ^ σ)⁻¹ := inv_anti₀ hYσ_pos h3
    rw [mul_inv] at hinv
    linarith
  calc ∑' n : ℕ, ‖f n‖ * ((Y₀ / (n : ℝ)) ^ c' / (π * Y₀ * |Real.log (Y₀ / (n : ℝ))|))
      ≤ ∑' n : ℕ, M n := hLHS_sum.tsum_le_tsum hterm_le hM_sum
    _ ≤ Y₀ ^ (-σ) * ((192 * Real.exp 1 / π + Real.exp 1 * C_Λ / (π * Real.log 2)) *
          (Real.log Y₀) ^ 2) := by linarith [hM_split, hnear_bd, htail_bd]
    _ ≤ (2 * Y ^ (-σ)) * ((192 * Real.exp 1 / π + Real.exp 1 * C_Λ / (π * Real.log 2)) *
          (2 * Real.log Y) ^ 2) := by gcongr
    _ ≤ K * Y ^ (-σ) * (Real.log Y) ^ 2 := by
        dsimp only [K]
        have hpos : 0 ≤ Y ^ (-σ) * (Real.log Y) ^ 2 := by positivity
        have hterm_nn : 0 ≤ Real.exp 1 / (π * Real.log 2) := by positivity
        have hA_nn : 0 ≤ 192 * Real.exp 1 / π + Real.exp 1 * C_Λ / (π * Real.log 2) := by
          positivity
        have hcoeff :
            8 * (192 * Real.exp 1 / π + Real.exp 1 * C_Λ / (π * Real.log 2)) ≤
              16 * Real.exp 1 * (4 / (π * Real.log 2) + 192 / π + C_Λ / (π * Real.log 2)) := by
          have hid :
              16 * Real.exp 1 * (4 / (π * Real.log 2) + 192 / π + C_Λ / (π * Real.log 2)) -
                8 * (192 * Real.exp 1 / π + Real.exp 1 * C_Λ / (π * Real.log 2)) =
              64 * (Real.exp 1 / (π * Real.log 2)) + 8 * (192 * Real.exp 1 / π +
                Real.exp 1 * C_Λ / (π * Real.log 2)) := by ring
          linarith
        calc (2 * Y ^ (-σ)) * ((192 * Real.exp 1 / π + Real.exp 1 * C_Λ / (π * Real.log 2)) *
              (2 * Real.log Y) ^ 2)
            = (8 * (192 * Real.exp 1 / π + Real.exp 1 * C_Λ / (π * Real.log 2))) *
                (Y ^ (-σ) * (Real.log Y) ^ 2) := by ring
          _ ≤ (16 * Real.exp 1 * (4 / (π * Real.log 2) + 192 / π + C_Λ / (π * Real.log 2))) *
                (Y ^ (-σ) * (Real.log Y) ^ 2) := by gcongr
          _ = 16 * Real.exp 1 * (4 / (π * Real.log 2) + 192 / π + C_Λ / (π * Real.log 2)) *
                Y ^ (-σ) * (Real.log Y) ^ 2 := by ring

end Papers.arxiv_2404_17250
