module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Papers.arxiv_2409_13368.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Truncated Explicit Formula for `ψ(x)` on `[m + 1/4, m + 3/4]` with Height `T ≤ x²`

This module formalizes the truncated Riemann–von Mangoldt explicit formula for `ψ(x)` on
`[m + 1/4, m + 3/4]` with truncation height `T ≤ x²` and error `O(x (log x)² / T + log x)`
used in Thi Thu Nguyen, *Goldbach representations with several primes* (`arXiv:2409.13368v1`,
§2.3 & §4):

* `exists_psi_truncated_explicit_formula_interval` and
  `exists_psi_truncated_explicit_formula_sq`: contour-integration proof via Perron's formula on a
  rectangle `[-1/2, 1 + 1/log x] × [-T', T']` avoiding zeros of `ζ`.

* **Source correspondence** (`arXiv:2409.13368v1`): §2.3 and §4 truncated explicit formula for
  `ψ(x)` (Davenport / Goldston–Yang prerequisite for Lemma `\label{EX}`).
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2409_13368

private lemma LSeriesSummable_vonMangoldt_ofReal {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Λ n : ℂ)) s := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  simpa only [LSeriesSummable, LSeries.term] using h

private lemma LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [logDeriv_apply, ← neg_div]
  simpa only [LSeries] using h

private lemma abs_sub_div_le_abs_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hhi : y ≤ 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases le_or_gt y x with hle | hgt
  · have h1 : 1 ≤ x / y := (one_le_div hy).mpr hle
    have hlog : 1 - y / x ≤ Real.log (x / y) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
      rwa [inv_div] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (x - y) / (2 * x) ≤ 1 - y / x := by
      rw [show 1 - y / x = (x - y) / x by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    linarith
  · have h1 : 1 ≤ y / x := (one_le_div hx).mpr hgt.le
    have hlog : 1 - x / y ≤ Real.log (y / x) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
      rwa [inv_div] at h
    have hlog_neg : Real.log (x / y) = -Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [abs_of_neg (by linarith), hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (y - x) / (2 * x) ≤ 1 - x / y := by
      rw [show 1 - x / y = (y - x) / y by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hy hhi
    have hneg_eq : -(x - y) / (2 * x) = (y - x) / (2 * x) := by ring
    linarith

private lemma exists_perron_vonMangoldt_error_le' :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (x T : ℝ), 2 ≤ m → (m : ℝ) + 1 / 4 ≤ x →
      x ≤ (m : ℝ) + 3 / 4 → 2 ≤ T →
      let c : ℝ := 1 + 1 / Real.log x
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
            TauCeti.perronIntegrand x c t) - (Chebyshev.psi x : ℂ)‖ ≤
        C * (x * (Real.log x) ^ 2 / T) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_tail : ℝ := Real.exp 1 * (2 / Real.log 2 + |C₀| / Real.log 2) /
      (π * (Real.log 2) ^ 2)
  set C_near : ℝ := (2 : ℝ) ^ (1 + 1 / Real.log 2) * (128 / π) * (1 + 1 / Real.log 2)
  refine ⟨C_tail + C_near, by positivity, fun m x T hm hx_lo hx_hi hT ↦ ?_⟩
  have hx2 : 2 ≤ x := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_pos : 0 < c := by linarith
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hLsum : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (c : ℂ) :=
    LSeriesSummable_vonMangoldt_ofReal (by simpa using hc_gt1)
  have hoff : ∀ n : ℕ, (Λ n : ℂ) ≠ 0 → x ≠ (n : ℝ) := by
    intro n _ hEq
    have h1 : (m : ℝ) < x := by linarith
    have h2 : x < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [hEq] at h1 h2
    have h1' : m < n := Nat.cast_lt.mp h1
    have h2' : n < m + 1 := Nat.cast_lt.mp h2
    omega
  have hfloor : ⌊x⌋₊ = m := by
    rw [Nat.floor_eq_iff hx_pos.le]
    exact ⟨by linarith, by linarith⟩
  have hceil : ⌈x⌉₊ = m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m)]
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hpsi_eq : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, (Λ n : ℂ) = (Chebyshev.psi x : ℂ) := by
    rw [Chebyshev.psi, hfloor, hceil, Complex.ofReal_sum]
    have hset : Finset.Ico 1 (m + 1) = Finset.Ioc 0 m := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    rw [hset]
  have hper := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le
    (f := fun n ↦ (Λ n : ℂ)) (T := T) hx_pos hc_pos (by linarith) hoff hLsum
  rw [hpsi_eq] at hper
  have hint_eq : (∫ t in (-T)..T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x c t) =
      ∫ t in (-T)..T, LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
        TauCeti.perronIntegrand x c t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [LSeries_vonMangoldt_eq_neg_logDeriv (by simp [hc_gt1])]
  dsimp only
  rw [hint_eq]
  refine hper.trans ?_
  set g : ℕ → ℝ := fun n ↦ ‖(Λ n : ℂ)‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by dsimp only [g]; positivity
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 1)).filter fun n ↦
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hLsum_real : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
    refine hLsum.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_re]
  have htsum_Λ : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤
      (2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x := by
    have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) =
        ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]
      congr 1 with n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, ArithmeticFunction.map_zero]
      · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
        congr 1
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hre : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c = (-logDeriv riemannZeta (c : ℂ)).re := by
      have h := congrArg Complex.re
        (LSeries_vonMangoldt_eq_neg_logDeriv (s := (c : ℂ)) (by simpa using hc_gt1))
      rw [hL_eq, Complex.ofReal_re] at h
      exact h
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
    have hC0_le : C₀ ≤ |C₀| / Real.log 2 * Real.log x := by
      calc C₀ ≤ |C₀| := le_abs_self _
        _ = |C₀| * 1 := (mul_one _).symm
        _ ≤ |C₀| * ((1 / Real.log 2) * Real.log x) := by gcongr
        _ = |C₀| / Real.log 2 * Real.log x := by ring
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h
        _ = 1 := Real.log_exp 1
    by_cases hη : 1 / Real.log x ≤ 1
    · rw [hre]
      have hbd := hC₀ (1 / Real.log x) (div_pos one_pos hlogx_pos) hη
      have hcast_c : (c : ℂ) = 1 + ((1 / Real.log x : ℝ) : ℂ) := by
        dsimp only [c]; push_cast; ring
      rw [hcast_c]
      have htri : ‖-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ))‖ ≤
          ‖((1 / Real.log x : ℝ) : ℂ)⁻¹‖ + C₀ := by
        have h := norm_add_le (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ)) -
          ((1 / Real.log x : ℝ) : ℂ)⁻¹) ((1 / Real.log x : ℝ) : ℂ)⁻¹
        rw [sub_add_cancel] at h
        linarith
      have hnorm_inv : ‖((1 / Real.log x : ℝ) : ℂ)⁻¹‖ = Real.log x := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hlogx_pos), one_div, inv_inv]
      have h1 : (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ))).re ≤ Real.log x + C₀ :=
        (Complex.re_le_norm _).trans (by linarith)
      have hlogx_le : Real.log x ≤ (2 / Real.log 2) * Real.log x := by
        have : (1 : ℝ) ≤ 2 / Real.log 2 := by rw [one_le_div hlog2]; linarith
        nlinarith
      linarith
    · push Not at hη
      have hc2 : 2 ≤ c := by dsimp only [c]; linarith
      have hsum2 : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
        have h2 := LSeriesSummable_vonMangoldt_ofReal (s := (2 : ℂ)) (by norm_num)
        refine h2.norm.congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [ArithmeticFunction.map_zero]
        · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.re_ofNat]
      have hle2 : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
        refine hLsum_real.tsum_le_tsum (fun n ↦ ?_) hsum2
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [ArithmeticFunction.map_zero]
        · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          gcongr
      have hL2 : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) = (-logDeriv riemannZeta 2).re := by
        have hL_eq2 : LSeries (fun n ↦ (Λ n : ℂ)) (2 : ℂ) =
            ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) := by
          rw [LSeries, Complex.ofReal_tsum]
          congr 1 with n
          rcases eq_or_ne n 0 with rfl | hn
          · simp [LSeries.term, ArithmeticFunction.map_zero]
          · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
            congr 1
            rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
              Complex.ofReal_ofNat]
        have := congrArg Complex.re (LSeries_vonMangoldt_eq_neg_logDeriv (s := 2) (by norm_num))
        rw [hL_eq2, Complex.ofReal_re] at this
        exact this
      have hbd1 := hC₀ 1 zero_lt_one le_rfl
      have h2eq : (2 : ℂ) = 1 + ((1 : ℝ) : ℂ) := by norm_num
      rw [← h2eq, Complex.ofReal_one, inv_one] at hbd1
      have hnorm2 : ‖-logDeriv riemannZeta 2‖ ≤ 1 + C₀ := by
        have h := norm_add_le (-logDeriv riemannZeta 2 - 1) 1
        rw [sub_add_cancel, norm_one] at h
        linarith
      have hle_re : (-logDeriv riemannZeta 2).re ≤ 1 + C₀ :=
        (Complex.re_le_norm _).trans hnorm2
      have h2_le : (1 : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
        calc (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := h1_le
          _ ≤ (2 / Real.log 2) * Real.log x := by gcongr; norm_num
      linarith
  have hg_out : ∀ n : ℕ, n ∉ S_near →
      g n ≤ (x * Real.exp 1 / (π * T * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [g, ArithmeticFunction.map_zero]
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
      have hnot : ¬ (x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) := by
        intro h
        apply hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, ?_⟩, h⟩
        have h2x : 2 * x < ((2 * m + 2 : ℕ) : ℝ) := by push_cast; linarith
        have hlt : n < 2 * m + 2 := Nat.cast_lt.mp (h.2.trans_lt h2x)
        omega
      rcases lt_or_ge (n : ℝ) (x / 2) with hlt | hge
      · have h2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_rpos).mpr (by linarith)
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
      · have hgt : 2 * x < (n : ℝ) := by
          by_contra hle; push Not at hle; exact hnot ⟨hge, hle⟩
        have h2 : 2 ≤ (n : ℝ) / x := (le_div_iff₀ hx_pos).mpr (by linarith)
        have hneg : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.div_rpow hx_pos.le hn_rpos.le, hxc]
    have hle1 : (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * |Real.log (x / (n : ℝ))|) ≤
        (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * Real.log 2) := by gcongr
    have hmul : (Λ n : ℝ) * ((x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * |Real.log (x / (n : ℝ))|)) ≤
        (Λ n : ℝ) * ((x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hle1 ArithmeticFunction.vonMangoldt_nonneg
    exact hmul.trans_eq (by ring)
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nn (fun n ↦ ?_)
      ((hLsum_real.mul_left (x * Real.exp 1 / (π * T * Real.log 2))).add
        (summable_of_ne_finset_zero (s := S_near) (f := fun n ↦ if n ∈ S_near then g n else 0)
          fun n hn ↦ by simp [hn]))
    by_cases hn : n ∈ S_near
    · simp only [hn, ↓reduceIte]
      have h1 : 0 ≤ (x * Real.exp 1 / (π * T * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
        have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
      linarith
    · simp only [hn, ↓reduceIte, add_zero]
      exact hg_out n hn
  have hg_split : ∑' n : ℕ, g n ≤
      (∑ n ∈ S_near, g n) +
      (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := by
    have hpart : ∑' n : ℕ, g n =
        (∑ n ∈ S_near, g n) + ∑' n : ℕ, (if n ∈ S_near then 0 else g n) := by
      have hfin : Summable fun n : ℕ ↦ if n ∈ S_near then g n else 0 :=
        summable_of_ne_finset_zero (s := S_near) fun n hn ↦ by simp [hn]
      have hcomp : Summable fun n : ℕ ↦ if n ∈ S_near then 0 else g n := by
        refine (hg_sum.sub hfin).congr fun n ↦ ?_
        by_cases hn : n ∈ S_near <;> simp [hn]
      have hsum_ite : ∑ n ∈ S_near, g n = ∑' n : ℕ, if n ∈ S_near then g n else 0 := by
        rw [tsum_eq_sum (s := S_near) (fun n hn ↦ by simp [hn])]
        exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
      rw [hsum_ite, ← hfin.tsum_add hcomp]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n ∈ S_near <;> simp [hn]
    rw [hpart]
    gcongr
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ (hLsum_real.mul_left _)
    · by_cases hn : n ∈ S_near
      · simp only [hn, ↓reduceIte]
        have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
      · simp only [hn, ↓reduceIte]
        exact hg_out n hn
    · refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact le_rfl; exact hg_nn n])
        (fun n ↦ by split_ifs <;> [exact hg_nn n; exact le_rfl]) hg_sum
  have htail_bd : (x * Real.exp 1 / (π * T * Real.log 2)) *
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_tail * (x * (Real.log x) ^ 2 / T) := by
    have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    calc (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c
        ≤ (x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x) := by gcongr
      _ = (x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x) * 1 := (mul_one _).symm
      _ ≤ (x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x) * (Real.log x / Real.log 2) := by
              gcongr
      _ = C_tail * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_tail]; ring
  have hnear_bd : ∑ n ∈ S_near, g n ≤ C_near * (x * (Real.log x) ^ 2 / T) := by
    have hterm : ∀ n ∈ S_near, g n ≤
        ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
          (1 / |x - (n : ℝ)|) := by
      intro n hn
      obtain ⟨hIcc, hlo, hhi⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hΛ_le : (Λ n : ℝ) ≤ 2 * Real.log x := by
        calc (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (2 * x) := Real.log_le_log hn_rpos hhi
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have hxn_le : (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) := by
        have h2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_rpos).mpr (by linarith)
        calc (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
                Real.rpow_le_rpow (div_nonneg hx_pos.le hn_rpos.le) h2 hc_pos.le
          _ ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hc_le
      have hlog_lo : |x - (n : ℝ)| / (2 * x) ≤ |Real.log (x / (n : ℝ))| :=
        abs_sub_div_le_abs_log_div hx_pos hn_rpos hhi
      have habs_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by
        intro hEq
        have h1 : (m : ℝ) < (n : ℝ) := by linarith
        have h2 : (n : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h1' : m < n := Nat.cast_lt.mp h1
        have h2' : n < m + 1 := Nat.cast_lt.mp h2
        omega))
      dsimp only [g]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hdiv_le : (x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|) ≤
          (2 : ℝ) ^ (1 + 1 / Real.log 2) / (π * T * (|x - (n : ℝ)| / (2 * x))) := by
        refine div_le_div₀ (by positivity) hxn_le (by positivity) (by gcongr)
      calc (Λ n : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ (2 * Real.log x) * ((2 : ℝ) ^ (1 + 1 / Real.log 2) /
              (π * T * (|x - (n : ℝ)| / (2 * x)))) :=
            mul_le_mul hΛ_le hdiv_le (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
              (1 / |x - (n : ℝ)|) := by field_simp; ring
    have hharm : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log N := by
      intro N hN
      induction N with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp)]
          have hih := ih hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
            rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
            have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
            rw [inv_div] at h1
            have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
              push_cast; field_simp; ring
            linarith
          linarith
    have hinv_sum : ∑ n ∈ S_near, (1 : ℝ) / |x - (n : ℝ)| ≤
        32 * (1 + 1 / Real.log 2) * Real.log x := by
      have hsub_Icc : S_near ⊆ Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m + 1) := by
        intro n hn
        have hmem := (Finset.mem_filter.mp hn).1
        rw [Finset.mem_Icc] at hmem
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m + 1)) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      have hle1 : ∑ n ∈ S_near, (1 : ℝ) / |x - (n : ℝ)| ≤
          (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)|) +
          (∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)|) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ ↦ by positivity)).trans_eq
          (Finset.sum_union hdisj)
      have hleft : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)| ≤
          4 * (1 + Real.log (m : ℝ)) := by
        have hre : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)| ≤
            ∑ k ∈ Finset.Icc 1 m, (4 : ℝ) / (k : ℝ) := by
          have hbij : ∑ n ∈ Finset.Icc 1 m, (4 : ℝ) / ((m + 1 - n : ℕ) : ℝ) =
              ∑ k ∈ Finset.Icc 1 m, (4 : ℝ) / (k : ℝ) := by
            refine Finset.sum_nbij (fun n ↦ m + 1 - n) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
              (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
            · rw [Finset.mem_Icc] at hn ⊢; omega
            · rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at h; omega
            · rw [Finset.mem_coe, Finset.mem_Icc] at hk
              exact ⟨m + 1 - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
                by dsimp only; omega⟩
          rw [← hbij]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hdiff : ((m + 1 - n : ℕ) : ℝ) / 4 ≤ |x - (n : ℝ)| := by
            have hcast : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 - (n : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn.2
            rw [hcast, abs_of_pos (by linarith)]
            linarith
          have hpos_k : (0 : ℝ) < ((m + 1 - n : ℕ) : ℝ) / 4 := by
            have : (1 : ℝ) ≤ ((m + 1 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1 - n)
            linarith
          calc (1 : ℝ) / |x - (n : ℝ)| ≤ 1 / (((m + 1 - n : ℕ) : ℝ) / 4) :=
                  div_le_div_of_nonneg_left zero_le_one hpos_k hdiff
            _ = 4 / ((m + 1 - n : ℕ) : ℝ) := by ring
        calc ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 1 m, (4 : ℝ) / (k : ℝ) := hre
          _ = 4 * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 4 * (1 + Real.log (m : ℝ)) := by gcongr; exact hharm m (by omega)
      have hright : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)| ≤
          4 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) := by
        have hre : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)| ≤
            ∑ k ∈ Finset.Icc 1 (m + 1), (4 : ℝ) / (k : ℝ) := by
          have hbij : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (4 : ℝ) / ((n - m : ℕ) : ℝ) =
              ∑ k ∈ Finset.Icc 1 (m + 1), (4 : ℝ) / (k : ℝ) := by
            refine Finset.sum_nbij (fun n ↦ n - m) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
              (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
            · rw [Finset.mem_Icc] at hn ⊢; omega
            · rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at h; omega
            · rw [Finset.mem_coe, Finset.mem_Icc] at hk
              exact ⟨k + m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
                by dsimp only; omega⟩
          rw [← hbij]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hdiff : ((n - m : ℕ) : ℝ) / 4 ≤ |x - (n : ℝ)| := by
            have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
              rw [Nat.cast_sub (by omega)]
            have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
            rw [hcast, abs_of_neg (by linarith)]
            linarith
          have hpos_k : (0 : ℝ) < ((n - m : ℕ) : ℝ) / 4 := by
            have : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - m)
            linarith
          calc (1 : ℝ) / |x - (n : ℝ)| ≤ 1 / (((n - m : ℕ) : ℝ) / 4) :=
                  div_le_div_of_nonneg_left zero_le_one hpos_k hdiff
            _ = 4 / ((n - m : ℕ) : ℝ) := by ring
        calc ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 1 (m + 1), (4 : ℝ) / (k : ℝ) := hre
          _ = 4 * ∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (k : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 4 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) := by gcongr; exact hharm (m + 1) (by omega)
      have hlogm : Real.log (m : ℝ) ≤ Real.log x :=
        Real.log_le_log (by positivity) (by linarith)
      have hlogm1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
        have hle2x : ((m + 1 : ℕ) : ℝ) ≤ 2 * x := by
          push_cast
          have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        calc Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hle2x
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
      nlinarith
    calc ∑ n ∈ S_near, g n
        ≤ ∑ n ∈ S_near, ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            (1 / |x - (n : ℝ)|) := Finset.sum_le_sum hterm
      _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            ∑ n ∈ S_near, (1 / |x - (n : ℝ)|) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            (32 * (1 + 1 / Real.log 2) * Real.log x) := by gcongr
      _ = C_near * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_near]; ring
  calc ∑' n : ℕ, g n
      ≤ (∑ n ∈ S_near, g n) +
          (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := hg_split
    _ ≤ C_near * (x * (Real.log x) ^ 2 / T) + C_tail * (x * (Real.log x) ^ 2 / T) :=
          add_le_add hnear_bd htail_bd
    _ = (C_tail + C_near) * (x * (Real.log x) ^ 2 / T) := by ring

private lemma meromorphicAt_riemannZeta' (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

private lemma meromorphicAt_logDeriv_riemannZeta' (s : ℂ) :
    MeromorphicAt (logDeriv riemannZeta) s := by
  have hm := meromorphicAt_riemannZeta' s
  have hlog : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z := by
    ext z; exact logDeriv_apply riemannZeta z
  rw [hlog]; exact hm.deriv.div hm

private lemma meromorphicAt_explicitIntegrand' {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) s := by
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s
  exact ((meromorphicAt_logDeriv_riemannZeta' s).neg.mul hpow.meromorphicAt).div
    analyticAt_id.meromorphicAt

private lemma residue_explicitIntegrand_zero' {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 0 =
      -logDeriv riemannZeta 0 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand' hx 0) ?_
  have hcont_ζ : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) 0 := by
    have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) 0 :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta 0 zero_ne_one) hζ0
    have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) 0 :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 0
    exact (hlog_an.neg.mul hpow_an).continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) (𝓝[≠] 0)
      (𝓝 (-logDeriv riemannZeta 0)) := by
    have h : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) (𝓝[≠] 0)
        (𝓝 (-logDeriv riemannZeta 0 * (x : ℂ) ^ (0 : ℂ))) :=
      hcont_ζ.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.cpow_zero, mul_one] using h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero]; field_simp [hz]

private lemma residue_explicitIntegrand_one' {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue
      (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 1 = (x : ℂ) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand' hx 1) ?_
  have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 :=
    AnalyticAt.logDeriv (RiemannZeta.analyticAt_riemannZeta₁ 1)
      (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hg_cont : ContinuousAt
      (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z)) 1 := by
    have h1 : ContinuousAt (fun z : ℂ ↦ 1 - (z - 1) * logDeriv riemannZeta₁ z) 1 :=
      continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hlog1.continuousAt)
    have h2 : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ z / z) 1 :=
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div
        continuousAt_id one_ne_zero
    exact h1.mul h2
  have hlim : Tendsto
      (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z))
      (𝓝[≠] 1) (𝓝 (x : ℂ)) := by
    have h : Tendsto
        (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z))
        (𝓝[≠] 1)
        (𝓝 ((1 - ((1 : ℂ) - 1) * logDeriv riemannZeta₁ 1) * ((x : ℂ) ^ (1 : ℂ) / 1))) :=
      hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, zero_mul, sub_zero, one_mul, Complex.cpow_one, div_one] using h
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta₁ z ≠ 0 :=
    riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hne0] with z (hz1 : z ≠ 1) hζ₁
  have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hlog_eq : logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z := by
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
      riemannZeta_eq_inv_sub_mul hz1]
    field_simp [hsub1, hζ₁]
  rw [hlog_eq]; field_simp [hsub1]; ring

private lemma residue_explicitIntegrand_zero_point' {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) ρ =
      -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand' hx ρ) ?_
  have hord : meromorphicOrderAt riemannZeta ρ =
      ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hinv_an.meromorphicAt
        (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt]
    have hinv0 : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 := by
      rw [hinv_an.meromorphicOrderAt_eq,
        hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]
      rfl
    rw [hinv0, zero_add, RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta' ρ) hord
  have hlogg_an : AnalyticAt ℂ (logDeriv g) ρ :=
    AnalyticAt.logDeriv hg_an hg_ne
  have hf_cont : ContinuousAt
      (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((x : ℂ) ^ z / z)) ρ := by
    have h1 : ContinuousAt
        (fun z : ℂ ↦ -((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) ρ :=
      (continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).mul hlogg_an.continuousAt)).neg
    have h2 : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ z / z) ρ :=
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div continuousAt_id hρ0
    exact h1.mul h2
  have hlim : Tendsto
      (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((x : ℂ) ^ z / z))
      (𝓝[≠] ρ) (𝓝 (-(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ)) := by
    have h : Tendsto
        (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) *
          ((x : ℂ) ^ z / z))
        (𝓝[≠] ρ)
        (𝓝 ((-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) *
          ((x : ℂ) ^ ρ / ρ))) :=
      hf_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) *
        ((x : ℂ) ^ ρ / ρ) = -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by ring
    rwa [hval] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hsubρ : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hgz' : logDeriv riemannZeta z =
      ((RiemannZeta.zetaZeroOrder ρ : ℂ)) * (z - ρ)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_natCast] using hgz
  rw [hgz']; field_simp [hsubρ]

private lemma norm_horizontal_explicitIntegrand_sq_le {x T y C_hor : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hTx : T ≤ x ^ 2) (hyT : T ≤ |y|) (hC_hor : 0 < C_hor)
    (hlog_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2) :
    let c : ℝ := 1 + 1 / Real.log x
    ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      4 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hlogT_le : Real.log T ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith) hTx).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hc_le3 : c ≤ 3 := by
    have hinv : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2]; linarith
    linarith
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hbd_pt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c,
      ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
        (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        4 * C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have hlog := hlog_bd σ hσ.1.le (hσ.2.trans hc_le3)
    have hpow_bd : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ x * Real.exp 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rw [← hxc]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
    have hden_ge : T ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := by
      have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
      calc T ≤ |y| := hyT
        _ = |((σ : ℂ) + (y : ℂ) * I).im| := by rw [him]
        _ ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := Complex.abs_im_le_norm _
    rw [norm_div, norm_mul, norm_neg]
    have h1 := div_le_div₀ (by positivity)
      (mul_le_mul hlog hpow_bd (norm_nonneg _) (by positivity)) (by linarith) hden_ge
    have h2 : (Real.log T) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have hsq : (Real.log T) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_nonneg (by positivity)]; exact hlogT_le)
      linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
    calc ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ *
          ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ / ‖(σ : ℂ) + (y : ℂ) * I‖
        ≤ (C_hor * (Real.log T) ^ 2) * (x * Real.exp 1) / T := h1
      _ ≤ (C_hor * (4 * (Real.log x) ^ 2)) * (x * Real.exp 1) / T := by gcongr
      _ = 4 * C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
  have hlen : |c - (-1 / 2 : ℝ)| ≤ 2 + 1 / Real.log 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ 4 * C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) * |c - (-1 / 2 : ℝ)| := hnorm
    _ ≤ 4 * C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) * (2 + 1 / Real.log 2) := by gcongr
    _ = 4 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by ring

private lemma norm_left_explicitIntegrand_sq_le {x T T' C_left : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hT'lo : T ≤ T') (hT'_le : T' ≤ x ^ 2 + 1) (hC_left : 0 < C_left)
    (hleft : ∀ y : ℝ,
      ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ C_left * Real.log (|y| + 2)) :
    ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      256 * C_left * Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hle_int : ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y in (-T')..T', (8 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
    · filter_upwards with y hy
      have hy_abs : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have hlog_y : Real.log (|y| + 2) ≤ 4 * Real.log x := by
        have h1 : |y| + 2 ≤ x ^ 4 := by
          have hsq : 4 ≤ x ^ 2 := by nlinarith
          have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
          nlinarith
        calc Real.log (|y| + 2) ≤ Real.log (x ^ 4) := Real.log_le_log (by positivity) h1
          _ = 4 * Real.log x := by rw [Real.log_pow]; push_cast; ring
      have hld : ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          4 * C_left * Real.log x := by
        have h := hleft y
        have hcast : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by push_cast; ring
        rw [hcast]
        calc ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖
            ≤ C_left * Real.log (|y| + 2) := h
          _ ≤ C_left * (4 * Real.log x) := by gcongr
          _ = 4 * C_left * Real.log x := by ring
      have hpow :
          ‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ = x ^ (-1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
      have hden : (1 + |y|) / 4 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        have hre_val : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re = -1 / 2 := by simp
        have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
        have h1 : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have h := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          rwa [hre_val, habs] at h
        have h2 : |y| ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have h := Complex.abs_im_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          simpa using h
        linarith
      rw [norm_div, norm_mul, norm_neg, hpow]
      calc ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            x ^ (-1 / 2 : ℝ) / ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖
          ≤ (4 * C_left * Real.log x) * x ^ (-1 / 2 : ℝ) / ((1 + |y|) / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = (8 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
            field_simp; ring
    · exact (continuous_const.mul (continuous_const.div
        (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne'))).intervalIntegrable _ _
  have hint_abs : ∫ y in (-T')..T', (2 : ℝ) / (1 + |y|) = 4 * Real.log (1 + T') := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun y : ℝ ↦ (2 : ℝ) / (1 + |y|)) (μ := volume) (a := -T') (b := 0) (c := T')
      ((continuous_const.div (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne')).intervalIntegrable _ _)
      ((continuous_const.div (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne')).intervalIntegrable _ _)
    rw [← hsplit]
    have hpos_int : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) = 2 * Real.log (1 + T') := by
      have hcongr : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) =
          ∫ y in (0 : ℝ)..T', (2 : ℝ) * (1 + y)⁻¹ := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hT'_pos.le] at hy
        rw [abs_of_nonneg hy.1, div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hftc : ∫ y in (0 : ℝ)..T', (1 + y)⁻¹ = Real.log (1 + T') := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y ↦ Real.log (1 + y)) (f' := fun y ↦ (1 + y)⁻¹)
          (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 y := (hasDerivAt_id y).const_add 1
            simpa using h1.log (by linarith [hy.1]))
          ((continuousOn_const.add continuousOn_id).inv₀ (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            change (1 : ℝ) + y ≠ 0
            linarith [hy.1])).intervalIntegrable
        simpa using h
      rw [hftc]
    have hneg_int : ∫ y in (-T')..(0 : ℝ), (2 : ℝ) / (1 + |y|) =
        ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) := by
      have h := intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ (2 : ℝ) / (1 + |y|))
        (a := 0) (b := T')
      simpa only [neg_zero, abs_neg] using h.symm
    rw [hneg_int, hpos_int]; ring
  rw [intervalIntegral.integral_const_mul, hint_abs] at hle_int
  have hlog1T : Real.log (1 + T') ≤ 4 * Real.log x := by
    have h1 : 1 + T' ≤ x ^ 4 := by
      have hsq : 4 ≤ x ^ 2 := by nlinarith
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      nlinarith
    calc Real.log (1 + T') ≤ Real.log (x ^ 4) := Real.log_le_log (by positivity) h1
      _ = 4 * Real.log x := by rw [Real.log_pow]; push_cast; ring
  have hxm_log : x ^ (-1 / 2 : ℝ) * Real.log x ≤ 2 := by
    have h1 : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      have hlog_half : (1 / 2 : ℝ) * Real.log x ≤ x ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x)]
        exact (Real.add_one_le_exp _).trans' (by linarith)
      have : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by linarith
      linarith
    calc x ^ (-1 / 2 : ℝ) * Real.log x
        ≤ x ^ (-1 / 2 : ℝ) * (2 * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_pos.le (-1 / 2 : ℝ))
      _ = 2 * (x ^ (-1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * x ^ ((-1 / 2 : ℝ) + 1 / 2) := by rw [← Real.rpow_add hx_pos]
      _ = 2 := by norm_num
  have hlog1T_nn : 0 ≤ Real.log (1 + T') := Real.log_nonneg (by linarith)
  calc ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ (8 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (4 * Real.log (1 + T')) := hle_int
    _ = 32 * C_left * (x ^ (-1 / 2 : ℝ) * Real.log x) * Real.log (1 + T') := by ring
    _ ≤ 32 * C_left * 2 * (4 * Real.log x) := by gcongr
    _ = 256 * C_left * Real.log x := by ring

lemma exists_psi_truncated_explicit_formula_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        ∀ (m : ℕ) (x : ℝ), 2 ≤ m → (m : ℝ) + 1 / 4 ≤ x → x ≤ (m : ℝ) + 3 / 4 → T ≤ x ^ 2 →
          ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
            C * (x * (Real.log x) ^ 2 / T + Real.log x) := by
  obtain ⟨C_per, hC_per, hper⟩ := exists_perron_vonMangoldt_error_le'
  obtain ⟨C_hor, hC_hor, hhor⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨C_left, hC_left, hleft⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_neg_half_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_res0 : ℝ := ‖logDeriv riemannZeta 0‖ / Real.log 2
  set C_h : ℝ := (8 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2)) / (2 * π)
  set C_l : ℝ := (256 * C_left) / (2 * π)
  set C_tot : ℝ := C_per + C_h + C_l + C_res0 + 1
  refine ⟨C_tot, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor T hT
  refine ⟨T', hT'lo, hT'hi, fun m x hm hx_lo hx_hi hmT ↦ ?_⟩
  have hx2 : 2 ≤ x := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hx_pos : 0 < x := by linarith
  have hT'_le_x2 : T' ≤ x ^ 2 + 1 := by linarith [hmT, hT'hi]
  have hT'_pos : 0 < T' := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hper_T' := hper m x T' hm hx_lo hx_hi (by linarith)
  have hper_T : ‖((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        TauCeti.perronIntegrand x c t) - (Chebyshev.psi x : ℂ)‖ ≤
      C_per * (x * (Real.log x) ^ 2 / T) := by
    refine hper_T'.trans ?_; gcongr
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set z_bl : ℂ := (-1 / 2 : ℂ) - (T' : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hz_re : z_bl.re = -1 / 2 := by simp [z_bl]
  have hz_im : z_bl.im = -T' := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = T' := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (-1 : ℝ) (c + 1) ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hs.1.1, hz_re], by linarith [hs.1.2, hw_re]⟩,
      ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := insert 0 (insert 1 (RiemannZeta.zetaZerosInBox (-1) (T' + 1)))
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := by
    intro s hs
    obtain ⟨hsU, hsS⟩ := hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦
      hsS (Finset.mem_coe.mpr (by rw [h]; exact Finset.mem_insert_self _ _))
    have hs1 : s ≠ 1 := fun h ↦ hsS (Finset.mem_coe.mpr (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hζs : riemannZeta s ≠ 0 := by
      intro h0
      apply hsS
      refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
      rw [RiemannZeta.mem_zetaZerosInBox]
      have hre1 : s.re ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact riemannZeta_ne_zero_of_one_le_re hgt.le h0
      exact ⟨h0, hsU.1.1.le, hre1, abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩⟩
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) s :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs
    have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) s
    exact ((hlog_an.differentiableAt.neg.mul hpow_diff).div
      differentiableAt_id hs0).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    have hfr := Complex.frontier_rectangle z_bl w_tr
    rw [hfr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert,
      RiemannZeta.mem_zetaZerosInBox] at hmem
    rcases hmem with rfl | rfl | ⟨hζ, hlo, hhi, _⟩
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, zero_re, zero_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, one_re, one_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · have him_ne := hno_zero s hζ
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact him_ne (by rw [him, abs_neg, abs_of_pos hT'_pos])
      · exact him_ne (by rw [him, abs_of_pos hT'_pos])
      · exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith)
          (by linarith) hζ
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (fun s _ _ ↦ meromorphicAt_explicitIntegrand' hx_pos s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s =
      -logDeriv riemannZeta 0 + (x : ℂ) -
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
    have h0_not : (0 : ℂ) ∉ insert (1 : ℂ) (RiemannZeta.zetaZerosInBox (-1) (T' + 1)) := by
      simp only [Finset.mem_insert, zero_ne_one, false_or, RiemannZeta.mem_zetaZerosInBox]
      rintro ⟨hζ, _⟩; rw [riemannZeta_zero] at hζ; norm_num at hζ
    have h1_not : (1 : ℂ) ∉ RiemannZeta.zetaZerosInBox (-1) (T' + 1) := by
      simp only [RiemannZeta.mem_zetaZerosInBox]
      rintro ⟨hζ, _⟩; exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hζ
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [zero_re, zero_im, Set.mem_Ioo]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [one_re, one_im, Set.mem_Ioo]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    rw [hw0, hw1, one_mul, one_mul, residue_explicitIntegrand_zero' hx_pos,
      residue_explicitIntegrand_one' hx_pos]
    have hsub_box : RiemannZeta.zetaZerosInBox 0 T' ⊆
        RiemannZeta.zetaZerosInBox (-1) (T' + 1) := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hhi, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ RiemannZeta.zetaZerosInBox (-1) (T' + 1),
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue F ρ =
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne him (hno_zero ρ hζ)
        have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
            rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
            exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩)
        have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hgt0; linarith
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
        rw [hwρ, one_mul, residue_explicitIntegrand_zero_point' hx_pos hρ0 hρ1]
      · intro ρ hρ hnot
        obtain ⟨hζ, _, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        have hgt0 : 0 < ρ.re := by
          by_contra h; push Not at h
          exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
        have him_gt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hnot (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hgt0.le, hhi, hle⟩)
        have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := by
          intro hmem
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          have : |ρ.im| ≤ T' := abs_le.mpr hmem.2
          linarith
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
    rw [hsum_zeros]
    have hneg_sum :
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
        -(∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg_sum]; ring
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hsum_res] at hres
  have hright_eq : (∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) =
      ∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        TauCeti.perronIntegrand x c t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [F, TauCeti.perronIntegrand_def, mul_div_assoc]
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_left : ℂ := ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set I_right : ℂ := ∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hdiv_res : ((2 * π : ℝ) : ℂ)⁻¹ * I_right =
      (-logDeriv riemannZeta 0 + (x : ℂ) -
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := by
    have hI_right : I * I_right =
        2 * (π : ℂ) * I * (-logDeriv riemannZeta 0 + (x : ℂ) -
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
        (I_top - I_bot + I * I_left) := by
      have hres' : I_bot - I_top + I * I_right - I * I_left =
          2 * (π : ℂ) * I * (-logDeriv riemannZeta 0 + (x : ℂ) -
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
        simpa only [I_bot, I_top, I_left, I_right, smul_eq_mul, ofReal_neg, ofReal_div,
          ofReal_one, ofReal_ofNat] using hres
      linear_combination hres'
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hI_right
    have hlhs :
        (2 * (π : ℂ) * I)⁻¹ * (I * I_right) = ((2 * π : ℝ) : ℂ)⁻¹ * I_right := by
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
    exact hmul
  have hI_top :
      ‖I_top‖ ≤ 4 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) :=
    norm_horizontal_explicitIntegrand_sq_le hx2 hT hmT
      (by rwa [abs_of_pos hT'_pos]) hC_hor (fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1)
  have hI_bot :
      ‖I_bot‖ ≤ 4 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) :=
    norm_horizontal_explicitIntegrand_sq_le hx2 hT hmT
      (by rwa [abs_neg, abs_of_pos hT'_pos]) hC_hor (fun σ h1 h2 ↦ by
        have heq : (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I := by push_cast; ring
        rw [heq]; exact (hhor_bd σ h1 h2).2)
  have hI_left : ‖I_left‖ ≤ 256 * C_left * Real.log x :=
    norm_left_explicitIntegrand_sq_le hx2 hT hT'lo hT'_le_x2 hC_left hleft
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hres0_bd : ‖logDeriv riemannZeta 0‖ ≤ C_res0 * Real.log x := by
    dsimp only [C_res0]
    have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    calc ‖logDeriv riemannZeta 0‖ = ‖logDeriv riemannZeta 0‖ * 1 := (mul_one _).symm
      _ ≤ ‖logDeriv riemannZeta 0‖ * (Real.log x / Real.log 2) := by gcongr
      _ = ‖logDeriv riemannZeta 0‖ / Real.log 2 * Real.log x := by ring
  have hdiff_id : (Chebyshev.psi x : ℂ) - (x : ℂ) +
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
      -(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)) +
      (-logDeriv riemannZeta 0) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := by
    linear_combination hdiv_res
  rw [hdiff_id]
  have htri1 : ‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)) +
      (-logDeriv riemannZeta 0) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖ ≤
      ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)‖ +
      ‖logDeriv riemannZeta 0‖ +
      (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ := by
    calc _ ≤ ‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)) +
              (-logDeriv riemannZeta 0)‖ +
            ‖(2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖ := norm_add_le _ _
      _ ≤ (‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ))‖ +
            ‖-logDeriv riemannZeta 0‖) +
            ‖(2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖ := by
          gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg, norm_neg, norm_mul, hnorm_2piI]
  have hedges : ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ := by
    calc ‖I_top - I_bot + I * I_left‖
        ≤ ‖I_top - I_bot‖ + ‖I * I_left‖ := norm_add_le _ _
      _ ≤ (‖I_top‖ + ‖I_bot‖) + ‖I_left‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le I_top I_bot
  have hper_I : ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)‖ ≤
      C_per * (x * (Real.log x) ^ 2 / T) := by rwa [hright_eq]
  have hcomb : (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) ≤
      C_h * (x * (Real.log x) ^ 2 / T) + C_l * Real.log x := by
    have h1 : ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ ≤
        (8 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2)) * (x * (Real.log x) ^ 2 / T) +
          (256 * C_left) * Real.log x := by linarith
    calc (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖)
        ≤ (2 * π)⁻¹ * ((8 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2)) *
            (x * (Real.log x) ^ 2 / T) + (256 * C_left) * Real.log x) := by gcongr
      _ = C_h * (x * (Real.log x) ^ 2 / T) + C_l * Real.log x := by dsimp only [C_h, C_l]; ring
  have h2pi_nn : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  have hper_nn : 0 ≤ x * (Real.log x) ^ 2 / T := by positivity
  have hlog_nn : 0 ≤ Real.log x := hlogx_pos.le
  have hCh_nn : 0 ≤ C_h := by positivity
  have hCl_nn : 0 ≤ C_l := by positivity
  have hCres_nn : 0 ≤ C_res0 := by positivity
  calc ‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)) +
          (-logDeriv riemannZeta 0) +
          (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖
      ≤ ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)‖ +
          ‖logDeriv riemannZeta 0‖ +
          (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ := htri1
    _ ≤ C_per * (x * (Real.log x) ^ 2 / T) + C_res0 * Real.log x +
          (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) := by gcongr
    _ ≤ C_per * (x * (Real.log x) ^ 2 / T) + C_res0 * Real.log x +
          (C_h * (x * (Real.log x) ^ 2 / T) + C_l * Real.log x) := by gcongr
    _ ≤ C_tot * (x * (Real.log x) ^ 2 / T + Real.log x) := by
          dsimp only [C_tot]; nlinarith

lemma exists_psi_truncated_explicit_formula_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        ∀ m : ℕ, 2 ≤ m → T ≤ ((m : ℝ) + 1 / 2) ^ 2 →
          let x : ℝ := (m : ℝ) + 1 / 2
          ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
            C * (x * (Real.log x) ^ 2 / T + Real.log x) := by
  obtain ⟨C, hC, h⟩ := exists_psi_truncated_explicit_formula_interval
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨T', hlo, hhi, hall⟩ := h T hT
  exact ⟨T', hlo, hhi, fun m hm hmT ↦
    hall m ((m : ℝ) + 1 / 2) hm (by linarith) (by linarith) hmT⟩

end Papers.arxiv_2409_13368
