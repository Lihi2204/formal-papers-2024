module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2411_05573.Z1Function

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2411_05573.Z1CriticalLine
import Papers.arxiv_2411_05573.Z1HorizontalLine
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Local Extrema Sum and Interlacing Bijection with Zeros of `Z₁`

Formalization of Section 4.1 (`main.tex`, lines 377–396) of
Hughes–Lugmayer–Pearce-Crump (`arXiv:2411.05573`):
1. Canonical local-extremum terms `extremaTerm k = sSup_{t ∈ [γ_k, γ_{k+1}]} ‖ζ(1/2 + i t)‖²`
   and cumulative sum `extremaSecondMomentSum T` over consecutive positive zeta zero ordinates.
2. Interlacing bijection matching `extremaSecondMomentSum T` to the rectangular residue sum
   `∑_{ρ ∈ S} ord_ρ(Z₁) ζ(ρ) ζ(1 - ρ)` up to `O_ε(T ^ (1 / 2 + ε))`.

Each RH result is proved conditionally as `*_of_rh` under `(hRH : RiemannHypothesis)` using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and instantiated
unconditionally as the headline theorem using `RiemannZeta.riemannHypothesis`.

## Main declarations

- `Papers.arxiv_2411_05573.extremaTerm`, `Papers.arxiv_2411_05573.extremaSecondMomentSum`,
  `Papers.arxiv_2411_05573.exists_mem_Icc_eq_extremaTerm`,
  `Papers.arxiv_2411_05573.extremaTerm_eq_zero_of_eq_of_rh`,
  `Papers.arxiv_2411_05573.extremaTerm_eq_zero_of_eq`.
- `Papers.arxiv_2411_05573.zetaProd`, `Papers.arxiv_2411_05573.resTerm`,
  `Papers.arxiv_2411_05573.exists_norm_zetaProd_le_of_rh`,
  `Papers.arxiv_2411_05573.exists_norm_zetaProd_le`,
  `Papers.arxiv_2411_05573.exists_residueSum_sub_extremaSum_le_of_rh`,
  `Papers.arxiv_2411_05573.exists_residueSum_sub_extremaSum_le`.

## Source correspondence

- `main.tex` (lines 122–128, 377–396): `extremaTerm`,
  `extremaSecondMomentSum`, `exists_residueSum_sub_extremaSum_le_of_rh`, and
  `exists_residueSum_sub_extremaSum_le`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Metric Real Set Topology
open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Canonical Extrema Sum Definitions -/

/-- The `k`-th local extremum contribution
`max_{γ_k ≤ t ≤ γ_{k+1}} ‖ζ(1 / 2 + i t)‖²` between consecutive positive zeta zero ordinates. -/
noncomputable def extremaTerm (k : ℕ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ''
    Set.Icc (Complex.zetaZeroPosOrd k) (Complex.zetaZeroPosOrd (k + 1)))

/-- Definitional unfolding of `extremaTerm`. -/
theorem extremaTerm_def (k : ℕ) :
    extremaTerm k =
      sSup ((fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ''
        Set.Icc (Complex.zetaZeroPosOrd k) (Complex.zetaZeroPosOrd (k + 1))) := by rfl

/-- Continuity of `t ↦ ‖ζ(1 / 2 + i t)‖²` along the critical line. -/
theorem continuous_norm_zeta_sq_criticalLine :
    Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
  (continuous_iff_continuousAt.mpr fun t ↦
    (differentiableAt_riemannZeta (fun h ↦ by
      have := congrArg Complex.re h; simp at this)).continuousAt.comp
      (by fun_prop : Continuous fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I).continuousAt).norm.pow 2

/-- Attainment of the supremum `extremaTerm k` on the compact interval `[γ_k, γ_{k+1}]`. -/
theorem exists_mem_Icc_eq_extremaTerm (k : ℕ) :
    ∃ t ∈ Set.Icc (Complex.zetaZeroPosOrd k) (Complex.zetaZeroPosOrd (k + 1)),
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 = extremaTerm k :=
  (isCompact_Icc.image continuous_norm_zeta_sq_criticalLine).sSup_mem
    ((Set.nonempty_Icc.mpr (Complex.zetaZeroPosOrd_mono (Nat.le_succ k))).image _)

/-- Every extremum term `extremaTerm k` is nonnegative. -/
theorem extremaTerm_nonneg (k : ℕ) : 0 ≤ extremaTerm k := by
  obtain ⟨t, _, ht⟩ := exists_mem_Icc_eq_extremaTerm k; rw [← ht]; positivity

private lemma riemannZeta_zetaZeroPosOrd_eq_zero (hRH : RiemannHypothesis) (k : ℕ) :
    riemannZeta ((1 / 2 : ℂ) + (Complex.zetaZeroPosOrd k : ℂ) * I) = 0 := by
  set u := Complex.upperHalfZetaZeroEquivNat k
  have hval : Complex.zetaZeroVal u.1 = (1 / 2 : ℂ) + (Complex.zetaZeroPosOrd k : ℂ) * I := by
    apply Complex.ext
    · simpa [u] using Complex.zetaZeroVal_re_eq_half_of_rh hRH u.1
    · simp [u, Complex.zetaZeroPosOrd_def]
  exact (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
    (by simp) (fun h ↦ by have := congrArg Complex.re h; simp at this)).mp
    (hval ▸ Complex.zetaEntireCompletion_zetaZeroVal u.1)

/-- Conditional version under `(hRH : RiemannHypothesis)` of `extremaTerm_eq_zero_of_eq`: a
degenerate interval `γ_k = γ_{k+1}` (from a multiple zeta zero) contributes `extremaTerm k = 0`. -/
theorem extremaTerm_eq_zero_of_eq_of_rh (hRH : RiemannHypothesis) {k : ℕ}
    (heq : Complex.zetaZeroPosOrd k = Complex.zetaZeroPosOrd (k + 1)) :
    extremaTerm k = 0 := by
  obtain ⟨t, ht, hEq⟩ := exists_mem_Icc_eq_extremaTerm k
  rw [← hEq, le_antisymm (heq ▸ ht.2) ht.1, riemannZeta_zetaZeroPosOrd_eq_zero hRH k,
    norm_zero, zero_pow two_ne_zero]

/-- Unconditional headline version of `extremaTerm_eq_zero_of_eq_of_rh` using the registered
`RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: a degenerate interval
`γ_k = γ_{k+1}` (from a multiple zeta zero) contributes `extremaTerm k = 0`. -/
theorem extremaTerm_eq_zero_of_eq {k : ℕ}
    (heq : Complex.zetaZeroPosOrd k = Complex.zetaZeroPosOrd (k + 1)) :
    extremaTerm k = 0 :=
  extremaTerm_eq_zero_of_eq_of_rh RiemannZeta.riemannHypothesis heq

/-- Only finitely many positive zeta zero ordinates satisfy `γ_k ≤ T`. -/
theorem finite_zetaZeroPosOrd_le (T : ℝ) : {k : ℕ | Complex.zetaZeroPosOrd k ≤ T}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp Complex.tendsto_zetaZeroPosOrd_atTop) (T + 1)
  refine (Set.finite_lt_nat N).subset fun k (hk : Complex.zetaZeroPosOrd k ≤ T) ↦ ?_
  by_contra hge; linarith [hN k (Nat.le_of_not_lt hge)]

/-- The sum of squared local maxima of `|ζ(1 / 2 + i t)|` over consecutive zeta zeros
`∑_{0 < γ_k ≤ T} max_{γ_k ≤ t ≤ γ_{k+1}} ‖ζ(1 / 2 + i t)‖²`. -/
noncomputable def extremaSecondMomentSum (T : ℝ) : ℝ :=
  ∑ k ∈ (finite_zetaZeroPosOrd_le T).toFinset, extremaTerm k

/-- Definitional unfolding of `extremaSecondMomentSum`. -/
theorem extremaSecondMomentSum_def (T : ℝ) :
    extremaSecondMomentSum T =
      ∑ k ∈ (finite_zetaZeroPosOrd_le T).toFinset, extremaTerm k := by rfl

/-- `extremaSecondMomentSum T` is nonnegative for every `T : ℝ`. -/
theorem extremaSecondMomentSum_nonneg (T : ℝ) : 0 ≤ extremaSecondMomentSum T :=
  Finset.sum_nonneg fun k _ ↦ extremaTerm_nonneg k

/-! ### Section 2: Zero Gaps and Interlacing Bijection with Zeros of `Z₁` -/

/-- The symmetric zeta product `ζ(s) * ζ(1 - s)` appearing in the Cauchy integral. -/
noncomputable def zetaProd (s : ℂ) : ℂ := riemannZeta s * riemannZeta (1 - s)

/-- Definitional unfolding of `zetaProd`. -/
theorem zetaProd_def (s : ℂ) : zetaProd s = riemannZeta s * riemannZeta (1 - s) := by rfl

/-- The residue contribution `ord_ρ(Z₁) * ζ(ρ) * ζ(1 - ρ)` at a zero `ρ` of `Z₁`. -/
noncomputable def resTerm (ρ : ℂ) : ℂ := (analyticOrderNatAt Z1 ρ : ℂ) * zetaProd ρ

/-- Definitional unfolding of `resTerm`. -/
theorem resTerm_def (ρ : ℂ) : resTerm ρ = (analyticOrderNatAt Z1 ρ : ℂ) * zetaProd ρ := by rfl

/-- Quantitative bound `(log T) ^ n ≤ C * T ^ δ` for large `T` and any `δ > 0`. -/
theorem exists_log_pow_le_rpow (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ (1 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ T ≥ T₀, (Real.log T) ^ n ≤ C * T ^ δ := by
  have hO : (fun T : ℝ ↦ (Real.log T) ^ n) =O[atTop] fun T : ℝ ↦ T ^ δ := by
    refine (isLittleO_log_rpow_rpow_atTop (n : ℝ) hδ).isBigO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _; rw [Real.rpow_natCast]
  obtain ⟨C, hC⟩ := hO.bound; obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hC
  refine ⟨max C 1, le_max_right _ _, max T₀ 2, le_max_right _ _, fun T hT ↦ ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have h := hT₀ T ((le_max_left _ _).trans hT)
  rw [Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))

private lemma exists_zetaZeroPosOrd_mem_Ioo :
    ∃ T_g : ℝ, 100 ≤ T_g ∧ ∀ T : ℝ, T_g ≤ T →
      ∃ j : ℕ, T < Complex.zetaZeroPosOrd j ∧ Complex.zetaZeroPosOrd j < T + 100 := by
  refine ⟨Real.exp 200, by linarith [Real.add_one_le_exp (200 : ℝ)], fun T hT ↦ ?_⟩
  have hlogT : 200 ≤ Real.log T :=
    (Real.log_exp 200).symm.trans_le (Real.log_le_log (Real.exp_pos 200) hT)
  have hT100 : 100 ≤ T := by linarith [Real.add_one_le_exp (200 : ℝ)]
  have hc_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hlog_c : Real.log (2 * Real.pi * Real.exp 1) ≤ 23 :=
    (Real.log_le_sub_one_of_pos hc_pos).trans (by
      nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_one_lt_d9, Real.exp_pos 1])
  set L₁ := Real.log ((T + 1) / (2 * Real.pi * Real.exp 1))
  set L₂ := Real.log ((T + 100) / (2 * Real.pi * Real.exp 1))
  have hL₁ : Real.log T - 23 ≤ L₁ := by
    rw [show L₁ = Real.log (T + 1) - Real.log (2 * Real.pi * Real.exp 1) from
      Real.log_div (by linarith) hc_pos.ne']
    linarith [Real.log_le_log (by linarith : 0 < T) (by linarith : T ≤ T + 1)]
  have hL₁₂ : L₁ ≤ L₂ :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hc_pos.le)
  have hM_diff : (99 / 8 : ℝ) * (Real.log T - 23) ≤
      Complex.riemannVonMangoldtMain (T + 100) - Complex.riemannVonMangoldtMain (T + 1) := by
    rw [Complex.riemannVonMangoldtMain_eq, Complex.riemannVonMangoldtMain_eq]
    have hcoeff : (99 / 8 : ℝ) ≤ 99 / (2 * Real.pi) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Real.pi_lt_four])
    have hmul := mul_le_mul_of_nonneg_left hL₁₂ (by positivity : 0 ≤ (T + 100) / (2 * Real.pi))
    have h2 := mul_le_mul hcoeff hL₁ (by linarith) (by positivity)
    have hsub : (T + 100) / (2 * Real.pi) * L₁ - (T + 1) / (2 * Real.pi) * L₁ =
        (99 / (2 * Real.pi)) * L₁ := by ring
    dsimp only [L₁, L₂] at hmul hsub h2; linarith
  have hN1 := Complex.abs_zetaZeroCount_sub_main_le (T := T + 1) (by linarith)
  have hN2 := Complex.abs_zetaZeroCount_sub_main_le (T := T + 100) (by linarith)
  have hlog2T : Real.log (T + 100) ≤ Real.log T + 1 :=
    (Real.log_le_log (by linarith) (by linarith : T + 100 ≤ 2 * T)).trans <| by
      rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog1T := (Real.log_le_log (by linarith) (by linarith : T + 1 ≤ T + 100)).trans hlog2T
  have hcard_lt : Complex.zetaZeroCount (T + 1) < Complex.zetaZeroCount (T + 100) := by
    exact_mod_cast (show (Complex.zetaZeroCount (T + 1) : ℝ) < Complex.zetaZeroCount (T + 100) by
      linarith [(abs_le.mp hN1).2, (abs_le.mp hN2).1])
  rw [Complex.zetaZeroCount_eq_card, Complex.zetaZeroCount_eq_card] at hcard_lt
  obtain ⟨i, hi2, hi1⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [Set.Finite.mem_toFinset] at hi2 hi1
  have him_lo : T + 1 ≤ (Complex.zetaZeroVal i).im := by
    by_contra hlt; exact hi1 ⟨hi2.1, not_le.mp hlt⟩
  refine ⟨Complex.upperHalfZetaZeroEquivNat.symm ⟨i, hi2.1⟩, ?_, ?_⟩
  · rw [Complex.zetaZeroPosOrd_def, Equiv.apply_symm_apply]; linarith
  · rw [Complex.zetaZeroPosOrd_def, Equiv.apply_symm_apply]; exact hi2.2

private lemma hardyZ_zetaZeroPosOrd (hRH : RiemannHypothesis) (k : ℕ) :
    hardyZ (Complex.zetaZeroPosOrd k) = 0 :=
  (hardyZ_eq_zero_iff _).mpr (riemannZeta_zetaZeroPosOrd_eq_zero hRH k)

private lemma exists_zetaZeroPosOrd_eq_of_hardyZ_eq_zero {t : ℝ} (ht : 0 < t)
    (hZ : hardyZ t = 0) : ∃ m : ℕ, Complex.zetaZeroPosOrd m = t := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hξ : TauCeti.LFunctions.zetaEntireCompletion s = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero (by simp [s])
      (fun h ↦ by have := congrArg Complex.re h; simp [s] at this)).mpr
      ((hardyZ_eq_zero_iff t).mp hZ)
  set ρ : Complex.ZetaZeroSupport :=
    ⟨s, (Complex.divisor_zetaEntireCompletion_ne_zero_iff s).mpr hξ⟩
  set i : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  have him : (Complex.zetaZeroVal i).im = t := by simp [i, ρ, s, Complex.zetaZeroVal_def]
  exact ⟨Complex.upperHalfZetaZeroEquivNat.symm ⟨i, by linarith⟩, by
    rw [Complex.zetaZeroPosOrd_def, Equiv.apply_symm_apply]; exact him⟩

private lemma hardyZ_ne_zero_on_Ioo {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo (Complex.zetaZeroPosOrd k) (Complex.zetaZeroPosOrd (k + 1))) :
    hardyZ t ≠ 0 := fun hZ ↦ by
  obtain ⟨m, hm⟩ := exists_zetaZeroPosOrd_eq_of_hardyZ_eq_zero
    ((Complex.zetaZeroPosOrd_pos k).trans ht.1) hZ
  have h1 : k < m := by
    by_contra h; linarith [Complex.zetaZeroPosOrd_mono (Nat.le_of_not_lt h), ht.1, hm]
  have h2 : m < k + 1 := by
    by_contra h; linarith [Complex.zetaZeroPosOrd_mono (Nat.le_of_not_lt h), ht.2, hm]
  omega

/-- Nonvanishing witness for `Z₁` in the open upper half-plane. -/
theorem exists_Z1_upperHalf_ne_zero : ∃ w : ℂ, 0 < w.im ∧ Z1 w ≠ 0 := by
  obtain ⟨T_lb, hT_lb, hcenter⟩ := exists_one_fourth_le_norm_Z1_two_add
  refine ⟨(2 : ℂ) + (T_lb : ℂ) * I, by simp; linarith, fun h0 ↦ ?_⟩
  have := hcenter T_lb le_rfl; rw [h0, norm_zero] at this; norm_num at this

/-- Finiteness and `Finset` packaging of zeros of `Z₁` on any compact upper-half-plane rectangle. -/
theorem exists_Z1ZerosInRect (a b y₁ y₂ : ℝ) (hy₁ : 0 < y₁) :
    ∃ S : Finset ℂ, ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ Set.Icc a b ×ℂ Set.Icc y₁ y₂ ∧ Z1 ρ = 0 := by
  classical
  obtain ⟨w, hw, hwnz⟩ := exists_Z1_upperHalf_ne_zero
  have hfin : {z ∈ Set.Icc a b ×ℂ Set.Icc y₁ y₂ | Z1 z = 0}.Finite :=
    analyticOnNhd_Z1_upperHalf.finite_setOf_mem_and_eq_zero_of_isCompact
      (convex_halfSpace_im_gt 0).isPreconnected hw hwnz
      (isCompact_Icc.reProdIm isCompact_Icc) (fun z hz ↦ hy₁.trans_le hz.2.1)
  exact ⟨hfin.toFinset, fun ρ ↦ by simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]⟩

/-- Conditional version under `(hRH : RiemannHypothesis)` of `exists_norm_zetaProd_le`:
vertical-strip bound on `‖ζ(s) ζ(1 - s)‖` across `-1 ≤ Re s ≤ 2`. -/
theorem exists_norm_zetaProd_le_of_rh (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ s.im →
      ‖zetaProd s‖ ≤ C * s.im ^ (|s.re - 1 / 2| + 2 * δ) := by
  obtain ⟨C₁, hC₁, h1⟩ := hRH.exists_norm_riemannZeta_le_of_half_le_re hδ
  obtain ⟨C₂, hC₂, h2⟩ := hRH.exists_norm_riemannZeta_le_of_le_half (σ₀ := -1) (by norm_num) hδ
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun s hlo hhi him ↦ ?_⟩
  have him_pos : 0 < s.im := by linarith
  have habs_s : |s.im| = s.im := abs_of_pos him_pos
  have habs_1s : |(1 - s).im| = s.im := by simp [habs_s]
  rw [zetaProd, norm_mul]
  rcases le_total (1 / 2 : ℝ) s.re with hge | hle
  · have hb1 : ‖riemannZeta s‖ ≤ C₁ * s.im ^ δ := by
      have h := h1 s hge (by rw [habs_s]; exact him); rwa [habs_s] at h
    have hb2 : ‖riemannZeta (1 - s)‖ ≤ C₂ * s.im ^ (s.re - 1 / 2 + δ) := by
      have h := h2 (1 - s) (by simp; linarith) (by simp; linarith) (by rw [habs_1s]; exact him)
      rwa [habs_1s, show (1 / 2 : ℝ) - (1 - s).re + δ = s.re - 1 / 2 + δ by simp; ring] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)).trans_eq <| by
      rw [show C₁ * s.im ^ δ * (C₂ * s.im ^ (s.re - 1 / 2 + δ)) =
        C₁ * C₂ * (s.im ^ δ * s.im ^ (s.re - 1 / 2 + δ)) by ring, ← Real.rpow_add him_pos]
      congr 2; ring
  · have hb1 : ‖riemannZeta s‖ ≤ C₂ * s.im ^ (1 / 2 - s.re + δ) := by
      have h := h2 s hlo hle (by rw [habs_s]; exact him); rwa [habs_s] at h
    have hb2 : ‖riemannZeta (1 - s)‖ ≤ C₁ * s.im ^ δ := by
      have h := h1 (1 - s) (by simp; linarith) (by rw [habs_1s]; exact him); rwa [habs_1s] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)).trans_eq <| by
      rw [show C₂ * s.im ^ (1 / 2 - s.re + δ) * (C₁ * s.im ^ δ) =
        C₁ * C₂ * (s.im ^ (1 / 2 - s.re + δ) * s.im ^ δ) by ring, ← Real.rpow_add him_pos]
      congr 2; ring

/-- Unconditional headline version of `exists_norm_zetaProd_le_of_rh` using the registered
`RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: vertical-strip bound on
`‖ζ(s) ζ(1 - s)‖` across `-1 ≤ Re s ≤ 2`. -/
theorem exists_norm_zetaProd_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ s.im →
      ‖zetaProd s‖ ≤ C * s.im ^ (|s.re - 1 / 2| + 2 * δ) :=
  exists_norm_zetaProd_le_of_rh RiemannZeta.riemannHypothesis hδ

/-- On the critical line `s = 1 / 2 + i t`, `ζ(s) ζ(1 - s) = ‖ζ(1 / 2 + i t)‖²`. -/
theorem zetaProd_criticalLine (t : ℝ) :
    zetaProd ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : 1 - ((1 / 2 : ℂ) + (t : ℂ) * I) = conj ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp; norm_num
  rw [zetaProd, hconj, riemannZeta_conj, Complex.mul_conj, Complex.sq_norm]

/-- Conditional version under `(hRH : RiemannHypothesis)` of
`exists_residueSum_sub_extremaSum_le`: bijection comparison between the rectangular `Z₁`-zero
residue sum and `extremaSecondMomentSum T`. -/
theorem exists_residueSum_sub_extremaSum_le_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ T_r : ℝ, 100 ≤ T_r ∧ ∀ T T' c y₀ : ℝ, T_r ≤ T → T ≤ T' → T' ≤ T + 1 →
      1 < c → c ≤ 3 / 2 → 1 ≤ y₀ → y₀ ≤ 2 →
      ∀ S : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ Set.Icc (1 - c) c ×ℂ Set.Icc y₀ T' ∧ Z1 ρ = 0) →
        ‖(∑ ρ ∈ S, resTerm ρ) - (extremaSecondMomentSum T : ℂ)‖ ≤
          C * T ^ ((1 / 2 : ℝ) + ε) := by
  classical
  obtain ⟨T_rh, hT_rh, hZ1_rh⟩ := Z1_re_eq_half_of_im_ge_of_rh hRH
  obtain ⟨T_ext, _, hExt⟩ := existsUnique_local_extremum_between_zeros_of_rh hRH
  obtain ⟨T_g, _, hGap⟩ := exists_zetaZeroPosOrd_mem_Ioo
  obtain ⟨C_j, hC_j, T_j, _, hJen⟩ := exists_sum_analyticOrderNatAt_Z1_le
  obtain ⟨C_F, hC_F, hF_bd⟩ := exists_norm_zetaProd_le_of_rh hRH (half_pos (half_pos hε))
  obtain ⟨C_lg, hC_lg1, T_lg, _, hT_lg⟩ := exists_log_pow_le_rpow 1 (half_pos hε)
  set T₁ := max (max T_rh T_ext) T_g
  have hT₁_ge : 100 ≤ T₁ := hT_rh.trans ((le_max_left _ _).trans (le_max_left _ _))
  set T₁' := T₁ + 100
  obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := hGap T₁ (le_max_right _ _)
  obtain ⟨S_fix, hS_fix⟩ := exists_Z1ZerosInRect (-1) 2 1 T₁' zero_lt_one
  set M_lo_S := ∑ ρ ∈ S_fix, ‖resTerm ρ‖
  set M_lo_K := ∑ k ∈ (finite_zetaZeroPosOrd_le T₁').toFinset, extremaTerm k
  have hM_lo : 0 ≤ M_lo_S + M_lo_K := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ extremaTerm_nonneg k)
  set C_all := M_lo_S + M_lo_K + C_F * 2 ^ (ε / 2) +
    C_j * (C_lg * 2 ^ (ε / 2)) * (C_F * 2 ^ (ε / 2)) + 1
  set T_r := max (max T₁' T_j) (max T_lg 200)
  refine ⟨C_all, by positivity, T_r,
    by linarith [le_max_right T_lg (200 : ℝ), le_max_right (max T₁' T_j) (max T_lg 200)],
    fun T T' c y₀ hT hTT' hT'1 hc1 hc32 hy₀1 hy₀2 S hS ↦ ?_⟩
  simp only [T_r, max_le_iff] at hT; rcases hT with ⟨⟨hT_T₁', hT_Tj⟩, ⟨hT_Tlg, hT_200⟩⟩
  have hT_pos : 0 < T := by linarith
  have hT_one_le : 1 ≤ T ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow (by linarith) (by positivity)
  have hmem : ∀ (t : ℝ) (k : ℕ),
      k ∈ (finite_zetaZeroPosOrd_le t).toFinset ↔ Complex.zetaZeroPosOrd k ≤ t :=
    fun t k ↦ Set.Finite.mem_toFinset _
  set K_T := (finite_zetaZeroPosOrd_le T).toFinset
  let kOf : ℝ → ℕ := fun t ↦ if h : (finite_zetaZeroPosOrd_le t).toFinset.Nonempty then
    (finite_zetaZeroPosOrd_le t).toFinset.max' h else 0
  have hkOf_spec : ∀ t : ℝ, T₁' ≤ t → hardyZ t ≠ 0 →
      T₁ < Complex.zetaZeroPosOrd (kOf t) ∧ Complex.zetaZeroPosOrd (kOf t) < t ∧
      t < Complex.zetaZeroPosOrd (kOf t + 1) := fun t ht hZt ↦ by
    have hj₀_mem : j₀ ∈ (finite_zetaZeroPosOrd_le t).toFinset := (hmem t j₀).mpr (by linarith)
    have hne : (finite_zetaZeroPosOrd_le t).toFinset.Nonempty := ⟨j₀, hj₀_mem⟩
    have hk_eq : kOf t = (finite_zetaZeroPosOrd_le t).toFinset.max' hne := by
      simp only [kOf, hne, ↓reduceDIte]
    have hjk : j₀ ≤ kOf t := hk_eq ▸ Finset.le_max' _ j₀ hj₀_mem
    have hk_le : Complex.zetaZeroPosOrd (kOf t) ≤ t :=
      (hmem t _).mp (hk_eq ▸ Finset.max'_mem _ hne)
    refine ⟨lt_of_lt_of_le hj₀_lo (Complex.zetaZeroPosOrd_mono hjk),
      lt_of_le_of_ne hk_le fun hEq ↦ hZt (hEq ▸ hardyZ_zetaZeroPosOrd hRH (kOf t)), ?_⟩
    by_contra hle; push Not at hle
    have hle' := Finset.le_max' _ (kOf t + 1) ((hmem t _).mpr hle); rw [← hk_eq] at hle'; omega
  have hkOf_eq_of_Ioo : ∀ (k : ℕ) (t : ℝ),
      Complex.zetaZeroPosOrd k < t → t < Complex.zetaZeroPosOrd (k + 1) → kOf t = k :=
    fun k t hlt1 hlt2 ↦ by
      have hk_mem : k ∈ (finite_zetaZeroPosOrd_le t).toFinset := (hmem t k).mpr hlt1.le
      have hne : (finite_zetaZeroPosOrd_le t).toFinset.Nonempty := ⟨k, hk_mem⟩
      have hk_eq : kOf t = (finite_zetaZeroPosOrd_le t).toFinset.max' hne := by
        simp only [kOf, hne, ↓reduceDIte]
      refine le_antisymm ?_ (hk_eq ▸ Finset.le_max' _ k hk_mem)
      by_contra hgt; push Not at hgt
      have hord : Complex.zetaZeroPosOrd (kOf t) ≤ t :=
        (hmem t _).mp (hk_eq ▸ Finset.max'_mem _ hne)
      linarith [Complex.zetaZeroPosOrd_mono (Nat.succ_le_of_lt hgt)]
  have hExt_k : ∀ k : ℕ, T₁ ≤ Complex.zetaZeroPosOrd k →
      Complex.zetaZeroPosOrd k < Complex.zetaZeroPosOrd (k + 1) →
      ∃ γ₁ ∈ Set.Ioo (Complex.zetaZeroPosOrd k) (Complex.zetaZeroPosOrd (k + 1)),
        (∀ t ∈ Set.Ioo (Complex.zetaZeroPosOrd k) (Complex.zetaZeroPosOrd (k + 1)),
          Z1 ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 ↔ t = γ₁) ∧ hardyZ γ₁ ≠ 0 ∧
        extremaTerm k = ‖riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * I)‖ ^ 2 ∧
        analyticOrderNatAt Z1 ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) = 1 := fun k hk hlt ↦ by
    obtain ⟨γ₁, hγ₁, huniq, _, _, hmax, hord⟩ := hExt
      (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hk) hlt
      (hardyZ_zetaZeroPosOrd hRH k) (hardyZ_zetaZeroPosOrd hRH (k + 1))
      (fun _ ht ↦ hardyZ_ne_zero_on_Ioo ht)
    refine ⟨γ₁, hγ₁, fun t ht ↦ by rw [← deriv_hardyZ_eq_zero_iff, huniq t ht],
      hardyZ_ne_zero_on_Ioo hγ₁, ?_, by rw [analyticOrderNatAt, hord]; rfl⟩
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_mem_Icc_eq_extremaTerm k
    refine le_antisymm ?_ (le_csSup (isCompact_Icc.image
      continuous_norm_zeta_sq_criticalLine).bddAbove ⟨γ₁, ⟨hγ₁.1.le, hγ₁.2.le⟩, rfl⟩)
    rw [← ht₀_eq]
    rcases eq_or_ne t₀ γ₁ with rfl | hne
    · exact le_rfl
    · exact pow_le_pow_left₀ (norm_nonneg _) (hmax t₀ ht₀ hne).le 2
  have hcrit_bd : ∀ t : ℝ, 2 ≤ t → t ≤ 2 * T →
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ C_F * 2 ^ (ε / 2) * T ^ (ε / 2) :=
    fun t ht2 htT ↦ by
      have hf := hF_bd ((1 / 2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp; norm_num)
        (by simpa using ht2)
      rw [zetaProd_criticalLine, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        show ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 by simp,
        show ((1 / 2 : ℂ) + (t : ℂ) * I).im = t by simp, sub_self, abs_zero, zero_add,
        show 2 * (ε / 2 / 2) = ε / 2 by ring] at hf
      have hpow : t ^ (ε / 2) ≤ 2 ^ (ε / 2) * T ^ (ε / 2) := by
        rw [← Real.mul_rpow zero_le_two hT_pos.le]
        exact Real.rpow_le_rpow (by linarith) htT (by positivity)
      exact (hf.trans (mul_le_mul_of_nonneg_left hpow hC_F.le)).trans_eq (by ring)
  let S_lo := S.filter fun ρ ↦ ρ.im < T₁'
  let S_hi := S.filter fun ρ ↦ T₁' ≤ ρ.im
  let S_hi_nz := S_hi.filter fun ρ ↦ riemannZeta ρ ≠ 0
  let S_match := S_hi_nz.filter fun ρ ↦ kOf ρ.im ∈ K_T
  let S_extra := S_hi_nz.filter fun ρ ↦ kOf ρ.im ∉ K_T
  have hS_hi_props : ∀ ρ ∈ S_hi_nz,
      ρ.re = 1 / 2 ∧ ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * I ∧ hardyZ ρ.im ≠ 0 ∧
      analyticOrderNatAt Z1 ρ = 1 ∧ resTerm ρ = (extremaTerm (kOf ρ.im) : ℂ) := fun ρ hρ ↦ by
    have hρhi := (Finset.mem_filter.mp hρ).1
    have hρ_im : T₁' ≤ ρ.im := (Finset.mem_filter.mp hρhi).2
    have hρ_Z1 : Z1 ρ = 0 := ((hS ρ).mp (Finset.mem_filter.mp hρhi).1).2
    have hρ_re : ρ.re = 1 / 2 :=
      hZ1_rh ρ (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (by linarith)) hρ_Z1
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * I := by apply Complex.ext <;> simp [hρ_re]
    have hρ_hZ : hardyZ ρ.im ≠ 0 :=
      fun h0 ↦ (Finset.mem_filter.mp hρ).2 (hρ_eq ▸ (hardyZ_eq_zero_iff ρ.im).mp h0)
    obtain ⟨hk_T₁, hk_lo, hk_hi⟩ := hkOf_spec ρ.im hρ_im hρ_hZ
    obtain ⟨γ₁, _, huniq, _, hsup, hord⟩ := hExt_k (kOf ρ.im) hk_T₁.le (hk_lo.trans hk_hi)
    have hγ₁_eq : ρ.im = γ₁ := (huniq ρ.im ⟨hk_lo, hk_hi⟩).mp (hρ_eq ▸ hρ_Z1)
    have hord' : analyticOrderNatAt Z1 ρ = 1 := by rwa [hρ_eq, hγ₁_eq]
    refine ⟨hρ_re, hρ_eq, hρ_hZ, hord', ?_⟩
    rw [resTerm, hord', Nat.cast_one, one_mul]; conv_lhs => rw [hρ_eq]
    rw [zetaProd_criticalLine, hsup, hγ₁_eq]
  have hS_inj : Set.InjOn (fun ρ : ℂ ↦ kOf ρ.im) (S_match : Set ℂ) := fun ρ₁ h₁ ρ₂ h₂ hEq ↦ by
    dsimp only at hEq
    have h1nz := (Finset.mem_filter.mp h₁).1; have h2nz := (Finset.mem_filter.mp h₂).1
    have h1 := hS_hi_props ρ₁ h1nz; have h2 := hS_hi_props ρ₂ h2nz
    have h1hi := (Finset.mem_filter.mp h1nz).1; have h2hi := (Finset.mem_filter.mp h2nz).1
    obtain ⟨hk1, hk1_lo, hk1_hi⟩ := hkOf_spec ρ₁.im (Finset.mem_filter.mp h1hi).2 h1.2.2.1
    obtain ⟨_, hk2_lo, hk2_hi⟩ := hkOf_spec ρ₂.im (Finset.mem_filter.mp h2hi).2 h2.2.2.1
    rw [← hEq] at hk2_lo hk2_hi
    obtain ⟨_, _, huniq, _, _, _⟩ := hExt_k (kOf ρ₁.im) hk1.le (hk1_lo.trans hk1_hi)
    have heq1 := (huniq ρ₁.im ⟨hk1_lo, hk1_hi⟩).mp
      (h1.2.1 ▸ ((hS ρ₁).mp (Finset.mem_filter.mp h1hi).1).2)
    have heq2 := (huniq ρ₂.im ⟨hk2_lo, hk2_hi⟩).mp
      (h2.2.1 ▸ ((hS ρ₂).mp (Finset.mem_filter.mp h2hi).1).2)
    rw [h1.2.1, h2.2.1, heq1, heq2]
  let K_img := S_match.image (fun ρ ↦ kOf ρ.im)
  have hK_img_sub : K_img ⊆ K_T := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨ρ, hρ, rfl⟩; exact (Finset.mem_filter.mp hρ).2
  have hS_decomp : ∑ ρ ∈ S, resTerm ρ =
      (∑ ρ ∈ S_lo, resTerm ρ) + (∑ ρ ∈ S_extra, resTerm ρ) + ∑ k ∈ K_img, (extremaTerm k : ℂ) := by
    have h1 : S = S_lo ∪ S_hi := by
      ext ρ; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ (lt_or_ge ρ.im T₁').imp (⟨h, ·⟩) (⟨h, ·⟩),
        by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    have hhi_eq : ∑ ρ ∈ S_hi, resTerm ρ = ∑ ρ ∈ S_hi_nz, resTerm ρ := by
      have hzero : ∑ ρ ∈ S_hi.filter (fun ρ ↦ ¬riemannZeta ρ ≠ 0), resTerm ρ = 0 :=
        Finset.sum_eq_zero fun ρ hρ ↦ by
          simp [resTerm, zetaProd, not_not.mp (Finset.mem_filter.mp hρ).2]
      have hpart := Finset.sum_filter_add_sum_filter_not S_hi (fun ρ ↦ riemannZeta ρ ≠ 0) resTerm
      dsimp only [S_hi_nz]; linear_combination -hpart + hzero
    have hsum_match : ∑ ρ ∈ S_match, resTerm ρ = ∑ k ∈ K_img, (extremaTerm k : ℂ) := by
      rw [Finset.sum_image hS_inj]
      exact Finset.sum_congr rfl fun ρ hρ ↦ (hS_hi_props ρ (Finset.mem_filter.mp hρ).1).2.2.2.2
    conv_lhs =>
      rw [h1, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ a b ↦ not_lt_of_ge b a), hhi_eq,
        ← Finset.sum_filter_add_sum_filter_not S_hi_nz (fun ρ ↦ kOf ρ.im ∈ K_T)]
    rw [hsum_match]; ring
  have hK_decomp : (extremaSecondMomentSum T : ℂ) =
      (∑ k ∈ K_img, (extremaTerm k : ℂ)) + ∑ k ∈ K_T \ K_img, (extremaTerm k : ℂ) := by
    rw [extremaSecondMomentSum_def, Complex.ofReal_sum, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hK_img_sub]
  have hbd_lo : ‖∑ ρ ∈ S_lo, resTerm ρ‖ ≤ M_lo_S :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ by
      have hρm := (hS ρ).mp (Finset.mem_filter.mp hρ).1
      exact (hS_fix ρ).mpr ⟨⟨⟨by linarith [hρm.1.1.1], by linarith [hρm.1.1.2]⟩,
        ⟨by linarith [hρm.1.2.1], (Finset.mem_filter.mp hρ).2.le⟩⟩, hρm.2⟩)
      (fun _ _ _ ↦ norm_nonneg _))
  have hbd_extra : ‖∑ ρ ∈ S_extra, resTerm ρ‖ ≤
      C_j * (C_lg * 2 ^ (ε / 2)) * (C_F * 2 ^ (ε / 2)) * T ^ ((1 / 2 : ℝ) + ε) := by
    obtain ⟨S_b5, hS_b5⟩ := exists_Z1ZerosInClosedBall ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I) 5
      (by simp; linarith) exists_Z1_upperHalf_ne_zero
    have hsub5 : S_extra ⊆ S_b5 := fun ρ hρ ↦ by
      have hnz := (Finset.mem_filter.mp hρ).1; have hhi := (Finset.mem_filter.mp hnz).1
      have hp := hS_hi_props ρ hnz; have hρm := (hS ρ).mp (Finset.mem_filter.mp hhi).1
      have hk_gt : T < Complex.zetaZeroPosOrd (kOf ρ.im) := by
        by_contra hle; exact (Finset.mem_filter.mp hρ).2 ((hmem T _).mpr (not_lt.mp hle))
      obtain ⟨_, hk_lo, _⟩ := hkOf_spec ρ.im (Finset.mem_filter.mp hhi).2 hp.2.2.1
      refine (hS_b5 ρ).mpr ⟨?_, hρm.2⟩
      rw [mem_closedBall, dist_eq_norm]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
        have : |(ρ - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).re| ≤ 3 / 2 := by simp [hp.1]; norm_num
        have : |(ρ - ((2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp [abs_le]; constructor <;> linarith [hρm.1.2.2]
        linarith)
    have hcard_le : (S_extra.card : ℝ) ≤ C_j * ((C_lg * 2 ^ (ε / 2)) * T ^ (ε / 2)) := by
      have h1 : S_extra.card ≤ ∑ ρ ∈ S_b5, analyticOrderNatAt Z1 ρ := by
        have hones : ∑ ρ ∈ S_extra, analyticOrderNatAt Z1 ρ = S_extra.card := by
          trans ∑ _ρ ∈ S_extra, 1
          · exact Finset.sum_congr rfl fun ρ hρ ↦
              (hS_hi_props ρ (Finset.mem_filter.mp hρ).1).2.2.2.1
          · simp
        exact hones ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub5 fun _ _ _ ↦ Nat.zero_le _
      have h2 := hJen (T + 1 / 2) (by linarith) S_b5 hS_b5
      have hlog := hT_lg (2 * T) (by linarith)
      rw [pow_one, Real.mul_rpow zero_le_two hT_pos.le] at hlog
      have h3 : Real.log (T + 1 / 2 + 2) ≤ (C_lg * 2 ^ (ε / 2)) * T ^ (ε / 2) :=
        ((Real.log_le_log (by linarith) (by linarith : T + 1 / 2 + 2 ≤ 2 * T)).trans hlog).trans_eq
          (by ring)
      exact ((Nat.cast_le.mpr h1).trans h2).trans (mul_le_mul_of_nonneg_left h3 hC_j.le)
    have hterm_bd : ∀ ρ ∈ S_extra, ‖resTerm ρ‖ ≤ (C_F * 2 ^ (ε / 2)) * T ^ (ε / 2) := fun ρ hρ ↦ by
      have hnz := (Finset.mem_filter.mp hρ).1; have hhi := (Finset.mem_filter.mp hnz).1
      have hp := hS_hi_props ρ hnz; have hρm := (hS ρ).mp (Finset.mem_filter.mp hhi).1
      have hρ_im' : T₁' ≤ ρ.im := (Finset.mem_filter.mp hhi).2
      rw [resTerm, hp.2.2.2.1, Nat.cast_one, one_mul]
      conv_lhs => rw [hp.2.1]
      rw [zetaProd_criticalLine, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact hcrit_bd ρ.im (by linarith) (by linarith [hρm.1.2.2])
    calc ‖∑ ρ ∈ S_extra, resTerm ρ‖ ≤ (S_extra.card : ℝ) * ((C_F * 2 ^ (ε / 2)) * T ^ (ε / 2)) :=
          (norm_sum_le _ _).trans (by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_bd)
      _ ≤ (C_j * ((C_lg * 2 ^ (ε / 2)) * T ^ (ε / 2))) * ((C_F * 2 ^ (ε / 2)) * T ^ (ε / 2)) := by
          gcongr
      _ = C_j * (C_lg * 2 ^ (ε / 2)) * (C_F * 2 ^ (ε / 2)) * T ^ ε := by
          have : T ^ (ε / 2) * T ^ (ε / 2) = T ^ ε := by rw [← Real.rpow_add hT_pos]; ring_nf
          linear_combination (C_j * (C_lg * 2 ^ (ε / 2)) * (C_F * 2 ^ (ε / 2))) * this
      _ ≤ C_j * (C_lg * 2 ^ (ε / 2)) * (C_F * 2 ^ (ε / 2)) * T ^ ((1 / 2 : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  have hbd_diffK : ‖∑ k ∈ K_T \ K_img, (extremaTerm k : ℂ)‖ ≤
      M_lo_K + C_F * 2 ^ (ε / 2) * T ^ ((1 / 2 : ℝ) + ε) := by
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ extremaTerm_nonneg k)]
    let K_diff := K_T \ K_img
    let K_hi := K_diff.filter fun k ↦ ¬Complex.zetaZeroPosOrd k ≤ T₁'
    let K_hi_str := K_hi.filter fun k ↦ Complex.zetaZeroPosOrd k < Complex.zetaZeroPosOrd (k + 1)
    have hlo_le : ∑ k ∈ K_diff.filter (fun k ↦ Complex.zetaZeroPosOrd k ≤ T₁'),
        extremaTerm k ≤ M_lo_K :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ (hmem T₁' k).mpr (Finset.mem_filter.mp hk).2) (fun k _ _ ↦ extremaTerm_nonneg k)
    have hhi_eq : ∑ k ∈ K_hi, extremaTerm k = ∑ k ∈ K_hi_str, extremaTerm k := by
      rw [← Finset.sum_filter_add_sum_filter_not K_hi
        (fun k ↦ Complex.zetaZeroPosOrd k < Complex.zetaZeroPosOrd (k + 1)) extremaTerm,
        Finset.sum_eq_zero (fun k hk ↦ extremaTerm_eq_zero_of_eq_of_rh hRH
          (le_antisymm (Complex.zetaZeroPosOrd_mono (Nat.le_succ k))
            (not_lt.mp (Finset.mem_filter.mp hk).2))), add_zero]
    have hstr_prop : ∀ k ∈ K_hi_str, T' < Complex.zetaZeroPosOrd (k + 1) ∧
        extremaTerm k ≤ C_F * 2 ^ (ε / 2) * T ^ ((1 / 2 : ℝ) + ε) := fun k hk ↦ by
      have hk_hi := (Finset.mem_filter.mp hk).1
      have hk_diff := (Finset.mem_filter.mp hk_hi).1
      have hk_gt : T₁' < Complex.zetaZeroPosOrd k := not_le.mp (Finset.mem_filter.mp hk_hi).2
      have hk_KT := (Finset.mem_sdiff.mp hk_diff).1
      have hk_leT : Complex.zetaZeroPosOrd k ≤ T := (hmem T k).mp hk_KT
      obtain ⟨γ₁, hγ₁, huniq, hhZ, hsup, _⟩ := hExt_k k (by linarith) (Finset.mem_filter.mp hk).2
      have hγ₁_gtT' : T' < γ₁ := by
        by_contra hle; push Not at hle
        set ρ : ℂ := (1 / 2 : ℂ) + (γ₁ : ℂ) * I
        have hρS : ρ ∈ S := (hS ρ).mpr ⟨⟨⟨by simp [ρ]; linarith, by simp [ρ]; linarith⟩,
          ⟨by simp [ρ]; linarith [hγ₁.1], by simpa [ρ] using hle⟩⟩, (huniq γ₁ hγ₁).mpr rfl⟩
        have hρ_nz : ρ ∈ S_hi_nz := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hρS, by simp [ρ]; linarith [hγ₁.1]⟩,
            (hardyZ_eq_zero_iff γ₁).not.mp hhZ⟩
        have hkOf_ρ : kOf ρ.im = k := by simpa [ρ] using hkOf_eq_of_Ioo k γ₁ hγ₁.1 hγ₁.2
        exact (Finset.mem_sdiff.mp hk_diff).2
          (Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ_nz, hkOf_ρ.symm ▸ hk_KT⟩, hkOf_ρ⟩)
      obtain ⟨j₁, hj₁_lo, hj₁_hi⟩ := hGap T (le_trans (le_max_right _ _) (by linarith))
      have hkj₁ : k < j₁ := by
        by_contra hle; linarith [Complex.zetaZeroPosOrd_mono (Nat.le_of_not_lt hle), hk_leT, hj₁_lo]
      have hγ₁_lt : γ₁ < T + 100 :=
        hγ₁.2.trans_le ((Complex.zetaZeroPosOrd_mono (Nat.succ_le_of_lt hkj₁)).trans hj₁_hi.le)
      refine ⟨hγ₁_gtT'.trans hγ₁.2, hsup.trans_le <|
        (hcrit_bd γ₁ (by linarith [hγ₁.1]) (by linarith)).trans <|
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)⟩
    have hcard_str : K_hi_str.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have h2 : Complex.zetaZeroPosOrd k₂ ≤ T := (hmem T k₂).mp
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).1).1
        linarith [(hstr_prop k₁ hk₁).1, Complex.zetaZeroPosOrd_mono (Nat.succ_le_of_lt hlt)]
      · rfl
      · have h1 : Complex.zetaZeroPosOrd k₁ ≤ T := (hmem T k₁).mp
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1).1).1
        linarith [(hstr_prop k₂ hk₂).1, Complex.zetaZeroPosOrd_mono (Nat.succ_le_of_lt hgt)]
    have hstr_sum : ∑ k ∈ K_hi_str, extremaTerm k ≤
        C_F * 2 ^ (ε / 2) * T ^ ((1 / 2 : ℝ) + ε) := by
      have h1 : ∑ k ∈ K_hi_str, extremaTerm k ≤
          (K_hi_str.card : ℝ) * (C_F * 2 ^ (ε / 2) * T ^ ((1 / 2 : ℝ) + ε)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum fun k hk ↦ (hstr_prop k hk).2
      exact h1.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_str)
        (by positivity)).trans_eq (one_mul _))
    linarith [(Finset.sum_filter_add_sum_filter_not K_diff (fun k ↦ Complex.zetaZeroPosOrd k ≤ T₁')
      extremaTerm).symm, hlo_le, hhi_eq, hstr_sum]
  rw [hS_decomp, hK_decomp,
    show ((∑ ρ ∈ S_lo, resTerm ρ) + (∑ ρ ∈ S_extra, resTerm ρ) +
        ∑ k ∈ K_img, (extremaTerm k : ℂ)) -
      ((∑ k ∈ K_img, (extremaTerm k : ℂ)) + ∑ k ∈ K_T \ K_img, (extremaTerm k : ℂ)) =
      (∑ ρ ∈ S_lo, resTerm ρ) + (∑ ρ ∈ S_extra, resTerm ρ) -
        ∑ k ∈ K_T \ K_img, (extremaTerm k : ℂ) by ring]
  have htri : ‖(∑ ρ ∈ S_lo, resTerm ρ) + (∑ ρ ∈ S_extra, resTerm ρ) -
        ∑ k ∈ K_T \ K_img, (extremaTerm k : ℂ)‖ ≤
      ‖∑ ρ ∈ S_lo, resTerm ρ‖ + ‖∑ ρ ∈ S_extra, resTerm ρ‖ +
        ‖∑ k ∈ K_T \ K_img, (extremaTerm k : ℂ)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hM_scale := le_mul_of_one_le_right hM_lo hT_one_le
  have hC_exp : C_all * T ^ ((1 / 2 : ℝ) + ε) =
      (M_lo_S + M_lo_K) * T ^ ((1 / 2 : ℝ) + ε) + C_F * 2 ^ (ε / 2) * T ^ ((1 / 2 : ℝ) + ε) +
      C_j * (C_lg * 2 ^ (ε / 2)) * (C_F * 2 ^ (ε / 2)) * T ^ ((1 / 2 : ℝ) + ε) +
      T ^ ((1 / 2 : ℝ) + ε) := by dsimp [C_all]; ring
  linarith

/-- Unconditional headline version of `exists_residueSum_sub_extremaSum_le_of_rh` using the
registered `RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: bijection comparison
between the rectangular `Z₁`-zero residue sum and `extremaSecondMomentSum T`. -/
theorem exists_residueSum_sub_extremaSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ T_r : ℝ, 100 ≤ T_r ∧ ∀ T T' c y₀ : ℝ, T_r ≤ T → T ≤ T' → T' ≤ T + 1 →
      1 < c → c ≤ 3 / 2 → 1 ≤ y₀ → y₀ ≤ 2 →
      ∀ S : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ Set.Icc (1 - c) c ×ℂ Set.Icc y₀ T' ∧ Z1 ρ = 0) →
        ‖(∑ ρ ∈ S, resTerm ρ) - (extremaSecondMomentSum T : ℂ)‖ ≤
          C * T ^ ((1 / 2 : ℝ) + ε) :=
  exists_residueSum_sub_extremaSum_le_of_rh RiemannZeta.riemannHypothesis hε

end Papers.arxiv_2411_05573
