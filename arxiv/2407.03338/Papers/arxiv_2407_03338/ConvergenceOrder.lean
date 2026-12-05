module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2407_03338.Defs
public import Papers.arxiv_2407_03338.ModeEvolution
public import Papers.arxiv_2407_03338.PseudoFourier

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modal Convergence Orders and 2D Tensor-Product Plane Waves (`arXiv:2407.03338v1`)

Modal and uniform nodewise `O(h^6)` asymptotic expansions, fourth-order uniform
convergence for general `|c| ≤ 1`, optimal fifth-order global convergence and sixth-order
low-frequency accuracy at `c = -4 / 13` (for both `0 < ω` and general integer modes `ω : ℤ`),
and the two-dimensional tensor-product plane-wave convergence theorem (§2.5.1) for Adi Ditkowski,
Anne Le Blanc, and Chi-Wang Shu, *Error Inhibiting Methods for Finite Elements*
(`arXiv:2407.03338v1`). All results are proved under standard Lean axioms.

## Source correspondence

* `16_05_2024.tex` (`arXiv:2407.03338v1`):
  - Appendix A, lines 1984–2005:
    `pseudoFourierModeSol_asymptotic_decomp`, `pseudoFourierModeSol_nodewise_asymptotic`,
    `pseudoFourierModeSol_error_fourth_order`, `pseudoFourierModeSol_optimal_fifth_order`.
  - Section 2.5.1, lines 1497–1542:
    `pseudoFourierMode2D`, `pseudoFourierModeSol2D`, `hasDerivAt_pseudoFourierModeSol2D`,
    `pseudoFourierModeSol2D_four_mode_decomp`, `pseudoFourierModeSol2D_optimal_isBigO`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Asymptotics Filter Matrix Set
open Real (cos sin sqrt)
open Complex (I)
open scoped Topology

namespace Papers.arxiv_2407_03338

/-! ### 1. Modal & Nodewise Asymptotics and Optimal Convergence Orders -/

section ModeAsymptotics

private lemma pow_isBigO_pow_of_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) {m n : ℕ} (hnm : n ≤ m) :
    (fun x ↦ f x ^ m) =O[l] (fun x ↦ f x ^ n) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hf.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx
  have hx' : |f x| < 1 := by simpa [Real.dist_eq] using hx
  simp only [Real.norm_eq_abs, one_mul, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg _) hx'.le hnm

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx ↦ by
  have hant : AntitoneOn (fun y ↦ -f y) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun y _ ↦ (hd y).neg.continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).neg.hasDerivWithinAt)
      (fun y hy ↦ by linarith [hpos y (interior_subset hy)])
  simpa only [h0, neg_zero, neg_nonpos] using hant (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx

private lemma trig_order3_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (0 ≤ x - sin x) ∧ (0 ≤ cos x - (1 - x ^ 2 / 2)) ∧ (0 ≤ sin x - (x - x ^ 3 / 6)) := by
  have dp (n : ℕ) (c y : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ n / c) (n * y ^ (n - 1) / c) y :=
    (hasDerivAt_pow n y).div_const c
  have h1 : ∀ y, 0 ≤ y → 0 ≤ y - sin y := nonneg_of_hasDerivAt_nonneg (by simp)
    (fun y ↦ (hasDerivAt_id y).fun_sub (Real.hasDerivAt_sin y))
    (fun y _ ↦ by linarith [Real.cos_le_one y])
  have h2 : ∀ y, 0 ≤ y → 0 ≤ cos y - (1 - y ^ 2 / 2) := nonneg_of_hasDerivAt_nonneg (by simp)
    (fun y ↦ (Real.hasDerivAt_cos y).fun_sub ((hasDerivAt_const y 1).fun_sub (dp 2 2 y)))
    (fun y hy ↦ by norm_num; linarith [h1 y hy])
  have h3 : ∀ y, 0 ≤ y → 0 ≤ sin y - (y - y ^ 3 / 6) := nonneg_of_hasDerivAt_nonneg (by simp)
    (fun y ↦ (Real.hasDerivAt_sin y).fun_sub ((hasDerivAt_id y).fun_sub (dp 3 6 y)))
    (fun y hy ↦ by norm_num; linarith [h2 y hy])
  exact ⟨h1 x hx, h2 x hx, h3 x hx⟩

private lemma sin_sub_self_bound (x : ℝ) : |sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · have h := trig_order3_nonneg hx
    rw [abs_of_nonneg hx]; exact abs_le.mpr ⟨by linarith [h.2.2], by linarith [h.1]⟩
  · have h := trig_order3_nonneg (neg_nonneg.mpr hx); rw [Real.sin_neg] at h
    rw [abs_of_nonpos hx]; exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2.2]⟩

private lemma one_sub_cos_isBigO : (fun x : ℝ ↦ 1 - cos x) =O[𝓝 0] (fun x ↦ x ^ 2) := by
  refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun x ↦ ?_)
  have h2 := (trig_order3_nonneg (abs_nonneg x)).2.1
  rw [Real.cos_abs, sq_abs] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.cos_le_one x]),
    abs_of_nonneg (sq_nonneg x)]; linarith

private lemma tendsto_bfdStep_nhdsGT_zero : Tendsto bfdStep atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.mono (eventually_gt_atTop 0) fun N hN ↦ bfdStep_pos hN⟩
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun N : ℕ ↦ 2 * Real.pi * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul (2 * Real.pi)
  exact hmul.congr fun N ↦ by rw [bfdStep_def, div_eq_mul_inv]

private lemma tendsto_bfdStep_zero : Tendsto bfdStep atTop (𝓝 0) :=
  tendsto_bfdStep_nhdsGT_zero.mono_right nhdsWithin_le_nhds

private lemma bfdStep_pow_isBigO {m n : ℕ} (hnm : n ≤ m) :
    (fun N : ℕ ↦ bfdStep N ^ m) =O[atTop] (fun N ↦ bfdStep N ^ n) :=
  pow_isBigO_pow_of_tendsto_zero tendsto_bfdStep_zero hnm

private lemma exp_sub_one_add_bound {y : ℝ} (hy : y ≤ 1 / 2) :
    |Real.exp y - (1 + y)| ≤ y ^ 2 := by
  have hlo : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hhi : Real.exp y ≤ 1 + y + y ^ 2 := by
    rcases le_total 0 y with h0 | h0
    · have hb := Real.exp_bound' h0 (by linarith) (n := 2) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at hb; nlinarith
    · have hfn : ∀ z, 0 ≤ z → 0 ≤ 1 - z + z ^ 2 - Real.exp (-z) :=
        nonneg_of_hasDerivAt_nonneg (by simp)
          (fun z ↦ (((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)).fun_add
            (hasDerivAt_pow 2 z)).fun_sub ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)))
          (fun z hz ↦ by norm_num; linarith [Real.add_one_le_exp (-z)])
      have h := hfn (-y) (neg_nonneg.mpr h0); rw [neg_neg, neg_sq] at h; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exp_bfdSymbol2_isBigO {c : ℝ} (hc : |c| ≤ 1) (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    (fun N : ℕ ↦ Real.exp (t * bfdSymbol2 (bfdStep N) c ω)) =O[atTop]
      (fun N ↦ bfdStep N ^ 6) := by
  have hc2 : c < 2 := by linarith [(abs_le.mp hc).2]
  have h2c : 1 ≤ 2 - c := by linarith [(abs_le.mp hc).2]
  obtain ⟨C, hC⟩ := ((bfdSymbol2_taylor_isBigO hc2 ω).comp_tendsto
    (tendsto_bfdStep_nhdsGT_zero.mono_right (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))).bound
  have hsmall : ∀ᶠ N in atTop,
      ((5 - 6 * c) * ω ^ 2 / 3 - (1 - 3 * c) * ω ^ 4 * bfdStep N ^ 2 / 18) * bfdStep N ^ 2 +
        |C| * bfdStep N ^ 6 ≤ 16 / 3 :=
    (((by fun_prop : Continuous fun h : ℝ ↦ ((5 - 6 * c) * ω ^ 2 / 3 -
      (1 - 3 * c) * ω ^ 4 * h ^ 2 / 18) * h ^ 2 + |C| * h ^ 6).tendsto 0).comp
      tendsto_bfdStep_zero).eventually (Iic_mem_nhds (by norm_num))
  set K : ℝ := 16 * t / 3; have hK : 0 < K := by positivity
  refine IsBigO.of_bound ((3 / K) ^ 3) ?_
  filter_upwards [hC, tendsto_bfdStep_nhdsGT_zero.eventually self_mem_nhdsWithin, hsmall]
    with N hCN hh hsm
  simp only [Function.comp_def, Real.norm_eq_abs] at hCN
  have hQ2_le : bfdSymbol2 (bfdStep N) c ω ≤ -16 / (3 * bfdStep N ^ 2) := by
    have h1 := (abs_le.mp hCN).2; rw [abs_of_pos (pow_pos hh 4)] at h1
    have hle1 : bfdSymbol2 (bfdStep N) c ω ≤ -32 * (2 - c) / (3 * bfdStep N ^ 2) +
        ((5 - 6 * c) * ω ^ 2 / 3 - (1 - 3 * c) * ω ^ 4 * bfdStep N ^ 2 / 18) +
        |C| * bfdStep N ^ 4 := by nlinarith [le_abs_self C, pow_pos hh 4]
    have hmul := mul_le_mul_of_nonneg_right hle1 (sq_nonneg (bfdStep N))
    rw [show (-32 * (2 - c) / (3 * bfdStep N ^ 2) +
        ((5 - 6 * c) * ω ^ 2 / 3 - (1 - 3 * c) * ω ^ 4 * bfdStep N ^ 2 / 18) +
        |C| * bfdStep N ^ 4) * bfdStep N ^ 2 = -32 * (2 - c) / 3 +
        (((5 - 6 * c) * ω ^ 2 / 3 - (1 - 3 * c) * ω ^ 4 * bfdStep N ^ 2 / 18) * bfdStep N ^ 2 +
          |C| * bfdStep N ^ 6) by field_simp [hh.ne']; ring] at hmul
    rw [le_div_iff₀ (by positivity : 0 < 3 * bfdStep N ^ 2)]; linarith
  have hexp_le : Real.exp (t * bfdSymbol2 (bfdStep N) c ω) ≤ Real.exp (-(K / bfdStep N ^ 2)) :=
    Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hQ2_le ht.le
                            dsimp only [K]; linarith [show t * (-16 / (3 * bfdStep N ^ 2)) =
                              -(16 * t / 3 / bfdStep N ^ 2) by ring])
  have hbase : 0 ≤ K / (3 * bfdStep N ^ 2) := by positivity
  have hstep : K / (3 * bfdStep N ^ 2) ≤ Real.exp (K / (3 * bfdStep N ^ 2)) := by
    linarith [Real.add_one_le_exp (K / (3 * bfdStep N ^ 2))]
  have hpow3 : (K / (3 * bfdStep N ^ 2)) ^ 3 ≤ Real.exp (K / bfdStep N ^ 2) := by
    have h3 := pow_le_pow_left₀ hbase hstep 3; rw [← Real.exp_nat_mul] at h3
    simpa only [Nat.cast_ofNat, show 3 * (K / (3 * bfdStep N ^ 2)) = K / bfdStep N ^ 2 by ring]
      using h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hh 6)]
  calc Real.exp (t * bfdSymbol2 (bfdStep N) c ω)
      ≤ Real.exp (-(K / bfdStep N ^ 2)) := hexp_le
    _ = (Real.exp (K / bfdStep N ^ 2))⁻¹ := Real.exp_neg _
    _ ≤ ((K / (3 * bfdStep N ^ 2)) ^ 3)⁻¹ := inv_anti₀ (by positivity) hpow3
    _ = (3 / K) ^ 3 * bfdStep N ^ 6 := by field_simp [hK.ne', hh.ne']

private lemma exp_bfdSymbol1_taylor_isBigO {c : ℝ} (hc : c < 2) (ω t : ℝ) :
    (fun N : ℕ ↦ Real.exp (t * bfdSymbol1 (bfdStep N) c ω) -
      Real.exp (-(ω ^ 2 * t)) *
        (1 + (4 + 13 * c) * ω ^ 6 * bfdStep N ^ 4 / (2880 * (2 - c)) * t))
      =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
  set α : ℝ := (4 + 13 * c) * ω ^ 6 / (2880 * (2 - c))
  have hQ1 : (fun N : ℕ ↦ bfdSymbol1 (bfdStep N) c ω - (-(ω ^ 2) + α * bfdStep N ^ 4))
      =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
    have h8 := ((bfdSymbol1_taylor_isBigO hc ω).comp_tendsto
      (tendsto_bfdStep_nhdsGT_zero.mono_right (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))).trans
      (bfdStep_pow_isBigO (by norm_num : 6 ≤ 8))
    have h6term := (isBigO_refl (fun N : ℕ ↦ bfdStep N ^ 6) atTop).const_mul_left
      (-((4 + 38 * c + c ^ 2) * ω ^ 8 / (64512 * (2 - c) ^ 2)))
    convert h8.add h6term using 1; ext N; dsimp [α]; ring
  let δ : ℕ → ℝ := fun N ↦ t * (bfdSymbol1 (bfdStep N) c ω + ω ^ 2)
  have hδ6 : (fun N ↦ δ N - α * bfdStep N ^ 4 * t) =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
    convert hQ1.const_mul_left t using 1; ext N; dsimp [δ]; ring
  have hδ4 : δ =O[atTop] (fun N ↦ bfdStep N ^ 4) := by
    have hterm := (isBigO_refl (fun N : ℕ ↦ bfdStep N ^ 4) atTop).const_mul_left (α * t)
    convert (hδ6.trans (bfdStep_pow_isBigO (by norm_num : 4 ≤ 6))).add hterm using 1; ext N; ring
  have hδ_t : Tendsto δ atTop (𝓝 0) := hδ4.trans_tendsto (by
    simpa only [Function.comp_def, zero_pow (by norm_num : 4 ≠ 0)] using
      ((continuous_pow 4).tendsto 0).comp tendsto_bfdStep_zero)
  have hδsq8 : (fun N ↦ δ N ^ 2) =O[atTop] (fun N ↦ bfdStep N ^ 8) := by
    simpa only [show ∀ N, (bfdStep N ^ 4) ^ 2 = bfdStep N ^ 8 from fun N ↦ by ring] using hδ4.pow 2
  have hexpδ : (fun N ↦ Real.exp (δ N) - (1 + δ N)) =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
    refine (IsBigO.of_bound 1 ?_).trans (hδsq8.trans (bfdStep_pow_isBigO (by norm_num : 6 ≤ 8)))
    filter_upwards [hδ_t.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg (δ N))]
    exact exp_sub_one_add_bound hN
  convert (hexpδ.add hδ6).const_mul_left (Real.exp (-(ω ^ 2 * t))) using 1; ext N
  rw [show t * bfdSymbol1 (bfdStep N) c ω = -(ω ^ 2 * t) + δ N by dsimp [δ]; ring, Real.exp_add]
  dsimp only [α]; ring

private lemma modal_bcoeff_at_zero {c : ℝ} (hc : c < 2) :
    (fun x : ℝ ↦ 8 * c * sin (x / 4) ^ 5 * cos (x / 4) / bfdDelta 1 c x -
      c * x ^ 5 / (1024 * (2 - c))) =O[𝓝 0] (fun x ↦ x ^ 6) := by
  have hb : 0 < 2 - c := sub_pos.mpr hc
  have hΔ0 : bfdDelta 1 c 0 = 8 * (2 - c) := by
    rw [bfdDelta_def, bfdOmega_def]; simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero]
    rw [show (-(1 : ℝ) * (16 - (7 + 1) * c)) ^ 2 + 4 * c ^ 2 * 0 ^ 6 = (8 * (2 - c)) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hΔ_ge : ∀ᶠ x in 𝓝 0, 4 * (2 - c) ≤ bfdDelta 1 c x :=
    (hΔ0 ▸ (by simp_rw [bfdDelta_def, bfdOmega_def]; fun_prop :
      Continuous fun x : ℝ ↦ bfdDelta 1 c x).tendsto 0).eventually (Ici_mem_nhds (by linarith))
  have hΔ_err : (fun x : ℝ ↦ bfdDelta 1 c x - 8 * (2 - c)) =O[𝓝 0] (fun x ↦ x ^ 2) := by
    have hsq : (fun x : ℝ ↦ bfdDelta 1 c x ^ 2 - (8 * (2 - c)) ^ 2) =O[𝓝 0] (fun x ↦ x ^ 2) := by
      have hfac : (fun x : ℝ ↦ (-128 + 160 * c - 48 * c ^ 2) + (9 * c ^ 2 - 16 * c) *
          (1 - cos x)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
        (by fun_prop : Continuous _).continuousAt.isBigO_one ℝ
      refine (one_sub_cos_isBigO.mul hfac).congr' (Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ mul_one _)
      dsimp only; rw [bfdDelta_sq_eq_quad]; ring
    obtain ⟨C, hC⟩ := hsq.bound
    refine IsBigO.of_bound (max C 0 / (12 * (2 - c))) ?_
    filter_upwards [hC, hΔ_ge] with x hx hΔx
    have hsum : 0 < bfdDelta 1 c x + 8 * (2 - c) := by linarith
    have hdiv : |bfdDelta 1 c x - 8 * (2 - c)| =
        |bfdDelta 1 c x ^ 2 - (8 * (2 - c)) ^ 2| / (bfdDelta 1 c x + 8 * (2 - c)) := by
      rw [show bfdDelta 1 c x ^ 2 - (8 * (2 - c)) ^ 2 =
        (bfdDelta 1 c x - 8 * (2 - c)) * (bfdDelta 1 c x + 8 * (2 - c)) by ring,
        abs_mul, abs_of_pos hsum, mul_div_cancel_right₀ _ hsum.ne']
    rw [Real.norm_eq_abs, hdiv]; rw [Real.norm_eq_abs] at hx
    have hx' := hx.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
    calc |bfdDelta 1 c x ^ 2 - (8 * (2 - c)) ^ 2| / (bfdDelta 1 c x + 8 * (2 - c))
        ≤ (max C 0 * ‖x ^ 2‖) / (12 * (2 - c)) :=
          div_le_div₀ (by positivity) hx' (by positivity) (by linarith)
      _ = max C 0 / (12 * (2 - c)) * ‖x ^ 2‖ := by ring
  have hsin1 : (fun x : ℝ ↦ sin (x / 4)) =O[𝓝 0] (fun x ↦ x) :=
    IsBigO.of_bound (1 / 4) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      calc |sin (x / 4)| ≤ |x / 4| := Real.abs_sin_le_abs
        _ = 1 / 4 * |x| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring)
  have hx1 : (fun x : ℝ ↦ x / 4) =O[𝓝 0] (fun x ↦ x) :=
    ((isBigO_refl _ _).const_mul_left (1 / 4)).congr' (Eventually.of_forall fun x ↦ by ring)
      EventuallyEq.rfl
  have hsin_err : (fun x : ℝ ↦ sin (x / 4) - x / 4) =O[𝓝 0] (fun x ↦ x ^ 3) :=
    IsBigO.of_bound ((1 / 4) ^ 3 / 6) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      have h := sin_sub_self_bound (x / 4)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_pow] at h; linarith)
  have hsin5_err : (fun x : ℝ ↦ sin (x / 4) ^ 5 - (x / 4) ^ 5) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have a3 : (fun x : ℝ ↦ sin (x / 4) ^ 3 * (x / 4)) =O[𝓝 0] (fun x ↦ x ^ 4) := by
      simpa only [pow_succ, mul_assoc] using (hsin1.pow 3).mul hx1
    have a2 : (fun x : ℝ ↦ sin (x / 4) ^ 2 * (x / 4) ^ 2) =O[𝓝 0] (fun x ↦ x ^ 4) := by
      simpa only [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 from fun x ↦ by ring] using
        (hsin1.pow 2).mul (hx1.pow 2)
    have a1 : (fun x : ℝ ↦ sin (x / 4) * (x / 4) ^ 3) =O[𝓝 0] (fun x ↦ x ^ 4) := by
      simpa only [show ∀ x : ℝ, x * x ^ 3 = x ^ 4 from fun x ↦ by ring] using
        hsin1.mul (hx1.pow 3)
    have hm := hsin_err.mul ((((hsin1.pow 4).add a3).add a2).add a1 |>.add (hx1.pow 4))
    simpa only [show ∀ x : ℝ, x ^ 3 * x ^ 4 = x ^ 7 from fun x ↦ by ring,
      show ∀ a b : ℝ, (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) =
        a ^ 5 - b ^ 5 from fun a b ↦ by ring] using hm
  have hcos_err : (fun x : ℝ ↦ cos (x / 4) - 1) =O[𝓝 0] (fun x ↦ x ^ 2) := by
    have h1 := one_sub_cos_isBigO.comp_tendsto
      ((continuous_id.div_const 4).tendsto' 0 0 (by simp))
    have hsc : (fun x : ℝ ↦ (x / 4) ^ 2) =O[𝓝 0] (fun x ↦ x ^ 2) :=
      ((isBigO_refl _ _).const_mul_left (1 / 16)).congr' (Eventually.of_forall fun x ↦ by ring)
        EventuallyEq.rfl
    exact ((h1.trans hsc).neg_left).congr'
      (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_def, id_eq]; ring) EventuallyEq.rfl
  have hnum_err : (fun x : ℝ ↦ sin (x / 4) ^ 5 * cos (x / 4) - (x / 4) ^ 5) =O[𝓝 0]
      (fun x ↦ x ^ 7) := by
    have t1 : (fun x : ℝ ↦ (sin (x / 4) ^ 5 - (x / 4) ^ 5) * cos (x / 4)) =O[𝓝 0]
        (fun x ↦ x ^ 7) := by
      simpa only [mul_one] using hsin5_err.mul
        ((by fun_prop : Continuous fun x : ℝ ↦ cos (x / 4)).continuousAt.isBigO_one ℝ)
    have t2 : (fun x : ℝ ↦ (x / 4) ^ 5 * (cos (x / 4) - 1)) =O[𝓝 0] (fun x ↦ x ^ 7) := by
      simpa only [show ∀ x : ℝ, x ^ 5 * x ^ 2 = x ^ 7 from fun x ↦ by ring] using
        (hx1.pow 5).mul hcos_err
    convert t1.add t2 using 1; ext x; ring
  have hinvΔ_b : (fun x : ℝ ↦ (bfdDelta 1 c x)⁻¹) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (1 / (4 * (2 - c))) ?_
    filter_upwards [hΔ_ge] with x hΔx
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos (by linarith), one_div]
    exact inv_anti₀ (by positivity) hΔx
  have hnum7 : (fun x : ℝ ↦ (sin (x / 4) ^ 5 * cos (x / 4) - (x / 4) ^ 5) * (8 * (2 - c)) -
      (x / 4) ^ 5 * (bfdDelta 1 c x - 8 * (2 - c))) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have t1 : (fun x : ℝ ↦ (sin (x / 4) ^ 5 * cos (x / 4) - (x / 4) ^ 5) * (8 * (2 - c)))
        =O[𝓝 0] (fun x ↦ x ^ 7) :=
      (hnum_err.const_mul_left (8 * (2 - c))).congr'
        (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl
    have t2 : (fun x : ℝ ↦ (x / 4) ^ 5 * (bfdDelta 1 c x - 8 * (2 - c))) =O[𝓝 0]
        (fun x ↦ x ^ 7) := by
      simpa only [show ∀ x : ℝ, x ^ 5 * x ^ 2 = x ^ 7 from fun x ↦ by ring] using
        (hx1.pow 5).mul hΔ_err
    exact t1.sub t2
  have hquo7 : (fun x : ℝ ↦ ((sin (x / 4) ^ 5 * cos (x / 4) - (x / 4) ^ 5) * (8 * (2 - c)) -
      (x / 4) ^ 5 * (bfdDelta 1 c x - 8 * (2 - c))) * (bfdDelta 1 c x)⁻¹) =O[𝓝 0]
      (fun x ↦ x ^ 7) := by simpa only [mul_one] using hnum7.mul hinvΔ_b
  have hquo := hquo7.trans
    (pow_isBigO_pow_of_tendsto_zero (f := fun x : ℝ ↦ x) tendsto_id (by norm_num : 6 ≤ 7))
  refine (hquo.const_mul_left (c / (2 - c))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hΔ_ge] with x hΔx
  have hΔne : bfdDelta 1 c x ≠ 0 := by linarith
  field_simp [hΔne, hb.ne']; ring

private lemma modal_coeffs_isBigO {c : ℝ} (hc : c < 2) (ω : ℝ) :
    ((fun N : ℕ ↦ (bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω) /
        (2 * bfdDelta (bfdStep N) c ω) - 1) =O[atTop] (fun N ↦ bfdStep N ^ 6)) ∧
    ((fun N : ℕ ↦ (bfdDelta (bfdStep N) c ω + bfdOmega (bfdStep N) c ω) /
        (2 * bfdDelta (bfdStep N) c ω)) =O[atTop] (fun N ↦ bfdStep N ^ 6)) ∧
    ((fun N : ℕ ↦ 8 * c * sin (bfdStep N * ω / 4) ^ 5 * cos (bfdStep N * ω / 4) /
        bfdDelta (bfdStep N) c ω - c * (ω * bfdStep N) ^ 5 / (1024 * (2 - c)))
      =O[atTop] (fun N ↦ bfdStep N ^ 6)) := by
  have hb : 0 < 2 - c := sub_pos.mpr hc
  have hΔ_t : Tendsto (fun N ↦ bfdDelta (bfdStep N) c ω) atTop (𝓝 (8 * (2 - c))) := by
    have h0 : bfdDelta 0 c ω = 8 * (2 - c) := by
      rw [bfdDelta_def, bfdOmega_def]; simp only [zero_mul, zero_div, Real.cos_zero, Real.sin_zero]
      rw [show (-(1 : ℝ) * (16 - (7 + 1) * c)) ^ 2 + 4 * c ^ 2 * 0 ^ 6 = (8 * (2 - c)) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    exact (h0 ▸ (by simp_rw [bfdDelta_def, bfdOmega_def]; fun_prop :
      Continuous fun h : ℝ ↦ bfdDelta h c ω).tendsto 0).comp tendsto_bfdStep_zero
  have hΩ_t : Tendsto (fun N ↦ bfdOmega (bfdStep N) c ω) atTop (𝓝 (-(8 * (2 - c)))) := by
    have h0 : bfdOmega 0 c ω = -(8 * (2 - c)) := by
      rw [bfdOmega_def]; simp only [zero_mul, zero_div, Real.cos_zero]; ring
    exact (h0 ▸ (by simp_rw [bfdOmega_def]; fun_prop :
      Continuous fun h : ℝ ↦ bfdOmega h c ω).tendsto 0).comp tendsto_bfdStep_zero
  have hΔ_ge : ∀ᶠ N in atTop, 4 * (2 - c) ≤ bfdDelta (bfdStep N) c ω :=
    hΔ_t.eventually (Ici_mem_nhds (by linarith))
  have hsub_ge : ∀ᶠ N in atTop, 8 * (2 - c) ≤ bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω :=
    (hΔ_t.sub hΩ_t).eventually (Ici_mem_nhds (by linarith))
  have hc2 : (fun N : ℕ ↦ (bfdDelta (bfdStep N) c ω + bfdOmega (bfdStep N) c ω) /
      (2 * bfdDelta (bfdStep N) c ω)) =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
    refine IsBigO.of_bound (4 * c ^ 2 * (|ω| / 2) ^ 6 / (64 * (2 - c) ^ 2)) ?_
    filter_upwards [hΔ_ge, hsub_ge] with N hΔN hsubN
    have hΔpos : 0 < bfdDelta (bfdStep N) c ω := by linarith
    have hsubpos : 0 < bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω := by linarith
    have hident : (bfdDelta (bfdStep N) c ω + bfdOmega (bfdStep N) c ω) /
        (2 * bfdDelta (bfdStep N) c ω) = 4 * c ^ 2 * sin (bfdStep N * ω / 2) ^ 6 /
          (2 * bfdDelta (bfdStep N) c ω *
            (bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω)) := by
      have hsq : bfdDelta (bfdStep N) c ω ^ 2 - bfdOmega (bfdStep N) c ω ^ 2 =
          4 * c ^ 2 * sin (bfdStep N * ω / 2) ^ 6 := by
        rw [bfdDelta_def, Real.sq_sqrt (by positivity)]; ring
      field_simp [hΔpos.ne', hsubpos.ne']; linarith
    rw [hident, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2 * bfdDelta (bfdStep N) c ω *
        (bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω)),
      abs_of_nonneg (by positivity : 0 ≤ 4 * c ^ 2 * sin (bfdStep N * ω / 2) ^ 6)]
    have hsin6 : sin (bfdStep N * ω / 2) ^ 6 ≤ (|ω| / 2) ^ 6 * |bfdStep N ^ 6| := by
      have h6 := pow_le_pow_left₀ (abs_nonneg _)
        (Real.abs_sin_le_abs (x := bfdStep N * ω / 2)) 6
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ sin (bfdStep N * ω / 2) ^ 6),
        show |bfdStep N * ω / 2| = (|ω| / 2) * |bfdStep N| by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring,
        mul_pow, ← abs_pow] at h6; exact h6
    calc 4 * c ^ 2 * sin (bfdStep N * ω / 2) ^ 6 /
          (2 * bfdDelta (bfdStep N) c ω * (bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω))
        ≤ (4 * c ^ 2 * ((|ω| / 2) ^ 6 * |bfdStep N ^ 6|)) / (64 * (2 - c) ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsin6 (by positivity))
            (by positivity) (by nlinarith)
      _ = 4 * c ^ 2 * (|ω| / 2) ^ 6 / (64 * (2 - c) ^ 2) * |bfdStep N ^ 6| := by ring
  have hc1 : (fun N : ℕ ↦ (bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω) /
      (2 * bfdDelta (bfdStep N) c ω) - 1) =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
    refine hc2.neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hΔ_ge] with N hΔN
    have hΔpos : 0 < bfdDelta (bfdStep N) c ω := by linarith
    field_simp [hΔpos.ne']; ring
  have hb1 : (fun N : ℕ ↦ 8 * c * sin (bfdStep N * ω / 4) ^ 5 * cos (bfdStep N * ω / 4) /
      bfdDelta (bfdStep N) c ω - c * (ω * bfdStep N) ^ 5 / (1024 * (2 - c)))
      =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
    have hωh : Tendsto (fun N : ℕ ↦ bfdStep N * ω) atTop (𝓝 0) := by
      simpa using tendsto_bfdStep_zero.mul_const ω
    have hsc : (fun N : ℕ ↦ (bfdStep N * ω) ^ 6) =O[atTop] (fun N ↦ bfdStep N ^ 6) :=
      ((isBigO_refl _ _).const_mul_left (ω ^ 6)).congr' (Eventually.of_forall fun N ↦ by ring)
        EventuallyEq.rfl
    refine (((modal_bcoeff_at_zero hc).comp_tendsto hωh).trans hsc).congr'
      (Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_def, ← bfdDelta_scale_eq (bfdStep N) c ω, mul_comm ω (bfdStep N)]
  exact ⟨hc1, hc2, hb1⟩

/-- Modal `O(h^6)` asymptotic decomposition: for fixed `0 < ω`, `|c| ≤ 1`,
and `0 < t` (including `c = 0`), there exist `A_low, B_high : ℕ → ℂ` matching
`pseudoFourierModeSol N c ω t` for all `N > ω` with `O(h^6)` remainders. -/
theorem pseudoFourierModeSol_asymptotic_decomp {ω : ℤ} (hω : 0 < ω) {c t : ℝ}
    (hc : |c| ≤ 1) (ht : 0 < t) :
    ∃ (A_low B_high : ℕ → ℂ),
      (∀ (N : ℕ) [NeZero N], ω < N →
        pseudoFourierModeSol N c ω t = fun p ↦
          A_low N * pseudoFourierMode N ω p +
            B_high N * pseudoFourierMode N (bfdPartnerFreq N ω) p) ∧
      ((fun N : ℕ ↦ A_low N -
        ((Real.exp (-((ω : ℝ) ^ 2 * t)) *
          (1 + (4 + 13 * c) * (ω : ℝ) ^ 6 * bfdStep N ^ 4 / (2880 * (2 - c)) * t) : ℝ) : ℂ))
        =O[atTop] (fun N ↦ bfdStep N ^ 6)) ∧
      ((fun N : ℕ ↦ B_high N -
        ((c * Real.exp (-((ω : ℝ) ^ 2 * t)) * ((ω : ℝ) * bfdStep N) ^ 5 /
          (1024 * (2 - c)) : ℝ) : ℂ)) =O[atTop] (fun N ↦ bfdStep N ^ 6)) := by
  have hc2 : c < 2 := by linarith [(abs_le.mp hc).2]
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨fun N ↦ Complex.exp ((t : ℂ) * (((2 / (3 * bfdStep N ^ 2)) *
      (-(15 + cos (bfdStep N * ω)) + 16 * cos (bfdStep N * ω / 2)) : ℝ) : ℂ)),
      fun _ ↦ 0, ?_, ?_, ?_⟩
    · intro N _ _; rw [pseudoFourierModeSol_zero_param_exact]; ext p; simp
    · have h1c := (Complex.ofRealCLM.isBigO_comp _ _).trans
        (exp_bfdSymbol1_taylor_isBigO (c := 0) (by norm_num) (ω : ℝ) t)
      refine h1c.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (2 * ω.toNat + 1)] with N hN
      have : NeZero N := ⟨by omega⟩
      have heq := (pseudoFourierModeSol_zero_param hω.le (by omega) t).symm.trans
        (pseudoFourierModeSol_zero_param_exact N ω t)
      have hnz : pseudoFourierMode N ω (0, 0) ≠ 0 := by
        rw [pseudoFourierMode_apply, pseudoFourierRawMode_apply]
        exact div_ne_zero (Complex.exp_ne_zero _)
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
      have hexp : Complex.exp ((t : ℂ) * (((2 / (3 * bfdStep N ^ 2)) *
          (-(15 + cos (bfdStep N * ω)) + 16 * cos (bfdStep N * ω / 2)) : ℝ) : ℂ)) =
          (Real.exp (t * bfdSymbol1 (bfdStep N) 0 ω) : ℂ) := by
        have hpt := congrFun heq (0, 0); simp only [Pi.smul_apply, smul_eq_mul] at hpt
        rw [← (mul_left_inj' hnz).mp hpt, ← Complex.ofReal_mul, Complex.ofReal_exp]
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_sub, hexp]
    · simp only [zero_mul, zero_div, Complex.ofReal_zero, sub_self]; exact isBigO_zero _ _
  · let A_r : ℕ → ℝ := fun N ↦
      ((bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω) /
        (2 * bfdDelta (bfdStep N) c ω)) * Real.exp (t * bfdSymbol1 (bfdStep N) c ω) +
      ((bfdDelta (bfdStep N) c ω + bfdOmega (bfdStep N) c ω) /
        (2 * bfdDelta (bfdStep N) c ω)) * Real.exp (t * bfdSymbol2 (bfdStep N) c ω)
    let B_r : ℕ → ℝ := fun N ↦
      (8 * c * sin (bfdStep N * ω / 4) ^ 5 * cos (bfdStep N * ω / 4) /
        bfdDelta (bfdStep N) c ω) *
      (Real.exp (t * bfdSymbol1 (bfdStep N) c ω) - Real.exp (t * bfdSymbol2 (bfdStep N) c ω))
    obtain ⟨hc1, hc2_o, hb1⟩ := modal_coeffs_isBigO hc2 (ω : ℝ)
    have hQ1 := exp_bfdSymbol1_taylor_isBigO hc2 (ω : ℝ) t
    have hQ2 := exp_bfdSymbol2_isBigO hc (ω : ℝ) ht
    refine ⟨fun N ↦ (A_r N : ℂ), fun N ↦ (B_r N : ℂ), fun N _ hN ↦
      pseudoFourierModeSol_eq_modal_decomp hω hN hc0 t, ?_, ?_⟩
    · have he1_b : (fun N ↦ Real.exp (t * bfdSymbol1 (bfdStep N) c ω)) =O[atTop]
          (fun _ ↦ (1 : ℝ)) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [tendsto_bfdStep_nhdsGT_zero.eventually self_mem_nhdsWithin] with N hN
        rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le
          (bfdSymbol1_nonpos hN hc _))
      have hc2_b : (fun N ↦ (bfdDelta (bfdStep N) c ω + bfdOmega (bfdStep N) c ω) /
          (2 * bfdDelta (bfdStep N) c ω)) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
        hc2_o.trans (by simpa using bfdStep_pow_isBigO (m := 6) (n := 0) (by norm_num))
      have hAr : (fun N ↦ A_r N - Real.exp (-((ω : ℝ) ^ 2 * t)) *
          (1 + (4 + 13 * c) * (ω : ℝ) ^ 6 * bfdStep N ^ 4 / (2880 * (2 - c)) * t))
          =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
        have t1 : (fun N ↦ ((bfdDelta (bfdStep N) c ω - bfdOmega (bfdStep N) c ω) /
            (2 * bfdDelta (bfdStep N) c ω) - 1) * Real.exp (t * bfdSymbol1 (bfdStep N) c ω))
            =O[atTop] (fun N ↦ bfdStep N ^ 6) := by simpa only [mul_one] using hc1.mul he1_b
        have t2 : (fun N ↦ ((bfdDelta (bfdStep N) c ω + bfdOmega (bfdStep N) c ω) /
            (2 * bfdDelta (bfdStep N) c ω)) * Real.exp (t * bfdSymbol2 (bfdStep N) c ω))
            =O[atTop] (fun N ↦ bfdStep N ^ 6) := by simpa only [one_mul] using hc2_b.mul hQ2
        convert (t1.add hQ1).add t2 using 1; ext N; dsimp [A_r]; ring
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_sub] using
        (Complex.ofRealCLM.isBigO_comp _ _).trans hAr
    · have hQ1_4 : (fun N ↦ Real.exp (t * bfdSymbol1 (bfdStep N) c ω) -
          Real.exp (-((ω : ℝ) ^ 2 * t))) =O[atTop] (fun N ↦ bfdStep N ^ 4) := by
        have hterm := (isBigO_refl (fun N : ℕ ↦ bfdStep N ^ 4) atTop).const_mul_left
          (Real.exp (-((ω : ℝ) ^ 2 * t)) * ((4 + 13 * c) * (ω : ℝ) ^ 6 / (2880 * (2 - c)) * t))
        convert (hQ1.trans (bfdStep_pow_isBigO (by norm_num : 4 ≤ 6))).add hterm using 1
        ext N; ring
      have hdiff4 : (fun N ↦ (Real.exp (t * bfdSymbol1 (bfdStep N) c ω) -
          Real.exp (t * bfdSymbol2 (bfdStep N) c ω)) - Real.exp (-((ω : ℝ) ^ 2 * t)))
          =O[atTop] (fun N ↦ bfdStep N ^ 4) := by
        convert hQ1_4.sub (hQ2.trans (bfdStep_pow_isBigO (by norm_num : 4 ≤ 6))) using 1
        ext N; ring
      have hb1_5 : (fun N ↦ 8 * c * sin (bfdStep N * ω / 4) ^ 5 * cos (bfdStep N * ω / 4) /
          bfdDelta (bfdStep N) c ω) =O[atTop] (fun N ↦ bfdStep N ^ 5) := by
        have hmain := (isBigO_refl (fun N : ℕ ↦ bfdStep N ^ 5) atTop).const_mul_left
          (c * (ω : ℝ) ^ 5 / (1024 * (2 - c)))
        convert (hb1.trans (bfdStep_pow_isBigO (by norm_num : 5 ≤ 6))).add hmain using 1
        ext N; ring
      have h9 : (fun N ↦ (8 * c * sin (bfdStep N * ω / 4) ^ 5 * cos (bfdStep N * ω / 4) /
            bfdDelta (bfdStep N) c ω) *
          ((Real.exp (t * bfdSymbol1 (bfdStep N) c ω) -
            Real.exp (t * bfdSymbol2 (bfdStep N) c ω)) - Real.exp (-((ω : ℝ) ^ 2 * t))))
          =O[atTop] (fun N ↦ bfdStep N ^ 9) := by
        simpa only [show ∀ h : ℝ, h ^ 5 * h ^ 4 = h ^ 9 from fun h ↦ by ring] using
          hb1_5.mul hdiff4
      have t1 : (fun N ↦ (8 * c * sin (bfdStep N * ω / 4) ^ 5 * cos (bfdStep N * ω / 4) /
            bfdDelta (bfdStep N) c ω) *
          ((Real.exp (t * bfdSymbol1 (bfdStep N) c ω) -
            Real.exp (t * bfdSymbol2 (bfdStep N) c ω)) - Real.exp (-((ω : ℝ) ^ 2 * t))))
          =O[atTop] (fun N ↦ bfdStep N ^ 6) :=
        h9.trans (bfdStep_pow_isBigO (by norm_num : 6 ≤ 9))
      have hBr : (fun N ↦ B_r N - c * Real.exp (-((ω : ℝ) ^ 2 * t)) *
          ((ω : ℝ) * bfdStep N) ^ 5 / (1024 * (2 - c))) =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
        convert t1.add (hb1.const_mul_left (Real.exp (-((ω : ℝ) ^ 2 * t)))) using 1
        ext N; dsimp [B_r]; ring
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_sub] using
        (Complex.ofRealCLM.isBigO_comp _ _).trans hBr

private lemma star_pseudoFourierMode (N : ℕ) (k : ℤ) (p : ZMod N × Fin 2) :
    star (pseudoFourierMode N k p) = pseudoFourierMode N (-k) p := by
  rw [pseudoFourierMode_apply, pseudoFourierMode_apply, pseudoFourierRawMode_apply,
    pseudoFourierRawMode_apply, star_div₀, Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp [mul_assoc]

/-- General integer-mode `O(h^6)` asymptotic decomposition valid for all `ω : ℤ` (`ω = 0`, `ω > 0`,
and `ω < 0`), `|c| ≤ 1`, and `0 < t`. -/
theorem pseudoFourierModeSol_asymptotic_decomp_any (ω : ℤ) {c t : ℝ} (hc : |c| ≤ 1)
    (ht : 0 < t) :
    ∃ (A_low B_high : ℕ → ℂ),
      (∀ (N : ℕ) [NeZero N], |ω| < N →
        pseudoFourierModeSol N c ω t = fun p ↦
          A_low N * pseudoFourierMode N ω p +
            B_high N * pseudoFourierMode N (bfdPartnerFreq N ω) p) ∧
      ((fun N : ℕ ↦ A_low N -
        ((Real.exp (-((ω : ℝ) ^ 2 * t)) *
          (1 + (4 + 13 * c) * (ω : ℝ) ^ 6 * bfdStep N ^ 4 / (2880 * (2 - c)) * t) : ℝ) : ℂ))
        =O[atTop] (fun N ↦ bfdStep N ^ 6)) ∧
      ((fun N : ℕ ↦ B_high N -
        ((c * Real.exp (-((ω : ℝ) ^ 2 * t)) * (|(ω : ℝ)| * bfdStep N) ^ 5 /
          (1024 * (2 - c)) : ℝ) : ℂ)) =O[atTop] (fun N ↦ bfdStep N ^ 6)) := by
  have hc2 : c ≤ 2 := by linarith [(abs_le.mp hc).2]
  rcases lt_trichotomy ω 0 with hneg | rfl | hpos
  · obtain ⟨A₀, B₀, hd₀, hA₀, hB₀⟩ := pseudoFourierModeSol_asymptotic_decomp (by omega : 0 < -ω)
      hc ht
    refine ⟨fun N ↦ star (A₀ N), fun N ↦ star (B₀ N), ?_, ?_, ?_⟩
    · intro N _ hN
      have hω' : -ω < N := by rw [abs_of_neg hneg] at hN; exact hN
      have hconj := pseudoFourierModeSol_neg_freq_conj N c (-ω) t
      rw [neg_neg, hd₀ N hω'] at hconj
      ext p; rw [congrFun hconj p]
      simp only [star_add, star_mul', star_pseudoFourierMode, neg_neg]
      rw [show -bfdPartnerFreq N (-ω) = bfdPartnerFreq N ω by
        rw [bfdPartnerFreq_of_pos N (by omega), bfdPartnerFreq_of_nonpos N hneg.le]; ring]
    · have h1 := (Complex.conjCLE.isBigO_comp _ _).trans hA₀
      refine h1.congr' (Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
      simp only [Complex.conjCLE_apply, Complex.star_def, map_sub,
        Complex.conj_ofReal, Int.cast_neg, even_two.neg_pow]
      rw [show (-((ω : ℝ)) : ℝ) ^ 6 = (ω : ℝ) ^ 6 by ring]
    · have h1 := (Complex.conjCLE.isBigO_comp _ _).trans hB₀
      refine h1.congr' (Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
      have hneg_r : (ω : ℝ) < 0 := by exact_mod_cast hneg
      simp only [Complex.conjCLE_apply, Complex.star_def, map_sub,
        Complex.conj_ofReal, Int.cast_neg, neg_sq, abs_of_neg hneg_r]
  · refine ⟨fun _ ↦ 1, fun _ ↦ 0, ?_, ?_, ?_⟩
    · intro N _ _; rw [pseudoFourierModeSol_freq_zero N hc2 t]; ext p; simp
    · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_mul, Real.exp_zero, mul_zero, zero_div, add_zero, mul_one,
        Complex.ofReal_one, sub_self]
      exact isBigO_zero _ _
    · simp only [Int.cast_zero, abs_zero, zero_mul, zero_pow (by norm_num : 5 ≠ 0),
        mul_zero, zero_div, Complex.ofReal_zero, sub_self]
      exact isBigO_zero _ _
  · obtain ⟨A₀, B₀, hd₀, hA₀, hB₀⟩ := pseudoFourierModeSol_asymptotic_decomp hpos hc ht
    have hω_nonneg : (0 : ℝ) ≤ ω := by exact_mod_cast hpos.le
    refine ⟨A₀, B₀, fun N _ hN ↦ hd₀ N (by rw [abs_of_pos hpos] at hN; exact hN), hA₀, ?_⟩
    simpa only [abs_of_nonneg hω_nonneg] using hB₀

private lemma norm_pseudoFourierMode_eq (N : ℕ) (k : ℤ) (p : ZMod N × Fin 2) :
    ‖pseudoFourierMode N k p‖ = (sqrt (2 * Real.pi))⁻¹ := by
  rw [pseudoFourierMode_apply, pseudoFourierRawMode_apply, norm_div,
    show I * (k : ℂ) * (pseudoFourierNodeCoord N p : ℂ) =
      (((k : ℝ) * pseudoFourierNodeCoord N p : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity)), one_div]

private lemma cexp_neg_sq_mul (a t : ℝ) :
    Complex.exp (-(a ^ 2 * t : ℂ)) = (Real.exp (-(a ^ 2 * t)) : ℂ) := by
  rw [show (-(a ^ 2 * t : ℂ)) = ((-(a ^ 2 * t) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_exp]

private lemma modal_A4_B5 {ω : ℤ} {c t : ℝ} {A B : ℕ → ℂ}
    (hA : (fun N : ℕ ↦ A N - ((Real.exp (-((ω : ℝ) ^ 2 * t)) *
      (1 + (4 + 13 * c) * (ω : ℝ) ^ 6 * bfdStep N ^ 4 / (2880 * (2 - c)) * t) : ℝ) : ℂ))
      =O[atTop] (fun N ↦ bfdStep N ^ 6))
    (hB : (fun N : ℕ ↦ B N - ((c * Real.exp (-((ω : ℝ) ^ 2 * t)) * (|(ω : ℝ)| * bfdStep N) ^ 5 /
      (1024 * (2 - c)) : ℝ) : ℂ)) =O[atTop] (fun N ↦ bfdStep N ^ 6)) :
    ((fun N : ℕ ↦ A N - Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ))) =O[atTop] (fun N ↦ bfdStep N ^ 4)) ∧
    (B =O[atTop] (fun N ↦ bfdStep N ^ 5)) := by
  refine ⟨?_, ?_⟩
  · have hreal : (fun N : ℕ ↦ Real.exp (-((ω : ℝ) ^ 2 * t)) *
        ((4 + 13 * c) * (ω : ℝ) ^ 6 * bfdStep N ^ 4 / (2880 * (2 - c)) * t))
        =O[atTop] (fun N ↦ bfdStep N ^ 4) :=
      ((isBigO_refl (fun N : ℕ ↦ bfdStep N ^ 4) atTop).const_mul_left
        (Real.exp (-((ω : ℝ) ^ 2 * t)) *
          ((4 + 13 * c) * (ω : ℝ) ^ 6 / (2880 * (2 - c)) * t))).congr'
        (Eventually.of_forall fun N ↦ by ring) EventuallyEq.rfl
    have hterm := (Complex.ofRealCLM.isBigO_comp _ _).trans hreal
    rw [cexp_neg_sq_mul]
    convert (hA.trans (bfdStep_pow_isBigO (by norm_num : 4 ≤ 6))).add hterm using 1
    ext N; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  · have hreal : (fun N : ℕ ↦ c * Real.exp (-((ω : ℝ) ^ 2 * t)) *
        (|(ω : ℝ)| * bfdStep N) ^ 5 / (1024 * (2 - c))) =O[atTop] (fun N ↦ bfdStep N ^ 5) :=
      ((isBigO_refl (fun N : ℕ ↦ bfdStep N ^ 5) atTop).const_mul_left
        (c * Real.exp (-((ω : ℝ) ^ 2 * t)) * |(ω : ℝ)| ^ 5 / (1024 * (2 - c)))).congr'
        (Eventually.of_forall fun N ↦ by ring) EventuallyEq.rfl
    have hterm := (Complex.ofRealCLM.isBigO_comp _ _).trans hreal
    convert (hB.trans (bfdStep_pow_isBigO (by norm_num : 5 ≤ 6))).add hterm using 1
    ext N; simp only [Complex.ofRealCLM_apply]; push_cast; ring

private lemma norm_two_mode_isBigO {ω : ℤ} {c t : ℝ} {k : ℕ}
    (A B A₀ B₀ : ℕ → ℂ)
    (hdecomp : ∀ (N : ℕ) [NeZero N], |ω| < N → pseudoFourierModeSol N c ω t = fun p ↦
      A N * pseudoFourierMode N ω p + B N * pseudoFourierMode N (bfdPartnerFreq N ω) p)
    (hA : (fun N ↦ A N - A₀ N) =O[atTop] (fun N ↦ bfdStep N ^ k))
    (hB : (fun N ↦ B N - B₀ N) =O[atTop] (fun N ↦ bfdStep N ^ k)) :
    (fun N : ℕ ↦ ‖pseudoFourierModeSol (N + 1) c ω t -
      (fun p ↦ A₀ (N + 1) * pseudoFourierMode (N + 1) ω p +
        B₀ (N + 1) * pseudoFourierMode (N + 1) (bfdPartnerFreq (N + 1) ω) p)‖)
      =O[atTop] (fun N ↦ bfdStep (N + 1) ^ k) := by
  obtain ⟨CA, hCA⟩ := (hA.comp_tendsto (tendsto_add_atTop_nat 1)).bound
  obtain ⟨CB, hCB⟩ := (hB.comp_tendsto (tendsto_add_atTop_nat 1)).bound
  refine IsBigO.of_bound ((max CA 0 + max CB 0) * (sqrt (2 * Real.pi))⁻¹) ?_
  filter_upwards [hCA, hCB, eventually_ge_atTop ω.natAbs] with N hAN hBN hNω
  have hlt : |ω| < ((N + 1 : ℕ) : ℤ) := by rcases abs_cases ω with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg (by positivity)]
  intro p; rw [Pi.sub_apply, hdecomp (N + 1) hlt]
  have hrew : (A (N + 1) * pseudoFourierMode (N + 1) ω p +
      B (N + 1) * pseudoFourierMode (N + 1) (bfdPartnerFreq (N + 1) ω) p) -
      (A₀ (N + 1) * pseudoFourierMode (N + 1) ω p +
        B₀ (N + 1) * pseudoFourierMode (N + 1) (bfdPartnerFreq (N + 1) ω) p) =
      (A (N + 1) - A₀ (N + 1)) * pseudoFourierMode (N + 1) ω p +
      (B (N + 1) - B₀ (N + 1)) * pseudoFourierMode (N + 1) (bfdPartnerFreq (N + 1) ω) p := by ring
  rw [hrew]
  have h1 := hAN.trans (mul_le_mul_of_nonneg_right (le_max_left CA 0) (norm_nonneg _))
  have h2 := hBN.trans (mul_le_mul_of_nonneg_right (le_max_left CB 0) (norm_nonneg _))
  have hs : 0 ≤ (sqrt (2 * Real.pi))⁻¹ := by positivity
  calc ‖(A (N + 1) - A₀ (N + 1)) * pseudoFourierMode (N + 1) ω p +
        (B (N + 1) - B₀ (N + 1)) * pseudoFourierMode (N + 1) (bfdPartnerFreq (N + 1) ω) p‖
      ≤ ‖A (N + 1) - A₀ (N + 1)‖ * (sqrt (2 * Real.pi))⁻¹ +
        ‖B (N + 1) - B₀ (N + 1)‖ * (sqrt (2 * Real.pi))⁻¹ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pseudoFourierMode_eq, norm_pseudoFourierMode_eq]
    _ ≤ max CA 0 * ‖bfdStep (N + 1) ^ k‖ * (sqrt (2 * Real.pi))⁻¹ +
        max CB 0 * ‖bfdStep (N + 1) ^ k‖ * (sqrt (2 * Real.pi))⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hs) (mul_le_mul_of_nonneg_right h2 hs)
    _ = (max CA 0 + max CB 0) * (sqrt (2 * Real.pi))⁻¹ * ‖bfdStep (N + 1) ^ k‖ := by ring

/-- Uniform nodewise `\label{3.110}` asymptotic expansion holding simultaneously at both
left (`s = 0`, `x_{j-1/4}`) and right (`s = 1`, `x_{j+1/4}`) block nodes for all `0 < ω`,
`|c| ≤ 1`, and `0 < t`. -/
theorem pseudoFourierModeSol_nodewise_asymptotic {ω : ℤ} (hω : 0 < ω) {c t : ℝ}
    (hc : |c| ≤ 1) (ht : 0 < t) :
    (fun N : ℕ ↦ ‖pseudoFourierModeSol (N + 1) c ω t -
      (fun p : ZMod (N + 1) × Fin 2 ↦
        ((Real.exp (-((ω : ℝ) ^ 2 * t)) *
          (1 + (4 + 13 * c) * (ω : ℝ) ^ 6 * bfdStep (N + 1) ^ 4 / (2880 * (2 - c)) * t) : ℝ) : ℂ) *
          pseudoFourierMode (N + 1) ω p +
        ((c * Real.exp (-((ω : ℝ) ^ 2 * t)) * ((ω : ℝ) * bfdStep (N + 1)) ^ 5 /
          (1024 * (2 - c)) : ℝ) : ℂ) *
          pseudoFourierMode (N + 1) (bfdPartnerFreq (N + 1) ω) p)‖)
      =O[atTop] (fun N ↦ bfdStep (N + 1) ^ 6) := by
  obtain ⟨A, B, hdecomp, hA, hB⟩ := pseudoFourierModeSol_asymptotic_decomp hω hc ht
  let A₀ : ℕ → ℂ := fun N ↦ ((Real.exp (-((ω : ℝ) ^ 2 * t)) *
    (1 + (4 + 13 * c) * (ω : ℝ) ^ 6 * bfdStep N ^ 4 / (2880 * (2 - c)) * t) : ℝ) : ℂ)
  let B₀ : ℕ → ℂ := fun N ↦ ((c * Real.exp (-((ω : ℝ) ^ 2 * t)) *
    ((ω : ℝ) * bfdStep N) ^ 5 / (1024 * (2 - c)) : ℝ) : ℂ)
  exact norm_two_mode_isBigO A B A₀ B₀
    (fun N _ hN ↦ hdecomp N (by rw [abs_of_pos hω] at hN; exact hN)) hA hB

/-- General fourth-order uniform sup-norm convergence of `pseudoFourierModeSol` for any `ω : ℤ`,
`|c| ≤ 1`, and `0 < t`. -/
theorem pseudoFourierModeSol_error_fourth_order (ω : ℤ) {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 < t) :
    (fun N : ℕ ↦ ‖pseudoFourierModeSol (N + 1) c ω t -
      Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ)) • pseudoFourierMode (N + 1) ω‖)
      =O[atTop] (fun N ↦ bfdStep (N + 1) ^ 4) := by
  obtain ⟨A, B, hdecomp, hA, hB⟩ := pseudoFourierModeSol_asymptotic_decomp_any ω hc ht
  obtain ⟨hA4, hB5⟩ := modal_A4_B5 hA hB
  have hB4 : (fun N ↦ B N - 0) =O[atTop] (fun N ↦ bfdStep N ^ 4) := by
    simpa only [sub_zero] using hB5.trans (bfdStep_pow_isBigO (by norm_num : 4 ≤ 5))
  let A₀ : ℕ → ℂ := fun _ ↦ Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ))
  let B₀ : ℕ → ℂ := fun _ ↦ 0
  have hmain := norm_two_mode_isBigO A B A₀ B₀ hdecomp hA4 hB4
  refine hmain.congr' (Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
  dsimp only [A₀, B₀]; simp only [zero_mul, add_zero]; rfl

/-- Optimal fifth-order global convergence and sixth-order low-frequency accuracy at `c = -4 / 13`
for arbitrary integer mode `ω : ℤ`. -/
theorem pseudoFourierModeSol_optimal_fifth_order_any (ω : ℤ) {t : ℝ} (ht : 0 < t) :
    ((fun N : ℕ ↦ ‖pseudoFourierModeSol (N + 1) (-4 / 13) ω t -
      Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ)) • pseudoFourierMode (N + 1) ω‖)
      =O[atTop] (fun N ↦ bfdStep (N + 1) ^ 5)) ∧
    (∃ (A_low B_high : ℕ → ℂ),
      (∀ (N : ℕ) [NeZero N], |ω| < N →
        pseudoFourierModeSol N (-4 / 13) ω t = fun p ↦
          A_low N * pseudoFourierMode N ω p +
            B_high N * pseudoFourierMode N (bfdPartnerFreq N ω) p) ∧
      ((fun N : ℕ ↦ A_low N - Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ)))
        =O[atTop] (fun N ↦ bfdStep N ^ 6)) ∧
      (B_high =O[atTop] (fun N ↦ bfdStep N ^ 5))) := by
  obtain ⟨A, B, hdecomp, hA, hB⟩ :=
    pseudoFourierModeSol_asymptotic_decomp_any ω (c := -4 / 13) (by norm_num) ht
  have hA6 : (fun N : ℕ ↦ A N - Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ)))
      =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
    rw [cexp_neg_sq_mul]; convert hA using 1; ext N; congr 2; ring
  have hB5 := (modal_A4_B5 hA hB).2
  have hB5' : (fun N ↦ B N - 0) =O[atTop] (fun N ↦ bfdStep N ^ 5) := by
    simpa only [sub_zero] using hB5
  let A₀ : ℕ → ℂ := fun _ ↦ Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ))
  let B₀ : ℕ → ℂ := fun _ ↦ 0
  have hsup := norm_two_mode_isBigO A B A₀ B₀ hdecomp
    (hA6.trans (bfdStep_pow_isBigO (by norm_num : 5 ≤ 6))) hB5'
  refine ⟨?_, A, B, hdecomp, hA6, hB5⟩
  refine hsup.congr' (Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
  dsimp only [A₀, B₀]; simp only [zero_mul, add_zero]; rfl

/-- Optimal fifth-order global convergence and sixth-order low-frequency accuracy at
`c = -4 / 13` for `0 < ω`. -/
theorem pseudoFourierModeSol_optimal_fifth_order {ω : ℤ} (hω : 0 < ω) {t : ℝ} (ht : 0 < t) :
    ((fun N : ℕ ↦ ‖pseudoFourierModeSol (N + 1) (-4 / 13) ω t -
      Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ)) • pseudoFourierMode (N + 1) ω‖)
      =O[atTop] (fun N ↦ bfdStep (N + 1) ^ 5)) ∧
    (∃ (A_low B_high : ℕ → ℂ),
      (∀ (N : ℕ) [NeZero N], ω < N →
        pseudoFourierModeSol N (-4 / 13) ω t = fun p ↦
          A_low N * pseudoFourierMode N ω p +
            B_high N * pseudoFourierMode N (bfdPartnerFreq N ω) p) ∧
      ((fun N : ℕ ↦ A_low N - Complex.exp (-((ω : ℝ) ^ 2 * t : ℂ)))
        =O[atTop] (fun N ↦ bfdStep N ^ 6)) ∧
      (B_high =O[atTop] (fun N ↦ bfdStep N ^ 5))) := by
  obtain ⟨hsup, A, B, hd, hA, hB⟩ := pseudoFourierModeSol_optimal_fifth_order_any ω ht
  exact ⟨hsup, A, B, fun N _ hN ↦ hd N (by rw [abs_of_pos hω]; exact hN), hA, hB⟩

end ModeAsymptotics

/-! ### 2. Two-Dimensional Tensor-Product Plane-Wave 5th-Order Convergence (§2.5.1) -/

section TwoDimPlaneWave

/-- Two-dimensional normalized tensor-product discrete Fourier mode
`E_{ω₁, ω₂}(p₁, p₂) = E_{ω₁}(p₁) E_{ω₂}(p₂)`. -/
def pseudoFourierMode2D (N : ℕ) (ω₁ ω₂ : ℤ)
    (p : (ZMod N × Fin 2) × (ZMod N × Fin 2)) : ℂ :=
  pseudoFourierMode N ω₁ p.1 * pseudoFourierMode N ω₂ p.2

theorem pseudoFourierMode2D_def (N : ℕ) (ω₁ ω₂ : ℤ) :
    pseudoFourierMode2D N ω₁ ω₂ = fun p ↦
      pseudoFourierMode N ω₁ p.1 * pseudoFourierMode N ω₂ p.2 := by rfl

@[simp, grind =]
theorem pseudoFourierMode2D_apply (N : ℕ) (ω₁ ω₂ : ℤ)
    (p : (ZMod N × Fin 2) × (ZMod N × Fin 2)) :
    pseudoFourierMode2D N ω₁ ω₂ p =
      pseudoFourierMode N ω₁ p.1 * pseudoFourierMode N ω₂ p.2 := by rfl

/-- Two-dimensional semi-discrete BFD plane-wave solution
`v_{2D}(t)(p₁, p₂) = v_{ω₁}(t)(p₁) v_{ω₂}(t)(p₂)` for `Q_N ⊕ Q_N`. -/
def pseudoFourierModeSol2D (N : ℕ) [NeZero N] (c : ℝ) (ω₁ ω₂ : ℤ) (t : ℝ)
    (p : (ZMod N × Fin 2) × (ZMod N × Fin 2)) : ℂ :=
  pseudoFourierModeSol N c ω₁ t p.1 * pseudoFourierModeSol N c ω₂ t p.2

theorem pseudoFourierModeSol2D_def (N : ℕ) [NeZero N] (c : ℝ) (ω₁ ω₂ : ℤ) (t : ℝ) :
    pseudoFourierModeSol2D N c ω₁ ω₂ t = fun p ↦
      pseudoFourierModeSol N c ω₁ t p.1 * pseudoFourierModeSol N c ω₂ t p.2 := by rfl

@[simp, grind =]
theorem pseudoFourierModeSol2D_apply (N : ℕ) [NeZero N] (c : ℝ) (ω₁ ω₂ : ℤ) (t : ℝ)
    (p : (ZMod N × Fin 2) × (ZMod N × Fin 2)) :
    pseudoFourierModeSol2D N c ω₁ ω₂ t p =
      pseudoFourierModeSol N c ω₁ t p.1 * pseudoFourierModeSol N c ω₂ t p.2 := by rfl

/-- Initial condition in 2D: `pseudoFourierModeSol2D N c ω₁ ω₂ 0 = pseudoFourierMode2D N ω₁ ω₂`. -/
@[simp, grind =]
theorem pseudoFourierModeSol2D_zero (N : ℕ) [NeZero N] (c : ℝ) (ω₁ ω₂ : ℤ) :
    pseudoFourierModeSol2D N c ω₁ ω₂ 0 = pseudoFourierMode2D N ω₁ ω₂ := by ext p; simp

/-- Semi-discrete 2D heat equation with Kronecker-sum Laplacian `Q_N ⊕ Q_N`. -/
theorem hasDerivAt_pseudoFourierModeSol2D (N : ℕ) [NeZero N] (c : ℝ) (ω₁ ω₂ : ℤ) (t : ℝ) :
    HasDerivAt (fun τ ↦ pseudoFourierModeSol2D N c ω₁ ω₂ τ)
      (Matrix.kroneckerSum
        ((bfdPeriodicMatrix N (bfdStep N) c).map Complex.ofReal)
        ((bfdPeriodicMatrix N (bfdStep N) c).map Complex.ofReal) *ᵥ
          pseudoFourierModeSol2D N c ω₁ ω₂ t) t := by
  rw [hasDerivAt_pi]; intro p
  have h1 := hasDerivAt_pi.mp (hasDerivAt_pseudoFourierModeSol N c ω₁ t) p.1
  have h2 := hasDerivAt_pi.mp (hasDerivAt_pseudoFourierModeSol N c ω₂ t) p.2
  rw [pseudoFourierStencil_eq_bfdPeriodicMatrix_map] at h1 h2
  simp_rw [pseudoFourierModeSol2D_apply]
  convert h1.fun_mul h2 using 1
  rw [pseudoFourierModeSol2D_def, Matrix.kroneckerSum_mulVec_mul]

/-- Explicit four-mode `(low,low) + (high,low) + (low,high) + (high,high)` decomposition of
`pseudoFourierModeSol2D` for arbitrary integer modes `ω₁, ω₂ : ℤ`, `0 < t`, and `|c| ≤ 1`. -/
theorem pseudoFourierModeSol2D_four_mode_decomp_any (ω₁ ω₂ : ℤ) {c t : ℝ} (hc : |c| ≤ 1)
    (ht : 0 < t) :
    ∃ (C_ll C_hl C_lh C_hh : ℕ → ℂ),
      (∀ (N : ℕ) [NeZero N], |ω₁| < N → |ω₂| < N →
        pseudoFourierModeSol2D N c ω₁ ω₂ t = fun p ↦
          C_ll N * pseudoFourierMode2D N ω₁ ω₂ p +
            C_hl N * pseudoFourierMode2D N (bfdPartnerFreq N ω₁) ω₂ p +
            C_lh N * pseudoFourierMode2D N ω₁ (bfdPartnerFreq N ω₂) p +
            C_hh N * pseudoFourierMode2D N (bfdPartnerFreq N ω₁) (bfdPartnerFreq N ω₂) p) ∧
      ((fun N : ℕ ↦ C_ll N - Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)))
        =O[atTop] (fun N ↦ bfdStep N ^ 4)) ∧
      (C_hl =O[atTop] (fun N ↦ bfdStep N ^ 5)) ∧
      (C_lh =O[atTop] (fun N ↦ bfdStep N ^ 5)) ∧
      (C_hh =O[atTop] (fun N ↦ bfdStep N ^ 10)) ∧
      (c = -4 / 13 →
        (fun N : ℕ ↦ C_ll N - Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)))
          =O[atTop] (fun N ↦ bfdStep N ^ 6)) := by
  obtain ⟨A₁, B₁, hd₁, hA₁, hB₁⟩ := pseudoFourierModeSol_asymptotic_decomp_any ω₁ hc ht
  obtain ⟨A₂, B₂, hd₂, hA₂, hB₂⟩ := pseudoFourierModeSol_asymptotic_decomp_any ω₂ hc ht
  obtain ⟨hA₁_4, hB₁_5⟩ := modal_A4_B5 hA₁ hB₁; obtain ⟨hA₂_4, hB₂_5⟩ := modal_A4_B5 hA₂ hB₂
  let e₁ : ℂ := Complex.exp (-((ω₁ : ℝ) ^ 2 * t : ℂ))
  let e₂ : ℂ := Complex.exp (-((ω₂ : ℝ) ^ 2 * t : ℂ))
  have h4_1 : (fun N : ℕ ↦ bfdStep N ^ 4) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    simpa using bfdStep_pow_isBigO (m := 4) (n := 0) (by norm_num)
  have he1_1 : (fun _ : ℕ ↦ e₁) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
    IsBigO.of_bound ‖e₁‖ (Eventually.of_forall fun _ ↦ by simp)
  have he2_1 : (fun _ : ℕ ↦ e₂) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
    IsBigO.of_bound ‖e₂‖ (Eventually.of_forall fun _ ↦ by simp)
  have hA₁_1 : A₁ =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    convert (hA₁_4.trans h4_1).add he1_1 using 1; ext N; dsimp [e₁]; ring
  have hA₂_1 : A₂ =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    convert (hA₂_4.trans h4_1).add he2_1 using 1; ext N; dsimp [e₂]; ring
  have he12 : e₁ * e₂ = Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)) := by
    dsimp only [e₁, e₂]; rw [← Complex.exp_add]; congr 1; ring
  refine ⟨fun N ↦ A₁ N * A₂ N, fun N ↦ B₁ N * A₂ N, fun N ↦ A₁ N * B₂ N, fun N ↦ B₁ N * B₂ N,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N _ h1 h2; ext p
    rw [pseudoFourierModeSol2D_apply, hd₁ N h1, hd₂ N h2]; simp only [pseudoFourierMode2D_apply]
    ring
  · rw [← he12]
    have t1 : (fun N ↦ (A₁ N - e₁) * A₂ N) =O[atTop] (fun N ↦ bfdStep N ^ 4) := by
      simpa only [mul_one] using hA₁_4.mul hA₂_1
    convert t1.add (hA₂_4.const_mul_left e₁) using 1; ext N; ring
  · simpa only [mul_one] using hB₁_5.mul hA₂_1
  · simpa only [one_mul] using hA₁_1.mul hB₂_5
  · simpa only [show ∀ h : ℝ, h ^ 5 * h ^ 5 = h ^ 10 from fun h ↦ by ring] using hB₁_5.mul hB₂_5
  · rintro rfl; rw [← he12]
    have hA₁_6 : (fun N ↦ A₁ N - e₁) =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
      dsimp only [e₁]; rw [cexp_neg_sq_mul]; convert hA₁ using 1; ext N; congr 2; ring
    have hA₂_6 : (fun N ↦ A₂ N - e₂) =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
      dsimp only [e₂]; rw [cexp_neg_sq_mul]; convert hA₂ using 1; ext N; congr 2; ring
    have t1 : (fun N ↦ (A₁ N - e₁) * A₂ N) =O[atTop] (fun N ↦ bfdStep N ^ 6) := by
      simpa only [mul_one] using hA₁_6.mul hA₂_1
    convert t1.add (hA₂_6.const_mul_left e₁) using 1; ext N; ring

/-- Explicit four-mode decomposition of `pseudoFourierModeSol2D` for `0 < ω₁`, `0 < ω₂`, `0 < t`,
and `|c| ≤ 1`. -/
theorem pseudoFourierModeSol2D_four_mode_decomp {ω₁ ω₂ : ℤ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂)
    {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 < t) :
    ∃ (C_ll C_hl C_lh C_hh : ℕ → ℂ),
      (∀ (N : ℕ) [NeZero N], ω₁ < N → ω₂ < N →
        pseudoFourierModeSol2D N c ω₁ ω₂ t = fun p ↦
          C_ll N * pseudoFourierMode2D N ω₁ ω₂ p +
            C_hl N * pseudoFourierMode2D N (bfdPartnerFreq N ω₁) ω₂ p +
            C_lh N * pseudoFourierMode2D N ω₁ (bfdPartnerFreq N ω₂) p +
            C_hh N * pseudoFourierMode2D N (bfdPartnerFreq N ω₁) (bfdPartnerFreq N ω₂) p) ∧
      ((fun N : ℕ ↦ C_ll N - Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)))
        =O[atTop] (fun N ↦ bfdStep N ^ 4)) ∧
      (C_hl =O[atTop] (fun N ↦ bfdStep N ^ 5)) ∧
      (C_lh =O[atTop] (fun N ↦ bfdStep N ^ 5)) ∧
      (C_hh =O[atTop] (fun N ↦ bfdStep N ^ 10)) ∧
      (c = -4 / 13 →
        (fun N : ℕ ↦ C_ll N - Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)))
          =O[atTop] (fun N ↦ bfdStep N ^ 6)) := by
  obtain ⟨Cll, Chl, Clh, Chh, hm, h1, h2, h3, h4, h5⟩ :=
    pseudoFourierModeSol2D_four_mode_decomp_any ω₁ ω₂ hc ht
  exact ⟨Cll, Chl, Clh, Chh, fun N _ h1' h2' ↦ hm N
    (by rw [abs_of_pos hω₁]; exact h1') (by rw [abs_of_pos hω₂]; exact h2'), h1, h2, h3, h4, h5⟩

private lemma norm_pseudoFourierMode2D_eq (N : ℕ) (k₁ k₂ : ℤ)
    (p : (ZMod N × Fin 2) × (ZMod N × Fin 2)) :
    ‖pseudoFourierMode2D N k₁ k₂ p‖ = (2 * Real.pi)⁻¹ := by
  rw [pseudoFourierMode2D_apply, norm_mul, norm_pseudoFourierMode_eq, norm_pseudoFourierMode_eq,
    ← mul_inv, Real.mul_self_sqrt (by positivity)]

/-- Two-dimensional plane-wave convergence theorem (§2.5.1) for arbitrary integer modes
`ω₁, ω₂ : ℤ`: `O(h^4)` in general and optimal `O(h^5)` at `c = -4 / 13`. -/
theorem pseudoFourierModeSol2D_optimal_isBigO (ω₁ ω₂ : ℤ) {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 < t) :
    ((fun N : ℕ ↦ ‖pseudoFourierModeSol2D (N + 1) c ω₁ ω₂ t -
      Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)) •
        pseudoFourierMode2D (N + 1) ω₁ ω₂‖) =O[atTop] (fun N ↦ bfdStep (N + 1) ^ 4)) ∧
    (c = -4 / 13 →
      (fun N : ℕ ↦ ‖pseudoFourierModeSol2D (N + 1) c ω₁ ω₂ t -
        Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ)) •
          pseudoFourierMode2D (N + 1) ω₁ ω₂‖) =O[atTop] (fun N ↦ bfdStep (N + 1) ^ 5)) := by
  obtain ⟨Cll, Chl, Clh, Chh, h4m, hll4, hhl5, hlh5, hhh10, hll6⟩ :=
    pseudoFourierModeSol2D_four_mode_decomp_any ω₁ ω₂ hc ht
  let e : ℂ := Complex.exp (-(((ω₁ : ℝ) ^ 2 + (ω₂ : ℝ) ^ 2) * t : ℂ))
  have hbound_of : ∀ (k : ℕ), ((fun N ↦ Cll N - e) =O[atTop] (fun N ↦ bfdStep N ^ k)) →
      (Chl =O[atTop] (fun N ↦ bfdStep N ^ k)) → (Clh =O[atTop] (fun N ↦ bfdStep N ^ k)) →
      (Chh =O[atTop] (fun N ↦ bfdStep N ^ k)) →
      (fun N : ℕ ↦ ‖pseudoFourierModeSol2D (N + 1) c ω₁ ω₂ t -
        e • pseudoFourierMode2D (N + 1) ω₁ ω₂‖) =O[atTop] (fun N ↦ bfdStep (N + 1) ^ k) := by
    intro k h1 h2 h3 h4
    obtain ⟨K1, hK1⟩ := (h1.comp_tendsto (tendsto_add_atTop_nat 1)).bound
    obtain ⟨K2, hK2⟩ := (h2.comp_tendsto (tendsto_add_atTop_nat 1)).bound
    obtain ⟨K3, hK3⟩ := (h3.comp_tendsto (tendsto_add_atTop_nat 1)).bound
    obtain ⟨K4, hK4⟩ := (h4.comp_tendsto (tendsto_add_atTop_nat 1)).bound
    refine IsBigO.of_bound ((max K1 0 + max K2 0 + max K3 0 + max K4 0) * (2 * Real.pi)⁻¹) ?_
    filter_upwards [hK1, hK2, hK3, hK4, eventually_ge_atTop (max ω₁.natAbs ω₂.natAbs)]
      with N hN1 hN2 hN3 hN4 hNω
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg (by positivity)]
    intro p
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h4m (N + 1)
      (by rcases abs_cases ω₁ <;> omega) (by rcases abs_cases ω₂ <;> omega)]
    have hrew : (Cll (N + 1) * pseudoFourierMode2D (N + 1) ω₁ ω₂ p +
        Chl (N + 1) * pseudoFourierMode2D (N + 1) (bfdPartnerFreq (N + 1) ω₁) ω₂ p +
        Clh (N + 1) * pseudoFourierMode2D (N + 1) ω₁ (bfdPartnerFreq (N + 1) ω₂) p +
        Chh (N + 1) * pseudoFourierMode2D (N + 1) (bfdPartnerFreq (N + 1) ω₁)
          (bfdPartnerFreq (N + 1) ω₂) p) - e * pseudoFourierMode2D (N + 1) ω₁ ω₂ p =
        ((Cll (N + 1) - e) * pseudoFourierMode2D (N + 1) ω₁ ω₂ p +
          Chl (N + 1) * pseudoFourierMode2D (N + 1) (bfdPartnerFreq (N + 1) ω₁) ω₂ p) +
        (Clh (N + 1) * pseudoFourierMode2D (N + 1) ω₁ (bfdPartnerFreq (N + 1) ω₂) p +
          Chh (N + 1) * pseudoFourierMode2D (N + 1) (bfdPartnerFreq (N + 1) ω₁)
            (bfdPartnerFreq (N + 1) ω₂) p) := by ring
    rw [hrew]
    have b1 := hN1.trans (mul_le_mul_of_nonneg_right (le_max_left K1 0) (norm_nonneg _))
    have b2 := hN2.trans (mul_le_mul_of_nonneg_right (le_max_left K2 0) (norm_nonneg _))
    have b3 := hN3.trans (mul_le_mul_of_nonneg_right (le_max_left K3 0) (norm_nonneg _))
    have b4 := hN4.trans (mul_le_mul_of_nonneg_right (le_max_left K4 0) (norm_nonneg _))
    have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    calc ‖((Cll (N + 1) - e) * pseudoFourierMode2D (N + 1) ω₁ ω₂ p +
            Chl (N + 1) * pseudoFourierMode2D (N + 1) (bfdPartnerFreq (N + 1) ω₁) ω₂ p) +
          (Clh (N + 1) * pseudoFourierMode2D (N + 1) ω₁ (bfdPartnerFreq (N + 1) ω₂) p +
            Chh (N + 1) * pseudoFourierMode2D (N + 1) (bfdPartnerFreq (N + 1) ω₁)
              (bfdPartnerFreq (N + 1) ω₂) p)‖
        ≤ (‖Cll (N + 1) - e‖ * (2 * Real.pi)⁻¹ + ‖Chl (N + 1)‖ * (2 * Real.pi)⁻¹) +
          (‖Clh (N + 1)‖ * (2 * Real.pi)⁻¹ + ‖Chh (N + 1)‖ * (2 * Real.pi)⁻¹) := by
            refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
              ?_
            rw [norm_mul, norm_mul, norm_mul, norm_mul,
              norm_pseudoFourierMode2D_eq, norm_pseudoFourierMode2D_eq,
              norm_pseudoFourierMode2D_eq, norm_pseudoFourierMode2D_eq]
      _ ≤ (max K1 0 * ‖bfdStep (N + 1) ^ k‖ * (2 * Real.pi)⁻¹ +
            max K2 0 * ‖bfdStep (N + 1) ^ k‖ * (2 * Real.pi)⁻¹) +
          (max K3 0 * ‖bfdStep (N + 1) ^ k‖ * (2 * Real.pi)⁻¹ +
            max K4 0 * ‖bfdStep (N + 1) ^ k‖ * (2 * Real.pi)⁻¹) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right b1 hpi)
              (mul_le_mul_of_nonneg_right b2 hpi))
              (add_le_add (mul_le_mul_of_nonneg_right b3 hpi)
              (mul_le_mul_of_nonneg_right b4 hpi))
      _ = (max K1 0 + max K2 0 + max K3 0 + max K4 0) * (2 * Real.pi)⁻¹ *
            ‖bfdStep (N + 1) ^ k‖ := by ring
  exact ⟨hbound_of 4 hll4 (hhl5.trans (bfdStep_pow_isBigO (by norm_num)))
      (hlh5.trans (bfdStep_pow_isBigO (by norm_num)))
      (hhh10.trans (bfdStep_pow_isBigO (by norm_num))),
    fun hcopt ↦ hbound_of 5 ((hll6 hcopt).trans (bfdStep_pow_isBigO (by norm_num)))
      hhl5 hlh5 (hhh10.trans (bfdStep_pow_isBigO (by norm_num)))⟩

end TwoDimPlaneWave

end Papers.arxiv_2407_03338
