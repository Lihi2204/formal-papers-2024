module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub Aliyev, "The extremal values of the
   ratio of differences of power mean, arithmetic mean, and geometric mean", arXiv:2405.11947,
   https://arxiv.org/abs/2405.11947, DOI: https://doi.org/10.1007/s00009-025-02937-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11947.CurveW

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curve Derivatives and Derivative-Ratio Monotonicity (`arXiv:2405.11947`)

Formalizes the Section 3 differential calculus of `g(x)` and `p(x)` for *The extremal values of
the ratio of differences of power mean, arithmetic mean, and geometric mean* (`arXiv:2405.11947`,
`impan-article-2020Train.tex`), establishing the first and second
derivatives `g'`, `p'`, `g''`, `p''`, the identity `g'' / p'' = (g' / p') * W`, the derivative and
diagonal limit of `g' / p'`, and the strict monotonicity intervals of `g' / p'` across all
parameter regimes using the `W - 1` crossings from `Papers.arxiv-2405.11947.CurveW`. All
declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_11947.hasDerivAt_gCurve`, `hasDerivAt_deriv_gCurve`,
  `hasDerivAt_pCurve`, `hasDerivAt_deriv_pCurve`: first and second derivatives and signs of `g`
  and `p` on `(0, (n - 1)⁻¹)`.
- `Papers.arxiv_2405_11947.deriv2_g_div_p_eq`, `hasDerivAt_gDeriv_div_pDeriv`,
  `tendsto_gDeriv_div_pDeriv_inv`: ratio identity `g'' / p'' = (g' / p') * W`, derivative of
  `g' / p'`, and diagonal limit `r / (r - 1)` at `n⁻¹`.
- `Papers.arxiv_2405_11947.wFun_cross_neg`, `wFun_cross_btwn`, `wFun_cross_one_two`,
  `wFun_sign_mid`, `wFun_cross_gt_two`: exact signs and unit crossings `μ₁..μ₄` of `wFun` across
  all parameter regimes.
- `Papers.arxiv_2405_11947.gDerivDivPDeriv`, `continuousOn_gDerivDivPDeriv`,
  `hasDerivAt_gDerivDivPDeriv`, `gDeriv_div_pDeriv_mono_neg`, `gDeriv_div_pDeriv_mono_btwn`,
  `gDeriv_div_pDeriv_mono_one_two_lt`, `gDeriv_div_pDeriv_mono_one_two_ge`,
  `gDeriv_div_pDeriv_mono_two_le`, `gDeriv_div_pDeriv_mono_gt_two`: continuous extension of
  `g' / p'` across `n⁻¹` and strict monotonicity intervals across all six regimes.

## Source correspondence

- `impan-article-2020Train.tex`, Section 3 (lines 290–426).

## Formalization Notes

None.
-/

public section

open Filter PaperLib Set
open scoped Topology

namespace Papers.arxiv_2405_11947

private lemma hasDerivAt_one_sub_mul (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - ((n : ℝ) - 1) * t) (-((n : ℝ) - 1)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 - ((n : ℝ) - 1) * t) (0 - ((n : ℝ) - 1) * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul ((n : ℝ) - 1))
  exact h.congr_deriv (by ring)

private lemma rpow_eq_sub_two_mul_sq {a : ℝ} (ha : 0 < a) (e : ℝ) :
    a ^ e = a ^ (e - 2) * a ^ 2 := by
  rw [← Real.rpow_two, ← Real.rpow_add ha, sub_add_cancel]

private lemma rpow_sub_one_eq_sub_two_mul {a : ℝ} (ha : 0 < a) (e : ℝ) :
    a ^ (e - 1) = a ^ (e - 2) * a := by
  calc a ^ (e - 1) = a ^ ((e - 2) + 1) := by ring_nf
    _ = a ^ (e - 2) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
    _ = a ^ (e - 2) * a := by rw [Real.rpow_one]

/-! ### 1. First and second derivatives of `gCurve` and `pCurve` -/

/-- Positivity of `gCurve n x` on `(0, (n - 1)⁻¹)` (`1 < n`). -/
theorem gCurve_pos {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    0 < gCurve n x := by
  rw [gCurve_apply]
  exact Real.rpow_pos_of_pos (mul_pos (pow_pos hx.1 _) (one_sub_mul_pos hn hx.2)) _

/-- First derivative of `gCurve n` on `(0, (n - 1)⁻¹)` (`1 < n`). -/
theorem hasDerivAt_gCurve {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    HasDerivAt (gCurve n)
      ((((n : ℝ) - 1) * (1 - (n : ℝ) * x) /
        ((n : ℝ) * x * (1 - ((n : ℝ) - 1) * x))) * gCurve n x) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  let f : ℝ → ℝ := fun t ↦ t ^ (n - 1) * (1 - ((n : ℝ) - 1) * t)
  have hf_pos : 0 < f x := mul_pos (pow_pos hx.1 _) hlast
  have hf_deriv : HasDerivAt f
      (((n - 1 : ℕ) : ℝ) * x ^ (n - 2) * (1 - ((n : ℝ) - 1) * x) +
        x ^ (n - 1) * (-((n : ℝ) - 1))) x := by
    have h1 := hasDerivAt_pow (n - 1) x
    exact h1.fun_mul (hasDerivAt_one_sub_mul n x)
  have hpow : HasDerivAt (fun t : ℝ ↦ f t ^ (n : ℝ)⁻¹)
      ((((n - 1 : ℕ) : ℝ) * x ^ (n - 2) * (1 - ((n : ℝ) - 1) * x) +
          x ^ (n - 1) * (-((n : ℝ) - 1))) * (n : ℝ)⁻¹ * f x ^ ((n : ℝ)⁻¹ - 1)) x :=
    hf_deriv.rpow_const (Or.inl hf_pos.ne')
  have hcongr : (fun t : ℝ ↦ f t ^ (n : ℝ)⁻¹) = gCurve n := by
    ext t
    rw [gCurve_apply]
  rw [hcongr] at hpow
  refine hpow.congr_deriv ?_
  have hpow_sub : f x ^ ((n : ℝ)⁻¹ - 1) = gCurve n x / f x := by
    rw [Real.rpow_sub hf_pos, Real.rpow_one, gCurve_apply]
  have hx_pow : x ^ (n - 1) = x * x ^ (n - 2) := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, pow_succ']
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hfx_ne : f x ≠ 0 := hf_pos.ne'
  rw [hpow_sub, hcast]
  dsimp only [f] at hfx_ne ⊢
  rw [hx_pow] at hfx_ne ⊢
  have hxpow_ne : x ^ (n - 2) ≠ 0 := (pow_pos hx.1 _).ne'
  field_simp [hn_pos.ne', hx.1.ne', hlast.ne', hxpow_ne]
  ring

/-- Sign of `deriv (gCurve n) x` on `(0, n⁻¹)`: strictly positive. -/
theorem gCurve_deriv_pos_left {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : x ∈ Set.Ioo 0 (n : ℝ)⁻¹) :
    0 < deriv (gCurve n) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hinv_lt : (n : ℝ)⁻¹ < ((n : ℝ) - 1)⁻¹ :=
    (inv_lt_inv₀ hn_pos hn1).mpr (by linarith)
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hx.1, hx.2.trans hinv_lt⟩
  rw [(hasDerivAt_gCurve hn hx_oo).deriv]
  have hnx : 0 < 1 - (n : ℝ) * x :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hx.2 hn_pos).trans_eq (mul_inv_cancel₀ hn_pos.ne'))
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx_oo.2
  exact mul_pos (div_pos (mul_pos hn1 hnx) (mul_pos (mul_pos hn_pos hx.1) hlast))
    (gCurve_pos hn hx_oo)

/-- Sign of `deriv (gCurve n) x` on `(n⁻¹, (n - 1)⁻¹)`: strictly negative. -/
theorem gCurve_deriv_neg_right {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) :
    deriv (gCurve n) x < 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨(inv_pos.mpr hn_pos).trans hx.1, hx.2⟩
  rw [(hasDerivAt_gCurve hn hx_oo).deriv]
  have hnx : 1 - (n : ℝ) * x < 0 :=
    sub_neg.mpr ((mul_inv_cancel₀ hn_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left hx.1 hn_pos))
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx_oo.2
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn1 hnx)
      (mul_pos (mul_pos hn_pos hx_oo.1) hlast))
    (gCurve_pos hn hx_oo)

/-- Critical point of `gCurve n`: `deriv (gCurve n) n⁻¹ = 0`. -/
theorem deriv_gCurve_inv {n : ℕ} (hn : 1 < n) :
    deriv (gCurve n) (n : ℝ)⁻¹ = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(hasDerivAt_gCurve hn (inv_mem_Ioo hn)).deriv, mul_inv_cancel₀ hn0, sub_self, mul_zero,
    zero_div, zero_mul]

/-- Nonvanishing of `deriv (gCurve n) x` on `(0, (n - 1)⁻¹) \ {n⁻¹}`. -/
theorem gCurve_deriv_ne_zero {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    deriv (gCurve n) x ≠ 0 := by
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · exact (gCurve_deriv_pos_left hn ⟨hx.1, hlt⟩).ne'
  · exact (gCurve_deriv_neg_right hn ⟨hgt, hx.2⟩).ne

/-- Second derivative of `gCurve n` on `(0, (n - 1)⁻¹)` (`1 < n`). -/
theorem hasDerivAt_deriv_gCurve {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    HasDerivAt (deriv (gCurve n))
      (-(((n : ℝ) - 1) * gCurve n x) /
        ((n : ℝ) ^ 2 * x ^ 2 * (1 - ((n : ℝ) - 1) * x) ^ 2)) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let A : ℝ → ℝ := fun t ↦
    (((n : ℝ) - 1) / (n : ℝ)) * (t⁻¹ - (1 - ((n : ℝ) - 1) * t)⁻¹)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  have hA_eq : ∀ t ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹,
      deriv (gCurve n) t = A t * gCurve n t := fun t ht ↦ by
    have hlt := one_sub_mul_pos hn ht.2
    rw [(hasDerivAt_gCurve hn ht).deriv]
    dsimp only [A]
    field_simp [hn_pos.ne', ht.1.ne', hlt.ne']
    ring
  have hev : deriv (gCurve n) =ᶠ[𝓝 x] fun t ↦ A t * gCurve n t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact hA_eq t ht
  have hA_deriv : HasDerivAt A
      ((((n : ℝ) - 1) / (n : ℝ)) * (-(x ^ 2)⁻¹ - ((n : ℝ) - 1) / (1 - ((n : ℝ) - 1) * x) ^ 2))
      x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.1.ne'
    have hlin := hasDerivAt_one_sub_mul n x
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - ((n : ℝ) - 1) * t)⁻¹)
        ((-(-((n : ℝ) - 1))) / (1 - ((n : ℝ) - 1) * x) ^ 2) x :=
      hlin.inv hlast.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 - ((n : ℝ) - 1) * t)⁻¹)
        (((n : ℝ) - 1) / (1 - ((n : ℝ) - 1) * x) ^ 2) x := by
      simpa using h2
    exact (h1.fun_sub h3).const_mul (((n : ℝ) - 1) / (n : ℝ))
  have hprod := (hA_deriv.fun_mul (hasDerivAt_gCurve hn hx)).congr_of_eventuallyEq hev
  refine hprod.congr_deriv ?_
  have hAx : A x = ((n : ℝ) - 1) * (1 - (n : ℝ) * x) /
      ((n : ℝ) * x * (1 - ((n : ℝ) - 1) * x)) := by
    dsimp only [A]
    field_simp [hn_pos.ne', hx.1.ne', hlast.ne']
    ring
  rw [hAx]
  field_simp [hn_pos.ne', hx.1.ne', hlast.ne']
  ring

/-- Strict concavity of `gCurve n` on `(0, (n - 1)⁻¹)`: `deriv (deriv (gCurve n)) x < 0`. -/
theorem deriv2_gCurve_neg {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    deriv (deriv (gCurve n)) x < 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  rw [(hasDerivAt_deriv_gCurve hn hx).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hn1 (gCurve_pos hn hx)))
    (mul_pos (mul_pos (sq_pos_of_pos hn_pos) (sq_pos_of_pos hx.1)) (sq_pos_of_pos hlast))

/-- Positivity of `pCurve n r x` on `(0, (n - 1)⁻¹)` (`1 < n`). -/
theorem pCurve_pos {n : ℕ} (hn : 1 < n) (r : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    0 < pCurve n r x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  rw [pCurve_of_pos_coords hn r hx.1 hx.2]
  have hsum : 0 < ((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r) :=
    add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx.1 _)) (Real.rpow_pos_of_pos hlast _)
  exact Real.rpow_pos_of_pos (div_pos hsum hn_pos) r

private lemma hasDerivAt_pSum {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    HasDerivAt (fun t : ℝ ↦ ((n : ℝ) - 1) * t ^ (1 / r) + (1 - ((n : ℝ) - 1) * t) ^ (1 / r))
      ((((n : ℝ) - 1) / r) *
        (x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1))) x := by
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  have h1 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) - 1) * t ^ (1 / r))
      (((n : ℝ) - 1) * ((1 / r) * x ^ (1 / r - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul ((n : ℝ) - 1)
  have hlin := hasDerivAt_one_sub_mul n x
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - ((n : ℝ) - 1) * t) ^ (1 / r))
      (-((n : ℝ) - 1) * (1 / r) * (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1)) x :=
    hlin.rpow_const (Or.inl hlast.ne')
  refine (h1.fun_add h2).congr_deriv ?_
  field_simp [hr0]
  ring

/-- First derivative of `pCurve n r` on `(0, (n - 1)⁻¹)` (`1 < n`, `r ≠ 0`). -/
theorem hasDerivAt_pCurve {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    HasDerivAt (pCurve n r)
      ((((n : ℝ) - 1) * (x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1)) /
        (((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r))) *
          pCurve n r x) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  let S : ℝ → ℝ := fun t ↦ ((n : ℝ) - 1) * t ^ (1 / r) + (1 - ((n : ℝ) - 1) * t) ^ (1 / r)
  have hS_pos : 0 < S x :=
    add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx.1 _)) (Real.rpow_pos_of_pos hlast _)
  have hev : pCurve n r =ᶠ[𝓝 x] fun t ↦ (S t / (n : ℝ)) ^ r := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact pCurve_of_pos_coords hn r ht.1 ht.2
  have hS_div : HasDerivAt (fun t : ℝ ↦ S t / (n : ℝ))
      (((((n : ℝ) - 1) / r) *
        (x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1))) / (n : ℝ)) x :=
    (hasDerivAt_pSum hn hr0 hx).div_const (n : ℝ)
  have hpow := (hS_div.rpow_const (Or.inl (div_pos hS_pos hn_pos).ne')).congr_of_eventuallyEq hev
  refine hpow.congr_deriv ?_
  have hrpow : (S x / (n : ℝ)) ^ (r - 1) = pCurve n r x / (S x / (n : ℝ)) := by
    rw [Real.rpow_sub (div_pos hS_pos hn_pos), Real.rpow_one,
      pCurve_of_pos_coords hn r hx.1 hx.2]
  rw [hrpow]
  change (((((n : ℝ) - 1) / r) * (x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1))) /
        (n : ℝ)) * r * (pCurve n r x / (S x / (n : ℝ))) =
      (((n : ℝ) - 1) * (x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1)) / S x) *
        pCurve n r x
  field_simp [hr0, hn_pos.ne', hS_pos.ne']

/-- Critical point of `pCurve n r`: `deriv (pCurve n r) n⁻¹ = 0` (`1 < n`, `r ≠ 0`). -/
theorem deriv_pCurve_inv {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) :
    deriv (pCurve n r) (n : ℝ)⁻¹ = 0 := by
  rw [(hasDerivAt_pCurve hn hr0 (inv_mem_Ioo hn)).deriv, one_sub_mul_inv hn,
    sub_self, mul_zero, zero_div, zero_mul]

private lemma pCurve_deriv_diff_sign {n : ℕ} (hn : 1 < n) {r : ℝ}
    {x : ℝ} (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    (x < (n : ℝ)⁻¹ → (r < 0 ∨ 1 < r →
        0 < x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1)) ∧
      (0 < r ∧ r < 1 →
        x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1) < 0)) ∧
    ((n : ℝ)⁻¹ < x → (r < 0 ∨ 1 < r →
        x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1) < 0) ∧
      (0 < r ∧ r < 1 →
        0 < x ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  have hexp_neg : r < 0 ∨ 1 < r → 1 / r - 1 < 0 := by
    rintro (hr_neg | hr_gt)
    · have : 1 / r < 0 := one_div_neg.mpr hr_neg
      linarith
    · have : 1 / r < 1 := (div_lt_one (zero_lt_one.trans hr_gt)).mpr hr_gt
      linarith
  have hexp_pos : 0 < r ∧ r < 1 → 0 < 1 / r - 1 := by
    rintro ⟨hr0', hr1'⟩
    have : 1 < 1 / r := (one_lt_div hr0').mpr hr1'
    linarith
  constructor
  · intro hlt
    have hxy : x < 1 - ((n : ℝ) - 1) * x := by
      have : (n : ℝ) * x < 1 :=
        (mul_lt_mul_of_pos_left hlt hn_pos).trans_eq (mul_inv_cancel₀ hn_pos.ne')
      linarith
    exact ⟨fun hr ↦ sub_pos.mpr (Real.rpow_lt_rpow_of_neg hx.1 hxy (hexp_neg hr)),
      fun hr ↦ sub_neg.mpr (Real.rpow_lt_rpow hx.1.le hxy (hexp_pos hr))⟩
  · intro hgt
    have hyx : 1 - ((n : ℝ) - 1) * x < x := by
      have : 1 < (n : ℝ) * x :=
        (mul_inv_cancel₀ hn_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left hgt hn_pos)
      linarith
    exact ⟨fun hr ↦ sub_neg.mpr (Real.rpow_lt_rpow_of_neg hlast hyx (hexp_neg hr)),
      fun hr ↦ sub_pos.mpr (Real.rpow_lt_rpow hlast.le hyx (hexp_pos hr))⟩

/-- Positivity of `deriv (pCurve n r) x` on `(0, n⁻¹)` for `r < 0 ∨ 1 < r`. -/
theorem pCurve_deriv_pos_left {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ 1 < r) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (n : ℝ)⁻¹) :
    0 < deriv (pCurve n r) x := by
  have hr0 : r ≠ 0 := by rcases hr with h | h <;> linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ :=
    ⟨hx.1, hx.2.trans ((inv_lt_inv₀ hn_pos hn1).mpr (by linarith))⟩
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx_oo.2
  rw [(hasDerivAt_pCurve hn hr0 hx_oo).deriv]
  have hdiff := (pCurve_deriv_diff_sign hn hx_oo).1 hx.2 |>.1 hr
  have hden : 0 < ((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r) :=
    add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx.1 _)) (Real.rpow_pos_of_pos hlast _)
  exact mul_pos (div_pos (mul_pos hn1 hdiff) hden) (pCurve_pos hn r hx_oo)

/-- Negativity of `deriv (pCurve n r) x` on `(n⁻¹, (n - 1)⁻¹)` for `r < 0 ∨ 1 < r`. -/
theorem pCurve_deriv_neg_right {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ 1 < r) {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) :
    deriv (pCurve n r) x < 0 := by
  have hr0 : r ≠ 0 := by rcases hr with h | h <;> linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨(inv_pos.mpr hn_pos).trans hx.1, hx.2⟩
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx_oo.2
  rw [(hasDerivAt_pCurve hn hr0 hx_oo).deriv]
  have hdiff := (pCurve_deriv_diff_sign hn hx_oo).2 hx.1 |>.1 hr
  have hden : 0 < ((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r) :=
    add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx_oo.1 _)) (Real.rpow_pos_of_pos hlast _)
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn1 hdiff) hden)
    (pCurve_pos hn r hx_oo)

/-- Negativity of `deriv (pCurve n r) x` on `(0, n⁻¹)` for `0 < r < 1`. -/
theorem pCurve_deriv_neg_left {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (n : ℝ)⁻¹) :
    deriv (pCurve n r) x < 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ :=
    ⟨hx.1, hx.2.trans ((inv_lt_inv₀ hn_pos hn1).mpr (by linarith))⟩
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx_oo.2
  rw [(hasDerivAt_pCurve hn hr0.ne' hx_oo).deriv]
  have hdiff := (pCurve_deriv_diff_sign hn hx_oo).1 hx.2 |>.2 ⟨hr0, hr1⟩
  have hden : 0 < ((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r) :=
    add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx.1 _)) (Real.rpow_pos_of_pos hlast _)
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn1 hdiff) hden)
    (pCurve_pos hn r hx_oo)

/-- Positivity of `deriv (pCurve n r) x` on `(n⁻¹, (n - 1)⁻¹)` for `0 < r < 1`. -/
theorem pCurve_deriv_pos_right {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) :
    0 < deriv (pCurve n r) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨(inv_pos.mpr hn_pos).trans hx.1, hx.2⟩
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx_oo.2
  rw [(hasDerivAt_pCurve hn hr0.ne' hx_oo).deriv]
  have hdiff := (pCurve_deriv_diff_sign hn hx_oo).2 hx.1 |>.2 ⟨hr0, hr1⟩
  have hden : 0 < ((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r) :=
    add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx_oo.1 _)) (Real.rpow_pos_of_pos hlast _)
  exact mul_pos (div_pos (mul_pos hn1 hdiff) hden) (pCurve_pos hn r hx_oo)

/-- Nonvanishing of `deriv (pCurve n r) x` on `(0, (n - 1)⁻¹) \ {n⁻¹}` (`1 < n`, `r ≠ 0, 1`). -/
theorem pCurve_deriv_ne_zero {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    deriv (pCurve n r) x ≠ 0 := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · exact (pCurve_deriv_pos_left hn (Or.inl hr_neg) ⟨hx.1, hlt⟩).ne'
    · exact (pCurve_deriv_neg_right hn (Or.inl hr_neg) ⟨hgt, hx.2⟩).ne
  · exact absurd rfl hr0
  · rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
    · rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · exact (pCurve_deriv_neg_left hn hr_pos hr_lt1 ⟨hx.1, hlt⟩).ne
      · exact (pCurve_deriv_pos_right hn hr_pos hr_lt1 ⟨hgt, hx.2⟩).ne'
    · rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · exact (pCurve_deriv_pos_left hn (Or.inr hr_gt1) ⟨hx.1, hlt⟩).ne'
      · exact (pCurve_deriv_neg_right hn (Or.inr hr_gt1) ⟨hgt, hx.2⟩).ne

/-- Second derivative of `pCurve n r` on `(0, (n - 1)⁻¹)` (`1 < n`, `r ≠ 0`). -/
theorem hasDerivAt_deriv_pCurve {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    HasDerivAt (deriv (pCurve n r))
      (-(((n : ℝ) - 1) * (r - 1) * x ^ (1 / r - 2) *
          (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 2) * pCurve n r x) /
        (r * (((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r)) ^ 2)) x := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  let N : ℝ → ℝ := fun t ↦
    ((n : ℝ) - 1) * (t ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * t) ^ (1 / r - 1))
  let S : ℝ → ℝ := fun t ↦
    ((n : ℝ) - 1) * t ^ (1 / r) + (1 - ((n : ℝ) - 1) * t) ^ (1 / r)
  have hSx_pos : 0 < S x :=
    add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx.1 _)) (Real.rpow_pos_of_pos hlast _)
  have hev : deriv (pCurve n r) =ᶠ[𝓝 x] fun t ↦ (N t / S t) * pCurve n r t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hasDerivAt_pCurve hn hr0 ht).deriv
  have hN_deriv : HasDerivAt N
      (((n : ℝ) - 1) * (1 / r - 1) *
        (x ^ (1 / r - 2) + ((n : ℝ) - 1) * (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 2))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / r - 1)) ((1 / r - 1) * x ^ (1 / r - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
    have hlin := hasDerivAt_one_sub_mul n x
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - ((n : ℝ) - 1) * t) ^ (1 / r - 1))
        (-((n : ℝ) - 1) * (1 / r - 1) * (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 1 - 1)) x :=
      hlin.rpow_const (Or.inl hlast.ne')
    refine ((h1.fun_sub h2).const_mul ((n : ℝ) - 1)).congr_deriv ?_
    have hexp : 1 / r - 1 - 1 = 1 / r - 2 := by ring
    rw [hexp]
    ring
  have hB_deriv := hN_deriv.fun_div (hasDerivAt_pSum hn hr0 hx) hSx_pos.ne'
  have hprod := (hB_deriv.fun_mul (hasDerivAt_pCurve hn hr0 hx)).congr_of_eventuallyEq hev
  refine hprod.congr_deriv ?_
  let u := x
  let v := 1 - ((n : ℝ) - 1) * x
  have hu2 := rpow_eq_sub_two_mul_sq hx.1 (1 / r)
  have hv2 := rpow_eq_sub_two_mul_sq hlast (1 / r)
  have hu1 := rpow_sub_one_eq_sub_two_mul hx.1 (1 / r)
  have hv1 := rpow_sub_one_eq_sub_two_mul hlast (1 / r)
  have huv : v + ((n : ℝ) - 1) * u = 1 := by dsimp only [u, v]; ring
  dsimp only [N, S] at hSx_pos ⊢
  change (((((n : ℝ) - 1) * (1 / r - 1) * (u ^ (1 / r - 2) + ((n : ℝ) - 1) * v ^ (1 / r - 2))) *
      (((n : ℝ) - 1) * u ^ (1 / r) + v ^ (1 / r)) -
      ((n : ℝ) - 1) * (u ^ (1 / r - 1) - v ^ (1 / r - 1)) *
      ((((n : ℝ) - 1) / r) * (u ^ (1 / r - 1) - v ^ (1 / r - 1)))) /
      (((n : ℝ) - 1) * u ^ (1 / r) + v ^ (1 / r)) ^ 2 * pCurve n r x +
      ((n : ℝ) - 1) * (u ^ (1 / r - 1) - v ^ (1 / r - 1)) /
      (((n : ℝ) - 1) * u ^ (1 / r) + v ^ (1 / r)) *
      ((((n : ℝ) - 1) * (u ^ (1 / r - 1) - v ^ (1 / r - 1)) /
      (((n : ℝ) - 1) * u ^ (1 / r) + v ^ (1 / r))) * pCurve n r x)) =
      -(((n : ℝ) - 1) * (r - 1) * u ^ (1 / r - 2) * v ^ (1 / r - 2) * pCurve n r x) /
      (r * (((n : ℝ) - 1) * u ^ (1 / r) + v ^ (1 / r)) ^ 2)
  have hS_ne : ((n : ℝ) - 1) * u ^ (1 / r) + v ^ (1 / r) ≠ 0 := hSx_pos.ne'
  rw [hu2, hv2] at hS_ne ⊢
  rw [hu1, hv1]
  set ur2 := u ^ (1 / r - 2)
  set vr2 := v ^ (1 / r - 2)
  have hS_ne' : ((n : ℝ) - 1) * (ur2 * u ^ 2) + vr2 * v ^ 2 ≠ 0 := hS_ne
  have huv2 : (v + ((n : ℝ) - 1) * u) ^ 2 = 1 := by rw [huv, one_pow]
  field_simp [hr0, hS_ne']
  rw [← mul_one (ur2 * vr2), ← huv2]
  ring

private lemma deriv2_pCurve_factor {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    ∃ F : ℝ, 0 < F ∧ deriv (deriv (pCurve n r)) x = (-((r - 1) / r)) * F := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  have hS_pos : 0 < ((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r) :=
    add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx.1 _)) (Real.rpow_pos_of_pos hlast _)
  let F : ℝ := ((n : ℝ) - 1) * x ^ (1 / r - 2) *
      (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 2) * pCurve n r x /
      (((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r)) ^ 2
  have hF : 0 < F := div_pos (mul_pos (mul_pos (mul_pos hn1 (Real.rpow_pos_of_pos hx.1 _))
    (Real.rpow_pos_of_pos hlast _)) (pCurve_pos hn r hx)) (sq_pos_of_pos hS_pos)
  refine ⟨F, hF, ?_⟩
  rw [(hasDerivAt_deriv_pCurve hn hr0 hx).deriv]
  dsimp only [F]
  set ur := x ^ (1 / r - 2)
  set vr := (1 - ((n : ℝ) - 1) * x) ^ (1 / r - 2)
  have hS_ne : ((n : ℝ) - 1) * x ^ (1 / r) + (1 - ((n : ℝ) - 1) * x) ^ (1 / r) ≠ 0 := hS_pos.ne'
  field_simp [hr0, hS_ne]

/-- Strict concavity of `pCurve n r` on `(0, (n - 1)⁻¹)` for `r < 0 ∨ 1 < r`. -/
theorem deriv2_pCurve_neg {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ 1 < r) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    deriv (deriv (pCurve n r)) x < 0 := by
  have hr0 : r ≠ 0 := by rcases hr with h | h <;> linarith
  obtain ⟨F, hF, heq⟩ := deriv2_pCurve_factor hn hr0 hx
  have hcoeff : -((r - 1) / r) < 0 := by
    rcases hr with h | h
    · exact neg_neg_of_pos (div_pos_of_neg_of_neg (by linarith) h)
    · exact neg_neg_of_pos (div_pos (by linarith) (zero_lt_one.trans h))
  rw [heq]
  exact mul_neg_of_neg_of_pos hcoeff hF

/-- Strict convexity of `pCurve n r` on `(0, (n - 1)⁻¹)` for `0 < r < 1`. -/
theorem deriv2_pCurve_pos {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    0 < deriv (deriv (pCurve n r)) x := by
  obtain ⟨F, hF, heq⟩ := deriv2_pCurve_factor hn hr0.ne' hx
  rw [heq]
  exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hr0)) hF

/-- Nonvanishing of `deriv (deriv (pCurve n r)) x` on `(0, (n - 1)⁻¹)` (`1 < n`, `r ≠ 0, 1`). -/
theorem deriv2_pCurve_ne_zero {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    deriv (deriv (pCurve n r)) x ≠ 0 := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · exact (deriv2_pCurve_neg hn (Or.inl hr_neg) hx).ne
  · exact absurd rfl hr0
  · rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
    · exact (deriv2_pCurve_pos hn hr_pos hr_lt1 hx).ne'
    · exact (deriv2_pCurve_neg hn (Or.inr hr_gt1) hx).ne

/-! ### 3. Identity `g'' / p'' = (g' / p') * W` and derivative of `g' / p'` -/

/-- On `(0, (n - 1)⁻¹) \ {n⁻¹}`, `g'' / p'' = (g' / p') * W`. -/
theorem deriv2_g_div_p_eq {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    deriv (deriv (gCurve n)) x / deriv (deriv (pCurve n r)) x =
      (deriv (gCurve n) x / deriv (pCurve n r) x) * wFun n r x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hlast : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  have hs_ne1 : sMap n x ≠ 1 := by
    rw [ne_iff_lt_or_gt]
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · exact Or.inl ((sMap_lt_one_iff hn (Set.Ioo_subset_Ico_self hx)).mpr hlt)
    · exact Or.inr ((sMap_gt_one_iff hn (Set.Ioo_subset_Ico_self hx)).mpr hgt)
  rw [(hasDerivAt_deriv_gCurve hn hx).deriv, (hasDerivAt_deriv_pCurve hn hr0 hx).deriv,
    (hasDerivAt_gCurve hn hx).deriv, (hasDerivAt_pCurve hn hr0 hx).deriv,
    wFun_apply, uFun_of_ne_one r hs_ne1, vFun_apply, sMap_apply]
  set u := x
  set v := 1 - ((n : ℝ) - 1) * x
  have hu_pos : 0 < u := hx.1
  have hv_pos : 0 < v := hlast
  have hs_rpow1 : (u / v) ^ (1 - 1 / r) = u ^ (1 - 1 / r) * v ^ (1 / r - 1) := by
    rw [Real.div_rpow hu_pos.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le, neg_sub]
  have hs_rpow2 : (u / v) ^ (1 / r) = u ^ (1 / r) * v ^ (-1 / r) := by
    rw [Real.div_rpow hu_pos.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le, neg_div]
  have huv_inv : u ^ (1 - 1 / r) * u ^ (1 / r - 1) = 1 := by
    rw [← Real.rpow_add hu_pos, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  have hvv_inv : v ^ (1 / r) * v ^ (-1 / r) = 1 := by
    rw [← Real.rpow_add hv_pos, neg_div, add_neg_cancel, Real.rpow_zero]
  have hu_rpow2 := rpow_sub_one_eq_sub_two_mul hu_pos (1 / r)
  have hv_rpow2 := rpow_sub_one_eq_sub_two_mul hv_pos (1 / r)
  have hvv_one : v ^ (1 / r - 1) * v = v ^ (1 / r) := by
    nth_rw 2 [← Real.rpow_one v]
    rw [← Real.rpow_add hv_pos, sub_add_cancel]
  have hnx : 1 - (n : ℝ) * u = v - u := by dsimp only [u, v]; ring
  have hdiff_ne : u ^ (1 / r - 1) - v ^ (1 / r - 1) ≠ 0 := by
    intro h
    have h1 := sub_eq_zero.mp h
    have hne : (1 / r - 1 : ℝ) ≠ 0 := by
      intro h0
      have : 1 / r = 1 := sub_eq_zero.mp h0
      exact hr1 (by rw [div_eq_one_iff_eq hr0] at this; exact this.symm)
    have heq_uv : u = v := by
      have hlog : (1 / r - 1) * Real.log u = (1 / r - 1) * Real.log v := by
        have := congrArg Real.log h1
        rwa [Real.log_rpow hu_pos, Real.log_rpow hv_pos] at this
      exact Real.log_injOn_pos hu_pos hv_pos (mul_left_cancel₀ hne hlog)
    apply hx_ne
    have hnx0 : (n : ℝ) * u = 1 := by dsimp only [u, v] at heq_uv; linarith
    calc u = (n : ℝ)⁻¹ * ((n : ℝ) * u) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ = (n : ℝ)⁻¹ := by rw [hnx0, mul_one]
  have huv_ne : u / v - 1 ≠ 0 := by rw [sMap_apply] at hs_ne1; exact sub_ne_zero.mpr hs_ne1
  have hvu_ne : v - u ≠ 0 := fun h ↦ huv_ne <| by
    rw [div_sub_one hv_pos.ne', sub_eq_zero.mpr (sub_eq_zero.mp h).symm, zero_div]
  have hg_ne : gCurve n u ≠ 0 := (gCurve_pos hn hx).ne'
  have hp_ne : pCurve n r u ≠ 0 := (pCurve_pos hn r hx).ne'
  have hr1_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  set ur := u ^ (1 / r)
  set vr := v ^ (1 / r)
  set ur1 := u ^ (1 / r - 1)
  set vr1 := v ^ (1 / r - 1)
  set ur2 := u ^ (1 / r - 2)
  set vr2 := v ^ (1 / r - 2)
  set u1r := u ^ (1 - 1 / r)
  set vnr := v ^ (-1 / r)
  have hS_ne : ((n : ℝ) - 1) * ur + vr ≠ 0 :=
    (add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hu_pos _))
      (Real.rpow_pos_of_pos hv_pos _)).ne'
  have hu1_ne : ur1 ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  have hv1_ne : vr1 ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
  have hu2_ne : ur2 ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  have hv2_ne : vr2 ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
  have hvr_ne : vr ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
  have huFun_eq :
      ((u / v) ^ (1 - 1 / r) - 1) / ((1 - 1 / r) * (u / v - 1)) =
        (r * v * (ur1 - vr1)) / ((r - 1) * (v - u) * ur1) := by
    rw [hs_rpow1]
    have hnum_fac : (u1r * vr1 - 1) * ur1 = vr1 - ur1 := by
      rw [sub_mul, one_mul, mul_right_comm, huv_inv, one_mul]
    have hden_eq : (1 - 1 / r) * (u / v - 1) = -((r - 1) * (v - u)) / (r * v) := by
      field_simp [hr0, hv_pos.ne']; ring
    rw [hden_eq, ← mul_div_mul_right _ _ hu1_ne, hnum_fac]
    field_simp [hr0, hr1_ne, hvu_ne, hu1_ne, hv_pos.ne']; ring
  have hvFun_eq :
      (((n : ℝ) - 1) * (u / v) ^ (1 / r) + 1) / (n : ℝ) =
        (((n : ℝ) - 1) * ur + vr) / ((n : ℝ) * vr) := by
    rw [hs_rpow2]
    have hmul : ((n : ℝ) - 1) * (ur * vnr) + 1 = (((n : ℝ) - 1) * ur + vr) * vnr := by
      rw [add_mul, mul_assoc, hvv_inv]
    have hvr_inv : vnr = vr⁻¹ := by dsimp only [vnr, vr]; rw [neg_div, Real.rpow_neg hv_pos.le]
    rw [hmul, hvr_inv]
    field_simp [hn_pos.ne', hvr_ne]
  have hw_eq :
      ((u / v) ^ (1 - 1 / r) - 1) / ((1 - 1 / r) * (u / v - 1)) *
        ((((n : ℝ) - 1) * (u / v) ^ (1 / r) + 1) / (n : ℝ)) =
      (r * (((n : ℝ) - 1) * ur + vr) * (ur1 - vr1)) /
        ((n : ℝ) * (r - 1) * (v - u) * ur1 * vr1) := by
    rw [huFun_eq, hvFun_eq, ← hvv_one]
    field_simp [hr1_ne, hvu_ne, hu1_ne, hn_pos.ne', hv1_ne, hv_pos.ne']
  rw [hw_eq, hnx]
  rw [hu_rpow2, hv_rpow2] at hdiff_ne ⊢
  have hdiff_ne' : u * ur2 - v * vr2 ≠ 0 := by rw [mul_comm u, mul_comm v]; exact hdiff_ne
  field_simp [hn_pos.ne', hn1.ne', hr0, hr1_ne, hu_pos.ne', hv_pos.ne',
    hu2_ne, hv2_ne, hp_ne, hS_ne, hvu_ne, hdiff_ne']

/-- Derivative of `x ↦ deriv (gCurve n) x / deriv (pCurve n r) x` away from `n⁻¹` on
`(0, (n - 1)⁻¹)`. -/
theorem hasDerivAt_gDeriv_div_pDeriv {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    HasDerivAt (fun t ↦ deriv (gCurve n) t / deriv (pCurve n r) t)
      ((wFun n r x - 1) *
        (deriv (deriv (pCurve n r)) x * deriv (gCurve n) x / (deriv (pCurve n r) x) ^ 2)) x := by
  have hp'_ne : deriv (pCurve n r) x ≠ 0 := pCurve_deriv_ne_zero hn hr0 hr1 hx hx_ne
  have hp''_ne : deriv (deriv (pCurve n r)) x ≠ 0 := deriv2_pCurve_ne_zero hn hr0 hr1 hx
  have hd_g := hasDerivAt_deriv_gCurve hn hx
  have hd_p := hasDerivAt_deriv_pCurve hn hr0 hx
  have hq := (hd_g.congr_deriv hd_g.deriv.symm).div (hd_p.congr_deriv hd_p.deriv.symm) hp'_ne
  refine hq.congr_deriv ?_
  have h2 := deriv2_g_div_p_eq hn hr0 hr1 hx hx_ne
  have hmul : deriv (deriv (gCurve n)) x =
      (deriv (gCurve n) x / deriv (pCurve n r) x) * wFun n r x * deriv (deriv (pCurve n r)) x :=
    (div_eq_iff hp''_ne).mp h2
  rw [hmul]
  field_simp [hp'_ne]

/-- Limit of `deriv (gCurve n) x / deriv (pCurve n r) x` at `x = n⁻¹` equals `r / (r - 1)`. -/
theorem tendsto_gDeriv_div_pDeriv_inv {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    Tendsto (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (𝓝[≠] (n : ℝ)⁻¹) (𝓝 (r / (r - 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hmem : (n : ℝ)⁻¹ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := inv_mem_Ioo hn
  have hg'' := hasDerivAt_deriv_gCurve hn hmem
  have hp'' := hasDerivAt_deriv_pCurve hn hr0 hmem
  have hg_slope : Tendsto (fun x ↦ (deriv (gCurve n) x - 0) / (x - (n : ℝ)⁻¹)) (𝓝[≠] (n : ℝ)⁻¹)
      (𝓝 (-(((n : ℝ) - 1) * gCurve n (n : ℝ)⁻¹) /
        ((n : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ 2 * (1 - ((n : ℝ) - 1) * (n : ℝ)⁻¹) ^ 2))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hg'').congr' (Eventually.of_forall fun x ↦ ?_)
    rw [slope_def_field, deriv_gCurve_inv hn]
  have hp_slope : Tendsto (fun x ↦ (deriv (pCurve n r) x - 0) / (x - (n : ℝ)⁻¹))
      (𝓝[≠] (n : ℝ)⁻¹)
      (𝓝 (-(((n : ℝ) - 1) * (r - 1) * ((n : ℝ)⁻¹) ^ (1 / r - 2) *
          (1 - ((n : ℝ) - 1) * (n : ℝ)⁻¹) ^ (1 / r - 2) * pCurve n r (n : ℝ)⁻¹) /
        (r * (((n : ℝ) - 1) * ((n : ℝ)⁻¹) ^ (1 / r) +
          (1 - ((n : ℝ) - 1) * (n : ℝ)⁻¹) ^ (1 / r)) ^ 2))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hp'').congr' (Eventually.of_forall fun x ↦ ?_)
    rw [slope_def_field, deriv_pCurve_inv hn hr0]
  have hg_val : -(((n : ℝ) - 1) * gCurve n (n : ℝ)⁻¹) /
      ((n : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ 2 * (1 - ((n : ℝ) - 1) * (n : ℝ)⁻¹) ^ 2) =
      -((n : ℝ) - 1) * (n : ℝ) := by
    rw [gCurve_inv (Nat.zero_lt_of_lt hn), one_sub_mul_inv hn]
    field_simp [hn_pos.ne']
  have hp_val : -(((n : ℝ) - 1) * (r - 1) * ((n : ℝ)⁻¹) ^ (1 / r - 2) *
      (1 - ((n : ℝ) - 1) * (n : ℝ)⁻¹) ^ (1 / r - 2) * pCurve n r (n : ℝ)⁻¹) /
      (r * (((n : ℝ) - 1) * ((n : ℝ)⁻¹) ^ (1 / r) +
        (1 - ((n : ℝ) - 1) * (n : ℝ)⁻¹) ^ (1 / r)) ^ 2) =
      -((n : ℝ) - 1) * (n : ℝ) * (r - 1) / r := by
    rw [pCurve_inv hn hr0, one_sub_mul_inv hn]
    have hpos_inv : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    have h4 : ((n : ℝ)⁻¹) ^ (-4 : ℝ) = (n : ℝ) ^ 4 := by
      rw [Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow2 : ((n : ℝ)⁻¹) ^ (1 / r - 2) * ((n : ℝ)⁻¹) ^ (1 / r - 2) =
        ((n : ℝ)⁻¹) ^ (2 / r) * (n : ℝ) ^ 4 := by
      rw [← Real.rpow_add hpos_inv, show (1 / r - 2) + (1 / r - 2) = 2 / r + (-4 : ℝ) by ring,
        Real.rpow_add hpos_inv, h4]
    have hsum : ((n : ℝ) - 1) * ((n : ℝ)⁻¹) ^ (1 / r) + ((n : ℝ)⁻¹) ^ (1 / r) =
        (n : ℝ) * ((n : ℝ)⁻¹) ^ (1 / r) := by ring
    have hsum_sq : ((n : ℝ) * ((n : ℝ)⁻¹) ^ (1 / r)) ^ 2 =
        (n : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ (2 / r) := by
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ)⁻¹) ^ (1 / r)) 2,
        ← Real.rpow_mul hpos_inv.le]
      congr 2; ring
    rw [hsum, hsum_sq]
    set pr := ((n : ℝ)⁻¹) ^ (2 / r)
    have hpow_ne : pr ≠ 0 := (Real.rpow_pos_of_pos hpos_inv _).ne'
    have hnum : -(((n : ℝ) - 1) * (r - 1) * ((n : ℝ)⁻¹) ^ (1 / r - 2) *
        ((n : ℝ)⁻¹) ^ (1 / r - 2) * (n : ℝ)⁻¹) =
        -(((n : ℝ) - 1) * (r - 1) * (pr * (n : ℝ) ^ 4) * (n : ℝ)⁻¹) := by
      rw [← hpow2]; ring
    rw [hnum]
    field_simp [hr0, hn_pos.ne', hpow_ne]
  rw [hg_val] at hg_slope
  rw [hp_val] at hp_slope
  have hp_val_ne : -((n : ℝ) - 1) * (n : ℝ) * (r - 1) / r ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn1.ne') hn_pos.ne')
      (sub_ne_zero.mpr hr1)) hr0
  have hdiv := hg_slope.div hp_slope hp_val_ne
  have hlim_eq : (-((n : ℝ) - 1) * (n : ℝ)) / (-((n : ℝ) - 1) * (n : ℝ) * (r - 1) / r) =
      r / (r - 1) := by
    field_simp [hn1.ne', hn_pos.ne', sub_ne_zero.mpr hr1, hr0]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hsub_ne : x - (n : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hx
  change ((deriv (gCurve n) x - 0) / (x - (n : ℝ)⁻¹)) /
      ((deriv (pCurve n r) x - 0) / (x - (n : ℝ)⁻¹)) =
      deriv (gCurve n) x / deriv (pCurve n r) x
  rw [sub_zero, sub_zero, div_div_div_cancel_right₀ hsub_ne]

/-! ### 4. Exact signs and unit crossings `μ_1..μ_4` of `wFun` -/

private lemma exists_near_one_of_deriv_ne_zero {Q : ℝ → ℝ} {d : ℝ} (hQ : HasDerivAt Q d 1)
    (hQ1 : Q 1 = 1) :
    (d < 0 → (∃ s₀ ∈ Set.Ioo 0 1, 1 < Q s₀) ∧ (∃ s₁ ∈ Set.Ioi 1, Q s₁ < 1)) ∧
    (0 < d → (∃ s₀ ∈ Set.Ioo 0 1, Q s₀ < 1) ∧ (∃ s₁ ∈ Set.Ioi 1, 1 < Q s₁)) := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hQ
  have hmemL : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have hmemR : ∀ᶠ s in 𝓝[>] (1 : ℝ), s ∈ Set.Ioi 1 := eventually_mem_nhdsWithin
  refine ⟨fun hd ↦ ⟨?_, ?_⟩, fun hd ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨s₀, hs₀, hsl₀⟩ := (hmemL.and ((hsl.mono_left (nhdsLT_le_nhdsNE 1)).eventually
      (Iio_mem_nhds hd))).exists
    rw [slope_def_field, hQ1] at hsl₀
    exact ⟨s₀, hs₀, by have := (div_lt_iff_of_neg (sub_neg.mpr hs₀.2)).mp hsl₀; linarith⟩
  · obtain ⟨s₁, hs₁, hsl₁⟩ := (hmemR.and ((hsl.mono_left (nhdsGT_le_nhdsNE 1)).eventually
      (Iio_mem_nhds hd))).exists
    rw [slope_def_field, hQ1] at hsl₁
    exact ⟨s₁, hs₁, by have := (div_lt_iff₀ (sub_pos.mpr hs₁)).mp hsl₁; linarith⟩
  · obtain ⟨s₀, hs₀, hsl₀⟩ := (hmemL.and ((hsl.mono_left (nhdsLT_le_nhdsNE 1)).eventually
      (Ioi_mem_nhds hd))).exists
    rw [slope_def_field, hQ1] at hsl₀
    exact ⟨s₀, hs₀, by have := (lt_div_iff_of_neg (sub_neg.mpr hs₀.2)).mp hsl₀; linarith⟩
  · obtain ⟨s₁, hs₁, hsl₁⟩ := (hmemR.and ((hsl.mono_left (nhdsGT_le_nhdsNE 1)).eventually
      (Ioi_mem_nhds hd))).exists
    rw [slope_def_field, hQ1] at hsl₁
    exact ⟨s₁, hs₁, by have := (lt_div_iff₀ (sub_pos.mpr hs₁)).mp hsl₁; linarith⟩

private lemma uShape_cross_right {Q : ℝ → ℝ}
    (htri : StrictMonoOn Q (Set.Ioi 0) ∨ StrictAntiOn Q (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictAntiOn Q (Set.Ioc 0 c) ∧ StrictMonoOn Q (Set.Ici c))
    (hcont : ContinuousOn Q (Set.Ioi 0)) (hQ1 : Q 1 = 1) {d : ℝ} (hQ : HasDerivAt Q d 1)
    (hd : d < 0) (htop : Tendsto Q atTop atTop) :
    (∀ s ∈ Set.Ioo 0 1, 1 < Q s) ∧
    ∃ σ ∈ Set.Ioi 1, (∀ s ∈ Set.Ioo 1 σ, Q s < 1) ∧ Q σ = 1 ∧ (∀ s ∈ Set.Ioi σ, 1 < Q s) := by
  obtain ⟨_, ⟨s₁, hs₁, hQs₁⟩⟩ := (exists_near_one_of_deriv_ne_zero hQ hQ1).1 hd
  rcases htri with hm | ha | ⟨c, hc, hanti, hmono⟩
  · exact absurd (hm one_pos (one_pos.trans hs₁) hs₁) (by linarith)
  · obtain ⟨s₂, hs₂_gt, _⟩ :=
      ((eventually_gt_atTop 1).and (htop.eventually (eventually_gt_atTop 1))).exists
    exact absurd (ha one_pos (one_pos.trans hs₂_gt) hs₂_gt) (by linarith)
  · have hc_gt : 1 < c := by
      by_contra hle; push Not at hle
      exact absurd (hmono (Set.mem_Ici.mpr hle) (Set.mem_Ici.mpr (hle.trans hs₁.le)) hs₁)
        (by linarith)
    have hQc : Q c < 1 := hQ1 ▸ hanti ⟨one_pos, hc_gt.le⟩ ⟨hc, le_rfl⟩ hc_gt
    obtain ⟨s₂, hs₂_gt, hQs₂⟩ :=
      ((eventually_gt_atTop c).and (htop.eventually (eventually_gt_atTop 1))).exists
    obtain ⟨σ, hσ_mem, hQσ⟩ := intermediate_value_Icc hs₂_gt.le
      (hcont.mono fun t ht ↦ hc.trans_le ht.1) ⟨hQc.le, hQs₂.le⟩
    have hcσ : c < σ := lt_of_le_of_ne hσ_mem.1 fun h ↦ by linarith [h ▸ hQσ]
    refine ⟨fun s hs ↦ hQ1 ▸ hanti ⟨hs.1, hs.2.le.trans hc_gt.le⟩ ⟨one_pos, hc_gt.le⟩ hs.2,
      σ, hc_gt.trans hcσ, fun s hs ↦ ?_, hQσ,
      fun s hs ↦ hQσ ▸ hmono (Set.mem_Ici.mpr hcσ.le) (Set.mem_Ici.mpr (hcσ.le.trans hs.le)) hs⟩
    rcases le_or_gt s c with hsc | hcs
    · exact hQ1 ▸ hanti ⟨one_pos, hc_gt.le⟩ ⟨one_pos.trans hs.1, hsc⟩ hs.1
    · exact hQσ ▸ hmono (Set.mem_Ici.mpr hcs.le) (Set.mem_Ici.mpr hcσ.le) hs.2

private lemma uShape_cross_left {Q : ℝ → ℝ}
    (htri : StrictMonoOn Q (Set.Ioi 0) ∨ StrictAntiOn Q (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictAntiOn Q (Set.Ioc 0 c) ∧ StrictMonoOn Q (Set.Ici c))
    (hcont : ContinuousOn Q (Set.Ioi 0)) (hQ1 : Q 1 = 1) {d : ℝ} (hQ : HasDerivAt Q d 1)
    (hd : 0 < d) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 1) (hQs₀ : 1 < Q s₀) :
    (∃ σ ∈ Set.Ioo 0 1,
      (∀ s ∈ Set.Ioo 0 σ, 1 < Q s) ∧ Q σ = 1 ∧ (∀ s ∈ Set.Ioo σ 1, Q s < 1)) ∧
    (∀ s ∈ Set.Ioi 1, 1 < Q s) := by
  obtain ⟨⟨s₀', hs₀', hQs₀'⟩, _⟩ := (exists_near_one_of_deriv_ne_zero hQ hQ1).2 hd
  rcases htri with hm | ha | ⟨c, _, hanti, hmono⟩
  · exact absurd (hm hs₀.1 one_pos hs₀.2) (by linarith)
  · exact absurd (ha hs₀'.1 one_pos hs₀'.2) (by linarith)
  · have hc_lt : c < 1 := by
      by_contra hle; push Not at hle
      exact absurd (hanti ⟨hs₀'.1, hs₀'.2.le.trans hle⟩ ⟨one_pos, hle⟩ hs₀'.2) (by linarith)
    have hQc : Q c < 1 := hQ1 ▸ hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc_lt.le) hc_lt
    have hs₀c : s₀ < c := by
      by_contra hle; push Not at hle
      exact absurd (hmono (Set.mem_Ici.mpr hle) (Set.mem_Ici.mpr hc_lt.le) hs₀.2) (by linarith)
    obtain ⟨σ, hσ_mem, hQσ⟩ := intermediate_value_Icc' hs₀c.le
      (hcont.mono fun t ht ↦ hs₀.1.trans_le ht.1) ⟨hQc.le, hQs₀.le⟩
    have hσc : σ < c := lt_of_le_of_ne hσ_mem.2 fun h ↦ by linarith [h ▸ hQσ]
    have hσ_pos : 0 < σ := hs₀.1.trans_le hσ_mem.1
    refine ⟨⟨σ, ⟨hσ_pos, hσc.trans hc_lt⟩,
      fun s hs ↦ hQσ ▸ hanti ⟨hs.1, hs.2.le.trans hσc.le⟩ ⟨hσ_pos, hσc.le⟩ hs.2,
      hQσ, fun s hs ↦ ?_⟩,
      fun s hs ↦ hQ1 ▸ hmono (Set.mem_Ici.mpr hc_lt.le)
        (Set.mem_Ici.mpr (hc_lt.le.trans hs.le)) hs⟩
    rcases le_or_gt s c with hsc | hcs
    · exact hQσ ▸ hanti ⟨hσ_pos, hσc.le⟩ ⟨hσ_pos.trans hs.1, hsc⟩ hs.1
    · exact hQ1 ▸ hmono (Set.mem_Ici.mpr hcs.le) (Set.mem_Ici.mpr hc_lt.le) hs.2

private lemma uShape_lt_left_gt_right {Q : ℝ → ℝ}
    (htri : StrictMonoOn Q (Set.Ioi 0) ∨ StrictAntiOn Q (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictAntiOn Q (Set.Ioc 0 c) ∧ StrictMonoOn Q (Set.Ici c))
    (hQ1 : Q 1 = 1) {d : ℝ} (hQ : HasDerivAt Q d 1) (hd : 0 < d) {L : ℝ}
    (hlim : Tendsto Q (𝓝[>] 0) (𝓝 L)) (hL : L ≤ 1) :
    (∀ s ∈ Set.Ioo 0 1, Q s < 1) ∧ (∀ s ∈ Set.Ioi 1, 1 < Q s) := by
  obtain ⟨⟨s₀', hs₀', hQs₀'⟩, _⟩ := (exists_near_one_of_deriv_ne_zero hQ hQ1).2 hd
  rcases htri with hm | ha | ⟨c, _, hanti, hmono⟩
  · exact ⟨fun s hs ↦ hQ1 ▸ hm hs.1 one_pos hs.2,
      fun s hs ↦ hQ1 ▸ hm one_pos (one_pos.trans hs) hs⟩
  · exact absurd (ha hs₀'.1 one_pos hs₀'.2) (by linarith)
  · have hc_lt : c < 1 := by
      by_contra hle; push Not at hle
      exact absurd (hanti ⟨hs₀'.1, hs₀'.2.le.trans hle⟩ ⟨one_pos, hle⟩ hs₀'.2) (by linarith)
    refine ⟨fun s hs ↦ ?_,
      fun s hs ↦ hQ1 ▸ hmono (Set.mem_Ici.mpr hc_lt.le)
        (Set.mem_Ici.mpr (hc_lt.le.trans hs.le)) hs⟩
    rcases le_or_gt c s with hcs | hsc
    · exact hQ1 ▸ hmono (Set.mem_Ici.mpr hcs) (Set.mem_Ici.mpr hc_lt.le) hs.2
    · by_contra hge; push Not at hge
      have h1 := hanti ⟨half_pos hs.1, (half_lt_self hs.1).le.trans hsc.le⟩ ⟨hs.1, hsc.le⟩
        (half_lt_self hs.1)
      have hev : ∀ᶠ t in 𝓝[>] 0, Q (s / 2) ≤ Q t := by
        filter_upwards [Ioo_mem_nhdsGT (half_pos hs.1)] with t ht
        exact (hanti ⟨ht.1, ht.2.le.trans ((half_lt_self hs.1).le.trans hsc.le)⟩
          ⟨half_pos hs.1, (half_lt_self hs.1).le.trans hsc.le⟩ ht.2).le
      linarith [ge_of_tendsto hlim hev]

private lemma capShape_lt_left_gt_right {Q : ℝ → ℝ}
    (htri : StrictMonoOn Q (Set.Ioi 0) ∨ StrictAntiOn Q (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictMonoOn Q (Set.Ioc 0 c) ∧ StrictAntiOn Q (Set.Ici c))
    (hQ1 : Q 1 = 1) {d : ℝ} (hQ : HasDerivAt Q d 1) (hd : 0 < d) {L : ℝ}
    (hlim : Tendsto Q atTop (𝓝 L)) (hL : 1 ≤ L) :
    (∀ s ∈ Set.Ioo 0 1, Q s < 1) ∧ (∀ s ∈ Set.Ioi 1, 1 < Q s) := by
  obtain ⟨_, ⟨s₁, hs₁, hQs₁⟩⟩ := (exists_near_one_of_deriv_ne_zero hQ hQ1).2 hd
  rcases htri with hm | ha | ⟨c, _, hmono, hanti⟩
  · exact ⟨fun s hs ↦ hQ1 ▸ hm hs.1 one_pos hs.2,
      fun s hs ↦ hQ1 ▸ hm one_pos (one_pos.trans hs) hs⟩
  · exact absurd (ha one_pos (one_pos.trans hs₁) hs₁) (by linarith)
  · have hc_gt : 1 < c := by
      by_contra hle; push Not at hle
      exact absurd (hanti (Set.mem_Ici.mpr hle) (Set.mem_Ici.mpr (hle.trans hs₁.le)) hs₁)
        (by linarith)
    refine ⟨fun s hs ↦ hQ1 ▸ hmono ⟨hs.1, hs.2.le.trans hc_gt.le⟩ ⟨one_pos, hc_gt.le⟩ hs.2,
      fun s hs ↦ ?_⟩
    rcases le_or_gt s c with hsc | hcs
    · exact hQ1 ▸ hmono ⟨one_pos, hc_gt.le⟩ ⟨one_pos.trans hs, hsc⟩ hs
    · by_contra hle; push Not at hle
      have h1 := hanti (Set.mem_Ici.mpr hcs.le) (Set.mem_Ici.mpr (hcs.le.trans (lt_add_one s).le))
        (lt_add_one s)
      have hev : ∀ᶠ t in atTop, Q t ≤ Q (s + 1) := by
        filter_upwards [eventually_gt_atTop (s + 1)] with t ht
        exact (hanti (Set.mem_Ici.mpr (hcs.le.trans (lt_add_one s).le))
          (Set.mem_Ici.mpr (hcs.le.trans ((lt_add_one s).trans ht).le)) ht).le
      linarith [le_of_tendsto hlim hev]

private lemma capShape_cross_right {Q : ℝ → ℝ}
    (htri : StrictMonoOn Q (Set.Ioi 0) ∨ StrictAntiOn Q (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictMonoOn Q (Set.Ioc 0 c) ∧ StrictAntiOn Q (Set.Ici c))
    (hcont : ContinuousOn Q (Set.Ioi 0)) (hQ1 : Q 1 = 1) {d : ℝ} (hQ : HasDerivAt Q d 1)
    (hd : 0 < d) {L : ℝ} (hlim : Tendsto Q atTop (𝓝 L)) (hL : L < 1) :
    (∀ s ∈ Set.Ioo 0 1, Q s < 1) ∧
    ∃ σ ∈ Set.Ioi 1, (∀ s ∈ Set.Ioo 1 σ, 1 < Q s) ∧ Q σ = 1 ∧ (∀ s ∈ Set.Ioi σ, Q s < 1) := by
  obtain ⟨_, ⟨s₁, hs₁, hQs₁⟩⟩ := (exists_near_one_of_deriv_ne_zero hQ hQ1).2 hd
  rcases htri with hm | ha | ⟨c, hc, hmono, hanti⟩
  · have hev : ∀ᶠ t in atTop, Q s₁ ≤ Q t := by
      filter_upwards [eventually_gt_atTop s₁] with t ht
      exact (hm (one_pos.trans hs₁) (one_pos.trans (hs₁.trans ht)) ht).le
    linarith [ge_of_tendsto hlim hev]
  · exact absurd (ha one_pos (one_pos.trans hs₁) hs₁) (by linarith)
  · have hc_gt : 1 < c := by
      by_contra hle; push Not at hle
      exact absurd (hanti (Set.mem_Ici.mpr hle) (Set.mem_Ici.mpr (hle.trans hs₁.le)) hs₁)
        (by linarith)
    have hQc : 1 < Q c := hQ1 ▸ hmono ⟨one_pos, hc_gt.le⟩ ⟨hc, le_rfl⟩ hc_gt
    obtain ⟨s₂, hs₂_gt, hQs₂⟩ :=
      ((eventually_gt_atTop c).and (hlim.eventually (Iio_mem_nhds hL))).exists
    obtain ⟨σ, hσ_mem, hQσ⟩ := intermediate_value_Icc' hs₂_gt.le
      (hcont.mono fun t ht ↦ hc.trans_le ht.1) ⟨hQs₂.le, hQc.le⟩
    have hcσ : c < σ := lt_of_le_of_ne hσ_mem.1 fun h ↦ by linarith [h ▸ hQσ]
    refine ⟨fun s hs ↦ hQ1 ▸ hmono ⟨hs.1, hs.2.le.trans hc_gt.le⟩ ⟨one_pos, hc_gt.le⟩ hs.2,
      σ, hc_gt.trans hcσ, fun s hs ↦ ?_, hQσ,
      fun s hs ↦ hQσ ▸ hanti (Set.mem_Ici.mpr hcσ.le) (Set.mem_Ici.mpr (hcσ.le.trans hs.le)) hs⟩
    rcases le_or_gt s c with hsc | hcs
    · exact hQ1 ▸ hmono ⟨one_pos, hc_gt.le⟩ ⟨one_pos.trans hs.1, hsc⟩ hs.1
    · exact hQσ ▸ hanti (Set.mem_Ici.mpr hcs.le) (Set.mem_Ici.mpr hcσ.le) hs.2

private lemma wFun_pullback_left_cross {n : ℕ} (hn : 1 < n) {r : ℝ}
    (h : (∃ σ ∈ Set.Ioo 0 1,
        (∀ s ∈ Set.Ioo 0 σ, 1 < wS n r s) ∧ wS n r σ = 1 ∧ (∀ s ∈ Set.Ioo σ 1, wS n r s < 1)) ∧
      (∀ s ∈ Set.Ioi 1, 1 < wS n r s)) :
    (∃ μ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      (∀ x ∈ Set.Ioo 0 μ, 1 < wFun n r x) ∧ wFun n r μ = 1 ∧
      (∀ x ∈ Set.Ioo μ (n : ℝ)⁻¹, wFun n r x < 1)) ∧
    (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) := by
  rcases h with ⟨⟨σ, hσ, hL, hσ1, hM⟩, hR⟩
  let μ := sInv n σ
  have hμ_oo := sInv_mem_Ioo hn hσ.1
  have hμ_inv : μ < (n : ℝ)⁻¹ := by
    simpa only [sInv_one (Nat.zero_lt_of_lt hn)] using
      sInv_strictMonoOn hn hσ.1.le zero_le_one hσ.2
  have hsμ : sMap n μ = σ := sMap_sInv hn hσ.1.le
  refine ⟨⟨μ, ⟨hμ_oo.1, hμ_inv⟩, fun x hx ↦ ?_, by rw [← wS_sMap, hsμ, hσ1], fun x hx ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · rw [← wS_sMap]
    exact hL _ ⟨sMap_pos hn ⟨hx.1, hx.2.trans hμ_oo.2⟩,
      hsμ ▸ sMap_strictMonoOn_Ioo hn ⟨hx.1, hx.2.trans hμ_oo.2⟩ hμ_oo hx.2⟩
  · rw [← wS_sMap]
    have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ :=
      ⟨hμ_oo.1.trans hx.1, hx.2.trans (inv_mem_Ioo hn).2⟩
    exact hM _ ⟨hsμ ▸ sMap_strictMonoOn_Ioo hn hμ_oo hx_oo hx.1,
      (sMap_lt_one_iff hn (Set.Ioo_subset_Ico_self hx_oo)).mpr hx.2⟩
  · rw [← wS_sMap]
    have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨(inv_mem_Ioo hn).1.trans hx.1, hx.2⟩
    exact hR _ ((sMap_gt_one_iff hn (Set.Ioo_subset_Ico_self hx_oo)).mpr hx.1)

private lemma wFun_pullback_right_gen {n : ℕ} (hn : 1 < n) {r : ℝ} (PL PM PR : ℝ → Prop)
    (h1 : ∀ s ∈ Set.Ioo 0 1, PL (wS n r s))
    (h2 : ∃ σ ∈ Set.Ioi 1,
      (∀ s ∈ Set.Ioo 1 σ, PM (wS n r s)) ∧ wS n r σ = 1 ∧ (∀ s ∈ Set.Ioi σ, PR (wS n r s))) :
    (∀ x ∈ Set.Ioo 0 (n : ℝ)⁻¹, PL (wFun n r x)) ∧
    ∃ μ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ μ, PM (wFun n r x)) ∧ wFun n r μ = 1 ∧
      (∀ x ∈ Set.Ioo μ ((n : ℝ) - 1)⁻¹, PR (wFun n r x)) := by
  rcases h2 with ⟨σ, hσ, hM, hσ1, hR⟩
  let μ := sInv n σ
  have hμ_oo := sInv_mem_Ioo hn (one_pos.trans hσ)
  have hinv_μ : (n : ℝ)⁻¹ < μ := by
    simpa only [sInv_one (Nat.zero_lt_of_lt hn)] using
      sInv_strictMonoOn hn zero_le_one (one_pos.trans hσ).le hσ
  have hsμ : sMap n μ = σ := sMap_sInv hn (one_pos.trans hσ).le
  refine ⟨fun x hx ↦ ?_, μ, ⟨hinv_μ, hμ_oo.2⟩, fun x hx ↦ ?_, by rw [← wS_sMap, hsμ, hσ1],
    fun x hx ↦ ?_⟩
  · rw [← wS_sMap]
    have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hx.1, hx.2.trans (inv_mem_Ioo hn).2⟩
    exact h1 _ ⟨sMap_pos hn hx_oo, (sMap_lt_one_iff hn (Set.Ioo_subset_Ico_self hx_oo)).mpr hx.2⟩
  · rw [← wS_sMap]
    have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ :=
      ⟨(inv_mem_Ioo hn).1.trans hx.1, hx.2.trans hμ_oo.2⟩
    exact hM _ ⟨(sMap_gt_one_iff hn (Set.Ioo_subset_Ico_self hx_oo)).mpr hx.1,
      hsμ ▸ sMap_strictMonoOn_Ioo hn hx_oo hμ_oo hx.2⟩
  · rw [← wS_sMap]
    exact hR _ (hsμ ▸ sMap_strictMonoOn_Ioo hn hμ_oo
      ⟨(inv_mem_Ioo hn).1.trans (hinv_μ.trans hx.1), hx.2⟩ hx.1)

private lemma wFun_pullback_mid {n : ℕ} (hn : 1 < n) {r : ℝ}
    (h : (∀ s ∈ Set.Ioo 0 1, wS n r s < 1) ∧ (∀ s ∈ Set.Ioi 1, 1 < wS n r s)) :
    (∀ x ∈ Set.Ioo 0 (n : ℝ)⁻¹, wFun n r x < 1) ∧
    (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) :=
  ⟨fun x hx ↦ by
    have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hx.1, hx.2.trans (inv_mem_Ioo hn).2⟩
    rw [← wS_sMap]
    exact h.1 _ ⟨sMap_pos hn hx_oo,
      (sMap_lt_one_iff hn (Set.Ioo_subset_Ico_self hx_oo)).mpr hx.2⟩,
   fun x hx ↦ by
    rw [← wS_sMap]
    exact h.2 _ ((sMap_gt_one_iff hn
      (Set.Ioo_subset_Ico_self ⟨(inv_mem_Ioo hn).1.trans hx.1, hx.2⟩)).mpr hx.1)⟩

/-- Signs and unique crossing `μ₁ ∈ (n⁻¹, (n - 1)⁻¹)` of `wFun n r` for `r < 0` (`2 < n`). -/
theorem wFun_cross_neg {n : ℕ} (hn : 2 < n) {r : ℝ} (hr : r < 0) :
    (∀ x ∈ Set.Ioo 0 (n : ℝ)⁻¹, 1 < wFun n r x) ∧
    ∃ μ₁ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ μ₁, wFun n r x < 1) ∧
      wFun n r μ₁ = 1 ∧
      (∀ x ∈ Set.Ioo μ₁ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) := by
  have hn1 : 1 < n := by omega
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn2r : (2 : ℝ) < n := Nat.cast_lt.mpr hn
  have hd : ((n : ℝ) - 2) / (2 * (n : ℝ) * r) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) hr)
  obtain ⟨h1, h2⟩ := uShape_cross_right (wS_trichotomy_neg hn1 hr)
    (continuousOn_wS n hr.ne (by linarith)) (wS_one hn_pos r)
    (hasDerivAt_wS_one hn_pos hr.ne (by linarith)) hd (tendsto_wS_atTop_of_neg hn1 hr)
  exact wFun_pullback_right_gen hn1 (1 < ·) (· < 1) (1 < ·) h1 h2

/-- Signs and unique crossing `μ₂ ∈ (0, n⁻¹)` of `wFun n r` for `0 < r < 1` (`2 < n`). -/
theorem wFun_cross_btwn {n : ℕ} (hn : 2 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∃ μ₂ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      (∀ x ∈ Set.Ioo 0 μ₂, 1 < wFun n r x) ∧
      wFun n r μ₂ = 1 ∧
      (∀ x ∈ Set.Ioo μ₂ (n : ℝ)⁻¹, wFun n r x < 1)) ∧
    (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) := by
  have hn1 : 1 < n := by omega
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn2r : (2 : ℝ) < n := Nat.cast_lt.mpr hn
  have hd : 0 < ((n : ℝ) - 2) / (2 * (n : ℝ) * r) := by positivity
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s₀, hs₀, hQs₀⟩ := (hmem.and ((tendsto_wS_zero_of_lt_one hn1
    (Or.inr ⟨hr0, hr1⟩)).eventually (eventually_gt_atTop 1))).exists
  exact wFun_pullback_left_cross hn1
    (uShape_cross_left (wS_trichotomy_lt_two hn1 hr0 (by linarith) hr1.ne)
      (continuousOn_wS n hr0.ne' hr1.ne) (wS_one hn_pos r)
      (hasDerivAt_wS_one hn_pos hr0.ne' hr1.ne) hd hs₀ hQs₀)

/-- Signs and unique crossing `μ₃ ∈ (0, n⁻¹)` of `wFun n r` for `1 < r < 2` and
`n < r / (r - 1)` (`2 < n`). -/
theorem wFun_cross_one_two {n : ℕ} (hn : 2 < n) {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (hnr : (n : ℝ) < r / (r - 1)) :
    (∃ μ₃ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      (∀ x ∈ Set.Ioo 0 μ₃, 1 < wFun n r x) ∧
      wFun n r μ₃ = 1 ∧
      (∀ x ∈ Set.Ioo μ₃ (n : ℝ)⁻¹, wFun n r x < 1)) ∧
    (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) := by
  have hn1 : 1 < n := by omega
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn2r : (2 : ℝ) < n := Nat.cast_lt.mpr hn
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hd : 0 < ((n : ℝ) - 2) / (2 * (n : ℝ) * r) := by positivity
  have hlim1 : 1 < r / ((n : ℝ) * (r - 1)) := by
    rw [one_lt_div (mul_pos (Nat.cast_pos.mpr hn_pos) (sub_pos.mpr hr1))]
    exact (lt_div_iff₀ (sub_pos.mpr hr1)).mp hnr
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s₀, hs₀, hQs₀⟩ :=
    (hmem.and ((tendsto_wS_zero_of_gt_one hn_pos hr1).eventually (Ioi_mem_nhds hlim1))).exists
  exact wFun_pullback_left_cross hn1 (uShape_cross_left (wS_trichotomy_lt_two hn1 hr0 hr2 hr1.ne')
    (continuousOn_wS n hr0.ne' hr1.ne') (wS_one hn_pos r)
    (hasDerivAt_wS_one hn_pos hr0.ne' hr1.ne') hd hs₀ hQs₀)

/-- Exact signs of `wFun n r` when `1 < r ≤ 2` with `r / (r - 1) ≤ n` or `2 ≤ r ≤ n` (`2 < n`):
`W < 1` on `(0, n⁻¹)` and `W > 1` on `(n⁻¹, (n - 1)⁻¹)`. -/
theorem wFun_sign_mid {n : ℕ} (hn : 2 < n) {r : ℝ}
    (hr : (1 < r ∧ r ≤ 2 ∧ r / (r - 1) ≤ (n : ℝ)) ∨ (2 ≤ r ∧ r ≤ (n : ℝ))) :
    (∀ x ∈ Set.Ioo 0 (n : ℝ)⁻¹, wFun n r x < 1) ∧
    (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) := by
  have hn1 : 1 < n := by omega
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn2r : (2 : ℝ) < n := Nat.cast_lt.mpr hn
  have h_two : r = 2 → (∀ s ∈ Set.Ioo 0 1, wS n r s < 1) ∧ (∀ s ∈ Set.Ioi 1, 1 < wS n r s) := by
    rintro rfl
    exact ⟨fun s hs ↦ wS_one hn_pos 2 ▸ wS_strictMonoOn_two hn hs.1.le zero_le_one hs.2,
      fun s hs ↦ wS_one hn_pos 2 ▸ wS_strictMonoOn_two hn zero_le_one (one_pos.trans hs).le hs⟩
  refine wFun_pullback_mid hn1 ?_
  rcases hr with ⟨hr1, hr2, hnr⟩ | ⟨hr2, hnr⟩
  · rcases eq_or_lt_of_le hr2 with rfl | hr2_lt
    · exact h_two rfl
    · have hr0 : 0 < r := zero_lt_one.trans hr1
      have hd : 0 < ((n : ℝ) - 2) / (2 * (n : ℝ) * r) := by positivity
      have hL : r / ((n : ℝ) * (r - 1)) ≤ 1 := by
        rw [div_le_one (mul_pos (Nat.cast_pos.mpr hn_pos) (sub_pos.mpr hr1))]
        exact (div_le_iff₀ (sub_pos.mpr hr1)).mp hnr
      exact uShape_lt_left_gt_right (wS_trichotomy_lt_two hn1 hr0 hr2_lt hr1.ne')
        (wS_one hn_pos r) (hasDerivAt_wS_one hn_pos hr0.ne' hr1.ne') hd
        (tendsto_wS_zero_of_gt_one hn_pos hr1) hL
  · rcases eq_or_lt_of_le hr2 with rfl | hr2_gt
    · exact h_two rfl
    · have hr1 : 1 < r := by linarith
      have hd : 0 < ((n : ℝ) - 2) / (2 * (n : ℝ) * r) := by positivity
      have hL : 1 ≤ r * ((n : ℝ) - 1) / ((n : ℝ) * (r - 1)) := by
        rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) (sub_pos.mpr hr1)), one_mul]
        linarith
      exact capShape_lt_left_gt_right (wS_trichotomy_gt_two hn1 hr2_gt)
        (wS_one hn_pos r) (hasDerivAt_wS_one hn_pos (by linarith) hr1.ne') hd
        (tendsto_wS_atTop_of_gt_one hn_pos hr1) hL

/-- Signs and unique crossing `μ₄ ∈ (n⁻¹, (n - 1)⁻¹)` of `wFun n r` for `2 < r` and `n < r`
(`2 < n`). -/
theorem wFun_cross_gt_two {n : ℕ} (hn : 2 < n) {r : ℝ} (hr : 2 < r) (hnr : (n : ℝ) < r) :
    (∀ x ∈ Set.Ioo 0 (n : ℝ)⁻¹, wFun n r x < 1) ∧
    ∃ μ₄ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ μ₄, 1 < wFun n r x) ∧
      wFun n r μ₄ = 1 ∧
      (∀ x ∈ Set.Ioo μ₄ ((n : ℝ) - 1)⁻¹, wFun n r x < 1) := by
  have hn1 : 1 < n := by omega
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn2r : (2 : ℝ) < n := Nat.cast_lt.mpr hn
  have hr1 : 1 < r := by linarith
  have hd : 0 < ((n : ℝ) - 2) / (2 * (n : ℝ) * r) := by positivity
  have hL : r * ((n : ℝ) - 1) / ((n : ℝ) * (r - 1)) < 1 := by
    rw [div_lt_one (mul_pos (Nat.cast_pos.mpr hn_pos) (sub_pos.mpr hr1))]
    linarith
  obtain ⟨h1, h2⟩ := capShape_cross_right (wS_trichotomy_gt_two hn1 hr)
    (continuousOn_wS n (by linarith) hr1.ne') (wS_one hn_pos r)
    (hasDerivAt_wS_one hn_pos (by linarith) hr1.ne') hd
    (tendsto_wS_atTop_of_gt_one hn_pos hr1) hL
  exact wFun_pullback_right_gen hn1 (· < 1) (1 < ·) (· < 1) h1 h2

/-! ### 5. Continuous extension and monotonicity intervals of `g' / p'` -/

/-- Continuous extension of `x ↦ deriv (gCurve n) x / deriv (pCurve n r) x` on `(0, (n - 1)⁻¹)`,
filled at `x = n⁻¹` by its limit `r / (r - 1)`. -/
noncomputable def gDerivDivPDeriv (n : ℕ) (r x : ℝ) : ℝ :=
  if x = (n : ℝ)⁻¹ then r / (r - 1) else deriv (gCurve n) x / deriv (pCurve n r) x

/-- Unfolding equation for `gDerivDivPDeriv`. -/
theorem gDerivDivPDeriv_def (n : ℕ) (r : ℝ) :
    gDerivDivPDeriv n r = fun x ↦
      if x = (n : ℝ)⁻¹ then r / (r - 1) else deriv (gCurve n) x / deriv (pCurve n r) x := by
  ext x; rw [gDerivDivPDeriv]

/-- Evaluation of `gDerivDivPDeriv` at `x = (n : ℝ)⁻¹`. -/
@[simp]
theorem gDerivDivPDeriv_inv (n : ℕ) (r : ℝ) :
    gDerivDivPDeriv n r (n : ℝ)⁻¹ = r / (r - 1) := by
  rw [gDerivDivPDeriv_def]; simp

/-- Evaluation of `gDerivDivPDeriv` away from `x = (n : ℝ)⁻¹`. -/
theorem gDerivDivPDeriv_of_ne_inv (n : ℕ) (r : ℝ) {x : ℝ} (hx : x ≠ (n : ℝ)⁻¹) :
    gDerivDivPDeriv n r x = deriv (gCurve n) x / deriv (pCurve n r) x := by
  rw [gDerivDivPDeriv_def]; simp [hx]

/-- Derivative of `gDerivDivPDeriv n r` away from `n⁻¹` on `(0, (n - 1)⁻¹)`. -/
theorem hasDerivAt_gDerivDivPDeriv {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    HasDerivAt (gDerivDivPDeriv n r)
      ((wFun n r x - 1) *
        (deriv (deriv (pCurve n r)) x * deriv (gCurve n) x / (deriv (pCurve n r) x) ^ 2)) x := by
  have hev : gDerivDivPDeriv n r =ᶠ[𝓝 x] fun t ↦ deriv (gCurve n) t / deriv (pCurve n r) t := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx_ne] with t ht
    exact gDerivDivPDeriv_of_ne_inv n r ht
  exact (hasDerivAt_gDeriv_div_pDeriv hn hr0 hr1 hx hx_ne).congr_of_eventuallyEq hev

/-- Continuity of `gDerivDivPDeriv n r` on `(0, (n - 1)⁻¹)` (`1 < n`, `r ≠ 0, 1`). -/
theorem continuousOn_gDerivDivPDeriv {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ContinuousOn (gDerivDivPDeriv n r) (Set.Ioo 0 ((n : ℝ) - 1)⁻¹) := fun x hx ↦ by
  rcases eq_or_ne x (n : ℝ)⁻¹ with rfl | hx_ne
  · have hlim : Tendsto (gDerivDivPDeriv n r) (𝓝[≠] (n : ℝ)⁻¹)
        (𝓝 (gDerivDivPDeriv n r (n : ℝ)⁻¹)) := by
      rw [gDerivDivPDeriv_inv]
      refine (tendsto_gDeriv_div_pDeriv_inv hn hr0 hr1).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact (gDerivDivPDeriv_of_ne_inv n r ht).symm
    exact (continuousAt_iff_punctured_nhds.mpr hlim).continuousWithinAt
  · exact (hasDerivAt_gDerivDivPDeriv hn hr0 hr1 hx hx_ne).continuousAt.continuousWithinAt

private lemma strictMonoOn_Ioo_of_split {f : ℝ → ℝ} {a m b : ℝ} (hm : m ∈ Set.Ioo a b)
    (hL : StrictMonoOn f (Set.Ioo a m)) (hR : StrictMonoOn f (Set.Ioo m b))
    (hc : ContinuousAt f m) : StrictMonoOn f (Set.Ioo a b) := by
  have hIoc := Real.strictMonoOn_Ioc_of_strictMonoOn_Ioo hL hc.continuousWithinAt
  have hIco := Real.strictMonoOn_Ico_of_strictMonoOn_Ioo hR hc.continuousWithinAt
  intro x hx y hy hxy
  rcases le_or_gt y m with hym | hmy
  · exact hIoc ⟨hx.1, hxy.le.trans hym⟩ ⟨hy.1, hym⟩ hxy
  · rcases le_or_gt m x with hmx | hxm
    · exact hIco ⟨hmx, hx.2⟩ ⟨hmy.le, hy.2⟩ hxy
    · exact (hIoc ⟨hx.1, hxm.le⟩ ⟨hm.1, le_rfl⟩ hxm).trans
        (hIco ⟨le_rfl, hm.2⟩ ⟨hmy.le, hy.2⟩ hmy)

private lemma strictAntiOn_Ioo_of_split {f : ℝ → ℝ} {a m b : ℝ} (hm : m ∈ Set.Ioo a b)
    (hL : StrictAntiOn f (Set.Ioo a m)) (hR : StrictAntiOn f (Set.Ioo m b))
    (hc : ContinuousAt f m) : StrictAntiOn f (Set.Ioo a b) := by
  have hM := strictMonoOn_Ioo_of_split hm (fun x hx y hy hxy ↦ neg_lt_neg (hL hx hy hxy))
    (fun x hx y hy hxy ↦ neg_lt_neg (hR hx hy hxy)) hc.neg
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (hM hx hy hxy)

private lemma gDeriv_Ioo_mono {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ ((n : ℝ) - 1)⁻¹) (hne : (n : ℝ)⁻¹ ∉ Set.Ioo a b)
    (hd : ∀ x ∈ Set.Ioo a b,
      0 < (wFun n r x - 1) * (deriv (deriv (pCurve n r)) x * deriv (gCurve n) x)) :
    StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
    ((continuousOn_gDerivDivPDeriv hn hr0 hr1).mono fun x hx ↦
      ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  have hx_ne : x ≠ (n : ℝ)⁻¹ := fun h ↦ hne (h ▸ hx)
  rw [(hasDerivAt_gDerivDivPDeriv hn hr0 hr1 hx_oo hx_ne).deriv, mul_div_assoc']
  exact div_pos (hd x hx) (sq_pos_of_ne_zero (pCurve_deriv_ne_zero hn hr0 hr1 hx_oo hx_ne))

private lemma gDeriv_Ioo_anti {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ ((n : ℝ) - 1)⁻¹) (hne : (n : ℝ)⁻¹ ∉ Set.Ioo a b)
    (hd : ∀ x ∈ Set.Ioo a b,
      (wFun n r x - 1) * (deriv (deriv (pCurve n r)) x * deriv (gCurve n) x) < 0) :
    StrictAntiOn (gDerivDivPDeriv n r) (Set.Ioo a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo a b)
    ((continuousOn_gDerivDivPDeriv hn hr0 hr1).mono fun x hx ↦
      ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  have hx_ne : x ≠ (n : ℝ)⁻¹ := fun h ↦ hne (h ▸ hx)
  rw [(hasDerivAt_gDerivDivPDeriv hn hr0 hr1 hx_oo hx_ne).deriv, mul_div_assoc']
  exact div_neg_of_neg_of_pos (hd x hx)
    (sq_pos_of_ne_zero (pCurve_deriv_ne_zero hn hr0 hr1 hx_oo hx_ne))

private lemma raw_strictMonoOn_of {n : ℕ} {r : ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hinv : (n : ℝ)⁻¹ ∉ S) (h : StrictMonoOn (gDerivDivPDeriv n r) T) :
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) S := fun x hx y hy hxy ↦ by
  have hx_ne : x ≠ (n : ℝ)⁻¹ := fun h' ↦ hinv (h' ▸ hx)
  have hy_ne : y ≠ (n : ℝ)⁻¹ := fun h' ↦ hinv (h' ▸ hy)
  dsimp only
  rw [← gDerivDivPDeriv_of_ne_inv n r hx_ne, ← gDerivDivPDeriv_of_ne_inv n r hy_ne]
  exact h (hST hx) (hST hy) hxy

private lemma raw_strictAntiOn_of {n : ℕ} {r : ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hinv : (n : ℝ)⁻¹ ∉ S) (h : StrictAntiOn (gDerivDivPDeriv n r) T) :
    StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) S := fun x hx y hy hxy ↦ by
  have hx_ne : x ≠ (n : ℝ)⁻¹ := fun h' ↦ hinv (h' ▸ hx)
  have hy_ne : y ≠ (n : ℝ)⁻¹ := fun h' ↦ hinv (h' ▸ hy)
  dsimp only
  rw [← gDerivDivPDeriv_of_ne_inv n r hx_ne, ← gDerivDivPDeriv_of_ne_inv n r hy_ne]
  exact h (hST hx) (hST hy) hxy

private lemma raw_mono_split {n : ℕ} {r a b : ℝ} (ha : a ≤ (n : ℝ)⁻¹) (hb : (n : ℝ)⁻¹ ≤ b)
    (h : StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (Set.Ioo a b \ {(n : ℝ)⁻¹}) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo a (n : ℝ)⁻¹) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ b) :=
  ⟨raw_strictMonoOn_of Set.sdiff_subset (fun h' ↦ h'.2 rfl) h,
   raw_strictMonoOn_of (Set.Ioo_subset_Ioo_right hb) (fun h' ↦ by linarith [h'.2]) h,
   raw_strictMonoOn_of (Set.Ioo_subset_Ioo_left ha) (fun h' ↦ by linarith [h'.1]) h⟩

private lemma raw_anti_split {n : ℕ} {r a b : ℝ} (ha : a ≤ (n : ℝ)⁻¹) (hb : (n : ℝ)⁻¹ ≤ b)
    (h : StrictAntiOn (gDerivDivPDeriv n r) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (Set.Ioo a b \ {(n : ℝ)⁻¹}) ∧
    StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo a (n : ℝ)⁻¹) ∧
    StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ b) :=
  ⟨raw_strictAntiOn_of Set.sdiff_subset (fun h' ↦ h'.2 rfl) h,
   raw_strictAntiOn_of (Set.Ioo_subset_Ioo_right hb) (fun h' ↦ by linarith [h'.2]) h,
   raw_strictAntiOn_of (Set.Ioo_subset_Ioo_left ha) (fun h' ↦ by linarith [h'.1]) h⟩

private lemma gDeriv_left_anti_gt {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ 1 < r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ (n : ℝ)⁻¹) (hW : ∀ x ∈ Set.Ioo a b, 1 < wFun n r x) :
    StrictAntiOn (gDerivDivPDeriv n r) (Set.Ioo a b) :=
  gDeriv_Ioo_anti hn (by rcases hr with h | h <;> linarith) (by rcases hr with h | h <;> linarith)
    ha (hb.trans (inv_mem_Ioo hn).2.le) (fun h ↦ by linarith [h.2, hb]) fun x hx ↦
      mul_neg_of_pos_of_neg (sub_pos.mpr (hW x hx))
        (mul_neg_of_neg_of_pos (deriv2_pCurve_neg hn hr
          ⟨ha.trans_lt hx.1, hx.2.trans_le (hb.trans (inv_mem_Ioo hn).2.le)⟩)
          (gCurve_deriv_pos_left hn ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩))

private lemma gDeriv_left_mono_lt {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ 1 < r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ (n : ℝ)⁻¹) (hW : ∀ x ∈ Set.Ioo a b, wFun n r x < 1) :
    StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo a b) :=
  gDeriv_Ioo_mono hn (by rcases hr with h | h <;> linarith) (by rcases hr with h | h <;> linarith)
    ha (hb.trans (inv_mem_Ioo hn).2.le) (fun h ↦ by linarith [h.2, hb]) fun x hx ↦
      mul_pos_of_neg_of_neg (sub_neg.mpr (hW x hx))
        (mul_neg_of_neg_of_pos (deriv2_pCurve_neg hn hr
          ⟨ha.trans_lt hx.1, hx.2.trans_le (hb.trans (inv_mem_Ioo hn).2.le)⟩)
          (gCurve_deriv_pos_left hn ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩))

private lemma gDeriv_right_mono_gt {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ 1 < r)
    {a b : ℝ} (ha : (n : ℝ)⁻¹ ≤ a) (hb : b ≤ ((n : ℝ) - 1)⁻¹)
    (hW : ∀ x ∈ Set.Ioo a b, 1 < wFun n r x) :
    StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo a b) :=
  gDeriv_Ioo_mono hn (by rcases hr with h | h <;> linarith) (by rcases hr with h | h <;> linarith)
    ((inv_mem_Ioo hn).1.le.trans ha) hb (fun h ↦ by linarith [h.1, ha]) fun x hx ↦
      mul_pos (sub_pos.mpr (hW x hx))
        (mul_pos_of_neg_of_neg (deriv2_pCurve_neg hn hr
          ⟨(inv_mem_Ioo hn).1.trans (ha.trans_lt hx.1), hx.2.trans_le hb⟩)
          (gCurve_deriv_neg_right hn ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩))

private lemma gDeriv_right_anti_lt {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ 1 < r)
    {a b : ℝ} (ha : (n : ℝ)⁻¹ ≤ a) (hb : b ≤ ((n : ℝ) - 1)⁻¹)
    (hW : ∀ x ∈ Set.Ioo a b, wFun n r x < 1) :
    StrictAntiOn (gDerivDivPDeriv n r) (Set.Ioo a b) :=
  gDeriv_Ioo_anti hn (by rcases hr with h | h <;> linarith) (by rcases hr with h | h <;> linarith)
    ((inv_mem_Ioo hn).1.le.trans ha) hb (fun h ↦ by linarith [h.1, ha]) fun x hx ↦
      mul_neg_of_neg_of_pos (sub_neg.mpr (hW x hx))
        (mul_pos_of_neg_of_neg (deriv2_pCurve_neg hn hr
          ⟨(inv_mem_Ioo hn).1.trans (ha.trans_lt hx.1), hx.2.trans_le hb⟩)
          (gCurve_deriv_neg_right hn ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩))

private lemma continuousAt_gDerivDivPDeriv_inv {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0)
    (hr1 : r ≠ 1) : ContinuousAt (gDerivDivPDeriv n r) (n : ℝ)⁻¹ :=
  ((continuousOn_gDerivDivPDeriv hn hr0 hr1) _ (inv_mem_Ioo hn)).continuousAt
    (isOpen_Ioo.mem_nhds (inv_mem_Ioo hn))

/-- Monotonicity intervals of `g' / p'` and `gDerivDivPDeriv` for `r < 0` (`2 < n`):
strictly decreasing on `(0, μ₁)` and strictly increasing on `(μ₁, (n - 1)⁻¹)`. -/
theorem gDeriv_div_pDeriv_mono_neg {n : ℕ} (hn : 2 < n) {r : ℝ} (hr : r < 0) :
    ∃ μ₁ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      wFun n r μ₁ = 1 ∧
      (∀ x ∈ Set.Ioo 0 (n : ℝ)⁻¹, 1 < wFun n r x) ∧
      (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ μ₁, wFun n r x < 1) ∧
      (∀ x ∈ Set.Ioo μ₁ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) ∧
      StrictAntiOn (gDerivDivPDeriv n r) (Set.Ioo 0 μ₁) ∧
      StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo μ₁ ((n : ℝ) - 1)⁻¹) ∧
      StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
        (Set.Ioo 0 μ₁ \ {(n : ℝ)⁻¹}) ∧
      StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo 0 (n : ℝ)⁻¹) ∧
      StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ μ₁) ∧
      StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
        (Set.Ioo μ₁ ((n : ℝ) - 1)⁻¹) := by
  have hn1 : 1 < n := by omega
  obtain ⟨hW_L, μ₁, hμ₁, hW_M, hW_μ, hW_R⟩ := wFun_cross_neg hn hr
  have hA := strictAntiOn_Ioo_of_split ⟨(inv_mem_Ioo hn1).1, hμ₁.1⟩
    (gDeriv_left_anti_gt hn1 (Or.inl hr) le_rfl le_rfl hW_L)
    (gDeriv_right_anti_lt hn1 (Or.inl hr) le_rfl hμ₁.2.le hW_M)
    (continuousAt_gDerivDivPDeriv_inv hn1 hr.ne (by linarith))
  have hM := gDeriv_right_mono_gt hn1 (Or.inl hr) hμ₁.1.le le_rfl hW_R
  obtain ⟨hR1, hR2, hR3⟩ := raw_anti_split (inv_mem_Ioo hn1).1.le hμ₁.1.le hA
  exact ⟨μ₁, hμ₁, hW_μ, hW_L, hW_M, hW_R, hA, hM, hR1, hR2, hR3,
    raw_strictMonoOn_of Subset.rfl (fun h ↦ by linarith [hμ₁.1, h.1]) hM⟩

/-- Monotonicity intervals of `g' / p'` and `gDerivDivPDeriv` for `0 < r < 1` (`2 < n`):
strictly increasing on `(0, μ₂)` and strictly decreasing on `(μ₂, (n - 1)⁻¹)`. -/
theorem gDeriv_div_pDeriv_mono_btwn {n : ℕ} (hn : 2 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ μ₂ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      wFun n r μ₂ = 1 ∧
      (∀ x ∈ Set.Ioo 0 μ₂, 1 < wFun n r x) ∧
      (∀ x ∈ Set.Ioo μ₂ (n : ℝ)⁻¹, wFun n r x < 1) ∧
      (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) ∧
      StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo 0 μ₂) ∧
      StrictAntiOn (gDerivDivPDeriv n r) (Set.Ioo μ₂ ((n : ℝ) - 1)⁻¹) ∧
      StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo 0 μ₂) ∧
      StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
        (Set.Ioo μ₂ ((n : ℝ) - 1)⁻¹ \ {(n : ℝ)⁻¹}) ∧
      StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo μ₂ (n : ℝ)⁻¹) ∧
      StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
        (Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) := by
  have hn1 : 1 < n := by omega
  obtain ⟨⟨μ₂, hμ₂, hW_L, hW_μ, hW_M⟩, hW_R⟩ := wFun_cross_btwn hn hr0 hr1
  have hM := gDeriv_Ioo_mono hn1 hr0.ne' hr1.ne le_rfl (hμ₂.2.le.trans (inv_mem_Ioo hn1).2.le)
    (fun h ↦ by linarith [h.2, hμ₂.2]) fun x hx ↦
      mul_pos (sub_pos.mpr (hW_L x hx)) (mul_pos (deriv2_pCurve_pos hn1 hr0 hr1
        ⟨hx.1, (hx.2.trans hμ₂.2).trans (inv_mem_Ioo hn1).2⟩)
        (gCurve_deriv_pos_left hn1 ⟨hx.1, hx.2.trans hμ₂.2⟩))
  have hA := strictAntiOn_Ioo_of_split ⟨hμ₂.2, (inv_mem_Ioo hn1).2⟩
    (gDeriv_Ioo_anti hn1 hr0.ne' hr1.ne hμ₂.1.le (inv_mem_Ioo hn1).2.le
      (fun h ↦ by linarith [h.2]) fun x hx ↦
        mul_neg_of_neg_of_pos (sub_neg.mpr (hW_M x hx)) (mul_pos (deriv2_pCurve_pos hn1 hr0 hr1
          ⟨hμ₂.1.trans hx.1, hx.2.trans (inv_mem_Ioo hn1).2⟩)
          (gCurve_deriv_pos_left hn1 ⟨hμ₂.1.trans hx.1, hx.2⟩)))
    (gDeriv_Ioo_anti hn1 hr0.ne' hr1.ne (inv_mem_Ioo hn1).1.le le_rfl
      (fun h ↦ by linarith [h.1]) fun x hx ↦
        mul_neg_of_pos_of_neg (sub_pos.mpr (hW_R x hx)) (mul_neg_of_pos_of_neg
          (deriv2_pCurve_pos hn1 hr0 hr1 ⟨(inv_mem_Ioo hn1).1.trans hx.1, hx.2⟩)
          (gCurve_deriv_neg_right hn1 hx)))
    (continuousAt_gDerivDivPDeriv_inv hn1 hr0.ne' hr1.ne)
  obtain ⟨hR1, hR2, hR3⟩ := raw_anti_split hμ₂.2.le (inv_mem_Ioo hn1).2.le hA
  exact ⟨μ₂, hμ₂, hW_μ, hW_L, hW_M, hW_R, hM, hA,
    raw_strictMonoOn_of Subset.rfl (fun h ↦ by linarith [h.2, hμ₂.2]) hM, hR1, hR2, hR3⟩

/-- Monotonicity intervals of `g' / p'` and `gDerivDivPDeriv` for `1 < r < 2` and
`n < r / (r - 1)` (`2 < n`): strictly decreasing on `(0, μ₃)` and strictly increasing on
`(μ₃, (n - 1)⁻¹)`. -/
theorem gDeriv_div_pDeriv_mono_one_two_lt {n : ℕ} (hn : 2 < n) {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (hnr : (n : ℝ) < r / (r - 1)) :
    ∃ μ₃ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      wFun n r μ₃ = 1 ∧
      (∀ x ∈ Set.Ioo 0 μ₃, 1 < wFun n r x) ∧
      (∀ x ∈ Set.Ioo μ₃ (n : ℝ)⁻¹, wFun n r x < 1) ∧
      (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹, 1 < wFun n r x) ∧
      StrictAntiOn (gDerivDivPDeriv n r) (Set.Ioo 0 μ₃) ∧
      StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo μ₃ ((n : ℝ) - 1)⁻¹) ∧
      StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo 0 μ₃) ∧
      StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
        (Set.Ioo μ₃ ((n : ℝ) - 1)⁻¹ \ {(n : ℝ)⁻¹}) ∧
      StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo μ₃ (n : ℝ)⁻¹) ∧
      StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
        (Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) := by
  have hn1 : 1 < n := by omega
  obtain ⟨⟨μ₃, hμ₃, hW_L, hW_μ, hW_M⟩, hW_R⟩ := wFun_cross_one_two hn hr1 hr2 hnr
  have hA := gDeriv_left_anti_gt hn1 (Or.inr hr1) le_rfl hμ₃.2.le hW_L
  have hM := strictMonoOn_Ioo_of_split ⟨hμ₃.2, (inv_mem_Ioo hn1).2⟩
    (gDeriv_left_mono_lt hn1 (Or.inr hr1) hμ₃.1.le le_rfl hW_M)
    (gDeriv_right_mono_gt hn1 (Or.inr hr1) le_rfl le_rfl hW_R)
    (continuousAt_gDerivDivPDeriv_inv hn1 (by linarith) hr1.ne')
  obtain ⟨hR1, hR2, hR3⟩ := raw_mono_split hμ₃.2.le (inv_mem_Ioo hn1).2.le hM
  exact ⟨μ₃, hμ₃, hW_μ, hW_L, hW_M, hW_R, hA, hM,
    raw_strictAntiOn_of Subset.rfl (fun h ↦ by linarith [h.2, hμ₃.2]) hA, hR1, hR2, hR3⟩

/-- Unified monotonicity of `g' / p'` and `gDerivDivPDeriv` when `1 < r ≤ 2` with
`r / (r - 1) ≤ n` or `2 ≤ r ≤ n` (`2 < n`): strictly increasing on `(0, (n - 1)⁻¹)`. -/
theorem gDeriv_div_pDeriv_mono_mid {n : ℕ} (hn : 2 < n) {r : ℝ}
    (hr : (1 < r ∧ r ≤ 2 ∧ r / (r - 1) ≤ (n : ℝ)) ∨ (2 ≤ r ∧ r ≤ (n : ℝ))) :
    StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo 0 ((n : ℝ) - 1)⁻¹) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (Set.Ioo 0 ((n : ℝ) - 1)⁻¹ \ {(n : ℝ)⁻¹}) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo 0 (n : ℝ)⁻¹) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) := by
  have hn1 : 1 < n := by omega
  have hr1 : 1 < r := by rcases hr with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  obtain ⟨hW_L, hW_R⟩ := wFun_sign_mid hn hr
  have hM := strictMonoOn_Ioo_of_split (inv_mem_Ioo hn1)
    (gDeriv_left_mono_lt hn1 (Or.inr hr1) le_rfl le_rfl hW_L)
    (gDeriv_right_mono_gt hn1 (Or.inr hr1) le_rfl le_rfl hW_R)
    (continuousAt_gDerivDivPDeriv_inv hn1 (by linarith) hr1.ne')
  obtain ⟨hR1, hR2, hR3⟩ := raw_mono_split (inv_mem_Ioo hn1).1.le (inv_mem_Ioo hn1).2.le hM
  exact ⟨hM, hR1, hR2, hR3⟩

/-- Monotonicity intervals of `g' / p'` and `gDerivDivPDeriv` for `1 < r ≤ 2` and
`r / (r - 1) ≤ n` (`2 < n`): strictly increasing on `(0, (n - 1)⁻¹)`. -/
theorem gDeriv_div_pDeriv_mono_one_two_ge {n : ℕ} (hn : 2 < n) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hnr : r / (r - 1) ≤ (n : ℝ)) :
    StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo 0 ((n : ℝ) - 1)⁻¹) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (Set.Ioo 0 ((n : ℝ) - 1)⁻¹ \ {(n : ℝ)⁻¹}) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo 0 (n : ℝ)⁻¹) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) :=
  gDeriv_div_pDeriv_mono_mid hn (Or.inl ⟨hr1, hr2, hnr⟩)

/-- Monotonicity intervals of `g' / p'` and `gDerivDivPDeriv` for `2 ≤ r ≤ n` (`2 < n`):
strictly increasing on `(0, (n - 1)⁻¹)`. -/
theorem gDeriv_div_pDeriv_mono_two_le {n : ℕ} (hn : 2 < n) {r : ℝ} (hr : 2 ≤ r)
    (hnr : r ≤ (n : ℝ)) :
    StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo 0 ((n : ℝ) - 1)⁻¹) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (Set.Ioo 0 ((n : ℝ) - 1)⁻¹ \ {(n : ℝ)⁻¹}) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo 0 (n : ℝ)⁻¹) ∧
    StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
      (Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) :=
  gDeriv_div_pDeriv_mono_mid hn (Or.inr ⟨hr, hnr⟩)

/-- Monotonicity intervals of `g' / p'` and `gDerivDivPDeriv` for `2 < r` and `n < r` (`2 < n`):
strictly increasing on `(0, μ₄)` and strictly decreasing on `(μ₄, (n - 1)⁻¹)`. -/
theorem gDeriv_div_pDeriv_mono_gt_two {n : ℕ} (hn : 2 < n) {r : ℝ} (hr : 2 < r)
    (hnr : (n : ℝ) < r) :
    ∃ μ₄ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      wFun n r μ₄ = 1 ∧
      (∀ x ∈ Set.Ioo 0 (n : ℝ)⁻¹, wFun n r x < 1) ∧
      (∀ x ∈ Set.Ioo (n : ℝ)⁻¹ μ₄, 1 < wFun n r x) ∧
      (∀ x ∈ Set.Ioo μ₄ ((n : ℝ) - 1)⁻¹, wFun n r x < 1) ∧
      StrictMonoOn (gDerivDivPDeriv n r) (Set.Ioo 0 μ₄) ∧
      StrictAntiOn (gDerivDivPDeriv n r) (Set.Ioo μ₄ ((n : ℝ) - 1)⁻¹) ∧
      StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
        (Set.Ioo 0 μ₄ \ {(n : ℝ)⁻¹}) ∧
      StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo 0 (n : ℝ)⁻¹) ∧
      StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ μ₄) ∧
      StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x)
        (Set.Ioo μ₄ ((n : ℝ) - 1)⁻¹) := by
  have hn1 : 1 < n := by omega
  have hr1 : 1 < r := by linarith
  obtain ⟨hW_L, μ₄, hμ₄, hW_M, hW_μ, hW_R⟩ := wFun_cross_gt_two hn hr hnr
  have hM := strictMonoOn_Ioo_of_split ⟨(inv_mem_Ioo hn1).1, hμ₄.1⟩
    (gDeriv_left_mono_lt hn1 (Or.inr hr1) le_rfl le_rfl hW_L)
    (gDeriv_right_mono_gt hn1 (Or.inr hr1) le_rfl hμ₄.2.le hW_M)
    (continuousAt_gDerivDivPDeriv_inv hn1 (by linarith) hr1.ne')
  have hA := gDeriv_right_anti_lt hn1 (Or.inr hr1) hμ₄.1.le le_rfl hW_R
  obtain ⟨hR1, hR2, hR3⟩ := raw_mono_split (inv_mem_Ioo hn1).1.le hμ₄.1.le hM
  exact ⟨μ₄, hμ₄, hW_μ, hW_L, hW_M, hW_R, hM, hA, hR1, hR2, hR3,
    raw_strictAntiOn_of Subset.rfl (fun h ↦ by linarith [hμ₄.1, h.1]) hA⟩

end Papers.arxiv_2405_11947
