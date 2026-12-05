module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Modular Transformation and Major/Minor Arc Bounds for `ξ(q) = (-q; q²)∞`

This module formalizes the exact modular transformation law and the major-arc and minor-arc
asymptotic estimates for the distinct-odd-part generating function
$\xi(q) = (-q; q^2)_\infty = \prod_{k=0}^\infty (1 + q^{2k+1})$ at $q = e^{-z}$ with
$\mathrm{Re}(z) > 0$.

Working directly with `TauCeti.qPochhammerInf` and Mathlib's `ModularForm.eta`, we express
$(-q; q^2)_\infty$ as $(q^2; q^2)_\infty^2 / ((q; q)_\infty (q^4; q^4)_\infty)$ and as an eta
quotient at $\tau = i z / (2\pi)$, deduce the modular transformation under $z \mapsto \pi^2 / z$,
and prove both quantitative major-arc estimates and all-sector minor-arc exponential decay bounds
for Wright's circle method.

## Main declarations

* `Papers.arxiv_2406_18480.xiPsi`, `xiPsi_def`, `xiPsi_ne_zero`: the major-arc leading factor
  $\Psi(z) = \exp(\pi^2 / (24 z) - z / 24)$ and its nonvanishing.
* `Papers.arxiv_2406_18480.qPochhammerInf_neg_sq_eq_ratio`:
  $(-q; q^2)_\infty = (q^2; q^2)_\infty^2 / ((q; q)_\infty (q^4; q^4)_\infty)$ for
  $\lVert q \rVert < 1$.
* `Papers.arxiv_2406_18480.xi_eq_eta_quotient`: eta-quotient representation of
  $(-e^{-z}; e^{-2z})_\infty$ at $\tau = i z / (2\pi)$ for $\mathrm{Re}(z) > 0$.
* `Papers.arxiv_2406_18480.xi_modular_transformation`: exact modular transformation
  $(-e^{-z}; e^{-2z})_\infty = \Psi(z) (-e^{-\pi^2/z}; e^{-2\pi^2/z})_\infty$ for
  $\mathrm{Re}(z) > 0$.
* `Papers.arxiv_2406_18480.xi_major_arc_bound`: quantitative major-arc bound
  $\lVert (-e^{-z}; e^{-2z})_\infty - \Psi(z) \rVert < 214 \lVert \Psi(z) e^{-\pi^2/z} \rVert$
  for $\Delta > 0$, $0 < \mathrm{Re}(z) < 2\pi^2 / (1 + \Delta^2)$,
  $\lvert \mathrm{Im}(z) \rvert \le \Delta \mathrm{Re}(z)$.
* `Papers.arxiv_2406_18480.xi_major_arc_isBigO`: all-orders sectorial estimate
  $\Psi(z)^{-1} (-e^{-z}; e^{-2z})_\infty - 1 = O(\lVert z \rVert^R)$ as $z \to 0$ in the sector
  $\{z \mid 0 < \mathrm{Re}(z) \wedge \lvert \mathrm{Im}(z) \rvert \le \Delta \mathrm{Re}(z)\}$.
* `Papers.arxiv_2406_18480.xi_minor_arc_bound`: minor-arc decay bound
  $\lVert (-e^{-z}; e^{-2z})_\infty \rVert \le
  \lVert (-e^{-\mathrm{Re}(z)}; e^{-2\mathrm{Re}(z)})_\infty \rVert
  e^{-\varepsilon / \mathrm{Re}(z)}$ with explicit $\varepsilon(\Delta) > 0$ for all $\Delta > 0$,
  $\mathrm{Re}(z) > 0$, and $\Delta \mathrm{Re}(z) \le \lvert \mathrm{Im}(z) \rvert \le \pi$.
* `Papers.arxiv_2406_18480.xi_minor_arc_exp_bound`: circle-method minor-arc exponential bound
  $\lVert (-e^{-(y + i t)}; e^{-2(y + i t)})_\infty \rVert \le
  C \exp((\pi^2 / 24 - \varepsilon) / y)$
  for $y \to 0^+$ and $\Delta y \le \lvert t \rvert \le \pi$.

## Source correspondence

* `\label{modular}` (Section 4.4, repaired):
  `Papers.arxiv_2406_18480.qPochhammerInf_neg_sq_eq_ratio`,
  `Papers.arxiv_2406_18480.xi_eq_eta_quotient`,
  `Papers.arxiv_2406_18480.xi_modular_transformation`.
* `\label{xiH2}` (Section 4.4, repaired): `Papers.arxiv_2406_18480.xiPsi`,
  `Papers.arxiv_2406_18480.xi_major_arc_bound`, `Papers.arxiv_2406_18480.xi_major_arc_isBigO`.
* `\label{xiH4}` (Section 4.4, repaired): `Papers.arxiv_2406_18480.xi_minor_arc_bound`,
  `Papers.arxiv_2406_18480.xi_minor_arc_exp_bound`.

## Formalization Notes

Three discrepancies in Section 4.4 (`main.tex`, lines 720–775)
are repaired here (companion disproofs are isolated in `ErrataBeta.lean`):
1. `\label{modular}` writes the inverted partition-function ratio
   $\mathcal{P}(q^2)^2 / (\mathcal{P}(q) \mathcal{P}(q^4)) = (-q; q^2)_\infty^{-1}$ and the
   exponent $\pi^2 / (24 z) + z / 12$; the exact identity uses
   $(q^2; q^2)_\infty^2 / ((q; q)_\infty (q^4; q^4)_\infty)$ and $\pi^2 / (24 z) - z / 24$.
2. `\label{xiH2}` inherits $+ z / 12$ in $\Psi(z)$ and restricts to $\Delta > 0.62$; with the
   corrected $\Psi(z) = \exp(\pi^2 / (24 z) - z / 24)$, the inequality holds for every $\Delta > 0$.
3. `\label{xiH4}` flips the sign of $\varepsilon$, fails at $\Delta = 0$, and claims
   $\varepsilon \to (\pi^2 / 24)(1 - 1 / \delta^2)$, which fails for $\Delta > \sqrt{3}$ (along
   $z = x + i \pi / 2$, $\lvert \xi(e^{-z}) \rvert / \xi(e^{-x}) \sim \exp(-\pi^2 / (32 x))$).
   The repaired bound holds for every $\Delta > 0$ with $C = 1$ and explicit
   $\varepsilon(\Delta) > 0$.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2406_18480

/-! ### Leading exponential factor and product identities -/

/-- The repaired major-arc leading factor $\Psi(z) = \exp(\pi^2 / (24 z) - z / 24)$ in the
modular transformation of $\xi(e^{-z}) = (-e^{-z}; e^{-2z})_\infty$. -/
noncomputable def xiPsi (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi ^ 2 : ℂ) / (24 * z) - z / 24)

/-- Defining exponential formula for `xiPsi`. -/
theorem xiPsi_def (z : ℂ) :
    xiPsi z = Complex.exp ((Real.pi ^ 2 : ℂ) / (24 * z) - z / 24) :=
  rfl

/-- `xiPsi z` never vanishes. -/
@[simp]
theorem xiPsi_ne_zero (z : ℂ) : xiPsi z ≠ 0 :=
  Complex.exp_ne_zero _

private theorem qPochhammerInf_self_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def]
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1 + 1) := by
    simpa only [pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1)) hm]
  simp [pow_succ]

private theorem qPochhammerInf_neg_sq_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) = ∏' n : ℕ, (1 + q ^ (2 * n + 1)) := by
  rw [TauCeti.qPochhammerInf_def]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hm : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * (n + 1) + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq2 (-q)).congr fun n ↦ by
      rw [← pow_mul, mul_neg, sub_neg_eq_add, ← pow_succ]
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + q ^ (2 * n + 1)) hm]
  refine congrArg₂ (· * ·) (by ring) (tprod_congr fun n ↦ ?_)
  rw [← pow_mul, mul_neg, sub_neg_eq_add, ← pow_succ]

/-- Euler-product ratio identity for the distinct-odd-part generating function: for
`‖q‖ < 1`, `(-q; q²)∞ = (q²; q²)∞² / ((q; q)∞ (q⁴; q⁴)∞)`. -/
theorem qPochhammerInf_neg_sq_eq_ratio {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [qPochhammerInf_neg_sq_eq_tprod hq, qPochhammerInf_self_eq_tprod hq,
    qPochhammerInf_self_eq_tprod hq2, qPochhammerInf_self_eq_tprod hq4,
    eq_div_iff (mul_ne_zero (TauCeti.tprod_one_sub_pow_ne_zero hq)
      (TauCeti.tprod_one_sub_pow_ne_zero hq4))]
  have h1 := TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq
  have h2 := TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq2
  have h3 := TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
  calc
    (∏' n : ℕ, (1 + q ^ (2 * n + 1))) *
        ((∏' n : ℕ, (1 - q ^ (n + 1))) * ∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1)))
      = ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 + q ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) * ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by
            rw [h1]; ring
    _ = ((∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) * ∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) *
          ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by rw [h3]
    _ = (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 := by rw [← h2]; ring

/-! ### Dedekind eta quotient and modular transformation -/

private theorem norm_exp_neg_lt_one {z : ℂ} (hz : 0 < z.re) : ‖Complex.exp (-z)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)

private theorem eta_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : ModularForm.eta τ ≠ 0 := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  refine mul_ne_zero (Complex.exp_ne_zero _) (TauCeti.tprod_one_sub_pow_ne_zero ?_)
  rw [Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * τ).re = -(2 * Real.pi * τ.im) by
    simp [Complex.mul_re, Complex.mul_im]]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

private theorem im_I_mul_div_two_pi {z : ℂ} (hz : 0 < z.re) :
    0 < (Complex.I * z / (2 * Real.pi)).im := by
  rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_im, Complex.I_mul_im]
  exact _root_.div_pos hz (by linarith [Real.pi_pos])

/-- Eta-quotient representation of `(-e^{-z}; e^{-2z})∞` for `0 < z.re`, with
`τ = i z / (2 π)`:
`(-e^{-z}; e^{-2z})∞ = e^{-z / 24} * η(2 τ)² / (η(τ) η(4 τ))`. -/
theorem xi_eq_eta_quotient {z : ℂ} (hz : 0 < z.re) :
    TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) =
      Complex.exp (-z / 24) *
        (ModularForm.eta (2 * (Complex.I * z / (2 * Real.pi))) ^ 2 /
          (ModularForm.eta (Complex.I * z / (2 * Real.pi)) *
            ModularForm.eta (4 * (Complex.I * z / (2 * Real.pi))))) := by
  set τ : ℂ := Complex.I * z / (2 * Real.pi)
  set q : ℂ := Complex.exp (-z)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : ‖q‖ < 1 := norm_exp_neg_lt_one hz
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have harg1 : 2 * (Real.pi : ℂ) * Complex.I * τ = -z := by
    dsimp only [τ]; field_simp [hpi]; rw [Complex.I_sq]; ring
  have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (2 * τ) = -(2 * z) := by linear_combination 2 * harg1
  have harg4 : 2 * (Real.pi : ℂ) * Complex.I * (4 * τ) = -(4 * z) := by linear_combination 4 * harg1
  have hexp2 : Complex.exp (-(2 * z)) = q ^ 2 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp4 : Complex.exp (-(4 * z)) = q ^ 4 := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hesq : Complex.exp (-(2 * z) / 24) ^ 2 = Complex.exp (-(4 * z) / 24) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod τ, TauCeti.ModularForm.eta_eq_exp_mul_tprod (2 * τ),
    TauCeti.ModularForm.eta_eq_exp_mul_tprod (4 * τ), harg1, harg2, harg4, hexp2, hexp4,
    ← qPochhammerInf_self_eq_tprod hq, ← qPochhammerInf_self_eq_tprod hq2,
    ← qPochhammerInf_self_eq_tprod hq4, qPochhammerInf_neg_sq_eq_ratio hq, mul_pow, hesq]
  have hp1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hp4 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  field_simp [Complex.exp_ne_zero, hp1, hp4]

/-- Exact modular transformation law for `(-e^{-z}; e^{-2z})∞` (repaired equation `(modular)`):
for `0 < z.re`,
`(-e^{-z}; e^{-2z})∞ = exp(π² / (24 z) - z / 24) * (-e^{-π²/z}; e^{-2π²/z})∞`. -/
theorem xi_modular_transformation {z : ℂ} (hz : 0 < z.re) :
    TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) =
      xiPsi z *
        TauCeti.qPochhammerInf
          (-Complex.exp (-(Real.pi ^ 2 : ℂ) / z))
          (Complex.exp (-(Real.pi ^ 2 : ℂ) / z) ^ 2) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set z' : ℂ := (Real.pi ^ 2 : ℂ) / z
  have hz' : 0 < z'.re := by
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    rw [show z'.re = Real.pi ^ 2 * z.re / Complex.normSq z by
      dsimp only [z']
      rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re,
        show ((Real.pi ^ 2 : ℂ)).re = Real.pi ^ 2 by norm_cast,
        show ((Real.pi ^ 2 : ℂ)).im = 0 by norm_cast, zero_mul, sub_zero, mul_div_assoc]]
    positivity
  set τ : ℂ := Complex.I * z / (2 * Real.pi)
  set τ' : ℂ := Complex.I * z' / (2 * Real.pi)
  have hτ : 0 < τ.im := im_I_mul_div_two_pi hz
  have hτ' : 0 < τ'.im := im_I_mul_div_two_pi hz'
  have hτ_ne : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hrel1 : τ' = -1 / ((4 : ℝ) * τ) := by
    dsimp only [τ', τ, z']; push_cast; field_simp [hpi, hz0]; rw [Complex.I_sq]; norm_num
  have hrel2 : 2 * τ' = -1 / ((2 : ℝ) * τ) := by rw [hrel1]; push_cast; field_simp [hτ_ne]; ring
  have hrel4 : 4 * τ' = -1 / τ := by rw [hrel1]; push_cast; field_simp [hτ_ne]
  have hc2 := TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul (c := 2) (by norm_num) hτ
  have hc4 := TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul (c := 4) (by norm_num) hτ
  rw [← hrel2, ← hrel4] at hc2
  rw [← hrel1, ← hrel4] at hc4
  have hc2' : ModularForm.eta (2 * τ') * ModularForm.eta τ =
      (Real.sqrt 2 : ℂ) * ModularForm.eta (2 * τ) * ModularForm.eta (4 * τ') := by
    simpa only [Complex.ofReal_ofNat] using hc2
  have hc4' : ModularForm.eta τ' * ModularForm.eta τ =
      2 * ModularForm.eta (4 * τ) * ModularForm.eta (4 * τ') := by
    have hsqrt4 : (Real.sqrt 4 : ℂ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_cast
    simpa only [Complex.ofReal_ofNat, hsqrt4] using hc4
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_cast
  have hητ := eta_ne_zero_of_im_pos hτ
  have h4τ : 0 < (4 * τ).im := by simp [hτ]
  have h4τ' : 0 < (4 * τ').im := by simp [hτ']
  have heta_eq :
      ModularForm.eta (2 * τ) ^ 2 / (ModularForm.eta τ * ModularForm.eta (4 * τ)) =
        ModularForm.eta (2 * τ') ^ 2 / (ModularForm.eta τ' * ModularForm.eta (4 * τ')) := by
    rw [div_eq_div_iff (mul_ne_zero hητ (eta_ne_zero_of_im_pos h4τ))
      (mul_ne_zero (eta_ne_zero_of_im_pos hτ') (eta_ne_zero_of_im_pos h4τ'))]
    have hcross :
        ModularForm.eta (2 * τ') ^ 2 * ModularForm.eta τ ^ 2 =
          2 * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (4 * τ') ^ 2 := by
      have h := congrArg (· ^ 2) hc2'
      rw [mul_pow, mul_pow, mul_pow, hsq2] at h
      linear_combination h
    refine mul_right_cancel₀ hητ ?_
    linear_combination ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (4 * τ') * hc4' -
      ModularForm.eta (4 * τ) * hcross
  have hlhs : TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) =
      Complex.exp (-z / 24) *
        (ModularForm.eta (2 * τ) ^ 2 / (ModularForm.eta τ * ModularForm.eta (4 * τ))) :=
    xi_eq_eta_quotient hz
  have hrhs : TauCeti.qPochhammerInf (-Complex.exp (-z')) (Complex.exp (-z') ^ 2) =
      Complex.exp (-z' / 24) *
        (ModularForm.eta (2 * τ') ^ 2 / (ModularForm.eta τ' * ModularForm.eta (4 * τ'))) :=
    xi_eq_eta_quotient hz'
  have hquot' :
      ModularForm.eta (2 * τ') ^ 2 / (ModularForm.eta τ' * ModularForm.eta (4 * τ')) =
        Complex.exp (z' / 24) *
          TauCeti.qPochhammerInf (-Complex.exp (-z')) (Complex.exp (-z') ^ 2) := by
    rw [hrhs, ← mul_assoc, ← Complex.exp_add, show z' / 24 + -z' / 24 = 0 by ring,
      Complex.exp_zero, one_mul]
  rw [hlhs, heta_eq, hquot', ← mul_assoc, ← Complex.exp_add, xiPsi_def,
    show -z / 24 + z' / 24 = (Real.pi ^ 2 : ℂ) / (24 * z) - z / 24 by dsimp only [z']; ring,
    show -z' = -(Real.pi ^ 2 : ℂ) / z by dsimp only [z']; ring]

/-! ### Major-arc quantitative bound and sectorial `IsBigO` -/

private theorem inv_re_ge_of_sector {Δ : ℝ} (hΔ : 0 < Δ) {z : ℂ} (hre : 0 < z.re)
    (hsector : |z.im| ≤ Δ * z.re) :
    1 / ((1 + Δ ^ 2) * z.re) ≤ (z⁻¹).re := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hre
  have him_sq : z.im ^ 2 ≤ (Δ * z.re) ^ 2 := by
    rw [← sq_abs z.im]
    exact (sq_le_sq₀ (abs_nonneg z.im) (mul_nonneg hΔ.le hre.le)).mpr hsector
  have hns_le : Complex.normSq z ≤ (1 + Δ ^ 2) * z.re ^ 2 := by
    rw [Complex.normSq_apply, ← sq, ← sq]; nlinarith
  rw [Complex.inv_re]
  calc
    1 / ((1 + Δ ^ 2) * z.re) = z.re / ((1 + Δ ^ 2) * z.re ^ 2) := by field_simp [hre.ne']
    _ ≤ z.re / Complex.normSq z :=
      div_le_div_of_nonneg_left hre.le (Complex.normSq_pos.mpr hz0) hns_le

private theorem norm_exp_neg_pi_sq_div_le {Δ : ℝ} (hΔ : 0 < Δ) {z : ℂ} (hre : 0 < z.re)
    (hsector : |z.im| ≤ Δ * z.re) :
    ‖Complex.exp (-(Real.pi ^ 2 : ℂ) / z)‖ ≤
      Real.exp (-Real.pi ^ 2 / ((1 + Δ ^ 2) * z.re)) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [show (-(Real.pi ^ 2 : ℂ) / z).re = -Real.pi ^ 2 * (z⁻¹).re by
    rw [div_eq_mul_inv, Complex.mul_re,
      show (-(Real.pi ^ 2 : ℂ)).re = -Real.pi ^ 2 by norm_cast,
      show (-(Real.pi ^ 2 : ℂ)).im = 0 by norm_cast, zero_mul, sub_zero]]
  have hmul := mul_le_mul_of_nonneg_left (inv_re_ge_of_sector hΔ hre hsector) (sq_nonneg Real.pi)
  linarith [show Real.pi ^ 2 * (1 / ((1 + Δ ^ 2) * z.re)) = Real.pi ^ 2 / ((1 + Δ ^ 2) * z.re) by
    ring, show -Real.pi ^ 2 / ((1 + Δ ^ 2) * z.re) = -(Real.pi ^ 2 / ((1 + Δ ^ 2) * z.re)) by ring]

/-- Quantitative major-arc approximation for `(-e^{-z}; e^{-2z})∞` (repaired Proposition `xiH2`):
for every `Δ > 0` and every `z` in the truncated Stolz sector `0 < z.re < 2 π² / (1 + Δ²)` with
`|z.im| ≤ Δ * z.re`,
`‖(-e^{-z}; e^{-2z})∞ - xiPsi z‖ < 214 * ‖xiPsi z * e^{-π² / z}‖`. -/
theorem xi_major_arc_bound {Δ : ℝ} (hΔ : 0 < Δ) {z : ℂ} (hre : 0 < z.re)
    (hx : z.re < 2 * Real.pi ^ 2 / (1 + Δ ^ 2)) (hsector : |z.im| ≤ Δ * z.re) :
    ‖TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) - xiPsi z‖ <
      214 * ‖xiPsi z * Complex.exp (-(Real.pi ^ 2 : ℂ) / z)‖ := by
  set ω : ℂ := Complex.exp (-(Real.pi ^ 2 : ℂ) / z)
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hmul_lt : (1 + Δ ^ 2) * z.re < 2 * Real.pi ^ 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + Δ ^ 2)).mp hx; linarith
  have hhalf_lt : (1 / 2 : ℝ) < Real.pi ^ 2 / ((1 + Δ ^ 2) * z.re) := by
    rw [div_lt_div_iff₀ two_pos (by positivity)]; linarith
  have hω_lt_exp : ‖ω‖ < Real.exp (-1 / 2) :=
    (norm_exp_neg_pi_sq_div_le hΔ hre hsector).trans_lt <| Real.exp_lt_exp.mpr <| by
      linarith [show -Real.pi ^ 2 / ((1 + Δ ^ 2) * z.re) =
        -(Real.pi ^ 2 / ((1 + Δ ^ 2) * z.re)) by ring]
  have hexp_le : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2))
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    linarith [show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
  have hω_lt : ‖ω‖ < 2 / 3 := hω_lt_exp.trans_le hexp_le
  have hω_lt_one : ‖ω‖ < 1 := hω_lt.trans (by norm_num)
  have hcongr : (fun n : ℕ ↦ ‖ω ^ (2 * n + 1)‖) = fun n : ℕ ↦ ‖ω‖ * (‖ω‖ ^ 2) ^ n := by
    funext n; rw [norm_pow, pow_add, pow_mul, pow_one, mul_comm]
  have hsum : Summable fun n : ℕ ↦ ‖ω ^ (2 * n + 1)‖ := by
    rw [hcongr]
    exact (summable_geometric_of_lt_one (sq_nonneg _)
      (pow_lt_one₀ (norm_nonneg ω) hω_lt_one two_ne_zero)).mul_left ‖ω‖
  set t : ℝ := ‖ω‖ / (1 - ‖ω‖ ^ 2)
  have htsum : ∑' n : ℕ, ‖ω ^ (2 * n + 1)‖ = t := by
    rw [hcongr, tsum_mul_left,
      tsum_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ (norm_nonneg ω) hω_lt_one two_ne_zero),
      ← div_eq_mul_inv]
  have hprod_err : ‖TauCeti.qPochhammerInf (-ω) (ω ^ 2) - 1‖ ≤ Real.exp t - 1 := by
    rw [qPochhammerInf_neg_sq_eq_tprod hω_lt_one, ← htsum]
    exact TauCeti.norm_tprod_one_add_sub_one_le hsum
  have hden_ge : (5 / 9 : ℝ) < 1 - ‖ω‖ ^ 2 := by nlinarith
  have ht_le : t ≤ 9 / 5 * ‖ω‖ := by dsimp only [t]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hexp_t_le : Real.exp t ≤ 25 / 4 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 5)
      (by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(t / 2))] :
        (2 / 5 : ℝ) ≤ (Real.exp (t / 2))⁻¹)
    rw [inv_inv] at hinv
    rw [show Real.exp t = Real.exp (t / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
    nlinarith [Real.exp_pos (t / 2), show (2 / 5 : ℝ)⁻¹ = 5 / 2 by norm_num]
  have hexp_sub_le : Real.exp t - 1 ≤ t * Real.exp t := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  have herr_lt : ‖TauCeti.qPochhammerInf (-ω) (ω ^ 2) - 1‖ < 214 * ‖ω‖ :=
    calc
      ‖TauCeti.qPochhammerInf (-ω) (ω ^ 2) - 1‖ ≤ Real.exp t - 1 := hprod_err
      _ ≤ t * Real.exp t := hexp_sub_le
      _ ≤ (9 / 5 * ‖ω‖) * (25 / 4) :=
        mul_le_mul ht_le hexp_t_le (Real.exp_pos t).le (by positivity)
      _ < 214 * ‖ω‖ := by linarith
  rw [xi_modular_transformation hre,
    show xiPsi z * TauCeti.qPochhammerInf (-ω) (ω ^ 2) - xiPsi z =
      xiPsi z * (TauCeti.qPochhammerInf (-ω) (ω ^ 2) - 1) by ring,
    norm_mul, norm_mul]
  calc
    ‖xiPsi z‖ * ‖TauCeti.qPochhammerInf (-ω) (ω ^ 2) - 1‖
      < ‖xiPsi z‖ * (214 * ‖ω‖) :=
        mul_lt_mul_of_pos_left herr_lt (norm_pos_iff.mpr (xiPsi_ne_zero z))
    _ = 214 * (‖xiPsi z‖ * ‖ω‖) := by ring

/-- All-orders sectorial asymptotic estimate for the normalized distinct-odd-part generating
function: for every `Δ > 0` and `R : ℕ`,
`exp(z / 24 - π² / (24 z)) * (-e^{-z}; e^{-2z})∞ - 1 = O(‖z‖ ^ R)` as `z → 0` inside the Stolz
sector `{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}`. -/
theorem xi_major_arc_isBigO {Δ : ℝ} (hΔ : 0 < Δ) (R : ℕ) :
    (fun z : ℂ ↦
      Complex.exp (z / 24 - (Real.pi ^ 2 : ℂ) / (24 * z)) *
        TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) - 1)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0]
      fun z : ℂ ↦ ‖z‖ ^ R := by
  set c : ℝ := Real.pi ^ 2 / (1 + Δ ^ 2)
  have hc_pos : 0 < c := by positivity
  refine Asymptotics.IsBigO.of_bound (214 * (Nat.factorial R : ℝ) / c ^ R) ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < 2 * c)),
    self_mem_nhdsWithin] with z hz_ball ⟨hre, hsector⟩
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  have hnorm_pos : 0 < ‖z‖ := hre.trans_le (Complex.re_le_norm z)
  have hx : z.re < 2 * Real.pi ^ 2 / (1 + Δ ^ 2) :=
    (Complex.re_le_norm z).trans_lt (hz_ball.trans_eq (by dsimp only [c]; ring))
  have hbound := xi_major_arc_bound hΔ hre hx hsector
  set e : ℂ := Complex.exp (z / 24 - (Real.pi ^ 2 : ℂ) / (24 * z))
  have hinv_psi : e * xiPsi z = 1 := by
    dsimp only [e]; rw [xiPsi_def, ← Complex.exp_add,
      show z / 24 - (Real.pi ^ 2 : ℂ) / (24 * z) + ((Real.pi ^ 2 : ℂ) / (24 * z) - z / 24) = 0 by
        ring, Complex.exp_zero]
  have hnorm_inv : ‖e‖ * ‖xiPsi z‖ = 1 := by rw [← norm_mul, hinv_psi, norm_one]
  have hstep1 :
      ‖e * TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) - 1‖ ≤
        214 * ‖Complex.exp (-(Real.pi ^ 2 : ℂ) / z)‖ := by
    rw [show e * TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) - 1 =
      e * (TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) - xiPsi z) by
      rw [mul_sub, hinv_psi], norm_mul]
    rw [norm_mul] at hbound
    calc
      ‖e‖ * ‖TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) - xiPsi z‖
        ≤ ‖e‖ * (214 * (‖xiPsi z‖ * ‖Complex.exp (-(Real.pi ^ 2 : ℂ) / z)‖)) :=
          mul_le_mul_of_nonneg_left hbound.le (norm_nonneg e)
      _ = 214 * (‖e‖ * ‖xiPsi z‖) * ‖Complex.exp (-(Real.pi ^ 2 : ℂ) / z)‖ := by ring
      _ = 214 * ‖Complex.exp (-(Real.pi ^ 2 : ℂ) / z)‖ := by rw [hnorm_inv, mul_one]
  have hstep2 : ‖Complex.exp (-(Real.pi ^ 2 : ℂ) / z)‖ ≤ Real.exp (-c / ‖z‖) := by
    refine (norm_exp_neg_pi_sq_div_le hΔ hre hsector).trans (Real.exp_le_exp.mpr ?_)
    have hle := div_le_div_of_nonneg_left hc_pos.le hre (Complex.re_le_norm z)
    linarith [show -Real.pi ^ 2 / ((1 + Δ ^ 2) * z.re) = -(c / z.re) by
      dsimp only [c]; rw [div_div, neg_div], show -c / ‖z‖ = -(c / ‖z‖) by ring]
  have hstep3 : Real.exp (-c / ‖z‖) ≤ (Nat.factorial R : ℝ) / c ^ R * ‖z‖ ^ R := by
    have hpow := Real.pow_div_factorial_le_exp (c / ‖z‖) (div_nonneg hc_pos.le hnorm_pos.le) R
    have hcR : 0 < c ^ R := pow_pos hc_pos R
    rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos R)),
      div_le_iff₀ (pow_pos hnorm_pos R)] at hpow
    rw [show -c / ‖z‖ = -(c / ‖z‖) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    calc
      (1 : ℝ) = c ^ R / c ^ R := (div_self hcR.ne').symm
      _ ≤ (Real.exp (c / ‖z‖) * ((Nat.factorial R : ℝ) * ‖z‖ ^ R)) / c ^ R :=
        div_le_div_of_nonneg_right (by linarith) hcR.le
      _ = Real.exp (c / ‖z‖) * ((Nat.factorial R : ℝ) / c ^ R * ‖z‖ ^ R) := by ring
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) R)]
  calc
    ‖e * TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) - 1‖
      ≤ 214 * ‖Complex.exp (-(Real.pi ^ 2 : ℂ) / z)‖ := hstep1
    _ ≤ 214 * Real.exp (-c / ‖z‖) := by gcongr
    _ ≤ 214 * ((Nat.factorial R : ℝ) / c ^ R * ‖z‖ ^ R) := by gcongr
    _ = 214 * (Nat.factorial R : ℝ) / c ^ R * ‖z‖ ^ R := by ring

/-! ### Minor-arc exponential decay bounds -/

private theorem norm_one_add_exp_neg_odd_le {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    ‖1 + Complex.exp (-z) ^ (2 * k + 1)‖ ≤
      (1 + Real.exp (-z.re) ^ (2 * k + 1)) *
        Real.exp (-(1 / 4) * Real.exp (-z.re) ^ (2 * k + 1) *
          (1 - Real.cos (((2 * k + 1 : ℕ) : ℝ) * z.im))) := by
  set r : ℝ := Real.exp (-z.re) ^ (2 * k + 1)
  set θ : ℝ := ((2 * k + 1 : ℕ) : ℝ) * z.im
  have hr_pos : 0 < r := pow_pos (Real.exp_pos _) _
  have hr_lt_one : r < 1 :=
    pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)) (by omega)
  have hpow : Complex.exp (-z) ^ (2 * k + 1) = Complex.exp ((-(2 * k + 1 : ℕ) : ℂ) * z) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have h1 : ((-(2 * k + 1 : ℕ) : ℂ) * z).re = -(((2 * k + 1 : ℕ) : ℝ) * z.re) := by
    simp [Complex.mul_re]; ring
  have h2 : ((-(2 * k + 1 : ℕ) : ℂ) * z).im = -θ := by dsimp only [θ]; simp [Complex.mul_im]; ring
  have hexp_r : Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * z.re)) = r := by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hre_pow : (Complex.exp (-z) ^ (2 * k + 1)).re = r * Real.cos θ := by
    rw [hpow, Complex.exp_re, h1, h2, Real.cos_neg, hexp_r]
  have him_pow : (Complex.exp (-z) ^ (2 * k + 1)).im = -(r * Real.sin θ) := by
    rw [hpow, Complex.exp_im, h1, h2, Real.sin_neg, mul_neg, hexp_r]
  have hnorm_sq :
      ‖1 + Complex.exp (-z) ^ (2 * k + 1)‖ ^ 2 = (1 + r) ^ 2 - 2 * r * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      hre_pow, him_pow]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have hsq_le :
      ‖1 + Complex.exp (-z) ^ (2 * k + 1)‖ ^ 2 ≤
        ((1 + r) * Real.exp (-(1 / 4) * r * (1 - Real.cos θ))) ^ 2 := by
    rw [hnorm_sq, mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-(1 / 4) * r * (1 - Real.cos θ)) = -(1 / 2) * r * (1 - Real.cos θ) by
        push_cast; ring]
    have hnonneg : 0 ≤ r * (1 - Real.cos θ) :=
      mul_nonneg hr_pos.le (sub_nonneg.mpr (Real.cos_le_one θ))
    have hstep1 :
        (1 + r) ^ 2 - 2 * r * (1 - Real.cos θ) ≤
          (1 + r) ^ 2 * (1 + (-(1 / 2) * r * (1 - Real.cos θ))) := by
      have : (1 + r) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    exact hstep1.trans <| mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-(1 / 2) * r * (1 - Real.cos θ))]) (sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (by positivity)

private theorem summable_odd_pow_one_sub_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℝ) :
    Summable fun k : ℕ ↦ r ^ (2 * k + 1) * (1 - Real.cos (((2 * k + 1 : ℕ) : ℝ) * y)) := by
  have hgeom : Summable fun k : ℕ ↦ 2 * r * (r ^ 2) ^ k :=
    (summable_geometric_of_lt_one (sq_nonneg r) (pow_lt_one₀ hr0 hr1 two_ne_zero)).mul_left (2 * r)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hr0 _) (sub_nonneg.mpr (Real.cos_le_one _))) (fun k ↦ ?_) hgeom
  calc
    r ^ (2 * k + 1) * (1 - Real.cos (((2 * k + 1 : ℕ) : ℝ) * y))
      ≤ r ^ (2 * k + 1) * 2 := mul_le_mul_of_nonneg_left
          (by linarith [Real.neg_one_le_cos (((2 * k + 1 : ℕ) : ℝ) * y)]) (pow_nonneg hr0 _)
    _ = 2 * r * (r ^ 2) ^ k := by rw [pow_add, pow_mul, pow_one]; ring

private theorem norm_xi_le_norm_xi_re_mul_exp {z : ℂ} (hz : 0 < z.re) :
    ‖TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2)‖ ≤
      ‖TauCeti.qPochhammerInf (-Complex.exp (-(z.re : ℂ))) (Complex.exp (-(z.re : ℂ)) ^ 2)‖ *
        Real.exp (-(1 / 4) * ∑' k : ℕ,
          Real.exp (-z.re) ^ (2 * k + 1) * (1 - Real.cos (((2 * k + 1 : ℕ) : ℝ) * z.im))) := by
  set x : ℝ := z.re
  have hqz : ‖Complex.exp (-z)‖ < 1 := norm_exp_neg_lt_one hz
  have hqx : ‖Complex.exp (-(x : ℂ))‖ < 1 := norm_exp_neg_lt_one (by simpa using hz)
  rw [qPochhammerInf_neg_sq_eq_tprod hqz, qPochhammerInf_neg_sq_eq_tprod hqx]
  have hsum := summable_odd_pow_one_sub_cos (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)) z.im
  refine le_of_tendsto_of_tendsto'
    (TauCeti.multipliable_one_add_pow_odd hqz).hasProd.tendsto_prod_nat.norm
    ((TauCeti.multipliable_one_add_pow_odd hqx).hasProd.tendsto_prod_nat.norm.mul
      ((Real.continuous_exp.tendsto _).comp (hsum.hasSum.tendsto_sum_nat.const_mul (-(1 / 4)))))
    fun N ↦ ?_
  have hfac_re :
      ∀ k : ℕ, ‖1 + Complex.exp (-(x : ℂ)) ^ (2 * k + 1)‖ = 1 + Real.exp (-x) ^ (2 * k + 1) := by
    intro k
    rw [show 1 + Complex.exp (-(x : ℂ)) ^ (2 * k + 1) =
        ((1 + Real.exp (-x) ^ (2 * k + 1) : ℝ) : ℂ) by simp [Complex.ofReal_exp],
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  dsimp only [Function.comp_apply]
  rw [norm_prod, norm_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
  rw [hfac_re k]
  simpa only [mul_assoc] using norm_one_add_exp_neg_odd_le hz k

private theorem tsum_odd_pow_one_sub_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (y : ℝ) :
    ∑' k : ℕ, r ^ (2 * k + 1) * (1 - Real.cos (((2 * k + 1 : ℕ) : ℝ) * y)) =
      r * ((1 - r ^ 2) ^ 2 * (1 - Real.cos y) + 4 * r ^ 2 * Real.sin y ^ 2) /
        ((1 - r ^ 2) * ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin y ^ 2)) := by
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
  have h1mr2 : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
  have hcongr : (fun k : ℕ ↦ r ^ (2 * k + 1)) = fun k : ℕ ↦ r * (r ^ 2) ^ k := by
    funext k; rw [pow_add, pow_mul, pow_one, mul_comm]
  have hgeom_sum : Summable fun k : ℕ ↦ r ^ (2 * k + 1) := by
    rw [hcongr]; exact (summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left r
  have hgeom_val : ∑' k : ℕ, r ^ (2 * k + 1) = r / (1 - r ^ 2) := by
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2, div_eq_mul_inv]
  set w : ℂ := (r : ℂ) * Complex.exp ((y : ℂ) * Complex.I)
  have hw2_norm : ‖w ^ 2‖ < 1 := by
    rw [norm_pow, show ‖w‖ = r by
      simp [w, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I]]
    exact hr2
  have hhas_re :
      HasSum (fun k : ℕ ↦ r ^ (2 * k + 1) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * y))
        (w / (1 - w ^ 2)).re := by
    have h := Complex.reCLM.hasSum ((hasSum_geometric_of_norm_lt_one hw2_norm).mul_left w)
    rw [← div_eq_mul_inv] at h
    refine h.congr_fun fun k ↦ ?_
    symm; change (w * (w ^ 2) ^ k).re = _
    have hwk : w * (w ^ 2) ^ k =
        ((r ^ (2 * k + 1) : ℝ) : ℂ) *
          Complex.exp (((((2 * k + 1 : ℕ) : ℝ) * y : ℝ) : ℂ) * Complex.I) := by
      dsimp only [w]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1 : (r : ℂ) * ((r : ℂ) ^ 2) ^ k = ((r ^ (2 * k + 1) : ℝ) : ℂ) := by
        push_cast; rw [pow_add, pow_mul, pow_one, mul_comm]
      have h2 :
          (y : ℂ) * Complex.I + (k : ℕ) * ((2 : ℕ) * ((y : ℂ) * Complex.I)) =
            ((((2 * k + 1 : ℕ) : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      calc
        (r : ℂ) * Complex.exp ((y : ℂ) * Complex.I) *
            (((r : ℂ) ^ 2) ^ k * Complex.exp ((k : ℕ) * ((2 : ℕ) * ((y : ℂ) * Complex.I))))
          = ((r : ℂ) * ((r : ℂ) ^ 2) ^ k) * (Complex.exp ((y : ℂ) * Complex.I) *
              Complex.exp ((k : ℕ) * ((2 : ℕ) * ((y : ℂ) * Complex.I)))) := by ring
        _ = ((r ^ (2 * k + 1) : ℝ) : ℂ) *
              Complex.exp (((((2 * k + 1 : ℕ) : ℝ) * y : ℝ) : ℂ) * Complex.I) := by
            rw [h1, ← Complex.exp_add, h2]
    rw [hwk, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hcos_val :
      ∑' k : ℕ, r ^ (2 * k + 1) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * y) =
        r * (1 - r ^ 2) * Real.cos y / ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin y ^ 2) := by
    rw [hhas_re.tsum_eq, Complex.div_re]
    have hw_re : w.re = r * Real.cos y := by simp [w, Complex.exp_ofReal_mul_I_re]
    have hw_im : w.im = r * Real.sin y := by simp [w, Complex.exp_ofReal_mul_I_im]
    have h1w2_re : (1 - w ^ 2).re = 1 - r ^ 2 * (Real.cos y ^ 2 - Real.sin y ^ 2) := by
      rw [Complex.sub_re, Complex.one_re, sq, Complex.mul_re, hw_re, hw_im]; ring
    have h1w2_im : (1 - w ^ 2).im = -(2 * r ^ 2 * Real.sin y * Real.cos y) := by
      rw [Complex.sub_im, Complex.one_im, sq, Complex.mul_im, hw_re, hw_im]; ring
    have hnum : w.re * (1 - w ^ 2).re + w.im * (1 - w ^ 2).im = r * (1 - r ^ 2) * Real.cos y := by
      rw [hw_re, hw_im, h1w2_re, h1w2_im]
      linear_combination -(r ^ 3 * Real.cos y) * Real.cos_sq_add_sin_sq y
    have hden : Complex.normSq (1 - w ^ 2) = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin y ^ 2 := by
      rw [Complex.normSq_apply, h1w2_re, h1w2_im]
      linear_combination
        (r ^ 4 * (Real.cos y ^ 2 + Real.sin y ^ 2 + 1) - 2 * r ^ 2) * Real.cos_sq_add_sin_sq y
    rw [← add_div, hnum, hden]
  rw [show (fun k : ℕ ↦ r ^ (2 * k + 1) * (1 - Real.cos (((2 * k + 1 : ℕ) : ℝ) * y))) =
      fun k : ℕ ↦ r ^ (2 * k + 1) - r ^ (2 * k + 1) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * y) by
      funext k; ring,
    hgeom_sum.tsum_sub hhas_re.summable, hgeom_val, hcos_val]
  have hden2 : 0 < (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin y ^ 2 := by positivity
  field_simp [h1mr2.ne', hden2.ne']
  ring

/-- Minor-arc exponential decay bound for `(-e^{-z}; e^{-2z})∞` (repaired Proposition `xiH4`):
for every `Δ > 0`, there exists `ε > 0` such that for all `z : ℂ` with `0 < z.re` and
`Δ * z.re ≤ |z.im| ≤ π`,
`‖(-e^{-z}; e^{-2z})∞‖ ≤ ‖(-e^{-z.re}; e^{-2z.re})∞‖ * exp(-ε / z.re)`. -/
theorem xi_minor_arc_bound {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ ε > 0, ∀ z : ℂ, 0 < z.re → Δ * z.re ≤ |z.im| → |z.im| ≤ Real.pi →
      ‖TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2)‖ ≤
        ‖TauCeti.qPochhammerInf (-Complex.exp (-(z.re : ℂ))) (Complex.exp (-(z.re : ℂ)) ^ 2)‖ *
          Real.exp (-ε / z.re) := by
  set r₀ : ℝ := Real.exp (-Real.pi / Δ)
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  set ε : ℝ := r₀ ^ 3 * Δ ^ 2 / (2 * (Real.pi ^ 2 + 4 * r₀ ^ 2 * Δ ^ 2))
  refine ⟨ε, by positivity, fun z hz hΔz hπz ↦ ?_⟩
  set x : ℝ := z.re
  set y : ℝ := z.im
  set r : ℝ := Real.exp (-x)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hr₀_le_r : r₀ ≤ r := Real.exp_le_exp.mpr <| by
    have hx_le : x ≤ Real.pi / Δ := (le_div_iff₀' hΔ).mpr (hΔz.trans hπz)
    linarith [show -Real.pi / Δ = -(Real.pi / Δ) by ring]
  have h1mr2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt_one two_ne_zero)
  have h1mr2_le : 1 - r ^ 2 ≤ 2 * x := by
    rw [show r ^ 2 = Real.exp (-(2 * x)) by dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    linarith [Real.add_one_le_exp (-(2 * x))]
  have hratio_ge : r₀ / (2 * x) ≤ r / (1 - r ^ 2) :=
    (div_le_div_of_nonneg_right hr₀_le_r (by positivity)).trans
      (div_le_div_of_nonneg_left hr_pos.le h1mr2_pos h1mr2_le)
  have h4ε :
      4 * ε / x = (r₀ / (2 * x)) * (4 * r₀ ^ 2 * Δ ^ 2 / (Real.pi ^ 2 + 4 * r₀ ^ 2 * Δ ^ 2)) := by
    dsimp only [ε]; field_simp [hz.ne']
  have hS_ge :
      4 * ε / x ≤ ∑' k : ℕ, r ^ (2 * k + 1) * (1 - Real.cos (((2 * k + 1 : ℕ) : ℝ) * y)) := by
    rw [tsum_odd_pow_one_sub_cos hr_pos.le hr_lt_one y, h4ε, mul_div_mul_comm]
    set A : ℝ := (1 - r ^ 2) ^ 2
    set B : ℝ := 4 * r ^ 2 * Real.sin y ^ 2
    have hA_pos : 0 < A := sq_pos_of_pos h1mr2_pos
    have hAB_pos : 0 < A + B := by positivity
    refine mul_le_mul hratio_ge ?_ (by positivity) (div_nonneg hr_pos.le h1mr2_pos.le)
    by_cases hy_half : Real.pi / 2 ≤ |y|
    · have hcos_le : Real.cos y ≤ 0 := by
        rw [← Real.cos_abs]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hy_half (by linarith [Real.pi_pos])
      exact ((div_le_one (by positivity)).mpr (by nlinarith [Real.pi_pos])).trans
        ((one_le_div hAB_pos).mpr (by nlinarith))
    · push Not at hy_half
      have hsin_abs_sq : Real.sin |y| ^ 2 = Real.sin y ^ 2 := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
        · rw [abs_of_nonpos hy, Real.sin_neg, neg_sq]
      have hsin_ge : 2 / Real.pi * (Δ * x) ≤ Real.sin |y| :=
        (mul_le_mul_of_nonneg_left hΔz (by positivity)).trans
          (Real.mul_le_sin (abs_nonneg y) hy_half.le)
      have hsin_sq_ge : (2 / Real.pi * (Δ * x)) ^ 2 ≤ Real.sin y ^ 2 := by
        rw [← hsin_abs_sq]
        exact (sq_le_sq₀ (by positivity)
          (by linarith [show 0 ≤ 2 / Real.pi * (Δ * x) by positivity])).mpr hsin_ge
      set t₀ : ℝ := 16 * r₀ ^ 2 * Δ ^ 2 / Real.pi ^ 2 * x ^ 2
      have ht₀_le_B : t₀ ≤ B := by
        have hr_sq : r₀ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hr₀_pos.le hr_pos.le).mpr hr₀_le_r
        have h1 : 4 * r₀ ^ 2 * (2 / Real.pi * (Δ * x)) ^ 2 ≤ 4 * r ^ 2 * Real.sin y ^ 2 :=
          mul_le_mul (by linarith) hsin_sq_ge (by positivity) (by positivity)
        have h2 : t₀ = 4 * r₀ ^ 2 * (2 / Real.pi * (Δ * x)) ^ 2 := by
          dsimp only [t₀]; field_simp [Real.pi_ne_zero]; ring
        linarith
      have hA_le : A ≤ 4 * x ^ 2 := by
        have := (sq_le_sq₀ h1mr2_pos.le (by positivity : (0 : ℝ) ≤ 2 * x)).mpr h1mr2_le
        linarith [show (2 * x) ^ 2 = 4 * x ^ 2 by ring]
      have hbrack1 : B / (A + B) ≤ (A * (1 - Real.cos y) + B) / (A + B) :=
        div_le_div_of_nonneg_right
          (by nlinarith [sub_nonneg.mpr (Real.cos_le_one y)]) hAB_pos.le
      have hbrack2 : t₀ / (4 * x ^ 2 + t₀) ≤ B / (A + B) := by
        rw [div_le_div_iff₀ (by positivity) hAB_pos]
        have : 0 ≤ t₀ := by positivity
        nlinarith
      have hbrack_eq :
          t₀ / (4 * x ^ 2 + t₀) = 4 * r₀ ^ 2 * Δ ^ 2 / (Real.pi ^ 2 + 4 * r₀ ^ 2 * Δ ^ 2) := by
        dsimp only [t₀]
        field_simp [pow_ne_zero 2 Real.pi_ne_zero, pow_ne_zero 2 hz.ne']
        ring
      rw [← hbrack_eq]
      exact hbrack2.trans hbrack1
  refine (norm_xi_le_norm_xi_re_mul_exp hz).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  linarith [show -ε / x = -(1 / 4) * (4 * ε / x) by ring]

/-- Circle-method minor-arc exponential upper bound for `(-e^{-z}; e^{-2z})∞`: for every `Δ > 0`,
there exist `C ≥ 0` and `ε > 0` such that for `y → 0⁺` and all `t ∈ [-π, π]` with `Δ * y ≤ |t|`,
`‖(-e^{-(y + i t)}; e^{-2(y + i t)})∞‖ ≤ C * exp((π² / 24 - ε) / y)`. -/
theorem xi_minor_arc_exp_bound {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C ≥ 0, ∃ ε > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      Δ * y ≤ |t| →
        ‖TauCeti.qPochhammerInf
            (-Complex.exp (-((y : ℂ) + (t : ℂ) * Complex.I)))
            (Complex.exp (-((y : ℂ) + (t : ℂ) * Complex.I)) ^ 2)‖ ≤
          C * Real.exp ((Real.pi ^ 2 / 24 - ε) / y) := by
  obtain ⟨ε, hε_pos, hminor⟩ := xi_minor_arc_bound hΔ
  refine ⟨215, by norm_num, ε, hε_pos, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2 / (1 + Δ ^ 2))]
    with y ⟨hy_pos, hy_lt⟩ t ht hΔy
  set z : ℂ := (y : ℂ) + (t : ℂ) * Complex.I
  have hz_re : z.re = y := by simp [z]
  have hz_im : z.im = t := by simp [z]
  have hminor_z := hminor z (by rwa [hz_re]) (by rwa [hz_re, hz_im])
    (by rw [hz_im]; exact abs_le.mpr ht)
  rw [hz_re] at hminor_z
  have hmajor_y := xi_major_arc_bound hΔ (z := (y : ℂ)) (by simpa using hy_pos)
    (by simpa using hy_lt) (by simp [mul_nonneg hΔ.le hy_pos.le])
  have hpsi_norm : ‖xiPsi (y : ℂ)‖ ≤ Real.exp (Real.pi ^ 2 / (24 * y)) := by
    rw [xiPsi_def, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rw [show ((Real.pi ^ 2 : ℂ) / (24 * (y : ℂ)) - (y : ℂ) / 24) =
      ((Real.pi ^ 2 / (24 * y) - y / 24 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    linarith
  have hexp_le_one : ‖Complex.exp (-(Real.pi ^ 2 : ℂ) / (y : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.mpr ?_
    rw [show -(Real.pi ^ 2 : ℂ) / (y : ℂ) = ((-(Real.pi ^ 2 / y) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    exact neg_nonpos.mpr (by positivity)
  have hxi_y_le :
      ‖TauCeti.qPochhammerInf (-Complex.exp (-(y : ℂ))) (Complex.exp (-(y : ℂ)) ^ 2)‖ ≤
        215 * Real.exp (Real.pi ^ 2 / (24 * y)) := by
    have htri := norm_add_le (xiPsi (y : ℂ))
      (TauCeti.qPochhammerInf (-Complex.exp (-(y : ℂ))) (Complex.exp (-(y : ℂ)) ^ 2) -
        xiPsi (y : ℂ))
    rw [add_sub_cancel] at htri
    rw [norm_mul] at hmajor_y
    have hmul_le := mul_le_of_le_one_right (norm_nonneg (xiPsi (y : ℂ))) hexp_le_one
    linarith
  calc
    ‖TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2)‖
      ≤ ‖TauCeti.qPochhammerInf (-Complex.exp (-(y : ℂ))) (Complex.exp (-(y : ℂ)) ^ 2)‖ *
          Real.exp (-ε / y) := hminor_z
    _ ≤ (215 * Real.exp (Real.pi ^ 2 / (24 * y))) * Real.exp (-ε / y) :=
      mul_le_mul_of_nonneg_right hxi_y_le (Real.exp_pos _).le
    _ = 215 * Real.exp ((Real.pi ^ 2 / 24 - ε) / y) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end Papers.arxiv_2406_18480
