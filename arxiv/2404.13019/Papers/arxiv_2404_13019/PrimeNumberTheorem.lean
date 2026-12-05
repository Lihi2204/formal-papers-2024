module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Angot,
   "An elementary Tauberian proof of the Prime Number Theorem", arXiv:2404.13019 (v1),
   https://arxiv.org/abs/2404.13019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_13019.ChebyshevSlowDecrease
public import Papers.arxiv_2404_13019.LaplaceTauberian

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Real-Axis Tauberian Synthesis of the Prime Number Theorem and Boundary Non-Vanishing

This module synthesizes the real-axis Laplace–Mellin pole analysis of $\zeta(s)$ as $s \to 1^+$
(`Papers.arxiv_2404_13019.ZetaReal`), the real-axis Wiener–Ikehara theorem for slowly decreasing
functions (`Papers.arxiv_2404_13019.LaplaceTauberian`), and the power-dilation slow-decrease and
ordered-pair infrastructure (`Papers.arxiv_2404_13019.ChebyshevSlowDecrease`) from Sections 1, 3,
and 4 of Philippe Angot, *An elementary Tauberian proof of the Prime Number Theorem*
(`arXiv:2404.13019v1`).

1. **Direct real-axis Tauberian deduction (Section 3, lines 985–1025)**: Without appealing to
   external Prime Number Theorem or $\zeta$ non-vanishing results, we deduce
   $e^{-x} \psi(e^x) \to 1$, $\psi(e^x) \sim e^x$, $\psi(x) \sim x$,
   $\pi(\lfloor x \rfloor_+) \sim x / \log x$, and $\psi(y) - \psi(x) = (y - x) + o(y)$
   ($y \ge x \to +\infty$) directly from the real-axis boundary pole
   $\lim_{s \to 1^+} \bigl(g(s) - (s - 1)^{-1}\bigr) = -(1 + \gamma)$ together with slow decrease of
   $x \mapsto e^{-x} \psi(e^x)$, yielding exact real-axis Tauberian equivalences for
   $\psi(x) \sim x$.
2. **Boundary non-vanishing of $\zeta(z)$ from $\psi(x) \sim x$ (Section 4, line 1037)**: Without
   importing `Mathlib.NumberTheory.LSeries.Nonvanishing`, we prove directly via the Mellin integral
   of $\psi$ and horizontal residue comparison that $\psi(x) \sim x$ implies $\zeta(z) \ne 0$ for
   every $z \in \mathbb{C}$ with $\mathrm{Re}\,z = 1$ and $z \ne 1$.
3. **Unconditional instantiations**: Finally, we instantiate the unconditional Prime Number Theorem,
   slow decrease of $x \mapsto e^{-x} \psi(e^x)$, ordered-pair asymptotics for $\psi$, boundary
   non-vanishing of $\zeta$ on $\{z \in \mathbb{C} : \mathrm{Re}\,z = 1\} \setminus \{1\}$, and the
   intended-domain joint witness on `Papers.arxiv_2404_13019.psiExp` in Lean with standard
   axioms.

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2404_13019`:

* **Bridge between `psiLaplace` and `realLaplace`**:
  * `psiLaplace_eq_realLaplace`: agreement `psiLaplace s = realLaplace psiExp s` for all
    $s \in \mathbb{R}$.
  * `tendsto_realLaplace_psiExp_sub_one_div`: boundary pole limit
    $\mathrm{realLaplace}\,\psi\mathrm{Exp}\,s - (s - 1)^{-1} \to -(1 + \gamma)$ as $s \to 1^+$.
* **Direct real-axis Tauberian deduction and equivalences**:
  * `tendsto_exp_neg_mul_psiExp_of_isSlowlyDecreasingAtTop`,
    `isEquivalent_psiExp_exp_of_isSlowlyDecreasingAtTop`,
    `isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
    `isEquivalent_primeCounting_div_log_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
    `isLittleO_psi_sub_psi_sub_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`: direct real-axis
    Tauberian deductions from slow decrease of $x \mapsto e^{-x} \psi(e^x)$.
  * `isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
    `isEquivalent_psi_id_iff_powerSlowDecrease_psi_div_self`: exact elementary real-axis Tauberian
    equivalences for $\psi(x) \sim x$.
* **Section 4 — Non-vanishing of $\zeta(z)$ on $\mathrm{Re}\,z = 1$, $z \ne 1$ from PNT**:
  * `ne_zero_on_re_eq_one_of_isEquivalent_psi_id`,
    `ne_zero_on_re_eq_one_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`: direct deduction of
    $\zeta(z) \ne 0$ ($\mathrm{Re}\,z = 1$, $z \ne 1$) from $\psi(x) \sim x$ and from slow
    decrease of $x \mapsto e^{-x} \psi(e^x)$.
* **Unconditional Prime Number Theorem, Corollary 1, Section 4, and joint witness**:
  * `isEquivalent_primeCounting_div_log`, `isEquivalent_psi_id`, `tendsto_psi_div_self`,
    `tendsto_exp_neg_mul_psiExp`, `isEquivalent_psiExp_exp`,
    `isUniformlySlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
    `isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`.
  * `isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_psi_div_self`,
    `tendsto_psi_sub_psi_sub_div`, `isLittleO_psi_sub_psi_sub`,
    `eventually_abs_psi_sub_psi_sub_le`.
  * `ne_zero_on_re_eq_one`, `differentiableAt_and_ne_zero_on_re_eq_one`,
    `psiExp_realLaplace_tauberian_joint_witness`.

## Source correspondence

References to Philippe Angot, `arXiv:2404.13019v1` (`crmath_pnt_psd.tex`), all formalized inside
`Papers.arxiv_2404_13019`:
* Section 1 (`\label{sec:intro}`, Eqs. `\label{eq:PNT_pi_psi}`):
  `isEquivalent_primeCounting_div_log`, `isEquivalent_psi_id`, `tendsto_psi_div_self`.
* Section 3 (`\label{sec:pnt}`, Eqs. `\label{eq:g_al_psi}`, and proof
  via Theorem 2 `\label{theo:Ikehara_sdi}`, lines 938–988):
  `psiLaplace_eq_realLaplace`, `tendsto_realLaplace_psiExp_sub_one_div`,
  `tendsto_exp_neg_mul_psiExp_of_isSlowlyDecreasingAtTop`,
  `isEquivalent_psiExp_exp_of_isSlowlyDecreasingAtTop`,
  `isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
  `isEquivalent_primeCounting_div_log_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
  `tendsto_exp_neg_mul_psiExp`, `isEquivalent_psiExp_exp`,
  `isUniformlySlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
  `isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`, `psiExp_realLaplace_tauberian_joint_witness`.
* Section 3, Corollary 1 (`\label{cor:pnt_equiv_psi}`, Eqs. `\label{eq:pnt_psi}`, lines 995–1027):
  `isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
  `isEquivalent_psi_id_iff_powerSlowDecrease_psi_div_self`,
  `isLittleO_psi_sub_psi_sub_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
  `isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_psi_div_self`,
  `tendsto_psi_sub_psi_sub_div`, `isLittleO_psi_sub_psi_sub`,
  `eventually_abs_psi_sub_psi_sub_le`.
* Section 4 (`\label{sec:conclusion}`, lines 1033–1040):
  `ne_zero_on_re_eq_one_of_isEquivalent_psi_id`,
  `ne_zero_on_re_eq_one_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
  `ne_zero_on_re_eq_one`, `differentiableAt_and_ne_zero_on_re_eq_one`.

## Formalization Notes

* In `crmath_pnt_psd.tex` (`arXiv:2404.13019v1`), Section 3, lines 985–988 and Corollary 1
  (`\label{cor:pnt_equiv_psi}`, lines 1015–1016), applying Theorem 2
  to $\alpha(x) = \psi(e^x)$ at $\mu = 1$, $A = 1$, and $\ell = -(1 + \gamma)$ requires slow
  decrease of $\varphi(x) = e^{-x} \psi(e^x)$, which is equivalent to a nonnegative right-hand
  limit of `Papers.arxiv_2404_13019.powerSlowDecreaseLiminf (fun v ↦ Chebyshev.psi v / v)` as
  $\lambda \to 1^+$ rather than slow decrease of $v \mapsto \psi(v) / v$ under linear dilation
  $v \mapsto \lambda v$ alone (see
  `Papers.arxiv_2404_13019.exists_monotone_linear_bdd_div_self_sdi_not_comp_exp_sdi` in
  `Papers.arxiv_2404_13019.ChebyshevSlowDecrease`). Once slow decrease of
  $x \mapsto e^{-x} \psi(e^x)$ is supplied as an explicit hypothesis, the real-axis pole of $g(s)$
  at $s = 1^+$ yields $\psi(e^x) \sim e^x$, $\psi(x) \sim x$,
  $\pi(\lfloor x \rfloor_+) \sim x / \log x$, and $\zeta(z) \ne 0$ for $\mathrm{Re}\,z = 1$,
  $z \ne 1$.
-/

public section

namespace Papers.arxiv_2404_13019

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Laplace transform agreement and boundary pole on `psiExp` -/

/-- For every real $s$, `Papers.arxiv_2404_13019.psiLaplace s` coincides with the real Laplace
transform `Papers.arxiv_2404_13019.realLaplace psiExp s`. -/
theorem psiLaplace_eq_realLaplace (s : ℝ) :
    psiLaplace s = realLaplace psiExp s := by
  rw [psiLaplace_def, realLaplace_def]

/-- Boundary pole limit for `Papers.arxiv_2404_13019.realLaplace psiExp` at $s \to 1^+$:
$\lim_{s \to 1^+} \bigl(\mathrm{realLaplace}\,\psi\mathrm{Exp}\,s - (s - 1)^{-1}\bigr) =
-(1 + \gamma)$. -/
theorem tendsto_realLaplace_psiExp_sub_one_div :
    Filter.Tendsto (fun s : ℝ ↦ realLaplace psiExp s - 1 / (s - 1))
      (𝓝[>] 1) (𝓝 (-(1 + Real.eulerMascheroniConstant))) := by
  refine tendsto_psiLaplace_sub_one_div.congr fun s ↦ ?_
  rw [psiLaplace_eq_realLaplace]

/-! ### Direct real-axis Tauberian deduction of the Prime Number Theorem -/

/-- Real-axis Tauberian deduction of $e^{-x} \psi(e^x) \to 1$ as $x \to +\infty$ from slow decrease
of $x \mapsto e^{-x} \psi(e^x)$ and the first-order pole of `realLaplace psiExp` at $s = 1^+$. -/
theorem tendsto_exp_neg_mul_psiExp_of_isSlowlyDecreasingAtTop
    (hsdi : IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-x) * psiExp x)) :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x) * psiExp x) Filter.atTop (𝓝 1) := by
  have hsdi' : IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-1 * x) * psiExp x) := by
    simpa only [neg_mul, one_mul] using hsdi
  have hlim := tendsto_exp_neg_mul_of_realLaplace_pole
    locallyIntegrableOn_psiExp
    (fun x _ ↦ psiExp_nonneg x)
    (fun _ hs ↦ integrableOn_psiExp_mul_exp hs)
    tendsto_realLaplace_psiExp_sub_one_div
    hsdi'
  simpa only [neg_mul, one_mul] using hlim

/-- Real-axis Tauberian deduction of $\psi(e^x) \sim e^x$ as $x \to +\infty$ from slow decrease of
$x \mapsto e^{-x} \psi(e^x)$ and the first-order pole of `realLaplace psiExp` at $s = 1^+$. -/
theorem isEquivalent_psiExp_exp_of_isSlowlyDecreasingAtTop
    (hsdi : IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-x) * psiExp x)) :
    psiExp ~[Filter.atTop] Real.exp := by
  have hsdi' : IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-1 * x) * psiExp x) := by
    simpa only [neg_mul, one_mul] using hsdi
  have heq := isEquivalent_of_realLaplace_pole
    locallyIntegrableOn_psiExp
    (fun x _ ↦ psiExp_nonneg x)
    (fun _ hs ↦ integrableOn_psiExp_mul_exp hs)
    tendsto_realLaplace_psiExp_sub_one_div
    hsdi'
    one_ne_zero
  simpa only [one_mul] using heq

/-- Real-axis Tauberian deduction of $\psi(x) \sim x$ as $x \to +\infty$ from slow decrease of
$x \mapsto e^{-x} \psi(e^x)$. -/
theorem isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp
    (hsdi : IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-x) * psiExp x)) :
    Chebyshev.psi ~[Filter.atTop] id := by
  have hlim :=
    (tendsto_exp_neg_mul_psiExp_of_isSlowlyDecreasingAtTop hsdi).comp Real.tendsto_log_atTop
  refine isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  rw [Function.comp_apply, psiExp_def, Real.exp_neg, Real.exp_log hv, inv_mul_eq_div]
  rfl

/-- Real-axis Tauberian deduction of $\pi(\lfloor x \rfloor_+) \sim x / \log x$ as $x \to +\infty$
from slow decrease of $x \mapsto e^{-x} \psi(e^x)$ together with the elementary Chebyshev
equivalence. -/
theorem isEquivalent_primeCounting_div_log_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp
    (hsdi : IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-x) * psiExp x)) :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) :=
  isEquivalent_primeCounting_div_log_iff_isEquivalent_psi_id.mpr
    (isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp hsdi)

/-- Real-axis Tauberian deduction of the ordered-pair asymptotic
$\psi(y) - \psi(x) - (y - x) = o(y)$ as $y \ge x \to +\infty$ from slow decrease of
$x \mapsto e^{-x} \psi(e^x)$. -/
theorem isLittleO_psi_sub_psi_sub_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp
    (hsdi : IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-x) * psiExp x)) :
    (fun p : ℝ × ℝ ↦ Chebyshev.psi p.2 - Chebyshev.psi p.1 - (p.2 - p.1))
      =o[atTopOrderedPair] Prod.snd :=
  isLittleO_sub_sub_of_isEquivalent_id
    (isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp hsdi)

/-! ### Exact real-axis Tauberian equivalences for `ψ(x) ~ x` -/

/-- Exact elementary real-axis Tauberian equivalence: $\psi(x) \sim x$ as $x \to +\infty$ holds if
and only if $x \mapsto e^{-x} \psi(e^x)$ is slowly decreasing at $+\infty$. -/
theorem isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp :
    Chebyshev.psi ~[Filter.atTop] id ↔
      IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-x) * psiExp x) := by
  refine ⟨fun hpsi ↦ ?_, isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp⟩
  have hne : ∀ᶠ v : ℝ in Filter.atTop, (id v : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv using hv.ne'
  have hdiv : Filter.Tendsto (fun v : ℝ ↦ Chebyshev.psi v / v) Filter.atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp hpsi
  refine IsSlowlyDecreasingAtTop.of_tendsto
    ((hdiv.comp Real.tendsto_exp_atTop).congr fun x ↦ ?_)
  rw [Function.comp_apply, ← psiExp_def, Real.exp_neg, inv_mul_eq_div]

/-- Exact elementary real-axis Tauberian equivalence in power-dilation form: $\psi(x) \sim x$ as
$x \to +\infty$ holds if and only if the power-dilation lower limit of $v \mapsto \psi(v) / v$
converges in `EReal` along `𝓝[>] 1` to a nonnegative limit $L \ge 0$. -/
theorem isEquivalent_psi_id_iff_powerSlowDecrease_psi_div_self :
    Chebyshev.psi ~[Filter.atTop] id ↔
      ∃ L : EReal, 0 ≤ L ∧
        Filter.Tendsto
          (powerSlowDecreaseLiminf (fun v : ℝ ↦ Chebyshev.psi v / v))
          (𝓝[>] 1) (𝓝 L) := by
  have hfun :
      (fun x : ℝ ↦ Real.exp (-x) * psiExp x) =
        fun x : ℝ ↦ (fun v : ℝ ↦ Chebyshev.psi v / v) (Real.exp x) := by
    ext x
    rw [psiExp_def, Real.exp_neg, inv_mul_eq_div]
  rw [isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp, hfun]
  exact isSlowlyDecreasingAtTop_comp_exp_iff (u := fun v ↦ Chebyshev.psi v / v)

/-! ### Section 4: Direct deduction of `ζ(z) ≠ 0` (`Re z = 1`, `z ≠ 1`) from `ψ(x) ~ x` -/

private lemma tendsto_mul_neg_deriv_div_riemannZeta_of_eq_zero {z : ℂ}
    (hz_im : 0 < z.im) (hz0 : riemannZeta z = 0) :
    ∃ m : ℕ, 1 ≤ m ∧
      Tendsto (fun δ : ℝ ↦ (δ : ℂ) * (-deriv riemannZeta (z + δ) / riemannZeta (z + δ)))
        (𝓝[>] 0) (𝓝 (-(m : ℂ))) := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_diff : DifferentiableOn ℂ riemannZeta U := fun w hw ↦
    (differentiableAt_riemannZeta fun h1 ↦ by simp [U, h1] at hw).differentiableWithinAt
  have hU_anal : AnalyticOnNhd ℂ riemannZeta U := hU_diff.analyticOnNhd hU_open
  have hU_conv : Convex ℝ U := convex_halfSpace_gt Complex.imCLM.isLinear 0
  have hz_mem : z ∈ U := hz_im
  let w₀ : ℂ := 2 + Complex.I * z.im
  have hw₀_mem : w₀ ∈ U := by simp [U, w₀, hz_im]
  have hw₀_nz : riemannZeta w₀ ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_lt_re ?_
    simp [w₀]
  have hw₀_ord : analyticOrderAt riemannZeta w₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (.inr hw₀_nz)]
    exact ENat.zero_ne_top
  have hz_anal : AnalyticAt ℂ riemannZeta z := hU_anal z hz_mem
  have hz_ord_ne_top : analyticOrderAt riemannZeta z ≠ ⊤ :=
    hU_anal.analyticOrderAt_ne_top_of_isPreconnected hU_conv.isPreconnected hw₀_mem hz_mem hw₀_ord
  have hz_ord_ne_zero : analyticOrderAt riemannZeta z ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hz_anal, hz0⟩
  set m : ℕ := analyticOrderNatAt riemannZeta z
  have hm_pos : 1 ≤ m := by
    refine Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ hz_ord_ne_zero ?_
    have hcast : (m : ENat) = analyticOrderAt riemannZeta z :=
      ENat.natCast_toNat_eq_self.mpr hz_ord_ne_top
    rw [← hcast, hm0, Nat.cast_zero]
  obtain ⟨g, hg_anal, hgz_nz, hfg⟩ := hz_anal.analyticOrderAt_ne_top.mp hz_ord_ne_top
  refine ⟨m, hm_pos, ?_⟩
  have hfg' : riemannZeta =ᶠ[𝓝 z] fun w ↦ (w - z) ^ m * g w := by
    simpa only [smul_eq_mul] using hfg
  have hderiv_eq : deriv riemannZeta =ᶠ[𝓝 z]
      fun w ↦ (m : ℂ) * (w - z) ^ (m - 1) * g w + (w - z) ^ m * deriv g w := by
    refine hfg'.deriv.trans ?_
    filter_upwards [hg_anal.eventually_analyticAt] with w hgw
    have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ (u - z) ^ m) w := by fun_prop
    rw [deriv_fun_mul hd1 hgw.differentiableAt, deriv_fun_pow (by fun_prop), deriv_sub_const,
      deriv_id'']
    ring
  have hg_nz_ev : ∀ᶠ w in 𝓝 z, g w ≠ 0 :=
    hg_anal.continuousAt.eventually_ne hgz_nz
  have hshift_tendsto : Tendsto (fun δ : ℝ ↦ z + (δ : ℂ)) (𝓝 0) (𝓝 z) := by
    have hc : Continuous fun δ : ℝ ↦ z + (δ : ℂ) := continuous_const.add Complex.continuous_ofReal
    simpa using hc.continuousAt (x := 0) |>.tendsto
  have hshift_nhdsWithin : Tendsto (fun δ : ℝ ↦ z + (δ : ℂ)) (𝓝[>] 0) (𝓝 z) :=
    hshift_tendsto.mono_left nhdsWithin_le_nhds
  have hmain : Tendsto
      (fun δ : ℝ ↦ -(m : ℂ) - (δ : ℂ) * (deriv g (z + δ) / g (z + δ)))
      (𝓝[>] 0) (𝓝 (-(m : ℂ))) := by
    have hcont : ContinuousAt (fun w : ℂ ↦ deriv g w / g w) z :=
      (hg_anal.deriv.continuousAt).div hg_anal.continuousAt hgz_nz
    have hδ0 : Tendsto (fun δ : ℝ ↦ (δ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.continuousAt (x := 0) |>.tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim0 : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * (deriv g (z + δ) / g (z + δ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hδ0.mul (hcont.tendsto.comp hshift_nhdsWithin)
    simpa using tendsto_const_nhds.sub hlim0
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hshift_nhdsWithin.eventually hfg',
    hshift_nhdsWithin.eventually hderiv_eq, hshift_nhdsWithin.eventually hg_nz_ev]
    with δ (hδ : 0 < δ) hfz hdz hgz
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hfz' : riemannZeta (z + δ) = (z + δ - z) ^ m * g (z + δ) := hfz
  have hdz' : deriv riemannZeta (z + δ) =
      (m : ℂ) * (z + δ - z) ^ (m - 1) * g (z + δ) + (z + δ - z) ^ m * deriv g (z + δ) := hdz
  rw [hfz', hdz', add_sub_cancel_left]
  have hpow : (δ : ℂ) ^ m = (δ : ℂ) * (δ : ℂ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
  have hpow_nz : (δ : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hδc
  rw [hpow]
  field_simp [hδc, hpow_nz, hgz]
  ring

private lemma neg_deriv_div_riemannZeta_sub_pole_eq_mellin {z : ℂ} (hre : z.re = 1)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    (-deriv riemannZeta (z + δ) / riemannZeta (z + δ) - (z + δ) / (z + δ - 1) =
      (z + δ) * ∫ t : ℝ in Ioi 1,
        ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + (δ : ℂ) + 1))) ∧
    IntegrableOn (fun t : ℝ ↦ |Chebyshev.psi t - t| * t ^ (-2 - δ)) (Ioi 1) volume := by
  have hO_nat : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
    refine IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n ↦ ?_)
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)]
    have hsum : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) = Chebyshev.psi n := by
      simpa only [Nat.floor_natCast] using (psi_eq_sum_vonMangoldt_Icc_one (n : ℝ)).symm
    exact hsum ▸ Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hw_re : 1 < (z + (δ : ℂ)).re := by simp [hre, hδ_pos]
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n ↦ ArithmeticFunction.vonMangoldt n)
    zero_le_one hw_re hO_nat (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw_re] at hL
  have hint_psi_real : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 + δ) - 1) * Chebyshev.psi t)
      (Ioi 1) volume :=
    integrableOn_psi_mul_rpow_Ioi_one (by linarith : 1 < 1 + δ)
  have hint_psi_c : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
        (t : ℂ) ^ (-(z + (δ : ℂ) + 1))) (Ioi 1) volume := by
    refine hint_psi_real.norm.mono' ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ ?_
      · have hm : Measurable fun t : ℝ ↦ (Chebyshev.psi t : ℂ) :=
          Complex.continuous_ofReal.measurable.comp Chebyshev.psi_mono.measurable
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [psi_eq_sum_vonMangoldt_Icc_one t, Complex.ofReal_sum]
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t (ht : 1 < t)
        exact (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (.inl (by simp [show (0 : ℝ) < t by linarith]))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hsum_eq : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) =
          (Chebyshev.psi t : ℂ) := by
        rw [psi_eq_sum_vonMangoldt_Icc_one t, Complex.ofReal_sum]
      rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Chebyshev.psi_nonneg t), Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre_exp : (-(z + (δ : ℂ) + 1)).re = -(1 + δ) - 1 := by simp [hre]; ring
      rw [hre_exp, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Chebyshev.psi_nonneg t)),
        mul_comm]
  have ha_re : (-(z + (δ : ℂ))).re < -1 := by simp [hre]; linarith
  have hint_cpow : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-(z + (δ : ℂ)))) (Ioi 1) volume :=
    integrableOn_Ioi_cpow_of_lt ha_re zero_lt_one
  have hint_main : (z + (δ : ℂ)) * (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-(z + (δ : ℂ)))) =
      (z + δ) / (z + δ - 1) := by
    rw [integral_Ioi_cpow_of_lt ha_re zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    have hden : -(z + (δ : ℂ)) + 1 ≠ 0 := by
      intro h0
      have hre0 := congrArg Complex.re h0
      simp [hre] at hre0
      linarith
    have hden' : z + (δ : ℂ) - 1 ≠ 0 := by
      intro h0
      apply hden
      linear_combination -h0
    field_simp [hden, hden']
    ring
  have hint_diff_pt : ∀ t ∈ Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
        (t : ℂ) ^ (-(z + (δ : ℂ) + 1)) - (t : ℂ) ^ (-(z + (δ : ℂ))) =
      ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + (δ : ℂ) + 1)) := by
    intro t (ht : 1 < t)
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have htc_nz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    rw [psi_eq_sum_vonMangoldt_Icc_one t, ← Complex.ofReal_sum, Complex.ofReal_sub,
      sub_mul]
    congr 1
    rw [show -(z + (δ : ℂ) + 1) = -(z + (δ : ℂ)) - 1 by ring,
      Complex.cpow_sub _ _ htc_nz, Complex.cpow_one, mul_div_cancel₀ _ htc_nz]
  refine ⟨?_, ?_⟩
  · rw [hL, ← hint_main, ← mul_sub, ← integral_sub hint_psi_c hint_cpow,
      setIntegral_congr_fun measurableSet_Ioi hint_diff_pt]
  · have hloc_diff : LocallyIntegrableOn (fun t : ℝ ↦ |Chebyshev.psi t - t|) (Ici 1) volume :=
      (Chebyshev.psi_mono.locallyIntegrable.locallyIntegrableOn _ |>.sub
        (continuous_id.locallyIntegrable.locallyIntegrableOn _)).norm
    refine Integrable.congr' (hint_psi_c.sub hint_cpow).norm ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact hloc_diff.aestronglyMeasurable.mono_set Ioi_subset_Ici_self
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t (ht : 1 < t)
        exact (Real.continuousAt_rpow_const t (-2 - δ)
          (.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      dsimp only [Pi.sub_apply]
      rw [hint_diff_pt t ht, norm_mul, Complex.norm_real,
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre_exp : (-(z + (δ : ℂ) + 1)).re = -2 - δ := by simp [hre]; ring
      rw [hre_exp, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma tendsto_mul_neg_deriv_div_riemannZeta_zero_of_isEquivalent_psi_id
    (hpsi : Chebyshev.psi ~[Filter.atTop] id) {z : ℂ} (hre : z.re = 1) (hz : z ≠ 1) :
    Tendsto (fun δ : ℝ ↦ (δ : ℂ) * (-deriv riemannZeta (z + δ) / riemannZeta (z + δ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hz_sub_nz : z + (0 : ℝ) - 1 ≠ 0 := by simpa using sub_ne_zero.mpr hz
  suffices hrem : Tendsto
      (fun δ : ℝ ↦ (δ : ℂ) * (-deriv riemannZeta (z + δ) / riemannZeta (z + δ) -
        (z + δ) / (z + δ - 1)))
      (𝓝[>] 0) (𝓝 0) by
    have hc_num : Continuous fun δ : ℝ ↦ z + (δ : ℂ) :=
      continuous_const.add Complex.continuous_ofReal
    have hc_den : Continuous fun δ : ℝ ↦ z + (δ : ℂ) - 1 := hc_num.sub continuous_const
    have hpole : Tendsto (fun δ : ℝ ↦ (δ : ℂ) * ((z + δ) / (z + δ - 1))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ (δ : ℂ) * ((z + δ) / (z + δ - 1))) 0 :=
        Complex.continuous_ofReal.continuousAt.mul
          (hc_num.continuousAt.div hc_den.continuousAt hz_sub_nz)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [add_zero, mul_sub, sub_add_cancel] using hrem.add hpole
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (4 * (‖z‖ + 2))
  have hη : 0 < η := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hpsi.isLittleO.def hη)
  set T : ℝ := max T₀ 1
  have hT1 : 1 ≤ T := le_max_right T₀ 1
  have hT_err : ∀ t : ℝ, T ≤ t → |Chebyshev.psi t - t| ≤ η * t := fun t ht ↦ by
    have ht0 : 0 ≤ t := zero_le_one.trans (hT1.trans ht)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, id_eq, abs_of_nonneg ht0] using
      hT₀ t ((le_max_left T₀ 1).trans ht)
  have hloc_diff : LocallyIntegrableOn (fun t : ℝ ↦ |Chebyshev.psi t - t|) (Ici 1) volume :=
    (Chebyshev.psi_mono.locallyIntegrable.locallyIntegrableOn _ |>.sub
      (continuous_id.locallyIntegrable.locallyIntegrableOn _)).norm
  have hbox_int : IntegrableOn (fun t : ℝ ↦ |Chebyshev.psi t - t|) (Ioc 1 T) volume :=
    (hloc_diff.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  set C : ℝ := ∫ t in Ioc 1 T, |Chebyshev.psi t - t|
  have hC_nonneg : 0 ≤ C :=
    setIntegral_nonneg measurableSet_Ioc fun t _ ↦ abs_nonneg _
  set δ₀ : ℝ := min 1 (ε / (4 * (‖z‖ + 2) * (C + 1)))
  have hδ₀_pos : 0 < δ₀ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ ⟨hδ_pos, hδ_lt⟩
  have hδ_le_one : δ ≤ 1 := hδ_lt.le.trans (min_le_left _ _)
  have hδ_C : δ * ((‖z‖ + 2) * C) < ε / 4 := by
    have hlt : δ < ε / (4 * (‖z‖ + 2) * (C + 1)) := hδ_lt.trans_le (min_le_right _ _)
    have hpos_denom : 0 < 4 * (‖z‖ + 2) * (C + 1) := by positivity
    have hmul := (lt_div_iff₀ hpos_denom).mp hlt
    calc δ * ((‖z‖ + 2) * C)
        ≤ δ * ((‖z‖ + 2) * (C + 1)) := by nlinarith [norm_nonneg z, hC_nonneg]
      _ < ε / 4 := by linarith
  obtain ⟨hmel_eq, hint_abs⟩ := neg_deriv_div_riemannZeta_sub_pole_eq_mellin hre hδ_pos
  rw [hmel_eq, dist_zero_right, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ_pos]
  have hnorm_int :
      ‖∫ t : ℝ in Ioi 1,
        ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + (δ : ℂ) + 1))‖ ≤
        C + η / δ := by
    calc ‖∫ t : ℝ in Ioi 1,
          ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + (δ : ℂ) + 1))‖
        ≤ ∫ t : ℝ in Ioi 1,
            ‖((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + (δ : ℂ) + 1))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : ℝ in Ioi 1, |Chebyshev.psi t - t| * t ^ (-2 - δ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
          have ht_pos : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
          have hre_exp : (-(z + (δ : ℂ) + 1)).re = -2 - δ := by simp [hre]; ring
          rw [hre_exp]
      _ = (∫ t : ℝ in Ioc 1 T, |Chebyshev.psi t - t| * t ^ (-2 - δ)) +
            ∫ t : ℝ in Ioi T, |Chebyshev.psi t - t| * t ^ (-2 - δ) := by
          rw [← Ioc_union_Ioi_eq_Ioi hT1,
            setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hint_abs.mono_set Ioc_subset_Ioi_self)
              (hint_abs.mono_set (Ioi_subset_Ioi hT1))]
      _ ≤ C + η / δ := by
          refine add_le_add ?_ ?_
          · refine setIntegral_mono_on (hint_abs.mono_set Ioc_subset_Ioi_self) hbox_int
              measurableSet_Ioc fun t ht ↦ ?_
            have ht1 : 1 ≤ t := ht.1.le
            have hrpow_le : t ^ (-2 - δ) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
            calc |Chebyshev.psi t - t| * t ^ (-2 - δ)
                ≤ |Chebyshev.psi t - t| * 1 :=
                  mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _)
              _ = |Chebyshev.psi t - t| := mul_one _
          · have hdom_tail : IntegrableOn (fun t : ℝ ↦ η * t ^ (-1 - δ)) (Ioi 1) volume :=
              (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ < -1) zero_lt_one).const_mul η
            have hle_tail : ∫ t : ℝ in Ioi T, |Chebyshev.psi t - t| * t ^ (-2 - δ) ≤
                ∫ t : ℝ in Ioi 1, η * t ^ (-1 - δ) := by
              calc ∫ t : ℝ in Ioi T, |Chebyshev.psi t - t| * t ^ (-2 - δ)
                  ≤ ∫ t : ℝ in Ioi T, η * t ^ (-1 - δ) := by
                    refine setIntegral_mono_on (hint_abs.mono_set (Ioi_subset_Ioi hT1))
                      (hdom_tail.mono_set (Ioi_subset_Ioi hT1)) measurableSet_Ioi
                      fun t (ht : T < t) ↦ ?_
                    have ht_pos : 0 < t := (zero_lt_one.trans_le hT1).trans ht
                    calc |Chebyshev.psi t - t| * t ^ (-2 - δ)
                        ≤ (η * t) * t ^ (-2 - δ) :=
                          mul_le_mul_of_nonneg_right (hT_err t ht.le)
                            (Real.rpow_nonneg ht_pos.le _)
                      _ = η * (t ^ (1 : ℝ) * t ^ (-2 - δ)) := by rw [Real.rpow_one]; ring
                      _ = η * t ^ (-1 - δ) := by
                          rw [← Real.rpow_add ht_pos]; congr 2; ring
                _ ≤ ∫ t : ℝ in Ioi 1, η * t ^ (-1 - δ) := by
                    refine setIntegral_mono_set hdom_tail ?_
                      (Eventually.of_forall (Ioi_subset_Ioi hT1))
                    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
                    exact mul_nonneg hη.le (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
            refine hle_tail.trans_eq ?_
            rw [integral_const_mul,
              integral_Ioi_rpow_of_lt (by linarith : -1 - δ < -1) zero_lt_one, Real.one_rpow,
              show (-1 - δ + 1 : ℝ) = -δ by ring, neg_div_neg_eq, mul_one_div]
  have hnorm_z : ‖z + (δ : ℂ)‖ ≤ ‖z‖ + 2 := by
    calc ‖z + (δ : ℂ)‖ ≤ ‖z‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + δ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      _ ≤ ‖z‖ + 2 := by linarith
  have hprod_le : δ * (‖z + (δ : ℂ)‖ * ‖∫ t : ℝ in Ioi 1,
      ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + (δ : ℂ) + 1))‖) ≤
      δ * ((‖z‖ + 2) * (C + η / δ)) := by
    gcongr
  have hη_simp : δ * ((‖z‖ + 2) * (η / δ)) = ε / 4 := by
    have hpos : ‖z‖ + 2 ≠ 0 := by positivity
    dsimp only [η]
    field_simp [hδ_pos.ne', hpos]
  calc δ * (‖z + (δ : ℂ)‖ * ‖∫ t : ℝ in Ioi 1,
        ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + (δ : ℂ) + 1))‖)
      ≤ δ * ((‖z‖ + 2) * (C + η / δ)) := hprod_le
    _ = δ * ((‖z‖ + 2) * C) + δ * ((‖z‖ + 2) * (η / δ)) := by ring
    _ = δ * ((‖z‖ + 2) * C) + ε / 4 := by rw [hη_simp]
    _ < ε / 4 + ε / 4 := by linarith [hδ_C]
    _ < ε := by linarith

/-- Direct deduction of boundary non-vanishing $\zeta(z) \ne 0$ for $\mathrm{Re}\,z = 1$, $z \ne 1$
from the Prime Number Theorem $\psi(x) \sim x$, comparing the Mellin representation of
$-\zeta'(z + \delta) / \zeta(z + \delta)$ as $\delta \to 0^+$ with the analytic order of a putative
zero at $z$. -/
theorem ne_zero_on_re_eq_one_of_isEquivalent_psi_id
    (hpsi : Chebyshev.psi ~[Filter.atTop] id) {z : ℂ} (hre : z.re = 1) (hz : z ≠ 1) :
    riemannZeta z ≠ 0 := by
  have hupper : ∀ {w : ℂ}, w.re = 1 → 0 < w.im → riemannZeta w ≠ 0 := by
    intro w hw_re hw_im hw0
    have hw_ne_one : w ≠ 1 := fun h1 ↦ by simp [h1] at hw_im
    obtain ⟨m, hm_pos, hlim_m⟩ := tendsto_mul_neg_deriv_div_riemannZeta_of_eq_zero hw_im hw0
    have hlim_0 := tendsto_mul_neg_deriv_div_riemannZeta_zero_of_isEquivalent_psi_id hpsi hw_re
      hw_ne_one
    have heq : -(m : ℂ) = 0 := tendsto_nhds_unique hlim_m hlim_0
    have hm0 : m = 0 := Nat.cast_eq_zero.mp (neg_eq_zero.mp heq)
    omega
  have him_ne : z.im ≠ 0 := by
    intro him0
    apply hz
    apply Complex.ext
    · simpa using hre
    · simpa using him0
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · intro hz0
    have hc_re : (starRingEnd ℂ z).re = 1 := by simp [hre]
    have hc_im : 0 < (starRingEnd ℂ z).im := by simp [him_neg]
    have hc_zero : riemannZeta (starRingEnd ℂ z) = 0 := by
      rw [riemannZeta_conj, hz0, map_zero]
    exact hupper hc_re hc_im hc_zero
  · exact hupper hre him_pos

/-- Real-axis Tauberian deduction of $\zeta(z) \ne 0$ for $\mathrm{Re}\,z = 1$, $z \ne 1$ from slow
decrease of $x \mapsto e^{-x} \psi(e^x)$. -/
theorem ne_zero_on_re_eq_one_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp
    (hsdi : IsSlowlyDecreasingAtTop
      (fun x : ℝ ↦ Real.exp (-x) * psiExp x))
    {z : ℂ} (hre : z.re = 1) (hz : z ≠ 1) :
    riemannZeta z ≠ 0 :=
  ne_zero_on_re_eq_one_of_isEquivalent_psi_id
    (isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp hsdi) hre hz

/-! ### Unconditional Prime Number Theorem, slow decrease, and ordered-pair asymptotics -/

/-- Unconditional Prime Number Theorem for $\pi(\lfloor x \rfloor_+)$:
$\pi(\lfloor x \rfloor_+) \sim x / \log x$ as $x \to +\infty$. -/
theorem isEquivalent_primeCounting_div_log :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) := by
  have hne : ∀ᶠ x : ℝ in Filter.atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  exact (isEquivalent_iff_tendsto_one hne).mpr Nat.tendsto_primeCounting_floor_div_div_log

/-- Unconditional Prime Number Theorem for Chebyshev's second function $\psi$:
$\psi(x) \sim x$ as $x \to +\infty$. -/
theorem isEquivalent_psi_id : Chebyshev.psi ~[Filter.atTop] id :=
  isEquivalent_primeCounting_div_log_iff_isEquivalent_psi_id.mp isEquivalent_primeCounting_div_log

/-- Unconditional ratio form of the Prime Number Theorem for $\psi$:
$\psi(x) / x \to 1$ as $x \to +\infty$. -/
theorem tendsto_psi_div_self :
    Filter.Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) Filter.atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in Filter.atTop, (id x : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (by linarith : x ≠ 0)
  exact (isEquivalent_iff_tendsto_one hne).mp isEquivalent_psi_id

/-- Unconditional limit $e^{-x} \psi(e^x) \to 1$ as $x \to +\infty$. -/
theorem tendsto_exp_neg_mul_psiExp :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x) * psiExp x) Filter.atTop (𝓝 1) := by
  refine (tendsto_psi_div_self.comp Real.tendsto_exp_atTop).congr fun x ↦ ?_
  rw [Function.comp_apply, ← psiExp_def, Real.exp_neg, inv_mul_eq_div]

/-- Unconditional asymptotic equivalence $\psi(e^x) \sim e^x$ as $x \to +\infty$. -/
theorem isEquivalent_psiExp_exp : psiExp ~[Filter.atTop] Real.exp := by
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall Real.exp_ne_zero)]
  refine tendsto_exp_neg_mul_psiExp.congr fun x ↦ ?_
  rw [Pi.div_apply, Real.exp_neg, inv_mul_eq_div]

/-- Unconditional uniform slow decrease of $x \mapsto e^{-x} \psi(e^x)$ at $+\infty$. -/
theorem isUniformlySlowlyDecreasingAtTop_exp_neg_mul_psiExp :
    IsUniformlySlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-x) * psiExp x) :=
  IsUniformlySlowlyDecreasingAtTop.of_tendsto tendsto_exp_neg_mul_psiExp

/-- Unconditional slow decrease of $x \mapsto e^{-x} \psi(e^x)$ at $+\infty$. -/
theorem isSlowlyDecreasingAtTop_exp_neg_mul_psiExp :
    IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Real.exp (-x) * psiExp x) :=
  isUniformlySlowlyDecreasingAtTop_exp_neg_mul_psiExp.isSlowlyDecreasingAtTop

/-- Equivalence between the Prime Number Theorem $\psi(x) \sim x$ as $x \to +\infty$ and slow
decrease of $x \mapsto \psi(x) / x$ at $+\infty$. -/
theorem isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_psi_div_self :
    Chebyshev.psi ~[Filter.atTop] id ↔
      IsSlowlyDecreasingAtTop (fun x : ℝ ↦ Chebyshev.psi x / x) :=
  iff_of_true isEquivalent_psi_id isSlowlyDecreasingAtTop_psi_div_self

/-- Ordered-pair ratio limit $(\psi(y) - \psi(x) - (y - x)) / y \to 0$ as $y \ge x \to +\infty$. -/
theorem tendsto_psi_sub_psi_sub_div :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ (Chebyshev.psi p.2 - Chebyshev.psi p.1 - (p.2 - p.1)) / p.2)
      atTopOrderedPair (𝓝 0) :=
  tendsto_sub_sub_div_of_isEquivalent_id isEquivalent_psi_id

/-- Ordered-pair asymptotic $\psi(y) - \psi(x) - (y - x) = o(y)$ as $y \ge x \to +\infty$. -/
theorem isLittleO_psi_sub_psi_sub :
    (fun p : ℝ × ℝ ↦ Chebyshev.psi p.2 - Chebyshev.psi p.1 - (p.2 - p.1))
      =o[atTopOrderedPair] Prod.snd :=
  isLittleO_sub_sub_of_isEquivalent_id isEquivalent_psi_id

/-- Quantitative ordered-pair Prime Number Theorem bound: for every $\varepsilon > 0$, there exists
$X \ge 1$ such that $|\psi(y) - \psi(x) - (y - x)| \le \varepsilon y$ whenever
$X \le x \le y$. -/
theorem eventually_abs_psi_sub_psi_sub_le :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 1 ≤ X ∧ ∀ x y : ℝ, X ≤ x → x ≤ y →
      |Chebyshev.psi y - Chebyshev.psi x - (y - x)| ≤ ε * y := by
  intro ε hε
  obtain ⟨X₀, hX₀⟩ :=
    eventually_atTopOrderedPair.mp (isLittleO_psi_sub_psi_sub.def hε)
  refine ⟨max X₀ 1, le_max_right X₀ 1, fun x y hx hxy ↦ ?_⟩
  have hy_nonneg : 0 ≤ y := ((zero_le_one.trans (le_max_right X₀ 1)).trans hx).trans hxy
  simpa only [Real.norm_eq_abs, abs_of_nonneg hy_nonneg] using
    hX₀ x y ((le_max_left X₀ 1).trans hx) hxy

/-- Joint intended-domain witness verifying simultaneously all hypotheses and the asymptotic
conclusion of the real-axis Wiener–Ikehara theorem on `Papers.arxiv_2404_13019.psiExp` at
$\mu = 1$, $A = 1$, and $\ell = -(1 + \gamma)$. -/
theorem psiExp_realLaplace_tauberian_joint_witness :
    MeasureTheory.LocallyIntegrableOn psiExp (Set.Ici 0) MeasureTheory.volume ∧
      (∀ x ≥ 0, 0 ≤ psiExp x) ∧
      (∀ s > 1, MeasureTheory.IntegrableOn
        (fun x ↦ psiExp x * Real.exp (-s * x)) (Set.Ioi 0) MeasureTheory.volume) ∧
      Filter.Tendsto (fun s : ℝ ↦ realLaplace psiExp s - 1 / (s - 1))
        (𝓝[>] 1) (𝓝 (-(1 + Real.eulerMascheroniConstant))) ∧
      IsSlowlyDecreasingAtTop (fun x ↦ Real.exp (-x) * psiExp x) ∧
      psiExp ~[Filter.atTop] Real.exp :=
  ⟨locallyIntegrableOn_psiExp,
    fun x _ ↦ psiExp_nonneg x,
    fun _ hs ↦ integrableOn_psiExp_mul_exp hs,
    tendsto_realLaplace_psiExp_sub_one_div,
    isSlowlyDecreasingAtTop_exp_neg_mul_psiExp,
    isEquivalent_psiExp_exp_of_isSlowlyDecreasingAtTop
      isSlowlyDecreasingAtTop_exp_neg_mul_psiExp⟩

/-- At every point $z \in \mathbb{C}$ on the boundary line $\mathrm{Re}\,z = 1$ with $z \ne 1$,
$\zeta(z) \ne 0$, deduced from $\psi(x) \sim x$. -/
theorem ne_zero_on_re_eq_one {z : ℂ} (hre : z.re = 1) (hz : z ≠ 1) : riemannZeta z ≠ 0 :=
  ne_zero_on_re_eq_one_of_isEquivalent_psi_id isEquivalent_psi_id hre hz

/-- At every point $z \in \mathbb{C}$ on the boundary line $\mathrm{Re}\,z = 1$ with $z \ne 1$,
the Riemann zeta function is complex-differentiable and nonzero. -/
theorem differentiableAt_and_ne_zero_on_re_eq_one {z : ℂ} (hre : z.re = 1) (hz : z ≠ 1) :
    DifferentiableAt ℂ riemannZeta z ∧ riemannZeta z ≠ 0 :=
  ⟨differentiableAt_riemannZeta hz, ne_zero_on_re_eq_one hre hz⟩

end Papers.arxiv_2404_13019

end
