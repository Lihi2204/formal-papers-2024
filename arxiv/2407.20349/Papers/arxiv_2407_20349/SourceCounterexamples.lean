module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20349.A2Example
public import Papers.arxiv_2407_20349.ComparisonTypeA
public import Papers.arxiv_2407_20349.ComparisonTypeBInverse

import PaperLib.Analysis.SpecialFunctions.ComplexTrilogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Source Discrepancy Counterexamples for `arXiv:2407.20349v1`

Formal, zero-`sorry` counterexamples on canonical paper-domain carriers establishing each minor
typographical discrepancy documented in `Papers/arxiv_2407_20349/README.md` (`## Formalization
Notes`), together with a re-export of `anTrig_sc2_kappa_zero_counterexample`:
* Section 1 (`\eqref{eqn.intro.eg}`): the printed $+(\hat{x}^1)^2\hat{x}^2$ sign violates both
  the Legendre-transform Hessian identity (at `![1, 1]`) and the generalized WDVV equations with
  respect to `a2Metric` (at `![0, ((Real.log 2 / 3 : ℝ) : ℂ)]`).
* Section 3 (`\label{thm: Bn rat xinv}` and Lemma 3.2 proof): `(e^{2u}-1)/(e^{2u}+1) = \tanh u`,
  so the printed `Complex.coth` formula fails at `bnRatWitness (n := 2) 0`.
* Section 4 (`\eqref{eqn.Antrig.Vsum3}` in the proof of Lemma 4.2): the printed $\delta_{krs} c$
  term omits the factor $m_k$ (counterexample for `m 0 = 2`, `c = 1`).
* Section 4 (`\label{thm: An trig B-1}`, Lemma 4.4): non-singularity of $\eta$ at `n = 1` does
  not imply `b * M + c ≠ 0`, so the formula `A⁻¹` (`\eqref{eqn: An trig A-1}`) and inverse
  expression `\eqref{eqn: An trig B-1}` divide by zero when `n = 1, m = ![1], a = 1, b = 1, c = -1`.
* Section 4 (`\label{thm.Antrig.sc2}`, Theorem 4.8): re-exports
  `anTrig_sc2_kappa_zero_counterexample`.
* Section 5.1 (Theorem 5.1 `\eqref{eqn.Anrat2trig.F2Frel}` and `main.tex` line 1079):
  $b M + c = -2 k_\gamma \neq k_\gamma$ when $k_\gamma \neq 0$, and the comparison identity holds
  only up to a nonzero quadratic polynomial (verified on `anRat2TrigStrip` at `n = 2`).
* Section 5.2 (`\label{thm: B2BC}` and `\label{thm: BC2B}`, Theorems 5.2 and 5.3): exact
  equality without a nonzero quadratic gauge polynomial fails inside the open regularity domains
  `b2bcDomain` and `bc2bDomain`, and the reconstructed $B_n$ parameter `bc2bK0` vanishes unless
  $r - 2q + 4s \neq 0$.

## Main declarations

* `Papers.arxiv_2407_20349.a2PrintedPotential`
* `Papers.arxiv_2407_20349.a2Printed_hessian_counterexample`
* `Papers.arxiv_2407_20349.a2Printed_wdvv_counterexample`
* `Papers.arxiv_2407_20349.bnRat_printed_coth_counterexample`
* `Papers.arxiv_2407_20349.anTrig_cubic_sum_printed_counterexample`
* `Papers.arxiv_2407_20349.anTrig_det_nonsing_bM_add_c_zero_counterexample`
* `Papers.arxiv_2407_20349.anTrig_sc2_kappa_zero_counterexample'`
* `Papers.arxiv_2407_20349.anRat2Trig_bM_add_c_ne_kGamma`
* `Papers.arxiv_2407_20349.anRat2Trig_exact_eq_counterexample`
* `Papers.arxiv_2407_20349.b2bc_exact_eq_counterexample`
* `Papers.arxiv_2407_20349.bc2b_exact_eq_counterexample`
* `Papers.arxiv_2407_20349.bc2bK0_vanishes_counterexample`

## Source correspondence

Corresponds to `main.tex` lines 148, 367–403, 454, 581, 624–650,
942–956, 1009, 1079, 1129, and 1185.

## Formalization notes

See the module summary above and `Papers/arxiv_2407_20349/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set TauCeti
open scoped ContDiff Topology

section SourceCounterexamples

/-! ### Section 1: Printed $+(\hat{x}^1)^2 \hat{x}^2$ Sign in `\eqref{eqn.intro.eg}` -/

/-- Literal printed expression in `\eqref{eqn.intro.eg}` (`main.tex` line 148), with
`+(\hat{x}^1)^2 \hat{x}^2` instead of `-(\hat{x}^1)^2 \hat{x}^2`. -/
noncomputable def a2PrintedPotential (hx : Fin 2 → ℂ) : ℂ :=
  a2LegendrePotential hx + 2 * hx 0 ^ 2 * hx 1

/-- Definitional unfolding of `a2PrintedPotential`. -/
theorem a2PrintedPotential_def (hx : Fin 2 → ℂ) :
    a2PrintedPotential hx = a2LegendrePotential hx + 2 * hx 0 ^ 2 * hx 1 := by
  rfl

private lemma partialDeriv_two_mul_sq_mul (r : Fin 2) (hx : Fin 2 → ℂ) :
    partialDeriv r (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2 * y 1) hx =
      if r = 0 then 4 * hx 0 * hx 1 else 2 * hx 0 ^ 2 := by
  let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have h0 := P0.hasFDerivAt (x := hx)
  have h1 := P1.hasFDerivAt (x := hx)
  have hsq : HasFDerivAt (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2) ((4 * hx 0) • P0) hx := by
    have h := (h0.pow 2).const_mul (2 : ℂ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
    ext v; simp [P0]; ring
  have hprod : HasFDerivAt (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2 * y 1)
      (((hx 1 * (4 * hx 0)) • P0) + ((2 * hx 0 ^ 2) • P1)) hx := by
    have h := hsq.mul h1
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
    ext v; simp [P0, P1, ContinuousLinearMap.proj_apply]; ring
  rw [hasFDerivAt_partialDeriv_eq hprod]
  fin_cases r <;> simp [P0, P1, ContinuousLinearMap.proj_apply]; ring

private lemma contDiffAt_a2LegendrePotential_of_slit {hx : Fin 2 → ℂ}
    (hhx : 1 - Complex.exp (-3 * hx 1) ∈ Complex.slitPlane) :
    ContDiffAt ℂ 3 a2LegendrePotential hx := by
  have hpoly : (fun y : Fin 2 → ℂ ↦
      (2 / 3 : ℂ) * y 0 ^ 3 - y 0 ^ 2 * y 1 + 2 * y 0 * y 1 ^ 2 - (1 / 3 : ℂ) * y 1 ^ 3 -
        (1 / 2 : ℂ) * y 1 ^ 3) +
      (fun y : Fin 2 → ℂ ↦ (8 / 9 : ℂ) * Complex.cothPotential ((3 / 2 : ℂ) * y 1)) =
      a2LegendrePotential := by
    ext y
    simp only [Pi.add_apply, a2LegendrePotential_def, Complex.cothPotential_def,
      show -2 * ((3 / 2 : ℂ) * y 1) = -3 * y 1 by ring]
    ring
  rw [← hpoly]
  have h0 : ContDiffAt ℂ 3 (fun y : Fin 2 → ℂ ↦ y 0) hx := contDiffAt_apply ℂ _ 0 hx
  have h1 : ContDiffAt ℂ 3 (fun y : Fin 2 → ℂ ↦ y 1) hx := contDiffAt_apply ℂ _ 1 hx
  have hhx' : 1 - Complex.exp (-2 * ((3 / 2 : ℂ) * hx 1)) ∈ Complex.slitPlane := by
    simpa [show -2 * ((3 / 2 : ℂ) * hx 1) = -3 * hx 1 by ring] using hhx
  refine ContDiffAt.add ?_ ?_
  · exact ((((contDiffAt_const.mul (h0.pow 3)).sub ((h0.pow 2).mul h1)).add
      ((contDiffAt_const.mul h0).mul (h1.pow 2))).sub
      (contDiffAt_const.mul (h1.pow 3))).sub
      (contDiffAt_const.mul (h1.pow 3))
  · exact contDiffAt_const.mul
      ((Complex.contDiffAt_cothPotential hhx').comp hx (contDiffAt_const.mul h1))

private lemma a2LegendrePotential_secondPartial_local {hx : Fin 2 → ℂ}
    (hhx : 1 - Complex.exp (-3 * hx 1) ∈ Complex.slitPlane) (r s : Fin 2) :
    secondPartial r s a2LegendrePotential hx =
      (if r = s then
        4 * hx 0 - 2 * hx 1 +
          (if r = 1 then 2 * Complex.log (1 - Complex.exp (-3 * hx 1)) else 0)
      else -2 * hx 0 + 4 * hx 1) := by
  let L1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
  have heq : a2LegendrePotential =
      fun y : Fin 2 → ℂ ↦
        ((2 / 3 : ℂ) * y 0 ^ 3 - y 0 ^ 2 * y 1 + 2 * y 0 * y 1 ^ 2 -
          (5 / 6 : ℂ) * y 1 ^ 3) +
          ((8 / 9 : ℂ) * Complex.cothPotential ((3 / 2 : ℂ) * (L1 y + 0))) := by
    ext y
    simp only [L1, LinearMap.proj_apply, add_zero, a2LegendrePotential_def,
      Complex.cothPotential_def, show -2 * ((3 / 2 : ℂ) * y 1) = -3 * y 1 by ring]
    ring
  let g : ℂ → ℂ := fun w ↦ (8 / 9 : ℂ) * Complex.cothPotential ((3 / 2 : ℂ) * w)
  have h1e : L1 hx + 0 = hx 1 := by simp [L1]
  have hhx' : 1 - Complex.exp (-2 * ((3 / 2 : ℂ) * (L1 hx + 0))) ∈ Complex.slitPlane := by
    simpa [h1e, show -2 * ((3 / 2 : ℂ) * hx 1) = -3 * hx 1 by ring] using hhx
  have hg_cont : ContDiffAt ℂ 2 g (L1 hx + 0) :=
    contDiffAt_const.mul ((Complex.contDiffAt_cothPotential hhx').comp (L1 hx + 0)
      (contDiffAt_const.mul contDiffAt_id))
  have h0 : ContDiffAt ℂ 2 (fun y : Fin 2 → ℂ ↦ y 0) hx := contDiffAt_apply ℂ _ 0 hx
  have h1 : ContDiffAt ℂ 2 (fun y : Fin 2 → ℂ ↦ y 1) hx := contDiffAt_apply ℂ _ 1 hx
  have hp_cont : ContDiffAt ℂ 2
      (fun y : Fin 2 → ℂ ↦ (2 / 3 : ℂ) * y 0 ^ 3 - y 0 ^ 2 * y 1 + 2 * y 0 * y 1 ^ 2 -
        (5 / 6 : ℂ) * y 1 ^ 3) hx :=
    (((contDiffAt_const.mul (h0.pow 3)).sub ((h0.pow 2).mul h1)).add
      ((contDiffAt_const.mul h0).mul (h1.pow 2))).sub (contDiffAt_const.mul (h1.pow 3))
  have hg_d1 : ∀ w : ℂ, 1 - Complex.exp (-3 * w) ∈ Complex.slitPlane →
      HasDerivAt g ((3 / 2 : ℂ) * w ^ 2 +
        (2 / 3 : ℂ) * TauCeti.Polylog.polylog 2 (Complex.exp (-3 * w))) w := fun w hw ↦ by
    have hw' : 1 - Complex.exp (-2 * ((3 / 2 : ℂ) * w)) ∈ Complex.slitPlane := by
      simpa [show -2 * ((3 / 2 : ℂ) * w) = -3 * w by ring] using hw
    have hd := ((Complex.hasDerivAt_cothPotential hw').comp w
      (by simpa using (hasDerivAt_id w).const_mul (3 / 2 : ℂ) :
        HasDerivAt (fun z : ℂ ↦ (3 / 2 : ℂ) * z) (3 / 2) w)).const_mul (8 / 9 : ℂ)
    refine hd.congr_deriv ?_
    rw [show -2 * ((3 / 2 : ℂ) * w) = -3 * w by ring]; ring
  have hg_d2 : deriv (deriv g) (L1 hx + 0) =
      3 * hx 1 + 2 * Complex.log (1 - Complex.exp (-3 * hx 1)) := by
    have hopen : IsOpen {w : ℂ | 1 - Complex.exp (-3 * w) ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage
        (continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hw : 1 - Complex.exp (-3 * (L1 hx + 0)) ∈ Complex.slitPlane := by simpa [h1e] using hhx
    have hev : deriv g =ᶠ[𝓝 (L1 hx + 0)] fun w : ℂ ↦
        (3 / 2 : ℂ) * w ^ 2 + (2 / 3 : ℂ) * TauCeti.Polylog.polylog 2 (Complex.exp (-3 * w)) := by
      filter_upwards [hopen.mem_nhds hw] with w hw'
      exact (hg_d1 w hw').deriv
    have hpl := (TauCeti.Polylog.hasDerivAt_polylog_two_exp hw).comp (L1 hx + 0)
      (by simpa using (hasDerivAt_id (L1 hx + 0)).const_mul (-3 : ℂ) :
        HasDerivAt (fun z : ℂ ↦ -3 * z) (-3) (L1 hx + 0))
    have hd2 := (((((hasDerivAt_id (L1 hx + 0)).pow 2).const_mul (3 / 2 : ℂ)).add
      (hpl.const_mul (2 / 3 : ℂ))).congr_of_eventuallyEq hev).deriv
    rw [hd2, h1e]; simp; ring
  have hp_sec : secondPartial r s
      (fun y : Fin 2 → ℂ ↦ (2 / 3 : ℂ) * y 0 ^ 3 - y 0 ^ 2 * y 1 + 2 * y 0 * y 1 ^ 2 -
        (5 / 6 : ℂ) * y 1 ^ 3) hx =
      if r = s then (if r = 0 then 4 * hx 0 - 2 * hx 1 else 4 * hx 0 - 5 * hx 1)
      else -2 * hx 0 + 4 * hx 1 := by
    have hfp : ∀ y : Fin 2 → ℂ, partialDeriv s
        (fun z : Fin 2 → ℂ ↦ (2 / 3 : ℂ) * z 0 ^ 3 - z 0 ^ 2 * z 1 + 2 * z 0 * z 1 ^ 2 -
          (5 / 6 : ℂ) * z 1 ^ 3) y =
        if s = 0 then 2 * y 0 ^ 2 - 2 * y 0 * y 1 + 2 * y 1 ^ 2
        else -y 0 ^ 2 + 4 * y 0 * y 1 - (5 / 2 : ℂ) * y 1 ^ 2 := fun y ↦ by
      let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
      let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
      have ha := P0.hasFDerivAt (x := y); have hb := P1.hasFDerivAt (x := y)
      have hfd : HasFDerivAt
          (fun z : Fin 2 → ℂ ↦ (2 / 3 : ℂ) * z 0 ^ 3 - z 0 ^ 2 * z 1 + 2 * z 0 * z 1 ^ 2 -
            (5 / 6 : ℂ) * z 1 ^ 3)
          ((2 * y 0 ^ 2 - 2 * y 0 * y 1 + 2 * y 1 ^ 2) • P0 +
            (-y 0 ^ 2 + 4 * y 0 * y 1 - (5 / 2 : ℂ) * y 1 ^ 2) • P1) y :=
        (((((ha.pow 3).const_mul (2 / 3 : ℂ)).sub ((ha.pow 2).mul hb)).add
          ((ha.mul (hb.pow 2)).const_mul (2 : ℂ))).sub
          ((hb.pow 3).const_mul (5 / 6 : ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [P0, P1]; ring) |>.congr_fderiv
          (by ext v; simp [P0, P1]; ring)
      rw [hasFDerivAt_partialDeriv_eq hfd]; fin_cases s <;> simp [P0, P1]
    rw [secondPartial_def, funext hfp]
    let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
    have ha := P0.hasFDerivAt (x := hx); have hb := P1.hasFDerivAt (x := hx)
    fin_cases s
    · have hfn : (fun x : Fin 2 → ℂ ↦
          if (0 : Fin 2) = 0 then 2 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2
          else -x 0 ^ 2 + 4 * x 0 * x 1 - 5 / 2 * x 1 ^ 2) =
          fun z : Fin 2 → ℂ ↦ 2 * z 0 ^ 2 - 2 * z 0 * z 1 + 2 * z 1 ^ 2 := by ext; simp
      change partialDeriv r (fun x ↦ if (0 : Fin 2) = 0 then _ else _) hx = _
      rw [hfn]
      have hf : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 2 * z 0 ^ 2 - 2 * z 0 * z 1 + 2 * z 1 ^ 2)
          ((4 * hx 0 - 2 * hx 1) • P0 + (-2 * hx 0 + 4 * hx 1) • P1) hx :=
        (((((ha.pow 2).const_mul (2 : ℂ)).sub ((ha.const_mul (2 : ℂ)).mul hb)).add
          ((hb.pow 2).const_mul (2 : ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [P0, P1])).congr_fderiv
          (by ext v; simp [P0, P1]; ring)
      rw [hasFDerivAt_partialDeriv_eq hf]; fin_cases r <;> simp [P0, P1]
    · have hfn : (fun x : Fin 2 → ℂ ↦
          if (1 : Fin 2) = 0 then 2 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2
          else -x 0 ^ 2 + 4 * x 0 * x 1 - 5 / 2 * x 1 ^ 2) =
          fun z : Fin 2 → ℂ ↦ -z 0 ^ 2 + 4 * z 0 * z 1 - 5 / 2 * z 1 ^ 2 := by ext; simp
      change partialDeriv r (fun x ↦ if (1 : Fin 2) = 0 then _ else _) hx = _
      rw [hfn]
      have hf : HasFDerivAt
          (fun z : Fin 2 → ℂ ↦ -z 0 ^ 2 + 4 * z 0 * z 1 - (5 / 2 : ℂ) * z 1 ^ 2)
          ((-2 * hx 0 + 4 * hx 1) • P0 + (4 * hx 0 - 5 * hx 1) • P1) hx :=
        ((((ha.pow 2).neg.add ((ha.const_mul (4 : ℂ)).mul hb)).sub
          ((hb.pow 2).const_mul (5 / 2 : ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [P0, P1])).congr_fderiv
          (by ext v; simp [P0, P1]; ring)
      rw [hasFDerivAt_partialDeriv_eq hf]; fin_cases r <;> simp [P0, P1]
  rw [heq, secondPartial_add hp_cont (contDiffAt_comp_linear L1 0 hg_cont),
    secondPartial_comp_linear L1 0 hg_cont, hg_d2, hp_sec]
  fin_cases r <;> fin_cases s <;> simp [L1]; ring

/-- At $\hat{x} = (1, 1)$, the $(0, 1)$-partial derivative of the printed expression
`\eqref{eqn.intro.eg}` (`a2PrintedPotential`) differs from `secondPartial 0 1 a2LegendrePotential
![1, 1]` by $4 \neq 0$, showing that the printed $+$ sign fails Dubrovin's Legendre
second-partial identity. -/
theorem a2Printed_hessian_counterexample :
    (1 - Complex.exp (-3 * (![1, 1] : Fin 2 → ℂ) 1) ∈ Complex.slitPlane) ∧
      secondPartial 0 1 a2PrintedPotential ![1, 1] ≠
        secondPartial 0 1 a2LegendrePotential ![1, 1] := by
  have hre : 0 < (1 - Complex.exp (-3 * (![1, 1] : Fin 2 → ℂ) 1)).re := by
    rw [show -3 * (![1, 1] : Fin 2 → ℂ) 1 = ((-3 : ℝ) : ℂ) by norm_num,
      Complex.sub_re, Complex.one_re, ← Complex.ofReal_exp, Complex.ofReal_re]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 : ℝ) < 0)]
  have hsl : 1 - Complex.exp (-3 * (![1, 1] : Fin 2 → ℂ) 1) ∈ Complex.slitPlane := Or.inl hre
  have hcontF := contDiffAt_a2LegendrePotential_of_slit hsl
  have h0 : ContDiffAt ℂ 2 (fun y : Fin 2 → ℂ ↦ y 0) ![1, 1] := contDiffAt_apply ℂ _ 0 ![1, 1]
  have h1 : ContDiffAt ℂ 2 (fun y : Fin 2 → ℂ ↦ y 1) ![1, 1] := contDiffAt_apply ℂ _ 1 ![1, 1]
  have hcontQ : ContDiffAt ℂ 2 (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2 * y 1) ![1, 1] :=
    (contDiffAt_const.mul (h0.pow 2)).mul h1
  have hdiff : secondPartial 0 1 a2PrintedPotential ![1, 1] =
      secondPartial 0 1 a2LegendrePotential ![1, 1] + 4 := by
    rw [show a2PrintedPotential = fun y ↦ a2LegendrePotential y + 2 * y 0 ^ 2 * y 1 from
        funext a2PrintedPotential_def,
      secondPartial_add (hcontF.of_le (by norm_num)) hcontQ]
    congr 1
    rw [secondPartial_def, funext (partialDeriv_two_mul_sq_mul 1)]
    simp only [Fin.reduceEq, ↓reduceIte]
    let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    have hsq : HasFDerivAt (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2) ((4 * (![1, 1] : Fin 2 → ℂ) 0) • P0)
        ![1, 1] := by
      have h := ((P0.hasFDerivAt (x := ![1, 1])).pow 2).const_mul (2 : ℂ)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
      ext v; simp [P0]; ring
    rw [hasFDerivAt_partialDeriv_eq hsq]; simp [P0]
  refine ⟨hsl, ?_⟩
  rw [hdiff]
  intro h
  have h4 : (4 : ℂ) = 0 := by linear_combination h
  norm_num at h4

private lemma thirdPartial_two_mul_sq_mul (k r s : Fin 2) (hx : Fin 2 → ℂ) :
    thirdPartial k r s (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2 * y 1) hx =
      if (k = 0 ∧ r = 0 ∧ s = 1) ∨ (k = 0 ∧ r = 1 ∧ s = 0) ∨ (k = 1 ∧ r = 0 ∧ s = 0)
      then 4 else 0 := by
  have hp1 : secondPartial r s (fun z : Fin 2 → ℂ ↦ 2 * z 0 ^ 2 * z 1) =
      fun y ↦ partialDeriv r (fun z : Fin 2 → ℂ ↦
        if s = 0 then 4 * z 0 * z 1 else 2 * z 0 ^ 2) y := by
    ext y; rw [secondPartial_def, funext (partialDeriv_two_mul_sq_mul s)]
  rw [thirdPartial_def, hp1]
  by_cases hs : s = 0
  · subst hs; simp only [↓reduceIte]
    have hp2 : ∀ y : Fin 2 → ℂ, partialDeriv r (fun z : Fin 2 → ℂ ↦ 4 * z 0 * z 1) y =
        if r = 0 then 4 * y 1 else 4 * y 0 := fun y ↦ by
      let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
      let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
      have hpr : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 4 * z 0 * z 1)
          ((4 * y 1) • P0 + (4 * y 0) • P1) y := by
        have h := (((P0.hasFDerivAt (x := y)).const_mul (4 : ℂ)).mul (P1.hasFDerivAt (x := y)))
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp [P0, P1])).congr_fderiv ?_
        ext v; simp [P0, P1, ContinuousLinearMap.proj_apply]; ring
      rw [hasFDerivAt_partialDeriv_eq hpr]
      fin_cases r <;> simp [P0, P1, ContinuousLinearMap.proj_apply]
    rw [funext hp2]
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte]
      let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
      have hfd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 4 * z 1) ((4 : ℂ) • P1) hx := by
        have h := (P1.hasFDerivAt (x := hx)).const_mul (4 : ℂ)
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [P1])
      rw [hasFDerivAt_partialDeriv_eq hfd]
      fin_cases k <;> simp [P1]
    · have hr1 : r = 1 := by fin_cases r <;> simp_all
      subst hr1; simp only [Fin.reduceEq, ↓reduceIte]
      let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
      have hfd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 4 * z 0) ((4 : ℂ) • P0) hx := by
        have h := (P0.hasFDerivAt (x := hx)).const_mul (4 : ℂ)
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [P0])
      rw [hasFDerivAt_partialDeriv_eq hfd]
      fin_cases k <;> simp [P0]
  · have hs1 : s = 1 := by fin_cases s <;> simp_all
    subst hs1; simp only [Fin.reduceEq, ↓reduceIte]
    have hp2 : ∀ y : Fin 2 → ℂ, partialDeriv r (fun z : Fin 2 → ℂ ↦ 2 * z 0 ^ 2) y =
        if r = 0 then 4 * y 0 else 0 := fun y ↦ by
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte]
        let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
        have hsq : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 2 * z 0 ^ 2) ((4 * y 0) • P0) y := by
          have h := ((P0.hasFDerivAt (x := y)).pow 2).const_mul (2 : ℂ)
          refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ rfl)).congr_fderiv ?_
          ext v; simp [P0]; ring
        rw [hasFDerivAt_partialDeriv_eq hsq]; simp [P0]
      · have hr1 : r = 1 := by fin_cases r <;> simp_all
        subst hr1; simp only [Fin.reduceEq, ↓reduceIte]
        let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
        have hfd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 2 * z 0 ^ 2) ((4 * y 0) • P0) y := by
          have h := ((P0.hasFDerivAt (x := y)).pow 2).const_mul (2 : ℂ)
          refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ rfl)).congr_fderiv ?_
          ext v; simp [P0]; ring
        rw [hasFDerivAt_partialDeriv_eq hfd]; simp [P0]
    rw [funext hp2]
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte]
      let P0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
      have hfd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 4 * z 0) ((4 : ℂ) • P0) hx := by
        have h := (P0.hasFDerivAt (x := hx)).const_mul (4 : ℂ)
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [P0])
      rw [hasFDerivAt_partialDeriv_eq hfd]
      fin_cases k <;> simp [P0]
    · have hr1 : r = 1 := by fin_cases r <;> simp_all
      subst hr1; simp only [Fin.reduceEq, ↓reduceIte, partialDeriv_const]
      fin_cases k <;> simp

/-- The literal printed `\eqref{eqn.intro.eg}` (`a2PrintedPotential`) fails the generalized WDVV
equations `SatisfiesWDVVAt _ a2Metric ![0, ((Real.log 2 / 3 : ℝ) : ℂ)]` on the regular target
domain of $S_1$. -/
theorem a2Printed_wdvv_counterexample :
    let x0 : Fin 2 → ℂ := ![0, ((Real.log 2 / 3 : ℝ) : ℂ)]
    (1 - Complex.exp (-3 * x0 1) ∈ Complex.slitPlane) ∧
      ¬ SatisfiesWDVVAt a2PrintedPotential a2Metric x0 := by
  intro x0
  have hexp : Complex.exp (-3 * x0 1) = (1 / 2 : ℂ) := by
    have harg : -3 * x0 1 = ((-Real.log 2 : ℝ) : ℂ) := by
      simp only [x0, Matrix.cons_val_one]; push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsl : 1 - Complex.exp (-3 * x0 1) ∈ Complex.slitPlane := by
    rw [hexp]; exact Or.inl (by norm_num)
  refine ⟨hsl, fun hwdvv ↦ ?_⟩
  have h01 := ((satisfiesWDVVAt_def _ _ _).mp hwdvv).2 0 1
  have hcontF := contDiffAt_a2LegendrePotential_of_slit hsl
  have h0c : ContDiffAt ℂ 3 (fun y : Fin 2 → ℂ ↦ y 0) x0 := contDiffAt_apply ℂ _ 0 x0
  have h1c : ContDiffAt ℂ 3 (fun y : Fin 2 → ℂ ↦ y 1) x0 := contDiffAt_apply ℂ _ 1 x0
  have hcontQ : ContDiffAt ℂ 3 (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2 * y 1) x0 :=
    (contDiffAt_const.mul (h0c.pow 2)).mul h1c
  have h3split : ∀ k r s : Fin 2,
      thirdDerivMatrix a2PrintedPotential k x0 r s =
        thirdDerivMatrix a2LegendrePotential k x0 r s +
          thirdPartial k r s (fun y : Fin 2 → ℂ ↦ 2 * y 0 ^ 2 * y 1) x0 := fun k r s ↦ by
    rw [thirdDerivMatrix_apply, thirdDerivMatrix_apply,
      show a2PrintedPotential = fun y ↦ a2LegendrePotential y + 2 * y 0 ^ 2 * y 1 from
        funext a2PrintedPotential_def,
      thirdPartial_add hcontF hcontQ]
  have hopen : IsOpen {hx : Fin 2 → ℂ | 1 - Complex.exp (-3 * hx 1) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_apply 1))))
  have hev_sec : ∀ r s : Fin 2, secondPartial r s a2LegendrePotential =ᶠ[𝓝 x0]
      fun y : Fin 2 → ℂ ↦
        if r = s then
          4 * y 0 - 2 * y 1 + (if r = 1 then 2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0)
        else -2 * y 0 + 4 * y 1 := fun r s ↦ by
    filter_upwards [hopen.mem_nhds hsl] with y hy
    rw [a2LegendrePotential_secondPartial_local hy r s]
  have hF0_true : thirdDerivMatrix a2LegendrePotential 0 x0 = a2Metric := by
    ext r s
    rw [thirdDerivMatrix_apply, thirdPartial_def]
    have hpd := (eventuallyEq_partialDeriv (hev_sec r s) 0).eq_of_nhds
    rw [hpd]
    fin_cases r <;> fin_cases s
    · have hfn : (fun y : Fin 2 → ℂ ↦
          if ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) then
            4 * y 0 - 2 * y 1 + if ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = 1 then
              2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0
          else -2 * y 0 + 4 * y 1) = fun y ↦ 4 * y 0 - 2 * y 1 := by ext; simp
      rw [hfn, a2Metric_apply]
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
          (x := x0)).const_mul (4 : ℂ) |>.sub
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt
          (x := x0)).const_mul (2 : ℂ))
      rw [hasFDerivAt_partialDeriv_eq (h.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp))]
      simp
    · have hfn : (fun y : Fin 2 → ℂ ↦
          if ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) then
            4 * y 0 - 2 * y 1 + if ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = 1 then
              2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0
          else -2 * y 0 + 4 * y 1) = fun y ↦ -2 * y 0 + 4 * y 1 := by ext; simp
      rw [hfn, a2Metric_apply]
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
          (x := x0)).const_mul (-2 : ℂ) |>.add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt
          (x := x0)).const_mul (4 : ℂ))
      rw [hasFDerivAt_partialDeriv_eq (h.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp))]
      simp
    · have hfn : (fun y : Fin 2 → ℂ ↦
          if ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) then
            4 * y 0 - 2 * y 1 + if ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = 1 then
              2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0
          else -2 * y 0 + 4 * y 1) = fun y ↦ -2 * y 0 + 4 * y 1 := by ext; simp
      rw [hfn, a2Metric_apply]
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
          (x := x0)).const_mul (-2 : ℂ) |>.add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt
          (x := x0)).const_mul (4 : ℂ))
      rw [hasFDerivAt_partialDeriv_eq (h.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp))]
      simp
    · have hfn : (fun y : Fin 2 → ℂ ↦
          if ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) then
            4 * y 0 - 2 * y 1 + if ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = 1 then
              2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0
          else -2 * y 0 + 4 * y 1) =
          fun y ↦ 4 * y 0 - 2 * y 1 + 2 * Complex.log (1 - Complex.exp (-3 * y 1)) := by ext; simp
      rw [hfn, a2Metric_apply]
      let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
      have hlog : HasFDerivAt
          (fun y : Fin 2 → ℂ ↦ 4 * y 0 - 2 * y 1 + 2 * Complex.log (1 - Complex.exp (-3 * y 1)))
          ((4 : ℂ) • ContinuousLinearMap.proj 0 +
            (-2 + 6 * Complex.exp (-3 * x0 1) / (1 - Complex.exp (-3 * x0 1))) • P1) x0 := by
        have hlin := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
          (x := x0)).const_mul (4 : ℂ) |>.sub ((P1.hasFDerivAt (x := x0)).const_mul (2 : ℂ))
        have harg : HasFDerivAt (fun y : Fin 2 → ℂ ↦ 1 - Complex.exp (-3 * y 1))
            ((3 * Complex.exp (-3 * x0 1)) • P1) x0 := by
          have hexp' : HasFDerivAt (fun y : Fin 2 → ℂ ↦ Complex.exp (-3 * y 1))
              ((-3 * Complex.exp (-3 * x0 1)) • P1) x0 := by
            have h := ((Complex.hasDerivAt_exp (-3 * x0 1)).comp_hasFDerivAt x0
              ((P1.hasFDerivAt (x := x0)).const_mul (-3 : ℂ)))
            refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
            ext v; simp [P1]; ring
          refine ((hasFDerivAt_const (1 : ℂ) x0).sub hexp').congr_fderiv ?_
          ext v; simp [P1]
        have hcomp := (((Complex.hasStrictDerivAt_log hsl).hasDerivAt).comp_hasFDerivAt x0
          harg).const_mul (2 : ℂ)
        refine (hlin.add hcomp).congr_fderiv ?_
        ext v; simp [P1]; ring
      rw [hasFDerivAt_partialDeriv_eq hlog]; simp [P1]
  have hF1_true : thirdDerivMatrix a2LegendrePotential 1 x0 =
      Matrix.of ![![-2, 4], ![4, 4]] := by
    ext r s
    rw [thirdDerivMatrix_apply, thirdPartial_def]
    have hpd := (eventuallyEq_partialDeriv (hev_sec r s) 1).eq_of_nhds
    rw [hpd]
    fin_cases r <;> fin_cases s
    · have hfn : (fun y : Fin 2 → ℂ ↦
          if ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) then
            4 * y 0 - 2 * y 1 + if ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = 1 then
              2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0
          else -2 * y 0 + 4 * y 1) = fun y ↦ 4 * y 0 - 2 * y 1 := by ext; simp
      rw [hfn]
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
          (x := x0)).const_mul (4 : ℂ) |>.sub
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt
          (x := x0)).const_mul (2 : ℂ))
      rw [hasFDerivAt_partialDeriv_eq (h.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp))]
      simp
    · have hfn : (fun y : Fin 2 → ℂ ↦
          if ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) then
            4 * y 0 - 2 * y 1 + if ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) = 1 then
              2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0
          else -2 * y 0 + 4 * y 1) = fun y ↦ -2 * y 0 + 4 * y 1 := by ext; simp
      rw [hfn]
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
          (x := x0)).const_mul (-2 : ℂ) |>.add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt
          (x := x0)).const_mul (4 : ℂ))
      rw [hasFDerivAt_partialDeriv_eq (h.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp))]
      simp
    · have hfn : (fun y : Fin 2 → ℂ ↦
          if ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩) then
            4 * y 0 - 2 * y 1 + if ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = 1 then
              2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0
          else -2 * y 0 + 4 * y 1) = fun y ↦ -2 * y 0 + 4 * y 1 := by ext; simp
      rw [hfn]
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
          (x := x0)).const_mul (-2 : ℂ) |>.add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt
          (x := x0)).const_mul (4 : ℂ))
      rw [hasFDerivAt_partialDeriv_eq (h.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp))]
      simp
    · have hfn : (fun y : Fin 2 → ℂ ↦
          if ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) then
            4 * y 0 - 2 * y 1 + if ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) = 1 then
              2 * Complex.log (1 - Complex.exp (-3 * y 1)) else 0
          else -2 * y 0 + 4 * y 1) =
          fun y ↦ 4 * y 0 - 2 * y 1 + 2 * Complex.log (1 - Complex.exp (-3 * y 1)) := by ext; simp
      rw [hfn]
      let P1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
      have hlog : HasFDerivAt
          (fun y : Fin 2 → ℂ ↦ 4 * y 0 - 2 * y 1 + 2 * Complex.log (1 - Complex.exp (-3 * y 1)))
          ((4 : ℂ) • ContinuousLinearMap.proj 0 +
            (-2 + 6 * Complex.exp (-3 * x0 1) / (1 - Complex.exp (-3 * x0 1))) • P1) x0 := by
        have hlin := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
          (x := x0)).const_mul (4 : ℂ) |>.sub ((P1.hasFDerivAt (x := x0)).const_mul (2 : ℂ))
        have harg : HasFDerivAt (fun y : Fin 2 → ℂ ↦ 1 - Complex.exp (-3 * y 1))
            ((3 * Complex.exp (-3 * x0 1)) • P1) x0 := by
          have hexp' : HasFDerivAt (fun y : Fin 2 → ℂ ↦ Complex.exp (-3 * y 1))
              ((-3 * Complex.exp (-3 * x0 1)) • P1) x0 := by
            have h := ((Complex.hasDerivAt_exp (-3 * x0 1)).comp_hasFDerivAt x0
              ((P1.hasFDerivAt (x := x0)).const_mul (-3 : ℂ)))
            refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
            ext v; simp [P1]; ring
          refine ((hasFDerivAt_const (1 : ℂ) x0).sub hexp').congr_fderiv ?_
          ext v; simp [P1]
        have hcomp := (((Complex.hasStrictDerivAt_log hsl).hasDerivAt).comp_hasFDerivAt x0
          harg).const_mul (2 : ℂ)
        refine (hlin.add hcomp).congr_fderiv ?_
        ext v; simp [P1]; ring
      rw [hasFDerivAt_partialDeriv_eq hlog]
      simp only [P1, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        add_apply, smul_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero,
        zero_add, Matrix.of_apply]
      rw [hexp]
      norm_num
  have hinv : a2Metric⁻¹ =
      Matrix.of ![![(1 / 3 : ℂ), (1 / 6 : ℂ)], ![(1 / 6 : ℂ), (1 / 3 : ℂ)]] := by
    rw [Matrix.inv_eq_right_inv]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, a2Metric_apply] <;> norm_num
  have hF0_pr : thirdDerivMatrix a2PrintedPotential 0 x0 = Matrix.of ![![4, 2], ![2, 4]] := by
    ext r s
    rw [h3split, hF0_true, thirdPartial_two_mul_sq_mul]
    fin_cases r <;> fin_cases s <;> simp [a2Metric_apply] <;> norm_num
  have hF1_pr : thirdDerivMatrix a2PrintedPotential 1 x0 =
      Matrix.of ![![2, 4], ![4, 4]] := by
    ext r s
    rw [h3split, hF1_true, thirdPartial_two_mul_sq_mul]
    fin_cases r <;> fin_cases s <;> simp; norm_num
  have h01_entry := congrFun (congrFun h01 0) 1
  rw [hF0_pr, hF1_pr, hinv] at h01_entry
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01_entry
  norm_num at h01_entry

/-! ### Section 3: Printed $\coth$ for $\tanh$ in Lemma 3.1 & Lemma 3.2 Proof -/

/-- Counterexample to the literal printed `\coth` formulas in Section 3
(`\label{thm: Bn rat xinv}` and `\eqref{eqn: Bn rat xinv1}`--`\eqref{eqn: Bn rat xinv2}`,
lines 367–403 and 454): at `x = bnRatWitness 0` in `bnRatDomain 0` (`n = 2`) with `k0 = 1`,
`k = ![1, 1]`, and `u = (K / k 0) * bnRatTransform k0 k 0 x 1`:
`(e^{2u}-1)/(e^{2u}+1) ≠ Complex.coth u`, so both `x 1 ≠ x 0 * Complex.coth u` and the
printed `1 - Complex.coth u ^ 2` differ from `1 - Complex.tanh u ^ 2`. -/
theorem bnRat_printed_coth_counterexample :
    let k0 : ℂ := 1
    let k : Fin 2 → ℂ := ![1, 1]
    let x : Fin 2 → ℂ := bnRatWitness 0
    let u : ℂ := (bnRatParamSum k0 k / k 0) * bnRatTransform k0 k 0 x 1
    x ∈ bnRatDomain 0 ∧
      x 1 ≠ x 0 * Complex.coth u ∧
      (Complex.exp (2 * u) - 1) / (Complex.exp (2 * u) + 1) ≠ Complex.coth u ∧
      1 - Complex.coth u ^ 2 ≠ 1 - Complex.tanh u ^ 2 := by
  intro k0 k x u
  have hx : x ∈ bnRatDomain 0 := bnRatWitness_mem_bnRatDomain 0
  have hk0 : k 0 ≠ 0 := by simp [k]
  have hK : bnRatParamSum k0 k ≠ 0 := by
    rw [bnRatParamSum_def]; norm_num [k0, k]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hinv := bnRat_coord_inv hk0 hK hne hx
  have hx0 : x 0 = 3 := by simp [x, bnRatWitness_apply]
  have hx1 : x 1 = 1 + ((1 / 8 : ℝ) : ℂ) * Complex.I := by
    simp only [x, bnRatWitness_apply, hne, ↓reduceIte]
    push_cast; norm_num
  have htanh : Complex.tanh u = (1 + ((1 / 8 : ℝ) : ℂ) * Complex.I) / 3 := by
    have ht := hinv
    change x 1 = x 0 * Complex.tanh u at ht
    rw [hx0, hx1] at ht
    linear_combination -ht / 3
  have htanh_ne : Complex.tanh u ≠ 0 := by
    intro h0
    rw [h0] at htanh
    have hre := congrArg Complex.re htanh
    norm_num at hre
  have hc0 := bnRat_cosh_transform_ne_zero hk0 hK hne hx
  have hs0 : Complex.sinh u ≠ 0 := fun hs ↦
    htanh_ne (by rw [Complex.tanh_eq_sinh_div_cosh, hs, zero_div])
  have hcoth : Complex.coth u = 3 / (1 + ((1 / 8 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.coth_def, show Complex.cosh u / Complex.sinh u = (Complex.tanh u)⁻¹ by
      rw [Complex.tanh_eq_sinh_div_cosh, inv_div], htanh, inv_div]
  have h1_prod : Complex.tanh u * Complex.coth u = 1 := by
    rw [Complex.coth_def, Complex.tanh_eq_sinh_div_cosh,
      div_mul_div_comm, mul_comm (Complex.sinh u) (Complex.cosh u),
      div_self (mul_ne_zero hc0 hs0)]
  have hcoth_ne_tanh : Complex.coth u ≠ Complex.tanh u := by
    intro heq
    have hsq : Complex.tanh u ^ 2 = 1 := by
      have h1 := h1_prod; rw [heq, ← sq] at h1; exact h1
    rw [htanh] at hsq
    have him := congrArg Complex.im hsq
    norm_num [Complex.mul_im, sq] at him
  have hexp_ratio : (Complex.exp (2 * u) - 1) / (Complex.exp (2 * u) + 1) = Complex.tanh u := by
    have h2s : 2 * Complex.exp u * Complex.sinh u = Complex.exp (2 * u) - 1 := by
      calc 2 * Complex.exp u * Complex.sinh u = Complex.exp u * (2 * Complex.sinh u) := by ring
        _ = Complex.exp u * (Complex.exp u - Complex.exp (-u)) := by rw [Complex.two_sinh]
        _ = Complex.exp (2 * u) - 1 := by
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
            two_mul]
    have h2c : 2 * Complex.exp u * Complex.cosh u = Complex.exp (2 * u) + 1 := by
      calc 2 * Complex.exp u * Complex.cosh u = Complex.exp u * (2 * Complex.cosh u) := by ring
        _ = Complex.exp u * (Complex.exp u + Complex.exp (-u)) := by rw [Complex.two_cosh]
        _ = Complex.exp (2 * u) + 1 := by
          rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
            two_mul]
    rw [Complex.tanh_eq_sinh_div_cosh, ← h2s, ← h2c]
    field_simp [Complex.exp_ne_zero u, hc0]
  refine ⟨hx, ?_, ?_, ?_⟩
  · intro heq
    have hc : Complex.coth u = Complex.tanh u := by
      have h3 : (3 : ℂ) * Complex.coth u = 3 * Complex.tanh u := by
        rw [← hx0]; linear_combination -heq + hinv
      exact mul_left_cancel₀ (by norm_num) h3
    exact hcoth_ne_tanh hc
  · rw [hexp_ratio]; exact hcoth_ne_tanh.symm
  · intro heq
    have hsq : Complex.coth u ^ 2 = Complex.tanh u ^ 2 := by linear_combination -heq
    have hmul : Complex.tanh u ^ 4 = 1 := by
      calc Complex.tanh u ^ 4 = Complex.tanh u ^ 2 * Complex.tanh u ^ 2 := by ring
        _ = Complex.tanh u ^ 2 * Complex.coth u ^ 2 := by rw [← hsq]
        _ = (Complex.tanh u * Complex.coth u) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [h1_prod]
        _ = 1 := one_pow 2
    rw [htanh] at hmul
    have him := congrArg Complex.im hmul
    norm_num [Complex.mul_im, sq, pow_succ] at him

/-! ### Section 4: Missing $m_k$ Factor in `\eqref{eqn.Antrig.Vsum3}` (Proof of Lemma 4.2) -/

/-- Counterexample showing that `\eqref{eqn.Antrig.Vsum3}` (`main.tex` line 581) in the proof of
Lemma 4.2 omits the factor $m_k$: for $n = 1$, $m_0 = 2$, $c = 1$, the actual third partial
derivative of $\frac{c}{6} \sum_i m_i y_i^3$ at $k = r = s = 0$ is $m_0 c = 2$, whereas the
printed $\delta_{krs} c$ equals $1$. -/
theorem anTrig_cubic_sum_printed_counterexample :
    let m : Fin 1 → ℂ := ![2]
    let c : ℂ := 1
    let F_cubic : (Fin 1 → ℂ) → ℂ := fun y ↦ (c / 6) * ∑ i : Fin 1, m i * y i ^ 3
    thirdPartial 0 0 0 F_cubic (anTrigWitness 1) = m 0 * c ∧
      thirdPartial 0 0 0 F_cubic (anTrigWitness 1) ≠ c := by
  intro m c F_cubic
  have h1 : ∀ y : Fin 1 → ℂ, partialDeriv 0 F_cubic y = y 0 ^ 2 := fun y ↦ by
    let P0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    have hfd : HasFDerivAt F_cubic ((y 0 ^ 2) • P0) y := by
      have h := (((P0.hasFDerivAt (x := y)).pow 3).const_mul (c / 6 * m 0))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp [F_cubic, P0]; ring)).congr_fderiv ?_
      ext v; simp [c, m, P0]; ring
    rw [hasFDerivAt_partialDeriv_eq hfd]; simp [P0]
  have h2 : ∀ y : Fin 1 → ℂ, secondPartial 0 0 F_cubic y = 2 * y 0 := fun y ↦ by
    rw [secondPartial_def, funext h1]
    let P0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    have hfd : HasFDerivAt (fun z : Fin 1 → ℂ ↦ z 0 ^ 2) ((2 * y 0) • P0) y := by
      have h := (P0.hasFDerivAt (x := y)).pow 2
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ rfl)).congr_fderiv ?_
      ext v; simp [P0]
    rw [hasFDerivAt_partialDeriv_eq hfd]; simp [P0]
  have h3 : thirdPartial 0 0 0 F_cubic (anTrigWitness 1) = 2 := by
    rw [thirdPartial_def, funext h2]
    let P0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    have hfd : HasFDerivAt (fun z : Fin 1 → ℂ ↦ 2 * z 0) ((2 : ℂ) • P0) (anTrigWitness 1) := by
      have h := (P0.hasFDerivAt (x := anTrigWitness 1)).const_mul (2 : ℂ)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [P0])
    rw [hasFDerivAt_partialDeriv_eq hfd]; simp [P0]
  rw [h3]
  refine ⟨by norm_num [m, c], by norm_num [c]⟩

/-! ### Section 4: Lemma 4.4 ($b M + c = 0$ at $n = 1$) & Theorem 4.8 ($\kappa = 0$) -/

/-- Counterexample showing why Lemma 4.4 (`\label{thm: An trig B-1}`, lines 624–650) cannot derive
$b M + c \neq 0$ (and hence invertibility of $A$ in `\eqref{eqn: An trig A-1}`) solely from
non-singularity of $\eta$: for $n = 1$, $m = ![1]$, $a = 1$, $b = 1$, $c = -1$, we have
$\det \eta = 3 \neq 0$ yet $b M + c = 0$. -/
theorem anTrig_det_nonsing_bM_add_c_zero_counterexample :
    let m : Fin 1 → ℂ := ![1]
    let a : ℂ := 1
    let b : ℂ := 1
    let c : ℂ := -1
    (∀ i, m i ≠ 0) ∧
      IsUnit (anTrigEta a b c m).det ∧
      b * anTrigParamSum m + c = 0 := by
  intro m a b c
  have hm : ∀ i : Fin 1, m i ≠ 0 := by intro i; fin_cases i; simp [m]
  have hM : anTrigParamSum m = 1 := by simp [anTrigParamSum_def, m]
  have hdet : (anTrigEta a b c m).det = 3 := by
    rw [anTrigEta_det a b c (by decide : 0 < 1) m, hM]
    simp [a, b, c, m]
  refine ⟨hm, ?_, ?_⟩
  · rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  · rw [hM]; norm_num [b, c]

/-- Re-export of the Theorem 4.8 counterexample
`anTrig_sc2_kappa_zero_counterexample` proved in `TypeATrigonometricWDVV.lean`: all stated
hypotheses hold for `n = 2`, `a = b = 1`, `m = ![1, -Complex.exp 2]`, `c = -(1 - Complex.exp 2)`,
`y = anTrigWitness 2`, while $\kappa = 0$. -/
theorem anTrig_sc2_kappa_zero_counterexample' :
    let m : Fin 2 → ℂ := ![1, -Complex.exp 2]
    let a : ℂ := 1
    let b : ℂ := 1
    let c : ℂ := -(b * anTrigParamSum m)
    let y : Fin 2 → ℂ := anTrigWitness 2
    (∀ i, m i ≠ 0) ∧
      b * anTrigParamSum m + c = 0 ∧
      (b = 1 ∨ b = -1) ∧
      a * anTrigParamSum m + 2 * b ≠ 0 ∧
      y ∈ anTrigDomain 2 ∧
      anTrigScKappa a b m y = 0 :=
  anTrig_sc2_kappa_zero_counterexample

/-! ### Section 5.1: Line 1079 ($b M + c = -2 k_\gamma \neq k_\gamma$) and Exact-Equality Failure -/

/-- Counterexample refuting `main.tex` line 1079: under `\eqref{eqn.Anrat2trig.params}`,
$b M + c = -2 k_\gamma$, which differs from the printed $k_\gamma$ whenever $k_\gamma \neq 0$. -/
theorem anRat2Trig_bM_add_c_ne_kGamma {n : ℕ} {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0) :
    anRat2TrigB * anTrigParamSum (anRat2TrigM k γ) + anRat2TrigC k γ = -2 * k γ ∧
      anRat2TrigB * anTrigParamSum (anRat2TrigM k γ) + anRat2TrigC k γ ≠ k γ := by
  have h1 := anRat2Trig_cond1 k γ
  refine ⟨h1, ?_⟩
  rw [h1]
  intro h
  have h3 : (3 : ℂ) * k γ = 0 := by linear_combination -h
  exact hk ((mul_eq_zero.mp h3).resolve_left (by norm_num))

/-- Counterexample showing why Theorem 5.1 (`\eqref{eqn.Anrat2trig.F2Frel}`) holds up to a
nonzero quadratic polynomial rather than exact equality: for $n = 2$, $k = ![1, 1]$, $\gamma = 0$,
at $\hat{x} = \mathrm{anRat2TrigWitness}\,k\,0 \in \mathrm{anRat2TrigStrip}\,k\,0$, the exact
difference is $\frac{i \pi^3}{96} \neq 0$. -/
theorem anRat2Trig_exact_eq_counterexample :
    let k : Fin 2 → ℂ := ![1, 1]
    let γ : Fin 2 := 0
    let hx : Fin 2 → ℂ := anRat2TrigWitness k γ
    hx ∈ anRat2TrigStrip k γ ∧
      ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) * anRatLegendrePotential k γ hx -
        anTrigPotential (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
          (anRat2TrigCoord k γ hx) ≠ 0 := by
  intro k γ hx
  have hk : ∀ i : Fin 2, k i ≠ 0 := by intro i; fin_cases i <;> simp [k]
  have hK : anRatParamSum k + 1 ≠ 0 := by
    rw [anRatParamSum_def, Fin.sum_univ_two]; norm_num [k]
  have hmem : hx ∈ anRat2TrigStrip k γ := anRat2TrigWitness_mem_anRat2TrigStrip (hk γ) hK
  have hdiff := anRat2Trig_diff_eq_sum_cothPotential_sub hk hK γ hx
  have harg : ((anRatParamSum k + 1) / (2 * k γ)) * hx 1 =
      ((Real.pi / 12 : ℝ) : ℂ) * Complex.I := by
    have hsub := anRat2TrigCoord_sub_gamma k (by decide : (1 : Fin 2) ≠ γ) hx
    let y0 : Fin 2 → ℂ :=
      fun i ↦ ((((i : ℕ) : ℝ) * (Real.pi / (4 * ((2 : ℝ) + 1))) : ℝ) : ℂ) * Complex.I
    have hc : anRat2TrigCoord k γ hx = y0 := by
      rw [show hx = anRat2TrigCoordInv k γ y0 from anRat2TrigWitness_def k γ]
      exact anRat2TrigCoord_anRat2TrigCoordInv (hk γ) hK y0
    change ((anRatParamSum k + 1) / (2 * k γ)) * hx 1 = _
    rw [← hsub, hc]
    simp only [y0, γ]
    push_cast; norm_num
  have hpos : (0 : ℝ) < Real.pi / 12 := div_pos Real.pi_pos (by norm_num)
  have hlt : Real.pi / 12 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hval := Complex.cothPotential_sub_cothPotential_neg_of_im_pos
    (z := ((Real.pi / 12 : ℝ) : ℂ) * Complex.I) (by simpa using hpos) (by simpa using hlt)
  have hsum : (∑ i : Fin 2, if γ < i then k i *
      (Complex.cothPotential (((anRatParamSum k + 1) / (2 * k γ)) * hx i) -
        Complex.cothPotential (-(((anRatParamSum k + 1) / (2 * k γ)) * hx i))) else 0) =
      Complex.cothPotential (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) -
        Complex.cothPotential (-(((Real.pi / 12 : ℝ) : ℂ) * Complex.I)) := by
    rw [Fin.sum_univ_two]
    have hk1 : k 1 = 1 := by simp [k]
    simp only [γ, lt_self_iff_false, ↓reduceIte, zero_add, Fin.isValue,
      show (0 : Fin 2) < 1 by decide, hk1, one_mul, harg]
  have hexact : Complex.cothPotential (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) -
      Complex.cothPotential (-(((Real.pi / 12 : ℝ) : ℂ) * Complex.I)) =
      ((Real.pi ^ 3 / 96 : ℝ) : ℂ) * Complex.I := by
    rw [hval]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (Real.pi * Complex.I / 2 : ℂ) * (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) ^ 2 +
          (Real.pi ^ 2 / 6 : ℂ) * (((Real.pi / 12 : ℝ) : ℂ) * Complex.I)
        = (Real.pi * Complex.I / 2 : ℂ) * ((Real.pi / 12 : ℂ) ^ 2 * Complex.I ^ 2) +
            ((Real.pi ^ 3 / 72 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (Real.pi * Complex.I / 2 : ℂ) * ((Real.pi / 12 : ℂ) ^ 2 * (-1)) +
            ((Real.pi ^ 3 / 72 : ℝ) : ℂ) * Complex.I := by rw [hI2]
      _ = ((Real.pi ^ 3 / 96 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  refine ⟨hmem, ?_⟩
  rw [hdiff, hsum, hexact]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos (pow_pos Real.pi_pos 3)
    (by norm_num)))) Complex.I_ne_zero

/-! ### Section 5.2: Theorems 5.2 and 5.3 Exact-Equality Failure and `k0 = 0` Boundary -/

/-- Counterexample showing why Theorem 5.2 (`\label{thm: B2BC}`, line 1129) holds up to a
nonzero quadratic polynomial rather than exact equality: for $d = 1$, $k_0 = -3$,
$k = ![2, 4]$ ($K = 3$, $k_0 + K = 0$), $\gamma = 0$, $R = 2$, $\sigma_0 = 2$,
$\hat{x} = (0, -\frac{i\pi}{12}) \in \mathrm{b2bcDomain}\,k_0\,k\,0\,2$, we have
$\frac{R}{\lambda}\widetilde{F}(\xi) - \widehat{F}(\hat{x}) = -\frac{i \pi^3}{54} \neq 0$. -/
theorem b2bc_exact_eq_counterexample :
    let k0 : ℂ := -3
    let k : Fin 2 → ℂ := ![2, 4]
    let γ : Fin 2 := 0
    let R : ℂ := 2
    let σ0 : ℂ := 2
    let hx : Fin 2 → ℂ := ![0, -Complex.I * ((Real.pi / 12 : ℝ) : ℂ)]
    hx ∈ b2bcDomain k0 k γ σ0 ∧
      (R / b2bcLambda k0 k γ σ0) *
          bcTrigPotential (b2bcQ k0 k γ R) (b2bcRParam k0 k γ R) (b2bcS k0 k γ R)
            (b2bcLambda k0 k γ σ0) (b2bcM k γ) (b2bcCoord k0 k γ σ0 hx) -
        bnRatLegendrePotential k0 k γ hx ≠ 0 := by
  intro k0 k γ R σ0 hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk : k γ ≠ 0 := by simp [k, γ]
  have hK : bnRatParamSum k0 k ≠ 0 := by
    rw [bnRatParamSum_def, Fin.sum_univ_two]; norm_num [k0, k]
  have hK_eq : bnRatParamSum k0 k = 3 := by
    rw [bnRatParamSum_def, Fin.sum_univ_two]; norm_num [k0, k]
  have hKγ : bnRatParamSum k0 k ≠ k γ := by rw [hK_eq]; simp [k, γ]
  have hR : R ≠ 0 := by norm_num [R]
  have hσ : σ0 ^ 2 = 4 * k γ * (bnRatParamSum k0 k - k γ) / R := by
    rw [hK_eq]; norm_num [k, γ, R, σ0]
  have hx_mem : hx ∈ b2bcDomain k0 k γ σ0 := by
    have hre_neg : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
        1 - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := fun θ h0 hp ↦ by
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hp
      have hcos : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      exact Or.inl (by
        rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; linarith)
    have hre_pos : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
        1 - Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := fun θ h0 hp ↦ by
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hp
      have hcos : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      exact Or.inl (by rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]; linarith)
    refine (b2bcDomain_def k0 k γ σ0 hx).mpr ⟨?_, ?_⟩
    · refine (bnRatTargetDomain_def k0 k γ hx).mpr ⟨fun a ha ↦ ?_, fun a b hab ha hb ↦ ?_⟩
      · have ha1 : a = 1 := by fin_cases a <;> simp_all [γ]
        subst ha1
        have h2 : 2 * (bnRatParamSum k0 k / k γ) * hx 1 =
            (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
          rw [hK_eq]; simp only [k, γ, hx, Matrix.cons_val_one]; push_cast; ring
        have h4 : 4 * (bnRatParamSum k0 k / k γ) * hx 1 =
            (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
          rw [hK_eq]; simp only [k, γ, hx, Matrix.cons_val_one]; push_cast; ring
        rw [h2, h4]
        exact ⟨hre_neg (Real.pi / 4) (by linarith) (by linarith),
          hre_neg (Real.pi / 2) (by linarith) (by linarith)⟩
      · exfalso
        have ha1 : a = 1 := by fin_cases a <;> simp_all [γ]
        have hb1 : b = 1 := by fin_cases b <;> simp_all [γ]
        subst ha1; subst hb1; exact lt_irrefl _ hab
    · refine (bcTrigDomain_def 1 _).mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i
        change 1 - Complex.exp (2 * Complex.I * b2bcCoord k0 k γ σ0 hx 1) ∈ Complex.slitPlane ∧
          1 - Complex.exp (4 * Complex.I * b2bcCoord k0 k γ σ0 hx 1) ∈ Complex.slitPlane
        have h2 : 2 * Complex.I * b2bcCoord k0 k γ σ0 hx 1 =
            ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
          rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, b2bcCoord_succ, hK_eq]
          simp only [γ, Fin.succAbove_zero, Fin.succ_zero_eq_one, k, hx, Matrix.cons_val_one]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          calc 2 * Complex.I * (Complex.I * 3 / 2 * (-Complex.I * ↑(Real.pi / 12)))
              = -(3 * Complex.I ^ 2 * Complex.I * ↑(Real.pi / 12)) := by ring
            _ = -(3 * (-1) * Complex.I * ↑(Real.pi / 12)) := by rw [hI2]
            _ = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have h4 : 4 * Complex.I * b2bcCoord k0 k γ σ0 hx 1 =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
          rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, b2bcCoord_succ, hK_eq]
          simp only [γ, Fin.succAbove_zero, Fin.succ_zero_eq_one, k, hx, Matrix.cons_val_one]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          calc 4 * Complex.I * (Complex.I * 3 / 2 * (-Complex.I * ↑(Real.pi / 12)))
              = -(6 * Complex.I ^ 2 * Complex.I * ↑(Real.pi / 12)) := by ring
            _ = -(6 * (-1) * Complex.I * ↑(Real.pi / 12)) := by rw [hI2]
            _ = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h2, h4]
        exact ⟨hre_pos (Real.pi / 4) (by linarith) (by linarith),
          hre_pos (Real.pi / 2) (by linarith) (by linarith)⟩
      · fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  have hdiff := b2bc_diff_eq_sum_cothPotential_sub hk hK hKγ hR hσ hx
  have hk0K : k0 + bnRatParamSum k0 k = 0 := by rw [hK_eq]; norm_num [k0]
  have harg2 : (2 * bnRatParamSum k0 k / k γ) * hx (γ.succAbove 0) =
      -((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    rw [hK_eq]
    simp only [γ, Fin.succAbove_zero, Fin.succ_zero_eq_one, k, hx, Matrix.cons_val_one]
    push_cast; ring
  have hc2 : b2bcM k γ 0 * k γ ^ 2 * (b2bcM k γ 0 - bnRatParamSum k0 k) /
      bnRatParamSum k0 k ^ 2 = (16 / 9 : ℂ) := by
    rw [b2bcM_apply, hK_eq]; simp [k, γ]; norm_num
  have hpi4 := Complex.cothPotential_sub_cothPotential_neg_pi_div_four_mul_I
  have hsum : (∑ i : Fin 1,
        4 * b2bcM k γ i * k γ ^ 2 * (k0 + bnRatParamSum k0 k) / bnRatParamSum k0 k ^ 2 *
          (Complex.cothPotential ((bnRatParamSum k0 k / k γ) * hx (γ.succAbove i)) -
            Complex.cothPotential (-((bnRatParamSum k0 k / k γ) * hx (γ.succAbove i))))) +
      (∑ i : Fin 1,
        b2bcM k γ i * k γ ^ 2 * (b2bcM k γ i - bnRatParamSum k0 k) / bnRatParamSum k0 k ^ 2 *
          (Complex.cothPotential ((2 * bnRatParamSum k0 k / k γ) * hx (γ.succAbove i)) -
            Complex.cothPotential (-((2 * bnRatParamSum k0 k / k γ) * hx (γ.succAbove i))))) +
      (∑ i : Fin 1, ∑ j : Fin 1,
        if i < j then 2 * b2bcM k γ i * b2bcM k γ j * k γ ^ 2 / bnRatParamSum k0 k ^ 2 *
          ((Complex.cothPotential ((bnRatParamSum k0 k / k γ) *
              (hx (γ.succAbove i) + hx (γ.succAbove j))) -
            Complex.cothPotential (-((bnRatParamSum k0 k / k γ) *
              (hx (γ.succAbove i) + hx (γ.succAbove j))))) +
           (Complex.cothPotential ((bnRatParamSum k0 k / k γ) *
              (hx (γ.succAbove i) - hx (γ.succAbove j))) -
            Complex.cothPotential (-((bnRatParamSum k0 k / k γ) *
              (hx (γ.succAbove i) - hx (γ.succAbove j)))))) else 0) =
      -((16 / 9 : ℂ) * (((Real.pi ^ 3 / 96 : ℝ) : ℂ) * Complex.I)) := by
    simp only [Fin.sum_univ_one, lt_self_iff_false, ↓reduceIte, hk0K, mul_zero, zero_div, zero_mul,
      zero_add, add_zero, hc2, harg2, neg_mul, neg_neg]
    rw [show Complex.cothPotential (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) -
          Complex.cothPotential (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        -(Complex.cothPotential (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) -
          Complex.cothPotential (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I))) by ring, hpi4.1]
    ring
  refine ⟨hx_mem, ?_⟩
  rw [hdiff, hsum, ← hpi4.1]
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hpi4.2)

/-- Counterexample showing why Theorem 5.3 (`\label{thm: BC2B}`, line 1185) holds up to a
nonzero quadratic polynomial rather than exact equality: for $d = 1$, $q = 1$, $r = 0$, $s = 0$,
$m = ![3]$, $\lambda = 8$, $\gamma = 0$, $\xi = (0, \frac{\pi}{8}) \in \mathrm{bc2bDomain}$,
we have $\frac{\lambda}{R}\widehat{F}(\hat{x}) - \widetilde{F}(\xi) = -\frac{i \pi^3}{4} \neq 0$.
-/
theorem bc2b_exact_eq_counterexample :
    let q : ℂ := 1
    let r : ℂ := 0
    let s : ℂ := 0
    let m : Fin 1 → ℂ := ![3]
    let lam : ℂ := 8
    let γ : Fin 2 := 0
    let ξ : Fin 2 → ℂ := ![0, ((Real.pi / 8 : ℝ) : ℂ)]
    ξ ∈ bc2bDomain q r s lam m γ ∧
      lam ^ 2 = 2 * bcTrigH q r s m ^ 3 /
        (q * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) ∧
      (lam / bc2bR q r s m) *
          bnRatLegendrePotential (bc2bK0 q r s) (bc2bK q r s m γ) γ (bc2bCoord q r s lam m γ ξ) -
        bcTrigPotential q r s lam m ξ ≠ 0 := by
  intro q r s m lam γ ξ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM : bcTrigParamSum m = 3 := by
    rw [bcTrigParamSum_def, Fin.sum_univ_one]; simp [m]
  have hH : bcTrigH q r s m = 4 := by rw [bcTrigH_def, hM]; norm_num [q, r, s]
  have hD : r + 8 * s + 2 * q * (bcTrigParamSum m - 2) = 2 := by rw [hM]; norm_num [q, r, s]
  have hlam_sq : lam ^ 2 = 2 * bcTrigH q r s m ^ 3 /
      (q * (r + 8 * s + 2 * q * (bcTrigParamSum m - 2))) := by
    rw [hH, hD]; norm_num [lam, q]
  have hmem : ξ ∈ bc2bDomain q r s lam m γ := by
    have hre_pos : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
        1 - Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := fun θ h0 hp ↦ by
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hp
      have hcos : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      exact Or.inl (by rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]; linarith)
    have hre_neg : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
        1 - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := fun θ h0 hp ↦ by
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hp
      have hcos : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      exact Or.inl (by
        rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; linarith)
    refine (bc2bDomain_def q r s lam m γ ξ).mpr ⟨?_, ?_⟩
    · refine (bcTrigDomain_def 1 ξ).mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i
        change 1 - Complex.exp (2 * Complex.I * ξ 1) ∈ Complex.slitPlane ∧
          1 - Complex.exp (4 * Complex.I * ξ 1) ∈ Complex.slitPlane
        have h2 : 2 * Complex.I * ξ 1 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
          simp only [ξ, Matrix.cons_val_one]; push_cast; ring
        have h4 : 4 * Complex.I * ξ 1 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
          simp only [ξ, Matrix.cons_val_one]; push_cast; ring
        rw [h2, h4]
        exact ⟨hre_pos (Real.pi / 4) (by linarith) (by linarith),
          hre_pos (Real.pi / 2) (by linarith) (by linarith)⟩
      · fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    · refine (bnRatTargetDomain_def (bc2bK0 q r s) (bc2bK q r s m γ) γ _).mpr
        ⟨fun a ha ↦ ?_, fun a b hab ha hb ↦ ?_⟩
      · have ha1 : a = 1 := by fin_cases a <;> simp_all [γ]
        subst ha1
        have hK_eq : bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) = 1 := by
          rw [bc2b_paramSum_eq (by norm_num [q])]; norm_num [q, s]
        have hkγ : bc2bK q r s m γ γ = -1 := by rw [bc2bK_gamma, hM]; norm_num [q, r, s]
        have hcoord : bc2bCoord q r s lam m γ ξ 1 =
            Complex.I * ((Real.pi / 8 : ℝ) : ℂ) := by
          rw [show (1 : Fin 2) = γ.succAbove 0 by decide, bc2bCoord_succAbove, hM]
          simp only [Fin.succ_zero_eq_one, ξ, Matrix.cons_val_one]
          norm_num [q, r, s]
        have h2 : 2 * (bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) / bc2bK q r s m γ γ) *
            bc2bCoord q r s lam m γ ξ 1 = (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
          rw [hK_eq, hkγ, hcoord]; push_cast; ring
        have h4 : 4 * (bnRatParamSum (bc2bK0 q r s) (bc2bK q r s m γ) / bc2bK q r s m γ γ) *
            bc2bCoord q r s lam m γ ξ 1 = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
          rw [hK_eq, hkγ, hcoord]; push_cast; ring
        rw [h2, h4]
        exact ⟨hre_neg (Real.pi / 4) (by linarith) (by linarith),
          hre_neg (Real.pi / 2) (by linarith) (by linarith)⟩
      · exfalso
        have ha1 : a = 1 := by fin_cases a <;> simp_all [γ]
        have hb1 : b = 1 := by fin_cases b <;> simp_all [γ]
        subst ha1; subst hb1; exact lt_irrefl _ hab
  have hdiff := bc2b_diff_eq_sum_cothPotential_sub (q := q) (r := r) (s := s) (lam := lam) (m := m)
    (by norm_num [q]) (by norm_num [q, s]) (by rw [hD]; norm_num) (by rw [hH]; norm_num) hlam_sq γ ξ
  have hpi4 := Complex.cothPotential_sub_cothPotential_neg_pi_div_four_mul_I
  have hsum : (∑ i : Fin 1, lam * r * m i *
        (Complex.cothPotential (-Complex.I * ξ i.succ) -
          Complex.cothPotential (Complex.I * ξ i.succ))) +
      (∑ i : Fin 1, lam * (s * m i + (1 / 2 : ℂ) * q * m i * (m i - 1)) *
        (Complex.cothPotential (-Complex.I * (2 * ξ i.succ)) -
          Complex.cothPotential (Complex.I * (2 * ξ i.succ)))) +
      (∑ i : Fin 1, ∑ j : Fin 1, if i < j then
        lam * q * m i * m j *
          ((Complex.cothPotential (-Complex.I * (ξ i.succ + ξ j.succ)) -
              Complex.cothPotential (Complex.I * (ξ i.succ + ξ j.succ))) +
            (Complex.cothPotential (-Complex.I * (ξ i.succ - ξ j.succ)) -
              Complex.cothPotential (Complex.I * (ξ i.succ - ξ j.succ)))) else 0) =
      -((24 : ℂ) * (((Real.pi ^ 3 / 96 : ℝ) : ℂ) * Complex.I)) := by
    simp only [Fin.sum_univ_one, lt_self_iff_false, ↓reduceIte, r, mul_zero, zero_mul, zero_add,
      add_zero, Fin.succ_zero_eq_one, ξ, Matrix.cons_val_one, m, Matrix.cons_val_zero, lam, s, q]
    have hmul : (8 : ℂ) * (1 / 2 * 1 * 3 * (3 - 1)) = 24 := by norm_num
    have h2xi : 2 * (((Real.pi / 8 : ℝ) : ℂ)) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, h2xi,
      show Complex.cothPotential (-Complex.I * ↑(Real.pi / 4)) -
          Complex.cothPotential (Complex.I * ↑(Real.pi / 4)) =
        -(Complex.cothPotential (↑(Real.pi / 4) * Complex.I) -
          Complex.cothPotential (-(↑(Real.pi / 4) * Complex.I))) by ring_nf, hpi4.1]
    ring
  refine ⟨hmem, hlam_sq, ?_⟩
  rw [hdiff, hsum, ← hpi4.1]
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hpi4.2)

/-- Boundary counterexample showing why enforcing $k_0 \neq 0$ in Theorem 5.3 (`\label{thm: BC2B}`,
`\eqref{eqn.BC2B.params}`) requires the extra hypothesis $r - 2q + 4s \neq 0$: when
$q = 1$, $r = 2$, $s = 0$, $m = ![2]$, all stated $BC_{n-1}$ conditions hold (`q ≠ 0`, `q ≠ 2s`,
`h ≠ 0`, `r + 8s + 2q(M - 2) ≠ 0`, `m 0 ≠ 0`) yet `bc2bK0 q r s = 0`. -/
theorem bc2bK0_vanishes_counterexample :
    let q : ℂ := 1
    let r : ℂ := 2
    let s : ℂ := 0
    let m : Fin 1 → ℂ := ![2]
    q ≠ 0 ∧ q - 2 * s ≠ 0 ∧ (∀ i, m i ≠ 0) ∧
      bcTrigH q r s m ≠ 0 ∧
      r + 8 * s + 2 * q * (bcTrigParamSum m - 2) ≠ 0 ∧
      bc2bK0 q r s = 0 := by
  intro q r s m
  have hM : bcTrigParamSum m = 2 := by rw [bcTrigParamSum_def, Fin.sum_univ_one]; simp [m]
  refine ⟨by norm_num [q], ?_, fun i ↦ by fin_cases i; simp [m], ?_, ?_, ?_⟩
  · norm_num [q, s]
  · rw [bcTrigH_def, hM]; norm_num [q, r, s]
  · rw [hM]; norm_num [q, r, s]
  · rw [bc2bK0_def]; norm_num [q, r, s]

end SourceCounterexamples

end Papers.arxiv_2407_20349
