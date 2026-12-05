/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Joseph Outmezguine, Noam Levi,
   "Decoupled Weight Decay for Any $p$ Norm", arXiv:2404.10824 (v1),
   https://arxiv.org/abs/2404.10824v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2404_10824.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Equivalence of $L_p$ Regularization and Its Biconvex Reformulation

This module formalizes Section 3 and Appendix A of Outmezguine and Levi, *Decoupled Weight Decay
for Any $p$ Norm*
(`arXiv:2404.10824v1`), establishing:

* First and second derivatives of the auxiliary regularizer `biconvexRegularizer1D` with respect to
  `s > 0` (Equation `\eqref{eq:s_opt_der}`).
* Biconvexity of `biconvexRegularizer1D` and `biconvexRegularizer`: strict convexity in `s > 0` for
  `0 < p < 2` and `0 < lambdaP`, and convexity in `w` for `0 ≤ s` and `0 ≤ lambdaP`.
* Exact attainment of `lpRegularizer1D` and `lpRegularizer` at `optimalAuxWeight1D` and
  `optimalAuxWeight` when all coordinates are nonzero, lower bound for all `s > 0`, and infimum
  equivalence (`sInf`) for all `w` including zero coordinates (Equation `\eqref{eq:equivalence}`).
* Continuity of `optimalAuxWeight1D` and `optimalAuxWeight` on the nonvanishing locus.
* Theorem `\ref{thm:equivalence}`: equivalence of local minima, global minima, and infima between
  the original objective `L w + R w (sHat w)` and the extended biconvex objective `L w + R w s`,
  both in general spaces and specialized to $L_p$ regularization.

## Main declarations

* `Papers.arxiv_2404_10824.hasDerivAt_biconvexRegularizer1D`: first derivative wrt `s > 0`.
* `Papers.arxiv_2404_10824.strictConvexOn_biconvexRegularizer1D_right`,
  `Papers.arxiv_2404_10824.biconvexRegularizer_strictConvexOn_right`: strict convexity in `s > 0`.
* `Papers.arxiv_2404_10824.convexOn_biconvexRegularizer1D_left`,
  `Papers.arxiv_2404_10824.biconvexRegularizer_convexOn_left`: convexity in `w`.
* `Papers.arxiv_2404_10824.biconvexRegularizer1D_optimalAuxWeight1D_eq`,
  `Papers.arxiv_2404_10824.lpRegularizer1D_le_biconvexRegularizer1D`,
  `Papers.arxiv_2404_10824.biconvexRegularizer1D_eq_lpRegularizer1D_iff`,
  `Papers.arxiv_2404_10824.sInf_biconvexRegularizer1D_eq`: 1D variational equivalence.
* `Papers.arxiv_2404_10824.lpRegularizer_le_biconvexRegularizer`,
  `Papers.arxiv_2404_10824.biconvexRegularizer_optimalAuxWeight_eq`,
  `Papers.arxiv_2404_10824.sInf_biconvexRegularizer_eq`: finite-dimensional variational
  equivalence.
* `Papers.arxiv_2404_10824.continuousOn_optimalAuxWeight1D`,
  `Papers.arxiv_2404_10824.continuousOn_optimalAuxWeight`: continuity of optimal auxiliary
  weights.
* `Papers.arxiv_2404_10824.localMin_comp_of_localMinOn`,
  `Papers.arxiv_2404_10824.localMinOn_of_localMin_comp`,
  `Papers.arxiv_2404_10824.globalMin_equivalence_iff`,
  `Papers.arxiv_2404_10824.sInf_comp_eq_sInf_uncurry`: Theorem `\ref{thm:equivalence}`.
* `Papers.arxiv_2404_10824.lpRegularizer_localMin_equivalence`,
  `Papers.arxiv_2404_10824.lpRegularizer_globalMin_equivalence`: $L_p$ specialization.

## Source correspondence

Read against `Main_ICML.tex` (`arXiv:2404.10824v1`):

* Section 3, Equations `\eqref{eq:reg_dual}`, `\eqref{eq:g}`, and
  `\eqref{eq:opt}`: biconvexity and infimum equivalence.
* Appendix A, Equations `\eqref{eq:equivalence}` and
  `\eqref{eq:s_opt_der}`, and Theorem `\ref{thm:equivalence}`: derivative, second-derivative
  strict convexity, variational equivalence, continuity of `\hat{s}`, and local/global minimum
  equivalence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10824

/-! ### Derivatives and strict convexity in the auxiliary variable `s > 0` -/

/-- First derivative of `biconvexKernel p` at `s > 0` for `p ≠ 0`, `p ≠ 2`. -/
private theorem hasDerivAt_biconvexKernel {p s : ℝ} (hp0 : p ≠ 0) (hp2 : p ≠ 2) (hs : 0 < s) :
    HasDerivAt (biconvexKernel p) (-s ^ (2 / (p - 2))) s := by
  have hp2' : p - 2 ≠ 0 := sub_ne_zero.2 hp2
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (p / (p - 2)))
      (1 * (p / (p - 2)) * s ^ (p / (p - 2) - 1)) s :=
    (hasDerivAt_id s).rpow_const (Or.inl hs.ne')
  have hexp : p / (p - 2) - 1 = 2 / (p - 2) := by
    field_simp [hp2']
    ring
  have hcoeff : ((2 - p) / p) * (1 * (p / (p - 2)) * s ^ (p / (p - 2) - 1)) =
      -s ^ (2 / (p - 2)) := by
    rw [hexp]
    field_simp [hp0, hp2']
    ring
  have hfun : biconvexKernel p = fun x : ℝ ↦ ((2 - p) / p) * x ^ (p / (p - 2)) :=
    funext (biconvexKernel_def p)
  rw [hfun, ← hcoeff]
  exact hpow.const_mul ((2 - p) / p)

/-- First derivative of `biconvexRegularizer1D p lambdaP w` with respect to `s > 0`:
`\partial R_p(w, s) / \partial s = (\lambda_p / 2) (w^2 - s^{2 / (p - 2)})`. -/
theorem hasDerivAt_biconvexRegularizer1D {p : ℝ} (hp0 : p ≠ 0) (hp2 : p ≠ 2)
    (lambdaP w : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (biconvexRegularizer1D p lambdaP w)
      ((lambdaP / 2) * (w ^ 2 - s ^ (2 / (p - 2)))) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x * w ^ 2) (1 * w ^ 2) s :=
    (hasDerivAt_id s).mul_const (w ^ 2)
  have hsum := hlin.add (hasDerivAt_biconvexKernel hp0 hp2 hs)
  have hfun : biconvexRegularizer1D p lambdaP w =
      fun x : ℝ ↦ (lambdaP / 2) * (x * w ^ 2 + biconvexKernel p x) :=
    funext (biconvexRegularizer1D_def p lambdaP w)
  rw [hfun]
  convert hsum.const_mul (lambdaP / 2) using 2
  ring

/-- Second derivative of `biconvexRegularizer1D p lambdaP w` at `s > 0` for `p ≠ 0`, `p ≠ 2`. -/
private theorem deriv2_biconvexRegularizer1D_eq {p : ℝ} (hp0 : p ≠ 0) (hp2 : p ≠ 2)
    (lambdaP w : ℝ) {s : ℝ} (hs : 0 < s) :
    (deriv^[2] (biconvexRegularizer1D p lambdaP w)) s =
      (lambdaP / (2 - p)) * s ^ ((4 - p) / (p - 2)) := by
  have hp2' : p - 2 ≠ 0 := sub_ne_zero.2 hp2
  have h2p : 2 - p ≠ 0 := sub_ne_zero.2 hp2.symm
  have heq : Set.EqOn (deriv (biconvexRegularizer1D p lambdaP w))
      (fun x : ℝ ↦ (lambdaP / 2) * (w ^ 2 - x ^ (2 / (p - 2)))) (Set.Ioi 0) := by
    intro x hx
    exact (hasDerivAt_biconvexRegularizer1D hp0 hp2 lambdaP w hx).deriv
  have hev : deriv (biconvexRegularizer1D p lambdaP w) =ᶠ[nhds s]
      fun x : ℝ ↦ (lambdaP / 2) * (w ^ 2 - x ^ (2 / (p - 2))) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) heq
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 / (p - 2)))
      (1 * (2 / (p - 2)) * s ^ (2 / (p - 2) - 1)) s :=
    (hasDerivAt_id s).rpow_const (Or.inl hs.ne')
  have hexp : 2 / (p - 2) - 1 = (4 - p) / (p - 2) := by
    field_simp [hp2']
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ (lambdaP / 2) * (w ^ 2 - x ^ (2 / (p - 2))))
      ((lambdaP / (2 - p)) * s ^ ((4 - p) / (p - 2))) s := by
    have h1 := ((hasDerivAt_const s (w ^ 2)).sub hpow).const_mul (lambdaP / 2)
    rw [hexp] at h1
    convert h1 using 1
    field_simp [hp2', h2p]
    ring
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hev.deriv_eq]
  exact hd.deriv

/-- Strict convexity of `biconvexRegularizer1D p lambdaP w` on `Set.Ioi 0` for `0 < p < 2` and
`0 < lambdaP`. -/
theorem strictConvexOn_biconvexRegularizer1D_right {p lambdaP : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hlam : 0 < lambdaP) (w : ℝ) :
    StrictConvexOn ℝ (Set.Ioi 0) (biconvexRegularizer1D p lambdaP w) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · intro s hs
    have hd := hasDerivAt_biconvexRegularizer1D hp0.ne' hp2.ne lambdaP w hs
    exact hd.continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [deriv2_biconvexRegularizer1D_eq hp0.ne' hp2.ne lambdaP w hs]
    exact mul_pos (div_pos hlam (sub_pos.2 hp2)) (Real.rpow_pos_of_pos hs _)

/-- Strict convexity of `biconvexRegularizer p lambdaP w` on the positive orthant
`{s : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < s.ofLp i}` for `0 < p < 2` and `0 < lambdaP`. -/
theorem biconvexRegularizer_strictConvexOn_right {n : ℕ} {p lambdaP : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (hlam : 0 < lambdaP) (w : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ {s : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < s.ofLp i}
      (biconvexRegularizer p lambdaP w) := by
  have h1D := fun i ↦ strictConvexOn_biconvexRegularizer1D_right hp0 hp2 hlam (w.ofLp i)
  refine ⟨?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ a b ha hb hab i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      simpa using hs₂ i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hs₁ i)) (mul_nonneg hb (hs₂ i).le)
  · intro s₁ hs₁ s₂ hs₂ hne a b ha hb hab
    have hcoord : ∃ i₀ : Fin n, s₁.ofLp i₀ ≠ s₂.ofLp i₀ := by
      by_contra hall
      push Not at hall
      exact hne (PiLp.ext hall)
    rcases hcoord with ⟨i₀, hi₀⟩
    rw [biconvexRegularizer_def, biconvexRegularizer_def, biconvexRegularizer_def,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · intro i _
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact (h1D i).convexOn.2 (hs₁ i) (hs₂ i) ha.le hb.le hab
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact (h1D i₀).2 (hs₁ i₀) (hs₂ i₀) hi₀ ha hb hab

/-! ### Convexity in the weight variable `w` -/

/-- Convexity of `w ↦ biconvexRegularizer1D p lambdaP w s` on `Set.univ` for `0 ≤ s` and
`0 ≤ lambdaP`. -/
theorem convexOn_biconvexRegularizer1D_left (p : ℝ) {lambdaP s : ℝ}
    (hlam : 0 ≤ lambdaP) (hs : 0 ≤ s) :
    ConvexOn ℝ Set.univ (fun w : ℝ ↦ biconvexRegularizer1D p lambdaP w s) := by
  have hsq : ConvexOn ℝ Set.univ (fun w : ℝ ↦ s * w ^ 2 + biconvexKernel p s) :=
    ((Even.convexOn_pow (even_two : Even 2)).smul hs).add (convexOn_const _ convex_univ)
  have hfun : (fun w : ℝ ↦ biconvexRegularizer1D p lambdaP w s) =
      (lambdaP / 2) • (fun w : ℝ ↦ s * w ^ 2 + biconvexKernel p s) := by
    ext w
    rw [biconvexRegularizer1D_def, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact hsq.smul (div_nonneg hlam zero_le_two)

/-- Convexity of `w ↦ biconvexRegularizer p lambdaP w s` on `Set.univ` for coordinatewise
nonnegative `s` and `0 ≤ lambdaP`. -/
theorem biconvexRegularizer_convexOn_left {n : ℕ} (p : ℝ) {lambdaP : ℝ} (hlam : 0 ≤ lambdaP)
    {s : EuclideanSpace ℝ (Fin n)} (hs : ∀ i, 0 ≤ s.ofLp i) :
    ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin n) ↦ biconvexRegularizer p lambdaP w s) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [biconvexRegularizer_def, biconvexRegularizer_def, biconvexRegularizer_def,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (convexOn_biconvexRegularizer1D_left p hlam (hs i)).2 trivial trivial ha hb hab

/-! ### Exact attainment, lower bound, and infimum equivalence -/

/-- Exact value of `biconvexRegularizer1D p lambdaP w` at `optimalAuxWeight1D p w` for `w ≠ 0`. -/
theorem biconvexRegularizer1D_optimalAuxWeight1D_eq {p : ℝ} (hp0 : p ≠ 0) (hp2 : p ≠ 2)
    (lambdaP : ℝ) {w : ℝ} (hw : w ≠ 0) :
    biconvexRegularizer1D p lambdaP w (optimalAuxWeight1D p w) = lpRegularizer1D p lambdaP w := by
  have hp2' : p - 2 ≠ 0 := sub_ne_zero.2 hp2
  have habs_pos : 0 < |w| := abs_pos.2 hw
  have hterm1 : |w| ^ (p - 2) * w ^ 2 = |w| ^ p := by
    rw [← sq_abs w, ← Real.rpow_two |w|, ← Real.rpow_add habs_pos, sub_add_cancel]
  have hterm2 : (|w| ^ (p - 2)) ^ (p / (p - 2)) = |w| ^ p := by
    rw [← Real.rpow_mul habs_pos.le, mul_div_cancel₀ p hp2']
  rw [biconvexRegularizer1D_def, biconvexKernel_def, optimalAuxWeight1D_def, lpRegularizer1D_def,
    hterm1, hterm2]
  field_simp [hp0]
  ring

/-- Global lower bound `lpRegularizer1D p lambdaP w ≤ biconvexRegularizer1D p lambdaP w s` for all
`w : ℝ` and `0 < s` when `0 < p < 2` and `0 < lambdaP`. -/
theorem lpRegularizer1D_le_biconvexRegularizer1D {p lambdaP : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hlam : 0 < lambdaP) (w : ℝ) {s : ℝ} (hs : 0 < s) :
    lpRegularizer1D p lambdaP w ≤ biconvexRegularizer1D p lambdaP w s := by
  by_cases hw : w = 0
  · subst hw
    rw [lpRegularizer1D_zero hp0.ne', biconvexRegularizer1D_def, biconvexKernel_def]
    have hk : 0 < ((2 - p) / p) * s ^ (p / (p - 2)) :=
      mul_pos (div_pos (sub_pos.2 hp2) hp0) (Real.rpow_pos_of_pos hs _)
    have hpos : 0 < (lambdaP / 2) * (s * 0 ^ 2 + ((2 - p) / p) * s ^ (p / (p - 2))) := by
      simpa using mul_pos (div_pos hlam zero_lt_two) hk
    exact hpos.le
  · set sStar := optimalAuxWeight1D p w
    have hsStar : 0 < sStar := by
      dsimp [sStar]
      rw [optimalAuxWeight1D_def]
      exact Real.rpow_pos_of_pos (abs_pos.2 hw) _
    have hderiv0 : deriv (biconvexRegularizer1D p lambdaP w) sStar = 0 := by
      rw [(hasDerivAt_biconvexRegularizer1D hp0.ne' hp2.ne lambdaP w hsStar).deriv]
      have hpow : sStar ^ (2 / (p - 2)) = w ^ 2 := by
        dsimp [sStar]
        rw [optimalAuxWeight1D_def, ← Real.rpow_mul (abs_nonneg w),
          mul_div_cancel₀ 2 (sub_ne_zero.2 hp2.ne), Real.rpow_two, sq_abs]
      rw [hpow, sub_self, mul_zero]
    have hmin_sStar : biconvexRegularizer1D p lambdaP w sStar ≤
        biconvexRegularizer1D p lambdaP w s := by
      by_cases hss : s = sStar
      · subst hss; exact le_rfl
      · have hconv := strictConvexOn_biconvexRegularizer1D_right hp0 hp2 hlam w
        have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            (biconvexRegularizer1D p lambdaP w (sStar + t * (s - sStar)) -
              biconvexRegularizer1D p lambdaP w sStar) / t ≤
              biconvexRegularizer1D p lambdaP w s - biconvexRegularizer1D p lambdaP w sStar := by
          intro t ht
          have hlt := hconv.2 hsStar hs (Ne.symm hss) (sub_pos.2 ht.2) ht.1 (sub_add_cancel 1 t)
          simp only [smul_eq_mul] at hlt
          have hlin : (1 - t) * sStar + t * s = sStar + t * (s - sStar) := by ring
          rw [hlin] at hlt
          rw [div_le_iff₀ ht.1]
          linarith
        have htend : Filter.Tendsto
            (fun t : ℝ ↦ (biconvexRegularizer1D p lambdaP w (sStar + t * (s - sStar)) -
              biconvexRegularizer1D p lambdaP w sStar) / t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hcurve : HasDerivAt (fun t : ℝ ↦ sStar + t * (s - sStar)) (1 * (s - sStar)) 0 :=
            ((hasDerivAt_id (0 : ℝ)).mul_const (s - sStar)).const_add sStar
          have hval : sStar + (0 : ℝ) * (s - sStar) = sStar := by ring
          have hd_at : HasDerivAt (biconvexRegularizer1D p lambdaP w) 0 sStar := by
            have hd := (hasDerivAt_biconvexRegularizer1D hp0.ne' hp2.ne lambdaP w
              hsStar).differentiableAt.hasDerivAt
            rwa [hderiv0] at hd
          have hd0 : HasDerivAt (biconvexRegularizer1D p lambdaP w) 0
              (sStar + (0 : ℝ) * (s - sStar)) := by
            rwa [hval]
          have hcomp : HasDerivAt
              (fun t : ℝ ↦ biconvexRegularizer1D p lambdaP w (sStar + t * (s - sStar))) 0 0 := by
            have hc := hd0.comp 0 hcurve
            rwa [zero_mul] at hc
          have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun x (hx : 0 < x) ↦ hx.ne'
          simpa [div_eq_inv_mul] using
            hcomp.tendsto_slope_zero.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
        have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            (biconvexRegularizer1D p lambdaP w (sStar + t * (s - sStar)) -
              biconvexRegularizer1D p lambdaP w sStar) / t ≤
              biconvexRegularizer1D p lambdaP w s - biconvexRegularizer1D p lambdaP w sStar :=
          Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hslope
        have h0le : (0 : ℝ) ≤
            biconvexRegularizer1D p lambdaP w s - biconvexRegularizer1D p lambdaP w sStar :=
          le_of_tendsto htend hev
        linarith
    rw [← biconvexRegularizer1D_optimalAuxWeight1D_eq hp0.ne' hp2.ne lambdaP hw]
    exact hmin_sStar

/-- Equality characterization for
`lpRegularizer1D p lambdaP w ≤ biconvexRegularizer1D p lambdaP w s`
when `0 < p < 2`, `0 < lambdaP`, and `0 < s`. -/
theorem biconvexRegularizer1D_eq_lpRegularizer1D_iff {p lambdaP : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hlam : 0 < lambdaP) (w : ℝ) {s : ℝ} (hs : 0 < s) :
    biconvexRegularizer1D p lambdaP w s = lpRegularizer1D p lambdaP w ↔
      w ≠ 0 ∧ s = optimalAuxWeight1D p w := by
  constructor
  · intro heq
    by_cases hw : w = 0
    · subst hw
      rw [lpRegularizer1D_zero hp0.ne', biconvexRegularizer1D_def, biconvexKernel_def] at heq
      have hk : 0 < ((2 - p) / p) * s ^ (p / (p - 2)) :=
        mul_pos (div_pos (sub_pos.2 hp2) hp0) (Real.rpow_pos_of_pos hs _)
      have hpos : 0 < (lambdaP / 2) * (s * 0 ^ 2 + ((2 - p) / p) * s ^ (p / (p - 2))) := by
        simpa using mul_pos (div_pos hlam zero_lt_two) hk
      linarith
    · refine ⟨hw, ?_⟩
      by_contra hne
      set sStar := optimalAuxWeight1D p w
      have hsStar : 0 < sStar := by
        dsimp [sStar]
        rw [optimalAuxWeight1D_def]
        exact Real.rpow_pos_of_pos (abs_pos.2 hw) _
      have hmid_pos : 0 < (1 / 2 : ℝ) * sStar + (1 / 2 : ℝ) * s := by linarith
      have hle_mid : lpRegularizer1D p lambdaP w ≤
          biconvexRegularizer1D p lambdaP w ((1 / 2 : ℝ) * sStar + (1 / 2 : ℝ) * s) :=
        lpRegularizer1D_le_biconvexRegularizer1D hp0 hp2 hlam w hmid_pos
      have hstrict := (strictConvexOn_biconvexRegularizer1D_right hp0 hp2 hlam w).2
        hsStar hs (Ne.symm hne) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at hstrict
      have hatt := biconvexRegularizer1D_optimalAuxWeight1D_eq hp0.ne' hp2.ne lambdaP hw
      rw [hatt, heq] at hstrict
      linarith
  · rintro ⟨hw, rfl⟩
    exact biconvexRegularizer1D_optimalAuxWeight1D_eq hp0.ne' hp2.ne lambdaP hw

/-- Sequence limit `biconvexRegularizer1D p lambdaP 0 (k + 1 : ℝ) → 0` as `k → ∞` for `0 < p < 2`.
-/
private theorem tendsto_biconvexRegularizer1D_zero_nat {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (lambdaP : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ biconvexRegularizer1D p lambdaP 0 (k + 1 : ℝ))
      Filter.atTop (nhds 0) := by
  have hq : 0 < p / (2 - p) := div_pos hp0 (sub_pos.2 hp2)
  have hp2' : p - 2 ≠ 0 := sub_ne_zero.2 hp2.ne
  have hneg : p / (p - 2) = -(p / (2 - p)) := by
    field_simp [hp2', sub_ne_zero.2 hp2.ne']
    ring
  have ht_base : Filter.Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  have ht_rpow : Filter.Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) ^ (p / (p - 2)))
      Filter.atTop (nhds 0) := by
    simp_rw [hneg]
    exact (tendsto_rpow_neg_atTop hq).comp ht_base
  have hfun : (fun k : ℕ ↦ biconvexRegularizer1D p lambdaP 0 (k + 1 : ℝ)) =
      fun k : ℕ ↦ ((lambdaP / 2) * ((2 - p) / p)) * (k + 1 : ℝ) ^ (p / (p - 2)) := by
    ext k
    rw [biconvexRegularizer1D_def, biconvexKernel_def]
    ring
  rw [hfun]
  simpa using ht_rpow.const_mul ((lambdaP / 2) * ((2 - p) / p))

/-- Infimum equivalence `sInf ((biconvexRegularizer1D p lambdaP w) '' Set.Ioi 0) =
lpRegularizer1D p lambdaP w` for all `w : ℝ` (including `w = 0`) when `0 < p < 2` and
`0 < lambdaP`. -/
theorem sInf_biconvexRegularizer1D_eq {p lambdaP : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hlam : 0 < lambdaP) (w : ℝ) :
    sInf ((biconvexRegularizer1D p lambdaP w) '' Set.Ioi 0) = lpRegularizer1D p lambdaP w := by
  have hne : ((biconvexRegularizer1D p lambdaP w) '' Set.Ioi 0).Nonempty :=
    ⟨biconvexRegularizer1D p lambdaP w 1, 1, zero_lt_one, rfl⟩
  have hlb : BddBelow ((biconvexRegularizer1D p lambdaP w) '' Set.Ioi 0) := by
    refine ⟨lpRegularizer1D p lambdaP w, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact lpRegularizer1D_le_biconvexRegularizer1D hp0 hp2 hlam w hs
  refine le_antisymm ?_ (le_csInf hne ?_)
  · by_cases hw : w = 0
    · subst hw
      rw [lpRegularizer1D_zero hp0.ne']
      refine ge_of_tendsto' (tendsto_biconvexRegularizer1D_zero_nat hp0 hp2 lambdaP) fun k ↦ ?_
      exact csInf_le hlb ⟨(k + 1 : ℝ), Nat.cast_add_one_pos k, rfl⟩
    · rw [← biconvexRegularizer1D_optimalAuxWeight1D_eq hp0.ne' hp2.ne lambdaP hw]
      refine csInf_le hlb ⟨optimalAuxWeight1D p w, ?_, rfl⟩
      rw [Set.mem_Ioi, optimalAuxWeight1D_def]
      exact Real.rpow_pos_of_pos (abs_pos.2 hw) _
  · rintro _ ⟨s, hs, rfl⟩
    exact lpRegularizer1D_le_biconvexRegularizer1D hp0 hp2 hlam w hs

/-- Finite-dimensional lower bound `lpRegularizer p lambdaP w ≤ biconvexRegularizer p lambdaP w s`
for all `w` and coordinatewise positive `s` when `0 < p < 2` and `0 < lambdaP`. -/
theorem lpRegularizer_le_biconvexRegularizer {n : ℕ} {p lambdaP : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hlam : 0 < lambdaP) (w s : EuclideanSpace ℝ (Fin n)) (hs : ∀ i, 0 < s.ofLp i) :
    lpRegularizer p lambdaP w ≤ biconvexRegularizer p lambdaP w s := by
  rw [lpRegularizer_def, biconvexRegularizer_def]
  exact Finset.sum_le_sum fun i _ ↦
    lpRegularizer1D_le_biconvexRegularizer1D hp0 hp2 hlam (w.ofLp i) (hs i)

/-- Finite-dimensional exact attainment
`biconvexRegularizer p lambdaP w (optimalAuxWeight p w) = lpRegularizer p lambdaP w`
when all coordinates of `w` are nonzero. -/
theorem biconvexRegularizer_optimalAuxWeight_eq {n : ℕ} {p : ℝ} (hp0 : p ≠ 0) (hp2 : p ≠ 2)
    (lambdaP : ℝ) (w : EuclideanSpace ℝ (Fin n)) (hw : ∀ i, w.ofLp i ≠ 0) :
    biconvexRegularizer p lambdaP w (optimalAuxWeight p w) = lpRegularizer p lambdaP w := by
  rw [biconvexRegularizer_def, lpRegularizer_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [optimalAuxWeight_apply]
  exact biconvexRegularizer1D_optimalAuxWeight1D_eq hp0 hp2 lambdaP (hw i)

/-- Finite-dimensional infimum equivalence
`sInf ((biconvexRegularizer p lambdaP w) '' {s | ∀ i, 0 < s.ofLp i}) = lpRegularizer p lambdaP w`
for all `w : EuclideanSpace ℝ (Fin n)` (including vectors with zero coordinates) when `0 < p < 2`
and `0 < lambdaP`. -/
theorem sInf_biconvexRegularizer_eq {n : ℕ} {p lambdaP : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hlam : 0 < lambdaP) (w : EuclideanSpace ℝ (Fin n)) :
    sInf ((biconvexRegularizer p lambdaP w) ''
      {s : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < s.ofLp i}) = lpRegularizer p lambdaP w := by
  let S_pos : Set (EuclideanSpace ℝ (Fin n)) := {s | ∀ i, 0 < s.ofLp i}
  have hne : ((biconvexRegularizer p lambdaP w) '' S_pos).Nonempty :=
    ⟨biconvexRegularizer p lambdaP w (WithLp.toLp 2 (fun _ ↦ 1)),
      WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ zero_lt_one, rfl⟩
  have hlb : BddBelow ((biconvexRegularizer p lambdaP w) '' S_pos) := by
    refine ⟨lpRegularizer p lambdaP w, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact lpRegularizer_le_biconvexRegularizer hp0 hp2 hlam w s hs
  refine le_antisymm ?_ (le_csInf hne ?_)
  · let sSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      WithLp.toLp 2 (fun i ↦ if w.ofLp i = 0 then (k + 1 : ℝ) else optimalAuxWeight1D p (w.ofLp i))
    have hsSeq_mem : ∀ k : ℕ, sSeq k ∈ S_pos := by
      intro k i
      dsimp [sSeq]
      split_ifs with hwi
      · exact Nat.cast_add_one_pos k
      · rw [optimalAuxWeight1D_def]
        exact Real.rpow_pos_of_pos (abs_pos.2 hwi) _
    have htend : Filter.Tendsto (fun k : ℕ ↦ biconvexRegularizer p lambdaP w (sSeq k))
        Filter.atTop (nhds (lpRegularizer p lambdaP w)) := by
      simp_rw [biconvexRegularizer_def, lpRegularizer_def]
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        simp_rw [Finset.sum_insert hi]
        refine Filter.Tendsto.add ?_ ih
        dsimp [sSeq]
        split_ifs with hwi
        · rw [hwi, lpRegularizer1D_zero hp0.ne']
          exact tendsto_biconvexRegularizer1D_zero_nat hp0 hp2 lambdaP
        · simp_rw [biconvexRegularizer1D_optimalAuxWeight1D_eq hp0.ne' hp2.ne lambdaP hwi]
          exact tendsto_const_nhds
    exact ge_of_tendsto' htend fun k ↦ csInf_le hlb ⟨sSeq k, hsSeq_mem k, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact lpRegularizer_le_biconvexRegularizer hp0 hp2 hlam w s hs

/-! ### Continuity of the optimal auxiliary weight map -/

/-- Continuity of `optimalAuxWeight1D p` on `{w : ℝ | w ≠ 0}`. -/
theorem continuousOn_optimalAuxWeight1D (p : ℝ) :
    ContinuousOn (optimalAuxWeight1D p) {w : ℝ | w ≠ 0} := by
  intro w hw
  have hfun : optimalAuxWeight1D p = fun x : ℝ ↦ |x| ^ (p - 2) :=
    funext (optimalAuxWeight1D_def p)
  rw [hfun]
  exact (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.2 hw))).continuousWithinAt

/-- Continuity of `optimalAuxWeight p` on `{w : EuclideanSpace ℝ (Fin n) | ∀ i, w.ofLp i ≠ 0}`. -/
theorem continuousOn_optimalAuxWeight (n : ℕ) (p : ℝ) :
    ContinuousOn (optimalAuxWeight p)
      {w : EuclideanSpace ℝ (Fin n) | ∀ i, w.ofLp i ≠ 0} := by
  have hcoord : ContinuousOn (fun w : EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ optimalAuxWeight1D p (w.ofLp i))
      {w : EuclideanSpace ℝ (Fin n) | ∀ i, w.ofLp i ≠ 0} := by
    refine continuousOn_pi.2 fun i ↦ ?_
    exact (continuousOn_optimalAuxWeight1D p).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousOn)
      (fun w hw ↦ hw i)
  have hfun : optimalAuxWeight p = fun w : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (fun i : Fin n ↦ optimalAuxWeight1D p (w.ofLp i)) := by
    ext w i
    exact optimalAuxWeight_apply p w i
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn hcoord

/-! ### Equivalence of Local and Global Minima -/

section LocalEquivalenceForward

variable {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local version of the forward minimum equivalence when the inner minimization holds on a
neighborhood of `wStar`. -/
private theorem localMin_comp_of_localMinOn_eventually
    {L : E → ℝ} {R : E → F → ℝ} {S : Set F} {sHat : E → F} {wStar : E} {sStar : F}
    (hS : Convex ℝ S) (hsStar : sStar ∈ S)
    (hsHat : ∀ᶠ w in nhds wStar, sHat w ∈ S ∧ ∀ s ∈ S, R w (sHat w) ≤ R w s)
    (hmin : IsLocalMinOn (fun q : E × F ↦ L q.1 + R q.1 q.2) (Set.univ ×ˢ S) (wStar, sStar))
    (hcont : ContinuousAt sHat wStar) (hstrict : StrictConvexOn ℝ S (R wStar)) :
    sHat wStar = sStar ∧ IsLocalMin (fun w ↦ L w + R w (sHat w)) wStar := by
  have hsHat_wStar := hsHat.self_of_nhds
  have hs_eq : sHat wStar = sStar := by
    by_contra hne
    have hcurve : Filter.Tendsto (fun t : ℝ ↦ (1 - t) • sStar + t • sHat wStar)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin sStar S) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont0 : Continuous (fun t : ℝ ↦ (1 - t) • sStar + t • sHat wStar) := by fun_prop
        simpa using (hcont0.tendsto 0).mono_left nhdsWithin_le_nhds
      · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
        exact hS hsStar hsHat_wStar.1 (by linarith [ht.2]) ht.1.le (sub_add_cancel 1 t)
    have hslice : Filter.Tendsto (fun s : F ↦ (wStar, s))
        (nhdsWithin sStar S) (nhdsWithin (wStar, sStar) (Set.univ ×ˢ S)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuousAt_const.prodMk continuousAt_id).continuousWithinAt ?_
      exact Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ⟨trivial, hs⟩
    have hge : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        R wStar sStar ≤ R wStar ((1 - t) • sStar + t • sHat wStar) := by
      have h1 := (hslice.comp hcurve).eventually hmin
      refine h1.mono fun t ht ↦ ?_
      dsimp at ht
      linarith
    have hlt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        R wStar ((1 - t) • sStar + t • sHat wStar) < R wStar sStar := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hsc := hstrict.2 hsStar hsHat_wStar.1 (Ne.symm hne)
        (sub_pos.2 ht.2) ht.1 (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hsc
      have hle := hsHat_wStar.2 sStar hsStar
      nlinarith [ht.1]
    have hbot : ∀ᶠ _t in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
      filter_upwards [hge, hlt] with t ht1 ht2
      linarith
    have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := inferInstance
    exact hneBot.ne (Filter.eventually_false_iff_eq_bot.1 hbot)
  refine ⟨hs_eq, ?_⟩
  have hlift : Filter.Tendsto (fun w : E ↦ (w, sHat w))
      (nhds wStar) (nhdsWithin (wStar, sStar) (Set.univ ×ˢ S)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hpair : (wStar, sStar) = (wStar, sHat wStar) := by rw [hs_eq]
      rw [hpair]
      exact continuousAt_id.prodMk hcont
    · exact hsHat.mono fun w hw ↦ ⟨trivial, hw.1⟩
  have h1 := hlift.eventually hmin
  dsimp [IsLocalMin, IsMinFilter]
  refine h1.mono fun w hw ↦ ?_
  dsimp at hw
  rw [hs_eq]
  exact hw

/-- Forward local minimum equivalence: if `(wStar, sStar)` with `sStar ∈ S` is a local
minimizer of `L w + R w s` on `Set.univ ×ˢ S`, `sHat` is continuous at `wStar`, and `R wStar` is
strictly convex on `S`, then `sStar = sHat wStar` and `wStar` is a local minimizer of
`L w + R w (sHat w)`. -/
theorem localMin_comp_of_localMinOn
    {L : E → ℝ} {R : E → F → ℝ} {S : Set F} {sHat : E → F} {wStar : E} {sStar : F}
    (hS : Convex ℝ S) (hsStar : sStar ∈ S)
    (hsHat : ∀ w, sHat w ∈ S ∧ ∀ s ∈ S, R w (sHat w) ≤ R w s)
    (hmin : IsLocalMinOn (fun q : E × F ↦ L q.1 + R q.1 q.2) (Set.univ ×ˢ S) (wStar, sStar))
    (hcont : ContinuousAt sHat wStar) (hstrict : StrictConvexOn ℝ S (R wStar)) :
    sHat wStar = sStar ∧ IsLocalMin (fun w ↦ L w + R w (sHat w)) wStar :=
  localMin_comp_of_localMinOn_eventually hS hsStar (Filter.Eventually.of_forall hsHat)
    hmin hcont hstrict

end LocalEquivalenceForward

section LocalEquivalenceBackward

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Backward local minimum equivalence: if `wStar` is a local minimizer of
`L w + R w (sHat w)`, then `(wStar, sHat wStar)` is a local minimizer of `L w + R w s` on
`Set.univ ×ˢ S`. -/
theorem localMinOn_of_localMin_comp
    {L : E → ℝ} {R : E → F → ℝ} {S : Set F} {sHat : E → F} {wStar : E}
    (hsHat : ∀ w, sHat w ∈ S ∧ ∀ s ∈ S, R w (sHat w) ≤ R w s)
    (hmin : IsLocalMin (fun w ↦ L w + R w (sHat w)) wStar) :
    IsLocalMinOn (fun q : E × F ↦ L q.1 + R q.1 q.2) (Set.univ ×ˢ S) (wStar, sHat wStar) := by
  have hproj : Filter.Tendsto (Prod.fst : E × F → E)
      (nhdsWithin (wStar, sHat wStar) (Set.univ ×ˢ S)) (nhds wStar) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 := hproj.eventually hmin
  dsimp [IsLocalMinOn, IsMinFilter]
  filter_upwards [h1, self_mem_nhdsWithin] with q hq1 hqS
  have hR := (hsHat q.1).2 q.2 hqS.2
  linarith

end LocalEquivalenceBackward

section GlobalEquivalence

variable {E F : Type*}

/-- Global minimizer equivalence: `wStar` is a global minimizer of `L w + R w (sHat w)` if and
only if `(wStar, sHat wStar)` is a global minimizer of `L w + R w s` on `Set.univ ×ˢ S`. -/
theorem globalMin_equivalence_iff
    {L : E → ℝ} {R : E → F → ℝ} {S : Set F} {sHat : E → F} {wStar : E}
    (hsHat : ∀ w, sHat w ∈ S ∧ ∀ s ∈ S, R w (sHat w) ≤ R w s) :
    (∀ w, L wStar + R wStar (sHat wStar) ≤ L w + R w (sHat w)) ↔
      (∀ q ∈ Set.univ ×ˢ S, L wStar + R wStar (sHat wStar) ≤ L q.1 + R q.1 q.2) := by
  constructor
  · intro hmin q hq
    have h1 := hmin q.1
    have h2 := (hsHat q.1).2 q.2 hq.2
    linarith
  · intro hmin w
    exact hmin (w, sHat w) ⟨trivial, (hsHat w).1⟩

/-- Global infimum equality: the global infima of `L w + R w (sHat w)` and `L w + R w s` over
`Set.univ ×ˢ S` coincide. -/
theorem sInf_comp_eq_sInf_uncurry [Nonempty E]
    {L : E → ℝ} {R : E → F → ℝ} {S : Set F} {sHat : E → F}
    (hsHat : ∀ w, sHat w ∈ S ∧ ∀ s ∈ S, R w (sHat w) ≤ R w s)
    (hbdd : BddBelow (Set.range fun w ↦ L w + R w (sHat w))) :
    sInf (Set.range fun w ↦ L w + R w (sHat w)) =
      sInf ((fun q : E × F ↦ L q.1 + R q.1 q.2) '' (Set.univ ×ˢ S)) := by
  obtain ⟨w₀⟩ := ‹Nonempty E›
  have hne_rhs : ((fun q : E × F ↦ L q.1 + R q.1 q.2) '' (Set.univ ×ˢ S)).Nonempty :=
    ⟨L w₀ + R w₀ (sHat w₀), (w₀, sHat w₀), ⟨trivial, (hsHat w₀).1⟩, rfl⟩
  have hlb_rhs : BddBelow ((fun q : E × F ↦ L q.1 + R q.1 q.2) '' (Set.univ ×ˢ S)) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hm1 : m ≤ L q.1 + R q.1 (sHat q.1) := hm ⟨q.1, rfl⟩
    have h2 := (hsHat q.1).2 q.2 hq.2
    linarith
  refine le_antisymm (le_csInf hne_rhs ?_) (le_csInf (Set.range_nonempty _) ?_)
  · rintro _ ⟨q, hq, rfl⟩
    have h1 : sInf (Set.range fun w ↦ L w + R w (sHat w)) ≤ L q.1 + R q.1 (sHat q.1) :=
      csInf_le hbdd ⟨q.1, rfl⟩
    have h2 := (hsHat q.1).2 q.2 hq.2
    linarith
  · rintro _ ⟨w, rfl⟩
    exact csInf_le hlb_rhs ⟨(w, sHat w), ⟨trivial, (hsHat w).1⟩, rfl⟩

end GlobalEquivalence

/-! ### Specialization to $L_p$ Regularization -/

/-- Openness of `{w : EuclideanSpace ℝ (Fin n) | ∀ i, w.ofLp i ≠ 0}`. -/
private theorem isOpen_nonzeroCoords (n : ℕ) :
    IsOpen {w : EuclideanSpace ℝ (Fin n) | ∀ i, w.ofLp i ≠ 0} := by
  have heq : {w : EuclideanSpace ℝ (Fin n) | ∀ i, w.ofLp i ≠ 0} =
      ⋂ i : Fin n, (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) ⁻¹' ({0}ᶜ) := by
    ext w
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_compl_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- Local minimum equivalence for $L_p$ regularization: for `0 < p < 2`, `0 < lambdaP`, and
`wStar` with nonvanishing coordinates, local minima of `L w + lpRegularizer p lambdaP w` correspond
bijectively to local minima of `L w + biconvexRegularizer p lambdaP w s` on
`Set.univ ×ˢ {s | ∀ i, 0 < s.ofLp i}` via `sStar = optimalAuxWeight p wStar`. -/
theorem lpRegularizer_localMin_equivalence {n : ℕ} {p lambdaP : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (hlam : 0 < lambdaP)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) {wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : ∀ i, wStar.ofLp i ≠ 0) :
    (IsLocalMin (fun w ↦ L w + lpRegularizer p lambdaP w) wStar ↔
      IsLocalMinOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          L q.1 + biconvexRegularizer p lambdaP q.1 q.2)
        (Set.univ ×ˢ {s : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < s.ofLp i})
        (wStar, optimalAuxWeight p wStar)) ∧
    (∀ sStar, (∀ i, 0 < sStar.ofLp i) →
      IsLocalMinOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          L q.1 + biconvexRegularizer p lambdaP q.1 q.2)
        (Set.univ ×ˢ {s : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < s.ofLp i}) (wStar, sStar) →
      optimalAuxWeight p wStar = sStar ∧
        IsLocalMin (fun w ↦ L w + lpRegularizer p lambdaP w) wStar) := by
  let S_pos : Set (EuclideanSpace ℝ (Fin n)) := {s | ∀ i, 0 < s.ofLp i}
  have hS_conv : Convex ℝ S_pos :=
    (biconvexRegularizer_strictConvexOn_right hp0 hp2 hlam wStar).convexOn.1
  have hsHat_ev : ∀ᶠ w in nhds wStar,
      optimalAuxWeight p w ∈ S_pos ∧
        ∀ s ∈ S_pos, biconvexRegularizer p lambdaP w (optimalAuxWeight p w) ≤
          biconvexRegularizer p lambdaP w s := by
    refine Filter.eventually_of_mem ((isOpen_nonzeroCoords n).mem_nhds hwStar) fun w hw ↦ ?_
    refine ⟨fun i ↦ ?_, fun s hs ↦ ?_⟩
    · rw [optimalAuxWeight_apply, optimalAuxWeight1D_def]
      exact Real.rpow_pos_of_pos (abs_pos.2 (hw i)) _
    · rw [biconvexRegularizer_optimalAuxWeight_eq hp0.ne' hp2.ne lambdaP w hw]
      exact lpRegularizer_le_biconvexRegularizer hp0 hp2 hlam w s hs
  have hcont : ContinuousAt (optimalAuxWeight p) wStar :=
    (continuousOn_optimalAuxWeight n p).continuousAt ((isOpen_nonzeroCoords n).mem_nhds hwStar)
  have heq_comp : (fun w ↦ L w + lpRegularizer p lambdaP w) =ᶠ[nhds wStar]
      (fun w ↦ L w + biconvexRegularizer p lambdaP w (optimalAuxWeight p w)) := by
    refine Filter.eventually_of_mem ((isOpen_nonzeroCoords n).mem_nhds hwStar) fun w hw ↦ ?_
    dsimp
    rw [biconvexRegularizer_optimalAuxWeight_eq hp0.ne' hp2.ne lambdaP w hw]
  refine ⟨⟨fun hmin ↦ ?_, fun hmin ↦ ?_⟩, fun sStar hsStar hmin ↦ ?_⟩
  · have hproj : Filter.Tendsto (Prod.fst :
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (nhdsWithin (wStar, optimalAuxWeight p wStar) (Set.univ ×ˢ S_pos)) (nhds wStar) :=
      continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h1 := hproj.eventually hmin
    have hatt : L wStar + biconvexRegularizer p lambdaP wStar (optimalAuxWeight p wStar) =
        L wStar + lpRegularizer p lambdaP wStar := by
      rw [biconvexRegularizer_optimalAuxWeight_eq hp0.ne' hp2.ne lambdaP wStar hwStar]
    dsimp [IsLocalMinOn, IsMinFilter]
    filter_upwards [h1, self_mem_nhdsWithin] with q hq1 hqS
    have hR := lpRegularizer_le_biconvexRegularizer hp0 hp2 hlam q.1 q.2 hqS.2
    linarith
  · have hres := localMin_comp_of_localMinOn_eventually hS_conv (hsHat_ev.self_of_nhds).1
      hsHat_ev hmin hcont (biconvexRegularizer_strictConvexOn_right hp0 hp2 hlam wStar)
    exact hres.2.congr heq_comp.symm
  · have hres := localMin_comp_of_localMinOn_eventually hS_conv hsStar hsHat_ev hmin hcont
      (biconvexRegularizer_strictConvexOn_right hp0 hp2 hlam wStar)
    exact ⟨hres.1, hres.2.congr heq_comp.symm⟩

/-- Global minimum equivalence for $L_p$ regularization: for `0 < p < 2`, `0 < lambdaP`, and
`wStar` with nonvanishing coordinates, `wStar` globally minimizes `L w + lpRegularizer p lambdaP w`
over all `w : EuclideanSpace ℝ (Fin n)` if and only if `(wStar, optimalAuxWeight p wStar)`
globally minimizes `L w + biconvexRegularizer p lambdaP w s` over
`Set.univ ×ˢ {s : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < s.ofLp i}`. -/
theorem lpRegularizer_globalMin_equivalence {n : ℕ} {p lambdaP : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (hlam : 0 < lambdaP)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) {wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : ∀ i, wStar.ofLp i ≠ 0) :
    (∀ w, L wStar + lpRegularizer p lambdaP wStar ≤ L w + lpRegularizer p lambdaP w) ↔
      (∀ q ∈ Set.univ ×ˢ {s : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < s.ofLp i},
        L wStar + biconvexRegularizer p lambdaP wStar (optimalAuxWeight p wStar) ≤
          L q.1 + biconvexRegularizer p lambdaP q.1 q.2) := by
  have hatt := biconvexRegularizer_optimalAuxWeight_eq hp0.ne' hp2.ne lambdaP wStar hwStar
  constructor
  · intro hmin q hq
    rw [hatt]
    have h1 := hmin q.1
    have h2 := lpRegularizer_le_biconvexRegularizer hp0 hp2 hlam q.1 q.2 hq.2
    linarith
  · intro hmin w
    rw [← hatt]
    by_cases hw : ∀ i, w.ofLp i ≠ 0
    · have hs_pos : ∀ i, 0 < (optimalAuxWeight p w).ofLp i := fun i ↦ by
        rw [optimalAuxWeight_apply, optimalAuxWeight1D_def]
        exact Real.rpow_pos_of_pos (abs_pos.2 (hw i)) _
      have h1 := hmin (w, optimalAuxWeight p w) ⟨trivial, hs_pos⟩
      rw [biconvexRegularizer_optimalAuxWeight_eq hp0.ne' hp2.ne lambdaP w hw] at h1
      exact h1
    · have hinf := sInf_biconvexRegularizer_eq hp0 hp2 hlam w
      have hle : L wStar + biconvexRegularizer p lambdaP wStar (optimalAuxWeight p wStar) - L w ≤
          lpRegularizer p lambdaP w := by
        rw [← hinf]
        refine le_csInf ?_ ?_
        · exact ⟨biconvexRegularizer p lambdaP w (WithLp.toLp 2 (fun _ ↦ 1)),
            WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ zero_lt_one, rfl⟩
        · rintro _ ⟨s, hs, rfl⟩
          have h1 := hmin (w, s) ⟨trivial, hs⟩
          linarith
      linarith

end Papers.arxiv_2404_10824
