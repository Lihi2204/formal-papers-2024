/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2401_14108.ResonanceBranches

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Simple Resonance Theorem 3 (Scaled Forcing)

This module formalizes Theorem 3 (`\label{Th3}`, `\eqref{eqScalb}`–`\eqref{eqR11b}`) of
`arXiv:2401.14108v1`: when `γ ≠ 0` and `(muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0)` at a simple
resonance `(R)`, the `ε`-rescaled forcing problem `resFullOp γ la ω p (ε • h) (U ε) ε = 0`
admits a smooth $O(|\varepsilon|)$ branch `U ε` solving the travelling-wave and lattice equations
with parameters `(ε * γ, la, ω, p, ε ^ 2 • h)` and leading-order `pairMode` asymptotics given by
`linearRootThm3` up to $O(\varepsilon^2)$.

## Main declarations

* `scaledU2`: $\varepsilon$-rescaled Lyapunov-Schmidt range component.
* `scaledBifurcationMap`: reduced planar bifurcation map for Theorem 3.
* `theorem_three`: Theorem 3.

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`, lines 694–723):
  `scaledU2`, `scaledBifurcationMap`,
  `theorem_three`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108


/-! ### Theorem 3: resonant solution of order `O(|ε|)` under scaled forcing `ε • h` -/

section TheoremThree

private def pairModeRealCLM' (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) : ℝ × ℝ →L[ℝ] PeriodicWiener m :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (PeriodicWiener.pairMode m k₀ hk₀ 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (PeriodicWiener.pairMode m k₀ hk₀ Complex.I)

private theorem pairModeRealCLM'_apply (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (w : ℝ × ℝ) :
    pairModeRealCLM' m k₀ hk₀ w =
      PeriodicWiener.pairMode m k₀ hk₀ ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) := by
  have hne : -k₀ ≠ k₀ := fun h ↦ hk₀ (by omega)
  refine PeriodicWiener.ext_coeff fun k ↦ ?_
  unfold pairModeRealCLM'
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PeriodicWiener.coeff_add,
    PeriodicWiener.coeff_smul, PeriodicWiener.coeff_pairMode]
  by_cases h1 : k = k₀
  · subst h1; simp
  · by_cases h2 : k = -k₀
    · subst h2
      simp only [hne, ↓reduceIte, star_one, mul_one, RCLike.star_def, Complex.conj_I, map_add,
        map_mul, Complex.conj_ofReal]
    · simp [h1, h2]

private theorem resLinOp_pairModeRealCLM' {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (w : ℝ × ℝ) :
    resLinOp la ω p (pairModeRealCLM' 2 k₀ hR.k₀_ne_zero w) = 0 := by
  have hmem : pairModeRealCLM' 2 k₀ hR.k₀_ne_zero w ∈
      LinearMap.ker (resLinOp la ω p : PeriodicWiener 2 →ₗ[ℝ] PeriodicWiener 0) := by
    rw [ker_resLinOp_eq hR, mem_resKernelSubmodule_iff, pairModeRealCLM'_apply]
    exact fun k hk1 hk2 ↦ by simp [hk1, hk2]
  exact hmem

private def resRangeProjCLM' (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    PeriodicWiener m →L[ℝ] resRangeSubmodule m k₀ :=
  (resProjCLM m k₀ hk₀).codRestrict (resRangeSubmodule m k₀)
    (resProjCLM_mem_resRangeSubmodule m k₀ hk₀)

private theorem coe_resRangeProjCLM'_apply (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0)
    (U : PeriodicWiener m) :
    (resRangeProjCLM' m k₀ hk₀ U : PeriodicWiener m) = resProjCLM m k₀ hk₀ U := (rfl)

private def scaledFullOp (γ la ω p : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2) (ε : ℝ) :
    PeriodicWiener 0 :=
  resFullOp γ la ω p (ε • h) U ε

private theorem scaledFullOp_eq (γ la ω p : ℝ) (h : PeriodicWiener 0) (U : PeriodicWiener 2)
    (ε : ℝ) :
    scaledFullOp γ la ω p h U ε =
      resLinOp la ω p U - quadLinear 0 la ω p (PeriodicWiener.mulWeighted U U) +
        (ε * (γ * ω)) • PeriodicWiener.deriv1CLM
          (PeriodicWiener.inclCLM (Nat.le_succ 1) U +
            PeriodicWiener.inclCLM (Nat.le_succ 1) (PeriodicWiener.mulWeighted U U)) -
        (ε ^ 2) • h := by
  rw [scaledFullOp, resFullOp_def, resQuadOp_def, resPerturbOp_def]
  ext z
  simp only [PeriodicWiener.coe_sub, PeriodicWiener.coe_add, PeriodicWiener.coe_smul]
  ring

private def scaledEqMap (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀)
    (q : ((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) : resRangeSubmodule 0 k₀ :=
  resRangeProjCLM' 0 k₀ hR.k₀_ne_zero (scaledFullOp γ la ω p h
    (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero ((q.1.1.1 : ℂ) + (q.1.1.2 : ℂ) * Complex.I) +
      q.2.1) q.1.2)

private theorem contDiff_scaledEqMap (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (scaledEqMap γ la ω p h hR) := by
  let inMap : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] PeriodicWiener 2 :=
    (pairModeRealCLM' 2 k₀ hR.k₀_ne_zero).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))) +
    (resRangeSubmodule 2 k₀).subtypeL.comp
      (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))
  let epsMap : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))
  let L₁ : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0 :=
    PeriodicWiener.deriv1CLM.comp (PeriodicWiener.inclCLM (Nat.le_succ 1))
  have hfun : scaledEqMap γ la ω p h hR = fun q ↦ resRangeProjCLM' 0 k₀ hR.k₀_ne_zero
      (resLinOp la ω p (inMap q) -
        quadLinear 0 la ω p (PeriodicWiener.mulWeighted (inMap q) (inMap q)) +
        (epsMap q * (γ * ω)) •
          (L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))) -
        (epsMap q ^ 2) • h) := by
    funext q
    rw [scaledEqMap, scaledFullOp_eq]
    simp only [inMap, epsMap, L₁, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply,
      pairModeRealCLM'_apply, map_add]
  rw [hfun]
  have hin : ContDiff ℝ (⊤ : WithTop ℕ∞) inMap := inMap.contDiff
  have heps : ContDiff ℝ (⊤ : WithTop ℕ∞) epsMap := epsMap.contDiff
  have hquad : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun q ↦ quadLinear 0 la ω p (PeriodicWiener.mulWeighted (inMap q) (inMap q))) :=
    (PeriodicWiener.contDiff_clm_mulSelf (quadLinear 0 la ω p)).comp hin
  have hquadL1 : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun q ↦ L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))) :=
    (PeriodicWiener.contDiff_clm_mulSelf L₁).comp hin
  have hderivTerm : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun q ↦ (epsMap q * (γ * ω)) •
        (L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q)))) :=
    (heps.mul contDiff_const).smul ((L₁.contDiff.comp hin).add hquadL1)
  have hforce : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q ↦ (epsMap q ^ 2) • h) :=
    (heps.pow 2).smul contDiff_const
  exact (resRangeProjCLM' 0 k₀ hR.k₀_ne_zero).contDiff.comp
    ((((((resLinOp la ω p).contDiff.comp hin).sub hquad).add hderivTerm).sub hforce))

private theorem scaledEqMap_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : scaledEqMap γ la ω p h hR (((0, 0), 0), 0) = 0 := by
  ext z
  rw [scaledEqMap, coe_resRangeProjCLM'_apply, scaledFullOp_eq]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, pairMode_zero_eq_zero, Submodule.coe_zero,
    map_zero, zero_sub, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  have hm0 : PeriodicWiener.mulWeighted (0 : PeriodicWiener 2) 0 = 0 :=
    PeriodicWiener.ext_apply fun _ ↦ by simp
  rw [hm0, map_zero, neg_zero, map_zero]

private theorem fderiv_scaledEqMap_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    fderiv ℝ (scaledEqMap γ la ω p h hR) (((0, 0), 0), 0) =
      (resLinEquiv hR : resRangeSubmodule 2 k₀ →L[ℝ] resRangeSubmodule 0 k₀).comp
        (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀)) := by
  let inMap : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] PeriodicWiener 2 :=
    (pairModeRealCLM' 2 k₀ hR.k₀_ne_zero).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))) +
    (resRangeSubmodule 2 k₀).subtypeL.comp
      (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))
  let epsMap : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))
  let L₁ : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0 :=
    PeriodicWiener.deriv1CLM.comp (PeriodicWiener.inclCLM (Nat.le_succ 1))
  have hin0 : inMap (((0, 0), 0), 0) = 0 := map_zero inMap
  have heps0 : epsMap (((0, 0), 0), 0) = 0 := map_zero epsMap
  have h1 : HasFDerivAt (fun q ↦ resLinOp la ω p (inMap q))
      ((resLinOp la ω p).comp inMap) (((0, 0), 0), 0) :=
    ((resLinOp la ω p).comp inMap).hasFDerivAt
  have hq0 : HasFDerivAt (fun U : PeriodicWiener 2 ↦
      quadLinear 0 la ω p (PeriodicWiener.mulWeighted U U))
      (0 : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0) 0 := by
    have hd := ((PeriodicWiener.contDiff_clm_mulSelf (quadLinear 0 la ω p)).differentiable
      (by simp) 0).hasFDerivAt
    have hf : fderiv ℝ (fun U : PeriodicWiener 2 ↦
        quadLinear 0 la ω p (PeriodicWiener.mulWeighted U U)) 0 = 0 :=
      ContinuousLinearMap.ext fun V ↦ by
        rw [PeriodicWiener.fderiv_clm_mulSelf_apply,
          show PeriodicWiener.mulWeighted (0 : PeriodicWiener 2) V = 0 from
            PeriodicWiener.ext_apply fun _ ↦ by simp, map_zero, smul_zero, zero_apply]
    rwa [hf] at hd
  have h2 : HasFDerivAt
      (fun q ↦ quadLinear 0 la ω p (PeriodicWiener.mulWeighted (inMap q) (inMap q)))
      (0 : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] PeriodicWiener 0) (((0, 0), 0), 0) := by
    have hc := (hin0 ▸ hq0).comp (((0, 0), 0), 0) inMap.hasFDerivAt
    rwa [ContinuousLinearMap.zero_comp] at hc
  have hL_diff : DifferentiableAt ℝ (fun q ↦ L₁ (inMap q) +
      L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))) (((0, 0), 0), 0) :=
    ((L₁.contDiff.comp inMap.contDiff).add
      ((PeriodicWiener.contDiff_clm_mulSelf L₁).comp inMap.contDiff)).differentiable (by simp) _
  have hL_zero : L₁ (inMap (((0, 0), 0), 0)) +
      L₁ (PeriodicWiener.mulWeighted (inMap (((0, 0), 0), 0)) (inMap (((0, 0), 0), 0))) = 0 := by
    rw [hin0, map_zero, show PeriodicWiener.mulWeighted (0 : PeriodicWiener 2) 0 = 0 from
      PeriodicWiener.ext_apply fun _ ↦ by simp, map_zero, add_zero]
  have h3 : HasFDerivAt (fun q ↦ (epsMap q * (γ * ω)) •
      (L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))))
      (0 : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] PeriodicWiener 0)
      (((0, 0), 0), 0) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hL0 : Tendsto (fun q : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) ↦
        ‖L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))‖) (𝓝 0) (𝓝 0) := by
      change Tendsto (fun q ↦ ‖L₁ (inMap q) +
        L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))‖) (𝓝 (((0, 0), 0), 0)) (𝓝 0)
      simpa [hL_zero] using hL_diff.continuousAt.tendsto.norm
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [(Metric.tendsto_nhds.mp hL0) (c / (‖epsMap‖ * |γ * ω| + 1))
      (div_pos hc (by positivity))] with q hq
    have hq_lt : ‖L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))‖ <
        c / (‖epsMap‖ * |γ * ω| + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hq
    have heq0 : (((0, 0), 0), (0 : resRangeSubmodule 2 k₀)) + q = q := by
      ext <;> simp
    change ‖(epsMap ((((0, 0), 0), 0) + q) * (γ * ω)) •
        (L₁ (inMap ((((0, 0), 0), 0) + q)) +
          L₁ (PeriodicWiener.mulWeighted (inMap ((((0, 0), 0), 0) + q))
            (inMap ((((0, 0), 0), 0) + q)))) -
      (epsMap (((0, 0), 0), 0) * (γ * ω)) •
        (L₁ (inMap (((0, 0), 0), 0)) +
          L₁ (PeriodicWiener.mulWeighted (inMap (((0, 0), 0), 0))
            (inMap (((0, 0), 0), 0)))) - (0 : PeriodicWiener 0)‖ ≤ c * ‖q‖
    rw [heq0, heps0, zero_mul, zero_smul, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_mul]
    have heps_le : |epsMap q| ≤ ‖epsMap‖ * ‖q‖ := epsMap.le_opNorm q
    have hnon : 0 ≤ ‖L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))‖ :=
      norm_nonneg _
    have h2 : |epsMap q| * |γ * ω| ≤ (‖epsMap‖ * |γ * ω| + 1) * ‖q‖ := by
      nlinarith [mul_le_mul_of_nonneg_right heps_le (abs_nonneg (γ * ω)), norm_nonneg q]
    calc |epsMap q| * |γ * ω| *
          ‖L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))‖
        ≤ (‖epsMap‖ * |γ * ω| + 1) * ‖q‖ *
            ‖L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q))‖ :=
          mul_le_mul_of_nonneg_right h2 hnon
      _ ≤ (‖epsMap‖ * |γ * ω| + 1) * ‖q‖ * (c / (‖epsMap‖ * |γ * ω| + 1)) :=
          mul_le_mul_of_nonneg_left hq_lt.le (by positivity)
      _ = c * ‖q‖ := by
          field_simp [show ‖epsMap‖ * |γ * ω| + 1 ≠ 0 by positivity]
  have h4 : HasFDerivAt (fun q ↦ (epsMap q ^ 2) • h)
      (0 : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] PeriodicWiener 0)
      (((0, 0), 0), 0) := by
    have hsq : HasFDerivAt (fun q ↦ epsMap q ^ 2)
        (0 : (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] ℝ) (((0, 0), 0), 0) := by
      have hmul : HasFDerivAt (fun q ↦ epsMap q * epsMap q)
          (epsMap (((0, 0), 0), 0) • epsMap + epsMap (((0, 0), 0), 0) • epsMap)
          (((0, 0), 0), 0) :=
        (epsMap.hasFDerivAt (x := (((0, 0), 0), 0))).mul
          (epsMap.hasFDerivAt (x := (((0, 0), 0), 0)))
      rw [heps0, zero_smul, add_zero] at hmul
      simpa [sq] using hmul
    simpa [heps0] using hsq.smul_const h
  have htot := ((h1.sub h2).add h3).sub h4
  rw [sub_zero, add_zero, sub_zero] at htot
  have hout := (resRangeProjCLM' 0 k₀ hR.k₀_ne_zero).hasFDerivAt.comp (((0, 0), 0), 0) htot
  have heq : scaledEqMap γ la ω p h hR = resRangeProjCLM' 0 k₀ hR.k₀_ne_zero ∘
      ((((fun q ↦ resLinOp la ω p (inMap q)) -
          fun q ↦ quadLinear 0 la ω p (PeriodicWiener.mulWeighted (inMap q) (inMap q))) +
          fun q ↦ (epsMap q * (γ * ω)) •
            (L₁ (inMap q) + L₁ (PeriodicWiener.mulWeighted (inMap q) (inMap q)))) -
        fun q ↦ (epsMap q ^ 2) • h) := by
    funext q
    rw [scaledEqMap, scaledFullOp_eq]
    simp only [inMap, epsMap, L₁, Pi.add_apply, Pi.sub_apply, Function.comp_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Submodule.subtypeL_apply, pairModeRealCLM'_apply, map_add]
  rw [← heq] at hout
  rw [hout.fderiv]
  refine ContinuousLinearMap.ext fun ⟨⟨dw, dε⟩, du₂⟩ ↦ Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, inMap, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply, map_add,
    resLinOp_pairModeRealCLM' hR dw, zero_add]
  change resProjCLM 0 k₀ hR.k₀_ne_zero (resLinOp la ω p du₂.1) =
    (resLinEquiv hR du₂ : PeriodicWiener 0)
  rw [(resProjCLM_eq_self_iff hR.k₀_ne_zero).mpr (resLinOp_mem_resRangeSubmodule hR du₂.1),
    coe_resLinEquiv_apply]

private theorem isInvertible_scaledEqMap_inr (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    (fderiv ℝ (scaledEqMap γ la ω p h hR) (((0, 0), 0), 0) ∘L
      ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀)).IsInvertible := by
  rw [show fderiv ℝ (scaledEqMap γ la ω p h hR) (((0, 0), 0), 0) ∘L
      ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀) =
      (resLinEquiv hR : resRangeSubmodule 2 k₀ →L[ℝ] resRangeSubmodule 0 k₀) from by
    rw [fderiv_scaledEqMap_zero]; exact ContinuousLinearMap.ext fun _ ↦ by simp]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Smooth Lyapunov-Schmidt range component $U_2(U_1, \varepsilon) \in R_2^\kappa \cap Z$ for the
$\varepsilon$-rescaled forcing problem $Q A(U_1 + U_2, \varepsilon; \varepsilon h) = 0$. -/
def scaledU2 (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : (ℝ × ℝ) × ℝ → resRangeSubmodule 2 k₀ :=
  ((contDiff_scaledEqMap γ la ω p h hR).contDiffAt (x := (((0, 0), 0), 0))).implicitFunction
    (by simp) (isInvertible_scaledEqMap_inr γ la ω p h hR)

/-- Reduced planar bifurcation map for the $\varepsilon$-rescaled forcing problem. -/
def scaledBifurcationMap (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (p_arg : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  let U := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
    ((p_arg.1.1 : ℂ) + (p_arg.1.2 : ℂ) * Complex.I) + (scaledU2 γ la ω p h hR p_arg).1
  let c := PeriodicWiener.coeff (resFullOp γ la ω p (p_arg.2 • h) U p_arg.2) k₀
  (-c.re, -c.im)

private theorem scaledU2_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : scaledU2 γ la ω p h hR ((0, 0), 0) = 0 :=
  ContDiffAt.implicitFunction_apply_self _ _ _

private theorem fderiv_scaledU2_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    fderiv ℝ (fun p_arg ↦ (scaledU2 γ la ω p h hR p_arg).1) ((0, 0), 0) = 0 := by
  have hs := (((contDiff_scaledEqMap γ la ω p h hR).contDiffAt
    (x := (((0, 0), 0), 0))).hasStrictFDerivAt_implicitFunction (by simp)
    (isInvertible_scaledEqMap_inr γ la ω p h hR)).hasFDerivAt
  have hval := (resRangeSubmodule 2 k₀).subtypeL.hasFDerivAt.comp ((0, 0), 0) hs
  change HasFDerivAt (fun p_arg ↦ (scaledU2 γ la ω p h hR p_arg).1) _ ((0, 0), 0) at hval
  have hinl : fderiv ℝ (scaledEqMap γ la ω p h hR) (((0, 0), 0), 0) ∘L
      ContinuousLinearMap.inl ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀) = 0 := by
    rw [fderiv_scaledEqMap_zero]; exact ContinuousLinearMap.ext fun _ ↦ by simp
  rw [hval.fderiv, hinl]
  exact ContinuousLinearMap.ext fun x ↦ by simp

private theorem exists_scaledU2_quad_bound (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    ∃ C > 0, ∀ᶠ p_arg : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), 0),
      ‖(scaledU2 γ la ω p h hR p_arg).1‖ ≤ C * (‖p_arg.1‖ ^ 2 + |p_arg.2| ^ 2) := by
  let u : (ℝ × ℝ) × ℝ → PeriodicWiener 2 := fun q ↦ (scaledU2 γ la ω p h hR q).1
  have hcu : ContDiffAt ℝ (⊤ : WithTop ℕ∞) u 0 :=
    (resRangeSubmodule 2 k₀).subtypeL.contDiff.contDiffAt.comp ((0, 0), 0)
      (ContDiffAt.contDiffAt_implicitFunction _ _ _)
  have hdiff_ev : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), DifferentiableAt ℝ u z :=
    ((hcu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).eventually (by simp)).mono fun _ hz ↦
      hz.differentiableAt one_ne_zero
  have hdf0 := (hcu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  let L : ℝ := ‖fderiv ℝ (fderiv ℝ u) 0‖ + 1
  have hL : 0 < L := by positivity
  have hlip_ev : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), ‖fderiv ℝ u z‖ ≤ L * ‖z‖ := by
    filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp hdf0.hasFDerivAt).bound zero_lt_one]
      with z hz
    rw [zero_add, one_mul] at hz
    have hf0 : fderiv ℝ u 0 = 0 := fderiv_scaledU2_zero γ la ω p h hR
    rw [hf0, sub_zero] at hz
    have htri := norm_add_le (fderiv ℝ u z - fderiv ℝ (fderiv ℝ u) 0 z)
      (fderiv ℝ (fderiv ℝ u) 0 z)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add hz ((fderiv ℝ (fderiv ℝ u) 0).le_opNorm z)).trans_eq
      (by dsimp only [L]; ring))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hdiff_ev.and hlip_ev)
  refine ⟨L + 1, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : (ℝ × ℝ) × ℝ) hr_pos] with p_arg hp
  have hnorm_lt : ‖p_arg‖ < r := by simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hp
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u) (C := L * ‖p_arg‖)
    (fun z hz ↦ (hr_sub (Metric.closedBall_subset_ball hnorm_lt hz)).1)
    (fun z hz ↦ ((hr_sub (Metric.closedBall_subset_ball hnorm_lt hz)).2).trans
      (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
        hL.le))
    (convex_closedBall (0 : (ℝ × ℝ) × ℝ) ‖p_arg‖)
    (Metric.mem_closedBall_self (norm_nonneg p_arg))
    (by rw [Metric.mem_closedBall, dist_zero_right])
  have hu0 : u 0 = 0 := by
    change (scaledU2 γ la ω p h hR ((0, 0), 0)).1 = 0; rw [scaledU2_zero]; rfl
  rw [hu0, sub_zero, sub_zero] at hm
  have hsq : ‖p_arg‖ ^ 2 ≤ ‖p_arg.1‖ ^ 2 + |p_arg.2| ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    rcases le_total ‖p_arg.1‖ |p_arg.2| with hle | hle
    · rw [max_eq_right hle]; linarith [sq_nonneg ‖p_arg.1‖]
    · rw [max_eq_left hle]; linarith [sq_nonneg |p_arg.2|]
  have h1 : L * ‖p_arg‖ * ‖p_arg‖ ≤ (L + 1) * (‖p_arg.1‖ ^ 2 + |p_arg.2| ^ 2) := by
    calc L * ‖p_arg‖ * ‖p_arg‖ = L * ‖p_arg‖ ^ 2 := by ring
      _ ≤ L * (‖p_arg.1‖ ^ 2 + |p_arg.2| ^ 2) := mul_le_mul_of_nonneg_left hsq hL.le
      _ ≤ (L + 1) * (‖p_arg.1‖ ^ 2 + |p_arg.2| ^ 2) := by gcongr; linarith
  exact (hm : ‖u p_arg‖ ≤ L * ‖p_arg‖ * ‖p_arg‖).trans h1

private theorem thm3_jet_remainder (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    let G := skewLinearMap (γ * ω * (k₀ : ℝ)) (muCoeff h k₀) (nuCoeff h k₀)
    let w₀ := linearRootThm3 (γ * ω * (k₀ : ℝ)) (muCoeff h k₀) (nuCoeff h k₀)
    ∃ U ∈ 𝓝 w₀, ∃ δ > 0, ∃ C > 0, ∀ w ∈ U, ∀ s : ℝ, |s| < δ →
      ‖scaledBifurcationMap γ la ω p h hR ((s * w.1, s * w.2), 1 * s ^ 1) - s ^ 2 • G w‖ ≤
        C * |s| ^ (2 + 1) := by
  intro G w₀
  obtain ⟨Cu, hCu, hevU⟩ := exists_scaledU2_quad_bound γ la ω p h hR
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hevU
  let R₀ : ℝ := ‖w₀‖ + 1
  let B₀ : Set (ℝ × ℝ) := Metric.ball w₀ 1
  have hB₀_nhds : B₀ ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ zero_lt_one
  have hB₀_norm : ∀ w ∈ B₀, ‖w‖ ≤ R₀ := fun w hw ↦ by
    have := norm_add_le (w - w₀) w₀
    rw [sub_add_cancel] at this
    have hlt : ‖w - w₀‖ < 1 := by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hw
    linarith [show R₀ = ‖w₀‖ + 1 by rfl]
  let δ := min (min (r / (2 * (R₀ + 1))) (r / 2)) 1
  have hδ_pos : 0 < δ := by positivity
  let K₁ : ℝ := 4 * ((k₀ : ℝ) ^ 2 + 1)
  let Ku : ℝ := Cu * (R₀ ^ 2 + 1)
  let Ktot : ℝ := K₁ * R₀ + Ku
  let A := |γ * ω * (k₀ : ℝ)|
  let C : ℝ := 2 * K₁ * R₀ * Ku + Ku ^ 2 + A * Ktot ^ 2 + 1
  refine ⟨B₀, hB₀_nhds, δ, hδ_pos, C, by positivity, fun w hw s hs ↦ ?_⟩
  rw [one_mul, pow_one]
  have hwR : ‖w‖ ≤ R₀ := hB₀_norm w hw
  have hs1 : |s| ≤ 1 := (hs.trans_le (min_le_right _ _)).le
  have hs_r1 : |s| < r / (2 * (R₀ + 1)) := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_r2 : |s| < r / 2 := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  let p_arg : (ℝ × ℝ) × ℝ := ((s * w.1, s * w.2), s)
  have hp_norm1 : ‖p_arg.1‖ ≤ |s| * R₀ := by
    rw [show p_arg.1 = s • w by ext <;> simp [p_arg], norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hwR (abs_nonneg s)
  have harg_ball : p_arg ∈ Metric.ball ((0, 0), (0 : ℝ)) r := by
    rw [Metric.mem_ball, dist_eq_norm,
      show p_arg - ((0, 0), (0 : ℝ)) = p_arg by ext <;> simp [p_arg], Prod.norm_def,
      Real.norm_eq_abs]
    have h1 : ‖p_arg.1‖ < r := by
      have hlt : |s| * (R₀ + 1) < (r / (2 * (R₀ + 1))) * (R₀ + 1) :=
        mul_lt_mul_of_pos_right hs_r1 (by positivity)
      have heq : (r / (2 * (R₀ + 1))) * (R₀ + 1) = r / 2 := by
        field_simp [show R₀ + 1 ≠ 0 by positivity]
      have hle : |s| * R₀ ≤ |s| * (R₀ + 1) := by nlinarith [abs_nonneg s]
      linarith [hp_norm1]
    exact max_lt h1 (by change |s| < r; linarith [hs_r2])
  have hu2_le : ‖(scaledU2 γ la ω p h hR p_arg).1‖ ≤ Ku * |s| ^ 2 := by
    have hev := hr_sub harg_ball
    have h1sq : ‖p_arg.1‖ ^ 2 ≤ R₀ ^ 2 * |s| ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hp_norm1 2
      linarith [show (|s| * R₀) ^ 2 = R₀ ^ 2 * |s| ^ 2 by ring]
    have he2 : |p_arg.2| ^ 2 = |s| ^ 2 := rfl
    have hsum : Cu * (‖p_arg.1‖ ^ 2 + |p_arg.2| ^ 2) ≤ Ku * |s| ^ 2 := by
      have h1 : ‖p_arg.1‖ ^ 2 + |p_arg.2| ^ 2 ≤ (R₀ ^ 2 + 1) * |s| ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_left h1 hCu.le).trans_eq (by dsimp only [Ku]; ring)
    exact hev.trans hsum
  let U₁ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
    ((p_arg.1.1 : ℂ) + (p_arg.1.2 : ℂ) * Complex.I)
  let u₂ := (scaledU2 γ la ω p h hR p_arg).1
  let U := U₁ + u₂
  have hU₁_le : ‖U₁‖ ≤ K₁ * R₀ * |s| := by
    have hpm := norm_pairModeReal_le k₀ hR.k₀_ne_zero p_arg.1
    exact hpm.trans ((mul_le_mul_of_nonneg_left hp_norm1 (by positivity)).trans_eq (by ring))
  have hU_le : ‖U‖ ≤ Ktot * |s| := by
    have htri := norm_add_le U₁ u₂
    have hu2_1 : ‖u₂‖ ≤ Ku * |s| := by
      have hs21 : |s| ^ 2 ≤ |s| := by
        rw [sq]; exact (mul_le_mul_of_nonneg_left hs1 (abs_nonneg s)).trans_eq (mul_one _)
      exact hu2_le.trans (mul_le_mul_of_nonneg_left hs21 (by positivity))
    dsimp only [Ktot]; linarith
  have hk0_u2 : PeriodicWiener.coeff u₂ k₀ = 0 :=
    (mem_resRangeSubmodule_iff.mp (scaledU2 γ la ω p h hR p_arg).2).1
  have hk0_U : PeriodicWiener.coeff U k₀ = (p_arg.1.1 : ℂ) + (p_arg.1.2 : ℂ) * Complex.I := by
    dsimp only [U, U₁]
    rw [PeriodicWiener.coeff_add, PeriodicWiener.coeff_pairMode, hk0_u2,
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, add_zero]
  have hk0_U1_sq : PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ U₁) k₀ = 0 := by
    rw [PeriodicWiener.coeff_mulWeighted, DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply,
      tsum_eq_sum (s := {k₀, -k₀})]
    · have hne : k₀ ≠ -k₀ := fun h ↦ hR.k₀_ne_zero (by omega)
      rw [Finset.sum_pair hne]
      simp only [PeriodicWiener.ofConv_toAddLpOne, PeriodicWiener.coeff_pairMode, U₁,
        sub_self, show k₀ - -k₀ = 2 * k₀ by omega]
      simp [hR.k₀_ne_zero.symm, show (0 : ℤ) ≠ -k₀ by omega,
        show 2 * k₀ ≠ k₀ by omega, show 2 * k₀ ≠ -k₀ by omega]
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [PeriodicWiener.coeff_pairMode, U₁, hj.1, hj.2]
  have hquad_sub : PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀ =
      PeriodicWiener.coeff ((2 : ℝ) • PeriodicWiener.mulWeighted U₁ u₂ +
        PeriodicWiener.mulWeighted u₂ u₂) k₀ := by
    have heq : PeriodicWiener.mulWeighted U U - PeriodicWiener.mulWeighted U₁ U₁ =
        (2 : ℝ) • PeriodicWiener.mulWeighted U₁ u₂ + PeriodicWiener.mulWeighted u₂ u₂ :=
      PeriodicWiener.ext_apply fun _ ↦ by simp [U]; ring
    have hc := congrArg (fun V ↦ PeriodicWiener.coeff V k₀) heq
    rw [PeriodicWiener.coeff_sub, hk0_U1_sq, sub_zero] at hc
    exact hc
  have hres0 : resMultiplier la ω p k₀ = 0 := hR.resMultiplier_eq_zero_iff.mpr (Or.inl rfl)
  let cF := PeriodicWiener.coeff (resFullOp γ la ω p (s • h) U s) k₀
  have hcF_eq : -cF - (((s ^ 2 * (γ * ω * (k₀ : ℝ) * w.2 + muCoeff h k₀) : ℝ) : ℂ) +
      ((s ^ 2 * (-(γ * ω * (k₀ : ℝ)) * w.1 + nuCoeff h k₀) : ℝ) : ℂ) * Complex.I) =
      PeriodicWiener.coeff ((2 : ℝ) • PeriodicWiener.mulWeighted U₁ u₂ +
        PeriodicWiener.mulWeighted u₂ u₂) k₀ -
      (s : ℂ) * ((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀) := by
    dsimp only [cF]
    rw [resFullOp_def, PeriodicWiener.coeff_sub, PeriodicWiener.coeff_sub, coeff_resLinOp, hres0,
      Complex.ofReal_zero, zero_mul, coeff_resQuadOp, hres0, sub_zero, Complex.ofReal_one,
      one_mul, PeriodicWiener.coeff_smul, coeff_resPerturbOp, hk0_U,
      PeriodicWiener.coeff_smul, coeff_eq_muCoeff_add_nuCoeff_I h k₀, hquad_sub]
    dsimp only [p_arg]
    push_cast
    linear_combination -((s : ℂ) ^ 2 * (γ : ℂ) * (ω : ℂ) * (k₀ : ℂ) * (w.2 : ℂ)) * Complex.I_sq
  have hnorm_U2 : ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀‖ ≤
      Ktot ^ 2 * |s| ^ 2 := by
    let U₀ := PeriodicWiener.inclCLM (Nat.zero_le 2) U
    have hinc : PeriodicWiener.inclCLM (Nat.zero_le 2) (PeriodicWiener.mulWeighted U U) =
        PeriodicWiener.mulWeighted U₀ U₀ :=
      PeriodicWiener.ext_apply fun _ ↦ by simp [U₀]
    rw [← PeriodicWiener.coeff_inclCLM (Nat.zero_le 2), hinc]
    refine (PeriodicWiener.norm_coeff_le _ k₀).trans ((PeriodicWiener.lemma_one U₀ U₀).trans ?_)
    have hU₀ : ‖U₀‖ ≤ Ktot * |s| := (PeriodicWiener.norm_inclCLM_le _ U).trans hU_le
    calc ‖U₀‖ * ‖U₀‖ ≤ (Ktot * |s|) * (Ktot * |s|) :=
          mul_le_mul hU₀ hU₀ (norm_nonneg _) (by positivity)
      _ = Ktot ^ 2 * |s| ^ 2 := by ring
  have hnorm_U1u2 : ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ u₂) k₀‖ ≤
      K₁ * R₀ * Ku * |s| ^ 3 := by
    let U₁₀ := PeriodicWiener.inclCLM (Nat.zero_le 2) U₁
    let u₂₀ := PeriodicWiener.inclCLM (Nat.zero_le 2) u₂
    have hinc : PeriodicWiener.inclCLM (Nat.zero_le 2) (PeriodicWiener.mulWeighted U₁ u₂) =
        PeriodicWiener.mulWeighted U₁₀ u₂₀ :=
      PeriodicWiener.ext_apply fun _ ↦ by simp [U₁₀, u₂₀]
    rw [← PeriodicWiener.coeff_inclCLM (Nat.zero_le 2), hinc]
    refine (PeriodicWiener.norm_coeff_le _ k₀).trans ((PeriodicWiener.lemma_one U₁₀ u₂₀).trans ?_)
    have hU₁₀ : ‖U₁₀‖ ≤ K₁ * R₀ * |s| := (PeriodicWiener.norm_inclCLM_le _ U₁).trans hU₁_le
    have hu₂₀ : ‖u₂₀‖ ≤ Ku * |s| ^ 2 := (PeriodicWiener.norm_inclCLM_le _ u₂).trans hu2_le
    calc ‖U₁₀‖ * ‖u₂₀‖ ≤ (K₁ * R₀ * |s|) * (Ku * |s| ^ 2) :=
          mul_le_mul hU₁₀ hu₂₀ (norm_nonneg _) (by positivity)
      _ = K₁ * R₀ * Ku * |s| ^ 3 := by ring
  have hnorm_u22 : ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted u₂ u₂) k₀‖ ≤
      Ku ^ 2 * |s| ^ 3 := by
    let u₂₀ := PeriodicWiener.inclCLM (Nat.zero_le 2) u₂
    have hinc : PeriodicWiener.inclCLM (Nat.zero_le 2) (PeriodicWiener.mulWeighted u₂ u₂) =
        PeriodicWiener.mulWeighted u₂₀ u₂₀ :=
      PeriodicWiener.ext_apply fun _ ↦ by simp [u₂₀]
    rw [← PeriodicWiener.coeff_inclCLM (Nat.zero_le 2), hinc]
    refine (PeriodicWiener.norm_coeff_le _ k₀).trans ((PeriodicWiener.lemma_one u₂₀ u₂₀).trans ?_)
    have hu₂₀ : ‖u₂₀‖ ≤ Ku * |s| ^ 2 := (PeriodicWiener.norm_inclCLM_le _ u₂).trans hu2_le
    have hs43 : |s| ^ 4 ≤ |s| ^ 3 := by
      rw [show |s| ^ 4 = |s| ^ 3 * |s| by ring]
      exact (mul_le_mul_of_nonneg_left hs1 (pow_nonneg (abs_nonneg s) 3)).trans_eq (mul_one _)
    calc ‖u₂₀‖ * ‖u₂₀‖ ≤ (Ku * |s| ^ 2) * (Ku * |s| ^ 2) :=
          mul_le_mul hu₂₀ hu₂₀ (norm_nonneg _) (by positivity)
      _ = Ku ^ 2 * |s| ^ 4 := by ring
      _ ≤ Ku ^ 2 * |s| ^ 3 := mul_le_mul_of_nonneg_left hs43 (sq_nonneg _)
  have hD_norm : ‖-cF - (((s ^ 2 * (γ * ω * (k₀ : ℝ) * w.2 + muCoeff h k₀) : ℝ) : ℂ) +
      ((s ^ 2 * (-(γ * ω * (k₀ : ℝ)) * w.1 + nuCoeff h k₀) : ℝ) : ℂ) * Complex.I)‖ ≤
      C * |s| ^ (2 + 1) := by
    rw [hcF_eq, PeriodicWiener.coeff_add, PeriodicWiener.coeff_smul]
    have ht1 : ‖((2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ u₂) k₀‖ ≤
        2 * K₁ * R₀ * Ku * |s| ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
      exact (mul_le_mul_of_nonneg_left hnorm_U1u2 zero_le_two).trans_eq (by ring)
    have ht2 : ‖(s : ℂ) * ((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀)‖ ≤ A * Ktot ^ 2 * |s| ^ 3 := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_intCast, Complex.norm_I, mul_one,
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
        show ((k₀.natAbs : ℝ)) = |(k₀ : ℝ)| by
          rw [← Int.cast_natCast k₀.natAbs, Int.natCast_natAbs, Int.cast_abs]]
      have hm := mul_le_mul_of_nonneg_left hnorm_U2 (by positivity : 0 ≤ |s| * |γ * ω| * |(k₀ : ℝ)|)
      calc |s| * |γ * ω| * (|(k₀ : ℝ)| * ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀‖)
          = |s| * |γ * ω| * |(k₀ : ℝ)| *
              ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀‖ := by ring
        _ ≤ |s| * |γ * ω| * |(k₀ : ℝ)| * (Ktot ^ 2 * |s| ^ 2) := hm
        _ = A * Ktot ^ 2 * |s| ^ 3 := by
            dsimp only [A]; rw [abs_mul (γ * ω) (k₀ : ℝ)]; ring
    have htri : ‖((2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ u₂) k₀ +
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted u₂ u₂) k₀ -
        (s : ℂ) * ((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
          PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀)‖ ≤
        ‖((2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ u₂) k₀‖ +
        ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted u₂ u₂) k₀‖ +
        ‖(s : ℂ) * ((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
          PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hpow3 : (2 + 1 : ℕ) = 3 := rfl
    rw [hpow3]
    have hC_ge : 2 * K₁ * R₀ * Ku + Ku ^ 2 + A * Ktot ^ 2 ≤ C := by dsimp only [C]; linarith
    have hmul_C := mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (abs_nonneg s) 3)
    linarith [htri, ht1, hnorm_u22, ht2, hmul_C]
  have heq_vec : scaledBifurcationMap γ la ω p h hR ((s * w.1, s * w.2), s) - s ^ 2 • G w =
      ((-cF - (((s ^ 2 * (γ * ω * (k₀ : ℝ) * w.2 + muCoeff h k₀) : ℝ) : ℂ) +
        ((s ^ 2 * (-(γ * ω * (k₀ : ℝ)) * w.1 + nuCoeff h k₀) : ℝ) : ℂ) * Complex.I)).re,
       (-cF - (((s ^ 2 * (γ * ω * (k₀ : ℝ) * w.2 + muCoeff h k₀) : ℝ) : ℂ) +
        ((s ^ 2 * (-(γ * ω * (k₀ : ℝ)) * w.1 + nuCoeff h k₀) : ℝ) : ℂ) * Complex.I)).im) := by
    rw [scaledBifurcationMap]
    change ((-cF).re, (-cF).im) - s ^ 2 • G w = _
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, G, skewLinearMap_def, Complex.sub_re,
        Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
      ring
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, G, skewLinearMap_def, Complex.sub_im,
        Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
      ring
  rw [heq_vec, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans hD_norm

/-- Under `IsSimpleResonance`, `γ ≠ 0`, and `(muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0)`, the equation
with `ε`-rescaled forcing `resFullOp γ la ω p (ε • h) (U ε) ε = 0` has a real-analytic branch
`U : ℝ → PeriodicWiener 2` (`U 0 = 0`, `ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0`) for all nonzero `ε`
with `|ε| < δ` satisfying `c * |ε| ≤ ‖U ε‖ ≤ C * |ε|`, `Tendsto U (𝓝[≠] 0) (𝓝 0)`, and exact
leading-order `pairMode` asymptotics determined by `linearRootThm3` up to `O(ε^2)`. -/
theorem theorem_three (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hγ : γ ≠ 0)
    (hmode : (muCoeff h k₀, nuCoeff h k₀) ≠ (0, 0)) :
    let w₀ := linearRootThm3 (γ * ω * (k₀ : ℝ)) (muCoeff h k₀) (nuCoeff h k₀)
    ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2,
      U 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧
      (∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        resFullOp γ la ω p (ε • h) (U ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε ^ 2 • h) (U ε) ∧
        IsLatticeSolution (ε * γ) la ω p (ε ^ 2 • h) (fun n t ↦ U ε (ω * t + p * n)) ∧
        c * |ε| ≤ ‖U ε‖ ∧ ‖U ε‖ ≤ C * |ε| ∧
        ‖U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * ε ^ 2) ∧
      Tendsto U (𝓝[≠] 0) (𝓝 0) := by
  intro w₀
  have hα : γ * ω * (k₀ : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hγ hR.omega_ne_zero) (Int.cast_ne_zero.mpr hR.k₀_ne_zero)
  have hw₀_ne : w₀ ≠ (0, 0) := by
    intro hw₀_eq
    apply hmode
    have h1 : nuCoeff h k₀ / (γ * ω * (k₀ : ℝ)) = 0 := by
      simpa [w₀, linearRootThm3_def] using congrArg Prod.fst hw₀_eq
    have h2 : -muCoeff h k₀ / (γ * ω * (k₀ : ℝ)) = 0 := by
      simpa [w₀, linearRootThm3_def] using congrArg Prod.snd hw₀_eq
    exact Prod.ext (neg_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right hα))
      ((div_eq_zero_iff.mp h1).resolve_right hα)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let G := skewLinearMap (γ * ω * (k₀ : ℝ)) (muCoeff h k₀) (nuCoeff h k₀)
  have hΦ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (scaledBifurcationMap γ la ω p h hR) ((0, 0), 0) := by
    let proj : PeriodicWiener 0 →L[ℝ] ℝ × ℝ :=
      (-(Complex.reCLM.comp (PeriodicWiener.coeffCLM 0 k₀))).prod
        (-(Complex.imCLM.comp (PeriodicWiener.coeffCLM 0 k₀)))
    let inMap : (ℝ × ℝ) × ℝ → PeriodicWiener 2 := fun p_arg ↦
      pairModeRealCLM' 2 k₀ hR.k₀_ne_zero p_arg.1 + (scaledU2 γ la ω p h hR p_arg).1
    have hcu : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (fun p_arg ↦ (scaledU2 γ la ω p h hR p_arg).1) ((0, 0), 0) :=
      (resRangeSubmodule 2 k₀).subtypeL.contDiff.contDiffAt.comp ((0, 0), 0)
        (ContDiffAt.contDiffAt_implicitFunction _ _ _)
    have hin : ContDiffAt ℝ (⊤ : WithTop ℕ∞) inMap ((0, 0), 0) :=
      ((pairModeRealCLM' 2 k₀ hR.k₀_ne_zero).contDiff.contDiffAt.comp ((0, 0), 0)
        contDiffAt_fst).add hcu
    let L₁ : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0 :=
      PeriodicWiener.deriv1CLM.comp (PeriodicWiener.inclCLM (Nat.le_succ 1))
    have hfull : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (fun p_arg : (ℝ × ℝ) × ℝ ↦ resFullOp γ la ω p (p_arg.2 • h) (inMap p_arg) p_arg.2)
        ((0, 0), 0) := by
      have heq : (fun p_arg : (ℝ × ℝ) × ℝ ↦
          resFullOp γ la ω p (p_arg.2 • h) (inMap p_arg) p_arg.2) =
          fun p_arg ↦ resLinOp la ω p (inMap p_arg) -
            quadLinear 0 la ω p (PeriodicWiener.mulWeighted (inMap p_arg) (inMap p_arg)) +
            (p_arg.2 * (γ * ω)) • (L₁ (inMap p_arg) +
              L₁ (PeriodicWiener.mulWeighted (inMap p_arg) (inMap p_arg))) -
            (p_arg.2 ^ 2) • h := by
        funext p_arg
        change scaledFullOp γ la ω p h (inMap p_arg) p_arg.2 = _
        rw [scaledFullOp_eq]; simp [L₁]
      rw [heq]
      have hquad := (PeriodicWiener.contDiff_clm_mulSelf (quadLinear 0 la ω p)).contDiffAt.comp
        ((0, 0), 0) hin
      have hquadL1 := (PeriodicWiener.contDiff_clm_mulSelf L₁).contDiffAt.comp ((0, 0), 0) hin
      have hderiv : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
          (fun p_arg : (ℝ × ℝ) × ℝ ↦ (p_arg.2 * (γ * ω)) •
            (L₁ (inMap p_arg) + L₁ (PeriodicWiener.mulWeighted (inMap p_arg) (inMap p_arg))))
          ((0, 0), 0) :=
        ((contDiffAt_snd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.2)
            ((0, 0), 0)).mul contDiffAt_const).smul
          ((L₁.contDiff.contDiffAt.comp ((0, 0), 0) hin).add hquadL1)
      have hforce : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
          (fun p_arg : (ℝ × ℝ) × ℝ ↦ (p_arg.2 ^ 2) • h) ((0, 0), 0) :=
        ((contDiffAt_snd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.2)
          ((0, 0), 0)).pow 2).smul contDiffAt_const
      exact ((((resLinOp la ω p).contDiff.contDiffAt.comp ((0, 0), 0) hin).sub hquad).add
        hderiv).sub hforce
    have hmap : scaledBifurcationMap γ la ω p h hR =
        proj ∘ fun p_arg : (ℝ × ℝ) × ℝ ↦
          resFullOp γ la ω p (p_arg.2 • h) (inMap p_arg) p_arg.2 := by
      funext p_arg
      simp only [scaledBifurcationMap, Function.comp_apply, proj, inMap, pairModeRealCLM'_apply,
        ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.comp_apply,
        PeriodicWiener.coeffCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [hmap]
    exact proj.contDiff.contDiffAt.comp ((0, 0), 0) hfull
  have hG : ContDiff ℝ (⊤ : WithTop ℕ∞) G := contDiff_skewLinearMap _ _ _
  have hroot : G w₀ = (0, 0) := skewLinearMap_linearRootThm3 _ _ hα
  have hinv : (fderiv ℝ G w₀).IsInvertible := isInvertible_fderiv_skewLinearMap _ _ w₀ hα
  obtain ⟨_, _, _, δ₁, hδ₁, C₁, hC₁, _, _, w, hw0, hw_cd, hbranch, _, hbounds⟩ :=
    exists_analytic_branch_of_rescaled_jet (σ := 1) hΦ hG (by omega : 1 ≤ 2) (by omega : 1 ≤ 1)
      (thm3_jet_remainder γ la ω p h hR) hroot hinv
  have hev_Q : ∀ᶠ p_arg : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), 0),
      resProjCLM 0 k₀ hR.k₀_ne_zero (resFullOp γ la ω p (p_arg.2 • h)
        (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          ((p_arg.1.1 : ℂ) + (p_arg.1.2 : ℂ) * Complex.I) + (scaledU2 γ la ω p h hR p_arg).1)
        p_arg.2) = 0 := by
    filter_upwards [((contDiff_scaledEqMap γ la ω p h hR).contDiffAt
      (x := (((0, 0), 0), 0))).eventually_apply_implicitFunction (by simp)
      (isInvertible_scaledEqMap_inr γ la ω p h hR)] with p_arg hp
    rw [scaledEqMap_zero] at hp
    exact congrArg Subtype.val hp
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hev_Q
  obtain ⟨Cu, hCu, hevU⟩ := exists_scaledU2_quad_bound γ la ω p h hR
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hevU
  let r₀ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  let R := ‖w₀‖ + C₁ * δ₁ + 1
  have hR_pos : 0 < R := by positivity
  let Cu' : ℝ := Cu * (R ^ 2 + 1)
  let δ := min (min (min δ₁ 1) (min (r₀ / (2 * R)) (r₀ / 2)))
    (min (‖w₀‖ / (2 * C₁)) (‖w₀‖ / (4 * (Cu' + 1))))
  have hδ_pos : 0 < δ := by positivity
  let c : ℝ := ‖w₀‖ / 4
  let K₁ : ℝ := 4 * ((k₀ : ℝ) ^ 2 + 1)
  let C_rem : ℝ := Cu' + K₁ * C₁
  let C : ℝ := K₁ * R + C_rem + 1
  let U : ℝ → PeriodicWiener 2 := fun ε ↦
    PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
      (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I) +
    (scaledU2 γ la ω p h hR ((ε * (w ε).1, ε * (w ε).2), ε)).1
  have hU0 : U 0 = 0 := by
    simp only [U, zero_mul, Complex.ofReal_zero, add_zero, pairMode_zero_eq_zero, Prod.mk_zero_zero]
    change (0 : PeriodicWiener 2) + (scaledU2 γ la ω p h hR ((0, 0), 0)).1 = 0
    rw [scaledU2_zero]
    exact zero_add _
  have hU_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 := by
    let argf : ℝ → (ℝ × ℝ) × ℝ := fun ε ↦ ((ε * (w ε).1, ε * (w ε).2), ε)
    have harg0 : argf 0 = ((0, 0), 0) := by simp [argf]
    have harg_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) argf 0 :=
      (((contDiffAt_id.mul (contDiff_fst.contDiffAt.comp 0 hw_cd)).prodMk
        (contDiffAt_id.mul (contDiff_snd.contDiffAt.comp 0 hw_cd))).prodMk contDiffAt_id)
    have hu2_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (scaledU2 γ la ω p h hR) (argf 0) := by
      rw [harg0]
      exact ((contDiff_scaledEqMap γ la ω p h hR).contDiffAt
        (x := (((0, 0), 0), 0))).contDiffAt_implicitFunction (by simp)
        (isInvertible_scaledEqMap_inr γ la ω p h hR)
    have hU_eq : U = fun ε ↦ pairModeRealCLM' 2 k₀ hR.k₀_ne_zero (argf ε).1 +
        (resRangeSubmodule 2 k₀).subtypeL (scaledU2 γ la ω p h hR (argf ε)) :=
      funext fun ε ↦ by simp [U, argf, pairModeRealCLM'_apply]
    rw [hU_eq]
    exact ((pairModeRealCLM' 2 k₀ hR.k₀_ne_zero).contDiff.contDiffAt.comp 0
      (contDiff_fst.contDiffAt.comp 0 harg_cd)).add
      ((resRangeSubmodule 2 k₀).subtypeL.contDiff.contDiffAt.comp 0
        (hu2_cd.comp 0 harg_cd))
  have hmain : ∀ ε : ℝ, |ε| < δ →
      resFullOp γ la ω p (ε • h) (U ε) ε = 0 ∧
      c * |ε| ≤ ‖U ε‖ ∧ ‖U ε‖ ≤ C * |ε| ∧
      ‖U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * ε ^ 2 := by
    intro ε hε_lt
    have hε1 : |ε| < 1 :=
      hε_lt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hε_δ1 : |ε| < δ₁ :=
      hε_lt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hε_r0a : |ε| < r₀ / (2 * R) :=
      hε_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hε_r0b : |ε| < r₀ / 2 :=
      hε_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hε_w0a : |ε| < ‖w₀‖ / (2 * C₁) :=
      hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_w0b : |ε| < ‖w₀‖ / (4 * (Cu' + 1)) :=
      hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hb_s := hbounds ε hε_δ1
    have hw_norm : ‖w ε‖ ≤ R := by
      have htri := norm_add_le (w ε - w₀) w₀
      rw [sub_add_cancel] at htri
      have : C₁ * |ε| ≤ C₁ * δ₁ := mul_le_mul_of_nonneg_left hε_δ1.le hC₁.le
      dsimp only [R]; linarith [hb_s.1]
    let arg : (ℝ × ℝ) × ℝ := ((ε * (w ε).1, ε * (w ε).2), ε)
    have harg_norm : ‖arg.1‖ ≤ |ε| * R := by
      rw [show arg.1 = ε • w ε by ext <;> simp [arg], norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hw_norm (abs_nonneg ε)
    have harg_ball : ∀ r' : ℝ, r₀ ≤ r' → arg ∈ Metric.ball ((0, 0), (0 : ℝ)) r' := fun r' hr' ↦ by
      rw [Metric.mem_ball, dist_eq_norm,
        show arg - ((0, 0), (0 : ℝ)) = arg by ext <;> simp, Prod.norm_def, Real.norm_eq_abs]
      have h1 : ‖arg.1‖ < r₀ := by
        calc ‖arg.1‖ ≤ |ε| * R := harg_norm
          _ < (r₀ / (2 * R)) * R := mul_lt_mul_of_pos_right hε_r0a hR_pos
          _ = r₀ / 2 := by field_simp [hR_pos.ne']
          _ < r₀ := by linarith
      exact (max_lt h1 (by change |ε| < r₀; linarith [hε_r0b])).trans_le hr'
    have hQ : resProjCLM 0 k₀ hR.k₀_ne_zero (resFullOp γ la ω p (ε • h) (U ε) ε) = 0 :=
      hr₁_sub (harg_ball r₁ (min_le_left _ _))
    have hbif_zero : scaledBifurcationMap γ la ω p h hR arg = (0, 0) := by
      have := (hbranch ε hε_δ1).2
      simpa [arg] using this
    have hsol : resFullOp γ la ω p (ε • h) (U ε) ε = 0 := by
      let F := resFullOp γ la ω p (ε • h) (U ε) ε
      have hker : F ∈ resKernelSubmodule 0 k₀ := (resProjCLM_eq_zero_iff hR.k₀_ne_zero).mp hQ
      have hre : (PeriodicWiener.coeff F k₀).re = 0 := by
        have h1 := congrArg Prod.fst hbif_zero
        change -(PeriodicWiener.coeff F k₀).re = 0 at h1
        linarith
      have him : (PeriodicWiener.coeff F k₀).im = 0 := by
        have h2 := congrArg Prod.snd hbif_zero
        change -(PeriodicWiener.coeff F k₀).im = 0 at h2
        linarith
      have hc0 : PeriodicWiener.coeff F k₀ = 0 := Complex.ext hre him
      refine PeriodicWiener.ext_coeff fun k ↦ ?_
      rw [PeriodicWiener.coeff_zero]
      rcases eq_or_ne k k₀ with rfl | hk1
      · exact hc0
      · rcases eq_or_ne k (-k₀) with rfl | hk2
        · rw [PeriodicWiener.coeff_neg_mode, hc0, star_zero]
        · exact (mem_resKernelSubmodule_iff.mp hker) k hk1 hk2
    have hu2_bd : ‖(scaledU2 γ la ω p h hR arg).1‖ ≤ Cu' * ε ^ 2 := by
      have hev := hr₂_sub (harg_ball r₂ (min_le_right _ _))
      have harg1_sq : ‖arg.1‖ ^ 2 ≤ R ^ 2 * ε ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) harg_norm 2
        linarith [show (|ε| * R) ^ 2 = R ^ 2 * ε ^ 2 by rw [mul_pow, sq_abs]; ring]
      have he2 : |arg.2| ^ 2 = ε ^ 2 := sq_abs ε
      have h1 : ‖arg.1‖ ^ 2 + |arg.2| ^ 2 ≤ (R ^ 2 + 1) * ε ^ 2 := by linarith
      exact hev.trans ((mul_le_mul_of_nonneg_left h1 hCu.le).trans_eq (by dsimp only [Cu']; ring))
    have hlead : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ K₁ * C₁ * ε ^ 2 := by
      have hpm := norm_pairModeReal_sub_le k₀ hR.k₀_ne_zero (ε * (w ε).1, ε * (w ε).2)
        (ε * w₀.1, ε * w₀.2)
      exact hpm.trans ((mul_le_mul_of_nonneg_left hb_s.2.1 (by positivity)).trans_eq (by ring))
    have hasymp_rem : ‖U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C_rem * ε ^ 2 := by
      have hU_eq : U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I) =
          (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I) -
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I)) +
          (scaledU2 γ la ω p h hR arg).1 := by
        dsimp only [U, arg]; abel
      rw [hU_eq]
      have htri := norm_add_le
        (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I))
        (scaledU2 γ la ω p h hR arg).1
      dsimp only [C_rem]; linarith [htri, hlead, hu2_bd]
    have hasymp : ‖U ε - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((ε * w₀.1 : ℝ) : ℂ) + ((ε * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * ε ^ 2 := by
      refine hasymp_rem.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      dsimp only [C]; linarith [show 0 ≤ K₁ * R by positivity]
    have hnormU : ‖U ε‖ ≤ C * |ε| := by
      have hU1 : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I)‖ ≤ K₁ * R * |ε| := by
        have hpm := norm_pairModeReal_le k₀ hR.k₀_ne_zero arg.1
        exact hpm.trans ((mul_le_mul_of_nonneg_left harg_norm (by positivity)).trans_eq (by ring))
      have heps21 : ε ^ 2 ≤ |ε| := by
        rw [← sq_abs, sq]
        exact (mul_le_mul_of_nonneg_left hε1.le (abs_nonneg ε)).trans_eq (mul_one _)
      have htri : ‖U ε‖ ≤ ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I)‖ +
          ‖(scaledU2 γ la ω p h hR arg).1‖ := norm_add_le _ _
      have hu2_lin : ‖(scaledU2 γ la ω p h hR arg).1‖ ≤ C_rem * |ε| := by
        calc ‖(scaledU2 γ la ω p h hR arg).1‖ ≤ Cu' * ε ^ 2 := hu2_bd
          _ ≤ Cu' * |ε| := mul_le_mul_of_nonneg_left heps21 (by positivity)
          _ ≤ C_rem * |ε| := mul_le_mul_of_nonneg_right
              (by dsimp only [C_rem]; linarith [show 0 ≤ K₁ * C₁ by positivity]) (abs_nonneg ε)
      have hC_ge : K₁ * R * |ε| + C_rem * |ε| ≤ C * |ε| := by
        have h1 : K₁ * R + C_rem ≤ C := by dsimp only [C]; linarith
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg ε)).trans_eq' (by ring)
      linarith [htri, hU1, hu2_lin, hC_ge]
    have hnormU_ge : c * |ε| ≤ ‖U ε‖ := by
      have hge1 : (‖w₀‖ / 2) * |ε| ≤ ‖ε • w ε‖ := by
        have htri := norm_add_le (w₀ - w ε) (w ε)
        rw [sub_add_cancel] at htri
        have hdiff : ‖w₀ - w ε‖ ≤ C₁ * |ε| := by rw [norm_sub_rev]; exact hb_s.1
        have hC1e : C₁ * |ε| ≤ ‖w₀‖ / 2 := by
          calc C₁ * |ε| ≤ C₁ * (‖w₀‖ / (2 * C₁)) := mul_le_mul_of_nonneg_left hε_w0a.le hC₁.le
            _ = ‖w₀‖ / 2 := by field_simp [hC₁.ne']
        have hwe : ‖w₀‖ / 2 ≤ ‖w ε‖ := by linarith
        rw [norm_smul, Real.norm_eq_abs, mul_comm |ε|]
        exact mul_le_mul_of_nonneg_right hwe (abs_nonneg ε)
      have hpm : ‖ε • w ε‖ ≤ ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I)‖ := by
        have h1 := norm_pairModeReal_ge k₀ hR.k₀_ne_zero arg.1
        rwa [show arg.1 = ε • w ε from Prod.ext rfl rfl] at h1
      have htri := norm_add_le (U ε) (-(scaledU2 γ la ω p h hR arg).1)
      have hsub_u : U ε + -(scaledU2 γ la ω p h hR arg).1 =
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [U, arg]; abel
      rw [hsub_u, norm_neg] at htri
      have hCue : Cu' * ε ^ 2 ≤ (‖w₀‖ / 4) * |ε| := by
        have hpos : 0 < Cu' + 1 := by positivity
        have hlt : (Cu' + 1) * |ε| ≤ ‖w₀‖ / 4 := by
          calc (Cu' + 1) * |ε| ≤ (Cu' + 1) * (‖w₀‖ / (4 * (Cu' + 1))) :=
                mul_le_mul_of_nonneg_left hε_w0b.le hpos.le
            _ = ‖w₀‖ / 4 := by field_simp [hpos.ne']
        have hle : Cu' * |ε| ≤ ‖w₀‖ / 4 := by nlinarith [abs_nonneg ε]
        rw [← sq_abs, sq]
        have hprod : (Cu' * |ε|) * |ε| ≤ (‖w₀‖ / 4) * |ε| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg ε)
        linarith
      dsimp only [c]; linarith [htri, hge1, hpm, hu2_bd, hCue]
    exact ⟨hsol, hnormU_ge, hnormU, hasymp⟩
  refine ⟨δ, hδ_pos, c, by positivity, C, by positivity, U, hU0, hU_cd, fun ε _ hε_lt ↦ ?_, ?_⟩
  · obtain ⟨hsol, hnormU_ge, hnormU, hasymp⟩ := hmain ε hε_lt
    obtain ⟨htw, hlat⟩ := lattice_of_resFullOp hR hsol
    rw [smul_smul, ← sq] at htw
    have hlat2 : IsLatticeSolution (ε * γ) la ω p (ε ^ 2 • h) (fun n t ↦ U ε (ω * t + p * n)) := by
      rw [isLatticeSolution_def] at hlat ⊢
      refine ⟨hlat.1, fun n t ↦ ?_⟩
      have hsub := hlat.2 n t
      dsimp only [Pi.smul_apply, smul_eq_mul] at hsub ⊢
      have heq1 : (ε • h : PeriodicWiener 0).toFun (ω * t + p * n) = ε * h.toFun (ω * t + p * n) :=
        PeriodicWiener.coe_smul ε h (ω * t + p * n)
      rw [heq1] at hsub
      nlinarith [sq ε]
    exact ⟨hsol, htw, hlat2, hnormU_ge, hnormU, hasymp⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    refine ⟨min δ (η / (2 * C)), by positivity, fun {ε} _ hdist ↦ ?_⟩
    have hε_abs : |ε| < min δ (η / (2 * C)) := by simpa [Real.dist_eq] using hdist
    have h1 := (hmain ε (hε_abs.trans_le (min_le_left _ _))).2.2.1
    have h2 : |ε| < η / (2 * C) := hε_abs.trans_le (min_le_right _ _)
    have hCpos : 0 < C := by positivity
    rw [dist_zero_right]
    calc ‖U ε‖ ≤ C * |ε| := h1
      _ < C * (η / (2 * C)) := mul_lt_mul_of_pos_left h2 hCpos
      _ = η / 2 := by field_simp [hCpos.ne']
      _ < η := by linarith

end TheoremThree

end Papers.arxiv_2401_14108

