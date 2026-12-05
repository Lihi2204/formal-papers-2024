module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/


public import Papers.arxiv_2412_09590.Defs
public import Papers.arxiv_2412_09590.ShearEigenmode

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynamic Shear-Eigenmode Joint Witnesses and Unnormalized Mean Counterexample

This module constructs joint smooth and dissipative measure-valued solution witnesses on
$[0, T] \times \mathbb{T}^d$ ($d \ge 2$) from the dynamic shear-eigenmode family
`(shearDensity, shearVel)` of `ShearEigenmode.lean`, verifying non-vacuity of the combined
hypotheses of Theorem 2.1 and Theorem 2.2 under standard Lean axioms, and formalizes the
counterexample refuting the unnormalized torus-mean compatibility inequality
(`\eqref{compatibility second}`, `\eqref{compatibility first}`) on constant equilibria.

## Main declarations

- `Papers.«arxiv-2412.09590».shearYoungMeasure`,
  `Papers.«arxiv-2412.09590».shear_isSmoothEulerAlignmentSol`,
  `Papers.«arxiv-2412.09590».shear_isDissipativeMeasureValuedSol`: dynamic time-dependent joint
  smooth + DMV witness with strictly positive alignment dissipation.
- `Papers.«arxiv-2412.09590».constEqDensity`, `Papers.«arxiv-2412.09590».constEqVel`,
  `Papers.«arxiv-2412.09590».constEqYoungMeasure`,
  `Papers.«arxiv-2412.09590».constEq_isSmoothEulerAlignmentSol`,
  `Papers.«arxiv-2412.09590».constEq_isDissipativeMeasureValuedSol`,
  `Papers.«arxiv-2412.09590».erratum_unnormalized_mean_compatibility_false`: constant equilibrium
  refutation of unnormalized torus-mean compatibility.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2
  (`\label{dissipative weak solution}`, `\label{DD1}`, `\eqref{compatibility second}`,
  `\label{first result}`, `\label{second result}`) and Section 3 (`\eqref{compatibility first}`).

## Formalization notes

- In `arXiv:2412.09590` (`main.tex`), Section 2
  (`\eqref{compatibility second}`) and Section 3 (`\eqref{compatibility first}`), the spatial
  averages $\bar{\mathbf{v}}(t) = \int_{\mathbb{T}^d} \langle \nu_{t,x}; \mathbf{v} \rangle\,dx$
  and $\bar{\mathbf{U}}(t) = \int_{\mathbb{T}^d} \mathbf{U}(t, x)\,dx$ omit the torus volume
  normalization $(2\pi)^{-d}$. On the constant equilibrium $(1, \mathbf{e}_0)$ with test field
  $\mathbf{U} \equiv 0$, the right-hand side vanishes while the left-hand side equals
  $\tau (2\pi)^d (1 - (2\pi)^d)^2 > 0$, refuting the unnormalized compatibility inequality for
  every constant $C_\lambda \in \mathbb{R}$ (`erratum_unnormalized_mean_compatibility_false`).
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Joint witnesses for smooth and dissipative measure-valued solutions -/

/-- **Smooth solution witness**: for $d \ge 2$, $T > 0$, $\lambda \in (0, 1)$, and $r_0 > 0$,
`(shearDensity r₀, shearVel d lam r₀ 0)` is a non-degenerate time-dependent classical smooth
solution of the Euler alignment system. -/
theorem shear_isSmoothEulerAlignmentSol {d : ℕ} [NeZero d] (hd : 2 ≤ d) {T lam γ r₀ : ℝ}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hr₀ : 0 < r₀) :
    IsSmoothEulerAlignmentSol T lam γ (shearDensity r₀) (shearVel d lam r₀ 0) where
  r_c1 := by
    have hsd : shearDensity r₀ = fun _ (_ : PeriodicTorus d) ↦ r₀ :=
      funext₂ fun t x ↦ shearDensity_def r₀ t x
    rw [hsd]
    exact isC1SpaceTime_const T r₀
  U_c1 := isC1SpaceTime_shearVel d T lam r₀ 0
  U_c2 t _ := (isSmoothTorus_shearVel d lam r₀ 0 t).isC2Torus
  U_c2_bdd := ⟨2, zero_le_two, fun t ht ↦ torusC2Bound_shearVel_le hlam0 hlam1 hr₀ le_rfl ht.1⟩
  r_pos t _ x := by rw [shearDensity_def]; exact hr₀
  continuity_eq t ht x := by
    have hdt : spaceTimeDt T (shearDensity r₀) t x = 0 := by
      rw [spaceTimeDt_def]
      simp_rw [shearDensity_def]
      exact (hasDerivWithinAt_const t (Icc 0 T) r₀).derivWithin
        (uniqueDiffOn_Icc hT t ht)
    have hdiv : torusDiv (fun y ↦ shearDensity r₀ t y • shearVel d lam r₀ 0 t y) x = 0 := by
      simp only [shearDensity_def]
      rw [torusDiv_smul (isSmoothTorus_const r₀).isC2Torus.isC1Torus
        (isSmoothTorus_shearVel d lam r₀ 0 t).isC2Torus.isC1Torus x,
        torusDiv_shearVel hd, mul_zero, add_zero]
      have hgr : torusGrad (fun _ : PeriodicTorus d ↦ r₀) x = 0 := by
        apply PiLp.ext; intro j
        rw [torusGrad_apply, torusPartDeriv_const_zero]; simp
      rw [hgr, inner_zero_left]
    rw [hdt, hdiv, add_zero]
  momentum_eq t ht x := by
    rw [spaceTimeDt_shearVel hT lam r₀ 0 ht x, torusConvDeriv_shearVel hd]
    have hgr : torusGrad (fun y ↦ pressure γ (shearDensity r₀ t y)) x = 0 := by
      apply PiLp.ext; intro j
      rw [torusGrad_apply]
      simp_rw [shearDensity_def]
      exact torusPartDeriv_const_zero j (pressure γ r₀) x
    rw [hgr, smul_zero, add_zero, add_zero]
    have hev := alignmentForcePV_const_density_sin_mode (lam := lam) r₀
      (Real.exp (-(shearDecayRate d lam r₀ 0) * t)) (EuclideanSpace.single (1 : Fin d) (1 : ℝ)) x
    have hrate : shearDecayRate d lam r₀ 0 = r₀ * alignmentEigenvalue d lam := by
      rw [shearDecayRate_def, zero_div, add_zero]
    have h0 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d) = 0 := Fin.ext rfl
    rw [hrate, h0] at hev
    have hsd : shearDensity (d := d) r₀ t = fun _ ↦ r₀ :=
      funext fun y ↦ shearDensity_def r₀ t y
    have hsv : shearVel d lam r₀ 0 t = fun y ↦
        (Real.exp (-(r₀ * alignmentEigenvalue d lam) * t) *
          Real.sin (torusCenteredRep y (0 : Fin d))) •
          EuclideanSpace.single (1 : Fin d) (1 : ℝ) := by
      funext y; rw [shearVel_def, hrate]
    rw [hsd, hsv, hrate]
    exact hev.symm

private lemma eq_of_mem_support_dirac {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a z : α}
    (hz : z ∈ Measure.support (Measure.dirac a)) : z = a := by
  by_contra hne
  have hfreq := Measure.mem_support_iff.mp hz
  have h0 : Measure.dirac a {a}ᶜ = 0 := by
    rw [Measure.dirac_apply' a (measurableSet_singleton a).compl]
    simp
  have hev : ∀ᶠ u in (nhds z).smallSets, ¬ (0 < Measure.dirac a u) := by
    filter_upwards [Filter.eventually_smallSets_subset.mpr
      (isClosed_singleton.isOpen_compl.mem_nhds hne)] with u hu
    exact not_lt.mpr ((measure_mono hu).trans h0.le)
  exact hfreq hev

private lemma dirac_nonlocal_diss_integrable {d : ℕ} [NeZero d] {T lam r₀ : ℝ}
    (hT : 0 ≤ T) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC1SpaceTime T u) :
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure
        (fun q : ℝ × PeriodicTorus d ↦ Measure.dirac (mkState r₀ (u q.1 q.2))) (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  obtain ⟨M, hM0, hM⟩ := hu.torusC1Norm_bdd hT
  have hkern := integrable_prod_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
  let C := (Real.toNNReal r₀ : ℝ) * (Real.toNNReal r₀ : ℝ) * M ^ 2
  have hdom : IntegrableOn
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        C * (‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)))
      (Ioo 0 T ×ˢ univ) volume := by
    have h1 : Integrable (fun _ : ℝ ↦ C) (volume.restrict (Ioo 0 T)) :=
      integrableOn_const (by simp : volume (Ioo 0 T) < ⊤).ne
    have hprod := h1.mul_prod hkern
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have heq : (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure
        (fun q : ℝ × PeriodicTorus d ↦ Measure.dirac (mkState r₀ (u q.1 q.2))) (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) =
      fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        (Real.toNNReal r₀ : ℝ) * (Real.toNNReal r₀ : ℝ) * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2) := by
    funext ⟨t, p⟩
    dsimp only [uncurry]
    rw [binaryTensorYoungMeasure_apply, Measure.dirac_prod_dirac, youngPairing_dirac]
    simp only [mkState_def, stateDensity_mk, stateVel_mk]
  rw [heq]
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        (Real.toNNReal r₀ : ℝ) * (Real.toNNReal r₀ : ℝ) * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2))
      (volume.restrict (Ioo 0 T ×ˢ univ)) := by
    have hc1 : ContinuousOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ u q.1 q.2.1)
        (Icc 0 T ×ˢ univ) :=
      hu.continuousOn.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have hc2 : ContinuousOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ u q.1 q.2.2)
        (Icc 0 T ×ˢ univ) :=
      hu.continuousOn.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have hca : AEStronglyMeasurable
        (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          (Real.toNNReal r₀ : ℝ) * (Real.toNNReal r₀ : ℝ) * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2)
        (volume.restrict (Ioo 0 T ×ˢ univ)) :=
      ((continuousOn_const.mul ((hc1.sub hc2).norm.pow 2)).mono
        (prod_mono Ioo_subset_Icc_self Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    have hm : Measurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        periodicFracKernel lam (q.2.1 - q.2.2)) :=
      (measurable_periodicFracKernel lam).comp
        ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))
    exact hca.mul hm.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with ⟨t, p⟩ htp
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))
    (periodicFracKernel_nonneg lam _))]
  have htIcc : t ∈ Icc 0 T := ⟨htp.1.1.le, htp.1.2.le⟩
  have hlip : ‖u t p.1 - u t p.2‖ ≤ M * ‖torusCenteredRep (p.1 - p.2)‖ :=
    (norm_sub_le_of_isC1Torus (hu.isC1Torus htIcc) p.1 p.2).trans
      (mul_le_mul_of_nonneg_right (hM t htIcc) (norm_nonneg _))
  have hsq : ‖u t p.1 - u t p.2‖ ^ 2 ≤ M ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 := by
    calc ‖u t p.1 - u t p.2‖ ^ 2
        ≤ (M * ‖torusCenteredRep (p.1 - p.2)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = M ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 := by ring
  dsimp [C]
  calc (Real.toNNReal r₀ : ℝ) * (Real.toNNReal r₀ : ℝ) * ‖u t p.1 - u t p.2‖ ^ 2 *
        periodicFracKernel lam (p.1 - p.2)
      ≤ (Real.toNNReal r₀ : ℝ) * (Real.toNNReal r₀ : ℝ) *
          (M ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2) * periodicFracKernel lam (p.1 - p.2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (mul_self_nonneg _))
          (periodicFracKernel_nonneg lam _)
    _ = (Real.toNNReal r₀ : ℝ) * (Real.toNNReal r₀ : ℝ) * M ^ 2 *
          (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) := by ring

private lemma dirac_compatibility_of_isC1SpaceTime {d : ℕ} [NeZero d] {T lam r₀ : ℝ}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hr₀ : 0 < r₀)
    {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC1SpaceTime T u) :
    let ν : ℝ × PeriodicTorus d → Measure (StateSpace d) :=
      fun p ↦ Measure.dirac (mkState r₀ (u p.1 p.2))
    ∃ C_lam > 0, ∀ (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)), IsC1SpaceTime T U →
      ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
          youngPairing (ν (t, x)) (fun z ↦
            ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
              (U t x - torusMean (U t))‖ ^ 2)) ≤
        C_lam * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) +
        C_lam * (0 : ℝ) := by
  intro ν
  set C_P := (Real.sqrt d * Real.pi) ^ ((d : ℝ) + 2 * lam) / (2 * (2 * Real.pi) ^ d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hCP_pos : 0 < C_P := div_pos
    (Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) Real.pi_pos) _) (by positivity)
  obtain ⟨M_u, hMu0, hMu⟩ := hu.torusC1Norm_bdd hT.le
  refine ⟨C_P / r₀ ^ 2, div_pos hCP_pos (sq_pos_of_pos hr₀), fun U hU ↦ ?_⟩
  obtain ⟨M_U, hMU0, hMU⟩ := hU.torusC1Norm_bdd hT.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hIoo_sub : Ioo 0 τ ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩
  have hpt : ∀ t ∈ Ioo 0 τ,
      (∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
        ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
          (U t x - torusMean (U t))‖ ^ 2)) ≤
      (C_P / r₀ ^ 2) * ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 *
            ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2) := fun t ht ↦ by
    set f : PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun x ↦ u t x - U t x
    have hf_c1 : IsC1Torus f := (hu.isC1Torus (hIoo_sub ht)).sub (hU.isC1Torus (hIoo_sub ht))
    have hf_lp : MemLp f 2 volume := by
      obtain ⟨C, hC⟩ := (isCompact_range hf_c1.continuous.norm).bddAbove
      exact MemLp.of_bound hf_c1.continuous.aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ hC ⟨x, rfl⟩)
    have hf_E : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        ‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) volume := by
      have hkern := integrable_prod_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
      have hmeas : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
          ‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) volume :=
        ((((hf_c1.continuous.comp continuous_fst).sub
          (hf_c1.continuous.comp continuous_snd)).norm.pow 2).aestronglyMeasurable).mul
          ((measurable_periodicFracKernel lam).comp (measurable_fst.sub measurable_snd)
            |>.aestronglyMeasurable)
      refine (hkern.const_mul (torusC1Norm f ^ 2)).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg lam _))]
      have hlip := norm_sub_le_of_isC1Torus hf_c1 p.1 p.2
      calc ‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)
          ≤ (torusC1Norm f * ‖torusCenteredRep (p.1 - p.2)‖) ^ 2 *
              periodicFracKernel lam (p.1 - p.2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlip 2)
              (periodicFracKernel_nonneg lam _)
        _ = torusC1Norm f ^ 2 *
              (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) := by ring
    have hu_int : Integrable (u t) volume :=
      (hu.isC1Torus (hIoo_sub ht)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hU_int : Integrable (U t) volume :=
      (hU.isC1Torus (hIoo_sub ht)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmean : torusMean f = torusMean (u t) - torusMean (U t) := torusMean_sub hu_int hU_int
    have hlhs : (∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
          ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
            (U t x - torusMean (U t))‖ ^ 2)) =
        ∫ x : PeriodicTorus d, ‖f x - torusMean f‖ ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [ν, youngPairing_dirac, youngMeanVel_dirac, stateVel_mkState, f, hmean]
      congr 2; abel
    have hrhs : ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2) =
        r₀ ^ 2 * ∫ p : PeriodicTorus d × PeriodicTorus d,
          ‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [ν]
      rw [binaryTensorYoungMeasure_def, fiberBinaryTensorMeasure_apply, Measure.dirac_prod_dirac]
      simp_rw [youngPairing_dirac, stateDensity_mkState_of_nonneg hr₀.le, stateVel_mkState]
      have hsub : (u t p.1 - u t p.2) - (U t p.1 - U t p.2) = f p.1 - f p.2 := by
        dsimp [f]; abel
      rw [hsub]; ring
    rw [hlhs, hrhs]
    calc ∫ x : PeriodicTorus d, ‖f x - torusMean f‖ ^ 2
        ≤ C_P * ∫ p : PeriodicTorus d × PeriodicTorus d,
            ‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2) :=
          benyi_oh_fractional_poincare hlam0 hf_lp hf_E
      _ = (C_P / r₀ ^ 2) * (r₀ ^ 2 * ∫ p : PeriodicTorus d × PeriodicTorus d,
            ‖f p.1 - f p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) := by
          field_simp [hr₀.ne']
  have hintL : IntegrableOn (fun t ↦ ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
      ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
        (U t x - torusMean (U t))‖ ^ 2)) (Ioo 0 τ) volume := by
    have hmean_meas : ∀ {v : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)},
        IsC1SpaceTime T v →
        AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦ torusMean (v q.1))
          ((volume.restrict (Ioo 0 τ)).prod volume) := fun {v} hv ↦ by
      have hv_int : Integrable (uncurry v) ((volume.restrict (Ioo 0 τ)).prod volume) := by
        have hon := (hv.continuousOn.integrableOn_compact (μ := volume)
          (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono hIoo_sub Subset.rfl)
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hon
      have hm_t : AEStronglyMeasurable (fun t : ℝ ↦ torusMean (v t))
          (volume.restrict (Ioo 0 τ)) := by
        simp_rw [torusMean_def]
        exact hv_int.integral_prod_left.aestronglyMeasurable.const_smul ((2 * Real.pi) ^ d)⁻¹
      exact hm_t.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hu_meas : AEStronglyMeasurable (uncurry u) ((volume.restrict (Ioo 0 τ)).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
      exact (hu.continuousOn.mono (prod_mono hIoo_sub Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    have hU_meas : AEStronglyMeasurable (uncurry U) ((volume.restrict (Ioo 0 τ)).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
      exact (hU.continuousOn.mono (prod_mono hIoo_sub Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    let F : ℝ × PeriodicTorus d → ℝ := fun q ↦
      ‖(u q.1 q.2 - torusMean (u q.1)) - (U q.1 q.2 - torusMean (U q.1))‖ ^ 2
    have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioo 0 τ)).prod volume) :=
      ((hu_meas.sub (hmean_meas hu)).sub (hU_meas.sub (hmean_meas hU))).norm.pow 2
    have hmean_bd : ∀ {v : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} {Mv : ℝ},
        IsC1SpaceTime T v → (∀ t ∈ Icc 0 T, torusC1Norm (v t) ≤ Mv) →
        ∀ t ∈ Icc 0 T, ‖torusMean (v t)‖ ≤ Mv := fun {v} {Mv} hv hMv t ht ↦ by
      have hv_c := hv.isC1Torus ht
      have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
      rw [torusMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      calc ((2 * Real.pi) ^ d)⁻¹ * ‖∫ x : PeriodicTorus d, v t x‖
          ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ x : PeriodicTorus d, ‖v t x‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hpos.le)
        _ ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ _x : PeriodicTorus d, Mv := by
            refine mul_le_mul_of_nonneg_left (integral_mono
              (hv_c.continuous.norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const Mv) fun x ↦
                (norm_le_torusC1Norm hv_c x).trans (hMv t ht)) (inv_nonneg.mpr hpos.le)
        _ = Mv := by
            rw [integral_const, volume_real_periodicTorus_univ, smul_eq_mul]
            field_simp [hpos.ne']
    have hF_bd : Integrable F ((volume.restrict (Ioo 0 τ)).prod volume) := by
      refine (integrable_const ((2 * M_u + 2 * M_U) ^ 2)).mono' hF_meas ?_
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
        with ⟨t, x⟩ htx
      have ht := hIoo_sub htx.1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖u t x - torusMean (u t)‖ ≤ 2 * M_u := by
        calc ‖u t x - torusMean (u t)‖ ≤ ‖u t x‖ + ‖torusMean (u t)‖ := norm_sub_le _ _
          _ ≤ M_u + M_u := add_le_add ((norm_le_torusC1Norm (hu.isC1Torus ht) x).trans
              (hMu t ht)) (hmean_bd hu hMu t ht)
          _ = 2 * M_u := by ring
      have h2 : ‖U t x - torusMean (U t)‖ ≤ 2 * M_U := by
        calc ‖U t x - torusMean (U t)‖ ≤ ‖U t x‖ + ‖torusMean (U t)‖ := norm_sub_le _ _
          _ ≤ M_U + M_U := add_le_add ((norm_le_torusC1Norm (hU.isC1Torus ht) x).trans
              (hMU t ht)) (hmean_bd hU hMU t ht)
          _ = 2 * M_U := by ring
      have hsub : ‖(u t x - torusMean (u t)) - (U t x - torusMean (U t))‖ ≤ 2 * M_u + 2 * M_U :=
        (norm_sub_le _ _).trans (add_le_add h1 h2)
      exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
    have heqL : (fun t ↦ ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
        ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
          (U t x - torusMean (U t))‖ ^ 2)) = fun t ↦ ∫ x, F (t, x) := by
      funext t; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [ν, youngPairing_dirac, youngMeanVel_dirac, stateVel_mkState, F]
    rw [heqL]; exact hF_bd.integral_prod_left
  have hintR : IntegrableOn (fun t ↦ ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 *
          ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 τ) volume := by
    let G : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun q ↦
      r₀ ^ 2 * ‖(u q.1 q.2.1 - u q.1 q.2.2) - (U q.1 q.2.1 - U q.1 q.2.2)‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)
    have hkern := integrable_prod_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
    have hdom := by
      have h1 : Integrable (fun _ : ℝ ↦ r₀ ^ 2 * (M_u + M_U) ^ 2) (volume.restrict (Ioo 0 τ)) :=
        integrableOn_const (by simp : volume (Ioo 0 τ) < ⊤).ne
      exact h1.mul_prod hkern
    have hG_meas : AEStronglyMeasurable G ((volume.restrict (Ioo 0 τ)).prod volume) := by
      have hcu1 : ContinuousOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ u q.1 q.2.1)
          (Icc 0 T ×ˢ univ) :=
        hu.continuousOn.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun q hq ↦ ⟨hq.1, mem_univ _⟩
      have hcu2 : ContinuousOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ u q.1 q.2.2)
          (Icc 0 T ×ˢ univ) :=
        hu.continuousOn.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          fun q hq ↦ ⟨hq.1, mem_univ _⟩
      have hcU1 : ContinuousOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ U q.1 q.2.1)
          (Icc 0 T ×ˢ univ) :=
        hU.continuousOn.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun q hq ↦ ⟨hq.1, mem_univ _⟩
      have hcU2 : ContinuousOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ U q.1 q.2.2)
          (Icc 0 T ×ˢ univ) :=
        hU.continuousOn.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          fun q hq ↦ ⟨hq.1, mem_univ _⟩
      have hca : AEStronglyMeasurable
          (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
            r₀ ^ 2 * ‖(u q.1 q.2.1 - u q.1 q.2.2) - (U q.1 q.2.1 - U q.1 q.2.2)‖ ^ 2)
          (volume.restrict (Ioo 0 τ ×ˢ univ)) :=
        ((continuousOn_const.mul (((hcu1.sub hcu2).sub (hcU1.sub hcU2)).norm.pow 2)).mono
          (prod_mono hIoo_sub Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioo.prod MeasurableSet.univ)
      have hm : Measurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          periodicFracKernel lam (q.2.1 - q.2.2)) :=
        (measurable_periodicFracKernel lam).comp
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
      exact hca.mul hm.aestronglyMeasurable
    have hG_int : Integrable G ((volume.restrict (Ioo 0 τ)).prod volume) := by
      refine hdom.mono' hG_meas ?_
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
        with ⟨t, p⟩ htp
      have ht := hIoo_sub htp.1
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (periodicFracKernel_nonneg lam _))]
      have h1 : ‖u t p.1 - u t p.2‖ ≤ M_u * ‖torusCenteredRep (p.1 - p.2)‖ :=
        (norm_sub_le_of_isC1Torus (hu.isC1Torus ht) p.1 p.2).trans
          (mul_le_mul_of_nonneg_right (hMu t ht) (norm_nonneg _))
      have h2 : ‖U t p.1 - U t p.2‖ ≤ M_U * ‖torusCenteredRep (p.1 - p.2)‖ :=
        (norm_sub_le_of_isC1Torus (hU.isC1Torus ht) p.1 p.2).trans
          (mul_le_mul_of_nonneg_right (hMU t ht) (norm_nonneg _))
      have hsub : ‖(u t p.1 - u t p.2) - (U t p.1 - U t p.2)‖ ≤
          (M_u + M_U) * ‖torusCenteredRep (p.1 - p.2)‖ := calc
        ‖(u t p.1 - u t p.2) - (U t p.1 - U t p.2)‖ ≤ ‖u t p.1 - u t p.2‖ + ‖U t p.1 - U t p.2‖ :=
          norm_sub_le _ _
        _ ≤ (M_u + M_U) * ‖torusCenteredRep (p.1 - p.2)‖ := by linarith
      have hsq : ‖(u t p.1 - u t p.2) - (U t p.1 - U t p.2)‖ ^ 2 ≤
          (M_u + M_U) ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 := by
        calc ‖(u t p.1 - u t p.2) - (U t p.1 - U t p.2)‖ ^ 2
            ≤ ((M_u + M_U) * ‖torusCenteredRep (p.1 - p.2)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hsub 2
          _ = (M_u + M_U) ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 := by ring
      calc r₀ ^ 2 * ‖(u t p.1 - u t p.2) - (U t p.1 - U t p.2)‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2)
          ≤ r₀ ^ 2 * ((M_u + M_U) ^ 2 * ‖torusCenteredRep (p.1 - p.2)‖ ^ 2) *
              periodicFracKernel lam (p.1 - p.2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
              (periodicFracKernel_nonneg lam _)
        _ = r₀ ^ 2 * (M_u + M_U) ^ 2 *
              (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) := by ring
    have heqR : (fun t ↦ ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 *
            ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) = fun t ↦ ∫ p, G (t, p) := by
      funext t; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [ν]
      rw [binaryTensorYoungMeasure_def, fiberBinaryTensorMeasure_apply, Measure.dirac_prod_dirac]
      simp_rw [youngPairing_dirac, stateDensity_mkState_of_nonneg hr₀.le, stateVel_mkState]
      dsimp [G]; ring
    rw [heqR]; exact hG_int.integral_prod_left
  have hmono := setIntegral_mono_on hintL (hintR.const_mul (C_P / r₀ ^ 2)) measurableSet_Ioo hpt
  rw [integral_const_mul] at hmono
  linarith

/-- Dirac Young measure $\delta_{(r_0, \mathbf{u}_0(t, x))}$ generated by the inviscid shear
eigenmode. -/
noncomputable def shearYoungMeasure (d : ℕ) [NeZero d] (lam r₀ : ℝ)
    (p : ℝ × PeriodicTorus d) : Measure (StateSpace d) :=
  Measure.dirac (mkState r₀ (shearVel d lam r₀ 0 p.1 p.2))

lemma shearYoungMeasure_def (d : ℕ) [NeZero d] (lam r₀ : ℝ) (p : ℝ × PeriodicTorus d) :
    shearYoungMeasure d lam r₀ p = Measure.dirac (mkState r₀ (shearVel d lam r₀ 0 p.1 p.2)) := by
  rfl

private lemma binaryTensorYoungMeasure_shearYoungMeasure (d : ℕ) [NeZero d] (lam r₀ t : ℝ)
    (p : PeriodicTorus d × PeriodicTorus d) :
    binaryTensorYoungMeasure (shearYoungMeasure d lam r₀) (t, p) =
      Measure.dirac (mkState r₀ (shearVel d lam r₀ 0 t p.1),
        mkState r₀ (shearVel d lam r₀ 0 t p.2)) := by
  rw [binaryTensorYoungMeasure_def, fiberBinaryTensorMeasure_apply]
  exact Measure.dirac_prod_dirac

/-- **Dissipative measure-valued solution witness**: for $d \ge 2$, $T > 0$, $\lambda \in (0, 1)$,
$r_0 > 0$, `(shearYoungMeasure d lam r₀, 0)` is a non-degenerate time-dependent DMV solution with
strictly positive alignment dissipation (`shear_nonlocal_diss_pos`), simultaneously witnessing joint
non-vacuity of the smooth-and-DMV hypotheses of Theorem 2.2. -/
theorem shear_isDissipativeMeasureValuedSol {d : ℕ} [NeZero d] (hd : 2 ≤ d) {T lam γ r₀ : ℝ}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hr₀ : 0 < r₀) :
    IsDissipativeMeasureValuedSol T lam γ
      (fun x ↦ shearYoungMeasure d lam r₀ (0, x)) (shearYoungMeasure d lam r₀) (fun _ ↦ 0) where
  young_ν := isYoungMeasure_dirac <|
    ((continuous_mkState d).comp (continuous_const.prodMk
      (continuous_uncurry_shearVel d lam r₀ 0))).measurable
  young_ν₀ := isYoungMeasure_dirac <|
    ((continuous_mkState d).comp (continuous_const.prodMk
      (isSmoothTorus_shearVel d lam r₀ 0 0).isC2Torus.isC1Torus.continuous)).measurable
  init_energy_integrable := by
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · rw [shearYoungMeasure_def]; exact integrable_dirac (by simp)
    · simp_rw [shearYoungMeasure_def, youngPairing_dirac, energyIntegrand_def,
        stateDensity_mkState_of_nonneg hr₀.le, stateVel_mkState]
      exact ((continuous_const.mul ((isSmoothTorus_shearVel d lam r₀ 0 0).isC2Torus.isC1Torus
        |>.continuous.norm.pow 2)).add continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  energy_bdd := by
    refine ⟨(r₀ ^ γ + r₀) * (2 * Real.pi) ^ d, by positivity, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_, ?_⟩
    · rw [shearYoungMeasure_def]; exact integrable_dirac (by simp)
    · simp_rw [shearYoungMeasure_def, youngPairing_dirac, stateDensity_mkState_of_nonneg hr₀.le,
        stateVel_mkState]
      exact (continuous_const.add (continuous_const.mul
        ((isSmoothTorus_shearVel d lam r₀ 0 t).isC2Torus.isC1Torus.continuous.norm.pow 2)))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hle : ∀ x : PeriodicTorus d,
          youngPairing (shearYoungMeasure d lam r₀ (t, x))
            (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) ≤
            r₀ ^ γ + r₀ := fun x ↦ by
        simp only [shearYoungMeasure_def, youngPairing_dirac, stateDensity_mkState_of_nonneg hr₀.le,
          stateVel_mkState]
        have hα : 0 < shearDecayRate d lam r₀ 0 := shearDecayRate_pos hlam0 hlam1 hr₀ le_rfl
        have hexp : Real.exp (-(shearDecayRate d lam r₀ 0) * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        have hw : ‖EuclideanSpace.single (1 : Fin d) (1 : ℝ)‖ = 1 := by simp
        have hnorm : ‖shearVel d lam r₀ 0 t x‖ ≤ 1 := by
          rw [shearVel_def, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-(shearDecayRate d lam r₀ 0) * t) *
                |Real.sin (torusCenteredRep x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)|
              ≤ 1 * 1 := mul_le_mul hexp (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hnsq : ‖shearVel d lam r₀ 0 t x‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (shearVel d lam r₀ 0 t x)]
        nlinarith
      calc ∫ x : PeriodicTorus d, youngPairing (shearYoungMeasure d lam r₀ (t, x))
              (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)
          ≤ ∫ _x : PeriodicTorus d, (r₀ ^ γ + r₀) := by
            refine integral_mono ?_ (integrable_const _) hle
            simp_rw [shearYoungMeasure_def, youngPairing_dirac,
              stateDensity_mkState_of_nonneg hr₀.le, stateVel_mkState]
            exact (continuous_const.add (continuous_const.mul
              ((isSmoothTorus_shearVel d lam r₀ 0 t).isC2Torus.isC1Torus.continuous.norm.pow 2)))
                |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        _ = (r₀ ^ γ + r₀) * (2 * Real.pi) ^ d := by
            rw [integral_const, volume_real_periodicTorus_univ, smul_eq_mul, mul_comm]
  D_meas := aestronglyMeasurable_const
  D_nonneg := Eventually.of_forall fun _ ↦ le_rfl
  D_bdd := ⟨0, le_rfl, Eventually.of_forall fun _ ↦ le_rfl⟩
  continuity_defect := by
    refine ⟨0, 0, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl, fun ψ hψ ↦ ?_⟩
    refine ⟨by simp, Eventually.of_forall fun t ↦ by simp, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le⟩
    simp only [shearYoungMeasure_def, youngDensity_dirac, youngMomentum_dirac,
      stateDensity_mkState_of_nonneg hr₀.le, stateVel_mkState, inner_smul_left]
    have hcont := shear_continuity_eq hd lam r₀ 0 ψ hψ hτ'
    simp only [shearDensity_def] at hcont
    simpa [Pi.zero_apply, continuityDefectPairing_zero, add_zero, real_inner_comm, mul_comm]
      using hcont
  momentum_defect := by
    refine ⟨0, 0, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl, fun φ hφ ↦ ?_⟩
    refine ⟨by simp, Eventually.of_forall fun t ↦ by simp, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le⟩
    have hmom := shear_momentum_eq_of_eps_zero hd (γ := γ) (r₀ := r₀) hT hlam0 hlam1 φ hφ hτ'
    simp only [shearYoungMeasure_def, binaryTensorYoungMeasure_shearYoungMeasure,
      youngMomentum_dirac, youngPairing_dirac, stateDensity_mkState_of_nonneg hr₀.le,
      stateVel_mkState, inner_smul_left, Pi.zero_apply, momentumDefectPairing_zero, integral_zero,
      add_zero]
    exact hmom
  nonlocal_diss_integrable :=
    dirac_nonlocal_diss_integrable hT.le hlam0 hlam1 (isC1SpaceTime_shearVel d T lam r₀ 0)
  energy_ineq := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have he := shear_energy_eq (d := d) (γ := γ) hlam0 hlam1 hr₀ le_rfl hτ.1.le 0
    simp only [shearDensity_def, zero_mul, add_zero] at he
    simp only [shearYoungMeasure_def, binaryTensorYoungMeasure_shearYoungMeasure,
      youngPairing_dirac, energyIntegrand_def, stateDensity_mkState_of_nonneg hr₀.le,
      stateVel_mkState, add_zero]
    exact he.le
  compatibility :=
    dirac_compatibility_of_isC1SpaceTime hT hlam0 hlam1 hr₀ (isC1SpaceTime_shearVel d T lam r₀ 0)
  support_lower := by
    refine ⟨r₀, hr₀, Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_⟩
    intro z hz
    rw [shearYoungMeasure_def] at hz
    rw [eq_of_mem_support_dirac hz, mem_ofPred_eq, stateDensity_mkState_of_nonneg hr₀.le]

/-! ### 2. Erratum 2: Counterexample to the unnormalized torus-mean compatibility condition -/

/-- Constant unit density equilibrium $\varrho(t, x) \equiv 1$ on $\mathbb{T}^d$. -/
def constEqDensity {d : ℕ} (_t : ℝ) (_x : PeriodicTorus d) : ℝ := 1

/-- Constant nonzero unit velocity equilibrium $\mathbf{u}(t, x) \equiv \mathbf{e}_0$ on
$\mathbb{T}^d$ ($d \ge 1$). -/
noncomputable def constEqVel (d : ℕ) [NeZero d] (_t : ℝ) (_x : PeriodicTorus d) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (0 : Fin d) (1 : ℝ)

/-- Dirac Young measure $\delta_{(1, \mathbf{e}_0)}$ of the constant equilibrium
$(1, \mathbf{e}_0)$. -/
noncomputable def constEqYoungMeasure (d : ℕ) [NeZero d]
    (_p : ℝ × PeriodicTorus d) : Measure (StateSpace d) :=
  Measure.dirac (mkState 1 (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))

private lemma continuous_sum_univ {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] [Fintype ι] {f : ι → X → E}
    (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hfin : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hfin Finset.univ

/-- The constant nonzero-velocity equilibrium $(1, \mathbf{e}_0)$ is a classical smooth solution
of the Euler alignment system for every $d \ge 1$. -/
theorem constEq_isSmoothEulerAlignmentSol {d : ℕ} [NeZero d] (T lam γ : ℝ) :
    IsSmoothEulerAlignmentSol T lam γ constEqDensity (constEqVel d) where
  r_c1 := isC1SpaceTime_const T 1
  U_c1 := isC1SpaceTime_const T (EuclideanSpace.single (0 : Fin d) (1 : ℝ))
  U_c2 _ _ := (isSmoothTorus_const _).isC2Torus
  U_c2_bdd := ⟨0, le_rfl, fun t _ ↦ by
    rw [torusC2Bound_def]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hpd : torusPartDeriv j (constEqVel d t) = 0 := by
      funext z; exact torusPartDeriv_const_zero j _ z
    change torusC1Norm (torusPartDeriv j (constEqVel d t)) ≤ 0
    rw [torusC1Norm_def]
    refine add_nonpos (csSup_le (Set.range_nonempty _) ?_)
      (Finset.sum_nonpos fun k _ ↦ csSup_le (Set.range_nonempty _) ?_)
    · rintro _ ⟨x, rfl⟩; simp [hpd]
    · rintro _ ⟨x, rfl⟩
      rw [hpd]
      change ‖torusPartDeriv k (fun _ : PeriodicTorus d ↦ (0 : EuclideanSpace ℝ (Fin d))) x‖ ≤ 0
      rw [torusPartDeriv_const_zero]; simp⟩
  r_pos _ _ _ := zero_lt_one
  continuity_eq t _ x := by
    have hdt : spaceTimeDt T constEqDensity t x = 0 := by
      rw [spaceTimeDt_def]
      exact congrFun (derivWithin_const (Icc 0 T) (1 : ℝ)) t
    have hdiv : torusDiv (fun y ↦ constEqDensity t y • constEqVel d t y) x = 0 := by
      rw [torusDiv_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change torusPartDeriv j (fun _ : PeriodicTorus d ↦
        (1 : ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) x j = 0
      rw [torusPartDeriv_const_zero]; simp
    rw [hdt, hdiv, add_zero]
  momentum_eq t _ x := by
    have hdt : spaceTimeDt T (constEqVel d) t x = 0 := by
      rw [spaceTimeDt_def]
      exact congrFun (derivWithin_const (Icc 0 T) (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) t
    have hconv : torusConvDeriv (constEqVel d t) x (constEqVel d t x) = 0 := by
      rw [torusConvDeriv_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change (constEqVel d t x j) •
        torusPartDeriv j (fun _ : PeriodicTorus d ↦ EuclideanSpace.single (0 : Fin d) (1 : ℝ)) x = 0
      rw [torusPartDeriv_const_zero, smul_zero]
    have hgr : torusGrad (fun y ↦ pressure γ (constEqDensity t y)) x = 0 := by
      apply PiLp.ext; intro j; rw [torusGrad_apply]
      exact torusPartDeriv_const_zero j (pressure γ 1) x
    have hpv : alignmentForcePV lam (constEqDensity t) (constEqVel d t) x = 0 := by
      rw [alignmentForcePV_def]
      have hz : ∀ z : PeriodicTorus d,
          alignmentForceSymIntegrand lam (constEqDensity t) (constEqVel d t) x z = 0 :=
        fun z ↦ by simp [alignmentForceSymIntegrand_def, constEqVel]
      simp [hz]
    rw [hdt, hconv, hgr, smul_zero, add_zero, add_zero, hpv]

private lemma constEq_continuity_defect {d : ℕ} [NeZero d] {T : ℝ} (hT : 0 < T) :
    ∃ (rC : ℝ → Fin d → SignedMeasure (PeriodicTorus d)) (χ : ℝ → ℝ),
      IntegrableOn χ (Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ χ t) ∧
      ∀ (ψ : ℝ → PeriodicTorus d → ℝ), IsC1SpaceTime T ψ →
        IntegrableOn (fun t ↦ continuityDefectPairing (rC t) (ψ t)) (Ioo 0 T) volume ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          |continuityDefectPairing (rC t) (ψ t)| ≤ χ t * (0 : ℝ) * torusC1Norm (ψ t)) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
          (∫ x : PeriodicTorus d, youngDensity (constEqYoungMeasure d (τ, x)) * ψ τ x) -
            (∫ x : PeriodicTorus d, youngDensity (constEqYoungMeasure d (0, x)) * ψ 0 x) =
          (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
            (youngDensity (constEqYoungMeasure d (t, x)) * spaceTimeDt T ψ t x +
              ⟪youngMomentum (constEqYoungMeasure d (t, x)), torusGrad (ψ t) x⟫)) +
          ∫ t in Ioo 0 τ, continuityDefectPairing (rC t) (ψ t)) := by
  refine ⟨0, 0, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl, fun ψ hψ ↦ ?_⟩
  refine ⟨by simp, Eventually.of_forall fun t ↦ by simp, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le⟩
  have hIoo_sub : Ioo 0 τ ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  simp only [constEqYoungMeasure, youngDensity_dirac, youngMomentum_dirac,
    stateDensity_mkState_of_nonneg zero_le_one, stateVel_mkState, one_smul, one_mul,
    Pi.zero_apply, continuityDefectPairing_zero, integral_zero, add_zero]
  have hgr : ∀ t ∈ Ioo 0 τ, ∫ x : PeriodicTorus d, ⟪e₀, torusGrad (ψ t) x⟫ = 0 := fun t ht ↦ by
    have hpt : ∀ x : PeriodicTorus d, ⟪e₀, torusGrad (ψ t) x⟫ = torusPartDeriv 0 (ψ t) x :=
      fun x ↦ by simp [e₀, EuclideanSpace.inner_single_left, torusGrad_apply]
    simp_rw [hpt]
    exact integral_torusPartDeriv_eq_zero (hψ.isC1Torus (hIoo_sub ht)) 0
  have hinner : ∀ t ∈ Ioo 0 τ,
      ∫ x : PeriodicTorus d, (spaceTimeDt T ψ t x + ⟪e₀, torusGrad (ψ t) x⟫) =
        ∫ x : PeriodicTorus d, spaceTimeDt T ψ t x := fun t ht ↦ by
    have htIcc := hIoo_sub ht
    have h1 : Integrable (fun x ↦ spaceTimeDt T ψ t x) volume :=
      (hψ.continuousOn_spaceTimeDt.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨htIcc, mem_univ x⟩).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x ↦ ⟪e₀, torusGrad (ψ t) x⟫) volume :=
      (Continuous.inner (𝕜 := ℝ) continuous_const
        (hψ.continuousOn_torusGrad.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨htIcc, mem_univ x⟩)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_add h1 h2, hgr t ht, add_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hint_prod : Integrable (uncurry (spaceTimeDt T ψ))
      ((volume.restrict (Ioo 0 τ)).prod volume) := by
    have hon := (hψ.continuousOn_spaceTimeDt.integrableOn_compact (μ := volume)
      (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono hIoo_sub Subset.rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hon
  rw [integral_integral_swap hint_prod]
  simp_rw [integral_Ioo_spaceTimeDt hψ hτ.1.le hτ.2.le]
  exact (integral_sub
    ((hψ.isC1Torus hτ').continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hψ.isC1Torus ⟨le_rfl, hT.le⟩).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm

private lemma constEq_momentum_defect {d : ℕ} [NeZero d] {T lam γ : ℝ} (hT : 0 < T) :
    ∃ (rM : ℝ → Fin d → Fin d → SignedMeasure (PeriodicTorus d)) (ξ : ℝ → ℝ),
      IntegrableOn ξ (Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ ξ t) ∧
      ∀ (φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)), IsC1SpaceTime T φ →
        IntegrableOn (fun t ↦ momentumDefectPairing (rM t) (φ t)) (Ioo 0 T) volume ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          |momentumDefectPairing (rM t) (φ t)| ≤ ξ t * (0 : ℝ) * torusC1Norm (φ t)) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
          (∫ x : PeriodicTorus d, ⟪youngMomentum (constEqYoungMeasure d (τ, x)), φ τ x⟫) -
            (∫ x : PeriodicTorus d, ⟪youngMomentum (constEqYoungMeasure d (0, x)), φ 0 x⟫) =
          (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
            (⟪youngMomentum (constEqYoungMeasure d (t, x)), spaceTimeDt T φ t x⟫ +
              youngPairing (constEqYoungMeasure d (t, x))
                (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
              youngPairing (constEqYoungMeasure d (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
                torusDiv (φ t) x)) -
          (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
            youngPairing (binaryTensorYoungMeasure (constEqYoungMeasure d) (t, p))
              (fun w ↦ stateDensity w.1 * stateDensity w.2 *
                ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
              periodicFracKernel lam (p.1 - p.2)) +
          ∫ t in Ioo 0 τ, momentumDefectPairing (rM t) (φ t)) := by
  refine ⟨0, 0, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl, fun φ hφ ↦ ?_⟩
  refine ⟨by simp, Eventually.of_forall fun _ ↦ by simp, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le⟩
  have hIoo_sub : Ioo 0 τ ⊆ Icc 0 T := fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hbin : ∀ t (p : PeriodicTorus d × PeriodicTorus d),
      binaryTensorYoungMeasure (constEqYoungMeasure d) (t, p) =
        Measure.dirac (mkState 1 e₀, mkState 1 e₀) := fun _ _ ↦ by
    rw [binaryTensorYoungMeasure_def, fiberBinaryTensorMeasure_apply]
    exact Measure.dirac_prod_dirac
  simp only [hbin, constEqYoungMeasure, youngMomentum_dirac, youngPairing_dirac,
    stateDensity_mkState_of_nonneg zero_le_one, stateVel_mkState, one_smul, one_mul, sub_self,
    inner_zero_left, mul_zero, zero_mul, integral_zero, sub_zero, Pi.zero_apply,
    momentumDefectPairing_zero, add_zero]
  have hconv0 : ∀ t ∈ Ioo 0 τ,
      ∫ x : PeriodicTorus d, ⟪torusConvDeriv (φ t) x e₀, e₀⟫ = 0 := fun t ht ↦ by
    have hφt := hφ.isC1Torus (hIoo_sub ht)
    have hpt : ∀ x : PeriodicTorus d, torusConvDeriv (φ t) x e₀ = torusPartDeriv 0 (φ t) x :=
      fun x ↦ by
        rw [torusConvDeriv_def, Finset.sum_eq_single (0 : Fin d)
          (fun j _ hj ↦ by
            have he : e₀ j = 0 := by simp [e₀, hj]
            rw [he, zero_smul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have h0 : e₀ 0 = 1 := by simp [e₀]
        rw [h0, one_smul]
    have hcomm : ∀ x : PeriodicTorus d,
        ⟪torusPartDeriv 0 (φ t) x, e₀⟫ = ⟪e₀, torusPartDeriv 0 (φ t) x⟫ :=
      fun x ↦ real_inner_comm _ _
    simp_rw [hpt, hcomm]
    change ∫ x : PeriodicTorus d, innerSL ℝ e₀ (torusPartDeriv 0 (φ t) x) = 0
    rw [(innerSL ℝ e₀).integral_comp_comm
        ((hφt.continuous_torusPartDeriv 0).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      integral_torusPartDeriv_eq_zero hφt 0, map_zero]
  have hinner : ∀ t ∈ Ioo 0 τ,
      ∫ x : PeriodicTorus d, (⟪e₀, spaceTimeDt T φ t x⟫ +
          ⟪torusConvDeriv (φ t) x e₀, e₀⟫ + pressure γ 1 * torusDiv (φ t) x) =
        ∫ x : PeriodicTorus d, ⟪e₀, spaceTimeDt T φ t x⟫ := fun t ht ↦ by
    have htIcc := hIoo_sub ht
    have hφt := hφ.isC1Torus htIcc
    have h1 : Integrable (fun x ↦ ⟪e₀, spaceTimeDt T φ t x⟫) volume :=
      (Continuous.inner (𝕜 := ℝ) continuous_const
        (hφ.continuousOn_spaceTimeDt.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨htIcc, mem_univ x⟩)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x ↦ ⟪torusConvDeriv (φ t) x e₀, e₀⟫) volume := by
      have hc : Continuous (fun x ↦ torusConvDeriv (φ t) x e₀) := by
        simp_rw [torusConvDeriv_def]
        exact continuous_sum_univ fun j ↦
          (continuous_const (y := e₀ j)).smul (hφt.continuous_torusPartDeriv j)
      exact (Continuous.inner (𝕜 := ℝ) hc continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun x ↦ pressure γ 1 * torusDiv (φ t) x) volume :=
      (continuous_const.mul (hφ.continuousOn_torusDiv.comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨htIcc, mem_univ x⟩))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiv0 : ∫ x : PeriodicTorus d, pressure γ 1 * torusDiv (φ t) x = 0 := by
      rw [integral_const_mul, integral_torusDiv_eq_zero hφt, mul_zero]
    have h12 : Integrable (fun x ↦ ⟪e₀, spaceTimeDt T φ t x⟫ +
        ⟪torusConvDeriv (φ t) x e₀, e₀⟫) volume := h1.add h2
    change ∫ x, ((⟪e₀, spaceTimeDt T φ t x⟫ + ⟪torusConvDeriv (φ t) x e₀, e₀⟫) +
        pressure γ 1 * torusDiv (φ t) x) = _
    rw [integral_add h12 h3, integral_add h1 h2, hconv0 t ht, hdiv0, add_zero, add_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hint_prod : Integrable (uncurry fun t x ↦ ⟪e₀, spaceTimeDt T φ t x⟫)
      ((volume.restrict (Ioo 0 τ)).prod volume) := by
    have hon := ((ContinuousOn.inner (𝕜 := ℝ) (continuousOn_const (c := e₀))
      hφ.continuousOn_spaceTimeDt).integrableOn_compact (μ := volume)
        (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono hIoo_sub Subset.rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hon
  rw [integral_integral_swap hint_prod]
  have hftc_x : ∀ x : PeriodicTorus d,
      ∫ t in Ioo 0 τ, ⟪e₀, spaceTimeDt T φ t x⟫ = ⟪e₀, φ τ x⟫ - ⟪e₀, φ 0 x⟫ := fun x ↦ by
    have hon : IntegrableOn (fun t ↦ spaceTimeDt T φ t x) (Ioo 0 τ) volume :=
      ((hφ.continuousOn_spaceTimeDt.comp (continuousOn_id.prodMk continuousOn_const)
        fun s (hs : s ∈ Icc 0 τ) ↦
          ⟨⟨hs.1, hs.2.trans hτ.2.le⟩, mem_univ x⟩).integrableOn_compact
          (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
    change ∫ t in Ioo 0 τ, innerSL ℝ e₀ (spaceTimeDt T φ t x) = _
    rw [(innerSL ℝ e₀).integral_comp_comm hon, integral_Ioo_spaceTimeDt hφ hτ.1.le hτ.2.le x]
    simp [innerSL_apply_apply, inner_sub_right]
  simp_rw [hftc_x]
  exact (integral_sub
    ((Continuous.inner (𝕜 := ℝ) continuous_const
      (hφ.isC1Torus hτ').continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    ((Continuous.inner (𝕜 := ℝ) continuous_const
      (hφ.isC1Torus ⟨le_rfl, hT.le⟩).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm

private lemma constEq_energy_ineq {d : ℕ} [NeZero d] (T lam γ : ℝ) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      (∫ x : PeriodicTorus d, youngPairing (constEqYoungMeasure d (τ, x)) (energyIntegrand γ)) +
        (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure (constEqYoungMeasure d) (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) + (0 : ℝ) ≤
      ∫ x : PeriodicTorus d, youngPairing (constEqYoungMeasure d (0, x)) (energyIntegrand γ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
  have hbin : ∀ t (p : PeriodicTorus d × PeriodicTorus d),
      binaryTensorYoungMeasure (constEqYoungMeasure d) (t, p) =
        Measure.dirac (mkState 1 (EuclideanSpace.single (0 : Fin d) (1 : ℝ)),
          mkState 1 (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) := fun _ _ ↦ by
    rw [binaryTensorYoungMeasure_def, fiberBinaryTensorMeasure_apply]
    exact Measure.dirac_prod_dirac
  have hdiss : ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure (constEqYoungMeasure d) (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2) = 0 := by
    simp only [hbin, youngPairing_dirac, stateVel_mkState, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, integral_zero]
  have hinit : ∫ x : PeriodicTorus d,
      youngPairing (constEqYoungMeasure d (τ, x)) (energyIntegrand γ) =
      ∫ x : PeriodicTorus d,
        youngPairing (constEqYoungMeasure d (0, x)) (energyIntegrand γ) := rfl
  rw [hdiss, mul_zero, add_zero, add_zero, hinit]

private lemma constEq_energy_bdd {d : ℕ} [NeZero d] (T γ : ℝ) :
    ∃ M ≥ 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ᵐ x ∂volume, Integrable
        (fun z : StateSpace d ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)
        (constEqYoungMeasure d (t, x))) ∧
      Integrable (fun x : PeriodicTorus d ↦ youngPairing (constEqYoungMeasure d (t, x))
        (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) volume ∧
      ∫ x : PeriodicTorus d, youngPairing (constEqYoungMeasure d (t, x))
        (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) ≤ M := by
  refine ⟨((1 : ℝ) ^ γ + 1) * (2 * Real.pi) ^ d, by positivity, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ _
  refine ⟨Eventually.of_forall fun _ ↦ integrable_dirac (by simp), ?_, ?_⟩
  · simp_rw [constEqYoungMeasure, youngPairing_dirac]; exact integrable_const _
  · have hw : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by simp
    have hpt : ∀ p : ℝ × PeriodicTorus d,
        youngPairing (constEqYoungMeasure d p)
          (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) =
          (1 : ℝ) ^ γ + 1 := fun _ ↦ by
      simp only [constEqYoungMeasure, youngPairing_dirac,
        stateDensity_mkState_of_nonneg zero_le_one, stateVel_mkState, hw, one_pow, mul_one]
    simp_rw [hpt, integral_const, volume_real_periodicTorus_univ, smul_eq_mul, mul_comm]
    exact le_rfl

/-- Under the repaired volume-normalized torus mean `torusMean`, `constEqYoungMeasure` is a valid
dissipative measure-valued solution with zero dissipation defect for every $d \ge 1$, $T > 0$, and
$\lambda \in (0, 1)$. -/
theorem constEq_isDissipativeMeasureValuedSol {d : ℕ} [NeZero d] {T lam γ : ℝ} (hT : 0 < T)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsDissipativeMeasureValuedSol T lam γ
      (fun x ↦ constEqYoungMeasure d (0, x)) (constEqYoungMeasure d) (fun _ ↦ 0) where
  young_ν := isYoungMeasure_dirac measurable_const
  young_ν₀ := isYoungMeasure_dirac measurable_const
  init_energy_integrable := ⟨Eventually.of_forall fun _ ↦ integrable_dirac (by simp), by
    simp_rw [constEqYoungMeasure, youngPairing_dirac]; exact integrable_const _⟩
  energy_bdd := constEq_energy_bdd T γ
  D_meas := aestronglyMeasurable_const
  D_nonneg := Eventually.of_forall fun _ ↦ le_rfl
  D_bdd := ⟨0, le_rfl, Eventually.of_forall fun _ ↦ le_rfl⟩
  continuity_defect := constEq_continuity_defect hT
  momentum_defect := constEq_momentum_defect hT
  nonlocal_diss_integrable := by
    let u₀ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
      fun _ _ ↦ EuclideanSpace.single (0 : Fin d) (1 : ℝ)
    have hceq : constEqYoungMeasure d =
        fun q : ℝ × PeriodicTorus d ↦ Measure.dirac (mkState (1 : ℝ) (u₀ q.1 q.2)) := rfl
    rw [hceq]
    exact dirac_nonlocal_diss_integrable (r₀ := 1) hT.le hlam0 hlam1
      (isC1SpaceTime_const T (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
  energy_ineq := constEq_energy_ineq T lam γ
  compatibility := by
    let u₀ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
      fun _ _ ↦ EuclideanSpace.single (0 : Fin d) (1 : ℝ)
    have hceq : constEqYoungMeasure d =
        fun q : ℝ × PeriodicTorus d ↦ Measure.dirac (mkState (1 : ℝ) (u₀ q.1 q.2)) := rfl
    rw [hceq]
    exact dirac_compatibility_of_isC1SpaceTime (r₀ := 1) hT hlam0 hlam1 zero_lt_one
      (isC1SpaceTime_const T (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
  support_lower := by
    refine ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ z hz ↦ ?_⟩
    rw [eq_of_mem_support_dirac hz, mem_ofPred_eq, stateDensity_mkState_of_nonneg zero_le_one]

/-- **Erratum 2 counterexample** (`\eqref{compatibility second}` & `\eqref{compatibility first}`):
For every $d \ge 1$, $T > 0$, $\lambda \in (0, 1)$, $\gamma \in \mathbb{R}$, and every constant
$C_\lambda \in \mathbb{R}$, the constant equilibrium $(1, \mathbf{e}_0)$ is both a smooth solution
and (with normalized `torusMean`) a dissipative measure-valued solution with $\mathcal{D} \equiv 0$,
yet with the unnormalized spatial average $\int_{\mathbb{T}^d} \langle \nu_{t,x}; \mathbf{v}
\rangle\,dx$ printed in `\eqref{compatibility second}` and `\eqref{compatibility first}`, taking
$\mathbf{U} \equiv 0$ yields left-hand side $\tau (2\pi)^d (1 - (2\pi)^d)^2 > 0$ against right-hand
side $0$, falsifying the unnormalized compatibility inequality. -/
theorem erratum_unnormalized_mean_compatibility_false {d : ℕ} (hd : 1 ≤ d) {T lam γ : ℝ}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (C_lam : ℝ) :
    have : NeZero d := ⟨by omega⟩
    IsSmoothEulerAlignmentSol T lam γ constEqDensity (constEqVel d) ∧
    IsDissipativeMeasureValuedSol T lam γ
      (fun x ↦ constEqYoungMeasure d (0, x)) (constEqYoungMeasure d) (fun _ ↦ 0) ∧
    IsC1SpaceTime T (fun (_ : ℝ) (_ : PeriodicTorus d) ↦ (0 : EuclideanSpace ℝ (Fin d))) ∧
    ¬ ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        youngPairing (constEqYoungMeasure d (t, x)) (fun z ↦
          ‖(stateVel z - ∫ y : PeriodicTorus d, youngMeanVel (constEqYoungMeasure d (t, y))) -
            ((0 : EuclideanSpace ℝ (Fin d)) -
              ∫ _y : PeriodicTorus d, (0 : EuclideanSpace ℝ (Fin d)))‖ ^ 2)) ≤
      C_lam * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure (constEqYoungMeasure d) (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 *
            ‖(stateVel w.1 - stateVel w.2) -
              ((0 : EuclideanSpace ℝ (Fin d)) - (0 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) +
      C_lam * (0 : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨constEq_isSmoothEulerAlignmentSol T lam γ,
    constEq_isDissipativeMeasureValuedSol hT hlam0 hlam1, isC1SpaceTime_const T 0, fun hcompat ↦ ?_⟩
  have hvol_pos : volume (Ioo 0 T) ≠ 0 := by
    rw [Real.volume_Ioo]; simp [hT]
  have : (ae (volume.restrict (Ioo 0 T))).NeBot := ae_neBot.mpr (by simpa)
  obtain ⟨τ, hτ_ineq, hτ_mem⟩ := (hcompat.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hbin : ∀ t (p : PeriodicTorus d × PeriodicTorus d),
      binaryTensorYoungMeasure (constEqYoungMeasure d) (t, p) =
        Measure.dirac (mkState 1 (EuclideanSpace.single (0 : Fin d) (1 : ℝ)),
          mkState 1 (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) := fun _ _ ↦ by
    rw [binaryTensorYoungMeasure_def, fiberBinaryTensorMeasure_apply]
    exact Measure.dirac_prod_dirac
  have hrhs0 :
      C_lam * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure (constEqYoungMeasure d) (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 *
            ‖(stateVel w.1 - stateVel w.2) -
              ((0 : EuclideanSpace ℝ (Fin d)) - (0 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) +
        C_lam * (0 : ℝ) = 0 := by
    simp [hbin, stateVel_mkState]
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmean_val : ∀ t, ∫ _y : PeriodicTorus d, youngMeanVel (constEqYoungMeasure d (t, _y)) =
      (2 * Real.pi) ^ d • e₀ := fun _ ↦ by
    simp_rw [constEqYoungMeasure, youngMeanVel_dirac, stateVel_mkState]
    rw [integral_const, volume_real_periodicTorus_univ]
  have hlhs_val :
      (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        youngPairing (constEqYoungMeasure d (t, x)) (fun z ↦
          ‖(stateVel z - ∫ y : PeriodicTorus d, youngMeanVel (constEqYoungMeasure d (t, y))) -
            ((0 : EuclideanSpace ℝ (Fin d)) -
              ∫ _y : PeriodicTorus d, (0 : EuclideanSpace ℝ (Fin d)))‖ ^ 2)) =
        τ * ((2 * Real.pi) ^ d * (1 - (2 * Real.pi) ^ d) ^ 2) := by
    have hinner : ∀ t : ℝ, ∫ _x : PeriodicTorus d,
        youngPairing (constEqYoungMeasure d (t, _x)) (fun z ↦
          ‖(stateVel z - ∫ y : PeriodicTorus d, youngMeanVel (constEqYoungMeasure d (t, y))) -
            ((0 : EuclideanSpace ℝ (Fin d)) -
              ∫ _y : PeriodicTorus d, (0 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) =
          (2 * Real.pi) ^ d * (1 - (2 * Real.pi) ^ d) ^ 2 := fun t ↦ by
      simp_rw [hmean_val, constEqYoungMeasure, youngPairing_dirac, stateVel_mkState,
        integral_zero, sub_zero]
      have hdiff : e₀ - (2 * Real.pi) ^ d • e₀ = (1 - (2 * Real.pi) ^ d) • e₀ := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs, integral_const,
        volume_real_periodicTorus_univ, smul_eq_mul]
    simp_rw [hinner, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hτ_mem.1.le]
  have hpi_gt : 1 < (2 * Real.pi) ^ d :=
    one_lt_pow₀ (by linarith [Real.two_le_pi]) (by omega)
  have hlhs_pos : 0 < τ * ((2 * Real.pi) ^ d * (1 - (2 * Real.pi) ^ d) ^ 2) :=
    mul_pos hτ_mem.1 (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hpi_gt.ne)))
  rw [hlhs_val, hrhs0] at hτ_ineq
  linarith

end Papers.arxiv_2412_09590
