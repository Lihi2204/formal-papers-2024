module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00671.BastinCoronSystem
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# Stability and Instability of the Closed-Loop Bastin--Coron System

This module formalizes Lyapunov energy differentiation, Grönwall estimates, and
classical-to-semigroup trajectory correspondence for the closed-loop Bastin--Coron system in
Martin Gugat, *New Lyapunov functions for systems with source terms*
(`arXiv:2410.00671`):

- **Time differentiation and Grönwall decay along $C_0$-semigroup trajectories**:
  - `HyperbolicBalance.hasDerivWithinAt_weightedBastinCoronEnergy`: exact time-derivative identity
    for `weightedBastinCoronEnergy L wPos wNeg (x t)` along classical semigroup trajectories.
  - `HyperbolicBalance.bastinCoronSemigroup_norm_le_of_weightedEnergy_decay`: exponential norm
    decay extended from the dense $H^1$ boundary-compatible domain to all of `BastinCoronState L`.
  - `HyperbolicBalance.bastinCoronSemigroup_eq_of_isClassicalBastinCoronSol`: every classical
    $C^1$ pointwise solution (`IsClassicalBastinCoronSol`) coincides on $[0, \infty)$ with the
    $C_0$-semigroup orbit `(bastinCoronSemigroup hL M k).realOperator t`.
- **Exponential stability predicate & classical trajectory decay**:
  - `HyperbolicBalance.IsExponentiallyStableBastinCoron` and
    `HyperbolicBalance.IsExponentiallyStableBastinCoron.classical_decay`: exponential $L^2(0, L)^2$
    stability of the closed-loop $C_0$-semigroup and implied exponential decay of classical $C^1$
    solutions.

## Source correspondence

- `main.tex`:
  - Section 2 (`\eqref{bastincoron1}`--`\eqref{rb15062018a}`): Lyapunov energy differentiation,
    Grönwall decay, and
      classical-to-semigroup equivalence (`hasDerivWithinAt_weightedBastinCoronEnergy`,
    `bastinCoronSemigroup_eq_of_isClassicalBastinCoronSol`, `IsExponentiallyStableBastinCoron`).
  - Concrete Lyapunov constructions (Sections 2.1, 4, and 5) are formalized in
    `Papers.arxiv_2410_00671.BastinCoronLyapunov`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 1. General Weighted Energy Differentiation and Grönwall Bounds -/

private lemma restrict_Ioo_eq_Ioc' (L : ℝ) :
    volume.restrict (Set.Ioo (0 : ℝ) L) = volume.restrict (Set.Ioc (0 : ℝ) L) :=
  Measure.restrict_congr_set (s := Set.Ioo 0 L) (t := Set.Ioc 0 L) MeasureTheory.Ioo_ae_eq_Ioc

private lemma mulBounded_of_cont {L : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 L)) :
    ∃ (C : ℝ) (_ : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 L)))
      (_ : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 L)), |w y| ≤ C), True := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact ⟨C, (hw.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc, by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simpa [Real.norm_eq_abs] using hC y (Set.Ioc_subset_Icc_self hy), trivial⟩

private lemma integrable_Ioc_mul_sq' {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) (u : IntervalL2 0 L) :
    Integrable (fun y ↦ w y * (u y) ^ 2) (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨_, hm, hb, _⟩ := mulBounded_of_cont hw
  refine (L2.integrable_inner (𝕜 := ℝ) (mulBoundedL2 w hm hb u) u).congr ?_
  filter_upwards [coeFn_mulBoundedL2 w hm hb u] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial]; ring

private lemma integrable_Ioc_mul_mul' {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) (u v : IntervalL2 0 L) :
    Integrable (fun y ↦ w y * u y * v y) (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨_, hm, hb, _⟩ := mulBounded_of_cont hw
  refine (L2.integrable_inner (𝕜 := ℝ) (mulBoundedL2 w hm hb u) v).congr ?_
  filter_upwards [coeFn_mulBoundedL2 w hm hb u] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial]; ring

private lemma integral_sq_eq_norm_sq' {L : ℝ} (u : IntervalL2 0 L) :
    ∫ y in Set.Ioc (0 : ℝ) L, (u y) ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [sq])

private lemma integral_mul_grad_mul_val {L : ℝ} (hL : 0 < L)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    ∫ y in (0 : ℝ)..L, w y * TauCeti.W1p.gradient u y * TauCeti.W1p.value u y =
      (1 / 2) * (w L * (TauCeti.W1p.intervalTraceL hL u).2 ^ 2 -
        w 0 * (TauCeti.W1p.intervalTraceL hL u).1 ^ 2 -
        ∫ y in (0 : ℝ)..L, deriv w y * (TauCeti.W1p.value u y) ^ 2) := by
  let uRep : ℝ → ℝ := fun y ↦ TauCeti.W1p.intervalRepresentativeL hL u (Set.projIcc 0 L hL.le y)
  have hu_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL u
  have hu_deriv := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL u
  have hu_sq_deriv : ∀ᵐ y, y ∈ Set.uIoc 0 L →
      HasDerivAt (uRep * uRep) (2 * uRep y * TauCeti.W1p.gradient u y) y := by
    filter_upwards [hu_deriv] with y hy hyI
    exact ((hy hyI).mul (hy hyI)).congr_deriv (by ring)
  have hibp :=
    hw.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hu_ac.mul hu_ac)
      (Eventually.of_forall fun y _ ↦ (hw.differentiable one_ne_zero y).hasDerivAt)
      hu_sq_deriv
  have hu0 : uRep 0 = (TauCeti.W1p.intervalTraceL hL u).1 := by
    simp [uRep, TauCeti.W1p.intervalTraceL_apply]
  have huL : uRep L = (TauCeti.W1p.intervalTraceL hL u).2 := by
    simp [uRep, TauCeti.W1p.intervalTraceL_apply]
  have hae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] uRep :=
    restrict_Ioo_eq_Ioc' L ▸ TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u
  have hLHS : ∫ y in (0 : ℝ)..L, w y * (2 * uRep y * TauCeti.W1p.gradient u y) =
      2 * ∫ y in (0 : ℝ)..L, w y * TauCeti.W1p.gradient u y * TauCeti.W1p.value u y := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [hae] with y hy; rw [hy]; ring
  have hRHS : ∫ y in (0 : ℝ)..L, deriv w y * (uRep * uRep) y =
      ∫ y in (0 : ℝ)..L, deriv w y * (TauCeti.W1p.value u y) ^ 2 := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
    refine integral_congr_ae ?_; filter_upwards [hae] with y hy
    simp only [Pi.mul_apply, hy]; ring
  rw [hLHS, hRHS] at hibp
  have hmul : (uRep * uRep) L = (TauCeti.W1p.intervalTraceL hL u).2 ^ 2 := by
    simp [Pi.mul_apply, huL, sq]
  have hmul0 : (uRep * uRep) 0 = (TauCeti.W1p.intervalTraceL hL u).1 ^ 2 := by
    simp [Pi.mul_apply, hu0, sq]
  rw [hmul, hmul0] at hibp; linarith

private lemma weightedInner_bastinCoronOp_lhs {L M k : ℝ} (hL : 0 < L)
    (wPos wNeg : ℝ → ℝ) {z : BastinCoronState L} (hzdom : z ∈ bastinCoronDomain hL k)
    (h1_int : Integrable
      (fun y ↦ wPos y * (-TauCeti.W1p.gradient (domainFstW1p hL hzdom) y -
        M * TauCeti.W1p.value (domainSndW1p hL hzdom) y) *
        TauCeti.W1p.value (domainFstW1p hL hzdom) y)
      (volume.restrict (Set.Ioc 0 L)))
    (h2_int : Integrable
      (fun y ↦ wNeg y * (TauCeti.W1p.gradient (domainSndW1p hL hzdom) y -
        M * TauCeti.W1p.value (domainFstW1p hL hzdom) y) *
        TauCeti.W1p.value (domainSndW1p hL hzdom) y)
      (volume.restrict (Set.Ioc 0 L))) :
    let uPos := domainFstW1p hL hzdom
    let uNeg := domainSndW1p hL hzdom
    ∫ y in (0 : ℝ)..L,
        (wPos y * z.ofLp.1 y *
            (-M • z.ofLp.2 + -lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)) y +
          wNeg y * z.ofLp.2 y *
            (-M • z.ofLp.1 + lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)) y) =
      (∫ y in (0 : ℝ)..L,
        wPos y * (-TauCeti.W1p.gradient uPos y - M * TauCeti.W1p.value uNeg y) *
          TauCeti.W1p.value uPos y) +
      (∫ y in (0 : ℝ)..L,
        wNeg y * (TauCeti.W1p.gradient uNeg y - M * TauCeti.W1p.value uPos y) *
          TauCeti.W1p.value uNeg y) := by
  dsimp only
  let uPos := domainFstW1p hL hzdom
  let uNeg := domainSndW1p hL hzdom
  have hspec := domainW1p_spec hL hzdom
  have hz1 : (z.ofLp.1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      TauCeti.W1p.value uPos := hspec.1 ▸ coeFn_w1pToBastinCoronState_fst (uPos, uNeg)
  have hz2 : (z.ofLp.2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      TauCeti.W1p.value uNeg := hspec.1 ▸ coeFn_w1pToBastinCoronState_snd (uPos, uNeg)
  have hLHS_ae1 :
      (fun y ↦ wPos y * z.ofLp.1 y *
          (-M • z.ofLp.2 + -lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)) y) =ᵐ[
        volume.restrict (Set.Ioc 0 L)]
      fun y ↦ wPos y * (-TauCeti.W1p.gradient uPos y - M * TauCeti.W1p.value uNeg y) *
        TauCeti.W1p.value uPos y := by
    filter_upwards [
      Lp.coeFn_add (-M • z.ofLp.2) (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)),
      Lp.coeFn_smul (-M) z.ofLp.2,
      Lp.coeFn_neg (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)),
      coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uPos),
      hz1, hz2] with y ha1 hs1 hn1 hg1 h1 h2
    rw [ha1, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hn1, Pi.neg_apply, hg1, h1, h2]
    ring
  have hLHS_ae2 :
      (fun y ↦ wNeg y * z.ofLp.2 y *
          (-M • z.ofLp.1 + lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)) y) =ᵐ[
        volume.restrict (Set.Ioc 0 L)]
      fun y ↦ wNeg y * (TauCeti.W1p.gradient uNeg y - M * TauCeti.W1p.value uPos y) *
        TauCeti.W1p.value uNeg y := by
    filter_upwards [
      Lp.coeFn_add (-M • z.ofLp.1) (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)),
      Lp.coeFn_smul (-M) z.ofLp.1,
      coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uNeg),
      hz1, hz2] with y ha2 hs2 hg2 h1 h2
    rw [ha2, Pi.add_apply, hs2, Pi.smul_apply, smul_eq_mul, hg2, h1, h2]
    ring
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_of_le hL.le, ← integral_add h1_int h2_int]
  exact integral_congr_ae (hLHS_ae1.add hLHS_ae2)

private lemma weightedInner_bastinCoronOp {L M k : ℝ} (hL : 0 < L)
    {wPos wNeg : ℝ → ℝ} (hwPos : ContDiff ℝ 1 wPos) (hwNeg : ContDiff ℝ 1 wNeg)
    {z : BastinCoronState L} (hzdom : z ∈ bastinCoronDomain hL k) :
    let uPos := domainFstW1p hL hzdom
    let uNeg := domainSndW1p hL hzdom
    ∫ y in (0 : ℝ)..L,
        (wPos y * z.ofLp.1 y *
            (-M • z.ofLp.2 + -lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)) y +
          wNeg y * z.ofLp.2 y *
            (-M • z.ofLp.1 + lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)) y) =
      ((1 / 2) * ∫ y in (0 : ℝ)..L,
        (deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)) +
        (1 / 2) * ((wNeg L - wPos L) * (TauCeti.W1p.intervalTraceL hL uPos).2 ^ 2 +
          (wPos 0 * k ^ 2 - wNeg 0) * (TauCeti.W1p.intervalTraceL hL uNeg).1 ^ 2) := by
  dsimp only
  let uPos := domainFstW1p hL hzdom
  let uNeg := domainSndW1p hL hzdom
  have hspec := domainW1p_spec hL hzdom
  let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
  let gPos := lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)
  let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
  let gNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)
  have hint_g1 : Integrable
      (fun y ↦ wPos y * (-TauCeti.W1p.gradient uPos y) * TauCeti.W1p.value uPos y)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine (integrable_Ioc_mul_mul' hwPos.continuous.continuousOn gPos vPos).neg.congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uPos),
      coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos)] with y h1 h2
    rw [Pi.neg_apply, h1, h2]; ring
  have hint_g2 : Integrable
      (fun y ↦ wNeg y * TauCeti.W1p.gradient uNeg y * TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine (integrable_Ioc_mul_mul' hwNeg.continuous.continuousOn gNeg vNeg).congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uNeg),
      coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y h1 h2; rw [h1, h2]
  have hint_m1 : Integrable
      (fun y ↦ M * wPos y * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine ((integrable_Ioc_mul_mul' hwPos.continuous.continuousOn vPos vNeg).const_mul M).congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos),
      coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y h1 h2
    rw [h1, h2]; ring
  have hint_m2 : Integrable
      (fun y ↦ M * wNeg y * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine ((integrable_Ioc_mul_mul' hwNeg.continuous.continuousOn vPos vNeg).const_mul M).congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos),
      coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y h1 h2
    rw [h1, h2]; ring
  have hint_d1 : Integrable (fun y ↦ deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine (integrable_Ioc_mul_sq' (hwPos.continuous_deriv le_rfl).continuousOn vPos).congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos)] with y h1; rw [h1]
  have hint_d2 : Integrable (fun y ↦ deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine (integrable_Ioc_mul_sq' (hwNeg.continuous_deriv le_rfl).continuousOn vNeg).congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y h1; rw [h1]
  have h1_int : Integrable
      (fun y ↦ wPos y * (-TauCeti.W1p.gradient uPos y - M * TauCeti.W1p.value uNeg y) *
        TauCeti.W1p.value uPos y)
      (volume.restrict (Set.Ioc 0 L)) :=
    (hint_g1.sub hint_m1).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  have h2_int : Integrable
      (fun y ↦ wNeg y * (TauCeti.W1p.gradient uNeg y - M * TauCeti.W1p.value uPos y) *
        TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) :=
    (hint_g2.sub hint_m2).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  have h3_int : Integrable
      (fun y ↦ wPos y * TauCeti.W1p.gradient uPos y * TauCeti.W1p.value uPos y)
      (volume.restrict (Set.Ioc 0 L)) :=
    hint_g1.neg.congr (.of_forall fun y ↦ by simp only [Pi.neg_apply]; ring)
  have hm_comb : Integrable
      (fun y ↦ 2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) :=
    ((hint_m1.add hint_m2).const_mul 2).congr
      (.of_forall fun y ↦ by simp only [Pi.add_apply]; ring)
  have hLHS_ae := weightedInner_bastinCoronOp_lhs hL wPos wNeg hzdom h1_int h2_int
  have h3_neg : Integrable
      (fun y ↦ -(wPos y * TauCeti.W1p.gradient uPos y * TauCeti.W1p.value uPos y))
      (volume.restrict (Set.Ioc 0 L)) := h3_int.neg
  have h3_neg_g2 : Integrable
      (fun y ↦ -(wPos y * TauCeti.W1p.gradient uPos y * TauCeti.W1p.value uPos y) +
        wNeg y * TauCeti.W1p.gradient uNeg y * TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) := h3_neg.add hint_g2
  have hm_half : Integrable
      (fun y ↦ (1 / 2) * (2 * M * (wPos y + wNeg y) *
        TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y))
      (volume.restrict (Set.Ioc 0 L)) :=
    hm_comb.const_mul (1 / 2)
  have hsplit : (∫ y in (0 : ℝ)..L,
        wPos y * (-TauCeti.W1p.gradient uPos y - M * TauCeti.W1p.value uNeg y) *
          TauCeti.W1p.value uPos y) +
      (∫ y in (0 : ℝ)..L,
        wNeg y * (TauCeti.W1p.gradient uNeg y - M * TauCeti.W1p.value uPos y) *
          TauCeti.W1p.value uNeg y) =
      -(∫ y in (0 : ℝ)..L, wPos y * TauCeti.W1p.gradient uPos y * TauCeti.W1p.value uPos y) +
      (∫ y in (0 : ℝ)..L, wNeg y * TauCeti.W1p.gradient uNeg y * TauCeti.W1p.value uNeg y) -
      (1 / 2) * ∫ y in (0 : ℝ)..L,
        2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_of_le hL.le,
      ← integral_add h1_int h2_int, ← integral_neg, ← integral_const_mul,
      ← integral_add h3_neg hint_g2, ← integral_sub h3_neg_g2 hm_half]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  have hint_d12 : Integrable
      (fun y ↦ deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
        deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)
      (volume.restrict (Set.Ioc 0 L)) := hint_d1.sub hint_d2
  have hsplitR : (∫ y in (0 : ℝ)..L,
        (deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 -
          2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y)) =
      ((∫ y in (0 : ℝ)..L, deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2) -
        ∫ y in (0 : ℝ)..L, deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2) -
      ∫ y in (0 : ℝ)..L,
        2 * M * (wPos y + wNeg y) * TauCeti.W1p.value uPos y * TauCeti.W1p.value uNeg y := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_sub hint_d12 hm_comb, integral_sub hint_d1 hint_d2]
  rw [hLHS_ae, hsplit, hsplitR,
    integral_mul_grad_mul_val hL hwPos uPos,
    integral_mul_grad_mul_val hL hwNeg uNeg, hspec.2.1, hspec.2.2]
  dsimp only [uPos, uNeg]
  ring

/-- Exact time-derivative identity for `weightedBastinCoronEnergy L wPos wNeg (x t)` along any
differentiable trajectory `x` solving `x'(t) = bastinCoronOp hL M k (x t)` in
`bastinCoronDomain hL k`. -/
theorem hasDerivWithinAt_weightedBastinCoronEnergy {L M k t : ℝ} (hL : 0 < L)
    {wPos wNeg : ℝ → ℝ} (hwPos : ContDiff ℝ 1 wPos) (hwNeg : ContDiff ℝ 1 wNeg)
    {x : ℝ → BastinCoronState L} {s : Set ℝ}
    (hxdom : x t ∈ bastinCoronDomain hL k)
    (hdx : HasDerivWithinAt x
      (bastinCoronOp hL M k ⟨x t, bastinCoronOp_domain hL M k ▸ hxdom⟩) s t) :
    HasDerivWithinAt (fun τ ↦ weightedBastinCoronEnergy L wPos wNeg (x τ))
      (((1 / 2) * ∫ y in (0 : ℝ)..L,
        (deriv wPos y * (TauCeti.W1p.value (domainFstW1p hL hxdom) y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value (domainSndW1p hL hxdom) y) ^ 2 -
          2 * M * (wPos y + wNeg y) *
            TauCeti.W1p.value (domainFstW1p hL hxdom) y *
            TauCeti.W1p.value (domainSndW1p hL hxdom) y)) +
        (1 / 2) * ((wNeg L - wPos L) *
          (TauCeti.W1p.intervalTraceL hL (domainFstW1p hL hxdom)).2 ^ 2 +
          (wPos 0 * k ^ 2 - wNeg 0) *
            (TauCeti.W1p.intervalTraceL hL (domainSndW1p hL hxdom)).1 ^ 2))
      s t := by
  obtain ⟨_, hm₁, hb₁, _⟩ := mulBounded_of_cont hwPos.continuous.continuousOn
  obtain ⟨_, hm₂, hb₂, _⟩ := mulBounded_of_cont hwNeg.continuous.continuousOn
  let M₁ := mulBoundedL2 wPos hm₁ hb₁
  let M₂ := mulBoundedL2 wNeg hm₂ hb₂
  let e : BastinCoronState L ≃L[ℝ]
      (IntervalL2 0 L × IntervalL2 0 L) :=
    WithLp.prodContinuousLinearEquiv 2 ℝ
      (IntervalL2 0 L) (IntervalL2 0 L)
  let Wop : BastinCoronState L →L[ℝ] BastinCoronState L :=
    e.symm.toContinuousLinearMap.comp ((M₁.prodMap M₂).comp e.toContinuousLinearMap)
  have hWop_apply (z : BastinCoronState L) :
      Wop z = WithLp.toLp 2 (M₁ z.ofLp.1, M₂ z.ofLp.2) := rfl
  have hWop_symm (a b : BastinCoronState L) : ⟪Wop a, b⟫_ℝ = ⟪a, Wop b⟫_ℝ := by
    rw [hWop_apply a, hWop_apply b, bastinCoronState_inner, bastinCoronState_inner,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, L2.inner_def, L2.inner_def, L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [coeFn_mulBoundedL2 wPos hm₁ hb₁ a.ofLp.1,
        coeFn_mulBoundedL2 wPos hm₁ hb₁ b.ofLp.1] with y ha hb
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ha, hb]; ring
    · refine integral_congr_ae ?_
      filter_upwards [coeFn_mulBoundedL2 wNeg hm₂ hb₂ a.ofLp.2,
        coeFn_mulBoundedL2 wNeg hm₂ hb₂ b.ofLp.2] with y ha hb
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ha, hb]; ring
  have hE_rep : (fun z ↦ weightedBastinCoronEnergy L wPos wNeg z) =
      fun z ↦ (1 / 2) * ⟪Wop z, z⟫_ℝ := by
    ext z
    rw [weightedBastinCoronEnergy_def, intervalIntegral.integral_of_le hL.le,
      integral_add (integrable_Ioc_mul_sq' hwPos.continuous.continuousOn z.ofLp.1)
        (integrable_Ioc_mul_sq' hwNeg.continuous.continuousOn z.ofLp.2),
      hWop_apply z, bastinCoronState_inner, WithLp.ofLp_toLp,
      inner_mulBoundedL2_self, inner_mulBoundedL2_self]
  have hfderiv : HasFDerivAt (fun z ↦ weightedBastinCoronEnergy L wPos wNeg z)
      (innerSL ℝ (Wop (x t))) (x t) := by
    rw [hE_rep, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : ∀ h : BastinCoronState L,
        (1 / 2) * ⟪Wop (x t + h), x t + h⟫_ℝ - (1 / 2) * ⟪Wop (x t), x t⟫_ℝ -
          (innerSL ℝ (Wop (x t))) h = (1 / 2) * ⟪Wop h, h⟫_ℝ := by
      intro h
      rw [innerSL_apply_apply, map_add, inner_add_left, inner_add_right, inner_add_right,
        hWop_symm h (x t), real_inner_comm h (Wop (x t))]
      ring
    simp_rw [hrem]
    have hbig : (fun h : BastinCoronState L ↦ (1 / 2) * ⟪Wop h, h⟫_ℝ) =O[𝓝 0]
        fun h : BastinCoronState L ↦ ‖h‖ ^ 2 := by
      refine Asymptotics.isBigO_iff.mpr ⟨(1 / 2) * ‖Wop‖, Filter.Eventually.of_forall fun h ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        Real.norm_eq_abs, abs_sq]
      calc (1 / 2) * |⟪Wop h, h⟫_ℝ|
          ≤ (1 / 2) * (‖Wop h‖ * ‖h‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2) * (‖Wop‖ * ‖h‖ * ‖h‖) := by
            gcongr; exact Wop.le_opNorm h
        _ = (1 / 2) * ‖Wop‖ * ‖h‖ ^ 2 := by ring
    exact hbig.trans_isLittleO
      (Asymptotics.isLittleO_norm_right.mp
        ((Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).comp_tendsto tendsto_norm_zero))
  have hcomp := hfderiv.comp_hasDerivWithinAt t hdx
  rw [innerSL_apply_apply] at hcomp
  let uPos := domainFstW1p hL hxdom
  let uNeg := domainSndW1p hL hxdom
  have hspec := domainW1p_spec hL hxdom
  have hOp := bastinCoronOp_apply hL M k ⟨x t, bastinCoronOp_domain hL M k ▸ hxdom⟩ hspec.1
  have hinner_eq :
      ⟪Wop (x t), bastinCoronOp hL M k ⟨x t, bastinCoronOp_domain hL M k ▸ hxdom⟩⟫_ℝ =
      ∫ y in (0 : ℝ)..L,
        (wPos y * (x t).ofLp.1 y *
            (-M • (x t).ofLp.2 + -lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)) y +
          wNeg y * (x t).ofLp.2 y *
            (-M • (x t).ofLp.1 + lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)) y) := by
    rw [hWop_apply (x t), hOp, bastinCoronSourceOp_apply,
      bastinCoronState_inner, WithLp.ofLp_add,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      L2.inner_def, L2.inner_def,
      intervalIntegral.integral_of_le hL.le, ← integral_add
        (L2.integrable_inner (𝕜 := ℝ) (M₁ (x t).ofLp.1) _)
        (L2.integrable_inner (𝕜 := ℝ) (M₂ (x t).ofLp.2) _)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulBoundedL2 wPos hm₁ hb₁ (x t).ofLp.1,
      coeFn_mulBoundedL2 wNeg hm₂ hb₂ (x t).ofLp.2] with y hw1 hw2
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hw1, hw2]
    dsimp only [Prod.fst_add, Prod.snd_add]
    ring
  rw [hinner_eq, weightedInner_bastinCoronOp hL hwPos hwNeg hxdom] at hcomp
  exact hcomp

/-- Grönwall exponential decay for `weightedBastinCoronEnergy` along semigroup trajectories
starting in `bastinCoronDomain hL k`. -/
theorem weightedBastinCoronEnergy_le_exp_of_deriv_le {L M k γ : ℝ} (hL : 0 < L)
    {wPos wNeg : ℝ → ℝ} (_hwPos : ContDiff ℝ 1 wPos) (_hwNeg : ContDiff ℝ 1 wNeg)
    (x₀ : BastinCoronState L) (hx₀ : x₀ ∈ bastinCoronDomain hL k)
    (hderiv : ∀ t : ℝ, 0 ≤ t →
      ∀ _hxdom : (bastinCoronSemigroup hL M k).realOperator t x₀ ∈ bastinCoronDomain hL k,
        HasDerivWithinAt
          (fun s ↦ weightedBastinCoronEnergy L wPos wNeg
            ((bastinCoronSemigroup hL M k).realOperator s x₀))
          (derivWithin (fun s ↦ weightedBastinCoronEnergy L wPos wNeg
            ((bastinCoronSemigroup hL M k).realOperator s x₀)) (Set.Ici 0) t)
          (Set.Ici 0) t ∧
        derivWithin (fun s ↦ weightedBastinCoronEnergy L wPos wNeg
          ((bastinCoronSemigroup hL M k).realOperator s x₀)) (Set.Ici 0) t ≤
          -γ * weightedBastinCoronEnergy L wPos wNeg
            ((bastinCoronSemigroup hL M k).realOperator t x₀)) :
    ∀ t : ℝ, 0 ≤ t →
      weightedBastinCoronEnergy L wPos wNeg ((bastinCoronSemigroup hL M k).realOperator t x₀) ≤
        Real.exp (-γ * t) * weightedBastinCoronEnergy L wPos wNeg x₀ := by
  let S := bastinCoronSemigroup hL M k
  have hx₀_S : x₀ ∈ S.domain := by rwa [bastinCoronSemigroup_domain]
  let E : ℝ → ℝ := fun t ↦ weightedBastinCoronEnergy L wPos wNeg (S.realOperator t x₀)
  let g : ℝ → ℝ := fun t ↦ Real.exp (γ * t) * E t
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      have hxdom : S.realOperator t x₀ ∈ bastinCoronDomain hL k := by
        rw [← bastinCoronSemigroup_domain]; exact S.realOperator_mem_domain hx₀_S
      have hE_cont : ContinuousWithinAt E (Set.Ici 0) t :=
        (hderiv t ht hxdom).1.continuousWithinAt
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
        |>.continuousWithinAt).mul hE_cont
    · intro t ht
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have ht_ge : 0 ≤ t := ht_pos.le
      have hxdom : S.realOperator t x₀ ∈ bastinCoronDomain hL k := by
        rw [← bastinCoronSemigroup_domain]; exact S.realOperator_mem_domain hx₀_S
      have hEd : DifferentiableWithinAt ℝ E (interior (Set.Ici 0)) t :=
        ((hderiv t ht_ge hxdom).1).differentiableWithinAt.mono interior_subset
      have hexp_d : DifferentiableWithinAt ℝ (fun s : ℝ ↦ Real.exp (γ * s))
          (interior (Set.Ici 0)) t :=
        ((Real.differentiable_exp.comp
          (differentiable_id.const_mul γ)).differentiableAt).differentiableWithinAt
      exact hexp_d.mul hEd
    · intro t ht
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have ht_ge : 0 ≤ t := ht_pos.le
      have hxdom : S.realOperator t x₀ ∈ bastinCoronDomain hL k := by
        rw [← bastinCoronSemigroup_domain]; exact S.realOperator_mem_domain hx₀_S
      obtain ⟨hEd, hle⟩ := hderiv t ht_ge hxdom
      have hEd_at : HasDerivAt E (derivWithin E (Set.Ici 0) t) t :=
        hEd.hasDerivAt (Ici_mem_nhds ht_pos)
      have hexp_at : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (γ * Real.exp (γ * t)) t :=
        (((hasDerivAt_id t).const_mul γ).exp).congr_deriv (by dsimp; ring)
      have hg_at : HasDerivAt g
          ((γ * Real.exp (γ * t)) * E t + Real.exp (γ * t) * derivWithin E (Set.Ici 0) t) t :=
        hexp_at.mul hEd_at
      rw [hg_at.deriv]
      have hfac : (γ * Real.exp (γ * t)) * E t + Real.exp (γ * t) * derivWithin E (Set.Ici 0) t =
          Real.exp (γ * t) * (derivWithin E (Set.Ici 0) t + γ * E t) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  intro t ht
  have hle0 : g t ≤ g 0 := hg_anti self_mem_Ici ht ht
  dsimp only [g, E] at hle0
  simp only [mul_zero, Real.exp_zero, one_mul, S.realOperator_zero_apply] at hle0
  calc weightedBastinCoronEnergy L wPos wNeg (S.realOperator t x₀)
      = Real.exp (-γ * t) * (Real.exp (γ * t) *
          weightedBastinCoronEnergy L wPos wNeg (S.realOperator t x₀)) := by
        rw [← mul_assoc, ← Real.exp_add]
        have : -γ * t + γ * t = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-γ * t) * weightedBastinCoronEnergy L wPos wNeg x₀ :=
        mul_le_mul_of_nonneg_left hle0 (Real.exp_pos _).le

/-- Exponential norm decay on the full Hilbert space `BastinCoronState L` derived from weighted
energy coercivity and decay on the dense domain `bastinCoronDomain hL k`. -/
theorem bastinCoronSemigroup_norm_le_of_weightedEnergy_decay {L M k m Mw γ : ℝ} (hL : 0 < L)
    (hm_pos : 0 < m) (hMw_pos : 0 < Mw)
    {wPos wNeg : ℝ → ℝ} (hwPos : ContDiff ℝ 1 wPos) (hwNeg : ContDiff ℝ 1 wNeg)
    (hm : ∀ y ∈ Set.Icc 0 L, m ≤ wPos y ∧ m ≤ wNeg y)
    (hMw : ∀ y ∈ Set.Icc 0 L, wPos y ≤ Mw ∧ wNeg y ≤ Mw)
    (hdecay : ∀ x₀ : BastinCoronState L, x₀ ∈ bastinCoronDomain hL k → ∀ t : ℝ, 0 ≤ t →
      weightedBastinCoronEnergy L wPos wNeg ((bastinCoronSemigroup hL M k).realOperator t x₀) ≤
        Real.exp (-γ * t) * weightedBastinCoronEnergy L wPos wNeg x₀) :
    ∀ (x₀ : BastinCoronState L) (t : ℝ), 0 ≤ t →
      ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖ ≤
        Real.sqrt (Mw / m) * Real.exp (-(γ / 2) * t) * ‖x₀‖ := by
  let S := bastinCoronSemigroup hL M k
  have hdom : ∀ x₀ ∈ (bastinCoronDomain hL k : Set (BastinCoronState L)), ∀ t : ℝ, 0 ≤ t →
      ‖S.realOperator t x₀‖ ≤ Real.sqrt (Mw / m) * Real.exp (-(γ / 2) * t) * ‖x₀‖ := by
    intro x₀ hx₀ t ht
    have hlow := mul_norm_sq_le_weightedBastinCoronEnergy hL.le
      hwPos.continuous.continuousOn hwNeg.continuous.continuousOn hm (S.realOperator t x₀)
    have hup := weightedBastinCoronEnergy_le_mul_norm_sq hL.le
      hwPos.continuous.continuousOn hwNeg.continuous.continuousOn hMw x₀
    have hdec := hdecay x₀ hx₀ t ht
    have hsq : ‖S.realOperator t x₀‖ ^ 2 ≤
        (Real.sqrt (Mw / m) * Real.exp (-(γ / 2) * t) * ‖x₀‖) ^ 2 := by
      have h1 : (m / 2) * ‖S.realOperator t x₀‖ ^ 2 ≤
          Real.exp (-γ * t) * ((Mw / 2) * ‖x₀‖ ^ 2) := by
        calc (m / 2) * ‖S.realOperator t x₀‖ ^ 2
            ≤ weightedBastinCoronEnergy L wPos wNeg (S.realOperator t x₀) := hlow
          _ ≤ Real.exp (-γ * t) * weightedBastinCoronEnergy L wPos wNeg x₀ := hdec
          _ ≤ Real.exp (-γ * t) * ((Mw / 2) * ‖x₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      have h2 : ‖S.realOperator t x₀‖ ^ 2 ≤ (Mw / m) * Real.exp (-γ * t) * ‖x₀‖ ^ 2 := by
        have hm2 : 0 < m / 2 := half_pos hm_pos
        have := (le_div_iff₀' hm2).mpr h1
        calc ‖S.realOperator t x₀‖ ^ 2
            ≤ (Real.exp (-γ * t) * ((Mw / 2) * ‖x₀‖ ^ 2)) / (m / 2) := this
          _ = (Mw / m) * Real.exp (-γ * t) * ‖x₀‖ ^ 2 := by field_simp [hm_pos.ne']
      have hexp2 : Real.exp (-(γ / 2) * t) ^ 2 = Real.exp (-γ * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hMw_pos.le hm_pos.le), hexp2]
      exact h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  intro x₀ t ht
  exact (isClosed_le ((S.realOperator t).continuous.norm)
    (continuous_const.mul continuous_norm)).closure_subset_iff.mpr
    (fun z hz ↦ hdom z hz t ht) (dense_bastinCoronDomain hL k x₀)

/-- Monotonicity (`E(0) ≤ E(t)`) of `weightedBastinCoronEnergy` when its time derivative is
nonnegative along semigroup trajectories starting in `bastinCoronDomain hL k`. -/
theorem weightedBastinCoronEnergy_ge_of_deriv_nonneg {L M k : ℝ} (hL : 0 < L)
    {wPos wNeg : ℝ → ℝ}
    (x₀ : BastinCoronState L) (hx₀ : x₀ ∈ bastinCoronDomain hL k)
    (hderiv : ∀ t : ℝ, 0 ≤ t →
      ∀ _hxdom : (bastinCoronSemigroup hL M k).realOperator t x₀ ∈ bastinCoronDomain hL k,
        HasDerivWithinAt
          (fun s ↦ weightedBastinCoronEnergy L wPos wNeg
            ((bastinCoronSemigroup hL M k).realOperator s x₀))
          (derivWithin (fun s ↦ weightedBastinCoronEnergy L wPos wNeg
            ((bastinCoronSemigroup hL M k).realOperator s x₀)) (Set.Ici 0) t)
          (Set.Ici 0) t ∧
        0 ≤ derivWithin (fun s ↦ weightedBastinCoronEnergy L wPos wNeg
          ((bastinCoronSemigroup hL M k).realOperator s x₀)) (Set.Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t →
      weightedBastinCoronEnergy L wPos wNeg x₀ ≤
        weightedBastinCoronEnergy L wPos wNeg ((bastinCoronSemigroup hL M k).realOperator t x₀) :=
          by
  let S := bastinCoronSemigroup hL M k
  have hx₀_S : x₀ ∈ S.domain := by rwa [bastinCoronSemigroup_domain]
  let E : ℝ → ℝ := fun t ↦ weightedBastinCoronEnergy L wPos wNeg (S.realOperator t x₀)
  have hmono : MonotoneOn E (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      have hxdom : S.realOperator t x₀ ∈ bastinCoronDomain hL k := by
        rw [← bastinCoronSemigroup_domain]; exact S.realOperator_mem_domain hx₀_S
      exact (hderiv t ht hxdom).1.continuousWithinAt
    · intro t ht
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have ht_ge : 0 ≤ t := ht_pos.le
      have hxdom : S.realOperator t x₀ ∈ bastinCoronDomain hL k := by
        rw [← bastinCoronSemigroup_domain]; exact S.realOperator_mem_domain hx₀_S
      exact ((hderiv t ht_ge hxdom).1).differentiableWithinAt.mono interior_subset
    · intro t ht
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have ht_ge : 0 ≤ t := ht_pos.le
      have hxdom : S.realOperator t x₀ ∈ bastinCoronDomain hL k := by
        rw [← bastinCoronSemigroup_domain]; exact S.realOperator_mem_domain hx₀_S
      obtain ⟨hEd, hle⟩ := hderiv t ht_ge hxdom
      rw [(hEd.hasDerivAt (Ici_mem_nhds ht_pos)).deriv]
      exact hle
  intro t ht
  have hle := hmono self_mem_Ici ht ht
  dsimp only [E] at hle
  rwa [S.realOperator_zero_apply] at hle

/-! ### 2. Classical Pointwise Solutions and Semigroup Correspondence -/

/-- Pointwise spatial bound `|g x| ≤ C` on `[0, L]` implies `‖u‖ ≤ C * √L` in `IntervalL2 0 L`. -/
theorem norm_l2_le_const_mul_sqrt {L : ℝ} (hL : 0 < L)
    (u : IntervalL2 0 L) {g : ℝ → ℝ}
    (hae : (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] g)
    {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ x ∈ Set.Icc 0 L, |g x| ≤ C) :
    ‖u‖ ≤ C * Real.sqrt L := by
  have hsq : ‖u‖ ^ 2 ≤ (C * Real.sqrt L) ^ 2 := by
    rw [← integral_sq_eq_norm_sq']
    have hint : Integrable (fun y ↦ (u y) ^ 2) (volume.restrict (Set.Ioc 0 L)) :=
      (Lp.memLp u).integrable_sq.congr (.of_forall fun y ↦ by simp)
    calc ∫ y in Set.Ioc 0 L, (u y) ^ 2
        ≤ ∫ _ in Set.Ioc (0 : ℝ) L, C ^ 2 := by
          refine integral_mono_ae hint (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with y hy hyIoc
          rw [hy, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt y (Set.Ioc_subset_Icc_self hyIoc)) 2
      _ = (C * Real.sqrt L) ^ 2 := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]
          simp [hL.le, mul_pow, Real.sq_sqrt hL.le]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (Real.sqrt_nonneg L)) hsq

private lemma memLp_of_cont_Icc {L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 L)) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hC y (Set.Ioc_subset_Icc_self hy)

private lemma exists_w1p_of_contDiffOn_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L)) :
    ∃ U : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)] f ∧
      (TauCeti.W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)]
        derivWithin f (Set.Icc 0 L) ∧
      TauCeti.W1p.intervalTraceL hL U = (f 0, f L) := by
  have hfac : AbsolutelyContinuousOnInterval f 0 L :=
    (Set.uIcc_of_le hL.le ▸ hf).absolutelyContinuousOnInterval
  have hderiv_cont : ContinuousOn (derivWithin f (Set.Icc 0 L)) (Set.Icc 0 L) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hL) le_rfl
  have hdf_ae : deriv f =ᵐ[volume.restrict (Set.Ioo 0 L)] derivWithin f (Set.Icc 0 L) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hd := (hf.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
    have hd_at : HasDerivAt f (derivWithin f (Set.Icc 0 L) x) x :=
      hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact hd_at.deriv
  have hdm : MemLp (deriv f) 2 (volume.restrict (Set.Ioo 0 L)) :=
    (restrict_Ioo_eq_Ioc' L ▸ memLp_of_cont_Icc hderiv_cont).ae_eq hdf_ae.symm
  obtain ⟨U, hUv, hUg⟩ := hfac.exists_w1p_value_gradient_ae_eq hdm
  have hrep : ∀ t : Set.Icc 0 L, TauCeti.W1p.intervalRepresentativeL hL U t = f t.val := by
    let w : C(Set.Icc 0 L, ℝ) := ⟨fun t ↦ f t.val, hf.continuousOn.domRestrict⟩
    have heq : TauCeti.W1p.intervalRepresentativeL hL U = w := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hL U w).2
      filter_upwards [hUv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      dsimp [w]
      rw [Set.projIcc_of_mem hL.le (Set.Ioo_subset_Icc_self hmem)]
      exact ht
    intro t; exact congrArg (fun q : C(Set.Icc 0 L, ℝ) ↦ q t) heq
  refine ⟨U, hUv, hUg.trans hdf_ae, ?_⟩
  rw [TauCeti.W1p.intervalTraceL_apply, hrep, hrep]

private lemma bastinCoronState_norm_le_of_pt {L C₁ C₂ : ℝ} (hL : 0 < L)
    (z : BastinCoronState L) {g₁ g₂ : ℝ → ℝ}
    (hae₁ : (z.ofLp.1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] g₁)
    (hae₂ : (z.ofLp.2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] g₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hpt₁ : ∀ x ∈ Set.Icc 0 L, |g₁ x| ≤ C₁)
    (hpt₂ : ∀ x ∈ Set.Icc 0 L, |g₂ x| ≤ C₂) :
    ‖z‖ ≤ (C₁ + C₂) * Real.sqrt L := by
  have h1 := norm_l2_le_const_mul_sqrt hL z.ofLp.1 hae₁ hC₁ hpt₁
  have h2 := norm_l2_le_const_mul_sqrt hL z.ofLp.2 hae₂ hC₂ hpt₂
  have hsq : ‖z‖ ^ 2 ≤ ((C₁ + C₂) * Real.sqrt L) ^ 2 := by
    rw [bastinCoronState_norm_sq]
    have hs1 : ‖z.ofLp.1‖ ^ 2 ≤ (C₁ * Real.sqrt L) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hs2 : ‖z.ofLp.2‖ ^ 2 ≤ (C₂ * Real.sqrt L) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [mul_nonneg hC₁ (Real.sqrt_nonneg L), mul_nonneg hC₂ (Real.sqrt_nonneg L)]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (add_nonneg hC₁ hC₂) (Real.sqrt_nonneg L)) hsq

private lemma unif_cont_deriv_slice {L : ℝ} (hL : 0 < L)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Set.Ici 0 ×ˢ Set.Icc 0 L))
    {T : ℝ} (_hT : 0 < T) :
    UniformContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ φ (p.1, y)) (Set.Icc 0 L) p.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 L) := by
  let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Icc 0 L
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Icc hL)
  have hcont_fderiv : ContinuousOn (fderivWithin ℝ φ S) S :=
    hφ.continuousOn_fderivWithin hS_uniq le_rfl
  have heq : EqOn
      (fun p : ℝ × ℝ ↦ fderivWithin ℝ φ S p (0, 1))
      (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ φ (p.1, y)) (Set.Icc 0 L) p.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 L) := by
    intro p hp
    have hpS : p ∈ S := ⟨hp.1.1, hp.2⟩
    have hf : HasFDerivWithinAt φ (fderivWithin ℝ φ S p) S p :=
      (hφ.differentiableOn one_ne_zero p hpS).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) (0, 1) (Set.Icc 0 L) p.2 :=
      (hasDerivWithinAt_const p.2 (Set.Icc 0 L) p.1).prodMk (hasDerivWithinAt_id p.2 (Set.Icc 0 L))
    have hcomp : HasDerivWithinAt (fun y : ℝ ↦ φ (p.1, y))
        ((fderivWithin ℝ φ S p) (0, 1)) (Set.Icc 0 L) p.2 :=
      hf.comp_hasDerivWithinAt p.2 hline (fun y hy ↦ Set.mem_prod.mpr ⟨hp.1.1, hy⟩)
    exact (hcomp.derivWithin (uniqueDiffOn_Icc hL p.2 hp.2)).symm
  refine ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hcont_fderiv.clm_apply continuousOn_const |>.mono
      (Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl))).congr heq

private lemma unif_time_linearization {L : ℝ} (hL : 0 < L)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Set.Ici 0 ×ˢ Set.Icc 0 L))
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Ici (0 : ℝ), |s - t| < δ → ∀ x ∈ Set.Icc 0 L,
      |φ (s, x) - φ (t, x) - (s - t) * derivWithin (fun τ ↦ φ (τ, x)) (Set.Ici 0) t| ≤
        ε * |s - t| := by
  let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Icc 0 L
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Icc hL)
  have hcont_fderiv : ContinuousOn (fderivWithin ℝ φ S) S :=
    hφ.continuousOn_fderivWithin hS_uniq le_rfl
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ φ S p (1, 0))
      (Set.Icc 0 (t + 1) ×ˢ Set.Icc 0 L) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((hcont_fderiv.clm_apply continuousOn_const).mono
        (Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀_pos, fun s hs hst x hx ↦ ?_⟩
  have hst1 : |s - t| < 1 := lt_of_lt_of_le hst (min_le_left _ _)
  have hstδ : |s - t| < δ₀ := lt_of_lt_of_le hst (min_le_right _ _)
  have hs_le : s ≤ t + 1 := by linarith [(abs_lt.mp hst1).2]
  have hs0 : 0 ≤ s := hs
  have hdt : ∀ r ∈ Set.uIcc t s,
      HasDerivWithinAt (fun τ ↦ φ (τ, x)) (fderivWithin ℝ φ S (r, x) (1, 0)) (Set.uIcc t s) r := by
    intro r hr
    have hr_nonneg : 0 ≤ r := by
      rcases le_total t s with hts | hst'
      · rw [Set.uIcc_of_le hts] at hr; linarith [hr.1]
      · rw [Set.uIcc_of_ge hst'] at hr; linarith [hr.1, hs0]
    have hrS : (r, x) ∈ S := ⟨hr_nonneg, hx⟩
    have hf : HasFDerivWithinAt φ (fderivWithin ℝ φ S (r, x)) S (r, x) :=
      (hφ.differentiableOn one_ne_zero (r, x) hrS).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun τ : ℝ ↦ (τ, x)) (1, 0) (Set.uIcc t s) r :=
      (hasDerivWithinAt_id r (Set.uIcc t s)).prodMk (hasDerivWithinAt_const r (Set.uIcc t s) x)
    exact hf.comp_hasDerivWithinAt r hline (fun τ hτ ↦ by
      have hτ_nonneg : 0 ≤ τ := by
        rcases le_total t s with hts | hst'
        · rw [Set.uIcc_of_le hts] at hτ; linarith [hτ.1]
        · rw [Set.uIcc_of_ge hst'] at hτ; linarith [hτ.1, hs0]
      exact ⟨hτ_nonneg, hx⟩)
  have ht_deriv : derivWithin (fun τ ↦ φ (τ, x)) (Set.Ici 0) t =
    fderivWithin ℝ φ S (t, x) (1, 0) := by
    have hf : HasFDerivWithinAt φ (fderivWithin ℝ φ S (t, x)) S (t, x) :=
      (hφ.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun τ : ℝ ↦ (τ, x)) (1, 0) (Set.Ici 0) t :=
      (hasDerivWithinAt_id t (Set.Ici 0)).prodMk (hasDerivWithinAt_const t (Set.Ici 0) x)
    exact (hf.comp_hasDerivWithinAt t hline (fun τ hτ ↦ Set.mem_prod.mpr ⟨hτ, hx⟩)).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  rw [ht_deriv]
  have hbound : ∀ r ∈ Set.uIcc t s,
      ‖fderivWithin ℝ φ S (r, x) (1, 0) - fderivWithin ℝ φ S (t, x) (1, 0)‖ ≤ ε := by
    intro r hr
    have hr_mem : (r, x) ∈ Set.Icc 0 (t + 1) ×ˢ Set.Icc 0 L := by
      rcases le_total t s with hts | hst'
      · rw [Set.uIcc_of_le hts] at hr; exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hx⟩
      · rw [Set.uIcc_of_ge hst'] at hr; exact ⟨⟨by linarith [hr.1, hs0], by linarith [hr.2]⟩, hx⟩
    have ht_mem : (t, x) ∈ Set.Icc 0 (t + 1) ×ˢ Set.Icc 0 L := ⟨⟨ht, by linarith⟩, hx⟩
    have hdist : dist (r, x) (t, x) < δ₀ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      rcases le_total t s with hts | hst'
      · rw [Set.uIcc_of_le hts] at hr
        have : |r - t| ≤ |s - t| := by
          rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]; linarith [hr.2]
        exact lt_of_le_of_lt this hstδ
      · rw [Set.uIcc_of_ge hst'] at hr
        have : |r - t| ≤ |s - t| := by
          rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith)]; linarith [hr.1]
        exact lt_of_le_of_lt this hstδ
    exact (hδ₀ (r, x) hr_mem (t, x) ht_mem hdist).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ ↦ φ (τ, x) - τ * fderivWithin ℝ φ S (t, x) (1, 0))
    (f' := fun r ↦ fderivWithin ℝ φ S (r, x) (1, 0) - fderivWithin ℝ φ S (t, x) (1, 0))
    (fun r hr ↦ (hdt r hr).sub
      (((hasDerivWithinAt_id r (Set.uIcc t s)).mul_const _).congr_deriv (one_mul _)))
    hbound (convex_uIcc t s) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hsimp : (φ (s, x) - s * fderivWithin ℝ φ S (t, x) (1, 0)) -
      (φ (t, x) - t * fderivWithin ℝ φ S (t, x) (1, 0)) =
      φ (s, x) - φ (t, x) - (s - t) * fderivWithin ℝ φ S (t, x) (1, 0) := by ring
  rw [hsimp, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- Every classical $C^1$ pointwise solution (`IsClassicalBastinCoronSol`) induces a classical
abstract Cauchy problem solution for `bastinCoronOp hL M k` on `[0, ∞)`. -/
theorem isClassicalSolution_classicalBastinCoronTrajectory {L M k : ℝ} (hL : 0 < L)
    {δPos δNeg : ℝ → ℝ → ℝ} (hsol : IsClassicalBastinCoronSol L M k δPos δNeg) :
    TauCeti.Semigroups.IsClassicalSolution (bastinCoronOp hL M k)
      (classicalBastinCoronTrajectory hsol 0)
      (classicalBastinCoronTrajectory hsol) := by
  have ⟨hPos, hNeg, hpde_sol, hbc_sol⟩ := hsol
  let u := classicalBastinCoronTrajectory hsol
  have hu_dom : ∀ (t : ℝ) (ht : 0 ≤ t),
      ∃ hut : u t ∈ (bastinCoronOp hL M k).domain,
        bastinCoronOp hL M k ⟨u t, hut⟩ =
          toBastinCoronState
            (fun x ↦ -derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
            (fun x ↦ derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x)
            ((memLp_of_cont_Icc
              ((hPos.comp (contDiffOn_const.prodMk contDiffOn_id)
                fun _ hx ↦ ⟨ht, hx⟩).continuousOn_derivWithin
                (uniqueDiffOn_Icc hL) le_rfl)).neg.sub ((hsol.memLp_snd ht).const_mul M))
            ((memLp_of_cont_Icc
              ((hNeg.comp (contDiffOn_const.prodMk contDiffOn_id)
                fun _ hx ↦ ⟨ht, hx⟩).continuousOn_derivWithin
                (uniqueDiffOn_Icc hL) le_rfl)).sub ((hsol.memLp_fst ht).const_mul M)) := by
    intro t ht
    have hPos_t : ContDiffOn ℝ 1 (δPos t) (Set.Icc 0 L) :=
      hPos.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ht, hx⟩)
    have hNeg_t : ContDiffOn ℝ 1 (δNeg t) (Set.Icc 0 L) :=
      hNeg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ht, hx⟩)
    obtain ⟨Upos, hUposV, hUposG, hUposTr⟩ := exists_w1p_of_contDiffOn_Icc hL hPos_t
    obtain ⟨Uneg, hUnegV, hUnegG, hUnegTr⟩ := exists_w1p_of_contDiffOn_Icc hL hNeg_t
    have hUposV_Ioc : (TauCeti.W1p.value Upos : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
        δPos t := by
      rw [← restrict_Ioo_eq_Ioc']; exact hUposV
    have hUnegV_Ioc : (TauCeti.W1p.value Uneg : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
        δNeg t := by
      rw [← restrict_Ioo_eq_Ioc']; exact hUnegV
    have hu_eq : u t = w1pToBastinCoronState (Upos, Uneg) := by
      dsimp only [u]
      rw [classicalBastinCoronTrajectory_of_nonneg hsol ht (hsol.memLp_fst ht) (hsol.memLp_snd ht)]
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · apply Lp.ext
        filter_upwards [coeFn_toBastinCoronState_fst (δPos t) (δNeg t)
            (hsol.memLp_fst ht) (hsol.memLp_snd ht),
          coeFn_w1pToBastinCoronState_fst (Upos, Uneg), hUposV_Ioc] with y h1 h2 h3
        rw [h1, h2, h3]
      · apply Lp.ext
        filter_upwards [coeFn_toBastinCoronState_snd (δPos t) (δNeg t)
            (hsol.memLp_fst ht) (hsol.memLp_snd ht),
          coeFn_w1pToBastinCoronState_snd (Upos, Uneg), hUnegV_Ioc] with y h1 h2 h3
        rw [h1, h2, h3]
    have hut : u t ∈ (bastinCoronOp hL M k).domain := by
      rw [bastinCoronOp_domain, hu_eq, w1pToBastinCoronState_mem_bastinCoronDomain_iff,
        hUposTr, hUnegTr]
      exact hbc_sol t ht
    have hu1_ae : ((u t).ofLp.1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
        TauCeti.W1p.value Upos := by
      rw [hu_eq]; exact coeFn_w1pToBastinCoronState_fst (Upos, Uneg)
    have hu2_ae : ((u t).ofLp.2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
        TauCeti.W1p.value Uneg := by
      rw [hu_eq]; exact coeFn_w1pToBastinCoronState_snd (Upos, Uneg)
    have hUposG_Ioc : (TauCeti.W1p.gradient Upos : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
        derivWithin (δPos t) (Set.Icc 0 L) := by
      rw [← restrict_Ioo_eq_Ioc']; exact hUposG
    have hUnegG_Ioc : (TauCeti.W1p.gradient Uneg : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
        derivWithin (δNeg t) (Set.Icc 0 L) := by
      rw [← restrict_Ioo_eq_Ioc']; exact hUnegG
    refine ⟨hut, ?_⟩
    rw [bastinCoronOp_apply hL M k ⟨u t, hut⟩ hu_eq, bastinCoronSourceOp_apply]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [Lp.coeFn_add (-M • (u t).ofLp.2)
            (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos)),
          Lp.coeFn_smul (-M) (u t).ofLp.2,
          Lp.coeFn_neg (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos)),
          coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient Upos),
          hUposG_Ioc,
          coeFn_toBastinCoronState_fst
            (fun x ↦ -derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
            (fun x ↦ derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x) _ _,
          hu2_ae, hUnegV_Ioc] with y hadd hsmul hneg hg1 hg2 hdst hu2 hv2
      have hlhs : ((-M • (u t).ofLp.2 +
          -lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos)) :
          IntervalL2 0 L) y =
          (-M • (u t).ofLp.2) y + (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos)) y :=
        by rw [hadd]; rfl
      rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.fst_add]
      change ((-M • (u t).ofLp.2 +
          -lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos)) :
          IntervalL2 0 L) y = _
      rw [hlhs, hsmul, Pi.smul_apply, smul_eq_mul, hneg, Pi.neg_apply, hg1, hg2, hu2, hv2]
      refine Eq.trans ?_ hdst.symm
      ring
    · apply Lp.ext
      filter_upwards [Lp.coeFn_add (-M • (u t).ofLp.1)
            (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Uneg)),
          Lp.coeFn_smul (-M) (u t).ofLp.1,
          coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient Uneg),
          hUnegG_Ioc,
          coeFn_toBastinCoronState_snd
            (fun x ↦ -derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
            (fun x ↦ derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x) _ _,
          hu1_ae, hUposV_Ioc] with y hadd hsmul hg1 hg2 hdst hu1 hv1
      have hlhs : ((-M • (u t).ofLp.1 +
          lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Uneg)) :
          IntervalL2 0 L) y =
          (-M • (u t).ofLp.1) y + (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Uneg)) y :=
        by rw [hadd]; rfl
      rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.snd_add]
      change ((-M • (u t).ofLp.1 +
          lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Uneg)) :
          IntervalL2 0 L) y = _
      rw [hlhs, hsmul, Pi.smul_apply, smul_eq_mul, hg1, hg2, hu1, hv1]
      refine Eq.trans ?_ hdst.symm
      ring
  let u' : ℝ → BastinCoronState L := fun t ↦
    if ht : 0 ≤ t then bastinCoronOp hL M k ⟨u t, (hu_dom t ht).choose⟩ else 0
  rw [TauCeti.Semigroups.isClassicalSolution_iff]
  refine ⟨rfl, u', ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    rw [Metric.continuous_iff]
    rintro ⟨t, ht⟩ ε hε
    have ht_ge : 0 ≤ t := ht
    have hε8 : 0 < ε / (8 * Real.sqrt L) := div_pos hε (by positivity)
    have hunif1 := unif_cont_deriv_slice hL hPos (by linarith : 0 < t + 1)
    have hunif2 := unif_cont_deriv_slice hL hNeg (by linarith : 0 < t + 1)
    have hunif3 : UniformContinuousOn (Function.uncurry δPos)
        (Set.Icc 0 (t + 1) ×ˢ Set.Icc 0 L) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (hPos.continuousOn.mono (Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl))
    have hunif4 : UniformContinuousOn (Function.uncurry δNeg)
        (Set.Icc 0 (t + 1) ×ˢ Set.Icc 0 L) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (hNeg.continuousOn.mono (Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl))
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.uniformContinuousOn_iff.mp hunif1 (ε / (8 * Real.sqrt L)) hε8
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.uniformContinuousOn_iff.mp hunif2 (ε / (8 * Real.sqrt L)) hε8
    obtain ⟨δ₃, hδ₃, hd₃⟩ := Metric.uniformContinuousOn_iff.mp hunif3
      (ε / (8 * (|M| + 1) * Real.sqrt L)) (div_pos hε (by positivity))
    obtain ⟨δ₄, hδ₄, hd₄⟩ := Metric.uniformContinuousOn_iff.mp hunif4
      (ε / (8 * (|M| + 1) * Real.sqrt L)) (div_pos hε (by positivity))
    let δ := min 1 (min (min δ₁ δ₂) (min δ₃ δ₄))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
    refine ⟨δ, hδ_pos, fun ⟨s, hs⟩ hdist ↦ ?_⟩
    have hs_ge : 0 ≤ s := hs
    have hst : |s - t| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    have hs_le : s ≤ t + 1 := by linarith [(abs_lt.mp (lt_of_lt_of_le hst (min_le_left _ _))).2]
    dsimp only [Set.domRestrict_apply, u']
    rw [dite_eq_left hs_ge, dite_eq_left ht_ge, (hu_dom s hs_ge).choose_spec,
      (hu_dom t ht_ge).choose_spec, dist_eq_norm]
    let rhsState : ∀ (τ : ℝ), 0 ≤ τ → BastinCoronState L := fun τ hτ ↦
      toBastinCoronState
        (fun x ↦ -derivWithin (fun y ↦ δPos τ y) (Set.Icc 0 L) x - M * δNeg τ x)
        (fun x ↦ derivWithin (fun y ↦ δNeg τ y) (Set.Icc 0 L) x - M * δPos τ x)
        ((memLp_of_cont_Icc
          ((hPos.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun _ hx ↦ ⟨hτ, hx⟩).continuousOn_derivWithin
            (uniqueDiffOn_Icc hL) le_rfl)).neg.sub ((hsol.memLp_snd hτ).const_mul M))
        ((memLp_of_cont_Icc
          ((hNeg.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun _ hx ↦ ⟨hτ, hx⟩).continuousOn_derivWithin
            (uniqueDiffOn_Icc hL) le_rfl)).sub ((hsol.memLp_fst hτ).const_mul M))
    let g₁ : ℝ → ℝ := fun x ↦
      (-derivWithin (fun y ↦ δPos s y) (Set.Icc 0 L) x - M * δNeg s x) -
      (-derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
    let g₂ : ℝ → ℝ := fun x ↦
      (derivWithin (fun y ↦ δNeg s y) (Set.Icc 0 L) x - M * δPos s x) -
      (derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x)
    have hle_pt : ‖rhsState s hs_ge - rhsState t ht_ge‖ ≤
        ((ε / (4 * Real.sqrt L)) + (ε / (4 * Real.sqrt L))) * Real.sqrt L := by
      refine bastinCoronState_norm_le_of_pt hL (rhsState s hs_ge - rhsState t ht_ge)
        (g₁ := g₁) (g₂ := g₂) ?_ ?_ (by positivity) (by positivity) ?_ ?_
      · filter_upwards [Lp.coeFn_sub (rhsState s hs_ge).ofLp.1 (rhsState t ht_ge).ofLp.1,
          coeFn_toBastinCoronState_fst
            (fun x ↦ -derivWithin (fun y ↦ δPos s y) (Set.Icc 0 L) x - M * δNeg s x)
            (fun x ↦ derivWithin (fun y ↦ δNeg s y) (Set.Icc 0 L) x - M * δPos s x) _ _,
          coeFn_toBastinCoronState_fst
            (fun x ↦ -derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
            (fun x ↦ derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x) _ _]
          with y hsub h1 h2
        dsimp only [g₁]
        rw [WithLp.ofLp_sub, Prod.fst_sub, hsub, Pi.sub_apply]
        exact congrArg₂ (· - ·) h1 h2
      · filter_upwards [Lp.coeFn_sub (rhsState s hs_ge).ofLp.2 (rhsState t ht_ge).ofLp.2,
          coeFn_toBastinCoronState_snd
            (fun x ↦ -derivWithin (fun y ↦ δPos s y) (Set.Icc 0 L) x - M * δNeg s x)
            (fun x ↦ derivWithin (fun y ↦ δNeg s y) (Set.Icc 0 L) x - M * δPos s x) _ _,
          coeFn_toBastinCoronState_snd
            (fun x ↦ -derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
            (fun x ↦ derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x) _ _]
          with y hsub h1 h2
        dsimp only [g₂]
        rw [WithLp.ofLp_sub, Prod.snd_sub, hsub, Pi.sub_apply]
        exact congrArg₂ (· - ·) h1 h2
      · intro x hx
        dsimp only [g₁]
        have hdsx : dist (s, x) (t, x) < δ₁ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
          exact lt_of_lt_of_le hst ((min_le_right _ _).trans
            ((min_le_left _ _).trans (min_le_left _ _)))
        have hdsx4 : dist (s, x) (t, x) < δ₄ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
          exact lt_of_lt_of_le hst ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))
        have hb1 := (hd₁ (s, x) ⟨⟨hs_ge, hs_le⟩, hx⟩ (t, x) ⟨⟨ht_ge, by linarith⟩, hx⟩ hdsx).le
        have hb4 := (hd₄ (s, x) ⟨⟨hs_ge, hs_le⟩, hx⟩ (t, x) ⟨⟨ht_ge, by linarith⟩, hx⟩ hdsx4).le
        rw [Real.dist_eq] at hb1 hb4
        have hm_mul : |M| * (ε / (8 * (|M| + 1) * Real.sqrt L)) ≤ ε / (8 * Real.sqrt L) := by
          calc |M| * (ε / (8 * (|M| + 1) * Real.sqrt L))
              = (|M| / (|M| + 1)) * (ε / (8 * Real.sqrt L)) := by field_simp
            _ ≤ 1 * (ε / (8 * Real.sqrt L)) :=
                mul_le_mul_of_nonneg_right
                  ((div_le_one (by positivity)).mpr (by linarith [abs_nonneg M])) (by positivity)
            _ = ε / (8 * Real.sqrt L) := one_mul _
        calc |-derivWithin (fun y ↦ δPos s y) (Set.Icc 0 L) x - M * δNeg s x -
              (-derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)|
            ≤ |derivWithin (fun y ↦ δPos s y) (Set.Icc 0 L) x -
                derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x| +
              |M| * |δNeg s x - δNeg t x| := by
              have : -derivWithin (fun y ↦ δPos s y) (Set.Icc 0 L) x - M * δNeg s x -
                  (-derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x) =
                  -(derivWithin (fun y ↦ δPos s y) (Set.Icc 0 L) x -
                    derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x) +
                  (-M) * (δNeg s x - δNeg t x) := by ring
              rw [this]
              exact (abs_add_le _ _).trans (by rw [abs_neg, abs_mul, abs_neg])
          _ ≤ ε / (8 * Real.sqrt L) + |M| * (ε / (8 * (|M| + 1) * Real.sqrt L)) :=
              add_le_add hb1 (mul_le_mul_of_nonneg_left hb4 (abs_nonneg M))
          _ ≤ ε / (8 * Real.sqrt L) + ε / (8 * Real.sqrt L) := by linarith [hm_mul]
          _ = ε / (4 * Real.sqrt L) := by ring
      · intro x hx
        dsimp only [g₂]
        have hdsx : dist (s, x) (t, x) < δ₂ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
          exact lt_of_lt_of_le hst ((min_le_right _ _).trans
            ((min_le_left _ _).trans (min_le_right _ _)))
        have hdsx3 : dist (s, x) (t, x) < δ₃ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
          exact lt_of_lt_of_le hst ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))
        have hb2 := (hd₂ (s, x) ⟨⟨hs_ge, hs_le⟩, hx⟩ (t, x) ⟨⟨ht_ge, by linarith⟩, hx⟩ hdsx).le
        have hb3 := (hd₃ (s, x) ⟨⟨hs_ge, hs_le⟩, hx⟩ (t, x) ⟨⟨ht_ge, by linarith⟩, hx⟩ hdsx3).le
        rw [Real.dist_eq] at hb2 hb3
        have hm_mul : |M| * (ε / (8 * (|M| + 1) * Real.sqrt L)) ≤ ε / (8 * Real.sqrt L) := by
          calc |M| * (ε / (8 * (|M| + 1) * Real.sqrt L))
              = (|M| / (|M| + 1)) * (ε / (8 * Real.sqrt L)) := by field_simp
            _ ≤ 1 * (ε / (8 * Real.sqrt L)) :=
                mul_le_mul_of_nonneg_right
                  ((div_le_one (by positivity)).mpr (by linarith [abs_nonneg M])) (by positivity)
            _ = ε / (8 * Real.sqrt L) := one_mul _
        calc |derivWithin (fun y ↦ δNeg s y) (Set.Icc 0 L) x - M * δPos s x -
              (derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x)|
            ≤ |derivWithin (fun y ↦ δNeg s y) (Set.Icc 0 L) x -
                derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x| +
              |M| * |δPos s x - δPos t x| := by
              have : derivWithin (fun y ↦ δNeg s y) (Set.Icc 0 L) x - M * δPos s x -
                  (derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x) =
                  (derivWithin (fun y ↦ δNeg s y) (Set.Icc 0 L) x -
                    derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x) +
                  (-M) * (δPos s x - δPos t x) := by ring
              rw [this]
              exact (abs_add_le _ _).trans (by rw [abs_mul, abs_neg])
          _ ≤ ε / (8 * Real.sqrt L) + |M| * (ε / (8 * (|M| + 1) * Real.sqrt L)) :=
              add_le_add hb2 (mul_le_mul_of_nonneg_left hb3 (abs_nonneg M))
          _ ≤ ε / (8 * Real.sqrt L) + ε / (8 * Real.sqrt L) := by linarith [hm_mul]
          _ = ε / (4 * Real.sqrt L) := by ring
    calc ‖rhsState s hs_ge - rhsState t ht_ge‖
        ≤ ((ε / (4 * Real.sqrt L)) + (ε / (4 * Real.sqrt L))) * Real.sqrt L := hle_pt
      _ = ε / 2 := by field_simp [(Real.sqrt_pos.mpr hL).ne']; ring
      _ < ε := half_lt_self hε
  · intro t ht
    have ht_ge : 0 ≤ t := ht
    refine ⟨(hu_dom t ht_ge).choose, ?_, dite_eq_left ht_ge⟩
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hε4 : 0 < ε / (4 * Real.sqrt L) := div_pos hε (by positivity)
    obtain ⟨δ₁, hδ₁, hlin1⟩ := unif_time_linearization hL hPos ht_ge hε4
    obtain ⟨δ₂, hδ₂, hlin2⟩ := unif_time_linearization hL hNeg ht_ge hε4
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
    have hs_ge : 0 ≤ s := hs.1
    have hs_ne : s ≠ t := hs.2
    have hst1 : |s - t| < δ₁ :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
    have hst2 : |s - t| < δ₂ :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
    have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hs_ne)
    dsimp only [u']
    rw [dite_eq_left ht_ge, dist_eq_norm, slope_def_module, (hu_dom t ht_ge).choose_spec,
      classicalBastinCoronTrajectory_of_nonneg hsol hs_ge (hsol.memLp_fst hs_ge)
        (hsol.memLp_snd hs_ge),
      classicalBastinCoronTrajectory_of_nonneg hsol ht_ge (hsol.memLp_fst ht_ge)
        (hsol.memLp_snd ht_ge)]
    rw [← mul_lt_mul_iff_left₀ hst_pos, ← Real.norm_eq_abs, mul_comm _ ‖s - t‖,
      ← norm_smul (s - t), smul_sub, smul_inv_smul₀ (sub_ne_zero.mpr hs_ne), Real.norm_eq_abs]
    let z_s : BastinCoronState L :=
      toBastinCoronState (δPos s) (δNeg s) (hsol.memLp_fst hs_ge) (hsol.memLp_snd hs_ge)
    let z_t : BastinCoronState L :=
      toBastinCoronState (δPos t) (δNeg t) (hsol.memLp_fst ht_ge) (hsol.memLp_snd ht_ge)
    let z_dt : BastinCoronState L :=
      toBastinCoronState
        (fun x ↦ -derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
        (fun x ↦ derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x)
        ((memLp_of_cont_Icc
          ((hPos.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun _ hx ↦ ⟨ht_ge, hx⟩).continuousOn_derivWithin
            (uniqueDiffOn_Icc hL) le_rfl)).neg.sub ((hsol.memLp_snd ht_ge).const_mul M))
        ((memLp_of_cont_Icc
          ((hNeg.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun _ hx ↦ ⟨ht_ge, hx⟩).continuousOn_derivWithin
            (uniqueDiffOn_Icc hL) le_rfl)).sub ((hsol.memLp_fst ht_ge).const_mul M))
    let g₁ : ℝ → ℝ := fun x ↦
      δPos s x - δPos t x -
        (s - t) * (-derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
    let g₂ : ℝ → ℝ := fun x ↦
      δNeg s x - δNeg t x -
        (s - t) * (derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x)
    have hnorm_diff :
        ‖z_s - z_t - (s - t) • z_dt‖ ≤
        ((ε / (4 * Real.sqrt L)) * |s - t| + (ε / (4 * Real.sqrt L)) * |s - t|) * Real.sqrt L := by
      refine bastinCoronState_norm_le_of_pt hL (z_s - z_t - (s - t) • z_dt)
        (g₁ := g₁) (g₂ := g₂) ?_ ?_ (by positivity) (by positivity) ?_ ?_
      · filter_upwards [Lp.coeFn_sub (z_s.ofLp.1 - z_t.ofLp.1) ((s - t) • z_dt.ofLp.1),
          Lp.coeFn_sub z_s.ofLp.1 z_t.ofLp.1,
          Lp.coeFn_smul (s - t) z_dt.ofLp.1,
          coeFn_toBastinCoronState_fst (δPos s) (δNeg s) _ _,
          coeFn_toBastinCoronState_fst (δPos t) (δNeg t) _ _,
          coeFn_toBastinCoronState_fst
            (fun x ↦ -derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
            (fun x ↦ derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x) _ _]
          with y hsub1 hsub2 hsmul h1 h2 h3
        dsimp only [g₁]
        rw [WithLp.ofLp_sub, Prod.fst_sub, WithLp.ofLp_sub, Prod.fst_sub,
          WithLp.ofLp_smul, Prod.smul_fst, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply,
          hsmul, Pi.smul_apply, smul_eq_mul]
        exact congrArg₂ (· - ·) (congrArg₂ (· - ·) h1 h2) (congrArg ((s - t) * ·) h3)
      · filter_upwards [Lp.coeFn_sub (z_s.ofLp.2 - z_t.ofLp.2) ((s - t) • z_dt.ofLp.2),
          Lp.coeFn_sub z_s.ofLp.2 z_t.ofLp.2,
          Lp.coeFn_smul (s - t) z_dt.ofLp.2,
          coeFn_toBastinCoronState_snd (δPos s) (δNeg s) _ _,
          coeFn_toBastinCoronState_snd (δPos t) (δNeg t) _ _,
          coeFn_toBastinCoronState_snd
            (fun x ↦ -derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x)
            (fun x ↦ derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x) _ _]
          with y hsub1 hsub2 hsmul h1 h2 h3
        dsimp only [g₂]
        rw [WithLp.ofLp_sub, Prod.snd_sub, WithLp.ofLp_sub, Prod.snd_sub,
          WithLp.ofLp_smul, Prod.smul_snd, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply,
          hsmul, Pi.smul_apply, smul_eq_mul]
        exact congrArg₂ (· - ·) (congrArg₂ (· - ·) h1 h2) (congrArg ((s - t) * ·) h3)
      · intro x hx
        dsimp only [g₁]
        have hpde := (hpde_sol t ht x hx).1.derivWithin (uniqueDiffOn_Ici 0 t ht)
        have hlin := hlin1 s hs_ge hst1 x hx
        dsimp only [Function.uncurry] at hlin
        rwa [hpde] at hlin
      · intro x hx
        dsimp only [g₂]
        have hpde := (hpde_sol t ht x hx).2.derivWithin (uniqueDiffOn_Ici 0 t ht)
        have hlin := hlin2 s hs_ge hst2 x hx
        dsimp only [Function.uncurry] at hlin
        rwa [hpde] at hlin
    calc ‖z_s - z_t - (s - t) • z_dt‖
        ≤ ((ε / (4 * Real.sqrt L)) * |s - t| + (ε / (4 * Real.sqrt L)) * |s - t|) *
          Real.sqrt L := hnorm_diff
      _ = (ε / 2) * |s - t| := by field_simp [(Real.sqrt_pos.mpr hL).ne']; ring
      _ < ε * |s - t| := mul_lt_mul_of_pos_right (half_lt_self hε) hst_pos

/-- Every classical $C^1$ pointwise solution (`IsClassicalBastinCoronSol`) coincides on `[0, ∞)`
with the $C_0$-semigroup trajectory `(bastinCoronSemigroup hL M k).realOperator t`. -/
theorem bastinCoronSemigroup_eq_of_isClassicalBastinCoronSol {L M k : ℝ} (hL : 0 < L)
    {δPos δNeg : ℝ → ℝ → ℝ} (hsol : IsClassicalBastinCoronSol L M k δPos δNeg)
    {t : ℝ} (ht : 0 ≤ t) :
    classicalBastinCoronTrajectory hsol t =
      (bastinCoronSemigroup hL M k).realOperator t (classicalBastinCoronTrajectory hsol 0) := by
  have hcl : TauCeti.Semigroups.IsClassicalSolution (bastinCoronSemigroup hL M k).generator
      (classicalBastinCoronTrajectory hsol 0) (classicalBastinCoronTrajectory hsol) := by
    rw [bastinCoronSemigroup_generator]
    exact isClassicalSolution_classicalBastinCoronTrajectory hL hsol
  exact hcl.eq_realOperator ht

/-- Exponential stability predicate for the closed-loop Bastin--Coron system
  (`\eqref{bastincoron1}`,
`\eqref{bastincoron2}`, `\eqref{riemannfeedback0}`, `\eqref{rb15062018a}`): there exist $C > 0$
and $\gamma > 0$ such that every initial state $x_0 \in L^2(0, L)^2$ decays exponentially under
the closed-loop $C_0$-semigroup. -/
def IsExponentiallyStableBastinCoron {L : ℝ} (hL : 0 < L) (M k : ℝ) : Prop :=
  ∃ (C γ : ℝ), 0 < C ∧ 0 < γ ∧
    ∀ (x₀ : BastinCoronState L) (t : ℝ), 0 ≤ t →
      ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖ ≤ C * Real.exp (-γ * t) * ‖x₀‖

/-- Exponential stability of `bastinCoronSemigroup hL M k` immediately implies exponential $L^2$
decay of every classical $C^1$ solution (`IsClassicalBastinCoronSol`). -/
theorem IsExponentiallyStableBastinCoron.classical_decay {L M k : ℝ} {hL : 0 < L}
    (hstab : IsExponentiallyStableBastinCoron hL M k)
    {δPos δNeg : ℝ → ℝ → ℝ} (hsol : IsClassicalBastinCoronSol L M k δPos δNeg) :
    ∃ (C γ : ℝ), 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖classicalBastinCoronTrajectory hsol t‖ ≤
        C * Real.exp (-γ * t) * ‖classicalBastinCoronTrajectory hsol 0‖ := by
  obtain ⟨C, γ, hC, hγ, hdec⟩ := hstab
  refine ⟨C, γ, hC, hγ, fun t ht ↦ ?_⟩
  rw [bastinCoronSemigroup_eq_of_isClassicalBastinCoronSol hL hsol ht]
  exact hdec (classicalBastinCoronTrajectory hsol 0) t ht


end HyperbolicBalance
end arxiv_2410_00671
end Papers
