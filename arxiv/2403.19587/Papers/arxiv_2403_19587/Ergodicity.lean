module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.GibbsConcentration
public import Papers.arxiv_2403_19587.InvariantMeasure

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Invariant Measures and Exponential Ergodicity for Continuous IPS (`Propositions 1, 3, 4`)

Gibbs invariance and uniqueness for the coordinate-rate and `N^{-p}` continuous interacting
particle systems (`Proposition 1`), `2`-Wasserstein exponential ergodicity to `π_Θ^N` for both
continuous dynamics (`Propositions 3 and 4`), and the quartic counterexample witnessing Erratum 3
in the unamended `Proposition 3` variance-decay denominator for Tim Johnston, Nikolaos Makras, and
Sotirios Sabanis, *Taming the Interacting Particle Langevin Algorithm: The Superlinear case*
(`arXiv:2403.19587`, `tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.wassersteinEDist_map_le_sqrt_integral_sq`,
  `Papers.arxiv_2403_19587.wassersteinEDist_dirac_map_eq_sqrt_integral_sq`.
* `Papers.arxiv_2403_19587.prop1_invariantMeasure_cCont`,
  `Papers.arxiv_2403_19587.prop1_invariantMeasure_uCont`,
  `Papers.arxiv_2403_19587.prop1_invariantMeasure_unrescaled_cCont`,
  `Papers.arxiv_2403_19587.prop1_invariantMeasure_unrescaled_uCont`,
  `Papers.arxiv_2403_19587.prop1_invariantMeasure_unique_cCont`,
  `Papers.arxiv_2403_19587.prop1_invariantMeasure_unique_uCont`.
* `Papers.arxiv_2403_19587.prop3_uCont_ergodicity`,
  `Papers.arxiv_2403_19587.prop3_uCont_ergodicity_unrescaled`,
  `Papers.arxiv_2403_19587.prop4_cCont_ergodicity`,
  `Papers.arxiv_2403_19587.prop4_cCont_ergodicity_unrescaled`.
* `Papers.arxiv_2403_19587.erratum3QuarticPot`,
  `Papers.arxiv_2403_19587.erratum3_prop3_unrepaired_false`.

## Source correspondence & errata

* `tIPLA_arxiv.tex`:
  * Section 3.2, `Proposition 1` (`\hypertarget{Prop1}{}`, ll. 243–246): `prop1_*`.
  * Section 3.2 & App. A, `Proposition 3` (`\hypertarget{Prop3}{}`, ll. 254–258,
    ll. 1120–1158): `prop3_uCont_ergodicity*` and `erratum3_prop3_unrepaired_false`.
    Erratum 3: dropping `N^{-p}` on `-2 μ` at l. 1148 produced `μ * N ^ (p + 1)` instead of the
    sharp `μ * N` denominator; false at `t = 0, z₀ = 0, N = 2` for `erratum3QuarticPot`.
  * Section 3.2, `Proposition 4` (`\hypertarget{Prop7}{}`, ll. 259–263): `prop4_cCont_ergodicity*`
    (proved directly under A1–A2 and finite second initial moment, without requiring A3).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))
local notation3 "tFin(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin (dθ + N * dx))

/-! ### Part 1: Wasserstein pushforward, Minkowski `L²`, and Proposition 1 invariance bridges -/

section HelpersAndProp1

/-- `2`-Wasserstein pushforward bound from an `L²` coupling on `(Ω, P)`. -/
theorem wassersteinEDist_map_le_sqrt_integral_sq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g : Ω → E}
    (hf : Measurable f) (hg : Measurable g) (hint : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) P) :
    TauCeti.wassersteinEDist 2 (P.map f) (P.map g) ≤
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P)) := by
  have hcoup : TauCeti.IsCoupling (P.map fun ω ↦ (f ω, g ω)) (P.map f) (P.map g) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf.aemeasurable hg.aemeasurable rfl rfl
  have hw := (TauCeti.wassersteinEDist_le hcoup 2).trans_eq
    (eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hf.prodMk hg).aemeasurable)
  have heLp : eLpNorm ((fun z : E × E ↦ edist z.1 z.2) ∘ fun ω ↦ (f ω, g ω)) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_edist.comp (hf.prodMk hg)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Function.comp_apply, eDist_eq_eNorm_sub, eNorm_eq_self]
    have hl : ∫⁻ ω, ‖f ω - g ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (‖f ω - g ω‖ ^ 2) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two]
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow]
  exact hw.trans_eq heLp

/-- Exact `2`-Wasserstein distance between `Measure.dirac c` and `P.map g`. -/
theorem wassersteinEDist_dirac_map_eq_sqrt_integral_sq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : E) {g : Ω → E}
    (hg : Measurable g) (hint : Integrable (fun ω ↦ ‖c - g ω‖ ^ 2) P) :
    TauCeti.wassersteinEDist 2 (Measure.dirac c) (P.map g) =
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖c - g ω‖ ^ 2 ∂P)) := by
  have : IsProbabilityMeasure (P.map g) :=
    ⟨by rw [Measure.map_apply hg .univ, Set.preimage_univ, measure_univ]⟩
  have hm : Measurable (fun y : E ↦ edist c y) :=
    measurable_edist.comp (measurable_const.prodMk measurable_id)
  rw [TauCeti.wassersteinEDist_dirac_left continuous_edist.measurable 2 c (P.map g),
    eLpNorm_map_measure hm.aestronglyMeasurable hg.aemeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hm.comp hg).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Function.comp_apply, eDist_eq_eNorm_sub, eNorm_eq_self]
  have hl : ∫⁻ ω, ‖c - g ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (‖c - g ω‖ ^ 2) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        Real.rpow_two]
  rw [hl, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ← Real.sqrt_eq_rpow]

private lemma integral_norm_sub_sq_le_sqrt_add_sqrt_sq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {f g : Ω → E}
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) :
    ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P ≤
      (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P)) ^ 2 := by
  set A : ℝ := Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P)
  set B : ℝ := Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hδ : ∀ {δ : ℝ}, 0 < δ →
      ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P ≤ (1 + δ) * A ^ 2 + (1 + δ⁻¹) * B ^ 2 := fun {δ} hδp ↦ by
    have hpt : ∀ ω, ‖f ω - g ω‖ ^ 2 ≤ (1 + δ) * ‖f ω‖ ^ 2 + (1 + δ⁻¹) * ‖g ω‖ ^ 2 := fun ω ↦ by
      have hsq : 0 ≤ (Real.sqrt δ * ‖f ω‖ - (Real.sqrt δ)⁻¹ * ‖g ω‖) ^ 2 := sq_nonneg _
      have h2 : 2 * ‖f ω‖ * ‖g ω‖ ≤ δ * ‖f ω‖ ^ 2 + δ⁻¹ * ‖g ω‖ ^ 2 := by
        have hid : (Real.sqrt δ * ‖f ω‖ - (Real.sqrt δ)⁻¹ * ‖g ω‖) ^ 2 =
            δ * ‖f ω‖ ^ 2 - 2 * ‖f ω‖ * ‖g ω‖ + δ⁻¹ * ‖g ω‖ ^ 2 := by
          have hs := (Real.sqrt_pos.mpr hδp).ne'
          calc _ = (Real.sqrt δ) ^ 2 * ‖f ω‖ ^ 2 -
                  2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * ‖f ω‖ * ‖g ω‖ +
                  ((Real.sqrt δ) ^ 2)⁻¹ * ‖g ω‖ ^ 2 := by ring
            _ = δ * ‖f ω‖ ^ 2 - 2 * ‖f ω‖ * ‖g ω‖ + δ⁻¹ * ‖g ω‖ ^ 2 := by
                rw [Real.sq_sqrt hδp.le, mul_inv_cancel₀ hs, mul_one]
        linarith
      have htri : ‖f ω - g ω‖ ^ 2 ≤ (‖f ω‖ + ‖g ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      linarith [htri, h2]
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((hf.const_mul (1 + δ)).add (hg.const_mul (1 + δ⁻¹))) (.of_forall hpt)).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
      hA2, hB2]
  have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have ht : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)) * A ^ 2 +
        (1 + ((n : ℝ) + 1)⁻¹) * B ^ 2) atTop (𝓝 ((0 + B) ^ 2)) := by
      have ht1 : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) * B ^ 2) atTop
          (𝓝 ((1 + 0) * B ^ 2)) := (tendsto_const_nhds.add ht_inv).mul_const (B ^ 2)
      convert ht1 using 2 <;> simp [← hA_eq]
    rw [← hA_eq]
    exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ hδ (by positivity))
  · rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · have ht : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) * A ^ 2 +
          (1 + ((n : ℝ) + 1)) * B ^ 2) atTop (𝓝 ((A + 0) ^ 2)) := by
        have ht1 : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) * A ^ 2) atTop
            (𝓝 ((1 + 0) * A ^ 2)) := (tendsto_const_nhds.add ht_inv).mul_const (A ^ 2)
        convert ht1 using 2 <;> simp [← hB_eq]
      rw [← hB_eq]
      refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
      simpa only [inv_inv] using hδ (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
    · refine (hδ (div_pos hB_pos hA_pos)).trans_eq ?_
      field_simp [hA_pos.ne', hB_pos.ne']; ring

section Prop1Bridge
variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma tIplaPhiFin_props {L ℓ μ : ℝ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) :
    let e := tIplaStateEquivFin dθ dx N
    let Φ_fin : tFin(dθ, dx, N) → ℝ := fun y ↦ tIplaPhi N U (e.symm y)
    ContDiff ℝ 1 Φ_fin ∧
      StrongConvexOn Set.univ ((N : ℝ) * μ) Φ_fin ∧
      LocallyLipschitz (gradient Φ_fin) ∧
      (∀ y, tIplaCContRescaleDriftFin N U y = -(N : ℝ)⁻¹ • gradient Φ_fin y) ∧
      (∀ p y, tIplaUContRescaleDriftFin p N U y = -(N : ℝ) ^ (-(p + 1)) • gradient Φ_fin y) := by
  intro e Φ_fin
  have hc1 : ContDiff ℝ 1 Φ_fin := (contDiff_tIplaPhi hU_lip.1).comp e.symm.contDiff
  have hsc : StrongConvexOn Set.univ ((N : ℝ) * μ) Φ_fin := by
    have h0 := strongConvexOn_tIplaPhi (N := N) hU_sc.strongConvexOn
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := h0.2 (mem_univ (e.symm x)) (mem_univ (e.symm y)) ha hb hab
    simpa only [Φ_fin, map_add, map_smul, ← map_sub, e.symm.norm_map] using h1
  have hgrad : ∀ y, gradient Φ_fin y = e (gradient (tIplaPhi N U) (e.symm y)) := fun y ↦ by
    have hd : DifferentiableAt ℝ (tIplaPhi N U) (e.symm y) :=
      ((contDiff_tIplaPhi hU_lip.1).differentiable one_ne_zero) (e.symm y)
    simpa only [Φ_fin, LinearIsometryEquiv.symm_symm] using
      gradient_comp_linearIsometryEquiv e.symm hd
  have hcd : ∀ y, tIplaCContRescaleDriftFin N U y = -(N : ℝ)⁻¹ • gradient Φ_fin y := fun y ↦ by
    have h0 : tIplaCContRescaleDriftFin N U y = e (tIplaCContRescaleDrift N U (e.symm y)) := rfl
    rw [h0, tIplaCContRescaleDrift_eq_neg_inv_smul_gradient hN
      (hU_lip.1.differentiable one_ne_zero), map_smul, hgrad]
  have hucd : ∀ p y,
      tIplaUContRescaleDriftFin p N U y = -(N : ℝ) ^ (-(p + 1)) • gradient Φ_fin y := fun p y ↦ by
    rw [tIplaUContRescaleDriftFin_eq_rpow_smul_cCont p hN, hcd y, smul_smul, mul_neg,
      show -(p + 1) = -p + (-1 : ℝ) by ring, Real.rpow_add (Nat.cast_pos.mpr hN),
      Real.rpow_neg_one, neg_smul]
  have hlip : LocallyLipschitz (gradient Φ_fin) := by
    have heq : gradient Φ_fin = fun y ↦ -(N : ℝ) • tIplaCContRescaleDriftFin N U y := funext fun y ↦
      by rw [hcd y, smul_smul, neg_mul_neg,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
    rw [heq]; exact (lipschitzWith_smul (-(N : ℝ))).locallyLipschitz.comp
      (locallyLipschitz_tIplaCContRescaleDriftFin hN hU_lip)
  exact ⟨hc1, hsc, hlip, hcd, hucd⟩

private lemma map_e_tIplaRescaledInvariantMeasure (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    (tIplaRescaledInvariantMeasure N U).map (tIplaStateEquivFin dθ dx N) =
      (volume : Measure (tFin(dθ, dx, N))).tilted
        (fun y ↦ -tIplaPhi N U ((tIplaStateEquivFin dθ dx N).symm y)) := by
  let e := tIplaStateEquivFin dθ dx N
  rw [tIplaRescaledInvariantMeasure_def]
  have hfn : (fun z : tState(dθ, dx, N) ↦ -tIplaPhi N U z) =
      fun z ↦ -tIplaPhi N U (e.symm (e z)) := by ext z; simp
  rw [hfn]
  exact map_tilted_continuousLinearEquiv volume volume e.toContinuousLinearEquiv
    (fun y ↦ -tIplaPhi N U (e.symm y))

/-- **Proposition 1 (`cCont`, rescaled)**: `tIplaRescaledInvariantMeasure N U` is stationary for
`SolvesCContIPS` under `A1`, `A2`, and `0 < N`. -/
theorem prop1_invariantMeasure_cCont {L ℓ μ : ℝ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {ξ : Ω → tState(dθ, dx, N)} (hξ_meas : Measurable ξ)
    (hξ_law : P.map ξ = tIplaRescaledInvariantMeasure N U)
    (hξB : IndepFun ξ (fun ω (s : ℝ) ↦ B s ω) P)
    {Z : ℝ → Ω → tState(dθ, dx, N)} (hZ : SolvesCContIPS ξ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    P.map (Z t) = tIplaRescaledInvariantMeasure N U := by
  let e := tIplaStateEquivFin dθ dx N
  obtain ⟨hc1, hsc, hlip, hcd, _⟩ := tIplaPhiFin_props hN hU_lip hU_sc
  have hdrift : (-(N : ℝ)⁻¹ • gradient (fun w ↦ tIplaPhi N U (e.symm w))) =
      tIplaCContRescaleDriftFin N U := funext fun y ↦ (hcd y).symm
  have hdiff : Real.sqrt (2 * (N : ℝ)⁻¹) • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ) =
      tIplaCContRescaleDiff dθ dx N := by rw [← div_eq_mul_inv]
  have hξ_fin_law : P.map (fun ω ↦ e (ξ ω)) = (volume : Measure (tFin(dθ, dx, N))).tilted
      (fun y ↦ -tIplaPhi N U (e.symm y)) := by
    rw [show (fun ω ↦ e (ξ ω)) = e ∘ ξ from rfl, ← Measure.map_map e.continuous.measurable
      hξ_meas, hξ_law, map_e_tIplaRescaledInvariantMeasure]
  have hξ_fin_B : IndepFun (fun ω ↦ e (ξ ω)) (fun ω (s : ℝ) ↦ tIplaVecToFinBM B s ω) P :=
    hξB.comp e.continuous.measurable (.of_eval fun s ↦
      e.continuous.measurable.comp (measurable_pi_apply s))
  have hX : SolvesAdditiveSDE (fun ω ↦ e (ξ ω))
      (-(N : ℝ)⁻¹ • gradient (fun w ↦ tIplaPhi N U (e.symm w)))
      (Real.sqrt (2 * (N : ℝ)⁻¹) • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
      (tIplaVecToFinBM B) P (tIplaVecToFinBM Z) := by
    rw [hdrift, hdiff]; exact hZ
  have hmap := map_eq_tilted_of_solvesAdditiveSDE hc1 hlip hsc
    (mul_pos (Nat.cast_pos.mpr hN) hU_sc.2.1) (inv_pos.mpr (Nat.cast_pos.mpr hN)) hB
    (e.continuous.measurable.comp hξ_meas) hξ_fin_law hξ_fin_B hX ht
  rw [← map_e_tIplaRescaledInvariantMeasure, show tIplaVecToFinBM Z t = e ∘ Z t from rfl,
    ← Measure.map_map e.continuous.measurable (hZ.measurable_eval t)] at hmap
  have hmap2 := congrArg (Measure.map e.symm) hmap
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show e.symm ∘ e = id from funext fun _ ↦ e.symm_apply_apply _,
    Measure.map_id, Measure.map_id] at hmap2

/-- **Proposition 1 (`uCont`, rescaled)**: `tIplaRescaledInvariantMeasure N U` is stationary for
`SolvesUContIPS` under `A1`, `A2`, and `0 < N`. -/
theorem prop1_invariantMeasure_uCont {p L ℓ μ : ℝ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {ξ : Ω → tState(dθ, dx, N)} (hξ_meas : Measurable ξ)
    (hξ_law : P.map ξ = tIplaRescaledInvariantMeasure N U)
    (hξB : IndepFun ξ (fun ω (s : ℝ) ↦ B s ω) P)
    {Z : ℝ → Ω → tState(dθ, dx, N)} (hZ : SolvesUContIPS p ξ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    P.map (Z t) = tIplaRescaledInvariantMeasure N U := by
  let e := tIplaStateEquivFin dθ dx N
  obtain ⟨hc1, hsc, hlip, _, hucd⟩ := tIplaPhiFin_props hN hU_lip hU_sc
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdrift : (-(N : ℝ) ^ (-(p + 1)) • gradient (fun w ↦ tIplaPhi N U (e.symm w))) =
      tIplaUContRescaleDriftFin p N U := funext fun y ↦ (hucd p y).symm
  have hdiff : Real.sqrt (2 * (N : ℝ) ^ (-(p + 1))) •
      (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ) = tIplaUContRescaleDiff dθ dx N p := by
    rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv]
  have hξ_fin_law : P.map (fun ω ↦ e (ξ ω)) = (volume : Measure (tFin(dθ, dx, N))).tilted
      (fun y ↦ -tIplaPhi N U (e.symm y)) := by
    rw [show (fun ω ↦ e (ξ ω)) = e ∘ ξ from rfl, ← Measure.map_map e.continuous.measurable
      hξ_meas, hξ_law, map_e_tIplaRescaledInvariantMeasure]
  have hξ_fin_B : IndepFun (fun ω ↦ e (ξ ω)) (fun ω (s : ℝ) ↦ tIplaVecToFinBM B s ω) P :=
    hξB.comp e.continuous.measurable (.of_eval fun s ↦
      e.continuous.measurable.comp (measurable_pi_apply s))
  have hX : SolvesAdditiveSDE (fun ω ↦ e (ξ ω))
      (-(N : ℝ) ^ (-(p + 1)) • gradient (fun w ↦ tIplaPhi N U (e.symm w)))
      (Real.sqrt (2 * (N : ℝ) ^ (-(p + 1))) •
        (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
      (tIplaVecToFinBM B) P (tIplaVecToFinBM Z) := by
    rw [hdrift, hdiff]; exact hZ
  have hmap := map_eq_tilted_of_solvesAdditiveSDE hc1 hlip hsc
    (mul_pos hN_pos hU_sc.2.1) (Real.rpow_pos_of_pos hN_pos _) hB
    (e.continuous.measurable.comp hξ_meas) hξ_fin_law hξ_fin_B hX ht
  rw [← map_e_tIplaRescaledInvariantMeasure, show tIplaVecToFinBM Z t = e ∘ Z t from rfl,
    ← Measure.map_map e.continuous.measurable (hZ.measurable_eval t)] at hmap
  have hmap2 := congrArg (Measure.map e.symm) hmap
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show e.symm ∘ e = id from funext fun _ ↦ e.symm_apply_apply _,
    Measure.map_id, Measure.map_id] at hmap2

/-- **Proposition 1 (`cCont`, unrescaled)**: `tIplaInvariantMeasure N U` is stationary for
`SolvesUnrescaledCContIPS` under `A1`, `A2`, and `0 < N`. -/
theorem prop1_invariantMeasure_unrescaled_cCont {L ℓ μ : ℝ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {s₀ : Ω → tState(dθ, dx, N)} (hs₀_meas : Measurable s₀)
    (hs₀_law : P.map s₀ = tIplaInvariantMeasure N U)
    (hs₀B : IndepFun s₀ (fun ω (s : ℝ) ↦ B s ω) P)
    {S : ℝ → Ω → tState(dθ, dx, N)} (hS : SolvesUnrescaledCContIPS s₀ U B P S) {t : ℝ}
    (ht : 0 ≤ t) : P.map (S t) = tIplaInvariantMeasure N U := by
  have hZ := (solvesCContIPS_tIplaRescale_iff hN).mpr hS
  have hz_law : P.map (fun ω ↦ tIplaRescale N (s₀ ω)) = tIplaRescaledInvariantMeasure N U := by
    rw [show (fun ω ↦ tIplaRescale N (s₀ ω)) = tIplaRescale N ∘ s₀ from rfl,
      ← Measure.map_map (tIplaRescale N).continuous.measurable hs₀_meas, hs₀_law,
      map_tIplaRescale_tIplaInvariantMeasure hN U]
  have hstat := prop1_invariantMeasure_cCont hN hU_lip hU_sc hB
    ((tIplaRescale N).continuous.measurable.comp hs₀_meas) hz_law
    (hs₀B.comp (tIplaRescale N).continuous.measurable measurable_id) hZ ht
  have hmap := congrArg (Measure.map (tIplaUnrescale N)) hstat
  have hSm : Measurable (S t) := by
    have hZm := hZ.measurable_eval t
    simpa only [Function.comp_def, tIplaUnrescale_tIplaRescale hN] using
      (tIplaUnrescale N).continuous.measurable.comp hZm
  rw [show (fun ω ↦ tIplaRescale N (S t ω)) = tIplaRescale N ∘ S t from rfl,
    Measure.map_map (tIplaUnrescale N).continuous.measurable
      ((tIplaRescale N).continuous.measurable.comp hSm),
    show tIplaUnrescale N ∘ (tIplaRescale N ∘ S t) = S t from
      funext fun ω ↦ tIplaUnrescale_tIplaRescale hN (S t ω),
    map_tIplaUnrescale_tIplaRescaledInvariantMeasure hN U] at hmap
  exact hmap

/-- **Proposition 1 (`uCont`, unrescaled)**: `tIplaInvariantMeasure N U` is stationary for
`SolvesUnrescaledUContIPS` under `A1`, `A2`, and `0 < N`. -/
theorem prop1_invariantMeasure_unrescaled_uCont {p L ℓ μ : ℝ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {s₀ : Ω → tState(dθ, dx, N)} (hs₀_meas : Measurable s₀)
    (hs₀_law : P.map s₀ = tIplaInvariantMeasure N U)
    (hs₀B : IndepFun s₀ (fun ω (s : ℝ) ↦ B s ω) P)
    {S : ℝ → Ω → tState(dθ, dx, N)} (hS : SolvesUnrescaledUContIPS p s₀ U B P S) {t : ℝ}
    (ht : 0 ≤ t) : P.map (S t) = tIplaInvariantMeasure N U := by
  have hZ := (solvesUContIPS_tIplaRescale_iff p hN).mpr hS
  have hz_law : P.map (fun ω ↦ tIplaRescale N (s₀ ω)) = tIplaRescaledInvariantMeasure N U := by
    rw [show (fun ω ↦ tIplaRescale N (s₀ ω)) = tIplaRescale N ∘ s₀ from rfl,
      ← Measure.map_map (tIplaRescale N).continuous.measurable hs₀_meas, hs₀_law,
      map_tIplaRescale_tIplaInvariantMeasure hN U]
  have hstat := prop1_invariantMeasure_uCont hN hU_lip hU_sc hB
    ((tIplaRescale N).continuous.measurable.comp hs₀_meas) hz_law
    (hs₀B.comp (tIplaRescale N).continuous.measurable measurable_id) hZ ht
  have hmap := congrArg (Measure.map (tIplaUnrescale N)) hstat
  have hSm : Measurable (S t) := by
    have hZm := hZ.measurable_eval t
    simpa only [Function.comp_def, tIplaUnrescale_tIplaRescale hN] using
      (tIplaUnrescale N).continuous.measurable.comp hZm
  rw [show (fun ω ↦ tIplaRescale N (S t ω)) = tIplaRescale N ∘ S t from rfl,
    Measure.map_map (tIplaUnrescale N).continuous.measurable
      ((tIplaRescale N).continuous.measurable.comp hSm),
    show tIplaUnrescale N ∘ (tIplaRescale N ∘ S t) = S t from
      funext fun ω ↦ tIplaUnrescale_tIplaRescale hN (S t ω),
    map_tIplaUnrescale_tIplaRescaledInvariantMeasure hN U] at hmap
  exact hmap

/-- **Proposition 1 uniqueness (`cCont`, rescaled)**: any invariant probability measure `ν`
for a solution of `SolvesCContIPS` equals `tIplaRescaledInvariantMeasure N U`. -/
theorem prop1_invariantMeasure_unique_cCont {L ℓ μ : ℝ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {ξ : Ω → tState(dθ, dx, N)} {Z : ℝ → Ω → tState(dθ, dx, N)}
    (hZ : SolvesCContIPS ξ U B P Z) {ν : Measure (tState(dθ, dx, N))} [IsProbabilityMeasure ν]
    (hν : ∀ t ≥ 0, P.map (Z t) = ν) : ν = tIplaRescaledInvariantMeasure N U := by
  let e := tIplaStateEquivFin dθ dx N
  obtain ⟨hc1, hsc, hlip, hcd, _⟩ := tIplaPhiFin_props hN hU_lip hU_sc
  have hdrift : (-(N : ℝ)⁻¹ • gradient (fun w ↦ tIplaPhi N U (e.symm w))) =
      tIplaCContRescaleDriftFin N U := funext fun y ↦ (hcd y).symm
  have hdiff : Real.sqrt (2 * (N : ℝ)⁻¹) • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ) =
      tIplaCContRescaleDiff dθ dx N := by rw [← div_eq_mul_inv]
  have hX : SolvesAdditiveSDE (fun ω ↦ e (ξ ω))
      (-(N : ℝ)⁻¹ • gradient (fun w ↦ tIplaPhi N U (e.symm w)))
      (Real.sqrt (2 * (N : ℝ)⁻¹) • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
      (tIplaVecToFinBM B) P (tIplaVecToFinBM Z) := by
    rw [hdrift, hdiff]; exact hZ
  have : IsProbabilityMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply e.continuous.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have hν_fin : ∀ t ≥ 0, P.map (tIplaVecToFinBM Z t) = ν.map e := fun t ht ↦ by
    rw [show tIplaVecToFinBM Z t = e ∘ Z t from rfl,
      ← Measure.map_map e.continuous.measurable (hZ.measurable_eval t), hν t ht]
  have huniq := eq_tilted_of_forall_map_eq_of_solvesAdditiveSDE hc1 hlip hsc
    (mul_pos (Nat.cast_pos.mpr hN) hU_sc.2.1) (inv_pos.mpr (Nat.cast_pos.mpr hN)) hB hX hν_fin
  rw [← map_e_tIplaRescaledInvariantMeasure] at huniq
  have hmap2 := congrArg (Measure.map e.symm) huniq
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show e.symm ∘ e = id from funext fun _ ↦ e.symm_apply_apply _,
    Measure.map_id, Measure.map_id] at hmap2

/-- **Proposition 1 uniqueness (`uCont`, rescaled)**: any invariant probability measure `ν`
for a solution of `SolvesUContIPS` equals `tIplaRescaledInvariantMeasure N U`. -/
theorem prop1_invariantMeasure_unique_uCont {p L ℓ μ : ℝ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {ξ : Ω → tState(dθ, dx, N)} {Z : ℝ → Ω → tState(dθ, dx, N)}
    (hZ : SolvesUContIPS p ξ U B P Z) {ν : Measure (tState(dθ, dx, N))} [IsProbabilityMeasure ν]
    (hν : ∀ t ≥ 0, P.map (Z t) = ν) : ν = tIplaRescaledInvariantMeasure N U := by
  let e := tIplaStateEquivFin dθ dx N
  obtain ⟨hc1, hsc, hlip, _, hucd⟩ := tIplaPhiFin_props hN hU_lip hU_sc
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdrift : (-(N : ℝ) ^ (-(p + 1)) • gradient (fun w ↦ tIplaPhi N U (e.symm w))) =
      tIplaUContRescaleDriftFin p N U := funext fun y ↦ (hucd p y).symm
  have hdiff : Real.sqrt (2 * (N : ℝ) ^ (-(p + 1))) •
      (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ) = tIplaUContRescaleDiff dθ dx N p := by
    rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv]
  have hX : SolvesAdditiveSDE (fun ω ↦ e (ξ ω))
      (-(N : ℝ) ^ (-(p + 1)) • gradient (fun w ↦ tIplaPhi N U (e.symm w)))
      (Real.sqrt (2 * (N : ℝ) ^ (-(p + 1))) •
        (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
      (tIplaVecToFinBM B) P (tIplaVecToFinBM Z) := by
    rw [hdrift, hdiff]; exact hZ
  have : IsProbabilityMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply e.continuous.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have hν_fin : ∀ t ≥ 0, P.map (tIplaVecToFinBM Z t) = ν.map e := fun t ht ↦ by
    rw [show tIplaVecToFinBM Z t = e ∘ Z t from rfl,
      ← Measure.map_map e.continuous.measurable (hZ.measurable_eval t), hν t ht]
  have huniq := eq_tilted_of_forall_map_eq_of_solvesAdditiveSDE hc1 hlip hsc
    (mul_pos hN_pos hU_sc.2.1) (Real.rpow_pos_of_pos hN_pos _) hB hX hν_fin
  rw [← map_e_tIplaRescaledInvariantMeasure] at huniq
  have hmap2 := congrArg (Measure.map e.symm) huniq
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show e.symm ∘ e = id from funext fun _ ↦ e.symm_apply_apply _,
    Measure.map_id, Measure.map_id] at hmap2

end Prop1Bridge
end HelpersAndProp1

/-! ### Part 2: Exponential Ergodicity (`Propositions 3 and 4`) via Stationary Coupling -/

section ErgodicityTheorems
variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma ergodicity_coupling_core {μ rate : ℝ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀_meas : Measurable z₀) (hz₀ : MemLp z₀ 2 P)
    {Z : ℝ → Ω → tState(dθ, dx, N)} (hZ_meas : ∀ t, Measurable (Z t))
    (hZ_L2 : ∀ {t : ℝ}, 0 ≤ t → MemLp (Z t) 2 P)
    (hstat : ∃ (Z_s : ℝ → (Ω × tState(dθ, dx, N)) → tState(dθ, dx, N)),
      (∀ t, Measurable (Z_s t)) ∧
      (∀ {t : ℝ}, 0 ≤ t → MemLp (Z_s t) 2 (P.prod (tIplaRescaledInvariantMeasure N U))) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        (P.prod (tIplaRescaledInvariantMeasure N U)).map (Z_s t) =
          tIplaRescaledInvariantMeasure N U) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        ∫ q, ‖Z t q.1 - Z_s t q‖ ^ 2 ∂(P.prod (tIplaRescaledInvariantMeasure N U)) ≤
          Real.exp (-2 * rate * t) *
            ∫ q, ‖z₀ q.1 - q.2‖ ^ 2 ∂(P.prod (tIplaRescaledInvariantMeasure N U))))
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (P.map fun ω ↦ tIplaStateTheta (Z t ω))
        (tIplaThetaMarginal N U) ≤
      ENNReal.ofReal (Real.exp (-rate * t) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))))) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let πN := tIplaRescaledInvariantMeasure N U
  have : IsProbabilityMeasure πN :=
    isProbabilityMeasure_tIplaRescaledInvariantMeasure hN hU_sc.strongConvexOn hU_sc.2.1
  let P' : Measure (Ω × tState(dθ, dx, N)) := P.prod πN
  obtain ⟨Z_s, hZs_meas, hZs_L2, hZs_law, hcontract⟩ := hstat
  have hmap_Z : P'.map (tIplaStateTheta ∘ Z t ∘ Prod.fst) =
      P.map (fun ω ↦ tIplaStateTheta (Z t ω)) := by
    rw [show tIplaStateTheta ∘ Z t ∘ Prod.fst = (tIplaStateTheta ∘ Z t) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_tIplaStateTheta.comp (hZ_meas t)) measurable_fst,
      MeasureTheory.measurePreserving_fst.map_eq]
    rfl
  have hmap_Zs : P'.map (tIplaStateTheta ∘ Z_s t) = tIplaThetaMarginal N U := by
    rw [← Measure.map_map measurable_tIplaStateTheta (hZs_meas t), hZs_law ht,
      map_tIplaStateTheta_tIplaRescaledInvariantMeasure hN U]
  have hZ_int : Integrable (fun q ↦ ‖Z t q.1 - Z_s t q‖ ^ 2) P' :=
    (memLp_two_iff_integrable_sq_norm (((hZ_meas t).comp measurable_fst).sub
      (hZs_meas t)).aestronglyMeasurable).mp
      (((hZ_L2 ht).comp_measurePreserving MeasureTheory.measurePreserving_fst).sub (hZs_L2 ht))
  have hθ_int : Integrable
      (fun q ↦ ‖(tIplaStateTheta ∘ Z t ∘ Prod.fst) q - (tIplaStateTheta ∘ Z_s t) q‖ ^ 2) P' := by
    refine hZ_int.mono' (((measurable_tIplaStateTheta.comp
        ((hZ_meas t).comp measurable_fst)).sub
      (measurable_tIplaStateTheta.comp (hZs_meas t))).norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Function.comp_apply, Function.comp_apply,
      Function.comp_apply, ← tIplaStateTheta_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_tIplaStateTheta_le _) 2
  have hw := wassersteinEDist_map_le_sqrt_integral_sq
    (measurable_tIplaStateTheta.comp ((hZ_meas t).comp measurable_fst))
    (measurable_tIplaStateTheta.comp (hZs_meas t)) hθ_int
  rw [hmap_Z, hmap_Zs] at hw
  have hθ_le : ∫ q, ‖(tIplaStateTheta ∘ Z t ∘ Prod.fst) q - (tIplaStateTheta ∘ Z_s t) q‖ ^ 2 ∂P' ≤
      ∫ q, ‖Z t q.1 - Z_s t q‖ ^ 2 ∂P' :=
    integral_mono hθ_int hZ_int fun q ↦ by
      simp only [Function.comp_apply, ← tIplaStateTheta_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_tIplaStateTheta_le _) 2
  let z_star := rescaledJointMinimizer N U
  have hz0_int : Integrable (fun q : Ω × tState(dθ, dx, N) ↦ ‖z₀ q.1 - z_star‖ ^ 2) P' :=
    (memLp_two_iff_integrable_sq_norm ((hz₀_meas.comp measurable_fst).sub
      measurable_const).aestronglyMeasurable).mp
      ((hz₀.comp_measurePreserving MeasureTheory.measurePreserving_fst).sub (memLp_const z_star))
  have hζ_int : Integrable (fun q : Ω × tState(dθ, dx, N) ↦ ‖q.2 - z_star‖ ^ 2) P' :=
    (memLp_two_iff_integrable_sq_norm (measurable_snd.sub measurable_const).aestronglyMeasurable).mp
      (((memLp_two_id_tIplaRescaledInvariantMeasure hN hU_sc.strongConvexOn
        hU_sc.2.1).comp_measurePreserving MeasureTheory.measurePreserving_snd).sub
        (memLp_const z_star))
  have hmink : ∫ q : Ω × tState(dθ, dx, N), ‖z₀ q.1 - q.2‖ ^ 2 ∂P' ≤
      (Real.sqrt (∫ q, ‖z₀ q.1 - z_star‖ ^ 2 ∂P') +
        Real.sqrt (∫ q, ‖q.2 - z_star‖ ^ 2 ∂P')) ^ 2 := by
    simpa only [show ∀ q : Ω × tState(dθ, dx, N), (z₀ q.1 - z_star) - (q.2 - z_star) =
        z₀ q.1 - q.2 from fun q ↦ by abel] using
      integral_norm_sub_sq_le_sqrt_add_sqrt_sq hz0_int hζ_int
  have hfst_eq : ∫ q : Ω × tState(dθ, dx, N), ‖z₀ q.1 - z_star‖ ^ 2 ∂P' =
      ∫ ω, ‖z₀ ω - z_star‖ ^ 2 ∂P := by
    have hfst_asm : AEStronglyMeasurable (fun ω ↦ ‖z₀ ω - z_star‖ ^ 2) (P'.map Prod.fst) := by
      rw [MeasureTheory.measurePreserving_fst.map_eq]
      exact ((hz₀_meas.sub_const z_star).norm.pow_const 2).aestronglyMeasurable
    have him := integral_map (μ := P') (f := fun ω ↦ ‖z₀ ω - z_star‖ ^ 2)
      measurable_fst.aemeasurable hfst_asm
    rw [MeasureTheory.measurePreserving_fst.map_eq] at him
    exact him.symm
  have hsnd_le : ∫ q : Ω × tState(dθ, dx, N), ‖q.2 - z_star‖ ^ 2 ∂P' ≤
      ((dx : ℝ) * N + dθ) / (μ * (N : ℝ)) := by
    have hsnd_asm : AEStronglyMeasurable (fun ζ : tState(dθ, dx, N) ↦ ‖ζ - z_star‖ ^ 2)
        (P'.map Prod.snd) := by
      rw [MeasureTheory.measurePreserving_snd.map_eq]
      exact ((measurable_id.sub_const z_star).norm.pow_const 2).aestronglyMeasurable
    have him := integral_map (μ := P') (f := fun ζ : tState(dθ, dx, N) ↦ ‖ζ - z_star‖ ^ 2)
      measurable_snd.aemeasurable hsnd_asm
    rw [MeasureTheory.measurePreserving_snd.map_eq] at him
    rw [← him]
    exact (integral_norm_sub_rescaledJointMinimizer_sq_tIplaRescaledInvariantMeasure_le
      hN hU_sc.strongConvexOn hU_sc.2.1).trans_eq (by ring)
  have hsqrt_le : Real.sqrt (∫ q, ‖Z t q.1 - Z_s t q‖ ^ 2 ∂P') ≤ Real.exp (-rate * t) *
      (Real.sqrt (∫ ω, ‖z₀ ω - z_star‖ ^ 2 ∂P) +
        Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) := by
    refine (Real.sqrt_le_sqrt ((hcontract ht).trans (mul_le_mul_of_nonneg_left
      hmink (Real.exp_pos _).le))).trans ?_
    rw [Real.sqrt_mul (Real.exp_pos _).le,
      show -2 * rate * t = (-rate * t) * 2 by ring, Real.exp_mul, Real.rpow_two,
      Real.sqrt_sq (Real.exp_pos _).le,
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hfst_eq]
    exact mul_le_mul_of_nonneg_left (by gcongr) (Real.exp_pos _).le
  exact hw.trans (ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hθ_le).trans hsqrt_le))

private lemma product_stationary_setup {μ : ℝ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    let πN := tIplaRescaledInvariantMeasure N U
    let P' := P.prod πN
    let B' : ℝ → (Ω × tState(dθ, dx, N)) → tState(dθ, dx, N) := fun s q ↦ B s q.1
    IsStandardBrownianVec (tIplaVecToFinBM B') P' ∧
      Measurable (Prod.snd : Ω × tState(dθ, dx, N) → _) ∧
      MemLp (Prod.snd : Ω × tState(dθ, dx, N) → _) 2 P' ∧
      P'.map Prod.snd = πN ∧
      IndepFun (Prod.snd : Ω × tState(dθ, dx, N) → _) (fun q (s : ℝ) ↦ B' s q) P' := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have : IsProbabilityMeasure (tIplaRescaledInvariantMeasure N U) :=
    isProbabilityMeasure_tIplaRescaledInvariantMeasure hN hU_sc.strongConvexOn hU_sc.2.1
  have hB' : IsStandardBrownianVec (tIplaVecToFinBM fun s (q : Ω × tState(dθ, dx, N)) ↦ B s q.1)
      (P.prod (tIplaRescaledInvariantMeasure N U)) := by
    have hB'_eq : (tIplaVecToFinBM fun s (q : Ω × tState(dθ, dx, N)) ↦ B s q.1) =
        fun t q ↦ (tIplaVecToFinBM B) t q.1 := by
      ext t q i; simp [tIplaVecToFinBM_apply]
    rw [hB'_eq]
    exact isStandardBrownianVec_comp_measurePreserving hB
      (MeasureTheory.measurePreserving_fst (μ := P) (ν := tIplaRescaledInvariantMeasure N U))
  have hBm : Measurable (fun ω (s : ℝ) ↦ B s ω) := measurable_pi_iff.mpr fun s ↦ by
    have heq : B s = fun ω ↦ (tIplaStateEquivFin dθ dx N).symm (tIplaVecToFinBM B s ω) :=
      funext fun ω ↦ (tIplaFinToVecBM_tIplaVecToFinBM B s ω).symm
    exact heq ▸ (tIplaStateEquivFin dθ dx N).symm.continuous.measurable.comp (hB.measurable_eval s)
  exact ⟨hB', measurable_snd,
    (memLp_two_id_tIplaRescaledInvariantMeasure hN hU_sc.strongConvexOn
      hU_sc.2.1).comp_measurePreserving MeasureTheory.measurePreserving_snd,
    MeasureTheory.measurePreserving_snd.map_eq,
    (indepFun_prod hBm measurable_id).symm⟩

/-- **Proposition 3 (repaired, rescaled)**: under `A1`, `A2`, `0 < N`, and finite initial second
moment, `W₂(Law(ϑ_t^{u,N}), π_Θ^N) ≤ exp(-μ t / N^p) * (√E‖z₀ - z*‖² + √((dx N + dθ)/(μ N)))`.
(Fixes Erratum 3's spurious `μ * N ^ (p + 1)` denominator.) -/
theorem prop3_uCont_ergodicity {p L ℓ μ : ℝ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀_meas : Measurable z₀) (hz₀ : MemLp z₀ 2 P)
    {Z : ℝ → Ω → tState(dθ, dx, N)} (hZ : SolvesUContIPS p z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (P.map fun ω ↦ tIplaStateTheta (Z t ω))
        (tIplaThetaMarginal N U) ≤
      ENNReal.ofReal (Real.exp (-(μ / (N : ℝ) ^ p) * t) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))))) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have : IsProbabilityMeasure (tIplaRescaledInvariantMeasure N U) :=
    isProbabilityMeasure_tIplaRescaledInvariantMeasure hN hU_sc.strongConvexOn hU_sc.2.1
  obtain ⟨hB', hζm, hζL2, hζlaw, hζB'⟩ := product_stationary_setup hN hU_sc hB
  let P' := P.prod (tIplaRescaledInvariantMeasure N U)
  let B' : ℝ → (Ω × tState(dθ, dx, N)) → tState(dθ, dx, N) := fun s q ↦ B s q.1
  have hZ' : SolvesUContIPS p (fun q ↦ z₀ q.1) U B' P' (fun s q ↦ Z s q.1) :=
    solvesAdditiveSDE_iff.mpr ⟨fun s ↦
        (tIplaStateEquivFin dθ dx N).continuous.measurable.comp ((hZ.measurable_eval s).comp
          measurable_fst),
      (MeasureTheory.measurePreserving_fst (μ := P)
        (ν := tIplaRescaledInvariantMeasure N U)).quasiMeasurePreserving.ae hZ.2⟩
  obtain ⟨Z_s, hZs⟩ := exists_solvesUContIPS hN hU_lip hU_sc hζm hζL2 hζB' hB' p
  refine ergodicity_coupling_core hN hU_sc hB hz₀_meas hz₀ hZ.measurable_eval
    (fun {s} hs ↦ memLp_two_of_solvesUContIPS hN hU_lip hU_sc hz₀ hB hZ hs)
    ⟨Z_s, hZs.measurable_eval,
      fun {s} hs ↦ memLp_two_of_solvesUContIPS hN hU_lip hU_sc hζL2 hB' hZs hs,
      fun {s} hs ↦ prop1_invariantMeasure_uCont hN hU_lip hU_sc hB' hζm hζlaw hζB' hZs hs,
      fun {s} hs ↦ integral_norm_sub_sq_le_exp_of_solvesUContIPS hN hU_sc hZ' hZs
        ((hz₀.comp_measurePreserving MeasureTheory.measurePreserving_fst).sub hζL2) hs⟩ ht

/-- **Proposition 3 (repaired, unrescaled)** for unrescaled `ϑ_t^{u,N} = tIplaStateTheta (S t)`. -/
theorem prop3_uCont_ergodicity_unrescaled {p L ℓ μ : ℝ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {s₀ : Ω → tState(dθ, dx, N)} (hs₀_meas : Measurable s₀)
    (hs₀ : MemLp (fun ω ↦ tIplaRescale N (s₀ ω)) 2 P)
    {S : ℝ → Ω → tState(dθ, dx, N)} (hS : SolvesUnrescaledUContIPS p s₀ U B P S)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (P.map fun ω ↦ tIplaStateTheta (S t ω))
        (tIplaThetaMarginal N U) ≤
      ENNReal.ofReal (Real.exp (-(μ / (N : ℝ) ^ p) * t) *
        (Real.sqrt (∫ ω, ‖tIplaRescale N (s₀ ω) - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))))) := by
  simpa only [tIplaStateTheta_tIplaRescale, Function.comp_apply] using
    prop3_uCont_ergodicity hN hU_lip hU_sc hB
      ((tIplaRescale N).continuous.measurable.comp hs₀_meas) hs₀
      ((solvesUContIPS_tIplaRescale_iff p hN).mpr hS) ht

/-- **Proposition 4 (`cCont`, rescaled)**: under `A1`, `A2`, `0 < N`, and finite initial second
moment (A3 is not required for continuous `cCont`),
`W₂(Law(ϑ_t^{c,N}), π_Θ^N) ≤ exp(-μ t) * (√E‖z₀ - z*‖² + √((dx N + dθ)/(μ N)))`. -/
theorem prop4_cCont_ergodicity {L ℓ μ : ℝ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀_meas : Measurable z₀) (hz₀ : MemLp z₀ 2 P)
    {Z : ℝ → Ω → tState(dθ, dx, N)} (hZ : SolvesCContIPS z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (P.map fun ω ↦ tIplaStateTheta (Z t ω))
        (tIplaThetaMarginal N U) ≤
      ENNReal.ofReal (Real.exp (-μ * t) *
        (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))))) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have : IsProbabilityMeasure (tIplaRescaledInvariantMeasure N U) :=
    isProbabilityMeasure_tIplaRescaledInvariantMeasure hN hU_sc.strongConvexOn hU_sc.2.1
  obtain ⟨hB', hζm, hζL2, hζlaw, hζB'⟩ := product_stationary_setup hN hU_sc hB
  let P' := P.prod (tIplaRescaledInvariantMeasure N U)
  let B' : ℝ → (Ω × tState(dθ, dx, N)) → tState(dθ, dx, N) := fun s q ↦ B s q.1
  have hZ' : SolvesCContIPS (fun q ↦ z₀ q.1) U B' P' (fun s q ↦ Z s q.1) :=
    solvesAdditiveSDE_iff.mpr ⟨fun s ↦
        (tIplaStateEquivFin dθ dx N).continuous.measurable.comp ((hZ.measurable_eval s).comp
          measurable_fst),
      (MeasureTheory.measurePreserving_fst (μ := P)
        (ν := tIplaRescaledInvariantMeasure N U)).quasiMeasurePreserving.ae hZ.2⟩
  obtain ⟨Z_s, hZs⟩ := exists_solvesCContIPS hN hU_lip hU_sc hζm hζL2 hζB' hB'
  refine ergodicity_coupling_core hN hU_sc hB hz₀_meas hz₀ hZ.measurable_eval
    (fun {s} hs ↦ memLp_two_of_solvesCContIPS hN hU_lip hU_sc hz₀ hB hZ hs)
    ⟨Z_s, hZs.measurable_eval,
      fun {s} hs ↦ memLp_two_of_solvesCContIPS hN hU_lip hU_sc hζL2 hB' hZs hs,
      fun {s} hs ↦ prop1_invariantMeasure_cCont hN hU_lip hU_sc hB' hζm hζlaw hζB' hZs hs,
      fun {s} hs ↦ integral_norm_sub_sq_le_exp_of_solvesCContIPS hN hU_sc hZ' hZs
        ((hz₀.comp_measurePreserving MeasureTheory.measurePreserving_fst).sub hζL2) hs⟩ ht

/-- **Proposition 4 (`cCont`, unrescaled)** for unrescaled `ϑ_t^{c,N} = tIplaStateTheta (S t)`. -/
theorem prop4_cCont_ergodicity_unrescaled {L ℓ μ : ℝ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {s₀ : Ω → tState(dθ, dx, N)} (hs₀_meas : Measurable s₀)
    (hs₀ : MemLp (fun ω ↦ tIplaRescale N (s₀ ω)) 2 P)
    {S : ℝ → Ω → tState(dθ, dx, N)} (hS : SolvesUnrescaledCContIPS s₀ U B P S)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2 (P.map fun ω ↦ tIplaStateTheta (S t ω))
        (tIplaThetaMarginal N U) ≤
      ENNReal.ofReal (Real.exp (-μ * t) *
        (Real.sqrt (∫ ω, ‖tIplaRescale N (s₀ ω) - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
          Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))))) := by
  simpa only [tIplaStateTheta_tIplaRescale, Function.comp_apply] using
    prop4_cCont_ergodicity hN hU_lip hU_sc hB
      ((tIplaRescale N).continuous.measurable.comp hs₀_meas) hs₀
      ((solvesCContIPS_tIplaRescale_iff hN).mpr hS) ht

end ErgodicityTheorems

/-! ### Part 3: Erratum 3 Counterexample to the Unamended `Proposition 3` Variance Denominator -/

section Erratum3Counterexample

/-- Separable superlinear quartic potential `(θ, x) ↦ (1/2) ‖θ‖² + (1/2) ‖x‖² + (1/4) ‖x‖⁴`
on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
def erratum3QuarticPot (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 4 : ℝ) * ‖tIplaPairX v‖ ^ 4

/-- Definitional formula for `erratum3QuarticPot`. -/
theorem erratum3QuarticPot_def (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    erratum3QuarticPot v = (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 4 : ℝ) * ‖tIplaPairX v‖ ^ 4 := by rfl

private lemma erratum3QuarticPot_eq_split (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    erratum3QuarticPot v =
      (1 / 2 : ℝ) * ‖tIplaPairTheta v‖ ^ 2 +
        ((1 / 2 : ℝ) * ‖tIplaPairX v‖ ^ 2 + (1 / 4 : ℝ) * ‖tIplaPairX v‖ ^ 4) := by
  rw [erratum3QuarticPot_def, norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; ring

private lemma erratum3QuarticPot_contDiff : ContDiff ℝ 1 erratum3QuarticPot := by
  have h1 : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top
  have h2 : ContDiff ℝ 1
      (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (1 / 4 : ℝ) * (‖tIplaPairX v‖ ^ 2) ^ 2) :=
    (contDiff_const.mul (((contDiff_norm_sq ℝ).comp (tIplaPairXCLM 1 1).contDiff).pow 2)).of_le
      le_top
  rw [show erratum3QuarticPot = fun v ↦
      (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 4 : ℝ) * (‖tIplaPairX v‖ ^ 2) ^ 2 from
    funext fun v ↦ by rw [erratum3QuarticPot_def]; ring]
  exact h1.add h2

private lemma erratum3QuarticPot_grad (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    gradient erratum3QuarticPot v =
      v + tIplaPair 0 (‖tIplaPairX v‖ ^ 2 • tIplaPairX v) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt,
    show erratum3QuarticPot = fun w ↦
      (1 / 2 : ℝ) * ‖w‖ ^ 2 + (1 / 4 : ℝ) * ‖tIplaPairX w‖ ^ 4 from
    funext fun w ↦ erratum3QuarticPot_def w]
  have hfd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ v) v := by
    have hq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)
    refine hq.congr_fderiv ?_; ext h
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hfd2 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (1 / 4 : ℝ) * ‖tIplaPairX w‖ ^ 4)
      (InnerProductSpace.toDual ℝ _ (tIplaPair 0 (‖tIplaPairX v‖ ^ 2 • tIplaPairX v))) v := by
    have hx2 := (hasStrictFDerivAt_norm_sq (tIplaPairX v)).hasFDerivAt.comp v
      (tIplaPairXCLM 1 1).hasFDerivAt
    have hx4 := ((hasDerivAt_pow 2 (‖tIplaPairX v‖ ^ 2)).comp_hasFDerivAt v hx2).const_mul (1 / 4)
    rw [show (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (1 / 4 : ℝ) * ‖tIplaPairX w‖ ^ 4) =
        fun w ↦ (1 / 4 : ℝ) * (‖tIplaPairX w‖ ^ 2) ^ 2 from funext fun w ↦ by ring]
    refine hx4.congr_fderiv ?_; ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      tIplaPairXCLM_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair,
      inner_zero_left, zero_add, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine (hfd1.add hfd2).congr_fderiv ?_; ext h
  simp only [add_apply, InnerProductSpace.toDual_apply_apply, inner_add_left]

/-- `erratum3QuarticPot` satisfies `HasPolyLipGrad 4 2` (`L = 4`, `ℓ = 2`, `p = 5`). -/
theorem hasPolyLipGrad_erratum3QuarticPot : HasPolyLipGrad 4 2 erratum3QuarticPot := by
  refine ⟨erratum3QuarticPot_contDiff, by norm_num, by norm_num, fun v v' ↦ ?_⟩
  rw [erratum3QuarticPot_grad v, erratum3QuarticPot_grad v',
    show (v + tIplaPair 0 (‖tIplaPairX v‖ ^ 2 • tIplaPairX v)) -
        (v' + tIplaPair 0 (‖tIplaPairX v'‖ ^ 2 • tIplaPairX v')) =
      (v - v') + tIplaPair 0 (‖tIplaPairX v‖ ^ 2 • tIplaPairX v -
        ‖tIplaPairX v'‖ ^ 2 • tIplaPairX v') by
      rw [add_sub_add_comm, ← tIplaPair_sub, sub_zero]]
  have hxn : ‖tIplaPairX v‖ ≤ ‖v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hx'n : ‖tIplaPairX v'‖ ≤ ‖v'‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hdx : ‖tIplaPairX v - tIplaPairX v'‖ ≤ ‖v - v'‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← tIplaPairX_sub, norm_sq_eq_tIplaPairTheta_add_tIplaPairX]
      exact le_add_of_nonneg_left (sq_nonneg _))
  have hcubic : ‖‖tIplaPairX v‖ ^ 2 • tIplaPairX v - ‖tIplaPairX v'‖ ^ 2 • tIplaPairX v'‖ ≤
      2 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) * ‖v - v'‖ := by
    rw [show ‖tIplaPairX v‖ ^ 2 • tIplaPairX v - ‖tIplaPairX v'‖ ^ 2 • tIplaPairX v' =
        ‖tIplaPairX v‖ ^ 2 • (tIplaPairX v - tIplaPairX v') +
          (‖tIplaPairX v‖ ^ 2 - ‖tIplaPairX v'‖ ^ 2) • tIplaPairX v' by
      rw [smul_sub, sub_smul]; abel]
    have h1 : ‖‖tIplaPairX v‖ ^ 2 • (tIplaPairX v - tIplaPairX v')‖ ≤
        ‖tIplaPairX v‖ ^ 2 * ‖v - v'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hdx (sq_nonneg _)
    have h2 : ‖(‖tIplaPairX v‖ ^ 2 - ‖tIplaPairX v'‖ ^ 2) • tIplaPairX v'‖ ≤
        (‖tIplaPairX v‖ + ‖tIplaPairX v'‖) * ‖tIplaPairX v'‖ * ‖v - v'‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show ‖tIplaPairX v‖ ^ 2 - ‖tIplaPairX v'‖ ^ 2 =
          (‖tIplaPairX v‖ - ‖tIplaPairX v'‖) * (‖tIplaPairX v‖ + ‖tIplaPairX v'‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hab : |‖tIplaPairX v‖ - ‖tIplaPairX v'‖| ≤ ‖v - v'‖ :=
        (abs_norm_sub_norm_le (tIplaPairX v) (tIplaPairX v')).trans hdx
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hab
          (add_nonneg (norm_nonneg (tIplaPairX v)) (norm_nonneg (tIplaPairX v'))))
        (norm_nonneg (tIplaPairX v'))
      linarith
    have hpair : ‖tIplaPairX v‖ ^ 2 + (‖tIplaPairX v‖ + ‖tIplaPairX v'‖) * ‖tIplaPairX v'‖ ≤
        2 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) := by
      have hsq1 : ‖tIplaPairX v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hxn
      have hsq2 : ‖tIplaPairX v'‖ ^ 2 ≤ ‖v'‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx'n
      nlinarith [sq_nonneg (‖tIplaPairX v‖ - ‖tIplaPairX v'‖), norm_nonneg (tIplaPairX v),
        norm_nonneg (tIplaPairX v')]
    exact (norm_add_le _ _).trans (by
      have h3 := add_le_add h1 h2
      have h4 := mul_le_mul_of_nonneg_right hpair (norm_nonneg (v - v'))
      linarith)
  have hpair_norm : ‖tIplaPair (0 : EuclideanSpace ℝ (Fin 1))
      (‖tIplaPairX v‖ ^ 2 • tIplaPairX v - ‖tIplaPairX v'‖ ^ 2 • tIplaPairX v')‖ =
      ‖‖tIplaPairX v‖ ^ 2 • tIplaPairX v - ‖tIplaPairX v'‖ ^ 2 • tIplaPairX v'‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_tIplaPair, norm_zero, zero_pow two_ne_zero, zero_add])
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  calc ‖(v - v') + tIplaPair 0 (‖tIplaPairX v‖ ^ 2 • tIplaPairX v -
          ‖tIplaPairX v'‖ ^ 2 • tIplaPairX v')‖
      ≤ ‖v - v'‖ + 2 * (‖v‖ ^ 2 + ‖v'‖ ^ 2) * ‖v - v'‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (hpair_norm.le.trans hcubic))
    _ ≤ 4 * (1 + ‖v‖ ^ 2 + ‖v'‖ ^ 2) * ‖v - v'‖ := by
        nlinarith [norm_nonneg (v - v'), sq_nonneg ‖v‖, sq_nonneg ‖v'‖]

/-- `erratum3QuarticPot` is `1`-strongly convex (`HasStrongConvexGrad 1`). -/
theorem hasStrongConvexGrad_erratum3QuarticPot : HasStrongConvexGrad 1 erratum3QuarticPot := by
  refine ⟨erratum3QuarticPot_contDiff, one_pos, fun v v' ↦ ?_⟩
  rw [one_mul, erratum3QuarticPot_grad v, erratum3QuarticPot_grad v',
    show (v + tIplaPair 0 (‖tIplaPairX v‖ ^ 2 • tIplaPairX v)) -
        (v' + tIplaPair 0 (‖tIplaPairX v'‖ ^ 2 • tIplaPairX v')) =
      (v - v') + tIplaPair 0 (‖tIplaPairX v‖ ^ 2 • tIplaPairX v -
        ‖tIplaPairX v'‖ ^ 2 • tIplaPairX v') by
      rw [add_sub_add_comm, ← tIplaPair_sub, sub_zero],
    inner_add_right, real_inner_self_eq_norm_sq, inner_eq_tIplaPairTheta_add_tIplaPairX,
    tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair, inner_zero_right, zero_add, tIplaPairX_sub]
  have hmono : 0 ≤ ⟪tIplaPairX v - tIplaPairX v',
      ‖tIplaPairX v‖ ^ 2 • tIplaPairX v - ‖tIplaPairX v'‖ ^ 2 • tIplaPairX v'⟫_ℝ := by
    let a := tIplaPairX v (0 : Fin 1); let b := tIplaPairX v' (0 : Fin 1)
    have hna : ‖tIplaPairX v‖ ^ 2 = a ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, a]
    have hnb : ‖tIplaPairX v'‖ ^ 2 = b ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, b]
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [Real.inner_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hna, hnb]
    have hident : 0 ≤ (a - b) * (a ^ 2 * a - b ^ 2 * b) := by
      rw [show (a - b) * (a ^ 2 * a - b ^ 2 * b) =
          (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) by ring]
      exact mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b])
    simpa only [a, b, mul_comm] using hident
  linarith

/-- Unique optimizers of `erratum3QuarticPot` are all `0`. -/
theorem rescaledJointMinimizer_erratum3QuarticPot :
    rescaledJointMinimizer 2 erratum3QuarticPot = 0 := by
  have hsc := hasStrongConvexGrad_erratum3QuarticPot.strongConvexOn
  have hmin : jointMinimizer erratum3QuarticPot = 0 :=
    (eq_jointMinimizer_of_isMinOn hsc one_pos fun v _ ↦ by
      change erratum3QuarticPot 0 ≤ erratum3QuarticPot v
      rw [erratum3QuarticPot_def, erratum3QuarticPot_def]
      simp only [norm_zero, tIplaPairX_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 4 ≠ 0),
        mul_zero, add_zero]
      positivity).symm
  rw [rescaledJointMinimizer_def, hmin, tIplaPairTheta_zero, tIplaPairX_zero,
    show (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 from rfl, tIplaState_zero, map_zero]

private lemma tilted_add_const {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ)
    (c : ℝ) (hf : Integrable (fun x ↦ Real.exp (f x)) μ) :
    μ.tilted (fun x ↦ f x + c) = μ.tilted f := by
  have hfc : Integrable (fun x ↦ Real.exp (f x + c)) μ := by
    simpa only [Real.exp_add] using hf.mul_const (Real.exp c)
  have hint_eq : ∫ u, Real.exp (f u + c) ∂μ = (∫ u, Real.exp (f u) ∂μ) * Real.exp c := by
    simp_rw [Real.exp_add]; exact integral_mul_const _ _
  ext s hs
  rw [tilted_apply' _ _ hs, tilted_apply' _ _ hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [Real.exp_add, hint_eq, mul_div_mul_right _ _ (Real.exp_pos c).ne']

private noncomputable def finOneProdEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ × (Fin 0 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0)

private lemma measurePreserving_finOneProdEquiv :
    MeasurePreserving finOneProdEquiv volume (volume.prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0)

private lemma tIplaThetaMarginal_erratum3QuarticPot :
    tIplaThetaMarginal 2 erratum3QuarticPot =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted (fun θ ↦ -‖θ‖ ^ 2) := by
  have hsc := hasStrongConvexGrad_erratum3QuarticPot.strongConvexOn
  rw [tIplaThetaMarginal_eq_tilted hsc one_pos]
  let Vx : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 4 : ℝ) * ‖x‖ ^ 4
  let Zx : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-Vx x)
  have hZx_pos : 0 < Zx := by
    have h0 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-Vx x)) =
        fun x ↦ Real.exp (-erratum3QuarticPot (tIplaPair 0 x)) := funext fun x ↦ by
      simp [erratum3QuarticPot_eq_split, Vx]
    simpa only [Zx, h0, marginalLikelihood_def] using marginalLikelihood_pos hsc one_pos 0
  have hfn : (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      -(2 : ℝ) * (-Real.log (marginalLikelihood erratum3QuarticPot θ))) =
      fun θ ↦ -‖θ‖ ^ 2 + 2 * Real.log Zx := funext fun θ ↦ by
    have hlik : marginalLikelihood erratum3QuarticPot θ =
        Real.exp (-(1 / 2 : ℝ) * ‖θ‖ ^ 2) * Zx := by
      have hsplit : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          Real.exp (-erratum3QuarticPot (tIplaPair θ x))) =
          fun x ↦ Real.exp (-(1 / 2 : ℝ) * ‖θ‖ ^ 2) * Real.exp (-Vx x) := funext fun x ↦ by
        rw [erratum3QuarticPot_eq_split, tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair,
          ← Real.exp_add]
        congr 1; dsimp only [Vx]; ring
      rw [marginalLikelihood_def, hsplit, integral_const_mul]
    rw [hlik, Real.log_mul (Real.exp_pos _).ne' hZx_pos.ne', Real.log_exp]; ring
  have hexp : Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖θ‖ ^ 2)) volume := by
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
      ⟨by rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp⟩
    have hu : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume := by
      convert integrable_exp_neg_mul_sq zero_lt_one using 2 with u; rw [neg_one_mul]
    have hp : Integrable (fun p : ℝ × (Fin 0 → ℝ) ↦ Real.exp (-p.1 ^ 2))
        (volume.prod (volume : Measure (Fin 0 → ℝ))) :=
      hu.comp_fst (volume : Measure (Fin 0 → ℝ))
    have he_norm : ∀ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ ^ 2 = (finOneProdEquiv θ).1 ^ 2 := fun θ ↦ by
      simp [EuclideanSpace.real_norm_sq_eq, finOneProdEquiv]
    simpa only [Function.comp_def, ← he_norm] using
      (measurePreserving_finOneProdEquiv.integrable_comp_emb
        finOneProdEquiv.measurableEmbedding).mpr hp
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) from rfl, hfn]
  exact tilted_add_const volume (fun θ ↦ -‖θ‖ ^ 2) (2 * Real.log Zx) hexp

private lemma integral_gaussian_sq_div_eq_half :
    ∫ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ ^ 2 ∂
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted (fun θ ↦ -‖θ‖ ^ 2)) =
      1 / 2 := by
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
    ⟨by rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp⟩
  have he_norm : ∀ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ ^ 2 = (finOneProdEquiv θ).1 ^ 2 := fun θ ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, finOneProdEquiv]
  have h1 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume := by
    convert integrable_exp_neg_mul_sq zero_lt_one using 2 with u; rw [neg_one_mul]
  have h2 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) volume := by
    convert integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (s := 2) (by norm_num) using 2 with u
    rw [Real.rpow_two, neg_one_mul]
  have h3 : Integrable (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) volume := by
    convert integrable_mul_exp_neg_mul_sq zero_lt_one using 2 with u; rw [neg_one_mul]
  have hibp : ∫ u : ℝ, (Real.exp (-u ^ 2) - 2 * u ^ 2 * Real.exp (-u ^ 2)) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun u ↦ ?_)
      (h1.sub (by simpa only [mul_assoc] using h2.const_mul 2)) h3
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * u * Real.exp (-u ^ 2)) u :=
      ((Real.hasDerivAt_exp _).comp u (hasDerivAt_pow 2 u).neg).congr_deriv (by simp; ring)
    exact ((hasDerivAt_id u).mul hd1).congr_deriv (by simp; ring)
  have hsq_int : ∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2) = (1 / 2 : ℝ) * ∫ u : ℝ, Real.exp (-u ^ 2) := by
    rw [integral_sub h1 (by simpa only [mul_assoc] using h2.const_mul 2),
      show (fun u : ℝ ↦ 2 * u ^ 2 * Real.exp (-u ^ 2)) = fun u ↦ 2 * (u ^ 2 * Real.exp (-u ^ 2))
        from funext fun u ↦ by ring,
      integral_const_mul] at hibp
    linarith
  have hpos : 0 < ∫ u : ℝ, Real.exp (-u ^ 2) := by
    have hg := integral_gaussian (1 : ℝ)
    simp only [neg_one_mul, div_one] at hg; rw [hg]; positivity
  have hI1 : ∫ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ ^ 2 * Real.exp (-‖θ‖ ^ 2) ∂volume =
      ∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2) := by
    have hp1 : Integrable (fun p : ℝ × (Fin 0 → ℝ) ↦ p.1 ^ 2 * Real.exp (-p.1 ^ 2))
        (volume.prod (volume : Measure (Fin 0 → ℝ))) :=
      h2.comp_fst (volume : Measure (Fin 0 → ℝ))
    calc ∫ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ ^ 2 * Real.exp (-‖θ‖ ^ 2) ∂volume
        = ∫ θ : EuclideanSpace ℝ (Fin 1),
            (finOneProdEquiv θ).1 ^ 2 * Real.exp (-(finOneProdEquiv θ).1 ^ 2) ∂volume := by
          simp_rw [he_norm]
      _ = ∫ p : ℝ × (Fin 0 → ℝ), p.1 ^ 2 * Real.exp (-p.1 ^ 2) ∂(volume.prod volume) := by
          rw [← measurePreserving_finOneProdEquiv.integral_comp']
      _ = ∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2) := by
          rw [integral_prod _ hp1]; simp [integral_const]
  have hI2 : ∫ θ : EuclideanSpace ℝ (Fin 1), Real.exp (-‖θ‖ ^ 2) ∂volume =
      ∫ u : ℝ, Real.exp (-u ^ 2) := by
    have hp2 : Integrable (fun p : ℝ × (Fin 0 → ℝ) ↦ Real.exp (-p.1 ^ 2))
        (volume.prod (volume : Measure (Fin 0 → ℝ))) :=
      h1.comp_fst (volume : Measure (Fin 0 → ℝ))
    calc ∫ θ : EuclideanSpace ℝ (Fin 1), Real.exp (-‖θ‖ ^ 2) ∂volume
        = ∫ θ : EuclideanSpace ℝ (Fin 1), Real.exp (-(finOneProdEquiv θ).1 ^ 2) ∂volume := by
          simp_rw [he_norm]
      _ = ∫ p : ℝ × (Fin 0 → ℝ), Real.exp (-p.1 ^ 2) ∂(volume.prod volume) := by
          rw [← measurePreserving_finOneProdEquiv.integral_comp']
      _ = ∫ u : ℝ, Real.exp (-u ^ 2) := by
          rw [integral_prod _ hp2]; simp [integral_const]
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _), integral_div, hI1, hI2, hsq_int]
  field_simp [hpos.ne']

/-- **Erratum 3 counterexample (`Proposition 3`)**: on `dθ = 1, dx = 1, N = 2` with
`erratum3QuarticPot` (`L = 4, ℓ = 2, p = 5, μ = 1`) and `z₀ = 0` at `t = 0`, the true `W₂`
distance `√(1 / 2)` strictly exceeds the paper's unamended `Proposition 3` right-hand side
`√(3 / 64)` (`(dx * N + dθ) / (μ * N ^ (p + 1))`). -/
theorem erratum3_prop3_unrepaired_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 2 × Fin 1)))
      (Z : ℝ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 2 × Fin 1))),
      IsStandardBrownianVec (tIplaVecToFinBM B) P ∧
      HasPolyLipGrad 4 2 erratum3QuarticPot ∧
      HasStrongConvexGrad 1 erratum3QuarticPot ∧
      HasFiniteInitialMoment (dθ := 1) (dx := 1) (N := 2) 2 P (fun _ ↦ 0) ∧
      SolvesUContIPS (tIplaExponent 2) (fun _ ↦ 0) erratum3QuarticPot B P Z ∧
      ENNReal.ofReal (Real.exp (-(1 / (2 : ℝ) ^ (tIplaExponent 2)) * 0) *
          (Real.sqrt (∫ _, ‖(0 : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 2 × Fin 1))) -
              rescaledJointMinimizer 2 erratum3QuarticPot‖ ^ 2 ∂P) +
            Real.sqrt (((1 : ℝ) * 2 + 1) / (1 * (2 : ℝ) ^ (tIplaExponent 2 + 1))))) <
        TauCeti.wassersteinEDist 2 (P.map fun ω ↦ tIplaStateTheta (Z 0 ω))
          (tIplaThetaMarginal 2 erratum3QuarticPot) := by
  obtain ⟨Ω, hΩ, P, B_fin, hB_fin⟩ := exists_isStandardBrownianVec (1 + 2 * 1)
  have : IsProbabilityMeasure P := hB_fin.isProbabilityMeasure
  let B := tIplaFinToVecBM (dθ := 1) (dx := 1) (N := 2) B_fin
  have hB : IsStandardBrownianVec (tIplaVecToFinBM B) P := by
    have hB_eq : tIplaVecToFinBM B = B_fin :=
      funext fun t ↦ funext fun ω ↦ tIplaVecToFinBM_tIplaFinToVecBM B_fin t ω
    exact hB_eq ▸ hB_fin
  let z₀ : Ω → tState(1, 1, 2) := fun _ ↦ 0
  have hz_fin : HasFiniteInitialMoment (dθ := 1) (dx := 1) (N := 2) 2 P z₀ :=
    (hasFiniteInitialMoment_iff 2 P z₀).mpr ⟨aestronglyMeasurable_const, by
      simp only [z₀, norm_zero, Real.zero_rpow (by positivity : 4 * ((2 : ℝ) + 1) ≠ 0)]
      exact integrable_zero Ω ℝ P⟩
  obtain ⟨Z, hZ⟩ := exists_solvesUContIPS (N := 2) (by norm_num) hasPolyLipGrad_erratum3QuarticPot
    hasStrongConvexGrad_erratum3QuarticPot measurable_const (memLp_const (0 : tState(1, 1, 2)))
    (indepFun_const_left (0 : tState(1, 1, 2)) _) hB (tIplaExponent 2)
  have hZ0 : (fun ω ↦ tIplaStateTheta (Z 0 ω)) =ᵐ[P] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) :=
    (hZ.apply_zero_ae (.of_forall fun ω ↦ by
      simp [B, hB_fin.init_zero ω])).mono fun ω h ↦ by simp [h]
  have hmap0 : P.map (fun ω ↦ tIplaStateTheta (Z 0 ω)) = Measure.dirac 0 := by
    rw [Measure.map_congr hZ0, Measure.map_const, measure_univ, one_smul]
  have hw_eq : TauCeti.wassersteinEDist 2 (P.map fun ω ↦ tIplaStateTheta (Z 0 ω))
      (tIplaThetaMarginal 2 erratum3QuarticPot) = ENNReal.ofReal (Real.sqrt (1 / 2)) := by
    have : IsProbabilityMeasure (tIplaThetaMarginal (dθ := 1) (dx := 1) 2 erratum3QuarticPot) :=
      isProbabilityMeasure_tIplaThetaMarginal (by norm_num)
        hasStrongConvexGrad_erratum3QuarticPot.strongConvexOn one_pos
    have h_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ edist 0 y)
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted (fun θ ↦ -‖θ‖ ^ 2)) :=
      (continuous_const.edist continuous_id').measurable.aestronglyMeasurable
    rw [hmap0, TauCeti.wassersteinEDist_dirac_left continuous_edist.measurable 2 0 _,
      tIplaThetaMarginal_erratum3QuarticPot,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top h_meas]
    simp only [ENNReal.toReal_ofNat, edist_zero_left, eNorm_eq_self]
    have hsc_norm : StrongConvexOn Set.univ (2 : ℝ)
        (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have h1 : ‖a • x + b • y‖ ^ 2 =
          a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, conj_trivial]; ring
      have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      rw [h1, h2]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring_nf; rfl
    have hint : Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2)
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted (fun θ ↦ -‖θ‖ ^ 2)) := by
      simpa only [sub_zero] using integrable_norm_sub_sq_tilted_of_strongConvexOn
        hsc_norm (by norm_num : (0 : ℝ) < 2) (0 : EuclideanSpace ℝ (Fin 1))
    have hl : ∫⁻ θ : EuclideanSpace ℝ (Fin 1), (‖θ‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂
          ((volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted (fun θ ↦ -‖θ‖ ^ 2)) =
        ∫⁻ θ : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (‖θ‖ ^ 2) ∂
          ((volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted (fun θ ↦ -‖θ‖ ^ 2)) :=
      lintegral_congr fun θ ↦ by
        rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
          NNReal.coe_pow, coe_nnNorm]
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow, integral_gaussian_sq_div_eq_half]
  refine ⟨Ω, hΩ, P, B, Z, hB, hasPolyLipGrad_erratum3QuarticPot,
    hasStrongConvexGrad_erratum3QuarticPot, hz_fin, hZ, ?_⟩
  rw [hw_eq, rescaledJointMinimizer_erratum3QuarticPot, sub_self, norm_zero,
    zero_pow two_ne_zero, integral_zero, Real.sqrt_zero, zero_add, mul_zero, Real.exp_zero,
    one_mul, ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [tIplaExponent_def]; norm_num

end Erratum3Counterexample

end Papers.arxiv_2403_19587

end
end
