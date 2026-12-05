module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Kucharski, "Dimension-free estimates
   for positivity-preserving Riesz transforms related to Schr\"odinger operators with certain
   potentials", arXiv:2405.01415, https://arxiv.org/abs/2405.01415 (DOI:
   https://doi.org/10.4064/sm250507-8-1, Studia Mathematica). Original paper copyright (c)
   2026 Maciej Kucharski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2405_01415.Duality
public import Papers.arxiv_2405_01415.LInfEstimate

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dimension-Free $L^1$ Estimates for Positivity-Preserving Riesz Transforms

This module formalizes Section 5 (`\label{sec:L1}`, `\label{eq:L1def}`, `\label{eq:L1def2}`,
`\label{eq:etLV}`, `\label{eq:aux}`, `\label{thm2'}`, `\label{thm2}`) of Maciej Kucharski,
*Dimension-free estimates for positivity-preserving Riesz transforms related to Schrödinger
operators with certain potentials* (`arXiv:2405.01415`), proved entirely under standard Lean
axioms:

1. **One-dimensional potential-power estimate (`\label{eq:etLV}`) and tail bound**:
   `schrodingerSemigroup1D_Vᵢ_rpow_le` bounds `e^{-tL_i}(V_i^a)(x)` by
   `C * (t ^ (a * α / 2) + V_i(x) ^ a * e^{-tL_i}(1)(x))`, and
   `schrodingerSemigroup1D_Vᵢ_rpow_tail_le` deduces a uniform bound for all `t ≥ N > 0` via
   `oneDimSemigroup_decay_small_t`, `rpow_mul_exp_neg_mul_le`, and
   `schrodingerSemigroup1D_add_coordFn_le`.
2. **Gamma auxiliary integral (`\label{eq:aux}`)**:
   `integral_exp_neg_mul_rpow_mul_rpow` evaluates `∫₀^∞ exp (-A t^β) t^γ dt` in closed form.
3. **Main adjoint $L^\infty$ estimate (`\label{thm2'}`)**:
   `adjointRieszPotential_one_pointwise_le`,
   `integrableOn_schrodingerSemigroup_totalPotential_rpow`, and `adjointRieszPotential_one_norm_le`
   establish dimension-free bounds on `L^{-a}(V^a)` for all dimensions `d`, `0 < α ≤ 2`, and
   `0 < a ≤ 1`.
4. **Regularized adjoint limit (`\label{eq:L1def2}`)**:
   `adjointRieszPotentialReg`, `integrableOn_adjointRieszPotentialReg`,
   `measurable_adjointRieszPotentialReg`, and `tendsto_adjointRieszPotentialReg` justify the
   truncated exponential regularization and its limit as `N → ∞` via dominated convergence.
5. **Main dimension-free $L^1$ boundedness (`\label{thm2}`) and witness**:
   `rieszTransform_L1_bounded` combines `adjointRieszPotential_one_pointwise_le` with the
   duality reduction of `Duality.lean`, and `harmonicOscillator_L1_witness` instantiates both
   bounds on the 3D harmonic oscillator.

## Main declarations

* `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_Vᵢ_rpow_le`
* `Papers.«arxiv-2405.01415».schrodingerSemigroup1D_Vᵢ_rpow_tail_le`
* `Papers.«arxiv-2405.01415».integral_exp_neg_mul_rpow_mul_rpow`
* `Papers.«arxiv-2405.01415».adjointRieszPotential_one_pointwise_le`
* `Papers.«arxiv-2405.01415».integrableOn_schrodingerSemigroup_totalPotential_rpow`
* `Papers.«arxiv-2405.01415».adjointRieszPotential_one_norm_le`
* `Papers.«arxiv-2405.01415».adjointRieszPotentialReg`
* `Papers.«arxiv-2405.01415».adjointRieszPotentialReg_def`
* `Papers.«arxiv-2405.01415».integrableOn_adjointRieszPotentialReg`
* `Papers.«arxiv-2405.01415».measurable_adjointRieszPotentialReg`
* `Papers.«arxiv-2405.01415».tendsto_adjointRieszPotentialReg`
* `Papers.«arxiv-2405.01415».rieszTransform_L1_bounded`
* `Papers.«arxiv-2405.01415».harmonicOscillator_L1_witness`

## Source correspondence

* `schrodinger_dimfree5.tex`:
  `\label{thm2}` (Section 1), and Section 5 (`\label{sec:L1}`, `\label{eq:L1def}`,
  `\label{eq:L1def2}`, `\label{thm2'}`, `\label{eq:etLV}`, `\label{eq:aux}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_01415

section Helpers

private lemma isCoordPotential_nonneg_M_of_fin {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (i : Fin d) : 0 ≤ M := by
  have h1 := hV.lower_bound i (EuclideanSpace.single i 1)
  have h2 := hV.upper_bound i (EuclideanSpace.single i 1)
  simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, abs_one, Real.one_rpow,
    mul_one] at h1 h2
  linarith

private lemma measurable_intervalIntegral_upper_left' {α : Type*} [MeasurableSpace α]
    {f : ℝ → α → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × α ↦ ∫ s in (0 : ℝ)..p.1, f s p.2) := by
  have hIoc (a b : ℝ × α → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun p : ℝ × α ↦ ∫ s in Ioc (a p) (b p), f s p.2) := by
    let S : Set (ℝ × (ℝ × α)) := {q | a q.2 < q.1} ∩ {q | q.1 ≤ b q.2}
    have hS : MeasurableSet S :=
      (measurableSet_lt (ha.comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst (hb.comp measurable_snd))
    have hlift : Measurable (fun q : ℝ × (ℝ × α) ↦ f q.1 q.2.2) :=
      hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have heq : (fun p : ℝ × α ↦ ∫ s in Ioc (a p) (b p), f s p.2) =
        fun p ↦ ∫ s : ℝ, S.indicator (fun q : ℝ × (ℝ × α) ↦ f q.1 q.2.2) (s, p) := by
      ext p
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioc (a p) (b p)
      · have hq : (s, p) ∈ S := ⟨hs.1, hs.2⟩
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem hq]
      · have hq : (s, p) ∉ S := fun h ↦ hs ⟨h.1, h.2⟩
        simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hq]
    rw [heq]
    exact (hlift.indicator hS).stronglyMeasurable.integral_prod_left'.measurable
  exact (hIoc (fun _ ↦ 0) Prod.fst measurable_const measurable_fst).sub
    (hIoc Prod.fst (fun _ ↦ 0) measurable_fst measurable_const)

private lemma measurable_uncurry_schrodingerSemigroup' {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ schrodingerSemigroup Vᵢ p.1 f p.2) := by
  have hm_V_joint :
      Measurable (Function.uncurry fun (s : ℝ)
        (q : EuclideanSpace ℝ (Fin d) × (Fin d → ℕ → C(unitInterval, ℝ))) ↦
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
          q.1 i + piGluedWienerProcess (Fin d) i s.toNNReal q.2)) := by
    refine hV.measurable_totalPotential.comp
      ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
        (Measurable.of_eval fun i ↦ ?_))
    refine ((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_fst.comp measurable_snd)).add ?_
    exact (measurable_uncurry_piGluedWienerProcess d i).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  have hm_int := measurable_intervalIntegral_upper_left' hm_V_joint
  have hm_exp : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      Real.exp (-(∫ s in (0 : ℝ)..q.1.1, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦
          q.1.2 i + piGluedWienerProcess (Fin d) i s.toNNReal q.2)))) :=
    Real.continuous_exp.measurable.comp
      (hm_int.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).neg
  have hm_f : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (Fin d → ℕ → C(unitInterval, ℝ)) ↦
      f (WithLp.toLp 2 fun i : Fin d ↦
        q.1.2 i + piGluedWienerProcess (Fin d) i q.1.1.toNNReal q.2)) := by
    refine hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
      (Measurable.of_eval fun i ↦ ?_))
    refine ((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_snd.comp measurable_fst)).add ?_
    exact (measurable_uncurry_piGluedWienerProcess d i).comp
      ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ schrodingerSemigroup Vᵢ p.1 f p.2) =
      fun p ↦ ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..p.1, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦
            p.2 i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        f (WithLp.toLp 2 fun i : Fin d ↦
          p.2 i + piGluedWienerProcess (Fin d) i p.1.toNNReal ω)
        ∂piGluedWienerMeasure (Fin d) := by
    ext p; exact schrodingerSemigroup_def Vᵢ p.1 f p.2
  rw [hfun]
  exact ((hm_exp.mul hm_f).stronglyMeasurable.integral_prod_right').measurable

private lemma integrable_schrodingerSemigroup_Vᵢ_rpow {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α)
    (i : Fin d) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
      Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦
        x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) ^ a)
      (piGluedWienerMeasure (Fin d)) := by
  have hm_int := (measurable_schrodingerSemigroup_integrand hV t
    ((hV.measurable i).pow_const a)).comp
    ((measurable_const : Measurable fun _ ↦ x).prodMk measurable_id)
  have hdom : Integrable (fun ω ↦
      M ^ a * |x i + piGluedWienerProcess (Fin d) i t.toNNReal ω| ^ (α * a))
      (piGluedWienerMeasure (Fin d)) :=
    (integrable_abs_add_piGluedWienerProcess_rpow i (x i) t (mul_nonneg hα.le ha)).const_mul _
  refine hdom.mono' hm_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j t.toNNReal ω
  have hVi_nn : 0 ≤ Vᵢ i y := hV.nonneg hm i y
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hVi_nn a))]
  have hexp : Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
      (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ hV.totalPotential_nonneg hm _))
  have hrpow : Vᵢ i y ^ a ≤ M ^ a * |y i| ^ (α * a) := by
    calc Vᵢ i y ^ a
        ≤ (M * |y i| ^ α) ^ a := Real.rpow_le_rpow hVi_nn (hV.upper_bound i y) ha
      _ = M ^ a * |y i| ^ (α * a) := by
          rw [Real.mul_rpow hM (Real.rpow_nonneg (abs_nonneg _) α), ← Real.rpow_mul (abs_nonneg _)]
  exact (mul_le_mul hexp hrpow (Real.rpow_nonneg hVi_nn a) zero_le_one).trans_eq (one_mul _)

end Helpers

section OneDimPotentialPowerEstimate

/-- **One-dimensional potential-power estimate** (`\label{eq:etLV}`): for `0 < m`, `0 < α`,
and `0 < a`, there exists `C > 0` depending only on `(m, M, α, a)` such that for every dimension
`d`, coordinate potential `Vᵢ` satisfying `IsCoordPotential Vᵢ m M α`, coordinate `i`, point `x`,
and time `t ≥ 0`,
`e^{-tL_i}(V_i^a)(x) ≤ C * (t ^ (a * α / 2) + V_i(x) ^ a * e^{-tL_i}(1)(x))`. -/
theorem schrodingerSemigroup1D_Vᵢ_rpow_le {m M α a : ℝ} (hm : 0 < m)
    (hα : 0 < α) (ha : 0 < a) :
    ∃ C > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α → ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ},
        0 ≤ t →
        schrodingerSemigroup1D Vᵢ i t (fun y ↦ Vᵢ i y ^ a) x ≤
          C * (t ^ (a * α / 2) + Vᵢ i x ^ a * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x) := by
  let M' : ℝ := max M m
  have hM'_pos : 0 < M' := lt_of_lt_of_le hm (le_max_right M m)
  have hgam_pos : 0 < gaussianAbsMoment (a * α) := gaussianAbsMoment_pos (mul_pos ha hα).le
  let K₁ : ℝ := M' ^ a * 2 ^ (a * α)
  let K₂ : ℝ := K₁ / m ^ a
  let C : ℝ := max (K₁ * gaussianAbsMoment (a * α)) K₂
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < K₂) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {d} {Vᵢ} hV i x {t} ht ↦ ?_⟩
  have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M_of_fin hV hm.le i
  have hM_le : M ≤ M' := le_max_left M m
  let E : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
    Real.exp (-(∫ s in (0 : ℝ)..t,
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess s.toNNReal ω)))
  have hE_le1 : ∀ ω, E ω ≤ 1 := fun ω ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (pathIntegral_nonneg (hV.coordPotentialVal_nonneg hm.le i) (gluedWienerProcess · ω) ht))
  have hm_E : Measurable E :=
    Real.continuous_exp.measurable.comp
      ((measurable_pathIntegral_prod (hV.measurable_coordPotentialVal i) t).comp
        (measurable_const.prodMk measurable_id)).neg
  have hint_E : Integrable E stdWienerInfinitePi :=
    Integrable.of_bound hm_E.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hE_le1 ω)
  have hE_int : ∫ ω, E ω ∂stdWienerInfinitePi = schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x := by
    rw [schrodingerSemigroup1D_def]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [E, EuclideanSpace.coordUpdateSlice_def]
  have hint_lhs : Integrable (fun ω ↦ E ω *
      coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a) stdWienerInfinitePi :=
    integrable_schrodingerSemigroup1D_coordPotentialVal_rpow hV hm.le hM_nn hα i ht ha.le x
  have hint_B : Integrable (fun ω ↦ K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α))
      stdWienerInfinitePi :=
    (integrable_abs_gluedWienerProcess_rpow t (mul_pos ha hα).le).const_mul K₁
  have hint_rhs : Integrable (fun ω ↦ K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α) +
      (K₂ * Vᵢ i x ^ a) * E ω) stdWienerInfinitePi :=
    hint_B.add (hint_E.const_mul _)
  have hxi_pow : |x i| ^ (a * α) ≤ Vᵢ i x ^ a / m ^ a := by
    have hlow : |x i| ^ α ≤ Vᵢ i x / m := by
      rw [le_div_iff₀ hm, mul_comm]; exact hV.lower_bound i x
    calc |x i| ^ (a * α)
        = (|x i| ^ α) ^ a := by rw [← Real.rpow_mul (abs_nonneg _), mul_comm α a]
      _ ≤ (Vᵢ i x / m) ^ a := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hlow ha.le
      _ = Vᵢ i x ^ a / m ^ a := Real.div_rpow (hV.nonneg hm.le i x) hm.le a
  have hpw : ∀ ω, E ω * coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a ≤
      K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α) + (K₂ * Vᵢ i x ^ a) * E ω := fun ω ↦ by
    have hval_nn := hV.coordPotentialVal_nonneg hm.le i (x i + gluedWienerProcess t.toNNReal ω)
    have hval_le : coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a ≤
        K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α) + K₂ * Vᵢ i x ^ a := by
      have h1 : coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ≤
          M' * |x i + gluedWienerProcess t.toNNReal ω| ^ α :=
        (hV.coordPotentialVal_upper i _).trans
          (mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (abs_nonneg _) _))
      calc coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a
          ≤ (M' * |x i + gluedWienerProcess t.toNNReal ω| ^ α) ^ a :=
            Real.rpow_le_rpow hval_nn h1 ha.le
        _ = M' ^ a * |x i + gluedWienerProcess t.toNNReal ω| ^ (a * α) := by
            rw [Real.mul_rpow hM'_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _), mul_comm α a]
        _ ≤ M' ^ a * (2 ^ (a * α) *
              (|x i| ^ (a * α) + |gluedWienerProcess t.toNNReal ω| ^ (a * α))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM'_pos.le a)
            exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (mul_pos ha hα).le).trans
              (rpow_add_le_const_mul (abs_nonneg _) (abs_nonneg _) (mul_pos ha hα))
        _ = K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α) + K₁ * |x i| ^ (a * α) := by
            simp only [K₁]; ring
        _ ≤ K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α) + K₁ * (Vᵢ i x ^ a / m ^ a) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hxi_pow (by positivity))
        _ = K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α) + K₂ * Vᵢ i x ^ a := by
            simp only [K₂]; ring
    calc E ω * coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a
        ≤ E ω * (K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α) + K₂ * Vᵢ i x ^ a) :=
          mul_le_mul_of_nonneg_left hval_le (Real.exp_pos _).le
      _ = E ω * (K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α)) + (K₂ * Vᵢ i x ^ a) * E ω := by
          ring
      _ ≤ 1 * (K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α)) + (K₂ * Vᵢ i x ^ a) * E ω :=
          add_le_add (mul_le_mul_of_nonneg_right (hE_le1 ω) (by positivity)) le_rfl
      _ = K₁ * |gluedWienerProcess t.toNNReal ω| ^ (a * α) + (K₂ * Vᵢ i x ^ a) * E ω := by ring
  have hlhs_eq : schrodingerSemigroup1D Vᵢ i t (fun y ↦ Vᵢ i y ^ a) x =
      ∫ ω, E ω * coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a
        ∂stdWienerInfinitePi := by
    rw [schrodingerSemigroup1D_def]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [E]
    rw [EuclideanSpace.coordUpdateSlice_def, hV.eq_coordPotentialVal i]
    simp
  have hmono := integral_mono hint_lhs hint_rhs hpw
  rw [integral_add hint_B (hint_E.const_mul _), integral_const_mul, integral_const_mul,
    (integral_abs_gluedWienerProcess_rpow ht (mul_pos ha hα).le).2, hE_int] at hmono
  rw [hlhs_eq]
  have ht_nn : 0 ≤ t ^ (a * α / 2) := Real.rpow_nonneg ht _
  have hterm2_nn : 0 ≤ Vᵢ i x ^ a * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x :=
    mul_nonneg (Real.rpow_nonneg (hV.nonneg hm.le i x) a)
      (schrodingerSemigroup1D_nonneg Vᵢ i t (fun _ ↦ zero_le_one) x)
  calc ∫ ω, E ω * coordPotentialVal Vᵢ i (x i + gluedWienerProcess t.toNNReal ω) ^ a
        ∂stdWienerInfinitePi
      ≤ K₁ * (gaussianAbsMoment (a * α) * t ^ (a * α / 2)) +
          K₂ * Vᵢ i x ^ a * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x := hmono
    _ = (K₁ * gaussianAbsMoment (a * α)) * t ^ (a * α / 2) +
          K₂ * (Vᵢ i x ^ a * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x) := by ring
    _ ≤ C * t ^ (a * α / 2) +
          C * (Vᵢ i x ^ a * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ht_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hterm2_nn)
    _ = C * (t ^ (a * α / 2) + Vᵢ i x ^ a * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x) := by
        ring

/-- **Uniform large-time 1D potential-power bound**: for `0 < m`, `0 < α ≤ 2`, `0 < a`, and
`0 < N`, there exists `B > 0` depending only on `(m, M, α, a, N)` such that
`e^{-tL_i}(V_i^a)(x) ≤ B` for every dimension `d`, coordinate potential `Vᵢ`, coordinate `i`,
point `x`, and all `t ≥ N`. -/
theorem schrodingerSemigroup1D_Vᵢ_rpow_tail_le {m M α a N : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ha : 0 < a) (hN : 0 < N) :
    ∃ B > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α → ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ},
        N ≤ t → schrodingerSemigroup1D Vᵢ i t (fun y ↦ Vᵢ i y ^ a) x ≤ B := by
  obtain ⟨C₁, hC₁_pos, hetLV⟩ := schrodingerSemigroup1D_Vᵢ_rpow_le (m := m) (M := M) hm hα0 ha
  obtain ⟨cN, hcN_pos, hsmall⟩ := oneDimSemigroup_decay_small_t (m := m) (M := M) hm hα0 hα2 hN
  let B : ℝ := C₁ * (N ^ (a * α / 2) + (a / (cN * N * Real.exp 1)) ^ a)
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun {d} {Vᵢ} hV i x {t} htN ↦ ?_⟩
  have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M_of_fin hV hm.le i
  have hbound_N : ∀ y : EuclideanSpace ℝ (Fin d),
      schrodingerSemigroup1D Vᵢ i N (fun z ↦ Vᵢ i z ^ a) y ≤ B := fun y ↦ by
    have h1 := hetLV hV i y hN.le
    have h2 : schrodingerSemigroup1D Vᵢ i N (fun _ ↦ 1) y ≤ Real.exp (-(cN * N) * Vᵢ i y) := by
      have h := (hsmall hV i y hN.le le_rfl).1
      rwa [show -(cN * N) * Vᵢ i y = -cN * N * Vᵢ i y by ring]
    have hpeak : Vᵢ i y ^ a * schrodingerSemigroup1D Vᵢ i N (fun _ ↦ 1) y ≤
        (a / (cN * N * Real.exp 1)) ^ a :=
      (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hV.nonneg hm.le i y) a)).trans
        (rpow_mul_exp_neg_mul_le (hV.nonneg hm.le i y) ha (mul_pos hcN_pos hN))
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpeak) hC₁_pos.le)
  let g : ℝ → ℝ := fun r ↦ coordPotentialVal Vᵢ i r ^ a
  have hg_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ g (z i)) = fun z ↦ Vᵢ i z ^ a := by
    ext z; simp only [g, hV.eq_coordPotentialVal i z]
  have hstep := schrodingerSemigroup1D_add_coordFn_le hV hm.le hM_nn hα0 i
    (sub_nonneg.mpr htN) hN.le
    ((hV.measurable_coordPotentialVal i).pow_const a)
    (fun r ↦ Real.rpow_nonneg (hV.coordPotentialVal_nonneg hm.le i r) a)
    (fun y ↦ by rw [hg_eq]; exact hbound_N y)
    (fun y ↦ integrable_schrodingerSemigroup1D_coordPotentialVal_rpow hV hm.le hM_nn hα0 i
      hN.le ha.le y)
    x
  rw [sub_add_cancel, hg_eq] at hstep
  exact hstep.trans (mul_le_of_le_one_left hB_pos.le
    (schrodingerSemigroup1D_one_le_one hV hm.le i (sub_nonneg.mpr htN) x))

end OneDimPotentialPowerEstimate

section GammaAuxiliaryIntegral

/-- **Gamma auxiliary integral** (`\label{eq:aux}`): for `A > 0`, `β > 0`, and `γ > -1`,
`∫₀^∞ exp (-A * t ^ β) * t ^ γ dt = Γ((γ + 1) / β) / (β * A ^ ((γ + 1) / β))`. -/
theorem integral_exp_neg_mul_rpow_mul_rpow {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hγ : -1 < γ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-A * t ^ β) * t ^ γ =
      Real.Gamma ((γ + 1) / β) / (β * A ^ ((γ + 1) / β)) := by
  have hcomm : (fun t : ℝ ↦ Real.exp (-A * t ^ β) * t ^ γ) =
      fun t ↦ t ^ γ * Real.exp (-A * t ^ β) := by ext t; ring
  rw [hcomm, integral_rpow_mul_exp_neg_mul_rpow hβ hγ hA, neg_div, Real.rpow_neg hA.le]
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hA_ne : A ^ ((γ + 1) / β) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  field_simp [hβ_ne, hA_ne]

private lemma integrableOn_exp_neg_mul_rpow_mul_rpow {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hγ : -1 < γ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-A * t ^ β) * t ^ γ) (Set.Ioi 0) := by
  have hcomm : (fun t : ℝ ↦ Real.exp (-A * t ^ β) * t ^ γ) =
      fun t ↦ t ^ γ * Real.exp (-A * t ^ β) := by ext t; ring
  rw [hcomm]
  exact integrableOn_rpow_mul_exp_neg_mul_rpow hγ hβ hA

private lemma setIntegral_exp_neg_mul_rpow_mul_rpow_le {S : Set ℝ} (hS : S ⊆ Set.Ioi 0)
    {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hγ : -1 < γ) :
    ∫ t in S, Real.exp (-A * t ^ β) * t ^ γ ≤
      Real.Gamma ((γ + 1) / β) / (β * A ^ ((γ + 1) / β)) := by
  refine (setIntegral_mono_set (integrableOn_exp_neg_mul_rpow_mul_rpow hA hβ hγ)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le γ))
    (Eventually.of_forall fun _ ht ↦ hS ht)).trans_eq
    (integral_exp_neg_mul_rpow_mul_rpow hA hβ hγ)

end GammaAuxiliaryIntegral

section MainAdjointEstimate

private lemma integrableOn_rpow_Ioc_two {a α : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a * α / 2 + a - 1)) (Set.Ioc 0 2) ∧
      ∫ t in Set.Ioc (0 : ℝ) 2, t ^ (a * α / 2 + a - 1) =
        (2 : ℝ) ^ (a * α / 2 + a) / (a * α / 2 + a) := by
  have hγ_gt : -1 < a * α / 2 + a - 1 := by linarith [mul_pos ha0 hα0]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a * α / 2 + a - 1)) (Set.Ioc 0 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mp
      (intervalIntegral.intervalIntegrable_rpow' hγ_gt)
  have hpow := integral_rpow (a := (0 : ℝ)) (b := 2) (Or.inl hγ_gt)
  have hexp_pos : 0 < a * α / 2 + a := by linarith [mul_pos ha0 hα0]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hpow
  rw [show a * α / 2 + a - 1 + 1 = a * α / 2 + a by ring,
    Real.zero_rpow hexp_pos.ne', sub_zero] at hpow
  exact ⟨hint, hpow⟩

private lemma gA_integrableOn_and_integral_le {V r a : ℝ}
    (hV_nn : 0 ≤ V) (hr : 0 < r) (ha0 : 0 < a) :
    let g : ℝ → ℝ := fun t ↦ V ^ a * Real.exp (-(r * V) * t ^ (1 : ℝ)) * t ^ (a - 1)
    IntegrableOn g (Set.Ioc 0 2) ∧
      ∫ t in Set.Ioc (0 : ℝ) 2, g t ≤ Real.Gamma a / r ^ a := by
  intro g
  rcases hV_nn.eq_or_lt with rfl | hV_pos
  · have hzero : g = fun _ ↦ 0 := by ext t; simp [g, Real.zero_rpow ha0.ne']
    rw [hzero, integral_zero]
    exact ⟨integrableOn_zero, div_nonneg (Real.Gamma_pos_of_pos ha0).le (by positivity)⟩
  · have heq : g = fun t ↦ V ^ a * (Real.exp (-(r * V) * t ^ (1 : ℝ)) * t ^ (a - 1)) := by
      ext t; simp only [g]; ring
    rw [heq]
    refine ⟨((integrableOn_exp_neg_mul_rpow_mul_rpow (by positivity) one_pos
      (by linarith)).mono_set Set.Ioc_subset_Ioi_self).const_mul _, ?_⟩
    rw [integral_const_mul]
    have hgam := setIntegral_exp_neg_mul_rpow_mul_rpow_le (S := Set.Ioc 0 2)
      Set.Ioc_subset_Ioi_self (by positivity : 0 < r * V) one_pos (by linarith : -1 < a - 1)
    simp only [sub_add_cancel, div_one, one_mul] at hgam
    calc V ^ a * ∫ t in Set.Ioc (0 : ℝ) 2,
            Real.exp (-(r * V) * t ^ (1 : ℝ)) * t ^ (a - 1)
        ≤ V ^ a * (Real.Gamma a / (r * V) ^ a) :=
          mul_le_mul_of_nonneg_left hgam (Real.rpow_nonneg hV_nn a)
      _ = Real.Gamma a / r ^ a := by
          rw [Real.mul_rpow hr.le hV_nn]
          have hVa_ne : V ^ a ≠ 0 := (Real.rpow_pos_of_pos hV_pos a).ne'
          have hra_ne : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr a).ne'
          field_simp [hVa_ne, hra_ne]

private lemma adjointRieszPotential_one_nonneg {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ adjointRieszPotential Vᵢ a (fun _ ↦ 1) x := by
  rw [adjointRieszPotential_one_eq]
  refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)
    (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
  exact mul_nonneg
    (schrodingerSemigroup_nonneg Vᵢ t
      (fun y ↦ Real.rpow_nonneg (hV.totalPotential_nonneg hm y) a) x)
    (Real.rpow_nonneg (mem_Ioi.mp ht).le (a - 1))

private lemma measurable_adjointRieszPotential_one {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (a : ℝ) :
    Measurable (adjointRieszPotential Vᵢ a (fun _ ↦ 1)) := by
  have hm_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      schrodingerSemigroup Vᵢ p.1 (fun y ↦ totalPotential Vᵢ y ^ a) p.2 * p.1 ^ (a - 1)) :=
    (measurable_uncurry_schrodingerSemigroup' hV (hV.measurable_totalPotential.pow_const a)).mul
      (measurable_fst.pow_const (a - 1))
  have hm_int : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ t in Set.Ioi (0 : ℝ),
        schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1)) :=
    (hm_prod.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Set.Ioi 0))).measurable
  have hfun : adjointRieszPotential Vᵢ a (fun _ ↦ 1) = fun x ↦
      (Real.Gamma a)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1) := by
    ext x; exact adjointRieszPotential_one_eq Vᵢ a x
  rw [hfun]
  exact measurable_const.mul hm_int

private lemma card_erase_ge_sub_one {α : Type*} [DecidableEq α] (S : Finset α) (i : α) :
    (S.card : ℝ) - 1 ≤ ((S.erase i).card : ℝ) := by
  by_cases hi : i ∈ S
  · have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi, Nat.cast_sub hpos, Nat.cast_one]
  · rw [Finset.erase_eq_of_notMem hi]; linarith

private lemma compl_le_exp_of_subset {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α t r c : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hcard : r ≤ ((S.erase i).card : ℝ))
    (hfac : ∀ j ∈ S.erase i, schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x ≤ Real.exp (-c)) :
    schrodingerSemigroupCompl Vᵢ i t x ≤ Real.exp (-(r * c)) := by
  rw [schrodingerSemigroupCompl_def]
  have hsub : S.erase i ⊆ Finset.univ.erase i :=
    Finset.erase_subset_erase i (Finset.subset_univ S)
  have hprod_le :
      ∏ j ∈ Finset.univ.erase i, schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x ≤
        ∏ j ∈ S.erase i, schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x := by
    rw [← Finset.prod_sdiff hsub]
    refine mul_le_of_le_one_left
      (Finset.prod_nonneg fun j _ ↦
        schrodingerSemigroup1D_nonneg Vᵢ j t (fun _ ↦ zero_le_one) x)
      (Finset.prod_le_one₀
        (fun j _ ↦ schrodingerSemigroup1D_nonneg Vᵢ j t (fun _ ↦ zero_le_one) x)
        (fun j _ ↦ schrodingerSemigroup1D_one_le_one hV hm j ht x))
  calc ∏ j ∈ Finset.univ.erase i, schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x
      ≤ ∏ j ∈ S.erase i, schrodingerSemigroup1D Vᵢ j t (fun _ ↦ 1) x := hprod_le
    _ ≤ ∏ _j ∈ S.erase i, Real.exp (-c) :=
        Finset.prod_le_prod₀
          (fun j _ ↦ schrodingerSemigroup1D_nonneg Vᵢ j t (fun _ ↦ zero_le_one) x) hfac
    _ = Real.exp (((S.erase i).card : ℝ) * (-c)) := by
        rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (-(r * c)) := Real.exp_le_exp.mpr (by nlinarith)

private lemma sum_compl_rpow_le_of_le {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {t a u : ℝ} (ha0 : 0 < a) (x : EuclideanSpace ℝ (Fin d))
    (hcompl : ∀ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x ≤ Real.exp (-u)) :
    (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a ≤
      (d : ℝ) ^ a * Real.exp (-(a * u)) := by
  have h1 : ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x ≤ (d : ℝ) * Real.exp (-u) := by
    calc ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x
        ≤ ∑ _i : Fin d, Real.exp (-u) := Finset.sum_le_sum fun i _ ↦ hcompl i
      _ = (d : ℝ) * Real.exp (-u) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a
      ≤ ((d : ℝ) * Real.exp (-u)) ^ a :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun i _ ↦ schrodingerSemigroupCompl_nonneg Vᵢ i t x) h1 ha0.le
    _ = (d : ℝ) ^ a * Real.exp (-(a * u)) := by
        rw [Real.mul_rpow (Nat.cast_nonneg d) (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; ring

private lemma lower_term_B_integral_le {d : ℕ} (hd2 : 2 ≤ d)
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a c₂ : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 < m) (hα0 : 0 < α)
    (ha0 : 0 < a) (hc₂ : 0 < c₂)
    (hsmall : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 ≤ t → t ≤ 2 →
      schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤ Real.exp (-c₂ * t * Vᵢ i x) ∧
      (|x i| ≤ 4 → schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x ≤
        Real.exp (-c₂ * (t ^ (α / 2 + 1) + t * Vᵢ i x))))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioc 0 2) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 2,
        t ^ (a * α / 2) * (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a * t ^ (a - 1) ≤
          g t) ∧
      ∫ t in Set.Ioc (0 : ℝ) 2, g t ≤
        max ((2 : ℝ) ^ a * ((2 : ℝ) ^ (a * α / 2 + a) / (a * α / 2 + a)))
          (max (2 ^ (a * α / 2) * 3 ^ a * (Real.Gamma a / (a * 4 ^ α * m * c₂ / 2) ^ a))
            (3 ^ a * (Real.Gamma a / ((α / 2 + 1) * (a * c₂ / 2) ^ a)))) := by
  classical
  rcases eq_or_lt_of_le hd2 with rfl | hd3_lt
  · obtain ⟨hint_r, hint_val⟩ := integrableOn_rpow_Ioc_two hα0 ha0
    let g : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ a * t ^ (a * α / 2 + a - 1)
    refine ⟨g, hint_r.const_mul _, fun t ht ↦ ?_, ?_⟩
    · have hsum_le : ∑ i : Fin 2, schrodingerSemigroupCompl Vᵢ i t x ≤ 2 := by
        calc ∑ i : Fin 2, schrodingerSemigroupCompl Vᵢ i t x
            ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
              schrodingerSemigroupCompl_le_one hV hm.le i ht.1.le x
          _ = 2 := by simp
      have hrpow_le : (∑ i : Fin 2, schrodingerSemigroupCompl Vᵢ i t x) ^ a ≤ (2 : ℝ) ^ a :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun i _ ↦ schrodingerSemigroupCompl_nonneg Vᵢ i t x) hsum_le ha0.le
      have ht_eq : t ^ (a * α / 2) * t ^ (a - 1) = t ^ (a * α / 2 + a - 1) := by
        rw [← Real.rpow_add ht.1]; congr 1; ring
      calc t ^ (a * α / 2) * (∑ i : Fin 2, schrodingerSemigroupCompl Vᵢ i t x) ^ a * t ^ (a - 1)
          = (∑ i : Fin 2, schrodingerSemigroupCompl Vᵢ i t x) ^ a *
              (t ^ (a * α / 2) * t ^ (a - 1)) := by ring
        _ = (∑ i : Fin 2, schrodingerSemigroupCompl Vᵢ i t x) ^ a *
              t ^ (a * α / 2 + a - 1) := by rw [ht_eq]
        _ ≤ g t := mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg ht.1.le _)
    · rw [integral_const_mul, hint_val]
      exact le_max_left _ _
  have hd3 : 3 ≤ d := hd3_lt
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hd_div3 : (d : ℝ) / ((d : ℝ) - 2) ≤ 3 := by rw [div_le_iff₀ hd2_pos]; linarith
  let S_big : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ 4 < |x j|
  let S_small : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ |x j| ≤ 4
  let k : ℕ := S_big.card
  have hcard_sum : S_big.card + S_small.card = d := by
    have hdisj : Disjoint S_big S_small :=
      Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ not_lt.mpr h2 h1
    have hunion : S_big ∪ S_small = Finset.univ := by
      ext j; simp [S_big, S_small, lt_or_ge]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rcases le_or_gt d (2 * k) with hbig | hsmall_k
  · let K_big : ℝ := a * 4 ^ α * m * c₂ / 2
    have hK_pos : 0 < K_big := by positivity
    let A_big : ℝ := ((d : ℝ) - 2) * K_big
    have hA_pos : 0 < A_big := mul_pos hd2_pos hK_pos
    let g : ℝ → ℝ := fun t ↦
      (d : ℝ) ^ a * 2 ^ (a * α / 2) * (Real.exp (-A_big * t ^ (1 : ℝ)) * t ^ (a - 1))
    refine ⟨g, ((integrableOn_exp_neg_mul_rpow_mul_rpow hA_pos one_pos (by linarith)).mono_set
      Set.Ioc_subset_Ioi_self).const_mul _, fun t ht ↦ ?_, ?_⟩
    · have ht0 : 0 ≤ t := ht.1.le
      have hsum_le : (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a ≤
          (d : ℝ) ^ a * Real.exp (-A_big * t ^ (1 : ℝ)) := by
        have h := sum_compl_rpow_le_of_le (u := (((d : ℝ) - 2) / 2) * ((4 ^ α * m * c₂) * t))
          ha0 x fun i ↦ compl_le_exp_of_subset hV hm.le ht0 (by positivity) S_big x i
            (by have hdk : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hbig
                linarith [card_erase_ge_sub_one S_big i])
            fun j hj ↦ by
              have hj_gt : 4 < |x j| := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
              have h4_le : m * (4 : ℝ) ^ α ≤ Vᵢ j x :=
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by norm_num) hj_gt.le hα0.le) hm.le).trans
                  (hV.lower_bound j x)
              refine ((hsmall j x ht0 ht.2).1).trans (Real.exp_le_exp.mpr ?_)
              have hct_nn : 0 ≤ c₂ * t := mul_nonneg hc₂.le ht0
              nlinarith
        refine h.trans_eq ?_
        rw [Real.rpow_one]; congr 2; simp only [A_big, K_big]; ring
      have ht_pow : t ^ (a * α / 2) ≤ (2 : ℝ) ^ (a * α / 2) :=
        Real.rpow_le_rpow ht0 ht.2 (by positivity)
      calc t ^ (a * α / 2) * (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a * t ^ (a - 1)
          ≤ (2 : ℝ) ^ (a * α / 2) * ((d : ℝ) ^ a * Real.exp (-A_big * t ^ (1 : ℝ))) *
              t ^ (a - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul ht_pow hsum_le
              (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
                schrodingerSemigroupCompl_nonneg Vᵢ i t x) a) (by positivity))
              (Real.rpow_nonneg ht0 _)
        _ = g t := by simp only [g]; ring
    · rw [integral_const_mul]
      have hgam := setIntegral_exp_neg_mul_rpow_mul_rpow_le (S := Set.Ioc 0 2)
        Set.Ioc_subset_Ioi_self hA_pos one_pos (by linarith : -1 < a - 1)
      simp only [sub_add_cancel, div_one, one_mul] at hgam
      calc (d : ℝ) ^ a * 2 ^ (a * α / 2) *
            ∫ t in Set.Ioc (0 : ℝ) 2, Real.exp (-A_big * t ^ (1 : ℝ)) * t ^ (a - 1)
          ≤ (d : ℝ) ^ a * 2 ^ (a * α / 2) * (Real.Gamma a / A_big ^ a) :=
            mul_le_mul_of_nonneg_left hgam (by positivity)
        _ = 2 ^ (a * α / 2) * ((d : ℝ) / ((d : ℝ) - 2)) ^ a * (Real.Gamma a / K_big ^ a) := by
            simp only [A_big]
            rw [Real.mul_rpow hd2_pos.le hK_pos.le, Real.div_rpow hd_pos.le hd2_pos.le]
            ring
        _ ≤ 2 ^ (a * α / 2) * 3 ^ a * (Real.Gamma a / K_big ^ a) := by
            have h3 : ((d : ℝ) / ((d : ℝ) - 2)) ^ a ≤ 3 ^ a :=
              Real.rpow_le_rpow (div_nonneg hd_pos.le hd2_pos.le) hd_div3 ha0.le
            have hG_nn : 0 ≤ Real.Gamma a / K_big ^ a :=
              div_nonneg (Real.Gamma_pos_of_pos ha0).le (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hG_nn
        _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  · let K_sm : ℝ := a * c₂ / 2
    have hK_pos : 0 < K_sm := by positivity
    let A_sm : ℝ := ((d : ℝ) - 2) * K_sm
    have hA_pos : 0 < A_sm := mul_pos hd2_pos hK_pos
    let β : ℝ := α / 2 + 1
    let γ : ℝ := a * α / 2 + a - 1
    have hβ_pos : 0 < β := by positivity
    have hγ_gt : -1 < γ := by simp only [γ]; linarith [mul_pos ha0 hα0]
    let g : ℝ → ℝ := fun t ↦ (d : ℝ) ^ a * (Real.exp (-A_sm * t ^ β) * t ^ γ)
    refine ⟨g, ((integrableOn_exp_neg_mul_rpow_mul_rpow hA_pos hβ_pos hγ_gt).mono_set
      Set.Ioc_subset_Ioi_self).const_mul _, fun t ht ↦ ?_, ?_⟩
    · have ht0 : 0 ≤ t := ht.1.le
      have hsum_le : (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a ≤
          (d : ℝ) ^ a * Real.exp (-A_sm * t ^ β) := by
        have h := sum_compl_rpow_le_of_le (u := (((d : ℝ) - 2) / 2) * (c₂ * t ^ β))
          ha0 x fun i ↦ compl_le_exp_of_subset hV hm.le ht0
            (mul_nonneg hc₂.le (Real.rpow_nonneg ht0 β)) S_small x i
            (by have hdk : 2 * (k : ℝ) < (d : ℝ) := by exact_mod_cast hsmall_k
                have hsum_r : (k : ℝ) + (S_small.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard_sum
                linarith [card_erase_ge_sub_one S_small i])
            fun j hj ↦ by
              have hj_le : |x j| ≤ 4 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
              refine ((hsmall j x ht0 ht.2).2 hj_le).trans (Real.exp_le_exp.mpr ?_)
              have htV_nn : 0 ≤ t * Vᵢ j x := mul_nonneg ht0 (hV.nonneg hm.le j x)
              nlinarith
        refine h.trans_eq ?_
        congr 2; simp only [A_sm, K_sm]; ring
      have ht_comb : t ^ (a * α / 2) * t ^ (a - 1) = t ^ γ := by
        rw [← Real.rpow_add ht.1]; congr 1; simp only [γ]; ring
      calc t ^ (a * α / 2) * (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a * t ^ (a - 1)
          = (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a *
              (t ^ (a * α / 2) * t ^ (a - 1)) := by ring
        _ = (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a * t ^ γ := by rw [ht_comb]
        _ ≤ ((d : ℝ) ^ a * Real.exp (-A_sm * t ^ β)) * t ^ γ :=
            mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg ht0 γ)
        _ = g t := by simp only [g]; ring
    · rw [integral_const_mul]
      have hgam := setIntegral_exp_neg_mul_rpow_mul_rpow_le (S := Set.Ioc 0 2)
        Set.Ioc_subset_Ioi_self hA_pos hβ_pos hγ_gt
      have hratio : (γ + 1) / β = a := by
        simp only [γ, β]; field_simp [hβ_pos.ne']; ring
      rw [hratio] at hgam
      calc (d : ℝ) ^ a * ∫ t in Set.Ioc (0 : ℝ) 2, Real.exp (-A_sm * t ^ β) * t ^ γ
          ≤ (d : ℝ) ^ a * (Real.Gamma a / (β * A_sm ^ a)) :=
            mul_le_mul_of_nonneg_left hgam (by positivity)
        _ = ((d : ℝ) / ((d : ℝ) - 2)) ^ a * (Real.Gamma a / (β * K_sm ^ a)) := by
            simp only [A_sm]
            rw [Real.mul_rpow hd2_pos.le hK_pos.le, Real.div_rpow hd_pos.le hd2_pos.le]
            field_simp [hβ_pos.ne', (Real.rpow_pos_of_pos hd2_pos a).ne',
              (Real.rpow_pos_of_pos hK_pos a).ne']
        _ ≤ 3 ^ a * (Real.Gamma a / (β * K_sm ^ a)) := by
            have h3 : ((d : ℝ) / ((d : ℝ) - 2)) ^ a ≤ 3 ^ a :=
              Real.rpow_le_rpow (div_nonneg hd_pos.le hd2_pos.le) hd_div3 ha0.le
            have hG_nn : 0 ≤ Real.Gamma a / (β * K_sm ^ a) :=
              div_nonneg (Real.Gamma_pos_of_pos ha0).le (by positivity)
            exact mul_le_mul_of_nonneg_right h3 hG_nn
        _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)

private lemma adjointRieszPotential_one_le_of_bounds {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (ha0 : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) {g_low g_up : ℝ → ℝ} {C_low C_up : ℝ}
    (hg_low : IntegrableOn g_low (Set.Ioc 0 2))
    (hpw_low : ∀ t ∈ Set.Ioc (0 : ℝ) 2,
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1) ≤ g_low t)
    (hbd_low : ∫ t in Set.Ioc (0 : ℝ) 2, g_low t ≤ C_low)
    (hg_up : IntegrableOn g_up (Set.Ioi 2))
    (hpw_up : ∀ t ∈ Set.Ioi (2 : ℝ),
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1) ≤ g_up t)
    (hbd_up : ∫ t in Set.Ioi (2 : ℝ), g_up t ≤ C_up) :
    IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1))
      (Set.Ioi 0) ∧
    adjointRieszPotential Vᵢ a (fun _ ↦ 1) x ≤ (Real.Gamma a)⁻¹ * (C_low + C_up) := by
  have hmeas_t : Measurable (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1)) :=
    ((measurable_uncurry_schrodingerSemigroup' hV (hV.measurable_totalPotential.pow_const a)).comp
      (measurable_id.prodMk measurable_const)).mul (measurable_id.pow_const (a - 1))
  have hfn_nn : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1) :=
    fun t ht ↦ mul_nonneg
      (schrodingerSemigroup_nonneg Vᵢ t
        (fun y ↦ Real.rpow_nonneg (hV.totalPotential_nonneg hm y) a) x)
      (Real.rpow_nonneg (mem_Ioi.mp ht).le (a - 1))
  have hint_low : IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1))
      (Set.Ioc 0 2) :=
    hg_low.mono' hmeas_t.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (hfn_nn t (Set.Ioc_subset_Ioi_self ht))]; exact hpw_low t ht)
  have hint_up : IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1))
      (Set.Ioi 2) :=
    hg_up.mono' hmeas_t.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hfn_nn t (Set.Ioi_subset_Ioi (by norm_num) ht))]; exact hpw_up t ht)
  have hbound_low := (setIntegral_mono_on hint_low hg_low measurableSet_Ioc hpw_low).trans hbd_low
  have hbound_up := (setIntegral_mono_on hint_up hg_up measurableSet_Ioi hpw_up).trans hbd_up
  have hint_all : IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1)) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]; exact hint_low.union hint_up
  refine ⟨hint_all, ?_⟩
  rw [adjointRieszPotential_one_eq, ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_low hint_up]
  exact mul_le_mul_of_nonneg_left (add_le_add hbound_low hbound_up)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha0).le)

private lemma adjointRieszPotential_one_pointwise_le_dim1 {m M α a : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C₁ > 0, ∀ {Vᵢ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ},
      IsCoordPotential Vᵢ m M α → ∀ (x : EuclideanSpace ℝ (Fin 1)),
        IntegrableOn (fun t : ℝ ↦
          schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1))
          (Set.Ioi 0) ∧
        adjointRieszPotential Vᵢ a (fun _ ↦ 1) x ≤ C₁ := by
  obtain ⟨C₀, hC₀_pos, δ', hδ'_pos, hlarge⟩ :=
    oneDimSemigroup_decay_large_t (m := m) (M := M) hm hα0 hα2
  obtain ⟨B₂, hB₂_pos, h1D_tail⟩ := schrodingerSemigroup1D_Vᵢ_rpow_tail_le (m := m) (M := M)
    hm hα0 hα2 ha0 (N := (2 : ℝ)) (by norm_num)
  obtain ⟨K₁, hK₁_pos, hetLV⟩ := schrodingerSemigroup1D_Vᵢ_rpow_le (m := m) (M := M) hm hα0 ha0
  obtain ⟨c₂, hc₂_pos, hsmall2⟩ := oneDimSemigroup_decay_small_t (m := m) (M := M) hm hα0 hα2
    (N := (2 : ℝ)) (by norm_num)
  let C_low1 : ℝ := K₁ * ((2 : ℝ) ^ (a * α / 2 + a) / (a * α / 2 + a) + Real.Gamma a / c₂ ^ a)
  let C_up1 : ℝ := C₀ * B₂ * (2 : ℝ) ^ (a - 1) / δ'
  let C₁ : ℝ := (Real.Gamma a)⁻¹ * (C_low1 + C_up1)
  have hC₁_pos : 0 < C₁ := by
    have hGamma_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
    have hden : 0 < a * α / 2 + a := by linarith [mul_pos ha0 hα0]
    positivity
  refine ⟨C₁, hC₁_pos, fun {Vᵢ} hV x ↦ ?_⟩
  have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M_of_fin hV hm.le 0
  have hsem_eq (t : ℝ) :
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x =
        schrodingerSemigroup1D Vᵢ 0 t (fun y ↦ Vᵢ 0 y ^ a) x := by
    have htot : (fun y : EuclideanSpace ℝ (Fin 1) ↦ totalPotential Vᵢ y ^ a) =
        fun y ↦ coordPotentialVal Vᵢ 0 (y 0) ^ a := by
      ext y; simp [totalPotential_apply, hV.eq_coordPotentialVal 0 y]
    have hV0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ coordPotentialVal Vᵢ 0 (y 0) ^ a) =
        fun y ↦ Vᵢ 0 y ^ a := funext fun y ↦ by rw [← hV.eq_coordPotentialVal 0 y]
    have hcompl1 : schrodingerSemigroupCompl Vᵢ 0 t x = 1 := by
      have he : Finset.univ.erase (0 : Fin 1) = ∅ := by ext j; simp [Fin.eq_zero j]
      rw [schrodingerSemigroupCompl_def, he, Finset.prod_empty]
    rw [htot, schrodingerSemigroup_coordFn_eq_mul hV hm.le hM_nn hα0 0 t
      (fun r ↦ coordPotentialVal Vᵢ 0 r ^ a) x, hV0, hcompl1, one_mul]
  let M_up : ℝ := C₀ * Real.exp (2 * δ') * B₂ * (2 : ℝ) ^ (a - 1)
  let v0 : ℝ := Vᵢ 0 x
  have hv0_nn : 0 ≤ v0 := hV.nonneg hm.le 0 x
  obtain ⟨hg1_int, hg1_eq⟩ := integrableOn_rpow_Ioc_two hα0 ha0
  obtain ⟨hg2_int, hg2_bound⟩ := gA_integrableOn_and_integral_le hv0_nn hc₂_pos ha0
  let g1 : ℝ → ℝ := fun t ↦ t ^ (a * α / 2 + a - 1)
  let g2 : ℝ → ℝ := fun t ↦ v0 ^ a * Real.exp (-(c₂ * v0) * t ^ (1 : ℝ)) * t ^ (a - 1)
  have hg_low1 : IntegrableOn (fun t ↦ K₁ * (g1 t + g2 t)) (Set.Ioc 0 2) :=
    (hg1_int.add hg2_int).const_mul K₁
  have hg_up1 : IntegrableOn (fun t ↦ M_up * Real.exp (-δ' * t)) (Set.Ioi 2) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ'_pos) 2).const_mul M_up
  refine adjointRieszPotential_one_le_of_bounds hV hm.le ha0 x
    hg_low1 (fun t ht ↦ ?_) ?_ hg_up1 (fun t ht ↦ ?_) ?_
  · rw [hsem_eq t]
    have hstep := (hetLV hV 0 x ht.1.le).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsmall2 hV 0 x ht.1.le ht.2).1
        (Real.rpow_nonneg hv0_nn a))) hK₁_pos.le)
    have ht_comb : t ^ (a * α / 2) * t ^ (a - 1) = t ^ (a * α / 2 + a - 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    have hexp_eq : Real.exp (-c₂ * t * v0) = Real.exp (-(c₂ * v0) * t ^ (1 : ℝ)) := by
      rw [Real.rpow_one]; congr 1; ring
    calc schrodingerSemigroup1D Vᵢ 0 t (fun y ↦ Vᵢ 0 y ^ a) x * t ^ (a - 1)
        ≤ K₁ * (t ^ (a * α / 2) + v0 ^ a * Real.exp (-c₂ * t * v0)) * t ^ (a - 1) :=
          mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg ht.1.le _)
      _ = K₁ * (g1 t + g2 t) := by rw [hexp_eq]; simp only [g1, g2, ← ht_comb]; ring
  · rw [integral_const_mul, integral_add hg1_int hg2_int, hg1_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hg2_bound) hK₁_pos.le
  · have ht2 : 2 ≤ t := (mem_Ioi.mp ht).le
    have hg_eq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ coordPotentialVal Vᵢ 0 (z 0) ^ a) =
        fun z ↦ Vᵢ 0 z ^ a := funext fun z ↦ by rw [← hV.eq_coordPotentialVal 0 z]
    have hshift := schrodingerSemigroup1D_add_coordFn_le hV hm.le hM_nn hα0 0
      (sub_nonneg.mpr ht2) (by norm_num : (0 : ℝ) ≤ 2)
      ((hV.measurable_coordPotentialVal 0).pow_const a)
      (fun r ↦ Real.rpow_nonneg (hV.coordPotentialVal_nonneg hm.le 0 r) a)
      (fun y ↦ by rw [hg_eq]; exact h1D_tail hV 0 y le_rfl)
      (fun y ↦ integrable_schrodingerSemigroup1D_coordPotentialVal_rpow hV hm.le hM_nn hα0 0
        (by norm_num : (0 : ℝ) ≤ 2) ha0.le y) x
    rw [sub_add_cancel, hg_eq] at hshift
    have h1D_le : schrodingerSemigroup1D Vᵢ 0 t (fun y ↦ Vᵢ 0 y ^ a) x ≤
        C₀ * Real.exp (2 * δ') * B₂ * Real.exp (-δ' * t) := by
      calc schrodingerSemigroup1D Vᵢ 0 t (fun y ↦ Vᵢ 0 y ^ a) x
          ≤ schrodingerSemigroup1D Vᵢ 0 (t - 2) (fun _ ↦ 1) x * B₂ := hshift
        _ ≤ (C₀ * Real.exp (-δ' * (t - 2))) * B₂ :=
            mul_le_mul_of_nonneg_right (hlarge hV 0 x (sub_nonneg.mpr ht2)) hB₂_pos.le
        _ = C₀ * Real.exp (2 * δ') * B₂ * Real.exp (-δ' * t) := by
            rw [show -δ' * (t - 2) = 2 * δ' + (-δ' * t) by ring, Real.exp_add]; ring
    rw [hsem_eq t]
    calc schrodingerSemigroup1D Vᵢ 0 t (fun y ↦ Vᵢ 0 y ^ a) x * t ^ (a - 1)
        ≤ (C₀ * Real.exp (2 * δ') * B₂ * Real.exp (-δ' * t)) * (2 : ℝ) ^ (a - 1) :=
          mul_le_mul h1D_le (Real.rpow_le_rpow_of_nonpos (by norm_num) ht2 (by linarith))
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = M_up * Real.exp (-δ' * t) := by simp only [M_up]; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hδ'_pos) 2, neg_div_neg_eq]
    refine le_of_eq ?_
    calc M_up * (Real.exp (-δ' * 2) / δ')
        = C_up1 * (Real.exp (2 * δ') * Real.exp (-δ' * 2)) := by simp only [M_up, C_up1]; ring
      _ = C_up1 := by
          rw [← Real.exp_add, show 2 * δ' + -δ' * 2 = 0 by ring, Real.exp_zero, mul_one]

/-- **Dimension-free pointwise bound on `L^{-a}(V^a)`** (`\label{thm2'}`):
for `0 < m`, `0 < α ≤ 2`, and `0 < a ≤ 1`, there exists `C > 0` depending only on `(m, M, α, a)`
(independent of dimension `d`) such that for every dimension `d`, every coordinate potential `Vᵢ`
satisfying `IsCoordPotential Vᵢ m M α`, and every `x ∈ ℝ^d`, the time integrand
`t ↦ e^{-tL}(V^a)(x) * t ^ (a - 1)` is integrable on `(0, ∞)` and `L^{-a}(V^a)(x) ≤ C`. -/
theorem adjointRieszPotential_one_pointwise_le {m M α a : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α → ∀ (x : EuclideanSpace ℝ (Fin d)),
        IntegrableOn (fun t : ℝ ↦
          schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1))
          (Set.Ioi 0) ∧
        adjointRieszPotential Vᵢ a (fun _ ↦ 1) x ≤ C := by
  obtain ⟨C_dim1, hC_dim1_pos, hdim1⟩ :=
    adjointRieszPotential_one_pointwise_le_dim1 (m := m) (M := M) hm hα0 hα2 ha0 ha1
  obtain ⟨δ, hδ_pos, htail⟩ := semigroup_one_decay_tail (m := m) (M := M) hm hα0 hα2
  obtain ⟨B₂, hB₂_pos, h1D_tail⟩ := schrodingerSemigroup1D_Vᵢ_rpow_tail_le (m := m) (M := M)
    hm hα0 hα2 ha0 (N := (2 : ℝ)) (by norm_num)
  obtain ⟨C₁, hC₁_pos, hetLV1⟩ := schrodingerSemigroup1D_Vᵢ_rpow_le (m := m) (M := M)
    hm hα0 one_pos
  obtain ⟨c₂, hc₂_pos, hsmall2⟩ := oneDimSemigroup_decay_small_t (m := m) (M := M) hm hα0 hα2
    (N := (2 : ℝ)) (by norm_num)
  let C_up : ℝ := 2 * B₂ * (2 : ℝ) ^ (a - 1) / δ
  let C_A : ℝ := Real.Gamma a / (a * c₂) ^ a
  let C_B : ℝ := max ((2 : ℝ) ^ a * ((2 : ℝ) ^ (a * α / 2 + a) / (a * α / 2 + a)))
    (max (2 ^ (a * α / 2) * 3 ^ a * (Real.Gamma a / (a * 4 ^ α * m * c₂ / 2) ^ a))
      (3 ^ a * (Real.Gamma a / ((α / 2 + 1) * (a * c₂ / 2) ^ a))))
  let C_low : ℝ := C₁ ^ a * (C_A + C_B)
  let C_ge2 : ℝ := (Real.Gamma a)⁻¹ * (C_low + C_up)
  let C : ℝ := max C_dim1 C_ge2
  have hGamma_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hC_pos : 0 < C := lt_of_lt_of_le hC_dim1_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {d} {Vᵢ} hV x ↦ ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hzero : (fun t : ℝ ↦
        schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1)) =
        fun _ ↦ 0 := by
      ext t; simp [schrodingerSemigroup_def, totalPotential_apply, Real.zero_rpow ha0.ne']
    have hadj0 : adjointRieszPotential Vᵢ a (fun _ ↦ 1) x = 0 := by
      simp [adjointRieszPotential_one_eq, schrodingerSemigroup_def, totalPotential_apply,
        Real.zero_rpow ha0.ne']
    rw [hzero, hadj0]
    exact ⟨integrableOn_zero, hC_pos.le⟩
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨hint1, hbd1⟩ := hdim1 hV x
    exact ⟨hint1, hbd1.trans (le_max_left _ _)⟩
  have hd2 : 2 ≤ d := by omega
  have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M_of_fin hV hm.le ⟨0, by omega⟩
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd2
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let r_up : ℝ := ((d : ℝ) - 1) * δ
  have hr_up_pos : 0 < r_up := mul_pos hd1_pos hδ_pos
  let V : ℝ := totalPotential Vᵢ x
  have hV_nn : 0 ≤ V := hV.totalPotential_nonneg hm.le x
  obtain ⟨gB, hgB_int, hgB_pw, hgB_bound⟩ := lower_term_B_integral_le hd2 hV hm hα0 ha0 hc₂_pos
    (fun i y {t} ht0 ht2 ↦ hsmall2 hV i y ht0 ht2) x
  let gA : ℝ → ℝ := fun t ↦ V ^ a * Real.exp (-(a * c₂ * V) * t ^ (1 : ℝ)) * t ^ (a - 1)
  obtain ⟨hgA_int, hgA_bound⟩ := gA_integrableOn_and_integral_le hV_nn (mul_pos ha0 hc₂_pos) ha0
  have hg_low : IntegrableOn (fun t ↦ C₁ ^ a * (gA t + gB t)) (Set.Ioc 0 2) :=
    (hgA_int.add hgB_int).const_mul (C₁ ^ a)
  have hg_up : IntegrableOn
      (fun t ↦ ((d : ℝ) * B₂ * (2 : ℝ) ^ (a - 1)) * Real.exp (-r_up * t)) (Set.Ioi 2) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr_up_pos) 2).const_mul _
  suffices h : IntegrableOn (fun t : ℝ ↦
        schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1))
        (Set.Ioi 0) ∧
      adjointRieszPotential Vᵢ a (fun _ ↦ 1) x ≤ C_ge2 from
    ⟨h.1, h.2.trans (le_max_right _ _)⟩
  refine adjointRieszPotential_one_le_of_bounds hV hm.le ha0 x
    hg_low (fun t ht ↦ ?_) ?_ hg_up (fun t ht ↦ ?_) ?_
  · have hV1 : schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x ≤
        C₁ * (V * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x +
          t ^ (α / 2) * ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) := by
      rw [schrodingerSemigroup_totalPotential_eq_sum hV hm.le hM_nn hα0 ht.1.le x]
      have hstep1 : ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x *
            schrodingerSemigroup1D Vᵢ i t (Vᵢ i) x ≤
          ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x *
            (C₁ * (t ^ (α / 2) + Vᵢ i x * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
          (schrodingerSemigroupCompl_nonneg Vᵢ i t x)
        simpa only [Real.rpow_one, one_mul] using hetLV1 hV i x ht.1.le
      refine hstep1.trans_eq ?_
      have hterm (i : Fin d) :
          schrodingerSemigroupCompl Vᵢ i t x *
            (C₁ * (t ^ (α / 2) + Vᵢ i x * schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x)) =
          C₁ * (Vᵢ i x * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x +
            t ^ (α / 2) * schrodingerSemigroupCompl Vᵢ i t x) := by
        rw [← schrodingerSemigroupCompl_mul_eq hV hm.le hM_nn hα0 i t x]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← totalPotential_apply Vᵢ x]
    have hA_term : schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x ^ a ≤
        Real.exp (-(a * c₂ * V) * t ^ (1 : ℝ)) := by
      have hprod : schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x ≤ Real.exp (-(c₂ * V * t)) := by
        rw [schrodingerSemigroup_one_eq_prod hV hm.le hM_nn hα0 t x]
        calc ∏ i : Fin d, schrodingerSemigroup1D Vᵢ i t (fun _ ↦ 1) x
            ≤ ∏ i : Fin d, Real.exp (-c₂ * t * Vᵢ i x) :=
              Finset.prod_le_prod₀
                (fun i _ ↦ schrodingerSemigroup1D_nonneg Vᵢ i t (fun _ ↦ zero_le_one) x)
                (fun i _ ↦ (hsmall2 hV i x ht.1.le ht.2).1)
          _ = Real.exp (∑ i : Fin d, (-c₂ * t * Vᵢ i x)) := (Real.exp_sum _ _).symm
          _ = Real.exp (-(c₂ * V * t)) := by
              congr 1; rw [← Finset.mul_sum]; simp only [V, totalPotential_apply]; ring
      calc schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x ^ a
          ≤ Real.exp (-(c₂ * V * t)) ^ a :=
            Real.rpow_le_rpow (schrodingerSemigroup_nonneg Vᵢ t (fun _ ↦ zero_le_one) x)
              hprod ha0.le
        _ = Real.exp (-(a * c₂ * V) * t ^ (1 : ℝ)) := by
            rw [← Real.exp_mul, Real.rpow_one]; congr 1; ring
    have hsemi_le : schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x ≤
        C₁ ^ a * (V ^ a * Real.exp (-(a * c₂ * V) * t ^ (1 : ℝ)) +
          t ^ (a * α / 2) * (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a) := by
      have hterm1_nn : 0 ≤ V * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x :=
        mul_nonneg hV_nn (schrodingerSemigroup_nonneg Vᵢ t (fun _ ↦ zero_le_one) x)
      have hterm2_nn : 0 ≤ t ^ (α / 2) * ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Finset.sum_nonneg fun i _ ↦ schrodingerSemigroupCompl_nonneg Vᵢ i t x)
      calc schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x
          ≤ schrodingerSemigroup Vᵢ t (totalPotential Vᵢ) x ^ a :=
            schrodingerSemigroup_rpow_totalPotential_le hV hm.le hM_nn hα0 ht.1.le ha0 ha1 x
        _ ≤ (C₁ * (V * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x +
              t ^ (α / 2) * ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x)) ^ a :=
            Real.rpow_le_rpow
              (schrodingerSemigroup_nonneg Vᵢ t (hV.totalPotential_nonneg hm.le) x) hV1 ha0.le
        _ = C₁ ^ a * (V * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x +
              t ^ (α / 2) * ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a :=
            Real.mul_rpow hC₁_pos.le (add_nonneg hterm1_nn hterm2_nn)
        _ ≤ C₁ ^ a * ((V * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x) ^ a +
              (t ^ (α / 2) * ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_add_le_add_rpow hterm1_nn hterm2_nn ha0.le ha1)
              (Real.rpow_nonneg hC₁_pos.le a)
        _ = C₁ ^ a * (V ^ a * schrodingerSemigroup Vᵢ t (fun _ ↦ 1) x ^ a +
              t ^ (a * α / 2) * (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a) := by
            rw [Real.mul_rpow hV_nn (schrodingerSemigroup_nonneg Vᵢ t (fun _ ↦ zero_le_one) x),
              Real.mul_rpow (Real.rpow_nonneg ht.1.le _)
                (Finset.sum_nonneg fun i _ ↦ schrodingerSemigroupCompl_nonneg Vᵢ i t x),
              ← Real.rpow_mul ht.1.le, show α / 2 * a = a * α / 2 by ring]
        _ ≤ C₁ ^ a * (V ^ a * Real.exp (-(a * c₂ * V) * t ^ (1 : ℝ)) +
              t ^ (a * α / 2) * (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hA_term (Real.rpow_nonneg hV_nn a)) le_rfl)
              (Real.rpow_nonneg hC₁_pos.le a)
    calc schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1)
        ≤ C₁ ^ a * (V ^ a * Real.exp (-(a * c₂ * V) * t ^ (1 : ℝ)) +
            t ^ (a * α / 2) * (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a) *
            t ^ (a - 1) := mul_le_mul_of_nonneg_right hsemi_le (Real.rpow_nonneg ht.1.le _)
      _ = C₁ ^ a * (gA t + t ^ (a * α / 2) *
            (∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x) ^ a * t ^ (a - 1)) := by
          simp only [gA]; ring
      _ ≤ C₁ ^ a * (gA t + gB t) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hgB_pw t ht))
            (Real.rpow_nonneg hC₁_pos.le a)
  · rw [integral_const_mul, integral_add hgA_int hgB_int]
    exact mul_le_mul_of_nonneg_left (add_le_add hgA_bound hgB_bound)
      (Real.rpow_nonneg hC₁_pos.le a)
  · have ht2 : 2 ≤ t := (mem_Ioi.mp ht).le
    have ht0 : 0 ≤ t := by linarith
    have hint_Va := integrable_schrodingerSemigroup_rpow_totalPotential hV hm.le hM_nn hα0 ht0
      ha0.le x
    have hint_Vi (i : Fin d) := integrable_schrodingerSemigroup_Vᵢ_rpow hV hm.le hM_nn hα0 i ht0
      ha0.le x
    have heq_sum : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
        ∑ i : Fin d, Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦
          x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) ^ a) =
        fun ω ↦ ∑ i : Fin d, Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
        Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦
          x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) ^ a := by
      ext ω; rw [Finset.mul_sum]
    have hint_sum : Integrable (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun j : Fin d ↦ x j + piGluedWienerProcess (Fin d) j s.toNNReal ω))) *
        ∑ i : Fin d, Vᵢ i (WithLp.toLp 2 fun j : Fin d ↦
          x j + piGluedWienerProcess (Fin d) j t.toNNReal ω) ^ a)
        (piGluedWienerMeasure (Fin d)) := by
      rw [heq_sum]; exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_Vi i
    have hsem_le : schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x ≤
        (d : ℝ) * (Real.exp (-r_up * t) * B₂) := by
      have h1 : schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x ≤
          schrodingerSemigroup Vᵢ t (fun y ↦ ∑ i : Fin d, Vᵢ i y ^ a) x :=
        schrodingerSemigroup_mono t
          (fun y ↦ sum_rpow_le_rpow_sum (fun i ↦ hV.nonneg hm.le i y) ha0 ha1) x hint_Va hint_sum
      have h2 : schrodingerSemigroup Vᵢ t (fun y ↦ ∑ i : Fin d, Vᵢ i y ^ a) x =
          ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x *
            schrodingerSemigroup1D Vᵢ i t (fun y ↦ Vᵢ i y ^ a) x := by
        rw [schrodingerSemigroup_def, heq_sum,
          MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_Vi i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hVi_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ Vᵢ i y ^ a) =
            fun y ↦ coordPotentialVal Vᵢ i (y i) ^ a :=
          funext fun y ↦ by rw [hV.eq_coordPotentialVal i y]
        rw [← schrodingerSemigroup_def Vᵢ t (fun y ↦ Vᵢ i y ^ a) x, hVi_eq,
          schrodingerSemigroup_coordFn_eq_mul hV hm.le hM_nn hα0 i t
            (fun r ↦ coordPotentialVal Vᵢ i r ^ a) x, ← hVi_eq]
      calc schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x
          ≤ ∑ i : Fin d, schrodingerSemigroupCompl Vᵢ i t x *
              schrodingerSemigroup1D Vᵢ i t (fun y ↦ Vᵢ i y ^ a) x := h1.trans_eq h2
        _ ≤ ∑ _i : Fin d, Real.exp (-r_up * t) * B₂ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (h1D_tail hV i x ht2)
              (schrodingerSemigroup1D_nonneg Vᵢ i t
                (fun y ↦ Real.rpow_nonneg (hV.nonneg hm.le i y) a) x) (Real.exp_pos _).le
            exact ((htail hV x).2.1 i ht2).trans_eq (by congr 1; simp only [r_up]; ring)
        _ = (d : ℝ) * (Real.exp (-r_up * t) * B₂) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1)
        ≤ ((d : ℝ) * (Real.exp (-r_up * t) * B₂)) * (2 : ℝ) ^ (a - 1) :=
          mul_le_mul hsem_le (Real.rpow_le_rpow_of_nonpos (by norm_num) ht2 (by linarith))
            (Real.rpow_nonneg ht0 _) (by positivity)
      _ = ((d : ℝ) * B₂ * (2 : ℝ) ^ (a - 1)) * Real.exp (-r_up * t) := by ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr_up_pos) 2, neg_div_neg_eq]
    have hexp1 : Real.exp (-r_up * 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hd_ratio : (d : ℝ) / ((d : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hd1_pos]; linarith
    calc ((d : ℝ) * B₂ * (2 : ℝ) ^ (a - 1)) * (Real.exp (-r_up * 2) / r_up)
        ≤ ((d : ℝ) * B₂ * (2 : ℝ) ^ (a - 1)) * (1 / r_up) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp1 hr_up_pos.le) (by positivity)
      _ = ((d : ℝ) / ((d : ℝ) - 1)) * (B₂ * (2 : ℝ) ^ (a - 1) / δ) := by
          simp only [r_up]; field_simp [hd1_pos.ne', hδ_pos.ne']
      _ ≤ (2 : ℝ) * (B₂ * (2 : ℝ) ^ (a - 1) / δ) :=
          mul_le_mul_of_nonneg_right hd_ratio (by positivity)
      _ = C_up := by simp only [C_up]; ring

/-- **Time integrability of `t ↦ e^{-tL}(V^a)(x) * t ^ (a - 1)` on `(0, ∞)`** for every
dimension `d`, `0 < m`, `0 < α ≤ 2`, and `0 < a ≤ 1`. -/
theorem integrableOn_schrodingerSemigroup_totalPotential_rpow {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 < m) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1))
      (Set.Ioi 0) := by
  obtain ⟨_, _, h⟩ := adjointRieszPotential_one_pointwise_le (m := m) (M := M) hm hα0 hα2 ha0 ha1
  exact (h hV x).1

/-- **Dimension-free $L^\infty$ norm bound on `L^{-a}(V^a)`** (`\label{thm2'}`):
for `0 < m`, `0 < α ≤ 2`, and `0 < a ≤ 1`, there exists `C > 0` depending only on `(m, M, α, a)`
(independent of dimension `d`) such that `L^{-a}(V^a) ∈ L^\infty(ℝ^d)` and
`‖L^{-a}(V^a)‖_{L^\infty} ≤ C`. -/
theorem adjointRieszPotential_one_norm_le {m M α a : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α →
      MemLp (adjointRieszPotential Vᵢ a (fun _ ↦ 1)) ⊤ volume ∧
        eLpNorm (adjointRieszPotential Vᵢ a (fun _ ↦ 1)) ⊤ volume ≤ ENNReal.ofReal C ∧
        (eLpNorm (adjointRieszPotential Vᵢ a (fun _ ↦ 1)) ⊤ volume).toReal ≤ C := by
  obtain ⟨C, hC_pos, hpt⟩ := adjointRieszPotential_one_pointwise_le (m := m) (M := M)
    hm hα0 hα2 ha0 ha1
  refine ⟨C, hC_pos, fun {d} {Vᵢ} hV ↦ ?_⟩
  have haesm : AEStronglyMeasurable (adjointRieszPotential Vᵢ a (fun _ ↦ 1)) volume :=
    (measurable_adjointRieszPotential_one hV a).aestronglyMeasurable
  have hel : eLpNorm (adjointRieszPotential Vᵢ a (fun _ ↦ 1)) ⊤ volume ≤ ENNReal.ofReal C := by
    have hbd := eLpNorm_le_of_ae_bound (p := ⊤) haesm (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (adjointRieszPotential_one_nonneg hV hm.le ha0 x)]
      exact (hpt hV x).2)
    simpa using hbd
  refine ⟨memLp_iff.mpr (hel.trans_lt ENNReal.ofReal_lt_top), hel, ?_⟩
  simpa [ENNReal.toReal_ofReal hC_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hel

end MainAdjointEstimate

section RegularizedAdjoint

/-- Regularized adjoint Riesz potential (`\label{eq:L1def2}`):
`Γ(a)⁻¹ ∫₀^∞ e^{-tL}(V^a 𝟙_{|V| < N})(x) * t^{a - 1} * exp (-t / N) dt`. -/
def adjointRieszPotentialReg {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.Gamma a)⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ),
      schrodingerSemigroup Vᵢ t
        (fun y ↦ if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0) x *
        t ^ (a - 1) * Real.exp (-t / (N : ℝ))

/-- Definitional unfolding of `adjointRieszPotentialReg`. -/
theorem adjointRieszPotentialReg_def {d : ℕ} (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointRieszPotentialReg Vᵢ a N x =
      (Real.Gamma a)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          schrodingerSemigroup Vᵢ t
            (fun y ↦ if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0) x *
            t ^ (a - 1) * Real.exp (-t / (N : ℝ)) := rfl

private lemma measurable_truncPotential {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (a : ℝ) (N : ℕ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0) :=
  Measurable.ite
    (measurableSet_lt (continuous_abs.measurable.comp hV.measurable_totalPotential)
      measurable_const)
    (hV.measurable_totalPotential.pow_const a) measurable_const

/-- **Integrability of the regularized adjoint integrand on `(0, ∞)`** (`\label{eq:L1def2}`):
for `0 ≤ m`, `0 < a`, and any truncation level `N : ℕ`, the time integrand of
`adjointRieszPotentialReg Vᵢ a N x` is integrable on `(0, ∞)`. -/
theorem integrableOn_adjointRieszPotentialReg {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 ≤ m) (ha : 0 < a) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t
        (fun y ↦ if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0) x *
        t ^ (a - 1) * Real.exp (-t / (N : ℝ))) (Set.Ioi 0) := by
  let fN : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0
  have hfN_meas : Measurable fN := measurable_truncPotential hV a N
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hzero : (fun t : ℝ ↦ schrodingerSemigroup Vᵢ t fN x * t ^ (a - 1) *
        Real.exp (-t / ((0 : ℕ) : ℝ))) = fun _ ↦ 0 := by
      ext t
      have hf0 : fN = fun _ ↦ 0 := by
        ext y; simp only [fN, Nat.cast_zero]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (abs_nonneg _))
      rw [hf0, schrodingerSemigroup_def]
      simp
    rw [hzero]; exact integrableOn_zero
  · have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hmeas_t : Measurable (fun t : ℝ ↦
        schrodingerSemigroup Vᵢ t fN x * t ^ (a - 1) * Real.exp (-t / (N : ℝ))) :=
      (((measurable_uncurry_schrodingerSemigroup' hV hfN_meas).comp
        (measurable_id.prodMk measurable_const)).mul (measurable_id.pow_const (a - 1))).mul
        (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const (N : ℝ)))
    have hdom : IntegrableOn (fun t : ℝ ↦
        (N : ℝ) ^ a * (Real.exp (-(N : ℝ)⁻¹ * t ^ (1 : ℝ)) * t ^ (a - 1))) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_mul_rpow (inv_pos.mpr hN_r) one_pos
        (by linarith)).const_mul _
    refine hdom.mono' hmeas_t.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hfN_nn : ∀ y, 0 ≤ fN y := fun y ↦ by
      dsimp only [fN]; split_ifs
      · exact Real.rpow_nonneg (hV.totalPotential_nonneg hm y) a
      · exact le_rfl
    have hfN_le : ∀ y, fN y ≤ (N : ℝ) ^ a := fun y ↦ by
      dsimp only [fN]; split_ifs with h
      · have hle : totalPotential Vᵢ y ≤ (N : ℝ) := by
          rw [abs_of_nonneg (hV.totalPotential_nonneg hm y)] at h; exact h.le
        exact Real.rpow_le_rpow (hV.totalPotential_nonneg hm y) hle ha.le
      · exact Real.rpow_nonneg hN_r.le a
    have hsem_le : schrodingerSemigroup Vᵢ t fN x ≤ (N : ℝ) ^ a := by
      have hm_int := (measurable_schrodingerSemigroup_integrand hV t hfN_meas).comp
        ((measurable_const : Measurable fun _ ↦ x).prodMk measurable_id)
      have hpw_ω : ∀ ω, Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
          fN (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω) ≤
          (N : ℝ) ^ a := fun ω ↦ by
        have hexp : Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
            (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) ≤
            1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (intervalIntegral.integral_nonneg ht0.le fun _ _ ↦ hV.totalPotential_nonneg hm _))
        exact (mul_le_mul hexp (hfN_le _) (hfN_nn _) zero_le_one).trans_eq (one_mul _)
      have hint_ω : Integrable (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
          fN (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω))
          (piGluedWienerMeasure (Fin d)) :=
        Integrable.of_bound hm_int.aestronglyMeasurable ((N : ℝ) ^ a) (Eventually.of_forall fun ω ↦
          by rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hfN_nn _))]; exact hpw_ω ω)
      rw [schrodingerSemigroup_def]
      simpa using integral_mono hint_ω (integrable_const ((N : ℝ) ^ a)) hpw_ω
    have hnn : 0 ≤ schrodingerSemigroup Vᵢ t fN x * t ^ (a - 1) * Real.exp (-t / (N : ℝ)) :=
      mul_nonneg (mul_nonneg (schrodingerSemigroup_nonneg Vᵢ t hfN_nn x)
        (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn, Real.rpow_one,
      show -(N : ℝ)⁻¹ * t = -t / (N : ℝ) by ring]
    calc schrodingerSemigroup Vᵢ t fN x * t ^ (a - 1) * Real.exp (-t / (N : ℝ))
        ≤ (N : ℝ) ^ a * t ^ (a - 1) * Real.exp (-t / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsem_le (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le
      _ = (N : ℝ) ^ a * (Real.exp (-t / (N : ℝ)) * t ^ (a - 1)) := by ring

/-- **Borel measurability of `adjointRieszPotentialReg Vᵢ a N`** (`\label{eq:L1def2}`). -/
theorem measurable_adjointRieszPotentialReg {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (a : ℝ) (N : ℕ) :
    Measurable (adjointRieszPotentialReg Vᵢ a N) := by
  have hm_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      schrodingerSemigroup Vᵢ p.1
        (fun y ↦ if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0) p.2 *
        p.1 ^ (a - 1) * Real.exp (-p.1 / (N : ℝ))) :=
    ((measurable_uncurry_schrodingerSemigroup' hV (measurable_truncPotential hV a N)).mul
      (measurable_fst.pow_const (a - 1))).mul
      (Real.continuous_exp.measurable.comp (measurable_fst.neg.div_const (N : ℝ)))
  have hm_int : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ t in Set.Ioi (0 : ℝ),
        schrodingerSemigroup Vᵢ t
          (fun y ↦ if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0) x *
          t ^ (a - 1) * Real.exp (-t / (N : ℝ))) :=
    (hm_prod.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Set.Ioi 0))).measurable
  have hfun : adjointRieszPotentialReg Vᵢ a N = fun x ↦
      (Real.Gamma a)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        schrodingerSemigroup Vᵢ t
          (fun y ↦ if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0) x *
          t ^ (a - 1) * Real.exp (-t / (N : ℝ)) := by
    ext x; exact adjointRieszPotentialReg_def Vᵢ a N x
  rw [hfun]
  exact measurable_const.mul hm_int

/-- **Regularized limit identity** (`\label{eq:L1def2}`): for every dimension `d`, `0 < m`,
`0 < α ≤ 2`, and `0 < a ≤ 1`,
`adjointRieszPotentialReg Vᵢ a N x → adjointRieszPotential Vᵢ a 1 x` as `N → ∞`. -/
theorem tendsto_adjointRieszPotentialReg {d : ℕ}
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α a : ℝ}
    (hV : IsCoordPotential Vᵢ m M α) (hm : 0 < m) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun N : ℕ ↦ adjointRieszPotentialReg Vᵢ a N x) atTop
      (𝓝 (adjointRieszPotential Vᵢ a (fun _ ↦ 1) x)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero_reg (N : ℕ) : adjointRieszPotentialReg Vᵢ a N x = 0 := by
      simp [adjointRieszPotentialReg_def, schrodingerSemigroup_def, totalPotential_apply,
        Real.zero_rpow ha0.ne']
    have hzero_adj : adjointRieszPotential Vᵢ a (fun _ ↦ 1) x = 0 := by
      simp [adjointRieszPotential_one_eq, schrodingerSemigroup_def, totalPotential_apply,
        Real.zero_rpow ha0.ne']
    simp_rw [hzero_reg, hzero_adj]
    exact tendsto_const_nhds
  have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M_of_fin hV hm.le ⟨0, hd⟩
  let fN : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N y ↦
    if |totalPotential Vᵢ y| < (N : ℝ) then totalPotential Vᵢ y ^ a else 0
  have hfN_nn (N : ℕ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ fN N y := by
    dsimp only [fN]; split_ifs
    · exact Real.rpow_nonneg (hV.totalPotential_nonneg hm.le y) a
    · exact le_rfl
  have hfN_le (N : ℕ) (y : EuclideanSpace ℝ (Fin d)) : fN N y ≤ totalPotential Vᵢ y ^ a := by
    dsimp only [fN]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (hV.totalPotential_nonneg hm.le y) a
  have hinner_tendsto {t : ℝ} (ht : 0 < t) :
      Tendsto (fun N : ℕ ↦ schrodingerSemigroup Vᵢ t (fN N) x) atTop
        (𝓝 (schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x)) := by
    simp_rw [schrodingerSemigroup_def]
    let bound : (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
      Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω) ^ a
    refine tendsto_integral_of_dominated_convergence bound ?_
      (integrable_schrodingerSemigroup_rpow_totalPotential hV hm.le hM_nn hα0 ht.le ha0.le x)
      ?_ ?_
    · intro N
      exact ((measurable_schrodingerSemigroup_integrand hV t
        (measurable_truncPotential hV a N)).comp
        ((measurable_const : Measurable fun _ ↦ x).prodMk measurable_id)).aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hfN_nn N _))]
      exact mul_le_mul_of_nonneg_left (hfN_le N _) (Real.exp_pos _).le
    · refine Eventually.of_forall fun ω ↦ ?_
      let y : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |totalPotential Vᵢ y|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hlt : |totalPotential Vᵢ y| < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
      simp only [fN, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, y]
  have houter_tendsto :
      Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ),
          schrodingerSemigroup Vᵢ t (fN N) x * t ^ (a - 1) * Real.exp (-t / (N : ℝ)))
        atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ),
          schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1))) := by
    let bound : ℝ → ℝ := fun t ↦
      schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x * t ^ (a - 1)
    refine tendsto_integral_of_dominated_convergence bound ?_
      (integrableOn_schrodingerSemigroup_totalPotential_rpow hV hm hα0 hα2 ha0 ha1 x) ?_ ?_
    · intro N
      exact ((((measurable_uncurry_schrodingerSemigroup' hV
        (measurable_truncPotential hV a N)).comp
        (measurable_id.prodMk measurable_const)).mul (measurable_id.pow_const (a - 1))).mul
        (Real.continuous_exp.measurable.comp
          (measurable_id.neg.div_const (N : ℝ)))).aestronglyMeasurable
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hnn : 0 ≤ schrodingerSemigroup Vᵢ t (fN N) x * t ^ (a - 1) *
          Real.exp (-t / (N : ℝ)) :=
        mul_nonneg (mul_nonneg (schrodingerSemigroup_nonneg Vᵢ t (hfN_nn N) x)
          (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have hsem_le : schrodingerSemigroup Vᵢ t (fN N) x ≤
          schrodingerSemigroup Vᵢ t (fun y ↦ totalPotential Vᵢ y ^ a) x := by
        have hint_V := integrable_schrodingerSemigroup_rpow_totalPotential hV hm.le hM_nn hα0
          ht0.le ha0.le x
        have hint_fN : Integrable (fun ω ↦
            Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
              (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
            fN N (WithLp.toLp 2 fun i : Fin d ↦
              x i + piGluedWienerProcess (Fin d) i t.toNNReal ω))
            (piGluedWienerMeasure (Fin d)) :=
          hint_V.mono'
            ((measurable_schrodingerSemigroup_integrand hV t
              (measurable_truncPotential hV a N)).comp
              ((measurable_const : Measurable fun _ ↦ x).prodMk measurable_id)).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hfN_nn N _))]
              exact mul_le_mul_of_nonneg_left (hfN_le N _) (Real.exp_pos _).le)
        exact schrodingerSemigroup_mono t (hfN_le N) x hint_fN hint_V
      have hexp1 : Real.exp (-t / (N : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le)
          (Nat.cast_nonneg N))
      calc schrodingerSemigroup Vᵢ t (fN N) x * t ^ (a - 1) * Real.exp (-t / (N : ℝ))
          ≤ schrodingerSemigroup Vᵢ t (fN N) x * t ^ (a - 1) * 1 :=
            mul_le_mul_of_nonneg_left hexp1
              (mul_nonneg (schrodingerSemigroup_nonneg Vᵢ t (hfN_nn N) x)
                (Real.rpow_nonneg ht0.le _))
        _ = schrodingerSemigroup Vᵢ t (fN N) x * t ^ (a - 1) := mul_one _
        _ ≤ bound t := mul_le_mul_of_nonneg_right hsem_le (Real.rpow_nonneg ht0.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hexp_lim : Tendsto (fun N : ℕ ↦ Real.exp (-t / (N : ℝ))) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun N : ℕ ↦ -t / (N : ℝ)) atTop (𝓝 0) := by
          simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (-t)
        exact Real.exp_zero ▸ (Real.continuous_exp.tendsto 0).comp hdiv
      simpa only [mul_one] using ((hinner_tendsto (mem_Ioi.mp ht)).mul_const (t ^ (a - 1))).mul
        hexp_lim
  simp_rw [adjointRieszPotentialReg_def, adjointRieszPotential_one_eq]
  exact houter_tendsto.const_mul (Real.Gamma a)⁻¹

end RegularizedAdjoint

section MainL1Theorems

/-- **Main dimension-free $L^1$ boundedness theorem** (`\label{thm2}`):
for `0 < m`, `0 < α ≤ 2`, and `0 < a ≤ 1`, there exists `C > 0` depending only on `(m, M, α, a)`
(independent of dimension `d`) such that for every dimension `d`, every coordinate potential `Vᵢ`
satisfying `IsCoordPotential Vᵢ m M α`, and every `f ∈ L^1(ℝ^d)`, `R_V^a f ∈ L^1(ℝ^d)` and
`‖R_V^a f‖_{L^1} ≤ C ‖f‖_{L^1}`. -/
theorem rieszTransform_L1_bounded {m M α a : ℝ} (hm : 0 < m)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C > 0, ∀ {d : ℕ} {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsCoordPotential Vᵢ m M α →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp f 1 volume →
        MemLp (rieszTransform Vᵢ a f) 1 volume ∧
          eLpNorm (rieszTransform Vᵢ a f) 1 volume ≤ ENNReal.ofReal C * eLpNorm f 1 volume ∧
          ∫ x, |rieszTransform Vᵢ a f x| ∂volume ≤ C * ∫ x, |f x| ∂volume := by
  obtain ⟨C, hC_pos, hpt⟩ := adjointRieszPotential_one_pointwise_le (m := m) (M := M)
    hm hα0 hα2 ha0 ha1
  refine ⟨C, hC_pos, fun {d} {Vᵢ} hV {f} hf ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : rieszTransform Vᵢ a f = 0 := by
      ext x; simp [rieszTransform_def, totalPotential_apply, Real.zero_rpow ha0.ne']
    rw [hzero]
    exact ⟨MemLp.zero, by simp,
      by simp [mul_nonneg hC_pos.le (integral_nonneg fun _ ↦ abs_nonneg _)]⟩
  have hM_nn : 0 ≤ M := isCoordPotential_nonneg_M_of_fin hV hm.le ⟨0, hd⟩
  have hInt : ∀ᵐ y ∂volume, IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y * t ^ (a - 1)) (Set.Ioi 0) :=
    Eventually.of_forall fun y ↦ (hpt hV y).1
  have hAdj : ∀ y : EuclideanSpace ℝ (Fin d), adjointRieszPotential Vᵢ a (fun _ ↦ 1) y ≤ C :=
    fun y ↦ (hpt hV y).2
  exact ⟨memLp_rieszTransform_of_adjoint_le hV hm.le hM_nn hα0 ha0 hAdj hInt hf,
    eLpNorm_rieszTransform_le_of_adjoint_le hV hm.le hM_nn hα0 ha0 hAdj hInt hf,
    integral_abs_rieszTransform_le_of_adjoint_le hV hm.le hM_nn hα0 ha0 hC_pos.le hAdj hInt hf⟩

/-- **Intended-domain non-vacuity witness**: the 3D harmonic oscillator `V_i(x) = x_i^2`
(`d = 3`, `α = 2`, `m = M = 1`) with `a = 1/2` satisfies `IsCoordPotential` and obeys both the
adjoint pointwise bound of `adjointRieszPotential_one_pointwise_le` and the $L^1$ operator bounds
of `rieszTransform_L1_bounded`. -/
theorem harmonicOscillator_L1_witness :
    ∃ C > 0,
      IsCoordPotential (harmonicOscillatorPotential 3) 1 1 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        0 ≤ adjointRieszPotential (harmonicOscillatorPotential 3) (1 / 2 : ℝ) (fun _ ↦ 1) x ∧
          adjointRieszPotential (harmonicOscillatorPotential 3) (1 / 2 : ℝ) (fun _ ↦ 1) x ≤ C) ∧
      (∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, MemLp f 1 volume →
        MemLp (rieszTransform (harmonicOscillatorPotential 3) (1 / 2 : ℝ) f) 1 volume ∧
          eLpNorm (rieszTransform (harmonicOscillatorPotential 3) (1 / 2 : ℝ) f) 1 volume ≤
            ENNReal.ofReal C * eLpNorm f 1 volume ∧
          ∫ x, |rieszTransform (harmonicOscillatorPotential 3) (1 / 2 : ℝ) f x| ∂volume ≤
            C * ∫ x, |f x| ∂volume) := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hα0 : (0 : ℝ) < 2 := by norm_num
  have hα2 : (2 : ℝ) ≤ 2 := le_rfl
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨C, hC_pos, hpt⟩ := adjointRieszPotential_one_pointwise_le (m := 1) (M := 1)
    hm hα0 hα2 ha0 ha1
  have hV : IsCoordPotential (harmonicOscillatorPotential 3) 1 1 2 :=
    harmonicOscillator_isCoordPotential 3
  have hInt : ∀ᵐ y ∂volume, IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup (harmonicOscillatorPotential 3) t
        (fun z ↦ totalPotential (harmonicOscillatorPotential 3) z ^ (1 / 2 : ℝ)) y *
        t ^ ((1 / 2 : ℝ) - 1)) (Set.Ioi 0) :=
    Eventually.of_forall fun y ↦ (hpt hV y).1
  have hAdj : ∀ y : EuclideanSpace ℝ (Fin 3),
      adjointRieszPotential (harmonicOscillatorPotential 3) (1 / 2 : ℝ) (fun _ ↦ 1) y ≤ C :=
    fun y ↦ (hpt hV y).2
  refine ⟨C, hC_pos, hV,
    fun x ↦ ⟨adjointRieszPotential_one_nonneg hV hm.le ha0 x, hAdj x⟩,
    fun {f} hf ↦ ⟨memLp_rieszTransform_of_adjoint_le hV hm.le zero_le_one hα0 ha0 hAdj hInt hf,
      eLpNorm_rieszTransform_le_of_adjoint_le hV hm.le zero_le_one hα0 ha0 hAdj hInt hf,
      integral_abs_rieszTransform_le_of_adjoint_le hV hm.le zero_le_one hα0 ha0 hC_pos.le
        hAdj hInt hf⟩⟩

end MainL1Theorems

end Papers.arxiv_2405_01415
