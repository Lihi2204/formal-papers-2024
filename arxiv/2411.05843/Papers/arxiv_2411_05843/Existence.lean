module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilara Yapışkan, Cristiana J. Silva, Delfim
   F. M. Torres, "Optimal Control of Microcephaly Under Vertical Transmission of Zika",
   arXiv:2411.05843 (v1), https://arxiv.org/abs/2411.05843, DOI:
   https://doi.org/10.3390/axioms13110772. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05843.Defs

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2411_05843.WellPosedness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Zika Vertical-Transmission Optimal Control Model: Existence of Optimal Controls

This module proves the existence of an optimal control pair `(u₁*, u₂*) ∈ U` and associated
Carathéodory state trajectory `X*` minimizing the Lagrange objective functional
`J(X, u) = ∫₀^{tf} (w₁ I + w₂ N_m + w₃ u₁² + w₄ u₂²) dt` for the controlled vertical-transmission
Zika model (`arXiv:2411.05843v1`, Section 3, equation (5) / `\label{eq:minJ}`, lines 390–397)
under standard Lean axioms, together with a concrete existence witness for the Section 4 Brazil
case study.

## Main declarations

- `Papers.«arxiv-2411.05843».exists_optimal_control`: existence of an optimal admissible control
  pair and state trajectory for arbitrary positive epidemiological rates `r`, initial state
  `x₀ ∈ BiologicalDomain r`, horizon `0 < tf`, control bound `0 ≤ uMax ≤ 1`, and nonnegative
  control cost weights `0 ≤ w₃`, `0 ≤ w₄`, proved via an epigraph control-affine lifting to
  `WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)` and
  `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`.
- `Papers.«arxiv-2411.05843».exists_optimal_control_brazil`: concrete instantiation on the
  Brazil parameter set (`w₁ = w₂ = 10`, `w₃ = w₄ = 100`, `tf = 160`, `uMax = 1 / 2`).

## Source correspondence

Formalizes the optimal control existence claim in Section 3 (`\label{eq:minJ}`, lines 390–397) and
its instantiation on the Brazil case study parameters in Section 4 (Table 2) of
`arXiv:2411.05843v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2411_05843

/-! ### Epigraph Control Set and Control-Affine Lifting -/

section EpigraphHelpers

private abbrev AugState : Type := WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)

private def augFstL : AugState →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 8)) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ).toContinuousLinearMap

private def augSndL : AugState →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 8)) ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ).toContinuousLinearMap

/-- Compact convex epigraph control set in `Fin 4 → ℝ` encoding `(u₁, u₂) ∈ [0, uMax]²` together
with quadratic epigraph variables `v₂ ∈ [u₁², uMax²]` and `v₃ ∈ [u₂², uMax²]`. -/
private def epigraphControlSet (uMax : ℝ) : Set (Fin 4 → ℝ) :=
  {v | (0 ≤ v 0 ∧ v 0 ≤ uMax) ∧ (0 ≤ v 1 ∧ v 1 ≤ uMax) ∧
    v 0 ^ 2 ≤ v 2 ∧ v 2 ≤ uMax ^ 2 ∧ v 1 ^ 2 ≤ v 3 ∧ v 3 ≤ uMax ^ 2}

private lemma mem_epigraphControlSet_iff (uMax : ℝ) (v : Fin 4 → ℝ) :
    v ∈ epigraphControlSet uMax ↔
      (0 ≤ v 0 ∧ v 0 ≤ uMax) ∧ (0 ≤ v 1 ∧ v 1 ≤ uMax) ∧
      v 0 ^ 2 ≤ v 2 ∧ v 2 ≤ uMax ^ 2 ∧ v 1 ^ 2 ≤ v 3 ∧ v 3 ≤ uMax ^ 2 :=
  Iff.rfl

private lemma isClosed_epigraphControlSet (uMax : ℝ) :
    IsClosed (epigraphControlSet uMax) := by
  have hc : ∀ k : Fin 4, Continuous (fun v : Fin 4 → ℝ ↦ v k) := continuous_apply
  have h0a : IsClosed {v : Fin 4 → ℝ | 0 ≤ v 0} := isClosed_le continuous_const (hc 0)
  have h0b : IsClosed {v : Fin 4 → ℝ | v 0 ≤ uMax} := isClosed_le (hc 0) continuous_const
  have h1a : IsClosed {v : Fin 4 → ℝ | 0 ≤ v 1} := isClosed_le continuous_const (hc 1)
  have h1b : IsClosed {v : Fin 4 → ℝ | v 1 ≤ uMax} := isClosed_le (hc 1) continuous_const
  have h2a : IsClosed {v : Fin 4 → ℝ | v 0 ^ 2 ≤ v 2} := isClosed_le ((hc 0).pow 2) (hc 2)
  have h2b : IsClosed {v : Fin 4 → ℝ | v 2 ≤ uMax ^ 2} := isClosed_le (hc 2) continuous_const
  have h3a : IsClosed {v : Fin 4 → ℝ | v 1 ^ 2 ≤ v 3} := isClosed_le ((hc 1).pow 2) (hc 3)
  have h3b : IsClosed {v : Fin 4 → ℝ | v 3 ≤ uMax ^ 2} := isClosed_le (hc 3) continuous_const
  exact (h0a.inter h0b).inter ((h1a.inter h1b).inter
    (h2a.inter (h2b.inter (h3a.inter h3b))))

private lemma isCompact_epigraphControlSet (uMax : ℝ) :
    IsCompact (epigraphControlSet uMax) := by
  let B : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ : Fin 4 ↦ Icc (0 : ℝ) (max uMax (uMax ^ 2))
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hB.of_isClosed_subset (isClosed_epigraphControlSet uMax) fun v hv k _ ↦ ?_
  rw [mem_epigraphControlSet_iff] at hv
  rcases hv with ⟨h0, h1, h2a, h2b, h3a, h3b⟩
  fin_cases k
  · exact ⟨h0.1, h0.2.trans (le_max_left _ _)⟩
  · exact ⟨h1.1, h1.2.trans (le_max_left _ _)⟩
  · exact ⟨(sq_nonneg (v 0)).trans h2a, h2b.trans (le_max_right _ _)⟩
  · exact ⟨(sq_nonneg (v 1)).trans h3a, h3b.trans (le_max_right _ _)⟩

private lemma convex_epigraphControlSet (uMax : ℝ) :
    Convex ℝ (epigraphControlSet uMax) := by
  intro x hx y hy a b ha hb hab
  rw [mem_epigraphControlSet_iff] at hx hy ⊢
  rcases hx with ⟨hx0, hx1, hx2a, hx2b, hx3a, hx3b⟩
  rcases hy with ⟨hy0, hy1, hy2a, hy2b, hy3a, hy3b⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsq0 : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
  have hsq1 : 0 ≤ a * b * (x 1 - y 1) ^ 2 := by positivity
  have hconv0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have hid : (a + b) * (a * x 0 ^ 2 + b * y 0 ^ 2) - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by ring
    rw [hab, one_mul] at hid
    linarith
  have hconv1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
    have hid : (a + b) * (a * x 1 ^ 2 + b * y 1 ^ 2) - (a * x 1 + b * y 1) ^ 2 =
        a * b * (x 1 - y 1) ^ 2 := by ring
    rw [hab, one_mul] at hid
    linarith
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma coord_norm_le_one_of_mem_epigraphControlSet {uMax : ℝ} (huMax1 : uMax ≤ 1)
    {v : Fin 4 → ℝ} (hv : v ∈ epigraphControlSet uMax) (k : Fin 4) :
    ‖v k‖ ≤ 1 := by
  rw [mem_epigraphControlSet_iff] at hv
  rcases hv with ⟨h0, h1, h2a, h2b, h3a, h3b⟩
  have hu2 : uMax ^ 2 ≤ 1 := by nlinarith [h0.1, h0.2]
  rw [Real.norm_eq_abs]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [abs_of_nonneg h0.1]; linarith [h0.2]
  · rw [abs_of_nonneg h1.1]; linarith [h1.2]
  · rw [abs_of_nonneg ((sq_nonneg (v 0)).trans h2a)]; linarith
  · rw [abs_of_nonneg ((sq_nonneg (v 1)).trans h3a)]; linarith

/-- Exact epigraph lift `t ↦ ![(u t).1, (u t).2, (u t).1 ^ 2, (u t).2 ^ 2]` of a planar
control. -/
private def epigraphLift (u : ℝ → ℝ × ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![(u t).1, (u t).2, (u t).1 ^ 2, (u t).2 ^ 2]

private lemma aestronglyMeasurable_epigraphLift {tf uMax : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl tf uMax u) :
    AEStronglyMeasurable (epigraphLift u) (volume.restrict (Icc 0 tf)) := by
  have hg : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2, p.1 ^ 2, p.2 ^ 2] : Fin 4 → ℝ)) := by
    refine continuous_pi fun k ↦ ?_
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  exact hg.comp_aestronglyMeasurable ((isAdmissibleControl_iff tf uMax u).mp hu).1

private lemma ae_mem_epigraphControlSet_epigraphLift {tf uMax : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl tf uMax u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 tf), epigraphLift u t ∈ epigraphControlSet uMax := by
  filter_upwards [((isAdmissibleControl_iff tf uMax u).mp hu).2] with t ht
  rw [mem_controlBox_iff] at ht
  rw [mem_epigraphControlSet_iff]
  simp only [epigraphLift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨ht.1, ht.2, le_rfl, by nlinarith [ht.1.1, ht.1.2], le_rfl,
    by nlinarith [ht.2.1, ht.2.2]⟩

private lemma isAdmissibleControl_of_epigraph {tf uMax : ℝ} {v : ℝ → Fin 4 → ℝ}
    (hv_m : AEStronglyMeasurable v (volume.restrict (Icc 0 tf)))
    (hv_mem : ∀ᵐ t ∂volume.restrict (Icc 0 tf), v t ∈ epigraphControlSet uMax) :
    IsAdmissibleControl tf uMax (fun t ↦ (v t 0, v t 1)) := by
  rw [isAdmissibleControl_iff]
  refine ⟨((continuous_apply 0).prodMk (continuous_apply 1)).comp_aestronglyMeasurable hv_m, ?_⟩
  filter_upwards [hv_mem] with t ht
  rw [mem_epigraphControlSet_iff] at ht
  exact (mem_controlBox_iff uMax _).mpr ⟨ht.1, ht.2.1⟩

/-- Globally continuous cut-off control-affine drift field on `AugState`. -/
private def epigraphDrift (r : ZikaRates) (hr : PositiveRates r) (w₁ w₂ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) (z : AugState) : AugState :=
  augmentedCutoffField r hr w₁ w₂ 0 0 x₀ hx₀ (uMax := 1)
    (z, (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩))

/-- Globally continuous cut-off control-affine coefficient vector fields on `AugState`. -/
private def epigraphField (r : ZikaRates) (hr : PositiveRates r) (w₁ w₂ w₃ w₄ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) :
    Fin 4 → AugState → AugState
  | 0 => fun z ↦
      augmentedCutoffField r hr w₁ w₂ 0 0 x₀ hx₀ (uMax := 1)
        (z, (⟨1, zero_le_one, le_rfl⟩, ⟨0, le_rfl, zero_le_one⟩)) -
      epigraphDrift r hr w₁ w₂ x₀ hx₀ z
  | 1 => fun z ↦
      augmentedCutoffField r hr w₁ w₂ 0 0 x₀ hx₀ (uMax := 1)
        (z, (⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩)) -
      epigraphDrift r hr w₁ w₂ x₀ hx₀ z
  | 2 => fun _ ↦ WithLp.toLp 2 (0, w₃)
  | 3 => fun _ ↦ WithLp.toLp 2 (0, w₄)

private lemma continuous_epigraphDrift_and_field {r : ZikaRates} (hr : PositiveRates r)
    (w₁ w₂ w₃ w₄ : ℝ) {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r) :
    Continuous (epigraphDrift r hr w₁ w₂ x₀ hx₀) ∧
      ∀ k : Fin 4, Continuous (epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k) := by
  obtain ⟨_, _, hf⟩ := exists_isRegularControlField_augmentedCutoffField hr w₁ w₂ 0 0 hx₀
    (uMax := 1)
  have h₀ : Continuous (epigraphDrift r hr w₁ w₂ x₀ hx₀) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨h₀, fun k ↦ ?_⟩
  fin_cases k
  · exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).sub h₀
  · exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).sub h₀
  · exact continuous_const
  · exact continuous_const

private lemma epigraphDrift_eq_fst (r : ZikaRates) (hr : PositiveRates r) (w₁ w₂ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) (z : AugState) :
    epigraphDrift r hr w₁ w₂ x₀ hx₀ z =
      epigraphDrift r hr w₁ w₂ x₀ hx₀ (WithLp.toLp 2 ((WithLp.ofLp z).1, 0)) := by
  simp only [epigraphDrift, augmentedCutoffField_apply]

private lemma epigraphField_eq_fst (r : ZikaRates) (hr : PositiveRates r) (w₁ w₂ w₃ w₄ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) (k : Fin 4) (z : AugState) :
    epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k z =
      epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k (WithLp.toLp 2 ((WithLp.ofLp z).1, 0)) := by
  fin_cases k <;>
    simp only [epigraphField, epigraphDrift, augmentedCutoffField_apply]

/-- On `InvariantBox r x₀`, the cut-off control-affine combination recovers the exact Zika vector
field in the first component and the epigraph running cost in the second component. -/
private lemma epigraphAffine_eq_of_mem_invariantBox {r : ZikaRates} (hr : PositiveRates r)
    (w₁ w₂ w₃ w₄ : ℝ) {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {z : AugState} (hz : (WithLp.ofLp z).1 ∈ InvariantBox r x₀) (v : Fin 4 → ℝ) :
    epigraphDrift r hr w₁ w₂ x₀ hx₀ z +
        ∑ k : Fin 4, v k • epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k z =
      WithLp.toLp 2
        (controlledField r (WithLp.ofLp z).1 (v 0, v 1),
          w₁ * (WithLp.ofLp z).1 1 + w₂ * totalAdultMosquitoes (WithLp.ofLp z).1 +
            w₃ * v 2 + w₄ * v 3) := by
  set x := (WithLp.ofLp z).1
  have hbump : cutoffBump r hr x₀ hx₀ x = 1 := cutoffBump_eq_one_of_mem_invariantBox hr hx₀ hz
  rw [Fin.sum_univ_four]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ).injective
  ext i
  · simp only [WithLp.prodContinuousLinearEquiv_apply, map_add, map_smul, Prod.fst_add,
      Prod.smul_fst, epigraphField, epigraphDrift, augmentedCutoffField_apply, map_sub,
      Prod.fst_sub, smul_zero, add_zero]
    rw [hbump, one_smul, controlledField_eq_affine r x (0, 0),
      controlledField_eq_affine r x (1, 0), controlledField_eq_affine r x (0, 1),
      controlledField_eq_affine r x (v 0, v 1)]
    simp only [zero_smul, one_smul, add_zero]
    abel_nf
  · simp only [WithLp.prodContinuousLinearEquiv_apply, map_add, map_smul, Prod.snd_add,
      Prod.smul_snd, epigraphField, epigraphDrift, augmentedCutoffField_apply, map_sub,
      Prod.snd_sub, zero_mul, add_zero, smul_eq_mul]
    rw [hbump]
    ring

private lemma integrableOn_smul_of_ae_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {tf : ℝ} {a : ℝ → ℝ} {g : ℝ → E}
    (ha_m : AEStronglyMeasurable a (volume.restrict (Icc 0 tf)))
    (ha_b : ∀ᵐ t ∂volume.restrict (Icc 0 tf), ‖a t‖ ≤ 1)
    (hg : ContinuousOn g (Icc 0 tf)) :
    IntegrableOn (fun t ↦ a t • g t) (Icc 0 tf) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (integrableOn_const (C := max C 0) (hs := measure_Icc_lt_top.ne)).mono'
    (ha_m.smul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ha_b, ae_restrict_mem measurableSet_Icc] with t hat ht
  rw [norm_smul, ← one_mul (max C 0)]
  exact mul_le_mul hat ((hC t ht).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one

/-- Unified integrability and componentwise interval-integral formula for any curve `z` whose
state component is continuous and stays in `InvariantBox r x₀` under an epigraph control `v`. -/
private lemma intervalIntegral_epigraphAffine_of_mem_invariantBox {r : ZikaRates}
    (hr : PositiveRates r) (w₁ w₂ w₃ w₄ : ℝ) {tf uMax : ℝ} (huMax1 : uMax ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {z : ℝ → AugState} {v : ℝ → Fin 4 → ℝ}
    (hx_cont : ContinuousOn (fun s ↦ (WithLp.ofLp (z s)).1) (Icc 0 tf))
    (hx_box : ∀ s ∈ Icc 0 tf, (WithLp.ofLp (z s)).1 ∈ InvariantBox r x₀)
    (hv_m : AEStronglyMeasurable v (volume.restrict (Icc 0 tf)))
    (hv_mem : ∀ᵐ s ∂volume.restrict (Icc 0 tf), v s ∈ epigraphControlSet uMax) :
    IntegrableOn (fun s ↦
        w₁ * (WithLp.ofLp (z s)).1 1 + w₂ * totalAdultMosquitoes (WithLp.ofLp (z s)).1 +
          w₃ * v s 2 + w₄ * v s 3) (Icc 0 tf) ∧
      ∀ t ∈ Icc 0 tf,
        (∫ s in (0 : ℝ)..t,
          (epigraphDrift r hr w₁ w₂ x₀ hx₀ (z s) +
            ∑ k : Fin 4, v s k • epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k (z s))) =
          WithLp.toLp 2
            (∫ s in (0 : ℝ)..t, controlledField r (WithLp.ofLp (z s)).1 (v s 0, v s 1),
              ∫ s in (0 : ℝ)..t,
                (w₁ * (WithLp.ofLp (z s)).1 1 +
                  w₂ * totalAdultMosquitoes (WithLp.ofLp (z s)).1 +
                  w₃ * v s 2 + w₄ * v s 3)) := by
  obtain ⟨hF₀_cont, hF_cont⟩ := continuous_epigraphDrift_and_field hr w₁ w₂ w₃ w₄ hx₀
  let emb : (EuclideanSpace ℝ (Fin 8) × ℝ) ≃L[ℝ] AugState :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ).symm
  let z₀ : ℝ → AugState := fun s ↦ WithLp.toLp 2 ((WithLp.ofLp (z s)).1, 0)
  have hz₀_cont : ContinuousOn z₀ (Icc 0 tf) :=
    emb.continuous.comp_continuousOn (hx_cont.prodMk continuousOn_const)
  have hF₀_int : IntegrableOn (fun s ↦ epigraphDrift r hr w₁ w₂ x₀ hx₀ (z s)) (Icc 0 tf) := by
    have hcont : ContinuousOn (fun s ↦ epigraphDrift r hr w₁ w₂ x₀ hx₀ (z₀ s)) (Icc 0 tf) :=
      hF₀_cont.comp_continuousOn hz₀_cont
    exact hcont.integrableOn_Icc.congr_fun
      (fun s _ ↦ (epigraphDrift_eq_fst r hr w₁ w₂ x₀ hx₀ (z s)).symm) measurableSet_Icc
  have hFk_int : ∀ k : Fin 4,
      IntegrableOn (fun s ↦ v s k • epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k (z s)) (Icc 0 tf) :=
    fun k ↦ by
      have hcont : ContinuousOn
          (fun s ↦ epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k (z₀ s)) (Icc 0 tf) :=
        (hF_cont k).comp_continuousOn hz₀_cont
      have hint := integrableOn_smul_of_ae_norm_le_one
        ((continuous_apply k).comp_aestronglyMeasurable hv_m)
        (hv_mem.mono fun s hs ↦ coord_norm_le_one_of_mem_epigraphControlSet huMax1 hs k) hcont
      exact hint.congr_fun (fun s _ ↦ by
        dsimp only [z₀]
        rw [← epigraphField_eq_fst r hr w₁ w₂ w₃ w₄ x₀ hx₀ k (z s)]) measurableSet_Icc
  let g : ℝ → AugState := fun s ↦
    epigraphDrift r hr w₁ w₂ x₀ hx₀ (z s) +
      ∑ k : Fin 4, v s k • epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k (z s)
  have hsum_int : IntegrableOn
      (fun s ↦ ∑ k : Fin 4, v s k • epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k (z s))
      (Icc 0 tf) := by
    have h4 := (((hFk_int 0).add (hFk_int 1)).add (hFk_int 2)).add (hFk_int 3)
    exact h4.congr_fun (fun s _ ↦ by simp only [Pi.add_apply, Fin.sum_univ_four])
      measurableSet_Icc
  have hg_int : IntegrableOn g (Icc 0 tf) := hF₀_int.add hsum_int
  have hg_eq : ∀ s ∈ Icc 0 tf, g s = WithLp.toLp 2
      (controlledField r (WithLp.ofLp (z s)).1 (v s 0, v s 1),
        w₁ * (WithLp.ofLp (z s)).1 1 + w₂ * totalAdultMosquitoes (WithLp.ofLp (z s)).1 +
          w₃ * v s 2 + w₄ * v s 3) :=
    fun s hs ↦ epigraphAffine_eq_of_mem_invariantBox hr w₁ w₂ w₃ w₄ hx₀ (hx_box s hs) (v s)
  have hg_snd_int : IntegrableOn (fun s ↦ augSndL (g s)) (Icc 0 tf) :=
    augSndL.integrable_comp hg_int
  have hcost_int : IntegrableOn (fun s ↦
      w₁ * (WithLp.ofLp (z s)).1 1 + w₂ * totalAdultMosquitoes (WithLp.ofLp (z s)).1 +
        w₃ * v s 2 + w₄ * v s 3) (Icc 0 tf) :=
    hg_snd_int.congr_fun (fun s hs ↦ by
      change (WithLp.ofLp (g s)).2 = _
      rw [hg_eq s hs]) measurableSet_Icc
  refine ⟨hcost_int, fun t ht ↦ ?_⟩
  have hg_ii : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg_int.mono_set (Icc_subset_Icc_right ht.2))
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ).injective
  refine Prod.ext ?_ ?_
  · change augFstL (∫ s in (0 : ℝ)..t, g s) = _
    rw [← augFstL.intervalIntegral_comp_comm hg_ii]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    change (WithLp.ofLp (g s)).1 = _
    rw [hg_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  · change augSndL (∫ s in (0 : ℝ)..t, g s) = _
    rw [← augSndL.intervalIntegral_comp_comm hg_ii]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    change (WithLp.ofLp (g s)).2 = _
    rw [hg_eq s ⟨hs.1, hs.2.trans ht.2⟩]

private lemma norm_toLp_two_le (a : EuclideanSpace ℝ (Fin 8)) (b : ℝ) :
    ‖(WithLp.toLp 2 (a, b) : AugState)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  have hsq : ‖(WithLp.toLp 2 (a, b) : AugState).fst‖ ^ 2 +
      ‖(WithLp.toLp 2 (a, b) : AugState).snd‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
    nlinarith [norm_nonneg a, norm_nonneg b]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Uniform a.e. bound on `runningCost` and resulting uniform bound on its partial integrals along
any admissible Zika state trajectory. -/
private lemma exists_runningCost_bound {r : ZikaRates} (hr : PositiveRates r)
    (w₁ w₂ w₃ w₄ : ℝ) {tf uMax : ℝ} (htf : 0 ≤ tf) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r) :
    ∃ M_cost : ℝ, 0 ≤ M_cost ∧
      ∀ {u : ℝ → ℝ × ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)},
        IsAdmissibleControl tf uMax u → IsStateTrajectory r tf x₀ u x →
        ∀ t ∈ Icc 0 tf,
          ‖∫ s in (0 : ℝ)..t, runningCost w₁ w₂ w₃ w₄ (x s) (u s)‖ ≤ M_cost * tf := by
  let gState : EuclideanSpace ℝ (Fin 8) → ℝ :=
    fun y ↦ w₁ * y 1 + w₂ * totalAdultMosquitoes y
  have hg_cont : Continuous gState :=
    (continuous_const.mul (EuclideanSpace.proj 1).continuous).add
      (continuous_const.mul continuous_totalAdultMosquitoes)
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_invariantBox r x₀).exists_bound_of_continuousOn hg_cont.continuousOn
  set M_cost : ℝ := max C₀ 0 + |w₃| + |w₄|
  have hM_nn : 0 ≤ M_cost := by positivity
  refine ⟨M_cost, hM_nn, fun {u x} hu hx t ht ↦ ?_⟩
  have hx_box := isStateTrajectory_mem_invariantBox hr htf huMax0 huMax1 hx₀ hu hx
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t → ‖runningCost w₁ w₂ w₃ w₄ (x s) (u s)‖ ≤ M_cost := by
    have hsub : uIoc 0 t ⊆ Icc 0 tf := by
      rw [uIoc_of_le ht.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (((isAdmissibleControl_iff tf uMax u).mp hu).2)] with s hsu hst
    have hs_tf : s ∈ Icc 0 tf := hsub hst
    have hub := (mem_controlBox_iff uMax (u s)).mp (hsu hs_tf)
    have hgs : ‖gState (x s)‖ ≤ max C₀ 0 := (hC₀ (x s) (hx_box s hs_tf)).trans (le_max_left _ _)
    have hu1_sq : (u s).1 ^ 2 ≤ 1 := by nlinarith [hub.1.1, hub.1.2]
    have hu2_sq : (u s).2 ^ 2 ≤ 1 := by nlinarith [hub.2.1, hub.2.2]
    have hw3_le : ‖w₃ * (u s).1 ^ 2‖ ≤ |w₃| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u s).1)]
      nlinarith [abs_nonneg w₃]
    have hw4_le : ‖w₄ * (u s).2 ^ 2‖ ≤ |w₄| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u s).2)]
      nlinarith [abs_nonneg w₄]
    rw [runningCost_apply, show w₁ * x s 1 + w₂ * totalAdultMosquitoes (x s) + w₃ * (u s).1 ^ 2 +
        w₄ * (u s).2 ^ 2 = gState (x s) + w₃ * (u s).1 ^ 2 + w₄ * (u s).2 ^ 2 by rfl]
    linarith [norm_add_le (gState (x s) + w₃ * (u s).1 ^ 2) (w₄ * (u s).2 ^ 2),
      norm_add_le (gState (x s)) (w₃ * (u s).1 ^ 2)]
  calc ‖∫ s in (0 : ℝ)..t, runningCost w₁ w₂ w₃ w₄ (x s) (u s)‖
    _ ≤ M_cost * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
    _ = M_cost * t := by rw [sub_zero, abs_of_nonneg ht.1]
    _ ≤ M_cost * tf := mul_le_mul_of_nonneg_left ht.2 hM_nn

end EpigraphHelpers

/-! ### Main Existence Theorem and Brazil Case Study Witness -/

/-- **Existence of an optimal control pair**: for positive epidemiological rates `r`, an initial
state `x₀ ∈ BiologicalDomain r`, a positive horizon `0 < tf`, control box bound `0 ≤ uMax ≤ 1`,
and nonnegative quadratic control cost weights `0 ≤ w₃`, `0 ≤ w₄`, there exist an admissible
control pair `u_star` and corresponding Carathéodory state trajectory `x_star` minimizing
`objectiveFunctional w₁ w₂ w₃ w₄ tf` over all admissible pairs `(x, u)`. -/
theorem exists_optimal_control {r : ZikaRates} (hr : PositiveRates r)
    {w₁ w₂ w₃ w₄ tf uMax : ℝ} (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (htf : 0 < tf) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r) :
    ∃ (u_star : ℝ → ℝ × ℝ) (x_star : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl tf uMax u_star ∧
      IsStateTrajectory r tf x₀ u_star x_star ∧
      ∀ (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsAdmissibleControl tf uMax u → IsStateTrajectory r tf x₀ u x →
        objectiveFunctional w₁ w₂ w₃ w₄ tf x_star u_star ≤
          objectiveFunctional w₁ w₂ w₃ w₄ tf x u := by
  classical
  let Jset : Set ℝ :=
    {J | ∃ (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl tf uMax u ∧ IsStateTrajectory r tf x₀ u x ∧
      J = objectiveFunctional w₁ w₂ w₃ w₄ tf x u}
  -- Step 1: `Jset` is nonempty (attained by the zero control) and bounded below.
  have hu₀ : IsAdmissibleControl tf uMax (fun _ ↦ ((0 : ℝ), (0 : ℝ))) :=
    (isAdmissibleControl_iff tf uMax _).mpr
      ⟨aestronglyMeasurable_const, Filter.Eventually.of_forall fun _ ↦
        (mem_controlBox_iff uMax (0, 0)).mpr ⟨⟨le_rfl, huMax0⟩, ⟨le_rfl, huMax0⟩⟩⟩
  obtain ⟨x_zero, hx_zero, _⟩ := exists_stateTrajectory hr htf.le huMax0 huMax1 hx₀ hu₀
  have hJ_ne : Jset.Nonempty :=
    ⟨objectiveFunctional w₁ w₂ w₃ w₄ tf x_zero (fun _ ↦ (0, 0)),
      fun _ ↦ (0, 0), x_zero, hu₀, hx_zero, rfl⟩
  obtain ⟨M_cost, hM_cost_nn, hcost_bdd⟩ :=
    exists_runningCost_bound hr w₁ w₂ w₃ w₄ htf.le huMax0 huMax1 hx₀
  have hJ_bdd : BddBelow Jset := by
    refine ⟨-(M_cost * tf), ?_⟩
    rintro J ⟨u, x, hu, hx, rfl⟩
    have hnorm : |objectiveFunctional w₁ w₂ w₃ w₄ tf x u| ≤ M_cost * tf := by
      rw [← Real.norm_eq_abs, objectiveFunctional_apply]
      exact hcost_bdd hu hx tf ⟨htf.le, le_rfl⟩
    exact (abs_le.mp hnorm).1
  -- Step 2: Extract a minimizing sequence `(u_n, x_n)`.
  have hmin_ex : ∀ j : ℕ, ∃ (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl tf uMax u ∧ IsStateTrajectory r tf x₀ u x ∧
      objectiveFunctional w₁ w₂ w₃ w₄ tf x u < sInf Jset + 1 / ((j : ℝ) + 1) := fun j ↦ by
    have hlt : sInf Jset < sInf Jset + 1 / ((j : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨J, ⟨u, x, hu, hx, rfl⟩, hJ⟩ := exists_lt_of_csInf_lt hJ_ne hlt
    exact ⟨u, x, hu, hx, hJ⟩
  choose u_n x_n hu_n hx_n hJ_n using hmin_ex
  have hx_n_box : ∀ j, ∀ t ∈ Icc 0 tf, x_n j t ∈ InvariantBox r x₀ := fun j ↦
    isStateTrajectory_mem_invariantBox hr htf.le huMax0 huMax1 hx₀ (hu_n j) (hx_n j)
  -- Step 3: Lift `(u_n, x_n)` to the epigraph control-affine system on `AugState`.
  let v_seq : ℕ → ℝ → Fin 4 → ℝ := fun j ↦ epigraphLift (u_n j)
  let y_seq : ℕ → ℝ → AugState := fun j t ↦
    WithLp.toLp 2 (x_n j t, ∫ s in (0 : ℝ)..t, runningCost w₁ w₂ w₃ w₄ (x_n j s) (u_n j s))
  obtain ⟨R₀, hR₀⟩ := (isCompact_invariantBox r x₀).isBounded.subset_closedBall 0
  set R_box : ℝ := max R₀ 0
  have hy_bdd : ∃ R, ∀ j, ∀ t ∈ Icc 0 tf, ‖y_seq j t‖ ≤ R := by
    refine ⟨R_box + M_cost * tf, fun j t ht ↦ ?_⟩
    have hx_le : ‖x_n j t‖ ≤ R_box :=
      (dist_zero_right (x_n j t) ▸ Metric.mem_closedBall.mp (hR₀ (hx_n_box j t ht))).trans
        (le_max_left _ _)
    exact (norm_toLp_two_le _ _).trans (add_le_add hx_le (hcost_bdd (hu_n j) (hx_n j) t ht))
  have hy_eq : ∀ j, ∀ t ∈ Icc 0 tf,
      y_seq j t = y_seq j 0 +
        ∫ s in (0 : ℝ)..t,
          (epigraphDrift r hr w₁ w₂ x₀ hx₀ (y_seq j s) +
            ∑ k : Fin 4, v_seq j s k • epigraphField r hr w₁ w₂ w₃ w₄ x₀ hx₀ k (y_seq j s)) :=
    fun j t ht ↦ by
      rcases (isStateTrajectory_iff r tf x₀ (u_n j) (x_n j)).mp (hx_n j) with
        ⟨hx_ac, hx0, _, hx_int⟩
      have hx_cont : ContinuousOn (x_n j) (Icc 0 tf) := by
        simpa only [uIcc_of_le htf.le] using hx_ac.continuousOn'
      have hint := (intervalIntegral_epigraphAffine_of_mem_invariantBox hr w₁ w₂ w₃ w₄ huMax1 hx₀
        (z := y_seq j) hx_cont (hx_n_box j) (aestronglyMeasurable_epigraphLift (hu_n j))
        (ae_mem_epigraphControlSet_epigraphLift (hu_n j))).2 t ht
      have hy0 : y_seq j 0 = WithLp.toLp 2 (x₀, 0) := by
        simp only [y_seq, hx0, intervalIntegral.integral_same]
      rw [hy0, hint]
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ).injective
      refine Prod.ext ?_ ?_
      · simp only [y_seq, WithLp.prodContinuousLinearEquiv_apply, map_add, Prod.fst_add,
          epigraphLift, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta]
        exact hx_int t ht
      · simp only [y_seq, WithLp.prodContinuousLinearEquiv_apply, map_add, Prod.snd_add, zero_add]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [runningCost_apply, epigraphLift, Matrix.cons_val]
  -- Step 4: Extract a uniformly convergent trajectory and weakly convergent epigraph control.
  obtain ⟨hF₀_cont, hF_cont⟩ := continuous_epigraphDrift_and_field hr w₁ w₂ w₃ w₄ hx₀
  obtain ⟨φ, y_lim, v_lim, hφ_mono, hv_lim_meas, hv_lim_mem, hy_lim_ac, hy_unif, hy_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine htf
      (isCompact_epigraphControlSet uMax) (convex_epigraphControlSet uMax)
      hF₀_cont hF_cont
      (fun j ↦ aestronglyMeasurable_epigraphLift (hu_n j))
      (fun j ↦ ae_mem_epigraphControlSet_epigraphLift (hu_n j))
      hy_bdd hy_eq
  -- Step 5: Project back to `(u_star, x_star)` and verify optimality via epigraph convexity.
  let u_star : ℝ → ℝ × ℝ := fun t ↦ (v_lim t 0, v_lim t 1)
  let x_star : ℝ → EuclideanSpace ℝ (Fin 8) := fun t ↦ augFstL (y_lim t)
  have hu_star : IsAdmissibleControl tf uMax u_star :=
    isAdmissibleControl_of_epigraph hv_lim_meas hv_lim_mem
  have hy_lim_0 : y_lim 0 = WithLp.toLp 2 (x₀, 0) := by
    have ht0 : Tendsto (fun k ↦ y_seq (φ k) 0) atTop (𝓝 (y_lim 0)) :=
      hy_unif.tendsto_at (left_mem_Icc.mpr htf.le)
    have hconst : ∀ k, y_seq (φ k) 0 = WithLp.toLp 2 (x₀, 0) := fun k ↦ by
      simp only [y_seq, ((isStateTrajectory_iff r tf x₀ _ _).mp (hx_n (φ k))).2.1,
        intervalIntegral.integral_same]
    exact tendsto_nhds_unique ht0 (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
  have hx_star_box : ∀ t ∈ Icc 0 tf, x_star t ∈ InvariantBox r x₀ := fun t ht ↦
    (isClosed_invariantBox r x₀).mem_of_tendsto
      ((augFstL.continuous.tendsto (y_lim t)).comp (hy_unif.tendsto_at ht))
      (Filter.Eventually.of_forall fun k ↦ hx_n_box (φ k) t ht)
  have hx_star_ac : AbsolutelyContinuousOnInterval x_star 0 tf :=
    hy_lim_ac.comp_of_contDiffAt (φ := augFstL) fun _ _ ↦ augFstL.contDiff.contDiffAt
  have hx_star_cont : ContinuousOn x_star (Icc 0 tf) := by
    simpa only [uIcc_of_le htf.le] using hx_star_ac.continuousOn'
  obtain ⟨hv_cost_int, hv_lim_int_eq⟩ :=
    intervalIntegral_epigraphAffine_of_mem_invariantBox hr w₁ w₂ w₃ w₄ huMax1 hx₀
      hx_star_cont hx_star_box hv_lim_meas hv_lim_mem
  have hx_star : IsStateTrajectory r tf x₀ u_star x_star := by
    rw [isStateTrajectory_iff]
    refine ⟨hx_star_ac, by simp [x_star, augFstL, hy_lim_0],
      fun t ht ↦ ((mem_biologicalDomain_iff r (x_star t)).mp
        (invariantBox_subset_biologicalDomain hr hx₀ (hx_star_box t ht))).2.1,
      fun t ht ↦ ?_⟩
    have hproj := congrArg augFstL (hy_lim_eq t ht)
    rw [map_add, hy_lim_0, hv_lim_int_eq t ht] at hproj
    exact hproj
  -- Epigraph lower bound `J(x_star, u_star) ≤ augSndL (y_lim tf) ≤ sInf Jset`.
  have hu_star_cost_int : IntegrableOn
      (fun s ↦ runningCost w₁ w₂ w₃ w₄ (x_star s) (u_star s)) (Icc 0 tf) := by
    let z_star : ℝ → AugState := fun s ↦ WithLp.toLp 2 (x_star s, 0)
    have h := (intervalIntegral_epigraphAffine_of_mem_invariantBox hr w₁ w₂ w₃ w₄ huMax1 hx₀
      (z := z_star) hx_star_cont hx_star_box
      (aestronglyMeasurable_epigraphLift hu_star)
      (ae_mem_epigraphControlSet_epigraphLift hu_star)).1
    exact h.congr_fun (fun s _ ↦ by
      simp only [z_star, runningCost_apply, epigraphLift, Matrix.cons_val]) measurableSet_Icc
  have hobj_le_ylim : objectiveFunctional w₁ w₂ w₃ w₄ tf x_star u_star ≤ augSndL (y_lim tf) := by
    have hproj2 := congrArg augSndL (hy_lim_eq tf ⟨htf.le, le_rfl⟩)
    rw [map_add, hy_lim_0, hv_lim_int_eq tf ⟨htf.le, le_rfl⟩] at hproj2
    have hproj2' : augSndL (y_lim tf) =
        ∫ s in (0 : ℝ)..tf,
          (w₁ * x_star s 1 + w₂ * totalAdultMosquitoes (x_star s) +
            w₃ * v_lim s 2 + w₄ * v_lim s 3) := by
      change augSndL (y_lim tf) = 0 + _ at hproj2
      rwa [zero_add] at hproj2
    rw [hproj2', objectiveFunctional_apply]
    refine intervalIntegral.integral_mono_ae_restrict htf.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hu_star_cost_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hv_cost_int) ?_
    filter_upwards [hv_lim_mem] with s hs
    rw [mem_epigraphControlSet_iff] at hs
    rw [runningCost_apply]
    change w₁ * x_star s 1 + w₂ * totalAdultMosquitoes (x_star s) +
        w₃ * (v_lim s 0) ^ 2 + w₄ * (v_lim s 1) ^ 2 ≤
      w₁ * x_star s 1 + w₂ * totalAdultMosquitoes (x_star s) +
        w₃ * v_lim s 2 + w₄ * v_lim s 3
    nlinarith [hs.2.2.1, hs.2.2.2.2.1]
  have hylim_le_sInf : augSndL (y_lim tf) ≤ sInf Jset := by
    have ht_lhs : Tendsto (fun k ↦ objectiveFunctional w₁ w₂ w₃ w₄ tf (x_n (φ k)) (u_n (φ k)))
        atTop (𝓝 (augSndL (y_lim tf))) := by
      have ht := (augSndL.continuous.tendsto (y_lim tf)).comp
        (hy_unif.tendsto_at (right_mem_Icc.mpr htf.le))
      exact ht.congr fun k ↦
        (objectiveFunctional_apply w₁ w₂ w₃ w₄ tf (x_n (φ k)) (u_n (φ k))).symm
    have ht_inv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have ht_rhs : Tendsto (fun k : ℕ ↦ sInf Jset + 1 / ((φ k : ℝ) + 1))
        atTop (𝓝 (sInf Jset)) := by
      simpa only [Function.comp_apply, add_zero] using
        (tendsto_const_nhds (x := sInf Jset)).add (ht_inv.comp hφ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
      (Filter.Eventually.of_forall fun k ↦ (hJ_n (φ k)).le)
  refine ⟨u_star, x_star, hu_star, hx_star, fun u x hu hx ↦ ?_⟩
  exact (hobj_le_ylim.trans hylim_le_sInf).trans (csInf_le hJ_bdd ⟨u, x, hu, hx, rfl⟩)

/-- Concrete intended-domain optimal control existence witness for the Brazil case study
parameters `brazilRates` and `brazilInit` (`w₁ = w₂ = 10`, `w₃ = w₄ = 100`, `tf = 160`,
`uMax = 1 / 2`). -/
theorem exists_optimal_control_brazil :
    ∃ (u_star : ℝ → ℝ × ℝ) (x_star : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl 160 (1 / 2) u_star ∧
      IsStateTrajectory brazilRates 160 brazilInit u_star x_star ∧
      ∀ (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsAdmissibleControl 160 (1 / 2) u → IsStateTrajectory brazilRates 160 brazilInit u x →
        objectiveFunctional 10 10 100 100 160 x_star u_star ≤
          objectiveFunctional 10 10 100 100 160 x u :=
  exists_optimal_control positiveRates_brazilRates (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) brazilInit_mem_biologicalDomain

end Papers.arxiv_2411_05843

end
