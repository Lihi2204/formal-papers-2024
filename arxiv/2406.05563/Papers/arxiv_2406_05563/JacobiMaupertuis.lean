module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Montgomery, "The negative energy N-body problem has finite diameter", arXiv:2406.05563,
https://arxiv.org/abs/2406.05563. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2406_05563.NBodyCollision
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Completion

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jacobi-Maupertuis Metric, Principle, Scaling Symmetry, and Metric Space $(M_E, d_E)$

This module formalizes the Jacobi-Maupertuis (JM) metric, both directions of the
Jacobi-Maupertuis variational/geodesic principle, the $N$-body dynamical and metric scaling
symmetries, the Hill region and Hill boundary, admissible piecewise-$C^1$ paths in the Hill
region, the JM pseudometric on the Hill region, its metric completion $(M_E, d_E)$, and the
collapse of the Hill boundary to a single point $\partial M_E$ at negative energy.

## Main declarations

- `jmConformalFactor`, `jmSpeed`, `newton_to_jm_geodesic`, `jm_geodesic_to_newton`:
  JM conformal factor $2 \max(E - V(q), 0)$, JM speed, and both directions of the
  Jacobi-Maupertuis principle via Maupertuis arc-length reparameterization.
- `nbodyForce`, `nbody_ode_scaling`, `nbodyJMIntegrand`, `nbodyJMIntegrand_smul`:
  Newtonian $N$-body force, space-time scaling $q(t) \mapsto \lambda q(\lambda^{-3/2} t)$ with
  $E \mapsto E / \lambda$, and JM metric scaling symmetry.
- `hillRegion`, `hillBoundary`, `hillRegion_eq_univ_of_nonneg`,
  `hillBoundary_eq_empty_of_nonneg`, `hillBoundary_nonempty_of_neg`:
  Hill region and Hill boundary $\partial M_E$ across energy regimes.
- `JMPath`, `jmPathLength`, `exists_jmPath`, `jmPseudoDist`, `JMConfig`,
  `jmHillPseudoMetricSpace`, `JMQuotient`, `JMSpace`, `toJMSpace`, `hillBoundaryPoint`,
  `toJMSpace_eq_hillBoundaryPoint`:
  piecewise-$C^1$ paths, path-connectedness, JM pseudometric, metric completion $(M_E, d_E)$,
  and collapse of $\partial M_E$ to a single point for $E < 0$.

## Source correspondence

From `DiameterL.tex` (proving all results under standard Lean
axioms):
- **Section 1.1**: `hillRegion_eq_univ_of_nonneg`, `hillBoundary_eq_empty_of_nonneg`,
  `hillBoundary_nonempty_of_neg`, `toJMSpace_eq_hillBoundaryPoint`.
- **Section 2, Definition 2.1 & Theorem 2.1**:
  `jmConformalFactor`, `jmSpeed`, `newton_to_jm_geodesic`, `jm_geodesic_to_newton`.
- **Section 2.1**: `hillRegion`, `hillBoundary`, `nbodyJMIntegrand`, `JMQuotient`, `JMSpace`,
  `toJMSpace`.
- **Section 2.2**: `nbodyForce`, `nbody_ode_scaling`, `nbodyJMIntegrand_smul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_05563

open scoped InnerProductSpace

/-! ### Jacobi-Maupertuis metric and Jacobi-Maupertuis principle -/

section JMPrinciple

/-- Conformal factor $2 \max(E - V(q), 0)$ of the Jacobi-Maupertuis metric at energy $E$. -/
def jmConformalFactor {F : Type*} (V : F → ℝ) (energy : ℝ) (q : F) : ℝ :=
  2 * max (energy - V q) 0

/-- Definitional equality for `jmConformalFactor`. -/
lemma jmConformalFactor_def {F : Type*} (V : F → ℝ) (energy : ℝ) (q : F) :
    jmConformalFactor V energy q = 2 * max (energy - V q) 0 :=
  rfl

lemma jmConformalFactor_nonneg {F : Type*} (V : F → ℝ) (energy : ℝ) (q : F) :
    0 ≤ jmConformalFactor V energy q :=
  mul_nonneg (by norm_num) (le_max_right _ _)

@[simp]
lemma jmConformalFactor_of_le {F : Type*} {V : F → ℝ} {energy : ℝ} {q : F} (hq : energy ≤ V q) :
    jmConformalFactor V energy q = 0 := by
  rw [jmConformalFactor_def, max_eq_right (sub_nonpos.mpr hq), mul_zero]

lemma jmConformalFactor_of_lt {F : Type*} {V : F → ℝ} {energy : ℝ} {q : F} (hq : V q < energy) :
    jmConformalFactor V energy q = 2 * (energy - V q) := by
  rw [jmConformalFactor_def, max_eq_left (sub_nonneg.mpr hq.le)]

/-- Jacobi-Maupertuis speed $\sqrt{2 \max(E - V(q), 0)} \|v\|$ of a tangent vector $(q, v)$. -/
noncomputable def jmSpeed {F : Type*} [NormedAddCommGroup F] (V : F → ℝ) (energy : ℝ)
    (q v : F) : ℝ :=
  Real.sqrt (jmConformalFactor V energy q) * ‖v‖

/-- Definitional equality for `jmSpeed`. -/
lemma jmSpeed_def {F : Type*} [NormedAddCommGroup F] (V : F → ℝ) (energy : ℝ) (q v : F) :
    jmSpeed V energy q v = Real.sqrt (jmConformalFactor V energy q) * ‖v‖ :=
  rfl

lemma jmSpeed_nonneg {F : Type*} [NormedAddCommGroup F] (V : F → ℝ) (energy : ℝ) (q v : F) :
    0 ≤ jmSpeed V energy q v :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

@[simp]
lemma jmSpeed_zero_vel {F : Type*} [NormedAddCommGroup F] (V : F → ℝ) (energy : ℝ) (q : F) :
    jmSpeed V energy q 0 = 0 := by
  simp [jmSpeed_def]

@[simp]
lemma jmSpeed_neg_vel {F : Type*} [NormedAddCommGroup F] (V : F → ℝ) (energy : ℝ) (q v : F) :
    jmSpeed V energy q (-v) = jmSpeed V energy q v := by
  simp [jmSpeed_def]

@[simp]
lemma jmSpeed_of_le {F : Type*} [NormedAddCommGroup F] {V : F → ℝ} {energy : ℝ} {q : F}
    (hq : energy ≤ V q) (v : F) :
    jmSpeed V energy q v = 0 := by
  simp [jmSpeed_def, hq]

lemma jmSpeed_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (V : F → ℝ)
    (energy : ℝ) (q : F) (c : ℝ) (v : F) :
    jmSpeed V energy q (c • v) = |c| * jmSpeed V energy q v := by
  rw [jmSpeed_def, jmSpeed_def, norm_smul, Real.norm_eq_abs]
  ring

private lemma exists_reparam_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo a b)) (hf_pos : ∀ t ∈ Set.Ioo a b, 0 < f t) :
    ∃ (u₀ u₁ : ℝ) (τ : ℝ → ℝ), u₀ < u₁ ∧
      ∀ u ∈ Set.Ioo u₀ u₁, τ u ∈ Set.Ioo a b ∧ HasDerivAt τ (f (τ u))⁻¹ u := by
  set t₁ : ℝ := a + (b - a) / 4
  set t₂ : ℝ := b - (b - a) / 4
  have ht₁_mem : t₁ ∈ Set.Ioo a b := by dsimp [t₁]; exact ⟨by linarith, by linarith⟩
  have ht₂_mem : t₂ ∈ Set.Ioo a b := by dsimp [t₂]; exact ⟨by linarith, by linarith⟩
  have ht₁₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ioo a b :=
    fun t ht ↦ ⟨by linarith [ht₁_mem.1, ht.1], by linarith [ht₂_mem.2, ht.2]⟩
  let s : ℝ → ℝ := fun t ↦ ∫ x in t₁..t, f x
  have hs_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt s (f t) t := by
    intro t ht
    have hsub_uicc : Set.uIcc t₁ t ⊆ Set.Ioo a b := by
      intro x hx
      rcases Set.mem_uIcc.mp hx with h | h
      · exact ⟨by linarith [ht₁_mem.1, h.1], by linarith [ht.2, h.2]⟩
      · exact ⟨by linarith [ht.1, h.1], by linarith [ht₁_mem.2, h.2]⟩
    have hint : IntervalIntegrable f MeasureTheory.volume t₁ t :=
      (hf_cont.mono hsub_uicc).intervalIntegrable
    have hcontAt : ContinuousAt f t := hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht)
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) hcontAt
  have hs_diff : DifferentiableOn ℝ s (Set.Ioo a b) :=
    fun t ht ↦ (hs_deriv t ht).differentiableAt.differentiableWithinAt
  have hs_mono : StrictMonoOn s (Set.Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hs_diff.continuousOn fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [(hs_deriv t ht).deriv]
    exact hf_pos t ht
  have hs_mono_icc : StrictMonoOn s (Set.Icc t₁ t₂) := hs_mono.mono hsub
  have hs_cont_icc : ContinuousOn s (Set.Icc t₁ t₂) := hs_diff.continuousOn.mono hsub
  have hex : ∀ u ∈ Set.Ioo (s t₁) (s t₂), ∃ t ∈ Set.Icc t₁ t₂, s t = u :=
    fun u hu ↦ intermediate_value_Icc ht₁₂.le hs_cont_icc ⟨hu.1.le, hu.2.le⟩
  choose τ hτ_mem hτ_eq using fun u (hu : u ∈ Set.Ioo (s t₁) (s t₂)) ↦ hex u hu
  let τExt : ℝ → ℝ := fun u ↦ if hu : u ∈ Set.Ioo (s t₁) (s t₂) then τ u hu else t₁
  have hτExt_icc : ∀ {y}, y ∈ Set.Ioo (s t₁) (s t₂) → τExt y ∈ Set.Icc t₁ t₂ := by
    intro y hy
    dsimp [τExt]
    split_ifs
    exact hτ_mem y hy
  have hτExt_eq : ∀ {y}, y ∈ Set.Ioo (s t₁) (s t₂) → s (τExt y) = y := by
    intro y hy
    dsimp [τExt]
    split_ifs
    exact hτ_eq y hy
  refine ⟨s t₁, s t₂, τExt, hs_mono_icc ⟨le_rfl, ht₁₂.le⟩ ⟨ht₁₂.le, le_rfl⟩ ht₁₂, ?_⟩
  intro u hu
  have hτu_ioo : τExt u ∈ Set.Ioo a b := hsub (hτExt_icc hu)
  have hsτu : s (τExt u) = u := hτExt_eq hu
  refine ⟨hτu_ioo, ?_⟩
  have hcont_τ : ContinuousAt τExt u := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo (τExt u) hτu_ioo
    set r := min (ε / 2) (δ₀ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ₀)
    have hlo_mem : τExt u - r ∈ Set.Ioo a b := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
      linarith [min_le_right (ε / 2) (δ₀ / 2)])
    have hhi_mem : τExt u + r ∈ Set.Ioo a b := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
      linarith [min_le_right (ε / 2) (δ₀ / 2)])
    have hslo : s (τExt u - r) < u :=
      calc s (τExt u - r) < s (τExt u) := hs_mono hlo_mem hτu_ioo (by linarith)
        _ = u := hsτu
    have hshi : u < s (τExt u + r) :=
      calc u = s (τExt u) := hsτu.symm
        _ < s (τExt u + r) := hs_mono hτu_ioo hhi_mem (by linarith)
    set δ := min (min (u - s (τExt u - r)) (s (τExt u + r) - u))
      (min (u - s t₁) (s t₂ - u))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min (sub_pos.mpr hslo) (sub_pos.mpr hshi))
        (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))
    refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy ⊢
    have hy_ioo : y ∈ Set.Ioo (s t₁) (s t₂) := ⟨by
      linarith [min_le_right (min (u - s (τExt u - r)) (s (τExt u + r) - u))
        (min (u - s t₁) (s t₂ - u)), min_le_left (u - s t₁) (s t₂ - u)], by
      linarith [min_le_right (min (u - s (τExt u - r)) (s (τExt u + r) - u))
        (min (u - s t₁) (s t₂ - u)), min_le_right (u - s t₁) (s t₂ - u)]⟩
    have hτy_ioo : τExt y ∈ Set.Ioo a b := hsub (hτExt_icc hy_ioo)
    have hsτy : s (τExt y) = y := hτExt_eq hy_ioo
    have h1 : s (τExt u - r) < s (τExt y) := by
      rw [hsτy]
      linarith [min_le_left (min (u - s (τExt u - r)) (s (τExt u + r) - u))
        (min (u - s t₁) (s t₂ - u)), min_le_left (u - s (τExt u - r)) (s (τExt u + r) - u)]
    have h2 : s (τExt y) < s (τExt u + r) := by
      rw [hsτy]
      linarith [min_le_left (min (u - s (τExt u - r)) (s (τExt u + r) - u))
        (min (u - s t₁) (s t₂ - u)), min_le_right (u - s (τExt u - r)) (s (τExt u + r) - u)]
    have hlo_lt : τExt u - r < τExt y := by
      by_contra hle
      exact not_lt_of_ge (hs_mono.monotoneOn hτy_ioo hlo_mem (not_lt.mp hle)) h1
    have hhi_lt : τExt y < τExt u + r := by
      by_contra hle
      exact not_lt_of_ge (hs_mono.monotoneOn hhi_mem hτy_ioo (not_lt.mp hle)) h2
    exact ⟨by linarith [min_le_left (ε / 2) (δ₀ / 2)], by linarith [min_le_left (ε / 2) (δ₀ / 2)]⟩
  have hleft : ∀ᶠ y in nhds u, s (τExt y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
    exact hτExt_eq hy
  exact (hs_deriv (τExt u) hτu_ioo).of_local_left_inverse hcont_τ (hf_pos _ hτu_ioo).ne' hleft

/-- **Jacobi-Maupertuis principle (Newton $\to$ JM geodesic)**: away from brake points
($V(q(t)) < E$), any energy-$E$ solution $q(t)$ to Newton's equations $\ddot{q} = -\nabla V(q)$
admits an arc-length reparameterization $\tilde{q}(u) = q(\tau(u))$ on a nondegenerate open
interval $(u_0, u_1)$ that moves at unit JM speed and solves the JM geodesic equation
$\frac{d}{du}\bigl(2(E - V(\tilde{q})) \tilde{q}'\bigr) = -\|\tilde{q}'\|^2 \nabla V(\tilde{q})$. -/
theorem newton_to_jm_geodesic {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {V : F → ℝ} {gradV : F → F}
    (hgrad : ∀ x, HasGradientAt V (gradV x) x) {a b : ℝ} (hab : a < b)
    {q q' : ℝ → F} {energy : ℝ}
    (hq : ∀ t ∈ Set.Ioo a b, HasDerivAt q (q' t) t)
    (hq' : ∀ t ∈ Set.Ioo a b, HasDerivAt q' (-gradV (q t)) t)
    (henergy : ∀ t ∈ Set.Ioo a b, (1 / 2 : ℝ) * ‖q' t‖ ^ 2 + V (q t) = energy)
    (hnobrake : ∀ t ∈ Set.Ioo a b, V (q t) < energy) :
    ∃ (u₀ u₁ : ℝ) (qtilde qtilde' : ℝ → F), u₀ < u₁ ∧
      ∀ u ∈ Set.Ioo u₀ u₁,
        HasDerivAt qtilde (qtilde' u) u ∧
        V (qtilde u) < energy ∧
        jmSpeed V energy (qtilde u) (qtilde' u) = 1 ∧
        HasDerivAt (fun s ↦ (2 * (energy - V (qtilde s))) • qtilde' s)
          (-‖qtilde' u‖ ^ 2 • gradV (qtilde u)) u := by
  let c : ℝ → ℝ := fun t ↦ 2 * (energy - V (q t))
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt
  have hq_cont : ContinuousOn q (Set.Ioo a b) :=
    fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt
  have hc_cont : ContinuousOn c (Set.Ioo a b) :=
    continuousOn_const.mul (continuousOn_const.sub (hV_cont.comp_continuousOn hq_cont))
  have hc_pos : ∀ t ∈ Set.Ioo a b, 0 < c t :=
    fun t ht ↦ mul_pos (by norm_num) (sub_pos.mpr (hnobrake t ht))
  obtain ⟨u₀, u₁, τ, hu₀₁, hτ⟩ := exists_reparam_Ioo hab hc_cont hc_pos
  let qtilde : ℝ → F := fun u ↦ q (τ u)
  let qtilde' : ℝ → F := fun u ↦ (c (τ u))⁻¹ • q' (τ u)
  refine ⟨u₀, u₁, qtilde, qtilde', hu₀₁, fun u hu ↦ ?_⟩
  obtain ⟨hτ_mem, hτ_deriv⟩ := hτ u hu
  have hc_t : 0 < c (τ u) := hc_pos (τ u) hτ_mem
  have hnorm_sq : ‖q' (τ u)‖ ^ 2 = c (τ u) := by
    have he := henergy (τ u) hτ_mem
    dsimp [c]
    linarith
  have hnorm_eq : ‖q' (τ u)‖ = Real.sqrt (c (τ u)) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hspeed : jmSpeed V energy (qtilde u) (qtilde' u) = 1 := by
    rw [jmSpeed_def, jmConformalFactor_of_lt (hnobrake (τ u) hτ_mem)]
    dsimp [qtilde, qtilde', c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_t), hnorm_eq]
    have hsq : Real.sqrt (2 * (energy - V (q (τ u)))) *
        Real.sqrt (2 * (energy - V (q (τ u)))) = 2 * (energy - V (q (τ u))) :=
      Real.mul_self_sqrt hc_t.le
    calc Real.sqrt (2 * (energy - V (q (τ u)))) *
          ((2 * (energy - V (q (τ u))))⁻¹ * Real.sqrt (2 * (energy - V (q (τ u)))))
        = (Real.sqrt (2 * (energy - V (q (τ u)))) * Real.sqrt (2 * (energy - V (q (τ u))))) *
            (2 * (energy - V (q (τ u))))⁻¹ := by ring
      _ = (2 * (energy - V (q (τ u)))) * (2 * (energy - V (q (τ u))))⁻¹ := by rw [hsq]
      _ = 1 := mul_inv_cancel₀ hc_t.ne'
  have hqtilde_deriv : HasDerivAt qtilde (qtilde' u) u := by
    have hcomp := (hq (τ u) hτ_mem).scomp u hτ_deriv
    simpa [Function.comp_def, qtilde, qtilde'] using hcomp
  have hmom_eq : ∀ w ∈ Set.Ioo u₀ u₁,
      (2 * (energy - V (qtilde w))) • qtilde' w = q' (τ w) := by
    intro w hw
    have hc_w : c (τ w) ≠ 0 := (hc_pos (τ w) (hτ w hw).1).ne'
    dsimp [qtilde, qtilde', c]
    rw [smul_smul, mul_inv_cancel₀ hc_w, one_smul]
  have hcomp_q' : HasDerivAt (fun w ↦ q' (τ w)) ((c (τ u))⁻¹ • (-gradV (q (τ u)))) u :=
    (hq' (τ u) hτ_mem).scomp u hτ_deriv
  have hnorm_qtilde' : -‖qtilde' u‖ ^ 2 • gradV (qtilde u) =
      (c (τ u))⁻¹ • (-gradV (q (τ u))) := by
    dsimp [qtilde, qtilde']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_t), mul_pow, hnorm_sq,
      sq, mul_assoc, inv_mul_cancel₀ hc_t.ne', mul_one, neg_smul, smul_neg]
  have hgeo_deriv : HasDerivAt (fun s ↦ (2 * (energy - V (qtilde s))) • qtilde' s)
      (-‖qtilde' u‖ ^ 2 • gradV (qtilde u)) u := by
    rw [hnorm_qtilde']
    exact hcomp_q'.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hmom_eq)
  exact ⟨hqtilde_deriv, hnobrake (τ u) hτ_mem, hspeed, hgeo_deriv⟩

/-- **Jacobi-Maupertuis principle (JM geodesic $\to$ Newton)**: away from brake points
($V(\tilde{q}(s)) < E$), any unit-speed JM geodesic $\tilde{q}(s)$ satisfying
$\frac{d}{ds}\bigl(2(E - V(\tilde{q})) \tilde{q}'\bigr) = -\|\tilde{q}'\|^2 \nabla V(\tilde{q})$
reparameterizes to an energy-$E$ solution $q(t)$ to Newton's equations $\ddot{q} = -\nabla V(q)$. -/
theorem jm_geodesic_to_newton {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {V : F → ℝ} {gradV : F → F}
    (hgrad : ∀ x, HasGradientAt V (gradV x) x) {a b : ℝ} (hab : a < b)
    {qtilde qtilde' : ℝ → F} {energy : ℝ}
    (hqtilde : ∀ s ∈ Set.Ioo a b, HasDerivAt qtilde (qtilde' s) s)
    (hnobrake : ∀ s ∈ Set.Ioo a b, V (qtilde s) < energy)
    (hspeed : ∀ s ∈ Set.Ioo a b, jmSpeed V energy (qtilde s) (qtilde' s) = 1)
    (hgeo : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun σ ↦ (2 * (energy - V (qtilde σ))) • qtilde' σ)
        (-‖qtilde' s‖ ^ 2 • gradV (qtilde s)) s) :
    ∃ (t₀ t₁ : ℝ) (q q' : ℝ → F), t₀ < t₁ ∧
      ∀ t ∈ Set.Ioo t₀ t₁,
        HasDerivAt q (q' t) t ∧
        HasDerivAt q' (-gradV (q t)) t ∧
        (1 / 2 : ℝ) * ‖q' t‖ ^ 2 + V (q t) = energy := by
  let f : ℝ → ℝ := fun s ↦ (2 * (energy - V (qtilde s)))⁻¹
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt
  have hqt_cont : ContinuousOn qtilde (Set.Ioo a b) :=
    fun s hs ↦ (hqtilde s hs).continuousAt.continuousWithinAt
  have hc_pos : ∀ s ∈ Set.Ioo a b, 0 < 2 * (energy - V (qtilde s)) :=
    fun s hs ↦ mul_pos (by norm_num) (sub_pos.mpr (hnobrake s hs))
  have hf_cont : ContinuousOn f (Set.Ioo a b) := by
    refine ContinuousOn.inv₀ ?_ (fun s hs ↦ (hc_pos s hs).ne')
    exact continuousOn_const.mul (continuousOn_const.sub (hV_cont.comp_continuousOn hqt_cont))
  have hf_pos : ∀ s ∈ Set.Ioo a b, 0 < f s := fun s hs ↦ inv_pos.mpr (hc_pos s hs)
  obtain ⟨t₀, t₁, σ, ht₀₁, hσ⟩ := exists_reparam_Ioo hab hf_cont hf_pos
  let q : ℝ → F := fun t ↦ qtilde (σ t)
  let q' : ℝ → F := fun t ↦ (2 * (energy - V (qtilde (σ t)))) • qtilde' (σ t)
  refine ⟨t₀, t₁, q, q', ht₀₁, fun t ht ↦ ?_⟩
  obtain ⟨hσ_mem, hσ_deriv_raw⟩ := hσ t ht
  have hσ_deriv : HasDerivAt σ (2 * (energy - V (qtilde (σ t)))) t := by
    simpa [f] using hσ_deriv_raw
  have hc_s : 0 < 2 * (energy - V (qtilde (σ t))) := hc_pos (σ t) hσ_mem
  have hsp := hspeed (σ t) hσ_mem
  rw [jmSpeed_def, jmConformalFactor_of_lt (hnobrake (σ t) hσ_mem)] at hsp
  have hprod_sq : (2 * (energy - V (qtilde (σ t)))) * ‖qtilde' (σ t)‖ ^ 2 = 1 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsp
    rw [mul_pow, Real.sq_sqrt hc_s.le, one_pow] at hsq
    exact hsq
  have hq_deriv : HasDerivAt q (q' t) t := by
    have hcomp := (hqtilde (σ t) hσ_mem).scomp t hσ_deriv
    simpa [Function.comp_def, q, q'] using hcomp
  have hcomp_geo := (hgeo (σ t) hσ_mem).scomp t hσ_deriv
  have hacc_vec : (2 * (energy - V (qtilde (σ t)))) •
      (-‖qtilde' (σ t)‖ ^ 2 • gradV (qtilde (σ t))) = -gradV (q t) := by
    dsimp [q]
    rw [smul_smul, mul_neg, hprod_sq, neg_one_smul]
  have hq'_deriv : HasDerivAt q' (-gradV (q t)) t := by
    rw [← hacc_vec]
    exact hcomp_geo
  have henergy : (1 / 2 : ℝ) * ‖q' t‖ ^ 2 + V (q t) = energy := by
    dsimp [q, q']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_s, mul_pow]
    calc (1 / 2 : ℝ) * ((2 * (energy - V (qtilde (σ t)))) ^ 2 * ‖qtilde' (σ t)‖ ^ 2) +
          V (qtilde (σ t))
        = (1 / 2 : ℝ) * (2 * (energy - V (qtilde (σ t)))) *
            ((2 * (energy - V (qtilde (σ t)))) * ‖qtilde' (σ t)‖ ^ 2) + V (qtilde (σ t)) := by
          ring
      _ = (1 / 2 : ℝ) * (2 * (energy - V (qtilde (σ t)))) * 1 + V (qtilde (σ t)) := by
          rw [hprod_sq]
      _ = energy := by ring
  exact ⟨hq_deriv, hq'_deriv, henergy⟩

end JMPrinciple

/-! ### N-Body gravitational force and scaling normalization -/

section NBodyScaling

variable {N : ℕ} {E : Type*}

/-- Newtonian gravitational acceleration/force per unit mass on body $a$:
$F_a(q) = G \sum_{b \ne a} \frac{m_b}{\|q_b - q_a\|^3} (q_b - q_a)$. -/
noncomputable def nbodyForce [NormedAddCommGroup E] [Module ℝ E] (G : ℝ) (m : Fin N → ℝ)
    (q : Fin N → E) (a : Fin N) : E :=
  G • ∑ b ∈ Finset.univ.erase a, (m b / ‖q b - q a‖ ^ 3) • (q b - q a)

/-- Definitional equality for `nbodyForce`. -/
lemma nbodyForce_def [NormedAddCommGroup E] [Module ℝ E] (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    nbodyForce G m q =
      fun a ↦ G • ∑ b ∈ Finset.univ.erase a, (m b / ‖q b - q a‖ ^ 3) • (q b - q a) :=
  rfl

lemma nbodyForce_eq_smul_newtonianGrad [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (q : Fin N → E) :
    nbodyForce G m q = G • Dynamics.newtonianGrad m q := by
  ext a
  rw [nbodyForce_def, Pi.smul_apply, Dynamics.newtonianGrad_apply]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [norm_sub_rev]

/-- Degree $-2$ homogeneity of `nbodyForce` under positive spatial dilations $q \mapsto r q$. -/
theorem nbodyForce_smul [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    nbodyForce G m (r • q) = (r ^ 2)⁻¹ • nbodyForce G m q := by
  rw [nbodyForce_eq_smul_newtonianGrad, nbodyForce_eq_smul_newtonianGrad,
    Dynamics.newtonianGrad_smul hr, smul_comm]

/-- **$N$-body ODE scaling symmetry**: if $q(t)$ is a collision-free solution to Newton's
equations $\ddot{q} = F(q)$ of total energy $E$, then for any $\lambda > 0$ the rescaled curve
$q_\lambda(t) = \lambda q(\lambda^{-3/2} t)$ is a collision-free solution to Newton's equations
of total energy $E / \lambda$. -/
theorem nbody_ode_scaling [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {q v : ℝ → Fin N → E} {energy lam : ℝ} (hlam : 0 < lam)
    (hcf : ∀ t, Dynamics.IsCollisionFree (q t))
    (hq : ∀ t a, HasDerivAt (fun τ ↦ q τ a) (v t a) t)
    (hv : ∀ t a, HasDerivAt (fun τ ↦ v τ a) (nbodyForce G m (q t) a) t)
    (henergy : ∀ t, totalEnergy G m (q t) (v t) = energy) :
    let qScaled : ℝ → Fin N → E := fun t ↦ lam • q (lam ^ (-(3 / 2 : ℝ)) * t)
    let vScaled : ℝ → Fin N → E :=
      fun t ↦ lam ^ (-(1 / 2 : ℝ)) • v (lam ^ (-(3 / 2 : ℝ)) * t)
    ∀ t,
      Dynamics.IsCollisionFree (qScaled t) ∧
      (∀ a, HasDerivAt (fun τ ↦ qScaled τ a) (vScaled t a) t) ∧
      (∀ a, HasDerivAt (fun τ ↦ vScaled τ a) (nbodyForce G m (qScaled t) a) t) ∧
      totalEnergy G m (qScaled t) (vScaled t) = energy / lam := by
  intro qScaled vScaled t
  have hcf_scaled : Dynamics.IsCollisionFree (qScaled t) :=
    (Dynamics.isCollisionFree_smul_iff hlam.ne').mpr (hcf _)
  have hlin : HasDerivAt (fun τ : ℝ ↦ lam ^ (-(3 / 2 : ℝ)) * τ) (lam ^ (-(3 / 2 : ℝ))) t := by
    simpa using (hasDerivAt_id t).const_mul (lam ^ (-(3 / 2 : ℝ)))
  have hexp1 : lam * lam ^ (-(3 / 2 : ℝ)) = lam ^ (-(1 / 2 : ℝ)) := by
    calc lam * lam ^ (-(3 / 2 : ℝ))
        = lam ^ (1 : ℝ) * lam ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = lam ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hlam _ _).symm
      _ = lam ^ (-(1 / 2 : ℝ)) := by norm_num
  have hexp2 : lam ^ (-(1 / 2 : ℝ)) * lam ^ (-(3 / 2 : ℝ)) = (lam ^ 2)⁻¹ := by
    rw [← Real.rpow_add hlam]
    have hneg2 : -(1 / 2 : ℝ) + -(3 / 2 : ℝ) = -(2 : ℝ) := by norm_num
    rw [hneg2, Real.rpow_neg hlam.le, Real.rpow_two]
  have hq_scaled : ∀ a, HasDerivAt (fun τ ↦ qScaled τ a) (vScaled t a) t := by
    intro a
    have hcomp := (hq (lam ^ (-(3 / 2 : ℝ)) * t) a).scomp t hlin
    convert hcomp.const_smul lam using 1
    · ext τ
      simp [qScaled]
    · simp [vScaled, smul_smul, hexp1]
  have hv_scaled : ∀ a, HasDerivAt (fun τ ↦ vScaled τ a) (nbodyForce G m (qScaled t) a) t := by
    intro a
    have hcomp := (hv (lam ^ (-(3 / 2 : ℝ)) * t) a).scomp t hlin
    convert hcomp.const_smul (lam ^ (-(1 / 2 : ℝ))) using 1
    · ext τ
      simp [vScaled]
    · simp only [qScaled, nbodyForce_smul hlam, Pi.smul_apply, smul_smul, hexp2]
  have henergy_scaled : totalEnergy G m (qScaled t) (vScaled t) = energy / lam := by
    rw [totalEnergy_def, kineticEnergy_smul, gravPotential_smul hlam]
    have hsq_half : (lam ^ (-(1 / 2 : ℝ))) ^ 2 = lam⁻¹ := by
      rw [sq, ← Real.rpow_add hlam]
      have hneg1 : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
      rw [hneg1, Real.rpow_neg_one]
    rw [hsq_half, ← mul_sub, ← totalEnergy_def, henergy, div_eq_mul_inv, mul_comm]
  exact ⟨hcf_scaled, hq_scaled, hv_scaled, henergy_scaled⟩

/-- Jacobi-Maupertuis arc-length integrand $\sqrt{2 \max(U(q) + E, 0)} \|v\|_M$ for the
$N$-body problem at energy $E$. -/
noncomputable def nbodyJMIntegrand [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (energy : ℝ) (q v : Fin N → E) : ℝ :=
  Real.sqrt (2 * max (gravPotential G m q + energy) 0) * Dynamics.massNorm m v

/-- Definitional equality for `nbodyJMIntegrand`. -/
lemma nbodyJMIntegrand_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (energy : ℝ) (q v : Fin N → E) :
    nbodyJMIntegrand G m energy q v =
      Real.sqrt (2 * max (gravPotential G m q + energy) 0) * Dynamics.massNorm m v :=
  rfl

lemma nbodyJMIntegrand_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (energy : ℝ) (q v : Fin N → E) :
    0 ≤ nbodyJMIntegrand G m energy q v :=
  mul_nonneg (Real.sqrt_nonneg _) (Dynamics.massNorm_nonneg m v)

@[simp]
lemma nbodyJMIntegrand_zero_vel [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (energy : ℝ) (q : Fin N → E) :
    nbodyJMIntegrand G m energy q 0 = 0 := by
  simp [nbodyJMIntegrand_def]

@[simp]
lemma nbodyJMIntegrand_neg_vel [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (energy : ℝ) (q v : Fin N → E) :
    nbodyJMIntegrand G m energy q (-v) = nbodyJMIntegrand G m energy q v := by
  simp [nbodyJMIntegrand_def]

lemma nbodyJMIntegrand_smul_vel [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (energy : ℝ) (q : Fin N → E) (c : ℝ) (v : Fin N → E) :
    nbodyJMIntegrand G m energy q (c • v) = |c| * nbodyJMIntegrand G m energy q v := by
  rw [nbodyJMIntegrand_def, nbodyJMIntegrand_def, Dynamics.massNorm_smul]
  ring

lemma nbodyJMIntegrand_of_le [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) {energy : ℝ} {q : Fin N → E} (hq : gravPotential G m q + energy ≤ 0)
    (v : Fin N → E) :
    nbodyJMIntegrand G m energy q v = 0 := by
  rw [nbodyJMIntegrand_def, max_eq_right hq, mul_zero, Real.sqrt_zero, zero_mul]

/-- **Metric scaling symmetry**: substituting $q = \lambda Q$ rescales the JM metric at energy
$E / \lambda$ by $\lambda^{1/2}$ times the JM metric at energy $E$. -/
theorem nbodyJMIntegrand_smul [NormedAddCommGroup E] [InnerProductSpace ℝ E] {lam : ℝ}
    (hlam : 0 < lam) (G : ℝ) (m : Fin N → ℝ) (energy : ℝ) (q v : Fin N → E) :
    nbodyJMIntegrand G m (energy / lam) (lam • q) (lam • v) =
      Real.sqrt lam * nbodyJMIntegrand G m energy q v := by
  rw [nbodyJMIntegrand_def, nbodyJMIntegrand_def, gravPotential_smul hlam,
    Dynamics.massNorm_smul, abs_of_pos hlam]
  have hsum : lam⁻¹ * gravPotential G m q + energy / lam =
      lam⁻¹ * (gravPotential G m q + energy) := by rw [div_eq_mul_inv]; ring
  have hmax : max (lam⁻¹ * (gravPotential G m q + energy)) 0 =
      lam⁻¹ * max (gravPotential G m q + energy) 0 := by
    conv_lhs => rw [← mul_zero lam⁻¹]
    exact (mul_max_of_nonneg _ _ (inv_nonneg.mpr hlam.le)).symm
  have hmul : 2 * (lam⁻¹ * max (gravPotential G m q + energy) 0) =
      lam⁻¹ * (2 * max (gravPotential G m q + energy) 0) := by ring
  have hsqrt_cancel : Real.sqrt lam⁻¹ * lam = Real.sqrt lam := by
    rw [Real.sqrt_inv, inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hlam).ne',
      Real.mul_self_sqrt hlam.le]
  rw [hsum, hmax, hmul, Real.sqrt_mul (inv_nonneg.mpr hlam.le)]
  linear_combination (Real.sqrt (2 * max (gravPotential G m q + energy) 0) *
    Dynamics.massNorm m v) * hsqrt_cancel

end NBodyScaling

/-! ### Hill region, Hill boundary, admissible JM paths, and metric space $(M_E, d_E)$ -/

section HillMetricSpace

variable {N : ℕ} {E : Type*}

/-- The Hill region $\{q \in E^N \mid q \in \Delta \lor -E \le U(q)\}$ at energy $E$, including
the collision locus where $U = +\infty$. -/
def hillRegion [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) (energy : ℝ) :
    Set (Fin N → E) :=
  {q | ¬ Dynamics.IsCollisionFree q ∨ -energy ≤ gravPotential G m q}

@[simp]
lemma mem_hillRegion_iff [NormedAddCommGroup E] {G : ℝ} {m : Fin N → ℝ} {energy : ℝ}
    {q : Fin N → E} :
    q ∈ hillRegion G m energy ↔ ¬ Dynamics.IsCollisionFree q ∨ -energy ≤ gravPotential G m q :=
  Iff.rfl

/-- The Hill boundary $\partial M_E = \{q \in E^N \setminus \Delta \mid U(q) = -E\}$ where the
conformal factor vanishes away from collisions. -/
def hillBoundary [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) (energy : ℝ) :
    Set (Fin N → E) :=
  {q | Dynamics.IsCollisionFree q ∧ gravPotential G m q = -energy}

@[simp]
lemma mem_hillBoundary_iff [NormedAddCommGroup E] {G : ℝ} {m : Fin N → ℝ} {energy : ℝ}
    {q : Fin N → E} :
    q ∈ hillBoundary G m energy ↔ Dynamics.IsCollisionFree q ∧ gravPotential G m q = -energy :=
  Iff.rfl

lemma hillBoundary_subset_hillRegion [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) (energy : ℝ) :
    hillBoundary (E := E) G m energy ⊆ hillRegion (E := E) G m energy :=
  fun _ hq ↦ Or.inr hq.2.ge

/-- For $E \ge 0$, $N \ge 2$, $G > 0$, and positive masses, the Hill region is all of $E^N$. -/
theorem hillRegion_eq_univ_of_nonneg [NormedAddCommGroup E] (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {energy : ℝ} (henergy : 0 ≤ energy) :
    hillRegion (E := E) G m energy = Set.univ := by
  ext q
  simp only [mem_hillRegion_iff, Set.mem_univ, iff_true]
  by_cases hcf : Dynamics.IsCollisionFree q
  · right
    have hU := gravPotential_pos hG hm hN hcf
    linarith
  · exact Or.inl hcf

/-- For $E \ge 0$, $N \ge 2$, $G > 0$, and positive masses, the Hill boundary is empty. -/
theorem hillBoundary_eq_empty_of_nonneg [NormedAddCommGroup E] (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {energy : ℝ} (henergy : 0 ≤ energy) :
    hillBoundary (E := E) G m energy = ∅ := by
  ext q
  simp only [mem_hillBoundary_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hcf hU
  have hpos := gravPotential_pos hG hm hN hcf
  linarith

/-- In any nontrivial real vector space $E$, there exists a collision-free $N$-body
configuration $q_a = a \cdot v$. -/
theorem exists_isCollisionFree [AddCommGroup E] [Module ℝ E] [Nontrivial E] (N : ℕ) :
    ∃ q : Fin N → E, Dynamics.IsCollisionFree q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun a : Fin N ↦ (a.val : ℝ) • v, Dynamics.isCollisionFree_iff.mpr fun a b hab heq ↦ ?_⟩
  exact hab (Fin.ext (Nat.cast_injective (smul_left_injective ℝ hv heq)))

/-- For negative energy $E < 0$, $N \ge 2$, $G > 0$, positive masses, and nontrivial $E$, the
Hill boundary $\partial M_E$ is nonempty. -/
theorem hillBoundary_nonempty_of_neg [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) :
    (hillBoundary (E := E) G m energy).Nonempty := by
  obtain ⟨q₀, hq₀⟩ := exists_isCollisionFree (E := E) N
  have hU_pos : 0 < gravPotential G m q₀ := gravPotential_pos hG hm hN hq₀
  have he_pos : 0 < -energy := neg_pos.mpr henergy
  set r : ℝ := (-energy)⁻¹ * gravPotential G m q₀
  have hr_pos : 0 < r := mul_pos (inv_pos.mpr he_pos) hU_pos
  refine ⟨r • q₀, hq₀.smul hr_pos.ne', ?_⟩
  rw [gravPotential_smul hr_pos]
  dsimp [r]
  rw [mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ hU_pos.ne', mul_one]

/-- Admissible piecewise-$C^1$ path in the Hill region with interval-integrable JM speed. -/
structure JMPath [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ)
    (energy : ℝ) (p q : Fin N → E) where
  /-- Parameter interval endpoint $T \ge 0$. -/
  T : ℝ
  /-- Continuous curve $\gamma : [0, T] \to E^N$. -/
  γ : ℝ → Fin N → E
  /-- Piecewise velocity field $v : \mathbb{R} \to E^N$. -/
  v : ℝ → Fin N → E
  /-- Finite set of breakpoints in $(0, T)$ where $\gamma$ may fail to be differentiable. -/
  breakpoints : Finset ℝ
  hT : 0 ≤ T
  hcont : ContinuousOn γ (Set.Icc 0 T)
  hderiv : ∀ t ∈ Set.Ioo 0 T, t ∉ breakpoints → HasDerivAt γ (v t) t
  hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ hillRegion G m energy
  hint : IntervalIntegrable (fun t ↦ nbodyJMIntegrand G m energy (γ t) (v t))
    MeasureTheory.volume 0 T
  hsrc : γ 0 = p
  htgt : γ T = q

/-- Jacobi-Maupertuis arc length $\int_0^T \sqrt{2 \max(U(\gamma(t)) + E, 0)} \|v(t)\|_M \, dt$
of an admissible path. -/
noncomputable def jmPathLength [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p q : Fin N → E} (P : JMPath G m energy p q) : ℝ :=
  ∫ t in (0 : ℝ)..P.T, nbodyJMIntegrand G m energy (P.γ t) (P.v t)

lemma jmPathLength_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p q : Fin N → E} (P : JMPath G m energy p q) :
    jmPathLength P = ∫ t in (0 : ℝ)..P.T, nbodyJMIntegrand G m energy (P.γ t) (P.v t) :=
  rfl

lemma jmPathLength_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p q : Fin N → E} (P : JMPath G m energy p q) :
    0 ≤ jmPathLength P :=
  intervalIntegral.integral_nonneg P.hT fun _ _ ↦ nbodyJMIntegrand_nonneg G m energy _ _

private lemma ite_of_true {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_of_false {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma hasDerivAt_segment [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : Fin N → E)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • p + s • q) (q - p) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • p) ((-1 : ℝ) • p) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const p
  have h2 : HasDerivAt (fun s : ℝ ↦ s • q) ((1 : ℝ) • q) t :=
    (hasDerivAt_id t).smul_const q
  convert h1.add h2 using 1
  module

/-- Constant path at a point in the Hill region. -/
def JMPath.refl [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} {m : Fin N → ℝ}
    {energy : ℝ} {p : Fin N → E} (hp : p ∈ hillRegion G m energy) :
    JMPath G m energy p p where
  T := 0
  γ := fun _ ↦ p
  v := fun _ ↦ 0
  breakpoints := ∅
  hT := le_rfl
  hcont := continuousOn_const
  hderiv := fun t ht _ ↦ by simp at ht
  hmem := fun _ _ ↦ hp
  hint := by simp
  hsrc := rfl
  htgt := rfl

@[simp]
lemma jmPathLength_refl [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p : Fin N → E} (hp : p ∈ hillRegion G m energy) :
    jmPathLength (JMPath.refl hp) = 0 := by
  simp [jmPathLength_def, JMPath.refl]

/-- Time reversal of an admissible path in the Hill region. -/
noncomputable def JMPath.symm [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p q : Fin N → E} (P : JMPath G m energy p q) :
    JMPath G m energy q p where
  T := P.T
  γ := fun t ↦ P.γ (P.T - t)
  v := fun t ↦ -P.v (P.T - t)
  breakpoints := P.breakpoints.image (fun t ↦ P.T - t)
  hT := P.hT
  hcont := P.hcont.comp (continuous_const.sub continuous_id).continuousOn
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hderiv := by
    intro t ht hnot
    have ht' : P.T - t ∈ Set.Ioo 0 P.T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hnot' : P.T - t ∉ P.breakpoints := fun hmem ↦
      hnot (Finset.mem_image.mpr ⟨P.T - t, hmem, sub_sub_cancel P.T t⟩)
    have hcomp := (P.hderiv (P.T - t) ht' hnot').scomp t ((hasDerivAt_id t).const_sub P.T)
    simpa [Function.comp_def] using hcomp
  hmem := fun t ht ↦ P.hmem (P.T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hint := by
    have h1 := (P.hint.comp_sub_left P.T).symm
    simpa [Function.comp_def, nbodyJMIntegrand_neg_vel] using h1
  hsrc := by simp [P.htgt]
  htgt := by simp [P.hsrc]

@[simp]
lemma jmPathLength_symm [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p q : Fin N → E} (P : JMPath G m energy p q) :
    jmPathLength P.symm = jmPathLength P := by
  simp only [jmPathLength_def, JMPath.symm, nbodyJMIntegrand_neg_vel]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t ↦ nbodyJMIntegrand G m energy (P.γ t) (P.v t)) P.T (a := 0) (b := P.T)
  simpa using h

/-- Concatenation of two admissible paths in the Hill region. -/
noncomputable def JMPath.trans [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p q r : Fin N → E}
    (P₁ : JMPath G m energy p q) (P₂ : JMPath G m energy q r) :
    JMPath G m energy p r where
  T := P₁.T + P₂.T
  γ := fun t ↦ if t ≤ P₁.T then P₁.γ t else P₂.γ (t - P₁.T)
  v := fun t ↦ if t ≤ P₁.T then P₁.v t else P₂.v (t - P₁.T)
  breakpoints := insert P₁.T (P₁.breakpoints ∪ P₂.breakpoints.image (fun t ↦ P₁.T + t))
  hT := add_nonneg P₁.hT P₂.hT
  hcont := by
    have heq_cont : Set.EqOn
        (fun t ↦ if t ≤ P₁.T then P₁.γ t else P₂.γ (t - P₁.T))
        (fun t ↦ P₁.γ (min t P₁.T) + (P₂.γ (max (t - P₁.T) 0) - q))
        (Set.Icc 0 (P₁.T + P₂.T)) := by
      intro t _
      dsimp only
      by_cases hle : t ≤ P₁.T
      · rw [ite_of_true hle, min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), P₂.hsrc,
          sub_self, add_zero]
      · rw [ite_of_false hle, min_eq_right (le_of_not_ge hle),
          max_eq_left (sub_nonneg.mpr (le_of_not_ge hle)), P₁.htgt, add_sub_cancel]
    refine ContinuousOn.congr ?_ heq_cont
    have hc1 : ContinuousOn (fun t ↦ P₁.γ (min t P₁.T)) (Set.Icc 0 (P₁.T + P₂.T)) :=
      P₁.hcont.comp (continuous_id.min continuous_const).continuousOn
        fun t ht ↦ ⟨le_min ht.1 P₁.hT, min_le_right t P₁.T⟩
    have hc2 : ContinuousOn (fun t ↦ P₂.γ (max (t - P₁.T) 0)) (Set.Icc 0 (P₁.T + P₂.T)) :=
      P₂.hcont.comp ((continuous_id.sub continuous_const).max continuous_const).continuousOn
        fun t ht ↦ ⟨le_max_right _ _, max_le (by linarith [ht.2]) P₂.hT⟩
    exact hc1.add (hc2.sub continuousOn_const)
  hderiv := by
    intro t ht hnot
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or] at hnot
    obtain ⟨hne, hnot1, hnot2⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_of_true (le_of_lt hlt)]
      refine (P₁.hderiv t ⟨ht.1, hlt⟩ hnot1).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact ite_of_true (le_of_lt hs)
    · have ht2 : t - P₁.T ∈ Set.Ioo 0 P₂.T := ⟨by linarith, by linarith [ht.2]⟩
      have hnot2' : t - P₁.T ∉ P₂.breakpoints := fun hmem ↦
        hnot2 ⟨t - P₁.T, hmem, add_sub_cancel P₁.T t⟩
      have hsub : HasDerivAt (fun s : ℝ ↦ s - P₁.T) 1 t := by
        simpa using (hasDerivAt_id t).sub_const P₁.T
      have hd2 : HasDerivAt (fun s ↦ P₂.γ (s - P₁.T)) (P₂.v (t - P₁.T)) t := by
        simpa [Function.comp_def] using (P₂.hderiv (t - P₁.T) ht2 hnot2').scomp t hsub
      rw [ite_of_false (not_le.mpr hgt)]
      refine hd2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact ite_of_false (not_le.mpr hs)
  hmem := by
    intro t ht
    split_ifs with hle
    · exact P₁.hmem t ⟨ht.1, hle⟩
    · exact P₂.hmem (t - P₁.T) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
  hint := by
    refine P₁.hint.congr (fun t ht ↦ ?_) |>.trans ?_
    · rw [Set.uIoc_of_le P₁.hT] at ht
      simp only [ite_of_true ht.2]
    · have h2 : IntervalIntegrable (fun t ↦ nbodyJMIntegrand G m energy (P₂.γ (t - P₁.T))
          (P₂.v (t - P₁.T))) MeasureTheory.volume P₁.T (P₁.T + P₂.T) := by
        rw [add_comm P₁.T P₂.T]
        simpa using P₂.hint.comp_sub_right P₁.T
      refine h2.congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by linarith [P₂.hT])] at ht
      simp only [ite_of_false (not_le.mpr ht.1)]
  hsrc := by simp [P₁.hT, P₁.hsrc]
  htgt := by
    split_ifs with hle
    · have hT2 : P₂.T = 0 := le_antisymm (by linarith) P₂.hT
      rw [hT2, add_zero, P₁.htgt, ← P₂.hsrc, ← hT2, P₂.htgt]
    · simp [P₂.htgt]

lemma jmPathLength_trans [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p q r : Fin N → E}
    (P₁ : JMPath G m energy p q) (P₂ : JMPath G m energy q r) :
    jmPathLength (P₁.trans P₂) = jmPathLength P₁ + jmPathLength P₂ := by
  rw [jmPathLength_def, jmPathLength_def, jmPathLength_def]
  have hint1 : IntervalIntegrable
      (fun t ↦ nbodyJMIntegrand G m energy ((P₁.trans P₂).γ t) ((P₁.trans P₂).v t))
      MeasureTheory.volume 0 P₁.T := by
    refine P₁.hint.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le P₁.hT] at ht
    simp only [JMPath.trans, ite_of_true ht.2]
  have hint2 : IntervalIntegrable
      (fun t ↦ nbodyJMIntegrand G m energy ((P₁.trans P₂).γ t) ((P₁.trans P₂).v t))
      MeasureTheory.volume P₁.T (P₁.T + P₂.T) := by
    have h2 : IntervalIntegrable (fun t ↦ nbodyJMIntegrand G m energy (P₂.γ (t - P₁.T))
        (P₂.v (t - P₁.T))) MeasureTheory.volume P₁.T (P₁.T + P₂.T) := by
      rw [add_comm P₁.T P₂.T]
      simpa using P₂.hint.comp_sub_right P₁.T
    refine h2.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by linarith [P₂.hT])] at ht
    simp only [JMPath.trans, ite_of_false (not_le.mpr ht.1)]
  change ∫ t in (0 : ℝ)..(P₁.T + P₂.T), _ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le P₁.hT] at ht
    simp only [JMPath.trans, ite_of_true ht.2]
  · have hcongr : ∫ t in P₁.T..(P₁.T + P₂.T),
        nbodyJMIntegrand G m energy ((P₁.trans P₂).γ t) ((P₁.trans P₂).v t) =
        ∫ t in P₁.T..(P₁.T + P₂.T),
          nbodyJMIntegrand G m energy (P₂.γ (t - P₁.T)) (P₂.v (t - P₁.T)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by linarith [P₂.hT])] at ht
      simp only [JMPath.trans, ite_of_false (not_le.mpr ht.1)]
    rw [hcongr]
    have h := intervalIntegral.integral_comp_sub_right
      (fun t ↦ nbodyJMIntegrand G m energy (P₂.γ t) (P₂.v t)) P₁.T
      (a := P₁.T) (b := P₁.T + P₂.T)
    simpa using h

/-- Any path lying entirely on the Hill boundary $\partial M_E$ has zero JM length. -/
theorem jmPathLength_eq_zero_of_subset_hillBoundary [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : ℝ} {m : Fin N → ℝ} {energy : ℝ} {p q : Fin N → E}
    (P : JMPath G m energy p q) (hbd : ∀ t ∈ Set.Icc 0 P.T, P.γ t ∈ hillBoundary G m energy) :
    jmPathLength P = 0 := by
  rw [jmPathLength_def]
  have hzero : ∫ t in (0 : ℝ)..P.T, (0 : ℝ) =
      ∫ t in (0 : ℝ)..P.T, nbodyJMIntegrand G m energy (P.γ t) (P.v t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le P.hT] at ht
    have hU := (hbd t ht).2
    symm
    exact nbodyJMIntegrand_of_le G m (by linarith) (P.v t)
  rw [← hzero, intervalIntegral.integral_zero]

private lemma intervalIntegrable_inv_sqrt_abs_sub (t₀ : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |t - t₀| ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 := by
  have hr : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - t₀) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' hr
      (a := 0 - t₀) (b := 1 - t₀)).comp_sub_right t₀
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (t₀ - t) ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 1 := by
    have h2' : IntervalIntegrable (fun t : ℝ ↦ (t₀ - t) ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume 1 0 := by
      simpa using (intervalIntegral.intervalIntegrable_rpow' hr
        (a := t₀ - 1) (b := t₀ - 0)).comp_sub_left t₀
    exact h2'.symm
  refine (h1.norm.add h2.norm).mono_fun'
    ((continuous_id.sub continuous_const).abs.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases lt_or_ge t t₀ with hlt | hle
  · calc |t - t₀| ^ (-(1 / 2 : ℝ))
        = ‖(t₀ - t) ^ (-(1 / 2 : ℝ))‖ := by
          rw [abs_of_neg (sub_neg.mpr hlt), neg_sub,
            Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)]
      _ ≤ ‖(t - t₀) ^ (-(1 / 2 : ℝ))‖ + ‖(t₀ - t) ^ (-(1 / 2 : ℝ))‖ :=
          le_add_of_nonneg_left (norm_nonneg _)
  · calc |t - t₀| ^ (-(1 / 2 : ℝ))
        = ‖(t - t₀) ^ (-(1 / 2 : ℝ))‖ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle),
            Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hle) _)]
      _ ≤ ‖(t - t₀) ^ (-(1 / 2 : ℝ))‖ + ‖(t₀ - t) ^ (-(1 / 2 : ℝ))‖ :=
          le_add_of_nonneg_right (norm_nonneg _)

private lemma aestronglyMeasurable_nbodyJMIntegrand_const_vel [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ) (energy : ℝ) {γ : ℝ → Fin N → E}
    (hγ : Continuous γ) (v₀ : Fin N → E) :
    MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ nbodyJMIntegrand G m energy (γ t) v₀)
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
  have hmeas_Uγ : Measurable (fun t : ℝ ↦ gravPotential G m (γ t)) := by
    simp only [gravPotential_def, Dynamics.newtonianPotential_def]
    refine Measurable.const_mul (Finset.measurable_sum _ fun pair _ ↦ ?_) G
    have hpair : Continuous (fun t : ℝ ↦ ‖γ t pair.1 - γ t pair.2‖) :=
      (((continuous_apply pair.1).comp hγ).sub ((continuous_apply pair.2).comp hγ)).norm
    exact measurable_const.div hpair.measurable
  have hcont_f : Continuous (fun u : ℝ ↦ Real.sqrt (2 * max (u + energy) 0) *
      Dynamics.massNorm m v₀) :=
    (Real.continuous_sqrt.comp (continuous_const.mul
      ((continuous_id.add continuous_const).max continuous_const))).mul continuous_const
  have heq : (fun t : ℝ ↦ nbodyJMIntegrand G m energy (γ t) v₀) =
      (fun u : ℝ ↦ Real.sqrt (2 * max (u + energy) 0) * Dynamics.massNorm m v₀) ∘
        (fun t : ℝ ↦ gravPotential G m (γ t)) := by
    ext t
    simp [nbodyJMIntegrand_def]
  rw [heq]
  exact (hcont_f.measurable.comp hmeas_Uγ).aestronglyMeasurable

private lemma exists_jmPath_to_zero_of_neg [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) {p : Fin N → E} (hp : p ∈ hillRegion G m energy) :
    Nonempty (JMPath G m energy p 0) := by
  have h0_mem : (0 : Fin N → E) ∈ hillRegion G m energy :=
    Or.inl (Dynamics.not_isCollisionFree_const hN (0 : E))
  have hU_nonneg : 0 ≤ gravPotential G m p :=
    gravPotential_nonneg hG.le (fun a ↦ (hm a).le) p
  set C : ℝ := Real.sqrt (2 * gravPotential G m p) * Dynamics.massNorm m p
  refine ⟨{
    T := 1, γ := fun t ↦ (1 - t) • p, v := fun _ ↦ -p, breakpoints := ∅, hT := zero_le_one
    hcont := ((continuous_const.sub continuous_id).smul continuous_const).continuousOn
    hderiv := fun t _ _ ↦ by simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const p
    hmem := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simpa using h0_mem
      · have hpos : 0 < 1 - t := sub_pos.mpr hlt
        rcases hp with hcol | hU
        · exact Or.inl fun hcf ↦ hcol ((Dynamics.isCollisionFree_smul_iff hpos.ne').mp hcf)
        · right
          rw [gravPotential_smul hpos]
          have hinv : 1 ≤ (1 - t)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith [ht.1])
          calc -energy = 1 * (-energy) := (one_mul _).symm
            _ ≤ (1 - t)⁻¹ * gravPotential G m p :=
              mul_le_mul hinv hU (neg_pos.mpr henergy).le (inv_nonneg.mpr hpos.le)
    hint := by
      refine ((intervalIntegrable_inv_sqrt_abs_sub 1).const_mul C).mono_fun'
        (aestronglyMeasurable_nbodyJMIntegrand_const_vel G m energy
          ((continuous_const.sub continuous_id).smul continuous_const) (-p)) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_of_nonneg (nbodyJMIntegrand_nonneg G m energy _ _)]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hU0 : gravPotential G m ((1 - (1 : ℝ)) • p) = 0 := by
          simp [gravPotential_def, Dynamics.newtonianPotential_def]
        rw [nbodyJMIntegrand_of_le G m (by linarith) (-p)]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Dynamics.massNorm_nonneg m p))
          (Real.rpow_nonneg (abs_nonneg _) _)
      · have hpos : 0 < 1 - t := sub_pos.mpr hlt
        rw [nbodyJMIntegrand_neg_vel, nbodyJMIntegrand_def, gravPotential_smul hpos]
        have hmax_le : max ((1 - t)⁻¹ * gravPotential G m p + energy) 0 ≤
            (1 - t)⁻¹ * gravPotential G m p :=
          max_le (by linarith) (mul_nonneg (inv_nonneg.mpr hpos.le) hU_nonneg)
        have hsqrt_le : Real.sqrt (2 * max ((1 - t)⁻¹ * gravPotential G m p + energy) 0) ≤
            Real.sqrt (2 * gravPotential G m p) * |t - 1| ^ (-(1 / 2 : ℝ)) := by
          calc Real.sqrt (2 * max ((1 - t)⁻¹ * gravPotential G m p + energy) 0)
              ≤ Real.sqrt ((2 * gravPotential G m p) * (1 - t)⁻¹) :=
                Real.sqrt_le_sqrt (by linarith)
            _ = Real.sqrt (2 * gravPotential G m p) * Real.sqrt (1 - t)⁻¹ :=
                Real.sqrt_mul (mul_nonneg zero_le_two hU_nonneg) _
            _ = Real.sqrt (2 * gravPotential G m p) * |t - 1| ^ (-(1 / 2 : ℝ)) := by
                congr 1
                rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, Real.sqrt_eq_rpow,
                  ← Real.rpow_neg_one, ← Real.rpow_mul hpos.le]
                norm_num
        dsimp [C]
        calc Real.sqrt (2 * max ((1 - t)⁻¹ * gravPotential G m p + energy) 0) *
              Dynamics.massNorm m p
            ≤ (Real.sqrt (2 * gravPotential G m p) * |t - 1| ^ (-(1 / 2 : ℝ))) *
                Dynamics.massNorm m p :=
              mul_le_mul_of_nonneg_right hsqrt_le (Dynamics.massNorm_nonneg m p)
          _ = (Real.sqrt (2 * gravPotential G m p) * Dynamics.massNorm m p) *
                |t - 1| ^ (-(1 / 2 : ℝ)) := by ring
    hsrc := by simp
    htgt := by simp
  }⟩

private abbrev orderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)

private lemma exists_jmPath_of_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {energy : ℝ}
    (henergy : 0 ≤ energy) (p q : Fin N → E) :
    Nonempty (JMPath G m energy p q) := by
  classical
  let γ : ℝ → Fin N → E := fun t ↦ (1 - t) • p + t • q
  let tCenter : (Fin N × Fin N) → ℝ := fun pair ↦
    -⟪p pair.1 - p pair.2, (q pair.1 - q pair.2) - (p pair.1 - p pair.2)⟫_ℝ /
      ‖(q pair.1 - q pair.2) - (p pair.1 - p pair.2)‖ ^ 2
  let pairBound : (Fin N × Fin N) → ℝ → ℝ := fun pair t ↦
    let u := p pair.1 - p pair.2
    let d := (q pair.1 - q pair.2) - (p pair.1 - p pair.2)
    if d = 0 then
      if u = 0 then 0 else Real.sqrt (2 * G * (m pair.1 * m pair.2 / ‖u‖))
    else
      Real.sqrt (2 * G * (m pair.1 * m pair.2 / ‖d‖)) *
        |t - tCenter pair| ^ (-(1 / 2 : ℝ))
  have hpair_int : ∀ pair ∈ orderedPairs N,
      IntervalIntegrable (pairBound pair) MeasureTheory.volume 0 1 := by
    intro pair _
    dsimp only [pairBound]
    split_ifs
    · exact IntervalIntegrable.zero
    · exact intervalIntegrable_const
    · exact (intervalIntegrable_inv_sqrt_abs_sub _).const_mul _
  let dom : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * energy) + ∑ pair ∈ orderedPairs N, pairBound pair t) *
      Dynamics.massNorm m (q - p)
  have hdom : IntervalIntegrable dom MeasureTheory.volume 0 1 := by
    have hsum : IntervalIntegrable (fun t ↦ ∑ pair ∈ orderedPairs N, pairBound pair t)
        MeasureTheory.volume 0 1 := by
      convert IntervalIntegrable.sum (orderedPairs N) hpair_int using 1
      ext t
      simp
    exact (intervalIntegrable_const.add hsum).mul_const _
  have hcont_γ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  refine ⟨{
    T := 1, γ := γ, v := fun _ ↦ q - p, breakpoints := ∅, hT := zero_le_one
    hcont := hcont_γ.continuousOn
    hderiv := fun t _ _ ↦ hasDerivAt_segment p q t
    hmem := fun t _ ↦ by
      rw [hillRegion_eq_univ_of_nonneg hN hG hm henergy]
      exact Set.mem_univ _
    hint := by
      refine hdom.mono_fun'
        (aestronglyMeasurable_nbodyJMIntegrand_const_vel G m energy hcont_γ (q - p)) ?_
      have hae_not_mem : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc 0 1)),
          t ∉ ((orderedPairs N).image tCenter : Set ℝ) :=
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr
          ((Finset.finite_toSet _).measure_zero _))
      filter_upwards [hae_not_mem] with t ht_not_mem
      rw [Real.norm_of_nonneg (nbodyJMIntegrand_nonneg G m energy _ _), nbodyJMIntegrand_def]
      have hU_nonneg : 0 ≤ gravPotential G m (γ t) :=
        gravPotential_nonneg hG.le (fun a ↦ (hm a).le) (γ t)
      rw [max_eq_left (add_nonneg hU_nonneg henergy)]
      have hsum_le : ∑ pair ∈ orderedPairs N,
          2 * (G * (m pair.1 * m pair.2 / ‖γ t pair.1 - γ t pair.2‖)) ≤
          ∑ pair ∈ orderedPairs N, pairBound pair t ^ 2 := by
        refine Finset.sum_le_sum fun pair hpair ↦ ?_
        have hm1 : 0 < m pair.1 := hm pair.1
        have hm2 : 0 < m pair.2 := hm pair.2
        have hdiff_eq : γ t pair.1 - γ t pair.2 =
            (p pair.1 - p pair.2) + t • ((q pair.1 - q pair.2) - (p pair.1 - p pair.2)) := by
          dsimp only [γ, Pi.add_apply, Pi.smul_apply]
          module
        dsimp only [pairBound]
        set u := p pair.1 - p pair.2
        set d := (q pair.1 - q pair.2) - (p pair.1 - p pair.2)
        split_ifs with hd hu
        · rw [hdiff_eq, hd, hu, smul_zero, add_zero, norm_zero, div_zero, mul_zero, mul_zero,
            sq, mul_zero]
        · rw [hdiff_eq, hd, smul_zero, add_zero, Real.sq_sqrt (by positivity)]
          linarith
        · have htc : tCenter pair = -⟪u, d⟫_ℝ / ‖d‖ ^ 2 := rfl
          have horth : ⟪u + (tCenter pair) • d, (t - tCenter pair) • d⟫_ℝ = 0 := by
            rw [real_inner_smul_right, inner_add_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, htc]
            have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
            field_simp [hd2]
            ring
          have hpyth : (t - tCenter pair) ^ 2 * ‖d‖ ^ 2 ≤ ‖u + t • d‖ ^ 2 := by
            have hsplit : u + t • d =
                (u + (tCenter pair) • d) + (t - tCenter pair) • d := by module
            rw [hsplit, norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            linarith [sq_nonneg ‖u + (tCenter pair) • d‖]
          have hnorm_ge : |t - tCenter pair| * ‖d‖ ≤ ‖u + t • d‖ := by
            have hsq_le : (|t - tCenter pair| * ‖d‖) ^ 2 ≤ ‖u + t • d‖ ^ 2 := by
              rw [mul_pow, sq_abs]
              exact hpyth
            exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg _)).2
          have ht0 : t - tCenter pair ≠ 0 := sub_ne_zero.mpr fun heq ↦
            ht_not_mem (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨pair, hpair, heq.symm⟩))
          have habs_pos : 0 < |t - tCenter pair| := abs_pos.mpr ht0
          have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
          have hrpow_sq : (|t - tCenter pair| ^ (-(1 / 2 : ℝ))) ^ 2 =
              |t - tCenter pair|⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul habs_pos.le]
            norm_num
            exact Real.rpow_neg_one _
          rw [mul_pow, Real.sq_sqrt (by positivity), hdiff_eq, hrpow_sq]
          calc 2 * (G * (m pair.1 * m pair.2 / ‖u + t • d‖))
              ≤ 2 * (G * (m pair.1 * m pair.2 / (|t - tCenter pair| * ‖d‖))) := by gcongr
            _ = 2 * G * (m pair.1 * m pair.2 / ‖d‖) * |t - tCenter pair|⁻¹ := by
                field_simp [habs_pos.ne', hd_pos.ne']
      have hU_le : 2 * (gravPotential G m (γ t) + energy) ≤
          2 * energy + ∑ pair ∈ orderedPairs N, pairBound pair t ^ 2 := by
        calc 2 * (gravPotential G m (γ t) + energy)
            = 2 * energy + ∑ pair ∈ orderedPairs N,
                2 * (G * (m pair.1 * m pair.2 / ‖γ t pair.1 - γ t pair.2‖)) := by
              rw [gravPotential_def, Dynamics.newtonianPotential_def, add_comm, mul_add]
              congr 1
              rw [← mul_assoc, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
          _ ≤ 2 * energy + ∑ pair ∈ orderedPairs N, pairBound pair t ^ 2 :=
              add_le_add_right hsum_le (2 * energy)
      have hsqrt_sum : Real.sqrt (2 * energy + ∑ pair ∈ orderedPairs N, pairBound pair t ^ 2) ≤
          Real.sqrt (2 * energy) + ∑ pair ∈ orderedPairs N, pairBound pair t := by
        have hnonneg : ∀ pair ∈ orderedPairs N, 0 ≤ pairBound pair t := by
          intro pair _
          dsimp only [pairBound]
          split_ifs
          · exact le_rfl
          · exact Real.sqrt_nonneg _
          · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
        have hle_sq : 2 * energy + ∑ pair ∈ orderedPairs N, pairBound pair t ^ 2 ≤
            (Real.sqrt (2 * energy) + ∑ pair ∈ orderedPairs N, pairBound pair t) ^ 2 := by
          have hsum_sq := Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
          have hcross : 0 ≤ 2 * Real.sqrt (2 * energy) *
              ∑ pair ∈ orderedPairs N, pairBound pair t :=
            mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Finset.sum_nonneg hnonneg)
          calc 2 * energy + ∑ pair ∈ orderedPairs N, pairBound pair t ^ 2
              = Real.sqrt (2 * energy) ^ 2 + ∑ pair ∈ orderedPairs N, pairBound pair t ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]
            _ ≤ Real.sqrt (2 * energy) ^ 2 +
                  (∑ pair ∈ orderedPairs N, pairBound pair t) ^ 2 := by linarith
            _ ≤ (Real.sqrt (2 * energy) + ∑ pair ∈ orderedPairs N, pairBound pair t) ^ 2 := by
                nlinarith
        exact Real.sqrt_le_iff.mpr
          ⟨add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg hnonneg), hle_sq⟩
      dsimp [dom]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hU_le).trans hsqrt_sum)
        (Dynamics.massNorm_nonneg m _)
    hsrc := by simp [γ]
    htgt := by simp [γ]
  }⟩

/-- **Path-connectedness of the Hill region**: for $N \ge 2$, $G > 0$, positive masses, and any
energy $E \in \mathbb{R}$, every two configurations in the Hill region are joined by an
admissible path of finite JM length. -/
theorem exists_jmPath [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hN : 2 ≤ N) {G : ℝ}
    (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ) {p q : Fin N → E}
    (hp : p ∈ hillRegion G m energy) (hq : q ∈ hillRegion G m energy) :
    Nonempty (JMPath G m energy p q) := by
  rcases lt_or_ge energy 0 with hneg | hnonneg
  · obtain ⟨P₁⟩ := exists_jmPath_to_zero_of_neg hN hG hm hneg hp
    obtain ⟨P₂⟩ := exists_jmPath_to_zero_of_neg hN hG hm hneg hq
    exact ⟨P₁.trans P₂.symm⟩
  · exact exists_jmPath_of_nonneg hN hG hm hnonneg p q

/-- Jacobi-Maupertuis pseudodistance $d_E(p, q) = \inf_\gamma \ell_{\mathrm{JM}}(\gamma)$
between two points in the Hill region. -/
noncomputable def jmPseudoDist [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ)
    (m : Fin N → ℝ) (energy : ℝ) (p q : hillRegion (E := E) G m energy) : ℝ :=
  sInf (Set.range fun P : JMPath G m energy p.1 q.1 ↦ jmPathLength P)

lemma jmPseudoDist_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ)
    (energy : ℝ) (p q : hillRegion (E := E) G m energy) :
    jmPseudoDist G m energy p q =
      sInf (Set.range fun P : JMPath G m energy p.1 q.1 ↦ jmPathLength P) :=
  rfl

lemma jmPseudoDist_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ)
    (energy : ℝ) (p q : hillRegion (E := E) G m energy) :
    0 ≤ jmPseudoDist G m energy p q := by
  rw [jmPseudoDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨P, rfl⟩
  exact jmPathLength_nonneg P

lemma jmPseudoDist_le_jmPathLength [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ}
    {m : Fin N → ℝ} {energy : ℝ} {p q : hillRegion (E := E) G m energy}
    (P : JMPath G m energy p.1 q.1) :
    jmPseudoDist G m energy p q ≤ jmPathLength P := by
  rw [jmPseudoDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨P, rfl⟩
  rintro _ ⟨Q, rfl⟩
  exact jmPathLength_nonneg Q

@[simp]
lemma jmPseudoDist_self [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ)
    (energy : ℝ) (p : hillRegion (E := E) G m energy) :
    jmPseudoDist G m energy p p = 0 :=
  le_antisymm ((jmPseudoDist_le_jmPathLength (JMPath.refl p.2)).trans_eq (jmPathLength_refl p.2))
    (jmPseudoDist_nonneg G m energy p p)

lemma jmPseudoDist_comm [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ)
    (energy : ℝ) (p q : hillRegion (E := E) G m energy) :
    jmPseudoDist G m energy p q = jmPseudoDist G m energy q p := by
  have hsymm : ∀ a b : hillRegion (E := E) G m energy,
      jmPseudoDist G m energy a b ≤ jmPseudoDist G m energy b a := by
    intro a b
    by_cases hne : Nonempty (JMPath G m energy b.1 a.1)
    · rw [jmPseudoDist_def, jmPseudoDist_def]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨P, rfl⟩
      dsimp only
      rw [← jmPathLength_symm P]
      exact csInf_le ⟨0, by rintro _ ⟨Q, rfl⟩; exact jmPathLength_nonneg Q⟩ ⟨P.symm, rfl⟩
    · have hempty1 : (Set.range fun P : JMPath G m energy b.1 a.1 ↦ jmPathLength P) = ∅ :=
        Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
      have hempty2 : (Set.range fun P : JMPath G m energy a.1 b.1 ↦ jmPathLength P) = ∅ :=
        Set.range_eq_empty_iff.mpr ⟨fun P ↦ hne ⟨P.symm⟩⟩
      simp [jmPseudoDist_def, hempty1, hempty2]
  exact le_antisymm (hsymm p q) (hsymm q p)

theorem jmPseudoDist_triangle [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hN : 2 ≤ N)
    {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ)
    (p q r : hillRegion (E := E) G m energy) :
    jmPseudoDist G m energy p r ≤
      jmPseudoDist G m energy p q + jmPseudoDist G m energy q r := by
  have hne1 : (Set.range fun P : JMPath G m energy p.1 q.1 ↦ jmPathLength P).Nonempty := by
    obtain ⟨P⟩ := exists_jmPath hN hG hm energy p.2 q.2
    exact ⟨jmPathLength P, P, rfl⟩
  have hne2 : (Set.range fun P : JMPath G m energy q.1 r.1 ↦ jmPathLength P).Nonempty := by
    obtain ⟨P⟩ := exists_jmPath hN hG hm energy q.2 r.2
    exact ⟨jmPathLength P, P, rfl⟩
  have hle1 : ∀ P₁ : JMPath G m energy p.1 q.1,
      jmPseudoDist G m energy p r - jmPathLength P₁ ≤ jmPseudoDist G m energy q r := by
    intro P₁
    conv_rhs => rw [jmPseudoDist_def]
    refine le_csInf hne2 ?_
    rintro _ ⟨P₂, rfl⟩
    have htr := (jmPseudoDist_le_jmPathLength (P₁.trans P₂)).trans_eq (jmPathLength_trans P₁ P₂)
    linarith
  have hle2 : jmPseudoDist G m energy p r - jmPseudoDist G m energy q r ≤
      jmPseudoDist G m energy p q := by
    conv_rhs => rw [jmPseudoDist_def]
    refine le_csInf hne1 ?_
    rintro _ ⟨P₁, rfl⟩
    linarith [hle1 P₁]
  linarith

/-- Type synonym for points of the Hill region equipped with the Jacobi-Maupertuis
pseudometric. -/
def JMConfig [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) (energy : ℝ) : Type _ :=
  hillRegion (E := E) G m energy

/-- `PseudoMetricSpace` structure on `JMConfig G m energy` induced by `jmPseudoDist`. -/
@[instance_reducible]
noncomputable def jmHillPseudoMetricSpace [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ) :
    PseudoMetricSpace (JMConfig (E := E) G m energy) :=
  { dist := jmPseudoDist G m energy, dist_self := jmPseudoDist_self G m energy,
    dist_comm := jmPseudoDist_comm G m energy,
    dist_triangle := jmPseudoDist_triangle hN hG hm energy,
    edist x y := ENNReal.ofReal (jmPseudoDist G m energy x y), edist_dist _ _ := rfl }

/-- Separation quotient of the Hill region modulo zero-JM-distance equivalence (collapsing
components of the Hill boundary where $U + E = 0$). -/
def JMQuotient [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ) : Type _ :=
  let _ : PseudoMetricSpace (JMConfig (E := E) G m energy) :=
    jmHillPseudoMetricSpace hN hG hm energy
  SeparationQuotient (JMConfig (E := E) G m energy)

noncomputable instance instPseudoMetricSpaceJMQuotient [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) (energy : ℝ) :
    PseudoMetricSpace (JMQuotient (E := E) hN hG hm energy) := by
  let _ : PseudoMetricSpace (JMConfig (E := E) G m energy) :=
    jmHillPseudoMetricSpace hN hG hm energy
  change PseudoMetricSpace (SeparationQuotient (JMConfig (E := E) G m energy))
  infer_instance

/-- The Jacobi-Maupertuis metric space $(M_E, d_E)$: the metric completion of the Hill region
quotiented by zero-JM-distance equivalence. -/
def JMSpace [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ) : Type _ :=
  @UniformSpace.Completion (JMQuotient (E := E) hN hG hm energy)
    (instPseudoMetricSpaceJMQuotient hN hG hm energy).toUniformSpace

noncomputable instance instMetricSpaceJMSpace [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ) :
    MetricSpace (JMSpace (E := E) hN hG hm energy) :=
  @UniformSpace.Completion.instMetricSpace (JMQuotient (E := E) hN hG hm energy)
    (instPseudoMetricSpaceJMQuotient hN hG hm energy)

instance instCompleteSpaceJMSpace [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ) :
    CompleteSpace (JMSpace (E := E) hN hG hm energy) :=
  @UniformSpace.Completion.completeSpace (JMQuotient (E := E) hN hG hm energy)
    (instPseudoMetricSpaceJMQuotient hN hG hm energy).toUniformSpace

/-- Canonical map sending a point of the Hill region into the completed Jacobi-Maupertuis metric
space $(M_E, d_E)$. -/
noncomputable def toJMSpace [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hN : 2 ≤ N)
    {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ)
    (q : hillRegion (E := E) G m energy) : JMSpace (E := E) hN hG hm energy :=
  let _ : PseudoMetricSpace (JMConfig (E := E) G m energy) :=
    jmHillPseudoMetricSpace hN hG hm energy
  @UniformSpace.Completion.coe' (JMQuotient (E := E) hN hG hm energy)
    (instPseudoMetricSpaceJMQuotient hN hG hm energy).toUniformSpace
    (SeparationQuotient.mk (q : JMConfig (E := E) G m energy))

/-- The canonical map `toJMSpace` preserves the Jacobi-Maupertuis pseudodistance. -/
theorem toJMSpace_dist_eq [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hN : 2 ≤ N)
    {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) (energy : ℝ)
    (p q : hillRegion (E := E) G m energy) :
    dist (toJMSpace hN hG hm energy p) (toJMSpace hN hG hm energy q) =
      jmPseudoDist G m energy p q := by
  let _ : PseudoMetricSpace (JMConfig (E := E) G m energy) :=
    jmHillPseudoMetricSpace hN hG hm energy
  simp only [toJMSpace]
  erw [UniformSpace.Completion.dist_eq, SeparationQuotient.dist_mk]
  rfl

private lemma collisionFree_segment_to_ray [AddCommGroup E] [Module ℝ E] {q : Fin N → E}
    (hq : Dynamics.IsCollisionFree q) {z : E}
    (hnot_mult : ∀ a b : Fin N, a ≠ b → ∀ α : ℝ, z ≠ α • (q a - q b)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Dynamics.IsCollisionFree ((1 - t) • q + t • fun a : Fin N ↦ (a.val : ℝ) • z) := by
  intro t ht
  rw [Dynamics.isCollisionFree_iff]
  intro a b hab heq
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
    exact hq.ne hab heq
  · have hsub : ((1 - t) • q + t • fun c : Fin N ↦ (c.val : ℝ) • z) a -
        ((1 - t) • q + t • fun c : Fin N ↦ (c.val : ℝ) • z) b = 0 := sub_eq_zero.mpr heq
    simp only [Pi.add_apply, Pi.smul_apply] at hsub
    have hab_val : (a.val : ℝ) - (b.val : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_injective.ne hab))
    have hcoef : t * ((a.val : ℝ) - (b.val : ℝ)) ≠ 0 := mul_ne_zero ht_pos.ne' hab_val
    refine hnot_mult a b hab (-(1 - t) / (t * ((a.val : ℝ) - (b.val : ℝ)))) ?_
    apply smul_right_injective E hcoef
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hcoef]
    calc (t * ((a.val : ℝ) - (b.val : ℝ))) • z
        = ((1 - t) • q a + t • ((a.val : ℝ) • z) -
            ((1 - t) • q b + t • ((b.val : ℝ) • z))) - (1 - t) • (q a - q b) := by module
      _ = 0 - (1 - t) • (q a - q b) := by rw [hsub]
      _ = (-(1 - t)) • (q a - q b) := by module

private lemma exists_collisionFree_polygonal_path [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hlin : ∃ u v : E, LinearIndependent ℝ ![u, v]) {q₁ q₂ : Fin N → E}
    (hq₁ : Dynamics.IsCollisionFree q₁) (hq₂ : Dynamics.IsCollisionFree q₂) :
    ∃ w : Fin N → E,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Dynamics.IsCollisionFree ((1 - t) • q₁ + t • w)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Dynamics.IsCollisionFree ((1 - t) • w + t • q₂)) := by
  obtain ⟨u, v, huv⟩ := hlin
  have hnot_collinear : ∀ (x : E) (c₁ c₂ : ℝ),
      (∃ α₁ : ℝ, c₁ • u + v = α₁ • x) → (∃ α₂ : ℝ, c₂ • u + v = α₂ • x) → c₁ = c₂ := by
    rintro x c₁ c₂ ⟨α₁, h₁⟩ ⟨α₂, h₂⟩
    by_contra hne
    have hcd : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have hu_eq : u = ((c₁ - c₂)⁻¹ * (α₁ - α₂)) • x := by
      apply smul_right_injective E hcd
      dsimp only
      rw [smul_smul, mul_inv_cancel_left₀ hcd]
      calc (c₁ - c₂) • u = (c₁ • u + v) - (c₂ • u + v) := by module
        _ = α₁ • x - α₂ • x := by rw [h₁, h₂]
        _ = (α₁ - α₂) • x := by module
    have hv_eq : v = (α₁ - c₁ * ((c₁ - c₂)⁻¹ * (α₁ - α₂))) • x := by
      calc v = (c₁ • u + v) - c₁ • u := by module
        _ = α₁ • x - c₁ • (((c₁ - c₂)⁻¹ * (α₁ - α₂)) • x) := by rw [h₁, hu_eq]
        _ = (α₁ - c₁ * ((c₁ - c₂)⁻¹ * (α₁ - α₂))) • x := by module
    have hdep := Fintype.linearIndependent_iff.mp huv
      ![α₁ - c₁ * ((c₁ - c₂)⁻¹ * (α₁ - α₂)), -((c₁ - c₂)⁻¹ * (α₁ - α₂))] (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hu_eq, hv_eq]
        module)
    have h0 := hdep 0
    have h1 := hdep 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have halpha : (c₁ - c₂)⁻¹ * (α₁ - α₂) = 0 := neg_eq_zero.mp h1
    rw [halpha, zero_smul] at hu_eq
    exact huv.ne_zero (0 : Fin 2) (by simpa using hu_eq)
  let bad : (Fin N × Fin N) → Set ℝ := fun p ↦
    {c : ℝ | ∃ α : ℝ, c • u + v = α • (q₁ p.1 - q₁ p.2)} ∪
    {c : ℝ | ∃ α : ℝ, c • u + v = α • (q₂ p.1 - q₂ p.2)}
  have hfin : ∀ p ∈ orderedPairs N, (bad p).Finite := fun p _ ↦
    (Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ hnot_collinear _ c₁ c₂ hc₁ hc₂).union
      (Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ hnot_collinear _ c₁ c₂ hc₁ hc₂)
  obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff ((orderedPairs N).finite_toSet.biUnion hfin)).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop, not_exists,
    not_and, bad, Set.mem_union, Set.mem_ofPred_eq, not_or] at hc
  let z : E := c • u + v
  refine ⟨fun a : Fin N ↦ (a.val : ℝ) • z,
    collisionFree_segment_to_ray hq₁ (fun a b hab α heq ↦ ?_),
    fun t ht ↦ ?_⟩
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (hc (a, b) (by simp [orderedPairs, hlt])).1 α heq
    · refine (hc (b, a) (by simp [orderedPairs, hgt])).1 (-α) ?_
      calc c • u + v = α • (q₁ a - q₁ b) := heq
        _ = -α • (q₁ (b, a).1 - q₁ (b, a).2) := by dsimp only; module
  · have hrev : (1 - t) • (fun a : Fin N ↦ (a.val : ℝ) • z) + t • q₂ =
        (1 - (1 - t)) • q₂ + (1 - t) • (fun a : Fin N ↦ (a.val : ℝ) • z) := by module
    rw [hrev]
    refine collisionFree_segment_to_ray hq₂ (fun a b hab α heq ↦ ?_) (1 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (hc (a, b) (by simp [orderedPairs, hlt])).2 α heq
    · refine (hc (b, a) (by simp [orderedPairs, hgt])).2 (-α) ?_
      calc c • u + v = α • (q₂ a - q₂ b) := heq
        _ = -α • (q₂ (b, a).1 - q₂ (b, a).2) := by dsimp only; module

private lemma exists_zero_length_jmPath_on_hillBoundary [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) {energy : ℝ} (henergy : energy < 0) {p₁ p₂ : Fin N → E}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Dynamics.IsCollisionFree ((1 - t) • p₁ + t • p₂)) :
    ∃ P : JMPath G m energy
      ((gravPotential G m p₁ / (-energy)) • p₁)
      ((gravPotential G m p₂ / (-energy)) • p₂),
      jmPathLength P = 0 := by
  have he_pos : 0 < -energy := neg_pos.mpr henergy
  let γ₀ : ℝ → Fin N → E := fun t ↦ (1 - t) • p₁ + t • p₂
  let r : ℝ → ℝ := fun t ↦ gravPotential G m (γ₀ t) / (-energy)
  let r' : ℝ → ℝ := fun t ↦
    (G * Dynamics.massInner m (Dynamics.newtonianGrad m (γ₀ t)) (p₂ - p₁)) / (-energy)
  let γ : ℝ → Fin N → E := fun t ↦ r t • γ₀ t
  let v : ℝ → Fin N → E := fun t ↦ r t • (p₂ - p₁) + r' t • γ₀ t
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t ht
    have hU := (Dynamics.hasDerivAt_newtonianPotential_comp m (hseg t ht)
      (hasDerivAt_segment p₁ p₂ t)).const_mul G
    simpa [r, r', gravPotential_def] using hU.div_const (-energy)
  have hr_cont : ContinuousOn r (Set.Icc 0 1) :=
    fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ hillBoundary G m energy := by
    intro t ht
    have hr_pos : 0 < r t := div_pos (gravPotential_pos hG hm hN (hseg t ht)) he_pos
    refine ⟨(hseg t ht).smul hr_pos.ne', ?_⟩
    rw [gravPotential_smul hr_pos]
    dsimp [r]
    have hU_ne : gravPotential G m (γ₀ t) ≠ 0 := (gravPotential_pos hG hm hN (hseg t ht)).ne'
    field_simp [he_pos.ne', hU_ne]
  let P : JMPath G m energy ((gravPotential G m p₁ / (-energy)) • p₁)
      ((gravPotential G m p₂ / (-energy)) • p₂) := {
    T := 1, γ := γ, v := v, breakpoints := ∅, hT := zero_le_one
    hcont := hr_cont.smul (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
    hderiv := fun t ht _ ↦ (hr_deriv t (Set.Ioo_subset_Icc_self ht)).smul
      (hasDerivAt_segment p₁ p₂ t)
    hmem := fun t ht ↦ hillBoundary_subset_hillRegion G m energy (hbd t ht)
    hint := by
      refine IntervalIntegrable.zero.congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hU := (hbd t ⟨ht.1.le, ht.2⟩).2
      symm
      exact nbodyJMIntegrand_of_le G m (by linarith) (v t)
    hsrc := by simp [γ, r, γ₀]
    htgt := by simp [γ, r, γ₀]
  }
  exact ⟨P, jmPathLength_eq_zero_of_subset_hillBoundary P hbd⟩

/-- Chosen base point $\partial M_E$ of the collapsed Hill boundary in `JMSpace G m energy` for
negative energy $E < 0$. -/
noncomputable def hillBoundaryPoint [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) :
    JMSpace (E := E) hN hG hm energy :=
  toJMSpace hN hG hm energy
    ⟨(hillBoundary_nonempty_of_neg (E := E) hN hG hm henergy).some,
      hillBoundary_subset_hillRegion G m energy
        (hillBoundary_nonempty_of_neg (E := E) hN hG hm henergy).some_mem⟩

/-- **Collapse of the Hill boundary at negative energy**: when $E < 0$, $N \ge 2$, $G > 0$,
$m_a > 0$, and $\dim E \ge 2$, every point of the Hill boundary $\partial M_E = \{U = -E\}$
maps to the single point `hillBoundaryPoint` in $(M_E, d_E)$. -/
theorem toJMSpace_eq_hillBoundaryPoint [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (hN : 2 ≤ N) {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {energy : ℝ} (henergy : energy < 0) (hlin : ∃ u v : E, LinearIndependent ℝ ![u, v])
    {q : Fin N → E} (hq : q ∈ hillBoundary G m energy) :
    toJMSpace hN hG hm energy ⟨q, hillBoundary_subset_hillRegion G m energy hq⟩ =
      hillBoundaryPoint (E := E) hN hG hm henergy := by
  let b₀ := (hillBoundary_nonempty_of_neg (E := E) hN hG hm henergy).some
  have hb₀ : b₀ ∈ hillBoundary G m energy :=
    (hillBoundary_nonempty_of_neg (E := E) hN hG hm henergy).some_mem
  have he_pos : 0 < -energy := neg_pos.mpr henergy
  obtain ⟨w, hseg1, hseg2⟩ := exists_collisionFree_polygonal_path hlin hq.1 hb₀.1
  obtain ⟨P₁, hl1⟩ := exists_zero_length_jmPath_on_hillBoundary hN hG hm henergy hseg1
  obtain ⟨P₂, hl2⟩ := exists_zero_length_jmPath_on_hillBoundary hN hG hm henergy hseg2
  have hq_scale : (gravPotential G m q / (-energy)) • q = q := by
    rw [hq.2, div_self he_pos.ne', one_smul]
  have hb₀_scale : (gravPotential G m b₀ / (-energy)) • b₀ = b₀ := by
    rw [hb₀.2, div_self he_pos.ne', one_smul]
  have hcast : ∀ {a₁ a₂ b₁ b₂ : Fin N → E} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (Q : JMPath G m energy a₁ b₁), jmPathLength (ha ▸ hb ▸ Q) = jmPathLength Q := by
    rintro a₁ _ b₁ _ rfl rfl Q
    rfl
  let P : JMPath G m energy q b₀ := hq_scale ▸ hb₀_scale ▸ (P₁.trans P₂)
  have hlen : jmPathLength P = 0 := by
    rw [hcast hq_scale hb₀_scale, jmPathLength_trans, hl1, hl2, add_zero]
  have hdist : dist (toJMSpace hN hG hm energy ⟨q, hillBoundary_subset_hillRegion G m energy hq⟩)
      (hillBoundaryPoint (E := E) hN hG hm henergy) = 0 := by
    dsimp [hillBoundaryPoint]
    rw [toJMSpace_dist_eq]
    exact le_antisymm ((jmPseudoDist_le_jmPathLength P).trans_eq hlen)
      (jmPseudoDist_nonneg G m energy _ _)
  exact dist_eq_zero.mp hdist

end HillMetricSpace

end Papers.arxiv_2406_05563
