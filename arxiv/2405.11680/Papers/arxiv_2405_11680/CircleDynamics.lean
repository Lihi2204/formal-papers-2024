module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_11680/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Dynamics.Circle.ExpandingErgodic

/-!
# Circle Phase Dynamics, Tripling Map, and UPO Symbolic Coding (`arXiv:2405.11680v1`)

This module formalizes the circle phase component $\mathbb{S}^1 = \mathbb{R} / 2\pi\mathbb{Z}$
of the skew-product dynamical system in Sections 3 and Appendix A of Peter Ashwin, Julian Newman,
and Raphael Römer, *"Contrasting chaotic and stochastic forcing: tipping windows and attractor
crises"* (`arXiv:2405.11680v1`):

1. **Circle carrier, normalized Lebesgue measure, and tripling map**:
   `Circle2Pi`, `circleProbMeasure`, `circleProb`, and `triplingMap` ($\theta \mapsto 3\theta$),
   with Haar-measure preservation, ergodicity, full topological support, almost-everywhere
   forward orbit density, fixed points ($0, \pi$), and the $2$-periodic orbit $(\pi/2, 3\pi/2)$.
2. **Periodic cosine observable**: `circleCos`, continuity, boundedness in $[-1, 1]$, unique
   attainment of extrema $\pm 1$ at $0$ and $\pi$, vanishing on $\{\pi/2, 3\pi/2\}$, and
   half-period antisymmetry $\cos(\theta + \pi) = -\cos(\theta)$.
3. **Unstable periodic orbit (UPO) symbolic coding**: `upoAngle`
   ($\theta(a) = 2\pi \sum_{i=1}^N a_i \frac{3^{N-i}}{3^N - 1}$), left-shift equivariance under
   `triplingMap`, exact $N$-periodicity, and existence of ternary codings for all period-$N$
   points.

## Main declarations

* `Circle2Pi`, `circlePi`, `circlePiHalf`, `circleThreePiHalf`:
  circle $\mathbb{R}/2\pi\mathbb{Z}$ and distinguished points.
* `triplingMap`, `circleProbMeasure`, `circleProb`, `measurePreserving_triplingMap`,
  `ergodic_triplingMap`, `ae_denseRange_triplingMap_iterate`,
  `instIsOpenPosMeasureCircleProbMeasure`, `measurePreserving_add_circlePi`: circle tripling
  dynamics and ergodic properties.
* `circleCos`, `circleCos_zero`, `circleCos_circlePi`, `circleCos_lt_one_of_ne_zero`,
  `neg_one_lt_circleCos_of_ne_circlePi`, `circleCos_add_circlePi`: continuous cosine observable on
  `Circle2Pi`.
* `upoAngle`, `triplingMap_upoAngle`, `iterate_triplingMap_upoAngle_period`,
  `exists_upoCoding_of_isPeriodicPt`: symbolic coding of unstable periodic orbits.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2405_11680

/-! ### Circle carrier, normalized Lebesgue measure, and tripling map -/

/-- The circle $\mathbb{S}^1 = \mathbb{R} / 2\pi\mathbb{Z}$ modeling the angular state space
$[0, 2\pi)$ with periodic topology. -/
abbrev Circle2Pi : Type := AddCircle (2 * Real.pi)

/-- Witness that $2\pi > 0$ for `AddCircle (2 * Real.pi)`. -/
scoped instance instFactPosTwoMulPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The distinguished point $\pi \in \mathbb{R} / 2\pi\mathbb{Z}$. -/
noncomputable def circlePi : Circle2Pi := ((Real.pi : ℝ) : Circle2Pi)

/-- Definitional unfolding of `circlePi`. -/
lemma circlePi_def : circlePi = ((Real.pi : ℝ) : Circle2Pi) := rfl

/-- The distinguished point $\pi / 2 \in \mathbb{R} / 2\pi\mathbb{Z}$. -/
noncomputable def circlePiHalf : Circle2Pi := ((Real.pi / 2 : ℝ) : Circle2Pi)

/-- Definitional unfolding of `circlePiHalf`. -/
lemma circlePiHalf_def : circlePiHalf = ((Real.pi / 2 : ℝ) : Circle2Pi) := rfl

/-- The distinguished point $3\pi / 2 \in \mathbb{R} / 2\pi\mathbb{Z}$. -/
noncomputable def circleThreePiHalf : Circle2Pi := ((3 * Real.pi / 2 : ℝ) : Circle2Pi)

/-- Definitional unfolding of `circleThreePiHalf`. -/
lemma circleThreePiHalf_def : circleThreePiHalf = ((3 * Real.pi / 2 : ℝ) : Circle2Pi) := rfl

/-- In `Circle2Pi`, $\pi + \pi = 0$. -/
@[simp]
lemma circlePi_add_circlePi : circlePi + circlePi = (0 : Circle2Pi) := by
  rw [circlePi, ← QuotientAddGroup.mk_add, AddCircle.coe_eq_zero_iff]
  exact ⟨1, by ring⟩

/-- In `Circle2Pi`, $0 \ne \pi$. -/
lemma circleZero_ne_circlePi : (0 : Circle2Pi) ≠ circlePi := by
  intro h
  have h0 : circlePi = (0 : Circle2Pi) := h.symm
  rw [circlePi, AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  rw [zsmul_eq_mul] at hk
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk2 : (k : ℝ) * 2 = 1 := by
    have h1 : ((k : ℝ) * 2 - 1) * Real.pi = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpi.ne')
  have hki : k * 2 = 1 := by exact_mod_cast hk2
  omega

/-- The circle tripling map $g(\theta) = 3\theta \pmod{2\pi}$ on `Circle2Pi`. -/
noncomputable def triplingMap (θ : Circle2Pi) : Circle2Pi := (3 : ℕ) • θ

/-- Definitional unfolding of `triplingMap`. -/
lemma triplingMap_def (θ : Circle2Pi) : triplingMap θ = (3 : ℕ) • θ := rfl

/-- Evaluation of `triplingMap` on a real representative. -/
@[simp]
lemma triplingMap_coe (θ : ℝ) : triplingMap (θ : Circle2Pi) = ((3 * θ : ℝ) : Circle2Pi) := by
  rw [triplingMap, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  norm_num

/-- `triplingMap` is continuous on `Circle2Pi`. -/
@[fun_prop]
lemma continuous_triplingMap : Continuous triplingMap :=
  continuous_nsmul 3

/-- `triplingMap` is Borel measurable on `Circle2Pi`. -/
@[fun_prop]
lemma measurable_triplingMap : Measurable triplingMap :=
  continuous_triplingMap.measurable

/-- `triplingMap` fixes $0$. -/
@[simp]
lemma triplingMap_zero : triplingMap 0 = 0 := by
  simp [triplingMap]

/-- `triplingMap` fixes $\pi \pmod{2\pi}$. -/
@[simp]
lemma triplingMap_circlePi : triplingMap circlePi = circlePi := by
  rw [circlePi, triplingMap_coe]
  symm
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨-1, by ring⟩

/-- Under `triplingMap`, adding $\pi$ commutes with the map. -/
lemma triplingMap_add_circlePi (θ : Circle2Pi) :
    triplingMap (θ + circlePi) = triplingMap θ + circlePi := by
  rw [triplingMap, triplingMap, smul_add]
  exact congrArg (3 • θ + ·) triplingMap_circlePi

/-- `triplingMap` maps $\pi/2$ to $3\pi/2$. -/
@[simp]
lemma triplingMap_circlePiHalf : triplingMap circlePiHalf = circleThreePiHalf := by
  rw [circlePiHalf, circleThreePiHalf, triplingMap_coe]
  ring_nf

/-- `triplingMap` maps $3\pi/2$ back to $\pi/2$. -/
@[simp]
lemma triplingMap_circleThreePiHalf : triplingMap circleThreePiHalf = circlePiHalf := by
  rw [circleThreePiHalf, circlePiHalf, triplingMap_coe, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
    AddCircle.coe_eq_zero_iff]
  exact ⟨2, by ring⟩

/-- Iterates of `triplingMap` on $\pi/2$ alternate between $\pi/2$ and $3\pi/2$. -/
lemma iterate_triplingMap_circlePiHalf (n : ℕ) :
    triplingMap^[n] circlePiHalf = if Even n then circlePiHalf else circleThreePiHalf := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    by_cases hk : Even k
    · have hodd : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      simp [hk, hodd]
    · have heven : Even (k + 1) := Odd.add_one (Nat.not_even_iff_odd.mp hk)
      simp [hk, heven]

/-- Normalized Lebesgue probability measure $\mathbb{P} = \frac{1}{2\pi} d\theta$ on
`Circle2Pi`. -/
noncomputable def circleProbMeasure : Measure Circle2Pi :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure Circle2Pi)

/-- Definitional unfolding of `circleProbMeasure`. -/
lemma circleProbMeasure_def :
    circleProbMeasure = (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure Circle2Pi) := rfl

/-- `circleProbMeasure` is a probability measure on `Circle2Pi`. -/
instance instIsProbabilityMeasureCircleProbMeasure :
    IsProbabilityMeasure circleProbMeasure := by
  refine ⟨?_⟩
  rw [circleProbMeasure, smul_apply, smul_eq_mul, AddCircle.measure_univ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

/-- Bundled normalized Lebesgue probability measure $\mathbb{P}$ on `Circle2Pi`. -/
noncomputable def circleProb : ProbabilityMeasure Circle2Pi :=
  ⟨circleProbMeasure, instIsProbabilityMeasureCircleProbMeasure⟩

/-- Definitional unfolding of `circleProb`. -/
lemma circleProb_def :
    circleProb = ⟨circleProbMeasure, instIsProbabilityMeasureCircleProbMeasure⟩ := rfl

/-- Coercing `circleProb` to `Measure Circle2Pi` yields `circleProbMeasure`. -/
@[simp, grind =]
lemma coe_circleProb : (circleProb : Measure Circle2Pi) = circleProbMeasure := rfl

/-- Canonical homeomorphism conjugating `UnitAddCircle` with `Circle2Pi`. -/
private noncomputable def unitToCircleHomeomorph : UnitAddCircle ≃ₜ Circle2Pi :=
  AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'

private lemma unitToCircleHomeomorph_coe (t : ℝ) :
    unitToCircleHomeomorph (t : UnitAddCircle) = (((2 * Real.pi * t : ℝ) : Circle2Pi)) := by
  rw [unitToCircleHomeomorph, AddCircle.homeomorphAddCircle_apply_mk]
  ring_nf

private lemma unitToCircleHomeomorph_semiconj :
    Semiconj unitToCircleHomeomorph (Dynamics.circleMulMap 3) triplingMap := by
  intro u
  induction u using QuotientAddGroup.induction_on with
  | H t =>
    rw [Dynamics.circleMulMap_coe, unitToCircleHomeomorph_coe, unitToCircleHomeomorph_coe,
      triplingMap_coe]
    ring_nf

private lemma map_volume_unitToCircleHomeomorph :
    (volume : Measure UnitAddCircle).map unitToCircleHomeomorph = circleProbMeasure := by
  set μ : Measure Circle2Pi := (volume : Measure UnitAddCircle).map unitToCircleHomeomorph
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply unitToCircleHomeomorph.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, AddCircle.measure_univ]
    norm_num
  have hadd : μ.IsAddLeftInvariant := by
    refine ⟨fun c ↦ ?_⟩
    obtain ⟨u, rfl⟩ := unitToCircleHomeomorph.surjective c
    rw [Measure.map_map (measurable_const_add _) unitToCircleHomeomorph.continuous.measurable]
    have hcomp : ((unitToCircleHomeomorph u + ·) ∘ unitToCircleHomeomorph) =
        unitToCircleHomeomorph ∘ (u + ·) := by
      ext v
      exact ((AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero
        Real.two_pi_pos.ne').map_add u v).symm
    rw [hcomp, ← Measure.map_map unitToCircleHomeomorph.continuous.measurable
      (measurable_const_add u),
      (measurePreserving_add_left (volume : Measure UnitAddCircle) u).map_eq]
  have hhaar_prob : circleProbMeasure.IsAddHaarMeasure := by
    rw [circleProbMeasure_def]
    exact Measure.IsAddHaarMeasure.smul volume
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
  let K₀ : TopologicalSpace.PositiveCompacts Circle2Pi :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have h1 : μ = μ ↑K₀ • Measure.addHaarMeasure K₀ :=
    Measure.addHaarMeasure_unique μ K₀
  have h2 : circleProbMeasure = circleProbMeasure ↑K₀ • Measure.addHaarMeasure K₀ :=
    Measure.addHaarMeasure_unique circleProbMeasure K₀
  have hu1 : μ ↑K₀ = 1 := measure_univ
  have hu2 : circleProbMeasure ↑K₀ = 1 := measure_univ
  rw [h1, h2, hu1, hu2]

/-- `triplingMap` preserves normalized Lebesgue measure `circleProbMeasure`. -/
theorem measurePreserving_triplingMap :
    MeasurePreserving triplingMap circleProbMeasure circleProbMeasure := by
  have hmp1 : MeasurePreserving unitToCircleHomeomorph
      (volume : Measure UnitAddCircle) circleProbMeasure :=
    ⟨unitToCircleHomeomorph.continuous.measurable, map_volume_unitToCircleHomeomorph⟩
  have hmp2 : MeasurePreserving unitToCircleHomeomorph.symm
      circleProbMeasure (volume : Measure UnitAddCircle) := by
    refine ⟨unitToCircleHomeomorph.symm.continuous.measurable, ?_⟩
    rw [← map_volume_unitToCircleHomeomorph,
      Measure.map_map unitToCircleHomeomorph.symm.continuous.measurable
        unitToCircleHomeomorph.continuous.measurable]
    simp
  have hcomp : triplingMap =
      unitToCircleHomeomorph ∘ (Dynamics.circleMulMap 3) ∘ unitToCircleHomeomorph.symm := by
    ext θ
    obtain ⟨u, rfl⟩ := unitToCircleHomeomorph.surjective θ
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact (unitToCircleHomeomorph_semiconj u).symm
  rw [hcomp]
  exact (hmp1.comp (Dynamics.measurePreserving_circleMulMap (by decide : 1 ≤ 3))).comp hmp2

/-- `triplingMap` is ergodic with respect to `circleProbMeasure`. -/
theorem ergodic_triplingMap : Ergodic triplingMap circleProbMeasure := by
  have hmp : MeasurePreserving unitToCircleHomeomorph
      (volume : Measure UnitAddCircle) circleProbMeasure :=
    ⟨unitToCircleHomeomorph.continuous.measurable, map_volume_unitToCircleHomeomorph⟩
  exact hmp.ergodic_of_ergodic_semiconj
    (Dynamics.ergodic_circleMulMap (by decide : 2 ≤ 3))
    measurable_triplingMap unitToCircleHomeomorph_semiconj

/-- For `circleProbMeasure`-almost every $\theta \in \mathbb{S}^1$, the forward orbit
$\{g^k(\theta) \mid k \ge 0\}$ is dense in `Circle2Pi`. -/
theorem ae_denseRange_triplingMap_iterate :
    ∀ᵐ θ ∂circleProbMeasure, DenseRange (fun k : ℕ ↦ triplingMap^[k] θ) := by
  rw [← map_volume_unitToCircleHomeomorph,
    unitToCircleHomeomorph.measurableEmbedding.ae_map_iff]
  filter_upwards [Dynamics.ae_denseRange_circleMulMap_iterate (by decide : 2 ≤ 3)] with u hu
  have hfun : (fun k : ℕ ↦ triplingMap^[k] (unitToCircleHomeomorph u)) =
      unitToCircleHomeomorph ∘ (fun k : ℕ ↦ (Dynamics.circleMulMap 3)^[k] u) := by
    ext k
    exact (unitToCircleHomeomorph_semiconj.iterate_right k u).symm
  rw [hfun]
  exact unitToCircleHomeomorph.surjective.denseRange.comp hu unitToCircleHomeomorph.continuous

/-- `circleProbMeasure` has full topological support on `Circle2Pi` (assigns positive measure to
every nonempty open set). -/
instance instIsOpenPosMeasureCircleProbMeasure :
    Measure.IsOpenPosMeasure circleProbMeasure := by
  rw [circleProbMeasure_def]
  exact Measure.isOpenPosMeasure_smul volume
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

/-- Translation by $\pi$ preserves `circleProbMeasure`. -/
theorem measurePreserving_add_circlePi :
    MeasurePreserving (fun θ : Circle2Pi ↦ θ + circlePi) circleProbMeasure circleProbMeasure := by
  have hhaar : circleProbMeasure.IsAddLeftInvariant := by
    rw [circleProbMeasure_def]
    infer_instance
  simpa only [add_comm _ circlePi] using
    measurePreserving_add_left circleProbMeasure circlePi

/-! ### Periodic cosine observable on `Circle2Pi` -/

/-- The well-defined cosine function on `Circle2Pi = ℝ / 2πℤ`. -/
noncomputable def circleCos : Circle2Pi → ℝ :=
  Real.cos_periodic.lift

/-- Definitional unfolding of `circleCos`. -/
lemma circleCos_def : circleCos = Real.cos_periodic.lift := rfl

/-- Evaluating `circleCos` on a real angle $\theta \in \mathbb{R}$ gives $\cos\theta$. -/
@[simp]
lemma circleCos_coe (θ : ℝ) : circleCos (θ : Circle2Pi) = Real.cos θ := rfl

/-- `circleCos` is continuous on `Circle2Pi`. -/
@[fun_prop]
lemma continuous_circleCos : Continuous circleCos :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr Real.continuous_cos

/-- For all $\theta \in \mathbb{S}^1$, $|\cos\theta| \le 1$. -/
lemma abs_circleCos_le_one (θ : Circle2Pi) : |circleCos θ| ≤ 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H t => exact Real.abs_cos_le_one t

/-- For all $\theta \in \mathbb{S}^1$, $-1 \le \cos\theta$. -/
lemma circleCos_ge_neg_one (θ : Circle2Pi) : -1 ≤ circleCos θ :=
  (abs_le.mp (abs_circleCos_le_one θ)).1

/-- For all $\theta \in \mathbb{S}^1$, $\cos\theta \le 1$. -/
lemma circleCos_le_one (θ : Circle2Pi) : circleCos θ ≤ 1 :=
  (abs_le.mp (abs_circleCos_le_one θ)).2

/-- At $\theta = 0$, $\cos(0) = 1$. -/
@[simp]
lemma circleCos_zero : circleCos 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, circleCos_coe, Real.cos_zero]

/-- At $\theta = \pi$, $\cos(\pi) = -1$. -/
@[simp]
lemma circleCos_circlePi : circleCos circlePi = -1 := by
  rw [circlePi, circleCos_coe, Real.cos_pi]

/-- At $\theta = \pi/2$, $\cos(\pi/2) = 0$. -/
@[simp]
lemma circleCos_circlePiHalf : circleCos circlePiHalf = 0 := by
  rw [circlePiHalf, circleCos_coe, Real.cos_pi_div_two]

/-- At $\theta = 3\pi/2$, $\cos(3\pi/2) = 0$. -/
@[simp]
lemma circleCos_circleThreePiHalf : circleCos circleThreePiHalf = 0 := by
  rw [circleThreePiHalf, circleCos_coe]
  have h : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- For every $\theta \ne 0$ in `Circle2Pi`, $\cos\theta < 1$. -/
lemma circleCos_lt_one_of_ne_zero {θ : Circle2Pi} (hθ : θ ≠ 0) : circleCos θ < 1 := by
  refine lt_of_le_of_ne (circleCos_le_one θ) fun heq ↦ hθ ?_
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    rw [circleCos_coe, Real.cos_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [zsmul_eq_mul]; linarith⟩

/-- For every $\theta \ne \pi$ in `Circle2Pi`, $-1 < \cos\theta$. -/
lemma neg_one_lt_circleCos_of_ne_circlePi {θ : Circle2Pi} (hθ : θ ≠ circlePi) :
    -1 < circleCos θ := by
  refine lt_of_le_of_ne (circleCos_ge_neg_one θ) fun heq ↦ hθ ?_
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    rw [circleCos_coe] at heq
    have hpi : Real.cos (t - Real.pi) = 1 := by
      rw [Real.cos_sub_pi, ← heq, neg_neg]
    rw [Real.cos_eq_one_iff] at hpi
    obtain ⟨k, hk⟩ := hpi
    rw [circlePi, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [zsmul_eq_mul]; linarith⟩

/-- Half-period antisymmetry: $\cos(\theta + \pi) = -\cos\theta$ on `Circle2Pi`. -/
@[simp]
lemma circleCos_add_circlePi (θ : Circle2Pi) : circleCos (θ + circlePi) = -circleCos θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    rw [circlePi, ← QuotientAddGroup.mk_add, circleCos_coe, circleCos_coe, Real.cos_add_pi]

/-- Along the $2$-periodic orbit of $\pi/2$, $\cos(g^n(\pi/2)) = 0$ for all $n \ge 0$. -/
@[simp]
lemma circleCos_iterate_triplingMap_circlePiHalf (n : ℕ) :
    circleCos (triplingMap^[n] circlePiHalf) = 0 := by
  rw [iterate_triplingMap_circlePiHalf]
  split_ifs <;> simp

/-! ### Symbolic coding of unstable periodic orbits (UPOs) -/

/-- Symbolic angle formula $\theta(a) = 2\pi \sum_{i=1}^N a_i \frac{3^{N-i}}{3^N - 1}$ in
`Circle2Pi` for ternary coding sequence $a$ of period $N \ge 1$
(0-indexed: $i \mapsto a_{i-1}$). -/
noncomputable def upoAngle (N : ℕ) (a : ℕ → ℕ) : Circle2Pi :=
  ↑(2 * Real.pi * ∑ i ∈ Finset.range N, (a i : ℝ) * (3 : ℝ) ^ (N - 1 - i) / ((3 : ℝ) ^ N - 1))

/-- Definitional unfolding of `upoAngle`. -/
lemma upoAngle_def (N : ℕ) (a : ℕ → ℕ) :
    upoAngle N a = ↑(2 * Real.pi *
      ∑ i ∈ Finset.range N, (a i : ℝ) * (3 : ℝ) ^ (N - 1 - i) / ((3 : ℝ) ^ N - 1)) := rfl

private lemma three_pow_sub_one_pos {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < (3 : ℝ) ^ N - 1 := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  linarith [one_lt_pow₀ h3 (by omega : N ≠ 0)]

/-- Applying `triplingMap` to `upoAngle N a` cyclically shifts the coding sequence one step to
the left. -/
theorem triplingMap_upoAngle {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℕ) :
    triplingMap (upoAngle N a) =
      upoAngle N (fun k ↦ if k + 1 < N then a (k + 1) else a 0) := by
  have hden : ((3 : ℝ) ^ N - 1) ≠ 0 := (three_pow_sub_one_pos hN).ne'
  rw [upoAngle, upoAngle, triplingMap_coe, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
    AddCircle.coe_eq_zero_iff]
  refine ⟨(a 0 : ℤ), ?_⟩
  rw [zsmul_eq_mul]
  rcases Nat.exists_eq_add_of_le' hN with ⟨m, rfl⟩
  have h0 : 3 * (2 * Real.pi * ((a 0 : ℝ) * (3 : ℝ) ^ (m + 1 - 1 - 0) /
      ((3 : ℝ) ^ (m + 1) - 1))) =
      2 * Real.pi * (a 0 : ℝ) + 2 * Real.pi * ((a 0 : ℝ) / ((3 : ℝ) ^ (m + 1) - 1)) := by
    have hexp : m + 1 - 1 - 0 = m := by omega
    have hpow : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by rw [pow_succ]; ring
    rw [hexp]
    have hnum : (3 : ℝ) ^ (m + 1) * (a 0 : ℝ) =
        (a 0 : ℝ) * ((3 : ℝ) ^ (m + 1) - 1) + (a 0 : ℝ) := by ring
    calc
      3 * (2 * Real.pi * ((a 0 : ℝ) * (3 : ℝ) ^ m / ((3 : ℝ) ^ (m + 1) - 1)))
          = 2 * Real.pi * (((3 * (3 : ℝ) ^ m) * (a 0 : ℝ)) / ((3 : ℝ) ^ (m + 1) - 1)) := by ring
      _ = 2 * Real.pi * (((3 : ℝ) ^ (m + 1) * (a 0 : ℝ)) / ((3 : ℝ) ^ (m + 1) - 1)) := by
          rw [← hpow]
      _ = 2 * Real.pi * (((a 0 : ℝ) * ((3 : ℝ) ^ (m + 1) - 1) + (a 0 : ℝ)) /
            ((3 : ℝ) ^ (m + 1) - 1)) := by rw [hnum]
      _ = 2 * Real.pi * (a 0 : ℝ) + 2 * Real.pi * ((a 0 : ℝ) / ((3 : ℝ) ^ (m + 1) - 1)) := by
          rw [add_div, mul_div_cancel_right₀ _ hden]
          ring
  have hrest :
      ∑ x ∈ Finset.range m,
        3 * (2 * Real.pi * ((a (x + 1) : ℝ) * (3 : ℝ) ^ (m + 1 - 1 - (x + 1)) /
          ((3 : ℝ) ^ (m + 1) - 1))) =
      2 * Real.pi * ∑ k ∈ Finset.range m,
        (a (k + 1) : ℝ) * (3 : ℝ) ^ (m + 1 - 1 - k) / ((3 : ℝ) ^ (m + 1) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hexp : m + 1 - 1 - k = (m + 1 - 1 - (k + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hLHS :
      3 * (2 * Real.pi *
        ∑ i ∈ Finset.range (m + 1),
          (a i : ℝ) * (3 : ℝ) ^ (m + 1 - 1 - i) / ((3 : ℝ) ^ (m + 1) - 1)) =
      2 * Real.pi * (a 0 : ℝ) +
        2 * Real.pi *
          ((a 0 : ℝ) / ((3 : ℝ) ^ (m + 1) - 1) +
            ∑ k ∈ Finset.range m,
              (a (k + 1) : ℝ) * (3 : ℝ) ^ (m + 1 - 1 - k) / ((3 : ℝ) ^ (m + 1) - 1)) := by
    rw [Finset.sum_range_succ', mul_add, mul_add]
    have hmul :
        3 * (2 * Real.pi *
          ∑ i ∈ Finset.range m,
            (a (i + 1) : ℝ) * (3 : ℝ) ^ (m + 1 - 1 - (i + 1)) / ((3 : ℝ) ^ (m + 1) - 1)) =
        ∑ x ∈ Finset.range m,
          3 * (2 * Real.pi * ((a (x + 1) : ℝ) * (3 : ℝ) ^ (m + 1 - 1 - (x + 1)) /
            ((3 : ℝ) ^ (m + 1) - 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hmul, h0, hrest]
    ring
  have hRHS :
      ∑ i ∈ Finset.range (m + 1),
        ((if i + 1 < m + 1 then a (i + 1) else a 0 : ℕ) : ℝ) *
          (3 : ℝ) ^ (m + 1 - 1 - i) / ((3 : ℝ) ^ (m + 1) - 1) =
      (a 0 : ℝ) / ((3 : ℝ) ^ (m + 1) - 1) +
        ∑ k ∈ Finset.range m,
          (a (k + 1) : ℝ) * (3 : ℝ) ^ (m + 1 - 1 - k) / ((3 : ℝ) ^ (m + 1) - 1) := by
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
    simp [hk_lt]
  rw [hLHS, hRHS]
  push_cast
  ring

private lemma upoAngle_eq_of_eqOn {N : ℕ} {a b : ℕ → ℕ}
    (h : ∀ k ∈ Finset.range N, a k = b k) : upoAngle N a = upoAngle N b := by
  simp only [upoAngle]
  congr 2
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]

/-- Applying `triplingMap` $n$ times to `upoAngle N a` cyclically shifts the coding sequence by
$n$ positions modulo $N$. -/
theorem triplingMap_iterate_upoAngle {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℕ) (n : ℕ) :
    triplingMap^[n] (upoAngle N a) = upoAngle N (fun k ↦ a ((k + n) % N)) := by
  induction n generalizing a with
  | zero =>
    simp only [iterate_zero, id_eq, add_zero]
    exact upoAngle_eq_of_eqOn fun k hk ↦ by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
  | succ m ih =>
    rw [iterate_succ_apply, triplingMap_upoAngle hN, ih]
    refine upoAngle_eq_of_eqOn fun k _ ↦ ?_
    have hlt : (k + m) % N < N := Nat.mod_lt _ (by omega)
    rcases Nat.lt_or_ge ((k + m) % N + 1) N with h1 | h1
    · simp only [h1, ↓reduceIte]
      have hmod : (k + m + 1) % N = (k + m) % N + 1 := by
        rw [Nat.add_mod (k + m) 1 N, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt h1]
      exact congrArg a hmod.symm
    · have heq : (k + m) % N + 1 = N := by omega
      have hnot : ¬ ((k + m) % N + 1 < N) := by omega
      simp only [hnot, ↓reduceIte]
      have hmod : (k + m + 1) % N = 0 := by
        rcases eq_or_ne N 1 with rfl | hN1
        · exact Nat.mod_one (k + m + 1)
        · rw [Nat.add_mod (k + m) 1 N, Nat.mod_eq_of_lt (by omega : 1 < N), heq, Nat.mod_self]
      exact congrArg a hmod.symm

/-- For every $N \ge 1$ and every coding sequence $a : \mathbb{N} \to \mathbb{N}$,
`upoAngle N a` is a periodic point of period $N$ for `triplingMap`. -/
@[simp]
theorem iterate_triplingMap_upoAngle_period {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℕ) :
    triplingMap^[N] (upoAngle N a) = upoAngle N a := by
  rw [triplingMap_iterate_upoAngle hN]
  exact upoAngle_eq_of_eqOn fun k hk ↦ by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]

private def ternaryDigit (N m i : ℕ) : ℕ :=
  (m / 3 ^ (N - 1 - i)) % 3

private lemma ternaryDigit_lt_three (N m i : ℕ) : ternaryDigit N m i < 3 :=
  Nat.mod_lt _ (by decide)

private lemma sum_ternaryDigit_mul_pow (N : ℕ) :
    ∀ m : ℕ, m < 3 ^ N →
      ∑ i ∈ Finset.range N, ternaryDigit N m i * 3 ^ (N - 1 - i) = m := by
  induction N with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    simp [hm0]
  | succ N ih =>
    intro m hm
    rw [Finset.sum_range_succ']
    have hdiv_lt : m / 3 ^ N < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hm
    have hterm0 : ternaryDigit (N + 1) m 0 * 3 ^ (N + 1 - 1 - 0) = (m / 3 ^ N) * 3 ^ N := by
      simp [ternaryDigit, Nat.mod_eq_of_lt hdiv_lt]
    have hrest :
        ∑ k ∈ Finset.range N, ternaryDigit (N + 1) m (k + 1) * 3 ^ (N + 1 - 1 - (k + 1)) =
          m % 3 ^ N := by
      have hsub : ∀ k ∈ Finset.range N,
          ternaryDigit (N + 1) m (k + 1) * 3 ^ (N + 1 - 1 - (k + 1)) =
            ternaryDigit N (m % 3 ^ N) k * 3 ^ (N - 1 - k) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hexp : N + 1 - 1 - (k + 1) = N - 1 - k := by omega
        rw [hexp]
        congr 1
        simp only [ternaryDigit, hexp]
        have hpow_dvd : 3 ^ (N - 1 - k) * 3 ∣ 3 ^ N := by
          have hadd : (N - 1 - k) + 1 ≤ N := by omega
          rw [← pow_succ]
          exact Nat.pow_dvd_pow 3 hadd
        obtain ⟨q, hq⟩ := hpow_dvd
        have hdecomp : ∃ s, m = m % 3 ^ N + 3 ^ (N - 1 - k) * (3 * s) := by
          refine ⟨q * (m / 3 ^ N), ?_⟩
          calc
            m = m % 3 ^ N + 3 ^ N * (m / 3 ^ N) := (Nat.mod_add_div m (3 ^ N)).symm
            _ = m % 3 ^ N + (3 ^ (N - 1 - k) * 3 * q) * (m / 3 ^ N) := by rw [hq]
            _ = m % 3 ^ N + 3 ^ (N - 1 - k) * (3 * (q * (m / 3 ^ N))) := by ring
        rcases hdecomp with ⟨s, hs⟩
        conv_lhs => rw [hs]
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      rw [Finset.sum_congr rfl hsub]
      exact ih (m % 3 ^ N) (Nat.mod_lt _ (by positivity))
    rw [hterm0, hrest, mul_comm (m / 3 ^ N)]
    exact Nat.mod_add_div m (3 ^ N)

/-- Every periodic point $\theta \in \mathbb{S}^1$ with $g^N(\theta) = \theta$ ($N \ge 1$) is of
the form `upoAngle N a` for some ternary sequence $a : \mathbb{N} \to \{0, 1, 2\}$. -/
theorem exists_upoCoding_of_isPeriodicPt {N : ℕ} (hN : 1 ≤ N) {θ : Circle2Pi}
    (hθ : triplingMap^[N] θ = θ) :
    ∃ a : ℕ → ℕ, (∀ i, a i < 3) ∧ upoAngle N a = θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    have hiter : ∀ n : ℕ,
        triplingMap^[n] (t : Circle2Pi) = (((3 : ℝ) ^ n * t : ℝ) : Circle2Pi) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [iterate_succ_apply', ih, triplingMap_coe]
        ring_nf
    rw [hiter N, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff] at hθ
    obtain ⟨k, hk⟩ := hθ
    rw [zsmul_eq_mul] at hk
    have hden_pos : (0 : ℝ) < (3 : ℝ) ^ N - 1 := three_pow_sub_one_pos hN
    let D : ℕ := 3 ^ N - 1
    have hD_pos : 0 < D := by
      have : 1 < 3 ^ N := one_lt_pow₀ (by norm_num) (by omega)
      omega
    have hD_cast : (D : ℝ) = (3 : ℝ) ^ N - 1 := by
      have : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by decide)
      simp [D, Nat.cast_sub this]
    let m : ℕ := (k % (D : ℤ)).toNat
    have hm_lt_D : m < D := by
      have hlt : k % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos k (by positivity)
      omega
    have hm_lt_pow : m < 3 ^ N := by omega
    refine ⟨ternaryDigit N m, ternaryDigit_lt_three N m, ?_⟩
    rw [upoAngle, ← hD_cast]
    have hsum_eq :
        ∑ i ∈ Finset.range N, (ternaryDigit N m i : ℝ) * (3 : ℝ) ^ (N - 1 - i) / (D : ℝ) =
          (m : ℝ) / (D : ℝ) := by
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast sum_ternaryDigit_mul_pow N m hm_lt_pow
    rw [hsum_eq, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-(k / (D : ℤ)), ?_⟩
    rw [zsmul_eq_mul]
    have ht : t = 2 * Real.pi * (k : ℝ) / (D : ℝ) := by
      have h1 : (D : ℝ) * t = (k : ℝ) * (2 * Real.pi) := by
        rw [hD_cast]
        linarith
      exact eq_div_of_mul_eq (by exact_mod_cast hD_pos.ne') (by linarith)
    have hkm : (m : ℝ) - (k : ℝ) = -(((k / (D : ℤ) : ℤ) : ℝ)) * (D : ℝ) := by
      have h0 : 0 ≤ k % (D : ℤ) := Int.emod_nonneg k (by positivity)
      have hm_eq : (m : ℤ) = k % (D : ℤ) := Int.toNat_of_nonneg h0
      have hdiv := Int.mul_ediv_add_emod k (D : ℤ)
      have hdiv_real : (D : ℝ) * ((k / (D : ℤ) : ℤ) : ℝ) + (m : ℝ) = (k : ℝ) := by
        exact_mod_cast (by linarith [hdiv, hm_eq] : (D : ℤ) * (k / (D : ℤ)) + (m : ℤ) = k)
      linarith
    have hD_ne : (D : ℝ) ≠ 0 := by positivity
    rw [ht]
    symm
    calc
      2 * Real.pi * ((m : ℝ) / (D : ℝ)) - 2 * Real.pi * (k : ℝ) / (D : ℝ)
          = 2 * Real.pi * (((m : ℝ) - (k : ℝ)) / (D : ℝ)) := by ring
      _ = 2 * Real.pi * ((-(((k / (D : ℤ) : ℤ) : ℝ)) * (D : ℝ)) / (D : ℝ)) := by rw [hkm]
      _ = -(((k / (D : ℤ) : ℤ) : ℝ)) * (2 * Real.pi) := by
          rw [mul_div_cancel_right₀ _ hD_ne]
          ring
      _ = ((-(k / (D : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring

/-- The tripling map `triplingMap` is surjective on `Circle2Pi`. -/
theorem triplingMap_surjective : Function.Surjective triplingMap := by
  intro θ
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    refine ⟨((t / 3 : ℝ) : Circle2Pi), ?_⟩
    rw [triplingMap_coe]
    ring_nf

/-- For `s : Set Circle2Pi`, `circleProbMeasure s = 0` iff
`(volume : Measure Circle2Pi) s = 0`. -/
lemma circleProbMeasure_eq_zero_iff_volume {s : Set Circle2Pi} :
    circleProbMeasure s = 0 ↔ (volume : Measure Circle2Pi) s = 0 := by
  rw [circleProbMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero]
  have hne : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  exact ⟨fun h ↦ h.resolve_left hne, fun h ↦ Or.inr h⟩

/-- For measurable `s : Set Circle2Pi`, `circleProbMeasure s = 1` implies `volume sᶜ = 0`. -/
lemma volume_compl_eq_zero_of_circleProbMeasure_eq_one {s : Set Circle2Pi}
    (hs : MeasurableSet s) (h : circleProbMeasure s = 1) :
    (volume : Measure Circle2Pi) sᶜ = 0 := by
  rw [← circleProbMeasure_eq_zero_iff_volume, measure_compl hs (measure_ne_top _ _), h,
    measure_univ, tsub_self]

end Papers.arxiv_2405_11680
