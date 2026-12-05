module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Jaćimović and David Kalaj, "Conformal and holomorphic barycenters in hyperbolic balls",
arXiv:2410.02257, https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024
Vladimir Jaćimović and David Kalaj, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2410_02257.GeodesicConvexity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hyperbolic Potentials and Theorem 3.1 in Poincaré and Bergman Balls

This module formalizes Section 3 (Lusin's condition (N), the Poincaré potential `G` in `\ref{hane}`,
the Bergman potential `L` in `\ref{marte}`, and Theorem 3.1 in `\ref{prop2}`) of Vladimir
Jaćimović and David Kalaj, *"Conformal and holomorphic barycenters in hyperbolic balls"*
(`arXiv:2410.02257`):

* Lusin's condition (N) (`SatisfiesPoincareLusinN`, `SatisfiesBergmanLusinN`) for measures on the
  unit ball under Möbius transformations and holomorphic automorphisms, along with verification for
  the Poincaré measure `poincareMeasure`, Bergman measure `bergmanMeasure`, and counting measure
  `Measure.count`.
* The Poincaré and Bergman potential functionals `poincarePotential` (`\ref{hane}`) and
  `bergmanPotential` (`\ref{marte}`), their `log cosh²` distance representations, dominated
  integrability under finite mass and boundary logarithmic moment integrability
  `IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) A μ`, continuity, strict geodesic convexity,
  and boundary coercivity `G(x) → +∞`, `L(z) → +∞` as `‖x‖, ‖z‖ → 1⁻`, for `μ`-measurable
  (`NullMeasurableSet`) subsets `A ⊆ ball 0 1`.
* **Theorem 3.1** (`\ref{prop2}`): existence and uniqueness of global minimizers
  (`existsUnique_isMinOn_poincarePotential` and `existsUnique_isMinOn_bergmanPotential`), plus a
  sharpness counterexample (`theorem_3_1_requires_boundary_log_integrability`) using the hyperbolic
  measure `poincareMeasure ℂ = bergmanMeasure ℂ` (which satisfies Lusin's condition (N)) and a
  disjoint union of concentric annuli `rapidBoundaryAnnuli ⊆ ball (0 : ℂ) 1` of finite positive
  hyperbolic measure where the potential integral diverges to `+∞` at every point of the unit disc.

## Main declarations

* `Papers.arxiv_2410_02257.SatisfiesPoincareLusinN`,
  `Papers.arxiv_2410_02257.SatisfiesBergmanLusinN`: Lusin's condition (N) under ball
  automorphisms.
* `Papers.arxiv_2410_02257.poincarePotential`, `Papers.arxiv_2410_02257.bergmanPotential`:
  Poincaré (`\ref{hane}`) and Bergman (`\ref{marte}`) potentials.
* `Papers.arxiv_2410_02257.strictlyGeodesicallyConvexOn_poincarePotential`,
  `Papers.arxiv_2410_02257.strictlyGeodesicallyConvexOn_bergmanPotential`: strict geodesic
  convexity of hyperbolic potentials.
* `Papers.arxiv_2410_02257.existsUnique_isMinOn_poincarePotential`,
  `Papers.arxiv_2410_02257.existsUnique_isMinOn_bergmanPotential`: Theorem 3.1 (`\ref{prop2}`,
  parts 1 and 2).
* `Papers.arxiv_2410_02257.theorem_3_1_requires_boundary_log_integrability`: sharpness
  counterexample for the hyperbolic measure on `ball (0 : ℂ) 1`.

## Source correspondence

* Section 3 (Lusin's condition (N)): `SatisfiesPoincareLusinN`, `SatisfiesBergmanLusinN`,
  `satisfiesPoincareLusinN_poincareMeasure`, `satisfiesBergmanLusinN_bergmanMeasure`,
  `satisfiesPoincareLusinN_count`, `satisfiesBergmanLusinN_count`.
* `\ref{hane}`, `\ref{marte}`, `\ref{prop2}` (Section 3, Theorem 3.1): `poincarePotential`,
  `bergmanPotential`, `poincarePotential_eq_integral_logCoshSq`,
  `bergmanPotential_eq_integral_logCoshSq`, `existsUnique_isMinOn_poincarePotential`,
  `existsUnique_isMinOn_bergmanPotential`.

## Formalization notes

* In Theorem 3.1 (`\ref{prop2}` in `arXiv:2410.02257`), the hypotheses `0 < μ(A) < +∞` and
  Lusin's condition (N) are stated without an explicit boundary integrability condition on
  `y ↦ log(1 - ‖y‖²)` when `A` accumulates at `∂B`. Even for the Poincaré/Bergman hyperbolic
  measure `Λ` on the unit disc `ball (0 : ℂ) 1` (which satisfies Lusin's condition (N)), the
  measurable union of concentric annuli `rapidBoundaryAnnuli ⊆ ball (0 : ℂ) 1` has
  `0 < Λ(rapidBoundaryAnnuli) < +∞` yet the non-negative potential integrand
  `log cosh² d(x, y)` has Lebesgue integral `+∞` at every `x ∈ ball (0 : ℂ) 1`
  (see `theorem_3_1_requires_boundary_log_integrability`).
-/

@[expose] public section

namespace Papers.arxiv_2410_02257

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### Lusin's Condition (N) on Poincaré and Bergman Balls -/

section LusinCondition

/-- Lusin's condition (N) on the Poincaré unit ball: every `μ`-null measurable subset `D ⊆ B`
is mapped to a `μ`-null set by every Möbius transformation `poincareMoebius U a` (`a ∈ B`). -/
def SatisfiesPoincareLusinN {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ ⦃D : Set E⦄, MeasurableSet D → D ⊆ ball (0 : E) 1 → μ D = 0 →
    ∀ (U : E ≃ₗᵢ[ℝ] E) {a : E}, a ∈ ball (0 : E) 1 → μ (poincareMoebius U a '' D) = 0

/-- Lusin's condition (N) on the Bergman unit ball: every `μ`-null measurable subset `D ⊆ B`
is mapped to a `μ`-null set by every holomorphic automorphism `bergmanAut U a` (`a ∈ B`). -/
def SatisfiesBergmanLusinN {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ ⦃D : Set E⦄, MeasurableSet D → D ⊆ ball (0 : E) 1 → μ D = 0 →
    ∀ (U : E ≃ₗᵢ[ℂ] E) {a : E}, a ∈ ball (0 : E) 1 → μ (bergmanAut U a '' D) = 0

/-- The Poincaré hyperbolic measure satisfies Lusin's condition (N). -/
theorem satisfiesPoincareLusinN_poincareMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] :
    SatisfiesPoincareLusinN (poincareMeasure E) := by
  intro D hD hD_sub hD_zero U a ha
  rw [poincareMeasure_image_poincareMoebius U ha hD hD_sub, hD_zero]

/-- The Bergman hyperbolic measure satisfies Lusin's condition (N). -/
theorem satisfiesBergmanLusinN_bergmanMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] :
    SatisfiesBergmanLusinN (bergmanMeasure E) := by
  intro D hD hD_sub hD_zero U a ha
  rw [bergmanMeasure_image_bergmanAut U ha hD hD_sub, hD_zero]

/-- The counting measure `Measure.count` satisfies Lusin's condition (N) on the Poincaré ball. -/
theorem satisfiesPoincareLusinN_count {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E] :
    SatisfiesPoincareLusinN (Measure.count : Measure E) := by
  intro D _ _ hD_zero U a _
  have hD_empty : D = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hle : Measure.count ({x} : Set E) ≤ Measure.count D :=
      measure_mono (Set.singleton_subset_iff.mpr hx)
    rw [Measure.count_singleton, hD_zero] at hle
    exact absurd hle (by norm_num)
  simp [hD_empty]

/-- The counting measure `Measure.count` satisfies Lusin's condition (N) on the Bergman ball. -/
theorem satisfiesBergmanLusinN_count {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [MeasurableSpace E] [MeasurableSingletonClass E] :
    SatisfiesBergmanLusinN (Measure.count : Measure E) := by
  intro D _ _ hD_zero U a _
  have hD_empty : D = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hle : Measure.count ({x} : Set E) ≤ Measure.count D :=
      measure_mono (Set.singleton_subset_iff.mpr hx)
    rw [Measure.count_singleton, hD_zero] at hle
    exact absurd hle (by norm_num)
  simp [hD_empty]

end LusinCondition

/-! ### Poincaré and Bergman Potentials and Kernel Bounds -/

section PotentialDefs

/-- The Poincaré potential functional `G(x)` (`\ref{hane}`):
`G(x) = -∫ y in A, log ((1 - ‖x‖²)(1 - ‖y‖²) / (‖x - y‖² + (1 - ‖y‖²)(1 - ‖x‖²))) dμ(y)`. -/
noncomputable def poincarePotential {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (A : Set E) (x : E) : ℝ :=
  -∫ y in A, Real.log ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / poincareDenom x y) ∂μ

/-- The Bergman potential functional `L(z)` (`\ref{marte}`):
`L(z) = -∫ w in A, log ((1 - ‖z‖²)(1 - ‖w‖²) / |1 - ⟪z, w⟫|²) dμ(w)`. -/
noncomputable def bergmanPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] (μ : Measure E) (A : Set E) (z : E) : ℝ :=
  -∫ w in A, Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪z, w⟫_ℂ‖ ^ 2) ∂μ

lemma poincarePotential_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (A : Set E) (x : E) :
    poincarePotential μ A x =
      -∫ y in A, Real.log ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / poincareDenom x y) ∂μ := rfl

lemma bergmanPotential_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] (μ : Measure E) (A : Set E) (z : E) :
    bergmanPotential μ A z =
      -∫ w in A, Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪z, w⟫_ℂ‖ ^ 2) ∂μ := rfl

/-- Kernel domination bound on `ball (0 : E) 1`:
`0 ≤ logCoshSq (poincareDist x y) ≤ Real.log (5 / (1 - ‖x‖ ^ 2)) - Real.log (1 - ‖y‖ ^ 2)`. -/
lemma logCoshSq_poincareDist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    logCoshSq (poincareDist x y) ≤ Real.log (5 / (1 - ‖x‖ ^ 2)) - Real.log (1 - ‖y‖ ^ 2) := by
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hxy : ‖x - y‖ ≤ 2 := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 := by linarith
  have hden_le : poincareDenom x y ≤ 5 := by
    rw [poincareDenom_def]
    have h1 : ‖x - y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x - y)]
    have h2 : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≤ 1 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    linarith
  have hden_pos : 0 < poincareDenom x y := poincareDenom_pos hx hy
  have hdiv_le : poincareDenom x y / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) ≤
      5 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) :=
    div_le_div_of_nonneg_right hden_le (mul_nonneg hx1.le hy1.le)
  rw [logCoshSq_def, cosh_sq_poincareDist hx hy]
  calc Real.log (poincareDenom x y / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)))
      ≤ Real.log (5 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) :=
        Real.log_le_log (div_pos hden_pos (mul_pos hx1 hy1)) hdiv_le
    _ = Real.log (5 / (1 - ‖x‖ ^ 2)) - Real.log (1 - ‖y‖ ^ 2) := by
        rw [← div_div, Real.log_div (by positivity) hy1.ne']

/-- Kernel domination bound on the Bergman ball:
`0 ≤ logCoshSq (bergmanDist z w) ≤ Real.log (4 / (1 - ‖z‖ ^ 2)) - Real.log (1 - ‖w‖ ^ 2)`. -/
lemma logCoshSq_bergmanDist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    logCoshSq (bergmanDist z w) ≤ Real.log (4 / (1 - ‖z‖ ^ 2)) - Real.log (1 - ‖w‖ ^ 2) := by
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hnum_le : ‖1 - ⟪w, z⟫_ℂ‖ ≤ 2 := by
    calc ‖1 - ⟪w, z⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪w, z⟫_ℂ‖ := norm_sub_le 1 ⟪w, z⟫_ℂ
      _ ≤ 1 + ‖w‖ * ‖z‖ := by
        rw [norm_one]
        gcongr
        exact norm_inner_le_norm w z
      _ ≤ 2 := by nlinarith [norm_nonneg w, norm_nonneg z]
  have hnum_sq : ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - ⟪w, z⟫_ℂ)]
  have hdiv_le : ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) ≤
      4 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) :=
    div_le_div_of_nonneg_right hnum_sq (mul_nonneg hz1.le hw1.le)
  have hpos : 0 < ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
    rw [← cosh_sq_bergmanDist hz hw]
    positivity
  rw [logCoshSq_def, cosh_sq_bergmanDist hz hw]
  calc Real.log (‖1 - ⟪w, z⟫_ℂ‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)))
      ≤ Real.log (4 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))) :=
        Real.log_le_log hpos hdiv_le
    _ = Real.log (4 / (1 - ‖z‖ ^ 2)) - Real.log (1 - ‖w‖ ^ 2) := by
        rw [← div_div, Real.log_div (by positivity) hw1.ne']

private lemma exists_measurable_ball_subset_ae_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1) :
    ∃ B ⊆ ball (0 : E) 1, MeasurableSet B ∧ μ.restrict A = μ.restrict B ∧ μ B = μ A := by
  obtain ⟨B, hBA, hB_meas, hBA_ae⟩ := hA_meas.exists_measurable_subset_ae_eq
  exact ⟨B, hBA.trans hA_sub, hB_meas, Measure.restrict_congr_set hBA_ae.symm, measure_congr hBA_ae⟩

private lemma exists_closedBall_inter_pos {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {B : Set E}
    (hB_meas : MeasurableSet B) (hB_sub : B ⊆ ball (0 : E) 1)
    (hB_pos : 0 < μ B) (hB_fin : μ B < ⊤) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ MeasurableSet (B ∩ closedBall (0 : E) r₀) ∧
      0 < μ.real (B ∩ closedBall (0 : E) r₀) ∧ μ (B ∩ closedBall (0 : E) r₀) < ⊤ := by
  have hB_eq : B = ⋃ n : ℕ, B ∩ closedBall (0 : E) (1 - 1 / ((n : ℝ) + 2)) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    refine ⟨fun hyB ↦ ?_, fun ⟨_, hyB, _⟩ ↦ hyB⟩
    have h1y : 0 < 1 - ‖y‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hB_sub hyB))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖y‖))
    refine ⟨n, hyB, ?_⟩
    rw [div_lt_iff₀ h1y] at hn
    have hinv : 1 / ((n : ℝ) + 2) ≤ 1 - ‖y‖ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hmono : Monotone (fun n : ℕ ↦ B ∩ closedBall (0 : E) (1 - 1 / ((n : ℝ) + 2))) := by
    intro m n hmn
    refine inter_subset_inter_right B (closedBall_subset_closedBall ?_)
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2) hle]
  have htend :
      Tendsto (fun n : ℕ ↦ μ (B ∩ closedBall (0 : E) (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (μ B)) := by
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [← hB_eq] at hlim
  obtain ⟨N, hN_pos⟩ := ((tendsto_order.mp htend).1 0 hB_pos).exists
  refine ⟨1 - 1 / ((N : ℝ) + 2), ?_, ?_, hB_meas.inter measurableSet_closedBall, ?_, ?_⟩
  · have hdiv : 1 / ((N : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    linarith
  · linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]
  · exact ENNReal.toReal_pos hN_pos.ne' ((measure_mono inter_subset_left).trans_lt hB_fin).ne
  · exact (measure_mono inter_subset_left).trans_lt hB_fin

end PotentialDefs

/-! ### Poincaré Potential Analysis and Theorem 3.1(1) (`\ref{prop2}`) -/

section PoincarePotentialAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Continuity of `y ↦ logCoshSq (poincareDist x y)` on `ball (0 : E) 1`
for `x ∈ ball (0 : E) 1`. -/
lemma continuousOn_logCoshSq_poincareDist_right {x : E} (hx : x ∈ ball (0 : E) 1) :
    ContinuousOn (fun y ↦ logCoshSq (poincareDist x y)) (ball (0 : E) 1) := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have heq : EqOn (fun y ↦ logCoshSq (poincareDist x y))
      (fun y ↦ Real.log (poincareDenom x y / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))))
      (ball (0 : E) 1) := fun y hy ↦ by
    dsimp only
    rw [logCoshSq_def, cosh_sq_poincareDist hx' (mem_ball_zero_iff.mp hy)]
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.log ?_ fun y hy ↦ ?_
  · refine ContinuousOn.div ?_ ?_ fun y hy ↦ ?_
    · rw [funext fun y ↦ poincareDenom_def x y]
      fun_prop
    · fun_prop
    · have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
      have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      positivity
  · have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have hd : 0 < poincareDenom x y := poincareDenom_pos hx' hy'
    positivity

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Joint continuity of `(x, y) ↦ logCoshSq (poincareDist x y)` on `ball 0 1 ×ˢ ball 0 1`. -/
lemma continuousOn_logCoshSq_poincareDist_prod :
    ContinuousOn (fun p : E × E ↦ logCoshSq (poincareDist p.1 p.2))
      (ball (0 : E) 1 ×ˢ ball (0 : E) 1) := by
  have heq : EqOn (fun p : E × E ↦ logCoshSq (poincareDist p.1 p.2))
      (fun p : E × E ↦ Real.log (poincareDenom p.1 p.2 / ((1 - ‖p.1‖ ^ 2) * (1 - ‖p.2‖ ^ 2))))
      (ball (0 : E) 1 ×ˢ ball (0 : E) 1) := fun p hp ↦ by
    dsimp only
    rw [logCoshSq_def,
      cosh_sq_poincareDist (mem_ball_zero_iff.mp hp.1) (mem_ball_zero_iff.mp hp.2)]
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.log ?_ fun p hp ↦ ?_
  · refine ContinuousOn.div ?_ ?_ fun p hp ↦ ?_
    · rw [funext fun p : E × E ↦ poincareDenom_def p.1 p.2]
      fun_prop
    · fun_prop
    · have h1 : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1, mem_ball_zero_iff.mp hp.1]
      have h2 : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2, mem_ball_zero_iff.mp hp.2]
      positivity
  · have h1 : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1, mem_ball_zero_iff.mp hp.1]
    have h2 : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2, mem_ball_zero_iff.mp hp.2]
    have hd : 0 < poincareDenom p.1 p.2 :=
      poincareDenom_pos (mem_ball_zero_iff.mp hp.1) (mem_ball_zero_iff.mp hp.2)
    positivity

/-- Integrability of `y ↦ logCoshSq (poincareDist x y)` on `A ⊆ ball (0 : E) 1` when `μ A < ⊤` and
`y ↦ Real.log (1 - ‖y‖ ^ 2)` is integrable on `A`. -/
theorem integrableOn_logCoshSq_poincareDist {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) A μ)
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    IntegrableOn (fun y ↦ logCoshSq (poincareDist x y)) A μ := by
  obtain ⟨B, hB_sub, hB_meas, hrest, hB_eq⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  have hB_fin : μ B < ⊤ := hB_eq ▸ hA_fin
  have hB_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) B μ := by rwa [IntegrableOn, ← hrest]
  rw [IntegrableOn, hrest]
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have : Fact (μ B < ⊤) := ⟨hB_fin⟩
  have hdom : IntegrableOn (fun y ↦ Real.log (5 / (1 - ‖x‖ ^ 2)) - Real.log (1 - ‖y‖ ^ 2)) B μ :=
    (integrableOn_const).sub hB_log
  refine hdom.mono'
    (((continuousOn_logCoshSq_poincareDist_right hx).mono hB_sub).aestronglyMeasurable
      hB_meas) ?_
  filter_upwards [ae_restrict_mem hB_meas] with y hyB
  rw [Real.norm_of_nonneg (logCoshSq_nonneg _)]
  exact logCoshSq_poincareDist_le hx' (mem_ball_zero_iff.mp (hB_sub hyB))

omit [OpensMeasurableSpace E] in
/-- Log-cosh-squared formula for `poincarePotential`:
`G(x) = ∫ y in A, log cosh² d_h(x, y) dμ(y)`. -/
theorem poincarePotential_eq_integral_logCoshSq {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    poincarePotential μ A x = ∫ y in A, logCoshSq (poincareDist x y) ∂μ := by
  obtain ⟨B, hB_sub, hB_meas, hrest, _⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  rw [poincarePotential_def, hrest, ← integral_neg]
  refine setIntegral_congr_fun hB_meas fun y hyB ↦ ?_
  exact (logCoshSq_poincareDist_eq (mem_ball_zero_iff.mp hx)
    (mem_ball_zero_iff.mp (hB_sub hyB))).symm

omit [OpensMeasurableSpace E] in
/-- `poincarePotential μ A` is non-negative on `ball (0 : E) 1`. -/
theorem poincarePotential_nonneg {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    0 ≤ poincarePotential μ A x := by
  rw [poincarePotential_eq_integral_logCoshSq hA_meas hA_sub hx]
  exact integral_nonneg fun y ↦ logCoshSq_nonneg _

/-- Continuity of `poincarePotential μ A` on `ball (0 : E) 1`. -/
theorem continuousOn_poincarePotential {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) A μ) :
    ContinuousOn (poincarePotential μ A) (ball (0 : E) 1) := by
  obtain ⟨B, hB_sub, hB_meas, hrest, hB_eq⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  have hB_fin : μ B < ⊤ := hB_eq ▸ hA_fin
  have hB_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) B μ := by rwa [IntegrableOn, ← hrest]
  have heq : EqOn (poincarePotential μ A)
      (fun x ↦ ∫ y in B, logCoshSq (poincareDist x y) ∂μ) (ball (0 : E) 1) := fun x hx ↦ by
    rw [poincarePotential_eq_integral_logCoshSq hA_meas hA_sub hx, hrest]
  refine ContinuousOn.congr ?_ heq
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  let r := (‖x₀.1‖ + 1) / 2
  have h0 : ‖x₀.1‖ < 1 := mem_ball_zero_iff.mp x₀.2
  have hx₀_lt : ‖x₀.1‖ < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr1 : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg x₀.1]
  have : Fact (μ B < ⊤) := ⟨hB_fin⟩
  have hbound_int : Integrable (fun y ↦ Real.log (5 / (1 - r ^ 2)) - Real.log (1 - ‖y‖ ^ 2))
      (μ.restrict B) := (integrableOn_const).sub hB_log
  refine continuousAt_of_dominated
    (bound := fun y ↦ Real.log (5 / (1 - r ^ 2)) - Real.log (1 - ‖y‖ ^ 2)) ?_ ?_ hbound_int ?_
  · filter_upwards with x
    exact ((continuousOn_logCoshSq_poincareDist_right x.2).mono hB_sub).aestronglyMeasurable
      hB_meas
  · have hnhds : ∀ᶠ x : ball (0 : E) 1 in 𝓝 x₀, ‖x.1‖ < r :=
      (continuous_norm.comp continuous_subtype_val).continuousAt.eventually (gt_mem_nhds hx₀_lt)
    filter_upwards [hnhds] with x hxr
    filter_upwards [ae_restrict_mem hB_meas] with y hyB
    have hx' : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2
    have hx1 : 0 < 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
    rw [Real.norm_of_nonneg (logCoshSq_nonneg _)]
    refine (logCoshSq_poincareDist_le hx' (mem_ball_zero_iff.mp (hB_sub hyB))).trans ?_
    gcongr
  · filter_upwards [ae_restrict_mem hB_meas] with y hyB
    have hnhds_prod : (ball (0 : E) 1 ×ˢ ball (0 : E) 1) ∈ 𝓝 (x₀.1, y) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (isOpen_ball.mem_nhds x₀.2) (isOpen_ball.mem_nhds (hB_sub hyB))
    exact ContinuousAt.comp
      (g := fun p : E × E ↦ logCoshSq (poincareDist p.1 p.2))
      (f := fun x : ball (0 : E) 1 ↦ (x.1, y))
      (continuousOn_logCoshSq_poincareDist_prod.continuousAt hnhds_prod)
      (continuous_subtype_val.continuousAt.prodMk continuousAt_const)

/-- Strict geodesic convexity of `poincarePotential μ A` on `Metric.PoincareBall E`
(`\ref{prop2}`). -/
theorem strictlyGeodesicallyConvexOn_poincarePotential {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) A μ) :
    IsStrictlyGeodesicallyConvexOn (Set.univ : Set (Metric.PoincareBall E))
      (fun x ↦ poincarePotential μ A x.toBall.1) := by
  obtain ⟨B, hB_sub, hB_meas, hrest, hB_eq⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  have hB_pos : 0 < μ B := hB_eq ▸ hA_pos
  have hB_fin : μ B < ⊤ := hB_eq ▸ hA_fin
  have hB_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) B μ := by rwa [IntegrableOn, ← hrest]
  have hpot : poincarePotential μ A = poincarePotential μ B :=
    funext fun x ↦ by simp only [poincarePotential_def, hrest]
  rw [hpot]
  intro a b γ _ _ hab hγ t ht
  refine ⟨mem_univ _, ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have ha_ball : a.toBall.1 ∈ ball (0 : E) 1 := a.toBall.2
  have hb_ball : b.toBall.1 ∈ ball (0 : E) 1 := b.toBall.2
  have hgt_ball : (γ t).toBall.1 ∈ ball (0 : E) 1 := (γ t).toBall.2
  dsimp only
  have hint_gt := integrableOn_logCoshSq_poincareDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log
    hgt_ball
  have hint_a := integrableOn_logCoshSq_poincareDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log
    ha_ball
  have hint_b := integrableOn_logCoshSq_poincareDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log
    hb_ball
  have hint_rhs := (hint_a.const_mul (1 - t)).add (hint_b.const_mul t)
  rw [poincarePotential_eq_integral_logCoshSq hB_meas.nullMeasurableSet hB_sub hgt_ball,
    poincarePotential_eq_integral_logCoshSq hB_meas.nullMeasurableSet hB_sub ha_ball,
    poincarePotential_eq_integral_logCoshSq hB_meas.nullMeasurableSet hB_sub hb_ball,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hint_a.const_mul _)
      (hint_b.const_mul _)]
  let diff : E → ℝ := fun y ↦
    ((1 - t) * logCoshSq (poincareDist a.toBall.1 y) +
      t * logCoshSq (poincareDist b.toBall.1 y)) -
    logCoshSq (poincareDist (γ t).toBall.1 y)
  have hdiff_pos_on : ∀ y ∈ B, 0 < diff y := by
    intro y hyB
    set py : Metric.PoincareBall E := Metric.PoincareBall.ofBall ⟨y, hB_sub hyB⟩
    have h1 : logCoshSq (poincareDist (γ t).toBall.1 y) = logCoshSq (dist (γ t) py) := by
      rw [poincareDist_eq_dist_poincareBall hgt_ball (hB_sub hyB)]
      rfl
    have h2 : logCoshSq (poincareDist a.toBall.1 y) = logCoshSq (dist a py) := by
      rw [poincareDist_eq_dist_poincareBall ha_ball (hB_sub hyB)]
      rfl
    have h3 : logCoshSq (poincareDist b.toBall.1 y) = logCoshSq (dist b py) := by
      rw [poincareDist_eq_dist_poincareBall hb_ball (hB_sub hyB)]
      rfl
    have hsc := (isStrictlyGeodesicallyConvexOn_logCoshSq_dist_right py
      (mem_univ a) (mem_univ b) hab hγ ht).2
    dsimp only [diff]
    rw [h1, h2, h3]
    linarith
  have hdiff_nonneg_ae : 0 ≤ᵐ[μ.restrict B] diff := by
    filter_upwards [ae_restrict_mem hB_meas] with y hyB
    exact (hdiff_pos_on y hyB).le
  have hsupp_pos : 0 < (μ.restrict B) (Function.support diff) := by
    have hsub_supp : B ⊆ Function.support diff := fun y hyB ↦ (hdiff_pos_on y hyB).ne'
    calc (0 : ℝ≥0∞) < μ B := hB_pos
      _ = (μ.restrict B) B := (Measure.restrict_apply_self μ B).symm
      _ ≤ (μ.restrict B) (Function.support diff) := measure_mono hsub_supp
  have hint_diff_pos : 0 < ∫ y in B, diff y ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nonneg_ae (hint_rhs.sub hint_gt)).mpr hsupp_pos
  have hint_sub : ∫ y in B, diff y ∂μ =
      (∫ y in B, ((1 - t) * logCoshSq (poincareDist a.toBall.1 y) +
        t * logCoshSq (poincareDist b.toBall.1 y)) ∂μ) -
      ∫ y in B, logCoshSq (poincareDist (γ t).toBall.1 y) ∂μ :=
    integral_sub hint_rhs hint_gt
  linarith

/-- Boundary coercivity (`\ref{prop2}`): `poincarePotential μ A x → +∞` as `‖x‖ → 1⁻` inside
`ball (0 : E) 1`. -/
theorem tendsto_poincarePotential_atTop_of_norm_tendsto_one {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) A μ) :
    Tendsto (poincarePotential μ A) (𝓝[<] (1 : ℝ) |>.comap norm) atTop := by
  obtain ⟨B, hB_sub, hB_meas, hrest, hB_eq⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  have hB_pos : 0 < μ B := hB_eq ▸ hA_pos
  have hB_fin : μ B < ⊤ := hB_eq ▸ hA_fin
  have hB_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) B μ := by rwa [IntegrableOn, ← hrest]
  have hpot : poincarePotential μ A = poincarePotential μ B :=
    funext fun x ↦ by simp only [poincarePotential_def, hrest]
  rw [hpot]
  obtain ⟨r₀, hr₀_nonneg, hr₀_lt, hA₀_meas, hA₀_real_pos, hA₀_fin⟩ :=
    exists_closedBall_inter_pos hB_meas hB_sub hB_pos hB_fin
  set A₀ := B ∩ closedBall (0 : E) r₀
  have hA₀_sub : A₀ ⊆ B := inter_subset_left
  set B₀ : ℝ := Real.artanh r₀
  have hB₀_nonneg : 0 ≤ B₀ := by
    unfold B₀ Real.artanh
    exact Real.log_nonneg (Real.one_le_sqrt.mpr ((one_le_div (by linarith)).mpr (by linarith)))
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_logCoshSq_atTop (max 0 (M / μ.real A₀) + 1))
  set R_dist := max 0 T + B₀
  set ρ := Real.tanh R_dist
  have hρ_gt : -1 < ρ := (abs_lt.mp (Real.abs_tanh_lt_one R_dist)).1
  have hρ_lt : ρ < 1 := (abs_lt.mp (Real.abs_tanh_lt_one R_dist)).2
  filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT (a := ρ) (b := 1) hρ_lt)] with x hx_norm
  obtain ⟨hρ_lt_x, hx_lt_one⟩ := hx_norm
  have hx_ball : x ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hx_lt_one
  have hdx0 : R_dist ≤ poincareDist x 0 := by
    rw [poincareDist_eq_artanh_poincareReflection (by simp) hx_lt_one]
    have h0x : ‖poincareReflection 0 x‖ = ‖x‖ := by
      simp [poincareReflection_def, poincareDenom_def]
    rw [h0x]
    have hmono_artanh : Real.artanh ρ ≤ Real.artanh ‖x‖ := by
      unfold Real.artanh
      refine Real.log_le_log (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))) ?_
      refine Real.sqrt_le_sqrt ?_
      exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    rwa [Real.artanh_tanh] at hmono_artanh
  have hint_ge :
      (max 0 (M / μ.real A₀) + 1) * μ.real A₀ ≤ ∫ y in A₀, logCoshSq (poincareDist x y) ∂μ := by
    have hconst_int : IntegrableOn (fun _ : E ↦ max 0 (M / μ.real A₀) + 1) A₀ μ := by
      have : Fact (μ A₀ < ⊤) := ⟨hA₀_fin⟩
      exact integrableOn_const
    have hf_int : IntegrableOn (fun y ↦ logCoshSq (poincareDist x y)) A₀ μ :=
      (integrableOn_logCoshSq_poincareDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log
        hx_ball).mono_set hA₀_sub
    have hle_ae : ∀ y ∈ A₀, max 0 (M / μ.real A₀) + 1 ≤ logCoshSq (poincareDist x y) := by
      intro y hyA₀
      have hy_ball : y ∈ ball (0 : E) 1 := hB_sub (hA₀_sub hyA₀)
      have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy_ball
      have hy_norm : ‖y‖ ≤ r₀ := by
        simpa [A₀, mem_closedBall, dist_zero_right] using hyA₀.2
      have hdy0 : poincareDist 0 y ≤ B₀ := by
        rw [poincareDist_comm, poincareDist_eq_artanh_poincareReflection (by simp) hy_lt]
        have h0y : ‖poincareReflection 0 y‖ = ‖y‖ := by
          simp [poincareReflection_def, poincareDenom_def]
        rw [h0y]
        unfold B₀ Real.artanh
        refine Real.log_le_log (Real.sqrt_pos.mpr (div_pos (by linarith [norm_nonneg y])
          (by linarith))) ?_
        refine Real.sqrt_le_sqrt ?_
        exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
      have htri : max 0 T ≤ poincareDist x y := by
        set ux := Metric.PoincareBall.ofBall ⟨x, hx_ball⟩
        set uy := Metric.PoincareBall.ofBall ⟨y, hy_ball⟩
        set u0 : Metric.PoincareBall E :=
          Metric.PoincareBall.ofBall ⟨(0 : E), mem_ball_self zero_lt_one⟩
        have h1 : poincareDist x 0 = dist ux u0 :=
          poincareDist_eq_dist_poincareBall hx_ball (mem_ball_self zero_lt_one)
        have h2 : poincareDist 0 y = dist u0 uy :=
          poincareDist_eq_dist_poincareBall (mem_ball_self zero_lt_one) hy_ball
        have h3 : poincareDist x y = dist ux uy :=
          poincareDist_eq_dist_poincareBall hx_ball hy_ball
        have hdist_tri : dist ux u0 ≤ dist ux uy + dist uy u0 := dist_triangle ux uy u0
        rw [dist_comm uy u0] at hdist_tri
        linarith
      exact (hT (max 0 T) (le_max_right 0 T)).trans
        (strictMonoOn_logCoshSq.monotoneOn (le_max_left 0 T)
          (poincareDist_nonneg hx_lt_one hy_lt) htri)
    calc (max 0 (M / μ.real A₀) + 1) * μ.real A₀
        = ∫ _ in A₀, (max 0 (M / μ.real A₀) + 1) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in A₀, logCoshSq (poincareDist x y) ∂μ :=
          setIntegral_mono_on hconst_int hf_int hA₀_meas hle_ae
  have hfull_ge : ∫ y in A₀, logCoshSq (poincareDist x y) ∂μ ≤ poincarePotential μ B x := by
    rw [poincarePotential_eq_integral_logCoshSq hB_meas.nullMeasurableSet hB_sub hx_ball]
    exact setIntegral_mono_set
      (integrableOn_logCoshSq_poincareDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log hx_ball)
      (ae_of_all _ fun y ↦ logCoshSq_nonneg _)
      (ae_of_all _ fun y hy ↦ hA₀_sub hy)
  have hdiv_mul : M ≤ (max 0 (M / μ.real A₀) + 1) * μ.real A₀ := by
    have h1 : M / μ.real A₀ ≤ max 0 (M / μ.real A₀) + 1 := by
      linarith [le_max_right 0 (M / μ.real A₀)]
    rwa [div_le_iff₀ hA₀_real_pos] at h1
  linarith

/-- **Theorem 3.1(1)** (`\ref{prop2}`): on a finite-dimensional real inner product space `E`, for
every Borel measure `μ` and `μ`-measurable (`NullMeasurableSet`) `A ⊆ ball (0 : E) 1` with
`0 < μ A < ⊤` and `IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) A μ`, the Poincaré potential
`poincarePotential μ A` attains a unique global minimum on `ball (0 : E) 1`. -/
theorem existsUnique_isMinOn_poincarePotential [FiniteDimensional ℝ E]
    {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun y ↦ Real.log (1 - ‖y‖ ^ 2)) A μ) :
    ∃! x ∈ ball (0 : E) 1, IsMinOn (poincarePotential μ A) (ball (0 : E) 1) x := by
  have htend := tendsto_poincarePotential_atTop_of_norm_tendsto_one
    hA_meas hA_sub hA_pos hA_fin hA_log
  have hev_nhds := Filter.tendsto_atTop.mp htend (poincarePotential μ A 0 + 1)
  rw [Filter.eventually_comap] at hev_nhds
  obtain ⟨r₀, hr₀_lt, hr₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_nhds
  have hr₀_lt' : r₀ < 1 := hr₀_lt
  set r := max 0 ((r₀ + 1) / 2)
  have hr_nonneg : 0 ≤ r := le_max_left _ _
  have hr_lt : r < 1 := max_lt zero_lt_one (by linarith)
  have hcomp : IsCompact (closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hsub_ball : closedBall (0 : E) r ⊆ ball (0 : E) 1 := closedBall_subset_ball hr_lt
  have hne : (closedBall (0 : E) r).Nonempty := ⟨0, mem_closedBall_self hr_nonneg⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne
    ((continuousOn_poincarePotential hA_meas hA_sub hA_fin hA_log).mono hsub_ball)
  have h0_le : poincarePotential μ A x₀ ≤ poincarePotential μ A (0 : E) :=
    hx₀_min (mem_closedBall_self hr_nonneg)
  refine ⟨x₀, ⟨hsub_ball hx₀_mem, fun y hy_ball ↦ ?_⟩, ?_⟩
  · by_cases hy_r : y ∈ closedBall (0 : E) r
    · exact hx₀_min hy_r
    · rw [mem_closedBall, dist_zero_right, not_le] at hy_r
      have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy_ball
      have hy_ioo : ‖y‖ ∈ Ioo r₀ 1 :=
        ⟨lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hy_r, hy_lt⟩
      have hge : poincarePotential μ A (0 : E) + 1 ≤ poincarePotential μ A y := by
        convert hr₀_sub hy_ioo y rfl
      exact h0_le.trans (le_trans (le_add_of_nonneg_right zero_le_one) hge)
  · rintro x₁ ⟨hx₁_ball, hx₁_min⟩
    by_contra hne_x
    set u₀ : Metric.PoincareBall E := Metric.PoincareBall.ofBall ⟨x₀, hsub_ball hx₀_mem⟩
    set u₁ : Metric.PoincareBall E := Metric.PoincareBall.ofBall ⟨x₁, hx₁_ball⟩
    have hu_ne : u₁ ≠ u₀ := fun h ↦ hne_x (congrArg (fun u : Metric.PoincareBall E ↦ u.toBall.1) h)
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u₁ u₀
    have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsc := strictlyGeodesicallyConvexOn_poincarePotential
      hA_meas hA_sub hA_pos hA_fin hA_log (mem_univ u₁) (mem_univ u₀) hu_ne hγ hmid
    have hm_le : poincarePotential μ A x₀ ≤ poincarePotential μ A (γ (1 / 2)).toBall.1 := by
      by_cases hm_r : (γ (1 / 2)).toBall.1 ∈ closedBall (0 : E) r
      · exact hx₀_min hm_r
      · rw [mem_closedBall, dist_zero_right, not_le] at hm_r
        have hm_lt : ‖(γ (1 / 2)).toBall.1‖ < 1 := mem_ball_zero_iff.mp (γ (1 / 2)).toBall.2
        have hm_ioo : ‖(γ (1 / 2)).toBall.1‖ ∈ Ioo r₀ 1 :=
          ⟨lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hm_r, hm_lt⟩
        have hge :
            poincarePotential μ A (0 : E) + 1 ≤ poincarePotential μ A (γ (1 / 2)).toBall.1 := by
          convert hr₀_sub hm_ioo (γ (1 / 2)).toBall.1 rfl
        exact h0_le.trans (le_trans (le_add_of_nonneg_right zero_le_one) hge)
    have hx₁_le : poincarePotential μ A x₁ ≤ poincarePotential μ A x₀ :=
      hx₁_min (hsub_ball hx₀_mem)
    have hval := hsc.2
    change poincarePotential μ A (γ (1 / 2)).toBall.1 <
      (1 - 1 / 2) * poincarePotential μ A x₁ + 1 / 2 * poincarePotential μ A x₀ at hval
    linarith

end PoincarePotentialAnalysis

/-! ### Bergman Potential Analysis and Theorem 3.1(2) (`\ref{prop2}`) -/

section BergmanPotentialAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Continuity of `w ↦ logCoshSq (bergmanDist z w)` on `ball (0 : E) 1` for `z ∈ ball (0 : E) 1`. -/
lemma continuousOn_logCoshSq_bergmanDist_right {z : E} (hz : z ∈ ball (0 : E) 1) :
    ContinuousOn (fun w ↦ logCoshSq (bergmanDist z w)) (ball (0 : E) 1) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have heq : EqOn (fun w ↦ logCoshSq (bergmanDist z w))
      (fun w ↦ Real.log (‖1 - ⟪w, z⟫_ℂ‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))))
      (ball (0 : E) 1) := fun w hw ↦ by
    dsimp only
    rw [logCoshSq_def, cosh_sq_bergmanDist hz' (mem_ball_zero_iff.mp hw)]
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.log ?_ fun w hw ↦ ?_
  · refine ContinuousOn.div ?_ ?_ fun w hw ↦ ?_
    · fun_prop
    · fun_prop
    · have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      positivity
  · have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h1wz : 1 - ⟪w, z⟫_ℂ ≠ 0 := by
      intro h0
      have h1 : ⟪w, z⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
      have hnorm : ‖⟪w, z⟫_ℂ‖ < 1 :=
        (norm_inner_le_norm w z).trans_lt (by nlinarith [norm_nonneg w, norm_nonneg z])
      rw [h1, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    positivity

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Joint continuity of `(z, w) ↦ logCoshSq (bergmanDist z w)` on `ball 0 1 ×ˢ ball 0 1`. -/
lemma continuousOn_logCoshSq_bergmanDist_prod :
    ContinuousOn (fun p : E × E ↦ logCoshSq (bergmanDist p.1 p.2))
      (ball (0 : E) 1 ×ˢ ball (0 : E) 1) := by
  have heq : EqOn (fun p : E × E ↦ logCoshSq (bergmanDist p.1 p.2))
      (fun p : E × E ↦ Real.log (‖1 - ⟪p.2, p.1⟫_ℂ‖ ^ 2 / ((1 - ‖p.1‖ ^ 2) * (1 - ‖p.2‖ ^ 2))))
      (ball (0 : E) 1 ×ˢ ball (0 : E) 1) := fun p hp ↦ by
    dsimp only
    rw [logCoshSq_def,
      cosh_sq_bergmanDist (mem_ball_zero_iff.mp hp.1) (mem_ball_zero_iff.mp hp.2)]
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.log ?_ fun p hp ↦ ?_
  · refine ContinuousOn.div ?_ ?_ fun p hp ↦ ?_
    · fun_prop
    · fun_prop
    · have h1 : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1, mem_ball_zero_iff.mp hp.1]
      have h2 : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2, mem_ball_zero_iff.mp hp.2]
      positivity
  · have h1 : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1, mem_ball_zero_iff.mp hp.1]
    have h2 : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2, mem_ball_zero_iff.mp hp.2]
    have h1wz : 1 - ⟪p.2, p.1⟫_ℂ ≠ 0 := by
      intro h0
      have h1' : ⟪p.2, p.1⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
      have hnorm : ‖⟪p.2, p.1⟫_ℂ‖ < 1 :=
        (norm_inner_le_norm p.2 p.1).trans_lt
          (by nlinarith [norm_nonneg p.2, norm_nonneg p.1,
            mem_ball_zero_iff.mp hp.2, mem_ball_zero_iff.mp hp.1])
      rw [h1', norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    positivity

/-- Integrability of `w ↦ logCoshSq (bergmanDist z w)` on `A ⊆ ball (0 : E) 1` when `μ A < ⊤` and
`w ↦ Real.log (1 - ‖w‖ ^ 2)` is integrable on `A`. -/
theorem integrableOn_logCoshSq_bergmanDist {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) A μ)
    {z : E} (hz : z ∈ ball (0 : E) 1) :
    IntegrableOn (fun w ↦ logCoshSq (bergmanDist z w)) A μ := by
  obtain ⟨B, hB_sub, hB_meas, hrest, hB_eq⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  have hB_fin : μ B < ⊤ := hB_eq ▸ hA_fin
  have hB_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) B μ := by rwa [IntegrableOn, ← hrest]
  rw [IntegrableOn, hrest]
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have : Fact (μ B < ⊤) := ⟨hB_fin⟩
  have hdom : IntegrableOn (fun w ↦ Real.log (4 / (1 - ‖z‖ ^ 2)) - Real.log (1 - ‖w‖ ^ 2)) B μ :=
    (integrableOn_const).sub hB_log
  refine hdom.mono'
    (((continuousOn_logCoshSq_bergmanDist_right hz).mono hB_sub).aestronglyMeasurable
      hB_meas) ?_
  filter_upwards [ae_restrict_mem hB_meas] with w hwB
  rw [Real.norm_of_nonneg (logCoshSq_nonneg _)]
  exact logCoshSq_bergmanDist_le hz' (mem_ball_zero_iff.mp (hB_sub hwB))

omit [OpensMeasurableSpace E] in
/-- Log-cosh-squared formula for `bergmanPotential`:
`L(z) = ∫ w in A, log cosh² d_B(z, w) dμ(w)`. -/
theorem bergmanPotential_eq_integral_logCoshSq {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    {z : E} (hz : z ∈ ball (0 : E) 1) :
    bergmanPotential μ A z = ∫ w in A, logCoshSq (bergmanDist z w) ∂μ := by
  obtain ⟨B, hB_sub, hB_meas, hrest, _⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  rw [bergmanPotential_def, hrest, ← integral_neg]
  refine setIntegral_congr_fun hB_meas fun w hwB ↦ ?_
  exact (logCoshSq_bergmanDist_eq (mem_ball_zero_iff.mp hz)
    (mem_ball_zero_iff.mp (hB_sub hwB))).symm

omit [OpensMeasurableSpace E] in
/-- `bergmanPotential μ A` is non-negative on `ball (0 : E) 1`. -/
theorem bergmanPotential_nonneg {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    {z : E} (hz : z ∈ ball (0 : E) 1) :
    0 ≤ bergmanPotential μ A z := by
  rw [bergmanPotential_eq_integral_logCoshSq hA_meas hA_sub hz]
  exact integral_nonneg fun w ↦ logCoshSq_nonneg _

/-- Continuity of `bergmanPotential μ A` on `ball (0 : E) 1`. -/
theorem continuousOn_bergmanPotential {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) A μ) :
    ContinuousOn (bergmanPotential μ A) (ball (0 : E) 1) := by
  obtain ⟨B, hB_sub, hB_meas, hrest, hB_eq⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  have hB_fin : μ B < ⊤ := hB_eq ▸ hA_fin
  have hB_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) B μ := by rwa [IntegrableOn, ← hrest]
  have heq : EqOn (bergmanPotential μ A)
      (fun z ↦ ∫ w in B, logCoshSq (bergmanDist z w) ∂μ) (ball (0 : E) 1) := fun z hz ↦ by
    rw [bergmanPotential_eq_integral_logCoshSq hA_meas hA_sub hz, hrest]
  refine ContinuousOn.congr ?_ heq
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  let r := (‖z₀.1‖ + 1) / 2
  have h0 : ‖z₀.1‖ < 1 := mem_ball_zero_iff.mp z₀.2
  have hz₀_lt : ‖z₀.1‖ < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr1 : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z₀.1]
  have : Fact (μ B < ⊤) := ⟨hB_fin⟩
  have hbound_int : Integrable (fun w ↦ Real.log (4 / (1 - r ^ 2)) - Real.log (1 - ‖w‖ ^ 2))
      (μ.restrict B) := (integrableOn_const).sub hB_log
  refine continuousAt_of_dominated
    (bound := fun w ↦ Real.log (4 / (1 - r ^ 2)) - Real.log (1 - ‖w‖ ^ 2)) ?_ ?_ hbound_int ?_
  · filter_upwards with z
    exact ((continuousOn_logCoshSq_bergmanDist_right z.2).mono hB_sub).aestronglyMeasurable
      hB_meas
  · have hnhds : ∀ᶠ z : ball (0 : E) 1 in 𝓝 z₀, ‖z.1‖ < r :=
      (continuous_norm.comp continuous_subtype_val).continuousAt.eventually (gt_mem_nhds hz₀_lt)
    filter_upwards [hnhds] with z hzr
    filter_upwards [ae_restrict_mem hB_meas] with w hwB
    have hz' : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
    have hz1 : 0 < 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1]
    rw [Real.norm_of_nonneg (logCoshSq_nonneg _)]
    refine (logCoshSq_bergmanDist_le hz' (mem_ball_zero_iff.mp (hB_sub hwB))).trans ?_
    gcongr
  · filter_upwards [ae_restrict_mem hB_meas] with w hwB
    have hnhds_prod : (ball (0 : E) 1 ×ˢ ball (0 : E) 1) ∈ 𝓝 (z₀.1, w) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (isOpen_ball.mem_nhds z₀.2) (isOpen_ball.mem_nhds (hB_sub hwB))
    exact ContinuousAt.comp
      (g := fun p : E × E ↦ logCoshSq (bergmanDist p.1 p.2))
      (f := fun z : ball (0 : E) 1 ↦ (z.1, w))
      (continuousOn_logCoshSq_bergmanDist_prod.continuousAt hnhds_prod)
      (continuous_subtype_val.continuousAt.prodMk continuousAt_const)

/-- Strict geodesic convexity of `bergmanPotential μ A` on `BergmanUnitBall E` (`\ref{prop2}`). -/
theorem strictlyGeodesicallyConvexOn_bergmanPotential {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) A μ) :
    IsStrictlyGeodesicallyConvexOn (Set.univ : Set (BergmanUnitBall E))
      (fun z ↦ bergmanPotential μ A z.val) := by
  obtain ⟨B, hB_sub, hB_meas, hrest, hB_eq⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  have hB_pos : 0 < μ B := hB_eq ▸ hA_pos
  have hB_fin : μ B < ⊤ := hB_eq ▸ hA_fin
  have hB_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) B μ := by rwa [IntegrableOn, ← hrest]
  have hpot : bergmanPotential μ A = bergmanPotential μ B :=
    funext fun z ↦ by simp only [bergmanPotential_def, hrest]
  rw [hpot]
  intro a b γ _ _ hab hγ t ht
  refine ⟨mem_univ _, ?_⟩
  have ha_ball : a.val ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr a.norm_lt_one
  have hb_ball : b.val ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr b.norm_lt_one
  have hgt_ball : (γ t).val ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr (γ t).norm_lt_one
  dsimp only
  have hint_gt := integrableOn_logCoshSq_bergmanDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log
    hgt_ball
  have hint_a := integrableOn_logCoshSq_bergmanDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log
    ha_ball
  have hint_b := integrableOn_logCoshSq_bergmanDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log
    hb_ball
  have hint_rhs := (hint_a.const_mul (1 - t)).add (hint_b.const_mul t)
  rw [bergmanPotential_eq_integral_logCoshSq hB_meas.nullMeasurableSet hB_sub hgt_ball,
    bergmanPotential_eq_integral_logCoshSq hB_meas.nullMeasurableSet hB_sub ha_ball,
    bergmanPotential_eq_integral_logCoshSq hB_meas.nullMeasurableSet hB_sub hb_ball,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_a.const_mul _) (hint_b.const_mul _)]
  let diff : E → ℝ := fun w ↦
    ((1 - t) * logCoshSq (bergmanDist a.val w) +
      t * logCoshSq (bergmanDist b.val w)) -
    logCoshSq (bergmanDist (γ t).val w)
  have hdiff_pos_on : ∀ w ∈ B, 0 < diff w := by
    intro w hwB
    set pw : BergmanUnitBall E := BergmanUnitBall.ofBall ⟨w, hB_sub hwB⟩
    have hsc := (isStrictlyGeodesicallyConvexOn_logCoshSq_dist_right pw
      (mem_univ a) (mem_univ b) hab hγ ht).2
    change logCoshSq (bergmanDist (γ t).val w) <
      (1 - t) * logCoshSq (bergmanDist a.val w) +
      t * logCoshSq (bergmanDist b.val w) at hsc
    dsimp only [diff]
    linarith
  have hdiff_nonneg_ae : 0 ≤ᵐ[μ.restrict B] diff := by
    filter_upwards [ae_restrict_mem hB_meas] with w hwB
    exact (hdiff_pos_on w hwB).le
  have hsupp_pos : 0 < (μ.restrict B) (Function.support diff) := by
    have hsub_supp : B ⊆ Function.support diff := fun w hwB ↦ (hdiff_pos_on w hwB).ne'
    calc (0 : ℝ≥0∞) < μ B := hB_pos
      _ = (μ.restrict B) B := (Measure.restrict_apply_self μ B).symm
      _ ≤ (μ.restrict B) (Function.support diff) := measure_mono hsub_supp
  have hint_diff_pos : 0 < ∫ w in B, diff w ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nonneg_ae (hint_rhs.sub hint_gt)).mpr hsupp_pos
  have hint_sub : ∫ w in B, diff w ∂μ =
      (∫ w in B, ((1 - t) * logCoshSq (bergmanDist a.val w) +
        t * logCoshSq (bergmanDist b.val w)) ∂μ) -
      ∫ w in B, logCoshSq (bergmanDist (γ t).val w) ∂μ :=
    integral_sub hint_rhs hint_gt
  linarith

/-- Boundary coercivity (`\ref{prop2}`): `bergmanPotential μ A z → +∞` as `‖z‖ → 1⁻` inside
`ball (0 : E) 1`. -/
theorem tendsto_bergmanPotential_atTop_of_norm_tendsto_one {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) A μ) :
    Tendsto (bergmanPotential μ A) (𝓝[<] (1 : ℝ) |>.comap norm) atTop := by
  obtain ⟨B, hB_sub, hB_meas, hrest, hB_eq⟩ := exists_measurable_ball_subset_ae_eq hA_meas hA_sub
  have hB_pos : 0 < μ B := hB_eq ▸ hA_pos
  have hB_fin : μ B < ⊤ := hB_eq ▸ hA_fin
  have hB_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) B μ := by rwa [IntegrableOn, ← hrest]
  have hpot : bergmanPotential μ A = bergmanPotential μ B :=
    funext fun z ↦ by simp only [bergmanPotential_def, hrest]
  rw [hpot]
  obtain ⟨r₀, hr₀_nonneg, hr₀_lt, hA₀_meas, hA₀_real_pos, hA₀_fin⟩ :=
    exists_closedBall_inter_pos hB_meas hB_sub hB_pos hB_fin
  set A₀ := B ∩ closedBall (0 : E) r₀
  have hA₀_sub : A₀ ⊆ B := inter_subset_left
  set B₀ : ℝ := Real.artanh r₀
  have hB₀_nonneg : 0 ≤ B₀ := by
    unfold B₀ Real.artanh
    exact Real.log_nonneg (Real.one_le_sqrt.mpr ((one_le_div (by linarith)).mpr (by linarith)))
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_logCoshSq_atTop (max 0 (M / μ.real A₀) + 1))
  set R_dist := max 0 T + B₀
  set ρ := Real.tanh R_dist
  have hρ_gt : -1 < ρ := (abs_lt.mp (Real.abs_tanh_lt_one R_dist)).1
  have hρ_lt : ρ < 1 := (abs_lt.mp (Real.abs_tanh_lt_one R_dist)).2
  filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT (a := ρ) (b := 1) hρ_lt)] with z hz_norm
  obtain ⟨hρ_lt_z, hz_lt_one⟩ := hz_norm
  have hz_ball : z ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hz_lt_one
  have hdz0 : R_dist ≤ bergmanDist z 0 := by
    rw [bergmanDist_eq_artanh hz_lt_one (by simp)]
    have h0z : ‖Complex.ballAutomorphism 0 z‖ = ‖z‖ := by
      rw [Complex.ballAutomorphism_def, Complex.ballProjCLM_zero]
      simp
    rw [h0z]
    have hmono_artanh : Real.artanh ρ ≤ Real.artanh ‖z‖ := by
      unfold Real.artanh
      refine Real.log_le_log (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))) ?_
      refine Real.sqrt_le_sqrt ?_
      exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    rwa [Real.artanh_tanh] at hmono_artanh
  have hint_ge :
      (max 0 (M / μ.real A₀) + 1) * μ.real A₀ ≤ ∫ w in A₀, logCoshSq (bergmanDist z w) ∂μ := by
    have hconst_int : IntegrableOn (fun _ : E ↦ max 0 (M / μ.real A₀) + 1) A₀ μ := by
      have : Fact (μ A₀ < ⊤) := ⟨hA₀_fin⟩
      exact integrableOn_const
    have hf_int : IntegrableOn (fun w ↦ logCoshSq (bergmanDist z w)) A₀ μ :=
      (integrableOn_logCoshSq_bergmanDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log
        hz_ball).mono_set hA₀_sub
    have hle_ae : ∀ w ∈ A₀, max 0 (M / μ.real A₀) + 1 ≤ logCoshSq (bergmanDist z w) := by
      intro w hwA₀
      have hw_ball : w ∈ ball (0 : E) 1 := hB_sub (hA₀_sub hwA₀)
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
      have hw_norm : ‖w‖ ≤ r₀ := by
        simpa [A₀, mem_closedBall, dist_zero_right] using hwA₀.2
      have hdw0 : bergmanDist 0 w ≤ B₀ := by
        rw [bergmanDist_comm (by simp) hw_lt, bergmanDist_eq_artanh hw_lt (by simp)]
        have h0w : ‖Complex.ballAutomorphism 0 w‖ = ‖w‖ := by
          rw [Complex.ballAutomorphism_def, Complex.ballProjCLM_zero]
          simp
        rw [h0w]
        unfold B₀ Real.artanh
        refine Real.log_le_log (Real.sqrt_pos.mpr (div_pos (by linarith [norm_nonneg w])
          (by linarith))) ?_
        refine Real.sqrt_le_sqrt ?_
        exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
      have htri : max 0 T ≤ bergmanDist z w := by
        set uz : BergmanUnitBall E := ⟨z, hz_lt_one⟩
        set uw : BergmanUnitBall E := ⟨w, hw_lt⟩
        set u0 : BergmanUnitBall E := BergmanUnitBall.origin
        have hdist_tri : dist uz u0 ≤ dist uz uw + dist uw u0 := dist_triangle uz uw u0
        rw [dist_comm uw u0] at hdist_tri
        change bergmanDist z 0 ≤ bergmanDist z w + bergmanDist 0 w at hdist_tri
        linarith
      exact (hT (max 0 T) (le_max_right 0 T)).trans
        (strictMonoOn_logCoshSq.monotoneOn (le_max_left 0 T)
          (bergmanDist_nonneg hz_lt_one hw_lt) htri)
    calc (max 0 (M / μ.real A₀) + 1) * μ.real A₀
        = ∫ _ in A₀, (max 0 (M / μ.real A₀) + 1) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in A₀, logCoshSq (bergmanDist z w) ∂μ :=
          setIntegral_mono_on hconst_int hf_int hA₀_meas hle_ae
  have hfull_ge : ∫ w in A₀, logCoshSq (bergmanDist z w) ∂μ ≤ bergmanPotential μ B z := by
    rw [bergmanPotential_eq_integral_logCoshSq hB_meas.nullMeasurableSet hB_sub hz_ball]
    exact setIntegral_mono_set
      (integrableOn_logCoshSq_bergmanDist hB_meas.nullMeasurableSet hB_sub hB_fin hB_log hz_ball)
      (ae_of_all _ fun w ↦ logCoshSq_nonneg _)
      (ae_of_all _ fun w hy ↦ hA₀_sub hy)
  have hdiv_mul : M ≤ (max 0 (M / μ.real A₀) + 1) * μ.real A₀ := by
    have h1 : M / μ.real A₀ ≤ max 0 (M / μ.real A₀) + 1 := by
      linarith [le_max_right 0 (M / μ.real A₀)]
    rwa [div_le_iff₀ hA₀_real_pos] at h1
  linarith

/-- **Theorem 3.1(2)** (`\ref{prop2}`): on a finite-dimensional complex inner product space `E`, for
every Borel measure `μ` and `μ`-measurable (`NullMeasurableSet`) `A ⊆ ball (0 : E) 1` with
`0 < μ A < ⊤` and `IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) A μ`, the Bergman potential
`bergmanPotential μ A` attains a unique global minimum on `ball (0 : E) 1`. -/
theorem existsUnique_isMinOn_bergmanPotential [FiniteDimensional ℝ E]
    {μ : Measure E} {A : Set E}
    (hA_meas : NullMeasurableSet A μ) (hA_sub : A ⊆ ball (0 : E) 1)
    (hA_pos : 0 < μ A) (hA_fin : μ A < ⊤)
    (hA_log : IntegrableOn (fun w ↦ Real.log (1 - ‖w‖ ^ 2)) A μ) :
    ∃! z ∈ ball (0 : E) 1, IsMinOn (bergmanPotential μ A) (ball (0 : E) 1) z := by
  have htend := tendsto_bergmanPotential_atTop_of_norm_tendsto_one
    hA_meas hA_sub hA_pos hA_fin hA_log
  have hev_nhds := Filter.tendsto_atTop.mp htend (bergmanPotential μ A 0 + 1)
  rw [Filter.eventually_comap] at hev_nhds
  obtain ⟨r₀, hr₀_lt, hr₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_nhds
  have hr₀_lt' : r₀ < 1 := hr₀_lt
  set r := max 0 ((r₀ + 1) / 2)
  have hr_nonneg : 0 ≤ r := le_max_left _ _
  have hr_lt : r < 1 := max_lt zero_lt_one (by linarith)
  have hcomp : IsCompact (closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hsub_ball : closedBall (0 : E) r ⊆ ball (0 : E) 1 := closedBall_subset_ball hr_lt
  have hne : (closedBall (0 : E) r).Nonempty := ⟨0, mem_closedBall_self hr_nonneg⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp.exists_isMinOn hne
    ((continuousOn_bergmanPotential hA_meas hA_sub hA_fin hA_log).mono hsub_ball)
  have h0_le : bergmanPotential μ A z₀ ≤ bergmanPotential μ A (0 : E) :=
    hz₀_min (mem_closedBall_self hr_nonneg)
  refine ⟨z₀, ⟨hsub_ball hz₀_mem, fun w hw_ball ↦ ?_⟩, ?_⟩
  · by_cases hw_r : w ∈ closedBall (0 : E) r
    · exact hz₀_min hw_r
    · rw [mem_closedBall, dist_zero_right, not_le] at hw_r
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
      have hw_ioo : ‖w‖ ∈ Ioo r₀ 1 :=
        ⟨lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hw_r, hw_lt⟩
      have hge : bergmanPotential μ A (0 : E) + 1 ≤ bergmanPotential μ A w := by
        convert hr₀_sub hw_ioo w rfl
      exact h0_le.trans (le_trans (le_add_of_nonneg_right zero_le_one) hge)
  · rintro z₁ ⟨hz₁_ball, hz₁_min⟩
    by_contra hne_z
    set u₀ : BergmanUnitBall E := ⟨z₀, mem_ball_zero_iff.mp (hsub_ball hz₀_mem)⟩
    set u₁ : BergmanUnitBall E := ⟨z₁, mem_ball_zero_iff.mp hz₁_ball⟩
    have hu_ne : u₁ ≠ u₀ := fun h ↦ hne_z (congrArg BergmanUnitBall.val h)
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u₁ u₀
    have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsc := strictlyGeodesicallyConvexOn_bergmanPotential
      hA_meas hA_sub hA_pos hA_fin hA_log (mem_univ u₁) (mem_univ u₀) hu_ne hγ hmid
    have hm_le : bergmanPotential μ A z₀ ≤ bergmanPotential μ A (γ (1 / 2)).val := by
      by_cases hm_r : (γ (1 / 2)).val ∈ closedBall (0 : E) r
      · exact hz₀_min hm_r
      · rw [mem_closedBall, dist_zero_right, not_le] at hm_r
        have hm_lt : ‖(γ (1 / 2)).val‖ < 1 := (γ (1 / 2)).norm_lt_one
        have hm_ioo : ‖(γ (1 / 2)).val‖ ∈ Ioo r₀ 1 :=
          ⟨lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hm_r, hm_lt⟩
        have hge :
            bergmanPotential μ A (0 : E) + 1 ≤ bergmanPotential μ A (γ (1 / 2)).val := by
          convert hr₀_sub hm_ioo (γ (1 / 2)).val rfl
        exact h0_le.trans (le_trans (le_add_of_nonneg_right zero_le_one) hge)
    have hx₁_le : bergmanPotential μ A z₁ ≤ bergmanPotential μ A z₀ :=
      hz₁_min (hsub_ball hz₀_mem)
    have hval := hsc.2
    change bergmanPotential μ A (γ (1 / 2)).val <
      (1 - 1 / 2) * bergmanPotential μ A z₁ + 1 / 2 * bergmanPotential μ A z₀ at hval
    linarith

end BergmanPotentialAnalysis

/-! ### Sharpness Counterexample: Boundary Logarithmic Moment Integrability in Theorem 3.1 -/

section SharpnessCounterexample

/-- Inner radius `r_k = √(1 - exp(-2^{k+2}))` of the `k`-th concentric boundary annulus. -/
noncomputable def rapidBoundaryInnerRadius (k : ℕ) : ℝ :=
  Real.sqrt (1 - Real.exp (-(2 : ℝ) ^ (k + 2)))

/-- Outer radius `s_k = √(1 - (1 - (1/2)^{k+2} exp(-2^{k+2})) exp(-2^{k+2}))` of the `k`-th
concentric boundary annulus. -/
noncomputable def rapidBoundaryOuterRadius (k : ℕ) : ℝ :=
  Real.sqrt (1 - (1 - (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2))) *
    Real.exp (-(2 : ℝ) ^ (k + 2)))

/-- The `k`-th concentric boundary annulus in `ball (0 : ℂ) 1`. -/
noncomputable def rapidBoundaryAnnulus (k : ℕ) : Set ℂ :=
  ball (0 : ℂ) (rapidBoundaryOuterRadius k) \ closedBall (0 : ℂ) (rapidBoundaryInnerRadius k)

/-- Disjoint union of concentric annuli in `ball (0 : ℂ) 1` with finite positive hyperbolic measure
whose hyperbolic potential diverges to `+∞` at every point of `ball (0 : ℂ) 1`. -/
noncomputable def rapidBoundaryAnnuli : Set ℂ :=
  ⋃ k : ℕ, rapidBoundaryAnnulus k

private lemma exp_neg_two_pow_le (k : ℕ) : Real.exp (-(2 : ℝ) ^ (k + 2)) ≤ 1 / 5 := by
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 2) := by gcongr <;> [norm_num; omega]
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hexp : (5 : ℝ) ≤ Real.exp ((2 : ℝ) ^ (k + 2)) := by
    linarith [Real.add_one_le_exp ((2 : ℝ) ^ (k + 2))]
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) hexp).trans_eq (by norm_num)

private lemma rapidBoundaryRadius_props (k : ℕ) :
    0 < rapidBoundaryInnerRadius k ∧
      rapidBoundaryInnerRadius k < rapidBoundaryOuterRadius k ∧
      rapidBoundaryOuterRadius k < 1 ∧
      rapidBoundaryOuterRadius k < rapidBoundaryInnerRadius (k + 1) ∧
      rapidBoundaryInnerRadius k ^ 2 = 1 - Real.exp (-(2 : ℝ) ^ (k + 2)) ∧
      rapidBoundaryOuterRadius k ^ 2 =
        1 - (1 - (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2))) *
          Real.exp (-(2 : ℝ) ^ (k + 2)) := by
  set δ := Real.exp (-(2 : ℝ) ^ (k + 2))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : δ ≤ 1 / 5 := exp_neg_two_pow_le k
  have hc_pos : 0 < (1 / 2 : ℝ) ^ (k + 2) * δ := by positivity
  have hc_le : (1 / 2 : ℝ) ^ (k + 2) * δ ≤ 1 / 4 := by
    have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hδ_next : Real.exp (-(2 : ℝ) ^ (k + 1 + 2)) = δ ^ 2 := by
    have hexp : -(2 : ℝ) ^ (k + 1 + 2) = -(2 : ℝ) ^ (k + 2) + -(2 : ℝ) ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
    rw [hexp, Real.exp_add, sq]
  refine ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_lt_sqrt (by linarith) (by nlinarith),
    (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)).trans_eq Real.sqrt_one, ?_,
    Real.sq_sqrt (by linarith), Real.sq_sqrt (by nlinarith)⟩
  unfold rapidBoundaryOuterRadius rapidBoundaryInnerRadius
  rw [hδ_next]
  exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

private lemma rapidBoundaryOuterRadius_lt_inner_of_lt {m n : ℕ} (hmn : m < n) :
    rapidBoundaryOuterRadius m < rapidBoundaryInnerRadius n := by
  induction hmn with
  | refl => exact (rapidBoundaryRadius_props m).2.2.2.1
  | step _ ih =>
    exact ih.trans ((rapidBoundaryRadius_props _).2.1.trans (rapidBoundaryRadius_props _).2.2.2.1)

private lemma measurableSet_rapidBoundaryAnnulus (k : ℕ) :
    MeasurableSet (rapidBoundaryAnnulus k) :=
  measurableSet_ball.diff measurableSet_closedBall

private lemma rapidBoundaryAnnulus_subset_ball (k : ℕ) :
    rapidBoundaryAnnulus k ⊆ ball (0 : ℂ) 1 := fun _ hz ↦
  ball_subset_ball (rapidBoundaryRadius_props k).2.2.1.le hz.1

private lemma pairwise_disjoint_rapidBoundaryAnnulus :
    Pairwise (Function.onFun Disjoint rapidBoundaryAnnulus) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro z hzm hzn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have h1 : ‖z‖ < rapidBoundaryOuterRadius m := mem_ball_zero_iff.mp hzm.1
    have h2 : rapidBoundaryInnerRadius n < ‖z‖ := by
      simpa [mem_closedBall, dist_zero_right] using hzn.2
    linarith [rapidBoundaryOuterRadius_lt_inner_of_lt hlt]
  · have h1 : ‖z‖ < rapidBoundaryOuterRadius n := mem_ball_zero_iff.mp hzn.1
    have h2 : rapidBoundaryInnerRadius m < ‖z‖ := by
      simpa [mem_closedBall, dist_zero_right] using hzm.2
    linarith [rapidBoundaryOuterRadius_lt_inner_of_lt hgt]

/-- `rapidBoundaryAnnuli` is Borel measurable. -/
theorem measurableSet_rapidBoundaryAnnuli : MeasurableSet rapidBoundaryAnnuli :=
  MeasurableSet.iUnion measurableSet_rapidBoundaryAnnulus

/-- `rapidBoundaryAnnuli` is contained in `ball (0 : ℂ) 1`. -/
theorem rapidBoundaryAnnuli_subset_ball : rapidBoundaryAnnuli ⊆ ball (0 : ℂ) 1 :=
  iUnion_subset rapidBoundaryAnnulus_subset_ball

private lemma volume_rapidBoundaryAnnulus (k : ℕ) :
    volume (rapidBoundaryAnnulus k) =
      ENNReal.ofReal
        (Real.pi * (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) ^ 2) := by
  have hp := rapidBoundaryRadius_props k
  have hfin : volume (closedBall (0 : ℂ) (rapidBoundaryInnerRadius k)) ≠ ⊤ := by
    rw [Complex.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  rw [rapidBoundaryAnnulus, measure_sdiff (closedBall_subset_ball hp.2.1)
    measurableSet_closedBall.nullMeasurableSet hfin, Complex.volume_ball, Complex.volume_closedBall]
  have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  rw [hpi, ← ENNReal.ofReal_pow (hp.1.trans hp.2.1).le, ← ENNReal.ofReal_pow hp.1.le,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) Real.pi_pos.le)]
  congr 1
  rw [hp.2.2.2.2.1, hp.2.2.2.2.2]
  ring

private lemma poincareMeasure_rapidBoundaryAnnulus_bounds (k : ℕ) :
    ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ (k + 2)) ≤
        poincareMeasure ℂ (rapidBoundaryAnnulus k) ∧
      poincareMeasure ℂ (rapidBoundaryAnnulus k) ≤
        ENNReal.ofReal ((16 / 9 : ℝ) * Real.pi * (1 / 2 : ℝ) ^ (k + 2)) := by
  set δ := Real.exp (-(2 : ℝ) ^ (k + 2))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : δ ≤ 1 / 5 := exp_neg_two_pow_le k
  have hc_le : (1 / 2 : ℝ) ^ (k + 2) * δ ≤ 1 / 4 := by
    have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hp := rapidBoundaryRadius_props k
  have hmeas_eq : poincareMeasure ℂ (rapidBoundaryAnnulus k) =
      ∫⁻ z in rapidBoundaryAnnulus k,
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(2 : ℝ))) ∂volume := by
    rw [poincareMeasure_def, Measure.restrict_apply (measurableSet_rapidBoundaryAnnulus k),
      inter_eq_left.mpr (rapidBoundaryAnnulus_subset_ball k),
      withDensity_apply _ (measurableSet_rapidBoundaryAnnulus k)]
    simp [Complex.finrank_real_complex]
  have hdens : ∀ z ∈ rapidBoundaryAnnulus k,
      (δ ^ 2)⁻¹ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 : ℝ)) ∧
        (1 - ‖z‖ ^ 2) ^ (-(2 : ℝ)) ≤ (16 / 9 : ℝ) * (δ ^ 2)⁻¹ := by
    intro z hz
    have hsq_lt : ‖z‖ ^ 2 < rapidBoundaryOuterRadius k ^ 2 :=
      pow_lt_pow_left₀ (mem_ball_zero_iff.mp hz.1) (norm_nonneg z) (by norm_num)
    have hsq_gt : rapidBoundaryInnerRadius k ^ 2 < ‖z‖ ^ 2 :=
      pow_lt_pow_left₀ (by simpa [mem_closedBall, dist_zero_right] using hz.2) hp.1.le (by norm_num)
    have h1_hi : 1 - ‖z‖ ^ 2 < δ := by linarith [hp.2.2.2.2.1]
    have h1_lo : (3 / 4 : ℝ) * δ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [hp.2.2.2.2.2]
    have h1_pos : 0 < 1 - ‖z‖ ^ 2 := by linarith
    rw [Real.rpow_neg h1_pos.le, Real.rpow_two]
    refine ⟨inv_anti₀ (sq_pos_of_pos h1_pos) (pow_le_pow_left₀ h1_pos.le h1_hi.le 2), ?_⟩
    have hsq_lo : (9 / 16 : ℝ) * δ ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by nlinarith
    calc ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ ≤ ((9 / 16 : ℝ) * δ ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq_lo
      _ = (16 / 9 : ℝ) * (δ ^ 2)⁻¹ := by field_simp
  rw [hmeas_eq]
  have hδ2 : δ ^ 2 ≠ 0 := by positivity
  constructor
  · calc ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ (k + 2))
        = ENNReal.ofReal ((δ ^ 2)⁻¹) * volume (rapidBoundaryAnnulus k) := by
          rw [volume_rapidBoundaryAnnulus k, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [δ]; field_simp
      _ = ∫⁻ _ in rapidBoundaryAnnulus k, ENNReal.ofReal ((δ ^ 2)⁻¹) ∂volume :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in rapidBoundaryAnnulus k, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(2 : ℝ))) ∂volume :=
          setLIntegral_mono' (measurableSet_rapidBoundaryAnnulus k) fun z hz ↦
            ENNReal.ofReal_le_ofReal (hdens z hz).1
  · calc ∫⁻ z in rapidBoundaryAnnulus k, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(2 : ℝ))) ∂volume
        ≤ ∫⁻ _ in rapidBoundaryAnnulus k, ENNReal.ofReal ((16 / 9 : ℝ) * (δ ^ 2)⁻¹) ∂volume :=
          setLIntegral_mono' (measurableSet_rapidBoundaryAnnulus k) fun z hz ↦
            ENNReal.ofReal_le_ofReal (hdens z hz).2
      _ = ENNReal.ofReal ((16 / 9 : ℝ) * (δ ^ 2)⁻¹) * volume (rapidBoundaryAnnulus k) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal ((16 / 9 : ℝ) * Real.pi * (1 / 2 : ℝ) ^ (k + 2)) := by
          rw [volume_rapidBoundaryAnnulus k, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [δ]; field_simp

/-- The concentric boundary annuli `rapidBoundaryAnnuli` have strictly positive, finite Poincaré
hyperbolic measure on `ball (0 : ℂ) 1`. -/
theorem poincareMeasure_rapidBoundaryAnnuli_pos_and_lt_top :
    0 < poincareMeasure ℂ rapidBoundaryAnnuli ∧ poincareMeasure ℂ rapidBoundaryAnnuli < ⊤ := by
  constructor
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
      ((poincareMeasure_rapidBoundaryAnnulus_bounds 0).1.trans
        (measure_mono (subset_iUnion rapidBoundaryAnnulus 0)))
  · have hsumm : Summable (fun k : ℕ ↦ (16 / 9 : ℝ) * Real.pi * (1 / 2 : ℝ) ^ (k + 2)) := by
      have hgeo : Summable (fun k : ℕ ↦ ((16 / 9 : ℝ) * Real.pi * (1 / 4)) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      convert hgeo using 1; ext k; ring
    calc poincareMeasure ℂ rapidBoundaryAnnuli
        = ∑' k : ℕ, poincareMeasure ℂ (rapidBoundaryAnnulus k) := by
          rw [rapidBoundaryAnnuli, measure_iUnion pairwise_disjoint_rapidBoundaryAnnulus
            measurableSet_rapidBoundaryAnnulus]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((16 / 9 : ℝ) * Real.pi * (1 / 2 : ℝ) ^ (k + 2)) :=
          tsum_le_tsum fun k ↦ (poincareMeasure_rapidBoundaryAnnulus_bounds k).2
      _ = ENNReal.ofReal (∑' k : ℕ, (16 / 9 : ℝ) * Real.pi * (1 / 2 : ℝ) ^ (k + 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

private lemma poincareMeasure_complex_eq_bergmanMeasure :
    poincareMeasure ℂ = bergmanMeasure ℂ := by
  rw [poincareMeasure_def, bergmanMeasure_def]
  simp [Complex.finrank_real_complex]

private lemma poincareDenom_complex_eq (x y : ℂ) :
    poincareDenom x y = ‖1 - ⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [poincareDenom_def, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [RCLike.inner_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma logCoshSq_bergmanDist_complex_eq {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    logCoshSq (bergmanDist z w) = logCoshSq (poincareDist z w) := by
  rw [logCoshSq_def, logCoshSq_def, cosh_sq_bergmanDist hz hw, cosh_sq_poincareDist hz hw,
    poincareDenom_complex_eq]
  have hsym : ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 = ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [RCLike.inner_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hsym]

/-- For every `x ∈ ball (0 : ℂ) 1`, the extended Lebesgue integral of the non-negative Poincaré
potential kernel `logCoshSq (poincareDist x y)` over `rapidBoundaryAnnuli` with respect to the
Poincaré hyperbolic measure `poincareMeasure ℂ` is `+∞`. -/
theorem lintegral_logCoshSq_poincareDist_rapidBoundaryAnnuli_eq_top
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    (∫⁻ y in rapidBoundaryAnnuli,
      ENNReal.ofReal (logCoshSq (poincareDist x y)) ∂poincareMeasure ℂ) = ⊤ := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hcx_pos : 0 < (1 - ‖x‖) / (1 + ‖x‖) := div_pos (by linarith) (by linarith [norm_nonneg x])
  obtain ⟨K, hK⟩ := exists_nat_gt (-Real.log ((1 - ‖x‖) / (1 + ‖x‖)))
  let g : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ y in rapidBoundaryAnnulus k,
      ENNReal.ofReal (logCoshSq (poincareDist x y)) ∂poincareMeasure ℂ
  have hstep : ∀ k : ℕ, K ≤ k → ENNReal.ofReal (Real.pi / 2) ≤ g k := by
    intro k hk
    have hpt : ∀ y ∈ rapidBoundaryAnnulus k,
        (2 : ℝ) ^ (k + 1) ≤ logCoshSq (poincareDist x y) := by
      intro y hy
      have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp (rapidBoundaryAnnulus_subset_ball k hy)
      have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      have hden_ge : (1 - ‖x‖) ^ 2 ≤ poincareDenom x y := by
        rw [poincareDenom_complex_eq]
        have hinner : ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ :=
          (norm_inner_le_norm x y).trans (by nlinarith [norm_nonneg x])
        have hsub : 1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
          have := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
          rw [norm_one] at this; linarith
        exact pow_le_pow_left₀ (by linarith) hsub 2
      have hquot : ((1 - ‖x‖) / (1 + ‖x‖)) / (1 - ‖y‖ ^ 2) ≤
          poincareDenom x y / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
        have hfac : (1 - ‖x‖) ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) =
            ((1 - ‖x‖) / (1 + ‖x‖)) / (1 - ‖y‖ ^ 2) := by
          have h1mx : 1 - ‖x‖ ≠ 0 := by linarith
          have h1px : 1 + ‖x‖ ≠ 0 := by linarith [norm_nonneg x]
          rw [show 1 - ‖x‖ ^ 2 = (1 - ‖x‖) * (1 + ‖x‖) by ring]; field_simp
        rw [← hfac]
        exact div_le_div_of_nonneg_right hden_ge (mul_nonneg hx1.le hy1.le)
      have hlog_ge : Real.log ((1 - ‖x‖) / (1 + ‖x‖)) - Real.log (1 - ‖y‖ ^ 2) ≤
          logCoshSq (poincareDist x y) := by
        rw [logCoshSq_def, cosh_sq_poincareDist hx' hy', ← Real.log_div hcx_pos.ne' hy1.ne']
        exact Real.log_le_log (div_pos hcx_pos hy1) hquot
      have hp := rapidBoundaryRadius_props k
      have hsq_gt : rapidBoundaryInnerRadius k ^ 2 < ‖y‖ ^ 2 :=
        pow_lt_pow_left₀ (by simpa [mem_closedBall, dist_zero_right] using hy.2) hp.1.le
          (by norm_num)
      have hlog_y : Real.log (1 - ‖y‖ ^ 2) ≤ -(2 : ℝ) ^ (k + 2) :=
        (Real.log_le_log hy1 (by linarith [hp.2.2.2.2.1])).trans_eq (Real.log_exp _)
      have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        have hnat : K ≤ 2 ^ (k + 1) :=
          hk.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
        exact_mod_cast hnat
      have h2pow : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
      linarith
    calc ENNReal.ofReal (Real.pi / 2)
        = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ (k + 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
          calc Real.pi / 2 = Real.pi * ((2 : ℝ) * (1 / 2)) ^ (k + 1) * (1 / 2) := by
                norm_num; ring
            _ = (2 : ℝ) ^ (k + 1) * (Real.pi * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2))) := by
                rw [mul_pow]; ring
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * poincareMeasure ℂ (rapidBoundaryAnnulus k) := by
          gcongr; exact (poincareMeasure_rapidBoundaryAnnulus_bounds k).1
      _ = ∫⁻ _ in rapidBoundaryAnnulus k, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ∂poincareMeasure ℂ :=
          (setLIntegral_const _ _).symm
      _ ≤ g k :=
          setLIntegral_mono' (measurableSet_rapidBoundaryAnnulus k) fun y hy ↦
            ENNReal.ofReal_le_ofReal (hpt y hy)
  rw [rapidBoundaryAnnuli,
    lintegral_iUnion measurableSet_rapidBoundaryAnnulus pairwise_disjoint_rapidBoundaryAnnulus]
  refine eq_top_iff.mpr ?_
  calc (⊤ : ℝ≥0∞)
      = ∑' _ : ℕ, ENNReal.ofReal (Real.pi / 2) := by rw [ENNReal.tsum_const]; simp [Real.pi_pos]
    _ ≤ ∑' m : ℕ, g (m + K) := tsum_le_tsum fun m ↦ hstep (m + K) (Nat.le_add_left K m)
    _ ≤ ∑' k : ℕ, g k := tsum_comp_le_tsum_of_injective (add_left_injective K) g

/-- For every `x ∈ ball (0 : ℂ) 1`, the Poincaré potential integrand (`\ref{hane}`) is NOT
integrable on `rapidBoundaryAnnuli` with respect to `poincareMeasure ℂ`. -/
theorem not_integrableOn_poincarePotential_rapidBoundaryAnnuli
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    ¬ IntegrableOn
      (fun y : ℂ ↦ Real.log ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / poincareDenom x y))
      rapidBoundaryAnnuli (poincareMeasure ℂ) := by
  intro hint
  have hcongr : EqOn
      (fun y : ℂ ↦ -Real.log ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / poincareDenom x y))
      (fun y : ℂ ↦ logCoshSq (poincareDist x y)) rapidBoundaryAnnuli := fun y hy ↦
    (logCoshSq_poincareDist_eq (mem_ball_zero_iff.mp hx)
      (mem_ball_zero_iff.mp (rapidBoundaryAnnuli_subset_ball hy))).symm
  have hint' := hint.neg.congr_fun hcongr measurableSet_rapidBoundaryAnnuli
  have hfin : (∫⁻ y in rapidBoundaryAnnuli,
      ‖logCoshSq (poincareDist x y)‖ₑ ∂poincareMeasure ℂ) < ⊤ := hint'.2
  rw [setLIntegral_congr_fun measurableSet_rapidBoundaryAnnuli
    fun _ _ ↦ Real.eNorm_of_nonneg (logCoshSq_nonneg _),
    lintegral_logCoshSq_poincareDist_rapidBoundaryAnnuli_eq_top hx] at hfin
  exact lt_irrefl ⊤ hfin

/-- For every `z ∈ ball (0 : ℂ) 1`, the extended Lebesgue integral of the non-negative Bergman
potential kernel `logCoshSq (bergmanDist z w)` over `rapidBoundaryAnnuli` with respect to the
Bergman hyperbolic measure `bergmanMeasure ℂ` is `+∞`. -/
theorem lintegral_logCoshSq_bergmanDist_rapidBoundaryAnnuli_eq_top
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∫⁻ w in rapidBoundaryAnnuli,
      ENNReal.ofReal (logCoshSq (bergmanDist z w)) ∂bergmanMeasure ℂ) = ⊤ := by
  rw [← poincareMeasure_complex_eq_bergmanMeasure,
    setLIntegral_congr_fun measurableSet_rapidBoundaryAnnuli fun w hw ↦ by
      rw [logCoshSq_bergmanDist_complex_eq (mem_ball_zero_iff.mp hz)
        (mem_ball_zero_iff.mp (rapidBoundaryAnnuli_subset_ball hw))]]
  exact lintegral_logCoshSq_poincareDist_rapidBoundaryAnnuli_eq_top hz

/-- For every `z ∈ ball (0 : ℂ) 1`, the Bergman potential integrand (`\ref{marte}`) is NOT
integrable on `rapidBoundaryAnnuli` with respect to `bergmanMeasure ℂ`. -/
theorem not_integrableOn_bergmanPotential_rapidBoundaryAnnuli
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ¬ IntegrableOn
      (fun w : ℂ ↦ Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪z, w⟫_ℂ‖ ^ 2))
      rapidBoundaryAnnuli (bergmanMeasure ℂ) := by
  rw [← poincareMeasure_complex_eq_bergmanMeasure]
  simp_rw [← poincareDenom_complex_eq]
  exact not_integrableOn_poincarePotential_rapidBoundaryAnnuli hz

/-- Sharpness of the boundary logarithmic moment integrability hypothesis in Theorem 3.1
(`\ref{prop2}`): the hyperbolic measure `poincareMeasure ℂ = bergmanMeasure ℂ` satisfies both
Poincaré and Bergman Lusin's condition (N), and the measurable set `rapidBoundaryAnnuli ⊆ ball 0 1`
has strictly positive, finite hyperbolic measure, yet both the Poincaré and Bergman non-negative
potential integrals diverge to `+∞` at every point of `ball (0 : ℂ) 1`. -/
theorem theorem_3_1_requires_boundary_log_integrability :
    SatisfiesPoincareLusinN (poincareMeasure ℂ) ∧
      SatisfiesBergmanLusinN (bergmanMeasure ℂ) ∧
      MeasurableSet rapidBoundaryAnnuli ∧
      rapidBoundaryAnnuli ⊆ ball (0 : ℂ) 1 ∧
      0 < poincareMeasure ℂ rapidBoundaryAnnuli ∧
      poincareMeasure ℂ rapidBoundaryAnnuli < ⊤ ∧
      (∀ x ∈ ball (0 : ℂ) 1,
        (∫⁻ y in rapidBoundaryAnnuli,
          ENNReal.ofReal (logCoshSq (poincareDist x y)) ∂poincareMeasure ℂ) = ⊤) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        (∫⁻ w in rapidBoundaryAnnuli,
          ENNReal.ofReal (logCoshSq (bergmanDist z w)) ∂bergmanMeasure ℂ) = ⊤) :=
  ⟨satisfiesPoincareLusinN_poincareMeasure,
    satisfiesBergmanLusinN_bergmanMeasure,
    measurableSet_rapidBoundaryAnnuli,
    rapidBoundaryAnnuli_subset_ball,
    poincareMeasure_rapidBoundaryAnnuli_pos_and_lt_top.1,
    poincareMeasure_rapidBoundaryAnnuli_pos_and_lt_top.2,
    fun _ hx ↦ lintegral_logCoshSq_poincareDist_rapidBoundaryAnnuli_eq_top hx,
    fun _ hz ↦ lintegral_logCoshSq_bergmanDist_rapidBoundaryAnnuli_eq_top hz⟩

end SharpnessCounterexample

end Papers.arxiv_2410_02257
