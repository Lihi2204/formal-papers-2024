/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Measure
public import Papers.arxiv_2403_18153.StationaryMap

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Symmetry Fixed Points and Equivalence of $\pi_{1,2}$ and $\pi_{2,2}$

Proves the fixed-point equivalence $\pi_{1,2}(\theta) = \theta \iff \pi_{2,2}(\theta) = \theta$,
pushforward equivariance of `nearestKernel` and `nearestStationary` under isometries (together
with preservation of symmetry along iterates and weak limits), and invariance of omnipresent
distributions, compact Haar probability measures, and uniform distributions on isometry-transitive
finite metric spaces.

## Main declarations

* `Papers.arxiv_2403_18153.nearestStationary_one_two_eq_iff_two_two`: fixed-point equivalence
  $\pi_{1,2}(\theta) = \theta \iff \pi_{2,2}(\theta) = \theta$.
* `Papers.arxiv_2403_18153.nearestKernel_of_not`,
  `Papers.arxiv_2403_18153.measurable_nearestStepKernel_eval`,
  `Papers.arxiv_2403_18153.nearestKernel_map_of_isometry_to`,
  `Papers.arxiv_2403_18153.nearestKernel_map_of_isometry`,
  `Papers.arxiv_2403_18153.nearestStationary_map_of_isometry`,
  `Papers.arxiv_2403_18153.iterate_nearestStationary_map_of_isometry`,
  `Papers.arxiv_2403_18153.tendsto_nearestStationary_iterate_map_of_isometry`: equivariance and
  symmetry preservation under isometries.
* `Papers.arxiv_2403_18153.diracProb`, `Papers.arxiv_2403_18153.twoPointProb`,
  `Papers.arxiv_2403_18153.IsOmnipresent`,
  `Papers.arxiv_2403_18153.nearestStationary_diracProb`,
  `Papers.arxiv_2403_18153.nearestStationary_twoPointProb`,
  `Papers.arxiv_2403_18153.IsOmnipresent.nearestStationary_eq`: omnipresent probability
  measures and their stationarity for all $\pi_{j,k}$.
* `Papers.arxiv_2403_18153.nearestStationary_haar`,
  `Papers.arxiv_2403_18153.nearestStationary_addHaar`,
  `Papers.arxiv_2403_18153.isProbabilityMeasure_uniformProb`,
  `Papers.arxiv_2403_18153.uniformProb`,
  `Papers.arxiv_2403_18153.uniformProb_map_of_isometry`,
  `Papers.arxiv_2403_18153.nearestStationary_uniformProb`: fixed points by compact group Haar
  symmetry and transitive finite isometry symmetry.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 3: Lemma `\ref{L:sym}`, Section
  `\ref{sec:symmetry}` (items `(i)`–`(iv)`),
  symmetry in the limit, and Theorem `\ref{P:k=2}` (`mappings_short` Theorem 3).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

section FixedPointKEq2

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

private lemma nearestKernel_one_two_add_two_two (θ : ProbabilityMeasure S) {A : Set S}
    (hA : MeasurableSet A) :
    ((θ : Measure S).bind (nearestKernel θ 1 2)) A +
        ((θ : Measure S).bind (nearestKernel θ 2 2)) A =
      (2 : ℝ≥0∞) * (θ : Measure S) A := by
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _),
    ← lintegral_add_left ((nearestKernel θ 1 2).measurable_coe hA)]
  have hpt : ∀ s : S,
      nearestKernel θ 1 2 s A + nearestKernel θ 2 2 s A = (2 : ℝ≥0∞) * (θ : Measure S) A :=
    fun s ↦ by
      simpa [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide] using
        sum_nearestKernel_eq_mul θ 2 s hA
  simp_rw [hpt, lintegral_const, measure_univ, mul_one]

/-- `θ` is a fixed point of $\pi_{1,2}$ if and only if it is a fixed point of $\pi_{2,2}$. -/
theorem nearestStationary_one_two_eq_iff_two_two (θ : ProbabilityMeasure S) :
    nearestStationary θ 1 2 = θ ↔ nearestStationary θ 2 2 = θ := by
  refine ⟨fun h12 ↦ ?_, fun h22 ↦ ?_⟩
  · have hinv12 : (nearestKernel θ 1 2).Invariant (θ : Measure S) := by
      simpa only [h12] using nearestStationary_invariant θ (j := 1) (k := 2)
        (by decide) (by decide) (by decide)
    have hinv22 : (nearestKernel θ 2 2).Invariant (θ : Measure S) := by
      rw [Kernel.Invariant]
      ext A hA
      have hsum := nearestKernel_one_two_add_two_two θ hA
      rw [hinv12.def, two_mul] at hsum
      exact (ENNReal.add_right_inj (measure_ne_top (θ : Measure S) A)).mp hsum
    exact (eq_nearestStationary_of_invariant θ (j := 2) (k := 2)
      (by decide) (by decide) (by decide) hinv22).symm
  · have hinv22 : (nearestKernel θ 2 2).Invariant (θ : Measure S) := by
      simpa only [h22] using nearestStationary_invariant θ (j := 2) (k := 2)
        (by decide) (by decide) (by decide)
    have hinv12 : (nearestKernel θ 1 2).Invariant (θ : Measure S) := by
      rw [Kernel.Invariant]
      ext A hA
      have hsum := nearestKernel_one_two_add_two_two θ hA
      rw [hinv22.def, two_mul] at hsum
      exact (ENNReal.add_left_inj (measure_ne_top (θ : Measure S) A)).mp hsum
    exact (eq_nearestStationary_of_invariant θ (j := 1) (k := 2)
      (by decide) (by decide) (by decide) hinv12).symm

end FixedPointKEq2

section SymmetryEquivariance

private lemma tieGroup_comp_isometry {S' S : Type*} [PseudoMetricSpace S'] [PseudoMetricSpace S]
    {ι : S' → S} (hι : Isometry ι) (s : S') {k : ℕ} (y : Fin k → S') (j : ℕ) :
    tieGroup (ι s) (fun i ↦ ι (y i)) j = tieGroup s y j := by
  ext i
  simp only [mem_tieGroup, closerCount_def, tieCount_def, hι.dist_eq]

section SingleSpace

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

/-- Measurability of the tie-group evaluation integrand for `nearestStepKernel` at fixed `s`. -/
theorem measurable_nearestStepKernel_eval {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (s : S) {A : Set S} (hA : MeasurableSet A) :
    Measurable fun y : Fin k → S ↦
      ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i) := by
  have heq : (fun y : Fin k → S ↦
      ((tieGroup s y j).card : ℝ≥0∞)⁻¹ * ∑ i ∈ tieGroup s y j, A.indicator 1 (y i)) =
      fun y ↦ nearestStepKernel (S := S) j k (s, y) A := by
    funext y
    exact (nearestStepKernel_apply_measurable hj1 hjk s y hA).symm
  rw [heq]
  exact ((nearestStepKernel (S := S) j k).measurable_coe hA).comp measurable_prodMk_left

/-- Outside `1 ≤ j ∧ j ≤ k`, `nearestKernel θ j k s` degenerates to `Measure.dirac s`. -/
theorem nearestKernel_of_not (θ : ProbabilityMeasure S) {j k : ℕ}
    (hjk : ¬(1 ≤ j ∧ j ≤ k)) (s : S) :
    nearestKernel θ j k s = Measure.dirac s := by
  ext A hA
  rw [nearestKernel_apply θ j k s hA]
  have hstep : ∀ y : Fin k → S, nearestStepKernel (S := S) j k (s, y) A = Measure.dirac s A :=
    fun y ↦ by simp [nearestStepKernel_apply, hjk]
  simp_rw [hstep, lintegral_const, measure_univ, mul_one]

end SingleSpace

/-- Pushforward equivariance of `nearestKernel` along an isometry between pseudometric spaces
pushing forward `θ'` to `θ`. -/
theorem nearestKernel_map_of_isometry_to {S' S : Type*} [PseudoMetricSpace S']
    [PseudoMetricSpace S] [SecondCountableTopology S'] [SecondCountableTopology S]
    [MeasurableSpace S'] [MeasurableSpace S] [BorelSpace S'] [BorelSpace S]
    {θ' : ProbabilityMeasure S'} {θ : ProbabilityMeasure S} {ι : S' → S}
    (hι : Isometry ι) (hmap : θ'.map ι = θ) (j k : ℕ) (s : S') :
    (nearestKernel θ' j k s).map ι = nearestKernel θ j k (ι s) := by
  by_cases hjk : 1 ≤ j ∧ j ≤ k
  · ext A hA
    rw [Measure.map_apply hι.continuous.measurable hA,
      nearestKernel_apply_of_le hjk.1 hjk.2 s (hι.continuous.measurable hA),
      nearestKernel_apply_of_le hjk.1 hjk.2 (ι s) hA]
    let πθ' : Measure (Fin k → S') := Measure.pi fun _ : Fin k ↦ (θ' : Measure S')
    let Φ : (Fin k → S') → (Fin k → S) := fun y i ↦ ι (y i)
    have hθ_map : (θ' : Measure S').map ι = (θ : Measure S) := by
      rw [← ProbabilityMeasure.toMeasure_map, hmap]
    have hpi_map : πθ'.map Φ = Measure.pi fun _ : Fin k ↦ (θ : Measure S) := by
      dsimp [πθ', Φ]
      rw [Measure.pi_map_pi (fun _ ↦ hι.continuous.aemeasurable)]
      simp_rw [hθ_map]
    have hΦ_meas : Measurable Φ :=
      Measurable.of_eval fun i ↦ hι.continuous.measurable.comp (measurable_pi_apply i)
    calc
      ∫⁻ y : Fin k → S', ((tieGroup s y j).card : ℝ≥0∞)⁻¹ *
          ∑ i ∈ tieGroup s y j, (ι ⁻¹' A).indicator 1 (y i) ∂πθ'
        = ∫⁻ y : Fin k → S', ((tieGroup (ι s) (Φ y) j).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup (ι s) (Φ y) j, A.indicator 1 (Φ y i) ∂πθ' := by
          refine lintegral_congr fun y ↦ ?_
          have htie : tieGroup (ι s) (Φ y) j = tieGroup s y j :=
            tieGroup_comp_isometry hι s y j
          have hind : ∀ i : Fin k,
              (ι ⁻¹' A).indicator (1 : S' → ℝ≥0∞) (y i) = A.indicator 1 (Φ y i) := fun i ↦ by
            by_cases hmem : ι (y i) ∈ A <;> simp [Φ, hmem]
          rw [htie]
          simp_rw [hind]
      _ = ∫⁻ y : Fin k → S, ((tieGroup (ι s) y j).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup (ι s) y j, A.indicator 1 (y i) ∂(πθ'.map Φ) :=
          (lintegral_map (measurable_nearestStepKernel_eval hjk.1 hjk.2 (ι s) hA) hΦ_meas).symm
      _ = ∫⁻ y : Fin k → S, ((tieGroup (ι s) y j).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup (ι s) y j, A.indicator 1 (y i)
            ∂(Measure.pi fun _ : Fin k ↦ (θ : Measure S)) := by rw [hpi_map]
  · rw [nearestKernel_of_not θ' hjk s, nearestKernel_of_not θ hjk (ι s),
      Measure.map_dirac' hι.continuous.measurable]

section SelfEquivariance

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

/-- Pushforward equivariance of `nearestKernel θ j k` under an isometry preserving `θ`. -/
theorem nearestKernel_map_of_isometry {θ : ProbabilityMeasure S} {ι : S → S} (hι : Isometry ι)
    (hθ : θ.map ι = θ) (j k : ℕ) (s : S) :
    (nearestKernel θ j k s).map ι = nearestKernel θ j k (ι s) :=
  nearestKernel_map_of_isometry_to hι hθ j k s

/-- If `θ` is invariant under an isometry `ι`, then so is `nearestStationary θ j k`. -/
theorem nearestStationary_map_of_isometry {θ : ProbabilityMeasure S} {ι : S → S}
    (hι : Isometry ι) (hθ : θ.map ι = θ) (j k : ℕ) :
    (nearestStationary θ j k).map ι = nearestStationary θ j k := by
  by_cases h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k
  · refine eq_nearestStationary_of_invariant θ h.1 h.2.1 h.2.2 ?_
    rw [Kernel.Invariant, ProbabilityMeasure.toMeasure_map]
    have hpi : (nearestStationary θ j k : Measure S).bind (nearestKernel θ j k) =
        nearestStationary θ j k := (nearestStationary_invariant θ h.1 h.2.1 h.2.2).def
    calc
      ((nearestStationary θ j k : Measure S).map ι).bind (nearestKernel θ j k)
        = (nearestStationary θ j k : Measure S).bind fun s ↦ nearestKernel θ j k (ι s) :=
          Measure.bind_map hι.continuous.aemeasurable (Kernel.aemeasurable _)
      _ = (nearestStationary θ j k : Measure S).bind fun s ↦ (nearestKernel θ j k s).map ι := by
          simp_rw [nearestKernel_map_of_isometry hι hθ j k]
      _ = ((nearestStationary θ j k : Measure S).bind (nearestKernel θ j k)).map ι :=
          (Measure.map_bind (Kernel.aemeasurable _) hι.continuous.aemeasurable).symm
      _ = (nearestStationary θ j k : Measure S).map ι := by rw [hpi]
  · rw [nearestStationary_of_not θ h, hθ]

/-- Every iterate `(nearestStationary · j k)^[n] θ` preserves invariance under an isometry `ι`
preserving `θ`. -/
theorem iterate_nearestStationary_map_of_isometry {θ : ProbabilityMeasure S} {ι : S → S}
    (hι : Isometry ι) (hθ : θ.map ι = θ) (j k n : ℕ) :
    ((fun μ ↦ nearestStationary μ j k)^[n] θ).map ι =
      (fun μ ↦ nearestStationary μ j k)^[n] θ := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq] using hθ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact nearestStationary_map_of_isometry hι ih j k

/-- Any weak limit of iterates `(nearestStationary · j k)^[n] θ` inherits invariance under an
isometry `ι` preserving `θ`. -/
theorem tendsto_nearestStationary_iterate_map_of_isometry {θ φ : ProbabilityMeasure S}
    {ι : S → S} (hι : Isometry ι) (hθ : θ.map ι = θ) {j k : ℕ}
    (htend : Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ j k)^[n] θ) atTop (𝓝 φ)) :
    φ.map ι = φ := by
  have hmap : Tendsto (fun n ↦ ((fun μ ↦ nearestStationary μ j k)^[n] θ).map ι)
      atTop (𝓝 (φ.map ι)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htend hι.continuous
  simp_rw [iterate_nearestStationary_map_of_isometry hι hθ j k] at hmap
  exact tendsto_nhds_unique hmap htend

end SelfEquivariance

end SymmetryEquivariance

section OmnipresentDefs

variable {S : Type*} [MeasurableSpace S]

/-- The point-mass probability measure $\delta_s$ as a `ProbabilityMeasure S`. -/
def diracProb (s : S) : ProbabilityMeasure S :=
  ⟨Measure.dirac s, Measure.dirac.isProbabilityMeasure⟩

/-- Definitional unfolding of `diracProb`. -/
theorem diracProb_def (s : S) :
    diracProb s = ⟨Measure.dirac s, Measure.dirac.isProbabilityMeasure⟩ := by rfl

/-- Underlying measure of `diracProb s`. -/
@[simp]
theorem coe_diracProb (s : S) : (diracProb s : Measure S) = Measure.dirac s := by rfl

/-- Every uniform two-point average $\frac{1}{2}(\delta_{s_1} + \delta_{s_2})$ is a
probability measure. -/
theorem isProbabilityMeasure_twoPointProb (s₁ s₂ : S) :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac s₁ + Measure.dirac s₂)) := ⟨by
  simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, mul_one]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- The uniform two-point probability distribution $\frac{1}{2}(\delta_{s_1} + \delta_{s_2})$. -/
def twoPointProb (s₁ s₂ : S) : ProbabilityMeasure S :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac s₁ + Measure.dirac s₂),
    isProbabilityMeasure_twoPointProb s₁ s₂⟩

/-- Definitional unfolding of `twoPointProb`. -/
theorem twoPointProb_def (s₁ s₂ : S) :
    twoPointProb s₁ s₂ =
      ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac s₁ + Measure.dirac s₂),
        isProbabilityMeasure_twoPointProb s₁ s₂⟩ := by rfl

/-- Underlying measure of `twoPointProb s₁ s₂`. -/
@[simp]
theorem coe_twoPointProb (s₁ s₂ : S) :
    (twoPointProb s₁ s₂ : Measure S) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac s₁ + Measure.dirac s₂) := by
  rfl

/-- A probability measure is *omnipresent* if it is a Dirac measure $\delta_s$ or a uniform
two-point distribution $\frac{1}{2}(\delta_{s_1} + \delta_{s_2})$. -/
def IsOmnipresent (μ : ProbabilityMeasure S) : Prop :=
  (∃ s, μ = diracProb s) ∨ (∃ s₁ s₂, μ = twoPointProb s₁ s₂)

/-- Definitional unfolding of `IsOmnipresent`. -/
theorem isOmnipresent_def (μ : ProbabilityMeasure S) :
    IsOmnipresent μ = ((∃ s, μ = diracProb s) ∨ (∃ s₁ s₂, μ = twoPointProb s₁ s₂)) := by rfl

/-- Characterization of `IsOmnipresent`. -/
@[simp, grind =]
theorem isOmnipresent_iff {μ : ProbabilityMeasure S} :
    IsOmnipresent μ ↔ (∃ s, μ = diracProb s) ∨ (∃ s₁ s₂, μ = twoPointProb s₁ s₂) := by
  rfl

end OmnipresentDefs

section OmnipresentFixedPoints

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

/-- Every Dirac distribution $\delta_s$ is a fixed point of $\pi_{j,k}$. -/
theorem nearestStationary_diracProb (s : S) (j k : ℕ) :
    nearestStationary (diracProb s) j k = diracProb s := by
  by_cases h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k
  · refine (eq_nearestStationary_of_invariant (diracProb s) h.1 h.2.1 h.2.2 ?_).symm
    rw [Kernel.Invariant]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), coe_diracProb, lintegral_dirac' _
      ((nearestKernel (diracProb s) j k).measurable_coe hA)]
    have hdir : diracProb s = (Measure.dirac s).toProbabilityMeasure := by rfl
    rw [hdir, nearestKernel_dirac s s h.1 h.2.1]
  · exact nearestStationary_of_not (diracProb s) h

private lemma twoPointProb_invariant_nearestKernel (s₁ s₂ : S) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (nearestKernel (twoPointProb s₁ s₂) j k).Invariant (twoPointProb s₁ s₂ : Measure S) := by
  rw [Kernel.Invariant]
  ext A hA
  let θ : ProbabilityMeasure S := twoPointProb s₁ s₂
  let β : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hβ_prob : IsProbabilityMeasure β := ⟨by
    simp only [β, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [← two_mul, mul_one]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  let pick : Bool → S := fun b ↦ if b then s₁ else s₂
  have hpick_meas : Measurable pick := Measurable.of_discrete
  have hβ_map : β.map pick = (θ : Measure S) := by
    ext E hE
    rw [Measure.map_apply hpick_meas hE, coe_twoPointProb]
    simp only [β, smul_apply, add_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (hpick_meas hE), Measure.dirac_apply' _ (hpick_meas hE),
      Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE]
    rfl
  let πβ : Measure (Fin k → Bool) := Measure.pi fun _ : Fin k ↦ β
  let evalPick : (Fin k → Bool) → (Fin k → S) := fun b i ↦ pick (b i)
  have heval_meas : Measurable evalPick :=
    Measurable.of_eval fun i ↦ hpick_meas.comp (measurable_pi_apply i)
  have hpi_map : πβ.map evalPick = Measure.pi fun _ : Fin k ↦ (θ : Measure S) := by
    dsimp [πβ, evalPick]
    rw [Measure.pi_map_pi (fun _ ↦ hpick_meas.aemeasurable)]
    simp_rw [hβ_map]
  let flip : (Fin k → Bool) → (Fin k → Bool) := fun b i ↦ ! b i
  have hflip_meas : Measurable flip :=
    Measurable.of_eval fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
  have hβ_flip : β.map Bool.not = β := by
    ext E hE
    rw [Measure.map_apply Measurable.of_discrete hE]
    simp only [β, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ (Measurable.of_discrete hE), Measure.dirac_apply' _ hE]
    rw [add_comm]
    rfl
  have hpi_flip : πβ.map flip = πβ := by
    dsimp [πβ, flip]
    rw [Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
    simp_rw [hβ_flip]
  have htie_flip : ∀ b : Fin k → Bool,
      tieGroup s₁ (evalPick b) j = tieGroup s₂ (evalPick (flip b)) j := fun b ↦ by
    have hdist_eq : ∀ m : Fin k, dist s₁ (evalPick b m) = dist s₂ (evalPick (flip b) m) :=
      fun m ↦ by cases hbm : b m <;> simp [evalPick, flip, pick, hbm, dist_comm]
    ext i
    simp only [mem_tieGroup, closerCount_def, tieCount_def, hdist_eq]
  have hstep_meas : ∀ s : S, Measurable fun b : Fin k → Bool ↦
      ((tieGroup s (evalPick b) j).card : ℝ≥0∞)⁻¹ *
        ∑ i ∈ tieGroup s (evalPick b) j, A.indicator 1 (evalPick b i) := fun s ↦
    (measurable_nearestStepKernel_eval hj1 hjk s hA).comp heval_meas
  have hstep_sum :
      nearestKernel θ j k s₁ A + nearestKernel θ j k s₂ A =
        A.indicator (1 : S → ℝ≥0∞) s₁ + A.indicator (1 : S → ℝ≥0∞) s₂ := by
    have heval_ker : ∀ s : S, nearestKernel θ j k s A =
        ∫⁻ b : Fin k → Bool, ((tieGroup s (evalPick b) j).card : ℝ≥0∞)⁻¹ *
          ∑ i ∈ tieGroup s (evalPick b) j, A.indicator 1 (evalPick b i) ∂πβ := fun s ↦ by
      rw [nearestKernel_apply_of_le hj1 hjk s hA, ← hpi_map,
        lintegral_map (measurable_nearestStepKernel_eval hj1 hjk s hA) heval_meas]
    rw [heval_ker s₁, heval_ker s₂]
    have hs₂_flip :
        ∫⁻ b : Fin k → Bool, ((tieGroup s₂ (evalPick b) j).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup s₂ (evalPick b) j, A.indicator 1 (evalPick b i) ∂πβ =
          ∫⁻ b : Fin k → Bool, ((tieGroup s₂ (evalPick (flip b)) j).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup s₂ (evalPick (flip b)) j,
              A.indicator 1 (evalPick (flip b) i) ∂πβ := by
      conv_lhs => rw [← hpi_flip]
      exact lintegral_map (hstep_meas s₂) hflip_meas
    rw [hs₂_flip, ← lintegral_add_left (hstep_meas s₁)]
    have hpt : ∀ b : Fin k → Bool,
        ((tieGroup s₁ (evalPick b) j).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup s₁ (evalPick b) j, A.indicator 1 (evalPick b i) +
          ((tieGroup s₂ (evalPick (flip b)) j).card : ℝ≥0∞)⁻¹ *
            ∑ i ∈ tieGroup s₂ (evalPick (flip b)) j, A.indicator 1 (evalPick (flip b) i) =
        A.indicator (1 : S → ℝ≥0∞) s₁ + A.indicator (1 : S → ℝ≥0∞) s₂ := fun b ↦ by
      rw [← htie_flip b, ← mul_add, ← Finset.sum_add_distrib]
      have hind : ∀ i : Fin k,
          A.indicator (1 : S → ℝ≥0∞) (evalPick b i) +
            A.indicator (1 : S → ℝ≥0∞) (evalPick (flip b) i) =
          A.indicator 1 s₁ + A.indicator 1 s₂ := fun i ↦ by
        cases hbi : b i <;> simp [evalPick, flip, pick, hbi, add_comm]
      simp_rw [hind, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hpos : ((tieGroup s₁ (evalPick b) j).card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (tieGroup_nonempty s₁ (evalPick b) hj1 hjk).card_pos.ne'
      rw [ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _), one_mul]
    simp_rw [hpt, lintegral_const, measure_univ, mul_one]
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  change ∫⁻ s, nearestKernel θ j k s A ∂(twoPointProb s₁ s₂ : Measure S) =
    (twoPointProb s₁ s₂ : Measure S) A
  rw [coe_twoPointProb, lintegral_smul_measure,
    lintegral_add_measure, lintegral_dirac' _ ((nearestKernel θ j k).measurable_coe hA),
    lintegral_dirac' _ ((nearestKernel θ j k).measurable_coe hA), hstep_sum]
  simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, mul_add]

/-- Every uniform two-point distribution $\frac{1}{2}(\delta_{s_1} + \delta_{s_2})$ is a fixed
point of $\pi_{j,k}$. -/
theorem nearestStationary_twoPointProb (s₁ s₂ : S) (j k : ℕ) :
    nearestStationary (twoPointProb s₁ s₂) j k = twoPointProb s₁ s₂ := by
  by_cases h : 1 ≤ j ∧ j ≤ k ∧ 2 ≤ k
  · exact (eq_nearestStationary_of_invariant (twoPointProb s₁ s₂) h.1 h.2.1 h.2.2
      (twoPointProb_invariant_nearestKernel s₁ s₂ h.1 h.2.1)).symm
  · exact nearestStationary_of_not (twoPointProb s₁ s₂) h

/-- Every omnipresent probability measure is a fixed point of $\pi_{j,k}$. -/
theorem IsOmnipresent.nearestStationary_eq {μ : ProbabilityMeasure S}
    (hμ : IsOmnipresent μ) (j k : ℕ) :
    nearestStationary μ j k = μ := by
  rcases isOmnipresent_iff.mp hμ with ⟨s, rfl⟩ | ⟨s₁, s₂, rfl⟩
  · exact nearestStationary_diracProb s j k
  · exact nearestStationary_twoPointProb s₁ s₂ j k

end OmnipresentFixedPoints

section HaarFixedPoint

/-- Every Haar probability measure on a compact topological group with a left-invariant metric is
a fixed point of $\pi_{j,k}$. -/
@[to_additive /-- Every additive Haar probability measure on a compact
additive topological group whose metric is left-invariant is a fixed point of $\pi_{j,k}$. -/]
theorem nearestStationary_haar {G : Type*} [MetricSpace G] [CompactSpace G] [Group G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (hdist : ∀ g : G, Isometry (g * ·)) (μ : ProbabilityMeasure G)
    [Measure.IsHaarMeasure (μ : Measure G)] (j k : ℕ) :
    nearestStationary μ j k = μ := by
  have hμ_inv : ∀ g : G, μ.map (g * ·) = μ := fun g ↦
    ProbabilityMeasure.toMeasure_injective (MeasureTheory.map_mul_left_eq_self (μ : Measure G) g)
  have hstat_inv : Measure.IsMulLeftInvariant (nearestStationary μ j k : Measure G) :=
    ⟨fun g ↦ by
      rw [← ProbabilityMeasure.toMeasure_map,
        nearestStationary_map_of_isometry (hdist g) (hμ_inv g)]⟩
  have hsmul : (nearestStationary μ j k : Measure G) =
      Measure.haarScalarFactor (nearestStationary μ j k : Measure G) (μ : Measure G) •
        (μ : Measure G) :=
    Measure.isMulInvariant_eq_smul_of_compactSpace (nearestStationary μ j k : Measure G)
      (μ : Measure G)
  have huniv :
      Measure.haarScalarFactor (nearestStationary μ j k : Measure G) (μ : Measure G) = 1 := by
    have h := congrArg (fun m : Measure G ↦ m univ) hsmul
    rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  apply ProbabilityMeasure.toMeasure_injective
  rw [hsmul, huniv, one_smul]

end HaarFixedPoint

section UniformFiniteFixedPoint

/-- The normalized counting measure `(Fintype.card S : ℝ≥0∞)⁻¹ • Measure.count` on a nonempty
finite space is a probability measure. -/
theorem isProbabilityMeasure_uniformProb (S : Type*) [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    IsProbabilityMeasure ((Fintype.card S : ℝ≥0∞)⁻¹ • (Measure.count : Measure S)) := ⟨by
  have hcount : (Measure.count : Measure S) univ = Fintype.card S := by
    rw [← Finset.coe_univ, Measure.count_apply_finset Finset.univ, Finset.card_univ]
  rw [smul_apply, smul_eq_mul, hcount]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)⟩

/-- The uniform probability measure on a nonempty finite measurable space with measurable
singletons. -/
def uniformProb (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] : ProbabilityMeasure S :=
  ⟨(Fintype.card S : ℝ≥0∞)⁻¹ • Measure.count, isProbabilityMeasure_uniformProb S⟩

/-- Definitional unfolding of `uniformProb`. -/
theorem uniformProb_def (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] :
    uniformProb S =
      ⟨(Fintype.card S : ℝ≥0∞)⁻¹ • Measure.count, isProbabilityMeasure_uniformProb S⟩ := by rfl

/-- Underlying measure of `uniformProb S`. -/
theorem coe_uniformProb (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] :
    (uniformProb S : Measure S) = (Fintype.card S : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- Each singleton has mass `(Fintype.card S : ℝ≥0∞)⁻¹` under `uniformProb S`. -/
@[simp]
theorem uniformProb_singleton {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (s : S) :
    (uniformProb S : Measure S) {s} = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  rw [coe_uniformProb, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Any isometry on a nonempty finite metric space preserves `uniformProb S`. -/
theorem uniformProb_map_of_isometry {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [Fintype S] [Nonempty S] {ι : S → S} (hι : Isometry ι) :
    (uniformProb S).map ι = uniformProb S := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.ext_iff_singleton]
  intro s
  rw [Measure.map_apply hι.continuous.measurable (measurableSet_singleton s)]
  obtain ⟨s₀, rfl⟩ := (Finite.injective_iff_bijective.mp hι.injective).surjective s
  have hpre : ι ⁻¹' {ι s₀} = {s₀} := by
    ext x
    simp [hι.injective.eq_iff]
  rw [hpre, uniformProb_singleton, uniformProb_singleton]

/-- On an isometry-transitive nonempty finite metric space, `uniformProb S` is a fixed point of
$\pi_{j,k}$. -/
theorem nearestStationary_uniformProb {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [Fintype S] [Nonempty S]
    (htrans : ∀ s₁ s₂ : S, ∃ ι : S → S, Isometry ι ∧ ι s₁ = s₂) (j k : ℕ) :
    nearestStationary (uniformProb S) j k = uniformProb S := by
  let π : ProbabilityMeasure S := nearestStationary (uniformProb S) j k
  have hconst : ∀ s₁ s₂ : S, (π : Measure S) {s₁} = (π : Measure S) {s₂} := by
    intro s₁ s₂
    obtain ⟨ι, hι, hιs⟩ := htrans s₁ s₂
    have hmap : π.map ι = π :=
      nearestStationary_map_of_isometry hι (uniformProb_map_of_isometry hι) j k
    have hpre : ι ⁻¹' {s₂} = {s₁} := by
      ext x
      simp [← hιs, hι.injective.eq_iff]
    calc
      (π : Measure S) {s₁} = (π : Measure S) (ι ⁻¹' {s₂}) := by rw [hpre]
      _ = ((π.map ι : ProbabilityMeasure S) : Measure S) {s₂} := by
          rw [ProbabilityMeasure.toMeasure_map,
            Measure.map_apply hι.continuous.measurable (measurableSet_singleton s₂)]
      _ = (π : Measure S) {s₂} := by rw [hmap]
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have huniv : (Fintype.card S : ℝ≥0∞) * (π : Measure S) {s₀} = 1 := by
    calc
      (Fintype.card S : ℝ≥0∞) * (π : Measure S) {s₀}
        = ∑ _s : S, (π : Measure S) {s₀} := by simp
      _ = ∑ s : S, (π : Measure S) {s} := by
          refine Finset.sum_congr rfl fun s _ ↦ hconst s₀ s
      _ = (π : Measure S) (Finset.univ : Finset S) := MeasureTheory.sum_measure_singleton
      _ = (π : Measure S) univ := by simp
      _ = 1 := measure_univ
  have hcard0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hval : (π : Measure S) {s₀} = (Fintype.card S : ℝ≥0∞)⁻¹ := by
    calc
      (π : Measure S) {s₀}
        = (Fintype.card S : ℝ≥0∞)⁻¹ * ((Fintype.card S : ℝ≥0∞) * (π : Measure S) {s₀}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top _), one_mul]
      _ = (Fintype.card S : ℝ≥0∞)⁻¹ := by rw [huniv, mul_one]
  apply ProbabilityMeasure.toMeasure_injective
  rw [Measure.ext_iff_singleton]
  intro s
  rw [hconst s s₀, hval, uniformProb_singleton]

end UniformFiniteFixedPoint

end Papers.arxiv_2403_18153
