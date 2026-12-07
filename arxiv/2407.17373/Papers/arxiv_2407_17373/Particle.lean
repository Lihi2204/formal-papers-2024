module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Papers.arxiv_2407_17373.Defs

import PaperLib.Probability.FunctionalLimit.BrownianGluing

/-!
# Continuous-Time Finite-Particle Min-Max CBO Dynamics

Formalizes the continuous-time $2N$-particle anisotropic consensus-based min-max optimization
SDE system (`particle`, equations (2.1)--(2.3)) from Section 2 of Borghi--Huang--Qiu
(`CBO_for_MinMax_Problems.tex`, lines 384--398), together with empirical-measure consensus
identities and an explicit non-degenerate consensus-equilibrium solution witness for arbitrary
`N > 0` and dimension `d`.

## Main declarations

- `Papers.«arxiv-2407.17373».IsParticleCBO`
- `Papers.«arxiv-2407.17373».empiricalMeasure_const`
- `Papers.«arxiv-2407.17373».innerConsensus_empiricalMeasure_const`
- `Papers.«arxiv-2407.17373».outerConsensus_empiricalMeasure_const`
- `Papers.«arxiv-2407.17373».isParticleCBO_consensus_witness`

## Source correspondence

- `particle`, `YaN`, `XaN` (`CBO_for_MinMax_Problems.tex`, lines 384--398, equations (2.1)--(2.3)):
  `IsParticleCBO`, `empiricalMeasure_const`, `innerConsensus_empiricalMeasure_const`,
  `outerConsensus_empiricalMeasure_const`, `isParticleCBO_consensus_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2407_17373

section ParticleSystem

/-- Continuous-time $2N$-particle anisotropic consensus-based min-max optimization SDE system
(`particle`, equations (2.1)--(2.3)) driven by independent filtered Brownian motions
`B = ((B^{X,i}, B^{Y,i}))_{i ∈ Fin N}` on `(ℱ, P)` with drift parameters `lam₁, lam₂`,
diffusion parameters `sig₁, sig₂`, and Laplace parameters `α, β`. -/
structure IsParticleCBO {d N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (B : (Fin N × (Fin d ⊕ Fin d)) → ℝ≥0 → Ω → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ lam₂ sig₁ sig₂ α β : ℝ)
    (X Y : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The driving `2Nd`-dimensional Brownian family is independent and filtered. -/
  isIndepBrownian : IsFilteredIndepPreBrownian ℱ B P
  /-- Each Brownian coordinate has `P`-almost surely continuous sample paths. -/
  ae_continuous_B : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)
  /-- Each coordinate of each `X^i` is strongly predictable with respect to `ℱ`. -/
  isStronglyPredictable_X :
    ∀ i : Fin N, ∀ k : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ X i t ω k)
  /-- Each coordinate of each `Y^i` is strongly predictable with respect to `ℱ`. -/
  isStronglyPredictable_Y :
    ∀ i : Fin N, ∀ k : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ Y i t ω k)
  /-- Each coordinate of each `X^i` has `P`-almost surely continuous sample paths. -/
  ae_continuous_X : ∀ i : Fin N, ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω k)
  /-- Each coordinate of each `Y^i` has `P`-almost surely continuous sample paths. -/
  ae_continuous_Y : ∀ i : Fin N, ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ Y i t ω k)
  /-- Coordinatewise anisotropic SDE for each outer particle `X^i`. -/
  sde_X : ∀ i : Fin N, ∀ k : Fin d, ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T,
    X i t ω k = X i 0 ω k +
      (isIndepBrownian.coord_isFilteredPreBrownianReal (i, Sum.inl k)).localItoIntegral
        (fun s ω' ↦
          sig₁ * (X i s ω' k -
            outerConsensus E α β
              (empiricalMeasure fun j ↦ X j s ω')
              (empiricalMeasure fun j ↦ Y j s ω') k)) t ω +
      ∫ s in Set.Iic t,
        (-lam₁ * (X i s ω k -
          outerConsensus E α β
            (empiricalMeasure fun j ↦ X j s ω)
            (empiricalMeasure fun j ↦ Y j s ω) k)) ∂nnvolume
  /-- Coordinatewise anisotropic SDE for each inner particle `Y^i`. -/
  sde_Y : ∀ i : Fin N, ∀ k : Fin d, ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T,
    Y i t ω k = Y i 0 ω k +
      (isIndepBrownian.coord_isFilteredPreBrownianReal (i, Sum.inr k)).localItoIntegral
        (fun s ω' ↦
          sig₂ * (Y i s ω' k -
            innerConsensus E β
              (empiricalMeasure fun j ↦ Y j s ω') (X i s ω') k)) t ω +
      ∫ s in Set.Iic t,
        (-lam₂ * (Y i s ω k -
          innerConsensus E β
            (empiricalMeasure fun j ↦ Y j s ω) (X i s ω) k)) ∂nnvolume

/-- The empirical measure of `N > 0` identical particles at `z` equals `Measure.dirac z`. -/
theorem empiricalMeasure_const {d N : ℕ} (hN : 0 < N) (z : EuclideanSpace ℝ (Fin d)) :
    empiricalMeasure (fun _ : Fin N ↦ z) = Measure.dirac z := by
  ext s hs
  rw [empiricalMeasure_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNe : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hNe (ENNReal.natCast_ne_top N), one_mul]

/-- At consensus `Y^j ≡ y₀` (`N > 0`), the inner empirical consensus point equals `y₀`. -/
theorem innerConsensus_empiricalMeasure_const {d N : ℕ} (hN : 0 < N)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (x y₀ : EuclideanSpace ℝ (Fin d)) :
    innerConsensus E β (empiricalMeasure fun _ : Fin N ↦ y₀) x = y₀ := by
  rw [innerConsensus_apply, empiricalMeasure_const hN]
  have h1 : ∫ y, cboWeight E (-β) x y ∂Measure.dirac y₀ = cboWeight E (-β) x y₀ := by
    rw [integral_dirac]
  have h2 : ∫ y, cboWeight E (-β) x y • y ∂Measure.dirac y₀ =
      cboWeight E (-β) x y₀ • y₀ := by
    rw [integral_dirac]
  rw [h1, h2, smul_smul, inv_mul_cancel₀ (cboWeight_pos E (-β) x y₀).ne', one_smul]

/-- At consensus `X^j ≡ x₀`, `Y^j ≡ y₀` (`N > 0`), the outer empirical consensus point equals
`x₀`. -/
theorem outerConsensus_empiricalMeasure_const {d N : ℕ} (hN : 0 < N)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin d)) :
    outerConsensus E α β
      (empiricalMeasure fun _ : Fin N ↦ x₀)
      (empiricalMeasure fun _ : Fin N ↦ y₀) = x₀ := by
  rw [outerConsensus_apply, empiricalMeasure_const hN, empiricalMeasure_const hN]
  have h1 : ∫ x, cboWeight E α x (innerConsensus E β (Measure.dirac y₀) x) ∂Measure.dirac x₀ =
      cboWeight E α x₀ (innerConsensus E β (Measure.dirac y₀) x₀) := by
    rw [integral_dirac]
  have h2 : ∫ x, cboWeight E α x (innerConsensus E β (Measure.dirac y₀) x) • x ∂Measure.dirac x₀ =
      cboWeight E α x₀ (innerConsensus E β (Measure.dirac y₀) x₀) • x₀ := by
    rw [integral_dirac]
  rw [h1, h2, smul_smul, inv_mul_cancel₀ (cboWeight_pos _ _ _ _).ne', one_smul]

/-- Non-vacuity witness for `IsParticleCBO`: for every `N > 0`, every dimension `d`, every
objective `E`, all parameters `lam₁, lam₂, sig₁, sig₂, α, β`, and any consensus state
`(x₀, y₀)`, the canonical glued Wiener space supports an independent `2Nd`-dimensional Brownian
motion and constant consensus trajectories satisfying `IsParticleCBO`. -/
theorem isParticleCBO_consensus_witness {d N : ℕ} (hN : 0 < N)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ lam₂ sig₁ sig₂ α β : ℝ)
    (x₀ y₀ : EuclideanSpace ℝ (Fin d)) :
    let Ω := (Fin N × (Fin d ⊕ Fin d)) → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin N × (Fin d ⊕ Fin d))
    let B := piGluedWienerProcess (Fin N × (Fin d ⊕ Fin d))
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
      Filtration.natural (fun u ω i ↦ B i u ω) (fun u ↦ (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable)
    IsParticleCBO ℱ P B E lam₁ lam₂ sig₁ sig₂ α β
      (fun _ _ _ ↦ x₀) (fun _ _ _ ↦ y₀) := by
  intro Ω P B ℱ
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin N × (Fin d ⊕ Fin d))
  have hcB : ∀ idx, ∀ᵐ ω ∂P, Continuous (fun t ↦ B idx t ω) := fun idx ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω idx)
  refine ⟨hB, hcB,
    fun _ _ ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const),
    fun _ _ ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const),
    fun _ _ ↦ .of_forall fun _ ↦ continuous_const,
    fun _ _ ↦ .of_forall fun _ ↦ continuous_const,
    fun i k _ ↦ ?_, fun i k _ ↦ ?_⟩
  · have hzero := (hB.coord_isFilteredPreBrownianReal (i, Sum.inl k)).localItoIntegral_zero_indist
      (hcB (i, Sum.inl k))
    filter_upwards [hzero] with ω hω t _
    have hc : outerConsensus E α β
        (empiricalMeasure fun _ : Fin N ↦ x₀)
        (empiricalMeasure fun _ : Fin N ↦ y₀) = x₀ :=
      outerConsensus_empiricalMeasure_const hN E α β x₀ y₀
    have hfun : (fun (s : ℝ≥0) (_ : Ω) ↦ sig₁ * (x₀ k -
        outerConsensus E α β
          (empiricalMeasure fun _ : Fin N ↦ x₀)
          (empiricalMeasure fun _ : Fin N ↦ y₀) k)) = 0 := by
      ext s ω'; simp [hc]
    rw [hfun]
    simp only [hω t, Pi.zero_apply, hc, sub_self, mul_zero, integral_zero, add_zero]
  · have hzero := (hB.coord_isFilteredPreBrownianReal (i, Sum.inr k)).localItoIntegral_zero_indist
      (hcB (i, Sum.inr k))
    filter_upwards [hzero] with ω hω t _
    have hc : innerConsensus E β (empiricalMeasure fun _ : Fin N ↦ y₀) x₀ = y₀ :=
      innerConsensus_empiricalMeasure_const hN E β x₀ y₀
    have hfun : (fun (s : ℝ≥0) (_ : Ω) ↦ sig₂ * (y₀ k -
        innerConsensus E β (empiricalMeasure fun _ : Fin N ↦ y₀) x₀ k)) = 0 := by
      ext s ω'; simp [hc]
    rw [hfun]
    simp only [hω t, Pi.zero_apply, hc, sub_self, mul_zero, integral_zero, add_zero]

end ParticleSystem

end Papers.arxiv_2407_17373

end
