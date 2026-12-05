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

public import Papers.arxiv_2403_19587.CorollaryOne
public import Papers.arxiv_2403_19587.CorollaryTwo
public import Papers.arxiv_2403_19587.ExamplesLogistic
public import Papers.arxiv_2403_19587.ExamplesToy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# End-to-End Convergence on the Section 4 Model Potentials

Instantiates `Corollary 1` (`tIPLAu`) and `Corollary 2` (`tIPLAc`) on the three potential families
from Sections 4–5 of Tim Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the Interacting
Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`):

1. `regularizedLogisticThinTailPot` (Sec 4.1 & 5.1, Erratum 1 repair),
2. `higherOrderToyPot` (Sec 4.2 & 5.2, Erratum 2 typo note),
3. `mixedTermToyPot` (Sec 4.3 & 5.3, coupled `A3-ii`).

## Main declarations

* `Papers.arxiv_2403_19587.tIplaParticleUnitInit`,
  `Papers.arxiv_2403_19587.tIplaParticleUnitInit_def`,
  `Papers.arxiv_2403_19587.hasUniformParticleInitialMoment_tIplaParticleUnitInit`.
* `Papers.arxiv_2403_19587.hasCoupledCoordDissipativity_one_mixedTermToyPot`.
* `Papers.arxiv_2403_19587.regularizedLogisticThinTailPot_tIPLAu_convergence`,
  `Papers.arxiv_2403_19587.higherOrderToyPot_tIPLAu_and_tIPLAc_convergence`,
  `Papers.arxiv_2403_19587.mixedTermToyPot_tIPLAc_convergence`,
  `Papers.arxiv_2403_19587.model_examples_end_to_end_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

section ModelExampleApplications

/-- Particle-normalized unit initialization `tIplaRescale N (tIplaUnitInit dθ dx N)`: each
unrescaled particle pair has Euclidean norm `√(dθ + dx)` independent of `N`, giving uniform-in-`N`
initial moments `M₀ = ((dθ : ℝ) + dx) ^ (2 * (ℓ + 1))`. -/
@[expose] def tIplaParticleUnitInit (dθ dx N : ℕ) : tState(dθ, dx, N) :=
  tIplaRescale N (tIplaUnitInit dθ dx N)

/-- Definitional formula for `tIplaParticleUnitInit`. -/
theorem tIplaParticleUnitInit_def (dθ dx N : ℕ) :
    tIplaParticleUnitInit dθ dx N = tIplaRescale N (tIplaUnitInit dθ dx N) := rfl

/-- Deterministic `tIplaParticleUnitInit dθ dx N` satisfies `HasUniformParticleInitialMoment` with
explicit `N`-independent bound `((dθ : ℝ) + dx) ^ (2 * (ℓ + 1))` whenever `0 < N`. -/
theorem hasUniformParticleInitialMoment_tIplaParticleUnitInit {dθ dx N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hN : 0 < N) (ℓ : ℝ) :
    HasUniformParticleInitialMoment ℓ (((dθ : ℝ) + dx) ^ (2 * (ℓ + 1))) P
      (fun _ ↦ tIplaParticleUnitInit dθ dx N) := by
  refine ⟨aestronglyMeasurable_const, by positivity, fun i ↦ ?_⟩
  have hnorm : ‖tIplaStatePair (tIplaUnrescale N (tIplaParticleUnitInit dθ dx N)) i‖ ^
      (4 * (ℓ + 1)) = ((dθ : ℝ) + dx) ^ (2 * (ℓ + 1)) := by
    rw [tIplaParticleUnitInit_def, tIplaUnrescale_tIplaRescale hN, tIplaStatePair_def,
      tIplaUnitInit_def]
    have hsq : ‖tIplaPair (tIplaStateTheta (tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ))
        (fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin dx ↦ (1 : ℝ))))
        (tIplaStateParticle (tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ))
        (fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin dx ↦ (1 : ℝ))) i)‖ ^ 2 =
        (dθ : ℝ) + dx := by
      rw [norm_sq_tIplaPair]; simp [EuclideanSpace.real_norm_sq_eq]
    have hpow := congrArg (fun t : ℝ ↦ t ^ (2 * (ℓ + 1))) hsq
    have h_lhs : (‖tIplaPair
        (tIplaStateTheta (tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ))
          (fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin dx ↦ (1 : ℝ))))
        (tIplaStateParticle (tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ))
          (fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin dx ↦ (1 : ℝ))) i)‖ ^ 2) ^
          (2 * (ℓ + 1)) =
        ‖tIplaPair
          (tIplaStateTheta (tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ))
            (fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin dx ↦ (1 : ℝ))))
          (tIplaStateParticle (tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ))
            (fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin dx ↦ (1 : ℝ))) i)‖ ^
          (4 * (ℓ + 1)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [h_lhs] at hpow
    exact hpow
  simp_rw [hnorm]
  exact ⟨integrable_const _, by simp [probReal_univ]⟩

/-- Coupled coordinate-wise dissipativity (`μ = 1, ρ = 1 / 6`) for `mixedTermToyPot`, matching its
`HasStrongConvexGrad 1` modulus (`Remark 7`). -/
theorem hasCoupledCoordDissipativity_one_mixedTermToyPot {d : ℕ} :
    HasCoupledCoordDissipativity 1 (1 / 6) (mixedTermToyPot (d := d)) := by
  refine ⟨one_pos, by norm_num, by norm_num, fun θ x i ↦ ?_⟩
  rw [gradient_mixedTermToyPot_zero, tIplaPairTheta_zero, tIplaPairX_zero, PiLp.zero_apply,
    zero_pow two_ne_zero, mul_zero, sub_zero, gradient_mixedTermToyPot]
  simp only [tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  constructor
  · nlinarith [sq_nonneg (3 * θ i + x i), sq_nonneg (‖θ‖ * θ i), sq_nonneg (‖x‖ * θ i),
      sq_nonneg (θ i)]
  · nlinarith [sq_nonneg (3 * x i + θ i), sq_nonneg (‖x‖ * x i), sq_nonneg (‖θ‖ * x i),
      sq_nonneg (x i)]

/-- **End-to-end Section 4.1 (`regularizedLogisticThinTailPot`) convergence**: for every `0 < α`,
`0 < σ`, `C₂ : ℝ`, `d, dy : ℕ`, `u`, `y`, and standard Brownian motion family `(Ω, P, B)`, `tIPLAu`
with `tIplaParticleUnitInit d d` satisfies `Corollary 1` asymptotic `W₂`/`L²` convergence. -/
theorem regularizedLogisticThinTailPot_tIPLAu_convergence {d dy : ℕ} {α : ℝ} (hα : 0 < α)
    (C₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : Fin dy → EuclideanSpace ℝ (Fin d)) (y : Fin dy → ℝ)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {B : ∀ N, ℝ → Ω N → tState(d, d, N)}
    (hB : ∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) :
    let μ : ℝ := 2 * α / (4 + α * σ ^ 2)
    let U := regularizedLogisticThinTailPot α C₂ σ u y
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        lam ∈ Ioo 0 ((N : ℝ) ^ (2 * (2 : ℝ) + 1) / (4 * μ)) ∧
        c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) ∧
        c_lam * ε ^ (2 : ℝ) ≤ lam ∧ lam ≤ C_lam * ε ^ (2 : ℝ) ∧
        (n : ℝ) ≤ C_n * ε ^ (-4 * ((2 : ℝ) + 1)) * Real.log (1 / ε) ∧
        TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent 2) N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (tIplaParticleUnitInit d d N)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaUIter μ lam
          (tIplaExponent 2) N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (tIplaParticleUnitInit d d N)) n)‖ ^ 2 ∂(P N)) ≤ ε := by
  intro μ U
  let L : ℝ := max (64 / σ ^ 4) (8 / σ ^ 2 + α + (1 / 4) * ∑ j : Fin dy, ‖u j‖ ^ 2)
  have hU_lip : HasPolyLipGrad L 2 U := hasPolyLipGrad_regularizedLogisticThinTailPot hα C₂ hσ u y
  have hU_sc : HasStrongConvexGrad μ U :=
    hasStrongConvexGrad_regularizedLogisticThinTailPot hα C₂ hσ u y
  let M₀ : ℝ := ((d : ℝ) + d) ^ (2 * ((2 : ℝ) + 1))
  have hprob (N : ℕ) : IsProbabilityMeasure (P N) := (hB N).isProbabilityMeasure
  let z₀ (N : ℕ) : Ω N → tState(d, d, N) := fun _ ↦ tIplaParticleUnitInit d d N
  have hz₀_fin (N : ℕ) : HasFiniteInitialMoment 2 (P N) (z₀ N) :=
    ⟨aestronglyMeasurable_const,
      integrable_const (‖tIplaParticleUnitInit d d N‖ ^ (4 * ((2 : ℝ) + 1)))⟩
  have hz₀_bd (N : ℕ) : ∫ ω, ‖z₀ N ω‖ ^ (4 * ((2 : ℝ) + 1)) ∂(P N) ≤ M₀ := by
    rcases eq_or_ne N 0 with rfl | hN
    · have hz0 : tIplaParticleUnitInit d d 0 =
          tIplaState (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) finZeroElim := by
        ext p; rcases p with i | ⟨i, j⟩
        · simp [tIplaParticleUnitInit_def, tIplaUnitInit_def]
        · exact i.elim0
      have hsq : ‖tIplaParticleUnitInit d d 0‖ ^ 2 = (d : ℝ) := by
        rw [hz0]; simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      have hpow : ‖tIplaParticleUnitInit d d 0‖ ^ (4 * ((2 : ℝ) + 1)) =
          (d : ℝ) ^ (2 * ((2 : ℝ) + 1)) := by
        have h := congrArg (fun t : ℝ ↦ t ^ (2 * ((2 : ℝ) + 1))) hsq
        have hl : (‖tIplaParticleUnitInit d d 0‖ ^ 2) ^ (2 * ((2 : ℝ) + 1)) =
            ‖tIplaParticleUnitInit d d 0‖ ^ (4 * ((2 : ℝ) + 1)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
        exact hl.symm.trans h
      simp only [z₀, integral_const, smul_eq_mul, probReal_univ, one_mul, hpow]
      dsimp [M₀]
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) d]
    · exact (hasUniformParticleInitialMoment_tIplaParticleUnitInit (P N)
        (Nat.pos_of_ne_zero hN) 2).integral_rpow_le (Nat.pos_of_ne_zero hN) (by norm_num)
  obtain ⟨c_N, C_N, c_lam, C_lam, C_n, h1, h2, h3, h4, h5, hε⟩ :=
    cor1_tIPLAu_asymptotic_complexity hU_lip hU_sc (by dsimp [M₀]; positivity) hz₀_fin hz₀_bd
      (fun _ ↦ measurable_const) hB (fun N ↦ indepFun_const_left (tIplaParticleUnitInit d d N) _)
  refine ⟨c_N, C_N, c_lam, C_lam, C_n, h1, h2, h3, h4, h5, fun ε hε_mem ↦ ?_⟩
  obtain ⟨N, hN, lam, n, hlam, hcN, hCN, hclam, hClam, hn, hw, hl2⟩ := hε ε hε_mem
  exact ⟨N, hN, lam, n, hlam, hcN, hCN, hclam, hClam, hn, hw, hl2⟩

/-- **End-to-end Section 4.2 (`higherOrderToyPot m`) convergence**: for every `1 ≤ m`, `dθ, dx : ℕ`,
and standard Brownian motion family `(Ω, P, B)`, `higherOrderToyPot m` achieves
`O(ε ^ (-4 (4m - 1)) log(1/ε))` complexity for `tIPLAu` (`Corollary 1`) and `O(ε ^ (-2) log(1/ε))`
complexity for `tIPLAc` (`Corollary 2`, `A3-i`). -/
theorem higherOrderToyPot_tIPLAu_and_tIPLAc_convergence {m dθ dx : ℕ} (hm : 1 ≤ m)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {B : ∀ N, ℝ → Ω N → tState(dθ, dx, N)}
    (hB : ∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) :
    let ℓ : ℝ := 4 * (m : ℝ) - 2
    let U := higherOrderToyPot (dθ := dθ) (dx := dx) m
    (∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        lam ∈ Ioo 0 ((N : ℝ) ^ (2 * ℓ + 1) / (4 * 2)) ∧
        c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) ∧
        c_lam * ε ^ (2 : ℝ) ≤ lam ∧ lam ≤ C_lam * ε ^ (2 : ℝ) ∧
        (n : ℝ) ≤ C_n * ε ^ (-4 * (ℓ + 1)) * Real.log (1 / ε) ∧
        TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaUIter 2 lam (tIplaExponent ℓ) N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (tIplaParticleUnitInit dθ dx N)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaUIter 2 lam
          (tIplaExponent ℓ) N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (tIplaParticleUnitInit dθ dx N)) n)‖ ^ 2 ∂(P N)) ≤ ε) ∧
    (∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        lam ∈ Ioo 0 (1 / (4 * 2)) ∧
        c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) ∧
        c_lam * ε ^ (2 : ℝ) ≤ lam ∧ lam ≤ C_lam * ε ^ (2 : ℝ) ∧
        (n : ℝ) ≤ C_n * ε ^ (-2 : ℝ) * Real.log (1 / ε) ∧
        TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter 2 lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (tIplaParticleUnitInit dθ dx N)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter 2 lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (tIplaParticleUnitInit dθ dx N)) n)‖ ^ 2 ∂(P N)) ≤ ε) := by
  intro ℓ U
  let L : ℝ := 3 * (m : ℝ) * (2 : ℝ) ^ (4 * m)
  have hU_lip : HasPolyLipGrad L ℓ U := hasPolyLipGrad_higherOrderToyPot hm
  have hU_sc := hasStrongConvexGrad_higherOrderToyPot (dθ := dθ) (dx := dx) m
  have hU_cd := hasCoordDissipativity_two_higherOrderToyPot (dθ := dθ) (dx := dx) m
  let M₀ : ℝ := ((dθ : ℝ) + dx) ^ (2 * (ℓ + 1))
  have hprob (N : ℕ) : IsProbabilityMeasure (P N) := (hB N).isProbabilityMeasure
  let z₀ (N : ℕ) : Ω N → tState(dθ, dx, N) := fun _ ↦ tIplaParticleUnitInit dθ dx N
  have hz₀ (N : ℕ) : HasUniformParticleInitialMoment ℓ M₀ (P N) (z₀ N) := by
    rcases eq_or_ne N 0 with rfl | hN
    · refine ⟨aestronglyMeasurable_const, by dsimp [M₀]; positivity, fun i ↦ Fin.elim0 i⟩
    · exact hasUniformParticleInitialMoment_tIplaParticleUnitInit (P N) (Nat.pos_of_ne_zero hN) ℓ
  have hz₀_fin (N : ℕ) : HasFiniteInitialMoment ℓ (P N) (z₀ N) :=
    ⟨aestronglyMeasurable_const,
      integrable_const (‖tIplaParticleUnitInit dθ dx N‖ ^ (4 * (ℓ + 1)))⟩
  have hz₀_bd (N : ℕ) : ∫ ω, ‖z₀ N ω‖ ^ (4 * (ℓ + 1)) ∂(P N) ≤ M₀ := by
    rcases eq_or_ne N 0 with rfl | hN
    · have hz0 : tIplaParticleUnitInit dθ dx 0 =
          tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ)) finZeroElim := by
        ext p; rcases p with i | ⟨i, j⟩
        · simp [tIplaParticleUnitInit_def, tIplaUnitInit_def]
        · exact i.elim0
      have hsq : ‖tIplaParticleUnitInit dθ dx 0‖ ^ 2 = (dθ : ℝ) := by
        rw [hz0]; simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      have hpow : ‖tIplaParticleUnitInit dθ dx 0‖ ^ (4 * (ℓ + 1)) = (dθ : ℝ) ^ (2 * (ℓ + 1)) := by
        have h := congrArg (fun t : ℝ ↦ t ^ (2 * (ℓ + 1))) hsq
        have hl : (‖tIplaParticleUnitInit dθ dx 0‖ ^ 2) ^ (2 * (ℓ + 1)) =
            ‖tIplaParticleUnitInit dθ dx 0‖ ^ (4 * (ℓ + 1)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
        exact hl.symm.trans h
      simp only [z₀, integral_const, smul_eq_mul, probReal_univ, one_mul, hpow]
      dsimp [M₀]
      exact Real.rpow_le_rpow (Nat.cast_nonneg dθ)
        (by linarith [Nat.cast_nonneg (α := ℝ) dx]) (by linarith [hU_lip.2.2.1])
    · exact (hz₀ N).integral_rpow_le (Nat.pos_of_ne_zero hN) (by linarith [hU_lip.2.2.1])
  constructor
  · obtain ⟨c_N, C_N, c_lam, C_lam, C_n, h1, h2, h3, h4, h5, hε⟩ :=
      cor1_tIPLAu_asymptotic_complexity hU_lip hU_sc (by dsimp [M₀]; positivity) hz₀_fin hz₀_bd
        (fun _ ↦ measurable_const) hB
        (fun N ↦ indepFun_const_left (tIplaParticleUnitInit dθ dx N) _)
    refine ⟨c_N, C_N, c_lam, C_lam, C_n, h1, h2, h3, h4, h5, fun ε hε_mem ↦ ?_⟩
    obtain ⟨N, hN, lam, n, hlam, hcN, hCN, hclam, hClam, hn, hw, hl2⟩ := hε ε hε_mem
    exact ⟨N, hN, lam, n, hlam, hcN, hCN, hclam, hClam, hn, hw, hl2⟩
  · obtain ⟨c_N, C_N, c_lam, C_lam, C_n, h1, h2, h3, h4, h5, hε⟩ :=
      cor2_tIPLAc_coordDissip_asymptotic_complexity hU_lip hU_sc hU_cd hz₀
        (fun _ ↦ measurable_const) hB
        (fun N ↦ indepFun_const_left (tIplaParticleUnitInit dθ dx N) _)
    refine ⟨c_N, C_N, c_lam, C_lam, C_n, h1, h2, h3, h4, h5, fun ε hε_mem ↦ ?_⟩
    obtain ⟨N, hN, lam, n, hlam, hcN, hCN, hclam, hClam, hn, hw, hl2⟩ := hε ε hε_mem
    exact ⟨N, hN, lam, n, hlam, hcN, hCN, hclam, hClam, hn, hw, hl2⟩

/-- **End-to-end Section 4.3 (`mixedTermToyPot`) convergence**: for every `d : ℕ` and standard
Brownian motion family `(Ω, P, B)`, `mixedTermToyPot` satisfies coupled coordinate dissipativity
(`HasCoupledCoordDissipativity 1 (1/6)`) and `tIPLAc` achieves `O(ε ^ (-2) log(1/ε))` `W₂` and `L²`
complexity (`Corollary 2`, `A3-ii`). -/
theorem mixedTermToyPot_tIPLAc_convergence {d : ℕ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {B : ∀ N, ℝ → Ω N → tState(d, d, N)}
    (hB : ∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) :
    let U := mixedTermToyPot (d := d)
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        lam ∈ Ioo 0 (1 / (8 * 1)) ∧
        c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) ∧
        c_lam * ε ^ (2 : ℝ) ≤ lam ∧ lam ≤ C_lam * ε ^ (2 : ℝ) ∧
        (n : ℝ) ≤ C_n * ε ^ (-2 : ℝ) * Real.log (1 / ε) ∧
        TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (tIplaParticleUnitInit d d N)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter 1 lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (tIplaParticleUnitInit d d N)) n)‖ ^ 2 ∂(P N)) ≤ ε := by
  intro U
  have hU_lip : HasPolyLipGrad 52 3 U := hasPolyLipGrad_mixedTermToyPot
  have hU_sc : HasStrongConvexGrad 1 U := hasStrongConvexGrad_mixedTermToyPot
  have hU_ccd : HasCoupledCoordDissipativity 1 (1 / 6) U :=
    hasCoupledCoordDissipativity_one_mixedTermToyPot
  let M₀ : ℝ := ((d : ℝ) + d) ^ (2 * ((3 : ℝ) + 1))
  have hprob (N : ℕ) : IsProbabilityMeasure (P N) := (hB N).isProbabilityMeasure
  let z₀ (N : ℕ) : Ω N → tState(d, d, N) := fun _ ↦ tIplaParticleUnitInit d d N
  have hz₀ (N : ℕ) : HasUniformParticleInitialMoment 3 M₀ (P N) (z₀ N) := by
    rcases eq_or_ne N 0 with rfl | hN
    · refine ⟨aestronglyMeasurable_const, by dsimp [M₀]; positivity, fun i ↦ Fin.elim0 i⟩
    · exact hasUniformParticleInitialMoment_tIplaParticleUnitInit (P N) (Nat.pos_of_ne_zero hN) 3
  obtain ⟨c_N, C_N, c_lam, C_lam, C_n, h1, h2, h3, h4, h5, hε⟩ :=
    cor2_tIPLAc_coupledCoordDissip_asymptotic_complexity hU_lip hU_sc hU_ccd hz₀
      (fun _ ↦ measurable_const) hB
      (fun N ↦ indepFun_const_left (tIplaParticleUnitInit d d N) _)
  refine ⟨c_N, C_N, c_lam, C_lam, C_n, h1, h2, h3, h4, h5, fun ε hε_mem ↦ ?_⟩
  obtain ⟨N, hN, lam, n, hlam, hcN, hCN, hclam, hClam, hn, hw, hl2⟩ := hε ε hε_mem
  exact ⟨N, hN, lam, n, hlam, hcN, hCN, hclam, hClam, hn, hw, hl2⟩

/-- Non-vacuous existence of an ambient probability space and standard Brownian motion family
jointly instantiating all three end-to-end model convergence theorems in non-trivial dimension
`d = 2, dy = 1, m = 1, α = 1, σ = 1`. -/
theorem model_examples_end_to_end_witness (u : Fin 1 → EuclideanSpace ℝ (Fin 2)) (y : Fin 1 → ℝ) :
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (P : ∀ N, Measure (Ω N))
      (B : ∀ N, ℝ → Ω N → tState(2, 2, N)),
      (∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        TauCeti.wassersteinEDist 2
          (Measure.dirac (marginalMaximizer (regularizedLogisticThinTailPot 1 0 1 u y)))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaUIter (2 / 5) lam (tIplaExponent 2) N
            (regularizedLogisticThinTailPot 1 0 1 u y)
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (tIplaParticleUnitInit 2 2 N)) n)) ≤ ENNReal.ofReal ε) ∧
      (∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        TauCeti.wassersteinEDist 2
          (Measure.dirac (marginalMaximizer (higherOrderToyPot (dθ := 2) (dx := 2) 1)))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter 2 lam N
            (higherOrderToyPot (dθ := 2) (dx := 2) 1)
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (tIplaParticleUnitInit 2 2 N)) n)) ≤ ENNReal.ofReal ε) ∧
      (∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        TauCeti.wassersteinEDist 2
          (Measure.dirac (marginalMaximizer (mixedTermToyPot (d := 2))))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam N
            (mixedTermToyPot (d := 2))
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (tIplaParticleUnitInit 2 2 N)) n)) ≤ ENNReal.ofReal ε) := by
  let Ω (N : ℕ) : Type := Classical.choose (exists_isStandardBrownianVec (2 + N * 2))
  have hS (N : ℕ) := Classical.choose_spec (exists_isStandardBrownianVec (2 + N * 2))
  let hΩ (N : ℕ) : MeasurableSpace (Ω N) := Classical.choose (hS N)
  let P (N : ℕ) : Measure (Ω N) := Classical.choose (Classical.choose_spec (hS N))
  let W (N : ℕ) := Classical.choose (Classical.choose_spec (Classical.choose_spec (hS N)))
  have hW (N : ℕ) : IsStandardBrownianVec (W N) (P N) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hS N)))
  let B (N : ℕ) : ℝ → Ω N → tState(2, 2, N) := tIplaFinToVecBM (W N)
  have hB (N : ℕ) : IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N) := by
    have heq : tIplaVecToFinBM (B N) = W N := funext fun t ↦ funext fun ω ↦
      tIplaVecToFinBM_tIplaFinToVecBM (W N) t ω
    exact heq ▸ hW N
  refine ⟨Ω, hΩ, P, B, hB, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hε⟩ :=
      regularizedLogisticThinTailPot_tIPLAu_convergence one_pos 0 one_pos u y hB
    intro ε hε_mem
    obtain ⟨N, hN, lam, n, _, _, _, _, _, _, hw, _⟩ := hε ε hε_mem
    rw [show (2 * (1 : ℝ) / (4 + 1 * 1 ^ 2) : ℝ) = 2 / 5 by norm_num] at hw
    exact ⟨N, hN, lam, n, hw⟩
  · obtain ⟨_, htoy_c⟩ := higherOrderToyPot_tIPLAu_and_tIPLAc_convergence (dθ := 2) (dx := 2)
      (m := 1) le_rfl hB
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hε⟩ := htoy_c
    intro ε hε_mem
    obtain ⟨N, hN, lam, n, _, _, _, _, _, _, hw, _⟩ := hε ε hε_mem
    exact ⟨N, hN, lam, n, hw⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hε⟩ := mixedTermToyPot_tIPLAc_convergence (d := 2) hB
    intro ε hε_mem
    obtain ⟨N, hN, lam, n, _, _, _, _, _, _, hw, _⟩ := hε ε hε_mem
    exact ⟨N, hN, lam, n, hw⟩

end ModelExampleApplications

end Papers.arxiv_2403_19587

end
end
