module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyue Elita Li, Feng Zhu, Jizhong Yang,
   "Stationary phase analysis of ambient noise cross-correlations: Focusing on non-ballistic
   arrivals", arXiv:2403.07167 (v1), https://arxiv.org/abs/2403.07167v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Finset.Prod

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-Correlation of Uncorrelated Random Plane-Wave Sources

This module formalizes Section 2.1 and the uncorrelated-source rows of Table 1 in
Yunyue Elita Li, Feng Zhu, and Jizhong Yang, *Stationary phase analysis of ambient noise
cross-correlations: Focusing on non-ballistic arrivals* (`arXiv:2403.07167v1`).

## Main Contents

- **Plane-wave noise field**: `planeWaveTravelTime`, `planeWaveMode`, `noiseFieldSum`, and
  `noiseFieldGridSum`, modeling superpositions of plane-wave noise sources excited at time `t`
  and wavefront angle `θ` recorded at receiver coordinate `x`.
- **Frequency-domain cross-correlation & phase**: `crossCorr` and `crossCorrPhase`, plus
  exact double- and quadruple-sum expansions (`crossCorr_noiseFieldSum`,
  `crossCorr_noiseFieldGridSum`, `crossCorr_noiseFieldGridSum_product`).
- **Scenario #1 (different uncorrelated sources) & finite-stack decay**: diagonal/off-diagonal
  decomposition (`crossCorr_noiseFieldSum_split_diag`), vanishing of off-diagonal expectation
  under zero-mean uncorrelated amplitudes (`ensembleAvg_crossCorr_noiseFieldSum`,
  `ensembleAvg_crossCorr_noiseFieldGridSum`), and the `1 / √N_{stk}` RMS decay of cross-talk
  artifacts across `N_{stk}` uncorrelated stacks (`ensembleRms_stackedAvg_le`,
  `crossTalk_stack_rms_bound`, `crossTalk_overlapping_stack_rms_bound`).
- **Scenario #2 (same source & stationary phase analysis)**: `sameSourcePhase`, exact derivative
  `hasDerivAt_sameSourcePhase`, characterization of stationary angles `θ = ±π / 2` on `[-π, π]`
  (`sameSourcePhase_stationary_iff_on_Icc`), and reduction of the same-source cross-correlation
  to the forward and backward ballistic arrivals (`stationarySameSourceCrossCorr`,
  `stationarySameSourceCrossCorr_pair`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_07167

open scoped BigOperators

/-! ### 1. Plane-Wave Travel Time and Superposition Field -/

/-- Travel time `x * sin θ / v` from the origin to receiver location `x` for a plane wave
propagating in a homogeneous medium of wave speed `v` with wavefront angle `θ` relative to the
receiver line. -/
def planeWaveTravelTime (v θ x : ℝ) : ℝ :=
  x * Real.sin θ / v

/-- Definitional equation for `planeWaveTravelTime`. -/
theorem planeWaveTravelTime_def :
    planeWaveTravelTime = fun (v θ x : ℝ) ↦ x * Real.sin θ / v := by
  rfl

/-- Application lemma for `planeWaveTravelTime`. -/
@[simp]
theorem planeWaveTravelTime_apply (v θ x : ℝ) :
    planeWaveTravelTime v θ x = x * Real.sin θ / v := by
  rfl

/-- Away from normal incidence (`sin θ ≠ 0`) and zero velocity (`v ≠ 0`), `planeWaveTravelTime`
equals `x / (v / sin θ)` as written in the source paper. -/
theorem planeWaveTravelTime_eq_div_apparentVelocity (v θ x : ℝ)
    (hv : v ≠ 0) (hs : Real.sin θ ≠ 0) :
    planeWaveTravelTime v θ x = x / (v / Real.sin θ) := by
  simp only [planeWaveTravelTime_apply]
  field_simp [hv, hs]

/-- Single frequency-domain plane-wave mode `A * exp (-i ω (t + x sin θ / v))` excited at time
`t` with angle `θ` and recorded at receiver coordinate `x`. -/
def planeWaveMode (A : ℂ) (v ω t θ x : ℝ) : ℂ :=
  A * Complex.exp (-Complex.I * (ω : ℂ) * ((t + planeWaveTravelTime v θ x : ℝ) : ℂ))

/-- Definitional equation for `planeWaveMode`. -/
theorem planeWaveMode_def :
    planeWaveMode = fun (A : ℂ) (v ω t θ x : ℝ) ↦
      A * Complex.exp (-Complex.I * (ω : ℂ) * ((t + planeWaveTravelTime v θ x : ℝ) : ℂ)) := by
  rfl

/-- Application lemma for `planeWaveMode`. -/
@[simp]
theorem planeWaveMode_apply (A : ℂ) (v ω t θ x : ℝ) :
    planeWaveMode A v ω t θ x =
      A * Complex.exp (-Complex.I * (ω : ℂ) * ((t + planeWaveTravelTime v θ x : ℝ) : ℂ)) := by
  rfl

/-- Superposition of finitely many plane-wave noise sources indexed by `s : Finset ι` at
receiver location `x` and angular frequency `ω`. -/
def noiseFieldSum {ι : Type*} (s : Finset ι) (A : ι → ℂ) (v ω : ℝ)
    (t θ : ι → ℝ) (x : ℝ) : ℂ :=
  ∑ i ∈ s, planeWaveMode (A i) v ω (t i) (θ i) x

/-- Definitional equation for `noiseFieldSum`. -/
theorem noiseFieldSum_def {ι : Type*} :
    @noiseFieldSum ι = fun (s : Finset ι) (A : ι → ℂ) (v ω : ℝ)
        (t θ : ι → ℝ) (x : ℝ) ↦
      ∑ i ∈ s, planeWaveMode (A i) v ω (t i) (θ i) x := by
  rfl

/-- Application lemma for `noiseFieldSum`. -/
@[simp]
theorem noiseFieldSum_apply {ι : Type*} (s : Finset ι) (A : ι → ℂ) (v ω : ℝ)
    (t θ : ι → ℝ) (x : ℝ) :
    noiseFieldSum s A v ω t θ x =
      ∑ i ∈ s, planeWaveMode (A i) v ω (t i) (θ i) x := by
  rfl

/-- Double-sum superposition `∑_{t ∈ T} ∑_{θ ∈ Θ} A(t, θ; ω) exp (-i ω (t + x sin θ / v))`
over finite sets of source excitation times `T` and wavefront angles `Θ`. -/
def noiseFieldGridSum (T Θ : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x : ℝ) : ℂ :=
  ∑ t ∈ T, ∑ θ ∈ Θ, planeWaveMode (A t θ) v ω t θ x

/-- Definitional equation for `noiseFieldGridSum`. -/
theorem noiseFieldGridSum_def :
    noiseFieldGridSum = fun (T Θ : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x : ℝ) ↦
      ∑ t ∈ T, ∑ θ ∈ Θ, planeWaveMode (A t θ) v ω t θ x := by
  rfl

/-- Application lemma for `noiseFieldGridSum`. -/
@[simp]
theorem noiseFieldGridSum_apply (T Θ : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x : ℝ) :
    noiseFieldGridSum T Θ A v ω x =
      ∑ t ∈ T, ∑ θ ∈ Θ, planeWaveMode (A t θ) v ω t θ x := by
  rfl

/-- Equivalence between the double sum over `(T, Θ)` and the product-index `noiseFieldSum`
over `T ×ˢ Θ`. -/
theorem noiseFieldGridSum_eq_noiseFieldSum (T Θ : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x : ℝ) :
    noiseFieldGridSum T Θ A v ω x =
      noiseFieldSum (T ×ˢ Θ) (fun p ↦ A p.1 p.2) v ω Prod.fst Prod.snd x := by
  simp only [noiseFieldGridSum_apply, noiseFieldSum_apply, Finset.sum_product]

/-- Equivalence with the apparent-velocity expression
`∑ t ∈ T, ∑ θ ∈ Θ, A t θ * exp (-i ω (t + x / (v / sin θ)))` when `v ≠ 0` and all angles in `Θ`
have `sin θ ≠ 0`. -/
theorem noiseFieldGridSum_eq_paper_form (T Θ : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x : ℝ)
    (hv : v ≠ 0) (hΘ : ∀ θ ∈ Θ, Real.sin θ ≠ 0) :
    noiseFieldGridSum T Θ A v ω x =
      ∑ t ∈ T, ∑ θ ∈ Θ,
        A t θ * Complex.exp (-Complex.I * (ω : ℂ) * ((t + x / (v / Real.sin θ) : ℝ) : ℂ)) := by
  rw [noiseFieldGridSum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun θ hθ ↦ ?_
  rw [planeWaveMode_apply, planeWaveTravelTime_eq_div_apparentVelocity v θ x hv (hΘ θ hθ)]

/-! ### 2. Frequency-Domain Cross-Correlation and Phase Function -/

/-- Frequency-domain cross-correlation `u₁^* u₂` of two complex wavefield recordings. -/
def crossCorr (u₁ u₂ : ℂ) : ℂ :=
  star u₁ * u₂

/-- Definitional equation for `crossCorr`. -/
theorem crossCorr_def :
    crossCorr = fun (u₁ u₂ : ℂ) ↦ star u₁ * u₂ := by
  rfl

/-- Application lemma for `crossCorr`. -/
@[simp]
theorem crossCorr_apply (u₁ u₂ : ℂ) :
    crossCorr u₁ u₂ = star u₁ * u₂ := by
  rfl

/-- Auto-correlation of a single complex recording equals its squared modulus. -/
theorem crossCorr_self (u : ℂ) :
    crossCorr u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [crossCorr_apply, mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Conjugate symmetry of `crossCorr`. -/
theorem star_crossCorr (u₁ u₂ : ℂ) :
    star (crossCorr u₁ u₂) = crossCorr u₂ u₁ := by
  simp [crossCorr_apply, mul_comm]

/-- Left linearity of `crossCorr` over finite sums. -/
theorem crossCorr_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℂ) (u₂ : ℂ) :
    crossCorr (∑ i ∈ s, f i) u₂ = ∑ i ∈ s, crossCorr (f i) u₂ := by
  simp [crossCorr_apply, Finset.sum_mul]

/-- Right linearity of `crossCorr` over finite sums. -/
theorem crossCorr_sum_right {ι : Type*} (u₁ : ℂ) (s : Finset ι) (g : ι → ℂ) :
    crossCorr u₁ (∑ j ∈ s, g j) = ∑ j ∈ s, crossCorr u₁ (g j) := by
  simp [crossCorr_apply, Finset.mul_sum]

/-- Cross-correlation travel-time phase
`ϕ_{cc} = t' - t + (x₂ sin θ' / v - x₁ sin θ / v)` between a wave `(t, θ)` recorded at `x₁`
and a wave `(t', θ')` recorded at `x₂`. -/
def crossCorrPhase (v x₁ x₂ t θ t' θ' : ℝ) : ℝ :=
  t' - t + (x₂ * Real.sin θ' / v - x₁ * Real.sin θ / v)

/-- Definitional equation for `crossCorrPhase`. -/
theorem crossCorrPhase_def :
    crossCorrPhase = fun (v x₁ x₂ t θ t' θ' : ℝ) ↦
      t' - t + (x₂ * Real.sin θ' / v - x₁ * Real.sin θ / v) := by
  rfl

/-- Application lemma for `crossCorrPhase`. -/
@[simp]
theorem crossCorrPhase_apply (v x₁ x₂ t θ t' θ' : ℝ) :
    crossCorrPhase v x₁ x₂ t θ t' θ' =
      t' - t + (x₂ * Real.sin θ' / v - x₁ * Real.sin θ / v) := by
  rfl

/-- `crossCorrPhase` equals the difference of total arrival times at `x₂` and `x₁`. -/
theorem crossCorrPhase_eq_sub_travelTime (v x₁ x₂ t θ t' θ' : ℝ) :
    crossCorrPhase v x₁ x₂ t θ t' θ' =
      (t' + planeWaveTravelTime v θ' x₂) - (t + planeWaveTravelTime v θ x₁) := by
  simp only [crossCorrPhase_apply, planeWaveTravelTime_apply]
  ring

/-- Away from normal incidence (`sin θ ≠ 0`, `sin θ' ≠ 0`) and `v ≠ 0`, `crossCorrPhase` matches
the apparent-velocity formula `t' - t + (x₂ / (v / sin θ') - x₁ / (v / sin θ))`. -/
theorem crossCorrPhase_eq_paper_form (v x₁ x₂ t θ t' θ' : ℝ)
    (hv : v ≠ 0) (hs : Real.sin θ ≠ 0) (hs' : Real.sin θ' ≠ 0) :
    crossCorrPhase v x₁ x₂ t θ t' θ' =
      t' - t + (x₂ / (v / Real.sin θ') - x₁ / (v / Real.sin θ)) := by
  rw [crossCorrPhase_eq_sub_travelTime,
    planeWaveTravelTime_eq_div_apparentVelocity v θ x₁ hv hs,
    planeWaveTravelTime_eq_div_apparentVelocity v θ' x₂ hv hs']
  ring

/-- Cross-correlation of two single-mode plane waves factors into `star A₁ * A₂` times the
oscillatory phase factor `exp (-i ω ϕ_{cc})`. -/
theorem crossCorr_planeWaveMode (A₁ A₂ : ℂ) (v ω t θ t' θ' x₁ x₂ : ℝ) :
    crossCorr (planeWaveMode A₁ v ω t θ x₁) (planeWaveMode A₂ v ω t' θ' x₂) =
      star A₁ * A₂ *
        Complex.exp (-Complex.I * (ω : ℂ) * (crossCorrPhase v x₁ x₂ t θ t' θ' : ℂ)) := by
  rw [crossCorr_apply, planeWaveMode_apply, planeWaveMode_apply,
    crossCorrPhase_eq_sub_travelTime, star_mul, Complex.star_def]
  have hexp :
      (starRingEnd ℂ) (Complex.exp (-Complex.I * (ω : ℂ) *
          ((t + planeWaveTravelTime v θ x₁ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (ω : ℂ) * ((t + planeWaveTravelTime v θ x₁ : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]
    ring_nf
  rw [hexp, ← Complex.star_def]
  calc
    Complex.exp (Complex.I * (ω : ℂ) * ((t + planeWaveTravelTime v θ x₁ : ℝ) : ℂ)) *
        star A₁ *
        (A₂ * Complex.exp (-Complex.I * (ω : ℂ) *
          ((t' + planeWaveTravelTime v θ' x₂ : ℝ) : ℂ)))
      = star A₁ * A₂ *
          (Complex.exp (Complex.I * (ω : ℂ) * ((t + planeWaveTravelTime v θ x₁ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (ω : ℂ) *
              ((t' + planeWaveTravelTime v θ' x₂ : ℝ) : ℂ))) := by
        ring
    _ = star A₁ * A₂ *
          Complex.exp
            (Complex.I * (ω : ℂ) * ((t + planeWaveTravelTime v θ x₁ : ℝ) : ℂ) +
              -Complex.I * (ω : ℂ) * ((t' + planeWaveTravelTime v θ' x₂ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
    _ = star A₁ * A₂ *
          Complex.exp
            (-Complex.I * (ω : ℂ) *
              (((t' + planeWaveTravelTime v θ' x₂) -
                (t + planeWaveTravelTime v θ x₁) : ℝ) : ℂ)) := by
        congr 2
        push_cast
        ring

/-- Exact double-sum expansion of the cross-correlation of two plane-wave noise fields. -/
theorem crossCorr_noiseFieldSum {ι : Type*} (s : Finset ι) (A : ι → ℂ) (v ω : ℝ)
    (t θ : ι → ℝ) (x₁ x₂ : ℝ) :
    crossCorr (noiseFieldSum s A v ω t θ x₁) (noiseFieldSum s A v ω t θ x₂) =
      ∑ i ∈ s, ∑ j ∈ s, star (A i) * A j *
        Complex.exp (-Complex.I * (ω : ℂ) *
          (crossCorrPhase v x₁ x₂ (t i) (θ i) (t j) (θ j) : ℂ)) := by
  rw [noiseFieldSum_apply, noiseFieldSum_apply, crossCorr_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [crossCorr_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact crossCorr_planeWaveMode (A i) (A j) v ω (t i) (θ i) (t j) (θ j) x₁ x₂

/-- Exact quadruple-sum expansion of `u₁^* u₂(ω)` over `T`, `Θ`, `T`, `Θ`. -/
theorem crossCorr_noiseFieldGridSum (T Θ : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x₁ x₂ : ℝ) :
    crossCorr (noiseFieldGridSum T Θ A v ω x₁) (noiseFieldGridSum T Θ A v ω x₂) =
      ∑ t ∈ T, ∑ θ ∈ Θ, ∑ t' ∈ T, ∑ θ' ∈ Θ, star (A t θ) * A t' θ' *
        Complex.exp (-Complex.I * (ω : ℂ) * (crossCorrPhase v x₁ x₂ t θ t' θ' : ℂ)) := by
  rw [noiseFieldGridSum_eq_noiseFieldSum, noiseFieldGridSum_eq_noiseFieldSum,
    crossCorr_noiseFieldSum]
  simp only [Finset.sum_product]

/-- Quadruple-sum expansion indexed over the product finset `(T ×ˢ Θ) ×ˢ (T ×ˢ Θ)`. -/
theorem crossCorr_noiseFieldGridSum_product (T Θ : Finset ℝ) (A : ℝ → ℝ → ℂ)
    (v ω x₁ x₂ : ℝ) :
    crossCorr (noiseFieldGridSum T Θ A v ω x₁) (noiseFieldGridSum T Θ A v ω x₂) =
      ∑ p ∈ (T ×ˢ Θ) ×ˢ (T ×ˢ Θ), star (A p.1.1 p.1.2) * A p.2.1 p.2.2 *
        Complex.exp (-Complex.I * (ω : ℂ) *
          (crossCorrPhase v x₁ x₂ p.1.1 p.1.2 p.2.1 p.2.2 : ℂ)) := by
  rw [crossCorr_noiseFieldGridSum]
  simp only [Finset.sum_product]

/-! ### 3. Scenario #1 (Different Sources) and Finite-Stack `1 / √N_{stk}` Decay -/

/-- Same-source cross-correlation phase `ϕ_{cc} = (x₂ - x₁) sin θ / v` when `t = t'` and
`θ = θ'`. -/
def sameSourcePhase (v x₁ x₂ θ : ℝ) : ℝ :=
  (x₂ - x₁) * Real.sin θ / v

/-- Definitional equation for `sameSourcePhase`. -/
theorem sameSourcePhase_def :
    sameSourcePhase = fun (v x₁ x₂ θ : ℝ) ↦ (x₂ - x₁) * Real.sin θ / v := by
  rfl

/-- Application lemma for `sameSourcePhase`. -/
@[simp]
theorem sameSourcePhase_apply (v x₁ x₂ θ : ℝ) :
    sameSourcePhase v x₁ x₂ θ = (x₂ - x₁) * Real.sin θ / v := by
  rfl

/-- On the diagonal (`t' = t` and `θ' = θ`), `crossCorrPhase` simplifies to
`sameSourcePhase`. -/
theorem crossCorrPhase_diag (v x₁ x₂ t θ : ℝ) :
    crossCorrPhase v x₁ x₂ t θ t θ = sameSourcePhase v x₁ x₂ θ := by
  simp only [crossCorrPhase_apply, sameSourcePhase_apply]
  ring

/-- Decomposition of `crossCorr_noiseFieldSum` into diagonal same-source terms (`i = j`) and
off-diagonal different-source cross-talk terms (`i ≠ j`). -/
theorem crossCorr_noiseFieldSum_split_diag {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ι → ℂ) (v ω : ℝ) (t θ : ι → ℝ) (x₁ x₂ : ℝ) :
    crossCorr (noiseFieldSum s A v ω t θ x₁) (noiseFieldSum s A v ω t θ x₂) =
      (∑ i ∈ s, ((‖A i‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (sameSourcePhase v x₁ x₂ (θ i) : ℂ))) +
      ∑ i ∈ s, ∑ j ∈ s with i ≠ j, star (A i) * A j *
        Complex.exp (-Complex.I * (ω : ℂ) *
          (crossCorrPhase v x₁ x₂ (t i) (θ i) (t j) (θ j) : ℂ)) := by
  rw [crossCorr_noiseFieldSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hsplit :
      ∑ j ∈ s, star (A i) * A j *
          Complex.exp (-Complex.I * (ω : ℂ) *
            (crossCorrPhase v x₁ x₂ (t i) (θ i) (t j) (θ j) : ℂ)) =
        (star (A i) * A i *
          Complex.exp (-Complex.I * (ω : ℂ) *
            (crossCorrPhase v x₁ x₂ (t i) (θ i) (t i) (θ i) : ℂ))) +
        ∑ j ∈ s with i ≠ j, star (A i) * A j *
          Complex.exp (-Complex.I * (ω : ℂ) *
            (crossCorrPhase v x₁ x₂ (t i) (θ i) (t j) (θ j) : ℂ)) := by
    have h := Finset.add_sum_erase s
      (fun j ↦ star (A i) * A j *
        Complex.exp (-Complex.I * (ω : ℂ) *
          (crossCorrPhase v x₁ x₂ (t i) (θ i) (t j) (θ j) : ℂ))) hi
    have herase : s.erase i = s.filter (fun j ↦ i ≠ j) := by
      ext j
      simp [Finset.mem_erase, Finset.mem_filter, and_comm, ne_comm]
    rw [herase] at h
    exact h.symm
  rw [hsplit, crossCorrPhase_diag]
  have hnorm : star (A i) * A i = ((‖A i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hnorm]

/-- Scenario #1: under ensemble averaging with weights `p : Ω → ℝ` over
a finite realization set `W : Finset Ω`, if distinct sources (`i ≠ j`) are uncorrelated
(`∑ k ∈ W, p k * star (A k i) * A k j = 0`), all off-diagonal terms vanish and only the
diagonal same-source expectation survives. -/
theorem ensembleAvg_crossCorr_noiseFieldSum {ι Ω : Type*}
    (s : Finset ι) (W : Finset Ω) (p : Ω → ℝ) (A : Ω → ι → ℂ)
    (v ω : ℝ) (t θ : ι → ℝ) (x₁ x₂ : ℝ)
    (h_uncorr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∑ k ∈ W, (p k : ℂ) * (star (A k i) * A k j) = 0) :
    ∑ k ∈ W, (p k : ℂ) *
        crossCorr (noiseFieldSum s (A k) v ω t θ x₁) (noiseFieldSum s (A k) v ω t θ x₂) =
      ∑ i ∈ s, ((∑ k ∈ W, p k * ‖A k i‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (sameSourcePhase v x₁ x₂ (θ i) : ℂ)) := by
  classical
  calc
    ∑ k ∈ W, (p k : ℂ) *
        crossCorr (noiseFieldSum s (A k) v ω t θ x₁) (noiseFieldSum s (A k) v ω t θ x₂)
      = ∑ k ∈ W, ∑ i ∈ s, ∑ j ∈ s,
          ((p k : ℂ) * (star (A k i) * A k j)) *
            Complex.exp (-Complex.I * (ω : ℂ) *
              (crossCorrPhase v x₁ x₂ (t i) (θ i) (t j) (θ j) : ℂ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [crossCorr_noiseFieldSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i ∈ s, ∑ j ∈ s,
          (∑ k ∈ W, (p k : ℂ) * (star (A k i) * A k j)) *
            Complex.exp (-Complex.I * (ω : ℂ) *
              (crossCorrPhase v x₁ x₂ (t i) (θ i) (t j) (θ j) : ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ i ∈ s,
          (∑ k ∈ W, (p k : ℂ) * (star (A k i) * A k i)) *
            Complex.exp (-Complex.I * (ω : ℂ) *
              (crossCorrPhase v x₁ x₂ (t i) (θ i) (t i) (θ i) : ℂ)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        refine Finset.sum_eq_single i (fun j hj hne ↦ ?_) (fun hni ↦ (hni hi).elim)
        rw [h_uncorr i hi j hj hne.symm, zero_mul]
    _ = ∑ i ∈ s, ((∑ k ∈ W, p k * ‖A k i‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (sameSourcePhase v x₁ x₂ (θ i) : ℂ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [crossCorrPhase_diag]
        congr 1
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm (star (A k i)), Complex.star_def, Complex.mul_conj']

/-- Grid-sum version of Scenario #1: when distinct `(t, θ) ≠ (t', θ')`
sources have uncorrelated amplitudes, the ensemble-averaged cross-correlation reduces to the
same-source diagonal sum. -/
theorem ensembleAvg_crossCorr_noiseFieldGridSum {Ω : Type*}
    (T Θ : Finset ℝ) (W : Finset Ω) (p : Ω → ℝ) (A : Ω → ℝ → ℝ → ℂ)
    (v ω x₁ x₂ : ℝ)
    (h_uncorr : ∀ t ∈ T, ∀ θ ∈ Θ, ∀ t' ∈ T, ∀ θ' ∈ Θ, (t, θ) ≠ (t', θ') →
      ∑ k ∈ W, (p k : ℂ) * (star (A k t θ) * A k t' θ') = 0) :
    ∑ k ∈ W, (p k : ℂ) *
        crossCorr (noiseFieldGridSum T Θ (A k) v ω x₁) (noiseFieldGridSum T Θ (A k) v ω x₂) =
      ∑ t ∈ T, ∑ θ ∈ Θ, ((∑ k ∈ W, p k * ‖A k t θ‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (sameSourcePhase v x₁ x₂ θ : ℂ)) := by
  have h := ensembleAvg_crossCorr_noiseFieldSum (T ×ˢ Θ) W p
    (fun k p₀ ↦ A k p₀.1 p₀.2) v ω Prod.fst Prod.snd x₁ x₂ (by
      intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_product.mp hp₁ with ⟨ht₁, hθ₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ht₂, hθ₂⟩
      exact h_uncorr p₁.1 ht₁ p₁.2 hθ₁ p₂.1 ht₂ p₂.2 hθ₂ hne)
  simpa only [noiseFieldGridSum_eq_noiseFieldSum, Finset.sum_product] using h

/-- Arithmetic stack average `(1 / N_{stk}) ∑_{m ∈ M} X m` over `N_{stk} = M.card` stacks. -/
def stackedAvg {κ Ω : Type*} (M : Finset κ) (X : κ → Ω → ℂ) (k : Ω) : ℂ :=
  ((M.card : ℝ) : ℂ)⁻¹ * ∑ m ∈ M, X m k

/-- Definitional equation for `stackedAvg`. -/
theorem stackedAvg_def {κ Ω : Type*} :
    @stackedAvg κ Ω = fun (M : Finset κ) (X : κ → Ω → ℂ) (k : Ω) ↦
      ((M.card : ℝ) : ℂ)⁻¹ * ∑ m ∈ M, X m k := by
  rfl

/-- Application lemma for `stackedAvg`. -/
@[simp]
theorem stackedAvg_apply {κ Ω : Type*} (M : Finset κ) (X : κ → Ω → ℂ) (k : Ω) :
    stackedAvg M X k = ((M.card : ℝ) : ℂ)⁻¹ * ∑ m ∈ M, X m k := by
  rfl

/-- Exact mean-square amplitude identity for the average of pairwise uncorrelated stacks:
off-diagonal cross-terms between distinct stacks `m ≠ m'` cancel, leaving
`(1 / N_{stk}²) ∑_m 𝔼|X_m|²`. -/
theorem ensembleMeanSq_stackedAvg_eq {κ Ω : Type*}
    (M : Finset κ) (W : Finset Ω) (p : Ω → ℝ) (X : κ → Ω → ℂ)
    (h_orth : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
      ∑ k ∈ W, (p k : ℂ) * (star (X m k) * X m' k) = 0) :
    ∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2 =
      ((M.card : ℝ) ^ 2)⁻¹ * ∑ m ∈ M, ∑ k ∈ W, p k * ‖X m k‖ ^ 2 := by
  have hdiag :
      (∑ m ∈ M, ∑ m' ∈ M, ∑ k ∈ W, (p k : ℂ) * (star (X m k) * X m' k)) =
        ∑ m ∈ M, ∑ k ∈ W, (p k : ℂ) * ((‖X m k‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_eq_single m (fun m' hm' hne ↦ h_orth m hm m' hm' hne.symm)
      (fun hnm ↦ (hnm hm).elim)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (star (X m k)), Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hcomplex :
      ((∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2 : ℝ) : ℂ) =
        ((((M.card : ℝ) ^ 2)⁻¹ * ∑ m ∈ M, ∑ k ∈ W, p k * ‖X m k‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ k ∈ W,
        ((p k * ‖stackedAvg M X k‖ ^ 2 : ℝ) : ℂ) =
          (((M.card : ℝ) : ℂ) ^ 2)⁻¹ *
            ∑ m ∈ M, ∑ m' ∈ M, (p k : ℂ) * (star (X m k) * X m' k) := by
      intro k _
      push_cast
      rw [← Complex.mul_conj', ← Complex.star_def, stackedAvg_apply, star_mul, star_sum,
        star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      calc
        ∑ m ∈ M, (p k : ℂ) * ((((M.card : ℝ) : ℂ)⁻¹ * ∑ m' ∈ M, X m' k) *
            (star (X m k) * ((M.card : ℝ) : ℂ)⁻¹))
          = ∑ m ∈ M, ∑ m' ∈ M,
              (((M.card : ℝ) : ℂ)⁻¹ * ((M.card : ℝ) : ℂ)⁻¹) *
                ((p k : ℂ) * (star (X m k) * X m' k)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m' _ ↦ by ring
        _ = ∑ m ∈ M, (((M.card : ℝ) : ℂ)⁻¹ * ((M.card : ℝ) : ℂ)⁻¹) *
              ∑ m' ∈ M, (p k : ℂ) * (star (X m k) * X m' k) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.mul_sum]
        _ = (((M.card : ℝ) : ℂ)⁻¹ * ((M.card : ℝ) : ℂ)⁻¹) *
              ∑ m ∈ M, ∑ m' ∈ M, (p k : ℂ) * (star (X m k) * X m' k) := by
            rw [← Finset.mul_sum]
        _ = (((M.card : ℝ) : ℂ) ^ 2)⁻¹ *
              ∑ m ∈ M, ∑ m' ∈ M, (p k : ℂ) * (star (X m k) * X m' k) := by
            rw [← inv_pow]
            ring
    calc
      ((∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2 : ℝ) : ℂ)
        = ∑ k ∈ W, ((p k * ‖stackedAvg M X k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = ∑ k ∈ W, (((M.card : ℝ) : ℂ) ^ 2)⁻¹ *
            ∑ m ∈ M, ∑ m' ∈ M, (p k : ℂ) * (star (X m k) * X m' k) :=
          Finset.sum_congr rfl hterm
      _ = (((M.card : ℝ) : ℂ) ^ 2)⁻¹ *
            ∑ k ∈ W, ∑ m ∈ M, ∑ m' ∈ M, (p k : ℂ) * (star (X m k) * X m' k) := by
          rw [← Finset.mul_sum]
      _ = (((M.card : ℝ) : ℂ) ^ 2)⁻¹ *
            ∑ m ∈ M, ∑ m' ∈ M, ∑ k ∈ W, (p k : ℂ) * (star (X m k) * X m' k) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
      _ = (((M.card : ℝ) : ℂ) ^ 2)⁻¹ *
            ∑ m ∈ M, ∑ k ∈ W, (p k : ℂ) * ((‖X m k‖ ^ 2 : ℝ) : ℂ) := by
          rw [hdiag]
      _ = ((((M.card : ℝ) ^ 2)⁻¹ * ∑ m ∈ M, ∑ k ∈ W, p k * ‖X m k‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          rfl
  exact Complex.ofReal_inj.mp hcomplex

/-- Mean-square cross-talk variance bound `𝔼[|X̄|²] ≤ σ² / N_{stk}` across `N_{stk} = M.card`
(`≥ 1`) uncorrelated stacks. -/
theorem ensembleMeanSq_stackedAvg_le {κ Ω : Type*}
    (M : Finset κ) (hM : M.Nonempty) (W : Finset Ω) (p : Ω → ℝ) (X : κ → Ω → ℂ) (σ : ℝ)
    (h_orth : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
      ∑ k ∈ W, (p k : ℂ) * (star (X m k) * X m' k) = 0)
    (h_var : ∀ m ∈ M, ∑ k ∈ W, p k * ‖X m k‖ ^ 2 ≤ σ ^ 2) :
    ∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2 ≤ σ ^ 2 / (M.card : ℝ) := by
  rw [ensembleMeanSq_stackedAvg_eq M W p X h_orth]
  have hsum : ∑ m ∈ M, ∑ k ∈ W, p k * ‖X m k‖ ^ 2 ≤ (M.card : ℝ) * σ ^ 2 := by
    calc
      ∑ m ∈ M, ∑ k ∈ W, p k * ‖X m k‖ ^ 2
        ≤ ∑ _m ∈ M, σ ^ 2 := Finset.sum_le_sum h_var
      _ = (M.card : ℝ) * σ ^ 2 := by simp
  have hcard_pos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr hM.card_pos
  have hnonneg : (0 : ℝ) ≤ ((M.card : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  calc
    ((M.card : ℝ) ^ 2)⁻¹ * ∑ m ∈ M, ∑ k ∈ W, p k * ‖X m k‖ ^ 2
      ≤ ((M.card : ℝ) ^ 2)⁻¹ * ((M.card : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hnonneg
    _ = σ ^ 2 / (M.card : ℝ) := by
        field_simp [hcard_pos.ne']

/-- Root-mean-square cross-talk amplitude bound `√(𝔼[|X̄|²]) ≤ σ / √N_{stk}` across
`N_{stk} = M.card ≥ 1` uncorrelated stacks. -/
theorem ensembleRms_stackedAvg_le {κ Ω : Type*}
    (M : Finset κ) (hM : M.Nonempty) (W : Finset Ω) (p : Ω → ℝ) (X : κ → Ω → ℂ) (σ : ℝ)
    (hσ : 0 ≤ σ)
    (h_orth : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
      ∑ k ∈ W, (p k : ℂ) * (star (X m k) * X m' k) = 0)
    (h_var : ∀ m ∈ M, ∑ k ∈ W, p k * ‖X m k‖ ^ 2 ≤ σ ^ 2) :
    Real.sqrt (∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2) ≤ σ / Real.sqrt (M.card : ℝ) := by
  calc
    Real.sqrt (∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2)
      ≤ Real.sqrt (σ ^ 2 / (M.card : ℝ)) :=
        Real.sqrt_le_sqrt (ensembleMeanSq_stackedAvg_le M hM W p X σ h_orth h_var)
    _ = Real.sqrt (σ ^ 2) / Real.sqrt (M.card : ℝ) :=
        Real.sqrt_div (sq_nonneg σ) (M.card : ℝ)
    _ = σ / Real.sqrt (M.card : ℝ) := by
        rw [Real.sqrt_sq hσ]

/-- Table 1 (`\label{tab:OriginXCF}`, rows 4–5) cross-talk scaling law: when `N_{ol}`
overlapping source pairs per window produce cross-talk with per-stack RMS bound
`N_{ol} * α * A_bar ^ 2` (where `α = 1` for overlapping primary sources and `α` is the
scattering coefficient for primary–scattered cross-talk), stacking `N_{stk} = M.card ≥ 1`
uncorrelated windows bounds the RMS cross-talk amplitude by
`N_{ol} * α * A_bar ^ 2 / √N_{stk}`. -/
theorem crossTalk_stack_rms_bound {κ Ω : Type*}
    (M : Finset κ) (hM : M.Nonempty) (W : Finset Ω) (p : Ω → ℝ) (X : κ → Ω → ℂ)
    (N_ol : ℕ) (α A_bar : ℝ) (hα : 0 ≤ α)
    (h_orth : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
      ∑ k ∈ W, (p k : ℂ) * (star (X m k) * X m' k) = 0)
    (h_var : ∀ m ∈ M,
      ∑ k ∈ W, p k * ‖X m k‖ ^ 2 ≤ ((N_ol : ℝ) * α * A_bar ^ 2) ^ 2) :
    Real.sqrt (∑ k ∈ W, p k * ‖stackedAvg M X k‖ ^ 2) ≤
      (N_ol : ℝ) * α * A_bar ^ 2 / Real.sqrt (M.card : ℝ) := by
  have hσ : 0 ≤ (N_ol : ℝ) * α * A_bar ^ 2 := by
    positivity
  exact ensembleRms_stackedAvg_le M hM W p X ((N_ol : ℝ) * α * A_bar ^ 2) hσ h_orth h_var

/-- Derivation of Table 1 rows 4–5 from a window sum of `N_{ol} = P.card` overlapping source
pairs `Y m q k`, each bounded in RMS by `α * A_bar ^ 2`: under nonnegative ensemble weights
`p k ≥ 0` and pairwise uncorrelated stacks, the stacked RMS amplitude is bounded by
`P.card * α * A_bar ^ 2 / √M.card`. -/
theorem crossTalk_overlapping_stack_rms_bound {κ ν Ω : Type*}
    (M : Finset κ) (hM : M.Nonempty) (P : Finset ν) (W : Finset Ω)
    (p : Ω → ℝ) (hp : ∀ k ∈ W, 0 ≤ p k) (Y : κ → ν → Ω → ℂ)
    (α A_bar : ℝ) (hα : 0 ≤ α)
    (h_orth : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' →
      ∑ k ∈ W, (p k : ℂ) * (star (∑ q ∈ P, Y m q k) * (∑ q ∈ P, Y m' q k)) = 0)
    (h_pair_var : ∀ m ∈ M, ∀ q ∈ P,
      ∑ k ∈ W, p k * ‖Y m q k‖ ^ 2 ≤ (α * A_bar ^ 2) ^ 2) :
    Real.sqrt (∑ k ∈ W, p k * ‖stackedAvg M (fun m k ↦ ∑ q ∈ P, Y m q k) k‖ ^ 2) ≤
      (P.card : ℝ) * α * A_bar ^ 2 / Real.sqrt (M.card : ℝ) := by
  refine crossTalk_stack_rms_bound M hM W p (fun m k ↦ ∑ q ∈ P, Y m q k)
    P.card α A_bar hα h_orth fun m hm ↦ ?_
  have hpoint : ∀ k ∈ W,
      ‖∑ q ∈ P, Y m q k‖ ^ 2 ≤ (P.card : ℝ) * ∑ q ∈ P, ‖Y m q k‖ ^ 2 := by
    intro k _
    have htri : ‖∑ q ∈ P, Y m q k‖ ≤ ∑ q ∈ P, ‖Y m q k‖ := norm_sum_le P (fun q ↦ Y m q k)
    have hsq1 : ‖∑ q ∈ P, Y m q k‖ ^ 2 ≤ (∑ q ∈ P, ‖Y m q k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs :
        (∑ q ∈ P, (1 : ℝ) * ‖Y m q k‖) ^ 2 ≤
          (∑ _q ∈ P, (1 : ℝ) ^ 2) * ∑ q ∈ P, ‖Y m q k‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq P (fun _ ↦ (1 : ℝ)) (fun q ↦ ‖Y m q k‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact hsq1.trans hcs
  calc
    ∑ k ∈ W, p k * ‖∑ q ∈ P, Y m q k‖ ^ 2
      ≤ ∑ k ∈ W, p k * ((P.card : ℝ) * ∑ q ∈ P, ‖Y m q k‖ ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hpoint k hk) (hp k hk)
    _ = (P.card : ℝ) * ∑ q ∈ P, ∑ k ∈ W, p k * ‖Y m q k‖ ^ 2 := by
        have hswap :
            (∑ k ∈ W, p k * ((P.card : ℝ) * ∑ q ∈ P, ‖Y m q k‖ ^ 2)) =
              ∑ k ∈ W, (P.card : ℝ) * ∑ q ∈ P, p k * ‖Y m q k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc
            p k * ((P.card : ℝ) * ∑ q ∈ P, ‖Y m q k‖ ^ 2)
              = (P.card : ℝ) * (p k * ∑ q ∈ P, ‖Y m q k‖ ^ 2) := by ring
            _ = (P.card : ℝ) * ∑ q ∈ P, p k * ‖Y m q k‖ ^ 2 := by rw [Finset.mul_sum]
        rw [hswap, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (P.card : ℝ) * ∑ _q ∈ P, (α * A_bar ^ 2) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq ↦ h_pair_var m hm q hq)
          (Nat.cast_nonneg _)
    _ = ((P.card : ℝ) * α * A_bar ^ 2) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### 4. Scenario #2: Same Source and Stationary Phase Analysis -/

/-- Exact derivative `∂ϕ_{cc} / ∂θ = (x₂ - x₁) cos θ / v` of the same-source phase function. -/
theorem hasDerivAt_sameSourcePhase (v x₁ x₂ θ : ℝ) :
    HasDerivAt (sameSourcePhase v x₁ x₂) ((x₂ - x₁) * Real.cos θ / v) θ := by
  have h1 : HasDerivAt (fun θ' ↦ (x₂ - x₁) * Real.sin θ' / v)
      (((x₂ - x₁) * Real.cos θ) / v) θ :=
    ((Real.hasDerivAt_sin θ).const_mul (x₂ - x₁)).div_const v
  simpa only [sameSourcePhase_def] using h1

/-- Derivative formula `deriv (sameSourcePhase v x₁ x₂) θ = (x₂ - x₁) * cos θ / v`. -/
theorem deriv_sameSourcePhase (v x₁ x₂ θ : ℝ) :
    deriv (sameSourcePhase v x₁ x₂) θ = (x₂ - x₁) * Real.cos θ / v :=
  (hasDerivAt_sameSourcePhase v x₁ x₂ θ).deriv

/-- For distinct receivers (`x₁ ≠ x₂`) in a medium with nonzero wave speed (`v ≠ 0`), the
same-source phase is stationary with respect to `θ` if and only if `cos θ = 0`. -/
theorem sameSourcePhase_deriv_eq_zero_iff (v x₁ x₂ θ : ℝ)
    (hv : v ≠ 0) (hx : x₁ ≠ x₂) :
    deriv (sameSourcePhase v x₁ x₂) θ = 0 ↔ Real.cos θ = 0 := by
  rw [deriv_sameSourcePhase]
  have hdiff : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  constructor
  · intro h
    have hmul : (x₂ - x₁) * Real.cos θ = 0 := (div_eq_zero_iff.mp h).resolve_right hv
    exact (mul_eq_zero.mp hmul).resolve_left hdiff
  · intro hcos
    simp [hcos]

/-- On the principal angle interval `[-π, π]`, `cos θ = 0` holds if and only if
`θ = π / 2` or `θ = -π / 2`. -/
theorem cos_eq_zero_iff_on_Icc_neg_pi_pi {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.cos θ = 0 ↔ θ = Real.pi / 2 ∨ θ = -(Real.pi / 2) := by
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : -Real.pi ≤ (2 * (k : ℝ) + 1) * Real.pi / 2 := hk ▸ hθ.1
    have hhi : (2 * (k : ℝ) + 1) * Real.pi / 2 ≤ Real.pi := hk ▸ hθ.2
    have hlo' : (-3 : ℤ) ≤ 2 * k := by
      have : (-3 : ℝ) ≤ 2 * (k : ℝ) := by nlinarith
      exact_mod_cast this
    have hhi' : 2 * k ≤ (1 : ℤ) := by
      have : 2 * (k : ℝ) ≤ (1 : ℝ) := by nlinarith
      exact_mod_cast this
    have hk_cases : k = 0 ∨ k = -1 := by omega
    rcases hk_cases with rfl | rfl
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num; ring⟩

/-- Stationary phase angle characterization: on `[-π, π]`, for `v ≠ 0` and
`x₁ ≠ x₂`, `∂ϕ_{cc} / ∂θ = 0` holds if and only if `θ = π / 2` or `θ = -π / 2`. -/
theorem sameSourcePhase_stationary_iff_on_Icc (v x₁ x₂ θ : ℝ)
    (hv : v ≠ 0) (hx : x₁ ≠ x₂) (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    deriv (sameSourcePhase v x₁ x₂) θ = 0 ↔ θ = Real.pi / 2 ∨ θ = -(Real.pi / 2) := by
  rw [sameSourcePhase_deriv_eq_zero_iff v x₁ x₂ θ hv hx,
    cos_eq_zero_iff_on_Icc_neg_pi_pi hθ]

/-- Forward stationary phase `\label{phi_cc_ss}` at `θ = π / 2`:
`ϕ_{cc}^{ss} = (x₂ - x₁) / v`. -/
theorem sameSourcePhase_pi_div_two (v x₁ x₂ : ℝ) :
    sameSourcePhase v x₁ x₂ (Real.pi / 2) = (x₂ - x₁) / v := by
  simp [sameSourcePhase_apply]

/-- Backward stationary phase `\label{phi_cc_ss}` at `θ = -π / 2`:
`ϕ_{cc}^{ss} = -(x₂ - x₁) / v = (x₁ - x₂) / v`. -/
theorem sameSourcePhase_neg_pi_div_two (v x₁ x₂ : ℝ) :
    sameSourcePhase v x₁ x₂ (-(Real.pi / 2)) = (x₁ - x₂) / v := by
  simp only [sameSourcePhase_apply, Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- Pairwise stationary same-source cross-correlation: summing over
the stationary pair `{π / 2, -π / 2}` yields the forward and backward ballistic arrivals. -/
theorem stationarySameSourceCrossCorr_pair (T : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x₁ x₂ : ℝ) :
    ∑ t ∈ T, ∑ θ ∈ ({Real.pi / 2, -(Real.pi / 2)} : Finset ℝ),
        ((‖A t θ‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (sameSourcePhase v x₁ x₂ θ : ℂ)) =
      (∑ t ∈ T, ((‖A t (Real.pi / 2)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (((x₂ - x₁) / v : ℝ) : ℂ))) +
      ∑ t ∈ T, ((‖A t (-(Real.pi / 2))‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (((x₁ - x₂) / v : ℝ) : ℂ)) := by
  have hne : Real.pi / 2 ≠ -(Real.pi / 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_pair hne, sameSourcePhase_pi_div_two, sameSourcePhase_neg_pi_div_two]

/-- Stationary same-source cross-correlation: when `Θ ⊆ [-π, π]`
contains `±π / 2` and `S` is the stationary-angle subset `{θ ∈ Θ | ∂ϕ_{cc}/∂θ = 0}`, the
restricted double sum over `T` and `S` equals the sum of the forward (`θ = π / 2`) and backward
(`θ = -π / 2`) ballistic arrivals. -/
theorem stationarySameSourceCrossCorr (T Θ S : Finset ℝ) (A : ℝ → ℝ → ℂ) (v ω x₁ x₂ : ℝ)
    (hv : v ≠ 0) (hx : x₁ ≠ x₂) (hΘ : ∀ θ ∈ Θ, θ ∈ Set.Icc (-Real.pi) Real.pi)
    (hpos : Real.pi / 2 ∈ Θ) (hneg : -(Real.pi / 2) ∈ Θ)
    (hS : ∀ θ, θ ∈ S ↔ θ ∈ Θ ∧ deriv (sameSourcePhase v x₁ x₂) θ = 0) :
    ∑ t ∈ T, ∑ θ ∈ S, ((‖A t θ‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (sameSourcePhase v x₁ x₂ θ : ℂ)) =
      (∑ t ∈ T, ((‖A t (Real.pi / 2)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (((x₂ - x₁) / v : ℝ) : ℂ))) +
      ∑ t ∈ T, ((‖A t (-(Real.pi / 2))‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (((x₁ - x₂) / v : ℝ) : ℂ)) := by
  have hSeq : S = {Real.pi / 2, -(Real.pi / 2)} := by
    ext θ
    rw [hS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hθ, hderiv⟩
      exact (sameSourcePhase_stationary_iff_on_Icc v x₁ x₂ θ hv hx (hΘ θ hθ)).mp hderiv
    · rintro (rfl | rfl)
      · exact ⟨hpos, (sameSourcePhase_stationary_iff_on_Icc v x₁ x₂ (Real.pi / 2) hv hx
          (hΘ _ hpos)).mpr (Or.inl rfl)⟩
      · exact ⟨hneg, (sameSourcePhase_stationary_iff_on_Icc v x₁ x₂ (-(Real.pi / 2)) hv hx
          (hΘ _ hneg)).mpr (Or.inr rfl)⟩
  rw [hSeq]
  exact stationarySameSourceCrossCorr_pair T A v ω x₁ x₂

end Papers.arxiv_2403_07167

end
