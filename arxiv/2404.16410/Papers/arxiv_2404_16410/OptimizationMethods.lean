module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samson Worku, Pratik Mullick, "Detecting
   self-organising patterns in crowd motion: Effect of optimisation algorithms",
   arXiv:2404.16410, https://arxiv.org/abs/2404.16410. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2404_16410.ObjectiveFunctions

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact

/-!
# Pattern-Matching Optimization, Nelder–Mead Stagnation, and Simulated Annealing

This module formalizes the three-parameter pattern-matching optimization problem over orientation,
wavelength, and phase `(γ, λ, ψ) ∈ ℝ × ℝ × ℝ`, global maximum attainment for both sinusoidal (`C`)
and discontinuous square-wave (`C'`) objectives, local constancy of `C'` off nodal lines causing
Nelder–Mead simplex stagnation, and the finite-state Metropolis–Hastings Simulated Annealing
transition kernel, detailed balance, Boltzmann stationarity, and zero-temperature convergence to
global maximizers, under standard Lean axioms.

## Main declarations

- `waveObjectiveSine`, `waveObjectiveSquare`: Uncurried objective functions `C(γ, λ, ψ)` and
  `C'(γ, λ, ψ)` on `ℝ × ℝ × ℝ`.
- `waveParamBox`, `isCompact_waveParamBox`, `nonempty_waveParamBox`: Compact parameter box
  `[0, π] × [λ_min, λ_max] × [0, 2π]`.
- `exists_isMaxOn_waveObjectiveSine`: Extreme value theorem existence of a global maximizer for
  `waveObjectiveSine` on `waveParamBox lamMin lamMax` whenever `0 < lamMin ≤ lamMax`.
- `finite_image_waveObjectiveSquare`, `exists_isMaxOn_waveObjectiveSquare`,
  `exists_globalMax_waveObjectiveSquare`: Finiteness of the range of `waveObjectiveSquare` and
  existence of global maximizers on arbitrary nonempty domains (including `ℝ × ℝ × ℝ`) without
  requiring continuity.
- `eventuallyEq_waveObjectiveSquare_of_ne_zero`: Local constancy of `waveObjectiveSquare` in an
  open neighborhood of any non-nodal parameter triple with `λ ≠ 0`.
- `Simplex3`, `nmCentroid`, `nmReflect`, `nmExpand`, `nmContractOut`, `nmContractIn`, `nmShrink`,
  `nelderMeadStep`: Three-dimensional Nelder–Mead simplex operations for maximization.
- `nelderMeadStep_mem_affineSpan`, `nelderMeadStep_constant_cell`,
  `iterate_nelderMeadStep_constant_cell`, `iterate_nelderMeadStep_ball_constant_cell`: Affine
  subspace invariance and piecewise-constant cell stagnation of Nelder–Mead simplex iterates.
- `nelderMeadSuboptimalCellWitness`: Concrete non-degenerate 3D simplex of `(γ, λ, ψ)` parameters
  on the Rennes Day 1 crowd `(rennesDay1Group1, rennesDay1Group2)` trapped inside an open
  non-nodal ball where `squareObjective` is identically `0` despite global maximum `2`.
- `saAcceptanceProb`, `saAcceptanceProb_pos`, `saAcceptanceProb_le_one`,
  `saAcceptanceProb_eq_one_iff`, `saAcceptanceProb_mono_temp`,
  `tendsto_saAcceptanceProb_zero_of_lt`: Metropolis acceptance probability and temperature
  monotonicity / zero-temperature freezing.
- `saKernel`, `saKernel_nonneg`, `sum_saKernel_eq_one`, `saKernel_detailedBalance`,
  `boltzmannProb`, `boltzmannProb_stationary`, `tendsto_boltzmannProb_zero_of_not_max`,
  `tendsto_boltzmannProb_maxSet_one`: Finite-state Simulated Annealing Markov kernel, detailed
  balance, stationary Boltzmann distribution, and zero-temperature concentration on global
  maximizers.
- `rennesSAEscapeWitness`: Concrete Simulated Annealing escape and Boltzmann concentration witness
  on `(rennesDay1Group1, rennesDay1Group2)` connecting the suboptimal Nelder–Mead cell to the
  bisector-normal global maximizer `(90°, 2, 0)`.

## Source correspondence

Formalizes the optimization formulation, Nelder–Mead simplex local-optimum trapping on
piecewise-constant square-wave landscapes, and Simulated Annealing global convergence from
Sections 2.2, 2.3, and 3 of
Samson Worku and Pratik Mullick, "Detecting self-organising patterns in crowd motion: Effect of
optimisation algorithms" (`arXiv:2404.16410`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_16410

open Real Filter
open scoped Topology

/-! ## Section 1: Parameter Domain and Global Optimum Existence -/

/-- Three-parameter sinusoidal pattern-matching objective `C(γ, λ, ψ)` on `ℝ × ℝ × ℝ`. -/
noncomputable def waveObjectiveSine {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (θ : ℝ × ℝ × ℝ) : ℝ :=
  sineObjective g₁ g₂ θ.1 θ.2.1 θ.2.2

/-- Definitional unfolding of `waveObjectiveSine`. -/
theorem waveObjectiveSine_def {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (θ : ℝ × ℝ × ℝ) :
    waveObjectiveSine g₁ g₂ θ = sineObjective g₁ g₂ θ.1 θ.2.1 θ.2.2 := rfl

/-- Pointwise evaluation formula for `waveObjectiveSine`. -/
@[simp, grind =]
theorem waveObjectiveSine_apply {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    waveObjectiveSine g₁ g₂ (γ, lam, ψ) = sineObjective g₁ g₂ γ lam ψ := rfl

/-- Three-parameter square-wave pattern-matching objective `C'(γ, λ, ψ)` on `ℝ × ℝ × ℝ`. -/
noncomputable def waveObjectiveSquare {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (θ : ℝ × ℝ × ℝ) : ℝ :=
  squareObjective g₁ g₂ θ.1 θ.2.1 θ.2.2

/-- Definitional unfolding of `waveObjectiveSquare`. -/
theorem waveObjectiveSquare_def {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (θ : ℝ × ℝ × ℝ) :
    waveObjectiveSquare g₁ g₂ θ = squareObjective g₁ g₂ θ.1 θ.2.1 θ.2.2 := rfl

/-- Pointwise evaluation formula for `waveObjectiveSquare`. -/
@[simp, grind =]
theorem waveObjectiveSquare_apply {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (γ lam ψ : ℝ) :
    waveObjectiveSquare g₁ g₂ (γ, lam, ψ) = squareObjective g₁ g₂ γ lam ψ := rfl

/-- Compact parameter box `[0, π] × [λ_min, λ_max] × [0, 2π]` for `(γ, λ, ψ)`. -/
noncomputable def waveParamBox (lamMin lamMax : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc 0 π ×ˢ Set.Icc lamMin lamMax ×ˢ Set.Icc 0 (2 * π)

/-- Definitional unfolding of `waveParamBox`. -/
theorem waveParamBox_def (lamMin lamMax : ℝ) :
    waveParamBox lamMin lamMax =
      Set.Icc 0 π ×ˢ Set.Icc lamMin lamMax ×ˢ Set.Icc 0 (2 * π) := rfl

/-- Membership characterization for `waveParamBox`. -/
@[simp, grind =]
theorem mem_waveParamBox {lamMin lamMax : ℝ} {θ : ℝ × ℝ × ℝ} :
    θ ∈ waveParamBox lamMin lamMax ↔
      θ.1 ∈ Set.Icc 0 π ∧ θ.2.1 ∈ Set.Icc lamMin lamMax ∧ θ.2.2 ∈ Set.Icc 0 (2 * π) := by
  rw [waveParamBox_def, Set.mem_prod, Set.mem_prod]

/-- The parameter box `waveParamBox lamMin lamMax` is compact in `ℝ × ℝ × ℝ`. -/
theorem isCompact_waveParamBox (lamMin lamMax : ℝ) :
    IsCompact (waveParamBox lamMin lamMax) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The parameter box `waveParamBox lamMin lamMax` is nonempty whenever `lamMin ≤ lamMax`. -/
theorem nonempty_waveParamBox {lamMin lamMax : ℝ} (hlam : lamMin ≤ lamMax) :
    (waveParamBox lamMin lamMax).Nonempty :=
  ⟨(0, lamMin, 0), mem_waveParamBox.mpr
    ⟨⟨le_rfl, pi_pos.le⟩, ⟨le_rfl, hlam⟩, ⟨le_rfl, by positivity⟩⟩⟩

/-- Existence of a global maximizer for `waveObjectiveSine` on `waveParamBox lamMin lamMax`
whenever `0 < lamMin ≤ lamMax`. -/
theorem exists_isMaxOn_waveObjectiveSine {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    {lamMin lamMax : ℝ} (hpos : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    ∃ θ ∈ waveParamBox lamMin lamMax,
      IsMaxOn (waveObjectiveSine g₁ g₂) (waveParamBox lamMin lamMax) θ := by
  have hsub : waveParamBox lamMin lamMax ⊆ {p : ℝ × ℝ × ℝ | p.2.1 ≠ 0} := by
    intro p hp
    have hlam : lamMin ≤ p.2.1 := (mem_waveParamBox.mp hp).2.1.1
    exact (lt_of_lt_of_le hpos hlam).ne'
  have hcont : ContinuousOn (waveObjectiveSine g₁ g₂) (waveParamBox lamMin lamMax) :=
    (continuousOn_sineObjective g₁ g₂).mono hsub
  exact (isCompact_waveParamBox lamMin lamMax).exists_isMaxOn
    (nonempty_waveParamBox hle) hcont

/-- For any two pedestrian groups and any parameter set `S ⊆ ℝ × ℝ × ℝ`, the image
`waveObjectiveSquare g₁ g₂ '' S` is finite because every `squareWave` value lies in `{-1, 0, 1}`. -/
theorem finite_image_waveObjectiveSquare {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (S : Set (ℝ × ℝ × ℝ)) :
    (waveObjectiveSquare g₁ g₂ '' S).Finite := by
  classical
  let signs : Finset ℝ := {-1, 0, 1}
  let F₁ : Finset (Fin N₁ → ℝ) := Fintype.piFinset fun _ ↦ signs
  let F₂ : Finset (Fin N₂ → ℝ) := Fintype.piFinset fun _ ↦ signs
  let vals : Finset ℝ := (F₁ ×ˢ F₂).image fun uv ↦
    (∑ i, uv.1 i) / (N₁ : ℝ) + (∑ j, -uv.2 j) / (N₂ : ℝ)
  refine vals.finite_toSet.subset ?_
  rintro _ ⟨θ, _, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(fun i ↦ squareWave θ.1 θ.2.1 θ.2.2 (g₁ i),
      fun j ↦ squareWave θ.1 θ.2.1 θ.2.2 (g₂ j)),
    Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
      Fintype.mem_piFinset.mpr fun j ↦ ?_⟩, ?_⟩
  · obtain h | h | h := squareWave_mem_trichotomy θ.1 θ.2.1 θ.2.2 (g₁ i) <;>
      simp only [signs, h, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · obtain h | h | h := squareWave_mem_trichotomy θ.1 θ.2.1 θ.2.2 (g₂ j) <;>
      simp only [signs, h, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · rw [waveObjectiveSquare_apply, squareObjective_apply]

/-- For any nonempty parameter set `S ⊆ ℝ × ℝ × ℝ`, `waveObjectiveSquare g₁ g₂` attains its
maximum on `S` without requiring continuity. -/
theorem exists_isMaxOn_waveObjectiveSquare {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (S : Set (ℝ × ℝ × ℝ)) (hS : S.Nonempty) :
    ∃ θ ∈ S, IsMaxOn (waveObjectiveSquare g₁ g₂) S θ := by
  classical
  have hfin : (waveObjectiveSquare g₁ g₂ '' S).Finite :=
    finite_image_waveObjectiveSquare g₁ g₂ S
  have himg : (waveObjectiveSquare g₁ g₂ '' S).Nonempty := hS.image _
  let F : Finset ℝ := hfin.toFinset
  have hFne : F.Nonempty := hfin.toFinset_nonempty.mpr himg
  obtain ⟨θ, hθS, hθeq⟩ : ∃ θ ∈ S, waveObjectiveSquare g₁ g₂ θ = F.max' hFne := by
    have hm : F.max' hFne ∈ waveObjectiveSquare g₁ g₂ '' S :=
      hfin.mem_toFinset.mp (Finset.max'_mem F hFne)
    simpa using hm
  refine ⟨θ, hθS, fun θ' hθ'S ↦ ?_⟩
  rw [hθeq]
  exact Finset.le_max' F _ (hfin.mem_toFinset.mpr ⟨θ', hθ'S, rfl⟩)

/-- `waveObjectiveSquare g₁ g₂` attains a global maximum over all of `ℝ × ℝ × ℝ`. -/
theorem exists_globalMax_waveObjectiveSquare {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : ℝ × ℝ × ℝ, ∀ θ' : ℝ × ℝ × ℝ,
      waveObjectiveSquare g₁ g₂ θ' ≤ waveObjectiveSquare g₁ g₂ θ := by
  obtain ⟨θ, -, hmax⟩ := exists_isMaxOn_waveObjectiveSquare g₁ g₂ Set.univ Set.univ_nonempty
  exact ⟨θ, fun θ' ↦ hmax (Set.mem_univ θ')⟩

/-! ## Section 2: Local Constancy Off Nodal Lines and Nelder–Mead Stagnation -/

private theorem continuousAt_sinusoidWave_triple (p : EuclideanSpace ℝ (Fin 2))
    {γ lam ψ : ℝ} (hlam : lam ≠ 0) :
    ContinuousAt (fun θ : ℝ × ℝ × ℝ ↦ sinusoidWave θ.1 θ.2.1 θ.2.2 p) (γ, lam, ψ) := by
  have hcont : ContinuousAt
      (fun θ : ℝ × ℝ × ℝ ↦ sin (2 * π * (p 0 * sin θ.1 - p 1 * cos θ.1) / θ.2.1 + θ.2.2))
      (γ, lam, ψ) := by
    refine continuous_sin.continuousAt.comp ?_
    have hnum : ContinuousAt (fun θ : ℝ × ℝ × ℝ ↦ 2 * π * (p 0 * sin θ.1 - p 1 * cos θ.1))
        (γ, lam, ψ) :=
      (continuous_const.mul ((continuous_const.mul (continuous_sin.comp continuous_fst)).sub
        (continuous_const.mul (continuous_cos.comp continuous_fst)))).continuousAt
    have hden : ContinuousAt (fun θ : ℝ × ℝ × ℝ ↦ θ.2.1) (γ, lam, ψ) :=
      (continuous_fst.comp continuous_snd).continuousAt
    exact (hnum.div hden hlam).add (continuous_snd.comp continuous_snd).continuousAt
  refine hcont.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp only [sinusoidWave_apply, rotatedStripeCoord_apply]

private theorem eventuallyEq_squareWave_of_ne_zero (p : EuclideanSpace ℝ (Fin 2))
    {γ lam ψ : ℝ} (hlam : lam ≠ 0) (hne : sinusoidWave γ lam ψ p ≠ 0) :
    ∀ᶠ θ : ℝ × ℝ × ℝ in 𝓝 (γ, lam, ψ),
      squareWave θ.1 θ.2.1 θ.2.2 p = squareWave γ lam ψ p := by
  have hcont : ContinuousAt (fun θ : ℝ × ℝ × ℝ ↦ sinusoidWave θ.1 θ.2.1 θ.2.2 p) (γ, lam, ψ) :=
    continuousAt_sinusoidWave_triple p hlam
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ θ : ℝ × ℝ × ℝ in 𝓝 (γ, lam, ψ), sinusoidWave θ.1 θ.2.1 θ.2.2 p < 0 :=
      hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)
    refine hev.mono fun θ hθ ↦ ?_
    rw [(squareWave_eq_neg_one_iff _ _ _ _).mpr hθ,
      (squareWave_eq_neg_one_iff _ _ _ _).mpr hneg]
  · have hev : ∀ᶠ θ : ℝ × ℝ × ℝ in 𝓝 (γ, lam, ψ), 0 < sinusoidWave θ.1 θ.2.1 θ.2.2 p :=
      hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
    refine hev.mono fun θ hθ ↦ ?_
    rw [(squareWave_eq_one_iff _ _ _ _).mpr hθ, (squareWave_eq_one_iff _ _ _ _).mpr hpos]

/-- Away from the nodal lines of all pedestrians (when `λ ≠ 0`), `waveObjectiveSquare` is locally
constant in an open neighborhood of `(γ, λ, ψ)`. -/
theorem eventuallyEq_waveObjectiveSquare_of_ne_zero {N₁ N₂ : ℕ}
    (g₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (g₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    {γ lam ψ : ℝ} (hlam : lam ≠ 0)
    (h₁ : ∀ i, sinusoidWave γ lam ψ (g₁ i) ≠ 0)
    (h₂ : ∀ j, sinusoidWave γ lam ψ (g₂ j) ≠ 0) :
    waveObjectiveSquare g₁ g₂ =ᶠ[𝓝 (γ, lam, ψ)]
      fun _ ↦ waveObjectiveSquare g₁ g₂ (γ, lam, ψ) := by
  have hev₁ : ∀ᶠ θ : ℝ × ℝ × ℝ in 𝓝 (γ, lam, ψ),
      ∀ i, squareWave θ.1 θ.2.1 θ.2.2 (g₁ i) = squareWave γ lam ψ (g₁ i) :=
    Filter.eventually_all.mpr fun i ↦ eventuallyEq_squareWave_of_ne_zero (g₁ i) hlam (h₁ i)
  have hev₂ : ∀ᶠ θ : ℝ × ℝ × ℝ in 𝓝 (γ, lam, ψ),
      ∀ j, squareWave θ.1 θ.2.1 θ.2.2 (g₂ j) = squareWave γ lam ψ (g₂ j) :=
    Filter.eventually_all.mpr fun j ↦ eventuallyEq_squareWave_of_ne_zero (g₂ j) hlam (h₂ j)
  refine (hev₁.and hev₂).mono fun θ ⟨hθ₁, hθ₂⟩ ↦ ?_
  rw [waveObjectiveSquare_apply, waveObjectiveSquare_apply,
    squareObjective_apply, squareObjective_apply]
  simp_rw [hθ₁, hθ₂]

/-- Three-dimensional parameter simplex with four vertices in `EuclideanSpace ℝ (Fin 3)`
representing parameter triples `!(γ, λ, ψ)`. -/
@[ext]
structure Simplex3 where
  /-- Best vertex of the simplex. -/
  v₀ : EuclideanSpace ℝ (Fin 3)
  /-- Second-best vertex of the simplex. -/
  v₁ : EuclideanSpace ℝ (Fin 3)
  /-- Second-worst vertex of the simplex. -/
  v₂ : EuclideanSpace ℝ (Fin 3)
  /-- Worst vertex of the simplex. -/
  v₃ : EuclideanSpace ℝ (Fin 3)

instance : Inhabited Simplex3 where
  default := ⟨0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]⟩

/-- Centroid `(v₀ + v₁ + v₂) / 3` of the three non-worst vertices of a 3D simplex. -/
noncomputable def nmCentroid (s : Simplex3) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • (s.v₀ + s.v₁ + s.v₂)

/-- Definitional unfolding of `nmCentroid`. -/
theorem nmCentroid_def (s : Simplex3) :
    nmCentroid s = (1 / 3 : ℝ) • (s.v₀ + s.v₁ + s.v₂) := rfl

/-- Evaluation formula for `nmCentroid`. -/
@[simp, grind =]
theorem nmCentroid_apply (s : Simplex3) :
    nmCentroid s = (1 / 3 : ℝ) • (s.v₀ + s.v₁ + s.v₂) := rfl

/-- Nelder–Mead reflection vertex `c + α (c - v₃)` across the face centroid `c`. -/
noncomputable def nmReflect (α : ℝ) (s : Simplex3) : EuclideanSpace ℝ (Fin 3) :=
  nmCentroid s + α • (nmCentroid s - s.v₃)

/-- Definitional unfolding of `nmReflect`. -/
theorem nmReflect_def (α : ℝ) (s : Simplex3) :
    nmReflect α s = nmCentroid s + α • (nmCentroid s - s.v₃) := rfl

/-- Evaluation formula for `nmReflect`. -/
@[simp, grind =]
theorem nmReflect_apply (α : ℝ) (s : Simplex3) :
    nmReflect α s = nmCentroid s + α • (nmCentroid s - s.v₃) := rfl

/-- Nelder–Mead expansion vertex `c + γNM (x_r - c)`. -/
noncomputable def nmExpand (α γNM : ℝ) (s : Simplex3) : EuclideanSpace ℝ (Fin 3) :=
  nmCentroid s + γNM • (nmReflect α s - nmCentroid s)

/-- Definitional unfolding of `nmExpand`. -/
theorem nmExpand_def (α γNM : ℝ) (s : Simplex3) :
    nmExpand α γNM s = nmCentroid s + γNM • (nmReflect α s - nmCentroid s) := rfl

/-- Evaluation formula for `nmExpand`. -/
@[simp, grind =]
theorem nmExpand_apply (α γNM : ℝ) (s : Simplex3) :
    nmExpand α γNM s = nmCentroid s + γNM • (nmReflect α s - nmCentroid s) := rfl

/-- Nelder–Mead outside contraction vertex `c + ρ (x_r - c)`. -/
noncomputable def nmContractOut (α ρ : ℝ) (s : Simplex3) : EuclideanSpace ℝ (Fin 3) :=
  nmCentroid s + ρ • (nmReflect α s - nmCentroid s)

/-- Definitional unfolding of `nmContractOut`. -/
theorem nmContractOut_def (α ρ : ℝ) (s : Simplex3) :
    nmContractOut α ρ s = nmCentroid s + ρ • (nmReflect α s - nmCentroid s) := rfl

/-- Evaluation formula for `nmContractOut`. -/
@[simp, grind =]
theorem nmContractOut_apply (α ρ : ℝ) (s : Simplex3) :
    nmContractOut α ρ s = nmCentroid s + ρ • (nmReflect α s - nmCentroid s) := rfl

/-- Nelder–Mead inside contraction vertex `c + ρ (v₃ - c)`. -/
noncomputable def nmContractIn (ρ : ℝ) (s : Simplex3) : EuclideanSpace ℝ (Fin 3) :=
  nmCentroid s + ρ • (s.v₃ - nmCentroid s)

/-- Definitional unfolding of `nmContractIn`. -/
theorem nmContractIn_def (ρ : ℝ) (s : Simplex3) :
    nmContractIn ρ s = nmCentroid s + ρ • (s.v₃ - nmCentroid s) := rfl

/-- Evaluation formula for `nmContractIn`. -/
@[simp, grind =]
theorem nmContractIn_apply (ρ : ℝ) (s : Simplex3) :
    nmContractIn ρ s = nmCentroid s + ρ • (s.v₃ - nmCentroid s) := rfl

/-- Nelder–Mead simplex shrink toward the best vertex `v₀` with contraction factor `σ`. -/
noncomputable def nmShrink (σ : ℝ) (s : Simplex3) : Simplex3 where
  v₀ := s.v₀
  v₁ := s.v₀ + σ • (s.v₁ - s.v₀)
  v₂ := s.v₀ + σ • (s.v₂ - s.v₀)
  v₃ := s.v₀ + σ • (s.v₃ - s.v₀)

/-- Definitional unfolding of `nmShrink`. -/
theorem nmShrink_def (σ : ℝ) (s : Simplex3) :
    nmShrink σ s = ⟨s.v₀, s.v₀ + σ • (s.v₁ - s.v₀),
      s.v₀ + σ • (s.v₂ - s.v₀), s.v₀ + σ • (s.v₃ - s.v₀)⟩ := rfl

@[simp, grind =]
theorem nmShrink_v₀ (σ : ℝ) (s : Simplex3) : (nmShrink σ s).v₀ = s.v₀ := rfl

@[simp, grind =]
theorem nmShrink_v₁ (σ : ℝ) (s : Simplex3) :
    (nmShrink σ s).v₁ = s.v₀ + σ • (s.v₁ - s.v₀) := rfl

@[simp, grind =]
theorem nmShrink_v₂ (σ : ℝ) (s : Simplex3) :
    (nmShrink σ s).v₂ = s.v₀ + σ • (s.v₂ - s.v₀) := rfl

@[simp, grind =]
theorem nmShrink_v₃ (σ : ℝ) (s : Simplex3) :
    (nmShrink σ s).v₃ = s.v₀ + σ • (s.v₃ - s.v₀) := rfl

/-- Sort the four vertices of a `Simplex3` in non-increasing order of objective value `J`,
preserving vertex order on ties. -/
noncomputable def nmSortSimplex (J : EuclideanSpace ℝ (Fin 3) → ℝ) (s : Simplex3) : Simplex3 :=
  let sort2 (a b : EuclideanSpace ℝ (Fin 3)) := if J b ≤ J a then (a, b) else (b, a)
  let insert3 (x a b : EuclideanSpace ℝ (Fin 3)) :=
    if J a ≤ J x then (x, a, b) else let p := sort2 x b; (a, p.1, p.2)
  let p₂₃ := sort2 s.v₂ s.v₃
  let t := insert3 s.v₁ p₂₃.1 p₂₃.2
  if J t.1 ≤ J s.v₀ then ⟨s.v₀, t.1, t.2.1, t.2.2⟩
  else
    let u := insert3 s.v₀ t.2.1 t.2.2
    ⟨t.1, u.1, u.2.1, u.2.2⟩

/-- Definitional unfolding of `nmSortSimplex`. -/
theorem nmSortSimplex_def (J : EuclideanSpace ℝ (Fin 3) → ℝ) (s : Simplex3) :
    nmSortSimplex J s =
      let sort2 (a b : EuclideanSpace ℝ (Fin 3)) := if J b ≤ J a then (a, b) else (b, a)
      let insert3 (x a b : EuclideanSpace ℝ (Fin 3)) :=
        if J a ≤ J x then (x, a, b) else let p := sort2 x b; (a, p.1, p.2)
      let p₂₃ := sort2 s.v₂ s.v₃
      let t := insert3 s.v₁ p₂₃.1 p₂₃.2
      if J t.1 ≤ J s.v₀ then ⟨s.v₀, t.1, t.2.1, t.2.2⟩
      else
        let u := insert3 s.v₀ t.2.1 t.2.2
        ⟨t.1, u.1, u.2.1, u.2.2⟩ := rfl

/-- `nmSortSimplex` orders all four simplex vertices in non-increasing order of objective value:
`J s'.v₃ ≤ J s'.v₂ ≤ J s'.v₁ ≤ J s'.v₀`. -/
theorem nmSortSimplex_sorted (J : EuclideanSpace ℝ (Fin 3) → ℝ) (s : Simplex3) :
    let s' := nmSortSimplex J s
    J s'.v₃ ≤ J s'.v₂ ∧ J s'.v₂ ≤ J s'.v₁ ∧ J s'.v₁ ≤ J s'.v₀ := by
  dsimp only [nmSortSimplex]
  split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- `nmSortSimplex` preserves the set of four simplex vertices. -/
theorem nmSortSimplex_vertices_eq (J : EuclideanSpace ℝ (Fin 3) → ℝ) (s : Simplex3) :
    ({(nmSortSimplex J s).v₀, (nmSortSimplex J s).v₁,
      (nmSortSimplex J s).v₂, (nmSortSimplex J s).v₃} : Set (EuclideanSpace ℝ (Fin 3))) =
      {s.v₀, s.v₁, s.v₂, s.v₃} := by
  dsimp only [nmSortSimplex]
  split_ifs <;> ext x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

private theorem nmSortSimplex_mem (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (h0 : v₀ ∈ U) (h1 : v₁ ∈ U) (h2 : v₂ ∈ U) (h3 : v₃ ∈ U) :
    (nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩).v₀ ∈ U ∧
      (nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩).v₁ ∈ U ∧
      (nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩).v₂ ∈ U ∧
      (nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩).v₃ ∈ U := by
  have hsub : ({(nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩).v₀, (nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩).v₁,
      (nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩).v₂, (nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩).v₃} :
      Set (EuclideanSpace ℝ (Fin 3))) ⊆ U := by
    rw [nmSortSimplex_vertices_eq]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨hsub (by simp), hsub (by simp), hsub (by simp), hsub (by simp)⟩

private theorem nmSortSimplex_eq_self_of_const (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : Simplex3) (c : ℝ)
    (h0 : J s.v₀ = c) (h1 : J s.v₁ = c) (h2 : J s.v₂ = c) (h3 : J s.v₃ = c) :
    nmSortSimplex J s = s := by
  rw [nmSortSimplex_def]
  dsimp only
  have h32 : J s.v₃ ≤ J s.v₂ := by rw [h3, h2]
  have h21 : J s.v₂ ≤ J s.v₁ := by rw [h2, h1]
  have h10 : J s.v₁ ≤ J s.v₀ := by rw [h1, h0]
  simp only [h32, h21, h10, ↓reduceIte]

/-- One step of the Nelder–Mead simplex algorithm for maximizing `J : EuclideanSpace ℝ (Fin 3) → ℝ`
with reflection `α`, expansion `γNM`, contraction `ρ`, and shrink `σ`. -/
noncomputable def nelderMeadStep (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α γNM ρ σ : ℝ) (s : Simplex3) : Simplex3 :=
  let s' := nmSortSimplex J s
  let xr := nmReflect α s'
  if J s'.v₀ < J xr then
    let xe := nmExpand α γNM s'
    if J xr < J xe then
      nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xe⟩
    else
      nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xr⟩
  else if J s'.v₂ ≤ J xr then
    nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xr⟩
  else if J s'.v₃ ≤ J xr then
    let xoc := nmContractOut α ρ s'
    if J xr ≤ J xoc then
      nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xoc⟩
    else
      nmSortSimplex J (nmShrink σ s')
  else
    let xic := nmContractIn ρ s'
    if J s'.v₃ < J xic then
      nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xic⟩
    else
      nmSortSimplex J (nmShrink σ s')

/-- Definitional unfolding of `nelderMeadStep`. -/
theorem nelderMeadStep_def (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α γNM ρ σ : ℝ) (s : Simplex3) :
    nelderMeadStep J α γNM ρ σ s =
      let s' := nmSortSimplex J s
      let xr := nmReflect α s'
      if J s'.v₀ < J xr then
        let xe := nmExpand α γNM s'
        if J xr < J xe then
          nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xe⟩
        else
          nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xr⟩
      else if J s'.v₂ ≤ J xr then
        nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xr⟩
      else if J s'.v₃ ≤ J xr then
        let xoc := nmContractOut α ρ s'
        if J xr ≤ J xoc then
          nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xoc⟩
        else
          nmSortSimplex J (nmShrink σ s')
      else
        let xic := nmContractIn ρ s'
        if J s'.v₃ < J xic then
          nmSortSimplex J ⟨s'.v₀, s'.v₁, s'.v₂, xic⟩
        else
          nmSortSimplex J (nmShrink σ s') := rfl

private theorem lineMap_eq_add_smul_sub (p q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    AffineMap.lineMap p q t = p + t • (q - p) := by
  rw [AffineMap.lineMap_apply_module', add_comm]

private theorem nmCentroid_mem_subspace {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    {s : Simplex3} (h0 : s.v₀ ∈ A) (h1 : s.v₁ ∈ A) (h2 : s.v₂ ∈ A) :
    nmCentroid s ∈ A := by
  have hm12 : AffineMap.lineMap s.v₁ s.v₂ (1 / 2 : ℝ) ∈ A :=
    AffineMap.lineMap_mem (1 / 2 : ℝ) h1 h2
  have hm : AffineMap.lineMap s.v₀ (AffineMap.lineMap s.v₁ s.v₂ (1 / 2 : ℝ)) (2 / 3 : ℝ) ∈ A :=
    AffineMap.lineMap_mem (2 / 3 : ℝ) h0 hm12
  have heq : AffineMap.lineMap s.v₀ (AffineMap.lineMap s.v₁ s.v₂ (1 / 2 : ℝ)) (2 / 3 : ℝ) =
      nmCentroid s := by
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, nmCentroid_apply]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rwa [heq] at hm

private theorem nmOps_mem_subspace {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (α γNM ρ σ : ℝ) {s : Simplex3}
    (h0 : s.v₀ ∈ A) (h1 : s.v₁ ∈ A) (h2 : s.v₂ ∈ A) (h3 : s.v₃ ∈ A) :
    nmReflect α s ∈ A ∧ nmExpand α γNM s ∈ A ∧ nmContractOut α ρ s ∈ A ∧
      nmContractIn ρ s ∈ A ∧
      ((nmShrink σ s).v₁ ∈ A ∧ (nmShrink σ s).v₂ ∈ A ∧ (nmShrink σ s).v₃ ∈ A) := by
  have hc : nmCentroid s ∈ A := nmCentroid_mem_subspace h0 h1 h2
  have hr : nmReflect α s ∈ A := by
    have hmem := AffineMap.lineMap_mem (1 + α) h3 hc
    have heq : AffineMap.lineMap s.v₃ (nmCentroid s) (1 + α) = nmReflect α s := by
      rw [lineMap_eq_add_smul_sub, nmReflect_apply]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [heq] at hmem
  have he : nmExpand α γNM s ∈ A := by
    have hmem := AffineMap.lineMap_mem γNM hc hr
    rwa [lineMap_eq_add_smul_sub, ← nmExpand_apply] at hmem
  have hoc : nmContractOut α ρ s ∈ A := by
    have hmem := AffineMap.lineMap_mem ρ hc hr
    rwa [lineMap_eq_add_smul_sub, ← nmContractOut_apply] at hmem
  have hic : nmContractIn ρ s ∈ A := by
    have hmem := AffineMap.lineMap_mem ρ hc h3
    rwa [lineMap_eq_add_smul_sub, ← nmContractIn_apply] at hmem
  refine ⟨hr, he, hoc, hic, ?_, ?_, ?_⟩
  · have hmem := AffineMap.lineMap_mem σ h0 h1
    rwa [lineMap_eq_add_smul_sub, ← nmShrink_v₁] at hmem
  · have hmem := AffineMap.lineMap_mem σ h0 h2
    rwa [lineMap_eq_add_smul_sub, ← nmShrink_v₂] at hmem
  · have hmem := AffineMap.lineMap_mem σ h0 h3
    rwa [lineMap_eq_add_smul_sub, ← nmShrink_v₃] at hmem

/-- All four vertices produced by `nelderMeadStep` lie in the affine span of the four vertices
of the input simplex `s` (in particular, a degenerate simplex remains confined to its initial
affine subspace). -/
theorem nelderMeadStep_mem_affineSpan (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α γNM ρ σ : ℝ) (s : Simplex3) :
    (nelderMeadStep J α γNM ρ σ s).v₀ ∈
      affineSpan ℝ ({s.v₀, s.v₁, s.v₂, s.v₃} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (nelderMeadStep J α γNM ρ σ s).v₁ ∈
      affineSpan ℝ ({s.v₀, s.v₁, s.v₂, s.v₃} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (nelderMeadStep J α γNM ρ σ s).v₂ ∈
      affineSpan ℝ ({s.v₀, s.v₁, s.v₂, s.v₃} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (nelderMeadStep J α γNM ρ σ s).v₃ ∈
      affineSpan ℝ ({s.v₀, s.v₁, s.v₂, s.v₃} : Set (EuclideanSpace ℝ (Fin 3))) := by
  set A := affineSpan ℝ ({s.v₀, s.v₁, s.v₂, s.v₃} : Set (EuclideanSpace ℝ (Fin 3)))
  have hs0' : s.v₀ ∈ A := subset_affineSpan ℝ _ (by simp)
  have hs1' : s.v₁ ∈ A := subset_affineSpan ℝ _ (by simp)
  have hs2' : s.v₂ ∈ A := subset_affineSpan ℝ _ (by simp)
  have hs3' : s.v₃ ∈ A := subset_affineSpan ℝ _ (by simp)
  obtain ⟨hs0, hs1, hs2, hs3⟩ := nmSortSimplex_mem J s.v₀ s.v₁ s.v₂ s.v₃ (A : Set _)
    hs0' hs1' hs2' hs3'
  obtain ⟨hr, he, hoc, hic, hsh1, hsh2, hsh3⟩ :=
    nmOps_mem_subspace α γNM ρ σ hs0 hs1 hs2 hs3
  rw [nelderMeadStep_def]
  dsimp only
  split_ifs
  · exact nmSortSimplex_mem J _ _ _ _ (A : Set _) hs0 hs1 hs2 he
  · exact nmSortSimplex_mem J _ _ _ _ (A : Set _) hs0 hs1 hs2 hr
  · exact nmSortSimplex_mem J _ _ _ _ (A : Set _) hs0 hs1 hs2 hr
  · exact nmSortSimplex_mem J _ _ _ _ (A : Set _) hs0 hs1 hs2 hoc
  · exact nmSortSimplex_mem J _ _ _ _ (A : Set _) hs0 hsh1 hsh2 hsh3
  · exact nmSortSimplex_mem J _ _ _ _ (A : Set _) hs0 hs1 hs2 hic
  · exact nmSortSimplex_mem J _ _ _ _ (A : Set _) hs0 hsh1 hsh2 hsh3

/-- The first vertex `(nmSortSimplex J s).v₀` attains at least the objective value of every vertex
of `s`. -/
theorem le_nmSortSimplex_v₀ (J : EuclideanSpace ℝ (Fin 3) → ℝ) (s : Simplex3) :
    J s.v₀ ≤ J (nmSortSimplex J s).v₀ ∧ J s.v₁ ≤ J (nmSortSimplex J s).v₀ ∧
      J s.v₂ ≤ J (nmSortSimplex J s).v₀ ∧ J s.v₃ ≤ J (nmSortSimplex J s).v₀ := by
  obtain ⟨h32, h21, h10⟩ := nmSortSimplex_sorted J s
  have hv := nmSortSimplex_vertices_eq J s
  have hmem : ∀ v ∈ ({s.v₀, s.v₁, s.v₂, s.v₃} : Set (EuclideanSpace ℝ (Fin 3))),
      J v ≤ J (nmSortSimplex J s).v₀ := by
    intro v hvs
    rw [← hv] at hvs
    rcases hvs with rfl | rfl | rfl | rfl <;> linarith
  exact ⟨hmem s.v₀ (by simp), hmem s.v₁ (by simp), hmem s.v₂ (by simp), hmem s.v₃ (by simp)⟩

/-- Every `nelderMeadStep` is monotonically non-decreasing in the best simplex objective value
`J s.v₀` (and in fact dominates all four input vertex values). -/
theorem nelderMeadStep_best_monotone (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α γNM ρ σ : ℝ) (s : Simplex3) :
    J s.v₀ ≤ J (nelderMeadStep J α γNM ρ σ s).v₀ ∧
      J s.v₁ ≤ J (nelderMeadStep J α γNM ρ σ s).v₀ ∧
      J s.v₂ ≤ J (nelderMeadStep J α γNM ρ σ s).v₀ ∧
      J s.v₃ ≤ J (nelderMeadStep J α γNM ρ σ s).v₀ := by
  obtain ⟨h0, h1, h2, h3⟩ := le_nmSortSimplex_v₀ J s
  have hstep : J (nmSortSimplex J s).v₀ ≤ J (nelderMeadStep J α γNM ρ σ s).v₀ := by
    rw [nelderMeadStep_def]
    dsimp only
    set s0 := nmSortSimplex J s
    split_ifs
    · exact (le_nmSortSimplex_v₀ J ⟨s0.v₀, s0.v₁, s0.v₂, nmExpand α γNM s0⟩).1
    · exact (le_nmSortSimplex_v₀ J ⟨s0.v₀, s0.v₁, s0.v₂, nmReflect α s0⟩).1
    · exact (le_nmSortSimplex_v₀ J ⟨s0.v₀, s0.v₁, s0.v₂, nmReflect α s0⟩).1
    · exact (le_nmSortSimplex_v₀ J ⟨s0.v₀, s0.v₁, s0.v₂, nmContractOut α ρ s0⟩).1
    · exact (le_nmSortSimplex_v₀ J (nmShrink σ s0)).1
    · exact (le_nmSortSimplex_v₀ J ⟨s0.v₀, s0.v₁, s0.v₂, nmContractIn ρ s0⟩).1
    · exact (le_nmSortSimplex_v₀ J (nmShrink σ s0)).1
  exact ⟨h0.trans hstep, h1.trans hstep, h2.trans hstep, h3.trans hstep⟩

/-- Non-constant affine-linear Nelder–Mead benchmark: on the standard simplex with out-of-order
objective values `(10, 9, 0, 8)`, `nmSortSimplex` sorts the vertices to `(10, 9, 8, 0)` and one
standard Nelder–Mead step `(α = 1, γNM = 2, ρ = 1 / 2, σ = 1 / 2)` reflects across the top three
vertices and expands to achieve `27 > 10`. -/
theorem nelderMeadStep_linear_benchmark :
    let J : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 10 - x 0 - 10 * x 1 - 2 * x 2
    let s : Simplex3 := ⟨!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]⟩
    let sSorted := nmSortSimplex J s
    let sNext := nelderMeadStep J 1 2 (1 / 2) (1 / 2) s
    (J sSorted.v₀ = 10 ∧ J sSorted.v₁ = 9 ∧ J sSorted.v₂ = 8 ∧ J sSorted.v₃ = 0) ∧
    (J sNext.v₀ = 27 ∧ J sNext.v₁ = 10 ∧ J sNext.v₂ = 9 ∧ J sNext.v₃ = 8) := by
  dsimp only
  obtain ⟨J, hJ⟩ : ∃ J : EuclideanSpace ℝ (Fin 3) → ℝ,
      J = fun x ↦ 10 - x 0 - 10 * x 1 - 2 * x 2 := ⟨_, rfl⟩
  have hJx : ∀ x, J x = 10 - x 0 - 10 * x 1 - 2 * x 2 := fun x ↦ congrFun hJ x
  have hgoal :
      let s : Simplex3 := ⟨!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]⟩
      (J (nmSortSimplex J s).v₀ = 10 ∧ J (nmSortSimplex J s).v₁ = 9 ∧
        J (nmSortSimplex J s).v₂ = 8 ∧ J (nmSortSimplex J s).v₃ = 0) ∧
      (J (nelderMeadStep J 1 2 (1 / 2) (1 / 2) s).v₀ = 27 ∧
        J (nelderMeadStep J 1 2 (1 / 2) (1 / 2) s).v₁ = 10 ∧
        J (nelderMeadStep J 1 2 (1 / 2) (1 / 2) s).v₂ = 9 ∧
        J (nelderMeadStep J 1 2 (1 / 2) (1 / 2) s).v₃ = 8) := by
    dsimp only
    let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let v₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let v₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let v₃ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    have hJv₀ : J v₀ = 10 := by rw [hJx]; simp [v₀]
    have hJv₁ : J v₁ = 9 := by rw [hJx]; simp [v₁]; norm_num
    have hJv₂ : J v₂ = 0 := by rw [hJx]; simp [v₂]
    have hJv₃ : J v₃ = 8 := by rw [hJx]; simp [v₃]; norm_num
    have hsort : nmSortSimplex J ⟨v₀, v₁, v₂, v₃⟩ = ⟨v₀, v₁, v₃, v₂⟩ := by
      rw [nmSortSimplex_def]
      dsimp only
      have h1 : ¬ (J v₃ ≤ J v₂) := by rw [hJv₃, hJv₂]; norm_num
      have h2 : J v₃ ≤ J v₁ := by rw [hJv₃, hJv₁]; norm_num
      have h3 : J v₁ ≤ J v₀ := by rw [hJv₁, hJv₀]; norm_num
      simp only [h1, h2, h3, ↓reduceIte]
    refine ⟨by rw [hsort]; exact ⟨hJv₀, hJv₁, hJv₃, hJv₂⟩, ?_⟩
    obtain ⟨xe, hxe⟩ : ∃ xe, xe = nmExpand 1 2 ⟨v₀, v₁, v₃, v₂⟩ := ⟨_, rfl⟩
    have hJxe : J xe = 27 := by
      rw [hJx, hxe]
      simp [v₀, v₁, v₂, v₃, nmExpand_apply, nmReflect_apply, nmCentroid_apply]; norm_num
    have hstep : nelderMeadStep J 1 2 (1 / 2) (1 / 2) ⟨v₀, v₁, v₂, v₃⟩ =
        ⟨xe, v₀, v₁, v₃⟩ := by
      rw [nelderMeadStep_def]
      dsimp only
      rw [hsort, ← hxe]
      have hJxr : J (nmReflect 1 ⟨v₀, v₁, v₃, v₂⟩) = 18 := by
        rw [hJx]; simp [v₀, v₁, v₂, v₃, nmReflect_apply, nmCentroid_apply]; norm_num
      have ha : J v₀ < J (nmReflect 1 ⟨v₀, v₁, v₃, v₂⟩) := by rw [hJv₀, hJxr]; norm_num
      have hb : J (nmReflect 1 ⟨v₀, v₁, v₃, v₂⟩) < J xe := by rw [hJxr, hJxe]; norm_num
      simp only [ha, hb, ↓reduceIte]
      rw [nmSortSimplex_def]
      dsimp only
      have h3 : ¬ (J xe ≤ J v₃) := by rw [hJxe, hJv₃]; norm_num
      have h4 : ¬ (J xe ≤ J v₁) := by rw [hJxe, hJv₁]; norm_num
      have h5 : ¬ (J xe ≤ J v₀) := by rw [hJxe, hJv₀]; norm_num
      have h6 : J v₃ ≤ J v₁ := by rw [hJv₃, hJv₁]; norm_num
      have h7 : J v₁ ≤ J v₀ := by rw [hJv₁, hJv₀]; norm_num
      simp only [h3, h4, h5, h6, h7, ↓reduceIte]
    rw [hstep]
    exact ⟨hJxe, hJv₀, hJv₁, hJv₃⟩
  rw [hJ] at hgoal
  exact hgoal

private theorem nelderMeadStep_eq_reflect_of_const (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α γNM ρ σ c : ℝ) (s : Simplex3)
    (h0 : J s.v₀ = c) (h1 : J s.v₁ = c) (h2 : J s.v₂ = c) (h3 : J s.v₃ = c)
    (hr : J (nmReflect α s) = c) :
    nelderMeadStep J α γNM ρ σ s = ⟨s.v₀, s.v₁, s.v₂, nmReflect α s⟩ := by
  have hsort : nmSortSimplex J s = s := nmSortSimplex_eq_self_of_const J s c h0 h1 h2 h3
  rw [nelderMeadStep_def]
  dsimp only
  have hlt : ¬ (c < c) := lt_irrefl c
  have hle : c ≤ c := le_rfl
  rw [hsort, h0, h2, hr]
  simp only [hlt, ↓reduceIte, hle]
  exact nmSortSimplex_eq_self_of_const J ⟨s.v₀, s.v₁, s.v₂, nmReflect α s⟩ c h0 h1 h2 hr

/-- If `J` takes constant value `c` on a set `U` containing all four vertices of `s` together with
the reflected vertex `nmReflect α s`, then `nelderMeadStep J α γNM ρ σ s` replaces the worst vertex
by `nmReflect α s`, keeps all four vertices in `U`, and preserves objective value `c`. -/
theorem nelderMeadStep_constant_cell (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α γNM ρ σ c : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) (s : Simplex3)
    (hU : ∀ x ∈ U, J x = c)
    (hs : s.v₀ ∈ U ∧ s.v₁ ∈ U ∧ s.v₂ ∈ U ∧ s.v₃ ∈ U)
    (hr : nmReflect α s ∈ U) :
    ((nelderMeadStep J α γNM ρ σ s).v₀ ∈ U ∧
      (nelderMeadStep J α γNM ρ σ s).v₁ ∈ U ∧
      (nelderMeadStep J α γNM ρ σ s).v₂ ∈ U ∧
      (nelderMeadStep J α γNM ρ σ s).v₃ ∈ U) ∧
    (J (nelderMeadStep J α γNM ρ σ s).v₀ = c ∧
      J (nelderMeadStep J α γNM ρ σ s).v₁ = c ∧
      J (nelderMeadStep J α γNM ρ σ s).v₂ = c ∧
      J (nelderMeadStep J α γNM ρ σ s).v₃ = c) := by
  have hstep : nelderMeadStep J α γNM ρ σ s = ⟨s.v₀, s.v₁, s.v₂, nmReflect α s⟩ :=
    nelderMeadStep_eq_reflect_of_const J α γNM ρ σ c s
      (hU _ hs.1) (hU _ hs.2.1) (hU _ hs.2.2.1) (hU _ hs.2.2.2) (hU _ hr)
  rw [hstep]
  exact ⟨⟨hs.1, hs.2.1, hs.2.2.1, hr⟩, ⟨hU _ hs.1, hU _ hs.2.1, hU _ hs.2.2.1, hU _ hr⟩⟩

/-- For standard unit reflection `α = 1`, if `J` is constant on `s` and `nmReflect 1 s`, then
`nelderMeadStep J 1 γNM ρ σ` is an involution on `s` and all `iter : ℕ` steps remain trapped in
the constant cell at objective value `c`. -/
theorem iterate_nelderMeadStep_constant_cell (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γNM ρ σ c : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) (s : Simplex3)
    (hU : ∀ x ∈ U, J x = c)
    (hs : s.v₀ ∈ U ∧ s.v₁ ∈ U ∧ s.v₂ ∈ U ∧ s.v₃ ∈ U)
    (hr : nmReflect 1 s ∈ U) (iter : ℕ) :
    let s' := (nelderMeadStep J 1 γNM ρ σ)^[iter] s
    (s'.v₀ ∈ U ∧ s'.v₁ ∈ U ∧ s'.v₂ ∈ U ∧ s'.v₃ ∈ U) ∧
      (J s'.v₀ = c ∧ J s'.v₁ = c ∧ J s'.v₂ = c ∧ J s'.v₃ = c) := by
  let s₁ : Simplex3 := ⟨s.v₀, s.v₁, s.v₂, nmReflect 1 s⟩
  have hr₁ : nmReflect 1 s₁ = s.v₃ := by
    simp only [s₁, nmReflect_apply, nmCentroid_apply]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hstep₀ : nelderMeadStep J 1 γNM ρ σ s = s₁ :=
    nelderMeadStep_eq_reflect_of_const J 1 γNM ρ σ c s
      (hU _ hs.1) (hU _ hs.2.1) (hU _ hs.2.2.1) (hU _ hs.2.2.2) (hU _ hr)
  have hstep₁ : nelderMeadStep J 1 γNM ρ σ s₁ = s := by
    have h := nelderMeadStep_eq_reflect_of_const J 1 γNM ρ σ c s₁
      (hU _ hs.1) (hU _ hs.2.1) (hU _ hs.2.2.1) (hU _ hr) (hr₁ ▸ hU _ hs.2.2.2)
    simpa only [s₁, hr₁] using h
  have hcycle : ∀ n : ℕ,
      (nelderMeadStep J 1 γNM ρ σ)^[n] s = s ∨ (nelderMeadStep J 1 γNM ρ σ)^[n] s = s₁ := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · rw [h, hstep₀]; exact Or.inr rfl
      · rw [h, hstep₁]; exact Or.inl rfl
  rcases hcycle iter with h | h
  · dsimp only; rw [h]
    exact ⟨hs, ⟨hU _ hs.1, hU _ hs.2.1, hU _ hs.2.2.1, hU _ hs.2.2.2⟩⟩
  · dsimp only; rw [h]
    exact ⟨⟨hs.1, hs.2.1, hs.2.2.1, hr⟩, ⟨hU _ hs.1, hU _ hs.2.1, hU _ hs.2.2.1, hU _ hr⟩⟩

private theorem nmCentroid_mem_ball {θ₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {s : Simplex3}
    (h0 : s.v₀ ∈ Metric.ball θ₀ r) (h1 : s.v₁ ∈ Metric.ball θ₀ r)
    (h2 : s.v₂ ∈ Metric.ball θ₀ r) :
    nmCentroid s ∈ Metric.ball θ₀ r := by
  rw [Metric.mem_ball, dist_eq_norm] at h0 h1 h2 ⊢
  have hdiff : nmCentroid s - θ₀ =
      (1 / 3 : ℝ) • ((s.v₀ - θ₀) + (s.v₁ - θ₀) + (s.v₂ - θ₀)) := by
    rw [nmCentroid_apply]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le ((s.v₀ - θ₀) + (s.v₁ - θ₀)) (s.v₂ - θ₀),
    norm_add_le (s.v₀ - θ₀) (s.v₁ - θ₀)]

private theorem affine_comb_mem_ball {θ₀ a b : EuclideanSpace ℝ (Fin 3)} {r t K M : ℝ}
    (hr : 0 < r) (ha : a ∈ Metric.ball θ₀ r) (hb : b ∈ Metric.ball θ₀ (K * r))
    (ht : 1 + |t| * (K + 1) ≤ M) :
    a + t • (b - a) ∈ Metric.ball θ₀ (M * r) := by
  rw [Metric.mem_ball, dist_eq_norm] at ha hb ⊢
  have hdiff : a + t • (b - a) - θ₀ = (a - θ₀) + t • ((b - θ₀) - (a - θ₀)) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff]
  have h1 := norm_add_le (a - θ₀) (t • ((b - θ₀) - (a - θ₀)))
  have h2 : ‖t • ((b - θ₀) - (a - θ₀))‖ = |t| * ‖(b - θ₀) - (a - θ₀)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have h3 : |t| * ‖(b - θ₀) - (a - θ₀)‖ ≤ |t| * (‖b - θ₀‖ + ‖a - θ₀‖) :=
    mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg t)
  have hmul : |t| * (‖b - θ₀‖ + ‖a - θ₀‖) ≤ |t| * (K * r + r) :=
    mul_le_mul_of_nonneg_left (add_le_add hb.le ha.le) (abs_nonneg t)
  exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right ht hr.le)

private theorem nelderMeadStep_mem_ball (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α γNM ρ σ r K : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 3)) (u : Simplex3)
    (hru : 0 < r) (hK1 : 1 ≤ K) (hK_ref : 1 + 2 * |α| ≤ K)
    (hK_exp : 1 + |γNM| * (2 + 2 * |α|) ≤ K) (hK_oc : 1 + |ρ| * (2 + 2 * |α|) ≤ K)
    (hK_ic : 1 + 2 * |ρ| ≤ K) (hK_sh : 1 + 2 * |σ| ≤ K)
    (hu : u.v₀ ∈ Metric.ball θ₀ r ∧ u.v₁ ∈ Metric.ball θ₀ r ∧
      u.v₂ ∈ Metric.ball θ₀ r ∧ u.v₃ ∈ Metric.ball θ₀ r) :
    (nelderMeadStep J α γNM ρ σ u).v₀ ∈ Metric.ball θ₀ (K * r) ∧
      (nelderMeadStep J α γNM ρ σ u).v₁ ∈ Metric.ball θ₀ (K * r) ∧
      (nelderMeadStep J α γNM ρ σ u).v₂ ∈ Metric.ball θ₀ (K * r) ∧
      (nelderMeadStep J α γNM ρ σ u).v₃ ∈ Metric.ball θ₀ (K * r) := by
  obtain ⟨hs0, hs1, hs2, hs3⟩ :=
    nmSortSimplex_mem J u.v₀ u.v₁ u.v₂ u.v₃ (Metric.ball θ₀ r) hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  rw [nelderMeadStep_def]; dsimp only
  generalize nmSortSimplex J u = s' at *
  have hc : nmCentroid s' ∈ Metric.ball θ₀ r := nmCentroid_mem_ball hs0 hs1 hs2
  have hsub := Metric.ball_subset_ball (x := θ₀) (le_mul_of_one_le_left hru.le hK1)
  have hs0K := hsub hs0
  have hs1K := hsub hs1
  have hs2K := hsub hs2
  have hs1' : s'.v₁ ∈ Metric.ball θ₀ (1 * r) := by simpa using hs1
  have hs2' : s'.v₂ ∈ Metric.ball θ₀ (1 * r) := by simpa using hs2
  have hs3' : s'.v₃ ∈ Metric.ball θ₀ (1 * r) := by simpa using hs3
  have hxr1 : nmReflect α s' ∈ Metric.ball θ₀ ((1 + 2 * |α|) * r) := by
    have heq : nmReflect α s' = nmCentroid s' + (-α) • (s'.v₃ - nmCentroid s') := by
      rw [nmReflect_apply]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact affine_comb_mem_ball (t := -α) (K := 1) (M := 1 + 2 * |α|) hru hc hs3'
      (by simp [abs_neg]; linarith)
  have hxrK : nmReflect α s' ∈ Metric.ball θ₀ (K * r) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hK_ref hru.le) hxr1
  have hxeK : nmExpand α γNM s' ∈ Metric.ball θ₀ (K * r) :=
    nmExpand_apply α γNM s' ▸
      affine_comb_mem_ball (t := γNM) (K := 1 + 2 * |α|) (M := K) hru hc hxr1 (by linarith)
  have hxocK : nmContractOut α ρ s' ∈ Metric.ball θ₀ (K * r) :=
    nmContractOut_apply α ρ s' ▸
      affine_comb_mem_ball (t := ρ) (K := 1 + 2 * |α|) (M := K) hru hc hxr1 (by linarith)
  have hxicK : nmContractIn ρ s' ∈ Metric.ball θ₀ (K * r) :=
    nmContractIn_apply ρ s' ▸
      affine_comb_mem_ball (t := ρ) (K := 1) (M := K) hru hc hs3' (by linarith)
  have hsh1 : (nmShrink σ s').v₁ ∈ Metric.ball θ₀ (K * r) :=
    nmShrink_v₁ σ s' ▸ affine_comb_mem_ball (t := σ) (K := 1) (M := K) hru hs0 hs1' (by linarith)
  have hsh2 : (nmShrink σ s').v₂ ∈ Metric.ball θ₀ (K * r) :=
    nmShrink_v₂ σ s' ▸ affine_comb_mem_ball (t := σ) (K := 1) (M := K) hru hs0 hs2' (by linarith)
  have hsh3 : (nmShrink σ s').v₃ ∈ Metric.ball θ₀ (K * r) :=
    nmShrink_v₃ σ s' ▸ affine_comb_mem_ball (t := σ) (K := 1) (M := K) hru hs0 hs3' (by linarith)
  split_ifs
  · exact nmSortSimplex_mem J _ _ _ _ (Metric.ball θ₀ (K * r)) hs0K hs1K hs2K hxeK
  · exact nmSortSimplex_mem J _ _ _ _ (Metric.ball θ₀ (K * r)) hs0K hs1K hs2K hxrK
  · exact nmSortSimplex_mem J _ _ _ _ (Metric.ball θ₀ (K * r)) hs0K hs1K hs2K hxrK
  · exact nmSortSimplex_mem J _ _ _ _ (Metric.ball θ₀ (K * r)) hs0K hs1K hs2K hxocK
  · exact nmSortSimplex_mem J _ _ _ _ (Metric.ball θ₀ (K * r)) hs0K hsh1 hsh2 hsh3
  · exact nmSortSimplex_mem J _ _ _ _ (Metric.ball θ₀ (K * r)) hs0K hs1K hs2K hxicK
  · exact nmSortSimplex_mem J _ _ _ _ (Metric.ball θ₀ (K * r)) hs0K hsh1 hsh2 hsh3

/-- For arbitrary Nelder–Mead parameters `(α, γNM, ρ, σ)` and arbitrary iteration horizon
`iter : ℕ`, if `J` takes constant value `c` on `Metric.ball θ₀ R` and the initial simplex vertices
lie in a sufficiently small concentric ball `Metric.ball θ₀ r`, then every iterate `t ≤ iter`
remains inside `Metric.ball θ₀ R` with objective value `c`. -/
theorem iterate_nelderMeadStep_ball_constant_cell (J : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α γNM ρ σ c r R : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 3)) (s : Simplex3) (iter : ℕ)
    (hr : 0 < r)
    (hU : ∀ x ∈ Metric.ball θ₀ R, J x = c)
    (hs : s.v₀ ∈ Metric.ball θ₀ r ∧ s.v₁ ∈ Metric.ball θ₀ r ∧
      s.v₂ ∈ Metric.ball θ₀ r ∧ s.v₃ ∈ Metric.ball θ₀ r)
    (hR : (1 + max (2 * |α|) (max (|γNM| * (2 + 2 * |α|))
      (max (|ρ| * (2 + 2 * |α|)) (max (2 * |ρ|) (2 * |σ|))))) ^ iter * r ≤ R) :
    ∀ t ≤ iter,
      let s' := (nelderMeadStep J α γNM ρ σ)^[t] s
      (s'.v₀ ∈ Metric.ball θ₀ R ∧ s'.v₁ ∈ Metric.ball θ₀ R ∧
        s'.v₂ ∈ Metric.ball θ₀ R ∧ s'.v₃ ∈ Metric.ball θ₀ R) ∧
      (J s'.v₀ = c ∧ J s'.v₁ = c ∧ J s'.v₂ = c ∧ J s'.v₃ = c) := by
  let M : ℝ := max (2 * |α|) (max (|γNM| * (2 + 2 * |α|))
    (max (|ρ| * (2 + 2 * |α|)) (max (2 * |ρ|) (2 * |σ|))))
  let K : ℝ := 1 + M
  have hK_ref : 1 + 2 * |α| ≤ K := add_le_add_right (le_max_left _ _) 1
  have hK_exp : 1 + |γNM| * (2 + 2 * |α|) ≤ K :=
    add_le_add_right (le_trans (le_max_left _ _) (le_max_right _ _)) 1
  have hK_oc : 1 + |ρ| * (2 + 2 * |α|) ≤ K :=
    add_le_add_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) 1
  have hK_ic : 1 + 2 * |ρ| ≤ K :=
    add_le_add_right (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) 1
  have hK_sh : 1 + 2 * |σ| ≤ K :=
    add_le_add_right (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) 1
  have hK1 : 1 ≤ K := by linarith [abs_nonneg α]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hpow : ∀ t : ℕ,
      let st := (nelderMeadStep J α γNM ρ σ)^[t] s
      st.v₀ ∈ Metric.ball θ₀ (K ^ t * r) ∧ st.v₁ ∈ Metric.ball θ₀ (K ^ t * r) ∧
        st.v₂ ∈ Metric.ball θ₀ (K ^ t * r) ∧ st.v₃ ∈ Metric.ball θ₀ (K ^ t * r) := by
    intro t
    induction t with
    | zero => simpa using hs
    | succ t ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      have hres := nelderMeadStep_mem_ball J α γNM ρ σ (K ^ t * r) K θ₀
        ((nelderMeadStep J α γNM ρ σ)^[t] s) (mul_pos (pow_pos hKpos t) hr)
        hK1 hK_ref hK_exp hK_oc hK_ic hK_sh ih
      have hmul_eq : K * (K ^ t * r) = K ^ (t + 1) * r := by ring
      rwa [hmul_eq] at hres
  intro t ht
  dsimp only
  have hsub := Metric.ball_subset_ball (x := θ₀)
    (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 ht) hr.le) hR)
  obtain ⟨hv0, hv1, hv2, hv3⟩ := hpow t
  exact ⟨⟨hsub hv0, hsub hv1, hsub hv2, hsub hv3⟩,
    ⟨hU _ (hsub hv0), hU _ (hsub hv1), hU _ (hsub hv2), hU _ (hsub hv3)⟩⟩

private theorem mem_ball_of_coord_sq_lt {θ₀ : EuclideanSpace ℝ (Fin 3)} {a b c r : ℝ}
    (hr : 0 < r) (hsq : a ^ 2 + b ^ 2 + c ^ 2 < r ^ 2) :
    !₂[θ₀ 0 + a, θ₀ 1 + b, θ₀ 2 + c] ∈ Metric.ball θ₀ r := by
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simpa [PiLp.sub_apply] using hsq

private theorem rennesDay1Group1_coord_bounds (i : Fin 18) :
    |rennesDay1Group1 i 0| ≤ 5 ∧ |rennesDay1Group1 i 1| ≤ 5 / 2 := by
  rw [rennesDay1Group1_apply]
  change |2 * (((i : ℕ) / 6 : ℕ) : ℝ) + ((((i : ℕ) % 6 : ℕ) : ℝ) + 1) / 7| ≤ 5 ∧
    |((((i : ℕ) % 6 : ℕ) : ℝ) - 5 / 2)| ≤ 5 / 2
  have hdiv : (((i : ℕ) / 6 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (i : ℕ) / 6 ≤ 2)
  have hmod : (((i : ℕ) % 6 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : (i : ℕ) % 6 ≤ 5)
  have hnn_div : (0 : ℝ) ≤ ((i : ℕ) / 6 : ℕ) := Nat.cast_nonneg _
  have hnn_mod : (0 : ℝ) ≤ ((i : ℕ) % 6 : ℕ) := Nat.cast_nonneg _
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem rennesDay1Group2_coord_bounds (j : Fin 18) :
    |rennesDay1Group2 j 0| ≤ 6 ∧ |rennesDay1Group2 j 1| ≤ 5 / 2 := by
  rw [rennesDay1Group2_apply]
  change |2 * (((j : ℕ) / 6 : ℕ) : ℝ) + 1 + ((((j : ℕ) % 6 : ℕ) : ℝ) + 1) / 7| ≤ 6 ∧
    |((((j : ℕ) % 6 : ℕ) : ℝ) - 5 / 2)| ≤ 5 / 2
  have hdiv : (((j : ℕ) / 6 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (j : ℕ) / 6 ≤ 2)
  have hmod : (((j : ℕ) % 6 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : (j : ℕ) % 6 ≤ 5)
  have hnn_div : (0 : ℝ) ≤ ((j : ℕ) / 6 : ℕ) := Nat.cast_nonneg _
  have hnn_mod : (0 : ℝ) ≤ ((j : ℕ) % 6 : ℕ) := Nat.cast_nonneg _
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem rennesDay1_suboptimalBall_sinusoidWave_pos
    {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ Metric.ball (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) (1 / 100))
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : |p 0| ≤ 6) (hp1 : |p 1| ≤ 5 / 2) :
    0 < sinusoidWave (θ 0) (θ 1) (θ 2) p := by
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hθ
  simp only [PiLp.sub_apply] at hθ
  have hcoord : ∀ k : Fin 3, (θ k - (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) k) ^ 2 <
      (1 / 100 : ℝ) ^ 2 := fun k ↦ lt_of_le_of_lt (by
    have hle := Finset.single_le_sum
      (f := fun m : Fin 3 ↦ (θ m - (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) m) ^ 2)
      (fun m _ ↦ sq_nonneg _) (Finset.mem_univ k)
    rwa [Fin.sum_univ_three] at hle) hθ
  have h0 : |θ 0| < 1 / 100 := by
    have hs := hcoord 0; simp only [Matrix.cons_val_zero, sub_zero] at hs
    rwa [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] at hs
  have h1 : |θ 1 - 100| < 1 / 100 := by
    have hs := hcoord 1; change (θ 1 - 100) ^ 2 < (1 / 100 : ℝ) ^ 2 at hs
    rwa [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] at hs
  have h2 : |θ 2 - π / 2| < 1 / 100 := by
    have hs := hcoord 2; change (θ 2 - π / 2) ^ 2 < (1 / 100 : ℝ) ^ 2 at hs
    rwa [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] at hs
  obtain ⟨h1_low, _⟩ := abs_lt.mp h1
  obtain ⟨h2_low, h2_high⟩ := abs_lt.mp h2
  have hlam : (99 : ℝ) < θ 1 := by linarith
  have hX : |rotatedStripeCoord (θ 0) p| ≤ 6 * (1 / 100) + (5 / 2) * 1 := by
    rw [rotatedStripeCoord_apply]
    calc |p 0 * sin (θ 0) - p 1 * cos (θ 0)|
        ≤ |p 0 * sin (θ 0)| + |p 1 * cos (θ 0)| := abs_sub _ _
      _ = |p 0| * |sin (θ 0)| + |p 1| * |cos (θ 0)| := by rw [abs_mul, abs_mul]
      _ ≤ 6 * (1 / 100) + (5 / 2) * 1 := add_le_add
        (mul_le_mul hp0 ((abs_sin_le_abs (x := θ 0)).trans h0.le) (abs_nonneg _) (by norm_num))
        (mul_le_mul hp1 (abs_cos_le_one (θ 0)) (abs_nonneg _) (by norm_num))
  have hpi4 : π < 4 := Real.pi_lt_four
  have hterm : |2 * π * rotatedStripeCoord (θ 0) p / θ 1| ≤ 1 / 4 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos pi_pos, abs_of_pos (by linarith : 0 < θ 1), div_le_iff₀ (by linarith : 0 < θ 1)]
    have hnum : 2 * π * |rotatedStripeCoord (θ 0) p| ≤ 2 * 4 * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpi4.le (by norm_num))
        (by linarith) (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨ht_low, ht_high⟩ := abs_le.mp hterm
  rw [sinusoidWave_apply]
  exact sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

/-- On the open ball `Metric.ball !₂[0, 100, π / 2] (1 / 100)`, the square-wave objective on the
Rennes Day 1 crowd `(rennesDay1Group1, rennesDay1Group2)` is identically `0`. -/
theorem squareObjective_rennesDay1_suboptimalBall {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ Metric.ball (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) (1 / 100)) :
    squareObjective rennesDay1Group1 rennesDay1Group2 (θ 0) (θ 1) (θ 2) = 0 := by
  rw [squareObjective_apply]
  have h1 : ∀ i : Fin 18, squareWave (θ 0) (θ 1) (θ 2) (rennesDay1Group1 i) = 1 := fun i ↦
    (squareWave_eq_one_iff _ _ _ _).mpr
      (rennesDay1_suboptimalBall_sinusoidWave_pos hθ
        (by linarith [(rennesDay1Group1_coord_bounds i).1]) (rennesDay1Group1_coord_bounds i).2)
  have h2 : ∀ j : Fin 18, squareWave (θ 0) (θ 1) (θ 2) (rennesDay1Group2 j) = 1 := fun j ↦
    (squareWave_eq_one_iff _ _ _ _).mpr
      (rennesDay1_suboptimalBall_sinusoidWave_pos hθ
        (rennesDay1Group2_coord_bounds j).1 (rennesDay1Group2_coord_bounds j).2)
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Non-degenerate 3D simplex of `(γ, λ, ψ)` parameters centered at `(0, 100, π / 2)` inside the
suboptimal constant cell of the Rennes Day 1 crowd. -/
noncomputable def rennesSuboptimalSimplex : Simplex3 where
  v₀ := !₂[0, 100, π / 2]
  v₁ := !₂[1 / 1000, 100, π / 2]
  v₂ := !₂[0, 100 + 1 / 1000, π / 2]
  v₃ := !₂[0, 100, π / 2 + 1 / 1000]

/-- Definitional unfolding of `rennesSuboptimalSimplex`. -/
theorem rennesSuboptimalSimplex_def :
    rennesSuboptimalSimplex =
      ⟨!₂[0, 100, π / 2], !₂[1 / 1000, 100, π / 2],
        !₂[0, 100 + 1 / 1000, π / 2], !₂[0, 100, π / 2 + 1 / 1000]⟩ := rfl

/-- The four vertices of `rennesSuboptimalSimplex` are affinely independent in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem affineIndependent_rennesSuboptimalSimplex :
    AffineIndependent ℝ ![rennesSuboptimalSimplex.v₀, rennesSuboptimalSimplex.v₁,
      rennesSuboptimalSimplex.v₂, rennesSuboptimalSimplex.v₃] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum i
  have hlin : (∑ j : Fin 4, w j • ![rennesSuboptimalSimplex.v₀, rennesSuboptimalSimplex.v₁,
      rennesSuboptimalSimplex.v₂, rennesSuboptimalSimplex.v₃] j) = 0 := by
    rwa [← Finset.weightedVSub_eq_linear_combination Finset.univ hw]
  have hcoord : ∀ k : Fin 3, (∑ j : Fin 4, w j • ![rennesSuboptimalSimplex.v₀,
      rennesSuboptimalSimplex.v₁, rennesSuboptimalSimplex.v₂,
      rennesSuboptimalSimplex.v₃] j) k = 0 := fun k ↦ by rw [hlin]; rfl
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
  rw [Fin.sum_univ_four] at hw h0 h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
  change w 0 * 0 + w 1 * (1 / 1000) + w 2 * 0 + w 3 * 0 = 0 at h0
  change w 0 * 100 + w 1 * 100 + w 2 * (100 + 1 / 1000) + w 3 * 100 = 0 at h1
  change w 0 * (π / 2) + w 1 * (π / 2) + w 2 * (π / 2) + w 3 * (π / 2 + 1 / 1000) = 0 at h2
  have hw1 : w 1 = 0 := by linarith
  have hw2 : w 2 = 0 := by linarith
  have h2' : (w 0 + w 1 + w 2 + w 3) * (π / 2) + w 3 * (1 / 1000) = 0 := by linear_combination h2
  rw [hw, zero_mul, zero_add] at h2'
  have hw3 : w 3 = 0 := by linarith
  have hw0 : w 0 = 0 := by linarith
  fin_cases i <;> assumption

private theorem coord_mem_suboptimalBall {x : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (hx0 : x 0 = a) (hx1 : x 1 = 100 + b) (hx2 : x 2 = π / 2 + c)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 < (1 / 100 : ℝ) ^ 2) :
    x ∈ Metric.ball (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) (1 / 100) := by
  have heq : x = !₂[(!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) 0 + a,
      (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) 1 + b,
      (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) 2 + c] := by
    ext i
    fin_cases i <;> simpa using ‹_›
  rw [heq]
  exact mem_ball_of_coord_sq_lt (by norm_num) hsq

/-- Concrete Nelder–Mead stagnation witness on the Rennes Day 1 crowd: `rennesSuboptimalSimplex` is
a non-degenerate 3D simplex whose vertices and all standard Nelder–Mead trial points (`α = 1`,
`γNM = 2`, `ρ = 1 / 2`, `σ = 1 / 2`) lie inside `Metric.ball !₂[0, 100, π / 2] (1 / 100)`,
every iterate `(nelderMeadStep J 1 2 (1 / 2) (1 / 2))^[iter] rennesSuboptimalSimplex` remains
trapped in that ball with `squareObjective = 0`, whereas the global maximum on the same crowd
is `2` (attained at `(degToRad 90, 2, 0)`). -/
theorem nelderMeadSuboptimalCellWitness :
    let J : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun θ ↦ squareObjective rennesDay1Group1 rennesDay1Group2 (θ 0) (θ 1) (θ 2)
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.ball (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) (1 / 100)
    AffineIndependent ℝ ![rennesSuboptimalSimplex.v₀, rennesSuboptimalSimplex.v₁,
      rennesSuboptimalSimplex.v₂, rennesSuboptimalSimplex.v₃] ∧
    (rennesSuboptimalSimplex.v₀ ∈ U ∧ rennesSuboptimalSimplex.v₁ ∈ U ∧
      rennesSuboptimalSimplex.v₂ ∈ U ∧ rennesSuboptimalSimplex.v₃ ∈ U) ∧
    nmReflect 1 rennesSuboptimalSimplex ∈ U ∧
    nmExpand 1 2 rennesSuboptimalSimplex ∈ U ∧
    nmContractOut 1 (1 / 2) rennesSuboptimalSimplex ∈ U ∧
    nmContractIn (1 / 2) rennesSuboptimalSimplex ∈ U ∧
    ((nmShrink (1 / 2) rennesSuboptimalSimplex).v₁ ∈ U ∧
      (nmShrink (1 / 2) rennesSuboptimalSimplex).v₂ ∈ U ∧
      (nmShrink (1 / 2) rennesSuboptimalSimplex).v₃ ∈ U) ∧
    (∀ iter : ℕ,
      let s' := (nelderMeadStep J 1 2 (1 / 2) (1 / 2))^[iter] rennesSuboptimalSimplex
      (s'.v₀ ∈ U ∧ s'.v₁ ∈ U ∧ s'.v₂ ∈ U ∧ s'.v₃ ∈ U) ∧
        (J s'.v₀ = 0 ∧ J s'.v₁ = 0 ∧ J s'.v₂ = 0 ∧ J s'.v₃ = 0)) ∧
    J !₂[degToRad 90, 2, 0] = 2 := by
  dsimp only
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.ball (!₂[0, 100, π / 2] : EuclideanSpace ℝ (Fin 3)) (1 / 100)
  set J : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun θ ↦ squareObjective rennesDay1Group1 rennesDay1Group2 (θ 0) (θ 1) (θ 2)
  have hmem : ∀ (x : EuclideanSpace ℝ (Fin 3)) (a b c : ℝ),
      x 0 = a → x 1 = 100 + b → x 2 = π / 2 + c →
      a ^ 2 + b ^ 2 + c ^ 2 < (1 / 100 : ℝ) ^ 2 → x ∈ U :=
    fun x a b c hx0 hx1 hx2 hsq ↦ coord_mem_suboptimalBall hx0 hx1 hx2 hsq
  have hv0 := hmem rennesSuboptimalSimplex.v₀ 0 0 0 (by simp [rennesSuboptimalSimplex])
    (by simp [rennesSuboptimalSimplex]) (by simp [rennesSuboptimalSimplex]) (by norm_num)
  have hv1 := hmem rennesSuboptimalSimplex.v₁ (1 / 1000) 0 0 (by simp [rennesSuboptimalSimplex])
    (by simp [rennesSuboptimalSimplex]) (by simp [rennesSuboptimalSimplex]) (by norm_num)
  have hv2 := hmem rennesSuboptimalSimplex.v₂ 0 (1 / 1000) 0 (by simp [rennesSuboptimalSimplex])
    (by simp [rennesSuboptimalSimplex]) (by simp [rennesSuboptimalSimplex]) (by norm_num)
  have hv3 := hmem rennesSuboptimalSimplex.v₃ 0 0 (1 / 1000) (by simp [rennesSuboptimalSimplex])
    (by simp [rennesSuboptimalSimplex]) (by simp [rennesSuboptimalSimplex]) (by norm_num)
  have hr := hmem (nmReflect 1 rennesSuboptimalSimplex) (2 / 3000) (2 / 3000) (-1 / 1000)
    (by simp [rennesSuboptimalSimplex, nmReflect_apply, nmCentroid_apply]; ring)
    (by simp [rennesSuboptimalSimplex, nmReflect_apply, nmCentroid_apply]; ring)
    (by simp [rennesSuboptimalSimplex, nmReflect_apply, nmCentroid_apply]; ring) (by norm_num)
  have he := hmem (nmExpand 1 2 rennesSuboptimalSimplex) (1 / 1000) (1 / 1000) (-2 / 1000)
    (by simp [rennesSuboptimalSimplex, nmExpand_apply, nmReflect_apply, nmCentroid_apply]; ring)
    (by simp [rennesSuboptimalSimplex, nmExpand_apply, nmReflect_apply, nmCentroid_apply]; ring)
    (by simp [rennesSuboptimalSimplex, nmExpand_apply, nmReflect_apply, nmCentroid_apply]; ring)
    (by norm_num)
  have hoc := hmem (nmContractOut 1 (1 / 2) rennesSuboptimalSimplex)
    (1 / 2000) (1 / 2000) (-1 / 2000)
    (by simp [rennesSuboptimalSimplex, nmContractOut_apply, nmReflect_apply,
      nmCentroid_apply]; ring)
    (by simp [rennesSuboptimalSimplex, nmContractOut_apply, nmReflect_apply,
      nmCentroid_apply]; ring)
    (by simp [rennesSuboptimalSimplex, nmContractOut_apply, nmReflect_apply,
      nmCentroid_apply]; ring) (by norm_num)
  have hic := hmem (nmContractIn (1 / 2) rennesSuboptimalSimplex)
    (1 / 6000) (1 / 6000) (1 / 2000)
    (by simp [rennesSuboptimalSimplex, nmContractIn_apply, nmCentroid_apply]; ring)
    (by simp [rennesSuboptimalSimplex, nmContractIn_apply, nmCentroid_apply]; ring)
    (by simp [rennesSuboptimalSimplex, nmContractIn_apply, nmCentroid_apply]; ring) (by norm_num)
  have hsh1 := hmem (nmShrink (1 / 2) rennesSuboptimalSimplex).v₁
    (1 / 2000) 0 0 (by simp [rennesSuboptimalSimplex, nmShrink_v₁]; norm_num)
    (by simp [rennesSuboptimalSimplex, nmShrink_v₁])
    (by simp [rennesSuboptimalSimplex, nmShrink_v₁]) (by norm_num)
  have hsh2 := hmem (nmShrink (1 / 2) rennesSuboptimalSimplex).v₂
    0 (1 / 2000) 0 (by simp [rennesSuboptimalSimplex, nmShrink_v₂])
    (by simp [rennesSuboptimalSimplex, nmShrink_v₂]; norm_num)
    (by simp [rennesSuboptimalSimplex, nmShrink_v₂]) (by norm_num)
  have hsh3 := hmem (nmShrink (1 / 2) rennesSuboptimalSimplex).v₃
    0 0 (1 / 2000) (by simp [rennesSuboptimalSimplex, nmShrink_v₃])
    (by simp [rennesSuboptimalSimplex, nmShrink_v₃])
    (by simp [rennesSuboptimalSimplex, nmShrink_v₃]; norm_num) (by norm_num)
  refine ⟨affineIndependent_rennesSuboptimalSimplex, ⟨hv0, hv1, hv2, hv3⟩,
    hr, he, hoc, hic, ⟨hsh1, hsh2, hsh3⟩, fun iter ↦ ?_, squareObjective_rennesDay1⟩
  exact iterate_nelderMeadStep_constant_cell J 2 (1 / 2) (1 / 2) 0 U
    rennesSuboptimalSimplex (fun _ hx ↦ squareObjective_rennesDay1_suboptimalBall hx)
    ⟨hv0, hv1, hv2, hv3⟩ hr iter

/-! ## Section 3: Simulated Annealing Acceptance, Detailed Balance, and Convergence -/

/-- Metropolis–Hastings Simulated Annealing acceptance probability `min 1 (exp ((J θ' - J θ) / T))`
for maximizing `J : Θ → ℝ` at temperature `T > 0`. -/
noncomputable def saAcceptanceProb {Θ : Type*} (J : Θ → ℝ) (T : ℝ) (θ θ' : Θ) : ℝ :=
  min 1 (Real.exp ((J θ' - J θ) / T))

/-- Definitional unfolding of `saAcceptanceProb`. -/
theorem saAcceptanceProb_def {Θ : Type*} (J : Θ → ℝ) (T : ℝ) (θ θ' : Θ) :
    saAcceptanceProb J T θ θ' = min 1 (Real.exp ((J θ' - J θ) / T)) := rfl

/-- Evaluation formula for `saAcceptanceProb`. -/
@[simp, grind =]
theorem saAcceptanceProb_apply {Θ : Type*} (J : Θ → ℝ) (T : ℝ) (θ θ' : Θ) :
    saAcceptanceProb J T θ θ' = min 1 (Real.exp ((J θ' - J θ) / T)) := rfl

/-- For any temperature `T : ℝ`, the Metropolis acceptance probability is strictly positive. -/
theorem saAcceptanceProb_pos {Θ : Type*} (J : Θ → ℝ) (T : ℝ) (θ θ' : Θ) :
    0 < saAcceptanceProb J T θ θ' :=
  lt_min zero_lt_one (Real.exp_pos _)

/-- The Metropolis acceptance probability is always at most `1`. -/
theorem saAcceptanceProb_le_one {Θ : Type*} (J : Θ → ℝ) (T : ℝ) (θ θ' : Θ) :
    saAcceptanceProb J T θ θ' ≤ 1 :=
  min_le_left _ _

/-- At temperature `T > 0`, a move `θ ↦ θ'` is accepted with probability `1` if and only if
`J θ ≤ J θ'` (non-decreasing objective value). -/
theorem saAcceptanceProb_eq_one_iff {Θ : Type*} (J : Θ → ℝ) {T : ℝ} (hT : 0 < T) (θ θ' : Θ) :
    saAcceptanceProb J T θ θ' = 1 ↔ J θ ≤ J θ' := by
  rw [saAcceptanceProb_apply, min_eq_left_iff, Real.one_le_exp_iff, le_div_iff₀ hT, zero_mul,
    sub_nonneg]

/-- For downhill moves (`J θ' ≤ J θ`), the acceptance probability is monotonically non-decreasing in
temperature `T > 0`. -/
theorem saAcceptanceProb_mono_temp {Θ : Type*} (J : Θ → ℝ) {θ θ' : Θ} (hle : J θ' ≤ J θ)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    saAcceptanceProb J T₁ θ θ' ≤ saAcceptanceProb J T₂ θ θ' := by
  rw [saAcceptanceProb_apply, saAcceptanceProb_apply]
  refine min_le_min le_rfl (Real.exp_le_exp.mpr ?_)
  have hnonneg : 0 ≤ J θ - J θ' := sub_nonneg.mpr hle
  have hdiv : (J θ - J θ') / T₂ ≤ (J θ - J θ') / T₁ :=
    div_le_div_of_nonneg_left hnonneg hT₁ hT
  have h1 : (J θ' - J θ) / T₁ = -((J θ - J θ') / T₁) := by ring
  have h2 : (J θ' - J θ) / T₂ = -((J θ - J θ') / T₂) := by ring
  rw [h1, h2]
  exact neg_le_neg hdiv

private theorem tendsto_exp_div_nhdsGT_zero {d : ℝ} (hd : d < 0) :
    Tendsto (fun T : ℝ ↦ Real.exp (d / T)) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg hd tendsto_inv_nhdsGT_zero)
  simpa only [Function.comp_def, div_eq_mul_inv] using h

/-- For strictly downhill moves (`J θ' < J θ`), the acceptance probability vanishes as `T → 0⁺`. -/
theorem tendsto_saAcceptanceProb_zero_of_lt {Θ : Type*} (J : Θ → ℝ) {θ θ' : Θ}
    (hlt : J θ' < J θ) :
    Tendsto (fun T ↦ saAcceptanceProb J T θ θ') (𝓝[>] 0) (𝓝 0) := by
  have hneg : J θ' - J θ < 0 := sub_neg.mpr hlt
  refine (tendsto_exp_div_nhdsGT_zero hneg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  rw [saAcceptanceProb_apply,
    min_eq_right (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hneg.le hT.le))]

/-- Finite-state Metropolis–Hastings Simulated Annealing transition kernel `saKernel J q T θ θ'`
with proposal distribution `q` and temperature `T`. -/
noncomputable def saKernel {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (J : Θ → ℝ) (q : Θ → Θ → ℝ) (T : ℝ) (θ θ' : Θ) : ℝ :=
  if θ' = θ then
    1 - ∑ y ∈ Finset.univ.erase θ, q θ y * saAcceptanceProb J T θ y
  else
    q θ θ' * saAcceptanceProb J T θ θ'

/-- Definitional unfolding of `saKernel`. -/
theorem saKernel_def {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (J : Θ → ℝ) (q : Θ → Θ → ℝ) (T : ℝ) (θ θ' : Θ) :
    saKernel J q T θ θ' =
      if θ' = θ then
        1 - ∑ y ∈ Finset.univ.erase θ, q θ y * saAcceptanceProb J T θ y
      else
        q θ θ' * saAcceptanceProb J T θ θ' := rfl

/-- Self-transition probability of `saKernel`. -/
theorem saKernel_apply_self {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (J : Θ → ℝ) (q : Θ → Θ → ℝ) (T : ℝ) (θ : Θ) :
    saKernel J q T θ θ = 1 - ∑ y ∈ Finset.univ.erase θ, q θ y * saAcceptanceProb J T θ y := by
  rw [saKernel_def]; simp only [↓reduceIte]

/-- Off-diagonal transition probability of `saKernel`. -/
theorem saKernel_apply_ne {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (J : Θ → ℝ) (q : Θ → Θ → ℝ) (T : ℝ) {θ θ' : Θ} (hne : θ' ≠ θ) :
    saKernel J q T θ θ' = q θ θ' * saAcceptanceProb J T θ θ' := by
  rw [saKernel_def]; simp only [hne, ↓reduceIte]

/-- Non-negativity of the Metropolis–Hastings Simulated Annealing transition kernel for any
stochastic proposal `q`. -/
theorem saKernel_nonneg {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (J : Θ → ℝ) (q : Θ → Θ → ℝ) (T : ℝ)
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_sum : ∀ x, ∑ y, q x y = 1) (θ θ' : Θ) :
    0 ≤ saKernel J q T θ θ' := by
  by_cases h : θ' = θ
  · subst θ'
    rw [saKernel_apply_self, sub_nonneg]
    calc ∑ y ∈ Finset.univ.erase θ, q θ y * saAcceptanceProb J T θ y
        ≤ ∑ y ∈ Finset.univ.erase θ, q θ y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hq_nonneg θ y)
            (saAcceptanceProb_le_one J T θ y)
      _ ≤ q θ θ + ∑ y ∈ Finset.univ.erase θ, q θ y := le_add_of_nonneg_left (hq_nonneg θ θ)
      _ = ∑ y ∈ Finset.univ, q θ y := Finset.add_sum_erase Finset.univ (q θ) (Finset.mem_univ θ)
      _ = 1 := hq_sum θ
  · rw [saKernel_apply_ne J q T h]
    exact mul_nonneg (hq_nonneg θ θ') (saAcceptanceProb_pos J T θ θ').le

/-- Row-stochasticity of the Metropolis–Hastings Simulated Annealing transition kernel. -/
theorem sum_saKernel_eq_one {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (J : Θ → ℝ) (q : Θ → Θ → ℝ) (T : ℝ) (θ : Θ) :
    ∑ θ', saKernel J q T θ θ' = 1 := by
  rw [← Finset.add_sum_erase Finset.univ (fun θ' ↦ saKernel J q T θ θ') (Finset.mem_univ θ),
    saKernel_apply_self]
  have hrest : ∑ θ' ∈ Finset.univ.erase θ, saKernel J q T θ θ' =
      ∑ y ∈ Finset.univ.erase θ, q θ y * saAcceptanceProb J T θ y :=
    Finset.sum_congr rfl fun y hy ↦ saKernel_apply_ne J q T (Finset.ne_of_mem_erase hy)
  rw [hrest, sub_add_cancel]

/-- Detailed balance of `saKernel` with respect to the unnormalized Boltzmann weights
`exp (J θ / T)` for any symmetric proposal `q`. -/
theorem saKernel_detailedBalance {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (J : Θ → ℝ) (q : Θ → Θ → ℝ) (T : ℝ)
    (hq_symm : ∀ x y, q x y = q y x) (θ θ' : Θ) :
    Real.exp (J θ / T) * saKernel J q T θ θ' =
      Real.exp (J θ' / T) * saKernel J q T θ' θ := by
  by_cases h : θ' = θ
  · subst θ'; rfl
  · rw [saKernel_apply_ne J q T h, saKernel_apply_ne J q T (Ne.symm h)]
    have hmin : ∀ a b : Θ, Real.exp (J a / T) * saAcceptanceProb J T a b =
        min (Real.exp (J a / T)) (Real.exp (J b / T)) := fun a b ↦ by
      rw [saAcceptanceProb_apply, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one,
        ← Real.exp_add]
      congr 1; ring_nf
    calc Real.exp (J θ / T) * (q θ θ' * saAcceptanceProb J T θ θ')
        = q θ θ' * (Real.exp (J θ / T) * saAcceptanceProb J T θ θ') := by ring
      _ = q θ θ' * min (Real.exp (J θ / T)) (Real.exp (J θ' / T)) := by rw [hmin θ θ']
      _ = q θ' θ * min (Real.exp (J θ' / T)) (Real.exp (J θ / T)) := by
        rw [hq_symm θ θ', min_comm]
      _ = q θ' θ * (Real.exp (J θ' / T) * saAcceptanceProb J T θ' θ) := by rw [hmin θ' θ]
      _ = Real.exp (J θ' / T) * (q θ' θ * saAcceptanceProb J T θ' θ) := by ring

/-- Stationary Boltzmann-Gibbs probability distribution `exp (J θ / T) / ∑ y, exp (J y / T)` at
temperature `T`. -/
noncomputable def boltzmannProb {Θ : Type*} [Fintype Θ]
    (J : Θ → ℝ) (T : ℝ) (θ : Θ) : ℝ :=
  Real.exp (J θ / T) / ∑ y, Real.exp (J y / T)

/-- Definitional unfolding of `boltzmannProb`. -/
theorem boltzmannProb_def {Θ : Type*} [Fintype Θ]
    (J : Θ → ℝ) (T : ℝ) (θ : Θ) :
    boltzmannProb J T θ = Real.exp (J θ / T) / ∑ y, Real.exp (J y / T) := rfl

/-- Evaluation formula for `boltzmannProb`. -/
@[simp, grind =]
theorem boltzmannProb_apply {Θ : Type*} [Fintype Θ]
    (J : Θ → ℝ) (T : ℝ) (θ : Θ) :
    boltzmannProb J T θ = Real.exp (J θ / T) / ∑ y, Real.exp (J y / T) := rfl

/-- Stationarity of the Boltzmann-Gibbs distribution under `saKernel` for any symmetric proposal
`q`. -/
theorem boltzmannProb_stationary {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (J : Θ → ℝ) (q : Θ → Θ → ℝ) (T : ℝ)
    (hq_symm : ∀ x y, q x y = q y x) (θ' : Θ) :
    ∑ θ, boltzmannProb J T θ * saKernel J q T θ θ' = boltzmannProb J T θ' := by
  simp only [boltzmannProb_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  have hdb : ∑ θ, Real.exp (J θ / T) * saKernel J q T θ θ' =
      ∑ θ, Real.exp (J θ' / T) * saKernel J q T θ' θ :=
    Finset.sum_congr rfl fun θ _ ↦ saKernel_detailedBalance J q T hq_symm θ θ'
  rw [hdb, ← Finset.mul_sum, sum_saKernel_eq_one, mul_one]

/-- Every strictly suboptimal state (`∃ θMax, J θ < J θMax`) has Boltzmann probability tending to
`0` in the zero-temperature limit `T → 0⁺`. -/
theorem tendsto_boltzmannProb_zero_of_not_max {Θ : Type*} [Fintype Θ]
    (J : Θ → ℝ) {θ : Θ} (hnot : ∃ θMax, J θ < J θMax) :
    Tendsto (fun T ↦ boltzmannProb J T θ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨θMax, hlt⟩ := hnot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_div_nhdsGT_zero (sub_neg.mpr hlt))
    (Filter.Eventually.of_forall fun T ↦ div_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun y _ ↦ (Real.exp_pos _).le))
    (Filter.Eventually.of_forall fun T ↦ ?_)
  rw [boltzmannProb_apply]
  have hZ : Real.exp (J θMax / T) ≤ ∑ y, Real.exp (J y / T) :=
    Finset.single_le_sum (f := fun y ↦ Real.exp (J y / T))
      (fun y _ ↦ (Real.exp_pos _).le) (Finset.mem_univ θMax)
  calc Real.exp (J θ / T) / ∑ y, Real.exp (J y / T)
      ≤ Real.exp (J θ / T) / Real.exp (J θMax / T) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ
    _ = Real.exp ((J θ - J θMax) / T) := by rw [← Real.exp_sub]; congr 1; ring

/-- On any nonempty finite state space `Θ`, the total Boltzmann probability mass of the global
maximizer set `{θ | ∀ y, J y ≤ J θ}` converges to `1` as `T → 0⁺`. -/
theorem tendsto_boltzmannProb_maxSet_one {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (J : Θ → ℝ) :
    Tendsto
      (fun T ↦ ∑ θ ∈ Finset.univ.filter (fun θ ↦ ∀ y, J y ≤ J θ), boltzmannProb J T θ)
      (𝓝[>] 0) (𝓝 1) := by
  classical
  let maxSet : Finset Θ := Finset.univ.filter (fun θ ↦ ∀ y, J y ≤ J θ)
  let nonMaxSet : Finset Θ := Finset.univ.filter (fun θ ↦ ¬ ∀ y, J y ≤ J θ)
  have hsum_one : ∀ T : ℝ,
      (∑ θ ∈ maxSet, boltzmannProb J T θ) + (∑ θ ∈ nonMaxSet, boltzmannProb J T θ) = 1 := by
    intro T
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ ↦ ∀ y, J y ≤ J θ)]
    simp only [boltzmannProb_apply, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun y _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hsum : ∀ s : Finset Θ, (∀ θ ∈ s, ¬ ∀ y, J y ≤ J θ) →
      Tendsto (fun T ↦ ∑ θ ∈ s, boltzmannProb J T θ) (𝓝[>] 0) (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | insert a s ha ih =>
      intro hs
      have hnot := hs a (Finset.mem_insert_self a s)
      push Not at hnot
      have hadd := (tendsto_boltzmannProb_zero_of_not_max J hnot).add
        (ih fun θ hθ ↦ hs θ (Finset.mem_insert_of_mem hθ))
      rw [add_zero] at hadd
      exact hadd.congr fun T ↦ (Finset.sum_insert ha).symm
  have hsub : Tendsto (fun T ↦ 1 - ∑ θ ∈ nonMaxSet, boltzmannProb J T θ) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (hsum nonMaxSet fun θ hθ ↦ (Finset.mem_filter.mp hθ).2)
  exact hsub.congr fun T ↦ by linarith [hsum_one T]

/-- Five-point parameter search space on the Rennes Day 1 crowd combining the four suboptimal
Nelder–Mead simplex vertices around `(0, 100, π / 2)` (`squareObjective = 0`) and the
bisector-normal global maximizer `(degToRad 90, 2, 0)` (`squareObjective = 2`). -/
noncomputable def rennesSearchGrid (k : Fin 5) : ℝ × ℝ × ℝ :=
  match k with
  | 0 => (0, 100, π / 2)
  | 1 => (1 / 1000, 100, π / 2)
  | 2 => (0, 100 + 1 / 1000, π / 2)
  | 3 => (0, 100, π / 2 + 1 / 1000)
  | 4 => (degToRad 90, 2, 0)

/-- Definitional unfolding of `rennesSearchGrid`. -/
theorem rennesSearchGrid_def (k : Fin 5) :
    rennesSearchGrid k =
      match k with
      | 0 => (0, 100, π / 2)
      | 1 => (1 / 1000, 100, π / 2)
      | 2 => (0, 100 + 1 / 1000, π / 2)
      | 3 => (0, 100, π / 2 + 1 / 1000)
      | 4 => (degToRad 90, 2, 0) := rfl

@[simp, grind =]
theorem rennesSearchGrid_zero : rennesSearchGrid 0 = (0, 100, π / 2) := rfl

@[simp, grind =]
theorem rennesSearchGrid_four : rennesSearchGrid 4 = (degToRad 90, 2, 0) := rfl

private theorem rennesSearchGrid_eval (k : Fin 5) :
    waveObjectiveSquare rennesDay1Group1 rennesDay1Group2 (rennesSearchGrid k) =
      if (k : ℕ) < 4 then 0 else 2 := by
  have hball : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 < (1 / 100 : ℝ) ^ 2 →
      waveObjectiveSquare rennesDay1Group1 rennesDay1Group2 (a, 100 + b, π / 2 + c) = 0 := by
    intro a b c hsq
    have h := squareObjective_rennesDay1_suboptimalBall
      (coord_mem_suboptimalBall (x := !₂[a, 100 + b, π / 2 + c]) rfl rfl rfl hsq)
    rw [waveObjectiveSquare_apply]
    exact h
  fin_cases k
  · rw [ite_eq_left (by decide), rennesSearchGrid_def]
    simpa only [add_zero] using hball 0 0 0 (by norm_num)
  · rw [ite_eq_left (by decide), rennesSearchGrid_def]
    simpa only [add_zero] using hball (1 / 1000) 0 0 (by norm_num)
  · rw [ite_eq_left (by decide), rennesSearchGrid_def]
    simpa only [add_zero] using hball 0 (1 / 1000) 0 (by norm_num)
  · rw [ite_eq_left (by decide), rennesSearchGrid_def]
    simpa only [add_zero] using hball 0 0 (1 / 1000) (by norm_num)
  · rw [ite_eq_right (by decide), rennesSearchGrid_def]
    simpa only [waveObjectiveSquare_apply] using squareObjective_rennesDay1

/-- Concrete Simulated Annealing escape witness on `(rennesDay1Group1, rennesDay1Group2)`: under the
uniform symmetric Markov proposal `q i j = 1 / 5` on `rennesSearchGrid`, the suboptimal state
`rennesSearchGrid 0 = (0, 100, π / 2)` has `squareObjective = 0 < 2`, the bisector-normal state
`rennesSearchGrid 4 = (degToRad 90, 2, 0)` achieves the global maximum `squareObjective = 2`, the
transition probability `saKernel J q T 0 4 = 1 / 5` is strictly positive for every `T > 0`, and
the Boltzmann probability at index `4` converges to `1` as `T → 0⁺`. -/
theorem rennesSAEscapeWitness :
    let J : Fin 5 → ℝ :=
      fun k ↦ waveObjectiveSquare rennesDay1Group1 rennesDay1Group2 (rennesSearchGrid k)
    let q : Fin 5 → Fin 5 → ℝ := fun _ _ ↦ 1 / 5
    (∀ i j, 0 ≤ q i j) ∧
    (∀ i j, q i j = q j i) ∧
    (∀ i, ∑ j, q i j = 1) ∧
    J 0 = 0 ∧
    J 0 < 2 ∧
    J 4 = 2 ∧
    (∀ T : ℝ, 0 < T → 0 < saKernel J q T 0 4) ∧
    Tendsto (fun T ↦ boltzmannProb J T 4) (𝓝[>] 0) (𝓝 1) := by
  classical
  dsimp only
  set J : Fin 5 → ℝ :=
    fun k ↦ waveObjectiveSquare rennesDay1Group1 rennesDay1Group2 (rennesSearchGrid k)
  set q : Fin 5 → Fin 5 → ℝ := fun _ _ ↦ 1 / 5
  have hJ0 : J 0 = 0 := by simp [J, rennesSearchGrid_eval]
  have hJ4 : J 4 = 2 := by simp [J, rennesSearchGrid_eval]
  refine ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ rfl, fun _ ↦ by norm_num,
    hJ0, by linarith, hJ4, ?_, ?_⟩
  · intro T _hT
    rw [saKernel_apply_ne J q T (by decide : (4 : Fin 5) ≠ 0)]
    exact mul_pos (by norm_num) (saAcceptanceProb_pos J T 0 4)
  · refine (tendsto_boltzmannProb_maxSet_one J).congr fun T ↦ ?_
    rw [Finset.sum_eq_single 4]
    · intro k hk hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hle := hk 4
      simp only [J, rennesSearchGrid_eval] at hle
      fin_cases k <;> simp at hne hle <;> norm_num at hle
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro y
      simp only [J, rennesSearchGrid_eval]
      fin_cases y <;> norm_num

end Papers.arxiv_2404_16410
