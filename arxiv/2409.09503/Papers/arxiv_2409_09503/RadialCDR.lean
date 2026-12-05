module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "A class of exactly solvable
   Convection-Diffusion-Reaction equations in similarity form with intrinsic supersymmetry",
   arXiv:2409.09503 (v1), https://arxiv.org/abs/2409.09503v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09503.RadialOscillator
public import Papers.arxiv_2409_09503.Similarity
public import Papers.arxiv_2409_09503.Supersymmetry

import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial Oscillator Shape-Invariant Hierarchy, CDR Solutions, and Benchmark

This module instantiates `ShapeInvariantSystem` on the radial harmonic oscillator family
`(ω, ℓ) ∈ (0, ∞) × (0, ∞)`, proves the `s`-step hierarchy identities, specializes the exact SUSY
CDR construction and parameter-interchange symmetry to the radial oscillator, formalizes the
Section 5.3 Fig. 1 / Fig. 2 benchmark solutions, and establishes joint non-vacuity of all
hypotheses.

## Main declarations

* `Papers.arxiv_2409_09503.radialWavefun_nontrivial`: non-vanishing on `(0, ∞)` of every radial
  oscillator wavefunction, deduced from `L²` normalization.
* `Papers.arxiv_2409_09503.radialShapeInvariantSystem`: shape-invariant system instance on
  `Ioi (0 : ℝ) × Ioi (0 : ℝ)` with shift `(ω, ℓ) ↦ (ω, ℓ + 1)` and constant remainder `2 ω`.
* `Papers.arxiv_2409_09503.radialShapeInvariantSystem_step_iterate`,
  `Papers.arxiv_2409_09503.radialShapeInvariantSystem_susyPotential_eq`,
  `Papers.arxiv_2409_09503.radialShapeInvariantSystem_susyState_eq`,
  `Papers.arxiv_2409_09503.radialShapeInvariantSystem_susyEnergy_eq`,
  `Papers.arxiv_2409_09503.radialShapeInvariantSystem_energy_eq_iff`: closed forms for the
  `s`-step radial SUSY chain and energy-matching constraint `n' + s' = n + s`.
* `Papers.arxiv_2409_09503.radial_cdr_satisfiesCDROn`: exact radial-oscillator CDR solution for
  all `α`, `ω > 0`, `ℓ > 0`, `n + s = n' + s'`, and constants `A, B`.
* `Papers.arxiv_2409_09503.radial_benchmark_fig1_satisfiesCDROn`,
  `Papers.arxiv_2409_09503.radial_benchmark_fig2_satisfiesCDROn`,
  `Papers.arxiv_2409_09503.radial_benchmark_fig1_fig2_symm`: Section 5.3 Fig. 1 and Fig. 2
  solutions and interchange identities.
* `Papers.arxiv_2409_09503.radial_joint_nonvacuity`: simultaneous witness checking all standing
  hypotheses, PDE validity, `L²` unit norm, and nontriviality of `P`, `D`, and `R`.

## Source correspondence

* `SUSY_similarCDR_arX.tex` (`arXiv:2409.09503v1`):
  - Subsection 5.3, Eq.,, Fig. 1, Fig. 2:
    `radialShapeInvariantSystem`, `radialShapeInvariantSystem_susyPotential_eq`,
    `radial_cdr_satisfiesCDROn`, `radial_benchmark_fig1_satisfiesCDROn`,
    `radial_benchmark_fig2_satisfiesCDROn`, `radial_benchmark_fig1_fig2_symm`.
-/

public section

namespace Papers.arxiv_2409_09503

open Set MeasureTheory

/-! ### Section 1: Nontriviality and `ShapeInvariantSystem` Instance -/

/-- Every radial oscillator eigenfunction is not identically zero on `(0, ∞)`, by `L²` unit
normalization. -/
theorem radialWavefun_nontrivial {ω ℓ : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) (n : ℕ) :
    ∃ x ∈ Ioi (0 : ℝ), radialWavefun ω ℓ n x ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : ∫ x in Ioi (0 : ℝ), radialWavefun ω ℓ n x * radialWavefun ω ℓ n x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [h x hx, mul_zero]
  have hone := radialWavefun_orthonormal hω hℓ n n
  simp only [ite_true] at hone
  linarith

private lemma simVar_mem_Ioi (α : ℝ) {x t : ℝ} (hx : x ∈ Ioi (0 : ℝ)) (ht : t ∈ Ioi (0 : ℝ)) :
    simVar α x t ∈ Ioi (0 : ℝ) := by
  change 0 < x * t ^ (-α)
  have hx' : 0 < x := hx
  have ht' : 0 < t := ht
  positivity

/-- The radial harmonic oscillator realized as a `ShapeInvariantSystem` over positive parameter
pairs `(ω, ℓ) ∈ (0, ∞) × (0, ∞)` with additive shift `δ = (0, 1)` and remainder `R(ω, ℓ) = 2ω`.
-/
@[expose] noncomputable def radialShapeInvariantSystem :
    ShapeInvariantSystem (Ioi (0 : ℝ) × Ioi (0 : ℝ)) where
  I := Ioi (0 : ℝ)
  isOpen_I := isOpen_Ioi
  V₀ a x := radialPotential (a.1 : ℝ) (a.2 : ℝ) x
  step a := (a.1, ⟨(a.2 : ℝ) + 1, by
    change 0 < (a.2 : ℝ) + 1
    linarith [show (0 : ℝ) < (a.2 : ℝ) from a.2.2]⟩)
  R a := 2 * (a.1 : ℝ)
  E₀ a n := radialEnergy (a.1 : ℝ) n
  u₀ a n x := radialWavefun (a.1 : ℝ) (a.2 : ℝ) n x
  contDiff_u₀ a n := radialWavefun_contDiffOn a.1.2 n
  sol_u₀ a n := radialWavefun_isSchrodingerSolOn a.1.2 n
  ground_ne_zero a _ hx := (radialWavefun_ground_pos a.1.2 a.2.2 hx).ne'
  shapeInvariant a _ hx := radialPotential_darboux a.1.2 a.2.2 hx
  ladder a n :=
    ⟨-Real.sqrt (2 * (a.1 : ℝ) * (n + 1)),
      neg_ne_zero.mpr (Real.sqrt_pos.mpr
        (by have := a.1.2; change 0 < (a.1 : ℝ) at this; positivity)).ne',
      fun _ hx ↦ radialWavefun_intertwine a.1.2 a.2.2 n hx⟩
  nontrivial_u₀ a n := radialWavefun_nontrivial a.1.2 a.2.2 n

@[simp]
lemma radialShapeInvariantSystem_I : radialShapeInvariantSystem.I = Ioi (0 : ℝ) := rfl

@[simp]
lemma radialShapeInvariantSystem_V₀ (a : Ioi (0 : ℝ) × Ioi (0 : ℝ)) (x : ℝ) :
    radialShapeInvariantSystem.V₀ a x = radialPotential (a.1 : ℝ) (a.2 : ℝ) x := rfl

@[simp]
lemma radialShapeInvariantSystem_step_fst (a : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    (radialShapeInvariantSystem.step a).1 = a.1 := rfl

@[simp]
lemma radialShapeInvariantSystem_step_snd (a : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    ((radialShapeInvariantSystem.step a).2 : ℝ) = (a.2 : ℝ) + 1 := rfl

@[simp]
lemma radialShapeInvariantSystem_R (a : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    radialShapeInvariantSystem.R a = 2 * (a.1 : ℝ) := rfl

@[simp]
lemma radialShapeInvariantSystem_E₀ (a : Ioi (0 : ℝ) × Ioi (0 : ℝ)) (n : ℕ) :
    radialShapeInvariantSystem.E₀ a n = radialEnergy (a.1 : ℝ) n := rfl

@[simp]
lemma radialShapeInvariantSystem_u₀ (a : Ioi (0 : ℝ) × Ioi (0 : ℝ)) (n : ℕ) (x : ℝ) :
    radialShapeInvariantSystem.u₀ a n x = radialWavefun (a.1 : ℝ) (a.2 : ℝ) n x := rfl

/-! ### Section 2: `s`-Step Hierarchy Identities and Radial CDR Theorem -/

/-- Closed form for `s`-fold parameter stepping `aₛ = (ω, ℓ + s)` of the radial oscillator. -/
theorem radialShapeInvariantSystem_step_iterate (a₀ : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    ∀ s : ℕ,
      (radialShapeInvariantSystem.step^[s] a₀).1 = a₀.1 ∧
      ((radialShapeInvariantSystem.step^[s] a₀).2 : ℝ) = (a₀.2 : ℝ) + s
  | 0 => by simp
  | s + 1 => by
    obtain ⟨h1, h2⟩ := radialShapeInvariantSystem_step_iterate a₀ s
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · rw [radialShapeInvariantSystem_step_fst, h1]
    · rw [radialShapeInvariantSystem_step_snd, h2]
      push_cast
      ring

/-- Closed form for the `s`-step radial SUSY potential:
`Vₛ(x; ω, ℓ) = V₀(x; ω, ℓ + s) + 2 s ω`. -/
theorem radialShapeInvariantSystem_susyPotential_eq (a₀ : Ioi (0 : ℝ) × Ioi (0 : ℝ)) (s : ℕ)
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    radialShapeInvariantSystem.susyPotential a₀ s x =
      radialPotential (a₀.1 : ℝ) ((a₀.2 : ℝ) + s) x + 2 * (s : ℝ) * (a₀.1 : ℝ) := by
  rw [radialShapeInvariantSystem.susyPotential_eq a₀ s x hx]
  obtain ⟨h1, h2⟩ := radialShapeInvariantSystem_step_iterate a₀ s
  have hsum : ∑ k ∈ Finset.range s,
      radialShapeInvariantSystem.R (radialShapeInvariantSystem.step^[k] a₀) =
      2 * (s : ℝ) * (a₀.1 : ℝ) := by
    have hcon : ∀ k ∈ Finset.range s,
        radialShapeInvariantSystem.R (radialShapeInvariantSystem.step^[k] a₀) = 2 * (a₀.1 : ℝ) := by
      intro k _
      rw [radialShapeInvariantSystem_R, (radialShapeInvariantSystem_step_iterate a₀ k).1]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [radialShapeInvariantSystem_V₀, h1, h2, hsum]

/-- Closed form for the `s`-step radial SUSY eigenfunction `uₙ^(s)(x; ω, ℓ) = uₙ^(0)(x; ω, ℓ + s)`.
-/
theorem radialShapeInvariantSystem_susyState_eq (a₀ : Ioi (0 : ℝ) × Ioi (0 : ℝ)) (s n : ℕ) :
    radialShapeInvariantSystem.susyState a₀ s n =
      radialWavefun (a₀.1 : ℝ) ((a₀.2 : ℝ) + s) n := by
  ext x
  obtain ⟨h1, h2⟩ := radialShapeInvariantSystem_step_iterate a₀ s
  rw [ShapeInvariantSystem.susyState_apply, radialShapeInvariantSystem_u₀, h1, h2]

/-- Closed form for the `s`-step radial SUSY energy `Eₙ^(s)(ω, ℓ) = 2 (n + s) ω`. -/
theorem radialShapeInvariantSystem_susyEnergy_eq (a₀ : Ioi (0 : ℝ) × Ioi (0 : ℝ)) (s n : ℕ) :
    radialShapeInvariantSystem.susyEnergy a₀ s n = 2 * ((n + s : ℕ) : ℝ) * (a₀.1 : ℝ) := by
  rw [radialShapeInvariantSystem.susyEnergy_eq a₀ s n, radialShapeInvariantSystem_E₀,
    radialEnergy_apply]

/-- Energy matching `Eₙ^(s) = Eₙ'^(s')` for the radial oscillator holds iff `n' + s' = n + s`. -/
theorem radialShapeInvariantSystem_energy_eq_iff (a₀ : Ioi (0 : ℝ) × Ioi (0 : ℝ))
    (n s n' s' : ℕ) :
    radialShapeInvariantSystem.E₀ a₀ (n + s) = radialShapeInvariantSystem.E₀ a₀ (n' + s') ↔
      n' + s' = n + s := by
  refine radialShapeInvariantSystem.energy_eq_iff_add_eq ?_ n s n' s'
  intro m₁ m₂ hm
  simp only [radialShapeInvariantSystem_E₀, radialEnergy_apply]
  have hω : (0 : ℝ) < (a₀.1 : ℝ) := a₀.1.2
  have hm' : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  nlinarith

private lemma satisfiesCDROn_congr_reaction {U : Set ℝ} {P C D R₁ R₂ : ℝ → ℝ → ℝ}
    (h1 : SatisfiesCDROn U P C D R₁)
    (heq : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), R₁ x t = R₂ x t) :
    SatisfiesCDROn U P C D R₂ := by
  intro x hx t ht
  obtain ⟨hd1, hd2, hd3, hd4, hpde⟩ := h1 x hx t ht
  refine ⟨hd1, hd2, hd3, hd4, ?_⟩
  rw [← heq x hx t ht]
  exact hpde

/-- **Radial-oscillator exact SUSY CDR solution**: for all `α : ℝ`, `ω > 0`, `ℓ > 0`,
`n, s, n', s' : ℕ` with `n + s = n' + s'`, and constants `A, B : ℝ`, the radial similarity fields
with `uL = uₙ^(0)(·; ω, ℓ + s)`, `uR = uₙ'^(0)(·; ω, ℓ + s')`,
`VL(z) = V₀(z; ω, ℓ + s) + 2 s ω`, and `VR(z) = V₀(z; ω, ℓ + s') + 2 s' ω` solve the 1D CDR PDE on
`(0, ∞) × (0, ∞)`. -/
theorem radial_cdr_satisfiesCDROn (α : ℝ) {ω ℓ : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ)
    (n s n' s' : ℕ) (hns : n + s = n' + s') (A B : ℝ) :
    let uL := radialWavefun ω (ℓ + s) n
    let uR := radialWavefun ω (ℓ + s') n'
    let VL := fun z ↦ radialPotential ω (ℓ + s) z + 2 * (s : ℝ) * ω
    let VR := fun z ↦ radialPotential ω (ℓ + s') z + 2 * (s' : ℝ) * ω
    SatisfiesCDROn (Ioi (0 : ℝ))
      (fun x t ↦ A * t ^ (-α) * uL (simVar α x t))
      (fun x t ↦ t ^ (α - 1) * (2 * B * deriv uR (simVar α x t) + α * simVar α x t))
      (fun x t ↦ B * t ^ (2 * α - 1) * uR (simVar α x t))
      (fun x t ↦ A * B * t ^ (-(α + 1)) * (VR (simVar α x t) - VL (simVar α x t)) *
        uR (simVar α x t) * uL (simVar α x t)) := by
  intro uL uR VL VR
  let a₀ : Ioi (0 : ℝ) × Ioi (0 : ℝ) := (⟨ω, hω⟩, ⟨ℓ, hℓ⟩)
  have hE : radialShapeInvariantSystem.E₀ a₀ (n + s) =
      radialShapeInvariantSystem.E₀ a₀ (n' + s') := by
    rw [radialShapeInvariantSystem_energy_eq_iff, hns]
  have hmap : ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
      simVar α x t ∈ radialShapeInvariantSystem.I := by
    intro x hx t ht
    rw [radialShapeInvariantSystem_I]
    exact simVar_mem_Ioi α hx ht
  have hCDR := radialShapeInvariantSystem.cdr_satisfiesCDROn isOpen_Ioi α a₀ n s n' s' A B hE hmap
  have huL : radialShapeInvariantSystem.susyState a₀ s n = uL :=
    radialShapeInvariantSystem_susyState_eq a₀ s n
  have huR : radialShapeInvariantSystem.susyState a₀ s' n' = uR :=
    radialShapeInvariantSystem_susyState_eq a₀ s' n'
  rw [huL, huR] at hCDR
  refine satisfiesCDROn_congr_reaction hCDR fun x hx t ht ↦ ?_
  have hz : simVar α x t ∈ Ioi (0 : ℝ) := simVar_mem_Ioi α hx ht
  have hVL := radialShapeInvariantSystem_susyPotential_eq a₀ s hz
  have hVR := radialShapeInvariantSystem_susyPotential_eq a₀ s' hz
  change A * B * t ^ (-(α + 1)) *
      (radialShapeInvariantSystem.susyPotential a₀ s' (simVar α x t) -
        radialShapeInvariantSystem.susyPotential a₀ s (simVar α x t)) *
      uR (simVar α x t) * uL (simVar α x t) =
    A * B * t ^ (-(α + 1)) * (VR (simVar α x t) - VL (simVar α x t)) *
      uR (simVar α x t) * uL (simVar α x t)
  rw [hVL, hVR]

/-! ### Section 3: Section 5.3 Fig. 1 and Fig. 2 Benchmark and Joint Non-Vacuity -/

/-- Section 5.3 Fig. 1 benchmark solution (`α = ω = ℓ = 1`, `(n, s, A) = (3, 1, 1)`,
`(n', s', B) = (1, 3, 3)`). -/
theorem radial_benchmark_fig1_satisfiesCDROn :
    let uL := radialWavefun 1 (1 + (1 : ℕ)) 3
    let uR := radialWavefun 1 (1 + (3 : ℕ)) 1
    let VL := fun z ↦ radialPotential 1 (1 + (1 : ℕ)) z + 2 * ((1 : ℕ) : ℝ) * 1
    let VR := fun z ↦ radialPotential 1 (1 + (3 : ℕ)) z + 2 * ((3 : ℕ) : ℝ) * 1
    SatisfiesCDROn (Ioi (0 : ℝ))
      (fun x t ↦ 1 * t ^ (-(1 : ℝ)) * uL (simVar 1 x t))
      (fun x t ↦ t ^ ((1 : ℝ) - 1) * (2 * 3 * deriv uR (simVar 1 x t) + 1 * simVar 1 x t))
      (fun x t ↦ 3 * t ^ (2 * (1 : ℝ) - 1) * uR (simVar 1 x t))
      (fun x t ↦ 1 * 3 * t ^ (-((1 : ℝ) + 1)) * (VR (simVar 1 x t) - VL (simVar 1 x t)) *
        uR (simVar 1 x t) * uL (simVar 1 x t)) :=
  radial_cdr_satisfiesCDROn 1 one_pos one_pos 3 1 1 3 rfl 1 3

/-- Section 5.3 Fig. 2 benchmark solution obtained by interchanging `(n, s, A) <-> (n', s', B)`
(`α = ω = ℓ = 1`, `(n, s, A) = (1, 3, 3)`, `(n', s', B) = (3, 1, 1)`). -/
theorem radial_benchmark_fig2_satisfiesCDROn :
    let uL := radialWavefun 1 (1 + (3 : ℕ)) 1
    let uR := radialWavefun 1 (1 + (1 : ℕ)) 3
    let VL := fun z ↦ radialPotential 1 (1 + (3 : ℕ)) z + 2 * ((3 : ℕ) : ℝ) * 1
    let VR := fun z ↦ radialPotential 1 (1 + (1 : ℕ)) z + 2 * ((1 : ℕ) : ℝ) * 1
    SatisfiesCDROn (Ioi (0 : ℝ))
      (fun x t ↦ 3 * t ^ (-(1 : ℝ)) * uL (simVar 1 x t))
      (fun x t ↦ t ^ ((1 : ℝ) - 1) * (2 * 1 * deriv uR (simVar 1 x t) + 1 * simVar 1 x t))
      (fun x t ↦ 1 * t ^ (2 * (1 : ℝ) - 1) * uR (simVar 1 x t))
      (fun x t ↦ 3 * 1 * t ^ (-((1 : ℝ) + 1)) * (VR (simVar 1 x t) - VL (simVar 1 x t)) *
        uR (simVar 1 x t) * uL (simVar 1 x t)) :=
  radial_cdr_satisfiesCDROn 1 one_pos one_pos 1 3 3 1 rfl 3 1

/-- Fig. 1 / Fig. 2 interchange scaling and reaction-negation identities (`SUSY_similarCDR_arX.tex`,
lines 312--313): `P` in Fig. 1 (Fig. 2) equals `t^(-2)` times `D` in Fig. 2 (Fig. 1), and `R` in
Fig. 2 is `-R` in Fig. 1. -/
theorem radial_benchmark_fig1_fig2_symm (x : ℝ) {t : ℝ} (ht : 0 < t) :
    let u1 := radialWavefun 1 (1 + (1 : ℕ)) 3
    let u2 := radialWavefun 1 (1 + (3 : ℕ)) 1
    let V1 := fun z ↦ radialPotential 1 (1 + (1 : ℕ)) z + 2 * ((1 : ℕ) : ℝ) * 1
    let V2 := fun z ↦ radialPotential 1 (1 + (3 : ℕ)) z + 2 * ((3 : ℕ) : ℝ) * 1
    let P1 := 1 * t ^ (-(1 : ℝ)) * u1 (simVar 1 x t)
    let D1 := 3 * t ^ (2 * (1 : ℝ) - 1) * u2 (simVar 1 x t)
    let R1 := 1 * 3 * t ^ (-((1 : ℝ) + 1)) * (V2 (simVar 1 x t) - V1 (simVar 1 x t)) *
      u2 (simVar 1 x t) * u1 (simVar 1 x t)
    let P2 := 3 * t ^ (-(1 : ℝ)) * u2 (simVar 1 x t)
    let D2 := 1 * t ^ (2 * (1 : ℝ) - 1) * u1 (simVar 1 x t)
    let R2 := 3 * 1 * t ^ (-((1 : ℝ) + 1)) * (V1 (simVar 1 x t) - V2 (simVar 1 x t)) *
      u1 (simVar 1 x t) * u2 (simVar 1 x t)
    P1 = t ^ (-(2 : ℝ)) * D2 ∧
    P2 = t ^ (-(2 : ℝ)) * D1 ∧
    R2 = -R1 := by
  intro u1 u2 V1 V2 P1 D1 R1 P2 D2 R2
  have hp : t ^ (-(2 : ℝ)) * t ^ (2 * (1 : ℝ) - 1) = t ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add ht]
    congr 1
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [P1, D2]
    calc 1 * t ^ (-(1 : ℝ)) * u1 (simVar 1 x t)
        = (t ^ (-(2 : ℝ)) * t ^ (2 * (1 : ℝ) - 1)) * u1 (simVar 1 x t) := by rw [hp, one_mul]
      _ = t ^ (-(2 : ℝ)) * (1 * t ^ (2 * (1 : ℝ) - 1) * u1 (simVar 1 x t)) := by ring
  · dsimp only [P2, D1]
    calc 3 * t ^ (-(1 : ℝ)) * u2 (simVar 1 x t)
        = 3 * (t ^ (-(2 : ℝ)) * t ^ (2 * (1 : ℝ) - 1)) * u2 (simVar 1 x t) := by rw [hp]
      _ = t ^ (-(2 : ℝ)) * (3 * t ^ (2 * (1 : ℝ) - 1) * u2 (simVar 1 x t)) := by ring
  · dsimp only [R1, R2]
    ring

private lemma genLaguerre_five_halves_three_eval :
    (Polynomial.genLaguerre ℝ (5 / 2 : ℝ) 3).eval (1 / 2 : ℝ) = 107 / 12 := by
  have h0 : (Polynomial.genLaguerre ℝ (5 / 2 : ℝ) 0).eval (1 / 2 : ℝ) = 1 := by
    rw [Polynomial.genLaguerre_zero, Polynomial.eval_one]
  have h1 : (Polynomial.genLaguerre ℝ (5 / 2 : ℝ) 1).eval (1 / 2 : ℝ) = 3 := by
    rw [Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have h2_poly := congrArg (Polynomial.eval (1 / 2 : ℝ))
    (Polynomial.genLaguerre_mul_add_two (K := ℝ) (5 / 2 : ℝ) 0)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Nat.cast_zero] at h2_poly
  have h2 : (Polynomial.genLaguerre ℝ (5 / 2 : ℝ) 2).eval (1 / 2 : ℝ) = 23 / 4 := by
    rw [h1, h0] at h2_poly
    linarith
  have h3_poly := congrArg (Polynomial.eval (1 / 2 : ℝ))
    (Polynomial.genLaguerre_mul_add_two (K := ℝ) (5 / 2 : ℝ) 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Nat.cast_one] at h3_poly
  rw [h2, h1] at h3_poly
  linarith

private lemma genLaguerre_nine_halves_one_eval :
    (Polynomial.genLaguerre ℝ (9 / 2 : ℝ) 1).eval (1 / 2 : ℝ) = 5 := by
  rw [Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  norm_num

/-- **Joint non-vacuity witness**: for the genuine Section 5.3 Fig. 1 / Fig. 2 radial oscillator
parameterization (`α = ω = ℓ = 1`, `(n, s, A) = (3, 1, 1)`, `(n', s', B) = (1, 3, 3)` on
`Ioi (0 : ℝ)`), all domain, ODE, `L²` normalization, PDE, and field-nontriviality hypotheses hold
simultaneously. -/
theorem radial_joint_nonvacuity :
    let u1 := radialWavefun 1 (1 + (1 : ℕ)) 3
    let u2 := radialWavefun 1 (1 + (3 : ℕ)) 1
    let V1 := fun z ↦ radialPotential 1 (1 + (1 : ℕ)) z + 2 * ((1 : ℕ) : ℝ) * 1
    let V2 := fun z ↦ radialPotential 1 (1 + (3 : ℕ)) z + 2 * ((3 : ℕ) : ℝ) * 1
    let P1 := fun x t ↦ 1 * t ^ (-(1 : ℝ)) * u1 (simVar 1 x t)
    let C1 := fun x t ↦ t ^ ((1 : ℝ) - 1) * (2 * 3 * deriv u2 (simVar 1 x t) + 1 * simVar 1 x t)
    let D1 := fun x t ↦ 3 * t ^ (2 * (1 : ℝ) - 1) * u2 (simVar 1 x t)
    let R1 := fun x t ↦ 1 * 3 * t ^ (-((1 : ℝ) + 1)) * (V2 (simVar 1 x t) - V1 (simVar 1 x t)) *
      u2 (simVar 1 x t) * u1 (simVar 1 x t)
    IsOpen (Ioi (0 : ℝ)) ∧
    (∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), simVar 1 x t ∈ Ioi (0 : ℝ)) ∧
    SatisfiesCDROn (Ioi (0 : ℝ)) P1 C1 D1 R1 ∧
    (∫ x in Ioi (0 : ℝ), u1 x * u1 x = 1) ∧
    (∫ x in Ioi (0 : ℝ), u2 x * u2 x = 1) ∧
    P1 1 1 ≠ 0 ∧ D1 1 1 ≠ 0 ∧ R1 1 1 ≠ 0 := by
  intro u1 u2 V1 V2 P1 C1 D1 R1
  have hN1 : radialNormConst 1 (1 + (1 : ℕ)) 3 ≠ 0 :=
    (radialNormConst_pos one_pos (by norm_num) 3).ne'
  have hN2 : radialNormConst 1 (1 + (3 : ℕ)) 1 ≠ 0 :=
    (radialNormConst_pos one_pos (by norm_num) 1).ne'
  have hz1 : simVar 1 1 1 = 1 := by simp [simVar_apply]
  have hy1 : 1 / 2 * (1 : ℝ) * 1 ^ 2 = 1 / 2 := by norm_num
  have hu1_pos : u1 1 ≠ 0 := by
    dsimp only [u1]
    rw [radialWavefun_apply, hy1]
    have hpow : ((1 / 2 : ℝ) ^ (((1 + ((1 : ℕ) : ℝ)) + 1) / 2)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hexp : Real.exp (-(1 / 2 : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
    have harg : (1 + ((1 : ℕ) : ℝ)) + 1 / 2 = 5 / 2 := by norm_num
    rw [harg, genLaguerre_five_halves_three_eval]
    exact mul_ne_zero hN1 (mul_ne_zero (mul_ne_zero hpow hexp) (by norm_num))
  have hu2_pos : u2 1 ≠ 0 := by
    dsimp only [u2]
    rw [radialWavefun_apply, hy1]
    have hpow : ((1 / 2 : ℝ) ^ (((1 + ((3 : ℕ) : ℝ)) + 1) / 2)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hexp : Real.exp (-(1 / 2 : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
    have harg : (1 + ((3 : ℕ) : ℝ)) + 1 / 2 = 9 / 2 := by norm_num
    rw [harg, genLaguerre_nine_halves_one_eval]
    exact mul_ne_zero hN2 (mul_ne_zero (mul_ne_zero hpow hexp) (by norm_num))
  have hP1 : P1 1 1 ≠ 0 := by
    dsimp only [P1]
    rw [hz1, one_mul, Real.one_rpow, one_mul]
    exact hu1_pos
  have hD1 : D1 1 1 ≠ 0 := by
    dsimp only [D1]
    rw [hz1, Real.one_rpow, mul_one]
    exact mul_ne_zero (by norm_num) hu2_pos
  have hR1 : R1 1 1 ≠ 0 := by
    dsimp only [R1]
    rw [hz1, Real.one_rpow, mul_one]
    have hV : V2 1 - V1 1 = 16 := by
      dsimp only [V1, V2]
      simp only [radialPotential_apply]
      norm_num
    rw [hV]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu2_pos) hu1_pos
  exact ⟨isOpen_Ioi, fun _ hx _ ht ↦ simVar_mem_Ioi 1 hx ht,
    radial_benchmark_fig1_satisfiesCDROn,
    by simpa [u1] using radialWavefun_orthonormal one_pos (by norm_num) 3 3,
    by simpa [u2] using radialWavefun_orthonormal one_pos (by norm_num) 1 1,
    hP1, hD1, hR1⟩

end Papers.arxiv_2409_09503

end
