module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rehana Naz, Willy Hereman, "Lie symmetries,
   closed-form solutions, and conservation laws of a constitutive equation modeling stress in
   elastic materials", arXiv:2409.15593 (v1), https://arxiv.org/abs/2409.15593v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15593.JetProlongation
public import Papers.arxiv_2409_15593.OptimalSystem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lie-Point Symmetry Determining Equations and Five-Dimensional Classification

Complete derivation and classification of the Lie-point symmetries of the constitutive
stress-displacement PDE system `σ_y - δ u_{tt} = 0` and `u_y - (1 / δ) σ (1 + σ²)^n = 0`
under standard Lean axioms.

## Main declarations

- `IsDeterminingSubsys`, `IsDeterminingSystem`, `IsDiffProlongedSymmetry`: ten-equation subsystem,
  full twelve-equation determining PDE system, and prolonged-locus invariance (`D_t E² = 0`).
- `isSecondProlongationSymmetry_iff_isDeterminingSystem`,
  `isDiffProlongedSymmetry_iff_isDeterminingSystem`: equivalence with prolongation invariance.
- `symmAnsatzG`, `isDeterminingSubsys_symmAnsatzG`, `exists_symmAnsatzG_of_isDeterminingSubsys`:
  general five-function solution family `G₁(y), G₂(t), G₃(y), G₄(y, t), G₅(y, t, u)`.
- `isDeterminingSystem_symmAnsatzG_iff`, `IsSimplifiedDetSystem`, `separation_of_symmAnsatzG`,
  `solve_simplifiedDetSystem`: reduced PDEs, separation for `n > 0`, and explicit solution.
- `isSecondProlongationSymmetry_toPointField`, `isSecondProlongationSymmetry_genX`,
  `isSecondProlongationSymmetry_iff_mem_symmAlgebra`, `isSecondProlongationSymmetry_nat_iff`:
  five-dimensional Lie symmetry classification `X ∈ SymmAlgebra` spanned by `X₁..X₅`.
- `isConstitutiveSolOn_transY`, `isConstitutiveSolOn_transT`, `isConstitutiveSolOn_shiftU`,
  `isConstitutiveSolOn_boostU`, `isConstitutiveSolOn_dilateX5`: one-parameter symmetry groups.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v1`), Section 2 (`\label{Lie-point-symm}`, lines 414–563).
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff

/-! ### 1. Determining PDE System and Equivalence with Prolongation Invariance -/

/-- First ten linear determining PDEs for the components `(ξ¹, ξ², η¹, η²)` of a point vector
field `X : (Fin 4 → ℝ) → (Fin 4 → ℝ)` (`0 ↦ y, 1 ↦ t, 2 ↦ σ, 3 ↦ u`). -/
def IsDeterminingSubsys (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  ∀ q : Fin 4 → ℝ,
    (partialCoord 1 (xi1 X) q = 0 ∧ partialCoord 2 (xi1 X) q = 0 ∧ partialCoord 3 (xi1 X) q = 0) ∧
    (partialCoord 0 (xi2 X) q = 0 ∧ partialCoord 2 (xi2 X) q = 0 ∧ partialCoord 3 (xi2 X) q = 0) ∧
    partialCoord 1 (partialCoord 1 (xi2 X)) q - 2 * partialCoord 1 (partialCoord 3 (eta2 X)) q =
      0 ∧
    (partialCoord 2 (eta2 X) q = 0 ∧ partialCoord 3 (partialCoord 3 (eta2 X)) q = 0) ∧
    2 * partialCoord 1 (xi2 X) q - partialCoord 0 (xi1 X) q + partialCoord 2 (eta1 X) q -
      partialCoord 3 (eta2 X) q = 0

/-- Unfolding characterization of `IsDeterminingSubsys`. -/
@[simp] theorem isDeterminingSubsys_iff {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} :
    IsDeterminingSubsys X ↔
      ∀ q : Fin 4 → ℝ,
        (partialCoord 1 (xi1 X) q = 0 ∧ partialCoord 2 (xi1 X) q = 0 ∧
          partialCoord 3 (xi1 X) q = 0) ∧
        (partialCoord 0 (xi2 X) q = 0 ∧ partialCoord 2 (xi2 X) q = 0 ∧
          partialCoord 3 (xi2 X) q = 0) ∧
        partialCoord 1 (partialCoord 1 (xi2 X)) q -
          2 * partialCoord 1 (partialCoord 3 (eta2 X)) q = 0 ∧
        (partialCoord 2 (eta2 X) q = 0 ∧ partialCoord 3 (partialCoord 3 (eta2 X)) q = 0) ∧
        2 * partialCoord 1 (xi2 X) q - partialCoord 0 (xi1 X) q + partialCoord 2 (eta1 X) q -
          partialCoord 3 (eta2 X) q = 0 := Iff.rfl

/-- Overdetermined system of twelve linear determining PDEs for Lie-point symmetries of the
constitutive stress-displacement system with parameters `(δ, n)` and `β = 1`. -/
def IsDeterminingSystem (δ n : ℝ) (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  ∀ q : Fin 4 → ℝ,
    (partialCoord 1 (xi1 X) q = 0 ∧ partialCoord 2 (xi1 X) q = 0 ∧ partialCoord 3 (xi1 X) q = 0) ∧
    (partialCoord 0 (xi2 X) q = 0 ∧ partialCoord 2 (xi2 X) q = 0 ∧ partialCoord 3 (xi2 X) q = 0) ∧
    partialCoord 1 (partialCoord 1 (xi2 X)) q - 2 * partialCoord 1 (partialCoord 3 (eta2 X)) q =
      0 ∧
    (partialCoord 2 (eta2 X) q = 0 ∧ partialCoord 3 (partialCoord 3 (eta2 X)) q = 0) ∧
    2 * partialCoord 1 (xi2 X) q - partialCoord 0 (xi1 X) q + partialCoord 2 (eta1 X) q -
      partialCoord 3 (eta2 X) q = 0 ∧
    q 2 * (1 + q 2 ^ 2) ^ n * partialCoord 3 (eta1 X) q + δ * partialCoord 0 (eta1 X) q -
      δ ^ 2 * partialCoord 1 (partialCoord 1 (eta2 X)) q = 0 ∧
    q 2 * (1 + q 2 ^ 2) ^ (n + 1) * (partialCoord 0 (xi1 X) q - partialCoord 3 (eta2 X) q) +
      (1 + (2 * n + 1) * q 2 ^ 2) * (1 + q 2 ^ 2) ^ n * eta1 X q -
      δ * (1 + q 2 ^ 2) * partialCoord 0 (eta2 X) q = 0

/-- Unfolding characterization of `IsDeterminingSystem`. -/
@[simp] theorem isDeterminingSystem_iff {δ n : ℝ} {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} :
    IsDeterminingSystem δ n X ↔
      ∀ q : Fin 4 → ℝ,
        (partialCoord 1 (xi1 X) q = 0 ∧ partialCoord 2 (xi1 X) q = 0 ∧
          partialCoord 3 (xi1 X) q = 0) ∧
        (partialCoord 0 (xi2 X) q = 0 ∧ partialCoord 2 (xi2 X) q = 0 ∧
          partialCoord 3 (xi2 X) q = 0) ∧
        partialCoord 1 (partialCoord 1 (xi2 X)) q -
          2 * partialCoord 1 (partialCoord 3 (eta2 X)) q = 0 ∧
        (partialCoord 2 (eta2 X) q = 0 ∧ partialCoord 3 (partialCoord 3 (eta2 X)) q = 0) ∧
        2 * partialCoord 1 (xi2 X) q - partialCoord 0 (xi1 X) q + partialCoord 2 (eta1 X) q -
          partialCoord 3 (eta2 X) q = 0 ∧
        q 2 * (1 + q 2 ^ 2) ^ n * partialCoord 3 (eta1 X) q + δ * partialCoord 0 (eta1 X) q -
          δ ^ 2 * partialCoord 1 (partialCoord 1 (eta2 X)) q = 0 ∧
        q 2 * (1 + q 2 ^ 2) ^ (n + 1) * (partialCoord 0 (xi1 X) q - partialCoord 3 (eta2 X) q) +
          (1 + (2 * n + 1) * q 2 ^ 2) * (1 + q 2 ^ 2) ^ n * eta1 X q -
          δ * (1 + q 2 ^ 2) * partialCoord 0 (eta2 X) q = 0 := Iff.rfl

/-- Projection from `IsDeterminingSystem` to `IsDeterminingSubsys`. -/
theorem IsDeterminingSystem.to_subsys {δ n : ℝ} {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (h : IsDeterminingSystem δ n X) : IsDeterminingSubsys X := fun q ↦ by
  rcases h q with ⟨h1, h2, h3, h4, h5, -, -⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-- Infinitesimal invariance on the prolonged differential locus where `E¹ = 0`, `E² = 0`, and
`D_t E² = 0` (`u_{yt} = (1 / δ)(1 + (2n + 1)σ²)(1 + σ²)^{n-1} σ_t`). -/
def IsDiffProlongedSymmetry (δ n : ℝ) (X : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  ∀ q : Jet2Coords, jetE1 δ q = 0 → jetE2 δ n q = 0 →
    q.uyt = (1 / δ) * (1 + (2 * n + 1) * q.σ ^ 2) * (1 + q.σ ^ 2) ^ (n - 1) * q.σt →
    prolong2Action X (jetE1 δ) q = 0 ∧ prolong2Action X (jetE2 δ n) q = 0

/-- Unfolding characterization of `IsDiffProlongedSymmetry`. -/
@[simp] theorem isDiffProlongedSymmetry_iff {δ n : ℝ} {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} :
    IsDiffProlongedSymmetry δ n X ↔
      ∀ q : Jet2Coords, jetE1 δ q = 0 → jetE2 δ n q = 0 →
        q.uyt = (1 / δ) * (1 + (2 * n + 1) * q.σ ^ 2) * (1 + q.σ ^ 2) ^ (n - 1) * q.σt →
        prolong2Action X (jetE1 δ) q = 0 ∧ prolong2Action X (jetE2 δ n) q = 0 := Iff.rfl

/-- Every `IsSecondProlongationSymmetry` satisfies `IsDiffProlongedSymmetry`. -/
theorem IsSecondProlongationSymmetry.isDiffProlongedSymmetry {δ n : ℝ}
    {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (h : IsSecondProlongationSymmetry δ n X) :
    IsDiffProlongedSymmetry δ n X :=
  fun q h1 h2 _ ↦ isSecondProlongationSymmetry_iff.mp h q h1 h2

private noncomputable def mkOnLocus (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    Jet2Coords where
  y := b 0; t := b 1; σ := b 2; u := b 3
  σy := δ * utt; σt := σt; uy := (1 / δ) * b 2 * (1 + b 2 ^ 2) ^ n; ut := ut
  σyy := 0; σyt := 0; σtt := 0; uyy := 0; uyt := uyt; utt := utt

@[simp] private lemma mkOnLocus_base (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    (mkOnLocus δ n b σt ut uyt utt).base = b := by
  rw [Jet2Coords.base_def]; ext i; fin_cases i <;> rfl
@[simp] private lemma mkOnLocus_σ (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    (mkOnLocus δ n b σt ut uyt utt).σ = b 2 := rfl
@[simp] private lemma mkOnLocus_σt (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    (mkOnLocus δ n b σt ut uyt utt).σt = σt := rfl
@[simp] private lemma mkOnLocus_ut (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    (mkOnLocus δ n b σt ut uyt utt).ut = ut := rfl
@[simp] private lemma mkOnLocus_σtt (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    (mkOnLocus δ n b σt ut uyt utt).σtt = 0 := rfl
@[simp] private lemma mkOnLocus_uyt (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    (mkOnLocus δ n b σt ut uyt utt).uyt = uyt := rfl
@[simp] private lemma mkOnLocus_utt (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    (mkOnLocus δ n b σt ut uyt utt).utt = utt := rfl

private lemma mkOnLocus_jetE1 (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    jetE1 δ (mkOnLocus δ n b σt ut uyt utt) = 0 := by simp [mkOnLocus, jetE1_apply]

private lemma mkOnLocus_jetE2 (δ n : ℝ) (b : Fin 4 → ℝ) (σt ut uyt utt : ℝ) :
    jetE2 δ n (mkOnLocus δ n b σt ut uyt utt) = 0 := by simp [mkOnLocus, jetE2_apply]

private lemma partialCoord_of_eq_zero (i : Fin 4) {f : (Fin 4 → ℝ) → ℝ}
    (hf : ∀ x, f x = 0) (q : Fin 4 → ℝ) : partialCoord i f q = 0 := by
  rw [show f = 0 from funext hf, partialCoord_zero_fn]

private lemma isSecondProlongationSymmetry_of_isDeterminingSystem {δ n : ℝ} (hδ : δ ≠ 0)
    {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hX : ContDiff ℝ 2 X)
    (hdet : IsDeterminingSystem δ n X) : IsSecondProlongationSymmetry δ n X := by
  refine isSecondProlongationSymmetry_iff.mpr fun q hE1 hE2 ↦ ?_
  have hx1_1 : ∀ x, partialCoord 1 (xi1 X) x = 0 := fun x ↦ (hdet x).1.1
  have hx1_2 : ∀ x, partialCoord 2 (xi1 X) x = 0 := fun x ↦ (hdet x).1.2.1
  have hx1_3 : ∀ x, partialCoord 3 (xi1 X) x = 0 := fun x ↦ (hdet x).1.2.2
  have hx2_0 : ∀ x, partialCoord 0 (xi2 X) x = 0 := fun x ↦ (hdet x).2.1.1
  have hx2_2 : ∀ x, partialCoord 2 (xi2 X) x = 0 := fun x ↦ (hdet x).2.1.2.1
  have hx2_3 : ∀ x, partialCoord 3 (xi2 X) x = 0 := fun x ↦ (hdet x).2.1.2.2
  have he2_2 : ∀ x, partialCoord 2 (eta2 X) x = 0 := fun x ↦ (hdet x).2.2.2.1.1
  rcases hdet q.base with ⟨-, -, h3, ⟨-, he2_33⟩, h5, h6, h7⟩
  have hcd_x2 : ContDiffAt ℝ 2 (xi2 X) q.base := (contDiff_xi2 hX).contDiffAt
  have hcd_e2 : ContDiffAt ℝ 2 (eta2 X) q.base := (contDiff_eta2 hX).contDiffAt
  have hc_e2_21 : partialCoord 2 (partialCoord 1 (eta2 X)) q.base = 0 := by
    rw [partialCoord_comm hcd_e2, partialCoord_of_eq_zero 1 he2_2]
  have hc_e2_31 : partialCoord 3 (partialCoord 1 (eta2 X)) q.base =
      partialCoord 1 (partialCoord 3 (eta2 X)) q.base := partialCoord_comm hcd_e2
  have hc_e2_23 : partialCoord 2 (partialCoord 3 (eta2 X)) q.base = 0 := by
    rw [partialCoord_comm hcd_e2, partialCoord_of_eq_zero 3 he2_2]
  have hc_x2_21 : partialCoord 2 (partialCoord 1 (xi2 X)) q.base = 0 := by
    rw [partialCoord_comm hcd_x2, partialCoord_of_eq_zero 1 hx2_2]
  have hc_x2_31 : partialCoord 3 (partialCoord 1 (xi2 X)) q.base = 0 := by
    rw [partialCoord_comm hcd_x2, partialCoord_of_eq_zero 1 hx2_3]
  refine ⟨?_, ?_⟩
  · rw [prolong2Action_jetE1_on_locus hX.contDiffAt hE1 hE2]
    simp only [totalDerivT_eq_coord, hx1_1, hx1_2, hx1_3, hx2_0, hx2_2, hx2_3, he2_2, he2_33,
      partialCoord_of_eq_zero 1 hx1_1, partialCoord_of_eq_zero 2 hx1_1,
      partialCoord_of_eq_zero 3 hx1_1, partialCoord_of_eq_zero 1 hx1_2,
      partialCoord_of_eq_zero 2 hx1_2, partialCoord_of_eq_zero 3 hx1_2,
      partialCoord_of_eq_zero 1 hx1_3, partialCoord_of_eq_zero 2 hx1_3,
      partialCoord_of_eq_zero 3 hx1_3, partialCoord_of_eq_zero 1 hx2_2,
      partialCoord_of_eq_zero 2 hx2_2, partialCoord_of_eq_zero 3 hx2_2,
      partialCoord_of_eq_zero 1 hx2_3, partialCoord_of_eq_zero 2 hx2_3,
      partialCoord_of_eq_zero 3 hx2_3, partialCoord_of_eq_zero 1 he2_2,
      partialCoord_of_eq_zero 2 he2_2, partialCoord_of_eq_zero 3 he2_2,
      hc_e2_21, hc_e2_31, hc_e2_23, hc_x2_21, hc_x2_31, mul_zero, add_zero, sub_zero]
    simp only [Jet2Coords.base_two] at h6
    field_simp [hδ]
    linear_combination δ ^ 2 * q.utt * h5 + δ ^ 2 * q.ut * h3 + h6
  · rw [prolong2Action_jetE2_on_locus hE1 hE2]
    simp only [hx1_2, hx1_3, hx2_0, hx2_2, hx2_3, he2_2, mul_zero, add_zero, sub_zero]
    have hpos : (0 : ℝ) < 1 + q.σ ^ 2 := by positivity
    have hrp1 : (1 + q.σ ^ 2) ^ (n + 1) = (1 + q.σ ^ 2) ^ n * (1 + q.σ ^ 2) :=
      Real.rpow_add_one hpos.ne' n
    have hrp2 : (1 + q.σ ^ 2) ^ n = (1 + q.σ ^ 2) ^ (n - 1) * (1 + q.σ ^ 2) := by
      simpa [sub_add_cancel] using Real.rpow_add_one hpos.ne' (n - 1)
    simp only [Jet2Coords.base_two] at h7
    rw [hrp1, hrp2] at h7; rw [hrp2]
    apply mul_left_cancel₀ (mul_ne_zero hδ hpos.ne')
    rw [mul_zero]; field_simp [hδ]; linear_combination -h7

private lemma first_five_partials_of_on_locus_zero {δ n : ℝ} (hδ : δ ≠ 0)
    {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hX : ContDiff ℝ 2 X)
    (hloc : ∀ (b : Fin 4 → ℝ) (ut utt : ℝ),
      prolong2Action X (jetE1 δ) (mkOnLocus δ n b 0 ut 0 utt) = 0 ∧
        prolong2Action X (jetE2 δ n) (mkOnLocus δ n b 0 ut 0 utt) = 0)
    (b : Fin 4 → ℝ) :
    partialCoord 2 (xi1 X) b = 0 ∧ partialCoord 0 (xi2 X) b = 0 ∧
      partialCoord 2 (xi2 X) b = 0 ∧ partialCoord 3 (xi2 X) b = 0 ∧
      partialCoord 2 (eta2 X) b = 0 := by
  have he2 : ∀ ut utt : ℝ, _ := fun ut utt ↦ (hloc b ut utt).2
  simp only [prolong2Action_jetE2_on_locus (mkOnLocus_jetE1 _ _ _ _ _ _ _)
    (mkOnLocus_jetE2 _ _ _ _ _ _ _), mkOnLocus_base, mkOnLocus_σ, mkOnLocus_ut,
    mkOnLocus_utt] at he2
  have hx2_2 : partialCoord 2 (xi2 X) b = 0 := by
    have hlin : -δ * partialCoord 2 (xi2 X) b = 0 := by
      linear_combination he2 1 1 - he2 1 0 - he2 0 1 + he2 0 0
    exact (mul_eq_zero.mp hlin).resolve_left (neg_ne_zero.mpr hδ)
  have he1 : ∀ ut utt : ℝ, _ := fun ut utt ↦ (hloc b ut utt).1
  simp only [prolong2Action_jetE1_on_locus hX.contDiffAt (mkOnLocus_jetE1 _ _ _ _ _ _ _)
    (mkOnLocus_jetE2 _ _ _ _ _ _ _), totalDerivT_eq_coord, mkOnLocus_base, mkOnLocus_σ,
    mkOnLocus_σt, mkOnLocus_ut, mkOnLocus_σtt, mkOnLocus_uyt, mkOnLocus_utt,
    zero_mul, mul_zero, add_zero, sub_zero] at he1
  have hx1_2 : partialCoord 2 (xi1 X) b = 0 := by
    have hlin : -2 * δ ^ 2 * partialCoord 2 (xi1 X) b = 0 := by
      linear_combination he1 0 1 + he1 0 (-1) - 2 * he1 0 0
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ))
  have he2_2 : partialCoord 2 (eta2 X) b = 0 := by
    have h01 := he2 0 1; have h00 := he2 0 0; rw [hx1_2] at h01 h00
    have hlin : δ * partialCoord 2 (eta2 X) b = 0 := by linear_combination h01 - h00
    exact (mul_eq_zero.mp hlin).resolve_left hδ
  have hx2_3 : partialCoord 3 (xi2 X) b = 0 := by
    have hlin : 3 * δ * partialCoord 3 (xi2 X) b = 0 := by
      linear_combination he1 1 1 - he1 1 0 - he1 0 1 + he1 0 0
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) hδ)
  have hx2_0 : partialCoord 0 (xi2 X) b = 0 := by
    have h10 := he2 1 0; have h00 := he2 0 0; rw [hx2_2, hx2_3] at h10 h00
    linear_combination h00 - h10
  exact ⟨hx1_2, hx2_0, hx2_2, hx2_3, he2_2⟩

private lemma isDeterminingSystem_of_vanishing_seven {δ n : ℝ} (hδ : δ ≠ 0)
    {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hX : ContDiff ℝ 2 X)
    (hx1_1 : ∀ x, partialCoord 1 (xi1 X) x = 0) (hx1_2 : ∀ x, partialCoord 2 (xi1 X) x = 0)
    (hx1_3 : ∀ x, partialCoord 3 (xi1 X) x = 0) (hx2_0 : ∀ x, partialCoord 0 (xi2 X) x = 0)
    (hx2_2 : ∀ x, partialCoord 2 (xi2 X) x = 0) (hx2_3 : ∀ x, partialCoord 3 (xi2 X) x = 0)
    (he2_2 : ∀ x, partialCoord 2 (eta2 X) x = 0)
    (hloc : ∀ (b : Fin 4 → ℝ) (ut utt : ℝ),
      prolong2Action X (jetE1 δ) (mkOnLocus δ n b 0 ut 0 utt) = 0 ∧
        prolong2Action X (jetE2 δ n) (mkOnLocus δ n b 0 ut 0 utt) = 0) :
    IsDeterminingSystem δ n X := by
  intro b
  have hc_e2_31 : partialCoord 3 (partialCoord 1 (eta2 X)) b =
      partialCoord 1 (partialCoord 3 (eta2 X)) b := partialCoord_comm (contDiff_eta2 hX).contDiffAt
  have hc_x2_31 : partialCoord 3 (partialCoord 1 (xi2 X)) b = 0 := by
    rw [partialCoord_comm (contDiff_xi2 hX).contDiffAt, partialCoord_of_eq_zero 1 hx2_3]
  have he1 (ut utt : ℝ) :
      partialCoord 0 (eta1 X) b +
        ((1 / δ) * b 2 * (1 + b 2 ^ 2) ^ n) * partialCoord 3 (eta1 X) b -
        δ * partialCoord 1 (partialCoord 1 (eta2 X)) b +
        δ * utt * (2 * partialCoord 1 (xi2 X) b - partialCoord 0 (xi1 X) b +
          partialCoord 2 (eta1 X) b - partialCoord 3 (eta2 X) b) +
        δ * ut * (partialCoord 1 (partialCoord 1 (xi2 X)) b -
          2 * partialCoord 1 (partialCoord 3 (eta2 X)) b) -
        δ * ut ^ 2 * partialCoord 3 (partialCoord 3 (eta2 X)) b = 0 := by
    have h := (hloc b ut utt).1
    rw [prolong2Action_jetE1_on_locus hX.contDiffAt (mkOnLocus_jetE1 _ _ _ _ _ _ _)
      (mkOnLocus_jetE2 _ _ _ _ _ _ _)] at h
    simp only [totalDerivT_eq_coord, mkOnLocus_base, mkOnLocus_σ, mkOnLocus_σt, mkOnLocus_ut,
      mkOnLocus_σtt, mkOnLocus_uyt, mkOnLocus_utt,
      hx1_1, hx1_2, hx1_3, hx2_0, hx2_2, hx2_3, he2_2,
      partialCoord_of_eq_zero 1 hx1_1, partialCoord_of_eq_zero 3 hx1_1,
      partialCoord_of_eq_zero 1 hx1_3, partialCoord_of_eq_zero 3 hx1_3,
      partialCoord_of_eq_zero 1 hx2_3, partialCoord_of_eq_zero 3 hx2_3,
      hc_e2_31, hc_x2_31, zero_mul, mul_zero, add_zero, sub_zero] at h
    linear_combination h
  have h5 : 2 * partialCoord 1 (xi2 X) b - partialCoord 0 (xi1 X) b +
      partialCoord 2 (eta1 X) b - partialCoord 3 (eta2 X) b = 0 := by
    have hlin : δ * (2 * partialCoord 1 (xi2 X) b - partialCoord 0 (xi1 X) b +
        partialCoord 2 (eta1 X) b - partialCoord 3 (eta2 X) b) = 0 := by
      linear_combination he1 0 1 - he1 0 0
    exact (mul_eq_zero.mp hlin).resolve_left hδ
  have he2_33 : partialCoord 3 (partialCoord 3 (eta2 X)) b = 0 := by
    have hlin : -2 * δ * partialCoord 3 (partialCoord 3 (eta2 X)) b = 0 := by
      linear_combination he1 1 0 + he1 (-1) 0 - 2 * he1 0 0
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) hδ)
  have h3 : partialCoord 1 (partialCoord 1 (xi2 X)) b -
      2 * partialCoord 1 (partialCoord 3 (eta2 X)) b = 0 := by
    have h10 := he1 1 0; have h00 := he1 0 0; rw [he2_33] at h10 h00
    have hlin : δ * (partialCoord 1 (partialCoord 1 (xi2 X)) b -
        2 * partialCoord 1 (partialCoord 3 (eta2 X)) b) = 0 := by linear_combination h10 - h00
    exact (mul_eq_zero.mp hlin).resolve_left hδ
  have h6 : b 2 * (1 + b 2 ^ 2) ^ n * partialCoord 3 (eta1 X) b +
      δ * partialCoord 0 (eta1 X) b -
      δ ^ 2 * partialCoord 1 (partialCoord 1 (eta2 X)) b = 0 := by
    have hmul : δ * (partialCoord 0 (eta1 X) b +
        ((1 / δ) * b 2 * (1 + b 2 ^ 2) ^ n) * partialCoord 3 (eta1 X) b -
        δ * partialCoord 1 (partialCoord 1 (eta2 X)) b) = 0 := by linear_combination δ * he1 0 0
    field_simp [hδ] at hmul; linear_combination hmul
  have h7 : b 2 * (1 + b 2 ^ 2) ^ (n + 1) *
      (partialCoord 0 (xi1 X) b - partialCoord 3 (eta2 X) b) +
      (1 + (2 * n + 1) * b 2 ^ 2) * (1 + b 2 ^ 2) ^ n * eta1 X b -
      δ * (1 + b 2 ^ 2) * partialCoord 0 (eta2 X) b = 0 := by
    have he2_0 := (hloc b 0 0).2
    rw [prolong2Action_jetE2_on_locus (mkOnLocus_jetE1 _ _ _ _ _ _ _)
      (mkOnLocus_jetE2 _ _ _ _ _ _ _)] at he2_0
    simp only [mkOnLocus_base, mkOnLocus_σ, mkOnLocus_ut, mkOnLocus_utt,
      hx1_2, hx1_3, hx2_0, hx2_2, hx2_3, he2_2, mul_zero, add_zero, sub_zero] at he2_0
    have hpos : (0 : ℝ) < 1 + b 2 ^ 2 := by positivity
    have hrp2 : (1 + b 2 ^ 2) ^ n = (1 + b 2 ^ 2) ^ (n - 1) * (1 + b 2 ^ 2) := by
      simpa [sub_add_cancel] using Real.rpow_add_one hpos.ne' (n - 1)
    rw [Real.rpow_add_one hpos.ne' n, hrp2]; rw [hrp2] at he2_0
    have hmul := congr_arg (fun z ↦ -δ * (1 + b 2 ^ 2) * z) he2_0
    rw [mul_zero] at hmul
    field_simp [hδ] at hmul; linear_combination hmul
  exact ⟨⟨hx1_1 b, hx1_2 b, hx1_3 b⟩, ⟨hx2_0 b, hx2_2 b, hx2_3 b⟩,
    h3, ⟨he2_2 b, he2_33⟩, h5, h6, h7⟩

/-- For `δ ≠ 0` and any `C²` point vector field `X`, second-prolongation invariance
`IsSecondProlongationSymmetry δ n X` is equivalent to the twelve determining equations
`IsDeterminingSystem δ n X`. -/
theorem isSecondProlongationSymmetry_iff_isDeterminingSystem {δ n : ℝ} (hδ : δ ≠ 0)
    {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hX : ContDiff ℝ 2 X) :
    IsSecondProlongationSymmetry δ n X ↔ IsDeterminingSystem δ n X := by
  refine ⟨fun hsym ↦ ?_, isSecondProlongationSymmetry_of_isDeterminingSystem hδ hX⟩
  have hsym' := isSecondProlongationSymmetry_iff.mp hsym
  have hloc : ∀ (b : Fin 4 → ℝ) (ut utt : ℝ),
      prolong2Action X (jetE1 δ) (mkOnLocus δ n b 0 ut 0 utt) = 0 ∧
        prolong2Action X (jetE2 δ n) (mkOnLocus δ n b 0 ut 0 utt) = 0 :=
    fun b ut utt ↦ hsym' _ (mkOnLocus_jetE1 _ _ _ _ _ _ _) (mkOnLocus_jetE2 _ _ _ _ _ _ _)
  have h5 := first_five_partials_of_on_locus_zero hδ hX hloc
  have hx1_2 : ∀ x, partialCoord 2 (xi1 X) x = 0 := fun x ↦ (h5 x).1
  have huyt (b : Fin 4 → ℝ) (ut : ℝ) :
      2 * δ * (partialCoord 1 (xi1 X) b + ut * partialCoord 3 (xi1 X) b) = 0 := by
    have h1 := (hsym' (mkOnLocus δ n b 0 ut 1 0) (mkOnLocus_jetE1 _ _ _ _ _ _ _)
      (mkOnLocus_jetE2 _ _ _ _ _ _ _)).1
    have h0 := (hsym' (mkOnLocus δ n b 0 ut 0 0) (mkOnLocus_jetE1 _ _ _ _ _ _ _)
      (mkOnLocus_jetE2 _ _ _ _ _ _ _)).1
    rw [prolong2Action_jetE1_on_locus hX.contDiffAt (mkOnLocus_jetE1 _ _ _ _ _ _ _)
      (mkOnLocus_jetE2 _ _ _ _ _ _ _)] at h1 h0
    simp only [totalDerivT_eq_coord, mkOnLocus_base, mkOnLocus_σ, mkOnLocus_σt, mkOnLocus_ut,
      mkOnLocus_σtt, mkOnLocus_uyt, mkOnLocus_utt, hx1_2, mul_zero, zero_mul, add_zero] at h1 h0
    linear_combination h1 - h0
  have hx1_1 : ∀ b, partialCoord 1 (xi1 X) b = 0 := fun b ↦ by
    have h0 := huyt b 0; simp only [zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hδ)
  have hx1_3 : ∀ b, partialCoord 3 (xi1 X) b = 0 := fun b ↦ by
    have h1 := huyt b 1; simp only [hx1_1 b, zero_add, one_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hδ)
  exact isDeterminingSystem_of_vanishing_seven hδ hX hx1_1 hx1_2 hx1_3
    (fun x ↦ (h5 x).2.1) (fun x ↦ (h5 x).2.2.1) (fun x ↦ (h5 x).2.2.2.1)
    (fun x ↦ (h5 x).2.2.2.2) hloc

/-- For `δ ≠ 0`, `0 ≤ n`, and any `C²` point vector field `X`, invariance restricted to the
prolonged differential locus `IsDiffProlongedSymmetry δ n X` (including `D_t E² = 0`) is also
equivalent to `IsDeterminingSystem δ n X`. -/
theorem isDiffProlongedSymmetry_iff_isDeterminingSystem {δ n : ℝ} (hδ : δ ≠ 0) (hn : 0 ≤ n)
    {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hX : ContDiff ℝ 2 X) :
    IsDiffProlongedSymmetry δ n X ↔ IsDeterminingSystem δ n X := by
  refine ⟨fun hsym ↦ ?_, fun hdet ↦
    (isSecondProlongationSymmetry_of_isDeterminingSystem hδ hX hdet).isDiffProlongedSymmetry⟩
  have hloc : ∀ (b : Fin 4 → ℝ) (ut utt : ℝ),
      prolong2Action X (jetE1 δ) (mkOnLocus δ n b 0 ut 0 utt) = 0 ∧
        prolong2Action X (jetE2 δ n) (mkOnLocus δ n b 0 ut 0 utt) = 0 :=
    fun b ut utt ↦ hsym _ (mkOnLocus_jetE1 _ _ _ _ _ _ _) (mkOnLocus_jetE2 _ _ _ _ _ _ _) (by simp)
  have h5 := first_five_partials_of_on_locus_zero hδ hX hloc
  have hx1_2 : ∀ x, partialCoord 2 (xi1 X) x = 0 := fun x ↦ (h5 x).1
  have hx2_0 : ∀ x, partialCoord 0 (xi2 X) x = 0 := fun x ↦ (h5 x).2.1
  have hx2_2 : ∀ x, partialCoord 2 (xi2 X) x = 0 := fun x ↦ (h5 x).2.2.1
  have hx2_3 : ∀ x, partialCoord 3 (xi2 X) x = 0 := fun x ↦ (h5 x).2.2.2.1
  have he2_2 : ∀ x, partialCoord 2 (eta2 X) x = 0 := fun x ↦ (h5 x).2.2.2.2
  have hσt (b : Fin 4 → ℝ) (ut : ℝ) :
      partialCoord 1 (xi1 X) b + ut * partialCoord 3 (xi1 X) b = 0 := by
    let c := (1 / δ) * (1 + (2 * n + 1) * b 2 ^ 2) * (1 + b 2 ^ 2) ^ (n - 1)
    have h1 := (hsym (mkOnLocus δ n b 1 ut c 0) (mkOnLocus_jetE1 _ _ _ _ _ _ _)
      (mkOnLocus_jetE2 _ _ _ _ _ _ _) (by simp [c])).1
    have h0 := (hsym (mkOnLocus δ n b 0 ut 0 0) (mkOnLocus_jetE1 _ _ _ _ _ _ _)
      (mkOnLocus_jetE2 _ _ _ _ _ _ _) (by simp)).1
    rw [prolong2Action_jetE1_on_locus hX.contDiffAt (mkOnLocus_jetE1 _ _ _ _ _ _ _)
      (mkOnLocus_jetE2 _ _ _ _ _ _ _)] at h1 h0
    have hc1 : partialCoord 2 (partialCoord 1 (eta2 X)) b = 0 := by
      rw [partialCoord_comm (contDiff_eta2 hX).contDiffAt, partialCoord_of_eq_zero 1 he2_2]
    have hc2 : partialCoord 2 (partialCoord 3 (eta2 X)) b = 0 := by
      rw [partialCoord_comm (contDiff_eta2 hX).contDiffAt, partialCoord_of_eq_zero 3 he2_2]
    have hc3 : partialCoord 2 (partialCoord 1 (xi1 X)) b = 0 := by
      rw [partialCoord_comm (contDiff_xi1 hX).contDiffAt, partialCoord_of_eq_zero 1 hx1_2]
    have hc4 : partialCoord 2 (partialCoord 3 (xi1 X)) b = 0 := by
      rw [partialCoord_comm (contDiff_xi1 hX).contDiffAt, partialCoord_of_eq_zero 3 hx1_2]
    have hc5 : partialCoord 2 (partialCoord 1 (xi2 X)) b = 0 := by
      rw [partialCoord_comm (contDiff_xi2 hX).contDiffAt, partialCoord_of_eq_zero 1 hx2_2]
    have hc6 : partialCoord 2 (partialCoord 3 (xi2 X)) b = 0 := by
      rw [partialCoord_comm (contDiff_xi2 hX).contDiffAt, partialCoord_of_eq_zero 3 hx2_2]
    simp only [totalDerivT_eq_coord, mkOnLocus_base, mkOnLocus_σ, mkOnLocus_σt, mkOnLocus_ut,
      mkOnLocus_σtt, mkOnLocus_uyt, mkOnLocus_utt,
      hx1_2, hx2_0, hx2_2, hx2_3, he2_2,
      partialCoord_of_eq_zero 1 he2_2, partialCoord_of_eq_zero 2 he2_2,
      partialCoord_of_eq_zero 3 he2_2, partialCoord_of_eq_zero 1 hx1_2,
      partialCoord_of_eq_zero 2 hx1_2, partialCoord_of_eq_zero 3 hx1_2,
      partialCoord_of_eq_zero 1 hx2_2, partialCoord_of_eq_zero 2 hx2_2,
      partialCoord_of_eq_zero 3 hx2_2, hc1, hc2, hc3, hc4, hc5, hc6,
      mul_zero, zero_mul, add_zero, sub_zero] at h1 h0
    have hdiff : 2 * δ * c * (partialCoord 1 (xi1 X) b + ut * partialCoord 3 (xi1 X) b) = 0 := by
      linear_combination h1 - h0
    have hc_coeff : 2 * δ * c = 2 * (1 + (2 * n + 1) * b 2 ^ 2) * (1 + b 2 ^ 2) ^ (n - 1) := by
      dsimp [c]; field_simp [hδ]
    rw [hc_coeff] at hdiff
    have hpos1 : 0 < 1 + (2 * n + 1) * b 2 ^ 2 := by
      have hnn : 0 ≤ (2 * n + 1) * b 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hpos2 : 0 < (1 + b 2 ^ 2) ^ (n - 1) := Real.rpow_pos_of_pos (by positivity) (n - 1)
    exact (mul_eq_zero.mp hdiff).resolve_left (by positivity)
  have hx1_1 : ∀ b, partialCoord 1 (xi1 X) b = 0 := fun b ↦ by simpa using hσt b 0
  have hx1_3 : ∀ b, partialCoord 3 (xi1 X) b = 0 := fun b ↦ by simpa [hx1_1 b] using hσt b 1
  exact isDeterminingSystem_of_vanishing_seven hδ hX hx1_1 hx1_2 hx1_3 hx2_0 hx2_2 hx2_3 he2_2 hloc

/-! ### 2. Five-Function General Solution of the First Ten Determining Equations -/

/-- General five-function ansatz `(ξ¹, ξ², η¹, η²)` solving the first ten determining equations in
terms of `G₁(y)`, `G₂(t)`, `G₃(y)`, `G₄(y, t)`, and `G₅(y, t, u)`. -/
noncomputable def symmAnsatzG (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ)
    (G₅ : ℝ → ℝ → ℝ → ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![G₁ (q 0), G₂ (q 1),
    (deriv G₁ (q 0) - (3 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 2 + G₅ (q 0) (q 1) (q 3),
    ((1 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 3 + G₄ (q 0, q 1)]

/-- Function-level definitional equation for `symmAnsatzG`. -/
theorem symmAnsatzG_def (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ) :
    symmAnsatzG G₁ G₂ G₃ G₄ G₅ = fun q ↦
      ![G₁ (q 0), G₂ (q 1),
        (deriv G₁ (q 0) - (3 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 2 + G₅ (q 0) (q 1) (q 3),
        ((1 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 3 + G₄ (q 0, q 1)] := by rfl

/-- Pointwise evaluation of `symmAnsatzG`. -/
@[simp] theorem symmAnsatzG_apply (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ)
    (q : Fin 4 → ℝ) :
    symmAnsatzG G₁ G₂ G₃ G₄ G₅ q =
      ![G₁ (q 0), G₂ (q 1),
        (deriv G₁ (q 0) - (3 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 2 + G₅ (q 0) (q 1) (q 3),
        ((1 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 3 + G₄ (q 0, q 1)] := by rfl

/-- First coordinate `ξ¹` of `symmAnsatzG`. -/
theorem xi1_symmAnsatzG (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ)
    (q : Fin 4 → ℝ) : xi1 (symmAnsatzG G₁ G₂ G₃ G₄ G₅) q = G₁ (q 0) := by
  rw [xi1_apply, symmAnsatzG_apply]; rfl

/-- Second coordinate `ξ²` of `symmAnsatzG`. -/
theorem xi2_symmAnsatzG (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ)
    (q : Fin 4 → ℝ) : xi2 (symmAnsatzG G₁ G₂ G₃ G₄ G₅) q = G₂ (q 1) := by
  rw [xi2_apply, symmAnsatzG_apply]; rfl

/-- Third coordinate `η¹` of `symmAnsatzG`. -/
theorem eta1_symmAnsatzG (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ)
    (q : Fin 4 → ℝ) :
    eta1 (symmAnsatzG G₁ G₂ G₃ G₄ G₅) q =
      (deriv G₁ (q 0) - (3 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 2 + G₅ (q 0) (q 1) (q 3) := by
  rw [eta1_apply, symmAnsatzG_apply]; rfl

/-- Fourth coordinate `η²` of `symmAnsatzG`. -/
theorem eta2_symmAnsatzG (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ)
    (q : Fin 4 → ℝ) :
    eta2 (symmAnsatzG G₁ G₂ G₃ G₄ G₅) q =
      ((1 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 3 + G₄ (q 0, q 1) := by
  rw [eta2_apply, symmAnsatzG_apply]; rfl

private lemma xi1_symmAnsatzG_fn (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ) :
    xi1 (symmAnsatzG G₁ G₂ G₃ G₄ G₅) = fun q ↦ G₁ (q 0) := funext fun _ ↦ xi1_symmAnsatzG ..

private lemma xi2_symmAnsatzG_fn (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ) :
    xi2 (symmAnsatzG G₁ G₂ G₃ G₄ G₅) = fun q ↦ G₂ (q 1) := funext fun _ ↦ xi2_symmAnsatzG ..

private lemma contDiff_deriv_of_succ {m : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (m + 1) g) :
    ContDiff ℝ m (deriv g) := by
  have hf : ContDiff ℝ m (fun x ↦ (fderiv ℝ g x : ℝ → ℝ) 1) :=
    (hg.fderiv_right (m := m) le_rfl).clm_apply contDiff_const
  simpa only [fderiv_apply_one_eq_deriv] using hf

private lemma contDiff_coord {m : WithTop ℕ∞} (i : Fin 4) :
    ContDiff ℝ m (fun q : Fin 4 → ℝ ↦ q i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff

/-- Smoothness (`C²`) of `symmAnsatzG` when `G₁, G₂, G₄, G₅` are `C³` and `G₃` is `C²`. -/
theorem contDiff_symmAnsatzG {G₁ G₂ G₃ : ℝ → ℝ} {G₄ : ℝ × ℝ → ℝ} {G₅ : ℝ → ℝ → ℝ → ℝ}
    (hG₁ : ContDiff ℝ 3 G₁) (hG₂ : ContDiff ℝ 3 G₂) (hG₃ : ContDiff ℝ 2 G₃)
    (hG₄ : ContDiff ℝ 3 G₄) (hG₅ : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ G₅ p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 2 (symmAnsatzG G₁ G₂ G₃ G₄ G₅) := by
  have hdG₁ : ContDiff ℝ 2 (deriv G₁) := contDiff_deriv_of_succ (m := 2) hG₁
  have hdG₂ : ContDiff ℝ 2 (deriv G₂) := contDiff_deriv_of_succ (m := 2) hG₂
  have hp := fun i ↦ contDiff_coord (m := 2) i
  have hcG₅ : ContDiff ℝ 2 (fun q : Fin 4 → ℝ ↦ G₅ (q 0) (q 1) (q 3)) :=
    (hG₅.of_le (by norm_num)).comp ((hp 0).prodMk ((hp 1).prodMk (hp 3)))
  have hcG₄ : ContDiff ℝ 2 (fun q : Fin 4 → ℝ ↦ G₄ (q 0, q 1)) :=
    (hG₄.of_le (by norm_num)).comp ((hp 0).prodMk (hp 1))
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp
  · exact (hG₁.of_le (by norm_num)).comp (hp 0)
  · exact (hG₂.of_le (by norm_num)).comp (hp 1)
  · exact (((hdG₁.comp (hp 0)).sub (contDiff_const.mul (hdG₂.comp (hp 1)))).add
      (hG₃.comp (hp 0))).mul (hp 2) |>.add hcG₅
  · exact ((contDiff_const.mul (hdG₂.comp (hp 1))).add (hG₃.comp (hp 0))).mul (hp 3) |>.add hcG₄

private lemma partialCoord_comp_proj {i j : Fin 4} {g : ℝ → ℝ} {q : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (q j)) :
    partialCoord i (fun x : Fin 4 → ℝ ↦ g (x j)) q = if j = i then deriv g (q j) else 0 := by
  have hdif : DifferentiableAt ℝ (fun x : Fin 4 → ℝ ↦ g (x j)) q :=
    hg.comp q (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).differentiableAt
  rw [partialCoord_eq_deriv_update hdif]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, show (fun s ↦ g (Function.update q j s j)) = g by ext; simp]
  · simp only [hji, ↓reduceIte,
      show (fun s ↦ g (Function.update q i s j)) = fun _ ↦ g (q j) by
        ext; simp [Function.update_of_ne hji], deriv_const]

@[local simp] private lemma update_vec4_0 (y t σ u s : ℝ) :
    Function.update ![y, t, σ, u] 0 s = ![s, t, σ, u] := by ext k; fin_cases k <;> simp
@[local simp] private lemma update_vec4_1 (y t σ u s : ℝ) :
    Function.update ![y, t, σ, u] 1 s = ![y, s, σ, u] := by ext k; fin_cases k <;> simp
@[local simp] private lemma update_vec4_2 (y t σ u s : ℝ) :
    Function.update ![y, t, σ, u] 2 s = ![y, t, s, u] := by ext k; fin_cases k <;> simp
@[local simp] private lemma update_vec4_3 (y t σ u s : ℝ) :
    Function.update ![y, t, σ, u] 3 s = ![y, t, σ, s] := by ext k; fin_cases k <;> simp

/-- For `C³` functions `G₁, G₂, G₄, G₅` and `C²` function `G₃`, `symmAnsatzG` satisfies the first
ten determining PDEs `IsDeterminingSubsys`. -/
theorem isDeterminingSubsys_symmAnsatzG {G₁ G₂ G₃ : ℝ → ℝ} {G₄ : ℝ × ℝ → ℝ}
    {G₅ : ℝ → ℝ → ℝ → ℝ} (hG₁ : ContDiff ℝ 3 G₁) (hG₂ : ContDiff ℝ 3 G₂)
    (hG₃ : ContDiff ℝ 2 G₃) (hG₄ : ContDiff ℝ 3 G₄)
    (hG₅ : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ G₅ p.1 p.2.1 p.2.2)) :
    IsDeterminingSubsys (symmAnsatzG G₁ G₂ G₃ G₄ G₅) := by
  let X := symmAnsatzG G₁ G₂ G₃ G₄ G₅
  have hX : ContDiff ℝ 2 X := contDiff_symmAnsatzG hG₁ hG₂ hG₃ hG₄ hG₅
  have hdG₁ : Differentiable ℝ G₁ := hG₁.differentiable (by norm_num)
  have hdG₂ : Differentiable ℝ G₂ := hG₂.differentiable (by norm_num)
  have hddG₂ : Differentiable ℝ (deriv G₂) :=
    (contDiff_deriv_of_succ (m := 2) hG₂).differentiable (by norm_num)
  have hx2_1 : partialCoord 1 (xi2 X) = fun r ↦ deriv G₂ (r 1) := by
    ext r; rw [xi2_symmAnsatzG_fn]
    simpa using partialCoord_comp_proj (i := 1) (j := 1) (hdG₂ (r 1))
  have he2_3 : partialCoord 3 (eta2 X) =
      fun r ↦ (1 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0) := by
    ext r
    rw [partialCoord_eq_deriv_update ((contDiff_eta2 hX).differentiable (by norm_num) r)]
    conv_lhs => rw [show r = ![r 0, r 1, r 2, r 3] by ext k; fin_cases k <;> rfl]
    simp only [update_vec4_3, eta2_symmAnsatzG, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact (((hasDerivAt_id (r 3)).const_mul
      ((1 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0))).add_const (G₄ (r 0, r 1))
      |>.congr_deriv (by ring)).deriv
  have he2_3_cd : ContDiff ℝ 1 (fun r : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0)) :=
    (contDiff_const.mul ((contDiff_deriv_of_succ (m := 2) hG₂).of_le (by norm_num) |>.comp
      (contDiff_coord 1))).add ((hG₃.of_le (by norm_num)).comp (contDiff_coord 0))
  intro q
  have hq : q = ![q 0, q 1, q 2, q 3] := by ext k; fin_cases k <;> rfl
  have hx1 (i : Fin 4) : partialCoord i (xi1 X) q = if 0 = i then deriv G₁ (q 0) else 0 := by
    rw [xi1_symmAnsatzG_fn]; exact partialCoord_comp_proj (hdG₁ (q 0))
  have hx2 (i : Fin 4) : partialCoord i (xi2 X) q = if 1 = i then deriv G₂ (q 1) else 0 := by
    rw [xi2_symmAnsatzG_fn]; exact partialCoord_comp_proj (hdG₂ (q 1))
  have hx2_11 : partialCoord 1 (partialCoord 1 (xi2 X)) q = deriv (deriv G₂) (q 1) := by
    rw [hx2_1]; simpa using partialCoord_comp_proj (i := 1) (j := 1) (hddG₂ (q 1))
  have he2_31 : partialCoord 1 (partialCoord 3 (eta2 X)) q =
      (1 / 2 : ℝ) * deriv (deriv G₂) (q 1) := by
    rw [he2_3, partialCoord_eq_deriv_update (he2_3_cd.differentiable one_ne_zero q)]
    conv_lhs => rw [hq]
    simp only [update_vec4_1, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (((hddG₂ (q 1)).hasDerivAt.const_mul (1 / 2 : ℝ)).add_const (G₃ (q 0))
      |>.congr_deriv (by ring)).deriv
  have he2_2 : partialCoord 2 (eta2 X) q = 0 := by
    rw [partialCoord_eq_deriv_update ((contDiff_eta2 hX).differentiable (by norm_num) q)]
    conv_lhs => rw [hq]; simp [X, deriv_const]
  have he2_33 : partialCoord 3 (partialCoord 3 (eta2 X)) q = 0 := by
    rw [he2_3, partialCoord_eq_deriv_update (he2_3_cd.differentiable one_ne_zero q)]
    conv_lhs => rw [hq]; simp [deriv_const]
  have he1_2 : partialCoord 2 (eta1 X) q =
      deriv G₁ (q 0) - (3 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0) := by
    rw [partialCoord_eq_deriv_update ((contDiff_eta1 hX).differentiable (by norm_num) q)]
    conv_lhs => rw [hq]
    simp only [update_vec4_2, eta1_symmAnsatzG, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact (((hasDerivAt_id (q 2)).const_mul
      (deriv G₁ (q 0) - (3 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0))).add_const
      (G₅ (q 0) (q 1) (q 3)) |>.congr_deriv (by ring)).deriv
  refine ⟨⟨by simpa using hx1 1, by simpa using hx1 2, by simpa using hx1 3⟩,
    ⟨by simpa using hx2 0, by simpa using hx2 2, by simpa using hx2 3⟩,
    by rw [hx2_11, he2_31]; ring, ⟨he2_2, he2_33⟩, ?_⟩
  rw [congr_fun hx2_1 q, show partialCoord 0 (xi1 X) q = deriv G₁ (q 0) by simpa using hx1 0,
    he1_2, congr_fun he2_3 q]
  ring

private lemma eq_of_partialCoord_eq_zero {i : Fin 4} {f : (Fin 4 → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (h0 : ∀ q, partialCoord i f q = 0)
    (q : Fin 4 → ℝ) (s : ℝ) :
    f (Function.update q i s) = f q := by
  let g : ℝ → ℝ := fun r ↦ f (Function.update q i r)
  have hline : Differentiable ℝ (fun r : ℝ ↦ Function.update q i r) := by
    have heq : (fun r : ℝ ↦ Function.update q i r) =
        fun r : ℝ ↦ q + (r - q i) • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
      ext r k; by_cases hk : k = i <;> simp [Function.update, hk]
    rw [heq]
    exact (differentiable_const q).add ((differentiable_id.sub_const (q i)).smul_const _)
  have hg_deriv : ∀ r, deriv g r = 0 := fun r ↦ by
    have hq := partialCoord_eq_deriv_update (i := i) (q := Function.update q i r) (hf _)
    simp only [Function.update_self, Function.update_idem] at hq
    dsimp [g]; rw [← hq, h0]
  simpa [g] using is_const_of_deriv_eq_zero (hf.comp hline) hg_deriv s (q i)

private lemma eq_slice0_of_partials {f : (Fin 4 → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (h1 : ∀ q, partialCoord 1 f q = 0) (h2 : ∀ q, partialCoord 2 f q = 0)
    (h3 : ∀ q, partialCoord 3 f q = 0) (q : Fin 4 → ℝ) : f q = f ![q 0, 0, 0, 0] := by
  have u3 := eq_of_partialCoord_eq_zero hf h3 q 0
  have u2 := eq_of_partialCoord_eq_zero hf h2 (Function.update q 3 0) 0
  have u1 := eq_of_partialCoord_eq_zero hf h1 (Function.update (Function.update q 3 0) 2 0) 0
  have hupd : Function.update (Function.update (Function.update q 3 0) 2 0) 1 0 =
      ![q 0, 0, 0, 0] := by
    conv_lhs => rw [show q = ![q 0, q 1, q 2, q 3] by ext k; fin_cases k <;> rfl]
    simp
  rw [← u3, ← u2, ← u1, hupd]

/-- Every `C³` vector field `X` satisfying the first ten determining PDEs `IsDeterminingSubsys X`
is represented as `symmAnsatzG G₁ G₂ G₃ G₄ G₅` for `C³` functions `G₁, G₂, G₄, G₅` and a `C²`
function `G₃`. -/
theorem exists_symmAnsatzG_of_isDeterminingSubsys {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hX : ContDiff ℝ 3 X) (hsub : IsDeterminingSubsys X) :
    ∃ (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) (G₅ : ℝ → ℝ → ℝ → ℝ),
      ContDiff ℝ 3 G₁ ∧ ContDiff ℝ 3 G₂ ∧ ContDiff ℝ 2 G₃ ∧ ContDiff ℝ 3 G₄ ∧
        ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ G₅ p.1 p.2.1 p.2.2) ∧
        X = symmAnsatzG G₁ G₂ G₃ G₄ G₅ := by
  let G₁ : ℝ → ℝ := fun y ↦ xi1 X ![y, 0, 0, 0]
  let G₂ : ℝ → ℝ := fun t ↦ xi2 X ![0, t, 0, 0]
  let G₃ : ℝ → ℝ := fun y ↦ partialCoord 3 (eta2 X) ![y, 0, 0, 0] - (1 / 2 : ℝ) * deriv G₂ 0
  let G₄ : ℝ × ℝ → ℝ := fun p ↦ eta2 X ![p.1, p.2, 0, 0]
  let G₅ : ℝ → ℝ → ℝ → ℝ := fun y t u ↦ eta1 X ![y, t, 0, u]
  have hemb1 : ContDiff ℝ 3 (fun y : ℝ ↦ (![y, 0, 0, 0] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]; intro k; fin_cases k <;> dsimp
    · exact contDiff_id
    all_goals exact contDiff_const
  have hemb2 : ContDiff ℝ 3 (fun t : ℝ ↦ (![0, t, 0, 0] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]; intro k; fin_cases k <;> dsimp
    exacts [contDiff_const, contDiff_id, contDiff_const, contDiff_const]
  have hemb4 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ (![p.1, p.2, 0, 0] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]; intro k; fin_cases k <;> dsimp
    exacts [contDiff_fst, contDiff_snd, contDiff_const, contDiff_const]
  have hemb5 : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ (![p.1, p.2.1, 0, p.2.2] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]; intro k; fin_cases k <;> dsimp
    exacts [contDiff_fst, contDiff_fst.comp contDiff_snd, contDiff_const,
      contDiff_snd.comp contDiff_snd]
  have hG₁ : ContDiff ℝ 3 G₁ := (contDiff_xi1 hX).comp hemb1
  have hG₂ : ContDiff ℝ 3 G₂ := (contDiff_xi2 hX).comp hemb2
  have he2_u_cd : ContDiff ℝ 2 (partialCoord 3 (eta2 X)) :=
    contDiff_partialCoord 3 (contDiff_eta2 hX) (by norm_num)
  have hG₃ : ContDiff ℝ 2 G₃ := (he2_u_cd.comp (hemb1.of_le (by norm_num))).sub contDiff_const
  have hG₄ : ContDiff ℝ 3 G₄ := (contDiff_eta2 hX).comp hemb4
  have hG₅ : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ G₅ p.1 p.2.1 p.2.2) := (contDiff_eta1 hX).comp hemb5
  refine ⟨G₁, G₂, G₃, G₄, G₅, hG₁, hG₂, hG₃, hG₄, hG₅, ?_⟩
  have hxi1_eq : ∀ q : Fin 4 → ℝ, xi1 X q = G₁ (q 0) := fun q ↦
    eq_slice0_of_partials ((contDiff_xi1 hX).differentiable (by norm_num))
      (fun r ↦ (hsub r).1.1) (fun r ↦ (hsub r).1.2.1) (fun r ↦ (hsub r).1.2.2) q
  have hxi2_eq : ∀ q : Fin 4 → ℝ, xi2 X q = G₂ (q 1) := fun q ↦ by
    have hd : Differentiable ℝ (xi2 X) := (contDiff_xi2 hX).differentiable (by norm_num)
    have u3 := eq_of_partialCoord_eq_zero hd (fun r ↦ (hsub r).2.1.2.2) q 0
    have u2 := eq_of_partialCoord_eq_zero hd (fun r ↦ (hsub r).2.1.2.1) (Function.update q 3 0) 0
    have u0 := eq_of_partialCoord_eq_zero hd (fun r ↦ (hsub r).2.1.1)
      (Function.update (Function.update q 3 0) 2 0) 0
    have hupd : Function.update (Function.update (Function.update q 3 0) 2 0) 0 0 =
        ![0, q 1, 0, 0] := by
      conv_lhs => rw [show q = ![q 0, q 1, q 2, q 3] by ext k; fin_cases k <;> rfl]
      simp
    rw [← u3, ← u2, ← u0, hupd]
  have hdG₁ : Differentiable ℝ G₁ := hG₁.differentiable (by norm_num)
  have hdG₂ : Differentiable ℝ G₂ := hG₂.differentiable (by norm_num)
  have hddG₂_cd : ContDiff ℝ 2 (deriv G₂) := contDiff_deriv_of_succ (m := 2) hG₂
  have hddG₂ : Differentiable ℝ (deriv G₂) := hddG₂_cd.differentiable (by norm_num)
  have hxi1_0 : ∀ q, partialCoord 0 (xi1 X) q = deriv G₁ (q 0) := fun q ↦ by
    rw [show xi1 X = fun r ↦ G₁ (r 0) from funext hxi1_eq]
    simpa using partialCoord_comp_proj (i := 0) (j := 0) (hdG₁ (q 0))
  have hxi2_1 : partialCoord 1 (xi2 X) = fun r ↦ deriv G₂ (r 1) := by
    ext q; rw [show xi2 X = fun r ↦ G₂ (r 1) from funext hxi2_eq]
    simpa using partialCoord_comp_proj (i := 1) (j := 1) (hdG₂ (q 1))
  have hxi2_11 : ∀ q, partialCoord 1 (partialCoord 1 (xi2 X)) q = deriv (deriv G₂) (q 1) :=
    fun q ↦ by rw [hxi2_1]; simpa using partialCoord_comp_proj (i := 1) (j := 1) (hddG₂ (q 1))
  have he2_u_eq : ∀ q : Fin 4 → ℝ,
      partialCoord 3 (eta2 X) q = (1 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0) := fun q ↦ by
    let sub1 : (Fin 4 → ℝ) → ℝ := fun r ↦ (1 / 2 : ℝ) * deriv G₂ (r 1)
    let H : (Fin 4 → ℝ) → ℝ := fun r ↦ partialCoord 3 (eta2 X) r - sub1 r
    have hsub1_cd : ContDiff ℝ 2 sub1 := contDiff_const.mul (hddG₂_cd.comp (contDiff_coord 1))
    have hH_diff : Differentiable ℝ H := (he2_u_cd.sub hsub1_cd).differentiable (by norm_num)
    have hsub1_p (i : Fin 4) (r : Fin 4 → ℝ) :
        partialCoord i sub1 r = if 1 = i then (1 / 2 : ℝ) * deriv (deriv G₂) (r 1) else 0 := by
      dsimp [sub1]
      have hdr : DifferentiableAt ℝ (fun x : Fin 4 → ℝ ↦ deriv G₂ (x 1)) r :=
        (hddG₂_cd.comp (contDiff_coord 1)).differentiable (by norm_num) r
      rw [partialCoord_const_mul _ hdr, partialCoord_comp_proj (i := i) (j := 1) (hddG₂ (r 1))]
      split_ifs <;> ring
    have hd_e2u := he2_u_cd.differentiable (by norm_num)
    have hsub1_d := hsub1_cd.differentiable (by norm_num)
    have hH_1 : ∀ r, partialCoord 1 H r = 0 := fun r ↦ by
      rw [partialCoord_sub (hd_e2u r) (hsub1_d r), hsub1_p 1 r]; simp only [↓reduceIte]
      have h3r := (hsub r).2.2.1; rw [hxi2_11 r] at h3r; linarith
    have hH_2 : ∀ r, partialCoord 2 H r = 0 := fun r ↦ by
      have hc23 : partialCoord 2 (partialCoord 3 (eta2 X)) r = 0 := by
        rw [partialCoord_comm ((contDiff_eta2 hX).of_le (by norm_num)).contDiffAt,
          partialCoord_of_eq_zero 3 (fun x ↦ (hsub x).2.2.2.1.1)]
      rw [partialCoord_sub (hd_e2u r) (hsub1_d r), hc23, hsub1_p 2 r]; simp
    have hH_3 : ∀ r, partialCoord 3 H r = 0 := fun r ↦ by
      rw [partialCoord_sub (hd_e2u r) (hsub1_d r), (hsub r).2.2.2.1.2, hsub1_p 3 r]; simp
    have hHq := eq_slice0_of_partials hH_diff hH_1 hH_2 hH_3 q
    dsimp [H, sub1, G₃] at hHq ⊢; linarith
  have heta2_eq : ∀ q : Fin 4 → ℝ,
      eta2 X q = ((1 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 3 + G₄ (q 0, q 1) := fun q ↦ by
    let lin2 : (Fin 4 → ℝ) → ℝ := fun r ↦ ((1 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0)) * r 3
    let K : (Fin 4 → ℝ) → ℝ := fun r ↦ eta2 X r - lin2 r
    have hlin2_cd : ContDiff ℝ 2 lin2 :=
      ((contDiff_const.mul (hddG₂_cd.comp (contDiff_coord 1))).add
        (hG₃.comp (contDiff_coord 0))).mul (contDiff_coord 3)
    have hlin2_d := hlin2_cd.differentiable (by norm_num)
    have hd_e2 := (contDiff_eta2 hX).differentiable (by norm_num)
    have hK_diff : Differentiable ℝ K :=
      (((contDiff_eta2 hX).of_le (by norm_num)).sub hlin2_cd).differentiable (by norm_num)
    have hK_3 : ∀ r, partialCoord 3 K r = 0 := fun r ↦ by
      rw [partialCoord_sub (hd_e2 r) (hlin2_d r), he2_u_eq r,
        partialCoord_eq_deriv_update (hlin2_d r)]
      have hfun : (fun s ↦ lin2 (Function.update r 3 s)) =
          fun s ↦ ((1 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0)) * s := by ext s; simp [lin2]
      rw [hfun]
      have hd := (hasDerivAt_id (r 3)).const_mul ((1 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0))
      simp only [id_eq, mul_one] at hd; rw [hd.deriv, sub_self]
    have hK_2 : ∀ r, partialCoord 2 K r = 0 := fun r ↦ by
      rw [partialCoord_sub (hd_e2 r) (hlin2_d r), (hsub r).2.2.2.1.1,
        partialCoord_eq_deriv_update (hlin2_d r)]
      have hfun : (fun s ↦ lin2 (Function.update r 2 s)) = fun _ ↦ lin2 r := by ext s; simp [lin2]
      rw [hfun, deriv_const, sub_self]
    have u3 := eq_of_partialCoord_eq_zero hK_diff hK_3 q 0
    have u2 := eq_of_partialCoord_eq_zero hK_diff hK_2 (Function.update q 3 0) 0
    have hupd : Function.update (Function.update q 3 0) 2 0 = ![q 0, q 1, 0, 0] := by
      conv_lhs => rw [show q = ![q 0, q 1, q 2, q 3] by ext k; fin_cases k <;> rfl]; simp
    have hKq : K q = G₄ (q 0, q 1) := by rw [← u3, ← u2, hupd]; simp [K, lin2, G₄]
    dsimp [K, lin2] at hKq; linarith
  have heta1_eq : ∀ q : Fin 4 → ℝ,
      eta1 X q = (deriv G₁ (q 0) - (3 / 2 : ℝ) * deriv G₂ (q 1) + G₃ (q 0)) * q 2 +
        G₅ (q 0) (q 1) (q 3) := fun q ↦ by
    have he1_2 : ∀ r, partialCoord 2 (eta1 X) r =
        deriv G₁ (r 0) - (3 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0) := fun r ↦ by
      have h5r := (hsub r).2.2.2.2
      rw [congr_fun hxi2_1 r, hxi1_0 r, he2_u_eq r] at h5r; linarith
    have hddG₁_cd : ContDiff ℝ 2 (deriv G₁) := contDiff_deriv_of_succ (m := 2) hG₁
    let lin1 : (Fin 4 → ℝ) → ℝ :=
      fun r ↦ (deriv G₁ (r 0) - (3 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0)) * r 2
    let M : (Fin 4 → ℝ) → ℝ := fun r ↦ eta1 X r - lin1 r
    have hlin1_cd : ContDiff ℝ 2 lin1 :=
      (((hddG₁_cd.comp (contDiff_coord 0)).sub
        (contDiff_const.mul (hddG₂_cd.comp (contDiff_coord 1)))).add
        (hG₃.comp (contDiff_coord 0))).mul (contDiff_coord 2)
    have hlin1_d := hlin1_cd.differentiable (by norm_num)
    have hd_e1 := (contDiff_eta1 hX).differentiable (by norm_num)
    have hM_diff : Differentiable ℝ M :=
      (((contDiff_eta1 hX).of_le (by norm_num)).sub hlin1_cd).differentiable (by norm_num)
    have hM_2 : ∀ r, partialCoord 2 M r = 0 := fun r ↦ by
      rw [partialCoord_sub (hd_e1 r) (hlin1_d r), he1_2 r,
        partialCoord_eq_deriv_update (hlin1_d r)]
      have hfun : (fun s ↦ lin1 (Function.update r 2 s)) =
          fun s ↦ (deriv G₁ (r 0) - (3 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0)) * s := by
        ext s; simp [lin1]
      rw [hfun]
      have hd := (hasDerivAt_id (r 2)).const_mul
        (deriv G₁ (r 0) - (3 / 2 : ℝ) * deriv G₂ (r 1) + G₃ (r 0))
      simp only [id_eq, mul_one] at hd; rw [hd.deriv, sub_self]
    have u2 := eq_of_partialCoord_eq_zero hM_diff hM_2 q 0
    have hupd : Function.update q 2 0 = ![q 0, q 1, 0, q 3] := by
      conv_lhs => rw [show q = ![q 0, q 1, q 2, q 3] by ext k; fin_cases k <;> rfl]; simp
    have hMq : M q = G₅ (q 0) (q 1) (q 3) := by rw [← u2, hupd]; simp [M, lin1, G₅]
    dsimp [M, lin1] at hMq; linarith
  ext q k; rw [symmAnsatzG_apply]; fin_cases k <;> dsimp
  · exact (xi1_apply X q).symm.trans (hxi1_eq q)
  · exact (xi2_apply X q).symm.trans (hxi2_eq q)
  · exact (eta1_apply X q).symm.trans (heta1_eq q)
  · exact (eta2_apply X q).symm.trans (heta2_eq q)

/-! ### 3. Reduced Determining Equations on `G₁..G₅` and Separation for `n > 0` -/

/-- Characterization of `IsDeterminingSystem δ n (symmAnsatzG G₁ G₂ G₃ G₄ G₅)` via the two
reduced PDEs in `(y, t, σ, u)`. -/
theorem isDeterminingSystem_symmAnsatzG_iff {δ n : ℝ}
    {G₁ G₂ G₃ : ℝ → ℝ} {G₄ : ℝ × ℝ → ℝ} {G₅ : ℝ → ℝ → ℝ → ℝ}
    (hG₁ : ContDiff ℝ 3 G₁) (hG₂ : ContDiff ℝ 3 G₂) (hG₃ : ContDiff ℝ 2 G₃)
    (hG₄ : ContDiff ℝ 3 G₄) (hG₅ : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ G₅ p.1 p.2.1 p.2.2)) :
    IsDeterminingSystem δ n (symmAnsatzG G₁ G₂ G₃ G₄ G₅) ↔
      (∀ y t σ u : ℝ,
        deriv (fun u' ↦ G₅ y t u') u * (1 + σ ^ 2) ^ n * σ +
          δ * (deriv (deriv G₁) y + deriv G₃ y) * σ -
          (1 / 2 : ℝ) * δ ^ 2 * deriv (deriv (deriv G₂)) t * u +
          δ * deriv (fun y' ↦ G₅ y' t u) y -
          δ ^ 2 * partialSnd (partialSnd G₄) (y, t) = 0) ∧
      (∀ y t σ u : ℝ,
        (2 * n * G₃ y + 2 * (n + 1) * deriv G₁ y - (3 * n + 2) * deriv G₂ t) *
            σ ^ 3 * (1 + σ ^ 2) ^ n +
          ((2 * n + 1) * G₅ y t u * σ ^ 2 + 2 * (deriv G₁ y - deriv G₂ t) * σ + G₅ y t u) *
            (1 + σ ^ 2) ^ n -
          δ * (partialFst G₄ (y, t) * σ ^ 2 + deriv G₃ y * σ ^ 2 * u +
            deriv G₃ y * u + partialFst G₄ (y, t)) = 0) := by
  let X := symmAnsatzG G₁ G₂ G₃ G₄ G₅
  have hX : ContDiff ℝ 2 X := contDiff_symmAnsatzG hG₁ hG₂ hG₃ hG₄ hG₅
  have hsub : IsDeterminingSubsys X := isDeterminingSubsys_symmAnsatzG hG₁ hG₂ hG₃ hG₄ hG₅
  have hdG₁ : Differentiable ℝ G₁ := hG₁.differentiable (by norm_num)
  have hddG₁ : Differentiable ℝ (deriv G₁) :=
    (contDiff_deriv_of_succ (m := 2) hG₁).differentiable (by norm_num)
  have hddG₂_cd : ContDiff ℝ 2 (deriv G₂) := contDiff_deriv_of_succ (m := 2) hG₂
  have hddG₂ : Differentiable ℝ (deriv G₂) := hddG₂_cd.differentiable (by norm_num)
  have hdddG₂_cd : ContDiff ℝ 1 (deriv (deriv G₂)) := contDiff_deriv_of_succ (m := 1) hddG₂_cd
  have hdddG₂ : Differentiable ℝ (deriv (deriv G₂)) := hdddG₂_cd.differentiable one_ne_zero
  have hdG₃ : Differentiable ℝ G₃ := hG₃.differentiable (by norm_num)
  have hp_e1_3 (y t σ u : ℝ) :
      partialCoord 3 (eta1 X) ![y, t, σ, u] = deriv (fun u' ↦ G₅ y t u') u := by
    rw [partialCoord_eq_deriv_update ((contDiff_eta1 hX).differentiable (by norm_num) _)]
    simp only [update_vec4_3, eta1_symmAnsatzG, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    simp
  have hp_e1_0 (y t σ u : ℝ) :
      partialCoord 0 (eta1 X) ![y, t, σ, u] =
        (deriv (deriv G₁) y + deriv G₃ y) * σ + deriv (fun y' ↦ G₅ y' t u) y := by
    rw [partialCoord_eq_deriv_update ((contDiff_eta1 hX).differentiable (by norm_num) _)]
    simp only [update_vec4_0, eta1_symmAnsatzG, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hd1 : HasDerivAt (fun y' ↦ (deriv G₁ y' - (3 / 2 : ℝ) * deriv G₂ t + G₃ y') * σ)
        ((deriv (deriv G₁) y + deriv G₃ y) * σ) y := by
      simpa using (((hddG₁ y).hasDerivAt.sub_const ((3 / 2 : ℝ) * deriv G₂ t)).add
        (hdG₃ y).hasDerivAt).mul_const σ
    have hd5 : DifferentiableAt ℝ (fun y' ↦ G₅ y' t u) y := by
      change DifferentiableAt ℝ ((fun p : ℝ × ℝ × ℝ ↦ G₅ p.1 p.2.1 p.2.2) ∘ fun y' ↦ (y', t, u)) y
      exact ((hG₅.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)) y
    exact (hd1.add hd5.hasDerivAt).deriv
  have hp_e2_1 : partialCoord 1 (eta2 X) =
      fun r ↦ (1 / 2 : ℝ) * deriv (deriv G₂) (r 1) * r 3 + partialSnd G₄ (r 0, r 1) := by
    ext r
    rw [partialCoord_eq_deriv_update ((contDiff_eta2 hX).differentiable (by norm_num) r)]
    conv_lhs => rw [show r = ![r 0, r 1, r 2, r 3] by ext k; fin_cases k <;> rfl]
    simp only [update_vec4_1, eta2_symmAnsatzG, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hd1 : HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * deriv G₂ s + G₃ (r 0)) * r 3)
        ((1 / 2 : ℝ) * deriv (deriv G₂) (r 1) * r 3) (r 1) := by
      simpa using (((hddG₂ (r 1)).hasDerivAt.const_mul (1 / 2 : ℝ)).add_const
        (G₃ (r 0))).mul_const (r 3)
    have hd2 : HasDerivAt (fun s ↦ G₄ (r 0, s)) (partialSnd G₄ (r 0, r 1)) (r 1) := by
      rw [partialSnd_def]
      exact (hG₄.contDiffOn (s := Set.univ).differentiableAt_snd isOpen_univ (by norm_num)
        (Set.mem_univ (r 0, r 1))).hasDerivAt
    exact (hd1.add hd2).deriv
  have hp_e2_11 (y t σ u : ℝ) :
      partialCoord 1 (partialCoord 1 (eta2 X)) ![y, t, σ, u] =
        (1 / 2 : ℝ) * deriv (deriv (deriv G₂)) t * u + partialSnd (partialSnd G₄) (y, t) := by
    have hG₄_snd_cd : ContDiff ℝ 2 (partialSnd G₄) := by
      rw [← contDiffOn_univ]; exact (hG₄.contDiffOn (s := Set.univ)).partialSnd isOpen_univ
    have hd_e21 : Differentiable ℝ (partialCoord 1 (eta2 X)) := by
      rw [hp_e2_1]
      exact (((contDiff_const.mul (hdddG₂_cd.comp (contDiff_coord 1))).mul
        (contDiff_coord 3)).add ((hG₄_snd_cd.of_le (by norm_num)).comp
          ((contDiff_coord 0).prodMk (contDiff_coord 1)))).differentiable one_ne_zero
    rw [partialCoord_eq_deriv_update (hd_e21 ![y, t, σ, u]), hp_e2_1]
    simp only [update_vec4_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * deriv (deriv G₂) s * u)
        ((1 / 2 : ℝ) * deriv (deriv (deriv G₂)) t * u) t := by
      simpa using ((hdddG₂ t).hasDerivAt.const_mul (1 / 2 : ℝ)).mul_const u
    have hd2 : HasDerivAt (fun s ↦ partialSnd G₄ (y, s))
        (partialSnd (partialSnd G₄) (y, t)) t := by
      rw [partialSnd_def]
      exact ((hG₄_snd_cd.contDiffOn (s := Set.univ)).differentiableAt_snd isOpen_univ
        (by norm_num) (Set.mem_univ (y, t))).hasDerivAt
    exact (hd1.add hd2).deriv
  have hp_x1_0 (y t σ u : ℝ) : partialCoord 0 (xi1 X) ![y, t, σ, u] = deriv G₁ y := by
    dsimp [X]; rw [xi1_symmAnsatzG_fn]
    simpa using partialCoord_comp_proj (i := 0) (j := 0) (q := ![y, t, σ, u]) (hdG₁ y)
  have hp_e2_3 (y t σ u : ℝ) :
      partialCoord 3 (eta2 X) ![y, t, σ, u] = (1 / 2 : ℝ) * deriv G₂ t + G₃ y := by
    rw [partialCoord_eq_deriv_update ((contDiff_eta2 hX).differentiable (by norm_num) _)]
    simp only [update_vec4_3, eta2_symmAnsatzG, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact (((hasDerivAt_id u).const_mul ((1 / 2 : ℝ) * deriv G₂ t + G₃ y)).add_const
      (G₄ (y, t)) |>.congr_deriv (by ring)).deriv
  have hp_e2_0 (y t σ u : ℝ) :
      partialCoord 0 (eta2 X) ![y, t, σ, u] = deriv G₃ y * u + partialFst G₄ (y, t) := by
    rw [partialCoord_eq_deriv_update ((contDiff_eta2 hX).differentiable (by norm_num) _)]
    simp only [update_vec4_0, eta2_symmAnsatzG, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hd1 : HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * deriv G₂ t + G₃ s) * u) (deriv G₃ y * u) y := by
      simpa using ((hdG₃ y).hasDerivAt.const_add ((1 / 2 : ℝ) * deriv G₂ t)).mul_const u
    have hd2 : HasDerivAt (fun s ↦ G₄ (s, t)) (partialFst G₄ (y, t)) y := by
      rw [partialFst_def]
      exact ((hG₄.contDiffOn (s := Set.univ)).differentiableAt_fst isOpen_univ (by norm_num)
        (Set.mem_univ (y, t))).hasDerivAt
    exact (hd1.add hd2).deriv
  have heq6 (y t σ u : ℝ) :
      (σ * (1 + σ ^ 2) ^ n * partialCoord 3 (eta1 X) ![y, t, σ, u] +
        δ * partialCoord 0 (eta1 X) ![y, t, σ, u] -
        δ ^ 2 * partialCoord 1 (partialCoord 1 (eta2 X)) ![y, t, σ, u]) =
      (deriv (fun u' ↦ G₅ y t u') u * (1 + σ ^ 2) ^ n * σ +
        δ * (deriv (deriv G₁) y + deriv G₃ y) * σ -
        (1 / 2 : ℝ) * δ ^ 2 * deriv (deriv (deriv G₂)) t * u +
        δ * deriv (fun y' ↦ G₅ y' t u) y -
        δ ^ 2 * partialSnd (partialSnd G₄) (y, t)) := by
    rw [hp_e1_3, hp_e1_0, hp_e2_11]; ring
  have heq7 (y t σ u : ℝ) :
      (σ * (1 + σ ^ 2) ^ (n + 1) *
        (partialCoord 0 (xi1 X) ![y, t, σ, u] - partialCoord 3 (eta2 X) ![y, t, σ, u]) +
        (1 + (2 * n + 1) * σ ^ 2) * (1 + σ ^ 2) ^ n * eta1 X ![y, t, σ, u] -
        δ * (1 + σ ^ 2) * partialCoord 0 (eta2 X) ![y, t, σ, u]) =
      ((2 * n * G₃ y + 2 * (n + 1) * deriv G₁ y - (3 * n + 2) * deriv G₂ t) *
          σ ^ 3 * (1 + σ ^ 2) ^ n +
        ((2 * n + 1) * G₅ y t u * σ ^ 2 + 2 * (deriv G₁ y - deriv G₂ t) * σ + G₅ y t u) *
          (1 + σ ^ 2) ^ n -
        δ * (partialFst G₄ (y, t) * σ ^ 2 + deriv G₃ y * σ ^ 2 * u +
          deriv G₃ y * u + partialFst G₄ (y, t))) := by
    have hpos : (0 : ℝ) < 1 + σ ^ 2 := by positivity
    rw [Real.rpow_add_one hpos.ne' n, hp_x1_0, hp_e2_3, hp_e2_0]
    simp only [eta1_symmAnsatzG, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨fun hdet ↦ ⟨fun y t σ u ↦ ?_, fun y t σ u ↦ ?_⟩, fun ⟨h5a, h6a⟩ q ↦ ?_⟩
  · rw [← heq6]; exact (hdet ![y, t, σ, u]).2.2.2.2.2.1
  · rw [← heq7]; exact (hdet ![y, t, σ, u]).2.2.2.2.2.2
  · have hq : q = ![q 0, q 1, q 2, q 3] := by ext k; fin_cases k <;> rfl
    rcases hsub q with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
    · conv_lhs => rw [hq]; simp only [Matrix.cons_val]; rw [heq6]; exact h5a _ _ _ _
    · conv_lhs => rw [hq]; simp only [Matrix.cons_val]; rw [heq7]; exact h6a _ _ _ _

/-- Simplified seven-equation ODE/PDE system on `G₁(y), G₂(t), G₃(y), G₄(y, t)` obtained after
separating the reduced determining equations. -/
def IsSimplifiedDetSystem (n : ℝ) (G₁ G₂ G₃ : ℝ → ℝ) (G₄ : ℝ × ℝ → ℝ) : Prop :=
  (∀ y, deriv (deriv G₁) y + deriv G₃ y = 0) ∧
  (∀ t, deriv (deriv (deriv G₂)) t = 0) ∧
  (∀ y t, partialSnd (partialSnd G₄) (y, t) = 0) ∧
  (∀ y t, n * (G₃ y + deriv G₁ y - (3 / 2 : ℝ) * deriv G₂ t) = 0) ∧
  (∀ y t, deriv G₁ y - deriv G₂ t = 0) ∧
  (∀ y t, partialFst G₄ (y, t) = 0) ∧
  (∀ y, deriv G₃ y = 0)

/-- Unfolding characterization of `IsSimplifiedDetSystem`. -/
@[simp] theorem isSimplifiedDetSystem_iff {n : ℝ} {G₁ G₂ G₃ : ℝ → ℝ} {G₄ : ℝ × ℝ → ℝ} :
    IsSimplifiedDetSystem n G₁ G₂ G₃ G₄ ↔
      (∀ y, deriv (deriv G₁) y + deriv G₃ y = 0) ∧
      (∀ t, deriv (deriv (deriv G₂)) t = 0) ∧
      (∀ y t, partialSnd (partialSnd G₄) (y, t) = 0) ∧
      (∀ y t, n * (G₃ y + deriv G₁ y - (3 / 2 : ℝ) * deriv G₂ t) = 0) ∧
      (∀ y t, deriv G₁ y - deriv G₂ t = 0) ∧
      (∀ y t, partialFst G₄ (y, t) = 0) ∧
      (∀ y, deriv G₃ y = 0) := Iff.rfl

/-- For `δ ≠ 0` and any real exponent `n > 0`,
`IsDeterminingSystem δ n (symmAnsatzG G₁ G₂ G₃ G₄ G₅)` forces `G₅ = 0` identically and separates
into `IsSimplifiedDetSystem n G₁ G₂ G₃ G₄`. -/
theorem separation_of_symmAnsatzG {δ n : ℝ} (hδ : δ ≠ 0) (hn : 0 < n)
    {G₁ G₂ G₃ : ℝ → ℝ} {G₄ : ℝ × ℝ → ℝ} {G₅ : ℝ → ℝ → ℝ → ℝ}
    (hG₁ : ContDiff ℝ 3 G₁) (hG₂ : ContDiff ℝ 3 G₂) (hG₃ : ContDiff ℝ 2 G₃)
    (hG₄ : ContDiff ℝ 3 G₄) (hG₅ : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ G₅ p.1 p.2.1 p.2.2))
    (hdet : IsDeterminingSystem δ n (symmAnsatzG G₁ G₂ G₃ G₄ G₅)) :
    (∀ y t u, G₅ y t u = 0) ∧ IsSimplifiedDetSystem n G₁ G₂ G₃ G₄ := by
  rcases (isDeterminingSystem_symmAnsatzG_iff hG₁ hG₂ hG₃ hG₄ hG₅).mp hdet with ⟨h5a, h6a⟩
  have hG5_and_S (y t u : ℝ) :
      G₅ y t u = 0 ∧ δ * (deriv G₃ y * u + partialFst G₄ (y, t)) = 0 := by
    let P := 2 * n * G₃ y + 2 * (n + 1) * deriv G₁ y - (3 * n + 2) * deriv G₂ t
    let Q := 2 * (deriv G₁ y - deriv G₂ t)
    let R := G₅ y t u
    let S := δ * (deriv G₃ y * u + partialFst G₄ (y, t))
    have heval (σ : ℝ) :
        (P * σ ^ 3 + (2 * n + 1) * R * σ ^ 2 + Q * σ + R) * (1 + σ ^ 2) ^ n -
          S * (1 + σ ^ 2) = 0 := by dsimp [P, Q, R, S]; linear_combination h6a y t σ u
    have h0 : R - S = 0 := by have h := heval 0; norm_num [Real.one_rpow] at h; linarith
    have h1 := heval 1; have hm1 := heval (-1)
    have hsum : 2 * ((2 * n + 2) * (2 : ℝ) ^ n - 2) * R = 0 := by
      rw [show (1 + (1 : ℝ) ^ 2) = 2 by norm_num] at h1
      rw [show (1 + (-1 : ℝ) ^ 2) = 2 by norm_num] at hm1
      linear_combination h1 + hm1 - 4 * h0
    have hpow2 : 1 < (2 : ℝ) ^ n := Real.one_lt_rpow (by norm_num) hn
    have hR : R = 0 := (mul_eq_zero.mp hsum).resolve_left (by nlinarith)
    exact ⟨hR, by linarith⟩
  have hG5 : ∀ y t u, G₅ y t u = 0 := fun y t u ↦ (hG5_and_S y t u).1
  have hG4y : ∀ y t, partialFst G₄ (y, t) = 0 := fun y t ↦ by
    simpa using (mul_eq_zero.mp (hG5_and_S y t 0).2).resolve_left hδ
  have hG3' : ∀ y, deriv G₃ y = 0 := fun y ↦ by
    simpa [hG4y y 0] using (mul_eq_zero.mp (hG5_and_S y 0 1).2).resolve_left hδ
  have hPQ (y t : ℝ) : deriv G₁ y - deriv G₂ t = 0 ∧
      n * (G₃ y + deriv G₁ y - (3 / 2 : ℝ) * deriv G₂ t) = 0 := by
    let P := 2 * n * G₃ y + 2 * (n + 1) * deriv G₁ y - (3 * n + 2) * deriv G₂ t
    let Q := 2 * (deriv G₁ y - deriv G₂ t)
    have heval (σ : ℝ) : (P * σ ^ 3 + Q * σ) * (1 + σ ^ 2) ^ n = 0 := by
      have h := h6a y t σ 0
      simp only [hG5 y t 0, hG4y y t, hG3' y, mul_zero, zero_mul, add_zero, sub_zero] at h
      dsimp [P, Q]; linear_combination h
    have h1 : P + Q = 0 := by
      have h := (mul_eq_zero.mp (heval 1)).resolve_right
        (Real.rpow_pos_of_pos (by norm_num) n).ne'
      linarith
    have h2 : 8 * P + 2 * Q = 0 := by
      have h := (mul_eq_zero.mp (heval 2)).resolve_right
        (Real.rpow_pos_of_pos (by norm_num) n).ne'
      linarith
    have hQ : Q = 0 := by linarith
    have hP : P = 0 := by linarith
    have hdiff : P - Q = 2 * n * (G₃ y + deriv G₁ y - (3 / 2 : ℝ) * deriv G₂ t) := by
      dsimp [P, Q]; ring
    exact ⟨by dsimp [Q] at hQ; linarith, by linarith⟩
  have h5a_red (y t σ u : ℝ) :
      δ * (deriv (deriv G₁) y + deriv G₃ y) * σ -
        (1 / 2 : ℝ) * δ ^ 2 * deriv (deriv (deriv G₂)) t * u -
        δ ^ 2 * partialSnd (partialSnd G₄) (y, t) = 0 := by
    have h := h5a y t σ u
    rw [show (fun u' ↦ G₅ y t u') = fun _ ↦ 0 from funext (hG5 y t),
      show (fun y' ↦ G₅ y' t u) = fun _ ↦ 0 from funext fun y' ↦ hG5 y' t u,
      deriv_const, deriv_const] at h
    linear_combination h
  have hG4tt (y t : ℝ) : partialSnd (partialSnd G₄) (y, t) = 0 := by
    have h := h5a_red y t 0 0
    have hmul : (-δ ^ 2) * partialSnd (partialSnd G₄) (y, t) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hδ))
  have hG2''' (t : ℝ) : deriv (deriv (deriv G₂)) t = 0 := by
    have h := h5a_red 0 t 0 1; rw [hG4tt 0 t] at h
    have hmul : (-(1 / 2 : ℝ) * δ ^ 2) * deriv (deriv (deriv G₂)) t = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ))
  have hG1'' (y : ℝ) : deriv (deriv G₁) y + deriv G₃ y = 0 := by
    have h := h5a_red y 0 1 0; rw [hG4tt y 0] at h
    have hmul : δ * (deriv (deriv G₁) y + deriv G₃ y) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left hδ
  exact ⟨hG5, hG1'', hG2''', hG4tt, fun y t ↦ (hPQ y t).2, fun y t ↦ (hPQ y t).1, hG4y, hG3'⟩

private lemma eq_affine_of_deriv_eq_const {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {c : ℝ}
    (hd : ∀ s, deriv f s = c) (x : ℝ) : f x = f 0 + c * x := by
  let g : ℝ → ℝ := fun s ↦ f s - (f 0 + c * s)
  have hg_diff : Differentiable ℝ g :=
    (hf.sub (contDiff_const.add (contDiff_const.mul contDiff_id))).differentiable one_ne_zero
  have hg_deriv : ∀ s, deriv g s = 0 := fun s ↦ by
    have h1 := (hf.differentiable one_ne_zero s).hasDerivAt
    have h2 : HasDerivAt (fun r ↦ f 0 + c * r) c s := by
      simpa using ((hasDerivAt_id s).const_mul c).const_add (f 0)
    exact (h1.sub h2).deriv.trans (by rw [hd s, sub_self])
  have hc := is_const_of_deriv_eq_zero hg_diff hg_deriv x 0
  dsimp [g] at hc; linarith

/-- Explicit general solution of `IsSimplifiedDetSystem n G₁ G₂ G₃ G₄` for `n > 0`:
`G₁(y) = m₁ + m₅ y`, `G₂(t) = m₂ + m₅ t`, `G₃(y) = (1 / 2) m₅`, `G₄(y, t) = m₃ + m₄ t`. -/
theorem solve_simplifiedDetSystem {n : ℝ} (hn : 0 < n)
    {G₁ G₂ G₃ : ℝ → ℝ} {G₄ : ℝ × ℝ → ℝ}
    (hG₁ : ContDiff ℝ 3 G₁) (hG₂ : ContDiff ℝ 3 G₂)
    (hG₄ : ContDiff ℝ 3 G₄) (hsimp : IsSimplifiedDetSystem n G₁ G₂ G₃ G₄) :
    ∃ m₁ m₂ m₃ m₄ m₅ : ℝ,
      (∀ y, G₁ y = m₁ + m₅ * y) ∧
      (∀ t, G₂ t = m₂ + m₅ * t) ∧
      (∀ y, G₃ y = (1 / 2 : ℝ) * m₅) ∧
      (∀ y t, G₄ (y, t) = m₃ + m₄ * t) := by
  rcases hsimp with ⟨-, -, hG4tt, hn_eq, hG12, hG4y, -⟩
  let m₅ := deriv G₂ 0
  have hd1 : ∀ y, deriv G₁ y = m₅ := fun y ↦ sub_eq_zero.mp (hG12 y 0)
  have hd2 : ∀ t, deriv G₂ t = m₅ := fun t ↦ by
    have h1 := hG12 0 t; have h2 := hG12 0 0; dsimp [m₅]; linarith
  refine ⟨G₁ 0, G₂ 0, G₄ (0, 0), partialSnd G₄ (0, 0), m₅,
    eq_affine_of_deriv_eq_const (hG₁.of_le (by norm_num)) hd1,
    eq_affine_of_deriv_eq_const (hG₂.of_le (by norm_num)) hd2, fun y ↦ ?_, fun y t ↦ ?_⟩
  · have h1 := (mul_eq_zero.mp (hn_eq y 0)).resolve_left hn.ne'
    rw [hd1 y] at h1; dsimp [m₅] at h1 ⊢; linarith
  · have hy_const : G₄ (y, t) = G₄ (0, t) := by
      have hd : Differentiable ℝ (fun r ↦ G₄ (r, t)) :=
        ((hG₄.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)).differentiable
          one_ne_zero
      exact is_const_of_deriv_eq_zero hd (fun r ↦ hG4y r t) y 0
    rw [hy_const]
    let g : ℝ → ℝ := fun s ↦ G₄ (0, s)
    have hg_cd : ContDiff ℝ 3 g := hG₄.comp (contDiff_const.prodMk contDiff_id)
    have hdg_cd : ContDiff ℝ 2 (deriv g) := contDiff_deriv_of_succ (m := 2) hg_cd
    have hddg : ∀ s, deriv (deriv g) s = 0 := fun s ↦ by
      simpa [g, partialSnd_def] using hG4tt 0 s
    have hdg_const : ∀ s, deriv g s = partialSnd G₄ (0, 0) := fun s ↦ by
      have hc := eq_affine_of_deriv_eq_const (hdg_cd.of_le (by norm_num)) hddg s
      simpa [g, partialSnd_def] using hc
    exact eq_affine_of_deriv_eq_const (hg_cd.of_le (by norm_num)) hdg_const t

/-! ### 4. Main Five-Dimensional Lie Symmetry Classification -/

/-- Coordinate formula for `toPointField A` at `q = (y, t, σ, u)`. -/
theorem toPointField_coords_eq (A : SymmAlgebra) (q : Fin 4 → ℝ) :
    toPointField A q =
      ![A.coords 0 + A.coords 4 * q 0, A.coords 1 + A.coords 4 * q 1, 0,
        A.coords 2 + A.coords 3 * q 1 + A.coords 4 * q 3] := by
  ext k
  simp only [toPointField_apply, Fin.sum_univ_five, genX_zero, genX_one, genX_two, genX_three,
    genX_four, genX1_apply, genX2_apply, genX3_apply, genX4_apply, genX5_apply]
  fin_cases k <;> simp

/-- Every symmetry algebra vector field `toPointField A` (`A : SymmAlgebra`) is `C^∞` smooth. -/
theorem contDiff_toPointField {m : WithTop ℕ∞} (A : SymmAlgebra) :
    ContDiff ℝ m (toPointField A) := by
  rw [show toPointField A = _ from funext (toPointField_coords_eq A), contDiff_pi]
  intro k; fin_cases k <;> dsimp
  · exact contDiff_const.add (contDiff_const.mul (contDiff_coord 0))
  · exact contDiff_const.add (contDiff_const.mul (contDiff_coord 1))
  · exact contDiff_const
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_coord 1))).add
      (contDiff_const.mul (contDiff_coord 3))

/-- Every basis generator `genX i` (`i : Fin 5`) is `C^∞` smooth on `Fin 4 → ℝ`. -/
theorem contDiff_genX {m : WithTop ℕ∞} (i : Fin 5) : ContDiff ℝ m (genX i) := by
  rw [← toPointField_basis i]; exact contDiff_toPointField (basis i)

private lemma toPointField_eq_symmAnsatzG (A : SymmAlgebra) :
    toPointField A = symmAnsatzG
      (fun y ↦ A.coords 0 + A.coords 4 * y) (fun t ↦ A.coords 1 + A.coords 4 * t)
      (fun _ ↦ (1 / 2 : ℝ) * A.coords 4) (fun p ↦ A.coords 2 + A.coords 3 * p.2)
      (fun _ _ _ ↦ 0) := by
  have hd (c0 c4 x : ℝ) : deriv (fun s ↦ c0 + c4 * s) x = c4 := by simp
  ext q k; rw [toPointField_coords_eq, symmAnsatzG_apply, hd, hd]
  fin_cases k <;> dsimp <;> ring

/-- Every element `A : SymmAlgebra` satisfies the determining PDE system `IsDeterminingSystem δ n`
for all real parameters `δ` and `n`. -/
theorem isDeterminingSystem_toPointField (δ n : ℝ) (A : SymmAlgebra) :
    IsDeterminingSystem δ n (toPointField A) := by
  rw [toPointField_eq_symmAnsatzG A]
  have hG₁ : ContDiff ℝ 3 (fun y ↦ A.coords 0 + A.coords 4 * y) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hG₂ : ContDiff ℝ 3 (fun t ↦ A.coords 1 + A.coords 4 * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hG₃ : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 / 2 : ℝ) * A.coords 4) := contDiff_const
  have hG₄ : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ A.coords 2 + A.coords 3 * p.2) :=
    contDiff_const.add (contDiff_const.mul contDiff_snd)
  have hG₅ : ContDiff ℝ 3 (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) := contDiff_const
  rw [isDeterminingSystem_symmAnsatzG_iff hG₁ hG₂ hG₃ hG₄ hG₅]
  have hd (c0 c4 : ℝ) : deriv (fun s ↦ c0 + c4 * s) = fun _ ↦ c4 := by ext x; simp
  have h4_snd : partialSnd (fun p : ℝ × ℝ ↦ A.coords 2 + A.coords 3 * p.2) =
      fun _ ↦ A.coords 3 := by ext p; rw [partialSnd_def]; simp
  have h4_fst (y t : ℝ) : partialFst (fun p : ℝ × ℝ ↦ A.coords 2 + A.coords 3 * p.2) (y, t) = 0 :=
    by simp [partialFst_def]
  exact ⟨fun y t σ u ↦ by simp [hd, h4_snd],
    fun y t σ u ↦ by simp only [hd, h4_fst, deriv_const]; ring⟩

/-- For `δ ≠ 0` and all real exponents `n`, every element `A : SymmAlgebra` defines a
second-prolongation Lie-point symmetry `toPointField A`. -/
theorem isSecondProlongationSymmetry_toPointField {δ : ℝ} (hδ : δ ≠ 0) (n : ℝ)
    (A : SymmAlgebra) : IsSecondProlongationSymmetry δ n (toPointField A) :=
  (isSecondProlongationSymmetry_iff_isDeterminingSystem hδ (contDiff_toPointField A)).mpr
    (isDeterminingSystem_toPointField δ n A)

/-- For `δ ≠ 0` and all real exponents `n`, each of the five basis generators `genX i` (`i : Fin 5`)
satisfies `IsSecondProlongationSymmetry δ n (genX i)`. -/
theorem isSecondProlongationSymmetry_genX {δ : ℝ} (hδ : δ ≠ 0) (n : ℝ) (i : Fin 5) :
    IsSecondProlongationSymmetry δ n (genX i) := by
  rw [← toPointField_basis i]; exact isSecondProlongationSymmetry_toPointField hδ n (basis i)

/-- **Main Lie-Point Symmetry Classification Theorem**: for `δ ≠ 0`, any real `n > 0`, and any
`C³` point vector field `X : (Fin 4 → ℝ) → (Fin 4 → ℝ)`, `X` is a second-prolongation Lie-point
symmetry of the constitutive PDE system if and only if `X` belongs to the five-dimensional Lie
algebra `SymmAlgebra` spanned by `X₁, X₂, X₃, X₄, X₅`. -/
theorem isSecondProlongationSymmetry_iff_mem_symmAlgebra {δ n : ℝ} (hδ : δ ≠ 0) (hn : 0 < n)
    {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hX : ContDiff ℝ 3 X) :
    IsSecondProlongationSymmetry δ n X ↔ ∃ A : SymmAlgebra, X = toPointField A := by
  refine ⟨fun hsym ↦ ?_, fun ⟨A, hA⟩ ↦ hA ▸ isSecondProlongationSymmetry_toPointField hδ n A⟩
  have hdet : IsDeterminingSystem δ n X :=
    (isSecondProlongationSymmetry_iff_isDeterminingSystem hδ (hX.of_le (by norm_num))).mp hsym
  obtain ⟨G₁, G₂, G₃, G₄, G₅, hG₁, hG₂, hG₃, hG₄, hG₅, rfl⟩ :=
    exists_symmAnsatzG_of_isDeterminingSubsys hX hdet.to_subsys
  obtain ⟨hG5_zero, hsimp⟩ := separation_of_symmAnsatzG hδ hn hG₁ hG₂ hG₃ hG₄ hG₅ hdet
  obtain ⟨m₁, m₂, m₃, m₄, m₅, hm1, hm2, hm3, hm4⟩ :=
    solve_simplifiedDetSystem hn hG₁ hG₂ hG₄ hsimp
  refine ⟨⟨![m₁, m₂, m₃, m₄, m₅]⟩, ?_⟩
  rw [toPointField_eq_symmAnsatzG]; ext q k
  simp [symmAnsatzG_apply, show G₁ = fun y ↦ m₁ + m₅ * y from funext hm1,
    show G₂ = fun t ↦ m₂ + m₅ * t from funext hm2, hm3, hm4, hG5_zero]

/-- Natural-exponent specialization of `isSecondProlongationSymmetry_iff_mem_symmAlgebra` for
positive integers `n > 0`. -/
theorem isSecondProlongationSymmetry_nat_iff {δ : ℝ} {n : ℕ} (hδ : δ ≠ 0) (hn : 0 < n)
    {X : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hX : ContDiff ℝ 3 X) :
    IsSecondProlongationSymmetry δ (n : ℝ) X ↔ ∃ A : SymmAlgebra, X = toPointField A :=
  isSecondProlongationSymmetry_iff_mem_symmAlgebra hδ (Nat.cast_pos.mpr hn) hX

/-! ### 5. One-Parameter Point Transformation Groups Preserving Solutions -/

/-- Spatial translation of a planar field by `a` along `y`, generated by `X₁ = ∂_y`. -/
def transYField (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (p.1 - a, p.2)

/-- Spatial translation `(y, t) ↦ (y + a, t)` of an open planar domain `Ω`. -/
def transYDomain (a : ℝ) (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 - a, p.2) ∈ Ω}

/-- Function-level definition of `transYField`. -/
theorem transYField_def (a : ℝ) (f : ℝ × ℝ → ℝ) :
    transYField a f = fun p ↦ f (p.1 - a, p.2) := by rfl

/-- Pointwise evaluation of `transYField`. -/
@[simp] theorem transYField_apply (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    transYField a f p = f (p.1 - a, p.2) := by rfl

/-- Membership characterization of `transYDomain`. -/
@[simp] theorem mem_transYDomain {a : ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ transYDomain a Ω ↔ (p.1 - a, p.2) ∈ Ω := by rfl

/-- Temporal translation of a planar field by `a` along `t`, generated by `X₂ = ∂_t`. -/
def transTField (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (p.1, p.2 - a)

/-- Temporal translation `(y, t) ↦ (y, t + a)` of an open planar domain `Ω`. -/
def transTDomain (a : ℝ) (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1, p.2 - a) ∈ Ω}

/-- Function-level definition of `transTField`. -/
theorem transTField_def (a : ℝ) (f : ℝ × ℝ → ℝ) :
    transTField a f = fun p ↦ f (p.1, p.2 - a) := by rfl

/-- Pointwise evaluation of `transTField`. -/
@[simp] theorem transTField_apply (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    transTField a f p = f (p.1, p.2 - a) := by rfl

/-- Membership characterization of `transTDomain`. -/
@[simp] theorem mem_transTDomain {a : ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ transTDomain a Ω ↔ (p.1, p.2 - a) ∈ Ω := by rfl

/-- Constant displacement shift `ũ(y, t) = u(y, t) + a`, generated by `X₃ = ∂_u`. -/
def shiftU (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := u p + a

/-- Function-level definition of `shiftU`. -/
theorem shiftU_def (a : ℝ) (u : ℝ × ℝ → ℝ) : shiftU a u = fun p ↦ u p + a := by rfl

/-- Pointwise evaluation of `shiftU`. -/
@[simp] theorem shiftU_apply (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    shiftU a u p = u p + a := by rfl

/-- Time-linear displacement boost `ũ(y, t) = u(y, t) + a t`, generated by `X₄ = t ∂_u`. -/
def boostU (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := u p + a * p.2

/-- Function-level definition of `boostU`. -/
theorem boostU_def (a : ℝ) (u : ℝ × ℝ → ℝ) : boostU a u = fun p ↦ u p + a * p.2 := by rfl

/-- Pointwise evaluation of `boostU`. -/
@[simp] theorem boostU_apply (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boostU a u p = u p + a * p.2 := by rfl

/-- Scaling transformation on stress `σ̃(y, t) = σ(y / κ, t / κ)` generated by `X₅`. -/
noncomputable def dilateX5Sigma (κ : ℝ) (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := σ (p.1 / κ, p.2 / κ)

/-- Scaling transformation on displacement `ũ(y, t) = κ u(y / κ, t / κ)` generated by `X₅`. -/
noncomputable def dilateX5U (κ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := κ * u (p.1 / κ, p.2 / κ)

/-- Scaled planar domain `{ (y, t) | (y / κ, t / κ) ∈ Ω }` associated with `X₅`. -/
noncomputable def dilateX5Domain (κ : ℝ) (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 / κ, p.2 / κ) ∈ Ω}

/-- Function-level definition of `dilateX5Sigma`. -/
theorem dilateX5Sigma_def (κ : ℝ) (σ : ℝ × ℝ → ℝ) :
    dilateX5Sigma κ σ = fun p ↦ σ (p.1 / κ, p.2 / κ) := by rfl

/-- Pointwise evaluation of `dilateX5Sigma`. -/
@[simp] theorem dilateX5Sigma_apply (κ : ℝ) (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dilateX5Sigma κ σ p = σ (p.1 / κ, p.2 / κ) := by rfl

/-- Function-level definition of `dilateX5U`. -/
theorem dilateX5U_def (κ : ℝ) (u : ℝ × ℝ → ℝ) :
    dilateX5U κ u = fun p ↦ κ * u (p.1 / κ, p.2 / κ) := by rfl

/-- Pointwise evaluation of `dilateX5U`. -/
@[simp] theorem dilateX5U_apply (κ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dilateX5U κ u p = κ * u (p.1 / κ, p.2 / κ) := by rfl

/-- Membership characterization of `dilateX5Domain`. -/
@[simp] theorem mem_dilateX5Domain {κ : ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ dilateX5Domain κ Ω ↔ (p.1 / κ, p.2 / κ) ∈ Ω := by rfl

private lemma partialFst_shift (f : ℝ × ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ)
    (hf : ContDiffAt ℝ 1 f (p.1 - a, p.2 - b)) :
    partialFst (fun q : ℝ × ℝ ↦ f (q.1 - a, q.2 - b)) p = partialFst f (p.1 - a, p.2 - b) := by
  have h1 : DifferentiableAt ℝ (fun x ↦ f (x, p.2 - b)) (p.1 - a) :=
    (hf.comp (p.1 - a) (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt one_ne_zero
  have hcomp := h1.hasDerivAt.comp p.1 ((hasDerivAt_id p.1).sub_const a)
  dsimp only [Function.comp_def, id_eq] at hcomp
  rw [partialFst_def, partialFst_def, hcomp.deriv]; ring

private lemma partialSnd_shift (f : ℝ × ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ)
    (hf : ContDiffAt ℝ 1 f (p.1 - a, p.2 - b)) :
    partialSnd (fun q : ℝ × ℝ ↦ f (q.1 - a, q.2 - b)) p = partialSnd f (p.1 - a, p.2 - b) := by
  have h1 : DifferentiableAt ℝ (fun t ↦ f (p.1 - a, t)) (p.2 - b) :=
    (hf.comp (p.2 - b) (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt one_ne_zero
  have hcomp := h1.hasDerivAt.comp p.2 ((hasDerivAt_id p.2).sub_const b)
  dsimp only [Function.comp_def, id_eq] at hcomp
  rw [partialSnd_def, partialSnd_def, hcomp.deriv]; ring

private lemma isConstitutiveSolOn_shift_xy {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (a b : ℝ) (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n {p : ℝ × ℝ | (p.1 - a, p.2 - b) ∈ Ω}
      (fun p ↦ σ (p.1 - a, p.2 - b)) (fun p ↦ u (p.1 - a, p.2 - b)) := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ, hu, heq⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 - a, p.2 - b) ∈ Ω}
  have hS : IsOpen S := hΩ.preimage
    ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
  have hmap : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k (fun p : ℝ × ℝ ↦ (p.1 - a, p.2 - b)) :=
    (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
  refine isConstitutiveSolOn_iff.mpr ⟨hS, hδ, hσ.comp hmap.contDiffOn (fun _ hp ↦ hp),
    hu.comp hmap.contDiffOn (fun _ hp ↦ hp), fun p hp ↦ ?_⟩
  have hσ1 : ContDiffAt ℝ 1 σ (p.1 - a, p.2 - b) := hσ.contDiffAt (hΩ.mem_nhds hp)
  have hu1 : ContDiffAt ℝ 1 u (p.1 - a, p.2 - b) :=
    (hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hp)
  have hsnd_eq : Set.EqOn (partialSnd (fun q : ℝ × ℝ ↦ u (q.1 - a, q.2 - b)))
      (fun q : ℝ × ℝ ↦ partialSnd u (q.1 - a, q.2 - b)) S := fun q hq ↦
    partialSnd_shift u a b q ((hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq))
  rw [partialFst_shift σ a b p hσ1, partialFst_shift u a b p hu1,
    partialSnd_congrOn hS hp hsnd_eq,
    partialSnd_shift (partialSnd u) a b p ((hu.partialSnd hΩ).contDiffAt (hΩ.mem_nhds hp))]
  exact heq (p.1 - a, p.2 - b) hp

/-- Spatial translation `(y, t, σ, u) ↦ (y + a, t, σ, u)` generated by `X₁` preserves
`IsConstitutiveSolOn δ 1 n`. -/
theorem isConstitutiveSolOn_transY {δ n : ℝ} (a : ℝ) {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ 1 n Ω σ u) :
    IsConstitutiveSolOn δ 1 n (transYDomain a Ω) (transYField a σ) (transYField a u) ∧
      ∀ p : ℝ × ℝ, graphPoint (transYField a σ) (transYField a u) (p.1 + a, p.2) =
        ![p.1 + a, p.2, σ p, u p] :=
  ⟨by simpa [transYDomain, transYField_def] using isConstitutiveSolOn_shift_xy a 0 hsol,
    fun p ↦ by ext k; fin_cases k <;> simp⟩

/-- Temporal translation `(y, t, σ, u) ↦ (y, t + a, σ, u)` generated by `X₂` preserves
`IsConstitutiveSolOn δ 1 n`. -/
theorem isConstitutiveSolOn_transT {δ n : ℝ} (a : ℝ) {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ 1 n Ω σ u) :
    IsConstitutiveSolOn δ 1 n (transTDomain a Ω) (transTField a σ) (transTField a u) ∧
      ∀ p : ℝ × ℝ, graphPoint (transTField a σ) (transTField a u) (p.1, p.2 + a) =
        ![p.1, p.2 + a, σ p, u p] :=
  ⟨by simpa [transTDomain, transTField_def] using isConstitutiveSolOn_shift_xy 0 a hsol,
    fun p ↦ by ext k; fin_cases k <;> simp⟩

/-- Constant displacement shift `(y, t, σ, u) ↦ (y, t, σ, u + a)` generated by `X₃` preserves
`IsConstitutiveSolOn δ 1 n`. -/
theorem isConstitutiveSolOn_shiftU {δ n : ℝ} (a : ℝ) {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ 1 n Ω σ u) :
    IsConstitutiveSolOn δ 1 n Ω σ (shiftU a u) ∧
      ∀ p : ℝ × ℝ, graphPoint σ (shiftU a u) p = ![p.1, p.2, σ p, u p + a] := by
  refine ⟨?_, fun p ↦ by ext k; fin_cases k <;> simp⟩
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ, hu, heq⟩
  refine isConstitutiveSolOn_iff.mpr ⟨hΩ, hδ, hσ, hu.add contDiffOn_const, fun p hp ↦ ?_⟩
  have hu_y : partialFst (shiftU a u) p = partialFst u p := by
    rw [shiftU_def, (hu.of_le (by norm_num)).partialFst_add contDiffOn_const hΩ hp,
      partialFst_const, add_zero]
  have hsnd : Set.EqOn (partialSnd (shiftU a u)) (partialSnd u) Ω := fun q hq ↦ by
    rw [shiftU_def, (hu.of_le (by norm_num)).partialSnd_add contDiffOn_const hΩ hq,
      partialSnd_const, add_zero]
  rw [partialSnd_congrOn hΩ hp hsnd, hu_y]; exact heq p hp

/-- Time-linear displacement boost `(y, t, σ, u) ↦ (y, t, σ, u + a t)` generated by `X₄`
preserves `IsConstitutiveSolOn δ 1 n`. -/
theorem isConstitutiveSolOn_boostU {δ n : ℝ} (a : ℝ) {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ 1 n Ω σ u) :
    IsConstitutiveSolOn δ 1 n Ω σ (boostU a u) ∧
      ∀ p : ℝ × ℝ, graphPoint σ (boostU a u) p = ![p.1, p.2, σ p, u p + a * p.2] := by
  refine ⟨?_, fun p ↦ by ext k; fin_cases k <;> simp⟩
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ, hu, heq⟩
  have hlin : ∀ {k : WithTop ℕ∞}, ContDiffOn ℝ k (fun q : ℝ × ℝ ↦ a * q.2) Ω :=
    contDiffOn_const.mul contDiffOn_snd
  refine isConstitutiveSolOn_iff.mpr ⟨hΩ, hδ, hσ, hu.add hlin, fun p hp ↦ ?_⟩
  have hu_y : partialFst (boostU a u) p = partialFst u p := by
    rw [boostU_def, (hu.of_le (by norm_num)).partialFst_add hlin hΩ hp]; simp [partialFst_def]
  have hsnd : Set.EqOn (partialSnd (boostU a u)) (fun q ↦ partialSnd u q + a) Ω := fun q hq ↦ by
    rw [boostU_def, (hu.of_le (by norm_num)).partialSnd_add hlin hΩ hq]
    have hd : partialSnd (fun r : ℝ × ℝ ↦ a * r.2) q = a := by rw [partialSnd_def]; simp
    rw [hd]
  have hu_tt : partialSnd (partialSnd (boostU a u)) p = partialSnd (partialSnd u) p := by
    rw [partialSnd_congrOn hΩ hp hsnd,
      (hu.partialSnd hΩ).partialSnd_add contDiffOn_const hΩ hp, partialSnd_const, add_zero]
  rw [hu_y, hu_tt]; exact heq p hp

/-- Scaling transformation `(y / κ, t / κ, σ, κ u)` generated by `X₅` preserves
`IsConstitutiveSolOn δ 1 n` for all `κ ≠ 0`, and coincides with `scaleSigma κ 0 1 n` and
`scaleU κ 0 1 n` for `κ > 0`. -/
theorem isConstitutiveSolOn_dilateX5 {δ n κ : ℝ} (hκ : κ ≠ 0) {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hsol : IsConstitutiveSolOn δ 1 n Ω σ u) :
    IsConstitutiveSolOn δ 1 n (dilateX5Domain κ Ω) (dilateX5Sigma κ σ) (dilateX5U κ u) ∧
      (0 < κ → dilateX5Sigma κ σ = scaleSigma κ 0 1 n σ ∧
        dilateX5U κ u = scaleU κ 0 1 n u ∧ dilateX5Domain κ Ω = scaleDomain κ 0 1 n Ω) := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ, hu, heq⟩
    have hΩ' : IsOpen (dilateX5Domain κ Ω) := hΩ.preimage
      ((continuous_fst.div_const κ).prodMk (continuous_snd.div_const κ))
    have hmap : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k (fun q : ℝ × ℝ ↦ (q.1 / κ, q.2 / κ)) :=
      (contDiff_fst.div_const κ).prodMk (contDiff_snd.div_const κ)
    refine isConstitutiveSolOn_iff.mpr ⟨hΩ', hδ, hσ.comp hmap.contDiffOn (fun _ hp ↦ hp),
      contDiffOn_const.mul (hu.comp hmap.contDiffOn fun _ hp ↦ hp), fun p hp ↦ ?_⟩
    have hp_mem : (p.1 / κ, p.2 / κ) ∈ Ω := hp
    have hdfst (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ 1 f (p.1 / κ, p.2 / κ)) :
        partialFst (fun q : ℝ × ℝ ↦ f (q.1 / κ, q.2 / κ)) p =
          (1 / κ) * partialFst f (p.1 / κ, p.2 / κ) := by
      have h1 : DifferentiableAt ℝ (fun x ↦ f (x, p.2 / κ)) (p.1 / κ) :=
        (hf.comp (p.1 / κ) (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt
          one_ne_zero
      have hc := h1.hasDerivAt.comp p.1 ((hasDerivAt_id p.1).div_const κ)
      dsimp only [Function.comp_def, id_eq] at hc
      rw [partialFst_def, partialFst_def, hc.deriv]; ring
    have hdsnd (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (hf : ContDiffAt ℝ 1 f (q.1 / κ, q.2 / κ)) :
        partialSnd (fun r : ℝ × ℝ ↦ f (r.1 / κ, r.2 / κ)) q =
          (1 / κ) * partialSnd f (q.1 / κ, q.2 / κ) := by
      have h1 : DifferentiableAt ℝ (fun t ↦ f (q.1 / κ, t)) (q.2 / κ) :=
        (hf.comp (q.2 / κ) (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt
          one_ne_zero
      have hc := h1.hasDerivAt.comp q.2 ((hasDerivAt_id q.2).div_const κ)
      dsimp only [Function.comp_def, id_eq] at hc
      rw [partialSnd_def, partialSnd_def, hc.deriv]; ring
    have hσ_y := hdfst σ (hσ.contDiffAt (hΩ.mem_nhds hp_mem))
    have hu_y : partialFst (dilateX5U κ u) p = partialFst u (p.1 / κ, p.2 / κ) := by
      have hsmul : partialFst (dilateX5U κ u) p =
          κ * partialFst (fun q : ℝ × ℝ ↦ u (q.1 / κ, q.2 / κ)) p := by
        simpa [dilateX5U_def, smul_eq_mul] using
          partialFst_const_smul κ (fun q : ℝ × ℝ ↦ u (q.1 / κ, q.2 / κ)) p
      rw [hsmul, hdfst u ((hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hp_mem))]
      field_simp [hκ]
    have hsnd_eq : Set.EqOn (partialSnd (dilateX5U κ u))
        (fun q ↦ partialSnd u (q.1 / κ, q.2 / κ)) (dilateX5Domain κ Ω) := fun q hq ↦ by
      have hsmul : partialSnd (dilateX5U κ u) q =
          κ * partialSnd (fun r : ℝ × ℝ ↦ u (r.1 / κ, r.2 / κ)) q := by
        simpa [dilateX5U_def, smul_eq_mul] using
          partialSnd_const_smul κ (fun r : ℝ × ℝ ↦ u (r.1 / κ, r.2 / κ)) q
      rw [hsmul, hdsnd u q ((hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq))]
      field_simp [hκ]
    have hu_tt : partialSnd (partialSnd (dilateX5U κ u)) p =
        (1 / κ) * partialSnd (partialSnd u) (p.1 / κ, p.2 / κ) := by
      rw [partialSnd_congrOn hΩ' hp hsnd_eq,
        hdsnd (partialSnd u) p ((hu.partialSnd hΩ).contDiffAt (hΩ.mem_nhds hp_mem))]
    rcases heq (p.1 / κ, p.2 / κ) hp_mem with ⟨he1, he2⟩
    exact ⟨by rw [dilateX5Sigma_def, hσ_y, hu_tt, he1]; ring,
      by rw [hu_y, dilateX5Sigma_apply, he2]⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      (ext p; simp [scaleSigma_apply, scaleU_apply, mem_scaleDomain, Real.rpow_neg_one,
        div_eq_inv_mul])

end Papers.arxiv_2409_15593
