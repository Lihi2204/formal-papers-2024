module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Fundamental Theorems for Timelike Surfaces in the Minkowski 4-Space", arXiv:2403.06721,
   https://arxiv.org/abs/2403.06721, DOI: https://doi.org/10.7546/CRABS.2024.02.01. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06721.TimelikeSurface

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


/-!
# Causal Surface Geometry, Gauss--Weingarten Formulas, and Adapted Frames in `ℝ⁴₁`

Differential-geometric invariants and adapted moving frames for surfaces in Minkowski 4-space
$\mathbb{R}^4_1$:

1. Causal classification of smooth surface immersions (`IsTimelikeSurface`, `IsSpacelikeSurface`,
   `IsLightlikeSurface`) via the first fundamental form discriminant `E G - F²`, together with
   Gauss and Weingarten decompositions (`tangentConn`, `secondFundForm`, `normalConn`,
   `shapeOperator`, `ambientDeriv`, `gauss_formula`, `weingarten_formula`).
2. Local existence of adapted geometric frames `{x, y, n₁, n₂}` away from minimal points (`H ≠ 0`),
   sign reversal `n₂ ↦ -n₂`, uniqueness up to sign of `n₂` on open balls
   (`adaptedGeomFrame_n2_unique_on_ball`), and coordinate-swap symmetry (`isotropicParam_swap_uv`).

## Main declarations

- `Papers.arxiv_2403_06721.firstFundFormE`, `Papers.arxiv_2403_06721.firstFundFormF`,
  `Papers.arxiv_2403_06721.firstFundFormG`, `Papers.arxiv_2403_06721.tangentPlane`,
  `Papers.arxiv_2403_06721.mem_tangentPlane_iff`,
  `Papers.arxiv_2403_06721.IsRegularSurfaceImmersion`,
  `Papers.arxiv_2403_06721.IsTimelikeSurface`, `Papers.arxiv_2403_06721.IsSpacelikeSurface`,
  `Papers.arxiv_2403_06721.IsLightlikeSurface`,
  `Papers.arxiv_2403_06721.isTimelikeSurface_iff_det_neg`,
  `Papers.arxiv_2403_06721.isSpacelikeSurface_iff_det_pos`,
  `Papers.arxiv_2403_06721.isLightlikeSurface_iff_det_eq_zero`,
  `Papers.arxiv_2403_06721.isTimelikeSurface_of_isotropic`.
- `Papers.arxiv_2403_06721.tangentProj`, `Papers.arxiv_2403_06721.normalProj`,
  `Papers.arxiv_2403_06721.secondFundForm`, `Papers.arxiv_2403_06721.tangentConn`,
  `Papers.arxiv_2403_06721.normalConn`, `Papers.arxiv_2403_06721.shapeOperator`,
  `Papers.arxiv_2403_06721.ambientDeriv`, `Papers.arxiv_2403_06721.IsMinimalSurface`,
  `Papers.arxiv_2403_06721.secondFundForm_formulas`,
  `Papers.arxiv_2403_06721.tangentConn_formulas`,
  `Papers.arxiv_2403_06721.invGamma_eq_directional_log`,
  `Papers.arxiv_2403_06721.normalConn_and_shapeOperator_formulas`,
  `Papers.arxiv_2403_06721.gauss_formula`, `Papers.arxiv_2403_06721.weingarten_formula`.
- `Papers.arxiv_2403_06721.exists_local_adaptedGeomFrame`,
  `Papers.arxiv_2403_06721.adaptedGeomFrame_neg_n2`,
  `Papers.arxiv_2403_06721.adaptedGeomFrame_n2_unique_on_ball`,
  `Papers.arxiv_2403_06721.isotropicParam_swap_uv`.

## Source correspondence

- `main.tex` (`arXiv:2403.06721`): Section 2 (causal surface types,
  Gauss--Weingarten formulas, Remark 2.1).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Metric Set

namespace Papers.arxiv_2403_06721

/-! ### 1. Causal Classification and Gauss--Weingarten Geometry -/

section CausalAndGaussWeingarten

/-- First fundamental form coefficient `E = ⟨z_u, z_u⟩`. -/
noncomputable def firstFundFormE (z : ℝ × ℝ → R41) (p : ℝ × ℝ) : ℝ :=
  minkowskiInner (du z p) (du z p)

/-- First fundamental form coefficient `F = ⟨z_u, z_v⟩`. -/
noncomputable def firstFundFormF (z : ℝ × ℝ → R41) (p : ℝ × ℝ) : ℝ :=
  minkowskiInner (du z p) (dv z p)

/-- First fundamental form coefficient `G = ⟨z_v, z_v⟩`. -/
noncomputable def firstFundFormG (z : ℝ × ℝ → R41) (p : ℝ × ℝ) : ℝ :=
  minkowskiInner (dv z p) (dv z p)

theorem firstFundFormE_def (z : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    firstFundFormE z p = minkowskiInner (du z p) (du z p) := rfl

theorem firstFundFormF_def (z : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    firstFundFormF z p = minkowskiInner (du z p) (dv z p) := rfl

theorem firstFundFormG_def (z : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    firstFundFormG z p = minkowskiInner (dv z p) (dv z p) := rfl

/-- Tangent plane `T_p M² = span{z_u(p), z_v(p)}` in `ℝ⁴₁`. -/
noncomputable def tangentPlane (z : ℝ × ℝ → R41) (p : ℝ × ℝ) : Submodule ℝ R41 :=
  Submodule.span ℝ {du z p, dv z p}

theorem tangentPlane_def (z : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    tangentPlane z p = Submodule.span ℝ {du z p, dv z p} := rfl

/-- Coordinate characterization of membership in the tangent plane `span{z_u(p), z_v(p)}`. -/
theorem mem_tangentPlane_iff {z : ℝ × ℝ → R41} {p : ℝ × ℝ} {w : R41} :
    w ∈ tangentPlane z p ↔ ∃ a b : ℝ, w = a • du z p + b • dv z p := by
  rw [tangentPlane_def, Set.pair_comm, Submodule.mem_span_pair]
  simp only [eq_comm, add_comm]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩, fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩⟩

private lemma minkowskiQuad_tangent_combo (z : ℝ × ℝ → R41) (p : ℝ × ℝ) (a b : ℝ) :
    minkowskiQuad (a • du z p + b • dv z p) =
      a ^ 2 * firstFundFormE z p + 2 * a * b * firstFundFormF z p +
        b ^ 2 * firstFundFormG z p := by
  rw [← minkowskiInner_self, firstFundFormE_def, firstFundFormF_def, firstFundFormG_def]
  simp only [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_smul_left,
    minkowskiInner_smul_right, minkowskiInner_comm (dv z p) (du z p)]
  ring

/-- Regularity predicate: `z_u(p)` and `z_v(p)` are linearly independent at every `p ∈ D`. -/
def IsRegularSurfaceImmersion (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) : Prop :=
  ∀ p ∈ D, LinearIndependent ℝ ![du z p, dv z p]

theorem isRegularSurfaceImmersion_iff (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) :
    IsRegularSurfaceImmersion D z ↔
      ∀ p ∈ D, ∀ a b : ℝ, a • du z p + b • dv z p = 0 → a = 0 ∧ b = 0 := by
  refine ⟨fun h p hp a b hab ↦ ?_, fun h p hp ↦ ?_⟩
  · have h' := Fintype.linearIndependent_iff.mp (h p hp)
    have hc : ∑ i : Fin 2, ![a, b] i • ![du z p, dv z p] i = 0 := by
      simpa [Fin.sum_univ_two] using hab
    exact ⟨by simpa using h' ![a, b] hc 0, by simpa using h' ![a, b] hc 1⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hab : c 0 • du z p + c 1 • dv z p = 0 := by simpa [Fin.sum_univ_two] using hc
    rcases h p hp (c 0) (c 1) hab with ⟨h0, h1⟩
    fin_cases i <;> assumption

/-- A surface is timelike if `⟨·, ·⟩` restricted to each tangent space is indefinite. -/
def IsTimelikeSurface (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) : Prop :=
  ∀ p ∈ D, (∃ v ∈ tangentPlane z p, minkowskiQuad v < 0) ∧
    (∃ w ∈ tangentPlane z p, 0 < minkowskiQuad w)

/-- A regular surface is spacelike if `⟨·, ·⟩` restricted to each tangent space is positive
definite. -/
def IsSpacelikeSurface (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) : Prop :=
  IsRegularSurfaceImmersion D z ∧
    ∀ p ∈ D, ∀ v ∈ tangentPlane z p, v ≠ 0 → 0 < minkowskiQuad v

/-- A regular surface is lightlike if `⟨·, ·⟩` restricted to each tangent space is degenerate. -/
def IsLightlikeSurface (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) : Prop :=
  IsRegularSurfaceImmersion D z ∧
    ∀ p ∈ D, ∃ v ∈ tangentPlane z p, v ≠ 0 ∧ ∀ w ∈ tangentPlane z p, minkowskiInner v w = 0

theorem isTimelikeSurface_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) :
    IsTimelikeSurface D z =
      (∀ p ∈ D, (∃ v ∈ tangentPlane z p, minkowskiQuad v < 0) ∧
        (∃ w ∈ tangentPlane z p, 0 < minkowskiQuad w)) := rfl

theorem isSpacelikeSurface_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) :
    IsSpacelikeSurface D z =
      (IsRegularSurfaceImmersion D z ∧
        ∀ p ∈ D, ∀ v ∈ tangentPlane z p, v ≠ 0 → 0 < minkowskiQuad v) := rfl

theorem isLightlikeSurface_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) :
    IsLightlikeSurface D z =
      (IsRegularSurfaceImmersion D z ∧
        ∀ p ∈ D, ∃ v ∈ tangentPlane z p, v ≠ 0 ∧
          ∀ w ∈ tangentPlane z p, minkowskiInner v w = 0) := rfl

private lemma det_neg_of_indefinite_quad {E F G : ℝ}
    (hneg : ∃ a b : ℝ, a ^ 2 * E + 2 * a * b * F + b ^ 2 * G < 0)
    (hpos : ∃ c d : ℝ, 0 < c ^ 2 * E + 2 * c * d * F + d ^ 2 * G) :
    E * G - F ^ 2 < 0 := by
  by_contra hge
  push Not at hge
  rcases hneg with ⟨a, b, hab⟩
  rcases hpos with ⟨c, d, hcd⟩
  by_cases hE : E = 0
  · subst hE
    have hF : F = 0 := by nlinarith [sq_nonneg F]
    subst hF
    simp only [mul_zero, add_zero, zero_add] at hab hcd
    have hG1 : G < 0 := by nlinarith [sq_nonneg b]
    have hG2 : 0 < G := by nlinarith [sq_nonneg d]
    linarith
  · rcases lt_or_gt_of_ne hE with hElt | hEgt
    · have hsq : E * (c ^ 2 * E + 2 * c * d * F + d ^ 2 * G) =
          (c * E + d * F) ^ 2 + d ^ 2 * (E * G - F ^ 2) := by ring
      have hrhs : 0 ≤ (c * E + d * F) ^ 2 + d ^ 2 * (E * G - F ^ 2) := by positivity
      have hlhs : E * (c ^ 2 * E + 2 * c * d * F + d ^ 2 * G) < 0 :=
        mul_neg_of_neg_of_pos hElt hcd
      linarith
    · have hsq : E * (a ^ 2 * E + 2 * a * b * F + b ^ 2 * G) =
          (a * E + b * F) ^ 2 + b ^ 2 * (E * G - F ^ 2) := by ring
      have hrhs : 0 ≤ (a * E + b * F) ^ 2 + b ^ 2 * (E * G - F ^ 2) := by positivity
      have hlhs : E * (a ^ 2 * E + 2 * a * b * F + b ^ 2 * G) < 0 :=
        mul_neg_of_pos_of_neg hEgt hab
      linarith

/-- Characterization of timelike surfaces by `E G - F² < 0`. -/
theorem isTimelikeSurface_iff_det_neg (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) :
    IsTimelikeSurface D z ↔
      ∀ p ∈ D, firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2 < 0 := by
  rw [isTimelikeSurface_def]
  constructor
  · intro h p hp
    rcases h p hp with ⟨⟨v, hv, hvn⟩, ⟨w, hw, hwp⟩⟩
    obtain ⟨a, b, rfl⟩ := mem_tangentPlane_iff.mp hv
    obtain ⟨c, d, rfl⟩ := mem_tangentPlane_iff.mp hw
    rw [minkowskiQuad_tangent_combo] at hvn hwp
    exact det_neg_of_indefinite_quad ⟨a, b, hvn⟩ ⟨c, d, hwp⟩
  · intro h p hp
    set E := firstFundFormE z p
    set F := firstFundFormF z p
    set G := firstFundFormG z p
    have hdet : E * G - F ^ 2 < 0 := h p hp
    refine ⟨?_, ?_⟩
    · by_cases hE : E < 0
      · refine ⟨1 • du z p + 0 • dv z p, mem_tangentPlane_iff.mpr ⟨1, 0, rfl⟩, ?_⟩
        rw [minkowskiQuad_tangent_combo]; simpa [E] using hE
      · push Not at hE
        by_cases hE0 : E = 0
        · have hF0 : F ≠ 0 := fun hF ↦ by rw [hE0, hF] at hdet; norm_num at hdet
          refine ⟨(-(G + 1) / (2 * F)) • du z p + 1 • dv z p,
            mem_tangentPlane_iff.mpr ⟨-(G + 1) / (2 * F), 1, rfl⟩, ?_⟩
          rw [minkowskiQuad_tangent_combo]
          change (-(G + 1) / (2 * F)) ^ 2 * E +
            2 * (-(G + 1) / (2 * F)) * 1 * F + 1 ^ 2 * G < 0
          rw [hE0]
          have hcalc : (-(G + 1) / (2 * F)) ^ 2 * 0 +
              2 * (-(G + 1) / (2 * F)) * 1 * F + 1 ^ 2 * G = -1 := by
            field_simp [hF0]; ring
          linarith
        · have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hE0)
          refine ⟨(-F) • du z p + E • dv z p, mem_tangentPlane_iff.mpr ⟨-F, E, rfl⟩, ?_⟩
          rw [minkowskiQuad_tangent_combo]
          have hcalc : (-F) ^ 2 * E + 2 * (-F) * E * F + E ^ 2 * G = E * (E * G - F ^ 2) := by
            ring
          change (-F) ^ 2 * E + 2 * (-F) * E * F + E ^ 2 * G < 0
          rw [hcalc]
          exact mul_neg_of_pos_of_neg hEpos hdet
    · by_cases hE : 0 < E
      · refine ⟨1 • du z p + 0 • dv z p, mem_tangentPlane_iff.mpr ⟨1, 0, rfl⟩, ?_⟩
        rw [minkowskiQuad_tangent_combo]; simpa [E] using hE
      · push Not at hE
        by_cases hE0 : E = 0
        · have hF0 : F ≠ 0 := fun hF ↦ by rw [hE0, hF] at hdet; norm_num at hdet
          refine ⟨((1 - G) / (2 * F)) • du z p + 1 • dv z p,
            mem_tangentPlane_iff.mpr ⟨(1 - G) / (2 * F), 1, rfl⟩, ?_⟩
          rw [minkowskiQuad_tangent_combo]
          change 0 < ((1 - G) / (2 * F)) ^ 2 * E +
            2 * ((1 - G) / (2 * F)) * 1 * F + 1 ^ 2 * G
          rw [hE0]
          have hcalc : ((1 - G) / (2 * F)) ^ 2 * 0 +
              2 * ((1 - G) / (2 * F)) * 1 * F + 1 ^ 2 * G = 1 := by
            field_simp [hF0]; ring
          linarith
        · have hEneg : E < 0 := lt_of_le_of_ne hE hE0
          refine ⟨(-F) • du z p + E • dv z p, mem_tangentPlane_iff.mpr ⟨-F, E, rfl⟩, ?_⟩
          rw [minkowskiQuad_tangent_combo]
          have hcalc : (-F) ^ 2 * E + 2 * (-F) * E * F + E ^ 2 * G = E * (E * G - F ^ 2) := by
            ring
          change 0 < (-F) ^ 2 * E + 2 * (-F) * E * F + E ^ 2 * G
          rw [hcalc]
          exact mul_pos_of_neg_of_neg hEneg hdet

/-- Characterization of spacelike surfaces by `E > 0` and `E G - F² > 0`. -/
theorem isSpacelikeSurface_iff_det_pos (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) :
    IsSpacelikeSurface D z ↔
      ∀ p ∈ D, 0 < firstFundFormE z p ∧
        0 < firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2 := by
  rw [isSpacelikeSurface_def, isRegularSurfaceImmersion_iff]
  constructor
  · rintro ⟨hreg, hpos⟩ p hp
    by_cases hzero : du z p = 0
    · exact absurd (hreg p hp 1 0 (by simp [hzero])).1 one_ne_zero
    · have hE : 0 < firstFundFormE z p := by
        have hq := hpos p hp (1 • du z p + 0 • dv z p) (mem_tangentPlane_iff.mpr ⟨1, 0, rfl⟩)
          (by simpa using hzero)
        rw [minkowskiQuad_tangent_combo] at hq
        simpa [firstFundFormE] using hq
      have hvec : (-firstFundFormF z p) • du z p + firstFundFormE z p • dv z p ≠ 0 := fun hv ↦
        by linarith [(hreg p hp (-firstFundFormF z p) (firstFundFormE z p) hv).2]
      have hq := hpos p hp _
        (mem_tangentPlane_iff.mpr ⟨-firstFundFormF z p, firstFundFormE z p, rfl⟩) hvec
      rw [minkowskiQuad_tangent_combo] at hq
      have hcalc : (-firstFundFormF z p) ^ 2 * firstFundFormE z p +
          2 * (-firstFundFormF z p) * firstFundFormE z p * firstFundFormF z p +
          firstFundFormE z p ^ 2 * firstFundFormG z p =
          firstFundFormE z p * (firstFundFormE z p * firstFundFormG z p -
            firstFundFormF z p ^ 2) := by ring
      rw [hcalc] at hq
      exact ⟨hE, pos_of_mul_pos_right hq (le_of_lt hE)⟩
  · intro h
    refine ⟨fun p hp a b hab ↦ ?_, fun p hp v hv hv0 ↦ ?_⟩
    · obtain ⟨hE, hdet⟩ := h p hp
      have hq : minkowskiQuad (a • du z p + b • dv z p) = 0 := by
        rw [hab, ← minkowskiInner_self, minkowskiInner_zero_left]
      rw [minkowskiQuad_tangent_combo] at hq
      have hsq : (a * firstFundFormE z p + b * firstFundFormF z p) ^ 2 +
          b ^ 2 * (firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2) = 0 := by
        linear_combination firstFundFormE z p * hq
      have hb0 : b ^ 2 * (firstFundFormE z p * firstFundFormG z p -
          firstFundFormF z p ^ 2) = 0 := by
        nlinarith [sq_nonneg (a * firstFundFormE z p + b * firstFundFormF z p)]
      have hb : b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hb0).resolve_right (ne_of_gt hdet))
      have ha : a = 0 := by
        have ha1 : a * firstFundFormE z p + b * firstFundFormF z p = 0 := by
          nlinarith [sq_nonneg b, hdet]
        rw [hb, zero_mul, add_zero] at ha1
        exact (mul_eq_zero.mp ha1).resolve_right (ne_of_gt hE)
      exact ⟨ha, hb⟩
    · obtain ⟨hE, hdet⟩ := h p hp
      obtain ⟨a, b, rfl⟩ := mem_tangentPlane_iff.mp hv
      have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h0; push Not at h0; apply hv0; rw [h0.1, h0.2, zero_smul, zero_smul, add_zero]
      rw [minkowskiQuad_tangent_combo]
      have hsq : firstFundFormE z p * (a ^ 2 * firstFundFormE z p +
          2 * a * b * firstFundFormF z p + b ^ 2 * firstFundFormG z p) =
          (a * firstFundFormE z p + b * firstFundFormF z p) ^ 2 +
            b ^ 2 * (firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2) := by
        ring
      have hpos_prod : 0 < (a * firstFundFormE z p + b * firstFundFormF z p) ^ 2 +
          b ^ 2 * (firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2) := by
        rcases hab_ne with ha | hb
        · by_cases hb0 : b = 0
          · have hzero : b ^ 2 * (firstFundFormE z p * firstFundFormG z p -
                firstFundFormF z p ^ 2) = 0 := by rw [hb0]; ring
            rw [hzero, add_zero, hb0, zero_mul, add_zero, sq_pos_iff]
            exact mul_ne_zero ha (ne_of_gt hE)
          · have hb2 : 0 < b ^ 2 * (firstFundFormE z p * firstFundFormG z p -
                firstFundFormF z p ^ 2) := mul_pos (sq_pos_of_ne_zero hb0) hdet
            linarith [sq_nonneg (a * firstFundFormE z p + b * firstFundFormF z p)]
        · have hb2 : 0 < b ^ 2 * (firstFundFormE z p * firstFundFormG z p -
              firstFundFormF z p ^ 2) := mul_pos (sq_pos_of_ne_zero hb) hdet
          linarith [sq_nonneg (a * firstFundFormE z p + b * firstFundFormF z p)]
      rw [← hsq] at hpos_prod
      exact pos_of_mul_pos_right hpos_prod (le_of_lt hE)

/-- Characterization of lightlike surfaces by `E G - F² = 0`. -/
theorem isLightlikeSurface_iff_det_eq_zero (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) :
    IsLightlikeSurface D z ↔ IsRegularSurfaceImmersion D z ∧
      ∀ p ∈ D, firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2 = 0 := by
  rw [isLightlikeSurface_def, isRegularSurfaceImmersion_iff]
  constructor
  · rintro ⟨hreg, hdeg⟩
    refine ⟨hreg, fun p hp ↦ ?_⟩
    obtain ⟨v, hv, hv0, hvorth⟩ := hdeg p hp
    obtain ⟨a, b, rfl⟩ := mem_tangentPlane_iff.mp hv
    have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0; push Not at h0; apply hv0; rw [h0.1, h0.2, zero_smul, zero_smul, add_zero]
    have h1 := hvorth (du z p) (mem_tangentPlane_iff.mpr ⟨1, 0, by simp⟩)
    have h2 := hvorth (dv z p) (mem_tangentPlane_iff.mpr ⟨0, 1, by simp⟩)
    simp only [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_comm (dv z p)
      (du z p)] at h1 h2
    change a * firstFundFormE z p + b * firstFundFormF z p = 0 at h1
    change a * firstFundFormF z p + b * firstFundFormG z p = 0 at h2
    rcases hab_ne with ha | hb
    · have hcalc : a * (firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2) =
          firstFundFormG z p * (a * firstFundFormE z p + b * firstFundFormF z p) -
            firstFundFormF z p * (a * firstFundFormF z p + b * firstFundFormG z p) := by ring
      rw [h1, h2, mul_zero, mul_zero, sub_self] at hcalc
      exact (mul_eq_zero.mp hcalc).resolve_left ha
    · have hcalc : b * (firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2) =
          firstFundFormE z p * (a * firstFundFormF z p + b * firstFundFormG z p) -
            firstFundFormF z p * (a * firstFundFormE z p + b * firstFundFormF z p) := by ring
      rw [h1, h2, mul_zero, mul_zero, sub_self] at hcalc
      exact (mul_eq_zero.mp hcalc).resolve_left hb
  · rintro ⟨hreg, hdet⟩
    refine ⟨hreg, fun p hp ↦ ?_⟩
    have hreg' := hreg p hp
    set E := firstFundFormE z p
    set F := firstFundFormF z p
    set G := firstFundFormG z p
    have hdet' : E * G - F ^ 2 = 0 := hdet p hp
    by_cases hE0 : E = 0 ∧ F = 0
    · refine ⟨du z p, mem_tangentPlane_iff.mpr ⟨1, 0, by simp⟩,
        fun h0 ↦ one_ne_zero (hreg' 1 0 (by simp [h0])).1, fun w hw ↦ ?_⟩
      obtain ⟨c, d, rfl⟩ := mem_tangentPlane_iff.mp hw
      simp only [minkowskiInner_add_right, minkowskiInner_smul_right]
      change c * E + d * F = 0
      rw [hE0.1, hE0.2, mul_zero, mul_zero, add_zero]
    · have hne : (-F) • du z p + E • dv z p ≠ 0 := fun hv ↦ by
        have hfe := hreg' (-F) E hv
        exact hE0 ⟨hfe.2, neg_eq_zero.mp hfe.1⟩
      refine ⟨(-F) • du z p + E • dv z p, mem_tangentPlane_iff.mpr ⟨-F, E, rfl⟩, hne,
        fun w hw ↦ ?_⟩
      obtain ⟨c, d, rfl⟩ := mem_tangentPlane_iff.mp hw
      simp only [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_smul_left,
        minkowskiInner_smul_right, minkowskiInner_comm (dv z p) (du z p)]
      change c * (-F * E + E * F) + d * (-F * F + E * G) = 0
      linear_combination d * hdet'

/-- Every isotropic timelike parametrization is a regular timelike surface with `E = 0`, `F = -f²`,
`G = 0`, and `E G - F² = -f⁴ < 0`. -/
theorem isTimelikeSurface_of_isotropic {D : Set (ℝ × ℝ)} {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ}
    (hiso : IsIsotropicTimelikeParam D z f) :
    IsRegularSurfaceImmersion D z ∧ IsTimelikeSurface D z ∧
      ∀ p ∈ D, firstFundFormE z p = 0 ∧ firstFundFormF z p = -(f p ^ 2) ∧
        firstFundFormG z p = 0 := by
  rw [isIsotropicTimelikeParam_def] at hiso
  rcases hiso with ⟨_, _, hf_pos, hxx, hxy, hyy⟩
  have hfund : ∀ p ∈ D, firstFundFormE z p = 0 ∧ firstFundFormF z p = -(f p ^ 2) ∧
      firstFundFormG z p = 0 := fun p hp ↦ ⟨hxx p hp, hxy p hp, hyy p hp⟩
  refine ⟨(isRegularSurfaceImmersion_iff D z).mpr fun p hp a b hab ↦ ?_,
    (isTimelikeSurface_iff_det_neg D z).mpr fun p hp ↦ ?_, hfund⟩
  · have h1 : minkowskiInner (a • du z p + b • dv z p) (du z p) = 0 := by
      rw [hab, minkowskiInner_zero_left]
    have h2 : minkowskiInner (a • du z p + b • dv z p) (dv z p) = 0 := by
      rw [hab, minkowskiInner_zero_left]
    simp only [minkowskiInner_add_left, minkowskiInner_smul_left, hxx p hp, hxy p hp, hyy p hp,
      minkowskiInner_comm (dv z p) (du z p)] at h1 h2
    have hf2 : -(f p ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (hf_pos p hp)))
    exact ⟨(mul_eq_zero.mp (by simpa using h2)).resolve_right hf2,
      (mul_eq_zero.mp (by simpa using h1)).resolve_right hf2⟩
  · rw [(hfund p hp).1, (hfund p hp).2.1, (hfund p hp).2.2]
    have hf4 : 0 < f p ^ 4 := pow_pos (hf_pos p hp) 4
    linarith

/-- Orthogonal projection onto the timelike tangent plane `span{x(p), y(p)}`. -/
noncomputable def tangentProj (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (w : R41) : R41 :=
  let x := isotropicUnitX z f p
  let y := isotropicUnitY z f p
  (-minkowskiInner w y) • x + (-minkowskiInner w x) • y

/-- Orthogonal projection onto the normal plane `T_p^\perp M²`. -/
noncomputable def normalProj (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (w : R41) : R41 :=
  w - tangentProj z f p w

/-- Second fundamental tensor `σ(u, v) = (D_{u} V)^\perp` evaluated on tangent vectors `u, v`. -/
noncomputable def secondFundForm (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u v : R41) : R41 :=
  let x := isotropicUnitX z f p
  let y := isotropicUnitY z f p
  let u₁ := -minkowskiInner u y
  let u₂ := -minkowskiInner u x
  let v₁ := -minkowskiInner v y
  let v₂ := -minkowskiInner v x
  (f p)⁻¹ • (
    (u₁ * v₁) • normalProj z f p (du (isotropicUnitX z f) p) +
    (u₁ * v₂) • normalProj z f p (du (isotropicUnitY z f) p) +
    (u₂ * v₁) • normalProj z f p (dv (isotropicUnitX z f) p) +
    (u₂ * v₂) • normalProj z f p (dv (isotropicUnitY z f) p))

/-- Induced intrinsic Levi-Civita connection `∇_u V = (D_u V)^\top`. -/
noncomputable def tangentConn (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u : R41) (V : ℝ × ℝ → R41) : R41 :=
  let x := isotropicUnitX z f p
  let y := isotropicUnitY z f p
  (f p)⁻¹ • (
    (-minkowskiInner u y) • tangentProj z f p (du V p) +
    (-minkowskiInner u x) • tangentProj z f p (dv V p))

/-- Induced normal connection `D_u ξ = (D_u ξ)^\perp`. -/
noncomputable def normalConn (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u : R41) (ξ : ℝ × ℝ → R41) : R41 :=
  let x := isotropicUnitX z f p
  let y := isotropicUnitY z f p
  (f p)⁻¹ • (
    (-minkowskiInner u y) • normalProj z f p (du ξ p) +
    (-minkowskiInner u x) • normalProj z f p (dv ξ p))

/-- Weingarten shape operator `A_ξ u = -(D_u ξ)^\top`. -/
noncomputable def shapeOperator (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (ξ u : R41) : R41 :=
  let x := isotropicUnitX z f p
  let y := isotropicUnitY z f p
  (f p)⁻¹ • (
    (-(minkowskiInner (normalProj z f p (du (isotropicUnitX z f) p)) ξ * (-minkowskiInner u y) +
       minkowskiInner (normalProj z f p (dv (isotropicUnitX z f) p)) ξ * (-minkowskiInner u x))) •
      y +
    (-(minkowskiInner (normalProj z f p (du (isotropicUnitY z f) p)) ξ * (-minkowskiInner u y) +
       minkowskiInner (normalProj z f p (dv (isotropicUnitY z f) p)) ξ * (-minkowskiInner u x))) •
      x)

/-- A surface is minimal on `D` if its mean curvature vector field vanishes identically on `D`. -/
def IsMinimalSurface (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ D, meanCurvVec z f p = 0

theorem tangentProj_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (w : R41) :
    tangentProj z f p w =
      (-minkowskiInner w (isotropicUnitY z f p)) • isotropicUnitX z f p +
      (-minkowskiInner w (isotropicUnitX z f p)) • isotropicUnitY z f p := rfl

theorem normalProj_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (w : R41) :
    normalProj z f p w = w - tangentProj z f p w := rfl

theorem secondFundForm_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (u v : R41) :
    secondFundForm z f p u v =
      (f p)⁻¹ • (
        ((-minkowskiInner u (isotropicUnitY z f p)) *
          (-minkowskiInner v (isotropicUnitY z f p))) •
          normalProj z f p (du (isotropicUnitX z f) p) +
        ((-minkowskiInner u (isotropicUnitY z f p)) *
          (-minkowskiInner v (isotropicUnitX z f p))) •
          normalProj z f p (du (isotropicUnitY z f) p) +
        ((-minkowskiInner u (isotropicUnitX z f p)) *
          (-minkowskiInner v (isotropicUnitY z f p))) •
          normalProj z f p (dv (isotropicUnitX z f) p) +
        ((-minkowskiInner u (isotropicUnitX z f p)) *
          (-minkowskiInner v (isotropicUnitX z f p))) •
          normalProj z f p (dv (isotropicUnitY z f) p)) := rfl

theorem tangentConn_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u : R41) (V : ℝ × ℝ → R41) :
    tangentConn z f p u V =
      (f p)⁻¹ • (
        (-minkowskiInner u (isotropicUnitY z f p)) • tangentProj z f p (du V p) +
        (-minkowskiInner u (isotropicUnitX z f p)) • tangentProj z f p (dv V p)) := rfl

theorem normalConn_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u : R41) (ξ : ℝ × ℝ → R41) :
    normalConn z f p u ξ =
      (f p)⁻¹ • (
        (-minkowskiInner u (isotropicUnitY z f p)) • normalProj z f p (du ξ p) +
        (-minkowskiInner u (isotropicUnitX z f p)) • normalProj z f p (dv ξ p)) := rfl

theorem shapeOperator_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ξ u : R41) :
    shapeOperator z f p ξ u =
      (f p)⁻¹ • (
        (-(minkowskiInner (normalProj z f p (du (isotropicUnitX z f) p)) ξ *
            (-minkowskiInner u (isotropicUnitY z f p)) +
           minkowskiInner (normalProj z f p (dv (isotropicUnitX z f) p)) ξ *
            (-minkowskiInner u (isotropicUnitX z f p)))) • isotropicUnitY z f p +
        (-(minkowskiInner (normalProj z f p (du (isotropicUnitY z f) p)) ξ *
            (-minkowskiInner u (isotropicUnitY z f p)) +
           minkowskiInner (normalProj z f p (dv (isotropicUnitY z f) p)) ξ *
            (-minkowskiInner u (isotropicUnitX z f p)))) • isotropicUnitX z f p) := rfl

theorem isMinimalSurface_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) :
    IsMinimalSurface D z f = (∀ p ∈ D, meanCurvVec z f p = 0) := rfl

private lemma normalProj_eq_of_geomFrame {x y n₁ n₂ w : R41}
    (hf : IsMinkowskiGeomFrame x y n₁ n₂) :
    w - ((-minkowskiInner w y) • x + (-minkowskiInner w x) • y) =
      (minkowskiInner w n₁) • n₁ + (minkowskiInner w n₂) • n₂ := by
  have hexp := eq_geomFrame_expansion hf w
  conv_lhs => arg 1; rw [hexp]
  module

private lemma inv_smul_smul_eq_self {f : ℝ} (hf : f ≠ 0) (v : R41) :
    f⁻¹ • (f • v) = v := by
  rw [smul_smul, inv_mul_cancel₀ hf, one_smul]

/-- Second fundamental tensor formulas along an adapted geometric frame:
`σ(x, x) = λ₁ n₁ + μ₁ n₂`, `σ(x, y) = -ν n₁`, `σ(y, y) = λ₂ n₁ + μ₂ n₂`. -/
theorem secondFundForm_formulas {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let x := isotropicUnitX z f p
    let y := isotropicUnitY z f p
    secondFundForm z f p x x = invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p ∧
    secondFundForm z f p x y = -invNu z f n₁ p • n₁ p ∧
    secondFundForm z f p y y = invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p ∧
    meanCurvVec z f p = -secondFundForm z f p x y := by
  intro x y
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfrp := hfr.2.2.1 p hp
  have hfrp' := hfrp
  obtain ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩ := hfrp'
  have hyx : minkowskiInner y x = -1 := (minkowskiInner_comm y x).trans hxy
  have hn21 : minkowskiInner (n₂ p) (n₁ p) = 0 := (minkowskiInner_comm _ _).trans hn12
  have hdux := du_isotropicUnitX hD hiso hfr hp
  have hduy := du_isotropicUnitY hD hiso hfr hp
  have hdvy := dv_isotropicUnitY hD hiso hfr hp
  have hpx : normalProj z f p (du (isotropicUnitX z f) p) =
      f p • (invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p) := by
    rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hdux]
    simp only [minkowskiInner_smul_left, minkowskiInner_add_left, hxn1, hn11, hn21,
      hxn2, hn12, hn22]
    module
  have hpxy : normalProj z f p (du (isotropicUnitY z f) p) =
      f p • (-invNu z f n₁ p • n₁ p) := by
    rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hduy]
    simp only [minkowskiInner_smul_left, minkowskiInner_sub_left, hyn1, hn11, hyn2, hn12]
    module
  have hpy : normalProj z f p (dv (isotropicUnitY z f) p) =
      f p • (invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p) := by
    rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hdvy]
    simp only [minkowskiInner_smul_left, minkowskiInner_add_left, hyn1, hn11, hn21,
      hyn2, hn12, hn22]
    module
  have hsxx : secondFundForm z f p x x = invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p := by
    rw [secondFundForm_def]
    change (f p)⁻¹ • (
      ((-minkowskiInner x y) * (-minkowskiInner x y)) •
        normalProj z f p (du (isotropicUnitX z f) p) +
      ((-minkowskiInner x y) * (-minkowskiInner x x)) •
        normalProj z f p (du (isotropicUnitY z f) p) +
      ((-minkowskiInner x x) * (-minkowskiInner x y)) •
        normalProj z f p (dv (isotropicUnitX z f) p) +
      ((-minkowskiInner x x) * (-minkowskiInner x x)) •
        normalProj z f p (dv (isotropicUnitY z f) p)) = _
    rw [hxx, hxy, hpx]
    simp only [neg_neg, neg_zero, mul_one, mul_zero, one_smul, zero_smul, add_zero,
      inv_smul_smul_eq_self hfne]
  have hsxy : secondFundForm z f p x y = -invNu z f n₁ p • n₁ p := by
    rw [secondFundForm_def]
    change (f p)⁻¹ • (
      ((-minkowskiInner x y) * (-minkowskiInner y y)) •
        normalProj z f p (du (isotropicUnitX z f) p) +
      ((-minkowskiInner x y) * (-minkowskiInner y x)) •
        normalProj z f p (du (isotropicUnitY z f) p) +
      ((-minkowskiInner x x) * (-minkowskiInner y y)) •
        normalProj z f p (dv (isotropicUnitX z f) p) +
      ((-minkowskiInner x x) * (-minkowskiInner y x)) •
        normalProj z f p (dv (isotropicUnitY z f) p)) = _
    rw [hxx, hxy, hyx, hyy, hpxy]
    simp only [neg_neg, neg_zero, mul_one, mul_zero, one_smul, zero_smul, zero_add, add_zero,
      inv_smul_smul_eq_self hfne]
  have hsyy : secondFundForm z f p y y = invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p := by
    rw [secondFundForm_def]
    change (f p)⁻¹ • (
      ((-minkowskiInner y y) * (-minkowskiInner y y)) •
        normalProj z f p (du (isotropicUnitX z f) p) +
      ((-minkowskiInner y y) * (-minkowskiInner y x)) •
        normalProj z f p (du (isotropicUnitY z f) p) +
      ((-minkowskiInner y x) * (-minkowskiInner y y)) •
        normalProj z f p (dv (isotropicUnitX z f) p) +
      ((-minkowskiInner y x) * (-minkowskiInner y x)) •
        normalProj z f p (dv (isotropicUnitY z f) p)) = _
    rw [hyx, hyy, hpy]
    simp only [neg_neg, neg_zero, mul_one, mul_zero, one_smul, zero_smul, zero_add,
      inv_smul_smul_eq_self hfne]
  refine ⟨hsxx, hsxy, hsyy, ?_⟩
  rw [hsxy, meanCurvVec_eq hD hiso hfr hp]
  simp

/-- Intrinsic Levi-Civita connection formulas along the null tangent frame:
`∇_x x = γ₁ x`, `∇_x y = -γ₁ y`, `∇_y x = -γ₂ x`, `∇_y y = γ₂ y`. -/
theorem tangentConn_formulas {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let x := isotropicUnitX z f
    let y := isotropicUnitY z f
    tangentConn z f p (x p) x = invGamma1 f p • x p ∧
    tangentConn z f p (x p) y = -invGamma1 f p • y p ∧
    tangentConn z f p (y p) x = -invGamma2 f p • x p ∧
    tangentConn z f p (y p) y = invGamma2 f p • y p := by
  intro x y
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfrp := hfr.2.2.1 p hp
  obtain ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩ := hfrp
  have hyx : minkowskiInner (y p) (x p) = -1 := (minkowskiInner_comm _ _).trans hxy
  have hn1x : minkowskiInner (n₁ p) (x p) = 0 := (minkowskiInner_comm _ _).trans hxn1
  have hn2x : minkowskiInner (n₂ p) (x p) = 0 := (minkowskiInner_comm _ _).trans hxn2
  have hn1y : minkowskiInner (n₁ p) (y p) = 0 := (minkowskiInner_comm _ _).trans hyn1
  have hn2y : minkowskiInner (n₂ p) (y p) = 0 := (minkowskiInner_comm _ _).trans hyn2
  have hdux := du_isotropicUnitX hD hiso hfr hp
  have hdvx := dv_isotropicUnitX hD hiso hfr hp
  have hduy := du_isotropicUnitY hD hiso hfr hp
  have hdvy := dv_isotropicUnitY hD hiso hfr hp
  have htxx : tangentProj z f p (du x p) = f p • (invGamma1 f p • x p) := by
    rw [tangentProj_def, hdux]
    simp only [x, y, minkowskiInner_smul_left, minkowskiInner_add_left, hxy, hn1y, hn2y,
      hxx, hn1x, hn2x]
    module
  have htxy : tangentProj z f p (du y p) = f p • (-invGamma1 f p • y p) := by
    rw [tangentProj_def, hduy]
    simp only [x, y, minkowskiInner_smul_left, minkowskiInner_sub_left, hyy, hn1y, hyx, hn1x]
    module
  have htyx : tangentProj z f p (dv x p) = f p • (-invGamma2 f p • x p) := by
    rw [tangentProj_def, hdvx]
    simp only [x, y, minkowskiInner_smul_left, minkowskiInner_sub_left, hxy, hn1y, hxx, hn1x]
    module
  have htyy : tangentProj z f p (dv y p) = f p • (invGamma2 f p • y p) := by
    rw [tangentProj_def, hdvy]
    simp only [x, y, minkowskiInner_smul_left, minkowskiInner_add_left, hyy, hn1y, hn2y,
      hyx, hn1x, hn2x]
    module
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tangentConn_def]
    change (f p)⁻¹ • ((-minkowskiInner (x p) (y p)) • tangentProj z f p (du x p) +
      (-minkowskiInner (x p) (x p)) • tangentProj z f p (dv x p)) = _
    rw [hxx, hxy, htxx]
    simp only [neg_neg, neg_zero, one_smul, zero_smul, add_zero, inv_smul_smul_eq_self hfne]
  · rw [tangentConn_def]
    change (f p)⁻¹ • ((-minkowskiInner (x p) (y p)) • tangentProj z f p (du y p) +
      (-minkowskiInner (x p) (x p)) • tangentProj z f p (dv y p)) = _
    rw [hxx, hxy, htxy]
    simp only [neg_neg, neg_zero, one_smul, zero_smul, add_zero, inv_smul_smul_eq_self hfne]
  · rw [tangentConn_def]
    change (f p)⁻¹ • ((-minkowskiInner (y p) (y p)) • tangentProj z f p (du x p) +
      (-minkowskiInner (y p) (x p)) • tangentProj z f p (dv x p)) = _
    rw [hyx, hyy, htyx]
    simp only [neg_neg, neg_zero, one_smul, zero_smul, zero_add, inv_smul_smul_eq_self hfne]
  · rw [tangentConn_def]
    change (f p)⁻¹ • ((-minkowskiInner (y p) (y p)) • tangentProj z f p (du y p) +
      (-minkowskiInner (y p) (x p)) • tangentProj z f p (dv y p)) = _
    rw [hyx, hyy, htyy]
    simp only [neg_neg, neg_zero, one_smul, zero_smul, zero_add, inv_smul_smul_eq_self hfne]

/-- Tangential directional derivative formulas `γ₁ = x(ln f) = f⁻¹ ∂_u(ln f)` and
`γ₂ = y(ln f) = f⁻¹ ∂_v(ln f)`. -/
theorem invGamma_eq_directional_log {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0) :
    invGamma1 f p = (f p)⁻¹ * du (fun q ↦ Real.log (f q)) p ∧
    invGamma2 f p = (f p)⁻¹ * dv (fun q ↦ Real.log (f q)) p := by
  rw [invGamma1_def, invGamma2_def, du_log hf hf0, dv_log hf hf0]
  constructor <;> field_simp [hf0]

/-- Normal connection and Weingarten shape operator identities along `{x, y, n₁, n₂}`. -/
theorem normalConn_and_shapeOperator_formulas {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let x := isotropicUnitX z f p
    let y := isotropicUnitY z f p
    normalConn z f p x n₁ = invBeta1 f n₁ n₂ p • n₂ p ∧
    normalConn z f p y n₁ = invBeta2 f n₁ n₂ p • n₂ p ∧
    normalConn z f p x n₂ = -invBeta1 f n₁ n₂ p • n₁ p ∧
    normalConn z f p y n₂ = -invBeta2 f n₁ n₂ p • n₁ p ∧
    (∀ ξ u v : R41,
      minkowskiInner (shapeOperator z f p ξ u) v =
        minkowskiInner (secondFundForm z f p u v) ξ) := by
  intro x y
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfrp := hfr.2.2.1 p hp
  have hfrp' := hfrp
  obtain ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩ := hfrp'
  have hyx : minkowskiInner y x = -1 := (minkowskiInner_comm y x).trans hxy
  have hn21 : minkowskiInner (n₂ p) (n₁ p) = 0 := (minkowskiInner_comm _ _).trans hn12
  have hdn1u := du_normal1 hD hiso hfr hp
  have hdn1v := dv_normal1 hD hiso hfr hp
  have hdn2u := du_normal2 hD hiso hfr hp
  have hdn2v := dv_normal2 hD hiso hfr hp
  have hn1u : normalProj z f p (du n₁ p) = f p • (invBeta1 f n₁ n₂ p • n₂ p) := by
    rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hdn1u]
    simp only [minkowskiInner_smul_left, minkowskiInner_add_left,
      hxn1, hyn1, hn21, hxn2, hyn2, hn22]
    module
  have hn1v : normalProj z f p (dv n₁ p) = f p • (invBeta2 f n₁ n₂ p • n₂ p) := by
    rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hdn1v]
    simp only [minkowskiInner_smul_left, minkowskiInner_add_left, minkowskiInner_sub_left,
      hxn1, hyn1, hn21, hxn2, hyn2, hn22]
    module
  have hn2u : normalProj z f p (du n₂ p) = f p • (-invBeta1 f n₁ n₂ p • n₁ p) := by
    rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hdn2u]
    simp only [minkowskiInner_smul_left, minkowskiInner_sub_left, hyn1, hn11, hyn2, hn12]
    module
  have hn2v : normalProj z f p (dv n₂ p) = f p • (-invBeta2 f n₁ n₂ p • n₁ p) := by
    rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hdn2v]
    simp only [minkowskiInner_smul_left, minkowskiInner_sub_left, hxn1, hn11, hxn2, hn12]
    module
  refine ⟨?_, ?_, ?_, ?_, fun ξ u v ↦ ?_⟩
  · rw [normalConn_def]; change (f p)⁻¹ • ((-minkowskiInner x y) • normalProj z f p (du n₁ p) +
      (-minkowskiInner x x) • normalProj z f p (dv n₁ p)) = _
    rw [hxx, hxy, hn1u]
    simp only [neg_neg, neg_zero, one_smul, zero_smul, add_zero, inv_smul_smul_eq_self hfne]
  · rw [normalConn_def]; change (f p)⁻¹ • ((-minkowskiInner y y) • normalProj z f p (du n₁ p) +
      (-minkowskiInner y x) • normalProj z f p (dv n₁ p)) = _
    rw [hyx, hyy, hn1v]
    simp only [neg_neg, neg_zero, one_smul, zero_smul, zero_add, inv_smul_smul_eq_self hfne]
  · rw [normalConn_def]; change (f p)⁻¹ • ((-minkowskiInner x y) • normalProj z f p (du n₂ p) +
      (-minkowskiInner x x) • normalProj z f p (dv n₂ p)) = _
    rw [hxx, hxy, hn2u]
    simp only [neg_neg, neg_zero, one_smul, zero_smul, add_zero, inv_smul_smul_eq_self hfne]
  · rw [normalConn_def]; change (f p)⁻¹ • ((-minkowskiInner y y) • normalProj z f p (du n₂ p) +
      (-minkowskiInner y x) • normalProj z f p (dv n₂ p)) = _
    rw [hyx, hyy, hn2v]
    simp only [neg_neg, neg_zero, one_smul, zero_smul, zero_add, inv_smul_smul_eq_self hfne]
  · have hdvu := dv_isotropicUnitX hD hiso hfr hp
    have hduy := du_isotropicUnitY hD hiso hfr hp
    have hvx_eq : normalProj z f p (dv (isotropicUnitX z f) p) =
        normalProj z f p (du (isotropicUnitY z f) p) := by
      have h1 : normalProj z f p (dv (isotropicUnitX z f) p) =
          -(f p * invNu z f n₁ p) • n₁ p := by
        rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hdvu]
        simp only [minkowskiInner_smul_left, minkowskiInner_sub_left, hxn1, hn11, hxn2, hn12]
        module
      have h2 : normalProj z f p (du (isotropicUnitY z f) p) =
          -(f p * invNu z f n₁ p) • n₁ p := by
        rw [normalProj_def, tangentProj_def, normalProj_eq_of_geomFrame hfrp, hduy]
        simp only [minkowskiInner_smul_left, minkowskiInner_sub_left, hyn1, hn11, hyn2, hn12]
        module
      exact h1.trans h2.symm
    rw [shapeOperator_def, secondFundForm_def, hvx_eq]
    simp only [minkowskiInner_smul_left, minkowskiInner_add_left]
    rw [minkowskiInner_comm (isotropicUnitY z f p) v, minkowskiInner_comm (isotropicUnitX z f p) v]
    ring

end CausalAndGaussWeingarten

/-! ### 2. Adapted Geometric Frame and Coordinate-Swap Symmetry -/

section FrameAndParallelMeanCurvature

private lemma minkowskiQuad_sub_smul (v e : R41) (c : ℝ) :
    minkowskiQuad (v - c • e) =
      minkowskiQuad v - 2 * c * minkowskiInner v e + c ^ 2 * minkowskiQuad e := by
  rw [← minkowskiInner_self, minkowskiInner_sub_left, minkowskiInner_sub_right,
    minkowskiInner_sub_right, minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_smul_right, minkowskiInner_smul_right, minkowskiInner_self, minkowskiInner_self,
    minkowskiInner_comm e v]
  ring

private lemma minkowskiQuad_pos_of_orth_null {x₀ y₀ v : R41}
    (hxx : minkowskiInner x₀ x₀ = 0) (hxy : minkowskiInner x₀ y₀ = -1)
    (hyy : minkowskiInner y₀ y₀ = 0) (hv0 : v ≠ 0)
    (hvx : minkowskiInner v x₀ = 0) (hvy : minkowskiInner v y₀ = 0) :
    0 < minkowskiQuad v := by
  by_contra hle
  push Not at hle
  let e₃ : R41 := (Real.sqrt 2)⁻¹ • (x₀ + y₀)
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have he3_quad : minkowskiQuad e₃ = -1 := by
    rw [← minkowskiInner_self]
    dsimp [e₃]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
      hxx, hxy, hyy, minkowskiInner_comm y₀ x₀, hxy]
    linear_combination -2 * hs2
  have he3_3 : e₃ 3 ≠ 0 := fun h3 ↦ by
    have hq := minkowskiQuad_apply e₃
    rw [h3, he3_quad] at hq
    nlinarith [sq_nonneg (e₃ 0), sq_nonneg (e₃ 1), sq_nonneg (e₃ 2)]
  have hve3 : minkowskiInner v e₃ = 0 := by
    dsimp [e₃]
    rw [minkowskiInner_smul_right, minkowskiInner_add_right, hvx, hvy, add_zero, mul_zero]
  let c : ℝ := v 3 / e₃ 3
  let w : R41 := v - c • e₃
  have hw3 : w 3 = 0 := by
    have hcancel : c * e₃ 3 = v 3 := div_mul_cancel₀ (v 3) he3_3
    change v 3 - c * e₃ 3 = 0
    rw [hcancel, sub_self]
  have hw_le : minkowskiQuad w ≤ 0 := by
    dsimp [w]
    rw [minkowskiQuad_sub_smul, hve3, he3_quad]
    nlinarith [sq_nonneg c]
  have hw0 : w = 0 := by
    have hq := minkowskiQuad_apply w
    rw [hw3] at hq
    have h0 : w 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)])
    have h1 : w 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)])
    have h2 : w 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    ext i
    fin_cases i <;> assumption
  have hvc : v = c • e₃ := sub_eq_zero.mp hw0
  have hc0 : c = 0 := by
    have h0 : minkowskiInner (c • e₃) e₃ = 0 := by rw [← hvc]; exact hve3
    rw [minkowskiInner_smul_left, minkowskiInner_self, he3_quad] at h0
    linarith
  exact hv0 (by rw [hvc, hc0, zero_smul])

private lemma exists_unitNormal_at {x₀ y₀ n₁₀ : R41}
    (hxx : minkowskiInner x₀ x₀ = 0) (hxy : minkowskiInner x₀ y₀ = -1)
    (hyy : minkowskiInner y₀ y₀ = 0) (hn11 : minkowskiInner n₁₀ n₁₀ = 1)
    (hxn1 : minkowskiInner x₀ n₁₀ = 0) (hyn1 : minkowskiInner y₀ n₁₀ = 0) :
    ∃ n₂₀ : R41, IsMinkowskiGeomFrame x₀ y₀ n₁₀ n₂₀ := by
  let φ : R41 →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun w ↦ ![minkowskiInner w x₀, minkowskiInner w y₀, minkowskiInner w n₁₀]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> exact minkowskiInner_add_left _ _ _
      map_smul' := fun c u ↦ by
        ext i; fin_cases i <;> exact minkowskiInner_smul_left _ _ _ }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrk
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fin_fun] at hle
    linarith
  obtain ⟨v, hvker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hvker
  have hvx : minkowskiInner v x₀ = 0 := congrFun hvker 0
  have hvy : minkowskiInner v y₀ = 0 := congrFun hvker 1
  have hvn1 : minkowskiInner v n₁₀ = 0 := congrFun hvker 2
  have hvquad : 0 < minkowskiQuad v :=
    minkowskiQuad_pos_of_orth_null hxx hxy hyy hv0 hvx hvy
  let n₂₀ : R41 := (minkowskiNorm v)⁻¹ • v
  refine ⟨n₂₀, hxx, hxy, hyy, hn11, ?_, ?_, hxn1, ?_, hyn1, ?_⟩
  · dsimp [n₂₀]
    rw [minkowskiInner_self, minkowskiQuad_smul, inv_pow,
      minkowskiNorm_sq_of_nonneg (le_of_lt hvquad), inv_mul_cancel₀ (ne_of_gt hvquad)]
  · dsimp [n₂₀]
    rw [minkowskiInner_smul_right, minkowskiInner_comm n₁₀ v, hvn1, mul_zero]
  · dsimp [n₂₀]
    rw [minkowskiInner_smul_right, minkowskiInner_comm x₀ v, hvx, mul_zero]
  · dsimp [n₂₀]
    rw [minkowskiInner_smul_right, minkowskiInner_comm y₀ v, hvy, mul_zero]

private lemma contDiffOn_minkowskiInner_left {D : Set (ℝ × ℝ)} (v₀ : R41) {g : ℝ × ℝ → R41}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ minkowskiInner v₀ (g p)) D := by
  simp only [minkowskiInner_apply]
  exact (((contDiffOn_const.mul (contDiffOn_pi.mp hg 0)).add
    (contDiffOn_const.mul (contDiffOn_pi.mp hg 1))).add
    (contDiffOn_const.mul (contDiffOn_pi.mp hg 2))).sub
    (contDiffOn_const.mul (contDiffOn_pi.mp hg 3))

/-- On an open domain free of minimal points (`H ≠ 0`), every nonzero normal vector `H` is
spacelike, `n₁ = ‖H‖⁻¹ • H` is smooth, and locally around any `p₀ ∈ D` there exists a smooth unit
normal `n₂` completing an adapted geometric frame. -/
theorem exists_local_adaptedGeomFrame {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ}
    (hiso : IsIsotropicTimelikeParam D z f) (hnonmin : ∀ p ∈ D, meanCurvVec z f p ≠ 0) :
    let n₁ : ℝ × ℝ → R41 := fun p ↦ (minkowskiNorm (meanCurvVec z f p))⁻¹ • meanCurvVec z f p
    (∀ p ∈ D, 0 < minkowskiQuad (meanCurvVec z f p)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) n₁ D ∧
    (∀ p ∈ D, meanCurvVec z f p = minkowskiNorm (meanCurvVec z f p) • n₁ p) ∧
    ∀ p₀ ∈ D, ∃ r > 0, Metric.ball p₀ r ⊆ D ∧
      ∃ n₂ : ℝ × ℝ → R41, IsAdaptedGeomFrame (Metric.ball p₀ r) z f n₁ n₂ := by
  intro n₁
  have hiso' := hiso
  rw [isIsotropicTimelikeParam_def] at hiso
  rcases hiso with ⟨hz, hf, hf_pos, hxx, hxy, hyy⟩
  have hfne : ∀ p ∈ D, f p ≠ 0 := fun p hp ↦ ne_of_gt (hf_pos p hp)
  have hx_sm : ContDiffOn ℝ (⊤ : ℕ∞) (isotropicUnitX z f) D :=
    contDiffOn_isotropicUnitX hD hz hf hfne
  have hy_sm : ContDiffOn ℝ (⊤ : ℕ∞) (isotropicUnitY z f) D :=
    contDiffOn_isotropicUnitY hD hz hf hfne
  have hH_sm : ContDiffOn ℝ (⊤ : ℕ∞) (meanCurvVec z f) D := by
    have hdvz : ContDiffOn ℝ (⊤ : ℕ∞) (dv z) D :=
      (hz.fderiv_of_isOpen hD le_rfl).clm_apply contDiffOn_const
    have hzuv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ du (dv z) p) D :=
      (hdvz.fderiv_of_isOpen hD le_rfl).clm_apply contDiffOn_const
    exact ((hf.pow 2).inv (fun p hp ↦ pow_ne_zero 2 (hfne p hp))).neg.smul hzuv
  have hquad_pos : ∀ p ∈ D, 0 < minkowskiQuad (meanCurvVec z f p) := by
    intro p hp
    have hx_orth : minkowskiInner (meanCurvVec z f p) (isotropicUnitX z f p) = 0 := by
      rw [meanCurvVec_def, minkowskiInner_smul_left, minkowskiInner_du_dv_unitX hD hiso' hp,
        mul_zero]
    have hy_orth : minkowskiInner (meanCurvVec z f p) (isotropicUnitY z f p) = 0 := by
      rw [meanCurvVec_def, minkowskiInner_smul_left, minkowskiInner_du_dv_unitY hD hiso' hp,
        mul_zero]
    obtain ⟨n₁₀, n₂₀, hfr₀⟩ : ∃ a b, IsMinkowskiGeomFrame (isotropicUnitX z f p)
        (isotropicUnitY z f p) a b := by
      have hx0 : minkowskiInner (isotropicUnitX z f p) (isotropicUnitX z f p) = 0 := by
        rw [isotropicUnitX_def, minkowskiInner_smul_left, minkowskiInner_smul_right, hxx p hp,
          mul_zero, mul_zero]
      have hxy0 : minkowskiInner (isotropicUnitX z f p) (isotropicUnitY z f p) = -1 := by
        rw [isotropicUnitX_def, isotropicUnitY_def, minkowskiInner_smul_left,
          minkowskiInner_smul_right, hxy p hp]
        field_simp [hfne p hp]
      have hy0 : minkowskiInner (isotropicUnitY z f p) (isotropicUnitY z f p) = 0 := by
        rw [isotropicUnitY_def, minkowskiInner_smul_left, minkowskiInner_smul_right, hyy p hp,
          mul_zero, mul_zero]
      let φ : R41 →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun w ↦ ![minkowskiInner w (isotropicUnitX z f p),
            minkowskiInner w (isotropicUnitY z f p)]
          map_add' := fun u v ↦ by
            ext i; fin_cases i <;> exact minkowskiInner_add_left _ _ _
          map_smul' := fun c u ↦ by
            ext i; fin_cases i <;> exact minkowskiInner_smul_left _ _ _ }
      have hker_ne : LinearMap.ker φ ≠ ⊥ := by
        intro hbot
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrk
        have hle := Submodule.finrank_le (LinearMap.range φ)
        rw [Module.finrank_fin_fun] at hle
        linarith
      obtain ⟨v, hvker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      rw [LinearMap.mem_ker] at hvker
      have hvx : minkowskiInner v (isotropicUnitX z f p) = 0 := congrFun hvker 0
      have hvy : minkowskiInner v (isotropicUnitY z f p) = 0 := congrFun hvker 1
      have hvq : 0 < minkowskiQuad v := minkowskiQuad_pos_of_orth_null hx0 hxy0 hy0 hv0 hvx hvy
      let a : R41 := (minkowskiNorm v)⁻¹ • v
      have haa : minkowskiInner a a = 1 := by
        dsimp [a]
        rw [minkowskiInner_self, minkowskiQuad_smul, inv_pow,
          minkowskiNorm_sq_of_nonneg (le_of_lt hvq), inv_mul_cancel₀ (ne_of_gt hvq)]
      have hxa : minkowskiInner (isotropicUnitX z f p) a = 0 := by
        dsimp [a]
        rw [minkowskiInner_smul_right, minkowskiInner_comm (isotropicUnitX z f p) v, hvx, mul_zero]
      have hya : minkowskiInner (isotropicUnitY z f p) a = 0 := by
        dsimp [a]
        rw [minkowskiInner_smul_right, minkowskiInner_comm (isotropicUnitY z f p) v, hvy, mul_zero]
      obtain ⟨b, hb⟩ := exists_unitNormal_at hx0 hxy0 hy0 haa hxa hya
      exact ⟨a, b, hb⟩
    have hnn := normal_quad_nonneg hfr₀ hx_orth hy_orth
    refine lt_of_le_of_ne hnn fun h0 ↦ hnonmin p hp
      (normal_eq_zero_of_quad_eq_zero hfr₀ hx_orth hy_orth h0.symm)
  have hnorm_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ minkowskiNorm (meanCurvVec z f p)) D := by
    refine ContDiffOn.sqrt ?_ (fun p hp ↦ ne_of_gt (hquad_pos p hp))
    simp only [minkowskiQuad_apply]
    exact (((((contDiffOn_pi.mp hH_sm 0).pow 2).add ((contDiffOn_pi.mp hH_sm 1).pow 2)).add
      ((contDiffOn_pi.mp hH_sm 2).pow 2)).sub ((contDiffOn_pi.mp hH_sm 3).pow 2))
  have hn1_sm : ContDiffOn ℝ (⊤ : ℕ∞) n₁ D :=
    (hnorm_sm.inv (fun p hp ↦ ne_of_gt (minkowskiNorm_pos_of_quad_pos (hquad_pos p hp)))).smul hH_sm
  have hH_eq : ∀ p ∈ D, meanCurvVec z f p = minkowskiNorm (meanCurvVec z f p) • n₁ p := by
    intro p hp
    have hne : minkowskiNorm (meanCurvVec z f p) ≠ 0 :=
      ne_of_gt (minkowskiNorm_pos_of_quad_pos (hquad_pos p hp))
    dsimp [n₁]
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  refine ⟨hquad_pos, hn1_sm, hH_eq, fun p₀ hp₀ ↦ ?_⟩
  have hframe_at : ∀ p ∈ D,
      minkowskiInner (isotropicUnitX z f p) (isotropicUnitX z f p) = 0 ∧
      minkowskiInner (isotropicUnitX z f p) (isotropicUnitY z f p) = -1 ∧
      minkowskiInner (isotropicUnitY z f p) (isotropicUnitY z f p) = 0 ∧
      minkowskiInner (n₁ p) (n₁ p) = 1 ∧
      minkowskiInner (isotropicUnitX z f p) (n₁ p) = 0 ∧
      minkowskiInner (isotropicUnitY z f p) (n₁ p) = 0 := fun p hp ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isotropicUnitX_def, minkowskiInner_smul_left, minkowskiInner_smul_right, hxx p hp,
        mul_zero, mul_zero]
    · rw [isotropicUnitX_def, isotropicUnitY_def, minkowskiInner_smul_left,
        minkowskiInner_smul_right, hxy p hp]
      field_simp [hfne p hp]
    · rw [isotropicUnitY_def, minkowskiInner_smul_left, minkowskiInner_smul_right, hyy p hp,
        mul_zero, mul_zero]
    · dsimp [n₁]
      rw [minkowskiInner_self, minkowskiQuad_smul, inv_pow,
        minkowskiNorm_sq_of_nonneg (le_of_lt (hquad_pos p hp)),
        inv_mul_cancel₀ (ne_of_gt (hquad_pos p hp))]
    · dsimp [n₁]
      rw [minkowskiInner_smul_right, meanCurvVec_def, minkowskiInner_smul_right,
        minkowskiInner_comm (isotropicUnitX z f p) (du (dv z) p),
        minkowskiInner_du_dv_unitX hD hiso' hp, mul_zero, mul_zero]
    · dsimp [n₁]
      rw [minkowskiInner_smul_right, meanCurvVec_def, minkowskiInner_smul_right,
        minkowskiInner_comm (isotropicUnitY z f p) (du (dv z) p),
        minkowskiInner_du_dv_unitY hD hiso' hp, mul_zero, mul_zero]
  obtain ⟨hx0, hxy0, hy0, hn11_0, hxn1_0, hyn1_0⟩ := hframe_at p₀ hp₀
  obtain ⟨n₂₀, hfr₀⟩ := exists_unitNormal_at hx0 hxy0 hy0 hn11_0 hxn1_0 hyn1_0
  let u : ℝ × ℝ → R41 := fun p ↦
    n₂₀ + minkowskiInner n₂₀ (isotropicUnitY z f p) • isotropicUnitX z f p +
      minkowskiInner n₂₀ (isotropicUnitX z f p) • isotropicUnitY z f p -
      minkowskiInner n₂₀ (n₁ p) • n₁ p
  have hu_sm : ContDiffOn ℝ (⊤ : ℕ∞) u D :=
    ((contDiffOn_const.add ((contDiffOn_minkowskiInner_left n₂₀ hy_sm).smul hx_sm)).add
      ((contDiffOn_minkowskiInner_left n₂₀ hx_sm).smul hy_sm)).sub
      ((contDiffOn_minkowskiInner_left n₂₀ hn1_sm).smul hn1_sm)
  have hu_quad_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ minkowskiQuad (u p)) D := by
    simp only [minkowskiQuad_apply]
    exact (((((contDiffOn_pi.mp hu_sm 0).pow 2).add ((contDiffOn_pi.mp hu_sm 1).pow 2)).add
      ((contDiffOn_pi.mp hu_sm 2).pow 2)).sub ((contDiffOn_pi.mp hu_sm 3).pow 2))
  have hup₀ : u p₀ = n₂₀ := by
    dsimp [u]
    rw [minkowskiInner_comm n₂₀ (isotropicUnitY z f p₀), hfr₀.2.2.2.2.2.2.2.2.2,
      minkowskiInner_comm n₂₀ (isotropicUnitX z f p₀), hfr₀.2.2.2.2.2.2.2.1,
      minkowskiInner_comm n₂₀ (n₁ p₀), hfr₀.2.2.2.2.2.1]
    simp
  have hp₀_pos : 0 < minkowskiQuad (u p₀) := by
    rw [hup₀, ← minkowskiInner_self, hfr₀.2.2.2.2.1]; norm_num
  have hnhds : (fun p ↦ minkowskiQuad (u p)) ⁻¹' Set.Ioi 0 ∈ 𝓝[D] p₀ :=
    (hu_quad_sm.continuousOn p₀ hp₀).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hp₀_pos)
  rw [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hp₀)] at hnhds
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨r₂, hr₂, hr₂D⟩ := Metric.isOpen_iff.mp hD p₀ hp₀
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hrD : Metric.ball p₀ r ⊆ D :=
    fun p hp ↦ hr₂D (Metric.ball_subset_ball (min_le_right _ _) hp)
  have huq_pos : ∀ p ∈ Metric.ball p₀ r, 0 < minkowskiQuad (u p) :=
    fun p hp ↦ hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hp)
  let n₂ : ℝ × ℝ → R41 := fun p ↦ (minkowskiNorm (u p))⁻¹ • u p
  have hn2_sm : ContDiffOn ℝ (⊤ : ℕ∞) n₂ (Metric.ball p₀ r) := by
    have hun_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ minkowskiNorm (u p)) (Metric.ball p₀ r) :=
      (hu_quad_sm.mono hrD).sqrt (fun p hp ↦ ne_of_gt (huq_pos p hp))
    exact (hun_sm.inv (fun p hp ↦ ne_of_gt (minkowskiNorm_pos_of_quad_pos (huq_pos p hp)))).smul
      (hu_sm.mono hrD)
  have hu_orth : ∀ p ∈ D,
      minkowskiInner (u p) (isotropicUnitX z f p) = 0 ∧
      minkowskiInner (u p) (isotropicUnitY z f p) = 0 ∧
      minkowskiInner (u p) (n₁ p) = 0 := fun p hp ↦ by
    obtain ⟨hxp, hxyp, hyp, hn11p, hxn1p, hyn1p⟩ := hframe_at p hp
    have hyxp : minkowskiInner (isotropicUnitY z f p) (isotropicUnitX z f p) = -1 :=
      (minkowskiInner_comm _ _).trans hxyp
    have hn1xp : minkowskiInner (n₁ p) (isotropicUnitX z f p) = 0 :=
      (minkowskiInner_comm _ _).trans hxn1p
    have hn1yp : minkowskiInner (n₁ p) (isotropicUnitY z f p) = 0 :=
      (minkowskiInner_comm _ _).trans hyn1p
    refine ⟨?_, ?_, ?_⟩
    · simp only [u, minkowskiInner_sub_left, minkowskiInner_add_left, minkowskiInner_smul_left,
        hxp, hyxp, hn1xp]; ring
    · simp only [u, minkowskiInner_sub_left, minkowskiInner_add_left, minkowskiInner_smul_left,
        hxyp, hyp, hn1yp]; ring
    · simp only [u, minkowskiInner_sub_left, minkowskiInner_add_left, minkowskiInner_smul_left,
        hxn1p, hyn1p, hn11p]; ring
  refine ⟨r, hr, hrD, n₂, ?_⟩
  rw [isAdaptedGeomFrame_def]
  refine ⟨hn1_sm.mono hrD, hn2_sm, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpD := hrD hp
    obtain ⟨hxp, hxyp, hyp, hn11p, hxn1p, hyn1p⟩ := hframe_at p hpD
    obtain ⟨huxp, huyp, hun1p⟩ := hu_orth p hpD
    rw [isMinkowskiGeomFrame_iff]
    refine ⟨hxp, hxyp, hyp, hn11p, ?_, ?_, hxn1p, ?_, hyn1p, ?_⟩
    · dsimp [n₂]
      rw [minkowskiInner_self, minkowskiQuad_smul, inv_pow,
        minkowskiNorm_sq_of_nonneg (le_of_lt (huq_pos p hp)),
        inv_mul_cancel₀ (ne_of_gt (huq_pos p hp))]
    · dsimp [n₂]
      rw [minkowskiInner_smul_right, minkowskiInner_comm (n₁ p) (u p), hun1p, mul_zero]
    · dsimp [n₂]
      rw [minkowskiInner_smul_right, minkowskiInner_comm (isotropicUnitX z f p) (u p),
        huxp, mul_zero]
    · dsimp [n₂]
      rw [minkowskiInner_smul_right, minkowskiInner_comm (isotropicUnitY z f p) (u p),
        huyp, mul_zero]
  · have hpD := hrD hp
    obtain ⟨_, _, hun1p⟩ := hu_orth p hpD
    have hdu_eq : du (dv z) p = -(f p ^ 2) • meanCurvVec z f p := by
      have h2 : f p ^ 2 ≠ 0 := pow_ne_zero 2 (hfne p hpD)
      rw [meanCurvVec_def, smul_smul, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ h2, one_smul]
    dsimp [n₂]
    rw [hdu_eq, hH_eq p hpD, minkowskiInner_smul_left, minkowskiInner_smul_left,
      minkowskiInner_smul_right, minkowskiInner_comm (n₁ p) (u p), hun1p, mul_zero, mul_zero,
      mul_zero]

/-- Reversing the sign of the second normal `n₂ ↦ -n₂` preserves `IsAdaptedGeomFrame` and negates
`μ₁, μ₂, β₁, β₂` while preserving `ν, λ₁, λ₂`. -/
theorem adaptedGeomFrame_neg_n2 {D : Set (ℝ × ℝ)} {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ}
    {n₁ n₂ : ℝ × ℝ → R41} (hfr : IsAdaptedGeomFrame D z f n₁ n₂) :
    IsAdaptedGeomFrame D z f n₁ (fun p ↦ -n₂ p) ∧
    (∀ p, invMu1 z f (fun q ↦ -n₂ q) p = -invMu1 z f n₂ p) ∧
    (∀ p, invMu2 z f (fun q ↦ -n₂ q) p = -invMu2 z f n₂ p) ∧
    (∀ p, invBeta1 f n₁ (fun q ↦ -n₂ q) p = -invBeta1 f n₁ n₂ p) ∧
    (∀ p, invBeta2 f n₁ (fun q ↦ -n₂ q) p = -invBeta2 f n₁ n₂ p) := by
  rw [isAdaptedGeomFrame_def] at hfr ⊢
  rcases hfr with ⟨hn₁, hn₂, hfr_all, horth⟩
  refine ⟨⟨hn₁, hn₂.neg, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_,
    fun p ↦ ?_⟩
  · have h := hfr_all p hp
    rw [isMinkowskiGeomFrame_iff] at h ⊢
    rcases h with ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩
    refine ⟨hxx, hxy, hyy, hn11, ?_, ?_, hxn1, ?_, hyn1, ?_⟩
    · rw [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg, hn22]
    · rw [minkowskiInner_neg_right, hn12, neg_zero]
    · rw [minkowskiInner_neg_right, hxn2, neg_zero]
    · rw [minkowskiInner_neg_right, hyn2, neg_zero]
  · rw [minkowskiInner_neg_right, horth p hp, neg_zero]
  · rw [invMu1_def, invMu1_def, minkowskiInner_neg_right]; ring
  · rw [invMu2_def, invMu2_def, minkowskiInner_neg_right]; ring
  · rw [invBeta1_def, invBeta1_def, minkowskiInner_neg_right]; ring
  · rw [invBeta2_def, invBeta2_def, minkowskiInner_neg_right]; ring

private lemma isOpen_ball_inter_ne_zero {p₀ : ℝ × ℝ} {r : ℝ} {g : ℝ × ℝ → R41}
    (hg : ContinuousOn g (Metric.ball p₀ r)) :
    IsOpen (Metric.ball p₀ r ∩ g ⁻¹' {0}ᶜ) := by
  rw [Metric.isOpen_iff]
  intro p ⟨hp, hpne⟩
  have hcat : ContinuousAt g p := (hg p hp).continuousAt (Metric.isOpen_ball.mem_nhds hp)
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
    (hcat.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hpne))
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦
    ⟨hδ₂_sub (Metric.ball_subset_ball (min_le_right _ _) hq),
     hδ₁_sub (Metric.ball_subset_ball (min_le_left _ _) hq)⟩⟩

/-- Uniqueness up to sign of `n₂`: on an open ball, any two adapted geometric frames
sharing `n₁` satisfy `n₂' = n₂` everywhere or `n₂' = -n₂` everywhere. -/
theorem adaptedGeomFrame_n2_unique_on_ball {p₀ : ℝ × ℝ} {r : ℝ}
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ n₂' : ℝ × ℝ → R41}
    (hfr : IsAdaptedGeomFrame (Metric.ball p₀ r) z f n₁ n₂)
    (hfr' : IsAdaptedGeomFrame (Metric.ball p₀ r) z f n₁ n₂') :
    (∀ p ∈ Metric.ball p₀ r, n₂' p = n₂ p) ∨
    (∀ p ∈ Metric.ball p₀ r, n₂' p = -n₂ p) := by
  by_cases hr : r ≤ 0
  · left; intro p hp; exact absurd (Metric.pos_of_mem_ball hp) (not_lt.mpr hr)
  push Not at hr
  have hpoint : ∀ p ∈ Metric.ball p₀ r, n₂' p = n₂ p ∨ n₂' p = -n₂ p := fun p hp ↦ by
    obtain ⟨_, _, _, _, hn22', hn12', _, hxn2', _, hyn2'⟩ :=
      isMinkowskiGeomFrame_iff.mp (hfr'.2.2.1 p hp)
    exact unitNormal_eq_or_neg (hfr.2.2.1 p hp) hxn2' hyn2' hn12' hn22'
  have hne_neg : ∀ p ∈ Metric.ball p₀ r, n₂ p ≠ -n₂ p := fun p hp heq ↦ by
    have hn0 : n₂ p = 0 := by
      have h2 : (2 : ℝ) • n₂ p = 0 := by
        have : n₂ p + n₂ p = n₂ p + -n₂ p := congrArg (n₂ p + ·) heq
        rw [add_neg_cancel, ← two_smul ℝ] at this
        exact this
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hn22 := (isMinkowskiGeomFrame_iff.mp (hfr.2.2.1 p hp)).2.2.2.2.1
    rw [hn0, minkowskiInner_zero_left] at hn22
    norm_num at hn22
  let U₁ : Set (ℝ × ℝ) := Metric.ball p₀ r ∩ (fun p ↦ n₂' p + n₂ p) ⁻¹' {0}ᶜ
  let U₂ : Set (ℝ × ℝ) := Metric.ball p₀ r ∩ (fun p ↦ n₂' p - n₂ p) ⁻¹' {0}ᶜ
  have hU₁open : IsOpen U₁ := isOpen_ball_inter_ne_zero (hfr'.2.1.add hfr.2.1).continuousOn
  have hU₂open : IsOpen U₂ := isOpen_ball_inter_ne_zero (hfr'.2.1.sub hfr.2.1).continuousOn
  have hunion : Metric.ball p₀ r ⊆ U₁ ∪ U₂ := fun p hp ↦ by
    rcases hpoint p hp with h | h
    · left
      refine ⟨hp, fun hadd ↦ hne_neg p hp ?_⟩
      change n₂' p + n₂ p = 0 at hadd
      rw [h] at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    · right
      refine ⟨hp, fun hsub ↦ hne_neg p hp ?_⟩
      change n₂' p - n₂ p = 0 at hsub
      rw [h, sub_eq_add_neg, ← neg_add, neg_eq_zero] at hsub
      exact eq_neg_of_add_eq_zero_left hsub
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, h1⟩ ⟨_, h2⟩
    rcases hpoint p hp with h | h
    · exact h2 (sub_eq_zero.mpr h)
    · exact h1 (add_eq_zero_iff_eq_neg.mpr h)
  rcases (convex_ball p₀ r).isPreconnected.subset_or_subset hU₁open hU₂open hdisj hunion with
    hsub | hsub
  · left
    intro p hp
    rcases hpoint p hp with h | h
    · exact h
    · exact absurd (add_eq_zero_iff_eq_neg.mpr h) (hsub hp).2
  · right
    intro p hp
    rcases hpoint p hp with h | h
    · exact absurd (sub_eq_zero.mpr h) (hsub hp).2
    · exact h

/-- Ambient directional derivative `D_u W` along a tangent vector `u` in `span{x(p), y(p)}`. -/
noncomputable def ambientDeriv (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u : R41) (W : ℝ × ℝ → R41) : R41 :=
  (f p)⁻¹ • (
    (-minkowskiInner u (isotropicUnitY z f p)) • du W p +
    (-minkowskiInner u (isotropicUnitX z f p)) • dv W p)

theorem ambientDeriv_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u : R41) (W : ℝ × ℝ → R41) :
    ambientDeriv z f p u W =
      (f p)⁻¹ • (
        (-minkowskiInner u (isotropicUnitY z f p)) • du W p +
        (-minkowskiInner u (isotropicUnitX z f p)) • dv W p) := rfl

private lemma normalProj_tangent_eq_zero {D : Set (ℝ × ℝ)} {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ}
    (hiso : IsIsotropicTimelikeParam D z f) {p : ℝ × ℝ} (hp : p ∈ D) (a b : ℝ) :
    normalProj z f p (a • isotropicUnitX z f p + b • isotropicUnitY z f p) = 0 := by
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hxx : minkowskiInner (isotropicUnitX z f p) (isotropicUnitX z f p) = 0 := by
    rw [isotropicUnitX_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
      hiso.2.2.2.1 p hp, mul_zero, mul_zero]
  have hxy : minkowskiInner (isotropicUnitX z f p) (isotropicUnitY z f p) = -1 := by
    rw [isotropicUnitX_def, isotropicUnitY_def, minkowskiInner_smul_left,
      minkowskiInner_smul_right, hiso.2.2.2.2.1 p hp]
    field_simp [hfne]
  have hyx : minkowskiInner (isotropicUnitY z f p) (isotropicUnitX z f p) = -1 :=
    (minkowskiInner_comm _ _).trans hxy
  have hyy : minkowskiInner (isotropicUnitY z f p) (isotropicUnitY z f p) = 0 := by
    rw [isotropicUnitY_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
      hiso.2.2.2.2.2 p hp, mul_zero, mul_zero]
  rw [normalProj_def, tangentProj_def]
  simp only [minkowskiInner_add_left, minkowskiInner_smul_left, hxx, hxy, hyx, hyy]
  module

/-- Gauss formula `D_u V = ∇_u V + σ(u, V)` for any smooth tangent vector field
`V = α x + β y` along an isotropic timelike surface. -/
theorem gauss_formula {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {α β : ℝ × ℝ → ℝ}
    (hiso : IsIsotropicTimelikeParam D z f)
    (hα : ContDiffOn ℝ 1 α D) (hβ : ContDiffOn ℝ 1 β D)
    {p : ℝ × ℝ} (hp : p ∈ D) (u : R41) :
    let V : ℝ × ℝ → R41 := fun q ↦ α q • isotropicUnitX z f q + β q • isotropicUnitY z f q
    ambientDeriv z f p u V = tangentConn z f p u V + secondFundForm z f p u (V p) := by
  intro V
  have hiso' := hiso
  rcases hiso with ⟨hz, hf, hf_pos, hxx0, hxy0, hyy0⟩
  have hfne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hx_sm := contDiffOn_isotropicUnitX hD hz hf hfne
  have hy_sm := contDiffOn_isotropicUnitY hD hz hf hfne
  have hx_at := (hx_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hy_at := (hy_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hα_at := (hα.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hβ_at := (hβ.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hduV : du V p = du α p • isotropicUnitX z f p + α p • du (isotropicUnitX z f) p +
      du β p • isotropicUnitY z f p + β p • du (isotropicUnitY z f) p := by
    dsimp [V]
    rw [du_add (g₁ := fun q ↦ α q • isotropicUnitX z f q)
        (g₂ := fun q ↦ β q • isotropicUnitY z f q) (hα_at.smul hx_at) (hβ_at.smul hy_at),
      du_smul hα_at hx_at, du_smul hβ_at hy_at]
    abel
  have hdvV : dv V p = dv α p • isotropicUnitX z f p + α p • dv (isotropicUnitX z f) p +
      dv β p • isotropicUnitY z f p + β p • dv (isotropicUnitY z f) p := by
    dsimp [V]
    rw [dv_add (g₁ := fun q ↦ α q • isotropicUnitX z f q)
        (g₂ := fun q ↦ β q • isotropicUnitY z f q) (hα_at.smul hx_at) (hβ_at.smul hy_at),
      dv_smul hα_at hx_at, dv_smul hβ_at hy_at]
    abel
  have hxx : minkowskiInner (isotropicUnitX z f p) (isotropicUnitX z f p) = 0 := by
    rw [isotropicUnitX_def, minkowskiInner_smul_left, minkowskiInner_smul_right, hxx0 p hp,
      mul_zero, mul_zero]
  have hxy : minkowskiInner (isotropicUnitX z f p) (isotropicUnitY z f p) = -1 := by
    rw [isotropicUnitX_def, isotropicUnitY_def, minkowskiInner_smul_left,
      minkowskiInner_smul_right, hxy0 p hp]
    field_simp [hfne p hp]
  have hyx : minkowskiInner (isotropicUnitY z f p) (isotropicUnitX z f p) = -1 :=
    (minkowskiInner_comm _ _).trans hxy
  have hyy : minkowskiInner (isotropicUnitY z f p) (isotropicUnitY z f p) = 0 := by
    rw [isotropicUnitY_def, minkowskiInner_smul_left, minkowskiInner_smul_right, hyy0 p hp,
      mul_zero, mul_zero]
  have hVy : -minkowskiInner (V p) (isotropicUnitY z f p) = α p := by
    simp only [V, minkowskiInner_add_left, minkowskiInner_smul_left, hxy, hyy]
    ring
  have hVx : -minkowskiInner (V p) (isotropicUnitX z f p) = β p := by
    simp only [V, minkowskiInner_add_left, minkowskiInner_smul_left, hxx, hyx]
    ring
  have hnp_add : ∀ a b, normalProj z f p (a + b) = normalProj z f p a + normalProj z f p b := by
    intro a b
    simp only [normalProj_def, tangentProj_def, minkowskiInner_add_left]
    module
  have hnp_smul : ∀ (c : ℝ) a, normalProj z f p (c • a) = c • normalProj z f p a := by
    intro c a
    simp only [normalProj_def, tangentProj_def, minkowskiInner_smul_left]
    module
  have hnp_du : normalProj z f p (du V p) = α p • normalProj z f p (du (isotropicUnitX z f) p) +
      β p • normalProj z f p (du (isotropicUnitY z f) p) := by
    have hreorder : du V p =
        (du α p • isotropicUnitX z f p + du β p • isotropicUnitY z f p) +
        (α p • du (isotropicUnitX z f) p + β p • du (isotropicUnitY z f) p) := by
      rw [hduV]; abel
    rw [hreorder, hnp_add, normalProj_tangent_eq_zero hiso' hp, zero_add, hnp_add,
      hnp_smul, hnp_smul]
  have hnp_dv : normalProj z f p (dv V p) = α p • normalProj z f p (dv (isotropicUnitX z f) p) +
      β p • normalProj z f p (dv (isotropicUnitY z f) p) := by
    have hreorder : dv V p =
        (dv α p • isotropicUnitX z f p + dv β p • isotropicUnitY z f p) +
        (α p • dv (isotropicUnitX z f) p + β p • dv (isotropicUnitY z f) p) := by
      rw [hdvV]; abel
    rw [hreorder, hnp_add, normalProj_tangent_eq_zero hiso' hp, zero_add, hnp_add,
      hnp_smul, hnp_smul]
  have hsplit : ambientDeriv z f p u V = tangentConn z f p u V +
      (f p)⁻¹ • (
        (-minkowskiInner u (isotropicUnitY z f p)) • normalProj z f p (du V p) +
        (-minkowskiInner u (isotropicUnitX z f p)) • normalProj z f p (dv V p)) := by
    rw [ambientDeriv_def, tangentConn_def]
    simp only [normalProj_def]
    module
  rw [hsplit, hnp_du, hnp_dv, secondFundForm_def, hVy, hVx]
  module

/-- Weingarten formula `D_u ξ = -A_ξ u + D^⊥_u ξ` for any smooth normal vector field `ξ` along
an isotropic timelike surface. -/
theorem weingarten_formula {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hξ : ContDiffOn ℝ 1 ξ D)
    (hξx : ∀ q ∈ D, minkowskiInner (ξ q) (isotropicUnitX z f q) = 0)
    (hξy : ∀ q ∈ D, minkowskiInner (ξ q) (isotropicUnitY z f q) = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (u : R41) :
    ambientDeriv z f p u ξ = -shapeOperator z f p (ξ p) u + normalConn z f p u ξ := by
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  have hfne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hx_sm := contDiffOn_isotropicUnitX hD hz hf hfne
  have hy_sm := contDiffOn_isotropicUnitY hD hz hf hfne
  have hx_at := (hx_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hy_at := (hy_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hξ_at := (hξ.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hxξ_ev : (fun q ↦ minkowskiInner (isotropicUnitX z f q) (ξ q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hξx q hq)
  have hyξ_ev : (fun q ↦ minkowskiInner (isotropicUnitY z f q) (ξ q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hξy q hq)
  have hdux_in := du_minkowskiInner hx_at hξ_at
  have hdvx_in := dv_minkowskiInner hx_at hξ_at
  have hduy_in := du_minkowskiInner hy_at hξ_at
  have hdvy_in := dv_minkowskiInner hy_at hξ_at
  rw [du_congr_of_eventuallyEq hxξ_ev, du_const] at hdux_in
  rw [dv_congr_of_eventuallyEq hxξ_ev, dv_const] at hdvx_in
  rw [du_congr_of_eventuallyEq hyξ_ev, du_const] at hduy_in
  rw [dv_congr_of_eventuallyEq hyξ_ev, dv_const] at hdvy_in
  have hnp_ξ : ∀ w : R41, minkowskiInner (normalProj z f p w) (ξ p) = minkowskiInner w (ξ p) := by
    intro w
    rw [normalProj_def, tangentProj_def, minkowskiInner_sub_left, minkowskiInner_add_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left,
      minkowskiInner_comm (isotropicUnitX z f p), minkowskiInner_comm (isotropicUnitY z f p),
      hξx p hp, hξy p hp]
    ring
  have htp_du : tangentProj z f p (du ξ p) =
      minkowskiInner (normalProj z f p (du (isotropicUnitY z f) p)) (ξ p) •
        isotropicUnitX z f p +
      minkowskiInner (normalProj z f p (du (isotropicUnitX z f) p)) (ξ p) •
        isotropicUnitY z f p := by
    rw [tangentProj_def, hnp_ξ, hnp_ξ, minkowskiInner_comm (du ξ p) (isotropicUnitY z f p),
      minkowskiInner_comm (du ξ p) (isotropicUnitX z f p)]
    have c1 : -minkowskiInner (isotropicUnitY z f p) (du ξ p) =
        minkowskiInner (du (isotropicUnitY z f) p) (ξ p) := by linarith
    have c2 : -minkowskiInner (isotropicUnitX z f p) (du ξ p) =
        minkowskiInner (du (isotropicUnitX z f) p) (ξ p) := by linarith
    rw [c1, c2]
  have htp_dv : tangentProj z f p (dv ξ p) =
      minkowskiInner (normalProj z f p (dv (isotropicUnitY z f) p)) (ξ p) •
        isotropicUnitX z f p +
      minkowskiInner (normalProj z f p (dv (isotropicUnitX z f) p)) (ξ p) •
        isotropicUnitY z f p := by
    rw [tangentProj_def, hnp_ξ, hnp_ξ, minkowskiInner_comm (dv ξ p) (isotropicUnitY z f p),
      minkowskiInner_comm (dv ξ p) (isotropicUnitX z f p)]
    have c1 : -minkowskiInner (isotropicUnitY z f p) (dv ξ p) =
        minkowskiInner (dv (isotropicUnitY z f) p) (ξ p) := by linarith
    have c2 : -minkowskiInner (isotropicUnitX z f p) (dv ξ p) =
        minkowskiInner (dv (isotropicUnitX z f) p) (ξ p) := by linarith
    rw [c1, c2]
  have hsplit : ambientDeriv z f p u ξ =
      (f p)⁻¹ • (
        (-minkowskiInner u (isotropicUnitY z f p)) • tangentProj z f p (du ξ p) +
        (-minkowskiInner u (isotropicUnitX z f p)) • tangentProj z f p (dv ξ p)) +
      normalConn z f p u ξ := by
    rw [ambientDeriv_def, normalConn_def]
    simp only [normalProj_def]
    module
  rw [hsplit, htp_du, htp_dv, shapeOperator_def]
  module

private lemma du_comp_swap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × ℝ → F) (p : ℝ × ℝ) :
    du (g ∘ fun q : ℝ × ℝ ↦ (q.2, q.1)) p = dv g (p.2, p.1) := by
  let swap : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2, q.1)
  have hswap_sm : ContDiff ℝ (⊤ : ℕ∞) swap := contDiff_snd.prodMk contDiff_fst
  by_cases hg : DifferentiableAt ℝ g (swap p)
  · have h1 : HasDerivAt (fun s : ℝ ↦ (g ∘ swap) (s, p.2)) (dv g (swap p)) p.1 := by
      simpa [swap] using hasDerivAt_dv hg
    exact (du_eq_deriv (hg.comp p (hswap_sm.differentiable (by simp)).differentiableAt)).trans
      h1.deriv
  · have hng : ¬ DifferentiableAt ℝ (g ∘ swap) p := by
      intro hc
      have hswap2 : (g ∘ swap) ∘ swap = g := by ext x; rfl
      have := hc.comp (swap p) (hswap_sm.differentiable (by simp)).differentiableAt
      rw [hswap2] at this
      exact hg this
    rw [du_def, dv_def, fderiv_zero_of_not_differentiableAt hng,
      fderiv_zero_of_not_differentiableAt hg, zero_apply, zero_apply]

private lemma dv_comp_swap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × ℝ → F) (p : ℝ × ℝ) :
    dv (g ∘ fun q : ℝ × ℝ ↦ (q.2, q.1)) p = du g (p.2, p.1) := by
  let swap : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2, q.1)
  have hswap_sm : ContDiff ℝ (⊤ : ℕ∞) swap := contDiff_snd.prodMk contDiff_fst
  by_cases hg : DifferentiableAt ℝ g (swap p)
  · have h1 : HasDerivAt (fun t : ℝ ↦ (g ∘ swap) (p.1, t)) (du g (swap p)) p.2 := by
      simpa [swap] using hasDerivAt_du hg
    exact (dv_eq_deriv (hg.comp p (hswap_sm.differentiable (by simp)).differentiableAt)).trans
      h1.deriv
  · have hng : ¬ DifferentiableAt ℝ (g ∘ swap) p := by
      intro hc
      have hswap2 : (g ∘ swap) ∘ swap = g := by ext x; rfl
      have := hc.comp (swap p) (hswap_sm.differentiable (by simp)).differentiableAt
      rw [hswap2] at this
      exact hg this
    rw [dv_def, du_def, fderiv_zero_of_not_differentiableAt hng,
      fderiv_zero_of_not_differentiableAt hg, zero_apply, zero_apply]

/-- Coordinate swap `(u, v) ↦ (v, u)` exchanges the two null directions `x` and `y`
and interchanges `(λ₁, μ₁)` with `(λ₂, μ₂)`. -/
theorem isotropicParam_swap_uv {D : Set (ℝ × ℝ)} {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ}
    {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂) :
    let swap : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, p.1)
    let D' : Set (ℝ × ℝ) := swap ⁻¹' D
    IsIsotropicTimelikeParam D' (z ∘ swap) (f ∘ swap) ∧
    (∀ p, isotropicUnitX (z ∘ swap) (f ∘ swap) p = isotropicUnitY z f (swap p)) ∧
    (∀ p, isotropicUnitY (z ∘ swap) (f ∘ swap) p = isotropicUnitX z f (swap p)) ∧
    (∀ p ∈ D', IsMinkowskiGeomFrame (isotropicUnitX (z ∘ swap) (f ∘ swap) p)
      (isotropicUnitY (z ∘ swap) (f ∘ swap) p) (n₁ (swap p)) (n₂ (swap p))) ∧
    (∀ p ∈ D', invMu1 (z ∘ swap) (f ∘ swap) (n₂ ∘ swap) p = invMu2 z f n₂ (swap p)) ∧
    (∀ p ∈ D', invMu2 (z ∘ swap) (f ∘ swap) (n₂ ∘ swap) p = invMu1 z f n₂ (swap p)) := by
  intro swap D'
  have hswap_sm : ContDiff ℝ (⊤ : ℕ∞) swap := contDiff_snd.prodMk contDiff_fst
  have hx_eq : ∀ p, isotropicUnitX (z ∘ swap) (f ∘ swap) p =
      isotropicUnitY z f (swap p) := fun p ↦ by
    rw [isotropicUnitX_def, isotropicUnitY_def, du_comp_swap z p]; rfl
  have hy_eq : ∀ p, isotropicUnitY (z ∘ swap) (f ∘ swap) p =
      isotropicUnitX z f (swap p) := fun p ↦ by
    rw [isotropicUnitY_def, isotropicUnitX_def, dv_comp_swap z p]; rfl
  rcases hiso with ⟨hz, hf, hf_pos, hxx, hxy, hyy⟩
  refine ⟨?_, hx_eq, hy_eq, fun p hp ↦ ?_, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · rw [isIsotropicTimelikeParam_def]
    refine ⟨hz.comp hswap_sm.contDiffOn (fun _ hp ↦ hp),
      hf.comp hswap_sm.contDiffOn (fun _ hp ↦ hp),
      fun p hp ↦ hf_pos (swap p) hp,
      fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [du_comp_swap z p]; exact hyy (swap p) hp
    · rw [du_comp_swap z p, dv_comp_swap z p, minkowskiInner_comm]; exact hxy (swap p) hp
    · rw [dv_comp_swap z p]; exact hxx (swap p) hp
  · have h := hfr.2.2.1 (swap p) hp
    rw [isMinkowskiGeomFrame_iff] at h ⊢
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [hx_eq, hy_eq]
    exact ⟨h3, (minkowskiInner_comm _ _).trans h2, h1, h4, h5, h6, h9, h10, h7, h8⟩
  · have hx_fun : isotropicUnitX (z ∘ swap) (f ∘ swap) = isotropicUnitY z f ∘ swap := by
      funext q; exact hx_eq q
    rw [invMu1_def, invMu2_def, hx_fun, du_comp_swap (isotropicUnitY z f) p]; rfl
  · have hy_fun : isotropicUnitY (z ∘ swap) (f ∘ swap) = isotropicUnitX z f ∘ swap := by
      funext q; exact hy_eq q
    rw [invMu2_def, invMu1_def, hy_fun, dv_comp_swap (isotropicUnitX z f) p]; rfl

end FrameAndParallelMeanCurvature

end Papers.arxiv_2403_06721

