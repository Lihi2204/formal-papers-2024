module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07954.DisplacementField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Piecewise

/-!
# Shifted Circle Foliations, Dafermos Inner-Disk Continuation, and Lens Domain Limits

This module formalizes in Lean under standard Lean axioms the geometric domain variations and
rigid-body continuations discussed by Gimperlein, Grinfeld, Knops, and Slemrod
(`arXiv:2409.07954v1`): eccentric hollow domains foliated by shifted circles `ψ_{c, d} = 1` whose
positive shift `d₂ > 0` eliminates the cusp ambiguity at the origin, the Dafermos rigid-body
continuation of `adDisplacement` into the inner disk `Ω(0, 1)`, and the pierced-hole (`ε → 0⁺`)
and half-plane (`R → ∞`) set-theoretic limits of `lensRegion ε R`.

## Main declarations

* `Papers.arxiv_2409_07954.shiftedCirclePsi`, `Papers.arxiv_2409_07954.shiftedCircleSet`,
  `Papers.arxiv_2409_07954.shiftedUnitTangent`,
  `Papers.arxiv_2409_07954.shiftedCircleDisplacement`,
  `Papers.arxiv_2409_07954.hollowDomain`:
  the shifted circle family `ψ_{c, d}(x) = ((x₁ - c - d)² + x₂²) / c²`, its `d = 0` reduction to
  `circlePsi`/`circleSet`/`lensRegion`, horizontal-axis intersections `(d, 0)` and `(d + 2 c, 0)`,
  unit tangent field and `(0, ±1)` axis values, zero-strain rigid-body displacement, pairwise
  disjointness for `d₂ > 0`, and unique circle foliation across the closed hollow domain.
* `Papers.arxiv_2409_07954.innerDisk`, `Papers.arxiv_2409_07954.outerExterior`,
  `Papers.arxiv_2409_07954.dafermosContinuation`:
  Dafermos inner-disk rigid-body continuation of `adDisplacement` across `circleSet 1 \ {(0, 0)}`
  with zero strain on `innerDisk`, continuity on `{x | x₁ ≠ 0}`, and persistent non-existence of a
  limit at `(0, 0)` within `omegaDomain R`.
* `Papers.arxiv_2409_07954.lensRegion_mono`,
  `Papers.arxiv_2409_07954.iUnion_lensRegion_pierced`,
  `Papers.arxiv_2409_07954.iUnion_lensRegion_unbounded`,
  `Papers.arxiv_2409_07954.iUnion_lensRegion_halfPlane`:
  nested monotonicity of `lensRegion ε R` for `0 < ε' ≤ ε < R ≤ R'` and exact set-theoretic unions
  as `ε → 0⁺` and `R → ∞`.

## Source correspondence

* Section 8 (`\label{concl}`, Remarks 2–4, lines 1556–1587 of `main.tex` in `arXiv:2409.07954v1`):
  Remark 2 (`\eqref{scurve}`–`\eqref{t2cir}`, shifted circles `ψ_{c, d}`, unit tangents, and
  uniqueness on the horizontal axis when `d₂ > 0`), Remark 3 (Dafermos continuation into `Ω(0, 1)`
  and exterior `Ω(R, ∞)`), and Remark 4 (pierced-hole limit `ε → 0⁺` and half-plane limit
  `R → ∞`).

## Formalization Notes

None in Section 8, Remarks 2–4.
-/

public section
noncomputable section

open Filter Set
open scoped Real Topology ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Shifted Circle Family `ψ_{c, d}`, Hollow Domain, and Unique Foliation -/

/-- Shifted circle level function `ψ_{c, d}(x) = ((x₁ - c - d)² + x₂²) / c²`. -/
def shiftedCirclePsi (c d : ℝ) (x : ℝ × ℝ) : ℝ :=
  ((x.1 - c - d) ^ 2 + x.2 ^ 2) / c ^ 2

theorem shiftedCirclePsi_def (c d : ℝ) (x : ℝ × ℝ) :
    shiftedCirclePsi c d x = ((x.1 - c - d) ^ 2 + x.2 ^ 2) / c ^ 2 := by rfl

/-- Shifted circle `{x ∈ ℝ × ℝ | ψ_{c, d}(x) = 1}` centred at `(c + d, 0)` of radius `|c|`. -/
def shiftedCircleSet (c d : ℝ) : Set (ℝ × ℝ) :=
  {x | shiftedCirclePsi c d x = 1}

theorem shiftedCircleSet_def (c d : ℝ) :
    shiftedCircleSet c d = {x | shiftedCirclePsi c d x = 1} := by rfl

@[simp, grind =] theorem mem_shiftedCircleSet {c d : ℝ} {x : ℝ × ℝ} :
    x ∈ shiftedCircleSet c d ↔ shiftedCirclePsi c d x = 1 := Iff.rfl

/-- At `d = 0`, `shiftedCirclePsi c 0` reduces identically to `circlePsi c`. -/
@[simp, grind =] theorem shiftedCirclePsi_zero (c : ℝ) :
    shiftedCirclePsi c 0 = circlePsi c := by
  ext x
  simp [shiftedCirclePsi_def, circlePsi_def]

/-- At `d = 0`, `shiftedCircleSet c 0` reduces identically to `circleSet c`. -/
@[simp, grind =] theorem shiftedCircleSet_zero (c : ℝ) :
    shiftedCircleSet c 0 = circleSet c := by
  ext x
  simp [shiftedCircleSet_def, circleSet_def]

/-- Eccentric hollow planar domain bounded internally by `ψ_{c₂, d₂} = 1` and externally by
`ψ_{c₁, 0} = 1`. -/
def hollowDomain (c₂ d₂ c₁ : ℝ) : Set (ℝ × ℝ) :=
  {x | 1 < shiftedCirclePsi c₂ d₂ x ∧ circlePsi c₁ x < 1}

theorem hollowDomain_def (c₂ d₂ c₁ : ℝ) :
    hollowDomain c₂ d₂ c₁ = {x | 1 < shiftedCirclePsi c₂ d₂ x ∧ circlePsi c₁ x < 1} := by rfl

@[simp, grind =] theorem mem_hollowDomain {c₂ d₂ c₁ : ℝ} {x : ℝ × ℝ} :
    x ∈ hollowDomain c₂ d₂ c₁ ↔ 1 < shiftedCirclePsi c₂ d₂ x ∧ circlePsi c₁ x < 1 := Iff.rfl

/-- At `d₂ = 0`, `hollowDomain c₂ 0 c₁` reduces identically to the cusped lens
`lensRegion c₂ c₁`. -/
@[simp, grind =] theorem hollowDomain_zero (c₂ c₁ : ℝ) :
    hollowDomain c₂ 0 c₁ = lensRegion c₂ c₁ := by
  ext x
  simp [mem_hollowDomain, mem_lensRegion]

/-- Algebraic characterization of `x ∈ shiftedCircleSet c d` (`c ≠ 0`). -/
theorem mem_shiftedCircleSet_iff {c d : ℝ} {x : ℝ × ℝ} (hc : c ≠ 0) :
    x ∈ shiftedCircleSet c d ↔ (x.1 - c - d) ^ 2 + x.2 ^ 2 = c ^ 2 := by
  rw [mem_shiftedCircleSet, shiftedCirclePsi_def, div_eq_iff (pow_ne_zero 2 hc), one_mul]

/-- Horizontal-axis intersections of `shiftedCircleSet c d` for `0 < c` are precisely the two
distinct points `(d, 0)` and `(d + 2 c, 0)`. -/
theorem shiftedCircleSet_inter_xAxis {c : ℝ} (hc : 0 < c) (d : ℝ) :
    {x ∈ shiftedCircleSet c d | x.2 = 0} = {(d, 0), (d + 2 * c, 0)} ∧
      (d, (0 : ℝ)) ≠ (d + 2 * c, (0 : ℝ)) := by
  refine ⟨?_, fun h ↦ by linarith [congrArg Prod.fst h]⟩
  ext ⟨x₁, x₂⟩
  simp only [mem_ofPred_eq, mem_shiftedCircleSet_iff hc.ne', mem_insert_iff, mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hcirc, rfl⟩
    have hsq : (x₁ - c - d) ^ 2 = c ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
    · right; exact ⟨by linarith, rfl⟩
    · left; exact ⟨by linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by ring, rfl⟩
    · exact ⟨by ring, rfl⟩

/-- Unit tangent vector field `(x₂ / c, (c + d - x₁) / c)` along the shifted circle
`shiftedCircleSet c d`. -/
def shiftedUnitTangent (c d : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2 / c, (c + d - x.1) / c)

theorem shiftedUnitTangent_def (c d : ℝ) (x : ℝ × ℝ) :
    shiftedUnitTangent c d x = (x.2 / c, (c + d - x.1) / c) := by rfl

@[simp, grind =] theorem shiftedUnitTangent_fst (c d : ℝ) (x : ℝ × ℝ) :
    (shiftedUnitTangent c d x).1 = x.2 / c := by rfl

@[simp, grind =] theorem shiftedUnitTangent_snd (c d : ℝ) (x : ℝ × ℝ) :
    (shiftedUnitTangent c d x).2 = (c + d - x.1) / c := by rfl

/-- At `d = 0`, `shiftedUnitTangent c 0` reduces identically to `unitTangent c`. -/
@[simp, grind =] theorem shiftedUnitTangent_zero (c : ℝ) :
    shiftedUnitTangent c 0 = unitTangent c := by
  ext x <;> simp [shiftedUnitTangent_def, unitTangent_def]

/-- First-coordinate partial derivative of `shiftedCirclePsi c d` (`c ≠ 0`). -/
theorem partialDeriv_zero_shiftedCirclePsi {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x : ℝ × ℝ) :
    partialDeriv 0 (shiftedCirclePsi c d) x = 2 * (x.1 - c - d) / c ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hfun : shiftedCirclePsi c d =
      fun y : ℝ × ℝ ↦ (c ^ 2)⁻¹ * ((y.1 - c - d) ^ 2 + y.2 ^ 2) := by
    ext y; rw [shiftedCirclePsi_def, div_eq_inv_mul]
  have hd_sub : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 - c) x :=
    differentiable_fst.differentiableAt.sub (differentiableAt_const c)
  have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 - c - d) x :=
    hd_sub.sub (differentiableAt_const d)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 ^ 2) x :=
    differentiable_snd.differentiableAt.fun_pow 2
  have hsub_d : partialDeriv 0 (fun y : ℝ × ℝ ↦ y.1 - c - d) x = 1 := by
    rw [partialDeriv_sub hd_sub (differentiableAt_const d) 0,
      partialDeriv_sub differentiable_fst.differentiableAt (differentiableAt_const c) 0,
      partialDeriv_zero_fst, partialDeriv_const, partialDeriv_const]
    ring
  rw [hfun, partialDeriv_const_mul, partialDeriv_add (hd1.fun_pow 2) hd2 0,
    partialDeriv_pow hd1 2 0, partialDeriv_pow differentiable_snd.differentiableAt 2 0,
    hsub_d, partialDeriv_zero_snd]
  field_simp [hc2]; ring

/-- Second-coordinate partial derivative of `shiftedCirclePsi c d` (`c ≠ 0`). -/
theorem partialDeriv_one_shiftedCirclePsi {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x : ℝ × ℝ) :
    partialDeriv 1 (shiftedCirclePsi c d) x = 2 * x.2 / c ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hfun : shiftedCirclePsi c d =
      fun y : ℝ × ℝ ↦ (c ^ 2)⁻¹ * ((y.1 - c - d) ^ 2 + y.2 ^ 2) := by
    ext y; rw [shiftedCirclePsi_def, div_eq_inv_mul]
  have hd_sub : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 - c) x :=
    differentiable_fst.differentiableAt.sub (differentiableAt_const c)
  have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 - c - d) x :=
    hd_sub.sub (differentiableAt_const d)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.2 ^ 2) x :=
    differentiable_snd.differentiableAt.fun_pow 2
  have hsub_d : partialDeriv 1 (fun y : ℝ × ℝ ↦ y.1 - c - d) x = 0 := by
    rw [partialDeriv_sub hd_sub (differentiableAt_const d) 1,
      partialDeriv_sub differentiable_fst.differentiableAt (differentiableAt_const c) 1,
      partialDeriv_one_fst, partialDeriv_const, partialDeriv_const]
    ring
  rw [hfun, partialDeriv_const_mul, partialDeriv_add (hd1.fun_pow 2) hd2 1,
    partialDeriv_pow hd1 2 1, partialDeriv_pow differentiable_snd.differentiableAt 2 1,
    hsub_d, partialDeriv_one_snd]
  field_simp [hc2]; ring

/-- Gradient representation of `shiftedUnitTangent c d` via `shiftedCirclePsi c d` (`c ≠ 0`). -/
theorem shiftedUnitTangent_eq_grad {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x : ℝ × ℝ) :
    shiftedUnitTangent c d x =
      ((c / 2) * partialDeriv 1 (shiftedCirclePsi c d) x,
        -(c / 2) * partialDeriv 0 (shiftedCirclePsi c d) x) := by
  ext
  · rw [shiftedUnitTangent_fst, partialDeriv_one_shiftedCirclePsi hc d x]
    field_simp [hc]
  · rw [shiftedUnitTangent_snd, partialDeriv_zero_shiftedCirclePsi hc d x]
    field_simp [hc]; ring

/-- Unit Euclidean norm squared of `shiftedUnitTangent c d` on `shiftedCircleSet c d`. -/
theorem shiftedUnitTangent_norm_sq_eq_one {c d : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ shiftedCircleSet c d) :
    (shiftedUnitTangent c d x).1 ^ 2 + (shiftedUnitTangent c d x).2 ^ 2 = 1 := by
  have hpsi : shiftedCirclePsi c d x = 1 := mem_shiftedCircleSet.mp hx
  have hsq : (shiftedUnitTangent c d x).1 ^ 2 + (shiftedUnitTangent c d x).2 ^ 2 =
      shiftedCirclePsi c d x := by
    rw [shiftedUnitTangent_fst, shiftedUnitTangent_snd, shiftedCirclePsi_def]; ring
  rw [hsq, hpsi]

/-- Values of `shiftedUnitTangent c d` at the horizontal-axis intersections `(d, 0)` and
`(d + 2 c, 0)` (`c ≠ 0`) are `(0, 1)` and `(0, -1)`, independent of `d`. -/
theorem shiftedUnitTangent_at_xAxis {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    shiftedUnitTangent c d (d, 0) = (0, 1) ∧
      shiftedUnitTangent c d (d + 2 * c, 0) = (0, -1) := by
  constructor
  · ext
    · simp [shiftedUnitTangent_fst]
    · simp [shiftedUnitTangent_snd, hc]
  · ext
    · simp [shiftedUnitTangent_fst]
    · simp only [shiftedUnitTangent_snd]
      field_simp [hc]; ring

/-- Shifted single-circle rigid-body displacement `(x₂, c + d - x₁)`. -/
def shiftedCircleDisplacement (c d : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, c + d - x.1)

theorem shiftedCircleDisplacement_def (c d : ℝ) (x : ℝ × ℝ) :
    shiftedCircleDisplacement c d x = (x.2, c + d - x.1) := by rfl

@[simp, grind =] theorem shiftedCircleDisplacement_fst (c d : ℝ) (x : ℝ × ℝ) :
    (shiftedCircleDisplacement c d x).1 = x.2 := by rfl

@[simp, grind =] theorem shiftedCircleDisplacement_snd (c d : ℝ) (x : ℝ × ℝ) :
    (shiftedCircleDisplacement c d x).2 = c + d - x.1 := by rfl

/-- At `d = 0`, `shiftedCircleDisplacement c 0` reduces to `circleDisplacement c`. -/
@[simp, grind =] theorem shiftedCircleDisplacement_zero (c : ℝ) :
    shiftedCircleDisplacement c 0 = circleDisplacement c := by
  ext x <;> simp [shiftedCircleDisplacement_def, circleDisplacement_def]

/-- Scaling relation `shiftedCircleDisplacement c d x = c • shiftedUnitTangent c d x` (`c ≠ 0`). -/
theorem shiftedCircleDisplacement_eq_smul_tangent {c : ℝ} (hc : c ≠ 0) (d : ℝ) (x : ℝ × ℝ) :
    shiftedCircleDisplacement c d x = c • shiftedUnitTangent c d x := by
  ext
  · simp only [shiftedCircleDisplacement_fst, Prod.smul_fst, shiftedUnitTangent_fst, smul_eq_mul]
    field_simp [hc]
  · simp only [shiftedCircleDisplacement_snd, Prod.smul_snd, shiftedUnitTangent_snd, smul_eq_mul]
    field_simp [hc]

/-- Rigid-body form `(c + d) e₂ + (x₂ e₁ - x₁ e₂)` of `shiftedCircleDisplacement c d`. -/
theorem shiftedCircleDisplacement_eq_rigidBody (c d : ℝ) (x : ℝ × ℝ) :
    shiftedCircleDisplacement c d x =
      (c + d) • basisVec 1 + (x.2 • basisVec 0 - x.1 • basisVec 1) := by
  ext <;> simp [shiftedCircleDisplacement_def, sub_eq_add_neg]

/-- Zero infinitesimal linear strain of `shiftedCircleDisplacement c d`. -/
@[simp, grind =] theorem linearStrain_shiftedCircleDisplacement (c d : ℝ) (x : ℝ × ℝ) :
    linearStrain (shiftedCircleDisplacement c d) x = 0 := by
  have h00 : partialDeriv 0 (Prod.fst ∘ shiftedCircleDisplacement c d) x = 0 :=
    partialDeriv_zero_snd x
  have h10 : partialDeriv 1 (Prod.fst ∘ shiftedCircleDisplacement c d) x = 1 :=
    partialDeriv_one_snd x
  have h01 : partialDeriv 0 (Prod.snd ∘ shiftedCircleDisplacement c d) x = -1 := by
    change partialDeriv 0 (fun y : ℝ × ℝ ↦ c + d - y.1) x = -1
    rw [partialDeriv_sub (differentiableAt_const (c + d)) differentiable_fst.differentiableAt 0,
      partialDeriv_const, partialDeriv_zero_fst]
    ring
  have h11 : partialDeriv 1 (Prod.snd ∘ shiftedCircleDisplacement c d) x = 0 := by
    change partialDeriv 1 (fun y : ℝ × ℝ ↦ c + d - y.1) x = 0
    rw [partialDeriv_sub (differentiableAt_const (c + d)) differentiable_fst.differentiableAt 1,
      partialDeriv_const, partialDeriv_one_fst, sub_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linearStrain_zero_zero, linearStrain_zero_one, linearStrain_one_zero,
      linearStrain_one_one, h00, h10, h01, h11]

/-- Origin exclusion: `(0, 0) ∉ shiftedCircleSet c d` whenever `0 < c` and `0 < d`. -/
theorem zero_notMem_shiftedCircleSet {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (0, 0) ∉ shiftedCircleSet c d := by
  rw [mem_shiftedCircleSet_iff hc.ne']
  dsimp only
  nlinarith

/-- For `0 < c` and `0 < d`, the closure of the shifted inner disk `{x | ψ_{c, d}(x) ≤ 1}` does not
contain `(0, 0)`, separating the inner hole from the origin. -/
theorem zero_notMem_closure_shiftedDisk {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ((0, 0) : ℝ × ℝ) ∉ closure {x : ℝ × ℝ | shiftedCirclePsi c d x ≤ 1} := by
  have hcont : Continuous (shiftedCirclePsi c d) := by
    have hfun : shiftedCirclePsi c d =
        fun y : ℝ × ℝ ↦ ((y.1 - c - d) ^ 2 + y.2 ^ 2) / c ^ 2 :=
      funext (shiftedCirclePsi_def c d)
    rw [hfun]; fun_prop
  rw [(isClosed_le hcont continuous_const).closure_eq]
  intro hle
  have hgt : 1 < shiftedCirclePsi c d (0, 0) := by
    rw [shiftedCirclePsi_def, one_lt_div (pow_pos hc 2)]
    dsimp only
    nlinarith
  exact not_le_of_gt hgt hle

/-- Disjointness of shifted inner circles from `circleSet c₁`: when `0 < c₂`, `0 < d₂`, and
`d₂ + 2 c₂ < 2 c₁`, the inner shifted circle `shiftedCircleSet c₂ d₂` and outer circle
`circleSet c₁` do not intersect. -/
theorem shiftedCircleSet_disjoint_circleSet {c₁ c₂ d₂ : ℝ} (hc₂ : 0 < c₂) (hd₂ : 0 < d₂)
    (hbound : d₂ + 2 * c₂ < 2 * c₁) :
    Disjoint (shiftedCircleSet c₂ d₂) (circleSet c₁) := by
  have hc₁ : 0 < c₁ := by linarith
  rw [Set.disjoint_left]
  intro x hx₂ hx₁
  rw [mem_shiftedCircleSet_iff hc₂.ne'] at hx₂
  rw [mem_circleSet_iff hc₁.ne'] at hx₁
  have hlin : 2 * (c₁ - c₂ - d₂) * x.1 + d₂ * (2 * c₂ + d₂) = 0 := by linarith
  have hsq : (x.1 - (c₂ + d₂)) ^ 2 ≤ c₂ ^ 2 := by nlinarith [sq_nonneg x.2]
  have habs : |x.1 - (c₂ + d₂)| ≤ |c₂| := sq_le_sq.mp hsq
  rw [abs_of_pos hc₂] at habs
  have hx_lo : 0 ≤ x.1 - d₂ := by linarith [(abs_le.mp habs).1]
  have hx_hi : 0 ≤ d₂ + 2 * c₂ - x.1 := by linarith [(abs_le.mp habs).2]
  have hL₁ : 0 < d₂ * (2 * c₁ - d₂) := mul_pos hd₂ (by linarith)
  have hL₂ : 0 < (d₂ + 2 * c₂) * (2 * c₁ - (d₂ + 2 * c₂)) :=
    mul_pos (by linarith) (by linarith)
  have hconv : 2 * c₂ * (2 * (c₁ - c₂ - d₂) * x.1 + d₂ * (2 * c₂ + d₂)) =
      (d₂ + 2 * c₂ - x.1) * (d₂ * (2 * c₁ - d₂)) +
        (x.1 - d₂) * ((d₂ + 2 * c₂) * (2 * c₁ - (d₂ + 2 * c₂))) := by ring
  rw [hlin, mul_zero] at hconv
  rcases lt_or_eq_of_le hx_lo with hpos_lo | _
  · nlinarith [mul_nonneg hx_hi hL₁.le, mul_pos hpos_lo hL₂]
  · have hpos_hi : 0 < d₂ + 2 * c₂ - x.1 := by linarith
    nlinarith [mul_pos hpos_hi hL₁, mul_nonneg hx_lo hL₂.le]

/-- General nested disjointness of two shifted circles `shiftedCircleSet c₂ d₂` and
`shiftedCircleSet c₁ d₁` whenever `0 < c₂`, `d₁ < d₂`, and `d₂ + 2 c₂ < d₁ + 2 c₁`. -/
theorem shiftedCircleSet_disjoint {c₁ d₁ c₂ d₂ : ℝ} (hc₂ : 0 < c₂) (hd : d₁ < d₂)
    (hbound : d₂ + 2 * c₂ < d₁ + 2 * c₁) :
    Disjoint (shiftedCircleSet c₂ d₂) (shiftedCircleSet c₁ d₁) := by
  have hc₁ : 0 < c₁ := by linarith
  rw [Set.disjoint_left]
  intro x hx₂ hx₁
  let y : ℝ × ℝ := (x.1 - d₁, x.2)
  have hy₂ : y ∈ shiftedCircleSet c₂ (d₂ - d₁) := by
    rw [mem_shiftedCircleSet_iff hc₂.ne'] at hx₂ ⊢
    dsimp only [y]
    linarith [show (x.1 - d₁ - c₂ - (d₂ - d₁)) ^ 2 = (x.1 - c₂ - d₂) ^ 2 by ring]
  have hy₁ : y ∈ circleSet c₁ := by
    rw [← shiftedCircleSet_zero, mem_shiftedCircleSet_iff hc₁.ne']
    rw [mem_shiftedCircleSet_iff hc₁.ne'] at hx₁
    dsimp only [y]
    linarith [show (x.1 - d₁ - c₁ - 0) ^ 2 = (x.1 - c₁ - d₁) ^ 2 by ring]
  exact Set.disjoint_left.mp
    (shiftedCircleSet_disjoint_circleSet hc₂ (sub_pos.mpr hd) (by linarith)) hy₂ hy₁

/-- Space-filling unique circle foliation of the closed hollow domain when `0 < c₂`, `0 < d₂`, and
`d₂ + 2 c₂ < 2 c₁`: every point `x` satisfying `1 ≤ ψ_{c₂, d₂}(x)` and `ψ_{c₁}(x) ≤ 1` (including
`(0, 0)` and all horizontal-axis points in the closed hollow domain) lies on a unique interpolating
shifted circle `shiftedCircleSet ((1 - s) c₂ + s c₁) ((1 - s) d₂)` with `s ∈ [0, 1]`, eliminating
the origin ambiguity of `(c t₁, c t₂)`. -/
theorem existsUnique_shiftedCircle_mem_closedHollow {c₂ d₂ c₁ : ℝ}
    (hc₂ : 0 < c₂) (hd₂ : 0 < d₂) (hbound : d₂ + 2 * c₂ < 2 * c₁) {x : ℝ × ℝ}
    (hx : 1 ≤ shiftedCirclePsi c₂ d₂ x ∧ circlePsi c₁ x ≤ 1) :
    ∃! s : ℝ, s ∈ Set.Icc 0 1 ∧
      x ∈ shiftedCircleSet ((1 - s) * c₂ + s * c₁) ((1 - s) * d₂) := by
  have hc₁ : 0 < c₁ := by linarith
  have hc_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - s) * c₂ + s * c₁ := fun s hs ↦ by
    rcases lt_or_eq_of_le hs.1 with hs0 | rfl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) hc₂.le)
        (mul_pos hs0 hc₁)
    · simpa using hc₂
  let g : ℝ → ℝ := fun s ↦
    (x.1 - ((1 - s) * c₂ + s * c₁) - (1 - s) * d₂) ^ 2 + x.2 ^ 2 -
      ((1 - s) * c₂ + s * c₁) ^ 2
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg0 : 0 ≤ g 0 := by
    have h0 := hx.1
    rw [shiftedCirclePsi_def, le_div_iff₀ (pow_pos hc₂ 2), one_mul] at h0
    dsimp only [g]; linarith
  have hg1 : g 1 ≤ 0 := by
    have h1 := hx.2
    rw [circlePsi_def, div_le_iff₀ (pow_pos hc₁ 2), one_mul] at h1
    dsimp only [g]; linarith
  rcases intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨hg1, hg0⟩ with ⟨s, hs, hgs⟩
  refine ⟨s, ⟨hs, (mem_shiftedCircleSet_iff (hc_pos s hs).ne').mpr (by dsimp [g] at hgs; linarith)⟩,
    ?_⟩
  rintro t ⟨ht, hxt⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd_lt : (1 - s) * d₂ < (1 - t) * d₂ := mul_lt_mul_of_pos_right (by linarith) hd₂
    have hb_lt : (1 - t) * d₂ + 2 * ((1 - t) * c₂ + t * c₁) <
        (1 - s) * d₂ + 2 * ((1 - s) * c₂ + s * c₁) := by
      have hdiff : ((1 - t) * d₂ + 2 * ((1 - t) * c₂ + t * c₁)) -
          ((1 - s) * d₂ + 2 * ((1 - s) * c₂ + s * c₁)) =
          (s - t) * (d₂ + 2 * c₂ - 2 * c₁) := by ring
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by linarith : d₂ + 2 * c₂ - 2 * c₁ < 0)]
    exact Set.disjoint_left.mp (shiftedCircleSet_disjoint (hc_pos t ht) hd_lt hb_lt) hxt
      ((mem_shiftedCircleSet_iff (hc_pos s hs).ne').mpr (by dsimp [g] at hgs; linarith))
  · have hd_lt : (1 - t) * d₂ < (1 - s) * d₂ := mul_lt_mul_of_pos_right (by linarith) hd₂
    have hb_lt : (1 - s) * d₂ + 2 * ((1 - s) * c₂ + s * c₁) <
        (1 - t) * d₂ + 2 * ((1 - t) * c₂ + t * c₁) := by
      have hdiff : ((1 - s) * d₂ + 2 * ((1 - s) * c₂ + s * c₁)) -
          ((1 - t) * d₂ + 2 * ((1 - t) * c₂ + t * c₁)) =
          (t - s) * (d₂ + 2 * c₂ - 2 * c₁) := by ring
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (by linarith : d₂ + 2 * c₂ - 2 * c₁ < 0)]
    exact Set.disjoint_left.mp (shiftedCircleSet_disjoint (hc_pos s hs) hd_lt hb_lt)
      ((mem_shiftedCircleSet_iff (hc_pos s hs).ne').mpr (by dsimp [g] at hgs; linarith)) hxt

/-! ### 2. Dafermos Inner-Disk Continuation & Domain Limits -/

/-- Inner disk `Ω(0, 1) = {x | ψ₁(x) < 1}` centred at `(1, 0)` of radius `1`. -/
def innerDisk : Set (ℝ × ℝ) := {x | circlePsi 1 x < 1}

theorem innerDisk_def : innerDisk = {x | circlePsi 1 x < 1} := by rfl

@[simp, grind =] theorem mem_innerDisk {x : ℝ × ℝ} : x ∈ innerDisk ↔ circlePsi 1 x < 1 := Iff.rfl

/-- Outer exterior region `Ω(R, ∞)` in the open right half-plane: `{x | 1 < ψ_R(x) ∧ 0 < x₁}`. -/
def outerExterior (R : ℝ) : Set (ℝ × ℝ) := {x | 1 < circlePsi R x ∧ 0 < x.1}

theorem outerExterior_def (R : ℝ) : outerExterior R = {x | 1 < circlePsi R x ∧ 0 < x.1} := by rfl

@[simp, grind =] theorem mem_outerExterior {R : ℝ} {x : ℝ × ℝ} :
    x ∈ outerExterior R ↔ 1 < circlePsi R x ∧ 0 < x.1 := Iff.rfl

/-- Dafermos continuation of `adDisplacement` into the inner disk `Ω(0, 1)` by the rigid-body
rotation `circleDisplacement 1`. -/
def dafermosContinuation (x : ℝ × ℝ) : ℝ × ℝ :=
  if circlePsi 1 x ≤ 1 then circleDisplacement 1 x else adDisplacement x

theorem dafermosContinuation_def (x : ℝ × ℝ) :
    dafermosContinuation x =
      if circlePsi 1 x ≤ 1 then circleDisplacement 1 x else adDisplacement x := by rfl

/-- On `innerDisk`, `dafermosContinuation x = circleDisplacement 1 x = (x₂, 1 - x₁)`. -/
theorem dafermosContinuation_eq_on_innerDisk {x : ℝ × ℝ} (hx : x ∈ innerDisk) :
    dafermosContinuation x = circleDisplacement 1 x := by
  rw [dafermosContinuation_def, ite_eq_left_iff]
  exact fun h ↦ absurd (mem_innerDisk.mp hx).le h

/-- On `innerDisk`, `dafermosContinuation` agrees with the rigid-body motion
`basisVec 1 + (x₂ basisVec 0 - x₁ basisVec 1)` and has identically vanishing linear strain. -/
theorem dafermosContinuation_rigidBody_and_strain_innerDisk {x : ℝ × ℝ} (hx : x ∈ innerDisk) :
    dafermosContinuation x = basisVec 1 + (x.2 • basisVec 0 - x.1 • basisVec 1) ∧
      linearStrain dafermosContinuation x = 0 := by
  have hopen : IsOpen innerDisk := by
    refine isOpen_lt ?_ continuous_const
    have hfun : circlePsi 1 = fun y : ℝ × ℝ ↦ ((y.1 - 1) ^ 2 + y.2 ^ 2) / 1 ^ 2 := by
      ext y; exact circlePsi_def 1 y
    rw [hfun]; fun_prop
  have hev : dafermosContinuation =ᶠ[𝓝 x] circleDisplacement 1 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact dafermosContinuation_eq_on_innerDisk hy
  have hderiv : ∀ α i : Fin 2,
      partialDeriv α (vecComp i ∘ dafermosContinuation) x =
        partialDeriv α (vecComp i ∘ circleDisplacement 1) x := fun α i ↦
    partialDeriv_congr_of_eventuallyEq (hev.mono fun _ hy ↦ congrArg (vecComp i) hy) α
  have hstrain : linearStrain dafermosContinuation x = linearStrain (circleDisplacement 1) x := by
    ext i j; simp only [linearStrain_apply, hderiv]
  refine ⟨?_, ?_⟩
  · rw [dafermosContinuation_eq_on_innerDisk hx, circleDisplacement_eq_rigidBody, one_smul]
  · rw [hstrain, linearStrain_circleDisplacement]

/-- On `omegaDomain R` (`1 < R`), `dafermosContinuation` agrees identically with
`adDisplacement`. -/
theorem dafermosContinuation_eq_adDisplacement_omegaDomain {R : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ omegaDomain R) :
    dafermosContinuation x = adDisplacement x := by
  have hgt : 1 < circlePsi 1 x := (mem_lensRegion.mp (mem_omegaDomain.mp hx)).1
  rw [dafermosContinuation_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le_of_gt hgt)

/-- Along the inner boundary `circleSet 1 \ {(0, 0)}`, `dafermosContinuation` also agrees with
`adDisplacement`. -/
theorem dafermosContinuation_eq_adDisplacement_circleSet {x : ℝ × ℝ}
    (hx : x ∈ circleSet 1 \ {(0, 0)}) :
    dafermosContinuation x = adDisplacement x := by
  have h1 : circlePsi 1 x ≤ 1 := (mem_circleSet.mp hx.1).le
  rw [dafermosContinuation_def, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
    (adDisplacement_eq_circleDisplacement one_ne_zero hx).symm]

/-- Continuity of `dafermosContinuation` on `{x : ℝ × ℝ | x.1 ≠ 0}`, gluing `circleDisplacement 1`
across `circleSet 1 \ {(0, 0)}` into `omegaDomain R`. -/
theorem continuousOn_dafermosContinuation :
    ContinuousOn dafermosContinuation {x : ℝ × ℝ | x.1 ≠ 0} := by
  have hcd_circ : Continuous (circleDisplacement 1) := by
    have hfun : circleDisplacement 1 = fun y : ℝ × ℝ ↦ (y.2, 1 - y.1) := by
      ext y <;> simp [circleDisplacement_def]
    rw [hfun]; fun_prop
  have hcd_ad : ContinuousOn adDisplacement {x : ℝ × ℝ | x.1 ≠ 0} :=
    contDiffOn_adDisplacement.continuousOn (n := 0)
  have hpsi_cont : Continuous (circlePsi 1) := by
    have hfun : circlePsi 1 = fun y : ℝ × ℝ ↦ ((y.1 - 1) ^ 2 + y.2 ^ 2) / 1 ^ 2 := by
      ext y; exact circlePsi_def 1 y
    rw [hfun]; fun_prop
  have hfr_sub : ∀ x ∈ {y : ℝ × ℝ | y.1 ≠ 0} ∩ frontier {y : ℝ × ℝ | circlePsi 1 y ≤ 1},
      circleDisplacement 1 x = adDisplacement x := by
    rintro x ⟨hx₁, hx_fr⟩
    have hle : circlePsi 1 x ≤ 1 := by
      have hcl : IsClosed {y : ℝ × ℝ | circlePsi 1 y ≤ 1} := isClosed_le hpsi_cont continuous_const
      exact hcl.closure_subset hx_fr.1
    have hge : 1 ≤ circlePsi 1 x := by
      have hnot : x ∉ {y : ℝ × ℝ | circlePsi 1 y < 1} := fun hlt ↦
        hx_fr.2 ((isOpen_lt hpsi_cont continuous_const).subset_interior_iff.mpr
          (fun _ hy ↦ le_of_lt hy) hlt)
      exact not_lt.mp hnot
    have hmem : x ∈ circleSet 1 \ {(0, 0)} :=
      ⟨mem_circleSet.mpr (le_antisymm hle hge), fun h0 ↦ hx₁ (congrArg Prod.fst h0)⟩
    exact (adDisplacement_eq_circleDisplacement one_ne_zero hmem).symm
  have hfun : dafermosContinuation =
      fun x ↦ if circlePsi 1 x ≤ 1 then circleDisplacement 1 x else adDisplacement x := rfl
  rw [hfun]
  exact ContinuousOn.if hfr_sub hcd_circ.continuousOn (hcd_ad.mono Set.inter_subset_left)

/-- Despite continuous continuation across `circleSet 1 \ {(0, 0)}`, `dafermosContinuation` still
has no limit at `(0, 0)` within `omegaDomain R` (`1 < R`). -/
theorem not_exists_tendsto_dafermosContinuation_omegaDomain {R : ℝ} (hR : 1 < R) :
    ¬ ∃ w : ℝ × ℝ,
      Tendsto dafermosContinuation (nhdsWithin (0, 0) (omegaDomain R)) (nhds w) := by
  rintro ⟨w, hw⟩
  refine not_exists_tendsto_adDisplacement_omegaDomain hR ⟨w, hw.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact dafermosContinuation_eq_adDisplacement_omegaDomain hx

/-- Domain monotonicity of `lensRegion ε R` as `ε` decreases and `R` increases in the nested regime
`0 < ε' ≤ ε < R ≤ R'`. -/
theorem lensRegion_mono {ε' ε R R' : ℝ} (hε' : 0 < ε') (hε : ε' ≤ ε) (hεR : ε < R)
    (hR : R ≤ R') :
    lensRegion ε R ⊆ lensRegion ε' R' := by
  intro x hx
  rcases (mem_lensRegion_iff_circleParam (hε'.trans_le hε) hεR).mp hx with ⟨hx₁, hc_gt, hc_lt⟩
  exact (mem_lensRegion_iff_circleParam hε' ((hε.trans_lt hεR).trans_le hR)).mpr
    ⟨hx₁, hε.trans_lt hc_gt, hc_lt.trans_le hR⟩

/-- Pierced-hole limit `⋃ ε ∈ Ioo 0 R, lensRegion ε R = {x | 0 < x₁ ∧ ψ_R(x) < 1}` (`0 < R`). -/
theorem iUnion_lensRegion_pierced {R : ℝ} (hR : 0 < R) :
    (⋃ ε ∈ Set.Ioo (0 : ℝ) R, lensRegion ε R) = {x | 0 < x.1 ∧ circlePsi R x < 1} := by
  ext x
  simp only [mem_iUnion, mem_Ioo, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨ε, ⟨hε0, hεR⟩, hx⟩
    exact ⟨fst_pos_of_mem_lensRegion hε0 hεR hx, (mem_lensRegion.mp hx).2⟩
  · rintro ⟨hx₁, hlt⟩
    have hparam_pos : 0 < circleParam x := by rw [circleParam_def]; positivity
    have hparam_lt : circleParam x < R := by
      rw [circlePsi_def, div_lt_iff₀ (pow_pos hR 2), one_mul] at hlt
      rw [circleParam_def, div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨circleParam x / 2, ⟨half_pos hparam_pos, by linarith⟩, ?_⟩
    exact (mem_lensRegion_iff_circleParam (half_pos hparam_pos) (by linarith)).mpr
      ⟨hx₁, by linarith, hparam_lt⟩

/-- Unbounded outer-radius limit `⋃ R ∈ Ioi ε, lensRegion ε R = {x | 0 < x₁ ∧ 1 < ψ_ε(x)}`
(`0 < ε`). -/
theorem iUnion_lensRegion_unbounded {ε : ℝ} (hε : 0 < ε) :
    (⋃ R ∈ Set.Ioi ε, lensRegion ε R) = {x | 0 < x.1 ∧ 1 < circlePsi ε x} := by
  ext x
  simp only [mem_iUnion, mem_Ioi, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨R, hεR, hx⟩
    exact ⟨fst_pos_of_mem_lensRegion hε hεR hx, (mem_lensRegion.mp hx).1⟩
  · rintro ⟨hx₁, hgt⟩
    have hparam_gt : ε < circleParam x := by
      rw [circlePsi_def, lt_div_iff₀ (pow_pos hε 2), one_mul] at hgt
      rw [circleParam_def, lt_div_iff₀ (by positivity)]
      linarith
    refine ⟨circleParam x + 1, by linarith, ?_⟩
    exact (mem_lensRegion_iff_circleParam hε (by linarith)).mpr ⟨hx₁, hparam_gt, by linarith⟩

/-- Double limit exhausting the open right half-plane `{x : ℝ × ℝ | 0 < x₁}` as `ε → 0⁺` and
`R → ∞`. -/
theorem iUnion_lensRegion_halfPlane :
    (⋃ ε ∈ Set.Ioi (0 : ℝ), ⋃ R ∈ Set.Ioi ε, lensRegion ε R) = {x : ℝ × ℝ | 0 < x.1} := by
  ext x
  simp only [mem_iUnion, mem_Ioi, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨ε, hε, R, hR, hx⟩
    exact fst_pos_of_mem_lensRegion hε hR hx
  · intro hx₁
    have hparam_pos : 0 < circleParam x := by rw [circleParam_def]; positivity
    refine ⟨circleParam x / 2, half_pos hparam_pos, circleParam x + 1, by linarith, ?_⟩
    exact (mem_lensRegion_iff_circleParam (half_pos hparam_pos) (by linarith)).mpr
      ⟨hx₁, by linarith, by linarith⟩

end Papers.arxiv_2409_07954

end
