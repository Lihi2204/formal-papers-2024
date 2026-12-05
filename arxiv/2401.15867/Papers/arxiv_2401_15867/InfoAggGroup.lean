module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heyang Gong, "An Information Aggregation Operator", arXiv:2401.15867 (v1),
https://arxiv.org/abs/2401.15867. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.Group.Defs

import Mathlib.Algebra.BigOperators.Field

/-!
# The InfoAgg Abelian Group

This module formalizes finite-population Information Aggregation (`infoAgg`, denoted $\cupplus$) on
probability distributions over a finite population `U`, proves its commutativity, associativity
under overlapping support, uniform identity element, and existence and uniqueness of inverses on
full-support distributions (together with sharpness when a coordinate vanishes), and equips
full-support finite probability distributions `PosProbDist U` with a `CommGroup` instance.

## Main declarations

* `Papers.arxiv_2401_15867.ProbDist`, `Papers.arxiv_2401_15867.PosProbDist`: real-valued
  probability distributions and strictly positive (full-support) probability distributions on a
  finite type `U`.
* `Papers.arxiv_2401_15867.uniformProbDist`, `Papers.arxiv_2401_15867.uniformPosProbDist`:
  uniform distribution on a finite nonempty population `U`.
* `Papers.arxiv_2401_15867.overlapMass`, `Papers.arxiv_2401_15867.infoAgg`,
  `Papers.arxiv_2401_15867.infoAgg_proportional`: overlap normalization constant and
  finite-population InfoAgg operator $\cupplus$.
* `Papers.arxiv_2401_15867.infoAgg_comm`,
  `Papers.arxiv_2401_15867.infoAgg_assoc_of_triple_overlap_pos`,
  `Papers.arxiv_2401_15867.infoAgg_uniform`, `Papers.arxiv_2401_15867.uniform_infoAgg`,
  `Papers.arxiv_2401_15867.invProbDist`, `Papers.arxiv_2401_15867.infoAgg_invProbDist`,
  `Papers.arxiv_2401_15867.eq_invProbDist_of_infoAgg_eq_uniform`,
  `Papers.arxiv_2401_15867.not_exists_inv_of_apply_eq_zero`:
  group-theoretic properties of $\cupplus$ on `ProbDist U` and sharpness of the full-support
  hypothesis for inverses.
* `Papers.arxiv_2401_15867.instCommGroupPosProbDist`: canonical `CommGroup (PosProbDist U)`
  structure (the InfoAgg Abelian Group) and concrete `Fin 3` witness
  `Papers.arxiv_2401_15867.finThree_infoAgg_group_witness`.

## Source correspondence

* Section 2.3 (`arXiv:2401.15867v1`, `main.tex`, lines 289–348):
  - Definition `\label{def:agg_rv_finite}` and Eq. `(11)`:
    `Papers.arxiv_2401_15867.ProbDist`, `Papers.arxiv_2401_15867.PosProbDist`,
    `Papers.arxiv_2401_15867.infoAgg`, `Papers.arxiv_2401_15867.infoAgg_proportional`.
  - Commutativity and Associativity properties:
    `Papers.arxiv_2401_15867.infoAgg_comm`,
    `Papers.arxiv_2401_15867.infoAgg_assoc_of_triple_overlap_pos`,
    `Papers.arxiv_2401_15867.exists_fin_three_not_infoAgg_assoc`.
  - Identity Element `\label{property:ident}`:
    `Papers.arxiv_2401_15867.uniformProbDist`, `Papers.arxiv_2401_15867.infoAgg_uniform`,
    `Papers.arxiv_2401_15867.uniform_infoAgg`.
  - Inverse Element `\label{property:inverse}` and InfoAgg Abelian Group:
    `Papers.arxiv_2401_15867.invProbDist`, `Papers.arxiv_2401_15867.infoAgg_invProbDist`,
    `Papers.arxiv_2401_15867.invProbDist_infoAgg`,
    `Papers.arxiv_2401_15867.eq_invProbDist_of_infoAgg_eq_uniform`,
    `Papers.arxiv_2401_15867.not_exists_inv_of_apply_eq_zero`,
    `Papers.arxiv_2401_15867.instCommGroupPosProbDist`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2401_15867

section FiniteDistributions

/-- Finite probability distribution on `U`, bundled as a real-valued function satisfying
`ProbabilityTheory.IsProbDist`. -/
abbrev ProbDist (U : Type*) [Fintype U] : Type _ :=
  {p : U → ℝ // ProbabilityTheory.IsProbDist p}

/-- Strictly positive (full-support) finite probability distribution on `U`. -/
@[ext]
structure PosProbDist (U : Type*) [Fintype U] where
  /-- Coordinate probabilities `p(u)` on `U`. -/
  val : U → ℝ
  /-- Strict positivity on every unit `u ∈ U`. -/
  pos' : ∀ u, 0 < val u
  /-- Total probability mass equals `1`. -/
  sum_eq_one' : ∑ u, val u = 1

variable {U : Type*} [Fintype U]

/-- Every coordinate of `p : ProbDist U` is nonnegative. -/
theorem ProbDist.nonneg (p : ProbDist U) (u : U) : 0 ≤ p.1 u :=
  p.2.nonneg u

/-- The coordinates of `p : ProbDist U` sum to `1`. -/
@[simp]
theorem ProbDist.sum_eq_one (p : ProbDist U) : ∑ u, p.1 u = 1 :=
  p.2.sum_eq_one

/-- Every coordinate of `p : ProbDist U` is at most `1`. -/
theorem ProbDist.le_one (p : ProbDist U) (u : U) : p.1 u ≤ 1 :=
  p.2.le_one u

/-- Any finite type carrying `p : ProbDist U` is nonempty. -/
theorem ProbDist.nonempty (p : ProbDist U) : Nonempty U :=
  p.2.nonempty

/-- Every `p : ProbDist U` has at least one strictly positive coordinate. -/
theorem ProbDist.exists_pos (p : ProbDist U) : ∃ u, 0 < p.1 u :=
  p.2.exists_pos

/-- Canonical equivalence between `ProbDist U` and `PMF U`. -/
noncomputable def probDistEquivPMF : ProbDist U ≃ PMF U :=
  ProbabilityTheory.probDistEquivPMF U

/-- Forget positivity to view `p : PosProbDist U` as an element of `ProbDist U`. -/
@[coe]
def PosProbDist.toProbDist (p : PosProbDist U) : ProbDist U :=
  ⟨p.1, ProbabilityTheory.isProbDist_iff.mpr ⟨fun u ↦ (p.2 u).le, p.3⟩⟩

/-- Canonical coercion viewing a full-support distribution `PosProbDist U` as a `ProbDist U`. -/
scoped instance instCoePosProbDistProbDist : Coe (PosProbDist U) (ProbDist U) :=
  ⟨PosProbDist.toProbDist⟩

/-- Definitional unfolding of `PosProbDist.toProbDist`. -/
theorem PosProbDist.toProbDist_def (p : PosProbDist U) :
    (p : ProbDist U).1 = p.1 := (rfl)

/-- Pointwise evaluation of `(p : ProbDist U)`. -/
@[simp]
theorem PosProbDist.toProbDist_apply (p : PosProbDist U) (u : U) :
    (p : ProbDist U).1 u = p.1 u := (rfl)

/-- Every coordinate of `p : PosProbDist U` is strictly positive. -/
theorem PosProbDist.pos (p : PosProbDist U) (u : U) : 0 < p.1 u :=
  p.2 u

/-- The coordinates of `p : PosProbDist U` sum to `1`. -/
@[simp]
theorem PosProbDist.sum_eq_one (p : PosProbDist U) : ∑ u, p.1 u = 1 :=
  p.3

/-- Injectivity of `PosProbDist.toProbDist`. -/
theorem PosProbDist.toProbDist_injective :
    Function.Injective (PosProbDist.toProbDist : PosProbDist U → ProbDist U) :=
  fun _ _ h ↦ PosProbDist.ext (congrArg (fun q : ProbDist U ↦ q.1) h)

end FiniteDistributions

section UniformAndInfoAgg

private lemma card_pos_real (U : Type*) [Fintype U] [Nonempty U] :
    (0 : ℝ) < Fintype.card U :=
  Nat.cast_pos.mpr Fintype.card_pos

/-- The uniform probability distribution on a finite nonempty population `U`. -/
noncomputable def uniformProbDist (U : Type*) [Fintype U] [Nonempty U] : ProbDist U :=
  ⟨fun _ ↦ 1 / (Fintype.card U : ℝ), ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun _ ↦ by have := card_pos_real U; positivity, by
      have hcard : (Fintype.card U : ℝ) ≠ 0 := (card_pos_real U).ne'
      simp [hcard]⟩⟩

/-- Definitional unfolding of `uniformProbDist`. -/
theorem uniformProbDist_def (U : Type*) [Fintype U] [Nonempty U] :
    (uniformProbDist U).1 = fun _ ↦ 1 / (Fintype.card U : ℝ) := (rfl)

/-- The uniform distribution on a finite nonempty population `U` as a `PosProbDist U`. -/
noncomputable def uniformPosProbDist (U : Type*) [Fintype U] [Nonempty U] : PosProbDist U :=
  ⟨(uniformProbDist U).1, fun u ↦ by
      rw [uniformProbDist_def]
      have := card_pos_real U
      positivity,
    (uniformProbDist U).sum_eq_one⟩

variable {U : Type*} [Fintype U]

/-- Pointwise value of `uniformProbDist U`. -/
@[simp]
theorem uniformProbDist_apply [Nonempty U] (u : U) :
    (uniformProbDist U).1 u = 1 / (Fintype.card U : ℝ) := (rfl)

/-- Every coordinate of `uniformProbDist U` is strictly positive. -/
theorem uniformProbDist_pos [Nonempty U] (u : U) : 0 < (uniformProbDist U).1 u := by
  rw [uniformProbDist_apply]
  have := card_pos_real U
  positivity

/-- Coercing `uniformPosProbDist U` to `ProbDist U` recovers `uniformProbDist U`. -/
@[simp]
theorem toProbDist_uniformPosProbDist [Nonempty U] :
    (uniformPosProbDist U : ProbDist U) = uniformProbDist U := rfl

/-- Pointwise value of `uniformPosProbDist U`. -/
@[simp]
theorem uniformPosProbDist_apply [Nonempty U] (u : U) :
    (uniformPosProbDist U).1 u = 1 / (Fintype.card U : ℝ) := (rfl)

/-- Overlap normalization mass `∑ u, p₁ u * p₂ u` between two finite distributions on `U`. -/
def overlapMass (p₁ p₂ : ProbDist U) : ℝ := ∑ u, p₁.1 u * p₂.1 u

/-- Definitional unfolding of `overlapMass`. -/
theorem overlapMass_def (p₁ p₂ : ProbDist U) :
    overlapMass p₁ p₂ = ∑ u, p₁.1 u * p₂.1 u := (rfl)

/-- Nonnegativity of `overlapMass`. -/
theorem overlapMass_nonneg (p₁ p₂ : ProbDist U) : 0 ≤ overlapMass p₁ p₂ :=
  Finset.sum_nonneg fun u _ ↦ mul_nonneg (p₁.nonneg u) (p₂.nonneg u)

/-- Symmetry of `overlapMass`. -/
theorem overlapMass_comm (p₁ p₂ : ProbDist U) : overlapMass p₁ p₂ = overlapMass p₂ p₁ :=
  Finset.sum_congr rfl fun u _ ↦ mul_comm (p₁.1 u) (p₂.1 u)

/-- `overlapMass p₁ p₂` is strictly positive if and only if `p₁` and `p₂` share a point of
strictly positive mass. -/
theorem overlapMass_pos_iff (p₁ p₂ : ProbDist U) :
    0 < overlapMass p₁ p₂ ↔ ∃ u, 0 < p₁.1 u ∧ 0 < p₂.1 u := by
  rw [overlapMass_def, Finset.sum_pos_iff_of_nonneg
    (fun u _ ↦ mul_nonneg (p₁.nonneg u) (p₂.nonneg u))]
  refine ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, h1, h2⟩ ↦ ⟨u, Finset.mem_univ u, mul_pos h1 h2⟩⟩
  rcases eq_or_lt_of_le (p₁.nonneg u) with h1 | h1
  · simp [← h1] at hu
  rcases eq_or_lt_of_le (p₂.nonneg u) with h2 | h2
  · simp [← h2] at hu
  exact ⟨h1, h2⟩

/-- Overlap mass is strictly positive whenever the first distribution has full support. -/
theorem overlapMass_pos_of_pos_left {p₁ : ProbDist U} (h₁ : ∀ u, 0 < p₁.1 u)
    (p₂ : ProbDist U) : 0 < overlapMass p₁ p₂ := by
  obtain ⟨u, hu₂⟩ := p₂.exists_pos
  exact (overlapMass_pos_iff p₁ p₂).mpr ⟨u, h₁ u, hu₂⟩

/-- Overlap mass is strictly positive whenever the second distribution has full support. -/
theorem overlapMass_pos_of_pos_right (p₁ : ProbDist U) {p₂ : ProbDist U}
    (h₂ : ∀ u, 0 < p₂.1 u) : 0 < overlapMass p₁ p₂ := by
  rw [overlapMass_comm]
  exact overlapMass_pos_of_pos_left h₂ p₁

/-- Normalizing `u ↦ p₁ u * p₂ u` by `overlapMass p₁ p₂ > 0` yields a valid `IsProbDist`. -/
theorem isProbDist_mul_div_overlap {p₁ p₂ : ProbDist U} (hpos : 0 < overlapMass p₁ p₂) :
    ProbabilityTheory.IsProbDist (fun u ↦ (p₁.1 u * p₂.1 u) / overlapMass p₁ p₂) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun u ↦ ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (p₁.nonneg u) (p₂.nonneg u)) hpos.le
  · rw [← Finset.sum_div, ← overlapMass_def, div_self hpos.ne']

/-- Finite-population **Information Aggregation (InfoAgg)** operator $p_1 \cupplus p_2$,
normalizing the coordinatewise product $p_1(u) p_2(u)$ whenever `0 < overlapMass p₁ p₂` (and
defaulting to the uniform distribution when supports are disjoint). -/
noncomputable def infoAgg [Nonempty U] (p₁ p₂ : ProbDist U) : ProbDist U := by
  classical
  exact if h : 0 < overlapMass p₁ p₂ then
    ⟨fun u ↦ (p₁.1 u * p₂.1 u) / overlapMass p₁ p₂, isProbDist_mul_div_overlap h⟩
  else
    uniformProbDist U

/-- Definitional unfolding of `infoAgg`. -/
theorem infoAgg_def [Nonempty U] (p₁ p₂ : ProbDist U) :
    infoAgg p₁ p₂ = by
      classical
      exact if h : 0 < overlapMass p₁ p₂ then
        ⟨fun u ↦ (p₁.1 u * p₂.1 u) / overlapMass p₁ p₂, isProbDist_mul_div_overlap h⟩
      else
        uniformProbDist U := (rfl)

/-- Pointwise evaluation of `infoAgg p₁ p₂` under positive overlap mass. -/
theorem infoAgg_apply_of_overlap_pos [Nonempty U] {p₁ p₂ : ProbDist U}
    (h : 0 < overlapMass p₁ p₂) (u : U) :
    (infoAgg p₁ p₂).1 u = (p₁.1 u * p₂.1 u) / overlapMass p₁ p₂ := by
  classical
  simp [infoAgg_def, h]

/-- Pointwise evaluation of `infoAgg p₁ p₂` when `p₁` has full support. -/
theorem infoAgg_apply_of_pos_left [Nonempty U] {p₁ : ProbDist U} (h₁ : ∀ u, 0 < p₁.1 u)
    (p₂ : ProbDist U) (u : U) :
    (infoAgg p₁ p₂).1 u = (p₁.1 u * p₂.1 u) / overlapMass p₁ p₂ :=
  infoAgg_apply_of_overlap_pos (overlapMass_pos_of_pos_left h₁ p₂) u

/-- Pointwise evaluation of `infoAgg p₁ p₂` when `p₂` has full support. -/
theorem infoAgg_apply_of_pos_right [Nonempty U] (p₁ : ProbDist U) {p₂ : ProbDist U}
    (h₂ : ∀ u, 0 < p₂.1 u) (u : U) :
    (infoAgg p₁ p₂).1 u = (p₁.1 u * p₂.1 u) / overlapMass p₁ p₂ :=
  infoAgg_apply_of_overlap_pos (overlapMass_pos_of_pos_right p₁ h₂) u

/-- Proportionality characterization of `infoAgg`: any distribution `q` proportional to the
pointwise product `u ↦ p₁ u * p₂ u` with positive proportionality constant equals
`infoAgg p₁ p₂`. -/
theorem infoAgg_proportional [Nonempty U] {p₁ p₂ q : ProbDist U} {c : ℝ} (hc : 0 < c)
    (hq : ∀ u, q.1 u = c * (p₁.1 u * p₂.1 u)) :
    q = infoAgg p₁ p₂ := by
  have hsum : 1 = c * overlapMass p₁ p₂ := by
    calc (1 : ℝ) = ∑ u, q.1 u := q.sum_eq_one.symm
      _ = ∑ u, c * (p₁.1 u * p₂.1 u) := Finset.sum_congr rfl fun u _ ↦ hq u
      _ = c * overlapMass p₁ p₂ := by rw [← Finset.mul_sum, overlapMass_def]
  have hov : 0 < overlapMass p₁ p₂ := by nlinarith
  have hc_eq : c = (overlapMass p₁ p₂)⁻¹ := by
    field_simp [hov.ne']
    linarith
  ext u
  rw [infoAgg_apply_of_overlap_pos hov u, hq u, hc_eq, inv_mul_eq_div]

/-- **Commutativity** of InfoAgg: $p_1 \cupplus p_2 = p_2 \cupplus p_1$ for all distributions. -/
theorem infoAgg_comm [Nonempty U] (p₁ p₂ : ProbDist U) :
    infoAgg p₁ p₂ = infoAgg p₂ p₁ := by
  by_cases h : 0 < overlapMass p₁ p₂
  · have h' : 0 < overlapMass p₂ p₁ := (overlapMass_comm p₁ p₂) ▸ h
    ext u
    rw [infoAgg_apply_of_overlap_pos h u, infoAgg_apply_of_overlap_pos h' u,
      mul_comm (p₁.1 u), overlapMass_comm]
  · have h' : ¬ 0 < overlapMass p₂ p₁ := (overlapMass_comm p₁ p₂) ▸ h
    classical
    simp [infoAgg_def, h, h']

/-- **Associativity** of InfoAgg under positive triple overlap mass
`0 < ∑ u, p₁ u * p₂ u * p₃ u`. -/
theorem infoAgg_assoc_of_triple_overlap_pos [Nonempty U] {p₁ p₂ p₃ : ProbDist U}
    (h123 : 0 < ∑ u, p₁.1 u * p₂.1 u * p₃.1 u) :
    infoAgg (infoAgg p₁ p₂) p₃ = infoAgg p₁ (infoAgg p₂ p₃) := by
  have htriple : ∃ u, 0 < p₁.1 u ∧ 0 < p₂.1 u ∧ 0 < p₃.1 u := by
    obtain ⟨u, _, hu⟩ := Finset.sum_pos_iff_of_nonneg (fun u _ ↦
      mul_nonneg (mul_nonneg (p₁.nonneg u) (p₂.nonneg u)) (p₃.nonneg u)) |>.mp h123
    rcases eq_or_lt_of_le (p₁.nonneg u) with h1 | h1
    · simp [← h1] at hu
    rcases eq_or_lt_of_le (p₂.nonneg u) with h2 | h2
    · simp [← h2] at hu
    rcases eq_or_lt_of_le (p₃.nonneg u) with h3 | h3
    · simp [← h3] at hu
    exact ⟨u, h1, h2, h3⟩
  obtain ⟨u₀, hu1, hu2, hu3⟩ := htriple
  have h12 : 0 < overlapMass p₁ p₂ := (overlapMass_pos_iff p₁ p₂).mpr ⟨u₀, hu1, hu2⟩
  have h23 : 0 < overlapMass p₂ p₃ := (overlapMass_pos_iff p₂ p₃).mpr ⟨u₀, hu2, hu3⟩
  have h12_3 : 0 < overlapMass (infoAgg p₁ p₂) p₃ := by
    refine (overlapMass_pos_iff (infoAgg p₁ p₂) p₃).mpr ⟨u₀, ?_, hu3⟩
    rw [infoAgg_apply_of_overlap_pos h12 u₀]
    exact div_pos (mul_pos hu1 hu2) h12
  have h1_23 : 0 < overlapMass p₁ (infoAgg p₂ p₃) := by
    refine (overlapMass_pos_iff p₁ (infoAgg p₂ p₃)).mpr ⟨u₀, hu1, ?_⟩
    rw [infoAgg_apply_of_overlap_pos h23 u₀]
    exact div_pos (mul_pos hu2 hu3) h23
  have hovL : overlapMass (infoAgg p₁ p₂) p₃ =
      (∑ u, p₁.1 u * p₂.1 u * p₃.1 u) / overlapMass p₁ p₂ := by
    rw [overlapMass_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [infoAgg_apply_of_overlap_pos h12 u]
    ring
  have hovR : overlapMass p₁ (infoAgg p₂ p₃) =
      (∑ u, p₁.1 u * p₂.1 u * p₃.1 u) / overlapMass p₂ p₃ := by
    rw [overlapMass_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [infoAgg_apply_of_overlap_pos h23 u]
    ring
  ext u
  rw [infoAgg_apply_of_overlap_pos h12_3 u, infoAgg_apply_of_overlap_pos h12 u, hovL,
    infoAgg_apply_of_overlap_pos h1_23 u, infoAgg_apply_of_overlap_pos h23 u, hovR]
  have h12ne : overlapMass p₁ p₂ ≠ 0 := h12.ne'
  have h23ne : overlapMass p₂ p₃ ≠ 0 := h23.ne'
  have h123ne : (∑ v, p₁.1 v * p₂.1 v * p₃.1 v) ≠ 0 := h123.ne'
  field_simp

/-- Without positive overlap, totalizing disjoint-support products to the uniform distribution fails
associativity on `Fin 3`. -/
theorem exists_fin_three_not_infoAgg_assoc :
    ∃ p₁ p₂ p₃ : ProbDist (Fin 3),
      infoAgg (infoAgg p₁ p₂) p₃ ≠ infoAgg p₁ (infoAgg p₂ p₃) := by
  let d0 : ProbDist (Fin 3) := ⟨Pi.single 0 1, ProbabilityTheory.isProbDist_pi_single 0⟩
  let d1 : ProbDist (Fin 3) := ⟨Pi.single 1 1, ProbabilityTheory.isProbDist_pi_single 1⟩
  refine ⟨d0, d0, d1, fun h ↦ ?_⟩
  have h00 : overlapMass d0 d0 = 1 := by
    simp [overlapMass_def, Fin.sum_univ_three, d0]
  have hd00 : infoAgg d0 d0 = d0 := by
    ext i
    rw [infoAgg_apply_of_overlap_pos (h00 ▸ zero_lt_one) i, h00, div_one]
    fin_cases i <;> simp [d0]
  have h01 : overlapMass d0 d1 = 0 := by
    simp [overlapMass_def, Fin.sum_univ_three, d0, d1]
  have hd01 : infoAgg d0 d1 = uniformProbDist (Fin 3) := by
    classical
    simp [infoAgg_def, h01]
  have h0u : overlapMass d0 (uniformProbDist (Fin 3)) = 1 / 3 := by
    simp [overlapMass_def, Fin.sum_univ_three, d0]
  have hd0u : infoAgg d0 (uniformProbDist (Fin 3)) = d0 := by
    ext i
    rw [infoAgg_apply_of_overlap_pos (by rw [h0u]; norm_num) i, h0u, uniformProbDist_apply]
    fin_cases i <;> norm_num [d0]
  rw [hd00, hd01, hd0u] at h
  have h0 := congrArg (fun p : ProbDist (Fin 3) ↦ p.1 0) h
  norm_num [d0] at h0

/-- **Identity element** (right identity): $p \cupplus U = p$. -/
@[simp]
theorem infoAgg_uniform [Nonempty U] (p : ProbDist U) :
    infoAgg p (uniformProbDist U) = p := by
  have hcard_pos := card_pos_real U
  have hov : overlapMass p (uniformProbDist U) = 1 / (Fintype.card U : ℝ) := by
    rw [overlapMass_def]
    simp_rw [uniformProbDist_apply, ← Finset.sum_mul, p.sum_eq_one, one_mul]
  have hov_pos : 0 < overlapMass p (uniformProbDist U) := by
    rw [hov]
    positivity
  ext u
  rw [infoAgg_apply_of_overlap_pos hov_pos u, uniformProbDist_apply, hov]
  exact mul_div_cancel_right₀ (p.1 u) (by positivity)

/-- **Identity element** (left identity): $U \cupplus p = p$. -/
@[simp]
theorem uniform_infoAgg [Nonempty U] (p : ProbDist U) :
    infoAgg (uniformProbDist U) p = p :=
  (infoAgg_comm (uniformProbDist U) p).trans (infoAgg_uniform p)

/-- The inverse distribution $p^*(u) = p(u)^{-1} / \sum_{v \in U} p(v)^{-1}$ of a full-support
distribution `p : ProbDist U` (`∀ u, 0 < p u`). -/
noncomputable def invProbDist [Nonempty U] (p : ProbDist U) (hpos : ∀ u, 0 < p.1 u) :
    ProbDist U :=
  ⟨fun u ↦ (p.1 u)⁻¹ / ∑ v, (p.1 v)⁻¹, by
    have hsum_pos : 0 < ∑ v, (p.1 v)⁻¹ :=
      Finset.sum_pos (fun v _ ↦ inv_pos.mpr (hpos v)) Finset.univ_nonempty
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun u ↦ ?_, ?_⟩
    · exact div_nonneg (inv_pos.mpr (hpos u)).le hsum_pos.le
    · rw [← Finset.sum_div, div_self hsum_pos.ne']⟩

/-- Definitional unfolding of `invProbDist`. -/
theorem invProbDist_def [Nonempty U] (p : ProbDist U) (hpos : ∀ u, 0 < p.1 u) :
    (invProbDist p hpos).1 = fun u ↦ (p.1 u)⁻¹ / ∑ v, (p.1 v)⁻¹ := (rfl)

/-- Pointwise evaluation of `invProbDist`. -/
@[simp]
theorem invProbDist_apply [Nonempty U] (p : ProbDist U) (hpos : ∀ u, 0 < p.1 u) (u : U) :
    (invProbDist p hpos).1 u = (p.1 u)⁻¹ / ∑ v, (p.1 v)⁻¹ := (rfl)

/-- Every coordinate of `invProbDist p hpos` is strictly positive. -/
theorem invProbDist_pos [Nonempty U] (p : ProbDist U) (hpos : ∀ u, 0 < p.1 u) (u : U) :
    0 < (invProbDist p hpos).1 u := by
  rw [invProbDist_apply]
  have hsum_pos : 0 < ∑ v, (p.1 v)⁻¹ :=
    Finset.sum_pos (fun v _ ↦ inv_pos.mpr (hpos v)) Finset.univ_nonempty
  exact div_pos (inv_pos.mpr (hpos u)) hsum_pos

/-- **Inverse element** (right inverse): for every full-support distribution `p`,
$p \cupplus p^* = U$. -/
theorem infoAgg_invProbDist [Nonempty U] (p : ProbDist U) (hpos : ∀ u, 0 < p.1 u) :
    infoAgg p (invProbDist p hpos) = uniformProbDist U := by
  have hcard_pos := card_pos_real U
  have hsum_pos : 0 < ∑ v, (p.1 v)⁻¹ :=
    Finset.sum_pos (fun v _ ↦ inv_pos.mpr (hpos v)) Finset.univ_nonempty
  have hprod : ∀ u, p.1 u * (invProbDist p hpos).1 u = (∑ v, (p.1 v)⁻¹)⁻¹ := fun u ↦ by
    rw [invProbDist_apply, mul_div_assoc', mul_inv_cancel₀ (hpos u).ne', one_div]
  have hov : overlapMass p (invProbDist p hpos) =
      (Fintype.card U : ℝ) * (∑ v, (p.1 v)⁻¹)⁻¹ := by
    rw [overlapMass_def]
    simp_rw [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hov_pos : 0 < overlapMass p (invProbDist p hpos) := by
    rw [hov]
    positivity
  ext u
  rw [infoAgg_apply_of_overlap_pos hov_pos u, hprod u, hov, uniformProbDist_apply]
  have hsum_ne : (∑ v, (p.1 v)⁻¹)⁻¹ ≠ 0 := inv_ne_zero hsum_pos.ne'
  have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := hcard_pos.ne'
  rw [mul_comm (Fintype.card U : ℝ), ← div_div, div_self hsum_ne]

/-- **Inverse element** (left inverse): for every full-support distribution `p`,
$p^* \cupplus p = U$. -/
theorem invProbDist_infoAgg [Nonempty U] (p : ProbDist U) (hpos : ∀ u, 0 < p.1 u) :
    infoAgg (invProbDist p hpos) p = uniformProbDist U :=
  (infoAgg_comm (invProbDist p hpos) p).trans (infoAgg_invProbDist p hpos)

/-- **Uniqueness of inverse element**: if `q : ProbDist U` has positive overlap with `p` and
`infoAgg p q = uniformProbDist U`, then `p` has strictly positive mass on every unit `u` and
`q = invProbDist p hpos`. -/
theorem eq_invProbDist_of_infoAgg_eq_uniform [Nonempty U] {p q : ProbDist U}
    (hov : 0 < overlapMass p q) (hq : infoAgg p q = uniformProbDist U) :
    ∃ hpos : ∀ u, 0 < p.1 u, q = invProbDist p hpos := by
  have hcard_pos := card_pos_real U
  have hcoord : ∀ u, p.1 u * q.1 u = overlapMass p q / (Fintype.card U : ℝ) := fun u ↦ by
    have hu := congrArg (fun r : ProbDist U ↦ r.1 u) hq
    rw [infoAgg_apply_of_overlap_pos hov u, uniformProbDist_apply] at hu
    have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := hcard_pos.ne'
    have hov_ne : overlapMass p q ≠ 0 := hov.ne'
    field_simp at hu ⊢
    linarith
  have hpos : ∀ u, 0 < p.1 u := fun u ↦ by
    have hmul_pos : 0 < p.1 u * q.1 u := by
      rw [hcoord u]
      positivity
    rcases eq_or_lt_of_le (p.nonneg u) with hp0 | hp_pos
    · simp [← hp0] at hmul_pos
    · exact hp_pos
  refine ⟨hpos, ?_⟩
  have hq_eq : ∀ u, q.1 u = (overlapMass p q / (Fintype.card U : ℝ)) * (p.1 u)⁻¹ := fun u ↦ by
    calc q.1 u = (p.1 u * q.1 u) * (p.1 u)⁻¹ := by
          rw [mul_assoc, mul_comm (q.1 u), ← mul_assoc, mul_inv_cancel₀ (hpos u).ne', one_mul]
      _ = (overlapMass p q / (Fintype.card U : ℝ)) * (p.1 u)⁻¹ := by rw [hcoord u]
  have hsum : ∑ v, (p.1 v)⁻¹ = (Fintype.card U : ℝ) / overlapMass p q := by
    have h1 : (1 : ℝ) = (overlapMass p q / (Fintype.card U : ℝ)) * ∑ v, (p.1 v)⁻¹ := by
      calc (1 : ℝ) = ∑ u, q.1 u := q.sum_eq_one.symm
        _ = ∑ u, (overlapMass p q / (Fintype.card U : ℝ)) * (p.1 u)⁻¹ :=
            Finset.sum_congr rfl fun u _ ↦ hq_eq u
        _ = (overlapMass p q / (Fintype.card U : ℝ)) * ∑ v, (p.1 v)⁻¹ := by
            rw [← Finset.mul_sum]
    have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := hcard_pos.ne'
    have hov_ne : overlapMass p q ≠ 0 := hov.ne'
    field_simp at h1 ⊢
    linarith
  ext u
  rw [invProbDist_apply, hq_eq u, hsum]
  have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := hcard_pos.ne'
  have hov_ne : overlapMass p q ≠ 0 := hov.ne'
  field_simp

/-- Sharpness of the full-support hypothesis for inverses: if `p u₀ = 0` at some unit `u₀`, then no
distribution `q : ProbDist U` can have positive overlap with `p` and satisfy
`infoAgg p q = uniformProbDist U`. -/
theorem not_exists_inv_of_apply_eq_zero [Nonempty U] {p : ProbDist U} {u₀ : U}
    (hz : p.1 u₀ = 0) :
    ¬ ∃ q : ProbDist U, 0 < overlapMass p q ∧ infoAgg p q = uniformProbDist U := by
  rintro ⟨q, hov, hq⟩
  obtain ⟨hpos, _⟩ := eq_invProbDist_of_infoAgg_eq_uniform hov hq
  exact (hpos u₀).ne' hz

end UniformAndInfoAgg

section InfoAggAbelianGroup

variable {U : Type*} [Fintype U]

/-- InfoAgg binary operation on full-support distributions `PosProbDist U`. -/
noncomputable def posInfoAgg [Nonempty U] (p₁ p₂ : PosProbDist U) : PosProbDist U :=
  ⟨(infoAgg (p₁ : ProbDist U) (p₂ : ProbDist U)).1,
    fun u ↦ by
      have hov : 0 < overlapMass (p₁ : ProbDist U) (p₂ : ProbDist U) :=
        overlapMass_pos_of_pos_left p₁.pos (p₂ : ProbDist U)
      rw [infoAgg_apply_of_overlap_pos hov u]
      exact div_pos (mul_pos (p₁.pos u) (p₂.pos u)) hov,
    (infoAgg (p₁ : ProbDist U) (p₂ : ProbDist U)).sum_eq_one⟩

/-- Inverse operation on full-support distributions `PosProbDist U`. -/
noncomputable def invPosProbDist [Nonempty U] (p : PosProbDist U) : PosProbDist U :=
  ⟨(invProbDist (p : ProbDist U) p.pos).1,
    invProbDist_pos (p : ProbDist U) p.pos,
    (invProbDist (p : ProbDist U) p.pos).sum_eq_one⟩

/-- **The InfoAgg Abelian Group**: full-support probability distributions `PosProbDist U` over a
finite nonempty population `U` form a commutative group under $\cupplus$, with identity `1` given by
the uniform distribution `uniformPosProbDist U` and inverse `p⁻¹` given by `invPosProbDist p`. -/
noncomputable scoped instance instCommGroupPosProbDist [Nonempty U] :
    CommGroup (PosProbDist U) where
  mul := posInfoAgg
  mul_assoc p₁ p₂ p₃ := by
    apply PosProbDist.toProbDist_injective
    have h123 : 0 < ∑ u, (p₁ : ProbDist U).1 u * (p₂ : ProbDist U).1 u * (p₃ : ProbDist U).1 u :=
      Finset.sum_pos (fun u _ ↦ mul_pos (mul_pos (p₁.pos u) (p₂.pos u)) (p₃.pos u))
        Finset.univ_nonempty
    exact infoAgg_assoc_of_triple_overlap_pos h123
  one := uniformPosProbDist U
  one_mul p := by
    apply PosProbDist.toProbDist_injective
    exact uniform_infoAgg (p : ProbDist U)
  mul_one p := by
    apply PosProbDist.toProbDist_injective
    exact infoAgg_uniform (p : ProbDist U)
  inv := invPosProbDist
  inv_mul_cancel p := by
    apply PosProbDist.toProbDist_injective
    exact invProbDist_infoAgg (p : ProbDist U) p.pos
  mul_comm p₁ p₂ := by
    apply PosProbDist.toProbDist_injective
    exact infoAgg_comm (p₁ : ProbDist U) (p₂ : ProbDist U)

/-- Coercing `p₁ * p₂` in `PosProbDist U` to `ProbDist U` recovers `infoAgg p₁ p₂`. -/
@[simp]
theorem toProbDist_mul [Nonempty U] (p₁ p₂ : PosProbDist U) :
    ((p₁ * p₂ : PosProbDist U) : ProbDist U) = infoAgg (p₁ : ProbDist U) (p₂ : ProbDist U) :=
  rfl

/-- Coercing `1 : PosProbDist U` to `ProbDist U` recovers `uniformProbDist U`. -/
@[simp]
theorem toProbDist_one [Nonempty U] :
    ((1 : PosProbDist U) : ProbDist U) = uniformProbDist U :=
  rfl

/-- Coercing `p⁻¹ : PosProbDist U` to `ProbDist U` recovers `invProbDist p p.pos`. -/
@[simp]
theorem toProbDist_inv [Nonempty U] (p : PosProbDist U) :
    ((p⁻¹ : PosProbDist U) : ProbDist U) = invProbDist (p : ProbDist U) p.pos :=
  rfl

/-- Pointwise formula for `(p₁ * p₂).1 u` in `PosProbDist U`. -/
theorem posProbDist_mul_apply [Nonempty U] (p₁ p₂ : PosProbDist U) (u : U) :
    (p₁ * p₂).1 u = (p₁.1 u * p₂.1 u) / ∑ v, p₁.1 v * p₂.1 v :=
  infoAgg_apply_of_pos_left p₁.pos (p₂ : ProbDist U) u

/-- Pointwise formula for `(p⁻¹).1 u` in `PosProbDist U`. -/
theorem posProbDist_inv_apply [Nonempty U] (p : PosProbDist U) (u : U) :
    (p⁻¹).1 u = (p.1 u)⁻¹ / ∑ v, (p.1 v)⁻¹ :=
  rfl

/-- Concrete non-degenerate `Fin 3` witness verifying explicit InfoAgg group multiplication,
inverse, and identity laws on `![1 / 2, 1 / 3, 1 / 6]` and `![1 / 4, 1 / 4, 1 / 2]`. -/
theorem finThree_infoAgg_group_witness :
    ∃ p₁ p₂ : PosProbDist (Fin 3),
      p₁ ≠ 1 ∧ p₂ ≠ 1 ∧
      (p₁ * p₂).1 0 = 3 / 7 ∧ (p₁ * p₂).1 1 = 2 / 7 ∧ (p₁ * p₂).1 2 = 2 / 7 ∧
      (p₁⁻¹).1 0 = 2 / 11 ∧ (p₁⁻¹).1 1 = 3 / 11 ∧ (p₁⁻¹).1 2 = 6 / 11 ∧
      p₁ * p₁⁻¹ = 1 := by
  let f₁ : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let f₂ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  have hf₁ : (∀ i, 0 < f₁ i) ∧ ∑ i, f₁ i = 1 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [f₁]
    · simp [Fin.sum_univ_three, f₁]; norm_num
  have hf₂ : (∀ i, 0 < f₂ i) ∧ ∑ i, f₂ i = 1 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [f₂]
    · simp [Fin.sum_univ_three, f₂]; norm_num
  let p₁ : PosProbDist (Fin 3) := ⟨f₁, hf₁.1, hf₁.2⟩
  let p₂ : PosProbDist (Fin 3) := ⟨f₂, hf₂.1, hf₂.2⟩
  refine ⟨p₁, p₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mul_inv_cancel p₁⟩
  · intro h
    have h0 := congrArg (fun p : PosProbDist (Fin 3) ↦ p.1 0) h
    change f₁ 0 = (uniformPosProbDist (Fin 3)).1 0 at h0
    norm_num [f₁] at h0
  · intro h
    have h0 := congrArg (fun p : PosProbDist (Fin 3) ↦ p.1 0) h
    change f₂ 0 = (uniformPosProbDist (Fin 3)).1 0 at h0
    norm_num [f₂] at h0
  · rw [posProbDist_mul_apply]
    simp [Fin.sum_univ_three, p₁, p₂, f₁, f₂]
    norm_num
  · rw [posProbDist_mul_apply]
    simp [Fin.sum_univ_three, p₁, p₂, f₁, f₂]
    norm_num
  · rw [posProbDist_mul_apply]
    simp [Fin.sum_univ_three, p₁, p₂, f₁, f₂]
    norm_num
  · rw [posProbDist_inv_apply]
    simp [Fin.sum_univ_three, p₁, f₁]
    norm_num
  · rw [posProbDist_inv_apply]
    simp [Fin.sum_univ_three, p₁, f₁]
    norm_num
  · rw [posProbDist_inv_apply]
    simp [Fin.sum_univ_three, p₁, f₁]
    norm_num

end InfoAggAbelianGroup

end Papers.arxiv_2401_15867
