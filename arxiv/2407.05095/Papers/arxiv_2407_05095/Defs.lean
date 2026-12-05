module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Weighted cone-volume
   measures of pseudo-cones", arXiv:2407.05095v1, https://arxiv.org/abs/2407.05095v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Integral
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Core Definitions for Weighted Cone-Volume Measures of $C$-Pseudo-Cones

Foundational definitions and basic properties from Sections 1 and 2 of Rolf Schneider,
*Weighted cone-volume measures of pseudo-cones* (`arXiv:2407.05095`), stated on the canonical
`Convex` pseudo-cone carriers of `PaperLib.Geometry.Convex.PseudoCone`:

- **Weight densities** (`IsWeightDensity`, Definition 1 / `\label{D1.1}`): continuous strictly
  positive functions $\Theta : C \setminus \{o\} \to (0, \infty)$ that are positively homogeneous
  of degree $-q$ with $n - 1 < q < n$.
- **Spherical boundary distance** (`sphericalBoundaryDist`, $\Delta(\omega)$): infimum of spherical
  angles between $\omega \subseteq \Omega_{C^\circ}$ and $\partial\Omega_{C^\circ}$, with strict
  positivity on nonempty compact subsets of $\Omega_{C^\circ}$ and sine-pairing lower bounds.
- **Inverse Gauss-map preimages and star sets**:
  - `coeDualSet`, `nuPreimage` ($\nu_K^{-1}(\omega)$), and `coneStarSet`
    ($M(K, \omega) = \bigcup_{x \in \nu_K^{-1}(\omega)} [o, x]$), together with pairwise
    disjointness off `0`, cap containment, and radial characterization.

## Source correspondence

`main.tex` (Sections `\label{sec1}` and `\label{sec2}`):
- `\label{1.2}`, `\label{3.b}`: `nuPreimage`, `coneStarSet`.
- `\label{D1.1}`: `IsWeightDensity`.
- Section 1 (`\Delta(\omega)`): `sphericalBoundaryDist`, `sphericalBoundaryDist_pos`,
  `sin_sphericalBoundaryDist_le_neg_inner`.
-/

@[expose] public section
noncomputable section

open Convex Filter MeasureTheory Metric Module Set Topology TauCeti
open scoped ENNReal Function NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2407_05095

/-- Normalization of a nonzero vector `x : E` to `Metric.sphere (0 : E) 1`. -/
noncomputable def unitVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

@[simp]
theorem coe_unitVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : (unitVec hx : E) = ‖x‖⁻¹ • x := rfl

theorem norm_smul_unitVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖ • (unitVec hx : E) = x :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

/-! ### Section 1: Weight densities (`IsWeightDensity`) -/

section WeightDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `Θ : E → ℝ` is a **weight density** on `C` of degree `-q` if `n - 1 < q < n`
(where `n = finrank ℝ E`), `Θ` is strictly positive and continuous on `C \ {0}`, and
`Θ (c • y) = c ^ (-q) * Θ y` for all `y ∈ C \ {0}` and `c > 0`. -/
def IsWeightDensity (C : ProperCone ℝ E) (q : ℝ) (Θ : E → ℝ) : Prop :=
  ((Module.finrank ℝ E : ℝ) - 1 < q ∧ q < (Module.finrank ℝ E : ℝ)) ∧
    (∀ y ∈ (C : Set E) \ {0}, 0 < Θ y) ∧
    ContinuousOn Θ ((C : Set E) \ {0}) ∧
    ∀ y ∈ (C : Set E) \ {0}, ∀ c : ℝ, 0 < c → Θ (c • y) = c ^ (-q) * Θ y

/-- Definitional unfolding of `IsWeightDensity`. -/
theorem isWeightDensity_def (C : ProperCone ℝ E) (q : ℝ) (Θ : E → ℝ) :
    IsWeightDensity C q Θ =
      (((Module.finrank ℝ E : ℝ) - 1 < q ∧ q < (Module.finrank ℝ E : ℝ)) ∧
        (∀ y ∈ (C : Set E) \ {0}, 0 < Θ y) ∧
        ContinuousOn Θ ((C : Set E) \ {0}) ∧
        ∀ y ∈ (C : Set E) \ {0}, ∀ c : ℝ, 0 < c → Θ (c • y) = c ^ (-q) * Θ y) := rfl

@[simp, grind =]
theorem isWeightDensity_iff {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ} :
    IsWeightDensity C q Θ ↔
      ((Module.finrank ℝ E : ℝ) - 1 < q ∧ q < (Module.finrank ℝ E : ℝ)) ∧
        (∀ y ∈ (C : Set E) \ {0}, 0 < Θ y) ∧
        ContinuousOn Θ ((C : Set E) \ {0}) ∧
        ∀ y ∈ (C : Set E) \ {0}, ∀ c : ℝ, 0 < c → Θ (c • y) = c ^ (-q) * Θ y := Iff.rfl

theorem IsWeightDensity.finrank_sub_one_lt {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ}
    (hΘ : IsWeightDensity C q Θ) : (Module.finrank ℝ E : ℝ) - 1 < q := hΘ.1.1

theorem IsWeightDensity.lt_finrank {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ}
    (hΘ : IsWeightDensity C q Θ) : q < (Module.finrank ℝ E : ℝ) := hΘ.1.2

theorem IsWeightDensity.pos {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ}
    (hΘ : IsWeightDensity C q Θ) {y : E} (hy : y ∈ (C : Set E) \ {0}) : 0 < Θ y := hΘ.2.1 y hy

theorem IsWeightDensity.nonneg {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ}
    (hΘ : IsWeightDensity C q Θ) {y : E} (hy : y ∈ (C : Set E) \ {0}) : 0 ≤ Θ y :=
  (hΘ.pos hy).le

theorem IsWeightDensity.continuousOn {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ}
    (hΘ : IsWeightDensity C q Θ) : ContinuousOn Θ ((C : Set E) \ {0}) := hΘ.2.2.1

theorem IsWeightDensity.smul_pos {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ}
    (hΘ : IsWeightDensity C q Θ) {y : E} (hy : y ∈ (C : Set E) \ {0}) {c : ℝ} (hc : 0 < c) :
    Θ (c • y) = c ^ (-q) * Θ y := hΘ.2.2.2 y hy c hc

/-- A weight density on a nontrivial cone `C` is bounded between two positive constants on the
spherical cap `C ∩ sphere 0 1`. -/
theorem IsWeightDensity.exists_bounds_sphere [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ}
    (hΘ : IsWeightDensity C q Θ) (hC : ∃ p ∈ C, p ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ v : Metric.sphere (0 : E) 1, v.1 ∈ C → m ≤ Θ v.1 ∧ Θ v.1 ≤ M := by
  set S : Set (Metric.sphere (0 : E) 1) := {v | v.1 ∈ C}
  have hS_cpt : IsCompact S :=
    (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : E) 1)).of_isClosed_subset
      (C.isClosed.preimage continuous_subtype_val) (Set.subset_univ _)
  obtain ⟨p, hpC, hp0⟩ := hC
  have hS_ne : S.Nonempty := ⟨unitVec hp0, C.smul_mem hpC (inv_nonneg.mpr (norm_nonneg p))⟩
  have hsub : Subtype.val '' S ⊆ (C : Set E) \ {0} := by
    rintro _ ⟨v, hvC, rfl⟩
    exact ⟨hvC, ne_zero_of_sphere v⟩
  have hcont : ContinuousOn (fun v : Metric.sphere (0 : E) 1 ↦ Θ v.1) S :=
    hΘ.continuousOn.comp continuous_subtype_val.continuousOn fun v hv ↦ hsub ⟨v, hv, rfl⟩
  obtain ⟨v_min, hv_min, hmin⟩ := hS_cpt.exists_isMinOn hS_ne hcont
  obtain ⟨v_max, hv_max, hmax⟩ := hS_cpt.exists_isMaxOn hS_ne hcont
  refine ⟨Θ v_min.1, Θ v_max.1, hΘ.pos ⟨hv_min, ne_zero_of_sphere v_min⟩,
    hmin hv_max, fun v hv ↦ ⟨hmin hv, hmax hv⟩⟩

/-- Every weight density satisfies `m * ‖y‖ ^ (-q) ≤ Θ y ≤ M * ‖y‖ ^ (-q)` on `C \ {0}`. -/
theorem IsWeightDensity.exists_norm_rpow_bounds [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {q : ℝ} {Θ : E → ℝ}
    (hΘ : IsWeightDensity C q Θ) (hC : ∃ p ∈ C, p ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ y ∈ (C : Set E) \ {0}, m * ‖y‖ ^ (-q) ≤ Θ y ∧ Θ y ≤ M * ‖y‖ ^ (-q) := by
  obtain ⟨m, M, hm, hmM, hbounds⟩ := hΘ.exists_bounds_sphere hC
  refine ⟨m, M, hm, hmM, fun y ⟨hyC, hy0⟩ ↦ ?_⟩
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set u : Metric.sphere (0 : E) 1 := unitVec hy0
  have huC : u.1 ∈ C := C.smul_mem hyC (inv_nonneg.mpr hnorm_pos.le)
  have heq : Θ y = ‖y‖ ^ (-q) * Θ u.1 := by
    rw [← hΘ.smul_pos ⟨huC, ne_zero_of_sphere u⟩ hnorm_pos, norm_smul_unitVec hy0]
  obtain ⟨hlo, hhi⟩ := hbounds u huC
  have hrpow_pos : 0 ≤ ‖y‖ ^ (-q) := Real.rpow_nonneg hnorm_pos.le (-q)
  rw [heq, mul_comm m, mul_comm M]
  exact ⟨mul_le_mul_of_nonneg_left hlo hrpow_pos, mul_le_mul_of_nonneg_left hhi hrpow_pos⟩

end WeightDensity

/-! ### Section 2: Spherical distance to boundary (`sphericalBoundaryDist`) -/

section SphericalBoundaryDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **spherical distance**
$\Delta(\omega) = \inf\{\angle(u, v) : u \in \omega,\, v \in \partial\Omega_{C^\circ}\}$
from a subset `ω` of the unit sphere to `frontier (omegaDualCone C)`. -/
noncomputable def sphericalBoundaryDist (C : ProperCone ℝ E)
    (ω : Set (Metric.sphere (0 : E) 1)) : ℝ :=
  sInf ((fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
    InnerProductGeometry.angle p.1.1 p.2.1) '' (ω ×ˢ frontier (omegaDualCone C)))

/-- Definitional unfolding of `sphericalBoundaryDist`. -/
theorem sphericalBoundaryDist_def (C : ProperCone ℝ E)
    (ω : Set (Metric.sphere (0 : E) 1)) :
    sphericalBoundaryDist C ω =
      sInf ((fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
        InnerProductGeometry.angle p.1.1 p.2.1) '' (ω ×ˢ frontier (omegaDualCone C))) := rfl

theorem sphericalBoundaryDist_nonneg (C : ProperCone ℝ E)
    (ω : Set (Metric.sphere (0 : E) 1)) : 0 ≤ sphericalBoundaryDist C ω :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ InnerProductGeometry.angle_nonneg _ _

theorem sphericalBoundaryDist_le_angle {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} {u v : Metric.sphere (0 : E) 1}
    (hu : u ∈ ω) (hv : v ∈ frontier (omegaDualCone C)) :
    sphericalBoundaryDist C ω ≤ InnerProductGeometry.angle u.1 v.1 :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ InnerProductGeometry.angle_nonneg _ _⟩
    ⟨(u, v), ⟨hu, hv⟩, rfl⟩

private lemma exists_mem_frontier_of_path {C : ProperCone ℝ E}
    (γ : Icc (0 : ℝ) 1 → Metric.sphere (0 : E) 1) (hγ_cont : Continuous γ)
    (hγ0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∈ omegaDualCone C)
    (hγ1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∉ omegaDualCone C) :
    (range γ ∩ frontier (omegaDualCone C)).Nonempty := by
  let t0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let t1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  by_cases h1_fr : γ t1 ∈ frontier (omegaDualCone C)
  · exact ⟨γ t1, ⟨t1, rfl⟩, h1_fr⟩
  have h1_not_cl : γ t1 ∈ (closure (omegaDualCone C))ᶜ := by
    intro hcl
    rw [frontier, (isOpen_omegaDualCone C).interior_eq] at h1_fr
    exact h1_fr ⟨hcl, hγ1⟩
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hsub_union : range γ ⊆ omegaDualCone C ∪ (closure (omegaDualCone C))ᶜ := by
    rintro y hy
    by_cases hy_cl : y ∈ closure (omegaDualCone C)
    · left
      have hnot_fr : y ∉ frontier (omegaDualCone C) := fun hfr ↦ by
        have : y ∈ range γ ∩ frontier (omegaDualCone C) := ⟨hy, hfr⟩
        rw [hemp] at this; exact this
      rw [frontier, (isOpen_omegaDualCone C).interior_eq] at hnot_fr
      exact by_contra fun hy_not_om ↦ hnot_fr ⟨hy_cl, hy_not_om⟩
    · exact Or.inr hy_cl
  obtain ⟨y, _, hy1, hy2⟩ := (isConnected_range hγ_cont).2 (omegaDualCone C)
    (closure (omegaDualCone C))ᶜ (isOpen_omegaDualCone C) isClosed_closure.isOpen_compl
    hsub_union ⟨γ t0, ⟨t0, rfl⟩, hγ0⟩ ⟨γ t1, ⟨t1, rfl⟩, h1_not_cl⟩
  exact hy2 (subset_closure hy1)

/-- When `2 ≤ finrank ℝ E`, `C` is salient, and `interior C` is nonempty, the spherical boundary
`frontier (omegaDualCone C)` is nonempty. -/
theorem frontier_omegaDualCone_nonempty (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) :
    (frontier (omegaDualCone C)).Nonempty := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact lt_of_lt_of_le two_pos hn)
  obtain ⟨v, hv_norm, hv_int, hv_polar⟩ :=
    exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv_norm
  have horth_finrank : 1 ≤ Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv0] at h
    omega
  have : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos (by exact horth_finrank)
  obtain ⟨w₀, hw₀_norm⟩ := exists_norm_eq (ℝ ∙ v)ᗮ zero_le_one
  let w : E := w₀.1
  have hw_norm : ‖w‖ = 1 := hw₀_norm
  have hvw : ⟪v, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₀.2
  let pathVec : ℝ → E := fun t ↦ Real.cos (t * Real.pi) • (-v) + Real.sin (t * Real.pi) • w
  have hpath_cont : Continuous pathVec := by fun_prop
  have hpath_norm : ∀ t : ℝ, ‖pathVec t‖ = 1 := by
    intro t
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
    dsimp [pathVec]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv_norm, hw_norm,
      real_inner_comm v w, hvw]
    have hcs := Real.cos_sq_add_sin_sq (t * Real.pi)
    linear_combination hcs
  let γ : Icc (0 : ℝ) 1 → Metric.sphere (0 : E) 1 := fun t ↦
    ⟨pathVec t.1, mem_sphere_zero_iff_norm.mpr (hpath_norm t.1)⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (hpath_cont.comp continuous_subtype_val) _
  have hγ0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∈ omegaDualCone C := by
    have heq : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨-v, by simp [hv_norm]⟩ := by
      apply Subtype.ext; simp [γ, pathVec]
    rw [heq]; exact hv_polar
  have hγ1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∉ omegaDualCone C := by
    have heq : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
        ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩ := by
      apply Subtype.ext; simp [γ, pathVec]
    rw [heq]; intro hmem
    have hlt := (interior_polarCone_iff C v).mp hmem v (interior_subset hv_int) hv0
    rw [real_inner_self_eq_norm_sq, hv_norm] at hlt
    linarith
  exact (exists_mem_frontier_of_path γ hγ_cont hγ0 hγ1).imp fun _ h ↦ h.2

/-- On any nonempty compact subset `ω ⊆ omegaDualCone C` (for `2 ≤ finrank ℝ E`),
`sphericalBoundaryDist C ω` is strictly positive. -/
theorem sphericalBoundaryDist_pos (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) :
    0 < sphericalBoundaryDist C ω := by
  have hfr_ne : (frontier (omegaDualCone C)).Nonempty :=
    frontier_omegaDualCone_nonempty hn hsal hint
  have hfr_cpt : IsCompact (frontier (omegaDualCone C)) :=
    (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : E) 1)).of_isClosed_subset
      isClosed_frontier (subset_univ _)
  have hcont : Continuous (fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
      InnerProductGeometry.angle p.1.1 p.2.1) := by
    unfold InnerProductGeometry.angle
    refine Real.continuous_arccos.comp ?_
    refine ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).div ?_ fun p ↦ ?_
    · exact ((continuous_subtype_val.comp continuous_fst).norm).mul
        ((continuous_subtype_val.comp continuous_snd).norm)
    · simp [norm_eq_of_mem_sphere]
  obtain ⟨⟨u₀, v₀⟩, ⟨hu₀, hv₀⟩, hmin⟩ :=
    (hω_cpt.prod hfr_cpt).exists_isMinOn (hω_ne.prod hfr_ne) hcont.continuousOn
  have hleast : IsLeast ((fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
      InnerProductGeometry.angle p.1.1 p.2.1) '' (ω ×ˢ frontier (omegaDualCone C)))
      (InnerProductGeometry.angle u₀.1 v₀.1) :=
    ⟨⟨(u₀, v₀), ⟨hu₀, hv₀⟩, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hmin hp⟩
  rw [sphericalBoundaryDist_def, hleast.csInf_eq]
  have huv_ne : u₀.1 ≠ v₀.1 := fun heq ↦
    hv₀.2 ((isOpen_omegaDualCone C).interior_eq.symm ▸ (Subtype.ext heq ▸ hω_sub hu₀))
  rw [InnerProductGeometry.angle, norm_eq_of_mem_sphere u₀, norm_eq_of_mem_sphere v₀, mul_one,
    div_one]
  refine Real.arccos_pos.mpr ?_
  have hle : ⟪u₀.1, v₀.1⟫ ≤ 1 := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm u₀.1 v₀.1)
    simpa [norm_eq_of_mem_sphere u₀, norm_eq_of_mem_sphere v₀] using h1
  refine lt_of_le_of_ne hle fun heq ↦ huv_ne ?_
  have h0 : ⟪u₀.1 - v₀.1, u₀.1 - v₀.1⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, norm_eq_of_mem_sphere v₀,
      real_inner_comm u₀.1 v₀.1, heq]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- For any `ω ⊆ omegaDualCone C` and any unit vector `x ∈ C ∩ sphere 0 1`,
`Real.sin (sphericalBoundaryDist C ω) ≤ -⟪x, u.1⟫` for all `u ∈ ω`. -/
theorem sin_sphericalBoundaryDist_le_neg_inner
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_sub : ω ⊆ omegaDualCone C) {u : Metric.sphere (0 : E) 1} (hu : u ∈ ω)
    {x : E} (hxC : x ∈ C) (hx_norm : ‖x‖ = 1) :
    Real.sin (sphericalBoundaryDist C ω) ≤ -⟪x, u.1⟫ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx_norm
  set a : ℝ := -⟪x, u.1⟫
  have ha_pos : 0 < a := by
    dsimp [a]; rw [neg_pos, real_inner_comm]
    exact (interior_polarCone_iff C u.1).mp (hω_sub hu) x hxC hx0
  have ha_le_one : a ≤ 1 := by
    have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm x u.1)
    rw [hx_norm, norm_eq_of_mem_sphere u, mul_one] at h1
    dsimp [a]; linarith
  rcases eq_or_lt_of_le ha_le_one with ha1 | ha_lt
  · rw [ha1]; exact Real.sin_le_one _
  have hc_sq_pos : 0 < 1 - a ^ 2 := by nlinarith
  set c : ℝ := Real.sqrt (1 - a ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc_sq_pos
  have hc_sq : c ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hc_sq_pos.le
  let w : E := u.1 + a • x
  have hwx : ⟪w, x⟫ = 0 := by
    dsimp [w, a]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx_norm,
      real_inner_comm x u.1]
    ring
  have hwu : ⟪w, u.1⟫ = 1 - a ^ 2 := by
    dsimp [w, a]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u]
    ring
  have hw_norm_sq : ‖w‖ ^ 2 = 1 - a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [w]; rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx_norm, real_inner_comm x u.1]
    dsimp [a]; ring
  have hw_norm : ‖w‖ = c := by
    rw [← sq_eq_sq₀ (norm_nonneg w) hc_pos.le, hw_norm_sq, hc_sq]
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; linarith
  let v₀ : Metric.sphere (0 : E) 1 := unitVec hw0
  have huv₀ : ⟪u.1, v₀.1⟫ = c := by
    change ⟪u.1, (unitVec hw0).1⟫ = c
    rw [coe_unitVec, real_inner_smul_right, real_inner_comm w u.1, hwu, hw_norm, ← hc_sq]
    field_simp [hc_pos.ne']
  have hv₀x : ⟪v₀.1, x⟫ = 0 := by
    change ⟪(unitVec hw0).1, x⟫ = 0
    rw [coe_unitVec, real_inner_smul_left, hwx, mul_zero]
  have hv₀_notMem : v₀ ∉ omegaDualCone C := fun hmem ↦ by
    have hlt := (interior_polarCone_iff C v₀.1).mp hmem x hxC hx0
    linarith
  let pathVec : ℝ → E := fun t ↦ (1 - t) • u.1 + t • v₀.1
  have hpath_cont : Continuous pathVec :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hpath_norm_sq : ∀ t : ℝ, ‖pathVec t‖ ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - t) * c + t ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq]
    dsimp [pathVec]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere v₀, real_inner_comm u.1 v₀.1, huv₀]
    ring
  have hpath_ne : ∀ t ∈ Icc (0 : ℝ) 1, pathVec t ≠ 0 := fun t ⟨ht0, ht1⟩ h0 ↦ by
    have hsq := hpath_norm_sq t
    rw [h0, norm_zero] at hsq
    have hquad : (1 - t) ^ 2 + 2 * t * (1 - t) * c + t ^ 2 ≥ (1 - t) ^ 2 + t ^ 2 := by
      have : 0 ≤ 2 * t * (1 - t) * c := by positivity
      linarith
    have hpos : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith
    linarith
  let γ : Icc (0 : ℝ) 1 → Metric.sphere (0 : E) 1 := fun t ↦ unitVec (hpath_ne t.1 t.2)
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul ?_ (hpath_cont.comp continuous_subtype_val)
    exact (hpath_cont.comp continuous_subtype_val).norm.inv₀
      (fun t ↦ norm_ne_zero_iff.mpr (hpath_ne t.1 t.2))
  have hγ0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = u := by
    apply Subtype.ext; dsimp [γ, pathVec]; simp [norm_eq_of_mem_sphere u]
  have hγ1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = v₀ := by
    apply Subtype.ext; dsimp [γ, pathVec]; simp [norm_eq_of_mem_sphere v₀]
  obtain ⟨v_star, ⟨t_star, rfl⟩, hv_fr⟩ :=
    exists_mem_frontier_of_path γ hγ_cont (hγ0 ▸ hω_sub hu) (hγ1 ▸ hv₀_notMem)
  set t : ℝ := t_star.1
  have ht0 : 0 ≤ t := t_star.2.1
  have ht1 : t ≤ 1 := t_star.2.2
  have hc_le_one : c ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hnum_nonneg : 0 ≤ (1 - t) + t * c := by positivity
  have hnorm_pos : 0 < ‖pathVec t‖ := norm_pos_iff.mpr (hpath_ne t t_star.2)
  have hinner_ge_c : c ≤ ⟪u.1, (γ t_star).1⟫ := by
    change c ≤ ⟪u.1, (unitVec (hpath_ne t_star.1 t_star.2)).1⟫
    rw [coe_unitVec, real_inner_smul_right]
    have hnum : ⟪u.1, pathVec t⟫ = (1 - t) + t * c := by
      dsimp [pathVec]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, huv₀]
      ring
    rw [hnum, mul_comm ‖pathVec t‖⁻¹, ← div_eq_mul_inv, le_div_iff₀ hnorm_pos]
    refine le_of_sq_le_sq ?_ hnum_nonneg
    rw [mul_pow, hpath_norm_sq t]
    have hdiff : ((1 - t) + t * c) ^ 2 - c ^ 2 * ((1 - t) ^ 2 + 2 * t * (1 - t) * c + t ^ 2) =
        (1 - t) * (1 - c ^ 2) * ((1 - t) + 2 * t * c) := by ring
    have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hrest : 0 ≤ (1 - t) * (1 - c ^ 2) * ((1 - t) + 2 * t * c) := by positivity
    linarith
  have hangle_le : InnerProductGeometry.angle u.1 (γ t_star).1 ≤ Real.arcsin a := by
    rw [InnerProductGeometry.angle, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere (γ t_star),
      mul_one, div_one]
    have harc_eq : Real.arcsin a = Real.arccos c := by
      have hcos : Real.cos (Real.arcsin a) = c := Real.cos_arcsin a
      rw [← hcos, Real.arccos_cos (by linarith [Real.arcsin_nonneg.mpr ha_pos.le])
        ((Real.arcsin_le_pi_div_two a).trans (by linarith [Real.pi_pos]))]
    rw [harc_eq]
    exact Real.arccos_le_arccos hinner_ge_c
  have hdist_le : sphericalBoundaryDist C ω ≤ Real.arcsin a :=
    (sphericalBoundaryDist_le_angle hu hv_fr).trans hangle_le
  have hdist_nonneg : -(Real.pi / 2) ≤ sphericalBoundaryDist C ω :=
    by linarith [sphericalBoundaryDist_nonneg C ω, Real.pi_pos]
  have harc_le : Real.arcsin a ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two a
  calc Real.sin (sphericalBoundaryDist C ω)
      ≤ Real.sin (Real.arcsin a) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two hdist_nonneg harc_le hdist_le
    _ = a := Real.sin_arcsin (by linarith) ha_le_one

/-- For nonempty `ω ⊆ omegaDualCone C`, `sphericalBoundaryDist C ω < π / 2`. -/
theorem sphericalBoundaryDist_lt_half_pi (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty)
    (hω_sub : ω ⊆ omegaDualCone C) :
    sphericalBoundaryDist C ω < Real.pi / 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact lt_of_lt_of_le two_pos hn)
  obtain ⟨u, hu⟩ := hω_ne
  obtain ⟨v, hv_norm, hv_int, _⟩ :=
    exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv_norm
  set a : ℝ := -⟪v, u.1⟫
  have hv_inner_pos : 0 < a := by
    dsimp [a]; rw [neg_pos, real_inner_comm]
    exact (interior_polarCone_iff C u.1).mp (hω_sub hu) v (interior_subset hv_int) hv0
  have ha_le_one : a ≤ 1 := by
    have hcs := abs_real_inner_le_norm v u.1
    rw [hv_norm, norm_eq_of_mem_sphere u, mul_one] at hcs
    dsimp [a]; linarith [(neg_le_abs _).trans hcs]
  have hex_orth : ∃ (c : ℝ) (v₀ : Metric.sphere (0 : E) 1),
      0 ≤ c ∧ c ≤ 1 ∧ ⟪u.1, v₀.1⟫ = c ∧ v₀ ∉ closure (omegaDualCone C) := by
    rcases eq_or_lt_of_le ha_le_one with ha1 | hv_inner_lt
    · have heq : ⟪v, u.1⟫ = -1 := by dsimp [a] at ha1; linarith
      have h0 : ⟪v + u.1, v + u.1⟫ = 0 := by
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hv_norm, norm_eq_of_mem_sphere u, real_inner_comm v u.1, heq]
        ring
      have hvu : v = -u.1 := eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp h0)
      have horth_finrank : 1 ≤ Module.finrank ℝ (ℝ ∙ v)ᗮ := by
        have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton hv0] at h
        omega
      have : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos (by exact horth_finrank)
      obtain ⟨w₀, hw₀_norm⟩ := exists_norm_eq (ℝ ∙ v)ᗮ zero_le_one
      have hvw₀ : ⟪v, w₀.1⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₀.2
      let v₀ : Metric.sphere (0 : E) 1 := ⟨w₀.1, mem_sphere_zero_iff_norm.mpr hw₀_norm⟩
      refine ⟨0, v₀, le_rfl, zero_le_one, ?_, ?_⟩
      · change ⟪u.1, w₀.1⟫ = 0
        have : u.1 = -v := by rw [hvu, neg_neg]
        rw [this, inner_neg_left, hvw₀, neg_zero]
      · intro hcl
        have hpol_sub : closure (omegaDualCone C) ⊆
            {w : Metric.sphere (0 : E) 1 | w.1 ∈ polarCone C} :=
          ((polarCone C).isClosed.preimage continuous_subtype_val).closure_subset_iff.mpr
            fun w (hw : w.1 ∈ interior (polarCone C : Set E)) ↦
              interior_subset (s := (polarCone C : Set E)) hw
        have hw₀_pol : w₀.1 ∈ polarCone C := hpol_sub hcl
        have hw₀_val_norm : ‖w₀.1‖ = 1 := hw₀_norm
        obtain ⟨r, hr_pos, hr_ball⟩ :=
          Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_int)
        have hmem_C : v + (r / 2) • w₀.1 ∈ (C : Set E) := by
          apply hr_ball
          rw [Metric.mem_ball, dist_self_add_left, norm_smul,
            Real.norm_of_nonneg (half_pos hr_pos).le, hw₀_val_norm, mul_one]
          linarith
        have hle0 := mem_polarCone.mp hw₀_pol (v + (r / 2) • w₀.1) hmem_C
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw₀_val_norm,
          real_inner_comm v w₀.1, hvw₀, zero_add, one_pow, mul_one] at hle0
        linarith
    · have hc_sq_pos : 0 < 1 - a ^ 2 := by nlinarith
      set c : ℝ := Real.sqrt (1 - a ^ 2)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hc_sq_pos
      have hc_sq : c ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hc_sq_pos.le
      let w : E := u.1 + a • v
      have hwu : ⟪w, u.1⟫ = 1 - a ^ 2 := by
        dsimp [w, a]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere u]
        ring
      have hw_norm_sq : ‖w‖ ^ 2 = 1 - a ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [w]; rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hv_norm, real_inner_comm v u.1]
        dsimp [a]; ring
      have hw_norm : ‖w‖ = c := by
        rw [← sq_eq_sq₀ (norm_nonneg w) hc_pos.le, hw_norm_sq, hc_sq]
      have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; linarith
      let v₀ : Metric.sphere (0 : E) 1 := unitVec hw0
      refine ⟨c, v₀, hc_pos.le, Real.sqrt_le_one.mpr (by nlinarith), ?_, ?_⟩
      · change ⟪u.1, (unitVec hw0).1⟫ = c
        rw [coe_unitVec, real_inner_smul_right, real_inner_comm w u.1, hwu, hw_norm, ← hc_sq]
        field_simp [hc_pos.ne']
      · intro hcl
        have hpol_sub : closure (omegaDualCone C) ⊆
            {w : Metric.sphere (0 : E) 1 | w.1 ∈ polarCone C} :=
          ((polarCone C).isClosed.preimage continuous_subtype_val).closure_subset_iff.mpr
            fun w (hw : w.1 ∈ interior (polarCone C : Set E)) ↦
              interior_subset (s := (polarCone C : Set E)) hw
        have hv₀_pol : v₀.1 ∈ polarCone C := hpol_sub hcl
        obtain ⟨r, hr_pos, hr_ball⟩ :=
          Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_int)
        have hmem_C : v + (r / 2) • v₀.1 ∈ (C : Set E) := by
          apply hr_ball
          rw [Metric.mem_ball, dist_self_add_left, norm_smul,
            Real.norm_of_nonneg (half_pos hr_pos).le, norm_eq_of_mem_sphere v₀, mul_one]
          linarith
        have hle0 := mem_polarCone.mp hv₀_pol (v + (r / 2) • v₀.1) hmem_C
        have hwv : ⟪w, v⟫ = 0 := by
          dsimp [w, a]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            hv_norm, real_inner_comm v u.1]
          ring
        have hv₀v : ⟪v₀.1, v⟫ = 0 := by
          change ⟪(unitVec hw0).1, v⟫ = 0
          rw [coe_unitVec, real_inner_smul_left, hwv, mul_zero]
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere v₀, hv₀v, zero_add, one_pow, mul_one] at hle0
        linarith
  obtain ⟨c, v₀, hc_nonneg, hc_le_one, huv₀, hv₀_not_cl⟩ := hex_orth
  let pathVec : ℝ → E := fun t ↦ (1 - t) • u.1 + t • v₀.1
  have hpath_cont : Continuous pathVec :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hpath_norm_sq : ∀ t : ℝ, ‖pathVec t‖ ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - t) * c + t ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq]
    dsimp [pathVec]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere v₀, real_inner_comm u.1 v₀.1, huv₀]
    ring
  have hpath_ne : ∀ t ∈ Icc (0 : ℝ) 1, pathVec t ≠ 0 := fun t ⟨ht0, ht1⟩ h0 ↦ by
    have hsq := hpath_norm_sq t
    rw [h0, norm_zero] at hsq
    have hquad : (1 - t) ^ 2 + 2 * t * (1 - t) * c + t ^ 2 ≥ (1 - t) ^ 2 + t ^ 2 := by
      have : 0 ≤ 2 * t * (1 - t) * c := by positivity
      linarith
    have hpos : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith
    linarith
  let γ : Icc (0 : ℝ) 1 → Metric.sphere (0 : E) 1 := fun t ↦ unitVec (hpath_ne t.1 t.2)
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul ?_ (hpath_cont.comp continuous_subtype_val)
    exact (hpath_cont.comp continuous_subtype_val).norm.inv₀
      (fun t ↦ norm_ne_zero_iff.mpr (hpath_ne t.1 t.2))
  have hγ0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = u := by
    apply Subtype.ext; dsimp [γ, pathVec]; simp [norm_eq_of_mem_sphere u]
  have hγ1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = v₀ := by
    apply Subtype.ext; dsimp [γ, pathVec]; simp [norm_eq_of_mem_sphere v₀]
  have hmeet : (range γ ∩ frontier (omegaDualCone C)).Nonempty := by
    let t0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let t1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub_union : range γ ⊆ omegaDualCone C ∪ (closure (omegaDualCone C))ᶜ := by
      rintro y hy
      by_cases hy_cl : y ∈ closure (omegaDualCone C)
      · left
        have hnot_fr : y ∉ frontier (omegaDualCone C) := fun hfr ↦ by
          have : y ∈ range γ ∩ frontier (omegaDualCone C) := ⟨hy, hfr⟩
          rw [hemp] at this; exact this
        rw [frontier, (isOpen_omegaDualCone C).interior_eq] at hnot_fr
        exact by_contra fun hy_not_om ↦ hnot_fr ⟨hy_cl, hy_not_om⟩
      · exact Or.inr hy_cl
    obtain ⟨y, _, hy1, hy2⟩ := (isConnected_range hγ_cont).2 (omegaDualCone C)
      (closure (omegaDualCone C))ᶜ (isOpen_omegaDualCone C) isClosed_closure.isOpen_compl
      hsub_union ⟨γ t0, ⟨t0, rfl⟩, hγ0 ▸ hω_sub hu⟩ ⟨γ t1, ⟨t1, rfl⟩, hγ1 ▸ hv₀_not_cl⟩
    exact hy2 (subset_closure hy1)
  obtain ⟨v_star, ⟨t_star, rfl⟩, hv_fr⟩ := hmeet
  set t : ℝ := t_star.1
  have ht0 : 0 ≤ t := t_star.2.1
  have ht1 : t ≤ 1 := t_star.2.2
  have ht1_lt : t < 1 := by
    refine lt_of_le_of_ne ht1 fun h1 ↦ hv₀_not_cl ?_
    have ht_eq : t_star = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h1
    have hv_eq : γ t_star = v₀ := ht_eq ▸ hγ1
    exact hv_eq ▸ hv_fr.1
  have hnum_pos : 0 < (1 - t) + t * c := by
    have : 0 < 1 - t := sub_pos.mpr ht1_lt
    have : 0 ≤ t * c := mul_nonneg ht0 hc_nonneg
    linarith
  have hnorm_pos : 0 < ‖pathVec t‖ := norm_pos_iff.mpr (hpath_ne t t_star.2)
  have hinner_ge_c : c ≤ ⟪u.1, (γ t_star).1⟫ := by
    change c ≤ ⟪u.1, (unitVec (hpath_ne t_star.1 t_star.2)).1⟫
    rw [coe_unitVec, real_inner_smul_right]
    have hnum : ⟪u.1, pathVec t⟫ = (1 - t) + t * c := by
      dsimp [pathVec]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, huv₀]
      ring
    rw [hnum, mul_comm ‖pathVec t‖⁻¹, ← div_eq_mul_inv, le_div_iff₀ hnorm_pos]
    refine le_of_sq_le_sq ?_ hnum_pos.le
    rw [mul_pow, hpath_norm_sq t]
    have hdiff : ((1 - t) + t * c) ^ 2 - c ^ 2 * ((1 - t) ^ 2 + 2 * t * (1 - t) * c + t ^ 2) =
        (1 - t) * (1 - c ^ 2) * ((1 - t) + 2 * t * c) := by ring
    have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hrest : 0 ≤ (1 - t) * (1 - c ^ 2) * ((1 - t) + 2 * t * c) := by positivity
    linarith
  have hinner_pos : 0 < ⟪u.1, (γ t_star).1⟫ := by
    change 0 < ⟪u.1, (unitVec (hpath_ne t_star.1 t_star.2)).1⟫
    rw [coe_unitVec, real_inner_smul_right]
    have hnum : ⟪u.1, pathVec t⟫ = (1 - t) + t * c := by
      dsimp [pathVec]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, huv₀]
      ring
    rw [hnum]
    positivity
  calc sphericalBoundaryDist C ω
      ≤ InnerProductGeometry.angle u.1 (γ t_star).1 := sphericalBoundaryDist_le_angle hu hv_fr
    _ < Real.pi / 2 := by
        rw [InnerProductGeometry.angle, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere (γ t_star),
          mul_one, div_one]
        exact Real.arccos_lt_pi_div_two.mpr hinner_pos

end SphericalBoundaryDist

/-! ### Section 3: Inverse Gauss map preimages, star sets, and Borel measures -/

section Measures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Embedding a set `s : Set (omegaDualCone C)` into `Metric.sphere (0 : E) 1`. -/
def coeDualSet (C : ProperCone ℝ E) (s : Set (omegaDualCone C)) :
    Set (Metric.sphere (0 : E) 1) :=
  ((↑) : omegaDualCone C → Metric.sphere (0 : E) 1) '' s

theorem coeDualSet_def (C : ProperCone ℝ E) (s : Set (omegaDualCone C)) :
    coeDualSet C s = ((↑) : omegaDualCone C → Metric.sphere (0 : E) 1) '' s := rfl

@[simp]
theorem coeDualSet_empty (C : ProperCone ℝ E) : coeDualSet C ∅ = ∅ := Set.image_empty _

theorem coeDualSet_subset_omegaDualCone (C : ProperCone ℝ E) (s : Set (omegaDualCone C)) :
    coeDualSet C s ⊆ omegaDualCone C := by
  rintro _ ⟨u, _, rfl⟩; exact u.2

theorem coeDualSet_iUnion (C : ProperCone ℝ E) (s : ℕ → Set (omegaDualCone C)) :
    coeDualSet C (⋃ i, s i) = ⋃ i, coeDualSet C (s i) :=
  Set.image_iUnion

theorem pairwise_disjoint_coeDualSet (C : ProperCone ℝ E) {s : ℕ → Set (omegaDualCone C)}
    (hdisj : Pairwise (Disjoint on s)) :
    Pairwise (Disjoint on fun i ↦ coeDualSet C (s i)) := by
  intro i j hij
  change Disjoint (coeDualSet C (s i)) (coeDualSet C (s j))
  exact (hdisj hij).image Subtype.coe_injective.injOn (subset_univ _) (subset_univ _)

/-- The inverse Gauss-map preimage $\nu_K^{-1}(\omega) \subseteq \partial' K$ for
`ω ⊆ omegaDualCone C`. -/
def nuPreimage (C : ProperCone ℝ E) (K : Set E) (ω : Set (Metric.sphere (0 : E) 1)) : Set E :=
  {y ∈ smoothInnerBoundary C K | ∃ u ∈ ω, IsPseudoOuterNormal K y u.1}

theorem nuPreimage_def (C : ProperCone ℝ E) (K : Set E) (ω : Set (Metric.sphere (0 : E) 1)) :
    nuPreimage C K ω =
      {y ∈ smoothInnerBoundary C K | ∃ u ∈ ω, IsPseudoOuterNormal K y u.1} := rfl

@[simp, grind =]
theorem mem_nuPreimage {C : ProperCone ℝ E} {K : Set E} {ω : Set (Metric.sphere (0 : E) 1)}
    {y : E} :
    y ∈ nuPreimage C K ω ↔
      y ∈ smoothInnerBoundary C K ∧ ∃ u ∈ ω, IsPseudoOuterNormal K y u.1 := Iff.rfl

@[simp]
theorem nuPreimage_empty (C : ProperCone ℝ E) (K : Set E) : nuPreimage C K ∅ = ∅ := by
  ext y; simp

theorem nuPreimage_subset_smoothInnerBoundary (C : ProperCone ℝ E) (K : Set E)
    (ω : Set (Metric.sphere (0 : E) 1)) :
    nuPreimage C K ω ⊆ smoothInnerBoundary C K := fun _ hy ↦ hy.1

theorem nuPreimage_subset_innerFrontier (C : ProperCone ℝ E) (K : Set E)
    (ω : Set (Metric.sphere (0 : E) 1)) :
    nuPreimage C K ω ⊆ innerFrontier C K := fun _ hy ↦ hy.1.1.1

theorem nuPreimage_iUnion (C : ProperCone ℝ E) (K : Set E)
    (ω : ℕ → Set (Metric.sphere (0 : E) 1)) :
    nuPreimage C K (⋃ i, ω i) = ⋃ i, nuPreimage C K (ω i) := by
  ext y
  simp only [mem_nuPreimage, mem_iUnion]
  exact ⟨fun ⟨hys, u, ⟨i, hu⟩, hnu⟩ ↦ ⟨i, hys, u, hu, hnu⟩,
    fun ⟨i, hys, u, hu, hnu⟩ ↦ ⟨hys, u, ⟨i, hu⟩, hnu⟩⟩

theorem pairwise_disjoint_nuPreimage (C : ProperCone ℝ E) (K : Set E)
    {ω : ℕ → Set (Metric.sphere (0 : E) 1)} (hdisj : Pairwise (Disjoint on ω)) :
    Pairwise (Disjoint on fun i ↦ nuPreimage C K (ω i)) := by
  intro i j hij
  change Disjoint (nuPreimage C K (ω i)) (nuPreimage C K (ω j))
  rw [Set.disjoint_iff]
  rintro y ⟨⟨hysmooth, u, hu, hnu⟩, ⟨_, v, hv, hnv⟩⟩
  have : Nontrivial E := ⟨⟨u.1, 0, ne_zero_of_sphere u⟩⟩
  have huv : u = v :=
    (eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hysmooth.1.1.1, hysmooth.1.2⟩ hnu).trans
      (eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hysmooth.1.1.1, hysmooth.1.2⟩ hnv).symm
  exact Set.disjoint_iff.mp (hdisj hij) ⟨hu, huv ▸ hv⟩

/-- The cone-volume star set $M(K, \omega) = \bigcup_{x \in \nu_K^{-1}(\omega)} [o, x]$. -/
def coneStarSet (C : ProperCone ℝ E) (K : Set E) (ω : Set (Metric.sphere (0 : E) 1)) : Set E :=
  ⋃ x ∈ nuPreimage C K ω, segment ℝ (0 : E) x

theorem coneStarSet_def (C : ProperCone ℝ E) (K : Set E) (ω : Set (Metric.sphere (0 : E) 1)) :
    coneStarSet C K ω = ⋃ x ∈ nuPreimage C K ω, segment ℝ (0 : E) x := rfl

@[simp, grind =]
theorem mem_coneStarSet {C : ProperCone ℝ E} {K : Set E} {ω : Set (Metric.sphere (0 : E) 1)}
    {y : E} :
    y ∈ coneStarSet C K ω ↔ ∃ x ∈ nuPreimage C K ω, y ∈ segment ℝ (0 : E) x := by
  simp only [coneStarSet_def, mem_iUnion, exists_prop]

@[simp]
theorem coneStarSet_empty (C : ProperCone ℝ E) (K : Set E) : coneStarSet C K ∅ = ∅ := by
  ext y
  simp only [mem_coneStarSet, nuPreimage_empty, mem_empty_iff_false, false_and, exists_false]

theorem coneStarSet_iUnion (C : ProperCone ℝ E) (K : Set E)
    (ω : ℕ → Set (Metric.sphere (0 : E) 1)) :
    coneStarSet C K (⋃ i, ω i) = ⋃ i, coneStarSet C K (ω i) := by
  ext y
  simp only [mem_coneStarSet, nuPreimage_iUnion, mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hx⟩, hy⟩ ↦ ⟨i, x, hx, hy⟩, fun ⟨i, x, hx, hy⟩ ↦ ⟨x, ⟨i, hx⟩, hy⟩⟩

/-- For a $C$-pseudo-cone `K`, the star sets `coneStarSet C K (ω i)` for pairwise disjoint `ω i`
are pairwise disjoint away from `{0}`. -/
theorem pairwise_disjoint_coneStarSet_diff_zero {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {ω : ℕ → Set (Metric.sphere (0 : E) 1)}
    (hdisj : Pairwise (Disjoint on ω)) :
    Pairwise (Disjoint on fun i ↦ coneStarSet C K (ω i) \ {(0 : E)}) := by
  intro i j hij
  change Disjoint (coneStarSet C K (ω i) \ {(0 : E)}) (coneStarSet C K (ω j) \ {(0 : E)})
  rw [Set.disjoint_iff]
  rintro y ⟨⟨hy_star₁, hy0⟩, ⟨hy_star₂, _⟩⟩
  obtain ⟨x₁, hx₁, hy₁⟩ := mem_coneStarSet.mp hy_star₁
  obtain ⟨x₂, hx₂, hy₂⟩ := mem_coneStarSet.mp hy_star₂
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hy₁_eq⟩ := hy₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hy₂_eq⟩ := hy₂
  simp only [smul_zero, zero_add] at hy₁_eq hy₂_eq
  have hb₁_pos : 0 < b₁ := lt_of_le_of_ne hb₁ fun h0 ↦ hy0 (by simp [← hy₁_eq, ← h0])
  have hb₂_pos : 0 < b₂ := lt_of_le_of_ne hb₂ fun h0 ↦ hy0 (by simp [← hy₂_eq, ← h0])
  have hx₁_int : x₁ ∈ innerFrontier C K := hx₁.1.1.1
  have hx₂_int : x₂ ∈ innerFrontier C K := hx₂.1.1.1
  obtain ⟨v₁, hv₁_om, hv₁_eq⟩ :=
    (pseudoRadialMap_image_omegaCone_eq_innerFrontier hK).symm.subset hx₁_int
  obtain ⟨v₂, hv₂_om, hv₂_eq⟩ :=
    (pseudoRadialMap_image_omegaCone_eq_innerFrontier hK).symm.subset hx₂_int
  have hρ₁ : 0 < pseudoRadialFun K v₁.1 :=
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv₁_om)).1
  have hρ₂ : 0 < pseudoRadialFun K v₂.1 :=
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv₂_om)).1
  have hy_dir : (b₁ * pseudoRadialFun K v₁.1) • v₁.1 = (b₂ * pseudoRadialFun K v₂.1) • v₂.1 := by
    calc (b₁ * pseudoRadialFun K v₁.1) • v₁.1
        = b₁ • (pseudoRadialFun K v₁.1 • v₁.1) := mul_smul _ _ _
      _ = b₁ • x₁ := by rw [← pseudoRadialMap_def, hv₁_eq]
      _ = y := hy₁_eq
      _ = b₂ • x₂ := hy₂_eq.symm
      _ = b₂ • (pseudoRadialFun K v₂.1 • v₂.1) := by rw [← pseudoRadialMap_def, hv₂_eq]
      _ = (b₂ * pseudoRadialFun K v₂.1) • v₂.1 := (mul_smul _ _ _).symm
  have hnorm_eq : b₁ * pseudoRadialFun K v₁.1 = b₂ * pseudoRadialFun K v₂.1 := by
    have h := congrArg norm hy_dir
    simpa [norm_smul, Real.norm_of_nonneg (mul_pos hb₁_pos hρ₁).le,
      Real.norm_of_nonneg (mul_pos hb₂_pos hρ₂).le, norm_eq_of_mem_sphere v₁,
      norm_eq_of_mem_sphere v₂] using h
  have hv_eq : v₁ = v₂ := Subtype.ext <| smul_right_injective E (mul_pos hb₁_pos hρ₁).ne' <| by
    simpa [hnorm_eq] using hy_dir
  have hx_eq : x₁ = x₂ := by rw [← hv₁_eq, ← hv₂_eq, hv_eq]
  have hdisj_ij : Disjoint (nuPreimage C K (ω i)) (nuPreimage C K (ω j)) :=
    pairwise_disjoint_nuPreimage C K hdisj hij
  exact Set.disjoint_left.mp hdisj_ij hx₁ (hx_eq ▸ hx₂)

/-- If `nuPreimage C K ω ⊆ coneCap C v t` with `0 ≤ t`, then `coneStarSet C K ω ⊆ coneCap C v t`. -/
theorem coneStarSet_subset_coneCap_of_nuPreimage_subset {C : ProperCone ℝ E} {K : Set E}
    {ω : Set (Metric.sphere (0 : E) 1)} {v : E} {t : ℝ} (ht : 0 ≤ t)
    (hsub : nuPreimage C K ω ⊆ coneCap C v t) :
    coneStarSet C K ω ⊆ coneCap C v t := by
  rintro y hy
  obtain ⟨x, hx, hy_seg⟩ := mem_coneStarSet.mp hy
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy_seg
  simp only [smul_zero, zero_add]
  obtain ⟨hxC, hxv⟩ := hsub hx
  refine ⟨C.smul_mem hxC hb, ?_⟩
  rw [real_inner_smul_left]
  have hb1 : b ≤ 1 := by linarith
  calc b * ⟪x, v⟫ ≤ b * t := mul_le_mul_of_nonneg_left hxv hb
    _ ≤ 1 * t := mul_le_mul_of_nonneg_right hb1 ht
    _ = t := one_mul t

/-- Radial characterization of `coneStarSet C K ω`: for `y ≠ 0` and `ω ⊆ omegaDualCone C`,
`y ∈ coneStarSet C K ω` iff `unitVec hy0 ∈ omegaCone C`,
`‖y‖ ≤ pseudoRadialFun K (unitVec hy0).1`,
`pseudoRadialMap K (unitVec hy0) ∉ singularBoundary K`, and
`radialGaussMapPC K (unitVec hy0) ∈ ω`. -/
theorem mem_coneStarSet_iff_radial {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω : ω ⊆ omegaDualCone C) {y : E} (hy0 : y ≠ 0) :
    y ∈ coneStarSet C K ω ↔
      unitVec hy0 ∈ omegaCone C ∧
        ‖y‖ ≤ pseudoRadialFun K (unitVec hy0).1 ∧
        pseudoRadialMap K (unitVec hy0) ∉ singularBoundary K ∧
        radialGaussMapPC K (unitVec hy0) ∈ ω := by
  have : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  set v : Metric.sphere (0 : E) 1 := unitVec hy0
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  constructor
  · intro hmem
    obtain ⟨x, hx, hy_seg⟩ := mem_coneStarSet.mp hmem
    obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hy_seg
    simp only [smul_zero, zero_add] at hy_eq
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 ↦ hy0 (by simp [← hy_eq, ← h0])
    have hx_int : x ∈ innerFrontier C K := hx.1.1.1
    obtain ⟨w, hw_om, hw_eq⟩ :=
      (pseudoRadialMap_image_omegaCone_eq_innerFrontier hK).symm.subset hx_int
    have hρw : 0 < pseudoRadialFun K w.1 :=
      (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hw_om)).1
    have hy_w : y = (b * pseudoRadialFun K w.1) • w.1 := by
      rw [← hy_eq, ← hw_eq, pseudoRadialMap_def, mul_smul]
    have hnorm_y : ‖y‖ = b * pseudoRadialFun K w.1 := by
      rw [hy_w, norm_smul, Real.norm_of_nonneg (mul_pos hb_pos hρw).le, norm_eq_of_mem_sphere w,
        mul_one]
    have hv_eq_w : v = w := by
      apply Subtype.ext
      dsimp [v]
      rw [hnorm_y, hy_w, smul_smul, inv_mul_cancel₀ (mul_pos hb_pos hρw).ne', one_smul]
    have hv_om : v ∈ omegaCone C := hv_eq_w ▸ hw_om
    have hxv : pseudoRadialMap K v = x := by rw [hv_eq_w, hw_eq]
    have hb1 : b ≤ 1 := by linarith
    refine ⟨hv_om, ?_, hxv.symm ▸ hx.1.1.2, ?_⟩
    · rw [hnorm_y, hv_eq_w]
      exact mul_le_of_le_one_left hρw.le hb1
    · obtain ⟨u, huω, hnu⟩ := hx.2
      have hα_eq : radialGaussMapPC K v = u := by
        rw [radialGaussMapPC_def, hxv]
        exact (eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hx.1.1.1.1, hx.1.1.2⟩ hnu).symm
      rwa [hα_eq]
  · rintro ⟨hv_om, hle, hnot_sing, hα_mem⟩
    have hv_dom := interior_cone_subset_radialConeDomain hK hv_om
    have hρ_pos : 0 < pseudoRadialFun K v.1 :=
      (exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom).1
    set x : E := pseudoRadialMap K v
    have hx_nu : x ∈ nuPreimage C K ω := by
      refine ⟨⟨⟨pseudoRadialMap_mem_innerFrontier hK hv_om, hnot_sing⟩, ?_⟩,
        radialGaussMapPC K v, hα_mem, isPseudoOuterNormal_radialGaussMapPC hK hv_om⟩
      refine ⟨radialGaussMapPC K v, hω hα_mem, ?_⟩
      exact isPseudoOuterNormal_radialGaussMapPC hK hv_om
    refine mem_coneStarSet.mpr ⟨x, hx_nu, 1 - ‖y‖ / pseudoRadialFun K v.1,
      ‖y‖ / pseudoRadialFun K v.1,
      sub_nonneg.mpr ((div_le_one hρ_pos).mpr hle), div_nonneg hnorm_pos.le hρ_pos.le,
      sub_add_cancel _ _, ?_⟩
    simp only [smul_zero, zero_add]
    dsimp [x]; rw [pseudoRadialMap_def, smul_smul, div_mul_cancel₀ _ hρ_pos.ne',
      norm_smul_unitVec hy0]

end Measures

end Papers.arxiv_2407_05095
