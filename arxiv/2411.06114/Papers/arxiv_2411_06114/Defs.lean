module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperplane Distance Depth: Core Definitions and Related Work

Core definitions for the Lean 4 formalization of *Hyperplane Distance Depth*
(Amirhossein Mashghdoust and Stephane Durocher, `arXiv:2411.06114`).

## Main definitions

- `Point d`: Euclidean space `ℝ^d` (`EuclideanSpace ℝ (Fin d)`).
- `InGeneralPosition P`: no `d + 1` points of `P` lie in a common hyperplane (every subset of
  cardinality at most `d + 1` is affinely independent).
- `hyperplanesOf P`: the finite set `H_P` of `(d - 1)`-dimensional affine hyperplanes determined
  by affinely independent `d`-element subsets of `P` (`main.tex:117-123`).
- `hdd P q`: the Hyperplane Distance Depth `D_P(q) = ∑ h ∈ H_P, dist(q, h)`
  (`main.tex:117-123`, `\label{hddDefinition}`).
- `IsHddMedian P q`: `q` minimizes `hdd P` over `ℝ^d`.
- `IsUnivariateMedian P q`: usual univariate median predicate in `ℝ^1` (`main.tex:130-132`).
- `IsKStable` and `IsKStableProse`: `k`-stability of a depth measure (`main.tex:245-253`).
- `Similarity`: similarity transformations of `ℝ^d` (`main.tex:280-288`).
- `HyperplaneRep d`: unit-normal representation `(u, c)` of a hyperplane `{x | ⟪u, x⟫ = c}`.
- Related-work depth measures (`main.tex:62-106`): `tukeyDepth`, `mahalanobisDepth`,
  `convexHullPeelingDepth`, `ojaDepth`, `simplicialDepth`, `l1Depth`, `l2Depth`,
  `fermatWeberDepth`.
-/

public section

namespace Papers.arxiv_2411_06114

/-- Canonical `d`-dimensional Euclidean space `ℝ^d`. -/
public abbrev Point (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- A finite point set `P ⊂ ℝ^d` is in general position if every subset of cardinality at most
`d + 1` is affinely independent (equivalently, every `d`-subset uniquely determines a
`(d - 1)`-dimensional hyperplane and no `d + 1` points lie on a common hyperplane). -/
public def InGeneralPosition {d : ℕ} (P : Finset (Point d)) : Prop :=
  ∀ S : Finset (Point d), S ⊆ P → S.card ≤ d + 1 →
    AffineIndependent ℝ (Subtype.val : S → Point d)

/-- The finite set `H_P` of `(d - 1)`-dimensional affine hyperplanes determined by affinely
independent `d`-element subsets of `P` (`main.tex:117-123`, `\label{hddDefinition}`). -/
public noncomputable def hyperplanesOf {d : ℕ} (P : Finset (Point d)) :
    Finset (AffineSubspace ℝ (Point d)) := by
  classical
  exact ((P.powersetCard d).filter fun S : Finset (Point d) =>
    AffineIndependent ℝ (Subtype.val : S → Point d)).image
    fun S : Finset (Point d) => affineSpan ℝ (S : Set (Point d))

/-- Hyperplane Distance Depth (HDD) of a query point `q ∈ ℝ^d` relative to a finite set `P ⊂ ℝ^d`
(`main.tex:117-123`, `\label{Hyperplane distance depth}`, `\label{hddDefinition}`):
`D_P(q) = ∑ h ∈ H_P, dist(q, h)`. -/
public noncomputable def hdd {d : ℕ} (P : Finset (Point d)) (q : Point d) : ℝ :=
  ∑ h ∈ hyperplanesOf P, Metric.infDist q (h : Set (Point d))

/-- A point `q ∈ ℝ^d` is an HDD median relative to `P` if it minimizes `hdd P` over all of `ℝ^d`
(`main.tex:130-135`, `145-199`). -/
public def IsHddMedian {d : ℕ} (P : Finset (Point d)) (q : Point d) : Prop :=
  ∀ x : Point d, hdd P q ≤ hdd P x

/-- Standard univariate median predicate in `ℝ^1` (`main.tex:45`, `130-135`): at most half of the
points of `P` lie strictly below `q`, and at most half lie strictly above `q`. -/
public def IsUnivariateMedian (P : Finset (Point 1)) (q : Point 1) : Prop :=
  2 * (P.filter fun p => p 0 < q 0).card ≤ P.card ∧
    2 * (P.filter fun p => q 0 < p 0).card ≤ P.card

/-- The diameter `a = max_{p, q ∈ P} dist(p, q)` of a finite point set `P ⊂ ℝ^d`
(`main.tex:342-344`). Returns `0` when `P` is empty. -/
public noncomputable def pointSetDiam {d : ℕ} (P : Finset (Point d)) : ℝ :=
  if h : (P ×ˢ P).Nonempty then
    ((P ×ˢ P).image fun pq : Point d × Point d => dist pq.1 pq.2).max' (h.image _)
  else 0

/-- A depth measure `D` on `ℝ^d` is `k`-stable as written in the displayed inequality of
Definition 10 (`k`-stability, Equation (11)) (citing Durocher and Kirkpatrick 2009): for all `q`,
`P`, `ε > 0`, and `ε`-perturbations `f`, `k * |D q P - D (f q) (P.image f)| ≤ ε`. -/
public def IsKStable {d : ℕ} (D : Finset (Point d) → Point d → ℝ) (k : ℝ) : Prop :=
  ∀ (q : Point d) (P : Finset (Point d)) (ε : ℝ), 0 < ε →
    ∀ f : Point d → Point d, (∀ p : Point d, dist p (f p) ≤ ε) →
      k * |D P q - D (by classical exact P.image f) (f q)| ≤ ε

/-- The prose formulation of `k`-stability at `main.tex:253`: for any `ε`-perturbation `f` of `P`
and `q`, the depth changes by at most `k * ε`. -/
public def IsKStableProse {d : ℕ} (D : Finset (Point d) → Point d → ℝ) (k : ℝ) : Prop :=
  ∀ (q : Point d) (P : Finset (Point d)) (ε : ℝ), 0 < ε →
    ∀ f : Point d → Point d, (∀ p : Point d, dist p (f p) ≤ ε) →
      |D P q - D (by classical exact P.image f) (f q)| ≤ k * ε

/-- A similarity transformation of `ℝ^d` with positive scale factor `c > 0`: a bijective map
scaling all Euclidean distances by `c` (`main.tex:278-288`, `\label{similarity}`). -/
@[ext] public structure Similarity (d : ℕ) where
  /-- Underlying affine equivalence on `ℝ^d`. -/
  toAffineEquiv : Point d ≃ᵃ[ℝ] Point d
  /-- Positive uniform scaling factor. -/
  scale : ℝ
  /-- Positivity of the scaling factor. -/
  scale_pos : 0 < scale
  /-- Distances scale uniformly by `scale`. -/
  dist_map : ∀ x y : Point d, dist (toAffineEquiv x) (toAffineEquiv y) = scale * dist x y

/-- A unit-normal representation of an affine hyperplane `{x ∈ ℝ^d | ⟪u, x⟫ = c}`
(`main.tex:149-152`). -/
@[ext] public structure HyperplaneRep (d : ℕ) where
  /-- Unit normal vector `u` (`‖u‖ = 1`). -/
  normal : Point d
  /-- Unit-norm condition `‖u‖ = 1`. -/
  norm_eq_one : ‖normal‖ = 1
  /-- Offset `c` such that the hyperplane is `{x | ⟪normal, x⟫ = c}`. -/
  offset : ℝ

/-- The signed distance `⟪h.normal, q⟫ - h.offset` to a hyperplane representation `h`. -/
public noncomputable def HyperplaneRep.signedDist {d : ℕ} (h : HyperplaneRep d)
    (q : Point d) : ℝ :=
  inner ℝ h.normal q - h.offset

/-- The affine subspace `{x | ⟪h.normal, x⟫ = h.offset}` associated to `h : HyperplaneRep d`. -/
public def HyperplaneRep.toAffineSubspace {d : ℕ} (h : HyperplaneRep d) :
    AffineSubspace ℝ (Point d) where
  carrier := {x : Point d | inner ℝ h.normal x = h.offset}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
    rw [inner_add_right, inner_smul_right, inner_sub_right, hp₁, hp₂, hp₃]
    ring

/-! ### Basic Hyperplane Geometry and HDD API -/

/-- Characterization of `InGeneralPosition P`. -/
public theorem inGeneralPosition_iff {d : ℕ} {P : Finset (Point d)} :
    InGeneralPosition P ↔
      ∀ S : Finset (Point d), S ⊆ P → S.card ≤ d + 1 →
        AffineIndependent ℝ (Subtype.val : S → Point d) := by
  rfl

/-- Characterization of membership in `hyperplanesOf P`. -/
public theorem mem_hyperplanesOf_iff {d : ℕ} {P : Finset (Point d)}
    {H : AffineSubspace ℝ (Point d)} :
    H ∈ hyperplanesOf P ↔
      ∃ S : Finset (Point d), S ⊆ P ∧ S.card = d ∧
        AffineIndependent ℝ (Subtype.val : S → Point d) ∧
        affineSpan ℝ (S : Set (Point d)) = H := by
  classical
  simp only [hyperplanesOf, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨S, ⟨⟨hSsub, hScard⟩, hSind⟩, rfl⟩
    exact ⟨S, hSsub, hScard, hSind, rfl⟩
  · rintro ⟨S, hSsub, hScard, hSind, rfl⟩
    exact ⟨S, ⟨⟨hSsub, hScard⟩, hSind⟩, rfl⟩

/-- Expansion of `hdd P q` as a sum over `hyperplanesOf P`. -/
public theorem hdd_eq_sum {d : ℕ} (P : Finset (Point d)) (q : Point d) :
    hdd P q = ∑ h ∈ hyperplanesOf P, Metric.infDist q (h : Set (Point d)) := by
  rfl

/-- Characterization of `IsHddMedian P q`. -/
public theorem isHddMedian_iff {d : ℕ} {P : Finset (Point d)} {q : Point d} :
    IsHddMedian P q ↔ ∀ x : Point d, hdd P q ≤ hdd P x := by
  rfl

/-- Characterization of `IsUnivariateMedian P q`. -/
public theorem isUnivariateMedian_iff {P : Finset (Point 1)} {q : Point 1} :
    IsUnivariateMedian P q ↔
      2 * (P.filter fun p => p 0 < q 0).card ≤ P.card ∧
        2 * (P.filter fun p => q 0 < p 0).card ≤ P.card := by
  rfl

/-- Characterization of `IsKStable D k`. -/
public theorem isKStable_iff {d : ℕ} {D : Finset (Point d) → Point d → ℝ} {k : ℝ} :
    IsKStable D k ↔
      ∀ (q : Point d) (P : Finset (Point d)) (ε : ℝ), 0 < ε →
        ∀ f : Point d → Point d, (∀ p : Point d, dist p (f p) ≤ ε) →
          k * |D P q - D (by classical exact P.image f) (f q)| ≤ ε := by
  rfl

/-- Characterization of `IsKStableProse D k`. -/
public theorem isKStableProse_iff {d : ℕ} {D : Finset (Point d) → Point d → ℝ} {k : ℝ} :
    IsKStableProse D k ↔
      ∀ (q : Point d) (P : Finset (Point d)) (ε : ℝ), 0 < ε →
        ∀ f : Point d → Point d, (∀ p : Point d, dist p (f p) ≤ ε) →
          |D P q - D (by classical exact P.image f) (f q)| ≤ k * ε := by
  rfl

/-- Explicit inner-product formula for `HyperplaneRep.signedDist`. -/
public theorem HyperplaneRep.signedDist_eq {d : ℕ} (h : HyperplaneRep d) (q : Point d) :
    h.signedDist q = inner ℝ h.normal q - h.offset := by
  rfl

/-- Membership in `h.toAffineSubspace` is `⟪h.normal, x⟫ = h.offset`. -/
public theorem HyperplaneRep.mem_toAffineSubspace_iff {d : ℕ} (h : HyperplaneRep d)
    (x : Point d) : x ∈ h.toAffineSubspace ↔ inner ℝ h.normal x = h.offset := by
  rfl

/-- `h.signedDist x = 0` iff `x ∈ h.toAffineSubspace`. -/
public theorem HyperplaneRep.signedDist_eq_zero_iff {d : ℕ} (h : HyperplaneRep d) (x : Point d) :
    h.signedDist x = 0 ↔ x ∈ h.toAffineSubspace := by
  rw [HyperplaneRep.signedDist_eq, HyperplaneRep.mem_toAffineSubspace_iff, sub_eq_zero]

/-- `h.offset • h.normal` lies on `h.toAffineSubspace`. -/
public theorem HyperplaneRep.offset_smul_normal_mem {d : ℕ} (h : HyperplaneRep d) :
    h.offset • h.normal ∈ h.toAffineSubspace := by
  rw [HyperplaneRep.mem_toAffineSubspace_iff, inner_smul_right, real_inner_self_eq_norm_sq,
    h.norm_eq_one]
  ring

/-- `h.toAffineSubspace` is always nonempty. -/
public theorem HyperplaneRep.toAffineSubspace_nonempty {d : ℕ} (h : HyperplaneRep d) :
    (h.toAffineSubspace : Set (Point d)).Nonempty :=
  ⟨h.offset • h.normal, h.offset_smul_normal_mem⟩

/-- Direction membership characterization for `HyperplaneRep.toAffineSubspace`. -/
public theorem HyperplaneRep.mem_direction_iff {d : ℕ} (h : HyperplaneRep d) (v : Point d) :
    v ∈ h.toAffineSubspace.direction ↔ inner ℝ h.normal v = 0 := by
  have hp₀ := h.offset_smul_normal_mem
  have hmem : v ∈ h.toAffineSubspace.direction ↔
      v + h.offset • h.normal ∈ h.toAffineSubspace :=
    (AffineSubspace.vadd_mem_iff_mem_direction v hp₀).symm
  rw [hmem, HyperplaneRep.mem_toAffineSubspace_iff, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, h.norm_eq_one]
  constructor <;> intro hv <;> linarith

/-- The direction of `h.toAffineSubspace` has dimension `d - 1` when `1 ≤ d`. -/
public theorem HyperplaneRep.finrank_direction {d : ℕ} (h : HyperplaneRep d) :
    Module.finrank ℝ h.toAffineSubspace.direction = d - 1 := by
  have hdir : h.toAffineSubspace.direction = (ℝ ∙ h.normal)ᗮ := by
    ext v
    rw [h.mem_direction_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [hdir]
  have hne0 : h.normal ≠ 0 := by
    intro h0; have := h.norm_eq_one; rw [h0, norm_zero] at this; norm_num at this
  have hsum := (ℝ ∙ h.normal).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne0, finrank_euclideanSpace, Fintype.card_fin] at hsum
  omega

/-- The orthogonal foot of `q` on `h.toAffineSubspace` is `q - h.signedDist q • h.normal`. -/
public theorem HyperplaneRep.foot_mem {d : ℕ} (h : HyperplaneRep d) (q : Point d) :
    q - h.signedDist q • h.normal ∈ h.toAffineSubspace := by
  rw [HyperplaneRep.mem_toAffineSubspace_iff, HyperplaneRep.signedDist, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, h.norm_eq_one]
  ring

/-- Exact distance formula `dist(q, h) = |⟪u, q⟫ - c|` for any hyperplane with unit normal `u`
and offset `c` (`main.tex:149-151`). -/
public theorem HyperplaneRep.infDist_eq_abs_signedDist {d : ℕ} (h : HyperplaneRep d)
    (q : Point d) :
    Metric.infDist q (h.toAffineSubspace : Set (Point d)) = |h.signedDist q| := by
  apply le_antisymm
  · have hfoot : q - h.signedDist q • h.normal ∈ (h.toAffineSubspace : Set (Point d)) :=
      h.foot_mem q
    calc
      Metric.infDist q (h.toAffineSubspace : Set (Point d)) ≤
          dist q (q - h.signedDist q • h.normal) := Metric.infDist_le_dist_of_mem hfoot
      _ = ‖h.signedDist q • h.normal‖ := by rw [dist_eq_norm, sub_sub_cancel]
      _ = |h.signedDist q| := by rw [norm_smul, Real.norm_eq_abs, h.norm_eq_one, mul_one]
  · have hne : (h.toAffineSubspace : Set (Point d)).Nonempty :=
      ⟨h.offset • h.normal, h.offset_smul_normal_mem⟩
    rw [Metric.le_infDist hne]
    intro y hy
    have hy' : inner ℝ h.normal y = h.offset := hy
    have hcs : |inner ℝ h.normal (q - y)| ≤ ‖h.normal‖ * ‖q - y‖ :=
      abs_real_inner_le_norm h.normal (q - y)
    rw [inner_sub_right, hy', h.norm_eq_one, one_mul, ← dist_eq_norm] at hcs
    exact hcs

/-- Every nonempty affine subspace of `ℝ^d` (`1 ≤ d`) of direction dimension `d - 1` admits a
unit-normal representation `HyperplaneRep d`. -/
public theorem exists_hyperplaneRep_of_finrank {d : ℕ} (hd : 1 ≤ d)
    (H : AffineSubspace ℝ (Point d)) (hne : (H : Set (Point d)).Nonempty)
    (hdim : Module.finrank ℝ H.direction = d - 1) :
    ∃ rep : HyperplaneRep d, rep.toAffineSubspace = H := by
  have hsum : Module.finrank ℝ H.direction + Module.finrank ℝ H.directionᗮ = d := by
    simpa [finrank_euclideanSpace] using H.direction.finrank_add_finrank_orthogonal
  have horth_dim : Module.finrank ℝ H.directionᗮ = 1 := by omega
  have horth_ne : H.directionᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth_dim
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  let u : Point d := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hwnorm
  have hu_mem : u ∈ H.directionᗮ := Submodule.smul_mem _ _ hw_mem
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hspan_eq : ℝ ∙ u = H.directionᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
    · rw [finrank_span_singleton hu_ne, horth_dim]
  obtain ⟨p₀, hp₀⟩ := hne
  refine ⟨⟨u, hu_norm, inner ℝ u p₀⟩, ?_⟩
  ext x
  change inner ℝ u x = inner ℝ u p₀ ↔ x ∈ H
  have hmem_dir : x - p₀ ∈ H.direction ↔ x ∈ H := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ x
  rw [← hmem_dir]
  have hdir_eq : H.direction = (ℝ ∙ u)ᗮ := by
    rw [hspan_eq, Submodule.orthogonal_orthogonal]
  rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, sub_eq_zero]

/-- Every member of `hyperplanesOf P` (`1 ≤ d`) is nonempty and has direction dimension `d - 1`. -/
public theorem mem_hyperplanesOf_nonempty_and_finrank {d : ℕ} (hd : 1 ≤ d)
    {P : Finset (Point d)} {H : AffineSubspace ℝ (Point d)} (hH : H ∈ hyperplanesOf P) :
    (H : Set (Point d)).Nonempty ∧ Module.finrank ℝ H.direction = d - 1 := by
  classical
  rw [hyperplanesOf, Finset.mem_image] at hH
  obtain ⟨S, hS, rfl⟩ := hH
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  obtain ⟨⟨_, hScard⟩, hind⟩ := hS
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  constructor
  · obtain ⟨p, hp⟩ := hSne
    exact ⟨p, subset_affineSpan ℝ (S : Set (Point d)) hp⟩
  · rw [direction_affineSpan]
    have hcard_sub : Fintype.card S = (d - 1) + 1 := by
      simp only [Fintype.card_coe]
      omega
    have hrange : Set.range (Subtype.val : S → Point d) = (S : Set (Point d)) := Subtype.range_coe
    rw [← hrange]
    exact hind.finrank_vectorSpan hcard_sub

/-- Every hyperplane in `hyperplanesOf P` (`1 ≤ d`) admits a `HyperplaneRep d`. -/
public theorem exists_hyperplaneRep_of_mem_hyperplanesOf {d : ℕ} (hd : 1 ≤ d)
    {P : Finset (Point d)} {H : AffineSubspace ℝ (Point d)} (hH : H ∈ hyperplanesOf P) :
    ∃ rep : HyperplaneRep d, rep.toAffineSubspace = H := by
  obtain ⟨hne, hdim⟩ := mem_hyperplanesOf_nonempty_and_finrank hd hH
  exact exists_hyperplaneRep_of_finrank hd H hne hdim

/-- HDD is always nonnegative (`D_P(q) ≥ 0`). -/
public theorem hdd_nonneg {d : ℕ} (P : Finset (Point d)) (q : Point d) : 0 ≤ hdd P q :=
  Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg

/-- Under general position, distinct `d`-element subsets of `P` determine distinct hyperplanes. -/
public theorem affineSpan_injOn_powersetCard_of_generalPosition {d : ℕ} {P : Finset (Point d)}
    (hgp : InGeneralPosition P) :
    Set.InjOn (fun S : Finset (Point d) => affineSpan ℝ (S : Set (Point d)))
      (P.powersetCard d : Set (Finset (Point d))) := by
  classical
  intro S₁ hS₁ S₂ hS₂ hEq
  dsimp only at hEq
  simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
  by_contra hne
  have hnot : ¬ S₁ ⊆ S₂ := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨p, hp₁, hp₂⟩ := Finset.not_subset.mp hnot
  have hsub : insert p S₂ ⊆ P := Finset.insert_subset (hS₁.1 hp₁) hS₂.1
  have hcard : (insert p S₂).card ≤ d + 1 := by
    rw [Finset.card_insert_of_notMem hp₂]
    omega
  have hind := hgp (insert p S₂) hsub hcard
  have hindOn : AffineIndepOn ℝ id (insert p (S₂ : Set (Point d))) := by
    rw [← Finset.coe_insert]
    exact hind
  have hmem : p ∉ (S₂ : Set (Point d)) := hp₂
  have hp_notMem_span : p ∉ affineSpan ℝ (S₂ : Set (Point d)) := by
    have h := (affineIndepOn_insert (k := ℝ) (p := id) hmem).mp hindOn
    rw [Set.image_id] at h
    exact h.2
  have hp_mem_span : p ∈ affineSpan ℝ (S₂ : Set (Point d)) := by
    rw [← hEq]
    exact subset_affineSpan ℝ (S₁ : Set (Point d)) hp₁
  exact hp_notMem_span hp_mem_span

/-- Under general position, `|H_P| = C(|P|, d)` (`main.tex:122`). -/
public theorem hyperplanesOf_card_of_generalPosition {d : ℕ} {P : Finset (Point d)}
    (hgp : InGeneralPosition P) :
    (hyperplanesOf P).card = P.card.choose d := by
  classical
  have hfilt :
      (P.powersetCard d).filter (fun S : Finset (Point d) =>
        AffineIndependent ℝ (Subtype.val : S → Point d)) = P.powersetCard d := by
    rw [Finset.filter_eq_self]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    exact hgp S hS.1 (by omega)
  rw [hyperplanesOf, hfilt, Finset.card_image_of_injOn
    (affineSpan_injOn_powersetCard_of_generalPosition hgp), Finset.card_powersetCard]

/-- Under general position, `hdd P q` equals the sum of distances over all `d`-element subsets of
`P`. -/
public theorem hdd_eq_sum_powersetCard_of_generalPosition {d : ℕ} {P : Finset (Point d)}
    (hgp : InGeneralPosition P) (q : Point d) :
    hdd P q = ∑ S ∈ P.powersetCard d,
      Metric.infDist q (affineSpan ℝ (S : Set (Point d)) : Set (Point d)) := by
  classical
  have hfilt :
      (P.powersetCard d).filter (fun S : Finset (Point d) =>
        AffineIndependent ℝ (Subtype.val : S → Point d)) = P.powersetCard d := by
    rw [Finset.filter_eq_self]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    exact hgp S hS.1 (by omega)
  rw [hdd, hyperplanesOf, hfilt,
    Finset.sum_image (fun S₁ hS₁ S₂ hS₂ hEq =>
      affineSpan_injOn_powersetCard_of_generalPosition hgp hS₁ hS₂ hEq)]

/-- Basic upper bound: for every `p, q ∈ P`, `dist p q ≤ pointSetDiam P`. -/
public theorem dist_le_pointSetDiam {d : ℕ} {P : Finset (Point d)} {p q : Point d}
    (hp : p ∈ P) (hq : q ∈ P) : dist p q ≤ pointSetDiam P := by
  have hne : (P ×ˢ P).Nonempty := ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩⟩
  simp only [pointSetDiam, hne, ↓reduceDIte]
  exact Finset.le_max' ((P ×ˢ P).image fun pq : Point d × Point d => dist pq.1 pq.2) (dist p q)
    (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

/-- `pointSetDiam P` is nonnegative. -/
public theorem pointSetDiam_nonneg {d : ℕ} (P : Finset (Point d)) : 0 ≤ pointSetDiam P := by
  by_cases hne : (P ×ˢ P).Nonempty
  · simp only [pointSetDiam, hne, ↓reduceDIte]
    obtain ⟨⟨p, q⟩, hpq⟩ := hne
    have h := Finset.le_max' ((P ×ˢ P).image fun xy : Point d × Point d => dist xy.1 xy.2)
      (dist p q) (Finset.mem_image.mpr ⟨(p, q), hpq, rfl⟩)
    exact le_trans dist_nonneg h
  · simp only [pointSetDiam, hne, ↓reduceDIte, le_refl]

/-- Characterization of upper bounds on `pointSetDiam P`. -/
public theorem pointSetDiam_le_iff {d : ℕ} {P : Finset (Point d)} {M : ℝ} :
    pointSetDiam P ≤ M ↔ 0 ≤ M ∧ ∀ p ∈ P, ∀ q ∈ P, dist p q ≤ M := by
  constructor
  · intro hle
    exact ⟨le_trans (pointSetDiam_nonneg P) hle,
      fun p hp q hq => le_trans (dist_le_pointSetDiam hp hq) hle⟩
  · rintro ⟨hM0, hpair⟩
    by_cases hne : (P ×ˢ P).Nonempty
    · simp only [pointSetDiam, hne, ↓reduceDIte]
      rw [Finset.max'_le_iff]
      intro d hd
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hd
      rw [Finset.mem_product] at hpq
      exact hpair p hpq.1 q hpq.2
    · simp only [pointSetDiam, hne, ↓reduceDIte]
      exact hM0

/-! ### Related Work Depth Measures (`main.tex:57-108`) -/

/-- Tukey (half-space) depth (`main.tex:62-64`, citing Tukey 1975): the minimum number of points
of `P` in any closed half-space `{x | ⟪u, x⟫ ≤ c}` (`u ≠ 0`) containing `q`. -/
public noncomputable def tukeyDepth {d : ℕ} (P : Finset (Point d)) (q : Point d) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ (u : Point d) (c : ℝ), u ≠ 0 ∧ inner ℝ u q ≤ c ∧
    (P.filter fun p => inner ℝ u p ≤ c).card = k}

/-- Sample mean vector `q̄ = (1 / |P|) ∑_{p ∈ P} p` used in Mahalanobis depth (`main.tex:70-72`). -/
public noncomputable def sampleMean {d : ℕ} (P : Finset (Point d)) : Point d :=
  ((P.card : ℝ)⁻¹) • ∑ p ∈ P, p

/-- Sample dispersion (covariance) matrix `P_d = (1 / |P|) ∑_{p ∈ P} (p - q̄)(p - q̄)^T`
(`main.tex:70-72`). -/
public noncomputable def sampleDispersionMatrix {d : ℕ} (P : Finset (Point d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    ((P.card : ℝ)⁻¹) * ∑ p ∈ P, (p i - sampleMean P i) * (p j - sampleMean P j)

/-- Mahalanobis depth (`main.tex:70-72`, citing Mahalanobis 2018):
`[1 + (q - q̄)^T P_d⁻¹ (q - q̄)]⁻¹`. -/
public noncomputable def mahalanobisDepth {d : ℕ} (P : Finset (Point d)) (q : Point d) : ℝ :=
  let v : Fin d → ℝ := fun i => q i - sampleMean P i
  (1 + dotProduct v ((sampleDispersionMatrix P)⁻¹.mulVec v))⁻¹

/-- One convex-hull peeling step: remove all points of `P` lying on the topological boundary
(frontier) of `convexHull ℝ P` (`main.tex:75-78`). -/
public noncomputable def peelOnce {d : ℕ} (P : Finset (Point d)) : Finset (Point d) := by
  classical
  exact P.filter fun p => p ∉ frontier (convexHull ℝ (P : Set (Point d)))

/-- Iterated convex-hull peeling: remove `k` convex layers from `P` (`main.tex:75-78`). -/
public noncomputable def peelIter {d : ℕ} : ℕ → Finset (Point d) → Finset (Point d)
  | 0, P => P
  | k + 1, P => peelIter k (peelOnce P)

/-- Convex hull peeling depth (`main.tex:75-78`, citing Barnett 1976): the number of convex layers
`k ≤ |P|` for which `q` still belongs to the convex hull after peeling `k` boundary layers. -/
public noncomputable def convexHullPeelingDepth {d : ℕ} (P : Finset (Point d))
    (q : Point d) : ℕ := by
  classical
  exact ((Finset.range (P.card + 1)).filter fun k =>
    q ∈ convexHull ℝ (peelIter k P : Set (Point d))).card

/-- Oja depth (`main.tex:81-84`, citing Oja 1983): the sum of the `d`-dimensional Lebesgue volumes
of all closed simplices with one vertex at `q` and `d` vertices in `P`. -/
public noncomputable def ojaDepth {d : ℕ} (P : Finset (Point d)) (q : Point d) : ℝ :=
  ∑ S ∈ P.powersetCard d,
    MeasureTheory.volume.real (convexHull ℝ (insert q (S : Set (Point d))))

/-- Simplicial depth (`main.tex:86-89`, citing Liu 1990): the number of closed simplices spanned by
`d + 1` vertices in `P` that contain `q`. -/
public noncomputable def simplicialDepth {d : ℕ} (P : Finset (Point d)) (q : Point d) : ℕ := by
  classical
  exact ((P.powersetCard (d + 1)).filter fun S : Finset (Point d) =>
    q ∈ convexHull ℝ (S : Set (Point d))).card

/-- `L_1` depth (`main.tex:91-93`, citing Vardi and Zhang 2000): `∑_{p ∈ P} ‖p - q‖_1`. -/
public def l1Depth {d : ℕ} (P : Finset (Point d)) (q : Point d) : ℝ :=
  ∑ p ∈ P, ∑ i : Fin d, |p i - q i|

/-- `L_2` depth (`main.tex:98-100`, citing Zuo and Serfling 2000): `∑_{p ∈ P} ‖p - q‖_2^2`. -/
public noncomputable def l2Depth {d : ℕ} (P : Finset (Point d)) (q : Point d) : ℝ :=
  ∑ p ∈ P, dist p q ^ 2

/-- Fermat–Weber (geometric) depth (`main.tex:104-106`, citing Durier and Michelot 1985):
`∑_{p ∈ P} ‖p - q‖_2`. -/
public noncomputable def fermatWeberDepth {d : ℕ} (P : Finset (Point d)) (q : Point d) : ℝ :=
  ∑ p ∈ P, dist p q

end Papers.arxiv_2411_06114
