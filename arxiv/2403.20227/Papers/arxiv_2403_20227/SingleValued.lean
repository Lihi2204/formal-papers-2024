module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Vu Vinh Huy Khoa, Juan
   Enrique Martínez-Legaz, Boris S. Mordukhovich, "Relationships between Global and Local
   Monotonicity of Operators", arXiv:2403.20227, https://arxiv.org/abs/2403.20227. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_20227/README.md.
-/

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Papers.arxiv_2403_20227.MonotoneDefs

import PaperLib.Topology.Path.ArcConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Relationships between Global and Local Monotonicity of Single-Valued Operators

Formalization under standard Lean axioms of the single-valued local-to-global monotonicity theory
from `arXiv:2403.20227v1`:

1. **Segment continuity (`IsSegmentContinuous`)**: continuity of a partial operator $T : D \to Y$
   relative to every line segment contained in $D$, bridges from global and domain continuity,
   parametric continuity along $t \in [0, 1] \mapsto (1 - t) x + t y$ on convex domains, and
   the quotient-map equivalence on Hausdorff topological vector spaces.
2. **Equivalence of local and global monotonicity — two independent proofs**:
   - *First proof (open equivalence classes on segments)*: on a locally convex real topological
     vector space $X$, pulling back local monotonicity along segments into open equivalence classes
     of $[0, 1]$ establishes
     `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp`.
   - *Second proof (compact parameter attainment)*: on an arbitrary real topological vector space
     $X$ (without requiring local convexity), minimizing
     $\Lambda = \{t \in [0, 1] \mid \langle T((1 - t) x + t y) - T(y), x - y \rangle \ge 0\}$
     establishes `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp_tvs`.
   - *Total-map, at-most-single-valued, and Hilbert primal corollaries*: specializations to
     `MonotoneOperator.ofFun`, `MonotoneOperator.IsAtMostSingleValued`, and self-dual Hilbert-space
     operators `partialOp D T : H → Set H` via the Fréchet–Riesz isomorphism.
3. **Graph path-connectedness and planar discontinuity witness**: continuity on a path-connected
   domain implies path-connectedness (and Hausdorff arc-connectedness) of the operator graph, while
   the positively homogeneous planar map `rayPlanarDiscontinuousFun` has a path-connected graph
   despite being discontinuous at $(1, 0)$.
4. **Sharpness of domain convexity and segment continuity**: univariate counterexamples
   `nonConvexDomExampleOp` (non-convex punctured real line) and `discontinuousStepFun`
   (discontinuous step map on $\mathbb{R}$) demonstrating that neither hypothesis can be dropped,
   paired with a nonlinear infinite-dimensional witness `lpBallCubicDualOp` on the open unit ball
   of $\ell^2(\mathbb{N})$.

## Main declarations

- **Segment continuity**: `IsSegmentContinuous`, `isSegmentContinuous_def`,
  `isSegmentContinuous_iff`, `isSegmentContinuous_of_continuous`,
  `isSegmentContinuous_restrict_of_continuousOn`, `IsSegmentContinuous.continuous_icc`,
  `isSegmentContinuous_iff_continuous_icc`.
- **Single-valued local-to-global monotonicity**:
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp`,
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp_tvs`,
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_ofFun`,
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_of_isAtMostSingleValued`,
  `isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_partialOp`,
  `isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_ofFun`.
- **Graph path-connectedness & planar counterexample**:
  `isPathConnected_graph_partialOp_of_continuous`,
  `exists_injective_path_graph_partialOp_of_continuous`, `rayPlanarDiscontinuousFun`,
  `isPathConnected_graph_rayPlanarDiscontinuousFun`, `not_continuous_rayPlanarDiscontinuousFun`.
- **Hypothesis-sharpness & infinite-dimensional witnesses**:
  `nonConvexDomExampleOp`, `not_convex_effectiveDomain_nonConvexDomExampleOp`,
  `continuous_nonConvexDomExampleFun`, `isHilbertLocallyMonotoneAt_nonConvexDomExampleOp`,
  `not_isSetMonotone_nonConvexDomExampleOp`, `discontinuousStepFun`,
  `convex_effectiveDomain_discontinuousStepFun`, `not_isSegmentContinuous_discontinuousStepFun`,
  `isHilbertLocallyMonotoneAt_discontinuousStepFun`, `not_isSetMonotone_discontinuousStepFun`,
  `lpBallCubicDualOp`, `exists_infiniteDimensional_singleValued_locallyMonotone_witness`.

## Source correspondence

Anchored to `draft-monotone.tex` (Section 3, lines 159–257):
- Section 3, Theorem 3.1 statement (lines 163–166): `IsSegmentContinuous`,
  `isSegmentContinuous_def`, `isSegmentContinuous_iff`, `isSegmentContinuous_of_continuous`,
  `isSegmentContinuous_restrict_of_continuousOn`, `IsSegmentContinuous.continuous_icc`,
  `isSegmentContinuous_iff_continuous_icc`.
- Theorem 3.1, First Proof (lines 168–190):
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp`.
- Theorem 3.1, Alternate Proof (lines 192–232):
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp_tvs`,
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_ofFun`,
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_of_isAtMostSingleValued`,
  `isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_partialOp`,
  `isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_ofFun`,
  `lpBallCubicDualOp`, `exists_infiniteDimensional_singleValued_locallyMonotone_witness`.
- Remark 3.2 (lines 234–244): `isPathConnected_graph_partialOp_of_continuous`,
  `isPathConnected_graph_partialOp_of_convex`,
  `exists_injective_path_graph_partialOp_of_continuous`, `rayPlanarDiscontinuousFun`,
  `isPathConnected_graph_rayPlanarDiscontinuousFun`, `not_continuous_rayPlanarDiscontinuousFun`.
- Example 3.3 (1)–(2) (lines 248–256): `nonConvexDomExampleOp`,
  `not_convex_effectiveDomain_nonConvexDomExampleOp`, `continuous_nonConvexDomExampleFun`,
  `isHilbertLocallyMonotoneAt_nonConvexDomExampleOp`, `not_isSetMonotone_nonConvexDomExampleOp`,
  `discontinuousStepFun`, `convex_effectiveDomain_discontinuousStepFun`,
  `not_isSegmentContinuous_discontinuousStepFun`,
  `isHilbertLocallyMonotoneAt_discontinuousStepFun`, `not_isSetMonotone_discontinuousStepFun`.
-/

@[expose] public section

open ContinuousLinearMap Filter Function Set Topology
open scoped InnerProductSpace unitInterval

namespace Papers.arxiv_2403_20227

/-! ### Segment Continuity -/

section SegmentContinuity

section Basic

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuity of a partial single-valued operator $T : D \to Y$ relative to every line segment
$[x, y]$ between points $x, y \in D$. -/
def IsSegmentContinuous (D : Set X) (T : D → Y) : Prop :=
  ∀ x y : D, ContinuousOn T {z : D | (z : X) ∈ segment ℝ (x : X) (y : X)}

/-- Definitional unfolding of `IsSegmentContinuous`. -/
theorem isSegmentContinuous_def (D : Set X) (T : D → Y) :
    IsSegmentContinuous D T ↔
      ∀ x y : D, ContinuousOn T {z : D | (z : X) ∈ segment ℝ (x : X) (y : X)} := Iff.rfl

/-- Logical equivalence characterizing `IsSegmentContinuous`. -/
@[simp, grind =] theorem isSegmentContinuous_iff {D : Set X} {T : D → Y} :
    IsSegmentContinuous D T ↔
      ∀ x y : D, ContinuousOn T {z : D | (z : X) ∈ segment ℝ (x : X) (y : X)} := Iff.rfl

/-- Every continuous map $T : D \to Y$ is continuous relative to every segment in $D$. -/
theorem isSegmentContinuous_of_continuous {D : Set X} {T : D → Y} (hT : Continuous T) :
    IsSegmentContinuous D T :=
  fun _ _ ↦ hT.continuousOn

/-- If $T : X \to Y$ is continuous on $D$, its restriction `D.domRestrict T` is
segment-continuous. -/
theorem isSegmentContinuous_restrict_of_continuousOn {D : Set X} {T : X → Y}
    (hT : ContinuousOn T D) : IsSegmentContinuous D (D.domRestrict T) :=
  isSegmentContinuous_of_continuous (continuousOn_iff_continuous_domRestrict.mp hT)

/-- Composition of a segment-continuous map with a continuous post-processing map preserves
segment continuity. -/
theorem IsSegmentContinuous.comp_continuous {Z : Type*} [TopologicalSpace Z] {D : Set X}
    {T : D → Y} {g : Y → Z} (hT : IsSegmentContinuous D T) (hg : Continuous g) :
    IsSegmentContinuous D (g ∘ T) :=
  fun x y ↦ hg.comp_continuousOn (hT x y)

end Basic

section AlgebraicSegmentHelpers

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

private lemma convex_combo_mem {D : Set X} (hD : Convex ℝ D) (x y : D) (t : Set.Icc (0 : ℝ) 1) :
    (1 - (t : ℝ)) • (x : X) + (t : ℝ) • (y : X) ∈ D :=
  hD x.2 y.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))

private lemma convex_combo_mem_segment (x y : X) (t : Set.Icc (0 : ℝ) 1) :
    (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ segment ℝ x y := by
  rw [segment_eq_image]; exact Set.mem_image_of_mem _ t.2

private lemma lineComb_sub_lineComb (p q : X) (a b : ℝ) :
    ((1 - a) • p + a • q) - ((1 - b) • p + b • q) = (a - b) • (q - p) := by
  simp only [sub_smul, one_smul, smul_sub]; abel

private lemma lineComb_mem_convex_of_mem_uIcc {U : Set X} (hU : Convex ℝ U) (p q : X)
    {a b r : ℝ} (ha : (1 - a) • p + a • q ∈ U) (hb : (1 - b) • p + b • q ∈ U)
    (hr : r ∈ uIcc a b) : (1 - r) • p + r • q ∈ U := by
  have hseg : r ∈ segment ℝ a b := by
    rcases le_total a b with hab | hba
    · rwa [uIcc_of_le hab, ← segment_eq_Icc hab] at hr
    · rwa [uIcc_of_ge hba, ← segment_eq_Icc hba, segment_symm] at hr
  rcases hseg with ⟨α, β, hα, hβ, hαβ, rfl⟩
  have hid : (1 - (α • a + β • b)) • p + (α • a + β • b) • q =
      α • ((1 - a) • p + a • q) + β • ((1 - b) • p + b • q) := by
    have h1 : 1 - (α • a + β • b) = α * (1 - a) + β * (1 - b) := by
      simp only [smul_eq_mul]; linarith
    rw [h1]; simp only [smul_add, add_smul, mul_smul, smul_eq_mul]; abel
  rw [hid]; exact hU ha hb hα hβ hαβ

end AlgebraicSegmentHelpers

section Parametric

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [TopologicalSpace Y]

private def segSubtypeMap {D : Set X} (hD : Convex ℝ D) (x y : D)
    (t : Set.Icc (0 : ℝ) 1) : {z : D | (z : X) ∈ segment ℝ (x : X) (y : X)} :=
  ⟨⟨(1 - (t : ℝ)) • (x : X) + (t : ℝ) • (y : X), convex_combo_mem hD x y t⟩,
    convex_combo_mem_segment (x : X) (y : X) t⟩

private lemma continuous_segSubtypeMap {D : Set X} (hD : Convex ℝ D) (x y : D) :
    Continuous (segSubtypeMap hD x y) :=
  ((((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)).subtype_mk _).subtype_mk _

/-- On a convex domain $D$ in a real topological vector space, segment continuity implies
continuity along the affine parameterization $t \in [0, 1] \mapsto T((1 - t)x + t y)$. -/
theorem IsSegmentContinuous.continuous_icc {D : Set X} {T : D → Y} (hD : Convex ℝ D)
    (hT : IsSegmentContinuous D T) (x y : D) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      T ⟨(1 - (t : ℝ)) • (x : X) + (t : ℝ) • (y : X),
        hD x.2 y.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩) :=
  (continuousOn_iff_continuous_domRestrict.mp (hT x y)).comp (continuous_segSubtypeMap hD x y)

/-- On a convex domain $D$ in a Hausdorff real topological vector space, segment continuity is
equivalent to continuity along every affine parameterization
$t \in [0, 1] \mapsto T((1 - t)x + t y)$. -/
theorem isSegmentContinuous_iff_continuous_icc [T2Space X] {D : Set X} (hD : Convex ℝ D)
    {T : D → Y} :
    IsSegmentContinuous D T ↔
      ∀ x y : D, Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
        T ⟨(1 - (t : ℝ)) • (x : X) + (t : ℝ) • (y : X),
          hD x.2 y.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩) := by
  refine ⟨fun hT x y ↦ hT.continuous_icc hD x y, fun hparam x y ↦ ?_⟩
  have hφ_cont := continuous_segSubtypeMap hD x y
  have hφ_surj : Surjective (segSubtypeMap hD x y) := by
    rintro ⟨z, hz⟩
    rw [Set.mem_ofPred_eq, segment_eq_image] at hz
    rcases hz with ⟨t, ht, htz⟩
    exact ⟨⟨t, ht⟩, Subtype.ext (Subtype.ext htz)⟩
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hquot : IsQuotientMap (segSubtypeMap hD x y) :=
    hφ_cont.isClosedMap.isQuotientMap hφ_cont hφ_surj
  rw [continuousOn_iff_continuous_domRestrict, hquot.continuous_iff]
  exact hparam x y

end Parametric

end SegmentContinuity

/-! ### Local-to-Global Monotonicity of Single-Valued Operators -/

section SingleValuedEquivalence

/-! #### First Proof: Open Equivalence Classes on Segments in Locally Convex Spaces -/

section FirstProofEquivalenceRel

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

private lemma dual_pairing_lineComb_comm (f g : StrongDual ℝ X) (u v : X) :
    (g - f) (v - u) = (f - g) (u - v) := by
  simp only [sub_apply, map_sub]; ring

private def segPt {D : Set X} (hD : Convex ℝ D) (p q : D) (t : Set.Icc (0 : ℝ) 1) : D :=
  ⟨(1 - (t : ℝ)) • (p : X) + (t : ℝ) • (q : X), convex_combo_mem hD p q t⟩

private def segMonoRel {D : Set X} (hD : Convex ℝ D) (T : D → StrongDual ℝ X) (p q : D)
    (s t : Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ s₁ : Set.Icc (0 : ℝ) 1, (s₁ : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) →
    ∀ s₂ : Set.Icc (0 : ℝ) 1, (s₂ : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) →
      0 ≤ (T (segPt hD p q s₁) - T (segPt hD p q s₂)) ((segPt hD p q s₁).1 - (segPt hD p q s₂).1)

private lemma segMonoRel_refl {D : Set X} (hD : Convex ℝ D) (T : D → StrongDual ℝ X) (p q : D)
    (s : Set.Icc (0 : ℝ) 1) : segMonoRel hD T p q s s := by
  intro s₁ hs₁ s₂ hs₂
  rw [uIcc_self, Set.mem_singleton_iff] at hs₁ hs₂
  have h12 : s₁ = s₂ := Subtype.ext (hs₁.trans hs₂.symm)
  subst h12; simp

private lemma segMonoRel_symm {D : Set X} (hD : Convex ℝ D) (T : D → StrongDual ℝ X) (p q : D)
    {s t : Set.Icc (0 : ℝ) 1} (h : segMonoRel hD T p q s t) :
    segMonoRel hD T p q t s := fun s₁ hs₁ s₂ hs₂ ↦ by
  rw [uIcc_comm] at hs₁ hs₂; exact h s₁ hs₁ s₂ hs₂

private lemma segMonoRel_ordered_pair {D : Set X} (hD : Convex ℝ D) (T : D → StrongDual ℝ X)
    (p q : D) {s t u s₁ s₂ : Set.Icc (0 : ℝ) 1}
    (hst : segMonoRel hD T p q s t) (htu : segMonoRel hD T p q t u)
    (ht_gt : min (s : ℝ) (u : ℝ) < (t : ℝ)) (ht_lt : (t : ℝ) < max (s : ℝ) (u : ℝ))
    (hs₁_mem : (s₁ : ℝ) ∈ uIcc (s : ℝ) (u : ℝ))
    (hs₂_mem : (s₂ : ℝ) ∈ uIcc (s : ℝ) (u : ℝ)) (hs₁₂ : (s₁ : ℝ) ≤ (s₂ : ℝ)) :
    0 ≤ (T (segPt hD p q s₁) - T (segPt hD p q s₂))
      ((segPt hD p q s₁).1 - (segPt hD p q s₂).1) := by
  have hleft_rel : ∀ r₁ r₂ : Set.Icc (0 : ℝ) 1,
      min (s : ℝ) (u : ℝ) ≤ (r₁ : ℝ) → (r₁ : ℝ) ≤ (t : ℝ) →
      min (s : ℝ) (u : ℝ) ≤ (r₂ : ℝ) → (r₂ : ℝ) ≤ (t : ℝ) →
      0 ≤ (T (segPt hD p q r₁) - T (segPt hD p q r₂))
        ((segPt hD p q r₁).1 - (segPt hD p q r₂).1) := by
    intro r₁ r₂ hr₁a hr₁b hr₂a hr₂b
    rcases le_total (s : ℝ) (u : ℝ) with hsu | hus
    · rw [min_eq_left hsu] at hr₁a hr₂a
      exact hst r₁ (Icc_subset_uIcc ⟨hr₁a, hr₁b⟩) r₂ (Icc_subset_uIcc ⟨hr₂a, hr₂b⟩)
    · rw [min_eq_right hus] at hr₁a hr₂a
      exact htu r₁ (Icc_subset_uIcc' ⟨hr₁a, hr₁b⟩) r₂ (Icc_subset_uIcc' ⟨hr₂a, hr₂b⟩)
  have hright_rel : ∀ r₁ r₂ : Set.Icc (0 : ℝ) 1,
      (t : ℝ) ≤ (r₁ : ℝ) → (r₁ : ℝ) ≤ max (s : ℝ) (u : ℝ) →
      (t : ℝ) ≤ (r₂ : ℝ) → (r₂ : ℝ) ≤ max (s : ℝ) (u : ℝ) →
      0 ≤ (T (segPt hD p q r₁) - T (segPt hD p q r₂))
        ((segPt hD p q r₁).1 - (segPt hD p q r₂).1) := by
    intro r₁ r₂ hr₁a hr₁b hr₂a hr₂b
    rcases le_total (s : ℝ) (u : ℝ) with hsu | hus
    · rw [max_eq_right hsu] at hr₁b hr₂b
      exact htu r₁ (Icc_subset_uIcc ⟨hr₁a, hr₁b⟩) r₂ (Icc_subset_uIcc ⟨hr₂a, hr₂b⟩)
    · rw [max_eq_left hus] at hr₁b hr₂b
      exact hst r₁ (Icc_subset_uIcc' ⟨hr₁a, hr₁b⟩) r₂ (Icc_subset_uIcc' ⟨hr₂a, hr₂b⟩)
  rw [uIcc] at hs₁_mem hs₂_mem
  by_cases h₂t : (s₂ : ℝ) ≤ (t : ℝ)
  · exact hleft_rel s₁ s₂ hs₁_mem.1 (hs₁₂.trans h₂t) hs₂_mem.1 h₂t
  · push Not at h₂t
    by_cases ht₁ : (t : ℝ) ≤ (s₁ : ℝ)
    · exact hright_rel s₁ s₂ ht₁ hs₁_mem.2 (ht₁.trans hs₁₂) hs₂_mem.2
    · push Not at ht₁
      have h1 := hleft_rel t s₁ ht_gt.le le_rfl hs₁_mem.1 ht₁.le
      have h2 := hright_rel s₂ t h₂t.le hs₂_mem.2 le_rfl ht_lt.le
      dsimp only [segPt] at h1 h2 ⊢
      rw [lineComb_sub_lineComb, map_smul, smul_eq_mul] at h1 h2
      have h1' := (mul_nonneg_iff_of_pos_left (sub_pos.mpr ht₁)).mp h1
      have h2' := (mul_nonneg_iff_of_pos_left (sub_pos.mpr h₂t)).mp h2
      rw [dual_pairing_lineComb_comm, lineComb_sub_lineComb, map_smul, smul_eq_mul]
      refine mul_nonneg (sub_nonneg.mpr hs₁₂) ?_
      have hsum :
          (T (segPt hD p q s₂) - T (segPt hD p q s₁)) ((q : X) - (p : X)) =
            (T (segPt hD p q s₂) - T (segPt hD p q t)) ((q : X) - (p : X)) +
              (T (segPt hD p q t) - T (segPt hD p q s₁)) ((q : X) - (p : X)) := by
        simp only [sub_apply]; ring
      dsimp only [segPt] at hsum
      linarith

private lemma segMonoRel_trans {D : Set X} (hD : Convex ℝ D) (T : D → StrongDual ℝ X) (p q : D)
    {s t u : Set.Icc (0 : ℝ) 1} (hst : segMonoRel hD T p q s t)
    (htu : segMonoRel hD T p q t u) : segMonoRel hD T p q s u := by
  by_cases hlo : (t : ℝ) ≤ min (s : ℝ) (u : ℝ)
  · rcases le_total (s : ℝ) (u : ℝ) with hsu | hus
    · have hsub : uIcc (s : ℝ) (u : ℝ) ⊆ uIcc (t : ℝ) (u : ℝ) := by
        rw [min_eq_left hsu] at hlo
        rw [uIcc_of_le hsu, uIcc_of_le (hlo.trans hsu)]; exact Set.Icc_subset_Icc_left hlo
      exact fun s₁ hs₁ s₂ hs₂ ↦ htu s₁ (hsub hs₁) s₂ (hsub hs₂)
    · have hsub : uIcc (s : ℝ) (u : ℝ) ⊆ uIcc (s : ℝ) (t : ℝ) := by
        rw [min_eq_right hus] at hlo
        rw [uIcc_of_ge hus, uIcc_of_ge (hlo.trans hus)]; exact Set.Icc_subset_Icc_left hlo
      exact fun s₁ hs₁ s₂ hs₂ ↦ hst s₁ (hsub hs₁) s₂ (hsub hs₂)
  · push Not at hlo
    by_cases hhi : max (s : ℝ) (u : ℝ) ≤ (t : ℝ)
    · rcases le_total (s : ℝ) (u : ℝ) with hsu | hus
      · have hsub : uIcc (s : ℝ) (u : ℝ) ⊆ uIcc (s : ℝ) (t : ℝ) := by
          rw [max_eq_right hsu] at hhi
          rw [uIcc_of_le hsu, uIcc_of_le (hsu.trans hhi)]; exact Set.Icc_subset_Icc_right hhi
        exact fun s₁ hs₁ s₂ hs₂ ↦ hst s₁ (hsub hs₁) s₂ (hsub hs₂)
      · have hsub : uIcc (s : ℝ) (u : ℝ) ⊆ uIcc (t : ℝ) (u : ℝ) := by
          rw [max_eq_left hus] at hhi
          rw [uIcc_of_ge hus, uIcc_of_ge (hus.trans hhi)]; exact Set.Icc_subset_Icc_right hhi
        exact fun s₁ hs₁ s₂ hs₂ ↦ htu s₁ (hsub hs₁) s₂ (hsub hs₂)
    · push Not at hhi
      intro s₁ hs₁ s₂ hs₂
      rcases le_total (s₁ : ℝ) (s₂ : ℝ) with hs₁₂ | hs₂₁
      · exact segMonoRel_ordered_pair hD T p q hst htu hlo hhi hs₁ hs₂ hs₁₂
      · rw [dual_pairing_lineComb_comm]
        exact segMonoRel_ordered_pair hD T p q hst htu hlo hhi hs₂ hs₁ hs₂₁

end FirstProofEquivalenceRel

section FirstProofLocallyConvex

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

private lemma isOpen_segMonoRel_class {D : Set X} (hD : Convex ℝ D) {T : D → StrongDual ℝ X}
    (hcont : IsSegmentContinuous D T)
    (hloc : ∀ u : X, ∀ uStar : StrongDual ℝ X,
      uStar ∈ partialOp D T u → IsLocallyMonotoneAt (partialOp D T) u uStar)
    (p q : D) (s : Set.Icc (0 : ℝ) 1) :
    IsOpen {t : Set.Icc (0 : ℝ) 1 | segMonoRel hD T p q s t} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  let zt : D := segPt hD p q t
  have hzt_seg : (zt : X) ∈ segment ℝ (p : X) (q : X) := convex_combo_mem_segment (p : X) (q : X) t
  obtain ⟨U₀, hU₀, W, hW, hmono₀⟩ :=
    isLocallyMonotoneAt_iff_exists_prod.mp (hloc zt.1 (T zt) (mem_partialOp_of_mem T zt.2))
  have hwithin : T ⁻¹' W ∈ 𝓝[{z : D | (z : X) ∈ segment ℝ (p : X) (q : X)}] zt :=
    (hcont p q zt hzt_seg).preimage_mem_nhdsWithin hW
  obtain ⟨UD, hUD_nhds, hUD_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hwithin
  rw [nhds_induced, Filter.mem_comap] at hUD_nhds
  rcases hUD_nhds with ⟨U₁, hU₁, hU₁_sub⟩
  obtain ⟨U, hU_nhds, hU_conv, hU_sub⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset ℝ X).mp inferInstance zt.1 (U₀ ∩ U₁)
      (Filter.inter_mem hU₀ hU₁)
  have hU_mono : IsMonotoneRel (partialOp D T) (U ×ˢ W) :=
    hmono₀.mono (Set.prod_mono (hU_sub.trans Set.inter_subset_left) Subset.rfl)
  have hU_mapW : ∀ z : D, (z : X) ∈ U → (z : X) ∈ segment ℝ (p : X) (q : X) → T z ∈ W :=
    fun z hzU hzseg ↦ hUD_sub ⟨hU₁_sub (hU_sub hzU).2, hzseg⟩
  have hγ_cont : Continuous (fun r : Set.Icc (0 : ℝ) 1 ↦ (segPt hD p q r).1) :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hnhds_t : (fun r : Set.Icc (0 : ℝ) 1 ↦ (segPt hD p q r).1) ⁻¹' U ∈ 𝓝 t :=
    hγ_cont.continuousAt.preimage_mem_nhds hU_nhds
  refine Filter.mem_of_superset hnhds_t fun t' ht' ↦ segMonoRel_trans hD T p q ht ?_
  refine segMonoRel_symm hD T p q (fun s₁ hs₁ s₂ hs₂ ↦ ?_)
  have hz₁U : (segPt hD p q s₁).1 ∈ U :=
    lineComb_mem_convex_of_mem_uIcc hU_conv (p : X) (q : X) ht' (mem_of_mem_nhds hU_nhds) hs₁
  have hz₂U : (segPt hD p q s₂).1 ∈ U :=
    lineComb_mem_convex_of_mem_uIcc hU_conv (p : X) (q : X) ht' (mem_of_mem_nhds hU_nhds) hs₂
  exact hU_mono
    ⟨MonotoneOperator.mem_graph_iff.mpr (mem_partialOp_of_mem T (segPt hD p q s₁).2), hz₁U,
      hU_mapW _ hz₁U (convex_combo_mem_segment (p : X) (q : X) s₁)⟩
    ⟨MonotoneOperator.mem_graph_iff.mpr (mem_partialOp_of_mem T (segPt hD p q s₂).2), hz₂U,
      hU_mapW _ hz₂U (convex_combo_mem_segment (p : X) (q : X) s₂)⟩

/-- On a locally convex real topological vector space $X$, a partial single-valued dual operator
$T : D \to X^*$ with convex domain $D$ that is continuous relative to every segment in $D$ is
locally monotone around every point of its graph if and only if it is globally monotone on $X$
(proved via open equivalence classes along segments in $D$). -/
theorem isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp {D : Set X}
    {T : D → StrongDual ℝ X} (hD : Convex ℝ D) (hcont : IsSegmentContinuous D T) :
    (∀ u : X, ∀ uStar : StrongDual ℝ X,
      uStar ∈ partialOp D T u → IsLocallyMonotoneAt (partialOp D T) u uStar) ↔
      IsGlobalMonotone (partialOp D T) := by
  refine ⟨fun hloc ↦ isGlobalMonotone_partialOp_iff.mpr fun p q ↦ ?_,
    fun hglob u uStar _ ↦ hglob.isLocallyMonotoneAt u uStar⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let C₀ : Set (Set.Icc (0 : ℝ) 1) := {t | segMonoRel hD T p q t₀ t}
  have hC₀_open : IsOpen C₀ := isOpen_segMonoRel_class hD hcont hloc p q t₀
  have hC₀_compl_open : IsOpen C₀ᶜ := by
    have heq : C₀ᶜ = ⋃ t ∈ C₀ᶜ, {r : Set.Icc (0 : ℝ) 1 | segMonoRel hD T p q t r} := by
      ext r; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hr ↦ ⟨r, hr, segMonoRel_refl hD T p q r⟩,
        fun ⟨t, ht, htr⟩ hr₀ ↦ ht (segMonoRel_trans hD T p q hr₀ (segMonoRel_symm hD T p q htr))⟩
    rw [heq]; exact isOpen_biUnion fun t _ ↦ isOpen_segMonoRel_class hD hcont hloc p q t
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hC₀_univ : C₀ = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hC₀_compl_open, hC₀_open⟩
      ⟨t₀, segMonoRel_refl hD T p q t₀⟩
  have h01 : segMonoRel hD T p q t₀ t₁ := by change t₁ ∈ C₀; rw [hC₀_univ]; trivial
  have hm := h01 t₀ left_mem_uIcc t₁ right_mem_uIcc
  have hp_eq : segPt hD p q t₀ = p := Subtype.ext (by simp [segPt, t₀])
  have hq_eq : segPt hD p q t₁ = q := Subtype.ext (by simp [segPt, t₁])
  rwa [hp_eq, hq_eq] at hm

end FirstProofLocallyConvex

/-! #### Second Proof: Compact Parameter Attainment in Arbitrary Real Topological Vector Spaces -/

section SecondProofGeneralTVS

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- On any real topological vector space $X$ (without requiring local convexity), a partial
single-valued dual operator $T : D \to X^*$ with convex domain $D$ that is continuous relative to
every segment in $D$ is locally monotone around every point of its graph if and only if it is
globally monotone on $X$ (proved by attaining the minimum of the compact parameter set
$\Lambda = \{t \in [0, 1] \mid \langle T((1 - t)x + t y) - T(y), x - y \rangle \ge 0\}$). -/
theorem isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp_tvs {D : Set X}
    {T : D → StrongDual ℝ X} (hD : Convex ℝ D) (hcont : IsSegmentContinuous D T) :
    (∀ u : X, ∀ uStar : StrongDual ℝ X,
      uStar ∈ partialOp D T u → IsLocallyMonotoneAt (partialOp D T) u uStar) ↔
      IsGlobalMonotone (partialOp D T) := by
  refine ⟨fun hloc ↦ isGlobalMonotone_partialOp_iff.mpr fun x y ↦ ?_,
    fun hglob u uStar _ ↦ hglob.isLocallyMonotoneAt u uStar⟩
  let xt : Set.Icc (0 : ℝ) 1 → D := segPt hD x y
  let φ : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ (T (xt t) - T y) ((x : X) - (y : X))
  have hxt_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ (xt t : X)) :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hT_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ T (xt t)) := hcont.continuous_icc hD x y
  have hφ_cont : Continuous φ :=
    (continuous_eval_const ((x : X) - (y : X))).comp (hT_cont.sub continuous_const)
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Λ : Set ℝ := Subtype.val '' {t : Set.Icc (0 : ℝ) 1 | 0 ≤ φ t}
  have hΛ_compact : IsCompact Λ :=
    (isClosed_Ici.preimage hφ_cont).isCompact.image continuous_subtype_val
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have h1_mem : (1 : ℝ) ∈ Λ :=
    ⟨t₁, by simp [φ, show xt t₁ = y from Subtype.ext (by simp [xt, segPt, t₁])], rfl⟩
  obtain ⟨_, ⟨tBarI, htBar_φ, rfl⟩, htBar_least⟩ := hΛ_compact.exists_isLeast ⟨1, h1_mem⟩
  have htBar_nn : 0 ≤ φ tBarI := htBar_φ
  have htBar_eq_zero : (tBarI : ℝ) = 0 := by
    rcases eq_or_lt_of_le tBarI.2.1 with h0 | hpos
    · exact h0.symm
    exfalso
    obtain ⟨U, hU, W, hW, hmono⟩ := isLocallyMonotoneAt_iff_exists_prod.mp
      (hloc (xt tBarI).1 (T (xt tBarI)) (mem_partialOp_of_mem T (xt tBarI).2))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
      Filter.inter_mem (hxt_cont.continuousAt.preimage_mem_nhds hU)
        (hT_cont.continuousAt.preimage_mem_nhds hW)
    let ε : ℝ := min ((tBarI : ℝ) / 2) (δ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hpos) (half_pos hδ)
    let s : Set.Icc (0 : ℝ) 1 :=
      ⟨(tBarI : ℝ) - ε, sub_nonneg.mpr ((min_le_left _ _).trans_lt (half_lt_self hpos)).le,
        (sub_le_self _ hε_pos.le).trans tBarI.2.2⟩
    have hs_ball : s ∈ Metric.ball tBarI δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |((tBarI : ℝ) - ε) - (tBarI : ℝ)| < δ
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    obtain ⟨hsU, hsW⟩ := hball hs_ball
    have hpair := hmono
      ⟨MonotoneOperator.mem_graph_iff.mpr (mem_partialOp_of_mem T (xt s).2), hsU, hsW⟩
      ⟨MonotoneOperator.mem_graph_iff.mpr (mem_partialOp_of_mem T (xt tBarI).2),
        mem_of_mem_nhds hU, mem_of_mem_nhds hW⟩
    have hdiff : (xt s : X) - (xt tBarI : X) = ε • ((x : X) - (y : X)) := by
      change ((1 - ((tBarI : ℝ) - ε)) • (x : X) + ((tBarI : ℝ) - ε) • (y : X)) -
        ((1 - (tBarI : ℝ)) • (x : X) + (tBarI : ℝ) • (y : X)) = ε • ((x : X) - (y : X))
      simp only [sub_smul, one_smul, smul_sub]; abel
    rw [hdiff, map_smul, smul_eq_mul] at hpair
    have hstep := (mul_nonneg_iff_of_pos_left hε_pos).mp hpair
    have hs_φ : 0 ≤ φ s := by
      change 0 ≤ (T (xt s) - T y) ((x : X) - (y : X))
      change 0 ≤ (T (xt tBarI) - T y) ((x : X) - (y : X)) at htBar_nn
      have htel : (T (xt s) - T y) ((x : X) - (y : X)) =
          (T (xt s) - T (xt tBarI)) ((x : X) - (y : X)) +
            (T (xt tBarI) - T y) ((x : X) - (y : X)) := by simp only [sub_apply]; ring
      linarith
    have hle : (tBarI : ℝ) ≤ (tBarI : ℝ) - ε := htBar_least ⟨s, hs_φ, rfl⟩
    linarith
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  rw [show tBarI = t₀ from Subtype.ext htBar_eq_zero] at htBar_nn
  change 0 ≤ (T (xt t₀) - T y) ((x : X) - (y : X)) at htBar_nn
  rwa [show xt t₀ = x from Subtype.ext (by simp [xt, segPt, t₀])] at htBar_nn

/-- Total-map corollary: for a continuous dual operator $T : X \to X^*$ on a real topological
vector space, local monotonicity around every graph point is equivalent to global monotonicity. -/
theorem isLocallyMonotoneAt_forall_iff_isGlobalMonotone_ofFun {T : X → StrongDual ℝ X}
    (hcont : Continuous T) :
    (∀ u : X, ∀ uStar : StrongDual ℝ X,
      uStar ∈ MonotoneOperator.ofFun T u →
        IsLocallyMonotoneAt (MonotoneOperator.ofFun T) u uStar) ↔
      IsGlobalMonotone (MonotoneOperator.ofFun T) := by
  have heq : partialOp (Set.univ : Set X) (fun x : (Set.univ : Set X) ↦ T x.1) =
      MonotoneOperator.ofFun T := by funext x; ext xStar; simp [mem_partialOp_iff, eq_comm]
  rw [← heq]
  exact isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp_tvs convex_univ
    (isSegmentContinuous_of_continuous (hcont.comp continuous_subtype_val))

/-- Set-valued `IsAtMostSingleValued` corollary: if $S : X \rightrightarrows X^*$ is at most
single-valued with convex effective domain and admits a segment-continuous selection on its
effective domain, then local monotonicity around every graph point is equivalent to global
monotonicity. -/
theorem isLocallyMonotoneAt_forall_iff_isGlobalMonotone_of_isAtMostSingleValued
    {S : X → Set (StrongDual ℝ X)} (hS : MonotoneOperator.IsAtMostSingleValued S)
    (hD : Convex ℝ (MonotoneOperator.effectiveDomain S))
    {f : MonotoneOperator.effectiveDomain S → StrongDual ℝ X}
    (hf_mem : ∀ x : MonotoneOperator.effectiveDomain S, f x ∈ S x.1)
    (hf_cont : IsSegmentContinuous (MonotoneOperator.effectiveDomain S) f) :
    (∀ u : X, ∀ uStar : StrongDual ℝ X, uStar ∈ S u → IsLocallyMonotoneAt S u uStar) ↔
      IsGlobalMonotone S := by
  have heq : S = partialOp (MonotoneOperator.effectiveDomain S) f := by
    funext x; ext xStar; rw [mem_partialOp_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨hx, hfx⟩ ↦ hfx ▸ hf_mem ⟨x, hx⟩⟩
    have hdom : x ∈ MonotoneOperator.effectiveDomain S :=
      MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨xStar, hx⟩
    exact ⟨hdom, MonotoneOperator.isAtMostSingleValued_iff.mp hS x (hf_mem ⟨x, hdom⟩) hx⟩
  rw [heq]
  exact isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp_tvs hD hf_cont

end SecondProofGeneralTVS

section HilbertCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDualOp_partialOp_eq (D : Set H) (T : D → H) :
    MonotoneOperator.toDualOp (partialOp D T) =
      partialOp D ((InnerProductSpace.toDual ℝ H) ∘ T) := by
  funext x; ext xStar; rw [MonotoneOperator.toDualOp_def, Set.mem_image, mem_partialOp_iff]
  constructor
  · rintro ⟨_, hv, rfl⟩
    rcases mem_partialOp_iff.mp hv with ⟨hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨T ⟨x, hx⟩, mem_partialOp_of_mem T hx, rfl⟩

/-- Hilbert-space primal corollary: for a partial single-valued operator $T : D \to H$ on a real
Hilbert space $H$ with convex domain $D$ that is continuous relative to every segment in $D$,
local monotonicity around every graph point is equivalent to global monotonicity on $H$. -/
theorem isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_partialOp {D : Set H} {T : D → H}
    (hD : Convex ℝ D) (hcont : IsSegmentContinuous D T) :
    (∀ u v : H, v ∈ partialOp D T u → IsHilbertLocallyMonotoneAt (partialOp D T) u v) ↔
      MonotoneOperator.IsSetMonotone (partialOp D T) := by
  have hdual := isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp hD
    (hcont.comp_continuous (InnerProductSpace.toDual ℝ H).continuous)
  have hto := toDualOp_partialOp_eq D T
  rw [← MonotoneOperator.isDualMonotone_toDualOp_iff, ← isGlobalMonotone_iff_isDualMonotone,
    hto, ← hdual]
  constructor
  · intro h u uStar huStar
    let v : H := (InnerProductSpace.toDual ℝ H).symm uStar
    rw [← (InnerProductSpace.toDual ℝ H).apply_symm_apply uStar] at huStar ⊢
    rw [← hto, MonotoneOperator.mem_toDualOp_iff] at huStar
    rw [← hto, ← isHilbertLocallyMonotoneAt_iff_toDualOp]
    exact h u v huStar
  · intro h u v huv
    rw [isHilbertLocallyMonotoneAt_iff_toDualOp, hto]
    exact h u (InnerProductSpace.toDual ℝ H v) (by rwa [← hto, MonotoneOperator.mem_toDualOp_iff])

/-- Total-map Hilbert-space corollary: for a continuous operator $T : H \to H$ on a real Hilbert
space, local monotonicity around every graph point is equivalent to global monotonicity. -/
theorem isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_ofFun {T : H → H}
    (hcont : Continuous T) :
    (∀ u v : H, v ∈ MonotoneOperator.ofFun T u →
      IsHilbertLocallyMonotoneAt (MonotoneOperator.ofFun T) u v) ↔
      MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun T) := by
  have heq : partialOp (Set.univ : Set H) (fun x : (Set.univ : Set H) ↦ T x.1) =
      MonotoneOperator.ofFun T := by funext x; ext v; simp [mem_partialOp_iff, eq_comm]
  rw [← heq]
  exact isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_partialOp convex_univ
    (isSegmentContinuous_of_continuous (hcont.comp continuous_subtype_val))

end HilbertCorollaries

end SingleValuedEquivalence

/-! ### Graph Path-Connectedness and Planar Counterexample -/

section GraphPathConnectedness

/-- If $D \subseteq X$ is path-connected and $T : D \to Y$ is continuous, then the graph of
`partialOp D T` is path-connected in $X \times Y$. -/
theorem isPathConnected_graph_partialOp_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {D : Set X} {T : D → Y} (hD : IsPathConnected D) (hT : Continuous T) :
    IsPathConnected (MonotoneOperator.graph (partialOp D T)) := by
  have hD_univ : IsPathConnected (Set.univ : Set D) := by simpa using hD.preimage_coe Subset.rfl
  let g : D → X × Y := fun x ↦ (x.1, T x)
  have himg : g '' (Set.univ : Set D) = MonotoneOperator.graph (partialOp D T) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_univ, true_and, g, Prod.ext_iff, mem_graph_partialOp_iff]
    exact ⟨fun ⟨z, hzx, hzy⟩ ↦ ⟨hzx ▸ z.2, by subst hzx; exact hzy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨⟨x, hx⟩, rfl, hy⟩⟩
  rw [← himg]
  exact hD_univ.image (continuous_subtype_val.prodMk hT)

/-- If $D \subseteq X$ is nonempty and convex in a real topological vector space and $T : D \to Y$
is continuous, then the graph of `partialOp D T` is path-connected. -/
theorem isPathConnected_graph_partialOp_of_convex {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [TopologicalSpace Y]
    {D : Set X} {T : D → Y} (hD : Convex ℝ D) (hne : D.Nonempty) (hT : Continuous T) :
    IsPathConnected (MonotoneOperator.graph (partialOp D T)) :=
  isPathConnected_graph_partialOp_of_continuous (hD.isPathConnected hne) hT

/-- In Hausdorff spaces $X$ and $Y$, if $D \subseteq X$ is path-connected and $T : D \to Y$ is
continuous, then any two distinct points in $\mathrm{gph}(T)$ are joined by an injective path (arc)
inside $\mathrm{gph}(T)$. -/
theorem exists_injective_path_graph_partialOp_of_continuous {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] {D : Set X} {T : D → Y}
    (hD : IsPathConnected D) (hT : Continuous T) {p q : X × Y}
    (hp : p ∈ MonotoneOperator.graph (partialOp D T))
    (hq : q ∈ MonotoneOperator.graph (partialOp D T)) (hpq : p ≠ q) :
    ∃ α : Path p q, Injective α ∧ Set.range α ⊆ MonotoneOperator.graph (partialOp D T) :=
  (isPathConnected_graph_partialOp_of_continuous hD hT).exists_injective_path hp hq hpq

/-- Planar positively homogeneous operator $T : \mathbb{R}^2 \to \mathbb{R}^2$ mapping $(x, y)$ to
$(0, 0)$ when $x < 0$, to $(x, 0)$ when $x \ge 0$ and $y \ge 0$, and to $(-x, 0)$ when $x \ge 0$
and $y < 0$; its graph is path-connected even though $T$ is discontinuous at $(1, 0)$. -/
noncomputable def rayPlanarDiscontinuousFun
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if z 0 < 0 then WithLp.toLp 2 ![0, 0]
  else if 0 ≤ z 1 then WithLp.toLp 2 ![z 0, 0]
  else WithLp.toLp 2 ![-z 0, 0]

/-- Definitional unfolding of `rayPlanarDiscontinuousFun`. -/
theorem rayPlanarDiscontinuousFun_def (z : EuclideanSpace ℝ (Fin 2)) :
    rayPlanarDiscontinuousFun z =
      if z 0 < 0 then WithLp.toLp 2 ![0, 0]
      else if 0 ≤ z 1 then WithLp.toLp 2 ![z 0, 0]
      else WithLp.toLp 2 ![-z 0, 0] := rfl

/-- First coordinate evaluation of `rayPlanarDiscontinuousFun`. -/
@[simp, grind =] theorem rayPlanarDiscontinuousFun_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    rayPlanarDiscontinuousFun z 0 = if z 0 < 0 then 0 else if 0 ≤ z 1 then z 0 else -z 0 := by
  rw [rayPlanarDiscontinuousFun_def]; split_ifs <;> rfl

/-- Second coordinate evaluation of `rayPlanarDiscontinuousFun` (identically zero). -/
@[simp, grind =] theorem rayPlanarDiscontinuousFun_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    rayPlanarDiscontinuousFun z 1 = 0 := by
  rw [rayPlanarDiscontinuousFun_def]; split_ifs <;> rfl

/-- `rayPlanarDiscontinuousFun` vanishes at the origin. -/
@[simp] theorem rayPlanarDiscontinuousFun_zero : rayPlanarDiscontinuousFun 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- `rayPlanarDiscontinuousFun` is positively homogeneous of degree $1$ for all $t \ge 0$. -/
theorem rayPlanarDiscontinuousFun_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 2)) :
    rayPlanarDiscontinuousFun (t • z) = t • rayPlanarDiscontinuousFun z := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, rayPlanarDiscontinuousFun_apply_zero, PiLp.smul_apply, smul_eq_mul]
      change (if t * z 0 < 0 then 0 else if 0 ≤ t * z 1 then t * z 0 else -(t * z 0)) =
        t * (if z 0 < 0 then 0 else if 0 ≤ z 1 then z 0 else -z 0)
      by_cases h0 : z 0 < 0
      · simp [h0, mul_neg_of_pos_of_neg ht_pos h0]
      · have h0' : ¬ (t * z 0 < 0) := not_lt.mpr (mul_nonneg ht_pos.le (not_lt.mp h0))
        by_cases h1 : 0 ≤ z 1
        · simp [h0, h0', h1, mul_nonneg ht_pos.le h1]
        · simp [h0, h0', h1, not_le.mpr (mul_neg_of_pos_of_neg ht_pos (not_le.mp h1))]
    · simp

/-- The graph of `MonotoneOperator.ofFun rayPlanarDiscontinuousFun` is path-connected in
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem isPathConnected_graph_rayPlanarDiscontinuousFun :
    IsPathConnected
      (MonotoneOperator.graph (MonotoneOperator.ofFun rayPlanarDiscontinuousFun)) := by
  refine ⟨(0, 0), by simp, ?_⟩
  rintro ⟨z, w⟩ hzw
  have hw : w = rayPlanarDiscontinuousFun z := by simpa using hzw
  subst hw
  let γ : Path ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2)))
      (z, rayPlanarDiscontinuousFun z) :=
    { toFun := fun t : I ↦ ((t : ℝ) • z, (t : ℝ) • rayPlanarDiscontinuousFun z)
      continuous_toFun := (continuous_subtype_val.smul continuous_const).prodMk
        (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp }
  exact ⟨γ, fun t ↦ by
    simp only [MonotoneOperator.mem_graph_iff, MonotoneOperator.mem_ofFun_iff, γ, Path.coe_mk_mk]
    exact (rayPlanarDiscontinuousFun_smul_of_nonneg t.2.1 z).symm⟩

/-- `rayPlanarDiscontinuousFun` is discontinuous at $(1, 0)$ (and hence not continuous on
$\mathbb{R}^2$). -/
theorem not_continuousAt_rayPlanarDiscontinuousFun :
    ¬ ContinuousAt rayPlanarDiscontinuousFun (WithLp.toLp 2 ![1, 0]) := by
  intro hcont
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -(δ / 2)]
  have hzp_sq : ‖z - p‖ ^ 2 = (δ / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    change ((1 : ℝ) - 1) * (1 - 1) + (-(δ / 2) - 0) * (-(δ / 2) - 0) = (δ / 2) ^ 2
    ring
  have hzp_lt : dist z p < δ := by
    rw [dist_eq_norm]
    linarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hzp_sq.le]
  have hval_sq : ‖rayPlanarDiscontinuousFun z - rayPlanarDiscontinuousFun p‖ ^ 2 < 1 ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr (by simpa [dist_eq_norm] using hball hzp_lt)
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at hval_sq
  have hz0 : rayPlanarDiscontinuousFun z 0 = -1 := by
    rw [rayPlanarDiscontinuousFun_apply_zero]
    change (if (1 : ℝ) < 0 then 0 else if 0 ≤ -(δ / 2) then (1 : ℝ) else -1) = -1
    split_ifs with h1 h2 <;> linarith
  have hp0 : rayPlanarDiscontinuousFun p 0 = 1 := by simp [p]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hz0, hp0,
    rayPlanarDiscontinuousFun_apply_one] at hval_sq
  norm_num at hval_sq

/-- `rayPlanarDiscontinuousFun` is not continuous on $\mathbb{R}^2$, showing that graph
path-connectedness does not imply continuity in dimension $\ge 2$. -/
theorem not_continuous_rayPlanarDiscontinuousFun : ¬ Continuous rayPlanarDiscontinuousFun :=
  fun h ↦ not_continuousAt_rayPlanarDiscontinuousFun h.continuousAt

end GraphPathConnectedness

/-! ### Sharpness Counterexamples on $\mathbb{R}$ -/

section SharpnessExamples

/-- Partial single-valued operator on the non-convex punctured real line
$\mathbb{R} \setminus \{0\}$ mapping $x < 0$ to $\{0\}$ and $x > 0$ to $\{-1\}$. -/
noncomputable def nonConvexDomExampleOp : ℝ → Set ℝ :=
  partialOp {x : ℝ | x ≠ 0} (fun x ↦ if (x : ℝ) < 0 then 0 else -1)

/-- Definitional unfolding of `nonConvexDomExampleOp`. -/
theorem nonConvexDomExampleOp_def :
    nonConvexDomExampleOp =
      partialOp {x : ℝ | x ≠ 0} (fun x ↦ if (x : ℝ) < 0 then 0 else -1) := rfl

/-- Membership characterization for `nonConvexDomExampleOp`. -/
@[simp, grind =] theorem mem_nonConvexDomExampleOp_iff {x y : ℝ} :
    y ∈ nonConvexDomExampleOp x ↔ x ≠ 0 ∧ (if x < 0 then (0 : ℝ) else -1) = y := by
  rw [nonConvexDomExampleOp_def, mem_partialOp_iff]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩⟩

/-- The effective domain $\mathbb{R} \setminus \{0\}$ of `nonConvexDomExampleOp` is not convex. -/
theorem not_convex_effectiveDomain_nonConvexDomExampleOp :
    ¬ Convex ℝ (MonotoneOperator.effectiveDomain nonConvexDomExampleOp) := by
  rw [nonConvexDomExampleOp_def, effectiveDomain_partialOp]
  intro hconv
  have hmem := hconv (show (-1 : ℝ) ∈ {x : ℝ | x ≠ 0} by norm_num)
    (show (1 : ℝ) ∈ {x : ℝ | x ≠ 0} by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  norm_num at hmem

/-- The underlying map $x \mapsto 0$ ($x < 0$), $x \mapsto -1$ ($x > 0$) of
`nonConvexDomExampleOp` is continuous on its domain $\mathbb{R} \setminus \{0\}$. -/
theorem continuous_nonConvexDomExampleFun :
    Continuous (fun x : ({x : ℝ | x ≠ 0} : Set ℝ) ↦ if (x : ℝ) < 0 then (0 : ℝ) else -1) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_gt_of_ne x.2 with hx_neg | hx_pos
  · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
    filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hx_neg] with z hz
    change 0 = if (z : ℝ) < 0 then 0 else -1
    split_ifs with h <;> [rfl; exact absurd (show (z : ℝ) < 0 from hz) h]
  · refine ContinuousAt.congr (f := fun _ ↦ (-1 : ℝ)) continuousAt_const ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hx_pos] with z hz
    change -1 = if (z : ℝ) < 0 then 0 else -1
    split_ifs with h <;> [exact absurd h (not_lt_of_gt (show 0 < (z : ℝ) from hz)); rfl]

/-- `nonConvexDomExampleOp` is locally monotone around every point of its graph. -/
theorem isHilbertLocallyMonotoneAt_nonConvexDomExampleOp (u v : ℝ)
    (huv : v ∈ nonConvexDomExampleOp u) :
    IsHilbertLocallyMonotoneAt nonConvexDomExampleOp u v := by
  rw [mem_nonConvexDomExampleOp_iff] at huv
  rw [isHilbertLocallyMonotoneAt_real_iff]
  rcases lt_or_gt_of_ne huv.1 with hu_neg | hu_pos
  · refine ⟨Set.Iio (0 : ℝ) ×ˢ Set.univ,
      (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hu_neg, trivial⟩, ?_⟩
    rintro x₁ x₂ y₁ y₂ ⟨hx₁G, hx₁W, -⟩ ⟨hx₂G, hx₂W, -⟩
    rw [MonotoneOperator.mem_graph_iff, mem_nonConvexDomExampleOp_iff] at hx₁G hx₂G
    change x₁ < 0 at hx₁W; change x₂ < 0 at hx₂W
    have hy₁ : y₁ = 0 := by
      have h : (if x₁ < 0 then (0 : ℝ) else -1) = y₁ := hx₁G.2
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hx₁W hc] at h; exact h.symm
    have hy₂ : y₂ = 0 := by
      have h : (if x₂ < 0 then (0 : ℝ) else -1) = y₂ := hx₂G.2
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hx₂W hc] at h; exact h.symm
    simp [hy₁, hy₂]
  · refine ⟨Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hu_pos, trivial⟩, ?_⟩
    rintro x₁ x₂ y₁ y₂ ⟨hx₁G, hx₁W, -⟩ ⟨hx₂G, hx₂W, -⟩
    rw [MonotoneOperator.mem_graph_iff, mem_nonConvexDomExampleOp_iff] at hx₁G hx₂G
    change 0 < x₁ at hx₁W; change 0 < x₂ at hx₂W
    have hy₁ : y₁ = -1 := by
      have h : (if x₁ < 0 then (0 : ℝ) else -1) = y₁ := hx₁G.2
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt_of_gt hx₁W)] at h; exact h.symm
    have hy₂ : y₂ = -1 := by
      have h : (if x₂ < 0 then (0 : ℝ) else -1) = y₂ := hx₂G.2
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt_of_gt hx₂W)] at h; exact h.symm
    simp [hy₁, hy₂]

/-- `nonConvexDomExampleOp` is not globally monotone on $\mathbb{R}$. -/
theorem not_isSetMonotone_nonConvexDomExampleOp :
    ¬ MonotoneOperator.IsSetMonotone nonConvexDomExampleOp := by
  rw [isSetMonotone_real_iff]
  intro hm
  linarith [hm (show (0 : ℝ) ∈ nonConvexDomExampleOp (-1) by simp)
    (show (-1 : ℝ) ∈ nonConvexDomExampleOp 1 by simp)]

/-- Discontinuous step map $T : \mathbb{R} \to \mathbb{R}$ mapping $x \le 0$ to $0$ and $x > 0$
to $-1$. -/
noncomputable def discontinuousStepFun (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -1

/-- Definitional unfolding of `discontinuousStepFun`. -/
theorem discontinuousStepFun_def (x : ℝ) :
    discontinuousStepFun x = if x ≤ 0 then 0 else -1 := rfl

/-- Pointwise evaluation of `discontinuousStepFun`. -/
@[simp, grind =] theorem discontinuousStepFun_apply (x : ℝ) :
    discontinuousStepFun x = if x ≤ 0 then 0 else -1 := rfl

/-- `MonotoneOperator.ofFun discontinuousStepFun` has convex effective domain $\mathbb{R}$. -/
theorem convex_effectiveDomain_discontinuousStepFun :
    Convex ℝ (MonotoneOperator.effectiveDomain (MonotoneOperator.ofFun discontinuousStepFun)) := by
  rw [MonotoneOperator.effectiveDomain_ofFun]; exact convex_univ

/-- `discontinuousStepFun` is not segment-continuous on $\mathbb{R}$. -/
theorem not_isSegmentContinuous_discontinuousStepFun :
    ¬ IsSegmentContinuous (Set.univ : Set ℝ)
      (fun x : (Set.univ : Set ℝ) ↦ discontinuousStepFun x.1) := by
  intro hseg
  have hcont := hseg.continuous_icc convex_univ ⟨0, trivial⟩ ⟨1, trivial⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hcont_at : ContinuousAt
      (fun t : Set.Icc (0 : ℝ) 1 ↦
        discontinuousStepFun ((1 - (t : ℝ)) • (0 : ℝ) + (t : ℝ) • (1 : ℝ))) t₀ :=
    hcont.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_at (1 / 2) (by norm_num)
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  let tr : Set.Icc (0 : ℝ) 1 := ⟨r, hr_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  have htr_ball : dist tr t₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |r - 0| < δ
    rw [sub_zero, abs_of_pos hr_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hval := hball htr_ball
  rw [Real.dist_eq] at hval
  simp only [t₀, tr, smul_eq_mul, mul_zero, zero_add, mul_one, discontinuousStepFun_apply,
    le_refl, ↓reduceIte, not_le.mpr hr_pos, sub_zero] at hval
  norm_num at hval

/-- `MonotoneOperator.ofFun discontinuousStepFun` is locally monotone around every point of its
graph. -/
theorem isHilbertLocallyMonotoneAt_discontinuousStepFun (u v : ℝ)
    (huv : v ∈ MonotoneOperator.ofFun discontinuousStepFun u) :
    IsHilbertLocallyMonotoneAt (MonotoneOperator.ofFun discontinuousStepFun) u v := by
  rw [MonotoneOperator.mem_ofFun_iff] at huv; subst huv
  rw [isHilbertLocallyMonotoneAt_real_iff]
  by_cases hu : u ≤ 0
  · refine ⟨Set.univ ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by simp [hu]; norm_num⟩, ?_⟩
    rintro x₁ x₂ y₁ y₂ ⟨hx₁G, -, hy₁W⟩ ⟨hx₂G, -, hy₂W⟩
    rw [MonotoneOperator.mem_graph_iff, MonotoneOperator.mem_ofFun_iff,
      discontinuousStepFun_apply] at hx₁G hx₂G
    change y₁ = if x₁ ≤ 0 then 0 else -1 at hx₁G
    change y₂ = if x₂ ≤ 0 then 0 else -1 at hx₂G
    change y₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) at hy₁W
    change y₂ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) at hy₂W
    have hy₁ : y₁ = 0 := by rw [hx₁G] at hy₁W ⊢; split_ifs at hy₁W ⊢ <;> [rfl; linarith [hy₁W.1]]
    have hy₂ : y₂ = 0 := by rw [hx₂G] at hy₂W ⊢; split_ifs at hy₂W ⊢ <;> [rfl; linarith [hy₂W.1]]
    simp [hy₁, hy₂]
  · refine ⟨Set.univ ×ˢ Set.Ioo (-3 / 2 : ℝ) (-1 / 2),
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by simp [hu]; norm_num⟩, ?_⟩
    rintro x₁ x₂ y₁ y₂ ⟨hx₁G, -, hy₁W⟩ ⟨hx₂G, -, hy₂W⟩
    rw [MonotoneOperator.mem_graph_iff, MonotoneOperator.mem_ofFun_iff,
      discontinuousStepFun_apply] at hx₁G hx₂G
    change y₁ = if x₁ ≤ 0 then 0 else -1 at hx₁G
    change y₂ = if x₂ ≤ 0 then 0 else -1 at hx₂G
    change y₁ ∈ Set.Ioo (-3 / 2 : ℝ) (-1 / 2) at hy₁W
    change y₂ ∈ Set.Ioo (-3 / 2 : ℝ) (-1 / 2) at hy₂W
    have hy₁ : y₁ = -1 := by rw [hx₁G] at hy₁W ⊢; split_ifs at hy₁W ⊢ <;> [linarith [hy₁W.2]; rfl]
    have hy₂ : y₂ = -1 := by rw [hx₂G] at hy₂W ⊢; split_ifs at hy₂W ⊢ <;> [linarith [hy₂W.2]; rfl]
    simp [hy₁, hy₂]

/-- `MonotoneOperator.ofFun discontinuousStepFun` is not globally monotone on $\mathbb{R}$. -/
theorem not_isSetMonotone_discontinuousStepFun :
    ¬ MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun discontinuousStepFun) := by
  rw [isSetMonotone_real_iff]
  intro hm
  linarith [hm (show (0 : ℝ) ∈ MonotoneOperator.ofFun discontinuousStepFun 0 by simp)
    (show (-1 : ℝ) ∈ MonotoneOperator.ofFun discontinuousStepFun 1 by simp)]

end SharpnessExamples

/-! ### Infinite-Dimensional Nonlinear Witness on $\ell^2(\mathbb{N})$ -/

section InfiniteDimensionalWitness

/-- Nonlinear continuous single-valued dual operator
$x \mapsto (1 + \|x\|^2)\,\Phi(x)$ defined on the proper open unit ball
$B(0, 1) \subsetneq \ell^2(\mathbb{N})$. -/
noncomputable def lpBallCubicDualOp
    (x : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
    StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (1 + ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2) •
    InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x : lp (fun _ : ℕ ↦ ℝ) 2)

/-- Definitional unfolding of `lpBallCubicDualOp`. -/
theorem lpBallCubicDualOp_def (x : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
    lpBallCubicDualOp x =
      (1 + ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2) •
        InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x : lp (fun _ : ℕ ↦ ℝ) 2) := rfl

/-- Evaluation of `lpBallCubicDualOp x` at a vector $y \in \ell^2(\mathbb{N})$. -/
@[simp, grind =] theorem lpBallCubicDualOp_apply
    (x : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpBallCubicDualOp x y =
      (1 + ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2) * ⟪(x : lp (fun _ : ℕ ↦ ℝ) 2), y⟫_ℝ := by
  rw [lpBallCubicDualOp_def, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]

private lemma cubic_inner_mono_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    0 ≤ (1 + ‖x‖ ^ 2) * ⟪x, x - y⟫_ℝ - (1 + ‖y‖ ^ 2) * ⟪y, x - y⟫_ℝ := by
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have h2c : 2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖x - y‖]
  have hmul : (‖x‖ ^ 2 + ‖y‖ ^ 2) * (2 * ⟪x, y⟫_ℝ) ≤
      (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h2c (by positivity)
  rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  have hid :
      (1 + ‖x‖ ^ 2) * (‖x‖ ^ 2 - ⟪x, y⟫_ℝ) - (1 + ‖y‖ ^ 2) * (⟪x, y⟫_ℝ - ‖y‖ ^ 2) =
        (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) + 1 / 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2) ^ 2 +
          1 / 2 * ((‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) -
            (‖x‖ ^ 2 + ‖y‖ ^ 2) * (2 * ⟪x, y⟫_ℝ)) := by ring
  linarith [sq_nonneg ‖x - y‖, sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2)]

/-- Infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$: the open unit ball
$D = B(0, 1) \subsetneq \ell^2(\mathbb{N})$ is a proper nonempty open convex domain in an
infinite-dimensional locally convex space, and `lpBallCubicDualOp` is a non-constant nonlinear
segment-continuous operator satisfying both local monotonicity around every graph point and global
monotonicity. -/
theorem exists_infiniteDimensional_singleValued_locallyMonotone_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      LocallyConvexSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1).Nonempty ∧
      Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ≠ Set.univ ∧
      IsOpen (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      Convex ℝ (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      IsSegmentContinuous (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) lpBallCubicDualOp ∧
      (∃ x₁ x₂ : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        (x₁ : lp (fun _ : ℕ ↦ ℝ) 2) = (2 : ℝ) • (x₂ : lp (fun _ : ℕ ↦ ℝ) 2) ∧
          lpBallCubicDualOp x₁ ≠ (2 : ℝ) • lpBallCubicDualOp x₂) ∧
      (∀ u uStar,
        uStar ∈ partialOp (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) lpBallCubicDualOp u →
          IsLocallyMonotoneAt
            (partialOp (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) lpBallCubicDualOp) u uStar) ∧
      IsGlobalMonotone
        (partialOp (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) lpBallCubicDualOp) := by
  let H₂ := lp (fun _ : ℕ ↦ ℝ) 2
  let D : Set H₂ := Metric.ball (0 : H₂) 1
  let e₀ : H₂ := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hD_proper : D ≠ Set.univ := fun heq ↦ by
    have hmem : e₀ ∈ D := by rw [heq]; exact Set.mem_univ e₀
    rw [Metric.mem_ball, dist_zero_right, he₀_norm] at hmem; exact lt_irrefl 1 hmem
  have hD_conv : Convex ℝ D := convex_ball (0 : H₂) 1
  have hseg : IsSegmentContinuous D lpBallCubicDualOp := by
    refine isSegmentContinuous_of_continuous ?_
    exact (continuous_const.add ((continuous_norm.comp continuous_subtype_val).pow 2)).smul
      ((InnerProductSpace.toDual ℝ H₂).continuous.comp continuous_subtype_val)
  let x₁ : D := ⟨(1 / 2 : ℝ) • e₀, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm]
    norm_num⟩
  let x₂ : D := ⟨(1 / 4 : ℝ) • e₀, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm]
    norm_num⟩
  have hx₁₂ : (x₁ : H₂) = (2 : ℝ) • (x₂ : H₂) := by
    change (1 / 2 : ℝ) • e₀ = (2 : ℝ) • ((1 / 4 : ℝ) • e₀); rw [smul_smul]; norm_num
  have hnonlin : lpBallCubicDualOp x₁ ≠ (2 : ℝ) • lpBallCubicDualOp x₂ := fun heq ↦ by
    have hval := DFunLike.congr_fun heq e₀
    rw [smul_apply, smul_eq_mul, lpBallCubicDualOp_apply, lpBallCubicDualOp_apply] at hval
    have hx₁_val : (x₁ : H₂) = (1 / 2 : ℝ) • e₀ := rfl
    have hx₂_val : (x₂ : H₂) = (1 / 4 : ℝ) • e₀ := rfl
    rw [hx₁_val, hx₂_val, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
      he₀_norm, real_inner_smul_left, real_inner_smul_left, he₀_inner] at hval
    norm_num at hval
  have hglob : IsGlobalMonotone (partialOp D lpBallCubicDualOp) :=
    isGlobalMonotone_partialOp_iff.mpr fun x y ↦ by
      rw [sub_apply, lpBallCubicDualOp_apply, lpBallCubicDualOp_apply]
      exact cubic_inner_mono_aux (x : H₂) (y : H₂)
  exact ⟨MonotoneOperator.not_finiteDimensional_lp_two_nat, inferInstance, hD_ne, hD_proper,
    Metric.isOpen_ball, hD_conv, hseg, ⟨x₁, x₂, hx₁₂, hnonlin⟩,
    (isLocallyMonotoneAt_forall_iff_isGlobalMonotone_partialOp hD_conv hseg).mpr hglob, hglob⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2403_20227
