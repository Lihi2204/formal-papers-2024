module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michele Bucelli, Francesco Regazzoni, Luca Dede', and Alfio Quarteroni, "Robust Radial Basis
Function Interpolation Based on Geodesic Distance for the Numerical Coupling of Multiphysics
Problems", arXiv:2403.03665, https://arxiv.org/abs/2403.03665 (DOI: 10.1137/24m1643888).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, algorithms, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2403_03665.Benchmarks
public import Papers.arxiv_2403_03665.GeodesicDistance
public import Papers.arxiv_2403_03665.RBF

/-!
# Axis-Aligned Bounding Boxes, MPI Parallel Matrix Assembly, and End-to-End RL-RBF-G Synthesis

Formalization of axis-aligned bounding-box exclusion geometry, recursive coordinate half-splitting
coarse point-cloud representations, MPI point-to-point parallel assembly of $\Phi_{\mathrm{int}}$
and $\Phi_{\mathrm{eval}}$ (with compiling counterexamples and repairs for both Algorithm 1
discrepancies), and end-to-end comparison of geodesic-thresholded `RL-RBF-G` against classical
Euclidean `RL-RBF` on the discontinuous slit-toroid benchmark from Michele Bucelli, Francesco
Regazzoni, Luca Dede', and Alfio Quarteroni, *Robust radial basis function interpolation based on
geodesic distance for the numerical coupling of multiphysics problems*
(`paper-rbf-geodesic.tex`).

## Main declarations

* **Axis-aligned bounding boxes, recursive half-splitting coarse unions, and exterior exclusion**:
  `Papers.«arxiv-2403.03665».AxisAlignedBox`, `Papers.«arxiv-2403.03665».AxisAlignedBox.toSet`,
  `Papers.«arxiv-2403.03665».AxisAlignedBox.IsWellFormed`,
  `Papers.«arxiv-2403.03665».AxisAlignedBox.nonempty_toSet_iff_isWellFormed`,
  `Papers.«arxiv-2403.03665».exists_nontrivial_isWellFormed_separation`,
  `Papers.«arxiv-2403.03665».AxisAlignedBox.splitLower`,
  `Papers.«arxiv-2403.03665».AxisAlignedBox.splitUpper`,
  `Papers.«arxiv-2403.03665».AxisAlignedBox.toSet_eq_splitLower_union_splitUpper`,
  `Papers.«arxiv-2403.03665».coarseBoxUnion`,
  `Papers.«arxiv-2403.03665».subset_coarseBoxUnion_filter_of_subset`,
  `Papers.«arxiv-2403.03665».refineCoarseBoxes`,
  `Papers.«arxiv-2403.03665».subset_coarseBoxUnion_refineCoarseBoxes`,
  `Papers.«arxiv-2403.03665».subset_coarseBoxUnion_foldl_refineCoarseBoxes`,
  `Papers.«arxiv-2403.03665».centeredBox`,
  `Papers.«arxiv-2403.03665».mem_centeredBox_toSet_iff`,
  `Papers.«arxiv-2403.03665».self_mem_centeredBox_toSet`,
  `Papers.«arxiv-2403.03665».AxisAlignedBox.inflate`,
  `Papers.«arxiv-2403.03665».mem_inflate_of_mem_centeredBox`,
  `Papers.«arxiv-2403.03665».abs_sub_apply_le_dist`,
  `Papers.«arxiv-2403.03665».closedBall_subset_centeredBox`,
  `Papers.«arxiv-2403.03665».lt_dist_of_notMem_centeredBox`,
  `Papers.«arxiv-2403.03665».le_dist_of_notMem_centeredBox`,
  `Papers.«arxiv-2403.03665».lt_discreteGeodesicDist_of_notMem_centeredBox`,
  `Papers.«arxiv-2403.03665».le_discreteGeodesicDist_of_notMem_centeredBox`,
  `Papers.«arxiv-2403.03665».thresholdedDist_eq_top_of_notMem_centeredBox`,
  `Papers.«arxiv-2403.03665».extWendlandRBF_thresholdedDist_eq_zero_of_notMem_centeredBox`.
* **MPI parallel assembly, Notes 3a & 3b counterexamples, and `HasHaloContainment` exactness**:
  `Papers.«arxiv-2403.03665».alg1LiteralRadius`, `Papers.«arxiv-2403.03665».cappedSupportRadius`,
  `Papers.«arxiv-2403.03665».min_localizedSupportRadius_rMax`,
  `Papers.«arxiv-2403.03665».alg1_line18_max_erratum_counterexample`,
  `Papers.«arxiv-2403.03665».localOwnedSrc`,
  `Papers.«arxiv-2403.03665».localOwnedDst`, `Papers.«arxiv-2403.03665».mpiRecvSrc`,
  `Papers.«arxiv-2403.03665».mem_mpiRecvSrc_iff`,
  `Papers.«arxiv-2403.03665».mem_mpiRecvSrc_iff_of_local_subset`,
  `Papers.«arxiv-2403.03665».mpiRecvDst`,
  `Papers.«arxiv-2403.03665».mem_mpiRecvDst_iff`, `Papers.«arxiv-2403.03665».parallelInterpMatrix`,
  `Papers.«arxiv-2403.03665».parallelEvalMatrix`, `Papers.«arxiv-2403.03665».HasHaloContainment`,
  `Papers.«arxiv-2403.03665».hasHaloContainment_of_inflate`,
  `Papers.«arxiv-2403.03665».parallelInterpMatrix_eq_rbfInterpMatrix`,
  `Papers.«arxiv-2403.03665».parallelEvalMatrix_eq_rbfEvalMatrix`,
  `Papers.«arxiv-2403.03665».mthNearestDist_mpiRecvSrc_eq_univ`,
  `Papers.«arxiv-2403.03665».alg1_tight_coarse_box_erratum_counterexample`,
  `Papers.«arxiv-2403.03665».exists_nontrivial_hasHaloContainment_separation`.
* **End-to-end `RL-RBF-G` vs `RL-RBF` synthesis on `slitToroidDomain` and small-$h$ coincidence**
  (in `namespace Papers.«arxiv-2403.03665»`):
  `extWendlandRBF_geodesicDistToSrc_eq_euclideanDistToSrc_of_small_support`,
  `rlrbfg_eq_rlrbf_of_small_support`,
  `slitToroid_atan2_rlrbfg_exact_vs_rlrbf_oscillation`.

## Source correspondence

`paper-rbf-geodesic.tex`:
* Section 3.1 (`\label{sec:algorithms}`, lines 198–261) and Algorithm 1
  (`\label{alg:rbf-matrix-assembly}`, lines 208–261):
  * Recursive half-splitting coarse representation $B_r \supset X_r^{\mathrm{src}}$ (line 202):
    `AxisAlignedBox`, `AxisAlignedBox.splitLower`, `AxisAlignedBox.splitUpper`,
    `AxisAlignedBox.toSet_eq_splitLower_union_splitUpper`, `coarseBoxUnion`, `refineCoarseBoxes`,
    `subset_coarseBoxUnion_refineCoarseBoxes`, `subset_coarseBoxUnion_foldl_refineCoarseBoxes`.
  * MPI point-to-point exchange lines 4–14 (lines 223–233) with independent source/destination
    partitions (line 204): `localOwnedSrc`, `localOwnedDst`, `mpiRecvSrc`,
    `mem_mpiRecvSrc_iff_of_local_subset`, `mpiRecvDst`, `mem_mpiRecvDst_iff`.
  * Support radius cap line 18 (line 239) and Section 3.2 (lines 263–268):
    `alg1LiteralRadius`, `cappedSupportRadius`, `alg1_line18_max_erratum_counterexample`,
    `mthNearestDist_mpiRecvSrc_eq_univ`.
  * Column assembly lines 20–34 (lines 242–259): `parallelInterpMatrix`, `parallelEvalMatrix`,
    `HasHaloContainment`, `hasHaloContainment_of_inflate`,
    `parallelInterpMatrix_eq_rbfInterpMatrix`, `parallelEvalMatrix_eq_rbfEvalMatrix`.
* Section 3.3 (Eqs. (10)–(14), lines 269–286): `centeredBox`, `lt_dist_of_notMem_centeredBox`,
  `le_dist_of_notMem_centeredBox`, `lt_discreteGeodesicDist_of_notMem_centeredBox`,
  `le_discreteGeodesicDist_of_notMem_centeredBox`, `thresholdedDist_eq_top_of_notMem_centeredBox`,
  `extWendlandRBF_thresholdedDist_eq_zero_of_notMem_centeredBox`.
* Section 4.1 (`\label{sec:ring}`, lines 377–394, Figure 2(c)–(d)) and Section 4.1.1
  (`\label{sec:convergence}`, lines 422–442, Figure 3):
  `slitToroid_atan2_rlrbfg_exact_vs_rlrbf_oscillation`,
  `extWendlandRBF_geodesicDistToSrc_eq_euclideanDistToSrc_of_small_support`,
  `rlrbfg_eq_rlrbf_of_small_support`.

## Formalization notes

* **Note 3a (`paper-rbf-geodesic.tex`, Algorithm 1 line 18, line 239)**: Line 18 prints
  $r_j \gets \max\{\alpha\,g_h(x_j^{\mathrm{src}}, z), r_{\max}\}$ using $\max$ in place of $\min$.
  Taking $\max$ forces $r_j \ge r_{\max}$ universally, contradicting Section 3.2 (line 267) and
  Section 3.4 (line 302) where $r_{\max}$ is the maximum RBF support radius, and preventing $r_j$
  from shrinking under mesh refinement (Section 4.1.1, line 438). Certified in
  `alg1_line18_max_erratum_counterexample` and repaired by `cappedSupportRadius` ($\min$).
* **Note 3b (`paper-rbf-geodesic.tex`, Section 3.1 line 202 & Algorithm 1 lines 1–14,
  lines 219–233)**: Requiring only $X_r^{\mathrm{src}} \subseteq B_r$ without halo inflation omits
  off-rank points outside $B_r$ that lie strictly within the active support radius $r_j$ of a point
  $x_j^{\mathrm{src}} \in X_r^{\mathrm{src}}$, zeroing nonzero off-rank entries in column $j$ of
  both $\Phi_{\mathrm{int}}$ and $\Phi_{\mathrm{eval}}$. Certified in
  `alg1_tight_coarse_box_erratum_counterexample` and repaired by `HasHaloContainment`
  (`hasHaloContainment_of_inflate`). Documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2403_03665

open scoped Matrix

/-! ### 1. Axis-Aligned Bounding Boxes, Half-Splitting Coarse Unions, and Exterior Exclusion -/

/-- Axis-aligned bounding box in `EuclideanSpace ℝ (Fin n)` specified by coordinatewise lower and
upper endpoint vectors `lower, upper : Fin n → ℝ`. -/
@[ext] structure AxisAlignedBox (n : ℕ) where
  /-- Coordinatewise lower bound of the box. -/
  lower : Fin n → ℝ
  /-- Coordinatewise upper bound of the box. -/
  upper : Fin n → ℝ

section BoundingBoxes

variable {n : ℕ}

/-- Closed rectangular subset `{x | ∀ k, b.lower k ≤ x k ∧ x k ≤ b.upper k}` of
`EuclideanSpace ℝ (Fin n)` represented by `b : AxisAlignedBox n`. -/
def AxisAlignedBox.toSet (b : AxisAlignedBox n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ k : Fin n, b.lower k ≤ x k ∧ x k ≤ b.upper k}

theorem AxisAlignedBox.toSet_def (b : AxisAlignedBox n) :
    b.toSet = {x | ∀ k : Fin n, b.lower k ≤ x k ∧ x k ≤ b.upper k} := rfl

@[simp, grind =] theorem AxisAlignedBox.mem_toSet_iff {b : AxisAlignedBox n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ b.toSet ↔ ∀ k : Fin n, b.lower k ≤ x k ∧ x k ≤ b.upper k := Iff.rfl

/-- Coordinatewise well-formedness predicate `∀ k, b.lower k ≤ b.upper k` for `AxisAlignedBox n`. -/
def AxisAlignedBox.IsWellFormed (b : AxisAlignedBox n) : Prop :=
  ∀ k : Fin n, b.lower k ≤ b.upper k

theorem AxisAlignedBox.isWellFormed_def (b : AxisAlignedBox n) :
    b.IsWellFormed = ∀ k : Fin n, b.lower k ≤ b.upper k := rfl

@[simp, grind =] theorem AxisAlignedBox.isWellFormed_iff {b : AxisAlignedBox n} :
    b.IsWellFormed ↔ ∀ k : Fin n, b.lower k ≤ b.upper k := Iff.rfl

/-- An axis-aligned box encloses at least one point iff it is coordinatewise well-formed. -/
theorem AxisAlignedBox.nonempty_toSet_iff_isWellFormed {b : AxisAlignedBox n} :
    b.toSet.Nonempty ↔ b.IsWellFormed :=
  ⟨fun ⟨_, hx⟩ k ↦ (hx k).1.trans (hx k).2,
    fun h ↦ ⟨WithLp.toLp 2 b.lower, fun k ↦ ⟨le_rfl, h k⟩⟩⟩

/-- Lower sub-box obtained by splitting `b` in half at `(b.lower k + b.upper k) / 2` along `k`. -/
noncomputable def AxisAlignedBox.splitLower (b : AxisAlignedBox n) (k : Fin n) : AxisAlignedBox n :=
  ⟨b.lower, fun i ↦ if i = k then (b.lower k + b.upper k) / 2 else b.upper i⟩

theorem AxisAlignedBox.splitLower_def (b : AxisAlignedBox n) (k : Fin n) :
    b.splitLower k =
      ⟨b.lower, fun i ↦ if i = k then (b.lower k + b.upper k) / 2 else b.upper i⟩ := rfl

@[simp, grind =] theorem AxisAlignedBox.splitLower_lower (b : AxisAlignedBox n) (k i : Fin n) :
    (b.splitLower k).lower i = b.lower i := rfl

@[simp, grind =] theorem AxisAlignedBox.splitLower_upper (b : AxisAlignedBox n) (k i : Fin n) :
    (b.splitLower k).upper i = if i = k then (b.lower k + b.upper k) / 2 else b.upper i := rfl

/-- Upper sub-box obtained by splitting `b` in half at `(b.lower k + b.upper k) / 2` along `k`. -/
noncomputable def AxisAlignedBox.splitUpper (b : AxisAlignedBox n) (k : Fin n) : AxisAlignedBox n :=
  ⟨fun i ↦ if i = k then (b.lower k + b.upper k) / 2 else b.lower i, b.upper⟩

theorem AxisAlignedBox.splitUpper_def (b : AxisAlignedBox n) (k : Fin n) :
    b.splitUpper k =
      ⟨fun i ↦ if i = k then (b.lower k + b.upper k) / 2 else b.lower i, b.upper⟩ := rfl

@[simp, grind =] theorem AxisAlignedBox.splitUpper_lower (b : AxisAlignedBox n) (k i : Fin n) :
    (b.splitUpper k).lower i = if i = k then (b.lower k + b.upper k) / 2 else b.lower i := rfl

@[simp, grind =] theorem AxisAlignedBox.splitUpper_upper (b : AxisAlignedBox n) (k i : Fin n) :
    (b.splitUpper k).upper i = b.upper i := rfl

/-- Coordinate midpoint splitting preserves `AxisAlignedBox.IsWellFormed` on both child boxes. -/
theorem AxisAlignedBox.IsWellFormed.split {b : AxisAlignedBox n} (hb : b.IsWellFormed) (k : Fin n) :
    (b.splitLower k).IsWellFormed ∧ (b.splitUpper k).IsWellFormed := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [splitLower_lower, splitLower_upper]
    by_cases hik : i = k <;> simp only [hik, ↓reduceIte]
    · linarith [hb k]
    · exact hb i
  · rw [splitUpper_lower, splitUpper_upper]
    by_cases hik : i = k <;> simp only [hik, ↓reduceIte]
    · linarith [hb k]
    · exact hb i

/-- Exact set decomposition of any `AxisAlignedBox n` into its lower and upper half-splits. -/
theorem AxisAlignedBox.toSet_eq_splitLower_union_splitUpper (b : AxisAlignedBox n) (k : Fin n) :
    b.toSet = (b.splitLower k).toSet ∪ (b.splitUpper k).toSet := by
  ext x
  simp only [Set.mem_union, mem_toSet_iff, splitLower_lower, splitLower_upper,
    splitUpper_lower, splitUpper_upper]
  refine ⟨fun hx ↦ ?_, fun hx i ↦ ?_⟩
  · rcases le_total (x k) ((b.lower k + b.upper k) / 2) with hle | hge
    · refine Or.inl fun i ↦ ⟨(hx i).1, ?_⟩
      by_cases hik : i = k <;> simp only [hik, ↓reduceIte]; exacts [hle, (hx i).2]
    · refine Or.inr fun i ↦ ⟨?_, (hx i).2⟩
      by_cases hik : i = k <;> simp only [hik, ↓reduceIte]; exacts [hge, (hx i).1]
  · rcases hx with hlow | hupp
    · have hi := hlow i
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte] at hi; exact ⟨hi.1, by linarith [hi.1, hi.2]⟩
      · simpa only [hik, ↓reduceIte] using hi
    · have hi := hupp i
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte] at hi; exact ⟨by linarith [hi.1, hi.2], hi.2⟩
      · simpa only [hik, ↓reduceIte] using hi

/-- Coarse bounding region `⋃ b ∈ boxes, b.toSet` formed by a list of axis-aligned boxes. -/
def coarseBoxUnion (boxes : List (AxisAlignedBox n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ b ∈ boxes, b.toSet

theorem coarseBoxUnion_def (boxes : List (AxisAlignedBox n)) :
    coarseBoxUnion boxes = ⋃ b ∈ boxes, b.toSet := rfl

@[simp, grind =] theorem mem_coarseBoxUnion_iff {boxes : List (AxisAlignedBox n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coarseBoxUnion boxes ↔ ∃ b ∈ boxes, x ∈ b.toSet := by simp [coarseBoxUnion]

@[simp, grind =] theorem coarseBoxUnion_nil :
    coarseBoxUnion ([] : List (AxisAlignedBox n)) = ∅ := by simp [coarseBoxUnion]

@[simp, grind =] theorem coarseBoxUnion_cons (b : AxisAlignedBox n)
    (boxes : List (AxisAlignedBox n)) :
    coarseBoxUnion (b :: boxes) = b.toSet ∪ coarseBoxUnion boxes := by ext x; simp [coarseBoxUnion]

@[simp, grind =] theorem coarseBoxUnion_append (bs₁ bs₂ : List (AxisAlignedBox n)) :
    coarseBoxUnion (bs₁ ++ bs₂) = coarseBoxUnion bs₁ ∪ coarseBoxUnion bs₂ := by
  ext x; simp [coarseBoxUnion, or_and_right, exists_or]

/-- Pruning sub-boxes disjoint from a local point set `X` preserves `X ⊆ coarseBoxUnion boxes`. -/
theorem subset_coarseBoxUnion_filter_of_subset {X : Set (EuclideanSpace ℝ (Fin n))}
    {boxes : List (AxisAlignedBox n)} {keep : AxisAlignedBox n → Bool}
    (hcov : X ⊆ coarseBoxUnion boxes)
    (hkeep : ∀ b ∈ boxes, (X ∩ b.toSet).Nonempty → keep b = true) :
    X ⊆ coarseBoxUnion (boxes.filter keep) := fun x hx ↦ by
  obtain ⟨b, hb_mem, hxb⟩ := mem_coarseBoxUnion_iff.mp (hcov hx)
  exact mem_coarseBoxUnion_iff.mpr
    ⟨b, List.mem_filter.mpr ⟨hb_mem, hkeep b hb_mem ⟨x, hx, hxb⟩⟩, hxb⟩

/-- One-step recursive coordinate half-splitting and pruning of sub-boxes disjoint from `X`. -/
noncomputable def refineCoarseBoxes (X : Set (EuclideanSpace ℝ (Fin n))) (k : Fin n)
    (boxes : List (AxisAlignedBox n)) : List (AxisAlignedBox n) :=
  (boxes.flatMap fun b ↦ [b.splitLower k, b.splitUpper k]).filter fun b ↦
    @decide (X ∩ b.toSet).Nonempty (Classical.propDecidable _)

theorem refineCoarseBoxes_def (X : Set (EuclideanSpace ℝ (Fin n))) (k : Fin n)
    (boxes : List (AxisAlignedBox n)) :
    refineCoarseBoxes X k boxes =
      (boxes.flatMap fun b ↦ [b.splitLower k, b.splitUpper k]).filter fun b ↦
        @decide (X ∩ b.toSet).Nonempty (Classical.propDecidable _) := rfl

/-- Refining and pruning shrinks the enclosing union while retaining only boxes meeting `X`. -/
theorem coarseBoxUnion_refineCoarseBoxes_subset (X : Set (EuclideanSpace ℝ (Fin n)))
    (k : Fin n) (boxes : List (AxisAlignedBox n)) :
    coarseBoxUnion (refineCoarseBoxes X k boxes) ⊆ coarseBoxUnion boxes ∧
      ∀ b ∈ refineCoarseBoxes X k boxes, (X ∩ b.toSet).Nonempty := by
  refine ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨c, hc, hxc⟩ := mem_coarseBoxUnion_iff.mp hx
    rw [refineCoarseBoxes_def, List.mem_filter, List.mem_flatMap] at hc
    obtain ⟨⟨b, hb, hcb⟩, -⟩ := hc
    refine mem_coarseBoxUnion_iff.mpr ⟨b, hb, ?_⟩
    rw [b.toSet_eq_splitLower_union_splitUpper k]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb
    exact hcb.elim (fun h ↦ Or.inl (h ▸ hxc)) (fun h ↦ Or.inr (h ▸ hxc))
  · rw [refineCoarseBoxes_def, List.mem_filter] at hb
    exact @of_decide_eq_true (X ∩ b.toSet).Nonempty (Classical.propDecidable _) hb.2

/-- Splitting all boxes in half along `k` and pruning empty sub-boxes preserves `X ⊆ ...`. -/
theorem subset_coarseBoxUnion_refineCoarseBoxes {X : Set (EuclideanSpace ℝ (Fin n))}
    {boxes : List (AxisAlignedBox n)} (k : Fin n) (hcov : X ⊆ coarseBoxUnion boxes) :
    X ⊆ coarseBoxUnion (refineCoarseBoxes X k boxes) := by
  rw [refineCoarseBoxes_def]
  refine subset_coarseBoxUnion_filter_of_subset (fun x hx ↦ ?_) fun b _ hne ↦
    @decide_eq_true _ (Classical.propDecidable _) hne
  obtain ⟨b, hb, hxb⟩ := mem_coarseBoxUnion_iff.mp (hcov hx)
  rw [b.toSet_eq_splitLower_union_splitUpper k] at hxb
  rcases hxb with hlow | hupp
  · exact mem_coarseBoxUnion_iff.mpr ⟨b.splitLower k, List.mem_flatMap.mpr ⟨b, hb, by simp⟩, hlow⟩
  · exact mem_coarseBoxUnion_iff.mpr ⟨b.splitUpper k, List.mem_flatMap.mpr ⟨b, hb, by simp⟩, hupp⟩

/-- Iterating coordinate half-splitting and empty-box pruning along any `ks : List (Fin n)` from an
initial bounding box `rootBox` containing `X` preserves coverage. -/
theorem subset_coarseBoxUnion_foldl_refineCoarseBoxes {X : Set (EuclideanSpace ℝ (Fin n))}
    {rootBox : AxisAlignedBox n} (ks : List (Fin n)) (hroot : X ⊆ rootBox.toSet) :
    X ⊆ coarseBoxUnion (ks.foldl (fun bs k ↦ refineCoarseBoxes X k bs) [rootBox]) := by
  suffices ∀ bs : List (AxisAlignedBox n), X ⊆ coarseBoxUnion bs →
      X ⊆ coarseBoxUnion (ks.foldl (fun acc k ↦ refineCoarseBoxes X k acc) bs) from
    this [rootBox] (by simpa only [coarseBoxUnion_cons, coarseBoxUnion_nil, Set.union_empty])
  induction ks with
  | nil => exact fun _ hbs ↦ hbs
  | cons k ks ih =>
    exact fun bs hbs ↦ ih (refineCoarseBoxes X k bs) (subset_coarseBoxUnion_refineCoarseBoxes k hbs)

/-- Axis-aligned box centered at `center` with coordinatewise half-width `halfWidth`. -/
def centeredBox (center : EuclideanSpace ℝ (Fin n)) (halfWidth : ℝ) : AxisAlignedBox n :=
  ⟨fun k ↦ center k - halfWidth, fun k ↦ center k + halfWidth⟩

theorem centeredBox_def (center : EuclideanSpace ℝ (Fin n)) (halfWidth : ℝ) :
    centeredBox center halfWidth = ⟨fun k ↦ center k - halfWidth, fun k ↦ center k + halfWidth⟩ :=
  rfl

/-- Point `y` lies in `(centeredBox x w).toSet` iff `|x k - y k| ≤ w` for every `k : Fin n`. -/
@[simp high, grind =] theorem mem_centeredBox_toSet_iff {x y : EuclideanSpace ℝ (Fin n)} {w : ℝ} :
    y ∈ (centeredBox x w).toSet ↔ ∀ k : Fin n, |x k - y k| ≤ w := by
  rw [AxisAlignedBox.mem_toSet_iff, centeredBox_def]
  refine forall_congr' fun k ↦ ?_
  rw [abs_le]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For `0 ≤ w`, the center `x` belongs to `(centeredBox x w).toSet`. -/
theorem self_mem_centeredBox_toSet (x : EuclideanSpace ℝ (Fin n)) {w : ℝ} (hw : 0 ≤ w) :
    x ∈ (centeredBox x w).toSet :=
  mem_centeredBox_toSet_iff.mpr fun _ ↦ by simpa only [sub_self, abs_zero] using hw

/-- At half-width `0`, `(centeredBox x 0).toSet` is the singleton `{x}`. -/
theorem centeredBox_zero_toSet (x : EuclideanSpace ℝ (Fin n)) :
    (centeredBox x 0).toSet = {x} := by
  ext y
  rw [mem_centeredBox_toSet_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h _ ↦ by simp [h]⟩
  ext k
  linarith [abs_nonneg (x k - y k), h k, neg_abs_le (x k - y k), le_abs_self (x k - y k)]

/-- Uniform outward inflation of an `AxisAlignedBox n` by padding margin `pad : ℝ`. -/
def AxisAlignedBox.inflate (b : AxisAlignedBox n) (pad : ℝ) : AxisAlignedBox n :=
  ⟨fun k ↦ b.lower k - pad, fun k ↦ b.upper k + pad⟩

theorem AxisAlignedBox.inflate_def (b : AxisAlignedBox n) (pad : ℝ) :
    b.inflate pad = ⟨fun k ↦ b.lower k - pad, fun k ↦ b.upper k + pad⟩ := rfl

@[simp, grind =] theorem AxisAlignedBox.inflate_lower (b : AxisAlignedBox n) (pad : ℝ) (k : Fin n) :
    (b.inflate pad).lower k = b.lower k - pad := rfl

@[simp, grind =] theorem AxisAlignedBox.inflate_upper (b : AxisAlignedBox n) (pad : ℝ) (k : Fin n) :
    (b.inflate pad).upper k = b.upper k + pad := rfl

/-- If `x ∈ b.toSet` and `w ≤ pad`, then `(centeredBox x w).toSet ⊆ (b.inflate pad).toSet`. -/
theorem mem_inflate_of_mem_centeredBox {b : AxisAlignedBox n} {x : EuclideanSpace ℝ (Fin n)}
    {w pad : ℝ} (hx : x ∈ b.toSet) (hw : w ≤ pad) :
    (centeredBox x w).toSet ⊆ (b.inflate pad).toSet := by
  intro y hy
  rw [mem_centeredBox_toSet_iff] at hy
  rw [AxisAlignedBox.mem_toSet_iff] at hx ⊢
  intro k
  have hk := abs_le.mp (hy k)
  have hxk := hx k
  rw [AxisAlignedBox.inflate_lower, AxisAlignedBox.inflate_upper]
  exact ⟨by linarith, by linarith⟩

/-! ### 1B. Exterior Exclusion Inequalities and Unconditional Kernel Vanishing -/

/-- Every coordinate difference `|x k - y k|` on `EuclideanSpace ℝ (Fin n)` is `≤ dist x y`. -/
theorem abs_sub_apply_le_dist (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |x k - y k| ≤ dist x y := by
  have hsq : |x k - y k| ^ 2 ≤ dist x y ^ 2 := by
    rw [sq_abs, dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    have hterm : (x k - y k) ^ 2 = ‖(x - y) k‖ ^ 2 := by
      change (x k - y k) ^ 2 = |x k - y k| ^ 2; rw [sq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(x - y) i‖) (Finset.mem_univ k)
  exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2

/-- The closed Euclidean ball `Metric.closedBall x w` is contained in `(centeredBox x w).toSet`. -/
theorem closedBall_subset_centeredBox (x : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Metric.closedBall x w ⊆ (centeredBox x w).toSet := fun y hy ↦ by
  rw [Metric.mem_closedBall, dist_comm] at hy
  exact mem_centeredBox_toSet_iff.mpr fun k ↦ (abs_sub_apply_le_dist x y k).trans hy

/-- Strict exterior Euclidean lower bound: any `y ∉ (centeredBox x w).toSet` satisfies `w < dist`.
-/
theorem lt_dist_of_notMem_centeredBox {x y : EuclideanSpace ℝ (Fin n)} {w : ℝ}
    (hy : y ∉ (centeredBox x w).toSet) : w < dist x y := by
  by_contra hle
  push Not at hle
  exact hy (closedBall_subset_centeredBox x w (by rwa [Metric.mem_closedBall, dist_comm]))

/-- Non-strict exterior Euclidean lower bound: `y ∉ (centeredBox x w).toSet → w ≤ dist x y`. -/
theorem le_dist_of_notMem_centeredBox {x y : EuclideanSpace ℝ (Fin n)} {w : ℝ}
    (hy : y ∉ (centeredBox x w).toSet) : w ≤ dist x y :=
  (lt_dist_of_notMem_centeredBox hy).le

/-- Strict discrete geodesic exclusion outside `centeredBox x (R + 2 * hMaxSrc)` under
nearest-vertex proximity `≤ hMaxSrc`. -/
theorem lt_discreteGeodesicDist_of_notMem_centeredBox {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    {x y : EuclideanSpace ℝ (Fin n)} {R hMaxSrc : ℝ}
    (hx : dist x (pos (closestMeshVertex pos x)) ≤ hMaxSrc)
    (hy : dist y (pos (closestMeshVertex pos y)) ≤ hMaxSrc)
    (hnot : y ∉ (centeredBox x (R + 2 * hMaxSrc)).toSet) :
    (R : WithTop ℝ) < discreteGeodesicDist G pos x y :=
  coe_lt_discreteGeodesicDist_of_add_two_mul_lt_dist G pos
    ⟨closestMeshVertex pos x, hx⟩ ⟨closestMeshVertex pos y, hy⟩ (lt_dist_of_notMem_centeredBox hnot)

/-- Non-strict discrete geodesic exclusion outside `centeredBox x (R + 2 * hMaxSrc)` under
nearest-vertex proximity `≤ hMaxSrc`. -/
theorem le_discreteGeodesicDist_of_notMem_centeredBox {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    {x y : EuclideanSpace ℝ (Fin n)} {R hMaxSrc : ℝ}
    (hx : dist x (pos (closestMeshVertex pos x)) ≤ hMaxSrc)
    (hy : dist y (pos (closestMeshVertex pos y)) ≤ hMaxSrc)
    (hnot : y ∉ (centeredBox x (R + 2 * hMaxSrc)).toSet) :
    (R : WithTop ℝ) ≤ discreteGeodesicDist G pos x y :=
  (lt_discreteGeodesicDist_of_notMem_centeredBox G pos hx hy hnot).le

/-- Thresholded geodesic distance cutoff `thresholdedDist G pos β hMax x y R = ⊤` outside
`centeredBox x (R + 2 * hMaxSrc)` under nearest-vertex proximity `≤ hMaxSrc`. -/
theorem thresholdedDist_eq_top_of_notMem_centeredBox {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n)) (β hMax : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} {R hMaxSrc : ℝ}
    (hx : dist x (pos (closestMeshVertex pos x)) ≤ hMaxSrc)
    (hy : dist y (pos (closestMeshVertex pos y)) ≤ hMaxSrc)
    (hnot : y ∉ (centeredBox x (R + 2 * hMaxSrc)).toSet) :
    thresholdedDist G pos β hMax x y R = ⊤ :=
  thresholdedDist_of_gt G pos β hMax
    (lt_discreteGeodesicDist_of_notMem_centeredBox G pos hx hy hnot)

/-- **Unconditional Wendland RBF kernel vanishing outside `centeredBox x (R + 2 * hMaxSrc)`**:
whenever `0 < R`, `0 ≤ hMaxSrc`, and `0 ≤ β * hMax`, for *every* ambient point
`y ∉ (centeredBox x (R + 2 * hMaxSrc)).toSet` (without any mesh-proximity hypothesis),
`extWendlandRBF (thresholdedDist G pos β hMax y x R) R = 0`. -/
theorem extWendlandRBF_thresholdedDist_eq_zero_of_notMem_centeredBox
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    {β hMax R hMaxSrc : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hR : 0 < R) (hhSrc : 0 ≤ hMaxSrc) (hb : 0 ≤ β * hMax)
    (hnot : y ∉ (centeredBox x (R + 2 * hMaxSrc)).toSet) :
    extWendlandRBF (thresholdedDist G pos β hMax y x R) R = 0 := by
  have hdist : R ≤ dist y x := by
    rw [dist_comm]
    exact (by linarith : R ≤ R + 2 * hMaxSrc).trans (le_dist_of_notMem_centeredBox hnot)
  exact extWendlandRBF_eq_zero_of_le hR (coe_le_thresholdedDist_of_le_dist G pos hb hdist)

end BoundingBoxes

/-- Nontrivial positive and negative separation witness for `AxisAlignedBox.IsWellFormed` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_isWellFormed_separation :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∃ b : AxisAlignedBox 2, b.IsWellFormed ∧ b.toSet.Nonempty) ∧
      (∃ b : AxisAlignedBox 2, ¬ b.IsWellFormed ∧ b.toSet = ∅) := by
  refine ⟨inferInstance, ⟨⟨fun _ ↦ 0, fun _ ↦ 1⟩, ?_⟩, ⟨⟨fun _ ↦ 1, fun _ ↦ 0⟩, ?_⟩⟩
  · have hwf : (⟨fun _ ↦ 0, fun _ ↦ 1⟩ : AxisAlignedBox 2).IsWellFormed := fun _ ↦ zero_le_one
    exact ⟨hwf, AxisAlignedBox.nonempty_toSet_iff_isWellFormed.mpr hwf⟩
  · have hnwf : ¬ (⟨fun _ ↦ 1, fun _ ↦ 0⟩ : AxisAlignedBox 2).IsWellFormed := fun h ↦ by
      have h0 := h 0; norm_num at h0
    exact ⟨hnwf, Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      hnwf (AxisAlignedBox.nonempty_toSet_iff_isWellFormed.mp hne)⟩

/-! ### 2. MPI Parallel Matrix Assembly, Errata 3a & 3b, and `HasHaloContainment` Exactness -/

section Erratum3a

/-- Literal support-radius formula `max (α * dM) rMax` using `max` in place of `min`. -/
def alg1LiteralRadius (α dM rMax : ℝ) : ℝ := max (α * dM) rMax

theorem alg1LiteralRadius_def (α dM rMax : ℝ) : alg1LiteralRadius α dM rMax = max (α * dM) rMax :=
  rfl

/-- `alg1LiteralRadius α dM rMax` is bounded *below* by `rMax` for all `α` and `dM`. -/
theorem le_alg1LiteralRadius_right (α dM rMax : ℝ) : rMax ≤ alg1LiteralRadius α dM rMax :=
  le_max_right (α * dM) rMax

/-- Repaired capped localized support radius `min (α * dM) rMax`, enforcing the maximum support
radius cap `rMax` while preserving linear shrinkage `α * dM` as `dM → 0⁺`. -/
def cappedSupportRadius (α dM rMax : ℝ) : ℝ := min (α * dM) rMax

theorem cappedSupportRadius_def (α dM rMax : ℝ) :
    cappedSupportRadius α dM rMax = min (α * dM) rMax := rfl

@[simp] theorem cappedSupportRadius_le_rMax (α dM rMax : ℝ) :
    cappedSupportRadius α dM rMax ≤ rMax := min_le_right (α * dM) rMax

/-- Below the cap (`α * dM ≤ rMax`), `cappedSupportRadius α dM rMax` equals `α * dM`. -/
theorem cappedSupportRadius_eq_mul_of_le {α dM rMax : ℝ} (hle : α * dM ≤ rMax) :
    cappedSupportRadius α dM rMax = α * dM := min_eq_left hle

/-- Strict positivity of `cappedSupportRadius α dM rMax` when `0 < α`, `0 < dM`, and `0 < rMax`. -/
theorem cappedSupportRadius_pos {α dM rMax : ℝ} (hα : 0 < α) (hdM : 0 < dM) (hrMax : 0 < rMax) :
    0 < cappedSupportRadius α dM rMax := lt_min (mul_pos hα hdM) hrMax

/-- Bridge between `localizedSupportRadius` and `cappedSupportRadius`. -/
theorem min_localizedSupportRadius_rMax {β : Type*}
    (S : Finset β) (d : β → WithTop ℝ) (α rMax : ℝ) (M : ℕ) :
    min (localizedSupportRadius S d α rMax M) rMax =
      match mthNearestDist S d M with
      | ⊤ => rMax
      | (t : ℝ) => cappedSupportRadius α t rMax := by
  rw [localizedSupportRadius_def]
  cases mthNearestDist S d M with
  | top => exact min_self rMax
  | coe t => dsimp only; rw [scaledSupportRadius_def, cappedSupportRadius_def]

/-- **Compiling counterexample and repair summary for `max` vs `min` support-radius capping**:
1. At `α = 2`, `dM = 3`, `rMax = 4`, `alg1LiteralRadius 2 3 4 = 6 > 4`, exceeding `rMax`.
2. For all `α, dM, rMax : ℝ`, `rMax ≤ alg1LiteralRadius α dM rMax`, so `alg1LiteralRadius` never
   shrinks below `rMax` even as `dM → 0⁺`.
3. By contrast, `cappedSupportRadius` satisfies `≤ rMax` universally, is strictly positive on
   positive inputs, equals `α * dM` whenever `α * dM ≤ rMax`, and converges to `0` as `dM → 0⁺`. -/
theorem alg1_line18_max_erratum_counterexample :
    (alg1LiteralRadius 2 3 4 = 6 ∧ (4 : ℝ) < alg1LiteralRadius 2 3 4) ∧
    (∀ α dM rMax : ℝ, rMax ≤ alg1LiteralRadius α dM rMax) ∧
    (∀ α dM rMax : ℝ, cappedSupportRadius α dM rMax ≤ rMax) ∧
    (∀ {α dM rMax : ℝ}, 0 < α → 0 < dM → 0 < rMax → 0 < cappedSupportRadius α dM rMax) ∧
    (∀ {α dM rMax : ℝ}, α * dM ≤ rMax → cappedSupportRadius α dM rMax = α * dM) ∧
    (∀ {α rMax : ℝ}, 0 < α → 0 < rMax →
      Filter.Tendsto (fun dM : ℝ ↦ cappedSupportRadius α dM rMax)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  refine ⟨⟨by rw [alg1LiteralRadius_def]; norm_num, by rw [alg1LiteralRadius_def]; norm_num⟩,
    le_alg1LiteralRadius_right, cappedSupportRadius_le_rMax,
    fun hα hdM hrMax ↦ cappedSupportRadius_pos hα hdM hrMax,
    fun hle ↦ cappedSupportRadius_eq_mul_of_le hle, fun {α rMax} hα hrMax ↦ ?_⟩
  have hev : (fun dM : ℝ ↦ α * dM) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun dM : ℝ ↦ cappedSupportRadius α dM rMax := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hrMax hα)] with dM hdM
    exact (cappedSupportRadius_eq_mul_of_le ((le_div_iff₀' hα).mp hdM.2.le)).symm
  have hc : Continuous (fun dM : ℝ ↦ α * dM) := continuous_const.mul continuous_id
  have hlim : Filter.Tendsto (fun dM : ℝ ↦ α * dM) (nhds 0) (nhds 0) := by
    simpa only [mul_zero] using hc.tendsto (0 : ℝ)
  exact (tendsto_nhdsWithin_of_tendsto_nhds hlim).congr' hev

end Erratum3a

section LocalOwned

/-- Source node indices locally owned by MPI rank `r : Proc` (`X_r^src`). -/
def localOwnedSrc {Proc ιSrc : Type*} [DecidableEq Proc] [Fintype ιSrc]
    (srcOwner : ιSrc → Proc) (r : Proc) : Finset ιSrc :=
  Finset.univ.filter fun i ↦ srcOwner i = r

theorem localOwnedSrc_def {Proc ιSrc : Type*} [DecidableEq Proc] [Fintype ιSrc]
    (srcOwner : ιSrc → Proc) (r : Proc) :
    localOwnedSrc srcOwner r = Finset.univ.filter fun i ↦ srcOwner i = r := rfl

@[simp, grind =] theorem mem_localOwnedSrc_iff {Proc ιSrc : Type*} [DecidableEq Proc] [Fintype ιSrc]
    {srcOwner : ιSrc → Proc} {r : Proc} {i : ιSrc} :
    i ∈ localOwnedSrc srcOwner r ↔ srcOwner i = r := by simp [localOwnedSrc]

/-- Destination node indices locally owned by MPI rank `r : Proc` (`X_r^dst`). -/
def localOwnedDst {Proc ιDst : Type*} [DecidableEq Proc] [Fintype ιDst]
    (dstOwner : ιDst → Proc) (r : Proc) : Finset ιDst :=
  Finset.univ.filter fun i ↦ dstOwner i = r

theorem localOwnedDst_def {Proc ιDst : Type*} [DecidableEq Proc] [Fintype ιDst]
    (dstOwner : ιDst → Proc) (r : Proc) :
    localOwnedDst dstOwner r = Finset.univ.filter fun i ↦ dstOwner i = r := rfl

@[simp, grind =] theorem mem_localOwnedDst_iff {Proc ιDst : Type*} [DecidableEq Proc] [Fintype ιDst]
    {dstOwner : ιDst → Proc} {r : Proc} {i : ιDst} :
    i ∈ localOwnedDst dstOwner r ↔ dstOwner i = r := by simp [localOwnedDst]

/-- Halo-containment condition asserting that for every source node `j`, the centered exclusion
box `centeredBox (xSrc j) (r j + 2 * hMaxSrc)` lies inside `B (srcOwner j)`. -/
def HasHaloContainment {n : ℕ} {Proc ιSrc : Type*}
    (srcOwner : ιSrc → Proc) (xSrc : ιSrc → EuclideanSpace ℝ (Fin n))
    (r : ιSrc → ℝ) (hMaxSrc : ℝ) (B : Proc → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ j : ιSrc, (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ⊆ B (srcOwner j)

theorem hasHaloContainment_def {n : ℕ} {Proc ιSrc : Type*}
    (srcOwner : ιSrc → Proc) (xSrc : ιSrc → EuclideanSpace ℝ (Fin n))
    (r : ιSrc → ℝ) (hMaxSrc : ℝ) (B : Proc → Set (EuclideanSpace ℝ (Fin n))) :
    HasHaloContainment srcOwner xSrc r hMaxSrc B =
      ∀ j : ιSrc, (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ⊆ B (srcOwner j) := rfl

@[simp, grind =] theorem hasHaloContainment_iff {n : ℕ} {Proc ιSrc : Type*}
    {srcOwner : ιSrc → Proc} {xSrc : ιSrc → EuclideanSpace ℝ (Fin n)}
    {r : ιSrc → ℝ} {hMaxSrc : ℝ} {B : Proc → Set (EuclideanSpace ℝ (Fin n))} :
    HasHaloContainment srcOwner xSrc r hMaxSrc B ↔
      ∀ j : ιSrc, (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ⊆ B (srcOwner j) := Iff.rfl

/-- Constructive halo repair: inflating tight rank bounding boxes `b p` by `rMax + 2 * hMaxSrc`
when `∀ j, r j ≤ rMax` guarantees `HasHaloContainment`. -/
theorem hasHaloContainment_of_inflate {n : ℕ} {Proc ιSrc : Type*}
    {srcOwner : ιSrc → Proc} {xSrc : ιSrc → EuclideanSpace ℝ (Fin n)}
    {r : ιSrc → ℝ} {rMax hMaxSrc : ℝ} {b : Proc → AxisAlignedBox n}
    (hown : ∀ j : ιSrc, xSrc j ∈ (b (srcOwner j)).toSet) (hr : ∀ j : ιSrc, r j ≤ rMax) :
    HasHaloContainment srcOwner xSrc r hMaxSrc
      (fun p ↦ ((b p).inflate (rMax + 2 * hMaxSrc)).toSet) :=
  fun j ↦ mem_inflate_of_mem_centeredBox (hown j) (by linarith [hr j])

end LocalOwned

section MPIExchangeSrc

variable {n : ℕ} {Proc ιSrc : Type*} [Fintype Proc] [DecidableEq Proc]
  [Fintype ιSrc] [DecidableEq ιSrc]

/-- Source index set $Y_r^{\mathrm{src}} = Y_{rr}^{\mathrm{src}} \cup \bigcup_{p \ne r}
(X_p^{\mathrm{src}} \cap B_r)$ stored on MPI rank `r` after point-to-point coarse-box exchange. -/
noncomputable def mpiRecvSrc (srcOwner : ιSrc → Proc) (xSrc : ιSrc → EuclideanSpace ℝ (Fin n))
    (B : Proc → Set (EuclideanSpace ℝ (Fin n))) (r : Proc) : Finset ιSrc :=
  localOwnedSrc srcOwner r ∪
    (Finset.univ.erase r).biUnion fun p ↦
      (localOwnedSrc srcOwner p).filter fun i ↦
        @decide (xSrc i ∈ B r) (Classical.propDecidable _)

theorem mpiRecvSrc_def (srcOwner : ιSrc → Proc) (xSrc : ιSrc → EuclideanSpace ℝ (Fin n))
    (B : Proc → Set (EuclideanSpace ℝ (Fin n))) (r : Proc) :
    mpiRecvSrc srcOwner xSrc B r =
      localOwnedSrc srcOwner r ∪
        (Finset.univ.erase r).biUnion fun p ↦
          (localOwnedSrc srcOwner p).filter fun i ↦
            @decide (xSrc i ∈ B r) (Classical.propDecidable _) := rfl

@[simp, grind =] theorem mem_mpiRecvSrc_iff {srcOwner : ιSrc → Proc}
    {xSrc : ιSrc → EuclideanSpace ℝ (Fin n)} {B : Proc → Set (EuclideanSpace ℝ (Fin n))}
    {r : Proc} {i : ιSrc} :
    i ∈ mpiRecvSrc srcOwner xSrc B r ↔ srcOwner i = r ∨ xSrc i ∈ B r := by
  rw [mpiRecvSrc_def, Finset.mem_union, mem_localOwnedSrc_iff, Finset.mem_biUnion]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hown | ⟨p, _, hp⟩
    · exact Or.inl hown
    · rw [Finset.mem_filter] at hp
      exact Or.inr (@of_decide_eq_true (xSrc i ∈ B r) (Classical.propDecidable _) hp.2)
  · by_cases hown : srcOwner i = r
    · exact Or.inl hown
    · refine Or.inr ⟨srcOwner i, Finset.mem_erase.mpr ⟨hown, Finset.mem_univ _⟩, ?_⟩
      rw [Finset.mem_filter, mem_localOwnedSrc_iff]
      exact ⟨rfl, @decide_eq_true _ (Classical.propDecidable _) (h.resolve_left hown)⟩

/-- When `∀ i, srcOwner i = r → xSrc i ∈ B r`, `i ∈ mpiRecvSrc srcOwner xSrc B r` iff
`xSrc i ∈ B r`. -/
theorem mem_mpiRecvSrc_iff_of_local_subset {srcOwner : ιSrc → Proc}
    {xSrc : ιSrc → EuclideanSpace ℝ (Fin n)} {B : Proc → Set (EuclideanSpace ℝ (Fin n))}
    {r : Proc} (hlocal : ∀ i, srcOwner i = r → xSrc i ∈ B r) (i : ιSrc) :
    i ∈ mpiRecvSrc srcOwner xSrc B r ↔ xSrc i ∈ B r := by
  rw [mem_mpiRecvSrc_iff]; exact ⟨fun h ↦ h.elim (hlocal i) id, Or.inr⟩

end MPIExchangeSrc

section MPIExchangeDst

variable {n : ℕ} {Proc ιDst : Type*} [Fintype Proc] [DecidableEq Proc]
  [Fintype ιDst] [DecidableEq ιDst]

/-- Destination index set $Y_r^{\mathrm{dst}} = Y_{rr}^{\mathrm{dst}} \cup \bigcup_{p \ne r}
(X_p^{\mathrm{dst}} \cap B_r)$ stored on MPI rank `r`, with independent `srcOwner` and `dstOwner`.
-/
noncomputable def mpiRecvDst (dstOwner : ιDst → Proc) (xDst : ιDst → EuclideanSpace ℝ (Fin n))
    (B : Proc → Set (EuclideanSpace ℝ (Fin n))) (r : Proc) : Finset ιDst :=
  localOwnedDst dstOwner r ∪
    (Finset.univ.erase r).biUnion fun p ↦
      (localOwnedDst dstOwner p).filter fun i ↦
        @decide (xDst i ∈ B r) (Classical.propDecidable _)

theorem mpiRecvDst_def (dstOwner : ιDst → Proc) (xDst : ιDst → EuclideanSpace ℝ (Fin n))
    (B : Proc → Set (EuclideanSpace ℝ (Fin n))) (r : Proc) :
    mpiRecvDst dstOwner xDst B r =
      localOwnedDst dstOwner r ∪
        (Finset.univ.erase r).biUnion fun p ↦
          (localOwnedDst dstOwner p).filter fun i ↦
            @decide (xDst i ∈ B r) (Classical.propDecidable _) := rfl

@[simp, grind =] theorem mem_mpiRecvDst_iff {dstOwner : ιDst → Proc}
    {xDst : ιDst → EuclideanSpace ℝ (Fin n)} {B : Proc → Set (EuclideanSpace ℝ (Fin n))}
    {r : Proc} {i : ιDst} :
    i ∈ mpiRecvDst dstOwner xDst B r ↔ dstOwner i = r ∨ xDst i ∈ B r :=
  mem_mpiRecvSrc_iff

end MPIExchangeDst

section ParallelEntryHelper

private lemma parallelEntry_eq_extWendlandRBF {n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    {β hMax hMaxSrc rj : ℝ} {xj y : EuclideanSpace ℝ (Fin n)} {P : Prop}
    (hrj : 0 < rj) (hhSrc : 0 ≤ hMaxSrc) (hb : 0 ≤ β * hMax)
    (hP : y ∈ (centeredBox xj (rj + 2 * hMaxSrc)).toSet → P) :
    @ite _ (P ∧ y ∈ (centeredBox xj (rj + 2 * hMaxSrc)).toSet ∧
        discreteGeodesicDist G pos xj y ≤ (rj : WithTop ℝ))
      (Classical.propDecidable _)
      (extWendlandRBF (thresholdedDist G pos β hMax xj y rj) rj) 0 =
      extWendlandRBF (thresholdedDist G pos β hMax y xj rj) rj := by
  rw [thresholdedDist_comm G pos β hMax xj y rj]
  by_cases hy : y ∈ (centeredBox xj (rj + 2 * hMaxSrc)).toSet
  · by_cases hgh : discreteGeodesicDist G pos xj y ≤ (rj : WithTop ℝ)
    · exact ite_eq_left ⟨hP hy, hy, hgh⟩
    · rw [ite_eq_right fun h ↦ hgh h.2.2]
      have hgt : (rj : WithTop ℝ) < discreteGeodesicDist G pos y xj := by
        rw [discreteGeodesicDist_comm]; exact lt_of_not_ge hgh
      rw [thresholdedDist_of_gt G pos β hMax hgt, extWendlandRBF_top]
  · rw [ite_eq_right fun h ↦ hy h.2.1,
      extWendlandRBF_thresholdedDist_eq_zero_of_notMem_centeredBox G pos hrj hhSrc hb hy]

end ParallelEntryHelper

section ParallelInterp

variable {n : ℕ} {V Proc ιSrc : Type*} [Fintype V] [Nonempty V]
  [Fintype Proc] [DecidableEq Proc] [Fintype ιSrc] [DecidableEq ιSrc]

/-- Distributed MPI-assembled RBF interpolation matrix $\Phi_{\mathrm{int}}^{\mathrm{par}}$: each
column `j` is assembled on `r = srcOwner j` by filtering `mpiRecvSrc` with `centeredBox` and
discrete geodesic cutoff `≤ r j`. -/
noncomputable def parallelInterpMatrix (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    (β hMax hMaxSrc : ℝ) (srcOwner : ιSrc → Proc) (xSrc : ιSrc → EuclideanSpace ℝ (Fin n))
    (B : Proc → Set (EuclideanSpace ℝ (Fin n))) (r : ιSrc → ℝ) : Matrix ιSrc ιSrc ℝ :=
  Matrix.of fun i j ↦
    @ite _ (i ∈ mpiRecvSrc srcOwner xSrc B (srcOwner j) ∧
        xSrc i ∈ (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ∧
        discreteGeodesicDist G pos (xSrc j) (xSrc i) ≤ (r j : WithTop ℝ))
      (Classical.propDecidable _)
      (extWendlandRBF (thresholdedDist G pos β hMax (xSrc j) (xSrc i) (r j)) (r j)) 0

theorem parallelInterpMatrix_def (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    (β hMax hMaxSrc : ℝ) (srcOwner : ιSrc → Proc) (xSrc : ιSrc → EuclideanSpace ℝ (Fin n))
    (B : Proc → Set (EuclideanSpace ℝ (Fin n))) (r : ιSrc → ℝ) :
    parallelInterpMatrix G pos β hMax hMaxSrc srcOwner xSrc B r =
      Matrix.of fun i j ↦
        @ite _ (i ∈ mpiRecvSrc srcOwner xSrc B (srcOwner j) ∧
            xSrc i ∈ (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ∧
            discreteGeodesicDist G pos (xSrc j) (xSrc i) ≤ (r j : WithTop ℝ))
          (Classical.propDecidable _)
          (extWendlandRBF (thresholdedDist G pos β hMax (xSrc j) (xSrc i) (r j)) (r j)) 0 := rfl

@[simp, grind =] theorem parallelInterpMatrix_apply (G : SimpleGraph V)
    (pos : V → EuclideanSpace ℝ (Fin n)) (β hMax hMaxSrc : ℝ) (srcOwner : ιSrc → Proc)
    (xSrc : ιSrc → EuclideanSpace ℝ (Fin n)) (B : Proc → Set (EuclideanSpace ℝ (Fin n)))
    (r : ιSrc → ℝ) (i j : ιSrc) :
    parallelInterpMatrix G pos β hMax hMaxSrc srcOwner xSrc B r i j =
      @ite _ (i ∈ mpiRecvSrc srcOwner xSrc B (srcOwner j) ∧
          xSrc i ∈ (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ∧
          discreteGeodesicDist G pos (xSrc j) (xSrc i) ≤ (r j : WithTop ℝ))
        (Classical.propDecidable _)
        (extWendlandRBF (thresholdedDist G pos β hMax (xSrc j) (xSrc i) (r j)) (r j)) 0 := rfl

/-- **Exact MPI parallel interpolation matrix assembly**: under `HasHaloContainment`,
`∀ j, 0 < r j`, `0 ≤ hMaxSrc`, and `0 ≤ β * hMax`, `parallelInterpMatrix` equals
`rbfInterpMatrix` identically. -/
theorem parallelInterpMatrix_eq_rbfInterpMatrix (G : SimpleGraph V)
    (pos : V → EuclideanSpace ℝ (Fin n)) {β hMax hMaxSrc : ℝ} {srcOwner : ιSrc → Proc}
    {xSrc : ιSrc → EuclideanSpace ℝ (Fin n)} {B : Proc → Set (EuclideanSpace ℝ (Fin n))}
    {r : ιSrc → ℝ} (hhalo : HasHaloContainment srcOwner xSrc r hMaxSrc B)
    (hr : ∀ j, 0 < r j) (hhSrc : 0 ≤ hMaxSrc) (hb : 0 ≤ β * hMax) :
    parallelInterpMatrix G pos β hMax hMaxSrc srcOwner xSrc B r =
      rbfInterpMatrix xSrc (geodesicDistToSrc G pos β hMax xSrc r) r := by
  ext i j
  rw [parallelInterpMatrix_apply, rbfInterpMatrix_apply, geodesicDistToSrc_apply]
  exact parallelEntry_eq_extWendlandRBF G pos (hr j) hhSrc hb fun hi ↦
    mem_mpiRecvSrc_iff.mpr (Or.inr (hhalo j hi))

/-- **Rank-local $M$-th nearest-neighbor exactness**: when `(centeredBox (xSrc j) (rMax +
2 * hMaxSrc)).toSet ⊆ B (srcOwner j)`, nearest-vertex proximity `≤ hMaxSrc` holds,
`M < Fintype.card ιSrc`, and the global $M$-th neighbor distance is `≤ rMax`, the local query on
`mpiRecvSrc` equals the global query on `Finset.univ` identically. -/
theorem mthNearestDist_mpiRecvSrc_eq_univ (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    {srcOwner : ιSrc → Proc} {xSrc : ιSrc → EuclideanSpace ℝ (Fin n)}
    {B : Proc → Set (EuclideanSpace ℝ (Fin n))} {rMax hMaxSrc : ℝ} {j : ιSrc} {M : ℕ}
    (hhalo : (centeredBox (xSrc j) (rMax + 2 * hMaxSrc)).toSet ⊆ B (srcOwner j))
    (hprox : ∀ i : ιSrc, dist (xSrc i) (pos (closestMeshVertex pos (xSrc i))) ≤ hMaxSrc)
    (hM : M < Fintype.card ιSrc)
    (hcap : mthNearestDist Finset.univ (fun i ↦ discreteGeodesicDist G pos (xSrc j) (xSrc i)) M ≤
      (rMax : WithTop ℝ)) :
    mthNearestDist (mpiRecvSrc srcOwner xSrc B (srcOwner j))
        (fun i ↦ discreteGeodesicDist G pos (xSrc j) (xSrc i)) M =
      mthNearestDist Finset.univ (fun i ↦ discreteGeodesicDist G pos (xSrc j) (xSrc i)) M := by
  classical
  set d : ιSrc → WithTop ℝ := fun i ↦ discreteGeodesicDist G pos (xSrc j) (xSrc i)
  set Sloc : Finset ιSrc := mpiRecvSrc srcOwner xSrc B (srcOwner j)
  set t : WithTop ℝ := mthNearestDist Finset.univ d M
  refine le_antisymm ?_ (mthNearestDist_anti_set (Finset.subset_univ Sloc) d M)
  have hM_univ : M < (Finset.univ : Finset ιSrc).card := by simpa only [Finset.card_univ] using hM
  have hcnt_univ : M + 1 ≤ (Finset.univ.filter fun i ↦ d i ≤ t).card :=
    (mthNearestDist_le_iff hM_univ t).mp le_rfl
  have hfilt_sub : (Finset.univ.filter fun i ↦ d i ≤ t) ⊆ Sloc.filter fun i ↦ d i ≤ t := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨?_, hi.2⟩
    have hmem_box : xSrc i ∈ (centeredBox (xSrc j) (rMax + 2 * hMaxSrc)).toSet := by
      by_contra hnot
      exact not_lt_of_ge (hi.2.trans hcap)
        (lt_discreteGeodesicDist_of_notMem_centeredBox G pos (hprox j) (hprox i) hnot)
    exact mem_mpiRecvSrc_iff.mpr (Or.inr (hhalo hmem_box))
  have hcnt_loc : M + 1 ≤ (Sloc.filter fun i ↦ d i ≤ t).card :=
    hcnt_univ.trans (Finset.card_le_card hfilt_sub)
  have hM_loc : M < Sloc.card := lt_of_lt_of_le (Nat.lt_succ_self M)
    (hcnt_loc.trans (Finset.card_le_card (Finset.filter_subset _ Sloc)))
  exact (mthNearestDist_le_iff hM_loc t).mpr hcnt_loc

end ParallelInterp

section ParallelEval

variable {n : ℕ} {V Proc ιSrc ιDst : Type*} [Fintype V] [Nonempty V]
  [Fintype Proc] [DecidableEq Proc] [Fintype ιDst] [DecidableEq ιDst]

/-- Distributed MPI-assembled RBF evaluation matrix $\Phi_{\mathrm{eval}}^{\mathrm{par}}$: each
column `j` is assembled on `r = srcOwner j` by filtering `mpiRecvDst` with `centeredBox` and
discrete geodesic cutoff `≤ r j`. -/
noncomputable def parallelEvalMatrix (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    (β hMax hMaxSrc : ℝ) (srcOwner : ιSrc → Proc) (dstOwner : ιDst → Proc)
    (xSrc : ιSrc → EuclideanSpace ℝ (Fin n)) (xDst : ιDst → EuclideanSpace ℝ (Fin n))
    (B : Proc → Set (EuclideanSpace ℝ (Fin n))) (r : ιSrc → ℝ) : Matrix ιDst ιSrc ℝ :=
  Matrix.of fun i j ↦
    @ite _ (i ∈ mpiRecvDst dstOwner xDst B (srcOwner j) ∧
        xDst i ∈ (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ∧
        discreteGeodesicDist G pos (xSrc j) (xDst i) ≤ (r j : WithTop ℝ))
      (Classical.propDecidable _)
      (extWendlandRBF (thresholdedDist G pos β hMax (xSrc j) (xDst i) (r j)) (r j)) 0

theorem parallelEvalMatrix_def (G : SimpleGraph V) (pos : V → EuclideanSpace ℝ (Fin n))
    (β hMax hMaxSrc : ℝ) (srcOwner : ιSrc → Proc) (dstOwner : ιDst → Proc)
    (xSrc : ιSrc → EuclideanSpace ℝ (Fin n)) (xDst : ιDst → EuclideanSpace ℝ (Fin n))
    (B : Proc → Set (EuclideanSpace ℝ (Fin n))) (r : ιSrc → ℝ) :
    parallelEvalMatrix G pos β hMax hMaxSrc srcOwner dstOwner xSrc xDst B r =
      Matrix.of fun i j ↦
        @ite _ (i ∈ mpiRecvDst dstOwner xDst B (srcOwner j) ∧
            xDst i ∈ (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ∧
            discreteGeodesicDist G pos (xSrc j) (xDst i) ≤ (r j : WithTop ℝ))
          (Classical.propDecidable _)
          (extWendlandRBF (thresholdedDist G pos β hMax (xSrc j) (xDst i) (r j)) (r j)) 0 := rfl

@[simp, grind =] theorem parallelEvalMatrix_apply (G : SimpleGraph V)
    (pos : V → EuclideanSpace ℝ (Fin n)) (β hMax hMaxSrc : ℝ) (srcOwner : ιSrc → Proc)
    (dstOwner : ιDst → Proc) (xSrc : ιSrc → EuclideanSpace ℝ (Fin n))
    (xDst : ιDst → EuclideanSpace ℝ (Fin n)) (B : Proc → Set (EuclideanSpace ℝ (Fin n)))
    (r : ιSrc → ℝ) (i : ιDst) (j : ιSrc) :
    parallelEvalMatrix G pos β hMax hMaxSrc srcOwner dstOwner xSrc xDst B r i j =
      @ite _ (i ∈ mpiRecvDst dstOwner xDst B (srcOwner j) ∧
          xDst i ∈ (centeredBox (xSrc j) (r j + 2 * hMaxSrc)).toSet ∧
          discreteGeodesicDist G pos (xSrc j) (xDst i) ≤ (r j : WithTop ℝ))
        (Classical.propDecidable _)
        (extWendlandRBF (thresholdedDist G pos β hMax (xSrc j) (xDst i) (r j)) (r j)) 0 := rfl

/-- **Exact MPI parallel evaluation matrix assembly**: under `HasHaloContainment`, `∀ j, 0 < r j`,
`0 ≤ hMaxSrc`, and `0 ≤ β * hMax`, `parallelEvalMatrix` reproduces `rbfEvalMatrix` identically for
arbitrary independent ownership maps `srcOwner` and `dstOwner`. -/
theorem parallelEvalMatrix_eq_rbfEvalMatrix (G : SimpleGraph V)
    (pos : V → EuclideanSpace ℝ (Fin n)) {β hMax hMaxSrc : ℝ} {srcOwner : ιSrc → Proc}
    (dstOwner : ιDst → Proc) {xSrc : ιSrc → EuclideanSpace ℝ (Fin n)}
    (xDst : ιDst → EuclideanSpace ℝ (Fin n)) {B : Proc → Set (EuclideanSpace ℝ (Fin n))}
    {r : ιSrc → ℝ} (hhalo : HasHaloContainment srcOwner xSrc r hMaxSrc B)
    (hr : ∀ j, 0 < r j) (hhSrc : 0 ≤ hMaxSrc) (hb : 0 ≤ β * hMax) :
    parallelEvalMatrix G pos β hMax hMaxSrc srcOwner dstOwner xSrc xDst B r =
      rbfEvalMatrix xDst (geodesicDistToSrc G pos β hMax xSrc r) r := by
  ext i j
  rw [parallelEvalMatrix_apply, rbfEvalMatrix_apply, geodesicDistToSrc_apply]
  exact parallelEntry_eq_extWendlandRBF G pos (hr j) hhSrc hb fun hi ↦
    mem_mpiRecvDst_iff.mpr (Or.inr (hhalo j hi))

end ParallelEval

section Erratum3bWitnesses

private lemma dist_fin2_pair (a₁ b₁ a₂ b₂ : ℝ) :
    dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a₂, b₂]) =
      √((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private noncomputable def twoRankNodes (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then WithLp.toLp 2 ![0, 0] else WithLp.toLp 2 ![1, 0]

private lemma injective_twoRankNodes : Function.Injective twoRankNodes := by
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
    Fin.forall_fin_two.mpr ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩ <;>
    (have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; norm_num [twoRankNodes] at h0)

private lemma dist_twoRankNodes_zero_one : dist (twoRankNodes 0) (twoRankNodes 1) = 1 := by
  simp only [twoRankNodes, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), dist_fin2_pair]; norm_num

/-- **Compiling counterexample for tight un-inflated coarse bounding boxes**:
On `EuclideanSpace ℝ (Fin 2)` with two MPI ranks `Proc = Fin 2`, source and destination nodes
`xSrc 0 = ![0, 0]` (rank `0`) and `xSrc 1 = ![1, 0]` (rank `1`) on `⊤ : SimpleGraph (Fin 2)`, tight
coarse boxes `B p = {xSrc p}` satisfy `∀ p i, id i = p → xSrc i ∈ B p`, yet at `r = fun _ ↦ 2` the
active neighbor `xSrc 1` is omitted from `mpiRecvSrc ... 0`, yielding
`parallelInterpMatrix ... 1 0 = 0 ≠ 3 / 16 = rbfInterpMatrix ... 1 0` and
`parallelEvalMatrix ≠ rbfEvalMatrix`. -/
theorem alg1_tight_coarse_box_erratum_counterexample :
    let xSrc : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then WithLp.toLp 2 ![0, 0] else WithLp.toLp 2 ![1, 0]
    let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun p ↦ (centeredBox (xSrc p) 0).toSet
    let r : Fin 2 → ℝ := fun _ ↦ 2
    let G : SimpleGraph (Fin 2) := ⊤
    let d := geodesicDistToSrc G xSrc (1 / 2) 1 xSrc r
    (∀ p : Fin 2, B p = {xSrc p}) ∧
    (∀ p i : Fin 2, id i = p → xSrc i ∈ B p) ∧
    ¬ HasHaloContainment id xSrc r 1 B ∧
    (1 : Fin 2) ∉ mpiRecvSrc id xSrc B 0 ∧
    parallelInterpMatrix G xSrc (1 / 2) 1 1 id xSrc B r 1 0 = 0 ∧
    rbfInterpMatrix xSrc d r 1 0 = 3 / 16 ∧
    parallelInterpMatrix G xSrc (1 / 2) 1 1 id xSrc B r ≠ rbfInterpMatrix xSrc d r ∧
    parallelEvalMatrix G xSrc (1 / 2) 1 1 id id xSrc xSrc B r ≠ rbfEvalMatrix xSrc d r := by
  intro xSrc B r G d
  have hxEq : xSrc = twoRankNodes := rfl
  have hB : ∀ p : Fin 2, B p = {xSrc p} := fun p ↦ centeredBox_zero_toSet (xSrc p)
  have hlocal : ∀ p i : Fin 2, id i = p → xSrc i ∈ B p := by
    intro p i hip; rw [hB, Set.mem_singleton_iff, ← hip]; rfl
  have hne10 : xSrc 1 ≠ xSrc 0 := fun h ↦ absurd (injective_twoRankNodes h) (by decide)
  have hnot_recv : (1 : Fin 2) ∉ mpiRecvSrc id xSrc B 0 := by
    rw [mem_mpiRecvSrc_iff, hB, Set.mem_singleton_iff]
    exact fun h ↦ h.elim (fun h10 ↦ absurd h10 (by decide)) hne10
  have hnot_halo : ¬ HasHaloContainment id xSrc r 1 B := by
    rw [hasHaloContainment_iff]; intro h
    have h1_in_box : xSrc 1 ∈ (centeredBox (xSrc 0) (r 0 + 2 * 1)).toSet := by
      refine closedBall_subset_centeredBox (xSrc 0) (r 0 + 2 * 1) ?_
      rw [Metric.mem_closedBall, hxEq, dist_comm, dist_twoRankNodes_zero_one]; norm_num [r]
    have h1_in_B0 := h 0 h1_in_box
    rw [id, hB, Set.mem_singleton_iff] at h1_in_B0
    exact hne10 h1_in_B0
  have hpar10 : parallelInterpMatrix G xSrc (1 / 2) 1 1 id xSrc B r 1 0 = 0 := by
    rw [parallelInterpMatrix_apply]; exact ite_eq_right fun h ↦ hnot_recv h.1
  have hparEval10 : parallelEvalMatrix G xSrc (1 / 2) 1 1 id id xSrc xSrc B r 1 0 = 0 := by
    rw [parallelEvalMatrix_apply]; refine ite_eq_right fun h ↦ hnot_recv ?_
    have hdst : (1 : Fin 2) ∈ mpiRecvDst id xSrc B 0 := h.1
    rwa [mem_mpiRecvDst_iff, ← mem_mpiRecvSrc_iff] at hdst
  have hadj01 : G.Adj 1 0 := by decide
  have hd10 : dist (xSrc 1) (xSrc 0) = 1 := by rw [hxEq, dist_comm, dist_twoRankNodes_zero_one]
  have hgh10 : discreteGeodesicDist G xSrc (xSrc 1) (xSrc 0) = ((1 : ℝ) : WithTop ℝ) := by
    rw [hxEq, discreteGeodesicDist_pos_of_injective G injective_twoRankNodes]
    exact le_antisymm
      ((meshVertexGeodesicDist_le_of_adj G twoRankNodes hadj01).trans_eq (by rw [← hxEq, hd10]))
      (by simpa only [← hxEq, hd10] using coe_dist_le_meshVertexGeodesicDist G twoRankNodes 1 0)
  have hthresh10 : thresholdedDist G xSrc (1 / 2) 1 (xSrc 1) (xSrc 0) (r 0) =
      ((1 : ℝ) : WithTop ℝ) := by
    rw [thresholdedDist_of_le G xSrc, hd10]
    · rw [hgh10, WithTop.coe_le_coe]; norm_num [r]
    · rw [hgh10, hd10, WithTop.coe_le_coe]; norm_num
  have hser10 : rbfInterpMatrix xSrc d r 1 0 = 3 / 16 := by
    rw [rbfInterpMatrix_apply]; dsimp only [d]
    rw [geodesicDistToSrc_apply, hthresh10, extWendlandRBF_coe, wendlandRBF_def]; norm_num [r]
  have hserEval10 : rbfEvalMatrix xSrc d r 1 0 = 3 / 16 := by
    rw [rbfEvalMatrix_apply, ← rbfInterpMatrix_apply, hser10]
  refine ⟨hB, hlocal, hnot_halo, hnot_recv, hpar10, hser10, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h : parallelInterpMatrix G xSrc (1 / 2) 1 1 id xSrc B r 1 0 =
        rbfInterpMatrix xSrc d r 1 0 := congrFun (congrFun heq 1) 0
    rw [hpar10, hser10] at h; norm_num at h
  · have h : parallelEvalMatrix G xSrc (1 / 2) 1 1 id id xSrc xSrc B r 1 0 =
        rbfEvalMatrix xSrc d r 1 0 := congrFun (congrFun heq 1) 0
    rw [hparEval10, hserEval10] at h; norm_num at h

/-- Nontrivial positive and negative separation witness for `HasHaloContainment` on `Fin 2` and
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_hasHaloContainment_separation :
    let xSrc : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then WithLp.toLp 2 ![0, 0] else WithLp.toLp 2 ![1, 0]
    Nontrivial (Fin 2) ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∃ B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)),
        HasHaloContainment id xSrc (fun _ ↦ 2) 1 B) ∧
      (∃ B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)),
        ¬ HasHaloContainment id xSrc (fun _ ↦ 2) 1 B) :=
  ⟨inferInstance, inferInstance,
    ⟨fun p ↦ ((centeredBox (twoRankNodes p) 0).inflate (2 + 2 * 1)).toSet,
      hasHaloContainment_of_inflate
        (fun j ↦ self_mem_centeredBox_toSet (twoRankNodes j) le_rfl) (fun _ ↦ le_rfl)⟩,
    ⟨fun p ↦ (centeredBox (twoRankNodes p) 0).toSet,
      alg1_tight_coarse_box_erratum_counterexample.2.2.1⟩⟩

end Erratum3bWitnesses

/-! ### 3. End-to-End `RL-RBF-G` vs `RL-RBF` Synthesis: Small-$h$ Coincidence & Slit Benchmark -/

section SmallSupportCoincidence

/-- Pointwise kernel coincidence in the small-support regime: if `0 < r j`, `0 ≤ β * hMax`, and
whenever `dist x (xSrc j) < r j` the discrete geodesic distance satisfies both `≤ r j` and
`≤ β * hMax + dist x (xSrc j)`, then `RL-RBF-G` and Euclidean `RL-RBF` assign identical weights. -/
theorem extWendlandRBF_geodesicDistToSrc_eq_euclideanDistToSrc_of_small_support
    {V ιSrc E : Type*} [PseudoMetricSpace E] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → E) {β hMax : ℝ} {xSrc : ιSrc → E} {r : ιSrc → ℝ}
    {x : E} {j : ιSrc} (hr : 0 < r j) (hb : 0 ≤ β * hMax)
    (hsmall : dist x (xSrc j) < r j →
      discreteGeodesicDist G pos x (xSrc j) ≤ (r j : WithTop ℝ) ∧
        discreteGeodesicDist G pos x (xSrc j) ≤
          ((β * hMax + dist x (xSrc j) : ℝ) : WithTop ℝ)) :
    extWendlandRBF (geodesicDistToSrc G pos β hMax xSrc r x j) (r j) =
      extWendlandRBF (euclideanDistToSrc xSrc x j) (r j) := by
  rcases lt_or_ge (dist x (xSrc j)) (r j) with hlt | hge
  · obtain ⟨hR, hcurv⟩ := hsmall hlt
    rw [geodesicDistToSrc_apply, euclideanDistToSrc_apply, thresholdedDist_of_le G pos hR hcurv]
  · rw [geodesicDistToSrc_apply, euclideanDistToSrc_apply,
      extWendlandRBF_eq_zero_of_le hr (coe_le_thresholdedDist_of_le_dist G pos hb hge),
      extWendlandRBF_coe, wendlandRBF_eq_zero_of_le hr hge]

/-- **Small-$h$ coincidence of `RL-RBF-G` and Euclidean `RL-RBF`**: when all support radii are
positive, `0 ≤ β * hMax`, and every Euclidean-active pair `(x, xSrc j)` with `x ∈ S` and
`dist x (xSrc j) < r j` satisfies `discreteGeodesicDist G pos x (xSrc j) ≤ r j` and
`discreteGeodesicDist G pos x (xSrc j) ≤ β * hMax + dist x (xSrc j)`:
1. The `RL-RBF-G` and Euclidean `RL-RBF` kernels agree at every `x ∈ S` and `j : ιSrc`.
2. Whenever `Set.range xSrc ∪ Set.range xDst ⊆ S`, `rbfInterpMatrix`, `rbfEvalMatrix`,
   `rescaledRBFEvalVec`, and `intergridRelLInfError` of `RL-RBF-G` and Euclidean `RL-RBF` are
   identically equal. -/
theorem rlrbfg_eq_rlrbf_of_small_support
    {V ιSrc ιDst E : Type*} [PseudoMetricSpace E] [Fintype V] [Nonempty V]
    [Fintype ιSrc] [Fintype ιDst] (G : SimpleGraph V) (pos : V → E) {β hMax : ℝ}
    {xSrc : ιSrc → E} {xDst : ιDst → E} {r : ιSrc → ℝ} {S : Set E}
    (hr : ∀ j, 0 < r j) (hb : 0 ≤ β * hMax)
    (hsmall : ∀ x ∈ S, ∀ j : ιSrc, dist x (xSrc j) < r j →
      discreteGeodesicDist G pos x (xSrc j) ≤ (r j : WithTop ℝ) ∧
        discreteGeodesicDist G pos x (xSrc j) ≤
          ((β * hMax + dist x (xSrc j) : ℝ) : WithTop ℝ)) :
    let dGeod := geodesicDistToSrc G pos β hMax xSrc r
    let dEucl := euclideanDistToSrc xSrc
    (∀ x ∈ S, ∀ j : ιSrc,
      extWendlandRBF (dGeod x j) (r j) = extWendlandRBF (dEucl x j) (r j)) ∧
    (Set.range xSrc ∪ Set.range xDst ⊆ S →
      rbfInterpMatrix xSrc dGeod r = rbfInterpMatrix xSrc dEucl r ∧
      rbfEvalMatrix xDst dGeod r = rbfEvalMatrix xDst dEucl r ∧
      (∀ γf γone : ιSrc → ℝ,
        rescaledRBFEvalVec xDst dGeod r γf γone = rescaledRBFEvalVec xDst dEucl r γf γone) ∧
      (∀ (f : E → ℝ) (γf γone : ιSrc → ℝ),
        intergridRelLInfError xDst f (rescaledRBFEvalVec xDst dGeod r γf γone) =
          intergridRelLInfError xDst f (rescaledRBFEvalVec xDst dEucl r γf γone))) := by
  intro dGeod dEucl
  have hker : ∀ x ∈ S, ∀ j : ιSrc,
      extWendlandRBF (dGeod x j) (r j) = extWendlandRBF (dEucl x j) (r j) :=
    fun x hx j ↦ extWendlandRBF_geodesicDistToSrc_eq_euclideanDistToSrc_of_small_support
      G pos (hr j) hb (hsmall x hx j)
  refine ⟨hker, fun hsub ↦ ?_⟩
  have hxSrc : ∀ i : ιSrc, xSrc i ∈ S := fun i ↦ hsub (Or.inl ⟨i, rfl⟩)
  have hxDst : ∀ i : ιDst, xDst i ∈ S := fun i ↦ hsub (Or.inr ⟨i, rfl⟩)
  have hInt : rbfInterpMatrix xSrc dGeod r = rbfInterpMatrix xSrc dEucl r := by
    ext i j; rw [rbfInterpMatrix_apply, rbfInterpMatrix_apply, hker (xSrc i) (hxSrc i) j]
  have hEval : rbfEvalMatrix xDst dGeod r = rbfEvalMatrix xDst dEucl r := by
    ext i j; rw [rbfEvalMatrix_apply, rbfEvalMatrix_apply, hker (xDst i) (hxDst i) j]
  have hVec : ∀ γf γone : ιSrc → ℝ,
      rescaledRBFEvalVec xDst dGeod r γf γone = rescaledRBFEvalVec xDst dEucl r γf γone := by
    intro γf γone; ext i
    simp only [rescaledRBFEvalVec_apply, rescaledRBFInterpolant_def, rbfInterpolant_def]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> rw [hker (xDst i) (hxDst i) j]
  exact ⟨hInt, hEval, hVec, fun f γf γone ↦ by rw [hVec γf γone]⟩

end SmallSupportCoincidence

section SlitBenchmarkSynthesis

private lemma dist_fin3_triple (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![x₂, y₂, z₂]) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three, Real.dist_eq, sq_abs, add_assoc]

private noncomputable def slitSrcNodes (i : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then WithLp.toLp 2 ![2, 0, 1 / 4] else WithLp.toLp 2 ![2, 0, -1 / 4]

private noncomputable def slitDstNodes (i : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then WithLp.toLp 2 ![2, 3 / 8, 1 / 4] else WithLp.toLp 2 ![2, 3 / 8, -1 / 4]

private lemma mem_slitToroid_two_quarter {y z : ℝ} (hy : |y| < 1) (hz : z ^ 2 = 1 / 16) :
    (WithLp.toLp 2 ![2, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ slitToroidDomain 2 1 (1 / 8) := by
  rw [mem_slitToroidDomain_iff]
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, y, z]
  have hp : p 0 = 2 ∧ p 1 = y ∧ p 2 = z := ⟨rfl, rfl, rfl⟩
  rw [hp.1, hp.2.1, hp.2.2, hz]
  have hlo : (2 : ℝ) ≤ √(2 ^ 2 + 1 / 16) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hhi : √(2 ^ 2 + 1 / 16) < 3 := by
    rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have habs_z : (1 / 8 : ℝ) < |z| := by
    have hsq : (1 / 8 : ℝ) ^ 2 < |z| ^ 2 := by rw [sq_abs, hz]; norm_num
    nlinarith [abs_nonneg z]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hy, fun ⟨_, hzle⟩ ↦ not_lt_of_ge hzle habs_z⟩

private lemma injective_slitSrcNodes : Function.Injective slitSrcNodes := by
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
    Fin.forall_fin_two.mpr ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩ <;>
    (have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h; norm_num [slitSrcNodes] at h2)

private lemma dist_slitDst_slitSrc : ∀ i j : Fin 2,
    dist (slitDstNodes i) (slitSrcNodes j) = if i = j then 3 / 8 else 5 / 8 := by
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [slitDstNodes, slitSrcNodes, ↓reduceIte, dist_fin3_triple]
    rw [show (2 - 2 : ℝ) ^ 2 + (3 / 8 - 0) ^ 2 + (1 / 4 - 1 / 4) ^ 2 = (3 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · simp only [slitDstNodes, slitSrcNodes, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
      (by decide : (0 : Fin 2) ≠ 1), dist_fin3_triple]
    rw [show (2 - 2 : ℝ) ^ 2 + (3 / 8 - 0) ^ 2 + (1 / 4 - -1 / 4) ^ 2 = (5 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · simp only [slitDstNodes, slitSrcNodes, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
      dist_fin3_triple]
    rw [show (2 - 2 : ℝ) ^ 2 + (3 / 8 - 0) ^ 2 + (-1 / 4 - 1 / 4) ^ 2 = (5 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · simp only [slitDstNodes, slitSrcNodes, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
      dist_fin3_triple]
    rw [show (2 - 2 : ℝ) ^ 2 + (3 / 8 - 0) ^ 2 + (-1 / 4 - -1 / 4) ^ 2 = (3 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

private lemma closestMeshVertex_slitDstNodes (i : Fin 2) :
    closestMeshVertex slitSrcNodes (slitDstNodes i) = i := by
  have hspec := isClosestMeshVertex_iff.mp
    (isClosestMeshVertex_closestMeshVertex slitSrcNodes (slitDstNodes i)) i
  set v := closestMeshVertex slitSrcNodes (slitDstNodes i)
  by_contra hne
  rw [dist_slitDst_slitSrc i v, dist_slitDst_slitSrc i i, ite_eq_right (Ne.symm hne),
    ite_eq_left rfl] at hspec
  norm_num at hspec

private lemma rbfInterpMatrix_slitSrcNodes_geod_eq_one :
    rbfInterpMatrix slitSrcNodes
      (geodesicDistToSrc (⊥ : SimpleGraph (Fin 2)) slitSrcNodes (1 / 2) (1 / 4) slitSrcNodes
        (fun _ ↦ 1)) (fun _ ↦ 1) = 1 := by
  ext i j
  rw [rbfInterpMatrix_apply, geodesicDistToSrc_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, thresholdedDist_self _ _ _ _ _ zero_le_one, extWendlandRBF_zero_left]
  · rw [Matrix.one_apply_ne hij]
    have htop : discreteGeodesicDist (⊥ : SimpleGraph (Fin 2)) slitSrcNodes
        (slitSrcNodes i) (slitSrcNodes j) = ⊤ := by
      rw [discreteGeodesicDist_pos_of_injective _ injective_slitSrcNodes]
      exact (meshVertexGeodesicDist_eq_top_iff_not_reachable _ _).mpr fun hr ↦
        hij (by simpa using hr)
    rw [thresholdedDist_of_gt _ _ _ _ (htop ▸ WithTop.coe_lt_top (1 : ℝ)), extWendlandRBF_top]

private lemma extWendlandRBF_slitDstNodes_geod (i j : Fin 2) :
    extWendlandRBF
      (geodesicDistToSrc (⊥ : SimpleGraph (Fin 2)) slitSrcNodes (1 / 2) (1 / 4) slitSrcNodes
        (fun _ ↦ 1) (slitDstNodes i) j) 1 = if i = j then 3125 / 8192 else 0 := by
  have hgh_ij : discreteGeodesicDist (⊥ : SimpleGraph (Fin 2)) slitSrcNodes
      (slitDstNodes i) (slitSrcNodes j) =
      meshVertexGeodesicDist (⊥ : SimpleGraph (Fin 2)) slitSrcNodes i j := by
    rw [discreteGeodesicDist_def, closestMeshVertex_slitDstNodes i,
      closestMeshVertex_pos_of_injective injective_slitSrcNodes j]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, geodesicDistToSrc_apply, thresholdedDist_of_le _ slitSrcNodes]
    · rw [dist_slitDst_slitSrc i i, ite_eq_left rfl, extWendlandRBF_coe, wendlandRBF_def]; norm_num
    · rw [hgh_ij, meshVertexGeodesicDist_self]; exact WithTop.coe_le_coe.mpr zero_le_one
    · rw [hgh_ij, meshVertexGeodesicDist_self]; exact WithTop.coe_le_coe.mpr (by positivity)
  · rw [ite_eq_right hij, geodesicDistToSrc_apply, thresholdedDist_of_gt _ slitSrcNodes]
    · exact extWendlandRBF_top 1
    · rw [hgh_ij, (meshVertexGeodesicDist_eq_top_iff_not_reachable _ _).mpr
        fun hr ↦ hij (by simpa using hr)]
      exact WithTop.coe_lt_top 1

/-- **Slit-discontinuity cross-slit oscillation vs geodesic exactness on `atan2Benchmark`**:
In `slitToroidDomain 2 1 (1 / 8)` with opposite-slit-face source nodes
`xSrc 0 = ![2, 0, 1 / 4]`, `xSrc 1 = ![2, 0, -1 / 4]`, non-matching $y$-shifted destination nodes
`xDst 0 = ![2, 3 / 8, 1 / 4]`, `xDst 1 = ![2, 3 / 8, -1 / 4]` on the 2-component slit mesh
`⊥ : SimpleGraph (Fin 2)`, and support radius `r = fun _ ↦ 1`:
1. All source and destination nodes lie inside `slitToroidDomain 2 1 (1 / 8)`, and both the
   `RL-RBF-G` and Euclidean `RL-RBF` collocation matrices have `IsUnit det`.
2. **`RL-RBF-G` achieves zero intergrid error**: `intergridRelLInfError xDst atan2Benchmark
   fDstGeod = 0` (`fDstGeod i = atan2Benchmark (xDst i)` identically across the non-matching grid).
3. **Euclidean `RL-RBF` suffers strictly positive cross-slit overshoot and oscillation error**:
   `atan2Benchmark (xDst 0) < fDstEucl 0` and
   `intergridRelLInfError xDst atan2Benchmark fDstEucl = 303 / 23998 > 0`. -/
theorem slitToroid_atan2_rlrbfg_exact_vs_rlrbf_oscillation :
    let xSrc : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ if i = 0 then WithLp.toLp 2 ![2, 0, 1 / 4] else WithLp.toLp 2 ![2, 0, -1 / 4]
    let xDst : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ if i = 0 then WithLp.toLp 2 ![2, 3 / 8, 1 / 4] else WithLp.toLp 2 ![2, 3 / 8, -1 / 4]
    let G : SimpleGraph (Fin 2) := ⊥
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let dGeod := geodesicDistToSrc G xSrc (1 / 2) (1 / 4) xSrc r
    let dEucl := euclideanDistToSrc xSrc
    ∃ (γfGeod γoneGeod γfEucl γoneEucl : Fin 2 → ℝ),
      (∀ i : Fin 2, xSrc i ∈ slitToroidDomain 2 1 (1 / 8) ∧
        xDst i ∈ slitToroidDomain 2 1 (1 / 8)) ∧
      IsUnit (rbfInterpMatrix xSrc dGeod r).det ∧
      IsUnit (rbfInterpMatrix xSrc dEucl r).det ∧
      rbfInterpMatrix xSrc dGeod r *ᵥ γfGeod = (fun i ↦ atan2Benchmark (xSrc i)) ∧
      rbfInterpMatrix xSrc dGeod r *ᵥ γoneGeod = (fun _ ↦ 1) ∧
      rbfInterpMatrix xSrc dEucl r *ᵥ γfEucl = (fun i ↦ atan2Benchmark (xSrc i)) ∧
      rbfInterpMatrix xSrc dEucl r *ᵥ γoneEucl = (fun _ ↦ 1) ∧
      intergridRelLInfError xDst atan2Benchmark
        (rescaledRBFEvalVec xDst dGeod r γfGeod γoneGeod) = 0 ∧
      atan2Benchmark (xDst 0) < rescaledRBFEvalVec xDst dEucl r γfEucl γoneEucl 0 ∧
      intergridRelLInfError xDst atan2Benchmark
        (rescaledRBFEvalVec xDst dEucl r γfEucl γoneEucl) = 303 / 23998 ∧
      0 < intergridRelLInfError xDst atan2Benchmark
        (rescaledRBFEvalVec xDst dEucl r γfEucl γoneEucl) := by
  intro xSrc xDst G r dGeod dEucl
  have hxSrcEq : xSrc = slitSrcNodes := rfl
  have hxDstEq : xDst = slitDstNodes := rfl
  set θ₀ : ℝ := atan2Benchmark (xSrc 0)
  have hθ₀_eq : θ₀ = Real.arctan (-(1 / 4 : ℝ) / 2) + Real.pi :=
    atan2Benchmark_of_gt_zero_nonneg (p := xSrc 0) (by norm_num [xSrc]) (by norm_num [xSrc])
  have hθ₀_pos : 0 < θ₀ := by
    have hlt := Real.arctan_lt_pi_div_two (1 / 8 : ℝ)
    rw [hθ₀_eq, show -(1 / 4 : ℝ) / 2 = -(1 / 8) by ring, Real.arctan_neg]; linarith [Real.pi_pos]
  have hfSrc : ∀ i : Fin 2, atan2Benchmark (xSrc i) = if i = 0 then θ₀ else -θ₀ := by
    refine Fin.forall_fin_two.mpr ⟨by simp [θ₀], ?_⟩
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have h1 := atan2Benchmark_of_gt_zero_lt_zero (p := xSrc 1)
      (by norm_num [xSrc, (by decide : (1 : Fin 2) ≠ 0)])
      (by norm_num [xSrc, (by decide : (1 : Fin 2) ≠ 0)])
    change atan2Benchmark (xSrc 1) = Real.arctan (-(-1 / 4 : ℝ) / 2) - Real.pi at h1
    rw [h1, hθ₀_eq, show -(-1 / 4 : ℝ) / 2 = 1 / 8 by ring,
      show -(1 / 4 : ℝ) / 2 = -(1 / 8) by ring, Real.arctan_neg]; ring
  have hfDst_eq_fSrc : ∀ i : Fin 2, atan2Benchmark (xDst i) = atan2Benchmark (xSrc i) :=
    Fin.forall_fin_two.mpr ⟨atan2Benchmark_indep_y rfl rfl, atan2Benchmark_indep_y rfl rfl⟩
  have hdom : ∀ i : Fin 2, xSrc i ∈ slitToroidDomain 2 1 (1 / 8) ∧
      xDst i ∈ slitToroidDomain 2 1 (1 / 8) := by
    refine Fin.forall_fin_two.mpr ⟨⟨mem_slitToroid_two_quarter (by norm_num) (by norm_num),
      mem_slitToroid_two_quarter (by norm_num) (by norm_num)⟩, ?_⟩
    dsimp only [xSrc, xDst]
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨mem_slitToroid_two_quarter (by norm_num) (by norm_num),
      mem_slitToroid_two_quarter (by norm_num) (by norm_num)⟩
  have hMGeod : rbfInterpMatrix xSrc dGeod r = 1 := rbfInterpMatrix_slitSrcNodes_geod_eq_one
  have hdSrc01 : dist (xSrc 0) (xSrc 1) = 1 / 2 := by
    dsimp only [xSrc]
    rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), dist_fin3_triple,
      show (2 - 2 : ℝ) ^ 2 + (0 - 0) ^ 2 + (1 / 4 - -1 / 4) ^ 2 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hMEucl01 : rbfInterpMatrix xSrc dEucl r 0 1 = 3 / 16 := by
    rw [rbfInterpMatrix_apply]; dsimp only [dEucl]
    rw [euclideanDistToSrc_apply, hdSrc01, extWendlandRBF_coe, wendlandRBF_def]; norm_num [r]
  have hMEucl10 : rbfInterpMatrix xSrc dEucl r 1 0 = 3 / 16 := by
    rw [rbfInterpMatrix_apply]; dsimp only [dEucl]
    rw [euclideanDistToSrc_apply, dist_comm, hdSrc01, extWendlandRBF_coe, wendlandRBF_def]
    norm_num [r]
  have hdetEucl : (rbfInterpMatrix xSrc dEucl r).det = 247 / 256 := by
    rw [Matrix.det_fin_two, rbfInterpMatrix_euclidean_diag, rbfInterpMatrix_euclidean_diag,
      hMEucl01, hMEucl10]; norm_num
  let γfGeod : Fin 2 → ℝ := fun i ↦ atan2Benchmark (xSrc i)
  let γoneGeod : Fin 2 → ℝ := fun _ ↦ 1
  let γfEucl : Fin 2 → ℝ := fun i ↦ if i = 0 then (16 / 13) * θ₀ else -(16 / 13) * θ₀
  let γoneEucl : Fin 2 → ℝ := fun _ ↦ 16 / 19
  have hmulEucl_f : rbfInterpMatrix xSrc dEucl r *ᵥ γfEucl = fun i ↦ atan2Benchmark (xSrc i) := by
    rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rbfInterpMatrix_euclidean_diag, hMEucl01,
        hfSrc 0]; simp only [γfEucl, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]; ring
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hMEucl10, rbfInterpMatrix_euclidean_diag,
        hfSrc 1]; simp only [γfEucl, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hmulEucl_one : rbfInterpMatrix xSrc dEucl r *ᵥ γoneEucl = fun _ ↦ 1 := by
    rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rbfInterpMatrix_euclidean_diag, hMEucl01]
      norm_num [γoneEucl]
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hMEucl10, rbfInterpMatrix_euclidean_diag]
      norm_num [γoneEucl]
  have hevalGeod_eq : rescaledRBFEvalVec xDst dGeod r γfGeod γoneGeod =
      fun i ↦ atan2Benchmark (xDst i) := by
    ext i
    rw [rescaledRBFEvalVec_apply, rescaledRBFInterpolant_def, rbfInterpolant_def,
      rbfInterpolant_def, Fin.sum_univ_two, Fin.sum_univ_two,
      show extWendlandRBF (dGeod (xDst i) 0) (r 0) = if i = 0 then 3125 / 8192 else 0 from
        extWendlandRBF_slitDstNodes_geod i 0,
      show extWendlandRBF (dGeod (xDst i) 1) (r 1) = if i = 1 then 3125 / 8192 else 0 from
        extWendlandRBF_slitDstNodes_geod i 1, hfDst_eq_fSrc i]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [γfGeod, γoneGeod]
    · obtain rfl : j = 0 := Subsingleton.elim j 0; simp [γfGeod, γoneGeod]
  have hEvalEucl : ∀ i : Fin 2, rescaledRBFEvalVec xDst dEucl r γfEucl γoneEucl i =
      (24301 / 23998) * atan2Benchmark (xDst i) := by
    intro i
    rw [rescaledRBFEvalVec_apply, rescaledRBFInterpolant_def, rbfInterpolant_def,
      rbfInterpolant_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [dEucl]
    rw [hfDst_eq_fSrc i, hfSrc i, euclideanDistToSrc_apply, euclideanDistToSrc_apply, hxDstEq,
      hxSrcEq, dist_slitDst_slitSrc i 0, dist_slitDst_slitSrc i 1,
      extWendlandRBF_coe, extWendlandRBF_coe, wendlandRBF_def, wendlandRBF_def]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [γfEucl, γoneEucl, r, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1),
        (by decide : (1 : Fin 2) ≠ 0)]; norm_num; ring
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [Fin.succ_zero_eq_one, γfEucl, γoneEucl, r, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)]; norm_num; ring
  have herrEucl : intergridRelLInfError xDst atan2Benchmark
      (rescaledRBFEvalVec xDst dEucl r γfEucl γoneEucl) = 303 / 23998 := by
    have hterm_err : (fun i : Fin 2 ↦
        |rescaledRBFEvalVec xDst dEucl r γfEucl γoneEucl i - atan2Benchmark (xDst i)|) =
        fun _ ↦ (303 / 23998) * θ₀ := by
      rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · rw [hEvalEucl 0, hfDst_eq_fSrc 0, hfSrc 0, ite_eq_left rfl,
          show (24301 / 23998 : ℝ) * θ₀ - θ₀ = (303 / 23998) * θ₀ by ring,
          abs_of_pos (by positivity)]
      · rw [hEvalEucl 1, hfDst_eq_fSrc 1, hfSrc 1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
          show (24301 / 23998 : ℝ) * -θ₀ - -θ₀ = -((303 / 23998) * θ₀) by ring,
          abs_neg, abs_of_pos (by positivity)]
    have hterm_den : (fun i : Fin 2 ↦ |atan2Benchmark (xDst i)|) = fun _ ↦ θ₀ := by
      rw [funext_iff, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · rw [hfDst_eq_fSrc 0, hfSrc 0, ite_eq_left rfl, abs_of_pos hθ₀_pos]
      · rw [hfDst_eq_fSrc 1, hfSrc 1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), abs_neg,
          abs_of_pos hθ₀_pos]
    rw [intergridRelLInfError_eq_sup'_div, hterm_err, hterm_den, Finset.sup'_const,
      Finset.sup'_const, mul_div_cancel_right₀ _ hθ₀_pos.ne']
  refine ⟨γfGeod, γoneGeod, γfEucl, γoneEucl, hdom,
    by rw [hMGeod, Matrix.det_one]; exact isUnit_one,
    by rw [hdetEucl]; exact isUnit_iff_ne_zero.mpr (by norm_num),
    by rw [hMGeod, Matrix.one_mulVec], by rw [hMGeod, Matrix.one_mulVec],
    hmulEucl_f, hmulEucl_one, by rw [hevalGeod_eq, intergridRelLInfError_exact],
    by rw [hEvalEucl 0, hfDst_eq_fSrc 0, hfSrc 0, ite_eq_left rfl]; linarith,
    herrEucl, by rw [herrEucl]; norm_num⟩

end SlitBenchmarkSynthesis

end Papers.arxiv_2403_03665

end
