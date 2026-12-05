module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Preliminaries on Iterated Function Systems, Self-Similar Sets, and Box Dimension

This module formalizes Section 2 of R. Pasupathi, *"Box dimension of fractal functions on
attractors"* (`arXiv:2410.03144v1`), in Lean with standard axioms. It establishes the ambient
Euclidean and graph spaces, iterated function systems and Hutchinson attractors, contractions and
similarities, affine structure and invertibility of Euclidean similarities, Kigami's symbolic
coding and post-critically finite (p.c.f.) vertex hierarchy, axis-aligned box-counting numbers and
lower/upper box-counting dimensions, Hausdorff comparison inequalities, and Hölder continuity.

## Main declarations

- `Papers.«arxiv-2410.03144».EuclideanVec`, `Papers.«arxiv-2410.03144».GraphSpace`,
  `Papers.«arxiv-2410.03144».graphOf`, `Papers.«arxiv-2410.03144».graphSpaceLinearIsometryEquiv`,
  `Papers.«arxiv-2410.03144».graphSpaceIsometryEquiv`: ambient Euclidean space $\mathbb{R}^m$,
  $\ell^2$ product space $\mathbb{R}^m \times \mathbb{R}$, function graphs $G_f$, and the canonical
  isometric equivalence $\mathbb{R}^m \times \mathbb{R} \simeq_{\mathrm{i}} \mathbb{R}^{m + 1}$
  preserving Hausdorff dimension, lower/upper box dimensions, and covering/packing numbers.
- `Papers.«arxiv-2410.03144».HasIFSAttractor`, `Papers.«arxiv-2410.03144».IsContractionWith`,
  `Papers.«arxiv-2410.03144».IsSimilarityWith`,
  `Papers.«arxiv-2410.03144».isHyperbolicIFSWith_of_contractions`,
  `Papers.«arxiv-2410.03144».existsUnique_ifsAttractor_of_contractions`: Hutchinson attractors of
  continuous iterated function systems, contractions and similarities with factor $r \in [0, 1)$,
  and existence and uniqueness of the attractor for contraction families.
- `Papers.«arxiv-2410.03144».similarityLinearPart`, `Papers.«arxiv-2410.03144».similarityAffineMap`,
  `Papers.«arxiv-2410.03144».exists_affineMap_of_dist_eq_mul`,
  `Papers.«arxiv-2410.03144».similarityAffineEquiv`,
  `Papers.«arxiv-2410.03144».similarityHomeomorph`: every Euclidean similarity on $\mathbb{R}^k$ is
  uniquely represented by an affine map (preserving affine combinations), and for $r > 0$ extends
  to an affine equivalence and homeomorphism whose inverse scales distances by $r^{-1}$.
- `Papers.«arxiv-2410.03144».iInter_ifsCell_seqRestrict_eq_singleton`,
  `Papers.«arxiv-2410.03144».ifsVertexSet_eq_iUnion_wordsOfLength`,
  `Papers.«arxiv-2410.03144».pcf_vertexSet_mono`,
  `Papers.«arxiv-2410.03144».IsPcfIFS_vertexSet_mono`,
  `Papers.«arxiv-2410.03144».pcf_cell_inter_eq_boundary_inter`: Kigami coding map intersection
  over positive word lengths $k \ge 1$, vertex sets $V_k$, monotonicity $V_0^* \subseteq V_1
  \subseteq \cdots$, and cell boundary intersection identity for distinct words of equal length.
- `Papers.«arxiv-2410.03144».axisBox`, `Papers.«arxiv-2410.03144».axisBoxCoverNumber`,
  `Papers.«arxiv-2410.03144».axisBoxCoverNumber_anti`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_eq_liminf_axisBoxCoverNumber`,
  `Papers.«arxiv-2410.03144».upperBoxDim_eq_limsup_axisBoxCoverNumber`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_eq_liminf_axisBoxCoverNumber_pow`,
  `Papers.«arxiv-2410.03144».upperBoxDim_eq_limsup_axisBoxCoverNumber_pow`,
  `Papers.«arxiv-2410.03144».HasBoxDim`, `Papers.«arxiv-2410.03144».boxDim`,
  `Papers.«arxiv-2410.03144».dimH_le_lowerBoxDim_le_upperBoxDim`,
  `Papers.«arxiv-2410.03144».dimH_le_dimH_graphOf`,
  `Papers.«arxiv-2410.03144».IsHolderWithExp`: axis-aligned $\delta$-cube covering numbers,
  logarithmic `liminf`/`limsup` and geometric-scale characterizations of lower and upper box
  dimensions, Hausdorff dimension bounds for sets and graphs, and Hölder continuity.

## Source correspondence

- Section 2, Definition 2.1 and Hutchinson attractor: `HasIFSAttractor`.
- Section 2, Definition 2.2: `IsContractionWith`, `IsSimilarityWith`.
- Section 2, Remark 2.1 (`\label{1thm1}`): `existsUnique_ifsAttractor_of_contractions`,
  `hasIFSAttractor_attractor_of_contractions`.
- Section 2, Remark 2.2: `similarityAffineMap`, `exists_affineMap_of_dist_eq_mul`,
  `map_convex_combo_of_dist_eq_mul`, `similarityAffineEquiv`, `similarityHomeomorph`.
- Section 2, Kigami p.c.f. definitions and Remark 2.3 (`\label{131re1}`):
  `iInter_ifsCell_seqRestrict_eq_singleton`, `ifsVertexSet_eq_iUnion_wordsOfLength`,
  `pcf_vertexSet_mono`, `pcf_cell_inter_eq_boundary_inter`.
- Section 2, Definition 2.3: `axisBox`, `axisBoxCoverNumber`,
  `lowerBoxDim_eq_liminf_axisBoxCoverNumber`, `upperBoxDim_eq_limsup_axisBoxCoverNumber`,
  `lowerBoxDim_eq_liminf_axisBoxCoverNumber_pow`, `upperBoxDim_eq_limsup_axisBoxCoverNumber_pow`,
  `HasBoxDim`, `boxDim`.
- Section 2, Remark 2.4: `dimH_le_lowerBoxDim_le_upperBoxDim`, `dimH_le_dimH_graphOf`.
- Section 2, Definition 2.4: `IsHolderWithExp`, `isHolderWithExp_iff_exists_holderWith`.

-/

@[expose] public section

namespace Papers.arxiv_2410_03144

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Ambient Euclidean and Graph Spaces -/

section AmbientSpaces

/-- The $m$-dimensional Euclidean space $(\mathbb{R}^m, \|\cdot\|_2)$. -/
abbrev EuclideanVec (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The ambient $\ell^2$-product space $\mathbb{R}^m \times \mathbb{R}$ equipped with the Euclidean
product norm $\|(x, z)\|_2 = \sqrt{\|x\|_2^2 + |z|^2}$. -/
abbrev GraphSpace (m : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)

/-- The graph $G_f = \{(x, f(x)) : x \in K\} \subseteq \mathbb{R}^m \times \mathbb{R}$ of a
real-valued function $f : K \to \mathbb{R}$ defined on a subset $K \subseteq \mathbb{R}^m$. -/
def graphOf {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (f : K → ℝ) : Set (GraphSpace m) :=
  {p | ∃ x : K, p = WithLp.toLp 2 (x.1, f x)}

/-- Definitional unfolding of `graphOf`. -/
lemma graphOf_def {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (f : K → ℝ) :
    graphOf f = {p | ∃ x : K, p = WithLp.toLp 2 (x.1, f x)} := rfl

/-- Membership characterization for `graphOf`. -/
@[simp, grind =]
lemma mem_graphOf_iff {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {f : K → ℝ}
    {p : GraphSpace m} :
    p ∈ graphOf f ↔ ∃ x : K, p = WithLp.toLp 2 (x.1, f x) := Iff.rfl

/-- Pointwise membership of `WithLp.toLp 2 (x.1, f x)` in `graphOf f`. -/
lemma toLp_mem_graphOf {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (f : K → ℝ) (x : K) :
    WithLp.toLp 2 (x.1, f x) ∈ graphOf f := ⟨x, rfl⟩

/-- Representation of `graphOf f` as the image of `Set.univ : Set K` under $x \mapsto (x, f(x))$. -/
lemma graphOf_eq_image {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (f : K → ℝ) :
    graphOf f = (fun x : K ↦ WithLp.toLp 2 (x.1, f x)) '' Set.univ := by ext p; simp [eq_comm]

/-- Representation of `graphOf f` as `Set.range` of $x \mapsto (x, f(x))$. -/
lemma graphOf_eq_range {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (f : K → ℝ) :
    graphOf f = Set.range (fun x : K ↦ WithLp.toLp 2 (x.1, f x)) := by ext p; simp [eq_comm]

/-- If the domain $K \subseteq \mathbb{R}^m$ is nonempty, then the graph $G_f$ is nonempty. -/
lemma nonempty_graphOf {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (f : K → ℝ)
    (hK : K.Nonempty) : (graphOf f).Nonempty :=
  let ⟨x, hx⟩ := hK; ⟨WithLp.toLp 2 (x, f ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩⟩

/-- Continuity of the graph embedding $x \mapsto (x, f(x))$ into `GraphSpace m`. -/
lemma continuous_graphEmbedding {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {f : K → ℝ}
    (hf : Continuous f) :
    Continuous (fun x : K ↦ (WithLp.toLp 2 (x.1, f x) : GraphSpace m)) :=
  (WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (continuous_subtype_val.prodMk hf)

/-- If $K \subseteq \mathbb{R}^m$ is compact and $f : K \to \mathbb{R}$ is continuous, then its
graph $G_f \subseteq \mathbb{R}^m \times \mathbb{R}$ is compact. -/
theorem isCompact_graphOf {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {f : K → ℝ}
    (hK : IsCompact K) (hf : Continuous f) : IsCompact (graphOf f) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [graphOf_eq_range]
  exact isCompact_range (continuous_graphEmbedding hf)

/-- Linear isometric equivalence between `GraphSpace m` ($\mathbb{R}^m \times \mathbb{R}$ with the
$\ell^2$ product norm) and `EuclideanSpace ℝ (Fin (m + 1))` sending $(x, z)$ to `Fin.snoc x z`. -/
noncomputable def graphSpaceLinearIsometryEquiv (m : ℕ) :
    GraphSpace m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℝ) p.fst.ofLp p.snd)
  map_add' _ _ := by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  map_smul' _ _ := by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init y.ofLp), y.ofLp (Fin.last m))
  left_inv p := by
    rcases p with ⟨⟨x, z⟩⟩
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by ext j; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) z x.ofLp j)
      (Fin.snoc_last (α := fun _ ↦ ℝ) z x.ofLp)
  right_inv y := by ext i; exact congrFun (Fin.snoc_init_self y.ofLp) i
  norm_map' p := by
    have hsq :
        ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℝ) p.fst.ofLp p.snd) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      change (∑ i : Fin m, ‖p.fst i‖ ^ 2) + ‖p.snd‖ ^ 2 = ‖p‖ ^ 2
      rw [← PiLp.norm_sq_eq_of_L2, ← WithLp.prod_norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical isometric equivalence between `GraphSpace m` and $\mathbb{R}^{m + 1}$ sending
$(x, z)$ to `Fin.snoc x z`. -/
noncomputable def graphSpaceIsometryEquiv (m : ℕ) :
    GraphSpace m ≃ᵢ EuclideanSpace ℝ (Fin (m + 1)) :=
  (graphSpaceLinearIsometryEquiv m).toIsometryEquiv

/-- Pointwise evaluation of `graphSpaceIsometryEquiv` on `WithLp.toLp 2 (x, z)`. -/
@[simp, grind =]
lemma graphSpaceIsometryEquiv_toLp (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    graphSpaceIsometryEquiv m (WithLp.toLp 2 (x, z)) =
      WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℝ) x.ofLp z) := by ext; rfl

/-- Coordinate evaluation of `graphSpaceIsometryEquiv` at `Fin.castSucc j`. -/
@[simp]
lemma graphSpaceIsometryEquiv_apply_castSucc (m : ℕ) (p : GraphSpace m) (j : Fin m) :
    graphSpaceIsometryEquiv m p j.castSucc = p.fst j :=
  Fin.snoc_castSucc (α := fun _ : Fin (m + 1) ↦ ℝ) p.snd p.fst.ofLp j

/-- Coordinate evaluation of `graphSpaceIsometryEquiv` at `Fin.last m`. -/
@[simp]
lemma graphSpaceIsometryEquiv_apply_last (m : ℕ) (p : GraphSpace m) :
    graphSpaceIsometryEquiv m p (Fin.last m) = p.snd :=
  Fin.snoc_last (α := fun _ : Fin (m + 1) ↦ ℝ) p.snd p.fst.ofLp

/-- Pointwise evaluation of the inverse `(graphSpaceIsometryEquiv m).symm`. -/
@[simp, grind =]
lemma graphSpaceIsometryEquiv_symm_apply (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (graphSpaceIsometryEquiv m).symm y =
      WithLp.toLp 2 (WithLp.toLp 2 (Fin.init y.ofLp), y.ofLp (Fin.last m)) := rfl

/-- `graphSpaceIsometryEquiv` preserves Hausdorff dimension on all subsets. -/
theorem dimH_image_graphSpaceIsometryEquiv (m : ℕ) (S : Set (GraphSpace m)) :
    dimH (graphSpaceIsometryEquiv m '' S) = dimH S :=
  (graphSpaceIsometryEquiv m).dimH_image S

/-- `graphSpaceIsometryEquiv` preserves lower box-counting dimension on all subsets. -/
@[simp]
theorem lowerBoxDim_image_graphSpaceIsometryEquiv (m : ℕ) (S : Set (GraphSpace m)) :
    Metric.lowerBoxDim (graphSpaceIsometryEquiv m '' S) = Metric.lowerBoxDim S :=
  (graphSpaceIsometryEquiv m).isometry.biLipschitzOnWith.lowerBoxDim_image

/-- `graphSpaceIsometryEquiv` preserves upper box-counting dimension on all subsets. -/
@[simp]
theorem upperBoxDim_image_graphSpaceIsometryEquiv (m : ℕ) (S : Set (GraphSpace m)) :
    Metric.upperBoxDim (graphSpaceIsometryEquiv m '' S) = Metric.upperBoxDim S :=
  (graphSpaceIsometryEquiv m).isometry.biLipschitzOnWith.upperBoxDim_image

/-- `graphSpaceIsometryEquiv` preserves internal covering numbers at every radius $\varepsilon$. -/
@[simp]
theorem coveringNumber_image_graphSpaceIsometryEquiv (m : ℕ) (ε : ℝ≥0)
    (S : Set (GraphSpace m)) :
    Metric.coveringNumber ε (graphSpaceIsometryEquiv m '' S) = Metric.coveringNumber ε S :=
  (graphSpaceIsometryEquiv m).isometry.coveringNumber_image

private lemma packingNumber_le_image_isometryEquiv {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (e : X ≃ᵢ Y) (ε : ℝ≥0) (S : Set X) :
    Metric.packingNumber ε S ≤ Metric.packingNumber ε (e '' S) := by
  refine iSup₂_le fun C hCS ↦ iSup_le fun hC_sep ↦ ?_
  have himg_sep : IsSeparated ε (e '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [e.isometry.edist_eq]
    exact hC_sep hx hy fun hxy ↦ hne (congrArg e hxy)
  rw [← e.injective.injOn.encard_image]
  exact himg_sep.encard_le_packingNumber (image_mono hCS)

/-- Any isometric equivalence preserves `Metric.packingNumber` at every radius $\varepsilon$. -/
theorem packingNumber_image_isometryEquiv {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (e : X ≃ᵢ Y) (ε : ℝ≥0) (S : Set X) :
    Metric.packingNumber ε (e '' S) = Metric.packingNumber ε S := by
  refine le_antisymm ?_ (packingNumber_le_image_isometryEquiv e ε S)
  have h := packingNumber_le_image_isometryEquiv e.symm ε (e '' S)
  have himg : e.symm '' (e '' S) = S := by simp [image_image]
  rwa [himg] at h

/-- `graphSpaceIsometryEquiv` preserves packing numbers at every radius $\varepsilon$. -/
@[simp]
theorem packingNumber_image_graphSpaceIsometryEquiv (m : ℕ) (ε : ℝ≥0)
    (S : Set (GraphSpace m)) :
    Metric.packingNumber ε (graphSpaceIsometryEquiv m '' S) = Metric.packingNumber ε S :=
  packingNumber_image_isometryEquiv (graphSpaceIsometryEquiv m) ε S

end AmbientSpaces

/-! ### Iterated Function Systems, Contractions, Similarities, and Hutchinson Attractors -/

section IFSAndContractions

/-- A nonempty compact subset $A \in \mathcal{H}(X)$ is the attractor of a finite nonempty
continuous iterated function system $(X, (w_i)_{i \in \iota})$ if $A$ is the unique fixed point of
the Hutchinson operator $\mathcal{F}_w$ on $\mathcal{H}(X)$ and the iterates
$\mathcal{F}_w^{[n]}(B)$ converge in the Hausdorff metric to $A$ for every
$B \in \mathcal{H}(X)$. -/
def HasIFSAttractor {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    (w : ι → X → X) (hw : ∀ i, Continuous (w i)) (A : NonemptyCompacts X) : Prop :=
  Dynamics.hutchinsonOp w hw A = A ∧
    (∀ B : NonemptyCompacts X, Dynamics.hutchinsonOp w hw B = B → B = A) ∧
    ∀ B : NonemptyCompacts X,
      Tendsto (fun n ↦ (Dynamics.hutchinsonOp w hw)^[n] B) atTop (𝓝 A)

/-- Definitional unfolding of `HasIFSAttractor`. -/
lemma hasIFSAttractor_def {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    (w : ι → X → X) (hw : ∀ i, Continuous (w i)) (A : NonemptyCompacts X) :
    HasIFSAttractor w hw A =
      (Dynamics.hutchinsonOp w hw A = A ∧
        (∀ B : NonemptyCompacts X, Dynamics.hutchinsonOp w hw B = B → B = A) ∧
        ∀ B : NonemptyCompacts X,
          Tendsto (fun n ↦ (Dynamics.hutchinsonOp w hw)^[n] B) atTop (𝓝 A)) := rfl

/-- Logical characterization of `HasIFSAttractor`. -/
@[simp, grind =]
lemma hasIFSAttractor_iff {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    {w : ι → X → X} {hw : ∀ i, Continuous (w i)} {A : NonemptyCompacts X} :
    HasIFSAttractor w hw A ↔
      Dynamics.hutchinsonOp w hw A = A ∧
        (∀ B : NonemptyCompacts X, Dynamics.hutchinsonOp w hw B = B → B = A) ∧
        ∀ B : NonemptyCompacts X,
          Tendsto (fun n ↦ (Dynamics.hutchinsonOp w hw)^[n] B) atTop (𝓝 A) := Iff.rfl

/-- Fixed-point equation $\mathcal{F}_w(A) = A$ for an IFS attractor. -/
lemma HasIFSAttractor.hutchinsonOp_eq {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    {w : ι → X → X} {hw : ∀ i, Continuous (w i)} {A : NonemptyCompacts X}
    (hA : HasIFSAttractor w hw A) : Dynamics.hutchinsonOp w hw A = A := hA.1

/-- Set-level self-covering identity $\bigcup_{i \in \iota} w_i(A) = A$ for an IFS attractor. -/
lemma HasIFSAttractor.iUnion_image_eq {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    {w : ι → X → X} {hw : ∀ i, Continuous (w i)} {A : NonemptyCompacts X}
    (hA : HasIFSAttractor w hw A) :
    (⋃ i : ι, w i '' (A : Set X)) = (A : Set X) := congrArg SetLike.coe hA.1

/-- Any fixed point $B \in \mathcal{H}(X)$ of the Hutchinson operator coincides with $A$. -/
lemma HasIFSAttractor.eq_of_hutchinsonOp_eq {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    {w : ι → X → X} {hw : ∀ i, Continuous (w i)} {A B : NonemptyCompacts X}
    (hA : HasIFSAttractor w hw A) (hB : Dynamics.hutchinsonOp w hw B = B) : B = A := hA.2.1 B hB

/-- Any nonempty compact set $B \in \mathcal{H}(X)$ satisfying $\bigcup_{i \in \iota} w_i(B) = B$
coincides with the attractor $A$. -/
lemma HasIFSAttractor.eq_of_iUnion_image_eq {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    {w : ι → X → X} {hw : ∀ i, Continuous (w i)} {A B : NonemptyCompacts X}
    (hA : HasIFSAttractor w hw A) (hB : (⋃ i : ι, w i '' (B : Set X)) = (B : Set X)) : B = A :=
  hA.eq_of_hutchinsonOp_eq (NonemptyCompacts.ext hB)

/-- Iterate convergence $\mathcal{F}_w^{[n]}(B) \to A$ in the Hausdorff metric. -/
lemma HasIFSAttractor.tendsto_iterate {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    {w : ι → X → X} {hw : ∀ i, Continuous (w i)} {A : NonemptyCompacts X}
    (hA : HasIFSAttractor w hw A) (B : NonemptyCompacts X) :
    Tendsto (fun n ↦ (Dynamics.hutchinsonOp w hw)^[n] B) atTop (𝓝 A) := hA.2.2 B

/-- Uniqueness of the attractor of an iterated function system. -/
theorem HasIFSAttractor.unique {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    {w : ι → X → X} {hw₁ hw₂ : ∀ i, Continuous (w i)} {A₁ A₂ : NonemptyCompacts X}
    (h₁ : HasIFSAttractor w hw₁ A₁) (h₂ : HasIFSAttractor w hw₂ A₂) : A₁ = A₂ :=
  h₂.eq_of_hutchinsonOp_eq h₁.hutchinsonOp_eq

/-- Sufficient criterion for `HasIFSAttractor`: if $A$ is a fixed point of $\mathcal{F}_w$ and
all Hutchinson iterates converge to $A$, fixed-point uniqueness follows automatically. -/
theorem hasIFSAttractor_of_fixed_and_tendsto {X ι : Type*} [MetricSpace X] [Fintype ι]
    [Nonempty ι] {w : ι → X → X} {hw : ∀ i, Continuous (w i)} {A : NonemptyCompacts X}
    (hfix : Dynamics.hutchinsonOp w hw A = A)
    (htend : ∀ B : NonemptyCompacts X,
      Tendsto (fun n ↦ (Dynamics.hutchinsonOp w hw)^[n] B) atTop (𝓝 A)) :
    HasIFSAttractor w hw A := by
  refine ⟨hfix, fun B hB ↦ ?_, htend⟩
  have hconst : (fun n : ℕ ↦ (Dynamics.hutchinsonOp w hw)^[n] B) = fun _ ↦ B :=
    funext fun n ↦ Function.IsFixedPt.iterate hB n
  exact tendsto_nhds_unique (hconst ▸ tendsto_const_nhds) (htend B)

/-- A self-map $f : X \to X$ on a pseudometric space is a contraction with contractivity factor
$r \in [0, 1)$ if $0 \le r < 1$ and $d(f(x), f(y)) \le r\, d(x, y)$ for all $x, y \in X$. -/
def IsContractionWith {X : Type*} [PseudoMetricSpace X] (r : ℝ) (f : X → X) : Prop :=
  0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ r * dist x y

/-- Definitional unfolding of `IsContractionWith`. -/
lemma isContractionWith_def {X : Type*} [PseudoMetricSpace X] (r : ℝ) (f : X → X) :
    IsContractionWith r f = (0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ r * dist x y) := rfl

/-- Logical characterization of `IsContractionWith`. -/
@[simp, grind =]
lemma isContractionWith_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X} :
    IsContractionWith r f ↔ 0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ r * dist x y := Iff.rfl

/-- Nonnegativity $0 \le r$ of the contractivity factor. -/
lemma IsContractionWith.nonneg {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsContractionWith r f) : 0 ≤ r := hf.1

/-- Strict sub-unit bound $r < 1$ of the contractivity factor. -/
lemma IsContractionWith.lt_one {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsContractionWith r f) : r < 1 := hf.2.1

/-- Pairwise distance contraction bound $d(f(x), f(y)) \le r\, d(x, y)$. -/
lemma IsContractionWith.dist_le {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsContractionWith r f) (x y : X) : dist (f x) (f y) ≤ r * dist x y := hf.2.2 x y

/-- Every contraction with factor $r$ is `Real.toNNReal r`-Lipschitz. -/
lemma IsContractionWith.lipschitzWith {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsContractionWith r f) : LipschitzWith (Real.toNNReal r) f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal r hf.nonneg]; exact hf.dist_le x y

/-- Every contraction with factor $r$ on a metric space satisfies Mathlib's `ContractingWith`. -/
lemma IsContractionWith.contractingWith {X : Type*} [MetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsContractionWith r f) : ContractingWith (Real.toNNReal r) f :=
  ⟨Real.toNNReal_lt_one.mpr hf.lt_one, hf.lipschitzWith⟩

/-- Every contraction map is continuous. -/
lemma IsContractionWith.continuous {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsContractionWith r f) : Continuous f := hf.lipschitzWith.continuous

/-- A self-map $f : X \to X$ on a pseudometric space is a similarity with contractivity factor
$r \in [0, 1)$ if $0 \le r < 1$ and $d(f(x), f(y)) = r\, d(x, y)$ for all $x, y \in X$. -/
def IsSimilarityWith {X : Type*} [PseudoMetricSpace X] (r : ℝ) (f : X → X) : Prop :=
  0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (f x) (f y) = r * dist x y

/-- Definitional unfolding of `IsSimilarityWith`. -/
lemma isSimilarityWith_def {X : Type*} [PseudoMetricSpace X] (r : ℝ) (f : X → X) :
    IsSimilarityWith r f = (0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (f x) (f y) = r * dist x y) := rfl

/-- Logical characterization of `IsSimilarityWith`. -/
@[simp, grind =]
lemma isSimilarityWith_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X} :
    IsSimilarityWith r f ↔ 0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (f x) (f y) = r * dist x y := Iff.rfl

/-- Nonnegativity $0 \le r$ of the similarity factor. -/
lemma IsSimilarityWith.nonneg {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsSimilarityWith r f) : 0 ≤ r := hf.1

/-- Strict sub-unit bound $r < 1$ of the similarity factor. -/
lemma IsSimilarityWith.lt_one {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsSimilarityWith r f) : r < 1 := hf.2.1

/-- Exact distance scaling identity $d(f(x), f(y)) = r\, d(x, y)$. -/
lemma IsSimilarityWith.dist_eq {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsSimilarityWith r f) (x y : X) : dist (f x) (f y) = r * dist x y := hf.2.2 x y

/-- Every similarity with factor $r$ is a contraction with factor $r$. -/
lemma IsSimilarityWith.isContractionWith {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsSimilarityWith r f) : IsContractionWith r f :=
  ⟨hf.nonneg, hf.lt_one, fun x y ↦ (hf.dist_eq x y).le⟩

/-- Every similarity map is continuous. -/
lemma IsSimilarityWith.continuous {X : Type*} [PseudoMetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsSimilarityWith r f) : Continuous f := hf.isContractionWith.continuous

/-- When $r > 0$, `IsSimilarityWith r f` on a metric space is equivalent to
`Dynamics.IsContractingSimilarity r f`. -/
theorem isSimilarityWith_iff_isContractingSimilarity {X : Type*} [MetricSpace X]
    {r : ℝ} {f : X → X} (hr : 0 < r) :
    IsSimilarityWith r f ↔ Dynamics.IsContractingSimilarity r f :=
  ⟨fun h ↦ ⟨hr, h.lt_one, h.dist_eq⟩, fun h ↦ ⟨hr.le, h.lt_one, h.dist_eq⟩⟩

/-- `Dynamics.IsContractingSimilarity r f` holds iff $0 < r$ and `IsSimilarityWith r f`. -/
theorem isContractingSimilarity_iff_pos_and_isSimilarityWith {X : Type*} [MetricSpace X]
    {r : ℝ} {f : X → X} :
    Dynamics.IsContractingSimilarity r f ↔ 0 < r ∧ IsSimilarityWith r f :=
  ⟨fun h ↦ ⟨h.pos, h.pos.le, h.lt_one, h.dist_eq⟩, fun ⟨hr, h⟩ ↦ ⟨hr, h.lt_one, h.dist_eq⟩⟩

/-- A similarity with positive contractivity factor $r > 0$ on a metric space is injective. -/
lemma IsSimilarityWith.injective {X : Type*} [MetricSpace X] {r : ℝ} {f : X → X}
    (hf : IsSimilarityWith r f) (hr : 0 < r) : Function.Injective f := fun x y hxy ↦ by
  have hdist : r * dist x y = 0 := by rw [← hf.dist_eq x y, hxy, dist_self]
  exact dist_eq_zero.mp ((mul_eq_zero.mp hdist).resolve_left hr.ne')

/-- Any finite nonempty family of contractions $(w_i)_{i \in \iota}$ with factors $r_i \in [0, 1)$
satisfies `Dynamics.IsHyperbolicIFSWith` with factor $\max_{i \in \iota} r_i < 1$. -/
theorem isHyperbolicIFSWith_of_contractions {X ι : Type*} [PseudoMetricSpace X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hc : ∀ i : ι, IsContractionWith (r i) (w i)) :
    Dynamics.IsHyperbolicIFSWith
      (Real.toNNReal (Finset.univ.sup' Finset.univ_nonempty r)) w :=
  ⟨Real.toNNReal_lt_one.mpr
      ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hc i).lt_one),
    fun i ↦ (hc i).lipschitzWith.weaken
      (Real.toNNReal_mono (Finset.le_sup' r (Finset.mem_univ i)))⟩

/-- For any hyperbolic IFS `hr : Dynamics.IsHyperbolicIFSWith r w` on a nonempty complete metric
space, `hr.attractor` satisfies `HasIFSAttractor`. -/
theorem hasIFSAttractor_of_isHyperbolicIFSWith {X ι : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι] {r : ℝ≥0} {w : ι → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (hw : ∀ i : ι, Continuous (w i)) :
    HasIFSAttractor w hw hr.attractor := by
  have hhyp := hr.isHyperbolicIFS
  rw [hr.attractor_eq]
  exact ⟨Dynamics.hutchinsonOp_attractor hhyp,
    fun B hB ↦ (Dynamics.existsUnique_fixedPoint_hutchinsonOp hhyp).unique hB
      (Dynamics.hutchinsonOp_attractor hhyp),
    Dynamics.tendsto_iterate_hutchinsonOp hhyp⟩

/-- The Hutchinson–Barnsley attractor of a finite nonempty contraction family satisfies
`HasIFSAttractor`. -/
theorem hasIFSAttractor_attractor_of_contractions {X ι : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hc : ∀ i : ι, IsContractionWith (r i) (w i)) (hw : ∀ i : ι, Continuous (w i)) :
    HasIFSAttractor w hw (isHyperbolicIFSWith_of_contractions hc).attractor :=
  hasIFSAttractor_of_isHyperbolicIFSWith (isHyperbolicIFSWith_of_contractions hc) hw

/-- Hutchinson's attractor theorem: an iterated function system of contractions on a nonempty
complete metric space admits a unique attractor in $\mathcal{H}(X)$. -/
theorem existsUnique_ifsAttractor_of_contractions {X ι : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hc : ∀ i : ι, IsContractionWith (r i) (w i)) :
    ∃! A : NonemptyCompacts X, HasIFSAttractor w (fun i ↦ (hc i).continuous) A := by
  let hw : ∀ i : ι, Continuous (w i) := fun i ↦ (hc i).continuous
  exact ⟨(isHyperbolicIFSWith_of_contractions hc).attractor,
    hasIFSAttractor_attractor_of_contractions hc hw,
    fun _ hB ↦ hB.unique (hasIFSAttractor_attractor_of_contractions hc hw)⟩

end IFSAndContractions

/-! ### Affine Structure and Invertibility of Euclidean Similarities -/

section EuclideanSimilarities

private lemma inner_sub_zero_eq_sq_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} {f : E → E} (hf : ∀ x y : E, dist (f x) (f y) = r * dist x y) (u v : E) :
    inner ℝ (f u - f 0) (f v - f 0) = r ^ 2 * inner ℝ u v := by
  have hnorm_sub : ∀ x y : E, ‖(f x - f 0) - (f y - f 0)‖ = r * ‖x - y‖ := fun x y ↦ by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hf x y, dist_eq_norm]
  have hnorm : ∀ x : E, ‖f x - f 0‖ = r * ‖x‖ := fun x ↦ by
    rw [← dist_eq_norm, hf x 0, dist_zero_right]
  have h1 := norm_sub_sq_real (f u - f 0) (f v - f 0)
  have h2 := norm_sub_sq_real u v
  rw [hnorm_sub u v, mul_pow, hnorm u, mul_pow, hnorm v, mul_pow, h2] at h1
  linarith

private lemma sub_zero_linear_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} {f : E → E} (hf : ∀ x y : E, dist (f x) (f y) = r * dist x y)
    (a : ℝ) (x y : E) :
    f (a • x + y) - f 0 = a • (f x - f 0) + (f y - f 0) := by
  let g : E → E := fun z ↦ f z - f 0
  have hinner : ∀ u v : E, inner ℝ (g u) (g v) = r ^ 2 * inner ℝ u v :=
    inner_sub_zero_eq_sq_mul hf
  change g (a • x + y) = a • g x + g y
  set w : E := g (a • x + y) - (a • g x + g y)
  have hw0 : inner ℝ w w = 0 := by
    dsimp only [w]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hinner]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hw0)

/-- The homogeneous linear part $x \mapsto f(x) - f(0)$ of a distance-scaling map
$f : \mathbb{R}^k \to \mathbb{R}^k$. -/
def similarityLinearPart {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hf : ∀ x y, dist (f x) (f y) = r * dist x y) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := f x - f 0
  map_add' x y := by simpa only [one_smul] using sub_zero_linear_comb hf 1 x y
  map_smul' a x := by
    change f (a • x) - f 0 = a • (f x - f 0)
    simpa only [add_zero, sub_self] using sub_zero_linear_comb hf a x 0

/-- Pointwise evaluation of `similarityLinearPart`: $L(x) = f(x) - f(0)$. -/
@[simp, grind =]
lemma similarityLinearPart_apply {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hf : ∀ x y, dist (f x) (f y) = r * dist x y) (x : EuclideanSpace ℝ (Fin k)) :
    similarityLinearPart hf x = f x - f 0 := rfl

/-- Canonical affine map `EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)` representing a
map $f : \mathbb{R}^k \to \mathbb{R}^k$ satisfying $d(f(x), f(y)) = r\, d(x, y)$ ($r \ge 0$). -/
def similarityAffineMap {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (_hr : 0 ≤ r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y) :
    EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun := f
  linear := similarityLinearPart hf
  map_vadd' p v := by
    change f (v + p) = similarityLinearPart hf v + f p
    have h := (similarityLinearPart hf).map_add v p
    simp only [similarityLinearPart_apply] at h ⊢
    calc
      f (v + p) = (f (v + p) - f 0) + f 0 := (sub_add_cancel _ _).symm
      _ = (f v - f 0) + (f p - f 0) + f 0 := by rw [h]
      _ = (f v - f 0) + f p := by abel

/-- Pointwise evaluation of `similarityAffineMap` equals $f$. -/
@[simp, grind =]
lemma similarityAffineMap_apply {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 ≤ r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (x : EuclideanSpace ℝ (Fin k)) :
    similarityAffineMap hr hf x = f x := rfl

/-- Every map $f : \mathbb{R}^k \to \mathbb{R}^k$ scaling distances by $r \ge 0$ is uniquely
represented by an affine map $A : \mathbb{R}^k \to^{\mathrm{a}} \mathbb{R}^k$. -/
theorem exists_affineMap_of_dist_eq_mul {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 ≤ r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y) :
    ∃! A : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k), ∀ x, f x = A x :=
  ⟨similarityAffineMap hr hf, fun _ ↦ rfl, fun _ hA ↦ AffineMap.ext fun x ↦ (hA x).symm⟩

/-- Every Euclidean similarity (`IsSimilarityWith r f`) is uniquely represented by an affine map. -/
theorem IsSimilarityWith.existsUnique_affineMap {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hf : IsSimilarityWith r f) :
    ∃! A : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k), ∀ x, f x = A x :=
  exists_affineMap_of_dist_eq_mul hf.nonneg hf.dist_eq

/-- Any map $f : \mathbb{R}^k \to \mathbb{R}^k$ satisfying $d(f(x), f(y)) = r\, d(x, y)$ ($r \ge 0$)
preserves affine combinations: $f((1 - t)x + t y) = (1 - t) f(x) + t f(y)$ for all $t \in
\mathbb{R}$. -/
theorem map_convex_combo_of_dist_eq_mul {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 ≤ r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin k)) :
    f ((1 - t) • x + t • y) = (1 - t) • f x + t • f y := by
  simpa only [similarityAffineMap_apply, AffineMap.lineMap_apply_module] using
    AffineMap.apply_lineMap (similarityAffineMap hr hf) x y t

/-- Every Euclidean similarity preserves affine combinations
$f((1 - t)x + t y) = (1 - t) f(x) + t f(y)$ for all $t \in \mathbb{R}$. -/
theorem IsSimilarityWith.map_convex_combo {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hf : IsSimilarityWith r f) (t : ℝ) (x y : EuclideanSpace ℝ (Fin k)) :
    f ((1 - t) • x + t • y) = (1 - t) • f x + t • f y :=
  map_convex_combo_of_dist_eq_mul hf.nonneg hf.dist_eq t x y

/-- For $r > 0$, the homogeneous linear part $x \mapsto f(x) - f(0)$ of a distance-scaling map on
$\mathbb{R}^k$ is injective and therefore bijective by finite-dimensionality. -/
noncomputable def similarityLinearEquiv {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y) :
    EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearEquiv.ofBijective (similarityLinearPart hf) <| by
    have hinj : Function.Injective (similarityLinearPart hf) := fun x y hxy ↦ by
      simp only [similarityLinearPart_apply] at hxy
      have hdist : r * dist x y = 0 := by rw [← hf x y, sub_left_inj.mp hxy, dist_self]
      exact dist_eq_zero.mp ((mul_eq_zero.mp hdist).resolve_left hr.ne')
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Forward evaluation of `similarityLinearEquiv`: $L(x) = f(x) - f(0)$. -/
@[simp, grind =]
lemma similarityLinearEquiv_apply {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (x : EuclideanSpace ℝ (Fin k)) :
    similarityLinearEquiv hr hf x = f x - f 0 := rfl

/-- Bijective affine equivalence `EuclideanSpace ℝ (Fin k) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin k)` induced
by a Euclidean similarity $f$ with positive ratio $r > 0$. -/
noncomputable def similarityAffineEquiv {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y) :
    EuclideanSpace ℝ (Fin k) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun := f
  invFun y := (similarityLinearEquiv hr hf).symm (y - f 0)
  left_inv x := by
    dsimp only
    rw [← similarityLinearEquiv_apply hr hf x, (similarityLinearEquiv hr hf).symm_apply_apply]
  right_inv y := by
    dsimp only
    have hy : f ((similarityLinearEquiv hr hf).symm (y - f 0)) - f 0 = y - f 0 := by
      rw [← similarityLinearEquiv_apply hr hf, (similarityLinearEquiv hr hf).apply_symm_apply]
    exact sub_left_inj.mp hy
  linear := similarityLinearEquiv hr hf
  map_vadd' := (similarityAffineMap hr.le hf).map_vadd'

/-- Forward evaluation of `similarityAffineEquiv` equals $f$. -/
@[simp, grind =]
lemma similarityAffineEquiv_apply {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (x : EuclideanSpace ℝ (Fin k)) :
    similarityAffineEquiv hr hf x = f x := rfl

/-- Left inverse identity `(similarityAffineEquiv hr hf).symm (f x) = x`. -/
lemma similarityAffineEquiv_symm_apply_apply {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (x : EuclideanSpace ℝ (Fin k)) :
    (similarityAffineEquiv hr hf).symm (f x) = x := by
  simpa only [similarityAffineEquiv_apply] using (similarityAffineEquiv hr hf).symm_apply_apply x

/-- Right inverse identity `f ((similarityAffineEquiv hr hf).symm y) = y`. -/
lemma apply_similarityAffineEquiv_symm {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (y : EuclideanSpace ℝ (Fin k)) :
    f ((similarityAffineEquiv hr hf).symm y) = y := by
  simpa only [similarityAffineEquiv_apply] using (similarityAffineEquiv hr hf).apply_symm_apply y

/-- The inverse of `similarityAffineEquiv hr hf` scales distances by $r^{-1}$. -/
theorem dist_similarityAffineEquiv_symm {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (x y : EuclideanSpace ℝ (Fin k)) :
    dist ((similarityAffineEquiv hr hf).symm x) ((similarityAffineEquiv hr hf).symm y) =
      r⁻¹ * dist x y := by
  set e := similarityAffineEquiv hr hf
  have h := hf (e.symm x) (e.symm y)
  rw [apply_similarityAffineEquiv_symm hr hf x, apply_similarityAffineEquiv_symm hr hf y] at h
  calc
    dist (e.symm x) (e.symm y) = r⁻¹ * (r * dist (e.symm x) (e.symm y)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    _ = r⁻¹ * dist x y := by rw [← h]

/-- Homeomorphism `EuclideanSpace ℝ (Fin k) ≃ₜ EuclideanSpace ℝ (Fin k)` induced by a Euclidean
similarity $f$ with positive ratio $r > 0$. -/
noncomputable def similarityHomeomorph {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y) :
    EuclideanSpace ℝ (Fin k) ≃ₜ EuclideanSpace ℝ (Fin k) where
  toFun := f
  invFun := (similarityAffineEquiv hr hf).symm
  left_inv := similarityAffineEquiv_symm_apply_apply hr hf
  right_inv := apply_similarityAffineEquiv_symm hr hf
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal r) fun x y ↦ by
      rw [Real.coe_toNNReal r hr.le, hf x y]).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal r⁻¹) fun x y ↦ by
      rw [Real.coe_toNNReal r⁻¹ (inv_nonneg.mpr hr.le)]
      exact (dist_similarityAffineEquiv_symm hr hf x y).le).continuous

/-- Forward evaluation of `similarityHomeomorph` equals $f$. -/
@[simp, grind =]
lemma similarityHomeomorph_apply {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (x : EuclideanSpace ℝ (Fin k)) :
    similarityHomeomorph hr hf x = f x := rfl

/-- Coercion of `(similarityHomeomorph hr hf).symm` agrees with
`(similarityAffineEquiv hr hf).symm`. -/
@[simp, grind =]
lemma similarityHomeomorph_symm_apply {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (y : EuclideanSpace ℝ (Fin k)) :
    (similarityHomeomorph hr hf).symm y = (similarityAffineEquiv hr hf).symm y := rfl

/-- Left inverse identity `(similarityHomeomorph hr hf).symm (f x) = x`. -/
lemma similarityHomeomorph_symm_apply_apply {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (x : EuclideanSpace ℝ (Fin k)) :
    (similarityHomeomorph hr hf).symm (f x) = x :=
  similarityAffineEquiv_symm_apply_apply hr hf x

/-- Right inverse identity `f ((similarityHomeomorph hr hf).symm y) = y`. -/
lemma apply_similarityHomeomorph_symm {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (y : EuclideanSpace ℝ (Fin k)) :
    f ((similarityHomeomorph hr hf).symm y) = y :=
  apply_similarityAffineEquiv_symm hr hf y

/-- The inverse of `similarityHomeomorph hr hf` scales distances by $r^{-1}$. -/
theorem dist_similarityHomeomorph_symm {k : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hr : 0 < r) (hf : ∀ x y, dist (f x) (f y) = r * dist x y)
    (x y : EuclideanSpace ℝ (Fin k)) :
    dist ((similarityHomeomorph hr hf).symm x) ((similarityHomeomorph hr hf).symm y) =
      r⁻¹ * dist x y :=
  dist_similarityAffineEquiv_symm hr hf x y

end EuclideanSimilarities

/-! ### Kigami Symbolic Coding and Post-Critically Finite Sets -/

section KigamiPcf

/-- For any symbolic coding map $\pi : (\mathbb{N} \to \Sigma) \to X$ onto $K$, the intersection
$\bigcap_{k \ge 1} F_{\omega_1 \cdots \omega_k}(K)$ over strictly positive word lengths $k + 1$
equals $\{\pi(\omega)\}$. -/
theorem iInter_ifsCell_seqRestrict_eq_singleton {Sigma X : Type*} {F : Sigma → X → X}
    {K : Set X} {π : (ℕ → Sigma) → X} (hπ : Dynamics.IsCodingMap F K π) (ω : ℕ → Sigma) :
    (⋂ k : ℕ, Dynamics.ifsCell F K (Dynamics.seqRestrict ω (k + 1))) = {π ω} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr <|
    mem_iInter.mpr fun k ↦ hπ.mem_ifsCell_seqRestrict ω (k + 1))
  have hx0 : x ∈ K := Dynamics.ifsCell_subset_of_mapsTo hπ.image_subset
    (Dynamics.seqRestrict ω 1) (mem_iInter.mp hx 0)
  have hx_all : x ∈ ⋂ n : ℕ, Dynamics.ifsCell F K (Dynamics.seqRestrict ω n) :=
    mem_iInter.mpr fun | 0 => by simpa using hx0 | k + 1 => mem_iInter.mp hx k
  rwa [hπ.iInter_ifsCell_eq ω] at hx_all

/-- Explicit union formula $V_k = \bigcup_{\omega \in \Sigma^k} F_\omega(V_0^*)$ for the level-$k$
vertex set of $(F, K, \pi)$. -/
theorem ifsVertexSet_eq_iUnion_wordsOfLength {Sigma X : Type*} (F : Sigma → X → X) (K : Set X)
    (π : (ℕ → Sigma) → X) (k : ℕ) :
    Dynamics.ifsVertexSet F K π k =
      ⋃ w ∈ Dynamics.wordsOfLength Sigma k,
        Dynamics.wordMap F w '' Dynamics.ifsBoundary F K π :=
  Dynamics.ifsVertexSet_eq_iUnion_ifsBoundary F K π k

/-- Monotonicity $V_0^* \subseteq V_1 \subseteq V_2 \subseteq \cdots$ of the Kigami vertex
hierarchy for any symbolic coding map (and in particular for any p.c.f. IFS). -/
theorem pcf_vertexSet_mono {Sigma X : Type*} {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (hπ : Dynamics.IsCodingMap F K π) :
    Monotone (Dynamics.ifsVertexSet F K π) :=
  Dynamics.monotone_ifsVertexSet hπ

/-- Monotonicity of `Dynamics.ifsVertexSet` directly from `Dynamics.IsPcfIFS`. -/
theorem IsPcfIFS_vertexSet_mono {Sigma X : Type*} [PseudoEMetricSpace X] {r : ℝ≥0}
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (h : Dynamics.IsPcfIFS r F K π) :
    Monotone (Dynamics.ifsVertexSet F K π) :=
  Dynamics.monotone_ifsVertexSet h.isCodingMap

/-- Kigami's cell intersection identity: for distinct words $w_1 \ne w_2$ of equal positive length
$k \ge 1$ in an injective IFS with coding map $\pi$,
$F_{w_1}(K) \cap F_{w_2}(K) = F_{w_1}(V_0^*) \cap F_{w_2}(V_0^*)$. -/
theorem pcf_cell_inter_eq_boundary_inter {Sigma X : Type*} {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (hπ : Dynamics.IsCodingMap F K π) (hinj : Dynamics.IsInjectiveIFS F)
    {k : ℕ} (_hk : 1 ≤ k) {w₁ w₂ : Dynamics.Word Sigma}
    (hw₁ : w₁ ∈ Dynamics.wordsOfLength Sigma k) (hw₂ : w₂ ∈ Dynamics.wordsOfLength Sigma k)
    (hne : w₁ ≠ w₂) :
    Dynamics.ifsCell F K w₁ ∩ Dynamics.ifsCell F K w₂ =
      Dynamics.wordMap F w₁ '' Dynamics.ifsBoundary F K π ∩
        Dynamics.wordMap F w₂ '' Dynamics.ifsBoundary F K π :=
  Dynamics.ifsCell_inter_ifsCell_eq_of_ne hπ hinj (hw₁.trans hw₂.symm) hne

end KigamiPcf

/-! ### Axis-Aligned Box Covers, Box Dimensions, Hausdorff Comparison, and Hölder Continuity -/

section BoxDimensionAndHolder

/-- The closed axis-aligned cube $\prod_{j = 1}^k [a_j, a_j + \delta] \subseteq \mathbb{R}^k$ with
lower corner $a : \mathrm{Fin}\,k \to \mathbb{R}$ and side length $\delta \in \mathbb{R}$. -/
def axisBox {k : ℕ} (a : Fin k → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ j : Fin k, x j ∈ Set.Icc (a j) (a j + δ)}

/-- Definitional unfolding of `axisBox`. -/
lemma axisBox_def {k : ℕ} (a : Fin k → ℝ) (δ : ℝ) :
    axisBox a δ = {x : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, x j ∈ Set.Icc (a j) (a j + δ)} :=
  rfl

/-- Coordinatewise membership characterization for `axisBox`. -/
@[simp, grind =]
lemma mem_axisBox_iff {k : ℕ} {a : Fin k → ℝ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ axisBox a δ ↔ ∀ j : Fin k, a j ≤ x j ∧ x j ≤ a j + δ := Iff.rfl

/-- Increasing the side length from $\delta_1$ to $\delta_2 \ge \delta_1$ enlarges `axisBox`. -/
lemma axisBox_mono {k : ℕ} (a : Fin k → ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    axisBox a δ₁ ⊆ axisBox a δ₂ := fun _ hx j ↦ ⟨(hx j).1, (hx j).2.trans (by linarith)⟩

/-- For $\delta \ge 0$, every axis-aligned box `axisBox a δ` is nonempty. -/
lemma nonempty_axisBox {k : ℕ} (a : Fin k → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (axisBox a δ).Nonempty := ⟨WithLp.toLp 2 a, fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right hδ⟩⟩

/-- Existence of a finite cover of any bounded set $F \subseteq \mathbb{R}^k$ by axis-aligned boxes
of positive side length $\delta > 0$. -/
private lemma exists_finset_axisBox_cover {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF : Bornology.IsBounded F) :
    {n : ℕ | ∃ C : Finset (Fin k → ℝ), C.card = n ∧ F ⊆ ⋃ a ∈ C, axisBox a δ}.Nonempty := by
  rcases (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin k))).mp hF with ⟨R, hR⟩
  let M : ℝ := max R 0
  let m : ℕ := ⌊2 * M / δ⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hcover_len : 2 * M ≤ (m : ℝ) * δ := by
    have hlt : 2 * M / δ < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
    exact ((div_lt_iff₀ hδ).mp hlt).le
  let grid : Finset (Fin k → ℝ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.range m).image (fun idx j ↦ -M + (idx j : ℝ) * δ)
  refine ⟨grid.card, grid, rfl, fun x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ M := by
    have hxB := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    exact hxB.trans (le_max_left R 0)
  have hcoord : ∀ j : Fin k, -M ≤ x j ∧ x j ≤ M := fun j ↦ by
    have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    exact abs_le.mp (hj.trans hx_norm)
  let idx : Fin k → ℕ := fun j ↦ min ⌊(x j + M) / δ⌋₊ (m - 1)
  have hidx_mem : idx ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range m :=
    Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr <|
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos Nat.zero_lt_one)
  refine mem_iUnion₂.mpr ⟨fun j ↦ -M + (idx j : ℝ) * δ,
    Finset.mem_image_of_mem _ hidx_mem, fun j ↦ ?_⟩
  rw [Set.mem_Icc]
  dsimp only
  have hnonneg : 0 ≤ (x j + M) / δ := div_nonneg (by linarith [(hcoord j).1]) hδ.le
  rcases le_total ⌊(x j + M) / δ⌋₊ (m - 1) with hle | hge
  · have hidx_eq : idx j = ⌊(x j + M) / δ⌋₊ := min_eq_left hle
    have h1 := (le_div_iff₀ hδ).mp (hidx_eq ▸ Nat.floor_le hnonneg : (idx j : ℝ) ≤ _)
    have h2 := (div_lt_iff₀ hδ).mp (hidx_eq ▸ Nat.lt_floor_add_one _ : _ < (idx j : ℝ) + 1)
    exact ⟨by linarith, by linarith⟩
  · have hidx_eq : idx j = m - 1 := min_eq_right hge
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (⌊(x j + M) / δ⌋₊ : ℝ) := by exact_mod_cast hge
    have h1 := (le_div_iff₀ hδ).mp (hm1_le.trans (Nat.floor_le hnonneg))
    have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
    rw [hidx_eq]
    have htop : -M + ((m - 1 : ℕ) : ℝ) * δ + δ = -M + (m : ℝ) * δ := by
      calc
        -M + ((m - 1 : ℕ) : ℝ) * δ + δ = -M + (((m - 1 : ℕ) : ℝ) + 1) * δ := by ring
        _ = -M + (m : ℝ) * δ := by rw [hm_cast]
    exact ⟨by linarith, by linarith [(hcoord j).2]⟩

/-- The minimum number $N_\delta(F)$ of closed axis-aligned cubes of side length $\delta$ covering
$F \subseteq \mathbb{R}^k$ when $0 < \delta$ and $F$ is bounded, and $0$ otherwise. -/
noncomputable def axisBoxCoverNumber {k : ℕ} (δ : ℝ) (F : Set (EuclideanSpace ℝ (Fin k))) : ℕ := by
  classical
  exact if 0 < δ ∧ Bornology.IsBounded F then
    sInf {n : ℕ | ∃ C : Finset (Fin k → ℝ), C.card = n ∧ F ⊆ ⋃ a ∈ C, axisBox a δ}
  else 0

/-- Definitional unfolding of `axisBoxCoverNumber` on bounded sets for $\delta > 0$. -/
theorem axisBoxCoverNumber_eq_sInf {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF : Bornology.IsBounded F) :
    axisBoxCoverNumber δ F =
      sInf {n : ℕ | ∃ C : Finset (Fin k → ℝ), C.card = n ∧ F ⊆ ⋃ a ∈ C, axisBox a δ} := by
  unfold axisBoxCoverNumber
  split_ifs with h
  · rfl
  · exact (h ⟨hδ, hF⟩).elim

/-- For $\delta \le 0$, `axisBoxCoverNumber δ F = 0`. -/
lemma axisBoxCoverNumber_of_nonpos {k : ℕ} {δ : ℝ} (hδ : δ ≤ 0)
    (F : Set (EuclideanSpace ℝ (Fin k))) : axisBoxCoverNumber δ F = 0 := by
  unfold axisBoxCoverNumber
  split_ifs with h
  · exact (h.1.not_ge hδ).elim
  · rfl

/-- For unbounded sets $F$, `axisBoxCoverNumber δ F = 0`. -/
lemma axisBoxCoverNumber_of_not_isBounded {k : ℕ} (δ : ℝ)
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF : ¬ Bornology.IsBounded F) :
    axisBoxCoverNumber δ F = 0 := by
  unfold axisBoxCoverNumber
  split_ifs with h
  · exact (hF h.2).elim
  · rfl

/-- Upper bound on `axisBoxCoverNumber` from any explicit finite axis-box cover. -/
theorem axisBoxCoverNumber_le_card {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF : Bornology.IsBounded F)
    {C : Finset (Fin k → ℝ)} (hcov : F ⊆ ⋃ a ∈ C, axisBox a δ) :
    axisBoxCoverNumber δ F ≤ C.card := by
  rw [axisBoxCoverNumber_eq_sInf hδ hF]; exact Nat.sInf_le ⟨C, rfl, hcov⟩

/-- Existence of an optimal finite cover of $F$ by `axisBoxCoverNumber δ F` axis-aligned boxes of
side length $\delta$. -/
theorem exists_finset_card_eq_axisBoxCoverNumber {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF : Bornology.IsBounded F) :
    ∃ C : Finset (Fin k → ℝ),
      C.card = axisBoxCoverNumber δ F ∧ F ⊆ ⋃ a ∈ C, axisBox a δ := by
  rw [axisBoxCoverNumber_eq_sInf hδ hF]
  exact Nat.sInf_mem (exists_finset_axisBox_cover hδ hF)

/-- For any nonempty bounded set $F \subseteq \mathbb{R}^k$ and $\delta > 0$,
`axisBoxCoverNumber δ F ≥ 1`. -/
lemma axisBoxCoverNumber_pos {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F) :
    0 < axisBoxCoverNumber δ F := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_card_eq_axisBoxCoverNumber hδ hF_bdd
  rcases hF_ne with ⟨x, hx⟩
  rcases mem_iUnion₂.mp (hcov hx) with ⟨a, haC, _⟩
  exact hcard ▸ Finset.card_pos.mpr ⟨a, haC⟩

/-- Subset monotonicity of `axisBoxCoverNumber` for bounded sets at scale $\delta > 0$. -/
theorem axisBoxCoverNumber_mono_set {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {E F : Set (EuclideanSpace ℝ (Fin k))} (hEF : E ⊆ F) (hF : Bornology.IsBounded F) :
    axisBoxCoverNumber δ E ≤ axisBoxCoverNumber δ F := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_card_eq_axisBoxCoverNumber hδ hF
  exact hcard ▸ axisBoxCoverNumber_le_card hδ (hF.subset hEF) (hEF.trans hcov)

/-- Scale antitonicity of `axisBoxCoverNumber`: for $0 < \delta_1 \le \delta_2$,
$N_{\delta_2}(F) \le N_{\delta_1}(F)$. -/
theorem axisBoxCoverNumber_anti {k : ℕ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (F : Set (EuclideanSpace ℝ (Fin k))) :
    axisBoxCoverNumber δ₂ F ≤ axisBoxCoverNumber δ₁ F := by
  by_cases hF : Bornology.IsBounded F
  · obtain ⟨C, hcard, hcov⟩ := exists_finset_card_eq_axisBoxCoverNumber hδ₁ hF
    exact hcard ▸ axisBoxCoverNumber_le_card (hδ₁.trans_le hδ) hF
      (hcov.trans <| iUnion₂_mono fun a _ ↦ axisBox_mono a hδ)
  · simp [axisBoxCoverNumber_of_not_isBounded _ hF]

private lemma dist_le_sqrt_mul_of_mem_axisBox {k : ℕ} {a : Fin k → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {x y : EuclideanSpace ℝ (Fin k)} (hx : x ∈ axisBox a δ) (hy : y ∈ axisBox a δ) :
    dist x y ≤ Real.sqrt (k : ℝ) * δ := by
  have hsq : dist x y ^ 2 ≤ (Real.sqrt (k : ℝ) * δ) ^ 2 := by
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc
      ∑ j : Fin k, ‖(x - y) j‖ ^ 2 ≤ ∑ _j : Fin k, δ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        rcases mem_axisBox_iff.mp hx j with ⟨hx1, hx2⟩
        rcases mem_axisBox_iff.mp hy j with ⟨hy1, hy2⟩
        have habs : |x j - y j| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (k : ℝ) * δ ^ 2 := by simp
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ)).mp hsq

private lemma coveringNumber_le_axisBoxCoverNumber {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF : Bornology.IsBounded F) :
    Metric.coveringNumber (Real.toNNReal (Real.sqrt (k : ℝ) * δ)) F ≤
      (axisBoxCoverNumber δ F : ℕ∞) := by
  classical
  obtain ⟨C, hcard, hcov⟩ := exists_finset_card_eq_axisBoxCoverNumber hδ hF
  let C' : Finset (Fin k → ℝ) := C.filter fun a ↦ (F ∩ axisBox a δ).Nonempty
  have hchoose : ∀ a : C', ∃ p ∈ F, p ∈ axisBox a.1 δ := fun a ↦
    let ⟨p, hpF, hpB⟩ := (Finset.mem_filter.mp a.2).2; ⟨p, hpF, hpB⟩
  choose rep hrepF hrepB using hchoose
  let D : Set (EuclideanSpace ℝ (Fin k)) := Set.range rep
  have hD_cov : IsCover (Real.toNNReal (Real.sqrt (k : ℝ) * δ)) F D := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro x hxF
    rcases mem_iUnion₂.mp (hcov hxF) with ⟨a, haC, hxa⟩
    let a' : C' := ⟨a, Finset.mem_filter.mpr ⟨haC, ⟨x, hxF, hxa⟩⟩⟩
    refine mem_iUnion₂.mpr ⟨rep a', mem_range_self a', ?_⟩
    rw [mem_closedBall, Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg _) hδ.le)]
    exact dist_le_sqrt_mul_of_mem_axisBox hδ.le hxa (hrepB a')
  calc
    Metric.coveringNumber (Real.toNNReal (Real.sqrt (k : ℝ) * δ)) F ≤ D.encard :=
      hD_cov.coveringNumber_le_encard (range_subset_iff.mpr hrepF)
    _ ≤ (C'.card : ℕ∞) := by
      rw [show D = rep '' (Set.univ : Set C') from image_univ.symm]
      exact (encard_image_le rep Set.univ).trans_eq (by simp)
    _ ≤ (C.card : ℕ∞) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ = (axisBoxCoverNumber δ F : ℕ∞) := by rw [hcard]

private lemma axisBoxCoverNumber_le_packingNumber {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF : Bornology.IsBounded F) :
    (axisBoxCoverNumber δ F : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal (δ / 2)) F := by
  let ε : ℝ≥0 := Real.toNNReal (δ / 2)
  have hε_coe : (ε : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
  by_cases htop : Metric.packingNumber ε F = ⊤
  · rw [htop]; exact le_top
  · have hcov_max : IsCover ε F (Metric.maximalSeparatedSet ε F) :=
      Metric.isCover_maximalSeparatedSet htop
    have hfin_max : (Metric.maximalSeparatedSet ε F).Finite := by
      rw [← Set.encard_ne_top_iff, Metric.encard_maximalSeparatedSet htop]; exact htop
    let S : Finset (EuclideanSpace ℝ (Fin k)) := hfin_max.toFinset
    let C : Finset (Fin k → ℝ) := by classical exact S.image fun y j ↦ y j - δ / 2
    have hF_sub : F ⊆ ⋃ a ∈ C, axisBox a δ := by
      intro x hxF
      rw [isCover_iff_subset_iUnion_closedBall] at hcov_max
      rcases mem_iUnion₂.mp (hcov_max hxF) with ⟨y, hyM, hxy⟩
      have hyS : y ∈ S := (Set.Finite.mem_toFinset hfin_max).mpr hyM
      refine mem_iUnion₂.mpr ⟨fun j ↦ y j - δ / 2,
        by classical exact Finset.mem_image_of_mem _ hyS, fun j ↦ ?_⟩
      rw [mem_closedBall, dist_eq_norm, hε_coe] at hxy
      have h1 : |x j - y j| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
      rcases abs_sub_le_iff.mp (h1.trans hxy) with ⟨_, _⟩
      exact ⟨by linarith, by linarith⟩
    have hle_card : axisBoxCoverNumber δ F ≤ S.card :=
      (axisBoxCoverNumber_le_card hδ hF hF_sub).trans (by classical exact Finset.card_image_le)
    calc
      (axisBoxCoverNumber δ F : ℕ∞) ≤ (S.card : ℕ∞) := Nat.cast_le.mpr hle_card
      _ = (Metric.maximalSeparatedSet ε F).encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      _ = Metric.packingNumber ε F := Metric.encard_maximalSeparatedSet htop

private lemma log_one_div_eq_neg_log (δ : ℝ) : Real.log (1 / δ) = -Real.log δ := by
  rw [one_div, Real.log_inv]

private lemma axisBoxCoverNumber_fin_zero {δ : ℝ} (hδ : 0 < δ)
    {F : Set (EuclideanSpace ℝ (Fin 0))} (hF_ne : F.Nonempty) :
    axisBoxCoverNumber δ F = 1 := by
  have hF_bdd : Bornology.IsBounded F := F.toFinite.isBounded
  refine le_antisymm ?_ (Nat.succ_le_of_lt (axisBoxCoverNumber_pos hδ hF_ne hF_bdd))
  have hcov : F ⊆ ⋃ a ∈ ({Fin.elim0} : Finset (Fin 0 → ℝ)), axisBox a δ := fun _ _ ↦
    mem_iUnion₂.mpr ⟨Fin.elim0, Finset.mem_singleton_self _, fun j ↦ Fin.elim0 j⟩
  simpa using axisBoxCoverNumber_le_card hδ hF_bdd hcov

/-- Logarithmic `liminf` characterization of lower box-counting dimension in $\mathbb{R}^k$ via
axis-aligned $\delta$-boxes: for any nonempty bounded $F \subseteq \mathbb{R}^k$,
$\underline{\dim}_{\mathrm{B}}(F) =
\liminf_{\delta \to 0^+} \frac{\log N_\delta(F)}{\log(1/\delta)}$. -/
theorem lowerBoxDim_eq_liminf_axisBoxCoverNumber {k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F) :
    Metric.lowerBoxDim F =
      Filter.liminf
        (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (axisBoxCoverNumber δ F : ℝ) / Real.log (1 / δ)))
        (𝓝[>] 0) := by
  simp_rw [log_one_div_eq_neg_log]
  cases k with
  | zero =>
    rw [F.toFinite.lowerBoxDim_eq_zero]
    have hev : (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (axisBoxCoverNumber δ F : ℝ) / (-Real.log δ)))
        =ᶠ[𝓝[>] 0] fun _ : ℝ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [axisBoxCoverNumber_fin_zero (mem_Ioi.mp hδ) hF_ne]; simp
    rw [Filter.liminf_congr hev, liminf_const]
  | succ m =>
    have hk_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact Metric.lowerBoxDim_eq_liminf_log_div_neg_log hF_bdd (by norm_num : (0 : ℝ) < 1 / 2)
      hk_pos zero_lt_one
      (fun ρ hρ ↦ coveringNumber_le_axisBoxCoverNumber hρ.1 hF_bdd)
      (fun ρ hρ ↦ by
        simpa only [one_div, inv_mul_eq_div] using axisBoxCoverNumber_le_packingNumber hρ.1 hF_bdd)

/-- Logarithmic `limsup` characterization of upper box-counting dimension in $\mathbb{R}^k$ via
axis-aligned $\delta$-boxes: for any nonempty bounded $F \subseteq \mathbb{R}^k$,
$\overline{\dim}_{\mathrm{B}}(F) =
\limsup_{\delta \to 0^+} \frac{\log N_\delta(F)}{\log(1/\delta)}$. -/
theorem upperBoxDim_eq_limsup_axisBoxCoverNumber {k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F) :
    Metric.upperBoxDim F =
      Filter.limsup
        (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (axisBoxCoverNumber δ F : ℝ) / Real.log (1 / δ)))
        (𝓝[>] 0) := by
  simp_rw [log_one_div_eq_neg_log]
  cases k with
  | zero =>
    rw [F.toFinite.upperBoxDim_eq_zero]
    have hev : (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (axisBoxCoverNumber δ F : ℝ) / (-Real.log δ)))
        =ᶠ[𝓝[>] 0] fun _ : ℝ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [axisBoxCoverNumber_fin_zero (mem_Ioi.mp hδ) hF_ne]; simp
    rw [Filter.limsup_congr hev, limsup_const]
  | succ m =>
    have hk_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact Metric.upperBoxDim_eq_limsup_log_div_neg_log hF_bdd (by norm_num : (0 : ℝ) < 1 / 2)
      hk_pos zero_lt_one
      (fun ρ hρ ↦ coveringNumber_le_axisBoxCoverNumber hρ.1 hF_bdd)
      (fun ρ hρ ↦ by
        simpa only [one_div, inv_mul_eq_div] using axisBoxCoverNumber_le_packingNumber hρ.1 hF_bdd)

private lemma scale_factor_tendsto_and_mul_eq {M : ℕ → ℕ} {c r : ℝ}
    (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) :
    let u : ℕ → ℝ := fun n ↦ ((n : ℝ) * (-Real.log r)) / Real.log (1 / (c * r ^ n))
    Tendsto u atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop, 0 < u n) ∧
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (Real.log (M n : ℝ) / Real.log (1 / (c * r ^ n))) =
          ENNReal.ofReal (u n) *
            ENNReal.ofReal (Real.log (M n : ℝ) / ((n : ℝ) * (-Real.log r)))) := by
  intro u
  have hneg_log_r_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (-Real.log c) / ((n : ℝ) * (-Real.log r)))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (-Real.log c) / (-Real.log r) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        ((-Real.log c) / (-Real.log r))
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (-Real.log c) / (-Real.log r) * (n : ℝ)⁻¹)
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.add h0
    refine h1.congr fun n ↦ ?_
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  have hu_eq :
      (fun n : ℕ ↦ ((1 : ℝ) + (-Real.log c) / ((n : ℝ) * (-Real.log r)))⁻¹) =ᶠ[atTop] u := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden : (n : ℝ) * (-Real.log r) ≠ 0 := (mul_pos hn_pos hneg_log_r_pos).ne'
    dsimp [u]
    rw [one_div, Real.log_inv, Real.log_mul hc.ne' (pow_pos hr0 n).ne', Real.log_pow]
    set A : ℝ := (n : ℝ) * (-Real.log r)
    have hlog_eq : -(Real.log c + (n : ℝ) * Real.log r) = -Real.log c + A := by dsimp [A]; ring
    rw [hlog_eq]
    have hadd : (1 : ℝ) + (-Real.log c) / A = (-Real.log c + A) / A := by
      field_simp [hden]; ring
    rw [hadd, inv_div]
  have hu_tendsto : Tendsto u atTop (𝓝 1) := by
    have hinv_inv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (-Real.log c) / ((n : ℝ) * (-Real.log r)))⁻¹)
        atTop (𝓝 1) := by simpa using hinv.inv₀ one_ne_zero
    exact hinv_inv.congr' hu_eq
  have h_ev_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (1 / (c * r ^ n)) ∧ 0 < u n := by
    have htend0 : Tendsto (fun n : ℕ ↦ c * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul c
    filter_upwards [eventually_ge_atTop 1,
      htend0.eventually (gt_mem_nhds zero_lt_one)] with n hn hlt1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_pos : 0 < Real.log (1 / (c * r ^ n)) := by
      rw [one_div, Real.log_inv]
      exact neg_pos.mpr (Real.log_neg (mul_pos hc (pow_pos hr0 n)) hlt1)
    exact ⟨hlog_pos, div_pos (mul_pos hn_pos hneg_log_r_pos) hlog_pos⟩
  refine ⟨hu_tendsto, h_ev_pos.mono fun _ h ↦ h.2, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h_ev_pos] with n hn ⟨hlog_pos, hu_pos⟩
  have hden : (n : ℝ) * (-Real.log r) ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) hneg_log_r_pos).ne'
  rw [← ENNReal.ofReal_mul hu_pos.le]
  congr 1
  dsimp [u]
  set A : ℝ := (n : ℝ) * (-Real.log r)
  set B : ℝ := Real.log (1 / (c * r ^ n))
  calc
    Real.log (M n : ℝ) / B = (A / B) * (Real.log (M n : ℝ) / A) := by
      field_simp [hden, hlog_pos.ne']

private lemma liminf_eq_of_eventually_ofReal_mul {f g : ℕ → ℝ≥0∞} {u : ℕ → ℝ}
    (hu_tendsto : Tendsto u atTop (𝓝 1)) (hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n)
    (hfg : ∀ᶠ n : ℕ in atTop, g n = ENNReal.ofReal (u n) * f n) :
    Filter.liminf f atTop = Filter.liminf g atTop := by
  have hle : ∀ {p q : ℕ → ℝ≥0∞} {v : ℕ → ℝ},
      Tendsto v atTop (𝓝 1) → (∀ᶠ n : ℕ in atTop, q n = ENNReal.ofReal (v n) * p n) →
      Filter.liminf p atTop ≤ Filter.liminf q atTop := by
    intro p q v hv hqp
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    rcases eventually_atTop.mp (eventually_lt_of_lt_liminf ha (by isBoundedDefault)) with ⟨N₁, hN₁⟩
    have hstep : ∀ m : ℕ,
        ENNReal.ofReal ((1 : ℝ) - 1 / ((m : ℝ) + 2)) * a ≤ Filter.liminf q atTop := fun m ↦ by
      have hlt1 : (1 : ℝ) - 1 / ((m : ℝ) + 2) < 1 := by
        linarith [show (0 : ℝ) < 1 / (m + 2) by positivity]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop N₁, hqp, hv.eventually (lt_mem_nhds hlt1)]
        with n hn hqn hvn
      exact (mul_le_mul (ENNReal.ofReal_le_ofReal hvn.le) (hN₁ n hn).le zero_le zero_le).trans_eq
        hqn.symm
    have hr1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0
      rw [sub_zero] at hsub
      exact hsub.congr fun m ↦ by push_cast; ring
    have hof : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) - 1 / ((m : ℝ) + 2))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hr1
    exact le_of_tendsto (by simpa using ENNReal.Tendsto.mul_const hof (Or.inr ha.ne_top))
      (Eventually.of_forall hstep)
  refine le_antisymm (hle hu_tendsto hfg) (hle (by simpa using hu_tendsto.inv₀ one_ne_zero) ?_)
  filter_upwards [hu_pos, hfg] with n hun hgn
  rw [hgn, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hun.le),
    inv_mul_cancel₀ hun.ne', ENNReal.ofReal_one, one_mul]

private lemma limsup_eq_of_eventually_ofReal_mul {f g : ℕ → ℝ≥0∞} {u : ℕ → ℝ}
    (hu_tendsto : Tendsto u atTop (𝓝 1)) (hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n)
    (hfg : ∀ᶠ n : ℕ in atTop, g n = ENNReal.ofReal (u n) * f n) :
    Filter.limsup f atTop = Filter.limsup g atTop := by
  have hge : ∀ {p q : ℕ → ℝ≥0∞} {v : ℕ → ℝ},
      Tendsto v atTop (𝓝 1) → (∀ᶠ n : ℕ in atTop, q n = ENNReal.ofReal (v n) * p n) →
      Filter.limsup q atTop ≤ Filter.limsup p atTop := by
    intro p q v hv hqp
    refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hpt, htb⟩
    rcases eventually_atTop.mp (eventually_lt_of_limsup_lt hpt (by isBoundedDefault)) with ⟨N₁, hN₁⟩
    have hstep : ∀ m : ℕ,
        Filter.limsup q atTop ≤ ENNReal.ofReal ((1 : ℝ) + 1 / ((m : ℝ) + 1)) * (t : ℝ≥0∞) :=
      fun m ↦ by
        have hgt1 : (1 : ℝ) < (1 : ℝ) + 1 / ((m : ℝ) + 1) := by
          linarith [show (0 : ℝ) < 1 / (m + 1) by positivity]
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_ge_atTop N₁, hqp, hv.eventually (gt_mem_nhds hgt1)]
          with n hn hqn hvn
        rw [hqn]
        exact mul_le_mul (ENNReal.ofReal_le_ofReal hvn.le) (hN₁ n hn).le zero_le zero_le
    have hr1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hof : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) + 1 / ((m : ℝ) + 1))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hr1
    exact (ge_of_tendsto (by simpa using ENNReal.Tendsto.mul_const hof (Or.inr ENNReal.coe_ne_top))
      (Eventually.of_forall hstep)).trans_lt htb
  refine le_antisymm (hge (by simpa using hu_tendsto.inv₀ one_ne_zero) ?_) (hge hu_tendsto hfg)
  filter_upwards [hu_pos, hfg] with n hun hgn
  rw [hgn, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hun.le),
    inv_mul_cancel₀ hun.ne', ENNReal.ofReal_one, one_mul]

/-- Exponential-scale discretization of lower box-counting dimension along scales $c r^n$
($c > 0$, $0 < r < 1$) using axis-aligned box-covering numbers:
$\underline{\dim}_{\mathrm{B}}(F) =
\liminf_{n \to \infty} \frac{\log N_{c r^n}(F)}{\log(1 / (c r^n))}$. -/
theorem lowerBoxDim_eq_liminf_axisBoxCoverNumber_pow {k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F)
    {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) :
    Metric.lowerBoxDim F =
      Filter.liminf
        (fun n : ℕ ↦
          ENNReal.ofReal
            (Real.log (axisBoxCoverNumber (c * r ^ n) F : ℝ) / Real.log (1 / (c * r ^ n))))
        atTop := by
  cases k with
  | zero =>
    rw [F.toFinite.lowerBoxDim_eq_zero]
    have hev : (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (axisBoxCoverNumber (c * r ^ n) F : ℝ) / Real.log (1 / (c * r ^ n))))
        =ᶠ[atTop] fun _ : ℕ ↦ (0 : ℝ≥0∞) := Eventually.of_forall fun n ↦ by
      dsimp only
      rw [axisBoxCoverNumber_fin_zero (mul_pos hc (pow_pos hr0 n)) hF_ne]; simp
    rw [Filter.liminf_congr hev, liminf_const]
  | succ m =>
    let N : ℝ → ℕ := fun ρ ↦ axisBoxCoverNumber (c * ρ) F
    have hk_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hc1 : 0 < (1 / 2 : ℝ) * c := mul_pos (by norm_num) hc
    have hc2 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) * c := mul_pos hk_pos hc
    have hlim :
        Metric.lowerBoxDim F =
          Filter.liminf (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ)))
            (𝓝[>] 0) :=
      Metric.lowerBoxDim_eq_liminf_log_div_neg_log hF_bdd hc1 hc2 zero_lt_one
        (fun ρ hρ ↦ by
          have hcov := coveringNumber_le_axisBoxCoverNumber (mul_pos hc hρ.1) hF_bdd
          rwa [← mul_assoc] at hcov)
        (fun ρ hρ ↦ by
          have hpack := axisBoxCoverNumber_le_packingNumber (mul_pos hc hρ.1) hF_bdd
          have heq : (1 / 2 : ℝ) * c * ρ = c * ρ / 2 := by ring
          rwa [← heq] at hpack)
    rw [hlim, Metric.liminf_log_div_neg_log_eq_liminf_pow hr0 hr1
      (fun ρ₁ ρ₂ hρ₁ h12 _ ↦
        axisBoxCoverNumber_anti (mul_pos hc hρ₁) (mul_le_mul_of_nonneg_left h12 hc.le) F)]
    obtain ⟨hu, hu_pos, hfg⟩ :=
      scale_factor_tendsto_and_mul_eq (M := fun n ↦ axisBoxCoverNumber (c * r ^ n) F) hc hr0 hr1
    exact liminf_eq_of_eventually_ofReal_mul hu hu_pos hfg

/-- Exponential-scale discretization of upper box-counting dimension along scales $c r^n$
($c > 0$, $0 < r < 1$) using axis-aligned box-covering numbers:
$\overline{\dim}_{\mathrm{B}}(F) =
\limsup_{n \to \infty} \frac{\log N_{c r^n}(F)}{\log(1 / (c r^n))}$. -/
theorem upperBoxDim_eq_limsup_axisBoxCoverNumber_pow {k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin k))} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F)
    {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) :
    Metric.upperBoxDim F =
      Filter.limsup
        (fun n : ℕ ↦
          ENNReal.ofReal
            (Real.log (axisBoxCoverNumber (c * r ^ n) F : ℝ) / Real.log (1 / (c * r ^ n))))
        atTop := by
  cases k with
  | zero =>
    rw [F.toFinite.upperBoxDim_eq_zero]
    have hev : (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (axisBoxCoverNumber (c * r ^ n) F : ℝ) / Real.log (1 / (c * r ^ n))))
        =ᶠ[atTop] fun _ : ℕ ↦ (0 : ℝ≥0∞) := Eventually.of_forall fun n ↦ by
      dsimp only
      rw [axisBoxCoverNumber_fin_zero (mul_pos hc (pow_pos hr0 n)) hF_ne]; simp
    rw [Filter.limsup_congr hev, limsup_const]
  | succ m =>
    let N : ℝ → ℕ := fun ρ ↦ axisBoxCoverNumber (c * ρ) F
    have hk_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hc1 : 0 < (1 / 2 : ℝ) * c := mul_pos (by norm_num) hc
    have hc2 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) * c := mul_pos hk_pos hc
    have hlim :
        Metric.upperBoxDim F =
          Filter.limsup (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ)))
            (𝓝[>] 0) :=
      Metric.upperBoxDim_eq_limsup_log_div_neg_log hF_bdd hc1 hc2 zero_lt_one
        (fun ρ hρ ↦ by
          have hcov := coveringNumber_le_axisBoxCoverNumber (mul_pos hc hρ.1) hF_bdd
          rwa [← mul_assoc] at hcov)
        (fun ρ hρ ↦ by
          have hpack := axisBoxCoverNumber_le_packingNumber (mul_pos hc hρ.1) hF_bdd
          have heq : (1 / 2 : ℝ) * c * ρ = c * ρ / 2 := by ring
          rwa [← heq] at hpack)
    rw [hlim, Metric.limsup_log_div_neg_log_eq_limsup_pow hr0 hr1
      (fun ρ₁ ρ₂ hρ₁ h12 _ ↦
        axisBoxCoverNumber_anti (mul_pos hc hρ₁) (mul_le_mul_of_nonneg_left h12 hc.le) F)]
    obtain ⟨hu, hu_pos, hfg⟩ :=
      scale_factor_tendsto_and_mul_eq (M := fun n ↦ axisBoxCoverNumber (c * r ^ n) F) hc hr0 hr1
    exact limsup_eq_of_eventually_ofReal_mul hu hu_pos hfg

/-- Predicate stating that a subset $F \subseteq X$ of a pseudometric space has finite box
(Minkowski) dimension $d \ge 0$, meaning $\underline{\dim}_{\mathrm{B}}(F) =
\overline{\dim}_{\mathrm{B}}(F) = d$. -/
def HasBoxDim {X : Type*} [PseudoMetricSpace X] (F : Set X) (d : ℝ) : Prop :=
  0 ≤ d ∧ Metric.lowerBoxDim F = ENNReal.ofReal d ∧ Metric.upperBoxDim F = ENNReal.ofReal d

/-- Definitional unfolding of `HasBoxDim`. -/
lemma hasBoxDim_def {X : Type*} [PseudoMetricSpace X] (F : Set X) (d : ℝ) :
    HasBoxDim F d =
      (0 ≤ d ∧ Metric.lowerBoxDim F = ENNReal.ofReal d ∧
        Metric.upperBoxDim F = ENNReal.ofReal d) := rfl

/-- Logical characterization of `HasBoxDim`. -/
@[simp, grind =]
lemma hasBoxDim_iff {X : Type*} [PseudoMetricSpace X] {F : Set X} {d : ℝ} :
    HasBoxDim F d ↔
      0 ≤ d ∧ Metric.lowerBoxDim F = ENNReal.ofReal d ∧
        Metric.upperBoxDim F = ENNReal.ofReal d := Iff.rfl

/-- Real-valued box dimension
$\dim_{\mathrm{B}}(F) := (\overline{\dim}_{\mathrm{B}}(F)).\mathrm{toReal}$ when
$\underline{\dim}_{\mathrm{B}}(F) = \overline{\dim}_{\mathrm{B}}(F) < \infty$. -/
noncomputable def boxDim {X : Type*} [PseudoMetricSpace X] (F : Set X) : ℝ :=
  (Metric.upperBoxDim F).toReal

/-- Definitional unfolding of `boxDim`. -/
lemma boxDim_def {X : Type*} [PseudoMetricSpace X] (F : Set X) :
    boxDim F = (Metric.upperBoxDim F).toReal := rfl

/-- If `HasBoxDim F d` holds, then lower and upper box-counting dimensions of $F$ coincide. -/
lemma HasBoxDim.lowerBoxDim_eq_upperBoxDim {X : Type*} [PseudoMetricSpace X] {F : Set X} {d : ℝ}
    (h : HasBoxDim F d) : Metric.lowerBoxDim F = Metric.upperBoxDim F :=
  h.2.1.trans h.2.2.symm

/-- If `HasBoxDim F d` holds, then `boxDim F = d`. -/
lemma HasBoxDim.boxDim_eq {X : Type*} [PseudoMetricSpace X] {F : Set X} {d : ℝ}
    (h : HasBoxDim F d) : boxDim F = d := by
  rw [boxDim_def, h.2.2, ENNReal.toReal_ofReal h.1]

/-- Uniqueness of the real box dimension $d$ witnessing `HasBoxDim F d`. -/
theorem HasBoxDim.unique {X : Type*} [PseudoMetricSpace X] {F : Set X} {d₁ d₂ : ℝ}
    (h₁ : HasBoxDim F d₁) (h₂ : HasBoxDim F d₂) : d₁ = d₂ :=
  h₁.boxDim_eq.symm.trans h₂.boxDim_eq

/-- Characterization of `HasBoxDim F (boxDim F)` when lower and upper box dimensions agree and are
finite. -/
theorem hasBoxDim_of_lowerBoxDim_eq_upperBoxDim {X : Type*} [PseudoMetricSpace X] {F : Set X}
    (heq : Metric.lowerBoxDim F = Metric.upperBoxDim F) (hfin : Metric.upperBoxDim F ≠ ⊤) :
    HasBoxDim F (boxDim F) :=
  ⟨ENNReal.toReal_nonneg, heq.trans (ENNReal.ofReal_toReal hfin).symm,
    (ENNReal.ofReal_toReal hfin).symm⟩

/-- Dimension hierarchy $\dim_{\mathrm{H}}(F) \le \underline{\dim}_{\mathrm{B}}(F) \le
\overline{\dim}_{\mathrm{B}}(F)$ for any subset $F$ of a metric space. -/
theorem dimH_le_lowerBoxDim_le_upperBoxDim {X : Type*} [MetricSpace X] (F : Set X) :
    dimH F ≤ Metric.lowerBoxDim F ∧ Metric.lowerBoxDim F ≤ Metric.upperBoxDim F :=
  ⟨Metric.dimH_le_lowerBoxDim F, Metric.lowerBoxDim_le_upperBoxDim F⟩

/-- First projection from `GraphSpace m` onto $\mathbb{R}^m$ is $1$-Lipschitz. -/
lemma lipschitzWith_graphSpace_fst (m : ℕ) :
    LipschitzWith 1 (fun p : GraphSpace m ↦ p.fst) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L2]
    have hsq : ‖p.fst - q.fst‖ ^ 2 ≤ ‖(p - q).fst‖ ^ 2 + ‖(p - q).snd‖ ^ 2 := by
      rw [WithLp.sub_fst]; linarith [sq_nonneg ‖(p - q).snd‖]
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq

/-- For any subset $K \subseteq \mathbb{R}^m$ and any function $f : K \to \mathbb{R}$, the
Hausdorff dimension of $K$ is bounded above by the Hausdorff dimension of the graph $G_f$:
$\dim_{\mathrm{H}}(K) \le \dim_{\mathrm{H}}(G_f)$. -/
theorem dimH_le_dimH_graphOf {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (f : K → ℝ) :
    dimH K ≤ dimH (graphOf f) := by
  have himg : (fun p : GraphSpace m ↦ p.fst) '' graphOf f = K := by
    ext x
    simp only [mem_image, mem_graphOf_iff]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact y.2
    · intro hx
      exact ⟨WithLp.toLp 2 (x, f ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  calc
    dimH K = dimH ((fun p : GraphSpace m ↦ p.fst) '' graphOf f) := by rw [himg]
    _ ≤ dimH (graphOf f) := (lipschitzWith_graphSpace_fst m).dimH_image_le (graphOf f)

/-- A map $f : X \to Y$ between pseudometric spaces is Hölder continuous with exponent $\eta$ if
$\eta \in (0, 1]$ and there exists $H \in [0, \infty)$ such that
$d_Y(f(x), f(x')) \le H\, d_X(x, x')^\eta$ for all $x, x' \in X$. -/
def IsHolderWithExp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (η : ℝ) (f : X → Y) : Prop :=
  η ∈ Set.Ioc 0 1 ∧ ∃ H : ℝ, 0 ≤ H ∧ ∀ x x' : X, dist (f x) (f x') ≤ H * dist x x' ^ η

/-- Definitional unfolding of `IsHolderWithExp`. -/
lemma isHolderWithExp_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (η : ℝ) (f : X → Y) :
    IsHolderWithExp η f =
      (η ∈ Set.Ioc 0 1 ∧ ∃ H : ℝ, 0 ≤ H ∧ ∀ x x' : X, dist (f x) (f x') ≤ H * dist x x' ^ η) :=
  rfl

/-- Logical characterization of `IsHolderWithExp`. -/
@[simp, grind =]
lemma isHolderWithExp_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {η : ℝ} {f : X → Y} :
    IsHolderWithExp η f ↔
      η ∈ Set.Ioc 0 1 ∧ ∃ H : ℝ, 0 ≤ H ∧ ∀ x x' : X, dist (f x) (f x') ≤ H * dist x x' ^ η :=
  Iff.rfl

/-- Positivity $0 < \eta$ of the Hölder exponent. -/
lemma IsHolderWithExp.pos {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {η : ℝ} {f : X → Y} (hf : IsHolderWithExp η f) : 0 < η := hf.1.1

/-- Upper bound $\eta \le 1$ on the Hölder exponent. -/
lemma IsHolderWithExp.le_one {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {η : ℝ} {f : X → Y} (hf : IsHolderWithExp η f) : η ≤ 1 := hf.1.2

/-- Equivalence between `IsHolderWithExp η f` and Mathlib's `HolderWith C (Real.toNNReal η) f`
for $\eta \in (0, 1]$. -/
theorem isHolderWithExp_iff_exists_holderWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {η : ℝ} {f : X → Y} :
    IsHolderWithExp η f ↔
      η ∈ Set.Ioc 0 1 ∧ ∃ C : ℝ≥0, HolderWith C (Real.toNNReal η) f := by
  constructor
  · rintro ⟨hη, H, hH, hdist⟩
    refine ⟨hη, Real.toNNReal H, fun x y ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal H hH, Real.coe_toNNReal η hη.1.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hη.1.le, ← ENNReal.ofReal_mul hH]
    exact ENNReal.ofReal_le_ofReal (hdist x y)
  · rintro ⟨hη, C, hC⟩
    refine ⟨hη, (C : ℝ), C.coe_nonneg, fun x y ↦ ?_⟩
    simpa only [Real.coe_toNNReal η hη.1.le] using hC.dist_le x y

/-- Every Hölder continuous map with exponent $\eta \in (0, 1]$ is continuous. -/
theorem IsHolderWithExp.continuous {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {η : ℝ} {f : X → Y} (hf : IsHolderWithExp η f) : Continuous f := by
  rcases isHolderWithExp_iff_exists_holderWith.mp hf with ⟨hη, _, hC⟩
  exact hC.continuous (Real.toNNReal_pos.mpr hη.1)

end BoxDimensionAndHolder

end Papers.arxiv_2410_03144
