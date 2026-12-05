module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Taveras, Santiago Segarra, and César A. Uribe, "Efficient Path Planning with Soft
Homology Constraints", arXiv:2406.19551 (v1), https://arxiv.org/abs/2406.19551. Original paper
copyright (c) 2024 Carlos A. Taveras, Santiago Segarra, and César A. Uribe, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Simplicial Complexes, Oriented Chains, Combinatorial Paths, and Walk Homology

Formalization of Subsections II-A and II-B (`Preliminaries`) and the path-homotopy-implies-homology
implication from Section I of Carlos A. Taveras, Santiago Segarra, and César A. Uribe, *Efficient
Path Planning with Soft Homology Constraints* (`arXiv:2406.19551v1`).

## Main declarations

- **Oriented simplices, positive edge weights, and unit-weight boundary operators**:
  `Papers.arxiv_2406_19551.OrientedSimplex`,
  `Papers.arxiv_2406_19551.OrientedSimplex.permute`,
  `Papers.arxiv_2406_19551.OrientedSimplex.toCell`,
  `Papers.arxiv_2406_19551.toOrientedSimplex`,
  `Papers.arxiv_2406_19551.OrientedSimplex.sign`,
  `Papers.arxiv_2406_19551.OrientedSimplex.toChain`,
  `Papers.arxiv_2406_19551.toChain_toOrientedSimplex`,
  `Papers.arxiv_2406_19551.OrientedSimplex.toChain_permute`,
  `Papers.arxiv_2406_19551.IsPositiveEdgeWeight`,
  `Papers.arxiv_2406_19551.edgeCell`,
  `Papers.arxiv_2406_19551.adjWeight`,
  `Papers.arxiv_2406_19551.inChainBoundary`,
  `Papers.arxiv_2406_19551.outChainBoundary`.
- **Walks, path operations, the chain map `Φ`, homology, and walk homotopy**:
  `Papers.arxiv_2406_19551.walkWeight`,
  `Papers.arxiv_2406_19551.walkSub`,
  `Papers.arxiv_2406_19551.walkStep`,
  `Papers.arxiv_2406_19551.edgeChain`,
  `Papers.arxiv_2406_19551.walkChain`,
  `Papers.arxiv_2406_19551.inChainBoundary_zero_walkChain`,
  `Papers.arxiv_2406_19551.walkChain_sub_mem_ker`,
  `Papers.arxiv_2406_19551.AreHomologous`,
  `Papers.arxiv_2406_19551.areHomologous_iff_orderedBoundary`,
  `Papers.arxiv_2406_19551.walkHomologySetoid`,
  `Papers.arxiv_2406_19551.PathHomologyClass`,
  `Papers.arxiv_2406_19551.AreWalkHomotopic`,
  `Papers.arxiv_2406_19551.AreWalkHomotopic.areHomologous`.

## Source correspondence

Formalized against `arXiv:2406.19551v1`:

- `section2.tex`, Subsection II-A:
  - `OrientedSimplex`, `OrientedSimplex.permute`, `OrientedSimplex.toCell`,
    `toOrientedSimplex`, `OrientedSimplex.sign`, `OrientedSimplex.toChain`,
    `toChain_toOrientedSimplex`, `OrientedSimplex.toChain_permute`,
    `OrientedSimplex.toChain_permute_of_sign_eq_one`, `OrientedSimplex.toChain_cycle_three`,
    `OrientedSimplex.toChain_permute_swap`, `OrientedSimplex.neg_toChain_edge`.
  - `IsPositiveEdgeWeight`, `edgeCell`, `adjWeight`, `inChainBoundary`, `outChainBoundary`.
- `section2.tex`, Subsection II-B:
  - `\label{eq:weight}`: `walkWeight` and positivity/zero characterizations.
  - Path operations: `walkSub`, `walkStep`, `SimpleGraph.Walk.reverse`.
  - `\label{eq:seqtochain}` and endpoint boundary identity: `edgeChain`, `walkChain`,
    `inChainBoundary_zero_edgeChain`, `inChainBoundary_zero_walkChain`, `walkChain_sub_mem_ker`.
  - Homologous paths (`defn` in `\label{sec:2B}`): `AreHomologous`,
    `areHomologous_iff_orderedBoundary`, `equivalence_areHomologous`, `walkHomologySetoid`,
    `PathHomologyClass`, `AreHomologous.append`, `AreHomologous.reverse`.
- `section1.tex`, line 13 (homotopic paths are homologous):
  - `AreWalkHomotopic`, `AreWalkHomotopic.areHomologous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19551

open AbstractSimplicialComplex

/-! ### 1. Oriented simplices, positive edge weights, and unit-weight boundary operators -/

section OrientedSimplex

variable {ι : Type*} [DecidableEq ι]

/-- An oriented `k`-simplex of an abstract simplicial complex `K`: an injective `(k + 1)`-tuple
of vertices whose underlying finite set is a face of `K`. -/
@[ext]
structure OrientedSimplex (K : AbstractSimplicialComplex ι) (k : ℕ) where
  /-- The ordered tuple of `k + 1` vertices of the oriented simplex. -/
  vertices : Fin (k + 1) → ι
  /-- Distinctness of the vertices in the tuple. -/
  injective : Function.Injective vertices
  /-- The image vertex set belongs to `K`. -/
  image_mem : Finset.univ.image vertices ∈ K

/-- Reindexing an oriented `k`-simplex `σ` by a permutation `π : Equiv.Perm (Fin (k + 1))`. -/
def OrientedSimplex.permute {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) (π : Equiv.Perm (Fin (k + 1))) : OrientedSimplex K k where
  vertices := σ.vertices ∘ π
  injective := σ.injective.comp π.injective
  image_mem := by
    rw [Finset.image_comp, Finset.image_univ_of_surjective π.surjective]
    exact σ.image_mem

/-- Definitional equation for `OrientedSimplex.permute`. -/
theorem OrientedSimplex.permute_def {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) (π : Equiv.Perm (Fin (k + 1))) :
    (σ.permute π).vertices = σ.vertices ∘ π := rfl

/-- Evaluation of `(σ.permute π).vertices` at index `i`. -/
@[simp, grind =]
theorem OrientedSimplex.permute_apply {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) (π : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    (σ.permute π).vertices i = σ.vertices (π i) := rfl

/-- Permuting an oriented simplex by the identity permutation leaves it unchanged. -/
@[simp]
theorem OrientedSimplex.permute_one {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) : σ.permute 1 = σ := by
  ext i; simp

/-- Permuting an oriented simplex is compatible with permutation multiplication. -/
theorem OrientedSimplex.permute_mul {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) (π₁ π₂ : Equiv.Perm (Fin (k + 1))) :
    σ.permute (π₁ * π₂) = (σ.permute π₁).permute π₂ := by
  ext i; rfl

/-- The underlying unoriented `k`-cell of `K` determined by an oriented `k`-simplex `σ`. -/
def OrientedSimplex.toCell {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) : K.RealizationCell k :=
  ⟨⟨Finset.univ.image σ.vertices, σ.image_mem⟩, by
    rw [Finset.card_image_of_injective _ σ.injective, Finset.card_fin]⟩

/-- The underlying finite vertex set of `σ.toCell` is `Finset.univ.image σ.vertices`. -/
@[simp, grind =]
theorem OrientedSimplex.toCell_val {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) :
    σ.toCell.1.1 = Finset.univ.image σ.vertices := rfl

/-- Permuting the vertices of an oriented simplex preserves its underlying `k`-cell. -/
@[simp, grind =]
theorem OrientedSimplex.toCell_permute {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) (π : Equiv.Perm (Fin (k + 1))) :
    (σ.permute π).toCell = σ.toCell := by
  refine RealizationCell.ext ?_
  rw [OrientedSimplex.toCell_val, OrientedSimplex.toCell_val, OrientedSimplex.permute_def,
    Finset.image_comp, Finset.image_univ_of_surjective π.surjective]

end OrientedSimplex

section OrientedChain

variable {ι : Type*} [LinearOrder ι]

/-- The canonically oriented `k`-simplex associated to a `k`-cell `c`, ordering its vertices
strictly increasingly via `c.vertexEmbedding`. -/
noncomputable def toOrientedSimplex {K : AbstractSimplicialComplex ι} {k : ℕ}
    (c : K.RealizationCell k) : OrientedSimplex K k where
  vertices := c.vertexEmbedding
  injective := c.vertexEmbedding.injective
  image_mem := by
    rw [RealizationCell.image_vertexEmbedding]
    exact c.1.2

/-- Vertex tuple evaluation of `toOrientedSimplex c`. -/
@[simp, grind =]
theorem toOrientedSimplex_vertices {K : AbstractSimplicialComplex ι} {k : ℕ}
    (c : K.RealizationCell k) (i : Fin (k + 1)) :
    (toOrientedSimplex c).vertices i = c.vertexEmbedding i := rfl

/-- Converting a `k`-cell `c` to its canonical oriented simplex and back recovers `c`. -/
@[simp, grind =]
theorem toCell_toOrientedSimplex {K : AbstractSimplicialComplex ι} {k : ℕ}
    (c : K.RealizationCell k) : (toOrientedSimplex c).toCell = c := by
  refine RealizationCell.ext ?_
  rw [OrientedSimplex.toCell_val]
  exact RealizationCell.image_vertexEmbedding c

/-- The orientation sign `σ.sign : ℤˣ` of an oriented `k`-simplex `σ` relative to the canonical
increasing vertex order, given by the sign of the sorting permutation `Tuple.sort σ.vertices`. -/
def OrientedSimplex.sign {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) : ℤˣ :=
  Equiv.Perm.sign (Tuple.sort σ.vertices)

/-- Definitional equation for `OrientedSimplex.sign`. -/
theorem OrientedSimplex.sign_def {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) :
    σ.sign = Equiv.Perm.sign (Tuple.sort σ.vertices) := rfl

/-- The canonical increasing orientation of a `k`-cell has positive sign `1`. -/
@[simp, grind =]
theorem OrientedSimplex.sign_toOrientedSimplex {K : AbstractSimplicialComplex ι} {k : ℕ}
    (c : K.RealizationCell k) : (toOrientedSimplex c).sign = 1 := by
  rw [OrientedSimplex.sign_def]
  have hsort : Tuple.sort (toOrientedSimplex c).vertices = 1 :=
    Tuple.sort_eq_refl_iff_monotone.mpr c.strictMono_vertexEmbedding.monotone
  rw [hsort, Equiv.Perm.sign_one]

/-- Permuting an oriented simplex multiplies its orientation sign by `Equiv.Perm.sign π`. -/
@[simp, grind =]
theorem OrientedSimplex.sign_permute {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) (π : Equiv.Perm (Fin (k + 1))) :
    (σ.permute π).sign = Equiv.Perm.sign π * σ.sign := by
  rw [OrientedSimplex.sign_def, OrientedSimplex.sign_def, OrientedSimplex.permute_def]
  have hcomp : (σ.vertices ∘ π) ∘ Tuple.sort (σ.vertices ∘ π) =
      σ.vertices ∘ Tuple.sort σ.vertices := Tuple.comp_perm_comp_sort_eq_comp_sort
  have hperm : π * Tuple.sort (σ.vertices ∘ π) = Tuple.sort σ.vertices := by
    refine Equiv.Perm.ext fun i ↦ ?_
    rw [Equiv.Perm.mul_apply]
    exact σ.injective (congrFun hcomp i)
  have hsort : Tuple.sort (σ.vertices ∘ π) = π⁻¹ * Tuple.sort σ.vertices :=
    eq_inv_mul_of_mul_eq hperm
  rw [hsort, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]

/-- The real `k`-chain in `K.HilbertChain k` represented by an oriented `k`-simplex `σ`. -/
noncomputable def OrientedSimplex.toChain {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) : K.HilbertChain k :=
  ((σ.sign : ℤ) : ℝ) • K.hilbertBasis k σ.toCell

/-- Definitional equation for `OrientedSimplex.toChain`. -/
theorem OrientedSimplex.toChain_def {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) :
    σ.toChain = ((σ.sign : ℤ) : ℝ) • K.hilbertBasis k σ.toCell := rfl

/-- The canonical oriented simplex of a `k`-cell `c` maps to the standard basis chain
`K.hilbertBasis k c`. -/
@[simp, grind =]
theorem toChain_toOrientedSimplex {K : AbstractSimplicialComplex ι} {k : ℕ}
    (c : K.RealizationCell k) :
    (toOrientedSimplex c).toChain = K.hilbertBasis k c := by
  rw [OrientedSimplex.toChain_def, OrientedSimplex.sign_toOrientedSimplex,
    toCell_toOrientedSimplex]
  simp

/-- Permuting an oriented simplex scales its `k`-chain by the sign of the permutation. -/
theorem OrientedSimplex.toChain_permute {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) (π : Equiv.Perm (Fin (k + 1))) :
    (σ.permute π).toChain = ((Equiv.Perm.sign π : ℤ) : ℝ) • σ.toChain := by
  rw [OrientedSimplex.toChain_def, OrientedSimplex.toChain_def,
    OrientedSimplex.sign_permute, OrientedSimplex.toCell_permute,
    Units.val_mul, Int.cast_mul, mul_smul]

/-- An even permutation preserves the `k`-chain of an oriented `k`-simplex. -/
theorem OrientedSimplex.toChain_permute_of_sign_eq_one {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) {π : Equiv.Perm (Fin (k + 1))}
    (hπ : Equiv.Perm.sign π = 1) :
    (σ.permute π).toChain = σ.toChain := by
  rw [σ.toChain_permute π, hπ]
  simp

/-- Cyclic permutation of a `2`-simplex preserves its `2`-chain: `[v₃, v₁, v₂] = [v₁, v₂, v₃]`. -/
theorem OrientedSimplex.toChain_cycle_three {K : AbstractSimplicialComplex ι}
    (σ τ : OrientedSimplex K 2)
    (h0 : τ.vertices 0 = σ.vertices 2)
    (h1 : τ.vertices 1 = σ.vertices 0)
    (h2 : τ.vertices 2 = σ.vertices 1) :
    τ.toChain = σ.toChain := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have h0' : π 0 = 2 := by decide
  have h1' : π 1 = 0 := by decide
  have h2' : π 2 = 1 := by decide
  have hτ : τ = σ.permute π := by
    ext i
    fin_cases i <;> simp [h0, h1, h2, h0', h1', h2']
  have hπ : Equiv.Perm.sign π = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide
  rw [hτ]
  exact σ.toChain_permute_of_sign_eq_one hπ

/-- Transposing two distinct vertices negates the `k`-chain of an oriented `k`-simplex. -/
theorem OrientedSimplex.toChain_permute_swap {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : OrientedSimplex K k) {i j : Fin (k + 1)} (hij : i ≠ j) :
    (σ.permute (Equiv.swap i j)).toChain = -σ.toChain := by
  rw [σ.toChain_permute (Equiv.swap i j), Equiv.Perm.sign_swap hij]
  simp

/-- Reversing the endpoints of an oriented `1`-simplex negates its `1`-chain:
`-[v₁, v₂] = [v₂, v₁]`. -/
theorem OrientedSimplex.neg_toChain_edge {K : AbstractSimplicialComplex ι}
    (σ τ : OrientedSimplex K 1)
    (h0 : τ.vertices 0 = σ.vertices 1)
    (h1 : τ.vertices 1 = σ.vertices 0) :
    -σ.toChain = τ.toChain := by
  have hτ : τ = σ.permute (Equiv.swap 0 1) := by
    ext i
    fin_cases i <;> simp [h0, h1]
  rw [hτ, σ.toChain_permute_swap (by decide)]

end OrientedChain

section EdgeWeights

variable {ι : Type*}

/-- Predicate that `w : K.RealizationCell 1 → ℝ` assigns a strictly positive weight `0 < w e` to
every `1`-cell (edge) of `K`. -/
def IsPositiveEdgeWeight (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ) :
    Prop :=
  ∀ e : K.RealizationCell 1, 0 < w e

/-- Definitional characterization of `IsPositiveEdgeWeight`. -/
theorem isPositiveEdgeWeight_def (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) :
    IsPositiveEdgeWeight K w ↔ ∀ e : K.RealizationCell 1, 0 < w e := Iff.rfl

/-- Characterization of `IsPositiveEdgeWeight K w`: every `1`-cell of `K` has positive weight. -/
@[simp, grind =]
theorem isPositiveEdgeWeight_iff {K : AbstractSimplicialComplex ι}
    {w : K.RealizationCell 1 → ℝ} :
    IsPositiveEdgeWeight K w ↔ ∀ e : K.RealizationCell 1, 0 < w e := Iff.rfl

/-- The unoriented `1`-cell of `K` associated to an adjacency `h : K.oneSkeleton.Adj u v`. -/
noncomputable def edgeCell (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) : K.RealizationCell 1 := by
  classical
  exact ⟨⟨{u, v}, (oneSkeleton_adj.mp h).2⟩, Finset.card_pair h.1⟩

/-- Symmetry of `edgeCell`: reversing an edge in `K.oneSkeleton` yields the same `1`-cell. -/
@[grind =]
theorem edgeCell_symm (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) : edgeCell K h.symm = edgeCell K h := by
  classical
  refine RealizationCell.ext (Finset.coe_injective ?_)
  dsimp only [edgeCell]
  simp [Set.pair_comm]

/-- Over `[DecidableEq ι]`, the underlying vertex finset of `edgeCell K h` is `{u, v}`. -/
@[simp, grind =]
theorem edgeCell_val [DecidableEq ι] (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) : (edgeCell K h).1.1 = {u, v} := by
  refine Finset.coe_injective ?_
  dsimp only [edgeCell]
  simp

/-- The weight assigned by `w : K.RealizationCell 1 → ℝ` to an edge `h : K.oneSkeleton.Adj u v`. -/
noncomputable def adjWeight (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v : ι} (h : K.oneSkeleton.Adj u v) : ℝ :=
  w (edgeCell K h)

/-- Definitional equation for `adjWeight`. -/
theorem adjWeight_def (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v : ι} (h : K.oneSkeleton.Adj u v) :
    adjWeight K w h = w (edgeCell K h) := rfl

/-- Evaluation of `adjWeight K w h` equals `w (edgeCell K h)`. -/
@[simp, grind =]
theorem adjWeight_apply (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v : ι} (h : K.oneSkeleton.Adj u v) :
    adjWeight K w h = w (edgeCell K h) := rfl

/-- Edge weights are symmetric under edge reversal. -/
theorem adjWeight_symm (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v : ι} (h : K.oneSkeleton.Adj u v) :
    adjWeight K w h.symm = adjWeight K w h := by
  rw [adjWeight_def, adjWeight_def, edgeCell_symm]

/-- A positive edge weight assigns a strictly positive weight to every `1`-skeleton edge. -/
theorem IsPositiveEdgeWeight.adjWeight_pos {K : AbstractSimplicialComplex ι}
    {w : K.RealizationCell 1 → ℝ} (hw : IsPositiveEdgeWeight K w) {u v : ι}
    (h : K.oneSkeleton.Adj u v) : 0 < adjWeight K w h :=
  hw (edgeCell K h)

end EdgeWeights

section UnitBoundaryOperators

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- The incoming unit-weight simplicial boundary operator
`∂_{k+1} : ℋ_{k+1}(K) →L[ℝ] ℋ_k(K)`. -/
noncomputable def inChainBoundary (k : ℕ) : K.HilbertChain (k + 1) →L[ℝ] K.HilbertChain k :=
  K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Definitional equation for `inChainBoundary`. -/
theorem inChainBoundary_def (k : ℕ) :
    inChainBoundary K k =
      K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k := rfl

/-- Action of `inChainBoundary K k` on a standard `(k + 1)`-cell basis chain: alternating sum of
its codimension-one faces. -/
@[simp, grind =]
theorem inChainBoundary_hilbertBasis (k : ℕ) (c : K.RealizationCell (k + 1)) :
    inChainBoundary K k (K.hilbertBasis (k + 1) c) =
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis k (c.face j) := by
  rw [inChainBoundary_def, K.weightedBoundary_hilbertBasis]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- The outgoing unit-weight simplicial boundary operator
`∂_k : ℋ_k(K) →L[ℝ] ℋ_k^{\mathrm{prev}}(K)`, zero in degree `0` and
`inChainBoundary K (k - 1)` in positive degrees. -/
noncomputable def outChainBoundary (k : ℕ) :
    K.HilbertChain k →L[ℝ] K.PrevHilbertChain k :=
  K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Definitional equation for `outChainBoundary`. -/
theorem outChainBoundary_def (k : ℕ) :
    outChainBoundary K k =
      K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k := rfl

/-- In degree `0`, the outgoing unit-weight boundary `outChainBoundary K 0` vanishes. -/
@[simp, grind =]
theorem outChainBoundary_zero : outChainBoundary K 0 = 0 := rfl

/-- In degree `k + 1`, `outChainBoundary K (k + 1)` coincides with `inChainBoundary K k`. -/
@[simp, grind =]
theorem outChainBoundary_succ (k : ℕ) : outChainBoundary K (k + 1) = inChainBoundary K k := rfl

end UnitBoundaryOperators

/-! ### 2. Combinatorial paths, weights, the chain map `Φ`, homology, and walk homotopy -/

section WalkWeightsAndOperations

variable {ι : Type*}

/-- The weighted length `W(τ)` of a walk `τ` in the `1`-skeleton of `K` with respect to edge
weights `w : K.RealizationCell 1 → ℝ`. -/
noncomputable def walkWeight (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ) :
    ∀ {u v : ι}, K.oneSkeleton.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons h p => adjWeight K w h + walkWeight K w p

/-- Definitional expansion of `walkWeight` as the sum of edge weights over the darts of `p`. -/
theorem walkWeight_def (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v : ι} (p : K.oneSkeleton.Walk u v) :
    walkWeight K w p = (p.darts.map fun d ↦ adjWeight K w d.adj).sum := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change adjWeight K w h + walkWeight K w p = _
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]

/-- The weighted length of the trivial walk is `0`. -/
@[simp, grind =]
theorem walkWeight_nil (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ) (u : ι) :
    walkWeight K w (.nil : K.oneSkeleton.Walk u u) = 0 := rfl

/-- The weighted length of `cons h p` is the edge weight of `h` plus the weighted length of `p`. -/
@[simp, grind =]
theorem walkWeight_cons (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v z : ι} (h : K.oneSkeleton.Adj u v) (p : K.oneSkeleton.Walk v z) :
    walkWeight K w (.cons h p) = adjWeight K w h + walkWeight K w p := rfl

/-- The weighted length of a concatenated walk `p.append q` is the sum of the weighted lengths. -/
@[simp, grind =]
theorem walkWeight_append (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v z : ι} (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk v z) :
    walkWeight K w (p.append q) = walkWeight K w p + walkWeight K w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Appending a single edge `h` to the end of `p` adds `adjWeight K w h` to its weighted length. -/
@[simp, grind =]
theorem walkWeight_concat (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v z : ι} (p : K.oneSkeleton.Walk u v) (h : K.oneSkeleton.Adj v z) :
    walkWeight K w (p.concat h) = walkWeight K w p + adjWeight K w h := by
  rw [SimpleGraph.Walk.concat_eq_append, walkWeight_append, walkWeight_cons, walkWeight_nil,
    add_zero]

/-- Reversing a walk preserves its weighted length. -/
@[simp, grind =]
theorem walkWeight_reverse (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v : ι} (p : K.oneSkeleton.Walk u v) :
    walkWeight K w p.reverse = walkWeight K w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkWeight_append, walkWeight_cons, walkWeight_nil,
      add_zero, ih, adjWeight_symm K w h, add_comm, walkWeight_cons]

/-- For positive edge weights, every walk has nonnegative weighted length. -/
theorem IsPositiveEdgeWeight.walkWeight_nonneg {K : AbstractSimplicialComplex ι}
    {w : K.RealizationCell 1 → ℝ} (hw : IsPositiveEdgeWeight K w)
    {u v : ι} (p : K.oneSkeleton.Walk u v) : 0 ≤ walkWeight K w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkWeight_cons]
    exact add_nonneg (hw.adjWeight_pos h).le ih

/-- For positive edge weights, any walk of positive length has strictly positive weighted length. -/
theorem IsPositiveEdgeWeight.walkWeight_pos_of_length_pos {K : AbstractSimplicialComplex ι}
    {w : K.RealizationCell 1 → ℝ} (hw : IsPositiveEdgeWeight K w)
    {u v : ι} {p : K.oneSkeleton.Walk u v} (hp : 0 < p.length) :
    0 < walkWeight K w p := by
  cases p with
  | nil => simp at hp
  | cons h p =>
    rw [walkWeight_cons]
    exact add_pos_of_pos_of_nonneg (hw.adjWeight_pos h) (hw.walkWeight_nonneg p)

/-- For positive edge weights, any walk between distinct vertices has strictly positive weighted
length. -/
theorem IsPositiveEdgeWeight.walkWeight_pos_of_ne {K : AbstractSimplicialComplex ι}
    {w : K.RealizationCell 1 → ℝ} (hw : IsPositiveEdgeWeight K w)
    {u v : ι} (p : K.oneSkeleton.Walk u v) (hne : u ≠ v) :
    0 < walkWeight K w p :=
  hw.walkWeight_pos_of_length_pos
    (SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hne))

/-- For positive edge weights, a walk has zero weighted length if and only if it is trivial. -/
theorem IsPositiveEdgeWeight.walkWeight_eq_zero_iff {K : AbstractSimplicialComplex ι}
    {w : K.RealizationCell 1 → ℝ} (hw : IsPositiveEdgeWeight K w)
    {u v : ι} (p : K.oneSkeleton.Walk u v) :
    walkWeight K w p = 0 ↔ p.Nil := by
  refine ⟨fun hz ↦ ?_, fun hnil ↦ ?_⟩
  · by_contra hnot
    have hpos := hw.walkWeight_pos_of_length_pos (SimpleGraph.Walk.not_nil_iff_lt_length.mp hnot)
    exact hpos.ne' hz
  · cases hnil
    rfl

/-- Path subtraction `τ₁ - τ₂ = τ₁ + (-τ₂)` for two walks ending at the same vertex `v`. -/
def walkSub (K : AbstractSimplicialComplex ι) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk z v) : K.oneSkeleton.Walk u z :=
  p.append q.reverse

/-- Definitional equation for `walkSub`. -/
theorem walkSub_def (K : AbstractSimplicialComplex ι) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk z v) :
    walkSub K p q = p.append q.reverse := rfl

/-- Weighted length of `walkSub K p q` equals `walkWeight K w p + walkWeight K w q`. -/
@[simp, grind =]
theorem walkWeight_walkSub (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v z : ι} (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk z v) :
    walkWeight K w (walkSub K p q) = walkWeight K w p + walkWeight K w q := by
  rw [walkSub_def, walkWeight_append, walkWeight_reverse]

/-- Extending a walk `p` from `u` to `v` by a single step `h : K.oneSkeleton.Adj v z`
(`τ₁ + (z)`). -/
def walkStep (K : AbstractSimplicialComplex ι) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (h : K.oneSkeleton.Adj v z) : K.oneSkeleton.Walk u z :=
  p.concat h

/-- Definitional equation for `walkStep`. -/
theorem walkStep_def (K : AbstractSimplicialComplex ι) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (h : K.oneSkeleton.Adj v z) :
    walkStep K p h = p.concat h := rfl

/-- Weighted length of `walkStep K p h` equals `walkWeight K w p + adjWeight K w h`. -/
@[simp, grind =]
theorem walkWeight_walkStep (K : AbstractSimplicialComplex ι) (w : K.RealizationCell 1 → ℝ)
    {u v z : ι} (p : K.oneSkeleton.Walk u v) (h : K.oneSkeleton.Adj v z) :
    walkWeight K w (walkStep K p h) = walkWeight K w p + adjWeight K w h := by
  rw [walkStep_def, walkWeight_concat]

end WalkWeightsAndOperations

section WalkChainAndHomology

variable {ι : Type*} [LinearOrder ι]

/-- Oriented `1`-chain `ϕ(u, v) ∈ ℋ_1(K)` associated to an edge `h : K.oneSkeleton.Adj u v`:
`+e_{u,v}` if `u < v`, and `-e_{u,v}` if `v < u`. -/
noncomputable def edgeChain (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) : K.HilbertChain 1 :=
  if u < v then K.hilbertBasis 1 (edgeCell K h) else -K.hilbertBasis 1 (edgeCell K h)

/-- Definitional equation for `edgeChain`. -/
theorem edgeChain_def (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) :
    edgeChain K h =
      if u < v then K.hilbertBasis 1 (edgeCell K h) else -K.hilbertBasis 1 (edgeCell K h) :=
  rfl

/-- When `u < v`, `edgeChain K h` equals `+K.hilbertBasis 1 (edgeCell K h)`. -/
theorem edgeChain_of_lt (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) (huv : u < v) :
    edgeChain K h = K.hilbertBasis 1 (edgeCell K h) := by
  rw [edgeChain_def, ite_eq_left huv]

/-- When `v < u`, `edgeChain K h` equals `-K.hilbertBasis 1 (edgeCell K h)`. -/
theorem edgeChain_of_gt (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) (hvu : v < u) :
    edgeChain K h = -K.hilbertBasis 1 (edgeCell K h) := by
  rw [edgeChain_def, ite_eq_right (not_lt_of_gt hvu)]

/-- Reversing an edge negates its oriented `1`-chain: `ϕ(v, u) = -ϕ(u, v)`. -/
@[grind =]
theorem edgeChain_symm (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) :
    edgeChain K h.symm = -edgeChain K h := by
  rcases lt_or_gt_of_ne h.1 with huv | hvu
  · rw [edgeChain_of_lt K h huv, edgeChain_of_gt K h.symm huv, edgeCell_symm]
  · rw [edgeChain_of_gt K h hvu, edgeChain_of_lt K h.symm hvu, edgeCell_symm, neg_neg]

private theorem edgeCell_vertexEmbedding_of_lt (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) (huv : u < v) :
    ⇑(edgeCell K h).vertexEmbedding = ![u, v] := by
  have hstrict : StrictMono (![u, v] : Fin 2 → ι) :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact huv
  have hrange : Set.range (edgeCell K h).vertexEmbedding = Set.range (![u, v] : Fin 2 → ι) := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : (edgeCell K h).vertexEmbedding i ∈ (edgeCell K h).1.1 :=
        (edgeCell K h).vertexEmbedding_mem i
      rw [edgeCell_val, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h0 | h1
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
    · rintro ⟨i, rfl⟩
      have hmem' : (![u, v] : Fin 2 → ι) i ∈ Finset.univ.image (edgeCell K h).vertexEmbedding := by
        rw [RealizationCell.image_vertexEmbedding, edgeCell_val]
        fin_cases i <;> simp
      rcases Finset.mem_image.mp hmem' with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
  exact ((edgeCell K h).strictMono_vertexEmbedding.range_inj_of_wellFoundedLT hstrict).mp hrange

private theorem edgeCell_face_zero_of_lt (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) (huv : u < v) :
    (edgeCell K h).face 0 = RealizationCell.vertex K v := by
  refine RealizationCell.ext ?_
  rw [RealizationCell.face_val, congrFun (edgeCell_vertexEmbedding_of_lt K h huv) 0,
    Matrix.cons_val_zero, edgeCell_val, RealizationCell.vertex_val,
    Finset.erase_insert (by simp [huv.ne])]

private theorem edgeCell_face_one_of_lt (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : K.oneSkeleton.Adj u v) (huv : u < v) :
    (edgeCell K h).face 1 = RealizationCell.vertex K u := by
  refine RealizationCell.ext ?_
  rw [RealizationCell.face_val, congrFun (edgeCell_vertexEmbedding_of_lt K h huv) 1,
    Matrix.cons_val_one, Matrix.cons_val_zero, edgeCell_val, RealizationCell.vertex_val,
    Finset.pair_comm, Finset.erase_insert (by simp [huv.ne'])]

/-- The boundary of the oriented edge `1`-chain `ϕ(u, v)` is `v - u`. -/
@[simp, grind =]
theorem inChainBoundary_zero_edgeChain (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {u v : ι} (h : K.oneSkeleton.Adj u v) :
    inChainBoundary K 0 (edgeChain K h) =
      K.hilbertBasis 0 (RealizationCell.vertex K v) -
        K.hilbertBasis 0 (RealizationCell.vertex K u) := by
  rcases lt_or_gt_of_ne h.1 with huv | hvu
  · rw [edgeChain_of_lt K h huv, inChainBoundary_hilbertBasis, Fin.sum_univ_two,
      edgeCell_face_zero_of_lt K h huv, edgeCell_face_one_of_lt K h huv]
    simp [sub_eq_add_neg]
  · have hneg : edgeChain K h = -edgeChain K h.symm := by
      rw [edgeChain_symm K h.symm]
    rw [hneg, map_neg, edgeChain_of_lt K h.symm hvu,
      inChainBoundary_hilbertBasis, Fin.sum_univ_two, edgeCell_face_zero_of_lt K h.symm hvu,
      edgeCell_face_one_of_lt K h.symm hvu]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    abel

/-- The `1`-chain representation `Φ(τ) ∈ ℋ_1(K)` of a walk `τ` in `K.oneSkeleton`. -/
noncomputable def walkChain (K : AbstractSimplicialComplex ι) :
    ∀ {u v : ι}, K.oneSkeleton.Walk u v → K.HilbertChain 1
  | _, _, .nil => 0
  | _, _, .cons h p => edgeChain K h + walkChain K p

/-- Definitional expansion of `walkChain` as the sum of `edgeChain` over the darts of `p`. -/
theorem walkChain_def (K : AbstractSimplicialComplex ι) {u v : ι}
    (p : K.oneSkeleton.Walk u v) :
    walkChain K p = (p.darts.map fun d ↦ edgeChain K d.adj).sum := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change edgeChain K h + walkChain K p = _
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]

/-- The `1`-chain of a trivial walk is `0`. -/
@[simp, grind =]
theorem walkChain_nil (K : AbstractSimplicialComplex ι) (u : ι) :
    walkChain K (.nil : K.oneSkeleton.Walk u u) = 0 := rfl

/-- The `1`-chain of `cons h p` is `edgeChain K h + walkChain K p`. -/
@[simp, grind =]
theorem walkChain_cons (K : AbstractSimplicialComplex ι) {u v z : ι}
    (h : K.oneSkeleton.Adj u v) (p : K.oneSkeleton.Walk v z) :
    walkChain K (.cons h p) = edgeChain K h + walkChain K p := rfl

/-- The `1`-chain map `Φ` sends walk concatenation to addition of `1`-chains. -/
@[simp, grind =]
theorem walkChain_append (K : AbstractSimplicialComplex ι) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk v z) :
    walkChain K (p.append q) = walkChain K p + walkChain K q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Appending a single edge `h` adds `edgeChain K h` to the `1`-chain of `p`. -/
@[simp, grind =]
theorem walkChain_concat (K : AbstractSimplicialComplex ι) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (h : K.oneSkeleton.Adj v z) :
    walkChain K (p.concat h) = walkChain K p + edgeChain K h := by
  rw [SimpleGraph.Walk.concat_eq_append, walkChain_append, walkChain_cons, walkChain_nil, add_zero]

/-- Reversing a walk negates its `1`-chain: `Φ(-τ) = -Φ(τ)`. -/
@[simp, grind =]
theorem walkChain_reverse (K : AbstractSimplicialComplex ι) {u v : ι}
    (p : K.oneSkeleton.Walk u v) :
    walkChain K p.reverse = -walkChain K p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkChain_append, walkChain_cons, walkChain_nil, add_zero,
      ih, edgeChain_symm K h, walkChain_cons]
    abel

/-- Path subtraction `τ₁ - τ₂` maps under `Φ` to `Φ(τ₁) - Φ(τ₂)`. -/
@[simp, grind =]
theorem walkChain_walkSub (K : AbstractSimplicialComplex ι) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (q : K.oneSkeleton.Walk z v) :
    walkChain K (walkSub K p q) = walkChain K p - walkChain K q := by
  rw [walkSub_def, walkChain_append, walkChain_reverse, sub_eq_add_neg]

/-- Extending `p` by a step `h` maps under `Φ` to `Φ(p) + ϕ(h)`. -/
@[simp, grind =]
theorem walkChain_walkStep (K : AbstractSimplicialComplex ι) {u v z : ι}
    (p : K.oneSkeleton.Walk u v) (h : K.oneSkeleton.Adj v z) :
    walkChain K (walkStep K p h) = walkChain K p + edgeChain K h := by
  rw [walkStep_def, walkChain_concat]

/-- Endpoint boundary identity: for any walk `p` from `u` to `v`, `∂₁(Φ(p)) = v - u`. -/
theorem inChainBoundary_zero_walkChain (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {u v : ι} (p : K.oneSkeleton.Walk u v) :
    inChainBoundary K 0 (walkChain K p) =
      K.hilbertBasis 0 (RealizationCell.vertex K v) -
        K.hilbertBasis 0 (RealizationCell.vertex K u) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkChain_cons, map_add, inChainBoundary_zero_edgeChain, ih]
    abel

/-- The difference `Φ(p) - Φ(q)` of the `1`-chains of any two walks with the same endpoints is a
`1`-cycle (`∈ ker ∂₁`). -/
theorem walkChain_sub_mem_ker (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {u v : ι} (p q : K.oneSkeleton.Walk u v) :
    walkChain K p - walkChain K q ∈ LinearMap.ker (inChainBoundary K 0).toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    inChainBoundary_zero_walkChain, inChainBoundary_zero_walkChain, sub_self]

/-- Two walks `p` and `q` between the same endpoints `u, v` are homologous (`p ~ q`) if
`Φ(p) - Φ(q)` lies in the image of the `2`-chain boundary `∂₂`. -/
def AreHomologous (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {u v : ι} (p q : K.oneSkeleton.Walk u v) : Prop :=
  walkChain K p - walkChain K q ∈ LinearMap.range (inChainBoundary K 1).toLinearMap

/-- Definitional characterization of `AreHomologous`. -/
theorem areHomologous_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {u v : ι} (p q : K.oneSkeleton.Walk u v) :
    AreHomologous K p q ↔
      walkChain K p - walkChain K q ∈ LinearMap.range (inChainBoundary K 1).toLinearMap :=
  Iff.rfl

/-- Characterization of `AreHomologous K p q`: `Φ(p) - Φ(q)` is a `2`-chain boundary. -/
@[simp, grind =]
theorem areHomologous_iff {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {u v : ι} {p q : K.oneSkeleton.Walk u v} :
    AreHomologous K p q ↔
      walkChain K p - walkChain K q ∈ LinearMap.range (inChainBoundary K 1).toLinearMap :=
  Iff.rfl

/-- Equivalence between `AreHomologous K p q` and membership of the rescaled difference chain
in the range of `TauCeti.OrderedSimplicialChain.boundary ℝ 1`. -/
theorem areHomologous_iff_orderedBoundary (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {u v : ι} (p q : K.oneSkeleton.Walk u v) :
    AreHomologous K p q ↔
      K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight 1
          (walkChain K p - walkChain K q) ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 1) := by
  rw [areHomologous_iff, inChainBoundary_def]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight 2 z, ?_⟩
    rw [← K.weightScaleEquiv_weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight 1 z]
    exact congrArg _ hz
  · rintro ⟨z, hz⟩
    refine ⟨(K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight 2).symm z,
      (K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight 1).injective ?_⟩
    rw [ContinuousLinearMap.coe_coe,
      K.weightScaleEquiv_weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight 1,
      LinearEquiv.apply_symm_apply, hz]

/-- Every walk is homologous to itself. -/
@[refl]
theorem areHomologous_refl (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {u v : ι} (p : K.oneSkeleton.Walk u v) : AreHomologous K p p := by
  rw [areHomologous_iff, sub_self]
  exact Submodule.zero_mem _

/-- Symmetry of `AreHomologous`. -/
@[symm]
theorem AreHomologous.symm {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {u v : ι} {p q : K.oneSkeleton.Walk u v} (h : AreHomologous K p q) :
    AreHomologous K q p := by
  rw [areHomologous_iff] at h ⊢
  simpa only [neg_sub] using Submodule.neg_mem _ h

/-- Transitivity of `AreHomologous`. -/
@[trans]
theorem AreHomologous.trans {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {u v : ι} {p q r : K.oneSkeleton.Walk u v}
    (hpq : AreHomologous K p q) (hqr : AreHomologous K q r) :
    AreHomologous K p r := by
  rw [areHomologous_iff] at hpq hqr ⊢
  have hsum : walkChain K p - walkChain K r =
      (walkChain K p - walkChain K q) + (walkChain K q - walkChain K r) := by abel
  rw [hsum]
  exact Submodule.add_mem _ hpq hqr

/-- Being homologous is an equivalence relation on walks with fixed endpoints `u, v`. -/
theorem equivalence_areHomologous (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (u v : ι) :
    Equivalence (AreHomologous K (u := u) (v := v)) :=
  ⟨areHomologous_refl K, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The setoid on `K.oneSkeleton.Walk u v` given by walk homology `AreHomologous`. -/
def walkHomologySetoid (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (u v : ι) : Setoid (K.oneSkeleton.Walk u v) where
  r := AreHomologous K
  iseqv := equivalence_areHomologous K u v

/-- The type of homology classes of walks in `K` from `u` to `v`. -/
abbrev PathHomologyClass (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (u v : ι) :=
  Quotient (walkHomologySetoid K u v)

/-- Concatenation preserves walk homology. -/
theorem AreHomologous.append {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {u v w : ι} {p₁ p₂ : K.oneSkeleton.Walk u v} {q₁ q₂ : K.oneSkeleton.Walk v w}
    (hp : AreHomologous K p₁ p₂) (hq : AreHomologous K q₁ q₂) :
    AreHomologous K (p₁.append q₁) (p₂.append q₂) := by
  rw [areHomologous_iff] at hp hq ⊢
  have hdiff : walkChain K (p₁.append q₁) - walkChain K (p₂.append q₂) =
      (walkChain K p₁ - walkChain K p₂) + (walkChain K q₁ - walkChain K q₂) := by
    rw [walkChain_append, walkChain_append]
    abel
  rw [hdiff]
  exact Submodule.add_mem _ hp hq

/-- Walk reversal preserves walk homology. -/
theorem AreHomologous.reverse {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {u v : ι} {p q : K.oneSkeleton.Walk u v} (h : AreHomologous K p q) :
    AreHomologous K p.reverse q.reverse := by
  rw [areHomologous_iff] at h ⊢
  have hdiff : walkChain K p.reverse - walkChain K q.reverse =
      -(walkChain K p - walkChain K q) := by
    rw [walkChain_reverse, walkChain_reverse]
    abel
  rw [hdiff]
  exact Submodule.neg_mem _ h

end WalkChainAndHomology

section WalkHomotopy

variable {ι : Type*}

/-- Elementary combinatorial homotopy relation on walks in `K.oneSkeleton` with fixed endpoints,
generated by edge backtracking `(u, v, u) ~ nil`, triangle-face shortcuts `(u, v, z) ~ (u, z)`
across `2`-cells of `K`, congruence under `cons`/`append`, and equivalence closure. -/
inductive AreWalkHomotopic (K : AbstractSimplicialComplex ι) :
    ∀ {u v : ι}, K.oneSkeleton.Walk u v → K.oneSkeleton.Walk u v → Prop
  | backtrack {u v : ι} (h : K.oneSkeleton.Adj u v) :
      AreWalkHomotopic K (.cons h (.cons h.symm .nil)) .nil
  | triangle {u v z : ι} (huv : K.oneSkeleton.Adj u v) (hvz : K.oneSkeleton.Adj v z)
      (huz : K.oneSkeleton.Adj u z) (htri : ∃ σ ∈ K, (σ : Set ι) = {u, v, z}) :
      AreWalkHomotopic K (.cons huv (.cons hvz .nil)) (.cons huz .nil)
  | refl {u v : ι} (p : K.oneSkeleton.Walk u v) : AreWalkHomotopic K p p
  | symm {u v : ι} {p q : K.oneSkeleton.Walk u v} :
      AreWalkHomotopic K p q → AreWalkHomotopic K q p
  | trans {u v : ι} {p q r : K.oneSkeleton.Walk u v} :
      AreWalkHomotopic K p q → AreWalkHomotopic K q r → AreWalkHomotopic K p r
  | cons {u v w : ι} (h : K.oneSkeleton.Adj u v) {p q : K.oneSkeleton.Walk v w} :
      AreWalkHomotopic K p q → AreWalkHomotopic K (.cons h p) (.cons h q)
  | append {u v w : ι} {p₁ p₂ : K.oneSkeleton.Walk u v} {q₁ q₂ : K.oneSkeleton.Walk v w} :
      AreWalkHomotopic K p₁ p₂ → AreWalkHomotopic K q₁ q₂ →
        AreWalkHomotopic K (p₁.append q₁) (p₂.append q₂)

/-- Combinatorial walk homotopy is an equivalence relation on `K.oneSkeleton.Walk u v`. -/
theorem equivalence_areWalkHomotopic (K : AbstractSimplicialComplex ι) (u v : ι) :
    Equivalence (AreWalkHomotopic K (u := u) (v := v)) :=
  ⟨AreWalkHomotopic.refl, AreWalkHomotopic.symm, AreWalkHomotopic.trans⟩

/-- Convenience triangle-face homotopy constructor over `[DecidableEq ι]` from
`({u, v, z} : Finset ι) ∈ K`. -/
theorem AreWalkHomotopic.triangle_of_mem [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {u v z : ι} (huv : K.oneSkeleton.Adj u v) (hvz : K.oneSkeleton.Adj v z)
    (huz : K.oneSkeleton.Adj u z) (htri : ({u, v, z} : Finset ι) ∈ K) :
    AreWalkHomotopic K (.cons huv (.cons hvz .nil)) (.cons huz .nil) :=
  AreWalkHomotopic.triangle huv hvz huz ⟨{u, v, z}, htri, by simp⟩

private lemma inChainBoundary_one_triangle_mem_range [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {a b d : ι} (hab : a < b) (hbd : b < d)
    (ha : K.oneSkeleton.Adj a b) (hb : K.oneSkeleton.Adj b d) (hc : K.oneSkeleton.Adj a d)
    (hmem : ({a, b, d} : Finset ι) ∈ K) :
    edgeChain K ha + edgeChain K hb - edgeChain K hc ∈
      LinearMap.range (inChainBoundary K 1).toLinearMap := by
  let c : K.RealizationCell 2 :=
    ⟨⟨{a, b, d}, hmem⟩, by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbd.ne]
      simp [hab.ne, (hab.trans hbd).ne]⟩
  have hstrict : StrictMono (![a, b, d] : Fin 3 → ι) :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp [hab, hbd]
  have hrange : Set.range c.vertexEmbedding = Set.range (![a, b, d] : Fin 3 → ι) := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : c.vertexEmbedding i ∈ c.1.1 := c.vertexEmbedding_mem i
      simp only [c, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h0 | h1 | h2
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
      · exact ⟨2, h2.symm⟩
    · rintro ⟨i, rfl⟩
      have hmem' : (![a, b, d] : Fin 3 → ι) i ∈ Finset.univ.image c.vertexEmbedding := by
        rw [RealizationCell.image_vertexEmbedding]
        fin_cases i <;> simp [c]
      rcases Finset.mem_image.mp hmem' with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
  have hsorted : ⇑c.vertexEmbedding = ![a, b, d] :=
    (c.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT hstrict).mp hrange
  have hf0 : c.face 0 = edgeCell K hb := by
    refine RealizationCell.ext ?_
    rw [RealizationCell.face_val, congrFun hsorted 0, Matrix.cons_val_zero, edgeCell_val]
    ext x
    simp only [c, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind [hab.ne, hbd.ne]
  have hf1 : c.face 1 = edgeCell K hc := by
    refine RealizationCell.ext ?_
    rw [RealizationCell.face_val, congrFun hsorted 1, Matrix.cons_val_one, Matrix.cons_val_zero,
      edgeCell_val]
    ext x
    simp only [c, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind [hab.ne, hbd.ne]
  have hf2 : c.face 2 = edgeCell K ha := by
    refine RealizationCell.ext ?_
    have h2 : (![a, b, d] : Fin 3 → ι) 2 = d := rfl
    rw [RealizationCell.face_val, congrFun hsorted 2, h2, edgeCell_val]
    ext x
    simp only [c, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind [hab.ne, hbd.ne]
  refine ⟨K.hilbertBasis 2 c, ?_⟩
  rw [ContinuousLinearMap.coe_coe, inChainBoundary_hilbertBasis, Fin.sum_univ_three, hf0, hf1,
    hf2, edgeChain_of_lt K ha hab, edgeChain_of_lt K hb hbd, edgeChain_of_lt K hc (hab.trans hbd)]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    Even.neg_one_pow (by decide : Even 2)]
  abel

private lemma triangle_edgeChain_mem_range_inChainBoundary [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {u v z : ι} (huv : K.oneSkeleton.Adj u v) (hvz : K.oneSkeleton.Adj v z)
    (huz : K.oneSkeleton.Adj u z) (htri : ∃ σ ∈ K, (σ : Set ι) = {u, v, z}) :
    edgeChain K huv + edgeChain K hvz - edgeChain K huz ∈
      LinearMap.range (inChainBoundary K 1).toLinearMap := by
  obtain ⟨σ, hσ, hset⟩ := htri
  have hmem : ({u, v, z} : Finset ι) ∈ K := by
    have hcoe : (σ : Set ι) = (({u, v, z} : Finset ι) : Set ι) := by simpa using hset
    rwa [← Finset.coe_inj.mp hcoe]
  rcases lt_or_gt_of_ne huv.1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hvz.1 with h2 | h2 <;>
    rcases lt_or_gt_of_ne huz.1 with h3 | h3
  · exact inChainBoundary_one_triangle_mem_range K h1 h2 huv hvz huz hmem
  · exact absurd (h1.trans (h2.trans h3)) (lt_irrefl _)
  · have hmem' : ({u, z, v} : Finset ι) ∈ K := by
      convert hmem using 1; ext w; simp [or_comm]
    have hm := inChainBoundary_one_triangle_mem_range K h3 h2 huz hvz.symm huv hmem'
    rw [edgeChain_symm K hvz] at hm
    have heq : edgeChain K huv + edgeChain K hvz - edgeChain K huz =
        -(edgeChain K huz + -edgeChain K hvz - edgeChain K huv) := by abel
    rw [heq]
    exact Submodule.neg_mem _ hm
  · have hmem' : ({z, u, v} : Finset ι) ∈ K := by
      convert hmem using 1; ext w; simp [or_comm, or_left_comm]
    have hm := inChainBoundary_one_triangle_mem_range K h3 h1 huz.symm huv hvz.symm hmem'
    rw [edgeChain_symm K huz, edgeChain_symm K hvz] at hm
    have heq : edgeChain K huv + edgeChain K hvz - edgeChain K huz =
        -edgeChain K huz + edgeChain K huv - -edgeChain K hvz := by abel
    rw [heq]
    exact hm
  · have hmem' : ({v, u, z} : Finset ι) ∈ K := by
      convert hmem using 1; ext w; simp [or_left_comm]
    have hm := inChainBoundary_one_triangle_mem_range K h1 h3 huv.symm huz hvz hmem'
    rw [edgeChain_symm K huv] at hm
    have heq : edgeChain K huv + edgeChain K hvz - edgeChain K huz =
        -(-edgeChain K huv + edgeChain K huz - edgeChain K hvz) := by abel
    rw [heq]
    exact Submodule.neg_mem _ hm
  · have hmem' : ({v, z, u} : Finset ι) ∈ K := by
      convert hmem using 1; ext w; simp [or_comm, or_left_comm]
    have hm := inChainBoundary_one_triangle_mem_range K h2 h3 hvz huz.symm huv.symm hmem'
    rw [edgeChain_symm K huz, edgeChain_symm K huv] at hm
    have heq : edgeChain K huv + edgeChain K hvz - edgeChain K huz =
        edgeChain K hvz + -edgeChain K huz - -edgeChain K huv := by abel
    rw [heq]
    exact hm
  · exact absurd (h3.trans (h2.trans h1)) (lt_irrefl _)
  · have hmem' : ({z, v, u} : Finset ι) ∈ K := by
      convert hmem using 1; ext w; simp [or_comm, or_left_comm]
    have hm := inChainBoundary_one_triangle_mem_range K h2 h1 hvz.symm huv.symm huz.symm hmem'
    rw [edgeChain_symm K hvz, edgeChain_symm K huv, edgeChain_symm K huz] at hm
    have heq : edgeChain K huv + edgeChain K hvz - edgeChain K huz =
        -(-edgeChain K hvz + -edgeChain K huv - -edgeChain K huz) := by abel
    rw [heq]
    exact Submodule.neg_mem _ hm

/-- Combinatorially homotopic walks with fixed endpoints are homologous. -/
theorem AreWalkHomotopic.areHomologous [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {u v : ι} {p q : K.oneSkeleton.Walk u v}
    (h : AreWalkHomotopic K p q) : AreHomologous K p q := by
  induction h with
  | backtrack hadj =>
    rw [areHomologous_iff, walkChain_cons, walkChain_cons, walkChain_nil,
      edgeChain_symm K hadj, add_zero, add_neg_cancel, sub_self]
    exact Submodule.zero_mem _
  | triangle huv hvz huz htri =>
    rw [areHomologous_iff, walkChain_cons, walkChain_cons, walkChain_nil, walkChain_cons,
      walkChain_nil, add_zero, add_zero]
    exact triangle_edgeChain_mem_range_inChainBoundary K huv hvz huz htri
  | refl p => exact areHomologous_refl K p
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons hadj _ ih =>
    rw [areHomologous_iff] at ih ⊢
    simpa only [walkChain_cons, add_sub_add_left_eq_sub] using ih
  | append _ _ ih1 ih2 => exact ih1.append ih2

end WalkHomotopy

end Papers.arxiv_2406_19551
