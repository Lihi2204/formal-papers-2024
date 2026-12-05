module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v1), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Papers.arxiv_2406_09769.Defs

/-!
# Tree Tensor Network Canonical Form and Subtree Isometry

Formalization (using only the standard Lean axioms, without `sorry`) of vertex orthogonalization,
subtree canonical form `canonical_form_T(u, v)`, and the isometric subtree contraction property
(`def:canonical_form`, `2d.tex:91-106`):

- `CoreRowIdx`, `vertexCore`, `combineCoreBond`, `coreUnfold`, and `IsOrthogonalToward`: core
  matricization of vertex `w` towards neighbor `p` and column-orthonormality condition.
- `IsCanonicalForm`, `IsCanonicalForm.isOrthogonalToward_root`, and `IsCanonicalForm.of_child`:
  recursive subtree canonical form along `T.edgeSide u v`.
- `subtreeMat`, `IsCanonicalForm.subtreeMat_isUnitaryCols`, and
  `IsCanonicalForm.subtreeMat_transpose_mul_self`: inductive proof that canonical subtrees
  contract to matrices with orthonormal columns (`subtreeMatᵀ * subtreeMat = 1`).

## Source correspondence

* `2d.tex:91-106`: `CoreRowIdx`, `vertexCore`, `combineCoreBond`, `coreUnfold`,
  `IsOrthogonalToward`, `subtreeMat`, `IsCanonicalForm`,
  `IsCanonicalForm.subtreeMat_isUnitaryCols`, `IsCanonicalForm.subtreeMat_transpose_mul_self`.
-/

public section

namespace Papers.arxiv_2406_09769

section TreeCanonicalForm

open TreeTensorNetwork SimpleGraph
open scoped Matrix

private lemma isUnitaryCols_tr {ι κ : Type*} [Fintype ι] [DecidableEq κ] {Q : Matrix ι κ ℝ}
    (hQ : Q.IsUnitaryCols) : Matrix.transpose Q * Q = 1 := by
  simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ

section CoreUnfolding

variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} {Vext : Finset V}
  {n : Vext → ℕ} {r : T.edgeSet → ℕ}

/-- Row index of the core matricization of vertex `w` towards neighbor `p`: the physical index at
`w` (or a trivial `Fin 1` slot when `w ∉ Vext`) paired with all virtual bond indices incident to
neighbors `u ≠ p`. -/
abbrev CoreRowIdx (T : SimpleGraph V) (Vext : Finset V) (n : Vext → ℕ)
    (r : T.edgeSet → ℕ) (w p : V) : Type _ :=
  (Fin (if hw : w ∈ Vext then n ⟨w, hw⟩ else 1)) ×
    ((u : {u : T.neighborSet w // u.1 ≠ p}) → Fin (r ⟨s(w, u.1.1), u.1.2⟩))

/-- Unified vertex-core evaluation at `w : V`, dispatching `w ∈ Vext` to `extCore` and
`w ∉ Vext` to `intCore`. -/
def vertexCore (G : TreeTensor T Vext n r ℝ) (w : V)
    (iw : Fin (if hw : w ∈ Vext then n ⟨w, hw⟩ else 1))
    (α : (u : T.neighborSet w) → Fin (r ⟨s(w, u.1), u.2⟩)) : ℝ :=
  if hw : w ∈ Vext then G.extCore ⟨w, hw⟩ (Fin.cast (dite_eq_left hw) iw) α
  else G.intCore ⟨w, hw⟩ α

theorem vertexCore_def (G : TreeTensor T Vext n r ℝ) (w : V)
    (iw : Fin (if hw : w ∈ Vext then n ⟨w, hw⟩ else 1))
    (α : (u : T.neighborSet w) → Fin (r ⟨s(w, u.1), u.2⟩)) :
    vertexCore G w iw α = if hw : w ∈ Vext then
      G.extCore ⟨w, hw⟩ (Fin.cast (dite_eq_left hw) iw) α else G.intCore ⟨w, hw⟩ α := by
  simp only [vertexCore]

theorem vertexCore_of_mem (G : TreeTensor T Vext n r ℝ) {w : V} (hw : w ∈ Vext)
    (iw : Fin (if hw : w ∈ Vext then n ⟨w, hw⟩ else 1))
    (α : (u : T.neighborSet w) → Fin (r ⟨s(w, u.1), u.2⟩)) :
    vertexCore G w iw α = G.extCore ⟨w, hw⟩ (Fin.cast (dite_eq_left hw) iw) α := by
  simp only [vertexCore, dite_eq_left hw]

theorem vertexCore_of_notMem (G : TreeTensor T Vext n r ℝ) {w : V} (hw : w ∉ Vext)
    (iw : Fin (if hw : w ∈ Vext then n ⟨w, hw⟩ else 1))
    (α : (u : T.neighborSet w) → Fin (r ⟨s(w, u.1), u.2⟩)) :
    vertexCore G w iw α = G.intCore ⟨w, hw⟩ α := by simp only [vertexCore, dite_eq_right hw]

/-- Combines non-`p` incident bond indices `rowBonds` and the `p`-bond index `col` into a full
local bond assignment around vertex `w`. -/
def combineCoreBond (w p : V) (hwp : T.Adj w p)
    (rowBonds : (u : {u : T.neighborSet w // u.1 ≠ p}) → Fin (r ⟨s(w, u.1.1), u.1.2⟩))
    (col : Fin (r ⟨s(w, p), hwp⟩)) (u : T.neighborSet w) : Fin (r ⟨s(w, u.1), u.2⟩) :=
  if hu : u.1 = p then Fin.cast (by subst hu; rfl) col else rowBonds ⟨u, hu⟩

theorem combineCoreBond_def (w p : V) (hwp : T.Adj w p)
    (rowBonds : (u : {u : T.neighborSet w // u.1 ≠ p}) → Fin (r ⟨s(w, u.1.1), u.1.2⟩))
    (col : Fin (r ⟨s(w, p), hwp⟩)) (u : T.neighborSet w) :
    combineCoreBond w p hwp rowBonds col u =
      if hu : u.1 = p then Fin.cast (by subst hu; rfl) col else rowBonds ⟨u, hu⟩ := by
  simp only [combineCoreBond]

@[simp] theorem combineCoreBond_self (w p : V) (hwp : T.Adj w p)
    (rowBonds : (u : {u : T.neighborSet w // u.1 ≠ p}) → Fin (r ⟨s(w, u.1.1), u.1.2⟩))
    (col : Fin (r ⟨s(w, p), hwp⟩)) :
    combineCoreBond w p hwp rowBonds col ⟨p, hwp⟩ = col := by simp [combineCoreBond]

@[simp] theorem combineCoreBond_of_ne (w p : V) (hwp : T.Adj w p)
    (rowBonds : (u : {u : T.neighborSet w // u.1 ≠ p}) → Fin (r ⟨s(w, u.1.1), u.1.2⟩))
    (col : Fin (r ⟨s(w, p), hwp⟩)) (u : T.neighborSet w) (hu : u.1 ≠ p) :
    combineCoreBond w p hwp rowBonds col u = rowBonds ⟨u, hu⟩ := by simp [combineCoreBond, hu]

/-- Core matricization `coreUnfold G w p hwp` placing physical and non-`p` bonds on rows and
the `p`-bond on columns. -/
def coreUnfold (G : TreeTensor T Vext n r ℝ) (w p : V) (hwp : T.Adj w p) :
    Matrix (CoreRowIdx T Vext n r w p) (Fin (r ⟨s(w, p), hwp⟩)) ℝ :=
  Matrix.of fun row col ↦ vertexCore G w row.1 (combineCoreBond w p hwp row.2 col)

theorem coreUnfold_def (G : TreeTensor T Vext n r ℝ) (w p : V) (hwp : T.Adj w p) :
    coreUnfold G w p hwp = Matrix.of fun row col ↦
      vertexCore G w row.1 (combineCoreBond w p hwp row.2 col) := by
  simp only [coreUnfold]

@[simp] theorem coreUnfold_apply (G : TreeTensor T Vext n r ℝ) (w p : V) (hwp : T.Adj w p)
    (row : CoreRowIdx T Vext n r w p) (col : Fin (r ⟨s(w, p), hwp⟩)) :
    coreUnfold G w p hwp row col =
      vertexCore G w row.1 (combineCoreBond w p hwp row.2 col) := by
  simp only [coreUnfold, Matrix.of_apply]

/-- Vertex `w` is orthogonalized towards its neighbor `p` (`hwp : T.Adj w p`) when the core
matricization `coreUnfold G w p hwp` has orthonormal columns (`Mᵀ * M = 1`). -/
def IsOrthogonalToward [Fintype V] [DecidableRel T.Adj] (G : TreeTensor T Vext n r ℝ)
    (w p : V) (hwp : T.Adj w p) : Prop := (coreUnfold G w p hwp).IsUnitaryCols

theorem isOrthogonalToward_def [Fintype V] [DecidableRel T.Adj] (G : TreeTensor T Vext n r ℝ)
    (w p : V) (hwp : T.Adj w p) :
    IsOrthogonalToward G w p hwp ↔ (coreUnfold G w p hwp).IsUnitaryCols := Iff.rfl

@[simp] theorem isOrthogonalToward_iff [Fintype V] [DecidableRel T.Adj]
    (G : TreeTensor T Vext n r ℝ) (w p : V) (hwp : T.Adj w p) :
    IsOrthogonalToward G w p hwp ↔ (coreUnfold G w p hwp).IsUnitaryCols := Iff.rfl

/-- Transport `IsOrthogonalToward` along equality of target neighbors. -/
theorem isOrthogonalToward_of_eq [Fintype V] [DecidableRel T.Adj]
    {G : TreeTensor T Vext n r ℝ} {w p₁ p₂ : V} {h₁ : T.Adj w p₁} (h₂ : T.Adj w p₂)
    (hp : p₁ = p₂) (h : IsOrthogonalToward G w p₁ h₁) : IsOrthogonalToward G w p₂ h₂ := by
  subst hp; exact h

end CoreUnfolding

section TreeHelpers

private lemma isBridge_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) : T.IsBridge s(u, v) :=
  isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv

/-- Every vertex in `T.edgeSide u v` across a tree edge `huv : T.Adj u v` is distinct from
`v`. -/
theorem mem_edgeSide_ne_other {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (huv : T.Adj u v) (hw : w ∈ T.edgeSide u v) : w ≠ v :=
  fun h ↦ (isBridge_of_adj hT huv).notMem_edgeSide (h ▸ hw)

/-- Every vertex `w ∈ T.edgeSide u v` across a tree edge `huv : T.Adj u v` is adjacent to its
parent `hT.treeParent v w` in the `v`-rooted tree. -/
theorem adj_treeParent_of_mem_edgeSide {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v w : V} (huv : T.Adj u v) (hw : w ∈ T.edgeSide u v) :
    T.Adj w (hT.treeParent v w) :=
  (hT.adj_treeParent (mem_edgeSide_ne_other hT huv hw)).symm

private lemma edgeSide_child_subset_erase {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v c : V} (huc : T.Adj u c) (hc : c ≠ v) :
    T.edgeSide c u ⊆ (T.edgeSide u v).erase u := fun w hw ↦ by
  refine Finset.mem_erase.mpr ⟨mem_edgeSide_ne_other hT huc.symm hw, ?_⟩
  obtain ⟨q⟩ := mem_edgeSide.mp hw
  have hwalk {a b : V} (p : (T.deleteEdges {s(c, u)}).Walk a b) :
      a ∈ T.edgeSide c u → a ∈ T.edgeSide u v → b ∈ T.edgeSide u v := by
    induction p with
    | nil => exact fun _ ha ↦ ha
    | @cons a d b had _ ih =>
      intro ha_cu ha_uv; obtain ⟨had_adj, had_ne⟩ := deleteEdges_adj.mp had
      have hd_cu := (had_adj.mem_edgeSide_iff had_ne).mp ha_cu
      refine ih hd_cu ((had_adj.mem_edgeSide_iff fun heq ↦ ?_).mp ha_uv)
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left u v) with rfl | rfl
      exacts [mem_edgeSide_ne_other hT huc.symm ha_cu rfl,
        mem_edgeSide_ne_other hT huc.symm hd_cu rfl]
  exact hwalk q (T.self_mem_edgeSide c u)
    ((huc.mem_edgeSide_iff fun h ↦ hc (Sym2.congr_right.mp h)).mp (T.self_mem_edgeSide u v))

private lemma mem_edgeSide_child {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v c : V} (huc : T.Adj u c) (hc : c ≠ v) {w : V}
    (hw : w ∈ T.edgeSide c u) : w ∈ T.edgeSide u v := by
  classical
  exact Finset.mem_of_mem_erase (edgeSide_child_subset_erase hT huc hc hw)

private lemma mem_sideEdges_nbr {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (c : {c : T.neighborSet u // c.1 ≠ v}) :
    (⟨s(u, c.1.1), c.1.2⟩ : T.edgeSet) ∈ sideEdges T u v :=
  (edge_mem_sideEdges_iff hT huv _).mpr ⟨fun heq ↦ c.2 (Sym2.congr_right.mp heq), u,
    Sym2.mem_mk_left u c.1.1, T.self_mem_edgeSide u v⟩

private lemma mem_sideEdges_child {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v c : V} (huc : T.Adj u c) (hc : c ≠ v) {e : T.edgeSet}
    (he : e ∈ sideEdges T c u) : e ∈ sideEdges T u v :=
  fun x hx ↦ mem_edgeSide_child hT huc hc (he x hx)

/-- Tree parent equality when re-rooting across an edge `hab : T.Adj a b` away from `b`'s side. -/
theorem treeParent_eq_of_notMem_edgeSide {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r a b w : V} (hab : T.Adj a b) (hr : r ∉ T.edgeSide b a)
    (hw : w ∈ T.edgeSide b a) : hT.treeParent r w = hT.treeParent a w := by
  classical
  have hwa := mem_edgeSide_ne_other hT hab.symm hw
  have he_rw : s(a, b) ∈ (hT.uniquePath r w).edges :=
    ((hT.uniquePath_isPath r w).mem_edges_iff_notMem_edgeSide hT.isAcyclic
      ((mem_edgeSide_swap_iff_notMem hT hab.symm).mpr hr)).mpr
      ((mem_edgeSide_swap_iff_notMem hT hab).mp hw)
  have hchild := hT.isChild_treeParent hwa
  refine (hT.treeParent_eq_iff (fun h : w = r ↦ hr (h ▸ hw))).mpr ⟨hchild.adj, ?_⟩
  rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support
    (Walk.fst_mem_support_of_mem_edges _ he_rw), Walk.support_append, List.mem_append]
  by_cases hza : hT.treeParent a w = a
  · exact Or.inl (by rw [hza]; exact Walk.end_mem_support _)
  · refine Or.inr ?_; have hm := (hT.isAncestor_def _ _ _).mp hchild.isAncestor
    cases hp : hT.uniquePath a w with
    | nil => exact absurd rfl hwa
    | cons _ _ => rw [hp, Walk.support_cons, List.mem_cons] at hm; exact hm.resolve_left hza

/-- The root `o` never lies in the `v`-side of the edge `(v, treeParent o v)`. -/
theorem notMem_edgeSide_root_treeParent {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {o v : V} (hv : v ≠ o) : o ∉ T.edgeSide v (hT.treeParent o v) := by
  have hvp := hT.adj_treeParent hv
  have hpath : hT.uniquePath o v =
      (hT.uniquePath o (hT.treeParent o v)).append (.cons hvp .nil) := by
    rw [← hT.uniquePath_append_of_mem_support
      ((hT.isAncestor_def _ _ _).mp (hT.isChild_treeParent hv).isAncestor)]
    exact congrArg _ (hT.uniquePath_eq_of_isPath
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvp.ne]))).symm
  exact ((hT.uniquePath_isPath v o).mem_edges_iff_notMem_edgeSide hT.isAcyclic
    (T.self_mem_edgeSide v _)).mp (by
      rw [← hT.uniquePath_reverse, Walk.edges_reverse, List.mem_reverse, hpath, Walk.edges_append,
        List.mem_append]; exact Or.inr (by simp [Sym2.eq_swap]))

private lemma mem_sideEdges_child_of_not_mem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (e : sideEdges T u v) (hue : u ∉ e.1.1) :
    ∃! c : {c : T.neighborSet u // c.1 ≠ v}, e.1 ∈ sideEdges T c.1.1 u := by
  obtain ⟨c, hc, huniq⟩ := (mem_sideEdges_iff_existsUnique hT u e.1).mp hue
  refine ⟨⟨c, fun heq ↦ Finset.disjoint_left.mp (isBridge_of_adj hT huv).disjoint_edgeSide
    (e.2 _ (Sym2.out_fst_mem _)) (by have hm := hc _ (Sym2.out_fst_mem e.1.1); rwa [heq] at hm)⟩,
    hc, fun c' hc' ↦ Subtype.ext (huniq c'.1 hc')⟩

end TreeHelpers

section CanonicalFormAndSubtree

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ}

/-- Matrix form of the contracted `u`-side subtree evaluation `G.subtreeEval u v huv`, with
`u`-side physical modes indexing rows and the cut edge `s(u, v)` indexing columns. -/
noncomputable def subtreeMat (G : TreeTensor T Vext n r ℝ) (u v : V) (huv : T.Adj u v) :
    Matrix ((w : sideExt T Vext u v) → Fin (n w.1)) (Fin (r ⟨s(u, v), huv⟩)) ℝ :=
  Matrix.of fun i_sub α_e ↦ G.subtreeEval u v huv α_e i_sub

theorem subtreeMat_def (G : TreeTensor T Vext n r ℝ) (u v : V) (huv : T.Adj u v) :
    subtreeMat G u v huv = Matrix.of fun i_sub α_e ↦ G.subtreeEval u v huv α_e i_sub := by
  simp only [subtreeMat]

@[simp] theorem subtreeMat_apply (G : TreeTensor T Vext n r ℝ) (u v : V) (huv : T.Adj u v)
    (i_sub : (w : sideExt T Vext u v) → Fin (n w.1)) (α_e : Fin (r ⟨s(u, v), huv⟩)) :
    subtreeMat G u v huv i_sub α_e = G.subtreeEval u v huv α_e i_sub := by
  simp only [subtreeMat, Matrix.of_apply]

variable [DecidableRel T.Adj]

/-- Subtree canonical form `canonical_form_T(u, v)`: every vertex `w ∈ T.edgeSide u v` is
orthogonalized towards its parent `hT.treeParent v w` on the unique path to `v`. -/
def IsCanonicalForm (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (u v : V)
    (huv : T.Adj u v) : Prop :=
  ∀ w (hw : w ∈ T.edgeSide u v),
    IsOrthogonalToward G w (hT.treeParent v w) (adj_treeParent_of_mem_edgeSide hT huv hw)

theorem isCanonicalForm_def (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (u v : V)
    (huv : T.Adj u v) :
    IsCanonicalForm G hT u v huv ↔ ∀ w (hw : w ∈ T.edgeSide u v),
      IsOrthogonalToward G w (hT.treeParent v w) (adj_treeParent_of_mem_edgeSide hT huv hw) :=
  Iff.rfl

/-- Unfolding `IsCanonicalForm` at the boundary vertex `u` yields `IsOrthogonalToward G u v`. -/
theorem IsCanonicalForm.isOrthogonalToward_root {G : TreeTensor T Vext n r ℝ} {hT : T.IsTree}
    {u v : V} {huv : T.Adj u v} (hcan : IsCanonicalForm G hT u v huv) :
    IsOrthogonalToward G u v huv :=
  isOrthogonalToward_of_eq huv
    (hT.isAncestor_treeParent_of_isChild ⟨huv.symm, hT.isAncestor_root v u⟩)
    (hcan u (T.self_mem_edgeSide u v))

/-- Reindexing rows and columns by equivalences preserves `Matrix.IsUnitaryCols`. -/
theorem isUnitaryCols_submatrix_equiv {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq n₁] [DecidableEq n₂]
    {M : Matrix m₁ n₁ ℝ} (hM : M.IsUnitaryCols) (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁) :
    (M.submatrix e₁ e₂).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [e₁.sum_comp (fun i ↦ M i (e₂ j₁) * M i (e₂ j₂))]
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] using
    congr_fun (congr_fun (isUnitaryCols_tr hM) (e₂ j₁)) (e₂ j₂)

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private lemma nbrAdj {u v : V} (c : {c : T.neighborSet u // c.1 ≠ v}) : T.Adj u c.1.1 :=
  (T.mem_neighborSet u c.1.1).mp c.1.2

/-- Restricting `IsCanonicalForm G hT u v huv` to a non-`v` child branch `c` of `u`. -/
theorem IsCanonicalForm.of_child {G : TreeTensor T Vext n r ℝ} {hT : T.IsTree}
    {u v : V} {huv : T.Adj u v} (hcan : IsCanonicalForm G hT u v huv)
    (c : T.neighborSet u) (hc : c.1 ≠ v) :
    IsCanonicalForm G hT c.1 u ((T.mem_neighborSet u c.1).mp c.2).symm := by
  have huc : T.Adj u c.1 := (T.mem_neighborSet u c.1).mp c.2
  intro w hw
  have hv_not : v ∉ T.edgeSide c.1 u :=
    fun hv ↦ (isBridge_of_adj hT huv).notMem_edgeSide (mem_edgeSide_child hT huc hc hv)
  exact isOrthogonalToward_of_eq (adj_treeParent_of_mem_edgeSide hT huc.symm hw)
    (treeParent_eq_of_notMem_edgeSide hT huc hv_not hw) (hcan w (mem_edgeSide_child hT huc hc hw))

private lemma sigma_sub_ext {ι A : Type*} {S : ι → Set A} {c₁ c₂ : ι} (h : c₁ = c₂)
    {a : A} {ha₁ : a ∈ S c₁} {ha₂ : a ∈ S c₂} :
    (⟨c₁, ⟨a, ha₁⟩⟩ : Σ c, S c) = ⟨c₂, ⟨a, ha₂⟩⟩ := by cases h; rfl

private noncomputable def sideStarEquiv (hT : T.IsTree) {A : Type*} (toV : A → V)
    (S : V → V → Set A) (hS : ∀ x y a, a ∈ S x y ↔ toV a ∈ T.edgeSide x y)
    {u v : V} (huv : T.Adj u v) :
    S u v ≃ {a : A // toV a = u} ⊕ (Σ c : {c : T.neighborSet u // c.1 ≠ v}, S c.1.1 u) where
  toFun w := if hwu : toV w.1 = u then .inl ⟨w.1, hwu⟩ else
    let h := existsUnique_neighbor_mem_edgeSide hT hwu
    .inr ⟨⟨h.choose, fun heq ↦ Finset.disjoint_left.mp (isBridge_of_adj hT huv).disjoint_edgeSide
      ((hS u v w.1).mp w.2) (by simpa only [heq] using h.choose_spec.1)⟩,
      ⟨w.1, (hS _ _ _).mpr h.choose_spec.1⟩⟩
  invFun
    | .inl a => ⟨a.1, (hS u v a.1).mpr (a.2.symm ▸ T.self_mem_edgeSide u v)⟩
    | .inr ⟨c, w⟩ =>
      ⟨w.1, (hS u v w.1).mpr (mem_edgeSide_child hT (nbrAdj c) c.2 ((hS _ _ _).mp w.2))⟩
  left_inv | ⟨val, _⟩ => by by_cases hwu : toV val = u <;> simp [hwu]
  right_inv p := by
    rcases p with ⟨_, hp⟩ | ⟨c, ⟨w, hw⟩⟩
    · dsimp only; rw [dite_eq_left hp]
    · have hwu := mem_edgeSide_ne_other hT (nbrAdj c).symm ((hS _ _ _).mp hw)
      dsimp only; rw [dite_eq_right hwu, Sum.inr.injEq]
      exact sigma_sub_ext (S := fun x : {x : T.neighborSet u // x.1 ≠ v} ↦ S x.1.1 u)
        (Subtype.ext ((existsUnique_neighbor_mem_edgeSide hT hwu).choose_spec.2 c.1
          ((hS _ _ _).mp hw)).symm)

private lemma prod_sideStar (hT : T.IsTree) {A : Type*} [Fintype A] (toV : A → V)
    (S : V → V → Set A) [∀ x y, Fintype (S x y)]
    (hS : ∀ x y a, a ∈ S x y ↔ toV a ∈ T.edgeSide x y) {u v : V} (huv : T.Adj u v)
    (g : S u v → ℝ) (f : ∀ c : {c : T.neighborSet u // c.1 ≠ v}, S c.1.1 u → ℝ)
    (hfg : ∀ c w, g ⟨w.1, (hS u v w.1).mpr
      (mem_edgeSide_child hT (nbrAdj c) c.2 ((hS _ _ _).mp w.2))⟩ = f c w) :
    (∏ w : S u v, g w) = (∏ a : {a : A // toV a = u},
        g ⟨a.1, (hS u v a.1).mpr (a.2.symm ▸ T.self_mem_edgeSide u v)⟩) *
      ∏ c : {c : T.neighborSet u // c.1 ≠ v}, ∏ w : S c.1.1 u, f c w := by
  let e := sideStarEquiv hT toV S hS huv
  rw [Fintype.prod_equiv e g (Sum.elim (fun a : {a : A // toV a = u} ↦ g ⟨a.1, (hS u v a.1).mpr
      (a.2.symm ▸ T.self_mem_edgeSide u v)⟩) (fun p ↦ f p.1 p.2)) fun w ↦ by
    rcases h : e w with a | p <;> rw [← e.symm_apply_apply w, h]; exacts [rfl, hfg p.1 p.2],
    Fintype.prod_sum_type, Fintype.prod_sigma]; simp

private lemma app_subtype_eq {ι A : Type*} (β : A → Type*) (S : ι → Set A)
    (f : ∀ i, (a : S i) → β a.1) {i j : ι} (hij : i = j) {a : A} (hi : a ∈ S i) (hj : a ∈ S j) :
    f i ⟨a, hi⟩ = f j ⟨a, hj⟩ := by subst hij; rfl

private noncomputable def sideExtPiStarEquiv (hT : T.IsTree) (Vext : Finset V) (n : Vext → ℕ)
    {u v : V} (huv : T.Adj u v) :
    ((w : sideExt T Vext u v) → Fin (n w.1)) ≃
      Fin (if hu : u ∈ Vext then n ⟨u, hu⟩ else 1) × ((c : {c : T.neighborSet u // c.1 ≠ v}) →
        (w : sideExt T Vext c.1.1 u) → Fin (n w.1)) where
  toFun i_sub := (if hu : u ∈ Vext then
      Fin.cast (dite_eq_left hu).symm (i_sub ⟨⟨u, hu⟩, T.self_mem_edgeSide u v⟩)
    else Fin.cast (dite_eq_right hu).symm 0,
    fun c w ↦ i_sub ⟨w.1, mem_edgeSide_child hT (nbrAdj c) c.2 w.2⟩)
  invFun p w := if hwu : w.1.1 = u then
      Fin.cast ((dite_eq_left (hwu ▸ w.1.2)).trans (congrArg n (Subtype.ext hwu.symm))) p.1
    else let h := existsUnique_neighbor_mem_edgeSide hT hwu
      p.2 ⟨h.choose, fun heq ↦ Finset.disjoint_left.mp (isBridge_of_adj hT huv).disjoint_edgeSide
        w.2 (by simpa only [heq] using h.choose_spec.1)⟩ ⟨w.1, h.choose_spec.1⟩
  left_inv i_sub := funext fun w ↦ by
    by_cases hwu : w.1.1 = u
    · simp only [hwu, ↓reduceDIte, hwu ▸ w.1.2]; exact Fin.ext (by
        simpa using congrArg (fun x : sideExt T Vext u v ↦ (i_sub x).1)
          (Subtype.ext (Subtype.ext hwu) : w = ⟨⟨u, hwu ▸ w.1.2⟩, T.self_mem_edgeSide u v⟩).symm)
    · simp only [hwu, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨iu, ibr⟩
    refine Prod.ext (Fin.ext ?_) (funext fun c ↦ funext fun w ↦ ?_)
    · by_cases hu : u ∈ Vext <;> simp only [hu, ↓reduceDIte, Fin.val_cast]
      have := Nat.lt_of_lt_of_eq iu.isLt (dite_eq_right hu); omega
    · have hwu := mem_edgeSide_ne_other hT (nbrAdj c).symm w.2; simp only [hwu, ↓reduceDIte]
      exact app_subtype_eq (fun w : Vext ↦ Fin (n w)) _ ibr (Subtype.ext
        ((existsUnique_neighbor_mem_edgeSide hT hwu).choose_spec.2 c.1 w.2).symm) _ w.2

private noncomputable def sideEdgeBondEquiv (hT : T.IsTree) (r : T.edgeSet → ℕ)
    {u v : V} (huv : T.Adj u v) :
    ((e : sideEdges T u v) → Fin (r e.1)) ≃
      ((c : {c : T.neighborSet u // c.1 ≠ v}) → Fin (r ⟨s(u, c.1.1), c.1.2⟩)) ×
        ((c : {c : T.neighborSet u // c.1 ≠ v}) → (e : sideEdges T c.1.1 u) → Fin (r e.1)) where
  toFun α_sub := (fun c ↦ α_sub ⟨⟨s(u, c.1.1), c.1.2⟩, mem_sideEdges_nbr hT huv c⟩,
     fun c e ↦ α_sub ⟨e.1, mem_sideEdges_child hT (nbrAdj c) c.2 e.2⟩)
  invFun p e := if hu : u ∈ e.1.1 then
      have huc : T.Adj u (Sym2.Mem.other hu) := by
        rw [← mem_edgeSet, Sym2.other_spec hu]; exact e.1.2
      have hcv : Sym2.Mem.other hu ≠ v := fun heq ↦ ((edge_mem_sideEdges_iff hT huv e.1).mp e.2).1
        (by rw [← Sym2.other_spec hu]; exact congrArg (s(u, ·)) heq)
      Fin.cast (congrArg r (Subtype.ext (Sym2.other_spec hu)))
        (p.1 ⟨⟨Sym2.Mem.other hu, huc⟩, hcv⟩)
    else let h := mem_sideEdges_child_of_not_mem hT huv e hu; p.2 h.choose ⟨e.1, h.choose_spec.1⟩
  left_inv α_sub := funext fun e ↦ by
    by_cases hu : u ∈ e.1.1
    · dsimp only; rw [dite_eq_left hu]; exact Fin.ext (by
        simpa using congrArg (fun y : sideEdges T u v ↦ (α_sub y).1)
          (Subtype.ext (Subtype.ext (Sym2.other_spec hu))))
    · dsimp only; rw [dite_eq_right hu]
  right_inv p := by
    rcases p with ⟨rb, α_br⟩
    refine Prod.ext (funext fun c ↦ ?_) (funext fun c ↦ funext fun e ↦ ?_)
    · have hu : u ∈ s(u, c.1.1) := Sym2.mem_mk_left u c.1.1
      dsimp only; rw [dite_eq_left hu]; exact Fin.ext (by
        simpa using congrArg (fun x : {c : T.neighborSet u // c.1 ≠ v} ↦ (rb x).1)
          (Subtype.ext (Subtype.ext (Sym2.congr_right.mp (Sym2.other_spec hu)))))
    · have hu : u ∉ e.1.1 :=
        fun hm ↦ (isBridge_of_adj hT (nbrAdj c).symm).notMem_edgeSide (e.2 u hm)
      dsimp only; rw [dite_eq_right hu]
      exact app_subtype_eq (fun e : T.edgeSet ↦ Fin (r e)) _ α_br
        ((mem_sideEdges_child_of_not_mem hT huv ⟨e.1,
          mem_sideEdges_child hT (nbrAdj c) c.2 e.2⟩ hu).choose_spec.2 c e.2).symm _ e.2

private lemma subtreeEval_eq_sum_core_prod_subtreeEval (G : TreeTensor T Vext n r ℝ)
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (α_e : Fin (r ⟨s(u, v), huv⟩))
    (iu : Fin (if hu : u ∈ Vext then n ⟨u, hu⟩ else 1))
    (i_br : (c : {c : T.neighborSet u // c.1 ≠ v}) → (w : sideExt T Vext c.1.1 u) → Fin (n w.1)) :
    G.subtreeEval u v huv α_e ((sideExtPiStarEquiv hT Vext n huv).symm (iu, i_br)) =
      ∑ rowBonds : (c : {c : T.neighborSet u // c.1 ≠ v}) → Fin (r ⟨s(u, c.1.1), c.1.2⟩),
        coreUnfold G u v huv (iu, rowBonds) α_e * ∏ c : {c : T.neighborSet u // c.1 ≠ v},
          G.subtreeEval c.1.1 u (nbrAdj c).symm
            (adjEdgeCast r (nbrAdj c) (rowBonds c)) (i_br c) := by
  set i_sub := (sideExtPiStarEquiv hT Vext n huv).symm (iu, i_br)
  have hi_eq := (sideExtPiStarEquiv hT Vext n huv).apply_symm_apply (iu, i_br)
  rw [TreeTensor.subtreeEval_def, ← (sideEdgeBondEquiv hT r huv).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rowBonds _ ↦ ?_
  simp_rw [coreUnfold_apply, TreeTensor.subtreeEval_def, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α_br _ ↦ ?_
  set α_sub := (sideEdgeBondEquiv hT r huv).symm (rowBonds, α_br)
  have hbond := (sideEdgeBondEquiv hT r huv).apply_symm_apply (rowBonds, α_br)
  have hrb c : α_sub ⟨⟨s(u, c.1.1), c.1.2⟩, mem_sideEdges_nbr hT huv c⟩ = rowBonds c :=
    congr_fun (congrArg Prod.fst hbond) c
  have hrest_u : restrictSubtreeBond huv α_e α_sub (T.self_mem_edgeSide u v) =
      combineCoreBond u v huv rowBonds α_e := funext fun b ↦ by
    by_cases hbv : b.1 = v
    · obtain rfl : b = ⟨v, huv⟩ := Subtype.ext hbv
      rw [combineCoreBond_self, restrictSubtreeBond_of_eq huv α_e α_sub _ _ rfl]; rfl
    · rw [combineCoreBond_of_ne _ _ _ _ _ _ hbv, restrictSubtreeBond_of_ne huv α_e α_sub _ _
        (fun h ↦ hbv (Sym2.congr_right.mp h))]; exact Fin.ext (congrArg Fin.val (hrb ⟨b, hbv⟩))
  have hrest_br (c : {c : T.neighborSet u // c.1 ≠ v}) {w : V} (hw : w ∈ T.edgeSide c.1.1 u) :
      restrictSubtreeBond (r := r) huv α_e α_sub (mem_edgeSide_child hT (nbrAdj c) c.2 hw) =
        restrictSubtreeBond (r := r) (nbrAdj c).symm
          (adjEdgeCast r (nbrAdj c) (rowBonds c)) (α_br c) hw := funext fun b ↦ by
    have huc := nbrAdj c; have hw_uv := mem_edgeSide_child hT huc c.2 hw
    have hne_uv : s(w, b.1) ≠ s(u, v) := fun heq ↦ by
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left w b.1) with rfl | rfl
      exacts [mem_edgeSide_ne_other hT huc.symm hw rfl,
        (isBridge_of_adj hT huv).notMem_edgeSide hw_uv]
    rw [restrictSubtreeBond_of_ne huv α_e α_sub _ _ hne_uv]
    by_cases hsc : s(w, b.1) = s(c.1.1, u)
    · rw [restrictSubtreeBond_of_eq huc.symm _ (α_br c) hw b hsc]
      have hsub : (⟨⟨s(w, b.1), b.2⟩, mem_sideEdges_of_adj_ne hw_uv b.2 hne_uv⟩ :
          sideEdges T u v) = ⟨⟨s(u, c.1.1), c.1.2⟩, mem_sideEdges_nbr hT huv c⟩ :=
        Subtype.ext (Subtype.ext (hsc.trans Sym2.eq_swap))
      exact Fin.ext ((congrArg (fun y ↦ (α_sub y).1) hsub).trans
        ((congrArg Fin.val (hrb c)).trans (adjEdgeCast_val r huc (rowBonds c)).symm))
    · rw [restrictSubtreeBond_of_ne huc.symm _ (α_br c) hw b hsc]
      exact congrArg (fun f ↦ f ⟨⟨s(w, b.1), b.2⟩, mem_sideEdges_of_adj_ne hw b.2 hsc⟩)
        (congr_fun (congrArg Prod.snd hbond) c)
  rw [prod_sideStar hT (A := Vext) Subtype.val (sideExt T Vext) (fun _ _ _ ↦ mem_sideExt T) huv
      (fun w ↦ G.extCore w.1 (i_sub w) (restrictSubtreeBond huv α_e α_sub w.2))
      (fun c w ↦ G.extCore w.1 (i_br c w) (restrictSubtreeBond (nbrAdj c).symm
        (adjEdgeCast r (nbrAdj c) (rowBonds c)) (α_br c) w.2))
      (fun c w ↦ congrArg₂ (G.extCore w.1) (by
        have hi : i_sub ⟨w.1, (mem_sideExt T).mpr (mem_edgeSide_child hT (nbrAdj c) c.2
            ((mem_sideExt T).mp w.2))⟩ = i_br c w :=
          congr_fun (congr_fun (congrArg Prod.snd hi_eq) c) w
        exact hi) (hrest_br c w.2)),
    prod_sideStar hT (A := {w : V // w ∉ Vext}) Subtype.val (sideInt T Vext)
      (fun _ _ _ ↦ mem_sideInt T) huv
      (fun w ↦ G.intCore w.1 (restrictSubtreeBond huv α_e α_sub w.2))
      (fun c w ↦ G.intCore w.1 (restrictSubtreeBond (nbrAdj c).symm
        (adjEdgeCast r (nbrAdj c) (rowBonds c)) (α_br c) w.2))
      (fun c w ↦ by dsimp only; rw [hrest_br c w.2])]
  have hu_prod : (∏ a : {a : Vext // a.1 = u}, G.extCore a.1 (i_sub ⟨a.1, (mem_sideExt T).mpr
        (a.2.symm ▸ T.self_mem_edgeSide u v)⟩)
        (restrictSubtreeBond huv α_e α_sub (a.2.symm ▸ T.self_mem_edgeSide u v))) *
      (∏ a : {a : {w : V // w ∉ Vext} // a.1 = u}, G.intCore a.1
        (restrictSubtreeBond huv α_e α_sub (a.2.symm ▸ T.self_mem_edgeSide u v))) =
      vertexCore G u iu (combineCoreBond u v huv rowBonds α_e) := by
    by_cases hu : u ∈ Vext
    · rw [Finset.prod_eq_single (⟨⟨u, hu⟩, rfl⟩ : {a : Vext // a.1 = u})
          (fun b _ hb ↦ absurd (Subtype.ext (Subtype.ext b.2)) hb) (by simp),
        Finset.prod_eq_one (fun (a : {a : {w : V // w ∉ Vext} // a.1 = u}) _ ↦
          False.elim (a.1.2 (a.2.symm ▸ hu))), mul_one, vertexCore_of_mem G hu,
        show i_sub ⟨⟨u, hu⟩, T.self_mem_edgeSide u v⟩ = Fin.cast (dite_eq_left hu) iu from
          Fin.ext (by simp [i_sub, sideExtPiStarEquiv]), hrest_u]
    · rw [Finset.prod_eq_one (fun (a : {a : Vext // a.1 = u}) _ ↦ False.elim (hu (a.2 ▸ a.1.2))),
        one_mul, Finset.prod_eq_single (⟨⟨u, hu⟩, rfl⟩ : {a : {w : V // w ∉ Vext} // a.1 = u})
          (fun b _ hb ↦ absurd (Subtype.ext (Subtype.ext b.2)) hb) (by simp),
        vertexCore_of_notMem G hu, hrest_u]
  rw [mul_mul_mul_comm, hu_prod, ← Finset.prod_mul_distrib]

private lemma sum_prod_sum_mul_eq_sum_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β γ : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Fintype (γ i)]
    (a₁ a₂ : ((i : ι) → β i) → ℝ) (S : ∀ i, β i → γ i → ℝ)
    (horth : ∀ i b₁ b₂, ∑ g : γ i, S i b₁ g * S i b₂ g = if b₁ = b₂ then 1 else 0) :
    (∑ ibr : (i : ι) → γ i, (∑ rb₁ : (i : ι) → β i, a₁ rb₁ * ∏ i, S i (rb₁ i) (ibr i)) *
      (∑ rb₂ : (i : ι) → β i, a₂ rb₂ * ∏ i, S i (rb₂ i) (ibr i))) =
      ∑ rb : (i : ι) → β i, a₁ rb * a₂ rb := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rb₁ _ ↦ ?_; rw [Finset.sum_comm]
  have hpair rb₂ : (∑ ibr : (i : ι) → γ i,
      (a₁ rb₁ * ∏ i, S i (rb₁ i) (ibr i)) * (a₂ rb₂ * ∏ i, S i (rb₂ i) (ibr i))) =
      (a₁ rb₁ * a₂ rb₂) * if rb₁ = rb₂ then 1 else 0 := by
    simp_rw [show ∀ ibr : (i : ι) → γ i, (a₁ rb₁ * ∏ i, S i (rb₁ i) (ibr i)) *
        (a₂ rb₂ * ∏ i, S i (rb₂ i) (ibr i)) = (a₁ rb₁ * a₂ rb₂) *
        ∏ i, S i (rb₁ i) (ibr i) * S i (rb₂ i) (ibr i) from fun _ ↦ by
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib], ← Finset.mul_sum]
    congr 1; rw [← Fintype.prod_sum (fun i g ↦ S i (rb₁ i) g * S i (rb₂ i) g)]; simp_rw [horth]
    by_cases h12 : rb₁ = rb₂; · simp [h12]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h12; rw [ite_eq_right_iff.mpr (absurd · h12)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr (absurd · hi))
  simp_rw [hpair]; simp

private lemma subtreeMat_isUnitaryCols_of_card (hT : T.IsTree) (N : ℕ) :
    ∀ (r : T.edgeSet → ℕ) (G : TreeTensor T Vext n r ℝ) (u v : V) (huv : T.Adj u v),
      (T.edgeSide u v).card ≤ N → IsCanonicalForm G hT u v huv →
      (subtreeMat G u v huv).IsUnitaryCols := by
  induction N with
  | zero =>
    intro r G u v huv hc _; have := Finset.card_pos.mpr ⟨u, T.self_mem_edgeSide u v⟩; omega
  | succ N ih =>
    intro r G u v huv hcard hcan
    have hih (c : {c : T.neighborSet u // c.1 ≠ v}) :
        (subtreeMat G c.1.1 u (nbrAdj c).symm).IsUnitaryCols :=
      have hle := Finset.card_le_card (edgeSide_child_subset_erase hT (nbrAdj c) c.2)
      have her := Finset.card_erase_add_one (T.self_mem_edgeSide u v)
      ih r G c.1.1 u (nbrAdj c).symm (by omega) (hcan.of_child c.1 c.2)
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext α₁ α₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, subtreeMat_apply]
    rw [← (sideExtPiStarEquiv hT Vext n huv).symm.sum_comp, Fintype.sum_prod_type]
    have hstep iu : (∑ ibr,
        G.subtreeEval u v huv α₁ ((sideExtPiStarEquiv hT Vext n huv).symm (iu, ibr)) *
        G.subtreeEval u v huv α₂ ((sideExtPiStarEquiv hT Vext n huv).symm (iu, ibr))) =
        ∑ rb : (c : {c : T.neighborSet u // c.1 ≠ v}) → Fin (r ⟨s(u, c.1.1), c.1.2⟩),
          coreUnfold G u v huv (iu, rb) α₁ * coreUnfold G u v huv (iu, rb) α₂ := by
      simp_rw [subtreeEval_eq_sum_core_prod_subtreeEval G hT huv]
      refine sum_prod_sum_mul_eq_sum_of_orth _ _ (fun c β i_c ↦
        G.subtreeEval c.1.1 u (nbrAdj c).symm (adjEdgeCast r (nbrAdj c) β) i_c) fun c b₁ b₂ ↦ ?_
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        (adjEdgeCast r (nbrAdj c)).apply_eq_iff_eq] using congr_fun
        (congr_fun (isUnitaryCols_tr (hih c)) (adjEdgeCast r (nbrAdj c) b₁))
        (adjEdgeCast r (nbrAdj c) b₂)
    simp_rw [hstep, ← Fintype.sum_prod_type (fun row : CoreRowIdx T Vext n r u v ↦
      coreUnfold G u v huv row α₁ * coreUnfold G u v huv row α₂)]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congr_fun (congr_fun (isUnitaryCols_tr hcan.isOrthogonalToward_root) α₁) α₂

/-- **Subtree contraction isometry (`def:canonical_form`).** If `G` is in canonical form on
`T.edgeSide u v` towards `(u, v)`, then the contracted `u`-side subtree matrix
`subtreeMat G u v huv` has orthonormal columns
(`(subtreeMat G u v huv)ᵀ * subtreeMat G u v huv = 1`). -/
theorem IsCanonicalForm.subtreeMat_isUnitaryCols {G : TreeTensor T Vext n r ℝ} {hT : T.IsTree}
    {u v : V} {huv : T.Adj u v} (hcan : IsCanonicalForm G hT u v huv) :
    (subtreeMat G u v huv).IsUnitaryCols :=
  subtreeMat_isUnitaryCols_of_card hT (T.edgeSide u v).card r G u v huv le_rfl hcan

/-- Orthonormal-column matrix identity `(subtreeMat G u v huv)ᵀ * subtreeMat G u v huv = 1`
for a subtree in canonical form. -/
theorem IsCanonicalForm.subtreeMat_transpose_mul_self {G : TreeTensor T Vext n r ℝ}
    {hT : T.IsTree} {u v : V} {huv : T.Adj u v} (hcan : IsCanonicalForm G hT u v huv) :
    (subtreeMat G u v huv)ᵀ * subtreeMat G u v huv = 1 :=
  isUnitaryCols_tr hcan.subtreeMat_isUnitaryCols

end CanonicalFormAndSubtree

end TreeCanonicalForm

end Papers.arxiv_2406_09769
