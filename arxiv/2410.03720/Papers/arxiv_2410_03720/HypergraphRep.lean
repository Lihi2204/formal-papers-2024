module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03720.Defs

/-!
# Variable Relational Hypergraph Representation for QCQPs and QPs

This module formalizes the `3`-uniform variable relational hypergraph representation of QCQPs and
its specialization to quadratic programs from `arXiv:2410.03720v1`
(`main.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.03720».VRHVertex`, `Papers.«arxiv-2410.03720».varVertexSet`,
  `Papers.«arxiv-2410.03720».extVarVertexSet`, `Papers.«arxiv-2410.03720».constraintVertexSet`,
  `Papers.«arxiv-2410.03720».objVertexSet`: vertex alphabet and partition of the variable relational
  hypergraph.
- `Papers.«arxiv-2410.03720».voHyperedges`, `Papers.«arxiv-2410.03720».vcHyperedges`,
  `Papers.«arxiv-2410.03720».varRelHypergraph`, `Papers.«arxiv-2410.03720».fullVarRelHypergraph`:
  sparse and structural `3`-uniform variable relational hypergraphs, `3`-uniformity, and bipartite
  hypergraph structure.
- `Papers.«arxiv-2410.03720».vrhEdgeWeight`, `Papers.«arxiv-2410.03720».vrhInitVertexFeat`,
  `Papers.«arxiv-2410.03720».varRelHypergraph_injective_of_isSymmetric`: hyperedge weights,
  6-dimensional initial vertex features encoding `lowerVal`, `upperVal`, and finite-bound flags
  (`l ≠ ⊥`, `u ≠ ⊤`), lossless injectivity on symmetric QCQPs, and QP specializations via
  `QPInstance.toQCQP`.

## Source correspondence

- Section 2.4 (`main.tex:160-163`): `isBipartiteHypergraph_fullVarRelHypergraph`,
  `isBipartiteHypergraph_varRelHypergraph`.
- Section 3.1 (`main.tex:194-220`, Definitions 4–8): `VRHVertex`, `varVertexSet`,
  `extVarVertexSet`, `constraintVertexSet`, `objVertexSet`, `voHyperedges`, `vcHyperedges`,
  `varRelHypergraph`, `fullVarRelHypergraph`, `vrhEdgeWeight`, `vrhInitVertexFeat`,
  `isUniform_three_varRelHypergraph`, `varRelHypergraph_injective_of_isSymmetric`.
-/

public section

namespace Papers.arxiv_2410_03720

open Matrix
open scoped Hypergraph

/-- Vertex alphabet of the variable relational hypergraph on `n` variables and `m` constraints. -/
inductive VRHVertex (n m : ℕ) : Type
  | var (i : Fin n)
  | degZero
  | degTwo
  | constraint (k : Fin m)
  | obj
  deriving DecidableEq, Repr

/-- Default `Inhabited` instance on `VRHVertex n m` selecting the objective vertex. -/
instance instInhabitedVRHVertex (n m : ℕ) : Inhabited (VRHVertex n m) := ⟨.obj⟩

/-- Canonical equivalence decomposing `VRHVertex n m` into its five disjoint vertex components. -/
def vrhVertexEquiv (n m : ℕ) : (Fin n ⊕ Unit ⊕ Unit ⊕ Fin m ⊕ Unit) ≃ VRHVertex n m where
  toFun
    | Sum.inl i => .var i
    | Sum.inr (Sum.inl ()) => .degZero
    | Sum.inr (Sum.inr (Sum.inl ())) => .degTwo
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .constraint k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .obj
  invFun
    | .var i => Sum.inl i
    | .degZero => Sum.inr (Sum.inl ())
    | .degTwo => Sum.inr (Sum.inr (Sum.inl ()))
    | .constraint k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .obj => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  left_inv x := by rcases x with i | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | k | ⟨⟨⟩⟩ <;> rfl
  right_inv v := by cases v <;> rfl

/-- Finite enumeration of `VRHVertex n m` (`n + m + 3` vertices). -/
instance instFintypeVRHVertex (n m : ℕ) : Fintype (VRHVertex n m) :=
  Fintype.ofEquiv _ (vrhVertexEquiv n m)

/-- Variable vertex set `Vₓ = {vᵢ | i ∈ Fin n}`. -/
def varVertexSet (n m : ℕ) : Set (VRHVertex n m) := Set.range VRHVertex.var

theorem varVertexSet_def (n m : ℕ) : varVertexSet n m = Set.range VRHVertex.var := by rfl

@[simp, grind =]
theorem mem_varVertexSet_iff {n m : ℕ} {v : VRHVertex n m} :
    v ∈ varVertexSet n m ↔ ∃ i : Fin n, .var i = v := by rfl

/-- Extended variable vertex set `V̄ₓ = Vₓ ∪ {v₀, v²}`. -/
def extVarVertexSet (n m : ℕ) : Set (VRHVertex n m) := varVertexSet n m ∪ {.degZero, .degTwo}

theorem extVarVertexSet_def (n m : ℕ) :
    extVarVertexSet n m = varVertexSet n m ∪ {.degZero, .degTwo} := by rfl

@[simp, grind =]
theorem mem_extVarVertexSet_iff {n m : ℕ} {v : VRHVertex n m} :
    v ∈ extVarVertexSet n m ↔ (∃ i : Fin n, .var i = v) ∨ v = .degZero ∨ v = .degTwo := by
  simp [extVarVertexSet_def]; tauto

/-- Constraint vertex set `V_c = {cₖ | k ∈ Fin m}`. -/
def constraintVertexSet (n m : ℕ) : Set (VRHVertex n m) := Set.range VRHVertex.constraint

theorem constraintVertexSet_def (n m : ℕ) :
    constraintVertexSet n m = Set.range VRHVertex.constraint := by rfl

@[simp, grind =]
theorem mem_constraintVertexSet_iff {n m : ℕ} {v : VRHVertex n m} :
    v ∈ constraintVertexSet n m ↔ ∃ k : Fin m, .constraint k = v := by rfl

/-- Objective singleton vertex set `V_o = {o}`. -/
def objVertexSet (n m : ℕ) : Set (VRHVertex n m) := {.obj}

theorem objVertexSet_def (n m : ℕ) : objVertexSet n m = {.obj} := by rfl

@[simp, grind =]
theorem mem_objVertexSet_iff {n m : ℕ} {v : VRHVertex n m} :
    v ∈ objVertexSet n m ↔ v = .obj := by rfl

/-- Pairwise disjointness of `extVarVertexSet`, `constraintVertexSet`, and `objVertexSet`. -/
theorem disjoint_vrhVertexSets (n m : ℕ) :
    Disjoint (extVarVertexSet n m) (constraintVertexSet n m) ∧
      Disjoint (extVarVertexSet n m) (objVertexSet n m) ∧
      Disjoint (constraintVertexSet n m) (objVertexSet n m) := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · rintro v hv ⟨k, rfl⟩; simp at hv
  · rintro v hv rfl; simp at hv
  · rintro v ⟨k, rfl⟩ hv; simp at hv

/-- The extended variable, constraint, and objective vertex sets partition `VRHVertex n m`. -/
@[simp]
theorem union_vrhVertexSets (n m : ℕ) :
    extVarVertexSet n m ∪ constraintVertexSet n m ∪ objVertexSet n m = Set.univ := by
  ext v; cases v <;> simp

/-- Variable-objective (V-O) relational hyperedges of a QCQP instance `I`. -/
def voHyperedges {n m : ℕ} (I : QCQP n m) : Set (Set (VRHVertex n m)) :=
  {e | ∃ i, I.r0 i ≠ 0 ∧ e = {.var i, .degZero, .obj}} ∪
    {e | ∃ i, I.Q0 i i ≠ 0 ∧ e = {.var i, .degTwo, .obj}} ∪
    {e | ∃ i j, i ≠ j ∧ (I.Q0 i j ≠ 0 ∨ I.Q0 j i ≠ 0) ∧ e = {.var i, .var j, .obj}}

theorem voHyperedges_def {n m : ℕ} (I : QCQP n m) :
    voHyperedges I =
      {e | ∃ i, I.r0 i ≠ 0 ∧ e = {.var i, .degZero, .obj}} ∪
        {e | ∃ i, I.Q0 i i ≠ 0 ∧ e = {.var i, .degTwo, .obj}} ∪
        {e | ∃ i j, i ≠ j ∧ (I.Q0 i j ≠ 0 ∨ I.Q0 j i ≠ 0) ∧ e = {.var i, .var j, .obj}} := by rfl

@[simp, grind =]
theorem mem_voHyperedges_iff {n m : ℕ} {I : QCQP n m} {e : Set (VRHVertex n m)} :
    e ∈ voHyperedges I ↔
      ((∃ i, I.r0 i ≠ 0 ∧ e = {.var i, .degZero, .obj}) ∨
        ∃ i, I.Q0 i i ≠ 0 ∧ e = {.var i, .degTwo, .obj}) ∨
      ∃ i j, i ≠ j ∧ (I.Q0 i j ≠ 0 ∨ I.Q0 j i ≠ 0) ∧ e = {.var i, .var j, .obj} := by rfl

/-- Variable-constraint (V-C) relational hyperedges of a QCQP instance `I`. -/
def vcHyperedges {n m : ℕ} (I : QCQP n m) : Set (Set (VRHVertex n m)) :=
  {e | ∃ k i, I.r k i ≠ 0 ∧ e = {.var i, .degZero, .constraint k}} ∪
    {e | ∃ k i, I.Q k i i ≠ 0 ∧ e = {.var i, .degTwo, .constraint k}} ∪
    {e | ∃ k i j, i ≠ j ∧ (I.Q k i j ≠ 0 ∨ I.Q k j i ≠ 0) ∧ e = {.var i, .var j, .constraint k}}

theorem vcHyperedges_def {n m : ℕ} (I : QCQP n m) :
    vcHyperedges I =
      {e | ∃ k i, I.r k i ≠ 0 ∧ e = {.var i, .degZero, .constraint k}} ∪
        {e | ∃ k i, I.Q k i i ≠ 0 ∧ e = {.var i, .degTwo, .constraint k}} ∪
        {e | ∃ k i j, i ≠ j ∧ (I.Q k i j ≠ 0 ∨ I.Q k j i ≠ 0) ∧
          e = {.var i, .var j, .constraint k}} := by rfl

@[simp, grind =]
theorem mem_vcHyperedges_iff {n m : ℕ} {I : QCQP n m} {e : Set (VRHVertex n m)} :
    e ∈ vcHyperedges I ↔
      ((∃ k i, I.r k i ≠ 0 ∧ e = {.var i, .degZero, .constraint k}) ∨
        ∃ k i, I.Q k i i ≠ 0 ∧ e = {.var i, .degTwo, .constraint k}) ∨
      ∃ k i j, i ≠ j ∧ (I.Q k i j ≠ 0 ∨ I.Q k j i ≠ 0) ∧ e = {.var i, .var j, .constraint k} := by
  rfl

/-- Variable relational hypergraph `H(I)` of a QCQP instance `I`. -/
def varRelHypergraph {n m : ℕ} (I : QCQP n m) : Hypergraph (VRHVertex n m) :=
  ⟨Set.univ, voHyperedges I ∪ vcHyperedges I, fun _ _ ↦ Set.subset_univ _⟩

theorem varRelHypergraph_def {n m : ℕ} (I : QCQP n m) :
    varRelHypergraph I =
      ⟨Set.univ, voHyperedges I ∪ vcHyperedges I, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp, grind =]
theorem varRelHypergraph_vertexSet {n m : ℕ} (I : QCQP n m) :
    V(varRelHypergraph I) = Set.univ := by rfl

@[simp, grind =]
theorem varRelHypergraph_edgeSet {n m : ℕ} (I : QCQP n m) :
    E(varRelHypergraph I) = voHyperedges I ∪ vcHyperedges I := by rfl

/-- Structural template hypergraph containing all V-O and V-C `3`-element hyperedge slots. -/
def fullVarRelHypergraph (n m : ℕ) : Hypergraph (VRHVertex n m) :=
  ⟨Set.univ,
    ({e | ∃ i, e = {.var i, .degZero, .obj}} ∪
      {e | ∃ i, e = {.var i, .degTwo, .obj}} ∪
      {e | ∃ i j, i ≠ j ∧ e = {.var i, .var j, .obj}}) ∪
    ({e | ∃ k i, e = {.var i, .degZero, .constraint k}} ∪
      {e | ∃ k i, e = {.var i, .degTwo, .constraint k}} ∪
      {e | ∃ k i j, i ≠ j ∧ e = {.var i, .var j, .constraint k}}),
    fun _ _ ↦ Set.subset_univ _⟩

theorem fullVarRelHypergraph_def (n m : ℕ) :
    fullVarRelHypergraph n m =
      ⟨Set.univ,
        ({e | ∃ i, e = {.var i, .degZero, .obj}} ∪
          {e | ∃ i, e = {.var i, .degTwo, .obj}} ∪
          {e | ∃ i j, i ≠ j ∧ e = {.var i, .var j, .obj}}) ∪
        ({e | ∃ k i, e = {.var i, .degZero, .constraint k}} ∪
          {e | ∃ k i, e = {.var i, .degTwo, .constraint k}} ∪
          {e | ∃ k i j, i ≠ j ∧ e = {.var i, .var j, .constraint k}}),
        fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp, grind =]
theorem fullVarRelHypergraph_vertexSet (n m : ℕ) :
    V(fullVarRelHypergraph n m) = Set.univ := by rfl

@[simp, grind =]
theorem mem_fullVarRelHypergraph_edgeSet_iff {n m : ℕ} {e : Set (VRHVertex n m)} :
    e ∈ E(fullVarRelHypergraph n m) ↔
      (((∃ i, e = {.var i, .degZero, .obj}) ∨ ∃ i, e = {.var i, .degTwo, .obj}) ∨
        ∃ i j, i ≠ j ∧ e = {.var i, .var j, .obj}) ∨
      ((∃ k i, e = {.var i, .degZero, .constraint k}) ∨
        ∃ k i, e = {.var i, .degTwo, .constraint k}) ∨
      ∃ k i j, i ≠ j ∧ e = {.var i, .var j, .constraint k} := by rfl

/-- Every hyperedge of `varRelHypergraph I` belongs to `E(fullVarRelHypergraph n m)`. -/
theorem varRelHypergraph_edgeSet_subset_full {n m : ℕ} (I : QCQP n m) :
    voHyperedges I ∪ vcHyperedges I ⊆ E(fullVarRelHypergraph n m) := by
  rintro e (hvo | hvc)
  · rw [mem_voHyperedges_iff] at hvo; rw [mem_fullVarRelHypergraph_edgeSet_iff]
    rcases hvo with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, j, hij, _, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, j, hij, rfl⟩)
  · rw [mem_vcHyperedges_iff] at hvc; rw [mem_fullVarRelHypergraph_edgeSet_iff]
    rcases hvc with (⟨k, i, _, rfl⟩ | ⟨k, i, _, rfl⟩) | ⟨k, i, j, hij, _, rfl⟩
    · exact Or.inr (Or.inl (Or.inl ⟨k, i, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨k, i, rfl⟩))
    · exact Or.inr (Or.inr ⟨k, i, j, hij, rfl⟩)

private theorem finite_and_ncard_triple {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ({a, b, c} : Set α).Finite ∧ ({a, b, c} : Set α).ncard = 3 := by
  have hbcFin : ({b, c} : Set α).Finite := (Set.finite_singleton c).insert b
  refine ⟨hbcFin.insert a, ?_⟩
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) hbcFin,
    Set.ncard_insert_of_notMem (by simp [hbc]) (Set.finite_singleton c), Set.ncard_singleton]

/-- `fullVarRelHypergraph n m` is `3`-uniform. -/
theorem isUniform_three_fullVarRelHypergraph (n m : ℕ) :
    (fullVarRelHypergraph n m).IsUniform 3 := by
  intro e he; rw [mem_fullVarRelHypergraph_edgeSet_iff] at he
  rcases he with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) |
      ((⟨k, i, rfl⟩ | ⟨k, i, rfl⟩) | ⟨k, i, j, hij, rfl⟩) <;>
    exact finite_and_ncard_triple (by simp_all) (by simp) (by simp)

/-- Every hyperedge of `fullVarRelHypergraph n m` is nonempty. -/
theorem hasNonemptyEdges_fullVarRelHypergraph (n m : ℕ) :
    (fullVarRelHypergraph n m).HasNonemptyEdges :=
  (isUniform_three_fullVarRelHypergraph n m).hasNonemptyEdges (by omega)

/-- Every QCQP variable relational hypergraph `varRelHypergraph I` is `3`-uniform. -/
theorem isUniform_three_varRelHypergraph {n m : ℕ} (I : QCQP n m) :
    (varRelHypergraph I).IsUniform 3 :=
  fun e he ↦ isUniform_three_fullVarRelHypergraph n m e (varRelHypergraph_edgeSet_subset_full I he)

/-- Every hyperedge of `varRelHypergraph I` is nonempty. -/
theorem hasNonemptyEdges_varRelHypergraph {n m : ℕ} (I : QCQP n m) :
    (varRelHypergraph I).HasNonemptyEdges :=
  (isUniform_three_varRelHypergraph I).hasNonemptyEdges (by omega)

/-- `fullVarRelHypergraph n m` is a bipartite hypergraph between objective/constraint vertices and
extended variable vertices. -/
theorem isBipartiteHypergraph_fullVarRelHypergraph (n m : ℕ) :
    IsBipartiteHypergraph (fullVarRelHypergraph n m)
      (objVertexSet n m ∪ constraintVertexSet n m) (extVarVertexSet n m) := by
  rw [isBipartiteHypergraph_iff]
  obtain ⟨hd_ec, hd_eo, _⟩ := disjoint_vrhVertexSets n m
  refine ⟨Disjoint.union_left hd_eo.symm hd_ec.symm, ?_, fun e he ↦ ?_⟩
  · ext v; cases v <;> simp
  · rw [mem_fullVarRelHypergraph_edgeSet_iff] at he
    rcases he with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, _, rfl⟩) |
        ((⟨k, i, rfl⟩ | ⟨k, i, rfl⟩) | ⟨k, i, j, _, rfl⟩)
    · have heq : ({.var i, .degZero, .obj} : Set (VRHVertex n m)) ∩
          (objVertexSet n m ∪ constraintVertexSet n m) = {.obj} := by ext v; cases v <;> simp
      exact ⟨by rw [heq, Set.ncard_singleton], ⟨.var i, by simp, by simp⟩⟩
    · have heq : ({.var i, .degTwo, .obj} : Set (VRHVertex n m)) ∩
          (objVertexSet n m ∪ constraintVertexSet n m) = {.obj} := by ext v; cases v <;> simp
      exact ⟨by rw [heq, Set.ncard_singleton], ⟨.var i, by simp, by simp⟩⟩
    · have heq : ({.var i, .var j, .obj} : Set (VRHVertex n m)) ∩
          (objVertexSet n m ∪ constraintVertexSet n m) = {.obj} := by ext v; cases v <;> simp
      exact ⟨by rw [heq, Set.ncard_singleton], ⟨.var i, by simp, by simp⟩⟩
    · have heq : ({.var i, .degZero, .constraint k} : Set (VRHVertex n m)) ∩
          (objVertexSet n m ∪ constraintVertexSet n m) = {.constraint k} := by
        ext v; cases v <;> simp [eq_comm]
      exact ⟨by rw [heq, Set.ncard_singleton], ⟨.var i, by simp, by simp⟩⟩
    · have heq : ({.var i, .degTwo, .constraint k} : Set (VRHVertex n m)) ∩
          (objVertexSet n m ∪ constraintVertexSet n m) = {.constraint k} := by
        ext v; cases v <;> simp [eq_comm]
      exact ⟨by rw [heq, Set.ncard_singleton], ⟨.var i, by simp, by simp⟩⟩
    · have heq : ({.var i, .var j, .constraint k} : Set (VRHVertex n m)) ∩
          (objVertexSet n m ∪ constraintVertexSet n m) = {.constraint k} := by
        ext v; cases v <;> simp [eq_comm]
      exact ⟨by rw [heq, Set.ncard_singleton], ⟨.var i, by simp, by simp⟩⟩

/-- Every QCQP variable relational hypergraph `varRelHypergraph I` is a bipartite hypergraph
between objective/constraint vertices and extended variable vertices. -/
theorem isBipartiteHypergraph_varRelHypergraph {n m : ℕ} (I : QCQP n m) :
    IsBipartiteHypergraph (varRelHypergraph I)
      (objVertexSet n m ∪ constraintVertexSet n m) (extVarVertexSet n m) := by
  have hfull := isBipartiteHypergraph_fullVarRelHypergraph n m
  rw [isBipartiteHypergraph_iff] at hfull ⊢
  obtain ⟨hdisj, huniv, hcard⟩ := hfull
  exact ⟨hdisj, by simpa using huniv,
    fun e he ↦ hcard e (varRelHypergraph_edgeSet_subset_full I he)⟩

/-- Hyperedge coefficient weight map assigning `r⁰ᵢ`, `Q⁰ᵢᵢ`, `Q⁰ᵢⱼ + Q⁰ⱼᵢ`, `rᵏᵢ`, `Qᵏᵢᵢ`, and
`Qᵏᵢⱼ + Qᵏⱼᵢ` to the six V-O and V-C relational hyperedge constructors and `0` elsewhere. -/
noncomputable def vrhEdgeWeight {n m : ℕ} (I : QCQP n m) (e : Set (VRHVertex n m)) : ℝ :=
  (∑ i : Fin n, {e' | e' = {.var i, .degZero, .obj}}.indicator (fun _ ↦ I.r0 i) e) +
    (∑ i : Fin n, {e' | e' = {.var i, .degTwo, .obj}}.indicator (fun _ ↦ I.Q0 i i) e) +
    (∑ i : Fin n, ∑ j : Fin n,
      {e' | i ≠ j ∧ e' = {.var i, .var j, .obj}}.indicator (fun _ ↦ I.Q0 i j) e) +
    (∑ k : Fin m, ∑ i : Fin n,
      {e' | e' = {.var i, .degZero, .constraint k}}.indicator (fun _ ↦ I.r k i) e) +
    (∑ k : Fin m, ∑ i : Fin n,
      {e' | e' = {.var i, .degTwo, .constraint k}}.indicator (fun _ ↦ I.Q k i i) e) +
    (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
      {e' | i ≠ j ∧ e' = {.var i, .var j, .constraint k}}.indicator (fun _ ↦ I.Q k i j) e)

theorem vrhEdgeWeight_def {n m : ℕ} (I : QCQP n m) :
    vrhEdgeWeight I = fun e ↦
      (∑ i : Fin n, {e' | e' = {.var i, .degZero, .obj}}.indicator (fun _ ↦ I.r0 i) e) +
        (∑ i : Fin n, {e' | e' = {.var i, .degTwo, .obj}}.indicator (fun _ ↦ I.Q0 i i) e) +
        (∑ i : Fin n, ∑ j : Fin n,
          {e' | i ≠ j ∧ e' = {.var i, .var j, .obj}}.indicator (fun _ ↦ I.Q0 i j) e) +
        (∑ k : Fin m, ∑ i : Fin n,
          {e' | e' = {.var i, .degZero, .constraint k}}.indicator (fun _ ↦ I.r k i) e) +
        (∑ k : Fin m, ∑ i : Fin n,
          {e' | e' = {.var i, .degTwo, .constraint k}}.indicator (fun _ ↦ I.Q k i i) e) +
        (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          {e' | i ≠ j ∧ e' = {.var i, .var j, .constraint k}}.indicator
            (fun _ ↦ I.Q k i j) e) := by rfl

private theorem sum_deg_at {n m : ℕ} {u w : VRHVertex n m} (hu : ∀ l, u ≠ .var l)
    (hw : ∀ l, w ≠ .var l) (f : Fin n → ℝ) (i : Fin n) :
    (∑ i' : Fin n,
      {e' : Set (VRHVertex n m) | e' = {.var i', u, w}}.indicator (fun _ ↦ f i')
        ({.var i, u, w} : Set (VRHVertex n m))) = f i := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hi'
    have hmem : VRHVertex.var i ∈ ({.var i', u, w} : Set (VRHVertex n m)) :=
      heq ▸ Set.mem_insert _ _
    rcases hmem with h | h | h
    · exact (VRHVertex.var.inj h).symm
    · exact absurd h.symm (hu i)
    · exact absurd h.symm (hw i)
  · simp

private theorem sum_bilinear_pair {n m : ℕ} {w : VRHVertex n m} (hw : ∀ l, w ≠ .var l)
    (f : Fin n → Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    (∑ i' : Fin n, ∑ j' : Fin n,
      {e' : Set (VRHVertex n m) | i' ≠ j' ∧ e' = {.var i', .var j', w}}.indicator
        (fun _ ↦ f i' j') ({.var i, .var j, w} : Set (VRHVertex n m))) = f i j + f j i := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred]
  have hiff : ∀ i' j' : Fin n,
      (i' ≠ j' ∧ ({.var i, .var j, w} : Set (VRHVertex n m)) = {.var i', .var j', w}) ↔
        (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := fun i' j' ↦ by
    refine ⟨fun ⟨hne, heq⟩ ↦ ?_, ?_⟩
    · have hi' : VRHVertex.var i' ∈ ({.var i, .var j, w} : Set (VRHVertex n m)) :=
        heq.symm ▸ Set.mem_insert _ _
      have hj' : VRHVertex.var j' ∈ ({.var i, .var j, w} : Set (VRHVertex n m)) :=
        heq.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hi'_c : i' = i ∨ i' = j := by
        rcases hi' with h | h | h
        · exact Or.inl (VRHVertex.var.inj h)
        · exact Or.inr (VRHVertex.var.inj h)
        · exact absurd h.symm (hw i')
      have hj'_c : j' = i ∨ j' = j := by
        rcases hj' with h | h | h
        · exact Or.inl (VRHVertex.var.inj h)
        · exact Or.inr (VRHVertex.var.inj h)
        · exact absurd h.symm (hw j')
      rcases hi'_c with rfl | rfl <;> rcases hj'_c with rfl | rfl <;> tauto
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hij, rfl⟩
      · exact ⟨hij.symm, by ext x; simp; tauto⟩
  have hsplit : ∀ i' j' : Fin n,
      (if i' ≠ j' ∧ ({.var i, .var j, w} : Set (VRHVertex n m)) = {.var i', .var j', w}
        then f i' j' else 0) =
      (if i' = i ∧ j' = j then f i' j' else 0) + (if i' = j ∧ j' = i then f i' j' else 0) := by
    intro i' j'; rw [if_congr (hiff i' j') rfl rfl]
    by_cases h1 : i' = i ∧ j' = j <;> by_cases h2 : i' = j ∧ j' = i
    · exact absurd (h1.1.symm.trans h2.1) hij
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Or.inl h1) hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd h1 hnot,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Or.inr h2) hnot,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun hnot ↦ absurd h2 hnot, zero_add]
    · rw [ite_eq_right_iff.mpr fun h ↦ h.elim (fun ha ↦ absurd ha h1) (fun hb ↦ absurd hb h2),
        ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
  simp [hsplit, Finset.sum_add_distrib, ite_and]

private theorem vrhEdgeWeight_eq_vo_of_no_constraint {n m : ℕ} (I : QCQP n m)
    {e : Set (VRHVertex n m)} (hc : ∀ k, VRHVertex.constraint k ∉ e) :
    vrhEdgeWeight I e =
      (∑ i : Fin n, {e' | e' = {.var i, .degZero, .obj}}.indicator (fun _ ↦ I.r0 i) e) +
        (∑ i : Fin n, {e' | e' = {.var i, .degTwo, .obj}}.indicator (fun _ ↦ I.Q0 i i) e) +
        (∑ i : Fin n, ∑ j : Fin n,
          {e' | i ≠ j ∧ e' = {.var i, .var j, .obj}}.indicator (fun _ ↦ I.Q0 i j) e) := by
  classical
  rw [congrFun (vrhEdgeWeight_def I) e]
  have hs4 : (∑ k : Fin m, ∑ i : Fin n,
      {e' | e' = {.var i, .degZero, .constraint k}}.indicator (fun _ ↦ I.r k i) e) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ (by simp :
        VRHVertex.constraint k ∈ ({.var i, .degZero, .constraint k} : Set (VRHVertex n m)))) (hc k)
  have hs5 : (∑ k : Fin m, ∑ i : Fin n,
      {e' | e' = {.var i, .degTwo, .constraint k}}.indicator (fun _ ↦ I.Q k i i) e) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ (by simp :
        VRHVertex.constraint k ∈ ({.var i, .degTwo, .constraint k} : Set (VRHVertex n m)))) (hc k)
  have hs6 : (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
      {e' | i ≠ j ∧ e' = {.var i, .var j, .constraint k}}.indicator (fun _ ↦ I.Q k i j) e) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd (h.symm ▸ (by simp :
        VRHVertex.constraint k ∈ ({.var i, .var j, .constraint k} : Set (VRHVertex n m)))) (hc k)
  rw [hs4, hs5, hs6]; ring

private theorem vrhEdgeWeight_eq_vc_of_no_obj {n m : ℕ} (I : QCQP n m)
    {e : Set (VRHVertex n m)} (ho : VRHVertex.obj ∉ e) :
    vrhEdgeWeight I e =
      (∑ k : Fin m, ∑ i : Fin n,
        {e' | e' = {.var i, .degZero, .constraint k}}.indicator (fun _ ↦ I.r k i) e) +
        (∑ k : Fin m, ∑ i : Fin n,
          {e' | e' = {.var i, .degTwo, .constraint k}}.indicator (fun _ ↦ I.Q k i i) e) +
        (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          {e' | i ≠ j ∧ e' = {.var i, .var j, .constraint k}}.indicator
            (fun _ ↦ I.Q k i j) e) := by
  classical
  rw [congrFun (vrhEdgeWeight_def I) e]
  have hs1 : (∑ i : Fin n,
      {e' | e' = {.var i, .degZero, .obj}}.indicator (fun _ ↦ I.r0 i) e) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ (by simp :
        VRHVertex.obj ∈ ({.var i, .degZero, .obj} : Set (VRHVertex n m)))) ho
  have hs2 : (∑ i : Fin n,
      {e' | e' = {.var i, .degTwo, .obj}}.indicator (fun _ ↦ I.Q0 i i) e) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ (by simp :
        VRHVertex.obj ∈ ({.var i, .degTwo, .obj} : Set (VRHVertex n m)))) ho
  have hs3 : (∑ i : Fin n, ∑ j : Fin n,
      {e' | i ≠ j ∧ e' = {.var i, .var j, .obj}}.indicator (fun _ ↦ I.Q0 i j) e) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd (h.symm ▸ (by simp :
        VRHVertex.obj ∈ ({.var i, .var j, .obj} : Set (VRHVertex n m)))) ho
  rw [hs1, hs2, hs3]; ring

/-- Weight of `{.var i, .degZero, .obj}` equals `I.r0 i`. -/
@[simp, grind =]
theorem vrhEdgeWeight_vo_degZero {n m : ℕ} (I : QCQP n m) (i : Fin n) :
    vrhEdgeWeight I {.var i, .degZero, .obj} = I.r0 i := by
  classical
  rw [vrhEdgeWeight_eq_vo_of_no_constraint I (by simp)]
  have hs1 := sum_deg_at (m := m) (u := .degZero) (w := .obj) (by simp) (by simp) I.r0 i
  have hs2 : (∑ i' : Fin n, {e' | e' = {.var i', .degTwo, .obj}}.indicator (fun _ ↦ I.Q0 i' i')
      ({.var i, .degZero, .obj} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have hm : VRHVertex.degZero ∈ ({.var i', .degTwo, .obj} : Set (VRHVertex n m)) :=
          h ▸ by simp
        simp at hm
  have hs3 : (∑ i' : Fin n, ∑ j' : Fin n,
      {e' | i' ≠ j' ∧ e' = {.var i', .var j', .obj}}.indicator (fun _ ↦ I.Q0 i' j')
        ({.var i, .degZero, .obj} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ by
        have hm : VRHVertex.degZero ∈ ({.var i', .var j', .obj} : Set (VRHVertex n m)) :=
          h ▸ by simp
        simp at hm
  rw [hs1, hs2, hs3]; ring

/-- Weight of `{.var i, .degTwo, .obj}` equals `I.Q0 i i`. -/
@[simp, grind =]
theorem vrhEdgeWeight_vo_degTwo {n m : ℕ} (I : QCQP n m) (i : Fin n) :
    vrhEdgeWeight I {.var i, .degTwo, .obj} = I.Q0 i i := by
  classical
  rw [vrhEdgeWeight_eq_vo_of_no_constraint I (by simp)]
  have hs1 : (∑ i' : Fin n, {e' | e' = {.var i', .degZero, .obj}}.indicator (fun _ ↦ I.r0 i')
      ({.var i, .degTwo, .obj} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have hm : VRHVertex.degTwo ∈ ({.var i', .degZero, .obj} : Set (VRHVertex n m)) :=
          h ▸ by simp
        simp at hm
  have hs2 :=
    sum_deg_at (m := m) (u := .degTwo) (w := .obj) (by simp) (by simp) (fun l ↦ I.Q0 l l) i
  have hs3 : (∑ i' : Fin n, ∑ j' : Fin n,
      {e' | i' ≠ j' ∧ e' = {.var i', .var j', .obj}}.indicator (fun _ ↦ I.Q0 i' j')
        ({.var i, .degTwo, .obj} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ by
        have hm : VRHVertex.degTwo ∈ ({.var i', .var j', .obj} : Set (VRHVertex n m)) :=
          h ▸ by simp
        simp at hm
  rw [hs1, hs2, hs3]; ring

/-- Weight of `{.var i, .var j, .obj}` (`i ≠ j`) equals `I.Q0 i j + I.Q0 j i`. -/
@[simp, grind =]
theorem vrhEdgeWeight_vo_bilinear {n m : ℕ} (I : QCQP n m) {i j : Fin n} (hij : i ≠ j) :
    vrhEdgeWeight I {.var i, .var j, .obj} = I.Q0 i j + I.Q0 j i := by
  classical
  rw [vrhEdgeWeight_eq_vo_of_no_constraint I (by simp)]
  have hs1 : (∑ i' : Fin n, {e' | e' = {.var i', .degZero, .obj}}.indicator (fun _ ↦ I.r0 i')
      ({.var i, .var j, .obj} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have hm : VRHVertex.degZero ∈ ({.var i, .var j, .obj} : Set (VRHVertex n m)) :=
          h.symm ▸ by simp
        simp at hm
  have hs2 : (∑ i' : Fin n, {e' | e' = {.var i', .degTwo, .obj}}.indicator (fun _ ↦ I.Q0 i' i')
      ({.var i, .var j, .obj} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have hm : VRHVertex.degTwo ∈ ({.var i, .var j, .obj} : Set (VRHVertex n m)) :=
          h.symm ▸ by simp
        simp at hm
  have hs3 := sum_bilinear_pair (m := m) (w := .obj) (by simp) I.Q0 hij
  rw [hs1, hs2, hs3]; ring

/-- Weight of `{.var i, .degZero, .constraint k}` equals `I.r k i`. -/
@[simp, grind =]
theorem vrhEdgeWeight_vc_degZero {n m : ℕ} (I : QCQP n m) (k : Fin m) (i : Fin n) :
    vrhEdgeWeight I {.var i, .degZero, .constraint k} = I.r k i := by
  classical
  rw [vrhEdgeWeight_eq_vc_of_no_obj I (by simp)]
  have hs4 : (∑ k' : Fin m, ∑ i' : Fin n,
      {e' | e' = {.var i', .degZero, .constraint k'}}.indicator (fun _ ↦ I.r k' i')
        ({.var i, .degZero, .constraint k} : Set (VRHVertex n m))) = I.r k i := by
    rw [Finset.sum_eq_single k]
    · exact sum_deg_at (u := .degZero) (w := .constraint k) (by simp) (by simp) (I.r k) i
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun i' _ ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred]
        exact ite_eq_right_iff.mpr fun heq ↦ by
          have hm : VRHVertex.constraint k' ∈
              ({.var i, .degZero, .constraint k} : Set (VRHVertex n m)) := heq.symm ▸ by simp
          simp [hk'] at hm
    · simp
  have hs5 : (∑ k' : Fin m, ∑ i' : Fin n,
      {e' | e' = {.var i', .degTwo, .constraint k'}}.indicator (fun _ ↦ I.Q k' i' i')
        ({.var i, .degZero, .constraint k} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun heq ↦ by
        have hm : VRHVertex.degZero ∈
            ({.var i', .degTwo, .constraint k'} : Set (VRHVertex n m)) := heq ▸ by simp
        simp at hm
  have hs6 : (∑ k' : Fin m, ∑ i' : Fin n, ∑ j' : Fin n,
      {e' | i' ≠ j' ∧ e' = {.var i', .var j', .constraint k'}}.indicator (fun _ ↦ I.Q k' i' j')
        ({.var i, .degZero, .constraint k} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ by
        have hm : VRHVertex.degZero ∈
            ({.var i', .var j', .constraint k'} : Set (VRHVertex n m)) := heq ▸ by simp
        simp at hm
  rw [hs4, hs5, hs6]; ring

/-- Weight of `{.var i, .degTwo, .constraint k}` equals `I.Q k i i`. -/
@[simp, grind =]
theorem vrhEdgeWeight_vc_degTwo {n m : ℕ} (I : QCQP n m) (k : Fin m) (i : Fin n) :
    vrhEdgeWeight I {.var i, .degTwo, .constraint k} = I.Q k i i := by
  classical
  rw [vrhEdgeWeight_eq_vc_of_no_obj I (by simp)]
  have hs4 : (∑ k' : Fin m, ∑ i' : Fin n,
      {e' | e' = {.var i', .degZero, .constraint k'}}.indicator (fun _ ↦ I.r k' i')
        ({.var i, .degTwo, .constraint k} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun heq ↦ by
        have hm : VRHVertex.degTwo ∈
            ({.var i', .degZero, .constraint k'} : Set (VRHVertex n m)) := heq ▸ by simp
        simp at hm
  have hs5 : (∑ k' : Fin m, ∑ i' : Fin n,
      {e' | e' = {.var i', .degTwo, .constraint k'}}.indicator (fun _ ↦ I.Q k' i' i')
        ({.var i, .degTwo, .constraint k} : Set (VRHVertex n m))) = I.Q k i i := by
    rw [Finset.sum_eq_single k]
    · exact sum_deg_at (u := .degTwo) (w := .constraint k) (by simp) (by simp) (fun l ↦ I.Q k l l) i
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun i' _ ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred]
        exact ite_eq_right_iff.mpr fun heq ↦ by
          have hm : VRHVertex.constraint k' ∈
              ({.var i, .degTwo, .constraint k} : Set (VRHVertex n m)) := heq.symm ▸ by simp
          simp [hk'] at hm
    · simp
  have hs6 : (∑ k' : Fin m, ∑ i' : Fin n, ∑ j' : Fin n,
      {e' | i' ≠ j' ∧ e' = {.var i', .var j', .constraint k'}}.indicator (fun _ ↦ I.Q k' i' j')
        ({.var i, .degTwo, .constraint k} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ by
        have hm : VRHVertex.degTwo ∈
            ({.var i', .var j', .constraint k'} : Set (VRHVertex n m)) := heq ▸ by simp
        simp at hm
  rw [hs4, hs5, hs6]; ring

/-- Weight of `{.var i, .var j, .constraint k}` (`i ≠ j`) equals `I.Q k i j + I.Q k j i`. -/
@[simp, grind =]
theorem vrhEdgeWeight_vc_bilinear {n m : ℕ} (I : QCQP n m) (k : Fin m) {i j : Fin n}
    (hij : i ≠ j) : vrhEdgeWeight I {.var i, .var j, .constraint k} = I.Q k i j + I.Q k j i := by
  classical
  rw [vrhEdgeWeight_eq_vc_of_no_obj I (by simp)]
  have hs4 : (∑ k' : Fin m, ∑ i' : Fin n,
      {e' | e' = {.var i', .degZero, .constraint k'}}.indicator (fun _ ↦ I.r k' i')
        ({.var i, .var j, .constraint k} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun heq ↦ by
        have hm : VRHVertex.degZero ∈
            ({.var i, .var j, .constraint k} : Set (VRHVertex n m)) := heq.symm ▸ by simp
        simp at hm
  have hs5 : (∑ k' : Fin m, ∑ i' : Fin n,
      {e' | e' = {.var i', .degTwo, .constraint k'}}.indicator (fun _ ↦ I.Q k' i' i')
        ({.var i, .var j, .constraint k} : Set (VRHVertex n m))) = 0 :=
    Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred]
      exact ite_eq_right_iff.mpr fun heq ↦ by
        have hm : VRHVertex.degTwo ∈
            ({.var i, .var j, .constraint k} : Set (VRHVertex n m)) := heq.symm ▸ by simp
        simp at hm
  have hs6 : (∑ k' : Fin m, ∑ i' : Fin n, ∑ j' : Fin n,
      {e' | i' ≠ j' ∧ e' = {.var i', .var j', .constraint k'}}.indicator (fun _ ↦ I.Q k' i' j')
        ({.var i, .var j, .constraint k} : Set (VRHVertex n m))) = I.Q k i j + I.Q k j i := by
    rw [Finset.sum_eq_single k]
    · exact sum_bilinear_pair (w := .constraint k) (by simp) (I.Q k) hij
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred]
        exact ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ by
          have hm : VRHVertex.constraint k' ∈
              ({.var i, .var j, .constraint k} : Set (VRHVertex n m)) := heq.symm ▸ by simp
          simp [hk'] at hm
    · simp
  rw [hs4, hs5, hs6]; ring

/-- Outside `E(varRelHypergraph I)`, `vrhEdgeWeight I` vanishes identically. -/
theorem vrhEdgeWeight_eq_zero_of_notMem {n m : ℕ} {I : QCQP n m} {e : Set (VRHVertex n m)}
    (he : e ∉ E(varRelHypergraph I)) : vrhEdgeWeight I e = 0 := by
  classical
  rw [congrFun (vrhEdgeWeight_def I) e]
  simp only [Set.indicator_apply, Set.mem_ofPred]
  have hs1 : ∀ i, (if e = {.var i, .degZero, .obj} then I.r0 i else 0) = 0 := fun i ↦
    ite_eq_right_iff.mpr fun h ↦ by_contra fun hnz ↦ he (Or.inl (Or.inl (Or.inl ⟨i, hnz, h⟩)))
  have hs2 : ∀ i, (if e = {.var i, .degTwo, .obj} then I.Q0 i i else 0) = 0 := fun i ↦
    ite_eq_right_iff.mpr fun h ↦ by_contra fun hnz ↦ he (Or.inl (Or.inl (Or.inr ⟨i, hnz, h⟩)))
  have hs3 : ∀ i j, (if i ≠ j ∧ e = {.var i, .var j, .obj} then I.Q0 i j else 0) = 0 :=
    fun i j ↦ ite_eq_right_iff.mpr fun ⟨hij, h⟩ ↦
      by_contra fun hnz ↦ he (Or.inl (Or.inr ⟨i, j, hij, Or.inl hnz, h⟩))
  have hs4 : ∀ k i, (if e = {.var i, .degZero, .constraint k} then I.r k i else 0) = 0 :=
    fun k i ↦ ite_eq_right_iff.mpr fun h ↦
      by_contra fun hnz ↦ he (Or.inr (Or.inl (Or.inl ⟨k, i, hnz, h⟩)))
  have hs5 : ∀ k i, (if e = {.var i, .degTwo, .constraint k} then I.Q k i i else 0) = 0 :=
    fun k i ↦ ite_eq_right_iff.mpr fun h ↦
      by_contra fun hnz ↦ he (Or.inr (Or.inl (Or.inr ⟨k, i, hnz, h⟩)))
  have hs6 : ∀ k i j, (if i ≠ j ∧ e = {.var i, .var j, .constraint k} then I.Q k i j else 0) = 0 :=
    fun k i j ↦ ite_eq_right_iff.mpr fun ⟨hij, h⟩ ↦
      by_contra fun hnz ↦ he (Or.inr (Or.inr ⟨k, i, j, hij, Or.inl hnz, h⟩))
  simp [hs1, hs2, hs3, hs4, hs5, hs6]

/-- Initial vertex feature map `VRHVertex n m → Fin 6 → ℝ` encoding vertex role, variable bounds
`(lowerVal, upperVal)`, integrality on `.var i`, finite-bound flags `(l ≠ ⊥, u ≠ ⊤)`,
constraint right-hand side `bₖ` on `.constraint k`, and optimization sense on `.obj`. -/
def vrhInitVertexFeat {n m : ℕ} (I : QCQP n m) (v : VRHVertex n m) : Fin 6 → ℝ :=
  match v with
  | .var i =>
    ![0, I.lowerVal i, I.upperVal i, if i ∈ I.intVars then 1 else 0,
      WithBot.recBotCoe 0 (fun _ ↦ 1) (I.l i), WithTop.recTopCoe 0 (fun _ ↦ 1) (I.u i)]
  | .degZero => ![1, 0, 0, 0, 0, 0]
  | .degTwo => ![2, 0, 0, 0, 0, 0]
  | .constraint k => ![3, I.b k, 0, 0, 0, 0]
  | .obj => ![4, match I.sense with | .min => 0 | .max => 1, 0, 0, 0, 0]

theorem vrhInitVertexFeat_def {n m : ℕ} (I : QCQP n m) :
    vrhInitVertexFeat I = fun v ↦ match v with
      | .var i =>
        ![0, I.lowerVal i, I.upperVal i, if i ∈ I.intVars then 1 else 0,
          WithBot.recBotCoe 0 (fun _ ↦ 1) (I.l i), WithTop.recTopCoe 0 (fun _ ↦ 1) (I.u i)]
      | .degZero => ![1, 0, 0, 0, 0, 0]
      | .degTwo => ![2, 0, 0, 0, 0, 0]
      | .constraint k => ![3, I.b k, 0, 0, 0, 0]
      | .obj => ![4, match I.sense with | .min => 0 | .max => 1, 0, 0, 0, 0] := by rfl

@[simp, grind =]
theorem vrhInitVertexFeat_var {n m : ℕ} (I : QCQP n m) (i : Fin n) :
    vrhInitVertexFeat I (.var i) =
      ![0, I.lowerVal i, I.upperVal i, if i ∈ I.intVars then 1 else 0,
        WithBot.recBotCoe 0 (fun _ ↦ 1) (I.l i), WithTop.recTopCoe 0 (fun _ ↦ 1) (I.u i)] := by
  rfl

@[simp, grind =]
theorem vrhInitVertexFeat_degZero {n m : ℕ} (I : QCQP n m) :
    vrhInitVertexFeat I .degZero = ![1, 0, 0, 0, 0, 0] := by rfl

@[simp, grind =]
theorem vrhInitVertexFeat_degTwo {n m : ℕ} (I : QCQP n m) :
    vrhInitVertexFeat I .degTwo = ![2, 0, 0, 0, 0, 0] := by rfl

@[simp, grind =]
theorem vrhInitVertexFeat_constraint {n m : ℕ} (I : QCQP n m) (k : Fin m) :
    vrhInitVertexFeat I (.constraint k) = ![3, I.b k, 0, 0, 0, 0] := by rfl

@[simp, grind =]
theorem vrhInitVertexFeat_obj {n m : ℕ} (I : QCQP n m) :
    vrhInitVertexFeat I .obj = ![4, match I.sense with | .min => 0 | .max => 1, 0, 0, 0, 0] := by
  rfl

/-- Lossless representation theorem: symmetric QCQP instances are uniquely determined by their
variable relational hypergraph `varRelHypergraph`, initial vertex features `vrhInitVertexFeat`,
and hyperedge weights `vrhEdgeWeight` on `E(varRelHypergraph I₁)`. -/
theorem varRelHypergraph_injective_of_isSymmetric {n m : ℕ} {I₁ I₂ : QCQP n m}
    (h₁ : I₁.IsSymmetric) (h₂ : I₂.IsSymmetric)
    (hH : varRelHypergraph I₁ = varRelHypergraph I₂)
    (hV : vrhInitVertexFeat I₁ = vrhInitVertexFeat I₂)
    (hE : ∀ e ∈ E(varRelHypergraph I₁), vrhEdgeWeight I₁ e = vrhEdgeWeight I₂ e) : I₁ = I₂ := by
  rw [QCQP.isSymmetric_iff] at h₁ h₂
  have hEdgeEq : E(varRelHypergraph I₁) = E(varRelHypergraph I₂) := congrArg Hypergraph.edgeSet hH
  have hW : ∀ e : Set (VRHVertex n m), vrhEdgeWeight I₁ e = vrhEdgeWeight I₂ e := fun e ↦ by
    by_cases he : e ∈ E(varRelHypergraph I₁)
    · exact hE e he
    · rw [vrhEdgeWeight_eq_zero_of_notMem he, vrhEdgeWeight_eq_zero_of_notMem (hEdgeEq ▸ he)]
  ext
  · have hobj := congrFun (congrFun hV .obj) 1
    simp only [vrhInitVertexFeat_obj, cons_val_one] at hobj
    cases hs₁ : I₁.sense <;> cases hs₂ : I₂.sense <;> simp_all
  · rename_i i j
    by_cases hij : i = j
    · subst hij; simpa using hW {.var i, .degTwo, .obj}
    · have hw := hW {.var i, .var j, .obj}
      simp only [vrhEdgeWeight_vo_bilinear _ hij] at hw
      linarith [h₁.1.apply j i, h₂.1.apply j i]
  · rename_i i; simpa using hW {.var i, .degZero, .obj}
  · rename_i k i j
    by_cases hij : i = j
    · subst hij; simpa using hW {.var i, .degTwo, .constraint k}
    · have hw := hW {.var i, .var j, .constraint k}
      simp only [vrhEdgeWeight_vc_bilinear _ k hij] at hw
      linarith [(h₁.2 k).apply j i, (h₂.2 k).apply j i]
  · rename_i k i; simpa using hW {.var i, .degZero, .constraint k}
  · rename_i k; simpa using congrFun (congrFun hV (.constraint k)) 1
  · rename_i i
    have hv1 := congrFun (congrFun hV (.var i)) 1
    have hv4 := congrFun (congrFun hV (.var i)) 4
    simp only [vrhInitVertexFeat_var] at hv1 hv4
    change I₁.lowerVal i = I₂.lowerVal i at hv1
    let flagL : WithBot ℝ → ℝ := WithBot.recBotCoe 0 (fun _ ↦ 1)
    change flagL (I₁.l i) = flagL (I₂.l i) at hv4
    induction hl1 : I₁.l i using WithBot.recBotCoe with
    | bot =>
      induction hl2 : I₂.l i using WithBot.recBotCoe with
      | bot => rfl
      | coe a2 => rw [hl1, hl2] at hv4; simp only [flagL, WithBot.recBotCoe_bot,
          WithBot.recBotCoe_coe] at hv4; norm_num at hv4
    | coe a1 =>
      induction hl2 : I₂.l i using WithBot.recBotCoe with
      | bot => rw [hl1, hl2] at hv4; simp only [flagL, WithBot.recBotCoe_coe,
          WithBot.recBotCoe_bot] at hv4; norm_num at hv4
      | coe a2 =>
        rw [QCQP.lowerVal_coe hl1, QCQP.lowerVal_coe hl2] at hv1
        exact congrArg _ hv1
  · rename_i i
    have hv2 := congrFun (congrFun hV (.var i)) 2
    have hv5 := congrFun (congrFun hV (.var i)) 5
    simp only [vrhInitVertexFeat_var] at hv2 hv5
    change I₁.upperVal i = I₂.upperVal i at hv2
    let flagU : WithTop ℝ → ℝ := WithTop.recTopCoe 0 (fun _ ↦ 1)
    change flagU (I₁.u i) = flagU (I₂.u i) at hv5
    induction hu1 : I₁.u i using WithTop.recTopCoe with
    | top =>
      induction hu2 : I₂.u i using WithTop.recTopCoe with
      | top => rfl
      | coe b2 => rw [hu1, hu2] at hv5; simp only [flagU, WithTop.recTopCoe_top,
          WithTop.recTopCoe_coe] at hv5; norm_num at hv5
    | coe b1 =>
      induction hu2 : I₂.u i using WithTop.recTopCoe with
      | top => rw [hu1, hu2] at hv5; simp only [flagU, WithTop.recTopCoe_coe,
          WithTop.recTopCoe_top] at hv5; norm_num at hv5
      | coe b2 =>
        rw [QCQP.upperVal_coe hu1, QCQP.upperVal_coe hu2] at hv2
        exact congrArg _ hv2
  · rename_i i
    have hv := congrFun (congrFun hV (.var i)) 3
    simp only [vrhInitVertexFeat_var] at hv
    change (if i ∈ I₁.intVars then (1 : ℝ) else 0) = if i ∈ I₂.intVars then 1 else 0 at hv
    by_cases h1 : i ∈ I₁.intVars <;> by_cases h2 : i ∈ I₂.intVars <;> simp_all

end Papers.arxiv_2410_03720
