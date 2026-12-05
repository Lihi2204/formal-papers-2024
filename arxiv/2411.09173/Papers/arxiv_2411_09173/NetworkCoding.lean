module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Gilles Zémor, "Correction
   of circuit faults in a stacked quantum memory using rank-metric codes", arXiv:2411.09173
   (v1), https://arxiv.org/abs/2411.09173v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Network Coding Faults and Rank-Metric Decoding

This module formalizes Sections 2, 3, and 4 (network-fault decoding) of Nicolas Delfosse and
Gilles Zémor, *"Correction of circuit faults in a stacked quantum memory using rank-metric codes"*
(`arXiv:2411.09173v1`):

1. **Linear network coding model (`sec:toy_model`)**:
   A directed acyclic graph `G : Digraph V` on a finite vertex type `V` with `n` source vertices
   (`inEquiv : Fin n ≃ {v // G.IsSource v}`), `n` disjoint sink vertices
   (`outEquiv : Fin n ≃ {v // G.IsSink v}`), $\mathbb{F}_2$-linear edge forms `edgeForm` (with
   input feeds `inEdgeForm` at source vertices), and output linear forms `outForm` at sink
   vertices. Topological orderings from `Digraph.isAcyclic_iff_exists_equiv_fin` decompose the
   transfer operator $A : \mathbb{F}_2^{n \times n}$ as $B_{\mathrm{out}} \circ T_{s-1} \circ \dots
   \circ T_0 \circ B_{\mathrm{in}}$ on the wire state space `Fin n ⊕ Edge G ⊕ Fin n → ZMod 2`.
2. **Network fault rank bound (`sec:network_faults`)**:
   When a subset $E_f \subseteq \mathrm{Edge}\,G$ of at most $t$ edges experiences faults with
   activation indicators $\delta \in \mathbb{F}_2^{E_f \times m}$ across $m$ input columns $X$,
   the output discrepancy decomposes as $Y - Z = \sum_{e \in E_f} \overleftarrow{\varepsilon}_e
   \delta_e^T$ and satisfies $\mathrm{rank}(Y - Z) \leq t$ (`network_faults_rank_le`).
3. **Image code and unique rank-metric decoding (`sec:gabidulin_codes`)**:
   Left multiplication by an invertible transfer matrix $A$ preserves matrix rank
   (`imageCode_rank_eq`) and minimum rank distance (`imageCode_minRankDist`), guaranteeing unique
   nearest-rank decoding whenever $2t < d$ (`unique_rank_decoding_of_two_mul_lt`), illustrated by
   a concrete $2 \times 2$ invertible network witness (`exists_nontrivial_network_fault_witness`).

## Main declarations

- `Papers.arxiv_2411_09173.Edge`, `Papers.arxiv_2411_09173.InEdge`,
  `Papers.arxiv_2411_09173.LinearNetworkCode`, `Papers.arxiv_2411_09173.IsTopologicalOrder`
- `Papers.arxiv_2411_09173.LinearNetworkCode.transferMatrix`,
  `Papers.arxiv_2411_09173.LinearNetworkCode.transferMatrix_eq_of_isTopologicalOrder`,
  `Papers.arxiv_2411_09173.LinearNetworkCode.faultyOutputMatrix`,
  `Papers.arxiv_2411_09173.network_faults_rank_le`
- `Papers.arxiv_2411_09173.imageCode`, `Papers.arxiv_2411_09173.imageCode_rank_eq`,
  `Papers.arxiv_2411_09173.imageCode_minRankDist`,
  `Papers.arxiv_2411_09173.unique_rank_decoding_of_two_mul_lt`,
  `Papers.arxiv_2411_09173.exists_nontrivial_network_fault_witness`

## Source correspondence

- `main.tex` (`arXiv:2411.09173v1`):
  - `\label{sec:toy_model}`: `Edge`, `InEdge`, `Wire`, `WireState`, `LinearNetworkCode`,
    `IsTopologicalOrder`, `exists_isTopologicalOrder`, `LinearNetworkCode.vertexOp`,
    `LinearNetworkCode.rangeStateOp`, `LinearNetworkCode.forwardOp`,
    `LinearNetworkCode.backwardOp`, `LinearNetworkCode.transferLin`,
    `LinearNetworkCode.transferMatrix`,
    `LinearNetworkCode.transferMatrix_eq_of_isTopologicalOrder`
  - `\label{sec:network_faults}`, `\label{lemma:w_network_faults_induce_rank_w_change}`:
    `LinearNetworkCode.faultyWireStatePrefix`, `LinearNetworkCode.faultyOutputMatrix`,
    `LinearNetworkCode.errorPropagationVec`, `LinearNetworkCode.faultyOutput_sub_eq_sum`,
    `network_faults_rank_le`
  - `\label{sec:gabidulin_codes}` (image code decoding): `imageCode`, `imageCode_rank_eq`,
    `imageCode_minRankDist`, `unique_rank_decoding_of_two_mul_lt`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2411_09173

section NetworkModel

/-- A directed edge of a digraph `G` on `V`, carrying source `src`, target `dst`, and adjacency
witness `adj`. -/
@[ext]
structure Edge {V : Type*} (G : Digraph V) where
  /-- Source vertex of the directed edge. -/
  src : V
  /-- Target vertex of the directed edge. -/
  dst : V
  /-- Directed adjacency proof `G.Adj src dst`. -/
  adj : G.Adj src dst

/-- An incoming edge entering vertex `v` in a digraph `G`. -/
abbrev InEdge {V : Type*} (G : Digraph V) (v : V) :=
  {e : Edge G // e.dst = v}

/-- Wire index type for an `n`-input, `n`-output network on `G`: `n` input feeds, all directed
edges of `G`, and `n` output ports. -/
abbrev Wire {V : Type*} (G : Digraph V) (n : ℕ) :=
  Fin n ⊕ Edge G ⊕ Fin n

/-- Binary wire-state vector space `Fin n ⊕ Edge G ⊕ Fin n → ZMod 2`. -/
abbrev WireState {V : Type*} (G : Digraph V) (n : ℕ) :=
  Wire G n → ZMod 2

/-- A bijection `σ : V ≃ Fin (Fintype.card V)` is a topological ordering of `G` if every directed
edge `G.Adj u v` satisfies `σ u < σ v`. -/
def IsTopologicalOrder {V : Type*} [Fintype V] (G : Digraph V)
    (σ : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → σ u < σ v

/-- Unfolding characterization of `IsTopologicalOrder`. -/
@[simp, grind =]
lemma isTopologicalOrder_iff {V : Type*} [Fintype V] {G : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} :
    IsTopologicalOrder G σ ↔ ∀ ⦃u v : V⦄, G.Adj u v → σ u < σ v :=
  Iff.rfl

/-- Every acyclic digraph on a finite vertex type admits a topological ordering. -/
theorem exists_isTopologicalOrder {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic) :
    ∃ σ : V ≃ Fin (Fintype.card V), IsTopologicalOrder G σ :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mp hG

/-- A linear network code on a finite directed acyclic graph `G` with `n` input vertices (sources)
and `n` disjoint output vertices (sinks), equipped with $\mathbb{F}_2$-linear forms on input
feeds, internal vertices, and output ports. -/
structure LinearNetworkCode (V : Type*) [Fintype V] (n : ℕ) where
  /-- Underlying directed graph of the network. -/
  G : Digraph V
  /-- Acyclicity of the underlying digraph. -/
  acyclic : G.IsAcyclic
  /-- Bijection indexing the `n` source (input) vertices. -/
  inEquiv : Fin n ≃ {v : V // G.IsSource v}
  /-- Bijection indexing the `n` sink (output) vertices. -/
  outEquiv : Fin n ≃ {v : V // G.IsSink v}
  /-- Disjointness of input and output vertex sets. -/
  disjoint_in_out : ∀ i j, (inEquiv i).1 ≠ (outEquiv j).1
  /-- $\mathbb{F}_2$-linear form computing the bit transmitted on edge `e` from the incoming bits
  at `e.src`. -/
  edgeForm : ∀ e : Edge G, (InEdge G e.src → ZMod 2) →ₗ[ZMod 2] ZMod 2
  /-- $\mathbb{F}_2$-linear form computing the bit transmitted on an outgoing edge `e` from a
  source vertex `e.src` given its single input-feed bit. -/
  inEdgeForm : Edge G → (Unit → ZMod 2) →ₗ[ZMod 2] ZMod 2
  /-- $\mathbb{F}_2$-linear form computing the output bit emitted at vertex `v` from its incoming
  edge bits. -/
  outForm : ∀ v : V, (InEdge G v → ZMod 2) →ₗ[ZMod 2] ZMod 2

namespace LinearNetworkCode

variable {V : Type*} [Fintype V] {n : ℕ} (N : LinearNetworkCode V n)

/-- Embedding an input vector `x : Fin n → ZMod 2` into the input-feed wires of `WireState`. -/
def inputEmbed : (Fin n → ZMod 2) →ₗ[ZMod 2] WireState N.G n where
  toFun x := Sum.elim x (fun _ ↦ 0)
  map_add' x y := by ext w; rcases w with i | e | j <;> rfl
  map_smul' c x := by ext w; rcases w with i | e | j <;> rfl

/-- Projecting the output-port wires of `WireState` to an output vector `Fin n → ZMod 2`. -/
def outputProj : WireState N.G n →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun w j := w (Sum.inr (Sum.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma inEquiv_val_injective : Function.Injective (fun i : Fin n ↦ (N.inEquiv i).1) :=
  fun _ _ h ↦ N.inEquiv.injective (Subtype.ext h)

/-- Single-vertex processing $\mathbb{F}_2$-linear operator $T_v : \mathrm{WireState} \to
\mathrm{WireState}$: if `v` is an input vertex `(inEquiv i).1`, it evaluates `inEdgeForm e` on
its input feed and writes to every outgoing edge `e` (`e.src = v`); if `v` is an output vertex
`(outEquiv j).1`, it evaluates `outForm v` on its incoming edges and writes to output port `j`;
otherwise it evaluates `edgeForm e` on its incoming edges and writes to every outgoing edge `e`
(`e.src = v`). -/
noncomputable def vertexOp (v : V) : WireState N.G n →ₗ[ZMod 2] WireState N.G n := by
  classical
  exact
    { toFun := fun w wire ↦ match wire with
        | Sum.inl i => w (Sum.inl i)
        | Sum.inr (Sum.inl e) =>
          if e.src = v then
            if hv : ∃ i : Fin n, (N.inEquiv i).1 = v then
              N.inEdgeForm e (fun _ : Unit ↦ w (Sum.inl (Classical.choose hv)))
            else
              N.edgeForm e (fun ie : InEdge N.G e.src ↦ w (Sum.inr (Sum.inl ie.1)))
          else
            w (Sum.inr (Sum.inl e))
        | Sum.inr (Sum.inr j) =>
          if (N.outEquiv j).1 = v then
            N.outForm v (fun ie : InEdge N.G v ↦ w (Sum.inr (Sum.inl ie.1)))
          else
            w (Sum.inr (Sum.inr j))
      map_add' := fun w₁ w₂ ↦ by
        ext wire
        simp only [Pi.add_apply]
        rcases wire with i | e | j
        · rfl
        · dsimp only
          split_ifs with he hv
          · exact map_add (N.inEdgeForm e) _ _
          · exact map_add (N.edgeForm e) _ _
          · rfl
        · dsimp only
          split_ifs with hj
          · exact map_add (N.outForm v) _ _
          · rfl
      map_smul' := fun c w ↦ by
        ext wire
        simp only [Pi.smul_apply, RingHom.id_apply]
        rcases wire with i | e | j
        · rfl
        · dsimp only
          split_ifs with he hv
          · exact map_smul (N.inEdgeForm e) c _
          · exact map_smul (N.edgeForm e) c _
          · rfl
        · dsimp only
          split_ifs with hj
          · exact map_smul (N.outForm v) c _
          · rfl }

private lemma vertexOp_inl (v : V) (w : WireState N.G n) (i : Fin n) :
    N.vertexOp v w (Sum.inl i) = w (Sum.inl i) := rfl

private lemma vertexOp_edge_eq_of_src_eq (v : V) (w : WireState N.G n) (e : Edge N.G)
    (he : e.src = v) :
    N.vertexOp v w (Sum.inr (Sum.inl e)) =
      by
        classical
        exact if hv : ∃ i : Fin n, (N.inEquiv i).1 = v then
          N.inEdgeForm e (fun _ : Unit ↦ w (Sum.inl (Classical.choose hv)))
        else
          N.edgeForm e (fun ie : InEdge N.G e.src ↦ w (Sum.inr (Sum.inl ie.1))) := by
  classical
  change (if e.src = v then _ else _) = _
  simp [he]

private lemma vertexOp_edge_of_src_ne (v : V) (w : WireState N.G n) (e : Edge N.G)
    (he : e.src ≠ v) :
    N.vertexOp v w (Sum.inr (Sum.inl e)) = w (Sum.inr (Sum.inl e)) := by
  classical
  change (if e.src = v then _ else _) = _
  simp [he]

private lemma vertexOp_out_of_eq (v : V) (w : WireState N.G n) (j : Fin n)
    (hj : (N.outEquiv j).1 = v) :
    N.vertexOp v w (Sum.inr (Sum.inr j)) =
      N.outForm v (fun ie : InEdge N.G v ↦ w (Sum.inr (Sum.inl ie.1))) := by
  classical
  change (if (N.outEquiv j).1 = v then _ else _) = _
  simp [hj]

private lemma vertexOp_out_of_ne (v : V) (w : WireState N.G n) (j : Fin n)
    (hj : (N.outEquiv j).1 ≠ v) :
    N.vertexOp v w (Sum.inr (Sum.inr j)) = w (Sum.inr (Sum.inr j)) := by
  classical
  change (if (N.outEquiv j).1 = v then _ else _) = _
  simp [hj]

/-- Composite wire-state linear operator executing steps `a, a + 1, ..., b - 1` along a vertex
ordering `σ : V ≃ Fin (Fintype.card V)`. -/
noncomputable def rangeStateOp (σ : V ≃ Fin (Fintype.card V)) :
    ℕ → ℕ → WireState N.G n →ₗ[ZMod 2] WireState N.G n
  | _, 0 => LinearMap.id
  | a, b + 1 =>
    if h : a ≤ b ∧ b < Fintype.card V then
      (N.vertexOp (σ.symm ⟨b, h.2⟩)).comp (rangeStateOp σ a b)
    else
      LinearMap.id

@[simp]
lemma rangeStateOp_self (σ : V ≃ Fin (Fintype.card V)) (a : ℕ) :
    N.rangeStateOp σ a a = LinearMap.id := by
  cases a with
  | zero => rfl
  | succ k =>
    rw [rangeStateOp, dite_eq_right]
    omega

lemma rangeStateOp_succ_right (σ : V ≃ Fin (Fintype.card V)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < Fintype.card V) :
    N.rangeStateOp σ a (b + 1) =
      (N.vertexOp (σ.symm ⟨b, hb⟩)).comp (N.rangeStateOp σ a b) := by
  rw [rangeStateOp, dite_eq_left ⟨hab, hb⟩]

lemma rangeStateOp_trans (σ : V ≃ Fin (Fintype.card V)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ Fintype.card V) :
    (N.rangeStateOp σ b c).comp (N.rangeStateOp σ a b) = N.rangeStateOp σ a c := by
  induction c with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    simp
  | succ c ih =>
    rcases eq_or_lt_of_le hbc with rfl | hlt
    · rw [rangeStateOp_self, LinearMap.id_comp]
    · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
      have hc' : c < Fintype.card V := Nat.lt_of_succ_le hc
      rw [N.rangeStateOp_succ_right σ hbc' hc', N.rangeStateOp_succ_right σ (hab.trans hbc') hc',
        LinearMap.comp_assoc, ih hbc' hc'.le]

/-- Forward partial network operator $\overrightarrow{A}_k : \mathbb{F}_2^n \to
\mathrm{WireState}$ after processing the first `k` vertices in ordering `σ`. -/
noncomputable def forwardOp (σ : V ≃ Fin (Fintype.card V)) (k : ℕ) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] WireState N.G n :=
  (N.rangeStateOp σ 0 k).comp N.inputEmbed

/-- Backward partial network operator $\overleftarrow{A}_k : \mathrm{WireState} \to
\mathbb{F}_2^n$ propagating wire perturbations from step `k` to the output ports. -/
noncomputable def backwardOp (σ : V ≃ Fin (Fintype.card V)) (k : ℕ) :
    WireState N.G n →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  N.outputProj.comp (N.rangeStateOp σ k (Fintype.card V))

/-- End-to-end linear operator $x \mapsto A x$ of the network along vertex ordering `σ`. -/
noncomputable def transferLin (σ : V ≃ Fin (Fintype.card V)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  N.outputProj.comp ((N.rangeStateOp σ 0 (Fintype.card V)).comp N.inputEmbed)

/-- Decomposition $A = \overleftarrow{A}_k \circ \overrightarrow{A}_k$ at every intermediate
step `k ≤ Fintype.card V`. -/
theorem backwardOp_comp_forwardOp (σ : V ≃ Fin (Fintype.card V)) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    (N.backwardOp σ k).comp (N.forwardOp σ k) = N.transferLin σ := by
  ext x
  simp only [backwardOp, forwardOp, transferLin, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (N.rangeStateOp σ k (Fintype.card V)),
    N.rangeStateOp_trans σ (Nat.zero_le k) hk le_rfl]

/-- End-to-end $n \times n$ binary transfer matrix $A$ represented by the network along ordering
`σ`. -/
noncomputable def transferMatrix (σ : V ≃ Fin (Fintype.card V)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  LinearMap.toMatrix (Pi.basisFun (ZMod 2) (Fin n)) (Pi.basisFun (ZMod 2) (Fin n))
    (N.transferLin σ)

/-- Action of `transferMatrix N σ` on a column vector equals `transferLin N σ`. -/
@[simp]
lemma transferMatrix_mulVec (σ : V ≃ Fin (Fintype.card V)) (x : Fin n → ZMod 2) :
    (N.transferMatrix σ).mulVec x = N.transferLin σ x := by
  simp [transferMatrix]

private lemma rangeStateOp_preserve_in (σ : V ≃ Fin (Fintype.card V)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Fintype.card V) (i : Fin n) (w : WireState N.G n) :
    N.rangeStateOp σ a b w (Sum.inl i) = w (Sum.inl i) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b < Fintype.card V := Nat.lt_of_succ_le hb
      rw [N.rangeStateOp_succ_right σ hab' hb', LinearMap.comp_apply]
      exact ih hab' hb'.le

private lemma vertexOp_apply_other_edge (v : V) (e : Edge N.G) (he : e.src ≠ v)
    (w : WireState N.G n) :
    N.vertexOp v w (Sum.inr (Sum.inl e)) = w (Sum.inr (Sum.inl e)) :=
  N.vertexOp_edge_of_src_ne v w e he

private lemma vertexOp_apply_other_out (v : V) (j : Fin n) (hj : (N.outEquiv j).1 ≠ v)
    (w : WireState N.G n) :
    N.vertexOp v w (Sum.inr (Sum.inr j)) = w (Sum.inr (Sum.inr j)) :=
  N.vertexOp_out_of_ne v w j hj

private lemma rangeStateOp_preserve_edge (σ : V ≃ Fin (Fintype.card V)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Fintype.card V) (e : Edge N.G)
    (he : ∀ k : Fin (Fintype.card V), a ≤ k.1 → k.1 < b → e.src ≠ σ.symm k)
    (w : WireState N.G n) :
    N.rangeStateOp σ a b w (Sum.inr (Sum.inl e)) = w (Sum.inr (Sum.inl e)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b < Fintype.card V := Nat.lt_of_succ_le hb
      rw [N.rangeStateOp_succ_right σ hab' hb', LinearMap.comp_apply,
        N.vertexOp_apply_other_edge _ e (he ⟨b, hb'⟩ hab' (Nat.lt_succ_self b))]
      exact ih hab' hb'.le fun k h1 h2 ↦ he k h1 (Nat.lt_succ_of_lt h2)

private lemma rangeStateOp_preserve_out (σ : V ≃ Fin (Fintype.card V)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Fintype.card V) (j : Fin n)
    (hj : ∀ k : Fin (Fintype.card V), a ≤ k.1 → k.1 < b → (N.outEquiv j).1 ≠ σ.symm k)
    (w : WireState N.G n) :
    N.rangeStateOp σ a b w (Sum.inr (Sum.inr j)) = w (Sum.inr (Sum.inr j)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b < Fintype.card V := Nat.lt_of_succ_le hb
      rw [N.rangeStateOp_succ_right σ hab' hb', LinearMap.comp_apply,
        N.vertexOp_apply_other_out _ j (hj ⟨b, hb'⟩ hab' (Nat.lt_succ_self b))]
      exact ih hab' hb'.le fun k h1 h2 ↦ hj k h1 (Nat.lt_succ_of_lt h2)

/-- Under a topological ordering `σ`, the final wire state `rangeStateOp N σ 0 (Fintype.card V)
(inputEmbed N x)` is invariant under every single-vertex operator `vertexOp N v`, confirming
that every vertex has received all its final incoming bits before being processed. -/
theorem vertexOp_finalWireState_eq (σ : V ≃ Fin (Fintype.card V)) (hσ : IsTopologicalOrder N.G σ)
    (x : Fin n → ZMod 2) (v : V) :
    N.vertexOp v (N.rangeStateOp σ 0 (Fintype.card V) (N.inputEmbed x)) =
      N.rangeStateOp σ 0 (Fintype.card V) (N.inputEmbed x) := by
  classical
  let s := Fintype.card V
  let k : Fin s := σ v
  have hk_lt : k.1 < s := k.2
  have hv_eq : σ.symm k = v := σ.symm_apply_apply v
  have hstep : N.rangeStateOp σ 0 (k.1 + 1) =
      (N.vertexOp v).comp (N.rangeStateOp σ 0 k.1) := by
    rw [N.rangeStateOp_succ_right σ (Nat.zero_le k.1) hk_lt, hv_eq]
  have hsplit : N.rangeStateOp σ 0 s (N.inputEmbed x) =
      N.rangeStateOp σ (k.1 + 1) s
        (N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x))) := by
    rw [← N.rangeStateOp_trans σ (Nat.zero_le _) (Nat.succ_le_of_lt hk_lt) le_rfl,
      LinearMap.comp_apply, hstep, LinearMap.comp_apply]
  ext wire
  rcases wire with i | e | j
  · rfl
  · by_cases he : e.src = v
    · rw [hsplit]
      have hpres_lhs :
          N.rangeStateOp σ (k.1 + 1) s
            (N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x)))
            (Sum.inr (Sum.inl e)) =
          N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x)) (Sum.inr (Sum.inl e)) := by
        refine N.rangeStateOp_preserve_edge σ (Nat.succ_le_of_lt hk_lt) le_rfl e ?_ _
        intro k' hk' _ hsrc
        have hk_eq : k' = k := σ.symm.injective (hsrc.symm.trans (he.trans hv_eq.symm))
        omega
      rw [hpres_lhs, N.vertexOp_edge_eq_of_src_eq v _ e he,
        N.vertexOp_edge_eq_of_src_eq v _ e he]
      by_cases hv : ∃ i : Fin n, (N.inEquiv i).1 = v
      · simp only [hv, ↓reduceDIte]
        congr 1
        ext _
        exact N.rangeStateOp_preserve_in σ (Nat.succ_le_of_lt hk_lt) le_rfl (Classical.choose hv) _
      · simp only [hv, ↓reduceDIte]
        congr 1
        ext ie
        have hdst : ie.1.dst = v := ie.2.trans he
        have hadj : N.G.Adj ie.1.src v := by rw [← hdst]; exact ie.1.adj
        have hsrc_lt : (σ ie.1.src).1 < k.1 := hσ hadj
        have hsrc_ne : ie.1.src ≠ v := fun h ↦ by rw [h] at hsrc_lt; omega
        have hpres_ie :
            N.rangeStateOp σ (k.1 + 1) s
              (N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x)))
              (Sum.inr (Sum.inl ie.1)) =
            N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x))
              (Sum.inr (Sum.inl ie.1)) := by
          refine N.rangeStateOp_preserve_edge σ (Nat.succ_le_of_lt hk_lt) le_rfl ie.1 ?_ _
          intro k' hk' _ hsrc
          have hk_eq : k' = σ ie.1.src :=
            σ.symm.injective (hsrc.symm.trans (σ.symm_apply_apply ie.1.src).symm)
          omega
        rw [hpres_ie, N.vertexOp_edge_of_src_ne v _ ie.1 hsrc_ne]
    · exact N.vertexOp_edge_of_src_ne v _ e he
  · by_cases hj : (N.outEquiv j).1 = v
    · rw [hsplit]
      have hpres_lhs :
          N.rangeStateOp σ (k.1 + 1) s
            (N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x)))
            (Sum.inr (Sum.inr j)) =
          N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x)) (Sum.inr (Sum.inr j)) := by
        refine N.rangeStateOp_preserve_out σ (Nat.succ_le_of_lt hk_lt) le_rfl j ?_ _
        intro k' hk' _ hout
        have hk_eq : k' = k := σ.symm.injective (hout.symm.trans (hj.trans hv_eq.symm))
        omega
      rw [hpres_lhs, N.vertexOp_out_of_eq v _ j hj, N.vertexOp_out_of_eq v _ j hj]
      congr 1
      ext ie
      have hsrc_lt : (σ ie.1.src).1 < k.1 := by
        have h1 : σ ie.1.src < σ ie.1.dst := hσ ie.1.adj
        have h2 : σ ie.1.dst = k := congrArg σ ie.2
        exact h2 ▸ h1
      have hsrc_ne : ie.1.src ≠ v := fun h ↦ by rw [h] at hsrc_lt; omega
      have hpres_ie :
          N.rangeStateOp σ (k.1 + 1) s
            (N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x)))
            (Sum.inr (Sum.inl ie.1)) =
          N.vertexOp v (N.rangeStateOp σ 0 k.1 (N.inputEmbed x))
            (Sum.inr (Sum.inl ie.1)) := by
          refine N.rangeStateOp_preserve_edge σ (Nat.succ_le_of_lt hk_lt) le_rfl ie.1 ?_ _
          intro k' hk' _ hsrc
          have hk_eq : k' = σ ie.1.src :=
            σ.symm.injective (hsrc.symm.trans (σ.symm_apply_apply ie.1.src).symm)
          omega
      rw [hpres_ie, N.vertexOp_edge_of_src_ne v _ ie.1 hsrc_ne]
    · exact N.vertexOp_out_of_ne v _ j hj

/-- Any two topological orderings `σ₁, σ₂` of `N.G` compute the exact same final wire state on
every input vector `x`. -/
theorem finalWireState_eq_of_isTopologicalOrder
    {σ₁ σ₂ : V ≃ Fin (Fintype.card V)}
    (hσ₁ : IsTopologicalOrder N.G σ₁) (hσ₂ : IsTopologicalOrder N.G σ₂)
    (x : Fin n → ZMod 2) :
    N.rangeStateOp σ₁ 0 (Fintype.card V) (N.inputEmbed x) =
      N.rangeStateOp σ₂ 0 (Fintype.card V) (N.inputEmbed x) := by
  classical
  let w₁ := N.rangeStateOp σ₁ 0 (Fintype.card V) (N.inputEmbed x)
  let w₂ := N.rangeStateOp σ₂ 0 (Fintype.card V) (N.inputEmbed x)
  have hfix₁ : ∀ v : V, N.vertexOp v w₁ = w₁ := N.vertexOp_finalWireState_eq σ₁ hσ₁ x
  have hfix₂ : ∀ v : V, N.vertexOp v w₂ = w₂ := N.vertexOp_finalWireState_eq σ₂ hσ₂ x
  have hin : ∀ i : Fin n, w₁ (Sum.inl i) = w₂ (Sum.inl i) := fun i ↦ by
    dsimp only [w₁, w₂]
    rw [N.rangeStateOp_preserve_in σ₁ (Nat.zero_le _) le_rfl i,
      N.rangeStateOp_preserve_in σ₂ (Nat.zero_le _) le_rfl i]
  have hedge_step : ∀ m : ℕ, ∀ e : Edge N.G, (σ₁ e.src).1 = m →
      w₁ (Sum.inr (Sum.inl e)) = w₂ (Sum.inr (Sum.inl e)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro e hm
      let v := e.src
      have he₁ := congrFun (hfix₁ v) (Sum.inr (Sum.inl e))
      have he₂ := congrFun (hfix₂ v) (Sum.inr (Sum.inl e))
      rw [← he₁, ← he₂, N.vertexOp_edge_eq_of_src_eq v w₁ e rfl,
        N.vertexOp_edge_eq_of_src_eq v w₂ e rfl]
      by_cases hv : ∃ i : Fin n, (N.inEquiv i).1 = v
      · simp only [hv, ↓reduceDIte]
        congr 1
        ext _
        exact hin (Classical.choose hv)
      · simp only [hv, ↓reduceDIte]
        congr 1
        ext ⟨e', he'⟩
        have hlt : (σ₁ e'.src).1 < m := by
          have hadj : N.G.Adj e'.src e.src := he' ▸ e'.adj
          have h1 : (σ₁ e'.src).1 < (σ₁ e.src).1 := hσ₁ hadj
          omega
        exact ih (σ₁ e'.src).1 hlt e' rfl
  have hedge : ∀ e : Edge N.G, w₁ (Sum.inr (Sum.inl e)) = w₂ (Sum.inr (Sum.inl e)) :=
    fun e ↦ hedge_step (σ₁ e.src).1 e rfl
  change w₁ = w₂
  ext wire
  rcases wire with i | e | j
  · exact hin i
  · exact hedge e
  · let v := (N.outEquiv j).1
    rw [← congrFun (hfix₁ v) (Sum.inr (Sum.inr j)), ← congrFun (hfix₂ v) (Sum.inr (Sum.inr j)),
      N.vertexOp_out_of_eq v w₁ j rfl, N.vertexOp_out_of_eq v w₂ j rfl]
    congr 1
    ext ie
    exact hedge ie.1

/-- The network's end-to-end linear operator `transferLin` is independent of the choice of
topological ordering of `N.G` (`main.tex:170–173`). -/
theorem transferLin_eq_of_isTopologicalOrder
    {σ₁ σ₂ : V ≃ Fin (Fintype.card V)}
    (hσ₁ : IsTopologicalOrder N.G σ₁) (hσ₂ : IsTopologicalOrder N.G σ₂) :
    N.transferLin σ₁ = N.transferLin σ₂ := by
  apply LinearMap.ext
  intro x
  simp only [transferLin, LinearMap.comp_apply]
  rw [N.finalWireState_eq_of_isTopologicalOrder hσ₁ hσ₂ x]

/-- The $n \times n$ binary transfer matrix $A$ of an acyclic linear network is independent of the
choice of topological ordering of `N.G` (`main.tex:170–173`). -/
theorem transferMatrix_eq_of_isTopologicalOrder
    {σ₁ σ₂ : V ≃ Fin (Fintype.card V)}
    (hσ₁ : IsTopologicalOrder N.G σ₁) (hσ₂ : IsTopologicalOrder N.G σ₂) :
    N.transferMatrix σ₁ = N.transferMatrix σ₂ := by
  simp only [transferMatrix, N.transferLin_eq_of_isTopologicalOrder hσ₁ hσ₂]

/-! ### Faulty network execution and error propagation -/

/-- Unit wire-state perturbation $\varepsilon_e$ flipping the bit carried on edge `e`. -/
noncomputable def edgeUnitWire (e : Edge N.G) : WireState N.G n := by
  classical
  exact fun wire ↦ if wire = Sum.inr (Sum.inl e) then 1 else 0

/-- Output error propagation vector $\overleftarrow{\varepsilon}_e = \overleftarrow{A}_{j+1}
\varepsilon_e \in \mathbb{F}_2^n$ induced at the network outputs by a single-bit flip on edge `e`
leaving vertex `e.src` at topological step `j = σ e.src`. -/
noncomputable def errorPropagationVec (σ : V ≃ Fin (Fintype.card V)) (e : Edge N.G) :
    Fin n → ZMod 2 :=
  N.backwardOp σ ((σ e.src).1 + 1) (N.edgeUnitWire e)

/-- Wire state after `k` steps of execution on input `x` when edges in `Ef` suffer fault flips
specified by `δ : Edge G → ZMod 2` (with `δ e = 0` for `e ∉ Ef`). -/
noncomputable def faultyWireStatePrefix (σ : V ≃ Fin (Fintype.card V))
    (x : Fin n → ZMod 2) (Ef : Finset (Edge N.G)) (δ : Edge N.G → ZMod 2) :
    ℕ → WireState N.G n
  | 0 => N.inputEmbed x
  | k + 1 =>
    if h : k < Fintype.card V then
      let v := σ.symm ⟨k, h⟩
      N.vertexOp v (faultyWireStatePrefix σ x Ef δ k) +
        by
          classical
          exact ∑ e ∈ Ef, if e.src = v then δ e • N.edgeUnitWire e else 0
    else
      N.inputEmbed x

/-- Faulty output matrix $Z \in \mathbb{F}_2^{n \times m}$ obtained by running the network with
faulty edge set `Ef` and fault-indicator matrix `δ : Edge G → Fin m → ZMod 2` across the `m`
columns of input matrix `X`. -/
noncomputable def faultyOutputMatrix (σ : V ≃ Fin (Fintype.card V)) {m : ℕ}
    (X : Matrix (Fin n) (Fin m) (ZMod 2)) (Ef : Finset (Edge N.G))
    (δ : Edge N.G → Fin m → ZMod 2) :
    Matrix (Fin n) (Fin m) (ZMod 2) :=
  Matrix.of fun i col ↦
    N.outputProj (N.faultyWireStatePrefix σ (fun r ↦ X r col) Ef (fun e ↦ δ e col)
      (Fintype.card V)) i

private lemma faultyWireStatePrefix_sub_eq (σ : V ≃ Fin (Fintype.card V))
    (x : Fin n → ZMod 2) (Ef : Finset (Edge N.G)) (δ : Edge N.G → ZMod 2)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    N.faultyWireStatePrefix σ x Ef δ k - N.rangeStateOp σ 0 k (N.inputEmbed x) =
      ∑ e ∈ Ef, if (σ e.src).1 < k then
        δ e • N.rangeStateOp σ ((σ e.src).1 + 1) k (N.edgeUnitWire e)
      else 0 := by
  classical
  induction k with
  | zero =>
    simp [faultyWireStatePrefix]
  | succ k ih =>
    have hk' : k < Fintype.card V := Nat.lt_of_succ_le hk
    let v := σ.symm ⟨k, hk'⟩
    have hv_eq : ∀ e : Edge N.G, (e.src = v) ↔ (σ e.src).1 = k := by
      intro e
      constructor
      · intro h
        have h1 : σ e.src = ⟨k, hk'⟩ := (σ.eq_symm_apply).mp h
        exact congrArg Fin.val h1
      · intro h
        have h1 : σ e.src = ⟨k, hk'⟩ := Fin.ext h
        exact (σ.eq_symm_apply).mpr h1
    have hstep_f : N.faultyWireStatePrefix σ x Ef δ (k + 1) =
        N.vertexOp v (N.faultyWireStatePrefix σ x Ef δ k) +
          ∑ e ∈ Ef, if e.src = v then δ e • N.edgeUnitWire e else 0 := by
      rw [faultyWireStatePrefix, dite_eq_left hk']
    have hdiff :
        N.faultyWireStatePrefix σ x Ef δ (k + 1) -
          N.rangeStateOp σ 0 (k + 1) (N.inputEmbed x) =
        N.vertexOp v (N.faultyWireStatePrefix σ x Ef δ k -
          N.rangeStateOp σ 0 k (N.inputEmbed x)) +
        ∑ e ∈ Ef, if e.src = v then δ e • N.edgeUnitWire e else 0 := by
      rw [hstep_f, N.rangeStateOp_succ_right σ (Nat.zero_le k) hk',
        LinearMap.comp_apply, map_sub]
      change N.vertexOp v (N.faultyWireStatePrefix σ x Ef δ k) +
          (∑ e ∈ Ef, if e.src = v then δ e • N.edgeUnitWire e else 0) -
        N.vertexOp v (N.rangeStateOp σ 0 k (N.inputEmbed x)) = _
      abel_nf
    rw [hdiff, ih hk'.le, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hlt : (σ e.src).1 < k
    · have hne : ¬ e.src = v := fun h ↦ by have := (hv_eq e).mp h; omega
      have hlt_succ : (σ e.src).1 < k + 1 := Nat.lt_succ_of_lt hlt
      dsimp only [v] at hne ⊢
      simp [hlt, hne, hlt_succ, N.rangeStateOp_succ_right σ (Nat.succ_le_of_lt hlt) hk']
    · by_cases heq : (σ e.src).1 = k
      · have he : e.src = v := (hv_eq e).mpr heq
        dsimp only [v] at he ⊢
        simp [he]
      · have hne : ¬ e.src = v := fun h ↦ heq ((hv_eq e).mp h)
        have hnot_succ : ¬ (σ e.src).1 < k + 1 := by omega
        dsimp only [v] at hne ⊢
        simp [hlt, hne, hnot_succ]

/-- Linear error decomposition $Z - Y = \sum_{e \in E_f} \overleftarrow{\varepsilon}_e \delta_e^T$
expressing the faulty output discrepancy as a sum of outer products over faulty edges. -/
theorem faultyOutput_sub_eq_sum (σ : V ≃ Fin (Fintype.card V)) {m : ℕ}
    (X : Matrix (Fin n) (Fin m) (ZMod 2)) (Ef : Finset (Edge N.G))
    (δ : Edge N.G → Fin m → ZMod 2) :
    N.faultyOutputMatrix σ X Ef δ - N.transferMatrix σ * X =
      ∑ e ∈ Ef, Matrix.vecMulVec (N.errorPropagationVec σ e) (δ e) := by
  ext i col
  simp only [Matrix.sub_apply, faultyOutputMatrix, Matrix.of_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hcol : (∑ k : Fin n, N.transferMatrix σ i k * X k col) =
      N.outputProj (N.rangeStateOp σ 0 (Fintype.card V)
        (N.inputEmbed (fun r ↦ X r col))) i := by
    have hmul := congrFun (N.transferMatrix_mulVec σ (fun r ↦ X r col)) i
    simpa [Matrix.mulVec, dotProduct, transferLin] using hmul
  rw [hcol, ← Pi.sub_apply, ← map_sub,
    N.faultyWireStatePrefix_sub_eq σ (fun r ↦ X r col) Ef (fun e ↦ δ e col) le_rfl,
    map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Fin.is_lt, ↓reduceIte, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

private lemma vertexOp_inEquiv_edge (i : Fin n) (e : Edge N.G) (he : e.src = (N.inEquiv i).1)
    (w : WireState N.G n) :
    N.vertexOp (N.inEquiv i).1 w (Sum.inr (Sum.inl e)) =
      N.inEdgeForm e (fun _ : Unit ↦ w (Sum.inl i)) := by
  classical
  rw [N.vertexOp_edge_eq_of_src_eq (N.inEquiv i).1 w e he]
  have hex : ∃ i' : Fin n, (N.inEquiv i').1 = (N.inEquiv i).1 := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : Classical.choose hex = i :=
    N.inEquiv_val_injective (Classical.choose_spec hex)
  rw [hch]

private lemma vertexOp_outEquiv_out (j : Fin n) (w : WireState N.G n) :
    N.vertexOp (N.outEquiv j).1 w (Sum.inr (Sum.inr j)) =
      N.outForm (N.outEquiv j).1
        (fun ie : InEdge N.G (N.outEquiv j).1 ↦ w (Sum.inr (Sum.inl ie.1))) :=
  N.vertexOp_out_of_eq (N.outEquiv j).1 w j rfl

end LinearNetworkCode

end NetworkModel

section RankBoundsAndDecoding

private lemma matrix_rank_add_le {R : Type*} [Field R] {m n : Type*} [Fintype n]
    (A B : Matrix m n R) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  exact (Submodule.finrank_mono hle).trans
    ((Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq _ _).le)

private lemma matrix_rank_sum_le {ι R : Type*} [Field R] {m n : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n R) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma matrix_rank_neg {R : Type*} [Field R] {m n : Type*} [Fintype n]
    (A : Matrix m n R) : (-A).rank = A.rank := by
  simpa using Matrix.rank_smul_of_mem_nonZeroDivisors A
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero (α := R))))

/-- **Network fault rank bound**:
if at most `t` edges of the linear network `N` are faulty (`Ef.card ≤ t`), then the difference
`Y - Z` between the fault-free output matrix `Y = A * X` and the faulty output matrix `Z` has
$\mathbb{F}_2$-rank at most `t`. -/
theorem network_faults_rank_le {V : Type*} [Fintype V] {n m t : ℕ}
    (N : LinearNetworkCode V n) (σ : V ≃ Fin (Fintype.card V))
    (X : Matrix (Fin n) (Fin m) (ZMod 2)) (Ef : Finset (Edge N.G))
    (δ : Edge N.G → Fin m → ZMod 2) (ht : Ef.card ≤ t) :
    (N.transferMatrix σ * X - N.faultyOutputMatrix σ X Ef δ).rank ≤ t := by
  have hneg : N.transferMatrix σ * X - N.faultyOutputMatrix σ X Ef δ =
      -(N.faultyOutputMatrix σ X Ef δ - N.transferMatrix σ * X) := by abel
  rw [hneg, matrix_rank_neg, N.faultyOutput_sub_eq_sum σ X Ef δ]
  calc
    (∑ e ∈ Ef, Matrix.vecMulVec (N.errorPropagationVec σ e) (δ e)).rank
      ≤ ∑ e ∈ Ef, (Matrix.vecMulVec (N.errorPropagationVec σ e) (δ e)).rank :=
        matrix_rank_sum_le Ef _
    _ ≤ ∑ _e ∈ Ef, 1 := Finset.sum_le_sum fun e _ ↦ Matrix.rank_vecMulVec_le _ _
    _ = Ef.card := by simp
    _ ≤ t := ht

/-- Image code $\{A M \mid M \in C\}$ obtained by applying an $n \times n$ binary transfer matrix
`A` to a rank-metric matrix code `C`. -/
def imageCode {n m : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (C : Set (Matrix (Fin n) (Fin m) (ZMod 2))) :
    Set (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  (fun M ↦ A * M) '' C

/-- Left multiplication by an invertible binary matrix `A` preserves matrix rank. -/
theorem imageCode_rank_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A.det)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (A * M).rank = M.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det A M hA

/-- When `A` is invertible, `imageCode A C` inherits minimum rank distance `d` from `C`. -/
theorem imageCode_minRankDist {n m d : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A.det)
    {C : Set (Matrix (Fin n) (Fin m) (ZMod 2))}
    (hdist : ∀ M₁ ∈ C, ∀ M₂ ∈ C, M₁ ≠ M₂ → d ≤ (M₂ - M₁).rank) :
    ∀ Y₁ ∈ imageCode A C, ∀ Y₂ ∈ imageCode A C, Y₁ ≠ Y₂ → d ≤ (Y₂ - Y₁).rank := by
  rintro _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩ hne
  have hMne : M₁ ≠ M₂ := fun h ↦ hne (congrArg (A * ·) h)
  have hsub : A * M₂ - A * M₁ = A * (M₂ - M₁) := (Matrix.mul_sub A M₂ M₁).symm
  rw [hsub, imageCode_rank_eq hA]
  exact hdist M₁ hM₁ M₂ hM₂ hMne

/-- **Unique nearest-rank decoding**: if `C` has minimum rank distance at least `d`, the received
matrix `Z` is within rank distance `t` of `Y ∈ C`, and `2 * t < d`, then `Y` is the unique
strictly closest codeword in `C` to `Z`. -/
theorem unique_rank_decoding_of_two_mul_lt {n m d t : ℕ}
    {C : Set (Matrix (Fin n) (Fin m) (ZMod 2))}
    (hdist : ∀ Y₁ ∈ C, ∀ Y₂ ∈ C, Y₁ ≠ Y₂ → d ≤ (Y₂ - Y₁).rank)
    {Y Z : Matrix (Fin n) (Fin m) (ZMod 2)} (hY : Y ∈ C)
    (herr : (Z - Y).rank ≤ t) (ht : 2 * t < d) :
    ∀ Y' ∈ C, Y' ≠ Y → (Z - Y).rank < (Z - Y').rank := by
  intro Y' hY' hne
  have hdiff : Y' - Y = (Z - Y) + (-(Z - Y')) := by abel
  have hd : d ≤ (Z - Y).rank + (Z - Y').rank := by
    calc
      d ≤ (Y' - Y).rank := hdist Y hY Y' hY' hne.symm
      _ = ((Z - Y) + (-(Z - Y'))).rank := by rw [hdiff]
      _ ≤ (Z - Y).rank + (-(Z - Y')).rank := matrix_rank_add_le _ _
      _ = (Z - Y).rank + (Z - Y').rank := by rw [matrix_rank_neg]
  omega

/-! ### Non-vacuity witness on `n = 2` -/

private def witnessAdj (u v : Fin 2 ⊕ Fin 2) : Prop :=
  (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨
    (u = Sum.inl 1 ∧ v = Sum.inr 1) ∨
    (u = Sum.inl 0 ∧ v = Sum.inr 1)

private def witnessDigraph : Digraph (Fin 2 ⊕ Fin 2) where
  Adj := witnessAdj

private def witnessTopo : (Fin 2 ⊕ Fin 2) ≃ Fin 4 where
  toFun x := match x with
    | Sum.inl i => i.castAdd 2
    | Sum.inr j => j.natAdd 2
  invFun k :=
    have hk := k.isLt
    if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

private lemma witnessDigraph_acyclic : witnessDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨witnessTopo, fun u v huv ↦ ?_⟩
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def witnessEdge0 : Edge witnessDigraph :=
  ⟨Sum.inl 0, Sum.inr 0, Or.inl ⟨rfl, rfl⟩⟩

private def witnessEdge1 : Edge witnessDigraph :=
  ⟨Sum.inl 1, Sum.inr 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private def witnessEdge2 : Edge witnessDigraph :=
  ⟨Sum.inl 0, Sum.inr 1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private def witnessNetwork : LinearNetworkCode (Fin 2 ⊕ Fin 2) 2 where
  G := witnessDigraph
  acyclic := witnessDigraph_acyclic
  inEquiv :=
    { toFun := fun i ↦ ⟨Sum.inl i, fun u hu ↦ by
        rcases hu with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h⟩
      invFun := fun v ↦ match v with
        | ⟨Sum.inl i, _⟩ => i
        | ⟨Sum.inr j, hv⟩ => by
          exfalso
          fin_cases j
          · exact hv (Sum.inl 0) (Or.inl ⟨rfl, rfl⟩)
          · exact hv (Sum.inl 1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by
        rcases v with ⟨i | j, hv⟩
        · rfl
        · exfalso
          fin_cases j
          · exact hv (Sum.inl 0) (Or.inl ⟨rfl, rfl⟩)
          · exact hv (Sum.inl 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) }
  outEquiv :=
    { toFun := fun j ↦ ⟨Sum.inr j, fun w hw ↦ by
        rcases hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩
      invFun := fun v ↦ match v with
        | ⟨Sum.inr j, _⟩ => j
        | ⟨Sum.inl i, hv⟩ => by
          exfalso
          fin_cases i
          · exact hv (Sum.inr 0) (Or.inl ⟨rfl, rfl⟩)
          · exact hv (Sum.inr 1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by
        rcases v with ⟨i | j, hv⟩
        · exfalso
          fin_cases i
          · exact hv (Sum.inr 0) (Or.inl ⟨rfl, rfl⟩)
          · exact hv (Sum.inr 1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rfl }
  disjoint_in_out := fun _ _ h ↦ by cases h
  edgeForm := fun _ ↦ 0
  inEdgeForm := fun _ ↦
    { toFun := fun u ↦ u ()
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  outForm := fun v ↦ match v with
    | Sum.inl _ => 0
    | Sum.inr 0 =>
      { toFun := fun f ↦ f ⟨witnessEdge0, rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    | Sum.inr 1 =>
      { toFun := fun f ↦ f ⟨witnessEdge1, rfl⟩ + f ⟨witnessEdge2, rfl⟩
        map_add' := fun _ _ ↦ by dsimp; ring
        map_smul' := fun _ _ ↦ by dsimp; ring }

private def wEdge0 : Edge witnessNetwork.G :=
  ⟨witnessEdge0.src, witnessEdge0.dst, witnessEdge0.adj⟩

private def wEdge1 : Edge witnessNetwork.G :=
  ⟨witnessEdge1.src, witnessEdge1.dst, witnessEdge1.adj⟩

private def wEdge2 : Edge witnessNetwork.G :=
  ⟨witnessEdge2.src, witnessEdge2.dst, witnessEdge2.adj⟩

private lemma witnessNetwork_transferLin_apply (x : Fin 2 → ZMod 2) :
    witnessNetwork.transferLin witnessTopo x = ![x 0, x 0 + x 1] := by
  let w0 := witnessNetwork.inputEmbed x
  let w1 := witnessNetwork.vertexOp (witnessTopo.symm 0) w0
  let w2 := witnessNetwork.vertexOp (witnessTopo.symm 1) w1
  let w3 := witnessNetwork.vertexOp (witnessTopo.symm 2) w2
  let w4 := witnessNetwork.vertexOp (witnessTopo.symm 3) w3
  have hw_eq : witnessNetwork.rangeStateOp witnessTopo 0 4 w0 = w4 := rfl
  have hw1_e0 : w1 (Sum.inr (Sum.inl wEdge0)) = x 0 :=
    witnessNetwork.vertexOp_inEquiv_edge 0 wEdge0 rfl w0
  have hw1_e2 : w1 (Sum.inr (Sum.inl wEdge2)) = x 0 :=
    witnessNetwork.vertexOp_inEquiv_edge 0 wEdge2 rfl w0
  have hw2_e0 : w2 (Sum.inr (Sum.inl wEdge0)) = x 0 := by
    rw [← hw1_e0]
    exact witnessNetwork.vertexOp_apply_other_edge _ _ (by decide) w1
  have hw2_e2 : w2 (Sum.inr (Sum.inl wEdge2)) = x 0 := by
    rw [← hw1_e2]
    exact witnessNetwork.vertexOp_apply_other_edge _ _ (by decide) w1
  have hw2_e1 : w2 (Sum.inr (Sum.inl wEdge1)) = x 1 :=
    witnessNetwork.vertexOp_inEquiv_edge 1 wEdge1 rfl w1
  have hw3_e1 : w3 (Sum.inr (Sum.inl wEdge1)) = x 1 := by
    rw [← hw2_e1]
    exact witnessNetwork.vertexOp_apply_other_edge _ _ (by decide) w2
  have hw3_e2 : w3 (Sum.inr (Sum.inl wEdge2)) = x 0 := by
    rw [← hw2_e2]
    exact witnessNetwork.vertexOp_apply_other_edge _ _ (by decide) w2
  have hw3_out0 : w3 (Sum.inr (Sum.inr 0)) = x 0 := by
    have h := witnessNetwork.vertexOp_outEquiv_out 0 w2
    change w3 (Sum.inr (Sum.inr 0)) = w2 (Sum.inr (Sum.inl wEdge0)) at h
    rw [h, hw2_e0]
  have hw4_out0 : w4 (Sum.inr (Sum.inr 0)) = x 0 := by
    rw [← hw3_out0]
    exact witnessNetwork.vertexOp_apply_other_out _ _ (by decide) w3
  have hw4_out1 : w4 (Sum.inr (Sum.inr 1)) = x 0 + x 1 := by
    have h := witnessNetwork.vertexOp_outEquiv_out 1 w3
    change w4 (Sum.inr (Sum.inr 1)) =
      w3 (Sum.inr (Sum.inl wEdge1)) + w3 (Sum.inr (Sum.inl wEdge2)) at h
    rw [h, hw3_e1, hw3_e2, add_comm]
  ext j
  fin_cases j
  · change (witnessNetwork.rangeStateOp witnessTopo 0 4 w0) (Sum.inr (Sum.inr 0)) = _
    rw [hw_eq, hw4_out0]; rfl
  · change (witnessNetwork.rangeStateOp witnessTopo 0 4 w0) (Sum.inr (Sum.inr 1)) = _
    rw [hw_eq, hw4_out1]; rfl

/-- Concrete non-vacuity witness on `n = 2`: an acyclic 4-vertex network with invertible
$2 \times 2$ transfer matrix $A$ (`IsUnit A.det`) and a single faulty edge (`Ef.card = 1`)
inducing a nonzero discrepancy `Y - Z` of rank `1 ≤ 1`. -/
theorem exists_nontrivial_network_fault_witness :
    ∃ (N : LinearNetworkCode (Fin 2 ⊕ Fin 2) 2)
      (σ : (Fin 2 ⊕ Fin 2) ≃ Fin 4)
      (X : Matrix (Fin 2) (Fin 2) (ZMod 2))
      (Ef : Finset (Edge N.G))
      (δ : Edge N.G → Fin 2 → ZMod 2),
      IsTopologicalOrder N.G σ ∧
      IsUnit (N.transferMatrix σ).det ∧
      Ef.card = 1 ∧
      N.transferMatrix σ * X ≠ N.faultyOutputMatrix σ X Ef δ ∧
      (N.transferMatrix σ * X - N.faultyOutputMatrix σ X Ef δ).rank ≤ 1 := by
  classical
  let δ : Edge witnessNetwork.G → Fin 2 → ZMod 2 :=
    fun e col ↦ if e = wEdge0 ∧ col = 0 then 1 else 0
  refine ⟨witnessNetwork, witnessTopo, 1, {wEdge0}, δ, ?_, ?_,
    Finset.card_singleton wEdge0, ?_, ?_⟩
  · intro u v huv
    dsimp [witnessNetwork, witnessDigraph, witnessAdj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hA : witnessNetwork.transferMatrix witnessTopo =
        Matrix.of fun i j : Fin 2 ↦ if j ≤ i then (1 : ZMod 2) else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearNetworkCode.transferMatrix, witnessNetwork_transferLin_apply]
    rw [hA, Matrix.det_fin_two]
    decide
  · intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    have hsub := congrFun (congrFun
      (witnessNetwork.faultyOutput_sub_eq_sum witnessTopo 1 {wEdge0} δ) 0) 0
    have hprop : witnessNetwork.errorPropagationVec witnessTopo wEdge0 0 = 1 := by
      let u1 := witnessNetwork.edgeUnitWire wEdge0
      let u2 := witnessNetwork.vertexOp (witnessTopo.symm 1) u1
      let u3 := witnessNetwork.vertexOp (witnessTopo.symm 2) u2
      let u4 := witnessNetwork.vertexOp (witnessTopo.symm 3) u3
      have hu1_e0 : u1 (Sum.inr (Sum.inl wEdge0)) = 1 := by
        change (if (Sum.inr (Sum.inl wEdge0) : Wire witnessNetwork.G 2) = Sum.inr (Sum.inl wEdge0)
          then (1 : ZMod 2) else 0) = 1
        simp
      have hu2_e0 : u2 (Sum.inr (Sum.inl wEdge0)) = 1 := by
        rw [← hu1_e0]
        exact witnessNetwork.vertexOp_apply_other_edge _ _ (by decide) u1
      have hu3_out0 : u3 (Sum.inr (Sum.inr 0)) = 1 := by
        have h := witnessNetwork.vertexOp_outEquiv_out 0 u2
        change u3 (Sum.inr (Sum.inr 0)) = u2 (Sum.inr (Sum.inl wEdge0)) at h
        rw [h, hu2_e0]
      have hu4_out0 : u4 (Sum.inr (Sum.inr 0)) = 1 := by
        rw [← hu3_out0]
        exact witnessNetwork.vertexOp_apply_other_out _ _ (by decide) u3
      change u4 (Sum.inr (Sum.inr 0)) = 1
      exact hu4_out0
    simp only [Matrix.sub_apply, Finset.sum_singleton, Matrix.vecMulVec_apply, δ, hprop,
      and_self, ↓reduceIte, mul_one] at hsub
    rw [Matrix.mul_one] at h00
    rw [h00, sub_self] at hsub
    exact zero_ne_one hsub
  · exact network_faults_rank_le witnessNetwork witnessTopo 1 {wEdge0} δ
      (Finset.card_singleton wEdge0).le

end RankBoundsAndDecoding

end Papers.arxiv_2411_09173
