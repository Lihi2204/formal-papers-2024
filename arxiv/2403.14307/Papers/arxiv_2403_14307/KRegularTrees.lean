module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14307.TreeRecursion

import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Concrete Finite `k`-Regular Trees and Exact BP Recursions

Explicit inductive realizations of the finite $\mathbf{k}$-regular trees $T_a(\mathbf{k}, t)$,
$\mathbf{k}$-regular subtrees $T_a^{(b)}(\mathbf{k}, s)$, and edge-rooted $\mathbf{k}$-regular
trees $T_{a, b}(\mathbf{k}, t)$, together with exact cavity-field recursions, free and
$\pm\infty$-pinned root magnetizations, and root-edge two-point correlations.

## Main declarations
- Tree vertex types and graph structures: `KRegTreeVert`, `SubtreeVert`, `RootTreeVert`,
  `EdgeTreeVert`, `kRegVertCls`, `kRegVertDepth`, `kRegVertParentCls`, `kRegVertBoundary`,
  `subtreeCls`, `subtreeDepth`, `subtreeBoundary`, `rootTreeCls`, `rootTreeDepth`,
  `rootTreeBoundary`, `edgeTreeCls`, `edgeTreeDepth`, `edgeTreeBoundary`, `KRegTreeVertAdj`,
  `kRegTreeVertGraph`, `kRegSubtreeGraph`, `kRegTreeGraph`, `KRegEdgeTreeAdj`, `kRegEdgeTreeGraph`.
- Tree structure and distance identities: `kRegVertDepth_le`, `kRegTreeVertGraph_isTree`,
  `kRegTreeVertGraph_dist_root`, `kRegSubtreeGraph_isTree`, `kRegSubtreeGraph_dist_root`,
  `kRegTreeGraph_isTree`, `kRegTreeGraph_dist_root`, `kRegEdgeTreeGraph_isTree`,
  `kRegEdgeTreeGraph_dist_left`, `kRegEdgeTreeGraph_dist_right`.
- Proposition 3.9 and edge-tree correlations: `kRegPerturbedField`, `kRegVert_parent_nonzero`,
  `kRegSubtree_recursion_finite`, `kRegTree_recursion_finite`, `kRegSubtree_free_magnetization`,
  `kRegTree_free_magnetization`, `kRegSubtree_pinned_magnetization`,
  `kRegTree_pinned_magnetization_plus`, `kRegTree_pinned_magnetization_minus`,
  `kRegEdgeTree_free_twoPointCorr`, `kRegEdgeTree_pinned_twoPointCorr_plus`.

## Source correspondence
In `Draft2.tex` (`arXiv:2403.14307v1`):
- Section 3.1 (`Draft2.tex:613-658`): Definitions `kregulartree` and `kregularsubtree`,
  Equation `perturbed hamiltonian`, and Proposition 3.9 (`recursion_regular_trees`,
  `recursion_regular_trees_root`).
- Section 4 (`Draft2.tex:1164-1170`): edge-rooted tree $T_{a, a'}(t)$ and two-point correlations
  $\langle \sigma_i \sigma_j \rangle_{T_{a, a'}(t)}^0$,
  $\langle \sigma_i \sigma_j \rangle_{T_{a, a'}(t)}^+$.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix ProbabilityTheory SimpleGraph
open scoped Topology

section KRegularTrees

private abbrev subMat {V : Type*} (J : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  J.submatrix Subtype.val Subtype.val

private abbrev subFld {V : Type*} (h : V → ℝ) (S : Finset V) : S → ℝ := h ∘ Subtype.val

/-- Unified vertex type of finite $\mathbf{k}$-regular trees: `p = none` gives $T_a(\mathbf{k}, s)$
(`Draft2.tex` Def. `kregulartree`) and `p = some b` gives $T_a^{(b)}(\mathbf{k}, s)$
(`Draft2.tex` Def. `kregularsubtree`). -/
inductive KRegTreeVert {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) :
    ℕ → Fin n → Option (Fin n) → Type
  | root {s a p} : KRegTreeVert k s a p
  | child {s a p} (c : Fin n) (idx : Fin (k a c - if p = some c then 1 else 0))
      (sub : KRegTreeVert k s c (some a)) : KRegTreeVert k (s + 1) a p

/-- Vertex type of the finite $\mathbf{k}$-regular subtree $T_a^{(b)}(\mathbf{k}, s)$. -/
abbrev SubtreeVert {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a b : Fin n) :=
  KRegTreeVert k s a (some b)

/-- Vertex type of the finite $\mathbf{k}$-regular tree $T_a(\mathbf{k}, t)$. -/
abbrev RootTreeVert {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a : Fin n) :=
  KRegTreeVert k t a none

/-- Vertex type of the edge-rooted $\mathbf{k}$-regular tree $T_{a, b}(\mathbf{k}, t)$. -/
abbrev EdgeTreeVert {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a b : Fin n) :=
  SubtreeVert k t a b ⊕ SubtreeVert k t b a

/-- Equivalence identifying a depth-`0` `KRegTreeVert` with `Unit`. -/
def kRegTreeVertZeroEquiv {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (a : Fin n)
    (p : Option (Fin n)) : KRegTreeVert k 0 a p ≃ Unit :=
  ⟨fun _ ↦ (), fun _ ↦ .root, fun | .root => rfl, fun _ ↦ rfl⟩

/-- Recursive splitting of `KRegTreeVert k (s + 1) a p` into the root and child subtrees. -/
def kRegTreeVertSuccEquiv {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a : Fin n)
    (p : Option (Fin n)) : KRegTreeVert k (s + 1) a p ≃
      Unit ⊕ (Σ c : Fin n, Fin (k a c - if p = some c then 1 else 0) ×
        KRegTreeVert k s c (some a)) :=
  ⟨fun | .root => .inl () | .child c idx sub => .inr ⟨c, idx, sub⟩,
   fun | .inl () => .root | .inr ⟨c, idx, sub⟩ => .child c idx sub,
   fun | .root => rfl | .child _ _ _ => rfl,
   fun | .inl () => rfl | .inr ⟨_, _, _⟩ => rfl⟩

instance instDecidableEqKRegTreeVert {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p}, DecidableEq (KRegTreeVert k s a p)
  | 0, a, p => (kRegTreeVertZeroEquiv k a p).decidableEq
  | s + 1, a, p =>
      let _ : ∀ c, DecidableEq (KRegTreeVert k s c (some a)) :=
        fun c ↦ @instDecidableEqKRegTreeVert n k s c (some a)
      (kRegTreeVertSuccEquiv k s a p).decidableEq

instance instFintypeKRegTreeVert {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p}, Fintype (KRegTreeVert k s a p)
  | 0, a, p => Fintype.ofEquiv Unit (kRegTreeVertZeroEquiv k a p).symm
  | s + 1, a, p =>
      let _ : ∀ c, Fintype (KRegTreeVert k s c (some a)) :=
        fun c ↦ @instFintypeKRegTreeVert n k s c (some a)
      Fintype.ofEquiv _ (kRegTreeVertSuccEquiv k s a p).symm

/-- Class label of a vertex in `KRegTreeVert`. -/
def kRegVertCls {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p}, KRegTreeVert k s a p → Fin n
  | _, a, _, .root => a
  | _, _, _, .child _ _ sub => kRegVertCls sub

/-- Depth (distance from `.root`) of a vertex in `KRegTreeVert`. -/
def kRegVertDepth {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p}, KRegTreeVert k s a p → ℕ
  | _, _, _, .root => 0
  | _, _, _, .child _ _ sub => kRegVertDepth sub + 1

/-- Every vertex of `KRegTreeVert k s a p` has depth at most `s`. -/
theorem kRegVertDepth_le {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} (v : KRegTreeVert k s a p), kRegVertDepth v ≤ s
  | _, _, _, .root => Nat.zero_le _
  | _, _, _, .child _ _ sub => Nat.succ_le_succ (kRegVertDepth_le sub)

/-- Parent class of a vertex in `KRegTreeVert` (`none` only at the root of `RootTreeVert`). -/
def kRegVertParentCls {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p}, KRegTreeVert k s a p → Option (Fin n)
  | _, _, p, .root => p
  | _, _, _, .child _ _ sub => kRegVertParentCls sub

/-- Boundary (generation $s$) of `KRegTreeVert k s a p`. -/
def kRegVertBoundary {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a : Fin n)
    (p : Option (Fin n)) : Finset (KRegTreeVert k s a p) :=
  Finset.univ.filter fun v ↦ kRegVertDepth v = s

/-- Membership characterization for `kRegVertBoundary`. -/
@[simp] theorem mem_kRegVertBoundary {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {s : ℕ} {a : Fin n}
    {p : Option (Fin n)} {v : KRegTreeVert k s a p} :
    v ∈ kRegVertBoundary k s a p ↔ kRegVertDepth v = s := by
  simp [kRegVertBoundary]

/-- Class label of a vertex in `SubtreeVert`. -/
abbrev subtreeCls {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {s : ℕ} {a b : Fin n} :
    SubtreeVert k s a b → Fin n := kRegVertCls
/-- Depth of a vertex in `SubtreeVert`. -/
abbrev subtreeDepth {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {s : ℕ} {a b : Fin n} :
    SubtreeVert k s a b → ℕ := kRegVertDepth
/-- Boundary (generation $s$) of `SubtreeVert k s a b`. -/
abbrev subtreeBoundary {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a b : Fin n) :
    Finset (SubtreeVert k s a b) := kRegVertBoundary k s a (some b)
/-- Class label of a vertex in `RootTreeVert`. -/
abbrev rootTreeCls {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {t : ℕ} {a : Fin n} :
    RootTreeVert k t a → Fin n := kRegVertCls
/-- Depth of a vertex in `RootTreeVert`. -/
abbrev rootTreeDepth {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {t : ℕ} {a : Fin n} :
    RootTreeVert k t a → ℕ := kRegVertDepth
/-- Boundary (generation $t$) of `RootTreeVert k t a`. -/
abbrev rootTreeBoundary {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a : Fin n) :
    Finset (RootTreeVert k t a) := kRegVertBoundary k t a none
/-- Class label of a vertex in `EdgeTreeVert`. -/
def edgeTreeCls {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {t : ℕ} {a b : Fin n} :
    EdgeTreeVert k t a b → Fin n := Sum.elim subtreeCls subtreeCls
/-- Depth (distance to the root edge) of a vertex in `EdgeTreeVert`. -/
def edgeTreeDepth {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {t : ℕ} {a b : Fin n} :
    EdgeTreeVert k t a b → ℕ := Sum.elim subtreeDepth subtreeDepth
/-- Boundary (distance $t$ from the root edge) of `EdgeTreeVert k t a b`. -/
def edgeTreeBoundary {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a b : Fin n) :
    Finset (EdgeTreeVert k t a b) := Finset.univ.filter fun v ↦ edgeTreeDepth v = t

/-- Membership characterization for `edgeTreeBoundary`. -/
@[simp] theorem mem_edgeTreeBoundary {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {t : ℕ} {a b : Fin n}
    {v : EdgeTreeVert k t a b} :
    v ∈ edgeTreeBoundary k t a b ↔ edgeTreeDepth v = t := by
  simp [edgeTreeBoundary]

/-- Adjacency relation on `KRegTreeVert k s a p`. -/
inductive KRegTreeVertAdj {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p}, KRegTreeVert k s a p → KRegTreeVert k s a p → Prop
  | root_child {s a p c idx} : KRegTreeVertAdj (.root (s := s + 1) (a := a) (p := p))
      (.child c idx .root)
  | child_root {s a p c idx} : KRegTreeVertAdj (.child c idx .root)
      (.root (s := s + 1) (a := a) (p := p))
  | child_step {s a p c idx u v} : KRegTreeVertAdj u v →
      KRegTreeVertAdj (.child (s := s) (a := a) (p := p) c idx u) (.child c idx v)

/-- Symmetry of `KRegTreeVertAdj`. -/
theorem kRegTreeVertAdj_symm {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {s : ℕ} {a : Fin n}
    {p : Option (Fin n)} {u v : KRegTreeVert k s a p} (h : KRegTreeVertAdj u v) :
    KRegTreeVertAdj v u := by
  induction h with
  | root_child => exact .child_root
  | child_root => exact .root_child
  | child_step _ ih => exact .child_step ih

/-- Irreflexivity of `KRegTreeVertAdj`. -/
theorem kRegTreeVertAdj_irrefl {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} (u : KRegTreeVert k s a p), ¬ KRegTreeVertAdj u u
  | _, _, _, .root, h => by cases h
  | _, _, _, .child _ _ sub, h => by
      cases h with | child_step h' => exact kRegTreeVertAdj_irrefl sub h'

/-- Unified graph structure on `KRegTreeVert k s a p`. -/
def kRegTreeVertGraph {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a : Fin n)
    (p : Option (Fin n)) : SimpleGraph (KRegTreeVert k s a p) where
  Adj := KRegTreeVertAdj
  symm := ⟨fun _ _ h ↦ kRegTreeVertAdj_symm h⟩
  loopless := ⟨fun u h ↦ kRegTreeVertAdj_irrefl u h⟩

/-- Graph structure on the finite $\mathbf{k}$-regular subtree $T_a^{(b)}(\mathbf{k}, s)$. -/
abbrev kRegSubtreeGraph {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a b : Fin n) :
    SimpleGraph (SubtreeVert k s a b) := kRegTreeVertGraph k s a (some b)

/-- Graph structure on the finite $\mathbf{k}$-regular tree $T_a(\mathbf{k}, t)$. -/
abbrev kRegTreeGraph {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a : Fin n) :
    SimpleGraph (RootTreeVert k t a) := kRegTreeVertGraph k t a none

/-- Adjacency relation on `EdgeTreeVert k t a b`. -/
inductive KRegEdgeTreeAdj {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {t : ℕ} {a b : Fin n} :
    EdgeTreeVert k t a b → EdgeTreeVert k t a b → Prop
  | left_right : KRegEdgeTreeAdj (.inl .root) (.inr .root)
  | right_left : KRegEdgeTreeAdj (.inr .root) (.inl .root)
  | left_step {u v} : KRegTreeVertAdj u v → KRegEdgeTreeAdj (.inl u) (.inl v)
  | right_step {u v} : KRegTreeVertAdj u v → KRegEdgeTreeAdj (.inr u) (.inr v)

/-- Graph structure on the edge-rooted $\mathbf{k}$-regular tree $T_{a, b}(\mathbf{k}, t)$. -/
def kRegEdgeTreeGraph {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a b : Fin n) :
    SimpleGraph (EdgeTreeVert k t a b) where
  Adj := KRegEdgeTreeAdj
  symm := ⟨fun _ _ h ↦ by
    cases h with
    | left_right => exact .right_left
    | right_left => exact .left_right
    | left_step h' => exact .left_step (kRegTreeVertAdj_symm h')
    | right_step h' => exact .right_step (kRegTreeVertAdj_symm h')⟩
  loopless := ⟨fun u h ↦ by
    cases h with
    | left_step h' => exact kRegTreeVertAdj_irrefl _ h'
    | right_step h' => exact kRegTreeVertAdj_irrefl _ h'⟩

/-- Swap isomorphism between `kRegEdgeTreeGraph k t a b` and `kRegEdgeTreeGraph k t b a`. -/
def kRegEdgeTreeGraph_swap {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a b : Fin n) :
    kRegEdgeTreeGraph k t a b ≃g kRegEdgeTreeGraph k t b a where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    intro u v
    change KRegEdgeTreeAdj (Equiv.sumComm _ _ u) (Equiv.sumComm _ _ v) ↔ KRegEdgeTreeAdj u v
    rcases u with x | x <;> rcases v with y | y
    · exact ⟨fun h ↦ by cases h with | right_step h' => exact .left_step h',
        fun h ↦ by cases h with | left_step h' => exact .right_step h'⟩
    · exact ⟨fun h ↦ by cases h with | right_left => exact .left_right,
        fun h ↦ by cases h with | left_right => exact .right_left⟩
    · exact ⟨fun h ↦ by cases h with | left_right => exact .right_left,
        fun h ↦ by cases h with | right_left => exact .left_right⟩
    · exact ⟨fun h ↦ by cases h with | left_step h' => exact .right_step h',
        fun h ↦ by cases h with | right_step h' => exact .left_step h'⟩

private lemma isTree_and_dist_of_depth {W : Type*} (G : SimpleGraph W) (r : W) (depth : W → ℕ)
    (h0 : ∀ v, depth v = 0 ↔ v = r)
    (hstep : ∀ u v, G.Adj u v → depth v = depth u + 1 ∨ depth u = depth v + 1)
    (hpar : ∀ v, 0 < depth v → ∃ u, G.Adj u v ∧ depth u + 1 = depth v)
    (huniq : ∀ v u₁ u₂, G.Adj v u₁ → G.Adj v u₂ → depth u₁ + 1 = depth v →
      depth u₂ + 1 = depth v → u₁ = u₂) :
    G.IsTree ∧ ∀ v, G.dist r v = depth v := by
  classical
  have hpath : ∀ d : ℕ, ∀ v : W, depth v = d → ∃ p : G.Walk r v, p.IsPath ∧ p.length = d := by
    intro d; induction d with
    | zero => intro v hv; obtain rfl := (h0 v).mp hv; exact ⟨.nil, .nil, rfl⟩
    | succ d ih =>
      intro v hv
      obtain ⟨u, huv, hdu⟩ := hpar v (by omega)
      obtain ⟨p, hp, hplen⟩ := ih u (by omega)
      have hv_not : v ∉ p.support := fun hm ↦ by
        have hle : ∀ {x y} (q : G.Walk x y), ∀ z ∈ q.support, depth z ≤ depth x + q.length := by
          intro x y q; induction q with
          | nil =>
            intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; omega
          | @cons a b c hab q' ihq =>
            intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · simp
            · have := ihq z hz'; have := hstep a b hab; simp only [Walk.length_cons]; omega
        have := hle p v hm; have hr0 := (h0 r).mpr rfl; omega
      exact ⟨p.concat huv, hp.concat hv_not huv, by rw [Walk.length_concat, hplen]⟩
  have hconn : G.Connected := by
    have _ : Nonempty W := ⟨r⟩
    have hr : ∀ v, G.Reachable r v := fun v ↦ by
      obtain ⟨p, _, _⟩ := hpath (depth v) v rfl; exact ⟨p⟩
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  have hacyc : G.IsAcyclic := by
    intro v c hc
    obtain ⟨m, hm_fin, hmax⟩ := Finset.exists_max_image c.support.toFinset depth
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hm : m ∈ c.support := List.mem_toFinset.mp hm_fin
    let c' := c.rotate m hm
    have hc' : c'.IsCycle := hc.rotate hm
    have hmem : ∀ z ∈ c'.support, depth z ≤ depth m := fun z hz ↦
      hmax z (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm).mp hz))
    have hsnd_mem : c'.snd ∈ c'.support := by
      cases h : c' with
      | nil => exact absurd h (by simp [hc'.not_nil])
      | cons _ _ => simp [Walk.snd]
    have hpen_mem : c'.penultimate ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
    have h1 := hstep m c'.snd (c'.adj_snd hc'.not_nil)
    have h2 := hstep m c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
    have hs1 := hmem _ hsnd_mem; have hs2 := hmem _ hpen_mem
    exact hc'.snd_ne_penultimate
      (huniq m c'.snd c'.penultimate (c'.adj_snd hc'.not_nil)
        (c'.adj_penultimate hc'.not_nil).symm (by omega) (by omega))
  have htree : G.IsTree := ⟨hconn, hacyc⟩
  refine ⟨htree, fun v ↦ ?_⟩
  obtain ⟨p, hp, hplen⟩ := hpath (depth v) v rfl
  exact (isTree_length_eq_dist htree hp).symm.trans hplen

private lemma kRegTreeVertAdj_depth {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {s : ℕ} {a : Fin n}
    {p : Option (Fin n)} {u v : KRegTreeVert k s a p} (h : KRegTreeVertAdj u v) :
    kRegVertDepth v = kRegVertDepth u + 1 ∨ kRegVertDepth u = kRegVertDepth v + 1 := by
  induction h with
  | root_child => left; rfl
  | child_root => right; rfl
  | child_step _ ih => simp only [kRegVertDepth]; omega

private lemma kRegTreeVertAdj_parent_exists {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} (v : KRegTreeVert k s a p), 0 < kRegVertDepth v →
      ∃ u, KRegTreeVertAdj u v ∧ kRegVertDepth u + 1 = kRegVertDepth v
  | _, _, _, .root, h => absurd h (lt_irrefl 0)
  | _, _, _, .child _ _ .root, _ => ⟨.root, .root_child, rfl⟩
  | _, _, _, .child c idx (.child d j sub), _ => by
      obtain ⟨u, hu, hd⟩ := kRegTreeVertAdj_parent_exists (.child d j sub) (Nat.succ_pos _)
      exact ⟨.child c idx u, .child_step hu, by simp [kRegVertDepth, hd]⟩

private lemma kRegTreeVertAdj_parent_unique {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} (v u₁ u₂ : KRegTreeVert k s a p), KRegTreeVertAdj v u₁ → KRegTreeVertAdj v u₂ →
      kRegVertDepth u₁ + 1 = kRegVertDepth v → kRegVertDepth u₂ + 1 = kRegVertDepth v → u₁ = u₂
  | _, _, _, _, _, _, .root_child, _, h1, _ => by simp [kRegVertDepth] at h1
  | _, _, _, _, _, _, .child_root, .child_root, _, _ => rfl
  | _, _, _, _, _, _, .child_root, .child_step _, _, h2 => by simp [kRegVertDepth] at h2
  | _, _, _, _, _, _, .child_step _, .child_root, h1, _ => by simp [kRegVertDepth] at h1
  | _, _, _, _, _, _, .child_step h1, .child_step h2, hd1, hd2 => by
      simp only [kRegVertDepth] at hd1 hd2
      exact congrArg _ (kRegTreeVertAdj_parent_unique _ _ _ h1 h2 (by omega) (by omega))

private lemma kRegTreeVertGraph_tree_and_dist {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ)
    (a : Fin n) (p : Option (Fin n)) :
    (kRegTreeVertGraph k s a p).IsTree ∧
      ∀ v : KRegTreeVert k s a p, (kRegTreeVertGraph k s a p).dist .root v = kRegVertDepth v :=
  isTree_and_dist_of_depth (kRegTreeVertGraph k s a p) .root kRegVertDepth
    (fun v ↦ by cases v <;> simp [kRegVertDepth]) (fun _ _ h ↦ kRegTreeVertAdj_depth h)
    (fun v hv ↦ kRegTreeVertAdj_parent_exists v hv)
    (fun v u₁ u₂ h1 h2 hd1 hd2 ↦ kRegTreeVertAdj_parent_unique v u₁ u₂ h1 h2 hd1 hd2)

/-- Every unified finite $\mathbf{k}$-regular tree `kRegTreeVertGraph k s a p` is a tree. -/
theorem kRegTreeVertGraph_isTree {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a : Fin n)
    (p : Option (Fin n)) : (kRegTreeVertGraph k s a p).IsTree :=
  (kRegTreeVertGraph_tree_and_dist k s a p).1

/-- Distance from `.root` in `kRegTreeVertGraph k s a p` equals `kRegVertDepth`. -/
theorem kRegTreeVertGraph_dist_root {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a : Fin n)
    (p : Option (Fin n)) (v : KRegTreeVert k s a p) :
    (kRegTreeVertGraph k s a p).dist .root v = kRegVertDepth v :=
  (kRegTreeVertGraph_tree_and_dist k s a p).2 v

/-- Every finite $\mathbf{k}$-regular subtree `kRegSubtreeGraph k s a b` is a tree. -/
theorem kRegSubtreeGraph_isTree {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a b : Fin n) :
    (kRegSubtreeGraph k s a b).IsTree := kRegTreeVertGraph_isTree k s a (some b)

/-- Distance from `.root` in `kRegSubtreeGraph k s a b` equals `subtreeDepth`. -/
theorem kRegSubtreeGraph_dist_root {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a b : Fin n)
    (v : SubtreeVert k s a b) : (kRegSubtreeGraph k s a b).dist .root v = subtreeDepth v :=
  kRegTreeVertGraph_dist_root k s a (some b) v

/-- Every finite $\mathbf{k}$-regular tree `kRegTreeGraph k t a` is a tree. -/
theorem kRegTreeGraph_isTree {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a : Fin n) :
    (kRegTreeGraph k t a).IsTree := kRegTreeVertGraph_isTree k t a none

/-- Distance from `.root` in `kRegTreeGraph k t a` equals `rootTreeDepth`. -/
theorem kRegTreeGraph_dist_root {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a : Fin n)
    (v : RootTreeVert k t a) : (kRegTreeGraph k t a).dist .root v = rootTreeDepth v :=
  kRegTreeVertGraph_dist_root k t a none v

private lemma kRegEdgeTreeGraph_tree_and_dist {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ)
    (a b : Fin n) :
    (kRegEdgeTreeGraph k t a b).IsTree ∧
      ∀ v : EdgeTreeVert k t a b, (kRegEdgeTreeGraph k t a b).dist (.inl .root) v =
        Sum.elim subtreeDepth (fun x ↦ subtreeDepth x + 1) v :=
  isTree_and_dist_of_depth (kRegEdgeTreeGraph k t a b) (.inl .root)
    (Sum.elim subtreeDepth (fun x ↦ subtreeDepth x + 1))
    (fun v ↦ by
      rcases v with x | y
      · cases x <;> simp [kRegVertDepth]
      · simp)
    (fun _ _ h ↦ by
      cases h with
      | left_right => left; rfl
      | right_left => right; rfl
      | left_step h' => exact kRegTreeVertAdj_depth h'
      | right_step h' =>
        have := kRegTreeVertAdj_depth h'
        simp only [Sum.elim_inr, subtreeDepth]; omega)
    (fun v hv ↦ by
      rcases v with x | y
      · obtain ⟨u, hu, hd⟩ := kRegTreeVertAdj_parent_exists x hv
        exact ⟨.inl u, .left_step hu, hd⟩
      · cases y with
        | root => exact ⟨.inl .root, .left_right, rfl⟩
        | child c idx sub =>
          obtain ⟨u, hu, hd⟩ :=
            kRegTreeVertAdj_parent_exists (.child c idx sub) (Nat.succ_pos _)
          exact ⟨.inr u, .right_step hu, by simp [hd]⟩)
    (fun v u₁ u₂ h1 h2 hd1 hd2 ↦ by
      cases h1 with
      | left_right => simp [kRegVertDepth] at hd1
      | right_left =>
        cases h2 with
        | right_left => rfl
        | right_step _ => simp [kRegVertDepth] at hd2
      | left_step h1' =>
        cases h2 with
        | left_right => simp [kRegVertDepth] at hd2
        | left_step h2' =>
          exact congrArg Sum.inl (kRegTreeVertAdj_parent_unique _ _ _ h1' h2' hd1 hd2)
      | right_step h1' =>
        cases h2 with
        | right_left => simp [kRegVertDepth] at hd1
        | right_step h2' =>
          simp only [Sum.elim_inr, subtreeDepth] at hd1 hd2
          exact congrArg Sum.inr
            (kRegTreeVertAdj_parent_unique _ _ _ h1' h2' (by omega) (by omega)))

/-- Every edge-rooted $\mathbf{k}$-regular tree `kRegEdgeTreeGraph k t a b` is a tree. -/
theorem kRegEdgeTreeGraph_isTree {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a b : Fin n) :
    (kRegEdgeTreeGraph k t a b).IsTree := (kRegEdgeTreeGraph_tree_and_dist k t a b).1

/-- Distance from the left root `.inl .root` in `kRegEdgeTreeGraph k t a b`. -/
theorem kRegEdgeTreeGraph_dist_left {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a b : Fin n)
    (v : EdgeTreeVert k t a b) :
    (kRegEdgeTreeGraph k t a b).dist (.inl .root) v =
      Sum.elim subtreeDepth (fun x ↦ subtreeDepth x + 1) v :=
  (kRegEdgeTreeGraph_tree_and_dist k t a b).2 v

/-- Distance from the right root `.inr .root` in `kRegEdgeTreeGraph k t a b`. -/
theorem kRegEdgeTreeGraph_dist_right {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (t : ℕ) (a b : Fin n)
    (v : EdgeTreeVert k t a b) :
    (kRegEdgeTreeGraph k t a b).dist (.inr .root) v =
      Sum.elim (fun x ↦ subtreeDepth x + 1) subtreeDepth v := by
  let e := kRegEdgeTreeGraph_swap k t a b
  rw [← e.dist_eq (.inr .root) v]
  have h1 := kRegEdgeTreeGraph_dist_left k t b a (e v)
  rcases v with x | y
  · simpa [e, kRegEdgeTreeGraph_swap] using h1
  · simpa [e, kRegEdgeTreeGraph_swap] using h1

/-- Perturbed external field on `KRegTreeVert k s a p` (`Draft2.tex` Eq.
`perturbed hamiltonian`). -/
def kRegPerturbedField {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (h : Fin n → ℝ)
    (hStar : EdgeIdx k → ℝ) {s : ℕ} {a : Fin n} {p : Option (Fin n)}
    (v : KRegTreeVert k s a p) : ℝ :=
  h (kRegVertCls v) + if kRegVertDepth v = s then
    match kRegVertParentCls v with
    | some b => if hc : k (kRegVertCls v) b ≠ 0 then hStar ⟨(kRegVertCls v, b), hc⟩ else 0
    | none => 0
  else 0

/-- Every vertex in `SubtreeVert k s a b` (with `k a b ≠ 0` and symmetric support of `k`) has a
parent class `b'` with `k (kRegVertCls v) b' ≠ 0`. -/
theorem kRegVert_parent_nonzero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) :
    ∀ {s a b}, k a b ≠ 0 → (v : SubtreeVert k s a b) →
      ∃ b', kRegVertParentCls v = some b' ∧ k (kRegVertCls v) b' ≠ 0
  | _, _, b, hab, .root => ⟨b, rfl, hab⟩
  | _, a, _, _, .child c idx sub =>
      kRegVert_parent_nonzero hsym ((hsym a c).mp (by have := idx.2; omega)) sub

private lemma kReg_child_subtree_mem {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ) (a : Fin n)
    (p : Option (Fin n)) (c : Fin n) (idx : Fin (k a c - if p = some c then 1 else 0))
    (y : KRegTreeVert k (s + 1) a p) :
    let T := kRegTreeVertGraph k (s + 1) a p
    y ∈ treeSubtreeVerts T .root (.child c idx .root) ↔
      ∃ x : SubtreeVert k s c a, y = .child c idx x := by
  let T := kRegTreeVertGraph k (s + 1) a p
  have hT : T.IsTree := kRegTreeVertGraph_isTree k (s + 1) a p
  have hdist : ∀ v, T.dist .root v = kRegVertDepth v := kRegTreeVertGraph_dist_root k (s + 1) a p
  have hmem : ∀ (c' : Fin n) (idx' : Fin (k a c' - if p = some c' then 1 else 0))
      (x : SubtreeVert k s c' a),
      KRegTreeVert.child (s := s) (a := a) (p := p) c' idx' x ∈
        treeSubtreeVerts T .root (.child c' idx' .root) := fun c' idx' x ↦ by
    let hf : kRegSubtreeGraph k s c' a →g T :=
      ⟨KRegTreeVert.child c' idx', fun h ↦ KRegTreeVertAdj.child_step h⟩
    have hle : T.dist (.child c' idx' .root) (.child c' idx' x) ≤ kRegVertDepth x := by
      change T.dist (.child c' idx' .root) (.child c' idx' x) ≤ subtreeDepth x
      rw [← kRegSubtreeGraph_dist_root k s c' a x]
      obtain ⟨q, hq⟩ :=
        (kRegSubtreeGraph_isTree k s c' a).connected.exists_walk_length_eq_dist .root x
      exact (T.dist_le (q.map hf)).trans_eq (by rw [Walk.length_map, hq])
    have htri := hT.connected.dist_triangle (u := .root)
      (v := .child c' idx' .root) (w := .child c' idx' x)
    rw [mem_treeSubtreeVerts, hdist, hdist]
    rw [hdist, hdist] at htri
    simp only [kRegVertDepth] at htri ⊢; omega
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ hmem c idx x⟩
  cases y with
  | root =>
      have h0 := mem_treeSubtreeVerts.mp hy
      rw [T.dist_self, hdist] at h0; simp only [kRegVertDepth] at h0; omega
  | child c' idx' sub' =>
      have hch : ∀ (d : Fin n) (j : Fin (k a d - if p = some d then 1 else 0)),
          KRegTreeVert.child (s := s) (a := a) (p := p) d j .root ∈ treeChildren T .root .root :=
        fun d j ↦ mem_treeChildren.mpr ⟨KRegTreeVertAdj.root_child, by
          rw [hdist, hdist]; rfl⟩
      have heq : (KRegTreeVert.child (s := s) (a := a) (p := p) c' idx' .root) =
          .child c idx .root := by
        by_contra hne
        exact Finset.disjoint_left.mp (treeSubtreeVerts_children_disjoint hT (hch c' idx')
          (hch c idx) hne) (hmem c' idx' sub') hy
      cases heq; exact ⟨sub', rfl⟩

private lemma kReg_root_step_recursion {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) (hStar : EdgeIdx k → ℝ)
    (s : ℕ) (a : Fin n) (p : Option (Fin n))
    (ih : ∀ {c : Fin n} (hc : k c a ≠ 0),
      Real.artanh (isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s c a) β)
        (kRegPerturbedField k h hStar) (isingSpinProd {.root})) =
        bpIterReal k β h (fun e ↦ (hStar e : EReal)) s ⟨(c, a), hc⟩) :
    Real.artanh (isingExpect 1 (graphCouplingMatrix kRegVertCls (kRegTreeVertGraph k (s + 1) a p) β)
      (kRegPerturbedField k h hStar) (isingSpinProd {.root})) =
      h a + ∑ c : Fin n, if hc : k c a ≠ 0 then
        ((k a c - if p = some c then 1 else 0 : ℕ) : ℝ) *
          cavityF (β a c) (bpIterReal k β h (fun e ↦ (hStar e : EReal)) s ⟨(c, a), hc⟩)
      else 0 := by
  let T := kRegTreeVertGraph k (s + 1) a p
  have hT : T.IsTree := kRegTreeVertGraph_isTree k (s + 1) a p
  have hdist : ∀ v, T.dist .root v = kRegVertDepth v := kRegTreeVertGraph_dist_root k (s + 1) a p
  have hrec := general_tree_recursion hT
    (fun x y hna ↦ graphCouplingMatrix_of_not_adj kRegVertCls T β hna)
    (graphCouplingMatrix_symm kRegVertCls T hβsym) (kRegPerturbedField k h hStar) .root .root
  have huniv : treeSubtreeVerts T .root .root = Finset.univ :=
    treeSubtreeVerts_self_eq_univ T .root
  have hroot_eq : isingExpect 1 (subMat (graphCouplingMatrix kRegVertCls T β)
        (treeSubtreeVerts T .root .root)) (subFld (kRegPerturbedField k h hStar) _)
        (isingSpinProd {⟨.root, self_mem_treeSubtreeVerts T .root .root⟩}) =
      isingExpect 1 (graphCouplingMatrix kRegVertCls T β) (kRegPerturbedField k h hStar)
        (isingSpinProd {.root}) := by
    rw [← isingPinnedExpect_empty _ _ true, ← isingPinnedExpect_empty _ _ true]
    exact isingPinnedExpect_equiv (Equiv.subtypeUnivEquiv fun x ↦ huniv.symm ▸ Finset.mem_univ x)
      true (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp) (fun σ ↦ by simp)
  rw [← hroot_eq, hrec, show kRegPerturbedField k h hStar (.root : KRegTreeVert k (s + 1) a p) =
    h a from by simp [kRegPerturbedField, kRegVertCls, kRegVertDepth]]
  congr 1
  let eCh : (Σ c : Fin n, Fin (k a c - if p = some c then 1 else 0)) ≃
      treeChildren T .root .root :=
    Equiv.ofBijective (fun q ↦ ⟨.child q.1 q.2 .root, mem_treeChildren.mpr
      ⟨KRegTreeVertAdj.root_child, by rw [hdist, hdist]; rfl⟩⟩)
      ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases Subtype.mk.inj h; rfl,
       fun ⟨u, hu⟩ ↦ by
         obtain ⟨hadj, _⟩ := mem_treeChildren.mp hu
         change KRegTreeVertAdj .root u at hadj
         cases hadj with | root_child => exact ⟨⟨_, _⟩, rfl⟩⟩
  rw [← Finset.sum_coe_sort (treeChildren T .root .root), ← Equiv.sum_comp eCh,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : k c a ≠ 0
  · rw [dite_eq_left hc]
    have hterm : ∀ idx : Fin (k a c - if p = some c then 1 else 0),
        cavityF (graphCouplingMatrix kRegVertCls T β .root (.child c idx .root))
          (Real.artanh (isingExpect 1 (subMat (graphCouplingMatrix kRegVertCls T β)
            (treeSubtreeVerts T .root (.child c idx .root)))
            (subFld (kRegPerturbedField k h hStar) _)
            (isingSpinProd {⟨.child c idx .root, self_mem_treeSubtreeVerts T .root _⟩}))) =
        cavityF (β a c) (bpIterReal k β h (fun e ↦ (hStar e : EReal)) s ⟨(c, a), hc⟩) := by
      intro idx
      rw [graphCouplingMatrix_of_adj kRegVertCls T β KRegTreeVertAdj.root_child]
      let eSub : SubtreeVert k s c a ≃ treeSubtreeVerts T .root (.child c idx .root) :=
        Equiv.ofBijective
          (fun x ↦ ⟨.child c idx x, (kReg_child_subtree_mem k s a p c idx _).mpr ⟨x, rfl⟩⟩)
          ⟨fun _ _ h ↦ by cases Subtype.mk.inj h; rfl,
           fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx⟩ := (kReg_child_subtree_mem k s a p c idx y).mp hy
                            exact ⟨x, Subtype.ext hx.symm⟩⟩
      have hiso_exp : isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s c a) β)
          (kRegPerturbedField k h hStar) (isingSpinProd {.root}) =
          isingExpect 1 (subMat (graphCouplingMatrix kRegVertCls T β)
            (treeSubtreeVerts T .root (.child c idx .root)))
            (subFld (kRegPerturbedField k h hStar) _)
            (isingSpinProd {⟨.child c idx .root, self_mem_treeSubtreeVerts T .root _⟩}) := by
        rw [← isingPinnedExpect_empty _ _ true, ← isingPinnedExpect_empty _ _ true]
        refine isingPinnedExpect_equiv eSub true (fun x y ↦ ?_) (fun x ↦ ?_)
          (fun _ ↦ by simp)
          (fun σ ↦ by simp only [isingSpinProd_singleton, Function.comp_apply]; rfl)
        · change graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s c a) β x y =
            graphCouplingMatrix kRegVertCls T β (.child c idx x) (.child c idx y)
          by_cases hxy : (kRegSubtreeGraph k s c a).Adj x y
          · rw [graphCouplingMatrix_of_adj _ _ β hxy,
              graphCouplingMatrix_of_adj kRegVertCls T β (KRegTreeVertAdj.child_step hxy)]; rfl
          · rw [graphCouplingMatrix_of_not_adj _ _ β hxy,
              graphCouplingMatrix_of_not_adj kRegVertCls T β
                (fun h' ↦ hxy (by cases h'; assumption))]
        · change kRegPerturbedField k h hStar x =
            kRegPerturbedField k h hStar (.child (s := s) (a := a) (p := p) c idx x)
          dsimp only [kRegPerturbedField, kRegVertCls, kRegVertDepth, kRegVertParentCls]
          simp only [Nat.add_right_cancel_iff]; rfl
      rw [← hiso_exp, ih hc]; rfl
    trans (∑ _idx : Fin (k a c - if p = some c then 1 else 0),
        cavityF (β a c) (bpIterReal k β h (fun e ↦ (hStar e : EReal)) s ⟨(c, a), hc⟩))
    · exact Finset.sum_congr rfl fun idx _ ↦ hterm idx
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [dite_eq_right hc]
    have h0 : k a c = 0 := by have := (hsym a c).not.mpr hc; push Not at this; exact this
    have _ : IsEmpty (Fin (k a c - if p = some c then 1 else 0)) := ⟨fun i ↦ by have := i.2; omega⟩
    simp [Finset.univ_eq_empty]

/-- Subtree cavity recursion with finite boundary fields (`Draft2.tex` Eq.
`\label{recursion_regular_trees}`): the cavity field `artanh(m_root)` on $T_a^{(b)}(s)$ with
finite boundary fields `hStar` satisfies `bpIterReal`. -/
theorem kRegSubtree_recursion_finite {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) (hStar : EdgeIdx k → ℝ) :
    ∀ (s : ℕ) {a b : Fin n} (hab : k a b ≠ 0),
      Real.artanh (isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) β)
        (kRegPerturbedField k h hStar) (isingSpinProd {.root})) =
        bpIterReal k β h (fun e ↦ (hStar e : EReal)) s ⟨(a, b), hab⟩
  | 0, a, b, hab => by
      let T := kRegSubtreeGraph k 0 a b
      have hT : T.IsTree := kRegSubtreeGraph_isTree k 0 a b
      have hleaf : treeChildren T .root .root = ∅ := by
        ext x; cases x; simp only [mem_treeChildren, Finset.notMem_empty, iff_false, not_and]
        intro h; cases h
      have hrec := general_tree_recursion_leaf hT
        (fun x y hna ↦ graphCouplingMatrix_of_not_adj subtreeCls T β hna)
        (graphCouplingMatrix_symm subtreeCls T hβsym) (kRegPerturbedField k h hStar) hleaf
      have huniv : treeSubtreeVerts T .root .root = Finset.univ :=
        treeSubtreeVerts_self_eq_univ T .root
      have heq : isingExpect 1 (subMat (graphCouplingMatrix subtreeCls T β)
            (treeSubtreeVerts T .root .root)) (subFld (kRegPerturbedField k h hStar) _)
            (isingSpinProd {⟨.root, self_mem_treeSubtreeVerts T .root .root⟩}) =
          isingExpect 1 (graphCouplingMatrix subtreeCls T β) (kRegPerturbedField k h hStar)
            (isingSpinProd {.root}) := by
        rw [← isingPinnedExpect_empty _ _ true, ← isingPinnedExpect_empty _ _ true]
        exact isingPinnedExpect_equiv
          (Equiv.subtypeUnivEquiv fun x ↦ huniv.symm ▸ Finset.mem_univ x)
          true (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp) (fun σ ↦ by simp)
      rw [← heq, hrec, bpIterReal_coe_zero]
      simp [kRegPerturbedField, kRegVertCls, kRegVertDepth, kRegVertParentCls, hab]
  | s + 1, a, b, hab => by
      rw [kReg_root_step_recursion k hsym β hβsym h hStar s a (some b)
        (fun hc ↦ kRegSubtree_recursion_finite k hsym β hβsym h hStar s hc),
        bpIterReal_coe_succ, bpStep_def]
      congr 1; exact Finset.sum_congr rfl fun c _ ↦ by simp [Option.some.injEq]

/-- Root-tree cavity recursion with finite boundary fields (`Draft2.tex` Eq.
`\label{recursion_regular_trees_root}`): the root cavity field on $T_a(t)$ ($t \ge 1$) equals
`rootCavity` evaluated on the $(t - 1)$-step belief-propagation iterate. -/
theorem kRegTree_recursion_finite {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) (hStar : EdgeIdx k → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (a : Fin n) :
    Real.artanh (isingExpect 1 (graphCouplingMatrix rootTreeCls (kRegTreeGraph k t a) β)
      (kRegPerturbedField k h hStar) (isingSpinProd {.root})) =
      rootCavity k β h (bpIterReal k β h (fun e ↦ (hStar e : EReal)) (t - 1)) a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [kReg_root_step_recursion k hsym β hβsym h hStar m a none
    (fun hc ↦ kRegSubtree_recursion_finite k hsym β hβsym h hStar m hc),
    Nat.add_sub_cancel, rootCavity_def]
  simp

private lemma tendsto_bpIterReal_const {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (bval : Bool) :
    ∀ s : ℕ, 1 ≤ s → ∀ e : EdgeIdx k,
      Tendsto (fun H : ℝ ↦ bpIterReal k β h (fun _ ↦ ((isingSpin bval * H : ℝ) : EReal)) s e)
        atTop (nhds (bpIterReal k β h (fun _ ↦ if bval then ⊤ else ⊥) s e))
  | 0, hs, _ => absurd hs (by omega)
  | 1, _, e => by
      simp_rw [bpIterReal_coe_succ, bpStep_def, bpIterReal_coe_zero]
      rw [bpIterReal_one, bpStepEReal_def]
      refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun c _ ↦ ?_)
      by_cases hc : k c e.1.1 ≠ 0
      · simp only [dite_eq_left hc]; refine Tendsto.const_mul _ ?_
        cases bval with
        | true =>
          have hlim : Tendsto (fun H : ℝ ↦ cavityF (β e.1.1 c) (h c + H)) atTop
              (nhds (β e.1.1 c)) :=
            (tendsto_cavityF_atTop (β e.1.1 c)).comp
              (tendsto_atTop_add_const_left atTop (h c) tendsto_id)
          simpa [isingSpin_true, bpIter_zero, EReal.coe_add_top, cavityFEReal_top] using hlim
        | false =>
          have hlim : Tendsto (fun H : ℝ ↦ cavityF (β e.1.1 c) (h c + -H)) atTop
              (nhds (-β e.1.1 c)) :=
            (tendsto_cavityF_atBot (β e.1.1 c)).comp
              (tendsto_atBot_add_const_left atTop (h c) (tendsto_neg_atTop_atBot.comp tendsto_id))
          have hbot : ((h c : EReal) + ⊥) = ⊥ := EReal.add_bot (h c : EReal)
          simpa [isingSpin_false, bpIter_zero, hbot, cavityFEReal_bot] using hlim
      · simp only [dite_eq_right hc]; exact tendsto_const_nhds
  | s + 2, _, e => by
      simp_rw [bpIterReal_succ_succ, bpStep_def]
      refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun c _ ↦ ?_)
      by_cases hc : k c e.1.1 ≠ 0
      · simp only [dite_eq_left hc]
        have ih := tendsto_bpIterReal_const k β h bval (s + 1) (Nat.succ_pos _) ⟨(c, e.1.1), hc⟩
        exact ((continuous_cavityF _).continuousAt.tendsto.comp ih).const_mul _
      · simp only [dite_eq_right hc]; exact tendsto_const_nhds

private lemma kRegPerturbedField_zero {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (h : Fin n → ℝ)
    {s : ℕ} {a : Fin n} {p : Option (Fin n)} :
    kRegPerturbedField k h (0 : EdgeIdx k → ℝ) =
      (fun v : KRegTreeVert k s a p ↦ h (kRegVertCls v)) := by
  ext v; simp only [kRegPerturbedField, Pi.zero_apply]
  split_ifs <;> cases kRegVertParentCls v <;> simp

/-- Free-BC root magnetization of $T_a^{(b)}(s)$ (`Draft2.tex` Eq.
`\label{recursion_regular_trees}`, `hStar = 0`). -/
theorem kRegSubtree_free_magnetization {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) (s : ℕ) {a b : Fin n} (hab : k a b ≠ 0) :
    graphMagnetization subtreeCls (kRegSubtreeGraph k s a b) β h .root =
      Real.tanh (bpIterReal k β h 0 s ⟨(a, b), hab⟩) := by
  have h1 := kRegSubtree_recursion_finite k hsym β hβsym h 0 s hab
  rw [kRegPerturbedField_zero] at h1
  rw [graphMagnetization_def, ← Real.tanh_artanh (abs_lt.mp (abs_isingExpect_spin_lt_one ..)), h1]
  rfl

/-- Free-BC root magnetization of $T_a(t)$ (`1 ≤ t`, `Draft2.tex` Eq.
`\label{recursion_regular_trees_root}`). -/
theorem kRegTree_free_magnetization {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) (a : Fin n) :
    graphMagnetization rootTreeCls (kRegTreeGraph k t a) β h .root =
      rootMagnetization k β h (bpIterReal k β h 0 (t - 1)) a := by
  have h1 := kRegTree_recursion_finite k hsym β hβsym h 0 ht a
  rw [kRegPerturbedField_zero] at h1
  rw [graphMagnetization_def, rootMagnetization_def,
    ← Real.tanh_artanh (abs_lt.mp (abs_isingExpect_spin_lt_one ..)), h1]; rfl

/-- Pinned `±∞`-BC root magnetization of $T_a^{(b)}(s)$ for `1 ≤ s` (`Draft2.tex` Eq.
`\label{recursion_regular_trees}`). -/
theorem kRegSubtree_pinned_magnetization {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) {s : ℕ} (hs : 1 ≤ s) {a b : Fin n}
    (hab : k a b ≠ 0) (bval : Bool) :
    isingPinnedExpect (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) β)
        (fun v ↦ h (subtreeCls v)) (subtreeBoundary k s a b) bval (isingSpinProd {.root}) =
      Real.tanh (bpIterReal k β h (fun _ ↦ if bval then ⊤ else ⊥) s ⟨(a, b), hab⟩) := by
  have hEq : ∀ H : ℝ,
      isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) β)
        (fun v ↦ h (subtreeCls v) + if v ∈ subtreeBoundary k s a b then isingSpin bval * H else 0)
        (isingSpinProd {.root}) =
      Real.tanh
        (bpIterReal k β h (fun _ ↦ ((isingSpin bval * H : ℝ) : EReal)) s ⟨(a, b), hab⟩) := by
    intro H
    have hf : kRegPerturbedField k h (fun _ ↦ isingSpin bval * H) =
        fun v : SubtreeVert k s a b ↦ h (subtreeCls v) +
          if v ∈ subtreeBoundary k s a b then isingSpin bval * H else 0 := by
      ext v; obtain ⟨b', hp, hnz⟩ := kRegVert_parent_nonzero hsym hab v
      simp [kRegPerturbedField, kRegVertBoundary, hp, hnz]
    have hrec := kRegSubtree_recursion_finite k hsym β hβsym h (fun _ ↦ isingSpin bval * H) s hab
    rw [hf] at hrec; rw [← Real.tanh_artanh (abs_lt.mp (abs_isingExpect_spin_lt_one ..)), hrec]
  have hlim : Tendsto (fun H : ℝ ↦ Real.tanh
        (bpIterReal k β h (fun _ ↦ ((isingSpin bval * H : ℝ) : EReal)) s ⟨(a, b), hab⟩))
      atTop (nhds (Real.tanh (bpIterReal k β h (fun _ ↦ if bval then ⊤ else ⊥) s ⟨(a, b), hab⟩))) :=
    Real.continuous_tanh.continuousAt.tendsto.comp
      (tendsto_bpIterReal_const k β h bval s hs ⟨(a, b), hab⟩)
  exact tendsto_nhds_unique (isingPinnedExpect_eq_limit_atTop _ _ (subtreeBoundary k s a b) bval _)
    (by simp_rw [hEq]; exact hlim)

private lemma kRegTree_pinned_magnetization {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) {t : ℕ} (ht : 2 ≤ t) (a : Fin n)
    (bval : Bool) :
    isingPinnedExpect (graphCouplingMatrix rootTreeCls (kRegTreeGraph k t a) β)
        (fun v ↦ h (rootTreeCls v)) (rootTreeBoundary k t a) bval (isingSpinProd {.root}) =
      rootMagnetization k β h (bpIterReal k β h (fun _ ↦ if bval then ⊤ else ⊥) (t - 1)) a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 1 ≤ 2) ht)
  have hm : 1 ≤ m := by omega
  have hEq : ∀ H : ℝ,
      isingExpect 1 (graphCouplingMatrix rootTreeCls (kRegTreeGraph k (m + 1) a) β)
        (fun v ↦ h (rootTreeCls v) +
          if v ∈ rootTreeBoundary k (m + 1) a then isingSpin bval * H else 0)
        (isingSpinProd {.root}) =
      rootMagnetization k β h
        (bpIterReal k β h (fun _ ↦ ((isingSpin bval * H : ℝ) : EReal)) m) a := by
    intro H
    have hf : kRegPerturbedField k h (fun _ ↦ isingSpin bval * H) =
        fun v : RootTreeVert k (m + 1) a ↦ h (rootTreeCls v) +
          if v ∈ rootTreeBoundary k (m + 1) a then isingSpin bval * H else 0 := by
      ext v; cases v with
      | root => simp [kRegPerturbedField, kRegVertBoundary, kRegVertDepth]
      | child c idx sub =>
          obtain ⟨b', hp, hnz⟩ :=
            kRegVert_parent_nonzero hsym ((hsym a c).mp (by have := idx.2; omega)) sub
          simp [kRegPerturbedField, kRegVertBoundary, kRegVertParentCls, kRegVertCls, hp, hnz]
    have hrec := kRegTree_recursion_finite k hsym β hβsym h
      (fun _ ↦ isingSpin bval * H) (by omega : 1 ≤ m + 1) a
    rw [hf, Nat.add_sub_cancel] at hrec
    rw [rootMagnetization_def,
      ← Real.tanh_artanh (abs_lt.mp (abs_isingExpect_spin_lt_one ..)), hrec]
  refine tendsto_nhds_unique
    (isingPinnedExpect_eq_limit_atTop _ _ (rootTreeBoundary k (m + 1) a) bval _) ?_
  simp_rw [hEq, rootMagnetization_def, rootCavity_def, Nat.add_sub_cancel]
  refine Real.continuous_tanh.continuousAt.tendsto.comp
    (tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun c _ ↦ ?_))
  by_cases hc : k c a ≠ 0
  · simp only [dite_eq_left hc]
    exact ((continuous_cavityF _).continuousAt.tendsto.comp
      (tendsto_bpIterReal_const k β h bval m hm ⟨(c, a), hc⟩)).const_mul _
  · simp only [dite_eq_right hc]; exact tendsto_const_nhds

/-- Plus (`+∞`) pinned root magnetization of $T_a(t)$ (`2 ≤ t`, `Draft2.tex` Eq.
`\label{recursion_regular_trees_root}`). -/
theorem kRegTree_pinned_magnetization_plus {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) {t : ℕ} (ht : 2 ≤ t) (a : Fin n) :
    isingPinnedExpect (graphCouplingMatrix rootTreeCls (kRegTreeGraph k t a) β)
        (fun v ↦ h (rootTreeCls v)) (rootTreeBoundary k t a) true (isingSpinProd {.root}) =
      rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊤) (t - 1)) a :=
  kRegTree_pinned_magnetization k hsym β hβsym h ht a true

/-- Minus (`-∞`) pinned root magnetization of $T_a(t)$ (`2 ≤ t`, `Draft2.tex` Eq.
`\label{recursion_regular_trees_root}`). -/
theorem kRegTree_pinned_magnetization_minus {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) {t : ℕ} (ht : 2 ≤ t) (a : Fin n) :
    isingPinnedExpect (graphCouplingMatrix rootTreeCls (kRegTreeGraph k t a) β)
        (fun v ↦ h (rootTreeCls v)) (rootTreeBoundary k t a) false (isingSpinProd {.root}) =
      rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊥) (t - 1)) a :=
  kRegTree_pinned_magnetization k hsym β hβsym h ht a false

private lemma kRegEdgeTree_twoPointCorr_perturbed {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) (t : ℕ) {a b : Fin n}
    (hab : k a b ≠ 0) (hba : k b a ≠ 0) (H : ℝ) :
    isingExpect 1 (graphCouplingMatrix edgeTreeCls (kRegEdgeTreeGraph k t a b) β)
        (fun v ↦ h (edgeTreeCls v) + if v ∈ edgeTreeBoundary k t a b then H else 0)
        (fun σ ↦ isingSpin (σ (.inl .root)) * isingSpin (σ (.inr .root))) =
      edgeCorrelationLimit k β (bpIterReal k β h (fun _ ↦ (H : EReal)) t) a b hab hba := by
  let T := kRegEdgeTreeGraph k t a b
  let hP : EdgeTreeVert k t a b → ℝ := fun v ↦
    h (edgeTreeCls v) + if v ∈ edgeTreeBoundary k t a b then H else 0
  have hT : T.IsTree := kRegEdgeTreeGraph_isTree k t a b
  have hdistL := kRegEdgeTreeGraph_dist_left k t a b
  have hdistR := kRegEdgeTreeGraph_dist_right k t a b
  have hLmem : ∀ v, v ∈ treeSplitLeft T (.inl .root) (.inr .root) ↔ ∃ x, v = .inl x := fun v ↦ by
    rw [mem_treeSplitLeft, hdistL, hdistR]; rcases v with x | y <;> simp
  have hRmem : ∀ v, v ∈ treeSplitRight T (.inl .root) (.inr .root) ↔ ∃ y, v = .inr y := fun v ↦ by
    rw [mem_treeSplitRight, hdistL, hdistR]; rcases v with x | y <;> simp
  let eL : SubtreeVert k t a b ≃ treeSplitLeft T (.inl .root) (.inr .root) :=
    Equiv.ofBijective (fun x ↦ ⟨.inl x, (hLmem (.inl x)).mpr ⟨x, rfl⟩⟩)
      ⟨fun _ _ h ↦ Sum.inl.inj (Subtype.mk.inj h),
       fun ⟨v, hv⟩ ↦ by obtain ⟨x, rfl⟩ := (hLmem v).mp hv; exact ⟨x, rfl⟩⟩
  let eR : SubtreeVert k t b a ≃ treeSplitRight T (.inl .root) (.inr .root) :=
    Equiv.ofBijective (fun y ↦ ⟨.inr y, (hRmem (.inr y)).mpr ⟨y, rfl⟩⟩)
      ⟨fun _ _ h ↦ Sum.inr.inj (Subtype.mk.inj h),
       fun ⟨v, hv⟩ ↦ by obtain ⟨y, rfl⟩ := (hRmem v).mp hv; exact ⟨y, rfl⟩⟩
  have hEqL : isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k t a b) β)
        (kRegPerturbedField k h (fun _ ↦ H)) (isingSpinProd {.root}) =
      isingExpect 1 (subMat (graphCouplingMatrix edgeTreeCls T β)
        (treeSplitLeft T (.inl .root) (.inr .root))) (subFld hP _)
        (isingSpinProd {⟨.inl .root, left_mem_treeSplitLeft KRegEdgeTreeAdj.left_right⟩}) := by
    rw [← isingPinnedExpect_empty _ _ true, ← isingPinnedExpect_empty _ _ true]
    refine isingPinnedExpect_equiv eL true (fun x y ↦ ?_) (fun x ↦ ?_) (fun _ ↦ by simp)
      (fun σ ↦ by simp only [isingSpinProd_singleton, Function.comp_apply]; rfl)
    · change graphCouplingMatrix subtreeCls (kRegSubtreeGraph k t a b) β x y =
        graphCouplingMatrix edgeTreeCls T β (.inl x) (.inl y)
      by_cases hxy : (kRegSubtreeGraph k t a b).Adj x y
      · rw [graphCouplingMatrix_of_adj _ _ β hxy,
          graphCouplingMatrix_of_adj edgeTreeCls T β (KRegEdgeTreeAdj.left_step hxy)]; rfl
      · rw [graphCouplingMatrix_of_not_adj _ _ β hxy,
          graphCouplingMatrix_of_not_adj edgeTreeCls T β
            (fun h' ↦ hxy (by cases h'; assumption))]
    · change kRegPerturbedField k h (fun _ ↦ H) x = hP (.inl x)
      obtain ⟨b', hp, hnz⟩ := kRegVert_parent_nonzero hsym hab x
      simp [kRegPerturbedField, hP, edgeTreeCls, edgeTreeDepth, hp, hnz, subtreeDepth]
      by_cases hdx : kRegVertDepth x = t <;> simp [hdx]
  have hEqR : isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k t b a) β)
        (kRegPerturbedField k h (fun _ ↦ H)) (isingSpinProd {.root}) =
      isingExpect 1 (subMat (graphCouplingMatrix edgeTreeCls T β)
        (treeSplitRight T (.inl .root) (.inr .root))) (subFld hP _)
        (isingSpinProd {⟨.inr .root, right_mem_treeSplitRight KRegEdgeTreeAdj.left_right⟩}) := by
    rw [← isingPinnedExpect_empty _ _ true, ← isingPinnedExpect_empty _ _ true]
    refine isingPinnedExpect_equiv eR true (fun x y ↦ ?_) (fun x ↦ ?_) (fun _ ↦ by simp)
      (fun σ ↦ by simp only [isingSpinProd_singleton, Function.comp_apply]; rfl)
    · change graphCouplingMatrix subtreeCls (kRegSubtreeGraph k t b a) β x y =
        graphCouplingMatrix edgeTreeCls T β (.inr x) (.inr y)
      by_cases hxy : (kRegSubtreeGraph k t b a).Adj x y
      · rw [graphCouplingMatrix_of_adj _ _ β hxy,
          graphCouplingMatrix_of_adj edgeTreeCls T β (KRegEdgeTreeAdj.right_step hxy)]; rfl
      · rw [graphCouplingMatrix_of_not_adj _ _ β hxy,
          graphCouplingMatrix_of_not_adj edgeTreeCls T β
            (fun h' ↦ hxy (by cases h'; assumption))]
    · change kRegPerturbedField k h (fun _ ↦ H) x = hP (.inr x)
      obtain ⟨b', hp, hnz⟩ := kRegVert_parent_nonzero hsym hba x
      simp [kRegPerturbedField, hP, edgeTreeCls, edgeTreeDepth, hp, hnz, subtreeDepth]
      by_cases hdx : kRegVertDepth x = t <;> simp [hdx]
  have hrec := general_tree_twoPointCorr hT (w := .inl .root) (w' := .inr .root)
    KRegEdgeTreeAdj.left_right (fun x y hna ↦ graphCouplingMatrix_of_not_adj edgeTreeCls T β hna)
    (graphCouplingMatrix_symm edgeTreeCls T hβsym) hP
  have hLval : isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k t a b) β)
      (kRegPerturbedField k h (fun _ ↦ H)) (isingSpinProd {.root}) =
      Real.tanh (bpIterReal k β h (fun _ ↦ (H : EReal)) t ⟨(a, b), hab⟩) := by
    rw [← Real.tanh_artanh (abs_lt.mp (abs_isingExpect_spin_lt_one ..)),
      kRegSubtree_recursion_finite k hsym β hβsym h (fun _ ↦ H) t hab]
  have hRval : isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k t b a) β)
      (kRegPerturbedField k h (fun _ ↦ H)) (isingSpinProd {.root}) =
      Real.tanh (bpIterReal k β h (fun _ ↦ (H : EReal)) t ⟨(b, a), hba⟩) := by
    rw [← Real.tanh_artanh (abs_lt.mp (abs_isingExpect_spin_lt_one ..)),
      kRegSubtree_recursion_finite k hsym β hβsym h (fun _ ↦ H) t hba]
  rw [hrec, graphCouplingMatrix_of_adj edgeTreeCls T β KRegEdgeTreeAdj.left_right,
    edgeCorrelationLimit_def]
  change Real.tanh (β a b + Real.artanh _) = _
  rw [← hEqL, ← hEqR, hLval, hRval]

/-- Free-BC two-point correlation along the root edge of $T_{a, b}(t)$ (`Draft2.tex:1165-1170`). -/
theorem kRegEdgeTree_free_twoPointCorr {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) (t : ℕ) {a b : Fin n}
    (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    graphTwoPointCorr edgeTreeCls (kRegEdgeTreeGraph k t a b) β h (.inl .root) (.inr .root) =
      edgeCorrelationLimit k β (bpIterReal k β h 0 t) a b hab hba := by
  have h1 := kRegEdgeTree_twoPointCorr_perturbed k hsym β hβsym h t hab hba 0
  have h0 : (fun _ : EdgeIdx k ↦ ((0 : ℝ) : EReal)) = 0 := rfl
  rw [h0] at h1
  simpa [graphTwoPointCorr_def] using h1

/-- Plus (`+∞`) pinned two-point correlation along the root edge of $T_{a, b}(t)$ (`1 ≤ t`,
`Draft2.tex:1165-1170`). -/
theorem kRegEdgeTree_pinned_twoPointCorr_plus {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) {a b : Fin n}
    (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    isingPinnedExpect (graphCouplingMatrix edgeTreeCls (kRegEdgeTreeGraph k t a b) β)
        (fun v ↦ h (edgeTreeCls v)) (edgeTreeBoundary k t a b) true
        (fun σ ↦ isingSpin (σ (.inl .root)) * isingSpin (σ (.inr .root))) =
      edgeCorrelationLimit k β (bpIterReal k β h (fun _ ↦ ⊤) t) a b hab hba := by
  have hlimL := Real.continuous_tanh.continuousAt.tendsto.comp
    (tendsto_bpIterReal_const k β h true t ht ⟨(a, b), hab⟩)
  have hlimR := Real.continuous_tanh.continuousAt.tendsto.comp
    (tendsto_bpIterReal_const k β h true t ht ⟨(b, a), hba⟩)
  have hlim : Tendsto (fun H : ℝ ↦ edgeCorrelationLimit k β
        (bpIterReal k β h (fun _ ↦ ((isingSpin true * H : ℝ) : EReal)) t) a b hab hba)
      atTop (nhds (edgeCorrelationLimit k β (bpIterReal k β h (fun _ ↦ ⊤) t) a b hab hba)) := by
    simp only [edgeCorrelationLimit_def]
    exact Real.continuous_tanh.continuousAt.tendsto.comp
      (tendsto_const_nhds.add ((Real.continuousAt_artanh (tanh_mul_tanh_mem_Ioo _ _)).tendsto.comp
        (hlimL.mul hlimR)))
  refine tendsto_nhds_unique
    (isingPinnedExpect_eq_limit_atTop _ _ (edgeTreeBoundary k t a b) true _) ?_
  simpa only [isingSpin_true, one_mul,
    fun H ↦ kRegEdgeTree_twoPointCorr_perturbed k hsym β hβsym h t hab hba H] using hlim

end KRegularTrees

end Papers.arxiv_2403_14307
