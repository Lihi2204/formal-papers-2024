module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiran Lyu, Raghavendra Sridharamurthy,
   Jeff M. Phillips, Bei Wang, "Fast Comparative Analysis of Merge Trees Using Locality
   Sensitive Hashing", arXiv:2409.08519, https://arxiv.org/abs/2409.08519, DOI:
   https://doi.org/10.1109/TVCG.2024.3456383. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UniformSpace.Real
import TauCeti.Topology.Order.Sublevel
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Merge Trees, Labeled Merge Trees, and Geometry-Aware Interleaving Distance

This module formalizes Section 3.1 (`main.tex:191-227`) of Lyu, Sridharamurthy, Phillips, and Wang
(`arXiv:2409.08519`):

1. **Topological merge trees** (`main.tex:193-198`): the quotient `X / ~` of a topological space
   `X` equipped with a scalar field `f : X → ℝ`, identifying points at equal height belonging to
   the same connected component of the sublevel set `f⁻¹(-∞, t]`. We equip the quotient with its
   canonical partial order via `TauCeti.sublevelInclusion` and prove strict monotonicity of the
   induced scalar height.
2. **Combinatorial rooted trees & labeled merge trees** (`main.tex:197-206`): finite rooted
   trees `LabeledTree α` with canonical root-to-node addresses `List ℕ`, lowest common ancestor
   `lcp`, scalar monotonicity toward the root, and Gasparovic et al.'s leaf-surjective labeling
   `π : Fin n → V(T)` (`LabeledMergeTree n`).
3. **Induced matrix and geometry-aware interleaving / cophenetic distance `d_I`**
   (`main.tex:225-227`): `M_{ij} = f(lca(π(i), π(j)))`, its symmetry and ultrametric inequality
   `M_{ik} ≤ max (M_{ij}) (M_{jk})`, and the `L^∞` cophenetic pseudometric `copheneticDist`.

## Main definitions

* `Papers.arxiv_2409_08519.TopologicalMergeTree`: sublevel-set quotient merge tree `X / ~`.
* `Papers.arxiv_2409_08519.LabeledTree`: finite rooted labeled tree carrier.
* `Papers.arxiv_2409_08519.lcp`: lowest common ancestor of valid tree addresses.
* `Papers.arxiv_2409_08519.LabeledMergeTree`: labeled merge tree with monotone heights and
  leaf-surjective labeling map `π : Fin n → V(T)`.
* `Papers.arxiv_2409_08519.LabeledMergeTree.inducedMatrix` and
  `Papers.arxiv_2409_08519.copheneticDist`: induced LCA matrix `M` and `L^∞` distance `d_I`.

## Main results

* `Papers.arxiv_2409_08519.TopologicalMergeTree.height_strictMono`: strict height monotonicity
  on the topological merge tree poset.
* `Papers.arxiv_2409_08519.LabeledMergeTree.inducedMatrix_ultrametric`: ultrametric inequality
  for the induced LCA matrix.
* `Papers.arxiv_2409_08519.copheneticDist_triangle` and
  `Papers.arxiv_2409_08519.copheneticDist_eq_zero_iff`: pseudometric axioms and kernel of `d_I`.
-/

public section

namespace Papers.arxiv_2409_08519

/-! ### Topological Merge Trees -/

section TopologicalMergeTree

variable {X : Type*} [TopologicalSpace X]

/-- Sublevel-set merge-tree preorder on `X`: `x ≼ y` when `f x ≤ f y` and `x, y` lie in the same
connected component of the sublevel set `{z | f z ≤ f y}`. -/
def mergeTreeLe (f : X → ℝ) (x y : X) : Prop :=
  ∃ h : f x ≤ f y,
    connectedComponent (⟨x, h⟩ : {z : X // f z ≤ f y}) =
      connectedComponent (⟨y, le_rfl⟩ : {z : X // f z ≤ f y})

/-- Merge-tree equivalence relation (`main.tex:195`): `x ~ y` iff `f x = f y = t` and `x, y` lie
in the same connected component of `f⁻¹(-∞, t]`. -/
def mergeTreeRel (f : X → ℝ) (x y : X) : Prop :=
  ∃ h : f x = f y,
    connectedComponent (⟨x, le_rfl⟩ : {z : X // f z ≤ f x}) =
      connectedComponent (⟨y, h.ge⟩ : {z : X // f z ≤ f x})

/-- `mergeTreeLe` is reflexive. -/
theorem mergeTreeLe_refl (f : X → ℝ) (x : X) : mergeTreeLe f x x :=
  ⟨le_rfl, rfl⟩

/-- `mergeTreeLe` is transitive, via continuous sublevel-set inclusions
`TauCeti.sublevelInclusion`. -/
theorem mergeTreeLe_trans (f : X → ℝ) {x y z : X} (hxy : mergeTreeLe f x y)
    (hyz : mergeTreeLe f y z) : mergeTreeLe f x z := by
  rcases hxy with ⟨hfxy, hcxy⟩
  rcases hyz with ⟨hfyz, hcyz⟩
  refine ⟨hfxy.trans hfyz, ?_⟩
  let inc := TauCeti.sublevelInclusion f (f y) (f z) hfyz
  have hmem : (⟨x, hfxy⟩ : {w : X // f w ≤ f y}) ∈
      connectedComponent (⟨y, le_rfl⟩ : {w : X // f w ≤ f y}) := by
    rw [← hcxy]
    exact mem_connectedComponent
  have hmaps := inc.continuous.mapsTo_connectedComponent (⟨y, le_rfl⟩ : {w : X // f w ≤ f y})
  have hmem0 := hmaps hmem
  have hinc_eq : ∀ u : {w : X // f w ≤ f y},
      inc u = (⟨u.1, u.2.trans hfyz⟩ : {w : X // f w ≤ f z}) := by
    intro u
    simp only [inc, TauCeti.sublevelInclusion_eq_inclusion]
    rfl
  rw [hinc_eq ⟨x, hfxy⟩, hinc_eq ⟨y, le_rfl⟩] at hmem0
  exact (connectedComponent_eq hmem0).symm.trans hcyz

/-- Transporting connected-component equality across equal sublevel thresholds `a = b`. -/
private theorem connectedComponent_sublevel_eq_of_eq {f : X → ℝ} {x y : X} {a b : ℝ} (hab : a = b)
    (hxa : f x ≤ a) (hya : f y ≤ a)
    (hc : connectedComponent (⟨x, hxa⟩ : {z : X // f z ≤ a}) =
      connectedComponent (⟨y, hya⟩ : {z : X // f z ≤ a})) :
    connectedComponent (⟨x, hab ▸ hxa⟩ : {z : X // f z ≤ b}) =
      connectedComponent (⟨y, hab ▸ hya⟩ : {z : X // f z ≤ b}) := by
  subst hab
  exact hc

/-- `mergeTreeRel` is the symmetric part of `mergeTreeLe`. -/
theorem mergeTreeRel_iff_le_and_le (f : X → ℝ) {x y : X} :
    mergeTreeRel f x y ↔ mergeTreeLe f x y ∧ mergeTreeLe f y x := by
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨⟨hf.le, ?_⟩, ⟨hf.ge, ?_⟩⟩
    · exact connectedComponent_sublevel_eq_of_eq hf le_rfl hf.ge hc
    · exact hc.symm
  · rintro ⟨⟨hfxy, hcxy⟩, ⟨hfyx, _⟩⟩
    have hf : f x = f y := le_antisymm hfxy hfyx
    refine ⟨hf, ?_⟩
    exact connectedComponent_sublevel_eq_of_eq hf.symm hfxy le_rfl hcxy

/-- `mergeTreeRel` is reflexive. -/
theorem mergeTreeRel_refl (f : X → ℝ) (x : X) : mergeTreeRel f x x :=
  ⟨rfl, rfl⟩

/-- The merge-tree equivalence relation as a `Setoid` on `X`. -/
@[expose] def mergeTreeSetoid (f : X → ℝ) : Setoid X where
  r := mergeTreeRel f
  iseqv :=
    { refl := mergeTreeRel_refl f
      symm := fun {x y} h => by
        rw [mergeTreeRel_iff_le_and_le] at h ⊢
        exact ⟨h.2, h.1⟩
      trans := fun {x y z} hxy hyz => by
        rw [mergeTreeRel_iff_le_and_le] at hxy hyz ⊢
        exact ⟨mergeTreeLe_trans f hxy.1 hyz.1, mergeTreeLe_trans f hyz.2 hxy.2⟩ }

/-- The topological merge tree `X / ~` of a scalar field `f : X → ℝ` (`main.tex:196`). -/
@[expose] def TopologicalMergeTree (f : X → ℝ) : Type _ :=
  Quotient (mergeTreeSetoid f)

/-- Canonical quotient projection from `X` to `TopologicalMergeTree f`. -/
@[expose] def TopologicalMergeTree.mk (f : X → ℝ) (x : X) : TopologicalMergeTree f :=
  Quotient.mk (mergeTreeSetoid f) x

/-- Scalar height descended to the topological merge tree `X / ~`. -/
def TopologicalMergeTree.height {f : X → ℝ} : TopologicalMergeTree f → ℝ :=
  Quotient.lift f fun _ _ h => h.1

/-- Height of a quotient class equals the scalar value of its representative. -/
@[simp]
theorem TopologicalMergeTree.height_mk (f : X → ℝ) (x : X) :
    TopologicalMergeTree.height (TopologicalMergeTree.mk f x) = f x := by
  rfl

/-- Canonical partial order on `TopologicalMergeTree f`: `p ≤ q` when `p` merges into `q` at
height `height q ≥ height p`. -/
instance instPartialOrderTopologicalMergeTree (f : X → ℝ) :
    PartialOrder (TopologicalMergeTree f) where
  le := Quotient.lift₂ (mergeTreeLe f) fun a₁ b₁ a₂ b₂ ha hb => by
    have ha' := (mergeTreeRel_iff_le_and_le f).mp ha
    have hb' := (mergeTreeRel_iff_le_and_le f).mp hb
    exact propext
      ⟨fun h => mergeTreeLe_trans f ha'.2 (mergeTreeLe_trans f h hb'.1),
       fun h => mergeTreeLe_trans f ha'.1 (mergeTreeLe_trans f h hb'.2)⟩
  le_refl p := Quotient.inductionOn p (mergeTreeLe_refl f)
  le_trans p q r := Quotient.inductionOn₃ p q r fun _ _ _ => mergeTreeLe_trans f
  le_antisymm p q := Quotient.inductionOn₂ p q fun _ _ hpq hqp =>
    Quotient.sound ((mergeTreeRel_iff_le_and_le f).mpr ⟨hpq, hqp⟩)

/-- Characterization of `≤` on quotient representatives in `TopologicalMergeTree f`. -/
theorem TopologicalMergeTree.mk_le_mk_iff (f : X → ℝ) (x y : X) :
    TopologicalMergeTree.mk f x ≤ TopologicalMergeTree.mk f y ↔ mergeTreeLe f x y := by
  rfl

/-- Scalar height is monotone on `TopologicalMergeTree f`. -/
theorem TopologicalMergeTree.height_mono (f : X → ℝ) :
    Monotone (TopologicalMergeTree.height (f := f)) := by
  intro p q hpq
  refine Quotient.inductionOn₂ p q (fun x y (h : mergeTreeLe f x y) => h.1) hpq

/-- Scalar height is strictly monotone on `TopologicalMergeTree f`. -/
theorem TopologicalMergeTree.height_strictMono (f : X → ℝ) :
    StrictMono (TopologicalMergeTree.height (f := f)) := by
  intro p q hpq
  have hle : p.height ≤ q.height := TopologicalMergeTree.height_mono f hpq.le
  refine lt_of_le_of_ne hle fun heq => hpq.ne ?_
  refine Quotient.inductionOn₂ p q (fun x y (hle' : mergeTreeLe f x y) (heq' : f x = f y) => ?_)
    hpq.le heq
  rcases hle' with ⟨hfxy, hc⟩
  refine Quotient.sound ?_
  exact ⟨heq', connectedComponent_sublevel_eq_of_eq heq'.symm hfxy le_rfl hc⟩

/-- Double-well scalar field `f(x) = (x^2 - 1)^2` on `ℝ`, whose topological merge tree has two
distinct local minima at `x = -1` and `x = 1` (height `0`) that merge at the saddle `x = 0`
(height `1`). -/
theorem topologicalMergeTree_doubleWell_witness :
    let f : ℝ → ℝ := fun x => (x ^ 2 - 1) ^ 2
    TopologicalMergeTree.mk f (-1) ≠ TopologicalMergeTree.mk f 1 ∧
      TopologicalMergeTree.mk f (-1) < TopologicalMergeTree.mk f 0 ∧
      TopologicalMergeTree.mk f 1 < TopologicalMergeTree.mk f 0 := by
  intro f
  have hfneg : f (-1) = 0 := by simp [f]
  have hfpos : f 1 = 0 := by simp [f]
  have hfzero : f 0 = 1 := by simp [f]
  have hne : TopologicalMergeTree.mk f (-1) ≠ TopologicalMergeTree.mk f 1 := by
    intro heq
    have hrel : mergeTreeRel f (-1) 1 := Quotient.exact heq
    rcases hrel with ⟨_, hc⟩
    let S := {z : ℝ // f z ≤ f (-1)}
    let a : S := ⟨-1, le_rfl⟩
    let b : S := ⟨1, by simp [f]⟩
    have hmem : b ∈ connectedComponent a := by
      rw [hc]
      exact mem_connectedComponent
    have hconn : IsPreconnected (Subtype.val '' connectedComponent a) :=
      isConnected_connectedComponent.isPreconnected.image Subtype.val
        continuous_subtype_val.continuousOn
    have ha_mem : (-1 : ℝ) ∈ Subtype.val '' connectedComponent a :=
      ⟨a, mem_connectedComponent, rfl⟩
    have hb_mem : (1 : ℝ) ∈ Subtype.val '' connectedComponent a := ⟨b, hmem, rfl⟩
    have hzero_mem : (0 : ℝ) ∈ Subtype.val '' connectedComponent a :=
      hconn.ordConnected.out ha_mem hb_mem ⟨by norm_num, by norm_num⟩
    rcases hzero_mem with ⟨⟨z, hz⟩, _, hzeq⟩
    simp only at hzeq
    subst hzeq
    simp [f] at hz
    linarith
  have hsub : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ≤ f 0 := by
    intro x hx
    rw [hfzero]
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hxsq0 : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  have hle_of_icc : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      TopologicalMergeTree.mk f x ≤ TopologicalMergeTree.mk f 0 := by
    intro x hx
    rw [TopologicalMergeTree.mk_le_mk_iff]
    refine ⟨hsub x hx, ?_⟩
    let S := {z : ℝ // f z ≤ f 0}
    let emb : ℝ → S := fun u => ⟨max (-1) (min 1 u), hsub _ ⟨le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩⟩
    have hemb : Continuous emb :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
    have hpre : IsPreconnected (emb '' Set.Icc (-1 : ℝ) 1) :=
      isPreconnected_Icc.image emb hemb.continuousOn
    have hemb_eq : ∀ u (hu : u ∈ Set.Icc (-1 : ℝ) 1),
        emb u = (⟨u, hsub u hu⟩ : S) := by
      intro u hu
      ext
      simp only [emb, min_eq_right hu.2, max_eq_right hu.1]
    have hmem_x : (⟨x, hsub x hx⟩ : S) ∈ emb '' Set.Icc (-1 : ℝ) 1 :=
      ⟨x, hx, hemb_eq x hx⟩
    have h0_icc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmem_0 : (⟨0, le_rfl⟩ : S) ∈ emb '' Set.Icc (-1 : ℝ) 1 :=
      ⟨0, h0_icc, hemb_eq 0 h0_icc⟩
    exact connectedComponent_eq (hpre.subset_connectedComponent hmem_x hmem_0)
  have hneg_lt : TopologicalMergeTree.mk f (-1) < TopologicalMergeTree.mk f 0 := by
    refine lt_of_le_of_ne (hle_of_icc (-1) ⟨le_rfl, by norm_num⟩) ?_
    intro h
    have hh := congrArg TopologicalMergeTree.height h
    simp [hfneg, hfzero] at hh
  have hpos_lt : TopologicalMergeTree.mk f 1 < TopologicalMergeTree.mk f 0 := by
    refine lt_of_le_of_ne (hle_of_icc 1 ⟨by norm_num, le_rfl⟩) ?_
    intro h
    have hh := congrArg TopologicalMergeTree.height h
    simp [hfpos, hfzero] at hh
  exact ⟨hne, hneg_lt, hpos_lt⟩

end TopologicalMergeTree

/-! ### Combinatorial Finite Rooted Trees and Lowest Common Ancestors -/

/-- A finite rooted tree with node labels in `α`, used to model combinatorial merge trees,
multi-label merge trees, and hierarchical data in Sections 3.1, 3.4, and 4. -/
inductive LabeledTree (α : Type*) : Type _
  | node (label : α) (children : List (LabeledTree α)) : LabeledTree α

namespace LabeledTree

variable {α β : Type*}

/-- Label stored at the root of a `LabeledTree`. -/
@[expose] def rootLabel : LabeledTree α → α
  | .node x _ => x

/-- Root label of a node `.node x cs` is `x`. -/
theorem rootLabel_node (x : α) (cs : List (LabeledTree α)) :
    (LabeledTree.node x cs).rootLabel = x := by
  rfl

/-- List of immediate subtrees (children) of the root. -/
@[expose] def children : LabeledTree α → List (LabeledTree α)
  | .node _ cs => cs

/-- Children of a node `.node x cs` are `cs`. -/
theorem children_node (x : α) (cs : List (LabeledTree α)) :
    (LabeledTree.node x cs).children = cs := by
  rfl

/-- Total number of vertices in a `LabeledTree`. -/
def size : LabeledTree α → ℕ
  | .node _ cs => 1 + sizeList cs
where
  /-- Sum of vertex counts over a list of subtrees. -/
  sizeList : List (LabeledTree α) → ℕ
    | [] => 0
    | c :: cs => size c + sizeList cs

/-- `size` unfolding equation at a node. -/
theorem size_node (x : α) (cs : List (LabeledTree α)) :
    (LabeledTree.node x cs).size = 1 + (cs.map size).sum := by
  suffices h : ∀ l : List (LabeledTree α), size.sizeList l = (l.map size).sum by
    rw [size, h]
  intro l
  induction l with
  | nil => rfl
  | cons c cs ih => simp [size.sizeList, ih]

/-- Every `LabeledTree` has at least one vertex. -/
theorem size_pos (t : LabeledTree α) : 0 < t.size := by
  cases t with
  | node x cs =>
    rw [size_node]
    omega

/-- Height (maximum edge depth from the root to a leaf) of a `LabeledTree`: a single-node tree
has height `0`. -/
def height : LabeledTree α → ℕ
  | .node _ [] => 0
  | .node _ (c :: cs) => 1 + max (height c) (heightList cs)
where
  /-- Maximum height over a list of sibling subtrees. -/
  heightList : List (LabeledTree α) → ℕ
    | [] => 0
    | c :: cs => max (height c) (heightList cs)

/-- Height of a leaf node is `0`. -/
@[simp]
theorem height_leaf (x : α) : (LabeledTree.node x []).height = 0 := by
  rfl

/-- Height of an internal node is `1` plus the maximum height of its children. -/
theorem height_node_cons (x : α) (c : LabeledTree α) (cs : List (LabeledTree α)) :
    (LabeledTree.node x (c :: cs)).height =
      1 + (c :: cs).foldr (fun t acc => max t.height acc) 0 := by
  suffices h : ∀ l : List (LabeledTree α),
      height.heightList l = l.foldr (fun t acc => max t.height acc) 0 by
    simp [height, h]
  intro l
  induction l with
  | nil => rfl
  | cons a as ih => simp [height.heightList, ih]

/-- Every child of a tree `t` has height strictly smaller than `t.height`. -/
theorem height_child_lt {x : α} {cs : List (LabeledTree α)} {c : LabeledTree α} (hc : c ∈ cs) :
    c.height < (LabeledTree.node x cs).height := by
  cases cs with
  | nil => cases hc
  | cons d ds =>
    rw [height_node_cons]
    have hle : ∀ l : List (LabeledTree α), ∀ t ∈ l,
        t.height ≤ l.foldr (fun s acc => max s.height acc) 0 := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons a as ih =>
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | hmem
        · exact le_max_left _ _
        · exact (ih t hmem).trans (le_max_right _ _)
    have := hle (d :: ds) c hc
    omega

/-- Height of a tree is strictly smaller than its vertex count `size`. -/
theorem height_lt_size (t : LabeledTree α) : t.height < t.size := by
  cases t with
  | node x cs =>
    cases cs with
    | nil =>
      rw [height_leaf, size_node]
      simp
    | cons c cs =>
      rw [height_node_cons, size_node]
      have hlist : ∀ l : List (LabeledTree α), l ≠ [] →
          (∀ s ∈ l, s.height < s.size) →
          l.foldr (fun s acc => max s.height acc) 0 < (l.map size).sum := by
        intro l hl hrec
        induction l with
        | nil => exact absurd rfl hl
        | cons a as ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          have ha : a.height < a.size := hrec a (List.mem_cons_self ..)
          cases as with
          | nil =>
            simp only [List.foldr_nil, List.map_nil, List.sum_nil, add_zero,
              max_eq_left (Nat.zero_le _)]
            exact ha
          | cons b bs =>
            have hbs := ih (List.cons_ne_nil b bs)
              (fun s hs => hrec s (List.mem_cons_of_mem _ hs))
            have ha0 := size_pos a
            omega
      have hrec : ∀ s ∈ c :: cs, s.height < s.size := fun s hs => height_lt_size s
      have := hlist (c :: cs) (List.cons_ne_nil c cs) hrec
      omega
termination_by sizeOf t

/-- Whether a `LabeledTree` is a binary tree (every vertex has at most `2` children). -/
def IsBinary : LabeledTree α → Prop
  | .node _ cs => cs.length ≤ 2 ∧ ∀ c ∈ cs, IsBinary c

/-- `IsBinary` at a node unfolds to `cs.length ≤ 2` and `IsBinary` on every child. -/
theorem isBinary_node {x : α} {cs : List (LabeledTree α)} :
    (LabeledTree.node x cs).IsBinary ↔ cs.length ≤ 2 ∧ ∀ c ∈ cs, c.IsBinary := by
  rw [IsBinary]

/-- Functorial relabeling of a `LabeledTree`. -/
def map (f : α → β) : LabeledTree α → LabeledTree β
  | .node x cs => .node (f x) (mapList f cs)
where
  /-- Map over a list of sibling subtrees. -/
  mapList (f : α → β) : List (LabeledTree α) → List (LabeledTree β)
    | [] => []
    | c :: cs => map f c :: mapList f cs

/-- `map` equation at a node. -/
theorem map_node (f : α → β) (x : α) (cs : List (LabeledTree α)) :
    (LabeledTree.node x cs).map f = .node (f x) (cs.map (map f)) := by
  suffices h : ∀ l : List (LabeledTree α), map.mapList f l = l.map (map f) by
    rw [map, h]
  intro l
  induction l with
  | nil => rfl
  | cons c cs ih => simp [map.mapList, ih]

/-- `map` preserves tree size. -/
theorem size_map (f : α → β) (t : LabeledTree α) : (t.map f).size = t.size := by
  cases t with
  | node x cs =>
    rw [map_node, size_node, size_node, List.map_map]
    congr 1
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact size_map f c
termination_by sizeOf t

/-- `map` preserves tree height. -/
theorem height_map (f : α → β) (t : LabeledTree α) : (t.map f).height = t.height := by
  cases t with
  | node x cs =>
    rw [map_node]
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [List.map_cons, height_node_cons]
      congr 1
      have hfold : ∀ l : List (LabeledTree α), (∀ s ∈ l, (s.map f).height = s.height) →
          (l.map (map f)).foldr (fun s acc => max s.height acc) 0 =
            l.foldr (fun s acc => max s.height acc) 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a as ih =>
          intro h
          simp only [List.map_cons, List.foldr_cons]
          rw [h a (List.mem_cons_self ..), ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
      exact hfold (c :: cs) fun s hs => height_map f s
termination_by sizeOf t

/-- `map` preserves `IsBinary`. -/
theorem isBinary_map (f : α → β) {t : LabeledTree α} (ht : t.IsBinary) :
    (t.map f).IsBinary := by
  cases t with
  | node x cs =>
    rw [map_node, isBinary_node]
    rw [isBinary_node] at ht
    refine ⟨by simpa using ht.1, fun c hc => ?_⟩
    rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
    exact isBinary_map f (ht.2 c' hc')
termination_by sizeOf t

/-- Multiset of all vertex labels in a `LabeledTree`. -/
def allLabels : LabeledTree α → Multiset α
  | .node x cs => x ::ₘ allLabelsList cs
where
  /-- Union (sum) of label multisets across a list of sibling subtrees. -/
  allLabelsList : List (LabeledTree α) → Multiset α
    | [] => 0
    | c :: cs => allLabels c + allLabelsList cs

/-- `allLabels` equation at a node. -/
theorem allLabels_node (x : α) (cs : List (LabeledTree α)) :
    (LabeledTree.node x cs).allLabels = x ::ₘ (cs.map allLabels).sum := by
  suffices h : ∀ l : List (LabeledTree α), allLabels.allLabelsList l = (l.map allLabels).sum by
    rw [allLabels, h]
  intro l
  induction l with
  | nil => rfl
  | cons c cs ih => simp [allLabels.allLabelsList, ih]

/-- The cardinality of `allLabels` equals the tree's vertex count `size`. -/
theorem card_allLabels (t : LabeledTree α) : t.allLabels.card = t.size := by
  cases t with
  | node x cs =>
    rw [allLabels_node, size_node, Multiset.card_cons]
    have hsum : ∀ l : List (LabeledTree α), (∀ c ∈ l, c.allLabels.card = c.size) →
        (l.map allLabels).sum.card = (l.map size).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, Multiset.card_add]
        rw [h a (List.mem_cons_self ..), ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    rw [hsum cs (fun c hc => card_allLabels c)]
    omega
termination_by sizeOf t

/-- Look up the subtree rooted at child-index address `p : List ℕ` (with `[]` being the root). -/
def get? : LabeledTree α → List ℕ → Option (LabeledTree α)
  | t, [] => some t
  | .node _ cs, i :: rest =>
    match cs[i]? with
    | some c => c.get? rest
    | none => none

/-- Root lookup always succeeds and returns the whole tree. -/
@[simp]
theorem get?_nil (t : LabeledTree α) : t.get? [] = some t := by
  rfl

/-- Step equation for `get?` at a non-empty child-index address. -/
theorem get?_cons (x : α) (cs : List (LabeledTree α)) (i : ℕ) (rest : List ℕ) :
    (LabeledTree.node x cs).get? (i :: rest) =
      match cs[i]? with
      | some c => c.get? rest
      | none => none := by
  rfl

/-- Whether `p : List ℕ` is a valid vertex address in `t`. -/
def IsValidPos (t : LabeledTree α) (p : List ℕ) : Prop :=
  (t.get? p).isSome

/-- Characterization of `IsValidPos` at a non-empty child-index address. -/
theorem isValidPos_cons_iff {x : α} {cs : List (LabeledTree α)} {i : ℕ} {rest : List ℕ} :
    (LabeledTree.node x cs).IsValidPos (i :: rest) ↔
      ∃ c, cs[i]? = some c ∧ c.IsValidPos rest := by
  unfold IsValidPos
  rw [get?_cons]
  cases h : cs[i]? with
  | none => simp
  | some c => simp

/-- Decidability of `IsValidPos`. -/
instance instDecidableIsValidPos (t : LabeledTree α) (p : List ℕ) :
    Decidable (t.IsValidPos p) :=
  inferInstanceAs (Decidable ((t.get? p).isSome = true))

/-- The root address `[]` is always valid. -/
@[simp]
theorem isValidPos_nil (t : LabeledTree α) : t.IsValidPos [] := by
  rfl

/-- The subtree rooted at a valid address `p`. -/
def subtreeAt (t : LabeledTree α) (p : List ℕ) (hp : t.IsValidPos p) : LabeledTree α :=
  (t.get? p).get hp

/-- The vertex label at a valid address `p`. -/
def labelAt (t : LabeledTree α) (p : List ℕ) (hp : t.IsValidPos p) : α :=
  (t.subtreeAt p hp).rootLabel

/-- `labelAt` at the root address `[]` is `t.rootLabel`. -/
@[simp]
theorem labelAt_nil (t : LabeledTree α) : t.labelAt [] (isValidPos_nil t) = t.rootLabel := by
  rfl

/-- Whether `p` is the address of a leaf vertex in `t`. -/
def IsLeafPos (t : LabeledTree α) (p : List ℕ) : Prop :=
  ∃ h : t.IsValidPos p, (t.subtreeAt p h).children = []

/-- Every leaf address is a valid vertex address. -/
theorem IsLeafPos.isValidPos {t : LabeledTree α} {p : List ℕ} (h : t.IsLeafPos p) :
    t.IsValidPos p :=
  h.1

/-- Step equation for `labelAt` along a child index. -/
theorem labelAt_cons {x : α} {cs : List (LabeledTree α)} {i : ℕ} {rest : List ℕ}
    {c : LabeledTree α} (hget : cs[i]? = some c)
    (hp : (LabeledTree.node x cs).IsValidPos (i :: rest)) (hc : c.IsValidPos rest) :
    (LabeledTree.node x cs).labelAt (i :: rest) hp = c.labelAt rest hc := by
  unfold labelAt subtreeAt
  have hsub : (LabeledTree.node x cs).get? (i :: rest) = c.get? rest := by
    rw [get?_cons, hget]
  have hgetEq : ((LabeledTree.node x cs).get? (i :: rest)).get hp = (c.get? rest).get hc :=
    Option.get_of_eq_some _ (hsub.trans (Option.some_get hc).symm)
  rw [hgetEq]

/-- Prefixes of valid tree addresses are valid tree addresses. -/
theorem isValidPos_of_prefix {t : LabeledTree α} {p q : List ℕ} (hpq : p <+: q)
    (hq : t.IsValidPos q) : t.IsValidPos p := by
  induction p generalizing t q with
  | nil => exact isValidPos_nil t
  | cons i ps ih =>
    rcases hpq with ⟨r, hr⟩
    cases q with
    | nil => cases hr
    | cons j qs =>
      simp only [List.cons_append, List.cons.injEq] at hr
      rcases hr with ⟨rfl, hrest⟩
      cases t with
      | node x cs =>
        simp only [IsValidPos, get?] at hq ⊢
        cases hget : cs[i]? with
        | none => simp [hget] at hq
        | some c =>
          simp only [hget] at hq
          exact ih ⟨r, hrest⟩ hq

/-- Every valid address `p` has length at most `t.height`. -/
theorem length_le_height_of_isValidPos {t : LabeledTree α} {p : List ℕ}
    (hp : t.IsValidPos p) : p.length ≤ t.height := by
  induction p generalizing t with
  | nil => exact Nat.zero_le _
  | cons i ps ih =>
    cases t with
    | node x cs =>
      simp only [IsValidPos, get?] at hp
      cases hget : cs[i]? with
      | none => simp [hget] at hp
      | some c =>
        simp only [hget] at hp
        have hmem : c ∈ cs := List.mem_of_getElem? hget
        have h1 : ps.length ≤ c.height := ih hp
        have h2 : c.height < (LabeledTree.node x cs).height := height_child_lt hmem
        simp only [List.length_cons]
        omega

/-- Every `LabeledTree` contains a valid leaf address at depth equal to `t.height`. -/
theorem exists_leafPos_length_eq_height (t : LabeledTree α) :
    ∃ p : List ℕ, t.IsLeafPos p ∧ p.length = t.height := by
  cases t with
  | node x cs =>
    cases cs with
    | nil =>
      exact ⟨[], ⟨isValidPos_nil _, rfl⟩, rfl⟩
    | cons c cs =>
      have hex : ∃ idx : ℕ, ∃ child : LabeledTree α,
          (c :: cs)[idx]? = some child ∧
            child.height = (c :: cs).foldr (fun s acc => max s.height acc) 0 := by
        suffices h : ∀ l : List (LabeledTree α), l ≠ [] →
            ∃ idx : ℕ, ∃ child : LabeledTree α,
              l[idx]? = some child ∧
                child.height = l.foldr (fun s acc => max s.height acc) 0 by
          exact h (c :: cs) (List.cons_ne_nil c cs)
        intro l hl
        induction l with
        | nil => exact absurd rfl hl
        | cons a as ih =>
          cases as with
          | nil =>
            exact ⟨0, a, rfl, by simp⟩
          | cons b bs =>
            obtain ⟨idx, child, hget, hmax⟩ := ih (List.cons_ne_nil b bs)
            have hstep : (a :: b :: bs).foldr (fun s acc => max s.height acc) 0 =
                max a.height ((b :: bs).foldr (fun s acc => max s.height acc) 0) := rfl
            rw [hstep]
            by_cases hcmp : a.height ≤ (b :: bs).foldr (fun s acc => max s.height acc) 0
            · exact ⟨idx + 1, child, by simpa using hget, by rw [hmax, max_eq_right hcmp]⟩
            · exact ⟨0, a, rfl, by rw [max_eq_left (Nat.le_of_not_ge hcmp)]⟩
      obtain ⟨idx, child, hget, hmax⟩ := hex
      have hmem : child ∈ c :: cs := List.mem_of_getElem? hget
      have hsz : sizeOf child < sizeOf (LabeledTree.node x (c :: cs)) := by
        have h1 := List.sizeOf_lt_of_mem hmem
        simp only [LabeledTree.node.sizeOf_spec]
        omega
      obtain ⟨q, ⟨hqval, hqleaf⟩, hqlen⟩ := exists_leafPos_length_eq_height child
      refine ⟨idx :: q, ⟨?_, ?_⟩, ?_⟩
      · simpa [IsValidPos, get?, hget] using hqval
      · simp only [subtreeAt, get?, hget]
        exact hqleaf
      · rw [List.length_cons, hqlen, height_node_cons, hmax]
        omega
termination_by sizeOf t

/-- `get?` commutes with `map`. -/
theorem get?_map (f : α → β) (t : LabeledTree α) (p : List ℕ) :
    (t.map f).get? p = (t.get? p).map (map f) := by
  induction p generalizing t with
  | nil => rfl
  | cons i ps ih =>
    cases t with
    | node x cs =>
      rw [map_node, get?, get?]
      rw [List.getElem?_map]
      cases h : cs[i]? with
      | none => rfl
      | some c => exact ih c

/-- `IsValidPos` is preserved by `map`. -/
theorem isValidPos_map (f : α → β) (t : LabeledTree α) (p : List ℕ) :
    (t.map f).IsValidPos p ↔ t.IsValidPos p := by
  simp [IsValidPos, get?_map]

/-- `get?` along `p ++ q` composes two lookups. -/
theorem get?_append (t : LabeledTree α) (p q : List ℕ) :
    t.get? (p ++ q) = (t.get? p).bind fun s => s.get? q := by
  induction p generalizing t with
  | nil => rfl
  | cons i ps ih =>
    cases t with
    | node x cs =>
      simp only [List.cons_append, get?]
      cases h : cs[i]? with
      | none => rfl
      | some c => exact ih c

/-- Longest common prefix of two tree addresses, representing their lowest common ancestor
`lca(p, q)` (`main.tex:226`). -/
def lcp : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []
  | _, _ => []

/-- `lcp p q` is a prefix of `p`. -/
theorem lcp_prefix_left (p q : List ℕ) : lcp p q <+: p := by
  induction p generalizing q with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    cases q with
    | nil => exact ⟨a :: as, rfl⟩
    | cons b bs =>
      unfold lcp
      split_ifs with h
      · rcases ih bs with ⟨r, hr⟩
        exact ⟨r, by simp [hr]⟩
      · exact ⟨a :: as, rfl⟩

/-- `lcp p q` is a prefix of `q`. -/
theorem lcp_prefix_right (p q : List ℕ) : lcp p q <+: q := by
  induction p generalizing q with
  | nil =>
    cases q <;> exact ⟨_, rfl⟩
  | cons a as ih =>
    cases q with
    | nil => exact ⟨[], rfl⟩
    | cons b bs =>
      unfold lcp
      split_ifs with h
      · subst h
        rcases ih bs with ⟨r, hr⟩
        exact ⟨r, by simp [hr]⟩
      · exact ⟨b :: bs, rfl⟩

/-- `lcp` is symmetric. -/
theorem lcp_comm (p q : List ℕ) : lcp p q = lcp q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a as ih =>
    cases q with
    | nil => rfl
    | cons b bs =>
      unfold lcp
      by_cases h : a = b
      · subst h
        simp [ih bs]
      · have hne : b ≠ a := Ne.symm h
        simp [h, hne]

/-- `lcp` is idempotent (`lca(v, v) = v`). -/
@[simp]
theorem lcp_self (p : List ℕ) : lcp p p = p := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [lcp, ih]

/-- Universal property of `lcp`: `r` is an ancestor of `lcp p q` iff `r` is a common ancestor of
`p` and `q`. -/
theorem prefix_lcp_iff {r p q : List ℕ} : r <+: lcp p q ↔ r <+: p ∧ r <+: q := by
  constructor
  · intro hr
    exact ⟨hr.trans (lcp_prefix_left p q), hr.trans (lcp_prefix_right p q)⟩
  · rintro ⟨hrp, hrq⟩
    induction r generalizing p q with
    | nil => exact List.nil_prefix
    | cons x xs ih =>
      rcases hrp with ⟨rp, hrp⟩
      rcases hrq with ⟨rq, hrq⟩
      cases p with
      | nil => cases hrp
      | cons a as =>
        cases q with
        | nil => cases hrq
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at hrp hrq
          rcases hrp with ⟨rfl, rfl⟩
          rcases hrq with ⟨rfl, rfl⟩
          simp only [lcp, ↓reduceIte]
          rcases ih ⟨rp, rfl⟩ ⟨rq, rfl⟩ with ⟨rest, hrest⟩
          exact ⟨rest, by simp [hrest]⟩

/-- Any two prefixes of the same list are comparable under prefix order. -/
private theorem prefix_total_of_prefix {u v w : List ℕ} (hu : u <+: w) (hv : v <+: w) :
    u <+: v ∨ v <+: u := by
  induction u generalizing v w with
  | nil => exact Or.inl List.nil_prefix
  | cons a as ih =>
    cases v with
    | nil => exact Or.inr List.nil_prefix
    | cons b bs =>
      cases w with
      | nil =>
        rcases hu with ⟨r, hr⟩
        cases hr
      | cons c cs =>
        rcases hu with ⟨ru, hru⟩
        rcases hv with ⟨rv, hrv⟩
        simp only [List.cons_append, List.cons.injEq] at hru hrv
        rcases hru with ⟨rfl, hru⟩
        rcases hrv with ⟨rfl, hrv⟩
        rcases ih ⟨ru, hru⟩ ⟨rv, hrv⟩ with h | h
        · left
          rcases h with ⟨t, ht⟩
          exact ⟨t, by simp [ht]⟩
        · right
          rcases h with ⟨t, ht⟩
          exact ⟨t, by simp [ht]⟩

/-- **LCA ultrametric prefix property**: for any three tree addresses `p, q, r`, either
`lcp p q` or `lcp q r` is an ancestor of `lcp p r`. -/
theorem lcp_ultrametric (p q r : List ℕ) :
    lcp p q <+: lcp p r ∨ lcp q r <+: lcp p r := by
  rcases prefix_total_of_prefix (lcp_prefix_right p q) (lcp_prefix_left q r) with h | h
  · left
    exact prefix_lcp_iff.mpr ⟨lcp_prefix_left p q, h.trans (lcp_prefix_right q r)⟩
  · right
    exact prefix_lcp_iff.mpr ⟨h.trans (lcp_prefix_left p q), lcp_prefix_right q r⟩

/-- The LCA of two valid addresses in `t` is itself a valid address in `t`. -/
theorem isValidPos_lcp {t : LabeledTree α} {p q : List ℕ} (hp : t.IsValidPos p) :
    t.IsValidPos (lcp p q) :=
  isValidPos_of_prefix (lcp_prefix_left p q) hp

/-- Merge-tree scalar monotonicity (`main.tex:197`): every child vertex has scalar value at most
that of its parent (so the root is the global maximum and leaves are local minima). -/
def IsMergeTreeMonotone : LabeledTree ℝ → Prop
  | .node x cs => ∀ c ∈ cs, c.rootLabel ≤ x ∧ IsMergeTreeMonotone c

/-- `IsMergeTreeMonotone` unfolding at a node. -/
theorem isMergeTreeMonotone_node {x : ℝ} {cs : List (LabeledTree ℝ)} :
    (LabeledTree.node x cs).IsMergeTreeMonotone ↔
      ∀ c ∈ cs, c.rootLabel ≤ x ∧ c.IsMergeTreeMonotone := by
  rw [IsMergeTreeMonotone]

/-- In a monotone merge tree, every subtree at a valid address is also monotone. -/
theorem isMergeTreeMonotone_subtreeAt {t : LabeledTree ℝ} (ht : t.IsMergeTreeMonotone)
    {p : List ℕ} (hp : t.IsValidPos p) : (t.subtreeAt p hp).IsMergeTreeMonotone := by
  induction p generalizing t with
  | nil => exact ht
  | cons i ps ih =>
    cases t with
    | node x cs =>
      rw [isMergeTreeMonotone_node] at ht
      simp only [IsValidPos, get?] at hp
      cases hget : cs[i]? with
      | none => simp [hget] at hp
      | some c =>
        simp only [hget] at hp
        have hmem : c ∈ cs := List.mem_of_getElem? hget
        have hc : c.IsMergeTreeMonotone := (ht c hmem).2
        simpa [subtreeAt, get?, hget] using ih hc hp

/-- In a monotone merge tree, every vertex has scalar value at most the root value. -/
theorem labelAt_le_root {t : LabeledTree ℝ} (ht : t.IsMergeTreeMonotone)
    {p : List ℕ} (hp : t.IsValidPos p) : t.labelAt p hp ≤ t.rootLabel := by
  induction p generalizing t with
  | nil => exact le_rfl
  | cons i ps ih =>
    cases t with
    | node x cs =>
      rw [isMergeTreeMonotone_node] at ht
      simp only [IsValidPos, get?] at hp
      cases hget : cs[i]? with
      | none => simp [hget] at hp
      | some c =>
        simp only [hget] at hp
        have hmem : c ∈ cs := List.mem_of_getElem? hget
        have hcle : c.rootLabel ≤ x := (ht c hmem).1
        have hcm : c.IsMergeTreeMonotone := (ht c hmem).2
        have hrec : c.labelAt ps hp ≤ c.rootLabel := ih hcm hp
        have hEq : (LabeledTree.node x cs).labelAt (i :: ps)
            (by simpa [IsValidPos, get?, hget] using hp) = c.labelAt ps hp := by
          simp [labelAt, subtreeAt, get?, hget]
        exact (hEq ▸ hrec).trans hcle

/-- In a monotone merge tree, descendants have scalar values at most their ancestors' values. -/
theorem labelAt_le_of_prefix {t : LabeledTree ℝ} (ht : t.IsMergeTreeMonotone)
    {p q : List ℕ} (hpq : p <+: q) (hp : t.IsValidPos p) (hq : t.IsValidPos q) :
    t.labelAt q hq ≤ t.labelAt p hp := by
  rcases hpq with ⟨r, rfl⟩
  have hsub_mono : (t.subtreeAt p hp).IsMergeTreeMonotone :=
    isMergeTreeMonotone_subtreeAt ht hp
  have hr_valid : (t.subtreeAt p hp).IsValidPos r := by
    simp only [IsValidPos, get?_append] at hq
    cases htp : t.get? p with
    | none =>
      simp [IsValidPos, htp] at hp
    | some s =>
      simp only [htp, Option.bind_some] at hq
      simpa [IsValidPos, subtreeAt, htp] using hq
  have hEq : t.labelAt (p ++ r) hq = (t.subtreeAt p hp).labelAt r hr_valid := by
    simp only [labelAt, subtreeAt]
    have htp : t.get? p = some (t.subtreeAt p hp) := Option.some_get hp |>.symm
    have hget : t.get? (p ++ r) = (t.subtreeAt p hp).get? r := by
      rw [get?_append, htp, Option.bind_some]
    congr 1
    exact Option.get_of_eq_some _ (hget.trans (Option.some_get hr_valid).symm)
  rw [hEq]
  exact labelAt_le_root hsub_mono hr_valid

/-- Annotate every vertex of `t` with a function of its root-to-node address `p` and label. -/
def mapWithPosAux (f : List ℕ → α → β) : List ℕ → LabeledTree α → LabeledTree β
  | pref, .node x cs => .node (f pref x) (go pref 0 cs)
where
  /-- Map over indexed children, extending the address prefix. -/
  go (pref : List ℕ) (idx : ℕ) : List (LabeledTree α) → List (LabeledTree β)
    | [] => []
    | c :: cs => mapWithPosAux f (pref ++ [idx]) c :: go pref (idx + 1) cs

/-- `mapWithPosAux` preserves tree size. -/
theorem size_mapWithPosAux (f : List ℕ → α → β) (pref : List ℕ) (t : LabeledTree α) :
    (mapWithPosAux f pref t).size = t.size := by
  cases t with
  | node x cs =>
    rw [mapWithPosAux, size_node, size_node]
    congr 1
    suffices h : ∀ (idx : ℕ) (l : List (LabeledTree α)),
        (∀ c ∈ l, ∀ p', (mapWithPosAux f p' c).size = c.size) →
        ((mapWithPosAux.go f pref idx l).map size).sum = (l.map size).sum by
      exact h 0 cs fun c hc p' => size_mapWithPosAux f p' c
    intro idx l
    induction l generalizing idx with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      simp only [mapWithPosAux.go, List.map_cons, List.sum_cons]
      rw [h a (List.mem_cons_self ..), ih (idx + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))]
termination_by sizeOf t

/-- `mapWithPosAux` preserves `IsBinary`. -/
theorem isBinary_mapWithPosAux (f : List ℕ → α → β) (pref : List ℕ) {t : LabeledTree α}
    (ht : t.IsBinary) : (mapWithPosAux f pref t).IsBinary := by
  cases t with
  | node x cs =>
    rw [mapWithPosAux, isBinary_node]
    rw [isBinary_node] at ht
    have hlen : ∀ (idx : ℕ) (l : List (LabeledTree α)),
        (mapWithPosAux.go f pref idx l).length = l.length := by
      intro idx l
      induction l generalizing idx with
      | nil => rfl
      | cons a as ih => simp [mapWithPosAux.go, ih]
    have hmem : ∀ (idx : ℕ) (l : List (LabeledTree α)),
        (∀ c ∈ l, c.IsBinary) →
        (∀ c ∈ l, ∀ p', c.IsBinary → (mapWithPosAux f p' c).IsBinary) →
        ∀ c' ∈ mapWithPosAux.go f pref idx l, c'.IsBinary := by
      intro idx l
      induction l generalizing idx with
      | nil => intro _ _ _ h; cases h
      | cons a as ih =>
        intro hb hrec c' hc'
        simp only [mapWithPosAux.go, List.mem_cons] at hc'
        rcases hc' with rfl | htail
        · exact hrec a (List.mem_cons_self ..) _ (hb a (List.mem_cons_self ..))
        · exact ih (idx + 1) (fun c hc => hb c (List.mem_cons_of_mem _ hc))
            (fun c hc => hrec c (List.mem_cons_of_mem _ hc)) c' htail
    exact ⟨by rw [hlen]; exact ht.1,
      hmem 0 cs ht.2 (fun c hc p' hcb => isBinary_mapWithPosAux f p' hcb)⟩
termination_by sizeOf t

end LabeledTree

/-! ### Labeled Merge Trees and Geometry-Aware Interleaving Distance `d_I` -/

/-- A labeled merge tree with `n` labels (`main.tex:200-206`, Gasparovic et al. 2019, Def. 2.2):
a combinatorial merge tree with monotone vertex heights `f : V(T) → ℝ` and a labeling map
`π : Fin n → V(T)` surjective on the set of leaves. -/
@[ext]
structure LabeledMergeTree (n : ℕ) where
  /-- The underlying rooted tree carrying scalar field values at every vertex. -/
  tree : LabeledTree ℝ
  /-- Scalar values increase monotonically from leaves toward the root. -/
  monotone : tree.IsMergeTreeMonotone
  /-- Labeling map `π : Fin n → V(T)` represented by valid root-to-node addresses. -/
  label : Fin n → List ℕ
  /-- Every label maps to a valid vertex of `tree`. -/
  label_valid : ∀ i, tree.IsValidPos (label i)
  /-- Every leaf of `tree` receives at least one label (allowing multiple labels per node). -/
  surj_leaves : ∀ p, tree.IsLeafPos p → ∃ i, label i = p

namespace LabeledMergeTree

variable {n : ℕ}

/-- The finite set of labels assigned to the vertex at address `p` (supporting multi-label nodes,
`main.tex:204, 444-446`). -/
def nodeLabels (T : LabeledMergeTree n) (p : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => T.label i = p

/-- Every leaf vertex of a labeled merge tree has a nonempty label set. -/
theorem nodeLabels_nonempty_of_isLeafPos (T : LabeledMergeTree n) {p : List ℕ}
    (hp : T.tree.IsLeafPos p) : (T.nodeLabels p).Nonempty := by
  obtain ⟨i, hi⟩ := T.surj_leaves p hp
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Convert a labeled merge tree into a `LabeledTree (Finset (Fin n))` carrying each node's label
set, directly feeding the subpath signature (Section 4.1) and RMH (Section 4.2) algorithms. -/
def toLabelSetTree (T : LabeledMergeTree n) : LabeledTree (Finset (Fin n)) :=
  LabeledTree.mapWithPosAux (fun p _ => T.nodeLabels p) [] T.tree

/-- `toLabelSetTree` preserves the number of vertices. -/
theorem size_toLabelSetTree (T : LabeledMergeTree n) :
    T.toLabelSetTree.size = T.tree.size :=
  LabeledTree.size_mapWithPosAux _ [] T.tree

/-- `toLabelSetTree` preserves the binary-tree property. -/
theorem isBinary_toLabelSetTree {T : LabeledMergeTree n} (hbin : T.tree.IsBinary) :
    T.toLabelSetTree.IsBinary :=
  LabeledTree.isBinary_mapWithPosAux _ [] hbin

/-- The induced LCA matrix `M_{ij} = f(lca(π(i), π(j)))` of a labeled merge tree
(`main.tex:226`). -/
def inducedMatrix (T : LabeledMergeTree n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    T.tree.labelAt (LabeledTree.lcp (T.label i) (T.label j))
      (LabeledTree.isValidPos_lcp (T.label_valid i))

/-- Explicit entry formula for `inducedMatrix`. -/
theorem inducedMatrix_apply (T : LabeledMergeTree n) (i j : Fin n) :
    T.inducedMatrix i j =
      T.tree.labelAt (LabeledTree.lcp (T.label i) (T.label j))
        (LabeledTree.isValidPos_lcp (T.label_valid i)) := by rfl

/-- The induced matrix `M` is symmetric (`M_{ij} = M_{ji}`). -/
theorem inducedMatrix_symm (T : LabeledMergeTree n) (i j : Fin n) :
    T.inducedMatrix i j = T.inducedMatrix j i := by
  simp only [inducedMatrix_apply]
  have hcomm : LabeledTree.lcp (T.label i) (T.label j) =
      LabeledTree.lcp (T.label j) (T.label i) :=
    LabeledTree.lcp_comm _ _
  congr 1

/-- Diagonal entries of `M` recover the vertex scalar values `M_{ii} = f(π(i))`. -/
theorem inducedMatrix_diag (T : LabeledMergeTree n) (i : Fin n) :
    T.inducedMatrix i i = T.tree.labelAt (T.label i) (T.label_valid i) := by
  simp only [inducedMatrix_apply]
  have hself : LabeledTree.lcp (T.label i) (T.label i) = T.label i :=
    LabeledTree.lcp_self _
  congr 1

/-- Off-diagonal entries dominate diagonal entries (`max (M_{ii}) (M_{jj}) ≤ M_{ij}`). -/
theorem inducedMatrix_ge_diag (T : LabeledMergeTree n) (i j : Fin n) :
    max (T.inducedMatrix i i) (T.inducedMatrix j j) ≤ T.inducedMatrix i j := by
  rw [max_le_iff, inducedMatrix_diag, inducedMatrix_diag, inducedMatrix_apply]
  refine ⟨?_, ?_⟩
  · exact LabeledTree.labelAt_le_of_prefix T.monotone
      (LabeledTree.lcp_prefix_left _ _) _ (T.label_valid i)
  · exact LabeledTree.labelAt_le_of_prefix T.monotone
      (LabeledTree.lcp_prefix_right _ _) _ (T.label_valid j)

/-- **Ultrametric inequality for the induced matrix**: `M_{ik} ≤ max (M_{ij}) (M_{jk})` for all
labels `i, j, k`. -/
theorem inducedMatrix_ultrametric (T : LabeledMergeTree n) (i j k : Fin n) :
    T.inducedMatrix i k ≤ max (T.inducedMatrix i j) (T.inducedMatrix j k) := by
  rw [le_max_iff]
  rcases LabeledTree.lcp_ultrametric (T.label i) (T.label j) (T.label k) with h | h
  · left
    exact LabeledTree.labelAt_le_of_prefix T.monotone h _ _
  · right
    exact LabeledTree.labelAt_le_of_prefix T.monotone h _ _

end LabeledMergeTree

/-- **Geometry-aware interleaving / `L^∞` cophenetic distance `d_I`** (`main.tex:225-227`):
`d_I(T₁, T₂) = ‖M₁ - M₂‖_∞ = max_{i, j} |M₁(i, j) - M₂(i, j)|` (guarded as `0` when `n = 0`). -/
def copheneticDist {n : ℕ} (T₁ T₂ : LabeledMergeTree n) : ℝ :=
  if h : 0 < n then
    (Finset.univ : Finset (Fin n × Fin n)).sup'
      ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩
      fun p => |T₁.inducedMatrix p.1 p.2 - T₂.inducedMatrix p.1 p.2|
  else 0

/-- Every entrywise difference `|M₁(i, j) - M₂(i, j)|` is bounded above by `copheneticDist`. -/
theorem abs_inducedMatrix_sub_le_copheneticDist {n : ℕ} (T₁ T₂ : LabeledMergeTree n)
    (i j : Fin n) :
    |T₁.inducedMatrix i j - T₂.inducedMatrix i j| ≤ copheneticDist T₁ T₂ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [copheneticDist, hn, ↓reduceDIte]
  exact Finset.le_sup' (f := fun p : Fin n × Fin n =>
    |T₁.inducedMatrix p.1 p.2 - T₂.inducedMatrix p.1 p.2|) (Finset.mem_univ (i, j))

/-- `copheneticDist` is nonnegative. -/
theorem copheneticDist_nonneg {n : ℕ} (T₁ T₂ : LabeledMergeTree n) :
    0 ≤ copheneticDist T₁ T₂ := by
  by_cases h : 0 < n
  · exact (abs_nonneg _).trans
      (abs_inducedMatrix_sub_le_copheneticDist T₁ T₂ ⟨0, h⟩ ⟨0, h⟩)
  · simp [copheneticDist, h]

/-- `copheneticDist` of a labeled merge tree to itself is `0`. -/
@[simp]
theorem copheneticDist_self {n : ℕ} (T : LabeledMergeTree n) :
    copheneticDist T T = 0 := by
  by_cases h : 0 < n
  · refine le_antisymm ?_ (copheneticDist_nonneg T T)
    simp only [copheneticDist, h, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun p _ => ?_
    simp
  · simp [copheneticDist, h]

/-- `copheneticDist` is symmetric. -/
theorem copheneticDist_comm {n : ℕ} (T₁ T₂ : LabeledMergeTree n) :
    copheneticDist T₁ T₂ = copheneticDist T₂ T₁ := by
  by_cases h : 0 < n
  · simp only [copheneticDist, h, ↓reduceDIte]
    congr 1
    ext p
    exact abs_sub_comm _ _
  · simp [copheneticDist, h]

/-- `copheneticDist` satisfies the triangle inequality. -/
theorem copheneticDist_triangle {n : ℕ} (T₁ T₂ T₃ : LabeledMergeTree n) :
    copheneticDist T₁ T₃ ≤ copheneticDist T₁ T₂ + copheneticDist T₂ T₃ := by
  by_cases h : 0 < n
  · have hL : copheneticDist T₁ T₃ =
        (Finset.univ : Finset (Fin n × Fin n)).sup'
          ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩
          fun p => |T₁.inducedMatrix p.1 p.2 - T₃.inducedMatrix p.1 p.2| := by
      simp only [copheneticDist, h, ↓reduceDIte]
    rw [hL]
    refine Finset.sup'_le _ _ fun p _ => ?_
    calc
      |T₁.inducedMatrix p.1 p.2 - T₃.inducedMatrix p.1 p.2|
          ≤ |T₁.inducedMatrix p.1 p.2 - T₂.inducedMatrix p.1 p.2| +
            |T₂.inducedMatrix p.1 p.2 - T₃.inducedMatrix p.1 p.2| := abs_sub_le _ _ _
      _ ≤ copheneticDist T₁ T₂ + copheneticDist T₂ T₃ :=
          add_le_add (abs_inducedMatrix_sub_le_copheneticDist T₁ T₂ p.1 p.2)
            (abs_inducedMatrix_sub_le_copheneticDist T₂ T₃ p.1 p.2)
  · simp [copheneticDist, h]

/-- `copheneticDist T₁ T₂ = 0` if and only if the induced matrices `M₁` and `M₂` coincide. -/
theorem copheneticDist_eq_zero_iff {n : ℕ} {T₁ T₂ : LabeledMergeTree n} :
    copheneticDist T₁ T₂ = 0 ↔ T₁.inducedMatrix = T₂.inducedMatrix := by
  constructor
  · intro h0
    ext i j
    have hle := abs_inducedMatrix_sub_le_copheneticDist T₁ T₂ i j
    rw [h0] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · intro hM
    by_cases h : 0 < n
    · refine le_antisymm ?_ (copheneticDist_nonneg T₁ T₂)
      simp only [copheneticDist, h, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun p _ => ?_
      rw [hM, sub_self, abs_zero]
    · simp [copheneticDist, h]

/-! ### Non-Degenerate Labeled Merge Tree Witness -/

/-- Non-degenerate 3-node, 4-label merge tree modeled on Figure 1(c) (`main.tex:213`):
root `a` (value `5`, labels `{2, 3}`), leaf `b` (value `2`, label `{1}`), and leaf `c`
(value `1`, label `{0}`), together with a perturbed tree verifying strict positivity of
`copheneticDist` and multi-label node support. -/
theorem labeledMergeTree_nonvacuity_witness :
    ∃ T₁ T₂ : LabeledMergeTree 4,
      T₁.tree.size = 3 ∧
      T₁.tree.IsBinary ∧
      (T₁.nodeLabels []).card = 2 ∧
      copheneticDist T₁ T₂ = 1 := by
  let tree₁ : LabeledTree ℝ := .node 5 [.node 1 [], .node 2 []]
  let tree₂ : LabeledTree ℝ := .node 6 [.node 1 [], .node 2 []]
  let lbl : Fin 4 → List ℕ
    | ⟨0, _⟩ => [0]
    | ⟨1, _⟩ => [1]
    | ⟨2, _⟩ => []
    | ⟨3, _⟩ => []
  have hmono₁ : tree₁.IsMergeTreeMonotone := by
    simp only [tree₁, LabeledTree.isMergeTreeMonotone_node, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro c (rfl | rfl)
    · refine ⟨by simp [LabeledTree.rootLabel], ?_⟩
      simp [LabeledTree.isMergeTreeMonotone_node]
    · refine ⟨by simp only [LabeledTree.rootLabel]; norm_num, ?_⟩
      simp [LabeledTree.isMergeTreeMonotone_node]
  have hmono₂ : tree₂.IsMergeTreeMonotone := by
    simp only [tree₂, LabeledTree.isMergeTreeMonotone_node, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro c (rfl | rfl)
    · refine ⟨by simp [LabeledTree.rootLabel], ?_⟩
      simp [LabeledTree.isMergeTreeMonotone_node]
    · refine ⟨by simp only [LabeledTree.rootLabel]; norm_num, ?_⟩
      simp [LabeledTree.isMergeTreeMonotone_node]
  have hval₁ : ∀ i : Fin 4, tree₁.IsValidPos (lbl i) := by
    intro i; fin_cases i <;> decide
  have hval₂ : ∀ i : Fin 4, tree₂.IsValidPos (lbl i) := by
    intro i; fin_cases i <;> decide
  have hsurj₁ : ∀ p, tree₁.IsLeafPos p → ∃ i, lbl i = p := by
    rintro p ⟨hp, hch⟩
    cases p with
    | nil => simp [tree₁, LabeledTree.subtreeAt, LabeledTree.children] at hch
    | cons a rest =>
      cases a with
      | zero =>
        cases rest with
        | nil => exact ⟨⟨0, by omega⟩, rfl⟩
        | cons b bs => simp [tree₁, LabeledTree.IsValidPos, LabeledTree.get?] at hp
      | succ a' =>
        cases a' with
        | zero =>
          cases rest with
          | nil => exact ⟨⟨1, by omega⟩, rfl⟩
          | cons b bs => simp [tree₁, LabeledTree.IsValidPos, LabeledTree.get?] at hp
        | succ a'' => simp [tree₁, LabeledTree.IsValidPos, LabeledTree.get?] at hp
  have hsurj₂ : ∀ p, tree₂.IsLeafPos p → ∃ i, lbl i = p := by
    rintro p ⟨hp, hch⟩
    cases p with
    | nil => simp [tree₂, LabeledTree.subtreeAt, LabeledTree.children] at hch
    | cons a rest =>
      cases a with
      | zero =>
        cases rest with
        | nil => exact ⟨⟨0, by omega⟩, rfl⟩
        | cons b bs => simp [tree₂, LabeledTree.IsValidPos, LabeledTree.get?] at hp
      | succ a' =>
        cases a' with
        | zero =>
          cases rest with
          | nil => exact ⟨⟨1, by omega⟩, rfl⟩
          | cons b bs => simp [tree₂, LabeledTree.IsValidPos, LabeledTree.get?] at hp
        | succ a'' => simp [tree₂, LabeledTree.IsValidPos, LabeledTree.get?] at hp
  let T₁ : LabeledMergeTree 4 := ⟨tree₁, hmono₁, lbl, hval₁, hsurj₁⟩
  let T₂ : LabeledMergeTree 4 := ⟨tree₂, hmono₂, lbl, hval₂, hsurj₂⟩
  refine ⟨T₁, T₂, ?_, ?_, ?_, ?_⟩
  · simp [T₁, tree₁, LabeledTree.size_node]
  · simp only [T₁, tree₁, LabeledTree.isBinary_node, List.length_cons, List.length_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨by omega, ?_⟩
    rintro c (rfl | rfl) <;> simp [LabeledTree.isBinary_node]
  · have hset : T₁.nodeLabels [] = {⟨2, by omega⟩, ⟨3, by omega⟩} := by
      ext i
      fin_cases i <;> simp [T₁, LabeledMergeTree.nodeLabels, lbl]
    rw [hset]
    decide
  · refine le_antisymm ?_ ?_
    · have h4 : 0 < (4 : ℕ) := by omega
      simp only [copheneticDist, h4, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ => ?_
      fin_cases i <;> fin_cases j <;>
        simp [T₁, T₂, tree₁, tree₂, lbl, LabeledMergeTree.inducedMatrix_apply,
          LabeledTree.lcp, LabeledTree.labelAt, LabeledTree.subtreeAt, LabeledTree.get?,
          LabeledTree.rootLabel] <;> norm_num
    · have hge := abs_inducedMatrix_sub_le_copheneticDist T₁ T₂ ⟨0, by omega⟩ ⟨1, by omega⟩
      have hcalc : |T₁.inducedMatrix ⟨0, by omega⟩ ⟨1, by omega⟩ -
          T₂.inducedMatrix ⟨0, by omega⟩ ⟨1, by omega⟩| = 1 := by
        simp [T₁, T₂, tree₁, tree₂, lbl, LabeledMergeTree.inducedMatrix_apply,
          LabeledTree.lcp, LabeledTree.labelAt, LabeledTree.subtreeAt,
          LabeledTree.rootLabel]
        norm_num
      linarith

end Papers.arxiv_2409_08519
