module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v2), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13381.HSS

/-!
# Subtree Walk Decomposition and Column-Generator Identities on Binary Cluster Trees

Establishes unique-path decompositions, subtree walk-evaluation restrictions, and recursive
column-generator (`tallQ`) identities on `HSSBinTree` for the binary-tree TSS-to-HSS unification
in Sections 2.2 and 3.4 of Govindarajan and Chandrasekaran, *Tree Semi-separable Matrices*
(`arXiv:2402.13381v2`), under standard Lean axioms.

## Main declarations

- **Subtree walk lifts & unique paths**: `leftWalk`, `rightWalk`,
  `uniquePath_branch_inl_inl`, `uniquePath_branch_inr_inr`,
  `uniquePath_branch_inr_inl`, `uniquePath_branch_inl_inr`,
  `uniquePath_leafNode_root_branch_inl`, `uniquePath_leafNode_root_branch_inr`.
- **Walk evaluation & recursive `tallQ` identities**: `evalWalk_leftWalk`, `evalWalk_rightWalk`,
  `leafDimCast`, `leafDimCast_sigmaLeafEquiv`,
  `tallQ_toHSSChildTree_branch_left`, `tallQ_toHSSChildTree_branch_right`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.13381v2`):
`\label{sec:HSS}`, and `\label{sec:HSSandSSSandTSS}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

section HSSWalks

/-- Lift a walk in the left child tree `tL.graph` into `(HSSBinTree.branch tL tR).graph`. -/
def leftWalk {tL tR : HSSBinTree} {u v : tL.Node} (p : tL.graph.Walk u v) :
    (HSSBinTree.branch tL tR).graph.Walk (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inl v)) :=
  p.map (HSSBinTree.graphLeftHom tL tR)

theorem leftWalk_def {tL tR : HSSBinTree} {u v : tL.Node} (p : tL.graph.Walk u v) :
    leftWalk (tR := tR) p = p.map (HSSBinTree.graphLeftHom tL tR) := rfl

/-- Lift a walk in the right child tree `tR.graph` into `(HSSBinTree.branch tL tR).graph`. -/
def rightWalk {tL tR : HSSBinTree} {u v : tR.Node} (p : tR.graph.Walk u v) :
    (HSSBinTree.branch tL tR).graph.Walk (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) :=
  p.map (HSSBinTree.graphRightHom tL tR)

theorem rightWalk_def {tL tR : HSSBinTree} {u v : tR.Node} (p : tR.graph.Walk u v) :
    rightWalk (tL := tL) p = p.map (HSSBinTree.graphRightHom tL tR) := rfl

private lemma isPath_leftWalk {tL tR : HSSBinTree} {u v : tL.Node} {p : tL.graph.Walk u v}
    (hp : p.IsPath) : (leftWalk (tR := tR) p).IsPath :=
  SimpleGraph.Walk.IsPath.map (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)) hp

private lemma isPath_rightWalk {tL tR : HSSBinTree} {u v : tR.Node} {p : tR.graph.Walk u v}
    (hp : p.IsPath) : (rightWalk (tL := tL) p).IsPath :=
  SimpleGraph.Walk.IsPath.map (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)) hp

private lemma mem_support_leftWalk {tL tR : HSSBinTree} {u v : tL.Node} {p : tL.graph.Walk u v} :
    ∀ x ∈ (leftWalk (tR := tR) p).support, ∃ y : tL.Node, x = Sum.inr (Sum.inl y) := by
  intro x hx
  have hsup : (leftWalk (tR := tR) p).support = p.support.map (HSSBinTree.graphLeftHom tL tR) :=
    SimpleGraph.Walk.support_map _ _
  rw [hsup, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx; exact ⟨y, rfl⟩

private lemma mem_support_rightWalk {tL tR : HSSBinTree} {u v : tR.Node} {p : tR.graph.Walk u v} :
    ∀ x ∈ (rightWalk (tL := tL) p).support, ∃ y : tR.Node, x = Sum.inr (Sum.inr y) := by
  intro x hx
  have hsup : (rightWalk (tL := tL) p).support = p.support.map (HSSBinTree.graphRightHom tL tR) :=
    SimpleGraph.Walk.support_map _ _
  rw [hsup, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx; exact ⟨y, rfl⟩

/-- Unique tree path between two nodes in the left subtree of `HSSBinTree.branch tL tR`. -/
theorem uniquePath_branch_inl_inl {tL tR : HSSBinTree} (u v : tL.Node) :
    (HSSBinTree.branch tL tR).isTree_graph.uniquePath (Sum.inr (Sum.inl u))
        (Sum.inr (Sum.inl v)) =
      leftWalk (tL.isTree_graph.uniquePath u v) :=
  ((HSSBinTree.branch tL tR).isTree_graph.uniquePath_eq_of_isPath
    (isPath_leftWalk (tL.isTree_graph.uniquePath_isPath u v))).symm

/-- Unique tree path between two nodes in the right subtree of `HSSBinTree.branch tL tR`. -/
theorem uniquePath_branch_inr_inr {tL tR : HSSBinTree} (u v : tR.Node) :
    (HSSBinTree.branch tL tR).isTree_graph.uniquePath (Sum.inr (Sum.inr u))
        (Sum.inr (Sum.inr v)) =
      rightWalk (tR.isTree_graph.uniquePath u v) :=
  ((HSSBinTree.branch tL tR).isTree_graph.uniquePath_eq_of_isPath
    (isPath_rightWalk (tR.isTree_graph.uniquePath_isPath u v))).symm

private lemma isPath_append {V : Type*} {G : SimpleGraph V} {u v w : V} :
    ∀ {p : G.Walk u v} {q : G.Walk v w}, p.IsPath → q.IsPath →
      (∀ x ∈ p.support, ∀ y ∈ q.support.tail, x ≠ y) → (p.append q).IsPath
  | .nil, _, _, hq, _ => hq
  | .cons _ _, q, hp, hq, hdisj => by
    refine SimpleGraph.Walk.IsPath.cons (isPath_append hp.of_cons hq fun x hx y hy hxy ↦
      hdisj x (List.mem_cons_of_mem _ hx) y hy hxy) fun hm ↦ ?_
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hm
    rcases hm with hm₁ | hm₂
    · exact (List.nodup_cons.mp (by simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup)).1
        hm₁
    · exact hdisj _ List.mem_cons_self _ hm₂ rfl

/-- Unique tree path from a right-subtree node to a left-subtree node via the branch root. -/
theorem uniquePath_branch_inr_inl {tL tR : HSSBinTree} (bR : tR.Node) (aL : tL.Node) :
    (HSSBinTree.branch tL tR).isTree_graph.uniquePath (Sum.inr (Sum.inr bR))
        (Sum.inr (Sum.inl aL)) =
      (rightWalk (tR.isTree_graph.uniquePath bR tR.root)).append
        (SimpleGraph.Walk.cons
          (by exact (rfl : tR.root = tR.root) :
            (HSSBinTree.branch tL tR).graph.Adj (Sum.inr (Sum.inr tR.root)) (Sum.inl ()))
          (SimpleGraph.Walk.cons
            (by exact (rfl : tL.root = tL.root) :
              (HSSBinTree.branch tL tR).graph.Adj (Sum.inl ()) (Sum.inr (Sum.inl tL.root)))
            (leftWalk (tL.isTree_graph.uniquePath tL.root aL)))) := by
  let pR := rightWalk (tL := tL) (tR.isTree_graph.uniquePath bR tR.root)
  let pL := leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root aL)
  let h₁ : (HSSBinTree.branch tL tR).graph.Adj (Sum.inr (Sum.inr tR.root)) (Sum.inl ()) :=
    (rfl : tR.root = tR.root)
  let h₂ : (HSSBinTree.branch tL tR).graph.Adj (Sum.inl ()) (Sum.inr (Sum.inl tL.root)) :=
    (rfl : tL.root = tL.root)
  let mid₀ : (HSSBinTree.branch tL tR).graph.Walk (Sum.inl ()) (Sum.inr (Sum.inl aL)) :=
    .cons h₂ pL
  have hpR := isPath_rightWalk (tL := tL) (tR.isTree_graph.uniquePath_isPath bR tR.root)
  have hpL := isPath_leftWalk (tR := tR) (tL.isTree_graph.uniquePath_isPath tL.root aL)
  have hmid₀ : mid₀.IsPath := SimpleGraph.Walk.IsPath.cons hpL fun hm ↦ by
    obtain ⟨y, hy⟩ := mem_support_leftWalk _ hm; exact absurd hy (by rintro ⟨⟩)
  have hmid : (SimpleGraph.Walk.cons h₁ mid₀).IsPath :=
    SimpleGraph.Walk.IsPath.cons hmid₀ fun hm ↦ by
      rcases List.mem_cons.mp hm with h | h
      · exact absurd h (by rintro ⟨⟩)
      · obtain ⟨y, hy⟩ := mem_support_leftWalk _ h; exact absurd (Sum.inr.inj hy) (by rintro ⟨⟩)
  have hdisj : ∀ x ∈ pR.support, ∀ y ∈ (SimpleGraph.Walk.cons h₁ mid₀).support.tail, x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    obtain ⟨yR, hyR⟩ := mem_support_rightWalk x hx
    change x ∈ Sum.inl () :: pL.support at hy
    rcases List.mem_cons.mp hy with h | h
    · rw [hyR] at h; exact absurd h (by rintro ⟨⟩)
    · obtain ⟨yL, hyL⟩ := mem_support_leftWalk _ h
      rw [hyR] at hyL; exact absurd (Sum.inr.inj hyL) (by rintro ⟨⟩)
  exact ((HSSBinTree.branch tL tR).isTree_graph.uniquePath_eq_of_isPath
    (isPath_append hpR hmid hdisj)).symm

/-- Unique tree path from a left-subtree node to a right-subtree node via the branch root. -/
theorem uniquePath_branch_inl_inr {tL tR : HSSBinTree} (bL : tL.Node) (aR : tR.Node) :
    (HSSBinTree.branch tL tR).isTree_graph.uniquePath (Sum.inr (Sum.inl bL))
        (Sum.inr (Sum.inr aR)) =
      (leftWalk (tL.isTree_graph.uniquePath bL tL.root)).append
        (SimpleGraph.Walk.cons
          (by exact (rfl : tL.root = tL.root) :
            (HSSBinTree.branch tL tR).graph.Adj (Sum.inr (Sum.inl tL.root)) (Sum.inl ()))
          (SimpleGraph.Walk.cons
            (by exact (rfl : tR.root = tR.root) :
              (HSSBinTree.branch tL tR).graph.Adj (Sum.inl ()) (Sum.inr (Sum.inr tR.root)))
            (rightWalk (tR.isTree_graph.uniquePath tR.root aR)))) := by
  let pL := leftWalk (tR := tR) (tL.isTree_graph.uniquePath bL tL.root)
  let pR := rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root aR)
  let h₁ : (HSSBinTree.branch tL tR).graph.Adj (Sum.inr (Sum.inl tL.root)) (Sum.inl ()) :=
    (rfl : tL.root = tL.root)
  let h₂ : (HSSBinTree.branch tL tR).graph.Adj (Sum.inl ()) (Sum.inr (Sum.inr tR.root)) :=
    (rfl : tR.root = tR.root)
  let mid₀ : (HSSBinTree.branch tL tR).graph.Walk (Sum.inl ()) (Sum.inr (Sum.inr aR)) :=
    .cons h₂ pR
  have hpL := isPath_leftWalk (tR := tR) (tL.isTree_graph.uniquePath_isPath bL tL.root)
  have hpR := isPath_rightWalk (tL := tL) (tR.isTree_graph.uniquePath_isPath tR.root aR)
  have hmid₀ : mid₀.IsPath := SimpleGraph.Walk.IsPath.cons hpR fun hm ↦ by
    obtain ⟨y, hy⟩ := mem_support_rightWalk _ hm; exact absurd hy (by rintro ⟨⟩)
  have hmid : (SimpleGraph.Walk.cons h₁ mid₀).IsPath :=
    SimpleGraph.Walk.IsPath.cons hmid₀ fun hm ↦ by
      rcases List.mem_cons.mp hm with h | h
      · exact absurd h (by rintro ⟨⟩)
      · obtain ⟨y, hy⟩ := mem_support_rightWalk _ h; exact absurd (Sum.inr.inj hy) (by rintro ⟨⟩)
  have hdisj : ∀ x ∈ pL.support, ∀ y ∈ (SimpleGraph.Walk.cons h₁ mid₀).support.tail, x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    obtain ⟨yL, hyL⟩ := mem_support_leftWalk x hx
    change x ∈ Sum.inl () :: pR.support at hy
    rcases List.mem_cons.mp hy with h | h
    · rw [hyL] at h; exact absurd h (by rintro ⟨⟩)
    · obtain ⟨yR, hyR⟩ := mem_support_rightWalk _ h
      rw [hyL] at hyR; exact absurd (Sum.inr.inj hyR) (by rintro ⟨⟩)
  exact ((HSSBinTree.branch tL tR).isTree_graph.uniquePath_eq_of_isPath
    (isPath_append hpL hmid hdisj)).symm

private lemma leftWalk_cons {tL tR : HSSBinTree} {u v w : tL.Node}
    (hadj : tL.graph.Adj u v) (q : tL.graph.Walk v w) :
    leftWalk (tR := tR) (SimpleGraph.Walk.cons hadj q) =
      SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
        (u := (Sum.inr (Sum.inl u) : (HSSBinTree.branch tL tR).Node))
        (v := (Sum.inr (Sum.inl v) : (HSSBinTree.branch tL tR).Node))
        (w := (Sum.inr (Sum.inl w) : (HSSBinTree.branch tL tR).Node))
        hadj (leftWalk (tR := tR) q) := rfl

private lemma rightWalk_cons {tL tR : HSSBinTree} {u v w : tR.Node}
    (hadj : tR.graph.Adj u v) (q : tR.graph.Walk v w) :
    rightWalk (tL := tL) (SimpleGraph.Walk.cons hadj q) =
      SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
        (u := (Sum.inr (Sum.inr u) : (HSSBinTree.branch tL tR).Node))
        (v := (Sum.inr (Sum.inr v) : (HSSBinTree.branch tL tR).Node))
        (w := (Sum.inr (Sum.inr w) : (HSSBinTree.branch tL tR).Node))
        hadj (rightWalk (tL := tL) q) := rfl

private lemma walkTransfer_leftWalk {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R) :
    ∀ {u i : tL.Node} (d : tL.graph.Dart) (hd : d.snd = u) (p : tL.graph.Walk u i),
      S.walkTransfer ⟨(Sum.inr (Sum.inl d.fst), Sum.inr (Sum.inl d.snd)), d.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inl x)) hd) (leftWalk (tR := tR) p) =
        S.restrictLeft.walkTransfer d hd p
  | _, _, _, hd, .nil => by cases hd; rfl
  | _, _, d, hd, .cons hadj q => by
    cases hd
    change S.walkTransfer ⟨(Sum.inr (Sum.inl d.snd), Sum.inr (Sum.inl _)), hadj⟩ rfl
          (leftWalk (tR := tR) q) *
        S.trans ⟨(Sum.inr (Sum.inl d.snd), Sum.inr (Sum.inl _)), hadj⟩
          ⟨(Sum.inr (Sum.inl d.fst), Sum.inr (Sum.inl d.snd)), d.adj⟩ rfl =
      S.restrictLeft.walkTransfer ⟨(d.snd, _), hadj⟩ rfl q *
        S.restrictLeft.trans ⟨(d.snd, _), hadj⟩ d rfl
    rw [walkTransfer_leftWalk S ⟨(d.snd, _), hadj⟩ rfl q]
    rfl

private lemma walkTransfer_rightWalk {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R) :
    ∀ {u i : tR.Node} (d : tR.graph.Dart) (hd : d.snd = u) (p : tR.graph.Walk u i),
      S.walkTransfer ⟨(Sum.inr (Sum.inr d.fst), Sum.inr (Sum.inr d.snd)), d.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inr x)) hd) (rightWalk (tL := tL) p) =
        S.restrictRight.walkTransfer d hd p
  | _, _, _, hd, .nil => by cases hd; rfl
  | _, _, d, hd, .cons hadj q => by
    cases hd
    change S.walkTransfer ⟨(Sum.inr (Sum.inr d.snd), Sum.inr (Sum.inr _)), hadj⟩ rfl
          (rightWalk (tL := tL) q) *
        S.trans ⟨(Sum.inr (Sum.inr d.snd), Sum.inr (Sum.inr _)), hadj⟩
          ⟨(Sum.inr (Sum.inr d.fst), Sum.inr (Sum.inr d.snd)), d.adj⟩ rfl =
      S.restrictRight.walkTransfer ⟨(d.snd, _), hadj⟩ rfl q *
        S.restrictRight.trans ⟨(d.snd, _), hadj⟩ d rfl
    rw [walkTransfer_rightWalk S ⟨(d.snd, _), hadj⟩ rfl q]
    rfl

/-- Evaluating a lifted walk in the left subtree agrees with `S.restrictLeft.evalWalk`. -/
theorem evalWalk_leftWalk {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R)
    {j i : tL.Node} (p : tL.graph.Walk j i) :
    S.evalWalk (leftWalk (tR := tR) p) = S.restrictLeft.evalWalk p := by
  cases p with
  | nil => rfl
  | @cons _ v _ hadj q =>
    change S.walkTransfer ⟨(Sum.inr (Sum.inl j), Sum.inr (Sum.inl v)), hadj⟩ rfl
          (leftWalk (tR := tR) q) *
        S.inp ⟨(Sum.inr (Sum.inl j), Sum.inr (Sum.inl v)), hadj⟩ =
      S.restrictLeft.walkTransfer ⟨(j, v), hadj⟩ rfl q * S.restrictLeft.inp ⟨(j, v), hadj⟩
    rw [walkTransfer_leftWalk S ⟨(j, v), hadj⟩ rfl q]
    rfl

/-- Evaluating a lifted walk in the right subtree agrees with `S.restrictRight.evalWalk`. -/
theorem evalWalk_rightWalk {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R)
    {j i : tR.Node} (p : tR.graph.Walk j i) :
    S.evalWalk (rightWalk (tL := tL) p) = S.restrictRight.evalWalk p := by
  cases p with
  | nil => rfl
  | @cons _ v _ hadj q =>
    change S.walkTransfer ⟨(Sum.inr (Sum.inr j), Sum.inr (Sum.inr v)), hadj⟩ rfl
          (rightWalk (tL := tL) q) *
        S.inp ⟨(Sum.inr (Sum.inr j), Sum.inr (Sum.inr v)), hadj⟩ =
      S.restrictRight.walkTransfer ⟨(j, v), hadj⟩ rfl q * S.restrictRight.inp ⟨(j, v), hadj⟩
    rw [walkTransfer_rightWalk S ⟨(j, v), hadj⟩ rfl q]
    rfl


/-- Canonical type cast identifying leaf block index `m a` with `t.extDim m (t.leafNode a)`. -/
def leafDimCast (t : HSSBinTree) (m : t.Leaf → Type*) (a : t.Leaf) :
    m a ≃ t.extDim m (t.leafNode a) :=
  Equiv.cast (by
    induction t with
    | leaf => cases a; rfl
    | branch tL tR ihL ihR =>
      rcases a with aL | aR
      · exact ihL (fun x ↦ m (Sum.inl x)) aL
      · exact ihR (fun x ↦ m (Sum.inr x)) aR)

@[simp] theorem leafDimCast_leaf (m : HSSBinTree.leaf.Leaf → Type*) (x : m ()) :
    leafDimCast .leaf m () x = x :=
  rfl

/-- `t.sigmaLeafEquiv` sends `(a, x)` to `(t.leafNode a, leafDimCast t m a x)`. -/
theorem leafDimCast_sigmaLeafEquiv (t : HSSBinTree) (m : t.Leaf → Type*)
    (a : t.Leaf) (x : m a) :
    t.sigmaLeafEquiv m ⟨a, x⟩ = ⟨t.leafNode a, leafDimCast t m a x⟩ := by
  induction t with
  | leaf => cases a; rfl
  | branch tL tR ihL ihR =>
    rcases a with aL | aR
    · have ih := ihL (fun x' ↦ m (Sum.inl x')) aL x
      change (⟨Sum.inr (Sum.inl (tL.sigmaLeafEquiv (fun x' ↦ m (Sum.inl x')) ⟨aL, x⟩).1),
          (tL.sigmaLeafEquiv (fun x' ↦ m (Sum.inl x')) ⟨aL, x⟩).2⟩ :
          Σ v : (HSSBinTree.branch tL tR).Node, (HSSBinTree.branch tL tR).extDim m v) = _
      rw [ih]; rfl
    · have ih := ihR (fun x' ↦ m (Sum.inr x')) aR x
      change (⟨Sum.inr (Sum.inr (tR.sigmaLeafEquiv (fun x' ↦ m (Sum.inr x')) ⟨aR, x⟩).1),
          (tR.sigmaLeafEquiv (fun x' ↦ m (Sum.inr x')) ⟨aR, x⟩).2⟩ :
          Σ v : (HSSBinTree.branch tL tR).Node, (HSSBinTree.branch tL tR).extDim m v) = _
      rw [ih]; rfl

private lemma uniquePath_root_leafNode_branch_inl {tL tR : HSSBinTree} (aL : tL.Leaf) :
    (HSSBinTree.branch tL tR).isTree_graph.uniquePath (HSSBinTree.branch tL tR).root
        ((HSSBinTree.branch tL tR).leafNode (Sum.inl aL)) =
      SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
        (u := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
        (v := (Sum.inr (Sum.inl tL.root) : (HSSBinTree.branch tL tR).Node))
        (w := (Sum.inr (Sum.inl (tL.leafNode aL)) : (HSSBinTree.branch tL tR).Node))
        (rfl : tL.root = tL.root)
        (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL))) := by
  have hpL := isPath_leftWalk (tR := tR)
    (tL.isTree_graph.uniquePath_isPath tL.root (tL.leafNode aL))
  have hcons : (SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
      (u := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
      (v := (Sum.inr (Sum.inl tL.root) : (HSSBinTree.branch tL tR).Node))
      (w := (Sum.inr (Sum.inl (tL.leafNode aL)) : (HSSBinTree.branch tL tR).Node))
      (rfl : tL.root = tL.root)
      (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL)))).IsPath := by
    refine SimpleGraph.Walk.IsPath.cons hpL fun hm ↦ ?_
    obtain ⟨_, hy⟩ := mem_support_leftWalk _ hm
    exact absurd hy (by rintro ⟨⟩)
  exact ((HSSBinTree.branch tL tR).isTree_graph.uniquePath_eq_of_isPath hcons).symm

private lemma uniquePath_root_leafNode_branch_inr {tL tR : HSSBinTree} (aR : tR.Leaf) :
    (HSSBinTree.branch tL tR).isTree_graph.uniquePath (HSSBinTree.branch tL tR).root
        ((HSSBinTree.branch tL tR).leafNode (Sum.inr aR)) =
      SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
        (u := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
        (v := (Sum.inr (Sum.inr tR.root) : (HSSBinTree.branch tL tR).Node))
        (w := (Sum.inr (Sum.inr (tR.leafNode aR)) : (HSSBinTree.branch tL tR).Node))
        (rfl : tR.root = tR.root)
        (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR))) := by
  have hpR := isPath_rightWalk (tL := tL)
    (tR.isTree_graph.uniquePath_isPath tR.root (tR.leafNode aR))
  have hcons : (SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
      (u := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
      (v := (Sum.inr (Sum.inr tR.root) : (HSSBinTree.branch tL tR).Node))
      (w := (Sum.inr (Sum.inr (tR.leafNode aR)) : (HSSBinTree.branch tL tR).Node))
      (rfl : tR.root = tR.root)
      (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR)))).IsPath := by
    refine SimpleGraph.Walk.IsPath.cons hpR fun hm ↦ ?_
    obtain ⟨_, hy⟩ := mem_support_rightWalk _ hm
    exact absurd hy (by rintro ⟨⟩)
  exact ((HSSBinTree.branch tL tR).isTree_graph.uniquePath_eq_of_isPath hcons).symm

/-- Unique upward path from a left-branch leaf to the root of `HSSBinTree.branch tL tR`. -/
theorem uniquePath_leafNode_root_branch_inl {tL tR : HSSBinTree} (aL : tL.Leaf) :
    (HSSBinTree.branch tL tR).isTree_graph.uniquePath
        ((HSSBinTree.branch tL tR).leafNode (Sum.inl aL)) (HSSBinTree.branch tL tR).root =
      (leftWalk (tR := tR) (tL.isTree_graph.uniquePath (tL.leafNode aL) tL.root)).append
        (SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
          (u := (Sum.inr (Sum.inl tL.root) : (HSSBinTree.branch tL tR).Node))
          (v := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
          (w := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
          (rfl : tL.root = tL.root) .nil) := by
  have hpL := isPath_leftWalk (tR := tR)
    (tL.isTree_graph.uniquePath_isPath (tL.leafNode aL) tL.root)
  let e : (HSSBinTree.branch tL tR).graph.Walk
      (Sum.inr (Sum.inl tL.root) : (HSSBinTree.branch tL tR).Node)
      (Sum.inl () : (HSSBinTree.branch tL tR).Node) :=
    SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
      (u := (Sum.inr (Sum.inl tL.root) : (HSSBinTree.branch tL tR).Node))
      (v := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
      (w := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
      (rfl : tL.root = tL.root) .nil
  have he : e.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil fun h ↦
    absurd (List.mem_singleton.mp h) (by rintro ⟨⟩)
  have hdisj : ∀ x ∈ (leftWalk (tR := tR)
      (tL.isTree_graph.uniquePath (tL.leafNode aL) tL.root)).support,
      ∀ y ∈ e.support.tail, x ≠ y := fun x hx y hy hxy ↦ by
    subst hxy
    obtain ⟨_, hyL⟩ := mem_support_leftWalk x hx
    change x ∈ [(Sum.inl () : (HSSBinTree.branch tL tR).Node)] at hy
    rw [List.mem_singleton.mp hy] at hyL
    exact absurd hyL (by rintro ⟨⟩)
  exact ((HSSBinTree.branch tL tR).isTree_graph.uniquePath_eq_of_isPath
    (isPath_append hpL he hdisj)).symm

/-- Unique upward path from a right-branch leaf to the root of `HSSBinTree.branch tL tR`. -/
theorem uniquePath_leafNode_root_branch_inr {tL tR : HSSBinTree} (aR : tR.Leaf) :
    (HSSBinTree.branch tL tR).isTree_graph.uniquePath
        ((HSSBinTree.branch tL tR).leafNode (Sum.inr aR)) (HSSBinTree.branch tL tR).root =
      (rightWalk (tL := tL) (tR.isTree_graph.uniquePath (tR.leafNode aR) tR.root)).append
        (SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
          (u := (Sum.inr (Sum.inr tR.root) : (HSSBinTree.branch tL tR).Node))
          (v := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
          (w := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
          (rfl : tR.root = tR.root) .nil) := by
  have hpR := isPath_rightWalk (tL := tL)
    (tR.isTree_graph.uniquePath_isPath (tR.leafNode aR) tR.root)
  let e : (HSSBinTree.branch tL tR).graph.Walk
      (Sum.inr (Sum.inr tR.root) : (HSSBinTree.branch tL tR).Node)
      (Sum.inl () : (HSSBinTree.branch tL tR).Node) :=
    SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL tR).graph)
      (u := (Sum.inr (Sum.inr tR.root) : (HSSBinTree.branch tL tR).Node))
      (v := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
      (w := (Sum.inl () : (HSSBinTree.branch tL tR).Node))
      (rfl : tR.root = tR.root) .nil
  have he : e.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil fun h ↦
    absurd (List.mem_singleton.mp h) (by rintro ⟨⟩)
  have hdisj : ∀ x ∈ (rightWalk (tL := tL)
      (tR.isTree_graph.uniquePath (tR.leafNode aR) tR.root)).support,
      ∀ y ∈ e.support.tail, x ≠ y := fun x hx y hy hxy ↦ by
    subst hxy
    obtain ⟨_, hyR⟩ := mem_support_rightWalk x hx
    change x ∈ [(Sum.inl () : (HSSBinTree.branch tL tR).Node)] at hy
    rw [List.mem_singleton.mp hy] at hyR
    exact absurd hyR (by rintro ⟨⟩)
  exact ((HSSBinTree.branch tL tR).isTree_graph.uniquePath_eq_of_isPath
    (isPath_append hpR he hdisj)).symm

private noncomputable def tallQSpec {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρ : t.graph.Dart → ℕ} {rOut : ℕ}
      (_ : TSSGenerator t.graph (t.extDim m) (t.extDim n) (fun d ↦ Fin (ρ d)) R)
      (_ : ∀ d_out : t.graph.Dart, d_out.fst = t.root →
        Matrix (Fin (ρ d_out)) (Fin rOut) R)
      (_ : Matrix (t.extDim m t.root) (Fin rOut) R) (a : t.Leaf),
      Matrix (m a) (Fin rOut) R
  | .leaf, m, _, _, _, _, _, q, () => q.submatrix (leafDimCast .leaf m ()) id
  | .branch tL tR, m, _, _, _, S, wFun, _, Sum.inl aL =>
    let dDownL := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))
    (S.walkTransfer dDownL rfl
        (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL))) *
      wFun dDownL rfl).submatrix (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inl aL)) id
  | .branch tL tR, m, _, _, _, S, wFun, _, Sum.inr aR =>
    let dDownR := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))
    (S.walkTransfer dDownR rfl
        (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR))) *
      wFun dDownR rfl).submatrix (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inr aR)) id

private lemma tallQ_toHSSChildTree_eq {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρ : t.graph.Dart → ℕ} {rOut rIn : ℕ}
      (S : TSSGenerator t.graph (t.extDim m) (t.extDim n) (fun d ↦ Fin (ρ d)) R)
      (wFun : ∀ d_out : t.graph.Dart, d_out.fst = t.root →
        Matrix (Fin (ρ d_out)) (Fin rOut) R)
      (uFun : ∀ d_in : t.graph.Dart, d_in.snd = t.root →
        Matrix (Fin rIn) (Fin (ρ d_in)) R)
      (q : Matrix (t.extDim m t.root) (Fin rOut) R) (b : Matrix (Fin rIn) (t.extDim n t.root) R)
      (a : t.Leaf) (row : m a) (col : Fin rOut),
      (S.toHSSChildTree wFun uFun q b).tallQ ⟨a, row⟩ col = tallQSpec S wFun q a row col
  | .leaf, _, _, _, _, _, _, _, _, _, _, (), _, _ => rfl
  | .branch tL tR, m, _, ρ, _, _, S, wFun, _, _, _, Sum.inl aL, row, col => by
    let dDownL := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))
    let wL' : ∀ d_out : tL.graph.Dart, d_out.fst = tL.root →
        Matrix (Fin (ρ ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
          d_out.adj⟩)) (Fin (ρ dDownL)) R :=
      fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
        d_out.adj⟩ dDownL (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h).symm
    let uL' : ∀ d_in : tL.graph.Dart, d_in.snd = tL.root →
        Matrix (Fin (ρ ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ())))))
          (Fin (ρ ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩)) R :=
      fun d_in h ↦ S.trans ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ())))
        ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩
        (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h)
    have hL : ∀ c, (S.restrictLeft.toHSSChildTree wL' uL'
        (S.out dDownL) (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))))).tallQ
          ⟨aL, row⟩ c = tallQSpec S.restrictLeft wL' (S.out dDownL) aL row c :=
      fun c ↦ tallQ_toHSSChildTree_eq S.restrictLeft wL' uL' (S.out dDownL)
        (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ())))) aL row c
    change ∑ c, (S.restrictLeft.toHSSChildTree wL' uL' (S.out dDownL)
        (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))))).tallQ ⟨aL, row⟩ c *
        wFun dDownL rfl c col =
      (S.walkTransfer dDownL rfl
          (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL))) *
        wFun dDownL rfl) (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inl aL) row) col
    simp_rw [hL]
    cases tL with
    | leaf =>
      cases aL
      have hp : HSSBinTree.leaf.isTree_graph.uniquePath HSSBinTree.leaf.root
          (HSSBinTree.leaf.leafNode ()) = .nil :=
        HSSBinTree.leaf.isTree_graph.uniquePath_self ()
      rw [hp]; rfl
    | branch tLL tLR =>
      rcases aL with aLL | aLR
      · let dDownLL := (HSSBinTree.branch tLL tLR).downDart (Sum.inl (Sum.inl ()))
        let dDownLL_ext : (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph.Dart :=
          ⟨(Sum.inr (Sum.inl dDownLL.fst), Sum.inr (Sum.inl dDownLL.snd)), dDownLL.adj⟩
        have hpath := uniquePath_root_leafNode_branch_inl (tL := tLL) (tR := tLR) aLL
        change ∑ c, (S.restrictLeft.walkTransfer dDownLL rfl
            (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath tLL.root (tLL.leafNode aLL))) *
            wL' dDownLL rfl) (leafDimCast (HSSBinTree.branch tLL tLR) _ (Sum.inl aLL) row) c *
            wFun dDownL rfl c col = _
        rw [hpath]
        have hwt := walkTransfer_leftWalk S dDownLL rfl
          (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath tLL.root (tLL.leafNode aLL)))
        change _ = (S.walkTransfer dDownLL_ext rfl (leftWalk (tR := tR)
              (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath tLL.root (tLL.leafNode aLL)))) *
            S.trans dDownLL_ext dDownL rfl * wFun dDownL rfl) _ col
        rw [hwt]
        exact congrFun (congrFun (congrArg (fun M ↦
          S.restrictLeft.walkTransfer dDownLL rfl
            (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath tLL.root (tLL.leafNode aLL))) * M *
            wFun dDownL rfl) rfl) _) col
      · let dDownLR := (HSSBinTree.branch tLL tLR).downDart (Sum.inl (Sum.inr ()))
        let dDownLR_ext : (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph.Dart :=
          ⟨(Sum.inr (Sum.inl dDownLR.fst), Sum.inr (Sum.inl dDownLR.snd)), dDownLR.adj⟩
        have hpath := uniquePath_root_leafNode_branch_inr (tL := tLL) (tR := tLR) aLR
        change ∑ c, (S.restrictLeft.walkTransfer dDownLR rfl
            (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath tLR.root (tLR.leafNode aLR))) *
            wL' dDownLR rfl) (leafDimCast (HSSBinTree.branch tLL tLR) _ (Sum.inr aLR) row) c *
            wFun dDownL rfl c col = _
        rw [hpath]
        have hwt := walkTransfer_leftWalk S dDownLR rfl
          (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath tLR.root (tLR.leafNode aLR)))
        change _ = (S.walkTransfer dDownLR_ext rfl (leftWalk (tR := tR)
              (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath tLR.root (tLR.leafNode aLR)))) *
            S.trans dDownLR_ext dDownL rfl * wFun dDownL rfl) _ col
        rw [hwt]
        exact congrFun (congrFun (congrArg (fun M ↦
          S.restrictLeft.walkTransfer dDownLR rfl
            (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath tLR.root (tLR.leafNode aLR))) * M *
            wFun dDownL rfl) rfl) _) col
  | .branch tL tR, m, _, ρ, _, _, S, wFun, _, _, _, Sum.inr aR, row, col => by
    let dDownR := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))
    let wR' : ∀ d_out : tR.graph.Dart, d_out.fst = tR.root →
        Matrix (Fin (ρ ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
          d_out.adj⟩)) (Fin (ρ dDownR)) R :=
      fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
        d_out.adj⟩ dDownR (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h).symm
    let uR' : ∀ d_in : tR.graph.Dart, d_in.snd = tR.root →
        Matrix (Fin (ρ ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ())))))
          (Fin (ρ ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩)) R :=
      fun d_in h ↦ S.trans ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ())))
        ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩
        (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h)
    have hR : ∀ c, (S.restrictRight.toHSSChildTree wR' uR'
        (S.out dDownR) (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))))).tallQ
          ⟨aR, row⟩ c = tallQSpec S.restrictRight wR' (S.out dDownR) aR row c :=
      fun c ↦ tallQ_toHSSChildTree_eq S.restrictRight wR' uR' (S.out dDownR)
        (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ())))) aR row c
    change ∑ c, (S.restrictRight.toHSSChildTree wR' uR' (S.out dDownR)
        (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))))).tallQ ⟨aR, row⟩ c *
        wFun dDownR rfl c col =
      (S.walkTransfer dDownR rfl
          (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR))) *
        wFun dDownR rfl) (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inr aR) row) col
    simp_rw [hR]
    cases tR with
    | leaf =>
      cases aR
      have hp : HSSBinTree.leaf.isTree_graph.uniquePath HSSBinTree.leaf.root
          (HSSBinTree.leaf.leafNode ()) = .nil :=
        HSSBinTree.leaf.isTree_graph.uniquePath_self ()
      rw [hp]; rfl
    | branch tRL tRR =>
      rcases aR with aRL | aRR
      · let dDownRL := (HSSBinTree.branch tRL tRR).downDart (Sum.inl (Sum.inl ()))
        let dDownRL_ext : (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph.Dart :=
          ⟨(Sum.inr (Sum.inr dDownRL.fst), Sum.inr (Sum.inr dDownRL.snd)), dDownRL.adj⟩
        have hpath := uniquePath_root_leafNode_branch_inl (tL := tRL) (tR := tRR) aRL
        change ∑ c, (S.restrictRight.walkTransfer dDownRL rfl
            (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath tRL.root (tRL.leafNode aRL))) *
            wR' dDownRL rfl) (leafDimCast (HSSBinTree.branch tRL tRR) _ (Sum.inl aRL) row) c *
            wFun dDownR rfl c col = _
        rw [hpath]
        have hwt := walkTransfer_rightWalk S dDownRL rfl
          (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath tRL.root (tRL.leafNode aRL)))
        change _ = (S.walkTransfer dDownRL_ext rfl (rightWalk (tL := tL)
              (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath tRL.root (tRL.leafNode aRL)))) *
            S.trans dDownRL_ext dDownR rfl * wFun dDownR rfl) _ col
        rw [hwt]
        exact congrFun (congrFun (congrArg (fun M ↦
          S.restrictRight.walkTransfer dDownRL rfl
            (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath tRL.root (tRL.leafNode aRL))) * M *
            wFun dDownR rfl) rfl) _) col
      · let dDownRR := (HSSBinTree.branch tRL tRR).downDart (Sum.inl (Sum.inr ()))
        let dDownRR_ext : (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph.Dart :=
          ⟨(Sum.inr (Sum.inr dDownRR.fst), Sum.inr (Sum.inr dDownRR.snd)), dDownRR.adj⟩
        have hpath := uniquePath_root_leafNode_branch_inr (tL := tRL) (tR := tRR) aRR
        change ∑ c, (S.restrictRight.walkTransfer dDownRR rfl
            (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath tRR.root (tRR.leafNode aRR))) *
            wR' dDownRR rfl) (leafDimCast (HSSBinTree.branch tRL tRR) _ (Sum.inr aRR) row) c *
            wFun dDownR rfl c col = _
        rw [hpath]
        have hwt := walkTransfer_rightWalk S dDownRR rfl
          (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath tRR.root (tRR.leafNode aRR)))
        change _ = (S.walkTransfer dDownRR_ext rfl (rightWalk (tL := tL)
              (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath tRR.root (tRR.leafNode aRR)))) *
            S.trans dDownRR_ext dDownR rfl * wFun dDownR rfl) _ col
        rw [hwt]
        exact congrFun (congrFun (congrArg (fun M ↦
          S.restrictRight.walkTransfer dDownRR rfl
            (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath tRR.root (tRR.leafNode aRR))) * M *
            wFun dDownR rfl) rfl) _) col


/-- Left-branch recursive column-generator (`tallQ`) identity for `S.toHSSChildTree`. -/
theorem tallQ_toHSSChildTree_branch_left {R : Type*} [Semiring R]
    {tL tR : HSSBinTree} {m : (HSSBinTree.branch tL tR).Leaf → Type*}
    {n : (HSSBinTree.branch tL tR).Leaf → Type*} {ρ : (HSSBinTree.branch tL tR).graph.Dart → ℕ}
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n)
      (fun d ↦ Fin (ρ d)) R) (aL : tL.Leaf) (row : m (Sum.inl aL))
    (c : Fin (ρ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))))) :
    (S.restrictLeft.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
        d_out.adj⟩ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ())))
        (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h).symm)
      (fun d_in h ↦ S.trans ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ())))
        ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩
        (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h))
      (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))))
      (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))))).tallQ ⟨aL, row⟩ c =
      S.walkTransfer ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))) rfl
        (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL)))
        (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inl aL) row) c := by
  let dDownL := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))
  refine (tallQ_toHSSChildTree_eq S.restrictLeft _ _
    (S.out dDownL) (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))))
    aL row c).trans ?_
  cases tL with
  | leaf =>
    cases aL
    have hp : HSSBinTree.leaf.isTree_graph.uniquePath HSSBinTree.leaf.root
        (HSSBinTree.leaf.leafNode ()) = .nil :=
      HSSBinTree.leaf.isTree_graph.uniquePath_self ()
    change S.out dDownL (leafDimCast (HSSBinTree.branch .leaf tR) m (Sum.inl ()) row) c = _
    have hpL : leftWalk (tR := tR)
        (HSSBinTree.leaf.isTree_graph.uniquePath HSSBinTree.leaf.root
          (HSSBinTree.leaf.leafNode ())) = .nil := by rw [hp]; rfl
    rw [hpL]; rfl
  | branch tLL tLR =>
    rcases aL with aLL | aLR
    · have hpath := uniquePath_root_leafNode_branch_inl (tL := tLL) (tR := tLR) aLL
      have hpL : leftWalk (tR := tR) ((HSSBinTree.branch tLL tLR).isTree_graph.uniquePath
            (HSSBinTree.branch tLL tLR).root
            ((HSSBinTree.branch tLL tLR).leafNode (Sum.inl aLL))) =
          SimpleGraph.Walk.cons (G := (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph)
            (u := (Sum.inr (Sum.inl (Sum.inl () : (HSSBinTree.branch tLL tLR).Node)) :
              (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).Node))
            (v := (Sum.inr (Sum.inl (Sum.inr (Sum.inl tLL.root) :
              (HSSBinTree.branch tLL tLR).Node)) :
              (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).Node))
            (w := (Sum.inr (Sum.inl (Sum.inr (Sum.inl (tLL.leafNode aLL)) :
              (HSSBinTree.branch tLL tLR).Node)) :
              (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).Node))
            (rfl : tLL.root = tLL.root)
            (leftWalk (tR := tR) (leftWalk (tR := tLR)
              (tLL.isTree_graph.uniquePath tLL.root (tLL.leafNode aLL)))) := by
        rw [hpath]; rfl
      have hwt := walkTransfer_leftWalk S
        ((HSSBinTree.branch tLL tLR).downDart (Sum.inl (Sum.inl ()))) rfl
        (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath tLL.root (tLL.leafNode aLL)))
      let dDownLL_ext : (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph.Dart :=
        ⟨(dDownL.snd, Sum.inr (Sum.inl (Sum.inr (Sum.inl tLL.root) :
          (HSSBinTree.branch tLL tLR).Node))), (rfl : tLL.root = tLL.root)⟩
      have heq := (congrArg (fun p ↦ S.walkTransfer dDownL rfl p) hpL).trans
        ((TSSGenerator.walkTransfer_cons S dDownL rfl
            (w := dDownLL_ext.snd) dDownLL_ext.adj _).trans
          (congrArg (· * S.trans dDownLL_ext dDownL rfl) hwt))
      exact congrFun (congrFun heq.symm _) c
    · have hpath := uniquePath_root_leafNode_branch_inr (tL := tLL) (tR := tLR) aLR
      have hpL : leftWalk (tR := tR) ((HSSBinTree.branch tLL tLR).isTree_graph.uniquePath
            (HSSBinTree.branch tLL tLR).root
            ((HSSBinTree.branch tLL tLR).leafNode (Sum.inr aLR))) =
          SimpleGraph.Walk.cons (G := (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph)
            (u := (Sum.inr (Sum.inl (Sum.inl () : (HSSBinTree.branch tLL tLR).Node)) :
              (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).Node))
            (v := (Sum.inr (Sum.inl (Sum.inr (Sum.inr tLR.root) :
              (HSSBinTree.branch tLL tLR).Node)) :
              (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).Node))
            (w := (Sum.inr (Sum.inl (Sum.inr (Sum.inr (tLR.leafNode aLR)) :
              (HSSBinTree.branch tLL tLR).Node)) :
              (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).Node))
            (rfl : tLR.root = tLR.root)
            (leftWalk (tR := tR) (rightWalk (tL := tLL)
              (tLR.isTree_graph.uniquePath tLR.root (tLR.leafNode aLR)))) := by
        rw [hpath]; rfl
      have hwt := walkTransfer_leftWalk S
        ((HSSBinTree.branch tLL tLR).downDart (Sum.inl (Sum.inr ()))) rfl
        (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath tLR.root (tLR.leafNode aLR)))
      let dDownLR_ext : (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph.Dart :=
        ⟨(dDownL.snd, Sum.inr (Sum.inl (Sum.inr (Sum.inr tLR.root) :
          (HSSBinTree.branch tLL tLR).Node))), (rfl : tLR.root = tLR.root)⟩
      have heq := (congrArg (fun p ↦ S.walkTransfer dDownL rfl p) hpL).trans
        ((TSSGenerator.walkTransfer_cons S dDownL rfl
            (w := dDownLR_ext.snd) dDownLR_ext.adj _).trans
          (congrArg (· * S.trans dDownLR_ext dDownL rfl) hwt))
      exact congrFun (congrFun heq.symm _) c

/-- Right-branch recursive column-generator (`tallQ`) identity for `S.toHSSChildTree`. -/
theorem tallQ_toHSSChildTree_branch_right {R : Type*} [Semiring R]
    {tL tR : HSSBinTree} {m : (HSSBinTree.branch tL tR).Leaf → Type*}
    {n : (HSSBinTree.branch tL tR).Leaf → Type*} {ρ : (HSSBinTree.branch tL tR).graph.Dart → ℕ}
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n)
      (fun d ↦ Fin (ρ d)) R) (aR : tR.Leaf) (row : m (Sum.inr aR))
    (c : Fin (ρ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))))) :
    (S.restrictRight.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
        d_out.adj⟩ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ())))
        (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h).symm)
      (fun d_in h ↦ S.trans ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ())))
        ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩
        (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h))
      (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))))
      (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))))).tallQ ⟨aR, row⟩ c =
      S.walkTransfer ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))) rfl
        (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR)))
        (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inr aR) row) c := by
  let dDownR := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))
  refine (tallQ_toHSSChildTree_eq S.restrictRight _ _
    (S.out dDownR) (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))))
    aR row c).trans ?_
  cases tR with
  | leaf =>
    cases aR
    have hp : HSSBinTree.leaf.isTree_graph.uniquePath HSSBinTree.leaf.root
        (HSSBinTree.leaf.leafNode ()) = .nil :=
      HSSBinTree.leaf.isTree_graph.uniquePath_self ()
    change S.out dDownR (leafDimCast (HSSBinTree.branch tL .leaf) m (Sum.inr ()) row) c = _
    have hpR : rightWalk (tL := tL)
        (HSSBinTree.leaf.isTree_graph.uniquePath HSSBinTree.leaf.root
          (HSSBinTree.leaf.leafNode ())) = .nil := by rw [hp]; rfl
    rw [hpR]; rfl
  | branch tRL tRR =>
    rcases aR with aRL | aRR
    · have hpath := uniquePath_root_leafNode_branch_inl (tL := tRL) (tR := tRR) aRL
      have hpR : rightWalk (tL := tL) ((HSSBinTree.branch tRL tRR).isTree_graph.uniquePath
            (HSSBinTree.branch tRL tRR).root
            ((HSSBinTree.branch tRL tRR).leafNode (Sum.inl aRL))) =
          SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph)
            (u := (Sum.inr (Sum.inr (Sum.inl () : (HSSBinTree.branch tRL tRR).Node)) :
              (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).Node))
            (v := (Sum.inr (Sum.inr (Sum.inr (Sum.inl tRL.root) :
              (HSSBinTree.branch tRL tRR).Node)) :
              (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).Node))
            (w := (Sum.inr (Sum.inr (Sum.inr (Sum.inl (tRL.leafNode aRL)) :
              (HSSBinTree.branch tRL tRR).Node)) :
              (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).Node))
            (rfl : tRL.root = tRL.root)
            (rightWalk (tL := tL) (leftWalk (tR := tRR)
              (tRL.isTree_graph.uniquePath tRL.root (tRL.leafNode aRL)))) := by
        rw [hpath]; rfl
      have hwt := walkTransfer_rightWalk S
        ((HSSBinTree.branch tRL tRR).downDart (Sum.inl (Sum.inl ()))) rfl
        (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath tRL.root (tRL.leafNode aRL)))
      let dDownRL_ext : (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph.Dart :=
        ⟨(dDownR.snd, Sum.inr (Sum.inr (Sum.inr (Sum.inl tRL.root) :
          (HSSBinTree.branch tRL tRR).Node))), (rfl : tRL.root = tRL.root)⟩
      have heq := (congrArg (fun p ↦ S.walkTransfer dDownR rfl p) hpR).trans
        ((TSSGenerator.walkTransfer_cons S dDownR rfl
            (w := dDownRL_ext.snd) dDownRL_ext.adj _).trans
          (congrArg (· * S.trans dDownRL_ext dDownR rfl) hwt))
      exact congrFun (congrFun heq.symm _) c
    · have hpath := uniquePath_root_leafNode_branch_inr (tL := tRL) (tR := tRR) aRR
      have hpR : rightWalk (tL := tL) ((HSSBinTree.branch tRL tRR).isTree_graph.uniquePath
            (HSSBinTree.branch tRL tRR).root
            ((HSSBinTree.branch tRL tRR).leafNode (Sum.inr aRR))) =
          SimpleGraph.Walk.cons (G := (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph)
            (u := (Sum.inr (Sum.inr (Sum.inl () : (HSSBinTree.branch tRL tRR).Node)) :
              (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).Node))
            (v := (Sum.inr (Sum.inr (Sum.inr (Sum.inr tRR.root) :
              (HSSBinTree.branch tRL tRR).Node)) :
              (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).Node))
            (w := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (tRR.leafNode aRR)) :
              (HSSBinTree.branch tRL tRR).Node)) :
              (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).Node))
            (rfl : tRR.root = tRR.root)
            (rightWalk (tL := tL) (rightWalk (tL := tRL)
              (tRR.isTree_graph.uniquePath tRR.root (tRR.leafNode aRR)))) := by
        rw [hpath]; rfl
      have hwt := walkTransfer_rightWalk S
        ((HSSBinTree.branch tRL tRR).downDart (Sum.inl (Sum.inr ()))) rfl
        (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath tRR.root (tRR.leafNode aRR)))
      let dDownRR_ext : (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph.Dart :=
        ⟨(dDownR.snd, Sum.inr (Sum.inr (Sum.inr (Sum.inr tRR.root) :
          (HSSBinTree.branch tRL tRR).Node))), (rfl : tRR.root = tRR.root)⟩
      have heq := (congrArg (fun p ↦ S.walkTransfer dDownR rfl p) hpR).trans
        ((TSSGenerator.walkTransfer_cons S dDownR rfl
            (w := dDownRR_ext.snd) dDownRR_ext.adj _).trans
          (congrArg (· * S.trans dDownRR_ext dDownR rfl) hwt))
      exact congrFun (congrFun heq.symm _) c


end HSSWalks

end Papers.arxiv_2402_13381
