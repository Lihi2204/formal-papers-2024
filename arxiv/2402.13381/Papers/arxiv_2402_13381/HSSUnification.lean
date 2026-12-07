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

public import Papers.arxiv_2402_13381.HSSWalks

/-!
# Binary-Tree TSS-to-HSS Matrix Unification

Proves the recursive row-generator (`wideB`) identities and the exact matrix equivalence
`TSSGenerator.toHSSGenerator_toMatrix` converting any tree semi-separable (TSS) generator on a
binary cluster tree `HSSBinTree` with empty internal node dimensions into an equivalent
hierarchically semi-separable (HSS) generator (`arXiv:2402.13381v2`), under standard Lean axioms.

## Main declarations

- **TSS-to-HSS matrix equivalence**: `TSSGenerator.toHSSGenerator_toMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.13381v2`):
`\label{sec:HSS}`, and the TSS-to-HSS direction of
`\label{sec:HSSandSSSandTSS}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

section HSSTSSUnification

private lemma dartPropagator_leftWalk {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R) :
    ∀ {j i : tL.Node} (d_in : tL.graph.Dart) (hd_in : d_in.snd = j)
      (p : tL.graph.Walk j i) (d_out_L : tL.graph.Dart) (hd_out_L : i = d_out_L.fst),
      S.dartPropagator ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inl x)) hd_in) (leftWalk (tR := tR) p)
          ⟨(Sum.inr (Sum.inl d_out_L.fst), Sum.inr (Sum.inl d_out_L.snd)), d_out_L.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inl x)) hd_out_L) =
        S.restrictLeft.dartPropagator d_in hd_in p d_out_L hd_out_L
  | _, _, ⟨⟨_, _⟩, _⟩, hd_in, .nil, ⟨⟨_, _⟩, _⟩, hd_out_L => by
    cases hd_in; cases hd_out_L; rfl
  | _, _, d_in, hd_in, .cons hadj q, d_out_L, hd_out_L => by
    cases hd_in
    change S.dartPropagator ⟨(Sum.inr (Sum.inl d_in.snd), Sum.inr (Sum.inl _)), hadj⟩ rfl
          (leftWalk (tR := tR) q)
          ⟨(Sum.inr (Sum.inl d_out_L.fst), Sum.inr (Sum.inl d_out_L.snd)), d_out_L.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inl x)) hd_out_L) *
        S.trans ⟨(Sum.inr (Sum.inl d_in.snd), Sum.inr (Sum.inl _)), hadj⟩
          ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩ rfl =
      S.restrictLeft.dartPropagator ⟨(d_in.snd, _), hadj⟩ rfl q d_out_L hd_out_L *
        S.restrictLeft.trans ⟨(d_in.snd, _), hadj⟩ d_in rfl
    rw [dartPropagator_leftWalk S ⟨(d_in.snd, _), hadj⟩ rfl q d_out_L hd_out_L]
    rfl

private lemma dartPropagator_rightWalk {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R) :
    ∀ {j i : tR.Node} (d_in : tR.graph.Dart) (hd_in : d_in.snd = j)
      (p : tR.graph.Walk j i) (d_out_R : tR.graph.Dart) (hd_out_R : i = d_out_R.fst),
      S.dartPropagator ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inr x)) hd_in) (rightWalk (tL := tL) p)
          ⟨(Sum.inr (Sum.inr d_out_R.fst), Sum.inr (Sum.inr d_out_R.snd)), d_out_R.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inr x)) hd_out_R) =
        S.restrictRight.dartPropagator d_in hd_in p d_out_R hd_out_R
  | _, _, ⟨⟨_, _⟩, _⟩, hd_in, .nil, ⟨⟨_, _⟩, _⟩, hd_out_R => by
    cases hd_in; cases hd_out_R; rfl
  | _, _, d_in, hd_in, .cons hadj q, d_out_R, hd_out_R => by
    cases hd_in
    change S.dartPropagator ⟨(Sum.inr (Sum.inr d_in.snd), Sum.inr (Sum.inr _)), hadj⟩ rfl
          (rightWalk (tL := tL) q)
          ⟨(Sum.inr (Sum.inr d_out_R.fst), Sum.inr (Sum.inr d_out_R.snd)), d_out_R.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inr x)) hd_out_R) *
        S.trans ⟨(Sum.inr (Sum.inr d_in.snd), Sum.inr (Sum.inr _)), hadj⟩
          ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩ rfl =
      S.restrictRight.dartPropagator ⟨(d_in.snd, _), hadj⟩ rfl q d_out_R hd_out_R *
        S.restrictRight.trans ⟨(d_in.snd, _), hadj⟩ d_in rfl
    rw [dartPropagator_rightWalk S ⟨(d_in.snd, _), hadj⟩ rfl q d_out_R hd_out_R]
    rfl


private noncomputable def wideBSpec {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρ : t.graph.Dart → ℕ} {rIn : ℕ}
      (_ : TSSGenerator t.graph (t.extDim m) (t.extDim n) (fun d ↦ Fin (ρ d)) R)
      (_ : ∀ d_in : t.graph.Dart, d_in.snd = t.root →
        Matrix (Fin rIn) (Fin (ρ d_in)) R)
      (_ : Matrix (Fin rIn) (t.extDim n t.root) R) (a : t.Leaf),
      Matrix (Fin rIn) (n a) R
  | .leaf, _, n, _, _, _, _, b, () => b.submatrix id (leafDimCast .leaf n ())
  | .branch tL tR, _, n, _, _, S, uFun, _, Sum.inl aL =>
    let dUpL := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))
    (uFun dUpL rfl *
      S.walkInput (leftWalk (tR := tR) (tL.isTree_graph.uniquePath (tL.leafNode aL) tL.root))
        dUpL rfl).submatrix id (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inl aL))
  | .branch tL tR, _, n, _, _, S, uFun, _, Sum.inr aR =>
    let dUpR := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))
    (uFun dUpR rfl *
      S.walkInput (rightWalk (tL := tL) (tR.isTree_graph.uniquePath (tR.leafNode aR) tR.root))
        dUpR rfl).submatrix id (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inr aR))

private lemma walkInput_leftWalk_root {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R) :
    ∀ {j i : tL.Node} (p : tL.graph.Walk j i)
      (d_out_L : tL.graph.Dart) (hd_out_L : i = d_out_L.fst),
      S.walkInput (leftWalk (tR := tR) p)
          ⟨(Sum.inr (Sum.inl d_out_L.fst), Sum.inr (Sum.inl d_out_L.snd)), d_out_L.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inl x)) hd_out_L) =
        S.restrictLeft.walkInput p d_out_L hd_out_L
  | _, _, .nil, _, hd_out_L => by cases hd_out_L; rfl
  | _, _, .cons hadj q, d_out_L, hd_out_L => by
    change S.dartPropagator ⟨(Sum.inr (Sum.inl _), Sum.inr (Sum.inl _)), hadj⟩ rfl
          (leftWalk (tR := tR) q)
          ⟨(Sum.inr (Sum.inl d_out_L.fst), Sum.inr (Sum.inl d_out_L.snd)), d_out_L.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inl x)) hd_out_L) *
        S.inp ⟨(Sum.inr (Sum.inl _), Sum.inr (Sum.inl _)), hadj⟩ =
      S.restrictLeft.dartPropagator ⟨(_, _), hadj⟩ rfl q d_out_L hd_out_L *
        S.restrictLeft.inp ⟨(_, _), hadj⟩
    rw [dartPropagator_leftWalk S ⟨(_, _), hadj⟩ rfl q d_out_L hd_out_L]
    rfl

private lemma walkInput_rightWalk_root {tL tR : HSSBinTree}
    {m : (HSSBinTree.branch tL tR).Leaf → Type*} {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*} {R : Type*}
    [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R) :
    ∀ {j i : tR.Node} (p : tR.graph.Walk j i)
      (d_out_R : tR.graph.Dart) (hd_out_R : i = d_out_R.fst),
      S.walkInput (rightWalk (tL := tL) p)
          ⟨(Sum.inr (Sum.inr d_out_R.fst), Sum.inr (Sum.inr d_out_R.snd)), d_out_R.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inr x)) hd_out_R) =
        S.restrictRight.walkInput p d_out_R hd_out_R
  | _, _, .nil, _, hd_out_R => by cases hd_out_R; rfl
  | _, _, .cons hadj q, d_out_R, hd_out_R => by
    change S.dartPropagator ⟨(Sum.inr (Sum.inr _), Sum.inr (Sum.inr _)), hadj⟩ rfl
          (rightWalk (tL := tL) q)
          ⟨(Sum.inr (Sum.inr d_out_R.fst), Sum.inr (Sum.inr d_out_R.snd)), d_out_R.adj⟩
          (congrArg (fun x ↦ Sum.inr (Sum.inr x)) hd_out_R) *
        S.inp ⟨(Sum.inr (Sum.inr _), Sum.inr (Sum.inr _)), hadj⟩ =
      S.restrictRight.dartPropagator ⟨(_, _), hadj⟩ rfl q d_out_R hd_out_R *
        S.restrictRight.inp ⟨(_, _), hadj⟩
    rw [dartPropagator_rightWalk S ⟨(_, _), hadj⟩ rfl q d_out_R hd_out_R]
    rfl

private lemma leftWalk_append {tL tR : HSSBinTree} {u v w : tL.Node}
    (p : tL.graph.Walk u v) (q : tL.graph.Walk v w) :
    leftWalk (tR := tR) (p.append q) = (leftWalk (tR := tR) p).append (leftWalk (tR := tR) q) :=
  SimpleGraph.Walk.map_append (HSSBinTree.graphLeftHom tL tR) p q

private lemma rightWalk_append {tL tR : HSSBinTree} {u v w : tR.Node}
    (p : tR.graph.Walk u v) (q : tR.graph.Walk v w) :
    rightWalk (tL := tL) (p.append q) = (rightWalk (tL := tL) p).append (rightWalk (tL := tL) q) :=
  SimpleGraph.Walk.map_append (HSSBinTree.graphRightHom tL tR) p q

private lemma walkInput_append_cons_nil {V : Type*} {G : SimpleGraph V}
    {m n : V → Type*} {σ : G.Dart → Type*} {R : Type*} [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) {j : V} (d_e : G.Dart) (p : G.Walk j d_e.fst)
    (d_out : G.Dart) (hd : d_e.snd = d_out.fst) :
    S.walkInput (p.append (SimpleGraph.Walk.cons d_e.adj .nil)) d_out hd =
      S.trans d_out d_e hd * S.walkInput p d_e rfl :=
  S.walkInput_append_cons p d_e.adj .nil d_out hd

private lemma wideB_toHSSChildTree_eq {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρ : t.graph.Dart → ℕ} {rOut rIn : ℕ}
      (S : TSSGenerator t.graph (t.extDim m) (t.extDim n) (fun d ↦ Fin (ρ d)) R)
      (wFun : ∀ d_out : t.graph.Dart, d_out.fst = t.root →
        Matrix (Fin (ρ d_out)) (Fin rOut) R)
      (uFun : ∀ d_in : t.graph.Dart, d_in.snd = t.root →
        Matrix (Fin rIn) (Fin (ρ d_in)) R)
      (q : Matrix (t.extDim m t.root) (Fin rOut) R) (b : Matrix (Fin rIn) (t.extDim n t.root) R)
      (row : Fin rIn) (a : t.Leaf) (col : n a),
      (S.toHSSChildTree wFun uFun q b).wideB row ⟨a, col⟩ = wideBSpec S uFun b a row col
  | .leaf, _, _, _, _, _, _, _, _, _, _, _, (), _ => rfl
  | .branch tL tR, _, n, ρ, _, _, S, _, uFun, _, _, row, Sum.inl aL, col => by
    let dUpL := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))
    let wL' : ∀ d_out : tL.graph.Dart, d_out.fst = tL.root →
        Matrix (Fin (ρ ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
          d_out.adj⟩)) (Fin (ρ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))))) R :=
      fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
        d_out.adj⟩ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ())))
        (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h).symm
    let uL' : ∀ d_in : tL.graph.Dart, d_in.snd = tL.root →
        Matrix (Fin (ρ dUpL))
          (Fin (ρ ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩)) R :=
      fun d_in h ↦ S.trans dUpL
        ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩
        (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h)
    have hL : ∀ c, (S.restrictLeft.toHSSChildTree wL' uL'
        (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))))
        (S.inp dUpL)).wideB c ⟨aL, col⟩ = wideBSpec S.restrictLeft uL' (S.inp dUpL) aL c col :=
      fun c ↦ wideB_toHSSChildTree_eq S.restrictLeft wL' uL'
        (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ())))) (S.inp dUpL)
        c aL col
    change ∑ c, uFun dUpL rfl row c *
        (S.restrictLeft.toHSSChildTree wL' uL'
          (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))))
          (S.inp dUpL)).wideB c ⟨aL, col⟩ =
      (uFun dUpL rfl *
        S.walkInput (leftWalk (tR := tR) (tL.isTree_graph.uniquePath (tL.leafNode aL) tL.root))
          dUpL rfl) row (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inl aL) col)
    simp_rw [hL]
    cases tL with
    | leaf =>
      cases aL
      have hp : HSSBinTree.leaf.isTree_graph.uniquePath (HSSBinTree.leaf.leafNode ())
          HSSBinTree.leaf.root = .nil :=
        HSSBinTree.leaf.isTree_graph.uniquePath_self ()
      rw [hp]; rfl
    | branch tLL tLR =>
      rcases aL with aLL | aLR
      · let dUpLL := (HSSBinTree.branch tLL tLR).upDart (Sum.inl (Sum.inl ()))
        let dUpLL_ext : (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph.Dart :=
          ⟨(Sum.inr (Sum.inl dUpLL.fst), Sum.inr (Sum.inl dUpLL.snd)), dUpLL.adj⟩
        have hpath := uniquePath_leafNode_root_branch_inl (tL := tLL) (tR := tLR) aLL
        have hmap : leftWalk (tR := tR) ((HSSBinTree.branch tLL tLR).isTree_graph.uniquePath
            ((HSSBinTree.branch tLL tLR).leafNode (Sum.inl aLL)) (HSSBinTree.branch tLL tLR).root) =
            (leftWalk (tR := tR) (leftWalk (tR := tLR)
              (tLL.isTree_graph.uniquePath (tLL.leafNode aLL) tLL.root))).append
              (SimpleGraph.Walk.cons dUpLL_ext.adj .nil) := by
          rw [hpath]
          exact leftWalk_append (tR := tR) _ _
        change ∑ c, uFun dUpL rfl row c *
            (uL' dUpLL rfl * S.restrictLeft.walkInput
              (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath (tLL.leafNode aLL) tLL.root))
              dUpLL rfl) c (leafDimCast (HSSBinTree.branch tLL tLR) _ (Sum.inl aLL) col) = _
        have happ := walkInput_append_cons_nil S dUpLL_ext
          (leftWalk (tR := tR) (leftWalk (tR := tLR)
            (tLL.isTree_graph.uniquePath (tLL.leafNode aLL) tLL.root)))
          dUpL rfl
        have hwi := walkInput_leftWalk_root S
          (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath (tLL.leafNode aLL) tLL.root))
          dUpLL rfl
        have htot : S.walkInput (leftWalk (tR := tR)
              ((HSSBinTree.branch tLL tLR).isTree_graph.uniquePath
                ((HSSBinTree.branch tLL tLR).leafNode (Sum.inl aLL))
                (HSSBinTree.branch tLL tLR).root)) dUpL rfl =
            uL' dUpLL rfl * S.restrictLeft.walkInput
              (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath (tLL.leafNode aLL) tLL.root))
              dUpLL rfl :=
          (congrArg (fun p ↦ S.walkInput p dUpL rfl) hmap).trans
            (happ.trans (congrArg (uL' dUpLL rfl * ·) hwi))
        exact congrFun (congrFun (congrArg (uFun dUpL rfl * ·) htot.symm) row) _
      · let dUpLR := (HSSBinTree.branch tLL tLR).upDart (Sum.inl (Sum.inr ()))
        let dUpLR_ext : (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph.Dart :=
          ⟨(Sum.inr (Sum.inl dUpLR.fst), Sum.inr (Sum.inl dUpLR.snd)), dUpLR.adj⟩
        have hpath := uniquePath_leafNode_root_branch_inr (tL := tLL) (tR := tLR) aLR
        have hmap : leftWalk (tR := tR) ((HSSBinTree.branch tLL tLR).isTree_graph.uniquePath
            ((HSSBinTree.branch tLL tLR).leafNode (Sum.inr aLR)) (HSSBinTree.branch tLL tLR).root) =
            (leftWalk (tR := tR) (rightWalk (tL := tLL)
              (tLR.isTree_graph.uniquePath (tLR.leafNode aLR) tLR.root))).append
              (SimpleGraph.Walk.cons dUpLR_ext.adj .nil) := by
          rw [hpath]
          exact leftWalk_append (tR := tR) _ _
        change ∑ c, uFun dUpL rfl row c *
            (uL' dUpLR rfl * S.restrictLeft.walkInput
              (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath (tLR.leafNode aLR) tLR.root))
              dUpLR rfl) c (leafDimCast (HSSBinTree.branch tLL tLR) _ (Sum.inr aLR) col) = _
        have happ := walkInput_append_cons_nil S dUpLR_ext
          (leftWalk (tR := tR) (rightWalk (tL := tLL)
            (tLR.isTree_graph.uniquePath (tLR.leafNode aLR) tLR.root)))
          dUpL rfl
        have hwi := walkInput_leftWalk_root S
          (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath (tLR.leafNode aLR) tLR.root))
          dUpLR rfl
        have htot : S.walkInput (leftWalk (tR := tR)
              ((HSSBinTree.branch tLL tLR).isTree_graph.uniquePath
                ((HSSBinTree.branch tLL tLR).leafNode (Sum.inr aLR))
                (HSSBinTree.branch tLL tLR).root)) dUpL rfl =
            uL' dUpLR rfl * S.restrictLeft.walkInput
              (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath (tLR.leafNode aLR) tLR.root))
              dUpLR rfl :=
          (congrArg (fun p ↦ S.walkInput p dUpL rfl) hmap).trans
            (happ.trans (congrArg (uL' dUpLR rfl * ·) hwi))
        exact congrFun (congrFun (congrArg (uFun dUpL rfl * ·) htot.symm) row) _
  | .branch tL tR, _, n, ρ, _, _, S, _, uFun, _, _, row, Sum.inr aR, col => by
    let dUpR := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))
    let wR' : ∀ d_out : tR.graph.Dart, d_out.fst = tR.root →
        Matrix (Fin (ρ ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
          d_out.adj⟩)) (Fin (ρ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))))) R :=
      fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
        d_out.adj⟩ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ())))
        (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h).symm
    let uR' : ∀ d_in : tR.graph.Dart, d_in.snd = tR.root →
        Matrix (Fin (ρ dUpR))
          (Fin (ρ ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩)) R :=
      fun d_in h ↦ S.trans dUpR
        ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩
        (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h)
    have hR : ∀ c, (S.restrictRight.toHSSChildTree wR' uR'
        (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))))
        (S.inp dUpR)).wideB c ⟨aR, col⟩ = wideBSpec S.restrictRight uR' (S.inp dUpR) aR c col :=
      fun c ↦ wideB_toHSSChildTree_eq S.restrictRight wR' uR'
        (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ())))) (S.inp dUpR)
        c aR col
    change ∑ c, uFun dUpR rfl row c *
        (S.restrictRight.toHSSChildTree wR' uR'
          (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))))
          (S.inp dUpR)).wideB c ⟨aR, col⟩ =
      (uFun dUpR rfl *
        S.walkInput (rightWalk (tL := tL) (tR.isTree_graph.uniquePath (tR.leafNode aR) tR.root))
          dUpR rfl) row (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inr aR) col)
    simp_rw [hR]
    cases tR with
    | leaf =>
      cases aR
      have hp : HSSBinTree.leaf.isTree_graph.uniquePath (HSSBinTree.leaf.leafNode ())
          HSSBinTree.leaf.root = .nil :=
        HSSBinTree.leaf.isTree_graph.uniquePath_self ()
      rw [hp]; rfl
    | branch tRL tRR =>
      rcases aR with aRL | aRR
      · let dUpRL := (HSSBinTree.branch tRL tRR).upDart (Sum.inl (Sum.inl ()))
        let dUpRL_ext : (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph.Dart :=
          ⟨(Sum.inr (Sum.inr dUpRL.fst), Sum.inr (Sum.inr dUpRL.snd)), dUpRL.adj⟩
        have hpath := uniquePath_leafNode_root_branch_inl (tL := tRL) (tR := tRR) aRL
        have hmap : rightWalk (tL := tL) ((HSSBinTree.branch tRL tRR).isTree_graph.uniquePath
            ((HSSBinTree.branch tRL tRR).leafNode (Sum.inl aRL)) (HSSBinTree.branch tRL tRR).root) =
            (rightWalk (tL := tL) (leftWalk (tR := tRR)
              (tRL.isTree_graph.uniquePath (tRL.leafNode aRL) tRL.root))).append
              (SimpleGraph.Walk.cons dUpRL_ext.adj .nil) := by
          rw [hpath]
          exact rightWalk_append (tL := tL) _ _
        change ∑ c, uFun dUpR rfl row c *
            (uR' dUpRL rfl * S.restrictRight.walkInput
              (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath (tRL.leafNode aRL) tRL.root))
              dUpRL rfl) c (leafDimCast (HSSBinTree.branch tRL tRR) _ (Sum.inl aRL) col) = _
        have happ := walkInput_append_cons_nil S dUpRL_ext
          (rightWalk (tL := tL) (leftWalk (tR := tRR)
            (tRL.isTree_graph.uniquePath (tRL.leafNode aRL) tRL.root)))
          dUpR rfl
        have hwi := walkInput_rightWalk_root S
          (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath (tRL.leafNode aRL) tRL.root))
          dUpRL rfl
        have htot : S.walkInput (rightWalk (tL := tL)
              ((HSSBinTree.branch tRL tRR).isTree_graph.uniquePath
                ((HSSBinTree.branch tRL tRR).leafNode (Sum.inl aRL))
                (HSSBinTree.branch tRL tRR).root)) dUpR rfl =
            uR' dUpRL rfl * S.restrictRight.walkInput
              (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath (tRL.leafNode aRL) tRL.root))
              dUpRL rfl :=
          (congrArg (fun p ↦ S.walkInput p dUpR rfl) hmap).trans
            (happ.trans (congrArg (uR' dUpRL rfl * ·) hwi))
        exact congrFun (congrFun (congrArg (uFun dUpR rfl * ·) htot.symm) row) _
      · let dUpRR := (HSSBinTree.branch tRL tRR).upDart (Sum.inl (Sum.inr ()))
        let dUpRR_ext : (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph.Dart :=
          ⟨(Sum.inr (Sum.inr dUpRR.fst), Sum.inr (Sum.inr dUpRR.snd)), dUpRR.adj⟩
        have hpath := uniquePath_leafNode_root_branch_inr (tL := tRL) (tR := tRR) aRR
        have hmap : rightWalk (tL := tL) ((HSSBinTree.branch tRL tRR).isTree_graph.uniquePath
            ((HSSBinTree.branch tRL tRR).leafNode (Sum.inr aRR)) (HSSBinTree.branch tRL tRR).root) =
            (rightWalk (tL := tL) (rightWalk (tL := tRL)
              (tRR.isTree_graph.uniquePath (tRR.leafNode aRR) tRR.root))).append
              (SimpleGraph.Walk.cons dUpRR_ext.adj .nil) := by
          rw [hpath]
          exact rightWalk_append (tL := tL) _ _
        change ∑ c, uFun dUpR rfl row c *
            (uR' dUpRR rfl * S.restrictRight.walkInput
              (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath (tRR.leafNode aRR) tRR.root))
              dUpRR rfl) c (leafDimCast (HSSBinTree.branch tRL tRR) _ (Sum.inr aRR) col) = _
        have happ := walkInput_append_cons_nil S dUpRR_ext
          (rightWalk (tL := tL) (rightWalk (tL := tRL)
            (tRR.isTree_graph.uniquePath (tRR.leafNode aRR) tRR.root)))
          dUpR rfl
        have hwi := walkInput_rightWalk_root S
          (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath (tRR.leafNode aRR) tRR.root))
          dUpRR rfl
        have htot : S.walkInput (rightWalk (tL := tL)
              ((HSSBinTree.branch tRL tRR).isTree_graph.uniquePath
                ((HSSBinTree.branch tRL tRR).leafNode (Sum.inr aRR))
                (HSSBinTree.branch tRL tRR).root)) dUpR rfl =
            uR' dUpRR rfl * S.restrictRight.walkInput
              (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath (tRR.leafNode aRR) tRR.root))
              dUpRR rfl :=
          (congrArg (fun p ↦ S.walkInput p dUpR rfl) hmap).trans
            (happ.trans (congrArg (uR' dUpRR rfl * ·) hwi))
        exact congrFun (congrFun (congrArg (uFun dUpR rfl * ·) htot.symm) row) _


private lemma wideB_toHSSChildTree_branch_left {R : Type*} [Semiring R]
    {tL tR : HSSBinTree} {m : (HSSBinTree.branch tL tR).Leaf → Type*}
    {n : (HSSBinTree.branch tL tR).Leaf → Type*} {ρ : (HSSBinTree.branch tL tR).graph.Dart → ℕ}
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n)
      (fun d ↦ Fin (ρ d)) R) (bL : tL.Leaf) (col : n (Sum.inl bL))
    (c : Fin (ρ ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))))) :
    (S.restrictLeft.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
        d_out.adj⟩ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ())))
        (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h).symm)
      (fun d_in h ↦ S.trans ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ())))
        ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)), d_in.adj⟩
        (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h))
      (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))))
      (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))))).wideB c ⟨bL, col⟩ =
      S.walkInput (leftWalk (tR := tR) (tL.isTree_graph.uniquePath (tL.leafNode bL) tL.root))
        ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))) rfl c
        (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inl bL) col) := by
  let dUpL := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))
  refine (wideB_toHSSChildTree_eq S.restrictLeft _ _
    (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ())))) (S.inp dUpL)
    c bL col).trans ?_
  cases tL with
  | leaf =>
    cases bL
    have hp : HSSBinTree.leaf.isTree_graph.uniquePath (HSSBinTree.leaf.leafNode ())
        HSSBinTree.leaf.root = .nil :=
      HSSBinTree.leaf.isTree_graph.uniquePath_self ()
    have hpL : leftWalk (tR := tR)
        (HSSBinTree.leaf.isTree_graph.uniquePath (HSSBinTree.leaf.leafNode ())
          HSSBinTree.leaf.root) = .nil := by rw [hp]; rfl
    rw [hpL]; rfl
  | branch tLL tLR =>
    rcases bL with bLL | bLR
    · let dUpLL := (HSSBinTree.branch tLL tLR).upDart (Sum.inl (Sum.inl ()))
      let dUpLL_ext : (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph.Dart :=
        ⟨(Sum.inr (Sum.inl dUpLL.fst), Sum.inr (Sum.inl dUpLL.snd)), dUpLL.adj⟩
      have hpath := uniquePath_leafNode_root_branch_inl (tL := tLL) (tR := tLR) bLL
      have hpL : leftWalk (tR := tR) ((HSSBinTree.branch tLL tLR).isTree_graph.uniquePath
            ((HSSBinTree.branch tLL tLR).leafNode (Sum.inl bLL))
            (HSSBinTree.branch tLL tLR).root) =
          (leftWalk (tR := tR) (leftWalk (tR := tLR)
            (tLL.isTree_graph.uniquePath (tLL.leafNode bLL) tLL.root))).append
            (SimpleGraph.Walk.cons dUpLL_ext.adj .nil) := by
        rw [hpath]; exact leftWalk_append (tR := tR) _ _
      have happ := walkInput_append_cons_nil S dUpLL_ext
        (leftWalk (tR := tR) (leftWalk (tR := tLR)
          (tLL.isTree_graph.uniquePath (tLL.leafNode bLL) tLL.root))) dUpL rfl
      have hwi := walkInput_leftWalk_root S
        (leftWalk (tR := tLR) (tLL.isTree_graph.uniquePath (tLL.leafNode bLL) tLL.root)) dUpLL rfl
      have htot := (congrArg (fun p ↦ S.walkInput p dUpL rfl) hpL).trans
        (happ.trans (congrArg (S.trans dUpL dUpLL_ext rfl * ·) hwi))
      exact congrFun (congrFun htot.symm c) _
    · let dUpLR := (HSSBinTree.branch tLL tLR).upDart (Sum.inl (Sum.inr ()))
      let dUpLR_ext : (HSSBinTree.branch (HSSBinTree.branch tLL tLR) tR).graph.Dart :=
        ⟨(Sum.inr (Sum.inl dUpLR.fst), Sum.inr (Sum.inl dUpLR.snd)), dUpLR.adj⟩
      have hpath := uniquePath_leafNode_root_branch_inr (tL := tLL) (tR := tLR) bLR
      have hpL : leftWalk (tR := tR) ((HSSBinTree.branch tLL tLR).isTree_graph.uniquePath
            ((HSSBinTree.branch tLL tLR).leafNode (Sum.inr bLR))
            (HSSBinTree.branch tLL tLR).root) =
          (leftWalk (tR := tR) (rightWalk (tL := tLL)
            (tLR.isTree_graph.uniquePath (tLR.leafNode bLR) tLR.root))).append
            (SimpleGraph.Walk.cons dUpLR_ext.adj .nil) := by
        rw [hpath]; exact leftWalk_append (tR := tR) _ _
      have happ := walkInput_append_cons_nil S dUpLR_ext
        (leftWalk (tR := tR) (rightWalk (tL := tLL)
          (tLR.isTree_graph.uniquePath (tLR.leafNode bLR) tLR.root))) dUpL rfl
      have hwi := walkInput_leftWalk_root S
        (rightWalk (tL := tLL) (tLR.isTree_graph.uniquePath (tLR.leafNode bLR) tLR.root)) dUpLR rfl
      have htot := (congrArg (fun p ↦ S.walkInput p dUpL rfl) hpL).trans
        (happ.trans (congrArg (S.trans dUpL dUpLR_ext rfl * ·) hwi))
      exact congrFun (congrFun htot.symm c) _

private lemma wideB_toHSSChildTree_branch_right {R : Type*} [Semiring R]
    {tL tR : HSSBinTree} {m : (HSSBinTree.branch tL tR).Leaf → Type*}
    {n : (HSSBinTree.branch tL tR).Leaf → Type*} {ρ : (HSSBinTree.branch tL tR).graph.Dart → ℕ}
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n)
      (fun d ↦ Fin (ρ d)) R) (bR : tR.Leaf) (col : n (Sum.inr bR))
    (c : Fin (ρ ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))))) :
    (S.restrictRight.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
        d_out.adj⟩ ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ())))
        (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h).symm)
      (fun d_in h ↦ S.trans ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ())))
        ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)), d_in.adj⟩
        (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h))
      (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))))
      (S.inp ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))))).wideB c ⟨bR, col⟩ =
      S.walkInput (rightWalk (tL := tL) (tR.isTree_graph.uniquePath (tR.leafNode bR) tR.root))
        ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))) rfl c
        (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inr bR) col) := by
  let dUpR := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))
  refine (wideB_toHSSChildTree_eq S.restrictRight _ _
    (S.out ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ())))) (S.inp dUpR)
    c bR col).trans ?_
  cases tR with
  | leaf =>
    cases bR
    have hp : HSSBinTree.leaf.isTree_graph.uniquePath (HSSBinTree.leaf.leafNode ())
        HSSBinTree.leaf.root = .nil :=
      HSSBinTree.leaf.isTree_graph.uniquePath_self ()
    have hpR : rightWalk (tL := tL)
        (HSSBinTree.leaf.isTree_graph.uniquePath (HSSBinTree.leaf.leafNode ())
          HSSBinTree.leaf.root) = .nil := by rw [hp]; rfl
    rw [hpR]; rfl
  | branch tRL tRR =>
    rcases bR with bRL | bRR
    · let dUpRL := (HSSBinTree.branch tRL tRR).upDart (Sum.inl (Sum.inl ()))
      let dUpRL_ext : (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph.Dart :=
        ⟨(Sum.inr (Sum.inr dUpRL.fst), Sum.inr (Sum.inr dUpRL.snd)), dUpRL.adj⟩
      have hpath := uniquePath_leafNode_root_branch_inl (tL := tRL) (tR := tRR) bRL
      have hpR : rightWalk (tL := tL) ((HSSBinTree.branch tRL tRR).isTree_graph.uniquePath
            ((HSSBinTree.branch tRL tRR).leafNode (Sum.inl bRL))
            (HSSBinTree.branch tRL tRR).root) =
          (rightWalk (tL := tL) (leftWalk (tR := tRR)
            (tRL.isTree_graph.uniquePath (tRL.leafNode bRL) tRL.root))).append
            (SimpleGraph.Walk.cons dUpRL_ext.adj .nil) := by
        rw [hpath]; exact rightWalk_append (tL := tL) _ _
      have happ := walkInput_append_cons_nil S dUpRL_ext
        (rightWalk (tL := tL) (leftWalk (tR := tRR)
          (tRL.isTree_graph.uniquePath (tRL.leafNode bRL) tRL.root))) dUpR rfl
      have hwi := walkInput_rightWalk_root S
        (leftWalk (tR := tRR) (tRL.isTree_graph.uniquePath (tRL.leafNode bRL) tRL.root)) dUpRL rfl
      have htot := (congrArg (fun p ↦ S.walkInput p dUpR rfl) hpR).trans
        (happ.trans (congrArg (S.trans dUpR dUpRL_ext rfl * ·) hwi))
      exact congrFun (congrFun htot.symm c) _
    · let dUpRR := (HSSBinTree.branch tRL tRR).upDart (Sum.inl (Sum.inr ()))
      let dUpRR_ext : (HSSBinTree.branch tL (HSSBinTree.branch tRL tRR)).graph.Dart :=
        ⟨(Sum.inr (Sum.inr dUpRR.fst), Sum.inr (Sum.inr dUpRR.snd)), dUpRR.adj⟩
      have hpath := uniquePath_leafNode_root_branch_inr (tL := tRL) (tR := tRR) bRR
      have hpR : rightWalk (tL := tL) ((HSSBinTree.branch tRL tRR).isTree_graph.uniquePath
            ((HSSBinTree.branch tRL tRR).leafNode (Sum.inr bRR))
            (HSSBinTree.branch tRL tRR).root) =
          (rightWalk (tL := tL) (rightWalk (tL := tRL)
            (tRR.isTree_graph.uniquePath (tRR.leafNode bRR) tRR.root))).append
            (SimpleGraph.Walk.cons dUpRR_ext.adj .nil) := by
        rw [hpath]; exact rightWalk_append (tL := tL) _ _
      have happ := walkInput_append_cons_nil S dUpRR_ext
        (rightWalk (tL := tL) (rightWalk (tL := tRL)
          (tRR.isTree_graph.uniquePath (tRR.leafNode bRR) tRR.root))) dUpR rfl
      have hwi := walkInput_rightWalk_root S
        (rightWalk (tL := tRL) (tRR.isTree_graph.uniquePath (tRR.leafNode bRR) tRR.root)) dUpRR rfl
      have htot := (congrArg (fun p ↦ S.walkInput p dUpR rfl) hpR).trans
        (happ.trans (congrArg (S.trans dUpR dUpRR_ext rfl * ·) hwi))
      exact congrFun (congrFun htot.symm c) _

private lemma evalWalk_branch_inr_inl {R : Type*} [Semiring R]
    {tL tR : HSSBinTree} {m : (HSSBinTree.branch tL tR).Leaf → Type*}
    {n : (HSSBinTree.branch tL tR).Leaf → Type*} {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*}
    [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R)
    (bR : tR.Node) (aL : tL.Node) :
    S.evalWalk ((HSSBinTree.branch tL tR).isTree_graph.uniquePath
        (Sum.inr (Sum.inr bR)) (Sum.inr (Sum.inl aL))) =
      S.walkTransfer ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))) rfl
          (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root aL)) *
        (S.trans ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ())))
          ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))) rfl *
          S.walkInput (rightWalk (tL := tL) (tR.isTree_graph.uniquePath bR tR.root))
            ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))) rfl) := by
  let pR := rightWalk (tL := tL) (tR.isTree_graph.uniquePath bR tR.root)
  let pL := leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root aL)
  let h₁ : (HSSBinTree.branch tL tR).graph.Adj (Sum.inr (Sum.inr tR.root)) (Sum.inl ()) :=
    (rfl : tR.root = tR.root)
  let h₂ : (HSSBinTree.branch tL tR).graph.Adj (Sum.inl ()) (Sum.inr (Sum.inl tL.root)) :=
    (rfl : tL.root = tL.root)
  have h1 := congrArg S.evalWalk (uniquePath_branch_inr_inl (tL := tL) (tR := tR) bR aL)
  have h2 := S.evalWalk_append_cons pR h₁ (.cons h₂ pL)
  have h3 := congrArg (· * S.walkInput pR ⟨(Sum.inr (Sum.inr tR.root), Sum.inl ()), h₁⟩ rfl)
    (TSSGenerator.walkTransfer_cons S ⟨(Sum.inr (Sum.inr tR.root), Sum.inl ()), h₁⟩ rfl h₂ pL)
  exact h1.trans (h2.trans (h3.trans (Matrix.mul_assoc _ _ _)))

private lemma evalWalk_branch_inl_inr {R : Type*} [Semiring R]
    {tL tR : HSSBinTree} {m : (HSSBinTree.branch tL tR).Leaf → Type*}
    {n : (HSSBinTree.branch tL tR).Leaf → Type*} {σ : (HSSBinTree.branch tL tR).graph.Dart → Type*}
    [∀ d, Fintype (σ d)]
    (S : TSSGenerator (HSSBinTree.branch tL tR).graph
      ((HSSBinTree.branch tL tR).extDim m) ((HSSBinTree.branch tL tR).extDim n) σ R)
    (bL : tL.Node) (aR : tR.Node) :
    S.evalWalk ((HSSBinTree.branch tL tR).isTree_graph.uniquePath
        (Sum.inr (Sum.inl bL)) (Sum.inr (Sum.inr aR))) =
      S.walkTransfer ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))) rfl
          (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root aR)) *
        (S.trans ((HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ())))
          ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))) rfl *
          S.walkInput (leftWalk (tR := tR) (tL.isTree_graph.uniquePath bL tL.root))
            ((HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))) rfl) := by
  let pL := leftWalk (tR := tR) (tL.isTree_graph.uniquePath bL tL.root)
  let pR := rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root aR)
  let h₁ : (HSSBinTree.branch tL tR).graph.Adj (Sum.inr (Sum.inl tL.root)) (Sum.inl ()) :=
    (rfl : tL.root = tL.root)
  let h₂ : (HSSBinTree.branch tL tR).graph.Adj (Sum.inl ()) (Sum.inr (Sum.inr tR.root)) :=
    (rfl : tR.root = tR.root)
  have h1 := congrArg S.evalWalk (uniquePath_branch_inl_inr (tL := tL) (tR := tR) bL aR)
  have h2 := S.evalWalk_append_cons pL h₁ (.cons h₂ pR)
  have h3 := congrArg (· * S.walkInput pL ⟨(Sum.inr (Sum.inl tL.root), Sum.inl ()), h₁⟩ rfl)
    (TSSGenerator.walkTransfer_cons S ⟨(Sum.inr (Sum.inl tL.root), Sum.inl ()), h₁⟩ rfl h₂ pR)
  exact h1.trans (h2.trans (h3.trans (Matrix.mul_assoc _ _ _)))

/-- Converting any `TSSGenerator` on `t.graph` with empty internal node dimensions into an
`HSSGenerator` preserves the realized matrix identically along `t.sigmaLeafEquiv`. -/
@[simp] theorem TSSGenerator.toHSSGenerator_toMatrix {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρ : t.graph.Dart → ℕ}
      (S : TSSGenerator t.graph (t.extDim m) (t.extDim n) (fun d ↦ Fin (ρ d)) R),
      S.toHSSGenerator.toMatrix =
        (S.toMatrix t.isTree_graph).submatrix (t.sigmaLeafEquiv m) (t.sigmaLeafEquiv n)
  | .leaf, m, n, _, S => by
    ext ⟨a, row⟩ ⟨b, col⟩
    cases a; cases b
    have hp : HSSBinTree.leaf.isTree_graph.uniquePath (HSSBinTree.leaf.leafNode ())
        (HSSBinTree.leaf.leafNode ()) = .nil :=
      HSSBinTree.leaf.isTree_graph.uniquePath_self _
    change S.diag () row col =
      S.evalWalk (HSSBinTree.leaf.isTree_graph.uniquePath (HSSBinTree.leaf.leafNode ())
        (HSSBinTree.leaf.leafNode ())) row col
    rw [hp]; rfl
  | .branch tL tR, m, n, ρ, S => by
    ext ⟨a, row⟩ ⟨b, col⟩
    rw [Matrix.submatrix_apply, leafDimCast_sigmaLeafEquiv, leafDimCast_sigmaLeafEquiv,
      TSSGenerator.toMatrix_apply]
    let dUpL := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))
    let dDownL := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))
    let dUpR := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))
    let dDownR := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))
    let lSub := S.restrictLeft.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
        d_out.adj⟩ dDownL (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h).symm)
      (fun d_in h ↦ S.trans dUpL ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)),
        d_in.adj⟩ (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h))
      (S.out dDownL) (S.inp dUpL)
    let rSub := S.restrictRight.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
        d_out.adj⟩ dDownR (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h).symm)
      (fun d_in h ↦ S.trans dUpR ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)),
        d_in.adj⟩ (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h))
      (S.out dDownR) (S.inp dUpR)
    rcases a with aL | aR <;> rcases b with bL | bR
    · have hsub : lSub.toHSSGenerator = S.restrictLeft.toHSSGenerator := by cases tL <;> rfl
      have hwalk : S.evalWalk ((HSSBinTree.branch tL tR).isTree_graph.uniquePath
            ((HSSBinTree.branch tL tR).leafNode (Sum.inl bL))
            ((HSSBinTree.branch tL tR).leafNode (Sum.inl aL))) =
          S.restrictLeft.evalWalk
            (tL.isTree_graph.uniquePath (tL.leafNode bL) (tL.leafNode aL)) := by
        change S.evalWalk ((HSSBinTree.branch tL tR).isTree_graph.uniquePath
            (Sum.inr (Sum.inl (tL.leafNode bL))) (Sum.inr (Sum.inl (tL.leafNode aL)))) = _
        rw [uniquePath_branch_inl_inl, evalWalk_leftWalk S]
      have hLHS : (S.toHSSGenerator).toMatrix ⟨Sum.inl aL, row⟩ ⟨Sum.inl bL, col⟩ =
          S.restrictLeft.toHSSGenerator.toMatrix ⟨aL, row⟩ ⟨bL, col⟩ := by
        change lSub.toHSSGenerator.toMatrix ⟨aL, row⟩ ⟨bL, col⟩ = _; rw [hsub]
      have ihL := congrFun (congrFun (TSSGenerator.toHSSGenerator_toMatrix S.restrictLeft)
        ⟨aL, row⟩) ⟨bL, col⟩
      rw [Matrix.submatrix_apply, leafDimCast_sigmaLeafEquiv, leafDimCast_sigmaLeafEquiv,
        TSSGenerator.toMatrix_apply] at ihL
      exact hLHS.trans (ihL.trans (congrFun (congrFun hwalk.symm _) _))
    · have hwalk := evalWalk_branch_inr_inl S (tR.leafNode bR) (tL.leafNode aL)
      have hmulQ := tallQ_toHSSChildTree_branch_left S aL row
      have hmulB := wideB_toHSSChildTree_branch_right S bR col
      have hsum : (lSub.tallQ * (S.trans dDownL dUpR rfl * rSub.wideB)) ⟨aL, row⟩ ⟨bR, col⟩ =
          ∑ c, (S.walkTransfer dDownL rfl
              (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL))))
              (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inl aL) row) c *
            ∑ c', S.trans dDownL dUpR rfl c c' *
              S.walkInput (rightWalk (tL := tL)
                (tR.isTree_graph.uniquePath (tR.leafNode bR) tR.root)) dUpR rfl c'
                (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inr bR) col) := by
        dsimp only [lSub, rSub]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hmulQ c, Matrix.mul_apply]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun c' _ ↦ ?_)
        rw [hmulB c']
      have hwalk' : (S.walkTransfer dDownL rfl
              (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL))) *
            (S.trans dDownL dUpR rfl * S.walkInput
              (rightWalk (tL := tL) (tR.isTree_graph.uniquePath (tR.leafNode bR) tR.root))
              dUpR rfl))
            (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inl aL) row)
            (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inr bR) col) =
          ∑ c, (S.walkTransfer dDownL rfl
              (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL))))
              (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inl aL) row) c *
            ∑ c', S.trans dDownL dUpR rfl c c' *
              S.walkInput (rightWalk (tL := tL)
                (tR.isTree_graph.uniquePath (tR.leafNode bR) tR.root)) dUpR rfl c'
                (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inr bR) col) :=
        (Matrix.mul_apply (M := S.walkTransfer dDownL rfl
            (leftWalk (tR := tR) (tL.isTree_graph.uniquePath tL.root (tL.leafNode aL))))).trans
          (Finset.sum_congr rfl fun c _ ↦ congrArg (_ * ·) (Matrix.mul_apply))
      have hmul : (S.toHSSGenerator).toMatrix ⟨Sum.inl aL, row⟩ ⟨Sum.inr bR, col⟩ =
          (lSub.tallQ * (S.trans dDownL dUpR rfl * rSub.wideB)) ⟨aL, row⟩ ⟨bR, col⟩ := by
        change (lSub.tallQ * S.trans dDownL dUpR rfl * rSub.wideB) ⟨aL, row⟩ ⟨bR, col⟩ = _
        rw [Matrix.mul_assoc]
      exact hmul.trans (hsum.trans (hwalk'.symm.trans (congrFun (congrFun hwalk.symm _) _)))
    · have hwalk := evalWalk_branch_inl_inr S (tL.leafNode bL) (tR.leafNode aR)
      have hmulQ := tallQ_toHSSChildTree_branch_right S aR row
      have hmulB := wideB_toHSSChildTree_branch_left S bL col
      have hsum : (rSub.tallQ * (S.trans dDownR dUpL rfl * lSub.wideB)) ⟨aR, row⟩ ⟨bL, col⟩ =
          ∑ c, (S.walkTransfer dDownR rfl
              (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR))))
              (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inr aR) row) c *
            ∑ c', S.trans dDownR dUpL rfl c c' *
              S.walkInput (leftWalk (tR := tR)
                (tL.isTree_graph.uniquePath (tL.leafNode bL) tL.root)) dUpL rfl c'
                (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inl bL) col) := by
        dsimp only [lSub, rSub]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hmulQ c, Matrix.mul_apply]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun c' _ ↦ ?_)
        rw [hmulB c']
      have hwalk' : (S.walkTransfer dDownR rfl
              (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR))) *
            (S.trans dDownR dUpL rfl * S.walkInput
              (leftWalk (tR := tR) (tL.isTree_graph.uniquePath (tL.leafNode bL) tL.root))
              dUpL rfl))
            (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inr aR) row)
            (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inl bL) col) =
          ∑ c, (S.walkTransfer dDownR rfl
              (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR))))
              (leafDimCast (HSSBinTree.branch tL tR) m (Sum.inr aR) row) c *
            ∑ c', S.trans dDownR dUpL rfl c c' *
              S.walkInput (leftWalk (tR := tR)
                (tL.isTree_graph.uniquePath (tL.leafNode bL) tL.root)) dUpL rfl c'
                (leafDimCast (HSSBinTree.branch tL tR) n (Sum.inl bL) col) :=
        (Matrix.mul_apply (M := S.walkTransfer dDownR rfl
            (rightWalk (tL := tL) (tR.isTree_graph.uniquePath tR.root (tR.leafNode aR))))).trans
          (Finset.sum_congr rfl fun c _ ↦ congrArg (_ * ·) (Matrix.mul_apply))
      have hmul : (S.toHSSGenerator).toMatrix ⟨Sum.inr aR, row⟩ ⟨Sum.inl bL, col⟩ =
          (rSub.tallQ * (S.trans dDownR dUpL rfl * lSub.wideB)) ⟨aR, row⟩ ⟨bL, col⟩ := by
        change (rSub.tallQ * S.trans dDownR dUpL rfl * lSub.wideB) ⟨aR, row⟩ ⟨bL, col⟩ = _
        rw [Matrix.mul_assoc]
      exact hmul.trans (hsum.trans (hwalk'.symm.trans (congrFun (congrFun hwalk.symm _) _)))
    · have hsub : rSub.toHSSGenerator = S.restrictRight.toHSSGenerator := by cases tR <;> rfl
      have hwalk : S.evalWalk ((HSSBinTree.branch tL tR).isTree_graph.uniquePath
            ((HSSBinTree.branch tL tR).leafNode (Sum.inr bR))
            ((HSSBinTree.branch tL tR).leafNode (Sum.inr aR))) =
          S.restrictRight.evalWalk
            (tR.isTree_graph.uniquePath (tR.leafNode bR) (tR.leafNode aR)) := by
        change S.evalWalk ((HSSBinTree.branch tL tR).isTree_graph.uniquePath
            (Sum.inr (Sum.inr (tR.leafNode bR))) (Sum.inr (Sum.inr (tR.leafNode aR)))) = _
        rw [uniquePath_branch_inr_inr, evalWalk_rightWalk S]
      have hRHS : (S.toHSSGenerator).toMatrix ⟨Sum.inr aR, row⟩ ⟨Sum.inr bR, col⟩ =
          S.restrictRight.toHSSGenerator.toMatrix ⟨aR, row⟩ ⟨bR, col⟩ := by
        change rSub.toHSSGenerator.toMatrix ⟨aR, row⟩ ⟨bR, col⟩ = _; rw [hsub]
      have ihR := congrFun (congrFun (TSSGenerator.toHSSGenerator_toMatrix S.restrictRight)
        ⟨aR, row⟩) ⟨bR, col⟩
      rw [Matrix.submatrix_apply, leafDimCast_sigmaLeafEquiv, leafDimCast_sigmaLeafEquiv,
        TSSGenerator.toMatrix_apply] at ihR
      exact hRHS.trans (ihR.trans (congrFun (congrFun hwalk.symm _) _))

end HSSTSSUnification


end Papers.arxiv_2402_13381
