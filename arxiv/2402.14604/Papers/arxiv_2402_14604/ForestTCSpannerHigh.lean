module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.ForestTCSpanner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General $k$-TC-Spanners on Rooted Trees (`arXiv:2402.14604`, Section 7)

This module completes the unconditional rooted-tree $k$-transitive-closure ($k$-TC) spanner
construction (`tcSpannerM`) for every integer $k \ge 1$ using bottom-up greedy tree marking and
hierarchical contraction (Thorup 1997, Raskhodnikova 2010).

## Main results

- `SizedTree.tcSpannerM`: for every $k \ge 1$ and valid `t : SizedTree α` of size $m$,
  computes in `TimeM ℕ` a directed edge list of genuine strict-ancestor pairs such that every
  strict ancestor pair in `t` is reachable in at most $k$ hops, with at most
  $20 m \cdot \lambda_k(m)$ edges (for $k \ge 2$) and at most $16 m (\lceil \log_2(m+1)\rceil + 1)$
  ticks (for $k \ge 2$).
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

namespace SizedTree

/-! ### Basic `SizedTree` helper lemmas across module boundary -/

theorem mem_root {α : Type*} (t : SizedTree α) : Mem t.root t := by
  cases t with
  | node v s chs =>
    rw [root_node, mem_node]
    exact Or.inl rfl

theorem mem_eq_root_or_desc {α : Type*} {x : α} {t : SizedTree α} (hx : Mem x t) :
    x = t.root ∨ TreeStrictAnc t.root x t := by
  cases t with
  | node v s chs =>
    rw [root_node]
    rw [mem_node] at hx
    rcases hx with rfl | ⟨ch, hch, hm⟩
    · exact Or.inl rfl
    · right; rw [treeStrictAnc_node]; exact Or.inl ⟨rfl, ch, hch, hm⟩

/-! ### Bottom-up greedy tree marking (`markTreeM` and `markTreeRootM`) -/

/-- An unmarked component excised between its immediate marked ancestor `topMarked` and optional
unique marked descendant `botMarked`, together with `spine` (its vertices above `botMarked`). -/
structure UnmarkedComp (α : Type*) where
  /-- Excised unmarked component tree. -/
  tree : SizedTree α
  /-- Immediate marked ancestor above `tree`. -/
  topMarked : α
  /-- Optional unique marked vertex immediately below `tree`. -/
  botMarked : Option α
  /-- Vertices on the path in `tree` above `botMarked`. -/
  spine : List α

/-- Bottom-up marking result for a subtree. -/
structure MarkRes (α : Type*) where
  /-- Immediate marked child subtrees exposed to the parent. -/
  markedKids : List (SizedTree α)
  /-- Residual unmarked subtree rooted at the current node, if any. -/
  topOpt : Option (SizedTree α)
  /-- Spine vertices from the current node down to a unique marked descendant, if any. -/
  spine : List α
  /-- Finalized unmarked components excised inside this subtree. -/
  comps : List (UnmarkedComp α)

/-- Accumulator over a list of sibling subtrees in `markListM`. -/
structure MarkListAcc (α : Type*) where
  /-- Collected marked child subtrees across processed siblings. -/
  mKids : List (SizedTree α)
  /-- Collected unmarked top subtrees across processed siblings. -/
  uTops : List (SizedTree α)
  /-- Total size of the collected unmarked top subtrees. -/
  uSum : ℕ
  /-- Spine vertices lying below the current parent toward a marked descendant. -/
  spineBelow : List α
  /-- Unmarked child components pending attachment to their marked parent. -/
  pending : List (SizedTree α × Option α × List α)
  /-- Already finalized unmarked components. -/
  comps : List (UnmarkedComp α)

/-- Converts pending unmarked child components into `UnmarkedComp` records attached below `v`. -/
def finalizeCompsM {α : Type*} (v : α) :
    List (SizedTree α × Option α × List α) → TimeM ℕ (List (UnmarkedComp α))
  | [] => pure []
  | (u, botOpt, sp) :: rest => do
    TimeM.tick 1
    let tl ← finalizeCompsM v rest
    pure (⟨u, v, botOpt, sp⟩ :: tl)

theorem finalizeCompsM_spec {α : Type*} (v : α)
    (ps : List (SizedTree α × Option α × List α)) :
    (finalizeCompsM v ps).time = ps.length ∧
    (finalizeCompsM v ps).ret = ps.map (fun p => ⟨p.1, v, p.2.1, p.2.2⟩) := by
  induction ps with
  | nil => simp [finalizeCompsM]
  | cons p rest ih =>
    rcases p with ⟨u, botOpt, sp⟩
    simp only [finalizeCompsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_bind, TimeM.ret_pure, List.length_cons, List.map_cons, ih.1, ih.2]
    exact ⟨by omega, trivial⟩

mutual
/-- Bottom-up greedy tree marking with block threshold `b ≥ 2`. -/
def markTreeM {α : Type*} (b : ℕ) : SizedTree α → TimeM ℕ (MarkRes α)
  | .node v _ chs => do
    TimeM.tick 1
    let acc ← markListM b chs
    if 2 ≤ acc.mKids.length ∨ b ≤ 1 + acc.uSum then
      let mv := SizedTree.mkNode v acc.mKids
      let newComps ← finalizeCompsM v acc.pending
      pure ⟨[mv], none, [], newComps ++ acc.comps⟩
    else
      let newTop := SizedTree.mkNode v acc.uTops
      let newSpine := if acc.mKids.isEmpty then [] else v :: acc.spineBelow
      pure ⟨acc.mKids, some newTop, newSpine, acc.comps⟩

/-- Auxiliary sibling scan for `markTreeM`. -/
def markListM {α : Type*} (b : ℕ) : List (SizedTree α) → TimeM ℕ (MarkListAcc α)
  | [] => pure ⟨[], [], 0, [], [], []⟩
  | ch :: rest => do
    TimeM.tick 1
    let r ← markTreeM b ch
    let acc ← markListM b rest
    let mKids := r.markedKids ++ acc.mKids
    let uTops := match r.topOpt with | none => acc.uTops | some u => u :: acc.uTops
    let uSum := (match r.topOpt with | none => 0 | some u => u.sz) + acc.uSum
    let spineBelow := if r.markedKids.isEmpty then acc.spineBelow else r.spine
    let pending := match r.topOpt with
      | none => acc.pending
      | some u => (u, r.markedKids.head?.map SizedTree.root, r.spine) :: acc.pending
    pure ⟨mKids, uTops, uSum, spineBelow, pending, r.comps ++ acc.comps⟩
end

/-- Root-forced greedy marking: always marks the root of `t`, returning the contracted marked tree
`M` and the list of unmarked components `comps` in `≤ 4 * t.sz` ticks. -/
def markTreeRootM {α : Type*} (b : ℕ) :
    SizedTree α → TimeM ℕ (SizedTree α × List (UnmarkedComp α))
  | .node v _ chs => do
    TimeM.tick 1
    let acc ← markListM b chs
    let M := SizedTree.mkNode v acc.mKids
    let newComps ← finalizeCompsM v acc.pending
    pure (M, newComps ++ acc.comps)

/-- Size of an optional unmarked top component. -/
def topSz {α : Type*} : Option (SizedTree α) → ℕ
  | none => 0
  | some u => u.sz

/-- Vertex `y` belongs to the marked-subtree portion `(m, comps)`. -/
def BelowMarked {α : Type*} (m : SizedTree α) (comps : List (UnmarkedComp α)) (y : α) : Prop :=
  Mem y m ∨ ∃ c ∈ comps, Mem y c.tree ∧ Mem c.topMarked m

/-- 5-case ancestor decomposition relative to marked tree `m` and unmarked components `comps`. -/
def DecompAnc {α : Type*} (m : SizedTree α) (comps : List (UnmarkedComp α))
    (x y : α) : Prop :=
  TreeStrictAnc x y m ∨
  (∃ c ∈ comps, Mem y c.tree ∧ (x = c.topMarked ∨ TreeStrictAnc x c.topMarked m)) ∨
  (∃ c ∈ comps, x ∈ c.spine ∧ ∃ bm, c.botMarked = some bm ∧ (bm = y ∨ TreeStrictAnc bm y m)) ∨
  (∃ c ∈ comps, TreeStrictAnc x y c.tree) ∨
  (∃ c₁ ∈ comps, ∃ c₂ ∈ comps, x ∈ c₁.spine ∧ Mem y c₂.tree ∧
    ∃ bm, c₁.botMarked = some bm ∧ (bm = c₂.topMarked ∨ TreeStrictAnc bm c₂.topMarked m))

/-- Validity of an `UnmarkedComp` inside `(t, m)` with threshold `b`. -/
def CompValid {α : Type*} (b : ℕ) (t m : SizedTree α) (c : UnmarkedComp α) : Prop :=
  c.tree.Valid ∧ c.tree.sz < b ∧ Mem c.topMarked m ∧
  (∀ x, Mem x c.tree → TreeStrictAnc c.topMarked x t) ∧
  (∀ u v, TreeStrictAnc u v c.tree → TreeStrictAnc u v t) ∧
  (∀ bm, c.botMarked = some bm →
    Mem bm m ∧ c.spine.length ≤ c.tree.sz ∧ ∀ x ∈ c.spine, TreeStrictAnc x bm t)

private theorem decompAnc_lift {α : Type*} {m M : SizedTree α} {cs CS : List (UnmarkedComp α)}
    {x y : α} (hsub : ∀ a b, TreeStrictAnc a b m → TreeStrictAnc a b M)
    (hcs : ∀ c ∈ cs, c ∈ CS) (h : DecompAnc m cs x y) : DecompAnc M CS x y := by
  rcases h with h1 | ⟨c, hc, hy, h2⟩ | ⟨c, hc, hx, bm, hbm, h2⟩ | ⟨c, hc, h2⟩ |
    ⟨c₁, hc₁, c₂, hc₂, hx, hy, bm, hbm, h2⟩
  · exact Or.inl (hsub x y h1)
  · exact Or.inr (Or.inl ⟨c, hcs c hc, hy, h2.imp_right (hsub x c.topMarked)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hcs c hc, hx, bm, hbm, h2.imp_right (hsub bm y)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hcs c hc, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c₁, hcs c₁ hc₁, c₂, hcs c₂ hc₂, hx, hy, bm, hbm,
      h2.imp_right (hsub bm c₂.topMarked)⟩)))

private theorem belowMarked_mono {α : Type*} {m : SizedTree α} {cs CS : List (UnmarkedComp α)}
    {y : α} (hcs : ∀ c ∈ cs, c ∈ CS) (h : BelowMarked m cs y) : BelowMarked m CS y := by
  rcases h with h1 | ⟨c, hc, hy, hm⟩
  · exact Or.inl h1
  · exact Or.inr ⟨c, hcs c hc, hy, hm⟩

private theorem length_le_sum_sz {α : Type*} (ts : List (SizedTree α))
    (hv : ∀ t ∈ ts, t.Valid) : ts.length ≤ (ts.map sz).sum := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := (hv t (List.mem_cons_self ..)).sz_pos
    have h2 := ih (fun c hc => hv c (List.mem_cons_of_mem _ hc))
    omega

/-- Specification invariant for `markTreeM b t`. -/
private def MarkTreeInv {α : Type*} (b : ℕ) (t : SizedTree α) (r : MarkRes α) (tm : ℕ) : Prop :=
  r.markedKids.length ≤ 1 ∧
  tm + topSz r.topOpt + 1 ≤ 4 * t.sz ∧
  topSz r.topOpt + (r.markedKids.map sz).sum + (r.comps.map fun c => c.tree.sz).sum = t.sz ∧
  match r.markedKids with
  | [] =>
      ∃ u, r.topOpt = some u ∧ u.Valid ∧ u.sz < b ∧ r.comps = [] ∧
      (∀ x, Mem x t ↔ Mem x u) ∧
      (∀ x y, TreeStrictAnc x y t ↔ TreeStrictAnc x y u)
  | [m] =>
      m.Valid ∧ b * m.sz + b ≤ 2 * (t.sz - topSz r.topOpt) ∧
      (∀ x, Mem x m → Mem x t) ∧
      (∀ x y, TreeStrictAnc x y m → TreeStrictAnc x y t) ∧
      (∀ c ∈ r.comps, CompValid b t m c) ∧
      match r.topOpt with
      | none =>
          r.spine = [] ∧
          (∀ x, Mem x t → BelowMarked m r.comps x) ∧
          (∀ x y, TreeStrictAnc x y t → DecompAnc m r.comps x y)
      | some u =>
          u.Valid ∧ u.sz < b ∧ r.spine.length ≤ u.sz ∧
          (∀ x ∈ r.spine, TreeStrictAnc x m.root t) ∧
          (∀ x, Mem x u → Mem x t) ∧
          (∀ x y, TreeStrictAnc x y u → TreeStrictAnc x y t) ∧
          (∀ x, Mem x t → Mem x u ∨ BelowMarked m r.comps x) ∧
          (∀ x y, TreeStrictAnc x y t →
            TreeStrictAnc x y u ∨ (x ∈ r.spine ∧ BelowMarked m r.comps y) ∨
            DecompAnc m r.comps x y)
  | _ :: _ :: _ => False

/-- Specification invariant for `markListM b chs`. -/
private def MarkListInv {α : Type*} (b : ℕ) (chs : List (SizedTree α))
    (acc : MarkListAcc α) (tm : ℕ) : Prop :=
  acc.pending.map Prod.fst = acc.uTops ∧
  acc.uSum = (acc.uTops.map sz).sum ∧
  tm + acc.uSum ≤ 4 * (chs.map sz).sum ∧
  acc.uSum + (acc.mKids.map sz).sum + (acc.comps.map fun c => c.tree.sz).sum = (chs.map sz).sum ∧
  b * (acc.mKids.map sz).sum + b * acc.mKids.length ≤ 2 * ((chs.map sz).sum - acc.uSum) ∧
  (∀ m ∈ acc.mKids, m.Valid ∧ ∃ ch ∈ chs,
    (∀ x, Mem x m → Mem x ch) ∧ (∀ x y, TreeStrictAnc x y m → TreeStrictAnc x y ch)) ∧
  (∀ p ∈ acc.pending, p.1.Valid ∧ p.1.sz < b ∧ ∃ ch ∈ chs,
    (∀ x, Mem x p.1 → Mem x ch) ∧ (∀ x y, TreeStrictAnc x y p.1 → TreeStrictAnc x y ch) ∧
    (∀ bm, p.2.1 = some bm →
      (∃ m ∈ acc.mKids, Mem bm m) ∧ p.2.2.length ≤ p.1.sz ∧
      ∀ x ∈ p.2.2, TreeStrictAnc x bm ch)) ∧
  (∀ c ∈ acc.comps, c.tree.Valid ∧ c.tree.sz < b ∧ (∃ m ∈ acc.mKids, Mem c.topMarked m) ∧
    (∃ ch ∈ chs, (∀ x, Mem x c.tree → TreeStrictAnc c.topMarked x ch) ∧
      (∀ x y, TreeStrictAnc x y c.tree → TreeStrictAnc x y ch)) ∧
    (∀ bm, c.botMarked = some bm →
      (∃ m ∈ acc.mKids, Mem bm m) ∧ c.spine.length ≤ c.tree.sz ∧
      ∃ ch ∈ chs, ∀ x ∈ c.spine, TreeStrictAnc x bm ch)) ∧
  (∀ ch ∈ chs, ∀ x, Mem x ch →
    (∃ p ∈ acc.pending, Mem x p.1) ∨ (∃ m ∈ acc.mKids, BelowMarked m acc.comps x)) ∧
  (∀ ch ∈ chs, ∀ x y, TreeStrictAnc x y ch →
    (∃ p ∈ acc.pending, TreeStrictAnc x y p.1) ∨
    (∃ p ∈ acc.pending, x ∈ p.2.2 ∧ ∃ bm, p.2.1 = some bm ∧
      ∃ m ∈ acc.mKids, m.root = bm ∧ BelowMarked m acc.comps y) ∨
    (∃ m ∈ acc.mKids, DecompAnc m acc.comps x y)) ∧
  (acc.mKids = [] → acc.comps = [] ∧
    (∀ ch ∈ chs, ∀ x, Mem x ch → ∃ u ∈ acc.uTops, Mem x u) ∧
    (∀ ch ∈ chs, ∀ x y, TreeStrictAnc x y ch → ∃ u ∈ acc.uTops, TreeStrictAnc x y u)) ∧
  (∀ m, acc.mKids = [m] →
    acc.spineBelow.length ≤ acc.uSum ∧
    (∀ x ∈ acc.spineBelow, ∃ ch ∈ chs, TreeStrictAnc x m.root ch) ∧
    (∀ ch ∈ chs, ∀ x, Mem x ch → (∃ u ∈ acc.uTops, Mem x u) ∨ BelowMarked m acc.comps x) ∧
    (∀ ch ∈ chs, ∀ x y, TreeStrictAnc x y ch →
      (∃ u ∈ acc.uTops, TreeStrictAnc x y u) ∨
      (x ∈ acc.spineBelow ∧ BelowMarked m acc.comps y) ∨
      DecompAnc m acc.comps x y))

/-- Shared helper for building the marked-root node `(mv, newComps ++ acc.comps)` from `MarkListInv`
(used identically in both the marked branch of `markTreeM` and `markTreeRootM`). -/
private theorem marked_node_from_acc {α : Type*} (b : ℕ) (v : α) (s : ℕ)
    (chs : List (SizedTree α)) (hs : s = 1 + (chs.map sz).sum)
    (acc : MarkListAcc α) (tm : ℕ) (hacc : MarkListInv b chs acc tm) :
    let t := SizedTree.node v s chs
    let mv := SizedTree.mkNode v acc.mKids
    let comps := (finalizeCompsM v acc.pending).ret ++ acc.comps
    mv.Valid ∧
    mv.sz + (comps.map fun c => c.tree.sz).sum = s ∧
    (∀ x, Mem x mv → Mem x t) ∧
    (∀ x y, TreeStrictAnc x y mv → TreeStrictAnc x y t) ∧
    (∀ c ∈ comps, CompValid b t mv c) ∧
    (∀ x, Mem x t → BelowMarked mv comps x) ∧
    (∀ x y, TreeStrictAnc x y t → DecompAnc mv comps x y) := by
  obtain ⟨hpfst, huSum, _, hsz_eq, _, hmKids, hpend, hcomps,
    hmem_cov, hanc_cov, _, _⟩ := hacc
  have hfin := finalizeCompsM_spec v acc.pending
  let mv := SizedTree.mkNode v acc.mKids
  let newC := (finalizeCompsM v acc.pending).ret
  let comps := newC ++ acc.comps
  have hmv_v : mv.Valid := Valid.mkNode v acc.mKids (fun m hm => (hmKids m hm).1)
  have hmv_sz : mv.sz = 1 + (acc.mKids.map sz).sum := by
    dsimp only [mv]; rw [mkNode_eq, sz_node]
  have hnewC_sz : (newC.map fun c => c.tree.sz).sum = acc.uSum := by
    dsimp only [newC]
    rw [hfin.2, List.map_map, huSum, ← hpfst, List.map_map]
    rfl
  have hsz_tot : mv.sz + (comps.map fun c => c.tree.sz).sum = s := by
    dsimp only [comps]
    rw [List.map_append, List.sum_append, hnewC_sz, hmv_sz, hs]
    omega
  have hmem_mv : ∀ x, Mem x mv → Mem x (.node v s chs) := by
    intro x hx
    dsimp only [mv] at hx
    rw [mkNode_eq, mem_node] at hx
    rw [mem_node]
    rcases hx with rfl | ⟨m, hm, hxm⟩
    · exact Or.inl rfl
    · obtain ⟨_, ch, hch, hsub, _⟩ := hmKids m hm
      exact Or.inr ⟨ch, hch, hsub x hxm⟩
  have hanc_mv : ∀ x y, TreeStrictAnc x y mv → TreeStrictAnc x y (.node v s chs) := by
    intro x y hxy
    dsimp only [mv] at hxy
    rw [mkNode_eq, treeStrictAnc_node] at hxy
    rw [treeStrictAnc_node]
    rcases hxy with ⟨rfl, m, hm, hym⟩ | ⟨m, hm, hxym⟩
    · obtain ⟨_, ch, hch, hsub, _⟩ := hmKids m hm
      exact Or.inl ⟨rfl, ch, hch, hsub y hym⟩
    · obtain ⟨_, ch, hch, _, hsub⟩ := hmKids m hm
      exact Or.inr ⟨ch, hch, hsub x y hxym⟩
  have hlift_m_mem : ∀ m ∈ acc.mKids, ∀ x, Mem x m → Mem x mv := fun m hm x hx => by
    dsimp only [mv]; rw [mkNode_eq, mem_node]; exact Or.inr ⟨m, hm, hx⟩
  have hlift_m_anc : ∀ m ∈ acc.mKids, ∀ x y, TreeStrictAnc x y m → TreeStrictAnc x y mv :=
    fun m hm x y hxy => by
      dsimp only [mv]; rw [mkNode_eq, treeStrictAnc_node]; exact Or.inr ⟨m, hm, hxy⟩
  have hcomp_val : ∀ c ∈ comps, CompValid b (.node v s chs) mv c := by
    intro c hc
    dsimp only [comps] at hc
    rw [List.mem_append] at hc
    rcases hc with hnew | hold
    · dsimp only [newC] at hnew
      rw [hfin.2, List.mem_map] at hnew
      obtain ⟨p, hp, rfl⟩ := hnew
      obtain ⟨hpv, hplt, ch, hch, hpmem, hpanc, hpbot⟩ := hpend p hp
      refine ⟨hpv, hplt, by dsimp only [mv]; rw [mkNode_eq, mem_node]; exact Or.inl rfl,
        fun x hx => by rw [treeStrictAnc_node]; exact Or.inl ⟨rfl, ch, hch, hpmem x hx⟩,
        fun x y hxy => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch, hch, hpanc x y hxy⟩,
        fun bm hbm => ?_⟩
      obtain ⟨⟨m, hm, hbm_m⟩, hsplen, hsp⟩ := hpbot bm hbm
      exact ⟨hlift_m_mem m hm bm hbm_m, hsplen,
        fun x hx => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch, hch, hsp x hx⟩⟩
    · obtain ⟨hcv, hclt, ⟨m, hm, htop⟩, ⟨ch, hch, hch_top, hch_anc⟩, hcbot⟩ := hcomps c hold
      refine ⟨hcv, hclt, hlift_m_mem m hm c.topMarked htop,
        fun x hx => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch, hch, hch_top x hx⟩,
        fun x y hxy => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch, hch, hch_anc x y hxy⟩,
        fun bm hbm => ?_⟩
      obtain ⟨⟨m', hm', hbm_m⟩, hsplen, ch', hch', hsp⟩ := hcbot bm hbm
      exact ⟨hlift_m_mem m' hm' bm hbm_m, hsplen,
        fun x hx => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch', hch', hsp x hx⟩⟩
  have hmem_all : ∀ x, Mem x (.node v s chs) → BelowMarked mv comps x := by
    intro x hx
    rw [mem_node] at hx
    rcases hx with rfl | ⟨ch, hch, hxch⟩
    · exact Or.inl (by dsimp only [mv]; rw [mkNode_eq, mem_node]; exact Or.inl rfl)
    · rcases hmem_cov ch hch x hxch with ⟨p, hp, hxp⟩ | ⟨m, hm, hbm⟩
      · right
        refine ⟨⟨p.1, v, p.2.1, p.2.2⟩,
          List.mem_append_left _ (by dsimp only [newC]; rw [hfin.2]; exact List.mem_map_of_mem hp),
          hxp, by dsimp only [mv]; rw [mkNode_eq, mem_node]; exact Or.inl rfl⟩
      · rcases hbm with hxm | ⟨c, hc, hxc, htop⟩
        · exact Or.inl (hlift_m_mem m hm x hxm)
        · exact Or.inr ⟨c, List.mem_append_right _ hc, hxc, hlift_m_mem m hm c.topMarked htop⟩
  have hanc_all : ∀ x y, TreeStrictAnc x y (.node v s chs) → DecompAnc mv comps x y := by
    intro x y hxy
    rw [treeStrictAnc_node] at hxy
    rcases hxy with ⟨rfl, ch, hch, hych⟩ | ⟨ch, hch, hxych⟩
    · rcases hmem_cov ch hch y hych with ⟨p, hp, hyp⟩ | ⟨m, hm, hbm⟩
      · right; left
        exact ⟨⟨p.1, x, p.2.1, p.2.2⟩,
          List.mem_append_left _ (by dsimp only [newC]; rw [hfin.2]; exact List.mem_map_of_mem hp),
          hyp, Or.inl rfl⟩
      · rcases hbm with hym | ⟨c, hc, hyc, htop⟩
        · left; dsimp only [mv]; rw [mkNode_eq, treeStrictAnc_node]; exact Or.inl ⟨rfl, m, hm, hym⟩
        · right; left
          refine ⟨c, List.mem_append_right _ hc, hyc, Or.inr ?_⟩
          dsimp only [mv]; rw [mkNode_eq, treeStrictAnc_node]; exact Or.inl ⟨rfl, m, hm, htop⟩
    · rcases hanc_cov ch hch x y hxych with
        ⟨p, hp, hxy_p⟩ | ⟨p, hp, hx_sp, bm, hbm, m, hm, hmr, hbelow⟩ | ⟨m, hm, hd⟩
      · right; right; right; left
        exact ⟨⟨p.1, v, p.2.1, p.2.2⟩,
          List.mem_append_left _ (by dsimp only [newC]; rw [hfin.2]; exact List.mem_map_of_mem hp),
          hxy_p⟩
      · have hc_mem : (⟨p.1, v, p.2.1, p.2.2⟩ : UnmarkedComp α) ∈ comps :=
          List.mem_append_left _ (by dsimp only [newC]; rw [hfin.2]; exact List.mem_map_of_mem hp)
        rcases hbelow with hym | ⟨c, hc, hyc, htop⟩
        · right; right; left
          refine ⟨⟨p.1, v, p.2.1, p.2.2⟩, hc_mem, hx_sp, bm, hbm, ?_⟩
          rcases mem_eq_root_or_desc hym with rfl | hdesc
          · exact Or.inl hmr.symm
          · rw [hmr] at hdesc; exact Or.inr (hlift_m_anc m hm bm y hdesc)
        · right; right; right; right
          refine ⟨⟨p.1, v, p.2.1, p.2.2⟩, hc_mem, c, List.mem_append_right _ hc,
            hx_sp, hyc, bm, hbm, ?_⟩
          rcases mem_eq_root_or_desc htop with heq | hdesc
          · exact Or.inl (hmr.symm.trans heq.symm)
          · rw [hmr] at hdesc; exact Or.inr (hlift_m_anc m hm bm c.topMarked hdesc)
      · exact decompAnc_lift (hlift_m_anc m hm) (fun c hc => List.mem_append_right _ hc) hd
  exact ⟨hmv_v, hsz_tot, hmem_mv, hanc_mv, hcomp_val, hmem_all, hanc_all⟩

mutual
private theorem markTreeM_spec {α : Type*} (b : ℕ) (hb : 2 ≤ b) (t : SizedTree α) (hv : t.Valid) :
    MarkTreeInv b t (markTreeM b t).ret (markTreeM b t).time := by
  cases t with
  | node v s chs =>
    rw [valid_node] at hv
    obtain ⟨hs, hchs⟩ := hv
    have hacc := markListM_spec b hb chs hchs
    simp only [markTreeM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    set acc := (markListM b chs).ret
    obtain ⟨hpfst, huSum, htm, hsz_eq, hpot, hmKids, hpend, hcomps,
      hmem_cov, hanc_cov, hnil, hsing⟩ := hacc
    have ht_sz : (SizedTree.node v s chs).sz = s := sz_node v s chs
    have hfin := finalizeCompsM_spec v acc.pending
    have huTops_valid : ∀ u ∈ acc.uTops, u.Valid := fun u hu => by
      rw [← hpfst, List.mem_map] at hu
      obtain ⟨p, hp, rfl⟩ := hu
      exact (hpend p hp).1
    have hpend_len : acc.pending.length ≤ acc.uSum := by
      have h1 : acc.pending.length = acc.uTops.length := by rw [← hpfst, List.length_map]
      rw [h1, huSum]
      exact length_le_sum_sz acc.uTops huTops_valid
    by_cases hmark : 2 ≤ acc.mKids.length ∨ b ≤ 1 + acc.uSum
    · simp only [hmark, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_pure, MarkTreeInv, topSz, List.length_singleton, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, ht_sz]
      have hmn := marked_node_from_acc b v s chs hs acc (markListM b chs).time
        ⟨hpfst, huSum, htm, hsz_eq, hpot, hmKids, hpend, hcomps,
          hmem_cov, hanc_cov, hnil, hsing⟩
      dsimp only at hmn
      obtain ⟨hmv_v, hsz_tot, hmem_mv, hanc_mv, hcomp_val, hmem_all, hanc_all⟩ := hmn
      have hmv_sz : (SizedTree.mkNode v acc.mKids).sz = 1 + (acc.mKids.map sz).sum := by
        rw [mkNode_eq, sz_node]
      have hpot_mv : b * (SizedTree.mkNode v acc.mKids).sz + b ≤ 2 * (s - 0) := by
        rw [Nat.sub_zero, hs, hmv_sz]
        have hmul : b * (1 + (acc.mKids.map sz).sum) + b =
            2 * b + b * (acc.mKids.map sz).sum := by ring
        rcases hmark with h2 | hbig
        · have : 2 * b ≤ acc.mKids.length * b := Nat.mul_le_mul_right b h2
          have : acc.mKids.length * b = b * acc.mKids.length := Nat.mul_comm _ _
          omega
        · omega
      exact ⟨le_rfl, by omega, by omega, hmv_v, hpot_mv, hmem_mv, hanc_mv, hcomp_val,
        trivial, hmem_all, hanc_all⟩
    · simp only [hmark, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, MarkTreeInv, topSz, ht_sz]
      push Not at hmark
      obtain ⟨hmk_le1, hu_lt_b⟩ := hmark
      let newTop := SizedTree.mkNode v acc.uTops
      have hnewTop_v : newTop.Valid := Valid.mkNode v acc.uTops huTops_valid
      have hnewTop_sz : (SizedTree.mkNode v acc.uTops).sz = 1 + acc.uSum := by
        rw [mkNode_eq, sz_node, huSum]
      have huTops_sub : ∀ u ∈ acc.uTops, ∃ ch ∈ chs,
          (∀ x, Mem x u → Mem x ch) ∧ (∀ x y, TreeStrictAnc x y u → TreeStrictAnc x y ch) := by
        intro u hu
        rw [← hpfst, List.mem_map] at hu
        obtain ⟨p, hp, rfl⟩ := hu
        obtain ⟨_, _, ch, hch, h1, h2, _⟩ := hpend p hp
        exact ⟨ch, hch, h1, h2⟩
      have hmem_newTop_sub : ∀ x, Mem x newTop → Mem x (.node v s chs) := by
        intro x hx
        dsimp only [newTop] at hx
        rw [mkNode_eq, mem_node] at hx; rw [mem_node]
        rcases hx with rfl | ⟨u, hu, hxu⟩
        · exact Or.inl rfl
        · obtain ⟨ch, hch, h1, _⟩ := huTops_sub u hu
          exact Or.inr ⟨ch, hch, h1 x hxu⟩
      have hanc_newTop_sub : ∀ x y, TreeStrictAnc x y newTop →
          TreeStrictAnc x y (.node v s chs) := by
        intro x y hxy
        dsimp only [newTop] at hxy
        rw [mkNode_eq, treeStrictAnc_node] at hxy; rw [treeStrictAnc_node]
        rcases hxy with ⟨rfl, u, hu, hyu⟩ | ⟨u, hu, hxyu⟩
        · obtain ⟨ch, hch, h1, _⟩ := huTops_sub u hu
          exact Or.inl ⟨rfl, ch, hch, h1 y hyu⟩
        · obtain ⟨ch, hch, _, h2⟩ := huTops_sub u hu
          exact Or.inr ⟨ch, hch, h2 x y hxyu⟩
      cases hmk : acc.mKids with
      | nil =>
        have hni := hnil hmk
        rw [hmk, hni.1] at hsz_eq
        simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsz_eq
        simp only [List.length_nil, List.map_nil, List.sum_nil, hni.1, Nat.add_zero, hnewTop_sz]
        refine ⟨by omega, by omega, by omega, newTop, rfl, hnewTop_v,
          by dsimp only [newTop]; omega, trivial,
          fun x => ⟨fun hx => ?_, hmem_newTop_sub x⟩,
          fun x y => ⟨fun hxy => ?_, hanc_newTop_sub x y⟩⟩
        · rw [mem_node] at hx; dsimp only [newTop]; rw [mkNode_eq, mem_node]
          rcases hx with rfl | ⟨ch, hch, hxch⟩
          · exact Or.inl rfl
          · exact Or.inr (hni.2.1 ch hch x hxch)
        · rw [treeStrictAnc_node] at hxy; dsimp only [newTop]; rw [mkNode_eq, treeStrictAnc_node]
          rcases hxy with ⟨rfl, ch, hch, hych⟩ | ⟨ch, hch, hxych⟩
          · exact Or.inl ⟨rfl, hni.2.1 ch hch y hych⟩
          · exact Or.inr (hni.2.2 ch hch x y hxych)
      | cons m rest_m =>
        cases rest_m with
        | cons _ _ => rw [hmk] at hmk_le1; simp at hmk_le1; omega
        | nil =>
          have hsi := hsing m hmk
          obtain ⟨hm_v, ch_m, hch_m, hm_mem, hm_anc⟩ := hmKids m (by rw [hmk]; simp)
          have hmk_sum : (acc.mKids.map sz).sum = m.sz := by rw [hmk]; simp
          have hmk_len : acc.mKids.length = 1 := by rw [hmk]; simp
          rw [hmk_sum] at hsz_eq hpot
          rw [hmk_len] at hpot
          simp only [List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, hnewTop_sz]
          refine ⟨le_rfl, by omega, by omega, hm_v, by omega,
            fun x hx => by rw [mem_node]; exact Or.inr ⟨ch_m, hch_m, hm_mem x hx⟩,
            fun x y hxy => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch_m, hch_m, hm_anc x y hxy⟩,
            fun c hc => ?_,
            hnewTop_v, by omega, by omega, fun x hx => ?_,
            hmem_newTop_sub, hanc_newTop_sub, fun x hx => ?_, fun x y hxy => ?_⟩
          · obtain ⟨hcv, hclt, ⟨m', hm', htop⟩, ⟨ch, hch, h1, h2⟩, hcbot⟩ := hcomps c hc
            rw [hmk, List.mem_singleton] at hm'; subst hm'
            refine ⟨hcv, hclt, htop,
              fun x hx => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch, hch, h1 x hx⟩,
              fun x y hxy => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch, hch, h2 x y hxy⟩,
              fun bm hbm => ?_⟩
            obtain ⟨⟨m'', hm'', hbm_m⟩, hsplen, ch', hch', hsp⟩ := hcbot bm hbm
            rw [hmk, List.mem_singleton] at hm''; subst hm''
            exact ⟨hbm_m, hsplen,
              fun x hx => by rw [treeStrictAnc_node]; exact Or.inr ⟨ch', hch', hsp x hx⟩⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rw [treeStrictAnc_node]
              exact Or.inl ⟨rfl, ch_m, hch_m, hm_mem m.root (mem_root m)⟩
            · obtain ⟨ch, hch, hanc⟩ := hsi.2.1 x hx'
              rw [treeStrictAnc_node]; exact Or.inr ⟨ch, hch, hanc⟩
          · rw [mem_node] at hx
            rcases hx with rfl | ⟨ch, hch, hxch⟩
            · left; rw [mkNode_eq, mem_node]; exact Or.inl rfl
            · rcases hsi.2.2.1 ch hch x hxch with ⟨u, hu, hxu⟩ | hbm
              · left; rw [mkNode_eq, mem_node]; exact Or.inr ⟨u, hu, hxu⟩
              · exact Or.inr hbm
          · rw [treeStrictAnc_node] at hxy
            rcases hxy with ⟨rfl, ch, hch, hych⟩ | ⟨ch, hch, hxych⟩
            · rcases hsi.2.2.1 ch hch y hych with ⟨u, hu, hyu⟩ | hbm
              · left; rw [mkNode_eq, treeStrictAnc_node]
                exact Or.inl ⟨rfl, u, hu, hyu⟩
              · right; left; exact ⟨List.mem_cons_self .., hbm⟩
            · rcases hsi.2.2.2 ch hch x y hxych with ⟨u, hu, hxyu⟩ | ⟨hsp, hbm⟩ | hd
              · left; rw [mkNode_eq, treeStrictAnc_node]
                exact Or.inr ⟨u, hu, hxyu⟩
              · right; left; exact ⟨List.mem_cons_of_mem _ hsp, hbm⟩
              · exact Or.inr (Or.inr hd)

private theorem markListM_spec {α : Type*} (b : ℕ) (hb : 2 ≤ b) (chs : List (SizedTree α))
    (hchs : ∀ ch ∈ chs, ch.Valid) :
    MarkListInv b chs (markListM b chs).ret (markListM b chs).time := by
  cases chs with
  | nil =>
    simp only [markListM, TimeM.ret_pure, TimeM.time_pure, MarkListInv, List.map_nil,
      List.sum_nil, List.length_nil, List.not_mem_nil, false_implies, implies_true, and_true,
      Nat.add_zero, Nat.mul_zero, Nat.sub_self, le_refl]
  | cons ch rest =>
    have hch_v : ch.Valid := hchs ch (List.mem_cons_self ..)
    have hrest_v : ∀ c ∈ rest, c.Valid := fun c hc => hchs c (List.mem_cons_of_mem _ hc)
    have hr := markTreeM_spec b hb ch hch_v
    have hacc := markListM_spec b hb rest hrest_v
    simp only [markListM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, MarkListInv, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.length_append]
    set r := (markTreeM b ch).ret
    set acc := (markListM b rest).ret
    obtain ⟨hr_len, hr_tm, hr_sz, hr_cases⟩ := hr
    obtain ⟨hpfst, huSum, htm, hsz_eq, hpot, hmKids, hpend, hcomps,
      hmem_cov, hanc_cov, hnil, hsing⟩ := hacc
    -- Case split on `r.markedKids` (`[]` vs `[m0]`)
    cases hrmk : r.markedKids with
    | nil =>
      rw [hrmk] at hr_cases hr_sz
      obtain ⟨u0, hu0_eq, hu0_v, hu0_lt, hr_comps, hu0_mem, hu0_anc⟩ := hr_cases
      rw [hu0_eq] at hr_tm hr_sz ⊢
      rw [hr_comps] at hr_sz ⊢
      simp only [topSz, List.map_nil, List.sum_nil, List.nil_append, List.length_nil,
        List.isEmpty_nil, ↓reduceIte, List.head?_nil, Option.map_none, List.map_cons,
        List.sum_cons, Nat.add_zero, Nat.zero_add] at hr_tm hr_sz ⊢
      refine ⟨by rw [hpfst], by omega, by omega, by omega, by omega,
        fun m hm => ?_, fun p hp => ?_, fun c hc => ?_,
        fun c hc x hx => ?_, fun c hc x y hxy => ?_,
        fun hmk0 => ?_, fun m hm1 => ?_⟩
      · obtain ⟨hmv, c, hc, h1, h2⟩ := hmKids m hm
        exact ⟨hmv, c, List.mem_cons_of_mem _ hc, h1, h2⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hu0_v, hu0_lt, ch, List.mem_cons_self ..,
            fun x hx => (hu0_mem x).mpr hx, fun x y hxy => (hu0_anc x y).mpr hxy,
            fun _ h => by cases h⟩
        · obtain ⟨hpv, hplt, c, hc, h1, h2, h3⟩ := hpend p hp'
          exact ⟨hpv, hplt, c, List.mem_cons_of_mem _ hc, h1, h2, h3⟩
      · obtain ⟨hcv, hclt, htop, ⟨c', hc', h1, h2⟩, hbot⟩ := hcomps c hc
        exact ⟨hcv, hclt, htop, ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩,
          fun bm hbm => by
            obtain ⟨hbm1, hbm2, c'', hc'', hsp⟩ := hbot bm hbm
            exact ⟨hbm1, hbm2, c'', List.mem_cons_of_mem _ hc'', hsp⟩⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inl ⟨(u0, none, r.spine), List.mem_cons_self .., (hu0_mem x).mp hx⟩
        · rcases hmem_cov c hc' x hx with ⟨p, hp, hxp⟩ | hbm
          · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
          · exact Or.inr hbm
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inl ⟨(u0, none, r.spine), List.mem_cons_self .., (hu0_anc x y).mp hxy⟩
        · rcases hanc_cov c hc' x y hxy with ⟨p, hp, h1⟩ | ⟨p, hp, h2⟩ | h3
          · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, h1⟩
          · exact Or.inr (Or.inl ⟨p, List.mem_cons_of_mem _ hp, h2⟩)
          · exact Or.inr (Or.inr h3)
      · have hni := hnil hmk0
        refine ⟨hni.1, fun c hc x hx => ?_, fun c hc x y hxy => ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨u0, List.mem_cons_self .., (hu0_mem x).mp hx⟩
          · obtain ⟨u, hu, hxu⟩ := hni.2.1 c hc' x hx
            exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨u0, List.mem_cons_self .., (hu0_anc x y).mp hxy⟩
          · obtain ⟨u, hu, hxyu⟩ := hni.2.2 c hc' x y hxy
            exact ⟨u, List.mem_cons_of_mem _ hu, hxyu⟩
      · have hsi := hsing m hm1
        refine ⟨by omega,
          fun x hx => by
            obtain ⟨c, hc, ha⟩ := hsi.2.1 x hx; exact ⟨c, List.mem_cons_of_mem _ hc, ha⟩,
          fun c hc x hx => ?_, fun c hc x y hxy => ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl ⟨u0, List.mem_cons_self .., (hu0_mem x).mp hx⟩
          · rcases hsi.2.2.1 c hc' x hx with ⟨u, hu, hxu⟩ | hbm
            · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hxu⟩
            · exact Or.inr hbm
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl ⟨u0, List.mem_cons_self .., (hu0_anc x y).mp hxy⟩
          · rcases hsi.2.2.2 c hc' x y hxy with ⟨u, hu, hxyu⟩ | hsp | hd
            · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hxyu⟩
            · exact Or.inr (Or.inl hsp)
            · exact Or.inr (Or.inr hd)
    | cons m0 rest_rm =>
      cases rest_rm with
      | cons _ _ => rw [hrmk] at hr_len; simp at hr_len
      | nil =>
        rw [hrmk] at hr_cases hr_sz
        obtain ⟨hm0_v, hm0_pot, hm0_mem, hm0_anc, hr_comps_v, hr_top_spec⟩ := hr_cases
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hr_sz
        have hpot_comb : b * (m0.sz + (acc.mKids.map sz).sum) + b * (1 + acc.mKids.length) ≤
            2 * (ch.sz + (rest.map sz).sum - (topSz r.topOpt + acc.uSum)) := by
          have h1 : b * (m0.sz + (acc.mKids.map sz).sum) + b * (1 + acc.mKids.length) =
              (b * m0.sz + b) + (b * (acc.mKids.map sz).sum + b * acc.mKids.length) := by ring
          omega
        -- Split on `r.topOpt`: `none` vs `some u0`
        cases hrtop : r.topOpt with
        | none =>
          rw [hrtop] at hr_tm hr_sz hm0_pot hpot_comb hr_top_spec
          obtain ⟨hr_sp_nil, hr_mem, hr_anc⟩ := hr_top_spec
          simp only [topSz, List.cons_append, List.nil_append, List.map_cons, List.sum_cons,
            List.map_nil, List.sum_nil, List.length_cons, List.length_nil,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add, Nat.add_zero] at hr_tm hr_sz hm0_pot hpot_comb ⊢
          refine ⟨hpfst, huSum, by omega, by omega, by omega,
            fun m hm => ?_, fun p hp => ?_, fun c hc => ?_,
            fun c hc x hx => ?_, fun c hc x y hxy => ?_,
            (fun h => by cases h), fun m hm1 => ?_⟩
          · rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨hm0_v, ch, List.mem_cons_self .., hm0_mem, hm0_anc⟩
            · obtain ⟨hmv, c, hc, h1, h2⟩ := hmKids m hm'
              exact ⟨hmv, c, List.mem_cons_of_mem _ hc, h1, h2⟩
          · obtain ⟨hpv, hplt, c, hc, h1, h2, h3⟩ := hpend p hp
            exact ⟨hpv, hplt, c, List.mem_cons_of_mem _ hc, h1, h2, fun bm hbm => by
              obtain ⟨⟨m, hm, hbm_m⟩, hspl, hsp⟩ := h3 bm hbm
              exact ⟨⟨m, List.mem_cons_of_mem _ hm, hbm_m⟩, hspl, hsp⟩⟩
          · rcases List.mem_append.mp hc with hc1 | hc2
            · obtain ⟨hcv, hclt, htop, h1, h2, hbot⟩ := hr_comps_v c hc1
              exact ⟨hcv, hclt, ⟨m0, List.mem_cons_self .., htop⟩,
                ⟨ch, List.mem_cons_self .., h1, h2⟩, fun bm hbm => by
                  obtain ⟨hbm_m, hspl, hsp⟩ := hbot bm hbm
                  exact ⟨⟨m0, List.mem_cons_self .., hbm_m⟩, hspl, ch, List.mem_cons_self .., hsp⟩⟩
            · obtain ⟨hcv, hclt, ⟨m, hm, htop⟩, ⟨c', hc', h1, h2⟩, hbot⟩ := hcomps c hc2
              exact ⟨hcv, hclt, ⟨m, List.mem_cons_of_mem _ hm, htop⟩,
                ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩, fun bm hbm => by
                  obtain ⟨⟨m', hm', hbm_m⟩, hspl, c'', hc'', hsp⟩ := hbot bm hbm
                  exact ⟨⟨m', List.mem_cons_of_mem _ hm', hbm_m⟩, hspl,
                    c'', List.mem_cons_of_mem _ hc'', hsp⟩⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact Or.inr ⟨m0, List.mem_cons_self ..,
                belowMarked_mono (fun _ h => List.mem_append_left _ h) (hr_mem x hx)⟩
            · rcases hmem_cov c hc' x hx with hp | ⟨m, hm, hbm⟩
              · exact Or.inl hp
              · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm,
                  belowMarked_mono (fun _ h => List.mem_append_right _ h) hbm⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact Or.inr (Or.inr ⟨m0, List.mem_cons_self ..,
                decompAnc_lift (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)
                  (hr_anc x y hxy)⟩)
            · rcases hanc_cov c hc' x y hxy with hp | ⟨p, hp, hxsp, bm, hbm, m, hm, hmr, hbel⟩ |
                ⟨m, hm, hd⟩
              · exact Or.inl hp
              · exact Or.inr (Or.inl ⟨p, hp, hxsp, bm, hbm, m, List.mem_cons_of_mem _ hm, hmr,
                  belowMarked_mono (fun _ h => List.mem_append_right _ h) hbel⟩)
              · exact Or.inr (Or.inr ⟨m, List.mem_cons_of_mem _ hm,
                  decompAnc_lift (fun _ _ h => h) (fun _ h => List.mem_append_right _ h) hd⟩)
          · injection hm1 with hm_eq hacc_nil
            subst hm_eq
            have hni := hnil hacc_nil
            rw [hr_sp_nil]
            refine ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
              fun c hc x hx => ?_, fun c hc x y hxy => ?_⟩
            · rcases List.mem_cons.mp hc with rfl | hc'
              · exact Or.inr (belowMarked_mono (fun _ h => List.mem_append_left _ h) (hr_mem x hx))
              · exact Or.inl (hni.2.1 c hc' x hx)
            · rcases List.mem_cons.mp hc with rfl | hc'
              · exact Or.inr (Or.inr (decompAnc_lift (fun _ _ h => h)
                  (fun _ h => List.mem_append_left _ h) (hr_anc x y hxy)))
              · exact Or.inl (hni.2.2 c hc' x y hxy)
        | some u0 =>
          rw [hrtop] at hr_tm hr_sz hm0_pot hpot_comb hr_top_spec
          obtain ⟨hu0_v, hu0_lt, hsp_len, hsp_anc, hu0_mem, hu0_anc, hr_mem, hr_anc⟩ := hr_top_spec
          simp only [topSz, List.cons_append, List.nil_append, List.map_cons, List.sum_cons,
            List.map_nil, List.sum_nil, List.length_cons, List.length_nil,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.head?_cons, Option.map_some, Nat.zero_add,
            Nat.add_zero] at hr_tm hr_sz hm0_pot hpot_comb ⊢
          refine ⟨by rw [hpfst], by omega, by omega, by omega, by omega,
            fun m hm => ?_, fun p hp => ?_, fun c hc => ?_,
            fun c hc x hx => ?_, fun c hc x y hxy => ?_,
            (fun h => by cases h), fun m hm1 => ?_⟩
          · rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨hm0_v, ch, List.mem_cons_self .., hm0_mem, hm0_anc⟩
            · obtain ⟨hmv, c, hc, h1, h2⟩ := hmKids m hm'
              exact ⟨hmv, c, List.mem_cons_of_mem _ hc, h1, h2⟩
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hu0_v, hu0_lt, ch, List.mem_cons_self .., hu0_mem, hu0_anc, fun bm hbm => by
                injection hbm with hbm_eq; subst hbm_eq
                exact ⟨⟨m0, List.mem_cons_self .., mem_root m0⟩, hsp_len, hsp_anc⟩⟩
            · obtain ⟨hpv, hplt, c, hc, h1, h2, h3⟩ := hpend p hp'
              exact ⟨hpv, hplt, c, List.mem_cons_of_mem _ hc, h1, h2, fun bm hbm => by
                obtain ⟨⟨m, hm, hbm_m⟩, hspl, hsp⟩ := h3 bm hbm
                exact ⟨⟨m, List.mem_cons_of_mem _ hm, hbm_m⟩, hspl, hsp⟩⟩
          · rcases List.mem_append.mp hc with hc1 | hc2
            · obtain ⟨hcv, hclt, htop, h1, h2, hbot⟩ := hr_comps_v c hc1
              exact ⟨hcv, hclt, ⟨m0, List.mem_cons_self .., htop⟩,
                ⟨ch, List.mem_cons_self .., h1, h2⟩, fun bm hbm => by
                  obtain ⟨hbm_m, hspl, hsp⟩ := hbot bm hbm
                  exact ⟨⟨m0, List.mem_cons_self .., hbm_m⟩, hspl, ch, List.mem_cons_self .., hsp⟩⟩
            · obtain ⟨hcv, hclt, ⟨m, hm, htop⟩, ⟨c', hc', h1, h2⟩, hbot⟩ := hcomps c hc2
              exact ⟨hcv, hclt, ⟨m, List.mem_cons_of_mem _ hm, htop⟩,
                ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩, fun bm hbm => by
                  obtain ⟨⟨m', hm', hbm_m⟩, hspl, c'', hc'', hsp⟩ := hbot bm hbm
                  exact ⟨⟨m', List.mem_cons_of_mem _ hm', hbm_m⟩, hspl,
                    c'', List.mem_cons_of_mem _ hc'', hsp⟩⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · rcases hr_mem x hx with hxu | hbm
              · exact Or.inl ⟨(u0, some m0.root, r.spine), List.mem_cons_self .., hxu⟩
              · exact Or.inr ⟨m0, List.mem_cons_self ..,
                  belowMarked_mono (fun _ h => List.mem_append_left _ h) hbm⟩
            · rcases hmem_cov c hc' x hx with ⟨p, hp, hxp⟩ | ⟨m, hm, hbm⟩
              · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
              · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm,
                  belowMarked_mono (fun _ h => List.mem_append_right _ h) hbm⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · rcases hr_anc x y hxy with hxyu | ⟨hxsp, hbm⟩ | hd
              · exact Or.inl ⟨(u0, some m0.root, r.spine), List.mem_cons_self .., hxyu⟩
              · exact Or.inr (Or.inl ⟨(u0, some m0.root, r.spine), List.mem_cons_self ..,
                  hxsp, m0.root, rfl, m0, List.mem_cons_self .., rfl,
                  belowMarked_mono (fun _ h => List.mem_append_left _ h) hbm⟩)
              · exact Or.inr (Or.inr ⟨m0, List.mem_cons_self ..,
                  decompAnc_lift (fun _ _ h => h) (fun _ h => List.mem_append_left _ h) hd⟩)
            · rcases hanc_cov c hc' x y hxy with
                ⟨p, hp, h1⟩ | ⟨p, hp, hxsp, bm, hbm, m, hm, hmr, hbel⟩ | ⟨m, hm, hd⟩
              · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, h1⟩
              · exact Or.inr (Or.inl ⟨p, List.mem_cons_of_mem _ hp, hxsp, bm, hbm,
                  m, List.mem_cons_of_mem _ hm, hmr,
                  belowMarked_mono (fun _ h => List.mem_append_right _ h) hbel⟩)
              · exact Or.inr (Or.inr ⟨m, List.mem_cons_of_mem _ hm,
                  decompAnc_lift (fun _ _ h => h) (fun _ h => List.mem_append_right _ h) hd⟩)
          · injection hm1 with hm_eq hacc_nil
            subst hm_eq
            have hni := hnil hacc_nil
            refine ⟨by omega, fun x hx => ⟨ch, List.mem_cons_self .., hsp_anc x hx⟩,
              fun c hc x hx => ?_, fun c hc x y hxy => ?_⟩
            · rcases List.mem_cons.mp hc with rfl | hc'
              · rcases hr_mem x hx with hxu | hbm
                · exact Or.inl ⟨u0, List.mem_cons_self .., hxu⟩
                · exact Or.inr (belowMarked_mono (fun _ h => List.mem_append_left _ h) hbm)
              · obtain ⟨u, hu, hxu⟩ := hni.2.1 c hc' x hx
                exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hxu⟩
            · rcases List.mem_cons.mp hc with rfl | hc'
              · rcases hr_anc x y hxy with hxyu | ⟨hxsp, hbm⟩ | hd
                · exact Or.inl ⟨u0, List.mem_cons_self .., hxyu⟩
                · exact Or.inr (Or.inl ⟨hxsp,
                    belowMarked_mono (fun _ h => List.mem_append_left _ h) hbm⟩)
                · exact Or.inr (Or.inr (decompAnc_lift (fun _ _ h => h)
                    (fun _ h => List.mem_append_left _ h) hd))
              · obtain ⟨u, hu, hxyu⟩ := hni.2.2 c hc' x y hxy
                exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hxyu⟩
end

theorem markTreeRootM_spec {α : Type*} (b : ℕ) (hb : 2 ≤ b) (t : SizedTree α) (hv : t.Valid) :
    let res := (markTreeRootM b t).ret
    let M := res.1
    let comps := res.2
    (markTreeRootM b t).time ≤ 4 * t.sz ∧
    M.Valid ∧
    b * (M.sz - 1) ≤ 2 * t.sz ∧
    M.sz + (comps.map fun c => c.tree.sz).sum = t.sz ∧
    (∀ x y, TreeStrictAnc x y M → TreeStrictAnc x y t) ∧
    (∀ c ∈ comps, CompValid b t M c) ∧
    (∀ x y, TreeStrictAnc x y t → DecompAnc M comps x y) := by
  cases t with
  | node v s chs =>
    rw [valid_node] at hv
    obtain ⟨hs, hchs⟩ := hv
    have hacc := markListM_spec b hb chs hchs
    have hmn := marked_node_from_acc b v s chs hs (markListM b chs).ret (markListM b chs).time hacc
    obtain ⟨hpfst, huSum, htm, _, hpot, _, hpend, _, _, _, _, _⟩ := hacc
    dsimp only at hmn
    obtain ⟨hmv_v, hsz_tot, _, hanc_mv, hcomp_val, _, hanc_all⟩ := hmn
    have hfin := finalizeCompsM_spec v (markListM b chs).ret.pending
    have huTops_valid : ∀ u ∈ (markListM b chs).ret.uTops, u.Valid := fun u hu => by
      rw [← hpfst, List.mem_map] at hu
      obtain ⟨p, hp, rfl⟩ := hu
      exact (hpend p hp).1
    have hpend_len : (markListM b chs).ret.pending.length ≤ (markListM b chs).ret.uSum := by
      have h1 : (markListM b chs).ret.pending.length = (markListM b chs).ret.uTops.length := by
        rw [← hpfst, List.length_map]
      rw [h1, huSum]
      exact length_le_sum_sz _ huTops_valid
    have hmv_sz : (SizedTree.mkNode v (markListM b chs).ret.mKids).sz =
        1 + ((markListM b chs).ret.mKids.map sz).sum := by rw [mkNode_eq, sz_node]
    have ht_sz : (SizedTree.node v s chs).sz = s := sz_node v s chs
    simp only [markTreeRootM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, ht_sz]
    refine ⟨by omega, hmv_v, ?_, hsz_tot, hanc_mv, hcomp_val, hanc_all⟩
    rw [hmv_sz, Nat.add_sub_cancel_left]
    omega

/-! ### Shared 5-case reachability lemma and general `k`-TC-spanner (`tcSpannerM`) -/

private theorem reachIn_of_decompAnc {α : Type*} {M : SizedTree α}
    {comps : List (UnmarkedComp α)} {esM esC : List (α × α)} {kM : ℕ}
    (hM : ∀ a b, TreeStrictAnc a b M → ReachIn esM kM a b)
    (hC : ∀ c ∈ comps,
      (∀ x, Mem x c.tree → (c.topMarked, x) ∈ esC) ∧
      (∀ bm, c.botMarked = some bm → ∀ x ∈ c.spine, (x, bm) ∈ esC) ∧
      (∀ a b, TreeStrictAnc a b c.tree → ReachIn esC (kM + 2) a b))
    {u v : α} (hd : DecompAnc M comps u v) :
    ReachIn (esM ++ esC) (kM + 2) u v := by
  have liftM : ∀ {k a b}, ReachIn esM k a b → ReachIn (esM ++ esC) k a b :=
    fun h => h.mono_edges (fun _ he => List.mem_append_left _ he)
  have liftC : ∀ {k a b}, ReachIn esC k a b → ReachIn (esM ++ esC) k a b :=
    fun h => h.mono_edges (fun _ he => List.mem_append_right _ he)
  rcases hd with h1 | ⟨c, hc, hv, rfl | hanc⟩ | ⟨c, hc, hu, bm, hbm, rfl | hanc⟩ |
    ⟨c, hc, huv⟩ | ⟨c₁, hc₁, c₂, hc₂, hu, hv, bm, hbm, heq | hanc⟩
  · exact (liftM (hM u v h1)).mono_hops (by omega)
  · exact (ReachIn.single (List.mem_append_right _ ((hC c hc).1 v hv))).mono_hops (by omega)
  · exact ((liftM (hM u c.topMarked hanc)).trans
      (ReachIn.single (List.mem_append_right _ ((hC c hc).1 v hv)))).mono_hops (by omega)
  · exact (ReachIn.single (List.mem_append_right _ ((hC c hc).2.1 bm hbm u hu))).mono_hops
      (by omega)
  · exact ((ReachIn.single (List.mem_append_right _ ((hC c hc).2.1 bm hbm u hu))).trans
      (liftM (hM bm v hanc))).mono_hops (by omega)
  · exact liftC ((hC c hc).2.2 u v huv)
  · rw [heq] at hbm
    exact ((ReachIn.single (List.mem_append_right _ ((hC c₁ hc₁).2.1 c₂.topMarked hbm u hu))).trans
      (ReachIn.single (List.mem_append_right _ ((hC c₂ hc₂).1 v hv)))).mono_hops (by omega)
  · have h1 : ReachIn (esM ++ esC) 1 u bm :=
      ReachIn.single (List.mem_append_right _ ((hC c₁ hc₁).2.1 bm hbm u hu))
    have h2 : ReachIn (esM ++ esC) kM bm c₂.topMarked := liftM (hM bm c₂.topMarked hanc)
    have h3 : ReachIn (esM ++ esC) 1 c₂.topMarked v :=
      ReachIn.single (List.mem_append_right _ ((hC c₂ hc₂).1 v hv))
    exact ((h1.trans h2).trans h3).mono_hops (by omega)

mutual
/-- Fuel-bounded `3`-TC-spanner (`O(m λ_3(m))` edges, `≤ 16 m (clog 2 (m+1)+1)` ticks, `≤ 3`
hops). -/
def tcSpanner3AuxM {α : Type*} : ℕ → SizedTree α → TimeM ℕ (List (α × α))
  | 0, _ => pure []
  | fuel + 1, t => do
    if t.sz < 1024 then tcSpanner2M t
    else
      let b := 2 * Nat.sqrt t.sz + 2
      let (M, comps) ← markTreeRootM b t
      let eM ← tcSpanner1M M
      let eC ← tcSpanner3CompsM fuel comps
      pure (eM ++ eC)

/-- Processes unmarked components for `tcSpanner3AuxM`. -/
def tcSpanner3CompsM {α : Type*} (fuel : ℕ) :
    List (UnmarkedComp α) → TimeM ℕ (List (α × α))
  | [] => pure []
  | c :: rest => do
    let vs ← toListM c.tree
    let eTop ← pairLeftM c.topMarked vs
    let eBot ← match c.botMarked with
      | none => pure []
      | some bm => pairRightM bm c.spine
    let eRec ← tcSpanner3AuxM fuel c.tree
    let eRest ← tcSpanner3CompsM fuel rest
    pure (eTop ++ eBot ++ eRec ++ eRest)
end

private theorem clog2_le_ten_of_lt_1024 {m : ℕ} (hm : m < 1024) :
    Nat.clog 2 (m + 1) ≤ 10 := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  have : 2 ^ 10 = 1024 := by decide
  omega

private theorem tcSpanner3AuxM_spec {α : Type*} (fuel : ℕ) :
    ∀ (t : SizedTree α), t.Valid → t.sz ≤ fuel →
      (tcSpanner3AuxM fuel t).ret.length ≤ 20 * t.sz * rowInverseAckermann 3 t.sz ∧
      (tcSpanner3AuxM fuel t).time ≤ 16 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ∧
      (∀ e ∈ (tcSpanner3AuxM fuel t).ret, TreeStrictAnc e.1 e.2 t) ∧
      (∀ u v, TreeStrictAnc u v t → ReachIn (tcSpanner3AuxM fuel t).ret 3 u v) := by
  induction fuel with
  | zero => intro t hv hle; have := hv.sz_pos; omega
  | succ fuel ih =>
    intro t hv hle
    unfold tcSpanner3AuxM
    split_ifs with hsmall
    · have h2 := tcSpanner2M_spec t hv
      have hlog := clog2_le_ten_of_lt_1024 hsmall
      have hrow : rowInverseAckermann 3 t.sz = 1 :=
        rowInverseAckermann_eq_one_of_lt (by omega) hsmall
      have hlen : t.sz * Nat.clog 2 (t.sz + 1) ≤ 20 * t.sz * rowInverseAckermann 3 t.sz := by
        rw [hrow, Nat.mul_one]
        calc t.sz * Nat.clog 2 (t.sz + 1) ≤ t.sz * 10 := Nat.mul_le_mul_left _ hlog
          _ ≤ 20 * t.sz := by omega
      have htm : 6 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ≤
          16 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact ⟨h2.1.trans hlen, h2.2.1.trans htm, h2.2.2.1,
        fun u v huv => (h2.2.2.2 u v huv).mono_hops (by omega)⟩
    · push Not at hsmall
      set m := t.sz
      set b := 2 * Nat.sqrt m + 2
      have hb2 : 2 ≤ b := by omega
      have hb_lt_m : b < m := two_sqrt_add_two_lt hsmall
      have hb_def : b = 2 * Nat.sqrt m + 2 := rfl
      have h2b_le : 2 * b ≤ m := by
        have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
        have hge : 32 ≤ Nat.sqrt m := by rw [Nat.le_sqrt]; omega
        nlinarith [hb_def]
      have hmark := markTreeRootM_spec b hb2 t hv
      dsimp only at hmark
      obtain ⟨hmk_tm, hM_v, hM_pot, hsz_sum, hM_anc, hC_val, hdecomp⟩ := hmark
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        List.length_append, List.mem_append]
      set M := (markTreeRootM b t).ret.1
      set comps := (markTreeRootM b t).ret.2
      have hM_sz_le : M.sz ≤ Nat.sqrt m + 1 := by
        have hsq_lt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
        have hmul : b * (M.sz - 1) < b * (Nat.sqrt m + 1) := by
          have : 2 * m < b * (Nat.sqrt m + 1) := by nlinarith [hb_def, hsq_lt]
          exact lt_of_le_of_lt hM_pot this
        have hsub : M.sz - 1 < Nat.sqrt m + 1 := Nat.lt_of_mul_lt_mul_left hmul
        omega
      have hM_sq : M.sz * M.sz ≤ 2 * m := by
        have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
        have hge : 32 ≤ Nat.sqrt m := by rw [Nat.le_sqrt]; omega
        nlinarith
      have heM := tcSpanner1M_spec M hM_v
      -- Process `comps` inductively
      have hcomps_spec : ∀ (cs : List (UnmarkedComp α)), (∀ c ∈ cs, CompValid b t M c) →
          (tcSpanner3CompsM fuel cs).ret.length ≤
            (2 + 20 * rowInverseAckermann 3 b) * (cs.map fun c => c.tree.sz).sum ∧
          (tcSpanner3CompsM fuel cs).time ≤
            (3 + 16 * Nat.clog 2 (m + 1)) * (cs.map fun c => c.tree.sz).sum ∧
          (∀ e ∈ (tcSpanner3CompsM fuel cs).ret, TreeStrictAnc e.1 e.2 t) ∧
          (∀ c ∈ cs,
            (∀ x, Mem x c.tree → (c.topMarked, x) ∈ (tcSpanner3CompsM fuel cs).ret) ∧
            (∀ bm, c.botMarked = some bm →
              ∀ x ∈ c.spine, (x, bm) ∈ (tcSpanner3CompsM fuel cs).ret) ∧
            (∀ a b', TreeStrictAnc a b' c.tree →
              ReachIn (tcSpanner3CompsM fuel cs).ret 3 a b')) := by
        intro cs hcs
        induction cs with
        | nil => simp [tcSpanner3CompsM]
        | cons c rest ihC =>
          obtain ⟨hcv, hclt, _, hc_top, hc_anc, hc_bot⟩ := hcs c (List.mem_cons_self ..)
          have hihC := ihC (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
          have hvs := toListM_spec c.tree hcv
          have heTop := pairLeftM_spec c.topMarked (toListM c.tree).ret
          have hrec := ih c.tree hcv (by omega)
          have hrow_le : rowInverseAckermann 3 c.tree.sz ≤ rowInverseAckermann 3 b :=
            rowInverseAckermann_mono 3 (by omega)
          have hrec_len : (tcSpanner3AuxM fuel c.tree).ret.length ≤
              20 * rowInverseAckermann 3 b * c.tree.sz := by
            calc _ ≤ 20 * c.tree.sz * rowInverseAckermann 3 c.tree.sz := hrec.1
              _ ≤ 20 * c.tree.sz * rowInverseAckermann 3 b := Nat.mul_le_mul_left _ hrow_le
              _ = 20 * rowInverseAckermann 3 b * c.tree.sz := by ring
          have hclog_c : Nat.clog 2 (c.tree.sz + 1) + 1 ≤ Nat.clog 2 (m + 1) :=
            clog2_half_add_one_le (by omega) (by omega)
          have hrec_tm : (tcSpanner3AuxM fuel c.tree).time ≤
              16 * Nat.clog 2 (m + 1) * c.tree.sz := by
            calc _ ≤ 16 * c.tree.sz * (Nat.clog 2 (c.tree.sz + 1) + 1) := hrec.2.1
              _ ≤ 16 * c.tree.sz * Nat.clog 2 (m + 1) := Nat.mul_le_mul_left _ hclog_c
              _ = 16 * Nat.clog 2 (m + 1) * c.tree.sz := by ring
          simp only [tcSpanner3CompsM, TimeM.ret_bind, TimeM.time_bind]
          cases hbot_eq : c.botMarked with
          | none =>
            dsimp only
            simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
              List.length_append, List.length_nil, List.mem_append, List.map_cons, List.sum_cons]
            set S := (rest.map fun c => c.tree.sz).sum
            have hd1 : (2 + 20 * rowInverseAckermann 3 b) * (c.tree.sz + S) =
                2 * c.tree.sz + 20 * rowInverseAckermann 3 b * c.tree.sz +
                (2 + 20 * rowInverseAckermann 3 b) * S := by ring
            have hd2 : (3 + 16 * Nat.clog 2 (m + 1)) * (c.tree.sz + S) =
                3 * c.tree.sz + 16 * Nat.clog 2 (m + 1) * c.tree.sz +
                (3 + 16 * Nat.clog 2 (m + 1)) * S := by ring
            refine ⟨by omega, by omega, fun e he => ?_, fun c' hc' => ?_⟩
            · rcases he with ((he1 | he2) | he3) | he4
              · obtain ⟨heq, hx⟩ := (heTop.2.2 e).mp he1
                rw [heq]; exact hc_top e.2 ((hvs.2.2 e.2).mp hx)
              · cases he2
              · exact hc_anc e.1 e.2 (hrec.2.2.1 e he3)
              · exact hihC.2.2.1 e he4
            · rcases List.mem_cons.mp hc' with rfl | hc''
              · refine ⟨fun x hx => Or.inl (Or.inl (Or.inl
                    ((heTop.2.2 (c'.topMarked, x)).mpr ⟨rfl, (hvs.2.2 x).mpr hx⟩))),
                  (fun bm hbm => by rw [hbot_eq] at hbm; cases hbm),
                  fun a b' hab => (hrec.2.2.2 a b' hab).mono_edges
                    (fun _ h => by simp only [List.mem_append]; left; right; exact h)⟩
              · obtain ⟨htop', hbot', hrec'⟩ := hihC.2.2.2 c' hc''
                exact ⟨fun x hx => Or.inr (htop' x hx),
                  fun bm hbm x hx => Or.inr (hbot' bm hbm x hx),
                  fun a b' hab => (hrec' a b' hab).mono_edges
                    (fun _ h => by simp only [List.mem_append]; right; exact h)⟩
          | some bm =>
            obtain ⟨_, hsplen, hsp_anc⟩ := hc_bot bm hbot_eq
            have heBot := pairRightM_spec bm c.spine
            dsimp only
            simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
              List.length_append, List.mem_append, List.map_cons, List.sum_cons]
            set S := (rest.map fun c => c.tree.sz).sum
            have hd1 : (2 + 20 * rowInverseAckermann 3 b) * (c.tree.sz + S) =
                2 * c.tree.sz + 20 * rowInverseAckermann 3 b * c.tree.sz +
                (2 + 20 * rowInverseAckermann 3 b) * S := by ring
            have hd2 : (3 + 16 * Nat.clog 2 (m + 1)) * (c.tree.sz + S) =
                3 * c.tree.sz + 16 * Nat.clog 2 (m + 1) * c.tree.sz +
                (3 + 16 * Nat.clog 2 (m + 1)) * S := by ring
            refine ⟨by omega, by omega, fun e he => ?_, fun c' hc' => ?_⟩
            · rcases he with ((he1 | he2) | he3) | he4
              · obtain ⟨heq, hx⟩ := (heTop.2.2 e).mp he1
                rw [heq]; exact hc_top e.2 ((hvs.2.2 e.2).mp hx)
              · obtain ⟨hx, heq⟩ := (heBot.2.2 e).mp he2
                rw [heq]; exact hsp_anc e.1 hx
              · exact hc_anc e.1 e.2 (hrec.2.2.1 e he3)
              · exact hihC.2.2.1 e he4
            · rcases List.mem_cons.mp hc' with rfl | hc''
              · refine ⟨fun x hx => Or.inl (Or.inl (Or.inl
                    ((heTop.2.2 (c'.topMarked, x)).mpr ⟨rfl, (hvs.2.2 x).mpr hx⟩))),
                  fun bm' hbm' x hx => by
                    rw [hbot_eq] at hbm'; injection hbm' with hbm_eq; subst hbm_eq
                    exact Or.inl (Or.inl (Or.inr ((heBot.2.2 (x, bm)).mpr ⟨hx, rfl⟩))),
                  fun a b' hab => (hrec.2.2.2 a b' hab).mono_edges
                    (fun _ h => by simp only [List.mem_append]; left; right; exact h)⟩
              · obtain ⟨htop', hbot', hrec'⟩ := hihC.2.2.2 c' hc''
                exact ⟨fun x hx => Or.inr (htop' x hx),
                  fun bm' hbm' x hx => Or.inr (hbot' bm' hbm' x hx),
                  fun a b' hab => (hrec' a b' hab).mono_edges
                    (fun _ h => by simp only [List.mem_append]; right; exact h)⟩
      have hC := hcomps_spec comps hC_val
      have hsum_le : (comps.map fun c => c.tree.sz).sum ≤ m := by omega
      have hrow_unfold : rowInverseAckermann 3 m = 1 + rowInverseAckermann 3 b :=
        rowInverseAckermann_three_unfold hsmall
      have hlen_tot : (tcSpanner1M M).ret.length + (tcSpanner3CompsM fuel comps).ret.length ≤
          20 * m * rowInverseAckermann 3 m := by
        have h1 : (2 + 20 * rowInverseAckermann 3 b) * (comps.map fun c => c.tree.sz).sum ≤
            (2 + 20 * rowInverseAckermann 3 b) * m := Nat.mul_le_mul_left _ hsum_le
        have h2 : 2 * m + (2 + 20 * rowInverseAckermann 3 b) * m =
            4 * m + 20 * m * rowInverseAckermann 3 b := by ring
        have h3 : 20 * m * rowInverseAckermann 3 m =
            20 * m + 20 * m * rowInverseAckermann 3 b := by rw [hrow_unfold]; ring
        omega
      have htm_tot : (markTreeRootM b t).time + ((tcSpanner1M M).time +
          (tcSpanner3CompsM fuel comps).time) ≤ 16 * m * (Nat.clog 2 (m + 1) + 1) := by
        have h1 : (3 + 16 * Nat.clog 2 (m + 1)) * (comps.map fun c => c.tree.sz).sum ≤
            (3 + 16 * Nat.clog 2 (m + 1)) * m := Nat.mul_le_mul_left _ hsum_le
        have h2 : 4 * m + 4 * m + (3 + 16 * Nat.clog 2 (m + 1)) * m =
            11 * m + 16 * m * Nat.clog 2 (m + 1) := by ring
        have h3 : 16 * m * (Nat.clog 2 (m + 1) + 1) =
            16 * m + 16 * m * Nat.clog 2 (m + 1) := by ring
        omega
      refine ⟨hlen_tot, htm_tot, fun e he => ?_, fun u v huv => ?_⟩
      · rcases he with h1 | h2
        · exact hM_anc e.1 e.2 (heM.2.2.1 e h1)
        · exact hC.2.2.1 e h2
      · exact reachIn_of_decompAnc (kM := 1)
          (fun a b hab => ReachIn.single (heM.2.2.2 a b hab)) hC.2.2.2 (hdecomp u v huv)

mutual
/-- Fuel-bounded `(k + 2)`-TC-spanner built from a `k`-TC-spanner `prevFn` (`k ≥ 2`). -/
def tcSpannerStepAuxM {α : Type*} (k : ℕ) (prevFn : SizedTree α → TimeM ℕ (List (α × α))) :
    ℕ → SizedTree α → TimeM ℕ (List (α × α))
  | 0, _ => pure []
  | fuel + 1, t => do
    if t.sz < 1024 then tcSpanner2M t
    else
      let b := 40 * rowInverseAckermann k t.sz
      let (M, comps) ← markTreeRootM b t
      let eM ← prevFn M
      let eC ← tcSpannerStepCompsM k prevFn fuel comps
      pure (eM ++ eC)

/-- Processes unmarked components for `tcSpannerStepAuxM`. -/
def tcSpannerStepCompsM {α : Type*} (k : ℕ) (prevFn : SizedTree α → TimeM ℕ (List (α × α)))
    (fuel : ℕ) : List (UnmarkedComp α) → TimeM ℕ (List (α × α))
  | [] => pure []
  | c :: rest => do
    let vs ← toListM c.tree
    let eTop ← pairLeftM c.topMarked vs
    let eBot ← match c.botMarked with
      | none => pure []
      | some bm => pairRightM bm c.spine
    let eRec ← tcSpannerStepAuxM k prevFn fuel c.tree
    let eRest ← tcSpannerStepCompsM k prevFn fuel rest
    pure (eTop ++ eBot ++ eRec ++ eRest)
end

theorem two_mul_40_clog_le {m : ℕ} (hm : 1024 ≤ m) :
    2 * (40 * (Nat.clog 2 (m + 1) + 1)) ≤ m := by
  set t := Nat.clog 2 (m + 1)
  have ht_ge : 11 ≤ t := by
    have : 10 < t := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
    omega
  have hpow : 2 ^ (t - 1) < m + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  have haux : ∀ s : ℕ, 10 ≤ s → 80 * (s + 2) ≤ 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  have hlt := haux (t - 1) (by omega)
  have heq : t - 1 + 2 = t + 1 := by omega
  rw [heq] at hlt
  omega

private theorem tcSpannerStepAuxM_spec {α : Type*} (k : ℕ) (hk : 2 ≤ k)
    (prevFn : SizedTree α → TimeM ℕ (List (α × α)))
    (hprev : ∀ t : SizedTree α, t.Valid →
      (prevFn t).ret.length ≤ 20 * t.sz * rowInverseAckermann k t.sz ∧
      (prevFn t).time ≤ 16 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ∧
      (∀ e ∈ (prevFn t).ret, TreeStrictAnc e.1 e.2 t) ∧
      (∀ u v, TreeStrictAnc u v t → ReachIn (prevFn t).ret k u v))
    (fuel : ℕ) :
    ∀ (t : SizedTree α), t.Valid → t.sz ≤ fuel →
      (tcSpannerStepAuxM k prevFn fuel t).ret.length ≤
        20 * t.sz * rowInverseAckermann (k + 2) t.sz ∧
      (tcSpannerStepAuxM k prevFn fuel t).time ≤ 16 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ∧
      (∀ e ∈ (tcSpannerStepAuxM k prevFn fuel t).ret, TreeStrictAnc e.1 e.2 t) ∧
      (∀ u v, TreeStrictAnc u v t →
        ReachIn (tcSpannerStepAuxM k prevFn fuel t).ret (k + 2) u v) := by
  induction fuel with
  | zero => intro t hv hle; have := hv.sz_pos; omega
  | succ fuel ih =>
    intro t hv hle
    unfold tcSpannerStepAuxM
    split_ifs with hsmall
    · have h2 := tcSpanner2M_spec t hv
      have hlog := clog2_le_ten_of_lt_1024 hsmall
      have hrow : rowInverseAckermann (k + 2) t.sz = 1 :=
        rowInverseAckermann_eq_one_of_lt (by omega) hsmall
      have hlen : t.sz * Nat.clog 2 (t.sz + 1) ≤ 20 * t.sz * rowInverseAckermann (k + 2) t.sz := by
        rw [hrow, Nat.mul_one]
        calc t.sz * Nat.clog 2 (t.sz + 1) ≤ t.sz * 10 := Nat.mul_le_mul_left _ hlog
          _ ≤ 20 * t.sz := by omega
      have htm : 6 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ≤
          16 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨h2.1.trans hlen, h2.2.1.trans htm, h2.2.2.1,
        fun u v huv => (h2.2.2.2 u v huv).mono_hops (by omega)⟩
    · push Not at hsmall
      set m := t.sz
      set fk := rowInverseAckermann k m
      set b := 40 * fk
      have hfk_pos : 1 ≤ fk := rowInverseAckermann_pos k m
      have hfk_log : fk ≤ Nat.clog 2 (m + 1) + 1 := rowInverseAckermann_le_clog hk m
      have hb40 : 40 ≤ b := by omega
      have hb_lt_m : b < m :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 40 hfk_log) (mul_clog2_add_one_lt_self hsmall)
      have h2b_le : 2 * b ≤ m :=
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 40 hfk_log)).trans (two_mul_40_clog_le hsmall)
      have hmark := markTreeRootM_spec b (by omega) t hv
      dsimp only at hmark
      obtain ⟨hmk_tm, hM_v, hM_pot, hsz_sum, hM_anc, hC_val, hdecomp⟩ := hmark
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        List.length_append, List.mem_append]
      set M := (markTreeRootM b t).ret.1
      set comps := (markTreeRootM b t).ret.2
      have hM_le_m : M.sz ≤ m := by omega
      have h2M_le_m : 2 * M.sz ≤ m := by
        have h1 : 40 * (M.sz - 1) ≤ 2 * m := (Nat.mul_le_mul_right _ hb40).trans hM_pot
        omega
      have heM := hprev M hM_v
      have hM_edges : (prevFn M).ret.length ≤ 2 * m := by
        have hmono : rowInverseAckermann k M.sz ≤ fk := rowInverseAckermann_mono k hM_le_m
        have h1 : 20 * M.sz * rowInverseAckermann k M.sz ≤ 20 * M.sz * fk :=
          Nat.mul_le_mul_left _ hmono
        have h2 : 2 * (20 * M.sz * fk) = b * (M.sz - 1) + b := by
          have hpos := hM_v.sz_pos
          have : M.sz = (M.sz - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hclog_M : Nat.clog 2 (M.sz + 1) + 1 ≤ Nat.clog 2 (m + 1) :=
        clog2_half_add_one_le (by omega) h2M_le_m
      have hM_time : (prevFn M).time ≤ 16 * M.sz * Nat.clog 2 (m + 1) :=
        heM.2.1.trans (Nat.mul_le_mul_left _ hclog_M)
      -- Process `comps` inductively
      have hcomps_spec : ∀ (cs : List (UnmarkedComp α)), (∀ c ∈ cs, CompValid b t M c) →
          (tcSpannerStepCompsM k prevFn fuel cs).ret.length ≤
            (2 + 20 * rowInverseAckermann (k + 2) b) * (cs.map fun c => c.tree.sz).sum ∧
          (tcSpannerStepCompsM k prevFn fuel cs).time ≤
            (3 + 16 * Nat.clog 2 (m + 1)) * (cs.map fun c => c.tree.sz).sum ∧
          (∀ e ∈ (tcSpannerStepCompsM k prevFn fuel cs).ret, TreeStrictAnc e.1 e.2 t) ∧
          (∀ c ∈ cs,
            (∀ x, Mem x c.tree → (c.topMarked, x) ∈ (tcSpannerStepCompsM k prevFn fuel cs).ret) ∧
            (∀ bm, c.botMarked = some bm →
              ∀ x ∈ c.spine, (x, bm) ∈ (tcSpannerStepCompsM k prevFn fuel cs).ret) ∧
            (∀ a b', TreeStrictAnc a b' c.tree →
              ReachIn (tcSpannerStepCompsM k prevFn fuel cs).ret (k + 2) a b')) := by
        intro cs hcs
        induction cs with
        | nil => simp [tcSpannerStepCompsM]
        | cons c rest ihC =>
          obtain ⟨hcv, hclt, _, hc_top, hc_anc, hc_bot⟩ := hcs c (List.mem_cons_self ..)
          have hihC := ihC (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
          have hvs := toListM_spec c.tree hcv
          have heTop := pairLeftM_spec c.topMarked (toListM c.tree).ret
          have hrec := ih c.tree hcv (by omega)
          have hrow_le : rowInverseAckermann (k + 2) c.tree.sz ≤ rowInverseAckermann (k + 2) b :=
            rowInverseAckermann_mono (k + 2) (by omega)
          have hrec_len : (tcSpannerStepAuxM k prevFn fuel c.tree).ret.length ≤
              20 * rowInverseAckermann (k + 2) b * c.tree.sz := by
            calc _ ≤ 20 * c.tree.sz * rowInverseAckermann (k + 2) c.tree.sz := hrec.1
              _ ≤ 20 * c.tree.sz * rowInverseAckermann (k + 2) b := Nat.mul_le_mul_left _ hrow_le
              _ = 20 * rowInverseAckermann (k + 2) b * c.tree.sz := by ring
          have hclog_c : Nat.clog 2 (c.tree.sz + 1) + 1 ≤ Nat.clog 2 (m + 1) :=
            clog2_half_add_one_le (by omega) (by omega)
          have hrec_tm : (tcSpannerStepAuxM k prevFn fuel c.tree).time ≤
              16 * Nat.clog 2 (m + 1) * c.tree.sz := by
            calc _ ≤ 16 * c.tree.sz * (Nat.clog 2 (c.tree.sz + 1) + 1) := hrec.2.1
              _ ≤ 16 * c.tree.sz * Nat.clog 2 (m + 1) := Nat.mul_le_mul_left _ hclog_c
              _ = 16 * Nat.clog 2 (m + 1) * c.tree.sz := by ring
          simp only [tcSpannerStepCompsM, TimeM.ret_bind, TimeM.time_bind]
          cases hbot_eq : c.botMarked with
          | none =>
            dsimp only
            simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
              List.length_append, List.length_nil, List.mem_append, List.map_cons, List.sum_cons]
            set S := (rest.map fun c => c.tree.sz).sum
            have hd1 : (2 + 20 * rowInverseAckermann (k + 2) b) * (c.tree.sz + S) =
                2 * c.tree.sz + 20 * rowInverseAckermann (k + 2) b * c.tree.sz +
                (2 + 20 * rowInverseAckermann (k + 2) b) * S := by ring
            have hd2 : (3 + 16 * Nat.clog 2 (m + 1)) * (c.tree.sz + S) =
                3 * c.tree.sz + 16 * Nat.clog 2 (m + 1) * c.tree.sz +
                (3 + 16 * Nat.clog 2 (m + 1)) * S := by ring
            refine ⟨by omega, by omega, fun e he => ?_, fun c' hc' => ?_⟩
            · rcases he with ((he1 | he2) | he3) | he4
              · obtain ⟨heq, hx⟩ := (heTop.2.2 e).mp he1
                rw [heq]; exact hc_top e.2 ((hvs.2.2 e.2).mp hx)
              · cases he2
              · exact hc_anc e.1 e.2 (hrec.2.2.1 e he3)
              · exact hihC.2.2.1 e he4
            · rcases List.mem_cons.mp hc' with rfl | hc''
              · refine ⟨fun x hx => Or.inl (Or.inl (Or.inl
                    ((heTop.2.2 (c'.topMarked, x)).mpr ⟨rfl, (hvs.2.2 x).mpr hx⟩))),
                  (fun bm hbm => by rw [hbot_eq] at hbm; cases hbm),
                  fun a b' hab => (hrec.2.2.2 a b' hab).mono_edges
                    (fun _ h => by simp only [List.mem_append]; left; right; exact h)⟩
              · obtain ⟨htop', hbot', hrec'⟩ := hihC.2.2.2 c' hc''
                exact ⟨fun x hx => Or.inr (htop' x hx),
                  fun bm hbm x hx => Or.inr (hbot' bm hbm x hx),
                  fun a b' hab => (hrec' a b' hab).mono_edges
                    (fun _ h => by simp only [List.mem_append]; right; exact h)⟩
          | some bm =>
            obtain ⟨_, hsplen, hsp_anc⟩ := hc_bot bm hbot_eq
            have heBot := pairRightM_spec bm c.spine
            dsimp only
            simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
              List.length_append, List.mem_append, List.map_cons, List.sum_cons]
            set S := (rest.map fun c => c.tree.sz).sum
            have hd1 : (2 + 20 * rowInverseAckermann (k + 2) b) * (c.tree.sz + S) =
                2 * c.tree.sz + 20 * rowInverseAckermann (k + 2) b * c.tree.sz +
                (2 + 20 * rowInverseAckermann (k + 2) b) * S := by ring
            have hd2 : (3 + 16 * Nat.clog 2 (m + 1)) * (c.tree.sz + S) =
                3 * c.tree.sz + 16 * Nat.clog 2 (m + 1) * c.tree.sz +
                (3 + 16 * Nat.clog 2 (m + 1)) * S := by ring
            refine ⟨by omega, by omega, fun e he => ?_, fun c' hc' => ?_⟩
            · rcases he with ((he1 | he2) | he3) | he4
              · obtain ⟨heq, hx⟩ := (heTop.2.2 e).mp he1
                rw [heq]; exact hc_top e.2 ((hvs.2.2 e.2).mp hx)
              · obtain ⟨hx, heq⟩ := (heBot.2.2 e).mp he2
                rw [heq]; exact hsp_anc e.1 hx
              · exact hc_anc e.1 e.2 (hrec.2.2.1 e he3)
              · exact hihC.2.2.1 e he4
            · rcases List.mem_cons.mp hc' with rfl | hc''
              · refine ⟨fun x hx => Or.inl (Or.inl (Or.inl
                    ((heTop.2.2 (c'.topMarked, x)).mpr ⟨rfl, (hvs.2.2 x).mpr hx⟩))),
                  fun bm' hbm' x hx => by
                    rw [hbot_eq] at hbm'; injection hbm' with hbm_eq; subst hbm_eq
                    exact Or.inl (Or.inl (Or.inr ((heBot.2.2 (x, bm)).mpr ⟨hx, rfl⟩))),
                  fun a b' hab => (hrec.2.2.2 a b' hab).mono_edges
                    (fun _ h => by simp only [List.mem_append]; left; right; exact h)⟩
              · obtain ⟨htop', hbot', hrec'⟩ := hihC.2.2.2 c' hc''
                exact ⟨fun x hx => Or.inr (htop' x hx),
                  fun bm' hbm' x hx => Or.inr (hbot' bm' hbm' x hx),
                  fun a b' hab => (hrec' a b' hab).mono_edges
                    (fun _ h => by simp only [List.mem_append]; right; exact h)⟩
      have hC := hcomps_spec comps hC_val
      set Sc := (comps.map fun c => c.tree.sz).sum
      have hsum_le : Sc ≤ m := by omega
      have hrow_unfold : rowInverseAckermann (k + 2) m = 1 + rowInverseAckermann (k + 2) b :=
        rowInverseAckermann_step_unfold hk hsmall
      have hlen_tot : (prevFn M).ret.length + (tcSpannerStepCompsM k prevFn fuel comps).ret.length ≤
          20 * m * rowInverseAckermann (k + 2) m := by
        have h1 : (2 + 20 * rowInverseAckermann (k + 2) b) * Sc ≤
            (2 + 20 * rowInverseAckermann (k + 2) b) * m := Nat.mul_le_mul_left _ hsum_le
        have h2 : 2 * m + (2 + 20 * rowInverseAckermann (k + 2) b) * m =
            4 * m + 20 * m * rowInverseAckermann (k + 2) b := by ring
        have h3 : 20 * m * rowInverseAckermann (k + 2) m =
            20 * m + 20 * m * rowInverseAckermann (k + 2) b := by rw [hrow_unfold]; ring
        omega
      have htm_tot : (markTreeRootM b t).time + ((prevFn M).time +
          (tcSpannerStepCompsM k prevFn fuel comps).time) ≤ 16 * m * (Nat.clog 2 (m + 1) + 1) := by
        have h1 : 16 * M.sz * Nat.clog 2 (m + 1) + (3 + 16 * Nat.clog 2 (m + 1)) * Sc =
            3 * Sc + 16 * (M.sz + Sc) * Nat.clog 2 (m + 1) := by ring
        have h2 : 16 * (M.sz + Sc) * Nat.clog 2 (m + 1) = 16 * m * Nat.clog 2 (m + 1) := by
          rw [hsz_sum]
        have h3 : 16 * m * (Nat.clog 2 (m + 1) + 1) =
            16 * m + 16 * m * Nat.clog 2 (m + 1) := by ring
        omega
      refine ⟨hlen_tot, htm_tot, fun e he => ?_, fun u v huv => ?_⟩
      · rcases he with h1 | h2
        · exact hM_anc e.1 e.2 (heM.2.2.1 e h1)
        · exact hC.2.2.1 e h2
      · exact reachIn_of_decompAnc heM.2.2.2 hC.2.2.2 (hdecomp u v huv)

/-- **General $k$-TC-spanner** for every integer `k ≥ 1` on a rooted `SizedTree α`:
- `k ≤ 1`: `tcSpanner1M` (`1` hop, `≤ m^2` edges),
- `k = 2`: `tcSpanner2M` (`≤ 2` hops, `≤ m · clog 2 (m+1)` edges, `O(m log m)` ticks),
- `k ≥ 3`: hierarchical greedy marking (`≤ k` hops, `≤ 20 m · λ_k(m)` edges, `O(m log m)` ticks). -/
def tcSpannerM {α : Type*} : ℕ → SizedTree α → TimeM ℕ (List (α × α))
  | 0, t => tcSpanner1M t
  | 1, t => tcSpanner1M t
  | 2, t => tcSpanner2M t
  | 3, t => tcSpanner3AuxM t.sz t
  | k + 4, t => tcSpannerStepAuxM (k + 2) (tcSpannerM (k + 2)) t.sz t

/-- Full specification of `tcSpannerM k t` for all `k ≥ 2` and valid `t : SizedTree α`:
`≤ 20 * t.sz * rowInverseAckermann k t.sz` edges, `≤ 16 * t.sz * (Nat.clog 2 (t.sz + 1) + 1)`
ticks, every edge a genuine strict ancestor pair, and every strict ancestor pair reachable in
at most `k` hops. -/
theorem tcSpannerM_spec {α : Type*} (k : ℕ) (hk : 2 ≤ k) (t : SizedTree α) (hv : t.Valid) :
    (tcSpannerM k t).ret.length ≤ 20 * t.sz * rowInverseAckermann k t.sz ∧
    (tcSpannerM k t).time ≤ 16 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ∧
    (∀ e ∈ (tcSpannerM k t).ret, TreeStrictAnc e.1 e.2 t) ∧
    (∀ u v, TreeStrictAnc u v t → ReachIn (tcSpannerM k t).ret k u v) := by
  induction k using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    rcases k with _ | _ | _ | _ | k'
    · omega
    · omega
    · have h2 := tcSpanner2M_spec t hv
      rw [tcSpannerM, rowInverseAckermann_two]
      have hlen : t.sz * Nat.clog 2 (t.sz + 1) ≤ 20 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) := by
        calc t.sz * Nat.clog 2 (t.sz + 1) ≤ t.sz * (Nat.clog 2 (t.sz + 1) + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ ≤ 20 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) :=
              Nat.mul_le_mul_right _ (by omega)
      have htm : 6 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ≤
          16 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨h2.1.trans hlen, h2.2.1.trans htm, h2.2.2.1, h2.2.2.2⟩
    · exact tcSpanner3AuxM_spec t.sz t hv le_rfl
    · exact tcSpannerStepAuxM_spec (k' + 2) (by omega) (tcSpannerM (k' + 2))
        (fun t' ht' => ih (k' + 2) (by omega) (by omega) t' ht') t.sz t hv le_rfl

end SizedTree

end Papers.arxiv_2402_14604

