module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06321.LinearBlocks
public import Papers.arxiv_2406_06321.TreeDecomp
public import Papers.arxiv_2406_06321.TreeHLD
public import Papers.arxiv_2406_06321.TreeBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base, Centroid, 2-Boundary, and Heavy-Light Tree Product Schemes (`main.tex`, Section 3.1)

This module provides reusable tree straight-line preprocessing builders together with four
complete Tree Product schemes from Section 3.1 of Alon and Schieber (`arXiv:2406.06321`):

## Main definitions & results

* `Papers.arxiv_2406_06321.FamilyProg` and `buildFamilyProg`: finite-index concatenation of
  `PrepProgram`s with exact summed size.
* `Papers.arxiv_2406_06321.SingleSourceProg`, `treeSingleSourceProg`, and
  `treeSingleSourceProgRev`: `≤ 2|V|`-step straight-line programs computing all forward
  (`treeProd src v`) and backward (`treeProd v src`) path products from any vertex `src`.
* `Papers.arxiv_2406_06321.treeSchemeOne`, `ancTreeSchemeOne`, `ancScheme_of_treeScheme`:
  1-step all-pairs Tree Product scheme of size `≤ 2|V|²`.
* `Papers.arxiv_2406_06321.treeSchemeTwo`: 2-step general Tree Product scheme of size
  `≤ 4|V| ⌈log₂ |V|⌉ + 2|V| = O(n log n)` via centroid decomposition (`main.tex`, lines 975–978).
* `Papers.arxiv_2406_06321.treeSchemeThree`: 3-step general Tree Product scheme of size
  `≤ 120|V|(⌈log₂ ⌈log₂ |V|⌉⌉ + 1) = O(n log log n)` via 2-boundary-vertex decomposition
  (`main.tex`, lines 978–980).
* `Papers.arxiv_2406_06321.ancTreeSchemeHLD` and `treeSchemeHLD`: linear-size (`≤ 5|V|` /
  `≤ 10|V|`) preliminary Heavy-Light Decomposition scheme with `O(log n)` query steps
  (`main.tex`, lines 991–1048).
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Finite-Index Concatenation of Preprocessing Programs -/

private theorem map_ne_nil {α β : Type*} (f : α → β) {l : List α} (hl : l ≠ []) :
    l.map f ≠ [] := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons _ _ => simp

/-- Concatenation of an arbitrary `Fintype`-indexed family of `PrepProgram`s over `V`. -/
structure FamilyProg {V I : Type*} [Fintype I] (P : I → PrepProgram V) where
  /-- The combined preprocessing program. -/
  prog : PrepProgram V
  /-- Exact size equals the sum of component sizes. -/
  size_eq : prog.size = ∑ i : I, (P i).size
  /-- Register inclusion from component `i` into `prog`. -/
  idx : ∀ i : I, Fin (P i).size → Fin prog.size
  /-- Evaluation preservation on `FreeSemigroup V`. -/
  eval_idx : ∀ (i : I) (t : Fin (P i).size),
    prog.eval FreeSemigroup.of (idx i t) = (P i).eval FreeSemigroup.of t

private theorem eval_fin_cast_prog {V S : Type*} [Semigroup S] {P Q : PrepProgram V}
    (h : P = Q) (s : V → S) (t : Fin P.size) :
    Q.eval s (Fin.cast (congrArg PrepProgram.size h) t) = P.eval s t := by
  subst h; rfl

/-- Build a `FamilyProg` for any `Fintype`-indexed family of `PrepProgram`s. -/
noncomputable def buildFamilyProg {V I : Type*} [Fintype I] (P : I → PrepProgram V) :
    FamilyProg P := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let M := buildMultiProg (Fintype.card I) (fun j ↦ P (e.symm j))
  refine
    { prog := M.prog
      size_eq := by
        rw [M.size_eq]
        exact Equiv.sum_comp e.symm (fun i ↦ (P i).size)
      idx := fun i t ↦
        have hP : P i = P (e.symm (e i)) := congrArg P (e.symm_apply_apply i).symm
        M.idx (e i) (Fin.cast (congrArg PrepProgram.size hP) t)
      eval_idx := fun i t ↦ by
        rw [M.eval_idx]
        exact eval_fin_cast_prog (congrArg P (e.symm_apply_apply i).symm) FreeSemigroup.of t }

/-! ### Single-Source Forward and Backward Tree Path-Product Programs -/

/-- A `≤ 2|V|`-step straight-line program computing `treeProd hT FreeSemigroup.of src v` for every
vertex `v : V`. -/
structure SingleSourceProg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (src : V) where
  /-- Preprocessing program over `V`. -/
  prog : PrepProgram V
  /-- Size bound `≤ 2 * |V|`. -/
  size_le : prog.size ≤ 2 * Fintype.card V
  /-- Register storing `treeProd hT FreeSemigroup.of src v`. -/
  reg : V → Fin prog.size
  /-- Correctness on `FreeSemigroup V`. -/
  eval_reg : ∀ v : V, prog.eval FreeSemigroup.of (reg v) = treeProd hT FreeSemigroup.of src v

/-- A `≤ 2|V|`-step straight-line program computing `treeProd hT FreeSemigroup.of v src` for every
vertex `v : V`. -/
structure SingleSourceRevProg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (src : V) where
  /-- Preprocessing program over `V`. -/
  prog : PrepProgram V
  /-- Size bound `≤ 2 * |V|`. -/
  size_le : prog.size ≤ 2 * Fintype.card V
  /-- Register storing `treeProd hT FreeSemigroup.of v src`. -/
  reg : V → Fin prog.size
  /-- Correctness on `FreeSemigroup V`. -/
  eval_reg : ∀ v : V, prog.eval FreeSemigroup.of (reg v) = treeProd hT FreeSemigroup.of v src

private structure LayerState {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (src : V)
    (P : PrepProgram V) (L : List V) where
  prog : PrepProgram V
  size_eq : prog.size = P.size + 2 * L.length
  embed : Fin P.size → Fin prog.size
  eval_embed : ∀ t : Fin P.size,
    prog.eval FreeSemigroup.of (embed t) = P.eval FreeSemigroup.of t
  layerReg : ∀ v ∈ L, Fin prog.size
  eval_layerReg : ∀ (v : V) (hv : v ∈ L),
    prog.eval FreeSemigroup.of (layerReg v hv) = treeProd hT FreeSemigroup.of src v

private noncomputable def appendDepthLayer {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (src : V) (P : PrepProgram V) :
    ∀ (L : List V),
      (∀ v ∈ L, v ≠ src ∧ ∃ t : Fin P.size,
        P.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of src (hT.treeParent src v)) →
      LayerState hT src P L
  | [], _ =>
    { prog := P
      size_eq := by simp
      embed := id
      eval_embed := fun _ ↦ rfl
      layerReg := fun _ hv ↦ (List.not_mem_nil hv).elim
      eval_layerReg := fun _ hv ↦ (List.not_mem_nil hv).elim }
  | v :: rest, hL => by
    classical
    have hv_spec := hL v (List.mem_cons_self)
    let tp : Fin P.size := hv_spec.2.choose
    have htp :
        P.eval FreeSemigroup.of tp = treeProd hT FreeSemigroup.of src (hT.treeParent src v) :=
      hv_spec.2.choose_spec
    let st := appendDepthLayer hT src P rest (fun w hw ↦ hL w (List.mem_cons_of_mem v hw))
    let P1 := st.prog.snocInput v
    let idxPar : Fin P1.size := ⟨(st.embed tp).1, Nat.lt_succ_of_lt (st.embed tp).2⟩
    let idxV : Fin P1.size := ⟨st.prog.size, Nat.lt_succ_self st.prog.size⟩
    let P2 := P1.snocMul idxPar idxV
    refine
      { prog := P2
        size_eq := by
          change st.prog.size + 1 + 1 = P.size + 2 * (rest.length + 1)
          rw [st.size_eq]; omega
        embed := fun t ↦
          ⟨(st.embed t).1, lt_trans (st.embed t).2
            (by change st.prog.size < st.prog.size + 1 + 1; omega)⟩
        eval_embed := fun t ↦ by
          have h1 := P1.eval_snocMul_castSucc idxPar idxV FreeSemigroup.of
            ⟨(st.embed t).1, Nat.lt_succ_of_lt (st.embed t).2⟩
          have h2 := st.prog.eval_snocInput_castSucc v FreeSemigroup.of (st.embed t)
          exact h1.trans (h2.trans (st.eval_embed t))
        layerReg := fun w hw ↦
          if h : w = v then ⟨P1.size, Nat.lt_succ_self P1.size⟩
          else
            have hw' : w ∈ rest := (List.mem_cons.mp hw).resolve_left h
            ⟨(st.layerReg w hw').1, lt_trans (st.layerReg w hw').2
              (by change st.prog.size < st.prog.size + 1 + 1; omega)⟩
        eval_layerReg := fun w hw ↦ by
          by_cases h : w = v
          · subst h
            simp only [↓reduceDIte]
            have h1 := P1.eval_snocMul_last idxPar idxV FreeSemigroup.of
            have h2 := st.prog.eval_snocInput_castSucc w FreeSemigroup.of (st.embed tp)
            have h3 := st.prog.eval_snocInput_last w FreeSemigroup.of
            rw [h1, h2, h3, st.eval_embed tp, htp]
            have hch : hT.IsChild src (hT.treeParent src w) w := hT.isChild_treeParent hv_spec.1
            have hsp := treeProd_anc_split_child hT FreeSemigroup.of
              (hT.isAncestor_root src (hT.treeParent src w)) hch (hT.isAncestor_refl src w)
            rw [hsp, treeProd_self]
          · simp only [h, ↓reduceDIte]
            have hw' : w ∈ rest := (List.mem_cons.mp hw).resolve_left h
            have h1 := P1.eval_snocMul_castSucc idxPar idxV FreeSemigroup.of
              ⟨(st.layerReg w hw').1, Nat.lt_succ_of_lt (st.layerReg w hw').2⟩
            have h2 := st.prog.eval_snocInput_castSucc v FreeSemigroup.of (st.layerReg w hw')
            exact h1.trans (h2.trans (st.eval_layerReg w hw')) }

private theorem vertexLength_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (src v : V) : T.vertexLength src v ≤ Fintype.card V := by
  have hnodup : (hT.uniquePath src v).support.Nodup := (hT.uniquePath_isPath src v).support_nodup
  have hle : (hT.uniquePath src v).support.length ≤ Fintype.card V := hnodup.length_le_card
  have hlen : (hT.uniquePath src v).support.length = (hT.uniquePath src v).length + 1 :=
    SimpleGraph.Walk.length_support _
  rw [T.vertexLength_def, ← hT.uniquePath_length_eq_dist]
  omega

/-- Build a `≤ 2|V|`-step straight-line program computing `treeProd hT FreeSemigroup.of src v`
for all `v : V`. -/
noncomputable def treeSingleSourceProg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (src : V) : SingleSourceProg hT src := by
  classical
  have hbuild : ∀ d : ℕ,
      { P : PrepProgram V //
        P.size ≤ 2 * (Finset.univ.filter fun v : V ↦ T.vertexLength src v ≤ d).card ∧
        ∀ v : V, T.vertexLength src v ≤ d →
          ∃ t : Fin P.size, P.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of src v } := by
    intro d
    induction d with
    | zero =>
      let P0 := (PrepProgram.empty V).snocInput src
      refine ⟨P0, ?_, ?_⟩
      · have h1 : 1 ≤ (Finset.univ.filter fun v : V ↦ T.vertexLength src v ≤ 0).card :=
          Finset.one_le_card.mpr ⟨src, Finset.mem_filter.mpr
            ⟨Finset.mem_univ src, by simp⟩⟩
        change 0 + 1 ≤ _
        omega
      · intro v hv
        have hvs : v = src := hT.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)
        subst hvs
        refine ⟨⟨(PrepProgram.empty V).size, Nat.lt_succ_self _⟩, ?_⟩
        dsimp only [P0]
        rw [(PrepProgram.empty V).eval_snocInput_last v FreeSemigroup.of, treeProd_self]
    | succ d ih =>
      let S_prev := Finset.univ.filter fun v : V ↦ T.vertexLength src v ≤ d
      let S_cur := Finset.univ.filter fun v : V ↦ T.vertexLength src v = d + 1
      let L := S_cur.toList
      have hL_spec : ∀ v ∈ L, v ≠ src ∧ ∃ t : Fin ih.1.size,
          ih.1.eval FreeSemigroup.of t =
            treeProd hT FreeSemigroup.of src (hT.treeParent src v) := by
        intro v hv
        have hvd : T.vertexLength src v = d + 1 :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
        have hne : v ≠ src := by
          intro h; rw [h, T.vertexLength_self] at hvd; omega
        have hpar_len : T.vertexLength src (hT.treeParent src v) ≤ d := by
          have := hT.vertexLength_treeParent_add_one hne; omega
        exact ⟨hne, ih.2.2 (hT.treeParent src v) hpar_len⟩
      let st := appendDepthLayer hT src ih.1 L hL_spec
      refine ⟨st.prog, ?_, ?_⟩
      · have hdisj : Disjoint S_prev S_cur := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1 := (Finset.mem_filter.mp hv1).2
          have h2 := (Finset.mem_filter.mp hv2).2
          omega
        have hunion : (Finset.univ.filter fun v : V ↦ T.vertexLength src v ≤ d + 1) =
            S_prev ∪ S_cur := by
          ext v; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
            S_prev, S_cur]; omega
        rw [st.size_eq, hunion, Finset.card_union_of_disjoint hdisj, Finset.length_toList]
        have hsz : ih.1.size ≤ 2 * S_prev.card := ih.2.1
        omega
      · intro v hv
        by_cases hle : T.vertexLength src v ≤ d
        · obtain ⟨t, ht⟩ := ih.2.2 v hle
          exact ⟨st.embed t, (st.eval_embed t).trans ht⟩
        · have hvL : v ∈ L := Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, by omega⟩)
          exact ⟨st.layerReg v hvL, st.eval_layerReg v hvL⟩
  let B := hbuild (Fintype.card V)
  refine
    { prog := B.1
      size_le := le_trans B.2.1 (Nat.mul_le_mul_left 2 (Finset.card_le_univ _))
      reg := fun v ↦ (B.2.2 v (vertexLength_le_card hT src v)).choose
      eval_reg := fun v ↦ (B.2.2 v (vertexLength_le_card hT src v)).choose_spec }

/-- Build a `≤ 2|V|`-step straight-line program computing backward products
`treeProd hT FreeSemigroup.of v src` for all `v : V` via `PrepProgram.rev`. -/
noncomputable def treeSingleSourceProgRev {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (src : V) : SingleSourceRevProg hT src := by
  let F := treeSingleSourceProg hT src
  refine
    { prog := F.prog.rev
      size_le := by change F.prog.size ≤ 2 * Fintype.card V; exact F.size_le
      reg := fun v ↦ ⟨(F.reg v).1, (F.reg v).2⟩
      eval_reg := fun v ↦ by
        apply MulOpposite.op_injective
        rw [F.prog.eval_rev_op FreeSemigroup.of (F.reg v)]
        let g : FreeSemigroup V →ₙ* (FreeSemigroup V)ᵐᵒᵖ :=
          FreeSemigroup.lift (MulOpposite.op ∘ FreeSemigroup.of)
        have hg : MulOpposite.op ∘ FreeSemigroup.of = g ∘ FreeSemigroup.of := by
          funext x; simp [g]
        rw [hg, F.prog.eval_map g FreeSemigroup.of (F.reg v), F.eval_reg v,
          ← treeProd_map g hT FreeSemigroup.of src v, ← hg]
        exact treeProd_mulOpposite hT FreeSemigroup.of src v }

/-! ### 1-Step All-Pairs Tree Product Scheme & Ancestor Restriction -/

/-- Restrict any general `TreeQueryScheme` to an `AncTreeQueryScheme` with identical program
and step count. -/
def ancScheme_of_treeScheme {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {k : ℕ}
    (S : TreeQueryScheme T hT k) (r : V) : AncTreeQueryScheme T hT r k where
  prog := S.prog
  plan u v _ := S.plan u v
  plan_ne_nil u v _ := S.plan_ne_nil u v
  plan_length_le u v _ := S.plan_length_le u v
  correct_free u v _ := S.correct_free u v

/-- `ancScheme_of_treeScheme` preserves the preprocessing program. -/
@[simp]
theorem ancScheme_of_treeScheme_prog {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {k : ℕ}
    (S : TreeQueryScheme T hT k) (r : V) : (ancScheme_of_treeScheme S r).prog = S.prog := by rfl

/-- 1-step all-pairs general Tree Product scheme of size `≤ 2 * |V|²`. -/
noncomputable def treeSchemeOne {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    TreeQueryScheme T hT 1 :=
  let F := buildFamilyProg (fun u : V ↦ (treeSingleSourceProg hT u).prog)
  { prog := F.prog, plan := fun u v ↦ [F.idx u ((treeSingleSourceProg hT u).reg v)]
    plan_ne_nil := fun _ _ ↦ List.cons_ne_nil _ _, plan_length_le := fun _ _ ↦ le_rfl
    correct_free := fun u v ↦ by
      simp only [List.map_cons, List.map_nil, listProd_singleton]
      rw [F.eval_idx, (treeSingleSourceProg hT u).eval_reg v] }

/-- Size bound for `treeSchemeOne`: `prog.size ≤ 2 * |V|²`. -/
theorem treeSchemeOne_size_le {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    (treeSchemeOne hT).prog.size ≤ 2 * (Fintype.card V) ^ 2 := by
  change (buildFamilyProg (fun u : V ↦ (treeSingleSourceProg hT u).prog)).prog.size ≤ _
  rw [(buildFamilyProg (fun u : V ↦ (treeSingleSourceProg hT u).prog)).size_eq]
  calc ∑ u : V, (treeSingleSourceProg hT u).prog.size
      ≤ ∑ _u : V, 2 * Fintype.card V :=
        Finset.sum_le_sum fun u _ ↦ (treeSingleSourceProg hT u).size_le
    _ = Fintype.card V * (2 * Fintype.card V) := by simp
    _ = 2 * (Fintype.card V) ^ 2 := by ring

/-- 1-step ancestor Tree Product scheme of size `≤ 2 * |V|²`. -/
noncomputable def ancTreeSchemeOne {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : AncTreeQueryScheme T hT r 1 :=
  ancScheme_of_treeScheme (treeSchemeOne hT) r

theorem ancTreeSchemeOne_size_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    (ancTreeSchemeOne hT r).prog.size ≤ 2 * (Fintype.card V) ^ 2 :=
  treeSchemeOne_size_le hT

/-! ### 2-Step `O(n log n)` General Tree Product Scheme via Centroid (`main.tex`, lines 975–978) -/

private theorem clog_two_div_two_add_one_le {N M : ℕ} (hN : 2 ≤ N) (hM : 2 * M ≤ N) :
    Nat.clog 2 M + 1 ≤ Nat.clog 2 N := by
  have hc_pos : 1 ≤ Nat.clog 2 N := by
    by_contra h0
    have hle := (Nat.clog_le_iff_le_pow (by decide)).mp (show Nat.clog 2 N ≤ 0 by omega)
    simp at hle; omega
  have hpow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide) N
  have hMpow : M ≤ 2 ^ (Nat.clog 2 N - 1) := by
    have h2 : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      have : Nat.clog 2 N = (Nat.clog 2 N - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  have hclogM : Nat.clog 2 M ≤ Nat.clog 2 N - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hMpow
  omega

private theorem mapInput_treeProd_subTree {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {A : Finset V} {rA : V} (hA : ParentClosed hT r A rA)
    (u v : {x // x ∈ A}) :
    FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)
        (treeProd (isTree_subTree hA) FreeSemigroup.of u v) =
      treeProd hT FreeSemigroup.of u.1 v.1 := by
  let g : FreeSemigroup {x // x ∈ A} →ₙ* FreeSemigroup V :=
    FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)
  have hg : (fun x : {x // x ∈ A} ↦ FreeSemigroup.of x.1) = g ∘ FreeSemigroup.of := by
    funext x; simp [g]
  rw [← treeProd_map g (isTree_subTree hA) FreeSemigroup.of u v, ← hg]
  exact treeProd_subTree_eq hA FreeSemigroup.of u v

private noncomputable def treeSchemeTwoAux :
    ∀ (N : ℕ) (V : Type _) [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree),
      Fintype.card V = N →
      { S : TreeQueryScheme T hT 2 //
        S.prog.size ≤ 4 * N * Nat.clog 2 N + 2 * N } :=
  WellFounded.fix
    (C := fun N ↦ ∀ (V : Type _) [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree),
      Fintype.card V = N →
      { S : TreeQueryScheme T hT 2 // S.prog.size ≤ 4 * N * Nat.clog 2 N + 2 * N })
    Nat.lt_wfRel.wf
    (fun N ih V _ _ T hT hcard ↦ by
      classical
      if hN1 : N ≤ 1 then
        let S1 := treeSchemeOne hT
        exact ⟨{ prog := S1.prog
                 plan := S1.plan
                 plan_ne_nil := S1.plan_ne_nil
                 plan_length_le := fun u v ↦ (S1.plan_length_le u v).trans (by omega)
                 correct_free := S1.correct_free },
               by
                have hsz := treeSchemeOne_size_le hT
                rw [hcard] at hsz
                have : N = 0 ∨ N = 1 := by omega
                rcases this with rfl | rfl <;> simp at hsz ⊢ <;> omega⟩
      else
        have hN2 : 2 ≤ N := by omega
        have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        let r : V := Classical.arbitrary V
        let hcent := exists_tree_centroid hT r
        let c : V := hcent.choose
        have hcent_ch : ∀ w : V, hT.IsChild r c w → 2 * subtreeSize hT r w ≤ Fintype.card V :=
          hcent.choose_spec.1
        have hcent_top : 2 * (Fintype.card V - subtreeSize hT r c) ≤ Fintype.card V :=
          hcent.choose_spec.2
        let nbrs : Finset V := Finset.univ.filter fun w : V ↦ T.Adj c w
        let comp (w : V) : Finset V :=
          Finset.univ.filter fun x : V ↦ x ≠ c ∧ centroidNeighbor hT r c x = w
        have hcomp_spec : ∀ w ∈ nbrs,
            ∃ rW : V, ParentClosed hT r (comp w) rW ∧ w ∈ comp w ∧
              2 * (comp w).card ≤ N := by
          intro w hw
          have hadj : T.Adj c w := (Finset.mem_filter.mp hw).2
          by_cases hch : hT.IsChild r c w
          · have heq : comp w = subtreeFinset hT r w := by
              ext x
              simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and, mem_subtreeFinset_iff]
              constructor
              · rintro ⟨hxc, hcn⟩
                by_contra hnot
                by_cases hcx : hT.IsAncestor r c x
                · obtain ⟨w', ⟨hw'_ch, hw'_anc⟩, _⟩ :=
                    (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hcx, hxc⟩
                  have hcn' := centroidNeighbor_of_child hT hw'_ch hw'_anc
                  rw [hcn] at hcn'
                  exact hnot (hcn' ▸ hw'_anc)
                · have hcn' := centroidNeighbor_of_not_anc hT hcx
                  rw [hcn] at hcn'
                  have hcr : c ≠ r := fun hr ↦ hcx (hr ▸ hT.isAncestor_root c x)
                  have h1 := hT.vertexLength_treeParent_add_one hcr
                  have h2 := hch.vertexLength_eq
                  rw [← hcn'] at h1
                  omega
              · intro hwx
                exact ⟨fun heq ↦ hT.notMem_sector_of_isChild hch (heq ▸ hwx),
                  centroidNeighbor_of_child hT hch hwx⟩
            refine ⟨w, heq ▸ parentClosed_subtreeFinset hT r w,
              heq ▸ (mem_subtreeFinset_iff hT).mpr (hT.isAncestor_refl r w), ?_⟩
            rw [heq, ← subtreeSize_eq_card, ← hcard]
            exact hcent_ch w hch
          · have hwc : hT.IsChild r w c := by
              by_cases hmem : w ∈ (hT.uniquePath r c).support
              · exact (hT.isChild_def r w c).mpr ⟨hadj.symm, hmem⟩
              · exfalso
                have hcat : ((hT.uniquePath r c).concat hadj).IsPath := by
                  rw [SimpleGraph.Walk.isPath_concat]
                  exact ⟨hT.uniquePath_isPath r c, hmem⟩
                have huniq := hT.uniquePath_eq_of_isPath hcat
                apply hch
                refine (hT.isChild_def r c w).mpr ⟨hadj, ?_⟩
                rw [hT.isAncestor_def, ← huniq, SimpleGraph.Walk.support_concat, List.mem_append]
                exact Or.inl (SimpleGraph.Walk.end_mem_support _)
            have hcr : c ≠ r := hwc.ne_root
            have hwp : w = hT.treeParent r c := (hT.isAncestor_treeParent_of_isChild hwc).symm
            have heq : comp w = Finset.univ \ subtreeFinset hT r c := by
              ext x
              simp only [comp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
                mem_subtreeFinset_iff]
              constructor
              · rintro ⟨hxc, hcn⟩ hcx
                obtain ⟨w', ⟨hw'_ch, hw'_anc⟩, _⟩ :=
                  (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hcx, hxc⟩
                have hcn' := centroidNeighbor_of_child hT hw'_ch hw'_anc
                rw [hcn, hwp] at hcn'
                have h1 := hT.vertexLength_treeParent_add_one hcr
                have h2 := hw'_ch.vertexLength_eq
                rw [← hcn'] at h2
                omega
              · intro hnot
                exact ⟨fun heq ↦ hnot (heq ▸ hT.isAncestor_refl r c),
                  (centroidNeighbor_of_not_anc hT hnot).trans hwp.symm⟩
            refine ⟨r, heq ▸ parentClosed_sdiff_subtreeFinset hT hcr, ?_, ?_⟩
            · rw [heq, Finset.mem_sdiff, mem_subtreeFinset_iff]
              refine ⟨Finset.mem_univ w, fun hcw ↦ ?_⟩
              exact hwc.ne (hT.isAncestor_antisymm hwc.isAncestor hcw)
            · rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                ← subtreeSize_eq_card, ← hcard]
              exact hcent_top
        let pc (w : {x // x ∈ nbrs}) : ParentClosed hT r (comp w.1) (hcomp_spec w.1 w.2).choose :=
          (hcomp_spec w.1 w.2).choose_spec.1
        let wMem (w : {x // x ∈ nbrs}) : w.1 ∈ comp w.1 :=
          (hcomp_spec w.1 w.2).choose_spec.2.1
        have hcomp_half : ∀ w : {x // x ∈ nbrs}, 2 * (comp w.1).card ≤ N :=
          fun w ↦ (hcomp_spec w.1 w.2).choose_spec.2.2
        let revC := treeSingleSourceProgRev hT c
        let fwdComp (w : {x // x ∈ nbrs}) :=
          treeSingleSourceProg (isTree_subTree (pc w)) ⟨w.1, wMem w⟩
        let recComp (w : {x // x ∈ nbrs}) :=
          ih (comp w.1).card (show (comp w.1).card < N by have := hcomp_half w; omega)
            {x // x ∈ comp w.1} (subTree (pc w)) (isTree_subTree (pc w)) (Fintype.card_coe _)
        let famFwd := buildFamilyProg (fun w : {x // x ∈ nbrs} ↦
          (fwdComp w).prog.mapInput Subtype.val)
        let famRec := buildFamilyProg (fun w : {x // x ∈ nbrs} ↦
          (recComp w).1.prog.mapInput Subtype.val)
        let P1 := revC.prog.append famFwd.prog
        let P := P1.append famRec.prog
        have hsum_comp : ∑ w : {x // x ∈ nbrs}, (comp w.1).card ≤ N := by
          have hdisj : (nbrs : Set V).PairwiseDisjoint comp := by
            intro a _ b _ hab
            rw [Function.onFun, Finset.disjoint_left]
            intro x hxa hxb
            exact hab ((Finset.mem_filter.mp hxa).2.2.symm.trans (Finset.mem_filter.mp hxb).2.2)
          have hle : (nbrs.biUnion comp).card ≤ Fintype.card V := Finset.card_le_univ _
          rw [Finset.card_biUnion hdisj] at hle
          rw [← Finset.sum_coe_sort nbrs (fun w ↦ (comp w).card)] at hle
          omega
        have hmem_nbr : ∀ x : V, x ≠ c → centroidNeighbor hT r c x ∈ nbrs := fun x hxc ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, centroidNeighbor_adj hT r c x hxc⟩
        have hmem_comp : ∀ x : V, (hxc : x ≠ c) → x ∈ comp (centroidNeighbor hT r c x) :=
          fun x hxc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc, rfl⟩
        let liftRev (t : Fin revC.prog.size) : Fin P.size :=
          PrepProgram.appendLeft (P := P1) (Q := famRec.prog)
            (PrepProgram.appendLeft (P := revC.prog) (Q := famFwd.prog) t)
        let liftFwd (w : {x // x ∈ nbrs}) (t : Fin (fwdComp w).prog.size) : Fin P.size :=
          PrepProgram.appendLeft (P := P1) (Q := famRec.prog)
            (PrepProgram.appendRight (P := revC.prog) (Q := famFwd.prog) (famFwd.idx w t))
        let liftRec (w : {x // x ∈ nbrs}) (t : Fin (recComp w).1.prog.size) : Fin P.size :=
          PrepProgram.appendRight (P := P1) (Q := famRec.prog) (famRec.idx w t)
        have hevalRev : ∀ u : V,
            P.eval FreeSemigroup.of (liftRev (revC.reg u)) =
              treeProd hT FreeSemigroup.of u c := fun u ↦ by
          dsimp only [liftRev, P]
          rw [PrepProgram.eval_appendLeft P1 famRec.prog]
          dsimp only [P1]
          rw [PrepProgram.eval_appendLeft revC.prog famFwd.prog]
          exact revC.eval_reg u
        have hevalFwd : ∀ (w : {x // x ∈ nbrs}) (x : {v // v ∈ comp w.1}),
            P.eval FreeSemigroup.of (liftFwd w ((fwdComp w).reg x)) =
              treeProd hT FreeSemigroup.of w.1 x.1 := fun w x ↦ by
          dsimp only [liftFwd, P]
          rw [PrepProgram.eval_appendLeft P1 famRec.prog]
          dsimp only [P1]
          rw [PrepProgram.eval_appendRight revC.prog famFwd.prog]
          exact (famFwd.eval_idx w ((fwdComp w).reg x)).trans
            ((eval_mapInput_free Subtype.val (fwdComp w).prog ((fwdComp w).reg x)).trans
              (by
                rw [(fwdComp w).eval_reg x]
                exact mapInput_treeProd_subTree (pc w) ⟨w.1, wMem w⟩ x))
        have hevalRec : ∀ (w : {x // x ∈ nbrs}) (u v : {x // x ∈ comp w.1}),
            listProd ((((recComp w).1.plan u v).map (liftRec w)).map (P.eval FreeSemigroup.of))
              (map_ne_nil _ (map_ne_nil _ ((recComp w).1.plan_ne_nil u v))) =
              treeProd hT FreeSemigroup.of u.1 v.1 := fun w u v ↦ by
          have hne_plan :
              ((recComp w).1.plan u v).map ((recComp w).1.prog.eval FreeSemigroup.of) ≠ [] :=
            map_ne_nil _ ((recComp w).1.plan_ne_nil u v)
          have hm : (((recComp w).1.plan u v).map (liftRec w)).map (P.eval FreeSemigroup.of) =
              (((recComp w).1.plan u v).map ((recComp w).1.prog.eval FreeSemigroup.of)).map
                (FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)) := by
            rw [List.map_map, List.map_map]
            apply List.map_congr_left
            intro t _
            dsimp only [Function.comp_apply, liftRec, P]
            rw [PrepProgram.eval_appendRight P1 famRec.prog]
            exact (famRec.eval_idx w t).trans (eval_mapInput_free Subtype.val (recComp w).1.prog t)
          rw [listProd_congr hm _ (map_ne_nil _ hne_plan),
            listProd_map (FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)) hne_plan,
            (recComp w).1.correct_free u v]
          exact mapInput_treeProd_subTree (pc w) u v
        refine
          ⟨{ prog := P
             plan := fun u v ↦
               if huc : u = c then
                 if hvc : v = c then [liftRev (revC.reg c)]
                 else [liftRev (revC.reg c),
                   liftFwd ⟨centroidNeighbor hT r c v, hmem_nbr v hvc⟩
                     ((fwdComp _).reg ⟨v, hmem_comp v hvc⟩)]
               else if hvc : v = c then [liftRev (revC.reg u)]
               else if hsame : centroidNeighbor hT r c u = centroidNeighbor hT r c v then
                 let w : {x // x ∈ nbrs} := ⟨centroidNeighbor hT r c u, hmem_nbr u huc⟩
                 ((recComp w).1.plan ⟨u, hmem_comp u huc⟩
                   ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvc, hsame.symm⟩⟩).map (liftRec w)
               else
                 [liftRev (revC.reg u),
                   liftFwd ⟨centroidNeighbor hT r c v, hmem_nbr v hvc⟩
                     ((fwdComp _).reg ⟨v, hmem_comp v hvc⟩)]
             plan_ne_nil := fun u v ↦ by
               split_ifs <;> simp [(recComp _).1.plan_ne_nil]
             plan_length_le := fun u v ↦ by
               split_ifs
               · simp
               · simp
               · simp
               · simp only [List.length_map]; exact (recComp _).1.plan_length_le _ _
               · simp
             correct_free := fun u v ↦ by
               by_cases huc : u = c
               · subst huc
                 by_cases hvc : v = c
                 · subst hvc
                   simp only [↓reduceDIte, List.map_cons, List.map_nil, listProd_singleton]
                   exact hevalRev c
                 · simp only [↓reduceDIte, hvc, List.map_cons, List.map_nil,
                     listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _), listProd_singleton]
                   rw [hevalRev c, hevalFwd, treeProd_self]
                   exact ((treeProd_centroid_split hT FreeSemigroup.of r c).1 v hvc).symm
               · by_cases hvc : v = c
                 · subst hvc
                   simp only [huc, ↓reduceDIte, List.map_cons, List.map_nil, listProd_singleton]
                   exact hevalRev u
                 · by_cases hsame : centroidNeighbor hT r c u = centroidNeighbor hT r c v
                   · simp only [huc, hvc, hsame, ↓reduceDIte]
                     exact hevalRec _ _ _
                   · simp only [huc, hvc, hsame, ↓reduceDIte, List.map_cons, List.map_nil,
                       listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _), listProd_singleton]
                     rw [hevalRev u, hevalFwd]
                     exact ((treeProd_centroid_split hT FreeSemigroup.of r c).2 u v
                       huc hvc hsame).symm },
           ?_⟩
        have hP_sz : P.size = revC.prog.size + famFwd.prog.size + famRec.prog.size := rfl
        have hrev_sz : revC.prog.size ≤ 2 * N := hcard ▸ revC.size_le
        have hfam_sum : famFwd.prog.size + famRec.prog.size ≤ 4 * N * Nat.clog 2 N := by
          rw [famFwd.size_eq, famRec.size_eq, ← Finset.sum_add_distrib]
          calc ∑ w : {x // x ∈ nbrs}, ((fwdComp w).prog.size + (recComp w).1.prog.size)
              ≤ ∑ w : {x // x ∈ nbrs},
                  (2 * (comp w.1).card +
                    (4 * (comp w.1).card * Nat.clog 2 (comp w.1).card + 2 * (comp w.1).card)) := by
                apply Finset.sum_le_sum; intro w _
                have h1 : (fwdComp w).prog.size ≤ 2 * (comp w.1).card := by
                  simpa [Fintype.card_coe] using (fwdComp w).size_le
                exact Nat.add_le_add h1 (recComp w).2
            _ ≤ ∑ w : {x // x ∈ nbrs}, (4 * (comp w.1).card * Nat.clog 2 N) := by
                apply Finset.sum_le_sum; intro w _
                have hclog : Nat.clog 2 (comp w.1).card + 1 ≤ Nat.clog 2 N :=
                  clog_two_div_two_add_one_le hN2 (hcomp_half w)
                have hmul : 4 * (comp w.1).card * (Nat.clog 2 (comp w.1).card + 1) ≤
                    4 * (comp w.1).card * Nat.clog 2 N :=
                  Nat.mul_le_mul_left _ hclog
                linarith
            _ = (∑ w : {x // x ∈ nbrs}, (comp w.1).card) * (4 * Nat.clog 2 N) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro w _; ring
            _ ≤ N * (4 * Nat.clog 2 N) := Nat.mul_le_mul_right _ hsum_comp
            _ = 4 * N * Nat.clog 2 N := by ring
        change P.size ≤ 4 * N * Nat.clog 2 N + 2 * N
        omega)

/-- 2-step general Tree Product scheme (`main.tex`, lines 975–978) on any finite tree `T`. -/
noncomputable def treeSchemeTwo {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) : TreeQueryScheme T hT 2 :=
  (treeSchemeTwoAux (Fintype.card V) V T hT rfl).1

/-- Preprocessing size bound for `treeSchemeTwo`:
`prog.size ≤ 4 * |V| * ⌈log₂ |V|⌉ + 2 * |V| = O(n log n)`. -/
theorem treeSchemeTwo_size_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (treeSchemeTwo hT).prog.size ≤ 4 * Fintype.card V * Nat.clog 2 (Fintype.card V) +
      2 * Fintype.card V :=
  (treeSchemeTwoAux (Fintype.card V) V T hT rfl).2

/-! ### 3-Step `O(n log log n)` General Tree Product Scheme (`main.tex`, lines 978–980) -/

private theorem clog_two_clog_two_pow_half {N M : ℕ} (hN : 16 ≤ N)
    (hM : M ≤ 2 ^ (Nat.clog 2 N / 2)) :
    Nat.clog 2 (Nat.clog 2 M) + 1 ≤ Nat.clog 2 (Nat.clog 2 N) := by
  set c := Nat.clog 2 N
  have hc4 : 4 ≤ c := by
    by_contra hlt
    have hle := (Nat.clog_le_iff_le_pow (by decide)).mp (show c ≤ 3 by omega)
    omega
  have hcM : Nat.clog 2 M ≤ c / 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr hM
  exact le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 hcM) 1)
    (clog_two_div_two_add_one_le (by omega) (by omega))

private structure BndTableState {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (P0 : PrepProgram V) (b₁ : V) (d : ℕ) where
  prog : PrepProgram V
  size_le : prog.size ≤ P0.size + 3 *
    (D.bnd.filter fun b₂ ↦ (hT.uniquePath b₁ b₂).length ≤ d).card
  embed : Fin P0.size → Fin prog.size
  eval_embed : ∀ t : Fin P0.size,
    prog.eval FreeSemigroup.of (embed t) = P0.eval FreeSemigroup.of t
  reg : ∀ b₂ ∈ D.bnd, (hT.uniquePath b₁ b₂).length ≤ d → Fin prog.size
  eval_reg : ∀ (b₂ : V) (hb₂ : b₂ ∈ D.bnd) (hd : (hT.uniquePath b₁ b₂).length ≤ d),
    prog.eval FreeSemigroup.of (reg b₂ hb₂ hd) = treeProd hT FreeSemigroup.of b₁ b₂

private noncomputable def appendBndLayer {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (P : PrepProgram V) (b₁ : V) :
    ∀ (L : List V),
      (∀ b₂ ∈ L,
        (∃ t' : Fin P.size, P.eval FreeSemigroup.of t' = treeProd hT FreeSemigroup.of b₁ b₂) ∨
        (∃ t' : Fin P.size, P.eval FreeSemigroup.of t' * FreeSemigroup.of b₂ =
          treeProd hT FreeSemigroup.of b₁ b₂) ∨
        (∃ t₁ t₂ : Fin P.size, P.eval FreeSemigroup.of t₁ * P.eval FreeSemigroup.of t₂ *
          FreeSemigroup.of b₂ = treeProd hT FreeSemigroup.of b₁ b₂)) →
      { Q : PrepProgram V //
        Q.size ≤ P.size + 3 * L.length ∧
        ∃ emb : Fin P.size → Fin Q.size,
          (∀ t, Q.eval FreeSemigroup.of (emb t) = P.eval FreeSemigroup.of t) ∧
          ∀ b₂ ∈ L, ∃ t : Fin Q.size,
            Q.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of b₁ b₂ }
  | [], _ => ⟨P, by simp, id, fun _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | b₂ :: rest, hL => by
    classical
    let st := appendBndLayer D P b₁ rest (fun x hx ↦ hL x (List.mem_cons_of_mem b₂ hx))
    let Q := st.1
    have hQsz : Q.size ≤ P.size + 3 * rest.length := st.2.1
    let emb := st.2.2.choose
    have hemb := st.2.2.choose_spec.1
    have hrest := st.2.2.choose_spec.2
    have hb₂ := hL b₂ List.mem_cons_self
    if h1 : ∃ t' : Fin P.size, P.eval FreeSemigroup.of t' = treeProd hT FreeSemigroup.of b₁ b₂ then
      refine ⟨Q, by simp only [List.length_cons]; omega, emb, hemb, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨emb h1.choose, (hemb _).trans h1.choose_spec⟩
      · exact hrest x hxr
    else if h2 : ∃ t' : Fin P.size,
        P.eval FreeSemigroup.of t' * FreeSemigroup.of b₂ = treeProd hT FreeSemigroup.of b₁ b₂ then
      let Q1 := Q.snocInput b₂
      let t1 : Fin Q1.size := ⟨(emb h2.choose).1, Nat.lt_succ_of_lt (emb h2.choose).2⟩
      let t2 : Fin Q1.size := ⟨Q.size, Nat.lt_succ_self Q.size⟩
      let Q2 := Q1.snocMul t1 t2
      let emb' : Fin P.size → Fin Q2.size :=
        fun t ↦ ⟨(emb t).1, lt_trans (emb t).2 (by change Q.size < Q.size + 1 + 1; omega)⟩
      refine ⟨Q2, by change Q.size + 1 + 1 ≤ _; simp only [List.length_cons]; omega, emb',
        fun t ↦ (Q1.eval_snocMul_castSucc t1 t2 FreeSemigroup.of
          ⟨(emb t).1, Nat.lt_succ_of_lt (emb t).2⟩).trans
          ((Q.eval_snocInput_castSucc b₂ FreeSemigroup.of (emb t)).trans (hemb t)),
        fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · refine ⟨⟨Q1.size, Nat.lt_succ_self Q1.size⟩, ?_⟩
        rw [Q1.eval_snocMul_last t1 t2 FreeSemigroup.of,
          Q.eval_snocInput_castSucc x FreeSemigroup.of (emb h2.choose),
          Q.eval_snocInput_last x FreeSemigroup.of, hemb]
        exact h2.choose_spec
      · obtain ⟨tr, htr⟩ := hrest x hxr
        exact ⟨⟨tr.1, lt_trans tr.2 (by change Q.size < Q.size + 1 + 1; omega)⟩,
          (Q1.eval_snocMul_castSucc t1 t2 FreeSemigroup.of
            ⟨tr.1, Nat.lt_succ_of_lt tr.2⟩).trans
            ((Q.eval_snocInput_castSucc b₂ FreeSemigroup.of tr).trans htr)⟩
    else
      have h3 : ∃ t₁ t₂ : Fin P.size,
          P.eval FreeSemigroup.of t₁ * P.eval FreeSemigroup.of t₂ * FreeSemigroup.of b₂ =
            treeProd hT FreeSemigroup.of b₁ b₂ := by
        rcases hb₂ with c1 | c2 | c3
        · exact (h1 c1).elim
        · exact (h2 c2).elim
        · exact c3
      let ta := h3.choose
      let tb := h3.choose_spec.choose
      have htab := h3.choose_spec.choose_spec
      let Q1 := Q.snocInput b₂
      let t1 : Fin Q1.size := ⟨(emb ta).1, Nat.lt_succ_of_lt (emb ta).2⟩
      let t2 : Fin Q1.size := ⟨(emb tb).1, Nat.lt_succ_of_lt (emb tb).2⟩
      let Q2 := Q1.snocMul t1 t2
      let t12 : Fin Q2.size := ⟨Q1.size, Nat.lt_succ_self Q1.size⟩
      let tb2 : Fin Q2.size := ⟨Q.size, lt_trans (Nat.lt_succ_self Q.size) (Nat.lt_succ_self _)⟩
      let Q3 := Q2.snocMul t12 tb2
      let emb' : Fin P.size → Fin Q3.size := fun t ↦
        ⟨(emb t).1, lt_trans (emb t).2 (by change Q.size < Q.size + 1 + 1 + 1; omega)⟩
      have heval_Q : ∀ (r : Fin Q.size),
          Q3.eval FreeSemigroup.of
            ⟨r.1, lt_trans r.2 (by change Q.size < Q.size + 1 + 1 + 1; omega)⟩ =
          Q.eval FreeSemigroup.of r := fun r ↦ by
        have e1 := Q2.eval_snocMul_castSucc t12 tb2 FreeSemigroup.of
          ⟨r.1, lt_trans r.2 (by change Q.size < Q.size + 1 + 1; omega)⟩
        have e2 := Q1.eval_snocMul_castSucc t1 t2 FreeSemigroup.of ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        have e3 := Q.eval_snocInput_castSucc b₂ FreeSemigroup.of r
        exact e1.trans (e2.trans e3)
      refine ⟨Q3, by change Q.size + 1 + 1 + 1 ≤ _; simp only [List.length_cons]; omega, emb',
        fun t ↦ (heval_Q (emb t)).trans (hemb t), fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · refine ⟨⟨Q2.size, Nat.lt_succ_self Q2.size⟩, ?_⟩
        rw [Q2.eval_snocMul_last t12 tb2 FreeSemigroup.of,
          Q1.eval_snocMul_last t1 t2 FreeSemigroup.of,
          Q1.eval_snocMul_castSucc t1 t2 FreeSemigroup.of ⟨Q.size, Nat.lt_succ_self Q.size⟩,
          Q.eval_snocInput_castSucc x FreeSemigroup.of (emb ta),
          Q.eval_snocInput_castSucc x FreeSemigroup.of (emb tb),
          Q.eval_snocInput_last x FreeSemigroup.of, hemb ta, hemb tb]
        exact htab
      · obtain ⟨tr, htr⟩ := hrest x hxr
        exact ⟨⟨tr.1, lt_trans tr.2 (by change Q.size < Q.size + 1 + 1 + 1; omega)⟩,
          (heval_Q tr).trans htr⟩

private noncomputable def buildBndRow {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (P0 : PrepProgram V)
    (hport : ∀ (w y x : V), w ∉ D.bnd → hT.treeParent r w ∈ D.bnd →
      y ∈ D.compFinset w → x ∈ D.compFinset w →
      (y = w ∨ y = D.lowerPortal w) → (x = w ∨ x = D.lowerPortal w) →
      ∃ t : Fin P0.size, P0.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of y x)
    (b₁ : V) (hb₁ : b₁ ∈ D.bnd) :
    ∀ d : ℕ, BndTableState D P0 b₁ d
  | 0 => by
    classical
    let P1 := P0.snocInput b₁
    refine
      { prog := P1
        size_le := by
          have h1 : 1 ≤ (D.bnd.filter fun b₂ ↦ (hT.uniquePath b₁ b₂).length ≤ 0).card :=
            Finset.one_le_card.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁, by simp⟩⟩
          change P0.size + 1 ≤ _; omega
        embed := fun t ↦ ⟨t.1, Nat.lt_succ_of_lt t.2⟩
        eval_embed := fun t ↦ P0.eval_snocInput_castSucc b₁ FreeSemigroup.of t
        reg := fun _ _ _ ↦ ⟨P0.size, Nat.lt_succ_self P0.size⟩
        eval_reg := fun b₂ _ hd ↦ by
          have hb_eq : b₁ = b₂ := by
            have hvl : T.vertexLength b₁ b₂ = 0 := by
              rw [T.vertexLength_def, ← hT.uniquePath_length_eq_dist]; omega
            exact (hT.vertexLength_eq_zero_iff.mp hvl).symm
          subst hb_eq
          rw [P0.eval_snocInput_last b₁ FreeSemigroup.of, treeProd_self] }
  | d + 1 => by
    classical
    let prev := buildBndRow D P0 hport b₁ hb₁ d
    let S_prev := D.bnd.filter fun b₂ ↦ (hT.uniquePath b₁ b₂).length ≤ d
    let S_cur := D.bnd.filter fun b₂ ↦ (hT.uniquePath b₁ b₂).length = d + 1
    let L := S_cur.toList
    have hL : ∀ b₂ ∈ L,
        (∃ t' : Fin prev.prog.size,
          prev.prog.eval FreeSemigroup.of t' = treeProd hT FreeSemigroup.of b₁ b₂) ∨
        (∃ t' : Fin prev.prog.size, prev.prog.eval FreeSemigroup.of t' * FreeSemigroup.of b₂ =
          treeProd hT FreeSemigroup.of b₁ b₂) ∨
        (∃ t₁ t₂ : Fin prev.prog.size,
          prev.prog.eval FreeSemigroup.of t₁ * prev.prog.eval FreeSemigroup.of t₂ *
            FreeSemigroup.of b₂ = treeProd hT FreeSemigroup.of b₁ b₂) := by
      intro b₂ hb₂L
      have hb₂m := Finset.mem_filter.mp (Finset.mem_toList.mp hb₂L)
      have hne : b₁ ≠ b₂ := fun heq ↦ by
        rw [heq, hT.uniquePath_self, SimpleGraph.Walk.length_nil] at hb₂m; omega
      obtain ⟨b', hb'B, hlt, hcases⟩ := D.treeProd_boundary_step hb₁ hb₂m.1 hne
      have hb'_le : (hT.uniquePath b₁ b').length ≤ d := by omega
      rcases hcases with hdir | ⟨w, y, x, hw1, hw2, hyc, hxc, hyp, hxp, hprod⟩
      · right; left
        refine ⟨prev.reg b' hb'B hb'_le, ?_⟩
        rw [prev.eval_reg b' hb'B hb'_le, hdir]
      · right; right
        obtain ⟨tport, htport⟩ := hport w y x hw1 hw2 hyc hxc hyp hxp
        refine ⟨prev.reg b' hb'B hb'_le, prev.embed tport, ?_⟩
        rw [prev.eval_reg b' hb'B hb'_le, prev.eval_embed tport, htport, hprod]
    let res := appendBndLayer D prev.prog b₁ L hL
    let emb := res.2.2.choose
    have hemb := res.2.2.choose_spec.1
    have hcur := res.2.2.choose_spec.2
    refine
      { prog := res.1
        size_le := by
          have hdisj : Disjoint S_prev S_cur := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have h1 := (Finset.mem_filter.mp hx1).2
            have h2 := (Finset.mem_filter.mp hx2).2
            omega
          have hunion : (D.bnd.filter fun b₂ ↦ (hT.uniquePath b₁ b₂).length ≤ d + 1) =
              S_prev ∪ S_cur := by
            ext x
            by_cases hx : x ∈ D.bnd <;> simp [S_prev, S_cur, hx]
            omega
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          have h1 : res.1.size ≤ prev.prog.size + 3 * L.length := res.2.1
          have h2 : prev.prog.size ≤ P0.size + 3 * S_prev.card := prev.size_le
          have h3 : L.length = S_cur.card := Finset.length_toList _
          omega
        embed := fun t ↦ emb (prev.embed t)
        eval_embed := fun t ↦ (hemb _).trans (prev.eval_embed t)
        reg := fun b₂ hb₂ hd ↦
          if hle : (hT.uniquePath b₁ b₂).length ≤ d then emb (prev.reg b₂ hb₂ hle)
          else
            have hb₂L : b₂ ∈ L := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hb₂, by omega⟩)
            (hcur b₂ hb₂L).choose
        eval_reg := fun b₂ hb₂ hd ↦ by
          by_cases hle : (hT.uniquePath b₁ b₂).length ≤ d
          · simp only [hle, ↓reduceDIte]
            exact (hemb _).trans (prev.eval_reg b₂ hb₂ hle)
          · simp only [hle, ↓reduceDIte]
            have hb₂L : b₂ ∈ L := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hb₂, by omega⟩)
            exact (hcur b₂ hb₂L).choose_spec }

private noncomputable def buildAllBndPairs {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (P0 : PrepProgram V)
    (hport : ∀ (w y x : V), w ∉ D.bnd → hT.treeParent r w ∈ D.bnd →
      y ∈ D.compFinset w → x ∈ D.compFinset w →
      (y = w ∨ y = D.lowerPortal w) → (x = w ∨ x = D.lowerPortal w) →
      ∃ t : Fin P0.size, P0.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of y x) :
    ∀ (Bs : List V), (∀ b ∈ Bs, b ∈ D.bnd) →
      { Q : PrepProgram V //
        Q.size ≤ P0.size + 3 * Bs.length * D.bnd.card ∧
        ∃ emb : Fin P0.size → Fin Q.size,
          (∀ t, Q.eval FreeSemigroup.of (emb t) = P0.eval FreeSemigroup.of t) ∧
          ∀ b₁ ∈ Bs, ∀ b₂ ∈ D.bnd, ∃ t : Fin Q.size,
            Q.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of b₁ b₂ }
  | [], _ => ⟨P0, by simp, id, fun _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | b₁ :: rest, hBs => by
    let st := buildAllBndPairs D P0 hport rest (fun x hx ↦ hBs x (List.mem_cons_of_mem b₁ hx))
    let Q := st.1
    have hQsz : Q.size ≤ P0.size + 3 * rest.length * D.bnd.card := st.2.1
    let emb := st.2.2.choose
    have hemb := st.2.2.choose_spec.1
    have hrest := st.2.2.choose_spec.2
    have hportQ : ∀ (w y x : V), w ∉ D.bnd → hT.treeParent r w ∈ D.bnd →
        y ∈ D.compFinset w → x ∈ D.compFinset w →
        (y = w ∨ y = D.lowerPortal w) → (x = w ∨ x = D.lowerPortal w) →
        ∃ t : Fin Q.size, Q.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of y x := by
      intro w y x h1 h2 h3 h4 h5 h6
      obtain ⟨t, ht⟩ := hport w y x h1 h2 h3 h4 h5 h6
      exact ⟨emb t, (hemb t).trans ht⟩
    let row := buildBndRow D Q hportQ b₁ (hBs b₁ List.mem_cons_self) (Fintype.card V)
    refine ⟨row.prog, ?_, fun t ↦ row.embed (emb t), fun t ↦ (row.eval_embed _).trans (hemb t),
      fun u hu v hv ↦ ?_⟩
    · have hrow := row.size_le
      have hcard_le : (D.bnd.filter fun b₂ ↦ (hT.uniquePath b₁ b₂).length ≤ Fintype.card V).card ≤
          D.bnd.card := Finset.card_filter_le _ _
      simp only [List.length_cons]
      have hmul : 3 * (rest.length + 1) * D.bnd.card =
          3 * rest.length * D.bnd.card + 3 * D.bnd.card := by ring
      omega
    · rcases List.mem_cons.mp hu with rfl | hur
      · have hlen : (hT.uniquePath u v).length ≤ Fintype.card V := by
          have := vertexLength_le_card hT u v
          rwa [T.vertexLength_def, ← hT.uniquePath_length_eq_dist] at this
        exact ⟨row.reg v hv hlen, row.eval_reg v hv hlen⟩
      · obtain ⟨t, ht⟩ := hrest u hur v hv
        exact ⟨row.embed t, (row.eval_embed t).trans ht⟩

private noncomputable def treeSchemeThreeAux :
    ∀ (N : ℕ) (V : Type _) [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree),
      Fintype.card V = N →
      { S : TreeQueryScheme T hT 3 //
        S.prog.size ≤ 120 * N * (Nat.clog 2 (Nat.clog 2 N) + 1) } :=
  WellFounded.fix
    (C := fun N ↦ ∀ (V : Type _) [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree),
      Fintype.card V = N →
      { S : TreeQueryScheme T hT 3 //
        S.prog.size ≤ 120 * N * (Nat.clog 2 (Nat.clog 2 N) + 1) })
    Nat.lt_wfRel.wf
    (fun N ih V _ _ T hT hcard ↦ by
      classical
      if hN16 : N < 16 then
        let S1 := treeSchemeOne hT
        exact ⟨{ prog := S1.prog
                 plan := S1.plan
                 plan_ne_nil := S1.plan_ne_nil
                 plan_length_le := fun u v ↦ (S1.plan_length_le u v).trans (by omega)
                 correct_free := S1.correct_free },
               by
                have hsz := treeSchemeOne_size_le hT
                rw [hcard] at hsz
                have hsq : 2 * N ^ 2 ≤ 32 * N := by nlinarith
                have hge : 120 * N ≤ 120 * N * (Nat.clog 2 (Nat.clog 2 N) + 1) :=
                  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
                change (treeSchemeOne hT).prog.size ≤ 120 * N * (Nat.clog 2 (Nat.clog 2 N) + 1)
                omega⟩
      else
        have hN_ge : 16 ≤ N := by omega
        have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        let r : V := Classical.arbitrary V
        let c : ℕ := Nat.clog 2 N
        have hc4 : 4 ≤ c := by
          by_contra hlt
          have hle := (Nat.clog_le_iff_le_pow (by decide)).mp (show c ≤ 3 by omega)
          omega
        let s : ℕ := 2 ^ (c / 2)
        have hs4 : 4 ≤ s := by
          have : 2 ≤ c / 2 := by omega
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (c / 2) := Nat.pow_le_pow_right (by decide) this
        have hs_lt_N : s < N := by
          have h1 : 2 ^ (c - 1) < N := by
            by_contra hle; push Not at hle
            have hcl : Nat.clog 2 N ≤ c - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
            have hceq : Nat.clog 2 N = c := rfl
            omega
          have h2 : c / 2 ≤ c - 1 := by omega
          exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h2) h1
        have hN_le_2s2 : N ≤ 2 * s ^ 2 := by
          have h1 : N ≤ 2 ^ c := Nat.le_pow_clog (by decide) N
          have h2 : c ≤ 2 * (c / 2) + 1 := by omega
          calc N ≤ 2 ^ c := h1
            _ ≤ 2 ^ (2 * (c / 2) + 1) := Nat.pow_le_pow_right (by decide) h2
            _ = 2 * (2 ^ (c / 2)) ^ 2 := by rw [pow_succ', mul_comm 2 (c / 2), pow_mul]
            _ = 2 * s ^ 2 := rfl
        let D := buildBoundaryDecomp hT r (by omega : 1 ≤ s)
        let compRoots : Finset V := Finset.univ.filter fun w : V ↦
          w ∉ D.bnd ∧ hT.treeParent r w ∈ D.bnd
        let pc (w : {x // x ∈ compRoots}) : ParentClosed hT r (D.compFinset w.1) w.1 :=
          (D.compFinset_parentClosed_and_card (Finset.mem_filter.mp w.2).2.1
            (Finset.mem_filter.mp w.2).2.2).1
        have hcomp_le : ∀ w : {x // x ∈ compRoots}, (D.compFinset w.1).card ≤ s := fun w ↦
          (D.compFinset_parentClosed_and_card (Finset.mem_filter.mp w.2).2.1
            (Finset.mem_filter.mp w.2).2.2).2
        let lowMem (w : {x // x ∈ compRoots}) : D.lowerPortal w.1 ∈ D.compFinset w.1 :=
          D.lowerPortal_mem (Finset.mem_filter.mp w.2).2.1 (Finset.mem_filter.mp w.2).2.2
        let fwdTop (w : {x // x ∈ compRoots}) :=
          treeSingleSourceProg (isTree_subTree (pc w)) ⟨w.1, (pc w).root_mem⟩
        let revTop (w : {x // x ∈ compRoots}) :=
          treeSingleSourceProgRev (isTree_subTree (pc w)) ⟨w.1, (pc w).root_mem⟩
        let fwdLow (w : {x // x ∈ compRoots}) :=
          treeSingleSourceProg (isTree_subTree (pc w)) ⟨D.lowerPortal w.1, lowMem w⟩
        let revLow (w : {x // x ∈ compRoots}) :=
          treeSingleSourceProgRev (isTree_subTree (pc w)) ⟨D.lowerPortal w.1, lowMem w⟩
        let recComp (w : {x // x ∈ compRoots}) :=
          ih (D.compFinset w.1).card (show (D.compFinset w.1).card < N by
              have := hcomp_le w; omega)
            {x // x ∈ D.compFinset w.1} (subTree (pc w)) (isTree_subTree (pc w))
            (Fintype.card_coe (D.compFinset w.1))
        let famFT := buildFamilyProg (fun w : {x // x ∈ compRoots} ↦
          (fwdTop w).prog.mapInput Subtype.val)
        let famRT := buildFamilyProg (fun w : {x // x ∈ compRoots} ↦
          (revTop w).prog.mapInput Subtype.val)
        let famFL := buildFamilyProg (fun w : {x // x ∈ compRoots} ↦
          (fwdLow w).prog.mapInput Subtype.val)
        let famRL := buildFamilyProg (fun w : {x // x ∈ compRoots} ↦
          (revLow w).prog.mapInput Subtype.val)
        let famRec := buildFamilyProg (fun w : {x // x ∈ compRoots} ↦
          (recComp w).1.prog.mapInput Subtype.val)
        let P_port1 := famFT.prog.append famRT.prog
        let P_port2 := famFL.prog.append famRL.prog
        let P_port := P_port1.append P_port2
        let liftFT (w : {x // x ∈ compRoots}) (t : Fin (fwdTop w).prog.size) : Fin P_port.size :=
          PrepProgram.appendLeft (P := P_port1) (Q := P_port2)
            (PrepProgram.appendLeft (P := famFT.prog) (Q := famRT.prog) (famFT.idx w t))
        let liftRT (w : {x // x ∈ compRoots}) (t : Fin (revTop w).prog.size) : Fin P_port.size :=
          PrepProgram.appendLeft (P := P_port1) (Q := P_port2)
            (PrepProgram.appendRight (P := famFT.prog) (Q := famRT.prog) (famRT.idx w t))
        let liftFL (w : {x // x ∈ compRoots}) (t : Fin (fwdLow w).prog.size) : Fin P_port.size :=
          PrepProgram.appendRight (P := P_port1) (Q := P_port2)
            (PrepProgram.appendLeft (P := famFL.prog) (Q := famRL.prog) (famFL.idx w t))
        let liftRL (w : {x // x ∈ compRoots}) (t : Fin (revLow w).prog.size) : Fin P_port.size :=
          PrepProgram.appendRight (P := P_port1) (Q := P_port2)
            (PrepProgram.appendRight (P := famFL.prog) (Q := famRL.prog) (famRL.idx w t))
        have hevalFT : ∀ (w : {x // x ∈ compRoots}) (x : {v // v ∈ D.compFinset w.1}),
            P_port.eval FreeSemigroup.of (liftFT w ((fwdTop w).reg x)) =
              treeProd hT FreeSemigroup.of w.1 x.1 := fun w x ↦ by
          dsimp only [liftFT, P_port]; rw [PrepProgram.eval_appendLeft P_port1 P_port2]
          dsimp only [P_port1]; rw [PrepProgram.eval_appendLeft famFT.prog famRT.prog]
          exact (famFT.eval_idx w ((fwdTop w).reg x)).trans
            ((eval_mapInput_free Subtype.val (fwdTop w).prog _).trans (by
              rw [(fwdTop w).eval_reg x]
              exact mapInput_treeProd_subTree (pc w) ⟨w.1, (pc w).root_mem⟩ x))
        have hevalRT : ∀ (w : {x // x ∈ compRoots}) (x : {v // v ∈ D.compFinset w.1}),
            P_port.eval FreeSemigroup.of (liftRT w ((revTop w).reg x)) =
              treeProd hT FreeSemigroup.of x.1 w.1 := fun w x ↦ by
          dsimp only [liftRT, P_port]; rw [PrepProgram.eval_appendLeft P_port1 P_port2]
          dsimp only [P_port1]; rw [PrepProgram.eval_appendRight famFT.prog famRT.prog]
          exact (famRT.eval_idx w ((revTop w).reg x)).trans
            ((eval_mapInput_free Subtype.val (revTop w).prog _).trans (by
              rw [(revTop w).eval_reg x]
              exact mapInput_treeProd_subTree (pc w) x ⟨w.1, (pc w).root_mem⟩))
        have hevalFL : ∀ (w : {x // x ∈ compRoots}) (x : {v // v ∈ D.compFinset w.1}),
            P_port.eval FreeSemigroup.of (liftFL w ((fwdLow w).reg x)) =
              treeProd hT FreeSemigroup.of (D.lowerPortal w.1) x.1 := fun w x ↦ by
          dsimp only [liftFL, P_port]; rw [PrepProgram.eval_appendRight P_port1 P_port2]
          dsimp only [P_port2]; rw [PrepProgram.eval_appendLeft famFL.prog famRL.prog]
          exact (famFL.eval_idx w ((fwdLow w).reg x)).trans
            ((eval_mapInput_free Subtype.val (fwdLow w).prog _).trans (by
              rw [(fwdLow w).eval_reg x]
              exact mapInput_treeProd_subTree (pc w) ⟨D.lowerPortal w.1, lowMem w⟩ x))
        have hevalRL : ∀ (w : {x // x ∈ compRoots}) (x : {v // v ∈ D.compFinset w.1}),
            P_port.eval FreeSemigroup.of (liftRL w ((revLow w).reg x)) =
              treeProd hT FreeSemigroup.of x.1 (D.lowerPortal w.1) := fun w x ↦ by
          dsimp only [liftRL, P_port]; rw [PrepProgram.eval_appendRight P_port1 P_port2]
          dsimp only [P_port2]; rw [PrepProgram.eval_appendRight famFL.prog famRL.prog]
          exact (famRL.eval_idx w ((revLow w).reg x)).trans
            ((eval_mapInput_free Subtype.val (revLow w).prog _).trans (by
              rw [(revLow w).eval_reg x]
              exact mapInput_treeProd_subTree (pc w) x ⟨D.lowerPortal w.1, lowMem w⟩))
        have hport_cov : ∀ (w y x : V), w ∉ D.bnd → hT.treeParent r w ∈ D.bnd →
            y ∈ D.compFinset w → x ∈ D.compFinset w →
            (y = w ∨ y = D.lowerPortal w) → (x = w ∨ x = D.lowerPortal w) →
            ∃ t : Fin P_port.size,
              P_port.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of y x := by
          intro w y x hw1 hw2 hy hx hyp _
          let w' : {z // z ∈ compRoots} := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw1, hw2⟩⟩
          rcases hyp with rfl | rfl
          · exact ⟨liftFT w' ((fwdTop w').reg ⟨x, hx⟩), hevalFT w' ⟨x, hx⟩⟩
          · exact ⟨liftFL w' ((fwdLow w').reg ⟨x, hx⟩), hevalFL w' ⟨x, hx⟩⟩
        let bndRes := buildAllBndPairs D P_port hport_cov D.bnd.toList
          (fun b hb ↦ Finset.mem_toList.mp hb)
        let P_top := bndRes.1
        let embPort := bndRes.2.2.choose
        have hembPort := bndRes.2.2.choose_spec.1
        have hbndReg := bndRes.2.2.choose_spec.2
        let P := P_top.append famRec.prog
        let liftTop (t : Fin P_top.size) : Fin P.size :=
          PrepProgram.appendLeft (P := P_top) (Q := famRec.prog) t
        let liftRec (w : {x // x ∈ compRoots}) (t : Fin (recComp w).1.prog.size) : Fin P.size :=
          PrepProgram.appendRight (P := P_top) (Q := famRec.prog) (famRec.idx w t)
        have hregBnd : ∀ (b₁ b₂ : V), b₁ ∈ D.bnd → b₂ ∈ D.bnd →
            ∃ t : Fin P.size, P.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of b₁ b₂ := by
          intro b₁ b₂ h1 h2
          obtain ⟨t, ht⟩ := hbndReg b₁ (Finset.mem_toList.mpr h1) b₂ h2
          exact ⟨liftTop t, (PrepProgram.eval_appendLeft P_top famRec.prog _ t).trans ht⟩
        have hregExit : ∀ (u x : V), (hu : u ∉ D.bnd) → x ∈ D.compFinset (D.compRoot u) →
            (x = D.compRoot u ∨ x = D.lowerPortal (D.compRoot u)) →
            ∃ t : Fin P.size, P.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of u x := by
          intro u x hu hx hxp
          have hsp := D.compRoot_spec hu
          let w' : {z // z ∈ compRoots} :=
            ⟨D.compRoot u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.1, hsp.2.1⟩⟩
          have hu_comp : u ∈ D.compFinset w'.1 :=
            D.mem_compFinset_eq_iff.mpr ⟨hu, rfl⟩
          rcases hxp with rfl | rfl
          · exact ⟨liftTop (embPort (liftRT w' ((revTop w').reg ⟨u, hu_comp⟩))),
              (PrepProgram.eval_appendLeft P_top famRec.prog _ _).trans
                ((hembPort _).trans (hevalRT w' ⟨u, hu_comp⟩))⟩
          · exact ⟨liftTop (embPort (liftRL w' ((revLow w').reg ⟨u, hu_comp⟩))),
              (PrepProgram.eval_appendLeft P_top famRec.prog _ _).trans
                ((hembPort _).trans (hevalRL w' ⟨u, hu_comp⟩))⟩
        have hregEntry : ∀ (v y : V), (hv : v ∉ D.bnd) → y ∈ D.compFinset (D.compRoot v) →
            (y = D.compRoot v ∨ y = D.lowerPortal (D.compRoot v)) →
            ∃ t : Fin P.size, P.eval FreeSemigroup.of t = treeProd hT FreeSemigroup.of y v := by
          intro v y hv hy hyp
          have hsp := D.compRoot_spec hv
          let w' : {z // z ∈ compRoots} :=
            ⟨D.compRoot v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.1, hsp.2.1⟩⟩
          have hv_comp : v ∈ D.compFinset w'.1 :=
            D.mem_compFinset_eq_iff.mpr ⟨hv, rfl⟩
          rcases hyp with rfl | rfl
          · exact ⟨liftTop (embPort (liftFT w' ((fwdTop w').reg ⟨v, hv_comp⟩))),
              (PrepProgram.eval_appendLeft P_top famRec.prog _ _).trans
                ((hembPort _).trans (hevalFT w' ⟨v, hv_comp⟩))⟩
          · exact ⟨liftTop (embPort (liftFL w' ((fwdLow w').reg ⟨v, hv_comp⟩))),
              (PrepProgram.eval_appendLeft P_top famRec.prog _ _).trans
                ((hembPort _).trans (hevalFL w' ⟨v, hv_comp⟩))⟩
        have hplan_ex : ∀ u v : V, ∃ (L : List (Fin P.size)) (hL : L ≠ []), L.length ≤ 3 ∧
            listProd (L.map (P.eval FreeSemigroup.of)) (map_ne_nil _ hL) =
              treeProd hT FreeSemigroup.of u v := by
          intro u v
          by_cases hsame : u ∉ D.bnd ∧ v ∉ D.bnd ∧ D.compRoot u = D.compRoot v
          · have hsp := D.compRoot_spec hsame.1
            let w' : {z // z ∈ compRoots} :=
              ⟨D.compRoot u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.1, hsp.2.1⟩⟩
            have hu_c : u ∈ D.compFinset w'.1 :=
              D.mem_compFinset_eq_iff.mpr ⟨hsame.1, rfl⟩
            have hv_c : v ∈ D.compFinset w'.1 :=
              D.mem_compFinset_eq_iff.mpr ⟨hsame.2.1, hsame.2.2.symm⟩
            let L := ((recComp w').1.plan ⟨u, hu_c⟩ ⟨v, hv_c⟩).map (liftRec w')
            have hL_ne : L ≠ [] :=
              map_ne_nil _ ((recComp w').1.plan_ne_nil ⟨u, hu_c⟩ ⟨v, hv_c⟩)
            refine ⟨L, hL_ne,
              by simp only [L, List.length_map]; exact (recComp w').1.plan_length_le _ _, ?_⟩
            have hne_p : ((recComp w').1.plan ⟨u, hu_c⟩ ⟨v, hv_c⟩).map
                ((recComp w').1.prog.eval FreeSemigroup.of) ≠ [] :=
              map_ne_nil _ ((recComp w').1.plan_ne_nil ⟨u, hu_c⟩ ⟨v, hv_c⟩)
            have hm : L.map (P.eval FreeSemigroup.of) =
                (((recComp w').1.plan ⟨u, hu_c⟩ ⟨v, hv_c⟩).map
                  ((recComp w').1.prog.eval FreeSemigroup.of)).map
                  (FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)) := by
              dsimp only [L]; rw [List.map_map, List.map_map]
              apply List.map_congr_left; intro t _
              dsimp only [Function.comp_apply, liftRec, P]
              rw [PrepProgram.eval_appendRight P_top famRec.prog]
              exact (famRec.eval_idx w' t).trans
                (eval_mapInput_free Subtype.val (recComp w').1.prog t)
            rw [listProd_congr hm _ (map_ne_nil _ hne_p),
              listProd_map (FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)) hne_p,
              (recComp w').1.correct_free]
            exact mapInput_treeProd_subTree (pc w') ⟨u, hu_c⟩ ⟨v, hv_c⟩
          · have hdiff : u ∈ D.bnd ∨ v ∈ D.bnd ∨ D.compRoot u ≠ D.compRoot v := by tauto
            rcases D.treeProd_query_split u v hdiff with
              ⟨huB, hvB⟩ | ⟨huN, hvB, x, b, hx, hxp, hb, hprod⟩ |
              ⟨huB, hvN, b, y, hb, hy, hyp, hprod⟩ |
              ⟨huN, hvN, x, b₁, b₂, y, hx, hxp, hb₁, hb₂, hy, hyp, hprod⟩
            · obtain ⟨t, ht⟩ := hregBnd u v huB hvB
              exact ⟨[t], List.cons_ne_nil _ _, by simp, by simp [ht]⟩
            · obtain ⟨t₁, ht₁⟩ := hregExit u x huN hx hxp
              obtain ⟨t₂, ht₂⟩ := hregBnd b v hb hvB
              refine ⟨[t₁, t₂], List.cons_ne_nil _ _, by simp, ?_⟩
              simp only [List.map_cons, List.map_nil,
                listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _), listProd_singleton]
              rw [ht₁, ht₂, hprod]
            · obtain ⟨t₁, ht₁⟩ := hregBnd u b huB hb
              obtain ⟨t₂, ht₂⟩ := hregEntry v y hvN hy hyp
              refine ⟨[t₁, t₂], List.cons_ne_nil _ _, by simp, ?_⟩
              simp only [List.map_cons, List.map_nil,
                listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _), listProd_singleton]
              rw [ht₁, ht₂, hprod]
            · obtain ⟨t₁, ht₁⟩ := hregExit u x huN hx hxp
              obtain ⟨t₂, ht₂⟩ := hregBnd b₁ b₂ hb₁ hb₂
              obtain ⟨t₃, ht₃⟩ := hregEntry v y hvN hy hyp
              refine ⟨[t₁, t₂, t₃], List.cons_ne_nil _ _, by simp, ?_⟩
              simp only [List.map_cons, List.map_nil,
                listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _), listProd_singleton]
              rw [ht₁, ht₂, ht₃, hprod, mul_assoc]
        have hsum_comp : ∑ w : {x // x ∈ compRoots}, (D.compFinset w.1).card ≤ N := by
          have hdisj : (compRoots : Set V).PairwiseDisjoint D.compFinset := by
            intro a _ b _ hab
            rw [Function.onFun, Finset.disjoint_left]
            intro x hxa hxb
            exact hab ((D.mem_compFinset_eq_iff.mp hxa).2.symm.trans
              (D.mem_compFinset_eq_iff.mp hxb).2)
          have hle : (compRoots.biUnion D.compFinset).card ≤ Fintype.card V :=
            Finset.card_le_univ _
          rw [Finset.card_biUnion hdisj, ← Finset.sum_coe_sort compRoots] at hle
          omega
        have hport_sz : P_port.size ≤ 8 * N := by
          have hfam_le (f : {x // x ∈ compRoots} → PrepProgram V)
              (hf : ∀ w, (f w).size ≤ 2 * (D.compFinset w.1).card) :
              (buildFamilyProg f).prog.size ≤ 2 * N := by
            rw [(buildFamilyProg f).size_eq]
            calc ∑ w, (f w).size ≤ ∑ w, 2 * (D.compFinset w.1).card :=
                  Finset.sum_le_sum fun w _ ↦ hf w
              _ = 2 * ∑ w : {x // x ∈ compRoots}, (D.compFinset w.1).card :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ 2 * N := Nat.mul_le_mul_left 2 hsum_comp
          have h1 : famFT.prog.size ≤ 2 * N := hfam_le _ fun w ↦ by
            simpa [PrepProgram.size_mapInput, Fintype.card_coe] using (fwdTop w).size_le
          have h2 : famRT.prog.size ≤ 2 * N := hfam_le _ fun w ↦ by
            simpa [PrepProgram.size_mapInput, Fintype.card_coe] using (revTop w).size_le
          have h3 : famFL.prog.size ≤ 2 * N := hfam_le _ fun w ↦ by
            simpa [PrepProgram.size_mapInput, Fintype.card_coe] using (fwdLow w).size_le
          have h4 : famRL.prog.size ≤ 2 * N := hfam_le _ fun w ↦ by
            simpa [PrepProgram.size_mapInput, Fintype.card_coe] using (revLow w).size_le
          change famFT.prog.size + famRT.prog.size + (famFL.prog.size + famRL.prog.size) ≤ 8 * N
          omega
        have hbnd_sq : 3 * D.bnd.card * D.bnd.card ≤ 30 * N := by
          have hb_le : D.bnd.card ≤ 2 * (N / s) + 1 := by
            have h1 := D.bnd_card_le; rw [hcard] at h1
            have h2 : N / (s + 1) ≤ N / s := Nat.div_le_div_left (by omega) (by omega)
            omega
          have hq_sq : (N / s) ^ 2 ≤ 2 * N := by
            have hsq1 : (N / s) ^ 2 * s ^ 2 ≤ N ^ 2 := by
              rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self N s) 2
            have hsq2 : N ^ 2 ≤ 2 * N * s ^ 2 := by nlinarith
            exact Nat.le_of_mul_le_mul_right (le_trans hsq1 hsq2) (by positivity)
          have hq_le : 4 * (N / s) ≤ N := by
            have := Nat.div_mul_le_self N s
            have := Nat.mul_le_mul_right (N / s) hs4
            linarith
          have hb2 : D.bnd.card * D.bnd.card ≤ 10 * N := by
            have hmul := Nat.mul_le_mul hb_le hb_le
            nlinarith
          nlinarith
        have hrec_sz : famRec.prog.size ≤ 120 * N * Nat.clog 2 (Nat.clog 2 N) := by
          rw [famRec.size_eq]
          calc ∑ w : {x // x ∈ compRoots}, (recComp w).1.prog.size
              ≤ ∑ w : {x // x ∈ compRoots},
                  120 * (D.compFinset w.1).card *
                    (Nat.clog 2 (Nat.clog 2 (D.compFinset w.1).card) + 1) :=
                Finset.sum_le_sum fun w _ ↦ (recComp w).2
            _ ≤ ∑ w : {x // x ∈ compRoots},
                  120 * (D.compFinset w.1).card * Nat.clog 2 (Nat.clog 2 N) := by
                apply Finset.sum_le_sum; intro w _
                exact Nat.mul_le_mul_left _ (clog_two_clog_two_pow_half hN_ge (hcomp_le w))
            _ = (∑ w : {x // x ∈ compRoots}, (D.compFinset w.1).card) *
                  (120 * Nat.clog 2 (Nat.clog 2 N)) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro w _; ring
            _ ≤ N * (120 * Nat.clog 2 (Nat.clog 2 N)) := Nat.mul_le_mul_right _ hsum_comp
            _ = 120 * N * Nat.clog 2 (Nat.clog 2 N) := by ring
        refine
          ⟨{ prog := P
             plan := fun u v ↦ (hplan_ex u v).choose
             plan_ne_nil := fun u v ↦ (hplan_ex u v).choose_spec.choose
             plan_length_le := fun u v ↦ (hplan_ex u v).choose_spec.choose_spec.1
             correct_free := fun u v ↦ (hplan_ex u v).choose_spec.choose_spec.2 },
           ?_⟩
        have hP_sz : P.size = P_top.size + famRec.prog.size := rfl
        have htop_sz : P_top.size ≤ P_port.size + 3 * D.bnd.card * D.bnd.card := by
          have h1 : P_top.size ≤ P_port.size + 3 * D.bnd.toList.length * D.bnd.card := bndRes.2.1
          rw [Finset.length_toList] at h1
          exact h1
        have h120 : 120 * N * (Nat.clog 2 (Nat.clog 2 N) + 1) =
            120 * N * Nat.clog 2 (Nat.clog 2 N) + 120 * N := by ring
        change P.size ≤ 120 * N * (Nat.clog 2 (Nat.clog 2 N) + 1)
        omega)

/-- 3-step general Tree Product scheme (`main.tex`, lines 978–980) on any finite tree `T`. -/
noncomputable def treeSchemeThree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) : TreeQueryScheme T hT 3 :=
  (treeSchemeThreeAux (Fintype.card V) V T hT rfl).1

/-- Preprocessing size bound for `treeSchemeThree`:
`prog.size ≤ 120 * |V| * (⌈log₂ ⌈log₂ |V|⌉⌉ + 1) = O(n log log n)`. -/
theorem treeSchemeThree_size_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (treeSchemeThree hT).prog.size ≤
      120 * Fintype.card V * (Nat.clog 2 (Nat.clog 2 (Fintype.card V)) + 1) :=
  (treeSchemeThreeAux (Fintype.card V) V T hT rfl).2

/-! ### Preliminary Linear-Size `O(log n)`-Step HLD Scheme (`main.tex`, lines 991–1048) -/

private theorem log_two_le_clog_two (n : ℕ) : Nat.log 2 n ≤ Nat.clog 2 n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    have h2 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans h1 h2)

/-- Preliminary linear-preprocessing Heavy-Light Decomposition ancestor Tree Product scheme
(`main.tex`, lines 991–1048): preprocessing size `≤ 5 * |V|` and query steps
`≤ 3 * ⌈log₂ |V|⌉ + 1 = O(log n)`. -/
noncomputable def ancTreeSchemeHLD {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    AncTreeQueryScheme T hT r (3 * Nat.clog 2 (Fintype.card V) + 1) := by
  classical
  let heads : Finset V := Finset.univ.filter fun h : V ↦ heavyHead hT r h = h
  let len (h : {x // x ∈ heads}) : ℕ := (heavyPathFinset hT r h.1).card
  let bal (h : {x // x ∈ heads}) := linearSchemeBalancedTree (len h)
  let pref (h : {x // x ∈ heads}) := prefixSuffixProg (len h)
  let famBal := buildFamilyProg (fun h : {x // x ∈ heads} ↦
    (bal h).prog.mapInput (heavyPathVert hT r h.1))
  let famPref := buildFamilyProg (fun h : {x // x ∈ heads} ↦
    (pref h).mapInput (heavyPathVert hT r h.1))
  let P := famBal.prog.append famPref.prog
  let liftBal (h : {x // x ∈ heads}) (t : Fin (bal h).prog.size) : Fin P.size :=
    PrepProgram.appendLeft (P := famBal.prog) (Q := famPref.prog) (famBal.idx h t)
  let liftPref (h : {x // x ∈ heads}) (t : Fin (pref h).size) : Fin P.size :=
    PrepProgram.appendRight (P := famBal.prog) (Q := famPref.prog) (famPref.idx h t)
  have hhead_mem : ∀ v : V, heavyHead hT r v ∈ heads := fun v ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, heavyHead_idem hT r v⟩
  have hevalBal : ∀ (h : {x // x ∈ heads}) (i j : Fin (len h)) (hij : i ≤ j),
      listProd ((((bal h).plan i j hij).map (liftBal h)).map (P.eval FreeSemigroup.of))
        (map_ne_nil _ (map_ne_nil _ ((bal h).plan_ne_nil i j hij))) =
        treeProd hT FreeSemigroup.of (heavyPathVert hT r h.1 i) (heavyPathVert hT r h.1 j) := by
    intro h i j hij
    have hne_p : ((bal h).plan i j hij).map ((bal h).prog.eval FreeSemigroup.of) ≠ [] :=
      map_ne_nil _ ((bal h).plan_ne_nil i j hij)
    have hm : (((bal h).plan i j hij).map (liftBal h)).map (P.eval FreeSemigroup.of) =
        (((bal h).plan i j hij).map ((bal h).prog.eval FreeSemigroup.of)).map
          (FreeSemigroup.lift (FreeSemigroup.of ∘ heavyPathVert hT r h.1)) := by
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro t _
      dsimp only [Function.comp_apply, liftBal, P]
      rw [PrepProgram.eval_appendLeft famBal.prog famPref.prog]
      exact (famBal.eval_idx h t).trans (eval_mapInput_free (heavyPathVert hT r h.1) (bal h).prog t)
    rw [listProd_congr hm _ (map_ne_nil _ hne_p),
      listProd_map (FreeSemigroup.lift (FreeSemigroup.of ∘ heavyPathVert hT r h.1)) hne_p,
      (bal h).correct_free i j hij]
    let g : FreeSemigroup (Fin (len h)) →ₙ* FreeSemigroup V :=
      FreeSemigroup.lift (FreeSemigroup.of ∘ heavyPathVert hT r h.1)
    have hg : (fun t ↦ FreeSemigroup.of (heavyPathVert hT r h.1 t)) = g ∘ FreeSemigroup.of := by
      funext t; simp [g]
    rw [← rangeProd_map g FreeSemigroup.of i j hij, ← hg]
    exact (heavyPath_treeProd_eq_rangeProd hT r h.1 FreeSemigroup.of hij).2.symm
  have hevalPref : ∀ (w : V),
      let h : {x // x ∈ heads} := ⟨heavyHead hT r w, hhead_mem w⟩
      P.eval FreeSemigroup.of (liftPref h (prefixIdx (heavyPathIdx hT r h.1 w rfl))) =
        treeProd hT FreeSemigroup.of (heavyHead hT r w) w := by
    intro w
    let h : {x // x ∈ heads} := ⟨heavyHead hT r w, hhead_mem w⟩
    dsimp only [liftPref, P]
    rw [PrepProgram.eval_appendRight famBal.prog famPref.prog]
    refine (famPref.eval_idx h (prefixIdx (heavyPathIdx hT r h.1 w rfl))).trans ?_
    rw [eval_mapInput_free, eval_prefixIdx FreeSemigroup.of (heavyPathIdx hT r h.1 w rfl)]
    let g : FreeSemigroup (Fin (len h)) →ₙ* FreeSemigroup V :=
      FreeSemigroup.lift (FreeSemigroup.of ∘ heavyPathVert hT r h.1)
    have hg : (fun t ↦ FreeSemigroup.of (heavyPathVert hT r h.1 t)) = g ∘ FreeSemigroup.of := by
      funext t; simp [g]
    rw [← rangeProd_map g FreeSemigroup.of, ← hg]
    have h0_lt : 0 < len h := Nat.zero_lt_of_lt (heavyPathIdx hT r h.1 w rfl).2
    have h0 : heavyPathVert hT r h.1 ⟨0, h0_lt⟩ = h.1 := by
      have hh0 := heavyHead_heavyPathVert hT r h.1 ⟨0, h0_lt⟩
      have hanc1 : hT.IsAncestor r h.1 (heavyPathVert hT r h.1 ⟨0, h0_lt⟩) := by
        have h' := heavyHead_isAncestor hT r (heavyPathVert hT r h.1 ⟨0, h0_lt⟩)
        rwa [hh0] at h'
      have hanc2 : hT.IsAncestor r (heavyPathVert hT r h.1 ⟨0, h0_lt⟩) h.1 := by
        have hih := heavyPathVert_heavyPathIdx hT r h.1 h.1 (heavyHead_idem hT r w)
        simpa [hih] using (heavyPath_treeProd_eq_rangeProd hT r h.1 FreeSemigroup.of
          (i := ⟨0, h0_lt⟩) (j := heavyPathIdx hT r h.1 h.1 (heavyHead_idem hT r w))
          (Nat.zero_le _)).1
      exact hT.isAncestor_antisymm hanc2 hanc1
    have hw_eq := heavyPathVert_heavyPathIdx hT r h.1 w rfl
    have htp := (heavyPath_treeProd_eq_rangeProd hT r h.1 FreeSemigroup.of
      (i := ⟨0, h0_lt⟩) (j := heavyPathIdx hT r h.1 w rfl) (Nat.zero_le _)).2
    rw [h0, hw_eq] at htp
    exact htp.symm
  let buildPlan (u v : V) (huv : hT.IsAncestor r u v) : List (Fin P.size) :=
    let hd := hldDecomp hT r u v huv
    let fe := hd.choose
    let tl := hd.choose_spec.choose
    have hfe_h : heavyHead hT r fe = heavyHead hT r u := hd.choose_spec.choose_spec.1
    have hfe_anc : hT.IsAncestor r u fe := hd.choose_spec.choose_spec.2.1
    let hu : {x // x ∈ heads} := ⟨heavyHead hT r u, hhead_mem u⟩
    let firstPart :=
      ((bal hu).plan (heavyPathIdx hT r hu.1 u rfl) (heavyPathIdx hT r hu.1 fe hfe_h)
        (heavyPathIdx_le_of_isAncestor hT rfl hfe_h hfe_anc)).map (liftBal hu)
    let tailPart := tl.map fun w ↦
      liftPref ⟨heavyHead hT r w, hhead_mem w⟩ (prefixIdx (heavyPathIdx hT r _ w rfl))
    firstPart ++ tailPart
  exact
    { prog := P
      plan := buildPlan
      plan_ne_nil := fun u v huv ↦ by
        dsimp only [buildPlan]
        exact List.append_ne_nil_of_left_ne_nil
          (map_ne_nil _ ((bal _).plan_ne_nil _ _ _)) _
      plan_length_le := fun u v huv ↦ by
        dsimp only [buildPlan]
        rw [List.length_append, List.length_map, List.length_map]
        let hu : {x // x ∈ heads} := ⟨heavyHead hT r u, hhead_mem u⟩
        set hd := hldDecomp hT r u v huv
        have h1 := (bal hu).plan_length_le (heavyPathIdx hT r hu.1 u rfl)
          (heavyPathIdx hT r hu.1 hd.choose hd.choose_spec.choose_spec.1)
          (heavyPathIdx_le_of_isAncestor hT rfl hd.choose_spec.choose_spec.1
            hd.choose_spec.choose_spec.2.1)
        have hclog_le : Nat.clog 2 (len hu) ≤ Nat.clog 2 (Fintype.card V) :=
          Nat.clog_mono_right 2 (Finset.card_le_univ _)
        dsimp only [hu] at h1 hclog_le
        have htl_le := hd.choose_spec.choose_spec.2.2.1
        have hlog_le := log_two_le_clog_two (Fintype.card V)
        omega
      correct_free := fun u v huv ↦ by
        set hd := hldDecomp hT r u v huv
        set fe := hd.choose
        set tl := hd.choose_spec.choose
        have hfe_h : heavyHead hT r fe = heavyHead hT r u := hd.choose_spec.choose_spec.1
        have hfe_anc : hT.IsAncestor r u fe := hd.choose_spec.choose_spec.2.1
        have hprod : treeProd hT FreeSemigroup.of u v =
            listProd (treeProd hT FreeSemigroup.of u fe ::
              tl.map fun w ↦ treeProd hT FreeSemigroup.of (heavyHead hT r w) w) (by simp) :=
          hd.choose_spec.choose_spec.2.2.2
        let hu : {x // x ∈ heads} := ⟨heavyHead hT r u, hhead_mem u⟩
        let firstPart :=
          ((bal hu).plan (heavyPathIdx hT r hu.1 u rfl) (heavyPathIdx hT r hu.1 fe hfe_h)
            (heavyPathIdx_le_of_isAncestor hT rfl hfe_h hfe_anc)).map (liftBal hu)
        let tailPart := tl.map fun w ↦
          liftPref ⟨heavyHead hT r w, hhead_mem w⟩ (prefixIdx (heavyPathIdx hT r _ w rfl))
        change listProd ((firstPart ++ tailPart).map (P.eval FreeSemigroup.of)) _ = _
        have hfirst_ne : firstPart.map (P.eval FreeSemigroup.of) ≠ [] :=
          map_ne_nil _ (map_ne_nil _ ((bal hu).plan_ne_nil _ _ _))
        have hfirst_val : listProd (firstPart.map (P.eval FreeSemigroup.of)) hfirst_ne =
            treeProd hT FreeSemigroup.of u fe := by
          have h := hevalBal hu (heavyPathIdx hT r hu.1 u rfl) (heavyPathIdx hT r hu.1 fe hfe_h)
            (heavyPathIdx_le_of_isAncestor hT rfl hfe_h hfe_anc)
          rw [heavyPathVert_heavyPathIdx hT r hu.1 u rfl,
            heavyPathVert_heavyPathIdx hT r hu.1 fe hfe_h] at h
          exact h
        have htail_map : tailPart.map (P.eval FreeSemigroup.of) =
            tl.map fun w ↦ treeProd hT FreeSemigroup.of (heavyHead hT r w) w := by
          dsimp only [tailPart]; rw [List.map_map]
          apply List.map_congr_left; intro w _
          exact hevalPref w
        cases htl : tl with
        | nil =>
          have htail_nil : tailPart = [] := by simp [tailPart, htl]
          have h1 : (firstPart ++ tailPart).map (P.eval FreeSemigroup.of) =
              firstPart.map (P.eval FreeSemigroup.of) := by simp [htail_nil]
          rw [listProd_congr h1 _ hfirst_ne, hfirst_val, hprod]
          simp [htl]
        | cons w₀ ws =>
          have htail_ne : tailPart.map (P.eval FreeSemigroup.of) ≠ [] := by
            simp [tailPart, htl]
          have hmap_app : (firstPart ++ tailPart).map (P.eval FreeSemigroup.of) =
              firstPart.map (P.eval FreeSemigroup.of) ++
                tailPart.map (P.eval FreeSemigroup.of) := List.map_append
          rw [listProd_congr hmap_app _ (by simp [hfirst_ne]),
            listProd_append hfirst_ne htail_ne, hfirst_val, hprod]
          rw [listProd_cons_of_ne_nil _ (by simp [htl])]
          congr 1
          exact listProd_congr htail_map htail_ne (by simp [htl]) }

/-- Linear preprocessing size bound for `ancTreeSchemeHLD`: `prog.size ≤ 5 * |V|`. -/
theorem ancTreeSchemeHLD_size_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    (ancTreeSchemeHLD hT r).prog.size ≤ 5 * Fintype.card V := by
  classical
  let heads : Finset V := Finset.univ.filter fun h : V ↦ heavyHead hT r h = h
  have hsum_len : ∑ h : {x // x ∈ heads}, (heavyPathFinset hT r h.1).card = Fintype.card V := by
    have hdisj : (heads : Set V).PairwiseDisjoint (heavyPathFinset hT r) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro v hva hvb
      exact hab (((mem_heavyPathFinset_iff hT).mp hva).symm.trans
        ((mem_heavyPathFinset_iff hT).mp hvb))
    have hunion : heads.biUnion (heavyPathFinset hT r) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, mem_heavyPathFinset_iff]
      exact ⟨heavyHead hT r v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heavyHead_idem hT r v⟩, rfl⟩
    rw [Finset.sum_coe_sort heads (fun h ↦ (heavyPathFinset hT r h).card),
      ← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
  let famBal := buildFamilyProg (fun h : {x // x ∈ heads} ↦
    (linearSchemeBalancedTree (heavyPathFinset hT r h.1).card).prog.mapInput
      (heavyPathVert hT r h.1))
  let famPref := buildFamilyProg (fun h : {x // x ∈ heads} ↦
    (prefixSuffixProg (heavyPathFinset hT r h.1).card).mapInput (heavyPathVert hT r h.1))
  change famBal.prog.size + famPref.prog.size ≤ 5 * Fintype.card V
  rw [famBal.size_eq, famPref.size_eq, ← Finset.sum_add_distrib]
  calc ∑ h : {x // x ∈ heads},
        ((linearSchemeBalancedTree (heavyPathFinset hT r h.1).card).prog.size +
          (prefixSuffixProg (heavyPathFinset hT r h.1).card).size)
      ≤ ∑ h : {x // x ∈ heads}, (5 * (heavyPathFinset hT r h.1).card) := by
        apply Finset.sum_le_sum; intro h _
        have h1 := (linearSchemeBalancedTree_size_le (heavyPathFinset hT r h.1).card).trans
          (Nat.sub_le _ _)
        have h2 : (prefixSuffixProg (heavyPathFinset hT r h.1).card).size =
            3 * (heavyPathFinset hT r h.1).card := rfl
        omega
    _ = 5 * ∑ h : {x // x ∈ heads}, (heavyPathFinset hT r h.1).card := (Finset.mul_sum _ _ _).symm
    _ = 5 * Fintype.card V := by rw [hsum_len]

/-- Preliminary linear-preprocessing general Tree Product scheme (`main.tex`, lines 991–1048):
size `≤ 10 * |V|`, query steps `≤ 6 * ⌈log₂ |V|⌉ + 2 = O(log n)`. -/
noncomputable def treeSchemeHLD {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    TreeQueryScheme T hT (2 * (3 * Nat.clog 2 (Fintype.card V) + 1)) :=
  treeScheme_of_ancScheme (ancTreeSchemeHLD hT r)

theorem treeSchemeHLD_size_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (treeSchemeHLD hT r).prog.size ≤ 10 * Fintype.card V := by
  rw [treeSchemeHLD, treeScheme_of_ancScheme_size]
  have := ancTreeSchemeHLD_size_le hT r
  omega

end Papers.arxiv_2406_06321
