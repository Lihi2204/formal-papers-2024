module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10194.WeightReduction
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Walk-Based Graph Embedding of Wire Codes (Section 2.6)

This module formalizes the general walk-based embedding `WalkWireEmbedding C G` of the
trivalent-resolved Tanner graph of an input stabilizer code `C` into an arbitrary simple graph `G`,
reused across Sections 2.2, 2.3, 2.4, and 2.6 of the paper.

## Main definitions

* `Papers.arxiv_2410_10194.WalkWireEmbedding`: placement of data qubits, copy-branch endpoints,
  and trivalent spine check nodes on vertices of `G`, together with `G.Walk`s routing every copy
  edge, spine edge, and port edge.
* `Papers.arxiv_2410_10194.WalkWireEmbedding.toWireCodeSpec`: induced `WireCodeSpec C`.
* `Papers.arxiv_2410_10194.WalkWireEmbedding.qubitLoc`: vertex map `WireQubit → V`.

## Main results

* `Papers.arxiv_2410_10194.WalkWireEmbedding.hasMaxWeight_three`,
  `Papers.arxiv_2410_10194.WalkWireEmbedding.hasMaxMultiQubitDegree_three`: check weight $\le 3$
  and multi-qubit degree $\le 3$.
* `Papers.arxiv_2410_10194.WalkWireEmbedding.adj_of_mem_support`: every gauge check (including
  3-body checks, via the rooted-tree anchor vertex) is strictly local on `G`.
* `Papers.arxiv_2410_10194.WalkWireEmbedding.card_wireQubit_le`:
  $n_{\mathrm{wire}} \le n + 3 \ell_{\max} \delta n$.
* `Papers.arxiv_2410_10194.WalkWireEmbedding.card_qubitLoc_eq_le`: vertex-occupancy bound in
  terms of walk support multiplicities.
* `Papers.arxiv_2410_10194.wire_code_graph_embedding`: Section 2.6 graph-embedding theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 2.6
(lines 829–865).
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

section GraphEmbedding

variable {ι κ V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A walk-based embedding of the trivalent-resolved Tanner graph of `C` into a graph `G`:
places every data qubit, every degree-reduced copy endpoint, and every trivalent spine check node
on vertices of `G`, and routes every copy edge, spine edge, and port edge along a `G.Walk`. -/
structure WalkWireEmbedding (C : PresentedStabilizerCode ι κ) (G : SimpleGraph V) where
  /-- Vertex of `G` hosting data qubit `q`. -/
  locData : ι → V
  /-- Vertex of `G` hosting the `j`-th degree-reduced copy endpoint of `(q, p)`. -/
  locCopy : ∀ (q : ι) (p : NonTrivPauli), Fin (C.qubitPauliDegree q p) → V
  /-- Vertex of `G` hosting the `v`-th trivalent spine check node of stabilizer check `s`. -/
  locSpine : ∀ (s : κ), Fin ((pathTree ((C.check s).weight - 3)).numAnc + 1) → V
  /-- Walk in `G` routing the `j`-th copy edge on `(q, p)` to `locCopy q p j`. -/
  copyWalk : ∀ (q : ι) (p : NonTrivPauli) (j : Fin (C.qubitPauliDegree q p)),
    G.Walk (if _hj : j.val = 0 then locData q else locCopy q p ⟨j.val - 1, by omega⟩)
      (locCopy q p j)
  /-- Walk in `G` routing spine edge `e` of check `s` from `parent e.succ` to `e.succ`. -/
  spineWalk : ∀ (s : κ) (e : Fin (pathTree ((C.check s).weight - 3)).numAnc),
    G.Walk (locSpine s ((pathTree ((C.check s).weight - 3)).parent e.succ))
      (locSpine s e.succ)
  /-- Walk in `G` routing the port `(s, q)` from its spine node to its copy endpoint. -/
  portWalk : ∀ (s : κ) (q : ι) (p : NonTrivPauli) (hp : C.pauliAt q s = some p),
    let hsup : q ∈ (C.check s).support := C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)
    G.Walk (locSpine s (trivPortNode (C.check s).weight (checkSuppEquiv C s ⟨q, hsup⟩)))
      (locCopy q p (pauliCheckEquiv C q p ⟨s, hp⟩))

namespace WalkWireEmbedding

variable {C : PresentedStabilizerCode ι κ} {G : SimpleGraph V}

/-- Number of wire copy qubits allocated to the `j`-th copy step of `(q, p)`:
`max 1 (copyWalk q p j).length`. -/
def copyStepLen (emb : WalkWireEmbedding C G) (q : ι) (p : NonTrivPauli)
    (j : Fin (C.qubitPauliDegree q p)) : ℕ :=
  max 1 (emb.copyWalk q p j).length

/-- Number of spine ancilla qubits allocated to spine edge `e` of check `s`:
`max 1 (spineWalk s e).length`. -/
def spineStepLen (emb : WalkWireEmbedding C G) (s : κ)
    (e : Fin (pathTree ((C.check s).weight - 3)).numAnc) : ℕ :=
  max 1 (emb.spineWalk s e).length

/-- Length of the port walk for the `r`-th qubit in `(C.check s).support`. -/
def portSpokeLen (emb : WalkWireEmbedding C G) (s : κ) (r : Fin (C.check s).weight) : ℕ :=
  let qh := (checkSuppEquiv C s).symm r
  let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
  (emb.portWalk s qh.1 hex.choose hex.choose_spec).length

/-- Subdivided spine path tree for check `s`. -/
@[expose] def subSpineTree (emb : WalkWireEmbedding C G) (s : κ) : CheckTree :=
  pathTree (∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc, emb.spineStepLen s e)

/-- Image of base spine node `k : Fin ((pathTree ((C.check s).weight - 3)).numAnc + 1)` inside
`subSpineTree`. -/
def subSpineNode (emb : WalkWireEmbedding C G) (s : κ)
    (k : Fin ((pathTree ((C.check s).weight - 3)).numAnc + 1)) :
    Fin ((emb.subSpineTree s).numAnc + 1) :=
  ⟨prefixOffset (emb.spineStepLen s) k.val, by
    have hnum := numAnc_pathTree ((C.check s).weight - 3)
    have hle : prefixOffset (emb.spineStepLen s) k.val ≤
        prefixOffset (emb.spineStepLen s) (pathTree ((C.check s).weight - 3)).numAnc :=
      prefixOffset_mono _ (by omega)
    rw [prefixOffset_self] at hle
    have hsub := numAnc_pathTree (∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
      emb.spineStepLen s e)
    change _ < (pathTree _).numAnc + 1
    omega⟩

theorem subSpineNode_injective (emb : WalkWireEmbedding C G) (s : κ) :
    Function.Injective (emb.subSpineNode s) := by
  intro a b hab
  have hval : prefixOffset (emb.spineStepLen s) a.val =
      prefixOffset (emb.spineStepLen s) b.val := congrArg Fin.val hab
  by_contra hne
  have hlt_or : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
  rcases hlt_or with hlt | hlt
  · let e : Fin (pathTree ((C.check s).weight - 3)).numAnc := ⟨a.val, by omega⟩
    have h1 : prefixOffset (emb.spineStepLen s) (e.val + 1) ≤
        prefixOffset (emb.spineStepLen s) b.val := prefixOffset_mono _ hlt
    rw [prefixOffset_succ] at h1
    have hpos : 1 ≤ emb.spineStepLen s e := le_max_left _ _
    have he_val : e.val = a.val := rfl
    rw [he_val] at h1
    omega
  · let e : Fin (pathTree ((C.check s).weight - 3)).numAnc := ⟨b.val, by omega⟩
    have h1 : prefixOffset (emb.spineStepLen s) (e.val + 1) ≤
        prefixOffset (emb.spineStepLen s) a.val := prefixOffset_mono _ hlt
    rw [prefixOffset_succ] at h1
    have hpos : 1 ≤ emb.spineStepLen s e := le_max_left _ _
    have he_val : e.val = b.val := rfl
    rw [he_val] at h1
    omega

/-- Edge-subdivided check tree for check `s`: subdivided spine with port spokes attached. -/
@[expose] def checkTree (emb : WalkWireEmbedding C G) (s : κ) : CheckTree :=
  attachSpokes (emb.subSpineTree s) (C.check s).weight
    (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
    (emb.portSpokeLen s)

/-- The wire code specification induced by `emb : WalkWireEmbedding C G`. -/
@[expose] def toWireCodeSpec (emb : WalkWireEmbedding C G) : WireCodeSpec C where
  copyLen q p := ∑ j : Fin (C.qubitPauliDegree q p), emb.copyStepLen q p j
  attachIdx s q p h :=
    let j := pauliCheckEquiv C q p ⟨s, h⟩
    prefixEquiv (emb.copyStepLen q p) ⟨j, ⟨emb.copyStepLen q p j - 1, by
      have : 1 ≤ emb.copyStepLen q p j := le_max_left _ _; omega⟩⟩
  tree s := emb.checkTree s
  portNode s q h :=
    spokeTip (emb.subSpineTree s)
      (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
      (emb.portSpokeLen s)
      (checkSuppEquiv C s ⟨q, h⟩)

/-- Vertex placement `qubitLoc : WireQubit emb.toWireCodeSpec → V` placing every wire qubit
on `G`. -/
def qubitLoc (emb : WalkWireEmbedding C G) : WireQubit emb.toWireCodeSpec → V
  | .data q => emb.locData q
  | .copy q p i =>
    let jt := (prefixEquiv (emb.copyStepLen q p)).symm i
    let w := emb.copyWalk q p jt.1
    w.getVert (min (jt.2.val + 1) w.length)
  | .anc s e =>
    let spineN := (emb.subSpineTree s).numAnc
    if h : e.val < spineN then
      let et := (prefixEquiv (emb.spineStepLen s)).symm ⟨e.val, h⟩
      (emb.spineWalk s et.1).getVert et.2.val
    else
      let rt := (prefixEquiv (emb.portSpokeLen s)).symm ⟨e.val - spineN, by
        have := e.isLt
        have htr : (emb.checkTree s).numAnc =
            spineN + ∑ r : Fin (C.check s).weight, emb.portSpokeLen s r := rfl
        change e.val < (emb.checkTree s).numAnc at this
        omega⟩
      let qh := (checkSuppEquiv C s).symm rt.1
      let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
      (emb.portWalk s qh.1 hex.choose hex.choose_spec).getVert rt.2.val

private lemma qubitLoc_copy_prefix (emb : WalkWireEmbedding C G) (q : ι) (p : NonTrivPauli)
    (j : Fin (C.qubitPauliDegree q p)) (t : Fin (emb.copyStepLen q p j))
    (i : Fin (emb.toWireCodeSpec.copyLen q p))
    (hi : i.val = (prefixEquiv (emb.copyStepLen q p) ⟨j, t⟩).val) :
    emb.qubitLoc (.copy q p i) =
      (emb.copyWalk q p j).getVert (min (t.val + 1) (emb.copyWalk q p j).length) := by
  let i' : Fin (∑ r, emb.copyStepLen q p r) := ⟨i.val, i.isLt⟩
  have hi' : (prefixEquiv (emb.copyStepLen q p)).symm i' = ⟨j, t⟩ := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hi
  change (emb.copyWalk q p ((prefixEquiv (emb.copyStepLen q p)).symm i').1).getVert
    (min (((prefixEquiv (emb.copyStepLen q p)).symm i').2.val + 1)
      (emb.copyWalk q p ((prefixEquiv (emb.copyStepLen q p)).symm i').1).length) = _
  rw [hi']

private lemma qubitLoc_anc_spine (emb : WalkWireEmbedding C G) (s : κ)
    (e : Fin (emb.toWireCodeSpec.tree s).numAnc)
    (r : Fin (pathTree ((C.check s).weight - 3)).numAnc) (t : Fin (emb.spineStepLen s r))
    (he : e.val = (prefixEquiv (emb.spineStepLen s) ⟨r, t⟩).val) :
    emb.qubitLoc (.anc s e) = (emb.spineWalk s r).getVert t.val := by
  have hlt : e.val < (emb.subSpineTree s).numAnc := by
    rw [he]; exact (prefixEquiv (emb.spineStepLen s) ⟨r, t⟩).isLt
  have hpre : (prefixEquiv (emb.spineStepLen s)).symm ⟨e.val, hlt⟩ = ⟨r, t⟩ := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext he
  simp only [qubitLoc, hlt, ↓reduceDIte]
  exact congrArg (fun x ↦ (emb.spineWalk s x.1).getVert x.2.val) hpre

private lemma qubitLoc_anc_spoke (emb : WalkWireEmbedding C G) (s : κ)
    (e : Fin (emb.toWireCodeSpec.tree s).numAnc)
    (r : Fin (C.check s).weight) (t : Fin (emb.portSpokeLen s r))
    (he : e.val = (emb.subSpineTree s).numAnc + (prefixEquiv (emb.portSpokeLen s) ⟨r, t⟩).val) :
    emb.qubitLoc (.anc s e) =
      let qh := (checkSuppEquiv C s).symm r
      let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
      (emb.portWalk s qh.1 hex.choose hex.choose_spec).getVert t.val := by
  have hnot : ¬ (e.val < (emb.subSpineTree s).numAnc) := by omega
  have hlt : e.val - (emb.subSpineTree s).numAnc < ∑ r', emb.portSpokeLen s r' := by
    have := (prefixEquiv (emb.portSpokeLen s) ⟨r, t⟩).isLt; omega
  have hpre : (prefixEquiv (emb.portSpokeLen s)).symm
      ⟨e.val - (emb.subSpineTree s).numAnc, hlt⟩ = ⟨r, t⟩ := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by dsimp only; omega)
  change (if h : e.val < (emb.subSpineTree s).numAnc then _ else
      let rt := (prefixEquiv (emb.portSpokeLen s)).symm
        ⟨e.val - (emb.subSpineTree s).numAnc, _⟩
      let qh := (checkSuppEquiv C s).symm rt.1
      let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
      (emb.portWalk s qh.1 hex.choose hex.choose_spec).getVert rt.2.val) = _
  rw [dite_eq_right_of_eq_false (eq_false hnot)]
  dsimp only
  rw [hpre]

theorem attachInjective (emb : WalkWireEmbedding C G) : emb.toWireCodeSpec.AttachInjective := by
  rw [WireCodeSpec.attachInjective_iff]
  intro q p s₁ s₂ h₁ h₂ heq
  have hsig := (prefixEquiv (emb.copyStepLen q p)).injective heq
  have hj := congrArg Sigma.fst hsig
  exact congrArg Subtype.val ((pauliCheckEquiv C q p).injective hj)

theorem hasMaxMultiQubitDegree_three [DecidableEq κ] (emb : WalkWireEmbedding C G) :
    emb.toWireCodeSpec.toPresentedSubsystemCode.HasMaxMultiQubitDegree 3 :=
  emb.toWireCodeSpec.hasMaxMultiQubitDegree_three emb.attachInjective

theorem hasMaxWeight_three [DecidableEq κ] (emb : WalkWireEmbedding C G) :
    emb.toWireCodeSpec.toPresentedSubsystemCode.HasMaxWeight 3 := by
  refine emb.toWireCodeSpec.hasMaxWeight_three fun s v ↦ ?_
  let v' : Fin ((attachSpokes (emb.subSpineTree s) (C.check s).weight
      (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
      (emb.portSpokeLen s)).numAnc + 1) := v
  change emb.toWireCodeSpec.portDeg s v +
    (attachSpokes (emb.subSpineTree s) (C.check s).weight
      (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
      (emb.portSpokeLen s)).edgeDeg v' ≤ 3
  have hport_eq : emb.toWireCodeSpec.portDeg s v =
      (Finset.univ.filter fun r : Fin (C.check s).weight ↦
        spokeTip (emb.subSpineTree s)
          (fun r' ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r'))
          (emb.portSpokeLen s) r = v').card := by
    rw [WireCodeSpec.portDeg_eq]
    refine Finset.card_bij
      (fun q hq ↦ checkSuppEquiv C s ⟨q, (Finset.mem_filter.mp hq).2.1⟩) ?_ ?_ ?_
    · intro q hq
      obtain ⟨_, hv⟩ := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · intro q₁ _ q₂ _ h; exact congrArg Subtype.val ((checkSuppEquiv C s).injective h)
    · intro r hr
      let qh := (checkSuppEquiv C s).symm r
      refine ⟨qh.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, qh.2, ?_⟩,
        Equiv.apply_symm_apply _ _⟩
      change spokeTip _ _ _ (checkSuppEquiv C s qh) = v'
      rw [Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hr).2
  rw [hport_eq]
  refine card_spokeTip_add_edgeDeg_le_three (emb.subSpineTree s)
    (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r)) (emb.portSpokeLen s) ?_ v'
  intro u
  by_cases hu : ∃ k : Fin ((pathTree ((C.check s).weight - 3)).numAnc + 1),
      emb.subSpineNode s k = u
  · obtain ⟨k, rfl⟩ := hu
    have hfilt : (Finset.univ.filter fun r : Fin (C.check s).weight ↦
        emb.subSpineNode s (trivPortNode (C.check s).weight r) = emb.subSpineNode s k) =
        Finset.univ.filter fun r : Fin (C.check s).weight ↦
          trivPortNode (C.check s).weight r = k := by
      ext r; simp [(emb.subSpineNode_injective s).eq_iff]
    rw [hfilt]
    have hed_le : (emb.subSpineTree s).edgeDeg (emb.subSpineNode s k) ≤
        (pathTree ((C.check s).weight - 3)).edgeDeg k := by
      have hnum_b := numAnc_pathTree ((C.check s).weight - 3)
      by_cases hm0 : (C.check s).weight - 3 = 0
      · have htot0 : (emb.subSpineTree s).numAnc = 0 := by
          dsimp [subSpineTree]; rw [numAnc_pathTree]
          exact Finset.sum_eq_zero fun e _ ↦ by have := e.isLt; omega
        rw [CheckTree.edgeDeg_eq]
        have : (Finset.univ.filter fun e : Fin (emb.subSpineTree s).numAnc ↦
            (emb.subSpineTree s).incident (emb.subSpineNode s k) e) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun e _ ↦ by have := e.isLt; omega
        rw [this, Finset.card_empty]; exact Nat.zero_le _
      · by_cases hk_end : k.val = 0 ∨ k.val = (C.check s).weight - 3
        · have hu_end : (emb.subSpineNode s k).val = 0 ∨
              (emb.subSpineNode s k).val = (emb.subSpineTree s).numAnc := by
            rcases hk_end with hk0 | hkm
            · left; simp [subSpineNode, hk0, prefixOffset_zero]
            · right
              have hk_eq : k.val = (pathTree ((C.check s).weight - 3)).numAnc := by omega
              dsimp only [subSpineNode, subSpineTree]
              rw [hk_eq, prefixOffset_self]
              exact (numAnc_pathTree _).symm
          have hle1 : (emb.subSpineTree s).edgeDeg (emb.subSpineNode s k) ≤ 1 :=
            edgeDeg_pathTree_le_one_of_endpoint _ hu_end
          have hge1 : 1 ≤ (pathTree ((C.check s).weight - 3)).edgeDeg k := by
            rw [CheckTree.edgeDeg_eq]
            rcases hk_end with hk0 | hkm
            · refine Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (CheckTree.incident_iff ..).mpr (Or.inr (Fin.ext (by
                  rw [parent_pathTree_val]; simp [hk0])))⟩⟩
            · refine Finset.card_pos.mpr ⟨⟨(C.check s).weight - 3 - 1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (CheckTree.incident_iff ..).mpr (Or.inl (Fin.ext (by simp [hkm]; omega)))⟩⟩
          omega
        · have hle2 : (emb.subSpineTree s).edgeDeg (emb.subSpineNode s k) ≤ 2 :=
            edgeDeg_pathTree_le_two _ _
          have hge2 : 2 ≤ (pathTree ((C.check s).weight - 3)).edgeDeg k := by
            rw [CheckTree.edgeDeg_eq]
            let e₁ : Fin (pathTree ((C.check s).weight - 3)).numAnc := ⟨k.val - 1, by omega⟩
            let e₂ : Fin (pathTree ((C.check s).weight - 3)).numAnc := ⟨k.val, by omega⟩
            have hne : e₁ ≠ e₂ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [e₁, e₂] at this; omega
            have hsub : ({e₁, e₂} : Finset _) ⊆
                Finset.univ.filter fun e : Fin (pathTree ((C.check s).weight - 3)).numAnc ↦
                  (pathTree ((C.check s).weight - 3)).incident k e := by
              intro e he
              rw [Finset.mem_insert, Finset.mem_singleton] at he
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (CheckTree.incident_iff ..).mpr ?_⟩
              rcases he with rfl | rfl
              · left; ext; dsimp [e₁]; omega
              · right; ext; rw [parent_pathTree_val]; simp [e₂]
            calc 2 = ({e₁, e₂} : Finset _).card := (Finset.card_pair hne).symm
              _ ≤ _ := Finset.card_le_card hsub
          omega
    exact (Nat.add_le_add_left hed_le _).trans
      (card_trivPortNode_add_edgeDeg_le_three (C.check s).weight k)
  · have hemp : (Finset.univ.filter fun r : Fin (C.check s).weight ↦
        emb.subSpineNode s (trivPortNode (C.check s).weight r) = u) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ h ↦ hu ⟨_, h⟩
    rw [hemp, Finset.card_empty, zero_add]
    exact (edgeDeg_pathTree_le_two _ u).trans (by omega)

private lemma portWalk_length_congr (emb : WalkWireEmbedding C G) (s : κ) {q₁ q₂ : ι}
    {p₁ p₂ : NonTrivPauli} (h₁ : C.pauliAt q₁ s = some p₁) (h₂ : C.pauliAt q₂ s = some p₂)
    (hq : q₁ = q₂) (hp : p₁ = p₂) :
    (emb.portWalk s q₁ p₁ h₁).length = (emb.portWalk s q₂ p₂ h₂).length := by
  subst hq; subst hp; rfl

private lemma locCopy_congr (emb : WalkWireEmbedding C G) (s : κ) {q₁ q₂ : ι}
    {p₁ p₂ : NonTrivPauli} (h₁ : C.pauliAt q₁ s = some p₁) (h₂ : C.pauliAt q₂ s = some p₂)
    (hq : q₁ = q₂) (hp : p₁ = p₂) :
    emb.locCopy q₁ p₁ (pauliCheckEquiv C q₁ p₁ ⟨s, h₁⟩) =
      emb.locCopy q₂ p₂ (pauliCheckEquiv C q₂ p₂ ⟨s, h₂⟩) := by
  subst hq; subst hp; rfl

/-- Every check of `emb.toWireCodeSpec` is local on `G`: any two qubits in its support occupy the
same vertex or adjacent vertices of `G`. -/
theorem adj_of_mem_support [DecidableEq κ] (emb : WalkWireEmbedding C G)
    (g : WireCheck emb.toWireCodeSpec)
    {r₁ r₂ : WireQubit emb.toWireCodeSpec}
    (hr₁ : r₁ ∈ (emb.toWireCodeSpec.toPresentedSubsystemCode.check g).support)
    (hr₂ : r₂ ∈ (emb.toWireCodeSpec.toPresentedSubsystemCode.check g).support) :
    emb.qubitLoc r₁ = emb.qubitLoc r₂ ∨ G.Adj (emb.qubitLoc r₁) (emb.qubitLoc r₂) := by
  rw [WireCodeSpec.check_toPresentedSubsystemCode] at hr₁ hr₂
  cases g with
  | singleCopy q p i =>
    rw [WireCodeSpec.wireCheckOp_singleCopy, NonTrivPauli.support_singleOp,
      Finset.mem_singleton] at hr₁ hr₂
    subst hr₁; subst hr₂; exact Or.inl rfl
  | singleAnc s e =>
    rw [WireCodeSpec.wireCheckOp_singleAnc, NonTrivPauli.support_singleOp,
      Finset.mem_singleton] at hr₁ hr₂
    subst hr₁; subst hr₂; exact Or.inl rfl
  | copyCheck q p j =>
    rw [WireCodeSpec.wireCheckOp_copyCheck] at hr₁ hr₂
    by_cases h12 : r₁ = r₂
    · subst h12; exact Or.inl rfl
    · have hpair_adj : ∀ j : Fin (emb.toWireCodeSpec.copyLen q p),
          let rA : WireQubit emb.toWireCodeSpec :=
            if hj : j.val = 0 then .data q else .copy q p ⟨j.val - 1, by omega⟩
          emb.qubitLoc rA = emb.qubitLoc (.copy q p j) ∨
            G.Adj (emb.qubitLoc rA) (emb.qubitLoc (.copy q p j)) := by
        intro j rA
        let jt := (prefixEquiv (emb.copyStepLen q p)).symm j
        have hj_eq : prefixEquiv (emb.copyStepLen q p) jt = j := Equiv.apply_symm_apply _ _
        have hj_val : j.val = prefixOffset (emb.copyStepLen q p) jt.1.val + jt.2.val := by
          rw [← prefixEquiv_apply_val]; exact (congrArg Fin.val hj_eq).symm
        let w := emb.copyWalk q p jt.1
        have hloc_j : emb.qubitLoc (.copy q p j) = w.getVert (min (jt.2.val + 1) w.length) := rfl
        rw [hloc_j]
        by_cases ht0 : jt.2.val = 0
        · -- Start of block `jt.1`: `rA` sits at `w.getVert 0`.
          have hloc_rA : emb.qubitLoc rA = w.getVert 0 := by
            rw [SimpleGraph.Walk.getVert_zero]
            by_cases hjt0 : jt.1.val = 0
            · have hj0 : j.val = 0 := by rw [hj_val, hjt0, prefixOffset_zero, ht0]
              simp only [rA, hj0, ↓reduceDIte, qubitLoc, hjt0]
            · have hjpos : j.val ≠ 0 := by
                let jPrev : Fin (C.qubitPauliDegree q p) := ⟨jt.1.val - 1, by omega⟩
                have h1 : prefixOffset (emb.copyStepLen q p) (jPrev.val + 1) ≤
                    prefixOffset (emb.copyStepLen q p) jt.1.val :=
                  prefixOffset_mono _ (by dsimp [jPrev]; omega)
                rw [prefixOffset_succ] at h1
                have hge1 : 1 ≤ emb.copyStepLen q p jPrev := le_max_left _ _
                omega
              let jPrev : Fin (C.qubitPauliDegree q p) := ⟨jt.1.val - 1, by omega⟩
              have hsucc : prefixOffset (emb.copyStepLen q p) jt.1.val =
                  prefixOffset (emb.copyStepLen q p) jPrev.val + emb.copyStepLen q p jPrev := by
                have h' : jPrev.val + 1 = jt.1.val := by dsimp [jPrev]; omega
                rw [← h', prefixOffset_succ]
              have hge1 : 1 ≤ emb.copyStepLen q p jPrev := le_max_left _ _
              have hjlt : j.val - 1 < emb.toWireCodeSpec.copyLen q p := by have := j.isLt; omega
              have hrA_eq : rA = .copy q p ⟨j.val - 1, hjlt⟩ := by
                simp only [rA, hjpos, ↓reduceDIte]
              rw [hrA_eq, emb.qubitLoc_copy_prefix q p jPrev
                ⟨emb.copyStepLen q p jPrev - 1, by omega⟩ ⟨j.val - 1, hjlt⟩ (by
                  rw [prefixEquiv_apply_val]; dsimp only; omega)]
              have hmin : min (emb.copyStepLen q p jPrev - 1 + 1)
                  (emb.copyWalk q p jPrev).length = (emb.copyWalk q p jPrev).length := by
                dsimp [copyStepLen]; omega
              rw [hmin, SimpleGraph.Walk.getVert_length]
              simp only [hjt0, ↓reduceDIte, jPrev]
          rw [hloc_rA]
          rcases Nat.eq_zero_or_pos w.length with hw0 | hwpos
          · left; rw [hw0]; simp
          · right
            have hmin : min (jt.2.val + 1) w.length = 1 := by omega
            rw [hmin]
            exact w.adj_getVert_succ hwpos
        · -- Interior of block `jt.1`: `rA` sits at `w.getVert jt.2.val`.
          have hjpos : j.val ≠ 0 := by omega
          have hloc_rA : emb.qubitLoc rA = w.getVert jt.2.val := by
            have hjlt : j.val - 1 < emb.toWireCodeSpec.copyLen q p := by have := j.isLt; omega
            have hrA_eq : rA = .copy q p ⟨j.val - 1, hjlt⟩ := by
              simp only [rA, hjpos, ↓reduceDIte]
            rw [hrA_eq, emb.qubitLoc_copy_prefix q p jt.1 ⟨jt.2.val - 1, by omega⟩
              ⟨j.val - 1, hjlt⟩ (by rw [prefixEquiv_apply_val]; dsimp only; omega)]
            have hlt : jt.2.val < w.length := by
              have h1 := jt.2.isLt; dsimp [copyStepLen, w] at h1 ⊢; omega
            have hmin : min (jt.2.val - 1 + 1) w.length = jt.2.val := by omega
            exact congrArg w.getVert hmin
          rw [hloc_rA]
          have hlt : jt.2.val < w.length := by
            have h1 := jt.2.isLt; dsimp [copyStepLen, w] at h1 ⊢; omega
          have hmin : min (jt.2.val + 1) w.length = jt.2.val + 1 := by omega
          rw [hmin]
          exact Or.inr (w.adj_getVert_succ hlt)
      by_cases hj0 : j.val = 0
      · rw [WireCodeSpec.support_copyCheckOp_zero _ _ _ _ hj0, Finset.mem_insert,
          Finset.mem_singleton] at hr₁ hr₂
        have h := hpair_adj j
        simp only [hj0, ↓reduceDIte] at h
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
        · exact Or.inl rfl
        · exact h
        · exact h.imp Eq.symm (fun ha ↦ ha.symm)
        · exact Or.inl rfl
      · rw [WireCodeSpec.support_copyCheckOp_pos _ _ _ _ hj0, Finset.mem_insert,
          Finset.mem_singleton] at hr₁ hr₂
        have h := hpair_adj j
        simp only [hj0, ↓reduceDIte] at h
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
        · exact Or.inl rfl
        · exact h
        · exact h.imp Eq.symm (fun ha ↦ ha.symm)
        · exact Or.inl rfl
  | ancCheck s v =>
    rw [WireCodeSpec.wireCheckOp_ancCheck, WireCodeSpec.mem_support_ancCheckOp_iff] at hr₁ hr₂
    let spineN := (emb.subSpineTree s).numAnc
    have hspN : spineN = ∑ r : Fin (pathTree ((C.check s).weight - 3)).numAnc,
        emb.spineStepLen s r := rfl
    have htrN : (emb.checkTree s).numAnc =
        spineN + ∑ r : Fin (C.check s).weight, emb.portSpokeLen s r := rfl
    have hv_lt : v.val < (emb.checkTree s).numAnc + 1 := v.isLt
    let nodeAnchor : V :=
      if hv : v.val ≤ spineN then
        if h0 : v.val = 0 then
          emb.locSpine s ⟨0, Nat.zero_lt_succ _⟩
        else
          let et := (prefixEquiv (emb.spineStepLen s)).symm ⟨v.val - 1, by omega⟩
          let w := emb.spineWalk s et.1
          if et.2.val + 1 = emb.spineStepLen s et.1 then
            emb.locSpine s et.1.succ
          else
            w.getVert (et.2.val + 1)
      else
        let rt := (prefixEquiv (emb.portSpokeLen s)).symm ⟨v.val - (spineN + 1), by omega⟩
        let qh := (checkSuppEquiv C s).symm rt.1
        let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
        (emb.portWalk s qh.1 hex.choose hex.choose_spec).getVert (rt.2.val + 1)
    have hanchor_sub : ∀ k : Fin ((pathTree ((C.check s).weight - 3)).numAnc + 1),
        v.val = (emb.subSpineNode s k).val → nodeAnchor = emb.locSpine s k := by
      intro k hk
      have hv_le : v.val ≤ spineN := by
        rw [hk]; simp only [subSpineNode, spineN, subSpineTree, numAnc_pathTree]
        have := prefixOffset_mono (emb.spineStepLen s)
          (show k.val ≤ (pathTree ((C.check s).weight - 3)).numAnc by omega)
        rwa [prefixOffset_self] at this
      simp only [nodeAnchor, hv_le, ↓reduceDIte]
      by_cases hk0 : k.val = 0
      · have hv0 : v.val = 0 := by rw [hk]; simp [subSpineNode, hk0, prefixOffset_zero]
        simp only [hv0, ↓reduceDIte]
        congr 1; exact Fin.ext hk0.symm
      · let e : Fin (pathTree ((C.check s).weight - 3)).numAnc := ⟨k.val - 1, by omega⟩
        have hsucc : prefixOffset (emb.spineStepLen s) k.val =
            prefixOffset (emb.spineStepLen s) e.val + emb.spineStepLen s e := by
          have h' : e.val + 1 = k.val := by dsimp [e]; omega
          rw [← h', prefixOffset_succ]
        have hpos_step : 1 ≤ emb.spineStepLen s e := le_max_left _ _
        have hv0 : v.val ≠ 0 := by rw [hk]; simp only [subSpineNode]; omega
        simp only [hv0, ↓reduceDIte]
        have hpre : (prefixEquiv (emb.spineStepLen s)).symm ⟨v.val - 1, by omega⟩ =
            ⟨e, ⟨emb.spineStepLen s e - 1, by omega⟩⟩ := by
          rw [Equiv.symm_apply_eq]; apply Fin.ext
          change v.val - 1 = (prefixEquiv (emb.spineStepLen s) _).val
          rw [prefixEquiv_apply_val, hk]; simp only [subSpineNode]; omega
        rw [hpre]
        have hlast : emb.spineStepLen s e - 1 + 1 = emb.spineStepLen s e := by omega
        dsimp only
        simp only [hlast, ↓reduceIte]
        congr 1; exact Fin.ext (by simp [e]; omega)
    have hloc_rel : ∀ r : WireQubit emb.toWireCodeSpec,
        ((∃ q p i, r = .copy q p i ∧ emb.toWireCodeSpec.isPortAt s v q p i) ∨
         (∃ e : Fin (emb.checkTree s).numAnc, r = .anc s e ∧ (emb.checkTree s).incident v e)) →
        emb.qubitLoc r = nodeAnchor ∨
          (∃ e : Fin (emb.checkTree s).numAnc, r = .anc s e ∧ v = e.succ ∧
            (emb.qubitLoc r = nodeAnchor ∨ G.Adj (emb.qubitLoc r) nodeAnchor)) := by
      intro r hr
      rcases hr with ⟨q, p, i, rfl, hpa⟩ | ⟨e, rfl, hinc⟩
      · -- Port copy qubit at `v`: sits at `nodeAnchor`.
        left
        obtain ⟨hp, hi, hv_tip⟩ := (emb.toWireCodeSpec.isPortAt_iff ..).mp hpa
        have hsup : q ∈ (C.check s).support := C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)
        let r_idx := checkSuppEquiv C s ⟨q, hsup⟩
        have hloc_copy : emb.qubitLoc (.copy q p i) =
            emb.locCopy q p (pauliCheckEquiv C q p ⟨s, hp⟩) := by
          have hge1 : 1 ≤ emb.copyStepLen q p (pauliCheckEquiv C q p ⟨s, hp⟩) := le_max_left _ _
          rw [emb.qubitLoc_copy_prefix q p (pauliCheckEquiv C q p ⟨s, hp⟩)
            ⟨emb.copyStepLen q p (pauliCheckEquiv C q p ⟨s, hp⟩) - 1, by omega⟩ i
            (by rw [← hi]; rfl)]
          have hmin : min (emb.copyStepLen q p (pauliCheckEquiv C q p ⟨s, hp⟩) - 1 + 1)
              (emb.copyWalk q p (pauliCheckEquiv C q p ⟨s, hp⟩)).length =
              (emb.copyWalk q p (pauliCheckEquiv C q p ⟨s, hp⟩)).length := by
            dsimp [copyStepLen]; omega
          rw [hmin, SimpleGraph.Walk.getVert_length]
        rw [hloc_copy]
        let qh := (checkSuppEquiv C s).symm r_idx
        have hqh_eq : qh = ⟨q, hsup⟩ := Equiv.symm_apply_apply _ _
        let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
        have hq1 : qh.1 = q := congrArg Subtype.val hqh_eq
        have hp1 : hex.choose = p := Option.some.inj (hex.choose_spec.symm.trans (hq1.symm ▸ hp))
        have hpw_len : emb.portSpokeLen s r_idx = (emb.portWalk s q p hp).length :=
          emb.portWalk_length_congr s hex.choose_spec hp hq1 hp1
        by_cases hlen0 : emb.portSpokeLen s r_idx = 0
        · have hv_sub : v.val =
              (emb.subSpineNode s (trivPortNode (C.check s).weight r_idx)).val := by
            rw [← hv_tip]
            exact spokeTip_of_eq_zero _ _ _ r_idx hlen0
          rw [hanchor_sub (trivPortNode (C.check s).weight r_idx) hv_sub]
          have hw0 : (emb.portWalk s q p hp).length = 0 := hpw_len.symm.trans hlen0
          exact (SimpleGraph.Walk.eq_of_length_eq_zero hw0).symm
        · have hv_eq : v = spokeNode (emb.subSpineTree s)
              (fun r' ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r'))
              (emb.portSpokeLen s) r_idx ⟨emb.portSpokeLen s r_idx - 1, by omega⟩ := by
            rw [← hv_tip]
            exact spokeTip_of_ne_zero _ _ _ r_idx hlen0
          have hv_gt : ¬ (v.val ≤ spineN) := by rw [hv_eq, spokeNode_val]; dsimp [spineN]; omega
          have hrt_symm : (prefixEquiv (emb.portSpokeLen s)).symm ⟨v.val - (spineN + 1), by omega⟩ =
              ⟨r_idx, ⟨emb.portSpokeLen s r_idx - 1, by omega⟩⟩ := by
            rw [Equiv.symm_apply_eq]; apply Fin.ext
            change v.val - (spineN + 1) = (prefixEquiv (emb.portSpokeLen s) _).val
            have hv_v : v.val = spineN + 1 +
                (prefixEquiv (emb.portSpokeLen s) ⟨r_idx, ⟨emb.portSpokeLen s r_idx - 1,
                  by omega⟩⟩).val := by
              rw [hv_eq, spokeNode_val]
            omega
          dsimp only [nodeAnchor]
          rw [dite_eq_right_of_eq_false (eq_false hv_gt), hrt_symm]
          have hlen_eq : emb.portSpokeLen s r_idx - 1 + 1 =
              (emb.portWalk s qh.1 hex.choose hex.choose_spec).length := by
            dsimp only [portSpokeLen, qh, hex] at hlen0 ⊢; omega
          rw [hlen_eq, SimpleGraph.Walk.getVert_length]
          exact (emb.locCopy_congr s hex.choose_spec hp hq1 hp1).symm
      · -- Ancilla edge `e` incident to `v`.
        rcases (CheckTree.incident_iff ..).mp hinc with hv_succ | hv_par
        · -- `v = e.succ`: unique parent edge of `v`.
          right
          refine ⟨e, rfl, hv_succ, ?_⟩
          by_cases he_sp : e.val < spineN
          · have hv_le : v.val ≤ spineN := by rw [hv_succ]; simp; omega
            have hv0 : v.val ≠ 0 := by rw [hv_succ]; simp
            let et := (prefixEquiv (emb.spineStepLen s)).symm ⟨e.val, by omega⟩
            have hloc_e : emb.qubitLoc (.anc s e) = (emb.spineWalk s et.1).getVert et.2.val := by
              simp only [qubitLoc, spineN, he_sp, ↓reduceDIte, et]
            have he_eq : (⟨v.val - 1, by omega⟩ :
                Fin (∑ r, emb.spineStepLen s r)) = ⟨e.val, by omega⟩ := by
              apply Fin.ext; change v.val - 1 = e.val; rw [hv_succ]; simp
            rw [hloc_e]
            dsimp only [nodeAnchor]
            rw [dite_eq_left_of_eq_true (eq_true hv_le), dite_eq_right_of_eq_false (eq_false hv0),
              he_eq]
            change (emb.spineWalk s et.1).getVert et.2.val =
              (if et.2.val + 1 = emb.spineStepLen s et.1 then emb.locSpine s et.1.succ
                else (emb.spineWalk s et.1).getVert (et.2.val + 1)) ∨
              G.Adj ((emb.spineWalk s et.1).getVert et.2.val)
                (if et.2.val + 1 = emb.spineStepLen s et.1 then emb.locSpine s et.1.succ
                  else (emb.spineWalk s et.1).getVert (et.2.val + 1))
            let w := emb.spineWalk s et.1
            by_cases hlast : et.2.val + 1 = emb.spineStepLen s et.1
            · simp only [hlast, ↓reduceIte]
              rcases Nat.eq_zero_or_pos w.length with hw0 | hwpos
              · left
                have hstep1 : emb.spineStepLen s et.1 = 1 := by simp [spineStepLen, w, hw0]
                have ht0 : et.2.val = w.length := by omega
                exact (congrArg w.getVert ht0).trans (SimpleGraph.Walk.getVert_length w)
              · right
                have hstep_eq : emb.spineStepLen s et.1 = w.length := by
                  rw [show emb.spineStepLen s et.1 = max 1 w.length from rfl]; omega
                have ht_eq : et.2.val + 1 = w.length := by omega
                have ha := w.adj_getVert_succ (by omega : et.2.val < w.length)
                rwa [ht_eq, SimpleGraph.Walk.getVert_length] at ha
            · simp only [hlast, ↓reduceIte]
              have hlt : et.2.val < w.length := by
                have := et.2.isLt; dsimp [spineStepLen, w] at this hlast ⊢; omega
              exact Or.inr (w.adj_getVert_succ hlt)
          · -- Spoke edge `e`: `v = e.succ`.
            have hv_gt : ¬ (v.val ≤ spineN) := by rw [hv_succ]; simp; omega
            have hidx_eq : (⟨v.val - (spineN + 1), by omega⟩ :
                Fin (∑ r : Fin (C.check s).weight, emb.portSpokeLen s r)) =
                ⟨e.val - spineN, by have := e.isLt; omega⟩ := by
              apply Fin.ext; change v.val - (spineN + 1) = e.val - spineN; rw [hv_succ]; simp
            let rt := (prefixEquiv (emb.portSpokeLen s)).symm
              ⟨e.val - spineN, by have := e.isLt; omega⟩
            have hrt_eq : prefixEquiv (emb.portSpokeLen s) rt =
                ⟨e.val - spineN, by have := e.isLt; omega⟩ := Equiv.apply_symm_apply _ _
            rw [emb.qubitLoc_anc_spoke s e rt.1 rt.2 (by rw [hrt_eq]; dsimp only; omega)]
            dsimp only [nodeAnchor]
            rw [dite_eq_right_of_eq_false (eq_false hv_gt), hidx_eq]
            exact Or.inr (SimpleGraph.Walk.adj_getVert_succ _ rt.2.isLt)
        · -- `v = parent e.succ`: child edge of `v`, sits at `nodeAnchor`.
          left
          by_cases he_sp : e.val < spineN
          · let et := (prefixEquiv (emb.spineStepLen s)).symm ⟨e.val, by omega⟩
            have het_eq : prefixEquiv (emb.spineStepLen s) et = ⟨e.val, by omega⟩ :=
              Equiv.apply_symm_apply _ _
            have hloc_e : emb.qubitLoc (.anc s e) = (emb.spineWalk s et.1).getVert et.2.val := by
              simp only [qubitLoc, spineN, he_sp, ↓reduceDIte, et]
            rw [hloc_e]
            have hv_val : v.val = e.val := by
              have hp := parent_attachSpokes_base (emb.subSpineTree s)
                (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
                (emb.portSpokeLen s) ⟨e.val + 1, by omega⟩
              have h1 : v.val = ((emb.subSpineTree s).parent ⟨e.val + 1, by omega⟩).val :=
                (congrArg Fin.val hv_par).trans ((congrArg
                  (fun x : Fin ((emb.checkTree s).numAnc + 1) ↦ ((emb.checkTree s).parent x).val)
                  (Fin.ext rfl : e.succ = ⟨(⟨e.val + 1, by omega⟩ :
                    Fin ((emb.subSpineTree s).numAnc + 1)).val, by omega⟩)).trans hp)
              dsimp only [subSpineTree] at h1
              rw [parent_pathTree_val] at h1
              simpa using h1
            have het_val : prefixOffset (emb.spineStepLen s) et.1.val + et.2.val = e.val := by
              have := congrArg Fin.val het_eq
              rwa [prefixEquiv_apply_val] at this
            by_cases ht0 : et.2.val = 0
            · rw [ht0, SimpleGraph.Walk.getVert_zero]
              have hpar_val : ((pathTree ((C.check s).weight - 3)).parent et.1.succ).val =
                  et.1.val := by rw [parent_pathTree_val]; simp
              have hv_sub : v.val =
                  (emb.subSpineNode s
                    ((pathTree ((C.check s).weight - 3)).parent et.1.succ)).val := by
                simp only [subSpineNode, hpar_val]; omega
              exact (hanchor_sub _ hv_sub).symm
            · have hv_le : v.val ≤ spineN := by omega
              have hv0 : v.val ≠ 0 := by omega
              have hpre : (prefixEquiv (emb.spineStepLen s)).symm ⟨v.val - 1, by omega⟩ =
                  ⟨et.1, ⟨et.2.val - 1, by omega⟩⟩ := by
                rw [Equiv.symm_apply_eq]; apply Fin.ext
                change v.val - 1 = (prefixEquiv (emb.spineStepLen s) _).val
                rw [prefixEquiv_apply_val]; dsimp only; omega
              dsimp only [nodeAnchor]
              rw [dite_eq_left_of_eq_true (eq_true hv_le), dite_eq_right_of_eq_false (eq_false hv0),
                hpre]
              have hnotlast : ¬ (et.2.val - 1 + 1 = emb.spineStepLen s et.1) := by
                have := et.2.isLt; omega
              dsimp only
              simp only [hnotlast, ↓reduceIte]
              congr 1; omega
          · -- Spoke edge `e`: `v = parent e.succ`.
            let idx : Fin (∑ r : Fin (C.check s).weight, emb.portSpokeLen s r) :=
              ⟨e.val - spineN, by have := e.isLt; omega⟩
            let rt := (prefixEquiv (emb.portSpokeLen s)).symm idx
            have hrt_eq : prefixEquiv (emb.portSpokeLen s) rt = idx := Equiv.apply_symm_apply _ _
            have hloc_e : emb.qubitLoc (.anc s e) =
                let qh := (checkSuppEquiv C s).symm rt.1
                let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
                (emb.portWalk s qh.1 hex.choose hex.choose_spec).getVert rt.2.val := by
              exact emb.qubitLoc_anc_spoke s e rt.1 rt.2 (by
                rw [hrt_eq]; dsimp only [idx, spineN]; omega)
            have he_succ : e.succ = spokeNode (emb.subSpineTree s)
                (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
                (emb.portSpokeLen s) rt.1 rt.2 := by
              ext; simp only [spokeNode_val, hrt_eq, idx, Fin.val_succ, spineN]; omega
            rw [he_succ] at hv_par
            rw [hloc_e]
            by_cases ht0 : rt.2.val = 0
            · have hpos : 0 < emb.portSpokeLen s rt.1 := by have := rt.2.isLt; omega
              have hrt2 : rt.2 = ⟨0, hpos⟩ := Fin.ext ht0
              rw [hrt2] at hv_par
              have hp := parent_attachSpokes_spoke_zero (emb.subSpineTree s)
                (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
                (emb.portSpokeLen s) rt.1 hpos
              have hv_sub : v.val =
                  (emb.subSpineNode s (trivPortNode (C.check s).weight rt.1)).val :=
                (congrArg Fin.val hv_par).trans hp
              rw [hanchor_sub _ hv_sub, ht0, SimpleGraph.Walk.getVert_zero]
              have hr_back : checkSuppEquiv C s ((checkSuppEquiv C s).symm rt.1) = rt.1 :=
                Equiv.apply_symm_apply _ _
              congr 2
            · have hp := parent_attachSpokes_spoke_succ (emb.subSpineTree s)
                (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
                (emb.portSpokeLen s) rt.1 rt.2 ht0
              have hv_val : v.val = (spokeNode (emb.subSpineTree s)
                  (fun r ↦ emb.subSpineNode s (trivPortNode (C.check s).weight r))
                  (emb.portSpokeLen s) rt.1 ⟨rt.2.val - 1, by omega⟩).val :=
                (congrArg Fin.val hv_par).trans hp
              have hv_gt : ¬ (v.val ≤ spineN) := by
                rw [hv_val, spokeNode_val]; dsimp [spineN]; omega
              have hrt_symm :
                  (prefixEquiv (emb.portSpokeLen s)).symm ⟨v.val - (spineN + 1), by omega⟩ =
                  ⟨rt.1, ⟨rt.2.val - 1, by omega⟩⟩ := by
                rw [Equiv.symm_apply_eq]; apply Fin.ext
                change v.val - (spineN + 1) = (prefixEquiv (emb.portSpokeLen s) _).val
                rw [hv_val, spokeNode_val]; dsimp [spineN]; omega
              dsimp only [nodeAnchor]
              rw [dite_eq_right_of_eq_false (eq_false hv_gt), hrt_symm]
              congr 1; dsimp only; omega
    rcases hloc_rel r₁ hr₁ with h1 | ⟨e₁, rfl, hv1, h1⟩ <;>
      rcases hloc_rel r₂ hr₂ with h2 | ⟨e₂, rfl, hv2, h2⟩
    · exact Or.inl (h1.trans h2.symm)
    · rw [h1]; exact h2.imp Eq.symm (fun ha ↦ ha.symm)
    · rw [h2]; exact h1
    · have he : e₁ = e₂ := Fin.succ_inj.mp (hv1.symm.trans hv2)
      subst he; exact Or.inl rfl

/-- Total physical qubit bound of `WalkWireEmbedding`: if every embedded walk has length at most
`ℓ_max` (with `1 ≤ ℓ_max`), then `n_wire ≤ n + 3 * ℓ_max * δ * n` (matching `main.tex`:864). -/
theorem card_wireQubit_le (emb : WalkWireEmbedding C G) {δ ℓ_max : ℕ}
    (hδ : C.HasMaxDegree δ) (hℓ1 : 1 ≤ ℓ_max)
    (hcopy_len : ∀ q p j, (emb.copyWalk q p j).length ≤ ℓ_max)
    (hspine_len : ∀ s e, (emb.spineWalk s e).length ≤ ℓ_max)
    (hport_len : ∀ s q p hp, (emb.portWalk s q p hp).length ≤ ℓ_max) :
    Fintype.card (WireQubit emb.toWireCodeSpec) ≤
      Fintype.card ι + 3 * ℓ_max * δ * Fintype.card ι := by
  rw [WireCodeSpec.card_wireQubit]
  have hcopy_sum : (∑ q : ι, ∑ p : NonTrivPauli, emb.toWireCodeSpec.copyLen q p) ≤
      ℓ_max * (δ * Fintype.card ι) := by
    calc (∑ q : ι, ∑ p : NonTrivPauli,
            ∑ j : Fin (C.qubitPauliDegree q p), emb.copyStepLen q p j)
      _ ≤ ∑ q : ι, ∑ p : NonTrivPauli, ∑ _j : Fin (C.qubitPauliDegree q p), ℓ_max :=
          Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦
            max_le hℓ1 (hcopy_len q p j)
      _ = ℓ_max * ∑ q : ι, ∑ p : NonTrivPauli, C.qubitPauliDegree q p := by
          simp [Finset.mul_sum, mul_comm]
      _ = ℓ_max * ∑ q : ι, C.qubitDegree q := by
          congr 1; exact Finset.sum_congr rfl fun q _ ↦ C.sum_qubitPauliDegree q
      _ ≤ ℓ_max * ∑ _q : ι, δ :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun q _ ↦ hδ.degree_le q)
      _ = ℓ_max * (δ * Fintype.card ι) := by simp [mul_comm]
  have hanc_sum : (∑ s : κ, (emb.toWireCodeSpec.tree s).numAnc) ≤
      2 * (ℓ_max * (δ * Fintype.card ι)) := by
    have hsp : (∑ s : κ, ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
          emb.spineStepLen s e) ≤
        ℓ_max * (δ * Fintype.card ι) := by
      calc _
        _ ≤ ∑ s : κ, ∑ _e : Fin (pathTree ((C.check s).weight - 3)).numAnc, ℓ_max :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun e _ ↦ max_le hℓ1 (hspine_len s e)
        _ = ℓ_max * ∑ s : κ, ((C.check s).weight - 3) := by
            simp [Finset.mul_sum, mul_comm]
        _ ≤ ℓ_max * ∑ s : κ, (C.check s).weight :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ ↦ Nat.sub_le _ _)
        _ = ℓ_max * ∑ q : ι, C.qubitDegree q := by rw [C.sum_check_weight_eq_sum_qubitDegree]
        _ ≤ ℓ_max * ∑ _q : ι, δ :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun q _ ↦ hδ.degree_le q)
        _ = ℓ_max * (δ * Fintype.card ι) := by simp [mul_comm]
    have hpt : (∑ s : κ, ∑ r : Fin (C.check s).weight, emb.portSpokeLen s r) ≤
        ℓ_max * (δ * Fintype.card ι) := by
      calc _
        _ ≤ ∑ s : κ, ∑ _r : Fin (C.check s).weight, ℓ_max :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun r _ ↦ hport_len s _ _ _
        _ = ℓ_max * ∑ s : κ, (C.check s).weight := by simp [Finset.mul_sum, mul_comm]
        _ = ℓ_max * ∑ q : ι, C.qubitDegree q := by rw [C.sum_check_weight_eq_sum_qubitDegree]
        _ ≤ ℓ_max * ∑ _q : ι, δ :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun q _ ↦ hδ.degree_le q)
        _ = ℓ_max * (δ * Fintype.card ι) := by simp [mul_comm]
    calc (∑ s : κ,
            ((emb.subSpineTree s).numAnc + ∑ r : Fin (C.check s).weight, emb.portSpokeLen s r))
      _ = (∑ s : κ, ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc, emb.spineStepLen s e) +
          (∑ s : κ, ∑ r : Fin (C.check s).weight, emb.portSpokeLen s r) := Finset.sum_add_distrib
      _ ≤ ℓ_max * (δ * Fintype.card ι) + ℓ_max * (δ * Fintype.card ι) := Nat.add_le_add hsp hpt
      _ = 2 * (ℓ_max * (δ * Fintype.card ι)) := by ring
  have hlin : Fintype.card ι + ℓ_max * (δ * Fintype.card ι) +
      2 * (ℓ_max * (δ * Fintype.card ι)) = Fintype.card ι + 3 * ℓ_max * δ * Fintype.card ι := by
    ring
  omega

/-! ### 2. Walk-support vertex-occupancy and edge-incidence bounds -/

private lemma card_fin_list_getElem_eq_count [DecidableEq V] (l : List V) (v : V) :
    (Finset.univ.filter fun i : Fin l.length ↦ l[i.val] = v).card = l.count v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons]
    have hcard :
        (Finset.univ.filter fun i : Fin (a :: t).length ↦ (a :: t)[i.val] = v).card =
          (if a = v then 1 else 0) +
            (Finset.univ.filter fun i : Fin t.length ↦ t[i.val] = v).card := by
      change (Finset.univ.filter fun i : Fin (t.length + 1) ↦ (a :: t)[i.val] = v).card = _
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      rfl
    rw [hcard, ih]
    by_cases hav : a = v
    · subst hav; simp [add_comm]
    · simp [hav]

private lemma walk_getVert_eq_support_getElem {u x : V} (w : G.Walk u x) (i : ℕ)
    (hi : i < w.support.length) : w.getVert i = w.support[i] := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ k => simp at hi
  | cons h w' ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.support_cons,
        List.getElem_cons_succ]
      exact ih k (by simpa using hi)

private lemma card_filter_getVert_le_support_count [DecidableEq V] {u x : V} (w : G.Walk u x)
    {k : ℕ} (f : Fin k → ℕ) (hf_inj : Function.Injective f) (hf_le : ∀ t, f t ≤ w.length)
    (v : V) :
    (Finset.univ.filter fun t : Fin k ↦ w.getVert (f t) = v).card ≤ w.support.count v := by
  rw [← card_fin_list_getElem_eq_count]
  refine Finset.card_le_card_of_injOn
    (fun t ↦ ⟨f t, by rw [SimpleGraph.Walk.length_support]; have := hf_le t; omega⟩)
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ hf_inj (congrArg Fin.val h))
  rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← walk_getVert_eq_support_getElem]
  exact ht.2

/-- Vertex multiplicity along any `G.Walk u x` is bounded by the number of walk edges incident to
`v` plus `1` if `v = x`. -/
theorem walk_support_count_le_edges_countP [DecidableEq V] {u x : V} (w : G.Walk u x) (v : V) :
    w.support.count v ≤ w.edges.countP (fun e ↦ decide (v ∈ e)) + (if v = x then 1 else 0) := by
  induction w with
  | @nil u₀ =>
    simp only [SimpleGraph.Walk.support_nil, List.count_cons, List.count_nil,
      SimpleGraph.Walk.edges_nil, List.countP_nil, zero_add]
    by_cases h : v = u₀
    · subst h; simp
    · have hne : u₀ ≠ v := Ne.symm h
      simp [h, beq_false_of_ne hne]
  | @cons a b c hab w' ih =>
    rw [SimpleGraph.Walk.support_cons, List.count_cons, SimpleGraph.Walk.edges_cons,
      List.countP_cons]
    by_cases h : v = a
    · subst h
      have hmem : v ∈ s(v, b) := Sym2.mem_mk_left v b
      simp only [beq_self_eq_true, decide_true, hmem]
      omega
    · have hbeq : (a == v) = false := beq_false_of_ne (Ne.symm h)
      simp only [hbeq]
      cases decide (v ∈ s(a, b)) <;> simp <;> omega

/-- General vertex-occupancy bound for `WalkWireEmbedding`: the number of wire qubits placed at
vertex `v` is bounded by the data-qubit count at `v` plus the sum of `support.count v` over all
copy, spine, and port walks. -/
theorem card_qubitLoc_eq_le [DecidableEq V] (emb : WalkWireEmbedding C G) (v : V) :
    (Finset.univ.filter fun r : WireQubit emb.toWireCodeSpec ↦ emb.qubitLoc r = v).card ≤
      (Finset.univ.filter fun q : ι ↦ emb.locData q = v).card +
      (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
        (emb.copyWalk q p j).support.count v) +
      (∑ s : κ, ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
        (emb.spineWalk s e).support.count v) +
      (∑ s : κ, ∑ r : Fin (C.check s).weight,
        let qh := (checkSuppEquiv C s).symm r
        let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
        (emb.portWalk s qh.1 hex.choose hex.choose_spec).support.count v) := by
  classical
  let eQ : WireQubit emb.toWireCodeSpec ≃
      ι ⊕ (Σ q : ι, Σ p : NonTrivPauli, Fin (emb.toWireCodeSpec.copyLen q p)) ⊕
        (Σ s : κ, Fin (emb.toWireCodeSpec.tree s).numAnc) :=
    { toFun := fun
        | .data q => Sum.inl q
        | .copy q p i => Sum.inr (Sum.inl ⟨q, p, i⟩)
        | .anc s e => Sum.inr (Sum.inr ⟨s, e⟩)
      invFun := fun
        | Sum.inl q => .data q
        | Sum.inr (Sum.inl ⟨q, p, i⟩) => .copy q p i
        | Sum.inr (Sum.inr ⟨s, e⟩) => .anc s e
      left_inv := fun | .data _ => rfl | .copy _ _ _ => rfl | .anc _ _ => rfl
      right_inv := fun
        | Sum.inl _ => rfl | Sum.inr (Sum.inl ⟨_, _, _⟩) => rfl
        | Sum.inr (Sum.inr ⟨_, _⟩) => rfl }
  rw [Finset.card_filter]
  rw [Fintype.sum_equiv eQ _ (fun x ↦ if emb.qubitLoc (eQ.symm x) = v then 1 else 0)
    (fun r ↦ by simp)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hdata : (∑ q : ι, if emb.qubitLoc (eQ.symm (Sum.inl q)) = v then 1 else 0) =
      (Finset.univ.filter fun q : ι ↦ emb.locData q = v).card := by
    rw [Finset.card_filter]; rfl
  have hcopy :
      (∑ x : (Σ q : ι, Σ p : NonTrivPauli, Fin (emb.toWireCodeSpec.copyLen q p)),
        if emb.qubitLoc (eQ.symm (Sum.inr (Sum.inl x))) = v then 1 else 0) ≤
      ∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
        (emb.copyWalk q p j).support.count v := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    change (∑ y : Fin (∑ r, emb.copyStepLen q p r),
        if emb.qubitLoc (.copy q p y) = v then 1 else 0) ≤ _
    rw [Fintype.sum_equiv (prefixEquiv (emb.copyStepLen q p)).symm _
      (fun jt ↦ if emb.qubitLoc (.copy q p (prefixEquiv (emb.copyStepLen q p) jt)) = v
        then 1 else 0)
      (fun i ↦ by simp)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have heq_f : (∑ t : Fin (emb.copyStepLen q p j),
        if emb.qubitLoc (.copy q p (prefixEquiv (emb.copyStepLen q p) ⟨j, t⟩)) = v
          then 1 else 0) =
        (Finset.univ.filter fun t : Fin (emb.copyStepLen q p j) ↦
          (emb.copyWalk q p j).getVert (min (t.val + 1) (emb.copyWalk q p j).length) = v).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [emb.qubitLoc_copy_prefix q p j t (prefixEquiv (emb.copyStepLen q p) ⟨j, t⟩) rfl]
    rw [heq_f]
    refine card_filter_getVert_le_support_count (emb.copyWalk q p j)
      (fun t ↦ min (t.val + 1) (emb.copyWalk q p j).length) ?_ (fun _ ↦ Nat.min_le_right _ _) v
    intro t₁ t₂ h
    rcases Nat.eq_zero_or_pos (emb.copyWalk q p j).length with hw0 | hwpos
    · have h1 : emb.copyStepLen q p j = 1 := by simp [copyStepLen, hw0]
      have ht1 := t₁.isLt; have ht2 := t₂.isLt; ext; omega
    · have hlen : emb.copyStepLen q p j = (emb.copyWalk q p j).length := by
        simp [copyStepLen]; omega
      have ht1 := t₁.isLt; have ht2 := t₂.isLt
      have h1 : min (t₁.val + 1) (emb.copyWalk q p j).length = t₁.val + 1 := by omega
      have h2 : min (t₂.val + 1) (emb.copyWalk q p j).length = t₂.val + 1 := by omega
      dsimp only at h; rw [h1, h2] at h; ext; omega
  have hanc :
      (∑ x : (Σ s : κ, Fin (emb.toWireCodeSpec.tree s).numAnc),
        if emb.qubitLoc (eQ.symm (Sum.inr (Sum.inr x))) = v then 1 else 0) ≤
      (∑ s : κ, ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
        (emb.spineWalk s e).support.count v) +
      (∑ s : κ, ∑ r : Fin (C.check s).weight,
        let qh := (checkSuppEquiv C s).symm r
        let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
        (emb.portWalk s qh.1 hex.choose hex.choose_spec).support.count v) := by
    rw [Fintype.sum_sigma, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    let spineN := (emb.subSpineTree s).numAnc
    let spokeN := ∑ r : Fin (C.check s).weight, emb.portSpokeLen s r
    have hspN : spineN = ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
        emb.spineStepLen s e := rfl
    have htrN : (emb.toWireCodeSpec.tree s).numAnc = spineN + spokeN := rfl
    have hsum_split :
        (∑ e : Fin (emb.toWireCodeSpec.tree s).numAnc,
          if emb.qubitLoc (eQ.symm (Sum.inr (Sum.inr ⟨s, e⟩))) = v then 1 else 0) =
        (∑ e : Fin (∑ r, emb.spineStepLen s r),
          if emb.qubitLoc (.anc s ⟨e.val, by omega⟩) = v then 1 else 0) +
        (∑ e : Fin spokeN,
          if emb.qubitLoc (.anc s ⟨spineN + e.val, by omega⟩) = v then 1 else 0) := by
      change (∑ x : Fin (spineN + spokeN),
        if emb.qubitLoc (.anc s x) = v then 1 else 0) = _
      rw [Fin.sum_univ_add (a := spineN) (b := spokeN)]
      rfl
    rw [hsum_split]
    refine Nat.add_le_add ?_ ?_
    · rw [Fintype.sum_equiv (prefixEquiv (emb.spineStepLen s)).symm _
        (fun et ↦ if emb.qubitLoc (.anc s ⟨(prefixEquiv (emb.spineStepLen s) et).val, by
            have := (prefixEquiv (emb.spineStepLen s) et).isLt; omega⟩) = v
          then 1 else 0)
        (fun e ↦ by
          have h1 : (prefixEquiv (emb.spineStepLen s)
              ((prefixEquiv (emb.spineStepLen s)).symm e)).val = e.val := by
            rw [Equiv.apply_symm_apply]
          simp only [h1])]
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have heq_f :
          (∑ t : Fin (emb.spineStepLen s e),
            if emb.qubitLoc (.anc s ⟨(prefixEquiv (emb.spineStepLen s) ⟨e, t⟩).val, by
              have := (prefixEquiv (emb.spineStepLen s) ⟨e, t⟩).isLt; omega⟩) = v
              then 1 else 0) =
          (Finset.univ.filter fun t : Fin (emb.spineStepLen s e) ↦
            (emb.spineWalk s e).getVert t.val = v).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [emb.qubitLoc_anc_spine s ⟨(prefixEquiv (emb.spineStepLen s) ⟨e, t⟩).val, by
          have := (prefixEquiv (emb.spineStepLen s) ⟨e, t⟩).isLt; omega⟩ e t rfl]
      rw [heq_f]
      refine card_filter_getVert_le_support_count (emb.spineWalk s e) Fin.val
        Fin.val_injective (fun t ↦ ?_) v
      rcases Nat.eq_zero_or_pos (emb.spineWalk s e).length with hw0 | hwpos
      · have h1 : emb.spineStepLen s e = 1 := by simp [spineStepLen, hw0]
        have := t.isLt; omega
      · have hlen : emb.spineStepLen s e = (emb.spineWalk s e).length := by
          simp [spineStepLen]; omega
        have := t.isLt; omega
    · rw [Fintype.sum_equiv (prefixEquiv (emb.portSpokeLen s)).symm _
        (fun rt ↦ if emb.qubitLoc (.anc s ⟨spineN + (prefixEquiv (emb.portSpokeLen s) rt).val, by
            have := (prefixEquiv (emb.portSpokeLen s) rt).isLt; omega⟩) = v
          then 1 else 0)
        (fun e ↦ by
          have h1 : (prefixEquiv (emb.portSpokeLen s)
              ((prefixEquiv (emb.portSpokeLen s)).symm e)).val = e.val := by
            rw [Equiv.apply_symm_apply]
          simp only [h1])]
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have heq_f :
          (∑ t : Fin (emb.portSpokeLen s r),
            if emb.qubitLoc (.anc s ⟨spineN + (prefixEquiv (emb.portSpokeLen s) ⟨r, t⟩).val, by
              have := (prefixEquiv (emb.portSpokeLen s) ⟨r, t⟩).isLt; omega⟩) = v
              then 1 else 0) =
          (Finset.univ.filter fun t : Fin (emb.portSpokeLen s r) ↦
            let qh := (checkSuppEquiv C s).symm r
            let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
            (emb.portWalk s qh.1 hex.choose hex.choose_spec).getVert t.val = v).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [emb.qubitLoc_anc_spoke s
          ⟨spineN + (prefixEquiv (emb.portSpokeLen s) ⟨r, t⟩).val, by
            have := (prefixEquiv (emb.portSpokeLen s) ⟨r, t⟩).isLt; omega⟩ r t rfl]
      rw [heq_f]
      exact card_filter_getVert_le_support_count _ Fin.val Fin.val_injective
        (fun t ↦ Nat.le_of_lt t.isLt) v
  omega

end WalkWireEmbedding

/-- **Theorem (Wire code graph embedding)** (`main.tex`:856–865): given an `[[n, k, d]]`
stabilizer code `C` (max weight `ω ≥ 1`, max degree `δ`) and a walk-based embedding `emb` of its
trivalent-resolved Tanner graph into a graph `G` with longest walk length `≤ ℓ_max` (`ℓ_max ≥ 1`)
and vertex qubit density at most `c`, the induced wire code is a weight-3, multi-qubit-degree-3
subsystem code local on `G` with $n_{\mathrm{wire}} \le n + 3 \ell_{\max} \delta n$,
$k_{\mathrm{wire}} = k$, and $d_{\mathrm{in}} \le \omega \, d_{\mathrm{wire}}$. -/
theorem wire_code_graph_embedding [DecidableEq κ] [DecidableEq V] {C : PresentedStabilizerCode ι κ}
    {G : SimpleGraph V} (emb : WalkWireEmbedding C G) {ω δ ℓ_max c : ℕ}
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ) (hℓ1 : 1 ≤ ℓ_max)
    (hcopy_len : ∀ q p j, (emb.copyWalk q p j).length ≤ ℓ_max)
    (hspine_len : ∀ s e, (emb.spineWalk s e).length ≤ ℓ_max)
    (hport_len : ∀ s q p hp, (emb.portWalk s q p hp).length ≤ ℓ_max)
    (hdens : ∀ v : V, (Finset.univ.filter fun r : WireQubit emb.toWireCodeSpec ↦
      emb.qubitLoc r = v).card ≤ c) :
    let spec := emb.toWireCodeSpec
    let W := spec.toPresentedSubsystemCode
    Fintype.card (WireQubit spec) ≤ Fintype.card ι + 3 * ℓ_max * δ * Fintype.card ι ∧
    W.toSubsystemCode.numLogicalQubits = C.toStabilizerCode.numLogicalQubits ∧
    C.toStabilizerCode.minDist ≤ ω * W.toSubsystemCode.minDist ∧
    W.IsLocalOnGraph G emb.qubitLoc c ∧
    W.HasMaxWeight 3 ∧
    W.HasMaxMultiQubitDegree 3 :=
  ⟨emb.card_wireQubit_le hδ hℓ1 hcopy_len hspine_len hport_len,
   emb.toWireCodeSpec.numLogicalQubits_wireCode,
   emb.toWireCodeSpec.minDist_wireCode_ge hω hω1,
   PresentedSubsystemCode.isLocalOnGraph_iff.mpr
     ⟨hdens, fun g _ hr₁ _ hr₂ ↦ emb.adj_of_mem_support g hr₁ hr₂⟩,
   emb.hasMaxWeight_three,
   emb.hasMaxMultiQubitDegree_three⟩

end GraphEmbedding

end Papers.arxiv_2410_10194

end
