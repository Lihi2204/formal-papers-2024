module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.DoubleWedgeRedGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antipodal Inner Boundary Chains and Splitting-Line Crossing Uniqueness

This module implements linear-time inner boundary chain extraction `extractInnerChainM` for the
antipodal outer faces `fL j, fR j` of `A(B*)`, proves that all `2m` antipodal faces are pairwise
distinct, proves that every splitting line crosses each inner chain `P_j` and `Q_j` exactly once
with opposite signs at their starting vertices, and bounds the total sub-chain walk cost on any
face chain by `|chain| + 2|R*|`.

## Main definitions

- `isLineEdge`, `splitAtEdgeM`, `filterLineEdgesM`, `extractInnerChainM`: linear-time inner-chain
  extractor on a face's CCW half-edge cycle.
- `InnerChainOK`: invariant bundle for a connected, duplicate-free `.line`-only inner chain of a
  face bounded by specified start/end vertices and complementary wall list.

## Main results

- `extractInnerChainM_antipodal_spec`: exact chain, endpoint, wall-complement, and `O(|f.edges|)`
  time specification for both `fL j` and `fR j` (`0 ≤ j < m`).
- `antipodal_faces_nodup`: the `2m` antipodal outer faces are pairwise distinct and have total edge
  count at most `arrB.edges.size`.
- `splitLine_crosses_inner_chain_unique`: every splitting line for pair `j < m` has opposite signs
  at `pA` and `qA` and strictly crosses both `P_j` and `Q_j` exactly once.
- `chain_total_crossings_le`: walking any duplicate-free sub-chain of a face via `walkSubChainM`
  spends at most `|chain| + 2|R*|` ticks.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Inner Chain Extractor and Cyclic Rotation Helpers -/

/-- Decides whether half-edge `e` in `arr` lies on an input line (not a bounding-box wall). -/
@[expose]
def isLineEdge (arr : Arrangement) (e : ℕ) : Bool :=
  match (getEdge arr e).tag with
  | .line _ => true
  | .wall _ => false

/-- Splits `es` at the first occurrence of `target`, returning `(before, after)` where
`es = before ++ target :: after` whenever `target ∈ es`. -/
def splitAtEdgeM (target : ℕ) : List ℕ → List ℕ → TimeM ℕ (List ℕ × List ℕ)
  | [], acc => pure (acc.reverse, [])
  | e :: rest, acc => do
    tick1
    if e = target then
      pure (acc.reverse, rest)
    else
      splitAtEdgeM target rest (e :: acc)

private lemma splitAtEdgeM_spec (target : ℕ) (es acc : List ℕ) (hmem : target ∈ es) :
    let res := splitAtEdgeM target es acc
    acc.reverse ++ es = res.ret.1 ++ target :: res.ret.2 ∧
    res.time ≤ es.length := by
  induction es generalizing acc with
  | nil => cases hmem
  | cons e rest ih =>
    simp only [splitAtEdgeM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      List.length_cons]
    by_cases he : e = target
    · subst he
      simp only [↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      exact ⟨trivial, by omega⟩
    · simp only [he, ↓reduceIte]
      have hmem' : target ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm he)
      have hih := ih (e :: acc) hmem'
      refine ⟨?_, by omega⟩
      have h1 := hih.1
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h1
      exact h1

/-- Filters `es` keeping only `.line _` edges in `arr`, in `|es|` ticks. -/
def filterLineEdgesM (arr : Arrangement) : List ℕ → TimeM ℕ (List ℕ)
  | [] => pure []
  | e :: rest => do
    tick1
    let tl ← filterLineEdgesM arr rest
    if isLineEdge arr e then pure (e :: tl) else pure tl

private lemma filterLineEdgesM_spec (arr : Arrangement) (es : List ℕ) :
    let res := filterLineEdgesM arr es
    res.ret = es.filter (isLineEdge arr) ∧ res.time = es.length := by
  induction es with
  | nil => simp [filterLineEdgesM]
  | cons e rest ih =>
    simp only [filterLineEdgesM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      List.filter_cons, List.length_cons]
    cases h : isLineEdge arr e <;> simp [ih.1, ih.2] <;> omega

/-- Extracts the ordered `.line _` inner boundary chain of the face owning wall edge `eStart` in
`O(|face.edges|)` time. -/
def extractInnerChainM (arr : Arrangement) (eStart : ℕ) : TimeM ℕ (List ℕ) := do
  let f := (getEdge arr eStart).face
  let es := (arr.faces.getD f ⟨[]⟩).edges
  let (before, after) ← splitAtEdgeM eStart es []
  filterLineEdgesM arr (after ++ before)

/-- Structural invariant for the extracted `.line _`-only inner boundary chain `chain` of face `f`
in `arr`, running from `pA` to `pB`, with complementary bounding-box walls `walls`. -/
structure InnerChainOK (arr : Arrangement) (f : ℕ) (pA pB : ℝ × ℝ)
    (walls chain : List ℕ) : Prop where
  /-- The inner chain has at least one edge. -/
  ne_nil : chain ≠ []
  /-- Half-edge IDs along the chain are pairwise distinct. -/
  nodup : chain.Nodup
  /-- Every half-edge in `chain` belongs to `arr.faces[f].edges`. -/
  sub_face : ∀ e ∈ chain, e ∈ (arr.faces.getD f ⟨[]⟩).edges
  /-- Every half-edge in `chain` lies on an input line (not a box wall). -/
  is_line : ∀ e ∈ chain, ∃ i : ℕ, (getEdge arr e).tag = .line i
  /-- Consecutive half-edges share endpoints. -/
  connected : ∀ (k : ℕ) (hk : k + 1 < chain.length),
    (getEdge arr chain[k]).pEnd = (getEdge arr chain[k + 1]).pStart
  /-- First half-edge starts at `pA`. -/
  start_eq : (getEdge arr (chain[0]'(List.length_pos_of_ne_nil ne_nil))).pStart = pA
  /-- Last half-edge ends at `pB`. -/
  end_eq :
    (getEdge arr (chain[chain.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil ne_nil)
      one_pos))).pEnd = pB
  /-- The face edges outside `chain` are a permutation of `walls`. -/
  walls_perm : ((arr.faces.getD f ⟨[]⟩).edges.filter (fun e ↦ decide (e ∉ chain))).Perm walls

/-- Cyclic rotation preserves `CyclicEdges`. -/
private lemma cyclicEdges_rotate {arr : Arrangement} {l1 l2 : List ℕ}
    (hcyc : CyclicEdges arr (l1 ++ l2)) : CyclicEdges arr (l2 ++ l1) := by
  intro k hk
  have hlen : (l2 ++ l1).length = (l1 ++ l2).length := by simp [Nat.add_comm]
  have hpos : 0 < (l1 ++ l2).length := by omega
  have hget : ∀ (j : ℕ) (hj : j < (l2 ++ l1).length),
      (l2 ++ l1)[j]'hj = (l1 ++ l2)[(j + l1.length) % (l1 ++ l2).length]'(Nat.mod_lt _ hpos) := by
    intro j hj
    by_cases h : j < l2.length
    · rw [List.getElem_append_left h]
      have hmod : (j + l1.length) % (l1 ++ l2).length = l1.length + j := by
        rw [Nat.mod_eq_of_lt (by simp; omega)]; omega
      simp only [hmod]
      rw [List.getElem_append_right (by omega)]
      simp
    · rw [List.getElem_append_right (by omega)]
      have hsub : j + l1.length = (l1 ++ l2).length + (j - l2.length) := by simp; omega
      have hmod : (j + l1.length) % (l1 ++ l2).length = j - l2.length := by
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp at hj; omega)]
      simp only [hmod]
      rw [List.getElem_append_left (by simp at hj; omega)]
  have h1 := hget k hk
  have hk1 : (k + 1) % (l2 ++ l1).length < (l2 ++ l1).length := Nat.mod_lt _ (by omega)
  have h2 := hget ((k + 1) % (l2 ++ l1).length) hk1
  have hmod_eq : ((k + 1) % (l2 ++ l1).length + l1.length) % (l1 ++ l2).length =
      ((k + l1.length) % (l1 ++ l2).length + 1) % (l1 ++ l2).length := by
    rw [hlen, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((k + l1.length) % (l1 ++ l2).length), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [h1, h2]
  simp only [hmod_eq]
  exact hcyc ((k + l1.length) % (l1 ++ l2).length) (Nat.mod_lt _ hpos)

/-- Helper: extracting the inner chain on a face whose ONLY wall edge is `eStart`. -/
private lemma inner_chain_of_one_wall {arr : Arrangement} {f eStart : ℕ}
    (hf : f < arr.faces.size)
    (he_own : (getEdge arr eStart).face = f)
    (he_in : eStart ∈ arr.faces[f].edges)
    (hnd : arr.faces[f].edges.Nodup)
    (hcyc : CyclicEdges arr arr.faces[f].edges)
    (hne_pts : (getEdge arr eStart).pEnd ≠ (getEdge arr eStart).pStart)
    (hall_line : ∀ e ∈ arr.faces[f].edges, e ≠ eStart → ∃ i : ℕ, (getEdge arr e).tag = .line i) :
    let res := extractInnerChainM arr eStart
    InnerChainOK arr f (getEdge arr eStart).pEnd (getEdge arr eStart).pStart [eStart] res.ret ∧
    res.time ≤ 2 * arr.faces[f].edges.length := by
  dsimp only
  unfold extractInnerChainM
  have hget_f : arr.faces.getD f ⟨[]⟩ = arr.faces[f]'hf := by simp [Array.getD, hf]
  simp only [he_own, hget_f, TimeM.ret_bind, TimeM.time_bind]
  set es := arr.faces[f].edges
  have hsp := splitAtEdgeM_spec eStart es [] he_in
  simp only [List.reverse_nil, List.nil_append] at hsp
  set before := (splitAtEdgeM eStart es []).ret.1
  set after := (splitAtEdgeM eStart es []).ret.2
  set rot := after ++ before
  have hflt := filterLineEdgesM_spec arr rot
  have hperm : es.Perm (eStart :: rot) := by
    rw [hsp.1]
    exact (List.perm_append_comm).trans (by simp [rot])
  have hnd_rot : (eStart :: rot).Nodup := (hperm.nodup_iff).mp hnd
  have hcyc_rot : CyclicEdges arr (eStart :: rot) := by
    have h1 : es = before ++ (eStart :: after) := hsp.1
    rw [h1] at hcyc
    simpa [rot, List.cons_append] using cyclicEdges_rotate hcyc
  have hmem_rot : ∀ e ∈ rot, e ∈ es ∧ e ≠ eStart := fun e he ↦
    ⟨hperm.mem_iff.mpr (List.mem_cons_of_mem _ he),
      fun h ↦ (List.nodup_cons.mp hnd_rot).1 (h ▸ he)⟩
  have hrot_line : ∀ e ∈ rot, isLineEdge arr e = true := fun e he ↦ by
    obtain ⟨i, hi⟩ := hall_line e (hmem_rot e he).1 (hmem_rot e he).2
    simp [isLineEdge, hi]
  have hret_eq : (filterLineEdgesM arr rot).ret = rot := by
    rw [hflt.1, List.filter_eq_self]
    exact hrot_line
  have hrot_ne : rot ≠ [] := by
    intro hnil
    have h0 := hcyc_rot 0 (by simp [hnil])
    simp only [hnil, List.length_singleton, Nat.mod_self, List.getElem_cons_zero] at h0
    exact hne_pts h0
  have hlen_rot : rot.length + 1 = es.length := by
    have := hperm.length_eq; simp only [List.length_cons] at this; omega
  refine ⟨?_, by rw [hflt.2]; omega⟩
  rw [hret_eq]
  refine
    { ne_nil := hrot_ne
      nodup := (List.nodup_cons.mp hnd_rot).2
      sub_face := fun e he ↦ by rw [hget_f]; exact (hmem_rot e he).1
      is_line := fun e he ↦ hall_line e (hmem_rot e he).1 (hmem_rot e he).2
      connected := fun k hk ↦ by
        have h := hcyc_rot (k + 1) (by simp; omega)
        have hmod : (k + 1 + 1) % (eStart :: rot).length = k + 2 := by
          rw [Nat.mod_eq_of_lt (by simp; omega)]
        simpa only [hmod, List.getElem_cons_succ] using h
      start_eq := by
        have h := hcyc_rot 0 (by simp)
        have hmod : 1 % (eStart :: rot).length = 1 := by
          have hpos := List.length_pos_of_ne_nil hrot_ne
          exact Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
        simpa only [hmod, List.getElem_cons_zero, List.getElem_cons_succ] using h.symm
      end_eq := by
        have hpos := List.length_pos_of_ne_nil hrot_ne
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rot.length ≠ 0)
        have h := hcyc_rot (m' + 1) (by simp [hm'])
        have hmod : (m' + 1 + 1) % (eStart :: rot).length = 0 := by
          simp [hm', Nat.mod_self]
        simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ] at h
        have hsub : rot.length - 1 = m' := by omega
        simpa only [hsub] using h
      walls_perm := by
        rw [hget_f]
        rw [List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_singleton _)]
        intro e
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        constructor
        · rintro ⟨he, hnot⟩
          exact (List.mem_cons.mp (hperm.mem_iff.mp he)).resolve_right hnot
        · rintro rfl
          exact ⟨he_in, (List.nodup_cons.mp hnd_rot).1⟩ }

/-- Helper: extracting the inner chain on a face with exactly 3 wall edges
`eStart`, `eOther`, `eHoriz` (the `F_top` and `F_bot` faces of `A(B*)`). -/
private lemma inner_chain_of_three_walls {arr : Arrangement} {f eStart eOther eHoriz : ℕ}
    (hf : f < arr.faces.size)
    (he_own : (getEdge arr eStart).face = f)
    (he_in : eStart ∈ arr.faces[f].edges)
    (ho_in : eOther ∈ arr.faces[f].edges)
    (hh_in : eHoriz ∈ arr.faces[f].edges)
    (hne_os : eOther ≠ eStart) (hne_hs : eHoriz ≠ eStart) (hne_oh : eOther ≠ eHoriz)
    (hnd : arr.faces[f].edges.Nodup)
    (hcyc : CyclicEdges arr arr.faces[f].edges)
    (hwall_o : ∃ w : Wall, (getEdge arr eOther).tag = .wall w)
    (hwall_h : ∃ w : Wall, (getEdge arr eHoriz).tag = .wall w)
    (hall_line : ∀ e ∈ arr.faces[f].edges,
      e ≠ eStart → e ≠ eOther → e ≠ eHoriz → ∃ i : ℕ, (getEdge arr e).tag = .line i)
    (hline_ne_s : ∀ e ∈ arr.faces[f].edges,
      (∃ i : ℕ, (getEdge arr e).tag = .line i) →
      (getEdge arr e).pEnd ≠ (getEdge arr eStart).pStart ∧
      (getEdge arr e).pEnd ≠ (getEdge arr eHoriz).pStart)
    (ho_ne_s : (getEdge arr eOther).pEnd ≠ (getEdge arr eStart).pStart)
    (hs_ne_o : (getEdge arr eStart).pEnd ≠ (getEdge arr eOther).pStart) :
    let res := extractInnerChainM arr eStart
    InnerChainOK arr f (getEdge arr eStart).pEnd (getEdge arr eOther).pStart
      [eStart, eOther, eHoriz] res.ret ∧
    res.time ≤ 2 * arr.faces[f].edges.length := by
  dsimp only
  unfold extractInnerChainM
  have hget_f : arr.faces.getD f ⟨[]⟩ = arr.faces[f]'hf := by simp [Array.getD, hf]
  simp only [he_own, hget_f, TimeM.ret_bind, TimeM.time_bind]
  set es := arr.faces[f].edges
  have hsp := splitAtEdgeM_spec eStart es [] he_in
  simp only [List.reverse_nil, List.nil_append] at hsp
  set before := (splitAtEdgeM eStart es []).ret.1
  set after := (splitAtEdgeM eStart es []).ret.2
  set rot := after ++ before
  have hflt := filterLineEdgesM_spec arr rot
  have hperm : es.Perm (eStart :: rot) := by
    rw [hsp.1]
    exact (List.perm_append_comm).trans (by simp [rot])
  have hnd_all : (eStart :: rot).Nodup := (hperm.nodup_iff).mp hnd
  have hnd_rot : rot.Nodup := (List.nodup_cons.mp hnd_all).2
  have hcyc_rot : CyclicEdges arr (eStart :: rot) := by
    have h1 : es = before ++ (eStart :: after) := hsp.1
    rw [h1] at hcyc
    simpa [rot, List.cons_append] using cyclicEdges_rotate hcyc
  have hmem_rot : ∀ e ∈ rot, e ∈ es ∧ e ≠ eStart := fun e he ↦
    ⟨hperm.mem_iff.mpr (List.mem_cons_of_mem _ he),
      fun h ↦ (List.nodup_cons.mp hnd_all).1 (h ▸ he)⟩
  have ho_rot : eOther ∈ rot := (List.mem_cons.mp (hperm.mem_iff.mp ho_in)).resolve_left hne_os
  have hh_rot : eHoriz ∈ rot := (List.mem_cons.mp (hperm.mem_iff.mp hh_in)).resolve_left hne_hs
  have hrot_ge2 : 2 ≤ rot.length := by
    obtain ⟨io, hio, hgeto⟩ := List.getElem_of_mem ho_rot
    obtain ⟨ih, hih, hgeth⟩ := List.getElem_of_mem hh_rot
    have hne_idx : io ≠ ih := fun h ↦ by subst h; exact hne_oh (hgeto.symm.trans hgeth)
    omega
  have hlast_eq : rot[rot.length - 1]'(by omega) = eHoriz := by
    have hlast_mem : rot[rot.length - 1]'(by omega) ∈ rot := List.getElem_mem _
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rot.length ≠ 0)
    have hcyc_last := hcyc_rot (m' + 1) (by simp [hm'])
    have hmod : (m' + 1 + 1) % (eStart :: rot).length = 0 := by simp [hm', Nat.mod_self]
    simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ] at hcyc_last
    have hsub : rot.length - 1 = m' := by omega
    have hend : (getEdge arr (rot[rot.length - 1]'(by omega))).pEnd =
        (getEdge arr eStart).pStart := by simpa only [hsub] using hcyc_last
    by_contra hne_h
    have hne_o : rot[rot.length - 1]'(by omega) ≠ eOther := fun h ↦ ho_ne_s (h ▸ hend)
    have hline := hall_line _ (hmem_rot _ hlast_mem).1 (hmem_rot _ hlast_mem).2 hne_o hne_h
    exact (hline_ne_s _ (hmem_rot _ hlast_mem).1 hline).1 hend
  have hpen_eq : rot[rot.length - 2]'(by omega) = eOther := by
    have hpen_mem : rot[rot.length - 2]'(by omega) ∈ rot := List.getElem_mem _
    obtain ⟨m'', hm''⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rot.length - 1 ≠ 0)
    have hlen2 : rot.length = m'' + 2 := by omega
    have hcyc_pen := hcyc_rot (m'' + 1) (by simp [hlen2])
    have hmod : (m'' + 1 + 1) % (eStart :: rot).length = m'' + 2 := by
      rw [Nat.mod_eq_of_lt (by simp [hlen2])]
    simp only [hmod, List.getElem_cons_succ] at hcyc_pen
    have hsub1 : rot.length - 2 = m'' := by omega
    have hsub2 : rot.length - 1 = m'' + 1 := by omega
    have hend : (getEdge arr (rot[rot.length - 2]'(by omega))).pEnd =
        (getEdge arr eHoriz).pStart := by
      rw [← hlast_eq]
      simpa only [hsub1, hsub2] using hcyc_pen
    by_contra hne_o
    have hne_h : rot[rot.length - 2]'(by omega) ≠ eHoriz := fun h ↦ by
      rw [← hlast_eq] at h
      have := (List.Nodup.getElem_inj_iff hnd_rot).mp h; omega
    have hline := hall_line _ (hmem_rot _ hpen_mem).1 (hmem_rot _ hpen_mem).2 hne_o hne_h
    exact (hline_ne_s _ (hmem_rot _ hpen_mem).1 hline).2 hend
  set pre := rot.take (rot.length - 2)
  have hlen_pre : pre.length = rot.length - 2 := by
    dsimp only [pre]; rw [List.length_take]; omega
  have hrot_split : rot = pre ++ [eOther, eHoriz] := by
    apply List.ext_getElem
    · simp only [List.length_append, hlen_pre, List.length_cons, List.length_nil]; omega
    · intro k hk1 _
      by_cases hlt : k < rot.length - 2
      · conv_rhs => rw [List.getElem_append_left (by rw [hlen_pre]; exact hlt), List.getElem_take]
      · conv_rhs => rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
        by_cases h1 : k = rot.length - 2
        · have hsub : k - pre.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          simpa [h1] using hpen_eq
        · have h2 : k = rot.length - 1 := by omega
          have hsub : k - pre.length = 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
          simpa [h2] using hlast_eq
  have hpre_ne : ∀ e ∈ pre, e ∈ es ∧ e ≠ eStart ∧ e ≠ eOther ∧ e ≠ eHoriz := by
    intro e he
    have he_rot : e ∈ rot := by rw [hrot_split]; exact List.mem_append_left _ he
    have hnd_sp : (pre ++ [eOther, eHoriz]).Nodup := hrot_split ▸ hnd_rot
    have hdisj := (List.nodup_append.mp hnd_sp).2.2 e he
    refine ⟨(hmem_rot e he_rot).1, (hmem_rot e he_rot).2,
      fun h ↦ hdisj eOther (by simp) h, fun h ↦ hdisj eHoriz (by simp) h⟩
  have hpre_flt : (filterLineEdgesM arr rot).ret = pre := by
    rw [hflt.1, hrot_split, List.filter_append]
    have h1 : pre.filter (isLineEdge arr) = pre := by
      rw [List.filter_eq_self]
      intro e he
      have hp := hpre_ne e he
      obtain ⟨i, hi⟩ := hall_line e hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      simp [isLineEdge, hi]
    have h2 : ([eOther, eHoriz]).filter (isLineEdge arr) = [] := by
      obtain ⟨wo, hwo⟩ := hwall_o
      obtain ⟨wh, hwh⟩ := hwall_h
      simp [isLineEdge, hwo, hwh]
    rw [h1, h2, List.append_nil]
  have hpre_ne_nil : pre ≠ [] := by
    intro hnil
    have hrot_eq : rot = [eOther, eHoriz] := by rw [hrot_split, hnil]; rfl
    have h0 := hcyc_rot 0 (by simp)
    have hmod : 1 % (eStart :: rot).length = 1 := by simp [hrot_eq]
    have heq : (getEdge arr eStart).pEnd = (getEdge arr eOther).pStart := by
      simpa [hmod, hrot_eq] using h0
    exact hs_ne_o heq
  have hlen_rot : rot.length + 1 = es.length := by
    have := hperm.length_eq; simp only [List.length_cons] at this; omega
  refine ⟨?_, by rw [hflt.2]; omega⟩
  rw [hpre_flt]
  have hrot_get_pre : ∀ (k : ℕ) (hk : k < pre.length),
      rot[k]'(by rw [hrot_split]; simp; omega) = pre[k]'hk := fun k hk ↦ by
    simp only [hrot_split, List.getElem_append_left hk]
  refine
    { ne_nil := hpre_ne_nil
      nodup := (List.nodup_append.mp (hrot_split ▸ hnd_rot)).1
      sub_face := fun e he ↦ by rw [hget_f]; exact (hpre_ne e he).1
      is_line := fun e he ↦
        have hp := hpre_ne e he; hall_line e hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      connected := fun k hk ↦ by
        have h := hcyc_rot (k + 1) (by rw [hrot_split]; simp; omega)
        have hmod : (k + 1 + 1) % (eStart :: rot).length = k + 2 := by
          rw [Nat.mod_eq_of_lt (by rw [hrot_split]; simp; omega)]
        simp only [hmod, List.getElem_cons_succ] at h
        rw [hrot_get_pre k (by omega), hrot_get_pre (k + 1) hk] at h
        exact h
      start_eq := by
        have hpos := List.length_pos_of_ne_nil hpre_ne_nil
        have h := hcyc_rot 0 (by simp)
        have hmod : 1 % (eStart :: rot).length = 1 :=
          Nat.mod_eq_of_lt (by rw [hrot_split]; simp)
        simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ] at h
        rw [hrot_get_pre 0 hpos] at h
        exact h.symm
      end_eq := by
        have hpos := List.length_pos_of_ne_nil hpre_ne_nil
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pre.length ≠ 0)
        have h := hcyc_rot (m' + 1) (by rw [hrot_split]; simp [hm'])
        have hmod : (m' + 1 + 1) % (eStart :: rot).length = m' + 2 := by
          rw [Nat.mod_eq_of_lt (by rw [hrot_split]; simp [hm'])]
        simp only [hmod, List.getElem_cons_succ] at h
        have h1 : rot[m']'(by rw [hrot_split]; simp [hm']; omega) = pre[m']'(by omega) :=
          hrot_get_pre m' (by omega)
        have h2 : rot[m' + 1]'(by rw [hrot_split]; simp [hm']) = eOther := by
          simp only [hrot_split]
          rw [List.getElem_append_right (by omega)]
          have hsub0 : m' + 1 - pre.length = 0 := by omega
          simp [hsub0]
        rw [h1, h2] at h
        have hsub : pre.length - 1 = m' := by omega
        simpa only [hsub] using h
      walls_perm := by
        rw [hget_f]
        have hnd3 : ([eStart, eOther, eHoriz] : List ℕ).Nodup := by
          simp [hne_os.symm, hne_hs.symm, hne_oh]
        rw [List.perm_ext_iff_of_nodup (hnd.filter _) hnd3]
        intro e
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨he, hnot⟩
          rcases List.mem_cons.mp (hperm.mem_iff.mp he) with rfl | hrot
          · exact Or.inl rfl
          · rw [hrot_split, List.mem_append] at hrot
            rcases hrot with hpre | htail
            · exact absurd hpre hnot
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
              rcases htail with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨he_in, fun hp ↦ (hpre_ne _ hp).2.1 rfl⟩
          · exact ⟨ho_in, fun hp ↦ (hpre_ne _ hp).2.2.1 rfl⟩
          · exact ⟨hh_in, fun hp ↦ (hpre_ne _ hp).2.2.2 rfl⟩ }

/-! ### Section 2: Antipodal Outer-Face Inner Chains and Distinctness -/

/-- No face edge with `tag = .line i` can have `pEnd.2 = ±box.Y`. -/
private lemma line_edge_pEnd_y_ne_wall {L : List (ℝ × ℝ)} {box : BoundingBox} {arr : Arrangement}
    {σ : ℕ → (Fin L.length → Bool)} (hinv : ArrInvWith L box arr σ) (hbox : box.Valid L)
    {e i : ℕ} (he : e < arr.edges.size) (htag : (getEdge arr e).tag = .line i) :
    (getEdge arr e).pEnd.2 ≠ box.Y ∧ (getEdge arr e).pEnd.2 ≠ -box.Y := by
  have hg := hinv.edge_geom e he
  have hd := hg.dir
  rw [getEdge_eq arr he] at htag ⊢
  rw [edgeDirOK_of_line htag] at hd
  obtain ⟨hi, _, hend_eq, _⟩ := hd
  have hxb : |(arr.edges[e]'he).pEnd.1| ≤ box.M := abs_le.mpr ⟨hg.end_box.1, hg.end_box.2.1⟩
  have hlt := abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem hi) hxb)
  rw [hend_eq] at hlt
  exact ⟨ne_of_lt hlt.2, ne_of_gt hlt.1⟩

/-- Face of `topWall` (resp. `botWall`) has sign vector all-`true` (resp. all-`false`). -/
private lemma top_bot_wall_signs {L : List (ℝ × ℝ)} {box : BoundingBox} {arr : Arrangement}
    {σ : ℕ → (Fin L.length → Bool)} (hinv : ArrInvWith L box arr σ) (hbox : box.Valid L) :
    σ (getEdge arr arr.topWall).face = (fun _ ↦ true) ∧
    σ (getEdge arr arr.botWall).face = (fun _ ↦ false) := by
  obtain ⟨ht_lt, ht_tag, ht_s, ht_e⟩ := hinv.topWall_ok
  obtain ⟨hb_lt, hb_tag, hb_s, hb_e⟩ := hinv.botWall_ok
  have h0M : |(0 : ℝ)| ≤ box.M := by rw [abs_zero]; linarith [hbox.hM]
  constructor
  · funext i
    have hon : onOpenSeg (arr.edges[arr.topWall]'ht_lt).pStart (arr.edges[arr.topWall]'ht_lt).pEnd
        (0, box.Y) := by
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      rw [ht_s, ht_e]; ext <;> ring
    have hstr := (hinv.edge_geom arr.topWall ht_lt).interior_strict _ hon
    rw [ht_tag] at hstr
    have hi := hstr.2 i
    have hlt := (abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem i.2) h0M)).2
    rw [getEdge_eq arr ht_lt]
    cases hσ : σ (arr.edges[arr.topWall]'ht_lt).face i with
    | true => rfl
    | false =>
      exfalso; rw [hσ] at hi; simp only [Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hi
      linarith
  · funext i
    have hon : onOpenSeg (arr.edges[arr.botWall]'hb_lt).pStart (arr.edges[arr.botWall]'hb_lt).pEnd
        (0, -box.Y) := by
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      rw [hb_s, hb_e]; ext <;> ring
    have hstr := (hinv.edge_geom arr.botWall hb_lt).interior_strict _ hon
    rw [hb_tag] at hstr
    have hi := hstr.2 i
    have hlt := (abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem i.2) h0M)).1
    rw [getEdge_eq arr hb_lt]
    cases hσ : σ (arr.edges[arr.botWall]'hb_lt).face i with
    | false => rfl
    | true =>
      exfalso; rw [hσ] at hi; simp only [↓reduceIte, Fin.getElem_fin] at hi
      linarith

/-- Any wall edge on face `f` forces an interior point on that wall in `InCell`. -/
private lemma no_wall_of_sign {L : List (ℝ × ℝ)} {box : BoundingBox} {arr : Arrangement}
    {σ : ℕ → (Fin L.length → Bool)} (hinv : ArrInvWith L box arr σ)
    {f e : ℕ} (hf : f < arr.faces.size) (he : e ∈ arr.faces[f].edges) {w : Wall}
    (htag : (getEdge arr e).tag = .wall w) :
    ∃ q : ℝ × ℝ, onOpenWall box w q ∧ InCell L (σ f) q := by
  have hlt := hinv.face_edges_lt f hf e he
  have hown := hinv.face_edges_owner f hf e he
  rw [getEdge_eq arr hlt] at htag hown
  let mid : ℝ × ℝ := segLerp (arr.edges[e]'hlt).pStart (arr.edges[e]'hlt).pEnd (1 / 2)
  have hon : onOpenSeg (arr.edges[e]'hlt).pStart (arr.edges[e]'hlt).pEnd mid :=
    ⟨1 / 2, by norm_num, by norm_num, by simp [mid, segLerp_eq_mk]⟩
  have hstr := (hinv.edge_geom e hlt).interior_strict mid hon
  rw [htag, hown] at hstr
  exact ⟨mid, hstr⟩

/-- **Antipodal Inner Chain Extraction Specification**: for slope-sorted `B*` (`0 < B*.length`)
and every `j < B*.length`, `extractInnerChainM` extracts the inner chains `P_j` (of `fL j`) and
`Q_j` (of `fR j`) with exact start/end vertices, complementary wall lists, and linear time
`≤ 2 * |face.edges|`. -/
theorem extractInnerChainM_antipodal_spec {Bstar : List (ℝ × ℝ)} {box : BoundingBox}
    {arrB : Arrangement} {σB : ℕ → (Fin Bstar.length → Bool)}
    (hinv : ArrInvWith Bstar box arrB σB) (hbox : box.Valid Bstar)
    (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    {j : ℕ} (hj : j < Bstar.length) :
    let eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
    let eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
    let fL := (getEdge arrB eL).face
    let fR := (getEdge arrB eR).face
    let pA : ℝ × ℝ := (-box.M, affEval Bstar[j] (-box.M))
    let pB : ℝ × ℝ :=
      if j = 0 then (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M)
      else (-box.M, affEval (Bstar[j - 1]'(by omega)) (-box.M))
    let qA : ℝ × ℝ := (box.M, affEval Bstar[j] box.M)
    let qB : ℝ × ℝ :=
      if j = 0 then (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M))
      else (box.M, affEval (Bstar[j - 1]'(by omega)) box.M)
    let wallsL : List ℕ :=
      if j = 0 then [eL, arrB.rightWall[Bstar.length]'(by rw [hinv.rightWall_len]; omega),
        arrB.topWall]
      else [eL]
    let wallsR : List ℕ :=
      if j = 0 then [eR, arrB.leftWall[Bstar.length]'(by rw [hinv.leftWall_len]; omega),
        arrB.botWall]
      else [eR]
    ∃ (hfL : fL < arrB.faces.size) (hfR : fR < arrB.faces.size),
      σB fL = sigmaLeft Bstar.length j ∧
      σB fR = sigmaRight Bstar.length j ∧
      InnerChainOK arrB fL pA pB wallsL (extractInnerChainM arrB eL).ret ∧
      (extractInnerChainM arrB eL).time ≤ 2 * (arrB.faces[fL]'hfL).edges.length ∧
      InnerChainOK arrB fR qA qB wallsR (extractInnerChainM arrB eR).ret ∧
      (extractInnerChainM arrB eR).time ≤ 2 * (arrB.faces[fR]'hfR).edges.length := by
  dsimp only
  set eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
  set eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
  set fL := (getEdge arrB eL).face
  set fR := (getEdge arrB eR).face
  obtain ⟨heL_lt, heL_tag⟩ := hinv.leftWall_ok.mem_ok eL (List.getElem_mem _)
  obtain ⟨heR_lt, heR_tag⟩ := hinv.rightWall_ok.mem_ok eR (List.getElem_mem _)
  have hfL : fL < arrB.faces.size := by
    dsimp only [fL]; rw [getEdge_eq arrB heL_lt]; exact hinv.edge_face_lt eL heL_lt
  have hfR : fR < arrB.faces.size := by
    dsimp only [fR]; rw [getEdge_eq arrB heR_lt]; exact hinv.edge_face_lt eR heR_lt
  have heL_in : eL ∈ (arrB.faces[fL]'hfL).edges := by
    have h := hinv.edge_in_owner eL heL_lt
    simpa only [fL, getEdge_eq arrB heL_lt] using h
  have heR_in : eR ∈ (arrB.faces[fR]'hfR).edges := by
    have h := hinv.edge_in_owner eR heR_lt
    simpa only [fR, getEdge_eq arrB heR_lt] using h
  have hwf := wall_face_signs hinv hbox hsort
  have hwfL := hwf.1 j (by omega)
  have hwfR := hwf.2 j (by omega)
  dsimp only at hwfL hwfR
  have hσL : σB fL = sigmaLeft Bstar.length j := hwfL.1
  have hσR : σB fR = sigmaRight Bstar.length j := hwfR.1
  have huniq_wall : ∀ {f e1 e2 : ℕ} (hf : f < arrB.faces.size) {w : Wall},
      e1 ∈ (arrB.faces[f]'hf).edges → e2 ∈ (arrB.faces[f]'hf).edges →
      (getEdge arrB e1).tag = .wall w → (getEdge arrB e2).tag = .wall w → e1 = e2 := by
    intro f e1 e2 hf w h1 h2 ht1 ht2
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem h2
    have hget : ((arrB.faces[f]'hf).edges.map (fun e ↦ (getEdge arrB e).tag))[i1]'(by simp [hi1]) =
        ((arrB.faces[f]'hf).edges.map (fun e ↦ (getEdge arrB e).tag))[i2]'(by simp [hi2]) := by
      simp [ht1, ht2]
    have hi := (List.Nodup.getElem_inj_iff (hinv.face_tags_nodup f hf)).mp hget
    congr 1
  refine ⟨hfL, hfR, hσL, hσR, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    obtain ⟨htop_lt, htop_tag, htop_s, _⟩ := hinv.topWall_ok
    obtain ⟨hbot_lt, hbot_tag, hbot_s, _⟩ := hinv.botWall_ok
    have htb := top_bot_wall_signs hinv hbox
    -- Top face `fL`: walls `[eL, eRm, arrB.topWall]`
    set eRm := arrB.rightWall[Bstar.length]'(by rw [hinv.rightWall_len]; omega)
    obtain ⟨heRm_lt, heRm_tag⟩ := hinv.rightWall_ok.mem_ok eRm (List.getElem_mem _)
    have hwfRm := hwf.2 Bstar.length le_rfl; dsimp only at hwfRm
    have heRm_face : (getEdge arrB eRm).face = fL := by
      have hltf : (getEdge arrB eRm).face < arrB.faces.size := by
        rw [getEdge_eq arrB heRm_lt]; exact hinv.edge_face_lt _ heRm_lt
      exact hinv.face_sign_inj _ hltf _ hfL (by
        rw [hwfRm.1, hσL]; funext i; simp [sigmaRight_apply, sigmaLeft_apply, i.2])
    have htop_face : (getEdge arrB arrB.topWall).face = fL := by
      have hltf : (getEdge arrB arrB.topWall).face < arrB.faces.size := by
        rw [getEdge_eq arrB htop_lt]; exact hinv.edge_face_lt _ htop_lt
      exact hinv.face_sign_inj _ hltf _ hfL (by
        rw [htb.1, hσL]; funext i; simp [sigmaLeft_apply])
    have heRm_in : eRm ∈ (arrB.faces[fL]'hfL).edges := by
      have h := hinv.edge_in_owner eRm heRm_lt
      simpa only [← heRm_face, getEdge_eq arrB heRm_lt] using h
    have htop_in : arrB.topWall ∈ (arrB.faces[fL]'hfL).edges := by
      have h := hinv.edge_in_owner arrB.topWall htop_lt
      simpa only [← htop_face, getEdge_eq arrB htop_lt] using h
    have heL_s : (getEdge arrB eL).pStart = (-box.M, box.Y) := hinv.leftWall_ok.first_start
    have heRm_e : (getEdge arrB eRm).pEnd = (box.M, box.Y) := by
      have h := hinv.rightWall_ok.last_end
      have hsub : arrB.rightWall.length - 1 = Bstar.length := by rw [hinv.rightWall_len]; omega
      simpa only [hsub] using h
    have heRm_s : (getEdge arrB eRm).pStart =
        (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M) := hwfRm.2.2 hm
    have hresL := inner_chain_of_three_walls (eStart := eL) (eOther := eRm) (eHoriz := arrB.topWall)
      hfL rfl heL_in heRm_in htop_in
      (fun h ↦ by
        have h1 := getEdge_eq arrB heRm_lt ▸ heRm_tag
        have h2 := getEdge_eq arrB heL_lt ▸ heL_tag
        rw [h] at h1; rw [h1] at h2; cases h2)
      (fun h ↦ by
        have h1 := getEdge_eq arrB htop_lt ▸ htop_tag
        have h2 := getEdge_eq arrB heL_lt ▸ heL_tag
        rw [h] at h1; rw [h1] at h2; cases h2)
      (fun h ↦ by
        have h1 := getEdge_eq arrB heRm_lt ▸ heRm_tag
        have h2 := getEdge_eq arrB htop_lt ▸ htop_tag
        rw [h] at h1; rw [h1] at h2; cases h2)
      (hinv.face_edges_nodup fL hfL) (hinv.face_cyc fL hfL)
      ⟨.right, by rw [getEdge_eq arrB heRm_lt]; exact heRm_tag⟩
      ⟨.top, by rw [getEdge_eq arrB htop_lt]; exact htop_tag⟩
      (fun e he h1 h2 h3 ↦ by
        cases htag : (getEdge arrB e).tag with
        | line i => exact ⟨i, rfl⟩
        | wall w =>
          cases w with
          | left =>
            exact absurd (huniq_wall hfL he heL_in htag
              (by rw [getEdge_eq arrB heL_lt]; exact heL_tag)) h1
          | right =>
            exact absurd (huniq_wall hfL he heRm_in htag
              (by rw [getEdge_eq arrB heRm_lt]; exact heRm_tag)) h2
          | top =>
            exact absurd (huniq_wall hfL he htop_in htag
              (by rw [getEdge_eq arrB htop_lt]; exact htop_tag)) h3
          | bot =>
            obtain ⟨q, hqw, hqc⟩ := no_wall_of_sign hinv hfL he htag
            have h0 := hqc ⟨0, hm⟩
            rw [hσL] at h0
            simp only [sigmaLeft_apply, Nat.zero_le, decide_true, ↓reduceIte, Fin.getElem_fin] at h0
            have hb := abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem hm)
              (abs_le.mpr ⟨le_of_lt hqw.2.1, le_of_lt hqw.2.2⟩))
            rw [hqw.1] at h0; linarith)
      (fun e he ⟨i, hi⟩ ↦ by
        have hne := line_edge_pEnd_y_ne_wall hinv hbox (hinv.face_edges_lt fL hfL e he) hi
        refine ⟨fun h ↦ hne.1 (by rw [h, heL_s]), fun h ↦ hne.1 ?_⟩
        rw [h, getEdge_eq arrB htop_lt, htop_s])
      (fun h ↦ by
        have h1 := congrArg Prod.fst h
        rw [heRm_e, heL_s] at h1; dsimp only at h1; linarith [hbox.hM])
      (fun h ↦ by
        have h1 := congrArg Prod.fst h
        rw [hwfL.2.1 hm, heRm_s] at h1; dsimp only at h1; linarith [hbox.hM])
    -- Bottom face `fR`: walls `[eR, eLm, arrB.botWall]`
    set eLm := arrB.leftWall[Bstar.length]'(by rw [hinv.leftWall_len]; omega)
    obtain ⟨heLm_lt, heLm_tag⟩ := hinv.leftWall_ok.mem_ok eLm (List.getElem_mem _)
    have hwfLm := hwf.1 Bstar.length le_rfl; dsimp only at hwfLm
    have heLm_face : (getEdge arrB eLm).face = fR := by
      have hltf : (getEdge arrB eLm).face < arrB.faces.size := by
        rw [getEdge_eq arrB heLm_lt]; exact hinv.edge_face_lt _ heLm_lt
      exact hinv.face_sign_inj _ hltf _ hfR (by
        rw [hwfLm.1, hσR]; funext i
        simp [sigmaLeft_apply, sigmaRight_apply, show ¬ Bstar.length ≤ i.1 by omega])
    have hbot_face : (getEdge arrB arrB.botWall).face = fR := by
      have hltf : (getEdge arrB arrB.botWall).face < arrB.faces.size := by
        rw [getEdge_eq arrB hbot_lt]; exact hinv.edge_face_lt _ hbot_lt
      exact hinv.face_sign_inj _ hltf _ hfR (by
        rw [htb.2, hσR]; funext i; simp [sigmaRight_apply])
    have heLm_in : eLm ∈ (arrB.faces[fR]'hfR).edges := by
      have h := hinv.edge_in_owner eLm heLm_lt
      simpa only [← heLm_face, getEdge_eq arrB heLm_lt] using h
    have hbot_in : arrB.botWall ∈ (arrB.faces[fR]'hfR).edges := by
      have h := hinv.edge_in_owner arrB.botWall hbot_lt
      simpa only [← hbot_face, getEdge_eq arrB hbot_lt] using h
    have heR_s : (getEdge arrB eR).pStart = (box.M, -box.Y) := hinv.rightWall_ok.first_start
    have heLm_e : (getEdge arrB eLm).pEnd = (-box.M, -box.Y) := by
      have h := hinv.leftWall_ok.last_end
      have hsub : arrB.leftWall.length - 1 = Bstar.length := by rw [hinv.leftWall_len]; omega
      simpa only [hsub] using h
    have heLm_s : (getEdge arrB eLm).pStart =
        (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M)) := hwfLm.2.2 hm
    have hresR := inner_chain_of_three_walls (eStart := eR) (eOther := eLm) (eHoriz := arrB.botWall)
      hfR rfl heR_in heLm_in hbot_in
      (fun h ↦ by
        have h1 := getEdge_eq arrB heLm_lt ▸ heLm_tag
        have h2 := getEdge_eq arrB heR_lt ▸ heR_tag
        rw [h] at h1; rw [h1] at h2; cases h2)
      (fun h ↦ by
        have h1 := getEdge_eq arrB hbot_lt ▸ hbot_tag
        have h2 := getEdge_eq arrB heR_lt ▸ heR_tag
        rw [h] at h1; rw [h1] at h2; cases h2)
      (fun h ↦ by
        have h1 := getEdge_eq arrB heLm_lt ▸ heLm_tag
        have h2 := getEdge_eq arrB hbot_lt ▸ hbot_tag
        rw [h] at h1; rw [h1] at h2; cases h2)
      (hinv.face_edges_nodup fR hfR) (hinv.face_cyc fR hfR)
      ⟨.left, by rw [getEdge_eq arrB heLm_lt]; exact heLm_tag⟩
      ⟨.bot, by rw [getEdge_eq arrB hbot_lt]; exact hbot_tag⟩
      (fun e he h1 h2 h3 ↦ by
        cases htag : (getEdge arrB e).tag with
        | line i => exact ⟨i, rfl⟩
        | wall w =>
          cases w with
          | right =>
            exact absurd (huniq_wall hfR he heR_in htag
              (by rw [getEdge_eq arrB heR_lt]; exact heR_tag)) h1
          | left =>
            exact absurd (huniq_wall hfR he heLm_in htag
              (by rw [getEdge_eq arrB heLm_lt]; exact heLm_tag)) h2
          | bot =>
            exact absurd (huniq_wall hfR he hbot_in htag
              (by rw [getEdge_eq arrB hbot_lt]; exact hbot_tag)) h3
          | top =>
            obtain ⟨q, hqw, hqc⟩ := no_wall_of_sign hinv hfR he htag
            have h0 := hqc ⟨0, hm⟩
            rw [hσR] at h0
            simp only [sigmaRight_apply, Nat.not_lt_zero, decide_false, Bool.false_eq_true,
              ↓reduceIte,
              Fin.getElem_fin] at h0
            have hb := abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem hm)
              (abs_le.mpr ⟨le_of_lt hqw.2.1, le_of_lt hqw.2.2⟩))
            rw [hqw.1] at h0; linarith)
      (fun e he ⟨i, hi⟩ ↦ by
        have hne := line_edge_pEnd_y_ne_wall hinv hbox (hinv.face_edges_lt fR hfR e he) hi
        refine ⟨fun h ↦ hne.2 (by rw [h, heR_s]), fun h ↦ hne.2 ?_⟩
        rw [h, getEdge_eq arrB hbot_lt, hbot_s])
      (fun h ↦ by
        have h1 := congrArg Prod.fst h
        rw [heLm_e, heR_s] at h1; dsimp only at h1; linarith [hbox.hM])
      (fun h ↦ by
        have h1 := congrArg Prod.fst h
        rw [hwfR.2.1 hm, heLm_s] at h1; dsimp only at h1; linarith [hbox.hM])
    rw [hwfL.2.1 hm, heRm_s] at hresL
    rw [hwfR.2.1 hm, heLm_s] at hresR
    exact ⟨hresL.1, hresL.2, hresR.1, hresR.2⟩
  · -- Case `0 < j < m`: both `fL` and `fR` have a single wall edge.
    simp only [hj0, ↓reduceIte]
    have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    have hord := eval_wall_order hbox (hsort ⟨j - 1, by omega⟩ ⟨j, hj⟩ (by dsimp; omega))
    simp only [Fin.getElem_fin] at hord
    have hresL := inner_chain_of_one_wall (eStart := eL) hfL rfl heL_in
      (hinv.face_edges_nodup fL hfL) (hinv.face_cyc fL hfL)
      (fun h ↦ by
        have h1 := congrArg Prod.snd h
        rw [hwfL.2.1 hj, hwfL.2.2 hj_pos] at h1; dsimp only at h1; linarith [hord.1])
      (fun e he hne ↦ by
        cases htag : (getEdge arrB e).tag with
        | line i => exact ⟨i, rfl⟩
        | wall w =>
          cases w with
          | left =>
            exact absurd (huniq_wall hfL he heL_in htag
              (by rw [getEdge_eq arrB heL_lt]; exact heL_tag)) hne
          | top =>
            obtain ⟨q, hqw, hqc⟩ := no_wall_of_sign hinv hfL he htag
            have hp := hqc ⟨j - 1, by omega⟩
            rw [hσL] at hp
            simp only [sigmaLeft_apply, show ¬ j ≤ j - 1 by omega, decide_false, Bool.false_eq_true,
              ↓reduceIte, Fin.getElem_fin] at hp
            have hb := abs_lt.mp (hbox.eval_abs_lt
              (List.getElem_mem (by omega : j - 1 < Bstar.length))
              (abs_le.mpr ⟨le_of_lt hqw.2.1, le_of_lt hqw.2.2⟩))
            rw [hqw.1] at hp; linarith
          | bot =>
            obtain ⟨q, hqw, hqc⟩ := no_wall_of_sign hinv hfL he htag
            have hp := hqc ⟨j, hj⟩
            rw [hσL] at hp
            simp only [sigmaLeft_apply, le_rfl, decide_true, ↓reduceIte, Fin.getElem_fin] at hp
            have hb := abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem hj)
              (abs_le.mpr ⟨le_of_lt hqw.2.1, le_of_lt hqw.2.2⟩))
            rw [hqw.1] at hp; linarith
          | right =>
            obtain ⟨q, hqw, hqc⟩ := no_wall_of_sign hinv hfL he htag
            have hp1 := hqc ⟨j - 1, by omega⟩
            have hp2 := hqc ⟨j, hj⟩
            rw [hσL] at hp1 hp2
            simp only [sigmaLeft_apply, show ¬ j ≤
              j - 1 by omega, le_rfl, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hp1 hp2
            rw [hqw.1] at hp1 hp2; linarith [hord.2])
    have hresR := inner_chain_of_one_wall (eStart := eR) hfR rfl heR_in
      (hinv.face_edges_nodup fR hfR) (hinv.face_cyc fR hfR)
      (fun h ↦ by
        have h1 := congrArg Prod.snd h
        rw [hwfR.2.1 hj, hwfR.2.2 hj_pos] at h1; dsimp only at h1; linarith [hord.2])
      (fun e he hne ↦ by
        cases htag : (getEdge arrB e).tag with
        | line i => exact ⟨i, rfl⟩
        | wall w =>
          cases w with
          | right =>
            exact absurd (huniq_wall hfR he heR_in htag
              (by rw [getEdge_eq arrB heR_lt]; exact heR_tag)) hne
          | top =>
            obtain ⟨q, hqw, hqc⟩ := no_wall_of_sign hinv hfR he htag
            have hp := hqc ⟨j, hj⟩
            rw [hσR] at hp
            simp only [sigmaRight_apply, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
              Fin.getElem_fin] at hp
            have hb := abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem hj)
              (abs_le.mpr ⟨le_of_lt hqw.2.1, le_of_lt hqw.2.2⟩))
            rw [hqw.1] at hp; linarith
          | bot =>
            obtain ⟨q, hqw, hqc⟩ := no_wall_of_sign hinv hfR he htag
            have hp := hqc ⟨j - 1, by omega⟩
            rw [hσR] at hp
            simp only [sigmaRight_apply, show j - 1 < j by omega, decide_true, ↓reduceIte,
              Fin.getElem_fin] at hp
            have hb := abs_lt.mp (hbox.eval_abs_lt
              (List.getElem_mem (by omega : j - 1 < Bstar.length))
              (abs_le.mpr ⟨le_of_lt hqw.2.1, le_of_lt hqw.2.2⟩))
            rw [hqw.1] at hp; linarith
          | left =>
            obtain ⟨q, hqw, hqc⟩ := no_wall_of_sign hinv hfR he htag
            have hp1 := hqc ⟨j - 1, by omega⟩
            have hp2 := hqc ⟨j, hj⟩
            rw [hσR] at hp1 hp2
            simp only [sigmaRight_apply, show j -
              1 < j by omega, lt_irrefl, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hp1 hp2
            rw [hqw.1] at hp1 hp2; linarith [hord.1])
    rw [hwfL.2.1 hj, hwfL.2.2 hj_pos] at hresL
    rw [hwfR.2.1 hj, hwfR.2.2 hj_pos] at hresR
    exact ⟨hresL.1, hresL.2, hresR.1, hresR.2⟩

/-- All `2m` antipodal faces `(fL j, fR j)` (`0 ≤ j < m`) are pairwise distinct, so the sum of their
face-boundary complexities is at most `arrB.edges.size`. -/
theorem antipodal_faces_nodup {Bstar : List (ℝ × ℝ)} {box : BoundingBox} {arrB : Arrangement}
    {σB : ℕ → (Fin Bstar.length → Bool)} (hinv : ArrInvWith Bstar box arrB σB)
    (hbox : box.Valid Bstar) (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1) :
    let m := Bstar.length
    let fL : ℕ → ℕ := fun j ↦ (getEdge arrB (arrB.leftWall.getD j 0)).face
    let fR : ℕ → ℕ := fun j ↦ (getEdge arrB (arrB.rightWall.getD j 0)).face
    let allF := (List.range m).map fL ++ (List.range m).map fR
    allF.Nodup ∧
    ((List.range m).map (fun j ↦
      (arrB.faces.getD (fL j) ⟨[]⟩).edges.length +
      (arrB.faces.getD (fR j) ⟨[]⟩).edges.length)).sum ≤ arrB.edges.size := by
  dsimp only
  let m := Bstar.length
  let fL : ℕ → ℕ := fun j ↦ (getEdge arrB (arrB.leftWall.getD j 0)).face
  let fR : ℕ → ℕ := fun j ↦ (getEdge arrB (arrB.rightWall.getD j 0)).face
  have hwf := wall_face_signs hinv hbox hsort
  have hσL : ∀ j < m, σB (fL j) = sigmaLeft m j ∧ fL j < arrB.faces.size := fun j hj ↦ by
    have hj' : j < arrB.leftWall.length := by rw [hinv.leftWall_len]; omega
    have heq : arrB.leftWall.getD j 0 = arrB.leftWall[j]'hj' := list_getD_eq _ _ _ hj'
    obtain ⟨hlt, _⟩ := hinv.leftWall_ok.mem_ok (arrB.leftWall[j]'hj') (List.getElem_mem _)
    refine ⟨?_, ?_⟩
    · dsimp only [fL]; rw [heq]; exact (hwf.1 j (by omega)).1
    · dsimp only [fL]; rw [heq, getEdge_eq arrB hlt]; exact hinv.edge_face_lt _ hlt
  have hσR : ∀ j < m, σB (fR j) = sigmaRight m j ∧ fR j < arrB.faces.size := fun j hj ↦ by
    have hj' : j < arrB.rightWall.length := by rw [hinv.rightWall_len]; omega
    have heq : arrB.rightWall.getD j 0 = arrB.rightWall[j]'hj' := list_getD_eq _ _ _ hj'
    obtain ⟨hlt, _⟩ := hinv.rightWall_ok.mem_ok (arrB.rightWall[j]'hj') (List.getElem_mem _)
    refine ⟨?_, ?_⟩
    · dsimp only [fR]; rw [heq]; exact (hwf.2 j (by omega)).1
    · dsimp only [fR]; rw [heq, getEdge_eq arrB hlt]; exact hinv.edge_face_lt _ hlt
  have hndL : ((List.range m).map fL).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have h1 := (hσL a (List.mem_range.mp ha)).1
    have h2 := (hσL b (List.mem_range.mp hb)).1
    rw [hab] at h1
    have heq : sigmaLeft m a = sigmaLeft m b := h1.symm.trans h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval := congrFun heq ⟨a, List.mem_range.mp ha⟩
      simp [sigmaLeft_apply, show ¬ b ≤ a by omega] at hval
    · have hval := congrFun heq ⟨b, List.mem_range.mp hb⟩
      simp [sigmaLeft_apply, show ¬ a ≤ b by omega] at hval
  have hndR : ((List.range m).map fR).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have h1 := (hσR a (List.mem_range.mp ha)).1
    have h2 := (hσR b (List.mem_range.mp hb)).1
    rw [hab] at h1
    have heq : sigmaRight m a = sigmaRight m b := h1.symm.trans h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval := congrFun heq ⟨a, List.mem_range.mp ha⟩
      simp [sigmaRight_apply, hlt] at hval
    · have hval := congrFun heq ⟨b, List.mem_range.mp hb⟩
      simp [sigmaRight_apply, hgt] at hval
  have hdisj : List.Disjoint ((List.range m).map fL) ((List.range m).map fR) := by
    intro f hf1 hf2
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hf2
    have h1 := (hσL a (List.mem_range.mp ha)).1
    have h2 := (hσR b (List.mem_range.mp hb)).1
    rw [hfab] at h2
    have hval := congrFun (h1.symm.trans h2) ⟨m - 1, by omega⟩
    have ha_lt := List.mem_range.mp ha
    have hb_lt := List.mem_range.mp hb
    simp [sigmaLeft_apply, sigmaRight_apply, show a ≤
      m - 1 by omega, show ¬ m - 1 < b by omega] at hval
  have hnd_all : ((List.range m).map fL ++ (List.range m).map fR).Nodup :=
    List.nodup_append.mpr ⟨hndL, hndR, fun _ ha _ hb h ↦ hdisj (h ▸ ha) hb⟩
  refine ⟨hnd_all, ?_⟩
  set allF := (List.range m).map fL ++ (List.range m).map fR
  have hlt_all : ∀ f ∈ allF, f < arrB.faces.size := fun f hf ↦ by
    rcases List.mem_append.mp hf with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1; exact (hσL a (List.mem_range.mp ha)).2
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2; exact (hσR b (List.mem_range.mp hb)).2
  have hsum_eq :
      ((List.range m).map (fun j ↦
        (arrB.faces.getD (fL j) ⟨[]⟩).edges.length +
        (arrB.faces.getD (fR j) ⟨[]⟩).edges.length)).sum =
      (allF.flatMap (fun f ↦ (arrB.faces.getD f ⟨[]⟩).edges)).length := by
    have hadd : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ),
        (l.map (fun x ↦ g1 x + g2 x)).sum = (l.map g1).sum + (l.map g2).sum := by
      intro l g1 g2; induction l with | nil => simp | cons x xs ih => simp [ih]; omega
    rw [hadd, List.length_flatMap]
    simp only [allF, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rw [hsum_eq]
  set allE := allF.flatMap (fun f ↦ (arrB.faces.getD f ⟨[]⟩).edges)
  have hnd_E : allE.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · have hfl := hlt_all f hf
      simpa [Array.getD, hfl] using hinv.face_edges_nodup f hfl
    · exact hnd_all.imp_of_mem fun {f1 f2} hf1 hf2 hne ↦ by
        have h1 := hlt_all f1 hf1; have h2 := hlt_all f2 hf2
        refine List.disjoint_left.mpr fun e he1 he2 ↦ ?_
        have ho1 := hinv.face_edges_owner f1 h1 e (by simpa [Array.getD, h1] using he1)
        have ho2 := hinv.face_edges_owner f2 h2 e (by simpa [Array.getD, h2] using he2)
        exact hne (ho1.symm.trans ho2)
  have hsub : allE.toFinset ⊆ Finset.range arrB.edges.size := fun e he ↦ by
    rw [List.mem_toFinset, List.mem_flatMap] at he
    obtain ⟨f, hf, hef⟩ := he
    have hfl := hlt_all f hf
    exact Finset.mem_range.mpr (hinv.face_edges_lt f hfl e (by simpa [Array.getD, hfl] using hef))
  rw [← List.toFinset_card_of_nodup hnd_E]
  simpa [Finset.card_range] using Finset.card_le_card hsub

/-! ### Section 3: Splitting-Line Crossing Uniqueness and Sub-Chain Walk Bound -/

/-- Helper: if `r` crosses exactly `1` edge among `walls` (the wall complement of `chain` on `f`),
then `r` crosses exactly `1` edge of `chain`. -/
private lemma splitLine_chain_cross_eq_one {L : List (ℝ × ℝ)} {box : BoundingBox}
    {arr : Arrangement} {σ : ℕ → (Fin L.length → Bool)}
    (hinv : ArrInvWith L box arr σ) (hbox : box.Valid L)
    {f : ℕ} (hf : f < arr.faces.size) {walls chain : List ℕ} {pA pB r : ℝ × ℝ}
    (hc : InnerChainOK arr f pA pB walls chain)
    (hav : ∀ e ∈ arr.faces[f].edges,
      lineSign r (getEdge arr e).pStart ≠ 0 ∧ lineSign r (getEdge arr e).pEnd ≠ 0)
    (hwall_one : (walls.filter (fun e ↦
      decProp (lineSign r (getEdge arr e).pStart * lineSign r (getEdge arr e).pEnd < 0))).length =
      1) :
    (chain.filter (fun e ↦
      decProp (lineSign r (getEdge arr e).pStart * lineSign r (getEdge arr e).pEnd < 0))).length =
      1 := by
  set p : ℕ → Bool := fun e ↦
    decProp (lineSign r (getEdge arr e).pStart * lineSign r (getEdge arr e).pEnd < 0)
  have htot := face_crossings_zero_or_two hinv hbox hf r hav
  dsimp only at htot
  have hsplit_len : (arr.faces[f].edges.filter p).length =
      ((arr.faces[f].edges.filter (fun e ↦ decide (e ∈ chain))).filter p).length +
      ((arr.faces[f].edges.filter (fun e ↦ decide (e ∉ chain))).filter p).length := by
    have haux : ∀ (l : List ℕ) (q : ℕ → Bool),
        (l.filter p).length =
        ((l.filter q).filter p).length + ((l.filter (fun x ↦ !q x)).filter p).length := by
      intro l q
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        cases hq : q x
        · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.filter_cons]
          cases hp : p x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
          cases hp : p x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have h := haux arr.faces[f].edges (fun e ↦ decide (e ∈ chain))
    have hneg : (fun e ↦ !decide (e ∈ chain)) = (fun e ↦ decide (e ∉ chain)) := by
      funext e; simp
    rwa [hneg] at h
  have hperm_c : (arr.faces[f].edges.filter (fun e ↦ decide (e ∈ chain))).Perm chain := by
    rw [List.perm_ext_iff_of_nodup ((hinv.face_edges_nodup f hf).filter _) hc.nodup]
    intro e
    simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro he; have := hc.sub_face e he; simpa [Array.getD, hf] using this
  have hlen_c : ((arr.faces[f].edges.filter (fun e ↦ decide (e ∈ chain))).filter p).length =
      (chain.filter p).length := (hperm_c.filter p).length_eq
  have hwp : (arr.faces[f].edges.filter (fun e ↦ decide (e ∉ chain))).Perm walls := by
    simpa [Array.getD, hf] using hc.walls_perm
  have hlen_w : ((arr.faces[f].edges.filter (fun e ↦ decide (e ∉ chain))).filter p).length = 1 :=
    (hwp.filter p).length_eq.trans hwall_one
  rw [hlen_c, hlen_w] at hsplit_len
  dsimp only [p] at hsplit_len
  rcases htot with h0 | h2
  · rw [h0] at hsplit_len; omega
  · rw [h2] at hsplit_len; exact Nat.succ.inj hsplit_len.symm

/-- **Splitting-Line Crossing Uniqueness**: for slope-sorted `B*` (`0 < B*.length`), `j < m`, and
any red line `r ∈ R*` with `isSplitLine B* j r = true` avoiding all vertices of `fL j` and `fR j`,
`r` has opposite signs at `pA` and `qA`, opposite signs at the two endpoints of `P_j` and of `Q_j`,
and strictly crosses BOTH inner chains `P_j` and `Q_j` **exactly once**. -/
theorem splitLine_crosses_inner_chain_unique {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {arrB : Arrangement} {σB : ℕ → (Fin Bstar.length → Bool)}
    (hinv : ArrInvWith Bstar box arrB σB) (hbox : box.Valid (Bstar ++ Rstar))
    (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    {j : ℕ} (hj : j < Bstar.length) {rIdx : Fin Rstar.length}
    (hsplit : isSplitLine Bstar j Rstar[rIdx] = true)
    (havL : ∀ e ∈ (arrB.faces.getD
      (getEdge arrB (arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega))).face ⟨[]⟩).edges,
      lineSign Rstar[rIdx] (getEdge arrB e).pStart ≠ 0 ∧
      lineSign Rstar[rIdx] (getEdge arrB e).pEnd ≠ 0)
    (havR : ∀ e ∈ (arrB.faces.getD
      (getEdge arrB (arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega))).face ⟨[]⟩).edges,
      lineSign Rstar[rIdx] (getEdge arrB e).pStart ≠ 0 ∧
      lineSign Rstar[rIdx] (getEdge arrB e).pEnd ≠ 0) :
    let r := Rstar[rIdx]
    let eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
    let eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
    let chainL := (extractInnerChainM arrB eL).ret
    let chainR := (extractInnerChainM arrB eR).ret
    let pA : ℝ × ℝ := (-box.M, affEval Bstar[j] (-box.M))
    let pB : ℝ × ℝ :=
      if j = 0 then (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M)
      else (-box.M, affEval (Bstar[j - 1]'(by omega)) (-box.M))
    let qA : ℝ × ℝ := (box.M, affEval Bstar[j] box.M)
    let qB : ℝ × ℝ :=
      if j = 0 then (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M))
      else (box.M, affEval (Bstar[j - 1]'(by omega)) box.M)
    lineSign r pA * lineSign r qA < 0 ∧
    lineSign r pA * lineSign r pB < 0 ∧
    lineSign r qA * lineSign r qB < 0 ∧
    (chainL.filter (fun e ↦
      decProp (lineSign r (getEdge arrB e).pStart * lineSign r (getEdge arrB e).pEnd < 0))).length =
      1 ∧
    (chainR.filter (fun e ↦
      decProp (lineSign r (getEdge arrB e).pStart * lineSign r (getEdge arrB e).pEnd < 0))).length =
      1 := by
  dsimp only
  set r := Rstar[rIdx]
  set eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
  set eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
  have hboxB : box.Valid Bstar := BoundingBox.Valid.of_append_left hbox
  have hspec := extractInnerChainM_antipodal_spec hinv hboxB hm hsort hj
  dsimp only at hspec
  obtain ⟨hfL, hfR, _, _, hcL, _, hcR, _⟩ := hspec
  have hgetL : arrB.faces.getD (getEdge arrB eL).face ⟨[]⟩ =
      arrB.faces[(getEdge arrB eL).face]'hfL := by
    unfold Array.getD; split_ifs with h
    · rfl
    · exact absurd hfL h
  have hgetR : arrB.faces.getD (getEdge arrB eR).face ⟨[]⟩ =
      arrB.faces[(getEdge arrB eR).face]'hfR := by
    unfold Array.getD; split_ifs with h
    · rfl
    · exact absurd hfR h
  rw [hgetL] at havL
  rw [hgetR] at havR
  have hwf := wall_face_signs hinv hboxB hsort
  have hwfL := hwf.1 j (by omega); have hwfR := hwf.2 j (by omega)
  dsimp only at hwfL hwfR
  have heval_cmp : ∀ (i : ℕ) (hi : i < Bstar.length),
      (r.1 < Bstar[i].1 →
        affEval Bstar[i] (-box.M) < affEval r (-box.M) ∧
        affEval r box.M < affEval Bstar[i] box.M) ∧
      (Bstar[i].1 < r.1 →
        affEval r (-box.M) < affEval Bstar[i] (-box.M) ∧
        affEval Bstar[i] box.M < affEval r box.M) := by
    intro i hi
    have hi_app : (Bstar ++ Rstar)[i]'(by rw [List.length_append]; omega) = Bstar[i] :=
      List.getElem_append_left hi
    have hr_app : (Bstar ++ Rstar)[Bstar.length + rIdx.1]'(by rw [List.length_append]; omega) =
        r := by
      rw [List.getElem_append_right (by omega)]; simp [r]
    constructor
    · intro hlt
      have h := eval_wall_order hbox
        (i := ⟨Bstar.length + rIdx.1, by rw [List.length_append]; omega⟩)
        (j := ⟨i, by rw [List.length_append]; omega⟩) (by simpa [hi_app, hr_app] using hlt)
      simpa [hi_app, hr_app] using h
    · intro hlt
      have h := eval_wall_order hbox
        (i := ⟨i, by rw [List.length_append]; omega⟩)
        (j := ⟨Bstar.length + rIdx.1, by rw [List.length_append]; omega⟩)
        (by simpa [hi_app, hr_app] using hlt)
      simpa [hi_app, hr_app] using h
  have hr_mem : r ∈ Bstar ++ Rstar := List.mem_append_right _ (List.getElem_mem rIdx.2)
  have hM0 : 0 < box.M := by linarith [hbox.hM]
  have hr_yL := abs_lt.mp (hbox.eval_abs_lt hr_mem (by rw [abs_neg, abs_of_pos hM0]))
  have hr_yR := abs_lt.mp (hbox.eval_abs_lt hr_mem (by rw [abs_of_pos hM0]))
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte] at hcL hcR ⊢
    simp only [isSplitLine_zero, decProp_eq_true, list_getD_eq Bstar 0 (0, 0) hm,
      list_getD_eq Bstar (Bstar.length - 1) (0, 0) (by omega)] at hsplit
    have hsigns :
        (lineSign r (-box.M, affEval Bstar[0] (-box.M)) < (0 : ℝ) ∧
         (0 : ℝ) < lineSign r (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M) ∧
         (0 : ℝ) < lineSign r (box.M, affEval Bstar[0] box.M) ∧
         lineSign r (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M)) < (0 : ℝ)) ∨
        ((0 : ℝ) < lineSign r (-box.M, affEval Bstar[0] (-box.M)) ∧
         lineSign r (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M) < (0 : ℝ) ∧
         lineSign r (box.M, affEval Bstar[0] box.M) < (0 : ℝ) ∧
         (0 : ℝ) < lineSign r (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M))) := by
      have hle0m : Bstar[0].1 ≤ (Bstar[Bstar.length - 1]'(by omega)).1 := by
        rcases eq_or_lt_of_le (Nat.zero_le (Bstar.length - 1)) with h | h
        · simp [← h]
        · exact le_of_lt (hsort ⟨0, hm⟩ ⟨Bstar.length - 1, by omega⟩ h)
      rcases hsplit with hlt0 | hgtM
      · have h1 := (heval_cmp 0 hm).1 hlt0
        have h2 := (heval_cmp (Bstar.length - 1) (by omega)).1 (lt_of_lt_of_le hlt0 hle0m)
        exact Or.inl ⟨sub_neg.mpr h1.1, sub_pos.mpr h2.2, sub_pos.mpr h1.2, sub_neg.mpr h2.1⟩
      · have h1 := (heval_cmp 0 hm).2 (lt_of_le_of_lt hle0m hgtM)
        have h2 := (heval_cmp (Bstar.length - 1) (by omega)).2 hgtM
        exact Or.inr ⟨sub_pos.mpr h1.1, sub_neg.mpr h2.2, sub_neg.mpr h1.2, sub_pos.mpr h2.1⟩
    have hprod :
        lineSign r (-box.M, affEval Bstar[0] (-box.M)) *
          lineSign r (box.M, affEval Bstar[0] box.M) < 0 ∧
        lineSign r (-box.M, affEval Bstar[0] (-box.M)) *
          lineSign r (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M) < 0 ∧
        lineSign r (box.M, affEval Bstar[0] box.M) *
          lineSign r (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M)) < 0 := by
      rcases hsigns with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    obtain ⟨htop_lt, _, htop_s, htop_e⟩ := hinv.topWall_ok
    obtain ⟨hbot_lt, _, hbot_s, hbot_e⟩ := hinv.botWall_ok
    refine ⟨hprod.1, hprod.2.1, hprod.2.2, ?_, ?_⟩
    · refine splitLine_chain_cross_eq_one hinv hboxB hfL hcL havL ?_
      have hwfRm := hwf.2 Bstar.length le_rfl; dsimp only at hwfRm
      have hsL : (getEdge arrB (arrB.leftWall[0]'(by rw [hinv.leftWall_len]; omega))).pStart =
          (-box.M, box.Y) := hinv.leftWall_ok.first_start
      have heL' : (getEdge arrB (arrB.leftWall[0]'(by rw [hinv.leftWall_len]; omega))).pEnd =
          (-box.M, affEval Bstar[0] (-box.M)) := hwfL.2.1 hm
      have hsRm : (getEdge arrB (arrB.rightWall[Bstar.length]'(by
          rw [hinv.rightWall_len]; omega))).pStart =
          (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M) := hwfRm.2.2 hm
      have heRm' : (getEdge arrB (arrB.rightWall[Bstar.length]'(by
          rw [hinv.rightWall_len]; omega))).pEnd = (box.M, box.Y) := by
        have h := hinv.rightWall_ok.last_end
        have hsub : arrB.rightWall.length - 1 = Bstar.length := by rw [hinv.rightWall_len]; omega
        simpa only [hsub] using h
      have hsTop : (getEdge arrB arrB.topWall).pStart = (box.M, box.Y) := by
        rw [getEdge_eq arrB htop_lt]; exact htop_s
      have heTop : (getEdge arrB arrB.topWall).pEnd = (-box.M, box.Y) := by
        rw [getEdge_eq arrB htop_lt]; exact htop_e
      have hposL : 0 < lineSign r (-box.M, box.Y) := by
        simp only [lineSign_eq_sub]; linarith [hr_yL.2]
      have hposR : 0 < lineSign r (box.M, box.Y) := by
        simp only [lineSign_eq_sub]; linarith [hr_yR.2]
      simp only [List.filter_cons, List.filter_nil, hsL, heL', hsRm, heRm', hsTop, heTop]
      have htop_f : ¬ lineSign r (box.M, box.Y) * lineSign r (-box.M, box.Y) < 0 := by nlinarith
      rcases hsigns with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · have hc1 : lineSign r (-box.M, box.Y) *
            lineSign r (-box.M, affEval Bstar[0] (-box.M)) < 0 := by nlinarith
        have hc2 : ¬ lineSign r (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M) *
            lineSign r (box.M, box.Y) < 0 := by nlinarith
        simp [hc1, hc2, htop_f]
      · have hc1 : ¬ lineSign r (-box.M, box.Y) *
            lineSign r (-box.M, affEval Bstar[0] (-box.M)) < 0 := by nlinarith
        have hc2 : lineSign r (box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) box.M) *
            lineSign r (box.M, box.Y) < 0 := by nlinarith
        simp [hc1, hc2, htop_f]
    · refine splitLine_chain_cross_eq_one hinv hboxB hfR hcR havR ?_
      have hwfLm := hwf.1 Bstar.length le_rfl; dsimp only at hwfLm
      have hsR : (getEdge arrB (arrB.rightWall[0]'(by rw [hinv.rightWall_len]; omega))).pStart =
          (box.M, -box.Y) := hinv.rightWall_ok.first_start
      have heR' : (getEdge arrB (arrB.rightWall[0]'(by rw [hinv.rightWall_len]; omega))).pEnd =
          (box.M, affEval Bstar[0] box.M) := hwfR.2.1 hm
      have hsLm : (getEdge arrB (arrB.leftWall[Bstar.length]'(by
          rw [hinv.leftWall_len]; omega))).pStart =
          (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M)) := hwfLm.2.2 hm
      have heLm' : (getEdge arrB (arrB.leftWall[Bstar.length]'(by
          rw [hinv.leftWall_len]; omega))).pEnd = (-box.M, -box.Y) := by
        have h := hinv.leftWall_ok.last_end
        have hsub : arrB.leftWall.length - 1 = Bstar.length := by rw [hinv.leftWall_len]; omega
        simpa only [hsub] using h
      have hsBot : (getEdge arrB arrB.botWall).pStart = (-box.M, -box.Y) := by
        rw [getEdge_eq arrB hbot_lt]; exact hbot_s
      have heBot : (getEdge arrB arrB.botWall).pEnd = (box.M, -box.Y) := by
        rw [getEdge_eq arrB hbot_lt]; exact hbot_e
      have hnegL : lineSign r (-box.M, -box.Y) < 0 := by
        simp only [lineSign_eq_sub]; linarith [hr_yL.1]
      have hnegR : lineSign r (box.M, -box.Y) < 0 := by
        simp only [lineSign_eq_sub]; linarith [hr_yR.1]
      simp only [List.filter_cons, List.filter_nil, hsR, heR', hsLm, heLm', hsBot, heBot]
      have hbot_f : ¬ lineSign r (-box.M, -box.Y) * lineSign r (box.M, -box.Y) < 0 := by nlinarith
      rcases hsigns with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩
      · have hc1 : lineSign r (box.M, -box.Y) *
            lineSign r (box.M, affEval Bstar[0] box.M) < 0 := by nlinarith
        have hc2 : ¬ lineSign r (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M)) *
            lineSign r (-box.M, -box.Y) < 0 := by nlinarith
        simp [hc1, hc2, hbot_f]
      · have hc1 : ¬ lineSign r (box.M, -box.Y) *
            lineSign r (box.M, affEval Bstar[0] box.M) < 0 := by nlinarith
        have hc2 : lineSign r (-box.M, affEval (Bstar[Bstar.length - 1]'(by omega)) (-box.M)) *
            lineSign r (-box.M, -box.Y) < 0 := by nlinarith
        simp [hc1, hc2, hbot_f]
  · -- Case `0 < j < m`: `B*[j - 1].1 < r.1 < B*[j].1`.
    simp only [hj0, ↓reduceIte] at hcL hcR ⊢
    have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    simp only [isSplitLine_of_ne_zero Bstar hj0, decProp_eq_true,
      list_getD_eq Bstar (j - 1) (0, 0) (by omega), list_getD_eq Bstar j (0, 0) hj] at hsplit
    have hprev := (heval_cmp (j - 1) (by omega)).2 hsplit.1
    have hcur := (heval_cmp j hj).1 hsplit.2
    have hpA_neg : lineSign r (-box.M, affEval Bstar[j] (-box.M)) < 0 := by
      simp only [lineSign_eq_sub]; linarith [hcur.1]
    have hpB_pos : 0 < lineSign r (-box.M, affEval (Bstar[j - 1]'(by omega)) (-box.M)) := by
      simp only [lineSign_eq_sub]; linarith [hprev.1]
    have hqA_pos : 0 < lineSign r (box.M, affEval Bstar[j] box.M) := by
      simp only [lineSign_eq_sub]; linarith [hcur.2]
    have hqB_neg : lineSign r (box.M, affEval (Bstar[j - 1]'(by omega)) box.M) < 0 := by
      simp only [lineSign_eq_sub]; linarith [hprev.2]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
    · refine splitLine_chain_cross_eq_one hinv hboxB hfL hcL havL ?_
      simp only [List.filter_cons, List.filter_nil, hwfL.2.2 hj_pos, hwfL.2.1 hj]
      have hcr : lineSign r (-box.M, affEval (Bstar[j - 1]'(by omega)) (-box.M)) *
          lineSign r (-box.M, affEval Bstar[j] (-box.M)) < 0 := by nlinarith
      simp [hcr]
    · refine splitLine_chain_cross_eq_one hinv hboxB hfR hcR havR ?_
      simp only [List.filter_cons, List.filter_nil, hwfR.2.2 hj_pos, hwfR.2.1 hj]
      have hcr : lineSign r (box.M, affEval (Bstar[j - 1]'(by omega)) box.M) *
          lineSign r (box.M, affEval Bstar[j] box.M) < 0 := by nlinarith
      simp [hcr]

/-- **Per-Face Sub-Chain Crossing Bound**: walking any duplicate-free sub-chain `chain` of a face
`f` of `arrB` inside `arrBR` via `walkSubChainM` takes at most `chain.length + 2 * Rstar.length`
ticks (since every line of `Rstar` strictly crosses at most `2` edges of `f`). -/
theorem chain_total_crossings_le {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {arrB arrBR : Arrangement} {σB : ℕ → (Fin Bstar.length → Bool)}
    (hinv : ArrInvWith Bstar box arrB σB) (hbox : box.Valid Bstar)
    (hm : MultiRefines Bstar Rstar arrB arrBR)
    {f : ℕ} (hf : f < arrB.faces.size) {chain : List ℕ}
    (hnd : chain.Nodup) (hsub : ∀ e ∈ chain, e ∈ arrB.faces[f].edges) :
    (chain.map (fun e ↦ (walkSubChainM arrBR Bstar.length arrBR.edges.size e).time)).sum ≤
      chain.length + 2 * Rstar.length := by
  have he_lt : ∀ e ∈ chain, e < arrB.edges.size := fun e he ↦
    hinv.face_edges_lt f hf e (hsub e he)
  have hlen_e : ∀ e ∈ chain,
      (walkSubChainM arrBR Bstar.length arrBR.edges.size e).ret.length ≤
        ((List.range Rstar.length).filter (fun k ↦
          decProp (lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pStart *
            lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pEnd < 0))).length := by
    intro e he
    have hw := walkSubChainM_spec hm (he_lt e he)
    dsimp only at hw
    set res := (walkSubChainM arrBR Bstar.length arrBR.edges.size e).ret
    set idxL := res.map (fun x ↦ x.1 - Bstar.length)
    have hnd_idx : idxL.Nodup := by
      have hnd1 := hw.2.2.2.1
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [idxL, List.length_map] at ha hb
      simp only [idxL, List.getElem_map] at hab
      obtain ⟨ja, hja, _⟩ := hw.2.1 a ha
      obtain ⟨jb, hjb, _⟩ := hw.2.1 b hb
      have hsame : (res.map Prod.fst)[a]'(by simp [ha]) =
          (res.map Prod.fst)[b]'(by simp [hb]) := by
        simp only [List.getElem_map]
        dsimp only [res] at hab ⊢
        rw [hja, hjb] at hab ⊢
        omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp hsame)
    have hsub_idx : idxL.toFinset ⊆
        ((List.range Rstar.length).filter (fun k ↦
          decProp (lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pStart *
            lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pEnd < 0))).toFinset := by
      intro k hk
      rw [List.mem_toFinset] at hk ⊢
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      obtain ⟨a, ha, hget⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj_eq, _⟩ := hw.2.1 a ha
      rw [hget] at hj_eq
      have hsub_eq : x.1 - Bstar.length = j.1 := by omega
      rw [hsub_eq, List.mem_filter, List.mem_range, decProp_eq_true,
        list_getD_eq Rstar j.1 (0, 0) j.2]
      refine ⟨j.2, ?_⟩
      have hcr := (hw.2.2.2.2 j).2.2.mp ⟨x.2, by rwa [← hj_eq]⟩
      simp only [Fin.getElem_fin] at hcr
      rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    have hcard := Finset.card_le_card hsub_idx
    rw [List.toFinset_card_of_nodup hnd_idx,
      List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard
    simpa [idxL] using hcard
  have hsum_step :
      (chain.map (fun e ↦ (walkSubChainM arrBR Bstar.length arrBR.edges.size e).time)).sum ≤
      chain.length +
      (chain.map (fun e ↦
        ((List.range Rstar.length).filter (fun k ↦
          decProp (lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pStart *
            lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pEnd < 0))).length)).sum := by
    have haux : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ), (∀ x ∈ l, f1 x ≤ f2 x + 1) →
        (l.map f1).sum ≤ l.length + (l.map f2).sum := by
      intro l f1 f2 hle
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hle x (by simp)
        have h2 := ih (fun y hy ↦ hle y (List.mem_cons_of_mem _ hy))
        omega
    refine haux chain _ _ fun e he ↦ ?_
    have ht := (walkSubChainM_spec hm (he_lt e he)).1
    have hl := hlen_e e he
    omega
  have hswap : ∀ (l1 l2 : List ℕ) (P : ℕ → ℕ → Bool),
      (l1.map (fun x ↦ (l2.filter (fun y ↦ P x y)).length)).sum =
      (l2.map (fun y ↦ (l1.filter (fun x ↦ P x y)).length)).sum := by
    intro l1 l2 P
    induction l1 with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
      symm
      induction l2 with | nil => rfl | cons _ _ _ => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hstep : ∀ (l : List ℕ),
          (l.filter (fun y ↦ P a y)).length +
            (l.map (fun y ↦ (rest.filter (fun x ↦ P x y)).length)).sum =
          (l.map (fun y ↦ ((a :: rest).filter (fun x ↦ P x y)).length)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons y ys ihl =>
          rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.filter_cons]
          cases hpa : P a y <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      exact hstep l2
  rw [hswap] at hsum_step
  have hbound_r :
      ((List.range Rstar.length).map (fun k ↦
        (chain.filter (fun e ↦
          decProp (lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pStart *
            lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pEnd < 0))).length)).sum ≤
      2 * Rstar.length := by
    have hle2 : ∀ k ∈ List.range Rstar.length,
        (chain.filter (fun e ↦
          decProp (lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pStart *
            lineSign (Rstar.getD k (0, 0)) (getEdge arrB e).pEnd < 0))).length ≤ 2 := by
      intro k hk
      have hk_lt : k < Rstar.length := List.mem_range.mp hk
      rw [list_getD_eq Rstar k (0, 0) hk_lt]
      have hav : ∀ e ∈ arrB.faces[f].edges,
          lineSign Rstar[k] (getEdge arrB e).pStart ≠ 0 ∧
          lineSign Rstar[k] (getEdge arrB e).pEnd ≠ 0 := fun e he ↦ by
        have hw := walkSubChainM_spec hm (hinv.face_edges_lt f hf e he)
        exact ⟨(hw.2.2.2.2 ⟨k, hk_lt⟩).1, (hw.2.2.2.2 ⟨k, hk_lt⟩).2.1⟩
      have h02 := face_crossings_zero_or_two hinv hbox hf Rstar[k] hav
      dsimp only at h02
      have hsub_f : (chain.filter (fun e ↦
          decProp (lineSign Rstar[k] (getEdge arrB e).pStart *
            lineSign Rstar[k] (getEdge arrB e).pEnd < 0))).toFinset ⊆
          (arrB.faces[f].edges.filter (fun e ↦
          decProp (lineSign Rstar[k] (getEdge arrB e).pStart *
            lineSign Rstar[k] (getEdge arrB e).pEnd < 0))).toFinset := by
        intro e he
        rw [List.mem_toFinset, List.mem_filter] at he ⊢
        exact ⟨hsub e he.1, he.2⟩
      have hcard := Finset.card_le_card hsub_f
      rw [List.toFinset_card_of_nodup (hnd.filter _),
        List.toFinset_card_of_nodup ((hinv.face_edges_nodup f hf).filter _)] at hcard
      rcases h02 with h0 | h2 <;> omega
    have hsum_le : ∀ (l : List ℕ) (g : ℕ → ℕ), (∀ x ∈ l, g x ≤ 2) →
        (l.map g).sum ≤ 2 * l.length := by
      intro l g hg
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hg x (by simp)
        have h2 := ih (fun y hy ↦ hg y (List.mem_cons_of_mem _ hy))
        omega
    simpa [List.length_range] using hsum_le (List.range Rstar.length) _ hle2
  omega

end Papers.arxiv_2401_02897
