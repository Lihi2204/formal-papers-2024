/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03113.EndsAndSepmax
public import Papers.arxiv_2409_03113.SeparationFixedResults

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Primrec.Code
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card

/-!
# Sphere-Boundary Computability and Minimal-Subset Counting Helpers

Provides primitive-recursive subset enumeration (`listSublists`, `allSubsetsFinset`,
`minimalInList`, `countMinimalInList`, `pairwiseDisjointBool`), uniform partial-recursive
computation of sphere-boundary edge sets $E_r$ (`trySphereEdges`, `sphereEdgesCode`,
`edgeSubsetGraphCode`), existence of large-radius $E_{r_0} \in \mathbf{Sepmax}(G)$
(`exists_pos_metricSphereEdges_mem_sepmax`), and the finite minimal-subset counting equivalences
supporting Theorem 3.14 (`\label{ends+sep=sepmax}`, `main.tex`,
L564–595) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `listSublists`, `allSubsetsFinset`, `minimalInList`, `countMinimalInList`, `pairwiseDisjointBool`:
  primitive-recursive list/finset subset enumeration, inclusion-minimal filtering, and pairwise
  disjointness checking.
* `trySphereEdges`, `sphereEdgesCode`, `partrec_sphereEdgesCode`, `sphereEdgesCode_eq`,
  `edgeSubsetGraphCode`, `partrec_edgeSubsetGraphCode`, `edgeSubsetGraphCode_eq`: uniform bounded
  and partial-recursive sphere-boundary computation and edge-subset checking.
* `exists_pos_metricSphereEdges_mem_sepmax`, `countMinimalInList_eq_ends_toNat`,
  `exists_pairwiseDisjoint_sublist_iff_mem_sepmax`: combinatorial and counting characterizations for
  $E_r \in \mathbf{Sepmax}(G)$ and $\mathbf{Ends}(G)$.
-/

public section

open Encodable Denumerable Set Function
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Primitive Recursive Subset Enumeration -/

section SubsetEnumeration

open Primrec (fst snd const pair eq ite option_some option_bind option_map list_cons
  list_append list_length list_foldr list_foldl list_map list_range list_reverse
  nat_add nat_sub nat_max)

/-- Primitive-recursive enumeration of all sublists of a list. -/
def listSublists {α : Type*} (l : List α) : List (List α) :=
  l.foldr (fun x acc ↦ acc ++ acc.map (x :: ·)) [[]]

theorem listSublists_def {α : Type*} (l : List α) :
    listSublists l = l.foldr (fun x acc ↦ acc ++ acc.map (x :: ·)) [[]] := by rw [listSublists]

theorem primrec_listSublists {α : Type*} [Primcodable α] :
    Primrec (listSublists (α := α)) :=
  have hmap : Primrec₂ fun (_ : List α) (p : α × List (List α)) ↦ p.2.map (p.1 :: ·) :=
    (list_map (snd.comp snd) (list_cons.comp (fst.comp (snd.comp fst)) snd).to₂).to₂
  have hstep : Primrec₂ fun (_ : List α) (p : α × List (List α)) ↦
      p.2 ++ p.2.map (p.1 :: ·) :=
    (list_append.comp (snd.comp snd) hmap).to₂
  (list_foldr Primrec.id (const [[]]) hstep).of_eq fun _ ↦ rfl

theorem mem_listSublists_iff {α : Type*} {l s : List α} :
    s ∈ listSublists l ↔ s.Sublist l := by
  induction l generalizing s with
  | nil => simp [listSublists]
  | cons x xs ih =>
    simp only [listSublists, List.foldr_cons, List.mem_append, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (hs | ⟨s', hs', rfl⟩)
      · exact (ih.mp hs).cons x
      · exact (ih.mp hs').cons_cons x
    · intro hs
      cases hs with
      | cons _ hs' => exact .inl (ih.mpr hs')
      | cons_cons _ hs' => exact .inr ⟨_, ih.mpr hs', rfl⟩

/-- List of all `Sym2NatFinset` subsets of `Er`. -/
def allSubsetsFinset (Er : Sym2NatFinset) : List Sym2NatFinset :=
  (listSublists (finsetToList Er)).map List.toFinset

theorem allSubsetsFinset_def (Er : Sym2NatFinset) :
    allSubsetsFinset Er = (listSublists (finsetToList Er)).map List.toFinset := by
  rw [allSubsetsFinset]

theorem primrec_allSubsetsFinset : Primrec allSubsetsFinset :=
  list_map (primrec_listSublists.comp primrec_finsetToList) (primrec_listToFinset.comp snd)

@[simp]
theorem mem_allSubsetsFinset_iff {Er F : Sym2NatFinset} :
    F ∈ allSubsetsFinset Er ↔ F ⊆ Er := by
  simp only [allSubsetsFinset, List.mem_map, mem_listSublists_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩ e he
    exact mem_finsetToList.mp (hs.mem (List.mem_toFinset.mp he))
  · intro hFE
    refine ⟨(finsetToList Er).filter fun e ↦ decide (e ∈ F), List.filter_sublist, ?_⟩
    ext e
    simp only [List.mem_toFinset, List.mem_filter, mem_finsetToList, decide_eq_true_iff]
    exact ⟨fun h ↦ h.2, fun he ↦ ⟨hFE he, he⟩⟩

end SubsetEnumeration

/-! ### 2. Effective Sphere-Boundary Edges $E_r$ and Edge-Subset Checking -/

section SphereEdgesComputable

open Primrec (fst snd const pair eq ite option_some option_bind option_map nat_add)

/-- Stage-`s` bounded evaluator computing the sphere-boundary edge set $E_r$ around
`sInf G.verts`. -/
def trySphereEdges (cs : CS) : ℕ → Option Sym2NatFinset
  | 0 => some ∅
  | m + 1 =>
    (tryMinVert cs).bind fun v₀ ↦
      (tryInducedBallEdges cs v₀ (m + 1)).bind fun bs ↦
        (tryBfsVerts (cs, []) v₀ m).map fun vsPrev ↦
          (bs.filter fun e ↦
            let p := sym2NatEquiv e
            let a := p.1
            let b := p.1 + p.2
            (decide (a ∉ vsPrev) && decide (b ∈ vsPrev)) ||
              (decide (b ∉ vsPrev) && decide (a ∈ vsPrev))).toFinset

theorem trySphereEdges_zero (cs : CS) : trySphereEdges cs 0 = some ∅ := by rw [trySphereEdges]

theorem trySphereEdges_succ (cs : CS) (m : ℕ) :
    trySphereEdges cs (m + 1) =
      (tryMinVert cs).bind fun v₀ ↦
        (tryInducedBallEdges cs v₀ (m + 1)).bind fun bs ↦
          (tryBfsVerts (cs, []) v₀ m).map fun vsPrev ↦
            (bs.filter fun e ↦
              let p := sym2NatEquiv e
              let a := p.1
              let b := p.1 + p.2
              (decide (a ∉ vsPrev) && decide (b ∈ vsPrev)) ||
                (decide (b ∉ vsPrev) && decide (a ∈ vsPrev))).toFinset := by rw [trySphereEdges]

private def sphereEdgeFilterPred (vsPrev : List ℕ) (e : Sym2 ℕ) : Bool :=
  let p := sym2NatEquiv e
  let a := p.1
  let b := p.1 + p.2
  (decide (a ∉ vsPrev) && decide (b ∈ vsPrev)) || (decide (b ∉ vsPrev) && decide (a ∈ vsPrev))

private lemma primrec₂_sphereEdgeFilterPred : Primrec₂ sphereEdgeFilterPred := by
  have ha : Primrec (fun e : Sym2 ℕ ↦ (sym2NatEquiv e).1) := fst.comp primrec_sym2NatEquiv
  have hb : Primrec (fun e : Sym2 ℕ ↦ (sym2NatEquiv e).1 + (sym2NatEquiv e).2) :=
    nat_add.comp (fst.comp primrec_sym2NatEquiv) (snd.comp primrec_sym2NatEquiv)
  have hamem : Primrec (fun p : List ℕ × Sym2 ℕ ↦ decide ((sym2NatEquiv p.2).1 ∈ p.1)) :=
    (primrecRel_listMem.comp (ha.comp snd) fst).decide
  have hbmem : Primrec (fun p : List ℕ × Sym2 ℕ ↦
      decide ((sym2NatEquiv p.2).1 + (sym2NatEquiv p.2).2 ∈ p.1)) :=
    (primrecRel_listMem.comp (hb.comp snd) fst).decide
  exact (Primrec.or.comp
    (Primrec.and.comp (Primrec.not.comp hamem) hbmem)
    (Primrec.and.comp (Primrec.not.comp hbmem) hamem)).to₂

private def sphereStepFinset (vsPrev : List ℕ) (bs : List (Sym2 ℕ)) : Sym2NatFinset :=
  (bs.filter (sphereEdgeFilterPred vsPrev)).toFinset

private lemma primrec_sphereStepFinset :
    Primrec (fun p : List ℕ × List (Sym2 ℕ) ↦ sphereStepFinset p.1 p.2) :=
  primrec_listToFinset.comp
    (primrec_listFilter_bool snd (primrec₂_sphereEdgeFilterPred.comp (fst.comp fst) snd).to₂)

private def trySphereSt0 (p : CS × ℕ) : Option (CS × ℕ × ℕ) :=
  (tryMinVert p.1).map fun v₀ ↦ (p.1, p.2, v₀)

private lemma primrec_trySphereSt0 : Primrec trySphereSt0 :=
  (option_map (primrec_tryMinVert.comp fst)
    ((fst.comp fst).pair ((snd.comp fst).pair snd)).to₂).of_eq fun _ ↦ rfl

private def trySphereSt1 (st : CS × ℕ × ℕ) : Option (CS × ℕ × ℕ × List (Sym2 ℕ)) :=
  (tryInducedBallEdges st.1 st.2.2 (st.2.1 + 1)).map fun bs ↦ (st.1, st.2.1, st.2.2, bs)

private lemma primrec_trySphereSt1 : Primrec trySphereSt1 :=
  (option_map (primrec_tryInducedBallEdges.comp
    (fst.pair ((snd.comp snd).pair (nat_add.comp (fst.comp snd) (const 1)))))
    ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
      ((snd.comp (snd.comp fst)).pair snd))).to₂).of_eq fun _ ↦ rfl

private def trySphereSt2 (st : CS × ℕ × ℕ × List (Sym2 ℕ)) : Option Sym2NatFinset :=
  (tryBfsVerts (st.1, []) st.2.2.1 st.2.1).map fun vsPrev ↦
    sphereStepFinset vsPrev st.2.2.2

private lemma primrec_trySphereSt2 : Primrec trySphereSt2 :=
  (option_map (primrec_tryBfsVerts.comp
    ((fst.pair (const [])).pair ((fst.comp (snd.comp snd)).pair (fst.comp snd))))
    (primrec_sphereStepFinset.comp
      (snd.pair (snd.comp (snd.comp (snd.comp fst))))).to₂).of_eq fun _ ↦ rfl

private def trySphereSt01 (p : CS × ℕ) : Option (CS × ℕ × ℕ × List (Sym2 ℕ)) :=
  (trySphereSt0 p).bind trySphereSt1

private lemma primrec_trySphereSt01 : Primrec trySphereSt01 :=
  (option_bind primrec_trySphereSt0 (primrec_trySphereSt1.comp snd).to₂).of_eq fun _ ↦ rfl

private def trySphereEdgesSucc (p : CS × ℕ) : Option Sym2NatFinset :=
  (trySphereSt01 p).bind trySphereSt2

private lemma primrec_trySphereEdgesSucc : Primrec trySphereEdgesSucc :=
  (option_bind primrec_trySphereSt01 (primrec_trySphereSt2.comp snd).to₂).of_eq fun _ ↦ rfl

theorem primrec₂_trySphereEdges : Primrec₂ trySphereEdges := by
  refine (Primrec.nat_casesOn snd (const (some ∅))
    (primrec_trySphereEdgesSucc.comp ((fst.comp fst).pair snd)).to₂).to₂.of_eq fun cs r ↦ ?_
  cases r with
  | zero => rfl
  | succ m =>
    dsimp only [trySphereEdgesSucc, trySphereSt01, trySphereSt0, trySphereEdges]
    cases tryMinVert cs with
    | none => rfl
    | some v₀ =>
      simp only [Option.map_some, Option.bind_some]
      dsimp only [trySphereSt1]
      cases tryInducedBallEdges cs v₀ (m + 1) with
      | none => rfl
      | some bs =>
        simp only [Option.map_some, Option.bind_some]
        dsimp only [trySphereSt2, sphereStepFinset, sphereEdgeFilterPred]
        cases tryBfsVerts (cs, []) v₀ m <;> rfl

theorem trySphereEdges_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {s r : ℕ} {E : Sym2NatFinset}
    (h : trySphereEdges (c, s) r = some E) :
    (E : Set (Sym2 ℕ)) = metricSphereEdges G (sInf G.verts) r := by
  cases r with
  | zero =>
    rw [trySphereEdges_zero] at h
    cases h
    simp
  | succ m =>
    rw [trySphereEdges_succ] at h
    obtain ⟨v₀, hv₀, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨vsPrev, hvs, rfl⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨rfl, hne⟩ := tryMinVert_eq_some hc hv₀
    let w₀ := sInf G.verts
    have hw₀ : w₀ ∈ G.verts := Nat.sInf_mem hne
    have hw₀' : w₀ ∈ DelV G ∅ := mem_delVerts.mpr hw₀
    have hbs_iff := (tryInducedBallEdges_eq_some hc hw₀ hbs).2
    have hvs_iff := tryBfsVerts_eq_some hc hw₀ (F := ∅) (by simp) hvs
    ext e
    rw [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, hbs_iff,
      ballEdges_eq_inducedBallEdges hc hw₀ (m + 1)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, hvs_iff,
      mem_metricSphereEdges_succ_iff, mem_metricSphereVerts_iff, mem_inducedBallEdges_iff]
    let a := (sym2NatEquiv e).1
    let b := a + (sym2NatEquiv e).2
    have he_eta : s(a, b) = e := sym2NatEquiv_eta e
    constructor
    · rintro ⟨⟨_, u, w, hdu, hdw, hadj_uw, he_uw⟩, hab⟩
      have hab_eq : s(a, b) = s(u.1, w.1) := he_eta.trans he_uw
      have haV : a ∈ DelV G ∅ := by
        rcases Sym2.eq_iff.mp hab_eq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1 ▸ u.2
        · exact h1 ▸ w.2
      have hbV : b ∈ DelV G ∅ := by
        rcases Sym2.eq_iff.mp hab_eq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2 ▸ w.2
        · exact h2 ▸ u.2
      have hadj_ab : G.graph.Adj a b := by
        rcases Sym2.eq_iff.mp hab_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hadj_uw
        · rw [h1, h2]; exact hadj_uw.symm
      have hda_le : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, haV⟩ ≤ ((m + 1 : ℕ) : ℕ∞) := by
        rcases Sym2.eq_iff.mp hab_eq with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp only [h1]; exact hdu
        · simp only [h1]; exact hdw
      have hdb_le : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hbV⟩ ≤ ((m + 1 : ℕ) : ℕ∞) := by
        rcases Sym2.eq_iff.mp hab_eq with ⟨_, h2⟩ | ⟨_, h2⟩
        · simp only [h2]; exact hdw
        · simp only [h2]; exact hdu
      have hstep : (delSG G ∅).edist ⟨a, haV⟩ ⟨b, hbV⟩ ≤ 1 :=
        ((delSG G ∅).edist_le (delSG_adj.mpr ⟨hadj_ab, Set.notMem_empty _⟩).toWalk).trans (by simp)
      rcases hab with ⟨ha_not, hb', hdb_m⟩ | ⟨hb_not, ha', hda_m⟩
      · have hda_gt : (m : ℕ∞) < (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, haV⟩ :=
          lt_of_not_ge fun hle ↦ ha_not ⟨haV, hle⟩
        have hda_eq : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, haV⟩ = ((m + 1 : ℕ) : ℕ∞) :=
          le_antisymm hda_le (Order.add_one_le_of_lt hda_gt)
        have hdb_ge : (m : ℕ∞) ≤ (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hbV⟩ := by
          by_contra hlt
          have h1 : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hbV⟩ + 1 ≤ (m : ℕ∞) :=
            Order.add_one_le_of_lt (not_le.mp hlt)
          have hbad : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, haV⟩ < ((m + 1 : ℕ) : ℕ∞) :=
            (((delSG G ∅).edist_triangle (v := ⟨b, hbV⟩)).trans
              (add_le_add le_rfl (SimpleGraph.edist_comm ▸ hstep))).trans_lt
              (h1.trans_lt (by exact_mod_cast Nat.lt_succ_self m))
          rw [hda_eq] at hbad
          exact lt_irrefl _ hbad
        exact ⟨a, ⟨hw₀', haV, hda_eq⟩, b, ⟨hw₀', hbV, le_antisymm hdb_m hdb_ge⟩,
          hadj_ab, he_eta.symm⟩
      · have hdb_gt : (m : ℕ∞) < (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hbV⟩ :=
          lt_of_not_ge fun hle ↦ hb_not ⟨hbV, hle⟩
        have hdb_eq : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hbV⟩ = ((m + 1 : ℕ) : ℕ∞) :=
          le_antisymm hdb_le (Order.add_one_le_of_lt hdb_gt)
        have hda_ge : (m : ℕ∞) ≤ (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, haV⟩ := by
          by_contra hlt
          have h1 : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, haV⟩ + 1 ≤ (m : ℕ∞) :=
            Order.add_one_le_of_lt (not_le.mp hlt)
          have hbad : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hbV⟩ < ((m + 1 : ℕ) : ℕ∞) :=
            (((delSG G ∅).edist_triangle (v := ⟨a, haV⟩)).trans
              (add_le_add le_rfl hstep)).trans_lt
              (h1.trans_lt (by exact_mod_cast Nat.lt_succ_self m))
          rw [hdb_eq] at hbad
          exact lt_irrefl _ hbad
        exact ⟨b, ⟨hw₀', hbV, hdb_eq⟩, a, ⟨hw₀', haV, le_antisymm hda_m hda_ge⟩,
          hadj_ab.symm, he_eta.symm.trans Sym2.eq_swap⟩
    · rintro ⟨u, ⟨_, huV, hdu⟩, v, ⟨_, hvV, hdv⟩, hadj, rfl⟩
      refine ⟨⟨hw₀', ⟨u, huV⟩, ⟨v, hvV⟩, hdu.le,
        hdv.le.trans (by exact_mod_cast Nat.le_succ m), hadj, rfl⟩, ?_⟩
      change (¬∃ (hu : a ∈ DelV G ∅), (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, hu⟩ ≤ ↑m) ∧
          (∃ (hb : b ∈ DelV G ∅), (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hb⟩ ≤ ↑m) ∨
        (¬∃ (hb : b ∈ DelV G ∅), (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hb⟩ ≤ ↑m) ∧
          (∃ (ha : a ∈ DelV G ∅), (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, ha⟩ ≤ ↑m)
      rcases Sym2.eq_iff.mp he_eta with ⟨hau, hbv⟩ | ⟨hbv, hau⟩
      · refine .inl ⟨fun ⟨ha, hle⟩ ↦ ?_, hbv ▸ hvV, by
          have hle_b : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨b, hbv ▸ hvV⟩ ≤ ↑m := by
            have heq : (⟨b, hbv ▸ hvV⟩ : DelV G ∅) = ⟨v, hvV⟩ := Subtype.ext hbv
            rw [heq, hdv]
          exact hle_b⟩
        have heq_a : (⟨a, ha⟩ : DelV G ∅) = ⟨u, huV⟩ := Subtype.ext hau
        rw [heq_a, hdu] at hle
        exact absurd (by exact_mod_cast hle : m + 1 ≤ m) (by omega)
      · refine .inr ⟨fun ⟨hb, hle⟩ ↦ ?_, hbv ▸ hvV, by
          have hle_a : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨a, hbv ▸ hvV⟩ ≤ ↑m := by
            have heq : (⟨a, hbv ▸ hvV⟩ : DelV G ∅) = ⟨v, hvV⟩ := Subtype.ext hbv
            rw [heq, hdv]
          exact hle_a⟩
        have heq_b : (⟨b, hb⟩ : DelV G ∅) = ⟨u, huV⟩ := Subtype.ext hau
        rw [heq_b, hdu] at hle
        exact absurd (by exact_mod_cast hle : m + 1 ≤ m) (by omega)

theorem exists_trySphereEdges_eq_some {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (hvne : G.verts.Nonempty) (r : ℕ) :
    ∃ s E, trySphereEdges (c, s) r = some E := by
  cases r with
  | zero => exact ⟨0, ∅, rfl⟩
  | succ m =>
    let w₀ := sInf G.verts
    have hw₀ : w₀ ∈ G.verts := Nat.sInf_mem hvne
    have hw₀' : w₀ ∈ DelV G ∅ := mem_delVerts.mpr hw₀
    let U : Set ℕ := {v : ℕ | ∃ (hv : v ∈ DelV G ∅),
      (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨v, hv⟩ ≤ ((m + 1 : ℕ) : ℕ∞)}
    have hUfin : U.Finite := by
      let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
      refine (((delSG G ∅).finite_metricBall ⟨w₀, hw₀'⟩ (m + 1)).image Subtype.val).subset ?_
      rintro v ⟨hv, hd⟩
      exact ⟨⟨v, hv⟩, hd, rfl⟩
    have hw₀U : w₀ ∈ U := ⟨hw₀', by simp⟩
    obtain ⟨B, s, hcr, hB, _⟩ := exists_codeReady_covering hc U hUfin ∅
    have hmv : tryMinVert (c, s) = some w₀ := tryMinVert_ready hc hcr hvne (hB w₀ hw₀U).1
    have hnb : ∀ u : DelV G ∅,
        (delSG G ∅).edist ⟨w₀, hw₀'⟩ u ≤ ((m + 1 : ℕ) : ℕ∞) →
        ∃ ws, tryNeighbors (c, s) u.1 = some ws := fun u hu ↦
      tryNeighbors_ready hc hcr (hB u.1 ⟨u.2, hu⟩).1 (hB u.1 ⟨u.2, hu⟩).2
    obtain ⟨bs, hbs⟩ := tryInducedBallEdges_ready hc hw₀ hnb
    have hnb_prev : ∀ u : DelV G ∅,
        (delSG G ∅).edist ⟨w₀, hw₀'⟩ u ≤ (m : ℕ∞) →
        ∃ ws, tryNeighbors (c, s) u.1 = some ws := fun u hu ↦
      hnb u (hu.trans (by exact_mod_cast Nat.le_succ m))
    obtain ⟨vsPrev, hvs⟩ := tryBfsVerts_ready hc hw₀ (F := ∅) (eL := []) (by simp) hnb_prev
    refine ⟨s, _, by
      rw [trySphereEdges_succ, hmv, Option.bind_some, hbs, Option.bind_some, hvs, Option.map_some]⟩

/-- Partial-recursive search computing the sphere-boundary edge set $E_r$ around
`sInf G.verts`. -/
def sphereEdgesCode (p : NatGraphCode × ℕ) : Part Sym2NatFinset :=
  Nat.rfindOpt fun s ↦ trySphereEdges (p.1, s) p.2

theorem sphereEdgesCode_def (p : NatGraphCode × ℕ) :
    sphereEdgesCode p = Nat.rfindOpt fun s ↦ trySphereEdges (p.1, s) p.2 := by
  rw [sphereEdgesCode]

theorem partrec_sphereEdgesCode : Partrec sphereEdgesCode := by
  have htry : Primrec₂ fun (p : NatGraphCode × ℕ) (s : ℕ) ↦ trySphereEdges (p.1, s) p.2 :=
    (primrec₂_trySphereEdges.comp ((fst.comp fst).pair snd) (snd.comp fst)).to₂
  exact Partrec.rfindOpt htry.to_comp

theorem sphereEdgesCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (hvne : G.verts.Nonempty) (r : ℕ) :
    ∃ E : Sym2NatFinset, sphereEdgesCode (c, r) = Part.some E ∧
      (E : Set (Sym2 ℕ)) = metricSphereEdges G (sInf G.verts) r := by
  obtain ⟨s, E₀, hs⟩ := exists_trySphereEdges_eq_some hc hloc hvne r
  have hdom : (sphereEdgesCode (c, r)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨s, E₀, hs⟩
  obtain ⟨E, hE⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hE
  exact ⟨E, Part.eq_some_iff.mpr hE, trySphereEdges_eq_some hc hs'⟩

/-- Partial-recursive predicate checking whether every edge in `p.2` belongs to the realized
graph `G` coded by `p.1`. -/
def edgeSubsetGraphCode (p : NatGraphCode × Sym2NatFinset) : Part Bool :=
  (Nat.rfindOpt fun s ↦ tryFilterEdges (p.1, s) p.2).map fun eL ↦
    edgeListSubsetBool (finsetToList p.2) eL

theorem edgeSubsetGraphCode_def (p : NatGraphCode × Sym2NatFinset) :
    edgeSubsetGraphCode p =
      (Nat.rfindOpt fun s ↦ tryFilterEdges (p.1, s) p.2).map fun eL ↦
        edgeListSubsetBool (finsetToList p.2) eL := by
  rw [edgeSubsetGraphCode]

theorem partrec_edgeSubsetGraphCode : Partrec edgeSubsetGraphCode := by
  have h1 : Partrec fun p : NatGraphCode × Sym2NatFinset ↦
      Nat.rfindOpt fun s ↦ tryFilterEdges (p.1, s) p.2 :=
    Partrec.rfindOpt (primrec₂_tryFilterEdges.comp
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂.to_comp
  exact h1.map (primrec₂_edgeListSubsetBool.comp
    (primrec_finsetToList.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂.to_comp

theorem edgeSubsetGraphCode_eq {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (E : Sym2NatFinset)
    [Decidable ((E : Set (Sym2 ℕ)) ⊆ E(G.toGraph))] :
    edgeSubsetGraphCode (c, E) = Part.some (decide ((E : Set (Sym2 ℕ)) ⊆ E(G.toGraph))) := by
  obtain ⟨B, s₀, hcr, _, hEB⟩ := exists_codeReady_covering hc ∅ Set.finite_empty E
  obtain ⟨eL₀, heL₀⟩ := tryFilterEdges_ready hcr hEB
  have hdom : (Nat.rfindOpt fun s ↦ tryFilterEdges (c, s) E).Dom :=
    Nat.rfindOpt_dom.mpr ⟨s₀, eL₀, heL₀⟩
  obtain ⟨eL, heL⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec heL
  have hmem := tryFilterEdges_eq_some hc hs'
  have hpart : (Nat.rfindOpt fun s ↦ tryFilterEdges (c, s) E) = Part.some eL :=
    Part.eq_some_iff.mpr heL
  rw [edgeSubsetGraphCode, hpart, Part.map_some, Part.some_inj, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [edgeListSubsetBool_eq_true, mem_finsetToList, hmem, Set.mem_inter_iff,
    Finset.mem_coe, Set.subset_def]
  exact ⟨fun h e he ↦ (h e he).2, fun h e he ↦ ⟨he, h e he⟩⟩

end SphereEdgesComputable

/-! ### 3. Large-Radius $E_{r_0} \in \mathbf{Sepmax}(G)$ and Finite Minimal-Subset Counting -/

section SphereSepmaxCounting

open Primrec (fst snd const pair eq ite option_some option_bind option_map nat_add)

private lemma infCompCount_empty_eq_one {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected) (hEinf : E(G.toGraph).Infinite) :
    G.toGraph.infCompCount ∅ = 1 :=
  le_antisymm (by simpa using infCompCount_le_card_add_one hconn Set.finite_empty)
    (hconn.one_le_infCompCount hEinf Set.finite_empty)

/-- For a connected, locally finite `SubNatSimpleGraph` with finitely many ends and any base
vertex `w₀`, there exists `r₀ ≥ 1` such that $E_{r_0} \in \mathbf{Sepmax}(G)$. -/
theorem exists_pos_metricSphereEdges_mem_sepmax {G : SubNatSimpleGraph}
    (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (hends : G.ends < ⊤) {w₀ : ℕ} (hw₀ : w₀ ∈ V(G.toGraph)) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ metricSphereEdges G w₀ r₀ ∈ G.sepmax := by
  classical
  obtain ⟨W, hW⟩ := exists_mem_sepmax_of_ends_lt_top hconn hends
  have hWprops := Graph.mem_sepmaxSet_iff.mp (G.sepmax_def ▸ hW)
  have hWfin : W.Finite := hWprops.2.1
  let U : Set ℕ := {v : ℕ | ∃ e ∈ W, v ∈ e}
  have hUfin : U.Finite := by
    refine (hWfin.biUnion fun e _ ↦ Sym2.ind (fun a b ↦
      ((Set.finite_singleton a).insert b).subset fun v hv ↦ by
        change v ∈ s(a, b) at hv
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Set.mem_insert_of_mem _ rfl
        · exact Set.mem_insert _ _) e).subset ?_
    rintro v ⟨e, heW, hve⟩
    exact Set.mem_biUnion heW hve
  have hw₀' : w₀ ∈ DelV G ∅ := (@mem_delVerts G ∅ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)
  have hU_mem : ∀ v ∈ U, v ∈ DelV G ∅ := by
    rintro v ⟨e, heW, hve⟩
    obtain ⟨x, y, hlink⟩ := Graph.exists_isLink_of_mem_edgeSet (hWprops.1 heW)
    rw [G.toGraph_isLink] at hlink
    obtain ⟨hxG, hyG, _, rfl⟩ := hlink
    rw [mem_delVerts]
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact hxG
    · exact hyG
  let vDist : ℕ → ℕ := fun v ↦
    if hv : v ∈ U then ((delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨v, hU_mem v hv⟩).toNat else 0
  have hU_dist : ∀ (v : ℕ) (hvU : v ∈ U),
      (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨v, hU_mem v hvU⟩ = (vDist v : ℕ∞) := by
    intro v hvU
    have hvG : v ∈ V(G.toGraph) := G.vertexSet_toGraph ▸ (@mem_delVerts G ∅ v).mp (hU_mem v hvU)
    have hreach : (delSG G ∅).Reachable ⟨w₀, hw₀'⟩ ⟨v, hU_mem v hvU⟩ :=
      delSG_reachable_iff.mpr (by simpa [Graph.deleteEdges_empty] using hconn.reachable hw₀ hvG)
    have hne_top : (delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨v, hU_mem v hvU⟩ ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
    have hvDist : vDist v = ((delSG G ∅).edist ⟨w₀, hw₀'⟩ ⟨v, hU_mem v hvU⟩).toNat := by
      dsimp only [vDist]
      split_ifs
      rfl
    rw [hvDist, ENat.natCast_toNat hne_top]
  let Dset : Finset ℕ := hUfin.toFinset.image vDist
  let m : ℕ := Dset.sup id
  refine ⟨m + 1, Nat.le_add_left 1 m, ?_⟩
  let Er := metricSphereEdges G w₀ (m + 1)
  have hEr_fin : Er.Finite := finite_metricSphereEdges hloc w₀ (m + 1)
  let H := G.toGraph.deleteEdges Er
  let HW := G.toGraph.deleteEdges W
  let I := {C : H.ConnectedComponent // E(C.1).Infinite}
  let IW := {C : HW.ConnectedComponent // E(C.1).Infinite}
  have _ : Finite H.ConnectedComponent := hconn.finite_connectedComponent_deleteEdges hEr_fin
  have _ : Finite HW.ConnectedComponent := hconn.finite_connectedComponent_deleteEdges hWfin
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite IW
  let rootComp := H.connectedComponentOf w₀
    ((@mem_delVerts G Er w₀).mpr (G.vertexSet_toGraph ▸ hw₀))
  have hrootV : V(rootComp.1) = openBallVerts G w₀ (m + 1) :=
    vertexSet_rootComponent_eq_openBall hw₀
  have hU_sub_root : U ⊆ V(rootComp.1) := by
    intro v hvU
    rw [hrootV, mem_openBallVerts_iff]
    refine ⟨hw₀', hU_mem v hvU, (hU_dist v hvU).trans_lt ?_⟩
    exact_mod_cast Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_image_of_mem vDist (hUfin.mem_toFinset.mpr hvU)))
  have hle_HW : ∀ D : H.ConnectedComponent, D ≠ rootComp → D.1 ≤ HW := by
    intro D hneD
    have hdisj : Disjoint V(D.1) V(rootComp.1) :=
      Set.disjoint_left.mpr fun x hxD hx0 ↦ hneD (Graph.ConnectedComponent.eq_of_mem_of_mem hxD hx0)
    refine ⟨fun x hx ↦ (@mem_delVerts G W x).mpr ((@mem_delVerts G Er x).mp
        (D.2.le.vertexSet_mono hx)), fun e x y hlink ↦ ?_⟩
    have hlinkH := D.2.le.isLink_mono hlink
    rw [Graph.deleteEdges_isLink] at hlinkH ⊢
    refine ⟨hlinkH.1, fun heW ↦ ?_⟩
    obtain ⟨_, _, _, heq⟩ := G.toGraph_isLink.mp hlinkH.1
    exact Set.disjoint_left.mp hdisj hlink.left_mem
      (hU_sub_root ⟨e, heW, by rw [heq]; exact Sym2.mem_mk_left _ _⟩)
  have hroot_fin : V(rootComp.1).Finite := hrootV ▸ finite_openBallVerts hloc w₀ (m + 1)
  have hsub_union : ∀ C : IW, V(C.1.1) \ V(rootComp.1) ⊆
      ⋃ D : H.ConnectedComponent, V(D.1) := by
    intro C y ⟨hyC, _⟩
    have hyH : y ∈ V(H) :=
      (@mem_delVerts G Er y).mpr ((@mem_delVerts G W y).mp (C.1.2.le.vertexSet_mono hyC))
    exact Set.mem_iUnion.mpr ⟨H.connectedComponentOf y hyH,
      H.mem_vertexSet_connectedComponentOf_self hyH⟩
  have hex_D : ∀ C : IW, ∃ D : H.ConnectedComponent,
      (V(D.1) ∩ (V(C.1.1) \ V(rootComp.1))).Infinite := by
    intro C
    have hlocC : ∀ v ∈ V(C.1.1), (C.1.1.incidenceSet v).Finite := fun v hv ↦
      (hloc v ((C.1.2.le.trans Graph.deleteEdges_le).vertexSet_mono hv)).subset fun _ he ↦
        (G.toGraph.mem_incidenceSet v _).mpr
          (((C.1.1.mem_incidenceSet v _).mp he).mono (C.1.2.le.trans Graph.deleteEdges_le))
    have hVinf : V(C.1.1).Infinite :=
      (C.1.2.connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite hlocC).mp C.2
    have hdiff_inf : (V(C.1.1) \ V(rootComp.1)).Infinite := hVinf.sdiff hroot_fin
    by_contra hnone
    push Not at hnone
    have hfin_union : (⋃ D : H.ConnectedComponent,
        V(D.1) ∩ (V(C.1.1) \ V(rootComp.1))).Finite :=
      Set.finite_iUnion hnone
    have hsub_int : V(C.1.1) \ V(rootComp.1) ⊆
        ⋃ D : H.ConnectedComponent, V(D.1) ∩ (V(C.1.1) \ V(rootComp.1)) := by
      intro y hy
      obtain ⟨D, hyD⟩ := Set.mem_iUnion.mp (hsub_union C hy)
      exact Set.mem_iUnion.mpr ⟨D, hyD, hy⟩
    exact hdiff_inf (hfin_union.subset hsub_int)
  choose mapD hmapD using hex_D
  have hmapD_inf : ∀ C : IW, E((mapD C).1).Infinite := by
    intro C
    have hVinfD : V((mapD C).1).Infinite := (hmapD C).mono Set.inter_subset_left
    have hlocD : ∀ v ∈ V((mapD C).1), ((mapD C).1.incidenceSet v).Finite := fun v hv ↦
      (hloc v (((mapD C).2.le.trans Graph.deleteEdges_le).vertexSet_mono hv)).subset fun _ he ↦
        (G.toGraph.mem_incidenceSet v _).mpr
          ((((mapD C).1.mem_incidenceSet v _).mp he).mono
            ((mapD C).2.le.trans Graph.deleteEdges_le))
    exact ((mapD C).2.connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite
      hlocD).mpr hVinfD
  have hmapD_sub : ∀ C : IW, V((mapD C).1) ⊆ V(C.1.1) := by
    intro C
    have hneD : mapD C ≠ rootComp := by
      intro heq
      have hVinfD : V((mapD C).1).Infinite := (hmapD C).mono Set.inter_subset_left
      rw [heq] at hVinfD
      exact hroot_fin.not_infinite hVinfD
    have hleD : (mapD C).1 ≤ HW := hle_HW (mapD C) hneD
    obtain ⟨y, hyD, hyC, _⟩ := (hmapD C).nonempty
    intro x hxD
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp ((mapD C).2.connected.reachable hyD hxD)
    have hreach : HW.Reachable y x := by
      suffices hs : ∀ {a b : ℕ} (q : ((mapD C).1).Walk a b),
          a ∈ V((mapD C).1) → HW.Reachable a b from hs p hyD
      intro a b q; induction q with
      | nil => exact fun ha ↦ Graph.Reachable.refl (hleD.vertexSet_mono ha)
      | @cons a z b e hl _ ih =>
        exact fun _ ↦ (hleD.isLink_mono hl).reachable.trans (ih hl.right_mem)
    exact C.1.2.isClosedSubgraph.mem_vertexSet_of_reachable hyC hreach
  let mapComp (C : IW) : I := ⟨mapD C, hmapD_inf C⟩
  have hinj : Function.Injective mapComp := by
    intro C₁ C₂ heq
    have hDeq : mapD C₁ = mapD C₂ := congrArg Subtype.val heq
    obtain ⟨y₁, hy₁D, hy₁C₁, _⟩ := (hmapD C₁).nonempty
    have hy₁D₂ : y₁ ∈ V((mapD C₂).1) := hDeq ▸ hy₁D
    exact Subtype.ext (Graph.ConnectedComponent.eq_of_mem_of_mem hy₁C₁ (hmapD_sub C₂ hy₁D₂))
  have hle_ends : G.toGraph.infCompCount Er ≤ G.ends :=
    G.ends_def ▸ G.toGraph.infCompCount_le_edgeEndCount hEr_fin
  have hge_ends : G.ends ≤ G.toGraph.infCompCount Er := by
    rw [G.ends_def, ← hWprops.2.2, Graph.infCompCount_def, Graph.infCompCount_def,
      ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard,
      Nat.card_eq_fintype_card (α := IW), Nat.card_eq_fintype_card (α := I)]
    exact_mod_cast Fintype.card_le_of_injective mapComp hinj
  rw [SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff]
  exact ⟨metricSphereEdges_subset_edgeSet G w₀ (m + 1), hEr_fin,
    (le_antisymm hle_ends hge_ends).trans G.ends_def⟩

/-- Boolean inclusion check between two finite edge sets `A` and `B`. -/
def finsetSubsetBool (A B : Sym2NatFinset) : Bool := decide (A ⊆ B)

private lemma primrec₂_finsetSubsetBool : Primrec₂ finsetSubsetBool := by
  have hiff : ∀ p : Sym2NatFinset × Sym2NatFinset,
      edgeListSubsetBool (finsetToList p.1) (finsetToList p.2) = finsetSubsetBool p.1 p.2 := by
    intro ⟨A, B⟩
    rw [finsetSubsetBool, eq_comm, Bool.eq_iff_iff, decide_eq_true_iff, edgeListSubsetBool_eq_true]
    simp only [mem_finsetToList, Finset.subset_iff]
  exact (primrec₂_edgeListSubsetBool.comp
    (primrec_finsetToList.comp fst) (primrec_finsetToList.comp snd)).to₂.of_eq fun a b ↦
      hiff (a, b)

/-- Boolean disjointness check between two finite edge sets `A` and `B`. -/
def finsetDisjointBool (A B : Sym2NatFinset) : Bool := decide (Disjoint A B)

private lemma primrec₂_finsetDisjointBool : Primrec₂ finsetDisjointBool := by
  have hiff : ∀ p : Sym2NatFinset × Sym2NatFinset,
      Disjoint p.1 p.2 ↔
        (finsetToList p.1).all (fun e ↦ !decide (e ∈ finsetToList p.2)) = true := by
    intro ⟨A, B⟩
    simp [Finset.disjoint_left, mem_finsetToList]
  have hrel : PrimrecRel (fun (F F' : Sym2NatFinset) ↦ Disjoint F F') :=
    (Primrec.eq.comp
      (primrec_listAll_bool (primrec_finsetToList.comp fst)
        (Primrec.not.comp (primrecRel_listMem.comp snd
          (primrec_finsetToList.comp (snd.comp fst))).decide).to₂)
      (const true)).of_eq fun p ↦ (hiff p).symm
  exact hrel.decide.to₂

/-- Deduplicated list of inclusion-minimal finite edge sets among `l`. -/
def minimalInList (l : List Sym2NatFinset) : List Sym2NatFinset :=
  (listDedup l).filter fun F ↦ l.all fun F' ↦ !finsetSubsetBool F' F || decide (F = F')

theorem minimalInList_def (l : List Sym2NatFinset) :
    minimalInList l =
      (listDedup l).filter fun F ↦ l.all fun F' ↦ !finsetSubsetBool F' F || decide (F = F') := by
  rw [minimalInList]

theorem primrec_minimalInList : Primrec minimalInList :=
  have hinner : Primrec₂ fun (p : List Sym2NatFinset × Sym2NatFinset) (F' : Sym2NatFinset) ↦
      !finsetSubsetBool F' p.2 || decide (p.2 = F') :=
    (Primrec.or.comp
      (Primrec.not.comp (primrec₂_finsetSubsetBool.comp snd (snd.comp fst)))
      ((Primrec.eq.comp (snd.comp fst) snd).decide)).to₂
  have hstep : Primrec₂ fun (l : List Sym2NatFinset) (F : Sym2NatFinset) ↦
      l.all fun F' ↦ !finsetSubsetBool F' F || decide (F = F') :=
    primrec_listAll_bool fst hinner
  primrec_listFilter_bool (primrec_listDedup.comp Primrec.id) hstep

/-- Count of distinct inclusion-minimal finite edge sets in `l`. -/
def countMinimalInList (l : List Sym2NatFinset) : ℕ :=
  (minimalInList l).length

theorem countMinimalInList_def (l : List Sym2NatFinset) :
    countMinimalInList l = (minimalInList l).length := by
  rw [countMinimalInList]

theorem primrec_countMinimalInList : Primrec countMinimalInList :=
  Primrec.list_length.comp primrec_minimalInList

/-- Boolean predicate checking whether a list of `Sym2NatFinset`s is pairwise disjoint. -/
def pairwiseDisjointBool : List Sym2NatFinset → Bool
  | [] => true
  | F :: Fs => (Fs.all fun F' ↦ finsetDisjointBool F F') && pairwiseDisjointBool Fs

theorem pairwiseDisjointBool_nil : pairwiseDisjointBool [] = true := by
  rw [pairwiseDisjointBool]

theorem pairwiseDisjointBool_cons (F : Sym2NatFinset) (Fs : List Sym2NatFinset) :
    pairwiseDisjointBool (F :: Fs) =
      ((Fs.all fun F' ↦ finsetDisjointBool F F') && pairwiseDisjointBool Fs) := by
  rw [pairwiseDisjointBool]

theorem primrec_pairwiseDisjointBool : Primrec pairwiseDisjointBool := by
  have hall : Primrec₂ fun (_ : List Sym2NatFinset)
      (p : Sym2NatFinset × List Sym2NatFinset × Bool) ↦
      p.2.1.all fun F' ↦ finsetDisjointBool p.1 F' :=
    primrec_listAll_bool (fst.comp (snd.comp snd))
      (primrec₂_finsetDisjointBool.comp (fst.comp (snd.comp fst)) snd).to₂
  have hstep : Primrec₂ fun (_ : List Sym2NatFinset)
      (p : Sym2NatFinset × List Sym2NatFinset × Bool) ↦
      (p.2.1.all fun F' ↦ finsetDisjointBool p.1 F') && p.2.2 :=
    (Primrec.and.comp hall (snd.comp (snd.comp snd))).to₂
  let g : List Sym2NatFinset → Bool :=
    List.rec true fun F Fs ih ↦ (Fs.all fun F' ↦ finsetDisjointBool F F') && ih
  have hg : Primrec g := Primrec.list_rec Primrec.id (const true) hstep
  refine hg.of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons F Fs ih =>
    change ((Fs.all fun F' ↦ finsetDisjointBool F F') && g Fs) =
      pairwiseDisjointBool (F :: Fs)
    rw [ih, pairwiseDisjointBool_cons]

theorem pairwiseDisjointBool_eq_true_iff {l : List Sym2NatFinset} :
    pairwiseDisjointBool l = true ↔ l.Pairwise Disjoint := by
  induction l with
  | nil => simp [pairwiseDisjointBool]
  | cons F Fs ih =>
    simp [pairwiseDisjointBool, finsetDisjointBool, ih]

private lemma mem_minimalInList_iff {P : Set (Sym2 ℕ) → Prop}
    {Er : Sym2NatFinset} {l : List Sym2NatFinset}
    (hl : ∀ F : Sym2NatFinset, F ∈ l ↔ F ⊆ Er ∧ P (F : Set (Sym2 ℕ)))
    (F : Sym2NatFinset) :
    F ∈ minimalInList l ↔ F ⊆ Er ∧ Minimal P (F : Set (Sym2 ℕ)) := by
  simp only [minimalInList, List.mem_filter, (listDedup_props _).2, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', finsetSubsetBool, decide_eq_false_iff_not,
    decide_eq_true_iff, hl, ← imp_iff_not_or]
  refine ⟨fun ⟨⟨hFE, hPF⟩, hmin⟩ ↦ ⟨hFE, hPF, fun S hPS hSF ↦ ?_⟩,
    fun ⟨hFE, hmin⟩ ↦ ⟨⟨hFE, hmin.prop⟩, fun F' ⟨hF'E, hPF'⟩ hF'F ↦ ?_⟩⟩
  · have hSfin : S.Finite := F.finite_toSet.subset hSF
    let F' : Sym2NatFinset := hSfin.toFinset
    have hF'coe : (F' : Set (Sym2 ℕ)) = S := hSfin.coe_toFinset
    have hF'E : F' ⊆ Er := Finset.coe_subset.mp (hF'coe ▸ hSF.trans hFE)
    have hF'F : F' ⊆ F := Finset.coe_subset.mp (hF'coe ▸ hSF)
    have heq := hmin F' ⟨hF'E, hF'coe ▸ hPS⟩ hF'F
    rw [← hF'coe, ← heq]
  · exact Finset.coe_inj.mp (Set.Subset.antisymm (hmin.le_of_le hPF' (Finset.coe_subset.mpr hF'F))
      (Finset.coe_subset.mpr hF'F))

theorem countMinimalInList_eq_ends_toNat {G : SubNatSimpleGraph}
    (hinf : V(G.toGraph).Infinite) (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (hends : G.ends < ⊤) {w₀ r : ℕ} (hw₀ : w₀ ∈ V(G.toGraph))
    {Er : Sym2NatFinset} (hEr : (Er : Set (Sym2 ℕ)) = metricSphereEdges G w₀ r)
    (hr : (Er : Set (Sym2 ℕ)) ∈ G.sepmax)
    {l : List Sym2NatFinset}
    (hl : ∀ F : Sym2NatFinset, F ∈ l ↔ F ⊆ Er ∧ (F : Set (Sym2 ℕ)) ∈ G.sepmax) :
    countMinimalInList l = G.ends.toNat := by
  classical
  have hEinf : E(G.toGraph).Infinite := hconn.infinite_edgeSet_of_infinite_vertexSet hinf
  have h1_le : 1 ≤ G.ends := G.ends_def ▸ hconn.one_le_edgeEndCount hEinf
  let k : ℕ := G.ends.toNat
  have hk : (k : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  have hk1 : 1 ≤ k := by rw [← hk] at h1_le; exact_mod_cast h1_le
  have hnd : (minimalInList l).Nodup := ((listDedup_props l).1).filter _
  rw [countMinimalInList, ← List.toFinset_card_of_nodup hnd]
  rcases Nat.eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
  · have h1 : G.ends = 1 := by rw [← hk, ← hk_eq1]; rfl
    have heq_sing : (minimalInList l).toFinset = {∅} := by
      ext F
      rw [List.mem_toFinset, Finset.mem_singleton, mem_minimalInList_iff hl]
      have hiff := lemma_3_15_part1 hinf hconn hloc hends hw₀ (hEr ▸ hr)
        (E := (F : Set (Sym2 ℕ)))
      simp only [h1, true_and, Nat.not_ofNat_le_one, false_and, or_false] at hiff
      refine ⟨fun ⟨hFE, hmin⟩ ↦ ?_, fun h0 ↦ ?_⟩
      · exact Finset.coe_eq_empty.mp ((hiff (hEr ▸ Finset.coe_subset.mpr hFE)).mp hmin)
      · subst h0
        exact ⟨Finset.empty_subset Er, (hiff (by simp)).mpr (by simp)⟩
    rw [heq_sing, Finset.card_singleton, hk_eq1]
  · have hk2 : 2 ≤ k := hk_gt1
    have h2 : 2 ≤ G.ends := by rw [← hk]; exact_mod_cast hk2
    cases r with
    | zero =>
      exfalso
      have hr0 := hEr ▸ hr
      rw [metricSphereEdges_zero, SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff] at hr0
      have h1_g := infCompCount_empty_eq_one hconn hEinf
      have hend1 : G.ends = 1 := G.ends_def ▸ hr0.2.2.symm.trans h1_g
      rw [← hk] at hend1
      exact absurd (by exact_mod_cast hend1 : k = 1) (by omega)
    | succ m =>
      let I := {C : (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).ConnectedComponent //
        E(C.1).Infinite}
      have hEr_fin : (metricSphereEdges G w₀ (m + 1)).Finite :=
        finite_metricSphereEdges hloc w₀ (m + 1)
      have _ : Finite (G.toGraph.deleteEdges (metricSphereEdges G w₀ (m + 1))).ConnectedComponent :=
        hconn.finite_connectedComponent_deleteEdges hEr_fin
      let _ := Fintype.ofFinite I
      have hr_props := Graph.mem_sepmaxSet_iff.mp (G.sepmax_def ▸ (hEr ▸ hr))
      have hcardI : Fintype.card I = k := by
        rw [← Nat.card_eq_fintype_card (α := I), ← ENat.toNat_natCast (Nat.card I),
          ← ENat.card_eq_coe_natCard, ← Graph.infCompCount_def, hr_props.2.2, ← G.ends_def]
      have hne_root : ∀ C : I, C.1 ≠ (G.toGraph.deleteEdges
          (metricSphereEdges G w₀ (m + 1))).connectedComponentOf w₀
          ((@mem_delVerts G _ w₀).mpr (G.vertexSet_toGraph ▸ hw₀)) := by
        intro C heq
        have hfinV : V(C.1.1).Finite := by
          rw [heq, vertexSet_rootComponent_eq_openBall hw₀]
          exact finite_openBallVerts hloc w₀ (m + 1)
        have hlocC : ∀ v ∈ V(C.1.1), (C.1.1.incidenceSet v).Finite := fun v hv ↦
          (hloc v ((C.1.2.le.trans Graph.deleteEdges_le).vertexSet_mono hv)).subset fun _ he ↦
            (G.toGraph.mem_incidenceSet v _).mpr
              (((C.1.1.mem_incidenceSet v _).mp he).mono (C.1.2.le.trans Graph.deleteEdges_le))
        exact hfinV.not_infinite
          ((C.1.2.connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite hlocC).mp C.2)
      let cutComp (C : I) : Sym2NatFinset :=
        Er.filter fun e ↦ decide (∃ D : I, D ≠ C ∧ ∃ v ∈ V(D.1.1), G.toGraph.Inc e v)
      have hcut_coe : ∀ C : I, (cutComp C : Set (Sym2 ℕ)) =
          {e ∈ metricSphereEdges G w₀ (m + 1) |
            ∃ D : I, D ≠ C ∧ ∃ v ∈ V(D.1.1), G.toGraph.Inc e v} := by
        intro C
        ext e
        simp only [cutComp, Finset.coe_filter, Set.mem_ofPred_eq, decide_eq_true_iff, ← hEr,
          Finset.mem_coe]
      have hcut_mem : ∀ C : I, cutComp C ∈ (minimalInList l).toFinset := by
        intro C
        rw [List.mem_toFinset, mem_minimalInList_iff hl]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        exact ((lemma_3_15_part1 (G := G) hinf hconn hloc hends hw₀ (hEr ▸ hr)
          (E := (cutComp C : Set (Sym2 ℕ)))
          (hEr ▸ Finset.coe_subset.mpr (Finset.filter_subset _ _)))).mpr
          (.inr ⟨h2, C, hcut_coe C⟩)
      have hcut_inj : Function.Injective cutComp := by
        intro C₁ C₂ heq
        by_contra hne
        have hsub : sphereComponentEdges G w₀ (m + 1) C₁.1 ⊆ (cutComp C₂ : Set (Sym2 ℕ)) := by
          rw [hcut_coe]
          intro e he
          obtain ⟨heEr, v, hvC, hinc⟩ := mem_sphereComponentEdges_iff.mp he
          exact ⟨heEr, C₁, hne, v, hvC, hinc⟩
        rw [← heq, hcut_coe] at hsub
        obtain ⟨e₀, he₀⟩ := sphereComponentEdges_nonempty hconn hw₀ (hne_root C₁)
        obtain ⟨he₀Er, D, hneD, v, hvD, hinc⟩ := hsub he₀
        exact Set.disjoint_left.mp
          (sphereComponentEdges_pairwise_disjoint hw₀ (hne_root C₁) (hne_root D)
            (fun h ↦ hneD (Subtype.ext h.symm)))
          he₀ (mem_sphereComponentEdges_iff.mpr ⟨he₀Er, v, hvD, hinc⟩)
      have hsurj : ∀ F ∈ (minimalInList l).toFinset, ∃ C : I, cutComp C = F := by
        intro F hF
        rw [List.mem_toFinset, mem_minimalInList_iff hl] at hF
        rcases ((lemma_3_15_part1 (G := G) hinf hconn hloc hends hw₀ (hEr ▸ hr)
          (E := (F : Set (Sym2 ℕ))) (hEr ▸ Finset.coe_subset.mpr hF.1)).mp hF.2) with
          ⟨h1, _⟩ | ⟨_, C, hFC⟩
        · rw [h1] at h2; exact absurd (by exact_mod_cast h2 : 2 ≤ 1) (by omega)
        · exact ⟨C, Finset.coe_inj.mp (by rw [hcut_coe, hFC])⟩
      have hbij : Function.Bijective (fun C : I ↦ (⟨cutComp C, hcut_mem C⟩ :
          {F : Sym2NatFinset // F ∈ (minimalInList l).toFinset})) :=
        ⟨fun _ _ h ↦ hcut_inj (congrArg Subtype.val h),
         fun ⟨F, hF⟩ ↦ let ⟨C, hC⟩ := hsurj F hF; ⟨C, Subtype.ext hC⟩⟩
      rw [← Fintype.card_coe (minimalInList l).toFinset, ← Fintype.card_of_bijective hbij, hcardI]

theorem exists_pairwiseDisjoint_sublist_iff_mem_sepmax {G : SubNatSimpleGraph}
    (hinf : V(G.toGraph).Infinite) (hconn : G.toGraph.Connected)
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (hends : G.ends < ⊤) (h2 : 2 ≤ G.ends) {w₀ r : ℕ} (hw₀ : w₀ ∈ V(G.toGraph))
    {Er : Sym2NatFinset} (hEr : (Er : Set (Sym2 ℕ)) = metricSphereEdges G w₀ r)
    {l : List Sym2NatFinset}
    (hl : ∀ F : Sym2NatFinset, F ∈ l ↔ F ⊆ Er ∧ (F : Set (Sym2 ℕ)) ∈ G.sep) :
    (∃ sub ∈ listSublists (minimalInList l),
      sub.length = G.ends.toNat ∧ pairwiseDisjointBool sub = true) ↔
      (Er : Set (Sym2 ℕ)) ∈ G.sepmax := by
  let k : ℕ := G.ends.toNat
  have hk : (k : ℕ∞) = G.ends := ENat.natCast_toNat hends.ne
  have hk2 : 2 ≤ k := by rw [← hk] at h2; exact_mod_cast h2
  rw [hEr, lemma_3_15_part3 hinf hconn hloc hends h2 hw₀ r]
  constructor
  · rintro ⟨sub, hsub, hlen, hdisj⟩
    rw [mem_listSublists_iff] at hsub
    rw [pairwiseDisjointBool_eq_true_iff] at hdisj
    refine ⟨fun i : Fin k ↦ (sub[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm) : Set (Sym2 ℕ)),
      ?_, fun i : Fin k ↦ ?_⟩
    · intro i j hij
      have hpw := List.pairwise_iff_getElem.mp hdisj
      have hi : i.1 < sub.length := Nat.lt_of_lt_of_eq i.2 hlen.symm
      have hj : j.1 < sub.length := Nat.lt_of_lt_of_eq j.2 hlen.symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact Finset.disjoint_coe.mpr (hpw i.1 j.1 hi hj hlt)
      · exact (Finset.disjoint_coe.mpr (hpw j.1 i.1 hj hi hgt)).symm
    · have hmem : sub[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm) ∈ minimalInList l :=
        hsub.mem (List.getElem_mem _)
      obtain ⟨hFE, hmin⟩ := (mem_minimalInList_iff hl _).mp hmem
      exact ⟨hEr ▸ Finset.coe_subset.mpr hFE, hmin⟩
  · rintro ⟨S, hdisj, hS⟩
    have hSfin : ∀ i : Fin k, (S i).Finite := fun i ↦
      (hEr ▸ Er.finite_toSet).subset (hS i).1
    let F : Fin k → Sym2NatFinset := fun i ↦ (hSfin i).toFinset
    have hFcoe : ∀ i : Fin k, (F i : Set (Sym2 ℕ)) = S i := fun i ↦ (hSfin i).coe_toFinset
    have hFmem : ∀ i : Fin k, F i ∈ minimalInList l := fun i ↦
      (mem_minimalInList_iff hl (F i)).mpr
        ⟨Finset.coe_subset.mp (hEr ▸ (hFcoe i ▸ (hS i).1)), hFcoe i ▸ (hS i).2⟩
    have hFinj : Function.Injective F := by
      intro i j hij
      by_contra hne
      have hsep_mem : S i ∈ G.sep := (hS i).2.prop
      have hne_emp : (S i).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        rintro hemp
        rw [hemp, SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff,
          ← hconn.cast_compCountNat_eq Set.finite_empty, ← G.comp_def ∅] at hsep_mem
        have hEinf := hconn.infinite_edgeSet_of_infinite_vertexSet hinf
        have h1' : (G.comp ∅ : ℕ∞) = 1 := by
          rw [SubNatSimpleGraph.comp_def, Graph.compCountNat_def,
            infCompCount_empty_eq_one hconn hEinf]; rfl
        rw [h1'] at hsep_mem
        exact absurd hsep_mem.2.2 (by decide)
      obtain ⟨e₀, he₀⟩ := hne_emp
      have he₀' : e₀ ∈ S j := by rw [← hFcoe j, ← hij, hFcoe i]; exact he₀
      exact Set.disjoint_left.mp (hdisj hne) he₀ he₀'
    let imgs : Finset Sym2NatFinset := Finset.univ.image F
    let sub : List Sym2NatFinset := (minimalInList l).filter fun x ↦ decide (x ∈ imgs)
    refine ⟨sub, mem_listSublists_iff.mpr List.filter_sublist, ?_, ?_⟩
    · have hnd : sub.Nodup := (((listDedup_props l).1).filter _).filter _
      have hset : sub.toFinset = imgs := by
        ext x
        simp only [sub, List.mem_toFinset, List.mem_filter, decide_eq_true_iff, imgs,
          Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun ⟨i, hi⟩ ↦ ⟨hi ▸ hFmem i, i, hi⟩⟩
      rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_image_of_injective _ hFinj,
        Finset.card_fin]
    · rw [pairwiseDisjointBool_eq_true_iff]
      refine (((listDedup_props l).1).filter _).filter _ |>.pairwise_of_forall_ne
        fun x hx y hy hxy ↦ ?_
      simp only [List.mem_filter, decide_eq_true_iff, imgs, Finset.mem_image,
        Finset.mem_univ, true_and] at hx hy
      obtain ⟨_, i, rfl⟩ := hx
      obtain ⟨_, j, rfl⟩ := hy
      have hij : i ≠ j := fun h ↦ hxy (congrArg F h)
      exact Finset.disjoint_coe.mp (by rw [hFcoe i, hFcoe j]; exact hdisj hij)

end SphereSepmaxCounting

end Papers.arxiv_2409_03113
