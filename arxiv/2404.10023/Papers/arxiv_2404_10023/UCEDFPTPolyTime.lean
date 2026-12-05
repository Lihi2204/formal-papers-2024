module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEDFPTLeafSolve
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Multi-Tape TM Proofs for `UCED` FPT Primitives (`arXiv:2404.10023`, §5.3)

This module proves `ComputableInPolyTime` on `MultiTapeTM` for all branching and leaf-solver
primitives defined in `UCEDFPTExec`, `UCEDFPTLeafSmall`, and `UCEDFPTLeafSolve`:
- `deleteEdgesGraph`, `edgeCountNat`,
- `isInducedC4Bool`, `findInducedC4`,
- `p3PartnersList`, `findHighScoreEdge`,
- `canTileSmall6`, `canTileMaxDeg2`, `checkNonUnivColoring`, `canTileSmallNonUniv`,
- `compCanTile`, `solveLeaf`.
-/

public section

namespace Papers.arxiv_2404_10023

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-! ### Section 1: Edge Deletion, Edge Count, `C_4` Finder, and Score-`≥ 3` Finder -/

private theorem cpt_graph_vertices :
    ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop

private theorem cpt_graph_edges :
    ComputableInPolyTime Graph.edges encGraph (encList (encPair encNat encNat)) := by fun_prop

private theorem cpt_nat_beq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => f x == g x) enc encBool :=
  ComputableInPolyTime.beq hf hg

private theorem cpt_nat_bne {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => f x != g x) enc encBool :=
  ComputableInPolyTime.bne hf hg

private theorem cpt_nat_lt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => decide (f x < g x)) enc encBool := by
  have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool := by polytime
  exact hlt.comp (hf.prod hg)

private theorem cpt_unary_dvd {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x ∣ g x)) enc encBool :=
  (ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_mod' hg hf) (const 0)).of_enc_eq
    fun x => by
      by_cases h : f x ∣ g x
      · simp [h, Nat.dvd_iff_mod_eq_zero.mp h]
      · have hne : g x % f x ≠ 0 := fun hm => h (Nat.dvd_iff_mod_eq_zero.mpr hm)
        simp [h, hne]

@[fun_prop]
theorem computableInPolyTime_deleteEdgesGraph :
    ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) => deleteEdgesGraph p.1 p.2)
      (encPair encGraph (encList (encPair encNat encNat))) encGraph := by
  let e0 := encPair encGraph (encList (encPair encNat encNat))
  let e1 := encPair e0 (encPair encNat encNat)
  let e2 := encPair e1 (encPair encNat encNat)
  have hv : ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) => p.1.vertices)
      e0 (encList encNat) :=
    cpt_graph_vertices.comp (fst encGraph (encList (encPair encNat encNat)))
  have he : ComputableInPolyTime
      (fun p : Graph × List (ℕ × ℕ) => p.1.edges.filter fun e =>
        !(p.2.any fun d => (e.1 == d.1 && e.2 == d.2) || (e.1 == d.2 && e.2 == d.1)))
      e0 (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput
      (cpt_graph_edges.comp (fst encGraph (encList (encPair encNat encNat)))) ?_
    refine bool_not.comp (ComputableInPolyTime.anyWithInput
      ((snd encGraph (encList (encPair encNat encNat))).comp (fst e0 (encPair encNat encNat))) ?_)
    have he1 : ComputableInPolyTime
        (fun q : ((Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1) e2 encNat :=
      (fst encNat encNat).comp
        ((snd e0 (encPair encNat encNat)).comp (fst e1 (encPair encNat encNat)))
    have he2 : ComputableInPolyTime
        (fun q : ((Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2) e2 encNat :=
      (snd encNat encNat).comp
        ((snd e0 (encPair encNat encNat)).comp (fst e1 (encPair encNat encNat)))
    have hd1 : ComputableInPolyTime
        (fun q : ((Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1) e2 encNat :=
      (fst encNat encNat).comp (snd e1 (encPair encNat encNat))
    have hd2 : ComputableInPolyTime
        (fun q : ((Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2) e2 encNat :=
      (snd encNat encNat).comp (snd e1 (encPair encNat encNat))
    exact bool_or.comp
      ((bool_and.comp ((cpt_nat_beq he1 hd1).prod (cpt_nat_beq he2 hd2))).prod
       (bool_and.comp ((cpt_nat_beq he1 hd2).prod (cpt_nat_beq he2 hd1))))
  exact encGraph_mk_polyTime hv he

@[fun_prop]
theorem computableInPolyTime_edgeCountNat :
    ComputableInPolyTime edgeCountNat encGraph encUnary := by
  refine (ComputableInPolyTime.length_list encNat).comp ?_
  refine ComputableInPolyTime.flatMapWithInput cpt_graph_vertices ?_
  let e1 := encPair encGraph encNat
  refine ComputableInPolyTime.filterWithInput
    (cpt_graph_vertices.comp (fst encGraph encNat)) ?_
  have hlt := cpt_nat_lt ((snd encGraph encNat).comp (fst e1 encNat)) (snd e1 encNat)
  have hadj := Graph.computableInPolyTime_adjBool_comp
    ((fst encGraph encNat).comp (fst e1 encNat))
    ((snd encGraph encNat).comp (fst e1 encNat)) (snd e1 encNat)
  exact bool_and.comp (hlt.prod hadj)

@[fun_prop]
theorem computableInPolyTime_findInducedC4 :
    ComputableInPolyTime findInducedC4 encGraph
      (encOption (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
  let encQ := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hcand : ComputableInPolyTime
      (fun G : Graph =>
        ((G.vertices.flatMap fun a =>
          G.vertices.flatMap fun b =>
          G.vertices.flatMap fun c =>
          G.vertices.map fun d => ((a, b), (c, d))).filter
          fun q => isInducedC4Bool G q.1.1 q.1.2 q.2.1 q.2.2))
      encGraph (encList encQ) := by
    let e1 := encPair encGraph encNat
    let e2 := encPair e1 encNat
    let e3 := encPair e2 encNat
    let e4 := encPair e3 encNat
    refine ComputableInPolyTime.filterWithInput ?_ ?_
    · refine ComputableInPolyTime.flatMapWithInput cpt_graph_vertices ?_
      refine ComputableInPolyTime.flatMapWithInput
        (cpt_graph_vertices.comp (fst encGraph encNat)) ?_
      refine ComputableInPolyTime.flatMapWithInput
        (cpt_graph_vertices.comp ((fst encGraph encNat).comp (fst e1 encNat))) ?_
      refine ComputableInPolyTime.mapWithInput
        (cpt_graph_vertices.comp
          ((fst encGraph encNat).comp ((fst e1 encNat).comp (fst e2 encNat)))) ?_
      have ha : ComputableInPolyTime
          (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) e4 encNat :=
        (snd encGraph encNat).comp ((fst e1 encNat).comp ((fst e2 encNat).comp (fst e3 encNat)))
      have hb : ComputableInPolyTime
          (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) e4 encNat :=
        (snd e1 encNat).comp ((fst e2 encNat).comp (fst e3 encNat))
      have hc : ComputableInPolyTime
          (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) e4 encNat :=
        (snd e2 encNat).comp (fst e3 encNat)
      have hd : ComputableInPolyTime
          (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.2) e4 encNat := snd e3 encNat
      exact (ha.prod hb).prod (hc.prod hd)
    · let eP := encPair encGraph encQ
      have hG : ComputableInPolyTime
          (fun q : Graph × ((ℕ × ℕ) × (ℕ × ℕ)) => q.1) eP encGraph := fst encGraph encQ
      have ha : ComputableInPolyTime
          (fun q : Graph × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.1.1) eP encNat :=
        (fst encNat encNat).comp ((fst (encPair encNat encNat) (encPair encNat encNat)).comp
          (snd encGraph encQ))
      have hb : ComputableInPolyTime
          (fun q : Graph × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.1.2) eP encNat :=
        (snd encNat encNat).comp ((fst (encPair encNat encNat) (encPair encNat encNat)).comp
          (snd encGraph encQ))
      have hc : ComputableInPolyTime
          (fun q : Graph × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.2.1) eP encNat :=
        (fst encNat encNat).comp ((snd (encPair encNat encNat) (encPair encNat encNat)).comp
          (snd encGraph encQ))
      have hd : ComputableInPolyTime
          (fun q : Graph × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.2.2) eP encNat :=
        (snd encNat encNat).comp ((snd (encPair encNat encNat) (encPair encNat encNat)).comp
          (snd encGraph encQ))
      have h1 := cpt_nat_bne ha hb
      have h2 := cpt_nat_bne ha hc
      have h3 := cpt_nat_bne ha hd
      have h4 := cpt_nat_bne hb hc
      have h5 := cpt_nat_bne hb hd
      have h6 := cpt_nat_bne hc hd
      have h7 := Graph.computableInPolyTime_adjBool_comp hG ha hb
      have h8 := Graph.computableInPolyTime_adjBool_comp hG hb hc
      have h9 := Graph.computableInPolyTime_adjBool_comp hG hc hd
      have h10 := Graph.computableInPolyTime_adjBool_comp hG hd ha
      have h11 := bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG ha hc)
      have h12 := bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG hb hd)
      exact bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
        ((bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
        ((bool_and.comp ((bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).prod h4)).prod
        h5)).prod h6)).prod h7)).prod h8)).prod h9)).prod h10)).prod h11)).prod h12)
  exact (ComputableInPolyTime.head? encQ).comp hcand

@[fun_prop]
theorem computableInPolyTime_p3PartnersList :
    ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p3PartnersList p.1 p.2.1 p.2.2)
      (encPair encGraph (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
  let e0 := encPair encGraph (encPair encNat encNat)
  let e1 := encPair e0 encNat
  have hG : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × ℕ => q.1.1) e1 encGraph :=
    (fst encGraph (encPair encNat encNat)).comp (fst e0 encNat)
  have hu : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × ℕ => q.1.2.1) e1 encNat :=
    (fst encNat encNat).comp ((snd encGraph (encPair encNat encNat)).comp (fst e0 encNat))
  have hv : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × ℕ => q.1.2.2) e1 encNat :=
    (snd encNat encNat).comp ((snd encGraph (encPair encNat encNat)).comp (fst e0 encNat))
  have hw : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × ℕ => q.2) e1 encNat :=
    snd e0 encNat
  have hL1 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        (p.1.vertices.filter fun w => p.1.adjBool p.2.1 w && (w != p.2.2) &&
          !p.1.adjBool p.2.2 w).map fun w => (p.2.1, w))
      e0 (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput ?_ (hu.prod hw)
    refine ComputableInPolyTime.filterWithInput
      (cpt_graph_vertices.comp (fst encGraph (encPair encNat encNat))) ?_
    exact bool_and.comp ((bool_and.comp
      ((Graph.computableInPolyTime_adjBool_comp hG hu hw).prod (cpt_nat_bne hw hv))).prod
      (bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG hv hw)))
  have hL2 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        (p.1.vertices.filter fun w => p.1.adjBool p.2.2 w && (w != p.2.1) &&
          !p.1.adjBool p.2.1 w).map fun w => (p.2.2, w))
      e0 (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput ?_ (hv.prod hw)
    refine ComputableInPolyTime.filterWithInput
      (cpt_graph_vertices.comp (fst encGraph (encPair encNat encNat))) ?_
    exact bool_and.comp ((bool_and.comp
      ((Graph.computableInPolyTime_adjBool_comp hG hv hw).prod (cpt_nat_bne hw hu))).prod
      (bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG hu hw)))
  exact ComputableInPolyTime.listAppend' hL1 hL2

@[fun_prop]
theorem computableInPolyTime_findHighScoreEdge :
    ComputableInPolyTime findHighScoreEdge encGraph (encOption (encPair encNat encNat)) := by
  have hcand : ComputableInPolyTime
      (fun G : Graph =>
        (G.vertices.flatMap fun u => G.vertices.map fun v => (u, v)).filter
          fun e => decide (e.1 < e.2) && G.adjBool e.1 e.2 &&
            decide (3 ≤ (p3PartnersList G e.1 e.2).length))
      encGraph (encList (encPair encNat encNat)) := by
    let e0 := encPair encGraph (encPair encNat encNat)
    refine ComputableInPolyTime.filterWithInput ?_ ?_
    · refine ComputableInPolyTime.flatMapWithInput cpt_graph_vertices ?_
      exact ComputableInPolyTime.mapWithInput
        (cpt_graph_vertices.comp (fst encGraph encNat))
        (((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod
          (snd (encPair encGraph encNat) encNat))
    · have hG : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.1) e0 encGraph :=
        fst encGraph (encPair encNat encNat)
      have hu : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.2.1) e0 encNat :=
        (fst encNat encNat).comp (snd encGraph (encPair encNat encNat))
      have hv : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.2.2) e0 encNat :=
        (snd encNat encNat).comp (snd encGraph (encPair encNat encNat))
      have hlen : ComputableInPolyTime
          (fun q : Graph × (ℕ × ℕ) => (p3PartnersList q.1 q.2.1 q.2.2).length) e0 encUnary :=
        (ComputableInPolyTime.length_list (encPair encNat encNat)).comp
          computableInPolyTime_p3PartnersList
      have hge3 : ComputableInPolyTime
          (fun q : Graph × (ℕ × ℕ) => decide (3 ≤ (p3PartnersList q.1 q.2.1 q.2.2).length))
          e0 encBool :=
        ComputableInPolyTime.unary_le' (const 3) hlen
      exact bool_and.comp ((bool_and.comp
        ((cpt_nat_lt hu hv).prod (Graph.computableInPolyTime_adjBool_comp hG hu hv))).prod hge3)
  exact (ComputableInPolyTime.head? (encPair encNat encNat)).comp hcand

/-! ### Section 2: Leaf Tiling Subroutines and `solveLeaf` -/

@[fun_prop]
theorem computableInPolyTime_canTileSmall6 :
    ComputableInPolyTime (fun p : Graph × ℕ => canTileSmall6 p.1 p.2)
      (encPair encGraph encUnary) encBool := by
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1)
      (encPair encGraph encUnary) encGraph := fst _ _
  have hc : ComputableInPolyTime (fun p : Graph × ℕ => p.2)
      (encPair encGraph encUnary) encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices.length)
      (encPair encGraph encUnary) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (cpt_graph_vertices.comp hG)
  have hclqAll : ComputableInPolyTime (fun p : Graph × ℕ => isCliqueList p.1 p.1.vertices)
      (encPair encGraph encUnary) encBool :=
    computableInPolyTime_isCliqueList.comp (hG.prod (cpt_graph_vertices.comp hG))
  have h24 : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.vertices.any fun a => p.1.vertices.any fun b =>
        (a != b) && p.1.adjBool a b &&
        isCliqueList p.1 (p.1.vertices.filter fun x => (x != a) && (x != b)))
      (encPair encGraph encUnary) encBool := by
    refine ComputableInPolyTime.anyWithInput (cpt_graph_vertices.comp hG) ?_
    refine ComputableInPolyTime.anyWithInput
      (cpt_graph_vertices.comp ((fst encGraph encUnary).comp (fst _ _))) ?_
    let encQ := encPair (encPair (encPair encGraph encUnary) encNat) encNat
    have hG' : ComputableInPolyTime (fun q : ((Graph × ℕ) × ℕ) × ℕ => q.1.1.1) encQ encGraph :=
      (fst encGraph encUnary).comp ((fst (encPair encGraph encUnary) encNat).comp (fst _ _))
    have ha : ComputableInPolyTime (fun q : ((Graph × ℕ) × ℕ) × ℕ => q.1.2) encQ encNat :=
      (snd (encPair encGraph encUnary) encNat).comp (fst _ _)
    have hb : ComputableInPolyTime (fun q : ((Graph × ℕ) × ℕ) × ℕ => q.2) encQ encNat := snd _ _
    have hrem : ComputableInPolyTime
        (fun q : ((Graph × ℕ) × ℕ) × ℕ =>
          q.1.1.1.vertices.filter fun x => (x != q.1.2) && (x != q.2))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (cpt_graph_vertices.comp hG') ?_
      exact bool_and.comp ((cpt_nat_bne (snd encQ encNat) (ha.comp (fst encQ encNat))).prod
        (cpt_nat_bne (snd encQ encNat) (hb.comp (fst encQ encNat))))
    exact bool_and.comp ((bool_and.comp ((cpt_nat_bne ha hb).prod
      (Graph.computableInPolyTime_adjBool_comp hG' ha hb))).prod
      (computableInPolyTime_isCliqueList.comp (hG'.prod hrem)))
  have h26 : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.vertices.any fun a => p.1.vertices.any fun b =>
        p.1.vertices.any fun u => p.1.vertices.any fun v =>
          (a != b) && (a != u) && (a != v) && (b != u) && (b != v) && (u != v) &&
          p.1.adjBool a b && p.1.adjBool u v &&
          isCliqueList p.1 (p.1.vertices.filter fun x =>
            (x != a) && (x != b) && (x != u) && (x != v)))
      (encPair encGraph encUnary) encBool := by
    let e0 := encPair encGraph encUnary
    let e1 := encPair e0 encNat
    let e2 := encPair e1 encNat
    let e3 := encPair e2 encNat
    let e4 := encPair e3 encNat
    refine ComputableInPolyTime.anyWithInput (cpt_graph_vertices.comp hG) ?_
    refine ComputableInPolyTime.anyWithInput
      (cpt_graph_vertices.comp ((fst encGraph encUnary).comp (fst e0 encNat))) ?_
    refine ComputableInPolyTime.anyWithInput
      (cpt_graph_vertices.comp
        ((fst encGraph encUnary).comp ((fst e0 encNat).comp (fst e1 encNat)))) ?_
    refine ComputableInPolyTime.anyWithInput
      (cpt_graph_vertices.comp
        ((fst encGraph encUnary).comp
          ((fst e0 encNat).comp ((fst e1 encNat).comp (fst e2 encNat))))) ?_
    have hG' : ComputableInPolyTime
        (fun q : ((((Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1) e4 encGraph :=
      (fst encGraph encUnary).comp
        ((fst e0 encNat).comp ((fst e1 encNat).comp ((fst e2 encNat).comp (fst e3 encNat))))
    have ha : ComputableInPolyTime
        (fun q : ((((Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) e4 encNat :=
      (snd e0 encNat).comp ((fst e1 encNat).comp ((fst e2 encNat).comp (fst e3 encNat)))
    have hb : ComputableInPolyTime
        (fun q : ((((Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) e4 encNat :=
      (snd e1 encNat).comp ((fst e2 encNat).comp (fst e3 encNat))
    have hu : ComputableInPolyTime
        (fun q : ((((Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) e4 encNat :=
      (snd e2 encNat).comp (fst e3 encNat)
    have hv : ComputableInPolyTime
        (fun q : ((((Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.2) e4 encNat := snd e3 encNat
    have hrem : ComputableInPolyTime
        (fun q : ((((Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1.vertices.filter fun x =>
          (x != q.1.1.1.2) && (x != q.1.1.2) && (x != q.1.2) && (x != q.2))
        e4 (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (cpt_graph_vertices.comp hG') ?_
      exact bool_and.comp ((bool_and.comp ((bool_and.comp
        ((cpt_nat_bne (snd e4 encNat) (ha.comp (fst e4 encNat))).prod
         (cpt_nat_bne (snd e4 encNat) (hb.comp (fst e4 encNat))))).prod
        (cpt_nat_bne (snd e4 encNat) (hu.comp (fst e4 encNat))))).prod
        (cpt_nat_bne (snd e4 encNat) (hv.comp (fst e4 encNat))))
    exact bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
      ((bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
        ((cpt_nat_bne ha hb).prod (cpt_nat_bne ha hu))).prod (cpt_nat_bne ha hv))).prod
        (cpt_nat_bne hb hu))).prod (cpt_nat_bne hb hv))).prod (cpt_nat_bne hu hv))).prod
        (Graph.computableInPolyTime_adjBool_comp hG' ha hb))).prod
        (Graph.computableInPolyTime_adjBool_comp hG' hu hv))).prod
      (computableInPolyTime_isCliqueList.comp (hG'.prod hrem)))
  have h36 : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.vertices.any fun a => p.1.vertices.any fun b =>
        p.1.vertices.any fun u =>
          (a != b) && (a != u) && (b != u) &&
          p.1.adjBool a b && p.1.adjBool a u && p.1.adjBool b u &&
          isCliqueList p.1 (p.1.vertices.filter fun x => (x != a) && (x != b) && (x != u)))
      (encPair encGraph encUnary) encBool := by
    let e0 := encPair encGraph encUnary
    let e1 := encPair e0 encNat
    let e2 := encPair e1 encNat
    let e3 := encPair e2 encNat
    refine ComputableInPolyTime.anyWithInput (cpt_graph_vertices.comp hG) ?_
    refine ComputableInPolyTime.anyWithInput
      (cpt_graph_vertices.comp ((fst encGraph encUnary).comp (fst e0 encNat))) ?_
    refine ComputableInPolyTime.anyWithInput
      (cpt_graph_vertices.comp
        ((fst encGraph encUnary).comp ((fst e0 encNat).comp (fst e1 encNat)))) ?_
    have hG' : ComputableInPolyTime
        (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) e3 encGraph :=
      (fst encGraph encUnary).comp ((fst e0 encNat).comp ((fst e1 encNat).comp (fst e2 encNat)))
    have ha : ComputableInPolyTime
        (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) e3 encNat :=
      (snd e0 encNat).comp ((fst e1 encNat).comp (fst e2 encNat))
    have hb : ComputableInPolyTime
        (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) e3 encNat :=
      (snd e1 encNat).comp (fst e2 encNat)
    have hu : ComputableInPolyTime
        (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.2) e3 encNat := snd e2 encNat
    have hrem : ComputableInPolyTime
        (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.vertices.filter fun x =>
          (x != q.1.1.2) && (x != q.1.2) && (x != q.2))
        e3 (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (cpt_graph_vertices.comp hG') ?_
      exact bool_and.comp ((bool_and.comp
        ((cpt_nat_bne (snd e3 encNat) (ha.comp (fst e3 encNat))).prod
         (cpt_nat_bne (snd e3 encNat) (hb.comp (fst e3 encNat))))).prod
        (cpt_nat_bne (snd e3 encNat) (hu.comp (fst e3 encNat))))
    exact bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
      ((bool_and.comp ((bool_and.comp ((cpt_nat_bne ha hb).prod (cpt_nat_bne ha hu))).prod
        (cpt_nat_bne hb hu))).prod
        (Graph.computableInPolyTime_adjBool_comp hG' ha hb))).prod
        (Graph.computableInPolyTime_adjBool_comp hG' ha hu))).prod
        (Graph.computableInPolyTime_adjBool_comp hG' hb hu))).prod
      (computableInPolyTime_isCliqueList.comp (hG'.prod hrem)))
  exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hc (const 1)) (const true)
    (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hc hn) hclqAll
      (ComputableInPolyTime.ite
        (bool_and.comp ((ComputableInPolyTime.unary_beq hc (const 2)).prod
          (ComputableInPolyTime.unary_beq hn (const 4)))) h24
        (ComputableInPolyTime.ite
          (bool_and.comp ((ComputableInPolyTime.unary_beq hc (const 2)).prod
            (ComputableInPolyTime.unary_beq hn (const 6)))) h26
          (ComputableInPolyTime.ite
            (bool_and.comp ((ComputableInPolyTime.unary_beq hc (const 3)).prod
              (ComputableInPolyTime.unary_beq hn (const 6)))) h36
            (const false)))))

@[fun_prop]
theorem computableInPolyTime_canTileMaxDeg2 :
    ComputableInPolyTime (fun p : Graph × ℕ => canTileMaxDeg2 p.1 p.2)
      (encPair encGraph encUnary) encBool := by
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1)
      (encPair encGraph encUnary) encGraph := fst _ _
  have hc : ComputableInPolyTime (fun p : Graph × ℕ => p.2)
      (encPair encGraph encUnary) encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices.length)
      (encPair encGraph encUnary) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (cpt_graph_vertices.comp hG)
  have hclqAll : ComputableInPolyTime (fun p : Graph × ℕ => isCliqueList p.1 p.1.vertices)
      (encPair encGraph encUnary) encBool :=
    computableInPolyTime_isCliqueList.comp (hG.prod (cpt_graph_vertices.comp hG))
  have hn3 : ComputableInPolyTime (fun p : Graph × ℕ => decide (p.1.vertices.length = 3))
      (encPair encGraph encUnary) encBool :=
    (ComputableInPolyTime.unary_beq hn (const 3)).of_enc_eq fun p => by
      by_cases h : p.1.vertices.length = 3 <;> simp [h]
  exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hc (const 1)) (const true)
    (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hc (const 2))
      (cpt_unary_dvd (const 2) hn)
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hc (const 3))
        (bool_and.comp (hn3.prod hclqAll))
        (const false)))

@[fun_prop]
theorem computableInPolyTime_checkNonUnivColoring :
    ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ =>
        checkNonUnivColoring p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary)
        (encList encUnary))
      encBool := by
  let encIn := encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary)
    (encList encUnary)
  have hG : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ => p.1.1.1.1)
      encIn encGraph := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hR : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ => p.1.1.1.2)
      encIn (encList encNat) := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have huLen : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ => p.1.1.2)
      encIn encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hc : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ => p.1.2)
      encIn encUnary := (snd _ _).comp (fst _ _)
  have hcols : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ => p.2)
      encIn (encList encUnary) := snd _ _
  have hidxs : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ => List.range p.1.1.1.2.length)
      encIn (encList encUnary) := by
    have hlen : ComputableInPolyTime
        (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ => p.1.1.1.2.length) encIn encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hR
    polytime
  have hclqOk : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ =>
        (List.range p.1.1.1.2.length).all fun i => (List.range p.1.1.1.2.length).all fun j =>
          (i == j) || (p.2.getD i 0 != p.2.getD j 0) ||
          p.1.1.1.1.adjBool (p.1.1.1.2.getD i 0) (p.1.1.1.2.getD j 0))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hidxs ?_
    refine ComputableInPolyTime.allWithInput (hidxs.comp (fst encIn encUnary)) ?_
    let e2 := encPair (encPair encIn encUnary) encUnary
    have hi : ComputableInPolyTime
        (fun q : (((((Graph × List ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2) e2 encUnary :=
      (snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)
    have hj : ComputableInPolyTime
        (fun q : (((((Graph × List ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => q.2) e2 encUnary :=
      snd (encPair encIn encUnary) encUnary
    have hp := (fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)
    have hci := ComputableInPolyTime.listGetDWithInput (hcols.comp hp) hi 0
    have hcj := ComputableInPolyTime.listGetDWithInput (hcols.comp hp) hj 0
    have hri := ComputableInPolyTime.listGetDWithInput (hR.comp hp) hi 0
    have hrj := ComputableInPolyTime.listGetDWithInput (hR.comp hp) hj 0
    have hneq_c : ComputableInPolyTime
        (fun q : (((((Graph × List ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
          q.1.1.2.getD q.1.2 0 != q.1.1.2.getD q.2 0) e2 encBool :=
      ComputableInPolyTime.bne hci hcj
    exact bool_or.comp ((bool_or.comp
      ((ComputableInPolyTime.unary_beq hi hj).prod hneq_c)).prod
      (Graph.computableInPolyTime_adjBool_comp (hG.comp hp) hri hrj))
  have hsz_col : ∀ col : ℕ, ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ =>
        ((List.range p.1.1.1.2.length).filter fun i => p.2.getD i 0 == col).length)
      encIn encUnary := fun col => by
    refine (ComputableInPolyTime.length_list encUnary).comp ?_
    refine ComputableInPolyTime.filterWithInput hidxs ?_
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.listGetDWithInput (hcols.comp (fst encIn encUnary))
        (snd encIn encUnary) 0) (const col)
  have hterm : ∀ col : ℕ, ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ =>
        let s := ((List.range p.1.1.1.2.length).filter fun i => p.2.getD i 0 == col).length
        if s == 0 then 0 else p.1.2 - s)
      encIn encUnary := fun col =>
    ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq (hsz_col col) (const 0))
      (const 0) (ComputableInPolyTime.unary_sub' hc (hsz_col col))
  have hsizesOk : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ =>
        ([0, 1, 2, 3, 4] : List ℕ).all fun col =>
          decide (((List.range p.1.1.1.2.length).filter fun i => p.2.getD i 0 == col).length ≤
            p.1.2))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encUnary)
      (const ([0, 1, 2, 3, 4] : List ℕ)) ?_
    have hsz : ComputableInPolyTime
        (fun q : ((((Graph × List ℕ) × ℕ) × ℕ) × List ℕ) × ℕ =>
          ((List.range q.1.1.1.1.2.length).filter fun i => q.1.2.getD i 0 == q.2).length)
        (encPair encIn encUnary) encUnary := by
      refine (ComputableInPolyTime.length_list encUnary).comp ?_
      refine ComputableInPolyTime.filterWithInput (hidxs.comp (fst encIn encUnary)) ?_
      exact ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.listGetDWithInput
          (hcols.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)))
          (snd (encPair encIn encUnary) encUnary) 0)
        ((snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary))
    exact ComputableInPolyTime.unary_le' hsz (hc.comp (fst encIn encUnary))
  have hdefSum : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ =>
        (([0, 1, 2, 3, 4] : List ℕ).map fun col =>
          let s := ((List.range p.1.1.1.2.length).filter fun i => p.2.getD i 0 == col).length
          if s == 0 then 0 else p.1.2 - s).sum)
      encIn encUnary := by
    have hadd := ComputableInPolyTime.unary_add' (hterm 0)
      (ComputableInPolyTime.unary_add' (hterm 1)
        (ComputableInPolyTime.unary_add' (hterm 2)
          (ComputableInPolyTime.unary_add' (hterm 3) (hterm 4))))
    exact hadd.of_enc_eq fun p => by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact bool_and.comp ((bool_and.comp (hclqOk.prod hsizesOk)).prod
    (ComputableInPolyTime.unary_le' hdefSum huLen))

private abbrev NonUnivCtx := ((Graph × List ℕ) × ℕ) × ℕ

private abbrev encNonUnivCtx : NonUnivCtx ↪ List Bool :=
  encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary

private theorem cpt_any_step {α : Type} {enc : α ↪ List Bool} (L : List ℕ)
    {f : α × List ℕ → Bool}
    (hf : ComputableInPolyTime f (encPair enc (encList encUnary)) encBool) :
    ComputableInPolyTime
      (fun p : α × List ℕ => L.any fun c => f (p.1, c :: p.2))
      (encPair enc (encList encUnary)) encBool := by
  let e0 := encPair enc (encList encUnary)
  refine ComputableInPolyTime.anyWithInput (encA := encUnary) (const L) ?_
  have hcons : ComputableInPolyTime (fun q : (α × List ℕ) × ℕ => q.2 :: q.1.2)
      (encPair e0 encUnary) (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp
      ((snd e0 encUnary).prod ((snd enc (encList encUnary)).comp (fst e0 encUnary)))
  exact hf.comp (((fst enc (encList encUnary)).comp (fst e0 encUnary)).prod hcons)

private theorem any5_rev_eq (L : List ℕ) (f : List ℕ → Bool) :
    (L.any fun c4 => L.any fun c3 => L.any fun c2 => L.any fun c1 => L.any fun c0 =>
      f [c0, c1, c2, c3, c4]) =
    (L.any fun c0 => L.any fun c1 => L.any fun c2 => L.any fun c3 => L.any fun c4 =>
      f [c0, c1, c2, c3, c4]) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨c4, h4, c3, h3, c2, h2, c1, h1, c0, h0, hok⟩
    exact ⟨c0, h0, c1, h1, c2, h2, c3, h3, c4, h4, hok⟩
  · rintro ⟨c0, h0, c1, h1, c2, h2, c3, h3, c4, h4, hok⟩
    exact ⟨c4, h4, c3, h3, c2, h2, c1, h1, c0, h0, hok⟩

private theorem cpt_any5_gen {α : Type} {enc : α ↪ List Bool} (L : List ℕ)
    {f : α × List ℕ → Bool}
    (hf : ComputableInPolyTime f (encPair enc (encList encUnary)) encBool) :
    ComputableInPolyTime
      (fun a : α => L.any fun c0 => L.any fun c1 => L.any fun c2 => L.any fun c3 =>
        L.any fun c4 => f (a, [c0, c1, c2, c3, c4]))
      enc encBool := by
  have h5 := cpt_any_step L (cpt_any_step L (cpt_any_step L (cpt_any_step L (cpt_any_step L hf))))
  exact (h5.comp (id'.prod (const ([] : List ℕ)))).of_enc_eq fun a =>
    congrArg encBool (any5_rev_eq L fun cols => f (a, cols)).symm

@[fun_prop]
theorem computableInPolyTime_canTileSmallNonUniv :
    ComputableInPolyTime (fun p : Graph × ℕ => canTileSmallNonUniv p.1 p.2)
      (encPair encGraph encUnary) encBool := by
  let e0 := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) e0 encGraph := fst _ _
  have hc : ComputableInPolyTime (fun p : Graph × ℕ => p.2) e0 encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices.length) e0 encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (cpt_graph_vertices.comp hG)
  have hUlen : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (p.1.vertices.filter fun u => degreeNat p.1 u == p.1.vertices.length - 1).length)
      e0 encUnary := by
    refine (ComputableInPolyTime.length_list encNat).comp ?_
    refine ComputableInPolyTime.filterWithInput (cpt_graph_vertices.comp hG) ?_
    exact ComputableInPolyTime.unary_beq
      (computableInPolyTime_degreeNat.comp ((hG.comp (fst e0 encNat)).prod (snd e0 encNat)))
      (ComputableInPolyTime.unary_sub' (hn.comp (fst e0 encNat)) (const 1))
  have hR : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        p.1.vertices.filter fun u => degreeNat p.1 u != p.1.vertices.length - 1)
      e0 (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (cpt_graph_vertices.comp hG) ?_
    exact ComputableInPolyTime.bne
      (computableInPolyTime_degreeNat.comp ((hG.comp (fst e0 encNat)).prod (snd e0 encNat)))
      (ComputableInPolyTime.unary_sub' (hn.comp (fst e0 encNat)) (const 1))
  have hctx : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (((p.1, p.1.vertices.filter fun u => degreeNat p.1 u != p.1.vertices.length - 1),
          (p.1.vertices.filter fun u => degreeNat p.1 u == p.1.vertices.length - 1).length),
          p.2)) e0 encNonUnivCtx :=
    ((hG.prod hR).prod hUlen).prod hc
  have hany := (cpt_any5_gen [0, 1, 2, 3, 4] computableInPolyTime_checkNonUnivColoring).comp hctx
  exact bool_and.comp ((cpt_unary_dvd hc hn).prod hany)


@[fun_prop]
theorem computableInPolyTime_compCanTile :
    ComputableInPolyTime (fun p : Graph × ℕ => compCanTile p.1 p.2)
      (encPair encGraph encUnary) encBool := by
  let e0 := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) e0 encGraph := fst _ _
  have hc : ComputableInPolyTime (fun p : Graph × ℕ => p.2) e0 encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices.length) e0 encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (cpt_graph_vertices.comp hG)
  have hdeg2 : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.vertices.all fun u => decide (degreeNat p.1 u ≤ 2))
      e0 encBool := by
    refine ComputableInPolyTime.allWithInput (cpt_graph_vertices.comp hG) ?_
    exact ComputableInPolyTime.unary_le'
      (computableInPolyTime_degreeNat.comp ((hG.comp (fst e0 encNat)).prod (snd e0 encNat)))
      (const 2)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_le' hn (const 6))
    (bool_and.comp ((cpt_unary_dvd hc hn).prod computableInPolyTime_canTileSmall6))
    (ComputableInPolyTime.ite hdeg2
      computableInPolyTime_canTileMaxDeg2 computableInPolyTime_canTileSmallNonUniv)

@[fun_prop]
theorem computableInPolyTime_solveLeaf :
    ComputableInPolyTime (fun p : Graph × ℕ => solveLeaf p.1 p.2)
      (encPair encGraph encUnary) encBool := by
  let e0 := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) e0 encGraph := fst _ _
  have hk : ComputableInPolyTime (fun p : Graph × ℕ => p.2) e0 encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices.length) e0 encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (cpt_graph_vertices.comp hG)
  have hm : ComputableInPolyTime (fun p : Graph × ℕ => edgeCountNat p.1) e0 encUnary :=
    computableInPolyTime_edgeCountNat.comp hG
  have hcs : ComputableInPolyTime
      (fun p : Graph × ℕ => (List.range p.1.vertices.length).map (· + 1))
      e0 (encList encUnary) := by
    have hr : ComputableInPolyTime (fun p : Graph × ℕ => List.range p.1.vertices.length)
        e0 (encList encUnary) := by polytime
    exact ComputableInPolyTime.mapWithInput hr
      (ComputableInPolyTime.unary_add' (snd e0 encUnary) (const 1))
  have hany : ComputableInPolyTime
      (fun p : Graph × ℕ => ((List.range p.1.vertices.length).map (· + 1)).any fun c =>
        decide (c ∣ p.1.vertices.length) &&
        decide (edgeCountNat p.1 - (p.1.vertices.length / c) * (c * (c - 1) / 2) ≤ p.2) &&
        p.1.vertices.all fun v =>
          compCanTile (inducedSubgraphList p.1 (reachableList p.1 v)) c)
      e0 encBool := by
    refine ComputableInPolyTime.anyWithInput hcs ?_
    let e1 := encPair e0 encUnary
    have hp := fst e0 encUnary
    have hc : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) e1 encUnary := snd e0 encUnary
    have hn' := hn.comp hp
    have hm' := hm.comp hp
    have hk' := hk.comp hp
    have hcost : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          decide (edgeCountNat q.1.1 -
            (q.1.1.vertices.length / q.2) * (q.2 * (q.2 - 1) / 2) ≤ q.1.2))
        e1 encBool := by
      have hq := ComputableInPolyTime.unary_div' hn' hc
      have hclq := ComputableInPolyTime.unary_div'
        (ComputableInPolyTime.unary_mul' hc (ComputableInPolyTime.unary_sub' hc (const 1)))
        (const 2)
      have hprod := ComputableInPolyTime.unary_mul' hq hclq
      exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.unary_sub' hm' hprod) hk'
    have hall : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.vertices.all fun v =>
          compCanTile (inducedSubgraphList q.1.1 (reachableList q.1.1 v)) q.2)
        e1 encBool := by
      refine ComputableInPolyTime.allWithInput (cpt_graph_vertices.comp (hG.comp hp)) ?_
      have hG'' := hG.comp (hp.comp (fst e1 encNat))
      have hv : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.2)
          (encPair e1 encNat) encNat := snd e1 encNat
      have hreach := computableInPolyTime_reachableList.comp (hG''.prod hv)
      have hind := computableInPolyTime_inducedSubgraphList.comp (hG''.prod hreach)
      exact computableInPolyTime_compCanTile.comp (hind.prod (hc.comp (fst e1 encNat)))
    exact bool_and.comp ((bool_and.comp ((cpt_unary_dvd hc hn').prod hcost)).prod hall)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hn (const 0)) (const true) hany

end Papers.arxiv_2404_10023
