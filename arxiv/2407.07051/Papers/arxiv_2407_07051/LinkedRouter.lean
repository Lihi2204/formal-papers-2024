module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ColoredGraphEnc
public import PaperLib.Combinatorics.GraphMinor.Linked.LinearLinked
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linked Routing Tables and Stage-1 `3SAT-3` Preparation

This module supplies:
* **Linked subgraph extraction** (`LinkedRouter`, `exists_linkedRouter`): combines Mader's
  theorem and Thomas–Wollan linear linkedness (`PaperLib.Combinatorics.GraphMinor.Linked`) to
  extract a finite lookup table of `t` pairwise vertex-disjoint paths for every permutation of
  `t` terminal pairs whenever `#H.edgeFinset > 33 * t * k`.
* **Stage-1 greedy bipartite edge coloring and routing** (`OccRec`, `PrepData`, `extractOccs`,
  `is3SAT3Syntax`, `greedyColor`, `completePerm`, `routeOccs`, `prepEmbed`,
  `computableInPolyTime_prepEmbed`): prepares the per-vertex active occurrence lists and
  per-bucket clause lists in polynomial time with at most `12 * (φ.length / t) + 16` color classes.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Section 1: Linked Subgraph Extraction and Constant Routing Tables -/

section LinkedRouterSection

/-- A fixed finite routing table for a `t`-linked terminal pair `(termL, termR)` in a `k`-vertex
simple graph `H`: every permutation `π` of `List.range t` is looked up in `tbl` to produce `t`
pairwise vertex-disjoint simple paths in `H` joining `termL[i]` to `termR[π[i]]`. -/
structure LinkedRouter (k t : ℕ) (H : SimpleGraph (Fin k)) where
  /-- Left terminal vertices in `Fin k` (represented as `ℕ < k`). -/
  termL : List ℕ
  /-- Right terminal vertices in `Fin k` (represented as `ℕ < k`). -/
  termR : List ℕ
  /-- Exactly `t` left terminals. -/
  lenL : termL.length = t
  /-- Exactly `t` right terminals. -/
  lenR : termR.length = t
  /-- Left terminals lie below `k`. -/
  ltL : ∀ x ∈ termL, x < k
  /-- Right terminals lie below `k`. -/
  ltR : ∀ x ∈ termR, x < k
  /-- All `2 * t` terminals are pairwise distinct. -/
  nodup_terms : (termL ++ termR).Nodup
  /-- Finite lookup table mapping each permutation `π` of `List.range t` to `t` disjoint paths. -/
  tbl : List (List ℕ × List (List ℕ))
  /-- Soundness and completeness of `tbl.find?` on permutations of `List.range t`. -/
  tbl_sound : ∀ π : List ℕ, ∀ hπ : π.Perm (List.range t),
    ∃ paths, tbl.find? (fun tp => decide (tp.1 = π)) = some (π, paths) ∧
      ∃ hplen : paths.length = t,
        (∀ i (hi : i < t),
          let P := paths[i]'(by omega)
          P.Nodup ∧ (∀ v ∈ P, v < k) ∧
          P.head? = some (termL[i]'(by rw [lenL]; exact hi)) ∧
          (∀ r, π[i]'(by rw [hπ.length_eq, List.length_range]; exact hi) = r →
            ∃ hr_lt : r < t, P.getLast? = some (termR[r]'(by rw [lenR]; exact hr_lt))) ∧
          ∀ j (hj : j + 1 < P.length),
            ∃ (h1 : P[j]'(by omega) < k) (h2 : P[j + 1]'hj < k),
              H.Adj ⟨P[j]'(by omega), h1⟩ ⟨P[j + 1]'hj, h2⟩) ∧
        ∀ i j (hi : i < t) (hj : j < t), i ≠ j →
          (paths[i]'(by omega)).Disjoint (paths[j]'(by omega))

private theorem walk_adj_getElem_succ {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : ∀ {j : ℕ} (hj : j + 1 < p.support.length),
      G.Adj (p.support[j]'(by omega)) (p.support[j + 1]'hj) := by
  induction p with
  | nil => intro j hj; simp at hj
  | cons hadj p ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have h0 : p.support[0]'(by
          have := SimpleGraph.Walk.support_ne_nil p
          exact List.length_pos_of_ne_nil this) = p.support.head (by simp) := by
        rw [List.head_eq_getElem]
      rw [h0, SimpleGraph.Walk.head_support]
      exact hadj
    | succ j =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih (by simpa using hj)

/-- Every finite graph `H : SimpleGraph (Fin k)` with `#H.edgeFinset > 33 * t * k` (`1 ≤ t`)
admits a `LinkedRouter k t H`, via Mader's theorem and Thomas–Wollan's linear linkedness bound. -/
theorem exists_linkedRouter {k t : ℕ} (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hedge : 33 * t * k < #H.edgeFinset) : Nonempty (LinkedRouter k t H) := by
  classical
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  obtain ⟨S, hS_card, hS_conn, _, hS_edge⟩ :=
    SimpleGraph.exists_induce_isVertexConnected_of_card_edgeFinset_gt_mul H
      (κ := 2 * t) (c := 33 * t) (by omega) (by omega) (by simpa [hcard] using hedge)
  have hS_linked :=
    SimpleGraph.isLinked_of_isVertexConnected_of_card_edgeFinset_gt (H.induce (S : Set (Fin k)))
      ht hS_conn (by simpa using hS_card) (by simpa using hS_edge)
  have h2t_le : 2 * t ≤ S.toList.length := by rw [Finset.length_toList]; omega
  let L : List (Fin k) := S.toList.take (2 * t)
  have hL_len : L.length = 2 * t := by
    rw [List.length_take, Finset.length_toList]; omega
  have hL_nodup : L.Nodup := S.nodup_toList.take
  have hL_mem : ∀ v ∈ L, v ∈ S := fun v hv =>
    Finset.mem_toList.mp (List.mem_of_mem_take hv)
  let termL : List ℕ := (L.take t).map Fin.val
  let termR : List ℕ := (L.drop t).map Fin.val
  have hlenL : termL.length = t := by simp [termL, hL_len]; omega
  have hlenR : termR.length = t := by simp [termR, hL_len]; omega
  have hnodup : (termL ++ termR).Nodup := by
    have hcat : termL ++ termR = L.map Fin.val := by
      simp [termL, termR]
    rw [hcat]
    exact hL_nodup.map Fin.val_injective
  have hpaths_of_perm : ∀ π : List ℕ, ∀ hπ : π.Perm (List.range t),
      ∃ paths : List (List ℕ), ∃ hplen : paths.length = t,
        (∀ i (hi : i < t),
          let P := paths[i]'(by omega)
          P.Nodup ∧ (∀ v ∈ P, v < k) ∧
          P.head? = some (termL[i]'(by rw [hlenL]; exact hi)) ∧
          (∀ r, π[i]'(by rw [hπ.length_eq, List.length_range]; exact hi) = r →
            ∃ hr_lt : r < t, P.getLast? = some (termR[r]'(by rw [hlenR]; exact hr_lt))) ∧
          ∀ j (hj : j + 1 < P.length),
            ∃ (h1 : P[j]'(by omega) < k) (h2 : P[j + 1]'hj < k),
              H.Adj ⟨P[j]'(by omega), h1⟩ ⟨P[j + 1]'hj, h2⟩) ∧
        ∀ i j (hi : i < t) (hj : j < t), i ≠ j →
          (paths[i]'(by omega)).Disjoint (paths[j]'(by omega)) := by
    intro π hπ
    have hπ_len : π.length = t := by simpa using hπ.length_eq
    have hπ_lt : ∀ i (hi : i < t), π[i]'(by omega) < t := fun i hi =>
      List.mem_range.mp (hπ.subset (List.getElem_mem (by omega)))
    have hπ_nodup : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
    let fFun : Fin t ⊕ Fin t → (S : Set (Fin k)) := fun s =>
      match s with
      | .inl i => ⟨L[i.1]'(by omega), hL_mem _ (List.getElem_mem _)⟩
      | .inr i => ⟨L[t + π[i.1]'(by omega)]'(by have := hπ_lt i.1 i.2; omega),
          hL_mem _ (List.getElem_mem _)⟩
    have hf_inj : Function.Injective fFun := by
      intro x y hxy
      have hval : (fFun x).1 = (fFun y).1 := congrArg Subtype.val hxy
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          dsimp only [fFun] at hval
          exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hval))
        | inr j =>
          dsimp only [fFun] at hval
          have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp hval
          omega
      | inr i =>
        cases y with
        | inl j =>
          dsimp only [fFun] at hval
          have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp hval
          omega
        | inr j =>
          dsimp only [fFun] at hval
          have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp hval
          have hπeq : π[i.1]'(by omega) = π[j.1]'(by omega) := by omega
          exact congrArg Sum.inr (Fin.ext ((List.Nodup.getElem_inj_iff hπ_nodup).mp hπeq))
    let fEmb : Fin t ⊕ Fin t ↪ (S : Set (Fin k)) := ⟨fFun, hf_inj⟩
    obtain ⟨P, hP_path, hP_disj⟩ := hS_linked.2 fEmb
    let paths : List (List ℕ) :=
      List.ofFn fun i : Fin t => (P i).support.map fun v => v.1.1
    refine ⟨paths, by simp [paths], fun i hi => ?_, fun i j hi hj hij => ?_⟩
    · have hget : paths[i]'(by simp [paths, hi]) =
          (P ⟨i, hi⟩).support.map fun v => v.1.1 := by
        simp only [paths, List.getElem_ofFn]
      have hsub_inj : Function.Injective (fun v : (S : Set (Fin k)) => v.1.1) :=
        fun a b hab => Subtype.ext (Fin.ext hab)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hget]; exact (hP_path ⟨i, hi⟩).support_nodup.map hsub_inj
      · intro v hv
        rw [hget] at hv
        rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
        exact w.1.2
      · rw [hget, List.head?_map]
        have hne : (P ⟨i, hi⟩).support ≠ [] := SimpleGraph.Walk.support_ne_nil _
        rw [List.head?_eq_some_head hne, SimpleGraph.Walk.head_support]
        dsimp only [fEmb, fFun, termL, Function.Embedding.coeFn_mk]
        simp [List.getElem_map, List.getElem_take]
      · intro r hr
        have hr_lt : r < t := hr ▸ hπ_lt i hi
        refine ⟨hr_lt, ?_⟩
        rw [hget, List.getLast?_map]
        have hne : (P ⟨i, hi⟩).support ≠ [] := SimpleGraph.Walk.support_ne_nil _
        rw [List.getLast?_eq_some_getLast hne, SimpleGraph.Walk.getLast_support]
        dsimp only [fEmb, fFun, termR, Function.Embedding.coeFn_mk]
        simp [List.getElem_map, List.getElem_drop, hr]
      · intro j hj
        have hj' : j + 1 < (P ⟨i, hi⟩).support.length := by
          simpa [hget] using hj
        have hj0 : j < (P ⟨i, hi⟩).support.length := by omega
        set u := (P ⟨i, hi⟩).support[j]'hj0
        set v := (P ⟨i, hi⟩).support[j + 1]'hj'
        have hadj : (H.induce (S : Set (Fin k))).Adj u v :=
          walk_adj_getElem_succ (P ⟨i, hi⟩) hj'
        have h1 : (paths[i]'(by simp [paths, hi]))[j]'(by omega) = u.1.1 := by
          simp [hget, u]
        have h2 : (paths[i]'(by simp [paths, hi]))[j + 1]'hj = v.1.1 := by
          simp [hget, v]
        refine ⟨by rw [h1]; exact u.1.2, by rw [h2]; exact v.1.2, ?_⟩
        have hu' : (⟨(paths[i]'(by simp [paths, hi]))[j]'(by omega),
            by rw [h1]; exact u.1.2⟩ : Fin k) = u.1 := Fin.ext h1
        have hv' : (⟨(paths[i]'(by simp [paths, hi]))[j + 1]'hj,
            by rw [h2]; exact v.1.2⟩ : Fin k) = v.1 := Fin.ext h2
        rw [hu', hv']
        exact hadj
    · have hi' : paths[i]'(by simp [paths, hi]) =
          (P ⟨i, hi⟩).support.map fun v => v.1.1 := by
        simp only [paths, List.getElem_ofFn]
      have hj' : paths[j]'(by simp [paths, hj]) =
          (P ⟨j, hj⟩).support.map fun v => v.1.1 := by
        simp only [paths, List.getElem_ofFn]
      rw [hi', hj']
      refine List.disjoint_left.mpr fun x hxi hxj => ?_
      rcases List.mem_map.mp hxi with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hxj with ⟨v, hv, hveq⟩
      have huv : u = v := Subtype.ext (Fin.ext hveq.symm)
      subst huv
      have hne_fin : (⟨i, hi⟩ : Fin t) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
      exact List.disjoint_left.mp (hP_disj hne_fin) hu hv
  let choosePaths (π : List ℕ) : List (List ℕ) :=
    if h : π.Perm (List.range t) then (hpaths_of_perm π h).choose else []
  let tbl : List (List ℕ × List (List ℕ)) :=
    (List.range t).permutations.map fun π => (π, choosePaths π)
  refine ⟨⟨termL, termR, hlenL, hlenR, ?_, ?_, hnodup, tbl, ?_⟩⟩
  · intro x hx; rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; exact v.2
  · intro x hx; rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; exact v.2
  · intro π hπ
    refine ⟨choosePaths π, ?_, ?_⟩
    · have hmem : (π, choosePaths π) ∈ tbl :=
        List.mem_map.mpr ⟨π, List.mem_permutations.mpr hπ, rfl⟩
      cases hf : tbl.find? (fun tp => decide (tp.1 = π)) with
      | none =>
        have := List.find?_eq_none.mp hf (π, choosePaths π) hmem
        simp at this
      | some tp =>
        have htp_mem := List.mem_of_find?_eq_some hf
        have htp1 : tp.1 = π := by simpa using List.find?_some hf
        rcases List.mem_map.mp htp_mem with ⟨π', _, rfl⟩
        dsimp only at htp1
        subst htp1
        rfl
    · simp only [choosePaths, hπ, ↓reduceDIte]
      exact (hpaths_of_perm π hπ).choose_spec

end LinkedRouterSection

/-! ### Section 3: Greedy Edge Coloring and Stage-1 Preparation (`prepEmbed`) -/

section Stage1Prep

/-- Tagged literal occurrence `((eId, vIdx), (cIdx, pol))` with all natural indices unary. -/
abbrev OccRec : Type := (ℕ × ℕ) × (ℕ × Bool)

/-- Unary-indexed encoding of `OccRec`. -/
abbrev encOccRec : OccRec ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encBool)

/-- Stage-1 prepared data passed into the universal-degree Stage-2 builder `buildFromUnary`:
`((k, edgesH), ((termL, termR), (activeByVertex, clausesByBucket)))`. -/
abbrev PrepData : Type :=
  (ℕ × List (ℕ × ℕ)) × ((List ℕ × List ℕ) × (List (List OccRec) × List (List ℕ)))

/-- Unary-indexed encoding of `PrepData`. -/
abbrev encPrepData : PrepData ↪ List Bool :=
  encPair (encPair encUnary (encList (encPair encUnary encUnary)))
    (encPair (encPair (encList encUnary) (encList encUnary))
      (encPair (encList (encList encOccRec)) (encList (encList encUnary))))

/-- Extract tagged literal occurrences `((eId, vIdx), (cIdx, pol))` from `φ : CNF ℕ`. -/
def extractOccs (φ : CNF ℕ) : List OccRec :=
  let vs := φ.distinctVars
  let raw := (φ.zipIdx).flatMap fun cp => cp.1.map fun lit => (vs.idxOf lit.1, (cp.2, lit.2))
  (raw.zipIdx).map fun rp => ((rp.2, rp.1.1), rp.1.2)

/-- Syntax check for `3SAT-3` (width `≤ 3` and every variable occurs `≤ 3` times). -/
def is3SAT3Syntax (φ : CNF ℕ) : Bool :=
  (φ.all fun c => decide (c.length ≤ 3)) &&
    (φ.vars.all fun v => decide (φ.vars.count v ≤ 3))

/-- `is3SAT3Syntax φ = true` iff every clause has length `≤ 3` and every variable occurs `≤ 3`
times in `φ.vars`. -/
theorem is3SAT3Syntax_eq_true_iff (φ : CNF ℕ) :
    is3SAT3Syntax φ = true ↔ (∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) := by
  simp only [is3SAT3Syntax, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hw, ho⟩ => ⟨hw, fun v => ?_⟩, fun ⟨hw, ho⟩ => ⟨hw, fun v _ => ho v⟩⟩
  by_cases hv : v ∈ φ.vars
  · exact ho v hv
  · simp [List.count_eq_zero.mpr hv]

/-- One greedy bipartite edge-coloring step for `t` left and `t` right buckets: assign `e` the
smallest color `c` having no conflict on `vIdx % t` or `cIdx % t` in `acc`. -/
def greedyColorStep (t : ℕ) (acc : List (OccRec × ℕ)) (e : OccRec) : List (OccRec × ℕ) :=
  let c := ((List.range (acc.length + 1)).find? fun col =>
    acc.all fun ec =>
      decide (ec.2 ≠ col) ||
        (decide (ec.1.1.2 % t ≠ e.1.2 % t) && decide (ec.1.2.1 % t ≠ e.2.1 % t))).getD acc.length
  (e, c) :: acc

/-- Greedy bipartite edge-coloring of `occs` into color classes (`List (OccRec × ℕ)`). -/
def greedyColor (t : ℕ) (occs : List OccRec) : List (OccRec × ℕ) :=
  occs.foldl (greedyColorStep t) []

/-- Complete a partial bipartite matching `pairs` on `List.range t` to a permutation of
`List.range t`. -/
def completePerm (t : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  let unL := (List.range t).filter fun i => !(pairs.any fun p => decide (p.1 = i))
  let unR := (List.range t).filter fun j => !(pairs.any fun p => decide (p.2 = j))
  let full := pairs ++ unL.zip unR
  (List.range t).map fun i => ((full.find? fun p => decide (p.1 = i)).map Prod.snd).getD 0

/-- Look up the routed path in `tbl` for every colored occurrence `(e, c)`. -/
def routeOccs (t : ℕ) (tbl : List (List ℕ × List (List ℕ)))
    (colored : List (OccRec × ℕ)) : List (OccRec × List ℕ) :=
  colored.map fun ec =>
    let pairs := (colored.filter fun ec' => decide (ec'.2 = ec.2)).map fun ec' =>
      (ec'.1.1.2 % t, ec'.1.2.1 % t)
    let π := completePerm t pairs
    let paths := ((tbl.find? fun tp => decide (tp.1 = π)).map Prod.snd).getD []
    (ec.1, paths.getD (ec.1.1.2 % t) [])

/-- Stage-1 preparation `φ ↦ (prepData, D)` with `D ≤ 12 * (φ.length / t) + 16`. -/
def prepEmbed (k t : ℕ) (edgesH : List (ℕ × ℕ)) (termL termR : List ℕ)
    (tbl : List (List ℕ × List (List ℕ))) (φ : CNF ℕ) : PrepData × ℕ :=
  if is3SAT3Syntax φ then
    let occs := extractOccs φ
    let colored := greedyColor t occs
    let routed := routeOccs t tbl colored
    let activeByVertex := (List.range k).map fun w =>
      (routed.filter fun rp => decide (w ∈ rp.2)).map Prod.fst
    let clausesByBucket := (List.range t).map fun j =>
      (List.range φ.length).filter fun cIdx => decide (cIdx % t = j)
    (((k, edgesH), ((termL, termR), (activeByVertex, clausesByBucket))),
      12 * (φ.length / t) + 16)
  else
    (((k, edgesH), ((termL, termR), (List.replicate k [], [0] :: List.replicate (t - 1) []))), 0)

/-- `completePerm t pairs` has length `t`. -/
theorem completePerm_length (t : ℕ) (pairs : List (ℕ × ℕ)) : (completePerm t pairs).length = t := by
  simp [completePerm]

/-- Unfolding equation for `routeOccs`. -/
theorem routeOccs_eq_map (t : ℕ) (tbl : List (List ℕ × List (List ℕ)))
    (colored : List (OccRec × ℕ)) :
    routeOccs t tbl colored = colored.map fun ec =>
      let pairs := (colored.filter fun ec' => decide (ec'.2 = ec.2)).map fun ec' =>
        (ec'.1.1.2 % t, ec'.1.2.1 % t)
      let π := completePerm t pairs
      let paths := ((tbl.find? fun tp => decide (tp.1 = π)).map Prod.snd).getD []
      (ec.1, paths.getD (ec.1.1.2 % t) []) := by
  rfl

/-- Unfolding equation for `prepEmbed` on valid `3SAT-3` inputs. -/
theorem prepEmbed_of_true {k t : ℕ} {edgesH : List (ℕ × ℕ)} {termL termR : List ℕ}
    {tbl : List (List ℕ × List (List ℕ))} {φ : CNF ℕ} (h : is3SAT3Syntax φ = true) :
    prepEmbed k t edgesH termL termR tbl φ =
      let routed := routeOccs t tbl (greedyColor t (extractOccs φ))
      let activeByVertex := (List.range k).map fun w =>
        (routed.filter fun rp => decide (w ∈ rp.2)).map Prod.fst
      let clausesByBucket := (List.range t).map fun j =>
        (List.range φ.length).filter fun cIdx => decide (cIdx % t = j)
      (((k, edgesH), ((termL, termR), (activeByVertex, clausesByBucket))),
        12 * (φ.length / t) + 16) := by
  simp [prepEmbed, h]

/-- Unfolding equation for `prepEmbed` on invalid `3SAT-3` inputs. -/
theorem prepEmbed_of_false {k t : ℕ} {edgesH : List (ℕ × ℕ)} {termL termR : List ℕ}
    {tbl : List (List ℕ × List (List ℕ))} {φ : CNF ℕ} (h : is3SAT3Syntax φ = false) :
    prepEmbed k t edgesH termL termR tbl φ =
      (((k, edgesH), ((termL, termR), (List.replicate k [], [0] :: List.replicate (t - 1) []))),
        0) := by
  simp [prepEmbed, h]

/-! #### Structural Invariants of Stage 1 -/

/-- Structural specification of `extractOccs φ`. -/
theorem extractOccs_spec (φ : CNF ℕ) :
    let occs := extractOccs φ
    occs.length = φ.vars.length ∧
    (∀ e ∈ occs, e.1.1 < occs.length ∧ e.1.2 < φ.distinctVars.length ∧ e.2.1 < φ.length) ∧
    (occs.map fun e => e.1.1).Nodup ∧
    (∀ cIdx (hc : cIdx < φ.length) (lit : Literal ℕ),
      lit ∈ φ[cIdx]'hc ↔ ∃ e ∈ occs, e.1.2 = φ.distinctVars.idxOf lit.1 ∧
        e.2.1 = cIdx ∧ e.2.2 = lit.2) ∧
    (∀ e ∈ occs, ∃ (hc : e.2.1 < φ.length) (v : ℕ),
      v ∈ φ.distinctVars ∧ φ.distinctVars.idxOf v = e.1.2 ∧ (v, e.2.2) ∈ φ[e.2.1]'hc) := by
  let vs := φ.distinctVars
  let raw := (φ.zipIdx).flatMap fun cp => cp.1.map fun lit => (vs.idxOf lit.1, (cp.2, lit.2))
  have hraw_len : raw.length = φ.vars.length := by
    have hgen : ∀ (ψ : CNF ℕ) (off : ℕ),
        ((ψ.zipIdx off).flatMap fun cp => cp.1.map fun lit =>
          (vs.idxOf lit.1, (cp.2, lit.2))).length = ψ.vars.length := by
      intro ψ
      induction ψ with
      | nil => intro _; simp [CNF.vars]
      | cons c rest ih =>
        intro off
        rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map, ih (off + 1)]
        simp [CNF.vars]
    exact hgen φ 0
  have hraw_mem (p : ℕ × (ℕ × Bool)) :
      p ∈ raw ↔ ∃ (hc : p.2.1 < φ.length) (lit : Literal ℕ),
        lit ∈ φ[p.2.1]'hc ∧ p.1 = vs.idxOf lit.1 ∧ p.2.2 = lit.2 := by
    simp only [raw, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨c, cIdx⟩, hget, lit, hlit, hp⟩
      obtain ⟨hc, hceq⟩ := List.getElem?_eq_some_iff.mp hget
      cases hp
      exact ⟨hc, lit, hceq.symm ▸ hlit, rfl, rfl⟩
    · rintro ⟨hc, lit, hlit, h1, h2⟩
      refine ⟨(φ[p.2.1]'hc, p.2.1), List.getElem?_eq_getElem hc, lit, hlit, ?_⟩
      rcases p with ⟨vIdx, cIdx, pol⟩
      dsimp only at h1 h2
      subst h1; subst h2; rfl
  have hoccs_eq : extractOccs φ = (raw.zipIdx).map fun rp => ((rp.2, rp.1.1), rp.1.2) := rfl
  have hlen : (extractOccs φ).length = φ.vars.length := by
    rw [hoccs_eq, List.length_map, List.length_zipIdx, hraw_len]
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hoccs_eq] at he
    rcases List.mem_map.mp he with ⟨⟨p, idx⟩, hmem, rfl⟩
    have hget := (List.mem_zipIdx_iff_getElem?).mp hmem
    obtain ⟨hidx, hp⟩ := List.getElem?_eq_some_iff.mp hget
    dsimp only at hidx hp
    have hp_mem : p ∈ raw := hp ▸ List.getElem_mem hidx
    obtain ⟨hc, lit, hlit, h1, _⟩ := (hraw_mem p).mp hp_mem
    have hlit_var : lit.1 ∈ φ.distinctVars := by
      rw [← List.mem_toFinset, CNF.distinctVars_toFinset, List.mem_toFinset]
      exact List.mem_map.mpr ⟨lit, List.mem_flatten.mpr ⟨φ[p.2.1]'hc, List.getElem_mem hc, hlit⟩,
        rfl⟩
    refine ⟨by rw [hlen, ← hraw_len]; exact hidx, ?_, hc⟩
    dsimp only; rw [h1]; exact List.idxOf_lt_length_of_mem hlit_var
  · rw [hoccs_eq, List.map_map]
    have heq : ((fun e : OccRec => e.1.1) ∘
        fun rp : (ℕ × (ℕ × Bool)) × ℕ => ((rp.2, rp.1.1), rp.1.2)) = Prod.snd := funext fun _ => rfl
    rw [heq, List.nodup_iff_injective_getElem]
    intro i j hij
    exact Fin.ext (by simpa using hij)
  · intro cIdx hc lit
    constructor
    · intro hlit
      have hp_mem : (vs.idxOf lit.1, (cIdx, lit.2)) ∈ raw :=
        (hraw_mem _).mpr ⟨hc, lit, hlit, rfl, rfl⟩
      obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hp_mem
      refine ⟨((idx, vs.idxOf lit.1), (cIdx, lit.2)), ?_, rfl, rfl, rfl⟩
      rw [hoccs_eq]
      exact List.mem_map.mpr ⟨((vs.idxOf lit.1, (cIdx, lit.2)), idx),
        (List.mem_zipIdx_iff_getElem?).mpr (by simpa [hp] using List.getElem?_eq_getElem hidx), rfl⟩
    · rintro ⟨e, he, hv, hcEq, hpol⟩
      rw [hoccs_eq] at he
      rcases List.mem_map.mp he with ⟨⟨p, idx⟩, hmem, rfl⟩
      have hget := (List.mem_zipIdx_iff_getElem?).mp hmem
      obtain ⟨hidx, hp⟩ := List.getElem?_eq_some_iff.mp hget
      dsimp only at hidx hp
      obtain ⟨hc', lit', hlit', h1, h2⟩ := (hraw_mem p).mp (hp ▸ List.getElem_mem hidx)
      dsimp only at hv hcEq hpol
      have hvar_in : lit'.1 ∈ vs := by
        rw [← List.mem_toFinset, CNF.distinctVars_toFinset, List.mem_toFinset]
        exact List.mem_map.mpr ⟨lit', List.mem_flatten.mpr
          ⟨φ[p.2.1]'hc', List.getElem_mem hc', hlit'⟩, rfl⟩
      have heq_idx : vs.idxOf lit'.1 = vs.idxOf lit.1 := h1.symm.trans hv
      have hidx_lt : vs.idxOf lit'.1 < vs.length := List.idxOf_lt_length_of_mem hvar_in
      have hv_lt : vs.idxOf lit.1 < vs.length := heq_idx ▸ hidx_lt
      have hveq : lit'.1 = lit.1 := by
        have h1' : vs[vs.idxOf lit'.1]'hidx_lt = lit'.1 := List.getElem_idxOf hidx_lt
        have h2' : vs[vs.idxOf lit.1]'hv_lt = lit.1 := List.getElem_idxOf hv_lt
        rw [← h1', ← h2']; congr 1
      have hliteq : lit' = lit := Prod.ext hveq (h2.symm.trans hpol)
      subst hcEq; subst hliteq; exact hlit'
  · intro e he
    rw [hoccs_eq] at he
    rcases List.mem_map.mp he with ⟨⟨p, idx⟩, hmem, rfl⟩
    have hget := (List.mem_zipIdx_iff_getElem?).mp hmem
    obtain ⟨hidx, hp⟩ := List.getElem?_eq_some_iff.mp hget
    dsimp only at hidx hp
    obtain ⟨hc, lit, hlit, h1, h2⟩ := (hraw_mem p).mp (hp ▸ List.getElem_mem hidx)
    have hlit_var : lit.1 ∈ vs := by
      rw [← List.mem_toFinset, CNF.distinctVars_toFinset, List.mem_toFinset]
      exact List.mem_map.mpr ⟨lit, List.mem_flatten.mpr ⟨φ[p.2.1]'hc, List.getElem_mem hc, hlit⟩,
        rfl⟩
    refine ⟨hc, lit.1, hlit_var, h1.symm, ?_⟩
    dsimp only; rw [h2]; exact hlit

/-- Proper bipartite edge-coloring invariants of `greedyColor t occs`. -/
theorem greedyColor_invariants (t : ℕ) (occs : List OccRec) :
    let col := greedyColor t occs
    col.map Prod.fst = occs.reverse ∧
    (∀ ec ∈ col, ec.2 < occs.length) ∧
    (∀ p₁ ∈ col, ∀ p₂ ∈ col, p₁ ≠ p₂ → p₁.2 = p₂.2 →
      p₁.1.1.2 % t ≠ p₂.1.1.2 % t ∧ p₁.1.2.1 % t ≠ p₂.1.2.1 % t) := by
  have hgen : ∀ (l : List OccRec) (acc : List (OccRec × ℕ)),
      (∀ ec ∈ acc, ec.2 < acc.length) →
      (∀ p₁ ∈ acc, ∀ p₂ ∈ acc, p₁ ≠ p₂ → p₁.2 = p₂.2 →
        p₁.1.1.2 % t ≠ p₂.1.1.2 % t ∧ p₁.1.2.1 % t ≠ p₂.1.2.1 % t) →
      let res := l.foldl (greedyColorStep t) acc
      res.map Prod.fst = l.reverse ++ acc.map Prod.fst ∧
      (∀ ec ∈ res, ec.2 < acc.length + l.length) ∧
      (∀ p₁ ∈ res, ∀ p₂ ∈ res, p₁ ≠ p₂ → p₁.2 = p₂.2 →
        p₁.1.1.2 % t ≠ p₂.1.1.2 % t ∧ p₁.1.2.1 % t ≠ p₂.1.2.1 % t) := by
    intro l
    induction l with
    | nil =>
      intro acc hlt hmatch
      exact ⟨by simp, fun ec hec => by simpa using hlt ec hec, hmatch⟩
    | cons e rest ih =>
      intro acc hlt hmatch
      dsimp only [List.foldl_cons]
      set pred : ℕ → Bool := fun col =>
        acc.all fun ec =>
          decide (ec.2 ≠ col) ||
            (decide (ec.1.1.2 % t ≠ e.1.2 % t) && decide (ec.1.2.1 % t ≠ e.2.1 % t))
      have hfree : pred acc.length = true := by
        simp only [pred, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        intro ec hec
        exact Or.inl (Nat.ne_of_lt (hlt ec hec))
      set found := (List.range (acc.length + 1)).find? pred
      have hsome : ∃ c, found = some c ∧ c < acc.length + 1 ∧ pred c = true := by
        cases hf : found with
        | none =>
          have := List.find?_eq_none.mp hf acc.length (List.mem_range.mpr (Nat.lt_succ_self _))
          simp [hfree] at this
        | some c =>
          exact ⟨c, rfl, List.mem_range.mp (List.mem_of_find?_eq_some hf), List.find?_some hf⟩
      obtain ⟨c, hfound, hclt, hcpred⟩ := hsome
      have hstep_eq : greedyColorStep t acc e = (e, c) :: acc := by
        dsimp only [greedyColorStep]
        change (e, found.getD acc.length) :: acc = (e, c) :: acc
        rw [hfound]; rfl
      rw [hstep_eq]
      have hlt' : ∀ ec ∈ (e, c) :: acc, ec.2 < ((e, c) :: acc).length := by
        intro ec hec
        rcases List.mem_cons.mp hec with rfl | hmem
        · simpa using hclt
        · exact (hlt ec hmem).trans (Nat.lt_succ_self _)
      have hmatch' : ∀ p₁ ∈ (e, c) :: acc, ∀ p₂ ∈ (e, c) :: acc, p₁ ≠ p₂ → p₁.2 = p₂.2 →
          p₁.1.1.2 % t ≠ p₂.1.1.2 % t ∧ p₁.1.2.1 % t ≠ p₂.1.2.1 % t := by
        intro p₁ hp₁ p₂ hp₂ hne heq
        rcases List.mem_cons.mp hp₁ with rfl | h1 <;> rcases List.mem_cons.mp hp₂ with rfl | h2
        · exact absurd rfl hne
        · simp only [pred, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hcpred
          rcases hcpred p₂ h2 with hne' | ⟨hL, hR⟩
          · exact absurd heq.symm hne'
          · exact ⟨hL.symm, hR.symm⟩
        · simp only [pred, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hcpred
          rcases hcpred p₁ h1 with hne' | ⟨hL, hR⟩
          · exact absurd heq hne'
          · exact ⟨hL, hR⟩
        · exact hmatch p₁ h1 p₂ h2 hne heq
      obtain ⟨hmap, hlt_res, hmatch_res⟩ := ih ((e, c) :: acc) hlt' hmatch'
      refine ⟨?_, ?_, hmatch_res⟩
      · rw [hmap]; simp [List.reverse_cons]
      · intro ec hec; have := hlt_res ec hec; simp only [List.length_cons] at this ⊢; omega
  obtain ⟨h1, h2, h3⟩ := hgen occs [] (by simp) (by simp)
  exact ⟨by simpa [greedyColor] using h1, by simpa [greedyColor] using h2, h3⟩

private theorem map_fst_zipIdx {α : Type*} (l : List α) : l.zipIdx.map Prod.fst = l := by
  refine List.ext_getElem (by simp) fun i hi _ => by simp

private theorem length_filter_eq_countP {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p a <;> simp [ih]

/-- Greedy bipartite edge-coloring uses fewer than `12 * (φ.length / t) + 16` colors on every
valid `3SAT-3` formula `φ`. -/
theorem greedyColor_bound {t : ℕ} (ht : 1 ≤ t) {φ : CNF ℕ}
    (h3 : is3SAT3Syntax φ = true) :
    ∀ ec ∈ greedyColor t (extractOccs φ), ec.2 < 12 * (φ.length / t) + 16 := by
  obtain ⟨hw, hocc⟩ := (is3SAT3Syntax_eq_true_iff φ).mp h3
  set occs := extractOccs φ
  obtain ⟨hlen, hspec, hnodup_id, _, _⟩ := extractOccs_spec φ
  have hvars_len : φ.vars.length ≤ 3 * φ.length := by
    have hgen : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ 3) → ψ.vars.length ≤ 3 * ψ.length := by
      intro ψ
      induction ψ with
      | nil => intro _; simp [CNF.vars]
      | cons c rest ih =>
        intro h
        have hc := h c List.mem_cons_self
        have hr := ih fun d hd => h d (List.mem_cons_of_mem c hd)
        simp only [CNF.vars, List.flatten_cons, List.map_append, List.length_append,
          List.length_map, List.length_cons] at hr ⊢
        omega
    exact hgen φ hw
  have hdv_len : φ.distinctVars.length ≤ 3 * φ.length := by
    have : φ.distinctVars.length = φ.vars.toFinset.card := by
      rw [← CNF.distinctVars_toFinset, List.toFinset_card_of_nodup]
      exact CNF.nodup_distinctVars φ
    exact this.le.trans ((List.toFinset_card_le _).trans hvars_len)
  have hoccs_nodup : occs.Nodup := List.Nodup.of_map (fun e : OccRec => e.1.1) hnodup_id
  have hleft_cnt (l : ℕ) :
      (occs.filter fun e => decide (e.1.2 % t = l)).length ≤ 9 * (φ.length / t) + 12 := by
    set L := occs.filter fun e => decide (e.1.2 % t = l)
    set Vb := (Finset.range φ.distinctVars.length).filter fun vIdx => vIdx % t = l
    have hVb_card : Vb.card ≤ φ.distinctVars.length / t + 1 := by
      have hsub : Vb ⊆
          (Finset.range (φ.distinctVars.length / t + 1)).image (fun q => q * t + l) := by
        intro vIdx hv
        rcases Finset.mem_filter.mp hv with ⟨hr, hmod⟩
        have hlt := Finset.mem_range.mp hr
        refine Finset.mem_image.mpr ⟨vIdx / t, Finset.mem_range.mpr ?_, ?_⟩
        · have hdiv : vIdx / t ≤ φ.distinctVars.length / t := Nat.div_le_div_right hlt.le
          omega
        · rw [mul_comm, ← hmod]; exact Nat.div_add_mod vIdx t
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hcard_L : L.length = L.toFinset.card :=
      (List.toFinset_card_of_nodup (hoccs_nodup.filter _)).symm
    have hfiber : ∀ vIdx ∈ Vb,
        (L.toFinset.filter fun e => e.1.2 = vIdx).card ≤ 3 := by
      intro vIdx hv
      have hv_lt : vIdx < φ.distinctVars.length := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      set v := φ.distinctVars[vIdx]'hv_lt
      have hv_cnt : φ.vars.count v ≤ 3 := hocc v
      have hmap_vars : occs.map (fun e => φ.distinctVars.getD e.1.2 0) = φ.vars := by
        have hgen : ∀ (ψ : CNF ℕ) (off : ℕ),
            (∀ c ∈ ψ, ∀ lit ∈ c, lit.1 ∈ φ.distinctVars) →
            ((ψ.zipIdx off).flatMap fun cp => cp.1.map fun lit =>
              (φ.distinctVars.idxOf lit.1, (cp.2, lit.2))).map
              (fun p => φ.distinctVars.getD p.1 0) = ψ.vars := by
          intro ψ
          induction ψ with
          | nil => intro _ _; simp [CNF.vars]
          | cons c rest ih =>
            intro off hall
            rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, ih (off + 1)
              (fun d hd => hall d (List.mem_cons_of_mem c hd))]
            simp only [CNF.vars, List.flatten_cons, List.map_append, List.map_map]
            congr 1
            refine List.map_congr_left fun lit hlit => ?_
            have hmem := hall c List.mem_cons_self lit hlit
            have hidx_lt := List.idxOf_lt_length_of_mem hmem
            simp only [Function.comp_apply, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hidx_lt, Option.getD_some, List.getElem_idxOf]
        have hall : ∀ c ∈ φ, ∀ lit ∈ c, lit.1 ∈ φ.distinctVars := fun c hc lit hlit => by
          rw [← List.mem_toFinset, CNF.distinctVars_toFinset, List.mem_toFinset]
          exact List.mem_map.mpr ⟨lit, List.mem_flatten.mpr ⟨c, hc, hlit⟩, rfl⟩
        have h1 := hgen φ 0 hall
        dsimp only [occs, extractOccs]
        rw [List.map_map]
        have h2 : ((fun e : OccRec => φ.distinctVars.getD e.1.2 0) ∘
            fun rp : (ℕ × (ℕ × Bool)) × ℕ => ((rp.2, rp.1.1), rp.1.2)) =
            (fun p : ℕ × (ℕ × Bool) => φ.distinctVars.getD p.1 0) ∘ Prod.fst := rfl
        rw [h2, ← List.map_map, map_fst_zipIdx]
        exact h1
      have hle_cnt : (L.toFinset.filter fun e => e.1.2 = vIdx).card ≤
          (occs.filter fun e => decide (φ.distinctVars.getD e.1.2 0 = v)).length := by
        rw [← List.toFinset_card_of_nodup (hoccs_nodup.filter _)]
        refine Finset.card_le_card fun e he => ?_
        rcases Finset.mem_filter.mp he with ⟨heL, hev⟩
        have heO : e ∈ occs := (List.mem_filter.mp (List.mem_toFinset.mp heL)).1
        refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨heO, decide_eq_true ?_⟩)
        rw [hev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt, Option.getD_some]
      have hcnt_eq : (occs.filter fun e => decide (φ.distinctVars.getD e.1.2 0 = v)).length =
          φ.vars.count v := by
        rw [← hmap_vars, List.count_eq_countP, List.countP_map, length_filter_eq_countP]
        congr 1
      omega
    have hcard_bound : L.toFinset.card ≤
        ∑ vIdx ∈ Vb, (L.toFinset.filter fun e => e.1.2 = vIdx).card := by
      rw [← Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun e ha hb =>
        hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
      refine Finset.card_le_card fun e he => ?_
      have heF := List.mem_filter.mp (List.mem_toFinset.mp he)
      refine Finset.mem_biUnion.mpr ⟨e.1.2, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hspec e heF.1).2.1, decide_eq_true_eq.mp heF.2⟩,
        Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    have hsum_le : ∑ vIdx ∈ Vb, (L.toFinset.filter fun e => e.1.2 = vIdx).card ≤ 3 * Vb.card := by
      calc _ ≤ ∑ _ ∈ Vb, 3 := Finset.sum_le_sum hfiber
        _ = 3 * Vb.card := by simp [mul_comm]
    have hdiv_le : φ.distinctVars.length / t ≤ 3 * (φ.length / t) + 3 := by
      have h1 : φ.distinctVars.length ≤ 3 * (t * (φ.length / t) + (t - 1)) := by
        have := Nat.div_add_mod φ.length t
        have := Nat.mod_lt φ.length (by omega : 0 < t)
        omega
      have ht1 : t - 1 ≤ t := Nat.sub_le t 1
      have h2 : 3 * (t * (φ.length / t) + (t - 1)) ≤ t * (3 * (φ.length / t) + 3) := by nlinarith
      exact (Nat.div_le_div_right (h1.trans h2)).trans
        (by rw [Nat.mul_div_cancel_left _ (by omega)])
    omega
  have hright_cnt (r : ℕ) :
      (occs.filter fun e => decide (e.2.1 % t = r)).length ≤ 3 * (φ.length / t) + 3 := by
    set R := occs.filter fun e => decide (e.2.1 % t = r)
    set Cb := (Finset.range φ.length).filter fun cIdx => cIdx % t = r
    have hCb_card : Cb.card ≤ φ.length / t + 1 := by
      have hsub : Cb ⊆ (Finset.range (φ.length / t + 1)).image (fun q => q * t + r) := by
        intro cIdx hc
        rcases Finset.mem_filter.mp hc with ⟨hr, hmod⟩
        have hlt := Finset.mem_range.mp hr
        refine Finset.mem_image.mpr ⟨cIdx / t, Finset.mem_range.mpr ?_, ?_⟩
        · have hdiv : cIdx / t ≤ φ.length / t := Nat.div_le_div_right hlt.le
          omega
        · rw [mul_comm, ← hmod]; exact Nat.div_add_mod cIdx t
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hcard_R : R.length = R.toFinset.card :=
      (List.toFinset_card_of_nodup (hoccs_nodup.filter _)).symm
    have hfiber : ∀ cIdx ∈ Cb, (R.toFinset.filter fun e => e.2.1 = cIdx).card ≤ 3 := by
      intro cIdx hc
      have hc_lt : cIdx < φ.length := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
      have hcnt_eq : (occs.filter fun e => decide (e.2.1 = cIdx)).length =
        (φ[cIdx]'hc_lt).length := by
        have hgen : ∀ (ψ : CNF ℕ) (off : ℕ),
            ((ψ.zipIdx off).flatMap fun cp => cp.1.map fun lit =>
              (φ.distinctVars.idxOf lit.1, (cp.2, lit.2))).countP (fun p => decide (p.2.1 = cIdx)) =
              if h : off ≤ cIdx ∧ cIdx < off + ψ.length then
                (ψ[cIdx - off]'(by omega)).length
              else 0 := by
          intro ψ
          induction ψ with
          | nil => intro off; simp
          | cons c rest ih =>
            intro off
            rw [List.zipIdx_cons, List.flatMap_cons, List.countP_append, List.countP_map,
              ih (off + 1)]
            by_cases heq : off = cIdx
            · subst heq
              have hleft : c.countP ((fun p : ℕ × (ℕ × Bool) => decide (p.2.1 = off)) ∘
                  fun lit : Literal ℕ => (φ.distinctVars.idxOf lit.1, (off, lit.2))) =
                    c.length := by
                rw [List.countP_eq_length]; intro _ _; simp
              have hright : ¬ (off + 1 ≤ off ∧ off < off + 1 + rest.length) := by omega
              have hhere : off ≤ off ∧ off < off + (c :: rest).length := by simp
              rw [hleft, dite_eq_right hright, add_zero, dite_eq_left hhere]
              simp
            · have hleft : c.countP ((fun p : ℕ × (ℕ × Bool) => decide (p.2.1 = cIdx)) ∘
                  fun lit : Literal ℕ => (φ.distinctVars.idxOf lit.1, (off, lit.2))) = 0 := by
                rw [List.countP_eq_zero]; intro _ _; simp [heq]
              rw [hleft, zero_add]
              split_ifs with h1 h2 h2
              · have hsub : cIdx - off = (cIdx - (off + 1)) + 1 := by omega
                simp [hsub]
              · simp only [List.length_cons] at h2; omega
              · simp only [List.length_cons] at h2; omega
              · rfl
        have h1 := hgen φ 0
        have hcond : 0 ≤ cIdx ∧ cIdx < 0 + φ.length := ⟨Nat.zero_le _, by omega⟩
        rw [dite_eq_left hcond] at h1
        rw [length_filter_eq_countP]
        dsimp only [occs, extractOccs]
        rw [List.countP_map]
        have h2 : ((fun e : OccRec => decide (e.2.1 = cIdx)) ∘
            fun rp : (ℕ × (ℕ × Bool)) × ℕ => ((rp.2, rp.1.1), rp.1.2)) =
            (fun p : ℕ × (ℕ × Bool) => decide (p.2.1 = cIdx)) ∘ Prod.fst := rfl
        rw [h2, ← List.countP_map, map_fst_zipIdx]
        simpa using h1
      have hle : (R.toFinset.filter fun e => e.2.1 = cIdx).card ≤
          (occs.filter fun e => decide (e.2.1 = cIdx)).length := by
        rw [← List.toFinset_card_of_nodup (hoccs_nodup.filter _)]
        refine Finset.card_le_card fun e he => ?_
        rcases Finset.mem_filter.mp he with ⟨heR, hec⟩
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(List.mem_filter.mp (List.mem_toFinset.mp heR)).1, decide_eq_true hec⟩)
      have hcl := hw (φ[cIdx]'hc_lt) (List.getElem_mem hc_lt)
      omega
    have hcard_bound : R.toFinset.card ≤
        ∑ cIdx ∈ Cb, (R.toFinset.filter fun e => e.2.1 = cIdx).card := by
      rw [← Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun e ha hb =>
        hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
      refine Finset.card_le_card fun e he => ?_
      have heF := List.mem_filter.mp (List.mem_toFinset.mp he)
      refine Finset.mem_biUnion.mpr ⟨e.2.1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hspec e heF.1).2.2, decide_eq_true_eq.mp heF.2⟩,
        Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    have hsum_le : ∑ cIdx ∈ Cb, (R.toFinset.filter fun e => e.2.1 = cIdx).card ≤ 3 * Cb.card := by
      calc _ ≤ ∑ _ ∈ Cb, 3 := Finset.sum_le_sum hfiber
        _ = 3 * Cb.card := by simp [mul_comm]
    omega
  set D := 12 * (φ.length / t) + 16
  have hgen : ∀ (l : List OccRec) (acc : List (OccRec × ℕ)),
      (∀ e ∈ l, e ∈ occs) →
      (∀ ec ∈ acc, ec.1 ∈ occs) →
      (acc.map Prod.fst).Nodup →
      (∀ ec ∈ acc, ec.2 < D) →
      (∀ ec ∈ acc, ec.2 < acc.length) →
      (∀ e ∈ l, e ∉ acc.map Prod.fst) →
      l.Nodup →
      ∀ ec ∈ l.foldl (greedyColorStep t) acc, ec.2 < D := by
    intro l
    induction l with
    | nil => intro acc _ _ _ hD _ _ _; exact hD
    | cons e rest ih =>
      intro acc hl hacc hnd_acc hD hlt hdisj hnd_l
      dsimp only [List.foldl_cons]
      set pred : ℕ → Bool := fun col =>
        acc.all fun ec =>
          decide (ec.2 ≠ col) ||
            (decide (ec.1.1.2 % t ≠ e.1.2 % t) && decide (ec.1.2.1 % t ≠ e.2.1 % t))
      have hfree_end : pred acc.length = true := by
        simp only [pred, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        intro ec hec; exact Or.inl (Nat.ne_of_lt (hlt ec hec))
      set found := (List.range (acc.length + 1)).find? pred
      have hsome : ∃ c, found = some c ∧ c < acc.length + 1 ∧ pred c = true ∧
          ∀ c' < c, pred c' = false := by
        cases hf : found with
        | none =>
          have := List.find?_eq_none.mp hf acc.length (List.mem_range.mpr (Nat.lt_succ_self _))
          simp [hfree_end] at this
        | some c =>
          refine ⟨c, rfl, List.mem_range.mp (List.mem_of_find?_eq_some hf), List.find?_some hf, ?_⟩
          intro c' hc'
          have hlt' : c' < acc.length + 1 :=
            hc'.trans (List.mem_range.mp (List.mem_of_find?_eq_some hf))
          have hbef := List.find?_eq_some_iff_getElem.mp hf
          rcases hbef with ⟨_, idx, hidx, hget, hmin⟩
          have hidx_eq : idx = c := by simpa using hget
          subst hidx_eq
          have := hmin c' (by omega)
          simpa using this
      obtain ⟨c, hfound, hclt, hcpred, hcmin⟩ := hsome
      have hc_lt_D : c < D := by
        by_contra hge
        push Not at hge
        have hconf : ∀ c' ∈ Finset.range D, ∃ ec ∈ acc, ec.2 = c' ∧
            (ec.1.1.2 % t = e.1.2 % t ∨ ec.1.2.1 % t = e.2.1 % t) := by
          intro c' hc'
          have hf := hcmin c' (lt_of_lt_of_le (Finset.mem_range.mp hc') hge)
          have hnt : ¬ pred c' = true := by simp [hf]
          simp only [pred, List.all_eq_true, not_forall] at hnt
          obtain ⟨ec, hec, hbad⟩ := hnt
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and,
            not_ne_iff] at hbad
          refine ⟨ec, hec, hbad.1, ?_⟩
          by_cases hL : ec.1.1.2 % t = e.1.2 % t
          · exact Or.inl hL
          · exact Or.inr (hbad.2 hL)
        choose witness hw_mem hw_col hw_bad using hconf
        let Sconf : Finset OccRec := (Finset.range D).attach.image fun x => (witness x.1 x.2).1
        have hSconf_card : Sconf.card = D := by
          rw [Finset.card_image_of_injOn]
          · simp
          · intro x _ y _ hxy
            have hx := hw_mem x.1 x.2
            have hy := hw_mem y.1 y.2
            have heq : witness x.1 x.2 = witness y.1 y.2 := by
              obtain ⟨ix, hix, hxget⟩ := List.getElem_of_mem hx
              obtain ⟨iy, hiy, hyget⟩ := List.getElem_of_mem hy
              have hfst : (acc.map Prod.fst)[ix]'(by simpa using hix) =
                  (acc.map Prod.fst)[iy]'(by simpa using hiy) := by
                simp only [List.getElem_map, hxget, hyget]; exact hxy
              have hixy : ix = iy := (List.Nodup.getElem_inj_iff hnd_acc).mp hfst
              subst hixy; exact hxget.symm.trans hyget
            exact Subtype.ext ((hw_col x.1 x.2).symm.trans
              ((congrArg Prod.snd heq).trans (hw_col y.1 y.2)))
        have hSconf_sub : Sconf ⊆
            (occs.filter fun x => decide (x.1.2 % t = e.1.2 % t)).toFinset ∪
            (occs.filter fun x => decide (x.2.1 % t = e.2.1 % t)).toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨c', hc'⟩, _, rfl⟩
          have hmemO : (witness c' hc').1 ∈ occs := hacc _ (hw_mem c' hc')
          rcases hw_bad c' hc' with hL | hR
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨hmemO, decide_eq_true hL⟩))
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨hmemO, decide_eq_true hR⟩))
        have hnot_in : e ∉ Sconf := by
          intro heS
          rcases Finset.mem_image.mp heS with ⟨⟨c', hc'⟩, _, heq⟩
          exact hdisj e List.mem_cons_self
            (List.mem_map.mpr ⟨witness c' hc', hw_mem c' hc', heq⟩)
        have hle_union : D + 1 ≤
            (occs.filter fun x => decide (x.1.2 % t = e.1.2 % t)).length +
            (occs.filter fun x => decide (x.2.1 % t = e.2.1 % t)).length := by
          have he_in : e ∈ (occs.filter fun x => decide (x.1.2 % t = e.1.2 % t)).toFinset ∪
              (occs.filter fun x => decide (x.2.1 % t = e.2.1 % t)).toFinset :=
            Finset.mem_union_left _ (List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨hl e List.mem_cons_self, decide_eq_true rfl⟩))
          have hsub_ins : insert e Sconf ⊆
              (occs.filter fun x => decide (x.1.2 % t = e.1.2 % t)).toFinset ∪
              (occs.filter fun x => decide (x.2.1 % t = e.2.1 % t)).toFinset :=
            Finset.insert_subset he_in hSconf_sub
          have h1 := (Finset.card_le_card hsub_ins).trans (Finset.card_union_le _ _)
          rw [Finset.card_insert_of_notMem hnot_in, hSconf_card] at h1
          have h2 := List.toFinset_card_le (occs.filter fun x => decide (x.1.2 % t = e.1.2 % t))
          have h3 := List.toFinset_card_le (occs.filter fun x => decide (x.2.1 % t = e.2.1 % t))
          omega
        have hL := hleft_cnt (e.1.2 % t)
        have hR := hright_cnt (e.2.1 % t)
        omega
      have hstep_eq : greedyColorStep t acc e = (e, c) :: acc := by
        dsimp only [greedyColorStep]
        change (e, found.getD acc.length) :: acc = (e, c) :: acc
        rw [hfound]; rfl
      rw [hstep_eq]
      refine ih ((e, c) :: acc)
        (fun x hx => hl x (List.mem_cons_of_mem e hx))
        (fun ec hec => by
          rcases List.mem_cons.mp hec with rfl | h
          exacts [hl e List.mem_cons_self, hacc ec h])
        (by simp [List.nodup_cons, hdisj e List.mem_cons_self, hnd_acc])
        (fun ec hec => by rcases List.mem_cons.mp hec with rfl | h; exacts [hc_lt_D, hD ec h])
        (fun ec hec => by
          rcases List.mem_cons.mp hec with rfl | h
          · simpa using hclt
          · exact (hlt ec h).trans (Nat.lt_succ_self _))
        (fun x hx hmem => by
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact (List.nodup_cons.mp hnd_l).1 hx
          · exact hdisj x (List.mem_cons_of_mem e hx) hmem')
        (List.nodup_cons.mp hnd_l).2
  exact hgen occs [] (fun _ h => h) (by simp) List.nodup_nil (by simp) (by simp)
    (by simp) hoccs_nodup

/-- `completePerm t pairs` extends any partial bipartite matching `pairs` on `List.range t` to
a permutation of `List.range t`. -/
theorem completePerm_spec (t : ℕ) (pairs : List (ℕ × ℕ))
    (hlt : ∀ p ∈ pairs, p.1 < t ∧ p.2 < t)
    (hndL : (pairs.map Prod.fst).Nodup) (hndR : (pairs.map Prod.snd).Nodup) :
    (completePerm t pairs).Perm (List.range t) ∧
    ∀ p (hp : p ∈ pairs),
      (completePerm t pairs)[p.1]'(by
        rw [completePerm, List.length_map, List.length_range]; exact (hlt p hp).1) = p.2 := by
  let unL := (List.range t).filter fun i => !(pairs.any fun p => decide (p.1 = i))
  let unR := (List.range t).filter fun j => !(pairs.any fun p => decide (p.2 = j))
  let full := pairs ++ unL.zip unR
  have hunL_nd : unL.Nodup := List.nodup_range.filter _
  have hunR_nd : unR.Nodup := List.nodup_range.filter _
  have hlen_unL : unL.length + pairs.length = t := by
    have hdisj : Disjoint unL.toFinset (pairs.map Prod.fst).toFinset := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      have hx1 := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hx1
      exact hx1 p hp rfl
    have hunion : unL.toFinset ∪ (pairs.map Prod.fst).toFinset = Finset.range t := by
      ext x; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_range, unL,
        List.mem_filter, List.mem_range, List.mem_map, Bool.not_eq_true', List.any_eq_false,
        decide_eq_true_eq]
      constructor
      · rintro (⟨hx, _⟩ | ⟨p, hp, rfl⟩)
        · exact hx
        · exact (hlt p hp).1
      · intro hx
        by_cases h : ∃ p ∈ pairs, p.1 = x
        · exact Or.inr h
        · exact Or.inl ⟨hx, fun p hp hp1 => h ⟨p, hp, hp1⟩⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_range, List.toFinset_card_of_nodup hunL_nd,
      List.toFinset_card_of_nodup hndL, List.length_map] at hcard
    exact hcard.symm
  have hlen_unR : unR.length + pairs.length = t := by
    have hdisj : Disjoint unR.toFinset (pairs.map Prod.snd).toFinset := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      have hx1 := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hx1
      exact hx1 p hp rfl
    have hunion : unR.toFinset ∪ (pairs.map Prod.snd).toFinset = Finset.range t := by
      ext x; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_range, unR,
        List.mem_filter, List.mem_range, List.mem_map, Bool.not_eq_true', List.any_eq_false,
        decide_eq_true_eq]
      constructor
      · rintro (⟨hx, _⟩ | ⟨p, hp, rfl⟩)
        · exact hx
        · exact (hlt p hp).2
      · intro hx
        by_cases h : ∃ p ∈ pairs, p.2 = x
        · exact Or.inr h
        · exact Or.inl ⟨hx, fun p hp hp2 => h ⟨p, hp, hp2⟩⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_range, List.toFinset_card_of_nodup hunR_nd,
      List.toFinset_card_of_nodup hndR, List.length_map] at hcard
    exact hcard.symm
  have hlen_eq : unL.length = unR.length := by omega
  have hfull_ndL : (full.map Prod.fst).Nodup := by
    rw [show full.map Prod.fst = pairs.map Prod.fst ++ unL by
      simp [full, List.map_append, List.map_fst_zip (le_of_eq hlen_eq)]]
    refine List.nodup_append.mpr ⟨hndL, hunL_nd, fun x hx1 y hy2 hxy => ?_⟩
    subst hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx1
    have := (List.mem_filter.mp hy2).2
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at this
    exact this p hp rfl
  have hfull_ndR : (full.map Prod.snd).Nodup := by
    rw [show full.map Prod.snd = pairs.map Prod.snd ++ unR by
      simp [full, List.map_append, List.map_snd_zip (le_of_eq hlen_eq.symm)]]
    refine List.nodup_append.mpr ⟨hndR, hunR_nd, fun x hx1 y hy2 hxy => ?_⟩
    subst hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx1
    have := (List.mem_filter.mp hy2).2
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at this
    exact this p hp rfl
  have hfull_lt : ∀ p ∈ full, p.1 < t ∧ p.2 < t := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hlt p hp
    · have h1 := List.of_mem_zip hp
      exact ⟨List.mem_range.mp (List.mem_filter.mp h1.1).1,
        List.mem_range.mp (List.mem_filter.mp h1.2).1⟩
  have hfull_find : ∀ p ∈ full,
      ((full.find? fun q => decide (q.1 = p.1)).map Prod.snd).getD 0 = p.2 := by
    intro p hp
    cases hf : full.find? (fun q => decide (q.1 = p.1)) with
    | none =>
      have := List.find?_eq_none.mp hf p hp
      simp at this
    | some q =>
      have hq_mem := List.mem_of_find?_eq_some hf
      have hq1 : q.1 = p.1 := by simpa using List.find?_some hf
      obtain ⟨iq, hiq, hqg⟩ := List.getElem_of_mem hq_mem
      obtain ⟨ip, hip, hpg⟩ := List.getElem_of_mem hp
      have hfst : (full.map Prod.fst)[iq]'(by simpa using hiq) =
          (full.map Prod.fst)[ip]'(by simpa using hip) := by
        simp only [List.getElem_map, hqg, hpg]; exact hq1
      have hiqp : iq = ip := (List.Nodup.getElem_inj_iff hfull_ndL).mp hfst
      subst hiqp
      have hqp : q = p := hqg.symm.trans hpg
      simp [hqp]
  have hfull_covL : ∀ i < t, ∃ p ∈ full, p.1 = i := by
    intro i hi
    by_cases h : ∃ p ∈ pairs, p.1 = i
    · obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, List.mem_append_left _ hp, rfl⟩
    · have hi_unL : i ∈ unL := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        exact fun p hp hp1 => h ⟨p, hp, hp1⟩⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi_unL
      have hidxR : idx < unR.length := by omega
      refine ⟨(unL[idx]'hidx, unR[idx]'hidxR), List.mem_append_right _ ?_, hget⟩
      have hzip_len : idx < (unL.zip unR).length := by simp; omega
      have := List.getElem_mem hzip_len
      simpa [List.getElem_zip] using this
  have hcomp_nodup : (completePerm t pairs).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    have hi : i.1 < t := by simpa [completePerm] using i.2
    have hj : j.1 < t := by simpa [completePerm] using j.2
    obtain ⟨pi, hpi, hpi1⟩ := hfull_covL i.1 hi
    obtain ⟨pj, hpj, hpj1⟩ := hfull_covL j.1 hj
    have hvi : (completePerm t pairs)[i.1]'i.2 = pi.2 := by
      simp only [completePerm, List.getElem_map, List.getElem_range]
      rw [← hpi1]; exact hfull_find pi hpi
    have hvj : (completePerm t pairs)[j.1]'j.2 = pj.2 := by
      simp only [completePerm, List.getElem_map, List.getElem_range]
      rw [← hpj1]; exact hfull_find pj hpj
    have h2eq : pi.2 = pj.2 := hvi.symm.trans (hEq.trans hvj)
    obtain ⟨ii, hii, hig⟩ := List.getElem_of_mem hpi
    obtain ⟨ij, hij, hjg⟩ := List.getElem_of_mem hpj
    have hsnd : (full.map Prod.snd)[ii]'(by simpa using hii) =
        (full.map Prod.snd)[ij]'(by simpa using hij) := by
      simp only [List.getElem_map, hig, hjg]; exact h2eq
    have hiij : ii = ij := (List.Nodup.getElem_inj_iff hfull_ndR).mp hsnd
    subst hiij
    have hpeq : pi = pj := hig.symm.trans hjg
    exact Fin.ext (hpi1.symm.trans ((congrArg Prod.fst hpeq).trans hpj1))
  have hcomp_sub : ∀ x ∈ completePerm t pairs, x ∈ List.range t := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hfull_covL i (List.mem_range.mp hi)
    rw [hfull_find p hp]
    exact List.mem_range.mpr (hfull_lt p hp).2
  have hperm : (completePerm t pairs).Perm (List.range t) := by
    refine (List.perm_ext_iff_of_nodup hcomp_nodup List.nodup_range).mpr
      fun x => ⟨hcomp_sub x, ?_⟩
    have hcard : (completePerm t pairs).toFinset.card = (List.range t).toFinset.card := by
      rw [List.toFinset_card_of_nodup hcomp_nodup, List.toFinset_card_of_nodup List.nodup_range]
      simp [completePerm]
    have hfin_eq : (completePerm t pairs).toFinset = (List.range t).toFinset :=
      Finset.eq_of_subset_of_card_le (fun y hy => List.mem_toFinset.mpr
        (hcomp_sub y (List.mem_toFinset.mp hy))) hcard.ge
    intro hx
    exact List.mem_toFinset.mp (hfin_eq.symm ▸ List.mem_toFinset.mpr hx)
  refine ⟨hperm, fun p hp => ?_⟩
  simp only [completePerm, List.getElem_map, List.getElem_range]
  exact hfull_find p (List.mem_append_left _ hp)

/-! #### Stage-1 Polynomial-Time Computability -/

private theorem computableInPolyTime_is3SAT3Syntax :
    ComputableInPolyTime is3SAT3Syntax encCNF encBool := by
  unfold is3SAT3Syntax
  fun_prop

private theorem computableInPolyTime_extractOccs :
    ComputableInPolyTime extractOccs encCNF (encList encOccRec) := by
  have hvs : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hraw : ComputableInPolyTime
      (fun φ : CNF ℕ => (φ.zipIdx).flatMap fun cp =>
        cp.1.map fun lit => (φ.distinctVars.idxOf lit.1, (cp.2, lit.2)))
      encCNF (encList (encPair encUnary (encPair encUnary encBool))) := by
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx)
        encCNF (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encList (encPair encNat encBool))).comp
        (ComputableInPolyTime.id' (encIn := encCNF))
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    have hcl : ComputableInPolyTime
        (fun p : CNF ℕ × (Clause ℕ × ℕ) => p.2.1)
        (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encList (encPair encNat encBool)) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput hcl ?_
    have hvs_q : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.1.distinctVars)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) (encList encNat) :=
      hvs.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hlit1 : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.2.1)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hidx : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.1.distinctVars.idxOf q.2.1)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.idxOfWithInput hvs_q hlit1
    have hcIdx : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.2.2)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hpol : ComputableInPolyTime
        (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.2.2)
        (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
          (encPair encNat encBool)) encBool :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact hidx.prod (hcIdx.prod hpol)
  have hzip2 := (ComputableInPolyTime.zipIdx
    (encPair encUnary (encPair encUnary encBool))).comp hraw
  refine ComputableInPolyTime.mapWithInput hzip2 ?_
  have heId : ComputableInPolyTime
      (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.2)
      (encPair encCNF (encPair (encPair encUnary (encPair encUnary encBool)) encUnary)) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hvIdx : ComputableInPolyTime
      (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.1.1)
      (encPair encCNF (encPair (encPair encUnary (encPair encUnary encBool)) encUnary)) encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcp : ComputableInPolyTime
      (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.1.2)
      (encPair encCNF (encPair (encPair encUnary (encPair encUnary encBool)) encUnary))
      (encPair encUnary encBool) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  exact (heId.prod hvIdx).prod hcp

private theorem computableInPolyTime_greedyColor (t : ℕ) :
    ComputableInPolyTime (greedyColor t) (encList encOccRec)
      (encList (encPair encOccRec encUnary)) := by
  have hstep : ComputableInPolyTime
      (fun p : List (OccRec × ℕ) × OccRec => greedyColorStep t p.1 p.2)
      (encPair (encList (encPair encOccRec encUnary)) encOccRec)
      (encList (encPair encOccRec encUnary)) := by
    unfold greedyColorStep
    fun_prop
  have hinv_len : ∀ (occs : List OccRec) (i : ℕ), i ≤ occs.length →
      (encList (encPair encOccRec encUnary)
        ((occs.take i).foldl (greedyColorStep t) [])).length ≤
        (encList encOccRec occs).length *
          (6 * (encList encOccRec occs).length + 4) + 1 := by
    intro occs i hi
    obtain ⟨hmap, hclt, _⟩ := greedyColor_invariants t (occs.take i)
    set acc := (occs.take i).foldl (greedyColorStep t) []
    have hmap' : acc.map Prod.fst = (occs.take i).reverse := hmap
    have hacc_len : acc.length ≤ (encList encOccRec occs).length := by
      have h1 : acc.length = (occs.take i).length := by
        simpa using congrArg List.length hmap'
      rw [h1, List.length_take]
      exact (Nat.min_le_right i occs.length).trans (length_le_length_encList encOccRec occs)
    have helem : ∀ ec ∈ acc, (encPair encOccRec encUnary ec).length ≤
        3 * (encList encOccRec occs).length + 1 := by
      intro ec hec
      have he_mem : ec.1 ∈ occs := by
        have h1 : ec.1 ∈ (occs.take i).reverse := hmap' ▸ List.mem_map.mpr ⟨ec, hec, rfl⟩
        exact List.mem_of_mem_take (List.mem_reverse.mp h1)
      have h1 : (encOccRec ec.1).length ≤ (encList encOccRec occs).length :=
        length_le_encList_of_mem encOccRec he_mem
      have h2 : ec.2 ≤ (encList encOccRec occs).length := by
        have := hclt ec hec
        rw [List.length_take] at this
        have := length_le_length_encList encOccRec occs
        omega
      rw [length_encPair, encUnary_apply, List.length_replicate]
      omega
    have hle := length_encList_le (encPair encOccRec encUnary) acc
      (b := 3 * (encList encOccRec occs).length + 1) helem
    have hmul := Nat.mul_le_mul_right (2 * (3 * (encList encOccRec occs).length + 1) + 1) hacc_len
    have hcalc : (encList encOccRec occs).length *
        (2 * (3 * (encList encOccRec occs).length + 1) + 1) ≤
        (encList encOccRec occs).length * (6 * (encList encOccRec occs).length + 4) + 1 := by
      nlinarith
    exact hle.trans (hmul.trans hcalc)
  exact ComputableInPolyTime.foldl' (encIn := encList encOccRec) (encA := encOccRec)
    (encB := encList (encPair encOccRec encUnary))
    .id' (.const []) hstep
    (B := fun occs =>
      (encList encOccRec occs).length * (6 * (encList encOccRec occs).length + 4) + 1)
    (by
      refine PolyBounded.of_forall_le 12 2 fun occs => ?_
      set L := (encList encOccRec occs).length
      nlinarith)
    hinv_len

private theorem computableInPolyTime_completePerm (t : ℕ) :
    ComputableInPolyTime (completePerm t) (encList (encPair encUnary encUnary))
      (encList encUnary) := by
  have hunL : ComputableInPolyTime
      (fun pairs : List (ℕ × ℕ) =>
        (List.range t).filter fun i => !(pairs.any fun p => decide (p.1 = i)))
      (encList (encPair encUnary encUnary)) (encList encUnary) := by fun_prop
  have hunR : ComputableInPolyTime
      (fun pairs : List (ℕ × ℕ) =>
        (List.range t).filter fun j => !(pairs.any fun p => decide (p.2 = j)))
      (encList (encPair encUnary encUnary)) (encList encUnary) := by fun_prop
  have hfull : ComputableInPolyTime
      (fun pairs : List (ℕ × ℕ) =>
        pairs ++ ((List.range t).filter fun i => !(pairs.any fun p => decide (p.1 = i))).zip
          ((List.range t).filter fun j => !(pairs.any fun p => decide (p.2 = j))))
      (encList (encPair encUnary encUnary)) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.listAppend' .id'
      ((ComputableInPolyTime.zip encUnary encUnary).comp (hunL.prod hunR))
  have hfind : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × ℕ => ((q.1.find? fun p => decide (p.1 = q.2)).map Prod.snd).getD 0)
      (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary := by
    have hf : ComputableInPolyTime
        (fun q : List (ℕ × ℕ) × ℕ => q.1.find? fun p => decide (p.1 = q.2))
        (encPair (encList (encPair encUnary encUnary)) encUnary)
        (encOption (encPair encUnary encUnary)) :=
      ComputableInPolyTime.findWithInput (ComputableInPolyTime.fst _ _) (by fun_prop)
    have hm : ComputableInPolyTime
        (fun q : List (ℕ × ℕ) × ℕ => (q.1.find? fun p => decide (p.1 = q.2)).map Prod.snd)
        (encPair (encList (encPair encUnary encUnary)) encUnary) (encOption encUnary) :=
      ComputableInPolyTime.optionMapWithInput hf
        ((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.optionGetDWithInput hm (ComputableInPolyTime.const 0)
  have hstep : ComputableInPolyTime
      (fun full : List (ℕ × ℕ) =>
        (List.range t).map fun i => ((full.find? fun p => decide (p.1 = i)).map Prod.snd).getD 0)
      (encList (encPair encUnary encUnary)) (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (List.range t)) hfind
  exact (hstep.comp hfull).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_routeOccs (t : ℕ) (tbl : List (List ℕ × List (List ℕ))) :
    ComputableInPolyTime (routeOccs t tbl)
      (encList (encPair encOccRec encUnary))
      (encList (encPair encOccRec (encList encUnary))) := by
  have hcp := computableInPolyTime_completePerm t
  have hlookup : ComputableInPolyTime
      (fun π : List ℕ => ((tbl.find? fun tp => decide (tp.1 = π)).map Prod.snd).getD [])
      (encList encUnary) (encList (encList encUnary)) := by
    have hf : ComputableInPolyTime
        (fun π : List ℕ => tbl.find? fun tp => decide (tp.1 = π))
        (encList encUnary)
        (encOption (encPair (encList encUnary) (encList (encList encUnary)))) :=
      ComputableInPolyTime.findWithInput (ComputableInPolyTime.const tbl) (by fun_prop)
    have hm : ComputableInPolyTime
        (fun π : List ℕ => (tbl.find? fun tp => decide (tp.1 = π)).map Prod.snd)
        (encList encUnary) (encOption (encList (encList encUnary))) :=
      ComputableInPolyTime.optionMapWithInput hf
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.optionGetDWithInput hm (ComputableInPolyTime.const [])
  have hbody : ComputableInPolyTime
      (fun q : List (OccRec × ℕ) × (OccRec × ℕ) =>
        (q.2.1, (((tbl.find? fun tp => decide (tp.1 = completePerm t
          ((q.1.filter fun ec' => decide (ec'.2 = q.2.2)).map fun ec' =>
            (ec'.1.1.2 % t, ec'.1.2.1 % t)))).map Prod.snd).getD []).getD (q.2.1.1.2 % t) []))
      (encPair (encList (encPair encOccRec encUnary)) (encPair encOccRec encUnary))
      (encPair encOccRec (encList encUnary)) := by
    have hpairs : ComputableInPolyTime
        (fun q : List (OccRec × ℕ) × (OccRec × ℕ) =>
          (q.1.filter fun ec' => decide (ec'.2 = q.2.2)).map fun ec' =>
            (ec'.1.1.2 % t, ec'.1.2.1 % t))
        (encPair (encList (encPair encOccRec encUnary)) (encPair encOccRec encUnary))
        (encList (encPair encUnary encUnary)) := by fun_prop
    have hpaths : ComputableInPolyTime
        (fun q : List (OccRec × ℕ) × (OccRec × ℕ) =>
          ((tbl.find? fun tp => decide (tp.1 = completePerm t
            ((q.1.filter fun ec' => decide (ec'.2 = q.2.2)).map fun ec' =>
              (ec'.1.1.2 % t, ec'.1.2.1 % t)))).map Prod.snd).getD [])
        (encPair (encList (encPair encOccRec encUnary)) (encPair encOccRec encUnary))
        (encList (encList encUnary)) :=
      hlookup.comp (hcp.comp hpairs)
    fun_prop
  exact (ComputableInPolyTime.mapWithInput .id' hbody).of_enc_eq fun _ => rfl

/-- Stage-1 preparation `prepEmbed` runs in polynomial time from `encCNF` to
`encPair encPrepData encNat` for every fixed `k, t, edgesH, termL, termR, tbl`. -/
theorem computableInPolyTime_prepEmbed (k t : ℕ) (edgesH : List (ℕ × ℕ))
    (termL termR : List ℕ) (tbl : List (List ℕ × List (List ℕ))) :
    ComputableInPolyTime (prepEmbed k t edgesH termL termR tbl)
      encCNF (encPair encPrepData encNat) := by
  have hsyn := computableInPolyTime_is3SAT3Syntax
  have hoccs := computableInPolyTime_extractOccs
  have hcol := (computableInPolyTime_greedyColor t).comp hoccs
  have hrt := (computableInPolyTime_routeOccs t tbl).comp hcol
  have hact : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range k).map fun w =>
        ((routeOccs t tbl (greedyColor t (extractOccs φ))).filter fun rp =>
          decide (w ∈ rp.2)).map Prod.fst)
      encCNF (encList (encList encOccRec)) := by
    have hrouted : ComputableInPolyTime
        (fun φ : CNF ℕ => routeOccs t tbl (greedyColor t (extractOccs φ)))
        encCNF (encList (encPair encOccRec (encList encUnary))) := hrt
    fun_prop
  have hclb : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range t).map fun j =>
        (List.range φ.length).filter fun cIdx => decide (cIdx % t = j))
      encCNF (encList (encList encUnary)) := by
    fun_prop
  have hD : ComputableInPolyTime (fun φ : CNF ℕ => 12 * (φ.length / t) + 16) encCNF encNat := by
    have hlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary := by
      unfold encCNF; fun_prop
    have hdiv : ComputableInPolyTime (fun φ : CNF ℕ => φ.length / t) encCNF encUnary :=
      ComputableInPolyTime.unary_div' hlen (.const t)
    have hD_u : ComputableInPolyTime
        (fun φ : CNF ℕ => 12 * (φ.length / t) + 16) encCNF encUnary := by
      fun_prop
    exact ComputableInPolyTime.unary_to_binary.comp hD_u
  have hthen : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (((k, edgesH), ((termL, termR),
          ((List.range k).map fun w =>
            ((routeOccs t tbl (greedyColor t (extractOccs φ))).filter fun rp =>
              decide (w ∈ rp.2)).map Prod.fst,
           (List.range t).map fun j =>
            (List.range φ.length).filter fun cIdx => decide (cIdx % t = j)))),
         12 * (φ.length / t) + 16))
      encCNF (encPair encPrepData encNat) :=
    (((ComputableInPolyTime.const (k, edgesH)).prod
      ((ComputableInPolyTime.const (termL, termR)).prod (hact.prod hclb))).prod hD)
  exact (hsyn.ite hthen (ComputableInPolyTime.const _)).of_enc_eq fun _ => rfl

end Stage1Prep

end Papers.arxiv_2407_07051
