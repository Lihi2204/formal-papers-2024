module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism
public import Papers.arxiv_2408_10338.FormulaEvalLogSpace
public import Papers.arxiv_2408_10338.TreePolyFormulaCore
public import Papers.arxiv_2408_10338.TreePolyFormulaLogSpace

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Logarithmic-Space Canonization of Trees and Labelled Trees (Theorem 2, §3–§4)

This module establishes the central tree canonization theorems of Sections 3 and 4:

* **LogSpace tree recognition (`isTreeBool`, `isTreeBool_inSpace`, `isTreeBool_eq_true_iff`)**:
  deciding `G.induced.IsTree` in deterministic logarithmic space directly via Euler-tour
  reachability (`treeEdgeTourContains`) and the edge-count identity `|E| + 1 = |V|`.
* **Rooted labelled tree canonization (`rootedColoredTreeCanon`,
  `rootedColoredTreeCanon_computableInLogSpace`, `rootedColoredTreeCanon_completeInvariant`)**:
  streaming the sorted color palette together with all modular residues
  `C_{T,r}(a) mod p` for `0 ≤ a ≤ n` and primes `p ≤ treePrimeBound n` via the LogSpace Euler-tour
  formula stream (`treePolyFormula_guarded_computableInLogSpace`) composed with modular formula
  evaluation (`formulaEvalMod_inSpace`).
* **Unrooted labelled tree canonization (`coloredTreeCanon`,
  `coloredTreeCanon_computableInLogSpace`, `coloredTreeCanon_completeInvariant`,
  `ColoredTreeIsomorphism`, `coloredTreeIsomorphism_mem_L`)**: lexicographic minimum over all
  roots via `lexMinBits_computableInLogSpace`.
* **Theorem 2 (`thm:Lindell`, `main.tex:395-402`)**: `treeCanon`, `treeCanon_computableInLogSpace`,
  `treeCanon_completeInvariant`, `TreeIsomorphism`, and `treeIsomorphism_mem_L :
  TreeIsomorphism ∈ Cslib.Complexity.L encGraphIsomorphism`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity
open SimpleGraph Polynomial

private theorem budget_and {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

private theorem budget_not {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a : α → Bool} (ha : ComputableInSpace a encIn encBool Bs) :
    ComputableInSpace (fun x => !a x) encIn encBool Bs :=
  budget_finite (encC := encBool) Bool.not ha

/-- Constructing a `Graph` from LogSpace-computable vertex and edge lists. -/
theorem graph_mk_computableInLogSpace {α : Type} {encA : α ↪ List Bool}
    {vs : α → List ℕ} {es : α → List (ℕ × ℕ)}
    (hv : ComputableInLogSpace vs encA (encList encNat))
    (he : ComputableInLogSpace es encA (encList (encPair encNat encNat))) :
    ComputableInLogSpace (fun a => Graph.mk (vs a) (es a)) encA encGraph := by
  obtain ⟨t, c, k, Q, hQ, tm, hspec⟩ := ComputableInLogSpace.pair hv he
  exact ⟨t, c, k, Q, hQ, tm, fun a => by simpa [encGraph_apply] using hspec a⟩

/-- Extracting `x.first` from `encGraphIsomorphism` in logarithmic space. -/
theorem graphIso_first_logSpace :
    ComputableInLogSpace GraphIsomorphismInstance.first encGraphIsomorphism encGraph := by
  obtain ⟨t, c, k, Q, hQ, tm, hspec⟩ := ComputableInLogSpace.fst encGraph encGraph
  exact ⟨fun x => t (x.first, x.second), c, k, Q, hQ, tm, fun x => by
    simpa [encGraphIsomorphism_apply] using hspec (x.first, x.second)⟩

/-- Extracting `x.second` from `encGraphIsomorphism` in logarithmic space. -/
theorem graphIso_second_logSpace :
    ComputableInLogSpace GraphIsomorphismInstance.second encGraphIsomorphism encGraph := by
  obtain ⟨t, c, k, Q, hQ, tm, hspec⟩ := ComputableInLogSpace.snd encGraph encGraph
  exact ⟨fun x => t (x.first, x.second), c, k, Q, hQ, tm, fun x => by
    simpa [encGraphIsomorphism_apply] using hspec (x.first, x.second)⟩

/-- Constructing a `GraphIsomorphismInstance` from two LogSpace-computable graphs. -/
theorem graphIso_mk_logSpace {α : Type} {encA : α ↪ List Bool}
    {f g : α → Graph}
    (hf : ComputableInLogSpace f encA encGraph)
    (hg : ComputableInLogSpace g encA encGraph) :
    ComputableInLogSpace (fun a => GraphIsomorphismInstance.mk (f a) (g a))
      encA encGraphIsomorphism := by
  obtain ⟨t, c, k, Q, hQ, tm, hspec⟩ := ComputableInLogSpace.pair hf hg
  exact ⟨t, c, k, Q, hQ, tm, fun a => by simpa [encGraphIsomorphism_apply] using hspec a⟩

/-! ### Part 1: Deterministic Logarithmic-Space Tree Recognition -/

/-- Number of distinct declared vertices of `G`, counted over first-occurrence positions. -/
@[expose]
def numFirstVerts (G : Graph) : ℕ :=
  (List.range G.vertices.length).countP (graphIsFirstVert G)

theorem numFirstVerts_le_length (G : Graph) : numFirstVerts G ≤ G.vertices.length :=
  List.countP_le_length.trans (by simp)

theorem numFirstVerts_eq_card (G : Graph) :
    numFirstVerts G = Nat.card {x // x ∈ G.vertices} := by
  classical
  unfold numFirstVerts
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range G.vertices.length).filter (graphIsFirstVert G)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij
    (fun i hi => vertOfFirstIdx G ((List.mem_filter.mp (List.mem_toFinset.mp hi)).2))
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ h₁ i₂ h₂ heq => by
      have hf1 := (List.mem_filter.mp (List.mem_toFinset.mp h₁)).2
      have hf2 := (List.mem_filter.mp (List.mem_toFinset.mp h₂)).2
      have := congrArg (firstVertOf G) heq
      rwa [firstVertOf_vertOfFirstIdx G hf1, firstVertOf_vertOfFirstIdx G hf2] at this)
    (fun v _ => ⟨firstVertOf G v, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (firstVertOf_lt G v), graphIsFirstVert_firstVertOf G v⟩),
      vertOfFirstIdx_firstVertOf G v⟩)

/-- Computing `numFirstVerts G` uses space `O(log |G|)`. -/
theorem numFirstVerts_inSpace :
    ComputableInSpace numFirstVerts encGraph encNat fun G => Nat.log2 (encGraph G).length :=
  (ComputableInSpace.countWith graphVertsLen_inSpace graphIsFirstVert_inSpace).weaken
    ⟨2, fun _ => by dsimp only; omega⟩

/-- Number of undirected edges of `G.induced`, counted over ordered pairs `i < j` of
first-occurrence vertex indices. -/
@[expose]
def numEdges (G : Graph) : ℕ :=
  let L := G.vertices.length
  (List.range (L * L)).countP fun idx =>
    let i := idx / L
    let j := idx % L
    graphIsFirstVert G i && graphIsFirstVert G j && decide (i < j) && graphAdjIdx G i j

theorem numEdges_eq_card_edgeSet (G : Graph) :
    numEdges G = Nat.card G.induced.edgeSet := by
  classical
  unfold numEdges
  set L := G.vertices.length
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range (L * L)).filter fun idx =>
      let i := idx / L
      let j := idx % L
      graphIsFirstVert G i && graphIsFirstVert G j && decide (i < j) && graphAdjIdx G i j).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd, Nat.card_eq_fintype_card, ← Finset.card_univ]
  have hmem_iff (idx : ℕ) :
      idx ∈ ((List.range (L * L)).filter fun idx =>
        let i := idx / L
        let j := idx % L
        graphIsFirstVert G i && graphIsFirstVert G j && decide (i < j) &&
          graphAdjIdx G i j).toFinset ↔
      idx < L * L ∧ graphIsFirstVert G (idx / L) = true ∧ graphIsFirstVert G (idx % L) = true ∧
        idx / L < idx % L ∧ graphAdjIdx G (idx / L) (idx % L) = true := by
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc]
  refine Finset.card_bij
    (fun idx hidx =>
      let h := (hmem_iff idx).mp hidx
      ⟨s(vertOfFirstIdx G h.2.1, vertOfFirstIdx G h.2.2.1),
        (graphAdjIdx_iff_induced G h.2.1 h.2.2.1).mp h.2.2.2.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun idx₁ h₁ idx₂ h₂ heq => by
      have p₁ := (hmem_iff idx₁).mp h₁
      have p₂ := (hmem_iff idx₂).mp h₂
      have hsym : s(vertOfFirstIdx G p₁.2.1, vertOfFirstIdx G p₁.2.2.1) =
          s(vertOfFirstIdx G p₂.2.1, vertOfFirstIdx G p₂.2.2.1) := congrArg Subtype.val heq
      have hdiv_mod : idx₁ / L = idx₂ / L ∧ idx₁ % L = idx₂ % L := by
        rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 := congrArg (firstVertOf G) ha
          have h2 := congrArg (firstVertOf G) hb
          rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at h1 h2
          exact ⟨h1, h2⟩
        · have h1 := congrArg (firstVertOf G) ha
          have h2 := congrArg (firstVertOf G) hb
          rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at h1 h2
          omega
      have h1 := Nat.div_add_mod idx₁ L
      have h2 := Nat.div_add_mod idx₂ L
      rw [hdiv_mod.1, hdiv_mod.2] at h1
      omega)
    (fun e _ => by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.induced.Adj u v := he
        have hne : firstVertOf G u ≠ firstVertOf G v :=
          (firstVertOf_injective G).ne huv.ne
        have hpair : ∃ a b : {x // x ∈ G.vertices},
            G.induced.Adj a b ∧ firstVertOf G a < firstVertOf G b ∧ s(a, b) = s(u, v) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨u, v, huv, hlt, rfl⟩
          · exact ⟨v, u, huv.symm, hgt, Sym2.eq_swap⟩
        obtain ⟨a, b, hab, hlt, hseq⟩ := hpair
        have ha_lt : firstVertOf G a < L := firstVertOf_lt G a
        have hb_lt : firstVertOf G b < L := firstVertOf_lt G b
        have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) ha_lt
        let idx := firstVertOf G a * L + firstVertOf G b
        have hdiv : idx / L = firstVertOf G a := by
          dsimp only [idx]
          rw [Nat.mul_comm (firstVertOf G a) L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hb_lt,
            Nat.add_zero]
        have hmod : idx % L = firstVertOf G b := by
          dsimp only [idx]
          rw [Nat.mul_comm (firstVertOf G a) L, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
        have hidx_lt : idx < L * L := by
          have : (firstVertOf G a + 1) * L ≤ L * L := Nat.mul_le_mul_right L ha_lt
          dsimp only [idx]; nlinarith
        have hmem : idx ∈ ((List.range (L * L)).filter fun idx =>
            let i := idx / L
            let j := idx % L
            graphIsFirstVert G i && graphIsFirstVert G j && decide (i < j) &&
              graphAdjIdx G i j).toFinset := by
          rw [hmem_iff, hdiv, hmod]
          exact ⟨hidx_lt, graphIsFirstVert_firstVertOf G a, graphIsFirstVert_firstVertOf G b,
            hlt, (graphAdjIdx_firstVertOf G a b).mpr hab⟩
        refine ⟨idx, hmem, Subtype.ext ?_⟩
        dsimp only
        have ha_eq : vertOfFirstIdx G ((hmem_iff idx).mp hmem).2.1 = a := by
          apply firstVertOf_injective G
          rw [firstVertOf_vertOfFirstIdx, hdiv]
        have hb_eq : vertOfFirstIdx G ((hmem_iff idx).mp hmem).2.2.1 = b := by
          apply firstVertOf_injective G
          rw [firstVertOf_vertOfFirstIdx, hmod]
        rw [ha_eq, hb_eq, hseq])

/-- Computing `numEdges G` uses space `O(log |G|)`. -/
theorem numEdges_inSpace :
    ComputableInSpace numEdges encGraph encNat fun G => Nat.log2 (encGraph G).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  let S : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  have hlogP : (fun p : ℕ × Graph => Nat.log2 (encPair encNat encGraph p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega⟩
  have hidx : ComputableInSpace (fun p : ℕ × Graph => p.1) (encPair encNat encGraph) encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hL : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length)
      (encPair encNat encGraph) encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S]; nlinarith⟩
  have hi := budget_natDiv hidx hL
  have hj := budget_natMod hidx hL
  have hfirstI : ComputableInSpace
      (fun p : ℕ × Graph => graphIsFirstVert p.2 (p.1 / p.2.vertices.length))
      (encPair encNat encGraph) encBool S :=
    (ComputableInSpace.bindWith (Sg := S) hi
      ((graphIsFirstVert_inSpace.comp_logSpace_context
        (f := fun q : ℕ × (ℕ × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega)).weaken
        ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega⟩
  have hfirstJ : ComputableInSpace
      (fun p : ℕ × Graph => graphIsFirstVert p.2 (p.1 % p.2.vertices.length))
      (encPair encNat encGraph) encBool S :=
    (ComputableInSpace.bindWith (Sg := S) hj
      ((graphIsFirstVert_inSpace.comp_logSpace_context
        (f := fun q : ℕ × (ℕ × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega)).weaken
        ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega⟩
  have hadj : ComputableInSpace
      (fun p : ℕ × Graph => graphAdjIdx p.2 (p.1 / p.2.vertices.length) (p.1 % p.2.vertices.length))
      (encPair encNat encGraph) encBool S :=
    (ComputableInSpace.bindWith (Sg := S) (budget_prod hi hj)
      ((graphAdjIdx_inSpace.comp_logSpace_context
        (f := fun q : (ℕ × ℕ) × (ℕ × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega)).weaken
        ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega⟩
  have hpred := budget_and (budget_and (budget_and hfirstI hfirstJ) (budget_natLt hi hj)) hadj
  exact (ComputableInSpace.countWith
    (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace) hpred).weaken
    ⟨2, fun _ => by dsimp only; omega⟩

/-- Deterministic LogSpace tree recognizer using edge count `|E| + 1 = |V|` and Euler-tour
reachability from index `0` (requiring no general undirected reachability algorithm). -/
@[expose]
def isTreeBool (G : Graph) : Bool :=
  let n := numFirstVerts G
  if n = 0 then false
  else if n = 1 then true
  else
    decide (numEdges G + 1 = n) &&
    !(List.range G.vertices.length).any fun w =>
      graphIsFirstVert G w && decide (w ≠ 0) &&
      !(List.range G.vertices.length).any fun c =>
        graphIsFirstVert G c && graphAdjIdx G 0 c && treeEdgeTourContains G 0 c w

private theorem graphIsFirstVert_zero {G : Graph} (h : 0 < G.vertices.length) :
    graphIsFirstVert G 0 = true :=
  (graphIsFirstVert_eq_true_iff G 0).mpr ⟨h, fun j hj => by omega⟩

private theorem treeEdgeTourContains_go_reachable (G : Graph) (i j target : ℕ) :
    ∀ fuel e (h1 : graphIsFirstVert G e.1 = true) (h2 : graphIsFirstVert G e.2 = true),
      G.induced.Adj (vertOfFirstIdx G h1) (vertOfFirstIdx G h2) →
      treeEdgeTourContains.go G i j target fuel e = true →
      ∃ hT : graphIsFirstVert G target = true,
        G.induced.Reachable (vertOfFirstIdx G h1) (vertOfFirstIdx G hT) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e h1 h2 hadj hgo
    rw [treeEdgeTourContains_go_eq] at hgo
    split_ifs at hgo with h1' h2'
    · subst h2'; exact ⟨h2, hadj.reachable⟩
  | succ fuel ih =>
    intro e h1 h2 hadj hgo
    rw [treeEdgeTourContains_go_eq] at hgo
    split_ifs at hgo with h1' h2'
    · subst h2'; exact ⟨h2, hadj.reachable⟩
    · have hmem_e1 : e.1 ∈ cyclicNeighborsList G e.1 e.2 :=
        (mem_cyclicNeighborsList_iff G e.1 e.2 e.1).mpr
          ⟨h1, (graphAdjIdx_iff_induced G h2 h1).mpr hadj.symm⟩
      cases hcl : cyclicNeighborsList G e.1 e.2 with
      | nil => rw [hcl] at hmem_e1; simp at hmem_e1
      | cons nxt rest =>
        have hstep : eulerStep G e = (e.2, nxt) := by
          rw [eulerStep_eq, graphNextCyclicNeighbor_eq_head hcl]
        have hnxt_mem : nxt ∈ cyclicNeighborsList G e.1 e.2 := by rw [hcl]; exact List.mem_cons_self
        obtain ⟨hnxt, hadj_nxt⟩ := (mem_cyclicNeighborsList_iff G e.1 e.2 nxt).mp hnxt_mem
        have hadj' : G.induced.Adj (vertOfFirstIdx G h2) (vertOfFirstIdx G hnxt) :=
          (graphAdjIdx_iff_induced G h2 hnxt).mp hadj_nxt
        rw [hstep] at hgo
        obtain ⟨hT, hreach⟩ := ih (e.2, nxt) h2 hnxt hadj' hgo
        exact ⟨hT, hadj.reachable.trans hreach⟩

/-- Exact correctness of `isTreeBool`: `isTreeBool G = true ↔ G.induced.IsTree`. -/
theorem isTreeBool_eq_true_iff (G : Graph) : isTreeBool G = true ↔ G.induced.IsTree := by
  classical
  have hV := numFirstVerts_eq_card G
  have hE := numEdges_eq_card_edgeSet G
  rw [SimpleGraph.isTree_iff_connected_and_card]
  unfold isTreeBool
  dsimp only
  by_cases hn0 : numFirstVerts G = 0
  · simp only [hn0, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hconn, _⟩
    have hpos : 0 < Nat.card {x // x ∈ G.vertices} :=
      Nat.card_pos_iff.mpr ⟨hconn.nonempty, inferInstance⟩
    omega
  · simp only [hn0, ↓reduceIte]
    by_cases hn1 : numFirstVerts G = 1
    · simp only [hn1, ↓reduceIte, true_iff]
      have hcard1 : Fintype.card {x // x ∈ G.vertices} = 1 := by
        rw [← Nat.card_eq_fintype_card, ← hV, hn1]
      have hsub : Subsingleton {x // x ∈ G.vertices} :=
        Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {x // x ∈ G.vertices} by omega)
      have : Nonempty {x // x ∈ G.vertices} := ⟨v₀⟩
      have hconn : G.induced.Connected := ⟨fun a b => by rw [Subsingleton.elim a b]⟩
      have hE0 : Nat.card G.induced.edgeSet = 0 := by
        rw [Nat.card_eq_zero]
        left
        refine ⟨fun ⟨e, he⟩ => ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.induced.Adj a b := he
          exact hab.ne (Subsingleton.elim a b)
      exact ⟨hconn, by omega⟩
    · simp only [hn1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.any_eq_false, List.mem_range]
      have hlen_pos : 0 < G.vertices.length := by
        have := numFirstVerts_le_length G; omega
      have h0first : graphIsFirstVert G 0 = true := graphIsFirstVert_zero hlen_pos
      let v₀ : {x // x ∈ G.vertices} := vertOfFirstIdx G h0first
      have : Nonempty {x // x ∈ G.vertices} := ⟨v₀⟩
      have hv₀_idx : firstVertOf G v₀ = 0 := firstVertOf_vertOfFirstIdx G h0first
      constructor
      · rintro ⟨hedges, hall⟩
        have hreach0 : ∀ u : {x // x ∈ G.vertices}, G.induced.Reachable v₀ u := by
          intro u
          by_cases hu0 : firstVertOf G u = 0
          · have : u = v₀ := firstVertOf_injective G (hu0.trans hv₀_idx.symm)
            rw [this]
          · have hnot := hall (firstVertOf G u) (firstVertOf_lt G u)
            have hex : ∃ c < G.vertices.length,
                (graphIsFirstVert G c = true ∧ graphAdjIdx G 0 c = true) ∧
                  treeEdgeTourContains G 0 c (firstVertOf G u) = true := by
              by_contra hno
              push Not at hno
              exact hnot ⟨⟨graphIsFirstVert_firstVertOf G u, hu0⟩,
                fun x hx ⟨h1, h2⟩ => hno x hx h1 h2⟩
            obtain ⟨c, _, ⟨hc, hadj0c⟩, htour⟩ := hex
            have hadj : G.induced.Adj v₀ (vertOfFirstIdx G hc) :=
              (graphAdjIdx_iff_induced G h0first hc).mp hadj0c
            obtain ⟨hT, hreach⟩ :=
              treeEdgeTourContains_go_reachable G 0 c (firstVertOf G u)
                (2 * G.vertices.length) (0, c) h0first hc hadj htour
            have hu_eq : vertOfFirstIdx G hT = u := by
              apply firstVertOf_injective G
              exact firstVertOf_vertOfFirstIdx G hT
            exact hu_eq ▸ hreach
        refine ⟨⟨fun a b => (hreach0 a).symm.trans (hreach0 b)⟩, by omega⟩
      · rintro ⟨hconn, hcard⟩
        have hT : G.induced.IsTree :=
          SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
        refine ⟨by omega, fun w hw hbad => ?_⟩
        obtain ⟨⟨hwf, hw0⟩, hnoc⟩ := hbad
        let u : {x // x ∈ G.vertices} := vertOfFirstIdx G hwf
        have hu_ne : u ≠ v₀ := fun h => hw0 (by
          have := congrArg (firstVertOf G) h
          rwa [firstVertOf_vertOfFirstIdx, hv₀_idx] at this)
        let p := (hT.sigmaChildrenSectorEquiv v₀ v₀).symm ⟨u, hT.isAncestor_root v₀ u, hu_ne⟩
        let c : {x // x ∈ G.vertices} := p.1.1
        have hc_ch : hT.IsChild v₀ v₀ c := (hT.mem_children_iff).mp p.1.2
        have hu_sec : u ∈ hT.sector v₀ c := by
          have hv : p.2.1 = u := hT.sigmaChildrenSectorEquiv_symm_snd_val v₀ v₀
            ⟨u, hT.isAncestor_root v₀ u, hu_ne⟩
          exact hv ▸ p.2.2
        refine hnoc (firstVertOf G c) (firstVertOf_lt G c)
          ⟨⟨graphIsFirstVert_firstVertOf G c,
            by rw [← hv₀_idx]; exact (graphAdjIdx_firstVertOf G v₀ c).mpr hc_ch.adj⟩, ?_⟩
        rw [← hv₀_idx, treeEdgeTourContains_spec hT hc_ch.adj w]
        exact ⟨u, hu_sec, (firstVertOf_vertOfFirstIdx G hwf).symm⟩

/-- Computing `isTreeBool G` uses space `O(log |G|)`. -/
theorem isTreeBool_inSpace :
    ComputableInSpace isTreeBool encGraph encBool fun G => Nat.log2 (encGraph G).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  let S₁ : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  let S₂ : ℕ × (ℕ × Graph) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  have hlogP₁ : (fun p : ℕ × Graph => Nat.log2 (encPair encNat encGraph p).length) ≼ S₁ :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S₁]; omega⟩
  have hlogP₂ : (fun q : ℕ × (ℕ × Graph) =>
      Nat.log2 (encPair encNat (encPair encNat encGraph) q).length) ≼ S₂ :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat (encPair encNat encGraph) q
      have h2 := log2_encPair_le encNat encGraph q.2
      dsimp only [S₁, S₂] at h1 h2 ⊢; omega⟩
  have hL₁ : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length)
      (encPair encNat encGraph) encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP₁
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S₁]; nlinarith⟩
  have hw₁ : ComputableInSpace (fun p : ℕ × Graph => p.1) (encPair encNat encGraph) encNat S₁ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP₁
      ⟨1, fun _ => by dsimp only [S₁]; omega⟩
  have hfirstC : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => graphIsFirstVert q.2.2 q.1)
      (encPair encNat (encPair encNat encGraph)) encBool S₂ :=
    (graphIsFirstVert_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × Graph) => (q.1, q.2.2))
      (S := fun p => 2 * S₁ p + 4)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun _ => by dsimp only [S₁]; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S₁]; omega)).weaken
      ⟨4, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hadj0C : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => graphAdjIdx q.2.2 0 q.1)
      (encPair encNat (encPair encNat encGraph)) encBool S₂ :=
    (graphAdjIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × Graph) => ((0, q.1), q.2.2))
      (S := fun p => 2 * S₁ p + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair (ComputableInLogSpace.const 0) (ComputableInLogSpace.fst _ _))
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by
        have h0 : (encNat 0).length = 0 := rfl
        dsimp only [S₁]; simp only [length_encPair, h0]; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S₁]; omega)).weaken
      ⟨6, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have htour : ComputableInSpace
      (fun q : ℕ × (ℕ × Graph) => treeEdgeTourContains q.2.2 0 q.1 q.2.1)
      (encPair encNat (encPair encNat encGraph)) encBool S₂ :=
    (treeEdgeTourContains_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × Graph) => (((0, q.1), q.2.1), q.2.2))
      (S := fun p => 2 * S₁ p + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (ComputableInLogSpace.const 0) (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨6, fun q => by
        have h0 : (encNat 0).length = 0 := rfl
        dsimp only [S₁]; simp only [length_encPair, h0]; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S₁]; omega)).weaken
      ⟨8, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hanyC : ComputableInSpace
      (fun p : ℕ × Graph =>
        (List.range p.2.vertices.length).any fun c =>
          graphIsFirstVert p.2 c && graphAdjIdx p.2 0 c && treeEdgeTourContains p.2 0 c p.1)
      (encPair encNat encGraph) encBool S₁ :=
    (ComputableInSpace.anyWith hL₁ (budget_and (budget_and hfirstC hadj0C) htour)).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S₁]; omega⟩
  have hbadW : ComputableInSpace
      (fun p : ℕ × Graph =>
        graphIsFirstVert p.2 p.1 && decide (p.1 ≠ 0) &&
          !(List.range p.2.vertices.length).any fun c =>
            graphIsFirstVert p.2 c && graphAdjIdx p.2 0 c && treeEdgeTourContains p.2 0 c p.1)
      (encPair encNat encGraph) encBool S₁ :=
    budget_and
      (budget_and graphIsFirstVert_inSpace
        ((budget_not (budget_natEq hw₁ (budget_const 0))).of_enc_eq fun p => by
          by_cases h : p.1 = 0 <;> simp [h]))
      (budget_not hanyC)
  have hallW : ComputableInSpace
      (fun G : Graph =>
        !(List.range G.vertices.length).any fun w =>
          graphIsFirstVert G w && decide (w ≠ 0) &&
            !(List.range G.vertices.length).any fun c =>
              graphIsFirstVert G c && graphAdjIdx G 0 c && treeEdgeTourContains G 0 c w)
      encGraph encBool fun G => Nat.log2 (encGraph G).length :=
    budget_not ((ComputableInSpace.anyWith graphVertsLen_inSpace hbadW).weaken
      ⟨2, fun _ => by dsimp only; omega⟩)
  refine (budget_ite (budget_natEq numFirstVerts_inSpace (budget_const 0)) (budget_const false)
    (budget_ite (budget_natEq numFirstVerts_inSpace (budget_const 1)) (budget_const true)
      (budget_and (budget_natEq (budget_natSucc numEdges_inSpace) numFirstVerts_inSpace)
        hallW))).of_enc_eq fun G => ?_
  unfold isTreeBool
  by_cases h0 : numFirstVerts G = 0 <;> by_cases h1 : numFirstVerts G = 1 <;> simp [h0, h1]

/-! ### Part 2: Quadratic Prime Bound and CRT Completeness -/

/-- Explicit quadratic prime modulus bound `P(n) = 4 n (3 (n + 2) + 5) + 160000` ensuring
`C_r(a) < primorial (P(n))` for every `n`-vertex labelled tree with rank-compressed prime labels
and every evaluation point `0 ≤ a ≤ n`. -/
@[expose]
def treePrimeBound (n : ℕ) : ℕ :=
  4 * (n * (3 * (n + 2) + 5)) + 160000

private theorem treePrimeBound_strictMono : StrictMono treePrimeBound := by
  intro a b hab
  unfold treePrimeBound
  have h1 : a * (3 * (a + 2) + 5) < b * (3 * (b + 2) + 5) := by nlinarith
  omega

private theorem eval_labelledTreePolyInt_lt_primorial {G : Graph} (cs : List ℕ)
    (hT : G.induced.IsTree) (r : {x // x ∈ G.vertices}) {a : ℕ} (ha : a ≤ numFirstVerts G) :
    0 ≤ (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) r).eval (a : ℤ) ∧
    (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) r).eval (a : ℤ) <
      (primorial (treePrimeBound (numFirstVerts G)) : ℤ) := by
  set n := numFirstVerts G
  have hsub_eq : subtreeCard hT r r = n := by
    rw [subtreeCard_eq_ncard]
    have hsec : hT.sector r r = Set.univ := by ext x; simp
    rw [hsec, Set.ncard_univ, ← numFirstVerts_eq_card G]
  have hrk_le : ∀ u : {x // x ∈ G.vertices}, colorRankIdx G cs (firstVertOf G u) ≤ n := fun u => by
    have h1 := colorRankIdx_lt_numDistinctColors G cs u
    have h2 : numDistinctColors G cs ≤ n := by
      classical
      rw [numDistinctColors_eq_card]
      have hsub : colorImageFinset G cs ⊆
          (Finset.univ : Finset {x // x ∈ G.vertices}).image (fun v => colorOf G cs v.1) := by
        intro c hc
        obtain ⟨v, hv⟩ := (mem_colorImageFinset_iff G cs c).mp hc
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← numFirstVerts_eq_card G] at hcard
      exact hcard
    omega
  have hB : ∀ u : {x // x ∈ G.vertices},
      Nat.nth Nat.Prime (colorRankIdx G cs (firstVertOf G u)) ≤ 16 * (n + 2) ^ 2 := fun u => by
    have h1 := nth_prime_le_poly (colorRankIdx G cs (firstVertOf G u))
    have h2 := hrk_le u
    have hsq : (colorRankIdx G cs (firstVertOf G u) + 2) ^ 2 ≤ (n + 2) ^ 2 := by nlinarith
    omega
  obtain ⟨hnn, hle⟩ := eval_labelledTreePolyInt_bounds hT r
    (fun w => colorRankIdx G cs (firstVertOf G w)) hB (Nat.cast_nonneg a) r
  refine ⟨hnn, lt_of_le_of_lt hle ?_⟩
  rw [hsub_eq]
  have hbase : ((a : ℤ) + 1) * ((16 * (n + 2) ^ 2 : ℕ) + 2 : ℤ) ≤
      (2 ^ (3 * (n + 2) + 5) : ℕ) := by
    suffices hN : (a + 1) * (16 * (n + 2) ^ 2 + 2) ≤ 2 ^ (3 * (n + 2) + 5) by exact_mod_cast hN
    set k := n + 2
    have hk2 : 2 ≤ k := by dsimp only [k]; omega
    have hk : k < 2 ^ k := Nat.lt_two_pow_self
    have ha1 : a + 1 ≤ 2 ^ k := by omega
    have hksq : k ^ 2 ≤ 2 ^ (2 * k) := by
      rw [sq, two_mul, pow_add]; exact Nat.mul_le_mul hk.le hk.le
    have h18 : 16 * k ^ 2 + 2 ≤ 32 * 2 ^ (2 * k) := by
      have hk4 : 4 ≤ k ^ 2 := by nlinarith
      nlinarith
    have hprod : (a + 1) * (16 * k ^ 2 + 2) ≤ 2 ^ k * (32 * 2 ^ (2 * k)) :=
      Nat.mul_le_mul ha1 h18
    have hrhs : 2 ^ k * (32 * 2 ^ (2 * k)) = 2 ^ (3 * k + 5) := by
      have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
      rw [h32, ← pow_add, ← pow_add]; congr 1; omega
    exact hprod.trans hrhs.le
  have hpow : (((a : ℤ) + 1) * ((16 * (n + 2) ^ 2 : ℕ) + 2 : ℤ)) ^ n ≤
      (2 ^ (n * (3 * (n + 2) + 5)) : ℕ) := by
    have h1 : (((a : ℤ) + 1) * ((16 * (n + 2) ^ 2 : ℕ) + 2 : ℤ)) ^ n ≤
        ((2 ^ (3 * (n + 2) + 5) : ℕ) : ℤ) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    refine h1.trans (le_of_eq ?_)
    rw [← Nat.cast_pow, ← pow_mul, Nat.mul_comm]
  have hprim : 2 ^ (n * (3 * (n + 2) + 5)) < primorial (treePrimeBound n) := by
    unfold treePrimeBound
    exact two_pow_lt_primorial (n * (3 * (n + 2) + 5))
  have hprimZ : ((2 ^ (n * (3 * (n + 2) + 5)) : ℕ) : ℤ) < (primorial (treePrimeBound n) : ℤ) :=
    Nat.cast_lt.mpr hprim
  exact lt_of_le_of_lt hpow hprimZ

/-! ### Part 3: Rooted Colored Tree Canonization in Deterministic Logarithmic Space -/

/-- Single modular residue entry `(a, p)` (encoded as `idx = a * (P + 1) + p`) of the rooted
colored tree polynomial `treePolyFormula G cs r a` modulo `p`. -/
@[expose]
def rootedTreeResidueAt (G : Graph) (cs : List ℕ) (r idx : ℕ) : ℕ :=
  let P1 := treePrimeBound (numFirstVerts G) + 1
  let a := idx / P1
  let p := idx % P1
  if r < G.vertices.length ∧ a ≤ G.vertices.length ∧ PrimeSearch.isPrime p then
    evalFormulaMod p (treePolyFormula G cs r a)
  else 0

/-- Full flat table of modular residues `C_{T,r}(a) mod p` for `0 ≤ a ≤ n` and
`0 ≤ p ≤ treePrimeBound n` (returning `[]` when `r ≥ G.vertices.length`). -/
@[expose]
def rootedColoredTreeResidues (G : Graph) (cs : List ℕ) (r : ℕ) : List ℕ :=
  if r < G.vertices.length then
    let n := numFirstVerts G
    let P1 := treePrimeBound n + 1
    (List.range ((n + 1) * P1)).map (rootedTreeResidueAt G cs r)
  else []

/-- **Rooted colored tree canonical code**: the pair `(sortedDistinctColors G cs,
rootedColoredTreeResidues G cs r)` encoded as a bitstring. -/
@[expose]
def rootedColoredTreeCanon (G : Graph) (cs : List ℕ) (r : ℕ) : List Bool :=
  encPair (encList encNat) (encList encNat)
    (sortedDistinctColors G cs, rootedColoredTreeResidues G cs r)

/-- Streaming `rootedColoredTreeResidues G cs r` is computable in deterministic logarithmic
space. -/
theorem rootedColoredTreeResidues_computableInLogSpace :
    ComputableInLogSpace
      (fun p : ℕ × (Graph × List ℕ) => rootedColoredTreeResidues p.2.1 p.2.2 p.1)
      (encPair encNat encColoredGraph) (encList encNat) := by
  let encP := encPair encNat encColoredGraph
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogG (c : Graph × List ℕ) :
      Nat.log2 (encGraph c.1).length ≤ Nat.log2 (encColoredGraph c).length :=
    nat_log2_mono (by simp [encColoredGraph]; omega)
  have hLC : ComputableInSpace (fun c : Graph × List ℕ => c.1.vertices.length)
      encColoredGraph encNat fun c => Nat.log2 (encColoredGraph c).length :=
    (graphVertsLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.fst encGraph (encList encNat))).inSpace_of_length_log
      ⟨cv, fun c => by have := hcv c.1; have := hlogG c; nlinarith⟩
  let P : ℕ × (Graph × List ℕ) → Bool := fun p => decide (p.1 < p.2.1.vertices.length)
  have hP : ComputableInLogSpace P encP encBool := natLt_bound_computableInLogSpace hLC
  let SubP := {p : ℕ × (Graph × List ℕ) // P p = true}
  let encSubP : SubP ↪ List Bool := (Function.Embedding.subtype (fun p => P p = true)).trans encP
  have hlogG_subP (x : SubP) :
      Nat.log2 (encGraph x.1.2.1).length ≤ Nat.log2 (encSubP x).length :=
    (hlogG x.1.2).trans (nat_log2_mono (by
      change (encColoredGraph x.1.2).length ≤ (encP x.1).length
      simp only [encP, length_encPair]; omega))
  have hlogCol_subP (x : SubP) :
      Nat.log2 (encColoredGraph x.1.2).length ≤ Nat.log2 (encSubP x).length :=
    nat_log2_mono (by
      change (encColoredGraph x.1.2).length ≤ (encP x.1).length
      simp only [encP, length_encPair]; omega)
  obtain ⟨cn, hcn⟩ := numFirstVerts_inSpace.length_le
  have hnSub : ComputableInSpace (fun x : SubP => numFirstVerts x.1.2.1)
      encSubP encNat fun x => Nat.log2 (encSubP x).length :=
    (numFirstVerts_inSpace.computableInLogSpace.comp'
      ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
        ((ComputableInLogSpace.snd encNat encColoredGraph).restrict _))).inSpace_of_length_log
      ⟨cn, fun x => by
        have := hcn x.1.2.1; have h2 := hlogG_subP x
        dsimp only [encSubP, encP, Function.comp_apply] at h2 ⊢; nlinarith⟩
  have hP1Sub : ComputableInSpace (fun x : SubP => treePrimeBound (numFirstVerts x.1.2.1) + 1)
      encSubP encNat fun x => Nat.log2 (encSubP x).length :=
    budget_natSucc (budget_natAdd
      (budget_natMul (budget_const 4)
        (budget_natMul hnSub
          (budget_natAdd (budget_natMul (budget_const 3) (budget_natAdd hnSub (budget_const 2)))
            (budget_const 5))))
      (budget_const 160000))
  have hmSub : ComputableInSpace
      (fun x : SubP => (numFirstVerts x.1.2.1 + 1) * (treePrimeBound (numFirstVerts x.1.2.1) + 1))
      encSubP encNat fun x => Nat.log2 (encSubP x).length :=
    budget_natMul (budget_natSucc hnSub) hP1Sub
  -- On `SubQ := {q : ℕ × SubP // q.1 < mSub q.2}`, both `a` and `p` have `O(log |q|)` bits!
  let Q : ℕ × SubP → Bool := fun q =>
    decide (q.1 < (numFirstVerts q.2.1.2.1 + 1) * (treePrimeBound (numFirstVerts q.2.1.2.1) + 1))
  have hQ : ComputableInLogSpace Q (encPair encNat encSubP) encBool :=
    natLt_bound_computableInLogSpace hmSub
  let SubQ := {q : ℕ × SubP // Q q = true}
  let encSubQ : SubQ ↪ List Bool :=
    (Function.Embedding.subtype (fun q => Q q = true)).trans (encPair encNat encSubP)
  have hlogSubP_Q (y : SubQ) :
      Nat.log2 (encSubP y.1.2).length ≤ Nat.log2 (encSubQ y).length :=
    nat_log2_mono (by
      change (encSubP y.1.2).length ≤ (encPair encNat encSubP y.1).length
      simp only [length_encPair]; omega)
  obtain ⟨cm, hcm⟩ := hmSub.length_le
  have hidxQ : ComputableInSpace (fun y : SubQ => y.1.1) encSubQ encNat
      fun y => Nat.log2 (encSubQ y).length :=
    ((ComputableInLogSpace.fst encNat encSubP).restrict _).inSpace_of_length_log
      ⟨cm, fun y => by
        have h1 : (encNat y.1.1).length ≤ (encNat
            ((numFirstVerts y.1.2.1.2.1 + 1) *
              (treePrimeBound (numFirstVerts y.1.2.1.2.1) + 1))).length :=
          length_encNat_mono (of_decide_eq_true y.2).le
        have h2 := hcm y.1.2
        have h3 := hlogSubP_Q y
        dsimp only [encSubQ, Function.comp_apply] at h3 ⊢
        nlinarith⟩
  obtain ⟨cp1, hcp1⟩ := hP1Sub.length_le
  have hP1Q : ComputableInSpace (fun y : SubQ => treePrimeBound (numFirstVerts y.1.2.1.2.1) + 1)
      encSubQ encNat fun y => Nat.log2 (encSubQ y).length :=
    (hP1Sub.computableInLogSpace.comp'
      ((ComputableInLogSpace.snd encNat encSubP).restrict _)).inSpace_of_length_log
      ⟨cp1, fun y => by
        have := hcp1 y.1.2; have h3 := hlogSubP_Q y
        dsimp only [encSubQ, Function.comp_apply] at h3 ⊢; nlinarith⟩
  have hLQ : ComputableInSpace (fun y : SubQ => y.1.2.1.2.1.vertices.length)
      encSubQ encNat fun y => Nat.log2 (encSubQ y).length :=
    (hLC.computableInLogSpace.comp'
      (((ComputableInLogSpace.snd encNat encColoredGraph).restrict _).comp'
        ((ComputableInLogSpace.snd encNat encSubP).restrict _))).inSpace_of_length_log
      ⟨cv, fun y => by
        have := hcv y.1.2.1.2.1; have h2 := hlogG_subP y.1.2; have h3 := hlogSubP_Q y
        dsimp only [encSubQ, Function.comp_apply] at h3 ⊢; nlinarith⟩
  have haQ := budget_natDiv hidxQ hP1Q
  have hpQ := budget_natMod hidxQ hP1Q
  have hprimeQ := budget_comp_linear PrimeSearch.isPrime_inSpace hpQ
  -- Compose `formulaEvalMod_inSpace` with `treePolyFormula_guarded_computableInLogSpace`!
  let mkPair : SubQ → ℕ × List FormulaNode := fun y =>
    let P1 := treePrimeBound (numFirstVerts y.1.2.1.2.1) + 1
    let a := y.1.1 / P1
    let p := y.1.1 % P1
    (p, if y.1.2.1.1 < y.1.2.1.2.1.vertices.length ∧ a ≤ y.1.2.1.2.1.vertices.length then
      treePolyFormula y.1.2.1.2.1 y.1.2.1.2.2 y.1.2.1.1 a else [])
  have hmkPair : ComputableInLogSpace mkPair encSubQ (encPair encNat encFormula) :=
    ComputableInLogSpace.pair hpQ.computableInLogSpace
      (treePolyFormula_guarded_computableInLogSpace.comp'
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair
            (((ComputableInLogSpace.fst encNat encColoredGraph).restrict _).comp'
              ((ComputableInLogSpace.snd encNat encSubP).restrict _))
            haQ.computableInLogSpace)
          (((ComputableInLogSpace.snd encNat encColoredGraph).restrict _).comp'
            ((ComputableInLogSpace.snd encNat encSubP).restrict _))))
  obtain ⟨cp, hcp⟩ := hpQ.length_le
  obtain ⟨cf, hcf⟩ := log2_enc_length_le_of_logSpace hmkPair
  have hevalQ : ComputableInSpace (fun y : SubQ => evalFormulaMod (mkPair y).1 (mkPair y).2)
      encSubQ encNat fun y => Nat.log2 (encSubQ y).length := by
    refine (formulaEvalMod_inSpace.comp_logSpace hmkPair).weaken ⟨cp + cf + 4, fun y => ?_⟩
    have h1 := hcp y
    have h2 : Nat.log2 (encFormula (mkPair y).2).length ≤
      cf * (Nat.log2 (encSubQ y).length + 1) := by
      have hle : (encFormula (mkPair y).2).length ≤
        (encPair encNat encFormula (mkPair y)).length := by
        simp only [length_encPair]; omega
      have hlog_le : Nat.log2 (encPair encNat encFormula (mkPair y)).length ≤
          (encNat (encPair encNat encFormula (mkPair y)).length).length := by
        have hpos : 0 < (encPair encNat encFormula (mkPair y)).length := by
          simp only [length_encPair]; omega
        have hlt : Nat.log2 (encPair encNat encFormula (mkPair y)).length <
            (encPair encNat encFormula (mkPair y)).length.size := by
          by_contra hge
          have hpow : 2 ^ (encPair encNat encFormula (mkPair y)).length.size ≤
              2 ^ Nat.log2 (encPair encNat encFormula (mkPair y)).length :=
            Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
          have hlt1 := Nat.lt_size_self (encPair encNat encFormula (mkPair y)).length
          have hle2 := Nat.log2_self_le hpos.ne'
          omega
        simp only [encNat_apply, Nat.size_eq_bits_len]; omega
      exact (nat_log2_mono hle).trans (hlog_le.trans (hcf y))
    dsimp only [mkPair] at h2 ⊢
    nlinarith
  have hresSub : ComputableInLogSpace
      ((fun q : ℕ × SubP => rootedTreeResidueAt q.2.1.2.1 q.2.1.2.2 q.2.1.1 q.1) ∘ Subtype.val)
      encSubQ encNat := by
    refine ((budget_ite (budget_and (budget_natLt haQ (budget_natSucc hLQ)) hprimeQ)
      hevalQ (budget_const 0)).of_enc_eq fun y => ?_).computableInLogSpace
    dsimp only [Function.comp_apply, rootedTreeResidueAt, mkPair]
    have hr : y.1.2.1.1 < y.1.2.1.2.1.vertices.length := of_decide_eq_true y.1.2.2
    have hale : (y.1.1 / (treePrimeBound (numFirstVerts y.1.2.1.2.1) + 1) <
        y.1.2.1.2.1.vertices.length + 1) ↔
        (y.1.1 / (treePrimeBound (numFirstVerts y.1.2.1.2.1) + 1) ≤
          y.1.2.1.2.1.vertices.length) := by omega
    by_cases ha : y.1.1 / (treePrimeBound (numFirstVerts y.1.2.1.2.1) + 1) ≤
        y.1.2.1.2.1.vertices.length <;>
      cases hp : PrimeSearch.isPrime (y.1.1 % (treePrimeBound (numFirstVerts y.1.2.1.2.1) + 1)) <;>
      simp [hr, ha, hale]
  have hresG : ComputableInLogSpace
      (fun q : ℕ × SubP =>
        if Q q then rootedTreeResidueAt q.2.1.2.1 q.2.1.2.2 q.2.1.1 q.1 else 0)
      (encPair encNat encSubP) encNat :=
    ComputableInLogSpace.ite_subtype hQ hresSub ((ComputableInLogSpace.const 0).restrict _)
  have htrue : ComputableInLogSpace
      ((fun p : ℕ × (Graph × List ℕ) => rootedColoredTreeResidues p.2.1 p.2.2 p.1) ∘ Subtype.val)
      encSubP (encList encNat) := by
    refine (mapRange_computableInLogSpace hmSub hresG).congr_fun fun x => ?_
    dsimp only [Function.comp_apply]
    unfold rootedColoredTreeResidues
    have hr : x.1.1 < x.1.2.1.vertices.length := of_decide_eq_true x.2
    simp only [hr, ↓reduceIte]
    refine List.map_congr_left fun k hk => ?_
    have hQt : Q (k, x) = true := decide_eq_true (List.mem_range.mp hk)
    simp [hQt]
  refine (ComputableInLogSpace.ite_subtype hP htrue
    ((ComputableInLogSpace.const []).restrict _)).congr_fun fun p => ?_
  unfold rootedColoredTreeResidues
  by_cases hr : p.1 < p.2.1.vertices.length <;> simp [P, hr]

/-- Computing `rootedColoredTreeCanon G cs r` is computable in deterministic logarithmic space. -/
theorem rootedColoredTreeCanon_computableInLogSpace :
    ComputableInLogSpace
      (fun p : ℕ × (Graph × List ℕ) => rootedColoredTreeCanon p.2.1 p.2.2 p.1)
      (encPair encNat encColoredGraph) encBits :=
  (ComputableInLogSpace.pair
    (sortedDistinctColors_computableInLogSpace.comp' (ComputableInLogSpace.snd _ _))
    rootedColoredTreeResidues_computableInLogSpace).encoding_comp

private theorem rootedTreeResidueAt_eq_mod {G : Graph} (cs : List ℕ) (hT : G.induced.IsTree)
    (r : {x // x ∈ G.vertices}) {a p : ℕ} (ha : a ≤ numFirstVerts G)
    (hp_le : p ≤ treePrimeBound (numFirstVerts G)) (hprime : p.Prime) :
    rootedTreeResidueAt G cs (firstVertOf G r)
      (a * (treePrimeBound (numFirstVerts G) + 1) + p) =
      ((labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) r).eval
        (a : ℤ)).toNat % p := by
  set P1 := treePrimeBound (numFirstVerts G) + 1
  have hplt : p < P1 := by omega
  have hP1pos : 0 < P1 := by omega
  have hdiv : (a * P1 + p) / P1 = a := by
    rw [Nat.mul_comm a P1, Nat.mul_add_div hP1pos, Nat.div_eq_of_lt hplt, Nat.add_zero]
  have hmod : (a * P1 + p) % P1 = p := by
    rw [Nat.mul_comm a P1, Nat.mul_add_mod, Nat.mod_eq_of_lt hplt]
  have hr_lt : firstVertOf G r < G.vertices.length := firstVertOf_lt G r
  have ha_le : a ≤ G.vertices.length := ha.trans (numFirstVerts_le_length G)
  have hvalid : IsValidPreorderFormula (treePolyFormula G cs (firstVertOf G r) a) :=
    isValidPreorderFormula_treePolyFormula cs hT r a
  have hFb : isValidPreorderFormulaBool (treePolyFormula G cs (firstVertOf G r) a) = true :=
    (isValidPreorderFormulaBool_eq_true_iff _).mpr hvalid
  have : NeZero p := ⟨hprime.ne_zero⟩
  unfold rootedTreeResidueAt
  dsimp only
  rw [hdiv, hmod]
  simp only [hr_lt, ha_le, PrimeSearch.isPrime_eq, hprime, decide_true, and_self, ↓reduceIte,
    evalFormulaMod_eq, hprime.pos, hFb]
  rw [← evalFormula_cast_zmod _ p, evalFormula_treePolyFormula cs hT r a]
  have hnn := (eval_labelledTreePolyInt_lt_primorial cs hT r ha).1
  have hcast :
      ((labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) r).eval
        (a : ℤ)) =
      (((labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) r).eval
        (a : ℤ)).toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
  conv_lhs => rw [hcast]
  rw [Int.cast_natCast, ZMod.val_natCast]

/-- **Complete invariant for rooted labelled trees (§3–§4, Lemma 5)**: two finite rooted
vertex-colored trees have equal `rootedColoredTreeCanon` bitstrings if and only if they admit a
root- and color-preserving graph isomorphism. -/
theorem rootedColoredTreeCanon_completeInvariant {G₁ G₂ : Graph} {cs₁ cs₂ : List ℕ}
    (hT₁ : G₁.induced.IsTree) (hT₂ : G₂.induced.IsTree)
    (r₁ : {x // x ∈ G₁.vertices}) (r₂ : {x // x ∈ G₂.vertices}) :
    rootedColoredTreeCanon G₁ cs₁ (firstVertOf G₁ r₁) =
      rootedColoredTreeCanon G₂ cs₂ (firstVertOf G₂ r₂) ↔
      ∃ φ : G₁.induced ≃g G₂.induced, φ r₁ = r₂ ∧
        ∀ v, colorOf G₂ cs₂ (φ v).1 = colorOf G₁ cs₁ v.1 := by
  constructor
  · intro hcan
    have hpair := (encPair (encList encNat) (encList encNat)).injective hcan
    have hpal : sortedDistinctColors G₁ cs₁ = sortedDistinctColors G₂ cs₂ :=
      congrArg Prod.fst hpair
    have hres : rootedColoredTreeResidues G₁ cs₁ (firstVertOf G₁ r₁) =
        rootedColoredTreeResidues G₂ cs₂ (firstVertOf G₂ r₂) := congrArg Prod.snd hpair
    have hlen := congrArg List.length hres
    simp only [rootedColoredTreeResidues, firstVertOf_lt G₁ r₁, firstVertOf_lt G₂ r₂, ↓reduceIte,
      List.length_map, List.length_range] at hlen
    have hn_eq : numFirstVerts G₁ = numFirstVerts G₂ := by
      rcases lt_trichotomy (numFirstVerts G₁) (numFirstVerts G₂) with hlt | heq | hgt
      · have hp := treePrimeBound_strictMono hlt
        have : (numFirstVerts G₁ + 1) * (treePrimeBound (numFirstVerts G₁) + 1) <
            (numFirstVerts G₂ + 1) * (treePrimeBound (numFirstVerts G₂) + 1) :=
          Nat.mul_lt_mul'' (by omega) (by omega)
        omega
      · exact heq
      · have hp := treePrimeBound_strictMono hgt
        have : (numFirstVerts G₂ + 1) * (treePrimeBound (numFirstVerts G₂) + 1) <
            (numFirstVerts G₁ + 1) * (treePrimeBound (numFirstVerts G₁) + 1) :=
          Nat.mul_lt_mul'' (by omega) (by omega)
        omega
    set n := numFirstVerts G₁
    set P := treePrimeBound n
    have hdeg₁ :
        (labelledTreePolyInt hT₁ r₁
          (fun w => colorRankIdx G₁ cs₁ (firstVertOf G₁ w)) r₁).natDegree ≤ n := by
      rw [(labelledTreePolyInt_spec hT₁ r₁ _ r₁).1, subtreeCard_eq_ncard]
      have hsec : hT₁.sector r₁ r₁ = Set.univ := by ext x; simp
      rw [hsec, Set.ncard_univ, ← numFirstVerts_eq_card G₁]
    have hdeg₂ :
        (labelledTreePolyInt hT₂ r₂
          (fun w => colorRankIdx G₂ cs₂ (firstVertOf G₂ w)) r₂).natDegree ≤ n := by
      rw [(labelledTreePolyInt_spec hT₂ r₂ _ r₂).1, subtreeCard_eq_ncard]
      have hsec : hT₂.sector r₂ r₂ = Set.univ := by ext x; simp
      rw [hsec, Set.ncard_univ, ← numFirstVerts_eq_card G₂, ← hn_eq]
    have hpoly : labelledTreePolyInt hT₁ r₁ (fun w => colorRankIdx G₁ cs₁ (firstVertOf G₁ w)) r₁ =
        labelledTreePolyInt hT₂ r₂ (fun w => colorRankIdx G₂ cs₂ (firstVertOf G₂ w)) r₂ := by
      refine poly_eq_of_eval_mod_primes_eq hdeg₁ hdeg₂
        (fun a ha => eval_labelledTreePolyInt_lt_primorial cs₁ hT₁ r₁ ha)
        (fun a ha => by
          have h := eval_labelledTreePolyInt_lt_primorial cs₂ hT₂ r₂ (hn_eq ▸ ha)
          rwa [← hn_eq] at h)
        fun a ha p hp hprime => ?_
      let idx := a * (P + 1) + p
      have hidx_lt : idx < (n + 1) * (P + 1) := by
        have : (a + 1) * (P + 1) ≤ (n + 1) * (P + 1) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [idx]; nlinarith
      have hget : (rootedColoredTreeResidues G₁ cs₁ (firstVertOf G₁ r₁))[idx]'(by
            simp only [rootedColoredTreeResidues, firstVertOf_lt G₁ r₁, ↓reduceIte,
              List.length_map, List.length_range]; exact hidx_lt) =
          (rootedColoredTreeResidues G₂ cs₂ (firstVertOf G₂ r₂))[idx]'(by
            simp only [rootedColoredTreeResidues, firstVertOf_lt G₂ r₂, ↓reduceIte,
              List.length_map, List.length_range, ← hn_eq]; exact hidx_lt) := by
        grind
      simp only [rootedColoredTreeResidues, firstVertOf_lt G₁ r₁, firstVertOf_lt G₂ r₂, ↓reduceIte,
        List.getElem_map, List.getElem_range] at hget
      rw [rootedTreeResidueAt_eq_mod cs₁ hT₁ r₁ ha hp hprime] at hget
      have hget2 : rootedTreeResidueAt G₂ cs₂ (firstVertOf G₂ r₂) idx =
          ((labelledTreePolyInt hT₂ r₂ (fun w => colorRankIdx G₂ cs₂ (firstVertOf G₂ w)) r₂).eval
            (a : ℤ)).toNat % p := by
        simpa [idx, P, n, hn_eq] using
          rootedTreeResidueAt_eq_mod cs₂ hT₂ r₂ (hn_eq ▸ ha) (hn_eq ▸ hp) hprime
      exact hget.trans hget2
    obtain ⟨φ, hroot, hrk⟩ :=
      (labelledTreePolyInt_eq_iff_iso hT₁ hT₂ r₁ r₂ _ _).mp hpoly
    exact ⟨φ, hroot, fun v =>
      ((colorOf_eq_iff_rank_eq_of_sortedDistinctColors_eq hpal v (φ v)).mpr (hrk v).symm).symm⟩
  · rintro ⟨φ, hroot, hcol⟩
    have hpal : sortedDistinctColors G₁ cs₁ = sortedDistinctColors G₂ cs₂ :=
      sortedDistinctColors_eq_of_color_preserving_equiv φ.toEquiv hcol
    have hn_eq : numFirstVerts G₁ = numFirstVerts G₂ := by
      rw [numFirstVerts_eq_card, numFirstVerts_eq_card]
      exact Nat.card_congr φ.toEquiv
    have hrk : ∀ v, colorRankIdx G₂ cs₂ (firstVertOf G₂ (φ v)) =
        colorRankIdx G₁ cs₁ (firstVertOf G₁ v) := fun v =>
      ((colorOf_eq_iff_rank_eq_of_sortedDistinctColors_eq hpal v (φ v)).mp (hcol v).symm).symm
    have hpoly : labelledTreePolyInt hT₁ r₁ (fun w => colorRankIdx G₁ cs₁ (firstVertOf G₁ w)) r₁ =
        labelledTreePolyInt hT₂ r₂ (fun w => colorRankIdx G₂ cs₂ (firstVertOf G₂ w)) r₂ :=
      (labelledTreePolyInt_eq_iff_iso hT₁ hT₂ r₁ r₂ _ _).mpr ⟨φ, hroot, hrk⟩
    unfold rootedColoredTreeCanon
    congr 1
    refine Prod.ext hpal ?_
    unfold rootedColoredTreeResidues
    simp only [firstVertOf_lt G₁ r₁, firstVertOf_lt G₂ r₂, ↓reduceIte, hn_eq]
    refine List.map_congr_left fun idx hidx => ?_
    have hidx_lt := List.mem_range.mp hidx
    set n := numFirstVerts G₂
    set P1 := treePrimeBound n + 1
    have hP1pos : 0 < P1 := Nat.succ_pos _
    have ha_le : idx / P1 ≤ n := by
      have : idx / P1 < n + 1 := (Nat.div_lt_iff_lt_mul hP1pos).mpr hidx_lt
      omega
    have hp_le : idx % P1 ≤ treePrimeBound n := by
      have : idx % P1 < P1 := Nat.mod_lt _ hP1pos
      omega
    have hidx_eq : idx = (idx / P1) * P1 + idx % P1 := by
      have := Nat.div_add_mod idx P1
      rw [Nat.mul_comm] at this; exact this.symm
    by_cases hprime : (idx % P1).Prime
    · have h1 := rootedTreeResidueAt_eq_mod cs₁ hT₁ r₁ (hn_eq ▸ ha_le) (hn_eq ▸ hp_le) hprime
      have h2 := rootedTreeResidueAt_eq_mod cs₂ hT₂ r₂ ha_le hp_le hprime
      have hidx1 : (idx / P1) * (treePrimeBound (numFirstVerts G₁) + 1) + idx % P1 = idx := by
        simpa [P1, n, hn_eq] using hidx_eq.symm
      rw [hidx1] at h1
      have hidx2 : (idx / P1) * (treePrimeBound (numFirstVerts G₂) + 1) + idx % P1 = idx := by
        simpa [P1, n] using hidx_eq.symm
      rw [hidx2] at h2
      rw [h1, h2, hpoly]
    · unfold rootedTreeResidueAt
      have hnp : ¬(idx % (treePrimeBound n + 1)).Prime := hprime
      simp only [hn_eq, show numFirstVerts G₂ = n from rfl, PrimeSearch.isPrime_eq,
        decide_eq_true_eq, hnp, and_false, ↓reduceIte]

/-! ### Part 4: Unrooted Colored Trees and Theorem 2 (`thm:Lindell`, `main.tex:395-402`) -/

/-- Candidate root canonical bitstring for index `r`: uses `r` when `graphIsFirstVert G r`, and
falls back to index `0` otherwise so the candidate set equals the exact set of distinct vertices. -/
@[expose]
def coloredTreeRootCand (G : Graph) (cs : List ℕ) (r : ℕ) : List Bool :=
  if graphIsFirstVert G r then rootedColoredTreeCanon G cs r
  else rootedColoredTreeCanon G cs 0

/-- **Unrooted labelled tree canonical code (§4)**: lexicographically minimum rooted canonical code
across all vertices of `G`. -/
@[expose]
def coloredTreeCanon (G : Graph) (cs : List ℕ) : List Bool :=
  if G.vertices.length = 0 then []
  else coloredTreeRootCand G cs
    (lexMinIdx (fun p : ℕ × (Graph × List ℕ) => coloredTreeRootCand p.2.1 p.2.2 p.1)
      (fun c => c.1.vertices.length) (G, cs))

/-- Computing `coloredTreeCanon G cs` is computable in deterministic logarithmic space. -/
theorem coloredTreeCanon_computableInLogSpace :
    ComputableInLogSpace (fun c : Graph × List ℕ => coloredTreeCanon c.1 c.2)
      encColoredGraph encBits := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogG (c : Graph × List ℕ) :
      Nat.log2 (encGraph c.1).length ≤ Nat.log2 (encColoredGraph c).length :=
    nat_log2_mono (by simp [encColoredGraph]; omega)
  have hLC : ComputableInSpace (fun c : Graph × List ℕ => c.1.vertices.length)
      encColoredGraph encNat fun c => Nat.log2 (encColoredGraph c).length :=
    (graphVertsLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.fst encGraph (encList encNat))).inSpace_of_length_log
      ⟨cv, fun c => by have := hcv c.1; have := hlogG c; nlinarith⟩
  have hfirst : ComputableInLogSpace
      (fun p : ℕ × (Graph × List ℕ) => graphIsFirstVert p.2.1 p.1)
      (encPair encNat encColoredGraph) encBool := by
    let P : ℕ × (Graph × List ℕ) → Bool := fun p => decide (p.1 < p.2.1.vertices.length)
    have hP : ComputableInLogSpace P (encPair encNat encColoredGraph) encBool :=
      natLt_bound_computableInLogSpace hLC
    have hctx : ComputableInSpace
        (fun p : ℕ × (Graph × List ℕ) => graphIsFirstVert p.2.1 p.1)
        (encPair encNat encColoredGraph) encBool
        fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length :=
      (graphIsFirstVert_inSpace.comp_logSpace_context
        (f := fun p : ℕ × (Graph × List ℕ) => (p.1, p.2.1))
        (S := fun c => Nat.log2 (encColoredGraph c).length)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
            (ComputableInLogSpace.snd _ _)))
        ⟨1, fun p => by have := hlogG p.2; dsimp only; omega⟩
        (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only; omega⟩
    have htrue := (inSpace_restrict_of_encNat_le hLC hctx (pred := fun p => P p = true)
      fun p hp => length_encNat_mono (of_decide_eq_true hp).le).computableInLogSpace
    refine (ComputableInLogSpace.ite_subtype hP htrue
      ((ComputableInLogSpace.const false).restrict _)).congr_fun fun p => ?_
    by_cases h : p.1 < p.2.1.vertices.length
    · simp [P, h]
    · have hf : graphIsFirstVert p.2.1 p.1 = false :=
        Bool.eq_false_iff.mpr fun ht => h ((graphIsFirstVert_eq_true_iff _ _).mp ht).1
      simp [P, h, hf]
  have hcand : ComputableInLogSpace
      (fun p : ℕ × (Graph × List ℕ) => coloredTreeRootCand p.2.1 p.2.2 p.1)
      (encPair encNat encColoredGraph) encBits :=
    (ComputableInLogSpace.ite_subtype hfirst
      (rootedColoredTreeCanon_computableInLogSpace.restrict _)
      ((rootedColoredTreeCanon_computableInLogSpace.comp'
        (ComputableInLogSpace.pair (ComputableInLogSpace.const 0)
          (ComputableInLogSpace.snd _ _))).restrict _)).congr_fun fun _ => rfl
  have hmin := lexMinBits_computableInLogSpace hLC hcand
  have hne0 : ComputableInLogSpace (fun c : Graph × List ℕ => decide (c.1.vertices.length = 0))
      encColoredGraph encBool :=
    (budget_natEq hLC (budget_const 0)).computableInLogSpace
  refine (ComputableInLogSpace.ite_subtype hne0
    ((ComputableInLogSpace.const ([] : List Bool)).restrict _)
    (hmin.restrict _)).congr_fun fun c => ?_
  unfold coloredTreeCanon
  by_cases h : c.1.vertices.length = 0 <;> simp [h]

/-- **Complete invariant for unrooted labelled trees (§4)**: two finite vertex-colored trees have
equal `coloredTreeCanon` bitstrings if and only if they are color-preserving isomorphic. -/
theorem coloredTreeCanon_completeInvariant {G₁ G₂ : Graph} {cs₁ cs₂ : List ℕ}
    (hT₁ : G₁.induced.IsTree) (hT₂ : G₂.induced.IsTree) :
    coloredTreeCanon G₁ cs₁ = coloredTreeCanon G₂ cs₂ ↔
      ∃ φ : G₁.induced ≃g G₂.induced,
        ∀ v, colorOf G₂ cs₂ (φ v).1 = colorOf G₁ cs₁ v.1 := by
  obtain ⟨v₁⟩ := hT₁.connected.nonempty
  obtain ⟨v₂⟩ := hT₂.connected.nonempty
  have hL1 : 0 < G₁.vertices.length := lt_of_le_of_lt (Nat.zero_le _) (firstVertOf_lt G₁ v₁)
  have hL2 : 0 < G₂.vertices.length := lt_of_le_of_lt (Nat.zero_le _) (firstVertOf_lt G₂ v₂)
  have h0_1 : graphIsFirstVert G₁ 0 = true := graphIsFirstVert_zero hL1
  have h0_2 : graphIsFirstVert G₂ 0 = true := graphIsFirstVert_zero hL2
  have hcand_val : ∀ (G : Graph) (cs : List ℕ) (hL : 0 < G.vertices.length) (r : ℕ),
      ∃ u : {x // x ∈ G.vertices},
        coloredTreeRootCand G cs r = rootedColoredTreeCanon G cs (firstVertOf G u) := by
    intro G cs hL r
    unfold coloredTreeRootCand
    by_cases hf : graphIsFirstVert G r = true
    · refine ⟨vertOfFirstIdx G hf, ?_⟩
      simp [hf, firstVertOf_vertOfFirstIdx G hf]
    · have h0 := graphIsFirstVert_zero hL
      refine ⟨vertOfFirstIdx G h0, ?_⟩
      simp [hf, firstVertOf_vertOfFirstIdx G h0]
  unfold coloredTreeCanon
  simp only [hL1.ne', hL2.ne', ↓reduceIte]
  constructor
  · intro heq
    obtain ⟨u₁, hu₁⟩ := hcand_val G₁ cs₁ hL1 _
    obtain ⟨u₂, hu₂⟩ := hcand_val G₂ cs₂ hL2 _
    rw [hu₁, hu₂] at heq
    obtain ⟨φ, _, hcol⟩ := (rootedColoredTreeCanon_completeInvariant hT₁ hT₂ u₁ u₂).mp heq
    exact ⟨φ, hcol⟩
  · rintro ⟨φ, hcol⟩
    refine lexMinBits_eq_of_same_image
      (g₁ := fun p : ℕ × (Graph × List ℕ) => coloredTreeRootCand p.2.1 p.2.2 p.1)
      (g₂ := fun p : ℕ × (Graph × List ℕ) => coloredTreeRootCand p.2.1 p.2.2 p.1)
      (m₁ := fun c : Graph × List ℕ => c.1.vertices.length)
      (m₂ := fun c : Graph × List ℕ => c.1.vertices.length)
      (a := (G₁, cs₁)) (b := (G₂, cs₂)) hL1 hL2 ?_ ?_
    · intro i _
      obtain ⟨u₁, hu₁⟩ := hcand_val G₁ cs₁ hL1 i
      refine ⟨firstVertOf G₂ (φ u₁), firstVertOf_lt G₂ (φ u₁), ?_⟩
      rw [hu₁]
      unfold coloredTreeRootCand
      simp only [graphIsFirstVert_firstVertOf G₂ (φ u₁), ↓reduceIte]
      exact (rootedColoredTreeCanon_completeInvariant hT₁ hT₂ u₁ (φ u₁)).mpr ⟨φ, rfl, hcol⟩
    · intro j _
      obtain ⟨u₂, hu₂⟩ := hcand_val G₂ cs₂ hL2 j
      refine ⟨firstVertOf G₁ (φ.symm u₂), firstVertOf_lt G₁ (φ.symm u₂), ?_⟩
      rw [hu₂]
      unfold coloredTreeRootCand
      simp only [graphIsFirstVert_firstVertOf G₁ (φ.symm u₂), ↓reduceIte]
      symm
      exact (rootedColoredTreeCanon_completeInvariant hT₁ hT₂ (φ.symm u₂) u₂).mpr
        ⟨φ, φ.apply_symm_apply u₂, hcol⟩

/-- **Labelled Tree Isomorphism** decision problem on `encPair encColoredGraph encColoredGraph`. -/
@[expose]
def ColoredTreeIsomorphism : Set ((Graph × List ℕ) × (Graph × List ℕ)) :=
  {p | p.1.1.induced.IsTree ∧ p.2.1.induced.IsTree ∧
    ∃ φ : p.1.1.induced ≃g p.2.1.induced,
      ∀ v, colorOf p.2.1 p.2.2 (φ v).1 = colorOf p.1.1 p.1.2 v.1}

/-- **Labelled Tree Isomorphism is in `L` (§4)**. -/
theorem coloredTreeIsomorphism_mem_L :
    ColoredTreeIsomorphism ∈ Cslib.Complexity.L (encPair encColoredGraph encColoredGraph) := by
  let encP := encPair encColoredGraph encColoredGraph
  let dec : (Graph × List ℕ) × (Graph × List ℕ) → Bool := fun p =>
    isTreeBool p.1.1 && isTreeBool p.2.1 &&
      decide (coloredTreeCanon p.1.1 p.1.2 = coloredTreeCanon p.2.1 p.2.2)
  refine ⟨dec, ?_, fun p => ?_⟩
  · have hT1 : ComputableInLogSpace
        (fun p : (Graph × List ℕ) × (Graph × List ℕ) => isTreeBool p.1.1) encP encBool :=
      isTreeBool_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph (encList encNat)).comp' (ComputableInLogSpace.fst _ _))
    have hT2 : ComputableInLogSpace
        (fun p : (Graph × List ℕ) × (Graph × List ℕ) => isTreeBool p.2.1) encP encBool :=
      isTreeBool_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph (encList encNat)).comp' (ComputableInLogSpace.snd _ _))
    have heq : ComputableInLogSpace
        (fun p : (Graph × List ℕ) × (Graph × List ℕ) =>
          decide (coloredTreeCanon p.1.1 p.1.2 = coloredTreeCanon p.2.1 p.2.2))
        encP encBool :=
      eqBits_computableInLogSpace
        (coloredTreeCanon_computableInLogSpace.comp' (ComputableInLogSpace.fst _ _))
        (coloredTreeCanon_computableInLogSpace.comp' (ComputableInLogSpace.snd _ _))
    exact (budget_and
      (budget_and (hT1.inSpace_of_length_log ⟨1, fun _ => by simp⟩)
        (hT2.inSpace_of_length_log ⟨1, fun _ => by simp⟩))
      (heq.inSpace_of_length_log ⟨1, fun _ => by simp⟩)).computableInLogSpace
  · simp only [ColoredTreeIsomorphism, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
      isTreeBool_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, hiso⟩
      exact ⟨⟨h1, h2⟩, (coloredTreeCanon_completeInvariant h1 h2).mpr hiso⟩
    · rintro ⟨⟨h1, h2⟩, hcan⟩
      exact ⟨h1, h2, (coloredTreeCanon_completeInvariant h1 h2).mp hcan⟩

/-- **Theorem 2 (`thm:Lindell`, `main.tex:395-402`)**: deterministic logarithmic-space unlabelled
tree canonization via Eisenstein polynomials. -/
@[expose]
def treeCanon (G : Graph) : List Bool :=
  coloredTreeCanon G []

/-- **Theorem 2 (`thm:Lindell`, LogSpace bound)**: `treeCanon` is computable in deterministic
logarithmic space. -/
theorem treeCanon_computableInLogSpace :
    ComputableInLogSpace treeCanon encGraph encBits :=
  coloredTreeCanon_computableInLogSpace.comp'
    (ComputableInLogSpace.pair .id (ComputableInLogSpace.const []))

/-- **Theorem 2 (`thm:Lindell`, completeness)**: `treeCanon` is a complete isomorphism invariant
for finite trees. -/
theorem treeCanon_completeInvariant {G₁ G₂ : Graph}
    (hT₁ : G₁.induced.IsTree) (hT₂ : G₂.induced.IsTree) :
    treeCanon G₁ = treeCanon G₂ ↔ Nonempty (G₁.induced ≃g G₂.induced) := by
  unfold treeCanon
  rw [coloredTreeCanon_completeInvariant hT₁ hT₂]
  simp [colorOf]

/-- **Tree Isomorphism** decision problem on `encGraphIsomorphism` (`main.tex:395-402`). -/
@[expose]
def TreeIsomorphism : Set GraphIsomorphismInstance :=
  {x | x.first.induced.IsTree ∧ x.second.induced.IsTree ∧
    Nonempty (x.first.induced ≃g x.second.induced)}

/-- **Theorem 2 (`thm:Lindell`, `main.tex:395-402`)**: Tree Isomorphism is decidable in
deterministic logarithmic space (`TreeIsomorphism ∈ L`). -/
theorem treeIsomorphism_mem_L :
    TreeIsomorphism ∈ Cslib.Complexity.L encGraphIsomorphism := by
  let dec : GraphIsomorphismInstance → Bool := fun x =>
    isTreeBool x.first && isTreeBool x.second && decide (treeCanon x.first = treeCanon x.second)
  refine ⟨dec, ?_, fun x => ?_⟩
  · have hfirst : ComputableInLogSpace GraphIsomorphismInstance.first
        encGraphIsomorphism encGraph :=
      graphIso_first_logSpace
    have hsecond : ComputableInLogSpace GraphIsomorphismInstance.second
        encGraphIsomorphism encGraph :=
      graphIso_second_logSpace
    have hT1 := isTreeBool_inSpace.computableInLogSpace.comp' hfirst
    have hT2 := isTreeBool_inSpace.computableInLogSpace.comp' hsecond
    have heq := eqBits_computableInLogSpace
      (treeCanon_computableInLogSpace.comp' hfirst)
      (treeCanon_computableInLogSpace.comp' hsecond)
    exact (budget_and
      (budget_and (hT1.inSpace_of_length_log ⟨1, fun _ => by simp⟩)
        (hT2.inSpace_of_length_log ⟨1, fun _ => by simp⟩))
      (heq.inSpace_of_length_log ⟨1, fun _ => by simp⟩)).computableInLogSpace
  · simp only [TreeIsomorphism, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
      isTreeBool_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, hiso⟩
      exact ⟨⟨h1, h2⟩, (treeCanon_completeInvariant h1 h2).mpr hiso⟩
    · rintro ⟨⟨h1, h2⟩, hcan⟩
      exact ⟨h1, h2, (treeCanon_completeInvariant h1 h2).mp hcan⟩

/-- Non-vacuity witness for `TreeIsomorphism`: two differently labelled 3-vertex paths `P_3` are
isomorphic trees and belong to `TreeIsomorphism`. -/
theorem treeIsomorphism_witness :
    (⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, ⟨[10, 20, 30], [(10, 30), (30, 20)]⟩⟩ :
      GraphIsomorphismInstance) ∈ TreeIsomorphism := by
  classical
  let G₁ : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  let G₂ : Graph := ⟨[10, 20, 30], [(10, 30), (30, 20)]⟩
  let v0 : {x // x ∈ G₁.vertices} := ⟨0, by simp [G₁]⟩
  let v1 : {x // x ∈ G₁.vertices} := ⟨1, by simp [G₁]⟩
  let v2 : {x // x ∈ G₁.vertices} := ⟨2, by simp [G₁]⟩
  have h01 : G₁.induced.Adj v0 v1 := by
    simp [Graph.induced_adj, Graph.toSimpleGraph_adj, G₁, v0, v1]
  have h12 : G₁.induced.Adj v1 v2 := by
    simp [Graph.induced_adj, Graph.toSimpleGraph_adj, G₁, v1, v2]
  have hV1 : Nat.card {x // x ∈ G₁.vertices} = 3 := by
    rw [← numFirstVerts_eq_card G₁]
    unfold numFirstVerts
    have hf0 : graphIsFirstVert G₁ 0 = true :=
      (graphIsFirstVert_eq_true_iff G₁ 0).mpr ⟨by simp [G₁], fun _ hj => by omega⟩
    have hf1 : graphIsFirstVert G₁ 1 = true :=
      (graphIsFirstVert_eq_true_iff G₁ 1).mpr ⟨by simp [G₁], fun j hj => by
        have : j = 0 := by omega
        subst this; simp [G₁, List.getD]⟩
    have hf2 : graphIsFirstVert G₁ 2 = true :=
      (graphIsFirstVert_eq_true_iff G₁ 2).mpr ⟨by simp [G₁], fun j hj => by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [G₁, List.getD]⟩
    simp [G₁, List.range_succ, hf0, hf1, hf2]
  have hE1 : Nat.card G₁.induced.edgeSet = 2 := by
    rw [Nat.card_eq_fintype_card]
    have hset : (Finset.univ : Finset G₁.induced.edgeSet).image Subtype.val =
        {s(v0, v1), s(v1, v2)} := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        constructor
        · rintro ⟨⟨_, he⟩, hEq⟩
          have hab : G₁.induced.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
            change s(⟨a, ha⟩, ⟨b, hb⟩) ∈ G₁.induced.edgeSet
            rwa [← hEq]
          rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hab
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by simpa [G₁] using ha) with rfl | rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 by simpa [G₁] using hb) with rfl | rfl | rfl
          · simp [G₁] at hab
          · left; rfl
          · simp [G₁] at hab
          · left; exact Sym2.eq_swap
          · simp [G₁] at hab
          · right; rfl
          · simp [G₁] at hab
          · right; exact Sym2.eq_swap
          · simp [G₁] at hab
        · rintro (h | h)
          · exact ⟨⟨s(v0, v1), h01⟩, h.symm⟩
          · exact ⟨⟨s(v1, v2), h12⟩, h.symm⟩
    have hcard := congrArg Finset.card hset
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      Finset.card_pair (by intro h; simp [v0, v1, v2] at h)] at hcard
    exact hcard
  have hconn1 : G₁.induced.Connected := by
    have : Nonempty {x // x ∈ G₁.vertices} := ⟨v0⟩
    have hto : ∀ u : {x // x ∈ G₁.vertices}, G₁.induced.Reachable v0 u := fun ⟨u, hu⟩ => by
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 by simpa [G₁] using hu) with rfl | rfl | rfl
      · rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact ⟨fun a b => (hto a).symm.trans (hto b)⟩
  have hT1 : G₁.induced.IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn1, by omega⟩
  let f : {x // x ∈ G₁.vertices} → {x // x ∈ G₂.vertices} := fun x =>
    if x.1 = 0 then ⟨10, by simp [G₂]⟩
    else if x.1 = 1 then ⟨30, by simp [G₂]⟩
    else ⟨20, by simp [G₂]⟩
  let g : {x // x ∈ G₂.vertices} → {x // x ∈ G₁.vertices} := fun y =>
    if y.1 = 10 then ⟨0, by simp [G₁]⟩
    else if y.1 = 30 then ⟨1, by simp [G₁]⟩
    else ⟨2, by simp [G₁]⟩
  have hφ : G₁.induced ≃g G₂.induced :=
    ⟨⟨f, g, fun ⟨x, hx⟩ => by
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 by simpa [G₁] using hx) with rfl | rfl | rfl <;> rfl,
      fun ⟨y, hy⟩ => by
      rcases (show y = 10 ∨ y = 20 ∨ y = 30 by simpa [G₂] using hy) with rfl | rfl | rfl <;> rfl⟩,
      fun {a b} => by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        change G₂.induced.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) ↔ G₁.induced.Adj ⟨a, ha⟩ ⟨b, hb⟩
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj, Graph.induced_adj, Graph.toSimpleGraph_adj]
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by simpa [G₁] using ha) with rfl | rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 ∨ b = 2 by simpa [G₁] using hb) with rfl | rfl | rfl <;>
        simp [f, G₁, G₂]⟩
  have hT2 : G₂.induced.IsTree := by
    have : Nonempty {x // x ∈ G₂.vertices} := ⟨hφ v0⟩
    exact ⟨⟨fun a b => by simpa using (hT1.connected (hφ.symm a) (hφ.symm b)).map hφ.toHom⟩,
      hT1.isAcyclic.comap hφ.symm.toHom hφ.symm.injective⟩
  exact ⟨hT1, hT2, ⟨hφ⟩⟩

end Papers.arxiv_2408_10338
