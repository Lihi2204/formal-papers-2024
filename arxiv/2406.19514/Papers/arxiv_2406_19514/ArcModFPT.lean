module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Casteigts, Nils Morawietz, Petra
   Wolf, "Distance to Transitivity: New Parameters for Taming Reachability in Temporal Graphs",
   arXiv:2406.19514, https://arxiv.org/abs/2406.19514. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2406_19514.Defs
public import Papers.arxiv_2406_19514.ModulatorSearch
public import Papers.arxiv_2406_19514.VertexDeletionAlgo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# FPT Algorithm Parameterized by Arc-Modification Distance (`arXiv:2406.19514`, §4, Corollary 11)

Under standard Lean axioms, this module formalizes minimum arc-modification search on reachability
digraphs and Corollary 11 (`Main-Transitivity.tex:934`):

* Iterative-deepening 3-way branching (`computeDirMinArcMod`, `computeMinArcMod`) computes a
  minimum-size arc-modification set $M$ towards transitivity of size $\delta_{\mathrm{am}}$ in time
  $3^{\delta_{\mathrm{am}}} \cdot |\mathcal{G}|^{\mathcal{O}(1)}$, and extracts its endpoint set
  (`computeDirArcModEndpoints`) of size at most $2 \delta_{\mathrm{am}}$ as an inherent transitivity
  modulator.
* **Corollary 11 (`Main-Transitivity.tex:934`)**: all four versions of `Open-TCC`
  (directed/undirected, strict/non-strict) are solvable in time
  $4^{\delta_{\mathrm{am}}} \cdot |I|^{\mathcal{O}(1)}$ (`decidableInTimeO_dirOpenTCC_tae`,
  `decidableInTimeO_openTCC_tae`, `dirOpenTCC_mem_FPT_tae`, `openTCC_mem_FPT_tae`).
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Off-Diagonal Arc-Modification Sets on Reflexive Digraphs -/

/-- Off-diagonal ordered pairs `(u, v)` (`u ≠ v`) over `V`. -/
def allOffDiagPairs (V : List ℕ) : List (ℕ × ℕ) :=
  V.flatMap fun u ↦ (V.filter fun v ↦ decide (u ≠ v)).map fun v ↦ (u, v)

@[simp]
theorem mem_allOffDiagPairs {V : List ℕ} {p : ℕ × ℕ} :
    p ∈ allOffDiagPairs V ↔ (p.1 ∈ V ∧ p.2 ∈ V) ∧ p.1 ≠ p.2 := by
  rcases p with ⟨u, v⟩
  simp only [allOffDiagPairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu, v', ⟨hv, hne⟩, h1, h2⟩
    subst h1; subst h2
    exact ⟨⟨hu, hv⟩, hne⟩
  · rintro ⟨⟨hu, hv⟩, hne⟩
    exact ⟨u, hu, v, ⟨hv, hne⟩, rfl, rfl⟩

theorem nodup_allOffDiagPairs {V : List ℕ} (hnd : V.Nodup) : (allOffDiagPairs V).Nodup := by
  unfold allOffDiagPairs
  refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩
  · exact (hnd.sublist List.filter_sublist).map fun _ _ h ↦ (Prod.mk.inj h).2
  · refine hnd.pairwise_of_forall_ne fun a _ b _ hab x hx1 hx2 ↦ ?_
    simp only [List.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, heq⟩ := hx2
    exact hab (Prod.mk.inj heq).1.symm

@[scoped fun_prop]
theorem computableInPolyTime_allOffDiagPairs :
    ComputableInPolyTime allOffDiagPairs (encList encNat) (encList (encPair encNat encNat)) := by
  unfold allOffDiagPairs
  apply flatMapWithInput id'
  let enc1 := encPair (encList encNat) encNat
  apply mapWithInput
  · apply filterWithInput (fst (encList encNat) encNat)
    exact bool_not.comp
      (decide_eq' ((snd (encList encNat) encNat).comp (fst enc1 encNat)) (snd enc1 encNat))
  · exact ((snd (encList encNat) encNat).comp (fst enc1 encNat)).prod (snd enc1 encNat)

private theorem exists_offDiag_finset_isArcModificationSet_card_eq {V : Type*} [Finite V]
    (G : Digraph V) (hrefl : ∀ u : V, G.Adj u u) :
    ∃ T : Finset (V × V), T.card = Digraph.transitivityArcModDist G ∧
      (∀ p ∈ T, p.1 ≠ p.2) ∧ Digraph.IsArcModificationSet G (T : Set (V × V)) := by
  classical
  obtain ⟨M₀, hM₀_card, hM₀⟩ := Digraph.exists_finset_isArcModificationSet_card_eq G
  have hM₀_tr := (Digraph.isTransitive_iff _).mp ((Digraph.isArcModificationSet_iff _ _).mp hM₀)
  let T : Finset (V × V) := M₀.filter fun p ↦ p.1 ≠ p.2
  have hT_mod : Digraph.IsArcModificationSet G (T : Set (V × V)) := by
    rw [Digraph.isArcModificationSet_iff, Digraph.isTransitive_iff]
    intro u v w huv hvw
    by_cases huw : u = w
    · subst huw
      have hnot : (u, u) ∉ (T : Set (V × V)) := by simp [T]
      exact (Digraph.modifyArcs_adj_of_notMem hnot).mpr (hrefl u)
    · by_cases huv_eq : u = v
      · subst huv_eq; exact hvw
      · by_cases hvw_eq : v = w
        · subst hvw_eq; exact huv
        · have hiff : ∀ {x y : V}, x ≠ y →
              ((Digraph.modifyArcs G (T : Set (V × V))).Adj x y ↔
                (Digraph.modifyArcs G (M₀ : Set (V × V))).Adj x y) := by
            intro x y hxy
            have hmem_iff : (x, y) ∈ (T : Set (V × V)) ↔ (x, y) ∈ (M₀ : Set (V × V)) := by
              simp [T, hxy]
            simp only [Digraph.modifyArcs_adj, hmem_iff]
          exact (hiff huw).mpr (hM₀_tr ((hiff huv_eq).mp huv) ((hiff hvw_eq).mp hvw))
  have hle1 : T.card ≤ Digraph.transitivityArcModDist G :=
    hM₀_card ▸ Finset.card_filter_le _ _
  have hle2 : Digraph.transitivityArcModDist G ≤ T.card :=
    Digraph.transitivityArcModDist_le_card hT_mod
  exact ⟨T, le_antisymm hle1 hle2, fun p hp ↦ (Finset.mem_filter.mp hp).2, hT_mod⟩

/-! ### Executable Modified-Digraph Bad-Triple Detection -/

/-- Boolean adjacency in `modifyArcs (V, A) M`: toggles `(u, v)` iff `(u, v) ∈ M`. -/
def modArcAdjBool (A M : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  if decide ((u, v) ∈ M) then !decide ((u, v) ∈ A) else decide ((u, v) ∈ A)

@[local fun_prop]
private theorem computableInPolyTime_modArcAdjBool :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        modArcAdjBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))
        (encPair encNat encNat))
      encBool := by
  unfold modArcAdjBool
  fun_prop

private theorem modArcAdjBool_eq_true_iff (strict : Bool) (𝒢 : TemporalGraphData)
    (M : List (ℕ × ℕ)) {u v : {v // v ∈ 𝒢.vertices}} :
    modArcAdjBool (dirReachArcs strict 𝒢) M u.1 v.1 = true ↔
      (Digraph.modifyArcs (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {p | (p.1.1, p.2.1) ∈ M}).Adj u v := by
  unfold modArcAdjBool
  rw [Digraph.modifyArcs_adj]
  by_cases hm : (u.1, v.1) ∈ M
  · simp only [hm, decide_true, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not,
      Set.mem_ofPred_eq, not_true_eq_false, and_false, and_true, false_or]
    exact ⟨fun hna hadj ↦ hna ((mem_dirReachArcs_iff strict 𝒢).mpr ⟨u.2, v.2, hadj⟩),
      fun hnad hmem ↦ hnad ((mem_dirReachArcs_iff strict 𝒢).mp hmem).2.2⟩
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      Set.mem_ofPred_eq, not_false_eq_true, and_true, and_false, or_false]
    exact ⟨fun hmem ↦ ((mem_dirReachArcs_iff strict 𝒢).mp hmem).2.2,
      fun hadj ↦ (mem_dirReachArcs_iff strict 𝒢).mpr ⟨u.2, v.2, hadj⟩⟩

/-- Boolean test whether `t = ((u, v), w)` violates transitivity of `modifyArcs (V, A) M`. -/
def isBadArcTriple (A M : List (ℕ × ℕ)) (t : (ℕ × ℕ) × ℕ) : Bool :=
  modArcAdjBool A M t.1.1 t.1.2 &&
    modArcAdjBool A M t.1.2 t.2 &&
    !modArcAdjBool A M t.1.1 t.2

theorem isBadArcTriple_eq_true_iff {A M : List (ℕ × ℕ)} {t : (ℕ × ℕ) × ℕ} :
    isBadArcTriple A M t = true ↔
      modArcAdjBool A M t.1.1 t.1.2 = true ∧
        modArcAdjBool A M t.1.2 t.2 = true ∧
        modArcAdjBool A M t.1.1 t.2 = false := by
  simp [isBadArcTriple, and_assoc]

@[local fun_prop]
private theorem computableInPolyTime_isBadArcTriple :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) ↦
        isBadArcTriple p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))
        (encPair (encPair encNat encNat) encNat))
      encBool := by
  unfold isBadArcTriple
  let encA := encList (encPair encNat encNat)
  let encAM := encPair encA encA
  let encT := encPair (encPair encNat encNat) encNat
  let encIn := encPair encAM encT
  have ham := fst encAM encT
  have ht := snd encAM encT
  have hu := (fst encNat encNat).comp ((fst (encPair encNat encNat) encNat).comp ht)
  have hv := (snd encNat encNat).comp ((fst (encPair encNat encNat) encNat).comp ht)
  have hw := (snd (encPair encNat encNat) encNat).comp ht
  have h1 := computableInPolyTime_modArcAdjBool.comp (ham.prod (hu.prod hv))
  have h2 := computableInPolyTime_modArcAdjBool.comp (ham.prod (hv.prod hw))
  have h3 := computableInPolyTime_modArcAdjBool.comp (ham.prod (hu.prod hw))
  exact bool_and' (bool_and' h1 h2) (bool_not.comp h3)

/-- First non-transitive triple `((u, v), w)` in `modifyArcs (V, A) M`, or `none`. -/
def findBadArcTriple (V : List ℕ) (A M : List (ℕ × ℕ)) : Option ((ℕ × ℕ) × ℕ) :=
  (allTriples V).find? (isBadArcTriple A M)

private theorem computableInPolyTime_findBadArcTriple :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) ↦ findBadArcTriple p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encList (encPair encNat encNat)))
      (encOption (encPair (encPair encNat encNat) encNat)) := by
  unfold findBadArcTriple
  let encA := encList (encPair encNat encNat)
  let encVA := encPair (encList encNat) encA
  let encIn := encPair encVA encA
  let encT := encPair (encPair encNat encNat) encNat
  apply findWithInput
    (computableInPolyTime_allTriples.comp ((fst (encList encNat) encA).comp (fst encVA encA)))
  have harg : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) ↦
        ((q.1.1.2, q.1.2), q.2))
      (encPair encIn encT) (encPair (encPair encA encA) encT) := by
    fun_prop
  exact computableInPolyTime_isBadArcTriple.comp harg

theorem findBadArcTriple_eq_none_iff (strict : Bool) (𝒢 : TemporalGraphData)
    (M : List (ℕ × ℕ)) :
    findBadArcTriple 𝒢.distinctVerts (dirReachArcs strict 𝒢) M = none ↔
      Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {p | (p.1.1, p.2.1) ∈ M} := by
  rw [findBadArcTriple, List.find?_eq_none, Digraph.isArcModificationSet_iff,
    Digraph.isTransitive_iff]
  simp only [mem_allTriples, TemporalGraphData.mem_distinctVerts, isBadArcTriple_eq_true_iff]
  constructor
  · intro h u v w huv hvw
    by_contra huw
    apply h ((u.1, v.1), w.1) ⟨u.2, v.2, w.2⟩
    exact ⟨(modArcAdjBool_eq_true_iff strict 𝒢 M).mpr huv,
      (modArcAdjBool_eq_true_iff strict 𝒢 M).mpr hvw,
      Bool.eq_false_iff.mpr fun ht ↦ huw ((modArcAdjBool_eq_true_iff strict 𝒢 M).mp ht)⟩
  · rintro h ⟨⟨u, v⟩, w⟩ ⟨hu, hv, hw⟩ ⟨huv, hvw, hnuw⟩
    have huv' := (modArcAdjBool_eq_true_iff strict 𝒢 M (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).mp huv
    have hvw' := (modArcAdjBool_eq_true_iff strict 𝒢 M (u := ⟨v, hv⟩) (v := ⟨w, hw⟩)).mp hvw
    have huw' := (modArcAdjBool_eq_true_iff strict 𝒢 M (u := ⟨u, hu⟩) (v := ⟨w, hw⟩)).mpr
      (h huv' hvw')
    rw [huw'] at hnuw
    exact Bool.false_ne_true hnuw.symm

private def pairValEmb (𝒢 : TemporalGraphData) :
    ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices}) ↪ ℕ × ℕ where
  toFun p := (p.1.1, p.2.1)
  inj' _ _ h := Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)

private theorem findBadArcTriple_some_hits_arcMod {strict : Bool} {𝒢 : TemporalGraphData}
    {M : List (ℕ × ℕ)} {t : (ℕ × ℕ) × ℕ}
    (hfind : findBadArcTriple 𝒢.distinctVerts (dirReachArcs strict 𝒢) M = some t)
    {T : Finset ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices})}
    (hToff : ∀ p ∈ T, p.1 ≠ p.2)
    (hT : Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      (T : Set _))
    (hMT : M.toFinset ⊆ T.map (pairValEmb 𝒢)) :
    ∃ e ∈ ([(t.1.1, t.1.2), (t.1.2, t.2), (t.1.1, t.2)] : List (ℕ × ℕ)),
      e ∈ allOffDiagPairs 𝒢.distinctVerts ∧ e ∉ M ∧ e ∈ T.map (pairValEmb 𝒢) := by
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  rw [mem_allTriples] at hmem
  rw [isBadArcTriple_eq_true_iff] at hpred
  rcases hmem with ⟨huD, hvD, hwD⟩
  rcases hpred with ⟨huvB, hvwB, hnuwB⟩
  have huV := TemporalGraphData.mem_distinctVerts.mp huD
  have hvV := TemporalGraphData.mem_distinctVerts.mp hvD
  have hwV := TemporalGraphData.mem_distinctVerts.mp hwD
  let u : {v // v ∈ 𝒢.vertices} := ⟨t.1.1, huV⟩
  let v : {v // v ∈ 𝒢.vertices} := ⟨t.1.2, hvV⟩
  let w : {v // v ∈ 𝒢.vertices} := ⟨t.2, hwV⟩
  have huvM := (modArcAdjBool_eq_true_iff strict 𝒢 M (u := u) (v := v)).mp huvB
  have hvwM := (modArcAdjBool_eq_true_iff strict 𝒢 M (u := v) (v := w)).mp hvwB
  have hnuwM : ¬(Digraph.modifyArcs (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      {p | (p.1.1, p.2.1) ∈ M}).Adj u w :=
    fun h ↦ Bool.false_ne_true (hnuwB.symm.trans
      ((modArcAdjBool_eq_true_iff strict 𝒢 M (u := u) (v := w)).mpr h))
  set T_val := T.map (pairValEmb 𝒢)
  have hdiff : ∃ e ∈ ([(u.1, v.1), (v.1, w.1), (u.1, w.1)] : List (ℕ × ℕ)),
      e ∈ T_val ∧ e ∉ M := by
    by_contra hnone
    push Not at hnone
    have agree : ∀ (x y : {v // v ∈ 𝒢.vertices}),
        (x.1, y.1) ∈ ([(u.1, v.1), (v.1, w.1), (u.1, w.1)] : List (ℕ × ℕ)) →
        ((Digraph.modifyArcs (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
            {p | (p.1.1, p.2.1) ∈ M}).Adj x y ↔
          (Digraph.modifyArcs (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
            (T : Set _)).Adj x y) := by
      intro x y hxy_mem
      have hmem_iff : (x.1, y.1) ∈ M ↔ (x, y) ∈ (T : Set _) := by
        constructor
        · intro hm
          have hTv := hMT (List.mem_toFinset.mpr hm)
          obtain ⟨q, hqT, hq_eq⟩ := Finset.mem_map.mp hTv
          have hqx : q = (x, y) := (pairValEmb 𝒢).injective hq_eq
          exact hqx ▸ hqT
        · intro hTxy
          have hTv : (x.1, y.1) ∈ T_val := Finset.mem_map.mpr ⟨(x, y), hTxy, rfl⟩
          exact hnone (x.1, y.1) hxy_mem hTv
      simp only [Digraph.modifyArcs_adj, Set.mem_ofPred_eq, hmem_iff]
    have hT_tr := (Digraph.isTransitive_iff _).mp ((Digraph.isArcModificationSet_iff _ _).mp hT)
    have huvT := (agree u v (by simp)).mp huvM
    have hvwT := (agree v w (by simp)).mp hvwM
    exact hnuwM ((agree u w (by simp)).mpr (hT_tr huvT hvwT))
  obtain ⟨e, he_list, he_Tv, he_notM⟩ := hdiff
  obtain ⟨q, hqT, rfl⟩ := Finset.mem_map.mp he_Tv
  have hne_q : q.1.1 ≠ q.2.1 := Subtype.coe_ne_coe.mpr (hToff q hqT)
  refine ⟨(q.1.1, q.2.1), he_list, ?_, he_notM, he_Tv⟩
  rw [mem_allOffDiagPairs]
  exact ⟨⟨TemporalGraphData.mem_distinctVerts.mpr q.1.2,
    TemporalGraphData.mem_distinctVerts.mpr q.2.2⟩, hne_q⟩

/-! ### Bounded-Depth Ternary Branching and Iterative Deepening on Arc Modifications -/

/-- Pick one of the three candidate pairs of `t = ((u, v), w)` according to `r = c % 3`. -/
def pickArcFromTriple (t : (ℕ × ℕ) × ℕ) (r : ℕ) : ℕ × ℕ :=
  if decide (r = 0) then (t.1.1, t.1.2)
  else if decide (r = 1) then (t.1.2, t.2)
  else (t.1.1, t.2)

/-- One bounded-depth ternary branching step for arc-modification search. -/
def arcBranchStep (va : List ℕ × List (ℕ × ℕ)) (mc : List (ℕ × ℕ) × ℕ) :
    List (ℕ × ℕ) × ℕ :=
  (findBadArcTriple va.1 va.2 mc.1).elim (mc.1, mc.2 / 3) fun t ↦
    let pick := pickArcFromTriple t (mc.2 % 3)
    ((allOffDiagPairs va.1).filter fun z ↦ decide (z ∈ mc.1) || decide (z = pick), mc.2 / 3)

private theorem computableInPolyTime_arcBranchStep :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (List (ℕ × ℕ) × ℕ) ↦ arcBranchStep p.1 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair (encList (encPair encNat encNat)) encNat))
      (encPair (encList (encPair encNat encNat)) encNat) := by
  unfold arcBranchStep
  let encP := encPair encNat encNat
  let encA := encList encP
  let encVA := encPair (encList encNat) encA
  let encMC := encPair encA encNat
  let encIn := encPair encVA encMC
  let encT := encPair encP encNat
  have hmc_c := (snd encA encNat).comp (snd encVA encMC)
  have hmc_m := (fst encA encNat).comp (snd encVA encMC)
  have hdiv : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (List (ℕ × ℕ) × ℕ) ↦ p.2.2 / 3) encIn encNat :=
    binary_div.comp (hmc_c.prod (const 3))
  have hfind := computableInPolyTime_findBadArcTriple.comp ((fst encVA encMC).prod hmc_m)
  apply optionElimWithInput hfind (hmc_m.prod hdiv)
  have hmod : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × (List (ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) ↦ q.1.2.2 % 3)
      (encPair encIn encT) encNat :=
    binary_mod.comp ((hmc_c.comp (fst encIn encT)).prod (const 3))
  have hpick : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × (List (ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) ↦
        pickArcFromTriple q.2 (q.1.2.2 % 3))
      (encPair encIn encT) encP := by
    unfold pickArcFromTriple
    have ht := snd encIn encT
    have hu := (fst encNat encNat).comp ((fst encP encNat).comp ht)
    have hv := (snd encNat encNat).comp ((fst encP encNat).comp ht)
    have hw := (snd encP encNat).comp ht
    exact (decide_eq' hmod (const 0)).ite (hu.prod hv)
      ((decide_eq' hmod (const 1)).ite (hv.prod hw) (hu.prod hw))
  have hva_off : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × (List (ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) ↦
        allOffDiagPairs q.1.1.1)
      (encPair encIn encT) encA :=
    computableInPolyTime_allOffDiagPairs.comp
      (((fst (encList encNat) encA).comp (fst encVA encMC)).comp (fst encIn encT))
  have hfilt : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × (List (ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) ↦
        (allOffDiagPairs q.1.1.1).filter fun z ↦
          decide (z ∈ q.1.2.1) || decide (z = pickArcFromTriple q.2 (q.1.2.2 % 3)))
      (encPair encIn encT) encA := by
    apply filterWithInput hva_off
    exact bool_or'
      (decide_mem ((hmc_m.comp (fst encIn encT)).comp (fst (encPair encIn encT) encP))
        (snd (encPair encIn encT) encP))
      (decide_eq' (snd (encPair encIn encT) encP) (hpick.comp (fst (encPair encIn encT) encP)))
  exact hfilt.prod (hdiv.comp (fst encIn encT))

/-- Run `m` steps of ternary arc-modification branching from `([], code)`. -/
def evalArcBranchPair (V : List ℕ) (A : List (ℕ × ℕ)) (m : ℕ) (code : ℕ) :
    List (ℕ × ℕ) × ℕ :=
  (arcBranchStep (V, A))^[m] ([], code)

private theorem iterate_arcBranchStep_sublist (V : List ℕ) (A : List (ℕ × ℕ)) :
    ∀ (i : ℕ) (M : List (ℕ × ℕ)) (c : ℕ), M <+ allOffDiagPairs V →
      ((arcBranchStep (V, A))^[i] (M, c)).1 <+ allOffDiagPairs V ∧
        ((arcBranchStep (V, A))^[i] (M, c)).2 ≤ c := by
  intro i
  induction i with
  | zero => intro M c hsub; exact ⟨hsub, le_rfl⟩
  | succ i ih =>
    intro M c hsub
    rw [Function.iterate_succ_apply]
    have hstep : (arcBranchStep (V, A) (M, c)).1 <+ allOffDiagPairs V ∧
        (arcBranchStep (V, A) (M, c)).2 ≤ c := by
      unfold arcBranchStep
      cases findBadArcTriple V A M with
      | none => exact ⟨hsub, Nat.div_le_self c 3⟩
      | some _ => exact ⟨List.filter_sublist, Nat.div_le_self c 3⟩
    obtain ⟨h1, h2⟩ := ih _ _ hstep.1
    exact ⟨h1, h2.trans hstep.2⟩

private theorem iterate_arcBranchStep_length_le {V : List ℕ} (hnd : V.Nodup) (A : List (ℕ × ℕ)) :
    ∀ (i : ℕ) (M : List (ℕ × ℕ)) (c : ℕ), M <+ allOffDiagPairs V →
      ((arcBranchStep (V, A))^[i] (M, c)).1.length ≤ M.length + i := by
  have hndOff : (allOffDiagPairs V).Nodup := nodup_allOffDiagPairs hnd
  intro i
  induction i with
  | zero => intro M _ _; simp
  | succ i ih =>
    intro M c hsub
    rw [Function.iterate_succ_apply]
    have hstep : (arcBranchStep (V, A) (M, c)).1 <+ allOffDiagPairs V ∧
        (arcBranchStep (V, A) (M, c)).1.length ≤ M.length + 1 := by
      unfold arcBranchStep
      cases findBadArcTriple V A M with
      | none => exact ⟨hsub, Nat.le_succ _⟩
      | some t =>
        dsimp only [Option.elim]
        refine ⟨List.filter_sublist, ?_⟩
        set pick := pickArcFromTriple t (c % 3)
        let L := (allOffDiagPairs V).filter fun z ↦ decide (z ∈ M) || decide (z = pick)
        have hLnd : L.Nodup := hndOff.sublist List.filter_sublist
        have hMnd : M.Nodup := hsub.nodup hndOff
        rw [← List.toFinset_card_of_nodup hLnd, ← List.toFinset_card_of_nodup hMnd]
        have hsub_fin : L.toFinset ⊆ insert pick M.toFinset := by
          intro z hz
          simp only [L, List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
            decide_eq_true_eq, Finset.mem_insert] at hz ⊢
          exact hz.2.symm
        exact (Finset.card_le_card hsub_fin).trans (Finset.card_insert_le _ _)
    have hrec := ih (arcBranchStep (V, A) (M, c)).1 (arcBranchStep (V, A) (M, c)).2 hstep.1
    rw [Prod.mk.eta] at hrec
    have hbound := hstep.2
    omega

private theorem computableInPolyTime_evalArcBranchPair :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ evalArcBranchPair p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair encUnary encNat))
      (encPair (encList (encPair encNat encNat)) encNat) := by
  let encP := encPair encNat encNat
  let encA := encList encP
  let encVA := encPair (encList encNat) encA
  let encMC := encPair encUnary encNat
  let encIn := encPair encVA encMC
  change ComputableInPolyTime
    (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ (arcBranchStep p.1)^[p.2.1] ([], p.2.2))
    encIn (encPair encA encNat)
  obtain ⟨cOff, dOff, hOff⟩ := computableInPolyTime_allOffDiagPairs.polyBounded_length.exists_le
  have hpolyB : PolyBounded (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ (encIn p).length)
      (fun p ↦ 4 * (cOff * ((encIn p).length + 1) ^ dOff + (encIn p).length + 4)) := by
    growth_poly
  refine iterateWith
    (fst encVA encMC)
    ((fst encUnary encNat).comp (snd encVA encMC))
    ((const []).prod ((snd encUnary encNat).comp (snd encVA encMC)))
    computableInPolyTime_arcBranchStep
    (bound := fun p ↦ 4 * (cOff * ((encIn p).length + 1) ^ dOff + (encIn p).length + 4))
    hpolyB ?_
  intro p i _
  obtain ⟨hsub, hle⟩ := iterate_arcBranchStep_sublist p.1.1 p.1.2 i [] p.2.2 (List.nil_sublist _)
  set st := (arcBranchStep p.1)^[i] ([], p.2.2)
  have hV_le : (encList encNat p.1.1).length ≤ (encIn p).length :=
    (length_le_encPair_left (encList encNat) encA p.1).trans
      (length_le_encPair_left encVA encMC p)
  have h1 : (encA st.1).length ≤ cOff * ((encIn p).length + 1) ^ dOff :=
    (length_encList_sublist encP hsub).trans
      ((hOff p.1.1).trans
        (Nat.mul_le_mul_left cOff (Nat.pow_le_pow_left (Nat.add_le_add_right hV_le 1) dOff)))
  have h2 : (encNat st.2).length ≤ (encNat p.2.2).length := length_encNat_mono hle
  have hpair : (encPair encA encNat (st.1, st.2)).length ≤
      4 * (cOff * ((encIn p).length + 1) ^ dOff + (encIn p).length + 4) := by
    generalize cOff * ((encIn p).length + 1) ^ dOff = B1 at h1 ⊢
    dsimp only [encIn, encVA, encMC, encA, encP] at h1 ⊢
    enc_len
  simpa only [Prod.mk.eta] using hpair

/-- Evaluate depth-`m` ternary arc branch `code`. -/
def evalArcBranch (V : List ℕ) (A : List (ℕ × ℕ)) (m : ℕ) (code : ℕ) :
    Option (List (ℕ × ℕ)) :=
  let M := (evalArcBranchPair V A m code).1
  if (findBadArcTriple V A M).isSome then none else some M

private theorem computableInPolyTime_evalArcBranch :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ evalArcBranch p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair encUnary encNat))
      (encOption (encList (encPair encNat encNat))) := by
  unfold evalArcBranch
  let encA := encList (encPair encNat encNat)
  let encVA := encPair (encList encNat) encA
  let encMC := encPair encUnary encNat
  let encIn := encPair encVA encMC
  have hM := (fst encA encNat).comp computableInPolyTime_evalArcBranchPair
  have hbad := computableInPolyTime_findBadArcTriple.comp ((fst encVA encMC).prod hM)
  exact (optionIsSome hbad).ite (const none) ((optionSome encA).comp hM)

private theorem evalArcBranch_eq_some_props {strict : Bool} {𝒢 : TemporalGraphData}
    {m code : ℕ} {M : List (ℕ × ℕ)}
    (heval : evalArcBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) m code = some M) :
    M <+ allOffDiagPairs 𝒢.distinctVerts ∧ M.length ≤ m ∧
      Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {p | (p.1.1, p.2.1) ∈ M} := by
  unfold evalArcBranch at heval
  set M₀ := (evalArcBranchPair 𝒢.distinctVerts (dirReachArcs strict 𝒢) m code).1
  cases hbad : findBadArcTriple 𝒢.distinctVerts (dirReachArcs strict 𝒢) M₀ with
  | some _ => simp [M₀, hbad] at heval
  | none =>
    simp only [M₀, hbad, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at heval
    subst heval
    have hsub := (iterate_arcBranchStep_sublist 𝒢.distinctVerts (dirReachArcs strict 𝒢) m [] code
      (List.nil_sublist _)).1
    have hlen := iterate_arcBranchStep_length_le 𝒢.nodup_distinctVerts (dirReachArcs strict 𝒢) m
      [] code (List.nil_sublist _)
    exact ⟨hsub, by simpa [evalArcBranchPair] using hlen,
      (findBadArcTriple_eq_none_iff strict 𝒢 M₀).mp hbad⟩

private theorem iterate_arcBranchStep_of_none {V : List ℕ} {A M : List (ℕ × ℕ)}
    (hnone : findBadArcTriple V A M = none) :
    ∀ k c, ((arcBranchStep (V, A))^[k] (M, c)).1 = M := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro c
    rw [Function.iterate_succ_apply]
    have hstep : arcBranchStep (V, A) (M, c) = (M, c / 3) := by simp [arcBranchStep, hnone]
    rw [hstep]
    exact ih (c / 3)

private theorem exists_code_arcBranchStep {strict : Bool} {𝒢 : TemporalGraphData}
    {T : Finset ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices})}
    (hToff : ∀ p ∈ T, p.1 ≠ p.2)
    (hT : Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      (T : Set _)) :
    ∀ (k : ℕ) (M : List (ℕ × ℕ)), M <+ allOffDiagPairs 𝒢.distinctVerts →
      M.toFinset ⊆ T.map (pairValEmb 𝒢) →
      T.card ≤ M.toFinset.card + k →
      ∃ code < 3 ^ k,
        findBadArcTriple 𝒢.distinctVerts (dirReachArcs strict 𝒢)
          ((arcBranchStep (𝒢.distinctVerts, dirReachArcs strict 𝒢))^[k] (M, code)).1 = none := by
  set V := 𝒢.distinctVerts
  set A := dirReachArcs strict 𝒢
  set T_val := T.map (pairValEmb 𝒢)
  intro k
  induction k with
  | zero =>
    intro M _ hMT hcard
    have heq : M.toFinset = T_val :=
      Finset.eq_of_subset_of_card_le hMT (by simpa [T_val] using hcard)
    have hmodM : Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {p | (p.1.1, p.2.1) ∈ M} := by
      have hset : {p : {v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices} | (p.1.1, p.2.1) ∈ M} =
          (T : Set _) := by
        ext p
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        rw [← List.mem_toFinset, heq]
        change pairValEmb 𝒢 p ∈ T.map (pairValEmb 𝒢) ↔ _
        exact Finset.mem_map' (pairValEmb 𝒢)
      rwa [hset]
    exact ⟨0, by simp, (findBadArcTriple_eq_none_iff strict 𝒢 M).mpr hmodM⟩
  | succ k ih =>
    intro M hsub hMT hcard
    cases hbad : findBadArcTriple V A M with
    | none =>
      refine ⟨0, Nat.pow_pos (by norm_num), ?_⟩
      rw [iterate_arcBranchStep_of_none hbad (k + 1) 0]
      exact hbad
    | some t =>
      obtain ⟨e, he_list, heOff, he_notM, heT⟩ :=
        findBadArcTriple_some_hits_arcMod hbad hToff hT hMT
      have hchoice : ∃ r < 3, pickArcFromTriple t r = e := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_list
        rcases he_list with rfl | rfl | rfl
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
      obtain ⟨r, _, hr_eq⟩ := hchoice
      let M' := (allOffDiagPairs V).filter fun z ↦ decide (z ∈ M) || decide (z = e)
      have hM'sub : M' <+ allOffDiagPairs V := List.filter_sublist
      have hM'_fin : M'.toFinset = insert e M.toFinset := by
        ext z
        simp only [M', List.mem_toFinset, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
          Finset.mem_insert]
        constructor
        · rintro ⟨_, h⟩; exact h.symm
        · rintro (rfl | hzM)
          · exact ⟨heOff, Or.inr rfl⟩
          · exact ⟨hsub.subset hzM, Or.inl hzM⟩
      have hM'T : M'.toFinset ⊆ T_val := by
        rw [hM'_fin]
        exact Finset.insert_subset_iff.mpr ⟨heT, hMT⟩
      have hM'_card : M'.toFinset.card = M.toFinset.card + 1 := by
        rw [hM'_fin, Finset.card_insert_of_notMem (by simpa using he_notM)]
      obtain ⟨code', hcode', hdone⟩ := ih M' hM'sub hM'T (by omega)
      refine ⟨3 * code' + r, by rw [Nat.pow_succ']; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : arcBranchStep (V, A) (M, 3 * code' + r) = (M', code') := by
        have hmod_eq : (3 * code' + r) % 3 = r := by omega
        have hdiv_eq : (3 * code' + r) / 3 = code' := by omega
        simp [arcBranchStep, hbad, hmod_eq, hdiv_eq, hr_eq, M']
      rw [hstep]
      exact hdone

private theorem exists_evalArcBranch_isSome (strict : Bool) (𝒢 : TemporalGraphData) :
    ∃ code < 3 ^ 𝒢.dirTae strict,
      (evalArcBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) (𝒢.dirTae strict) code).isSome =
        true := by
  classical
  have hrefl : ∀ u, (𝒢.toDirTemporalGraph.reachabilityDigraph strict).Adj u u :=
    fun u ↦ (DirectedTemporalGraph.reachabilityDigraph_adj _ _ _ _).mpr
      (DirectedTemporalGraph.reaches_refl _ strict u)
  obtain ⟨T, hTcard, hToff, hTmod⟩ :=
    exists_offDiag_finset_isArcModificationSet_card_eq
      (𝒢.toDirTemporalGraph.reachabilityDigraph strict) hrefl
  obtain ⟨code, hcode, hnone⟩ :=
    exists_code_arcBranchStep hToff hTmod (𝒢.dirTae strict) [] (List.nil_sublist _) (by simp)
      (by simp [hTcard, TemporalGraphData.dirTae_eq])
  refine ⟨code, hcode, ?_⟩
  unfold evalArcBranch evalArcBranchPair
  simp [hnone]

/-- Fallback complete missing-arc list `(allOffDiagPairs V).filter (· ∉ A)`. -/
def missingOffDiagArcs (V : List ℕ) (A : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (allOffDiagPairs V).filter fun p ↦ !decide (p ∈ A)

@[local fun_prop]
private theorem computableInPolyTime_missingOffDiagArcs :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) ↦ missingOffDiagArcs p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  unfold missingOffDiagArcs
  let encA := encList (encPair encNat encNat)
  apply filterWithInput (computableInPolyTime_allOffDiagPairs.comp (fst (encList encNat) encA))
  exact bool_not.comp
    (decide_mem ((snd (encList encNat) encA).comp (fst (encPair (encList encNat) encA) _))
      (snd (encPair (encList encNat) encA) _))

private theorem isArcModificationSet_missingOffDiagArcs (strict : Bool) (𝒢 : TemporalGraphData) :
    Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      {p | (p.1.1, p.2.1) ∈ missingOffDiagArcs 𝒢.distinctVerts (dirReachArcs strict 𝒢)} := by
  rw [Digraph.isArcModificationSet_iff, Digraph.isTransitive_iff]
  intro u v w _ _
  rw [Digraph.modifyArcs_adj]
  by_cases huw : (𝒢.toDirTemporalGraph.reachabilityDigraph strict).Adj u w
  · refine Or.inl ⟨huw, ?_⟩
    simp only [Set.mem_ofPred_eq, missingOffDiagArcs, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not]
    intro h
    exact h.2 ((mem_dirReachArcs_iff strict 𝒢).mpr ⟨u.2, w.2, huw⟩)
  · refine Or.inr ⟨huw, ?_⟩
    have hne : u.1 ≠ w.1 := fun heq ↦
      huw ((Subtype.ext heq : u = w) ▸ (DirectedTemporalGraph.reachabilityDigraph_adj _ _ _ _).mpr
        (DirectedTemporalGraph.reaches_refl _ strict u))
    simp only [Set.mem_ofPred_eq, missingOffDiagArcs, List.mem_filter, mem_allOffDiagPairs,
      TemporalGraphData.mem_distinctVerts, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨⟨⟨u.2, w.2⟩, hne⟩, fun hmem ↦ huw ((mem_dirReachArcs_iff strict 𝒢).mp hmem).2.2⟩

theorem dirTae_le_length_allOffDiagPairs (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.dirTae strict ≤ (allOffDiagPairs 𝒢.distinctVerts).length := by
  classical
  set M_all := missingOffDiagArcs 𝒢.distinctVerts (dirReachArcs strict 𝒢)
  let F : Finset ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices}) :=
    Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ M_all
  have hF_set : (F : Set ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices})) =
      {p : {v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices} | (p.1.1, p.2.1) ∈ M_all} := by
    ext p; simp [F]
  have hle := Digraph.transitivityArcModDist_le_card
    (hF_set.symm ▸ isArcModificationSet_missingOffDiagArcs strict 𝒢)
  have hmap : F.map (pairValEmb 𝒢) ⊆ M_all.toFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  calc 𝒢.dirTae strict
      ≤ F.card := hle
    _ = (F.map (pairValEmb 𝒢)).card := (Finset.card_map _).symm
    _ ≤ M_all.toFinset.card := Finset.card_le_card hmap
    _ ≤ M_all.length := M_all.toFinset_card_le
    _ ≤ (allOffDiagPairs 𝒢.distinctVerts).length := List.length_filter_le _ _

private abbrev ArcSearchTuple : Type :=
  ((List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)) × (List (ℕ × ℕ) × Bool)

private abbrev encArcSearchTuple : ArcSearchTuple ↪ List Bool :=
  encPair
    (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encPair encUnary encNat))
    (encPair (encList (encPair encNat encNat)) encBool)

private def arcSearchInit (strict : Bool) (𝒢 : TemporalGraphData) : Option ArcSearchTuple :=
  let V := 𝒢.distinctVerts
  let A := dirReachArcs strict 𝒢
  let opt := evalArcBranch V A 0 0
  some (((V, A), (0, 0)), (opt.getD (missingOffDiagArcs V A), opt.isSome))

private def arcSearchStep (stOpt : Option ArcSearchTuple) : Option ArcSearchTuple :=
  stOpt.elim none fun s ↦
    if s.2.2 then none
    else
      let d' := if decide (s.1.2.2 + 1 < 3 ^ s.1.2.1) then s.1.2.1 else s.1.2.1 + 1
      let c' := if decide (s.1.2.2 + 1 < 3 ^ s.1.2.1) then s.1.2.2 + 1 else 0
      let cap := (allOffDiagPairs s.1.1.1).length
      if decide (cap ≤ d') then
        some (((s.1.1.1, s.1.1.2), (cap, 0)), (missingOffDiagArcs s.1.1.1 s.1.1.2, true))
      else
        let opt := evalArcBranch s.1.1.1 s.1.1.2 d' c'
        some (((s.1.1.1, s.1.1.2), (d', c')), (opt.getD s.2.1, opt.isSome))

/-- Extract the endpoints of `M` in `V`. -/
def arcListEndpoints (V : List ℕ) (M : List (ℕ × ℕ)) : List ℕ :=
  V.filter fun x ↦ M.any fun e ↦ decide (x = e.1) || decide (x = e.2)

private def arcSearchFinArcs (stOpt : Option ArcSearchTuple) : List (ℕ × ℕ) :=
  stOpt.elim [] fun s ↦ s.2.1

private def arcSearchFinEndpoints (stOpt : Option ArcSearchTuple) : List ℕ :=
  stOpt.elim [] fun s ↦ arcListEndpoints s.1.1.1 s.2.1

private theorem computableInPolyTime_arcSearchInit (strict : Bool) :
    ComputableInPolyTime (arcSearchInit strict) encTemporalGraphData
      (encOption encArcSearchTuple) := by
  unfold arcSearchInit
  have hV := TemporalGraphData.computableInPolyTime_distinctVerts
  have hA := computableInPolyTime_dirReachArcs strict
  have hVA := hV.prod hA
  have hzU : ComputableInPolyTime (fun _ : TemporalGraphData ↦ 0) encTemporalGraphData encUnary :=
    const 0
  have hzB : ComputableInPolyTime (fun _ : TemporalGraphData ↦ 0) encTemporalGraphData encNat :=
    const 0
  have hL := hVA.prod (hzU.prod hzB)
  have heval0 := computableInPolyTime_evalArcBranch.comp hL
  have hmiss := computableInPolyTime_missingOffDiagArcs.comp hVA
  convert (optionSome encArcSearchTuple).comp
    (hL.prod ((optionGetDWithInput heval0 hmiss).prod (optionIsSome heval0))) using 1
  funext _
  rfl

private theorem computableInPolyTime_arcSearchStep :
    ComputableInPolyTime arcSearchStep (encOption encArcSearchTuple)
      (encOption encArcSearchTuple) := by
  unfold arcSearchStep
  refine optionElimWithInput (fallback := fun _ ↦ none) id' (const none) ?_
  let encP := encPair encNat encNat
  let encA := encList encP
  let encVA := encPair (encList encNat) encA
  let encDC := encPair encUnary encNat
  let encL := encPair encVA encDC
  let encR := encPair encA encBool
  let encIn := encPair (encOption encArcSearchTuple) encArcSearchTuple
  have hs := snd (encOption encArcSearchTuple) encArcSearchTuple
  have hsL := (fst encL encR).comp hs
  have hsR := (snd encL encR).comp hs
  have hsVA := (fst encVA encDC).comp hsL
  have hsDC := (snd encVA encDC).comp hsL
  have hV := (fst (encList encNat) encA).comp hsVA
  have hd := (fst encUnary encNat).comp hsDC
  have hc := (snd encUnary encNat).comp hsDC
  have hres := (fst encA encBool).comp hsR
  have hdone := (snd encA encBool).comp hsR
  have hpow3 := binary_pow' (const (encIn := encIn) 3) hd
  have hc1 := binary_add' hc (const (encIn := encIn) 1)
  have hlt := binary_lt' hc1 hpow3
  have hd' := hlt.ite hd (unary_add.comp (hd.prod (const (encIn := encIn) 1)))
  have hc' := hlt.ite hc1 (const (encIn := encIn) 0)
  have hcapLen := (length_list encP).comp (computableInPolyTime_allOffDiagPairs.comp hV)
  have hcap := unary_le' hcapLen hd'
  have hmiss := computableInPolyTime_missingOffDiagArcs.comp hsVA
  have hcapBranch := (optionSome encArcSearchTuple).comp
    ((hsVA.prod (hcapLen.prod (const (encIn := encIn) 0))).prod
      (hmiss.prod (const (encIn := encIn) true)))
  have hL' := hsVA.prod (hd'.prod hc')
  have heval := computableInPolyTime_evalArcBranch.comp hL'
  have helseBranch := (optionSome encArcSearchTuple).comp
    (hL'.prod ((optionGetDWithInput heval hres).prod (optionIsSome heval)))
  exact hdone.ite (const (encIn := encIn) none) (hcap.ite hcapBranch helseBranch)

private theorem computableInPolyTime_arcSearchFinArcs :
    ComputableInPolyTime arcSearchFinArcs (encOption encArcSearchTuple)
      (encList (encPair encNat encNat)) := by
  unfold arcSearchFinArcs
  let encA := encList (encPair encNat encNat)
  let encL := encPair (encPair (encList encNat) encA) (encPair encUnary encNat)
  let encR := encPair encA encBool
  exact optionElimWithInput (fallback := fun _ ↦ []) id' (const [])
    ((fst encA encBool).comp
      ((snd encL encR).comp (snd (encOption encArcSearchTuple) encArcSearchTuple)))

private theorem computableInPolyTime_arcListEndpoints :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) ↦ arcListEndpoints p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat) := by
  unfold arcListEndpoints
  let encP := encPair encNat encNat
  let encA := encList encP
  let encVM := encPair (encList encNat) encA
  apply filterWithInput (fst (encList encNat) encA)
  let encVMX := encPair encVM encNat
  apply anyWithInput ((snd (encList encNat) encA).comp (fst encVM encNat))
  have hx := (snd encVM encNat).comp (fst encVMX encP)
  have he := snd encVMX encP
  exact bool_or' (decide_eq' hx ((fst encNat encNat).comp he))
    (decide_eq' hx ((snd encNat encNat).comp he))

private theorem computableInPolyTime_arcSearchFinEndpoints :
    ComputableInPolyTime arcSearchFinEndpoints (encOption encArcSearchTuple) (encList encNat) := by
  unfold arcSearchFinEndpoints
  let encA := encList (encPair encNat encNat)
  let encVA := encPair (encList encNat) encA
  let encDC := encPair encUnary encNat
  let encL := encPair encVA encDC
  let encR := encPair encA encBool
  refine optionElimWithInput (fallback := fun _ ↦ []) id' (const []) ?_
  have hs := snd (encOption encArcSearchTuple) encArcSearchTuple
  have hV := (fst (encList encNat) encA).comp ((fst encVA encDC).comp ((fst encL encR).comp hs))
  have hM := (fst encA encBool).comp ((snd encL encR).comp hs)
  exact computableInPolyTime_arcListEndpoints.comp (hV.prod hM)

private def arcRank (d c : ℕ) : ℕ :=
  ((List.range d).map (3 ^ ·)).sum + c

private theorem sum_pow_three_le' (d : ℕ) :
    ((List.range (d + 1)).map (3 ^ ·)).sum ≤ 2 * 3 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Nat.pow_succ']
    omega

private theorem sum_pow_three_mono' {a b : ℕ} (hab : a ≤ b) :
    ((List.range a).map (3 ^ ·)).sum ≤ ((List.range b).map (3 ^ ·)).sum := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [List.range_succ, List.map_append, List.sum_append]
      exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_add_right _ _)

private theorem arcRank_lt_sum {d c D : ℕ} (hd : d ≤ D) (hc : c < 3 ^ d) :
    arcRank d c < ((List.range (D + 1)).map (3 ^ ·)).sum := by
  have h1 : arcRank d c < ((List.range (d + 1)).map (3 ^ ·)).sum := by
    unfold arcRank
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  exact h1.trans_le (sum_pow_three_mono' (Nat.succ_le_succ hd))

private theorem arcRank_inj {d₁ c₁ d₂ c₂ : ℕ} (hc₁ : c₁ < 3 ^ d₁) (hc₂ : c₂ < 3 ^ d₂)
    (heq : arcRank d₁ c₁ = arcRank d₂ c₂) : d₁ = d₂ ∧ c₁ = c₂ := by
  have hd : d₁ = d₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := arcRank_lt_sum le_rfl hc₁
      have h2 : ((List.range (d₁ + 1)).map (3 ^ ·)).sum ≤ arcRank d₂ c₂ :=
        (sum_pow_three_mono' hlt).trans (Nat.le_add_right _ _)
      omega
    · have h1 := arcRank_lt_sum le_rfl hc₂
      have h2 : ((List.range (d₂ + 1)).map (3 ^ ·)).sum ≤ arcRank d₁ c₁ :=
        (sum_pow_three_mono' hgt).trans (Nat.le_add_right _ _)
      omega
  subst hd
  unfold arcRank at heq
  exact ⟨rfl, by omega⟩

private structure ArcStateValid (strict : Bool) (𝒢 : TemporalGraphData) (Nstar n : ℕ)
    (s : ArcSearchTuple) : Prop where
  verts_eq : s.1.1.1 = 𝒢.distinctVerts
  arcs_eq : s.1.1.2 = dirReachArcs strict 𝒢
  result_sub : s.2.1 <+ allOffDiagPairs 𝒢.distinctVerts
  depth_le : s.1.2.1 ≤ 𝒢.dirTae strict
  code_lt : s.1.2.2 < 3 ^ s.1.2.1
  done_valid : s.2.2 = true →
    s.2.1.length ≤ s.1.2.1 ∧
      Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {p | (p.1.1, p.2.1) ∈ s.2.1}
  not_done_rank : s.2.2 = false → arcRank s.1.2.1 s.1.2.2 = n ∧ n < Nstar

private theorem arcSearch_trajectory (strict : Bool) (𝒢 : TemporalGraphData) :
    ∃ (cStar : ℕ), cStar < 3 ^ 𝒢.dirTae strict ∧
      ∀ n ≤ arcRank (𝒢.dirTae strict) cStar,
        arcSearchStep^[n] (arcSearchInit strict 𝒢) = none ∨
          ∃ s, arcSearchStep^[n] (arcSearchInit strict 𝒢) = some s ∧
            ArcStateValid strict 𝒢 (arcRank (𝒢.dirTae strict) cStar) n s := by
  obtain ⟨cStar, hcStar, hevalStar⟩ := exists_evalArcBranch_isSome strict 𝒢
  set δ := 𝒢.dirTae strict
  set Nstar := arcRank δ cStar
  have hδCap : δ ≤ (allOffDiagPairs 𝒢.distinctVerts).length :=
    dirTae_le_length_allOffDiagPairs strict 𝒢
  refine ⟨cStar, hcStar, fun n hn ↦ ?_⟩
  induction n with
  | zero =>
    right
    unfold arcSearchInit
    dsimp only
    cases h0 : evalArcBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) 0 0 with
    | some M =>
      obtain ⟨hsub, hlen, hmod⟩ := evalArcBranch_eq_some_props h0
      exact ⟨_, rfl, ⟨rfl, rfl, hsub, Nat.zero_le _, by simp, fun _ ↦ ⟨hlen, hmod⟩, by simp⟩⟩
    | none =>
      refine ⟨_, rfl, ⟨rfl, rfl, List.filter_sublist, Nat.zero_le _, by simp, by simp,
        fun _ ↦ ?_⟩⟩
      refine ⟨by simp [arcRank], ?_⟩
      by_contra hle
      have hN0 : Nstar = 0 := by omega
      have hrank0 : arcRank 0 0 = arcRank δ cStar := by simp [arcRank, Nstar] at hN0 ⊢; omega
      obtain ⟨hd0, hc0⟩ := arcRank_inj (by simp) hcStar hrank0
      rw [← hd0, ← hc0, h0] at hevalStar
      simp at hevalStar
  | succ n ih =>
    rcases ih (Nat.le_of_succ_le hn) with hnone | ⟨s, hs, hval⟩
    · left
      rw [Function.iterate_succ_apply', hnone]
      rfl
    · rw [Function.iterate_succ_apply', hs]
      by_cases hdone : s.2.2 = true
      · left; simp [arcSearchStep, hdone]
      · have hndone : s.2.2 = false := Bool.eq_false_iff.mpr hdone
        obtain ⟨hrank, _⟩ := hval.not_done_rank hndone
        right
        set cond := decide (s.1.2.2 + 1 < 3 ^ s.1.2.1)
        set d' := if cond then s.1.2.1 else s.1.2.1 + 1
        set c' := if cond then s.1.2.2 + 1 else 0
        have hc'_lt : c' < 3 ^ d' := by
          by_cases hc : s.1.2.2 + 1 < 3 ^ s.1.2.1
          · simp [d', c', cond, hc]
          · simp only [d', c', cond, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Nat.pow_pos (by norm_num)
        have hrank' : arcRank d' c' = n + 1 := by
          by_cases hc : s.1.2.2 + 1 < 3 ^ s.1.2.1
          · simp only [d', c', cond, hc, decide_true, ↓reduceIte, arcRank] at hrank ⊢
            omega
          · have hceq : s.1.2.2 + 1 = 3 ^ s.1.2.1 := by have := hval.code_lt; omega
            simp only [d', c', cond, hc, decide_false, Bool.false_eq_true, ↓reduceIte, arcRank]
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            unfold arcRank at hrank
            omega
        have hd'_le : d' ≤ δ := by
          by_contra hgt
          have h1 : Nstar < ((List.range (δ + 1)).map (3 ^ ·)).sum := arcRank_lt_sum le_rfl hcStar
          have h2 : ((List.range (δ + 1)).map (3 ^ ·)).sum ≤ arcRank d' c' :=
            (sum_pow_three_mono' (by omega : δ + 1 ≤ d')).trans (Nat.le_add_right _ _)
          omega
        unfold arcSearchStep
        simp only [Option.elim_some, hndone, Bool.false_eq_true, ↓reduceIte]
        set cap := (allOffDiagPairs s.1.1.1).length
        change ∃ s', (if decide (cap ≤ d') then
            some (((s.1.1.1, s.1.1.2), (cap, 0)), (missingOffDiagArcs s.1.1.1 s.1.1.2, true))
          else
            some (((s.1.1.1, s.1.1.2), (d', c')),
              ((evalArcBranch s.1.1.1 s.1.1.2 d' c').getD s.2.1,
                (evalArcBranch s.1.1.1 s.1.1.2 d' c').isSome))) = some s' ∧ _
        by_cases hcap : cap ≤ d'
        · simp only [hcap, decide_true, ↓reduceIte]
          have hcap_eq : cap = δ := by dsimp [cap] at hcap ⊢; rw [hval.verts_eq] at hcap ⊢; omega
          refine ⟨_, rfl, ⟨hval.verts_eq, hval.arcs_eq, ?_, hcap_eq ▸ le_rfl, by simp,
            fun _ ↦ ⟨?_, ?_⟩, by simp⟩⟩
          · rw [hval.verts_eq, hval.arcs_eq]; exact List.filter_sublist
          · dsimp only [cap]; exact List.length_filter_le _ _
          · rw [hval.verts_eq, hval.arcs_eq]
            exact isArcModificationSet_missingOffDiagArcs strict 𝒢
        · simp only [hcap, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases hev : evalArcBranch s.1.1.1 s.1.1.2 d' c' with
          | some M =>
            have hev' : evalArcBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) d' c' = some M := by
              rwa [← hval.verts_eq, ← hval.arcs_eq]
            obtain ⟨hsubM, hlenM, hmodM⟩ := evalArcBranch_eq_some_props hev'
            exact ⟨_, rfl, ⟨hval.verts_eq, hval.arcs_eq, hsubM, hd'_le, hc'_lt,
              fun _ ↦ ⟨hlenM, hmodM⟩, by simp⟩⟩
          | none =>
            refine ⟨_, rfl, ⟨hval.verts_eq, hval.arcs_eq, hval.result_sub, hd'_le, hc'_lt,
              by simp, fun _ ↦ ⟨hrank', ?_⟩⟩⟩
            refine lt_of_le_of_ne hn fun heq_N ↦ ?_
            have hr_eq : arcRank d' c' = arcRank δ cStar := hrank'.trans heq_N
            obtain ⟨hd_eq, hc_eq⟩ := arcRank_inj hc'_lt hcStar hr_eq
            rw [hval.verts_eq, hval.arcs_eq, hd_eq, hc_eq] at hev
            rw [hev] at hevalStar
            simp at hevalStar

private theorem exists_arcSearch_halt (strict : Bool) (𝒢 : TemporalGraphData) :
    ∃ r, arcSearchStep^[r + 1] (arcSearchInit strict 𝒢) = none := by
  obtain ⟨cStar, _, htraj⟩ := arcSearch_trajectory strict 𝒢
  let Nstar := arcRank (𝒢.dirTae strict) cStar
  refine ⟨Nstar, ?_⟩
  rw [Function.iterate_succ_apply']
  rcases htraj Nstar le_rfl with hnone | ⟨s, hs, hval⟩
  · rw [hnone]; rfl
  · rw [hs]
    cases hdone : s.2.2 with
    | true => simp [arcSearchStep, hdone]
    | false => exact absurd (hval.not_done_rank hdone).2 (lt_irrefl _)

private noncomputable def arcSearchRounds (strict : Bool) (𝒢 : TemporalGraphData) : ℕ :=
  have := Classical.decPred fun r ↦ arcSearchStep^[r + 1] (arcSearchInit strict 𝒢) = none
  Nat.find (exists_arcSearch_halt strict 𝒢)

private theorem arcSearchRounds_spec (strict : Bool) (𝒢 : TemporalGraphData) :
    arcSearchStep^[arcSearchRounds strict 𝒢 + 1] (arcSearchInit strict 𝒢) = none := by
  unfold arcSearchRounds
  exact @Nat.find_spec _ (Classical.decPred _) (exists_arcSearch_halt strict 𝒢)

private theorem arcSearchRounds_min (strict : Bool) (𝒢 : TemporalGraphData) {n : ℕ}
    (hn : n < arcSearchRounds strict 𝒢) :
    arcSearchStep^[n + 1] (arcSearchInit strict 𝒢) ≠ none := by
  unfold arcSearchRounds at hn
  exact @Nat.find_min _ (Classical.decPred _) (exists_arcSearch_halt strict 𝒢) n hn

private theorem arcSearchRounds_le (strict : Bool) (𝒢 : TemporalGraphData) :
    arcSearchRounds strict 𝒢 ≤ 2 * 3 ^ 𝒢.dirTae strict := by
  obtain ⟨cStar, hcStar, htraj⟩ := arcSearch_trajectory strict 𝒢
  let Nstar := arcRank (𝒢.dirTae strict) cStar
  have hhalt : arcSearchStep^[Nstar + 1] (arcSearchInit strict 𝒢) = none := by
    rw [Function.iterate_succ_apply']
    rcases htraj Nstar le_rfl with hnone | ⟨s, hs, hval⟩
    · rw [hnone]; rfl
    · rw [hs]
      cases hdone : s.2.2 with
      | true => simp [arcSearchStep, hdone]
      | false => exact absurd (hval.not_done_rank hdone).2 (lt_irrefl _)
  have hle_N : arcSearchRounds strict 𝒢 ≤ Nstar := by
    unfold arcSearchRounds
    exact @Nat.find_min' _ (Classical.decPred _) (exists_arcSearch_halt strict 𝒢) Nstar hhalt
  have hN_lt : Nstar < ((List.range (𝒢.dirTae strict + 1)).map (3 ^ ·)).sum :=
    arcRank_lt_sum le_rfl hcStar
  have hsum := sum_pow_three_le' (𝒢.dirTae strict)
  omega

/-- Minimum-size arc-modification set of `𝒢.toDirTemporalGraph.reachabilityDigraph strict`
computed by iterative-deepening 3-way branching. -/
noncomputable def computeDirMinArcMod (strict : Bool) (𝒢 : TemporalGraphData) :
    List (ℕ × ℕ) :=
  arcSearchFinArcs (arcSearchStep^[arcSearchRounds strict 𝒢] (arcSearchInit strict 𝒢))

/-- Inherent transitivity modulator of `𝒢.toDirTemporalGraph.reachabilityDigraph strict` of size at
most `2 * 𝒢.dirTae strict`, formed by the endpoints of `computeDirMinArcMod strict 𝒢`. -/
noncomputable def computeDirArcModEndpoints (strict : Bool) (𝒢 : TemporalGraphData) :
    List ℕ :=
  arcSearchFinEndpoints (arcSearchStep^[arcSearchRounds strict 𝒢] (arcSearchInit strict 𝒢))

private theorem arcSearch_state_at_le (strict : Bool) (𝒢 : TemporalGraphData) {n : ℕ}
    (hn : n ≤ arcSearchRounds strict 𝒢) :
    ∃ s, arcSearchStep^[n] (arcSearchInit strict 𝒢) = some s ∧
      s.1.1.1 = 𝒢.distinctVerts ∧ s.1.1.2 = dirReachArcs strict 𝒢 ∧
      s.2.1 <+ allOffDiagPairs 𝒢.distinctVerts ∧
      s.1.2.1 ≤ 𝒢.dirTae strict ∧ s.1.2.2 < 3 ^ s.1.2.1 ∧
      (s.2.2 = true → s.2.1.length ≤ s.1.2.1 ∧
        Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
          {p | (p.1.1, p.2.1) ∈ s.2.1}) := by
  obtain ⟨cStar, _, htraj⟩ := arcSearch_trajectory strict 𝒢
  let Nstar := arcRank (𝒢.dirTae strict) cStar
  have hhalt : arcSearchStep^[Nstar + 1] (arcSearchInit strict 𝒢) = none := by
    rw [Function.iterate_succ_apply']
    rcases htraj Nstar le_rfl with hnone | ⟨s, hs, hval⟩
    · rw [hnone]; rfl
    · rw [hs]
      cases hdone : s.2.2 with
      | true => simp [arcSearchStep, hdone]
      | false => exact absurd (hval.not_done_rank hdone).2 (lt_irrefl _)
  have hr_le : arcSearchRounds strict 𝒢 ≤ Nstar := by
    unfold arcSearchRounds
    exact @Nat.find_min' _ (Classical.decPred _) (exists_arcSearch_halt strict 𝒢) Nstar hhalt
  have hne : arcSearchStep^[n] (arcSearchInit strict 𝒢) ≠ none := by
    cases n with
    | zero => simp [arcSearchInit]
    | succ m => exact arcSearchRounds_min strict 𝒢 (Nat.lt_of_succ_le hn)
  rcases htraj n (hn.trans hr_le) with hnone | ⟨s, hs, hval⟩
  · exact absurd hnone hne
  · exact ⟨s, hs, hval.verts_eq, hval.arcs_eq, hval.result_sub, hval.depth_le, hval.code_lt,
      hval.done_valid⟩

/-- Correctness of `computeDirMinArcMod`: returns a duplicate-free off-diagonal arc list of size
exactly `𝒢.dirTae strict` forming an arc-modification set towards transitivity. -/
theorem computeDirMinArcMod_spec (strict : Bool) (𝒢 : TemporalGraphData) :
    computeDirMinArcMod strict 𝒢 <+ allOffDiagPairs 𝒢.distinctVerts ∧
      (computeDirMinArcMod strict 𝒢).Nodup ∧
      (computeDirMinArcMod strict 𝒢).length = 𝒢.dirTae strict ∧
      Digraph.IsArcModificationSet (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {p | (p.1.1, p.2.1) ∈ computeDirMinArcMod strict 𝒢} := by
  classical
  obtain ⟨s, hs, _, _, hsub, hd_le, _, hdone_val⟩ := arcSearch_state_at_le strict 𝒢 le_rfl
  have hnext := arcSearchRounds_spec strict 𝒢
  rw [Function.iterate_succ_apply', hs] at hnext
  have hdone : s.2.2 = true := by
    by_contra hnd
    have hnd' : s.2.2 = false := Bool.eq_false_iff.mpr hnd
    unfold arcSearchStep at hnext
    simp only [Option.elim_some, hnd', Bool.false_eq_true, ↓reduceIte] at hnext
    split_ifs at hnext
  obtain ⟨hlen_le, hmod⟩ := hdone_val hdone
  have hfin : computeDirMinArcMod strict 𝒢 = s.2.1 := by
    simp [computeDirMinArcMod, hs, arcSearchFinArcs]
  rw [hfin]
  have hndM : s.2.1.Nodup := hsub.nodup (nodup_allOffDiagPairs 𝒢.nodup_distinctVerts)
  have hge : 𝒢.dirTae strict ≤ s.2.1.length := by
    let F : Finset ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices}) :=
      Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ s.2.1
    have hFset : (F : Set ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices})) =
        {p : {v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices} | (p.1.1, p.2.1) ∈ s.2.1} := by
      ext p; simp [F]
    have hle_card := Digraph.transitivityArcModDist_le_card (hFset.symm ▸ hmod)
    have hmap : F.map (pairValEmb 𝒢) ⊆ s.2.1.toFinset := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
    calc 𝒢.dirTae strict
        ≤ F.card := hle_card
      _ = (F.map (pairValEmb 𝒢)).card := (Finset.card_map _).symm
      _ ≤ s.2.1.toFinset.card := Finset.card_le_card hmap
      _ = s.2.1.length := List.toFinset_card_of_nodup hndM
  exact ⟨hsub, hndM, le_antisymm (hlen_le.trans hd_le) hge, hmod⟩

theorem computeDirArcModEndpoints_eq (strict : Bool) (𝒢 : TemporalGraphData) :
    computeDirArcModEndpoints strict 𝒢 =
      arcListEndpoints 𝒢.distinctVerts (computeDirMinArcMod strict 𝒢) := by
  obtain ⟨s, hs, hv, _, _, _, _, _⟩ := arcSearch_state_at_le strict 𝒢 le_rfl
  simp [computeDirArcModEndpoints, computeDirMinArcMod, hs, arcSearchFinEndpoints,
    arcSearchFinArcs, hv]

theorem computeDirArcModEndpoints_spec (strict : Bool) (𝒢 : TemporalGraphData) :
    computeDirArcModEndpoints strict 𝒢 <+ 𝒢.distinctVerts ∧
      (computeDirArcModEndpoints strict 𝒢).toFinset.card ≤ 2 * 𝒢.dirTae strict ∧
      Digraph.IsInherentTransitivityModulator
        (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ computeDirArcModEndpoints strict 𝒢} := by
  classical
  rw [computeDirArcModEndpoints_eq]
  obtain ⟨hsubM, hndM, hlenM, hmodM⟩ := computeDirMinArcMod_spec strict 𝒢
  set M := computeDirMinArcMod strict 𝒢
  set B := arcListEndpoints 𝒢.distinctVerts M
  refine ⟨List.filter_sublist, ?_, ?_⟩
  · have hsub_fin : B.toFinset ⊆ M.toFinset.image Prod.fst ∪ M.toFinset.image Prod.snd := by
      intro x hx
      simp only [B, arcListEndpoints, List.mem_toFinset, List.mem_filter, List.any_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union, Finset.mem_image] at hx ⊢
      obtain ⟨_, e, he, rfl | rfl⟩ := hx
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr ⟨e, he, rfl⟩
    calc B.toFinset.card
        ≤ (M.toFinset.image Prod.fst ∪ M.toFinset.image Prod.snd).card :=
          Finset.card_le_card hsub_fin
      _ ≤ (M.toFinset.image Prod.fst).card + (M.toFinset.image Prod.snd).card :=
          Finset.card_union_le _ _
      _ ≤ M.toFinset.card + M.toFinset.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * M.length := by rw [List.toFinset_card_of_nodup hndM, two_mul]
      _ = 2 * 𝒢.dirTae strict := by rw [hlenM]
  · rw [Digraph.isInherentTransitivityModulator_iff]
    refine ⟨{p | (p.1.1, p.2.1) ∈ M}, ?_, hmodM⟩
    rintro ⟨u, v⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_ofPred_eq, B, arcListEndpoints, List.mem_filter,
      TemporalGraphData.mem_distinctVerts, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨u.2, (u.1, v.1), hp, Or.inl rfl⟩, ⟨v.2, (u.1, v.1), hp, Or.inr rfl⟩⟩

private theorem length_encNat_lt_pow_three' {c d : ℕ} (hc : c < 3 ^ d) :
    (encNat c).length ≤ 2 * d := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  refine Nat.size_le.mpr (hc.trans_le ?_)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) d

private theorem exists_computableInTimeO_arcSearchFin {β : Type} {encOut : β ↪ List Bool}
    (strict : Bool) {fin : Option ArcSearchTuple → β}
    (hfin : ComputableInPolyTime fin (encOption encArcSearchTuple) encOut) :
    ∃ E : ℕ, ComputableInTimeO
      (fun 𝒢 ↦ fin (arcSearchStep^[arcSearchRounds strict 𝒢] (arcSearchInit strict 𝒢)))
      encTemporalGraphData encOut
      (fun 𝒢 ↦ (3 : ℝ) ^ (𝒢.dirTae strict) * ((encTemporalGraphData 𝒢).length + 1) ^ E) := by
  obtain ⟨cA, dA, hA_len⟩ := (computableInPolyTime_dirReachArcs strict).polyBounded_length.exists_le
  obtain ⟨cV, dV, hV_len⟩ :=
    TemporalGraphData.computableInPolyTime_distinctVerts.polyBounded_length.exists_le
  obtain ⟨cO, dO, hOff_len⟩ :=
    (computableInPolyTime_allOffDiagPairs.comp
      TemporalGraphData.computableInPolyTime_distinctVerts).polyBounded_length.exists_le
  let stateBound : TemporalGraphData → ℕ := fun 𝒢 ↦
    16 * (cV * ((encTemporalGraphData 𝒢).length + 1) ^ dV +
      cA * ((encTemporalGraphData 𝒢).length + 1) ^ dA +
      cO * ((encTemporalGraphData 𝒢).length + 1) ^ dO + 4)
  have hpolyL : PolyBounded (fun 𝒢 ↦ (encTemporalGraphData 𝒢).length) stateBound := by
    dsimp only [stateBound]
    growth_poly
  obtain ⟨cL, dL, hL_le⟩ := hpolyL.exists_le
  have hl_inv : ∀ (𝒢 : TemporalGraphData) (n : ℕ), n ≤ arcSearchRounds strict 𝒢 →
      (encOption encArcSearchTuple (arcSearchStep^[n] (arcSearchInit strict 𝒢))).length ≤
        stateBound 𝒢 := by
    intro 𝒢 n hn
    obtain ⟨s, hs, hv, ha, hres, hd, hc, _⟩ := arcSearch_state_at_le strict 𝒢 hn
    rw [hs, encOption_some, List.length_cons]
    have hV1 : (encList encNat s.1.1.1).length ≤
        cV * ((encTemporalGraphData 𝒢).length + 1) ^ dV := hv ▸ hV_len 𝒢
    have hA1 : (encList (encPair encNat encNat) s.1.1.2).length ≤
        cA * ((encTemporalGraphData 𝒢).length + 1) ^ dA := ha ▸ hA_len 𝒢
    have hR1 : (encList (encPair encNat encNat) s.2.1).length ≤
        cO * ((encTemporalGraphData 𝒢).length + 1) ^ dO :=
      (length_encList_sublist (encPair encNat encNat) hres).trans (hOff_len 𝒢)
    have hdCap : s.1.2.1 ≤ cO * ((encTemporalGraphData 𝒢).length + 1) ^ dO :=
      hd.trans ((dirTae_le_length_allOffDiagPairs strict 𝒢).trans
        ((length_le_length_encList (encPair encNat encNat) _).trans (hOff_len 𝒢)))
    have hD1 : (encUnary s.1.2.1).length ≤ cO * ((encTemporalGraphData 𝒢).length + 1) ^ dO := by
      simpa [encUnary_apply] using hdCap
    have hC1 : (encNat s.1.2.2).length ≤
        2 * (cO * ((encTemporalGraphData 𝒢).length + 1) ^ dO) :=
      (length_encNat_lt_pow_three' hc).trans (Nat.mul_le_mul_left 2 hdCap)
    have hB1 : (encBool s.2.2).length = 1 := by simp
    dsimp only [encArcSearchTuple, stateBound]
    enc_len
  have hne_inv : ∀ (𝒢 : TemporalGraphData) (n : ℕ), n < arcSearchRounds strict 𝒢 →
      encOption encArcSearchTuple (arcSearchStep^[n + 1] (arcSearchInit strict 𝒢)) ≠ [] := by
    intro 𝒢 n hn hnil
    exact arcSearchRounds_min strict 𝒢 hn
      ((encOption encArcSearchTuple).injective
        (hnil.trans (encOption_none (enc := encArcSearchTuple)).symm))
  have hnil_inv : ∀ 𝒢 : TemporalGraphData,
      encOption encArcSearchTuple
        (arcSearchStep^[arcSearchRounds strict 𝒢 + 1] (arcSearchInit strict 𝒢)) = [] := by
    intro 𝒢
    rw [arcSearchRounds_spec, encOption_none]
  obtain ⟨cTM, dTM, hTM⟩ := exists_computableInTimeAndSpace_iterateWhile
    (computableInPolyTime_arcSearchInit strict)
    computableInPolyTime_arcSearchStep
    hfin hl_inv hne_inv hnil_inv
  let E := max dL 1 * dTM
  let C_poly := (cL + 2) ^ dTM
  refine ⟨E, 3 * cTM * C_poly, _, _, fun 𝒢 ↦ ?_, hTM⟩
  have hr_bound : (arcSearchRounds strict 𝒢 : ℝ) + 1 ≤ 3 * (3 : ℝ) ^ (𝒢.dirTae strict) := by
    have hr := arcSearchRounds_le strict 𝒢
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (𝒢.dirTae strict) := one_le_pow₀ (by norm_num)
    have hr' : (arcSearchRounds strict 𝒢 : ℝ) ≤ 2 * (3 : ℝ) ^ (𝒢.dirTae strict) := by
      exact_mod_cast hr
    linarith
  have hbase_le : stateBound 𝒢 + (encTemporalGraphData 𝒢).length + 1 ≤
      (cL + 2) * ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1 := by
    have h1 := hL_le 𝒢
    have h2 : ((encTemporalGraphData 𝒢).length + 1) ^ dL ≤
        ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have h3 : (encTemporalGraphData 𝒢).length + 1 ≤
        ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1 := by
      calc (encTemporalGraphData 𝒢).length + 1
          = ((encTemporalGraphData 𝒢).length + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    nlinarith
  have hpow_le : (stateBound 𝒢 + (encTemporalGraphData 𝒢).length + 1) ^ dTM ≤
      C_poly * ((encTemporalGraphData 𝒢).length + 1) ^ E := by
    calc (stateBound 𝒢 + (encTemporalGraphData 𝒢).length + 1) ^ dTM
        ≤ ((cL + 2) * ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1) ^ dTM :=
          Nat.pow_le_pow_left hbase_le dTM
      _ = C_poly * ((encTemporalGraphData 𝒢).length + 1) ^ E := by
          dsimp only [C_poly, E]; rw [Nat.mul_pow, ← Nat.pow_mul]
  have hpow_real :
      (((stateBound 𝒢 : ℝ) + (encTemporalGraphData 𝒢).length + 1)) ^ dTM ≤
        (C_poly : ℝ) * (((encTemporalGraphData 𝒢).length : ℝ) + 1) ^ E := by
    exact_mod_cast hpow_le
  push_cast
  have hmul1 := mul_le_mul hr_bound hpow_real (by positivity) (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hmul1 (Nat.cast_nonneg cTM)
  linarith [show (0 : ℝ) ≤ 3 * cTM * C_poly by positivity]

/-- Minimum-size arc-modification set is computable in time
$3^{\delta_{\mathrm{am}}} \cdot |\mathcal{G}|^{\mathcal{O}(1)}$. -/
theorem computableInTimeO_computeDirMinArcMod (strict : Bool) :
    ∃ E : ℕ, ComputableInTimeO (computeDirMinArcMod strict) encTemporalGraphData
      (encList (encPair encNat encNat))
      (fun 𝒢 ↦ (3 : ℝ) ^ (𝒢.dirTae strict) * ((encTemporalGraphData 𝒢).length + 1) ^ E) :=
  exists_computableInTimeO_arcSearchFin strict computableInPolyTime_arcSearchFinArcs

/-- Minimum-size arc-modification set for undirected `𝒢`. -/
noncomputable def computeMinArcMod (strict : Bool) (𝒢 : TemporalGraphData) :
    List (ℕ × ℕ) :=
  computeDirMinArcMod strict 𝒢.symmetrizeSnapshots

/-- `computeDirArcModEndpoints strict` runs in time
$4^{\delta_{\mathrm{am}}} \cdot |\mathcal{G}|^{\mathcal{O}(1)}$. -/
theorem computableInTimeO_computeDirArcModEndpoints (strict : Bool) :
    ∃ E : ℕ, ComputableInTimeO (computeDirArcModEndpoints strict) encTemporalGraphData
      (encList encNat)
      (fun 𝒢 ↦ (4 : ℝ) ^ (𝒢.dirTae strict) * ((encTemporalGraphData 𝒢).length + 1) ^ E) := by
  obtain ⟨E, h⟩ :=
    exists_computableInTimeO_arcSearchFin strict computableInPolyTime_arcSearchFinEndpoints
  refine ⟨E, h.mono 1 (fun 𝒢 ↦ ?_) (fun _ ↦ by positivity)⟩
  have hp : (3 : ℝ) ^ (𝒢.dirTae strict) ≤ (4 : ℝ) ^ (𝒢.dirTae strict) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hm := mul_le_mul_of_nonneg_right hp
    (by positivity : (0 : ℝ) ≤ (((encTemporalGraphData 𝒢).length : ℝ) + 1) ^ E)
  push_cast
  linarith

/-! ### Corollary (`Main-Transitivity.tex:934`): `Open-TCC` in $4^{\delta_{\mathrm{am}}}$ Time -/

/-- **Corollary (`Main-Transitivity.tex:934`, directed)**:
directed `Open-TCC` (both strict and non-strict) can be solved in time
$4^{\delta_{\mathrm{am}}} \cdot |I|^{\mathcal{O}(1)}$. -/
theorem decidableInTimeO_dirOpenTCC_tae (strict : Bool) :
    ∃ E : ℕ, DecidableInTimeO (DirOpenTCC strict) encTCCInstance
      (fun I ↦ (4 : ℝ) ^ (I.tgraph.dirTae strict) * ((encTCCInstance I).length + 1) ^ E) := by
  obtain ⟨E₁, hmod⟩ := computableInTimeO_computeDirArcModEndpoints strict
  refine decidableInTimeO_dirOpenTCC_of_modulator_builder strict (by norm_num : (2 : ℝ) ≤ 4) hmod
    (fun 𝒢 ↦ (computeDirArcModEndpoints_spec strict 𝒢).1)
    (fun 𝒢 ↦ (computeDirArcModEndpoints_spec strict 𝒢).2.2.isTransitivityModulator)
    (fun 𝒢 ↦ ?_)
  have hcard := (computeDirArcModEndpoints_spec strict 𝒢).2.1
  calc (2 : ℝ) ^ (computeDirArcModEndpoints strict 𝒢).toFinset.card
      ≤ (2 : ℝ) ^ (2 * 𝒢.dirTae strict) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard
    _ = ((2 : ℝ) ^ 2) ^ (𝒢.dirTae strict) := pow_mul 2 2 (𝒢.dirTae strict)
    _ = (4 : ℝ) ^ (𝒢.dirTae strict) := by norm_num

/-- Exponential-rate form of Corollary L934 (directed): base-$2$ exponent $2$
($2^{2 \delta_{\mathrm{am}}} = 4^{\delta_{\mathrm{am}}}$). -/
theorem decidableInExpTime_dirOpenTCC_tae (strict : Bool) :
    DecidableInExpTime (DirOpenTCC strict) encTCCInstance (fun I ↦ I.tgraph.dirTae strict) 2 := by
  obtain ⟨E, h⟩ := decidableInTimeO_dirOpenTCC_tae strict
  refine ⟨E, h.mono 1 (fun I ↦ ?_) (fun _ ↦ by positivity)⟩
  push_cast
  have h4 : (2 : ℝ) ^ ((2 : ℝ) * (I.tgraph.dirTae strict : ℝ)) =
      (4 : ℝ) ^ (I.tgraph.dirTae strict) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  rw [one_mul, h4]
  linarith

/-- Directed `Open-TCC` belongs to `FPT` parameterized by `dirTae`. -/
theorem dirOpenTCC_mem_FPT_tae (strict : Bool) :
    DirOpenTCC strict ∈ FPT encTCCInstance (fun I ↦ I.tgraph.dirTae strict) :=
  (decidableInExpTime_dirOpenTCC_tae strict).mem_FPT

private def symTCCInstArc (I : TCCInstance) : TCCInstance :=
  ⟨I.tgraph.symmetrizeSnapshots, I.k⟩

private theorem computableInPolyTime_symTCCInstArc :
    ComputableInPolyTime symTCCInstArc encTCCInstance encTCCInstance := by
  convert encTCCInstance_mk_polyTime
    (TemporalGraphData.computableInPolyTime_symmetrizeSnapshots.comp
      (encTCCInstance_tgraph_polyTime id'))
    (encTCCInstance_k_polyTime id') using 1
  funext _
  rfl

/-- Exponential-rate form of Corollary L934 (undirected): base-$2$ exponent $2$. -/
theorem decidableInExpTime_openTCC_tae (strict : Bool) :
    DecidableInExpTime (OpenTCC strict) encTCCInstance (fun I ↦ I.tgraph.tae strict) 2 := by
  obtain ⟨E, hdir⟩ := decidableInExpTime_dirOpenTCC_tae strict
  obtain ⟨g, hgA, hgT⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hdir
  have hgExp : ComputableInExpTime g encTCCInstance encBool
      (fun I ↦ I.tgraph.dirTae strict) 2 :=
    ⟨E, hgT.mono 1 (fun _ ↦ by push_cast; linarith) (fun _ ↦ by positivity)⟩
  obtain ⟨E', hcompO⟩ := hgExp.of_reduction (μA := fun I ↦ I.tgraph.tae strict)
    computableInPolyTime_symTCCInstArc (c := 1)
    (fun I ↦ by
      dsimp only [symTCCInstArc]
      rw [← TemporalGraphData.tae_eq_dirTae_symmetrizeSnapshots]
      omega)
    (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨E', decidableInTimeO_iff_exists_computableInTimeO.mpr ⟨g ∘ symTCCInstArc, fun I ↦ ?_,
    hcompO.mono 1 (fun _ ↦ by push_cast; rw [one_mul, one_mul]; linarith)
      (fun _ ↦ by positivity)⟩⟩
  rw [Function.comp_apply, ← hgA (symTCCInstArc I)]
  exact mem_OpenTCC_iff_symmetrizeSnapshots

/-- **Corollary (`Main-Transitivity.tex:934`, undirected)**:
undirected `Open-TCC` (both strict and non-strict) can be solved in time
$4^{\delta_{\mathrm{am}}} \cdot |I|^{\mathcal{O}(1)}$. -/
theorem decidableInTimeO_openTCC_tae (strict : Bool) :
    ∃ E : ℕ, DecidableInTimeO (OpenTCC strict) encTCCInstance
      (fun I ↦ (4 : ℝ) ^ (I.tgraph.tae strict) * ((encTCCInstance I).length + 1) ^ E) := by
  obtain ⟨E, h⟩ := decidableInExpTime_openTCC_tae strict
  refine ⟨E, h.mono 1 (fun I ↦ ?_) (fun _ ↦ by positivity)⟩
  push_cast
  have h4 : (2 : ℝ) ^ ((2 : ℝ) * (I.tgraph.tae strict : ℝ)) =
      (4 : ℝ) ^ (I.tgraph.tae strict) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  rw [one_mul, h4]
  linarith

/-- Undirected `Open-TCC` belongs to `FPT` parameterized by `tae`. -/
theorem openTCC_mem_FPT_tae (strict : Bool) :
    OpenTCC strict ∈ FPT encTCCInstance (fun I ↦ I.tgraph.tae strict) :=
  (decidableInExpTime_openTCC_tae strict).mem_FPT

end Papers.arxiv_2406_19514
