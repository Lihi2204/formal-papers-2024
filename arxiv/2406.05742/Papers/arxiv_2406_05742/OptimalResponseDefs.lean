module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2406_05742.Defs
import CslibFrontier.Tactic.EncLen
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Optimal Response: Problem Definitions and Verifier Soundness/Completeness

This module defines the **Optimal Response** decision problem from Section 2 and Section 3 of
*A Little Aggression Goes a Long Way* (`arXiv:2406.05742`), together with its bipartite and
connected equal-budget bipartite restrictions, and establishes soundness and completeness of
bitmask-based polynomial-time verifiers for all three.

## Main definitions

* `Papers.arxiv_2406_05742.OptimalResponseInstance`,
  `Papers.arxiv_2406_05742.encOptimalResponseInstance`: encoded instances of Optimal Response.
* `Papers.arxiv_2406_05742.evalResponse`: exact alternating attack-phase execution of Lata's
  attack sequence `τ` against Raj's fixed attack plan `σ`.
* `Papers.arxiv_2406_05742.OptimalResponse`: the Optimal Response decision problem.
* `Papers.arxiv_2406_05742.BipartiteOptimalResponse`: restriction to bipartite graphs.
* `Papers.arxiv_2406_05742.ConnectedEqualBudgetBipartiteOptimalResponse`: restriction to connected
  bipartite graphs with equal budgets `T_L = T_R`.

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

open Cslib.Complexity Turing.MultiTapeTM

/-- An instance of **Optimal Response** (`arXiv:2406.05742`, Section 2): a graph `graph`, troop
budgets `budgetLata` and `budgetRaj`, troop tables `lataTroops` and `rajTroops`, and Raj's fixed
attack plan `rajPlan`. -/
@[ext]
structure OptimalResponseInstance where
  /-- The underlying finite graph. -/
  graph : Cslib.Complexity.Graph
  /-- Lata's troop budget `T_L`. -/
  budgetLata : ℕ
  /-- Raj's troop budget `T_R`. -/
  budgetRaj : ℕ
  /-- Lata's troop assignment as `(vertex, count)` entries. -/
  lataTroops : List (ℕ × ℕ)
  /-- Raj's troop assignment as `(vertex, count)` entries. -/
  rajTroops : List (ℕ × ℕ)
  /-- Raj's predetermined attack sequence `σ`. -/
  rajPlan : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Polynomial-time binary encoding of `OptimalResponseInstance`. -/
enc_structure encOptimalResponseInstance : OptimalResponseInstance where
  graph : encGraph,
  budgetLata : encNat,
  budgetRaj : encNat,
  lataTroops : (encList (encPair encNat encNat)),
  rajTroops : (encList (encPair encNat encNat)),
  rajPlan : (encList encNat)

attribute [local fun_prop] encOptimalResponseInstance_graph_polyTime
  encOptimalResponseInstance_budgetLata_polyTime
  encOptimalResponseInstance_budgetRaj_polyTime
  encOptimalResponseInstance_lataTroops_polyTime
  encOptimalResponseInstance_rajTroops_polyTime
  encOptimalResponseInstance_rajPlan_polyTime
  encOptimalResponseInstance_mk_polyTime

/-- Troop count assigned to vertex `v` by an association list `l` (summing entries for `v`). -/
@[expose]
def lookupTroops (l : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((l.filter fun p => p.1 == v).map Prod.snd).sum

theorem lookupTroops_eq_sum_filter (l : List (ℕ × ℕ)) (v : ℕ) :
    lookupTroops l v = ((l.filter fun p => p.1 == v).map Prod.snd).sum := rfl

/-- Lata's troop placement function `f₁` on the declared vertices of `x.graph`. -/
@[expose]
def OptimalResponseInstance.fLata (x : OptimalResponseInstance) :
    {v // v ∈ x.graph.vertices} → ℕ :=
  fun v => lookupTroops x.lataTroops v.1

theorem OptimalResponseInstance.fLata_eq (x : OptimalResponseInstance)
    (v : {v // v ∈ x.graph.vertices}) :
    x.fLata v = lookupTroops x.lataTroops v.1 := rfl

/-- Raj's troop placement function `f₂` on the declared vertices of `x.graph`. -/
@[expose]
def OptimalResponseInstance.fRaj (x : OptimalResponseInstance) :
    {v // v ∈ x.graph.vertices} → ℕ :=
  fun v => lookupTroops x.rajTroops v.1

theorem OptimalResponseInstance.fRaj_eq (x : OptimalResponseInstance)
    (v : {v // v ∈ x.graph.vertices}) :
    x.fRaj v = lookupTroops x.rajTroops v.1 := rfl

/-- Execute Raj's remaining attack plan `σ` once Lata has no further valid attacks: each planned
attack clears Lata's troops at `i` if `i` is a declared vertex currently vulnerable to Raj, and is
otherwise skipped. -/
@[expose]
noncomputable def evalRajSuffix {G : Cslib.Complexity.Graph}
    (f₁ f₂ : {v // v ∈ G.vertices} → ℕ) : List ℕ → ({v // v ∈ G.vertices} → ℕ)
  | [] => f₁
  | i :: σ' =>
      let f₁' :=
        if hi : i ∈ G.vertices then
          @ite _ (IsVulnerableTo G.induced .raj f₁ f₂ ⟨i, hi⟩) (Classical.propDecidable _)
            (clearAt f₁ ⟨i, hi⟩) f₁
        else f₁
      evalRajSuffix f₁' f₂ σ'

@[simp]
theorem evalRajSuffix_nil {G : Cslib.Complexity.Graph} (f₁ f₂ : {v // v ∈ G.vertices} → ℕ) :
    evalRajSuffix f₁ f₂ [] = f₁ := rfl

theorem evalRajSuffix_cons {G : Cslib.Complexity.Graph} (f₁ f₂ : {v // v ∈ G.vertices} → ℕ)
    (i : ℕ) (σ' : List ℕ) :
    evalRajSuffix f₁ f₂ (i :: σ') =
      evalRajSuffix
        (if hi : i ∈ G.vertices then
          @ite _ (IsVulnerableTo G.induced .raj f₁ f₂ ⟨i, hi⟩) (Classical.propDecidable _)
            (clearAt f₁ ⟨i, hi⟩) f₁
        else f₁) f₂ σ' := rfl

/-- Execute Lata's attack sequence `τ` interleaved with Raj's fixed plan `σ` on `G.induced`.
Returns `some (f₁', f₂')` iff every attack in `τ` targets a declared vertex currently vulnerable to
Lata and Lata has no vulnerable enemy vertices left once `τ` ends; each entry in `σ` is executed if
currently vulnerable to Raj and skipped otherwise. -/
@[expose]
noncomputable def evalResponse {G : Cslib.Complexity.Graph}
    (f₁ f₂ : {v // v ∈ G.vertices} → ℕ) :
    List ℕ → List ℕ → Option (({v // v ∈ G.vertices} → ℕ) × ({v // v ∈ G.vertices} → ℕ))
  | [], σ =>
      @ite _ (∀ v, ¬ IsVulnerableTo G.induced .lata f₁ f₂ v) (Classical.propDecidable _)
        (some (evalRajSuffix f₁ f₂ σ, f₂)) none
  | j :: τ', σ =>
      if hj : j ∈ G.vertices then
        @ite _ (IsVulnerableTo G.induced .lata f₁ f₂ ⟨j, hj⟩) (Classical.propDecidable _)
          (let f₂' := clearAt f₂ ⟨j, hj⟩
           match σ with
           | [] => evalResponse f₁ f₂' τ' []
           | i :: σ' =>
               let f₁' :=
                 if hi : i ∈ G.vertices then
                   @ite _ (IsVulnerableTo G.induced .raj f₁ f₂' ⟨i, hi⟩)
                     (Classical.propDecidable _) (clearAt f₁ ⟨i, hi⟩) f₁
                 else f₁
               evalResponse f₁' f₂' τ' σ')
          none
      else none

theorem evalResponse_nil {G : Cslib.Complexity.Graph} (f₁ f₂ : {v // v ∈ G.vertices} → ℕ)
    (σ : List ℕ) :
    evalResponse f₁ f₂ [] σ =
      @ite _ (∀ v, ¬ IsVulnerableTo G.induced .lata f₁ f₂ v) (Classical.propDecidable _)
        (some (evalRajSuffix f₁ f₂ σ, f₂)) none := rfl

theorem evalResponse_cons {G : Cslib.Complexity.Graph} (f₁ f₂ : {v // v ∈ G.vertices} → ℕ)
    (j : ℕ) (τ' σ : List ℕ) :
    evalResponse f₁ f₂ (j :: τ') σ =
      if hj : j ∈ G.vertices then
        @ite _ (IsVulnerableTo G.induced .lata f₁ f₂ ⟨j, hj⟩) (Classical.propDecidable _)
          (let f₂' := clearAt f₂ ⟨j, hj⟩
           match σ with
           | [] => evalResponse f₁ f₂' τ' []
           | i :: σ' =>
               let f₁' :=
                 if hi : i ∈ G.vertices then
                   @ite _ (IsVulnerableTo G.induced .raj f₁ f₂' ⟨i, hi⟩)
                     (Classical.propDecidable _) (clearAt f₁ ⟨i, hi⟩) f₁
                 else f₁
               evalResponse f₁' f₂' τ' σ')
          none
      else none := rfl

theorem evalResponse_cons_nil {G : Cslib.Complexity.Graph} (f₁ f₂ : {v // v ∈ G.vertices} → ℕ)
    (j : ℕ) (τ' : List ℕ) :
    evalResponse f₁ f₂ (j :: τ') [] =
      if hj : j ∈ G.vertices then
        @ite _ (IsVulnerableTo G.induced .lata f₁ f₂ ⟨j, hj⟩) (Classical.propDecidable _)
          (evalResponse f₁ (clearAt f₂ ⟨j, hj⟩) τ' []) none
      else none := rfl

theorem evalResponse_cons_cons {G : Cslib.Complexity.Graph} (f₁ f₂ : {v // v ∈ G.vertices} → ℕ)
    (j : ℕ) (τ' : List ℕ) (i : ℕ) (σ' : List ℕ) :
    evalResponse f₁ f₂ (j :: τ') (i :: σ') =
      if hj : j ∈ G.vertices then
        @ite _ (IsVulnerableTo G.induced .lata f₁ f₂ ⟨j, hj⟩) (Classical.propDecidable _)
          (let f₂' := clearAt f₂ ⟨j, hj⟩
           let f₁' :=
             if hi : i ∈ G.vertices then
               @ite _ (IsVulnerableTo G.induced .raj f₁ f₂' ⟨i, hi⟩)
                 (Classical.propDecidable _) (clearAt f₁ ⟨i, hi⟩) f₁
             else f₁
           evalResponse f₁' f₂' τ' σ')
          none
      else none := rfl

/-- The **Optimal Response** decision problem (`arXiv:2406.05742`, Section 2). -/
@[expose]
def OptimalResponse : Set OptimalResponseInstance :=
  {x | IsTroopPlacement x.budgetLata x.budgetRaj x.fLata x.fRaj ∧
    ∃ τ : List ℕ, ∃ f₁' f₂',
      evalResponse x.fLata x.fRaj τ x.rajPlan = some (f₁', f₂') ∧
        boardOutcome f₁' f₂' = .lataWin}

/-- **Optimal Response** restricted to bipartite graphs (`arXiv:2406.05742`, Theorem `thm:or`). -/
@[expose]
def BipartiteOptimalResponse : Set OptimalResponseInstance :=
  {x | x.graph.induced.IsBipartite ∧ x ∈ OptimalResponse}

/-- **Optimal Response** restricted to connected bipartite graphs with equal budgets `T_L = T_R`
(`arXiv:2406.05742`, Section 3 Remark). -/
@[expose]
def ConnectedEqualBudgetBipartiteOptimalResponse : Set OptimalResponseInstance :=
  {x | x.graph.induced.Connected ∧ x.budgetLata = x.budgetRaj ∧
    x.graph.induced.IsBipartite ∧ x ∈ OptimalResponse}

/-! ### Bitmask-based verifiers (used in `OptimalResponseNP`) -/

/-- Clear bit `idx` in a Boolean mask `b` while preserving its exact length. -/
@[expose]
def clearBit (b : List Bool) (idx : ℕ) : List Bool :=
  (List.range b.length).map fun i => if i == idx then false else b.getD i false

theorem clearBit_length (b : List Bool) (idx : ℕ) :
    (clearBit b idx).length = b.length := by
  simp [clearBit]

private theorem clearBit_getD {b : List Bool} {idx j : ℕ} (hj : j < b.length) :
    (clearBit b idx).getD j false = if j = idx then false else b.getD j false := by
  have hlt : j < (clearBit b idx).length := by rw [clearBit_length]; exact hj
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [clearBit, List.getElem_map, List.getElem_range]
  by_cases h : j = idx <;> simp [h]

/-- Neighbor troop sum computed from an alive bitmask. -/
@[expose]
def maskNeighborSum (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    (alive : List Bool) (i : ℕ) : ℕ :=
  let vs := G.distinctVertices
  let vi := vs.getD i 0
  ((List.range vs.length).map fun j =>
    if G.adjBool vi (vs.getD j 0) && alive.getD j false then
      lookupTroops troops (vs.getD j 0)
    else 0).sum

/-- Surviving territory count computed from an alive bitmask. -/
@[expose]
def maskTerritories (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    (alive : List Bool) : ℕ :=
  let vs := G.distinctVertices
  (List.range vs.length).countP fun i =>
    alive.getD i false && decide (0 < lookupTroops troops (vs.getD i 0))

/-- Surviving total troops computed from an alive bitmask. -/
@[expose]
def maskTotalTroops (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    (alive : List Bool) : ℕ :=
  let vs := G.distinctVertices
  ((List.range vs.length).map fun i =>
    if alive.getD i false then lookupTroops troops (vs.getD i 0) else 0).sum

/-- Executable vulnerability test for Lata against vertex index `i`. -/
@[expose]
def isVulnLataBool (x : OptimalResponseInstance) (aliveL aliveR : List Bool)
    (i : ℕ) : Bool :=
  let vs := x.graph.distinctVertices
  let t := if aliveR.getD i false then lookupTroops x.rajTroops (vs.getD i 0) else 0
  decide (i < vs.length) && decide (0 < t) &&
    decide (t < maskNeighborSum x.graph x.lataTroops aliveL i)

/-- Executable vulnerability test for Raj against vertex index `i`. -/
@[expose]
def isVulnRajBool (x : OptimalResponseInstance) (aliveL aliveR : List Bool)
    (i : ℕ) : Bool :=
  let vs := x.graph.distinctVertices
  let t := if aliveL.getD i false then lookupTroops x.lataTroops (vs.getD i 0) else 0
  decide (i < vs.length) && decide (0 < t) &&
    decide (t < maskNeighborSum x.graph x.rajTroops aliveR i)

/-- Single interleaved attack round in the bitmask verifier. -/
@[expose]
def simStep1 (p : OptimalResponseInstance × List ℕ)
    (st : (List Bool × List Bool) × Bool) (r : ℕ) : (List Bool × List Bool) × Bool :=
  let x := p.1
  let w := p.2
  let aliveL := st.1.1
  let aliveR := st.1.2
  let ok := st.2
  let idxL := w.getD r 0
  let validL := isVulnLataBool x aliveL aliveR idxL
  let aliveR1 := if validL then clearBit aliveR idxL else aliveR
  let ok1 := ok && validL
  let vs := x.graph.distinctVertices
  let vR := x.rajPlan.getD r 0
  let idxR := vs.idxOf vR
  let validR := decide (r < x.rajPlan.length) && isVulnRajBool x aliveL aliveR1 idxR
  let aliveL1 := if validR then clearBit aliveL idxR else aliveL
  ((aliveL1, aliveR1), ok1)

/-- Single post-suffix Raj attack step in the bitmask verifier. -/
@[expose]
def simStep2 (x : OptimalResponseInstance)
    (st : (List Bool × List Bool) × Bool) (vR : ℕ) : (List Bool × List Bool) × Bool :=
  let aliveL := st.1.1
  let aliveR := st.1.2
  let ok := st.2
  let idxR := x.graph.distinctVertices.idxOf vR
  let validR := isVulnRajBool x aliveL aliveR idxR
  let aliveL1 := if validR then clearBit aliveL idxR else aliveL
  ((aliveL1, aliveR), ok)

/-- Executable check that `(x.fLata, x.fRaj)` is a valid `(budgetLata, budgetRaj)` placement. -/
@[expose]
def validPlacementBool (x : OptimalResponseInstance) : Bool :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  let allTrue := List.replicate n true
  decide (maskTotalTroops x.graph x.lataTroops allTrue ≤ x.budgetLata) &&
    decide (maskTotalTroops x.graph x.rajTroops allTrue ≤ x.budgetRaj) &&
    (List.range n).all fun i =>
      let v := vs.getD i 0
      decide (lookupTroops x.lataTroops v = 0) || decide (lookupTroops x.rajTroops v = 0)

/-- Executable NP verifier for `OptimalResponse` given index list `w` of Lata's attacks. -/
@[expose]
def orCheck (p : OptimalResponseInstance × List ℕ) : Bool :=
  let x := p.1
  let w := p.2
  let vs := x.graph.distinctVertices
  let n := vs.length
  let initSt : (List Bool × List Bool) × Bool :=
    ((List.replicate n true, List.replicate n true), true)
  let st1 := (List.range w.length).foldl (simStep1 p) initSt
  let noLataVuln := (List.range n).all fun i => !(isVulnLataBool x st1.1.1 st1.1.2 i)
  let st2 := (x.rajPlan.drop w.length).foldl (simStep2 x) st1
  let terrL := maskTerritories x.graph x.lataTroops st2.1.1
  let terrR := maskTerritories x.graph x.rajTroops st2.1.2
  let trL := maskTotalTroops x.graph x.lataTroops st2.1.1
  let trR := maskTotalTroops x.graph x.rajTroops st2.1.2
  validPlacementBool x && (w.all fun i => decide (i < n)) && st2.2 && noLataVuln &&
    (decide (terrR < terrL) || (decide (terrL = terrR) && decide (trR < trL)))

/-- Executable 2-coloring verifier for `G.induced.IsBipartite`. -/
@[expose]
def bipartiteCheck (G : Cslib.Complexity.Graph) (col : List Bool) : Bool :=
  let vs := G.distinctVertices
  let n := vs.length
  decide (col.length = n) &&
    (List.range n).all fun i =>
      (List.range n).all fun j =>
        !(G.adjBool (vs.getD i 0) (vs.getD j 0)) ||
          decide (col.getD i false ≠ col.getD j false)

/-- Executable shortest-path tree verifier for `G.induced.Connected`. -/
@[expose]
def connectedCheck (G : Cslib.Complexity.Graph) (parent dist : List ℕ) : Bool :=
  let vs := G.distinctVertices
  let n := vs.length
  decide (0 < n) && decide (parent.length = n) && decide (dist.length = n) &&
    decide (dist.getD 0 0 = 0) &&
    (List.range n).all fun i =>
      decide (i = 0) ||
        let p := parent.getD i 0
        decide (p < n) && G.adjBool (vs.getD i 0) (vs.getD p 0) &&
          decide (dist.getD i 0 = dist.getD p 0 + 1)

/-- Executable NP verifier for `BipartiteOptimalResponse`. -/
@[expose]
def bipOrCheck (p : OptimalResponseInstance × (List ℕ × List Bool)) : Bool :=
  bipartiteCheck p.1.graph p.2.2 && orCheck (p.1, p.2.1)

theorem bipOrCheck_eq (p : OptimalResponseInstance × (List ℕ × List Bool)) :
    bipOrCheck p = (bipartiteCheck p.1.graph p.2.2 && orCheck (p.1, p.2.1)) := rfl

/-- Executable NP verifier for `ConnectedEqualBudgetBipartiteOptimalResponse`. -/
@[expose]
def connEqBipOrCheck
    (p : OptimalResponseInstance × ((List ℕ × List Bool) × (List ℕ × List ℕ))) : Bool :=
  connectedCheck p.1.graph p.2.2.1 p.2.2.2 &&
    decide (p.1.budgetLata = p.1.budgetRaj) &&
    bipartiteCheck p.1.graph p.2.1.2 &&
    orCheck (p.1, p.2.1.1)

theorem connEqBipOrCheck_eq
    (p : OptimalResponseInstance × ((List ℕ × List Bool) × (List ℕ × List ℕ))) :
    connEqBipOrCheck p =
      (connectedCheck p.1.graph p.2.2.1 p.2.2.2 &&
        decide (p.1.budgetLata = p.1.budgetRaj) &&
        bipartiteCheck p.1.graph p.2.1.2 &&
        orCheck (p.1, p.2.1.1)) := rfl

theorem simStep1_lengths (p : OptimalResponseInstance × List ℕ)
    (st : (List Bool × List Bool) × Bool) (r : ℕ) :
    (simStep1 p st r).1.1.length = st.1.1.length ∧
      (simStep1 p st r).1.2.length = st.1.2.length := by
  simp only [simStep1]
  split_ifs <;> simp [clearBit_length]

theorem simStep2_lengths (x : OptimalResponseInstance)
    (st : (List Bool × List Bool) × Bool) (vR : ℕ) :
    (simStep2 x st vR).1.1.length = st.1.1.length ∧
      (simStep2 x st vR).1.2.length = st.1.2.length := by
  simp only [simStep2]
  split_ifs <;> simp [clearBit_length]

theorem encList_encUnary_length_le (l : List ℕ) (B : ℕ)
    (hb : ∀ m ∈ l, m ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : a ≤ B := hb a List.mem_cons_self
      have ht := ih fun m hm => hb m (List.mem_cons_of_mem a hm)
      rw [encList_cons, List.length_append, length_frame,
        show (encUnary a).length = a from List.length_replicate,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem encList_encBool_length (b : List Bool) :
    (encList encBool b).length = 3 * b.length := by
  induction b with
  | nil => simp
  | cons a t ih =>
      rw [encList_cons, List.length_append, length_frame, encBool_apply, List.length_singleton,
        List.length_cons, ih]
      omega

theorem length_distinctVertices_le_encOR (x : OptimalResponseInstance) :
    x.graph.distinctVertices.length ≤ (encOptimalResponseInstance x).length := by
  have h1 : x.graph.distinctVertices.length ≤ (encGraph x.graph).length :=
    x.graph.length_distinctVertices_le
  have h2 : (encGraph x.graph).length ≤ (encOptimalResponseInstance x).length := by
    enc_len [encOptimalResponseInstance_apply]
  exact h1.trans h2

/-! ### Soundness and completeness proofs -/

private def maskToFun (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    (alive : List Bool) : {v // v ∈ G.vertices} → ℕ :=
  fun v =>
    if alive.getD (G.distinctVertices.idxOf v.1) false then lookupTroops troops v.1 else 0

private theorem idxOf_getD_distinct (G : Cslib.Complexity.Graph) {i : ℕ}
    (hi : i < G.distinctVertices.length) :
    G.distinctVertices.idxOf (G.distinctVertices.getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact G.nodup_distinctVertices.idxOf_getElem i hi

private theorem idxOf_vertexEquiv (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) :
    G.distinctVertices.idxOf (G.vertexEquiv i).1 = i.1 := by
  rw [Cslib.Complexity.Graph.vertexEquiv_apply]
  exact idxOf_getD_distinct G i.2

private theorem maskToFun_vertexEquiv (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    (alive : List Bool) (i : Fin G.distinctVertices.length) :
    maskToFun G troops alive (G.vertexEquiv i) =
      if alive.getD i.1 false then lookupTroops troops (G.distinctVertices.getD i.1 0) else 0 := by
  unfold maskToFun
  rw [idxOf_vertexEquiv, Cslib.Complexity.Graph.vertexEquiv_apply]

private theorem maskToFun_replicate_true (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ)) :
    maskToFun G troops (List.replicate G.distinctVertices.length true) =
      fun v => lookupTroops troops v.1 := by
  funext v
  have hmem : v.1 ∈ G.distinctVertices := Cslib.Complexity.Graph.mem_distinctVertices.mpr v.2
  have hlt : G.distinctVertices.idxOf v.1 < G.distinctVertices.length :=
    List.idxOf_lt_length_of_mem hmem
  have hget : (List.replicate G.distinctVertices.length true).getD
      (G.distinctVertices.idxOf v.1) false = true := by
    rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp
  unfold maskToFun
  rw [hget]
  rfl

private theorem maskToFun_clearBit (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    {alive : List Bool} (hlen : alive.length = G.distinctVertices.length)
    {idx : ℕ} (hidx : idx < G.distinctVertices.length) :
    maskToFun G troops (clearBit alive idx) =
      clearAt (maskToFun G troops alive) (G.vertexEquiv ⟨idx, hidx⟩) := by
  funext v
  have hmem : v.1 ∈ G.distinctVertices := Cslib.Complexity.Graph.mem_distinctVertices.mpr v.2
  have hvlt : G.distinctVertices.idxOf v.1 < alive.length := by
    rw [hlen]
    exact List.idxOf_lt_length_of_mem hmem
  by_cases hv : v = G.vertexEquiv ⟨idx, hidx⟩
  · subst hv
    unfold maskToFun
    rw [idxOf_vertexEquiv, clearBit_getD (by omega : idx < alive.length)]
    simp
  · have hne : G.distinctVertices.idxOf v.1 ≠ idx := by
      intro heq
      apply hv
      apply Subtype.ext
      rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ hidx]
      have h1 : G.distinctVertices[G.distinctVertices.idxOf v.1]'(by omega) = v.1 :=
        List.getElem_idxOf (by omega)
      have h2 : G.distinctVertices[G.distinctVertices.idxOf v.1]'(by omega) =
          G.distinctVertices[idx]'hidx := by congr 1
      exact (h2.symm.trans h1).symm
    unfold maskToFun
    rw [clearAt_of_ne _ hv, clearBit_getD hvlt]
    simp only [hne, ↓reduceIte]

private theorem sum_range_map_eq_sum_fin {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  rw [Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem countP_range_eq_card_fin {n : ℕ} (p : ℕ → Bool) :
    (List.range n).countP p = (Finset.univ.filter fun i : Fin n => p i.1 = true).card := by
  rw [List.countP_eq_length_filter]
  have hmap : ((List.finRange n).filter fun i : Fin n => p i.1).map Fin.val =
      (List.range n).filter p := by
    have h1 : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    rw [← h1, List.filter_map]
    rfl
  rw [← hmap, List.length_map]
  have hnd : ((List.finRange n).filter fun i : Fin n => p i.1).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem maskTotalTroops_eq (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    (alive : List Bool) :
    maskTotalTroops G troops alive = totalTroops (maskToFun G troops alive) := by
  unfold maskTotalTroops
  rw [totalTroops_eq_sum, sum_range_map_eq_sum_fin]
  refine Fintype.sum_equiv G.vertexEquiv _ _ fun i => ?_
  exact (maskToFun_vertexEquiv G troops alive i).symm

private theorem maskTerritories_eq (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    (alive : List Bool) :
    maskTerritories G troops alive = territories (maskToFun G troops alive) := by
  unfold maskTerritories
  rw [territories_eq_card_filter, countP_range_eq_card_fin]
  refine Finset.card_bij (fun i _ => G.vertexEquiv i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    rw [maskToFun_vertexEquiv, hi.1]
    exact hi.2
  · intro i₁ _ i₂ _ h
    exact G.vertexEquiv.injective h
  · intro v hv
    refine ⟨G.vertexEquiv.symm v, ?_, G.vertexEquiv.apply_symm_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hv ⊢
    have h1 := maskToFun_vertexEquiv G troops alive (G.vertexEquiv.symm v)
    rw [G.vertexEquiv.apply_symm_apply] at h1
    rw [h1] at hv
    cases hb : alive.getD (G.vertexEquiv.symm v).1 false
    · rw [hb] at hv
      simp at hv
    · rw [hb] at hv
      exact ⟨rfl, hv⟩

private theorem maskNeighborSum_eq (G : Cslib.Complexity.Graph) (troops : List (ℕ × ℕ))
    (alive : List Bool) (i : Fin G.distinctVertices.length) :
    maskNeighborSum G troops alive i.1 =
      neighborSum G.induced (maskToFun G troops alive) (G.vertexEquiv i) := by
  classical
  unfold maskNeighborSum
  rw [neighborSum_eq_sum_ite, sum_range_map_eq_sum_fin]
  refine Fintype.sum_equiv G.vertexEquiv _ _ fun j => ?_
  rw [maskToFun_vertexEquiv]
  have hadj : G.adjBool (G.distinctVertices.getD i.1 0) (G.distinctVertices.getD j.1 0) = true ↔
      G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) := by
    rw [Cslib.Complexity.Graph.adjBool_eq_true_iff, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.vertexEquiv_apply, Cslib.Complexity.Graph.vertexEquiv_apply]
  cases ha : G.adjBool (G.distinctVertices.getD i.1 0) (G.distinctVertices.getD j.1 0)
  · have hna : ¬ G.toSimpleGraph.Adj (G.vertexEquiv i).1 (G.vertexEquiv j).1 := by
      intro h
      have := hadj.mpr h
      rw [ha] at this
      exact Bool.false_ne_true this
    simp [hna]
  · have hya : G.toSimpleGraph.Adj (G.vertexEquiv i).1 (G.vertexEquiv j).1 := hadj.mp ha
    simp [hya]

private theorem isVulnLataBool_eq_true_iff (x : OptimalResponseInstance)
    (aliveL aliveR : List Bool) (i : ℕ) :
    isVulnLataBool x aliveL aliveR i = true ↔
      ∃ hi : i < x.graph.distinctVertices.length,
        IsVulnerableTo x.graph.induced .lata
          (maskToFun x.graph x.lataTroops aliveL)
          (maskToFun x.graph x.rajTroops aliveR)
          (x.graph.vertexEquiv ⟨i, hi⟩) := by
  simp only [isVulnLataBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hi, hpos⟩, hlt⟩
    refine ⟨hi, ?_, ?_⟩
    · rw [maskToFun_vertexEquiv]; exact hpos
    · rw [maskToFun_vertexEquiv, ← maskNeighborSum_eq]; exact hlt
  · rintro ⟨hi, hpos, hlt⟩
    rw [maskToFun_vertexEquiv] at hpos hlt
    rw [← maskNeighborSum_eq] at hlt
    exact ⟨⟨hi, hpos⟩, hlt⟩

private theorem isVulnRajBool_eq_true_iff (x : OptimalResponseInstance)
    (aliveL aliveR : List Bool) (i : ℕ) :
    isVulnRajBool x aliveL aliveR i = true ↔
      ∃ hi : i < x.graph.distinctVertices.length,
        IsVulnerableTo x.graph.induced .raj
          (maskToFun x.graph x.lataTroops aliveL)
          (maskToFun x.graph x.rajTroops aliveR)
          (x.graph.vertexEquiv ⟨i, hi⟩) := by
  simp only [isVulnRajBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hi, hpos⟩, hlt⟩
    refine ⟨hi, ?_, ?_⟩
    · rw [maskToFun_vertexEquiv]; exact hpos
    · rw [maskToFun_vertexEquiv, ← maskNeighborSum_eq]; exact hlt
  · rintro ⟨hi, hpos, hlt⟩
    rw [maskToFun_vertexEquiv] at hpos hlt
    rw [← maskNeighborSum_eq] at hlt
    exact ⟨⟨hi, hpos⟩, hlt⟩

private theorem validPlacementBool_iff (x : OptimalResponseInstance) :
    validPlacementBool x = true ↔
      IsTroopPlacement x.budgetLata x.budgetRaj x.fLata x.fRaj := by
  simp only [validPlacementBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, maskTotalTroops_eq, maskToFun_replicate_true]
  change (totalTroops x.fLata ≤ x.budgetLata ∧ totalTroops x.fRaj ≤ x.budgetRaj) ∧
      (∀ i < x.graph.distinctVertices.length,
        lookupTroops x.lataTroops (x.graph.distinctVertices.getD i 0) = 0 ∨
          lookupTroops x.rajTroops (x.graph.distinctVertices.getD i 0) = 0) ↔
    totalTroops x.fLata ≤ x.budgetLata ∧ totalTroops x.fRaj ≤ x.budgetRaj ∧
      ∀ v : {v // v ∈ x.graph.vertices}, x.fLata v = 0 ∨ x.fRaj v = 0
  constructor
  · rintro ⟨⟨hl, hr⟩, hdisj⟩
    refine ⟨hl, hr, fun v => ?_⟩
    let i := x.graph.vertexEquiv.symm v
    have h := hdisj i.1 i.2
    have hv : x.graph.distinctVertices.getD i.1 0 = v.1 := by
      have := Cslib.Complexity.Graph.vertexEquiv_apply x.graph i
      simpa [i] using this.symm
    rw [hv] at h
    exact h
  · rintro ⟨hl, hr, hdisj⟩
    refine ⟨⟨hl, hr⟩, fun i hi => ?_⟩
    have h := hdisj (x.graph.vertexEquiv ⟨i, hi⟩)
    simpa [OptimalResponseInstance.fLata, OptimalResponseInstance.fRaj,
      Cslib.Complexity.Graph.vertexEquiv_apply] using h

private theorem foldl_simStep2_snd (x : OptimalResponseInstance) (σ : List ℕ)
    (st : (List Bool × List Bool) × Bool) :
    (σ.foldl (simStep2 x) st).2 = st.2 := by
  induction σ generalizing st with
  | nil => rfl
  | cons v σ ih => exact ih _

private theorem foldl_simStep2_eq (x : OptimalResponseInstance) (σ : List ℕ)
    (aliveL aliveR : List Bool) (ok : Bool)
    (hl : aliveL.length = x.graph.distinctVertices.length) :
    let res := σ.foldl (simStep2 x) ((aliveL, aliveR), ok)
    maskToFun x.graph x.lataTroops res.1.1 =
      evalRajSuffix (maskToFun x.graph x.lataTroops aliveL)
        (maskToFun x.graph x.rajTroops aliveR) σ ∧
      res.1.2 = aliveR := by
  induction σ generalizing aliveL with
  | nil =>
      simp [evalRajSuffix]
  | cons vR σ' ih =>
      simp only [List.foldl_cons, evalRajSuffix]
      have hlen1 : (simStep2 x ((aliveL, aliveR), ok) vR).1.1.length =
          x.graph.distinctVertices.length := by
        rw [(simStep2_lengths x _ vR).1, hl]
      have hstep_eq : simStep2 x ((aliveL, aliveR), ok) vR =
          (((simStep2 x ((aliveL, aliveR), ok) vR).1.1, aliveR), ok) := rfl
      have hrec := ih (simStep2 x ((aliveL, aliveR), ok) vR).1.1 hlen1
      rw [hstep_eq]
      refine ⟨hrec.1.trans (congrArg (fun f => evalRajSuffix f _ σ') ?_), hrec.2⟩
      simp only [simStep2]
      by_cases hv : vR ∈ x.graph.vertices
      · have hmem : vR ∈ x.graph.distinctVertices :=
          Cslib.Complexity.Graph.mem_distinctVertices.mpr hv
        have hidx : x.graph.distinctVertices.idxOf vR < x.graph.distinctVertices.length :=
          List.idxOf_lt_length_of_mem hmem
        have heqv : x.graph.vertexEquiv ⟨x.graph.distinctVertices.idxOf vR, hidx⟩ = ⟨vR, hv⟩ := by
          apply Subtype.ext
          rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ hidx]
          exact List.getElem_idxOf hidx
        simp only [hv, ↓reduceDIte]
        split_ifs with hvb hvul hvul
        · rw [maskToFun_clearBit x.graph x.lataTroops hl hidx, heqv]
        · obtain ⟨_, hvul'⟩ := (isVulnRajBool_eq_true_iff x aliveL aliveR _).mp hvb
          rw [heqv] at hvul'
          exact (hvul hvul').elim
        · rw [← heqv] at hvul
          have htrue := (isVulnRajBool_eq_true_iff x aliveL aliveR _).mpr ⟨hidx, hvul⟩
          exact (hvb htrue).elim
        · rfl
      · have hnot : vR ∉ x.graph.distinctVertices :=
          mt Cslib.Complexity.Graph.mem_distinctVertices.mp hv
        have hbf : isVulnRajBool x aliveL aliveR (x.graph.distinctVertices.idxOf vR) = false := by
          cases hb : isVulnRajBool x aliveL aliveR (x.graph.distinctVertices.idxOf vR)
          · rfl
          · obtain ⟨hidx, _⟩ := (isVulnRajBool_eq_true_iff x aliveL aliveR _).mp hb
            exact (hnot (List.idxOf_lt_length_iff.mp hidx)).elim
        simp [hv, hbf]

private theorem foldl_simStep1_ok_false (p : OptimalResponseInstance × List ℕ)
    (rs : List ℕ) (aliveL aliveR : List Bool) :
    (rs.foldl (simStep1 p) ((aliveL, aliveR), false)).2 = false := by
  induction rs generalizing aliveL aliveR with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.foldl_cons, simStep1, Bool.false_and]
      exact ih _ _

private theorem range_map_succ_eq (m k : ℕ) :
    (List.range (m + 1)).map (· + k) = k :: (List.range m).map (· + (k + 1)) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  cases i with
  | zero => simp
  | succ i => simp [Nat.add_assoc, Nat.add_comm 1 k]

private theorem drop_eq_getD_cons {α : Type*} [Inhabited α] (l : List α) {k : ℕ}
    (hk : k < l.length) : l.drop k = l.getD k default :: l.drop (k + 1) := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.drop_eq_getElem_cons hk

private theorem simStep1_eq_evalResponse (x : OptimalResponseInstance) (w : List ℕ)
    (hw : ∀ i ∈ w, i < x.graph.distinctVertices.length) :
    ∀ (m k : ℕ), k ≤ w.length → w.length - k = m →
      ∀ (aliveL aliveR : List Bool),
        aliveL.length = x.graph.distinctVertices.length →
        aliveR.length = x.graph.distinctVertices.length →
        let st1 := ((List.range m).map (· + k)).foldl (simStep1 (x, w))
          ((aliveL, aliveR), true)
        let noLataVuln := (List.range x.graph.distinctVertices.length).all fun i =>
          !(isVulnLataBool x st1.1.1 st1.1.2 i)
        let st2 := (x.rajPlan.drop w.length).foldl (simStep2 x) st1
        (st1.2 = true ∧ noLataVuln = true ↔
          (evalResponse (maskToFun x.graph x.lataTroops aliveL)
            (maskToFun x.graph x.rajTroops aliveR)
            ((w.drop k).map fun i => x.graph.distinctVertices.getD i 0)
            (x.rajPlan.drop k)).isSome) ∧
        (st1.2 = true → noLataVuln = true →
          evalResponse (maskToFun x.graph x.lataTroops aliveL)
            (maskToFun x.graph x.rajTroops aliveR)
            ((w.drop k).map fun i => x.graph.distinctVertices.getD i 0)
            (x.rajPlan.drop k) =
          some (maskToFun x.graph x.lataTroops st2.1.1,
                maskToFun x.graph x.rajTroops st2.1.2)) := by
  classical
  intro m
  induction m with
  | zero =>
      intro k hk_le hsub aliveL aliveR hl hr
      have hk_eq : k = w.length := by omega
      subst hk_eq
      have hdrop : w.drop w.length = [] := List.drop_eq_nil_of_le le_rfl
      have hno_iff : ((List.range x.graph.distinctVertices.length).all fun i =>
          !(isVulnLataBool x aliveL aliveR i)) = true ↔
          ∀ v, ¬ IsVulnerableTo x.graph.induced .lata
            (maskToFun x.graph x.lataTroops aliveL)
            (maskToFun x.graph x.rajTroops aliveR) v := by
        simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
        constructor
        · intro hall v hv
          let i := x.graph.vertexEquiv.symm v
          have h1 := hall i.1 i.2
          have htrue := (isVulnLataBool_eq_true_iff x aliveL aliveR i.1).mpr
            ⟨i.2, by simpa [i] using hv⟩
          rw [h1] at htrue
          exact Bool.false_ne_true htrue
        · intro hall i hi
          cases hb : isVulnLataBool x aliveL aliveR i
          · rfl
          · obtain ⟨_, hvul⟩ := (isVulnLataBool_eq_true_iff x aliveL aliveR i).mp hb
            exact (hall _ hvul).elim
      have h2 := foldl_simStep2_eq x (x.rajPlan.drop w.length) aliveL aliveR true hl
      simp only [List.range_zero, List.map_nil, List.foldl_nil, hdrop, List.map_nil,
        evalResponse, true_and]
      constructor
      · rw [hno_iff]
        split_ifs with hall
        · exact ⟨fun _ => rfl, fun _ => hall⟩
        · exact ⟨fun h => (hall h).elim, fun h => Bool.noConfusion h⟩
      · intro _ hno
        have hall := hno_iff.mp hno
        split_ifs
        rw [h2.1, h2.2]
  | succ m ih =>
      intro k hk_le hsub aliveL aliveR hl hr
      have hk_lt : k < w.length := by omega
      have hwk : w.getD k 0 < x.graph.distinctVertices.length := by
        rw [List.getD_eq_getElem _ _ hk_lt]
        exact hw _ (List.getElem_mem hk_lt)
      have hdrop_w : w.drop k = w.getD k 0 :: w.drop (k + 1) := drop_eq_getD_cons w hk_lt
      have hvL_mem : x.graph.distinctVertices.getD (w.getD k 0) 0 ∈ x.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hwk]
        exact Cslib.Complexity.Graph.mem_distinctVertices.mp (List.getElem_mem hwk)
      have heqvL : x.graph.vertexEquiv ⟨w.getD k 0, hwk⟩ =
          ⟨x.graph.distinctVertices.getD (w.getD k 0) 0, hvL_mem⟩ := by
        apply Subtype.ext
        exact Cslib.Complexity.Graph.vertexEquiv_apply x.graph ⟨w.getD k 0, hwk⟩
      rw [range_map_succ_eq, List.foldl_cons, hdrop_w, List.map_cons]
      cases hvL : isVulnLataBool x aliveL aliveR (w.getD k 0)
      · have hnvL : ¬ IsVulnerableTo x.graph.induced .lata
            (maskToFun x.graph x.lataTroops aliveL)
            (maskToFun x.graph x.rajTroops aliveR)
            ⟨x.graph.distinctVertices.getD (w.getD k 0) 0, hvL_mem⟩ := by
          intro hvul
          rw [← heqvL] at hvul
          have htrue := (isVulnLataBool_eq_true_iff x aliveL aliveR _).mpr ⟨hwk, hvul⟩
          rw [hvL] at htrue
          exact Bool.false_ne_true htrue
        have hstep_ok : (simStep1 (x, w) ((aliveL, aliveR), true) k).2 = false := by
          unfold simStep1
          dsimp only
          rw [hvL]
          rfl
        have hfold_false : (((List.range m).map (· + (k + 1))).foldl (simStep1 (x, w))
            (simStep1 (x, w) ((aliveL, aliveR), true) k)).2 = false := by
          have hst : simStep1 (x, w) ((aliveL, aliveR), true) k =
              ((simStep1 (x, w) ((aliveL, aliveR), true) k).1, false) :=
            Prod.ext rfl hstep_ok
          rw [hst]
          exact foldl_simStep1_ok_false (x, w) _ _ _
        dsimp only
        rw [hfold_false]
        simp only [evalResponse, hvL_mem, ↓reduceDIte]
        split_ifs with hvul'
        · exact (hnvL hvul').elim
        · simp
      · obtain ⟨_, hvulL⟩ := (isVulnLataBool_eq_true_iff x aliveL aliveR _).mp hvL
        rw [heqvL] at hvulL
        set aliveR1 := clearBit aliveR (w.getD k 0)
        have hr1 : aliveR1.length = x.graph.distinctVertices.length := by
          rw [clearBit_length, hr]
        have hfR1 : maskToFun x.graph x.rajTroops aliveR1 =
            clearAt (maskToFun x.graph x.rajTroops aliveR)
              ⟨x.graph.distinctVertices.getD (w.getD k 0) 0, hvL_mem⟩ := by
          rw [maskToFun_clearBit x.graph x.rajTroops hr hwk, heqvL]
        by_cases hkR : k < x.rajPlan.length
        · have hdrop_r : x.rajPlan.drop k = x.rajPlan.getD k 0 :: x.rajPlan.drop (k + 1) :=
            drop_eq_getD_cons x.rajPlan hkR
          set vR := x.rajPlan.getD k 0
          set idxR := x.graph.distinctVertices.idxOf vR
          set aliveL1 := if isVulnRajBool x aliveL aliveR1 idxR then
            clearBit aliveL idxR else aliveL
          have hl1 : aliveL1.length = x.graph.distinctVertices.length := by
            dsimp only [aliveL1]; split_ifs <;> simp [clearBit_length, hl]
          have hstep_eq : simStep1 (x, w) ((aliveL, aliveR), true) k =
              ((aliveL1, aliveR1), true) := by
            unfold simStep1
            dsimp only
            rw [hvL]
            simp only [hkR, decide_true, Bool.true_and, ↓reduceIte]
            rfl
          have hrec := ih (k + 1) (by omega) (by omega) aliveL1 aliveR1 hl1 hr1
          dsimp only at hrec ⊢
          rw [hstep_eq]
          simp only [evalResponse, hvL_mem, ↓reduceDIte, hvulL, ↓reduceIte, hdrop_r]
          split_ifs with hi hvulR
          · have hmem : vR ∈ x.graph.distinctVertices :=
              Cslib.Complexity.Graph.mem_distinctVertices.mpr hi
            have hidx : idxR < x.graph.distinctVertices.length :=
              List.idxOf_lt_length_of_mem hmem
            have heqvR : x.graph.vertexEquiv ⟨idxR, hidx⟩ = ⟨vR, hi⟩ := by
              apply Subtype.ext
              rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ hidx]
              exact List.getElem_idxOf hidx
            rw [← hfR1, ← heqvR] at hvulR
            have hvb := (isVulnRajBool_eq_true_iff x aliveL aliveR1 idxR).mpr ⟨hidx, hvulR⟩
            have hL1 : maskToFun x.graph x.lataTroops aliveL1 =
                clearAt (maskToFun x.graph x.lataTroops aliveL) ⟨vR, hi⟩ := by
              dsimp only [aliveL1]
              simp only [hvb, ↓reduceIte]
              rw [maskToFun_clearBit x.graph x.lataTroops hl hidx, heqvR]
            rw [← hfR1, ← hL1]
            exact hrec
          · have hmem : vR ∈ x.graph.distinctVertices :=
              Cslib.Complexity.Graph.mem_distinctVertices.mpr hi
            have hidx : idxR < x.graph.distinctVertices.length :=
              List.idxOf_lt_length_of_mem hmem
            have heqvR : x.graph.vertexEquiv ⟨idxR, hidx⟩ = ⟨vR, hi⟩ := by
              apply Subtype.ext
              rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ hidx]
              exact List.getElem_idxOf hidx
            have hvb : isVulnRajBool x aliveL aliveR1 idxR = false := by
              cases hb : isVulnRajBool x aliveL aliveR1 idxR
              · rfl
              · obtain ⟨_, hvul⟩ := (isVulnRajBool_eq_true_iff x aliveL aliveR1 idxR).mp hb
                rw [heqvR, hfR1] at hvul
                exact (hvulR hvul).elim
            have hL1 : aliveL1 = aliveL := by dsimp only [aliveL1]; rw [hvb]; rfl
            rw [← hfR1, ← hL1]
            exact hrec
          · have hnot : vR ∉ x.graph.distinctVertices :=
              mt Cslib.Complexity.Graph.mem_distinctVertices.mp hi
            have hvb : isVulnRajBool x aliveL aliveR1 idxR = false := by
              cases hb : isVulnRajBool x aliveL aliveR1 idxR
              · rfl
              · obtain ⟨hidx, _⟩ := (isVulnRajBool_eq_true_iff x aliveL aliveR1 idxR).mp hb
                exact (hnot (List.idxOf_lt_length_iff.mp hidx)).elim
            have hL1 : aliveL1 = aliveL := by dsimp only [aliveL1]; rw [hvb]; rfl
            rw [← hfR1, ← hL1]
            exact hrec
        · have hdrop_r : x.rajPlan.drop k = [] := List.drop_eq_nil_of_le (by omega)
          have hdrop_r1 : x.rajPlan.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
          have hstep_eq : simStep1 (x, w) ((aliveL, aliveR), true) k =
              ((aliveL, aliveR1), true) := by
            unfold simStep1
            dsimp only
            rw [hvL]
            simp only [hkR, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rfl
          have hrec := ih (k + 1) (by omega) (by omega) aliveL aliveR1 hl hr1
          dsimp only at hrec ⊢
          rw [hstep_eq]
          simp only [evalResponse, hvL_mem, ↓reduceDIte, hvulL, ↓reduceIte, hdrop_r]
          rw [← hdrop_r1, ← hfR1]
          exact hrec

private theorem evalResponse_nodup_and_mem {G : Cslib.Complexity.Graph}
    {f₁ f₂ f₁' f₂' : {v // v ∈ G.vertices} → ℕ} {τ σ : List ℕ}
    (h : evalResponse f₁ f₂ τ σ = some (f₁', f₂')) :
    τ.Nodup ∧ ∀ v ∈ τ, v ∈ G.vertices := by
  have hzero : ∀ {τ : List ℕ} {f₁ f₂ f₁' f₂' : {v // v ∈ G.vertices} → ℕ} {σ : List ℕ} {v : ℕ}
      (hv : v ∈ G.vertices),
      f₂ ⟨v, hv⟩ = 0 → evalResponse f₁ f₂ τ σ = some (f₁', f₂') → v ∉ τ := by
    intro τ
    induction τ with
    | nil => intros; simp
    | cons j τ' ih =>
        intro f₁ f₂ f₁' f₂' σ v hv hf0 heval hmem
        simp only [evalResponse] at heval
        split_ifs at heval with hj hvul
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Nat.ne_of_gt hvul.1 hf0
          · have hf0' : clearAt f₂ ⟨j, hj⟩ ⟨v, hv⟩ = 0 := by
              by_cases heq : (⟨v, hv⟩ : {u // u ∈ G.vertices}) = ⟨j, hj⟩
              · rw [heq, clearAt_self]
              · rw [clearAt_of_ne _ heq, hf0]
            cases σ with
            | nil => exact ih hv hf0' heval hmem'
            | cons i σ' => exact ih hv hf0' heval hmem'
  induction τ generalizing f₁ f₂ σ with
  | nil => simp
  | cons j τ' ih =>
      simp only [evalResponse] at h
      split_ifs at h with hj hvul
      · have hclear : clearAt f₂ ⟨j, hj⟩ ⟨j, hj⟩ = 0 := clearAt_self _ _
        cases σ with
        | nil =>
            have ⟨hnd, hmem⟩ := ih h
            have hnot : j ∉ τ' := hzero hj hclear h
            exact ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩,
              fun v hv => by rcases List.mem_cons.mp hv with rfl | hv'; exacts [hj, hmem v hv']⟩
        | cons i σ' =>
            have ⟨hnd, hmem⟩ := ih h
            have hnot : j ∉ τ' := hzero hj hclear h
            exact ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩,
              fun v hv => by rcases List.mem_cons.mp hv with rfl | hv'; exacts [hj, hmem v hv']⟩

theorem orCheck_sound (x : OptimalResponseInstance) (w : List ℕ)
    (h : orCheck (x, w) = true) : x ∈ OptimalResponse := by
  simp only [orCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hplace, hw⟩, hok2⟩, hno⟩, hwin⟩ := h
  have hvp := (validPlacementBool_iff x).mp hplace
  have hsim := simStep1_eq_evalResponse x w hw w.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    (List.replicate x.graph.distinctVertices.length true)
    (List.replicate x.graph.distinctVertices.length true)
    (by simp) (by simp)
  have hmap0 : (List.range w.length).map (· + 0) = List.range w.length := by simp
  have hdrop0 : w.drop 0 = w := rfl
  have hdropR0 : x.rajPlan.drop 0 = x.rajPlan := rfl
  rw [hmap0, hdrop0, hdropR0, maskToFun_replicate_true, maskToFun_replicate_true] at hsim
  have hok1 : ((List.range w.length).foldl (simStep1 (x, w))
      ((List.replicate x.graph.distinctVertices.length true,
        List.replicate x.graph.distinctVertices.length true), true)).2 = true := by
    rwa [foldl_simStep2_snd] at hok2
  have hno' : ((List.range x.graph.distinctVertices.length).all fun i =>
      !(isVulnLataBool x
        ((List.range w.length).foldl (simStep1 (x, w))
          ((List.replicate x.graph.distinctVertices.length true,
            List.replicate x.graph.distinctVertices.length true), true)).1.1
        ((List.range w.length).foldl (simStep1 (x, w))
          ((List.replicate x.graph.distinctVertices.length true,
            List.replicate x.graph.distinctVertices.length true), true)).1.2 i)) = true := by
    rw [List.all_eq_true]
    exact fun i hi => hno i hi
  have heval := hsim.2 hok1 hno'
  set st2 := (x.rajPlan.drop w.length).foldl (simStep2 x)
    ((List.range w.length).foldl (simStep1 (x, w))
      ((List.replicate x.graph.distinctVertices.length true,
        List.replicate x.graph.distinctVertices.length true), true))
  refine ⟨hvp, w.map fun i => x.graph.distinctVertices.getD i 0,
    maskToFun x.graph x.lataTroops st2.1.1, maskToFun x.graph x.rajTroops st2.1.2, heval, ?_⟩
  rw [boardOutcome_eq_lataWin_iff]
  rw [maskTerritories_eq, maskTerritories_eq, maskTotalTroops_eq, maskTotalTroops_eq] at hwin
  exact hwin

theorem orCheck_complete_witness (x : OptimalResponseInstance) (hx : x ∈ OptimalResponse) :
    ∃ w : List ℕ, orCheck (x, w) = true ∧
      w.length ≤ x.graph.distinctVertices.length ∧
      ∀ i ∈ w, i < x.graph.distinctVertices.length := by
  obtain ⟨hvp, τ, f₁', f₂', heval, hwin⟩ := hx
  obtain ⟨hnd, hmem⟩ := evalResponse_nodup_and_mem heval
  set vs := x.graph.distinctVertices
  let w : List ℕ := τ.map vs.idxOf
  have hw_lt : ∀ i ∈ w, i < vs.length := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact List.idxOf_lt_length_of_mem (Cslib.Complexity.Graph.mem_distinctVertices.mpr (hmem v hv))
  have hw_len : w.length ≤ vs.length := by
    have hsub : τ.toFinset ⊆ vs.toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr
        (Cslib.Complexity.Graph.mem_distinctVertices.mpr (hmem v (List.mem_toFinset.mp hv)))
    have h1 : τ.length = τ.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have h2 : vs.toFinset.card ≤ vs.length := List.toFinset_card_le vs
    have h3 : w.length = τ.length := List.length_map _
    exact h3.trans_le (h1.trans_le ((Finset.card_le_card hsub).trans h2))
  have hmap_back : w.map (fun i => vs.getD i 0) = τ := by
    apply List.ext_getElem (by simp [w])
    intro i hi _
    have hiτ : i < τ.length := by simpa [w] using hi
    have hvmem : τ[i]'hiτ ∈ vs :=
      Cslib.Complexity.Graph.mem_distinctVertices.mpr (hmem _ (List.getElem_mem hiτ))
    have hlt : vs.idxOf (τ[i]'hiτ) < vs.length := List.idxOf_lt_length_of_mem hvmem
    simp only [w, List.getElem_map, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_idxOf hlt
  have hsim := simStep1_eq_evalResponse x w hw_lt w.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    (List.replicate vs.length true) (List.replicate vs.length true)
    (by simp [vs]) (by simp [vs])
  have hmap0 : (List.range w.length).map (· + 0) = List.range w.length := by simp
  rw [hmap0, List.drop_zero, List.drop_zero, maskToFun_replicate_true,
    maskToFun_replicate_true, hmap_back] at hsim
  have hsome : (evalResponse (G := x.graph) (fun v => lookupTroops x.lataTroops v.1)
      (fun v => lookupTroops x.rajTroops v.1) τ x.rajPlan).isSome := by
    change (evalResponse x.fLata x.fRaj τ x.rajPlan).isSome = true
    rw [heval]; rfl
  obtain ⟨hok1, hno⟩ := hsim.1.mpr hsome
  have heq_opt : evalResponse x.fLata x.fRaj τ x.rajPlan =
      some (maskToFun x.graph x.lataTroops
          ((x.rajPlan.drop w.length).foldl (simStep2 x)
            ((List.range w.length).foldl (simStep1 (x, w))
              ((List.replicate vs.length true, List.replicate vs.length true), true))).1.1,
        maskToFun x.graph x.rajTroops
          ((x.rajPlan.drop w.length).foldl (simStep2 x)
            ((List.range w.length).foldl (simStep1 (x, w))
              ((List.replicate vs.length true, List.replicate vs.length true), true))).1.2) :=
    hsim.2 hok1 hno
  rw [heval, Option.some.injEq, Prod.mk.injEq] at heq_opt
  obtain ⟨hf1_eq, hf2_eq⟩ := heq_opt
  refine ⟨w, ?_, hw_len, hw_lt⟩
  simp only [orCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨⟨⟨⟨(validPlacementBool_iff x).mpr hvp, hw_lt⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [foldl_simStep2_snd]; exact hok1
  · intro i hi
    exact List.all_eq_true.mp hno i hi
  · rw [maskTerritories_eq, maskTerritories_eq, maskTotalTroops_eq, maskTotalTroops_eq,
      ← hf1_eq, ← hf2_eq]
    exact boardOutcome_eq_lataWin_iff.mp hwin

theorem orCheck_complete (x : OptimalResponseInstance) (hx : x ∈ OptimalResponse) :
    ∃ w : List ℕ, orCheck (x, w) = true ∧
      (encList encUnary w).length ≤
        (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + 4).eval
          (encOptimalResponseInstance x).length := by
  obtain ⟨w, hok, hlen, hlt⟩ := orCheck_complete_witness x hx
  refine ⟨w, hok, ?_⟩
  set L := (encOptimalResponseInstance x).length
  have hn_le : x.graph.distinctVertices.length ≤ L := length_distinctVertices_le_encOR x
  have h1 := encList_encUnary_length_le w L fun i hi => (Nat.le_of_lt (hlt i hi)).trans hn_le
  have h2 : w.length * (2 * L + 1) ≤ L * (2 * L + 1) :=
    Nat.mul_le_mul_right _ (hlen.trans hn_le)
  have h3 : L * (2 * L + 1) ≤ (Polynomial.C 4 * Polynomial.X ^ 2 +
      Polynomial.C 4 * Polynomial.X + 4).eval L := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    nlinarith
  exact h1.trans (h2.trans h3)

theorem bipartiteCheck_sound (G : Cslib.Complexity.Graph) (col : List Bool)
    (h : bipartiteCheck G col = true) : G.induced.IsBipartite := by
  simp only [bipartiteCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨_, hall⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if col.getD (G.distinctVertices.idxOf v.1) false then (1 : Fin 2) else 0) ?_⟩
  intro u v huv
  let i := G.vertexEquiv.symm u
  let j := G.vertexEquiv.symm v
  have hi : G.distinctVertices.idxOf u.1 = i.1 := by
    have := idxOf_vertexEquiv G i
    simpa [i] using this
  have hj : G.distinctVertices.idxOf v.1 = j.1 := by
    have := idxOf_vertexEquiv G j
    simpa [j] using this
  have hadj : G.adjBool (G.distinctVertices.getD i.1 0) (G.distinctVertices.getD j.1 0) = true := by
    rw [Cslib.Complexity.Graph.adjBool_eq_true_iff]
    have hu : G.distinctVertices.getD i.1 0 = u.1 := by
      have := Cslib.Complexity.Graph.vertexEquiv_apply G i
      simpa [i] using this.symm
    have hv : G.distinctVertices.getD j.1 0 = v.1 := by
      have := Cslib.Complexity.Graph.vertexEquiv_apply G j
      simpa [j] using this.symm
    rw [hu, hv]
    exact huv
  rcases hall i.1 i.2 j.1 j.2 with hfalse | hne
  · rw [hadj] at hfalse
    exact Bool.noConfusion hfalse
  · rw [hi, hj]
    cases hci : col.getD i.1 false <;> cases hcj : col.getD j.1 false
    · exact (hne (by rw [hci, hcj])).elim
    · decide
    · decide
    · exact (hne (by rw [hci, hcj])).elim

theorem bipartiteCheck_complete (G : Cslib.Complexity.Graph)
    (hb : G.induced.IsBipartite) :
    ∃ col : List Bool, bipartiteCheck G col = true ∧
      col.length = G.distinctVertices.length := by
  obtain ⟨c⟩ := hb
  let n := G.distinctVertices.length
  let col : List Bool := (List.range n).map fun i =>
    if hi : i < n then decide (c (G.vertexEquiv ⟨i, hi⟩) = 1) else false
  have hlen : col.length = n := by simp [col]
  have hget : ∀ (i : ℕ) (hi : i < n),
      col.getD i false = decide (c (G.vertexEquiv ⟨i, hi⟩) = 1) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
    simp [col, hi]
  refine ⟨col, ?_, hlen⟩
  simp only [bipartiteCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨hlen, fun i hi j hj => ?_⟩
  cases ha : G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)
  · exact Or.inl rfl
  · refine Or.inr ?_
    rw [hget i hi, hget j hj]
    have hadj : G.induced.Adj (G.vertexEquiv ⟨i, hi⟩) (G.vertexEquiv ⟨j, hj⟩) := by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
        Cslib.Complexity.Graph.vertexEquiv_apply, ← Cslib.Complexity.Graph.adjBool_eq_true_iff]
      exact ha
    have hne : c (G.vertexEquiv ⟨i, hi⟩) ≠ c (G.vertexEquiv ⟨j, hj⟩) := c.valid hadj
    cases h1 : c (G.vertexEquiv ⟨i, hi⟩) with
    | mk v1 hv1 =>
      cases h2 : c (G.vertexEquiv ⟨j, hj⟩) with
      | mk v2 hv2 =>
        have hne' : v1 ≠ v2 := fun h => hne (by rw [h1, h2]; congr 1)
        interval_cases v1 <;> interval_cases v2 <;> simp_all

theorem connectedCheck_sound (G : Cslib.Complexity.Graph) (parent dist : List ℕ)
    (h : connectedCheck G parent dist = true) : G.induced.Connected := by
  simp only [connectedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hn, _⟩, _⟩, hd0⟩, hall⟩ := h
  let v₀ := G.vertexEquiv ⟨0, hn⟩
  have hreach : ∀ (d i : ℕ) (hi : i < G.distinctVertices.length), dist.getD i 0 = d →
      G.induced.Reachable v₀ (G.vertexEquiv ⟨i, hi⟩) := by
    intro d
    induction d with
    | zero =>
        intro i hi hdi
        rcases hall i hi with rfl | ⟨⟨_, _⟩, hsucc⟩
        · exact SimpleGraph.Reachable.refl v₀
        · omega
    | succ d ih =>
        intro i hi hdi
        rcases hall i hi with rfl | ⟨⟨hp_lt, hadj⟩, hsucc⟩
        · omega
        · have hdp : dist.getD (parent.getD i 0) 0 = d := by omega
          have hrp := ih (parent.getD i 0) hp_lt hdp
          have hadj' : G.induced.Adj (G.vertexEquiv ⟨parent.getD i 0, hp_lt⟩)
              (G.vertexEquiv ⟨i, hi⟩) := by
            have hsym : G.toSimpleGraph.Adj (G.distinctVertices.getD i 0)
                (G.distinctVertices.getD (parent.getD i 0) 0) :=
              (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).mp hadj
            rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
              Cslib.Complexity.Graph.vertexEquiv_apply]
            exact hsym.symm
          exact hrp.trans hadj'.reachable
  refine { preconnected := fun u v => ?_, nonempty := ⟨v₀⟩ }
  let iu := G.vertexEquiv.symm u
  let iv := G.vertexEquiv.symm v
  have hru : G.induced.Reachable v₀ u := by
    simpa [iu] using hreach (dist.getD iu.1 0) iu.1 iu.2 rfl
  have hrv : G.induced.Reachable v₀ v := by
    simpa [iv] using hreach (dist.getD iv.1 0) iv.1 iv.2 rfl
  exact hru.symm.trans hrv

theorem connectedCheck_complete (G : Cslib.Complexity.Graph)
    (hc : G.induced.Connected) :
    ∃ parent dist : List ℕ, connectedCheck G parent dist = true ∧
      parent.length = G.distinctVertices.length ∧
      dist.length = G.distinctVertices.length ∧
      (∀ p ∈ parent, p < G.distinctVertices.length) ∧
      (∀ d ∈ dist, d < G.distinctVertices.length) := by
  classical
  set n := G.distinctVertices.length
  have hcard : Fintype.card {v // v ∈ G.vertices} = n := by
    simpa [n] using (Fintype.card_congr G.vertexEquiv).symm
  have hn : 0 < n := by
    rw [← hcard]
    exact Fintype.card_pos_iff.mpr hc.nonempty
  let v₀ := G.vertexEquiv ⟨0, hn⟩
  have hdist_lt : ∀ v : {v // v ∈ G.vertices}, G.induced.dist v v₀ < n := by
    intro v
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v v₀
    have hle : G.induced.dist v v₀ ≤ p.toPath.1.length := SimpleGraph.dist_le p.toPath.1
    have hlt : p.toPath.1.length < Fintype.card {v // v ∈ G.vertices} := p.toPath.2.length_lt
    omega
  have hex_parent : ∀ (i : ℕ) (hi : i < n), i ≠ 0 →
      ∃ p : Fin n, G.induced.Adj (G.vertexEquiv ⟨i, hi⟩) (G.vertexEquiv p) ∧
        G.induced.dist (G.vertexEquiv ⟨i, hi⟩) v₀ = G.induced.dist (G.vertexEquiv p) v₀ + 1 := by
    intro i hi hne
    have hvne : G.vertexEquiv ⟨i, hi⟩ ≠ v₀ := fun heq =>
      hne (congrArg Fin.val (G.vertexEquiv.injective heq))
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist (G.vertexEquiv ⟨i, hi⟩) v₀
    have hstep : ∀ {a b : {v // v ∈ G.vertices}} (w : G.induced.Walk a b),
        a ≠ b → w.length = G.induced.dist a b →
        ∃ u, G.induced.Adj a u ∧ G.induced.dist a b = G.induced.dist u b + 1 := by
      intro a b w hne' hw'
      cases w with
      | nil => exact (hne' rfl).elim
      | @cons _ u _ hadj q =>
          have h1 : G.induced.dist u b ≤ q.length := SimpleGraph.dist_le q
          have h2 : G.induced.dist a b ≤ G.induced.dist u b + 1 := by
            obtain ⟨q', hq'⟩ := hc.exists_walk_length_eq_dist u b
            have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj q')
            simp only [SimpleGraph.Walk.length_cons, hq'] at hle
            exact hle
          simp only [SimpleGraph.Walk.length_cons] at hw'
          exact ⟨u, hadj, by omega⟩
    obtain ⟨u, hadj, hdeq⟩ := hstep w hvne hw
    let p := G.vertexEquiv.symm u
    have hp_eq : G.vertexEquiv p = u := G.vertexEquiv.apply_symm_apply u
    exact ⟨p, by rwa [hp_eq], by rwa [hp_eq]⟩
  let dist : List ℕ := (List.range n).map fun i =>
    if hi : i < n then G.induced.dist (G.vertexEquiv ⟨i, hi⟩) v₀ else 0
  let parent : List ℕ := (List.range n).map fun i =>
    if hi : i < n then
      if hne : i ≠ 0 then (hex_parent i hi hne).choose.1 else 0
    else 0
  have hplen : parent.length = n := by simp [parent]
  have hdlen : dist.length = n := by simp [dist]
  have hdget : ∀ (i : ℕ) (hi : i < n),
      dist.getD i 0 = G.induced.dist (G.vertexEquiv ⟨i, hi⟩) v₀ := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [hdlen]; exact hi)]
    simp [dist, hi]
  have hpget : ∀ (i : ℕ) (hi : i < n) (hne : i ≠ 0),
      parent.getD i 0 = (hex_parent i hi hne).choose.1 := by
    intro i hi hne
    rw [List.getD_eq_getElem _ _ (by rw [hplen]; exact hi)]
    simp [parent, hi, hne]
  refine ⟨parent, dist, ?_, hplen, hdlen, ?_, ?_⟩
  · simp only [connectedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨⟨hn, hplen⟩, hdlen⟩, ?_⟩, fun i hi => ?_⟩
    · rw [hdget 0 hn]
      exact SimpleGraph.dist_self
    · by_cases h0 : i = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        have hspec := (hex_parent i hi h0).choose_spec
        set p := (hex_parent i hi h0).choose
        rw [hpget i hi h0, hdget i hi, hdget p.1 p.2]
        refine ⟨⟨p.2, ?_⟩, hspec.2⟩
        rw [Cslib.Complexity.Graph.adjBool_eq_true_iff]
        have h1 := hspec.1
        rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
          Cslib.Complexity.Graph.vertexEquiv_apply] at h1
        exact h1
  · intro p hp
    simp only [parent, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp only [hi, ↓reduceDIte]
    split_ifs with h0
    · exact (hex_parent i hi h0).choose.2
    · exact hn
  · intro d hd
    simp only [dist, List.mem_map, List.mem_range] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    simp only [hi, ↓reduceDIte]
    exact hdist_lt _

end Papers.arxiv_2406_05742
