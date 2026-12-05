module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.PolyTimeInstances
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial-Time Bellman-Ford Subroutines and Certificates

This module defines the executable deterministic `min h n`-round Bellman-Ford dynamic programming
routines, backward layer-by-layer edge reconstruction, and deterministic nearest-sampled-vertex
selection, together with their uniform multi-tape Turing machine polynomial-time certificates.
Graph-theoretic correctness proofs live in `Papers.arxiv_2410_08170.PolyTimeBFCorrect`.

## Main definitions

* `Papers.arxiv_2410_08170.bfLayers`, `allBfLayers`: all `min h n + 1` Bellman-Ford DP layers.
* `Papers.arxiv_2410_08170.bfDistFromLayers`, `bfReconstructEdges`: `h`-hop distance lookup
  and backward layer-by-layer edge reconstruction.
* `Papers.arxiv_2410_08170.edgeListGraph`, `detPathGraph`, `detNearestRaw`, `detNearest`:
  deterministic instantiations of `pathGraph` and `nearest`.

## Main results

* `computableInPolyTime_allBfLayers`, `computableInPolyTime_bfDistFromLayers`,
  `computableInPolyTime_bfReconstructEdges`, `computableInPolyTime_detNearestRaw`.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph Turing.MultiTapeTM

/-! ### Weight Matrix Encoding Size Bounds -/

private lemma length_encNat_of_mem_weightMat (adj : List (List (Option ℕ)))
    {x v w : ℕ} (h : (adj.getD x []).getD v none = some w) :
    (encNat w).length ≤ (encWeightMat adj).length := by
  by_cases hx : x < adj.length
  · rw [list_getD_of_lt adj x [] hx] at h
    set row := adj[x]
    by_cases hv : v < row.length
    · rw [list_getD_of_lt row v none hv] at h
      have hrow_mem : row ∈ adj := List.getElem_mem hx
      have hent_mem : some w ∈ row := h ▸ List.getElem_mem hv
      have h1 : (encNat w).length ≤ (encOption encNat (some w)).length := by
        simp [encOption_some]
      have h2 : (encOption encNat (some w)).length ≤ (encList (encOption encNat) row).length := by
        have hsum := sum_length_le_length_encList (encOption encNat) row
        exact (List.le_sum_of_mem (List.mem_map.mpr ⟨some w, hent_mem, rfl⟩)).trans hsum
      have h3 : (encList (encOption encNat) row).length ≤ (encWeightMat adj).length := by
        have hsum := sum_length_le_length_encList (encList (encOption encNat)) adj
        exact (List.le_sum_of_mem (List.mem_map.mpr ⟨row, hrow_mem, rfl⟩)).trans hsum
      exact h1.trans (h2.trans h3)
    · rw [list_getD_of_ge row v none (by omega)] at h
      cases h
  · rw [list_getD_of_ge adj x [] (by omega)] at h
    simp at h

private lemma weight_lt_two_pow_enc (adj : List (List (Option ℕ)))
    {x v w : ℕ} (h : (adj.getD x []).getD v none = some w) :
    w < 2 ^ (encWeightMat adj).length := by
  have hlen := length_encNat_of_mem_weightMat adj h
  rw [length_encNat_eq_size] at hlen
  exact lt_of_lt_of_le (Nat.lt_size_self w) (Nat.pow_le_pow_right (by norm_num) hlen)

/-! ### Deterministic Bellman-Ford Definitions -/

/-- Compare two `Option (ℕ × ℕ)` DP entries, preferring `some` over `none` and smaller first
coordinate (distance). -/
def bfBetter (a b : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  a.elim b fun pa => b.elim (some pa) fun pb => if pb.1 < pa.1 then some pb else some pa

lemma bfBetter_none_left (b : Option (ℕ × ℕ)) : bfBetter none b = b := by rfl

lemma bfBetter_some_none (pa : ℕ × ℕ) : bfBetter (some pa) none = some pa := by rfl

lemma bfBetter_some_some (pa pb : ℕ × ℕ) :
    bfBetter (some pa) (some pb) = if pb.1 < pa.1 then some pb else some pa := by rfl

lemma bfBetter_mem {a b r : Option (ℕ × ℕ)} (h : bfBetter a b = r) :
    r = a ∨ r = b := by
  subst h
  cases a with
  | none => right; rfl
  | some pa =>
    cases b with
    | none => left; rfl
    | some pb =>
      rw [bfBetter_some_some]
      split_ifs
      · right; rfl
      · left; rfl

/-- Initial Bellman-Ford layer (`0` hops from source `u`): `some (0, u)` at `u`, else `none`. -/
def bfInit (n u : ℕ) : List (Option (ℕ × ℕ)) :=
  (List.range n).map fun v => if v == u then some (0, u) else none

lemma bfInit_eq (n u : ℕ) :
    bfInit n u = (List.range n).map fun v => if v == u then some (0, u) else none := by rfl

/-- Compute the `(k + 1)`-hop entry for vertex `v` given the `k`-hop layer `cur`. -/
def bfNextEntry (adj : List (List (Option ℕ))) (cur : List (Option (ℕ × ℕ))) (v : ℕ) :
    Option (ℕ × ℕ) :=
  let init := (cur.getD v none).map fun p => (p.1, v)
  (List.range adj.length).foldl (fun best x =>
    if x == v then best
    else (cur.getD x none).elim best fun px =>
      ((adj.getD x []).getD v none).elim best fun wxv =>
        bfBetter best (some (px.1 + wxv, x))) init

lemma bfNextEntry_eq (adj : List (List (Option ℕ))) (cur : List (Option (ℕ × ℕ))) (v : ℕ) :
    bfNextEntry adj cur v =
      (List.range adj.length).foldl (fun best x =>
        if x == v then best
        else (cur.getD x none).elim best fun px =>
          ((adj.getD x []).getD v none).elim best fun wxv =>
            bfBetter best (some (px.1 + wxv, x)))
        ((cur.getD v none).map fun p => (p.1, v)) := by rfl

/-- Compute the `(k + 1)`-hop Bellman-Ford layer from the `k`-hop layer `cur`. -/
def bfNextLayer (adj : List (List (Option ℕ))) (cur : List (Option (ℕ × ℕ))) :
    List (Option (ℕ × ℕ)) :=
  (List.range adj.length).map (bfNextEntry adj cur)

lemma bfNextLayer_eq (adj : List (List (Option ℕ))) (cur : List (Option (ℕ × ℕ))) :
    bfNextLayer adj cur = (List.range adj.length).map (bfNextEntry adj cur) := by rfl

/-- Compute all `K + 1` Bellman-Ford layers (`K = min h n`) from source `u`, stored newest-first
as `[dp[K], dp[K - 1], ..., dp[0]]`. -/
def bfLayers (adj : List (List (Option ℕ))) (h u : ℕ) : List (List (Option (ℕ × ℕ))) :=
  (fun layers => bfNextLayer adj (layers.headD []) :: layers)^[min h adj.length]
    [bfInit adj.length u]

lemma bfLayers_eq (adj : List (List (Option ℕ))) (h u : ℕ) :
    bfLayers adj h u =
      (fun layers => bfNextLayer adj (layers.headD []) :: layers)^[min h adj.length]
        [bfInit adj.length u] := by rfl

/-- All-pairs Bellman-Ford layer tables for sources `u ∈ 0..n - 1`. -/
def allBfLayers (adj : List (List (Option ℕ))) (h : ℕ) :
    List (List (List (Option (ℕ × ℕ)))) :=
  (List.range adj.length).map (bfLayers adj h)

lemma allBfLayers_eq (adj : List (List (Option ℕ))) (h : ℕ) :
    allBfLayers adj h = (List.range adj.length).map (bfLayers adj h) := by rfl

/-- Look up the `h`-hop distance from `u` to `v` in `bfLayers adj h u`. -/
def bfDistFromLayers (layers : List (List (Option (ℕ × ℕ)))) (v : ℕ) : Option ℕ :=
  ((layers.headD []).getD v none).map Prod.fst

lemma bfDistFromLayers_eq (layers : List (List (Option (ℕ × ℕ)))) (v : ℕ) :
    bfDistFromLayers layers v = ((layers.headD []).getD v none).map Prod.fst := by rfl

/-- One backward step reconstructing edges from a single Bellman-Ford layer. -/
def bfReconstructStep (acc : ℕ × List (ℕ × ℕ)) (layer : List (Option (ℕ × ℕ))) :
    ℕ × List (ℕ × ℕ) :=
  (layer.getD acc.1 none).elim acc fun p =>
    if p.2 == acc.1 then acc else (p.2, (p.2, acc.1) :: acc.2)

lemma bfReconstructStep_eq (acc : ℕ × List (ℕ × ℕ)) (layer : List (Option (ℕ × ℕ))) :
    bfReconstructStep acc layer =
      (layer.getD acc.1 none).elim acc fun p =>
        if p.2 == acc.1 then acc else (p.2, (p.2, acc.1) :: acc.2) := by rfl

/-- Reconstruct a list of directed edges forming an optimal `≤ min h n`-hop walk to `v`. -/
def bfReconstructEdges (layers : List (List (Option (ℕ × ℕ)))) (v : ℕ) : List (ℕ × ℕ) :=
  ((layers.take (layers.length - 1)).foldl bfReconstructStep (v, [])).2

lemma bfReconstructEdges_eq (layers : List (List (Option (ℕ × ℕ)))) (v : ℕ) :
    bfReconstructEdges layers v =
      ((layers.take (layers.length - 1)).foldl bfReconstructStep (v, [])).2 := by rfl

/-- Graph formed by a list of reconstructed directed edges on `Fin n`. -/
def edgeListGraph (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma edgeListGraph_adj_iff (n : ℕ) (edges : List (ℕ × ℕ)) (x y : Fin n) :
    (edgeListGraph n edges).Adj x y ↔
      x ≠ y ∧ ((x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges) := by rfl

/-- Deterministic `h`-hop shortest-path subgraph from Bellman-Ford reconstruction. -/
def detPathGraph (inst : LCMSTInstance) (u v : Fin inst.adj.length) :
    SimpleGraph (Fin inst.adj.length) :=
  edgeListGraph inst.adj.length (bfReconstructEdges (bfLayers inst.adj inst.hopBound u.val) v.val)

lemma detPathGraph_eq (inst : LCMSTInstance) (u v : Fin inst.adj.length) :
    detPathGraph inst u v =
      edgeListGraph inst.adj.length
        (bfReconstructEdges (bfLayers inst.adj inst.hopBound u.val) v.val) := by rfl

/-- Deterministic nearest sampled vertex (smallest index minimizing `bfDistFromLayers`). -/
def detNearestRaw (tables : List (List (List (Option (ℕ × ℕ))))) (sampledBits : List Bool)
    (fallback u : ℕ) : ℕ :=
  let layer := tables.getD u []
  let best := (List.range sampledBits.length).foldl (fun acc v =>
    if sampledBits.getD v false then
      (bfDistFromLayers layer v).elim acc fun dv =>
        bfBetter acc (some (dv, v))
    else acc) none
  best.elim fallback Prod.snd

lemma detNearestRaw_eq (tables : List (List (List (Option (ℕ × ℕ))))) (sampledBits : List Bool)
    (fallback u : ℕ) :
    detNearestRaw tables sampledBits fallback u =
      ((List.range sampledBits.length).foldl (fun acc v =>
        if sampledBits.getD v false then
          (bfDistFromLayers (tables.getD u []) v).elim acc fun dv =>
            bfBetter acc (some (dv, v))
        else acc) none).elim fallback Prod.snd := by rfl

/-- `Finset`-indexed deterministic nearest sampled vertex matching `detNearestRaw`. -/
def detNearest (inst : LCMSTInstance) (S : Finset (Fin inst.adj.length))
    (u : Fin inst.adj.length) : Fin inst.adj.length :=
  let bits := (List.range inst.adj.length).map fun v =>
    if hv : v < inst.adj.length then decide (⟨v, hv⟩ ∈ S) else false
  let res := detNearestRaw (allBfLayers inst.adj inst.hopBound) bits inst.root u.val
  if h : res < inst.adj.length then ⟨res, h⟩ else u

lemma detNearest_eq (inst : LCMSTInstance) (S : Finset (Fin inst.adj.length))
    (u : Fin inst.adj.length) :
    detNearest inst S u =
      let bits := (List.range inst.adj.length).map fun v =>
        if hv : v < inst.adj.length then decide (⟨v, hv⟩ ∈ S) else false
      let res := detNearestRaw (allBfLayers inst.adj inst.hopBound) bits inst.root u.val
      if h : res < inst.adj.length then ⟨res, h⟩ else u := by rfl

/-! ### Polynomial-Time Certificates -/

/-- Polynomial-time certificate for `bfBetter`. -/
theorem computableInPolyTime_bfBetter :
    ComputableInPolyTime (fun p : Option (ℕ × ℕ) × Option (ℕ × ℕ) => bfBetter p.1 p.2)
      (encPair (encOption (encPair encNat encUnary)) (encOption (encPair encNat encUnary)))
      (encOption (encPair encNat encUnary)) := by
  unfold bfBetter
  let encE := encOption (encPair encNat encUnary)
  let encP := encPair encE encE
  refine ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.fst encE encE) (ComputableInPolyTime.snd encE encE) ?_
  let encPA := encPair encP (encPair encNat encUnary)
  refine ComputableInPolyTime.optionElimWithInput
    ((ComputableInPolyTime.snd encE encE).comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.snd _ _)) ?_
  let encPAB := encPair encPA (encPair encNat encUnary)
  have hlt : ComputableInPolyTime
      (fun q : ((Option (ℕ × ℕ) × Option (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.2.1 < q.1.2.1))
      encPAB encBool := by
    have h1 : ComputableInPolyTime
        (fun q : ((Option (ℕ × ℕ) × Option (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
        encPAB encNat :=
      (ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)
    have h2 : ComputableInPolyTime
        (fun q : ((Option (ℕ × ℕ) × Option (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1)
        encPAB encNat :=
      (ComputableInPolyTime.fst encNat encUnary).comp
        ((ComputableInPolyTime.snd encP _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.binary_lt' h1 h2
  have hite := ComputableInPolyTime.ite' hlt
    ((ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.snd _ _))
    ((ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.snd encP _).comp (ComputableInPolyTime.fst _ _)))
  convert hite using 1
  funext q
  simp [decide_eq_true_eq]

attribute [local fun_prop] computableInPolyTime_bfBetter

/-- Polynomial-time certificate for `bfInit`. -/
theorem computableInPolyTime_bfInit :
    ComputableInPolyTime (fun p : ℕ × ℕ => bfInit p.1 p.2)
      (encPair encUnary encUnary) encBfLayer := by
  unfold bfInit
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.mapWithInput hrange ?_
  have hbeq : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2 == q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hsome : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => some (0, q.1.2))
      (encPair (encPair encUnary encUnary) encUnary) (encOption (encPair encNat encUnary)) :=
    (ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.const 0).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  exact ComputableInPolyTime.ite' hbeq hsome (ComputableInPolyTime.const none)

attribute [local fun_prop] computableInPolyTime_bfInit

private lemma bfNextEntry_fold_bound (adj : List (List (Option ℕ)))
    (cur : List (Option (ℕ × ℕ))) (v : ℕ) (xs : List ℕ) (acc : Option (ℕ × ℕ))
    (B : ℕ)
    (hacc : ∀ p, acc = some p → (encOption (encPair encNat encUnary) (some p)).length ≤ B)
    (hstep : ∀ x ∈ xs, ∀ px wxv, cur.getD x none = some px →
      (adj.getD x []).getD v none = some wxv →
      (encOption (encPair encNat encUnary) (some (px.1 + wxv, x))).length ≤ B) :
    ∀ p, xs.foldl (fun best x =>
      if x == v then best
      else (cur.getD x none).elim best fun px =>
        ((adj.getD x []).getD v none).elim best fun wxv =>
          bfBetter best (some (px.1 + wxv, x))) acc = some p →
      (encOption (encPair encNat encUnary) (some p)).length ≤ B := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    intro p hp
    simp only [List.foldl_cons] at hp
    refine ih _ ?_ (fun y hy => hstep y (List.mem_cons_of_mem x hy)) p hp
    intro q hq
    by_cases hxv : (x == v) = true
    · rw [ite_eq_left hxv] at hq
      exact hacc q hq
    · rw [ite_eq_right hxv] at hq
      cases hcx : cur.getD x none with
      | none =>
        rw [hcx] at hq
        exact hacc q hq
      | some px =>
        rw [hcx] at hq
        cases hax : (adj.getD x []).getD v none with
        | none =>
          rw [hax] at hq
          exact hacc q hq
        | some wxv =>
          rw [hax] at hq
          dsimp only [Option.elim_some] at hq
          rcases bfBetter_mem hq with h1 | h2
          · exact hacc q h1.symm
          · rw [h2]
            exact hstep x List.mem_cons_self px wxv hcx hax

/-- Polynomial-time certificate for `bfNextEntry`. -/
theorem computableInPolyTime_bfNextEntry :
    ComputableInPolyTime (fun p : (List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ =>
        bfNextEntry p.1.1 p.1.2 p.2)
      (encPair (encPair encWeightMat encBfLayer) encUnary)
      (encOption (encPair encNat encUnary)) := by
  unfold bfNextEntry
  let encIn := encPair (encPair encWeightMat encBfLayer) encUnary
  let encS := encOption (encPair encNat encUnary)
  have hlist : ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ => List.range p.1.1.length)
      encIn (encList encUnary) := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ =>
        (p.1.2.getD p.2 none).map fun q => (q.1, p.2))
      encIn encS := by
    have hget : ComputableInPolyTime
        (fun p : (List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ => p.1.2.getD p.2 none)
        encIn encS := by
      fun_prop
    refine ComputableInPolyTime.optionMapWithInput hget ?_
    exact ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hstep : ComputableInPolyTime
      (fun q : (((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ =>
        if q.2 == q.1.1.2 then q.1.2
        else (q.1.1.1.2.getD q.2 none).elim q.1.2 fun px =>
          ((q.1.1.1.1.getD q.2 []).getD q.1.1.2 none).elim q.1.2 fun wxv =>
            bfBetter q.1.2 (some (px.1 + wxv, q.2)))
      (encPair (encPair encIn encS) encUnary) encS := by
    let encQ := encPair (encPair encIn encS) encUnary
    have hxv : ComputableInPolyTime
        (fun q : (((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ =>
          q.2 == q.1.1.2)
        encQ encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hbest : ComputableInPolyTime
        (fun q : (((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ =>
          q.1.2) encQ encS :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hcx : ComputableInPolyTime
        (fun q : (((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ =>
          q.1.1.1.2.getD q.2 none) encQ encS := by
      fun_prop
    refine ComputableInPolyTime.ite' hxv hbest
      (ComputableInPolyTime.optionElimWithInput hcx hbest ?_)
    let encQ1 := encPair encQ (encPair encNat encUnary)
    have hbest1 : ComputableInPolyTime
        (fun r : ((((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ) ×
            (ℕ × ℕ) => r.1.1.2) encQ1 encS :=
      hbest.comp (ComputableInPolyTime.fst _ _)
    have hax : ComputableInPolyTime
        (fun r : ((((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ) ×
            (ℕ × ℕ) => (r.1.1.1.1.1.getD r.1.2 []).getD r.1.1.1.2 none)
        encQ1 (encOption encNat) := by
      fun_prop
    refine ComputableInPolyTime.optionElimWithInput hax hbest1 ?_
    let encQ2 := encPair encQ1 encNat
    have hbest2 : ComputableInPolyTime
        (fun s : (((((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ) ×
            (ℕ × ℕ)) × ℕ => s.1.1.1.2) encQ2 encS :=
      hbest1.comp (ComputableInPolyTime.fst _ _)
    have hsum : ComputableInPolyTime
        (fun s : (((((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ) ×
            (ℕ × ℕ)) × ℕ => s.1.2.1 + s.2) encQ2 encNat :=
      ComputableInPolyTime.binary_add'
        ((ComputableInPolyTime.fst encNat encUnary).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _)
    have hx2 : ComputableInPolyTime
        (fun s : (((((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ) ×
            (ℕ × ℕ)) × ℕ => s.1.1.2) encQ2 encUnary := by
      fun_prop
    have hcand : ComputableInPolyTime
        (fun s : (((((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) × Option (ℕ × ℕ)) × ℕ) ×
            (ℕ × ℕ)) × ℕ => some (s.1.2.1 + s.2, s.1.1.2)) encQ2 encS :=
      (ComputableInPolyTime.optionSome _).comp (hsum.prod hx2)
    exact computableInPolyTime_bfBetter.comp (hbest2.prod hcand)
  let B : ((List (List (Option ℕ)) × List (Option (ℕ × ℕ))) × ℕ) → ℕ :=
    fun p => 4 * (encIn p).length + 10
  have hB : PolyBounded (fun p => (encIn p).length) B := by
    dsimp [B]
    exact ((PolyBounded.const 4).mul .self).add (.const 10)
  refine ComputableInPolyTime.foldlWith ComputableInPolyTime.id' hlist hinit hstep hB ?_
  intro p i _
  set acc := ((List.range p.1.1.length).take i).foldl
    (fun best x =>
      if x == p.2 then best
      else (p.1.2.getD x none).elim best fun px =>
        ((p.1.1.getD x []).getD p.2 none).elim best fun wxv =>
          bfBetter best (some (px.1 + wxv, x)))
    ((p.1.2.getD p.2 none).map fun q => (q.1, p.2))
  cases hacc : acc with
  | none => simp [B]
  | some q =>
    have hL1 : (encWeightMat p.1.1).length ≤ (encIn p).length :=
      (length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)
    have hL2 : (encBfLayer p.1.2).length ≤ (encIn p).length :=
      (length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _)
    have hLv : p.2 ≤ (encIn p).length := by
      have h := length_le_encPair_right (encPair encWeightMat encBfLayer) encUnary p
      rw [encUnary_apply, List.length_replicate] at h
      exact h
    have hcur_mem : ∀ x px, p.1.2.getD x none = some px →
        (encNat px.1).length ≤ (encBfLayer p.1.2).length := by
      intro x px hx
      by_cases hxl : x < p.1.2.length
      · rw [list_getD_of_lt _ _ _ hxl] at hx
        have hmem : some px ∈ p.1.2 := hx ▸ List.getElem_mem hxl
        have h1 : (encNat px.1).length ≤
            (encOption (encPair encNat encUnary) (some px)).length := by
          simp only [encOption_some, List.length_cons, length_encPair]
          omega
        have h2 : (encOption (encPair encNat encUnary) (some px)).length ≤
            (encBfLayer p.1.2).length := by
          have hsum := sum_length_le_length_encList (encOption (encPair encNat encUnary)) p.1.2
          exact (List.le_sum_of_mem (List.mem_map.mpr ⟨some px, hmem, rfl⟩)).trans hsum
        exact h1.trans h2
      · rw [list_getD_of_ge _ _ _ (by omega)] at hx
        cases hx
    refine bfNextEntry_fold_bound p.1.1 p.1.2 p.2 ((List.range p.1.1.length).take i) _ (B p)
      ?_ ?_ q hacc
    · intro r hr
      cases hcur : p.1.2.getD p.2 none with
      | none => rw [hcur] at hr; cases hr
      | some r0 =>
        rw [hcur] at hr
        simp only [Option.map_some, Option.some.injEq] at hr
        subst hr
        have hlen1 := (hcur_mem p.2 r0 hcur).trans hL2
        simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
          List.length_replicate, B]
        omega
    · intro x hx px wxv hcx hax
      have hx_mem : x ∈ List.range p.1.1.length := List.mem_of_mem_take hx
      have hx_lt : x < p.1.1.length := List.mem_range.mp hx_mem
      have hx_le : x ≤ (encIn p).length :=
        (le_trans hx_lt.le (length_le_length_encList _ p.1.1)).trans hL1
      have hpx_le : (encNat px.1).length ≤ (encIn p).length := (hcur_mem x px hcx).trans hL2
      have hwxv_le : (encNat wxv).length ≤ (encIn p).length :=
        (length_encNat_of_mem_weightMat p.1.1 hax).trans hL1
      have hsum_le : (encNat (px.1 + wxv)).length ≤ (encIn p).length + 1 := by
        rw [length_encNat_eq_size] at hpx_le hwxv_le ⊢
        have h1 : px.1 < 2 ^ (encIn p).length :=
          lt_of_lt_of_le (Nat.lt_size_self px.1) (Nat.pow_le_pow_right (by norm_num) hpx_le)
        have h2 : wxv < 2 ^ (encIn p).length :=
          lt_of_lt_of_le (Nat.lt_size_self wxv) (Nat.pow_le_pow_right (by norm_num) hwxv_le)
        have h3 : px.1 + wxv < 2 ^ ((encIn p).length + 1) := by
          rw [pow_succ]; omega
        exact Nat.size_le.mpr h3
      simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
        List.length_replicate, B]
      omega

/-- Polynomial-time certificate for `bfNextLayer`. -/
theorem computableInPolyTime_bfNextLayer :
    ComputableInPolyTime (fun p : List (List (Option ℕ)) × List (Option (ℕ × ℕ)) =>
        bfNextLayer p.1 p.2)
      (encPair encWeightMat encBfLayer) encBfLayer := by
  unfold bfNextLayer
  have hlist : ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × List (Option (ℕ × ℕ)) => List.range p.1.length)
      (encPair encWeightMat encBfLayer) (encList encUnary) := by
    fun_prop
  exact ComputableInPolyTime.mapWithInput hlist computableInPolyTime_bfNextEntry

attribute [local fun_prop] computableInPolyTime_bfNextLayer

private lemma bfNextEntry_val_bound (adj : List (List (Option ℕ)))
    (cur : List (Option (ℕ × ℕ))) (v k M : ℕ)
    (hM : (encWeightMat adj).length ≤ M)
    (hcur : ∀ x px, cur.getD x none = some px → px.1 ≤ k * 2 ^ M ∧ px.2 ≤ M)
    (hv : v ≤ M) :
    ∀ p, bfNextEntry adj cur v = some p → p.1 ≤ (k + 1) * 2 ^ M ∧ p.2 ≤ M := by
  have hstep : ∀ acc : Option (ℕ × ℕ),
      (∀ q, acc = some q → q.1 ≤ (k + 1) * 2 ^ M ∧ q.2 ≤ M) →
      ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ M) →
      ∀ p, xs.foldl (fun best x =>
        if x == v then best
        else (cur.getD x none).elim best fun px =>
          ((adj.getD x []).getD v none).elim best fun wxv =>
            bfBetter best (some (px.1 + wxv, x))) acc = some p →
        p.1 ≤ (k + 1) * 2 ^ M ∧ p.2 ≤ M := by
    intro acc hacc xs
    induction xs generalizing acc with
    | nil => intro _ p hp; exact hacc p hp
    | cons x xs ih =>
      intro hxs p hp
      simp only [List.foldl_cons] at hp
      refine ih _ ?_ (fun y hy => hxs y (List.mem_cons_of_mem x hy)) p hp
      intro q hq
      by_cases hxv : (x == v) = true
      · rw [ite_eq_left hxv] at hq; exact hacc q hq
      · rw [ite_eq_right hxv] at hq
        cases hcx : cur.getD x none with
        | none => rw [hcx] at hq; exact hacc q hq
        | some px =>
          rw [hcx] at hq
          cases hax : (adj.getD x []).getD v none with
          | none => rw [hax] at hq; exact hacc q hq
          | some wxv =>
            rw [hax] at hq
            dsimp only [Option.elim_some] at hq
            rcases bfBetter_mem hq with h1 | h2
            · exact hacc q h1.symm
            · rw [Option.some.injEq] at h2
              subst h2
              have hpx := hcur x px hcx
              have hwxv : wxv ≤ 2 ^ M :=
                (weight_lt_two_pow_enc adj hax).le.trans (Nat.pow_le_pow_right (by norm_num) hM)
              refine ⟨?_, hxs x List.mem_cons_self⟩
              calc px.1 + wxv ≤ k * 2 ^ M + 2 ^ M := Nat.add_le_add hpx.1 hwxv
                _ = (k + 1) * 2 ^ M := by ring
  apply hstep
  · intro q hq
    cases hcv : cur.getD v none with
    | none => rw [hcv] at hq; cases hq
    | some q0 =>
      rw [hcv] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      have hq0 := hcur v q0 hcv
      refine ⟨hq0.1.trans ?_, hv⟩
      exact Nat.mul_le_mul_right _ (Nat.le_succ k)
  · intro x hx
    have hlt := List.mem_range.mp hx
    exact (le_trans hlt.le (length_le_length_encList _ adj)).trans hM

private lemma bfLayers_iter_inv (adj : List (List (Option ℕ))) (u i : ℕ) :
    let step := fun layers => bfNextLayer adj (layers.headD []) :: layers
    let M := (encWeightMat adj).length + u
    let res := step^[i] [bfInit adj.length u]
    res.length = i + 1 ∧
      ∀ layer ∈ res, layer.length = adj.length ∧
        ∀ o ∈ layer, ∀ p, o = some p → p.1 ≤ i * 2 ^ M ∧ p.2 ≤ M := by
  intro step M
  induction i with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro layer hlayer
    simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hlayer
    subst hlayer
    refine ⟨by simp [bfInit], ?_⟩
    intro o ho p hp
    simp only [bfInit, List.mem_map, List.mem_range] at ho
    obtain ⟨v, _, hv⟩ := ho
    split_ifs at hv
    · rw [← hv] at hp
      simp only [Option.some.injEq] at hp
      subst hp
      exact ⟨by simp, Nat.le_add_left u _⟩
    · rw [← hv] at hp; cases hp
  | succ i ih =>
    obtain ⟨hlen, hinv⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by simp only [step, List.length_cons, hlen], ?_⟩
    intro layer hlayer
    simp only [step, List.mem_cons] at hlayer
    rcases hlayer with rfl | hmem
    · refine ⟨by simp [bfNextLayer], ?_⟩
      intro o ho p hp
      simp only [bfNextLayer, List.mem_map, List.mem_range] at ho
      obtain ⟨v, hv_lt, hv_eq⟩ := ho
      have hhead_mem : (step^[i] [bfInit adj.length u]).headD [] ∈
          step^[i] [bfInit adj.length u] := by
        cases hres : step^[i] [bfInit adj.length u] with
        | nil => rw [hres] at hlen; simp at hlen
        | cons hd tl => simp
      have hhead := hinv _ hhead_mem
      have hcur : ∀ x px,
          ((step^[i] [bfInit adj.length u]).headD []).getD x none = some px →
          px.1 ≤ i * 2 ^ M ∧ px.2 ≤ M := by
        intro x px hx
        by_cases hxl : x < ((step^[i] [bfInit adj.length u]).headD []).length
        · rw [list_getD_of_lt _ _ _ hxl] at hx
          exact hhead.2 _ (List.getElem_mem hxl) px hx
        · rw [list_getD_of_ge _ _ _ (by omega)] at hx
          cases hx
      have hv_le : v ≤ M :=
        (le_trans hv_lt.le (length_le_length_encList _ adj)).trans (Nat.le_add_right _ u)
      exact bfNextEntry_val_bound adj _ v i M (Nat.le_add_right _ u) hcur hv_le p
        (hv_eq.trans hp)
    · obtain ⟨hll, hlo⟩ := hinv layer hmem
      refine ⟨hll, fun o ho p hp => ?_⟩
      obtain ⟨h1, h2⟩ := hlo o ho p hp
      exact ⟨h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ i)), h2⟩

/-- Polynomial-time certificate for `bfLayers`. -/
theorem computableInPolyTime_bfLayers :
    ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × ℕ) × ℕ => bfLayers p.1.1 p.1.2 p.2)
      (encPair (encPair encWeightMat encNat) encUnary) encBfLayers := by
  unfold bfLayers
  let encIn := encPair (encPair encWeightMat encNat) encUnary
  have hpar : ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × ℕ) × ℕ => p.1.1) encIn encWeightMat := by
    fun_prop
  have hcount : ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × ℕ) × ℕ => min p.1.2 p.1.1.length)
      encIn encUnary := by
    have h1 : ComputableInPolyTime
        (fun p : (List (List (Option ℕ)) × ℕ) × ℕ => min p.1.1.length p.1.2)
        encIn encUnary := by
      have hlen : ComputableInPolyTime
          (fun p : (List (List (Option ℕ)) × ℕ) × ℕ => p.1.1.length) encIn encUnary := by
        fun_prop
      have hh : ComputableInPolyTime
          (fun p : (List (List (Option ℕ)) × ℕ) × ℕ => p.1.2) encIn encNat := by
        fun_prop
      exact ComputableInPolyTime.binary_min_unary' hlen hh
    simpa only [min_comm] using h1
  have hinit : ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × ℕ) × ℕ => [bfInit p.1.1.length p.2])
      encIn encBfLayers := by
    have hbf : ComputableInPolyTime
        (fun p : (List (List (Option ℕ)) × ℕ) × ℕ => bfInit p.1.1.length p.2)
        encIn encBfLayer := by
      fun_prop
    exact (ComputableInPolyTime.cons encBfLayer).comp
      (hbf.prod (ComputableInPolyTime.const []))
  have hstep : ComputableInPolyTime
      (fun q : List (List (Option ℕ)) × List (List (Option (ℕ × ℕ))) =>
        bfNextLayer q.1 (q.2.headD []) :: q.2)
      (encPair encWeightMat encBfLayers) encBfLayers := by
    have hhead : ComputableInPolyTime
        (fun q : List (List (Option ℕ)) × List (List (Option (ℕ × ℕ))) => q.2.headD [])
        (encPair encWeightMat encBfLayers) encBfLayer := by
      fun_prop
    have hnext : ComputableInPolyTime
        (fun q : List (List (Option ℕ)) × List (List (Option (ℕ × ℕ))) =>
          bfNextLayer q.1 (q.2.headD []))
        (encPair encWeightMat encBfLayers) encBfLayer :=
      computableInPolyTime_bfNextLayer.comp
        ((ComputableInPolyTime.fst _ _).prod hhead)
    exact (ComputableInPolyTime.cons encBfLayer).comp
      (hnext.prod (ComputableInPolyTime.snd _ _))
  let B : ((List (List (Option ℕ)) × ℕ) × ℕ) → ℕ :=
    fun p => ((encIn p).length + 1) *
      (2 * ((encIn p).length * (16 * (encIn p).length + 15)) + 1)
  have hB : PolyBounded (fun p => (encIn p).length) B := by
    dsimp [B]
    exact (PolyBounded.self.add (.const 1)).mul
      (((PolyBounded.const 2).mul
        (PolyBounded.self.mul (((PolyBounded.const 16).mul .self).add (.const 15)))).add (.const 1))
  refine ComputableInPolyTime.iterateWith
    (step := fun adj layers => bfNextLayer adj (layers.headD []) :: layers)
    hpar hcount hinit hstep hB ?_
  intro p i hi
  have ⟨hlen, hinv⟩ := bfLayers_iter_inv p.1.1 p.2 i
  set M := (encWeightMat p.1.1).length + p.2
  have hL1 : (encWeightMat p.1.1).length ≤ (encIn p).length :=
    (length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)
  have hu_le : p.2 ≤ (encIn p).length := by
    have h := length_le_encPair_right (encPair encWeightMat encNat) encUnary p
    rw [encUnary_apply, List.length_replicate] at h
    exact h
  have hM_le : M ≤ 2 * (encIn p).length := by dsimp [M]; omega
  have hn_le : p.1.1.length ≤ (encIn p).length :=
    (length_le_length_encList _ p.1.1).trans hL1
  have hi_le : i ≤ (encIn p).length :=
    (hi.trans (Nat.min_le_right _ _)).trans hn_le
  refine (length_encList_le encBfLayer _ (b := (encIn p).length * (16 * (encIn p).length + 15))
    ?_).trans ?_
  · intro layer hlayer
    obtain ⟨hll, hlo⟩ := hinv layer hlayer
    refine (length_encList_le (encOption (encPair encNat encUnary)) layer
      (b := 8 * (encIn p).length + 7) ?_).trans ?_
    · intro o ho
      refine length_encOption_le (encPair encNat encUnary) o fun q hq => ?_
      obtain ⟨h1, h2⟩ := hlo o ho q hq
      have hlen_q1 : (encNat q.1).length ≤ 3 * (encIn p).length + 1 := by
        have hmul_le : (encNat q.1).length ≤ (encNat (i * 2 ^ M)).length := by
          rw [length_encNat_eq_size, length_encNat_eq_size]
          exact Nat.size_le_size h1
        have hsplit := length_encNat_mul_le i (2 ^ M)
        have hsi : (encNat i).length ≤ (encIn p).length := by
          rw [length_encNat_eq_size]
          exact (Nat.size_le_self i).trans hi_le
        have hs2 : (encNat (2 ^ M)).length ≤ M + 1 := by
          rw [length_encNat_eq_size]
          exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self M))
        omega
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    · rw [hll]
      have hlin : 2 * (8 * (encIn p).length + 7) + 1 = 16 * (encIn p).length + 15 := by omega
      rw [hlin]
      exact Nat.mul_le_mul_right _ hn_le
  · rw [hlen]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Polynomial-time certificate for `allBfLayers`. -/
theorem computableInPolyTime_allBfLayers :
    ComputableInPolyTime (fun p : List (List (Option ℕ)) × ℕ => allBfLayers p.1 p.2)
      (encPair encWeightMat encNat) (encList encBfLayers) := by
  unfold allBfLayers
  have hlist : ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × ℕ => List.range p.1.length)
      (encPair encWeightMat encNat) (encList encUnary) := by
    fun_prop
  exact ComputableInPolyTime.mapWithInput hlist computableInPolyTime_bfLayers

/-- Polynomial-time certificate for `bfDistFromLayers`. -/
theorem computableInPolyTime_bfDistFromLayers :
    ComputableInPolyTime (fun p : List (List (Option (ℕ × ℕ))) × ℕ => bfDistFromLayers p.1 p.2)
      (encPair encBfLayers encUnary) (encOption encNat) := by
  unfold bfDistFromLayers
  have hget : ComputableInPolyTime
      (fun p : List (List (Option (ℕ × ℕ))) × ℕ => (p.1.headD []).getD p.2 none)
      (encPair encBfLayers encUnary) (encOption (encPair encNat encUnary)) :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.headD []).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) none
  exact ComputableInPolyTime.optionMapWithInput hget
    ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _))

private lemma computableInPolyTime_bfReconstructBranch :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        if p.2 == p.1.1 then p.1 else (p.2, (p.2, p.1.1) :: p.1.2))
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      (encPair encUnary (encList (encPair encUnary encUnary))) := by
  let encAcc := encPair encUnary (encList (encPair encUnary encUnary))
  let encB := encPair encAcc encUnary
  have hsame : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1) encB encAcc :=
    ComputableInPolyTime.fst encAcc encUnary
  have hprev : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.2) encB encUnary :=
    ComputableInPolyTime.snd encAcc encUnary
  have hcur : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.1) encB encUnary :=
    (ComputableInPolyTime.fst encUnary (encList (encPair encUnary encUnary))).comp hsame
  have hedges : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2)
      encB (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd encUnary (encList (encPair encUnary encUnary))).comp hsame
  have hbeq : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.2 == p.1.1)
      encB encBool :=
    ComputableInPolyTime.unary_beq hprev hcur
  have hcons : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => (p.2, p.1.1) :: p.1.2)
      encB (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp ((hprev.prod hcur).prod hedges)
  exact ComputableInPolyTime.ite' hbeq hsame (hprev.prod hcons)

/-- Polynomial-time certificate for `bfReconstructStep`. -/
theorem computableInPolyTime_bfReconstructStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List (Option (ℕ × ℕ)) => bfReconstructStep p.1 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encBfLayer)
      (encPair encUnary (encList (encPair encUnary encUnary))) := by
  unfold bfReconstructStep
  let encAcc := encPair encUnary (encList (encPair encUnary encUnary))
  let encIn := encPair encAcc encBfLayer
  have hget : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List (Option (ℕ × ℕ)) => p.2.getD p.1.1 none)
      encIn (encOption (encPair encNat encUnary)) :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.snd encAcc encBfLayer)
      ((ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst encAcc encBfLayer))
      none
  refine ComputableInPolyTime.optionElimWithInput hget
    (ComputableInPolyTime.fst encAcc encBfLayer) ?_
  have harg : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × (ℕ × ℕ) => (q.1.1, q.2.2))
      (encPair encIn (encPair encNat encUnary)) (encPair encAcc encUnary) :=
    ((ComputableInPolyTime.fst encAcc encBfLayer).comp (ComputableInPolyTime.fst _ _)).prod
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _))
  exact computableInPolyTime_bfReconstructBranch.comp harg

/-- Polynomial-time certificate for `bfReconstructEdges`. -/
theorem computableInPolyTime_bfReconstructEdges :
    ComputableInPolyTime (fun p : List (List (Option (ℕ × ℕ))) × ℕ => bfReconstructEdges p.1 p.2)
      (encPair encBfLayers encUnary) (encList (encPair encUnary encUnary)) := by
  unfold bfReconstructEdges
  let encIn := encPair encBfLayers encUnary
  let encAcc := encPair encUnary (encList (encPair encUnary encUnary))
  have hlist : ComputableInPolyTime
      (fun p : List (List (Option (ℕ × ℕ))) × ℕ => p.1.take (p.1.length - 1))
      encIn encBfLayers := by
    have hlen : ComputableInPolyTime
        (fun p : List (List (Option (ℕ × ℕ))) × ℕ => p.1.length) encIn encUnary := by
      fun_prop
    exact ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1))
  have hinit : ComputableInPolyTime
      (fun p : List (List (Option (ℕ × ℕ))) × ℕ => (p.2, ([] : List (ℕ × ℕ))))
      encIn encAcc :=
    (ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const [])
  let B : (List (List (Option (ℕ × ℕ))) × ℕ) → ℕ :=
    fun p => 2 * (encIn p).length + 1 + (encIn p).length * (6 * (encIn p).length + 3)
  have hB : PolyBounded (fun p => (encIn p).length) B := by
    dsimp [B]
    exact (((PolyBounded.const 2).mul .self).add (.const 1)).add
      (PolyBounded.self.mul (((PolyBounded.const 6).mul .self).add (.const 3)))
  have hinv_fold : ∀ (p : List (List (Option (ℕ × ℕ))) × ℕ) (ls : List (List (Option (ℕ × ℕ)))),
      (∀ layer ∈ ls, layer ∈ p.1) →
      let res := ls.foldl bfReconstructStep (p.2, [])
      res.1 ≤ (encIn p).length ∧ res.2.length ≤ ls.length ∧
        ∀ e ∈ res.2, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length := by
    intro p ls hsub
    have hv_le : p.2 ≤ (encIn p).length := by
      have h := length_le_encPair_right encBfLayers encUnary p
      rw [encUnary_apply, List.length_replicate] at h
      exact h
    have hlayer_entry : ∀ layer ∈ p.1, ∀ x q, layer.getD x none = some q →
        q.2 ≤ (encIn p).length := by
      intro layer hlayer x q hq
      by_cases hxl : x < layer.length
      · rw [list_getD_of_lt _ _ _ hxl] at hq
        have hmem : some q ∈ layer := hq ▸ List.getElem_mem hxl
        have h1 : q.2 ≤ (encOption (encPair encNat encUnary) (some q)).length := by
          simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
            List.length_replicate]
          omega
        have h2 : (encOption (encPair encNat encUnary) (some q)).length ≤
            (encBfLayer layer).length :=
          (List.le_sum_of_mem (List.mem_map.mpr ⟨some q, hmem, rfl⟩)).trans
            (sum_length_le_length_encList _ layer)
        have h3 : (encBfLayer layer).length ≤ (encBfLayers p.1).length :=
          (List.le_sum_of_mem (List.mem_map.mpr ⟨layer, hlayer, rfl⟩)).trans
            (sum_length_le_length_encList _ p.1)
        exact h1.trans (h2.trans (h3.trans (length_le_encPair_left _ _ _)))
      · rw [list_getD_of_ge _ _ _ (by omega)] at hq
        cases hq
    suffices ∀ (acc : ℕ × List (ℕ × ℕ)),
        acc.1 ≤ (encIn p).length →
        (∀ e ∈ acc.2, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length) →
        let res := ls.foldl bfReconstructStep acc
        res.1 ≤ (encIn p).length ∧ res.2.length ≤ acc.2.length + ls.length ∧
          ∀ e ∈ res.2, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length by
      simpa using this (p.2, []) hv_le (by simp)
    induction ls with
    | nil =>
      intro acc h1 h2
      exact ⟨h1, le_rfl, h2⟩
    | cons layer rest ih =>
      intro acc h1 h2
      simp only [List.foldl_cons, List.length_cons]
      have hlayer : layer ∈ p.1 := hsub layer List.mem_cons_self
      have hrest : ∀ l ∈ rest, l ∈ p.1 := fun l hl => hsub l (List.mem_cons_of_mem _ hl)
      have hstep_ok :
          (bfReconstructStep acc layer).1 ≤ (encIn p).length ∧
          (bfReconstructStep acc layer).2.length ≤ acc.2.length + 1 ∧
          ∀ e ∈ (bfReconstructStep acc layer).2,
            e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length := by
        unfold bfReconstructStep
        cases hq : layer.getD acc.1 none with
        | none => exact ⟨h1, Nat.le_succ _, h2⟩
        | some q =>
          dsimp only [Option.elim_some]
          split_ifs
          · exact ⟨h1, Nat.le_succ _, h2⟩
          · refine ⟨hlayer_entry layer hlayer acc.1 q hq, by simp, ?_⟩
            intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | he'
            · exact ⟨hlayer_entry layer hlayer acc.1 q hq, h1⟩
            · exact h2 e he'
      obtain ⟨ha, hb, hc⟩ := ih hrest (bfReconstructStep acc layer) hstep_ok.1 hstep_ok.2.2
      exact ⟨ha, by omega, hc⟩
  have hfold : ComputableInPolyTime
      (fun p : List (List (Option (ℕ × ℕ))) × ℕ =>
        (p.1.take (p.1.length - 1)).foldl bfReconstructStep (p.2, []))
      encIn encAcc := by
    refine ComputableInPolyTime.foldl' hlist hinit computableInPolyTime_bfReconstructStep hB ?_
    intro p i _
    set ls := (p.1.take (p.1.length - 1)).take i
    have hsub : ∀ layer ∈ ls, layer ∈ p.1 := fun layer hl =>
      List.mem_of_mem_take (List.mem_of_mem_take hl)
    obtain ⟨h1, h2, h3⟩ := hinv_fold p ls hsub
    set res := ls.foldl bfReconstructStep (p.2, [])
    have hls_le : ls.length ≤ (encIn p).length := by
      have hlen1 : ls.length ≤ p.1.length := by simp [ls]
      exact hlen1.trans ((length_le_length_encList _ p.1).trans (length_le_encPair_left _ _ _))
    have hed_len : (encList (encPair encUnary encUnary) res.2).length ≤
        (encIn p).length * (6 * (encIn p).length + 3) := by
      refine (length_encList_le (encPair encUnary encUnary) res.2
        (b := 3 * (encIn p).length + 1) ?_).trans ?_
      · intro e he
        obtain ⟨he1, he2⟩ := h3 e he
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      · have : 2 * (3 * (encIn p).length + 1) + 1 = 6 * (encIn p).length + 3 := by omega
        rw [this]
        exact Nat.mul_le_mul_right _ (h2.trans hls_le)
    simp only [encAcc, length_encPair, encUnary_apply, List.length_replicate, B]
    omega
  exact (ComputableInPolyTime.snd _ _).comp hfold

/-- Polynomial-time certificate for `detNearestRaw`. -/
theorem computableInPolyTime_detNearestRaw :
    ComputableInPolyTime
      (fun p : ((List (List (List (Option (ℕ × ℕ)))) × List Bool) × ℕ) × ℕ =>
        detNearestRaw p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encBfLayers) (encList encBool)) encUnary) encUnary)
      encUnary := by
  unfold detNearestRaw
  let encIn := encPair (encPair (encPair (encList encBfLayers) (encList encBool)) encUnary) encUnary
  let encS := encOption (encPair encNat encUnary)
  let encPar := encPair encBfLayers (encList encBool)
  have hpar : ComputableInPolyTime
      (fun p : ((List (List (List (Option (ℕ × ℕ)))) × List Bool) × ℕ) × ℕ =>
        (p.1.1.1.getD p.2 [], p.1.1.2))
      encIn encPar := by
    have h1 : ComputableInPolyTime
        (fun p : ((List (List (List (Option (ℕ × ℕ)))) × List Bool) × ℕ) × ℕ =>
          p.1.1.1.getD p.2 []) encIn encBfLayers :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) []
    have h2 : ComputableInPolyTime
        (fun p : ((List (List (List (Option (ℕ × ℕ)))) × List Bool) × ℕ) × ℕ =>
          p.1.1.2) encIn (encList encBool) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact h1.prod h2
  have hlist : ComputableInPolyTime
      (fun p : ((List (List (List (Option (ℕ × ℕ)))) × List Bool) × ℕ) × ℕ =>
        List.range p.1.1.2.length) encIn (encList encUnary) := by
    have hlenB : ComputableInPolyTime (List.length (α := Bool)) (encList encBool) encUnary := by
      fun_prop
    have hbits : ComputableInPolyTime
        (fun p : ((List (List (List (Option (ℕ × ℕ)))) × List Bool) × ℕ) × ℕ => p.1.1.2)
        encIn (encList encBool) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.unary_range' (hlenB.comp hbits)
  have hstep : ComputableInPolyTime
      (fun q : ((List (List (Option (ℕ × ℕ))) × List Bool) × Option (ℕ × ℕ)) × ℕ =>
        if q.1.1.2.getD q.2 false then
          (bfDistFromLayers q.1.1.1 q.2).elim q.1.2 fun dv =>
            bfBetter q.1.2 (some (dv, q.2))
        else q.1.2)
      (encPair (encPair encPar encS) encUnary) encS := by
    let encQ := encPair (encPair encPar encS) encUnary
    have hbit : ComputableInPolyTime
        (fun q : ((List (List (Option (ℕ × ℕ))) × List Bool) × Option (ℕ × ℕ)) × ℕ =>
          q.1.1.2.getD q.2 false) encQ encBool :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) false
    have hacc : ComputableInPolyTime
        (fun q : ((List (List (Option (ℕ × ℕ))) × List Bool) × Option (ℕ × ℕ)) × ℕ => q.1.2)
        encQ encS :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hdist : ComputableInPolyTime
        (fun q : ((List (List (Option (ℕ × ℕ))) × List Bool) × Option (ℕ × ℕ)) × ℕ =>
          bfDistFromLayers q.1.1.1 q.2) encQ (encOption encNat) := by
      have harg : ComputableInPolyTime
          (fun q : ((List (List (Option (ℕ × ℕ))) × List Bool) × Option (ℕ × ℕ)) × ℕ =>
            (q.1.1.1, q.2)) encQ (encPair encBfLayers encUnary) :=
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.snd _ _)
      exact computableInPolyTime_bfDistFromLayers.comp harg
    have hbody : ComputableInPolyTime
        (fun q : ((List (List (Option (ℕ × ℕ))) × List Bool) × Option (ℕ × ℕ)) × ℕ =>
          (bfDistFromLayers q.1.1.1 q.2).elim q.1.2 fun dv =>
            bfBetter q.1.2 (some (dv, q.2))) encQ encS := by
      refine ComputableInPolyTime.optionElimWithInput hdist hacc ?_
      have hacc1 := hacc.comp (ComputableInPolyTime.fst encQ encNat)
      have hv1 : ComputableInPolyTime
          (fun r : (((List (List (Option (ℕ × ℕ))) × List Bool) × Option (ℕ × ℕ)) × ℕ) × ℕ =>
            r.1.2) (encPair encQ encNat) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hcand := (ComputableInPolyTime.optionSome _).comp
        ((ComputableInPolyTime.snd encQ encNat).prod hv1)
      exact computableInPolyTime_bfBetter.comp (hacc1.prod hcand)
    exact ComputableInPolyTime.ite' hbit hbody hacc
  let B : (((List (List (List (Option (ℕ × ℕ)))) × List Bool) × ℕ) × ℕ) → ℕ :=
    fun p => 3 * (encIn p).length + 5
  have hB : PolyBounded (fun p => (encIn p).length) B := by
    dsimp [B]
    exact ((PolyBounded.const 3).mul .self).add (.const 5)
  have hfold : ComputableInPolyTime
      (fun p : ((List (List (List (Option (ℕ × ℕ)))) × List Bool) × ℕ) × ℕ =>
        (List.range p.1.1.2.length).foldl (fun acc v =>
          if p.1.1.2.getD v false then
            (bfDistFromLayers (p.1.1.1.getD p.2 []) v).elim acc fun dv =>
              bfBetter acc (some (dv, v))
          else acc) none)
      encIn encS := by
    refine ComputableInPolyTime.foldlWith
      (step := fun (par : List (List (Option (ℕ × ℕ))) × List Bool)
          (acc : Option (ℕ × ℕ)) (v : ℕ) =>
        if par.2.getD v false then
          (bfDistFromLayers par.1 v).elim acc fun dv => bfBetter acc (some (dv, v))
        else acc)
      hpar hlist (ComputableInPolyTime.const none) hstep hB ?_
    intro p i _
    have hL_tab : (encList encBfLayers p.1.1.1).length ≤ (encIn p).length :=
      ((length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)).trans
        (length_le_encPair_left _ _ _)
    have hL_bits : (encList encBool p.1.1.2).length ≤ (encIn p).length :=
      ((length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _)).trans
        (length_le_encPair_left _ _ _)
    have hdist_le : ∀ v dv, bfDistFromLayers (p.1.1.1.getD p.2 []) v = some dv →
        (encNat dv).length ≤ (encIn p).length := by
      intro v dv hdv
      unfold bfDistFromLayers at hdv
      cases hq : ((p.1.1.1.getD p.2 []).headD []).getD v none with
      | none => rw [hq] at hdv; cases hdv
      | some q =>
        rw [hq] at hdv
        simp only [Option.map_some, Option.some.injEq] at hdv
        subst hdv
        by_cases hu : p.2 < p.1.1.1.length
        · rw [list_getD_of_lt _ _ _ hu] at hq
          set ls := p.1.1.1[p.2]
          have hls_mem : ls ∈ p.1.1.1 := List.getElem_mem hu
          cases hls_eq : ls with
          | nil => rw [hls_eq] at hq; simp at hq
          | cons hd tl =>
            rw [hls_eq] at hq
            simp only [List.headD_cons] at hq
            by_cases hvl : v < hd.length
            · rw [list_getD_of_lt _ _ _ hvl] at hq
              have hq_mem : some q ∈ hd := hq ▸ List.getElem_mem hvl
              have hhd_mem : hd ∈ ls := hls_eq ▸ List.mem_cons_self
              have h1 : (encNat q.1).length ≤
                  (encOption (encPair encNat encUnary) (some q)).length := by
                simp only [encOption_some, List.length_cons, length_encPair]; omega
              have h2 : (encOption (encPair encNat encUnary) (some q)).length ≤
                  (encBfLayer hd).length :=
                (List.le_sum_of_mem (List.mem_map.mpr ⟨some q, hq_mem, rfl⟩)).trans
                  (sum_length_le_length_encList _ hd)
              have h3 : (encBfLayer hd).length ≤ (encBfLayers ls).length :=
                (List.le_sum_of_mem (List.mem_map.mpr ⟨hd, hhd_mem, rfl⟩)).trans
                  (sum_length_le_length_encList _ ls)
              have h4 : (encBfLayers ls).length ≤ (encList encBfLayers p.1.1.1).length :=
                (List.le_sum_of_mem (List.mem_map.mpr ⟨ls, hls_mem, rfl⟩)).trans
                  (sum_length_le_length_encList _ p.1.1.1)
              exact h1.trans (h2.trans (h3.trans (h4.trans hL_tab)))
            · rw [list_getD_of_ge _ _ _ (by omega)] at hq; cases hq
        · rw [list_getD_of_ge p.1.1.1 p.2 [] (by omega)] at hq; simp at hq
    suffices ∀ (xs : List ℕ) (acc : Option (ℕ × ℕ)),
        (∀ x ∈ xs, x < p.1.1.2.length) →
        (encS acc).length ≤ B p →
        (encS (xs.foldl (fun a v =>
          if p.1.1.2.getD v false then
            (bfDistFromLayers (p.1.1.1.getD p.2 []) v).elim a fun dv =>
              bfBetter a (some (dv, v))
          else a) acc)).length ≤ B p by
      exact this _ none (fun x hx => List.mem_range.mp (List.mem_of_mem_take hx))
        (by simp [encS, B])
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      refine ih _ (fun y hy => hxs y (List.mem_cons_of_mem x hy)) ?_
      by_cases hbx : p.1.1.2.getD x false = true
      · rw [ite_eq_left hbx]
        cases hdv : bfDistFromLayers (p.1.1.1.getD p.2 []) x with
        | none => exact hacc
        | some dv =>
          dsimp only [Option.elim_some]
          rcases bfBetter_mem (a := acc) (b := some (dv, x)) rfl with h1 | h2
          · rw [h1]; exact hacc
          · rw [h2]
            have h1 := hdist_le x dv hdv
            have h2' : x ≤ (encIn p).length :=
              ((hxs x List.mem_cons_self).le.trans (length_le_length_encList _ p.1.1.2)).trans
                hL_bits
            simp only [encS, encOption_some, List.length_cons, length_encPair, encUnary_apply,
              List.length_replicate, B]
            omega
      · rw [ite_eq_right hbx]; exact hacc
  exact ComputableInPolyTime.optionElimWithInput hfold
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _))

end Papers.arxiv_2410_08170
