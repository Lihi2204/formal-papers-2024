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

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2406_19514.ArcModFPT
public import Papers.arxiv_2406_19514.CliqueToOpenTCC

import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# White-Cluster Claims and Polynomial-Time Compressions to `Clique` (`arXiv:2406.19514`, §4)

Under standard Lean axioms, this module formalizes:
* **Claim 13 (`Main-Transitivity.tex:1188`)**: adjacent white vertices outside an inherent
  transitivity modulator `B` of the reachability graph are true twins in `G'`.
* **Claim 14 (`Main-Transitivity.tex:1206`)**: no blue vertex has neighbors in more than one white
  cluster of `G'`.
* **Claim 17 (`Main-Transitivity.tex:1269`, `claim_white_are_universal_dir`,
  `claim_white_are_universal_undir`)**: when `M` is a pure arc-addition set with endpoints
  in `B`, every white vertex is adjacent to every other vertex in its connected component of `G'`.
* Executable bidirectional adjacency (`biAdj`, `biAdj_eq_true_iff`, `biAdj_symm`, `biAdj_irrefl`)
  and polynomial-time reduction rules RR 1, RR 2, RR 3 (`compressWithModulator`) compressing
  `Open-TCC` with inherent modulator `B` to `Clique` with `O(|B|^2)` vertices and `O(|B|^3)` edges,
  and pure-addition compression (`compressWithAddition`) to `Clique` with `O(|B|)` vertices and
  `O(|B|^2)` edges.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Claims `\ref{claim:real twins}`, `\ref{claim:red_deg_one}`,
  and `\ref{white are universal}` -/

/-- **Claim (`\label{claim:real twins}`, directed, `Main-Transitivity.tex:1188`)**:
if `B` is an inherent transitivity modulator of
`G_R = 𝒢.toDirTemporalGraph.reachabilityDigraph strict` and `u, v ∈ U` are adjacent white vertices
(`u.1 ∉ B`, `v.1 ∉ B`) in `G' = G_R.toSimpleGraphStrict.induce U`, then `N_{G'}[u] = N_{G'}[v]`. -/
theorem claim_real_twins_dir {V : Type*} (𝒢 : DirectedTemporalGraph V) (strict : Bool)
    {B U : Set V}
    (hB : Digraph.IsInherentTransitivityModulator (𝒢.reachabilityDigraph strict) B)
    {u v : U} (hu : u.1 ∉ B) (hv : v.1 ∉ B)
    (huv : ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj u v) (w : U) :
    (w = u ∨ ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj u w) ↔
      (w = v ∨ ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj v w) := by
  exact Digraph.trueTwins_of_isInherentTransitivityModulator hB hu hv huv w

/-- **Claim (`\label{claim:real twins}`, undirected, `Main-Transitivity.tex:1188`)**:
undirected reachability specialization of Claim `\ref{claim:real twins}`. -/
theorem claim_real_twins_undir {V : Type*} (𝒢 : TemporalGraph V) (strict : Bool)
    {B U : Set V}
    (hB : Digraph.IsInherentTransitivityModulator (𝒢.reachabilityDigraph strict) B)
    {u v : U} (hu : u.1 ∉ B) (hv : v.1 ∉ B)
    (huv : ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj u v) (w : U) :
    (w = u ∨ ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj u w) ↔
      (w = v ∨ ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj v w) := by
  exact Digraph.trueTwins_of_isInherentTransitivityModulator hB hu hv huv w

/-- **Claim (`\label{claim:red_deg_one}`, directed, `Main-Transitivity.tex:1206`)**:
under an inherent transitivity modulator `B` of `G_R`, if any vertex `b ∈ U` (in particular any blue
vertex) is adjacent in `G'` to two distinct white vertices `u, v ∈ U`, then `u` and `v` are directly
adjacent in `G'` (hence belong to the same white cluster). -/
theorem claim_red_deg_one_dir {V : Type*} (𝒢 : DirectedTemporalGraph V) (strict : Bool)
    {B U : Set V}
    (hB : Digraph.IsInherentTransitivityModulator (𝒢.reachabilityDigraph strict) B)
    {b u v : U} (hu : u.1 ∉ B) (hv : v.1 ∉ B)
    (hbu : ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj b u)
    (hbv : ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj b v) (huv : u ≠ v) :
    ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj u v := by
  exact Digraph.adj_of_common_neighbor_of_isInherentTransitivityModulator hB hu hv hbu hbv huv

/-- **Claim (`\label{claim:red_deg_one}`, undirected, `Main-Transitivity.tex:1206`)**:
undirected reachability specialization of Claim `\ref{claim:red_deg_one}`. -/
theorem claim_red_deg_one_undir {V : Type*} (𝒢 : TemporalGraph V) (strict : Bool)
    {B U : Set V}
    (hB : Digraph.IsInherentTransitivityModulator (𝒢.reachabilityDigraph strict) B)
    {b u v : U} (hu : u.1 ∉ B) (hv : v.1 ∉ B)
    (hbu : ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj b u)
    (hbv : ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj b v) (huv : u ≠ v) :
    ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj u v := by
  exact Digraph.adj_of_common_neighbor_of_isInherentTransitivityModulator hB hu hv hbu hbv huv

/-- **Claim (`\label{white are universal}`, directed, `Main-Transitivity.tex:1269`)**:
if `M ⊆ B ×ˢ B` is a pure arc-addition set (`A ∩ M = ∅`) towards transitivity of `G_R`, then every
white vertex `u ∈ U` (`u.1 ∉ B`) is adjacent in `G'` to every other vertex `z ∈ U` in its connected
component of `G'`. -/
theorem claim_white_are_universal_dir {V : Type*} (𝒢 : DirectedTemporalGraph V) (strict : Bool)
    {B U : Set V} {M : Set (V × V)} (hMB : M ⊆ B ×ˢ B)
    (hM : Digraph.IsArcAdditionSet (𝒢.reachabilityDigraph strict) M)
    {u z : U} (hu : u.1 ∉ B)
    (hreach : ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Reachable u z)
    (huz : u ≠ z) :
    ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj u z := by
  exact Digraph.adj_of_reachable_of_isArcAdditionSet hMB hM hu hreach huz

/-- **Claim (`\label{white are universal}`, undirected, `Main-Transitivity.tex:1269`)**:
undirected reachability specialization of Claim `\ref{white are universal}`. -/
theorem claim_white_are_universal_undir {V : Type*} (𝒢 : TemporalGraph V) (strict : Bool)
    {B U : Set V} {M : Set (V × V)} (hMB : M ⊆ B ×ˢ B)
    (hM : Digraph.IsArcAdditionSet (𝒢.reachabilityDigraph strict) M)
    {u z : U} (hu : u.1 ∉ B)
    (hreach : ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Reachable u z)
    (huz : u ≠ z) :
    ((𝒢.reachabilityDigraph strict).toSimpleGraphStrict.induce U).Adj u z := by
  exact Digraph.adj_of_reachable_of_isArcAdditionSet hMB hM hu hreach huz

/-! ### Executable Bidirectional Adjacency and `HasBiClique` -/

/-- Strict bidirectional adjacency predicate on arc list `A`. -/
def biAdj (A : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && decide ((u, v) ∈ A) && decide ((v, u) ∈ A)

theorem biAdj_eq_true_iff {A : List (ℕ × ℕ)} {u v : ℕ} :
    biAdj A u v = true ↔ u ≠ v ∧ (u, v) ∈ A ∧ (v, u) ∈ A := by
  simp [biAdj, and_assoc]

theorem biAdj_symm (A : List (ℕ × ℕ)) (u v : ℕ) : biAdj A u v = biAdj A v u := by
  apply Bool.eq_iff_iff.mpr
  simp only [biAdj_eq_true_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩

@[simp]
theorem biAdj_irrefl (A : List (ℕ × ℕ)) (u : ℕ) : biAdj A u u = false := by
  simp [biAdj]

theorem computableInPolyTime_biAdj :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ biAdj p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) encBool := by
  unfold biAdj
  let encA := encList (encPair encNat encNat)
  let enc1 := encPair encA encNat
  let enc2 := encPair enc1 encNat
  have hA := (fst encA encNat).comp (fst enc1 encNat)
  have hu := (snd encA encNat).comp (fst enc1 encNat)
  have hv := snd enc1 encNat
  exact bool_and'
    (bool_and' (bool_not.comp (decide_eq' hu hv)) (decide_mem hA (hu.prod hv)))
    (decide_mem hA (hv.prod hu))

/-- Existence of a `k`-clique in `(U, biAdj A)`. -/
@[expose] def HasBiClique (U : List ℕ) (A : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧ (∀ u ∈ S, u ∈ U) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → biAdj A u v = true

theorem mem_DirOpenTCC_iff_hasBiClique (strict : Bool) (I : TCCInstance) :
    I ∈ DirOpenTCC strict ↔
      HasBiClique I.tgraph.distinctVerts (dirReachArcs strict I.tgraph) I.k := by
  classical
  set 𝒢 := I.tgraph
  set A := dirReachArcs strict 𝒢
  constructor
  · rintro ⟨C, hkC, hopen⟩
    rw [DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique,
      Digraph.isBidirectionalClique_iff] at hopen
    obtain ⟨D, hDC, hDcard⟩ := Finset.exists_subset_card_eq hkC
    have hinj : Set.InjOn Subtype.val (D : Set {v // v ∈ I.tgraph.vertices}) :=
      fun _ _ _ _ h ↦ Subtype.ext h
    refine ⟨D.image Subtype.val, by rw [Finset.card_image_of_injOn hinj, hDcard],
      fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact TemporalGraphData.mem_distinctVerts.mpr u.2
    · obtain ⟨u, huD, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hvD, rfl⟩ := Finset.mem_image.mp hy
      have huv : u ≠ v := fun h ↦ hxy (congrArg Subtype.val h)
      have hbi := hopen (hDC huD) (hDC hvD) huv
      rw [biAdj_eq_true_iff]
      exact ⟨hxy, (mem_dirReachArcs_iff strict 𝒢).mpr ⟨u.2, v.2, hbi.1⟩,
        (mem_dirReachArcs_iff strict 𝒢).mpr ⟨v.2, u.2, hbi.2⟩⟩
  · rintro ⟨S, hScard, hSU, hSadj⟩
    by_cases hk0 : I.k = 0
    · refine ⟨∅, by simp [hk0], ?_⟩
      rw [DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique]
      simp
    have hSpos : 0 < S.card := by omega
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hSpos
    have hs₀V : s₀ ∈ 𝒢.vertices := TemporalGraphData.mem_distinctVerts.mp (hSU s₀ hs₀)
    let f : ℕ → {v // v ∈ 𝒢.vertices} := fun x ↦
      if hx : x ∈ S then ⟨x, TemporalGraphData.mem_distinctVerts.mp (hSU x hx)⟩ else ⟨s₀, hs₀V⟩
    have hinj : Set.InjOn f (S : Set ℕ) := by
      intro a ha b hb hab
      have ha' : (f a).1 = a := by simp [f, Finset.mem_coe.mp ha]
      have hb' : (f b).1 = b := by simp [f, Finset.mem_coe.mp hb]
      rw [← ha', ← hb', hab]
    refine ⟨S.image f, by rw [Finset.card_image_of_injOn hinj, hScard], ?_⟩
    rw [DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique,
      Digraph.isBidirectionalClique_iff]
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hab : a ≠ b := fun h ↦ huv (by subst h; rfl)
    have hfa : (f a).1 = a := by simp [f, ha]
    have hfb : (f b).1 = b := by simp [f, hb]
    obtain ⟨_, habA, hbaA⟩ := biAdj_eq_true_iff.mp (hSadj a ha b hb hab)
    have hr1 : (𝒢.toDirTemporalGraph.reachabilityDigraph strict).Adj
        ⟨a, TemporalGraphData.mem_distinctVerts.mp (hSU a ha)⟩
        ⟨b, TemporalGraphData.mem_distinctVerts.mp (hSU b hb)⟩ :=
      ((mem_dirReachArcs_iff strict 𝒢).mp habA).2.2
    have hr2 : (𝒢.toDirTemporalGraph.reachabilityDigraph strict).Adj
        ⟨b, TemporalGraphData.mem_distinctVerts.mp (hSU b hb)⟩
        ⟨a, TemporalGraphData.mem_distinctVerts.mp (hSU a ha)⟩ :=
      ((mem_dirReachArcs_iff strict 𝒢).mp hbaA).2.2
    have hfa_eq : f a = ⟨a, TemporalGraphData.mem_distinctVerts.mp (hSU a ha)⟩ := Subtype.ext hfa
    have hfb_eq : f b = ⟨b, TemporalGraphData.mem_distinctVerts.mp (hSU b hb)⟩ := Subtype.ext hfb
    rw [hfa_eq, hfb_eq]
    exact ⟨hr1, hr2⟩

theorem ofAdj_biAdj_mem_Clique_iff {U : List ℕ} (hnd : U.Nodup) (A : List (ℕ × ℕ)) (k : ℕ) :
    (⟨Graph.ofAdj U (biAdj A), k⟩ : CliqueInstance) ∈ Clique ↔ HasBiClique U A k := by
  classical
  rw [mem_Clique_iff]
  constructor
  · rintro ⟨Idx, hIdxV, hcl⟩
    rw [SimpleGraph.isNClique_iff] at hcl
    rcases hcl with ⟨hadj, hcard⟩
    have hlt : ∀ i ∈ Idx, i < U.length := fun i hi ↦ List.mem_range.mp (hIdxV i hi)
    let f : ℕ → ℕ := fun i ↦ U.getD i 0
    have hinj : Set.InjOn f (Idx : Set ℕ) := by
      intro i hi j hj hij
      dsimp only [f] at hij
      rw [List.getD_eq_getElem _ _ (hlt i hi), List.getD_eq_getElem _ _ (hlt j hj)] at hij
      exact (hnd.getElem_inj_iff (hi := hlt i hi) (hj := hlt j hj)).mp hij
    refine ⟨Idx.image f, by rw [Finset.card_image_of_injOn hinj, hcard], fun x hx ↦ ?_,
      fun x hx y hy hxy ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [f]
      rw [List.getD_eq_getElem _ _ (hlt i hi)]
      exact List.getElem_mem (hlt i hi)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
      obtain ⟨_, hi', hj', hor⟩ := (Graph.ofAdj_adj (vs := U) (adj := biAdj A)).mp (hadj hi hj hij)
      dsimp only [f]
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
      rw [biAdj_symm A U[j] U[i], Bool.or_self] at hor
      exact hor
  · rintro ⟨S, hScard, hSU, hSadj⟩
    have hinj : Set.InjOn U.idxOf (S : Set ℕ) := fun a ha b hb hab ↦
      (List.idxOf_inj (hSU a ha)).mp hab
    refine ⟨S.image U.idxOf, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      exact List.mem_range.mpr (List.idxOf_lt_length_of_mem (hSU a ha))
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨fun i hi j hj hij ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hScard]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have hab : a ≠ b := fun h ↦ hij (h ▸ rfl)
      have ha_lt := List.idxOf_lt_length_of_mem (hSU a ha)
      have hb_lt := List.idxOf_lt_length_of_mem (hSU b hb)
      rw [Graph.ofAdj_adj]
      refine ⟨hij, ha_lt, hb_lt, ?_⟩
      rw [Bool.or_eq_true]
      left
      rw [List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt]
      exact hSadj a ha b hb hab

/-! ### Reduction Rules RR 1, RR 2, and RR 3 -/

/-- Degree of `v` in `(U, biAdj A)`. -/
@[expose] def degIn (A : List (ℕ × ℕ)) (U : List ℕ) (v : ℕ) : ℕ :=
  (U.filter (biAdj A v)).length

/-- Number of white (`∉ B`) neighbors of `u` in `(U, biAdj A)`. -/
@[expose] def whiteDeg (A : List (ℕ × ℕ)) (B U : List ℕ) (u : ℕ) : ℕ :=
  (U.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w).length

/-- Parallel RR 1 step: keep only vertices of degree `≥ k - 1` in `(U, biAdj A)`. -/
def rr1Step (A : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) : List ℕ :=
  U.filter fun v ↦ decide (k - 1 ≤ degIn A U v)

/-- Exhaustive RR 1 (`|V|` iterations). -/
def rr1Exhaustive (A : List (ℕ × ℕ)) (k : ℕ) (V : List ℕ) : List ℕ :=
  (rr1Step A k)^[V.length] V

/-- RR 2 trigger: does some white vertex in `U` have at least `k - 1` white neighbors in `U`? -/
def rr2Bool (A : List (ℕ × ℕ)) (B : List ℕ) (k : ℕ) (U : List ℕ) : Bool :=
  U.any fun u ↦ (!decide (u ∈ B)) && decide (k - 1 ≤ whiteDeg A B U u)

theorem rr2Bool_eq_true_iff (A : List (ℕ × ℕ)) (B : List ℕ) (k : ℕ) (U : List ℕ) :
    rr2Bool A B k U = true ↔
      ∃ u ∈ U, u ∉ B ∧ k - 1 ≤ whiteDeg A B U u := by
  simp [rr2Bool]

/-- Minimum-label representative test for each white cluster of `(U, biAdj A)` outside `B`. -/
def isClusterMin (A : List (ℕ × ℕ)) (B U : List ℕ) (u : ℕ) : Bool :=
  (!decide (u ∈ B)) &&
    U.all fun w ↦ (!decide (w < u)) || decide (w ∈ B) || !biAdj A u w

/-- One RR 3 step: when `|B| + 1 < k' ≤ |U|`, remove the minimum vertex of each white cluster and
decrement `k'` by `1`. -/
def rr3Step (A : List (ℕ × ℕ)) (B : List ℕ) (st : List ℕ × ℕ) : List ℕ × ℕ :=
  if decide (B.length + 1 < st.2) && decide (st.2 ≤ st.1.length) then
    (st.1.filter fun u ↦ !isClusterMin A B st.1 u, st.2 - 1)
  else st

/-- Exhaustive RR 3 (`|U₁|` iterations). -/
def rr3Exhaustive (A : List (ℕ × ℕ)) (B U₁ : List ℕ) (k : ℕ) : List ℕ × ℕ :=
  (rr3Step A B)^[U₁.length] (U₁, k)

/-- Trivial yes-instance of `Clique` (`K_1`, `m = 1`). -/
def trivialYesClique : CliqueInstance :=
  ⟨⟨[0], []⟩, 1⟩

/-- Trivial no-instance of `Clique` (empty graph, `m = 1`). -/
def trivialNoClique : CliqueInstance :=
  ⟨⟨[], []⟩, 1⟩

theorem trivialYesClique_mem : trivialYesClique ∈ Clique := by
  rw [mem_Clique_iff]
  refine ⟨{0}, by simp [trivialYesClique], ?_⟩
  rw [SimpleGraph.isNClique_iff]
  exact ⟨by simp, rfl⟩

theorem trivialNoClique_notMem : trivialNoClique ∉ Clique := by
  rw [mem_Clique_iff]
  rintro ⟨S, hSV, hcl⟩
  rw [SimpleGraph.isNClique_iff] at hcl
  have hcard : S.card = 1 := hcl.2
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact List.not_mem_nil (hSV x hx)

@[simp]
theorem trivialYesClique_distinctVertices_length :
    trivialYesClique.graph.distinctVertices.length = 1 := by
  rfl

@[simp]
theorem trivialYesClique_normEdges_length :
    (normEdges trivialYesClique.graph).length = 0 := by
  refine List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun uv huv ↦ ?_)
  obtain ⟨h1, h2, _⟩ := mem_normEdges.mp huv
  rw [trivialYesClique_distinctVertices_length] at h2
  omega

@[simp]
theorem trivialNoClique_distinctVertices_length :
    trivialNoClique.graph.distinctVertices.length = 0 := by
  rfl

@[simp]
theorem trivialNoClique_normEdges_length :
    (normEdges trivialNoClique.graph).length = 0 := by
  refine List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun uv huv ↦ ?_)
  obtain ⟨_, h2, _⟩ := mem_normEdges.mp huv
  rw [trivialNoClique_distinctVertices_length] at h2
  omega

/-- Full RR 1 + RR 2 + RR 3 polynomial-time compression from `(V, A, k, B_in)` to `CliqueInstance`
(`O(|B|^2)` vertices, max degree `≤ 2|B|`, `O(|B|^3)` edges). -/
def compressWithModulator (V : List ℕ) (A : List (ℕ × ℕ)) (k : ℕ) (B_in : List ℕ) :
    CliqueInstance :=
  let B := V.filter (· ∈ B_in)
  let U₁ := rr1Exhaustive A k V
  if decide (k = 0) then trivialYesClique
  else if decide (k = 1) then
    if U₁.isEmpty then trivialNoClique else trivialYesClique
  else if decide (U₁.length < k) then trivialNoClique
  else if rr2Bool A B k U₁ then trivialYesClique
  else
    let st := rr3Exhaustive A B U₁ k
    let U_star := st.1
    let k_star := st.2
    if decide (U_star.length < k_star) then trivialNoClique
    else if decide (k_star ≤ 1) then trivialYesClique
    else ⟨Graph.ofAdj U_star (biAdj A), k_star⟩

/-! ### Polynomial-time Computability of `compressWithModulator` and Reduction-Rule Primitives -/

/-- Bundled input tuple `(((V, A), k), B_in)` for polynomial-time modulator compression. -/
abbrev CompressInput := ((List ℕ × List (ℕ × ℕ)) × ℕ) × List ℕ

/-- Binary framing encoding of `CompressInput`. -/
@[expose] def encCompressInput : CompressInput ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) encNat)
    (encList encNat)

theorem encCompressInput_v_polyTime :
    ComputableInPolyTime (fun p : CompressInput ↦ p.1.1.1) encCompressInput (encList encNat) := by
  unfold encCompressInput; fun_prop

theorem encCompressInput_a_polyTime :
    ComputableInPolyTime (fun p : CompressInput ↦ p.1.1.2) encCompressInput
      (encList (encPair encNat encNat)) := by
  unfold encCompressInput; fun_prop

theorem encCompressInput_k_polyTime :
    ComputableInPolyTime (fun p : CompressInput ↦ p.1.2) encCompressInput encNat := by
  unfold encCompressInput; fun_prop

theorem encCompressInput_b_polyTime :
    ComputableInPolyTime (fun p : CompressInput ↦ p.2) encCompressInput (encList encNat) := by
  unfold encCompressInput; fun_prop

theorem computableInPolyTime_degIn :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ degIn p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat) encNat := by
  unfold degIn
  let encA := encList (encPair encNat encNat)
  let enc1 := encPair encA (encList encNat)
  let enc2 := encPair enc1 encNat
  apply unary_to_binary.comp
  apply (length_list encNat).comp
  apply filterWithInput ((snd encA (encList encNat)).comp (fst enc1 encNat))
  have hA := (fst encA (encList encNat)).comp ((fst enc1 encNat).comp (fst enc2 encNat))
  have hv := (snd enc1 encNat).comp (fst enc2 encNat)
  have hw := snd enc2 encNat
  exact computableInPolyTime_biAdj.comp ((hA.prod hv).prod hw)

theorem computableInPolyTime_whiteDeg :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × ℕ ↦ whiteDeg p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encPair encNat encNat)) (encList encNat))
        (encList encNat)) encNat) encNat := by
  unfold whiteDeg
  let encA := encList (encPair encNat encNat)
  let encAB := encPair encA (encList encNat)
  let encABU := encPair encAB (encList encNat)
  let encIn := encPair encABU encNat
  apply unary_to_binary.comp
  apply (length_list encNat).comp
  apply filterWithInput ((snd encAB (encList encNat)).comp (fst encABU encNat))
  have hAB := (fst encAB (encList encNat)).comp ((fst encABU encNat).comp (fst encIn encNat))
  have hA := (fst encA (encList encNat)).comp hAB
  have hB := (snd encA (encList encNat)).comp hAB
  have hu := (snd encABU encNat).comp (fst encIn encNat)
  have hw := snd encIn encNat
  exact bool_and' (bool_not.comp (decide_mem hB hw))
    (computableInPolyTime_biAdj.comp ((hA.prod hu).prod hw))

theorem rr1Step_iter_sublist (A : List (ℕ × ℕ)) (k : ℕ) (V : List ℕ) :
    ∀ n : ℕ, (rr1Step A k)^[n] V <+ V := by
  intro n
  induction n with
  | zero => exact List.Sublist.refl V
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist.trans ih

theorem rr1Exhaustive_sublist (A : List (ℕ × ℕ)) (k : ℕ) (V : List ℕ) :
    rr1Exhaustive A k V <+ V := by
  exact rr1Step_iter_sublist A k V V.length

theorem computableInPolyTime_rr1Exhaustive :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × List ℕ ↦ rr1Exhaustive p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encNat) (encList encNat))
      (encList encNat) := by
  let encA := encList (encPair encNat encNat)
  let encAK := encPair encA encNat
  let encIn := encPair encAK (encList encNat)
  have hstep : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × List ℕ ↦ rr1Step q.1.1 q.1.2 q.2)
      encIn (encList encNat) := by
    unfold rr1Step
    apply filterWithInput (snd encAK (encList encNat))
    have hq := fst encIn encNat
    have hv := snd encIn encNat
    have hA := (fst encA encNat).comp (fst encAK (encList encNat) |>.comp hq)
    have hk := (snd encA encNat).comp (fst encAK (encList encNat) |>.comp hq)
    have hU := (snd encAK (encList encNat)).comp hq
    exact binary_le' (binary_sub' hk (const 1))
      (computableInPolyTime_degIn.comp ((hA.prod hU).prod hv))
  refine iterateWith (encPar := encAK) (encState := encList encNat)
    (par := Prod.fst) (count := fun p ↦ p.2.length) (init := Prod.snd)
    (step := fun ak U ↦ rr1Step ak.1 ak.2 U)
    (fst _ _) ((length_list encNat).comp (snd _ _)) (snd _ _) hstep
    (bound := fun p ↦ (encIn p).length) .self ?_
  intro p i _
  calc (encList encNat ((rr1Step p.1.1 p.1.2)^[i] p.2)).length
      ≤ (encList encNat p.2).length := length_encList_sublist encNat (rr1Step_iter_sublist _ _ _ i)
    _ ≤ (encIn p).length := length_le_encPair_right encAK (encList encNat) p

theorem computableInPolyTime_rr2Bool :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List ℕ) × ℕ) × List ℕ ↦ rr2Bool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat)
        (encList encNat))
      encBool := by
  unfold rr2Bool
  let encA := encList (encPair encNat encNat)
  let encAB := encPair encA (encList encNat)
  let encABK := encPair encAB encNat
  let encIn := encPair encABK (encList encNat)
  apply anyWithInput (snd encABK (encList encNat))
  have hp := fst encIn encNat
  have hu := snd encIn encNat
  have hABK := (fst encABK (encList encNat)).comp hp
  have hAB := (fst encAB encNat).comp hABK
  have hA := (fst encA (encList encNat)).comp hAB
  have hB := (snd encA (encList encNat)).comp hAB
  have hk := (snd encAB encNat).comp hABK
  have hU := (snd encABK (encList encNat)).comp hp
  refine (bool_and' (bool_not.comp (decide_mem hB hu))
    (binary_le' (binary_sub' hk (const 1))
      (computableInPolyTime_whiteDeg.comp (((hA.prod hB).prod hU).prod hu)))).of_enc_eq fun q ↦ ?_
  simp only [Function.comp_apply]

private theorem rr3Step_iter_bounds (A : List (ℕ × ℕ)) (B U₁ : List ℕ) (k : ℕ) :
    ∀ n : ℕ, ((rr3Step A B)^[n] (U₁, k)).1 <+ U₁ ∧ ((rr3Step A B)^[n] (U₁, k)).2 ≤ k := by
  intro n
  induction n with
  | zero => exact ⟨List.Sublist.refl U₁, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold rr3Step
    split_ifs
    · exact ⟨List.filter_sublist.trans ih.1, (Nat.sub_le _ 1).trans ih.2⟩
    · exact ih

private theorem computableInPolyTime_isClusterMin :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × ℕ ↦ isClusterMin p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encPair encNat encNat)) (encList encNat))
        (encList encNat)) encNat) encBool := by
  unfold isClusterMin
  let encA := encList (encPair encNat encNat)
  let encAB := encPair encA (encList encNat)
  let encABU := encPair encAB (encList encNat)
  let encIn := encPair encABU encNat
  have hAB := (fst encAB (encList encNat)).comp (fst encABU encNat)
  have hB := (snd encA (encList encNat)).comp hAB
  have hU := (snd encAB (encList encNat)).comp (fst encABU encNat)
  have hu := snd encABU encNat
  refine bool_and' (bool_not.comp (decide_mem hB hu)) ?_
  apply allWithInput hU
  have hp := fst encIn encNat
  have hw := snd encIn encNat
  have hAB2 := (fst encABU (encList encNat) |> fun _ ↦ (fst encAB (encList encNat)).comp
    ((fst encABU encNat).comp hp))
  have hA2 := (fst encA (encList encNat)).comp hAB2
  have hB2 := (snd encA (encList encNat)).comp hAB2
  have hu2 := (snd encABU encNat).comp hp
  refine (bool_or'
    (bool_or' (bool_not.comp (binary_lt' hw hu2)) (decide_mem hB2 hw))
    (bool_not.comp (computableInPolyTime_biAdj.comp ((hA2.prod hu2).prod hw)))).of_enc_eq
    fun q ↦ ?_
  simp only [Function.comp_apply]

private theorem computableInPolyTime_rr3Step :
    ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List ℕ) × (List ℕ × ℕ) ↦ rr3Step q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat))
        (encPair (encList encNat) encNat))
      (encPair (encList encNat) encNat) := by
  unfold rr3Step
  let encA := encList (encPair encNat encNat)
  let encAB := encPair encA (encList encNat)
  let encSt := encPair (encList encNat) encNat
  have hAB := fst encAB encSt
  have hB := (snd encA (encList encNat)).comp hAB
  have hst := snd encAB encSt
  have hU := (fst (encList encNat) encNat).comp hst
  have hk' := (snd (encList encNat) encNat).comp hst
  have hBL := unary_to_binary.comp ((length_list encNat).comp hB)
  have hUL := unary_to_binary.comp ((length_list encNat).comp hU)
  have hcond := bool_and' (binary_lt' (binary_add' hBL (const 1)) hk') (binary_le' hk' hUL)
  have hU' : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List ℕ) × (List ℕ × ℕ) ↦
        q.2.1.filter fun u ↦ !isClusterMin q.1.1 q.1.2 q.2.1 u)
      (encPair encAB encSt) (encList encNat) := by
    apply filterWithInput hU
    have hq := fst (encPair encAB encSt) encNat
    have hu := snd (encPair encAB encSt) encNat
    refine (bool_not.comp
      (computableInPolyTime_isClusterMin.comp
        (((hAB.comp hq).prod (hU.comp hq)).prod hu))).of_enc_eq fun x ↦ ?_
    simp only [Function.comp_apply]
  refine (hcond.ite (hU'.prod (binary_sub' hk' (const 1))) hst).of_enc_eq fun q ↦ ?_
  simp only [Function.comp_apply]

theorem computableInPolyTime_rr3Exhaustive :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × ℕ ↦ rr3Exhaustive p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encPair encNat encNat)) (encList encNat))
        (encList encNat)) encNat)
      (encPair (encList encNat) encNat) := by
  let encA := encList (encPair encNat encNat)
  let encAB := encPair encA (encList encNat)
  let encABU := encPair encAB (encList encNat)
  let encIn := encPair encABU encNat
  let encSt := encPair (encList encNat) encNat
  have hpar := (fst encAB (encList encNat)).comp (fst encABU encNat)
  have hU1 := (snd encAB (encList encNat)).comp (fst encABU encNat)
  have hk_in := snd encABU encNat
  refine (iterateWith (encPar := encAB) (encState := encSt)
    (par := fun p ↦ p.1.1) (count := fun p ↦ p.1.2.length) (init := fun p ↦ (p.1.2, p.2))
    (step := fun ab st ↦ rr3Step ab.1 ab.2 st)
    hpar ((length_list encNat).comp hU1) (hU1.prod hk_in) computableInPolyTime_rr3Step
    (bound := fun p ↦ 4 * (encIn p).length + 4) (by growth_poly) ?_).of_enc_eq fun p ↦ ?_
  · intro p i _
    obtain ⟨hsub, hkle⟩ := rr3Step_iter_bounds p.1.1.1 p.1.1.2 p.1.2 p.2 i
    set st_i := (rr3Step p.1.1.1 p.1.1.2)^[i] (p.1.2, p.2)
    have hU_le : (encList encNat st_i.1).length ≤ (encIn p).length :=
      (length_encList_sublist encNat hsub).trans
        ((length_le_encPair_right encAB (encList encNat) p.1).trans
          (length_le_encPair_left encABU encNat p))
    have hk_le : (encNat st_i.2).length ≤ (encIn p).length := by
      have hsz : (encNat st_i.2).length ≤ (encNat p.2).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size hkle
      exact hsz.trans (length_le_encPair_right encABU encNat p)
    rcases st_i with ⟨u_i, k_i⟩
    dsimp only [encSt] at hU_le hk_le ⊢
    enc_len
  · rfl

@[scoped fun_prop]
theorem computableInPolyTime_compressWithModulator :
    ComputableInPolyTime
      (fun p : CompressInput ↦ compressWithModulator p.1.1.1 p.1.1.2 p.1.2 p.2)
      encCompressInput encCliqueInstance := by
  unfold compressWithModulator
  have hV := encCompressInput_v_polyTime
  have hA := encCompressInput_a_polyTime
  have hk := encCompressInput_k_polyTime
  have hBin := encCompressInput_b_polyTime
  have hB : ComputableInPolyTime (fun p : CompressInput ↦ p.1.1.1.filter (· ∈ p.2))
      encCompressInput (encList encNat) :=
    filterWithInput hV (decide_mem (hBin.comp (fst encCompressInput encNat))
      (snd encCompressInput encNat))
  have hU1 := computableInPolyTime_rr1Exhaustive.comp ((hA.prod hk).prod hV)
  have hU1_len := unary_to_binary.comp ((length_list encNat).comp hU1)
  have hrr2 := computableInPolyTime_rr2Bool.comp (((hA.prod hB).prod hk).prod hU1)
  have hst := computableInPolyTime_rr3Exhaustive.comp (((hA.prod hB).prod hU1).prod hk)
  have hU_star := (fst (encList encNat) encNat).comp hst
  have hk_star := (snd (encList encNat) encNat).comp hst
  have hU_star_len := unary_to_binary.comp ((length_list encNat).comp hU_star)
  have hofAdj : ComputableInPolyTime
      (fun p : CompressInput ↦ Graph.ofAdj
        (rr3Exhaustive p.1.1.2 (p.1.1.1.filter (· ∈ p.2))
          (rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1) p.1.2).1
        (biAdj p.1.1.2))
      encCompressInput encGraph := by
    refine Graph.computableInPolyTime_ofAdj hU_star ?_
    let encVV := encPair encNat encNat
    have hp := fst encCompressInput encVV
    have hvv := snd encCompressInput encVV
    exact (computableInPolyTime_biAdj.comp
      (((hA.comp hp).prod ((fst encNat encNat).comp hvv)).prod
        ((snd encNat encNat).comp hvv))).of_enc_eq fun q ↦ by simp only [Function.comp_apply]
  have hmain := encCliqueInstance_mk_polyTime hofAdj hk_star
  have hU1_emp := decide_eq' hU1_len (const 0)
  have hfinal := (decide_eq' hk (const 0)).ite (const trivialYesClique)
    ((decide_eq' hk (const 1)).ite
      (hU1_emp.ite (const trivialNoClique) (const trivialYesClique))
      ((binary_lt' hU1_len hk).ite (const trivialNoClique)
        (hrr2.ite (const trivialYesClique)
          ((binary_lt' hU_star_len hk_star).ite (const trivialNoClique)
            ((binary_le' hk_star (const 1)).ite (const trivialYesClique) hmain)))))
  refine hfinal.of_enc_eq fun p ↦ ?_
  have hemp_eq : (rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1).isEmpty =
      decide ((rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1).length = 0) := by
    cases rr1Exhaustive p.1.1.2 p.1.2 p.1.1.1 <;> rfl
  simp only [Function.comp_apply, hemp_eq]

/-! ### Correctness and Combinatorial Bounds of RR 1, RR 2, RR 3, `compressWithModulator`, and
`compressWithAddition` -/

/-- Structural axioms on `(V, A, B)` induced by an inherent transitivity modulator `B`. -/
structure IsListInherentModulator (V : List ℕ) (A : List (ℕ × ℕ)) (B : List ℕ) : Prop where
  /-- Claim `\ref{claim:real twins}`: adjacent white vertices have equal closed neighborhoods. -/
  twins : ∀ u ∈ V, ∀ v ∈ V, u ∉ B → v ∉ B → biAdj A u v = true →
    ∀ w ∈ V, (w = u ∨ biAdj A u w = true) ↔ (w = v ∨ biAdj A v w = true)
  /-- Claim `\ref{claim:red_deg_one}`: distinct white common neighbors of a vertex are adjacent. -/
  common_white : ∀ b ∈ V, ∀ u ∈ V, ∀ v ∈ V, u ∉ B → v ∉ B →
    biAdj A b u = true → biAdj A b v = true → u ≠ v → biAdj A u v = true

theorem isListInherentModulator_of_dir (strict : Bool) (𝒢 : TemporalGraphData) (B_in : List ℕ)
    (hB : Digraph.IsInherentTransitivityModulator
      (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      {u : {v // v ∈ 𝒢.vertices} | u.1 ∈ 𝒢.distinctVerts.filter (· ∈ B_in)}) :
    IsListInherentModulator 𝒢.distinctVerts (dirReachArcs strict 𝒢)
      (𝒢.distinctVerts.filter (· ∈ B_in)) := by
  set V := 𝒢.distinctVerts
  set A := dirReachArcs strict 𝒢
  set B := V.filter (· ∈ B_in)
  set G_R := 𝒢.toDirTemporalGraph.reachabilityDigraph strict
  have adj_iff : ∀ {x y : ℕ} (hx : x ∈ V) (hy : y ∈ V),
      biAdj A x y = true ↔
        G_R.toSimpleGraphStrict.Adj
          ⟨x, TemporalGraphData.mem_distinctVerts.mp hx⟩
          ⟨y, TemporalGraphData.mem_distinctVerts.mp hy⟩ := by
    intro x y hx hy
    rw [biAdj_eq_true_iff]
    change (x ≠ y ∧ (x, y) ∈ A ∧ (y, x) ∈ A) ↔
      ((⟨x, TemporalGraphData.mem_distinctVerts.mp hx⟩ : {v // v ∈ 𝒢.vertices}) ≠
        ⟨y, TemporalGraphData.mem_distinctVerts.mp hy⟩ ∧
        G_R.Adj ⟨x, TemporalGraphData.mem_distinctVerts.mp hx⟩
          ⟨y, TemporalGraphData.mem_distinctVerts.mp hy⟩ ∧
        G_R.Adj ⟨y, TemporalGraphData.mem_distinctVerts.mp hy⟩
          ⟨x, TemporalGraphData.mem_distinctVerts.mp hx⟩)
    constructor
    · rintro ⟨hne, h1, h2⟩
      exact ⟨fun h ↦ hne (congrArg Subtype.val h),
        ((mem_dirReachArcs_iff strict 𝒢).mp h1).2.2,
        ((mem_dirReachArcs_iff strict 𝒢).mp h2).2.2⟩
    · rintro ⟨hne, h1, h2⟩
      exact ⟨fun h ↦ hne (Subtype.ext h),
        (mem_dirReachArcs_iff strict 𝒢).mpr ⟨_, _, h1⟩,
        (mem_dirReachArcs_iff strict 𝒢).mpr ⟨_, _, h2⟩⟩
  refine ⟨fun u hu v hv huB hvB huv w hw ↦ ?_, fun b hb u hu v hv huB hvB hbu hbv huv ↦ ?_⟩
  · let u' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
      ⟨⟨u, TemporalGraphData.mem_distinctVerts.mp hu⟩, trivial⟩
    let v' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
      ⟨⟨v, TemporalGraphData.mem_distinctVerts.mp hv⟩, trivial⟩
    let w' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
      ⟨⟨w, TemporalGraphData.mem_distinctVerts.mp hw⟩, trivial⟩
    have huv' : (G_R.toSimpleGraphStrict.induce Set.univ).Adj u' v' := (adj_iff hu hv).mp huv
    have htw := claim_real_twins_dir 𝒢.toDirTemporalGraph strict hB huB hvB huv' w'
    have heq_wu : (w' = u') ↔ (w = u) :=
      ⟨fun h ↦ congrArg (fun z ↦ z.1.1) h, fun h ↦ Subtype.ext (Subtype.ext h)⟩
    have heq_wv : (w' = v') ↔ (w = v) :=
      ⟨fun h ↦ congrArg (fun z ↦ z.1.1) h, fun h ↦ Subtype.ext (Subtype.ext h)⟩
    rw [← heq_wu, ← heq_wv, adj_iff hu hw, adj_iff hv hw]
    exact htw
  · let b' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
      ⟨⟨b, TemporalGraphData.mem_distinctVerts.mp hb⟩, trivial⟩
    let u' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
      ⟨⟨u, TemporalGraphData.mem_distinctVerts.mp hu⟩, trivial⟩
    let v' : (Set.univ : Set {v // v ∈ 𝒢.vertices}) :=
      ⟨⟨v, TemporalGraphData.mem_distinctVerts.mp hv⟩, trivial⟩
    have hbu' : (G_R.toSimpleGraphStrict.induce Set.univ).Adj b' u' := (adj_iff hb hu).mp hbu
    have hbv' : (G_R.toSimpleGraphStrict.induce Set.univ).Adj b' v' := (adj_iff hb hv).mp hbv
    have huv' : u' ≠ v' := fun h ↦ huv (congrArg (fun z ↦ z.1.1) h)
    exact (adj_iff hu hv).mpr
      (claim_red_deg_one_dir 𝒢.toDirTemporalGraph strict hB huB hvB hbu' hbv' huv')

private theorem rr1Step_hasBiClique_iff {U : List ℕ} (hnd : U.Nodup) (A : List (ℕ × ℕ)) (k : ℕ) :
    HasBiClique (rr1Step A k U) A k ↔ HasBiClique U A k := by
  classical
  constructor
  · rintro ⟨S, hcard, hSU, hadj⟩
    exact ⟨S, hcard, fun u hu ↦ (List.mem_filter.mp (hSU u hu)).1, hadj⟩
  · rintro ⟨S, hcard, hSU, hadj⟩
    refine ⟨S, hcard, fun u hu ↦ List.mem_filter.mpr ⟨hSU u hu, decide_eq_true ?_⟩, hadj⟩
    have hsub : S.erase u ⊆ (U.filter (biAdj A u)).toFinset := by
      intro w hw
      obtain ⟨hwu, hwS⟩ := Finset.mem_erase.mp hw
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hSU w hwS, hadj u hu w hwS hwu.symm⟩)
    have hnd_f : (U.filter (biAdj A u)).Nodup := hnd.sublist List.filter_sublist
    calc k - 1
        = (S.erase u).card := by rw [Finset.card_erase_of_mem hu, hcard]
      _ ≤ (U.filter (biAdj A u)).toFinset.card := Finset.card_le_card hsub
      _ = degIn A U u := List.toFinset_card_of_nodup hnd_f

theorem rr1Exhaustive_hasBiClique_iff {V : List ℕ} (hnd : V.Nodup) (A : List (ℕ × ℕ))
    (k : ℕ) : HasBiClique (rr1Exhaustive A k V) A k ↔ HasBiClique V A k := by
  unfold rr1Exhaustive
  suffices ∀ n : ℕ, HasBiClique ((rr1Step A k)^[n] V) A k ↔ HasBiClique V A k from this V.length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      rr1Step_hasBiClique_iff (hnd.sublist (rr1Step_iter_sublist A k V n)) A k, ih]

private theorem rr1_iter_fixed (A : List (ℕ × ℕ)) (k : ℕ) :
    ∀ (t : ℕ) (U : List ℕ), U.length ≤ t →
      ∀ v ∈ (rr1Step A k)^[t] U, k - 1 ≤ degIn A ((rr1Step A k)^[t] U) v := by
  intro t
  induction t with
  | zero =>
    intro U hU v hv
    have hnil : U = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hU)
    subst hnil
    exact False.elim (List.not_mem_nil hv)
  | succ t ih =>
    intro U hU
    by_cases hall : ∀ v ∈ U, k - 1 ≤ degIn A U v
    · have hself : rr1Step A k U = U :=
        List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (hall v hv)
      have hiter_eq : ∀ m, (rr1Step A k)^[m] U = U := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, hself]
      rw [hiter_eq]
      exact hall
    · push Not at hall
      obtain ⟨v₀, hv₀, hlt⟩ := hall
      rw [Function.iterate_succ_apply]
      have hlen_lt : (rr1Step A k U).length < U.length :=
        List.length_filter_lt_length_iff_exists.mpr
          ⟨v₀, hv₀, Bool.eq_false_iff.mp (decide_eq_false (Nat.not_le.mpr hlt))⟩
      exact ih (rr1Step A k U) (by omega)

theorem rr1Exhaustive_min_deg (A : List (ℕ × ℕ)) (k : ℕ) (V : List ℕ) :
    ∀ v ∈ rr1Exhaustive A k V, k - 1 ≤ degIn A (rr1Exhaustive A k V) v := by
  exact rr1_iter_fixed A k V.length V le_rfl

theorem rr2Bool_true_hasBiClique {V U : List ℕ} {A : List (ℕ × ℕ)} {B : List ℕ} {k : ℕ}
    (hUV : U <+ V) (hndV : V.Nodup) (hmod : IsListInherentModulator V A B)
    (hrr2 : rr2Bool A B k U = true) : HasBiClique U A k := by
  classical
  have hndU : U.Nodup := hndV.sublist hUV
  simp only [rr2Bool, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hrr2
  obtain ⟨u, huU, huB, hdeg⟩ := hrr2
  let W_list := U.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w
  have hndW : W_list.Nodup := hndU.sublist List.filter_sublist
  let C_full : Finset ℕ := insert u W_list.toFinset
  have hu_notMem : u ∉ W_list.toFinset := by
    simp [W_list]
  have hcard_ge : k ≤ C_full.card := by
    rw [Finset.card_insert_of_notMem hu_notMem, List.toFinset_card_of_nodup hndW]
    change k ≤ whiteDeg A B U u + 1
    omega
  obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq hcard_ge
  refine ⟨S, hScard, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_insert.mp (hSC hx) with rfl | hxW
    · exact huU
    · exact (List.mem_filter.mp (List.mem_toFinset.mp hxW)).1
  · have hxC := Finset.mem_insert.mp (hSC hx)
    have hyC := Finset.mem_insert.mp (hSC hy)
    rcases hxC with rfl | hxW <;> rcases hyC with rfl | hyW
    · exact absurd rfl hxy
    · exact (Bool.and_eq_true _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hyW)).2 |>.2
    · rw [biAdj_symm]
      exact (Bool.and_eq_true _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hxW)).2 |>.2
    · have hx_f := List.mem_filter.mp (List.mem_toFinset.mp hxW)
      have hy_f := List.mem_filter.mp (List.mem_toFinset.mp hyW)
      have hxB : x ∉ B := by simpa using ((Bool.and_eq_true _ _).mp hx_f.2).1
      have hux : biAdj A u x = true := ((Bool.and_eq_true _ _).mp hx_f.2).2
      have huy : biAdj A u y = true := ((Bool.and_eq_true _ _).mp hy_f.2).2
      have htw := (hmod.twins u (hUV.subset huU) x (hUV.subset hx_f.1) huB hxB hux
        y (hUV.subset hy_f.1)).mp (Or.inr huy)
      exact htw.resolve_left hxy.symm

theorem degIn_le_blue_add_white (A : List (ℕ × ℕ)) (B U : List ℕ) (u : ℕ)
    (hndU : U.Nodup) :
    degIn A U u ≤ (U.filter fun b ↦ decide (b ∈ B) && biAdj A u b).length + whiteDeg A B U u := by
  classical
  let L_all := U.filter (biAdj A u)
  let L_blue := U.filter fun b ↦ decide (b ∈ B) && biAdj A u b
  let L_white := U.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w
  have h1 : L_all.Nodup := hndU.sublist List.filter_sublist
  have h2 : L_blue.Nodup := hndU.sublist List.filter_sublist
  have h3 : L_white.Nodup := hndU.sublist List.filter_sublist
  have hsub : L_all.toFinset ⊆ L_blue.toFinset ∪ L_white.toFinset := by
    intro w hw
    simp only [L_all, L_blue, L_white, List.mem_toFinset, List.mem_filter, Finset.mem_union,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hw ⊢
    by_cases hwB : w ∈ B
    · exact Or.inl ⟨hw.1, hwB, hw.2⟩
    · exact Or.inr ⟨hw.1, hwB, hw.2⟩
  calc degIn A U u
      = L_all.toFinset.card := (List.toFinset_card_of_nodup h1).symm
    _ ≤ (L_blue.toFinset ∪ L_white.toFinset).card := Finset.card_le_card hsub
    _ ≤ L_blue.toFinset.card + L_white.toFinset.card := Finset.card_union_le _ _
    _ = L_blue.length + whiteDeg A B U u := by
        rw [List.toFinset_card_of_nodup h2, List.toFinset_card_of_nodup h3]; rfl

/-- White cluster `Q(U, u)` of a white vertex `u ∈ U \ B`. -/
private def whiteCluster (A : List (ℕ × ℕ)) (B U : List ℕ) (u : ℕ) : Finset ℕ :=
  (U.filter fun w ↦ (!decide (w ∈ B)) && (decide (w = u) || biAdj A u w)).toFinset

private theorem mem_whiteCluster_iff {A : List (ℕ × ℕ)} {B U : List ℕ} {u w : ℕ} :
    w ∈ whiteCluster A B U u ↔ w ∈ U ∧ w ∉ B ∧ (w = u ∨ biAdj A u w = true) := by
  simp [whiteCluster]

private theorem whiteCluster_props {V U : List ℕ} {A : List (ℕ × ℕ)} {B : List ℕ}
    (hUV : U <+ V) (hmod : IsListInherentModulator V A B) {u : ℕ} (huU : u ∈ U) (huB : u ∉ B) :
    let Q := whiteCluster A B U u
    u ∈ Q ∧
      (∀ w ∈ Q, whiteCluster A B U w = Q) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → biAdj A x y = true) ∧
      ∀ w ∈ Q, isClusterMin A B U w = true ↔
        w = Q.min' ⟨u, mem_whiteCluster_iff.mpr ⟨huU, huB, Or.inl rfl⟩⟩ := by
  intro Q
  have huQ : u ∈ Q := mem_whiteCluster_iff.mpr ⟨huU, huB, Or.inl rfl⟩
  have hQ_eq : ∀ w ∈ Q, whiteCluster A B U w = Q := by
    intro w hwQ
    obtain ⟨hwU, hwB, rfl | huw⟩ := mem_whiteCluster_iff.mp hwQ
    · rfl
    · ext z
      simp only [Q, mem_whiteCluster_iff]
      refine ⟨fun ⟨hzU, hzB, hzu⟩ ↦ ⟨hzU, hzB, ?_⟩, fun ⟨hzU, hzB, hzu⟩ ↦ ⟨hzU, hzB, ?_⟩⟩
      · exact (hmod.twins w (hUV.subset hwU) u (hUV.subset huU) hwB huB
          (by rwa [biAdj_symm]) z (hUV.subset hzU)).mp hzu
      · exact (hmod.twins u (hUV.subset huU) w (hUV.subset hwU) huB hwB huw
          z (hUV.subset hzU)).mp hzu
  have hQ_cl : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → biAdj A x y = true := by
    intro x hxQ y hyQ hxy
    have hy_in_x : y ∈ whiteCluster A B U x := by rwa [hQ_eq x hxQ]
    exact (mem_whiteCluster_iff.mp hy_in_x).2.2.resolve_left hxy.symm
  refine ⟨huQ, hQ_eq, hQ_cl, fun w hwQ ↦ ?_⟩
  let m := Q.min' ⟨u, huQ⟩
  have hmQ : m ∈ Q := Finset.min'_mem Q ⟨u, huQ⟩
  obtain ⟨hwU, hwB, _⟩ := mem_whiteCluster_iff.mp hwQ
  obtain ⟨hmU, hmB, _⟩ := mem_whiteCluster_iff.mp hmQ
  simp only [isClusterMin, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hall⟩
    by_contra hwm
    have hlt : m < w := lt_of_le_of_ne (Finset.min'_le Q w hwQ) (Ne.symm hwm)
    have hwm_adj : biAdj A w m = true := hQ_cl w hwQ m hmQ hwm
    rcases hall m hmU with (hnlt | hm_in_B) | hnadj
    · exact hnlt hlt
    · exact hmB hm_in_B
    · exact Bool.noConfusion (hwm_adj.symm.trans hnadj)
  · rintro rfl
    refine ⟨hmB, fun z hzU ↦ ?_⟩
    by_cases hzB : z ∈ B
    · exact Or.inl (Or.inr hzB)
    · by_cases hmz : biAdj A m z = true
      · have hzQ : z ∈ Q := by
          rw [← hQ_eq m hmQ]
          exact mem_whiteCluster_iff.mpr ⟨hzU, hzB, Or.inr hmz⟩
        exact Or.inl (Or.inl (not_lt.mpr (Finset.min'_le Q z hzQ)))
      · exact Or.inr (Bool.eq_false_iff.mpr hmz)

theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hx ↦ if hp : p x then Or.inl ⟨hx, hp⟩ else Or.inr ⟨hx, hp⟩⟩

/-- Invariant preserved across RR 3 steps. -/
structure RR3Inv (V : List ℕ) (A : List (ℕ × ℕ)) (B : List ℕ) (U : List ℕ)
    (k' : ℕ) : Prop where
  /-- Surviving vertex list is a sublist of `V`. -/
  sub_V : U <+ V
  /-- Target clique size stays positive (`1 ≤ k'`). -/
  k_pos : 1 ≤ k'
  /-- Every surviving white vertex has `< k' - 1` surviving white neighbors. -/
  white_deg_lt : ∀ u ∈ U, u ∉ B → whiteDeg A B U u < k' - 1
  /-- Every surviving white vertex has at least one surviving blue neighbor. -/
  has_blue_nbr : ∀ u ∈ U, u ∉ B → ∃ b ∈ U, b ∈ B ∧ biAdj A u b = true

private theorem rr3Step_preserves {V : List ℕ} (hndV : V.Nodup) {A : List (ℕ × ℕ)} {B : List ℕ}
    (hBV : B <+ V) (hmod : IsListInherentModulator V A B) {U : List ℕ} {k' : ℕ}
    (hinv : RR3Inv V A B U k') :
    let st' := rr3Step A B (U, k')
    RR3Inv V A B st'.1 st'.2 ∧
      (HasBiClique st'.1 A st'.2 ↔ HasBiClique U A k') ∧
      ((B.length + 1 < k' ∧ k' ≤ U.length) → st'.1.length < U.length) := by
  classical
  have hndU : U.Nodup := hndV.sublist hinv.sub_V
  have hndB : B.Nodup := hndV.sublist hBV
  unfold rr3Step
  dsimp only
  by_cases hact : B.length + 1 < k' ∧ k' ≤ U.length
  · have hcond : (decide (B.length + 1 < k') && decide (k' ≤ U.length)) = true := by
      simp [hact.1, hact.2]
    rw [ite_eq_left hcond]
    set U' := U.filter fun u ↦ !isClusterMin A B U u
    have hU'_sub : U' <+ U := List.filter_sublist
    have hndU' : U'.Nodup := hndU.sublist hU'_sub
    have hblue_keep : ∀ b ∈ U, b ∈ B → b ∈ U' := by
      intro b hbU hbB
      exact List.mem_filter.mpr ⟨hbU, by simp [isClusterMin, hbB]⟩
    -- Existence of a white vertex in `U` (hence strict length decrease)
    have hex_white : ∃ u₀ ∈ U, u₀ ∉ B := by
      by_contra hnow
      push Not at hnow
      have hsubB : U.toFinset ⊆ B.toFinset :=
        fun x hx ↦ List.mem_toFinset.mpr (hnow x (List.mem_toFinset.mp hx))
      have hle : U.length ≤ B.length := by
        rw [← List.toFinset_card_of_nodup hndU, ← List.toFinset_card_of_nodup hndB]
        exact Finset.card_le_card hsubB
      omega
    have hlen_lt : U'.length < U.length := by
      obtain ⟨u₀, hu₀U, hu₀B⟩ := hex_white
      obtain ⟨hu₀Q, _, _, hmin_iff⟩ := whiteCluster_props hinv.sub_V hmod hu₀U hu₀B
      let m := (whiteCluster A B U u₀).min' ⟨u₀, hu₀Q⟩
      have hmQ := Finset.min'_mem (whiteCluster A B U u₀) ⟨u₀, hu₀Q⟩
      have hmU := (mem_whiteCluster_iff.mp hmQ).1
      have hm_min := (hmin_iff m hmQ).mpr rfl
      exact List.length_filter_lt_length_iff_exists.mpr ⟨m, hmU, by simp [hm_min]⟩
    -- Preservation of `RR3Inv`
    have hinv' : RR3Inv V A B U' (k' - 1) := by
      refine ⟨hU'_sub.trans hinv.sub_V, by omega, fun u huU' huB ↦ ?_, fun u huU' huB ↦ ?_⟩
      · have hu_f := List.mem_filter.mp huU'
        have huU := hu_f.1
        have hu_nmin : isClusterMin A B U u = false := by simpa using hu_f.2
        obtain ⟨huQ, _, hQ_cl, hmin_iff⟩ := whiteCluster_props hinv.sub_V hmod huU huB
        set m := (whiteCluster A B U u).min' ⟨u, huQ⟩
        have hmQ : m ∈ whiteCluster A B U u := Finset.min'_mem (whiteCluster A B U u) ⟨u, huQ⟩
        have hm_min : isClusterMin A B U m = true := (hmin_iff m hmQ).mpr rfl
        have hum : u ≠ m := fun h ↦ by rw [h, hm_min] at hu_nmin; exact Bool.noConfusion hu_nmin
        have hm_in_WU : m ∈ (U.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w).toFinset := by
          obtain ⟨hmU, hmB, _⟩ := mem_whiteCluster_iff.mp hmQ
          exact List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨hmU, by simp [hmB, hQ_cl u huQ m hmQ hum]⟩)
        have hWU'_sub : (U'.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w).toFinset ⊆
            ((U.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w).toFinset).erase m := by
          intro w hw
          obtain ⟨hwU', hw_pred⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
          obtain ⟨hwU, hw_nmin⟩ := List.mem_filter.mp hwU'
          have hwm : w ≠ m := fun h ↦ by
            subst h; simp [hm_min] at hw_nmin
          exact Finset.mem_erase.mpr ⟨hwm, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwU,
            hw_pred⟩)⟩
        have h1 : whiteDeg A B U' u ≤ whiteDeg A B U u - 1 := by
          calc whiteDeg A B U' u
              = (U'.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w).toFinset.card :=
                (List.toFinset_card_of_nodup (hndU'.sublist List.filter_sublist)).symm
            _ ≤ (((U.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w).toFinset).erase m).card :=
                Finset.card_le_card hWU'_sub
            _ = (U.filter fun w ↦ (!decide (w ∈ B)) && biAdj A u w).toFinset.card - 1 :=
                Finset.card_erase_of_mem hm_in_WU
            _ = whiteDeg A B U u - 1 := by
                rw [List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist)]; rfl
        have h2 := hinv.white_deg_lt u huU huB
        have hpos_WU : 1 ≤ whiteDeg A B U u := by
          unfold whiteDeg
          rw [← List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist)]
          exact Finset.card_pos.mpr ⟨m, hm_in_WU⟩
        omega
      · obtain ⟨b, hbU, hbB, hub⟩ := hinv.has_blue_nbr u (List.mem_filter.mp huU').1 huB
        exact ⟨b, hblue_keep b hbU hbB, hbB, hub⟩
    -- Equivalence `HasBiClique U' A (k' - 1) ↔ HasBiClique U A k'`
    have hequiv : HasBiClique U' A (k' - 1) ↔ HasBiClique U A k' := by
      constructor
      · rintro ⟨S', hScard, hSU', hadj'⟩
        have hexW : ∃ u₀ ∈ S', u₀ ∉ B := by
          by_contra hnow
          push Not at hnow
          have hsubB : S' ⊆ B.toFinset :=
            fun x hx ↦ List.mem_toFinset.mpr (hnow x hx)
          have hle : S'.card ≤ B.length :=
            (Finset.card_le_card hsubB).trans (List.toFinset_card_of_nodup hndB).le
          omega
        obtain ⟨u₀, hu₀S', hu₀B⟩ := hexW
        have hu₀U' := hSU' u₀ hu₀S'
        have hu₀U := (List.mem_filter.mp hu₀U').1
        obtain ⟨hu₀Q, _, _, hmin_iff⟩ := whiteCluster_props hinv.sub_V hmod hu₀U hu₀B
        let m := (whiteCluster A B U u₀).min' ⟨u₀, hu₀Q⟩
        have hmQ := Finset.min'_mem (whiteCluster A B U u₀) ⟨u₀, hu₀Q⟩
        obtain ⟨hmU, hmB, hmu₀⟩ := mem_whiteCluster_iff.mp hmQ
        have hm_min : isClusterMin A B U m = true := (hmin_iff m hmQ).mpr rfl
        have hm_not_S' : m ∉ S' := by
          intro hmS'
          have hf := (List.mem_filter.mp (hSU' m hmS')).2
          simp [hm_min] at hf
        have hmu₀_ne : m ≠ u₀ := fun h ↦ hm_not_S' (h ▸ hu₀S')
        have hu₀m_adj : biAdj A u₀ m = true := hmu₀.resolve_left hmu₀_ne
        refine ⟨insert m S', by rw [Finset.card_insert_of_notMem hm_not_S', hScard]; omega,
          fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxS'
          · exact hmU
          · exact (List.mem_filter.mp (hSU' x hxS')).1
        · have hm_adj_all : ∀ z ∈ S', biAdj A m z = true := by
            intro z hzS'
            by_cases hzu₀ : z = u₀
            · subst hzu₀; rw [biAdj_symm]; exact hu₀m_adj
            · have huz : biAdj A u₀ z = true := hadj' u₀ hu₀S' z hzS' (Ne.symm hzu₀)
              have htw := (hmod.twins u₀ (hinv.sub_V.subset hu₀U) m (hinv.sub_V.subset hmU)
                hu₀B hmB hu₀m_adj z (hinv.sub_V.subset (List.mem_filter.mp (hSU' z hzS')).1)).mp
                (Or.inr huz)
              exact htw.resolve_left fun hzm ↦ hm_not_S' (hzm ▸ hzS')
          rcases Finset.mem_insert.mp hx with rfl | hxS' <;>
            rcases Finset.mem_insert.mp hy with rfl | hyS'
          · exact absurd rfl hxy
          · exact hm_adj_all y hyS'
          · rw [biAdj_symm]; exact hm_adj_all x hxS'
          · exact hadj' x hxS' y hyS' hxy
      · rintro ⟨S, hScard, hSU, hadj⟩
        let S_B := S.filter (· ∈ B)
        let S_W := S.filter (· ∉ B)
        have hpart : S.card = S_B.card + S_W.card :=
          (card_filter_add_card_filter_not S (· ∈ B)).symm
        have hSB_le : S_B.card ≤ B.length := by
          have hsub : S_B ⊆ B.toFinset :=
            fun x hx ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
          exact (Finset.card_le_card hsub).trans (List.toFinset_card_of_nodup hndB).le
        have hSW_ge2 : 2 ≤ S_W.card := by omega
        obtain ⟨u₀, hu₀SW⟩ := Finset.card_pos.mp (by omega : 0 < S_W.card)
        obtain ⟨hu₀S, hu₀B⟩ := Finset.mem_filter.mp hu₀SW
        have hu₀U := hSU u₀ hu₀S
        obtain ⟨hu₀Q, _, _, hmin_iff⟩ := whiteCluster_props hinv.sub_V hmod hu₀U hu₀B
        let m := (whiteCluster A B U u₀).min' ⟨u₀, hu₀Q⟩
        have hSW_in_Q : ∀ w ∈ S_W, w ∈ whiteCluster A B U u₀ := by
          intro w hwSW
          obtain ⟨hwS, hwB⟩ := Finset.mem_filter.mp hwSW
          by_cases hwu₀ : w = u₀
          · subst hwu₀; exact hu₀Q
          · exact mem_whiteCluster_iff.mpr
              ⟨hSU w hwS, hwB, Or.inr (hadj u₀ hu₀S w hwS (Ne.symm hwu₀))⟩
        by_cases hmS : m ∈ S
        · refine ⟨S.erase m, by rw [Finset.card_erase_of_mem hmS, hScard], fun x hx ↦ ?_,
            fun x hx y hy ↦ hadj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
          obtain ⟨hxm, hxS⟩ := Finset.mem_erase.mp hx
          by_cases hxB : x ∈ B
          · exact hblue_keep x (hSU x hxS) hxB
          · have hxQ := hSW_in_Q x (Finset.mem_filter.mpr ⟨hxS, hxB⟩)
            have hnot_min : ¬isClusterMin A B U x = true := fun hm' ↦
              hxm ((hmin_iff x hxQ).mp hm')
            exact List.mem_filter.mpr ⟨hSU x hxS, by simp [Bool.eq_false_iff.mpr hnot_min]⟩
        · refine ⟨S.erase u₀, by rw [Finset.card_erase_of_mem hu₀S, hScard], fun x hx ↦ ?_,
            fun x hx y hy ↦ hadj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
          obtain ⟨_, hxS⟩ := Finset.mem_erase.mp hx
          by_cases hxB : x ∈ B
          · exact hblue_keep x (hSU x hxS) hxB
          · have hxQ := hSW_in_Q x (Finset.mem_filter.mpr ⟨hxS, hxB⟩)
            have hxm : x ≠ m := fun h ↦ hmS (h ▸ hxS)
            have hnot_min : ¬isClusterMin A B U x = true := fun hm' ↦
              hxm ((hmin_iff x hxQ).mp hm')
            exact List.mem_filter.mpr ⟨hSU x hxS, by simp [Bool.eq_false_iff.mpr hnot_min]⟩
    exact ⟨hinv', hequiv, fun _ ↦ hlen_lt⟩
  · have hcond : (decide (B.length + 1 < k') && decide (k' ≤ U.length)) = false := by
      by_cases h1 : B.length + 1 < k'
      · have h2 : ¬(k' ≤ U.length) := fun h2 ↦ hact ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    rw [ite_eq_right (by simp [hcond])]
    exact ⟨hinv, Iff.rfl, fun h ↦ absurd h hact⟩

theorem rr3_iter_props {V : List ℕ} (hndV : V.Nodup) {A : List (ℕ × ℕ)} {B : List ℕ}
    (hBV : B <+ V) (hmod : IsListInherentModulator V A B) :
    ∀ (t : ℕ) (U : List ℕ) (k' : ℕ), U.length ≤ t → RR3Inv V A B U k' →
      let st := (rr3Step A B)^[t] (U, k')
      RR3Inv V A B st.1 st.2 ∧
        (HasBiClique st.1 A st.2 ↔ HasBiClique U A k') ∧
        (st.1.length < st.2 ∨ st.2 ≤ B.length + 1) := by
  intro t
  induction t with
  | zero =>
    intro U k' hU hinv
    have hnil : U = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hU)
    subst hnil
    exact ⟨hinv, Iff.rfl, Or.inl (by have := hinv.k_pos; simp; omega)⟩
  | succ t ih =>
    intro U k' hU hinv
    by_cases hact : B.length + 1 < k' ∧ k' ≤ U.length
    · rw [Function.iterate_succ_apply]
      obtain ⟨hinv1, heq1, hlt1⟩ := rr3Step_preserves hndV hBV hmod hinv
      have hlen1 : (rr3Step A B (U, k')).1.length ≤ t := by
        have := hlt1 hact; omega
      obtain ⟨hinv2, heq2, hfin2⟩ := ih _ _ hlen1 hinv1
      exact ⟨hinv2, heq2.trans heq1, hfin2⟩
    · have hself : rr3Step A B (U, k') = (U, k') := by
        unfold rr3Step
        have hc : (decide (B.length + 1 < k') && decide (k' ≤ U.length)) = false := by
          by_cases h1 : B.length + 1 < k'
          · have h2 : ¬(k' ≤ U.length) := fun h2 ↦ hact ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
        simp [hc]
      have hiter_eq : ∀ m, (rr3Step A B)^[m] (U, k') = (U, k') := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, hself]
      rw [hiter_eq]
      dsimp only
      exact ⟨hinv, Iff.rfl, by omega⟩

theorem rr3Exhaustive_props {V : List ℕ} (hndV : V.Nodup) {A : List (ℕ × ℕ)} {B : List ℕ}
    (hBV : B <+ V) (hmod : IsListInherentModulator V A B) {U₁ : List ℕ} {k : ℕ}
    (hinv : RR3Inv V A B U₁ k) :
    let st := rr3Exhaustive A B U₁ k
    RR3Inv V A B st.1 st.2 ∧
      (HasBiClique st.1 A st.2 ↔ HasBiClique U₁ A k) ∧
      (st.1.length < st.2 ∨ st.2 ≤ B.length + 1) :=
  rr3_iter_props hndV hBV hmod U₁.length U₁ k le_rfl hinv

theorem rr3_survivor_bounds {V : List ℕ} (hndV : V.Nodup) {A : List (ℕ × ℕ)} {B : List ℕ}
    (hBV : B <+ V) (hmod : IsListInherentModulator V A B) {U_star : List ℕ} {k_star : ℕ}
    (hinv : RR3Inv V A B U_star k_star) (hk_le : k_star ≤ B.length + 1) :
    (∀ b ∈ V, (U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A b w).length ≤ k_star - 1) ∧
      U_star.length ≤ B.length * (B.length + 1) ∧
      ∀ x ∈ U_star, degIn A U_star x ≤ 2 * B.length := by
  classical
  have hndU : U_star.Nodup := hndV.sublist hinv.sub_V
  have hndB : B.Nodup := hndV.sublist hBV
  -- 1. Every vertex `b ∈ V` has at most `k_star - 1` white neighbors in `U_star`
  have hNW_bound : ∀ b ∈ V,
      (U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A b w).length ≤ k_star - 1 := by
    intro b hbV
    let NW := U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A b w
    by_cases hne : NW = []
    · simp [NW, hne]
    · obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil NW hne
      obtain ⟨hw₀U, hw₀_p⟩ := List.mem_filter.mp hw₀
      have hw₀B : w₀ ∉ B := by simpa using ((Bool.and_eq_true _ _).mp hw₀_p).1
      have hbw₀ : biAdj A b w₀ = true := ((Bool.and_eq_true _ _).mp hw₀_p).2
      have hsub : NW.toFinset ⊆
          insert w₀ (U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A w₀ w).toFinset := by
        intro w hw
        obtain ⟨hwU, hw_p⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
        have hwB : w ∉ B := by simpa using ((Bool.and_eq_true _ _).mp hw_p).1
        have hbw : biAdj A b w = true := ((Bool.and_eq_true _ _).mp hw_p).2
        by_cases hww₀ : w = w₀
        · simp [hww₀]
        · have hw₀w := hmod.common_white b hbV w₀ (hinv.sub_V.subset hw₀U)
            w (hinv.sub_V.subset hwU) hw₀B hwB hbw₀ hbw (Ne.symm hww₀)
          exact Finset.mem_insert_of_mem
            (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwU, by simp [hwB, hw₀w]⟩))
      have hcard_le : NW.length ≤ 1 + whiteDeg A B U_star w₀ := by
        calc NW.length
            = NW.toFinset.card :=
              (List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist)).symm
          _ ≤ (insert w₀
                (U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A w₀ w).toFinset).card :=
              Finset.card_le_card hsub
          _ ≤ 1 + (U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A w₀ w).toFinset.card := by
              rw [add_comm]; exact Finset.card_insert_le _ _
          _ = 1 + whiteDeg A B U_star w₀ := by
              rw [List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist)]; rfl
      have hlt := hinv.white_deg_lt w₀ hw₀U hw₀B
      dsimp only [NW] at hcard_le ⊢
      omega
  refine ⟨hNW_bound, ?_, fun x hxU ↦ ?_⟩
  · -- 2. `U_star.length ≤ B.length * (B.length + 1)`
    let U_blue := U_star.filter (· ∈ B)
    let U_white := U_star.filter (· ∉ B)
    have hblue_le : U_blue.length ≤ B.length := by
      rw [← List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist),
        ← List.toFinset_card_of_nodup hndB]
      exact Finset.card_le_card fun x hx ↦
        List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)
    let NW_fin : ℕ → Finset ℕ := fun b ↦
      (U_star.filter fun w ↦ (!decide (w ∈ B)) && biAdj A b w).toFinset
    have hwhite_sub : U_white.toFinset ⊆ B.toFinset.biUnion NW_fin := by
      intro w hw
      obtain ⟨hwU, hwB_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
      have hwB : w ∉ B := of_decide_eq_true hwB_dec
      obtain ⟨b, hbU, hbB, hwb⟩ := hinv.has_blue_nbr w hwU hwB
      rw [biAdj_symm] at hwb
      exact Finset.mem_biUnion.mpr ⟨b, List.mem_toFinset.mpr hbB,
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwU, by simp [hwB, hwb]⟩)⟩
    have hwhite_le : U_white.length ≤ B.length * B.length := by
      calc U_white.length
          = U_white.toFinset.card :=
            (List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist)).symm
        _ ≤ (B.toFinset.biUnion NW_fin).card := Finset.card_le_card hwhite_sub
        _ ≤ B.toFinset.card * B.length := by
            refine Finset.card_biUnion_le_card_mul B.toFinset NW_fin B.length fun b hb ↦ ?_
            have hbV := hBV.subset (List.mem_toFinset.mp hb)
            rw [List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist)]
            exact (hNW_bound b hbV).trans (by omega)
        _ = B.length * B.length := by rw [List.toFinset_card_of_nodup hndB]
    have hpart : U_star.toFinset.card = U_blue.toFinset.card + U_white.toFinset.card := by
      have h1 : U_blue.toFinset = U_star.toFinset.filter (· ∈ B) := by
        ext z; simp [U_blue]
      have h2 : U_white.toFinset = U_star.toFinset.filter (· ∉ B) := by
        ext z; simp [U_white]
      rw [h1, h2, card_filter_add_card_filter_not]
    rw [List.toFinset_card_of_nodup hndU,
      List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist),
      List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist)] at hpart
    calc U_star.length
        = U_blue.length + U_white.length := hpart
      _ ≤ B.length + B.length * B.length := Nat.add_le_add hblue_le hwhite_le
      _ = B.length * (B.length + 1) := by ring
  · -- 3. `degIn A U_star x ≤ 2 * B.length`
    have hsplit := degIn_le_blue_add_white A B U_star x hndU
    have hblue_nbr : (U_star.filter fun b ↦ decide (b ∈ B) && biAdj A x b).length ≤ B.length := by
      rw [← List.toFinset_card_of_nodup (hndU.sublist List.filter_sublist),
        ← List.toFinset_card_of_nodup hndB]
      exact Finset.card_le_card fun b hb ↦ List.mem_toFinset.mpr
        (of_decide_eq_true ((Bool.and_eq_true _ _).mp
          (List.mem_filter.mp (List.mem_toFinset.mp hb)).2).1)
    have hwhite_nbr : whiteDeg A B U_star x ≤ B.length :=
      (hNW_bound x (hinv.sub_V.subset hxU)).trans (by omega)
    omega

/-- Full correctness and size specification of `compressWithModulator`: preserves `HasBiClique` and
produces an instance with `≤ |B|(|B| + 1) + 1` vertices and `≤ 2|B|^2(|B| + 1)` edges. -/
theorem compressWithModulator_spec {V : List ℕ} (hndV : V.Nodup) {A : List (ℕ × ℕ)} {k : ℕ}
    {B_in : List ℕ}
    (hmod : IsListInherentModulator V A (V.filter (· ∈ B_in))) :
    let B := V.filter (· ∈ B_in)
    let X := compressWithModulator V A k B_in
    (X ∈ Clique ↔ HasBiClique V A k) ∧
      X.graph.distinctVertices.length ≤ B.length * (B.length + 1) + 1 ∧
      (normEdges X.graph).length ≤ 2 * B.length * B.length * (B.length + 1) := by
  classical
  dsimp only
  unfold compressWithModulator
  set B := V.filter (· ∈ B_in)
  have hBV : B <+ V := List.filter_sublist
  set U₁ := rr1Exhaustive A k V with hU₁_def
  have hU₁_sub : U₁ <+ V := rr1Step_iter_sublist A k V V.length
  have hndU₁ : U₁.Nodup := hndV.sublist hU₁_sub
  have hrr1_iff : HasBiClique U₁ A k ↔ HasBiClique V A k := rr1Exhaustive_hasBiClique_iff hndV A k
  by_cases hk0 : k = 0
  · simp only [hk0, decide_true, ↓reduceIte]
    exact ⟨iff_of_true trivialYesClique_mem ⟨∅, rfl, by simp, by simp⟩, by simp, by simp⟩
  · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : k = 1
    · simp only [hk1, decide_true, ↓reduceIte]
      rw [← hk1, ← hrr1_iff, hk1]
      by_cases hemp : U₁.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        have hnil : U₁ = [] := List.isEmpty_iff.mp hemp
        refine ⟨iff_of_false trivialNoClique_notMem ?_, by simp, by simp⟩
        rintro ⟨S, hcard, hSU, _⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact List.not_mem_nil (hnil ▸ hSU x hx)
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have hne : U₁ ≠ [] := fun h ↦ by simp [h] at hemp
        obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil U₁ hne
        exact ⟨iff_of_true trivialYesClique_mem ⟨{x₀}, rfl,
          fun u hu ↦ by simp only [Finset.mem_singleton] at hu; subst hu; exact hx₀,
          fun u hu v hv huv ↦ by simp only [Finset.mem_singleton] at hu hv; omega⟩,
          by simp, by simp⟩
    · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk2 : 2 ≤ k := by omega
      by_cases hlt_U1 : U₁.length < k
      · simp only [hlt_U1, decide_true, ↓reduceIte]
        rw [← hrr1_iff]
        refine ⟨iff_of_false trivialNoClique_notMem ?_, by simp, by simp⟩
        rintro ⟨S, hcard, hSU, _⟩
        have hsub : S ⊆ U₁.toFinset := fun x hx ↦ List.mem_toFinset.mpr (hSU x hx)
        have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_of_nodup hndU₁).le
        omega
      · simp only [hlt_U1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hrr2 : rr2Bool A B k U₁ = true
        · simp only [hrr2, ↓reduceIte]
          rw [← hrr1_iff]
          exact ⟨iff_of_true trivialYesClique_mem
            (rr2Bool_true_hasBiClique hU₁_sub hndV hmod hrr2), by simp, by simp⟩
        · simp only [hrr2, Bool.false_eq_true, ↓reduceIte]
          -- Establish `RR3Inv V A B U₁ k`
          have hinv_init : RR3Inv V A B U₁ k := by
            refine ⟨hU₁_sub, by omega, fun u huU₁ huB ↦ ?_, fun u huU₁ huB ↦ ?_⟩
            · by_contra hge
              have htrue : rr2Bool A B k U₁ = true := by
                simp only [rr2Bool, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not, decide_eq_true_eq]
                exact ⟨u, huU₁, huB, by omega⟩
              exact absurd htrue (by simp [hrr2])
            · have hw_lt : whiteDeg A B U₁ u < k - 1 := by
                by_contra hge
                have htrue : rr2Bool A B k U₁ = true := by
                  simp only [rr2Bool, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_false_iff_not, decide_eq_true_eq]
                  exact ⟨u, huU₁, huB, by omega⟩
                exact absurd htrue (by simp [hrr2])
              have hmin : k - 1 ≤ degIn A U₁ u := by
                rw [hU₁_def]; exact rr1Exhaustive_min_deg A k V u (hU₁_def ▸ huU₁)
              have hsp := degIn_le_blue_add_white A B U₁ u hndU₁
              have hpos : 0 < (U₁.filter fun b ↦ decide (b ∈ B) && biAdj A u b).length := by omega
              obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
              obtain ⟨hbU, hb_p⟩ := List.mem_filter.mp hb
              exact ⟨b, hbU, of_decide_eq_true ((Bool.and_eq_true _ _).mp hb_p).1,
                ((Bool.and_eq_true _ _).mp hb_p).2⟩
          obtain ⟨hinv_star, hrr3_iff, hstop⟩ :=
            rr3Exhaustive_props hndV hBV hmod hinv_init
          set U_star := (rr3Exhaustive A B U₁ k).1
          set k_star := (rr3Exhaustive A B U₁ k).2
          have hnd_star : U_star.Nodup := hndV.sublist hinv_star.sub_V
          by_cases hlt_star : U_star.length < k_star
          · simp only [hlt_star, decide_true, ↓reduceIte]
            rw [← hrr1_iff, ← hrr3_iff]
            refine ⟨iff_of_false trivialNoClique_notMem ?_, by simp, by simp⟩
            rintro ⟨S, hcard, hSU, _⟩
            have hsub : S ⊆ U_star.toFinset := fun x hx ↦ List.mem_toFinset.mpr (hSU x hx)
            have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_of_nodup hnd_star).le
            omega
          · simp only [hlt_star, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hk_le1 : k_star ≤ 1
            · simp only [hk_le1, decide_true, ↓reduceIte]
              have hk_pos : 1 ≤ k_star := hinv_star.k_pos
              have hk_eq1 : k_star = 1 := by omega
              have hne_star : U_star ≠ [] := List.ne_nil_of_length_pos (by omega)
              obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil U_star hne_star
              rw [← hrr1_iff, ← hrr3_iff]
              exact ⟨iff_of_true trivialYesClique_mem ⟨{x₀}, hk_eq1.symm,
                fun u hu ↦ by simp only [Finset.mem_singleton] at hu; subst hu; exact hx₀,
                fun u hu v hv huv ↦ by simp only [Finset.mem_singleton] at hu hv; omega⟩,
                by simp, by simp⟩
            simp only [hk_le1, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hk_le_B1 : k_star ≤ B.length + 1 := hstop.resolve_left hlt_star
            obtain ⟨_, hU_len_le, hdeg_le⟩ :=
              rr3_survivor_bounds hndV hBV hmod hinv_star hk_le_B1
            rw [← hrr1_iff, ← hrr3_iff]
            refine ⟨ofAdj_biAdj_mem_Clique_iff hnd_star A k_star, ?_, ?_⟩
            · have hdv_len : (Graph.ofAdj U_star (biAdj A)).distinctVertices.length =
                  U_star.length := by
                rw [Graph.length_distinctVertices]
                simp [Graph.ofAdj, List.toFinset_range, Finset.card_range]
              omega
            · set G' := Graph.ofAdj U_star (biAdj A)
              have hdv_len : G'.distinctVertices.length = U_star.length := by
                rw [Graph.length_distinctVertices]
                simp [G', Graph.ofAdj, List.toFinset_range, Finset.card_range]
              have hnd_dv : G'.distinctVertices.Nodup := G'.nodup_distinctVertices
              have hdeg_G' : ∀ u < G'.distinctVertices.length,
                  ((List.range G'.distinctVertices.length).filter fun v ↦
                    G'.adjBool (G'.distinctVertices.getD u 0)
                      (G'.distinctVertices.getD v 0)).length ≤ 2 * B.length := by
                intro u hu
                let xu := G'.distinctVertices[u]'hu
                have hxu_lt : xu < U_star.length :=
                  List.mem_range.mp (Graph.mem_distinctVertices.mp (List.getElem_mem hu))
                let L := (List.range G'.distinctVertices.length).filter fun v ↦
                  G'.adjBool (G'.distinctVertices.getD u 0) (G'.distinctVertices.getD v 0)
                have hndL : L.Nodup := List.nodup_range.sublist List.filter_sublist
                let φ : ℕ → ℕ := fun v ↦ U_star.getD (G'.distinctVertices.getD v 0) 0
                have hinjφ : Set.InjOn φ (L.toFinset : Set ℕ) := by
                  intro v₁ hv₁ v₂ hv₂ heq
                  have hv₁_lt := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hv₁)).1
                  have hv₂_lt := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hv₂)).1
                  have hy₁_lt : G'.distinctVertices[v₁] < U_star.length :=
                    List.mem_range.mp (Graph.mem_distinctVertices.mp (List.getElem_mem hv₁_lt))
                  have hy₂_lt : G'.distinctVertices[v₂] < U_star.length :=
                    List.mem_range.mp (Graph.mem_distinctVertices.mp (List.getElem_mem hv₂_lt))
                  dsimp only [φ] at heq
                  rw [List.getD_eq_getElem _ _ hv₁_lt, List.getD_eq_getElem _ _ hv₂_lt,
                    List.getD_eq_getElem _ _ hy₁_lt, List.getD_eq_getElem _ _ hy₂_lt] at heq
                  have hy_eq := (hnd_star.getElem_inj_iff (hi := hy₁_lt) (hj := hy₂_lt)).mp heq
                  exact (hnd_dv.getElem_inj_iff (hi := hv₁_lt) (hj := hv₂_lt)).mp hy_eq
                have hsubφ : L.toFinset.image φ ⊆
                    (U_star.filter (biAdj A (U_star[xu]'hxu_lt))).toFinset := by
                  intro z hz
                  obtain ⟨v, hvL, rfl⟩ := Finset.mem_image.mp hz
                  obtain ⟨hv_r, hadj_v⟩ := List.mem_filter.mp (List.mem_toFinset.mp hvL)
                  have hv_lt := List.mem_range.mp hv_r
                  have hy_lt : G'.distinctVertices[v] < U_star.length :=
                    List.mem_range.mp (Graph.mem_distinctVertices.mp (List.getElem_mem hv_lt))
                  rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv_lt,
                    Graph.adjBool_eq_true_iff] at hadj_v
                  obtain ⟨_, _, _, hor⟩ :=
                    (Graph.ofAdj_adj (vs := U_star) (adj := biAdj A)).mp hadj_v
                  rw [biAdj_symm A U_star[G'.distinctVertices[v]] U_star[xu], Bool.or_self] at hor
                  dsimp only [φ]
                  rw [List.getD_eq_getElem _ _ hv_lt, List.getD_eq_getElem _ _ hy_lt]
                  exact List.mem_toFinset.mpr
                    (List.mem_filter.mpr ⟨List.getElem_mem hy_lt, hor⟩)
                calc L.length
                    = L.toFinset.card := (List.toFinset_card_of_nodup hndL).symm
                  _ = (L.toFinset.image φ).card := (Finset.card_image_of_injOn hinjφ).symm
                  _ ≤ (U_star.filter (biAdj A (U_star[xu]'hxu_lt))).toFinset.card :=
                      Finset.card_le_card hsubφ
                  _ = degIn A U_star (U_star[xu]'hxu_lt) :=
                      List.toFinset_card_of_nodup (hnd_star.sublist List.filter_sublist)
                  _ ≤ 2 * B.length := hdeg_le _ (List.getElem_mem hxu_lt)
              calc (normEdges G').length
                  ≤ G'.distinctVertices.length * (2 * B.length) :=
                    length_normEdges_le_of_deg_bound hdeg_G'
                _ = U_star.length * (2 * B.length) := by rw [hdv_len]
                _ ≤ (B.length * (B.length + 1)) * (2 * B.length) :=
                    Nat.mul_le_mul_right _ hU_len_le
                _ = 2 * B.length * B.length * (B.length + 1) := by ring

end Papers.arxiv_2406_19514
