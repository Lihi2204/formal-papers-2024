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

public import PaperLib.Combinatorics.Graph.InfiniteEulerian.Characterization
public import PaperLib.Computability.TuringDegree.ErshovCompleteness
public import Papers.arxiv_2409_03113.SeparationCycleFamilies
public import Papers.arxiv_2409_03113.SeparationMultiEval

import PaperLib.Combinatorics.Graph.Degree
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.Primrec.Code
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Interval
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# Complexity of the General Infinite Eulerian Trail Problem (Section 5, Theorem 5.1)

Recalls the Erdős–Grünwald–Vázsonyi characterizations of one-way and two-way
infinite Eulerian trails and proves Theorem 5.1: both the
one-way and two-way Eulerian path problems for highly computable multigraphs are $\Pi^0_2$-complete,
even when restricted to connected multigraphs with at most two ends. All proofs use only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & errata

* `main.tex`:
  - Section 5 (`\label{egw}`, L703–L724): `erdos_grunwald_vazsonyi_oneWay`,
    `erdos_grunwald_vazsonyi_twoWay`.
  - Section 5 (`\label{thm:eulerian-path-general}`, L757–L1056):
    `uniqueOddDegreeMultiUniformPred`, `isNCEPred_two_uniqueOddDegreeMultiUniform`,
    `uniqueOddDegreeMultiUniformPred_iff`, `oneWayEulerianMultiUniformPred`,
    `isPi_empty_two_oneWayEulerianMultiUniform`, `oneWayEulerianMultiUniformPred_iff`,
    `twoWayEulerianMultiUniformPred`, `isPi_empty_two_twoWayEulerianMultiUniform`,
    `twoWayEulerianMultiUniformPred_iff`, `eulerOneCycleMulti`,
    `isPiManyOneComplete_oneWayEulerianMultiUniform`, `isPiManyOneComplete_eulerOneCycleMulti`,
    `eulerTwoCycleMulti`, `isPiManyOneComplete_twoWayEulerianMultiUniform`,
    `isPiManyOneComplete_eulerTwoCycleMulti`.
* Source discrepancies: None.
-/

public section

open Encodable Denumerable Set Nat.Partrec.Code TauCeti.ArithmeticalHierarchy
open PaperLib
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Erdős–Grünwald–Vázsonyi Characterization Recall -/

section EGWRecall

/-- **Erdős–Grünwald–Vázsonyi Theorem (one-way)**: a connected multigraph admits a one-way
infinite Eulerian trail if and only if it satisfies `Graph.SatisfiesEulerOne`. -/
theorem erdos_grunwald_vazsonyi_oneWay {α β : Type*} {G : Graph α β} (hG : G.Connected) :
    G.HasOneWayEulerianTrail ↔ G.SatisfiesEulerOne :=
  Graph.hasOneWayEulerianTrail_iff_satisfiesEulerOne hG

/-- **Erdős–Grünwald–Vázsonyi Theorem (two-way)**: a connected multigraph admits a two-way
infinite Eulerian trail if and only if it satisfies `Graph.SatisfiesEulerTwo`. -/
theorem erdos_grunwald_vazsonyi_twoWay {α β : Type*} {G : Graph α β} (hG : G.Connected) :
    G.HasTwoWayEulerianTrail ↔ G.SatisfiesEulerTwo :=
  Graph.hasTwoWayEulerianTrail_iff_satisfiesEulerTwo hG

end EGWRecall

/-! ### 2. Uniform Predicates and Upper Bounds for Theorem 5.1 -/

section UniformEulerianPreds

/-- Uniform d.c.e. predicate on `NatMultiGraphCode` expressing that the realized multigraph has
exactly one vertex of odd degree. -/
def uniqueOddDegreeMultiUniformPred (c : NatMultiGraphCode) : Prop :=
  (∃ v s d, tryVertM (c, s) v = some true ∧ tryDegM (c, s) v = some d ∧ Odd d) ∧
  (∀ v₁ v₂ s₁ s₂ d₁ d₂,
    tryVertM (c, s₁) v₁ = some true → tryDegM (c, s₁) v₁ = some d₁ → Odd d₁ →
    tryVertM (c, s₂) v₂ = some true → tryDegM (c, s₂) v₂ = some d₂ → Odd d₂ →
    v₁ = v₂)

theorem uniqueOddDegreeMultiUniformPred_def (c : NatMultiGraphCode) :
    uniqueOddDegreeMultiUniformPred c ↔
      (∃ v s d, tryVertM (c, s) v = some true ∧ tryDegM (c, s) v = some d ∧ Odd d) ∧
      (∀ v₁ v₂ s₁ s₂ d₁ d₂,
        tryVertM (c, s₁) v₁ = some true → tryDegM (c, s₁) v₁ = some d₁ → Odd d₁ →
        tryVertM (c, s₂) v₂ = some true → tryDegM (c, s₂) v₂ = some d₂ → Odd d₂ →
        v₁ = v₂) := Iff.rfl

private def tryOddVertBoolM (c : NatMultiGraphCode) (v s : ℕ) : Bool :=
  decide (tryVertM (c, s) v = some true) &&
    ((tryDegM (c, s) v).map fun d ↦ decide (d % 2 = 1)).getD false

private lemma tryOddVertBoolM_eq_true_iff (c : NatMultiGraphCode) (v s : ℕ) :
    tryOddVertBoolM c v s = true ↔
      ∃ d, tryVertM (c, s) v = some true ∧ tryDegM (c, s) v = some d ∧ Odd d := by
  simp only [tryOddVertBoolM, Bool.and_eq_true, decide_eq_true_eq]
  cases hd : tryDegM (c, s) v with
  | none => simp
  | some d => simp [Nat.odd_iff]

private lemma primrec_tryOddVertBoolM :
    Primrec fun p : NatMultiGraphCode × ℕ × ℕ ↦ tryOddVertBoolM p.1 p.2.1 p.2.2 := by
  have h1 : Primrec fun p : NatMultiGraphCode × ℕ × ℕ ↦
      decide (tryVertM (p.1, p.2.2) p.2.1 = some true) :=
    (Primrec.eq.comp
      (primrec₂_tryVertM.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.const (some true))).decide
  have h2 : Primrec fun p : NatMultiGraphCode × ℕ × ℕ ↦
      ((tryDegM (p.1, p.2.2) p.2.1).map fun d ↦ decide (d % 2 = 1)).getD false :=
    Primrec.option_getD.comp
      (Primrec.option_map
        (primrec₂_tryDegM.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp Primrec.snd))
        ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
          (Primrec.const 1)).decide).to₂)
      (Primrec.const false)
  exact pAnd h1 h2

private lemma rePred_exists_primrec_bool {α : Type*} [Primcodable α] {b : α × ℕ → Bool}
    (hb : Primrec b) : REPred fun a : α ↦ ∃ k : ℕ, b (a, k) = true := by
  rw [← isSigma_one_empty_iff_rePred]
  refine isSigma_succ_iff.mpr ⟨fun p : α × ℕ ↦ b p = true, ?_, fun _ ↦ Iff.rfl⟩
  exact isPi_zero_iff.mpr (isSigma_zero_iff.mpr ⟨b, hb.to_comp.computableIn, fun _ ↦ Iff.rfl⟩)

/-- `uniqueOddDegreeMultiUniformPred` is `2`-c.e. (d.c.e.). -/
theorem isNCEPred_two_uniqueOddDegreeMultiUniform :
    Computability.IsNCEPred 2 uniqueOddDegreeMultiUniformPred := by
  let u : NatMultiGraphCode → Prop :=
    fun c ↦ ∃ k : ℕ, tryOddVertBoolM c k.unpair.1 k.unpair.2 = true
  let v : NatMultiGraphCode → Prop :=
    fun c ↦ ∃ k : ℕ,
      (decide (k.unpair.1.unpair.1 ≠ k.unpair.2.unpair.1) &&
        tryOddVertBoolM c k.unpair.1.unpair.1 k.unpair.1.unpair.2 &&
        tryOddVertBoolM c k.unpair.2.unpair.1 k.unpair.2.unpair.2) = true
  have hu : REPred u := rePred_exists_primrec_bool <|
    primrec_tryOddVertBoolM.comp
      (Primrec.fst.pair
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
  let ka : NatMultiGraphCode × ℕ → ℕ × ℕ := fun p ↦ p.2.unpair.1.unpair
  let kb : NatMultiGraphCode × ℕ → ℕ × ℕ := fun p ↦ p.2.unpair.2.unpair
  have hka : Primrec ka := Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hkb : Primrec kb := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have hv : REPred v := rePred_exists_primrec_bool <|
    pAnd (pAnd
      (Primrec.not.comp (pEq (Primrec.fst.comp hka) (Primrec.fst.comp hkb)))
      (primrec_tryOddVertBoolM.comp (Primrec.fst.pair hka)))
      (primrec_tryOddVertBoolM.comp (Primrec.fst.pair hkb))
  refine Computability.isNCEPred_two_iff_sdiff_rePred.mpr ⟨u, v, hu, hv, fun c ↦ ?_⟩
  rw [uniqueOddDegreeMultiUniformPred_def]
  constructor
  · rintro ⟨⟨v₀, s₀, d₀, htv, htd, hodd⟩, huniq⟩
    refine ⟨⟨Nat.pair v₀ s₀, ?_⟩, ?_⟩
    · rw [Nat.unpair_pair, tryOddVertBoolM_eq_true_iff]
      exact ⟨d₀, htv, htd, hodd⟩
    · rintro ⟨k, hk⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, tryOddVertBoolM_eq_true_iff] at hk
      obtain ⟨⟨hne, d₁, htv₁, htd₁, ho₁⟩, d₂, htv₂, htd₂, ho₂⟩ := hk
      exact hne (huniq _ _ _ _ _ _ htv₁ htd₁ ho₁ htv₂ htd₂ ho₂)
  · rintro ⟨⟨k, hk⟩, hnv⟩
    rw [tryOddVertBoolM_eq_true_iff] at hk
    obtain ⟨d₀, htv, htd, hodd⟩ := hk
    refine ⟨⟨k.unpair.1, k.unpair.2, d₀, htv, htd, hodd⟩,
      fun v₁ v₂ s₁ s₂ d₁ d₂ htv₁ htd₁ ho₁ htv₂ htd₂ ho₂ ↦ by_contra fun hne ↦ hnv ?_⟩
    refine ⟨Nat.pair (Nat.pair v₁ s₁) (Nat.pair v₂ s₂), ?_⟩
    simp only [Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq, tryOddVertBoolM_eq_true_iff]
    exact ⟨⟨hne, d₁, htv₁, htd₁, ho₁⟩, d₂, htv₂, htd₂, ho₂⟩

/-- `uniqueOddDegreeMultiUniformPred` lies in `Π₂⁰` (`IsPi ∅ 2`). -/
theorem isPi_empty_two_uniqueOddDegreeMultiUniform :
    IsPi ∅ 2 uniqueOddDegreeMultiUniformPred :=
  (isDelta_iff.mp isNCEPred_two_uniqueOddDegreeMultiUniform.isDelta_two).2

/-- Soundness of `uniqueOddDegreeMultiUniformPred` on realized multigraphs. -/
theorem uniqueOddDegreeMultiUniformPred_iff {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) :
    uniqueOddDegreeMultiUniformPred c ↔ ∃! v, v ∈ V(M.toGraph) ∧ Odd (M.toGraph.degree v) := by
  obtain ⟨hvM, _, hdegM, _⟩ := (realizesMultiCode_def c M).mp hc
  have hex : ∀ v, v ∈ V(M.toGraph) → Odd (M.toGraph.degree v) →
      ∃ s d, tryVertM (c, s) v = some true ∧ tryDegM (c, s) v = some d ∧ Odd d := by
    intro v hv hodd
    obtain ⟨_, hy, hy1⟩ := hvM v
    obtain ⟨s₁, hs₁⟩ := evaln_complete.mp hy
    obtain ⟨s₂, hs₂⟩ := evaln_complete.mp (hdegM v)
    refine ⟨max s₁ s₂, M.toGraph.degree v, ?_, ?_, hodd⟩
    · rw [tryVertM_def, evaln_mono (le_max_left _ _) hs₁, hy1.mpr (M.vertexSet_toGraph ▸ hv)]; rfl
    · rw [tryDegM_def, evaln_mono (le_max_right _ _) hs₂]
  rw [uniqueOddDegreeMultiUniformPred_def]
  constructor
  · rintro ⟨⟨v₀, s₀, d₀, htv, htd, hodd⟩, huniq⟩
    have hv₀ : v₀ ∈ V(M.toGraph) := M.vertexSet_toGraph ▸ (tryVertM_eq_some hc htv).mp rfl
    have hd₀ : d₀ = M.toGraph.degree v₀ := tryDegM_eq_some hc htd
    refine ⟨v₀, ⟨hv₀, hd₀ ▸ hodd⟩, fun v ⟨hv, hvo⟩ ↦ ?_⟩
    obtain ⟨s, d, htv', htd', hodd'⟩ := hex v hv hvo
    exact huniq v v₀ s s₀ d d₀ htv' htd' hodd' htv htd hodd
  · rintro ⟨v₀, ⟨hv₀, hodd₀⟩, huniq⟩
    obtain ⟨s₀, d₀, htv₀, htd₀, hodd'⟩ := hex v₀ hv₀ hodd₀
    refine ⟨⟨v₀, s₀, d₀, htv₀, htd₀, hodd'⟩,
      fun v₁ v₂ s₁ s₂ d₁ d₂ htv₁ htd₁ ho₁ htv₂ htd₂ ho₂ ↦ ?_⟩
    have h1 : v₁ = v₀ := huniq v₁ ⟨M.vertexSet_toGraph ▸ (tryVertM_eq_some hc htv₁).mp rfl,
      (tryDegM_eq_some hc htd₁) ▸ ho₁⟩
    have h2 : v₂ = v₀ := huniq v₂ ⟨M.vertexSet_toGraph ▸ (tryVertM_eq_some hc htv₂).mp rfl,
      (tryDegM_eq_some hc htd₂) ▸ ho₂⟩
    exact h1.trans h2.symm

/-- Uniform `Π₂⁰` predicate deciding whether a connected infinite locally finite realized
multigraph admits a one-way infinite Eulerian trail. -/
def oneWayEulerianMultiUniformPred (c : NatMultiGraphCode) : Prop :=
  uniqueOddDegreeMultiUniformPred c ∧ endsAtMostMultiUniformPred 1 c

theorem oneWayEulerianMultiUniformPred_def (c : NatMultiGraphCode) :
    oneWayEulerianMultiUniformPred c ↔
      uniqueOddDegreeMultiUniformPred c ∧ endsAtMostMultiUniformPred 1 c := Iff.rfl

/-- `oneWayEulerianMultiUniformPred` lies in `Π₂⁰` (`IsPi ∅ 2`). -/
theorem isPi_empty_two_oneWayEulerianMultiUniform :
    IsPi ∅ 2 oneWayEulerianMultiUniformPred :=
  isPi_empty_two_uniqueOddDegreeMultiUniform.and (isPi_empty_two_endsAtMostMultiUniform 1)

/-- Soundness of `oneWayEulerianMultiUniformPred` on connected infinite realized multigraphs. -/
theorem oneWayEulerianMultiUniformPred_iff {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected) (hinf : E(M.toGraph).Infinite) :
    oneWayEulerianMultiUniformPred c ↔ M.toGraph.HasOneWayEulerianTrail := by
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  have h1le : (1 : ℕ∞) ≤ M.toGraph.edgeEndCount := hconn.one_le_edgeEndCount hinf
  rw [oneWayEulerianMultiUniformPred_def, uniqueOddDegreeMultiUniformPred_iff hc,
    endsAtMostMultiUniformPred_iff hc hconn 1, NatMultiGraph.ends_def,
    Graph.hasOneWayEulerianTrail_iff_of_locallyFinite hconn hloc]
  refine ⟨fun ⟨huniq, hle⟩ ↦ ⟨Set.to_countable _, le_antisymm hle h1le, huniq⟩,
    fun ⟨_, heq, huniq⟩ ↦ ⟨huniq, heq.le⟩⟩

/-- Uniform `Π₂⁰` predicate deciding whether a connected infinite locally finite realized
multigraph admits a two-way infinite Eulerian trail. -/
def twoWayEulerianMultiUniformPred (c : NatMultiGraphCode) : Prop :=
  evenDegreeMultiUniformPred c ∧ endsAtMostMultiUniformPred 2 c ∧
    evenSubgraphCompOneMultiUniformPred c

theorem twoWayEulerianMultiUniformPred_def (c : NatMultiGraphCode) :
    twoWayEulerianMultiUniformPred c ↔
      evenDegreeMultiUniformPred c ∧ endsAtMostMultiUniformPred 2 c ∧
        evenSubgraphCompOneMultiUniformPred c := Iff.rfl

/-- `twoWayEulerianMultiUniformPred` lies in `Π₂⁰` (`IsPi ∅ 2`). -/
theorem isPi_empty_two_twoWayEulerianMultiUniform :
    IsPi ∅ 2 twoWayEulerianMultiUniformPred :=
  (isPi_empty_one_evenDegreeMultiUniform.of_le (by decide)).and
    ((isPi_empty_two_endsAtMostMultiUniform 2).and isPi_empty_two_evenSubgraphCompOneMultiUniform)

/-- Soundness of `twoWayEulerianMultiUniformPred` on connected infinite realized multigraphs. -/
theorem twoWayEulerianMultiUniformPred_iff {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected) (hinf : E(M.toGraph).Infinite) :
    twoWayEulerianMultiUniformPred c ↔ M.toGraph.HasTwoWayEulerianTrail := by
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  have h1le : (1 : ℕ∞) ≤ M.toGraph.edgeEndCount := hconn.one_le_edgeEndCount hinf
  rw [twoWayEulerianMultiUniformPred_def, evenDegreeMultiUniformPred_iff hc,
    endsAtMostMultiUniformPred_iff hc hconn 2, evenSubgraphCompOneMultiUniformPred_iff hc hconn,
    NatMultiGraph.ends_def, Graph.hasTwoWayEulerianTrail_iff_of_locallyFinite hconn hloc]
  have hends : M.toGraph.edgeEndCount ≤ ((2 : ℕ) : ℕ∞) ↔
      M.toGraph.edgeEndCount = 1 ∨ M.toGraph.edgeEndCount = 2 := by
    cases h : M.toGraph.edgeEndCount with
    | top => simp
    | coe n =>
      rw [h] at h1le
      have hn : 1 ≤ n := by exact_mod_cast h1le
      constructor
      · intro hle
        have hle' : n ≤ 2 := by exact_mod_cast hle
        rcases show n = 1 ∨ n = 2 by omega with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · rintro (h1 | h2)
        · rw [h1]; decide
        · rw [h2]; rfl
  have hsub : (∀ F : Set MultiEdge, F ⊆ E(M.toGraph) → F.Finite →
      (M.toGraph.edgeInduce F).IsEven → M.comp F ≤ 1) ↔
      (∀ F : Set MultiEdge, F ⊆ E(M.toGraph) → F.Finite →
      (M.toGraph.edgeInduce F).IsEven → M.toGraph.infCompCount F = 1) := by
    refine forall₄_congr fun F _ hF _ ↦ ?_
    have h1F : (1 : ℕ∞) ≤ M.toGraph.infCompCount F := hconn.one_le_infCompCount hinf hF
    have hcast : (M.comp F : ℕ∞) = M.toGraph.infCompCount F := by
      rw [NatMultiGraph.comp_def]; exact hconn.cast_compCountNat_eq hF
    rw [← hcast] at h1F ⊢
    constructor
    · intro hle; exact_mod_cast le_antisymm hle (by exact_mod_cast h1F)
    · intro heq; exact_mod_cast heq.le
  rw [hends, hsub]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Set.to_countable _, h1, h2, h3⟩, fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

end UniformEulerianPreds

/-! ### 3. Shared Multigraph Degree, Connectivity, and Ends Bridges -/

section MultiGraphBridges

private lemma multigraph_incidenceSet_finite_of_finset (M : NatMultiGraph) (v : ℕ)
    (S : Finset ℕ) (hcov : ∀ w, 0 < M.mult v w → w ∈ S) :
    (M.toGraph.incidenceSet v).Finite := by
  rw [NatMultiGraph.incidenceSet_toGraph_eq]
  refine (S.finite_toSet.biUnion fun w _ ↦
    (Set.finite_lt_nat (M.mult v w)).image (fun k ↦ (s(v, w), k))).subset ?_
  rintro e he
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp he
  obtain ⟨k, hk, rfl⟩ := hw
  exact Set.mem_biUnion (hcov w (Nat.zero_lt_of_lt hk)) ⟨k, hk, rfl⟩

private lemma multigraph_degree_eq_sum_finset (M : NatMultiGraph)
    (hloop : ∀ x, M.mult x x = 0) (v : ℕ) (S : Finset ℕ)
    (hcov : ∀ w, 0 < M.mult v w → w ∈ S) :
    M.toGraph.degree v = ∑ w ∈ S, M.mult v w := by
  let B := S.sup id + 1
  have hB : ∀ w ≥ B, M.mult v w = 0 := fun w hw ↦ by
    by_contra hne
    have hmem : w ∈ S := hcov w (Nat.pos_of_ne_zero hne)
    have hle : w ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  rw [NatMultiGraph.degree_toGraph_eq_sum M v hB]
  have hsub : S ⊆ Finset.range B := fun w hw ↦ by
    rw [Finset.mem_range]
    have hle : w ≤ S.sup id := Finset.le_sup (f := id) hw
    omega
  have hzero : ∀ w ∈ Finset.range B, w ∉ S → (if w = v then 2 else 1) * M.mult v w = 0 :=
    fun w _ hw ↦ by
      have hm : M.mult v w = 0 := by
        by_contra hne; exact hw (hcov w (Nat.pos_of_ne_zero hne))
      simp [hm]
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hwv : w = v
  · subst hwv; simp [hloop]
  · simp [hwv]

private def multigraphToSimpleIso {M : NatMultiGraph} (hV : M.verts = Set.univ)
    (hloop : ∀ x, M.mult x x = 0) {V : Type*} {H : SimpleGraph V} (φ : ℕ ≃ V)
    (hadj : ∀ u v, 0 < M.mult u v ↔ H.Adj (φ u) (φ v)) :
    M.toGraph.toSimpleGraph ≃g H where
  toEquiv :=
    { toFun := fun u ↦ φ u.1
      invFun := fun v ↦ ⟨φ.symm v, M.vertexSet_toGraph ▸ hV ▸ Set.mem_univ _⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (φ.symm_apply_apply u)
      right_inv := fun v ↦ φ.apply_symm_apply v }
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, Graph.toSimpleGraph_adj, Graph.Adj,
      NatMultiGraph.toGraph_isLink]
    constructor
    · intro h
      have hpos : 0 < M.mult u.1 v.1 := (hadj u.1 v.1).mpr h
      have hne : u ≠ v := fun heq ↦ by
        have h1 : u.1 = v.1 := congrArg Subtype.val heq
        rw [h1, hloop] at hpos; exact Nat.lt_irrefl 0 hpos
      exact ⟨hne, (s(u.1, v.1), 0), rfl, hpos⟩
    · rintro ⟨_, e, _, hlt⟩
      exact (hadj u.1 v.1).mp (Nat.zero_lt_of_lt hlt)

private lemma multigraph_connected_of_iso {M : NatMultiGraph} (hV : M.verts = Set.univ)
    (hloop : ∀ x, M.mult x x = 0) {V : Type*} {H : SimpleGraph V} (φ : ℕ ≃ V)
    (hadj : ∀ u v, 0 < M.mult u v ↔ H.Adj (φ u) (φ v)) (hH : H.Connected) :
    M.toGraph.Connected :=
  Graph.connected_iff_toSimpleGraph_connected.mpr
    ((SimpleGraph.Iso.connected_iff (multigraphToSimpleIso hV hloop φ hadj)).mpr hH)

private lemma multigraph_ends_of_iso {M : NatMultiGraph} (hV : M.verts = Set.univ)
    (hloop : ∀ x, M.mult x x = 0)
    (hloc : ∀ v ∈ V(M.toGraph), (M.toGraph.incidenceSet v).Finite)
    {V : Type*} {H : SimpleGraph V} (φ : ℕ ≃ V)
    (hadj : ∀ u v, 0 < M.mult u v ↔ H.Adj (φ u) (φ v)) :
    M.ends = H.endCount := by
  rw [NatMultiGraph.ends_def, Graph.edgeEndCount_eq_endCount_of_locallyFinite hloc,
    Graph.endCount_def]
  exact SimpleGraph.Iso.endCount_eq (multigraphToSimpleIso hV hloop φ hadj)

end MultiGraphBridges

/-! ### 4. Underlying Cycle-Ray Graph on `ℤ` and Lower Bounds for Theorem 5.1 -/

section Theorem51LowerBounds

private def eulerOneDirMultZ (e : ℕ) (x y : ℤ) : ℕ :=
  if 0 ≤ x ∧ y = x + 1 then 2
  else if x ≤ 0 ∧ y = x - 1 ∧ stageNewDom e (-x).toNat = false then 1
  else if 0 < x ∧ y = -x ∧ stageNewDom e x.toNat = true then 1
  else if 0 < x ∧ y = -x - 1 ∧ stageNewDom e x.toNat = true then 1
  else 0

private def eulerOneMultZ (e : ℕ) (x y : ℤ) : ℕ :=
  eulerOneDirMultZ e x y + eulerOneDirMultZ e y x

private lemma eulerOneMultZ_symm (e : ℕ) (x y : ℤ) :
    eulerOneMultZ e x y = eulerOneMultZ e y x := add_comm _ _

private lemma eulerOneDirMultZ_eq_two {e : ℕ} {x y : ℤ} (hx : 0 ≤ x) (hy : y = x + 1) :
    eulerOneDirMultZ e x y = 2 := by
  simp only [eulerOneDirMultZ, hx, hy, and_self, ↓reduceIte]

private lemma eulerOneDirMultZ_eq_neg {e : ℕ} {x y : ℤ} (hx : x ≤ 0) (hy : y = x - 1) :
    eulerOneDirMultZ e x y = if stageNewDom e (-x).toNat = false then 1 else 0 := by
  have h1 : ¬ (0 ≤ x ∧ y = x + 1) := by omega
  have h3 : ¬ (0 < x ∧ y = -x ∧ stageNewDom e x.toNat = true) := by omega
  have h4 : ¬ (0 < x ∧ y = -x - 1 ∧ stageNewDom e x.toNat = true) := by omega
  simp only [eulerOneDirMultZ, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h3, ite_eq_right_iff.mpr fun h ↦ absurd h h4]
  cases hs : stageNewDom e (-x).toNat <;> simp [hx, hy]

private lemma eulerOneDirMultZ_eq_selfNeg {e : ℕ} {x y : ℤ} (hx : 0 < x) (hy : y = -x) :
    eulerOneDirMultZ e x y = if stageNewDom e x.toNat = true then 1 else 0 := by
  have h1 : ¬ (0 ≤ x ∧ y = x + 1) := by omega
  have h2 : ¬ (x ≤ 0 ∧ y = x - 1 ∧ stageNewDom e (-x).toNat = false) := by omega
  have h4 : ¬ (0 < x ∧ y = -x - 1 ∧ stageNewDom e x.toNat = true) := by omega
  simp only [eulerOneDirMultZ, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h4]
  cases hs : stageNewDom e x.toNat <;> simp [hx, hy]

private lemma eulerOneDirMultZ_eq_crossNeg {e : ℕ} {x y : ℤ} (hx : 0 < x) (hy : y = -x - 1) :
    eulerOneDirMultZ e x y = if stageNewDom e x.toNat = true then 1 else 0 := by
  have h1 : ¬ (0 ≤ x ∧ y = x + 1) := by omega
  have h2 : ¬ (x ≤ 0 ∧ y = x - 1 ∧ stageNewDom e (-x).toNat = false) := by omega
  have h3 : ¬ (0 < x ∧ y = -x ∧ stageNewDom e x.toNat = true) := by omega
  simp only [eulerOneDirMultZ, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3]
  cases hs : stageNewDom e x.toNat <;> simp [hx, hy]

private lemma eulerOneDirMultZ_eq_zero {e : ℕ} {x y : ℤ}
    (h1 : ¬ (0 ≤ x ∧ y = x + 1)) (h2 : ¬ (x ≤ 0 ∧ y = x - 1))
    (h3 : ¬ (0 < x ∧ y = -x)) (h4 : ¬ (0 < x ∧ y = -x - 1)) :
    eulerOneDirMultZ e x y = 0 := by
  have h2' : ¬ (x ≤ 0 ∧ y = x - 1 ∧ stageNewDom e (-x).toNat = false) := fun h ↦ h2 ⟨h.1, h.2.1⟩
  have h3' : ¬ (0 < x ∧ y = -x ∧ stageNewDom e x.toNat = true) := fun h ↦ h3 ⟨h.1, h.2.1⟩
  have h4' : ¬ (0 < x ∧ y = -x - 1 ∧ stageNewDom e x.toNat = true) := fun h ↦ h4 ⟨h.1, h.2.1⟩
  simp only [eulerOneDirMultZ, h1, h2', h3', h4', ↓reduceIte]

private lemma eulerOneMultZ_self (e : ℕ) (x : ℤ) : eulerOneMultZ e x x = 0 := by
  rw [eulerOneMultZ, eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega)]

private lemma primrec_eulerOneDirMultZ :
    Primrec fun p : ℕ × ℤ × ℤ ↦ eulerOneDirMultZ p.1 p.2.1 p.2.2 := by
  let hX : Primrec fun p : ℕ × ℤ × ℤ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  let hY : Primrec fun p : ℕ × ℤ × ℤ ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  let had := Computability.primrec_int_add.comp hX (Primrec.const (1 : ℤ))
  let hsub := Computability.primrec_int_sub.comp hX (Primrec.const (1 : ℤ))
  let hneg := Computability.primrec_int_neg.comp hX
  let hneg1 := Computability.primrec_int_sub.comp hneg (Primrec.const (1 : ℤ))
  let hsX := primrec_stageNewDom.comp (Primrec.fst.pair (primrec_int_toNat.comp hX))
  let hsNX := primrec_stageNewDom.comp (Primrec.fst.pair (primrec_int_toNat.comp hneg))
  have hc1 : PrimrecPred fun p : ℕ × ℤ × ℤ ↦ 0 ≤ p.2.1 ∧ p.2.2 = p.2.1 + 1 :=
    (Primrec.eq.comp (primrec_int_le_bool.comp (Primrec.const 0) hX) (Primrec.const true)).and
      (Primrec.eq.comp hY had) |>.of_eq fun _ ↦ by simp
  have hc2 : PrimrecPred fun p : ℕ × ℤ × ℤ ↦
      p.2.1 ≤ 0 ∧ p.2.2 = p.2.1 - 1 ∧ stageNewDom p.1 (-p.2.1).toNat = false :=
    ((Primrec.eq.comp (primrec_int_le_bool.comp hX (Primrec.const 0)) (Primrec.const true)).and
      ((Primrec.eq.comp hY hsub).and (Primrec.eq.comp hsNX (Primrec.const false)))).of_eq
        fun _ ↦ by simp
  have hc3 : PrimrecPred fun p : ℕ × ℤ × ℤ ↦
      0 < p.2.1 ∧ p.2.2 = -p.2.1 ∧ stageNewDom p.1 p.2.1.toNat = true :=
    ((Primrec.eq.comp (primrec_int_le_bool.comp (Primrec.const 1) hX) (Primrec.const true)).and
      ((Primrec.eq.comp hY hneg).and (Primrec.eq.comp hsX (Primrec.const true)))).of_eq
        fun p ↦ by simp; omega
  have hc4 : PrimrecPred fun p : ℕ × ℤ × ℤ ↦
      0 < p.2.1 ∧ p.2.2 = -p.2.1 - 1 ∧ stageNewDom p.1 p.2.1.toNat = true :=
    ((Primrec.eq.comp (primrec_int_le_bool.comp (Primrec.const 1) hX) (Primrec.const true)).and
      ((Primrec.eq.comp hY hneg1).and (Primrec.eq.comp hsX (Primrec.const true)))).of_eq
        fun p ↦ by simp; omega
  exact Primrec.ite hc1 (Primrec.const 2)
    (Primrec.ite hc2 (Primrec.const 1)
      (Primrec.ite hc3 (Primrec.const 1)
        (Primrec.ite hc4 (Primrec.const 1) (Primrec.const 0))))

private lemma primrec_eulerOneMultZ :
    Primrec fun p : ℕ × ℤ × ℤ ↦ eulerOneMultZ p.1 p.2.1 p.2.2 :=
  Primrec.nat_add.comp primrec_eulerOneDirMultZ
    (primrec_eulerOneDirMultZ.comp
      (Primrec.fst.pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))))

private def eulerCycleSimpleZ (e : ℕ) : SimpleGraph ℤ where
  Adj x y := 0 < eulerOneMultZ e x y
  symm := ⟨fun x y h ↦ by rwa [eulerOneMultZ_symm]⟩
  loopless := ⟨fun x h ↦ by simp [eulerOneMultZ_self] at h⟩

private lemma eulerCycleSimpleZ_adj_pos (e : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    (eulerCycleSimpleZ e).Adj z (z + 1) := by
  change 0 < eulerOneDirMultZ e z (z + 1) + eulerOneDirMultZ e (z + 1) z
  rw [eulerOneDirMultZ_eq_two hz rfl]; omega

private lemma eulerCycleSimpleZ_adj_neg {e s : ℕ} (hs : stageNewDom e s = false) :
    (eulerCycleSimpleZ e).Adj (-(s : ℤ)) (-(s : ℤ) - 1) := by
  change 0 < eulerOneDirMultZ e (-(s : ℤ)) (-(s : ℤ) - 1) + _
  rw [eulerOneDirMultZ_eq_neg (by omega) rfl, neg_neg, Int.toNat_natCast]
  simp only [hs, ↓reduceIte]; omega

private lemma eulerCycleSimpleZ_adj_selfNeg {e s : ℕ} (hpos : 0 < s)
    (hs : stageNewDom e s = true) : (eulerCycleSimpleZ e).Adj (s : ℤ) (-(s : ℤ)) := by
  change 0 < eulerOneDirMultZ e (s : ℤ) (-(s : ℤ)) + _
  rw [eulerOneDirMultZ_eq_selfNeg (by omega) rfl, Int.toNat_natCast]
  simp only [hs, ↓reduceIte]; omega

private lemma eulerCycleSimpleZ_adj_crossNeg {e s : ℕ} (hpos : 0 < s)
    (hs : stageNewDom e s = true) : (eulerCycleSimpleZ e).Adj (s : ℤ) (-(s : ℤ) - 1) := by
  change 0 < eulerOneDirMultZ e (s : ℤ) (-(s : ℤ) - 1) + _
  rw [eulerOneDirMultZ_eq_crossNeg (by omega) rfl, Int.toNat_natCast]
  simp only [hs, ↓reduceIte]; omega

private lemma eulerOneMultZ_pos_mem_cands {e : ℕ} {x y : ℤ} (h : 0 < eulerOneMultZ e x y) :
    y ∈ ({x - 1, x + 1, -x, -x - 1} : Finset ℤ) := by
  have hd : 0 < eulerOneDirMultZ e x y ∨ 0 < eulerOneDirMultZ e y x := by
    unfold eulerOneMultZ at h; omega
  rcases hd with h1 | h2
  · simp only [eulerOneDirMultZ] at h1
    split_ifs at h1 with c1 c2 c3 c4
    · simp [c1.2]
    · simp [c2.2.1]
    · simp [c3.2.1]
    · simp [c4.2.1]
    · omega
  · simp only [eulerOneDirMultZ] at h2
    split_ifs at h2 with c1 c2 c3 c4
    · have : y = x - 1 := by omega
      simp [this]
    · have : y = x + 1 := by omega
      simp [this]
    · have : y = -x := by omega
      simp [this]
    · have : y = -x - 1 := by omega
      simp [this]
    · omega

private lemma connected_eulerCycleSimpleZ (e : ℕ) : (eulerCycleSimpleZ e).Connected := by
  have hpos : ∀ n : ℕ, (eulerCycleSimpleZ e).Reachable 0 (n : ℤ) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => exact ih.trans (eulerCycleSimpleZ_adj_pos e (by omega)).reachable
  have hneg : ∀ n : ℕ, (eulerCycleSimpleZ e).Reachable 0 (-(n : ℤ)) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      by_cases hk : stageNewDom e k = true
      · cases k with
        | zero => simp at hk
        | succ m =>
          refine (hpos (m + 1)).trans ?_
          rw [show -((m + 1 + 1 : ℕ) : ℤ) = -(((m + 1 : ℕ) : ℤ)) - 1 by omega]
          exact (eulerCycleSimpleZ_adj_crossNeg (Nat.succ_pos m) hk).reachable
      · refine ih.trans ?_
        rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega]
        exact (eulerCycleSimpleZ_adj_neg (Bool.eq_false_iff.mpr hk)).reachable
  have h0 : ∀ z : ℤ, (eulerCycleSimpleZ e).Reachable 0 z := fun z ↦ by
    cases z with
    | ofNat n => exact hpos n
    | negSucc n => simpa [Int.negSucc_eq] using hneg (n + 1)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma locallyFinite_eulerCycleSimpleZ (e : ℕ) :
    Nonempty (eulerCycleSimpleZ e).LocallyFinite := by
  classical
  refine ⟨fun x ↦ ?_⟩
  exact (({x - 1, x + 1, -x, -x - 1} : Finset ℤ).finite_toSet.subset
    fun _ hy ↦ eulerOneMultZ_pos_mem_cands hy).fintype

private lemma eulerCycleSimpleZ_not_adj_pos_neg {e s₀ : ℕ}
    (hs₀ : ∀ s > s₀, stageNewDom e s = false) {n m : ℕ} :
    ¬ (eulerCycleSimpleZ e).Adj ((s₀ + 1 + n : ℕ) : ℤ) (-((s₀ + 1 + m : ℕ) : ℤ)) := by
  intro h
  have hd : 0 < eulerOneDirMultZ e ((s₀ + 1 + n : ℕ) : ℤ) (-((s₀ + 1 + m : ℕ) : ℤ)) ∨
      0 < eulerOneDirMultZ e (-((s₀ + 1 + m : ℕ) : ℤ)) ((s₀ + 1 + n : ℕ) : ℤ) := by
    change 0 < eulerOneDirMultZ _ _ _ + eulerOneDirMultZ _ _ _ at h; omega
  rcases hd with h1 | h2
  · simp only [eulerOneDirMultZ] at h1
    split_ifs at h1 with c1 c2 c3 c4
    · omega
    · omega
    · rw [Int.toNat_natCast, hs₀ (s₀ + 1 + n) (by omega)] at c3; cases c3.2.2
    · rw [Int.toNat_natCast, hs₀ (s₀ + 1 + n) (by omega)] at c4; cases c4.2.2
    · omega
  · simp only [eulerOneDirMultZ] at h2
    split_ifs at h2 with c1 c2 c3 c4 <;> omega

private lemma endCount_eulerCycleSimpleZ_of_mem {e : ℕ}
    (hInf : e ∈ Computability.infiniteDomIndexSet) :
    (eulerCycleSimpleZ e).endCount = 1 := by
  classical
  have hconn := connected_eulerCycleSimpleZ e
  have hstage_inf := (infinite_stageNewDom_iff e).mpr hInf
  apply le_antisymm
  · refine (endCount_le_of_finset_components (J := Unit) (eulerCycleSimpleZ e) fun K ↦ ?_).trans
      (by simp)
    let M := K.sup Int.natAbs + 1
    obtain ⟨s₀, hs₀_mem, hs₀_gt⟩ : ∃ s₀ ∈ {s | stageNewDom e s = true}, M < s₀ := by
      by_contra hall; push Not at hall
      exact hstage_inf ((Set.finite_le_nat M).subset hall)
    have hs₀_notK : ∀ z : ℤ, s₀ ≤ z.natAbs → z ∉ (K : Set ℤ) := fun z hz hK ↦ by
      have hle : z.natAbs ≤ K.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hK
      omega
    have hs₀_memC : (s₀ : ℤ) ∈ (K : Set ℤ)ᶜ := hs₀_notK (s₀ : ℤ) (by simp)
    let C₀ : (eulerCycleSimpleZ e).ComponentCompl (K : Set ℤ) :=
      (eulerCycleSimpleZ e).componentComplMk hs₀_memC
    refine ⟨fun _ ↦ C₀, ?_⟩
    have hpos : ∀ d : ℕ, ((s₀ + d : ℕ) : ℤ) ∈ C₀ := by
      refine Nat.rec ?_ (fun k ih ↦ ?_)
      · rw [Nat.add_zero]; exact (eulerCycleSimpleZ e).componentComplMk_mem _
      · refine SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (hs₀_notK _ (by omega)) ?_
        rw [show ((s₀ + (k + 1) : ℕ) : ℤ) = ((s₀ + k : ℕ) : ℤ) + 1 by omega]
        exact eulerCycleSimpleZ_adj_pos e (by omega)
    have hneg : ∀ d : ℕ, (-((s₀ + d : ℕ) : ℤ)) ∈ C₀ := by
      refine Nat.rec ?_ (fun k ih ↦ ?_)
      · exact SimpleGraph.ComponentCompl.mem_of_adj _ _ (hpos 0) (hs₀_notK _ (by simp))
          (by simpa using eulerCycleSimpleZ_adj_selfNeg (by omega) hs₀_mem)
      · by_cases hk : stageNewDom e (s₀ + k) = true
        · refine SimpleGraph.ComponentCompl.mem_of_adj _ _ (hpos k) (hs₀_notK _ (by omega)) ?_
          rw [show -((s₀ + (k + 1) : ℕ) : ℤ) = -((s₀ + k : ℕ) : ℤ) - 1 by omega]
          exact eulerCycleSimpleZ_adj_crossNeg (by omega) hk
        · refine SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (hs₀_notK _ (by omega)) ?_
          rw [show -((s₀ + (k + 1) : ℕ) : ℤ) = -((s₀ + k : ℕ) : ℤ) - 1 by omega]
          exact eulerCycleSimpleZ_adj_neg (Bool.eq_false_iff.mpr hk)
    refine ((Finset.Icc (-(s₀ : ℤ)) (s₀ : ℤ)).finite_toSet).subset fun z hz ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    have hge : s₀ ≤ z.natAbs := by omega
    have hmemC : z ∈ (C₀ : Set ℤ) := by
      rcases le_or_gt 0 z with hz0 | hz0
      · have hz1 := hpos (z.natAbs - s₀)
        rwa [show ((s₀ + (z.natAbs - s₀) : ℕ) : ℤ) = z by omega] at hz1
      · have hz1 := hneg (z.natAbs - s₀)
        rwa [show -((s₀ + (z.natAbs - s₀) : ℕ) : ℤ) = z by omega] at hz1
    exact hz.2 (Set.mem_iUnion.mpr ⟨(), hmemC⟩)
  · have hG : (Graph.ofSimpleGraph (eulerCycleSimpleZ e)).Connected :=
      Graph.connected_iff_toSimpleGraph_connected.mpr
        ((SimpleGraph.Iso.connected_iff (Graph.toSimpleGraphOfSimpleGraphIso _)).mpr hconn)
    have hE : E(Graph.ofSimpleGraph (eulerCycleSimpleZ e)).Infinite :=
      hG.infinite_edgeSet_of_infinite_vertexSet (by simp [Set.infinite_univ])
    obtain ⟨hloc⟩ := locallyFinite_eulerCycleSimpleZ e
    have hlocG : ∀ x ∈ V(Graph.ofSimpleGraph (eulerCycleSimpleZ e)),
        ((Graph.ofSimpleGraph (eulerCycleSimpleZ e)).incidenceSet x).Finite := fun x _ ↦ by
      rw [Graph.incidenceSet_ofSimpleGraph]
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ (SimpleGraph.incidenceSetEquivNeighborSet
        (eulerCycleSimpleZ e) x).symm)
    have h1 := hG.one_le_edgeEndCount hE
    rw [Graph.edgeEndCount_eq_endCount_of_locallyFinite hlocG, Graph.endCount_def,
      SimpleGraph.Iso.endCount_eq (Graph.toSimpleGraphOfSimpleGraphIso _)] at h1
    exact h1

private lemma endCount_eulerCycleSimpleZ_of_notMem {e : ℕ}
    (hFin : e ∉ Computability.infiniteDomIndexSet) :
    (eulerCycleSimpleZ e).endCount = 2 := by
  classical
  obtain ⟨_⟩ := locallyFinite_eulerCycleSimpleZ e
  have _ : Fact (eulerCycleSimpleZ e).Preconnected := ⟨(connected_eulerCycleSimpleZ e).preconnected⟩
  have hfin : {s : ℕ | stageNewDom e s = true}.Finite := by
    by_contra hinf; exact hFin ((infinite_stageNewDom_iff e).mp hinf)
  obtain ⟨s₀, hs₀_ub⟩ := hfin.bddAbove
  have hs₀ : ∀ s > s₀, stageNewDom e s = false := fun s hs ↦
    Bool.eq_false_iff.mpr fun h ↦ by have := hs₀_ub h; omega
  let K₀ : Finset ℤ := Finset.Icc (-(s₀ : ℤ)) (s₀ : ℤ)
  let rP : (eulerCycleSimpleZ e).Ray :=
    ⟨fun n ↦ ((s₀ + 1 + n : ℕ) : ℤ),
      fun _ _ h ↦ by have := Int.ofNat.inj h; omega,
      fun n ↦ by
        dsimp only
        rw [show ((s₀ + 1 + (n + 1) : ℕ) : ℤ) = ((s₀ + 1 + n : ℕ) : ℤ) + 1 by omega]
        exact eulerCycleSimpleZ_adj_pos e (by omega)⟩
  let rN : (eulerCycleSimpleZ e).Ray :=
    ⟨fun n ↦ -((s₀ + 1 + n : ℕ) : ℤ),
      fun _ _ h ↦ by have := Int.ofNat.inj (neg_inj.mp h); omega,
      fun n ↦ by
        dsimp only
        rw [show -((s₀ + 1 + (n + 1) : ℕ) : ℤ) = -((s₀ + 1 + n : ℕ) : ℤ) - 1 by omega]
        exact eulerCycleSimpleZ_adj_neg (hs₀ (s₀ + 1 + n) (by omega))⟩
  refine endCount_eq_two_of_rays (eulerCycleSimpleZ e) K₀ rP rN ?_ ?_ fun n m ↦
    eulerCycleSimpleZ_not_adj_pos_neg hs₀
  · rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ ⟨m, hm⟩; dsimp [rP, rN] at hm; omega
  · ext z; simp only [Set.mem_compl_iff, Finset.mem_coe, K₀, Finset.mem_Icc, not_and_or, not_le,
      Set.mem_union, Set.mem_range, rP, rN]
    constructor
    · rintro (hlt | hgt)
      · exact .inr ⟨z.natAbs - (s₀ + 1), by omega⟩
      · exact .inl ⟨z.natAbs - (s₀ + 1), by omega⟩
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩) <;> omega

private lemma eulerOneMultZ_pos_sub_one (e : ℕ) (m : ℕ) :
    eulerOneMultZ e ((m + 1 : ℕ) : ℤ) (((m + 1 : ℕ) : ℤ) - 1) = 2 := by
  rw [eulerOneMultZ, eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega),
    eulerOneDirMultZ_eq_two (by omega) (by omega)]

private lemma eulerOneMultZ_pos_add_one (e : ℕ) (m : ℕ) :
    eulerOneMultZ e ((m + 1 : ℕ) : ℤ) (((m + 1 : ℕ) : ℤ) + 1) = 2 := by
  rw [eulerOneMultZ, eulerOneDirMultZ_eq_two (by omega) rfl,
    eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega)]

private lemma eulerOneMultZ_pos_neg (e : ℕ) (m : ℕ) :
    eulerOneMultZ e ((m + 1 : ℕ) : ℤ) (-((m + 1 : ℕ) : ℤ)) =
      if stageNewDom e (m + 1) = true then 1 else 0 := by
  rw [eulerOneMultZ, eulerOneDirMultZ_eq_selfNeg (by omega) rfl, Int.toNat_natCast,
    eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega), add_zero]

private lemma eulerOneMultZ_pos_neg_sub (e : ℕ) (m : ℕ) :
    eulerOneMultZ e ((m + 1 : ℕ) : ℤ) (-((m + 1 : ℕ) : ℤ) - 1) =
      if stageNewDom e (m + 1) = true then 1 else 0 := by
  rw [eulerOneMultZ, eulerOneDirMultZ_eq_crossNeg (by omega) rfl, Int.toNat_natCast,
    eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega), add_zero]

private lemma eulerOneMultZ_neg_sub_one (e : ℕ) (m : ℕ) :
    eulerOneMultZ e (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) - 1) =
      if stageNewDom e (m + 1) = false then 1 else 0 := by
  rw [eulerOneMultZ, eulerOneDirMultZ_eq_neg (by omega) rfl, neg_neg, Int.toNat_natCast,
    eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega), add_zero]

private lemma eulerOneMultZ_neg_neg (e : ℕ) (m : ℕ) :
    eulerOneMultZ e (-((m + 1 : ℕ) : ℤ)) (- -((m + 1 : ℕ) : ℤ)) =
      if stageNewDom e (m + 1) = true then 1 else 0 := by
  rw [neg_neg, eulerOneMultZ_symm]; exact eulerOneMultZ_pos_neg e m

private lemma eulerOneMultZ_neg_succ_add_one (e : ℕ) (k : ℕ) :
    eulerOneMultZ e (-((k + 1 + 1 : ℕ) : ℤ)) (-((k + 1 + 1 : ℕ) : ℤ) + 1) =
      if stageNewDom e (k + 1) = false then 1 else 0 := by
  rw [eulerOneMultZ, eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega),
    eulerOneDirMultZ_eq_neg (by omega) (by omega), zero_add]
  have heq : (-(-((k + 1 + 1 : ℕ) : ℤ) + 1)).toNat = k + 1 := by omega
  rw [heq]

private lemma eulerOneMultZ_neg_succ_cross (e : ℕ) (k : ℕ) :
    eulerOneMultZ e (-((k + 1 + 1 : ℕ) : ℤ)) (- -((k + 1 + 1 : ℕ) : ℤ) - 1) =
      if stageNewDom e (k + 1) = true then 1 else 0 := by
  have heq1 : - -((k + 1 + 1 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
  have heq2 : -((k + 1 + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) - 1 := by omega
  rw [heq1, heq2, eulerOneMultZ_symm]; exact eulerOneMultZ_pos_neg_sub e k

private def eulerOneCycleMultiZ (e : ℕ) : NatMultiGraph where
  verts := Set.univ
  mult u v := eulerOneMultZ e (ofNat ℤ u) (ofNat ℤ v)
  mult_symm _ _ := eulerOneMultZ_symm e _ _
  mem_of_mult_pos _ := ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- Uniformly highly computable sequence of multigraphs with `≤ 2` ends and unique odd-degree
vertex `encode (0 : ℤ)` whose one-way Eulerianity reduces `Computability.infiniteDomIndexSet`. -/
def eulerOneCycleMulti (e : ℕ) : NatMultiGraph := eulerOneCycleMultiZ e

@[simp] theorem eulerOneCycleMulti_verts (e : ℕ) : (eulerOneCycleMulti e).verts = Set.univ := by
  rfl

private lemma eulerOneCycleMulti_mult_self (e v : ℕ) : (eulerOneCycleMulti e).mult v v = 0 :=
  eulerOneMultZ_self e (ofNat ℤ v)

private lemma eulerOneCycleMulti_degree_formula (e : ℕ) (z : ℤ) :
    (eulerOneCycleMulti e).toGraph.degree (encode z) =
      if z = 0 then 3
      else if 0 < z then (if stageNewDom e z.toNat then 6 else 4)
      else 2 := by
  let S : Finset ℕ := ({z - 1, z + 1, -z, -z - 1} : Finset ℤ).image encode
  have hcov : ∀ w, 0 < (eulerOneCycleMulti e).mult (encode z) w → w ∈ S := fun w hw ↦ by
    change 0 < eulerOneMultZ e (ofNat ℤ (encode z)) (ofNat ℤ w) at hw
    rw [ofNat_encode] at hw
    exact Finset.mem_image.mpr ⟨ofNat ℤ w, eulerOneMultZ_pos_mem_cands hw, encode_ofNat w⟩
  rw [multigraph_degree_eq_sum_finset _ (eulerOneCycleMulti_mult_self e) (encode z) S hcov,
    Finset.sum_image (fun _ _ _ _ h ↦ encode_injective h)]
  have hsimp : ∀ y : ℤ, (eulerOneCycleMulti e).mult (encode z) (encode y) = eulerOneMultZ e z y :=
    fun y ↦ by
      change eulerOneMultZ e (ofNat ℤ (encode z)) (ofNat ℤ (encode y)) = _
      rw [ofNat_encode, ofNat_encode]
  simp_rw [hsimp]
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]
    cases n with
    | zero =>
      rw [Nat.cast_zero]
      have hset : ({(0 : ℤ) - 1, 0 + 1, -0, -0 - 1} : Finset ℤ) = {-1, 1, 0} := by decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have h0m1 : eulerOneMultZ e 0 (-1) = 1 := by
        rw [eulerOneMultZ, eulerOneDirMultZ_eq_neg le_rfl (by omega),
          eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega)]
        simp
      have h01 : eulerOneMultZ e 0 1 = 2 := by
        rw [eulerOneMultZ, eulerOneDirMultZ_eq_two le_rfl (by omega),
          eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega)]
      rw [h0m1, h01, eulerOneMultZ_self]; rfl
    | succ m =>
      have hne1 : ((m + 1 : ℕ) : ℤ) - 1 ∉ ({((m + 1 : ℕ) : ℤ) + 1, -((m + 1 : ℕ) : ℤ),
          -((m + 1 : ℕ) : ℤ) - 1} : Finset ℤ) := by simp; omega
      have hne2 : ((m + 1 : ℕ) : ℤ) + 1 ∉ ({-((m + 1 : ℕ) : ℤ),
          -((m + 1 : ℕ) : ℤ) - 1} : Finset ℤ) := by simp; omega
      have hne3 : -((m + 1 : ℕ) : ℤ) ≠ -((m + 1 : ℕ) : ℤ) - 1 := by omega
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3,
        eulerOneMultZ_pos_sub_one, eulerOneMultZ_pos_add_one,
        eulerOneMultZ_pos_neg, eulerOneMultZ_pos_neg_sub]
      have hnz : (((m + 1 : ℕ) : ℤ) ≠ 0) := by omega
      have hgt : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
      simp only [hnz, hgt, ↓reduceIte, Int.toNat_natCast]
      by_cases hst : stageNewDom e (m + 1) = true <;> simp [hst]
  | negSucc m =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one]
    have hnz : -((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hng : ¬ (0 : ℤ) < -((m + 1 : ℕ) : ℤ) := by omega
    simp only [hnz, hng, ↓reduceIte]
    cases m with
    | zero =>
      have hset : ({-((0 + 1 : ℕ) : ℤ) - 1, -((0 + 1 : ℕ) : ℤ) + 1, - -((0 + 1 : ℕ) : ℤ),
          - -((0 + 1 : ℕ) : ℤ) - 1} : Finset ℤ) = {-2, 0, 1} := by decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hm1 : eulerOneMultZ e (-((0 + 1 : ℕ) : ℤ)) (-2) =
          if stageNewDom e 1 = false then 1 else 0 := by
        simpa using eulerOneMultZ_neg_sub_one e 0
      have hm0 : eulerOneMultZ e (-((0 + 1 : ℕ) : ℤ)) 0 = 1 := by
        rw [eulerOneMultZ, eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega),
          eulerOneDirMultZ_eq_neg le_rfl (by omega)]; simp
      have hm2 : eulerOneMultZ e (-((0 + 1 : ℕ) : ℤ)) 1 =
          if stageNewDom e 1 = true then 1 else 0 := by
        simpa using eulerOneMultZ_neg_neg e 0
      rw [hm1, hm0, hm2]
      cases stageNewDom e 1 <;> rfl
    | succ k =>
      have hne1 : -((k + 1 + 1 : ℕ) : ℤ) - 1 ∉ ({-((k + 1 + 1 : ℕ) : ℤ) + 1,
          - -((k + 1 + 1 : ℕ) : ℤ), - -((k + 1 + 1 : ℕ) : ℤ) - 1} : Finset ℤ) := by simp; omega
      have hne2 : -((k + 1 + 1 : ℕ) : ℤ) + 1 ∉ ({- -((k + 1 + 1 : ℕ) : ℤ),
          - -((k + 1 + 1 : ℕ) : ℤ) - 1} : Finset ℤ) := by simp; omega
      have hne3 : - -((k + 1 + 1 : ℕ) : ℤ) ≠ - -((k + 1 + 1 : ℕ) : ℤ) - 1 := by omega
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3,
        eulerOneMultZ_neg_sub_one, eulerOneMultZ_neg_succ_add_one,
        eulerOneMultZ_neg_neg, eulerOneMultZ_neg_succ_cross]
      cases stageNewDom e (k + 1 + 1) <;> cases stageNewDom e (k + 1) <;> rfl

/-- `(eulerOneCycleMulti e)_{e \in \mathbb{N}}` is uniformly highly computable. -/
theorem isUniformlyHighlyComputableMulti_eulerOneCycleMulti :
    IsUniformlyHighlyComputableMulti eulerOneCycleMulti := by
  refine (isUniformlyHighlyComputableMulti_def _).mpr ⟨?_, ?_, ?_, fun e v _ ↦ ?_⟩
  · exact ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true,
      funext fun _ ↦ by simp [eulerOneCycleMulti_verts]⟩
  · exact (primrec_eulerOneMultZ.comp (Primrec.fst.pair
      (((Primrec.ofNat ℤ).comp (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.ofNat ℤ).comp (Primrec.snd.comp Primrec.snd))))).to_comp
  · let hZ : Primrec fun p : ℕ × ℕ ↦ ofNat ℤ p.2 := (Primrec.ofNat ℤ).comp Primrec.snd
    let hs := primrec_stageNewDom.comp (Primrec.fst.pair (primrec_int_toNat.comp hZ))
    have hdegP : Primrec fun p : ℕ × ℕ ↦
        if ofNat ℤ p.2 = 0 then 3
        else if 0 < ofNat ℤ p.2 then (if stageNewDom p.1 (ofNat ℤ p.2).toNat then 6 else 4)
        else 2 :=
      Primrec.ite (Primrec.eq.comp hZ (Primrec.const 0)) (Primrec.const 3)
        (Primrec.ite
          ((Primrec.eq.comp (primrec_int_le_bool.comp (Primrec.const 1) hZ)
            (Primrec.const true)).of_eq fun _ ↦ by simp; omega)
          (Primrec.ite (Primrec.eq.comp hs (Primrec.const true))
            (Primrec.const 6) (Primrec.const 4))
          (Primrec.const 2))
    exact hdegP.to_comp.of_eq fun ⟨e, v⟩ ↦ by
      have h := eulerOneCycleMulti_degree_formula e (ofNat ℤ v)
      rw [encode_ofNat] at h
      exact h.symm
  · let z := ofNat ℤ v
    refine multigraph_incidenceSet_finite_of_finset _ v
      (({z - 1, z + 1, -z, -z - 1} : Finset ℤ).image encode) fun w hw ↦ ?_
    change 0 < eulerOneMultZ e z (ofNat ℤ w) at hw
    exact Finset.mem_image.mpr ⟨ofNat ℤ w, eulerOneMultZ_pos_mem_cands hw, encode_ofNat w⟩

/-- Every `eulerOneCycleMulti e` is connected. -/
theorem connected_eulerOneCycleMulti (e : ℕ) : (eulerOneCycleMulti e).toGraph.Connected :=
  multigraph_connected_of_iso (H := eulerCycleSimpleZ e) (eulerOneCycleMulti_verts e)
    (eulerOneCycleMulti_mult_self e) (Denumerable.eqv ℤ).symm (fun _ _ ↦ Iff.rfl)
    (connected_eulerCycleSimpleZ e)

/-- `(eulerOneCycleMulti e).ends = 1` iff `e ∈ Computability.infiniteDomIndexSet`, and
`(eulerOneCycleMulti e).ends = 2` otherwise. -/
theorem ends_eulerOneCycleMulti_eq (e : ℕ) :
    (e ∈ Computability.infiniteDomIndexSet → (eulerOneCycleMulti e).ends = 1) ∧
    (e ∉ Computability.infiniteDomIndexSet → (eulerOneCycleMulti e).ends = 2) := by
  have hloc := ((isUniformlyHighlyComputableMulti_def _).mp
    isUniformlyHighlyComputableMulti_eulerOneCycleMulti).2.2.2 e
  rw [multigraph_ends_of_iso (H := eulerCycleSimpleZ e) (eulerOneCycleMulti_verts e)
    (eulerOneCycleMulti_mult_self e) hloc (Denumerable.eqv ℤ).symm (fun _ _ ↦ Iff.rfl)]
  exact ⟨endCount_eulerCycleSimpleZ_of_mem, endCount_eulerCycleSimpleZ_of_notMem⟩

/-- Every `eulerOneCycleMulti e` has `1` or `2` ends (hence at most `2` ends). -/
theorem ends_eulerOneCycleMulti_eq_one_or_two (e : ℕ) :
    (eulerOneCycleMulti e).ends = 1 ∨ (eulerOneCycleMulti e).ends = 2 := by
  classical
  by_cases h : e ∈ Computability.infiniteDomIndexSet
  · exact .inl ((ends_eulerOneCycleMulti_eq e).1 h)
  · exact .inr ((ends_eulerOneCycleMulti_eq e).2 h)

/-- Every `eulerOneCycleMulti e` has at most `2` ends. -/
theorem ends_eulerOneCycleMulti_le_two (e : ℕ) : (eulerOneCycleMulti e).ends ≤ 2 := by
  rcases ends_eulerOneCycleMulti_eq_one_or_two e with h | h
  · rw [h]; decide
  · rw [h]

/-- `encode (0 : ℤ)` is the unique vertex of odd degree in `eulerOneCycleMulti e`. -/
theorem unique_odd_degree_eulerOneCycleMulti (e : ℕ) :
    ∃! v, v ∈ V((eulerOneCycleMulti e).toGraph) ∧
      Odd ((eulerOneCycleMulti e).toGraph.degree v) := by
  refine ⟨encode (0 : ℤ), ⟨(eulerOneCycleMulti e).vertexSet_toGraph ▸ Set.mem_univ _, ?_⟩,
    fun v ⟨_, hodd⟩ ↦ ?_⟩
  · rw [eulerOneCycleMulti_degree_formula]; exact ⟨1, rfl⟩
  · have hv := eulerOneCycleMulti_degree_formula e (ofNat ℤ v)
    rw [encode_ofNat] at hv
    rw [hv] at hodd
    by_cases hz : ofNat ℤ v = 0
    · rw [← encode_ofNat (α := ℤ) v, hz]
    · simp only [hz, ↓reduceIte] at hodd
      split_ifs at hodd <;> rcases hodd with ⟨k, hk⟩ <;> omega

/-- `eulerOneCycleMulti e` admits a one-way Eulerian trail iff `e ∈ infiniteDomIndexSet`. -/
theorem hasOneWayEulerianTrail_eulerOneCycleMulti_iff (e : ℕ) :
    (eulerOneCycleMulti e).toGraph.HasOneWayEulerianTrail ↔
      e ∈ Computability.infiniteDomIndexSet := by
  have hloc := ((isUniformlyHighlyComputableMulti_def _).mp
    isUniformlyHighlyComputableMulti_eulerOneCycleMulti).2.2.2 e
  rw [Graph.hasOneWayEulerianTrail_iff_of_locallyFinite (connected_eulerOneCycleMulti e) hloc]
  refine ⟨fun ⟨_, h1, _⟩ ↦ by_contra fun hnot ↦ ?_, fun hmem ↦
    ⟨Set.to_countable _,
      NatMultiGraph.ends_def (eulerOneCycleMulti e) ▸ (ends_eulerOneCycleMulti_eq e).1 hmem,
      unique_odd_degree_eulerOneCycleMulti e⟩⟩
  have h2 := (ends_eulerOneCycleMulti_eq e).2 hnot
  rw [NatMultiGraph.ends_def, h1] at h2; norm_num at h2

/-- **Theorem 5.1 (one-way, uniform code predicate)**: deciding one-way infinite Eulerian trails
on `NatMultiGraphCode` is `Π₂⁰`-many-one complete. -/
theorem isPiManyOneComplete_oneWayEulerianMultiUniform :
    Computability.IsPiManyOneComplete ∅ 2 oneWayEulerianMultiUniformPred := by
  obtain ⟨code, hcode, hreal⟩ :=
    isUniformlyHighlyComputableMulti_eulerOneCycleMulti.exists_computable_multiCode
  refine Computability.isPiManyOneComplete_infiniteDomIndexSet.of_manyOneReducible
    isPi_empty_two_oneWayEulerianMultiUniform ⟨code, hcode, fun e ↦ ?_⟩
  have hinf : E((eulerOneCycleMulti e).toGraph).Infinite :=
    (connected_eulerOneCycleMulti e).infinite_edgeSet_of_infinite_vertexSet
      ((eulerOneCycleMulti e).vertexSet_toGraph ▸ Set.infinite_univ)
  rw [oneWayEulerianMultiUniformPred_iff (hreal e) (connected_eulerOneCycleMulti e) hinf,
    hasOneWayEulerianTrail_eulerOneCycleMulti_iff]

/-- **Theorem 5.1 (one-way, index set with `≤ 2` ends)**: the one-way Eulerian index set of
`(eulerOneCycleMulti e)` (all having `≤ 2` ends) is `Π₂⁰`-many-one complete. -/
theorem isPiManyOneComplete_eulerOneCycleMulti :
    Computability.IsPiManyOneComplete ∅ 2
      (fun e ↦ (eulerOneCycleMulti e).toGraph.HasOneWayEulerianTrail) := by
  refine (Computability.isPiManyOneComplete_congr_manyOneEquiv ?_).mp
    Computability.isPiManyOneComplete_infiniteDomIndexSet
  exact ⟨⟨id, Computable.id, fun e ↦ (hasOneWayEulerianTrail_eulerOneCycleMulti_iff e).symm⟩,
    ⟨id, Computable.id, hasOneWayEulerianTrail_eulerOneCycleMulti_iff⟩⟩

/-! #### Two-way lower bound (`eulerTwoCycleMulti`) -/

private def eulerTwoMultZ (e : ℕ) (x y : ℤ) : ℕ :=
  if 0 < eulerOneMultZ e x y then 2 else 0

private lemma eulerTwoMultZ_symm (e : ℕ) (x y : ℤ) :
    eulerTwoMultZ e x y = eulerTwoMultZ e y x := by
  simp [eulerTwoMultZ, eulerOneMultZ_symm]

private lemma eulerTwoMultZ_self (e : ℕ) (x : ℤ) : eulerTwoMultZ e x x = 0 := by
  simp [eulerTwoMultZ, eulerOneMultZ_self]

private lemma eulerTwoMultZ_pos_iff (e : ℕ) (x y : ℤ) :
    0 < eulerTwoMultZ e x y ↔ 0 < eulerOneMultZ e x y := by
  by_cases h : 0 < eulerOneMultZ e x y <;> simp [eulerTwoMultZ, h]

/-- Uniformly highly computable sequence of all-even multigraphs with `≤ 2` ends obtained by
duplicating every edge of the cycle-ray graph on `ℤ`. -/
def eulerTwoCycleMulti (e : ℕ) : NatMultiGraph where
  verts := Set.univ
  mult u v := eulerTwoMultZ e (ofNat ℤ u) (ofNat ℤ v)
  mult_symm _ _ := eulerTwoMultZ_symm e _ _
  mem_of_mult_pos _ := ⟨Set.mem_univ _, Set.mem_univ _⟩

@[simp] theorem eulerTwoCycleMulti_verts (e : ℕ) : (eulerTwoCycleMulti e).verts = Set.univ := by
  rfl

private lemma eulerTwoCycleMulti_mult_self (e v : ℕ) : (eulerTwoCycleMulti e).mult v v = 0 :=
  eulerTwoMultZ_self e (ofNat ℤ v)

private lemma eulerTwoCycleMulti_degree_formula (e : ℕ) (z : ℤ) :
    (eulerTwoCycleMulti e).toGraph.degree (encode z) =
      if 0 < z ∧ stageNewDom e z.toNat = true then 8 else 4 := by
  let S : Finset ℕ := ({z - 1, z + 1, -z, -z - 1} : Finset ℤ).image encode
  have hcov : ∀ w, 0 < (eulerTwoCycleMulti e).mult (encode z) w → w ∈ S := fun w hw ↦ by
    change 0 < eulerTwoMultZ e (ofNat ℤ (encode z)) (ofNat ℤ w) at hw
    rw [ofNat_encode, eulerTwoMultZ_pos_iff] at hw
    exact Finset.mem_image.mpr ⟨ofNat ℤ w, eulerOneMultZ_pos_mem_cands hw, encode_ofNat w⟩
  rw [multigraph_degree_eq_sum_finset _ (eulerTwoCycleMulti_mult_self e) (encode z) S hcov,
    Finset.sum_image (fun _ _ _ _ h ↦ encode_injective h)]
  have hsimp : ∀ y : ℤ, (eulerTwoCycleMulti e).mult (encode z) (encode y) = eulerTwoMultZ e z y :=
    fun y ↦ by
      change eulerTwoMultZ e (ofNat ℤ (encode z)) (ofNat ℤ (encode y)) = _
      rw [ofNat_encode, ofNat_encode]
  simp_rw [hsimp]
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]
    cases n with
    | zero =>
      rw [Nat.cast_zero]
      have hset : ({(0 : ℤ) - 1, 0 + 1, -0, -0 - 1} : Finset ℤ) = {-1, 1, 0} := by decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have h0m1 : eulerOneMultZ e 0 (-1) = 1 := by
        rw [eulerOneMultZ, eulerOneDirMultZ_eq_neg le_rfl (by omega),
          eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega)]; simp
      have h01 : eulerOneMultZ e 0 1 = 2 := by
        rw [eulerOneMultZ, eulerOneDirMultZ_eq_two le_rfl (by omega),
          eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega)]
      simp [eulerTwoMultZ, h0m1, h01, eulerOneMultZ_self]
    | succ m =>
      have hne1 : ((m + 1 : ℕ) : ℤ) - 1 ∉ ({((m + 1 : ℕ) : ℤ) + 1, -((m + 1 : ℕ) : ℤ),
          -((m + 1 : ℕ) : ℤ) - 1} : Finset ℤ) := by simp; omega
      have hne2 : ((m + 1 : ℕ) : ℤ) + 1 ∉ ({-((m + 1 : ℕ) : ℤ),
          -((m + 1 : ℕ) : ℤ) - 1} : Finset ℤ) := by simp; omega
      have hne3 : -((m + 1 : ℕ) : ℤ) ≠ -((m + 1 : ℕ) : ℤ) - 1 := by omega
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
      have hgt : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
      simp only [eulerTwoMultZ, eulerOneMultZ_pos_sub_one, eulerOneMultZ_pos_add_one,
        eulerOneMultZ_pos_neg, eulerOneMultZ_pos_neg_sub, Int.toNat_natCast, hgt, true_and]
      cases stageNewDom e (m + 1) <;> rfl
  | negSucc m =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one]
    have hng : ¬ (0 : ℤ) < -((m + 1 : ℕ) : ℤ) := by omega
    simp only [hng, false_and, ↓reduceIte]
    cases m with
    | zero =>
      have hset : ({-((0 + 1 : ℕ) : ℤ) - 1, -((0 + 1 : ℕ) : ℤ) + 1, - -((0 + 1 : ℕ) : ℤ),
          - -((0 + 1 : ℕ) : ℤ) - 1} : Finset ℤ) = {-2, 0, 1} := by decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hm1 : eulerOneMultZ e (-((0 + 1 : ℕ) : ℤ)) (-2) =
          if stageNewDom e 1 = false then 1 else 0 := by
        simpa using eulerOneMultZ_neg_sub_one e 0
      have hm0 : eulerOneMultZ e (-((0 + 1 : ℕ) : ℤ)) 0 = 1 := by
        rw [eulerOneMultZ, eulerOneDirMultZ_eq_zero (by omega) (by omega) (by omega) (by omega),
          eulerOneDirMultZ_eq_neg le_rfl (by omega)]; simp
      have hm2 : eulerOneMultZ e (-((0 + 1 : ℕ) : ℤ)) 1 =
          if stageNewDom e 1 = true then 1 else 0 := by
        simpa using eulerOneMultZ_neg_neg e 0
      simp only [eulerTwoMultZ, hm1, hm0, hm2]
      cases stageNewDom e 1 <;> rfl
    | succ k =>
      have hne1 : -((k + 1 + 1 : ℕ) : ℤ) - 1 ∉ ({-((k + 1 + 1 : ℕ) : ℤ) + 1,
          - -((k + 1 + 1 : ℕ) : ℤ), - -((k + 1 + 1 : ℕ) : ℤ) - 1} : Finset ℤ) := by simp; omega
      have hne2 : -((k + 1 + 1 : ℕ) : ℤ) + 1 ∉ ({- -((k + 1 + 1 : ℕ) : ℤ),
          - -((k + 1 + 1 : ℕ) : ℤ) - 1} : Finset ℤ) := by simp; omega
      have hne3 : - -((k + 1 + 1 : ℕ) : ℤ) ≠ - -((k + 1 + 1 : ℕ) : ℤ) - 1 := by omega
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
      simp only [eulerTwoMultZ, eulerOneMultZ_neg_sub_one, eulerOneMultZ_neg_succ_add_one,
        eulerOneMultZ_neg_neg, eulerOneMultZ_neg_succ_cross]
      cases stageNewDom e (k + 1 + 1) <;> cases stageNewDom e (k + 1) <;> rfl

/-- `(eulerTwoCycleMulti e)_{e \in \mathbb{N}}` is uniformly highly computable. -/
theorem isUniformlyHighlyComputableMulti_eulerTwoCycleMulti :
    IsUniformlyHighlyComputableMulti eulerTwoCycleMulti := by
  refine (isUniformlyHighlyComputableMulti_def _).mpr ⟨?_, ?_, ?_, fun e v _ ↦ ?_⟩
  · exact ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true,
      funext fun _ ↦ by simp [eulerTwoCycleMulti_verts]⟩
  · have hm : Primrec fun p : ℕ × ℤ × ℤ ↦ eulerTwoMultZ p.1 p.2.1 p.2.2 :=
      Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) primrec_eulerOneMultZ)
        (Primrec.const 2) (Primrec.const 0)
    exact (hm.comp (Primrec.fst.pair
      (((Primrec.ofNat ℤ).comp (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.ofNat ℤ).comp (Primrec.snd.comp Primrec.snd))))).to_comp
  · let hZ : Primrec fun p : ℕ × ℕ ↦ ofNat ℤ p.2 := (Primrec.ofNat ℤ).comp Primrec.snd
    let hs := primrec_stageNewDom.comp (Primrec.fst.pair (primrec_int_toNat.comp hZ))
    have hdegP : Primrec fun p : ℕ × ℕ ↦
        if 0 < ofNat ℤ p.2 ∧ stageNewDom p.1 (ofNat ℤ p.2).toNat = true then 8 else 4 :=
      Primrec.ite
        (((Primrec.eq.comp (primrec_int_le_bool.comp (Primrec.const 1) hZ)
          (Primrec.const true)).and (Primrec.eq.comp hs (Primrec.const true))).of_eq
          fun _ ↦ by simp; omega)
        (Primrec.const 8) (Primrec.const 4)
    exact hdegP.to_comp.of_eq fun ⟨e, v⟩ ↦ by
      have h := eulerTwoCycleMulti_degree_formula e (ofNat ℤ v)
      rw [encode_ofNat] at h
      exact h.symm
  · let z := ofNat ℤ v
    refine multigraph_incidenceSet_finite_of_finset _ v
      (({z - 1, z + 1, -z, -z - 1} : Finset ℤ).image encode) fun w hw ↦ ?_
    change 0 < eulerTwoMultZ e z (ofNat ℤ w) at hw
    rw [eulerTwoMultZ_pos_iff] at hw
    exact Finset.mem_image.mpr ⟨ofNat ℤ w, eulerOneMultZ_pos_mem_cands hw, encode_ofNat w⟩

/-- Every `eulerTwoCycleMulti e` is connected. -/
theorem connected_eulerTwoCycleMulti (e : ℕ) : (eulerTwoCycleMulti e).toGraph.Connected :=
  multigraph_connected_of_iso (H := eulerCycleSimpleZ e) (eulerTwoCycleMulti_verts e)
    (eulerTwoCycleMulti_mult_self e) (Denumerable.eqv ℤ).symm
    (fun u v ↦ eulerTwoMultZ_pos_iff e (ofNat ℤ u) (ofNat ℤ v))
    (connected_eulerCycleSimpleZ e)

/-- Every vertex of `eulerTwoCycleMulti e` has even degree. -/
theorem isEven_eulerTwoCycleMulti (e : ℕ) : (eulerTwoCycleMulti e).toGraph.IsEven := by
  have hloc := ((isUniformlyHighlyComputableMulti_def _).mp
    isUniformlyHighlyComputableMulti_eulerTwoCycleMulti).2.2.2 e
  rw [Graph.isEven_def]
  intro v hv
  refine ⟨hloc v hv, ?_⟩
  have h := eulerTwoCycleMulti_degree_formula e (ofNat ℤ v)
  rw [encode_ofNat] at h
  rw [h]; split_ifs
  · exact ⟨4, rfl⟩
  · exact ⟨2, rfl⟩

/-- `(eulerTwoCycleMulti e).ends = 1` iff `e ∈ Computability.infiniteDomIndexSet`, and `2`
otherwise. -/
theorem ends_eulerTwoCycleMulti_eq (e : ℕ) :
    (e ∈ Computability.infiniteDomIndexSet → (eulerTwoCycleMulti e).ends = 1) ∧
    (e ∉ Computability.infiniteDomIndexSet → (eulerTwoCycleMulti e).ends = 2) := by
  have hloc := ((isUniformlyHighlyComputableMulti_def _).mp
    isUniformlyHighlyComputableMulti_eulerTwoCycleMulti).2.2.2 e
  rw [multigraph_ends_of_iso (H := eulerCycleSimpleZ e) (eulerTwoCycleMulti_verts e)
    (eulerTwoCycleMulti_mult_self e) hloc (Denumerable.eqv ℤ).symm
    (fun u v ↦ eulerTwoMultZ_pos_iff e (ofNat ℤ u) (ofNat ℤ v))]
  exact ⟨endCount_eulerCycleSimpleZ_of_mem, endCount_eulerCycleSimpleZ_of_notMem⟩

/-- Every `eulerTwoCycleMulti e` has at most `2` ends. -/
theorem ends_eulerTwoCycleMulti_le_two (e : ℕ) : (eulerTwoCycleMulti e).ends ≤ 2 := by
  classical
  by_cases h : e ∈ Computability.infiniteDomIndexSet
  · rw [(ends_eulerTwoCycleMulti_eq e).1 h]; decide
  · rw [(ends_eulerTwoCycleMulti_eq e).2 h]

private lemma not_hasTwoWayEulerianTrail_eulerTwoCycleMulti_of_notMem {e : ℕ}
    (hFin : e ∉ Computability.infiniteDomIndexSet) :
    ¬ (eulerTwoCycleMulti e).toGraph.HasTwoWayEulerianTrail := by
  have hloc := ((isUniformlyHighlyComputableMulti_def _).mp
    isUniformlyHighlyComputableMulti_eulerTwoCycleMulti).2.2.2 e
  have hfin : {s : ℕ | stageNewDom e s = true}.Finite := by
    by_contra hinf; exact hFin ((infinite_stageNewDom_iff e).mp hinf)
  obtain ⟨s₀, hs₀_ub⟩ := hfin.bddAbove
  have hs₀ : ∀ s > s₀, stageNewDom e s = false := fun s hs ↦
    Bool.eq_false_iff.mpr fun h ↦ by have := hs₀_ub h; omega
  let u₀ : ℕ := encode (s₀ : ℤ)
  let u₁ : ℕ := encode ((s₀ + 1 : ℕ) : ℤ)
  let e₀ : MultiEdge := (s(u₀, u₁), 0)
  let e₁ : MultiEdge := (s(u₀, u₁), 1)
  let F : Set MultiEdge := {e₀, e₁}
  have hm01 : (eulerTwoCycleMulti e).mult u₀ u₁ = 2 := by
    change eulerTwoMultZ e (ofNat ℤ (encode (s₀ : ℤ))) (ofNat ℤ (encode ((s₀ + 1 : ℕ) : ℤ))) = 2
    rw [ofNat_encode, ofNat_encode]
    have hpos : 0 < eulerOneMultZ e (s₀ : ℤ) ((s₀ + 1 : ℕ) : ℤ) := by
      have h := eulerCycleSimpleZ_adj_pos e (z := (s₀ : ℤ)) (by omega)
      change 0 < eulerOneMultZ e (s₀ : ℤ) ((s₀ : ℤ) + 1) at h
      simpa [Nat.cast_add] using h
    simp only [eulerTwoMultZ, hpos, ↓reduceIte]
  have hFsub : F ⊆ E((eulerTwoCycleMulti e).toGraph) := by
    rintro x (rfl | rfl)
    · exact (NatMultiGraph.mem_edgeSet_toGraph _).mpr (by omega)
    · exact (NatMultiGraph.mem_edgeSet_toGraph _).mpr (by omega)
  have hFfin : F.Finite := Set.toFinite F
  have hFeven : ((eulerTwoCycleMulti e).toGraph.edgeInduce F).IsEven := by
    have _ : ((eulerTwoCycleMulti e).toGraph.edgeInduce F).Loopless :=
      ⟨fun v x hx ↦ by
        have hG := (Graph.edgeInduce_isLink ..).mp hx
        have hlt := ((NatMultiGraph.toGraph_isLink _).mp hG.2).2
        rw [eulerTwoCycleMulti_mult_self] at hlt; omega⟩
    rw [Graph.isEven_def]
    intro v _
    have hinc_sub : ((eulerTwoCycleMulti e).toGraph.edgeInduce F).incidenceSet v ⊆ F :=
      fun x hx ↦ ((Graph.edgeInduce_inc ..).mp
        ((((eulerTwoCycleMulti e).toGraph.edgeInduce F).mem_incidenceSet v x).mp hx)).2
    have hinc_fin : (((eulerTwoCycleMulti e).toGraph.edgeInduce F).incidenceSet v).Finite :=
      hFfin.subset hinc_sub
    refine ⟨hinc_fin, ?_⟩
    rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
    by_cases hv : v = u₀ ∨ v = u₁
    · have hinc_eq : ((eulerTwoCycleMulti e).toGraph.edgeInduce F).incidenceSet v = F := by
        refine Set.Subset.antisymm hinc_sub ?_
        rintro x (rfl | rfl)
        · rw [Graph.mem_incidenceSet, Graph.edgeInduce_inc]
          refine ⟨?_, Set.mem_insert _ _⟩
          rcases hv with rfl | rfl
          · exact ⟨u₁, (NatMultiGraph.toGraph_isLink _).mpr ⟨rfl, by dsimp [e₀]; omega⟩⟩
          · exact ⟨u₀, (NatMultiGraph.toGraph_isLink _).mpr ⟨Sym2.eq_swap, by
              dsimp [e₀]; rw [(eulerTwoCycleMulti e).mult_symm]; omega⟩⟩
        · rw [Graph.mem_incidenceSet, Graph.edgeInduce_inc]
          refine ⟨?_, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
          rcases hv with rfl | rfl
          · exact ⟨u₁, (NatMultiGraph.toGraph_isLink _).mpr ⟨rfl, by dsimp [e₁]; omega⟩⟩
          · exact ⟨u₀, (NatMultiGraph.toGraph_isLink _).mpr ⟨Sym2.eq_swap, by
              dsimp [e₁]; rw [(eulerTwoCycleMulti e).mult_symm]; omega⟩⟩
      rw [hinc_eq, Set.ncard_pair (fun h ↦ by have h2 := congrArg Prod.snd h; simp [e₀, e₁] at h2)]
      exact ⟨1, rfl⟩
    · have hinc_eq : ((eulerTwoCycleMulti e).toGraph.edgeInduce F).incidenceSet v = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
        have hmem := hinc_sub hx
        have hincG := ((Graph.edgeInduce_inc ..).mp
          ((((eulerTwoCycleMulti e).toGraph.edgeInduce F).mem_incidenceSet v x).mp hx)).1
        obtain ⟨w, hw⟩ := hincG
        have h1 := ((NatMultiGraph.toGraph_isLink _).mp hw).1
        rcases hmem with rfl | rfl <;>
          (rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hv (by tauto))
      rw [hinc_eq, Set.ncard_empty]; exact ⟨0, rfl⟩
  let H := (eulerTwoCycleMulti e).toGraph.deleteEdges F
  have hnoCross : ∀ x y : ℕ, H.Adj x y →
      (((s₀ : ℤ) + 1 ≤ ofNat ℤ x) ↔ ((s₀ : ℤ) + 1 ≤ ofNat ℤ y)) := by
    intro x y ⟨f, hf⟩
    obtain ⟨hlink, hnotF⟩ := (Graph.deleteEdges_isLink ..).mp hf
    obtain ⟨hf1, hf2⟩ := (NatMultiGraph.toGraph_isLink _).mp hlink
    have hpos : 0 < eulerOneMultZ e (ofNat ℤ x) (ofNat ℤ y) :=
      (eulerTwoMultZ_pos_iff e _ _).mp (Nat.zero_lt_of_lt hf2)
    have hnotEdge : ¬ ((ofNat ℤ x = (s₀ : ℤ) ∧ ofNat ℤ y = (s₀ : ℤ) + 1) ∨
        (ofNat ℤ x = (s₀ : ℤ) + 1 ∧ ofNat ℤ y = (s₀ : ℤ))) := by
      rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · have hxe : x = u₀ := by rw [← encode_ofNat (α := ℤ) x, hx]
        have hye : y = u₁ := by rw [← encode_ofNat (α := ℤ) y, hy, ← Nat.cast_add_one]
        subst hxe hye
        have hlt2 : f.2 < 2 := by rwa [hm01] at hf2
        rcases show f.2 = 0 ∨ f.2 = 1 by omega with h0 | h1
        · exact hnotF (Set.mem_insert_iff.mpr (.inl (Prod.ext hf1 h0)))
        · exact hnotF (Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr (Prod.ext hf1 h1))))
      · have hxe : x = u₁ := by rw [← encode_ofNat (α := ℤ) x, hx, ← Nat.cast_add_one]
        have hye : y = u₀ := by rw [← encode_ofNat (α := ℤ) y, hy]
        subst hxe hye
        have hlt2 : f.2 < 2 := by rw [(eulerTwoCycleMulti e).mult_symm, hm01] at hf2; exact hf2
        have hsym : f.1 = s(u₀, u₁) := hf1.trans Sym2.eq_swap
        rcases show f.2 = 0 ∨ f.2 = 1 by omega with h0 | h1
        · exact hnotF (Set.mem_insert_iff.mpr (.inl (Prod.ext hsym h0)))
        · exact hnotF (Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr (Prod.ext hsym h1))))
    have hdir : ∀ a b : ℤ, 0 < eulerOneDirMultZ e a b →
        ¬ ((a = (s₀ : ℤ) ∧ b = (s₀ : ℤ) + 1) ∨ (a = (s₀ : ℤ) + 1 ∧ b = (s₀ : ℤ))) →
        ((s₀ : ℤ) + 1 ≤ a ↔ (s₀ : ℤ) + 1 ≤ b) := fun a b hab hne ↦ by
      simp only [eulerOneDirMultZ] at hab
      split_ifs at hab with c1 c2 c3 c4
      · constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
      · have hle : a.toNat ≤ s₀ := by
          by_contra hgt; have := hs₀ a.toNat (by omega); rw [this] at c3; cases c3.2.2
        constructor <;> intro h <;> omega
      · have hle : a.toNat ≤ s₀ := by
          by_contra hgt; have := hs₀ a.toNat (by omega); rw [this] at c4; cases c4.2.2
        constructor <;> intro h <;> omega
      · omega
    have hcases : 0 < eulerOneDirMultZ e (ofNat ℤ x) (ofNat ℤ y) ∨
        0 < eulerOneDirMultZ e (ofNat ℤ y) (ofNat ℤ x) := by
      unfold eulerOneMultZ at hpos; omega
    rcases hcases with h1 | h2
    · exact hdir _ _ h1 hnotEdge
    · exact (hdir _ _ h2 fun h ↦ hnotEdge (h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩)
        (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩))).symm
  have hreachInv : ∀ x y : ℕ, H.Reachable x y →
      (((s₀ : ℤ) + 1 ≤ ofNat ℤ x) ↔ ((s₀ : ℤ) + 1 ≤ ofNat ℤ y)) := by
    intro x y hr
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => rfl
    | @cons a b c f hf q ih =>
      exact (hnoCross a b ⟨f, hf⟩).trans (ih hf.right_mem)
  let vP : ℕ := encode ((s₀ + 1 : ℕ) : ℤ)
  let vN : ℕ := encode (-((s₀ + 1 : ℕ) : ℤ))
  have hvP : vP ∈ V(H) := by simp [H]
  have hvN : vN ∈ V(H) := by simp [H]
  have hnr : ¬ H.Reachable vP vN := fun hr ↦ by
    have hiff := hreachInv vP vN hr
    simp only [vP, vN, ofNat_encode] at hiff
    have h1 : (s₀ : ℤ) + 1 ≤ ((s₀ + 1 : ℕ) : ℤ) := by omega
    have h2 : (s₀ : ℤ) + 1 ≤ -((s₀ + 1 : ℕ) : ℤ) := hiff.mp h1
    omega
  have hstepP : ∀ n : ℕ, H.Reachable vP (encode ((s₀ + 1 + n : ℕ) : ℤ)) := fun n ↦ by
    induction n with
    | zero => exact Graph.Reachable.refl hvP
    | succ k ih =>
      refine ih.trans (Graph.IsLink.reachable (e := (s(encode ((s₀ + 1 + k : ℕ) : ℤ),
        encode ((s₀ + 1 + (k + 1) : ℕ) : ℤ)), 0)) ((Graph.deleteEdges_isLink ..).mpr ⟨?_, ?_⟩))
      · refine (NatMultiGraph.toGraph_isLink _).mpr ⟨rfl, ?_⟩
        change 0 < eulerTwoMultZ e (ofNat ℤ (encode _)) (ofNat ℤ (encode _))
        rw [ofNat_encode, ofNat_encode, eulerTwoMultZ_pos_iff]
        have h := eulerCycleSimpleZ_adj_pos e (z := ((s₀ + 1 + k : ℕ) : ℤ)) (by omega)
        change 0 < eulerOneMultZ e _ _ at h
        rwa [show ((s₀ + 1 + (k + 1) : ℕ) : ℤ) = ((s₀ + 1 + k : ℕ) : ℤ) + 1 by omega]
      · rintro (h | h)
        · have heq := congrArg Prod.fst h
          dsimp only [e₀, u₀, u₁] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := encode_injective h1; omega
          · have := encode_injective h2; omega
        · have heq := congrArg Prod.fst (Set.mem_singleton_iff.mp h)
          dsimp only [e₁, u₀, u₁] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := encode_injective h1; omega
          · have := encode_injective h2; omega
  have hstepN : ∀ n : ℕ, H.Reachable vN (encode (-((s₀ + 1 + n : ℕ) : ℤ))) := fun n ↦ by
    induction n with
    | zero => exact Graph.Reachable.refl hvN
    | succ k ih =>
      refine ih.trans (Graph.IsLink.reachable (e := (s(encode (-((s₀ + 1 + k : ℕ) : ℤ)),
        encode (-((s₀ + 1 + (k + 1) : ℕ) : ℤ))), 0)) ((Graph.deleteEdges_isLink ..).mpr ⟨?_, ?_⟩))
      · refine (NatMultiGraph.toGraph_isLink _).mpr ⟨rfl, ?_⟩
        change 0 < eulerTwoMultZ e (ofNat ℤ (encode _)) (ofNat ℤ (encode _))
        rw [ofNat_encode, ofNat_encode, eulerTwoMultZ_pos_iff]
        have h := eulerCycleSimpleZ_adj_neg (hs₀ (s₀ + 1 + k) (by omega))
        change 0 < eulerOneMultZ e _ _ at h
        rwa [show -((s₀ + 1 + (k + 1) : ℕ) : ℤ) = -((s₀ + 1 + k : ℕ) : ℤ) - 1 by omega]
      · rintro (h | h)
        · have heq := congrArg Prod.fst h
          dsimp only [e₀, u₀, u₁] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := encode_injective h1; omega
          · have := encode_injective h2; omega
        · have heq := congrArg Prod.fst (Set.mem_singleton_iff.mp h)
          dsimp only [e₁, u₀, u₁] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := encode_injective h1; omega
          · have := encode_injective h2; omega
  let CP := H.connectedComponentOf vP hvP
  let CN := H.connectedComponentOf vN hvN
  have hCPinf : E(CP.1).Infinite :=
    CP.2.connected.infinite_edgeSet_of_infinite_vertexSet (Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ by have := encode_injective hab; omega)
      fun n ↦ (H.mem_vertexSet_connectedComponentOf_iff hvP).mpr (hstepP n))
  have hCNinf : E(CN.1).Infinite :=
    CN.2.connected.infinite_edgeSet_of_infinite_vertexSet (Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ by have := encode_injective hab; omega)
      fun n ↦ (H.mem_vertexSet_connectedComponentOf_iff hvN).mpr (hstepN n))
  have hneC : CP ≠ CN := fun heq ↦ hnr ((H.mem_vertexSet_connectedComponentOf_iff hvP).mp
    ((congrArg (fun C : H.ConnectedComponent ↦ vN ∈ V(C.1)) heq).mpr
      (H.mem_vertexSet_connectedComponentOf_self hvN)))
  have h2le : 2 ≤ (eulerTwoCycleMulti e).toGraph.infCompCount F := by
    let f : Bool → {C : H.ConnectedComponent // E(C.1).Infinite} :=
      fun b ↦ if b then ⟨CP, hCPinf⟩ else ⟨CN, hCNinf⟩
    have hinj : Function.Injective f := fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact False.elim (hneC (congrArg Subtype.val h).symm)
      · exact False.elim (hneC (congrArg Subtype.val h))
    rw [Graph.infCompCount_def]; simpa using ENat.card_le_card_of_injective hinj
  intro htwo
  have h1 := ((Graph.hasTwoWayEulerianTrail_iff_of_locallyFinite
    (connected_eulerTwoCycleMulti e) hloc).mp htwo).2.2.2 F hFsub hFfin hFeven
  rw [h1] at h2le; norm_num at h2le

/-- `eulerTwoCycleMulti e` admits a two-way Eulerian trail iff `e ∈ infiniteDomIndexSet`. -/
theorem hasTwoWayEulerianTrail_eulerTwoCycleMulti_iff (e : ℕ) :
    (eulerTwoCycleMulti e).toGraph.HasTwoWayEulerianTrail ↔
      e ∈ Computability.infiniteDomIndexSet := by
  refine ⟨fun h ↦ by_contra fun hnot ↦
    not_hasTwoWayEulerianTrail_eulerTwoCycleMulti_of_notMem hnot h, fun hmem ↦ ?_⟩
  rw [Graph.hasTwoWayEulerianTrail_iff_of_edgeEndCount_eq_one (connected_eulerTwoCycleMulti e)
    (NatMultiGraph.ends_def (eulerTwoCycleMulti e) ▸ (ends_eulerTwoCycleMulti_eq e).1 hmem)]
  exact ⟨Set.to_countable _, fun v hv _ ↦ ((Graph.isEven_def _).mp
    (isEven_eulerTwoCycleMulti e) v hv).2⟩

/-- **Theorem 5.1 (two-way, uniform code predicate)**: deciding two-way infinite Eulerian trails
on `NatMultiGraphCode` is `Π₂⁰`-many-one complete. -/
theorem isPiManyOneComplete_twoWayEulerianMultiUniform :
    Computability.IsPiManyOneComplete ∅ 2 twoWayEulerianMultiUniformPred := by
  obtain ⟨code, hcode, hreal⟩ :=
    isUniformlyHighlyComputableMulti_eulerTwoCycleMulti.exists_computable_multiCode
  refine Computability.isPiManyOneComplete_infiniteDomIndexSet.of_manyOneReducible
    isPi_empty_two_twoWayEulerianMultiUniform ⟨code, hcode, fun e ↦ ?_⟩
  have hinf : E((eulerTwoCycleMulti e).toGraph).Infinite :=
    (connected_eulerTwoCycleMulti e).infinite_edgeSet_of_infinite_vertexSet
      ((eulerTwoCycleMulti e).vertexSet_toGraph ▸ Set.infinite_univ)
  rw [twoWayEulerianMultiUniformPred_iff (hreal e) (connected_eulerTwoCycleMulti e) hinf,
    hasTwoWayEulerianTrail_eulerTwoCycleMulti_iff]

/-- **Theorem 5.1 (two-way, index set with `≤ 2` ends)**: the two-way Eulerian index set of
`(eulerTwoCycleMulti e)` (all having `≤ 2` ends) is `Π₂⁰`-many-one complete. -/
theorem isPiManyOneComplete_eulerTwoCycleMulti :
    Computability.IsPiManyOneComplete ∅ 2
      (fun e ↦ (eulerTwoCycleMulti e).toGraph.HasTwoWayEulerianTrail) := by
  refine (Computability.isPiManyOneComplete_congr_manyOneEquiv ?_).mp
    Computability.isPiManyOneComplete_infiniteDomIndexSet
  exact ⟨⟨id, Computable.id, fun e ↦ (hasTwoWayEulerianTrail_eulerTwoCycleMulti_iff e).symm⟩,
    ⟨id, Computable.id, hasTwoWayEulerianTrail_eulerTwoCycleMulti_iff⟩⟩

end Theorem51LowerBounds

end Papers.arxiv_2409_03113
