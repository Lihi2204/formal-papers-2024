module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Frédéric
   Magniez, Ioan Todinca, "Deterministic Even-Cycle Detection in Broadcast CONGEST",
   arXiv:2412.11195, https://arxiv.org/abs/2412.11195. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11195.Density
public import Papers.arxiv_2412_11195.LightAndFiltered
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (`alg_C2k`) and Main Theorem 1 (`theo:c2k`)

Formalization of Section 3 and Theorem 1 (`theo:c2k`) of Fraigniaud, Luce, Magniez, and Todinca
(*Deterministic Even-Cycle Detection in Broadcast CONGEST*, arXiv:2412.11195): for every integer
`k ≥ 2`, `C_{2k}`-freeness is decided deterministically in `O(n^{1 - 1/k})` rounds of the
Broadcast CONGEST model (`O(log n)`-bit `BitVec` messages on
`Cslib.Distributed.LocalGraph.BroadcastProtocol`).

## Main definitions

* `Papers.arxiv_2412_11195.withSavedInput`: protocol combinator preserving initial local input
  alongside the output of a `BroadcastProtocol`.
* `Papers.arxiv_2412_11195.HasHeavyCycle`: existence of a `2k`-cycle containing at least one
  heavy vertex (`deg ≥ n^{1/k}`).
* `Papers.arxiv_2412_11195.heavySourceCap`, `heavyFloodRounds`, `heavyFloodProtocol`:
  Phase 2 of Algorithm 2 (`alg_C2k`, lines 21–44) using Monien representative filtering and the
  density threshold `6 · (2k)^ℓ · n^{1 - 1/k}`.
* `Papers.arxiv_2412_11195.evenCycleRounds`, `evenCycleProtocol`: full Algorithm 2 (`alg_C2k`)
  combining 2-round degree exchange, Phase 1 (light cycles), and Phase 2 (heavy cycles) over
  `BitVec (congestBitWidth B n)` messages.

## Main results

* `Papers.arxiv_2412_11195.heavyFloodRounds_le`, `evenCycleRounds_le`: explicit
  `O(n^{1 - 1/k})` round bounds for Phase 2 and Algorithm 2.
* `Papers.arxiv_2412_11195.heavyFloodProtocol_sound`,
  `heavyFloodProtocol_complete`: soundness (via Theorem 2,
  `exists_even_cycle_of_sum_reachable_degree_gt`) and completeness (via Monien's Representative
  Lemma) of Phase 2.
* `Papers.arxiv_2412_11195.evenCycleProtocol_decides`: exact correctness of Algorithm 2 on
  every finite `n`-vertex graph and injective ID assignment.
* `Papers.arxiv_2412_11195.deterministic_even_cycle_detection_broadcast_congest`: **Theorem 1**
  (`theo:c2k`, `main.tex:96-98`).
* `Papers.arxiv_2412_11195.evenCycleProtocol_rejects_cycleGraph_four`,
  `evenCycleProtocol_accepts_cycleGraph_five`,
  `evenCycleProtocol_rejects_cycleGraph_six`: concrete non-vacuity witnesses on `C₄`, `C₅`, `C₆`.
-/

public section

namespace Papers.arxiv_2412_11195

open Cslib.Distributed.LocalGraph
open SimpleGraph

/-! ### Input-preserving combinator on `BroadcastProtocol` -/

/-- Run a `BroadcastProtocol` while preserving each vertex's initial local input alongside its
final output. -/
@[expose] def withSavedInput {I S M O : Type*} (P : BroadcastProtocol I S M O) :
    BroadcastProtocol I (I × S) M (I × O) where
  init x := (x, P.init x)
  send r p := P.send r p.2
  recv r p ms := (p.1, P.recv r p.2 ms)
  output p := (p.1, P.output p.2)

theorem withSavedInput_state {V I S M O : Type*} (P : BroadcastProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (withSavedInput P).state G x r u = (x u, P.state G x r u) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change ((withSavedInput P).state G x r u |>.1,
      P.recv r ((withSavedInput P).state G x r u |>.2)
        ((G.neighborFinset u).val.map fun w =>
          P.send r ((withSavedInput P).state G x r w |>.2))) = _
    rw [ih u]
    congr 1
    congr 1
    exact Multiset.map_congr rfl fun w _ => by rw [ih w]

theorem withSavedInput_run {V I S M O : Type*} (P : BroadcastProtocol I S M O)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (withSavedInput P).run G x r u = (x u, P.run G x r u) := by
  rw [BroadcastProtocol.run, withSavedInput_state]
  rfl

/-! ### Heavy $2k$-cycles and Phase 2 of Algorithm 2 (`alg_C2k`) -/

/-- A graph `G` has a heavy `2k`-cycle if it contains a copy of `cycleGraph (2 * k)` with at least
one vertex of degree at least `n ^ (1 / k)`. -/
def HasHeavyCycle {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  ∃ f : SimpleGraph.Copy (cycleGraph (2 * k)) G,
    ∃ i : Fin (2 * k), (Fintype.card V : ℝ) ^ (1 / (k : ℝ)) ≤ (G.degree (f i) : ℝ)

/-- Every `2k`-cycle in `G` is either light (all vertices `< n^{1/k}`) or heavy (some vertex
`≥ n^{1/k}`). -/
theorem cycleGraph_isContained_iff_light_or_heavy {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    cycleGraph (2 * k) ⊑ G ↔ HasLightCycle G k ∨ HasHeavyCycle G k := by
  rw [hasLightCycle_iff]
  constructor
  · rintro ⟨f⟩
    by_cases h : ∀ i : Fin (2 * k),
        (G.degree (f i) : ℝ) < (Fintype.card V : ℝ) ^ (1 / (k : ℝ))
    · exact Or.inl ⟨f, h⟩
    · push Not at h
      exact Or.inr ⟨f, h⟩
  · rintro (⟨f, _⟩ | ⟨f, _⟩)
    · exact ⟨f⟩
    · exact ⟨f⟩

/-- Integer source-count threshold `⌊6 · (2k)^ℓ · n^{1 - 1/k}⌋` at iteration `ℓ` of Algorithm 2
(`ins:heavy_thres`, `main.tex:313`). -/
noncomputable def heavySourceCap (k n ℓ : ℕ) : ℕ :=
  Nat.floor (6 * ((2 * k : ℕ) : ℝ) ^ ℓ * (n : ℝ) ^ (1 - 1 / (k : ℝ)))

theorem heavySourceCap_le_real (k n ℓ : ℕ) :
    (heavySourceCap k n ℓ : ℝ) ≤ 6 * ((2 * k : ℕ) : ℝ) ^ ℓ * (n : ℝ) ^ (1 - 1 / (k : ℝ)) :=
  Nat.floor_le (by positivity)

theorem real_lt_of_heavySourceCap_lt {k n ℓ m : ℕ} (h : heavySourceCap k n ℓ < m) :
    6 * ((2 * k : ℕ) : ℝ) ^ ℓ * (n : ℝ) ^ (1 - 1 / (k : ℝ)) < (m : ℝ) := by
  have h1 : 6 * ((2 * k : ℕ) : ℝ) ^ ℓ * (n : ℝ) ^ (1 - 1 / (k : ℝ)) <
      (heavySourceCap k n ℓ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2 : (heavySourceCap k n ℓ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
  linarith

/-- Extract the set `W(v)` of distinct source identifiers (heads) appearing in a path family. -/
def sourcesOf {B : ℕ} (paths : Finset (List (Fin B))) : Finset (Fin B) :=
  paths.biUnion fun L =>
    match L with
    | w :: _ => {w}
    | [] => ∅

theorem mem_sourcesOf {B : ℕ} {paths : Finset (List (Fin B))} {w : Fin B} :
    w ∈ sourcesOf paths ↔ ∃ L ∈ paths, L.head? = some w := by
  unfold sourcesOf
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨L, hL, hw⟩
    cases L with
    | nil => simp at hw
    | cons a t =>
      rw [Finset.mem_singleton] at hw
      subst hw
      exact ⟨w :: t, hL, rfl⟩
  · rintro ⟨L, hL, hhd⟩
    cases L with
    | nil => simp at hhd
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      exact ⟨a :: t, hL, Finset.mem_singleton_self _⟩

/-- Local state during Phase 2 (`heavyFloodProtocol`) of Algorithm 2 (`alg_C2k`). -/
structure HeavyFloodState (B : ℕ) where
  /-- Node's own unique identifier. -/
  myId : Fin B
  /-- Active `(ℓ + 1)`-vertex simple ID-paths `[w, …, myId]` from heavy sources `w` (`𝒬(w, v)`). -/
  paths : Finset (List (Fin B))
  /-- Rejection flag latched if `|W(v)|` exceeds the threshold or a heavy `2k`-cycle is found. -/
  rejected : Bool

/-- Initial Phase-2 state from `DegreeInfo B` (`ins:heavy_init`, `main.tex:307-310`): for every
heavy neighbor `w` (`deg(w) ≥ n^{1/k}`, equivalently `n ≤ deg(w)^k`), initialize
`𝒬(w, v) = {[id w, id v]}`. -/
def initHeavyFloodState (k n : ℕ) {B : ℕ} (info : DegreeInfo B) : HeavyFloodState B :=
  let heavyIds := (info.nbrInfo.filter fun p => n ≤ p.2 ^ k).image Prod.fst
  { myId := info.myId
    paths := heavyIds.image fun wId => [wId, info.myId]
    rejected := false }

/-- Phase-`p` (`ℓ = p + 1`) filtered path family broadcast by a vertex in Phase 2 (`ins:set_P`,
`main.tex:316-321`): returns `∅` when `|W(v)| > heavySourceCap k n (p + 1)`, otherwise the union
over `w ∈ W(v)` of `(2k - (p + 2))`-representative subfamilies of `𝒬(w, v)`. -/
noncomputable def heavyFilteredSet (k n p : ℕ) {B : ℕ} (paths : Finset (List (Fin B))) :
    Finset (List (Fin B)) :=
  let W := sourcesOf paths
  if heavySourceCap k n (p + 1) < W.card then
    ∅
  else
    W.biUnion fun w =>
      repFilterPaths (p + 2) (2 * k - (p + 2)) (paths.filter fun L => L.head? = some w)

private theorem heavyFilteredSet_subset (k n p : ℕ) {B : ℕ} (paths : Finset (List (Fin B))) :
    heavyFilteredSet k n p paths ⊆ paths := by
  intro L hL
  dsimp only [heavyFilteredSet] at hL
  split_ifs at hL
  · simp at hL
  · rcases Finset.mem_biUnion.mp hL with ⟨_, _, hsub⟩
    exact (Finset.mem_filter.mp (repFilterPaths_subset _ _ _ hsub)).1

private noncomputable def heavyPhasePrep (k n : ℕ) {B : ℕ} (p : ℕ)
    (st : HeavyFloodState B) : List (List (Fin B)) :=
  (heavyFilteredSet k n p st.paths).toList

private noncomputable def heavyPhaseUpd (k n : ℕ) {B : ℕ} (p : ℕ)
    (st : HeavyFloodState B) (rec : Finset (Fin B × List (Fin B))) : HeavyFloodState B :=
  let overThr := decide (heavySourceCap k n (p + 1) < (sourcesOf st.paths).card)
  if p + 1 < k - 1 then
    let nextPaths := (rec.filter fun q => st.myId ∉ q.2).image fun q => q.2 ++ [st.myId]
    { st with paths := nextPaths, rejected := st.rejected || overThr }
  else
    { st with rejected := st.rejected || overThr || detectsCycleFromPaths st.myId rec }

/-- Round complexity of Phase 2 (`heavyFloodProtocol`) of Algorithm 2 (`k - 1` iterations
`ℓ = 1, …, k - 1`). -/
noncomputable def heavyFloodRounds (k n : ℕ) : ℕ :=
  phasedStreamRounds
    (fun p => heavySourceCap k n (p + 1) * Nat.choose (2 * k) (p + 2))
    (fun p => p + 2) (k - 1)

/-- Phase 2 (`alg_C2k`, lines 21–44) as a `BroadcastProtocol` starting from `DegreeInfo B` over
`CongestMsg B n`. -/
noncomputable def heavyFloodProtocol (k B n : ℕ) :
    BroadcastProtocol (DegreeInfo B) (PhasedState B (HeavyFloodState B) (k - 1))
      (CongestMsg B n) (HeavyFloodState B) :=
  (phasedStreamProtocol B n (HeavyFloodState B)
    (fun p => heavySourceCap k n (p + 1) * Nat.choose (2 * k) (p + 2))
    (fun p => p + 2)
    (fun st => st.myId) (heavyPhasePrep k n) (heavyPhaseUpd k n) (k - 1)).comapInput
    (initHeavyFloodState k n)

/-- Round bound for Phase 2 of Algorithm 2 (`main.tex:369`): for `k ≥ 2` and `n ≥ 1`,
`heavyFloodRounds k n ≤ 6 * k ^ 2 * (2 * k) ^ k * 2 ^ (2 * k) * n ^ (1 - 1 / k)`. -/
theorem heavyFloodRounds_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (heavyFloodRounds k n : ℝ) ≤
      (6 * (k : ℝ) ^ 2 * ((2 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) *
        (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  rw [heavyFloodRounds, phasedStreamRounds_eq]
  push_cast
  have h2k_ge1 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hterm : ∀ p ∈ Finset.range (k - 1),
      (heavySourceCap k n (p + 1) : ℝ) * (Nat.choose (2 * k) (p + 2) : ℝ) * ((p : ℝ) + 2) ≤
        (6 * (k : ℝ) * ((2 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) *
          (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    intro p hp
    have hpk : p < k - 1 := Finset.mem_range.mp hp
    have hcap : (heavySourceCap k n (p + 1) : ℝ) ≤
        6 * ((2 * k : ℕ) : ℝ) ^ k * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
      have h1 := heavySourceCap_le_real k n (p + 1)
      have hpow : ((2 * k : ℕ) : ℝ) ^ (p + 1) ≤ ((2 * k : ℕ) : ℝ) ^ k :=
        pow_le_pow_right₀ h2k_ge1 (by omega)
      have hmul : 6 * ((2 * k : ℕ) : ℝ) ^ (p + 1) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) ≤
          6 * ((2 * k : ℕ) : ℝ) ^ k * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        gcongr
      exact h1.trans hmul
    have hchoose : (Nat.choose (2 * k) (p + 2) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
      have hnat : Nat.choose (2 * k) (p + 2) ≤ 2 ^ (2 * k) := by
        rw [← Nat.sum_range_choose]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      exact_mod_cast hnat
    have hp2 : (p : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : p + 2 ≤ k)
    have h12 : (heavySourceCap k n (p + 1) : ℝ) * (Nat.choose (2 * k) (p + 2) : ℝ) ≤
        (6 * ((2 * k : ℕ) : ℝ) ^ k * (n : ℝ) ^ (1 - 1 / (k : ℝ))) * (2 : ℝ) ^ (2 * k) :=
      mul_le_mul hcap hchoose (Nat.cast_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 hp2 (by positivity) (by positivity)
    linarith
  calc ∑ p ∈ Finset.range (k - 1),
        (heavySourceCap k n (p + 1) : ℝ) * (Nat.choose (2 * k) (p + 2) : ℝ) * ((p : ℝ) + 2)
      ≤ ∑ _p ∈ Finset.range (k - 1),
          (6 * (k : ℝ) * ((2 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) *
            (n : ℝ) ^ (1 - 1 / (k : ℝ)) := Finset.sum_le_sum hterm
    _ = ((k - 1 : ℕ) : ℝ) *
          ((6 * (k : ℝ) * ((2 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) *
            (n : ℝ) ^ (1 - 1 / (k : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (k : ℝ) *
          ((6 * (k : ℝ) * ((2 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) *
            (n : ℝ) ^ (1 - 1 / (k : ℝ))) := by
        gcongr
        exact_mod_cast (Nat.sub_le k 1)
    _ = (6 * (k : ℝ) ^ 2 * (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ (2 * k)) *
          (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by push_cast; ring

/-- Soundness and completeness of Phase 2 (`heavyFloodProtocol`, Section 3.2):
1. Soundness: if any vertex rejects in `heavyFloodProtocol`, then `cycleGraph (2 * k) ⊑ G`
   (by direct cycle detection or Theorem 2, `exists_even_cycle_of_sum_reachable_degree_gt`).
2. Completeness: if `HasHeavyCycle G k`, then some vertex rejects in `heavyFloodProtocol`. -/
theorem heavyFloodProtocol_spec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k B n : ℕ} (hk : 2 ≤ k) (hn : Fintype.card V = n)
    (id : V → Fin B) (hid : Function.Injective id) :
    let degInfo : V → DegreeInfo B := fun v =>
      { myId := id v
        myDeg := G.degree v
        nbrIds := (G.neighborFinset v).image id
        nbrInfo := (G.neighborFinset v).image fun w => (id w, G.degree w) }
    ((∃ v : V,
        ((heavyFloodProtocol k B n).run G degInfo (heavyFloodRounds k n) v).rejected = true) →
      cycleGraph (2 * k) ⊑ G) ∧
    (HasHeavyCycle G k →
      ∃ v : V,
        ((heavyFloodProtocol k B n).run G degInfo (heavyFloodRounds k n) v).rejected = true) := by
  classical
  intro degInfo
  have hn1 : 1 ≤ n ∨ IsEmpty V := by
    by_cases hne : Nonempty V
    · left; have := Fintype.card_pos (α := V); omega
    · right; exact not_nonempty_iff.mp hne
  rcases hn1 with hn1 | hEmpty
  · let initSt : V → HeavyFloodState B := fun v => initHeavyFloodState k n (degInfo v)
    let stAt : ℕ → V → HeavyFloodState B :=
      evalPhases G (fun st => st.myId) (heavyPhasePrep k n) (heavyPhaseUpd k n) initSt
    have hId_upd : ∀ (p : ℕ) (s : HeavyFloodState B)
        (rec : Finset (Fin B × List (Fin B))), (heavyPhaseUpd k n p s rec).myId = s.myId := by
      intro p s rec; unfold heavyPhaseUpd; split_ifs <;> rfl
    have hmyId : ∀ p v, (stAt p v).myId = id v := fun p v =>
      evalPhases_getId G (fun st => st.myId) (heavyPhasePrep k n) (heavyPhaseUpd k n)
        hId_upd initSt p v
    have hrej_mono : ∀ p v, (stAt p v).rejected = true → (stAt (p + 1) v).rejected = true := by
      intro p v h
      rw [show stAt (p + 1) v = heavyPhaseUpd k n p (stAt p v) _ from
        evalPhases_succ _ _ _ _ _ p v]
      unfold heavyPhaseUpd
      split_ifs <;> simp [h]
    have hrej_le : ∀ {p q : ℕ} (hpq : p ≤ q) (v : V),
        (stAt p v).rejected = true → (stAt q v).rejected = true := by
      intro p q hpq v h
      induction hpq with
      | refl => exact h
      | step _ ih => exact hrej_mono _ v ih
    -- Soundness of every path stored in `(stAt p v).paths` for `p < k - 1`:
    -- every `L ∈ (stAt p v).paths` is a `(p + 2)`-vertex simple path in `G` from a heavy vertex
    -- `w` (`n ≤ deg(w)^k`) to `v`.
    have hpath_sound : ∀ p < k - 1, ∀ v L, L ∈ (stAt p v).paths →
        ∃ vs : List V, ∃ hvs : IsSimplePathList G vs,
          vs.length = p + 2 ∧ n ≤ G.degree (vs.head hvs.ne_nil) ^ k ∧
          vs.getLast hvs.ne_nil = v ∧ vs.map id = L := by
      intro p hp
      induction p with
      | zero =>
        intro v L hL
        simp only [stAt, evalPhases_zero, initSt, initHeavyFloodState, degInfo,
          Finset.mem_image, Finset.mem_filter, Prod.exists] at hL
        rcases hL with ⟨wId, ⟨a, d, ⟨⟨w, hw, hEq⟩, hd⟩, rfl⟩, rfl⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hvw : G.Adj v w := (G.mem_neighborFinset _ _).mp hw
        have hwv_ne : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hvw)
        have hvs : IsSimplePathList G [w, v] := by
          refine ⟨by simp, by simp [hwv_ne], fun i hi => ?_⟩
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact hvw.symm
        exact ⟨[w, v], hvs, rfl, hd, rfl, rfl⟩
      | succ p ih =>
        intro v L hL
        have hlt : p + 1 < k - 1 := hp
        rw [show stAt (p + 1) v = heavyPhaseUpd k n p (stAt p v) _ from
          evalPhases_succ _ _ _ _ _ p v] at hL
        unfold heavyPhaseUpd at hL
        simp only [hlt, ↓reduceIte, hmyId p v, Finset.mem_image, Finset.mem_filter] at hL
        rcases hL with ⟨⟨sid, L0⟩, ⟨hrec, hvNot⟩, rfl⟩
        simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
          SimpleGraph.mem_neighborFinset, heavyPhasePrep, Finset.mem_toList] at hrec
        rcases hrec with ⟨w, hvw, L0', hL0', hEq⟩
        rcases Prod.mk.inj hEq with ⟨_, rfl⟩
        -- Extract `L0' ∈ (stAt p w).paths`.
        have hL0_in : L0' ∈ (stAt p w).paths := heavyFilteredSet_subset k n p _ hL0'
        rcases ih (by omega) w L0' hL0_in with ⟨vs0, hvs0, hlen0, hdeg0, hlast0, hmap0⟩
        have hv_not_vs0 : v ∉ vs0 := fun h => hvNot (hmap0 ▸ List.mem_map_of_mem h)
        have hvs : IsSimplePathList G (vs0 ++ [v]) := by
          refine ⟨by simp, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hvs0.nodup, List.nodup_singleton v, fun a ha b hb hEq => ?_⟩
            rw [List.mem_singleton] at hb; subst hb; subst hEq; exact hv_not_vs0 ha
          · intro i hi
            have hlen_app : (vs0 ++ [v]).length = p + 3 := by simp [hlen0]
            by_cases hi1 : i + 1 < vs0.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
              exact hvs0.adj i hi1
            · have hi_eq : i = vs0.length - 1 := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h1 : vs0[i]'(by omega) = w := by
                rw [← hlast0, List.getLast_eq_getElem]; congr 1
              have h2 : ([v])[i + 1 - vs0.length]'(by simp; omega) = v := by simp
              rw [h1, h2]; exact hvw.symm
        refine ⟨vs0 ++ [v], hvs, by simp [hlen0], ?_, by simp, by simp [hmap0]⟩
        rwa [List.head_append_of_ne_nil hvs0.ne_nil]
    -- Slot count & list length bounds for `phasedStreamProtocol_run`.
    have hprep_len : ∀ p < k - 1, ∀ v,
        (heavyPhasePrep k n p (stAt p v)).length ≤
          heavySourceCap k n (p + 1) * Nat.choose (2 * k) (p + 2) := by
      intro p hp v
      dsimp only [heavyPhasePrep, heavyFilteredSet]
      rw [Finset.length_toList]
      split_ifs with hgt
      · simp
      · calc ((sourcesOf (stAt p v).paths).biUnion fun w =>
              repFilterPaths (p + 2) (2 * k - (p + 2))
                ((stAt p v).paths.filter fun L => L.head? = some w)).card
            ≤ ∑ w ∈ sourcesOf (stAt p v).paths,
                (repFilterPaths (p + 2) (2 * k - (p + 2))
                  ((stAt p v).paths.filter fun L => L.head? = some w)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ sourcesOf (stAt p v).paths, Nat.choose (2 * k) (p + 2) := by
              refine Finset.sum_le_sum fun w _ => ?_
              have h := repFilterPaths_card_le (p + 2) (2 * k - (p + 2))
                ((stAt p v).paths.filter fun L => L.head? = some w)
              have hadd : p + 2 + (2 * k - (p + 2)) = 2 * k := by omega
              rwa [hadd] at h
          _ = (sourcesOf (stAt p v).paths).card * Nat.choose (2 * k) (p + 2) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ heavySourceCap k n (p + 1) * Nat.choose (2 * k) (p + 2) :=
              Nat.mul_le_mul_right _ (by omega)
    have hprep_each : ∀ p < k - 1, ∀ v,
        ∀ lst ∈ heavyPhasePrep k n p (stAt p v), lst.length = p + 2 := by
      intro p hp v lst hlst
      dsimp only [heavyPhasePrep] at hlst
      rw [Finset.mem_toList] at hlst
      have hmem := heavyFilteredSet_subset k n p _ hlst
      rcases hpath_sound p hp v lst hmem with ⟨vs, _, hlen, _, _, rfl⟩
      simp [hlen]
    -- Evaluate `heavyFloodProtocol` via `phasedStreamProtocol_run`.
    have hrun : ∀ v, (heavyFloodProtocol k B n).run G degInfo (heavyFloodRounds k n) v =
        stAt (k - 1) v := by
      intro v
      unfold heavyFloodProtocol heavyFloodRounds
      rw [BroadcastProtocol.comapInput_run]
      have hcomp : initHeavyFloodState k n ∘ degInfo = initSt := by funext w; rfl
      rw [hcomp]
      have hid0 : Function.Injective fun w => (initSt w).myId := fun a b h => hid h
      exact phasedStreamProtocol_run G
        (fun p => heavySourceCap k n (p + 1) * Nat.choose (2 * k) (p + 2))
        (fun p => p + 2) (fun st => st.myId) (heavyPhasePrep k n) (heavyPhaseUpd k n)
        hId_upd initSt hid0 (k - 1) (fun _ _ => by omega) hprep_len hprep_each v
    -- Soundness: any threshold trigger at phase `p < k - 1` implies `cycleGraph (2 * k) ⊑ G`
    -- via Theorem 2 (`exists_even_cycle_of_sum_reachable_degree_gt`)!
    have hthr_sound : ∀ p < k - 1, ∀ v,
        heavySourceCap k n (p + 1) < (sourcesOf (stAt p v).paths).card →
        cycleGraph (2 * k) ⊑ G := by
      intro p hp v hgt
      let W : Finset V := Finset.univ.filter fun w => id w ∈ sourcesOf (stAt p v).paths
      have hW_image : W.image id = sourcesOf (stAt p v).paths := by
        ext s
        simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hs
          rcases mem_sourcesOf.mp hs with ⟨L, hL, hhd⟩
          rcases hpath_sound p hp v L hL with ⟨vs, hvs, _, _, _, rfl⟩
          rw [List.head?_map, List.head?_eq_some_head hvs.ne_nil] at hhd
          exact ⟨vs.head hvs.ne_nil, Option.some.inj hhd ▸ hs, Option.some.inj hhd⟩
      have hW_card : heavySourceCap k n (p + 1) < W.card := by
        rwa [← Finset.card_image_of_injective W hid, hW_image]
      have hW_sub : W ⊆ reachableByPath G (p + 1) v := by
        intro w hw
        have hmem : id w ∈ sourcesOf (stAt p v).paths := (Finset.mem_filter.mp hw).2
        rcases mem_sourcesOf.mp hmem with ⟨L, hL, hhd⟩
        rcases hpath_sound p hp v L hL with ⟨vs, hvs, hlen, _, hlast, rfl⟩
        rw [List.head?_map, List.head?_eq_some_head hvs.ne_nil] at hhd
        have hwhd : vs.head hvs.ne_nil = w := hid (Option.some.inj hhd)
        obtain ⟨q, hqPath, _, hqlen⟩ := exists_walk_of_isSimplePathList hvs
        have hqlen' : q.length = p + 1 := by omega
        rw [mem_reachableByPath_comm, mem_reachableByPath]
        exact ⟨hwhd ▸ hlast ▸ q, by subst hwhd; subst hlast; exact hqPath,
          by subst hwhd; subst hlast; exact hqlen'⟩
      have hW_heavy : ∀ w ∈ W, (n : ℝ) ^ (1 / (k : ℝ)) ≤ (G.degree w : ℝ) := by
        intro w hw
        have hmem : id w ∈ sourcesOf (stAt p v).paths := (Finset.mem_filter.mp hw).2
        rcases mem_sourcesOf.mp hmem with ⟨L, hL, hhd⟩
        rcases hpath_sound p hp v L hL with ⟨vs, hvs, _, hdeg, _, rfl⟩
        rw [List.head?_map, List.head?_eq_some_head hvs.ne_nil] at hhd
        have hwhd : vs.head hvs.ne_nil = w := hid (Option.some.inj hhd)
        rw [hwhd] at hdeg
        by_contra hlt
        push Not at hlt
        have := (nat_lt_rpow_inv_iff (by omega : 1 ≤ k)).mp hlt
        omega
      have hreal_gt :
          6 * (2 * (k : ℝ)) ^ (p + 1) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) < (W.card : ℝ) := by
        simpa using real_lt_of_heavySourceCap_lt hW_card
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      have hrpow_prod : (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (n : ℝ) ^ (1 / (k : ℝ)) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      have hsum_real :
          ((6 * (2 * k) ^ (p + 1) * Fintype.card V : ℕ) : ℝ) <
            ((∑ u ∈ reachableByPath G (p + 1) v, G.degree u : ℕ) : ℝ) := by
        rw [hn]
        push_cast
        calc (6 : ℝ) * (2 * (k : ℝ)) ^ (p + 1) * (n : ℝ)
            = (6 * (2 * (k : ℝ)) ^ (p + 1) * (n : ℝ) ^ (1 - 1 / (k : ℝ))) *
                (n : ℝ) ^ (1 / (k : ℝ)) := by
                rw [mul_assoc (6 * (2 * (k : ℝ)) ^ (p + 1)), hrpow_prod]
          _ < (W.card : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) :=
              mul_lt_mul_of_pos_right hreal_gt hrpow_pos
          _ = ∑ _w ∈ W, (n : ℝ) ^ (1 / (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ W, (G.degree w : ℝ) := Finset.sum_le_sum hW_heavy
          _ ≤ ∑ u ∈ reachableByPath G (p + 1) v, (G.degree u : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hW_sub (fun _ _ _ => Nat.cast_nonneg _)
      have hsum_nat : 6 * (2 * k) ^ (p + 1) * Fintype.card V <
          ∑ u ∈ reachableByPath G (p + 1) v, G.degree u := by
        exact_mod_cast hsum_real
      exact exists_even_cycle_of_sum_reachable_degree_gt G hk (by omega) (by omega) hsum_nat
    simp only [hrun]
    constructor
    · -- PART 1: Soundness.
      rintro ⟨v, hv⟩
      -- Either some phase `p < k - 1` triggered the threshold, or `v` found a cycle at `p = k - 2`.
      by_cases hthr : ∃ p < k - 1, ∃ u : V,
          heavySourceCap k n (p + 1) < (sourcesOf (stAt p u).paths).card
      · rcases hthr with ⟨p, hp, u, hgt⟩
        exact hthr_sound p hp u hgt
      · push Not at hthr
        -- No threshold was ever triggered; hence `(stAt p u).rejected = false` for all `p < k - 1`.
        have hrej_false : ∀ p < k - 1, ∀ u : V, (stAt p u).rejected = false := by
          intro p hp
          induction p with
          | zero => intro u; rw [show stAt 0 u = initSt u from evalPhases_zero _ _ _ _ _ u]; rfl
          | succ p ih =>
            intro u
            rw [show stAt (p + 1) u = heavyPhaseUpd k n p (stAt p u) _ from
              evalPhases_succ _ _ _ _ _ p u]
            unfold heavyPhaseUpd
            have hnotgt : ¬ heavySourceCap k n (p + 1) < (sourcesOf (stAt p u).paths).card :=
              not_lt.mpr (hthr p (by omega) u)
            simp only [hp, ↓reduceIte, ih (by omega) u, hnotgt, decide_false, Bool.or_self]
        -- Therefore at `p = k - 2`, `detectsCycleFromPaths` fired at `v`!
        have hk_eq : k - 1 = (k - 2) + 1 := by omega
        have hst_end : stAt (k - 1) v = heavyPhaseUpd k n (k - 2) (stAt (k - 2) v)
            ((G.neighborFinset v).biUnion fun w =>
              (heavyPhasePrep k n (k - 2) (stAt (k - 2) w)).toFinset.image fun lst =>
                ((stAt (k - 2) w).myId, lst)) := by
          conv_lhs => rw [hk_eq]
          exact evalPhases_succ _ _ _ _ _ (k - 2) v
        rw [hst_end] at hv
        unfold heavyPhaseUpd at hv
        have hnotlt : ¬ (k - 2) + 1 < k - 1 := by omega
        have hnotgt : ¬ heavySourceCap k n ((k - 2) + 1) <
            (sourcesOf (stAt (k - 2) v).paths).card :=
          not_lt.mpr (hthr (k - 2) (by omega) v)
        simp only [hnotlt, ↓reduceIte, hrej_false (k - 2) (by omega) v, hnotgt, decide_false,
          Bool.false_or, hmyId (k - 2) v, detectsCycleFromPaths_eq_true,
          Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, heavyPhasePrep,
          Finset.mem_toList] at hv
        rcases hv with ⟨⟨s1, L1⟩, ⟨u1, hu1, L1', hL1', hEq1⟩, ⟨s2, L2⟩, ⟨u2, hu2, L2', hL2', hEq2⟩,
          wId, hhd1, hhd2, hv1, hv2, hint⟩
        rcases Prod.mk.inj hEq1 with ⟨_, rfl⟩
        rcases Prod.mk.inj hEq2 with ⟨_, rfl⟩
        have hL1_in : L1' ∈ (stAt (k - 2) u1).paths := heavyFilteredSet_subset k n (k - 2) _ hL1'
        have hL2_in : L2' ∈ (stAt (k - 2) u2).paths := heavyFilteredSet_subset k n (k - 2) _ hL2'
        rcases hpath_sound (k - 2) (by omega) u1 L1' hL1_in with ⟨P₁, hP₁, hlen₁, _, hlast₁, rfl⟩
        rcases hpath_sound (k - 2) (by omega) u2 L2' hL2_in with ⟨P₂, hP₂, hlen₂, _, hlast₂, rfl⟩
        rw [List.head?_map, List.head?_eq_some_head hP₁.ne_nil] at hhd1
        rw [List.head?_map, List.head?_eq_some_head hP₂.ne_nil] at hhd2
        have hhd_eq : P₁.head hP₁.ne_nil = P₂.head hP₂.ne_nil :=
          hid ((Option.some.inj hhd1).trans (Option.some.inj hhd2).symm)
        have hwId : id (P₁.head hP₁.ne_nil) = wId := Option.some.inj hhd1
        exact cycleGraph_isContained_of_two_paths hk hP₁ hP₂
          (by omega) (by omega) rfl hhd_eq.symm
          (hlast₁.symm ▸ ((G.mem_neighborFinset _ _).mp hu1).symm)
          (hlast₂.symm ▸ ((G.mem_neighborFinset _ _).mp hu2).symm)
          (fun h => hv1 (List.mem_map_of_mem h))
          (fun h => hv2 (List.mem_map_of_mem h))
          (fun x hx1 hx2 => hid ((hint (id x) (List.mem_map_of_mem hx1)
            (List.mem_map_of_mem hx2)).trans hwId.symm))
    · -- PART 2: Completeness (`HasHeavyCycle G k → ∃ v, (stAt (k - 1) v).rejected = true`).
      rintro ⟨f, j₀, hj₀_heavy⟩
      by_cases hthr : ∃ p < k - 1, ∃ u : V,
          heavySourceCap k n (p + 1) < (sourcesOf (stAt p u).paths).card
      · -- Case A: some vertex triggers the threshold at some phase `p < k - 1`.
        rcases hthr with ⟨p, hp, u, hgt⟩
        refine ⟨u, hrej_le (by omega : p + 1 ≤ k - 1) u ?_⟩
        rw [show stAt (p + 1) u = heavyPhaseUpd k n p (stAt p u) _ from
          evalPhases_succ _ _ _ _ _ p u]
        unfold heavyPhaseUpd
        split_ifs <;> simp [hgt]
      · -- Case B: no threshold triggers; representative invariant holds for `w₀ = f j₀`!
        push Not at hthr
        let w₀ : V := f j₀
        have hw₀_heavy : n ≤ G.degree w₀ ^ k := by
          rw [hn] at hj₀_heavy
          by_contra hlt
          push Not at hlt
          have := (nat_lt_rpow_inv_iff (by omega : 1 ≤ k)).mpr hlt
          linarith
        -- Helper: under `hthr`, for any `p < k - 1`, `u : V`, `L ∈ (stAt p u).paths` starting at
        -- `id w₀` and disjoint from `X` (`|X| ≤ 2k - (p + 2)`), `heavyFilteredSet` retains a
        -- path `L'` starting at `id w₀` and disjoint from `X`.
        have hfilt_rep : ∀ p < k - 1, ∀ u L, L ∈ (stAt p u).paths → L.head? = some (id w₀) →
            ∀ X : Finset (Fin B), X.card ≤ 2 * k - (p + 2) → Disjoint L.toFinset X →
            ∃ L' ∈ heavyFilteredSet k n p (stAt p u).paths,
              L'.head? = some (id w₀) ∧ Disjoint L'.toFinset X := by
          intro p hp u L hL hhd X hX hLX
          have hnotgt : ¬ heavySourceCap k n (p + 1) < (sourcesOf (stAt p u).paths).card :=
            not_lt.mpr (hthr p hp u)
          have hw₀_mem : id w₀ ∈ sourcesOf (stAt p u).paths :=
            mem_sourcesOf.mpr ⟨L, hL, hhd⟩
          let Qfam := (stAt p u).paths.filter fun M => M.head? = some (id w₀)
          have hQcard : ∀ M ∈ Qfam, M.toFinset.card ≤ p + 2 := by
            intro M hM
            rcases hpath_sound p hp u M (Finset.mem_filter.mp hM).1 with ⟨vs, _, hlen, _, _, rfl⟩
            exact (List.toFinset_card_le _).trans (by simp [hlen])
          have hLQ : L ∈ Qfam := Finset.mem_filter.mpr ⟨hL, hhd⟩
          obtain ⟨L', hL'f, hL'X⟩ := repFilterPaths_exists_disjoint hQcard hX hLQ hLX
          have hL'Q : L' ∈ Qfam := repFilterPaths_subset _ _ _ hL'f
          refine ⟨L', ?_, (Finset.mem_filter.mp hL'Q).2, hL'X⟩
          unfold heavyFilteredSet
          simp only [hnotgt, ↓reduceIte, Finset.mem_biUnion]
          exact ⟨id w₀, hw₀_mem, hL'f⟩
        -- Inductive completeness invariant for `p < k - 1`:
        -- every `(p + 2)`-vertex simple path `P` from `w₀` to `u` disjoint from `X`
        -- (`|X| ≤ 2k - (p + 2)`) has a representative `L ∈ (stAt p u).paths` with
        -- `L.head? = some (id w₀)` and `Disjoint L.toFinset X`.
        have hrep : ∀ p < k - 1, ∀ (u : V) (P : List V) (hP : IsSimplePathList G P),
            P.length = p + 2 → P.head hP.ne_nil = w₀ → P.getLast hP.ne_nil = u →
            ∀ X : Finset (Fin B), X.card ≤ 2 * k - (p + 2) →
              Disjoint (P.map id).toFinset X →
              ∃ L ∈ (stAt p u).paths, L.head? = some (id w₀) ∧ Disjoint L.toFinset X := by
          intro p hp
          induction p with
          | zero =>
            intro u P hP hlen hhd hlast X _ hdisj
            have hP_eq : P = [w₀, u] := by
              cases P with
              | nil => simp at hlen
              | cons a t =>
                cases t with
                | nil => simp at hlen
                | cons b t' =>
                  cases t' with
                  | nil =>
                    simp only [List.head_cons] at hhd
                    simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast
                    rw [hhd, hlast]
                  | cons _ _ => simp at hlen
            have huw₀ : G.Adj u w₀ := by
              have := hP.adj 0 (by omega)
              simpa [hP_eq] using this.symm
            refine ⟨[id w₀, id u], ?_, rfl, by simpa [hP_eq] using hdisj⟩
            simp only [stAt, evalPhases_zero, initSt, initHeavyFloodState, degInfo,
              Finset.mem_image, Finset.mem_filter, Prod.exists]
            exact ⟨id w₀, ⟨id w₀, G.degree w₀,
              ⟨⟨w₀, (G.mem_neighborFinset _ _).mpr huw₀, rfl⟩, hw₀_heavy⟩, rfl⟩, rfl⟩
          | succ p ih =>
            intro u P hP hlen hhd hlast X hX hdisj
            let P0 := P.dropLast
            have hP_eq : P = P0 ++ [u] := by
              rw [← hlast]; exact (List.dropLast_append_getLast hP.ne_nil).symm
            have hlen0 : P0.length = p + 2 := by
              have := congrArg List.length hP_eq
              simp only [List.length_append, List.length_singleton] at this; omega
            have hP0_ne : P0 ≠ [] := by intro h; simp [h] at hlen0
            have hP0_nd : P0.Nodup := by
              have hnd := hP.nodup; rw [hP_eq, List.nodup_append] at hnd; exact hnd.1
            have hu_not_P0 : u ∉ P0 := by
              have hnd := hP.nodup; rw [hP_eq, List.nodup_append] at hnd
              intro hmem; exact hnd.2.2 u hmem u (List.mem_singleton_self u) rfl
            have hP0 : IsSimplePathList G P0 := by
              refine ⟨hP0_ne, hP0_nd, fun i hi => ?_⟩
              have hadj := hP.adj i (by omega)
              have ha : P[i]'(by omega) = P0[i]'(by omega) := by
                simp only [hP_eq]; rw [List.getElem_append_left (by omega)]
              have hb : P[i + 1]'(by omega) = P0[i + 1]'hi := by
                simp only [hP_eq]; rw [List.getElem_append_left hi]
              rwa [ha, hb] at hadj
            let w := P0.getLast hP0_ne
            have huw : G.Adj u w := by
              have hadj := hP.adj (p + 1) (by omega)
              have ha : P[p + 1]'(by omega) = w := by
                simp only [hP_eq]
                rw [List.getElem_append_left (by omega)]
                dsimp only [w]
                rw [List.getLast_eq_getElem]
                congr 1; omega
              have hb : P[p + 2]'(by omega) = u := by
                simp only [hP_eq]; rw [List.getElem_append_right (by omega)]; simp [hlen0]
              rw [ha, hb] at hadj; exact hadj.symm
            have hhd0 : P0.head hP0_ne = w₀ := by
              rw [← hhd]; simp only [hP_eq, List.head_append_of_ne_nil hP0_ne]
            have hu_not_X : id u ∉ X := by
              have huP : id u ∈ (P.map id).toFinset := by
                rw [List.mem_toFinset, hP_eq]; simp
              exact Finset.disjoint_left.mp hdisj huP
            let X' : Finset (Fin B) := insert (id u) X
            have hX'card : X'.card ≤ 2 * k - (p + 2) := by
              have := Finset.card_insert_le (id u) X
              dsimp only [X']; omega
            have hdisj0 : Disjoint (P0.map id).toFinset X' := by
              rw [Finset.disjoint_right]
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxX
              · rw [List.mem_toFinset]; intro hm
                rcases List.mem_map.mp hm with ⟨a, ha, haEq⟩
                exact hu_not_P0 (hid haEq ▸ ha)
              · intro hm
                have hxP : x ∈ (P.map id).toFinset := by
                  rw [List.mem_toFinset] at hm ⊢
                  rw [hP_eq, List.map_append]; exact List.mem_append_left _ hm
                exact Finset.disjoint_left.mp hdisj hxP hxX
            obtain ⟨L0, hL0, hL0hd, hL0X'⟩ :=
              ih (by omega) w P0 hP0 hlen0 hhd0 rfl X' hX'card hdisj0
            obtain ⟨L0', hL0'f, hL0'hd, hL0'X'⟩ :=
              hfilt_rep p (by omega) w L0 hL0 hL0hd X' hX'card hL0X'
            have hu_not_L0' : id u ∉ L0' := fun h =>
              Finset.disjoint_left.mp hL0'X' (List.mem_toFinset.mpr h) (Finset.mem_insert_self _ _)
            rw [show stAt (p + 1) u = heavyPhaseUpd k n p (stAt p u) _ from
              evalPhases_succ _ _ _ _ _ p u]
            unfold heavyPhaseUpd
            simp only [hp, ↓reduceIte, hmyId p u]
            refine ⟨L0' ++ [id u], ?_, ?_, ?_⟩
            · rw [Finset.mem_image]
              refine ⟨(id w, L0'), Finset.mem_filter.mpr ⟨?_, hu_not_L0'⟩, rfl⟩
              rw [Finset.mem_biUnion]
              refine ⟨w, (G.mem_neighborFinset _ _).mpr huw, Finset.mem_image.mpr ⟨L0', ?_, ?_⟩⟩
              · rw [List.mem_toFinset]; dsimp only [heavyPhasePrep]; rw [Finset.mem_toList]
                exact hL0'f
              · exact Prod.ext (hmyId p w) rfl
            · cases L0' with
              | nil => simp at hL0'hd
              | cons a t => simpa using hL0'hd
            · rw [Finset.disjoint_left]
              intro x hx
              rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx0 | rfl
              · exact fun hxX =>
                  Finset.disjoint_left.mp hL0'X' (List.mem_toFinset.mpr hx0)
                    (Finset.mem_insert_of_mem hxX)
              · exact hu_not_X
        -- Final step at antipode `v = f (j₀ + k)` after phase `p = k - 2`!
        obtain ⟨P₁, P₂, hP₁, hP₂, hlen₁, hlen₂, hhd₁, hhd₂, hadj₁, hadj₂, hv₁, hv₂, hinter,
          _, _, _⟩ := exists_two_paths_of_cycleGraph_copy hk f j₀
        let v : V := f (j₀ + ⟨k, by omega⟩)
        let w1 := P₁.getLast hP₁.ne_nil
        let w2 := P₂.getLast hP₂.ne_nil
        let X1 : Finset (Fin B) := insert (id v) (P₂.tail.map id).toFinset
        have hX1_card : X1.card ≤ 2 * k - ((k - 2) + 2) := by
          have h1 := Finset.card_insert_le (id v) (P₂.tail.map id).toFinset
          have h2 := List.toFinset_card_le (P₂.tail.map id)
          simp only [List.length_map, List.length_tail, hlen₂] at h2
          dsimp only [X1]; omega
        have hP₂_cons : P₂ = w₀ :: P₂.tail := by
          cases P₂ with
          | nil => exact absurd rfl hP₂.ne_nil
          | cons a t => simp only [List.head_cons] at hhd₂; simp [w₀, hhd₂]
        have hdisj1 : Disjoint (P₁.map id).toFinset X1 := by
          rw [Finset.disjoint_right]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · rw [List.mem_toFinset]; intro hm
            rcases List.mem_map.mp hm with ⟨a, ha, haEq⟩
            have hav : a = v := hid haEq
            rw [hav] at ha; exact hv₁ ha
          · rw [List.mem_toFinset] at hx2 ⊢
            rcases List.mem_map.mp hx2 with ⟨b, hb, rfl⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨a, ha, haEq⟩
            have hab : a = b := hid haEq; subst hab
            have hba : a = w₀ := hinter a ha (List.mem_of_mem_tail hb)
            subst hba
            have hnd := hP₂.nodup; rw [hP₂_cons, List.nodup_cons] at hnd
            exact hnd.1 hb
        obtain ⟨L1_raw, hL1_raw, hL1_raw_hd, hL1_raw_X1⟩ :=
          hrep (k - 2) (by omega) w1 P₁ hP₁ (by omega) hhd₁ rfl X1 hX1_card hdisj1
        obtain ⟨L1, hL1f, hL1_hd, hL1X1⟩ :=
          hfilt_rep (k - 2) (by omega) w1 L1_raw hL1_raw hL1_raw_hd X1 hX1_card hL1_raw_X1
        -- Reconstruct length & nodup of `L1` from `hpath_sound`.
        have hL1_in : L1 ∈ (stAt (k - 2) w1).paths := heavyFilteredSet_subset k n (k - 2) _ hL1f
        rcases hpath_sound (k - 2) (by omega) w1 L1 hL1_in with ⟨Q1, hQ1, hQ1len, _, _, hQ1map⟩
        have hL1_cons : L1 = id w₀ :: L1.tail := by
          cases L1 with
          | nil => simp at hL1_hd
          | cons a t => simp only [List.head?_cons, Option.some.injEq] at hL1_hd; simp [hL1_hd]
        have hL1_nodup : L1.Nodup := by rw [← hQ1map]; exact hQ1.nodup.map hid
        -- Step 2: replace `P₂` by `L2` avoiding `X2 := {id v} ∪ L1.tail`.
        let X2 : Finset (Fin B) := insert (id v) L1.tail.toFinset
        have hX2_card : X2.card ≤ 2 * k - ((k - 2) + 2) := by
          have h1 := Finset.card_insert_le (id v) L1.tail.toFinset
          have h2 := List.toFinset_card_le L1.tail
          have hL1_len : L1.length = k := by rw [← hQ1map, List.length_map]; omega
          simp only [List.length_tail, hL1_len] at h2
          dsimp only [X2]; omega
        have hdisj2 : Disjoint (P₂.map id).toFinset X2 := by
          rw [Finset.disjoint_right]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxL1
          · rw [List.mem_toFinset]; intro hm
            rcases List.mem_map.mp hm with ⟨a, ha, haEq⟩
            have hav : a = v := hid haEq
            rw [hav] at ha; exact hv₂ ha
          · rw [List.mem_toFinset] at hxL1 ⊢
            intro hm
            rcases List.mem_map.mp hm with ⟨b, hb, rfl⟩
            rw [hP₂_cons, List.mem_cons] at hb
            rcases hb with rfl | hbt
            · rw [hL1_cons, List.nodup_cons] at hL1_nodup
              exact hL1_nodup.1 hxL1
            · exact Finset.disjoint_left.mp hL1X1
                (List.mem_toFinset.mpr (List.mem_of_mem_tail hxL1))
                (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hbt)))
        obtain ⟨L2_raw, hL2_raw, hL2_raw_hd, hL2_raw_X2⟩ :=
          hrep (k - 2) (by omega) w2 P₂ hP₂ (by omega) hhd₂ rfl X2 hX2_card hdisj2
        obtain ⟨L2, hL2f, hL2_hd, hL2X2⟩ :=
          hfilt_rep (k - 2) (by omega) w2 L2_raw hL2_raw hL2_raw_hd X2 hX2_card hL2_raw_X2
        -- Now `v` receives `L1` (from `w1`) and `L2` (from `w2`) at phase `k - 2`, and rejects!
        refine ⟨v, ?_⟩
        have hk_eq : k - 1 = (k - 2) + 1 := by omega
        have hst_end : stAt (k - 1) v = heavyPhaseUpd k n (k - 2) (stAt (k - 2) v)
            ((G.neighborFinset v).biUnion fun w =>
              (heavyPhasePrep k n (k - 2) (stAt (k - 2) w)).toFinset.image fun lst =>
                ((stAt (k - 2) w).myId, lst)) := by
          conv_lhs => rw [hk_eq]
          exact evalPhases_succ _ _ _ _ _ (k - 2) v
        rw [hst_end]
        unfold heavyPhaseUpd
        have hnotlt : ¬ (k - 2) + 1 < k - 1 := by omega
        simp only [hnotlt, ↓reduceIte, hmyId (k - 2) v, Bool.or_eq_true]
        right
        rw [detectsCycleFromPaths_eq_true]
        refine ⟨(id w1, L1), ?_, (id w2, L2), ?_, id w₀, hL1_hd, hL2_hd, ?_, ?_, ?_⟩
        · rw [Finset.mem_biUnion]
          refine ⟨w1, (G.mem_neighborFinset _ _).mpr hadj₁.symm, Finset.mem_image.mpr ⟨L1, ?_, ?_⟩⟩
          · rw [List.mem_toFinset]; dsimp only [heavyPhasePrep]; rw [Finset.mem_toList]; exact hL1f
          · exact Prod.ext (hmyId (k - 2) w1) rfl
        · rw [Finset.mem_biUnion]
          refine ⟨w2, (G.mem_neighborFinset _ _).mpr hadj₂.symm, Finset.mem_image.mpr ⟨L2, ?_, ?_⟩⟩
          · rw [List.mem_toFinset]; dsimp only [heavyPhasePrep]; rw [Finset.mem_toList]; exact hL2f
          · exact Prod.ext (hmyId (k - 2) w2) rfl
        · exact fun hm => Finset.disjoint_left.mp hL1X1 (List.mem_toFinset.mpr hm)
            (Finset.mem_insert_self _ _)
        · exact fun hm => Finset.disjoint_left.mp hL2X2 (List.mem_toFinset.mpr hm)
            (Finset.mem_insert_self _ _)
        · intro x hx1 hx2
          rw [hL1_cons, List.mem_cons] at hx1
          rcases hx1 with rfl | hx1t
          · rfl
          · exact absurd (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx1t))
              (Finset.disjoint_left.mp hL2X2 (List.mem_toFinset.mpr hx2))
  · -- Empty graph (`IsEmpty V`): both implications hold vacuously.
    exact ⟨fun ⟨v, _⟩ => hEmpty.elim v, fun ⟨f, _⟩ => hEmpty.elim (f ⟨0, by omega⟩)⟩

/-! ### Full Algorithm 2 (`alg_C2k`) and Main Theorem 1 (`theo:c2k`) -/

/-- Total round count of Algorithm 2 (`alg_C2k`): 2 degree-exchange rounds plus Phase 1 (light
cycles) plus Phase 2 (heavy cycles). -/
noncomputable def evenCycleRounds (k n : ℕ) : ℕ :=
  2 + lightFloodRounds k n + heavyFloodRounds k n

/-- Explicit leading constant `C_rounds(k)` for Algorithm 2 (`alg_C2k`). -/
def evenCycleRoundConst (k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 + 2 + 6 * (k : ℝ) ^ 2 * ((2 * k : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (2 * k)

/-- Combined state type of Algorithm 2 (`alg_C2k`). -/
abbrev EvenCycleState (k B : ℕ) : Type :=
  (DegreeInfo B × (DegreeInfo B × PhasedState B (LightFloodState B) k)) ×
    ((DegreeInfo B × LightFloodState B) × PhasedState B (HeavyFloodState B) (k - 1))

/-- Full Algorithm 2 (`alg_C2k`, `main.tex:286-333`) deciding `C_{2k}`-freeness in Broadcast
CONGEST with `BitVec (congestBitWidth B n)` messages on `BroadcastProtocol`. -/
noncomputable def evenCycleProtocol (k B n : ℕ) :
    BroadcastProtocol (Fin B) (EvenCycleState k B) (BitVec (congestBitWidth B n)) Decision :=
  let stage1 :=
    seqSameMsg (degreeExchangeProtocol B n) 2 (withSavedInput (lightFloodProtocol k B n))
  let stage2 :=
    (seqSameMsg stage1 (2 + lightFloodRounds k n)
      (withSavedInput ((heavyFloodProtocol k B n).comapInput Prod.fst))).mapOutput fun p =>
        if p.1.2.rejected || p.2.rejected then Decision.reject else Decision.accept
  mapMsg stage2 CongestMsg.encode CongestMsg.decode

/-- Explicit `O(n^{1 - 1/k})` round bound for Algorithm 2 (`alg_C2k`). -/
theorem evenCycleRounds_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (evenCycleRounds k n : ℝ) ≤ evenCycleRoundConst k * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  have h1 := lightCycleRounds_le hk hn
  have h2 := heavyFloodRounds_le hk hn
  rw [lightCycleRounds_eq] at h1
  unfold evenCycleRounds evenCycleRoundConst
  push_cast at h1 h2 ⊢
  linarith

/-- Correctness of Algorithm 2 (`alg_C2k`): for every `k ≥ 2`, finite `n`-vertex graph `G`, and
injective ID assignment `id : V → Fin B`, `evenCycleProtocol k B n` decides
`(cycleGraph (2 * k)).Free G` in `evenCycleRounds k n` Broadcast CONGEST rounds. -/
theorem evenCycleProtocol_decides {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k B n : ℕ} (hk : 2 ≤ k) (hn : Fintype.card V = n)
    (id : V → Fin B) (hid : Function.Injective id) :
    DecidesHFree (cycleGraph (2 * k)) G
      ((evenCycleProtocol k B n).run G id (evenCycleRounds k n)) := by
  rw [decidesHFree_iff_contained]
  let degInfo : V → DegreeInfo B := fun v =>
    { myId := id v
      myDeg := G.degree v
      nbrIds := (G.neighborFinset v).image id
      nbrInfo := (G.neighborFinset v).image fun w => (id w, G.degree w) }
  have hdeg : (degreeExchangeProtocol B n).run G id 2 = degInfo := by
    funext v; exact degreeExchangeProtocol_run G hn id hid v
  have hrun : ∀ v : V,
      (evenCycleProtocol k B n).run G id (evenCycleRounds k n) v = Decision.reject ↔
        ((lightFloodProtocol k B n).run G degInfo (lightFloodRounds k n) v).rejected = true ∨
        ((heavyFloodProtocol k B n).run G degInfo (heavyFloodRounds k n) v).rejected = true := by
    intro v
    unfold evenCycleProtocol evenCycleRounds
    rw [mapMsg_run _ _ _ CongestMsg.decode_encode, BroadcastProtocol.mapOutput_run,
      seqSameMsg_run, withSavedInput_run, BroadcastProtocol.comapInput_run]
    have hst1 : (seqSameMsg (degreeExchangeProtocol B n) 2
        (withSavedInput (lightFloodProtocol k B n))).run G id (2 + lightFloodRounds k n) =
        fun w =>
          (degInfo w, (lightFloodProtocol k B n).run G degInfo (lightFloodRounds k n) w) := by
      funext w
      rw [seqSameMsg_run, hdeg, withSavedInput_run]
    rw [hst1]
    have hcomp : Prod.fst ∘ (fun w =>
        (degInfo w, (lightFloodProtocol k B n).run G degInfo (lightFloodRounds k n) w)) = degInfo :=
      rfl
    rw [hcomp]
    cases ((lightFloodProtocol k B n).run G degInfo (lightFloodRounds k n) v).rejected <;>
      cases ((heavyFloodProtocol k B n).run G degInfo (heavyFloodRounds k n) v).rejected <;>
      simp
  have hlight := lightFloodProtocol_correct G hk hn id hid
  obtain ⟨hheavy_sound, hheavy_comp⟩ := heavyFloodProtocol_spec G hk hn id hid
  simp only [hrun]
  constructor
  · intro hC
    rcases (cycleGraph_isContained_iff_light_or_heavy G k).mp hC with hL | hH
    · rcases hlight.mp hL with ⟨v, hv⟩
      exact ⟨v, Or.inl hv⟩
    · rcases hheavy_comp hH with ⟨v, hv⟩
      exact ⟨v, Or.inr hv⟩
  · rintro ⟨v, hv | hv⟩
    · exact (cycleGraph_isContained_iff_light_or_heavy G k).mpr (Or.inl (hlight.mpr ⟨v, hv⟩))
    · exact hheavy_sound ⟨v, hv⟩

/-- **Theorem 1** (`theo:c2k`, `main.tex:96-98`): for every integer `k ≥ 2` and every polynomial
ID-space exponent `c ≥ 1`, there exist constants `C_rounds > 0` (depending only on `k`) and
`C_bits` (depending only on `c`) such that for every `n ≥ 1`, there is a deterministic
`BroadcastProtocol` over `BitVec b` messages with `b ≤ C_bits * (Nat.log 2 n + 1)` (`O(log n)`
bits per round) and round complexity `R ≤ C_rounds * n ^ (1 - 1 / k)` (`O(n^{1 - 1/k})` rounds)
that decides `C_{2k}`-freeness on every `n`-vertex simple graph `G` with injective node IDs in
`Fin (n ^ c)`. -/
theorem deterministic_even_cycle_detection_broadcast_congest
    {k : ℕ} (hk : 2 ≤ k) {c : ℕ} (hc : 1 ≤ c) :
    ∃ (C_rounds : ℝ) (C_bits : ℕ), 0 < C_rounds ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∃ (S : Type) (b R : ℕ)
          (P : BroadcastProtocol (Fin (n ^ c)) S (BitVec b) Decision),
          b ≤ C_bits * (Nat.log 2 n + 1) ∧
          (R : ℝ) ≤ C_rounds * (n : ℝ) ^ (1 - 1 / (k : ℝ)) ∧
          ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            Fintype.card V = n →
            ∀ (id : V → Fin (n ^ c)), Function.Injective id →
              DecidesHFree (cycleGraph (2 * k)) G (P.run G id R) := by
  refine ⟨evenCycleRoundConst k, 2 * c + 2, ?_, fun n hn => ?_⟩
  · unfold evenCycleRoundConst
    positivity
  · refine ⟨EvenCycleState k (n ^ c), congestBitWidth (n ^ c) n, evenCycleRounds k n,
      evenCycleProtocol k (n ^ c) n, congestBitWidth_poly_le hc, evenCycleRounds_le hk hn, ?_⟩
    intro V _ G _ hcard id hid
    exact evenCycleProtocol_decides G hk hcard id hid

/-! ### Non-vacuity witnesses on `C₄`, `C₅`, and `C₆` -/

/-- Non-vacuity witness: `evenCycleProtocol 2 4 4` rejects on `cycleGraph 4`. -/
theorem evenCycleProtocol_rejects_cycleGraph_four :
    ∃ v : Fin 4,
      (evenCycleProtocol 2 4 4).run (cycleGraph 4) id (evenCycleRounds 2 4) v =
        Decision.reject := by
  have hdec := evenCycleProtocol_decides (cycleGraph 4) (k := 2) (B := 4) (n := 4)
    le_rfl (Fintype.card_fin 4) id Function.injective_id
  exact ((decidesHFree_iff_contained _ _ _).mp hdec).mp (SimpleGraph.IsContained.refl _)

/-- `cycleGraph 5` is `C₄`-free. -/
theorem cycleGraph_five_free_four : (cycleGraph 4).Free (cycleGraph 5) := by
  rintro ⟨f⟩
  have hadj01 : (cycleGraph 5).Adj (f 0) (f 1) :=
    f.toHom.map_rel (by rw [cycleGraph_adj']; right; decide)
  have hadj12 : (cycleGraph 5).Adj (f 1) (f 2) :=
    f.toHom.map_rel (by rw [cycleGraph_adj']; right; decide)
  have hadj23 : (cycleGraph 5).Adj (f 2) (f 3) :=
    f.toHom.map_rel (by rw [cycleGraph_adj']; right; decide)
  have hadj30 : (cycleGraph 5).Adj (f 3) (f 0) :=
    f.toHom.map_rel (by rw [cycleGraph_adj']; right; decide)
  have hne02 : f 0 ≠ f 2 := fun h => by have := f.injective' h; revert this; decide
  have hne13 : f 1 ≠ f 3 := fun h => by have := f.injective' h; revert this; decide
  rw [cycleGraph_adj'] at hadj01 hadj12 hadj23 hadj30
  have hstep : ∀ a b : Fin 5, (a - b).val = 1 ∨ (b - a).val = 1 →
      b = a + 1 ∨ b = a - 1 := by
    intro a b h
    rcases h with h | h
    · right
      have h1 : a - b = 1 := Fin.ext h
      calc b = a - (a - b) := by abel
        _ = a - 1 := by rw [h1]
    · left
      have h1 : b - a = 1 := Fin.ext h
      calc b = a + (b - a) := by abel
        _ = a + 1 := by rw [h1]
  have s01 := hstep (f 0) (f 1) hadj01
  have s12 := hstep (f 1) (f 2) hadj12
  have s23 := hstep (f 2) (f 3) hadj23
  have s30 := hstep (f 3) (f 0) hadj30
  rcases s01 with h1 | h1 <;> rcases s12 with h2 | h2 <;> rcases s23 with h3 | h3
  · rw [h3, h2, h1] at s30
    rcases s30 with h4 | h4
    · have : (1 + 1 + 1 + 1 : Fin 5) = 0 := by
        calc (1 + 1 + 1 + 1 : Fin 5) = (f 0 + 1 + 1 + 1 + 1) - f 0 := by abel
          _ = f 0 - f 0 := by rw [← h4]
          _ = 0 := sub_self _
      exact absurd this (by decide)
    · have : (1 + 1 : Fin 5) = 0 := by
        calc (1 + 1 : Fin 5) = (f 0 + 1 + 1 + 1 - 1) - f 0 := by abel
          _ = f 0 - f 0 := by rw [← h4]
          _ = 0 := sub_self _
      exact absurd this (by decide)
  · exact hne13 (by rw [h3, h2]; abel)
  · exact hne02 (by rw [h2, h1]; abel)
  · exact hne02 (by rw [h2, h1]; abel)
  · exact hne02 (by rw [h2, h1]; abel)
  · exact hne02 (by rw [h2, h1]; abel)
  · exact hne13 (by rw [h3, h2]; abel)
  · rw [h3, h2, h1] at s30
    rcases s30 with h4 | h4
    · have : (1 + 1 : Fin 5) = 0 := by
        calc (1 + 1 : Fin 5) = f 0 - (f 0 - 1 - 1 - 1 + 1) := by abel
          _ = f 0 - f 0 := by rw [← h4]
          _ = 0 := sub_self _
      exact absurd this (by decide)
    · have : (1 + 1 + 1 + 1 : Fin 5) = 0 := by
        calc (1 + 1 + 1 + 1 : Fin 5) = f 0 - (f 0 - 1 - 1 - 1 - 1) := by abel
          _ = f 0 - f 0 := by rw [← h4]
          _ = 0 := sub_self _
      exact absurd this (by decide)

/-- Non-vacuity witness: `evenCycleProtocol 2 5 5` accepts at every vertex on `cycleGraph 5`. -/
theorem evenCycleProtocol_accepts_cycleGraph_five :
    ∀ v : Fin 5,
      (evenCycleProtocol 2 5 5).run (cycleGraph 5) id (evenCycleRounds 2 5) v =
        Decision.accept := by
  have hdec := (decidesHFree_iff_contained _ _ _).mp
    (evenCycleProtocol_decides (cycleGraph 5) (k := 2) (B := 5) (n := 5)
      le_rfl (Fintype.card_fin 5) id Function.injective_id)
  intro v
  cases h : (evenCycleProtocol 2 5 5).run (cycleGraph 5) id (evenCycleRounds 2 5) v with
  | accept => rfl
  | reject => exact absurd (hdec.mpr ⟨v, h⟩) cycleGraph_five_free_four

/-- Non-vacuity witness: `evenCycleProtocol 3 6 6` rejects on `cycleGraph 6`. -/
theorem evenCycleProtocol_rejects_cycleGraph_six :
    ∃ v : Fin 6,
      (evenCycleProtocol 3 6 6).run (cycleGraph 6) id (evenCycleRounds 3 6) v =
        Decision.reject := by
  have hdec := evenCycleProtocol_decides (cycleGraph 6) (k := 3) (B := 6) (n := 6)
    (by omega) (Fintype.card_fin 6) id Function.injective_id
  exact ((decidesHFree_iff_contained _ _ _).mp hdec).mp (SimpleGraph.IsContained.refl _)

end Papers.arxiv_2412_11195
