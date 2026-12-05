module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.LatencyPath
import Mathlib.Order.Prod.Lex.Basic

/-!
# Auxiliary Weighted Forest for Temporal Forests with Latencies (Section 4)

This module formalizes the latency auxiliary forest `ℱ(λ)`, `NextHop`, weighted level ancestor
`latWeightedLA`, and upward EA query correctness for temporal forests with latencies from
Section 4 of *Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`).

## Main definitions

* `LatNode`, `latAuxNodes`, `latAuxBlock`: nodes `(α, ℓ, v)` ordered lexicographically by arrival,
  departure, then vertex (`main.tex:508-511`).
* `nextHopLabel`, `extNextHopLabel`, `nextHop`: earliest-arrival tie-broken-by-max-departure next
  hop (`main.tex:516-517`).
* `latSigma`, `latEdgeWeight`, `latAuxForest`, `latWeightedLA`: parent partial function, red/blue
  weights, rooted auxiliary forest, and weighted level ancestor (`main.tex:514-529`).

## Main results

* `nextHopLabel_eq_iff_le_dep`, `nextHopLabel_mono`: persistence and monotonicity of `NextHop`
  (`main.tex:519, 527`).
* `latSigma_eq_some_cases`, `latSigma_wf`: red/blue edge dichotomy and acyclicity of `ℱ(λ)`.
* `lat_lemma_correctness_ea_query`: upward EA correctness via weighted level ancestor with
  latencies (`main.tex:546`).
-/

public section

namespace Papers.arxiv_2409_18750

/-! ### Latency Auxiliary Forest Nodes & Lexicographic Order (`main.tex:508-511`) -/

/-- A node `(α, ℓ, v)` of the latency auxiliary forest `ℱ(λ)` (`main.tex:508`), ordered
lexicographically by `(arrival, departure, vertex)` (`main.tex:510`). -/
@[ext]
structure LatNode (V : Type*) where
  /-- Arrival time `α` of the label `(ℓ, α) ∈ λ(e_v)`. -/
  arrival : ℤ
  /-- Departure time `ℓ` of the label `(ℓ, α) ∈ λ(e_v)`. -/
  departure : ℤ
  /-- Non-root endpoint `v` of edge `e_v = (v, p(v))`. -/
  vertex : V
  deriving DecidableEq

namespace LatNode

variable {V : Type*} [LinearOrder V]

/-- Lexicographic order on `LatNode V`: arrival, then departure, then vertex (`main.tex:510`). -/
instance instLinearOrder : LinearOrder (LatNode V) :=
  LinearOrder.lift'
    (fun a : LatNode V =>
      (toLex (a.arrival, toLex (a.departure, a.vertex)) : ℤ ×ₗ (ℤ ×ₗ V)))
    (fun a b h => by
      have h1 : a.arrival = b.arrival := congrArg (fun x => (ofLex x).1) h
      have h23 := congrArg (fun x => (ofLex x).2) h
      have h2 : a.departure = b.departure := congrArg (fun x => (ofLex x).1) h23
      have h3 : a.vertex = b.vertex := congrArg (fun x => (ofLex x).2) h23
      exact LatNode.ext h1 h2 h3)

theorem le_iff {a b : LatNode V} :
    a ≤ b ↔ a.arrival < b.arrival ∨
      (a.arrival = b.arrival ∧
        (a.departure < b.departure ∨ (a.departure = b.departure ∧ a.vertex ≤ b.vertex))) := by
  change (toLex (a.arrival, toLex (a.departure, a.vertex)) : ℤ ×ₗ (ℤ ×ₗ V)) ≤
    toLex (b.arrival, toLex (b.departure, b.vertex)) ↔ _
  rw [Prod.Lex.le_iff, Prod.Lex.le_iff]
  simp only [ofLex_toLex]

theorem lt_iff {a b : LatNode V} :
    a < b ↔ a.arrival < b.arrival ∨
      (a.arrival = b.arrival ∧
        (a.departure < b.departure ∨ (a.departure = b.departure ∧ a.vertex < b.vertex))) := by
  change (toLex (a.arrival, toLex (a.departure, a.vertex)) : ℤ ×ₗ (ℤ ×ₗ V)) <
    toLex (b.arrival, toLex (b.departure, b.vertex)) ↔ _
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
  simp only [ofLex_toLex]

theorem arrival_le_of_le {a b : LatNode V} (h : a ≤ b) : a.arrival ≤ b.arrival := by
  rcases le_iff.mp h with h1 | ⟨h1, _⟩ <;> omega

theorem arrival_le_of_lt {a b : LatNode V} (h : a < b) : a.arrival ≤ b.arrival :=
  arrival_le_of_le (le_of_lt h)

end LatNode

/-! ### Auxiliary Nodes, Blocks, and `NextHop` (`main.tex:508-529`) -/

section LatencyAuxConstruction

variable {V : Type*} [LinearOrder V]

/-- Node set `V(ℱ(λ))`: one node `⟨α, ℓ, v⟩` per active vertex `v` and `(ℓ, α) ∈ λ(e_v)`. -/
def latAuxNodes (F : LatencyTemporalForest V) : Finset (LatNode V) :=
  F.forest.verts.biUnion (fun u => (F.labels u).image (fun p => ⟨p.2, p.1, u⟩))

theorem mem_latAuxNodes_iff (F : LatencyTemporalForest V) {a : LatNode V} :
    a ∈ latAuxNodes F ↔
      a.vertex ∈ F.forest.verts ∧ (a.departure, a.arrival) ∈ F.labels a.vertex := by
  unfold latAuxNodes
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, ha⟩
    rw [Finset.mem_image] at ha
    rcases ha with ⟨⟨ℓ, α⟩, hℓ, rfl⟩
    exact ⟨hu, hℓ⟩
  · rintro ⟨hu, hℓ⟩
    exact ⟨a.vertex, hu, Finset.mem_image.mpr ⟨(a.departure, a.arrival), hℓ, rfl⟩⟩

theorem lat_parent_ne_none_of_mem (F : LatencyTemporalForest V) {a : LatNode V}
    (ha : a ∈ latAuxNodes F) : F.forest.parent a.vertex ≠ none := by
  intro hp
  have hmem := (mem_latAuxNodes_iff F).mp ha
  rw [F.labels_empty_of_root a.vertex hp] at hmem
  exact Finset.notMem_empty _ hmem.2

theorem latAuxNodes_card (F : LatencyTemporalForest V) :
    (latAuxNodes F).card = F.totalLabels := by
  rw [F.totalLabels_eq]
  unfold latAuxNodes
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ ?_
    intro ⟨ℓ₁, α₁⟩ ⟨ℓ₂, α₂⟩ h
    have hα : α₁ = α₂ := congrArg LatNode.arrival h
    have hℓ : ℓ₁ = ℓ₂ := congrArg LatNode.departure h
    exact Prod.ext hℓ hα
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_image] at ha₁ ha₂
    rcases ha₁ with ⟨_, _, rfl⟩
    rcases ha₂ with ⟨_, _, heq⟩
    exact huv (congrArg LatNode.vertex heq).symm

/-- Block `ℬ_v(λ)`: all nodes `⟨α, ℓ, u⟩ ∈ V(ℱ(λ))` with `p(u) = v` (`main.tex:509`). -/
def latAuxBlock (F : LatencyTemporalForest V) (v : V) : Finset (LatNode V) :=
  (latAuxNodes F).filter (fun a => F.forest.parent a.vertex = some v)

theorem mem_latAuxBlock_iff (F : LatencyTemporalForest V) {v : V} {a : LatNode V} :
    a ∈ latAuxBlock F v ↔
      F.forest.parent a.vertex = some v ∧ (a.departure, a.arrival) ∈ F.labels a.vertex := by
  unfold latAuxBlock
  rw [Finset.mem_filter, mem_latAuxNodes_iff]
  constructor
  · rintro ⟨⟨_, hℓ⟩, hp⟩; exact ⟨hp, hℓ⟩
  · rintro ⟨hp, hℓ⟩; exact ⟨⟨F.forest.mem_of_parent_some hp, hℓ⟩, hp⟩

theorem mem_latAuxNodes_of_mem_latAuxBlock (F : LatencyTemporalForest V) {v : V} {a : LatNode V}
    (ha : a ∈ latAuxBlock F v) : a ∈ latAuxNodes F := by
  unfold latAuxBlock at ha; exact (Finset.mem_filter.mp ha).1

/-- Optimal next-hop label `(ℓ', α') ∈ S` reachable from arrival time `t : ℤ`: minimizes `α'`
among pairs with `t ≤ ℓ'`, breaking ties in favor of largest `ℓ'` (`main.tex:516-517`). -/
def nextHopLabel (S : Finset (ℤ × ℤ)) (t : ℤ) : Option (ℤ × ℤ) :=
  let minArr : Option ℤ :=
    WithTop.recTopCoe (none : Option ℤ) some (((S.filter (fun p => t ≤ p.1)).image Prod.snd).min)
  match minArr with
  | none => none
  | some α' =>
    WithBot.recBotCoe (none : Option (ℤ × ℤ)) (fun ℓ' => some (ℓ', α'))
      (((S.filter (fun p => t ≤ p.1 ∧ p.2 = α')).image Prod.fst).max)

theorem nextHopLabel_eq_none_iff {S : Finset (ℤ × ℤ)} {t : ℤ} :
    nextHopLabel S t = none ↔ ∀ p ∈ S, p.1 < t := by
  unfold nextHopLabel
  cases hmin : ((S.filter (fun p => t ≤ p.1)).image Prod.snd).min with
  | top =>
    simp only [WithTop.recTopCoe_top, true_iff]
    rw [Finset.min_eq_top, Finset.image_eq_empty, Finset.filter_eq_empty_iff] at hmin
    intro p hp; exact lt_of_not_ge (hmin hp)
  | coe α' =>
    simp only [WithTop.recTopCoe_coe]
    have hα := Finset.mem_of_min hmin
    rw [Finset.mem_image] at hα
    rcases hα with ⟨p₀, hp₀, rfl⟩
    rw [Finset.mem_filter] at hp₀
    have hne : ((S.filter (fun p => t ≤ p.1 ∧ p.2 = p₀.2)).image Prod.fst).Nonempty :=
      ⟨p₀.1, Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀.1, hp₀.2, rfl⟩, rfl⟩⟩
    obtain ⟨ℓ', hmax⟩ := Finset.max_of_nonempty hne
    rw [hmax]
    simp only [WithBot.recBotCoe_coe, reduceCtorEq, false_iff, not_forall, not_lt]
    exact ⟨p₀, hp₀.1, hp₀.2⟩

theorem nextHopLabel_eq_some_iff {S : Finset (ℤ × ℤ)} {t ℓ' α' : ℤ} :
    nextHopLabel S t = some (ℓ', α') ↔
      (ℓ', α') ∈ S ∧ t ≤ ℓ' ∧
      (∀ q ∈ S, t ≤ q.1 → α' ≤ q.2) ∧
      (∀ q ∈ S, t ≤ q.1 → q.2 = α' → q.1 ≤ ℓ') := by
  unfold nextHopLabel
  cases hmin : ((S.filter (fun p => t ≤ p.1)).image Prod.snd).min with
  | top =>
    simp only [WithTop.recTopCoe_top, reduceCtorEq, false_iff]
    rintro ⟨hmem, hle, _, _⟩
    rw [Finset.min_eq_top, Finset.image_eq_empty, Finset.filter_eq_empty_iff] at hmin
    exact hmin hmem hle
  | coe α₀ =>
    simp only [WithTop.recTopCoe_coe]
    have hα₀ := Finset.mem_of_min hmin
    rw [Finset.mem_image] at hα₀
    rcases hα₀ with ⟨p₀, hp₀, rfl⟩
    rw [Finset.mem_filter] at hp₀
    have hne : ((S.filter (fun p => t ≤ p.1 ∧ p.2 = p₀.2)).image Prod.fst).Nonempty :=
      ⟨p₀.1, Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀.1, hp₀.2, rfl⟩, rfl⟩⟩
    obtain ⟨ℓ₀, hmax⟩ := Finset.max_of_nonempty hne
    rw [hmax]
    simp only [WithBot.recBotCoe_coe, Option.some.injEq, Prod.mk.injEq]
    have hℓ₀ := Finset.mem_of_max hmax
    rw [Finset.mem_image] at hℓ₀
    rcases hℓ₀ with ⟨q₀, hq₀, rfl⟩
    rw [Finset.mem_filter] at hq₀
    constructor
    · rintro ⟨rfl, rfl⟩
      have hqeq : (q₀.1, p₀.2) = q₀ := Prod.ext rfl hq₀.2.2.symm
      refine ⟨hqeq.symm ▸ hq₀.1, hq₀.2.1, fun q hq hqt => ?_, fun q hq hqt hqa => ?_⟩
      · exact Finset.min_le_of_eq
          (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqt⟩, rfl⟩) hmin
      · exact Finset.le_max_of_eq
          (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqt, hqa⟩, rfl⟩) hmax
    · rintro ⟨hmem, hle, hmin_p, hmax_p⟩
      have hαeq : p₀.2 = α' := le_antisymm
        (Finset.min_le_of_eq
          (Finset.mem_image.mpr ⟨(ℓ', α'), Finset.mem_filter.mpr ⟨hmem, hle⟩, rfl⟩) hmin)
        (hmin_p p₀ hp₀.1 hp₀.2)
      refine ⟨le_antisymm (hmax_p q₀ hq₀.1 hq₀.2.1 (hq₀.2.2.trans hαeq)) ?_, hαeq⟩
      exact Finset.le_max_of_eq
        (Finset.mem_image.mpr ⟨(ℓ', α'), Finset.mem_filter.mpr ⟨hmem, hle, hαeq.symm⟩, rfl⟩) hmax

/-- Extended next-hop label accepting `t : ExtInt` (`⊥`, `ofInt z`, `⊤`). -/
def extNextHopLabel (S : Finset (ℤ × ℤ)) (t : ExtInt) : Option (ℤ × ℤ) :=
  match t with
  | ⊤ => none
  | (⊥ : WithBot ℤ) =>
    let minArr : Option ℤ := WithTop.recTopCoe (none : Option ℤ) some ((S.image Prod.snd).min)
    match minArr with
    | none => none
    | some α' =>
      WithBot.recBotCoe (none : Option (ℤ × ℤ)) (fun ℓ' => some (ℓ', α'))
        (((S.filter (fun p => p.2 = α')).image Prod.fst).max)
  | ((z : ℤ) : WithBot ℤ) => nextHopLabel S z

theorem extNextHopLabel_ofInt (S : Finset (ℤ × ℤ)) (z : ℤ) :
    extNextHopLabel S (ofInt z) = nextHopLabel S z := by
  unfold extNextHopLabel; rfl

theorem extNextHopLabel_top (S : Finset (ℤ × ℤ)) : extNextHopLabel S ⊤ = none := by
  unfold extNextHopLabel; rfl

theorem extNextHopLabel_eq_some_iff {S : Finset (ℤ × ℤ)} {t : ExtInt} {ℓ' α' : ℤ} :
    extNextHopLabel S t = some (ℓ', α') ↔
      (ℓ', α') ∈ S ∧ t ≤ ofInt ℓ' ∧
      (∀ q ∈ S, t ≤ ofInt q.1 → α' ≤ q.2) ∧
      (∀ q ∈ S, t ≤ ofInt q.1 → q.2 = α' → q.1 ≤ ℓ') := by
  cases t using extInt_cases with
  | htop =>
    simp only [extNextHopLabel_top, reduceCtorEq, false_iff]
    rintro ⟨_, hle, _, _⟩
    exact ofInt_ne_top ℓ' (top_le_iff.mp hle)
  | hfin z =>
    rw [extNextHopLabel_ofInt, nextHopLabel_eq_some_iff]
    simp only [ofInt_le_ofInt]
  | hbot =>
    unfold extNextHopLabel
    change (let minArr : Option ℤ := WithTop.recTopCoe none some ((S.image Prod.snd).min)
      match minArr with
      | none => none
      | some α₀ => WithBot.recBotCoe (none : Option (ℤ × ℤ)) (fun ℓ₀ => some (ℓ₀, α₀))
          (((S.filter (fun p => p.2 = α₀)).image Prod.fst).max)) = some (ℓ', α') ↔ _
    cases hmin : (S.image Prod.snd).min with
    | top =>
      simp only [WithTop.recTopCoe_top, reduceCtorEq, false_iff]
      rintro ⟨hmem, _, _, _⟩
      rw [Finset.min_eq_top, Finset.image_eq_empty] at hmin
      rw [hmin] at hmem; exact Finset.notMem_empty _ hmem
    | coe α₀ =>
      simp only [WithTop.recTopCoe_coe]
      have hα₀ := Finset.mem_of_min hmin
      rw [Finset.mem_image] at hα₀
      rcases hα₀ with ⟨p₀, hp₀, rfl⟩
      have hne : ((S.filter (fun p => p.2 = p₀.2)).image Prod.fst).Nonempty :=
        ⟨p₀.1, Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩, rfl⟩⟩
      obtain ⟨ℓ₀, hmax⟩ := Finset.max_of_nonempty hne
      rw [hmax]
      simp only [WithBot.recBotCoe_coe, Option.some.injEq, Prod.mk.injEq]
      have hℓ₀ := Finset.mem_of_max hmax
      rw [Finset.mem_image] at hℓ₀
      rcases hℓ₀ with ⟨q₀, hq₀, rfl⟩
      rw [Finset.mem_filter] at hq₀
      constructor
      · rintro ⟨rfl, rfl⟩
        have hqeq : (q₀.1, p₀.2) = q₀ := Prod.ext rfl hq₀.2.symm
        refine ⟨hqeq.symm ▸ hq₀.1, bot_le, fun q hq _ => ?_, fun q hq _ hqa => ?_⟩
        · exact Finset.min_le_of_eq (Finset.mem_image.mpr ⟨q, hq, rfl⟩) hmin
        · exact Finset.le_max_of_eq
            (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqa⟩, rfl⟩) hmax
      · rintro ⟨hmem, _, hmin_p, hmax_p⟩
        have hαeq : p₀.2 = α' := le_antisymm
          (Finset.min_le_of_eq (Finset.mem_image.mpr ⟨(ℓ', α'), hmem, rfl⟩) hmin)
          (hmin_p p₀ hp₀ bot_le)
        refine ⟨le_antisymm (hmax_p q₀ hq₀.1 bot_le (hq₀.2.trans hαeq)) ?_, hαeq⟩
        exact Finset.le_max_of_eq
          (Finset.mem_image.mpr ⟨(ℓ', α'), Finset.mem_filter.mpr ⟨hmem, hαeq.symm⟩, rfl⟩) hmax

theorem extNextHopLabel_eq_none_iff {S : Finset (ℤ × ℤ)} {t : ExtInt} :
    extNextHopLabel S t = none ↔ ∀ p ∈ S, ofInt p.1 < t := by
  cases t using extInt_cases with
  | htop =>
    simp only [extNextHopLabel_top, true_iff]
    intro p _; exact ofInt_lt_top p.1
  | hfin z =>
    rw [extNextHopLabel_ofInt, nextHopLabel_eq_none_iff]
    simp only [ofInt_lt_ofInt]
  | hbot =>
    unfold extNextHopLabel
    change (let minArr : Option ℤ := WithTop.recTopCoe none some ((S.image Prod.snd).min)
      match minArr with
      | none => none
      | some α' => WithBot.recBotCoe (none : Option (ℤ × ℤ)) (fun ℓ' => some (ℓ', α'))
          (((S.filter (fun p => p.2 = α')).image Prod.fst).max)) = none ↔ _
    cases hmin : (S.image Prod.snd).min with
    | top =>
      simp only [WithTop.recTopCoe_top, true_iff]
      rw [Finset.min_eq_top, Finset.image_eq_empty] at hmin
      intro p hp; rw [hmin] at hp; exact (Finset.notMem_empty _ hp).elim
    | coe α' =>
      simp only [WithTop.recTopCoe_coe]
      have hα := Finset.mem_of_min hmin
      rw [Finset.mem_image] at hα
      rcases hα with ⟨p₀, hp₀, rfl⟩
      have hne : ((S.filter (fun p => p.2 = p₀.2)).image Prod.fst).Nonempty :=
        ⟨p₀.1, Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩, rfl⟩⟩
      obtain ⟨ℓ', hmax⟩ := Finset.max_of_nonempty hne
      rw [hmax]
      simp only [WithBot.recBotCoe_coe, reduceCtorEq, false_iff, not_forall]
      exact ⟨p₀, hp₀, not_lt_of_ge bot_le⟩

theorem latEdgeNext_eq_top_iff_extNextHopLabel (F : LatencyTemporalForest V) {u p : V}
    (hp : F.forest.parent u = some p) (t : ExtInt) :
    latEdgeNext F u p t = ⊤ ↔ extNextHopLabel (F.labels u) t = none := by
  rw [latEdgeNext_eq_top_iff, extNextHopLabel_eq_none_iff, F.edgeLabels_of_parent hp]

theorem latEdgeNext_of_extNextHopLabel (F : LatencyTemporalForest V) {u p : V}
    (hp : F.forest.parent u = some p) {t : ExtInt} {ℓ' α' : ℤ}
    (h : extNextHopLabel (F.labels u) t = some (ℓ', α')) :
    latEdgeNext F u p t = ofInt α' := by
  obtain ⟨hmem, hle, hmin, _⟩ := extNextHopLabel_eq_some_iff.mp h
  rw [latEdgeNext_eq_ofInt_iff, F.edgeLabels_of_parent hp]
  exact ⟨⟨(ℓ', α'), hmem, hle, rfl⟩, hmin⟩

/-- Key persistence observation (`main.tex:519, 527`): if `t₁ ≤ t₂` and `nextHopLabel S t₁ = some
(ℓ', α')`, then `nextHopLabel S t₂ = some (ℓ', α')` iff `t₂ ≤ ℓ'`. -/
theorem nextHopLabel_eq_iff_le_dep {S : Finset (ℤ × ℤ)} {t₁ t₂ ℓ' α' : ℤ} (ht : t₁ ≤ t₂)
    (h1 : nextHopLabel S t₁ = some (ℓ', α')) :
    nextHopLabel S t₂ = some (ℓ', α') ↔ t₂ ≤ ℓ' := by
  obtain ⟨hmem, _, hmin, hmax⟩ := nextHopLabel_eq_some_iff.mp h1
  constructor
  · intro h2; exact (nextHopLabel_eq_some_iff.mp h2).2.1
  · intro hle
    exact nextHopLabel_eq_some_iff.mpr
      ⟨hmem, hle, fun q hq hqt => hmin q hq (ht.trans hqt),
        fun q hq hqt hqa => hmax q hq (ht.trans hqt) hqa⟩

/-- Monotonicity of `nextHopLabel` (`main.tex:519`): increasing the arrival time either leaves the
next-hop label unchanged (when `t₂ ≤ ℓ₁`) or strictly increases its arrival time (`α₁ < α₂`). -/
theorem nextHopLabel_mono {S : Finset (ℤ × ℤ)} {t₁ t₂ ℓ₁ α₁ ℓ₂ α₂ : ℤ} (ht : t₁ ≤ t₂)
    (h1 : nextHopLabel S t₁ = some (ℓ₁, α₁)) (h2 : nextHopLabel S t₂ = some (ℓ₂, α₂)) :
    (α₁ = α₂ ∧ ℓ₁ = ℓ₂) ∨ α₁ < α₂ := by
  by_cases hle : t₂ ≤ ℓ₁
  · have heq := (nextHopLabel_eq_iff_le_dep ht h1).mpr hle
    rw [heq, Option.some.injEq, Prod.mk.injEq] at h2
    exact Or.inl ⟨h2.2, h2.1⟩
  · right
    obtain ⟨_, _, hmin₁, hmax₁⟩ := nextHopLabel_eq_some_iff.mp h1
    obtain ⟨hmem₂, ht₂, _, _⟩ := nextHopLabel_eq_some_iff.mp h2
    have hαle : α₁ ≤ α₂ := hmin₁ (ℓ₂, α₂) hmem₂ (ht.trans ht₂)
    rcases lt_or_eq_of_le hαle with hlt | heq
    · exact hlt
    · exfalso
      have hℓle : ℓ₂ ≤ ℓ₁ := hmax₁ (ℓ₂, α₂) hmem₂ (ht.trans ht₂) heq.symm
      omega

/-- `NextHop(α, ℓ, u)` in `ℱ(λ)` (`main.tex:516-517`): defined when `p(u) = some v` and `v` is not
a root. -/
def nextHop (F : LatencyTemporalForest V) (a : LatNode V) : Option (LatNode V) :=
  match F.forest.parent a.vertex with
  | none => none
  | some v =>
    match F.forest.parent v with
    | none => none
    | some _ =>
      match nextHopLabel (F.labels v) a.arrival with
      | none => none
      | some (ℓ', α') => some ⟨α', ℓ', v⟩

/-- Parent partial function `σ_u(α, ℓ, λ)` of the latency auxiliary forest `ℱ(λ)`
(`main.tex:514-529`). -/
def latSigma (F : LatencyTemporalForest V) (a : LatNode V) : Option (LatNode V) :=
  if _ : a ∈ latAuxNodes F then
    match F.forest.parent a.vertex with
    | none => none
    | some v =>
      let sSucc := finsetStrictSucc (latAuxBlock F v) a
      match F.forest.parent v with
      | none => sSucc
      | some _ =>
        match sSucc, nextHopLabel (F.labels v) a.arrival with
        | none, none => none
        | none, some (ℓ', α') => some ⟨α', ℓ', v⟩
        | some b, none => some b
        | some b, some (ℓ', α') => if b.arrival ≤ ℓ' then some b else some ⟨α', ℓ', v⟩
  else none

/-- Edge weight in latency `ℱ(λ)`: `0` for red intra-block edges, `1` for blue inter-block edges. -/
def latEdgeWeight (F : LatencyTemporalForest V) (a b : LatNode V) : ℕ :=
  if F.forest.parent a.vertex = F.forest.parent b.vertex then 0 else 1

theorem latSigma_of_notMem (F : LatencyTemporalForest V) {a : LatNode V} (ha : a ∉ latAuxNodes F) :
    latSigma F a = none := by
  unfold latSigma; simp [ha]

theorem latSigma_of_parent_none (F : LatencyTemporalForest V) {a : LatNode V}
    (hp : F.forest.parent a.vertex = none) : latSigma F a = none := by
  unfold latSigma; split_ifs <;> simp [hp]

theorem latSigma_of_parent_root (F : LatencyTemporalForest V) {a : LatNode V} {v : V}
    (ha : a ∈ latAuxNodes F) (hp : F.forest.parent a.vertex = some v)
    (hpv : F.forest.parent v = none) :
    latSigma F a = finsetStrictSucc (latAuxBlock F v) a := by
  unfold latSigma; simp only [ha, ↓reduceDIte, hp, hpv]

theorem latSigma_of_parent_nonroot (F : LatencyTemporalForest V) {a : LatNode V} {v pv : V}
    (ha : a ∈ latAuxNodes F) (hp : F.forest.parent a.vertex = some v)
    (hpv : F.forest.parent v = some pv) :
    latSigma F a =
      match finsetStrictSucc (latAuxBlock F v) a, nextHopLabel (F.labels v) a.arrival with
      | none, none => none
      | none, some (ℓ', α') => some ⟨α', ℓ', v⟩
      | some b, none => some b
      | some b, some (ℓ', α') => if b.arrival ≤ ℓ' then some b else some ⟨α', ℓ', v⟩ := by
  unfold latSigma; simp only [ha, ↓reduceDIte, hp, hpv]
  cases finsetStrictSucc (latAuxBlock F v) a <;> cases nextHopLabel (F.labels v) a.arrival <;> rfl

theorem latEdgeWeight_eq (F : LatencyTemporalForest V) (a b : LatNode V) :
    latEdgeWeight F a b = if F.forest.parent a.vertex = F.forest.parent b.vertex then 0 else 1 := by
  unfold latEdgeWeight; rfl

theorem latSigma_mem (F : LatencyTemporalForest V) {a b : LatNode V}
    (h : latSigma F a = some b) : b ∈ latAuxNodes F := by
  unfold latSigma at h
  split_ifs at h with ha
  cases hp : F.forest.parent a.vertex with
  | none => simp [hp] at h
  | some v =>
    simp only [hp] at h
    cases hpv : F.forest.parent v with
    | none =>
      simp only [hpv] at h
      exact (Finset.mem_filter.mp (finsetStrictSucc_eq_some_iff.mp h).1).1
    | some pv =>
      simp only [hpv] at h
      cases hs : finsetStrictSucc (latAuxBlock F v) a with
      | none =>
        cases hnh : nextHopLabel (F.labels v) a.arrival with
        | none => simp [hs, hnh] at h
        | some p =>
          rcases p with ⟨ℓ', α'⟩
          simp only [hs, hnh, Option.some.injEq] at h
          subst h
          exact (mem_latAuxNodes_iff F).mpr
            ⟨F.forest.parent_mem hp, (nextHopLabel_eq_some_iff.mp hnh).1⟩
      | some c =>
        have hc := (Finset.mem_filter.mp (finsetStrictSucc_eq_some_iff.mp hs).1).1
        cases hnh : nextHopLabel (F.labels v) a.arrival with
        | none => simp only [hs, hnh, Option.some.injEq] at h; subst h; exact hc
        | some p =>
          rcases p with ⟨ℓ', α'⟩
          simp only [hs, hnh] at h
          split_ifs at h with hle
          · simp only [Option.some.injEq] at h; subst h; exact hc
          · simp only [Option.some.injEq] at h; subst h
            exact (mem_latAuxNodes_iff F).mpr
              ⟨F.forest.parent_mem hp, (nextHopLabel_eq_some_iff.mp hnh).1⟩

/-- Dichotomy for an edge `a → b` in latency `ℱ(λ)`: either a weight-0 red intra-block edge to
`finsetStrictSucc (latAuxBlock F v) a`, or a weight-1 blue inter-block edge to `nextHop F a`. -/
theorem latSigma_eq_some_cases (F : LatencyTemporalForest V) {a b : LatNode V}
    (h : latSigma F a = some b) :
    ∃ v, F.forest.parent a.vertex = some v ∧ a ∈ latAuxBlock F v ∧
      ((b ∈ latAuxBlock F v ∧ a < b ∧ finsetStrictSucc (latAuxBlock F v) a = some b ∧
          latEdgeWeight F a b = 0 ∧
          (F.forest.parent v ≠ none →
            ∀ ℓ' α', nextHopLabel (F.labels v) a.arrival = some (ℓ', α') → b.arrival ≤ ℓ')) ∨
       (b.vertex = v ∧ F.forest.parent v ≠ none ∧
          nextHopLabel (F.labels v) a.arrival = some (b.departure, b.arrival) ∧
          latEdgeWeight F a b = 1 ∧
          ∀ c, finsetStrictSucc (latAuxBlock F v) a = some c → b.departure < c.arrival)) := by
  have ha : a ∈ latAuxNodes F := by
    by_contra hna; rw [latSigma_of_notMem F hna] at h; cases h
  unfold latSigma at h
  simp only [ha, ↓reduceDIte] at h
  rcases hpa : F.forest.parent a.vertex with _ | v
  · simp [hpa] at h
  · simp only [hpa] at h
    have haB : a ∈ latAuxBlock F v :=
      (mem_latAuxBlock_iff F).mpr ⟨hpa, ((mem_latAuxNodes_iff F).mp ha).2⟩
    refine ⟨v, rfl, haB, ?_⟩
    rcases hpv : F.forest.parent v with _ | pv
    · simp only [hpv] at h
      have hs := finsetStrictSucc_eq_some_iff.mp h
      have hbp : F.forest.parent b.vertex = some v := ((mem_latAuxBlock_iff F).mp hs.1).1
      refine Or.inl ⟨hs.1, hs.2.1, h, ?_, fun hne => (hne rfl).elim⟩
      unfold latEdgeWeight; simp [hpa, hbp]
    · simp only [hpv] at h
      rcases hs : finsetStrictSucc (latAuxBlock F v) a with _ | c
      · rcases hnh : nextHopLabel (F.labels v) a.arrival with _ | ⟨ℓ', α'⟩
        · simp [hs, hnh] at h
        · simp only [hs, hnh, Option.some.injEq] at h
          subst h
          have hne_p : F.forest.parent a.vertex ≠ F.forest.parent v := by
            rw [hpa, hpv]
            intro heq; exact F.forest.parent_ne_self hpv (Option.some.inj heq)
          refine Or.inr ⟨rfl, by simp, rfl, ?_, fun _ hc => by cases hc⟩
          unfold latEdgeWeight; simp [hne_p]
      · have hcs := finsetStrictSucc_eq_some_iff.mp hs
        have hcp : F.forest.parent c.vertex = some v := ((mem_latAuxBlock_iff F).mp hcs.1).1
        rcases hnh : nextHopLabel (F.labels v) a.arrival with _ | ⟨ℓ', α'⟩
        · simp only [hs, hnh, Option.some.injEq] at h
          subst h
          refine Or.inl ⟨hcs.1, hcs.2.1, rfl, ?_, fun _ _ _ h' => by cases h'⟩
          unfold latEdgeWeight; simp [hpa, hcp]
        · simp only [hs, hnh] at h
          split_ifs at h with hle
          · simp only [Option.some.injEq] at h; subst h
            refine Or.inl ⟨hcs.1, hcs.2.1, rfl, ?_, fun _ _ _ h' => ?_⟩
            · unfold latEdgeWeight; simp [hpa, hcp]
            · have hpair := Option.some.inj h'
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              exact hle
          · simp only [Option.some.injEq] at h; subst h
            have hne_p : F.forest.parent a.vertex ≠ F.forest.parent v := by
              rw [hpa, hpv]
              intro heq; exact F.forest.parent_ne_self hpv (Option.some.inj heq)
            refine Or.inr ⟨rfl, by simp, rfl, ?_, fun c' hc' => ?_⟩
            · unfold latEdgeWeight; simp [hne_p]
            · have hcc := Option.some.inj hc'; subst hcc; dsimp only; omega

/-- Acyclicity of `latSigma F`: every parent step strictly decreases `(depth, #larger-in-block)`. -/
theorem latSigma_wf (F : LatencyTemporalForest V) :
    WellFounded (fun b a => latSigma F a = some b) := by
  let measure : LatNode V → ℕ ×ₗ ℕ := fun a =>
    toLex (F.forest.depth a.vertex,
      match F.forest.parent a.vertex with
      | none => 0
      | some v => ((latAuxBlock F v).filter (fun x => a < x)).card)
  refine InvImage.wf measure (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) |>.mono ?_
  intro b a h
  obtain ⟨v, hp, _, hred | hblue⟩ := latSigma_eq_some_cases F h
  · rcases hred with ⟨hbB, hab, _, _, _⟩
    have hbp : F.forest.parent b.vertex = some v := ((mem_latAuxBlock_iff F).mp hbB).1
    have hd : F.forest.depth b.vertex = F.forest.depth a.vertex := by
      rw [F.forest.depth_eq_succ_of_parent_some hbp, F.forest.depth_eq_succ_of_parent_some hp]
    change Prod.Lex (· < ·) (· < ·) (measure b) (measure a)
    dsimp only [measure]
    rw [hp, hbp, hd]
    refine Prod.Lex.right _ (Finset.card_lt_card ?_)
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨b, Finset.mem_filter.mpr ⟨hbB, hab⟩, by simp⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hab hx.2⟩
  · rcases hblue with ⟨hbv, _, _, _, _⟩
    change Prod.Lex (· < ·) (· < ·) (measure b) (measure a)
    dsimp only [measure]
    rw [hbv]
    exact Prod.Lex.left _ _ (F.forest.depth_lt_of_parent_some hp)

/-- The latency auxiliary forest `ℱ(λ)` as a `RootedForest (LatNode V)`. -/
def latAuxForest (F : LatencyTemporalForest V) : RootedForest (LatNode V) where
  verts := latAuxNodes F
  parent := latSigma F
  parent_of_notMem _ ha := latSigma_of_notMem F ha
  parent_mem h := latSigma_mem F h
  acyclic := latSigma_wf F

@[simp] theorem latAuxForest_verts (F : LatencyTemporalForest V) :
    (latAuxForest F).verts = latAuxNodes F := by
  unfold latAuxForest; rfl

@[simp] theorem latAuxForest_parent (F : LatencyTemporalForest V) (a : LatNode V) :
    (latAuxForest F).parent a = latSigma F a := by
  unfold latAuxForest; rfl

/-- Weighted level ancestor `LA(a, k)` in latency `ℱ(λ)`: the closest ancestor of `a` at weighted
distance `k` (`k` blue edges above `a`). -/
def latWeightedLA (F : LatencyTemporalForest V) (a : LatNode V) (k : ℕ) : Option (LatNode V) :=
  (latSigma_wf F).fix (C := fun _ => ℕ → Option (LatNode V))
    (fun x ih j =>
      match j with
      | 0 => some x
      | j' + 1 =>
        match h : latSigma F x with
        | none => none
        | some y =>
          ih y h (if latEdgeWeight F x y = 0 then j' + 1 else j'))
    a k

@[simp] theorem latWeightedLA_zero (F : LatencyTemporalForest V) (a : LatNode V) :
    latWeightedLA F a 0 = some a := by
  unfold latWeightedLA; rw [WellFounded.fix_eq]

theorem latWeightedLA_succ_of_none (F : LatencyTemporalForest V) {a : LatNode V}
    (h : latSigma F a = none) (k : ℕ) : latWeightedLA F a (k + 1) = none := by
  unfold latWeightedLA; rw [WellFounded.fix_eq]; dsimp only
  split
  · rfl
  · rename_i b hb; rw [h] at hb; cases hb

theorem latWeightedLA_succ_of_some (F : LatencyTemporalForest V) {a b : LatNode V}
    (h : latSigma F a = some b) (k : ℕ) :
    latWeightedLA F a (k + 1) =
      latWeightedLA F b (if latEdgeWeight F a b = 0 then k + 1 else k) := by
  unfold latWeightedLA; rw [WellFounded.fix_eq]; dsimp only
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i b' hb'
    have heq : b' = b := Option.some.inj (hb'.symm.trans h)
    subst heq; rfl

theorem latWeightedLA_add (F : LatencyTemporalForest V) (a : LatNode V) (k₁ k₂ : ℕ) :
    latWeightedLA F a (k₁ + k₂) =
      (latWeightedLA F a k₁).bind (fun b => latWeightedLA F b k₂) := by
  induction a using (latSigma_wf F).induction generalizing k₁ with
  | h x ih =>
    cases k₁ with
    | zero => simp [latWeightedLA_zero]
    | succ m =>
      rw [Nat.succ_add]
      cases hs : latSigma F x with
      | none => rw [latWeightedLA_succ_of_none F hs, latWeightedLA_succ_of_none F hs]; rfl
      | some y =>
        rw [latWeightedLA_succ_of_some F hs, latWeightedLA_succ_of_some F hs]
        by_cases hw : latEdgeWeight F x y = 0
        · simp only [hw, ↓reduceIte]
          have := ih y hs (m + 1)
          rwa [Nat.succ_add] at this
        · simp only [hw, ↓reduceIte]
          exact ih y hs m

theorem latWeightedLA_mem_of_mem (F : LatencyTemporalForest V) {a b : LatNode V} {k : ℕ}
    (ha : a ∈ latAuxNodes F) (h : latWeightedLA F a k = some b) : b ∈ latAuxNodes F := by
  induction a using (latSigma_wf F).induction generalizing k with
  | h x ih =>
    cases k with
    | zero =>
      rw [latWeightedLA_zero, Option.some.injEq] at h
      subst h; exact ha
    | succ m =>
      cases hs : latSigma F x with
      | none => rw [latWeightedLA_succ_of_none F hs] at h; cases h
      | some y =>
        rw [latWeightedLA_succ_of_some F hs] at h
        exact ih y hs (latSigma_mem F hs) h

/-! ### Upward EA Query Correctness with Latencies (`main.tex:546`) -/

private theorem lat_red_chain_invariant (F : LatencyTemporalForest V) {w v : V}
    (hpw : F.forest.parent w = some v) (a : LatNode V) (ha : a ∈ latAuxBlock F w) :
    (latWeightedLA F a 1 = none → nextHopLabel (F.labels w) a.arrival = none) ∧
    ∀ b, latWeightedLA F a 1 = some b →
      b.vertex = w ∧ nextHopLabel (F.labels w) a.arrival = some (b.departure, b.arrival) := by
  induction a using (latSigma_wf F).induction with
  | h x ih =>
    cases hs : latSigma F x with
    | none =>
      rw [latWeightedLA_succ_of_none F hs]
      refine ⟨fun _ => ?_, fun _ h => by cases h⟩
      have hx_mem : x ∈ latAuxNodes F := (Finset.mem_filter.mp ha).1
      have hxp : F.forest.parent x.vertex = some w := ((mem_latAuxBlock_iff F).mp ha).1
      unfold latSigma at hs
      simp only [hx_mem, ↓reduceDIte, hxp, hpw] at hs
      cases hss : finsetStrictSucc (latAuxBlock F w) x with
      | none =>
        cases hnh : nextHopLabel (F.labels w) x.arrival with
        | none => rfl
        | some p => rcases p with ⟨ℓ', α'⟩; simp [hss, hnh] at hs
      | some c =>
        cases hnh : nextHopLabel (F.labels w) x.arrival with
        | none => simp [hss, hnh] at hs
        | some p =>
          rcases p with ⟨ℓ', α'⟩
          simp only [hss, hnh] at hs
          split_ifs at hs
    | some y =>
      rw [latWeightedLA_succ_of_some F hs]
      obtain ⟨w', hxw', _, hred | hblue⟩ := latSigma_eq_some_cases F hs
      · have hww : w' = w := Option.some.inj (hxw'.symm.trans ((mem_latAuxBlock_iff F).mp ha).1)
        subst w'
        rcases hred with ⟨hyB, hxy, _, hw0, hyle⟩
        simp only [hw0, ↓reduceIte]
        have hnh_eq :
            nextHopLabel (F.labels w) x.arrival = nextHopLabel (F.labels w) y.arrival := by
          have harr : x.arrival ≤ y.arrival := LatNode.arrival_le_of_lt hxy
          cases hx_nh : nextHopLabel (F.labels w) x.arrival with
          | none =>
            symm
            rw [nextHopLabel_eq_none_iff] at hx_nh ⊢
            intro p hp; have := hx_nh p hp; omega
          | some p =>
            rcases p with ⟨ℓ', α'⟩
            have hle' : y.arrival ≤ ℓ' := hyle (by simp [hpw]) ℓ' α' hx_nh
            exact ((nextHopLabel_eq_iff_le_dep harr hx_nh).mpr hle').symm
        rw [hnh_eq]
        exact ih y hs hyB
      · have hww : w' = w := Option.some.inj (hxw'.symm.trans ((mem_latAuxBlock_iff F).mp ha).1)
        subst w'
        rcases hblue with ⟨hyv, _, hnh, hw1, _⟩
        simp only [hw1, one_ne_zero, ↓reduceIte, latWeightedLA_zero]
        refine ⟨(fun h => by cases h), fun b hb => ?_⟩
        have heq := Option.some.inj hb; subst heq
        exact ⟨hyv, hnh⟩

/-- Upward EA query correctness for temporal forests with latencies (`main.tex:546`): for any
proper ancestor `v` of `u` and departure time `t : ExtInt`, `latEA F u v t` is determined by
finding the optimal first-edge label `(ℓ, α) = extNextHopLabel (F.labels u) t` and querying
`latWeightedLA F ⟨α, ℓ, u⟩ (d(u) - d(v) - 1)`. -/
theorem lat_lemma_correctness_ea_query (F : LatencyTemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    (extNextHopLabel (F.labels u) t = none → latEA F u v t = ⊤) ∧
    ∀ ℓ α : ℤ, extNextHopLabel (F.labels u) t = some (ℓ, α) →
      (latWeightedLA F ⟨α, ℓ, u⟩ (F.forest.depth u - F.forest.depth v - 1) = none →
        latEA F u v t = ⊤) ∧
      ∀ b, latWeightedLA F ⟨α, ℓ, u⟩ (F.forest.depth u - F.forest.depth v - 1) = some b →
        F.forest.IsAncestor b.vertex u ∧ F.forest.parent b.vertex = some v ∧
        latEA F u v t = ofInt b.arrival := by
  generalize hk : F.forest.depth u - F.forest.depth v = d
  induction d using Nat.strong_induction_on generalizing u v t with
  | _ d ih =>
    have hlt := F.forest.depth_lt_of_isProperAncestor hanc
    obtain ⟨x, hpx, hvx⟩ := F.forest.parent_some_of_isProperAncestor hanc
    have hux : F.forest.IsAncestor x u := F.forest.isAncestor_of_parent_some hpx
    by_cases hvx_eq : v = x
    · -- Base case 1: `v = p(u)`, depth difference `1`.
      subst v
      have hd1 : d = 1 := by rw [← hk, F.forest.depth_eq_succ_of_parent_some hpx]; omega
      rw [hd1, Nat.sub_self, latEA_step_parent F hpx t]
      refine ⟨fun hnone => (latEdgeNext_eq_top_iff_extNextHopLabel F hpx t).mpr hnone,
        fun ℓ α hnh => ?_⟩
      rw [latWeightedLA_zero]
      refine ⟨(fun h => by cases h), fun b hb => ?_⟩
      have heq := Option.some.inj hb; subst heq
      exact ⟨F.forest.isAncestor_refl u, hpx, latEdgeNext_of_extNextHopLabel F hpx hnh⟩
    · have hvx_prop : F.forest.IsProperAncestor v x :=
        F.forest.isProperAncestor_iff.mpr ⟨hvx, hvx_eq⟩
      obtain ⟨y, hpy, hvy⟩ := F.forest.parent_some_of_isProperAncestor hvx_prop
      have hxy : F.forest.IsAncestor y x := F.forest.isAncestor_of_parent_some hpy
      have huy : F.forest.IsAncestor y u := F.forest.isAncestor_trans hxy hux
      -- Helper for step from `u` to `y = p(p(u))`:
      have hstep2 :
          (extNextHopLabel (F.labels u) t = none → latEA F u y t = ⊤) ∧
          ∀ ℓ α : ℤ, extNextHopLabel (F.labels u) t = some (ℓ, α) →
            (latWeightedLA F ⟨α, ℓ, u⟩ 1 = none → latEA F u y t = ⊤) ∧
            ∀ b, latWeightedLA F ⟨α, ℓ, u⟩ 1 = some b →
              b.vertex = x ∧ latEA F u y t = ofInt b.arrival ∧
              nextHopLabel (F.labels x) α = some (b.departure, b.arrival) := by
        have hEAuy : latEA F u y t = latEdgeNext F x y (latEdgeNext F u x t) := by
          rw [latEA_split_ancestor F hux hxy t, latEA_step_parent F hpx t, latEA_step_parent F hpy]
        rw [hEAuy]
        refine ⟨fun hnone => by
            rw [(latEdgeNext_eq_top_iff_extNextHopLabel F hpx t).mpr hnone, latEdgeNext_top],
          fun ℓ α hnh => ?_⟩
        rw [latEdgeNext_of_extNextHopLabel F hpx hnh]
        have hmem : (ℓ, α) ∈ F.labels u := (extNextHopLabel_eq_some_iff.mp hnh).1
        have haB : (⟨α, ℓ, u⟩ : LatNode V) ∈ latAuxBlock F x :=
          (mem_latAuxBlock_iff F).mpr ⟨hpx, hmem⟩
        obtain ⟨hnone, hsome⟩ := lat_red_chain_invariant F hpy ⟨α, ℓ, u⟩ haB
        refine ⟨fun h1 => (latEdgeNext_eq_top_iff_extNextHopLabel F hpy (ofInt α)).mpr
            (by rw [extNextHopLabel_ofInt]; exact hnone h1), fun b hb => ?_⟩
        obtain ⟨hbv, hbnh⟩ := hsome b hb
        refine ⟨hbv, ?_, hbnh⟩
        exact latEdgeNext_of_extNextHopLabel F hpy (by rw [extNextHopLabel_ofInt]; exact hbnh)
      by_cases hvy_eq : v = y
      · -- Base case 2: `v = p(p(u))`, depth difference `2`.
        subst v
        have hd2 : d = 2 := by
          rw [← hk, F.forest.depth_eq_succ_of_parent_some hpx,
            F.forest.depth_eq_succ_of_parent_some hpy]
          omega
        rw [hd2]
        refine ⟨hstep2.1, fun ℓ α hnh => ?_⟩
        obtain ⟨h2n, h2s⟩ := hstep2.2 ℓ α hnh
        refine ⟨h2n, fun b hb => ?_⟩
        obtain ⟨hbx, hEA, _⟩ := h2s b hb
        exact ⟨hbx ▸ hux, hbx ▸ hpy, hEA⟩
      · -- Inductive case: `d ≥ 3`.
        have hd_x : F.forest.depth x - F.forest.depth v = d - 1 := by
          rw [← hk, F.forest.depth_eq_succ_of_parent_some hpx]; omega
        have hd_ge : 3 ≤ d := by
          have hvy_prop : F.forest.IsProperAncestor v y :=
            F.forest.isProperAncestor_iff.mpr ⟨hvy, hvy_eq⟩
          have h1 := F.forest.depth_lt_of_isProperAncestor hvy_prop
          rw [← hk, F.forest.depth_eq_succ_of_parent_some hpx,
            F.forest.depth_eq_succ_of_parent_some hpy]
          omega
        refine ⟨fun hnone => ?_, fun ℓ α hnh => ?_⟩
        · rw [latEA_split_ancestor F huy hvy t, hstep2.1 hnone, latEA_top]
        · obtain ⟨h2n, h2s⟩ := hstep2.2 ℓ α hnh
          have hd_split : d - 1 = 1 + (d - 2) := by omega
          rw [hd_split, latWeightedLA_add]
          cases hla1 : latWeightedLA F ⟨α, ℓ, u⟩ 1 with
          | none =>
            refine ⟨fun _ => ?_, fun _ h => by cases h⟩
            rw [latEA_split_ancestor F huy hvy t, h2n hla1, latEA_top]
          | some mid =>
            simp only [Option.bind_some]
            obtain ⟨hmid_x, hmid_EA, hmid_nh⟩ := h2s mid hla1
            have hmid_opt : extNextHopLabel (F.labels x) (ofInt mid.departure) =
                some (mid.departure, mid.arrival) := by
              rw [extNextHopLabel_ofInt]
              have hle_dep : α ≤ mid.departure := (nextHopLabel_eq_some_iff.mp hmid_nh).2.1
              exact (nextHopLabel_eq_iff_le_dep hle_dep hmid_nh).mpr le_rfl
            have hEA_eq : latEA F u v t = latEA F x v (ofInt mid.departure) := by
              rw [latEA_split_ancestor F huy hvy t, hmid_EA,
                latEA_split_ancestor F hxy hvy (ofInt mid.departure),
                latEA_step_parent F hpy (ofInt mid.departure),
                latEdgeNext_of_extNextHopLabel F hpy hmid_opt]
            have hmid_eq : mid = ⟨mid.arrival, mid.departure, x⟩ := LatNode.ext rfl rfl hmid_x
            obtain ⟨_, hIH⟩ := ih (d - 1) (by omega) hvx_prop (ofInt mid.departure) hd_x
            obtain ⟨hIH_n, hIH_s⟩ := hIH mid.departure mid.arrival hmid_opt
            have hd_sub : d - 1 - 1 = d - 2 := by omega
            rw [hd_sub, ← hmid_eq] at hIH_n hIH_s
            refine ⟨fun hnone => by rw [hEA_eq]; exact hIH_n hnone, fun b hb => ?_⟩
            obtain ⟨hbx, hbp, hEAx⟩ := hIH_s b hb
            exact ⟨F.forest.isAncestor_trans hbx hux, hbp, hEA_eq.trans hEAx⟩

end LatencyAuxConstruction

end Papers.arxiv_2409_18750
