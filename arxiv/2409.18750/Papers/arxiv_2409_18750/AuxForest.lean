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

public import Papers.arxiv_2409_18750.TemporalPath
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Weighted Forest `ℱ(λ)` and Upward EA Query Correctness

This module formalizes Section 3.1 and Appendix B of *Temporal queries for dynamic temporal
forests* (`arXiv:2409.18750`): the lexicographically ordered auxiliary weighted forest `ℱ(λ)`,
blocks `ℬ_v(λ)`, parent map `σ_u(ℓ, λ)` with weight-0 red and weight-1 blue edges, weighted level
ancestors `LA(a, w)`, single-label update invariance, degree bound,
link/cut invariance, and upward EA correctness (`\label{lemma:path_query_correctness_1}` and
`\label{lemma:correctness_ea_query}`).

## Main definitions

* `AuxNode`: node `(ℓ, u)` of `ℱ(λ)` equipped with the lexicographic linear order (`main.tex:316`).
* `auxNodes`, `auxBlock`, `auxSigma`, `auxEdgeWeight`, `auxForest`: the auxiliary weighted forest
  `ℱ(λ)` as a genuine `RootedForest (AuxNode V)`.
* `weightedLA`, `weightedDist`: weighted level ancestor `LA(a, w)` and weighted ancestor distance
  in `ℱ(λ)` (`main.tex:255`).

## Main results

* `auxNodes_card`: `|V(ℱ(λ))| = M` (exact linear node count).
* `lm_correct_updates` (`\label{lm:correct_updates}`, `main.tex:378-411`): removing/adding a single
  label `ℓ` on edge `e_v` leaves `σ` unchanged outside the at-most-3-element set `U`.
* `auxNode_children_card_le_two` (`main.tex:416`): every node in `ℱ(λ)` has at most 2 children.
* `lemma_path_query_correctness_1` (`\label{lemma:path_query_correctness_1}`, `main.tex:666-693`):
  upward EA correctness for `v = p(u)` and `v = p(p(u))`.
* `lemma_correctness_ea_query` (`\label{lemma:correctness_ea_query}`, `main.tex:451-454, 697-728`):
  upward EA correctness for all proper ancestors `v` of `u`, using `d(u) - d(v) - 1` (matching
  `main.tex:674, 690`).
* `auxSigma_link_eq`, `auxSigma_cut_eq`: update locality for `link` and `cut` (`main.tex:478-484`).
-/

public section

namespace Papers.arxiv_2409_18750

/-! ### Auxiliary Forest Nodes and Lexicographic Order -/

/-- A node `(ℓ, u)` of the auxiliary forest `ℱ(λ)` (`main.tex:312`). -/
@[ext]
structure AuxNode (V : Type*) where
  /-- Timestamp `ℓ ∈ λ(e_u)`. -/
  time : ℤ
  /-- Non-root vertex `u ∈ V(F)` identifying edge `e_u = (u, p(u))`. -/
  vertex : V
  deriving DecidableEq

namespace AuxNode

variable {V : Type*} [LinearOrder V]

instance instLE : LE (AuxNode V) where
  le a b := a.time < b.time ∨ (a.time = b.time ∧ a.vertex ≤ b.vertex)

instance instLT : LT (AuxNode V) where
  lt a b := a.time < b.time ∨ (a.time = b.time ∧ a.vertex < b.vertex)

theorem le_iff {a b : AuxNode V} :
    a ≤ b ↔ a.time < b.time ∨ (a.time = b.time ∧ a.vertex ≤ b.vertex) := Iff.rfl

theorem lt_iff {a b : AuxNode V} :
    a < b ↔ a.time < b.time ∨ (a.time = b.time ∧ a.vertex < b.vertex) := Iff.rfl

instance instDecidableLE : DecidableRel (α := AuxNode V) (· ≤ ·) := fun a b =>
  inferInstanceAs (Decidable (a.time < b.time ∨ (a.time = b.time ∧ a.vertex ≤ b.vertex)))

instance instDecidableLT : DecidableRel (α := AuxNode V) (· < ·) := fun a b =>
  inferInstanceAs (Decidable (a.time < b.time ∨ (a.time = b.time ∧ a.vertex < b.vertex)))

instance instLinearOrder : LinearOrder (AuxNode V) where
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨e1, v1⟩ <;> rcases hbc with h2 | ⟨e2, v2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans v1 v2⟩
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨e, v⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h' | ⟨e', _⟩) <;> omega
      · refine ⟨Or.inr ⟨e, le_of_lt v⟩, ?_⟩
        rintro (h' | ⟨_, v'⟩)
        · omega
        · exact not_le_of_gt v v'
    · rintro ⟨h | ⟨e, v⟩, hnot⟩
      · exact Or.inl h
      · refine Or.inr ⟨e, lt_of_le_of_ne v ?_⟩
        intro heq
        exact hnot (Or.inr ⟨e.symm, le_of_eq heq.symm⟩)
  le_antisymm a b hab hba := by
    rcases hab with h1 | ⟨e1, v1⟩ <;> rcases hba with h2 | ⟨e2, v2⟩
    · omega
    · omega
    · omega
    · exact AuxNode.ext e1 (le_antisymm v1 v2)
  le_total a b := by
    rcases lt_trichotomy a.time b.time with h | e | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.vertex b.vertex with hv | hv
      · exact Or.inl (Or.inr ⟨e, hv⟩)
      · exact Or.inr (Or.inr ⟨e.symm, hv⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := instDecidableLE
  toDecidableLT := instDecidableLT
  toDecidableEq := inferInstance

theorem time_le_of_le {a b : AuxNode V} (h : a ≤ b) : a.time ≤ b.time := by
  rcases le_iff.mp h with hlt | ⟨heq, _⟩ <;> omega

theorem time_le_of_lt {a b : AuxNode V} (h : a < b) : a.time ≤ b.time :=
  time_le_of_le (le_of_lt h)

end AuxNode

/-! ### Construction of the Auxiliary Weighted Forest `ℱ(λ)` -/

section AuxForestConstruction

variable {V : Type*} [LinearOrder V]

/-- Node set `V(ℱ(λ))` consisting of all `(ℓ, u)` with non-root `u ∈ V(F)` and `ℓ ∈ λ(e_u)`. -/
def auxNodes (F : TemporalForest V) : Finset (AuxNode V) :=
  F.forest.verts.biUnion (fun u => (F.labels u).image (fun ℓ => ⟨ℓ, u⟩))

theorem mem_auxNodes_iff (F : TemporalForest V) {a : AuxNode V} :
    a ∈ auxNodes F ↔ a.vertex ∈ F.forest.verts ∧ a.time ∈ F.labels a.vertex := by
  unfold auxNodes
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, ha⟩
    rw [Finset.mem_image] at ha
    rcases ha with ⟨ℓ, hℓ, rfl⟩
    exact ⟨hu, hℓ⟩
  · rintro ⟨hu, hℓ⟩
    exact ⟨a.vertex, hu, Finset.mem_image.mpr ⟨a.time, hℓ, rfl⟩⟩

theorem parent_ne_none_of_mem_auxNodes (F : TemporalForest V) {a : AuxNode V}
    (ha : a ∈ auxNodes F) : F.forest.parent a.vertex ≠ none := by
  intro hp
  have hmem := (mem_auxNodes_iff F).mp ha
  rw [F.labels_empty_of_root a.vertex hp] at hmem
  exact Finset.notMem_empty a.time hmem.2

theorem auxNodes_card (F : TemporalForest V) : (auxNodes F).card = F.totalLabels := by
  rw [F.totalLabels_eq]
  unfold auxNodes
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ ?_
    intro ℓ₁ ℓ₂ h
    exact congrArg AuxNode.time h
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_image] at ha₁ ha₂
    rcases ha₁ with ⟨_, _, rfl⟩
    rcases ha₂ with ⟨_, _, heq⟩
    exact huv (congrArg AuxNode.vertex heq).symm

/-- Block `ℬ_v(λ)`: all nodes `(ℓ, u) ∈ V(ℱ(λ))` with `p(u) = v` (`main.tex:313-314`). -/
def auxBlock (F : TemporalForest V) (v : V) : Finset (AuxNode V) :=
  (auxNodes F).filter (fun a => F.forest.parent a.vertex = some v)

theorem mem_auxBlock_iff (F : TemporalForest V) {v : V} {a : AuxNode V} :
    a ∈ auxBlock F v ↔ F.forest.parent a.vertex = some v ∧ a.time ∈ F.labels a.vertex := by
  unfold auxBlock
  rw [Finset.mem_filter, mem_auxNodes_iff]
  constructor
  · rintro ⟨⟨_, hℓ⟩, hp⟩; exact ⟨hp, hℓ⟩
  · rintro ⟨hp, hℓ⟩; exact ⟨⟨F.forest.mem_of_parent_some hp, hℓ⟩, hp⟩

/-- Predecessor `pred((ℓ, +∞), ℬ_v(λ))`: the lexicographically largest node in `ℬ_v(λ)` whose
timestamp is at most `ℓ`, or `none` if no such node exists (`main.tex:368, 382`). -/
def blockPredAtTime (F : TemporalForest V) (v : V) (ℓ : ℤ) : Option (AuxNode V) :=
  WithBot.recBotCoe none some ((auxBlock F v).filter (fun a => a.time ≤ ℓ)).max

theorem blockPredAtTime_eq_none_iff (F : TemporalForest V) {v : V} {ℓ : ℤ} :
    blockPredAtTime F v ℓ = none ↔ ∀ a ∈ auxBlock F v, ℓ < a.time := by
  unfold blockPredAtTime
  cases h : ((auxBlock F v).filter (fun a => a.time ≤ ℓ)).max with
  | bot =>
    simp only [WithBot.recBotCoe_bot, true_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
    intro a ha
    exact lt_of_not_ge (h ha)
  | coe b =>
    simp only [WithBot.recBotCoe_coe, reduceCtorEq, false_iff, not_forall, not_lt]
    have hb := Finset.mem_of_max h
    rw [Finset.mem_filter] at hb
    exact ⟨b, hb.1, hb.2⟩

theorem blockPredAtTime_eq_some_iff (F : TemporalForest V) {v : V} {ℓ : ℤ} {b : AuxNode V} :
    blockPredAtTime F v ℓ = some b ↔
      b ∈ auxBlock F v ∧ b.time ≤ ℓ ∧ ∀ a ∈ auxBlock F v, a.time ≤ ℓ → a ≤ b := by
  unfold blockPredAtTime
  cases h : ((auxBlock F v).filter (fun a => a.time ≤ ℓ)).max with
  | bot =>
    simp only [WithBot.recBotCoe_bot, reduceCtorEq, false_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
    rintro ⟨hb, hbt, _⟩
    exact h hb hbt
  | coe c =>
    simp only [WithBot.recBotCoe_coe, Option.some.injEq]
    have hc := Finset.mem_of_max h
    rw [Finset.mem_filter] at hc
    constructor
    · rintro rfl
      refine ⟨hc.1, hc.2, fun a ha hat => ?_⟩
      exact Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨ha, hat⟩) h
    · rintro ⟨hb, hbt, hmax⟩
      exact le_antisymm (hmax c hc.1 hc.2)
        (Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hb, hbt⟩) h)

/-- Parent partial function `σ_u(ℓ, λ)` of `ℱ(λ)` (`main.tex:325-339`). -/
def auxSigma (F : TemporalForest V) (a : AuxNode V) : Option (AuxNode V) :=
  if _ : a ∈ auxNodes F then
    match F.forest.parent a.vertex with
    | none => none
    | some v =>
      let sSucc := finsetStrictSucc (auxBlock F v) a
      match F.forest.parent v with
      | none => sSucc
      | some _ =>
        match sSucc, finsetSucc (F.labels v) a.time with
        | none, none => none
        | none, some ℓ' => some ⟨ℓ', v⟩
        | some b, none => some b
        | some b, some ℓ' => if b.time ≤ ℓ' then some b else some ⟨ℓ', v⟩
  else none

/-- Edge weight in `ℱ(λ)`: `0` for red intra-block edges, `1` for blue inter-block edges
(`main.tex:342-343`). -/
def auxEdgeWeight (F : TemporalForest V) (a b : AuxNode V) : ℕ :=
  if F.forest.parent a.vertex = F.forest.parent b.vertex then 0 else 1

/-- Explicit formula for `auxEdgeWeight`. -/
theorem auxEdgeWeight_eq (F : TemporalForest V) (a b : AuxNode V) :
    auxEdgeWeight F a b =
      if F.forest.parent a.vertex = F.forest.parent b.vertex then 0 else 1 := by
  unfold auxEdgeWeight; rfl

/-- Formula for `auxSigma` when `v = parent(a.vertex)` is a root in `F`. -/
theorem auxSigma_of_parent_root (F : TemporalForest V) {a : AuxNode V} {v : V}
    (ha : a ∈ auxNodes F) (hpa : F.forest.parent a.vertex = some v)
    (hpv : F.forest.parent v = none) :
    auxSigma F a = finsetStrictSucc (auxBlock F v) a := by
  unfold auxSigma; simp [ha, hpa, hpv]

/-- Formula for `auxSigma` when `v = parent(a.vertex)` has a parent `w` in `F`. -/
theorem auxSigma_of_parent_nonroot (F : TemporalForest V) {a : AuxNode V} {v w : V}
    (ha : a ∈ auxNodes F) (hpa : F.forest.parent a.vertex = some v)
    (hpv : F.forest.parent v = some w) :
    auxSigma F a =
      match finsetStrictSucc (auxBlock F v) a, finsetSucc (F.labels v) a.time with
      | none, none => none
      | none, some ℓ' => some ⟨ℓ', v⟩
      | some b, none => some b
      | some b, some ℓ' => if b.time ≤ ℓ' then some b else some ⟨ℓ', v⟩ := by
  unfold auxSigma; simp only [ha, ↓reduceDIte, hpa, hpv]
  cases finsetStrictSucc (auxBlock F v) a <;> cases finsetSucc (F.labels v) a.time <;> rfl

theorem auxSigma_of_notMem (F : TemporalForest V) {a : AuxNode V} (ha : a ∉ auxNodes F) :
    auxSigma F a = none := by
  unfold auxSigma
  simp [ha]

theorem auxSigma_mem (F : TemporalForest V) {a b : AuxNode V} (h : auxSigma F a = some b) :
    b ∈ auxNodes F := by
  unfold auxSigma at h
  split_ifs at h with ha
  · cases hp : F.forest.parent a.vertex with
    | none => simp [hp] at h
    | some v =>
      simp only [hp] at h
      cases hpv : F.forest.parent v with
      | none =>
        simp only [hpv] at h
        have hs := (finsetStrictSucc_eq_some_iff.mp h).1
        exact (Finset.mem_filter.mp hs).1
      | some pv =>
        simp only [hpv] at h
        cases hs : finsetStrictSucc (auxBlock F v) a with
        | none =>
          cases hℓ : finsetSucc (F.labels v) a.time with
          | none => simp [hs, hℓ] at h
          | some ℓ' =>
            simp only [hs, hℓ, Option.some.injEq] at h
            subst h
            have hmem := (finsetSucc_eq_some_iff.mp hℓ).1
            exact (mem_auxNodes_iff F).mpr ⟨F.forest.parent_mem hp, hmem⟩
        | some c =>
          have hc := (Finset.mem_filter.mp (finsetStrictSucc_eq_some_iff.mp hs).1).1
          cases hℓ : finsetSucc (F.labels v) a.time with
          | none =>
            simp only [hs, hℓ, Option.some.injEq] at h
            subst h; exact hc
          | some ℓ' =>
            simp only [hs, hℓ] at h
            split_ifs at h with hle
            · simp only [Option.some.injEq] at h; subst h; exact hc
            · simp only [Option.some.injEq] at h; subst h
              have hmem := (finsetSucc_eq_some_iff.mp hℓ).1
              exact (mem_auxNodes_iff F).mpr ⟨F.forest.parent_mem hp, hmem⟩

/-- Dichotomy for an edge `a → b` in `ℱ(λ)`: either a weight-0 red edge within `ℬ_v` with `a < b`,
or a weight-1 blue edge to `⟨ℓ', v⟩` where `v = p(a.vertex)` and `ℓ' = succ(a.time, λ(e_v))`. -/
theorem auxSigma_eq_some_cases (F : TemporalForest V) {a b : AuxNode V}
    (h : auxSigma F a = some b) :
    ∃ v, F.forest.parent a.vertex = some v ∧ a ∈ auxBlock F v ∧
      ((b ∈ auxBlock F v ∧ a < b ∧ finsetStrictSucc (auxBlock F v) a = some b ∧
          auxEdgeWeight F a b = 0 ∧
          (F.forest.parent v ≠ none →
            ofInt b.time ≤ extSucc (F.labels v) (ofInt a.time))) ∨
       (b.vertex = v ∧ F.forest.parent v ≠ none ∧
          finsetSucc (F.labels v) a.time = some b.time ∧
          auxEdgeWeight F a b = 1 ∧
          ∀ c, finsetStrictSucc (auxBlock F v) a = some c → b.time < c.time)) := by
  have ha : a ∈ auxNodes F := by
    by_contra hna; rw [auxSigma_of_notMem F hna] at h; cases h
  unfold auxSigma at h
  simp only [ha, ↓reduceDIte] at h
  rcases hpa_opt : F.forest.parent a.vertex with _ | v
  · simp [hpa_opt] at h
  · simp only [hpa_opt] at h
    have haB : a ∈ auxBlock F v :=
      (mem_auxBlock_iff F).mpr ⟨hpa_opt, ((mem_auxNodes_iff F).mp ha).2⟩
    refine ⟨v, rfl, haB, ?_⟩
    rcases hpv_opt : F.forest.parent v with _ | pv
    · simp only [hpv_opt] at h
      have hs := finsetStrictSucc_eq_some_iff.mp h
      have hbp : F.forest.parent b.vertex = some v := ((mem_auxBlock_iff F).mp hs.1).1
      refine Or.inl ⟨hs.1, hs.2.1, h, ?_, fun hne => (hne rfl).elim⟩
      unfold auxEdgeWeight; simp [hpa_opt, hbp]
    · simp only [hpv_opt] at h
      rcases hs : finsetStrictSucc (auxBlock F v) a with _ | c
      · rcases hℓ : finsetSucc (F.labels v) a.time with _ | ℓ'
        · simp [hs, hℓ] at h
        · simp only [hs, hℓ, Option.some.injEq] at h
          subst h
          have hne_p : F.forest.parent a.vertex ≠ F.forest.parent v := by
            rw [hpa_opt, hpv_opt]
            intro heq
            exact F.forest.parent_ne_self hpv_opt (Option.some.inj heq)
          refine Or.inr ⟨rfl, by simp, rfl, ?_, fun _ hc => by cases hc⟩
          unfold auxEdgeWeight; simp [hne_p]
      · have hcs := finsetStrictSucc_eq_some_iff.mp hs
        have hcp : F.forest.parent c.vertex = some v := ((mem_auxBlock_iff F).mp hcs.1).1
        rcases hℓ : finsetSucc (F.labels v) a.time with _ | ℓ'
        · simp only [hs, hℓ, Option.some.injEq] at h
          subst h
          refine Or.inl ⟨hcs.1, hcs.2.1, rfl, ?_, fun _ => ?_⟩
          · unfold auxEdgeWeight; simp [hpa_opt, hcp]
          · rw [extSucc_ofInt, hℓ]; exact le_top
        · simp only [hs, hℓ] at h
          split_ifs at h with hle
          · simp only [Option.some.injEq] at h; subst h
            refine Or.inl ⟨hcs.1, hcs.2.1, rfl, ?_, fun _ => ?_⟩
            · unfold auxEdgeWeight; simp [hpa_opt, hcp]
            · rw [extSucc_ofInt, hℓ]; exact ofInt_le_ofInt.mpr hle
          · simp only [Option.some.injEq] at h; subst h
            have hne_p : F.forest.parent a.vertex ≠ F.forest.parent v := by
              rw [hpa_opt, hpv_opt]
              intro heq
              exact F.forest.parent_ne_self hpv_opt (Option.some.inj heq)
            refine Or.inr ⟨rfl, by simp, rfl, ?_, fun c' hc' => ?_⟩
            · unfold auxEdgeWeight; simp [hne_p]
            · have hcc := Option.some.inj hc'
              subst hcc
              dsimp only
              omega

/-- Acyclicity of `auxSigma F`: every parent step strictly decreases `(depth, #larger-in-block)`. -/
theorem auxSigma_wf (F : TemporalForest V) :
    WellFounded (fun b a => auxSigma F a = some b) := by
  let measure : AuxNode V → ℕ ×ₗ ℕ := fun a =>
    toLex (F.forest.depth a.vertex,
      match F.forest.parent a.vertex with
      | none => 0
      | some v => ((auxBlock F v).filter (fun x => a < x)).card)
  refine InvImage.wf measure (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) |>.mono ?_
  intro b a h
  obtain ⟨v, hp, haB, hred | hblue⟩ := auxSigma_eq_some_cases F h
  · rcases hred with ⟨hbB, hab, _, _, _⟩
    have hbp : F.forest.parent b.vertex = some v := ((mem_auxBlock_iff F).mp hbB).1
    have hd : F.forest.depth b.vertex = F.forest.depth a.vertex := by
      rw [F.forest.depth_eq_succ_of_parent_some hbp, F.forest.depth_eq_succ_of_parent_some hp]
    change Prod.Lex (· < ·) (· < ·) (measure b) (measure a)
    dsimp only [measure]
    rw [hp, hbp, hd]
    refine Prod.Lex.right _ ?_
    refine Finset.card_lt_card ?_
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

/-- The auxiliary forest `ℱ(λ)` packaged as a `RootedForest (AuxNode V)`. -/
def auxForest (F : TemporalForest V) : RootedForest (AuxNode V) where
  verts := auxNodes F
  parent := auxSigma F
  parent_of_notMem _ ha := auxSigma_of_notMem F ha
  parent_mem h := auxSigma_mem F h
  acyclic := auxSigma_wf F

@[simp] theorem auxForest_verts (F : TemporalForest V) : (auxForest F).verts = auxNodes F := by
  unfold auxForest; rfl

@[simp] theorem auxForest_parent (F : TemporalForest V) (a : AuxNode V) :
    (auxForest F).parent a = auxSigma F a := by
  unfold auxForest; rfl

/-- Weighted level ancestor `LA(a, w)` in `ℱ(λ)`: the deepest ancestor of `a` at weighted distance
at least `w` from `a` (`none` if the total weight from `a` to its root in `ℱ(λ)` is `< w`,
`main.tex:255`). -/
noncomputable def weightedLA (F : TemporalForest V) (a : AuxNode V) (w : ℕ) : Option (AuxNode V) :=
  (auxSigma_wf F).fix (C := fun _ => ℕ → Option (AuxNode V))
    (fun x ih k =>
      match k with
      | 0 => some x
      | k' + 1 =>
        match h : auxSigma F x with
        | none => none
        | some b => ih b h (if auxEdgeWeight F x b = 0 then k' + 1 else k'))
    a w

@[simp] theorem weightedLA_zero (F : TemporalForest V) (a : AuxNode V) :
    weightedLA F a 0 = some a := by
  unfold weightedLA
  rw [WellFounded.fix_eq]

theorem weightedLA_succ_of_none (F : TemporalForest V) {a : AuxNode V} (h : auxSigma F a = none)
    (k : ℕ) : weightedLA F a (k + 1) = none := by
  unfold weightedLA
  rw [WellFounded.fix_eq]
  dsimp only
  split
  · rfl
  · rename_i b hb; rw [h] at hb; cases hb

theorem weightedLA_succ_of_some (F : TemporalForest V) {a b : AuxNode V}
    (h : auxSigma F a = some b) (k : ℕ) :
    weightedLA F a (k + 1) =
      weightedLA F b (if auxEdgeWeight F a b = 0 then k + 1 else k) := by
  unfold weightedLA
  rw [WellFounded.fix_eq]
  dsimp only
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i b' hb'
    have heq : b' = b := Option.some.inj (hb'.symm.trans h)
    subst heq; rfl

/-- Composition law for weighted level ancestors on `{0, 1}`-weighted forests:
`LA(a, w₁ + w₂) = LA(a, w₁).bind (fun b => LA(b, w₂))` (`main.tex:719`). -/
theorem weightedLA_add (F : TemporalForest V) (a : AuxNode V) (w₁ w₂ : ℕ) :
    weightedLA F a (w₁ + w₂) = (weightedLA F a w₁).bind (fun b => weightedLA F b w₂) := by
  induction a using (auxSigma_wf F).induction generalizing w₁ with
  | h x ih =>
    cases w₁ with
    | zero => simp [weightedLA_zero]
    | succ k =>
      rw [Nat.succ_add]
      cases hs : auxSigma F x with
      | none =>
        rw [weightedLA_succ_of_none F hs, weightedLA_succ_of_none F hs]
        rfl
      | some b =>
        rw [weightedLA_succ_of_some F hs, weightedLA_succ_of_some F hs]
        by_cases hw : auxEdgeWeight F x b = 0
        · simp only [hw, ↓reduceIte]
          have := ih b hs (k + 1)
          rwa [Nat.succ_add] at this
        · simp only [hw, ↓reduceIte]
          exact ih b hs k

/-- Weighted distance from `a` to its root in `ℱ(λ)` (number of blue edges on the upward path). -/
noncomputable def weightedDepthToRoot (F : TemporalForest V) (a : AuxNode V) : ℕ :=
  (auxSigma_wf F).fix (fun x ih =>
    match h : auxSigma F x with
    | none => 0
    | some b => auxEdgeWeight F x b + ih b h) a

theorem weightedDepthToRoot_of_none (F : TemporalForest V) {a : AuxNode V}
    (h : auxSigma F a = none) : weightedDepthToRoot F a = 0 := by
  unfold weightedDepthToRoot
  rw [WellFounded.fix_eq]
  split
  · rfl
  · rename_i b hb; rw [h] at hb; cases hb

theorem weightedDepthToRoot_of_some (F : TemporalForest V) {a b : AuxNode V}
    (h : auxSigma F a = some b) :
    weightedDepthToRoot F a = auxEdgeWeight F a b + weightedDepthToRoot F b := by
  unfold weightedDepthToRoot
  rw [WellFounded.fix_eq]
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i b' hb'
    have heq : b' = b := Option.some.inj (hb'.symm.trans h)
    subst heq; rfl

theorem weightedLA_isAncestor (F : TemporalForest V) {a b : AuxNode V} {w : ℕ}
    (h : weightedLA F a w = some b) : (auxForest F).IsAncestor b a := by
  induction a using (auxSigma_wf F).induction generalizing w with
  | h x ih =>
    cases w with
    | zero =>
      rw [weightedLA_zero] at h
      have heq := Option.some.inj h
      subst heq
      exact (auxForest F).isAncestor_refl x
    | succ k =>
      cases hs : auxSigma F x with
      | none => rw [weightedLA_succ_of_none F hs] at h; cases h
      | some c =>
        rw [weightedLA_succ_of_some F hs] at h
        have hbc := ih c hs h
        exact (auxForest F).isAncestor_trans hbc
          ((auxForest F).isAncestor_of_parent_some (show (auxForest F).parent x = some c from hs))

/-- Weighted distance from `a` to an ancestor `b` in `ℱ(λ)`. -/
noncomputable def weightedDistToAnc (F : TemporalForest V) (a b : AuxNode V) : ℕ :=
  weightedDepthToRoot F a - weightedDepthToRoot F b

/-- `weightedLA F a w` matches the exact geometric specification of `main.tex:255`: it returns
`none` iff the total weight to the root is `< w`, and `some b` iff `b` is the deepest ancestor of
`a` in `ℱ(λ)` with `weightedDistToAnc F a b ≥ w` (in fact `= w`). -/
theorem weightedLA_spec (F : TemporalForest V) (a : AuxNode V) (w : ℕ) :
    (weightedLA F a w = none ↔ weightedDepthToRoot F a < w) ∧
    ∀ b, weightedLA F a w = some b →
      (auxForest F).IsAncestor b a ∧
      weightedDistToAnc F a b = w ∧
      ∀ c, (auxForest F).IsAncestor c a → w ≤ weightedDistToAnc F a c →
        (auxForest F).IsAncestor c b := by
  have hmono : ∀ {x y}, (auxForest F).IsAncestor y x →
      weightedDepthToRoot F y ≤ weightedDepthToRoot F x := by
    intro x y hanc
    induction x using (auxSigma_wf F).induction with
    | h u ih =>
      by_cases huy : u = y
      · subst huy; exact le_rfl
      · obtain ⟨p, hp, hyp⟩ := (auxForest F).parent_some_of_isProperAncestor
          ((auxForest F).isProperAncestor_iff.mpr ⟨hanc, Ne.symm huy⟩)
        have hps : auxSigma F u = some p := hp
        rw [weightedDepthToRoot_of_some F hps]
        have := ih p hps hyp
        omega
  induction a using (auxSigma_wf F).induction generalizing w with
  | h x ih =>
    cases w with
    | zero =>
      refine ⟨by simp [weightedLA_zero], fun b hb => ?_⟩
      rw [weightedLA_zero] at hb
      have heq := Option.some.inj hb; subst heq
      exact ⟨(auxForest F).isAncestor_refl x, by simp [weightedDistToAnc], fun _ hc _ => hc⟩
    | succ k =>
      cases hs : auxSigma F x with
      | none =>
        rw [weightedLA_succ_of_none F hs, weightedDepthToRoot_of_none F hs]
        exact ⟨by simp, fun _ h => by cases h⟩
      | some p =>
        rw [weightedLA_succ_of_some F hs, weightedDepthToRoot_of_some F hs]
        have hwt : auxEdgeWeight F x p = 0 ∨ auxEdgeWeight F x p = 1 := by
          unfold auxEdgeWeight; split_ifs <;> simp
        have hxp : (auxForest F).parent x = some p := hs
        rcases hwt with hw0 | hw1
        · simp only [hw0, ↓reduceIte, Nat.zero_add]
          obtain ⟨hnone, hsome⟩ := ih p hs (k + 1)
          refine ⟨hnone, fun b hb => ?_⟩
          obtain ⟨hbp, hdist, hdeep⟩ := hsome b hb
          have hle := hmono hbp
          refine ⟨(auxForest F).isAncestor_trans hbp ((auxForest F).isAncestor_of_parent_some hxp),
            ?_, fun c hcx hcw => ?_⟩
          · unfold weightedDistToAnc at hdist ⊢
            rw [weightedDepthToRoot_of_some F hs, hw0, Nat.zero_add]
            exact hdist
          · have hne : c ≠ x := by
              intro hcx'; subst hcx'
              simp [weightedDistToAnc] at hcw
            have hcp := (auxForest F).isAncestor_parent_of_isProperAncestor
              ((auxForest F).isProperAncestor_iff.mpr ⟨hcx, hne⟩) hxp
            refine hdeep c hcp ?_
            unfold weightedDistToAnc at hcw ⊢
            rw [weightedDepthToRoot_of_some F hs, hw0, Nat.zero_add] at hcw
            exact hcw
        · simp only [hw1, one_ne_zero, ↓reduceIte]
          obtain ⟨hnone, hsome⟩ := ih p hs k
          refine ⟨by rw [hnone]; omega, fun b hb => ?_⟩
          obtain ⟨hbp, hdist, hdeep⟩ := hsome b hb
          have hle := hmono hbp
          refine ⟨(auxForest F).isAncestor_trans hbp ((auxForest F).isAncestor_of_parent_some hxp),
            ?_, fun c hcx hcw => ?_⟩
          · unfold weightedDistToAnc at hdist ⊢
            rw [weightedDepthToRoot_of_some F hs, hw1]
            omega
          · have hne : c ≠ x := by
              intro hcx'; subst hcx'
              simp [weightedDistToAnc] at hcw
            have hcp := (auxForest F).isAncestor_parent_of_isProperAncestor
              ((auxForest F).isProperAncestor_iff.mpr ⟨hcx, hne⟩) hxp
            have hle_c := hmono hcp
            refine hdeep c hcp ?_
            unfold weightedDistToAnc at hcw ⊢
            rw [weightedDepthToRoot_of_some F hs, hw1] at hcw
            omega

/-! ### Lemma 2 (`\label{lm:correct_updates}`, `main.tex:378-411`) and Degree Bound -/

/-- The affected-node set `U` of size at most 3 from Lemma 2 (`\label{lm:correct_updates}`,
`main.tex:382`) when deleting/adding label `ℓ` on edge `e_v = (v, p(v))`. -/
def updateAffectedSet (F : TemporalForest V) (v pv : V) (ℓ : ℤ) : Finset (AuxNode V) :=
  let base : Finset (AuxNode V) := {⟨ℓ, v⟩}
  let withChild := match blockPredAtTime F v ℓ with
    | none => base
    | some a => insert a base
  match finsetStrictPred (auxBlock F pv) ⟨ℓ, v⟩ with
  | none => withChild
  | some b => insert b withChild

/-- Explicit set characterization of `updateAffectedSet`. -/
theorem updateAffectedSet_eq (F : TemporalForest V) (v pv : V) (ℓ : ℤ) :
    updateAffectedSet F v pv ℓ =
      insert ⟨ℓ, v⟩ ((blockPredAtTime F v ℓ).toFinset ∪
        (finsetStrictPred (auxBlock F pv) ⟨ℓ, v⟩).toFinset) := by
  ext x
  unfold updateAffectedSet
  dsimp only
  cases blockPredAtTime F v ℓ <;> cases finsetStrictPred (auxBlock F pv) ⟨ℓ, v⟩ <;>
    simp [or_comm, or_left_comm, or_assoc]

theorem updateAffectedSet_card_le_three (F : TemporalForest V) (v pv : V) (ℓ : ℤ) :
    (updateAffectedSet F v pv ℓ).card ≤ 3 := by
  unfold updateAffectedSet
  dsimp only
  cases blockPredAtTime F v ℓ <;> cases finsetStrictPred (auxBlock F pv) ⟨ℓ, v⟩
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

/-- **Lemma 2 (`\label{lm:correct_updates}`, `main.tex:378-411`)**:
Consider a rooted forest `F.forest = F'.forest`, an edge `e_v = (v, pv)`, and a label `ℓ ∈ λ'(e_v)`
such that `λ(e_v) = λ'(e_v) \ {ℓ}` and `λ(e') = λ'(e')` for all other edges `e' ≠ e_v`.
Then `V(ℱ(λ)) = V(ℱ(λ')) \ {(ℓ, v)}` and every node in `V(ℱ(λ)) \ U` has the exact same parent
(or lack thereof) in `ℱ(λ)` and `ℱ(λ')`. -/
theorem lm_correct_updates (F F' : TemporalForest V) {v pv : V} {ℓ : ℤ}
    (hforest : F.forest = F'.forest) (hpv : F.forest.parent v = some pv)
    (hℓ' : ℓ ∈ F'.labels v) (hdiff_v : F.labels v = (F'.labels v).erase ℓ)
    (hsame : ∀ x, x ≠ v → F.labels x = F'.labels x) :
    auxNodes F = (auxNodes F').erase ⟨ℓ, v⟩ ∧
    ∀ a ∈ auxNodes F, a ∉ updateAffectedSet F v pv ℓ → auxSigma F a = auxSigma F' a := by
  have hℓ_not : ℓ ∉ F.labels v := by rw [hdiff_v]; exact Finset.notMem_erase ℓ _
  have hnodes : auxNodes F = (auxNodes F').erase ⟨ℓ, v⟩ := by
    ext a
    rw [Finset.mem_erase, mem_auxNodes_iff, mem_auxNodes_iff, hforest]
    by_cases hav : a.vertex = v
    · rw [hav, hdiff_v, Finset.mem_erase]
      constructor
      · rintro ⟨hv, hneℓ, hmem⟩
        refine ⟨fun heq => hneℓ (congrArg AuxNode.time heq), hv, hmem⟩
      · rintro ⟨hne, hv, hmem⟩
        refine ⟨hv, fun ht => hne (AuxNode.ext ht hav), hmem⟩
    · rw [hsame a.vertex hav]
      constructor
      · rintro ⟨hv, hmem⟩
        exact ⟨fun heq => hav (congrArg AuxNode.vertex heq), hv, hmem⟩
      · rintro ⟨_, hv, hmem⟩
        exact ⟨hv, hmem⟩
  have hblock_ne : ∀ y, y ≠ pv → auxBlock F y = auxBlock F' y := by
    intro y hy
    ext a
    rw [mem_auxBlock_iff, mem_auxBlock_iff, hforest]
    by_cases hav : a.vertex = v
    · rw [hav]
      have hpv' : F'.forest.parent v = some pv := hforest ▸ hpv
      constructor <;> rintro ⟨hpy, _⟩
      · exact (hy (Option.some.inj (hpy.symm.trans hpv'))).elim
      · exact (hy (Option.some.inj (hpy.symm.trans hpv'))).elim
    · rw [hsame a.vertex hav]
  have hblock_pv : auxBlock F pv = (auxBlock F' pv).erase ⟨ℓ, v⟩ := by
    ext a
    rw [Finset.mem_erase, mem_auxBlock_iff, mem_auxBlock_iff, hforest]
    by_cases hav : a.vertex = v
    · rw [hav, hdiff_v, Finset.mem_erase]
      constructor
      · rintro ⟨hp, hneℓ, hmem⟩
        exact ⟨fun heq => hneℓ (congrArg AuxNode.time heq), hp, hmem⟩
      · rintro ⟨hne, hp, hmem⟩
        exact ⟨hp, fun ht => hne (AuxNode.ext ht hav), hmem⟩
    · rw [hsame a.vertex hav]
      constructor
      · rintro ⟨hp, hmem⟩
        exact ⟨fun heq => hav (congrArg AuxNode.vertex heq), hp, hmem⟩
      · rintro ⟨_, hp, hmem⟩
        exact ⟨hp, hmem⟩
  have hmem_pv' : (⟨ℓ, v⟩ : AuxNode V) ∈ auxBlock F' pv :=
    (mem_auxBlock_iff F').mpr ⟨hforest ▸ hpv, hℓ'⟩
  refine ⟨hnodes, fun a ha hnotU => ?_⟩
  have ha' : a ∈ auxNodes F' := by
    rw [hnodes, Finset.mem_erase] at ha; exact ha.2
  have hne_self : a ≠ ⟨ℓ, v⟩ := by
    rw [hnodes, Finset.mem_erase] at ha; exact ha.1
  have hne_pred : ∀ b, blockPredAtTime F v ℓ = some b → a ≠ b := by
    intro b hb heq
    apply hnotU
    unfold updateAffectedSet
    simp only [hb]
    cases finsetStrictPred (auxBlock F pv) ⟨ℓ, v⟩ <;> simp [heq]
  have hne_spred : ∀ b, finsetStrictPred (auxBlock F pv) ⟨ℓ, v⟩ = some b → a ≠ b := by
    intro b hb heq
    apply hnotU
    unfold updateAffectedSet
    simp only [hb]
    simp [heq]
  unfold auxSigma
  simp only [ha, ha', ↓reduceDIte]
  cases hpa : F.forest.parent a.vertex with
  | none =>
    have hpa' : F'.forest.parent a.vertex = none := hforest ▸ hpa
    simp [hpa']
  | some y =>
    have hpa' : F'.forest.parent a.vertex = some y := hforest ▸ hpa
    simp only [hpa']
    by_cases hyv : y = v
    · -- Case 1: `a ∈ ℬ_v \ U`, so `p(a.vertex) = v`.
      subst y
      have hne_v_pv : v ≠ pv := F.forest.parent_ne_self hpv
      have hBv : auxBlock F v = auxBlock F' v := hblock_ne v hne_v_pv
      have haB : a ∈ auxBlock F v := (mem_auxBlock_iff F).mpr ⟨hpa, ((mem_auxNodes_iff F).mp ha).2⟩
      rw [← hforest, hpv, hBv]
      by_cases hsucc_eq : finsetSucc (F.labels v) a.time = finsetSucc (F'.labels v) a.time
      · rw [hsucc_eq]
      · -- `succ(a.time, λ(e_v)) ≠ succ(a.time, λ'(e_v))` forces `a.time ≤ ℓ`, hence
        -- `blockPredAtTime F v ℓ = some b` with `a < b` and `sSucc a = some c ≤ b`,
        -- so `c.time ≤ b.time ≤ ℓ ≤ succ(...)` in both `F` and `F'`.
        have ha_le : a.time ≤ ℓ := by
          by_contra hgt
          have hlt : ℓ < a.time := lt_of_not_ge hgt
          apply hsucc_eq
          have hmem_ge : ∀ z, a.time ≤ z → (z ∈ F.labels v ↔ z ∈ F'.labels v) := by
            intro z hle
            rw [hdiff_v, Finset.mem_erase]
            exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          cases h1 : finsetSucc (F.labels v) a.time with
          | none =>
            symm
            rw [finsetSucc_eq_none_iff]
            intro z hz
            by_contra hle
            have hle' : a.time ≤ z := not_lt.mp hle
            exact not_lt_of_ge hle'
              ((finsetSucc_eq_none_iff.mp h1) z ((hmem_ge z hle').mpr hz))
          | some m =>
            have hm := finsetSucc_eq_some_iff.mp h1
            symm
            exact finsetSucc_eq_some_iff.mpr
              ⟨(hmem_ge m hm.2.1).mp hm.1, hm.2.1,
                fun z hz hle => hm.2.2 z ((hmem_ge z hle).mpr hz) hle⟩
        -- Therefore `blockPredAtTime F v ℓ` exists!
        cases hpred : blockPredAtTime F v ℓ with
        | none =>
          exfalso
          have := (blockPredAtTime_eq_none_iff F).mp hpred a haB
          omega
        | some b =>
          have hb := (blockPredAtTime_eq_some_iff F).mp hpred
          have hab_le : a ≤ b := hb.2.2 a haB ha_le
          have hab_lt : a < b := lt_of_le_of_ne hab_le (hne_pred b hpred)
          -- Hence strict successor `c` of `a` in `auxBlock F' v = auxBlock F v` exists and `c ≤ b`.
          cases hs : finsetStrictSucc (auxBlock F' v) a with
          | none =>
            exfalso
            rw [← hBv] at hs
            have := (finsetStrictSucc_eq_none_iff.mp hs) b hb.1
            exact not_le_of_gt hab_lt this
          | some c =>
            have hc := finsetStrictSucc_eq_some_iff.mp hs
            have hcb : c ≤ b := hc.2.2 b (hBv ▸ hb.1) hab_lt
            have hct_le : c.time ≤ ℓ := (AuxNode.time_le_of_le hcb).trans hb.2.1
            -- Also `finsetSucc (F'.labels v) a.time = some ℓ` (since `ℓ` is the sole difference).
            have hℓ'_eq : finsetSucc (F'.labels v) a.time = some ℓ := by
              cases h2 : finsetSucc (F'.labels v) a.time with
              | none =>
                exfalso
                have := (finsetSucc_eq_none_iff.mp h2) ℓ hℓ'
                omega
              | some m =>
                by_cases hmℓ : m = ℓ
                · subst hmℓ; rfl
                · exfalso
                  have hm := finsetSucc_eq_some_iff.mp h2
                  have h1 : finsetSucc (F.labels v) a.time = some m := by
                    refine finsetSucc_eq_some_iff.mpr ⟨?_, hm.2.1, fun z hz haz => ?_⟩
                    · rw [hdiff_v, Finset.mem_erase]; exact ⟨hmℓ, hm.1⟩
                    · rw [hdiff_v, Finset.mem_erase] at hz
                      exact hm.2.2 z hz.2 haz
                  exact hsucc_eq (h1.trans h2.symm)
            rw [hℓ'_eq]
            simp only [hct_le, ↓reduceIte]
            cases h1 : finsetSucc (F.labels v) a.time with
            | none => rfl
            | some m₁ =>
              have hm₁ := finsetSucc_eq_some_iff.mp h1
              have hℓ_le_m₁ : ℓ ≤ m₁ := by
                have hm₁' : m₁ ∈ F'.labels v := by
                  rw [hdiff_v, Finset.mem_erase] at hm₁; exact hm₁.1.2
                exact (finsetSucc_eq_some_iff.mp hℓ'_eq).2.2 m₁ hm₁' hm₁.2.1
              have hcm₁ : c.time ≤ m₁ := hct_le.trans hℓ_le_m₁
              simp [hcm₁]
    · -- Case 2: `y ≠ v`.
      by_cases hypv : y = pv
      · -- Subcase 2a: `a ∈ ℬ_{p(v)} \ U`.
        subst y
        have hlab_eq : F.labels pv = F'.labels pv := hsame pv hyv
        have hss_eq : finsetStrictSucc (auxBlock F pv) a = finsetStrictSucc (auxBlock F' pv) a := by
          -- Show `⟨ℓ, v⟩` cannot change the strict successor of `a` since `a ≠ spred ⟨ℓ, v⟩`.
          rcases lt_or_gt_of_ne hne_self with halt | hagt
          · -- `a < ⟨ℓ, v⟩`, so strict predecessor `b` of `⟨ℓ, v⟩` in `ℬ_{p(v)}` exists and `a < b`.
            cases hsp : finsetStrictPred (auxBlock F pv) ⟨ℓ, v⟩ with
            | none =>
              exfalso
              have haB : a ∈ auxBlock F pv :=
                (mem_auxBlock_iff F).mpr ⟨hpa, ((mem_auxNodes_iff F).mp ha).2⟩
              exact not_le_of_gt halt ((finsetStrictPred_eq_none_iff.mp hsp) a haB)
            | some b =>
              have hb := finsetStrictPred_eq_some_iff.mp hsp
              have haB : a ∈ auxBlock F pv :=
                (mem_auxBlock_iff F).mpr ⟨hpa, ((mem_auxNodes_iff F).mp ha).2⟩
              have hab : a < b := lt_of_le_of_ne (hb.2.2 a haB halt) (hne_spred b hsp)
              cases hs : finsetStrictSucc (auxBlock F pv) a with
              | none =>
                exfalso
                exact not_le_of_gt hab ((finsetStrictSucc_eq_none_iff.mp hs) b hb.1)
              | some c =>
                have hc := finsetStrictSucc_eq_some_iff.mp hs
                have hcb : c ≤ b := hc.2.2 b hb.1 hab
                have hc_lt_lv : c < ⟨ℓ, v⟩ := lt_of_le_of_lt hcb hb.2.1
                symm
                refine finsetStrictSucc_eq_some_iff.mpr ⟨?_, hc.2.1, fun d hd had => ?_⟩
                · rw [hblock_pv, Finset.mem_erase] at hc; exact hc.1.2
                · by_cases hdlv : d = ⟨ℓ, v⟩
                  · subst hdlv; exact le_of_lt hc_lt_lv
                  · exact hc.2.2 d (by rw [hblock_pv, Finset.mem_erase]; exact ⟨hdlv, hd⟩) had
          · -- `⟨ℓ, v⟩ < a`, so `{x ∈ ℬ_{p(v)} | a < x}` is identical in `F` and `F'`.
            have hmem_gt : ∀ x, a < x → (x ∈ auxBlock F pv ↔ x ∈ auxBlock F' pv) := by
              intro x hax
              rw [hblock_pv, Finset.mem_erase]
              exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; exact lt_asymm hagt hax, h⟩⟩
            cases h1 : finsetStrictSucc (auxBlock F pv) a with
            | none =>
              symm
              rw [finsetStrictSucc_eq_none_iff]
              intro x hx
              by_contra hlt
              have hax : a < x := lt_of_not_ge hlt
              exact not_le_of_gt hax
                ((finsetStrictSucc_eq_none_iff.mp h1) x ((hmem_gt x hax).mpr hx))
            | some c =>
              have hc := finsetStrictSucc_eq_some_iff.mp h1
              symm
              exact finsetStrictSucc_eq_some_iff.mpr
                ⟨(hmem_gt c hc.2.1).mp hc.1, hc.2.1,
                  fun x hx hax => hc.2.2 x ((hmem_gt x hax).mpr hx) hax⟩
        rw [← hforest, hlab_eq, hss_eq]
      · -- Subcase 2b: `y ≠ v` and `y ≠ p(v)` — both `ℬ_y` and `λ(e_y)` are completely unchanged.
        rw [← hforest, hblock_ne y hypv, hsame y hyv]

/-- Corollary (`main.tex:416`): every node in `ℱ(λ)` has at most 2 children (at most 1 red child
and at most 1 blue child). -/
theorem auxNode_children_card_le_two (F : TemporalForest V) {a : AuxNode V} (ha : a ∈ auxNodes F) :
    ((auxNodes F).filter (fun x => auxSigma F x = some a)).card ≤ 2 := by
  -- Construct `F0` by erasing `a.time` from `F.labels a.vertex`; every child of `a` in `F`
  -- has a different parent in `F0`, hence belongs to `updateAffectedSet F0 \ {a}` (size ≤ 2).
  have hmem := (mem_auxNodes_iff F).mp ha
  cases hpv : F.forest.parent a.vertex with
  | none => exact (parent_ne_none_of_mem_auxNodes F ha hpv).elim
  | some pv =>
    let F0 : TemporalForest V :=
      { forest := F.forest
        labels := fun x => if x = a.vertex then (F.labels a.vertex).erase a.time else F.labels x
        labels_empty_of_root := fun x hx => by
          by_cases hxa : x = a.vertex
          · subst hxa; rw [hpv] at hx; cases hx
          · simp [hxa, F.labels_empty_of_root x hx] }
    have hupd := lm_correct_updates F0 F rfl hpv hmem.2 (by simp [F0])
      (fun x hx => by simp [F0, hx])
    have hsub : (auxNodes F).filter (fun x => auxSigma F x = some a) ⊆
        (updateAffectedSet F0 a.vertex pv a.time).erase a := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hne : x ≠ a := by
        intro heq; subst heq
        exact (auxForest F).parent_ne_self hx.2 rfl
      have hx0 : x ∈ auxNodes F0 := by
        rw [hupd.1, Finset.mem_erase]; exact ⟨hne, hx.1⟩
      rw [Finset.mem_erase]
      refine ⟨hne, ?_⟩
      by_contra hnotU
      have hsame := hupd.2 x hx0 hnotU
      rw [hx.2] at hsame
      have ha0 : a ∈ auxNodes F0 := auxSigma_mem F0 hsame
      rw [hupd.1, Finset.mem_erase] at ha0
      exact ha0.1 rfl
    have ha_in_U : a ∈ updateAffectedSet F0 a.vertex pv a.time := by
      unfold updateAffectedSet
      dsimp only
      cases blockPredAtTime F0 a.vertex a.time <;>
        cases finsetStrictPred (auxBlock F0 pv) ⟨a.time, a.vertex⟩ <;> simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha_in_U] at hcard
    have h3 := updateAffectedSet_card_le_three F0 a.vertex pv a.time
    omega

/-! ### Lemma 4 (`lemma:path_query_correctness_1`) & Lemma 3 (`lemma:correctness_ea_query`) -/

private theorem red_chain_invariant (F : TemporalForest V) {w v : V}
    (hpw : F.forest.parent w = some v) (a : AuxNode V) (ha : a ∈ auxBlock F w) :
    (weightedLA F a 1 = none → extSucc (F.labels w) (ofInt a.time) = ⊤) ∧
    ∀ b, weightedLA F a 1 = some b →
      b.vertex = w ∧ extSucc (F.labels w) (ofInt a.time) = ofInt b.time := by
  induction a using (auxSigma_wf F).induction with
  | h x ih =>
    cases hs : auxSigma F x with
    | none =>
      rw [weightedLA_succ_of_none F hs]
      refine ⟨fun _ => ?_, fun _ h => by cases h⟩
      -- Since `auxSigma F x = none` and `p(w) = some v`, `finsetSucc (F.labels w) x.time = none`.
      have hx_mem : x ∈ auxNodes F := (Finset.mem_filter.mp ha).1
      have hxp : F.forest.parent x.vertex = some w := ((mem_auxBlock_iff F).mp ha).1
      unfold auxSigma at hs
      simp only [hx_mem, ↓reduceDIte, hxp, hpw] at hs
      cases hss : finsetStrictSucc (auxBlock F w) x with
      | none =>
        cases hℓ : finsetSucc (F.labels w) x.time with
        | none => rw [extSucc_ofInt, hℓ]
        | some ℓ' => simp [hss, hℓ] at hs
      | some c =>
        cases hℓ : finsetSucc (F.labels w) x.time with
        | none => simp [hss, hℓ] at hs
        | some ℓ' =>
          simp only [hss, hℓ] at hs
          split_ifs at hs
    | some y =>
      rw [weightedLA_succ_of_some F hs]
      obtain ⟨w', hxw', _, hred | hblue⟩ := auxSigma_eq_some_cases F hs
      · have hww : w' = w := Option.some.inj (hxw'.symm.trans ((mem_auxBlock_iff F).mp ha).1)
        subst w'
        rcases hred with ⟨hyB, hxy, _, hw0, hyle⟩
        simp only [hw0, ↓reduceIte]
        -- `x.time ≤ y.time ≤ succ(x.time, λ(e_w))` forces equal successors on `e_w`.
        have hsucc_eq : extSucc (F.labels w) (ofInt x.time) =
            extSucc (F.labels w) (ofInt y.time) := by
          have h1 : extSucc (F.labels w) (ofInt x.time) ≤ extSucc (F.labels w) (ofInt y.time) :=
            extSucc_mono _ (ofInt_le_ofInt.mpr (AuxNode.time_le_of_lt hxy))
          have hle_succ : ofInt y.time ≤ extSucc (F.labels w) (ofInt x.time) :=
            hyle (by simp [hpw])
          have h2 : extSucc (F.labels w) (ofInt y.time) ≤ extSucc (F.labels w) (ofInt x.time) := by
            cases hx_s : extSucc (F.labels w) (ofInt x.time) using extInt_cases with
            | hbot => exact (extSucc_ne_bot _ _ hx_s).elim
            | htop => exact le_top
            | hfin z =>
              rw [hx_s] at hle_succ
              have hz := (extSucc_eq_ofInt_iff.mp hx_s)
              cases hy_s : extSucc (F.labels w) (ofInt y.time) using extInt_cases with
              | hbot => exact bot_le
              | htop =>
                rw [extSucc_eq_top_iff] at hy_s
                exact (not_lt_of_ge hle_succ (hy_s z hz.1)).elim
              | hfin z' =>
                rw [extSucc_eq_ofInt_iff] at hy_s
                exact ofInt_le_ofInt.mpr (hy_s.2.2 z hz.1 hle_succ)
          exact le_antisymm h1 h2
        rw [hsucc_eq]
        exact ih y hs hyB
      · have hww : w' = w := Option.some.inj (hxw'.symm.trans ((mem_auxBlock_iff F).mp ha).1)
        subst w'
        rcases hblue with ⟨hyv, _, hℓ, hw1, _⟩
        simp only [hw1, one_ne_zero, ↓reduceIte, weightedLA_zero]
        refine ⟨(fun h => by cases h), fun b hb => ?_⟩
        have heq := Option.some.inj hb
        subst heq
        exact ⟨hyv, by rw [extSucc_ofInt, hℓ]⟩

/-- **Lemma 4 (`\label{lemma:path_query_correctness_1}`, `main.tex:666-693`)**:
Upward EA query correctness for the base cases `v = p(u)` (depth difference 1) and
`v = p(p(u))` (depth difference 2), using `d(u) - d(v) - 1` (matching `main.tex:674, 690`). -/
theorem lemma_path_query_correctness_1 (F : TemporalForest V) {u v : V} (t : ExtInt)
    (hcase : F.forest.parent u = some v ∨
      ∃ w, F.forest.parent u = some w ∧ F.forest.parent w = some v) :
    (extSucc (F.labels u) t = ⊤ → EA F u v t = ⊤) ∧
    ∀ ℓ : ℤ, extSucc (F.labels u) t = ofInt ℓ →
      (weightedLA F ⟨ℓ, u⟩ (F.forest.depth u - F.forest.depth v - 1) = none → EA F u v t = ⊤) ∧
      ∀ b, weightedLA F ⟨ℓ, u⟩ (F.forest.depth u - F.forest.depth v - 1) = some b →
        ((F.forest.parent u = some v → b.vertex = u) ∧
         (∀ w, F.forest.parent u = some w → F.forest.parent w = some v → b.vertex = w) ∧
         EA F u v t = ofInt b.time) := by
  rcases hcase with hp | ⟨w, hpu, hpw⟩
  · -- Case `v = p(u)`: `d(u) - d(v) - 1 = 0`.
    have hd : F.forest.depth u - F.forest.depth v - 1 = 0 := by
      rw [F.forest.depth_eq_succ_of_parent_some hp]; omega
    rw [EA_step_parent F hp t, hd]
    refine ⟨fun htop => htop, fun ℓ hℓ => ?_⟩
    rw [weightedLA_zero]
    refine ⟨(fun h => by cases h), fun b hb => ?_⟩
    have heq := Option.some.inj hb; subst heq
    refine ⟨fun _ => rfl, fun w' h1 h2 => ?_, hℓ⟩
    have hwv : w' = v := Option.some.inj (h1.symm.trans hp)
    subst hwv
    exact (F.forest.parent_ne_self h2 rfl).elim
  · -- Case `v = p(p(u))`: `d(u) - d(v) - 1 = 1`.
    have hd : F.forest.depth u - F.forest.depth v - 1 = 1 := by
      rw [F.forest.depth_eq_succ_of_parent_some hpu, F.forest.depth_eq_succ_of_parent_some hpw]
      omega
    have hEA : EA F u v t = extSucc (F.labels w) (extSucc (F.labels u) t) := by
      rw [EA_split_ancestor F (F.forest.isAncestor_of_parent_some hpu)
        (F.forest.isAncestor_of_parent_some hpw) t,
        EA_step_parent F hpu t, EA_step_parent F hpw]
    rw [hd, hEA]
    refine ⟨fun htop => by rw [htop, extSucc_top], fun ℓ hℓ => ?_⟩
    rw [hℓ]
    have hℓ_mem : ℓ ∈ F.labels u := (extSucc_eq_ofInt_iff.mp hℓ).1
    have haB : (⟨ℓ, u⟩ : AuxNode V) ∈ auxBlock F w := (mem_auxBlock_iff F).mpr ⟨hpu, hℓ_mem⟩
    obtain ⟨hnone, hsome⟩ := red_chain_invariant F hpw ⟨ℓ, u⟩ haB
    refine ⟨hnone, fun b hb => ?_⟩
    obtain ⟨hbv, hbe⟩ := hsome b hb
    refine ⟨fun hpuv => ?_, fun w' h1 _ => ?_, hbe⟩
    · have hwv : w = v := Option.some.inj (hpu.symm.trans hpuv)
      subst hwv
      exact (F.forest.parent_ne_self hpw rfl).elim
    · have hww : w' = w := Option.some.inj (h1.symm.trans hpu)
      subst hww; exact hbv

/-- **Lemma 3 (`\label{lemma:correctness_ea_query}`, `main.tex:451-454, 697-728`)**:
Let `u, v ∈ V(F)` where `v` is a proper ancestor of `u`, let `t ∈ ℤ ∪ {-∞}`, and define
`ℓ = succ(t, λ(e_u))`.
If (i) `ℓ = +∞` or (ii) `ℓ < +∞` and `LA((ℓ, u), d(u) - d(v) - 1)` does not exist, then
`EA(u, v, t) = +∞`. Otherwise, `LA((ℓ, u), d(u) - d(v) - 1) = (ℓ*, w)` where `w` is the unique
ancestor of `u` with `p(w) = v` and `ℓ* = EA(u, v, t)`. -/
theorem lemma_correctness_ea_query (F : TemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    (extSucc (F.labels u) t = ⊤ → EA F u v t = ⊤) ∧
    ∀ ℓ : ℤ, extSucc (F.labels u) t = ofInt ℓ →
      (weightedLA F ⟨ℓ, u⟩ (F.forest.depth u - F.forest.depth v - 1) = none → EA F u v t = ⊤) ∧
      ∀ b, weightedLA F ⟨ℓ, u⟩ (F.forest.depth u - F.forest.depth v - 1) = some b →
        F.forest.IsAncestor b.vertex u ∧ F.forest.parent b.vertex = some v ∧
        EA F u v t = ofInt b.time := by
  generalize hk : F.forest.depth u - F.forest.depth v = diff
  induction diff using Nat.strongRecOn generalizing u v t with
  | ind d ih =>
    have hlt := F.forest.depth_lt_of_isProperAncestor hanc
    obtain ⟨x, hpx, hvx⟩ := F.forest.parent_some_of_isProperAncestor hanc
    by_cases hvx_eq : v = x
    · -- Base case `d = 1`: `v = p(u)`.
      subst hvx_eq
      obtain ⟨h1, h2⟩ := lemma_path_query_correctness_1 F t (Or.inl hpx)
      refine ⟨h1, fun ℓ hℓ => ?_⟩
      obtain ⟨h2a, h2b⟩ := h2 ℓ hℓ
      refine ⟨by rwa [← hk], fun b hb => ?_⟩
      rw [← hk] at hb
      obtain ⟨hbv, _, hEA⟩ := h2b b hb
      have hbu := hbv hpx
      exact ⟨hbu ▸ F.forest.isAncestor_refl u, hbu ▸ hpx, hEA⟩
    · obtain ⟨y, hpy, hvy⟩ := F.forest.parent_some_of_isProperAncestor
        (F.forest.isProperAncestor_iff.mpr ⟨hvx, hvx_eq⟩)
      by_cases hvy_eq : v = y
      · -- Base case `d = 2`: `v = p(p(u))`.
        subst hvy_eq
        obtain ⟨h1, h2⟩ := lemma_path_query_correctness_1 F t (Or.inr ⟨x, hpx, hpy⟩)
        refine ⟨h1, fun ℓ hℓ => ?_⟩
        obtain ⟨h2a, h2b⟩ := h2 ℓ hℓ
        refine ⟨by rwa [← hk], fun b hb => ?_⟩
        rw [← hk] at hb
        obtain ⟨_, hbw, hEA⟩ := h2b b hb
        have hbx := hbw x hpx hpy
        exact ⟨hbx ▸ F.forest.isAncestor_of_parent_some hpx, hbx ▸ hpy, hEA⟩
      · -- Inductive step `d > 2`: split through `x = p(u)` and `y = p(x)`.
        have hux : F.forest.IsAncestor x u := F.forest.isAncestor_of_parent_some hpx
        have hxy : F.forest.IsAncestor y x := F.forest.isAncestor_of_parent_some hpy
        have huy : F.forest.IsAncestor y u := F.forest.isAncestor_trans hxy hux
        have hvx_prop : F.forest.IsProperAncestor v x :=
          F.forest.isProperAncestor_iff.mpr ⟨hvx, hvx_eq⟩
        have hvy_prop : F.forest.IsProperAncestor v y :=
          F.forest.isProperAncestor_iff.mpr ⟨hvy, hvy_eq⟩
        have hd_x : F.forest.depth x - F.forest.depth v = d - 1 := by
          have := F.forest.depth_eq_succ_of_parent_some hpx
          have := F.forest.depth_lt_of_isProperAncestor hvx_prop
          omega
        have hd_ge : 3 ≤ d := by
          have := F.forest.depth_eq_succ_of_parent_some hpx
          have := F.forest.depth_eq_succ_of_parent_some hpy
          have := F.forest.depth_lt_of_isProperAncestor hvy_prop
          omega
        have hsplit_eq : ∀ ℓ' : ℤ, ℓ' ∈ F.labels x →
            EA F u v t = EA F x v (ofInt ℓ') → EA F u v t = EA F x v (ofInt ℓ') :=
          fun _ _ h => h
        -- Base step from `u` to `y = p(p(u))`.
        obtain ⟨hbase_top, hbase_fin⟩ := lemma_path_query_correctness_1 F t (Or.inr ⟨x, hpx, hpy⟩)
        have hd_uy : F.forest.depth u - F.forest.depth y - 1 = 1 := by
          rw [F.forest.depth_eq_succ_of_parent_some hpx, F.forest.depth_eq_succ_of_parent_some hpy]
          omega
        refine ⟨fun htop => ?_, fun ℓ hℓ => ?_⟩
        · rw [EA_split_ancestor F huy hvy t, hbase_top htop, EA_top]
        · obtain ⟨hb_none, hb_some⟩ := hbase_fin ℓ hℓ
          rw [hd_uy] at hb_none hb_some
          have hd_split : d - 1 = 1 + (d - 2) := by omega
          rw [hd_split, weightedLA_add]
          cases hla1 : weightedLA F ⟨ℓ, u⟩ 1 with
          | none =>
            simp only [Option.bind_none]
            refine ⟨fun _ => ?_, fun _ h => by cases h⟩
            rw [EA_split_ancestor F huy hvy t, hb_none hla1, EA_top]
          | some mid =>
            simp only [Option.bind_some]
            obtain ⟨_, hmid_v, hmid_EA⟩ := hb_some mid hla1
            have hmid_x : mid.vertex = x := hmid_v x hpx hpy
            have hmid_mem : mid.time ∈ F.labels x := by
              have hmem := (mem_auxNodes_iff F).mp
                (by
                  have hanc_m := weightedLA_isAncestor F hla1
                  have ha_m : (⟨ℓ, u⟩ : AuxNode V) ∈ auxNodes F :=
                    (mem_auxNodes_iff F).mpr
                      ⟨F.forest.mem_of_parent_some hpx, (extSucc_eq_ofInt_iff.mp hℓ).1⟩
                  have hne_m : mid ≠ ⟨ℓ, u⟩ := by
                    intro heq
                    have : mid.vertex = u := congrArg AuxNode.vertex heq
                    rw [hmid_x] at this
                    exact F.forest.parent_ne_self hpx this.symm
                  -- Since `mid` is a proper ancestor of `⟨ℓ, u⟩`, its vertex and label are active.
                  have hspec := (weightedLA_spec F ⟨ℓ, u⟩ 1).2 mid hla1
                  cases hp_m : (auxForest F).parent mid with
                  | some q => exact (auxForest F).mem_of_parent_some hp_m
                  | none =>
                    -- `mid` is the root of `⟨ℓ, u⟩` in `auxForest F`!
                    have hr_eq := (auxForest F).rootOf_eq_of_isAncestor hspec.1
                    have hr_m := (auxForest F).rootOf_of_parent_none hp_m
                    rw [← hr_m, hr_eq]
                    exact (auxForest F).rootOf_mem ha_m)
              rw [hmid_x] at hmem
              exact hmem.2
            -- Equation (1) (`main.tex:708-712`): `EA(u, v, t) = EA(x, v, mid.time)`.
            have hEA_eq : EA F u v t = EA F x v (ofInt mid.time) := by
              rw [EA_split_ancestor F huy hvy t, hmid_EA,
                EA_split_ancestor F hxy hvy (ofInt mid.time),
                EA_step_parent F hpy (ofInt mid.time), extSucc_of_mem hmid_mem]
            have hsucc_mid : extSucc (F.labels x) (ofInt mid.time) = ofInt mid.time :=
              extSucc_of_mem hmid_mem
            have hmid_eq : mid = ⟨mid.time, x⟩ := AuxNode.ext rfl hmid_x
            obtain ⟨_, hIH⟩ := ih (d - 1) (by omega) hvx_prop (ofInt mid.time) hd_x
            obtain ⟨hIH_none, hIH_some⟩ := hIH mid.time hsucc_mid
            have hd_x_sub : d - 1 - 1 = d - 2 := by omega
            rw [hd_x_sub, ← hmid_eq] at hIH_none hIH_some
            refine ⟨fun hnone => by rw [hEA_eq]; exact hIH_none hnone, fun b hb => ?_⟩
            obtain ⟨hbx, hbp, hEA_x⟩ := hIH_some b hb
            exact ⟨F.forest.isAncestor_trans hbx hux, hbp, hEA_eq.trans hEA_x⟩

/-! ### Link and Cut Invariance on `ℱ(λ)` (Section 3.2, `main.tex:478-484`) -/

/-- Linking root `u` to vertex `v` (`rootOf u ≠ rootOf v`) with singleton label `{ℓ}` on edge
`(u, v)` adds node `⟨ℓ, u⟩` to `ℱ` and changes `auxSigma` only on nodes inside
`updateAffectedSet F u v ℓ` (at most 3 nodes: `⟨ℓ, u⟩`, `pred(ℓ, ℬ_u)`,
`strictPred(⟨ℓ, u⟩, ℬ_v)`). -/
theorem auxSigma_link_eq (F F' : TemporalForest V) {u v : V} {ℓ : ℤ}
    (hu : u ∈ F.forest.verts) (hv : v ∈ F.forest.verts)
    (hroot : F.forest.parent u = none) (hdiff : F.forest.rootOf u ≠ F.forest.rootOf v)
    (hforest : F'.forest = F.forest.link u v hu hv hroot hdiff)
    (hlab_u : F'.labels u = {ℓ}) (hlab_ne : ∀ x, x ≠ u → F'.labels x = F.labels x) :
    auxNodes F' = insert ⟨ℓ, u⟩ (auxNodes F) ∧
    ∀ a ∈ auxNodes F, a ∉ updateAffectedSet F u v ℓ → auxSigma F a = auxSigma F' a := by
  -- Introduce intermediate `F_mid` with the linked topology and empty label set on `e_u`.
  let Fmid : TemporalForest V :=
    { forest := F'.forest
      labels := F.labels
      labels_empty_of_root := fun x hx => by
        have hx0 : F.forest.parent x = none := by
          rw [hforest, F.forest.parent_link] at hx
          split_ifs at hx with hxu
          exact hx
        exact F.labels_empty_of_root x hx0 }
  have hlab_u0 : F.labels u = ∅ := F.labels_empty_of_root u hroot
  have hpu' : F'.forest.parent u = some v := by rw [hforest, F.forest.parent_link]; simp
  have hpu_mid : Fmid.forest.parent u = some v := hpu'
  have hmid_nodes : auxNodes Fmid = auxNodes F := by
    ext a
    rw [mem_auxNodes_iff, mem_auxNodes_iff]
    simp [Fmid, hforest]
  have hmid_block : ∀ y, auxBlock Fmid y = auxBlock F y := by
    intro y
    ext a
    rw [mem_auxBlock_iff, mem_auxBlock_iff]
    by_cases hau : a.vertex = u
    · rw [hau, hlab_u0]; simp [Fmid]
    · simp [Fmid, hforest, hau]
  have hmid_sigma : ∀ a ∈ auxNodes F, auxSigma F a = auxSigma Fmid a := by
    intro a ha
    have ha_mid : a ∈ auxNodes Fmid := hmid_nodes ▸ ha
    have hau : a.vertex ≠ u := by
      intro heq
      have hmem := (mem_auxNodes_iff F).mp ha
      rw [heq, hlab_u0] at hmem
      exact Finset.notMem_empty _ hmem.2
    unfold auxSigma
    simp only [ha, ha_mid, ↓reduceDIte]
    have hpa : Fmid.forest.parent a.vertex = F.forest.parent a.vertex := by
      simp [Fmid, hforest, hau]
    rw [hpa]
    cases hp : F.forest.parent a.vertex with
    | none => rfl
    | some y =>
      dsimp only
      rw [hmid_block y]
      by_cases hyu : y = u
      · subst y
        rw [hroot, hpu_mid]
        -- Since `Fmid.labels u = F.labels u = ∅`, `finsetSucc ∅ a.time = none`!
        have hsucc0 : finsetSucc (Fmid.labels u) a.time = none := by
          simp [Fmid, hlab_u0, finsetSucc_eq_none_iff]
        rw [hsucc0]
        cases finsetStrictSucc (auxBlock F u) a <;> rfl
      · have hpy : Fmid.forest.parent y = F.forest.parent y := by
          simp [Fmid, hforest, hyu]
        rw [hpy]
  have hupd := lm_correct_updates Fmid F' rfl hpu_mid
    (by rw [hlab_u]; exact Finset.mem_singleton_self ℓ)
    (by rw [hlab_u, Finset.erase_singleton]; exact hlab_u0)
    (fun x hx => (hlab_ne x hx).symm)
  have hU_eq : updateAffectedSet Fmid u v ℓ = updateAffectedSet F u v ℓ := by
    unfold updateAffectedSet blockPredAtTime
    rw [hmid_block u, hmid_block v]
  refine ⟨?_, fun a ha hnotU => ?_⟩
  · have hmem' : (⟨ℓ, u⟩ : AuxNode V) ∈ auxNodes F' :=
      (mem_auxNodes_iff F').mpr ⟨by rw [hforest, F.forest.verts_link]; exact hu,
        by rw [hlab_u]; simp⟩
    rw [← hmid_nodes, hupd.1, Finset.insert_erase hmem']
  · rw [hmid_sigma a ha]
    exact hupd.2 a (hmid_nodes ▸ ha) (by rwa [hU_eq])

/-- Cutting an edge `e_u = (u, v)` with singleton label `{ℓ}` removes `⟨ℓ, u⟩` from `ℱ` and
changes `auxSigma` only on surviving nodes inside `updateAffectedSet F' u v ℓ` (at most 2
surviving nodes: `pred(ℓ, ℬ_u)` and `strictPred(⟨ℓ, u⟩, ℬ_v)`). -/
theorem auxSigma_cut_eq (F F' : TemporalForest V) {u v : V} {ℓ : ℤ}
    (hp : F.forest.parent u = some v) (hlab_u : F.labels u = {ℓ})
    (hforest : F'.forest = F.forest.cut u)
    (hlab_u' : F'.labels u = ∅) (hlab_ne : ∀ x, x ≠ u → F'.labels x = F.labels x) :
    auxNodes F' = (auxNodes F).erase ⟨ℓ, u⟩ ∧
    ∀ a ∈ auxNodes F', a ∉ updateAffectedSet F' u v ℓ → auxSigma F' a = auxSigma F a := by
  have hu : u ∈ F'.forest.verts := by
    rw [hforest, F.forest.verts_cut]; exact F.forest.mem_of_parent_some hp
  have hv : v ∈ F'.forest.verts := by
    rw [hforest, F.forest.verts_cut]; exact F.forest.parent_mem hp
  have hroot' : F'.forest.parent u = none := by rw [hforest, F.forest.parent_cut]; simp
  have hdiff' : F'.forest.rootOf u ≠ F'.forest.rootOf v := by
    rw [F'.forest.rootOf_of_parent_none hroot']
    intro heq
    -- In `F'`, `u` cannot be an ancestor of `v` because `depth_F v < depth_F u` and cutting `u`
    -- never creates a path from `v` to `u`.
    have hanc : F'.forest.IsAncestor u v := heq ▸ F'.forest.isAncestor_rootOf v
    have hancF : ∀ x, F'.forest.IsAncestor u x → F.forest.IsAncestor u x := by
      intro x hx
      induction x using F'.forest.acyclic.induction with
      | h y ih =>
        by_cases hyu : y = u
        · subst y; exact F.forest.isAncestor_refl u
        · obtain ⟨p, hpy', hup'⟩ := F'.forest.parent_some_of_isProperAncestor
            (F'.forest.isProperAncestor_iff.mpr ⟨hx, Ne.symm hyu⟩)
          have hpy : F.forest.parent y = some p := by
            rw [hforest, F.forest.parent_cut] at hpy'
            simpa [hyu] using hpy'
          exact F.forest.isAncestor_trans (ih p hpy' hup') (F.forest.isAncestor_of_parent_some hpy)
    have huvF := hancF v hanc
    have h1 := F.forest.depth_le_of_isAncestor huvF
    have h2 := F.forest.depth_lt_of_parent_some hp
    omega
  have hlink_back : F.forest = F'.forest.link u v hu hv hroot' hdiff' := by
    ext x
    · rw [F'.forest.verts_link, hforest, F.forest.verts_cut]
    · rw [F'.forest.parent_link, hforest, F.forest.parent_cut]
      by_cases hxu : x = u <;> simp [hxu, hp]
  have hres := auxSigma_link_eq F' F hu hv hroot' hdiff' hlink_back hlab_u
    (fun x hx => (hlab_ne x hx).symm)
  refine ⟨?_, hres.2⟩
  have hnot_mem : (⟨ℓ, u⟩ : AuxNode V) ∉ auxNodes F' := by
    rw [mem_auxNodes_iff, hlab_u']; simp
  rw [hres.1, Finset.erase_insert hnot_mem]

end AuxForestConstruction

end Papers.arxiv_2409_18750
