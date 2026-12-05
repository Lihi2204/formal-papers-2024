module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesTorusDefs
public import Papers.arxiv_2408_02550.PredicatesLabelsLift

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Doubled Torus Fiber Analysis for `predTtori'` Satisfiability (`Section 4.4–4.6`)

Helper definitions and exact fiber-cardinality invariants for the uniform doubled-torus base
space `BaseTorus K L` associated with a periodic `K × L` tiling (`2 ≤ K`, `2 ≤ L`), establishing
all cycle-pair preconditions, label uniformity laws, and exact fiber ratios required by
`satKernel_coupling` in `PredicatesTorusLift`.

## Main declarations

- `cornerGroup`, `BaseTorus`, `ECod`, `SatIdx`, `satKU`, `satS`, `satSbar`, `satE`, `satL`,
  `satRFun`, `satRFun_lt`, `satRFun_pos_of_sat`.
- `cycle_preconds_of_fin_prod`, `baseTorus_W_laws`, `baseTorus_fibers`.

## Source correspondence

- `ci-conexptime.tex`, Sections 4.4–4.6
  (`\label{section:edges}`, lines 775–845, 1071–1087).

## Formalization Notes

- Uses the repaired vertical-seam set `inD21` / `inD21Quad`
  (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section TorusFibers

private lemma fin_two_cases_tfib (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Maps `(bx, by_) : Fin 2 × Fin 2` to its torus corner group index in `Fin 4`:
`(0,0) ↦ 0`, `(0,1) ↦ 1`, `(1,1) ↦ 2`, `(1,0) ↦ 3`. -/
def cornerGroup (bx by_ : Fin 2) : Fin 4 :=
  match bx, by_ with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 1 => 2
  | 1, 0 => 3

@[simp] lemma cornerGroup_00 : cornerGroup 0 0 = 0 := by unfold cornerGroup; rfl
@[simp] lemma cornerGroup_01 : cornerGroup 0 1 = 1 := by unfold cornerGroup; rfl
@[simp] lemma cornerGroup_11 : cornerGroup 1 1 = 2 := by unfold cornerGroup; rfl
@[simp] lemma cornerGroup_10 : cornerGroup 1 0 = 3 := by unfold cornerGroup; rfl

/-- Underlying doubled-torus base space `Fin K × Fin 2 × Fin L × Fin 2 × Fin 2`. -/
abbrev BaseTorus (K L : ℕ) : Type :=
  Fin K × Fin 2 × Fin L × Fin 2 × Fin 2

/-- Exact cardinality of `BaseTorus K L`. -/
lemma baseTorus_card (K L : ℕ) :
    Fintype.card (BaseTorus K L) = K * (2 * (L * (2 * 2))) := by
  simp only [BaseTorus, Fintype.card_prod, Fintype.card_fin]

/-- Common optional projection codomain for all edge/face constraints on `BaseTorus K L`. -/
abbrev ECod (K L : ℕ) : Type :=
  Option (Fin K) × Option (Fin K) × Option (Fin L) × Option (Fin L) × Option (Fin 2)

/-- Disjoint sum indexing every `predSatBase` constraint in `predTtori'Body D`. -/
abbrev SatIdx (D : TilingSystem) : Type :=
  Fin 4 ⊕
  ({ p : Fin (4 * D.numTiles) × Fin (4 * D.numTiles) //
    !isVertGroupPair (p.1.1 % 4) (p.2.1 % 4) = true } × Fin 4) ⊕
  ({ p : Fin (4 * D.numTiles) × Fin (4 * D.numTiles) //
    !isHorizGroupPair (p.1.1 % 4) (p.2.1 % 4) = true } × Fin 4) ⊕
  Bool ⊕
  ({ q : Fin D.numTiles × Fin D.numTiles × Fin D.numTiles × Fin D.numTiles //
    !inD11Quad D q.1 q.2.1 q.2.2.1 q.2.2.2 = true } × Bool) ⊕
  ({ q : Fin D.numTiles × Fin D.numTiles × Fin D.numTiles × Fin D.numTiles //
    !inD12Quad D q.1 q.2.1 q.2.2.1 q.2.2.2 = true } × Bool) ⊕
  ({ q : Fin D.numTiles × Fin D.numTiles × Fin D.numTiles × Fin D.numTiles //
    !inD21Quad D q.1 q.2.1 q.2.2.1 q.2.2.2 = true } × Bool)

/-- Auxiliary uniform cardinality `k_U` associated with constraint `m : SatIdx D`. -/
@[expose] def satKU {D : TilingSystem} : SatIdx D → ℕ
  | Sum.inl _ => 2
  | Sum.inr (Sum.inl _) => 3
  | Sum.inr (Sum.inr (Sum.inl _)) => 3
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 3
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 105

instance satKU_neZero {D : TilingSystem} (m : SatIdx D) : NeZero (satKU m) := by
  rcases m with _ | _ | _ | _ | _ | _ | _ <;>
    exact ⟨by dsimp only [satKU]; decide⟩

/-- Positive mask set `S` for constraint `m : SatIdx D`. -/
@[expose] def satS {D : TilingSystem} : SatIdx D → Finset (Fin (4 * D.numTiles + 1))
  | Sum.inl _ => {Fin.last (4 * D.numTiles)}
  | Sum.inr (Sum.inl (p, side)) => if side.1 < 2 then ∅ else compl2 p.1.1 p.1.2
  | Sum.inr (Sum.inr (Sum.inl (p, side))) => if side.1 < 2 then ∅ else compl2 p.1.1 p.1.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl neg))) =>
      if neg then {Fin.last (4 * D.numTiles)} else ∅
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, neg))))) =>
      if neg then compl4 (gTile q.1.1 0) (gTile q.1.2.1 1)
        (gTile q.1.2.2.1 2) (gTile q.1.2.2.2 3) else ∅
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, neg)))))) =>
      if neg then compl4 (gTile q.1.1 0) (gTile q.1.2.1 1)
        (gTile q.1.2.2.1 2) (gTile q.1.2.2.2 3) else ∅
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, neg)))))) =>
      if neg then compl4 (gTile q.1.1 0) (gTile q.1.2.1 1)
        (gTile q.1.2.2.1 2) (gTile q.1.2.2.2 3) else ∅

/-- Complement mask set `Sbar` for constraint `m : SatIdx D`. -/
@[expose] def satSbar {D : TilingSystem} : SatIdx D → Finset (Fin (4 * D.numTiles + 1))
  | Sum.inl _ => ∅
  | Sum.inr (Sum.inl (p, side)) => if side.1 < 2 then compl2 p.1.1 p.1.2 else ∅
  | Sum.inr (Sum.inr (Sum.inl (p, side))) => if side.1 < 2 then compl2 p.1.1 p.1.2 else ∅
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl neg))) =>
      if neg then ∅ else {Fin.last (4 * D.numTiles)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, neg))))) =>
      if neg then ∅ else compl4 (gTile q.1.1 0) (gTile q.1.2.1 1)
        (gTile q.1.2.2.1 2) (gTile q.1.2.2.2 3)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, neg)))))) =>
      if neg then ∅ else compl4 (gTile q.1.1 0) (gTile q.1.2.1 1)
        (gTile q.1.2.2.1 2) (gTile q.1.2.2.2 3)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, neg)))))) =>
      if neg then ∅ else compl4 (gTile q.1.1 0) (gTile q.1.2.1 1)
        (gTile q.1.2.2.1 2) (gTile q.1.2.2.2 3)

/-- Projected edge/face coordinate `E` into `ECod K L` for constraint `m : SatIdx D`. -/
@[expose] def satE {D : TilingSystem} {K L : ℕ} (X₁ X₂ : BaseTorus K L → Fin K)
    (Y₁ Y₂ : BaseTorus K L → Fin L) (Z : BaseTorus K L → Fin 2) :
    SatIdx D → BaseTorus K L → ECod K L
  | Sum.inl 0 => fun t ↦ (some (X₁ t), some (X₂ t), some (Y₁ t), none, some (Z t))
  | Sum.inl 1 => fun t ↦ (some (X₁ t), some (X₂ t), none, some (Y₂ t), some (Z t))
  | Sum.inl 2 => fun t ↦ (some (X₁ t), none, some (Y₁ t), some (Y₂ t), some (Z t))
  | Sum.inl 3 => fun t ↦ (none, some (X₂ t), some (Y₁ t), some (Y₂ t), some (Z t))
  | Sum.inr (Sum.inl (_, side)) =>
      if side.1 % 2 = 0 then fun t ↦ (some (X₁ t), some (X₂ t), some (Y₁ t), none, some (Z t))
      else fun t ↦ (some (X₁ t), some (X₂ t), none, some (Y₂ t), some (Z t))
  | Sum.inr (Sum.inr (Sum.inl (_, side))) =>
      if side.1 % 2 = 0 then fun t ↦ (some (X₁ t), none, some (Y₁ t), some (Y₂ t), some (Z t))
      else fun t ↦ (none, some (X₂ t), some (Y₁ t), some (Y₂ t), some (Z t))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) =>
      fun t ↦ (some (X₁ t), some (X₂ t), some (Y₁ t), some (Y₂ t), none)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) =>
      fun t ↦ (some (X₁ t), none, some (Y₁ t), none, some (Z t))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) =>
      fun t ↦ (some (X₁ t), none, none, some (Y₂ t), some (Z t))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) =>
      fun t ↦ (none, some (X₂ t), some (Y₁ t), none, some (Z t))

/-- Fiber size `l` (`2` on edges, `4` on faces) for constraint `m : SatIdx D`. -/
@[expose] def satL {D : TilingSystem} : SatIdx D → ℕ
  | Sum.inl _ => 2
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 4

private def satThreshold {D : TilingSystem} (m : SatIdx D) (a : ℕ) : ℕ :=
  match m with
  | Sum.inl _ => if a = 0 then 0 else 1
  | Sum.inr (Sum.inl _) => if a = 0 then 0 else 1
  | Sum.inr (Sum.inr (Sum.inl _)) => if a = 0 then 0 else 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => if a = 0 then 0 else 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
      match a with | 0 => 0 | 1 => 21 | 2 => 35 | _ => 45

private lemma satThreshold_lt {D : TilingSystem} (m : SatIdx D) (a : ℕ) :
    satThreshold m a < satKU m := by
  rcases m with _ | _ | _ | _ | _ | _ | _
  · by_cases h : a = 0 <;> simp [satThreshold, satKU, h]
  · by_cases h : a = 0 <;> simp [satThreshold, satKU, h]
  · by_cases h : a = 0 <;> simp [satThreshold, satKU, h]
  · by_cases h : a = 0 <;> simp [satThreshold, satKU, h]
  · rcases a with _ | _ | _ | a <;> simp [satThreshold, satKU]
  · rcases a with _ | _ | _ | a <;> simp [satThreshold, satKU]
  · rcases a with _ | _ | _ | a <;> simp [satThreshold, satKU]

private lemma satThreshold_pos {D : TilingSystem} (m : SatIdx D) {a : ℕ} (ha : 0 < a) :
    0 < satThreshold m a := by
  rcases m with _ | _ | _ | _ | _ | _ | _
  · simp [satThreshold, ha.ne']
  · simp [satThreshold, ha.ne']
  · simp [satThreshold, ha.ne']
  · simp [satThreshold, ha.ne']
  · rcases a with _ | _ | _ | a <;> [omega; simp [satThreshold]; simp [satThreshold];
      simp [satThreshold]]
  · rcases a with _ | _ | _ | a <;> [omega; simp [satThreshold]; simp [satThreshold];
      simp [satThreshold]]
  · rcases a with _ | _ | _ | a <;> [omega; simp [satThreshold]; simp [satThreshold];
      simp [satThreshold]]

/-- Threshold count `r(e) < satKU m` balancing the coupling kernel on fiber `e : ECod K L`. -/
def satRFun {D : TilingSystem} {K L : ℕ}
    (W : BaseTorus K L → Fin (4 * D.numTiles + 1) → Fin 2)
    (X₁ X₂ : BaseTorus K L → Fin K) (Y₁ Y₂ : BaseTorus K L → Fin L)
    (Z : BaseTorus K L → Fin 2) (m : SatIdx D) (e : ECod K L) : ℕ :=
  satThreshold m (Finset.univ.filter fun t : BaseTorus K L ↦
    satE X₁ X₂ Y₁ Y₂ Z m t = e ∧ satIndicator (W t) (satS m) (satSbar m) = true).card

lemma satRFun_lt {D : TilingSystem} {K L : ℕ}
    (W : BaseTorus K L → Fin (4 * D.numTiles + 1) → Fin 2)
    (X₁ X₂ : BaseTorus K L → Fin K) (Y₁ Y₂ : BaseTorus K L → Fin L)
    (Z : BaseTorus K L → Fin 2) (m : SatIdx D) (e : ECod K L) :
    satRFun W X₁ X₂ Y₁ Y₂ Z m e < satKU m := by
  unfold satRFun
  exact satThreshold_lt m _

lemma satRFun_pos_of_sat {D : TilingSystem} {K L : ℕ}
    (W : BaseTorus K L → Fin (4 * D.numTiles + 1) → Fin 2)
    (X₁ X₂ : BaseTorus K L → Fin K) (Y₁ Y₂ : BaseTorus K L → Fin L)
    (Z : BaseTorus K L → Fin 2) (m : SatIdx D) (t : BaseTorus K L)
    (hs : satIndicator (W t) (satS m) (satSbar m) = true) :
    0 < satRFun W X₁ X₂ Y₁ Y₂ Z m (satE X₁ X₂ Y₁ Y₂ Z m t) := by
  unfold satRFun
  refine satThreshold_pos m ?_
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hs⟩⟩

private lemma card_fib_eq_two_of_bij {T : Type*} [Fintype T] {α : Type*} [DecidableEq α]
    {E : T → α} {e : α} {t₀ t₁ : T} (hne : t₀ ≠ t₁)
    (hiff : ∀ t, E t = e ↔ t = t₀ ∨ t = t₁) :
    (Finset.univ.filter fun t : T ↦ E t = e).card = 2 := by
  classical
  have heq : (Finset.univ.filter fun t : T ↦ E t = e) = {t₀, t₁} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; exact hiff t
  rw [heq, Finset.card_pair hne]

private lemma card_fib_eq_four_of_bij {T : Type*} [Fintype T] {α : Type*} [DecidableEq α]
    {E : T → α} {e : α} {t₀ t₁ t₂ t₃ : T}
    (hd : t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₀ ≠ t₃ ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃)
    (hiff : ∀ t, E t = e ↔ t = t₀ ∨ t = t₁ ∨ t = t₂ ∨ t = t₃) :
    (Finset.univ.filter fun t : T ↦ E t = e).card = 4 := by
  classical
  have heq : (Finset.univ.filter fun t : T ↦ E t = e) = {t₀, t₁, t₂, t₃} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; exact hiff t
  rw [heq, Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1, hd.2.2.1]),
    Finset.card_insert_of_notMem (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
    Finset.card_pair hd.2.2.2.2.2]

private lemma filter_sat_card_le_one_of_pair {T : Type*} [Fintype T]
    {P : T → Prop} [DecidablePred P] {t₀ t₁ : T} (hsub : ∀ t, P t → t = t₀ ∨ t = t₁)
    (hne : ¬ (P t₀ ∧ P t₁)) :
    (Finset.univ.filter P).card ≤ 1 := by
  by_cases h0 : P t₀
  · have h1 : ¬ P t₁ := fun h ↦ hne ⟨h0, h⟩
    have heq : Finset.univ.filter P ⊆ {t₀} := fun t ht ↦ by
      rcases hsub t (Finset.mem_filter.1 ht).2 with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd (Finset.mem_filter.1 ht).2 h1
    exact (Finset.card_le_card heq).trans_eq (Finset.card_singleton t₀)
  · have heq : Finset.univ.filter P ⊆ {t₁} := fun t ht ↦ by
      rcases hsub t (Finset.mem_filter.1 ht).2 with rfl | rfl
      · exact absurd (Finset.mem_filter.1 ht).2 h0
      · exact Finset.mem_singleton_self _
    exact (Finset.card_le_card heq).trans_eq (Finset.card_singleton t₁)

private lemma filter_sat_card_four_le {T : Type*} [DecidableEq T] (a b c d : T) :
    ({a, b, c, d} : Finset T).card ≤ 4 := by
  have h1 := Finset.card_insert_le a {b, c, d}
  have h2 := Finset.card_insert_le b {c, d}
  have h3 := Finset.card_insert_le c ({d} : Finset T)
  have h4 : ({d} : Finset T).card = 1 := Finset.card_singleton d
  omega

private lemma filter_sat_card_le_three_of_quad {T : Type*} [Fintype T]
    {P : T → Prop} [DecidablePred P] {t₀ t₁ t₂ t₃ : T}
    (hsub : ∀ t, P t → t = t₀ ∨ t = t₁ ∨ t = t₂ ∨ t = t₃)
    (hne : ¬ (P t₀ ∧ P t₁ ∧ P t₂ ∧ P t₃)) :
    (Finset.univ.filter P).card ≤ 3 := by
  classical
  have hsub4 : Finset.univ.filter P ⊆ {t₀, t₁, t₂, t₃} := fun t ht ↦ by
    simpa using hsub t (Finset.mem_filter.1 ht).2
  by_contra hgt
  have hcard3 : ∀ a ∈ ({t₀, t₁, t₂, t₃} : Finset T), a ∉ Finset.univ.filter P →
      (Finset.univ.filter P).card ≤ 3 := fun a ha hna ↦ by
    have hss := Finset.subset_erase.2 ⟨hsub4, hna⟩
    have he4 := Finset.card_erase_add_one ha
    have h4 := filter_sat_card_four_le t₀ t₁ t₂ t₃
    exact (Finset.card_le_card hss).trans (by omega)
  have hall : P t₀ ∧ P t₁ ∧ P t₂ ∧ P t₃ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hn
    · exact absurd (hcard3 t₀ (by simp) (by simp [hn])) (by omega)
    · exact absurd (hcard3 t₁ (by simp) (by simp [hn])) (by omega)
    · exact absurd (hcard3 t₂ (by simp) (by simp [hn])) (by omega)
    · exact absurd (hcard3 t₃ (by simp) (by simp [hn])) (by omega)
  exact hne hall

private lemma fin_step_iff {K : ℕ} (hK : 2 ≤ K) (a b : Fin K) :
    ((a = b ∨ a + ⟨1, by omega⟩ = b) ↔
      (a = b ∨ a = ⟨(b.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩)) ∧
    ((if (0 : Fin 2) = 0 then a else a + ⟨1, by omega⟩) ≠
      (if (1 : Fin 2) = 0 then a else a + ⟨1, by omega⟩)) := by
  have hb := b.2; have ha := a.2
  have hmod : (a.1 + 1) % K = b.1 ↔ a.1 = (b.1 + K - 1) % K := by
    by_cases ha1 : a.1 + 1 < K
    · rw [Nat.mod_eq_of_lt ha1]
      by_cases hb0 : b.1 = 0
      · have h0 : (b.1 + K - 1) % K = K - 1 := by
          rw [hb0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hb0] at h0 ⊢; rw [h0]; constructor <;> intro h <;> omega
      · have hb1 : (b.1 + K - 1) % K = b.1 - 1 := by
          rw [show b.1 + K - 1 = (b.1 - 1) + K by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hb1]; constructor <;> intro h <;> omega
    · have haK : a.1 = K - 1 := by omega
      have h0 : (a.1 + 1) % K = 0 := by
        rw [haK, Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [haK] at h0 ⊢; rw [h0]
      by_cases hb0 : b.1 = 0
      · have hb1 : (b.1 + K - 1) % K = K - 1 := by
          rw [hb0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hb0] at hb1 ⊢; rw [hb1]; constructor <;> intro <;> rfl
      · have hb1 : (b.1 + K - 1) % K = b.1 - 1 := by
          rw [show b.1 + K - 1 = (b.1 - 1) + K by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hb1]; constructor <;> intro h <;> omega
  refine ⟨?_, ?_⟩
  · simp only [Fin.ext_iff, Fin.val_add]
    exact or_congr_right hmod
  · simp only [↓reduceIte, show ((1 : Fin 2) = 0) ↔ False by decide]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_add] at hv
    by_cases ha1 : a.1 + 1 < K
    · rw [Nat.mod_eq_of_lt ha1] at hv; omega
    · have haK : a.1 = K - 1 := by omega
      rw [haK, Nat.sub_add_cancel (by omega), Nat.mod_self] at hv; omega

private lemma isPeriodicTiling_horiz_pred {D : TilingSystem} {K L : ℕ} (hK : 2 ≤ K)
    {grid : Fin K → Fin L → Fin D.numTiles} (hper : IsPeriodicTiling D grid)
    (c : Fin K) (j : Fin L) :
    D.horiz (grid ⟨(c.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩ j) (grid c j) = true := by
  rw [isPeriodicTiling_def, isValidTiling_def] at hper
  by_cases hc : c.1 = 0
  · have hcp : (c.1 + K - 1) % K = K - 1 := by
      rw [hc, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (⟨(c.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = ⟨K - 1, by omega⟩ :=
      Fin.ext hcp
    have h2 : c = ⟨0, by omega⟩ := Fin.ext hc
    rw [h1, h2]
    exact hper.2.1 (by omega) j
  · have hcp : (c.1 + K - 1) % K = c.1 - 1 := by
      have := c.2; rw [show c.1 + K - 1 = (c.1 - 1) + K by omega,
        Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have hcpos : 0 < c.1 := Nat.pos_of_ne_zero hc
    have hlt : c.1 - 1 + 1 < K := by have := c.2; omega
    have hp := hper.1.1 (c.1 - 1) hlt j
    have h1 : (⟨c.1 - 1, by omega⟩ : Fin K) =
        ⟨(c.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩ := Fin.ext hcp.symm
    have h2 : (⟨c.1 - 1 + 1, hlt⟩ : Fin K) = c := Fin.ext (Nat.sub_add_cancel hcpos)
    rw [h1, h2] at hp
    exact hp

private lemma isPeriodicTiling_vert_pred {D : TilingSystem} {K L : ℕ} (hL : 2 ≤ L)
    {grid : Fin K → Fin L → Fin D.numTiles} (hper : IsPeriodicTiling D grid)
    (i : Fin K) (c : Fin L) :
    D.vert (grid i ⟨(c.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩) (grid i c) = true := by
  rw [isPeriodicTiling_def, isValidTiling_def] at hper
  by_cases hc : c.1 = 0
  · have hcp : (c.1 + L - 1) % L = L - 1 := by
      rw [hc, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (⟨(c.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
      Fin.ext hcp
    have h2 : c = ⟨0, by omega⟩ := Fin.ext hc
    rw [h1, h2]
    exact hper.2.2 i (by omega)
  · have hcp : (c.1 + L - 1) % L = c.1 - 1 := by
      have := c.2; rw [show c.1 + L - 1 = (c.1 - 1) + L by omega,
        Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have hcpos : 0 < c.1 := Nat.pos_of_ne_zero hc
    have hlt : c.1 - 1 + 1 < L := by have := c.2; omega
    have hp := hper.1.2 i (c.1 - 1) hlt
    have h1 : (⟨c.1 - 1, by omega⟩ : Fin L) =
        ⟨(c.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hcp.symm
    have h2 : (⟨c.1 - 1 + 1, hlt⟩ : Fin L) = c := Fin.ext (Nat.sub_add_cancel hcpos)
    rw [h1, h2] at hp
    exact hp

private lemma mod_sub_one_ne {K : ℕ} (hK : 2 ≤ K) (c : Fin K) :
    c.1 ≠ (c.1 + K - 1) % K := by
  have hc2 := c.2
  by_cases hc0 : c.1 = 0
  · rw [hc0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (c.1 + K - 1) % K = c.1 - 1 := by
      rw [show c.1 + K - 1 = (c.1 - 1) + K by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- Exact cycle preconditions on `Fin K × Fin 2` for `2 ≤ K` used to instantiate
`predCycs_lift`. -/
lemma cycle_preconds_of_fin_prod {K : ℕ} (hK : 2 ≤ K) :
    let _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    let Ωc := Fin K × Fin 2
    let pc : PMF Ωc := PMF.uniformFintype Ωc
    let X₁ : Ωc → Fin K := fun t ↦ t.1
    let X₂ : Ωc → Fin K := fun t ↦ if t.2 = 0 then t.1 else t.1 + ⟨1, by omega⟩
    let U : Ωc → Fin 2 := fun t ↦ t.2
    pc.map X₁ = PMF.uniformFintype (Fin K) ∧
    pc.map X₂ = PMF.uniformFintype (Fin K) ∧
    pc.map U = PMF.uniformFintype (Fin 2) ∧
    mutualInfoBits pc X₁ U = 0 ∧
    mutualInfoBits pc X₂ U = 0 ∧
    condEntropyBits pc X₁ (fun ω ↦ (X₂ ω, U ω)) = 0 ∧
    condEntropyBits pc X₂ (fun ω ↦ (X₁ ω, U ω)) = 0 ∧
    condEntropyBits pc U (fun ω ↦ (X₁ ω, X₂ ω)) = 0 := by
  intro _ Ωc pc X₁ X₂ U
  let _ : NeZero K := ⟨by omega⟩
  have hpc_eq : pc = prodPMF (PMF.uniformFintype (Fin K)) (PMF.uniformFintype (Fin 2)) :=
    (prodPMF_uniformFintype (α := Fin K) (β := Fin 2)).symm
  have hX1 : pc.map X₁ = PMF.uniformFintype (Fin K) := by
    rw [hpc_eq]; exact prodPMF_map_fst _ _
  have hU : pc.map U = PMF.uniformFintype (Fin 2) := by
    rw [hpc_eq]; exact prodPMF_map_snd _ _
  let eSwap : Ωc ≃ Ωc :=
    ⟨fun ⟨i, bx⟩ ↦ ⟨if bx = 0 then i else i + ⟨1, by omega⟩, bx⟩,
     fun ⟨c, bx⟩ ↦ ⟨if bx = 0 then c else c - ⟨1, by omega⟩, bx⟩,
     fun ⟨i, bx⟩ ↦ by fin_cases bx <;> simp [add_sub_cancel_right],
     fun ⟨c, bx⟩ ↦ by fin_cases bx <;> simp [sub_add_cancel]⟩
  have heSwap : pc.map eSwap = pc := by
    ext t; rw [PMF.map_apply, tsum_eq_single (eSwap.symm t)]
    · simp [pc, PMF.uniformFintype_apply]
    · intro t' ht'; have : t ≠ eSwap t' := fun h ↦ ht' (eSwap.symm_apply_eq.2 h).symm
      simp [this]
  have hX2 : pc.map X₂ = PMF.uniformFintype (Fin K) := by
    rw [show X₂ = X₁ ∘ eSwap from rfl, ← PMF.map_comp, heSwap, hX1]
  have hMI1 : mutualInfoBits pc X₁ U = 0 := by
    rw [hpc_eq]; exact mutualInfoBits_prodPMF_fst_snd _ _ id id
  have hMI2 : mutualInfoBits pc X₂ U = 0 := by
    rw [show X₂ = X₁ ∘ eSwap from rfl, show U = U ∘ eSwap from rfl,
      mutualInfoBits_comp_map_eq_zero heSwap X₁ U, hMI1]
  let g₁₂ : Fin K × Fin 2 → Fin K := fun p ↦ if p.2 = 0 then p.1 else p.1 - ⟨1, by omega⟩
  let g₂₁ : Fin K × Fin 2 → Fin K := fun p ↦ if p.2 = 0 then p.1 else p.1 + ⟨1, by omega⟩
  have h12U : condEntropyBits pc X₁ (fun ω ↦ (X₂ ω, U ω)) = 0 := by
    rw [condEntropyBits_eq_zero_iff_exists_fun]
    refine ⟨g₁₂, fun ⟨i, bx⟩ _ ↦ ?_⟩
    fin_cases bx <;> simp [g₁₂, X₁, X₂, U]
  have h21U : condEntropyBits pc X₂ (fun ω ↦ (X₁ ω, U ω)) = 0 := by
    rw [condEntropyBits_eq_zero_iff_exists_fun]
    refine ⟨g₂₁, fun ⟨i, bx⟩ _ ↦ ?_⟩
    fin_cases bx <;> simp [g₂₁, X₁, X₂, U]
  have hU12 : condEntropyBits pc U (fun ω ↦ (X₁ ω, X₂ ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun pc _ _).2
      ⟨fun p ↦ if p.1 = p.2 then 0 else 1, fun ⟨i, bx⟩ _ ↦ by
        fin_cases bx
        · simp [X₁, X₂, U]
        · have hne : i ≠ i + ⟨1, by omega⟩ := (fin_step_iff hK i i).2
          simp [U, X₁, X₂, hne]⟩
  exact ⟨hX1, hX2, hU, hMI1, hMI2, h12U, h21U, hU12⟩

/-- Coordinatewise `Bern(1/2)` marginals and label-vector validity for `W₀` on `BaseTorus K L`. -/
lemma baseTorus_W_laws {D : TilingSystem} {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (grid : Fin K → Fin L → Fin D.numTiles) :
    let _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    let _ : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
    let pT : PMF (BaseTorus K L) := PMF.uniformFintype (BaseTorus K L)
    let W₀ : BaseTorus K L → Fin (4 * D.numTiles + 1) → Fin 2 := fun t ↦
      labelBitVec t.2.2.2.2 (gTile (grid t.1 t.2.2.1) (cornerGroup t.2.1 t.2.2.2.1))
    (∀ c : Fin (4 * D.numTiles + 1), pT.map (fun t ↦ W₀ t c) = PMF.uniformFintype (Fin 2)) ∧
    (∀ t : BaseTorus K L, IsValidLabelBitVec (W₀ t)) := by
  intro _ _ pT W₀
  refine ⟨fun c ↦ ?_, fun t ↦ isValidLabelBitVec_labelBitVec _ _⟩
  ext b
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin]
  have hpair : ∀ lbl : Fin (4 * D.numTiles),
      (∑ z : Fin 2, if b = labelBitVec z lbl c then
        (Fintype.card (BaseTorus K L) : ℝ≥0∞)⁻¹ else 0) =
      (Fintype.card (BaseTorus K L) : ℝ≥0∞)⁻¹ := fun lbl ↦ by
    rw [Fin.sum_univ_two]
    by_cases hc : c = lbl.castSucc
    · subst hc; fin_cases b <;> simp
    · simp only [labelBitVec_def, ite_eq_right hc]
      fin_cases b <;> simp
  have hsplit : (∑ t : BaseTorus K L, if b = W₀ t c then pT t else 0) =
      ∑ x : Fin K × Fin 2 × Fin L × Fin 2, ∑ z : Fin 2,
        if b = labelBitVec z (gTile (grid x.1 x.2.2.1) (cornerGroup x.2.1 x.2.2.2)) c then
          (Fintype.card (BaseTorus K L) : ℝ≥0∞)⁻¹
        else 0 := by
    let e : (Fin K × Fin 2 × Fin L × Fin 2) × Fin 2 ≃ BaseTorus K L :=
      ⟨fun ⟨⟨i, bx, j, by_⟩, z⟩ ↦ (i, bx, j, by_, z),
       fun ⟨i, bx, j, by_, z⟩ ↦ ((i, bx, j, by_), z),
       fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp [W₀, pT, PMF.uniformFintype_apply, e]
  have hsum_const : (∑ x : Fin K × Fin 2 × Fin L × Fin 2,
      ∑ z : Fin 2,
        if b = labelBitVec z (gTile (grid x.1 x.2.2.1) (cornerGroup x.2.1 x.2.2.2)) c
        then (Fintype.card (BaseTorus K L) : ℝ≥0∞)⁻¹ else 0) =
      (Fintype.card (Fin K × Fin 2 × Fin L × Fin 2) : ℝ≥0∞) *
        (Fintype.card (BaseTorus K L) : ℝ≥0∞)⁻¹ := by
    calc ∑ x : Fin K × Fin 2 × Fin L × Fin 2, _
        = ∑ _x : Fin K × Fin 2 × Fin L × Fin 2, (Fintype.card (BaseTorus K L) : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun x _ ↦ hpair _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlhs : (∑ t : BaseTorus K L, if b = W₀ t c then pT t else 0) =
      (Fintype.card (Fin K × Fin 2 × Fin L × Fin 2) : ℝ≥0∞) *
        (Fintype.card (BaseTorus K L) : ℝ≥0∞)⁻¹ := hsplit.trans hsum_const
  trans (Fintype.card (Fin K × Fin 2 × Fin L × Fin 2) : ℝ≥0∞) *
      (Fintype.card (BaseTorus K L) : ℝ≥0∞)⁻¹
  · convert hlhs
  rw [show Fintype.card (BaseTorus K L) =
      Fintype.card (Fin K × Fin 2 × Fin L × Fin 2) * 2 by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring]
  have hpos1 : (Fintype.card (Fin K × Fin 2 × Fin L × Fin 2) : ℝ≥0∞) ≠ 0 := by
    simp only [Fintype.card_prod, Fintype.card_fin, ne_eq, Nat.cast_eq_zero]
    exact Nat.mul_ne_zero (by omega)
      (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (by omega) (by decide)))
  push_cast
  rw [ENNReal.mul_inv (Or.inl hpos1) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel hpos1 (ENNReal.natCast_ne_top _), one_mul]

private lemma edge_fiber_by_pair {K L : ℕ} (hK : 2 ≤ K) (t₀ t : BaseTorus K L) :
    (t.1 = t₀.1 ∧
      (if t.2.1 = 0 then t.1 else t.1 + ⟨1, by omega⟩) =
        (if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩) ∧
      t.2.2.1 = t₀.2.2.1 ∧ t.2.2.2.2 = t₀.2.2.2.2) ↔
    t = (t₀.1, t₀.2.1, t₀.2.2.1, 0, t₀.2.2.2.2) ∨
      t = (t₀.1, t₀.2.1, t₀.2.2.1, 1, t₀.2.2.2.2) := by
  rcases t with ⟨i, bx, j, by_, z⟩
  constructor
  · rintro ⟨rfl, hbx, rfl, rfl⟩
    have hbx' : bx = t₀.2.1 := by
      rcases fin_two_cases_tfib bx with rfl | rfl <;>
        rcases fin_two_cases_tfib t₀.2.1 with h0 | h1
      · exact h0.symm
      · rw [h1] at hbx; exact absurd hbx (fin_step_iff hK t₀.1 t₀.1).2
      · rw [h0] at hbx; exact absurd hbx.symm (fin_step_iff hK t₀.1 t₀.1).2
      · exact h1.symm
    subst hbx'
    rcases fin_two_cases_tfib by_ with rfl | rfl <;> simp
  · rintro (h | h) <;> cases h <;> simp

private lemma edge_fiber_bx_pair {K L : ℕ} (hL : 2 ≤ L) (t₀ t : BaseTorus K L) :
    (t.1 = t₀.1 ∧ t.2.2.1 = t₀.2.2.1 ∧
      (if t.2.2.2.1 = 0 then t.2.2.1 else t.2.2.1 + ⟨1, by omega⟩) =
        (if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩) ∧
      t.2.2.2.2 = t₀.2.2.2.2) ↔
    t = (t₀.1, 0, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2) ∨
      t = (t₀.1, 1, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2) := by
  rcases t with ⟨i, bx, j, by_, z⟩
  constructor
  · rintro ⟨rfl, rfl, hby, rfl⟩
    have hby' : by_ = t₀.2.2.2.1 := by
      rcases fin_two_cases_tfib by_ with rfl | rfl <;>
        rcases fin_two_cases_tfib t₀.2.2.2.1 with h0 | h1
      · exact h0.symm
      · rw [h1] at hby; exact absurd hby (fin_step_iff hL t₀.2.2.1 t₀.2.2.1).2
      · rw [h0] at hby; exact absurd hby.symm (fin_step_iff hL t₀.2.2.1 t₀.2.2.1).2
      · exact h1.symm
    subst hby'
    rcases fin_two_cases_tfib bx with rfl | rfl <;> simp
  · rintro (h | h) <;> cases h <;> simp

private lemma edge_fiber_y_pred_pair {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (t₀ t : BaseTorus K L) :
    let c := if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩
    let c' : Fin L := ⟨(c.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    (t.1 = t₀.1 ∧
      (if t.2.1 = 0 then t.1 else t.1 + ⟨1, by omega⟩) =
        (if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩) ∧
      (if t.2.2.2.1 = 0 then t.2.2.1 else t.2.2.1 + ⟨1, by omega⟩) = c ∧
      t.2.2.2.2 = t₀.2.2.2.2) ↔
    t = (t₀.1, t₀.2.1, c, 0, t₀.2.2.2.2) ∨ t = (t₀.1, t₀.2.1, c', 1, t₀.2.2.2.2) := by
  intro c c'
  rcases t with ⟨i, bx, j, by_, z⟩
  constructor
  · rintro ⟨rfl, hbx, hy, rfl⟩
    have hbx' : bx = t₀.2.1 := by
      rcases fin_two_cases_tfib bx with rfl | rfl <;>
        rcases fin_two_cases_tfib t₀.2.1 with h0 | h1
      · exact h0.symm
      · rw [h1] at hbx; exact absurd hbx (fin_step_iff hK t₀.1 t₀.1).2
      · rw [h0] at hbx; exact absurd hbx.symm (fin_step_iff hK t₀.1 t₀.1).2
      · exact h1.symm
    subst hbx'
    rcases fin_two_cases_tfib by_ with rfl | rfl
    · simp only [↓reduceIte] at hy; left; simp [hy]
    · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false] at hy
      have hpred := ((fin_step_iff hL j c).1.1 (Or.inr hy)).resolve_left <| by
        intro h; rw [h] at hy; exact (fin_step_iff hL c c).2 hy.symm
      right; simp [hpred, c']
  · rintro (h | h) <;> cases h
    · simp
    · refine ⟨rfl, rfl, ?_, rfl⟩
      simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false]
      have := (fin_step_iff hL c' c).1.2 (Or.inr rfl)
      rcases this with hc | hc
      · exact absurd (congrArg Fin.val hc.symm) (mod_sub_one_ne hL c)
      · exact hc

private lemma edge_fiber_x_pred_pair {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (t₀ t : BaseTorus K L) :
    let c := if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩
    let c' : Fin K := ⟨(c.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩
    ((if t.2.1 = 0 then t.1 else t.1 + ⟨1, by omega⟩) = c ∧ t.2.2.1 = t₀.2.2.1 ∧
      (if t.2.2.2.1 = 0 then t.2.2.1 else t.2.2.1 + ⟨1, by omega⟩) =
        (if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩) ∧
      t.2.2.2.2 = t₀.2.2.2.2) ↔
    t = (c, 0, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2) ∨
      t = (c', 1, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2) := by
  intro c c'
  rcases t with ⟨i, bx, j, by_, z⟩
  constructor
  · rintro ⟨hx, rfl, hby, rfl⟩
    have hby' : by_ = t₀.2.2.2.1 := by
      rcases fin_two_cases_tfib by_ with rfl | rfl <;>
        rcases fin_two_cases_tfib t₀.2.2.2.1 with h0 | h1
      · exact h0.symm
      · rw [h1] at hby; exact absurd hby (fin_step_iff hL t₀.2.2.1 t₀.2.2.1).2
      · rw [h0] at hby; exact absurd hby.symm (fin_step_iff hL t₀.2.2.1 t₀.2.2.1).2
      · exact h1.symm
    subst hby'
    rcases fin_two_cases_tfib bx with rfl | rfl
    · simp only [↓reduceIte] at hx; left; simp [hx]
    · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false] at hx
      have hpred := ((fin_step_iff hK i c).1.1 (Or.inr hx)).resolve_left <| by
        intro h; rw [h] at hx; exact (fin_step_iff hK c c).2 hx.symm
      right; simp [hpred, c']
  · rintro (h | h) <;> cases h
    · simp
    · refine ⟨?_, rfl, rfl, rfl⟩
      simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false]
      have := (fin_step_iff hK c' c).1.2 (Or.inr rfl)
      rcases this with hc | hc
      · exact absurd (congrArg Fin.val hc.symm) (mod_sub_one_ne hK c)
      · exact hc

private lemma labelBitVec_eq_mod4_tile {D : TilingSystem} {z : Fin 2} {t : Fin D.numTiles}
    {g : Fin 4} {q₀ q₁ q₂ q₃ : Fin D.numTiles}
    (hsat : satIndicator (labelBitVec z (gTile t g)) ∅
        (compl4 (gTile q₀ 0) (gTile q₁ 1) (gTile q₂ 2) (gTile q₃ 3)) = true ∨
      satIndicator (labelBitVec z (gTile t g))
        (compl4 (gTile q₀ 0) (gTile q₁ 1) (gTile q₂ 2) (gTile q₃ 3)) ∅ = true) :
    t = match g with | 0 => q₀ | 1 => q₁ | 2 => q₂ | 3 => q₃ := by
  have hmem : gTile t g = gTile q₀ 0 ∨ gTile t g = gTile q₁ 1 ∨
      gTile t g = gTile q₂ 2 ∨ gTile t g = gTile q₃ 3 := by
    rcases hsat with h | h
    · exact ((satIndicator_compl4_pos_iff _ _ _ _ _ _).1 h).2
    · exact ((satIndicator_compl4_neg_iff _ _ _ _ _ _).1 h).2
  rcases hmem with h | h | h | h <;>
    · have hv := congrArg (fun a : Fin (4 * D.numTiles) ↦ a.1) h
      have hm4 := congrArg (· % 4) hv
      simp only [gTile_mod] at hm4
      have hd4 := congrArg (· / 4) hv
      simp only [gTile_div] at hd4
      fin_cases g <;> simp at hm4; exact Fin.ext hd4

private lemma not_both_compl2_of_not_group_pair {k : ℕ}
    (z₁ z₂ : Fin 2) (lbl₁ lbl₂ j₁ j₂ : Fin k)
    (hp : ¬ ((lbl₁.1 % 4 = j₁.1 % 4 ∧ lbl₂.1 % 4 = j₂.1 % 4) ∨
      (lbl₁.1 % 4 = j₂.1 % 4 ∧ lbl₂.1 % 4 = j₁.1 % 4)))
    (hne : lbl₁.1 % 4 ≠ lbl₂.1 % 4)
    (neg : Bool) :
    ¬ ((if neg then satIndicator (labelBitVec z₁ lbl₁) (compl2 j₁ j₂) ∅
        else satIndicator (labelBitVec z₁ lbl₁) ∅ (compl2 j₁ j₂)) = true ∧
       (if neg then satIndicator (labelBitVec z₂ lbl₂) (compl2 j₁ j₂) ∅
        else satIndicator (labelBitVec z₂ lbl₂) ∅ (compl2 j₁ j₂)) = true) := by
  rintro ⟨h1, h2⟩
  have hmem1 : lbl₁ = j₁ ∨ lbl₁ = j₂ := by
    cases neg
    · exact ((satIndicator_compl2_pos_iff _ _ _ _).1 h1).2
    · exact ((satIndicator_compl2_neg_iff _ _ _ _).1 h1).2
  have hmem2 : lbl₂ = j₁ ∨ lbl₂ = j₂ := by
    cases neg
    · exact ((satIndicator_compl2_pos_iff _ _ _ _).1 h2).2
    · exact ((satIndicator_compl2_neg_iff _ _ _ _).1 h2).2
  rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
  · exact hne rfl
  · exact hp (Or.inl ⟨rfl, rfl⟩)
  · exact hp (Or.inr ⟨rfl, rfl⟩)
  · exact hne rfl

private lemma satRFun_eq_of_satKU_three {D : TilingSystem} {K L : ℕ}
    (W : BaseTorus K L → Fin (4 * D.numTiles + 1) → Fin 2)
    (X₁ X₂ : BaseTorus K L → Fin K) (Y₁ Y₂ : BaseTorus K L → Fin L)
    (Z : BaseTorus K L → Fin 2) {m : SatIdx D} (hku : satKU m = 3) (e : ECod K L) :
    satRFun W X₁ X₂ Y₁ Y₂ Z m e =
      if (Finset.univ.filter fun t : BaseTorus K L ↦
          satE X₁ X₂ Y₁ Y₂ Z m t = e ∧ satIndicator (W t) (satS m) (satSbar m) = true).card = 0
      then 0 else 1 := by
  unfold satRFun satThreshold
  rcases m with _ | _ | _ | _ | _ | _ | _ <;>
    first | exact False.elim (by simp only [satKU] at hku; omega) | rfl

private lemma satRFun_eq_of_satKU_105 {D : TilingSystem} {K L : ℕ}
    (W : BaseTorus K L → Fin (4 * D.numTiles + 1) → Fin 2)
    (X₁ X₂ : BaseTorus K L → Fin K) (Y₁ Y₂ : BaseTorus K L → Fin L)
    (Z : BaseTorus K L → Fin 2) {m : SatIdx D} (hku : satKU m = 105) (e : ECod K L) :
    satRFun W X₁ X₂ Y₁ Y₂ Z m e =
      match (Finset.univ.filter fun t : BaseTorus K L ↦
          satE X₁ X₂ Y₁ Y₂ Z m t = e ∧ satIndicator (W t) (satS m) (satSbar m) = true).card with
        | 0 => 0 | 1 => 21 | 2 => 35 | _ => 45 := by
  unfold satRFun satThreshold
  rcases m with _ | _ | _ | _ | _ | _ | _ <;>
    first | exact False.elim (by simp only [satKU] at hku; omega) | rfl

/-- Exact fiber-size and kernel-balance verification for every constraint `m : SatIdx D` and
fiber value `e : ECod K L` on the periodic tiling `grid`. -/
lemma baseTorus_fibers {D : TilingSystem} {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (grid : Fin K → Fin L → Fin D.numTiles) (hper : IsPeriodicTiling D grid) :
    let X₁₀ : BaseTorus K L → Fin K := fun t ↦ t.1
    let X₂₀ : BaseTorus K L → Fin K := fun t ↦ if t.2.1 = 0 then t.1 else t.1 + ⟨1, by omega⟩
    let Y₁₀ : BaseTorus K L → Fin L := fun t ↦ t.2.2.1
    let Y₂₀ : BaseTorus K L → Fin L :=
      fun t ↦ if t.2.2.2.1 = 0 then t.2.2.1 else t.2.2.1 + ⟨1, by omega⟩
    let Z₀ : BaseTorus K L → Fin 2 := fun t ↦ t.2.2.2.2
    let W₀ : BaseTorus K L → Fin (4 * D.numTiles + 1) → Fin 2 := fun t ↦
      labelBitVec t.2.2.2.2 (gTile (grid t.1 t.2.2.1) (cornerGroup t.2.1 t.2.2.2.1))
    ∀ (m : SatIdx D) (e : ECod K L),
      (Finset.univ.filter fun t : BaseTorus K L ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m t = e).card = 0 ∨
      ((Finset.univ.filter fun t : BaseTorus K L ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m t = e).card =
          satL m ∧
       (Finset.univ.filter fun t : BaseTorus K L ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m t = e ∧
          satIndicator (W₀ t) (satS m) (satSbar m) = true).card * satKU m =
         satRFun W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m e *
          (satL m + (Finset.univ.filter fun t : BaseTorus K L ↦
            satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m t = e ∧
            satIndicator (W₀ t) (satS m) (satSbar m) = true).card)) := by
  intro X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ W₀ m e
  by_cases hne : ∃ t₀ : BaseTorus K L, satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m t₀ = e
  swap
  · left
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ ht ↦ hne ⟨t, ht⟩)
  obtain ⟨t₀, rfl⟩ := hne
  right
  have hPairSign : ∀ (k0 : Fin 4) (t₁ t₂ : BaseTorus K L), t₁ ≠ t₂ →
      (∀ t, satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t₀ ↔ t = t₁ ∨ t = t₂) →
      t₁.2.2.2.2 = t₂.2.2.2.2 →
      (Finset.univ.filter fun t ↦
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t =
            satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t₀).card =
          satL (Sum.inl k0 : SatIdx D) ∧
        (Finset.univ.filter fun t ↦
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t =
            satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t₀ ∧
          satIndicator (W₀ t) (satS (Sum.inl k0 : SatIdx D))
            (satSbar (Sum.inl k0 : SatIdx D)) = true).card *
          satKU (Sum.inl k0 : SatIdx D) =
        satRFun W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D)
          (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t₀) *
        (satL (Sum.inl k0 : SatIdx D) + (Finset.univ.filter fun t ↦
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t =
            satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t₀ ∧
          satIndicator (W₀ t) (satS (Sum.inl k0 : SatIdx D))
            (satSbar (Sum.inl k0 : SatIdx D)) = true).card) := by
    intro k0 t₁ t₂ hne hiff hz
    refine ⟨card_fib_eq_two_of_bij hne hiff, ?_⟩
    by_cases h1 : t₁.2.2.2.2 = 1
    · have h2 : t₂.2.2.2.2 = 1 := hz.symm.trans h1
      have hfilt : (Finset.univ.filter fun t ↦
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t =
            satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t₀ ∧
          satIndicator (W₀ t) (satS (Sum.inl k0 : SatIdx D))
            (satSbar (Sum.inl k0 : SatIdx D)) = true) = {t₁, t₂} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hiff t]
        constructor
        · intro h; exact h.1
        · rintro (rfl | rfl)
          · refine ⟨Or.inl rfl, ?_⟩
            dsimp only [W₀, satS, satSbar]; rw [h1, satIndicator_last_pos_iff]
          · refine ⟨Or.inr rfl, ?_⟩
            dsimp only [W₀, satS, satSbar]; rw [h2, satIndicator_last_pos_iff]
      dsimp only [satL, satKU, satRFun, satThreshold]
      rw [hfilt, Finset.card_pair hne]
      norm_num
    · have h0 : t₁.2.2.2.2 = 0 := (fin_two_cases_tfib _).resolve_right h1
      have h0' : t₂.2.2.2.2 = 0 := hz.symm.trans h0
      have hfilt : (Finset.univ.filter fun t ↦
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t =
            satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inl k0 : SatIdx D) t₀ ∧
          satIndicator (W₀ t) (satS (Sum.inl k0 : SatIdx D))
            (satSbar (Sum.inl k0 : SatIdx D)) = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro t _ ⟨ht, hs⟩
        have htz : t.2.2.2.2 = 0 := by
          rcases (hiff t).1 ht with rfl | rfl <;> assumption
        dsimp only [W₀, satS, satSbar] at hs; rw [htz, satIndicator_last_pos_iff] at hs; cases hs
      dsimp only [satL, satKU, satRFun, satThreshold]
      rw [hfilt, Finset.card_empty]
      norm_num
  have hPairCompl2 : ∀ {m' : SatIdx D} {t₁ t₂ : BaseTorus K L}
      (p₁ p₂ : Fin (4 * D.numTiles)) (neg : Bool),
      t₁ ≠ t₂ → satKU m' = 3 → satL m' = 2 →
      satS m' = (if neg then compl2 p₁ p₂ else ∅) →
      satSbar m' = (if neg then ∅ else compl2 p₁ p₂) →
      (∀ t, satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t = satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ↔
        t = t₁ ∨ t = t₂) →
      ¬ ((t₁.2.1 = t₂.2.1 ∧ t₁.2.2.2.1 = t₂.2.2.2.1) ∨
        (cornerGroup t₁.2.1 t₁.2.2.2.1).1 = (cornerGroup t₂.2.1 t₂.2.2.2.1).1) →
      ¬ (((cornerGroup t₁.2.1 t₁.2.2.2.1).1 = p₁.1 % 4 ∧
          (cornerGroup t₂.2.1 t₂.2.2.2.1).1 = p₂.1 % 4) ∨
        ((cornerGroup t₁.2.1 t₁.2.2.2.1).1 = p₂.1 % 4 ∧
          (cornerGroup t₂.2.1 t₂.2.2.2.1).1 = p₁.1 % 4)) →
      (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀).card = satL m' ∧
      (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
          satIndicator (W₀ t) (satS m') (satSbar m') = true).card * satKU m' =
        satRFun W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀) *
        (satL m' + (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
          satIndicator (W₀ t) (satS m') (satSbar m') = true).card) := by
    intro m' t₁ t₂ p₁ p₂ neg hne hku hl hs hsb hiff hcg_ne hgp
    refine ⟨(card_fib_eq_two_of_bij hne hiff).trans hl.symm, ?_⟩
    have hle1 : (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
        satIndicator (W₀ t) (satS m') (satSbar m') = true).card ≤ 1 := by
      refine filter_sat_card_le_one_of_pair (fun t ht ↦ (hiff t).1 ht.1) ?_
      rintro ⟨h1, h2⟩
      have hs1 : (if neg then satIndicator (W₀ t₁) (compl2 p₁ p₂) ∅
          else satIndicator (W₀ t₁) ∅ (compl2 p₁ p₂)) = true := by
        cases neg <;> simpa [hs, hsb, W₀] using h1.2
      have hs2 : (if neg then satIndicator (W₀ t₂) (compl2 p₁ p₂) ∅
          else satIndicator (W₀ t₂) ∅ (compl2 p₁ p₂)) = true := by
        cases neg <;> simpa [hs, hsb, W₀] using h2.2
      refine not_both_compl2_of_not_group_pair t₁.2.2.2.2 t₂.2.2.2.2
        (gTile (grid t₁.1 t₁.2.2.1) (cornerGroup t₁.2.1 t₁.2.2.2.1))
        (gTile (grid t₂.1 t₂.2.2.1) (cornerGroup t₂.2.1 t₂.2.2.2.1)) p₁ p₂
        ?_ ?_ neg ⟨hs1, hs2⟩
      · simp only [gTile_mod]; exact hgp
      · simp only [gTile_mod]; exact fun h ↦ hcg_ne (Or.inr h)
    have hthr := satRFun_eq_of_satKU_three W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ hku
      (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀)
    rw [hthr, hku, hl]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
    · rw [h0]; simp
    · rw [h1]; decide
  have hQuadFace : ∀ {m' : SatIdx D} (q₀ q₁ q₂ q₃ : Fin D.numTiles) (neg : Bool)
      {t₀₀ t₀₁ t₁₁ t₁₀ : BaseTorus K L},
      (t₀₀ ≠ t₀₁ ∧ t₀₀ ≠ t₁₁ ∧ t₀₀ ≠ t₁₀ ∧ t₀₁ ≠ t₁₁ ∧ t₀₁ ≠ t₁₀ ∧ t₁₁ ≠ t₁₀) →
      satKU m' = 105 → satL m' = 4 →
      satS m' = (if neg then compl4 (gTile q₀ 0) (gTile q₁ 1) (gTile q₂ 2) (gTile q₃ 3) else ∅) →
      satSbar m' =
        (if neg then ∅ else compl4 (gTile q₀ 0) (gTile q₁ 1) (gTile q₂ 2) (gTile q₃ 3)) →
      (∀ t, satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t = satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ↔
        t = t₀₀ ∨ t = t₀₁ ∨ t = t₁₁ ∨ t = t₁₀) →
      cornerGroup t₀₀.2.1 t₀₀.2.2.2.1 = 0 → cornerGroup t₀₁.2.1 t₀₁.2.2.2.1 = 1 →
      cornerGroup t₁₁.2.1 t₁₁.2.2.2.1 = 2 → cornerGroup t₁₀.2.1 t₁₀.2.2.2.1 = 3 →
      ¬ (grid t₀₀.1 t₀₀.2.2.1 = q₀ ∧ grid t₀₁.1 t₀₁.2.2.1 = q₁ ∧
         grid t₁₁.1 t₁₁.2.2.1 = q₂ ∧ grid t₁₀.1 t₁₀.2.2.1 = q₃) →
      (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀).card = satL m' ∧
      (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
          satIndicator (W₀ t) (satS m') (satSbar m') = true).card * satKU m' =
        satRFun W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀) *
        (satL m' + (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
          satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
          satIndicator (W₀ t) (satS m') (satSbar m') = true).card) := by
    intro m' q₀ q₁ q₂ q₃ neg t₀₀ t₀₁ t₁₁ t₁₀ hd hku hl hs hsb hiff hc0 hc1 hc2 hc3 hbad
    refine ⟨(card_fib_eq_four_of_bij hd hiff).trans hl.symm, ?_⟩
    have hsat_tile : ∀ {t : BaseTorus K L} {g : Fin 4},
        cornerGroup t.2.1 t.2.2.2.1 = g →
        satIndicator (W₀ t) (satS m') (satSbar m') = true →
        grid t.1 t.2.2.1 = match g with | 0 => q₀ | 1 => q₁ | 2 => q₂ | 3 => q₃ := by
      intro t g hg hst
      have hres := labelBitVec_eq_mod4_tile (z := t.2.2.2.2) (t := grid t.1 t.2.2.1) (g := g)
        (q₀ := q₀) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) <| by
          cases neg
          · left; simpa [hs, hsb, W₀, hg] using hst
          · right; simpa [hs, hsb, W₀, hg] using hst
      fin_cases g <;> exact hres
    have hle3 : (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
        satIndicator (W₀ t) (satS m') (satSbar m') = true).card ≤ 3 := by
      refine filter_sat_card_le_three_of_quad (fun t ht ↦ (hiff t).1 ht.1) ?_
      rintro ⟨h0, h1, h2, h3⟩
      exact hbad ⟨hsat_tile hc0 h0.2, hsat_tile hc1 h1.2, hsat_tile hc2 h2.2, hsat_tile hc3 h3.2⟩
    have hthr := satRFun_eq_of_satKU_105 W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ hku
      (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀)
    rw [hthr, hku, hl]
    rcases show (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
        satIndicator (W₀ t) (satS m') (satSbar m') = true).card = 0 ∨
        (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
        satIndicator (W₀ t) (satS m') (satSbar m') = true).card = 1 ∨
        (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
        satIndicator (W₀ t) (satS m') (satSbar m') = true).card = 2 ∨
        (Finset.univ.filter fun t ↦ satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m' t₀ ∧
        satIndicator (W₀ t) (satS m') (satSbar m') = true).card = 3 by omega with
        h0 | h1 | h2 | h3
    · rw [h0]; simp
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  rcases m with k0 | ⟨⟨⟨p₁, p₂⟩, hp⟩, side⟩ | ⟨⟨⟨p₁, p₂⟩, hp⟩, side⟩ | neg |
      ⟨⟨⟨q₀, q₁, q₂, q₃⟩, hq⟩, neg⟩ | ⟨⟨⟨q₀, q₁, q₂, q₃⟩, hq⟩, neg⟩ |
      ⟨⟨⟨q₀, q₁, q₂, q₃⟩, hq⟩, neg⟩
  · fin_cases k0
    · exact hPairSign 0 (t₀.1, t₀.2.1, t₀.2.2.1, 0, t₀.2.2.2.2)
        (t₀.1, t₀.2.1, t₀.2.2.1, 1, t₀.2.2.2.2) (by simp)
        (fun t ↦ by
          simpa [satE, X₁₀, X₂₀, Y₁₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_by_pair hK t₀ t) rfl
    · let c := if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩
      let c' : Fin L := ⟨(c.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
      exact hPairSign 1 (t₀.1, t₀.2.1, c, 0, t₀.2.2.2.2)
        (t₀.1, t₀.2.1, c', 1, t₀.2.2.2.2) (by simp)
        (fun t ↦ by
          simpa [satE, X₁₀, X₂₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_y_pred_pair hK hL t₀ t) rfl
    · exact hPairSign 2 (t₀.1, 0, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2)
        (t₀.1, 1, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2) (by simp)
        (fun t ↦ by
          simpa [satE, X₁₀, Y₁₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_bx_pair hL t₀ t) rfl
    · let c := if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩
      let c' : Fin K := ⟨(c.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩
      exact hPairSign 3 (c, 0, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2)
        (c', 1, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2) (by simp)
        (fun t ↦ by
          simpa [satE, X₂₀, Y₁₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_x_pred_pair hK hL t₀ t) rfl
  · rw [Bool.not_eq_true', decide_eq_false_iff_not, isVertGroupPair_def, decide_eq_true_eq] at hp
    dsimp only at hp
    have hcg_vert : ∀ bx : Fin 2,
        ¬ ((bx = bx ∧ (0 : Fin 2) = 1) ∨
          (cornerGroup bx 0).1 = (cornerGroup bx 1).1) ∧
        ¬ (((cornerGroup bx 0).1 = p₁.1 % 4 ∧ (cornerGroup bx 1).1 = p₂.1 % 4) ∨
          ((cornerGroup bx 0).1 = p₂.1 % 4 ∧ (cornerGroup bx 1).1 = p₁.1 % 4)) := fun bx ↦ by
      rcases fin_two_cases_tfib bx with rfl | rfl
      · refine ⟨by decide, fun h ↦ hp ?_⟩
        simp only [cornerGroup_00, cornerGroup_01] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)
      · refine ⟨by decide, fun h ↦ hp ?_⟩
        simp only [cornerGroup_10, cornerGroup_11] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h2.symm, h1.symm⟩))
    fin_cases side
    · exact hPairCompl2 (t₁ := (t₀.1, t₀.2.1, t₀.2.2.1, 0, t₀.2.2.2.2))
        (t₂ := (t₀.1, t₀.2.1, t₀.2.2.1, 1, t₀.2.2.2.2)) p₁ p₂ false (by simp) rfl rfl rfl rfl
        (fun t ↦ by
          simpa [satE, X₁₀, X₂₀, Y₁₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_by_pair hK t₀ t) (hcg_vert t₀.2.1).1 (hcg_vert t₀.2.1).2
    · let c := if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩
      let c' : Fin L := ⟨(c.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
      exact hPairCompl2 (t₁ := (t₀.1, t₀.2.1, c, 0, t₀.2.2.2.2))
        (t₂ := (t₀.1, t₀.2.1, c', 1, t₀.2.2.2.2)) p₁ p₂ false (by simp) rfl rfl rfl rfl
        (fun t ↦ by
          simpa [satE, X₁₀, X₂₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_y_pred_pair hK hL t₀ t) (hcg_vert t₀.2.1).1 (hcg_vert t₀.2.1).2
    · exact hPairCompl2 (t₁ := (t₀.1, t₀.2.1, t₀.2.2.1, 0, t₀.2.2.2.2))
        (t₂ := (t₀.1, t₀.2.1, t₀.2.2.1, 1, t₀.2.2.2.2)) p₁ p₂ true (by simp) rfl rfl rfl rfl
        (fun t ↦ by
          simpa [satE, X₁₀, X₂₀, Y₁₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_by_pair hK t₀ t) (hcg_vert t₀.2.1).1 (hcg_vert t₀.2.1).2
    · let c := if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩
      let c' : Fin L := ⟨(c.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
      exact hPairCompl2 (t₁ := (t₀.1, t₀.2.1, c, 0, t₀.2.2.2.2))
        (t₂ := (t₀.1, t₀.2.1, c', 1, t₀.2.2.2.2)) p₁ p₂ true (by simp) rfl rfl rfl rfl
        (fun t ↦ by
          simpa [satE, X₁₀, X₂₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_y_pred_pair hK hL t₀ t) (hcg_vert t₀.2.1).1 (hcg_vert t₀.2.1).2
  · rw [Bool.not_eq_true', decide_eq_false_iff_not, isHorizGroupPair_def, decide_eq_true_eq] at hp
    dsimp only at hp
    have hcg_horiz : ∀ by_ : Fin 2,
        ¬ (((0 : Fin 2) = 1 ∧ by_ = by_) ∨
          (cornerGroup 0 by_).1 = (cornerGroup 1 by_).1) ∧
        ¬ (((cornerGroup 0 by_).1 = p₁.1 % 4 ∧ (cornerGroup 1 by_).1 = p₂.1 % 4) ∨
          ((cornerGroup 0 by_).1 = p₂.1 % 4 ∧ (cornerGroup 1 by_).1 = p₁.1 % 4)) := fun by_ ↦ by
      rcases fin_two_cases_tfib by_ with rfl | rfl
      · refine ⟨by decide, fun h ↦ hp ?_⟩
        simp only [cornerGroup_00, cornerGroup_10] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2.symm, h1.symm⟩))
      · refine ⟨by decide, fun h ↦ hp ?_⟩
        simp only [cornerGroup_01, cornerGroup_11] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)
    fin_cases side
    · exact hPairCompl2 (t₁ := (t₀.1, 0, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2))
        (t₂ := (t₀.1, 1, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2)) p₁ p₂ false (by simp) rfl rfl rfl rfl
        (fun t ↦ by
          simpa [satE, X₁₀, Y₁₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_bx_pair hL t₀ t) (hcg_horiz t₀.2.2.2.1).1 (hcg_horiz t₀.2.2.2.1).2
    · let c := if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩
      let c' : Fin K := ⟨(c.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩
      exact hPairCompl2 (t₁ := (c, 0, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2))
        (t₂ := (c', 1, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2)) p₁ p₂ false (by simp) rfl rfl rfl rfl
        (fun t ↦ by
          simpa [satE, X₂₀, Y₁₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_x_pred_pair hK hL t₀ t) (hcg_horiz t₀.2.2.2.1).1 (hcg_horiz t₀.2.2.2.1).2
    · exact hPairCompl2 (t₁ := (t₀.1, 0, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2))
        (t₂ := (t₀.1, 1, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2)) p₁ p₂ true (by simp) rfl rfl rfl rfl
        (fun t ↦ by
          simpa [satE, X₁₀, Y₁₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_bx_pair hL t₀ t) (hcg_horiz t₀.2.2.2.1).1 (hcg_horiz t₀.2.2.2.1).2
    · let c := if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩
      let c' : Fin K := ⟨(c.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩
      exact hPairCompl2 (t₁ := (c, 0, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2))
        (t₂ := (c', 1, t₀.2.2.1, t₀.2.2.2.1, t₀.2.2.2.2)) p₁ p₂ true (by simp) rfl rfl rfl rfl
        (fun t ↦ by
          simpa [satE, X₂₀, Y₁₀, Y₂₀, Z₀, Prod.ext_iff, and_assoc] using
            edge_fiber_x_pred_pair hK hL t₀ t) (hcg_horiz t₀.2.2.2.1).1 (hcg_horiz t₀.2.2.2.1).2
  · let tZ0 : BaseTorus K L := (t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2.1, 0)
    let tZ1 : BaseTorus K L := (t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2.1, 1)
    let mZ : SatIdx D := Sum.inr (Sum.inr (Sum.inr (Sum.inl neg)))
    have hiffZ : ∀ t, satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ mZ t = satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ mZ t₀ ↔
        t = tZ0 ∨ t = tZ1 := by
      intro t
      constructor
      · rcases t with ⟨i, bx, j, by_, z⟩
        intro h
        have hi : i = t₀.1 := Option.some.inj (congrArg Prod.fst h)
        have hbx' : (if bx = 0 then i else i + ⟨1, by omega⟩) =
            (if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩) :=
          Option.some.inj (congrArg (fun x ↦ x.2.1) h)
        have hj : j = t₀.2.2.1 := Option.some.inj (congrArg (fun x ↦ x.2.2.1) h)
        have hby' : (if by_ = 0 then j else j + ⟨1, by omega⟩) =
            (if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩) :=
          Option.some.inj (congrArg (fun x ↦ x.2.2.2.1) h)
        subst hi; subst hj
        have hbx : bx = t₀.2.1 := by
          rcases fin_two_cases_tfib bx with rfl | rfl <;>
            rcases fin_two_cases_tfib t₀.2.1 with h0 | h1
          · exact h0.symm
          · rw [h1] at hbx'; exact absurd hbx' (fin_step_iff hK t₀.1 t₀.1).2
          · rw [h0] at hbx'; exact absurd hbx'.symm (fin_step_iff hK t₀.1 t₀.1).2
          · exact h1.symm
        have hby : by_ = t₀.2.2.2.1 := by
          rcases fin_two_cases_tfib by_ with rfl | rfl <;>
            rcases fin_two_cases_tfib t₀.2.2.2.1 with h0 | h1
          · exact h0.symm
          · rw [h1] at hby'; exact absurd hby' (fin_step_iff hL t₀.2.2.1 t₀.2.2.1).2
          · rw [h0] at hby'; exact absurd hby'.symm (fin_step_iff hL t₀.2.2.1 t₀.2.2.1).2
          · exact h1.symm
        subst hbx; subst hby
        rcases fin_two_cases_tfib z with rfl | rfl <;> simp [tZ0, tZ1]
      · rintro (rfl | rfl) <;> simp [mZ, satE, X₁₀, X₂₀, Y₁₀, Y₂₀, tZ0, tZ1]
    refine ⟨card_fib_eq_two_of_bij (by simp [tZ0, tZ1]) hiffZ, ?_⟩
    have hfilt : (Finset.univ.filter fun t ↦
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ mZ t = satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ mZ t₀ ∧
        satIndicator (W₀ t) (satS mZ) (satSbar mZ) = true) =
        {if neg then tZ1 else tZ0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiffZ t]
      cases neg <;> simp only [mZ, satS, satSbar, Bool.false_eq_true, ↓reduceIte]
      · constructor
        · rintro ⟨rfl | rfl, hs⟩
          · rfl
          · dsimp only [W₀] at hs; rw [satIndicator_last_neg_iff] at hs; cases hs
        · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; dsimp only [W₀]; rw [satIndicator_last_neg_iff]
      · constructor
        · rintro ⟨rfl | rfl, hs⟩
          · dsimp only [W₀] at hs; rw [satIndicator_last_pos_iff] at hs; cases hs
          · rfl
        · rintro rfl; refine ⟨Or.inr rfl, ?_⟩; dsimp only [W₀]; rw [satIndicator_last_pos_iff]
    dsimp only [satKU, satL, satRFun, satThreshold]
    rw [hfilt, Finset.card_singleton]
    decide
  · let t₀₀ : BaseTorus K L := (t₀.1, 0, t₀.2.2.1, 0, t₀.2.2.2.2)
    let t₀₁ : BaseTorus K L := (t₀.1, 0, t₀.2.2.1, 1, t₀.2.2.2.2)
    let t₁₁ : BaseTorus K L := (t₀.1, 1, t₀.2.2.1, 1, t₀.2.2.2.2)
    let t₁₀ : BaseTorus K L := (t₀.1, 1, t₀.2.2.1, 0, t₀.2.2.2.2)
    have hiff : ∀ t, satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨(q₀, q₁, q₂, q₃), hq⟩, neg)))))) t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨(q₀, q₁, q₂, q₃), hq⟩, neg)))))) t₀ ↔
        t = t₀₀ ∨ t = t₀₁ ∨ t = t₁₁ ∨ t = t₁₀ := by
      intro t
      constructor
      · rcases t with ⟨i, bx, j, by_, z⟩
        intro h
        have hi : i = t₀.1 := Option.some.inj (congrArg Prod.fst h)
        have hj : j = t₀.2.2.1 := Option.some.inj (congrArg (fun x ↦ x.2.2.1) h)
        have hz : z = t₀.2.2.2.2 := Option.some.inj (congrArg (fun x ↦ x.2.2.2.2) h)
        subst hi; subst hj; subst hz
        rcases fin_two_cases_tfib bx with rfl | rfl <;>
          rcases fin_two_cases_tfib by_ with rfl | rfl <;> simp [t₀₀, t₀₁, t₁₁, t₁₀]
      · rintro (rfl | rfl | rfl | rfl) <;> simp [satE, X₁₀, Y₁₀, Z₀, t₀₀, t₀₁, t₁₁, t₁₀]
    dsimp only at hq
    exact hQuadFace q₀ q₁ q₂ q₃ neg (by simp [t₀₀, t₀₁, t₁₁, t₁₀])
      rfl rfl rfl rfl hiff rfl rfl rfl rfl (by
        rintro ⟨h0, h1, h2, h3⟩
        dsimp only [t₀₀, t₀₁, t₁₁, t₁₀] at h0 h1 h2 h3
        rw [← h0, ← h1, ← h2, ← h3] at hq
        simp [inD11Quad_def] at hq)
  · let c := if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩
    let c' : Fin L := ⟨(c.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hc_ne : c ≠ c' := fun h ↦ mod_sub_one_ne hL c (congrArg Fin.val h)
    let t₀₀ : BaseTorus K L := (t₀.1, 0, c, 0, t₀.2.2.2.2)
    let t₀₁ : BaseTorus K L := (t₀.1, 0, c', 1, t₀.2.2.2.2)
    let t₁₁ : BaseTorus K L := (t₀.1, 1, c', 1, t₀.2.2.2.2)
    let t₁₀ : BaseTorus K L := (t₀.1, 1, c, 0, t₀.2.2.2.2)
    have hiff : ∀ t, satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (⟨(q₀, q₁, q₂, q₃), hq⟩, neg))))))) t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (⟨(q₀, q₁, q₂, q₃), hq⟩, neg))))))) t₀ ↔
        t = t₀₀ ∨ t = t₀₁ ∨ t = t₁₁ ∨ t = t₁₀ := by
      intro t
      constructor
      · rcases t with ⟨i, bx, j, by_, z⟩
        intro h
        have hi : i = t₀.1 := Option.some.inj (congrArg Prod.fst h)
        have hy : (if by_ = 0 then j else j + ⟨1, by omega⟩) =
            (if t₀.2.2.2.1 = 0 then t₀.2.2.1 else t₀.2.2.1 + ⟨1, by omega⟩) :=
          Option.some.inj (congrArg (fun x ↦ x.2.2.2.1) h)
        have hz : z = t₀.2.2.2.2 := Option.some.inj (congrArg (fun x ↦ x.2.2.2.2) h)
        subst hi; subst hz
        change (if by_ = 0 then j else j + ⟨1, by omega⟩) = c at hy
        rcases fin_two_cases_tfib bx with rfl | rfl <;>
          rcases fin_two_cases_tfib by_ with rfl | rfl
        · simp only [↓reduceIte] at hy; left; simp [t₀₀, hy]
        · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false] at hy
          have hp' := ((fin_step_iff hL j c).1.1 (Or.inr hy)).resolve_left <| by
            intro h'; rw [h'] at hy; exact (fin_step_iff hL c c).2 hy.symm
          right; left; simp [t₀₁, hp', c']
        · simp only [↓reduceIte] at hy; right; right; right; simp [t₁₀, hy]
        · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false] at hy
          have hp' := ((fin_step_iff hL j c).1.1 (Or.inr hy)).resolve_left <| by
            intro h'; rw [h'] at hy; exact (fin_step_iff hL c c).2 hy.symm
          right; right; left; simp [t₁₁, hp', c']
      · have hstep : (if (1 : Fin 2) = 0 then c' else c' + ⟨1, by omega⟩) = c := by
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false]
          exact ((fin_step_iff hL c' c).1.2 (Or.inr rfl)).resolve_left hc_ne.symm
        rintro (rfl | rfl | rfl | rfl)
        · simp [satE, X₁₀, Y₂₀, Z₀, t₀₀, c]
        · simp only [satE, X₁₀, Y₂₀, Z₀, t₀₁]; rw [hstep]
        · simp only [satE, X₁₀, Y₂₀, Z₀, t₁₁]; rw [hstep]
        · simp [satE, X₁₀, Y₂₀, Z₀, t₁₀, c]
    dsimp only at hq
    exact hQuadFace q₀ q₁ q₂ q₃ neg (by simp [t₀₀, t₀₁, t₁₁, t₁₀])
      rfl rfl rfl rfl hiff rfl rfl rfl rfl (by
        rintro ⟨h0, h1, h2, h3⟩
        dsimp only [t₀₀, t₀₁, t₁₁, t₁₀, c'] at h0 h1 h2 h3
        rw [← h0, ← h1, ← h2, ← h3] at hq
        simp [inD12Quad_def, isPeriodicTiling_vert_pred hL hper t₀.1 c] at hq)
  · let c := if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩
    let c' : Fin K := ⟨(c.1 + K - 1) % K, Nat.mod_lt _ (by omega)⟩
    have hc_ne : c ≠ c' := fun h ↦ mod_sub_one_ne hK c (congrArg Fin.val h)
    let t₀₀ : BaseTorus K L := (c, 0, t₀.2.2.1, 0, t₀.2.2.2.2)
    let t₀₁ : BaseTorus K L := (c, 0, t₀.2.2.1, 1, t₀.2.2.2.2)
    let t₁₁ : BaseTorus K L := (c', 1, t₀.2.2.1, 1, t₀.2.2.2.2)
    let t₁₀ : BaseTorus K L := (c', 1, t₀.2.2.1, 0, t₀.2.2.2.2)
    have hiff : ∀ t, satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (⟨(q₀, q₁, q₂, q₃), hq⟩, neg))))))) t =
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (⟨(q₀, q₁, q₂, q₃), hq⟩, neg))))))) t₀ ↔
        t = t₀₀ ∨ t = t₀₁ ∨ t = t₁₁ ∨ t = t₁₀ := by
      intro t
      constructor
      · rcases t with ⟨i, bx, j, by_, z⟩
        intro h
        have hx : (if bx = 0 then i else i + ⟨1, by omega⟩) =
            (if t₀.2.1 = 0 then t₀.1 else t₀.1 + ⟨1, by omega⟩) :=
          Option.some.inj (congrArg (fun x ↦ x.2.1) h)
        have hj : j = t₀.2.2.1 := Option.some.inj (congrArg (fun x ↦ x.2.2.1) h)
        have hz : z = t₀.2.2.2.2 := Option.some.inj (congrArg (fun x ↦ x.2.2.2.2) h)
        subst hj; subst hz
        change (if bx = 0 then i else i + ⟨1, by omega⟩) = c at hx
        rcases fin_two_cases_tfib bx with rfl | rfl <;>
          rcases fin_two_cases_tfib by_ with rfl | rfl
        · simp only [↓reduceIte] at hx; left; simp [t₀₀, hx]
        · simp only [↓reduceIte] at hx; right; left; simp [t₀₁, hx]
        · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false] at hx
          have hp' := ((fin_step_iff hK i c).1.1 (Or.inr hx)).resolve_left <| by
            intro h'; rw [h'] at hx; exact (fin_step_iff hK c c).2 hx.symm
          right; right; right; simp [t₁₀, hp', c']
        · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false] at hx
          have hp' := ((fin_step_iff hK i c).1.1 (Or.inr hx)).resolve_left <| by
            intro h'; rw [h'] at hx; exact (fin_step_iff hK c c).2 hx.symm
          right; right; left; simp [t₁₁, hp', c']
      · have hstep : (if (1 : Fin 2) = 0 then c' else c' + ⟨1, by omega⟩) = c := by
          simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ite_false]
          exact ((fin_step_iff hK c' c).1.2 (Or.inr rfl)).resolve_left hc_ne.symm
        rintro (rfl | rfl | rfl | rfl)
        · simp [satE, X₂₀, Y₁₀, Z₀, t₀₀, c]
        · simp [satE, X₂₀, Y₁₀, Z₀, t₀₁, c]
        · simp only [satE, X₂₀, Y₁₀, Z₀, t₁₁]; rw [hstep]
        · simp only [satE, X₂₀, Y₁₀, Z₀, t₁₀]; rw [hstep]
    dsimp only at hq
    exact hQuadFace q₀ q₁ q₂ q₃ neg (by simp [t₀₀, t₀₁, t₁₁, t₁₀])
      rfl rfl rfl rfl hiff rfl rfl rfl rfl (by
        rintro ⟨h0, h1, h2, h3⟩
        dsimp only [t₀₀, t₀₁, t₁₁, t₁₀, c'] at h0 h1 h2 h3
        rw [← h0, ← h1, ← h2, ← h3] at hq
        simp [inD21Quad_def, isPeriodicTiling_horiz_pred hK hper c t₀.2.2.1] at hq)

end TorusFibers

end Papers.arxiv_2408_02550
