module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron D.C. Angel, John Rafael M. Antalan,
   John Loureynz F. Gamurot, Richard P. Tagle, "Edge-graceful usual fan graphs",
   arXiv:2412.08338, https://arxiv.org/abs/2412.08338. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2412_08338.Defs
public import «Papers».arxiv_2412_08338.Diophantine
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring


/-!
# Explicit Edge-Graceful Labelings and Complete Classification of Usual Fan Graphs

This module constructs explicit edge-graceful labelings for $F_{1,2}$, $F_{1,3}$, and $F_{1,11}$
(corresponding to Figures 3--5 and Appendix A of *Edge-graceful usual fan graphs*,
`arXiv:2412.08338`) and proves the main classification theorem (`Theorem 3.1`): among all
usual fan graphs $F_{1,n}$ ($n \ge 1$), only $F_{1,2}$, $F_{1,3}$, and $F_{1,11}$ are
edge-graceful.

## Main declarations

* `Papers.arxiv_2412_08338.fanEdgeLabeling`,
  `Papers.arxiv_2412_08338.fanInducedVertexFormula`
* `Papers.arxiv_2412_08338.usualFanGraphTwoLabeling`,
  `Papers.arxiv_2412_08338.isEdgeGraceful_usualFanGraph_two`
* `Papers.arxiv_2412_08338.usualFanGraphThreeLabeling`,
  `Papers.arxiv_2412_08338.isEdgeGraceful_usualFanGraph_three`
* `Papers.arxiv_2412_08338.usualFanGraphElevenLabeling`,
  `Papers.arxiv_2412_08338.isEdgeGraceful_usualFanGraph_eleven`
* `Papers.arxiv_2412_08338.isEdgeGraceful_usualFanGraph_iff`

## Source correspondence

* `Figure 4` and Appendix A: `usualFanGraphTwoLabeling`, `isEdgeGraceful_usualFanGraph_two`
* `Figure 5` and Appendix A: `usualFanGraphThreeLabeling`, `isEdgeGraceful_usualFanGraph_three`
* `Figure 3` and Appendix A: `usualFanGraphElevenLabeling`, `isEdgeGraceful_usualFanGraph_eleven`
* `Theorem 3.1`: `isEdgeGraceful_usualFanGraph_iff`
-/

@[expose] public section

namespace Papers.arxiv_2412_08338

open Finset SimpleGraph

/-! ### General edge-labeling constructor for usual fan graphs -/

section FanLabeling

/-- Construct an edge labeling on `usualFanGraph n` from spoke labels `spokeLabel : Fin n → ℕ`
(for edges joining the hub `.inl 0` to `.inr i`) and path labels `pathLabel : Fin (n - 1) → ℕ`
(for edges joining `.inr i` and `.inr (i + 1)`). -/
def fanEdgeLabeling (n : ℕ) (spokeLabel : Fin n → ℕ) (pathLabel : Fin (n - 1) → ℕ) :
    (usualFanGraph n).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun u v _ ↦
      match u, v with
      | .inl _, .inr i => spokeLabel i
      | .inr i, .inl _ => spokeLabel i
      | .inr i, .inr j =>
        if hlt : min i.1 j.1 < n - 1 then pathLabel ⟨min i.1 j.1, hlt⟩ else 0
      | .inl _, .inl _ => 0)
    (fun u v _ ↦ by
      cases u <;> cases v <;> simp [Nat.min_comm])

/-- Evaluation of `fanEdgeLabeling` on a spoke edge `(.inl 0, .inr i)`. -/
@[simp]
theorem fanEdgeLabeling_get_spoke (n : ℕ) (spokeLabel : Fin n → ℕ)
    (pathLabel : Fin (n - 1) → ℕ) (i : Fin n) (h : (usualFanGraph n).Adj (.inl 0) (.inr i)) :
    (fanEdgeLabeling n spokeLabel pathLabel).get (.inl 0) (.inr i) h = spokeLabel i :=
  rfl

/-- Evaluation of `fanEdgeLabeling` on a path edge `(.inr i, .inr j)`. -/
@[simp]
theorem fanEdgeLabeling_get_path (n : ℕ) (spokeLabel : Fin n → ℕ)
    (pathLabel : Fin (n - 1) → ℕ) (i j : Fin n) (h : (usualFanGraph n).Adj (.inr i) (.inr j)) :
    (fanEdgeLabeling n spokeLabel pathLabel).get (.inr i) (.inr j) h =
      if hlt : min i.1 j.1 < n - 1 then pathLabel ⟨min i.1 j.1, hlt⟩ else 0 :=
  rfl

/-- Closed-form induced vertex label in `ZMod (n + 1)` for
`fanEdgeLabeling n spokeLabel pathLabel`. -/
def fanInducedVertexFormula (n : ℕ) (spokeLabel : Fin n → ℕ)
    (pathLabel : Fin (n - 1) → ℕ) (u : Fin 1 ⊕ Fin n) : ZMod (n + 1) :=
  match u with
  | .inl _ => ∑ i : Fin n, (spokeLabel i : ZMod (n + 1))
  | .inr i =>
    (spokeLabel i : ZMod (n + 1)) +
      (if h0 : 0 < i.1 then (pathLabel ⟨i.1 - 1, by omega⟩ : ZMod (n + 1)) else 0) +
      (if h1 : i.1 + 1 < n then (pathLabel ⟨i.1, by omega⟩ : ZMod (n + 1)) else 0)

/-- Cast equivalence from `ZMod (n + 1)` to `ZMod (Fintype.card (Fin 1 ⊕ Fin n))`. -/
def zmodFanCast (n : ℕ) : ZMod (n + 1) ≃ ZMod (Fintype.card (Fin 1 ⊕ Fin n)) :=
  Equiv.cast (congrArg ZMod (card_verts_usualFanGraph n).symm)

private lemma zmodCast_add {n m : ℕ} (h : n = m) (a b : ZMod n) :
    Equiv.cast (congrArg ZMod h) (a + b) =
      Equiv.cast (congrArg ZMod h) a + Equiv.cast (congrArg ZMod h) b := by
  subst h; rfl

private lemma zmodCast_natCast {n m : ℕ} (h : n = m) (k : ℕ) :
    (k : ZMod m) = Equiv.cast (congrArg ZMod h) (k : ZMod n) := by
  subst h; rfl

private lemma zmodCast_sum {ι : Type*} {n m : ℕ} (h : n = m) (s : Finset ι) (g : ι → ZMod n) :
    Equiv.cast (congrArg ZMod h) (∑ i ∈ s, g i) =
      ∑ i ∈ s, Equiv.cast (congrArg ZMod h) (g i) := by
  subst h; rfl

/-- Auxiliary summation over `Fin n` picking out the two path neighbors of `i : Fin n`. -/
private lemma sum_path_neighbors (n : ℕ) (pathLabel : Fin (n - 1) → ℕ) (i : Fin n) :
    (∑ j : Fin n,
        if h : (usualFanGraph n).Adj (.inr i) (.inr j) then
          ((fanEdgeLabeling n (fun _ ↦ 0) pathLabel).get (.inr i) (.inr j) h : ZMod (n + 1))
        else 0) =
      (if h0 : 0 < i.1 then (pathLabel ⟨i.1 - 1, by omega⟩ : ZMod (n + 1)) else 0) +
        (if h1 : i.1 + 1 < n then (pathLabel ⟨i.1, by omega⟩ : ZMod (n + 1)) else 0) := by
  have hterm (j : Fin n) :
      (if h : (usualFanGraph n).Adj (.inr i) (.inr j) then
          ((fanEdgeLabeling n (fun _ ↦ 0) pathLabel).get (.inr i) (.inr j) h : ZMod (n + 1))
        else 0) =
        (if h0 : 0 < i.1 then
            if j = ⟨i.1 - 1, by omega⟩ then (pathLabel ⟨i.1 - 1, by omega⟩ : ZMod (n + 1)) else 0
          else 0) +
        (if h1 : i.1 + 1 < n then
            if j = ⟨i.1 + 1, by omega⟩ then (pathLabel ⟨i.1, by omega⟩ : ZMod (n + 1)) else 0
          else 0) := by
    by_cases hadj : (usualFanGraph n).Adj (.inr i) (.inr j)
    · have hp : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
        simpa [pathGraph_adj] using hadj
      rcases hp with hnext | hprev
      · have h1 : i.1 + 1 < n := by omega
        have hj : j = ⟨i.1 + 1, h1⟩ := Fin.ext hnext.symm
        subst hj
        have hmin : min i.1 (⟨i.1 + 1, h1⟩ : Fin n).1 = i.1 := by dsimp only; omega
        have hlt : min i.1 (⟨i.1 + 1, h1⟩ : Fin n).1 < n - 1 := by omega
        rw [dite_eq_left hadj, fanEdgeLabeling_get_path, dite_eq_left hlt, dite_eq_left h1]
        simp only [↓reduceIte]
        have hmin_fin : (⟨min i.1 (⟨i.1 + 1, h1⟩ : Fin n).1, hlt⟩ : Fin (n - 1)) =
            ⟨i.1, by omega⟩ := Fin.ext hmin
        rw [hmin_fin]
        by_cases h0 : 0 < i.1
        · have hne : (⟨i.1 + 1, h1⟩ : Fin n) ≠ ⟨i.1 - 1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          rw [dite_eq_left h0]
          simp only [hne, ↓reduceIte, zero_add]
        · rw [dite_eq_right h0, zero_add]
      · have h0 : 0 < i.1 := by omega
        have hi0 : i.1 - 1 < n := by omega
        have hj : j = ⟨i.1 - 1, hi0⟩ := Fin.ext (by dsimp only; omega)
        subst hj
        have hmin : min i.1 (⟨i.1 - 1, hi0⟩ : Fin n).1 = i.1 - 1 := by dsimp only; omega
        have hlt : min i.1 (⟨i.1 - 1, hi0⟩ : Fin n).1 < n - 1 := by omega
        rw [dite_eq_left hadj, fanEdgeLabeling_get_path, dite_eq_left hlt, dite_eq_left h0]
        simp only [↓reduceIte]
        have hmin_fin : (⟨min i.1 (⟨i.1 - 1, hi0⟩ : Fin n).1, hlt⟩ : Fin (n - 1)) =
            ⟨i.1 - 1, by omega⟩ := Fin.ext hmin
        rw [hmin_fin]
        by_cases h1 : i.1 + 1 < n
        · have hne : (⟨i.1 - 1, hi0⟩ : Fin n) ≠ ⟨i.1 + 1, h1⟩ := by
            simp only [ne_eq, Fin.mk.injEq]
            omega
          rw [dite_eq_left h1]
          simp only [hne, ↓reduceIte, add_zero]
        · rw [dite_eq_right h1, add_zero]
    · have hnp : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
        simpa [pathGraph_adj] using hadj
      rw [dite_eq_right hadj]
      by_cases h0 : 0 < i.1
      · have hne0 : j ≠ ⟨i.1 - 1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        by_cases h1 : i.1 + 1 < n
        · have hne1 : j ≠ ⟨i.1 + 1, h1⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          rw [dite_eq_left h0, dite_eq_left h1]
          simp only [hne0, hne1, ↓reduceIte, add_zero]
        · rw [dite_eq_left h0, dite_eq_right h1]
          simp only [hne0, ↓reduceIte, add_zero]
      · by_cases h1 : i.1 + 1 < n
        · have hne1 : j ≠ ⟨i.1 + 1, h1⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          rw [dite_eq_right h0, dite_eq_left h1]
          simp only [hne1, ↓reduceIte, add_zero]
        · rw [dite_eq_right h0, dite_eq_right h1, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases h0 : 0 < i.1
    · simp [dite_eq_left h0]
    · simp [dite_eq_right h0]
  · by_cases h1 : i.1 + 1 < n
    · simp [dite_eq_left h1]
    · simp [dite_eq_right h1]

/-- `inducedVertexLabel` of `fanEdgeLabeling` agrees with `fanInducedVertexFormula` up to the
canonical cardinality cast `zmodFanCast n`. -/
theorem inducedVertexLabel_fanEdgeLabeling (n : ℕ) (spokeLabel : Fin n → ℕ)
    (pathLabel : Fin (n - 1) → ℕ) (u : Fin 1 ⊕ Fin n) :
    inducedVertexLabel (usualFanGraph n) (fanEdgeLabeling n spokeLabel pathLabel) u =
      zmodFanCast n (fanInducedVertexFormula n spokeLabel pathLabel u) := by
  have hcast_hom :
      ∀ a b : ZMod (n + 1), zmodFanCast n (a + b) = zmodFanCast n a + zmodFanCast n b :=
    zmodCast_add (card_verts_usualFanGraph n).symm
  have hcast_nat :
      ∀ k : ℕ, (k : ZMod (Fintype.card (Fin 1 ⊕ Fin n))) = zmodFanCast n (k : ZMod (n + 1)) :=
    zmodCast_natCast (card_verts_usualFanGraph n).symm
  have hcast_sum :
      ∀ (s : Finset (Fin n)) (g : Fin n → ZMod (n + 1)),
        zmodFanCast n (∑ i ∈ s, g i) = ∑ i ∈ s, zmodFanCast n (g i) :=
    zmodCast_sum (card_verts_usualFanGraph n).symm
  rw [inducedVertexLabel_eq_sum_ite, Fintype.sum_sum_type, Fin.sum_univ_one]
  cases u with
  | inl a =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    have h0 : ¬ (usualFanGraph n).Adj (.inl 0) (.inl 0) := by simp
    rw [dite_eq_right h0, zero_add]
    simp only [fanInducedVertexFormula, hcast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadj : (usualFanGraph n).Adj (.inl 0) (.inr i) := by simp
    rw [dite_eq_left hadj, fanEdgeLabeling_get_spoke, hcast_nat]
  | inr i =>
    have hadj0 : (usualFanGraph n).Adj (.inr i) (.inl 0) := by simp
    have hget0 :
        (fanEdgeLabeling n spokeLabel pathLabel).get (.inr i) (.inl 0) hadj0 = spokeLabel i := rfl
    rw [dite_eq_left hadj0, hget0, hcast_nat]
    have hpath_sum :
        (∑ j : Fin n,
            if h : (usualFanGraph n).Adj (.inr i) (.inr j) then
              ((fanEdgeLabeling n spokeLabel pathLabel).get (.inr i) (.inr j) h :
                ZMod (Fintype.card (Fin 1 ⊕ Fin n)))
            else 0) =
          zmodFanCast n
            ((if h0 : 0 < i.1 then (pathLabel ⟨i.1 - 1, by omega⟩ : ZMod (n + 1)) else 0) +
              (if h1 : i.1 + 1 < n then (pathLabel ⟨i.1, by omega⟩ : ZMod (n + 1)) else 0)) := by
      rw [← sum_path_neighbors n pathLabel i, hcast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hadj : (usualFanGraph n).Adj (.inr i) (.inr j)
      · simp only [dite_eq_left hadj, fanEdgeLabeling_get_path]
        by_cases hlt : min i.1 j.1 < n - 1
        · rw [dite_eq_left hlt, hcast_nat]
        · rw [dite_eq_right hlt, ← Nat.cast_zero, hcast_nat, Nat.cast_zero]
      · simp only [dite_eq_right hadj]
        rw [← Nat.cast_zero, hcast_nat, Nat.cast_zero]
    rw [hpath_sum]
    simp only [fanInducedVertexFormula, hcast_hom, add_assoc]

/-- Symmetric endpoint helper mapping unordered vertex pairs of `usualFanGraph n` to
`Option (Fin n ⊕ Fin (n - 1))`. -/
private def fanEdgeIndexAux (n : ℕ) :
    Fin 1 ⊕ Fin n → Fin 1 ⊕ Fin n → Option (Fin n ⊕ Fin (n - 1))
  | .inl _, .inr i => some (Sum.inl i)
  | .inr i, .inl _ => some (Sum.inl i)
  | .inr i, .inr j =>
    if hlt : min i.1 j.1 < n - 1 then some (Sum.inr ⟨min i.1 j.1, hlt⟩) else none
  | .inl _, .inl _ => none

private lemma fanEdgeIndexAux_symm (n : ℕ) (u v : Fin 1 ⊕ Fin n) :
    fanEdgeIndexAux n u v = fanEdgeIndexAux n v u := by
  cases u <;> cases v <;> simp [fanEdgeIndexAux, Nat.min_comm]

/-- Canonical edge index mapping each edge of `usualFanGraph n` into
`Option (Fin n ⊕ Fin (n - 1))`. -/
private def fanEdgeIndex (n : ℕ) (e : (usualFanGraph n).edgeSet) :
    Option (Fin n ⊕ Fin (n - 1)) :=
  Sym2.lift ⟨fanEdgeIndexAux n, fanEdgeIndexAux_symm n⟩ e.1

private lemma fanEdgeIndex_spec (n : ℕ) (spokeLabel : Fin n → ℕ)
    (pathLabel : Fin (n - 1) → ℕ) (e : (usualFanGraph n).edgeSet) :
    ∃ x : Fin n ⊕ Fin (n - 1),
      fanEdgeIndex n e = some x ∧
        fanEdgeLabeling n spokeLabel pathLabel e = Sum.elim spokeLabel pathLabel x := by
  rcases e with ⟨e0, he0⟩
  induction e0 using Sym2.ind with
  | _ u v =>
    have hadj : (usualFanGraph n).Adj u v := he0
    cases u with
    | inl a =>
      cases v with
      | inl b => simp at hadj
      | inr i => exact ⟨Sum.inl i, rfl, rfl⟩
    | inr i =>
      cases v with
      | inl b => exact ⟨Sum.inl i, rfl, rfl⟩
      | inr j =>
        have hp : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by simpa [pathGraph_adj] using hadj
        have hlt : min i.1 j.1 < n - 1 := by omega
        refine ⟨Sum.inr ⟨min i.1 j.1, hlt⟩, ?_, ?_⟩
        · change fanEdgeIndexAux n (.inr i) (.inr j) = some (Sum.inr ⟨min i.1 j.1, hlt⟩)
          simp [fanEdgeIndexAux, hlt]
        · change (if hlt' : min i.1 j.1 < n - 1 then pathLabel ⟨min i.1 j.1, hlt'⟩ else 0) =
            pathLabel ⟨min i.1 j.1, hlt⟩
          rw [dite_eq_left hlt]

private lemma fanEdgeIndex_injective (n : ℕ) : Function.Injective (fanEdgeIndex n) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      apply Subtype.ext
      have hadj₁ : (usualFanGraph n).Adj u₁ v₁ := he₁
      have hadj₂ : (usualFanGraph n).Adj u₂ v₂ := he₂
      change fanEdgeIndexAux n u₁ v₁ = fanEdgeIndexAux n u₂ v₂ at h
      cases u₁ with
      | inl a₁ =>
        have ha₁ : a₁ = 0 := Subsingleton.elim a₁ 0
        subst ha₁
        cases v₁ with
        | inl b₁ => simp at hadj₁
        | inr i₁ =>
          cases u₂ with
          | inl a₂ =>
            have ha₂ : a₂ = 0 := Subsingleton.elim a₂ 0
            subst ha₂
            cases v₂ with
            | inl b₂ => simp at hadj₂
            | inr i₂ =>
              simp only [fanEdgeIndexAux, Option.some.injEq, Sum.inl.injEq] at h
              subst h
              rfl
          | inr i₂ =>
            cases v₂ with
            | inl b₂ =>
              have hb₂ : b₂ = 0 := Subsingleton.elim b₂ 0
              subst hb₂
              simp only [fanEdgeIndexAux, Option.some.injEq, Sum.inl.injEq] at h
              subst h
              exact Sym2.eq_swap
            | inr j₂ =>
              have hp₂ : i₂.1 + 1 = j₂.1 ∨ j₂.1 + 1 = i₂.1 := by
                simpa [pathGraph_adj] using hadj₂
              have hlt₂ : min i₂.1 j₂.1 < n - 1 := by omega
              simp [fanEdgeIndexAux, hlt₂] at h
      | inr i₁ =>
        cases v₁ with
        | inl b₁ =>
          have hb₁ : b₁ = 0 := Subsingleton.elim b₁ 0
          subst hb₁
          cases u₂ with
          | inl a₂ =>
            have ha₂ : a₂ = 0 := Subsingleton.elim a₂ 0
            subst ha₂
            cases v₂ with
            | inl b₂ => simp at hadj₂
            | inr i₂ =>
              simp only [fanEdgeIndexAux, Option.some.injEq, Sum.inl.injEq] at h
              subst h
              exact Sym2.eq_swap
          | inr i₂ =>
            cases v₂ with
            | inl b₂ =>
              have hb₂ : b₂ = 0 := Subsingleton.elim b₂ 0
              subst hb₂
              simp only [fanEdgeIndexAux, Option.some.injEq, Sum.inl.injEq] at h
              subst h
              rfl
            | inr j₂ =>
              have hp₂ : i₂.1 + 1 = j₂.1 ∨ j₂.1 + 1 = i₂.1 := by
                simpa [pathGraph_adj] using hadj₂
              have hlt₂ : min i₂.1 j₂.1 < n - 1 := by omega
              simp [fanEdgeIndexAux, hlt₂] at h
        | inr j₁ =>
          have hp₁ : i₁.1 + 1 = j₁.1 ∨ j₁.1 + 1 = i₁.1 := by simpa [pathGraph_adj] using hadj₁
          have hlt₁ : min i₁.1 j₁.1 < n - 1 := by omega
          cases u₂ with
          | inl a₂ =>
            cases v₂ with
            | inl b₂ => simp at hadj₂
            | inr i₂ =>
              simp [fanEdgeIndexAux, hlt₁] at h
          | inr i₂ =>
            cases v₂ with
            | inl b₂ =>
              simp [fanEdgeIndexAux, hlt₁] at h
            | inr j₂ =>
              have hp₂ : i₂.1 + 1 = j₂.1 ∨ j₂.1 + 1 = i₂.1 := by
                simpa [pathGraph_adj] using hadj₂
              have hlt₂ : min i₂.1 j₂.1 < n - 1 := by omega
              simp only [fanEdgeIndexAux, dite_eq_left hlt₁, dite_eq_left hlt₂,
                Option.some.injEq, Sum.inr.injEq, Fin.mk.injEq] at h
              rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2
              · have hi : i₁ = i₂ := Fin.ext (by omega)
                have hj : j₁ = j₂ := Fin.ext (by omega)
                subst hi hj
                rfl
              · have hi : i₁ = j₂ := Fin.ext (by omega)
                have hj : j₁ = i₂ := Fin.ext (by omega)
                subst hi hj
                exact Sym2.eq_swap
              · have hi : i₁ = j₂ := Fin.ext (by omega)
                have hj : j₁ = i₂ := Fin.ext (by omega)
                subst hi hj
                exact Sym2.eq_swap
              · have hi : i₁ = i₂ := Fin.ext (by omega)
                have hj : j₁ = j₂ := Fin.ext (by omega)
                subst hi hj
                rfl

/-- Sufficient criterion for `fanEdgeLabeling n spokeLabel pathLabel` to be edge-graceful:
it suffices that `Sum.elim spokeLabel pathLabel : Fin n ⊕ Fin (n - 1) → ℕ` is injective with
values in `Set.Icc 1 (2 * n - 1)` and `fanInducedVertexFormula n spokeLabel pathLabel` is
injective. -/
theorem isEdgeGraceful_fanEdgeLabeling {n : ℕ} (hn : 1 ≤ n)
    (spokeLabel : Fin n → ℕ) (pathLabel : Fin (n - 1) → ℕ)
    (hinj : Function.Injective (Sum.elim spokeLabel pathLabel))
    (hbounds : ∀ x : Fin n ⊕ Fin (n - 1),
      1 ≤ Sum.elim spokeLabel pathLabel x ∧ Sum.elim spokeLabel pathLabel x ≤ 2 * n - 1)
    (hvinj : Function.Injective (fanInducedVertexFormula n spokeLabel pathLabel)) :
    IsEdgeGraceful (usualFanGraph n) := by
  refine ⟨fanEdgeLabeling n spokeLabel pathLabel, (isEdgeGracefulLabeling_iff _ _).mpr ?_⟩
  rw [card_edges_usualFanGraph hn]
  refine ⟨?_, ?_, ?_⟩
  · intro e₁ e₂ he
    obtain ⟨x₁, hx1_idx, hx1_val⟩ := fanEdgeIndex_spec n spokeLabel pathLabel e₁
    obtain ⟨x₂, hx2_idx, hx2_val⟩ := fanEdgeIndex_spec n spokeLabel pathLabel e₂
    rw [hx1_val, hx2_val] at he
    have hx : x₁ = x₂ := hinj he
    subst hx
    exact fanEdgeIndex_injective n (hx1_idx.trans hx2_idx.symm)
  · intro e
    obtain ⟨x, _, hx_val⟩ := fanEdgeIndex_spec n spokeLabel pathLabel e
    rw [hx_val]
    exact hbounds x
  · intro u₁ u₂ hu
    rw [inducedVertexLabel_fanEdgeLabeling, inducedVertexLabel_fanEdgeLabeling] at hu
    exact hvinj ((zmodFanCast n).injective hu)

end FanLabeling

/-! ### Explicit edge-graceful witnesses for `F_{1,2}`, `F_{1,3}`, and `F_{1,11}` -/

section Witnesses

/-- Explicit edge-graceful labeling of `usualFanGraph 2` ($F_{1,2}$): spoke labels `![1, 2]` and
path label `![3]`, inducing vertex labels `0, 1, 2` in `ZMod 3`. -/
def usualFanGraphTwoLabeling : (usualFanGraph 2).EdgeLabeling ℕ :=
  fanEdgeLabeling 2 ![1, 2] ![3]

/-- `usualFanGraph 2` ($F_{1,2}$) is edge-graceful. -/
theorem isEdgeGraceful_usualFanGraph_two : IsEdgeGraceful (usualFanGraph 2) := by
  refine isEdgeGraceful_fanEdgeLabeling (by decide) ![1, 2] ![3] ?_ ?_ ?_
  · suffices ∀ x y : Fin 2 ⊕ Fin 1,
        Sum.elim ![1, 2] ![3] x = Sum.elim ![1, 2] ![3] y → x = y from
      fun x y h ↦ this x y h
    decide
  · decide
  · suffices ∀ u v : Fin 1 ⊕ Fin 2,
        fanInducedVertexFormula 2 ![1, 2] ![3] u =
          fanInducedVertexFormula 2 ![1, 2] ![3] v → u = v from
      fun u v h ↦ this u v h
    decide

/-- Explicit edge-graceful labeling of `usualFanGraph 3` ($F_{1,3}$): spoke labels `![1, 3, 2]` and
path labels `![4, 5]`, inducing vertex labels `2, 1, 0, 3` in `ZMod 4`. -/
def usualFanGraphThreeLabeling : (usualFanGraph 3).EdgeLabeling ℕ :=
  fanEdgeLabeling 3 ![1, 3, 2] ![4, 5]

/-- `usualFanGraph 3` ($F_{1,3}$) is edge-graceful. -/
theorem isEdgeGraceful_usualFanGraph_three : IsEdgeGraceful (usualFanGraph 3) := by
  refine isEdgeGraceful_fanEdgeLabeling (by decide) ![1, 3, 2] ![4, 5] ?_ ?_ ?_
  · suffices ∀ x y : Fin 3 ⊕ Fin 2,
        Sum.elim ![1, 3, 2] ![4, 5] x = Sum.elim ![1, 3, 2] ![4, 5] y → x = y from
      fun x y h ↦ this x y h
    decide
  · decide
  · suffices ∀ u v : Fin 1 ⊕ Fin 3,
        fanInducedVertexFormula 3 ![1, 3, 2] ![4, 5] u =
          fanInducedVertexFormula 3 ![1, 3, 2] ![4, 5] v → u = v from
      fun u v h ↦ this u v h
    decide

/-- Explicit edge-graceful labeling of `usualFanGraph 11` ($F_{1,11}$): spoke labels
`![12, 20, 8, 1, 3, 18, 11, 15, 13, 6, 14]` and path labels
`![9, 5, 10, 16, 21, 2, 7, 4, 19, 17]`, inducing distinct vertex labels in `ZMod 12`. -/
def usualFanGraphElevenLabeling : (usualFanGraph 11).EdgeLabeling ℕ :=
  fanEdgeLabeling 11
    ![12, 20, 8, 1, 3, 18, 11, 15, 13, 6, 14]
    ![9, 5, 10, 16, 21, 2, 7, 4, 19, 17]

/-- `usualFanGraph 11` ($F_{1,11}$) is edge-graceful. -/
theorem isEdgeGraceful_usualFanGraph_eleven : IsEdgeGraceful (usualFanGraph 11) := by
  refine isEdgeGraceful_fanEdgeLabeling (by decide)
    ![12, 20, 8, 1, 3, 18, 11, 15, 13, 6, 14]
    ![9, 5, 10, 16, 21, 2, 7, 4, 19, 17] ?_ ?_ ?_
  · suffices ∀ x y : Fin 11 ⊕ Fin 10,
        Sum.elim ![12, 20, 8, 1, 3, 18, 11, 15, 13, 6, 14]
          ![9, 5, 10, 16, 21, 2, 7, 4, 19, 17] x =
        Sum.elim ![12, 20, 8, 1, 3, 18, 11, 15, 13, 6, 14]
          ![9, 5, 10, 16, 21, 2, 7, 4, 19, 17] y → x = y from
      fun x y h ↦ this x y h
    decide
  · decide
  · suffices ∀ u v : Fin 1 ⊕ Fin 11,
        fanInducedVertexFormula 11
          ![12, 20, 8, 1, 3, 18, 11, 15, 13, 6, 14]
          ![9, 5, 10, 16, 21, 2, 7, 4, 19, 17] u =
        fanInducedVertexFormula 11
          ![12, 20, 8, 1, 3, 18, 11, 15, 13, 6, 14]
          ![9, 5, 10, 16, 21, 2, 7, 4, 19, 17] v → u = v from
      fun u v h ↦ this u v h
    decide

end Witnesses

/-! ### Main classification theorem -/

section MainTheorem

/-- **Classification of edge-graceful usual fan graphs**: for every positive integer `n ≥ 1`,
the usual fan graph `usualFanGraph n` ($F_{1,n} = K_1 + P_n$) is edge-graceful if and only if
`n = 2`, `n = 3`, or `n = 11`. -/
theorem isEdgeGraceful_usualFanGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    IsEdgeGraceful (usualFanGraph n) ↔ n = 2 ∨ n = 3 ∨ n = 11 := by
  refine ⟨lo_necessary_usualFanGraph hn, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact isEdgeGraceful_usualFanGraph_two
  · exact isEdgeGraceful_usualFanGraph_three
  · exact isEdgeGraceful_usualFanGraph_eleven

end MainTheorem

end Papers.arxiv_2412_08338
