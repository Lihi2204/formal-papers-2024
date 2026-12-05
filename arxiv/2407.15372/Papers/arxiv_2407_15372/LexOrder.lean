module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsófia Dornai, Miklós Pintér, "TU-games
   with utilities: the prenucleolus and its characterization set", arXiv:2407.15372 (v1),
   https://arxiv.org/abs/2407.15372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.PiLex

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Descending Sorted Vectors and Lexicographic Order API

This module provides the descending sorted vector construction (`sortedDescVec`), strict and
non-strict lexicographic relations (`lexLT`, `lexLE`) on `Fin m → ℝ` via `Pi.Lex`, level-set
cardinality characterizations (`sortedDescVec_eq_iff_card`, `sortedDescVec_lexLT_iff_card`),
and the strict midpoint lexicographic drop lemma (`sortedDescVec_strict_midpoint_lexLT`), used
throughout the formalization of Dornai and Pintér (`arXiv:2407.15372v1`).

## Main declarations

- `Papers.«arxiv-2407.15372».sortedDescVec`,
  `Papers.«arxiv-2407.15372».sortedDescVec_antitone`,
  `Papers.«arxiv-2407.15372».card_ge_sortedDescVec`,
  `Papers.«arxiv-2407.15372».card_gt_sortedDescVec`,
  `Papers.«arxiv-2407.15372».card_eq_sortedDescVec`.
- `Papers.«arxiv-2407.15372».lexLT`, `Papers.«arxiv-2407.15372».lexLE`,
  `Papers.«arxiv-2407.15372».lexLE_refl`, `Papers.«arxiv-2407.15372».lexLE_trans`,
  `Papers.«arxiv-2407.15372».lexLE_antisymm`, `Papers.«arxiv-2407.15372».lexLE_total`.
- `Papers.«arxiv-2407.15372».sortedDescVec_eq_iff_card`,
  `Papers.«arxiv-2407.15372».sortedDescVec_lexLT_iff_card`,
  `Papers.«arxiv-2407.15372».sortedDescVec_strict_midpoint_lexLT`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`):
- Section 2 (`\label{sec:Pre}`), lines 211–215 (non-increasing excess vector and lexicographic
  ordering).
- Section 7 (`\label{sec:unicity}`), lines 648–664 (convex combination lexicographic drop).
-/

public section

namespace Papers.arxiv_2407_15372

section SortedLex

/-- Descending sorted vector of a real-valued map on a finite type `α`. -/
noncomputable def sortedDescVec {α : Type*} [Fintype α] (f : α → ℝ) :
    Fin (Fintype.card α) → ℝ :=
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  fun i ↦ (f ∘ e) (Tuple.sortDesc (f ∘ e) i)

theorem sortedDescVec_antitone {α : Type*} [Fintype α] (f : α → ℝ) :
    Antitone (sortedDescVec f) :=
  Tuple.antitone_sortDesc _

private lemma card_filter_sortedDescVec {α : Type*} [Fintype α] (f : α → ℝ) (p : ℝ → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun k : Fin (Fintype.card α) ↦ p (sortedDescVec f k))).card =
      (Finset.univ.filter (fun a : α ↦ p (f a))).card := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let σ : Equiv.Perm (Fin (Fintype.card α)) := Tuple.sortDesc (f ∘ e)
  let eqv : Fin (Fintype.card α) ≃ α := σ.trans e
  refine Finset.card_bij (fun k _ ↦ eqv k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ eqv.injective h)
    (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨eqv.symm a, ?_, by simp⟩
    change p (f (eqv (eqv.symm a)))
    simpa using ha

theorem card_ge_sortedDescVec {α : Type*} [Fintype α] (f : α → ℝ) (t : ℝ) :
    (Finset.univ.filter (fun k ↦ t ≤ sortedDescVec f k)).card =
      (Finset.univ.filter (fun a ↦ t ≤ f a)).card := by
  classical
  exact card_filter_sortedDescVec f (t ≤ ·)

theorem card_gt_sortedDescVec {α : Type*} [Fintype α] (f : α → ℝ) (t : ℝ) :
    (Finset.univ.filter (fun k ↦ t < sortedDescVec f k)).card =
      (Finset.univ.filter (fun a ↦ t < f a)).card := by
  classical
  exact card_filter_sortedDescVec f (t < ·)

theorem card_eq_sortedDescVec {α : Type*} [Fintype α] (f : α → ℝ) (t : ℝ) :
    (Finset.univ.filter (fun k ↦ sortedDescVec f k = t)).card =
      (Finset.univ.filter (fun a ↦ f a = t)).card := by
  classical
  exact card_filter_sortedDescVec f (· = t)

/-- Strict lexicographic order `x <_L y` on `Fin m → ℝ`. -/
def lexLT {m : ℕ} (x y : Fin m → ℝ) : Prop :=
  Pi.Lex (· < ·) (· < ·) x y

theorem lexLT_def {m : ℕ} (x y : Fin m → ℝ) :
    lexLT x y = Pi.Lex (· < ·) (· < ·) x y := by
  rfl

@[simp]
theorem lexLT_iff {m : ℕ} {x y : Fin m → ℝ} :
    lexLT x y ↔ ∃ k : Fin m, (∀ j : Fin m, j < k → x j = y j) ∧ x k < y k :=
  Iff.rfl

/-- Non-strict lexicographic order `x ≤_L y` on `Fin m → ℝ`. -/
def lexLE {m : ℕ} (x y : Fin m → ℝ) : Prop :=
  x = y ∨ lexLT x y

theorem lexLE_def {m : ℕ} (x y : Fin m → ℝ) :
    lexLE x y = (x = y ∨ lexLT x y) := by
  rfl

@[simp]
theorem lexLE_iff {m : ℕ} {x y : Fin m → ℝ} :
    lexLE x y ↔ x = y ∨ lexLT x y :=
  Iff.rfl

theorem lexLE_refl {m : ℕ} (x : Fin m → ℝ) : lexLE x x := Or.inl rfl

theorem lexLT_irrefl {m : ℕ} (x : Fin m → ℝ) : ¬ lexLT x x := by
  rintro ⟨k, _, hk⟩
  exact lt_irrefl _ hk

theorem lexLT_trans {m : ℕ} {x y z : Fin m → ℝ} (hxy : lexLT x y) (hyz : lexLT y z) :
    lexLT x z := by
  rcases hxy with ⟨i, hi_eq, hi_lt⟩
  rcases hyz with ⟨j, hj_eq, hj_lt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk ↦ (hi_eq k hk).trans (hj_eq k (hk.trans hij)), by rwa [← hj_eq i hij]⟩
  · exact ⟨i, fun k hk ↦ (hi_eq k hk).trans (hj_eq k hk), hi_lt.trans hj_lt⟩
  · exact ⟨j, fun k hk ↦ (hi_eq k (hk.trans hji)).trans (hj_eq k hk), by rwa [hi_eq j hji]⟩

theorem lexLE_trans {m : ℕ} {x y z : Fin m → ℝ} (hxy : lexLE x y) (hyz : lexLE y z) :
    lexLE x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (lexLT_trans hxy hyz)

theorem lexLE_antisymm {m : ℕ} {x y : Fin m → ℝ} (hxy : lexLE x y) (hyx : lexLE y x) :
    x = y := by
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · exact False.elim (lexLT_irrefl x (lexLT_trans hxy hyx))

theorem lexLE_total {m : ℕ} (x y : Fin m → ℝ) : lexLE x y ∨ lexLE y x := by
  by_cases h : x = y
  · exact Or.inl (Or.inl h)
  · classical
    have hex : ∃ k : Fin m, x k ≠ y k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    let k₀ : Fin m := Finset.min' (Finset.univ.filter fun k ↦ x k ≠ y k)
      (let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
    have hk₀_mem : k₀ ∈ Finset.univ.filter fun k ↦ x k ≠ y k := Finset.min'_mem _ _
    have hk₀_ne : x k₀ ≠ y k₀ := (Finset.mem_filter.mp hk₀_mem).2
    have hlt : ∀ j < k₀, x j = y j := by
      intro j hj
      by_contra hne
      exact (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)).not_gt hj
    rcases lt_or_gt_of_ne hk₀_ne with hxy | hyx
    · exact Or.inl (Or.inr ⟨k₀, hlt, hxy⟩)
    · exact Or.inr (Or.inr ⟨k₀, fun j hj ↦ (hlt j hj).symm, hyx⟩)

theorem not_lexLT_of_lexLE {m : ℕ} {x y : Fin m → ℝ} (h : lexLE x y) : ¬ lexLT y x := by
  intro hlt
  rcases h with rfl | hxy
  · exact lexLT_irrefl _ hlt
  · exact lexLT_irrefl _ (lexLT_trans hxy hlt)

theorem sortedDescVec_eq_iff_card {α : Type*} [Fintype α] (f g : α → ℝ) :
    sortedDescVec f = sortedDescVec g ↔
      ∀ t : ℝ, (Finset.univ.filter fun a ↦ t ≤ f a).card =
        (Finset.univ.filter fun a ↦ t ≤ g a).card := by
  classical
  constructor
  · intro h t
    rw [← card_ge_sortedDescVec f t, ← card_ge_sortedDescVec g t, h]
  · intro h
    ext k
    have hge : ∀ t : ℝ, t ≤ sortedDescVec f k ↔ t ≤ sortedDescVec g k := by
      intro t
      rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone f),
        ← Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone g),
        card_ge_sortedDescVec f t, card_ge_sortedDescVec g t, h t]
    exact le_antisymm ((hge (sortedDescVec f k)).mp le_rfl)
      ((hge (sortedDescVec g k)).mpr le_rfl)

theorem sortedDescVec_lexLT_iff_card {α : Type*} [Fintype α] (f g : α → ℝ) :
    lexLT (sortedDescVec f) (sortedDescVec g) ↔
      ∃ t₀ : ℝ,
        (∀ t : ℝ, t₀ < t →
          (Finset.univ.filter fun a ↦ t ≤ f a).card =
            (Finset.univ.filter fun a ↦ t ≤ g a).card) ∧
        (Finset.univ.filter fun a ↦ t₀ ≤ f a).card <
          (Finset.univ.filter fun a ↦ t₀ ≤ g a).card := by
  classical
  constructor
  · rintro ⟨k, hk_eq, hk_lt⟩
    refine ⟨sortedDescVec g k, fun t ht ↦ ?_, ?_⟩
    · rw [← card_ge_sortedDescVec f t, ← card_ge_sortedDescVec g t]
      have hflt : (Finset.univ.filter fun j ↦ t ≤ sortedDescVec f j) =
          Finset.univ.filter fun j ↦ t ≤ sortedDescVec g j := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases lt_or_ge j k with hjk | hkj
        · rw [hk_eq j hjk]
        · have hfnot : ¬ t ≤ sortedDescVec f j := by
            have := (sortedDescVec_antitone f hkj).trans_lt hk_lt
            linarith
          have hgnot : ¬ t ≤ sortedDescVec g j := by
            have := sortedDescVec_antitone g hkj
            linarith
          simp [hfnot, hgnot]
      rw [hflt]
    · rw [← card_ge_sortedDescVec f (sortedDescVec g k),
        ← card_ge_sortedDescVec g (sortedDescVec g k)]
      have hk_card_f : ¬ (k : ℕ) <
          (Finset.univ.filter fun j ↦ sortedDescVec g k ≤ sortedDescVec f j).card := by
        rw [Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone f)]
        exact hk_lt.not_ge
      have hk_card_g : (k : ℕ) <
          (Finset.univ.filter fun j ↦ sortedDescVec g k ≤ sortedDescVec g j).card := by
        rw [Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone g)]
      omega
  · rintro ⟨t₀, hgt, hlt⟩
    let kf := (Finset.univ.filter fun j ↦ t₀ ≤ sortedDescVec f j).card
    let kg := (Finset.univ.filter fun j ↦ t₀ ≤ sortedDescVec g j).card
    have hkf_lt_kg : kf < kg := by
      simpa [kf, kg, card_ge_sortedDescVec] using hlt
    have hkg_le : kg ≤ Fintype.card α := by
      simpa [kg] using Finset.card_le_univ (Finset.univ.filter fun j ↦ t₀ ≤ sortedDescVec g j)
    have hkf_lt_card : kf < Fintype.card α := hkf_lt_kg.trans_le hkg_le
    let k : Fin (Fintype.card α) := ⟨kf, hkf_lt_card⟩
    refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · have hge_iff : ∀ t : ℝ, t₀ < t → (t ≤ sortedDescVec f j ↔ t ≤ sortedDescVec g j) := by
        intro t ht
        rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone f),
          ← Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone g),
          card_ge_sortedDescVec f t, card_ge_sortedDescVec g t, hgt t ht]
      have hj_lt_kf : (j : ℕ) < kf := hj
      have hj_lt_kg : (j : ℕ) < kg := hj_lt_kf.trans hkf_lt_kg
      have hf_ge : t₀ ≤ sortedDescVec f j :=
        (Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone f)).mp hj_lt_kf
      have hg_ge : t₀ ≤ sortedDescVec g j :=
        (Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone g)).mp hj_lt_kg
      rcases eq_or_lt_of_le hf_ge with hfeq | hflt <;>
        rcases eq_or_lt_of_le hg_ge with hgeq | hglt
      · rw [← hfeq, ← hgeq]
      · have := (hge_iff _ hglt).mpr le_rfl; linarith
      · have := (hge_iff _ hflt).mp le_rfl; linarith
      · exact le_antisymm ((hge_iff _ hflt).mp le_rfl) ((hge_iff _ hglt).mpr le_rfl)
    · have hfk : ¬ t₀ ≤ sortedDescVec f k := by
        rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone f)]
        exact lt_irrefl kf
      have hgk : t₀ ≤ sortedDescVec g k := by
        rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone (sortedDescVec_antitone g)]
        exact hkf_lt_kg
      linarith

theorem sortedDescVec_strict_midpoint_lexLT {α : Type*} [Fintype α] {a b c : α → ℝ}
    (heq : sortedDescVec a = sortedDescVec b)
    (heq_val : ∀ x : α, a x = b x → c x = a x)
    (hstrict : ∀ x : α, a x ≠ b x → c x < max (a x) (b x))
    (hdiff : ∃ x₀ : α, a x₀ ≠ b x₀) :
    lexLT (sortedDescVec c) (sortedDescVec a) := by
  classical
  let D := Finset.univ.filter fun x : α ↦ a x ≠ b x
  have hDne : D.Nonempty :=
    let ⟨x₀, hx₀⟩ := hdiff; ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  let M : ℝ := D.sup' hDne fun x ↦ max (a x) (b x)
  have habove : ∀ x : α, M < a x ∨ M < b x → a x = b x := by
    intro x hx
    by_contra hne
    have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
    have hleM : max (a x) (b x) ≤ M := Finset.le_sup' (fun y ↦ max (a y) (b y)) hxD
    rcases hx with ha | hb
    · linarith [le_max_left (a x) (b x)]
    · linarith [le_max_right (a x) (b x)]
  have hle : ∀ x : α, c x ≤ max (a x) (b x) := fun x ↦ by
    by_cases h : a x = b x
    · rw [heq_val x h, h, max_self]
    · exact (hstrict x h).le
  rw [sortedDescVec_lexLT_iff_card]
  refine ⟨M, fun t ht ↦ ?_, ?_⟩
  · have hflt : (Finset.univ.filter fun x ↦ t ≤ c x) = Finset.univ.filter fun x ↦ t ≤ a x := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro htc
        have hmax : t ≤ max (a x) (b x) := htc.trans (hle x)
        have hltM : M < a x ∨ M < b x := by
          rcases le_max_iff.mp hmax with ha | hb
          · exact Or.inl (ht.trans_le ha)
          · exact Or.inr (ht.trans_le hb)
        have heq_ab : a x = b x := habove x hltM
        simpa [heq_ab] using hmax
      · intro hta
        have heq_ab : a x = b x := habove x (Or.inl (ht.trans_le hta))
        rwa [heq_val x heq_ab]
    rw [hflt]
  · obtain ⟨x₀, hx₀D, hx₀_sup⟩ := Finset.exists_mem_eq_sup' hDne fun x ↦ max (a x) (b x)
    have hx₀_ne : a x₀ ≠ b x₀ := (Finset.mem_filter.mp hx₀D).2
    have hsub_a : (Finset.univ.filter fun x ↦ M ≤ c x) ⊆ Finset.univ.filter fun x ↦ M ≤ a x := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_cases hab : a x = b x
      · rwa [← heq_val x hab]
      · exfalso
        have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hab⟩
        have hleM : max (a x) (b x) ≤ M := Finset.le_sup' (fun y ↦ max (a y) (b y)) hxD
        linarith [hstrict x hab]
    have hsub_b : (Finset.univ.filter fun x ↦ M ≤ c x) ⊆ Finset.univ.filter fun x ↦ M ≤ b x := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_cases hab : a x = b x
      · rw [← hab, ← heq_val x hab]; exact hx
      · exfalso
        have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hab⟩
        have hleM : max (a x) (b x) ≤ M := Finset.le_sup' (fun y ↦ max (a y) (b y)) hxD
        linarith [hstrict x hab]
    have hx₀_not_c : x₀ ∉ Finset.univ.filter fun x ↦ M ≤ c x := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      have := hstrict x₀ hx₀_ne
      linarith [hx₀_sup]
    have hcard_ab :
        (Finset.univ.filter fun x ↦ M ≤ a x).card =
          (Finset.univ.filter fun x ↦ M ≤ b x).card :=
      (sortedDescVec_eq_iff_card a b).mp heq M
    rcases le_max_iff.mp hx₀_sup.le with hMa | hMb
    · exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_a, fun heqf ↦
          hx₀_not_c (heqf ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hMa⟩)⟩)
    · rw [hcard_ab]
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_b, fun heqf ↦
          hx₀_not_c (heqf ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hMb⟩)⟩)

end SortedLex

end Papers.arxiv_2407_15372
