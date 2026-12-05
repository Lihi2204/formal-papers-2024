module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Online String Attractors

Core definitions and foundational properties for Philip Whittington, *"Online String Attractors"*
(`arXiv:2407.15599`), covering Section 1 (`k`-attractors, string attractors, sharp `k`-attractors),
Section 3 (online attractor algorithms and competitiveness), and Lemma `lemma:RelSubCom`
(Section 5.1, relation to substring complexity).

## Main definitions

* `Papers.arxiv_2407_15599.subword`: contiguous substring of length `l` starting at index `i`.
* `Papers.arxiv_2407_15599.IsOccurrence`: `w` occurs in `T` starting at 0-based index `i`.
* `Papers.arxiv_2407_15599.IsKAttractor`, `Papers.arxiv_2407_15599.IsStringAttractor`,
  `Papers.arxiv_2407_15599.IsSharpKAttractor`: `k`-attractor, string attractor, and sharp
  `k`-attractor predicates (`main.tex:123-133`).
* `Papers.arxiv_2407_15599.minKAttractorSize`, `Papers.arxiv_2407_15599.minStringAttractorSize`,
  `Papers.arxiv_2407_15599.minSharpKAttractorSize`: minimum attractor sizes `γ*`.
* `Papers.arxiv_2407_15599.OnlineAttractorAlg`: deterministic online attractor algorithms
  (`main.tex:210-227`).
* `Papers.arxiv_2407_15599.distinctSubwords`: finite set of distinct length-`l` substrings.

## Main results

* `Papers.arxiv_2407_15599.card_distinctSubwords_le_mul_card_of_isSharpKAttractor`,
  `Papers.arxiv_2407_15599.ceil_div_le_card_of_isSharpKAttractor`,
  `Papers.arxiv_2407_15599.ceil_div_le_card_of_isKAttractor`,
  `Papers.arxiv_2407_15599.natCeil_div_le_card_of_isKAttractor`:
  Lemma `lemma:RelSubCom` (`main.tex:574-581`).
-/

public section

namespace Papers.arxiv_2407_15599

section Subwords

variable {α : Type*}

/-- The contiguous substring of `T` of length `l` starting at 0-based position `i`. -/
@[expose] def subword (T : List α) (i l : ℕ) : List α :=
  (T.drop i).take l

@[simp] theorem subword_zero (T : List α) (i : ℕ) : subword T i 0 = [] := by
  simp [subword]

theorem subword_length {T : List α} {i l : ℕ} (h : i + l ≤ T.length) :
    (subword T i l).length = l := by
  simp only [subword, List.length_take, List.length_drop]
  omega

theorem subword_getElem {T : List α} {i l j : ℕ} (hj : j < l) (h : i + l ≤ T.length) :
    (subword T i l)[j]'(by rw [subword_length h]; exact hj) = T[i + j]'(by omega) := by
  simp [subword, List.getElem_take, List.getElem_drop]

theorem subword_isInfix (T : List α) (i l : ℕ) : subword T i l <:+: T :=
  (List.take_prefix l (T.drop i)).isInfix.trans (List.drop_suffix i T).isInfix

theorem subword_take {T : List α} {i l m : ℕ} (h : i + l ≤ m) :
    subword (T.take m) i l = subword T i l := by
  simp only [subword, List.drop_take, List.take_take]
  congr 1
  omega

theorem subword_append_left {T₁ T₂ : List α} {i l : ℕ} (h : i + l ≤ T₁.length) :
    subword (T₁ ++ T₂) i l = subword T₁ i l := by
  rw [subword, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
  rfl

theorem subword_append_right (T₁ T₂ : List α) (i l : ℕ) :
    subword (T₁ ++ T₂) (T₁.length + i) l = subword T₂ i l := by
  simp only [subword, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
    List.nil_append, Nat.add_sub_cancel_left]

theorem subword_map {β : Type*} (f : α → β) (T : List α) (i l : ℕ) :
    subword (T.map f) i l = (subword T i l).map f := by
  simp [subword, List.map_drop, List.map_take]

theorem subword_eq_subword_of_eq {T : List α} {i l a b : ℕ}
    (hsub : a + b ≤ l) (hi : i + l ≤ T.length) :
    subword (subword T i l) a b = subword T (i + a) b := by
  refine List.ext_getElem ?_ ?_
  · rw [subword_length (by rw [subword_length hi]; exact hsub),
      subword_length (by omega)]
  · intro j hj₁ hj₂
    rw [subword_length (by rw [subword_length hi]; exact hsub)] at hj₁
    rw [subword_getElem hj₁ (by rw [subword_length hi]; exact hsub),
      subword_getElem (by omega) hi, subword_getElem hj₁ (by omega)]
    congr 1
    omega

theorem subword_zero_eq_take (T : List α) (l : ℕ) : subword T 0 l = T.take l := by
  simp [subword]

theorem subword_zero_length (T : List α) : subword T 0 T.length = T := by
  simp [subword]

theorem subword_one {T : List α} {i : ℕ} (hi : i < T.length) :
    subword T i 1 = [T[i]] := by
  refine List.ext_getElem (by rw [subword_length (by omega)]; rfl) fun j hj₁ hj₂ ↦ ?_
  have hj0 : j = 0 := by simp only [List.length_singleton] at hj₂; omega
  subst hj0
  rw [subword_getElem (by omega) (by omega)]
  simp

theorem subword_add (T : List α) (i a b : ℕ) :
    subword T i (a + b) = subword T i a ++ subword T (i + a) b := by
  simp [subword, List.take_add, List.drop_drop]

theorem take_eq_take_append_subword (T : List α) {i j : ℕ} (hij : i ≤ j) :
    T.take j = T.take i ++ subword T i (j - i) := by
  rw [show j = i + (j - i) by omega, List.take_add, subword, Nat.add_sub_cancel_left]

theorem subword_prefix_of_le (T : List α) (i : ℕ) {a b : ℕ} (hab : a ≤ b) :
    subword T i a <+: subword T i b := by
  simp only [subword]
  exact List.take_prefix_take_left hab

theorem subword_take_le (T : List α) (i : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (subword T i b).take a = subword T i a := by
  simp only [subword, List.take_take, Nat.min_eq_left hab]

theorem subword_append_middle (u v w : List α) :
    subword (u ++ (v ++ w)) u.length v.length = v := by
  simp [subword]

theorem subword_append_right_self (u v : List α) :
    subword (u ++ v) u.length v.length = v := by
  simp [subword]

/-- `w` occurs in `T` starting at 0-based position `i`. -/
def IsOccurrence (T w : List α) (i : ℕ) : Prop :=
  i + w.length ≤ T.length ∧ subword T i w.length = w

theorem isOccurrence_iff {T w : List α} {i : ℕ} :
    IsOccurrence T w i ↔ i + w.length ≤ T.length ∧ subword T i w.length = w :=
  Iff.rfl

theorem isOccurrence_subword {T : List α} {i l : ℕ} (h : i + l ≤ T.length) :
    IsOccurrence T (subword T i l) i := by
  refine ⟨by rw [subword_length h]; exact h, ?_⟩
  rw [subword_length h]

theorem isInfix_iff_exists_isOccurrence {T w : List α} :
    w <:+: T ↔ ∃ i, IsOccurrence T w i := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp, ?_⟩
    simp [subword]
  · rintro ⟨i, _, hsub⟩
    rw [← hsub]
    exact subword_isInfix T i w.length

theorem IsOccurrence.isInfix {T w : List α} {i : ℕ} (h : IsOccurrence T w i) : w <:+: T :=
  isInfix_iff_exists_isOccurrence.mpr ⟨i, h⟩

theorem IsOccurrence.take {T w : List α} {i m : ℕ} (h : IsOccurrence T w i)
    (hm : i + w.length ≤ m) : IsOccurrence (T.take m) w i := by
  refine ⟨by rw [List.length_take]; exact le_min hm h.1, ?_⟩
  rw [subword_take hm, h.2]

theorem IsOccurrence.of_take {T w : List α} {i m : ℕ} (h : IsOccurrence (T.take m) w i) :
    IsOccurrence T w i ∧ i + w.length ≤ m := by
  have hm : i + w.length ≤ min m T.length := by simpa [List.length_take] using h.1
  have hle_m : i + w.length ≤ m := (le_min_iff.mp hm).1
  have hle_T : i + w.length ≤ T.length := (le_min_iff.mp hm).2
  refine ⟨⟨hle_T, ?_⟩, hle_m⟩
  rw [← subword_take hle_m]
  exact h.2

theorem isInfix_take_iff_exists_isOccurrence {T w : List α} {m : ℕ} :
    w <:+: T.take m ↔ ∃ i, IsOccurrence T w i ∧ i + w.length ≤ m := by
  rw [isInfix_iff_exists_isOccurrence]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.of_take⟩, fun ⟨i, hi, hm⟩ ↦ ⟨i, hi.take hm⟩⟩

theorem IsOccurrence.append_left {T₁ T₂ w : List α} {i : ℕ} (h : IsOccurrence T₁ w i) :
    IsOccurrence (T₁ ++ T₂) w i := by
  have h1 := h.1
  refine ⟨by simp; omega, ?_⟩
  rw [subword_append_left h1, h.2]

theorem IsOccurrence.append_right {T₁ T₂ w : List α} {i : ℕ} (h : IsOccurrence T₂ w i) :
    IsOccurrence (T₁ ++ T₂) w (T₁.length + i) := by
  have h1 := h.1
  refine ⟨by simp; omega, ?_⟩
  rw [subword_append_right, h.2]

theorem IsOccurrence.of_prefix {T w v : List α} {i : ℕ} (h : IsOccurrence T w i)
    (hv : v <+: w) : IsOccurrence T v i := by
  have hlen : v.length ≤ w.length := hv.length_le
  have h1 := h.1
  refine ⟨by omega, ?_⟩
  have hsub : subword T i v.length = (subword T i w.length).take v.length := by
    simp only [subword, List.take_take, Nat.min_eq_left hlen]
  rw [hsub, h.2]
  exact (List.prefix_iff_eq_take.mp hv).symm

theorem IsOccurrence.of_suffix {T w v : List α} {i : ℕ} (h : IsOccurrence T w i)
    (hv : v <:+ w) : IsOccurrence T v (i + (w.length - v.length)) := by
  have hlen : v.length ≤ w.length := hv.length_le
  have h1 := h.1
  refine ⟨by omega, ?_⟩
  obtain ⟨u, rfl⟩ := hv
  have hu : (u ++ v).length - v.length = u.length := by simp
  rw [hu]
  have hsub := subword_eq_subword_of_eq (T := T) (i := i) (l := (u ++ v).length)
    (a := u.length) (b := v.length) (by simp) h1
  rw [← hsub, h.2]
  simp [subword]

theorem map_isInfix_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f)
    {w T : List α} : w.map f <:+: T.map f ↔ w <:+: T := by
  rw [List.infix_map_iff]
  constructor
  · rintro ⟨l, hl, heq⟩
    have hwl : w = l := List.map_injective_iff.mpr hf heq
    exact hwl ▸ hl
  · exact fun h ↦ ⟨w, h, rfl⟩

end Subwords

section Attractors

variable {α : Type*}

/-- A set `Γ ⊆ {0, …, |T| - 1}` is a `k`-attractor of `T` if every nonempty substring of `T` of
length at most `k` has an occurrence containing some position `p ∈ Γ`
(Definition in Section 1, `main.tex:123-125`). -/
def IsKAttractor (k : ℕ) (T : List α) (Γ : Finset ℕ) : Prop :=
  (∀ p ∈ Γ, p < T.length) ∧
    ∀ w : List α, 1 ≤ w.length → w.length ≤ k → w <:+: T →
      ∃ i, IsOccurrence T w i ∧ ∃ p ∈ Γ, i ≤ p ∧ p < i + w.length

/-- A string attractor of `T` is a `|T|`-attractor, covering all nonempty substrings of `T`
(`main.tex:126`). -/
def IsStringAttractor (T : List α) (Γ : Finset ℕ) : Prop :=
  IsKAttractor T.length T Γ

/-- A sharp `k`-attractor of `T` covers every nonempty substring of `T` of length exactly `k`
(`main.tex:133`). -/
def IsSharpKAttractor (k : ℕ) (T : List α) (Γ : Finset ℕ) : Prop :=
  (∀ p ∈ Γ, p < T.length) ∧
    ∀ w : List α, 1 ≤ w.length → w.length = k → w <:+: T →
      ∃ i, IsOccurrence T w i ∧ ∃ p ∈ Γ, i ≤ p ∧ p < i + w.length

theorem isKAttractor_iff {k : ℕ} {T : List α} {Γ : Finset ℕ} :
    IsKAttractor k T Γ ↔
      (∀ p ∈ Γ, p < T.length) ∧
        ∀ w : List α, 1 ≤ w.length → w.length ≤ k → w <:+: T →
          ∃ i, IsOccurrence T w i ∧ ∃ p ∈ Γ, i ≤ p ∧ p < i + w.length :=
  Iff.rfl

theorem isSharpKAttractor_iff {k : ℕ} {T : List α} {Γ : Finset ℕ} :
    IsSharpKAttractor k T Γ ↔
      (∀ p ∈ Γ, p < T.length) ∧
        ∀ w : List α, 1 ≤ w.length → w.length = k → w <:+: T →
          ∃ i, IsOccurrence T w i ∧ ∃ p ∈ Γ, i ≤ p ∧ p < i + w.length :=
  Iff.rfl

theorem isStringAttractor_iff_isKAttractor {T : List α} {Γ : Finset ℕ} :
    IsStringAttractor T Γ ↔ IsKAttractor T.length T Γ :=
  Iff.rfl

theorem isStringAttractor_iff {T : List α} {Γ : Finset ℕ} :
    IsStringAttractor T Γ ↔
      (∀ p ∈ Γ, p < T.length) ∧
        ∀ w : List α, 1 ≤ w.length → w <:+: T →
          ∃ i, IsOccurrence T w i ∧ ∃ p ∈ Γ, i ≤ p ∧ p < i + w.length := by
  refine and_congr_right fun _ ↦ ⟨fun h w hw1 hinf ↦ h w hw1 hinf.length_le hinf,
    fun h w hw1 _ hinf ↦ h w hw1 hinf⟩

theorem isKAttractor_range (k : ℕ) (T : List α) : IsKAttractor k T (Finset.range T.length) := by
  refine ⟨fun p hp ↦ Finset.mem_range.mp hp, fun w hw1 _ hinf ↦ ?_⟩
  obtain ⟨i, hi⟩ := isInfix_iff_exists_isOccurrence.mp hinf
  exact ⟨i, hi, i, Finset.mem_range.mpr (by have := hi.1; omega), le_rfl, by omega⟩

theorem isStringAttractor_range (T : List α) : IsStringAttractor T (Finset.range T.length) :=
  isKAttractor_range T.length T

theorem isSharpKAttractor_range (k : ℕ) (T : List α) :
    IsSharpKAttractor k T (Finset.range T.length) := by
  refine ⟨fun p hp ↦ Finset.mem_range.mp hp, fun w hw1 _ hinf ↦ ?_⟩
  obtain ⟨i, hi⟩ := isInfix_iff_exists_isOccurrence.mp hinf
  exact ⟨i, hi, i, Finset.mem_range.mpr (by have := hi.1; omega), le_rfl, by omega⟩

theorem IsKAttractor.mono_k {k₁ k₂ : ℕ} {T : List α} {Γ : Finset ℕ}
    (hle : k₁ ≤ k₂) (h : IsKAttractor k₂ T Γ) : IsKAttractor k₁ T Γ :=
  ⟨h.1, fun w hw1 hwk hinf ↦ h.2 w hw1 (hwk.trans hle) hinf⟩

theorem IsKAttractor.toSharp {l k : ℕ} {T : List α} {Γ : Finset ℕ}
    (hle : l ≤ k) (h : IsKAttractor k T Γ) : IsSharpKAttractor l T Γ :=
  ⟨h.1, fun w hw1 hwl hinf ↦ h.2 w hw1 (hwl ▸ hle) hinf⟩

theorem IsKAttractor.mono_set {k : ℕ} {T : List α} {Γ₁ Γ₂ : Finset ℕ}
    (hsub : Γ₁ ⊆ Γ₂) (hbnd : ∀ p ∈ Γ₂, p < T.length) (h : IsKAttractor k T Γ₁) :
    IsKAttractor k T Γ₂ :=
  ⟨hbnd, fun w hw1 hwk hinf ↦ by
    obtain ⟨i, hi, p, hp, hle, hlt⟩ := h.2 w hw1 hwk hinf
    exact ⟨i, hi, p, hsub hp, hle, hlt⟩⟩

theorem isKAttractor_zero (T : List α) : IsKAttractor 0 T ∅ :=
  ⟨by simp, fun _ hw1 hw0 _ ↦ by omega⟩

theorem isSharpKAttractor_zero (T : List α) : IsSharpKAttractor 0 T ∅ :=
  ⟨by simp, fun _ hw1 hw0 _ ↦ by omega⟩

theorem isKAttractor_nil (k : ℕ) : IsKAttractor k ([] : List α) ∅ :=
  ⟨by simp, fun w hw1 _ hinf ↦ by
    have h0 : w.length ≤ 0 := by simpa using hinf.length_le
    omega⟩

theorem isSharpKAttractor_nil (k : ℕ) : IsSharpKAttractor k ([] : List α) ∅ :=
  ⟨by simp, fun w hw1 _ hinf ↦ by
    have h0 : w.length ≤ 0 := by simpa using hinf.length_le
    omega⟩

/-- The minimum size of a `k`-attractor of `T` (`γ_k*`). -/
noncomputable def minKAttractorSize (k : ℕ) (T : List α) : ℕ :=
  sInf { n : ℕ | ∃ Γ : Finset ℕ, IsKAttractor k T Γ ∧ Γ.card = n }

/-- The minimum size of a string attractor of `T` (`γ*`). -/
noncomputable def minStringAttractorSize (T : List α) : ℕ :=
  minKAttractorSize T.length T

/-- The minimum size of a sharp `k`-attractor of `T`. -/
noncomputable def minSharpKAttractorSize (k : ℕ) (T : List α) : ℕ :=
  sInf { n : ℕ | ∃ Γ : Finset ℕ, IsSharpKAttractor k T Γ ∧ Γ.card = n }

theorem exists_minKAttractor (k : ℕ) (T : List α) :
    ∃ Γ : Finset ℕ, IsKAttractor k T Γ ∧ Γ.card = minKAttractorSize k T :=
  Nat.sInf_mem (s := { n : ℕ | ∃ Γ : Finset ℕ, IsKAttractor k T Γ ∧ Γ.card = n })
    ⟨(Finset.range T.length).card, Finset.range T.length, isKAttractor_range k T, rfl⟩

theorem exists_minStringAttractor (T : List α) :
    ∃ Γ : Finset ℕ, IsStringAttractor T Γ ∧ Γ.card = minStringAttractorSize T :=
  exists_minKAttractor T.length T

theorem exists_minSharpKAttractor (k : ℕ) (T : List α) :
    ∃ Γ : Finset ℕ, IsSharpKAttractor k T Γ ∧ Γ.card = minSharpKAttractorSize k T :=
  Nat.sInf_mem (s := { n : ℕ | ∃ Γ : Finset ℕ, IsSharpKAttractor k T Γ ∧ Γ.card = n })
    ⟨(Finset.range T.length).card, Finset.range T.length, isSharpKAttractor_range k T, rfl⟩

theorem minKAttractorSize_le {k : ℕ} {T : List α} {Γ : Finset ℕ} (h : IsKAttractor k T Γ) :
    minKAttractorSize k T ≤ Γ.card :=
  Nat.sInf_le ⟨Γ, h, rfl⟩

theorem minStringAttractorSize_le {T : List α} {Γ : Finset ℕ} (h : IsStringAttractor T Γ) :
    minStringAttractorSize T ≤ Γ.card :=
  minKAttractorSize_le h

theorem minSharpKAttractorSize_le {k : ℕ} {T : List α} {Γ : Finset ℕ}
    (h : IsSharpKAttractor k T Γ) : minSharpKAttractorSize k T ≤ Γ.card :=
  Nat.sInf_le ⟨Γ, h, rfl⟩

@[gcongr]
theorem minKAttractorSize_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (T : List α) :
    minKAttractorSize k₁ T ≤ minKAttractorSize k₂ T := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_minKAttractor k₂ T
  exact hcard ▸ minKAttractorSize_le (hΓ.mono_k h)

theorem minSharpKAttractorSize_le_minKAttractorSize {l k : ℕ} (h : l ≤ k) (T : List α) :
    minSharpKAttractorSize l T ≤ minKAttractorSize k T := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_minKAttractor k T
  exact hcard ▸ minSharpKAttractorSize_le (hΓ.toSharp h)

@[simp] theorem minKAttractorSize_zero (T : List α) : minKAttractorSize 0 T = 0 :=
  Nat.eq_zero_of_le_zero (minKAttractorSize_le (isKAttractor_zero T))

@[simp] theorem minKAttractorSize_nil (k : ℕ) : minKAttractorSize k ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (minKAttractorSize_le (isKAttractor_nil k))

@[simp] theorem minStringAttractorSize_nil : minStringAttractorSize ([] : List α) = 0 :=
  minKAttractorSize_nil 0

@[simp] theorem minSharpKAttractorSize_nil (k : ℕ) :
    minSharpKAttractorSize k ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (minSharpKAttractorSize_le (isSharpKAttractor_nil k))

theorem one_le_minKAttractorSize {k : ℕ} {T : List α} (hk : 1 ≤ k) (hT : T ≠ []) :
    1 ≤ minKAttractorSize k T := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_minKAttractor k T
  rw [← hcard]
  obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil hT
  obtain ⟨_, _, p, hp, _, _⟩ := hΓ.2 [a] le_rfl hk ⟨[], s, rfl⟩
  exact Finset.card_pos.mpr ⟨p, hp⟩

theorem one_le_minStringAttractorSize {T : List α} (hT : T ≠ []) :
    1 ≤ minStringAttractorSize T :=
  one_le_minKAttractorSize (List.length_pos_iff.mpr hT) hT

theorem one_le_minSharpKAttractorSize {k : ℕ} {T : List α} (hk : 1 ≤ k) (hT : k ≤ T.length) :
    1 ≤ minSharpKAttractorSize k T := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_minSharpKAttractor k T
  rw [← hcard]
  have hocc := isOccurrence_subword (T := T) (i := 0) (l := k) (by omega)
  have hlen : (subword T 0 k).length = k := subword_length (by omega)
  obtain ⟨_, _, p, hp, _, _⟩ := hΓ.2 (subword T 0 k) (by omega) hlen hocc.isInfix
  exact Finset.card_pos.mpr ⟨p, hp⟩

/-- Mapping a string along an injective alphabet map preserves `IsKAttractor`. -/
theorem isKAttractor_map_iff {β : Type*} {k : ℕ} {f : α → β} (hf : Function.Injective f)
    {T : List α} {Γ : Finset ℕ} :
    IsKAttractor k (T.map f) Γ ↔ IsKAttractor k T Γ := by
  have hocc : ∀ (w : List α) (i : ℕ), IsOccurrence (T.map f) (w.map f) i ↔ IsOccurrence T w i := by
    intro w i
    simp only [IsOccurrence, List.length_map, subword_map]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ List.map_injective_iff.mpr hf h, congrArg (List.map f)⟩
  constructor
  · rintro ⟨hbnd, hcov⟩
    refine ⟨by simpa using hbnd, fun w hw1 hwk hinf ↦ ?_⟩
    obtain ⟨i, hi, p, hp, hle, hlt⟩ := hcov (w.map f) (by simpa) (by simpa) (hinf.map f)
    exact ⟨i, (hocc w i).mp hi, p, hp, hle, by simpa using hlt⟩
  · rintro ⟨hbnd, hcov⟩
    refine ⟨by simpa using hbnd, fun w hw1 hwk hinf ↦ ?_⟩
    obtain ⟨i, hi⟩ := isInfix_iff_exists_isOccurrence.mp hinf
    have hw_eq : w = (subword T i w.length).map f := by rw [← subword_map, hi.2]
    have hlen : (subword T i w.length).length = w.length :=
      subword_length (by simpa using hi.1)
    obtain ⟨j, hj, p, hp, hle, hlt⟩ :=
      hcov (subword T i w.length) (by omega) (by omega) (subword_isInfix T i w.length)
    refine ⟨j, ?_, p, hp, hle, by omega⟩
    rw [hw_eq]
    exact (hocc _ j).mpr hj

/-- Mapping a string along an injective alphabet map preserves `IsSharpKAttractor`. -/
theorem isSharpKAttractor_map_iff {β : Type*} {k : ℕ} {f : α → β} (hf : Function.Injective f)
    {T : List α} {Γ : Finset ℕ} :
    IsSharpKAttractor k (T.map f) Γ ↔ IsSharpKAttractor k T Γ := by
  have hocc : ∀ (w : List α) (i : ℕ), IsOccurrence (T.map f) (w.map f) i ↔ IsOccurrence T w i := by
    intro w i
    simp only [IsOccurrence, List.length_map, subword_map]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ List.map_injective_iff.mpr hf h, congrArg (List.map f)⟩
  constructor
  · rintro ⟨hbnd, hcov⟩
    refine ⟨by simpa using hbnd, fun w hw1 hwk hinf ↦ ?_⟩
    obtain ⟨i, hi, p, hp, hle, hlt⟩ := hcov (w.map f) (by simpa) (by simpa) (hinf.map f)
    exact ⟨i, (hocc w i).mp hi, p, hp, hle, by simpa using hlt⟩
  · rintro ⟨hbnd, hcov⟩
    refine ⟨by simpa using hbnd, fun w hw1 hwk hinf ↦ ?_⟩
    obtain ⟨i, hi⟩ := isInfix_iff_exists_isOccurrence.mp hinf
    have hw_eq : w = (subword T i w.length).map f := by rw [← subword_map, hi.2]
    have hlen : (subword T i w.length).length = w.length :=
      subword_length (by simpa using hi.1)
    obtain ⟨j, hj, p, hp, hle, hlt⟩ :=
      hcov (subword T i w.length) (by omega) (by omega) (subword_isInfix T i w.length)
    refine ⟨j, ?_, p, hp, hle, by omega⟩
    rw [hw_eq]
    exact (hocc _ j).mpr hj

/-- Mapping along an injective alphabet map preserves `minKAttractorSize`. -/
theorem minKAttractorSize_map {β : Type*} (k : ℕ) {f : α → β} (hf : Function.Injective f)
    (T : List α) : minKAttractorSize k (T.map f) = minKAttractorSize k T := by
  simp only [minKAttractorSize, isKAttractor_map_iff hf]

/-- Mapping along an injective alphabet map preserves `minSharpKAttractorSize`. -/
theorem minSharpKAttractorSize_map {β : Type*} (k : ℕ) {f : α → β} (hf : Function.Injective f)
    (T : List α) : minSharpKAttractorSize k (T.map f) = minSharpKAttractorSize k T := by
  simp only [minSharpKAttractorSize, isSharpKAttractor_map_iff hf]

end Attractors

section SubstringComplexity

variable {α : Type*} [DecidableEq α]

/-- The finite set of all distinct substrings of `T` of length `l`. -/
def distinctSubwords (l : ℕ) (T : List α) : Finset (List α) :=
  (Finset.range (T.length + 1 - l)).image (fun i ↦ subword T i l)

theorem mem_distinctSubwords_iff {l : ℕ} {T w : List α} :
    w ∈ distinctSubwords l T ↔ w.length = l ∧ w <:+: T := by
  simp only [distinctSubwords, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hle : i + l ≤ T.length := by omega
    exact ⟨subword_length hle, subword_isInfix T i l⟩
  · rintro ⟨hwl, hinf⟩
    obtain ⟨i, hi⟩ := isInfix_iff_exists_isOccurrence.mp hinf
    refine ⟨i, by have := hi.1; omega, ?_⟩
    rw [← hwl, hi.2]

/-- **Lemma `lemma:RelSubCom` (Relation to Substring Complexity, `main.tex:574-581`)**,
multiplicative form: if `Γ` is a sharp `l`-attractor of `T` (`l ≥ 1`), then the number of
distinct substrings of `T` of length `l` is at most `l * |Γ|`. -/
theorem card_distinctSubwords_le_mul_card_of_isSharpKAttractor {l : ℕ} (hl : 1 ≤ l)
    {T : List α} {Γ : Finset ℕ} (hΓ : IsSharpKAttractor l T Γ) :
    (distinctSubwords l T).card ≤ l * Γ.card := by
  let S : Finset (ℕ × ℕ) := Γ ×ˢ Finset.range l
  let f : ℕ × ℕ → List α := fun pq ↦ subword T (pq.1 - pq.2) l
  have hsub : distinctSubwords l T ⊆ S.image f := by
    intro w hw
    rw [mem_distinctSubwords_iff] at hw
    obtain ⟨i, hi, p, hp, hip, hpi⟩ := hΓ.2 w (by omega) hw.1 hw.2
    rw [Finset.mem_image]
    refine ⟨(p, p - i), Finset.mem_product.mpr ⟨hp, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    change subword T (p - (p - i)) l = w
    have hpi' : p - (p - i) = i := by omega
    rw [hpi', ← hw.1, hi.2]
  calc
    (distinctSubwords l T).card ≤ (S.image f).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = Γ.card * l := by simp [S, Finset.card_product]
    _ = l * Γ.card := Nat.mul_comm _ _

/-- **Lemma `lemma:RelSubCom` (`main.tex:574-581`)**, ceiling form for sharp `l`-attractors:
any sharp `l`-attractor of `T` has size at least `⌈x / l⌉ = (x + l - 1) / l`. -/
theorem ceil_div_le_card_of_isSharpKAttractor {l : ℕ} (hl : 1 ≤ l)
    {T : List α} {Γ : Finset ℕ} (hΓ : IsSharpKAttractor l T Γ) :
    ((distinctSubwords l T).card + l - 1) / l ≤ Γ.card := by
  have h := card_distinctSubwords_le_mul_card_of_isSharpKAttractor hl hΓ
  have h1 : (distinctSubwords l T).card + l - 1 < l * (Γ.card + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : ((distinctSubwords l T).card + l - 1) / l < Γ.card + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
  omega

/-- **Lemma `lemma:RelSubCom` (`main.tex:574-581`)**, ceiling form for `l'`-attractors with
`l' ≥ l`. -/
theorem ceil_div_le_card_of_isKAttractor {l l' : ℕ} (hl : 1 ≤ l) (hll' : l ≤ l')
    {T : List α} {Γ : Finset ℕ} (hΓ : IsKAttractor l' T Γ) :
    ((distinctSubwords l T).card + l - 1) / l ≤ Γ.card :=
  ceil_div_le_card_of_isSharpKAttractor hl (hΓ.toSharp hll')

/-- **Lemma `lemma:RelSubCom` (`main.tex:574-581`)**, real-ceiling form `⌈x / l⌉₊ ≤ |Γ|`. -/
theorem natCeil_div_le_card_of_isKAttractor {l l' : ℕ} (hl : 1 ≤ l) (hll' : l ≤ l')
    {T : List α} {Γ : Finset ℕ} (hΓ : IsKAttractor l' T Γ) :
    Nat.ceil (((distinctSubwords l T).card : ℝ) / (l : ℝ)) ≤ Γ.card := by
  rw [Nat.ceil_le]
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  rw [div_le_iff₀ hlpos]
  have h := card_distinctSubwords_le_mul_card_of_isSharpKAttractor hl (hΓ.toSharp hll')
  have h' : ((distinctSubwords l T).card : ℝ) ≤ (l : ℝ) * (Γ.card : ℝ) := by exact_mod_cast h
  linarith

end SubstringComplexity

section OnlineAlgorithms

variable {α : Type*}

/-- A deterministic online algorithm for the attractor problem (`main.tex:210-227`): given the
prefix `p` revealed before the current step and the newly revealed symbol `c`, `decideMark p c`
decides irreversibly whether to mark position `p.length`. -/
@[ext]
structure OnlineAttractorAlg (α : Type*) where
  /-- Decision whether to mark position `p.length` upon reading `c` after prefix `p`. -/
  decideMark : List α → α → Bool

/-- The set of 0-based positions marked by online algorithm `A` on input string `T`. -/
def OnlineAttractorAlg.run (A : OnlineAttractorAlg α) (T : List α) : Finset ℕ :=
  (Finset.range T.length).filter (fun i ↦
    if h : i < T.length then A.decideMark (T.take i) T[i] else false)

theorem OnlineAttractorAlg.mem_run_iff (A : OnlineAttractorAlg α) {T : List α} {i : ℕ} :
    i ∈ A.run T ↔ ∃ h : i < T.length, A.decideMark (T.take i) T[i] = true := by
  simp only [OnlineAttractorAlg.run, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hdec⟩
    simp only [hi, ↓reduceDIte] at hdec
    exact ⟨hi, hdec⟩
  · rintro ⟨hi, hdec⟩
    exact ⟨hi, by simp only [hi, ↓reduceDIte]; exact hdec⟩

theorem OnlineAttractorAlg.run_subset_range (A : OnlineAttractorAlg α) (T : List α) :
    ∀ p ∈ A.run T, p < T.length := by
  intro p hp
  exact (A.mem_run_iff.mp hp).1

/-- Prefix consistency of deterministic online algorithms: the markings on `T.take m` are exactly
the markings on `T` strictly before `m`. -/
theorem OnlineAttractorAlg.run_take (A : OnlineAttractorAlg α) (T : List α) (m : ℕ) :
    A.run (T.take m) = (A.run T).filter (· < m) := by
  ext i
  simp only [Finset.mem_filter, OnlineAttractorAlg.mem_run_iff, List.length_take]
  constructor
  · rintro ⟨hi, hdec⟩
    have him : i < m := (lt_min_iff.mp hi).1
    have hiT : i < T.length := (lt_min_iff.mp hi).2
    refine ⟨⟨hiT, ?_⟩, him⟩
    rw [List.take_take, Nat.min_eq_left him.le, List.getElem_take] at hdec
    exact hdec
  · rintro ⟨⟨hiT, hdec⟩, him⟩
    refine ⟨lt_min him hiT, ?_⟩
    rw [List.take_take, Nat.min_eq_left him.le, List.getElem_take]
    exact hdec

theorem OnlineAttractorAlg.run_append_filter (A : OnlineAttractorAlg α) (T₁ T₂ : List α) :
    (A.run (T₁ ++ T₂)).filter (· < T₁.length) = A.run T₁ := by
  rw [← A.run_take (T₁ ++ T₂) T₁.length, List.take_left]

theorem OnlineAttractorAlg.card_run_take_le (A : OnlineAttractorAlg α) (T : List α) (m : ℕ) :
    (A.run (T.take m)).card ≤ (A.run T).card := by
  rw [A.run_take]
  exact Finset.card_filter_le _ _

theorem OnlineAttractorAlg.card_run_append_ge (A : OnlineAttractorAlg α) (T₁ T₂ : List α) :
    (A.run T₁).card ≤ (A.run (T₁ ++ T₂)).card := by
  simpa [List.take_left] using A.card_run_take_le (T₁ ++ T₂) T₁.length

/-- Validity of an online algorithm for the online `k`-attractor problem (`main.tex:222-227`). -/
def OnlineAttractorAlg.IsValidKAttractor (A : OnlineAttractorAlg α) (k : ℕ) : Prop :=
  ∀ T : List α, IsKAttractor k T (A.run T)

/-- Validity of an online algorithm for the online string attractor problem (`main.tex:230`). -/
def OnlineAttractorAlg.IsValidStringAttractor (A : OnlineAttractorAlg α) : Prop :=
  ∀ T : List α, IsStringAttractor T (A.run T)

/-- Validity of an online algorithm for the online sharp `k`-attractor problem (`main.tex:253`). -/
def OnlineAttractorAlg.IsValidSharpKAttractor (A : OnlineAttractorAlg α) (k : ℕ) : Prop :=
  ∀ T : List α, IsSharpKAttractor k T (A.run T)

theorem OnlineAttractorAlg.isValidKAttractor_iff {A : OnlineAttractorAlg α} {k : ℕ} :
    A.IsValidKAttractor k ↔ ∀ T : List α, IsKAttractor k T (A.run T) :=
  Iff.rfl

theorem OnlineAttractorAlg.isValidStringAttractor_iff {A : OnlineAttractorAlg α} :
    A.IsValidStringAttractor ↔ ∀ T : List α, IsStringAttractor T (A.run T) :=
  Iff.rfl

theorem OnlineAttractorAlg.isValidSharpKAttractor_iff {A : OnlineAttractorAlg α} {k : ℕ} :
    A.IsValidSharpKAttractor k ↔ ∀ T : List α, IsSharpKAttractor k T (A.run T) :=
  Iff.rfl

theorem OnlineAttractorAlg.isValidKAttractor_iff_prefixes {A : OnlineAttractorAlg α} {k : ℕ} :
    A.IsValidKAttractor k ↔
      ∀ (T : List α) (j : ℕ), j ≤ T.length →
        IsKAttractor k (T.take j) ((A.run T).filter (· < j)) :=
  ⟨fun h T j _ ↦ by rw [← A.run_take]; exact h (T.take j),
   fun h T ↦ by
    have hT := h T T.length le_rfl
    rw [← A.run_take, List.take_length] at hT
    exact hT⟩

/-- An online algorithm `A` is `c`-competitive for the online `k`-attractor problem
(`main.tex:216-218`). -/
def IsCompetitiveK (k : ℕ) (c : ℝ) (A : OnlineAttractorAlg α) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ T : List α, ((A.run T).card : ℝ) ≤ c * (minKAttractorSize k T : ℝ) + a

/-- Strict `c`-competitiveness (`a = 0`, `main.tex:219`) for the online `k`-attractor problem. -/
def IsStrictlyCompetitiveK (k : ℕ) (c : ℝ) (A : OnlineAttractorAlg α) : Prop :=
  ∀ T : List α, ((A.run T).card : ℝ) ≤ c * (minKAttractorSize k T : ℝ)

/-- An online algorithm `A` is `c`-competitive for the online sharp `k`-attractor problem. -/
def IsCompetitiveSharpK (k : ℕ) (c : ℝ) (A : OnlineAttractorAlg α) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ T : List α, ((A.run T).card : ℝ) ≤ c * (minSharpKAttractorSize k T : ℝ) + a

/-- Strict `c`-competitiveness for the online sharp `k`-attractor problem. -/
def IsStrictlyCompetitiveSharpK (k : ℕ) (c : ℝ) (A : OnlineAttractorAlg α) : Prop :=
  ∀ T : List α, ((A.run T).card : ℝ) ≤ c * (minSharpKAttractorSize k T : ℝ)

theorem IsStrictlyCompetitiveK.toIsCompetitiveK {k : ℕ} {c : ℝ} {A : OnlineAttractorAlg α}
    (h : IsStrictlyCompetitiveK k c A) : IsCompetitiveK k c A :=
  ⟨0, le_rfl, fun T ↦ by simpa using h T⟩

theorem IsStrictlyCompetitiveSharpK.toIsCompetitiveSharpK {k : ℕ} {c : ℝ}
    {A : OnlineAttractorAlg α} (h : IsStrictlyCompetitiveSharpK k c A) :
    IsCompetitiveSharpK k c A :=
  ⟨0, le_rfl, fun T ↦ by simpa using h T⟩

theorem isCompetitiveK_iff {k : ℕ} {c : ℝ} {A : OnlineAttractorAlg α} :
    IsCompetitiveK k c A ↔
      ∃ a : ℝ, 0 ≤ a ∧ ∀ T : List α, ((A.run T).card : ℝ) ≤ c * (minKAttractorSize k T : ℝ) + a :=
  Iff.rfl

theorem isStrictlyCompetitiveK_iff {k : ℕ} {c : ℝ} {A : OnlineAttractorAlg α} :
    IsStrictlyCompetitiveK k c A ↔
      ∀ T : List α, ((A.run T).card : ℝ) ≤ c * (minKAttractorSize k T : ℝ) :=
  Iff.rfl

theorem isCompetitiveSharpK_iff {k : ℕ} {c : ℝ} {A : OnlineAttractorAlg α} :
    IsCompetitiveSharpK k c A ↔
      ∃ a : ℝ, 0 ≤ a ∧
        ∀ T : List α, ((A.run T).card : ℝ) ≤ c * (minSharpKAttractorSize k T : ℝ) + a :=
  Iff.rfl

theorem isStrictlyCompetitiveSharpK_iff {k : ℕ} {c : ℝ} {A : OnlineAttractorAlg α} :
    IsStrictlyCompetitiveSharpK k c A ↔
      ∀ T : List α, ((A.run T).card : ℝ) ≤ c * (minSharpKAttractorSize k T : ℝ) :=
  Iff.rfl

end OnlineAlgorithms

end Papers.arxiv_2407_15599
