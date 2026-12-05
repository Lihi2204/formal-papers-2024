module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Donato, "Improved Asymptotic Runtime
   of Gotzmann's Decomposition", arXiv:2405.12886, https://arxiv.org/abs/2405.12886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2405_12886.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Macaulay's Shadow Theorem and Partition Stabilization

This module proves the combinatorial engine behind Macaulay's characterization of Hilbert
polynomials (`main.tex:46-48`), entirely unconditionally under standard Lean axioms:

- `monomSet m d`: the finite set of degree-`d` exponent vectors in `m` variables.
- `monomLexLt`: lexicographic strict order on `Fin m →₀ ℕ` (larger exponent in the earliest
  differing coordinate is lex-larger).
- `upperShadow`: multiplying a set of degree-`d` monomials by all variables `x₀, ..., x_{m-1}`.
- `initialLexSegment`: the `k` lex-largest monomials of degree `d`.
- `macaulay_shadow_theorem`: among all subsets of `monomSet m d` of a fixed cardinality, the
  initial lex-segment minimizes `|(upperShadow A)|`, proved via variable compression and
  all-compressed non-lex-segment swaps.
- `finalLexSegment_gotzmann`: exact Gotzmann polynomial formula for the size of a proper final
  lex-segment and its degree-`(d + 1)` complement shadow.
- `gotzmannNatVal_strictMono_lex` and `exists_stabilizes_of_partitionLex_antitone`: strict
  lex-monotonicity of Gotzmann values and well-foundedness of lex order on Gotzmann partitions.
-/

public section

namespace Papers.arxiv_2405_12886

/-! ## Monomials, Lex Order, and Initial Lex-Segments -/

/-- The finite set of degree-`d` monomials in `m` variables (`Fin m →₀ ℕ` with sum `d`). -/
def monomSet (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  (Finset.univ : Finset (Fin m)).finsuppAntidiag d

/-- Membership in `monomSet m d` is equivalent to coordinate sum equal to `d`. -/
theorem mem_monomSet_iff {m d : ℕ} {α : Fin m →₀ ℕ} :
    α ∈ monomSet m d ↔ ∑ i : Fin m, α i = d := by
  simp [monomSet, Finset.mem_finsuppAntidiag]

/-- Cardinality of `monomSet m d` equals `m.multichoose d`. -/
theorem card_monomSet_eq_multichoose (m d : ℕ) :
    (monomSet m d).card = m.multichoose d := by
  simp [monomSet, Finset.card_finsuppAntidiag_nat_eq_multichoose]

/-- For `m = n + 1`, the cardinality of `monomSet (n + 1) d` equals `(d + n).choose n`. -/
theorem card_monomSet_succ (n d : ℕ) :
    (monomSet (n + 1) d).card = (d + n).choose n := by
  rw [card_monomSet_eq_multichoose, Nat.multichoose_eq,
    show n + 1 + d - 1 = d + n by omega, ← Nat.choose_symm_add, add_comm]

/-- Strict lexicographic order on `Fin m →₀ ℕ`: `α <ₗ β` iff at the smallest index `k` where
`α k ≠ β k`, we have `α k < β k`. -/
@[expose]
def monomLexLt {m : ℕ} (α β : Fin m →₀ ℕ) : Prop :=
  ∃ k : Fin m, (∀ i : Fin m, i < k → α i = β i) ∧ α k < β k

/-- Decidability of `monomLexLt`. -/
instance instDecidableMonomLexLt {m : ℕ} (α β : Fin m →₀ ℕ) :
    Decidable (monomLexLt α β) :=
  inferInstanceAs (Decidable (∃ k : Fin m, (∀ i : Fin m, i < k → α i = β i) ∧ α k < β k))

/-- Irreflexivity of `monomLexLt`. -/
theorem monomLexLt_irrefl {m : ℕ} (α : Fin m →₀ ℕ) : ¬ monomLexLt α α := by
  rintro ⟨k, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- Asymmetry of `monomLexLt`. -/
theorem monomLexLt_asymm {m : ℕ} {α β : Fin m →₀ ℕ} (h : monomLexLt α β) : ¬ monomLexLt β α := by
  rintro ⟨k₁, heq₁, hlt₁⟩
  rcases h with ⟨k₂, heq₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := heq₂ k₁ hlt; omega
  · omega
  · have := heq₁ k₂ hgt; omega

/-- Transitivity of `monomLexLt`. -/
theorem monomLexLt_trans {m : ℕ} {α β γ : Fin m →₀ ℕ}
    (h₁ : monomLexLt α β) (h₂ : monomLexLt β γ) : monomLexLt α γ := by
  rcases h₁ with ⟨k₁, heq₁, hlt₁⟩
  rcases h₂ with ⟨k₂, heq₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i (lt_trans hi hlt)), ?_⟩
    rw [← heq₂ k₁ hlt]; exact hlt₁
  · exact ⟨k₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i hi), lt_trans hlt₁ hlt₂⟩
  · refine ⟨k₂, fun i hi ↦ (heq₁ i (lt_trans hi hgt)).trans (heq₂ i hi), ?_⟩
    rw [heq₁ k₂ hgt]; exact hlt₂

/-- Trichotomy of `monomLexLt`. -/
theorem monomLexLt_trichotomy {m : ℕ} (α β : Fin m →₀ ℕ) :
    monomLexLt α β ∨ α = β ∨ monomLexLt β α := by
  by_cases h : α = β
  · exact Or.inr (Or.inl h)
  · have hex : ∃ k : Fin m, α k ≠ β k := by
      by_contra hall
      push Not at hall
      exact h (Finsupp.ext hall)
    classical
    let s : Finset (Fin m) := Finset.univ.filter fun k ↦ α k ≠ β k
    have hs : s.Nonempty := by
      rcases hex with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ : Fin m := s.min' hs
    have hk₀_ne : α k₀ ≠ β k₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hlt_eq : ∀ i : Fin m, i < k₀ → α i = β i := by
      intro i hi
      by_contra hne
      have him : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact not_le_of_gt hi (Finset.min'_le s i him)
    rcases lt_or_gt_of_ne hk₀_ne with hlt | hgt
    · exact Or.inl ⟨k₀, hlt_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨k₀, fun i hi ↦ (hlt_eq i hi).symm, hgt⟩)

/-- Adding the same exponent vector preserves `monomLexLt`. -/
theorem monomLexLt_add_right {m : ℕ} {α β : Fin m →₀ ℕ} (γ : Fin m →₀ ℕ)
    (h : monomLexLt α β) : monomLexLt (α + γ) (β + γ) := by
  rcases h with ⟨k, heq, hlt⟩
  exact ⟨k, fun i hi ↦ by simp [heq i hi], by simp; omega⟩

/-- The upper shadow of a set `A` of monomials: all products `x_i · m` for `m ∈ A`. -/
noncomputable def upperShadow {m : ℕ} (A : Finset (Fin m →₀ ℕ)) : Finset (Fin m →₀ ℕ) :=
  A.biUnion fun α ↦ Finset.univ.image fun i : Fin m ↦ α + Finsupp.single i 1

/-- Membership in `upperShadow A`. -/
theorem mem_upperShadow_iff {m : ℕ} {A : Finset (Fin m →₀ ℕ)} {β : Fin m →₀ ℕ} :
    β ∈ upperShadow A ↔ ∃ α ∈ A, ∃ i : Fin m, α + Finsupp.single i 1 = β := by
  simp [upperShadow]

/-- The upper shadow of a subset of `monomSet m d` lies in `monomSet m (d + 1)`. -/
theorem upperShadow_subset_monomSet {m d : ℕ} {A : Finset (Fin m →₀ ℕ)}
    (hA : A ⊆ monomSet m d) : upperShadow A ⊆ monomSet m (d + 1) := by
  intro β hβ
  rcases mem_upperShadow_iff.mp hβ with ⟨α, hα, i, rfl⟩
  rw [mem_monomSet_iff]
  have hsum := mem_monomSet_iff.mp (hA hα)
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hsum,
    Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The upper shadow of the empty set is empty. -/
@[simp]
theorem upperShadow_empty {m : ℕ} : upperShadow (∅ : Finset (Fin m →₀ ℕ)) = ∅ := by
  simp [upperShadow]

/-- Monotonicity of `upperShadow`. -/
theorem upperShadow_mono {m : ℕ} {A B : Finset (Fin m →₀ ℕ)} (h : A ⊆ B) :
    upperShadow A ⊆ upperShadow B :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- The lex-rank of `α` in `monomSet m d`: the number of degree-`d` monomials strictly lex-larger
than `α`. Thus the lex-largest monomial has rank `0`. -/
def lexRank (m d : ℕ) (α : Fin m →₀ ℕ) : ℕ :=
  ((monomSet m d).filter fun β ↦ monomLexLt α β).card

/-- Strict anti-monotonicity of `lexRank` on `monomSet m d`. -/
theorem lexRank_lt_of_monomLexLt {m d : ℕ} {α β : Fin m →₀ ℕ}
    (hβ : β ∈ monomSet m d) (hlt : monomLexLt α β) :
    lexRank m d β < lexRank m d α := by
  unfold lexRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun γ hγ ↦ ?_, ?_⟩
  · rw [Finset.mem_filter] at hγ ⊢
    exact ⟨hγ.1, monomLexLt_trans hlt hγ.2⟩
  · intro heq
    have hmem : β ∈ (monomSet m d).filter (fun γ ↦ monomLexLt α γ) :=
      Finset.mem_filter.mpr ⟨hβ, hlt⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact monomLexLt_irrefl β hmem.2

/-- Characterization of `monomLexLt` in terms of `lexRank` on `monomSet m d`. -/
theorem monomLexLt_iff_lexRank_gt {m d : ℕ} {α β : Fin m →₀ ℕ}
    (hα : α ∈ monomSet m d) (hβ : β ∈ monomSet m d) :
    monomLexLt α β ↔ lexRank m d β < lexRank m d α := by
  constructor
  · exact lexRank_lt_of_monomLexLt hβ
  · intro hlt
    rcases monomLexLt_trichotomy α β with h | rfl | h
    · exact h
    · exact absurd hlt (Nat.lt_irrefl _)
    · exact absurd (lexRank_lt_of_monomLexLt hα h) (not_lt_of_gt hlt)

/-- Injectivity of `lexRank m d` on `monomSet m d`. -/
theorem lexRank_injOn (m d : ℕ) : Set.InjOn (lexRank m d) (monomSet m d : Set (Fin m →₀ ℕ)) := by
  intro α hα β hβ heq
  rcases monomLexLt_trichotomy α β with h | h | h
  · exact absurd (lexRank_lt_of_monomLexLt hβ h) (by omega)
  · exact h
  · exact absurd (lexRank_lt_of_monomLexLt hα h) (by omega)

/-- Every `α ∈ monomSet m d` has `lexRank m d α < (monomSet m d).card`. -/
theorem lexRank_lt_card {m d : ℕ} {α : Fin m →₀ ℕ} (hα : α ∈ monomSet m d) :
    lexRank m d α < (monomSet m d).card := by
  unfold lexRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
  have hmem : α ∈ (monomSet m d).filter (fun β ↦ monomLexLt α β) := by rwa [heq]
  exact monomLexLt_irrefl α (Finset.mem_filter.mp hmem).2

/-- The image of `monomSet m d` under `lexRank m d` is `Finset.range (monomSet m d).card`. -/
theorem image_lexRank_eq_range (m d : ℕ) :
    (monomSet m d).image (lexRank m d) = Finset.range (monomSet m d).card := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨α, hα, rfl⟩
    exact Finset.mem_range.mpr (lexRank_lt_card hα)
  · rw [Finset.card_image_of_injOn (lexRank_injOn m d), Finset.card_range]

/-- An initial lex-segment in `monomSet m d`: upward-closed under `monomLexLt`. -/
def IsInitialLexSegment (m d : ℕ) (L : Finset (Fin m →₀ ℕ)) : Prop :=
  L ⊆ monomSet m d ∧ ∀ α ∈ L, ∀ β ∈ monomSet m d, monomLexLt α β → β ∈ L

/-- Characterization of `IsInitialLexSegment`. -/
theorem isInitialLexSegment_iff (m d : ℕ) (L : Finset (Fin m →₀ ℕ)) :
    IsInitialLexSegment m d L ↔
      L ⊆ monomSet m d ∧ ∀ α ∈ L, ∀ β ∈ monomSet m d, monomLexLt α β → β ∈ L :=
  Iff.rfl

/-- The canonical initial lex-segment of size `k` in `monomSet m d` (the `k` lex-largest
degree-`d` monomials). -/
def initialLexSegment (m d k : ℕ) : Finset (Fin m →₀ ℕ) :=
  (monomSet m d).filter fun α ↦ lexRank m d α < k

/-- `initialLexSegment m d k` is an initial lex-segment. -/
theorem isInitialLexSegment_initialLexSegment (m d k : ℕ) :
    IsInitialLexSegment m d (initialLexSegment m d k) := by
  refine ⟨Finset.filter_subset _ _, fun α hα β hβ hlt ↦ ?_⟩
  rw [initialLexSegment, Finset.mem_filter] at hα ⊢
  exact ⟨hβ, lt_trans (lexRank_lt_of_monomLexLt hβ hlt) hα.2⟩

/-- Cardinality of `initialLexSegment m d k` equals `k` whenever `k ≤ (monomSet m d).card`. -/
theorem card_initialLexSegment {m d k : ℕ} (hk : k ≤ (monomSet m d).card) :
    (initialLexSegment m d k).card = k := by
  have himg : (initialLexSegment m d k).image (lexRank m d) = Finset.range k := by
    ext r
    simp only [Finset.mem_image, initialLexSegment, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨α, ⟨_, hlt⟩, rfl⟩; exact hlt
    · intro hr
      have hr' : r ∈ Finset.range (monomSet m d).card := Finset.mem_range.mpr (lt_of_lt_of_le hr hk)
      rw [← image_lexRank_eq_range m d, Finset.mem_image] at hr'
      rcases hr' with ⟨α, hα, rfl⟩
      exact ⟨α, ⟨hα, hr⟩, rfl⟩
  have hinj : Set.InjOn (lexRank m d) (initialLexSegment m d k : Set (Fin m →₀ ℕ)) :=
    (lexRank_injOn m d).mono (Finset.filter_subset _ _)
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

/-- Uniqueness of initial lex-segments of a given cardinality. -/
theorem eq_initialLexSegment_of_isInitialLexSegment {m d : ℕ} {L : Finset (Fin m →₀ ℕ)}
    (hL : IsInitialLexSegment m d L) :
    L = initialLexSegment m d L.card := by
  have hcard_le : L.card ≤ (monomSet m d).card := Finset.card_le_card hL.1
  suffices hsub : L ⊆ initialLexSegment m d L.card by
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_initialLexSegment hcard_le])
  intro α hα
  rw [initialLexSegment, Finset.mem_filter]
  refine ⟨hL.1 hα, ?_⟩
  have hflt : (monomSet m d).filter (fun β ↦ monomLexLt α β) ⊂ L := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun β hβ ↦ ?_, fun heq ↦ ?_⟩
    · rw [Finset.mem_filter] at hβ
      exact hL.2 α hα β hβ.1 hβ.2
    · have : α ∈ (monomSet m d).filter (fun β ↦ monomLexLt α β) := by rwa [heq]
      exact monomLexLt_irrefl α (Finset.mem_filter.mp this).2
  exact Finset.card_lt_card hflt

/-- Two initial lex-segments are comparable by inclusion. -/
theorem isInitialLexSegment_subset_or_subset {m d : ℕ} {L₁ L₂ : Finset (Fin m →₀ ℕ)}
    (h₁ : IsInitialLexSegment m d L₁) (h₂ : IsInitialLexSegment m d L₂) :
    L₁ ⊆ L₂ ∨ L₂ ⊆ L₁ := by
  rw [eq_initialLexSegment_of_isInitialLexSegment h₁,
    eq_initialLexSegment_of_isInitialLexSegment h₂]
  rcases le_total L₁.card L₂.card with hle | hle
  · exact Or.inl fun α hα ↦ by
      rw [initialLexSegment, Finset.mem_filter] at hα ⊢
      exact ⟨hα.1, lt_of_lt_of_le hα.2 hle⟩
  · exact Or.inr fun α hα ↦ by
      rw [initialLexSegment, Finset.mem_filter] at hα ⊢
      exact ⟨hα.1, lt_of_lt_of_le hα.2 hle⟩

/-! ## Upper Shadow of an Initial Lex-Segment -/

/-- The upper shadow of an initial lex-segment is again an initial lex-segment. -/
theorem isInitialLexSegment_upperShadow {m d : ℕ} {L : Finset (Fin m →₀ ℕ)}
    (hL : IsInitialLexSegment m d L) :
    IsInitialLexSegment m (d + 1) (upperShadow L) := by
  refine ⟨upperShadow_subset_monomSet hL.1, fun y hy z hz hlt ↦ ?_⟩
  rcases mem_upperShadow_iff.mp hy with ⟨a, ha, i, rfl⟩
  have ha_mem : a ∈ monomSet m d := hL.1 ha
  have hz_sum : ∑ r : Fin m, z r = d + 1 := mem_monomSet_iff.mp hz
  have ha_sum : ∑ r : Fin m, a r = d := mem_monomSet_iff.mp ha_mem
  by_cases hzi : 0 < z i
  · -- Subtract `e_i` from `z`; `z - e_i >ₗ a` so `z - e_i ∈ L`.
    let b : Fin m →₀ ℕ := z - Finsupp.single i 1
    have hbz : b + Finsupp.single i 1 = z := by
      ext r
      by_cases hr : r = i
      · subst hr; simp [b]; omega
      · simp [b, hr]
    have hb_mem : b ∈ monomSet m d := by
      rw [mem_monomSet_iff]
      have h1 := congrArg (fun f : Fin m →₀ ℕ ↦ ∑ r : Fin m, f r) hbz
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
        Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
      omega
    have hba : monomLexLt a b := by
      rw [← hbz] at hlt
      rcases hlt with ⟨k, heq, hkl⟩
      refine ⟨k, fun r hr ↦ ?_, ?_⟩
      · have := heq r hr
        simp only [Finsupp.coe_add, Pi.add_apply] at this
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply] at hkl
        omega
    exact mem_upperShadow_iff.mpr ⟨b, hL.2 a ha b hb_mem hba, i, hbz⟩
  · -- `z i = 0`; subtract `e_r₀` where `r₀` is the largest index with `z r₀ > 0`.
    have hzi0 : z i = 0 := by omega
    rcases hlt with ⟨k, heq, hkl⟩
    have hki : k < i := by
      rcases lt_trichotomy k i with h | rfl | h
      · exact h
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hzi0] at hkl
        omega
      · have := heq i h
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hzi0] at this
        omega
    have hzk_pos : 0 < z k := by
      simp only [Finsupp.coe_add, Pi.add_apply] at hkl
      omega
    let supp : Finset (Fin m) := Finset.univ.filter fun r ↦ 0 < z r
    have hsupp : supp.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzk_pos⟩⟩
    let r₀ : Fin m := supp.max' hsupp
    have hr₀_pos : 0 < z r₀ := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp)).2
    have hkr₀ : k ≤ r₀ := Finset.le_max' supp k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzk_pos⟩)
    let b : Fin m →₀ ℕ := z - Finsupp.single r₀ 1
    have hbz : b + Finsupp.single r₀ 1 = z := by
      ext r
      by_cases hr : r = r₀
      · subst hr; simp [b]; omega
      · simp [b, hr]
    have hb_mem : b ∈ monomSet m d := by
      rw [mem_monomSet_iff]
      have h1 := congrArg (fun f : Fin m →₀ ℕ ↦ ∑ r : Fin m, f r) hbz
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
        Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
      omega
    have hba_eq_lt : ∀ r : Fin m, r < k → a r = b r := by
      intro r hr
      have hne_i : r ≠ i := ne_of_lt (lt_trans hr hki)
      have hne_r₀ : r ≠ r₀ := ne_of_lt (lt_of_lt_of_le hr hkr₀)
      have h := heq r hr
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hne_i, add_zero] at h
      simp only [b, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hne_r₀, tsub_zero]
      exact h
    have hab_ge : b = a ∨ monomLexLt a b := by
      rcases eq_or_lt_of_le hkr₀ with hkr₀_eq | hkr₀_lt
      · -- `r₀ = k`: `z r = 0` for all `r > k`, hence `b r = 0` for all `r > k`.
        have hz_gt : ∀ r : Fin m, k < r → z r = 0 := by
          intro r hr
          by_contra hne
          have hmem : r ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ r, Nat.pos_of_ne_zero hne⟩
          have hle : r ≤ r₀ := Finset.le_max' supp r hmem
          rw [← hkr₀_eq] at hle
          exact not_le_of_gt hr hle
        have hsum_split : ∀ f : Fin m → ℕ,
            ∑ r : Fin m, f r = (∑ r ∈ Finset.univ.filter (· < k), f r) + f k +
              ∑ r ∈ Finset.univ.filter (k < ·), f r := by
          intro f
          have h1 : (Finset.univ : Finset (Fin m)) =
              (Finset.univ.filter (· < k)) ∪ ({k} ∪ Finset.univ.filter (k < ·)) := by
            ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_and, true_iff]
            rcases lt_trichotomy r k with h | rfl | h
            · exact Or.inl h
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h)
          conv_lhs => rw [h1]
          rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton, add_assoc]
          · rw [Finset.disjoint_singleton_left]; simp
          · rw [Finset.disjoint_left]
            intro r hr hru
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and] at hru
            rcases hru with rfl | hgt
            · exact lt_irrefl _ hr
            · exact lt_asymm hr hgt
        have hsum_z := hsum_split z
        have hsum_a := hsum_split a
        rw [hz_sum] at hsum_z
        rw [ha_sum] at hsum_a
        have htail_z : ∑ r ∈ Finset.univ.filter (k < ·), z r = 0 :=
          Finset.sum_eq_zero fun r hr ↦ hz_gt r (Finset.mem_filter.mp hr).2
        have hpref_eq : ∑ r ∈ Finset.univ.filter (· < k), a r =
            ∑ r ∈ Finset.univ.filter (· < k), z r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r < k := (Finset.mem_filter.mp hr).2
          have hne_i : r ≠ i := ne_of_lt (lt_trans hrk hki)
          have h := heq r hrk
          simpa [Finsupp.single_eq_of_ne hne_i] using h
        have hbk : b k = z k - 1 := by simp [b, hkr₀_eq]
        have hbk_eq : b k = a k + ∑ r ∈ Finset.univ.filter (k < ·), a r := by omega
        by_cases htail_a : ∑ r ∈ Finset.univ.filter (k < ·), a r = 0
        · left
          ext r
          rcases lt_trichotomy r k with hr | rfl | hr
          · exact (hba_eq_lt r hr).symm
          · omega
          · have har0 : a r = 0 := by
              have hmem : r ∈ Finset.univ.filter (k < ·) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
              exact (Finset.sum_eq_zero_iff.mp htail_a) r hmem
            have hbr0 : b r = 0 := by
              have := hz_gt r hr
              have hner : r ≠ r₀ := by rw [← hkr₀_eq]; exact ne_of_gt hr
              simp [b, hner, this]
            rw [hbr0, har0]
        · right
          refine ⟨k, hba_eq_lt, by omega⟩
      · -- `k < r₀`: `b k = z k > a k` (since `k ≠ i`).
        right
        refine ⟨k, hba_eq_lt, ?_⟩
        have hne_i : k ≠ i := ne_of_lt hki
        have hne_r₀ : k ≠ r₀ := ne_of_lt hkr₀_lt
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hne_i, add_zero] at hkl
        simp only [b, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hne_r₀, tsub_zero]
        exact hkl
    rcases hab_ge with rfl | hlt_ab
    · exact mem_upperShadow_iff.mpr ⟨b, ha, r₀, hbz⟩
    · exact mem_upperShadow_iff.mpr ⟨b, hL.2 a ha b hb_mem hlt_ab, r₀, hbz⟩

/-! ## Coordinate Drop/Insert & Variable Compression -/

/-- Drops coordinate `k` from `α : Fin (m + 1) →₀ ℕ`. -/
noncomputable def dropCoord {m : ℕ} (k : Fin (m + 1)) (α : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ α (k.succAbove i)

/-- Inserts value `j` at coordinate `k` into `β : Fin m →₀ ℕ`. -/
noncomputable def insertCoord {m : ℕ} (k : Fin (m + 1)) (j : ℕ) (β : Fin m →₀ ℕ) :
    Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (k.insertNth j fun i : Fin m ↦ β i)

/-- Coordinate evaluation of `dropCoord`. -/
@[simp]
theorem dropCoord_apply {m : ℕ} (k : Fin (m + 1)) (α : Fin (m + 1) →₀ ℕ) (i : Fin m) :
    dropCoord k α i = α (k.succAbove i) := by rfl

/-- Evaluation of `insertCoord` at the inserted coordinate `k`. -/
@[simp]
theorem insertCoord_self {m : ℕ} (k : Fin (m + 1)) (j : ℕ) (β : Fin m →₀ ℕ) :
    insertCoord k j β k = j := by
  simp [insertCoord]

/-- Evaluation of `insertCoord` away from coordinate `k`. -/
@[simp]
theorem insertCoord_succAbove {m : ℕ} (k : Fin (m + 1)) (j : ℕ)
    (β : Fin m →₀ ℕ) (i : Fin m) :
    insertCoord k j β (k.succAbove i) = β i := by
  simp [insertCoord]

/-- Left inverse of `insertCoord`. -/
theorem dropCoord_insertCoord {m : ℕ} (k : Fin (m + 1)) (j : ℕ) (β : Fin m →₀ ℕ) :
    dropCoord k (insertCoord k j β) = β := by
  ext i; simp

/-- Reconstructing `α` from `α k` and `dropCoord k α`. -/
theorem insertCoord_dropCoord {m : ℕ} (k : Fin (m + 1)) (α : Fin (m + 1) →₀ ℕ) :
    insertCoord k (α k) (dropCoord k α) = α := by
  ext r
  refine Fin.succAboveCases k ?_ ?_ r
  · simp
  · intro i; simp

/-- Injectivity of `insertCoord k j`. -/
theorem insertCoord_injective {m : ℕ} (k : Fin (m + 1)) (j : ℕ) :
    Function.Injective (insertCoord k j) := fun β₁ β₂ h ↦ by
  have := congrArg (dropCoord k) h
  simpa [dropCoord_insertCoord] using this

/-- Degree characterization for `insertCoord`. -/
theorem insertCoord_mem_monomSet_iff {m d j : ℕ} {k : Fin (m + 1)} {β : Fin m →₀ ℕ} :
    insertCoord k j β ∈ monomSet (m + 1) d ↔ j ≤ d ∧ β ∈ monomSet m (d - j) := by
  rw [mem_monomSet_iff, mem_monomSet_iff, Fin.sum_univ_succAbove _ k]
  simp only [insertCoord_self, insertCoord_succAbove]
  omega

/-- `insertCoord k j` strictly preserves lexicographic order. -/
theorem insertCoord_monomLexLt_iff {m j : ℕ} {k : Fin (m + 1)} {β₁ β₂ : Fin m →₀ ℕ} :
    monomLexLt (insertCoord k j β₁) (insertCoord k j β₂) ↔ monomLexLt β₁ β₂ := by
  constructor
  · rintro ⟨r, heq, hlt⟩
    by_cases hrk : r = k
    · subst hrk; simp at hlt
    · obtain ⟨i₀, rfl⟩ := Fin.exists_succAbove_eq hrk
      refine ⟨i₀, fun i hi ↦ ?_, by simpa using hlt⟩
      have := heq (k.succAbove i) (k.succAbove_lt_succAbove_iff.mpr hi)
      simpa using this
  · rintro ⟨i₀, heq, hlt⟩
    refine ⟨k.succAbove i₀, fun r hr ↦ ?_, by simpa using hlt⟩
    by_cases hrk : r = k
    · subst hrk; simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hrk
      have hii₀ : i < i₀ := k.succAbove_lt_succAbove_iff.mp hr
      simpa using heq i hii₀

/-- Incrementing coordinate `k` on `insertCoord k j β`. -/
theorem insertCoord_add_single_self {m : ℕ} (k : Fin (m + 1)) (j : ℕ) (β : Fin m →₀ ℕ) :
    insertCoord k j β + Finsupp.single k 1 = insertCoord k (j + 1) β := by
  ext r
  refine Fin.succAboveCases k ?_ ?_ r
  · simp
  · intro i
    have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
    simp [Finsupp.single_eq_of_ne hne]

/-- Incrementing a coordinate away from `k` on `insertCoord k j β`. -/
theorem insertCoord_add_single_succAbove {m : ℕ} (k : Fin (m + 1)) (j : ℕ)
    (β : Fin m →₀ ℕ) (i : Fin m) :
    insertCoord k j β + Finsupp.single (k.succAbove i) 1 =
      insertCoord k j (β + Finsupp.single i 1) := by
  ext r
  refine Fin.succAboveCases k ?_ ?_ r
  · have hne : k ≠ k.succAbove i := (Fin.succAbove_ne k i).symm
    simp [Finsupp.single_eq_of_ne hne]
  · intro i'
    by_cases h : i' = i
    · subst h; simp
    · have hne : k.succAbove i' ≠ k.succAbove i := fun heq ↦ h (Fin.succAbove_right_injective heq)
      simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne h]

/-- The `j`-th slice of `A` along coordinate `k`. -/
noncomputable def sliceAt {m : ℕ} (k : Fin (m + 1)) (j : ℕ) (A : Finset (Fin (m + 1) →₀ ℕ)) :
    Finset (Fin m →₀ ℕ) :=
  (A.filter fun α ↦ α k = j).image (dropCoord k)

/-- Membership characterization for `sliceAt`. -/
theorem mem_sliceAt_iff {m : ℕ} {k : Fin (m + 1)} {j : ℕ}
    {A : Finset (Fin (m + 1) →₀ ℕ)} {β : Fin m →₀ ℕ} :
    β ∈ sliceAt k j A ↔ insertCoord k j β ∈ A := by
  simp only [sliceAt, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨α, ⟨hα, hαk⟩, rfl⟩
    rwa [← hαk, insertCoord_dropCoord]
  · intro h
    exact ⟨insertCoord k j β, ⟨h, insertCoord_self k j β⟩, dropCoord_insertCoord k j β⟩

/-- Slices of `A ⊆ monomSet (m + 1) d` lie in `monomSet m (d - j)`. -/
theorem sliceAt_subset_monomSet {m d j : ℕ} {k : Fin (m + 1)}
    {A : Finset (Fin (m + 1) →₀ ℕ)} (hA : A ⊆ monomSet (m + 1) d) :
    sliceAt k j A ⊆ monomSet m (d - j) := by
  intro β hβ
  exact (insertCoord_mem_monomSet_iff.mp (hA (mem_sliceAt_iff.mp hβ))).2

/-- Cardinality of `A ⊆ monomSet (m + 1) d` equals the sum of cardinalities of its slices. -/
theorem card_eq_sum_sliceAt {m d : ℕ} (k : Fin (m + 1))
    {A : Finset (Fin (m + 1) →₀ ℕ)} (hA : A ⊆ monomSet (m + 1) d) :
    A.card = ∑ j ∈ Finset.range (d + 1), (sliceAt k j A).card := by
  have hpart : A = (Finset.range (d + 1)).biUnion fun j ↦
      (sliceAt k j A).image (insertCoord k j) := by
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_sliceAt_iff]
    constructor
    · intro hα
      have hle : α k ≤ d := by
        have hsum := mem_monomSet_iff.mp (hA hα)
        have := Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ α i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        omega
      refine ⟨α k, by omega, dropCoord k α, ?_, insertCoord_dropCoord k α⟩
      rwa [insertCoord_dropCoord]
    · rintro ⟨j, _, β, hβ, rfl⟩; exact hβ
  have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
      (fun j ↦ (sliceAt k j A).image (insertCoord k j)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨β₂, _, heq⟩
    have := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) heq
    simp at this
    exact hne this.symm
  conv_lhs => rw [hpart]
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.card_image_of_injective _ (insertCoord_injective k j)

/-- Slices of `upperShadow A` along coordinate `k`. -/
theorem sliceAt_upperShadow {m : ℕ} (k : Fin (m + 1)) (j : ℕ)
    (A : Finset (Fin (m + 1) →₀ ℕ)) :
    sliceAt k j (upperShadow A) =
      if j = 0 then upperShadow (sliceAt k 0 A)
      else upperShadow (sliceAt k j A) ∪ sliceAt k (j - 1) A := by
  ext β
  simp only [mem_sliceAt_iff, mem_upperShadow_iff]
  constructor
  · rintro ⟨α, hα, r, hr⟩
    refine Fin.succAboveCases k (fun h ↦ ?_) (fun i h ↦ ?_) r hr
    · have hαk : α k + 1 = j := by
        have := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) h
        simpa using this
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte, Finset.mem_union, mem_sliceAt_iff]
      right
      have hdrop : dropCoord k α = β := by
        have := congrArg (dropCoord k) h
        have h1 : dropCoord k (α + Finsupp.single k 1) = dropCoord k α := by
          ext i; simp [Finsupp.single_eq_of_ne (Fin.succAbove_ne k i)]
        rw [h1, dropCoord_insertCoord] at this
        exact this
      rw [← hdrop, show j - 1 = α k by omega, insertCoord_dropCoord]
      exact hα
    · have hαk : α k = j := by
        have := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) h
        have hne : k ≠ k.succAbove i := (Fin.succAbove_ne k i).symm
        simpa [Finsupp.single_eq_of_ne hne] using this
      have hdrop : dropCoord k α + Finsupp.single i 1 = β := by
        ext i'
        have := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f (k.succAbove i')) h
        by_cases hi : i' = i
        · subst hi; simpa using this
        · have hne : k.succAbove i' ≠ k.succAbove i :=
            fun heq ↦ hi (Fin.succAbove_right_injective heq)
          simpa [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hi] using this
      have hmem : β ∈ upperShadow (sliceAt k j A) := by
        rw [mem_upperShadow_iff]
        refine ⟨dropCoord k α, mem_sliceAt_iff.mpr ?_, i, hdrop⟩
        rwa [← hαk, insertCoord_dropCoord]
      split_ifs with hj0
      · subst hj0; exact hmem
      · exact Finset.mem_union_left _ hmem
  · intro h
    split_ifs at h with hj0
    · subst hj0
      rcases mem_upperShadow_iff.mp h with ⟨γ, hγ, i, rfl⟩
      exact ⟨insertCoord k 0 γ, mem_sliceAt_iff.mp hγ, k.succAbove i,
        insertCoord_add_single_succAbove k 0 γ i⟩
    · rcases Finset.mem_union.mp h with h1 | h2
      · rcases mem_upperShadow_iff.mp h1 with ⟨γ, hγ, i, rfl⟩
        exact ⟨insertCoord k j γ, mem_sliceAt_iff.mp hγ, k.succAbove i,
          insertCoord_add_single_succAbove k j γ i⟩
      · refine ⟨insertCoord k (j - 1) β, mem_sliceAt_iff.mp h2, k, ?_⟩
        rw [insertCoord_add_single_self, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]

/-- Compression of `A ⊆ monomSet (m + 1) d` along variable `k`. -/
private noncomputable def compress {m : ℕ} (d : ℕ) (k : Fin (m + 1))
    (A : Finset (Fin (m + 1) →₀ ℕ)) : Finset (Fin (m + 1) →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion fun j ↦
    (initialLexSegment m (d - j) (sliceAt k j A).card).image (insertCoord k j)

private theorem sliceAt_compress {m d : ℕ} (k : Fin (m + 1)) (A : Finset (Fin (m + 1) →₀ ℕ))
    {j : ℕ} (hj : j ≤ d) :
    sliceAt k j (compress d k A) = initialLexSegment m (d - j) (sliceAt k j A).card := by
  ext β
  simp only [mem_sliceAt_iff, compress, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j', _, γ, hγ, heq⟩
    have hjj : j' = j := by
      have := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) heq
      simpa using this
    subst hjj
    have := insertCoord_injective k j' heq
    rwa [← this]
  · intro hβ
    exact ⟨j, by omega, β, hβ, rfl⟩

private theorem compress_subset_monomSet {m d : ℕ} (k : Fin (m + 1))
    {A : Finset (Fin (m + 1) →₀ ℕ)} :
    compress d k A ⊆ monomSet (m + 1) d := by
  intro α hα
  simp only [compress, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hα
  rcases hα with ⟨j, hj, β, hβ, rfl⟩
  exact insertCoord_mem_monomSet_iff.mpr
    ⟨by omega, (isInitialLexSegment_initialLexSegment m (d - j) _).1 hβ⟩

private theorem card_compress {m d : ℕ} (k : Fin (m + 1))
    {A : Finset (Fin (m + 1) →₀ ℕ)} (hA : A ⊆ monomSet (m + 1) d) :
    (compress d k A).card = A.card := by
  rw [card_eq_sum_sliceAt k (compress_subset_monomSet k), card_eq_sum_sliceAt k hA]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [sliceAt_compress k A hjd, card_initialLexSegment]
  exact Finset.card_le_card (sliceAt_subset_monomSet hA)

/-- The lex-rank potential `∑ α ∈ A, lexRank m d α`, which strictly decreases whenever elements
of `A` move to lex-larger monomials. -/
private def lexPotential (m d : ℕ) (A : Finset (Fin m →₀ ℕ)) : ℕ :=
  ∑ α ∈ A, lexRank m d α

/-- Strict potential drop when replacing `S` by `T` of the same size with `T \ S` strictly
lex-larger than `S \ T`. -/
private theorem lexPotential_lt_of_sdiff_gt {m d : ℕ} {S T : Finset (Fin m →₀ ℕ)}
    (_hS : S ⊆ monomSet m d) (hT : T ⊆ monomSet m d)
    (hcard : T.card = S.card) (hne : T ≠ S)
    (hgt : ∀ α ∈ S \ T, ∀ β ∈ T \ S, monomLexLt α β) :
    lexPotential m d T < lexPotential m d S := by
  have hsdiff_card : (T \ S).card = (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h2
    omega
  have hpos : 0 < (S \ T).card := by
    by_contra h0
    have hST : S \ T = ∅ := Finset.card_eq_zero.mp (by omega)
    have hTS : T \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hTS)
      (Finset.sdiff_eq_empty_iff_subset.mp hST))
  have hsplitT : lexPotential m d T =
      (∑ β ∈ T \ S, lexRank m d β) + ∑ γ ∈ T ∩ S, lexRank m d γ := by
    unfold lexPotential
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hsplitS : lexPotential m d S =
      (∑ α ∈ S \ T, lexRank m d α) + ∑ γ ∈ T ∩ S, lexRank m d γ := by
    unfold lexPotential
    rw [Finset.inter_comm T S, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
      Finset.sdiff_union_inter]
  rw [hsplitT, hsplitS]
  refine Nat.add_lt_add_right ?_ _
  have hneTS : (T \ S).Nonempty := Finset.card_pos.mp (by omega)
  have hneST : (S \ T).Nonempty := Finset.card_pos.mp hpos
  let maxT : ℕ := (T \ S).sup' hneTS (lexRank m d)
  let minS : ℕ := (S \ T).inf' hneST (lexRank m d)
  have hmax_lt_min : maxT < minS := by
    rw [Finset.sup'_lt_iff]
    intro β hβ
    rw [Finset.lt_inf'_iff]
    intro α hα
    exact lexRank_lt_of_monomLexLt (hT (Finset.mem_sdiff.mp hβ).1) (hgt α hα β hβ)
  calc
    ∑ β ∈ T \ S, lexRank m d β
        ≤ ∑ _β ∈ T \ S, maxT := Finset.sum_le_sum fun β hβ ↦ Finset.le_sup' (lexRank m d) hβ
    _ = (T \ S).card * maxT := by simp
    _ < (S \ T).card * minS := by
      rw [hsdiff_card]
      exact Nat.mul_lt_mul_of_pos_left hmax_lt_min hpos
    _ = ∑ _α ∈ S \ T, minS := by simp
    _ ≤ ∑ α ∈ S \ T, lexRank m d α := Finset.sum_le_sum fun α hα ↦ Finset.inf'_le (lexRank m d) hα

private theorem lexPotential_compress_lt {m d : ℕ} (k : Fin (m + 1))
    {A : Finset (Fin (m + 1) →₀ ℕ)} (hA : A ⊆ monomSet (m + 1) d)
    (hne : compress d k A ≠ A) :
    lexPotential (m + 1) d (compress d k A) < lexPotential (m + 1) d A := by
  have hsum_A : lexPotential (m + 1) d A =
      ∑ j ∈ Finset.range (d + 1),
        ∑ β ∈ sliceAt k j A, lexRank (m + 1) d (insertCoord k j β) := by
    have hpart : A = (Finset.range (d + 1)).biUnion fun j ↦
        (sliceAt k j A).image (insertCoord k j) := by
      ext α
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_sliceAt_iff]
      constructor
      · intro hα
        have hle : α k ≤ d := by
          have hsum := mem_monomSet_iff.mp (hA hα)
          have := Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ α i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          omega
        refine ⟨α k, by omega, dropCoord k α, ?_, insertCoord_dropCoord k α⟩
        rwa [insertCoord_dropCoord]
      · rintro ⟨j, _, β, hβ, rfl⟩; exact hβ
    have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
        (fun j ↦ (sliceAt k j A).image (insertCoord k j)) := by
      intro j₁ _ j₂ _ hne'
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨β₂, _, heq⟩
      have := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) heq
      simp at this
      exact hne' this.symm
    unfold lexPotential
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_image fun _ _ _ _ h ↦
      insertCoord_injective k j h
  have hsum_C : lexPotential (m + 1) d (compress d k A) =
      ∑ j ∈ Finset.range (d + 1),
        ∑ β ∈ sliceAt k j (compress d k A), lexRank (m + 1) d (insertCoord k j β) := by
    have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
        (fun j ↦ (initialLexSegment m (d - j) (sliceAt k j A).card).image (insertCoord k j)) := by
      intro j₁ _ j₂ _ hne'
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨β₂, _, heq⟩
      have := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) heq
      simp at this
      exact hne' this.symm
    unfold lexPotential
    conv_lhs => rw [compress]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sliceAt_compress k A (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact Finset.sum_image fun _ _ _ _ h ↦ insertCoord_injective k j h
  rw [hsum_C, hsum_A]
  have hle_j : ∀ j ∈ Finset.range (d + 1),
      ∑ β ∈ sliceAt k j (compress d k A), lexRank (m + 1) d (insertCoord k j β) ≤
        ∑ β ∈ sliceAt k j A, lexRank (m + 1) d (insertCoord k j β) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases heq : sliceAt k j (compress d k A) = sliceAt k j A
    · rw [heq]
    · have hlt_j : lexPotential (m + 1) d ((sliceAt k j (compress d k A)).image (insertCoord k j)) <
          lexPotential (m + 1) d ((sliceAt k j A).image (insertCoord k j)) := by
        refine lexPotential_lt_of_sdiff_gt ?_ ?_ ?_ ?_ ?_
        · intro α hα
          rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
          exact hA (mem_sliceAt_iff.mp hβ)
        · intro α hα
          rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
          exact compress_subset_monomSet k (mem_sliceAt_iff.mp hβ)
        · rw [Finset.card_image_of_injective _ (insertCoord_injective k j),
            Finset.card_image_of_injective _ (insertCoord_injective k j),
            sliceAt_compress k A hjd, card_initialLexSegment]
          exact Finset.card_le_card (sliceAt_subset_monomSet hA)
        · intro heq_img
          apply heq
          ext β
          have := Finset.ext_iff.mp heq_img (insertCoord k j β)
          simp only [Finset.mem_image] at this
          constructor
          · intro hβ
            rcases this.mp ⟨β, hβ, rfl⟩ with ⟨γ, hγ, heq'⟩
            rwa [← insertCoord_injective k j heq']
          · intro hβ
            rcases this.mpr ⟨β, hβ, rfl⟩ with ⟨γ, hγ, heq'⟩
            rwa [← insertCoord_injective k j heq']
        · intro α hα β hβ
          rw [Finset.mem_sdiff] at hα hβ
          rcases Finset.mem_image.mp hα.1 with ⟨α', hα', rfl⟩
          rcases Finset.mem_image.mp hβ.1 with ⟨β', hβ', rfl⟩
          have hα'_not : α' ∉ sliceAt k j (compress d k A) := fun h ↦
            hα.2 (Finset.mem_image.mpr ⟨α', h, rfl⟩)
          rw [sliceAt_compress k A hjd] at hβ' hα'_not
          rw [insertCoord_monomLexLt_iff]
          have hα'_mem : α' ∈ monomSet m (d - j) := sliceAt_subset_monomSet hA hα'
          have hβ'_mem : β' ∈ monomSet m (d - j) :=
            (isInitialLexSegment_initialLexSegment m (d - j) _).1 hβ'
          rw [monomLexLt_iff_lexRank_gt hα'_mem hβ'_mem]
          rw [initialLexSegment, Finset.mem_filter] at hβ' hα'_not
          have hge : (sliceAt k j A).card ≤ lexRank m (d - j) α' := by
            by_contra hlt'
            exact hα'_not ⟨hα'_mem, Nat.lt_of_not_ge hlt'⟩
          exact lt_of_lt_of_le hβ'.2 hge
      unfold lexPotential at hlt_j
      rw [Finset.sum_image (fun _ _ _ _ h ↦ insertCoord_injective k j h),
        Finset.sum_image (fun _ _ _ _ h ↦ insertCoord_injective k j h)] at hlt_j
      exact le_of_lt hlt_j
  have hex_lt : ∃ j ∈ Finset.range (d + 1),
      ∑ β ∈ sliceAt k j (compress d k A), lexRank (m + 1) d (insertCoord k j β) <
        ∑ β ∈ sliceAt k j A, lexRank (m + 1) d (insertCoord k j β) := by
    have hex_ne : ∃ j ∈ Finset.range (d + 1), sliceAt k j (compress d k A) ≠ sliceAt k j A := by
      by_contra hall
      push Not at hall
      apply hne
      ext α
      constructor
      · intro hα
        have hle : α k ≤ d := by
          have hsum := mem_monomSet_iff.mp (compress_subset_monomSet k hα)
          have := Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ α i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          omega
        have h1 : dropCoord k α ∈ sliceAt k (α k) (compress d k A) := by
          rw [mem_sliceAt_iff, insertCoord_dropCoord]; exact hα
        rw [hall (α k) (Finset.mem_range.mpr (by omega)), mem_sliceAt_iff,
          insertCoord_dropCoord] at h1
        exact h1
      · intro hα
        have hle : α k ≤ d := by
          have hsum := mem_monomSet_iff.mp (hA hα)
          have := Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ α i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          omega
        have h1 : dropCoord k α ∈ sliceAt k (α k) A := by
          rw [mem_sliceAt_iff, insertCoord_dropCoord]; exact hα
        rw [← hall (α k) (Finset.mem_range.mpr (by omega)), mem_sliceAt_iff,
          insertCoord_dropCoord] at h1
        exact h1
    rcases hex_ne with ⟨j, hj, hne_j⟩
    refine ⟨j, hj, ?_⟩
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlt_j : lexPotential (m + 1) d ((sliceAt k j (compress d k A)).image (insertCoord k j)) <
        lexPotential (m + 1) d ((sliceAt k j A).image (insertCoord k j)) := by
      refine lexPotential_lt_of_sdiff_gt ?_ ?_ ?_ ?_ ?_
      · intro α hα
        rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
        exact hA (mem_sliceAt_iff.mp hβ)
      · intro α hα
        rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
        exact compress_subset_monomSet k (mem_sliceAt_iff.mp hβ)
      · rw [Finset.card_image_of_injective _ (insertCoord_injective k j),
          Finset.card_image_of_injective _ (insertCoord_injective k j),
          sliceAt_compress k A hjd, card_initialLexSegment]
        exact Finset.card_le_card (sliceAt_subset_monomSet hA)
      · intro heq_img
        apply hne_j
        ext β
        have := Finset.ext_iff.mp heq_img (insertCoord k j β)
        simp only [Finset.mem_image] at this
        constructor
        · intro hβ
          rcases this.mp ⟨β, hβ, rfl⟩ with ⟨γ, hγ, heq'⟩
          rwa [← insertCoord_injective k j heq']
        · intro hβ
          rcases this.mpr ⟨β, hβ, rfl⟩ with ⟨γ, hγ, heq'⟩
          rwa [← insertCoord_injective k j heq']
      · intro α hα β hβ
        rw [Finset.mem_sdiff] at hα hβ
        rcases Finset.mem_image.mp hα.1 with ⟨α', hα', rfl⟩
        rcases Finset.mem_image.mp hβ.1 with ⟨β', hβ', rfl⟩
        have hα'_not : α' ∉ sliceAt k j (compress d k A) := fun h ↦
          hα.2 (Finset.mem_image.mpr ⟨α', h, rfl⟩)
        rw [sliceAt_compress k A hjd] at hβ' hα'_not
        rw [insertCoord_monomLexLt_iff]
        have hα'_mem : α' ∈ monomSet m (d - j) := sliceAt_subset_monomSet hA hα'
        have hβ'_mem : β' ∈ monomSet m (d - j) :=
          (isInitialLexSegment_initialLexSegment m (d - j) _).1 hβ'
        rw [monomLexLt_iff_lexRank_gt hα'_mem hβ'_mem]
        rw [initialLexSegment, Finset.mem_filter] at hβ' hα'_not
        have hge : (sliceAt k j A).card ≤ lexRank m (d - j) α' := by
          by_contra hlt'
          exact hα'_not ⟨hα'_mem, Nat.lt_of_not_ge hlt'⟩
        exact lt_of_lt_of_le hβ'.2 hge
    unfold lexPotential at hlt_j
    rwa [Finset.sum_image (fun _ _ _ _ h ↦ insertCoord_injective k j h),
      Finset.sum_image (fun _ _ _ _ h ↦ insertCoord_injective k j h)] at hlt_j
  exact Finset.sum_lt_sum hle_j hex_lt

/-! ## Macaulay's Shadow Theorem -/

/-- **Macaulay's Shadow Theorem**: for every `m, d : ℕ` and every `A ⊆ monomSet m d`, the initial
lex-segment of the same cardinality has upper shadow no larger than `upperShadow A`. -/
theorem macaulay_shadow_theorem (m : ℕ) :
    ∀ (d : ℕ) (A : Finset (Fin m →₀ ℕ)), A ⊆ monomSet m d →
      (upperShadow (initialLexSegment m d A.card)).card ≤ (upperShadow A).card := by
  induction m with
  | zero =>
    intro d A hA
    have hL : initialLexSegment 0 d A.card = A := by
      have hsub : IsInitialLexSegment 0 d A :=
        ⟨hA, fun _ _ _ _ ⟨k, _, _⟩ ↦ Fin.elim0 k⟩
      exact (eq_initialLexSegment_of_isInitialLexSegment hsub).symm
    rw [hL]
  | succ m ih =>
    cases m with
    | zero =>
      -- 1 variable: `monomSet 1 d` has cardinality 1, so every subset is an initial lex-segment.
      intro d A hA
      have hsub : IsInitialLexSegment 1 d A := by
        refine ⟨hA, fun α hα β hβ hlt ↦ ?_⟩
        exfalso
        have hαs := mem_monomSet_iff.mp (hA hα)
        have hβs := mem_monomSet_iff.mp hβ
        rcases hlt with ⟨k, _, hlt⟩
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        simp only [Fin.sum_univ_one] at hαs hβs
        change α 0 = d at hαs
        change β 0 = d at hβs
        omega
      rw [← eq_initialLexSegment_of_isInitialLexSegment hsub]
    | succ m' =>
      cases m' with
      | zero =>
        -- 2 variables (`Fin 2`): shadow of nonempty `A` has size `≥ A.card + 1 = shadow(L)`.
        intro d A hA
        by_cases hA0 : A = ∅
        · subst hA0
          have h0 : initialLexSegment 2 d 0 = ∅ := by
            ext α; simp [initialLexSegment]
          simp [h0]
        · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
          -- Upper bound on `upperShadow (initialLexSegment 2 d A.card)`: at most `A.card + 1`.
          have hL_card : (upperShadow (initialLexSegment 2 d A.card)).card ≤ A.card + 1 := by
            set L := initialLexSegment 2 d A.card
            have hLcard : L.card = A.card := card_initialLexSegment (Finset.card_le_card hA)
            have hLne : L.Nonempty := Finset.card_pos.mp (by rw [hLcard]; exact hne.card_pos)
            -- Pick `v ∈ L` maximizing `α 1`.
            obtain ⟨v, hvL, hv_max⟩ := Finset.exists_max_image L (fun α ↦ α 1) hLne
            have hsub : upperShadow L ⊆
                (L.image fun α ↦ α + Finsupp.single 0 1) ∪ {v + Finsupp.single 1 1} := by
              intro β hβ
              rcases mem_upperShadow_iff.mp hβ with ⟨α, hα, i, rfl⟩
              fin_cases i
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨α, hα, rfl⟩)
              · by_cases hαv : α = v
                · subst hαv; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
                · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
                  have hα_sum := mem_monomSet_iff.mp
                    ((isInitialLexSegment_initialLexSegment 2 d A.card).1 hα)
                  have hv_sum := mem_monomSet_iff.mp
                    ((isInitialLexSegment_initialLexSegment 2 d A.card).1 hvL)
                  simp only [Fin.sum_univ_two] at hα_sum hv_sum
                  have hα1_lt : α 1 < v 1 := by
                    have hle := hv_max α hα
                    rcases eq_or_lt_of_le hle with heq | hlt
                    · exfalso; apply hαv; ext r
                      fin_cases r <;> (simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one] at *; omega)
                    · exact hlt
                  have hα0_pos : 0 < α 0 := by omega
                  let γ : Fin 2 →₀ ℕ := α + Finsupp.single 1 1 - Finsupp.single 0 1
                  have hγ_mem : γ ∈ monomSet 2 d := by
                    rw [mem_monomSet_iff, Fin.sum_univ_two]
                    simp [γ]; omega
                  have hγ_eq : γ + Finsupp.single 0 1 = α + Finsupp.single 1 1 := by
                    ext r; fin_cases r <;> simp [γ]; omega
                  have hγL : γ ∈ L := by
                    by_cases hγv : γ = v
                    · rwa [hγv]
                    · refine (isInitialLexSegment_initialLexSegment 2 d A.card).2 v hvL γ hγ_mem ?_
                      refine ⟨0, fun r hr ↦ absurd hr (by omega), ?_⟩
                      have hγ1 : γ 1 = α 1 + 1 := by simp [γ]
                      have hγ0 : γ 0 = α 0 - 1 := by simp [γ]
                      have hne1 : γ 1 ≠ v 1 := by
                        intro heq1
                        apply hγv
                        ext r; fin_cases r <;> simp [γ] <;> omega
                      omega
                  exact ⟨γ, hγL, hγ_eq⟩
            calc
              (upperShadow L).card
                  ≤ ((L.image fun α ↦ α + Finsupp.single 0 1) ∪ {v + Finsupp.single 1 1}).card :=
                    Finset.card_le_card hsub
              _ ≤ (L.image fun α ↦ α + Finsupp.single 0 1).card + 1 := Finset.card_union_le _ _
              _ = L.card + 1 := by
                    rw [Finset.card_image_of_injective _ (add_left_injective _)]
              _ = A.card + 1 := by rw [hLcard]
          -- Lower bound on `upperShadow A`: at least `A.card + 1`.
          obtain ⟨a, haA, ha_max⟩ := Finset.exists_max_image A (fun α ↦ α 1) hne
          have hnot : a + Finsupp.single 1 1 ∉ A.image (fun α ↦ α + Finsupp.single 0 1) := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨α, hα, heq⟩
            have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at h1
            have := ha_max α hα
            omega
          have hsubA : insert (a + Finsupp.single 1 1)
              (A.image fun α ↦ α + Finsupp.single 0 1) ⊆ upperShadow A := by
            intro β hβ
            rcases Finset.mem_insert.mp hβ with rfl | hmem
            · exact mem_upperShadow_iff.mpr ⟨a, haA, 1, rfl⟩
            · rcases Finset.mem_image.mp hmem with ⟨α, hα, rfl⟩
              exact mem_upperShadow_iff.mpr ⟨α, hα, 0, rfl⟩
          have hA_card : A.card + 1 ≤ (upperShadow A).card := by
            calc
              A.card + 1 = (A.image fun α ↦ α + Finsupp.single 0 1).card + 1 := by
                    rw [Finset.card_image_of_injective _ (add_left_injective _)]
              _ = (insert (a + Finsupp.single 1 1)
                    (A.image fun α ↦ α + Finsupp.single 0 1)).card :=
                    (Finset.card_insert_of_notMem hnot).symm
              _ ≤ (upperShadow A).card := Finset.card_le_card hsubA
          exact le_trans hL_card hA_card
      | succ n' =>
        -- `n' + 3 ≥ 3` variables: strong induction on `lexPotential` via compression + swap!
        let N := n' + 3
        intro d A hA
        induction hpot : lexPotential N d A using Nat.strong_induction_on generalizing A with
        | ind P ihP =>
          by_cases hlex : IsInitialLexSegment N d A
          · rw [← eq_initialLexSegment_of_isInitialLexSegment hlex]
          · by_cases hcomp : ∃ k : Fin N, compress d k A ≠ A
            · -- Step 1: Compress along variable `k`.
              rcases hcomp with ⟨k, hk_ne⟩
              let C := compress d k A
              have hC_sub : C ⊆ monomSet N d := compress_subset_monomSet k
              have hC_card : C.card = A.card := card_compress k hA
              have hC_pot : lexPotential N d C < P := hpot ▸ lexPotential_compress_lt k hA hk_ne
              have hshadow_le : (upperShadow C).card ≤ (upperShadow A).card := by
                rw [card_eq_sum_sliceAt k (upperShadow_subset_monomSet hC_sub),
                  card_eq_sum_sliceAt k (upperShadow_subset_monomSet hA)]
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjd1 : j ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [sliceAt_upperShadow k j C, sliceAt_upperShadow k j A]
                split_ifs with hj0
                · subst hj0
                  rw [sliceAt_compress k A (Nat.zero_le d)]
                  exact ih d (sliceAt k 0 A) (sliceAt_subset_monomSet hA)
                · by_cases hjd : j ≤ d
                  · rw [sliceAt_compress k A hjd, sliceAt_compress k A (by omega)]
                    set L₁ := upperShadow (initialLexSegment (n' + 2) (d - j) (sliceAt k j A).card)
                    set L₂ := initialLexSegment (n' + 2) (d - (j - 1)) (sliceAt k (j - 1) A).card
                    have hsub_eq : d - j + 1 = d - (j - 1) := by omega
                    have hL₁_seg : IsInitialLexSegment (n' + 2) (d - (j - 1)) L₁ := by
                      rw [← hsub_eq]
                      exact isInitialLexSegment_upperShadow
                        (isInitialLexSegment_initialLexSegment _ _ _)
                    have hL₂_seg : IsInitialLexSegment (n' + 2) (d - (j - 1)) L₂ :=
                      isInitialLexSegment_initialLexSegment _ _ _
                    have h1 : L₁.card ≤ (upperShadow (sliceAt k j A)).card :=
                      ih (d - j) (sliceAt k j A) (sliceAt_subset_monomSet hA)
                    have h2 : L₂.card = (sliceAt k (j - 1) A).card :=
                      card_initialLexSegment (Finset.card_le_card (sliceAt_subset_monomSet hA))
                    rcases isInitialLexSegment_subset_or_subset hL₁_seg hL₂_seg with h12 | h21
                    · rw [Finset.union_eq_right.mpr h12, h2]
                      exact Finset.card_le_card Finset.subset_union_right
                    · rw [Finset.union_eq_left.mpr h21]
                      exact h1.trans (Finset.card_le_card Finset.subset_union_left)
                  · -- `j = d + 1`: `sliceAt k (d + 1)` of `A` and `C` are empty!
                    have hjd_eq : j = d + 1 := by omega
                    subst hjd_eq
                    have hA_empty : sliceAt k (d + 1) A = ∅ := by
                      ext β
                      simp only [mem_sliceAt_iff, Finset.notMem_empty, iff_false]
                      intro hmem
                      have hle := (insertCoord_mem_monomSet_iff.mp (hA hmem)).1
                      omega
                    have hC_empty : sliceAt k (d + 1) C = ∅ := by
                      ext β
                      simp only [mem_sliceAt_iff, Finset.notMem_empty, iff_false]
                      intro hmem
                      have hle := (insertCoord_mem_monomSet_iff.mp (hC_sub hmem)).1
                      omega
                    simp only [hA_empty, hC_empty, upperShadow, Finset.biUnion_empty,
                      Finset.empty_union, Nat.add_sub_cancel]
                    rw [sliceAt_compress k A le_rfl, card_initialLexSegment]
                    exact Finset.card_le_card (sliceAt_subset_monomSet hA)
              have hrec := ihP _ hC_pot C hC_sub rfl
              rw [hC_card] at hrec
              exact hrec.trans hshadow_le
            · -- Step 2: `A` is compressed in all `N ≥ 3` coordinates, yet not a lex-segment.
              push Not at hcomp
              have hcomp_iff : ∀ (k : Fin N) (α β : Fin N →₀ ℕ),
                  α ∈ A → β ∈ monomSet N d → α k = β k → monomLexLt α β → β ∈ A := by
                intro k α β hα hβ hk_eq hlt
                have hjd : α k ≤ d := by
                  have hsum : ∑ i : Fin N, α i = d := mem_monomSet_iff.mp (hA hα)
                  exact (Finset.single_le_sum (f := fun i : Fin N ↦ α i)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans hsum.le
                have hslice : sliceAt k (α k) A =
                    initialLexSegment (n' + 2) (d - α k) (sliceAt k (α k) A).card := by
                  rw [← sliceAt_compress k A hjd, hcomp k]
                have hα' : dropCoord k α ∈ sliceAt k (α k) A := by
                  rw [mem_sliceAt_iff, insertCoord_dropCoord]; exact hα
                have hβ'_mem : dropCoord k β ∈ monomSet (n' + 2) (d - α k) := by
                  have := insertCoord_mem_monomSet_iff (d := d) (k := k) (j := α k)
                    (β := dropCoord k β)
                  rw [hk_eq, insertCoord_dropCoord] at this
                  rw [hk_eq]
                  exact (this.mp hβ).2
                have hlt' : monomLexLt (dropCoord k α) (dropCoord k β) := by
                  rw [← insertCoord_monomLexLt_iff (k := k) (j := α k)]
                  rw [insertCoord_dropCoord, hk_eq, insertCoord_dropCoord]
                  exact hlt
                have hβ' : dropCoord k β ∈ sliceAt k (α k) A := by
                  rw [hslice] at hα' ⊢
                  exact (isInitialLexSegment_initialLexSegment _ _ _).2 _ hα' _ hβ'_mem hlt'
                rw [mem_sliceAt_iff, hk_eq, insertCoord_dropCoord] at hβ'
                exact hβ'
              -- Pick `u` = lex-largest element of `monomSet N d \ A` (minimum `lexRank`),
              -- and `v` = lex-smallest element of `A` (maximum `lexRank`).
              have hnot_sub : (monomSet N d \ A).Nonempty ∧ A.Nonempty := by
                constructor
                · by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
                  apply hlex
                  exact ⟨hA, fun _ _ β hβ _ ↦ hempty hβ⟩
                · by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty] at hempty
                  subst hempty
                  exact hlex ⟨Finset.empty_subset _, by simp⟩
              obtain ⟨u, hu_sdiff, hu_min⟩ :=
                Finset.exists_min_image (monomSet N d \ A) (lexRank N d) hnot_sub.1
              obtain ⟨v, hvA, hv_max⟩ :=
                Finset.exists_max_image A (lexRank N d) hnot_sub.2
              have hu_mem : u ∈ monomSet N d := (Finset.mem_sdiff.mp hu_sdiff).1
              have hu_notA : u ∉ A := (Finset.mem_sdiff.mp hu_sdiff).2
              have hv_mem : v ∈ monomSet N d := hA hvA
              -- Every `w >ₗ u` is in `A`, and every `w <ₗ v` is outside `A`.
              have hu_above : ∀ w ∈ monomSet N d, monomLexLt u w → w ∈ A := by
                intro w hw hlt
                by_contra hwA
                have hw_sdiff : w ∈ monomSet N d \ A := Finset.mem_sdiff.mpr ⟨hw, hwA⟩
                have hle := hu_min w hw_sdiff
                have hlt_r := lexRank_lt_of_monomLexLt hw hlt
                omega
              have hv_below : ∀ w ∈ monomSet N d, monomLexLt w v → w ∉ A := by
                intro w _ hlt hwA
                have hle := hv_max w hwA
                have hlt_r := lexRank_lt_of_monomLexLt hv_mem hlt
                omega
              -- `v <ₗ u` (since `A` is not an initial lex-segment).
              have hvu : monomLexLt v u := by
                rcases monomLexLt_trichotomy v u with h | rfl | h
                · exact h
                · exact absurd hvA hu_notA
                · exfalso
                  apply hlex
                  refine ⟨hA, fun α hα β hβ hlt ↦ ?_⟩
                  by_contra hβA
                  have h1 := hv_max α hα
                  have h2 := hu_min β (Finset.mem_sdiff.mpr ⟨hβ, hβA⟩)
                  have h3 := lexRank_lt_of_monomLexLt hβ hlt
                  have h4 := lexRank_lt_of_monomLexLt hv_mem h
                  omega
              -- `u k ≠ v k` for every `k : Fin N`.
              have huv_ne : ∀ k : Fin N, u k ≠ v k := fun k heq ↦
                hu_notA (hcomp_iff k v u hvA hu_mem heq.symm hvu)
              -- Specifically `v 0 < u 0`.
              have hv0_lt_u0 : v 0 < u 0 := by
                rcases lt_trichotomy (v 0) (u 0) with h | h | h
                · exact h
                · exact absurd h.symm (huv_ne 0)
                · exfalso
                  have huv : monomLexLt u v := ⟨0, fun i hi ↦ absurd hi (Fin.not_lt_zero i), h⟩
                  exact monomLexLt_asymm hvu huv
              -- Key 5-line lemma: `u (Fin.last (n' + 2)) ≥ 1`!
              let iLast : Fin N := Fin.last (n' + 2)
              let iOne : Fin N := ⟨1, by omega⟩
              have hi01 : (0 : Fin N) ≠ iOne := by
                intro h; have := congrArg Fin.val h; simp [iOne] at this
              have hi0L : (0 : Fin N) ≠ iLast := by
                intro h; have := congrArg Fin.val h; simp [iLast] at this
              have hi1L : iOne ≠ iLast := by
                intro h; have := congrArg Fin.val h; simp [iOne, iLast] at this
              have huLast_pos : 0 < u iLast := by
                by_contra h0
                have huL0 : u iLast = 0 := by omega
                have hvL_pos : 0 < v iLast := by
                  have := huv_ne iLast; omega
                -- Move all of `v iLast` to coordinate `1`.
                let w' : Fin N →₀ ℕ :=
                  v + Finsupp.single iOne (v iLast) - Finsupp.single iLast (v iLast)
                have hw'_mem : w' ∈ monomSet N d := by
                  rw [mem_monomSet_iff]
                  have hv_sum : ∑ i : Fin N, v i = d := mem_monomSet_iff.mp hv_mem
                  have h1 : ∀ r : Fin N, w' r =
                      if r = iOne then v iOne + v iLast
                      else if r = iLast then 0
                      else v r := by
                    intro r
                    by_cases h1 : r = iOne
                    · subst h1
                      simp [w', Finsupp.single_eq_of_ne hi1L]
                    · by_cases h2 : r = iLast
                      · subst h2
                        simp [w', h1, Finsupp.single_eq_of_ne (Ne.symm hi1L)]
                      · simp [w', h1, h2, Finsupp.single_eq_of_ne h1,
                          Finsupp.single_eq_of_ne h2]
                  have hsum_eq : ∑ r : Fin N, w' r + v iLast = ∑ r : Fin N, v r + v iLast := by
                    have hadd : ∀ r : Fin N, w' r + Finsupp.single iLast (v iLast) r =
                        v r + Finsupp.single iOne (v iLast) r := by
                      intro r; rw [h1 r]
                      by_cases hr1 : r = iOne
                      · subst hr1; simp [Finsupp.single_eq_of_ne hi1L]
                      · by_cases hr2 : r = iLast
                        · subst hr2; simp [hr1, Finsupp.single_eq_of_ne (Ne.symm hi1L)]
                        · simp [hr1, hr2, Finsupp.single_eq_of_ne hr1,
                            Finsupp.single_eq_of_ne hr2]
                    calc
                      ∑ r : Fin N, w' r + v iLast
                          = ∑ r : Fin N, (w' r + Finsupp.single iLast (v iLast) r) := by
                            rw [Finset.sum_add_distrib]
                            simp [Finsupp.single_apply]
                      _ = ∑ r : Fin N, (v r + Finsupp.single iOne (v iLast) r) :=
                            Finset.sum_congr rfl fun r _ ↦ hadd r
                      _ = ∑ r : Fin N, v r + v iLast := by
                            rw [Finset.sum_add_distrib]
                            simp [Finsupp.single_apply]
                  omega
                have hw'0 : w' 0 = v 0 := by
                  simp [w', Finsupp.single_eq_of_ne hi01, Finsupp.single_eq_of_ne hi0L]
                have hw'1 : w' iOne = v iOne + v iLast := by
                  simp [w', Finsupp.single_eq_of_ne hi1L]
                have hw'L : w' iLast = 0 := by
                  simp [w', Finsupp.single_eq_of_ne (Ne.symm hi1L)]
                have hvw' : monomLexLt v w' := by
                  refine ⟨iOne, fun i hi ↦ ?_, by omega⟩
                  have hi0 : i = 0 := by
                    ext
                    have hlt1 : i.val < 1 := hi
                    change i.val = 0
                    omega
                  subst hi0; exact hw'0.symm
                have hw'A : w' ∈ A := hcomp_iff 0 v w' hvA hw'_mem hw'0.symm hvw'
                have hw'u : monomLexLt w' u :=
                  ⟨0, fun i hi ↦ absurd hi (Fin.not_lt_zero i), by omega⟩
                exact hu_notA (hcomp_iff iLast w' u hw'A hu_mem (by omega) hw'u)
              -- Swap `v ↦ u`: `A' = insert u (A.erase v)`.
              let A' : Finset (Fin N →₀ ℕ) := insert u (A.erase v)
              have hu_not_er : u ∉ A.erase v := fun h ↦ hu_notA (Finset.mem_of_mem_erase h)
              have hA'_sub : A' ⊆ monomSet N d := by
                intro α hα
                rcases Finset.mem_insert.mp hα with rfl | hmem
                · exact hu_mem
                · exact hA (Finset.mem_of_mem_erase hmem)
              have hA'_card : A'.card = A.card := by
                rw [Finset.card_insert_of_notMem hu_not_er, Finset.card_erase_of_mem hvA]
                have := hnot_sub.2.card_pos; omega
              have hA'_pot : lexPotential N d A' < P := by
                rw [← hpot]
                unfold lexPotential
                rw [Finset.sum_insert hu_not_er,
                  show ∑ α ∈ A, lexRank N d α =
                    lexRank N d v + ∑ α ∈ A.erase v, lexRank N d α from
                    (Finset.add_sum_erase A (lexRank N d) hvA).symm]
                exact Nat.add_lt_add_right (lexRank_lt_of_monomLexLt hu_mem hvu) _
              -- Every `u + e_j` for `j ≠ iLast` is already in `upperShadow (A.erase v)`.
              have hu_shadow_sub : upperShadow A' ⊆
                  insert (u + Finsupp.single iLast 1) (upperShadow (A.erase v)) := by
                intro β hβ
                rcases mem_upperShadow_iff.mp hβ with ⟨α, hα, j, rfl⟩
                rcases Finset.mem_insert.mp hα with hαu | hmem
                · rw [hαu]
                  by_cases hj : j = iLast
                  · subst hj; exact Finset.mem_insert_self _ _
                  · refine Finset.mem_insert_of_mem (mem_upperShadow_iff.mpr ?_)
                    let w : Fin N →₀ ℕ := u + Finsupp.single j 1 - Finsupp.single iLast 1
                    have hw_eq : w + Finsupp.single iLast 1 = u + Finsupp.single j 1 := by
                      ext r
                      by_cases hr : r = iLast
                      · subst hr; simp [w, Finsupp.single_eq_of_ne (Ne.symm hj)]; omega
                      · simp [w, Finsupp.single_eq_of_ne hr]
                    have hw_mem : w ∈ monomSet N d := by
                      rw [mem_monomSet_iff]
                      have hu_sum : ∑ r : Fin N, u r = d := mem_monomSet_iff.mp hu_mem
                      have h1 := congrArg (fun f : Fin N →₀ ℕ ↦ ∑ r : Fin N, f r) hw_eq
                      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
                        Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
                      omega
                    have hj_lt : j < iLast := lt_of_le_of_ne (Fin.le_last j) hj
                    have huw : monomLexLt u w := by
                      refine ⟨j, fun r hr ↦ ?_, ?_⟩
                      · have hne1 : r ≠ j := ne_of_lt hr
                        have hne2 : r ≠ iLast := ne_of_lt (lt_trans hr hj_lt)
                        simp [w, Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2]
                      · simp [w, Finsupp.single_eq_of_ne hj]
                    have hwA : w ∈ A := hu_above w hw_mem huw
                    have hw_ne_v : w ≠ v := by
                      intro heq
                      have hvw : monomLexLt v w := monomLexLt_trans hvu huw
                      rw [heq] at hvw
                      exact monomLexLt_irrefl v hvw
                    exact ⟨w, Finset.mem_erase.mpr ⟨hw_ne_v, hwA⟩, iLast, hw_eq⟩
                · exact Finset.mem_insert_of_mem (mem_upperShadow_iff.mpr ⟨α, hmem, j, rfl⟩)
              -- Meanwhile `v + e_last ∈ upperShadow A \ upperShadow (A.erase v)`!
              have hv_not_er : v + Finsupp.single iLast 1 ∉ upperShadow (A.erase v) := by
                intro hmem
                rcases mem_upperShadow_iff.mp hmem with ⟨w, hw, j, heq⟩
                rcases Finset.mem_erase.mp hw with ⟨hw_ne_v, hwA⟩
                by_cases hj : j = iLast
                · subst hj
                  exact hw_ne_v (add_right_cancel heq)
                · have hj_lt : j < iLast := lt_of_le_of_ne (Fin.le_last j) hj
                  have hwv : monomLexLt w v := by
                    refine ⟨j, fun r hr ↦ ?_, ?_⟩
                    · have hne1 : r ≠ j := ne_of_lt hr
                      have hne2 : r ≠ iLast := ne_of_lt (lt_trans hr hj_lt)
                      have h := congrArg (fun f : Fin N →₀ ℕ ↦ f r) heq
                      simpa [Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2] using h
                    · have h := congrArg (fun f : Fin N →₀ ℕ ↦ f j) heq
                      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
                        Finsupp.single_eq_of_ne hj, add_zero] at h
                      omega
                  exact hv_below w (hA hwA) hwv hwA
              have hshadow_A'_le : (upperShadow A').card ≤ (upperShadow A).card := by
                have h1 : (upperShadow A').card ≤ (upperShadow (A.erase v)).card + 1 :=
                  (Finset.card_le_card hu_shadow_sub).trans (Finset.card_insert_le _ _)
                have h2 : insert (v + Finsupp.single iLast 1) (upperShadow (A.erase v)) ⊆
                    upperShadow A := by
                  intro β hβ
                  rcases Finset.mem_insert.mp hβ with rfl | hmem
                  · exact mem_upperShadow_iff.mpr ⟨v, hvA, iLast, rfl⟩
                  · exact upperShadow_mono (Finset.erase_subset v A) hmem
                have h3 : (upperShadow (A.erase v)).card + 1 ≤ (upperShadow A).card := by
                  rw [← Finset.card_insert_of_notMem hv_not_er]
                  exact Finset.card_le_card h2
                exact h1.trans h3
              have hrec := ihP _ hA'_pot A' hA'_sub rfl
              rw [hA'_card] at hrec
              exact hrec.trans hshadow_A'_le

end Papers.arxiv_2405_12886
