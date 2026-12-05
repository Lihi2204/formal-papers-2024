module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03068.PhaseDecomp
import Mathlib.Tactic.FinCases

/-!
# 16-Phase Decomposition and 4 × 4 Plateau Enumeration

This module formalizes the full 16-phase `patternsQijT` decomposition of `patternsInfT m n` for
`m, n ≥ 2`, the computable `4 × 4` plateau `patternsOf (tileT 6) 4 4 = patternsOf (tileT 7) 4 4`,
and its consequences `patternsOf (tileT 6) 3 3 = patternsInfT 3 3` and `|P(T, 4 × 4)| = 316` in
Lean under standard Lean axioms:

1. Full 16-phase pairwise disjointness `pairwiseDisjoint_patternsQijT_all` and cardinality sum
   `card_patternsInfT_eq_sum_patternsQijT`.
2. Computable verification of the `4 × 4` plateau `patternsOf_tileT_six_four_eq_seven`, infinite
   stabilization `patternsOf_tileT_six_four_eq_infT`, `3 × 3` stabilization
   `patternsOf_tileT_six_three_eq_infT`, and `card_patternsInfT_four_four`.

## Main declarations

* `Papers.«arxiv-2409.03068».pairwiseDisjoint_patternsQijT_all`,
  `Papers.«arxiv-2409.03068».card_patternsInfT_eq_sum_patternsQijT`
* `Papers.«arxiv-2409.03068».patternsOf_tileT_six_four_eq_seven`,
  `Papers.«arxiv-2409.03068».patternsOf_tileT_six_four_eq_infT`,
  `Papers.«arxiv-2409.03068».patternsOf_tileT_six_three_eq_infT`,
  `Papers.«arxiv-2409.03068».card_patternsInfT_four_four`

## Source correspondence

* Section 3 (`\label{sec:patterns}`, `arXiv:2409.03068v1`): `4 × 4` and `3 × 3` parts of Example
  3.3 (`\label{ex:patterncount}`) and 16-phase decomposition combining Lemma 3.4 and Lemma 3.9.
-/

@[expose] public section

namespace Papers.arxiv_2409_03068

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp_all

/-! ### 1. Level-2 Phase Disjointness Across All 16 Phases and `4 × 4` Plateau Enumeration -/

private theorem pairwiseDisjoint_patternsQijT_all_aux {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : (i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 ∨ i₁ = 4) ∧ (j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 ∨ j₁ = 4))
    (h₂ : (i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3 ∨ i₂ = 4) ∧ (j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3 ∨ j₂ = 4))
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (patternsQijT i₁ j₁ m n) (patternsQijT i₂ j₂ m n) := by
  let a₁ := (i₁ - 1) % 2 + 1; let b₁ := (j₁ - 1) % 2 + 1
  let a₂ := (i₂ - 1) % 2 + 1; let b₂ := (j₂ - 1) % 2 + 1
  let k₁ := i₁ - a₁; let l₁ := j₁ - b₁
  let k₂ := i₂ - a₂; let l₂ := j₂ - b₂
  have ha₁ : a₁ ∈ ({1, 2} : Finset ℕ) := by dsimp [a₁]; simp; omega
  have hb₁ : b₁ ∈ ({1, 2} : Finset ℕ) := by dsimp [b₁]; simp; omega
  have ha₂ : a₂ ∈ ({1, 2} : Finset ℕ) := by dsimp [a₂]; simp; omega
  have hb₂ : b₂ ∈ ({1, 2} : Finset ℕ) := by dsimp [b₂]; simp; omega
  have hk₁ : k₁ = 0 ∨ k₁ = 2 := by dsimp [k₁, a₁]; rcases h₁.1 with rfl | rfl | rfl | rfl <;> omega
  have hl₁ : l₁ = 0 ∨ l₁ = 2 := by dsimp [l₁, b₁]; rcases h₁.2 with rfl | rfl | rfl | rfl <;> omega
  have hk₂ : k₂ = 0 ∨ k₂ = 2 := by dsimp [k₂, a₂]; rcases h₂.1 with rfl | rfl | rfl | rfl <;> omega
  have hl₂ : l₂ = 0 ∨ l₂ = 2 := by dsimp [l₂, b₂]; rcases h₂.2 with rfl | rfl | rfl | rfl <;> omega
  have hi₁_eq : i₁ = a₁ + k₁ := by dsimp [k₁, a₁]; omega
  have hj₁_eq : j₁ = b₁ + l₁ := by dsimp [l₁, b₁]; omega
  have hi₂_eq : i₂ = a₂ + k₂ := by dsimp [k₂, a₂]; omega
  have hj₂_eq : j₂ = b₂ + l₂ := by dsimp [l₂, b₂]; omega
  by_cases hab : (a₁, b₁) = (a₂, b₂)
  · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hab
    have hkl : (k₁, l₁) ≠ (k₂, l₂) := by
      intro hkl; obtain ⟨hk_eq, hl_eq⟩ := Prod.mk.inj hkl
      apply hne; ext <;> dsimp <;> omega
    have hdisjQ := pairwiseDisjoint_patternsQijT ha₁ hb₁ hm hn
      (by simp [hk₁, hl₁] : (k₁, l₁) ∈ ({0, 2} ×ˢ {0, 2} : Set (ℕ × ℕ)))
      (by simp [hk₂, hl₂] : (k₂, l₂) ∈ ({0, 2} ×ˢ {0, 2} : Set (ℕ × ℕ))) hkl
    change Disjoint (patternsQijT (a₁ + k₁) (b₁ + l₁) m n)
      (patternsQijT (a₁ + k₂) (b₁ + l₂) m n) at hdisjQ
    rwa [hi₁_eq, hj₁_eq, hi₂_eq, hj₂_eq, ← ha_eq, ← hb_eq]
  · have hdisjP := pairwiseDisjoint_patternsPijT (by omega : 1 ≤ m) (by omega : 1 ≤ n)
      (Set.mem_prod.mpr ⟨by simpa using ha₁, by simpa using hb₁⟩)
      (Set.mem_prod.mpr ⟨by simpa using ha₂, by simpa using hb₂⟩) hab
    have hsub₁ : patternsQijT i₁ j₁ m n ⊆ patternsPijT a₁ b₁ m n := by
      rw [hi₁_eq, hj₁_eq, patternsPijT_eq_biUnion_patternsQijT ha₁ hb₁ (by omega) (by omega)]
      have hmem₁ : (k₁, l₁) ∈ ({0, 2} : Finset ℕ) ×ˢ ({0, 2} : Finset ℕ) :=
        Finset.mem_product.mpr ⟨Finset.mem_insert.mpr (hk₁.imp id (by simp)),
          Finset.mem_insert.mpr (hl₁.imp id (by simp))⟩
      exact Finset.subset_biUnion_of_mem (u := fun p ↦ patternsQijT (a₁ + p.1) (b₁ + p.2) m n)
        hmem₁
    have hsub₂ : patternsQijT i₂ j₂ m n ⊆ patternsPijT a₂ b₂ m n := by
      rw [hi₂_eq, hj₂_eq, patternsPijT_eq_biUnion_patternsQijT ha₂ hb₂ (by omega) (by omega)]
      have hmem₂ : (k₂, l₂) ∈ ({0, 2} : Finset ℕ) ×ˢ ({0, 2} : Finset ℕ) :=
        Finset.mem_product.mpr ⟨Finset.mem_insert.mpr (hk₂.imp id (by simp)),
          Finset.mem_insert.mpr (hl₂.imp id (by simp))⟩
      exact Finset.subset_biUnion_of_mem (u := fun p ↦ patternsQijT (a₂ + p.1) (b₂ + p.2) m n)
        hmem₂
    exact Disjoint.mono hsub₁ hsub₂ hdisjP

/-- Full 16-phase disjointness of `patternsQijT i j m n` over `{1, 2, 3, 4} × {1, 2, 3, 4}` for
all `m ≥ 2` and `n ≥ 2`. -/
theorem pairwiseDisjoint_patternsQijT_all {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (({1, 2, 3, 4} ×ˢ {1, 2, 3, 4} : Set (ℕ × ℕ))).PairwiseDisjoint
      (fun p ↦ patternsQijT p.1 p.2 m n) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hne
  simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  exact pairwiseDisjoint_patternsQijT_all_aux hm hn h₁ h₂ hne

/-- Cardinality decomposition of `patternsInfT m n` as the sum over all `16` level-2 phases
`(i, j) ∈ {1, 2, 3, 4} × {1, 2, 3, 4}` for `m ≥ 2` and `n ≥ 2`. -/
theorem card_patternsInfT_eq_sum_patternsQijT {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (patternsInfT m n).card =
      ∑ p ∈ ({1, 2, 3, 4} : Finset ℕ) ×ˢ ({1, 2, 3, 4} : Finset ℕ),
        (patternsQijT p.1 p.2 m n).card := by
  have hunion : patternsInfT m n =
      (({1, 2, 3, 4} : Finset ℕ) ×ˢ ({1, 2, 3, 4} : Finset ℕ)).biUnion
        (fun p ↦ patternsQijT p.1 p.2 m n) := by
    ext x; rw [Finset.mem_biUnion]; constructor
    · intro hx
      rw [patternsInfT_eq_biUnion_patternsPijT (by omega) (by omega), Finset.mem_biUnion] at hx
      obtain ⟨⟨a, b⟩, hab, hxp⟩ := hx
      have ha : a ∈ ({1, 2} : Finset ℕ) := (Finset.mem_product.mp hab).1
      have hb : b ∈ ({1, 2} : Finset ℕ) := (Finset.mem_product.mp hab).2
      rw [patternsPijT_eq_biUnion_patternsQijT ha hb (by omega) (by omega), Finset.mem_biUnion]
        at hxp
      obtain ⟨⟨k, l⟩, hkl, hxq⟩ := hxp
      have hk : k ∈ ({0, 2} : Finset ℕ) := (Finset.mem_product.mp hkl).1
      have hl : l ∈ ({0, 2} : Finset ℕ) := (Finset.mem_product.mp hkl).2
      refine ⟨(a + k, b + l), Finset.mem_product.mpr ⟨?_, ?_⟩, hxq⟩ <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hk hl ⊢; omega
    · rintro ⟨⟨i, j⟩, hij, hxq⟩
      have hi : i ∈ ({1, 2, 3, 4} : Finset ℕ) := (Finset.mem_product.mp hij).1
      have hj : j ∈ ({1, 2, 3, 4} : Finset ℕ) := (Finset.mem_product.mp hij).2
      rw [patternsInfT_eq_biUnion_patternsPijT (by omega) (by omega), Finset.mem_biUnion]
      let a := (i - 1) % 2 + 1; let b := (j - 1) % 2 + 1
      let k := i - a; let l := j - b
      have ha : a ∈ ({1, 2} : Finset ℕ) := by dsimp [a]; simp; omega
      have hb : b ∈ ({1, 2} : Finset ℕ) := by dsimp [b]; simp; omega
      have hk : k ∈ ({0, 2} : Finset ℕ) := by
        dsimp [k, a]; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp
      have hl : l ∈ ({0, 2} : Finset ℕ) := by
        dsimp [l, b]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp
      refine ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      rw [patternsPijT_eq_biUnion_patternsQijT ha hb (by omega) (by omega), Finset.mem_biUnion]
      refine ⟨(k, l), Finset.mem_product.mpr ⟨hk, hl⟩, ?_⟩
      have hi_1 : 1 ≤ i := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
      have hj_1 : 1 ≤ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
      have hi_eq : a + k = i := by dsimp [k, a]; omega
      have hj_eq : b + l = j := by dsimp [l, b]; omega
      rwa [hi_eq, hj_eq]
  have hdisj : (({1, 2, 3, 4} ×ˢ {1, 2, 3, 4} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ patternsQijT p.1 p.2 m n) := by
    simpa [Finset.coe_product] using pairwiseDisjoint_patternsQijT_all hm hn
  rw [hunion, Finset.card_biUnion hdisj]

private theorem mu2Subst_subpattern_four_mul {R C : ℕ} (X : Pattern LetterA R C)
    (r₀ c₀ m n : ℕ) (hr : r₀ + m ≤ R) (hc : c₀ + n ≤ C) :
    (mu2Subst X).subpattern (4 * r₀) (4 * c₀) (4 * m) (4 * n) (by omega) (by omega) =
      mu2Subst (X.subpattern r₀ c₀ m n hr hc) := by
  ext i j
  simp only [Pattern.subpattern_apply, mu2Subst_apply]
  have hi_q : (4 * r₀ + i.1) / 4 = r₀ + i.1 / 4 := by omega
  have hc_q : (4 * c₀ + j.1) / 4 = c₀ + j.1 / 4 := by omega
  have hi_m : (4 * r₀ + i.1) % 4 = i.1 % 4 := by omega
  have hc_m : (4 * c₀ + j.1) % 4 = j.1 % 4 := by omega
  rw [show (⟨(4 * r₀ + i.1) / 4, by have := i.2; omega⟩ : Fin R) =
      ⟨r₀ + i.1 / 4, by have := i.2; omega⟩ from Fin.ext hi_q,
    show (⟨(4 * c₀ + j.1) / 4, by have := j.2; omega⟩ : Fin C) =
      ⟨c₀ + j.1 / 4, by have := j.2; omega⟩ from Fin.ext hc_q,
    show (⟨(4 * r₀ + i.1) % 4, by omega⟩ : Fin 4) = ⟨i.1 % 4, by omega⟩ from Fin.ext hi_m,
    show (⟨(4 * c₀ + j.1) % 4, by omega⟩ : Fin 4) = ⟨j.1 % 4, by omega⟩ from Fin.ext hc_m]

private theorem exists_mem_patternsOf_mu2Subst_four {R C : ℕ} (hR : 2 ≤ R) (hC : 2 ≤ C)
    {X : Pattern LetterA R C} {a : Pattern LetterA 4 4}
    (ha : a ∈ patternsOf (mu2Subst X) 4 4) :
    ∃ b ∈ patternsOf X 2 2, a ∈ patternsOf (mu2Subst b) 4 4 := by
  obtain ⟨r₀, c₀, hr₀, hc₀, rfl⟩ := mem_patternsOf_iff.mp ha
  let r₁ := min (r₀ / 4) (R - 2)
  let c₁ := min (c₀ / 4) (C - 2)
  refine ⟨X.subpattern r₁ c₁ 2 2 (by omega) (by omega),
    subpattern_mem_patternsOf X r₁ c₁ 2 2 (by omega) (by omega), ?_⟩
  rw [← mu2Subst_subpattern_four_mul X r₁ c₁ 2 2 (by omega) (by omega)]
  refine mem_patternsOf_iff.mpr ⟨r₀ - 4 * r₁, c₀ - 4 * c₁, by omega, by omega, ?_⟩
  rw [Pattern.subpattern_subpattern]
  ext i j; simp only [Pattern.subpattern_apply]
  congr 1 <;> exact Fin.ext (by dsimp only; omega)

private theorem patternsOf_mu2Subst_subset_of_mem {R C M N m n : ℕ}
    {X : Pattern LetterA R C} {b : Pattern LetterA M N} (hb : b ∈ patternsOf X M N) :
    patternsOf (mu2Subst b) m n ⊆ patternsOf (mu2Subst X) m n := by
  obtain ⟨r₀, c₀, hr₀, hc₀, rfl⟩ := mem_patternsOf_iff.mp hb
  refine patternsOf_subpattern_subset (M := 4 * M) (N := 4 * N) ?_
  rw [← mu2Subst_subpattern_four_mul X r₀ c₀ M N hr₀ hc₀]
  exact subpattern_mem_patternsOf (mu2Subst X) (4 * r₀) (4 * c₀) (4 * M) (4 * N)
    (by omega) (by omega)

private theorem tileT_add_two (k : ℕ) :
    tileT (k + 2) =
      (mu2Subst (tileT k)).castTo
        ((Nat.mul_comm 4 (2 ^ k)).trans (Nat.pow_add 2 k 2).symm)
        ((Nat.mul_comm 4 (2 ^ k)).trans (Nat.pow_add 2 k 2).symm) := by
  ext r c
  have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; omega
  rw [tileT_succ (k + 1), tileT_succ k]
  simp only [expandBlock_apply, Pattern.cast_apply, mu2Subst_apply, Fin.val_cast]
  have hr2 : r.1 < 4 * 2 ^ k := hpow2 ▸ r.2
  have hc2 : c.1 < 4 * 2 ^ k := hpow2 ▸ c.2
  have hr_eq : (⟨(r.1 / 2) / 2, by omega⟩ : Fin (2 ^ k)) = ⟨r.1 / 4, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hc_eq : (⟨(c.1 / 2) / 2, by omega⟩ : Fin (2 ^ k)) = ⟨c.1 / 4, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hr_m : ((r.1 / 2) % 2) = (r.1 % 4) / 2 := by omega
  have hc_m : ((c.1 / 2) % 2) = (c.1 % 4) / 2 := by omega
  have hr_m2 : r.1 % 2 = (r.1 % 4) % 2 := by omega
  have hc_m2 : c.1 % 2 = (c.1 % 4) % 2 := by omega
  rw [hr_eq, hc_eq]
  rw [show (⟨(r.1 / 2) % 2, by omega⟩ : Fin 2) = ⟨(r.1 % 4) / 2, by omega⟩ from Fin.ext hr_m,
    show (⟨(c.1 / 2) % 2, by omega⟩ : Fin 2) = ⟨(c.1 % 4) / 2, by omega⟩ from Fin.ext hc_m,
    show (⟨r.1 % 2, by omega⟩ : Fin 2) = ⟨(r.1 % 4) % 2, by omega⟩ from Fin.ext hr_m2,
    show (⟨c.1 % 2, by omega⟩ : Fin 2) = ⟨(c.1 % 4) % 2, by omega⟩ from Fin.ext hc_m2]
  exact mu_mu_eq_mu2 _ ⟨r.1 % 4, by omega⟩ ⟨c.1 % 4, by omega⟩

private theorem patternsOf_tileT_add_two_four {k : ℕ} (hk : 1 ≤ k) :
    patternsOf (tileT (k + 2)) 4 4 =
      (patternsOf (tileT k) 2 2).biUnion fun b ↦ patternsOf (mu2Subst b) 4 4 := by
  have h2k : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  conv_lhs => rw [tileT_add_two k, patternsOf_cast]
  ext a; rw [Finset.mem_biUnion]
  exact ⟨exists_mem_patternsOf_mu2Subst_four h2k h2k,
    fun ⟨_, hb, ha⟩ ↦ patternsOf_mu2Subst_subset_of_mem hb ha⟩

private def encodeRow4 (p : Pattern LetterA 4 4) (r : Fin 4) : ℕ :=
  (p r 0).toFin16.1 +
    16 * ((p r 1).toFin16.1 + 16 * ((p r 2).toFin16.1 + 16 * (p r 3).toFin16.1))

private def encodeA4x4 (p : Pattern LetterA 4 4) : ℕ :=
  encodeRow4 p 0 + 65536 * (encodeRow4 p 1 + 65536 * (encodeRow4 p 2 + 65536 * encodeRow4 p 3))

private theorem encodeRow4_injective (p q : Pattern LetterA 4 4) (r : Fin 4)
    (h : encodeRow4 p r = encodeRow4 q r) (c : Fin 4) : p r c = q r c := by
  dsimp only [encodeRow4] at h
  have hp0 := (p r 0).toFin16.2; have hp1 := (p r 1).toFin16.2
  have hp2 := (p r 2).toFin16.2; have hp3 := (p r 3).toFin16.2
  have hq0 := (q r 0).toFin16.2; have hq1 := (q r 1).toFin16.2
  have hq2 := (q r 2).toFin16.2; have hq3 := (q r 3).toFin16.2
  fin_cases c <;> apply LetterA.equivFin16.injective <;> apply Fin.ext
  · change (p r 0).toFin16.1 = (q r 0).toFin16.1; omega
  · change (p r 1).toFin16.1 = (q r 1).toFin16.1; omega
  · change (p r 2).toFin16.1 = (q r 2).toFin16.1; omega
  · change (p r 3).toFin16.1 = (q r 3).toFin16.1; omega

private theorem encodeRow4_lt (p : Pattern LetterA 4 4) (r : Fin 4) : encodeRow4 p r < 65536 := by
  dsimp only [encodeRow4]
  have := (p r 0).toFin16.2; have := (p r 1).toFin16.2
  have := (p r 2).toFin16.2; have := (p r 3).toFin16.2; omega

private theorem encodeA4x4_injective : Function.Injective encodeA4x4 := by
  intro p q h
  have hp0 := encodeRow4_lt p 0; have hp1 := encodeRow4_lt p 1; have hp2 := encodeRow4_lt p 2
  have hq0 := encodeRow4_lt q 0; have hq1 := encodeRow4_lt q 1; have hq2 := encodeRow4_lt q 2
  dsimp only [encodeA4x4] at h
  ext r c; fin_cases r
  · exact encodeRow4_injective p q 0 (by omega) c
  · exact encodeRow4_injective p q 1 (by omega) c
  · exact encodeRow4_injective p q 2 (by omega) c
  · exact encodeRow4_injective p q 3 (by omega) c

private def mu2Code (a r c : ℕ) : ℕ :=
  match r % 4, c % 4 with
  | 0, 0 => if (a / 8) % 2 = 0 then 0 else 8
  | 0, 1 => 5
  | 0, 2 => if (a / 4) % 2 = 0 then 0 else 8
  | 0, 3 => 13
  | 1, 0 => (if (a / 8) % 2 = 0 then 6 else 14) + (a / 2) % 2
  | 1, 1 => 2 + (a / 2) % 2
  | 1, 2 => (if (a / 4) % 2 = 0 then 7 else 15) - (a / 2) % 2
  | 1, 3 => 11 - (a / 2) % 2
  | 2, 0 => if (a / 8) % 2 = 0 then 1 else 9
  | 2, 1 => 12
  | 2, 2 => if (a / 4) % 2 = 0 then 1 else 9
  | 2, 3 => 4
  | 3, 0 => (if (a / 8) % 2 = 0 then 6 else 14) + a % 2
  | 3, 1 => 10 + a % 2
  | 3, 2 => (if (a / 4) % 2 = 0 then 6 else 14) + a % 2
  | _, _ => 2 + a % 2

private theorem mu2Code_eq (a : LetterA) (r c : Fin 4) :
    mu2Code a.toFin16.1 r.1 c.1 = (mu2 a r c).toFin16.1 := by
  fin_cases r <;> fin_cases c <;> cases a <;> decide

private def mu2EntryCode (k R C : ℕ) : ℕ :=
  let d := if R / 4 = 0 then (if C / 4 = 0 then 1 else 16) else (if C / 4 = 0 then 256 else 4096)
  mu2Code ((k / d) % 16) (R % 4) (C % 4)

private theorem mu2EntryCode_eq {i₀ j₀ k : ℕ} (hi : i₀ + 4 ≤ 8) (hj : j₀ + 4 ≤ 8)
    (r c : Fin 4) :
    mu2EntryCode k (i₀ + r.1) (j₀ + c.1) =
      (((mu2Subst (decodeA2x2 k)).subpattern i₀ j₀ 4 4 hi hj) r c).toFin16.1 := by
  simp only [Pattern.subpattern_apply, mu2Subst_apply, mu2EntryCode]
  have hr2 : (i₀ + r.1) / 4 = 0 ∨ (i₀ + r.1) / 4 = 1 := by have := r.2; omega
  have hc2 : (j₀ + c.1) / 4 = 0 ∨ (j₀ + c.1) / 4 = 1 := by have := c.2; omega
  rcases hr2 with hr0 | hr1 <;> rcases hc2 with hc0 | hc1
  · simp only [hr0, hc0, ↓reduceIte, Nat.div_one,
      show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, decodeA2x2_zero_zero,
      ← mu2Code_eq _ ⟨(i₀ + r.1) % 4, by omega⟩ ⟨(j₀ + c.1) % 4, by omega⟩]
    rw [show (LetterA.ofFin16 ⟨k % 16, by omega⟩).toFin16.1 = k % 16 from
      congrArg Fin.val (LetterA.equivFin16.right_inv ⟨k % 16, by omega⟩)]
  · simp only [hr0, hc1, ↓reduceIte,
      show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, show (⟨1, by omega⟩ : Fin 2) = 1 from rfl,
      decodeA2x2_zero_one, ← mu2Code_eq _ ⟨(i₀ + r.1) % 4, by omega⟩ ⟨(j₀ + c.1) % 4, by omega⟩]
    rw [show (LetterA.ofFin16 ⟨(k / 16) % 16, by omega⟩).toFin16.1 = (k / 16) % 16 from
      congrArg Fin.val (LetterA.equivFin16.right_inv ⟨(k / 16) % 16, by omega⟩)]; simp
  · simp only [hr1, hc0, ↓reduceIte,
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
      decodeA2x2_one_zero, ← mu2Code_eq _ ⟨(i₀ + r.1) % 4, by omega⟩ ⟨(j₀ + c.1) % 4, by omega⟩]
    rw [show (LetterA.ofFin16 ⟨(k / 256) % 16, by omega⟩).toFin16.1 = (k / 256) % 16 from
      congrArg Fin.val (LetterA.equivFin16.right_inv ⟨(k / 256) % 16, by omega⟩)]; simp
  · simp only [hr1, hc1,
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, decodeA2x2_one_one,
      ← mu2Code_eq _ ⟨(i₀ + r.1) % 4, by omega⟩ ⟨(j₀ + c.1) % 4, by omega⟩]
    rw [show (LetterA.ofFin16 ⟨(k / 4096) % 16, by omega⟩).toFin16.1 = (k / 4096) % 16 from
      congrArg Fin.val (LetterA.equivFin16.right_inv ⟨(k / 4096) % 16, by omega⟩)]; simp

private def encodeA4x4Window (i₀ j₀ k : ℕ) : ℕ :=
  let row := fun r ↦
    mu2EntryCode k (i₀ + r) j₀ + 16 * (mu2EntryCode k (i₀ + r) (j₀ + 1) +
      16 * (mu2EntryCode k (i₀ + r) (j₀ + 2) + 16 * mu2EntryCode k (i₀ + r) (j₀ + 3)))
  row 0 + 65536 * (row 1 + 65536 * (row 2 + 65536 * row 3))

private theorem encodeA4x4Window_eq {i₀ j₀ : ℕ} (hi : i₀ + 4 ≤ 8) (hj : j₀ + 4 ≤ 8) (k : ℕ) :
    encodeA4x4Window i₀ j₀ k =
      encodeA4x4 ((mu2Subst (decodeA2x2 k)).subpattern i₀ j₀ 4 4 hi hj) := by
  dsimp only [encodeA4x4Window, encodeA4x4, encodeRow4]
  have e : ∀ r c : Fin 4, mu2EntryCode k (i₀ + r.1) (j₀ + c.1) =
      (((mu2Subst (decodeA2x2 k)).subpattern i₀ j₀ 4 4 hi hj) r c).toFin16.1 :=
    mu2EntryCode_eq hi hj
  have h00 : mu2EntryCode k (i₀ + 0) j₀ = _ := e 0 0
  have h01 : mu2EntryCode k (i₀ + 0) (j₀ + 1) = _ := e 0 1
  have h02 : mu2EntryCode k (i₀ + 0) (j₀ + 2) = _ := e 0 2
  have h03 : mu2EntryCode k (i₀ + 0) (j₀ + 3) = _ := e 0 3
  have h10 : mu2EntryCode k (i₀ + 1) j₀ = _ := e 1 0
  have h11 : mu2EntryCode k (i₀ + 1) (j₀ + 1) = _ := e 1 1
  have h12 : mu2EntryCode k (i₀ + 1) (j₀ + 2) = _ := e 1 2
  have h13 : mu2EntryCode k (i₀ + 1) (j₀ + 3) = _ := e 1 3
  have h20 : mu2EntryCode k (i₀ + 2) j₀ = _ := e 2 0
  have h21 : mu2EntryCode k (i₀ + 2) (j₀ + 1) = _ := e 2 1
  have h22 : mu2EntryCode k (i₀ + 2) (j₀ + 2) = _ := e 2 2
  have h23 : mu2EntryCode k (i₀ + 2) (j₀ + 3) = _ := e 2 3
  have h30 : mu2EntryCode k (i₀ + 3) j₀ = _ := e 3 0
  have h31 : mu2EntryCode k (i₀ + 3) (j₀ + 1) = _ := e 3 1
  have h32 : mu2EntryCode k (i₀ + 3) (j₀ + 2) = _ := e 3 2
  have h33 : mu2EntryCode k (i₀ + 3) (j₀ + 3) = _ := e 3 3
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

private def dedupNatAcc (acc : List ℕ) : List ℕ → List ℕ
  | [] => acc
  | x :: xs => if x ∈ acc then dedupNatAcc acc xs else dedupNatAcc (x :: acc) xs

private theorem nodup_dedupNatAcc {acc xs : List ℕ} (h : acc.Nodup) :
    (dedupNatAcc acc xs).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    dsimp only [dedupNatAcc]; split_ifs with hx
    · exact ih h
    · exact ih (List.nodup_cons.mpr ⟨hx, h⟩)

private theorem mem_dedupNatAcc_iff {acc xs : List ℕ} {y : ℕ} :
    y ∈ dedupNatAcc acc xs ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [dedupNatAcc]
  | cons x xs ih =>
    dsimp only [dedupNatAcc]; split_ifs with hx
    · rw [ih, List.mem_cons]
      constructor
      · rintro (hy | hy)
        · exact Or.inl hy
        · exact Or.inr (Or.inr hy)
      · rintro (hy | rfl | hy)
        · exact Or.inl hy
        · exact Or.inl hx
        · exact Or.inr hy
    · rw [ih, List.mem_cons, List.mem_cons]; tauto

private theorem card_toFinset_eq_length_dedupNatAcc (xs : List ℕ) :
    xs.toFinset.card = (dedupNatAcc [] xs).length := by
  rw [← List.toFinset_card_of_nodup (nodup_dedupNatAcc List.nodup_nil)]
  congr 1; ext y; simp [mem_dedupNatAcc_iff]

private def extraT5 : List ℕ := [3554, 20654, 22711, 36211, 58004]

private theorem mem_codesT5_iff_mem_codesT4_or_extraT5 {k : ℕ} (hk : k ∈ codesT5) :
    k ∈ codesT4 ∨ k ∈ extraT5 := by
  have hcheck : codesT5.all (fun x ↦ decide (x ∈ codesT4) || decide (x ∈ extraT5)) = true := by
    decide
  simpa using List.all_eq_true.mp hcheck k hk

private def extraWitnesses : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [ (0, 0, [(3554, 3442), (20654, 18862), (22711, 16823), (36211, 3427), (58004, 25108)]),
    (0, 1, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (0, 2, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (0, 3, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (0, 4, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 3442), (58004, 58260)]),
    (1, 0, [(3554, 3442), (20654, 53294), (22711, 55351), (36211, 3427), (58004, 25108)]),
    (1, 1, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (1, 2, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (1, 3, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (1, 4, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (2, 0, [(3554, 3442), (20654, 53294), (22711, 55351), (36211, 3427), (58004, 25108)]),
    (2, 1, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (2, 2, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (2, 3, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (2, 4, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (3, 0, [(3554, 3442), (20654, 53294), (22711, 55351), (36211, 3427), (58004, 25108)]),
    (3, 1, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (3, 2, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (3, 3, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (3, 4, [(3554, 1514), (20654, 16806), (22711, 16823), (36211, 34171), (58004, 58260)]),
    (4, 0, [(3554, 3427), (20654, 20646), (22711, 22694), (36211, 3427), (58004, 25108)]),
    (4, 1, [(3554, 1514), (20654, 20646), (22711, 20646), (36211, 34154), (58004, 60060)]),
    (4, 2, [(3554, 1514), (20654, 20646), (22711, 20646), (36211, 34154), (58004, 60060)]),
    (4, 3, [(3554, 1514), (20654, 20646), (22711, 20646), (36211, 34154), (58004, 60060)]),
    (4, 4, [(3554, 1514), (20654, 20646), (22711, 20646), (36211, 34154), (58004, 58245)]) ]

private def extraTargets : List ℕ :=
  [1514, 3427, 3442, 16806, 16823, 18862, 20646, 22694, 25108, 34154, 34171, 53294, 55351,
   58245, 58260, 60060]

private theorem extraTargets_subset_codesT4 :
    extraTargets.all (fun k ↦ decide (k ∈ codesT4)) = true := by decide

private def checkExtraRow (i₀ : ℕ) : Bool :=
  (List.range 5).all (fun j₀ ↦
    extraWitnesses.any fun ⟨a, b, _⟩ ↦ a == i₀ && b == j₀) &&
  (extraWitnesses.filter (fun p ↦ p.1 == i₀)).all fun ⟨_, j₀, pairs⟩ ↦
    pairs.map Prod.fst == extraT5 &&
    pairs.all fun ⟨k, k'⟩ ↦
      decide (k' ∈ extraTargets) && (encodeA4x4Window i₀ j₀ k == encodeA4x4Window i₀ j₀ k')

private theorem checkExtraRow_0 : checkExtraRow 0 = true := by decide
private theorem checkExtraRow_1 : checkExtraRow 1 = true := by decide
private theorem checkExtraRow_2 : checkExtraRow 2 = true := by decide
private theorem checkExtraRow_3 : checkExtraRow 3 = true := by decide
private theorem checkExtraRow_4 : checkExtraRow 4 = true := by decide

private theorem exists_extra4x4_witness {i₀ j₀ k : ℕ} (hi : i₀ ≤ 4) (hj : j₀ ≤ 4)
    (hk : k ∈ extraT5) :
    ∃ k' ∈ codesT4, encodeA4x4Window i₀ j₀ k = encodeA4x4Window i₀ j₀ k' := by
  have hrow : checkExtraRow i₀ = true := by
    rcases (by omega : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 ∨ i₀ = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact checkExtraRow_0
    · exact checkExtraRow_1
    · exact checkExtraRow_2
    · exact checkExtraRow_3
    · exact checkExtraRow_4
  dsimp only [checkExtraRow] at hrow
  have h1 := bool_and_left hrow
  have h2 := bool_and_right hrow
  have hcol := List.all_eq_true.mp h1 j₀ (List.mem_range.mpr (by omega))
  rw [List.any_eq_true] at hcol
  obtain ⟨⟨a, b, pairs⟩, hmem_w, hab⟩ := hcol
  simp only [Bool.and_eq_true, beq_iff_eq] at hab
  rcases hab with ⟨rfl, rfl⟩
  have hmem_f : (a, b, pairs) ∈ extraWitnesses.filter (fun p ↦ p.1 == a) :=
    List.mem_filter.mpr ⟨hmem_w, beq_iff_eq.mpr rfl⟩
  have hpair := List.all_eq_true.mp h2 (a, b, pairs) hmem_f
  have hfst : pairs.map Prod.fst = extraT5 := by
    simpa [beq_iff_eq] using bool_and_left hpair
  have hall := bool_and_right hpair
  rw [← hfst, List.mem_map] at hk
  obtain ⟨⟨k₁, k'⟩, hmem_p, rfl⟩ := hk
  have hok := List.all_eq_true.mp hall (k₁, k') hmem_p
  have hk'_t : k' ∈ extraTargets := by simpa using bool_and_left hok
  have hk'_c : k' ∈ codesT4 := by
    simpa using List.all_eq_true.mp extraTargets_subset_codesT4 k' hk'_t
  have heq_w : encodeA4x4Window a b k₁ = encodeA4x4Window a b k' := by
    simpa [beq_iff_eq] using bool_and_right hok
  exact ⟨k', hk'_c, heq_w⟩

private theorem biUnion_mu2Subst_four_subset_of_codes
    {S₄ S₅ : Finset (Pattern LetterA 2 2)}
    (hS₄ : ∀ b, encodeA2x2 b ∈ codesT4 → b ∈ S₄)
    (hS₅ : ∀ b ∈ S₅, encodeA2x2 b ∈ codesT5) :
    S₅.biUnion (fun b ↦ patternsOf (mu2Subst b) 4 4) ⊆
      S₄.biUnion (fun b ↦ patternsOf (mu2Subst b) 4 4) := by
  intro p hp
  rw [Finset.mem_biUnion] at hp ⊢
  obtain ⟨b, hb, hp⟩ := hp
  have hbk : encodeA2x2 b ∈ codesT5 := hS₅ b hb
  obtain ⟨r₀, c₀, hr₀, hc₀, rfl⟩ := mem_patternsOf_iff.mp hp
  rcases mem_codesT5_iff_mem_codesT4_or_extraT5 hbk with hk4 | hkex
  · exact ⟨b, hS₄ b hk4, subpattern_mem_patternsOf _ r₀ c₀ 4 4 hr₀ hc₀⟩
  · obtain ⟨k', hk', hk'_eq⟩ :=
      exists_extra4x4_witness (i₀ := r₀) (j₀ := c₀) (by omega) (by omega) hkex
    rw [encodeA4x4Window_eq hr₀ hc₀, encodeA4x4Window_eq hr₀ hc₀,
      decodeA2x2_encodeA2x2] at hk'_eq
    have hpat_eq := encodeA4x4_injective hk'_eq.symm
    refine ⟨decodeA2x2 k', hS₄ _ ?_, mem_patternsOf_iff.mpr ⟨r₀, c₀, hr₀, hc₀, hpat_eq⟩⟩
    rwa [encodeA2x2_decodeA2x2 (codesT4_all_lt k' hk')]

/-- Plateau equality `P(T_6, 4 × 4) = P(T_7, 4 × 4)`. -/
theorem patternsOf_tileT_six_four_eq_seven :
    patternsOf (tileT 6) 4 4 = patternsOf (tileT 7) 4 4 := by
  refine Finset.Subset.antisymm (patternsOf_tileT_succ_subset 6 4 4) ?_
  rw [patternsOf_tileT_add_two_four (k := 5) (by decide),
    patternsOf_tileT_add_two_four (k := 4) (by decide)]
  exact biUnion_mu2Subst_four_subset_of_codes
    (fun _ h ↦ mem_patternsOf_tileT_four_two_iff_encode_mem_codesT4.mpr h)
    fun _ hb ↦ by
      rw [patternsOf_tileT_five_two_eq_infT, mem_patternsInfT_two_two_iff_encode_mem_codesT5] at hb
      exact hb

/-- Stabilization equality `P(T_6, 4 × 4) = P(T, 4 × 4)`. -/
theorem patternsOf_tileT_six_four_eq_infT :
    patternsOf (tileT 6) 4 4 = patternsInfT 4 4 :=
  patternsOf_tileT_eq_patternsInfT_of_plateau (by decide) (by decide)
    patternsOf_tileT_six_four_eq_seven

private theorem mem_patternsOf_three_of_four_subset {R C : ℕ} (X : Pattern LetterA R C)
    (h4 : patternsInfT 4 4 ⊆ patternsOf X 4 4) {p : Pattern LetterA 3 3}
    (hp : p ∈ patternsInfT 3 3) : p ∈ patternsOf X 3 3 := by
  obtain ⟨x, hx, hxp⟩ := exists_mem_patternsInfT_subpattern (m := 4) (n := 4)
    (r₀ := 0) (c₀ := 0) (by decide) (by decide) hp
  rw [← hxp]
  exact patternsOf_subpattern_subset (h4 hx)
    (subpattern_mem_patternsOf x 0 0 3 3 (by decide) (by decide))

private theorem patternsOf_three_eq_infT_of_four_eq {R C : ℕ} (X : Pattern LetterA R C)
    (h3 : patternsOf X 3 3 ⊆ patternsInfT 3 3)
    (h4 : patternsOf X 4 4 = patternsInfT 4 4) :
    patternsOf X 3 3 = patternsInfT 3 3 :=
  Finset.Subset.antisymm h3 fun _ hp ↦
    mem_patternsOf_three_of_four_subset X (fun _ h ↦ h4 ▸ h) hp

/-- Stabilization equality `P(T_6, 3 × 3) = P(T, 3 × 3)` deduced from the `4 × 4` plateau. -/
theorem patternsOf_tileT_six_three_eq_infT :
    patternsOf (tileT 6) 3 3 = patternsInfT 3 3 :=
  patternsOf_three_eq_infT_of_four_eq (tileT 6)
    (patternsOf_tileT_subset_patternsInfT 6 3 3) patternsOf_tileT_six_four_eq_infT

private def q4x4Count (i₀ j₀ : ℕ) : ℕ :=
  (dedupNatAcc [] (codesT5.map (encodeA4x4Window i₀ j₀))).length

private theorem sum_q4x4Count_eq :
    (∑ i ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ j ∈ ({1, 2, 3, 4} : Finset ℕ), q4x4Count (i - 1) (j - 1)) =
      316 := by decide

private theorem card_patternsQijT_four_four {i j : ℕ}
    (hi : 1 ≤ i ∧ i ≤ 4) (hj : 1 ≤ j ∧ j ≤ 4) :
    (patternsQijT i j 4 4).card = q4x4Count (i - 1) (j - 1) := by
  have him : (i - 1) % 4 = i - 1 := by omega
  have hjm : (j - 1) % 4 = j - 1 := by omega
  have heq := patternsQijT_eq_image_of_le (i := i) (j := j) (m := 4) (n := 4) (m' := 2) (n' := 2)
    (by decide) (by decide) (by omega) (by omega)
  have heq' : patternsQijT i j 4 4 =
      (patternsInfT 2 2).image fun x ↦
        (mu2Subst x).subpattern (i - 1) (j - 1) 4 4 (by omega) (by omega) := by
    rw [heq]; congr 1; ext x
    congr 1
    exact Pattern.ext fun r c ↦ by simp [Pattern.subpattern_apply, him, hjm]
  rw [heq']
  have himg : (((patternsInfT 2 2).image fun x ↦
      (mu2Subst x).subpattern (i - 1) (j - 1) 4 4 (by omega) (by omega)).image encodeA4x4).card =
      ((patternsInfT 2 2).image fun x ↦
      (mu2Subst x).subpattern (i - 1) (j - 1) 4 4 (by omega) (by omega)).card :=
    Finset.card_image_of_injective _ encodeA4x4_injective
  rw [← himg, Finset.image_image]
  have htoFinset : ((patternsInfT 2 2).image (encodeA4x4 ∘ fun x ↦
      (mu2Subst x).subpattern (i - 1) (j - 1) 4 4 (by omega) (by omega))) =
      (codesT5.map (encodeA4x4Window (i - 1) (j - 1))).toFinset := by
    ext c; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_patternsInfT_two_two_iff_encode_mem_codesT5] at hx
      refine ⟨encodeA2x2 x, hx, ?_⟩
      rw [encodeA4x4Window_eq (by omega) (by omega), decodeA2x2_encodeA2x2]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨decodeA2x2 k, ?_, ?_⟩
      · rw [mem_patternsInfT_two_two_iff_encode_mem_codesT5,
          encodeA2x2_decodeA2x2 (codesT5_all_lt k hk)]
        exact hk
      · rw [encodeA4x4Window_eq (by omega) (by omega)]
  rw [htoFinset, card_toFinset_eq_length_dedupNatAcc]; rfl

/-- Exact `4 × 4` subpattern complexity `|P(T, 4 × 4)| = 316`. -/
theorem card_patternsInfT_four_four : (patternsInfT 4 4).card = 316 := by
  rw [card_patternsInfT_eq_sum_patternsQijT (by decide) (by decide), Finset.sum_product]
  have hcongr : (∑ i ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ j ∈ ({1, 2, 3, 4} : Finset ℕ),
      (patternsQijT i j 4 4).card) =
      (∑ i ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ j ∈ ({1, 2, 3, 4} : Finset ℕ),
        q4x4Count (i - 1) (j - 1)) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      exact card_patternsQijT_four_four ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  rw [hcongr, sum_q4x4Count_eq]

end Papers.arxiv_2409_03068
