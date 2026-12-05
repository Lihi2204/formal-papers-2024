module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, "Structure of non-trivial
   intersecting families", arXiv:2412.07974, https://arxiv.org/abs/2412.07974, DOI:
   https://doi.org/10.1090/proc/17238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07974.Defs

/-!
# Extremal Intersecting Families `ℋ_u`, `𝒥_i`, and `ℰ_l`

This module defines the canonical extremal `k`-uniform intersecting families introduced in
Section 1 of Andrey Kupavskii, *Structure of non-trivial intersecting families*
(`arXiv:2412.07974`), and establishes their exact sizes, diversities, monotonicity relations,
inclusions, and isomorphisms.

## Main declarations

- `familyH`: the Frankl–Hilton–Milner family `ℋ_u` (1.1), with `card_familyH`,
  `card_familyH_three_eq_two`, and `diversity_familyH_eq_avoid_zero`.
- `intervalI`, `familyJ`: the Han–Kohayakawa–type families `𝒥_i`, with exact sizes,
  `card_familyJ_anti`, `card_familyJ_one_gt_two`, `card_familyJ_succ_lt`, `card_familyJ_succ_eq`,
  and `diversity_familyJ`.
- `familyEAvoid`, `familyE`: the Kostochka–Mubayi families `ℰ_l`, with
  `familyE_subset_familyE_top`, `familyE_top_eq_familyH`, and `familyE_two_iso_familyJ_two`.
-/

namespace Papers.arxiv_2412_07974

open Finset

private lemma choose_le_choose_of_add_le' {m a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ m) :
    m.choose a ≤ m.choose b := by
  induction hba : b - a generalizing a b with
  | zero =>
    have : a = b := by omega
    rw [this]
  | succ r ih =>
    have hstep : m.choose a ≤ m.choose (a + 1) := by
      have hmul : m.choose (a + 1) * (a + 1) = m.choose a * (m - a) := by
        have := Nat.choose_succ_right_eq m a
        linarith
      have hle : m.choose a * (a + 1) ≤ m.choose (a + 1) * (a + 1) := by
        rw [hmul]; exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hle (by omega)
    rcases eq_or_lt_of_le hsum with heq | hlt
    · rw [show a = m - b by omega, Nat.choose_symm (by omega)]
    · exact hstep.trans (ih (a := a + 1) (b := b) (by omega) (by omega) (by omega))

@[expose] public section

/-! ### The family `ℋ_u` -/

/-- The family `ℋ_u` from (1.1): all `k`-subsets of `[n]` containing `[2, u + 1]`, together with
all `k`-subsets containing `1` and intersecting `[2, u + 1]`. -/
def familyH (n k u : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A ↦
    finIcc n 2 (u + 1) ⊆ A ∨ ((∃ x ∈ A, x.val = 0) ∧ ¬ Disjoint A (finIcc n 2 (u + 1)))

lemma familyH_def (n k u : ℕ) :
    familyH n k u = ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A ↦
      finIcc n 2 (u + 1) ⊆ A ∨
        ((∃ x ∈ A, x.val = 0) ∧ ¬ Disjoint A (finIcc n 2 (u + 1))) := by
  rw [familyH]

lemma mem_familyH {n k u : ℕ} (hn : 0 < n) {A : Finset (Fin n)} :
    A ∈ familyH n k u ↔
      #A = k ∧ (finIcc n 2 (u + 1) ⊆ A ∨
        ((⟨0, hn⟩ : Fin n) ∈ A ∧ ¬ Disjoint A (finIcc n 2 (u + 1)))) := by
  simp only [familyH, mem_filter, mem_powersetCard, subset_univ, true_and]
  have h0 : (∃ x ∈ A, x.val = 0) ↔ (⟨0, hn⟩ : Fin n) ∈ A := by
    constructor
    · rintro ⟨x, hx, hxv⟩
      have : x = ⟨0, hn⟩ := Fin.ext hxv
      rwa [← this]
    · intro h; exact ⟨⟨0, hn⟩, h, rfl⟩
  rw [h0]

lemma sized_familyH (n k u : ℕ) : (familyH n k u : Set (Finset (Fin n))).Sized k := by
  intro A hA; exact (mem_powersetCard.mp (mem_filter.mp hA).1).2

lemma intersecting_familyH {n k u : ℕ} (hu : 1 ≤ u) (hun : u + 1 ≤ n) :
    (familyH n k u : Set (Finset (Fin n))).Intersecting := by
  have hn : 0 < n := by omega
  intro A hA B hB hdisj
  obtain ⟨_, hA1 | ⟨hA0, hAh⟩⟩ := (mem_familyH hn).mp hA <;>
    obtain ⟨_, hB1 | ⟨hB0, hBh⟩⟩ := (mem_familyH hn).mp hB
  · have hmem : (⟨1, by omega⟩ : Fin n) ∈ finIcc n 2 (u + 1) := by
      rw [mem_finIcc]; dsimp; omega
    exact Finset.disjoint_left.mp hdisj (hA1 hmem) (hB1 hmem)
  · exact hBh (hdisj.symm.mono_right hA1)
  · exact hAh (hdisj.mono_right hB1)
  · exact Finset.disjoint_left.mp hdisj hA0 hB0

lemma avoid_familyH {n k u : ℕ} (hn : 0 < n) :
    avoid (familyH n k u) ⟨0, hn⟩ =
      ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard k).filter
        fun A ↦ finIcc n 2 (u + 1) ⊆ A := by
  ext A
  simp only [mem_avoid, mem_familyH hn, mem_filter, mem_powersetCard, subset_erase, subset_univ,
    true_and]
  tauto

lemma link_familyH {n k u : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : 1 ≤ u) :
    link (familyH n k u) ⟨0, by omega⟩ =
      ((Finset.univ.erase (⟨0, by omega⟩ : Fin n)).powersetCard (k - 1)).filter
        fun A ↦ ¬ Disjoint A (finIcc n 2 (u + 1)) := by
  have hn0 : 0 < n := by omega
  ext A
  simp only [mem_link, mem_familyH hn0, mem_filter, mem_powersetCard, subset_erase, subset_univ,
    true_and]
  constructor
  · rintro ⟨h0A, hcard, hsub | ⟨_, hhit⟩⟩
    · rw [card_insert_of_notMem h0A] at hcard
      refine ⟨⟨h0A, by omega⟩, fun hdisj ↦ ?_⟩
      have h1 : (⟨1, by omega⟩ : Fin n) ∈ finIcc n 2 (u + 1) := by
        rw [mem_finIcc]; dsimp; omega
      have h1in : (⟨1, by omega⟩ : Fin n) ∈ A := by
        rcases mem_insert.mp (hsub h1) with h | h
        · exact absurd (congrArg Fin.val h) (by simp)
        · exact h
      exact Finset.disjoint_left.mp hdisj h1in h1
    · rw [card_insert_of_notMem h0A] at hcard
      refine ⟨⟨h0A, by omega⟩, fun hdisj ↦ hhit ?_⟩
      exact disjoint_insert_left.mpr ⟨zero_notMem_finIcc (by omega) hn0, hdisj⟩
  · rintro ⟨⟨h0A, hcard⟩, hhit⟩
    refine ⟨h0A, by rw [card_insert_of_notMem h0A]; omega, Or.inr ⟨mem_insert_self _ _, ?_⟩⟩
    exact fun hdisj ↦ hhit (disjoint_insert_left.mp hdisj).2

lemma card_avoid_familyH {n k u : ℕ} (hu : 1 ≤ u) (huk : u ≤ k) (hun : u + 1 ≤ n) :
    #(avoid (familyH n k u) ⟨0, by omega⟩) = (n - u - 1).choose (k - u) := by
  have hn : 0 < n := by omega
  rw [avoid_familyH hn]
  set C := finIcc n 2 (u + 1)
  set R := finIcc n (u + 2) n
  have hCcard : #C = u := by rw [card_finIcc (by omega) (by omega) hun]; omega
  have hRcard : #R = n - u - 1 := by rw [card_finIcc (by omega) (by omega) le_rfl]; omega
  have hdisjCR : Disjoint C R := disjoint_finIcc_of_lt (by omega)
  have heq : ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard k).filter (C ⊆ ·) =
      (R.powersetCard (k - u)).image (C ∪ ·) := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_erase, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨⟨h0A, hcard⟩, hCA⟩
      refine ⟨A \ C, ⟨?_, ?_⟩, union_sdiff_of_subset hCA⟩
      · intro x hx
        obtain ⟨hxA, hxC⟩ := mem_sdiff.mp hx
        have hx0 : x.val ≠ 0 := fun h ↦ by
          have : x = ⟨0, hn⟩ := Fin.ext h
          exact h0A (this ▸ hxA)
        rw [mem_finIcc] at hxC ⊢
        have := x.isLt; omega
      · rw [card_sdiff_of_subset hCA, hcard, hCcard]
    · rintro ⟨B, ⟨hBR, hBcard⟩, rfl⟩
      have hdisjCB : Disjoint C B := hdisjCR.mono_right hBR
      refine ⟨⟨?_, ?_⟩, subset_union_left⟩
      · simp only [mem_union, not_or]
        exact ⟨zero_notMem_finIcc (by omega) hn,
          fun h ↦ zero_notMem_finIcc (by omega) hn (hBR h)⟩
      · rw [card_union_of_disjoint hdisjCB, hCcard, hBcard]; omega
  rw [heq, card_image_of_injOn, card_powersetCard, hRcard]
  intro B₁ hB₁ B₂ hB₂ hEq
  have hd1 : Disjoint C B₁ := hdisjCR.mono_right (mem_powersetCard.mp (mem_coe.mp hB₁)).1
  have hd2 : Disjoint C B₂ := hdisjCR.mono_right (mem_powersetCard.mp (mem_coe.mp hB₂)).1
  have := congrArg (· \ C) hEq
  simpa [union_sdiff_cancel_left hd1, union_sdiff_cancel_left hd2] using this

lemma card_link_familyH {n k u : ℕ} (hu : 1 ≤ u) (hk : 1 ≤ k) (hun : u + 1 ≤ n) :
    #(link (familyH n k u) ⟨0, by omega⟩) =
      (n - 1).choose (k - 1) - (n - u - 1).choose (k - 1) := by
  have hn2 : 2 ≤ n := by omega
  have hn : 0 < n := by omega
  rw [link_familyH hn2 hk hu]
  set U := Finset.univ.erase (⟨0, hn⟩ : Fin n)
  set C := finIcc n 2 (u + 1)
  set R := finIcc n (u + 2) n
  have hUcard : #U = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hRcard : #R = n - u - 1 := by rw [card_finIcc (by omega) (by omega) le_rfl]; omega
  have hpart := card_filter_add_card_filter_not (s := U.powersetCard (k - 1))
    (fun A ↦ ¬ Disjoint A C)
  have hdisj_eq : (U.powersetCard (k - 1)).filter (fun A ↦ ¬ ¬ Disjoint A C) =
      R.powersetCard (k - 1) := by
    ext A
    simp only [mem_filter, not_not, mem_powersetCard, U, C, R]
    constructor
    · rintro ⟨⟨hAU, hcard⟩, hdisj⟩
      refine ⟨fun x hx ↦ ?_, hcard⟩
      have hxU := hAU hx
      have hx0 : x.val ≠ 0 := fun hv ↦ (mem_erase.mp hxU).1 (Fin.ext hv)
      have hxC : x ∉ finIcc n 2 (u + 1) := Finset.disjoint_left.mp hdisj hx
      rw [mem_finIcc] at hxC ⊢; have := x.isLt; omega
    · rintro ⟨hAR, hcard⟩
      refine ⟨⟨fun x hx ↦ ?_, hcard⟩, ?_⟩
      · have hxR := hAR hx; rw [mem_finIcc] at hxR
        exact mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, mem_univ x⟩
      · exact (disjoint_finIcc_of_lt (by omega : u + 1 < u + 2)).symm.mono_left hAR
  rw [hdisj_eq, card_powersetCard, card_powersetCard, hUcard, hRcard] at hpart
  omega

lemma card_familyH {n k u : ℕ} (hu : 1 ≤ u) (huk : u ≤ k) (hun : u + 1 ≤ n) :
    #(familyH n k u) =
      (n - 1).choose (k - 1) - (n - u - 1).choose (k - 1) + (n - u - 1).choose (k - u) := by
  have hn : 0 < n := by omega
  have hsum := card_avoid_add_card_link (familyH n k u) ⟨0, hn⟩
  rw [card_avoid_familyH hu huk hun, card_link_familyH hu (by omega) hun] at hsum
  omega

lemma card_familyH_three_eq_two {n k : ℕ} (hk : 3 ≤ k) (hkn : 4 ≤ n) :
    #(familyH n k 3) = #(familyH n k 2) := by
  rw [card_familyH (by omega) hk hkn, card_familyH (by omega) (by omega) (by omega)]
  have heq4 : n - 3 - 1 = n - 4 := by omega
  have heq3 : n - 2 - 1 = n - 3 := by omega
  rw [heq4, heq3]
  have hp1 : (n - 3).choose (k - 1) = (n - 4).choose (k - 2) + (n - 4).choose (k - 1) := by
    have := Nat.choose_succ_succ (n - 4) (k - 2)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 4 + 1 = n - 3 by omega,
      show k - 2 + 1 = k - 1 by omega] at this
  have hp2 : (n - 3).choose (k - 2) = (n - 4).choose (k - 3) + (n - 4).choose (k - 2) := by
    have := Nat.choose_succ_succ (n - 4) (k - 3)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 4 + 1 = n - 3 by omega,
      show k - 3 + 1 = k - 2 by omega] at this
  have hle1 : (n - 3).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hle2 : (n - 4).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  omega

lemma diversity_familyH_eq_avoid_zero {n k u : ℕ} (hu : 2 ≤ u) (huk : u ≤ k) (h2k : 2 * k < n) :
    (familyH n k u).diversity = #(avoid (familyH n k u) ⟨0, by omega⟩) := by
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle := diversity_le_card_avoid (familyH n k u) ⟨0, hn⟩
  obtain ⟨x, hx⟩ := exists_card_avoid_eq_diversity (familyH n k u)
  suffices #(avoid (familyH n k u) ⟨0, hn⟩) ≤ #(avoid (familyH n k u) x) by omega
  rw [card_avoid_familyH (by omega) huk (by omega)]
  by_cases hx0 : x = ⟨0, hn⟩
  · subst hx0; rw [card_avoid_familyH (by omega) huk (by omega)]
  · set C := finIcc n 2 (u + 1)
    have hy_ex : ∃ y ∈ C, y ≠ x := by
      have hCcard : #C = u := by rw [card_finIcc (by omega) (by omega) (by omega)]; omega
      have hpos : 0 < #(C.erase x) := by
        have := card_erase_le (s := C) (a := x)
        by_cases hxC : x ∈ C
        · rw [card_erase_of_mem hxC, hCcard]; omega
        · rw [erase_eq_of_notMem hxC, hCcard]; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact ⟨y, (mem_erase.mp hy).2, (mem_erase.mp hy).1⟩
    obtain ⟨y, hyC, hyx⟩ := hy_ex
    have hy0 : y ≠ ⟨0, hn⟩ := fun h ↦ zero_notMem_finIcc (by omega) hn (h ▸ hyC)
    set W := ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).erase x).erase y
    have hWcard : #W = n - 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, mem_erase.mpr ⟨hy0, mem_univ y⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hx0, mem_univ x⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    have hinj : #(W.powersetCard (k - 2)) ≤ #(avoid (familyH n k u) x) := by
      refine card_le_card_of_injOn (fun B ↦ insert ⟨0, hn⟩ (insert y B)) ?_ ?_
      · intro B hB
        obtain ⟨hBW, hBcard⟩ := mem_powersetCard.mp (mem_coe.mp hB)
        have h0B : (⟨0, hn⟩ : Fin n) ∉ B := fun h ↦
          (mem_erase.mp (mem_erase.mp (mem_erase.mp (hBW h)).2).2).1 rfl
        have hxB : x ∉ B := fun h ↦
          (mem_erase.mp (mem_erase.mp (hBW h)).2).1 rfl
        have hyB : y ∉ B := fun h ↦ (mem_erase.mp (hBW h)).1 rfl
        refine mem_coe.mpr (mem_avoid.mpr
          ⟨(mem_familyH hn).mpr ⟨?_, Or.inr ⟨mem_insert_self _ _, ?_⟩⟩, ?_⟩)
        · rw [card_insert_of_notMem (by simp [hy0.symm, h0B]), card_insert_of_notMem hyB, hBcard]
          omega
        · exact fun hdisj ↦ Finset.disjoint_left.mp hdisj
            (mem_insert_of_mem (mem_insert_self y B)) hyC
        · simp [hx0, hyx.symm, hxB]
      · intro B₁ hB₁ B₂ hB₂ hEq
        have h01 : (⟨0, hn⟩ : Fin n) ∉ B₁ := fun h ↦
          (mem_erase.mp (mem_erase.mp (mem_erase.mp
            ((mem_powersetCard.mp (mem_coe.mp hB₁)).1 h)).2).2).1 rfl
        have h02 : (⟨0, hn⟩ : Fin n) ∉ B₂ := fun h ↦
          (mem_erase.mp (mem_erase.mp (mem_erase.mp
            ((mem_powersetCard.mp (mem_coe.mp hB₂)).1 h)).2).2).1 rfl
        have hy1 : y ∉ B₁ := fun h ↦
          (mem_erase.mp ((mem_powersetCard.mp (mem_coe.mp hB₁)).1 h)).1 rfl
        have hy2 : y ∉ B₂ := fun h ↦
          (mem_erase.mp ((mem_powersetCard.mp (mem_coe.mp hB₂)).1 h)).1 rfl
        have h1 := congrArg (fun S ↦ (S.erase ⟨0, hn⟩).erase y) hEq
        simpa [erase_insert (show (⟨0, hn⟩ : Fin n) ∉ insert y B₁ by simp [hy0.symm, h01]),
          erase_insert (show (⟨0, hn⟩ : Fin n) ∉ insert y B₂ by simp [hy0.symm, h02]),
          erase_insert hy1, erase_insert hy2] using h1
    rw [card_powersetCard, hWcard] at hinj
    have h1 : (n - u - 1).choose (k - u) ≤ (n - 3).choose (k - u) :=
      Nat.choose_le_choose (k - u) (by omega)
    have h2 : (n - 3).choose (k - u) ≤ (n - 3).choose (k - 2) :=
      choose_le_choose_of_add_le' (by omega) (by omega)
    exact (h1.trans h2).trans hinj

/-! ### The families `𝒥_i` -/

/-- The interval `I_i = [i + 1, k + i]` inside `Fin n` (paper Section 1, p. 2). -/
def intervalI (n k i : ℕ) : Finset (Fin n) :=
  finIcc n (i + 1) (k + i)

lemma intervalI_def (n k i : ℕ) : intervalI n k i = finIcc n (i + 1) (k + i) := by
  rw [intervalI]

lemma card_intervalI {n k i : ℕ} (hki : k + i ≤ n) : #(intervalI n k i) = k := by
  rw [intervalI, card_finIcc (by omega) (by omega) hki]; omega

lemma zero_notMem_intervalI {n k i : ℕ} (hi : 1 ≤ i) (hn : 0 < n) :
    (⟨0, hn⟩ : Fin n) ∉ intervalI n k i :=
  zero_notMem_finIcc (by omega) hn

/-- The family `𝒥_i` from Section 1: `{I_1, I_i}` together with all `k`-subsets of `[n]`
containing `1` and intersecting both `I_1` and `I_i`. -/
def familyJ (n k i : ℕ) : Finset (Finset (Fin n)) :=
  maxIntersectingWithAvoid n k {intervalI n k 1, intervalI n k i}

lemma familyJ_def (n k i : ℕ) :
    familyJ n k i = maxIntersectingWithAvoid n k {intervalI n k 1, intervalI n k i} := by
  rw [familyJ]

lemma mem_familyJ {n k i : ℕ} (hn : 0 < n) {F : Finset (Fin n)} :
    F ∈ familyJ n k i ↔
      (F = intervalI n k 1 ∨ F = intervalI n k i) ∨
        (#F = k ∧ (⟨0, hn⟩ : Fin n) ∈ F ∧
          ¬ Disjoint F (intervalI n k 1) ∧ ¬ Disjoint F (intervalI n k i)) := by
  simp only [familyJ, mem_maxIntersectingWithAvoid hn, mem_insert, mem_singleton,
    forall_eq_or_imp, forall_eq]

lemma sized_familyJ {n k i : ℕ} (h1 : k + 1 ≤ n) (hi : k + i ≤ n) :
    (familyJ n k i : Set (Finset (Fin n))).Sized k := by
  apply sized_maxIntersectingWithAvoid (by omega)
  intro M hM
  simp only [mem_coe, mem_insert, mem_singleton] at hM
  rcases hM with rfl | rfl
  · exact card_intervalI h1
  · exact card_intervalI hi

lemma intersecting_familyJ {n k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hki : k + i ≤ n) :
    (familyJ n k i : Set (Finset (Fin n))).Intersecting := by
  apply intersecting_maxIntersectingWithAvoid (by omega)
  intro A hA B hB hdisj
  simp only [mem_coe, mem_insert, mem_singleton] at hA hB
  have hmem : (⟨k, by omega⟩ : Fin n) ∈ intervalI n k 1 ∧
      (⟨k, by omega⟩ : Fin n) ∈ intervalI n k i := by
    simp only [intervalI, mem_finIcc]; omega
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact Finset.disjoint_left.mp hdisj hmem.1 hmem.1
  · exact Finset.disjoint_left.mp hdisj hmem.1 hmem.2
  · exact Finset.disjoint_left.mp hdisj hmem.2 hmem.1
  · exact Finset.disjoint_left.mp hdisj hmem.2 hmem.2

lemma intervalI_one_ne_of_ge_two {n k i : ℕ} (hk : 1 ≤ k) (hi : 2 ≤ i) (hki : k + i ≤ n) :
    intervalI n k 1 ≠ intervalI n k i := by
  intro h
  have h1 : (⟨1, by omega⟩ : Fin n) ∈ intervalI n k 1 := by
    rw [intervalI, mem_finIcc]; dsimp; omega
  rw [h, intervalI, mem_finIcc] at h1
  dsimp at h1; omega

lemma card_avoid_familyJ_one {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < n) :
    #(avoid (familyJ n k 1) ⟨0, by omega⟩) = 1 := by
  rw [familyJ, avoid_maxIntersectingWithAvoid (by omega)]
  · simp
  · intro M hM
    simp only [mem_insert, mem_singleton] at hM
    rcases hM with rfl | rfl <;> exact zero_notMem_intervalI (by omega) (by omega)

lemma card_avoid_familyJ_ge_two {n k i : ℕ} (hk : 1 ≤ k) (hi : 2 ≤ i) (hik : i ≤ k)
    (h2k : 2 * k < n) :
    #(avoid (familyJ n k i) ⟨0, by omega⟩) = 2 := by
  rw [familyJ, avoid_maxIntersectingWithAvoid (by omega)]
  · rw [card_pair (intervalI_one_ne_of_ge_two hk hi (by omega))]
  · intro M hM
    simp only [mem_insert, mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact zero_notMem_intervalI (by omega) (by omega)
    · exact zero_notMem_intervalI (by omega) (by omega)

lemma card_link_familyJ {n k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (h2k : 2 * k < n) :
    #(link (familyJ n k i) ⟨0, by omega⟩) + 2 * (n - k - 1).choose (k - 1) =
      (n - 1).choose (k - 1) + (n - k - i).choose (k - 1) := by
  have hn : 0 < n := by omega
  have hlink := link_maxIntersectingWithAvoid (n := n) (k := k) hn (by omega)
    (ℳ := {intervalI n k 1, intervalI n k i}) (by
      intro M hM; simp only [mem_insert, mem_singleton] at hM
      rcases hM with rfl | rfl
      · exact zero_notMem_intervalI (by omega) hn
      · exact zero_notMem_intervalI hi hn)
  rw [familyJ, hlink]
  set U := Finset.univ.erase (⟨0, hn⟩ : Fin n)
  set S := U.powersetCard (k - 1)
  set D1 := S.filter fun A ↦ Disjoint A (intervalI n k 1)
  set D2 := S.filter fun A ↦ Disjoint A (intervalI n k i)
  have hcomp : (S.filter fun A ↦ ∀ M ∈ ({intervalI n k 1, intervalI n k i} : Finset _),
      ¬ Disjoint A M) = S \ (D1 ∪ D2) := by
    ext A
    simp only [mem_filter, mem_sdiff, mem_union, D1, D2, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq]
    tauto
  rw [hcomp]
  have hsub : D1 ∪ D2 ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard_sdiff : #(S \ (D1 ∪ D2)) + #(D1 ∪ D2) = #S := by
    rw [card_sdiff_of_subset hsub]; exact Nat.sub_add_cancel (card_le_card hsub)
  have hinc := card_union_add_card_inter D1 D2
  have hS : #S = (n - 1).choose (k - 1) := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hI1sub : intervalI n k 1 ⊆ U := fun x hx ↦
    mem_erase.mpr ⟨fun h ↦ zero_notMem_intervalI (by omega) hn (h ▸ hx), mem_univ x⟩
  have hIisub : intervalI n k i ⊆ U := fun x hx ↦
    mem_erase.mpr ⟨fun h ↦ zero_notMem_intervalI hi hn (h ▸ hx), mem_univ x⟩
  have hD1 : #D1 = (n - k - 1).choose (k - 1) := by
    have heq : D1 = (U \ intervalI n k 1).powersetCard (k - 1) := by
      ext A; simp only [D1, S, mem_filter, mem_powersetCard, subset_sdiff]; tauto
    rw [heq, card_powersetCard, card_sdiff_of_subset hI1sub, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, card_intervalI (by omega)]
    congr 1; omega
  have hD2 : #D2 = (n - k - 1).choose (k - 1) := by
    have heq : D2 = (U \ intervalI n k i).powersetCard (k - 1) := by
      ext A; simp only [D2, S, mem_filter, mem_powersetCard, subset_sdiff]; tauto
    rw [heq, card_powersetCard, card_sdiff_of_subset hIisub, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, card_intervalI (by omega)]
    congr 1; omega
  have hD12 : #(D1 ∩ D2) = (n - k - i).choose (k - 1) := by
    have hun : intervalI n k 1 ∪ intervalI n k i = finIcc n 2 (k + i) := by
      ext x; simp only [mem_union, intervalI, mem_finIcc]; omega
    have hUsub : finIcc n 2 (k + i) ⊆ U := fun x hx ↦
      mem_erase.mpr ⟨fun h ↦ zero_notMem_finIcc (by omega) hn (h ▸ hx), mem_univ x⟩
    have heq : D1 ∩ D2 = (U \ finIcc n 2 (k + i)).powersetCard (k - 1) := by
      ext A
      simp only [mem_inter, D1, D2, S, mem_filter, mem_powersetCard, subset_sdiff, ← hun,
        disjoint_union_right]
      tauto
    rw [heq, card_powersetCard, card_sdiff_of_subset hUsub, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, card_finIcc (by omega) (by omega) (by omega)]
    congr 1; omega
  omega

lemma card_familyJ_one {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < n) :
    #(familyJ n k 1) = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  have hsum := card_avoid_add_card_link (familyJ n k 1) ⟨0, by omega⟩
  have hav := card_avoid_familyJ_one hk h2k
  have hlk := card_link_familyJ (i := 1) (by omega) hk h2k
  have hle : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  omega

lemma card_familyJ_ge_two_add {n k i : ℕ} (hi : 2 ≤ i) (hik : i ≤ k) (h2k : 2 * k < n) :
    #(familyJ n k i) + 2 * (n - k - 1).choose (k - 1) =
      (n - 1).choose (k - 1) + (n - k - i).choose (k - 1) + 2 := by
  have hsum := card_avoid_add_card_link (familyJ n k i) ⟨0, by omega⟩
  have hav := card_avoid_familyJ_ge_two (by omega) hi hik h2k
  have hlk := card_link_familyJ (by omega) hik h2k
  omega

lemma card_familyJ_two {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k < n) :
    #(familyJ n k 2) =
      (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) - (n - k - 2).choose (k - 2) + 2 := by
  have h := card_familyJ_ge_two_add (i := 2) le_rfl hk h2k
  have hp : (n - k - 1).choose (k - 1) =
      (n - k - 2).choose (k - 2) + (n - k - 2).choose (k - 1) := by
    have := Nat.choose_succ_succ (n - k - 2) (k - 2)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - k - 2 + 1 = n - k - 1 by omega,
      show k - 2 + 1 = k - 1 by omega] at this
  have hle : (n - k - 1).choose (k - 1) + (n - k - 2).choose (k - 2) ≤ (n - 1).choose (k - 1) := by
    have h1 : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    have h2 : (n - k - 2).choose (k - 2) ≤ (n - 2).choose (k - 2) :=
      Nat.choose_le_choose (k - 2) (by omega)
    have hp0 : (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
      have := Nat.choose_succ_succ (n - 2) (k - 2)
      rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega,
        show k - 2 + 1 = k - 1 by omega] at this
    omega
  omega

lemma card_familyJ_one_gt_two {n k : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n) :
    #(familyJ n k 2) < #(familyJ n k 1) := by
  rw [card_familyJ_one (by omega) h2k, card_familyJ_two (by omega) h2k]
  have hle : (n - k - 1).choose (k - 1) + (n - k - 2).choose (k - 2) ≤ (n - 1).choose (k - 1) := by
    have hp0 : (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
      have := Nat.choose_succ_succ (n - 2) (k - 2)
      rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega,
        show k - 2 + 1 = k - 1 by omega] at this
    have h1 := Nat.choose_le_choose (k - 1) (by omega : n - k - 1 ≤ n - 2)
    have h2 := Nat.choose_le_choose (k - 2) (by omega : n - k - 2 ≤ n - 2)
    omega
  have hgt : 2 ≤ (n - k - 2).choose (k - 2) := by
    calc 2 ≤ k - 1 := by omega
      _ = (k - 1).choose (k - 2) := by
        rw [Nat.choose_symm_of_eq_add (by omega : k - 1 = (k - 2) + 1), Nat.choose_one_right]
      _ ≤ (n - k - 2).choose (k - 2) := Nat.choose_le_choose (k - 2) (by omega)
  omega

lemma card_familyJ_succ_add {n k i : ℕ} (hi : 2 ≤ i) (hik : i + 1 ≤ k) (h2k : 2 * k < n) :
    #(familyJ n k (i + 1)) + (n - k - i - 1).choose (k - 2) = #(familyJ n k i) := by
  have h1 := card_familyJ_ge_two_add hi (by omega) h2k
  have h2 := card_familyJ_ge_two_add (by omega : 2 ≤ i + 1) hik h2k
  have hp : (n - k - i).choose (k - 1) =
      (n - k - i - 1).choose (k - 2) + (n - k - (i + 1)).choose (k - 1) := by
    have := Nat.choose_succ_succ (n - k - i - 1) (k - 2)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - k - i - 1 + 1 = n - k - i by omega,
      show k - 2 + 1 = k - 1 by omega, show n - k - i - 1 = n - k - (i + 1) by omega] at this
  omega

lemma card_familyJ_anti_step {n k i : ℕ} (hi : 1 ≤ i) (hik : i + 1 ≤ k) (hk : 4 ≤ k)
    (h2k : 2 * k < n) :
    #(familyJ n k (i + 1)) ≤ #(familyJ n k i) := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · exact (card_familyJ_one_gt_two hk h2k).le
  · have := card_familyJ_succ_add hi2 hik h2k; omega

lemma card_familyJ_anti {n k i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hk : 4 ≤ k) (h2k : 2 * k < n) :
    #(familyJ n k j) ≤ #(familyJ n k i) := by
  induction h : j - i generalizing j with
  | zero =>
    have : j = i := by omega
    rw [this]
  | succ d ih =>
    have hstep := card_familyJ_anti_step (i := j - 1) (by omega) (by omega) hk h2k
    rw [show j - 1 + 1 = j by omega] at hstep
    exact hstep.trans (ih (j := j - 1) (by omega) (by omega) (by omega))

lemma card_familyJ_succ_lt {n k i : ℕ} (hi : 2 ≤ i) (hik : i + 1 ≤ k) (hk : 4 ≤ k)
    (hn : 2 * k + i - 1 ≤ n) :
    #(familyJ n k (i + 1)) < #(familyJ n k i) := by
  have h := card_familyJ_succ_add (n := n) (k := k) (i := i) hi hik (by omega)
  have hpos : 0 < (n - k - i - 1).choose (k - 2) := Nat.choose_pos (by omega)
  omega

lemma card_familyJ_lt_of_lt {n k i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hjk : j ≤ k)
    (hk : 4 ≤ k) (hn : 2 * k + i - 1 ≤ n) :
    #(familyJ n k j) < #(familyJ n k i) :=
  (card_familyJ_anti (i := i + 1) (j := j) (by omega) (by omega) hjk hk (by omega)).trans_lt
    (card_familyJ_succ_lt hi (by omega) hk hn)

lemma card_familyJ_succ_eq {n k i : ℕ} (hi : 2 ≤ i) (hik : i + 1 ≤ k)
    (h2k : 2 * k < n) (hn : n < 2 * k + i - 1) :
    #(familyJ n k (i + 1)) = #(familyJ n k i) := by
  have h := card_familyJ_succ_add hi hik h2k
  have h0 : (n - k - i - 1).choose (k - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  omega

lemma card_familyJ_four_two_eq_familyH_three {n : ℕ} (hn : 8 < n) :
    #(familyJ n 4 2) = #(familyH n 4 3) := by
  rw [card_familyJ_two (by omega) (by omega), card_familyH (by omega) (by omega) (by omega)]
  have heq4 : n - 3 - 1 = n - 4 := by omega
  have heq5 : n - 4 - 1 = n - 5 := by omega
  have heq6 : n - 4 - 2 = n - 6 := by omega
  have h41 : 4 - 1 = 3 := rfl
  have h42 : 4 - 2 = 2 := rfl
  have h43 : 4 - 3 = 1 := rfl
  rw [heq4, heq5, heq6, h41, h42, h43]
  have hp1 : (n - 4).choose 3 = (n - 5).choose 2 + (n - 5).choose 3 := by
    have := Nat.choose_succ_succ (n - 5) 2
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 5 + 1 = n - 4 by omega] at this
  have hp2 : (n - 5).choose 2 = (n - 6).choose 1 + (n - 6).choose 2 := by
    have := Nat.choose_succ_succ (n - 6) 1
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 6 + 1 = n - 5 by omega] at this
  have h1 : (n - 4).choose 1 = n - 4 := Nat.choose_one_right _
  have h2 : (n - 6).choose 1 = n - 6 := Nat.choose_one_right _
  have hle : (n - 4).choose 3 ≤ (n - 1).choose 3 := Nat.choose_le_choose 3 (by omega)
  omega

lemma diversity_familyJ {n k i : ℕ} (hk : 4 ≤ k) (hi : 2 ≤ i) (hik : i ≤ k) (h2k : 2 * k < n) :
    (familyJ n k i).diversity = 2 := by
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle : (familyJ n k i).diversity ≤ 2 :=
    (diversity_le_card_avoid (familyJ n k i) ⟨0, hn⟩).trans_eq
      (card_avoid_familyJ_ge_two (by omega) hi hik h2k)
  obtain ⟨x, hx⟩ := exists_card_avoid_eq_diversity (familyJ n k i)
  suffices 2 ≤ #(avoid (familyJ n k i) x) by omega
  by_cases hx0 : x = ⟨0, hn⟩
  · subst hx0; rw [card_avoid_familyJ_ge_two (by omega) hi hik h2k]
  · have hI1 : k - 1 ≤ #(intervalI n k 1 \ {x}) := by
      have hsub := card_le_card (sdiff_union_self_eq_union (s := intervalI n k 1) (t := {x}) ▸
        subset_union_left (s₁ := intervalI n k 1) (s₂ := {x}))
      have h3 := card_union_le (intervalI n k 1 \ {x}) {x}
      rw [card_intervalI (by omega)] at hsub
      rw [card_singleton] at h3; omega
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #(intervalI n k 1 \ {x}))
    obtain ⟨ha1, hax⟩ := mem_sdiff.mp ha
    have hax' : a ≠ x := by simpa using hax
    have ha0 : a ≠ ⟨0, hn⟩ := fun h ↦ zero_notMem_intervalI (by omega) hn (h ▸ ha1)
    have hIi : k - 2 ≤ #(intervalI n k i \ {x, a}) := by
      have hsub := card_le_card (sdiff_union_self_eq_union (s := intervalI n k i) (t := {x, a}) ▸
        subset_union_left (s₁ := intervalI n k i) (s₂ := {x, a}))
      have hle2 := card_union_le (intervalI n k i \ {x, a}) {x, a}
      have hpair : #({x, a} : Finset (Fin n)) ≤ 2 := card_le_two
      rw [card_intervalI (by omega)] at hsub; omega
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < #(intervalI n k i \ {x, a}))
    obtain ⟨hbi, hba⟩ := mem_sdiff.mp hb
    have hbx : b ≠ x := fun h ↦ hba (by simp [h])
    have hba' : b ≠ a := fun h ↦ hba (by simp [h])
    have hb0 : b ≠ ⟨0, hn⟩ := fun h ↦ zero_notMem_intervalI (by omega) hn (h ▸ hbi)
    set W : Finset (Fin n) := Finset.univ \ {⟨0, hn⟩, x, a, b}
    have hWcard : n - 4 ≤ #W := by
      have hle4 : #({⟨0, hn⟩, x, a, b} : Finset (Fin n)) ≤ 4 := by
        calc #({⟨0, hn⟩, x, a, b} : Finset (Fin n))
            ≤ #({x, a, b} : Finset (Fin n)) + 1 := card_insert_le _ _
          _ ≤ #({a, b} : Finset (Fin n)) + 1 + 1 := by linarith [card_insert_le x {a, b}]
          _ ≤ 4 := by linarith [card_le_two (a := a) (b := b)]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    have hinj : #(W.powersetCard (k - 3)) ≤ #(avoid (familyJ n k i) x) := by
      refine card_le_card_of_injOn (fun B ↦ insert ⟨0, hn⟩ (insert a (insert b B))) ?_ ?_
      · intro B hB
        obtain ⟨hBW, hBcard⟩ := mem_powersetCard.mp (mem_coe.mp hB)
        have hnot : ∀ z ∈ ({⟨0, hn⟩, x, a, b} : Finset (Fin n)), z ∉ B := fun z hz hB' ↦
          (mem_sdiff.mp (hBW hB')).2 hz
        have h0B := hnot ⟨0, hn⟩ (by simp)
        have hxB := hnot x (by simp)
        have haB := hnot a (by simp)
        have hbB := hnot b (by simp)
        refine mem_coe.mpr (mem_avoid.mpr
          ⟨(mem_familyJ hn).mpr (Or.inr ⟨?_, mem_insert_self _ _, ?_, ?_⟩), ?_⟩)
        · rw [card_insert_of_notMem (by simp [ha0.symm, hb0.symm, h0B]),
            card_insert_of_notMem (by simp [hba'.symm, haB]),
            card_insert_of_notMem hbB, hBcard]; omega
        · exact fun hd ↦ Finset.disjoint_left.mp hd
            (mem_insert_of_mem (mem_insert_self a _)) ha1
        · exact fun hd ↦ Finset.disjoint_left.mp hd
            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self b _))) hbi
        · simp [hx0, hax'.symm, hbx.symm, hxB]
      · intro B₁ hB₁ B₂ hB₂ hEq
        have hnot1 : ∀ z ∈ ({⟨0, hn⟩, x, a, b} : Finset (Fin n)), z ∉ B₁ := fun z hz hB' ↦
          (mem_sdiff.mp ((mem_powersetCard.mp (mem_coe.mp hB₁)).1 hB')).2 hz
        have hnot2 : ∀ z ∈ ({⟨0, hn⟩, x, a, b} : Finset (Fin n)), z ∉ B₂ := fun z hz hB' ↦
          (mem_sdiff.mp ((mem_powersetCard.mp (mem_coe.mp hB₂)).1 hB')).2 hz
        have h1 := congrArg (fun S ↦ ((S.erase ⟨0, hn⟩).erase a).erase b) hEq
        have h01 := hnot1 ⟨0, hn⟩ (by simp); have h02 := hnot2 ⟨0, hn⟩ (by simp)
        have ha1' := hnot1 a (by simp); have ha2' := hnot2 a (by simp)
        have hb1' := hnot1 b (by simp); have hb2' := hnot2 b (by simp)
        have hne1 : (⟨0, hn⟩ : Fin n) ∉ insert a (insert b B₁) := by
          simp [ha0.symm, hb0.symm, h01]
        have hne2 : (⟨0, hn⟩ : Fin n) ∉ insert a (insert b B₂) := by
          simp [ha0.symm, hb0.symm, h02]
        simpa [erase_insert hne1, erase_insert hne2,
          erase_insert (show a ∉ insert b B₁ by simp [hba'.symm, ha1']),
          erase_insert (show a ∉ insert b B₂ by simp [hba'.symm, ha2']),
          erase_insert hb1', erase_insert hb2'] using h1
    rw [card_powersetCard] at hinj
    have hge2 : 2 ≤ (#W).choose (k - 3) := by
      calc 2 ≤ k - 2 := by omega
        _ = (k - 2).choose (k - 3) := by
          rw [Nat.choose_symm_of_eq_add (by omega : k - 2 = (k - 3) + 1), Nat.choose_one_right]
        _ ≤ (#W).choose (k - 3) := Nat.choose_le_choose (k - 3) (by omega)
    exact hge2.trans hinj

/-! ### The families `ℰ_l` -/

/-- The `avoid 0`-part of `ℰ_l`: `{[2, k] ∪ {x} | x ∈ [k + 1, k + l]}`. -/
def familyEAvoid (n k l : ℕ) : Finset (Finset (Fin n)) :=
  (finIcc n (k + 1) (k + l)).image fun x ↦ insert x (finIcc n 2 k)

/-- The canonical family `ℰ_l` from Section 1 (`0 ≤ l ≤ n - k`): the inclusion-maximal `k`-uniform
intersecting family whose sets avoiding `1` are `[2, k] ∪ {x}` for `x ∈ [k + 1, k + l]`. -/
def familyE (n k l : ℕ) : Finset (Finset (Fin n)) :=
  maxIntersectingWithAvoid n k (familyEAvoid n k l)

lemma familyEAvoid_def (n k l : ℕ) :
    familyEAvoid n k l = (finIcc n (k + 1) (k + l)).image fun x ↦ insert x (finIcc n 2 k) := by
  rw [familyEAvoid]

lemma familyE_def (n k l : ℕ) :
    familyE n k l = maxIntersectingWithAvoid n k (familyEAvoid n k l) := by
  rw [familyE]

lemma card_familyEAvoid {n k l : ℕ} (hk : 2 ≤ k) (hkl : k + l ≤ n) :
    #(familyEAvoid n k l) = l := by
  rw [familyEAvoid, card_image_of_injOn]
  · rw [card_finIcc (by omega) (by omega) hkl]; omega
  · intro x hx y hy hEq
    dsimp only at hEq
    have hxC : x ∉ finIcc n 2 k := by rw [mem_coe, mem_finIcc] at hx; rw [mem_finIcc]; omega
    have hx_in : x ∈ insert y (finIcc n 2 k) := hEq ▸ mem_insert_self x _
    rcases mem_insert.mp hx_in with h | h
    · exact h
    · exact (hxC h).elim

lemma sized_familyEAvoid {n k l : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (familyEAvoid n k l : Set (Finset (Fin n))).Sized k := by
  intro M hM
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hM
  have hxC : x ∉ finIcc n 2 k := by rw [mem_finIcc] at hx ⊢; omega
  rw [card_insert_of_notMem hxC, card_finIcc (by omega) (by omega) hkn]; omega

lemma intersecting_familyEAvoid {n k l : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (familyEAvoid n k l : Set (Finset (Fin n))).Intersecting := by
  intro A hA B hB hdisj
  obtain ⟨_, _, rfl⟩ := mem_image.mp hA
  obtain ⟨_, _, rfl⟩ := mem_image.mp hB
  have h1 : (⟨1, by omega⟩ : Fin n) ∈ finIcc n 2 k := by
    rw [mem_finIcc]; dsimp; omega
  exact Finset.disjoint_left.mp hdisj (mem_insert_of_mem h1) (mem_insert_of_mem h1)

lemma avoid_familyE {n k l : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    avoid (familyE n k l) ⟨0, hn⟩ = familyEAvoid n k l := by
  rw [familyE, avoid_maxIntersectingWithAvoid hn]
  intro M hM
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hM
  rw [mem_finIcc] at hx
  simp only [mem_insert, not_or]
  exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
    zero_notMem_finIcc (by omega) hn⟩

lemma familyE_subset_familyE_top {n k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (hln : k + l ≤ n) :
    familyE n k l ⊆ familyE n k (n - k) := by
  have hn : 0 < n := by omega
  intro F hF
  rw [familyE, mem_maxIntersectingWithAvoid hn] at hF ⊢
  rcases hF with hM | ⟨hcard, h0F, hhit⟩
  · left
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hM
    exact mem_image.mpr ⟨x, finIcc_subset_finIcc le_rfl (by omega) hx, rfl⟩
  · right
    refine ⟨hcard, h0F, fun M hM hdisj ↦ ?_⟩
    have hdisjC : Disjoint F (finIcc n 2 k) := by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hM
      exact (disjoint_insert_right.mp hdisj).2
    have hF_sub : finIcc n (k + 1) (k + l) ⊆ F := by
      intro x hx
      have hxM : insert x (finIcc n 2 k) ∈ familyEAvoid n k l :=
        mem_image.mpr ⟨x, hx, rfl⟩
      have hnh := hhit _ hxM
      by_contra hxF
      exact hnh (disjoint_insert_right.mpr ⟨hxF, hdisjC⟩)
    have hle := card_le_card (subset_erase.mpr ⟨hF_sub, zero_notMem_finIcc (by omega) hn⟩)
    rw [card_finIcc (by omega) (by omega) hln, card_erase_of_mem h0F, hcard] at hle
    omega

lemma familyE_top_eq_familyH {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k < n) :
    familyE n k (n - k) = familyH n k (k - 1) := by
  have hn : 0 < n := by omega
  ext F
  rw [familyE, mem_maxIntersectingWithAvoid hn, mem_familyH hn, show k - 1 + 1 = k by omega]
  constructor
  · rintro (hM | ⟨hcard, h0F, hhit⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hM
      have hxC : x ∉ finIcc n 2 k := by rw [mem_finIcc] at hx ⊢; omega
      exact ⟨by rw [card_insert_of_notMem hxC, card_finIcc (by omega) (by omega) (by omega)]; omega,
        Or.inl (subset_insert x _)⟩
    · refine ⟨hcard, Or.inr ⟨h0F, fun hdisj ↦ ?_⟩⟩
      have hsub : finIcc n (k + 1) n ⊆ F := by
        intro x hx
        by_contra hxF
        exact hhit (insert x (finIcc n 2 k))
          (mem_image.mpr ⟨x, by rwa [show k + (n - k) = n by omega], rfl⟩)
          (disjoint_insert_right.mpr ⟨hxF, hdisj⟩)
      have hle := card_le_card (subset_erase.mpr ⟨hsub, zero_notMem_finIcc (by omega) hn⟩)
      rw [card_finIcc (by omega) (by omega) le_rfl, card_erase_of_mem h0F, hcard] at hle
      omega
  · rintro ⟨hcard, hsub | ⟨h0F, hhit⟩⟩
    · by_cases h0F : (⟨0, hn⟩ : Fin n) ∈ F
      · right
        refine ⟨hcard, h0F, fun M hM hdisj ↦ ?_⟩
        obtain ⟨_, _, rfl⟩ := mem_image.mp hM
        have h1 : (⟨1, by omega⟩ : Fin n) ∈ finIcc n 2 k := by
          rw [mem_finIcc]; dsimp; omega
        exact Finset.disjoint_left.mp hdisj (hsub h1) (mem_insert_of_mem h1)
      · left
        have hdiff_card : #(F \ finIcc n 2 k) = 1 := by
          rw [card_sdiff_of_subset hsub, hcard, card_finIcc (by omega) (by omega) (by omega)]
          omega
        obtain ⟨x, hx_eq⟩ := card_eq_one.mp hdiff_card
        have hxmem : x ∈ F \ finIcc n 2 k := hx_eq ▸ mem_singleton_self x
        obtain ⟨hxF, hxC⟩ := mem_sdiff.mp hxmem
        have hx_ne0 : x ≠ ⟨0, hn⟩ := fun h ↦ h0F (h ▸ hxF)
        have hx_icc : x ∈ finIcc n (k + 1) (k + (n - k)) := by
          rw [show k + (n - k) = n by omega, mem_finIcc]
          rw [mem_finIcc] at hxC
          have := x.isLt; have hv : x.val ≠ 0 := fun h ↦ hx_ne0 (Fin.ext h); omega
        refine mem_image.mpr ⟨x, hx_icc, ?_⟩
        ext y
        simp only [mem_insert]
        constructor
        · rintro (rfl | hy)
          · exact hxF
          · exact hsub hy
        · intro hyF
          by_cases hyC : y ∈ finIcc n 2 k
          · exact Or.inr hyC
          · left
            have : y ∈ F \ finIcc n 2 k := mem_sdiff.mpr ⟨hyF, hyC⟩
            rw [hx_eq, mem_singleton] at this
            exact this
    · right
      refine ⟨hcard, h0F, fun M hM hdisj ↦ ?_⟩
      obtain ⟨_, _, rfl⟩ := mem_image.mp hM
      exact hhit (disjoint_insert_right.mp hdisj).2

lemma familyE_two_iso_familyJ_two {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k < n) :
    Finset.FamilyIsomorphic (familyE n k 2) (familyJ n k 2) := by
  have hn : 0 < n := by omega
  let p1 : Fin n := ⟨1, by omega⟩
  let pk : Fin n := ⟨k, by omega⟩
  let pk1 : Fin n := ⟨k + 1, by omega⟩
  let e : Fin n ≃ Fin n := Equiv.swap p1 pk
  have hp1_val : p1.val = 1 := rfl
  have hpk_val : pk.val = k := rfl
  have hpk1_val : pk1.val = k + 1 := rfl
  have he0 : e ⟨0, hn⟩ = ⟨0, hn⟩ := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
      have := congrArg Fin.val h <;> simp only [hp1_val, hpk_val] at this <;> omega
  have hek1 : e pk1 = pk1 := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
      have := congrArg Fin.val h <;> simp only [hpk1_val, hp1_val, hpk_val] at this <;> omega
  rw [Finset.familyIsomorphic_iff]
  refine ⟨e, ?_⟩
  rw [familyE, ← maxIntersectingWithAvoid_map_equiv hn e he0, familyJ]
  congr 1
  ext M
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, familyEAvoid, mem_image,
    mem_insert, mem_singleton]
  have h1_mem : pk ∈ finIcc n (k + 1) (k + 2) := by rw [mem_finIcc, hpk_val]; omega
  have h2_mem : pk1 ∈ finIcc n (k + 1) (k + 2) := by rw [mem_finIcc, hpk1_val]; omega
  have hpair : finIcc n (k + 1) (k + 2) = {pk, pk1} := by
    ext x; simp only [mem_finIcc, mem_insert, mem_singleton, Fin.ext_iff, hpk_val, hpk1_val]; omega
  have hmap1 : (insert pk (finIcc n 2 k)).map e.toEmbedding = intervalI n k 1 := by
    ext y
    simp only [mem_map, Equiv.coe_toEmbedding, mem_insert, mem_finIcc, intervalI]
    constructor
    · rintro ⟨x, rfl | hx, rfl⟩
      · simp [e, hp1_val]; omega
      · by_cases hx1 : x = p1
        · rw [hx1]; simp [e, hpk_val]; omega
        · have hxk : x ≠ pk := fun h ↦ by
            have := congrArg Fin.val h; rw [hpk_val] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hx1 hxk]; omega
    · intro hy
      refine ⟨e y, ?_, Equiv.swap_apply_self _ _ y⟩
      by_cases hy1 : y = p1
      · rw [hy1]; left; simp [e]
      · by_cases hyk : y = pk
        · rw [hyk]; right; simp [e, hp1_val]; omega
        · right
          rw [Equiv.swap_apply_of_ne_of_ne hy1 hyk]
          have : y.val ≠ 1 := fun h ↦ hy1 (Fin.ext h)
          have : y.val ≠ k := fun h ↦ hyk (Fin.ext h)
          omega
  have hmap2 : (insert pk1 (finIcc n 2 k)).map e.toEmbedding = intervalI n k 2 := by
    ext y
    simp only [mem_map, Equiv.coe_toEmbedding, mem_insert, mem_finIcc, intervalI]
    constructor
    · rintro ⟨x, rfl | hx, rfl⟩
      · rw [hek1, hpk1_val]; omega
      · by_cases hx1 : x = p1
        · rw [hx1]; simp [e, hpk_val]; omega
        · have hxk : x ≠ pk := fun h ↦ by
            have := congrArg Fin.val h; rw [hpk_val] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hx1 hxk]
          have : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h); omega
    · intro hy
      refine ⟨e y, ?_, Equiv.swap_apply_self _ _ y⟩
      by_cases hyk1 : y = pk1
      · rw [hyk1, hek1]; left; rfl
      · by_cases hyk : y = pk
        · rw [hyk]; right; simp [e, hp1_val]; omega
        · right
          have hy1 : y ≠ p1 := fun h ↦ by
            have := congrArg Fin.val h; rw [hp1_val] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hy1 hyk]
          have : y.val ≠ k := fun h ↦ hyk (Fin.ext h)
          have : y.val ≠ k + 1 := fun h ↦ hyk1 (Fin.ext h); omega
  constructor
  · rintro ⟨A, ⟨x, hx, rfl⟩, rfl⟩
    rw [hpair, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hmap1
    · exact Or.inr hmap2
  · rintro (rfl | rfl)
    · exact ⟨insert pk (finIcc n 2 k), ⟨pk, h1_mem, rfl⟩, hmap1⟩
    · exact ⟨insert pk1 (finIcc n 2 k), ⟨pk1, h2_mem, rfl⟩, hmap2⟩

end

end Papers.arxiv_2412_07974
