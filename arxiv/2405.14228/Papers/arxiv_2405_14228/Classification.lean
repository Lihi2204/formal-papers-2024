module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jany, Alberto Ravagnani,
   "$t$-Balanced Codes with the Kendall-$\tau$ Metric", arXiv:2405.14228 (arXiv:2405.14228v1,
   2024-05-23), https://arxiv.org/abs/2405.14228v1. Original paper copyright (c) 2024 Benjamin Jany,
   Alberto Ravagnani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14228.Nonexistence

/-!
# Classification of $2$-Balanced Codes and Full Characterization (`arXiv:2405.14228v1`)

This module formalizes the classification of $2$-balanced codes as translates of the alternating
group $A_n$ together with the complete characterization of $t$-balanced codes and Kendall-$\tau$
MDS codes of cardinality $n! / t!$ from Section 4 (`lines 482–529`) of Benjamin Jany and Alberto
Ravagnani, *$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`).

## Main declarations

* `Papers.arxiv_2405_14228.eq_alternatingGroupCode_of_one_mem_isTBalancedCode_two`,
  `Papers.arxiv_2405_14228.eq_map_mulLeft_alternatingGroupCode_of_isTBalancedCode_two`,
  `Papers.arxiv_2405_14228.eq_map_mulRight_alternatingGroupCode_of_isTBalancedCode_two`,
  `Papers.arxiv_2405_14228.eq_alternatingGroupCode_or_compl_of_isTBalancedCode_two`:
  every $2$-balanced code containing `1` equals `alternatingGroupCode n`, and every $2$-balanced
  code is a coset of `alternatingGroupCode n` (either `A_n` or `Finset.univ \ A_n`).
* `Papers.arxiv_2405_14228.isTBalancedCode_iff_two_and_map_alternatingGroupCode`,
  `Papers.arxiv_2405_14228.isTBalancedCode_iff_two_and_eq_or_compl`,
  `Papers.arxiv_2405_14228.isTBalancedCode_mds_iff`,
  `Papers.arxiv_2405_14228.isKendallMDSCode_iff_of_card_eq_factorial_div`,
  `Papers.arxiv_2405_14228.isTBalancedCode_one_iff`:
  complete characterizations of $t$-balanced codes (`t ≥ 2` and `t = 1`) and Kendall-$\tau$ MDS
  codes of cardinality `n! / t!`.
* `Papers.arxiv_2405_14228.oddCoset_fin_four_isTBalancedCode_two`,
  `Papers.arxiv_2405_14228.exists_isKendallMDSCode_not_isTBalancedCode`:
  non-trivial odd-coset witness on `Fin 4` and a witness of a Kendall-$\tau$ MDS code attaining the
  first Singleton-type bound (`|C| > n! / t!`) that is not $t$-balanced for any `t`.

## Source correspondence

* `main.tex` (`arXiv:2405.14228v1`, Section 4, `lines 482–529`, and
  Section 3 `lines 302–303`):
  - Theorem (`\label{thm:2MDScharac}`, `lines 485–524`):
    `eq_alternatingGroupCode_of_one_mem_isTBalancedCode_two`,
    `eq_map_mulLeft_alternatingGroupCode_of_isTBalancedCode_two`,
    `eq_map_mulRight_alternatingGroupCode_of_isTBalancedCode_two`,
    `eq_alternatingGroupCode_or_compl_of_isTBalancedCode_two`
  - Full characterization & MDS characterization (`lines 527–528`):
    `isTBalancedCode_iff_two_and_map_alternatingGroupCode`,
    `isTBalancedCode_iff_two_and_eq_or_compl`,
    `isTBalancedCode_mds_iff`,
    `isKendallMDSCode_iff_of_card_eq_factorial_div`,
    `isTBalancedCode_one_iff`
  - Witnesses (`lines 302–303`, `485–488`):
    `oddCoset_fin_four_isTBalancedCode_two`, `exists_isKendallMDSCode_not_isTBalancedCode`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14228

open Equiv Equiv.Perm

section TwoBalancedClassification

private lemma map_mulLeft_alternatingGroupCode_of_sign_one {n : ℕ} {α : Perm (Fin n)}
    (hα : sign α = 1) :
    (alternatingGroupCode n).map (Equiv.mulLeft α).toEmbedding = alternatingGroupCode n := by
  ext σ
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_mulLeft,
    mem_alternatingGroupCode_iff, mem_alternatingGroup]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [map_mul, hα, hτ, one_mul]
  · intro hσ
    refine ⟨α⁻¹ * σ, ?_, by simp⟩
    rw [map_mul, map_inv, hα, hσ]
    simp

private lemma map_mulLeft_alternatingGroupCode_of_sign_neg_one {n : ℕ} {α : Perm (Fin n)}
    (hα : sign α = -1) :
    (alternatingGroupCode n).map (Equiv.mulLeft α).toEmbedding =
      Finset.univ \ alternatingGroupCode n := by
  classical
  ext σ
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_mulLeft, Finset.mem_sdiff,
    Finset.mem_univ, true_and, mem_alternatingGroupCode_iff, mem_alternatingGroup]
  constructor
  · rintro ⟨τ, hτ, rfl⟩ hbad
    rw [map_mul, hα, hτ] at hbad
    norm_num at hbad
  · intro hσ
    have hsign : sign σ = -1 := by
      rcases Int.units_eq_one_or (sign σ) with h | h
      · exact (hσ h).elim
      · exact h
    refine ⟨α⁻¹ * σ, ?_, by simp⟩
    rw [map_mul, map_inv, hα, hsign]
    norm_num

private lemma even_kendallWeight_iff_sign_one {n : ℕ} (σ : Perm (Fin n)) :
    Even (kendallWeight σ) ↔ sign σ = 1 := by
  rw [← mem_alternatingGroup, mem_alternatingGroup_iff_even_kendallWeight]

private lemma odd_kendallWeight_iff_sign_neg_one {n : ℕ} (σ : Perm (Fin n)) :
    Odd (kendallWeight σ) ↔ sign σ = -1 := by
  rw [sign_eq_neg_one_pow_kendallWeight]
  constructor
  · intro h
    exact h.neg_one_pow
  · intro h
    rcases Nat.even_or_odd (kendallWeight σ) with he | ho
    · have h1 : (-1 : ℤˣ) ^ kendallWeight σ = 1 := he.neg_one_pow
      rw [h] at h1
      norm_num at h1
    · exact ho

private lemma eq_alternatingGroupCode_fin_three {C : Finset (Perm (Fin 3))}
    (hC : IsTBalancedCode 2 C) (h1 : (1 : Perm (Fin 3)) ∈ C) :
    C = alternatingGroupCode 3 := by
  have hcard : C.card = 3 := by
    rw [(isTBalancedCode_iff.mp hC).2.2.2.2]
    decide
  have hdist2 : ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → 2 ≤ kendallTauDist σ τ := by
    intro σ hσ τ hτ hne
    have hm := codeMinKendallDist_le_of_ne hσ hτ hne
    have hch := (isTBalancedCode_iff.mp hC).2.2.2.1
    have h2c : (2 : ℕ).choose 2 = 1 := by decide
    omega
  have hno_rev : Equiv.swap (0 : Fin 3) 2 ∉ C := by
    intro hrev
    have hsub_card : 1 ≤ (C \ {1, Equiv.swap 0 2}).card := by
      have hs : ({1, Equiv.swap (0 : Fin 3) 2} : Finset (Perm (Fin 3))) ⊆ C := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1
        · rw [Finset.mem_singleton.mp hx']; exact hrev
      have hsc := Finset.card_sdiff_of_subset hs
      have h2card : ({1, Equiv.swap (0 : Fin 3) 2} : Finset (Perm (Fin 3))).card = 2 := by
        decide
      omega
    obtain ⟨ρ, hρ_mem⟩ := Finset.card_pos.mp hsub_card
    have hρC : ρ ∈ C := (Finset.mem_sdiff.mp hρ_mem).1
    have hρ_not : ρ ∉ ({1, Equiv.swap (0 : Fin 3) 2} : Finset (Perm (Fin 3))) :=
      (Finset.mem_sdiff.mp hρ_mem).2
    have hρ1 : ρ ≠ 1 := fun hc ↦ hρ_not (Finset.mem_insert.mpr (Or.inl hc))
    have hρrev : ρ ≠ Equiv.swap (0 : Fin 3) 2 :=
      fun hc ↦ hρ_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hc))
    have hd1 : 2 ≤ kendallTauDist ρ 1 := hdist2 ρ hρC 1 h1 hρ1
    have hdrev : 2 ≤ kendallTauDist ρ (Equiv.swap 0 2) :=
      hdist2 ρ hρC (Equiv.swap 0 2) hrev hρrev
    have hno : ∀ τ : Perm (Fin 3),
        τ = 1 ∨ τ = Equiv.swap 0 2 ∨ kendallTauDist τ 1 < 2 ∨
          kendallTauDist τ (Equiv.swap 0 2) < 2 := by
      decide
    rcases hno ρ with rfl | rfl | h | h
    · exact hρ1 rfl
    · exact hρrev rfl
    · omega
    · omega
  have hsub : C ⊆ alternatingGroupCode 3 := by
    intro σ hσ
    by_cases hσ1 : σ = 1
    · subst hσ1
      rw [mem_alternatingGroupCode_iff]
      exact (alternatingGroup (Fin 3)).one_mem
    · have hd : 2 ≤ kendallTauDist σ 1 := hdist2 σ hσ 1 h1 hσ1
      have hne_rev : σ ≠ Equiv.swap 0 2 := fun hc ↦ hno_rev (hc ▸ hσ)
      have hall : ∀ τ : Perm (Fin 3),
          2 ≤ kendallTauDist τ 1 → τ ≠ Equiv.swap 0 2 → sign τ = 1 := by
        decide
      exact mem_alternatingGroupCode_iff.mpr (mem_alternatingGroup.mpr (hall σ hd hne_rev))
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [hcard, card_alternatingGroupCode (by omega)]
  decide

private lemma kendallWeight_swap_zero_one {n : ℕ} (hn : 2 ≤ n) :
    kendallWeight (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ : Perm (Fin n)) = 1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0v : (0 : Fin (m + 2)).val = 0 := rfl
  have h1v : (1 : Fin (m + 2)).val = 1 := by simp
  have hsw_eq : (Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩) =
      Equiv.swap (0 : Fin (m + 2)) 1 := rfl
  rw [hsw_eq, kendallWeight_eq_card_inversions, Finset.inversions_univ]
  have heq : (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) ↦
      p.1 < p.2 ∧ Equiv.swap (0 : Fin (m + 2)) 1 p.2 < Equiv.swap (0 : Fin (m + 2)) 1 p.1) =
      {((0 : Fin (m + 2)), (1 : Fin (m + 2)))} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hab, hinv⟩
      have hab_val : a.val < b.val := Fin.lt_def.mp hab
      by_cases ha0 : a.val = 0
      · have ha_eq : a = 0 := Fin.ext ha0
        by_cases hb1 : b.val = 1
        · exact Prod.ext ha_eq (Fin.ext (by rw [h1v]; exact hb1))
        · exfalso
          have hswa : Equiv.swap (0 : Fin (m + 2)) 1 a = 1 := by
            rw [ha_eq, Equiv.swap_apply_left]
          have hswb : Equiv.swap (0 : Fin (m + 2)) 1 b = b :=
            Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by rw [h0v]; omega)) (Fin.ne_of_val_ne (by rw [h1v]; omega))
          rw [hswa, hswb, Fin.lt_def, h1v] at hinv
          omega
      · exfalso
        by_cases ha1 : a.val = 1
        · have ha_eq : a = 1 := Fin.ext (by rw [h1v]; exact ha1)
          have hswa : Equiv.swap (0 : Fin (m + 2)) 1 a = 0 := by
            rw [ha_eq, Equiv.swap_apply_right]
          have hswb : Equiv.swap (0 : Fin (m + 2)) 1 b = b :=
            Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by rw [h0v]; omega)) (Fin.ne_of_val_ne (by rw [h1v]; omega))
          rw [hswa, hswb] at hinv
          exact Fin.not_lt_zero _ hinv
        · have hswa : Equiv.swap (0 : Fin (m + 2)) 1 a = a :=
            Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by rw [h0v]; omega)) (Fin.ne_of_val_ne (by rw [h1v]; omega))
          have hswb : Equiv.swap (0 : Fin (m + 2)) 1 b = b :=
            Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by rw [h0v]; omega)) (Fin.ne_of_val_ne (by rw [h1v]; omega))
          rw [hswa, hswb] at hinv
          exact lt_asymm hab hinv
    · intro hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨Fin.lt_def.mpr (by rw [h0v, h1v]; omega), Fin.lt_def.mpr (by rw [h0v, h1v]; omega)⟩
  rw [heq, Finset.card_singleton]

private lemma exists_odd_perm_apply_zero_one {m : ℕ} (hm : 3 ≤ m)
    {i : Fin (m + 1)} (hi : i ≠ 0) :
    ∃ α : Perm (Fin (m + 1)), α 0 = i ∧ α 1 = 0 ∧ Odd (kendallWeight α) := by
  have h0v : (0 : Fin (m + 1)).val = 0 := rfl
  have h1v : (1 : Fin (m + 1)).val = 1 := by simp; omega
  have h2v : (2 : Fin (m + 1)).val = 2 := by simp; omega
  have h3v : (3 : Fin (m + 1)).val = 3 := by simp; omega
  have h10 : (0 : Fin (m + 1)) ≠ 1 := Fin.ne_of_val_ne (by rw [h0v, h1v]; omega)
  let π₀ : Perm (Fin (m + 1)) := Equiv.swap 0 i * Equiv.swap 1 i
  have hπ₀0 : π₀ 0 = i := by
    change Equiv.swap (0 : Fin (m + 1)) i (Equiv.swap 1 i 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne h10 hi.symm, Equiv.swap_apply_left]
  have hπ₀1 : π₀ 1 = 0 := by
    change Equiv.swap (0 : Fin (m + 1)) i (Equiv.swap 1 i 1) = 0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases hs : sign π₀ = -1
  · exact ⟨π₀, hπ₀0, hπ₀1, (odd_kendallWeight_iff_sign_neg_one π₀).mpr hs⟩
  · have hs1 : sign π₀ = 1 := by
      rcases Int.units_eq_one_or (sign π₀) with h | h
      · exact h
      · exact (hs h).elim
    let sw : Perm (Fin (m + 1)) := Equiv.swap 2 3
    have h02 : (0 : Fin (m + 1)) ≠ 2 := Fin.ne_of_val_ne (by rw [h0v, h2v]; omega)
    have h03 : (0 : Fin (m + 1)) ≠ 3 := Fin.ne_of_val_ne (by rw [h0v, h3v]; omega)
    have h12 : (1 : Fin (m + 1)) ≠ 2 := Fin.ne_of_val_ne (by rw [h1v, h2v]; omega)
    have h13 : (1 : Fin (m + 1)) ≠ 3 := Fin.ne_of_val_ne (by rw [h1v, h3v]; omega)
    have h23 : (2 : Fin (m + 1)) ≠ 3 := Fin.ne_of_val_ne (by rw [h2v, h3v]; omega)
    have hsw : sign sw = -1 := Equiv.Perm.sign_swap h23
    refine ⟨π₀ * sw, ?_, ?_, ?_⟩
    · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 h03, hπ₀0]
    · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 h13, hπ₀1]
    · rw [odd_kendallWeight_iff_sign_neg_one, map_mul, hs1, hsw, one_mul]

private lemma eq_alternatingGroupCode_succ_of_ih {m : ℕ} (hm3 : 3 ≤ m)
    (ih : ∀ D : Finset (Perm (Fin m)),
      IsTBalancedCode 2 D → (1 : Perm (Fin m)) ∈ D → D = alternatingGroupCode m)
    {C : Finset (Perm (Fin (m + 1)))} (hC : IsTBalancedCode 2 C)
    (h1 : (1 : Perm (Fin (m + 1))) ∈ C) :
    C = alternatingGroupCode (m + 1) := by
  have ih_coset : ∀ D : Finset (Perm (Fin m)), IsTBalancedCode 2 D →
      ∃ β : Perm (Fin m), D = (alternatingGroupCode m).map (Equiv.mulLeft β).toEmbedding := by
    intro D hD
    have hDpos : 0 < D.card := by have := (isTBalancedCode_iff.mp hD).1; omega
    obtain ⟨β, hβ⟩ := Finset.card_pos.mp hDpos
    have hD' : IsTBalancedCode 2 (D.map (Equiv.mulLeft β⁻¹).toEmbedding) := hD.map_mulLeft β⁻¹
    have h1' : (1 : Perm (Fin m)) ∈ D.map (Equiv.mulLeft β⁻¹).toEmbedding := by
      refine Finset.mem_map.mpr ⟨β, hβ, ?_⟩
      simp
    have heq := ih _ hD' h1'
    refine ⟨β, ?_⟩
    ext τ
    rw [Finset.mem_map]
    constructor
    · intro hτ
      refine ⟨β⁻¹ * τ, ?_, by simp⟩
      rw [← heq, Finset.mem_map]
      exact ⟨τ, hτ, rfl⟩
    · rintro ⟨ρ, hρ, rfl⟩
      rw [← heq, Finset.mem_map] at hρ
      rcases hρ with ⟨γ, hγ, hγ_eq⟩
      dsimp only [Equiv.coe_toEmbedding, Equiv.coe_mulLeft] at hγ_eq ⊢
      have : ρ = β⁻¹ * γ := hγ_eq.symm
      rw [this, mul_inv_cancel_left]
      exact hγ
  have hslice_bal : ∀ i : Fin (m + 1),
      IsTBalancedCode 2 ((codeSlice C 0 i).image (punctureErase 0)) :=
    fun i ↦ isTBalancedCode_image_punctureErase_zero hC (by omega : 2 < m) i
  have hD0 : (codeSlice C 0 0).image (punctureErase 0) = alternatingGroupCode m := by
    refine ih _ (hslice_bal 0) ?_
    exact Finset.mem_image.mpr ⟨1, mem_codeSlice_iff.mpr ⟨h1, rfl⟩, punctureErase_one 0⟩
  have h0_even : ∀ γ : Perm (Fin (m + 1)), γ 0 = 0 → Even (kendallWeight γ) → γ ∈ C := by
    intro γ hγ0 hγ_even
    have hpunc_even : Even (kendallWeight (punctureErase 0 γ)) := by
      rw [kendallWeight_punctureErase_zero, hγ0, Fin.val_zero, Nat.sub_zero]
      exact hγ_even
    have hpunc_mem : punctureErase 0 γ ∈ (codeSlice C 0 0).image (punctureErase 0) := by
      rw [hD0, mem_alternatingGroupCode_iff, mem_alternatingGroup_iff_even_kendallWeight]
      exact hpunc_even
    rcases Finset.mem_image.mp hpunc_mem with ⟨γ', hγ'slice, hγ'punc⟩
    rcases mem_codeSlice_iff.mp hγ'slice with ⟨hγ'C, hγ'0⟩
    have hγ_eq : γ = γ' :=
      punctureErase_injective_of_apply_eq (hγ0.trans hγ'0.symm) hγ'punc.symm
    rwa [hγ_eq]
  have hC_even : ∀ σ ∈ C, Even (kendallWeight σ) := by
    intro σ hσC
    set i := σ 0
    by_cases hi0 : i = 0
    · have hmem : punctureErase 0 σ ∈ alternatingGroupCode m := by
        rw [← hD0]
        exact Finset.mem_image.mpr ⟨σ, mem_codeSlice_iff.mpr ⟨hσC, hi0⟩, rfl⟩
      rw [mem_alternatingGroupCode_iff, mem_alternatingGroup_iff_even_kendallWeight] at hmem
      have hwt := kendallWeight_punctureErase_zero σ
      have hσ0val : (σ 0).val = 0 := by change i.val = 0; rw [hi0]; rfl
      rw [hσ0val, Nat.sub_zero] at hwt
      rwa [← hwt]
    · obtain ⟨β, hD_eq⟩ := ih_coset _ (hslice_bal i)
      by_contra hodd_n
      rw [Nat.not_even_iff_odd] at hodd_n
      have hwt_σ : kendallWeight (punctureErase 0 σ) = kendallWeight σ - i.val :=
        kendallWeight_punctureErase_zero σ
      have hi_le := val_apply_zero_le_kendallWeight σ
      have hpunc_mem : punctureErase 0 σ ∈ (codeSlice C 0 i).image (punctureErase 0) :=
        Finset.mem_image.mpr ⟨σ, mem_codeSlice_iff.mpr ⟨hσC, rfl⟩, rfl⟩
      rw [hD_eq] at hpunc_mem
      have hsign_eq : ∀ ρ ∈ (alternatingGroupCode m).map (Equiv.mulLeft β).toEmbedding,
          sign ρ = sign β := by
        intro ρ hρ
        rcases Finset.mem_map.mp hρ with ⟨τ, hτ, rfl⟩
        have hτs : sign τ = 1 := mem_alternatingGroup.mp (mem_alternatingGroupCode_iff.mp hτ)
        simp [hτs]
      have hsign_punc : sign (punctureErase 0 σ) = sign β := hsign_eq _ hpunc_mem
      obtain ⟨α, hα0, hα1, hα_odd⟩ := exists_odd_perm_apply_zero_one hm3 hi0
      have hwt_α : kendallWeight (punctureErase 0 α) = kendallWeight α - i.val := by
        rw [kendallWeight_punctureErase_zero, hα0]
      have hα_le : i.val ≤ kendallWeight α := by
        have := val_apply_zero_le_kendallWeight α
        rwa [hα0] at this
      have hsame_par : Even (kendallWeight (punctureErase 0 α) +
          kendallWeight (punctureErase 0 σ)) := by
        have h1' : kendallWeight (punctureErase 0 α) + i.val = kendallWeight α := by omega
        have h2' : kendallWeight (punctureErase 0 σ) + i.val = kendallWeight σ := by omega
        obtain ⟨a, ha⟩ := hα_odd
        obtain ⟨b, hb⟩ := hodd_n
        refine ⟨a + b + 1 - i.val, ?_⟩
        omega
      have hsign_punc_α : sign (punctureErase 0 α) = sign β := by
        have hs_eq : sign (punctureErase 0 α) * sign (punctureErase 0 σ) = 1 := by
          rw [sign_eq_neg_one_pow_kendallWeight, sign_eq_neg_one_pow_kendallWeight, ← pow_add]
          exact hsame_par.neg_one_pow
        rcases Int.units_eq_one_or (sign (punctureErase 0 α)) with h | h <;>
          rcases Int.units_eq_one_or (sign β) with hb | hb
        · rw [h, hb]
        · rw [h, hsign_punc, hb] at hs_eq; norm_num at hs_eq
        · rw [h, hsign_punc, hb] at hs_eq; norm_num at hs_eq
        · rw [h, hb]
      have hα_punc_mem : punctureErase 0 α ∈ (codeSlice C 0 i).image (punctureErase 0) := by
        rw [hD_eq]
        rcases Int.units_eq_one_or (sign β) with hb | hb
        · rw [map_mulLeft_alternatingGroupCode_of_sign_one hb, mem_alternatingGroupCode_iff,
            mem_alternatingGroup]
          rwa [hb] at hsign_punc_α
        · rw [map_mulLeft_alternatingGroupCode_of_sign_neg_one hb, Finset.mem_sdiff,
            mem_alternatingGroupCode_iff, mem_alternatingGroup]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hsign_punc_α, hb]
          norm_num
      rcases Finset.mem_image.mp hα_punc_mem with ⟨α', hα'slice, hα'punc⟩
      rcases mem_codeSlice_iff.mp hα'slice with ⟨hα'C, hα'0⟩
      have hα_eq : α = α' :=
        punctureErase_injective_of_apply_eq (hα0.trans hα'0.symm) hα'punc.symm
      have hαC : α ∈ C := hα_eq ▸ hα'C
      let sw01 : Perm (Fin (m + 1)) := Equiv.swap 0 1
      let γ : Perm (Fin (m + 1)) := α * sw01
      have hγ0 : γ 0 = 0 := by
        change α (Equiv.swap (0 : Fin (m + 1)) 1 0) = 0
        rw [Equiv.swap_apply_left, hα1]
      have h0v : (0 : Fin (m + 1)).val = 0 := rfl
      have h1v : (1 : Fin (m + 1)).val = 1 := by simp; omega
      have h01 : (0 : Fin (m + 1)) ≠ 1 := Fin.ne_of_val_ne (by rw [h0v, h1v]; omega)
      have hγ_even : Even (kendallWeight γ) := by
        rw [even_kendallWeight_iff_sign_one]
        dsimp [γ, sw01]
        rw [map_mul, (odd_kendallWeight_iff_sign_neg_one α).mp hα_odd, Equiv.Perm.sign_swap h01]
        norm_num
      have hγC : γ ∈ C := h0_even γ hγ0 hγ_even
      have hαγ_ne : α ≠ γ := by
        intro hc
        have hv := congrArg (fun τ : Perm (Fin (m + 1)) ↦ τ 0) hc
        rw [hα0, hγ0] at hv
        exact hi0 hv
      have hdist_one : kendallTauDist α γ = 1 := by
        rw [kendallTauDist_comm]
        change kendallTauDist (α * sw01) (α * 1) = 1
        rw [kendallTauDist_mul_left, ← kendallWeight_def]
        have hsw_eq : sw01 = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          dsimp only [sw01]
          congr 1
          exact Fin.ext h1v
        rw [hsw_eq]
        exact kendallWeight_swap_zero_one (by omega)
      have hmin := codeMinKendallDist_le_of_ne hαC hγC hαγ_ne
      rw [codeMinKendallDist_eq_choose_add_one hC, hdist_one] at hmin
      have hch2 : (2 : ℕ).choose 2 = 1 := by decide
      omega
  have hsub : C ⊆ alternatingGroupCode (m + 1) := by
    intro σ hσ
    rw [mem_alternatingGroupCode_iff, mem_alternatingGroup_iff_even_kendallWeight]
    exact hC_even σ hσ
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [(isTBalancedCode_iff.mp hC).2.2.2.2, Nat.factorial_two, card_alternatingGroupCode (by omega)]

/-- If `C ⊆ Perm (Fin n)` is a $2$-balanced code containing the identity `1`, then
`C = alternatingGroupCode n`. -/
theorem eq_alternatingGroupCode_of_one_mem_isTBalancedCode_two :
    ∀ (n : ℕ) (C : Finset (Perm (Fin n))),
      IsTBalancedCode 2 C → (1 : Perm (Fin n)) ∈ C → C = alternatingGroupCode n := by
  intro n
  induction n with
  | zero =>
    intro C hC _
    have hlt := hC.lt_length
    omega
  | succ m ih =>
    intro C hC h1
    have hlt : 2 < m + 1 := hC.lt_length
    by_cases hm2 : m = 2
    · subst hm2
      exact eq_alternatingGroupCode_fin_three hC h1
    · exact eq_alternatingGroupCode_succ_of_ih (by omega) ih hC h1

/-- Every $2$-balanced code `C ⊆ Perm (Fin n)` is a left-multiplication coset
`(alternatingGroupCode n).map (Equiv.mulLeft σ).toEmbedding` (corresponding to right-composition
$\sigma \circ A_n$ in the source paper's product convention). -/
theorem eq_map_mulLeft_alternatingGroupCode_of_isTBalancedCode_two {n : ℕ}
    {C : Finset (Perm (Fin n))} (hC : IsTBalancedCode 2 C) :
    ∃ σ : Perm (Fin n),
      C = (alternatingGroupCode n).map (Equiv.mulLeft σ).toEmbedding := by
  have hpos : 0 < C.card := by have := (isTBalancedCode_iff.mp hC).1; omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  have hC' : IsTBalancedCode 2 (C.map (Equiv.mulLeft σ⁻¹).toEmbedding) := hC.map_mulLeft σ⁻¹
  have h1' : (1 : Perm (Fin n)) ∈ C.map (Equiv.mulLeft σ⁻¹).toEmbedding := by
    refine Finset.mem_map.mpr ⟨σ, hσ, ?_⟩
    simp
  have heq := eq_alternatingGroupCode_of_one_mem_isTBalancedCode_two n _ hC' h1'
  refine ⟨σ, ?_⟩
  ext τ
  rw [Finset.mem_map]
  constructor
  · intro hτ
    refine ⟨σ⁻¹ * τ, ?_, by simp⟩
    rw [← heq, Finset.mem_map]
    exact ⟨τ, hτ, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    rw [← heq, Finset.mem_map] at hρ
    rcases hρ with ⟨γ, hγ, hγ_eq⟩
    dsimp only [Equiv.coe_toEmbedding, Equiv.coe_mulLeft] at hγ_eq ⊢
    have : ρ = σ⁻¹ * γ := hγ_eq.symm
    rw [this, mul_inv_cancel_left]
    exact hγ

/-- Since `alternatingGroup (Fin n)` is normal in `Perm (Fin n)`, every $2$-balanced code is
equally a right-multiplication coset `(alternatingGroupCode n).map (Equiv.mulRight σ).toEmbedding`.
-/
theorem eq_map_mulRight_alternatingGroupCode_of_isTBalancedCode_two {n : ℕ}
    {C : Finset (Perm (Fin n))} (hC : IsTBalancedCode 2 C) :
    ∃ σ : Perm (Fin n),
      C = (alternatingGroupCode n).map (Equiv.mulRight σ).toEmbedding := by
  obtain ⟨σ, hσ⟩ := eq_map_mulLeft_alternatingGroupCode_of_isTBalancedCode_two hC
  refine ⟨σ, ?_⟩
  rw [hσ]
  ext τ
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_mulLeft, Equiv.coe_mulRight,
    mem_alternatingGroupCode_iff, mem_alternatingGroup]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨σ * ρ * σ⁻¹, ?_, by group⟩
    simp [hρ]
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨σ⁻¹ * ρ * σ, ?_, by group⟩
    simp [hρ]

/-- Coset dichotomy for $2$-balanced codes: every $2$-balanced code in `Perm (Fin n)` is either
`alternatingGroupCode n` (the even permutations) or `Finset.univ \ alternatingGroupCode n` (the odd
permutations). -/
theorem eq_alternatingGroupCode_or_compl_of_isTBalancedCode_two {n : ℕ}
    {C : Finset (Perm (Fin n))} (hC : IsTBalancedCode 2 C) :
    C = alternatingGroupCode n ∨ C = Finset.univ \ alternatingGroupCode n := by
  obtain ⟨σ, rfl⟩ := eq_map_mulLeft_alternatingGroupCode_of_isTBalancedCode_two hC
  rcases Int.units_eq_one_or (sign σ) with h | h
  · exact Or.inl (map_mulLeft_alternatingGroupCode_of_sign_one h)
  · exact Or.inr (map_mulLeft_alternatingGroupCode_of_sign_neg_one h)

/-- Complete characterization of $t$-balanced codes for `2 ≤ t`: a subset `C ⊆ Perm (Fin n)` is
$t$-balanced if and only if `t = 2`, `3 ≤ n`, and `C` is a translate of `alternatingGroupCode n`. -/
theorem isTBalancedCode_iff_two_and_map_alternatingGroupCode {n t : ℕ} (ht : 2 ≤ t)
    (C : Finset (Perm (Fin n))) :
    IsTBalancedCode t C ↔
      t = 2 ∧ 3 ≤ n ∧
        ∃ σ : Perm (Fin n), C = (alternatingGroupCode n).map (Equiv.mulLeft σ).toEmbedding := by
  constructor
  · intro hC
    have ht3 : t < 3 := by
      by_contra hge
      rw [not_lt] at hge
      exact not_isTBalancedCode_of_three_le hge C hC
    have ht2 : t = 2 := by omega
    subst ht2
    have hlt := hC.lt_length
    exact ⟨rfl, by omega, eq_map_mulLeft_alternatingGroupCode_of_isTBalancedCode_two hC⟩
  · rintro ⟨rfl, hn, σ, rfl⟩
    exact (isTBalancedCode_two_alternatingGroupCode hn).map_mulLeft σ

/-- Coset-dichotomy characterization for `2 ≤ t`: `C` is $t$-balanced if and only if `t = 2`,
`3 ≤ n`, and `C` equals `alternatingGroupCode n` or `Finset.univ \ alternatingGroupCode n`. -/
theorem isTBalancedCode_iff_two_and_eq_or_compl {n t : ℕ} (ht : 2 ≤ t)
    (C : Finset (Perm (Fin n))) :
    IsTBalancedCode t C ↔
      t = 2 ∧ 3 ≤ n ∧ (C = alternatingGroupCode n ∨ C = Finset.univ \ alternatingGroupCode n) := by
  rw [isTBalancedCode_iff_two_and_map_alternatingGroupCode ht]
  constructor
  · rintro ⟨rfl, hn, σ, rfl⟩
    refine ⟨rfl, hn, ?_⟩
    rcases Int.units_eq_one_or (sign σ) with h | h
    · exact Or.inl (map_mulLeft_alternatingGroupCode_of_sign_one h)
    · exact Or.inr (map_mulLeft_alternatingGroupCode_of_sign_neg_one h)
  · rintro ⟨rfl, hn, hC | hC⟩
    · refine ⟨rfl, hn, 1, ?_⟩
      rw [hC, map_mulLeft_alternatingGroupCode_of_sign_one (map_one sign)]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have h0v : (0 : Fin (m + 3)).val = 0 := rfl
      have h1v : (1 : Fin (m + 3)).val = 1 := by simp
      let sw : Perm (Fin (m + 3)) := Equiv.swap 0 1
      have hsw : sign sw = -1 := Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by rw [h0v, h1v]; omega))
      refine ⟨rfl, hn, sw, ?_⟩
      rw [hC, map_mulLeft_alternatingGroupCode_of_sign_neg_one hsw]

/-- Characterization of codes attaining the second Singleton-type bound (`2 ≤ t ≤ n - 1`):
`C.card = n! / t!` and `codeMinKendallDist C = t.choose 2 + 1` hold if and only if `t = 2`,
`3 ≤ n`, and `C` is a translate of `alternatingGroupCode n`. -/
theorem isTBalancedCode_mds_iff {n t : ℕ} (ht₂ : 2 ≤ t) (htn : t ≤ n - 1)
    (C : Finset (Perm (Fin n))) :
    (C.card = n.factorial / t.factorial ∧ codeMinKendallDist C = t.choose 2 + 1) ↔
      t = 2 ∧ 3 ≤ n ∧
        ∃ σ : Perm (Fin n), C = (alternatingGroupCode n).map (Equiv.mulLeft σ).toEmbedding := by
  rw [← isTBalancedCode_iff_two_and_map_alternatingGroupCode ht₂]
  constructor
  · rintro ⟨hcard, hdist⟩
    have hdiv : 2 ≤ n.factorial / t.factorial := by
      have hle : (t + 1).factorial ≤ n.factorial := Nat.factorial_le (by omega)
      have hq : t + 1 ≤ n.factorial / t.factorial := by
        rw [Nat.le_div_iff_mul_le (Nat.factorial_pos t), ← Nat.factorial_succ]
        exact hle
      omega
    have h2 : 2 ≤ C.card := by omega
    refine isTBalancedCode_iff.mpr ⟨h2, by omega, by omega, ?_, hcard⟩
    omega
  · intro hC
    exact ⟨(isTBalancedCode_iff.mp hC).2.2.2.2, codeMinKendallDist_eq_choose_add_one hC⟩

/-- Characterization of `IsKendallMDSCode` when `C.card = n! / t!` (`2 ≤ t ≤ n - 1`): a code `C` of
cardinality `n! / t!` is a Kendall-$\tau$ MDS code if and only if `t = 2`, `3 ≤ n`, and `C` is a
translate of `alternatingGroupCode n`. -/
theorem isKendallMDSCode_iff_of_card_eq_factorial_div {n t : ℕ} (ht₂ : 2 ≤ t)
    (htn : t ≤ n - 1) {C : Finset (Perm (Fin n))} (hcard : C.card = n.factorial / t.factorial) :
    IsKendallMDSCode C ↔
      t = 2 ∧ 3 ≤ n ∧
        ∃ σ : Perm (Fin n), C = (alternatingGroupCode n).map (Equiv.mulLeft σ).toEmbedding := by
  rw [isKendallMDSCode_iff_isTBalancedCode_of_card_eq_factorial_div (by omega) htn hcard,
    isTBalancedCode_iff_two_and_map_alternatingGroupCode ht₂]

/-- Characterization of $1$-balanced codes: `C ⊆ Perm (Fin n)` is $1$-balanced if and only if
`2 ≤ n` and `C = Finset.univ`. -/
theorem isTBalancedCode_one_iff {n : ℕ} (C : Finset (Perm (Fin n))) :
    IsTBalancedCode 1 C ↔ 2 ≤ n ∧ C = Finset.univ := by
  constructor
  · intro hC
    have hlt := hC.lt_length
    rcases isTBalancedCode_iff.mp hC with ⟨-, -, -, -, hcard⟩
    rw [Nat.factorial_one, Nat.div_one] at hcard
    have hsub : C ⊆ Finset.univ := Finset.subset_univ C
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard, Finset.card_univ, Fintype.card_perm, Fintype.card_fin])
    exact ⟨by omega, heq⟩
  · rintro ⟨hn, rfl⟩
    have hfac : 2 ≤ n.factorial := by
      calc 2 = Nat.factorial 2 := by decide
        _ ≤ n.factorial := Nat.factorial_le hn
    have h2 : 2 ≤ (Finset.univ : Finset (Perm (Fin n))).card := by
      simpa [Fintype.card_perm, Fintype.card_fin] using hfac
    have hch : (1 : ℕ).choose 2 = 0 := by decide
    refine isTBalancedCode_iff.mpr ⟨h2, le_rfl, by omega, ?_, ?_⟩
    · rw [hch]
      exact one_le_codeMinKendallDist h2
    · simp [Fintype.card_perm, Fintype.card_fin]

end TwoBalancedClassification

section Witnesses

/-- Non-trivial intended-domain witness on `Fin 4`: the odd-permutation coset obtained by
left-translating `alternatingGroupCode 4` by `Equiv.swap 0 1` is $2$-balanced, omits `1`, has
cardinality `12`, minimum distance `2`, is a Kendall-$\tau$ MDS code, and coincides with
`Finset.univ \ alternatingGroupCode 4`. -/
theorem oddCoset_fin_four_isTBalancedCode_two :
    let σ : Perm (Fin 4) := Equiv.swap 0 1
    let C : Finset (Perm (Fin 4)) := (alternatingGroupCode 4).map (Equiv.mulLeft σ).toEmbedding
    IsTBalancedCode 2 C ∧
      IsKendallMDSCode C ∧
      (1 : Perm (Fin 4)) ∉ C ∧
      C.card = 12 ∧
      codeMinKendallDist C = 2 ∧
      C = Finset.univ \ alternatingGroupCode 4 := by
  let σ : Perm (Fin 4) := Equiv.swap 0 1
  let C : Finset (Perm (Fin 4)) := (alternatingGroupCode 4).map (Equiv.mulLeft σ).toEmbedding
  have hC : IsTBalancedCode 2 C :=
    (isTBalancedCode_two_alternatingGroupCode (n := 4) (by decide)).map_mulLeft σ
  have hsw : sign σ = -1 := Equiv.Perm.sign_swap (by decide)
  have hcompl : C = Finset.univ \ alternatingGroupCode 4 :=
    map_mulLeft_alternatingGroupCode_of_sign_neg_one hsw
  have hnot1 : (1 : Perm (Fin 4)) ∉ C := by
    rw [hcompl, Finset.mem_sdiff, mem_alternatingGroupCode_iff]
    intro h
    exact h.2 (alternatingGroup (Fin 4)).one_mem
  have hcard : C.card = 12 := by
    rw [(isTBalancedCode_iff.mp hC).2.2.2.2]
    decide
  have hdist : codeMinKendallDist C = 2 := by
    rw [codeMinKendallDist_eq_choose_add_one hC]
    decide
  exact ⟨hC, hC.isKendallMDSCode, hnot1, hcard, hdist, hcompl⟩

/-- Separation witness on `Fin 3`: `{1, Fin.revPerm}` is a Kendall-$\tau$ MDS code (`|C| = 2`,
`3! / 3! < 2 < 3! / 2!`, `codeMinKendallDist C = 3 = Nat.choose 3 2`) that is not $t$-balanced for
any `t`. -/
theorem exists_isKendallMDSCode_not_isTBalancedCode :
    let C : Finset (Perm (Fin 3)) := {1, Fin.revPerm}
    IsKendallMDSCode C ∧ ∀ t : ℕ, ¬ IsTBalancedCode t C := by
  let C : Finset (Perm (Fin 3)) := {1, Fin.revPerm}
  have hne : (1 : Perm (Fin 3)) ≠ Fin.revPerm := by decide
  have hcard : C.card = 2 := Finset.card_pair hne
  have h2 : 2 ≤ C.card := by omega
  have hdist : codeMinKendallDist C = 3 := by
    apply le_antisymm
    · have hle := codeMinKendallDist_le_of_ne (Finset.mem_insert_self 1 {Fin.revPerm})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self Fin.revPerm)) hne
      rw [kendallTauDist_one_revPerm] at hle
      exact le_trans hle (by decide)
    · rw [le_codeMinKendallDist_iff h2 3]
      intro σ hσ τ hτ hστ
      rcases Finset.mem_insert.mp hσ with rfl | hσ' <;>
        rcases Finset.mem_insert.mp hτ with rfl | hτ'
      · exact (hστ rfl).elim
      · rw [Finset.mem_singleton.mp hτ', kendallTauDist_one_revPerm]; decide
      · rw [Finset.mem_singleton.mp hσ', kendallTauDist_comm, kendallTauDist_one_revPerm]; decide
      · rw [Finset.mem_singleton.mp hσ', Finset.mem_singleton.mp hτ'] at hστ
        exact (hστ rfl).elim
  refine ⟨isKendallMDSCode_iff.mpr ⟨h2, Or.inr ⟨3, by decide, le_rfl, ?_, ?_, ?_⟩⟩, ?_⟩
  · rw [hcard]; decide
  · rw [hcard]; decide
  · rw [hdist]; decide
  · intro t ht
    rcases isTBalancedCode_iff.mp ht with ⟨-, ht₁, ht₃, -, hct⟩
    rw [hcard] at hct
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl <;> revert hct <;> decide

end Witnesses

end Papers.arxiv_2405_14228
