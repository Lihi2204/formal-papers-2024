module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Galliano, Ross J. Kang, "Largest
   component in Boolean sublattices", arXiv:2411.07985, https://arxiv.org/abs/2411.07985.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07985.Defs
public import Papers.arxiv_2411_07985.LubellAndSkipless
public import Papers.arxiv_2411_07985.RainbowReduction
public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic Main Theorem, Fixed-`t` Warmup, and `xiStar` Monotonicity Refutation

Formalization of Subsection 2.2 (`condsperner.tex:373-586`) and Section 1 / Subsection 2.3
(`condsperner.tex:159-162`, `651-657`) of Galliano and Kang, *Largest component in Boolean
sublattices* (`arXiv:2411.07985`).

## Main declarations

- `Papers.arxiv_2411_07985.not_xiStar_mono`:
  disproof (standard Lean axioms only) refuting monotonicity of exact-order
  `xiStar` (`condsperner.tex:427, 515, 519`) on its inhabited domain.
- `Papers.arxiv_2411_07985.choose_half_le_la`: $\binom{n}{\lfloor n / 2 \rfloor} \le
  \mathrm{La}(n, t)$ for $t \ge 1$.
- `Papers.arxiv_2411_07985.tendsto_la_div_choose_half_of_xiStarLe_isLittleO`,
  `Papers.arxiv_2411_07985.la_sub_choose_half_isLittleO_of_xiStarLe_isLittleO`: repaired
  Lemma `\ref{main lemma}` (`condsperner.tex:433-586`) using `xiStarLe`.
- `Papers.arxiv_2411_07985.tendsto_la_div_choose_half_of_const`: fixed-$t$ warmup
  (`condsperner.tex:373-415`).
- `Papers.arxiv_2411_07985.tendsto_la_div_choose_half_main`,
  `Papers.arxiv_2411_07985.la_isLittleO_main`,
  `Papers.arxiv_2411_07985.tendsto_la_div_choose_half_main_log`: Theorem `\ref{main}`
  (`condsperner.tex:159-162`, `651-657`).
-/

public section

namespace Papers.arxiv_2411_07985

open Finset Filter
open scoped Asymptotics Topology

/-! ### 1. Inhabited-Domain Non-Monotonicity of Exact-Order `xiStar` -/

section XiStarErrata

private lemma xiStar_five_fifteen_ge : (8 / 3 : ℝ) ≤ xiStar 5 15 := by
  let 𝒜 : Finset (Finset (Fin 5)) := Finset.univ.powersetCard 1
  let ℬ : Finset (Finset (Fin 5)) := Finset.univ.powersetCard 2
  have hbdd : BddAbove {r : ℝ | ∃ (k : ℕ) (𝒜₀ ℬ₀ : Finset (Finset (Fin 5))),
      k < 5 ∧ 𝒜₀ ⊆ Finset.univ.powersetCard k ∧ ℬ₀ ⊆ Finset.univ.powersetCard (k + 1) ∧
        𝒜₀.card + ℬ₀.card = 15 ∧ 0 < 15 ∧
        r = (2 * (bipartiteEdges 𝒜₀ ℬ₀ : ℝ)) / (15 : ℝ)} := by
    refine ⟨30, ?_⟩
    rintro r ⟨_, 𝒜₀, ℬ₀, _, _, _, hsum, _, rfl⟩
    have hbe := (bipartiteEdges_def 𝒜₀ ℬ₀ ▸ (Finset.card_filter_le _ _).trans_eq
      (Finset.card_product _ _)).trans (Nat.mul_le_mul (by omega) (by omega) :
        𝒜₀.card * ℬ₀.card ≤ 15 * 15)
    have hle : (bipartiteEdges 𝒜₀ ℬ₀ : ℝ) ≤ 225 := by exact_mod_cast hbe
    linarith
  have h𝒜_card : 𝒜.card = 5 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hℬ_card : ℬ.card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hbe_eq : bipartiteEdges 𝒜 ℬ = 20 := by
    rw [bipartiteEdges_def]
    have hsum : ((𝒜 ×ˢ ℬ).filter fun p ↦ p.1 ⊆ p.2).card =
        ∑ B ∈ ℬ, (𝒜.filter fun A ↦ A ⊆ B).card := by
      simp only [Finset.card_filter, Finset.sum_product_right]
    have hfib : ∀ B ∈ ℬ, (𝒜.filter fun A ↦ A ⊆ B).card = 2 := fun B hB ↦ by
      have heq : 𝒜.filter (fun A ↦ A ⊆ B) = B.powersetCard 1 := by
        ext A; simp only [𝒜, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        exact ⟨fun ⟨h1, hAB⟩ ↦ ⟨hAB, h1⟩, fun ⟨hAB, h1⟩ ↦ ⟨h1, hAB⟩⟩
      rw [heq, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hB).2, Nat.choose_one_right]
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hℬ_card]
  rw [xiStar_def]
  have hmem : (8 / 3 : ℝ) ≤ (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / (15 : ℝ) := by
    rw [hbe_eq]; norm_num
  exact hmem.trans (le_csSup hbdd ⟨1, 𝒜, ℬ, by decide, Subset.rfl, Subset.rfl,
    by rw [h𝒜_card, hℬ_card], by decide, rfl⟩)

private lemma xiStar_five_sixteen_le : xiStar 5 16 ≤ (21 / 8 : ℝ) := by
  let P2 : Finset (Finset (Fin 5)) := Finset.univ.powersetCard 2
  let P3 : Finset (Finset (Fin 5)) := Finset.univ.powersetCard 3
  have hP2_card : P2.card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hP3_card : P3.card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hdeg2 : ∀ A ∈ P2, (P3.filter fun B ↦ A ⊆ B).card = 3 := fun A hA ↦ by
    have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    have heq : P3.filter (fun B ↦ A ⊆ B) = (Finset.univ \ A).image (fun x ↦ insert x A) := by
      ext B
      simp only [P3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ]
      constructor
      · rintro ⟨hB3, hAB⟩
        have hdiff : (B \ A).card = 1 := by rw [Finset.card_sdiff_of_subset hAB, hB3, hA2]
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
        have hxBA : x ∈ B \ A := hx ▸ Finset.mem_singleton_self x
        refine ⟨x, (Finset.mem_sdiff.mp hxBA).2, Finset.eq_of_subset_of_card_le ?_ ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxBA).1, hAB⟩
        · rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hxBA).2, hA2, hB3]
      · rintro ⟨x, hxA, rfl⟩
        exact ⟨by rw [Finset.card_insert_of_notMem hxA, hA2], Finset.subset_insert x A⟩
    rw [heq, Finset.card_image_of_injOn]
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        hA2]
    · intro x hx y _ hxy
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      have hmem : x ∈ insert y A := by
        have h1 : x ∈ insert x A := Finset.mem_insert_self x A
        exact (show insert x A = insert y A from hxy) ▸ h1
      exact (Finset.mem_insert.mp hmem).elim id fun h ↦ False.elim (hxA h)
  have hdeg3 : ∀ B ∈ P3, (P2.filter fun A ↦ A ⊆ B).card = 3 := fun B hB ↦ by
    have heq : P2.filter (fun A ↦ A ⊆ B) = B.powersetCard 2 := by
      ext A; simp only [P2, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      exact ⟨fun ⟨h2, hAB⟩ ↦ ⟨hAB, h2⟩, fun ⟨hAB, h2⟩ ↦ ⟨h2, hAB⟩⟩
    rw [heq, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hB).2]; decide
  have hne : {r : ℝ | ∃ (k : ℕ) (𝒜 ℬ : Finset (Finset (Fin 5))),
      k < 5 ∧ 𝒜 ⊆ Finset.univ.powersetCard k ∧ ℬ ⊆ Finset.univ.powersetCard (k + 1) ∧
        𝒜.card + ℬ.card = 16 ∧ 0 < 16 ∧
        r = (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / ((16 : ℕ) : ℝ)}.Nonempty := by
    obtain ⟨𝒜₀, h𝒜₀_sub, h𝒜₀_card⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ P2.card)
    exact ⟨_, 2, 𝒜₀, P3, by decide, h𝒜₀_sub, Subset.rfl, by rw [h𝒜₀_card, hP3_card],
      by decide, rfl⟩
  rw [xiStar_def]
  refine csSup_le hne ?_
  rintro r ⟨k, 𝒜, ℬ, hk, h𝒜, hℬ, hsum, _, rfl⟩
  have hk2 : k = 2 := by
    by_contra hkne
    have hA : 𝒜.card ≤ Nat.choose 5 k := by simpa using Finset.card_le_card h𝒜
    have hB : ℬ.card ≤ Nat.choose 5 (k + 1) := by simpa using Finset.card_le_card hℬ
    have hbnd : Nat.choose 5 k + Nat.choose 5 (k + 1) ≤ 15 :=
      (by decide : ∀ j < 5, j ≠ 2 → Nat.choose 5 j + Nat.choose 5 (j + 1) ≤ 15) k hk hkne
    omega
  subst hk2
  have hbe_le : bipartiteEdges 𝒜 ℬ ≤ 21 := by
    by_cases hA7 : 𝒜.card ≤ 7
    · calc bipartiteEdges 𝒜 ℬ
          = ∑ A ∈ 𝒜, (ℬ.filter fun B ↦ A ⊆ B).card := by
            rw [bipartiteEdges_def, Finset.card_filter, Finset.sum_product]
            exact Finset.sum_congr rfl fun A _ ↦ (Finset.card_filter _ _).symm
        _ ≤ ∑ A ∈ 𝒜, (P3.filter fun B ↦ A ⊆ B).card :=
            Finset.sum_le_sum fun A _ ↦ Finset.card_le_card (Finset.filter_subset_filter _ hℬ)
        _ = ∑ _A ∈ 𝒜, 3 := Finset.sum_congr rfl fun A hA ↦ hdeg2 A (h𝒜 hA)
        _ = 𝒜.card * 3 := by simp
        _ ≤ 21 := by omega
    · by_cases hB7 : ℬ.card ≤ 7
      · calc bipartiteEdges 𝒜 ℬ
            = ∑ B ∈ ℬ, (𝒜.filter fun A ↦ A ⊆ B).card := by
              rw [bipartiteEdges_def, Finset.card_filter, Finset.sum_product_right]
              exact Finset.sum_congr rfl fun B _ ↦ (Finset.card_filter _ _).symm
          _ ≤ ∑ B ∈ ℬ, (P2.filter fun A ↦ A ⊆ B).card :=
              Finset.sum_le_sum fun B _ ↦ Finset.card_le_card (Finset.filter_subset_filter _ h𝒜)
          _ = ∑ _B ∈ ℬ, 3 := Finset.sum_congr rfl fun B hB ↦ hdeg3 B (hℬ hB)
          _ = ℬ.card * 3 := by simp
          _ ≤ 21 := by omega
      · have hA8 : 𝒜.card = 8 := by
          have := Finset.card_le_card h𝒜; omega
        have hB8 : ℬ.card = 8 := by omega
        let 𝒜c : Finset (Finset (Fin 5)) := P2 \ 𝒜
        let ℬc : Finset (Finset (Fin 5)) := P3 \ ℬ
        have h𝒜c_card : 𝒜c.card = 2 := by
          rw [Finset.card_sdiff_of_subset h𝒜, hP2_card, hA8]
        have hℬc_card : ℬc.card = 2 := by
          rw [Finset.card_sdiff_of_subset hℬ, hP3_card, hB8]
        let E := (P2 ×ˢ P3).filter fun p ↦ p.1 ⊆ p.2
        let E₀ := (𝒜 ×ˢ ℬ).filter fun p ↦ p.1 ⊆ p.2
        let E₁ := (𝒜c ×ˢ P3).filter fun p ↦ p.1 ⊆ p.2
        let E₂ := (P2 ×ˢ ℬc).filter fun p ↦ p.1 ⊆ p.2
        let E₁₂ := (𝒜c ×ˢ ℬc).filter fun p ↦ p.1 ⊆ p.2
        have hE_eq : E = E₀ ∪ (E₁ ∪ E₂) := by
          ext ⟨A, B⟩
          simp only [E, E₀, E₁, E₂, 𝒜c, ℬc, Finset.mem_union, Finset.mem_filter,
            Finset.mem_product, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hAP, hBP⟩, hAB⟩
            by_cases hAm : A ∈ 𝒜 <;> by_cases hBm : B ∈ ℬ
            · exact Or.inl ⟨⟨hAm, hBm⟩, hAB⟩
            · exact Or.inr (Or.inr ⟨⟨hAP, hBP, hBm⟩, hAB⟩)
            · exact Or.inr (Or.inl ⟨⟨⟨hAP, hAm⟩, hBP⟩, hAB⟩)
            · exact Or.inr (Or.inl ⟨⟨⟨hAP, hAm⟩, hBP⟩, hAB⟩)
          · rintro (⟨⟨hAm, hBm⟩, hAB⟩ | ⟨⟨⟨hAP, _⟩, hBP⟩, hAB⟩ | ⟨⟨hAP, hBP, _⟩, hAB⟩)
            · exact ⟨⟨h𝒜 hAm, hℬ hBm⟩, hAB⟩
            · exact ⟨⟨hAP, hBP⟩, hAB⟩
            · exact ⟨⟨hAP, hBP⟩, hAB⟩
        have hE_disj : Disjoint E₀ (E₁ ∪ E₂) := Finset.disjoint_left.mpr fun p hp0 hp12 ↦ by
          simp only [E₀, E₁, E₂, 𝒜c, ℬc, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
            Finset.mem_sdiff] at hp0 hp12
          rcases hp12 with ⟨⟨⟨_, h1⟩, _⟩, _⟩ | ⟨⟨_, _, h2⟩, _⟩
          · exact h1 hp0.1.1
          · exact h2 hp0.1.2
        have hE_inter : E₁ ∩ E₂ = E₁₂ := by
          ext ⟨A, B⟩
          simp only [E₁, E₂, E₁₂, 𝒜c, ℬc, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_product, Finset.mem_sdiff]
          tauto
        have hE_sum : E.card + E₁₂.card = E₀.card + E₁.card + E₂.card := by
          have h1 : E.card = E₀.card + (E₁ ∪ E₂).card := by
            rw [hE_eq, Finset.card_union_of_disjoint hE_disj]
          have h2 : (E₁ ∪ E₂).card + E₁₂.card = E₁.card + E₂.card := by
            rw [← hE_inter]; exact Finset.card_union_add_card_inter E₁ E₂
          omega
        have hE_card : E.card = 30 := by
          calc E.card
              = ∑ A ∈ P2, (P3.filter fun B ↦ A ⊆ B).card := by
                rw [Finset.card_filter, Finset.sum_product]
                exact Finset.sum_congr rfl fun A _ ↦ (Finset.card_filter _ _).symm
            _ = ∑ _A ∈ P2, 3 := Finset.sum_congr rfl hdeg2
            _ = P2.card * 3 := by simp
            _ = 30 := by rw [hP2_card]
        have hE₁_card : E₁.card = 6 := by
          calc E₁.card
              = ∑ A ∈ 𝒜c, (P3.filter fun B ↦ A ⊆ B).card := by
                rw [Finset.card_filter, Finset.sum_product]
                exact Finset.sum_congr rfl fun A _ ↦ (Finset.card_filter _ _).symm
            _ = ∑ _A ∈ 𝒜c, 3 := Finset.sum_congr rfl fun A hA ↦
                hdeg2 A (Finset.sdiff_subset hA)
            _ = 𝒜c.card * 3 := by simp
            _ = 6 := by rw [h𝒜c_card]
        have hE₂_card : E₂.card = 6 := by
          calc E₂.card
              = ∑ B ∈ ℬc, (P2.filter fun A ↦ A ⊆ B).card := by
                rw [Finset.card_filter, Finset.sum_product_right]
                exact Finset.sum_congr rfl fun B _ ↦ (Finset.card_filter _ _).symm
            _ = ∑ _B ∈ ℬc, 3 := Finset.sum_congr rfl fun B hB ↦
                hdeg3 B (Finset.sdiff_subset hB)
            _ = ℬc.card * 3 := by simp
            _ = 6 := by rw [hℬc_card]
        have hE₁₂_le : E₁₂.card ≤ 3 := by
          by_contra hgt
          have hE₁₂_eq : E₁₂ = 𝒜c ×ˢ ℬc := Finset.eq_of_subset_of_card_le
            (Finset.filter_subset _ _)
            (by rw [Finset.card_product, h𝒜c_card, hℬc_card]; omega)
          obtain ⟨A₁, A₂, hAne, hA_eq⟩ := Finset.card_eq_two.mp h𝒜c_card
          obtain ⟨B₁, B₂, hBne, hB_eq⟩ := Finset.card_eq_two.mp hℬc_card
          have hmemA₁ : A₁ ∈ P2 := Finset.sdiff_subset (hA_eq ▸ Finset.mem_insert_self A₁ {A₂})
          have hmemA₂ : A₂ ∈ P2 :=
            Finset.sdiff_subset (hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self A₂))
          have hmemB₁ : B₁ ∈ P3 := Finset.sdiff_subset (hB_eq ▸ Finset.mem_insert_self B₁ {B₂})
          have hmemB₂ : B₂ ∈ P3 :=
            Finset.sdiff_subset (hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂))
          have hsub : ∀ {A B}, A ∈ 𝒜c → B ∈ ℬc → A ⊆ B := fun {A B} hA hB ↦ by
            have hp : (A, B) ∈ E₁₂ := hE₁₂_eq.symm ▸ Finset.mem_product.mpr ⟨hA, hB⟩
            exact (Finset.mem_filter.mp hp).2
          have hA₁B₁ := hsub (hA_eq ▸ Finset.mem_insert_self A₁ {A₂})
            (hB_eq ▸ Finset.mem_insert_self B₁ {B₂})
          have hA₂B₁ := hsub
            (hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self A₂))
            (hB_eq ▸ Finset.mem_insert_self B₁ {B₂})
          have hA₁B₂ := hsub (hA_eq ▸ Finset.mem_insert_self A₁ {A₂})
            (hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂))
          have hA₂B₂ := hsub
            (hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self A₂))
            (hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂))
          have hA₁_c : A₁.card = 2 := (Finset.mem_powersetCard.mp hmemA₁).2
          have hA₂_c : A₂.card = 2 := (Finset.mem_powersetCard.mp hmemA₂).2
          have hB₁_c : B₁.card = 3 := (Finset.mem_powersetCard.mp hmemB₁).2
          have hB₂_c : B₂.card = 3 := (Finset.mem_powersetCard.mp hmemB₂).2
          have hnot : ¬ A₁ ⊆ A₂ := fun h ↦
            hAne (Finset.eq_of_subset_of_card_le h (by omega))
          obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp hnot
          have h3 : 3 ≤ (A₁ ∪ A₂).card := by
            have hsub_u : insert x A₂ ⊆ A₁ ∪ A₂ :=
              Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left A₂ hx₁, Finset.subset_union_right⟩
            calc 3 = A₂.card + 1 := by omega
              _ = (insert x A₂).card := (Finset.card_insert_of_notMem hx₂).symm
              _ ≤ (A₁ ∪ A₂).card := Finset.card_le_card hsub_u
          have hUB₁ : A₁ ∪ A₂ = B₁ := Finset.eq_of_subset_of_card_le
            (Finset.union_subset hA₁B₁ hA₂B₁) (by omega)
          have hUB₂ : A₁ ∪ A₂ = B₂ := Finset.eq_of_subset_of_card_le
            (Finset.union_subset hA₁B₂ hA₂B₂) (by omega)
          exact hBne (hUB₁.symm.trans hUB₂)
        rw [bipartiteEdges_def]
        change E₀.card ≤ 21
        omega
  have hbe_real : (bipartiteEdges 𝒜 ℬ : ℝ) ≤ 21 := by exact_mod_cast hbe_le
  norm_num; linarith

/-- Refutation of monotonicity of `xiStar n m` in `m` on its inhabited domain
(`1 ≤ m ≤ t ≤ choose n (n / 2) + choose n (n / 2 + 1)`): at `n = 5, m = 15, t = 16`, both
feasible sets are nonempty (with `16 ≤ choose 5 2 + choose 5 3 = 20`) and
`xiStar 5 15 ≥ 8 / 3 > 21 / 8 ≥ xiStar 5 16`, falsifying the monotonicity step at
`condsperner.tex:515, 519`. -/
theorem not_xiStar_mono :
    ¬ (∀ n m t : ℕ, 1 ≤ n → 1 ≤ m → m ≤ t →
      t ≤ n.choose (n / 2) + n.choose (n / 2 + 1) → xiStar n m ≤ xiStar n t) := by
  intro h
  have h5 : xiStar 5 15 ≤ xiStar 5 16 :=
    h 5 15 16 (by decide) (by decide) (by decide) (by decide)
  linarith [h5, xiStar_five_fifteen_ge, xiStar_five_sixteen_le]

end XiStarErrata

/-! ### 2. Repaired `Lemma \ref{main lemma}` Using `xiStarLe` -/

section RepairedMainLemma

/-- For `t ≥ 1`, the middle layer $\binom{[n]}{\lfloor n/2 \rfloor}$ has all components of order
`1 ≤ t`, giving $\binom{n}{\lfloor n / 2 \rfloor} \le \mathrm{La}(n, t)$. -/
theorem choose_half_le_la {n t : ℕ} (ht : 1 ≤ t) : n.choose (n / 2) ≤ la n t := by
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.powersetCard (n / 2)
  have hcomp : hasMaxComponentOrder ℱ t := by
    rw [hasMaxComponentOrder_iff_card_compFinset]; intro C
    obtain ⟨F₀, hF₀⟩ := compFinset_nonempty ℱ C
    have hF₀C := (mem_compFinset_iff.mp hF₀).2
    have hno_adj : ∀ x y : ↥ℱ, ¬ (compGraph ℱ).Adj x y := fun x y hadj ↦ by
      obtain ⟨hne, hsub | hsub⟩ := compGraph_adj_iff.mp hadj
      · have := (Finset.mem_powersetCard.mp x.2).2
        have := (Finset.mem_powersetCard.mp y.2).2
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)))
      · have := (Finset.mem_powersetCard.mp x.2).2
        have := (Finset.mem_powersetCard.mp y.2).2
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega))).symm
    have hsub : compFinset ℱ C ⊆ {F₀} := fun F hF ↦ by
      obtain ⟨hFℱ, hFC⟩ := mem_compFinset_iff.mp hF
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hFC.trans hF₀C.symm)
      cases w with
      | nil => exact Finset.mem_singleton_self F₀
      | @cons _ b _ h _ => exact False.elim (hno_adj _ b h)
    exact (Finset.card_le_card hsub).trans (by simpa using ht)
  simpa [ℱ] using card_le_la hcomp

private lemma sq_le_sixteen_mul_mul_sub {n j : ℕ} (hjn : j ≤ n)
    (hlow : n ≤ 4 * j) (hhigh : 4 * j ≤ 3 * n) : n ^ 2 ≤ 16 * j * (n - j) := by
  zify [hjn]
  have h1 : (0 : ℤ) ≤ (4 * (j : ℤ) - n) * (3 * n - 4 * j) := mul_nonneg
    (by linarith [show (n : ℤ) ≤ 4 * j by exact_mod_cast hlow])
    (by linarith [show 4 * (j : ℤ) ≤ 3 * n by exact_mod_cast hhigh])
  have hid : 16 * (j : ℤ) * ((n : ℤ) - j) - (n : ℤ) ^ 2 =
      (4 * (j : ℤ) - n) * (3 * n - 4 * j) + 2 * (n : ℤ) ^ 2 := by ring
  nlinarith

private lemma avgLubell_compFinset_le_of_isSkipless {n t : ℕ} (hn : 4 ≤ n)
    (hxi_lt : 16 * xiStarLe n t < (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ_skip : IsSkipless ℱ)
    (hℱ_comp : hasMaxComponentOrder ℱ t)
    (hℱ_mid : ∀ F ∈ ℱ, Nat.ceil ((n : ℝ) / 4) ≤ F.card ∧ F.card ≤ n - Nat.ceil ((n : ℝ) / 4))
    (C : (compGraph ℱ).ConnectedComponent) :
    avgLubell n (compFinset ℱ C) ≤ (1 - 16 * xiStarLe n t / (n : ℝ))⁻¹ := by
  let k := Nat.ceil ((n : ℝ) / 4)
  let C' := compFinset ℱ C
  let L : ℕ → Finset (Finset (Fin n)) := fun j ↦ C'.filter fun F ↦ F.card = j
  let B := (meetingPerms C').filter fun σ ↦ 2 ≤ permMeetsCount C' σ
  let E : ℕ → Finset (Finset (Fin n) × Finset (Fin n)) :=
    fun m ↦ (L m ×ˢ L (m + 1)).filter fun e ↦ e.1 ⊆ e.2
  let Eadj := (Finset.Icc k (n - k - 1)).biUnion E
  have hk_low : n ≤ 4 * k := by
    exact_mod_cast (by linarith [Nat.le_ceil ((n : ℝ) / 4)] : (n : ℝ) ≤ 4 * k)
  have hk_high : 4 * k ≤ n + 3 := by
    have : (4 * k : ℕ) < n + 4 := by
      exact_mod_cast (by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / 4)] :
        4 * (k : ℝ) < n + 4)
    omega
  have hj_bounds : ∀ j ∈ Finset.Icc k (n - k),
      1 ≤ j ∧ j ≤ n - 1 ∧ n ≤ 4 * j ∧ 4 * j ≤ 3 * n := fun j hj ↦ by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; exact ⟨by omega, by omega, by omega, by omega⟩
  have hC'_card : C'.card ≤ t := (hasMaxComponentOrder_iff_card_compFinset.mp hℱ_comp) C
  have hC'_mid : ∀ F ∈ C', F.card ∈ Finset.Icc k (n - k) := fun F hF ↦
    Finset.mem_Icc.mpr (hℱ_mid F (compFinset_subset ℱ C hF))
  have hmeet_ne : (meetingPerms C').Nonempty := by
    obtain ⟨F, hF⟩ := compFinset_nonempty ℱ C
    have hpos : 0 < ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ ↦ F ∈ Finset.permChain σ).card := by
      rw [Finset.card_filter_mem_permChain]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
    exact ⟨σ, mem_meetingPerms_iff.mpr ⟨F, hF, (Finset.mem_filter.mp hσ).2⟩⟩
  have hmeet_card_pos : (0 : ℝ) < ((meetingPerms C').card : ℝ) :=
    Nat.cast_pos.mpr hmeet_ne.card_pos
  let Tnat := ∑ F ∈ C', (F.card).factorial * (n - F.card).factorial
  let T : ℝ := (Tnat : ℝ)
  have hT_eq_sum : (∑ σ ∈ meetingPerms C', (permMeetsCount C' σ : ℝ)) = T := by
    have hnat : ∑ σ ∈ meetingPerms C', permMeetsCount C' σ = Tnat := by
      have h1 : ∑ σ ∈ meetingPerms C', permMeetsCount C' σ =
          ∑ σ : Equiv.Perm (Fin n), permMeetsCount C' σ :=
        Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ by
          rw [meetingPerms_def, Finset.mem_filter] at hσ; push Not at hσ
          exact Nat.lt_one_iff.mp (hσ (Finset.mem_univ σ))
      rw [h1]; simp_rw [permMeetsCount_def, Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun F _ ↦ by
        simpa only [Finset.card_filter] using Finset.card_filter_mem_permChain F
    dsimp only [T]; exact_mod_cast hnat
  have hT_layer : T = ∑ j ∈ Finset.Icc k (n - k),
      ((L j).card : ℝ) * ((j.factorial * (n - j).factorial : ℕ) : ℝ) := by
    have hnat : Tnat =
        ∑ j ∈ Finset.Icc k (n - k), (L j).card * (j.factorial * (n - j).factorial) := by
      dsimp only [Tnat]
      rw [← Finset.sum_fiberwise_of_maps_to (s := C') (t := Finset.Icc k (n - k))
        (g := Finset.card) (f := fun F ↦ (F.card).factorial * (n - F.card).factorial) hC'_mid]
      exact Finset.sum_congr rfl fun j _ ↦
        (Finset.sum_congr rfl fun F hF ↦ by rw [(Finset.mem_filter.mp hF).2]).trans
          (by rw [Finset.sum_const, smul_eq_mul])
    dsimp only [T]; exact_mod_cast hnat
  have hsplit : (∑ σ ∈ meetingPerms C', (permMeetsCount C' σ : ℝ)) ≤
      ((meetingPerms C').card : ℝ) + ∑ σ ∈ B, (permMeetsCount C' σ : ℝ) := by
    let G := (meetingPerms C').filter fun σ ↦ permMeetsCount C' σ = 1
    have hdisj : Disjoint G B := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : G ∪ B = meetingPerms C' := by
      ext σ; simp only [G, B, Finset.mem_union, Finset.mem_filter, meetingPerms_def,
        Finset.mem_univ, true_and]; omega
    have hsum_G : (∑ σ ∈ G, (permMeetsCount C' σ : ℝ)) = (G.card : ℝ) := by
      exact_mod_cast (Finset.sum_congr rfl fun σ hσ ↦ (Finset.mem_filter.mp hσ).2).trans
        (by simp [G])
    have hG_le : (G.card : ℝ) ≤ ((meetingPerms C').card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc ∑ σ ∈ meetingPerms C', (permMeetsCount C' σ : ℝ)
        = (G.card : ℝ) + ∑ σ ∈ B, (permMeetsCount C' σ : ℝ) := by
          rw [← hunion, Finset.sum_union hdisj, hsum_G]
      _ ≤ ((meetingPerms C').card : ℝ) + ∑ σ ∈ B, (permMeetsCount C' σ : ℝ) :=
          add_le_add hG_le le_rfl
  have hbad_perm : ∀ σ ∈ B, permMeetsCount C' σ ≤
      2 * (Eadj.filter fun e ↦ e.1 ∈ Finset.permChain σ ∧ e.2 ∈ Finset.permChain σ).card := by
    intro σ hσ
    have h2 : 2 ≤ permMeetsCount C' σ := (Finset.mem_filter.mp hσ).2
    let Sσ := C'.filter (· ∈ Finset.permChain σ)
    let Mσ := Sσ.image Finset.card
    have hinj_card : Set.InjOn Finset.card (Sσ : Set (Finset (Fin n))) := fun F₁ h1 F₂ h2 hc ↦ by
      have hs1 := Finset.mem_permChain_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      have hs2 := Finset.mem_permChain_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
      rw [← hs1, ← hs2, hc]
    have hM_card : Mσ.card = permMeetsCount C' σ := by
      rw [Finset.card_image_of_injOn hinj_card, permMeetsCount_def]
    have hM_ne : Mσ.Nonempty := Finset.card_pos.mp (by omega)
    let mMax := Mσ.max' hM_ne
    let g : ℕ → Finset (Fin n) × Finset (Fin n) :=
      fun m ↦ (Finset.permChainSet σ m, Finset.permChainSet σ (m + 1))
    have hg_map : ∀ m ∈ Mσ.erase mMax,
        g m ∈ Eadj.filter fun e ↦ e.1 ∈ Finset.permChain σ ∧ e.2 ∈ Finset.permChain σ := by
      intro m hm
      obtain ⟨hne, hmM⟩ := Finset.mem_erase.mp hm
      have hlt : m < mMax := lt_of_le_of_ne (Finset.le_max' Mσ m hmM) hne
      obtain ⟨Fm, hFmS, hFm_card⟩ := Finset.mem_image.mp hmM
      obtain ⟨Fmax, hFmaxS, hFmax_card⟩ := Finset.mem_image.mp (Finset.max'_mem Mσ hM_ne)
      obtain ⟨hFmC, hFmσ⟩ := Finset.mem_filter.mp hFmS
      obtain ⟨hFmaxC, hFmaxσ⟩ := Finset.mem_filter.mp hFmaxS
      have hFm_mid := Finset.mem_Icc.mp (hC'_mid Fm hFmC)
      have hFmax_mid := Finset.mem_Icc.mp (hC'_mid Fmax hFmaxC)
      have hFm_eq : Finset.permChainSet σ m = Fm := by
        rw [← hFm_card]; exact Finset.mem_permChain_iff.mp hFmσ
      have hFmax_eq : Finset.permChainSet σ mMax = Fmax := by
        dsimp only [mMax]; rw [← hFmax_card]; exact Finset.mem_permChain_iff.mp hFmaxσ
      have hAY := Finset.permChainSet_mono σ (Nat.le_succ m)
      have hYFmax : Finset.permChainSet σ (m + 1) ⊆ Fmax := by
        rw [← hFmax_eq]; exact Finset.permChainSet_mono σ (by omega)
      have hAℱ : Finset.permChainSet σ m ∈ ℱ := by rw [hFm_eq]; exact compFinset_subset ℱ C hFmC
      have hYℱ : Finset.permChainSet σ (m + 1) ∈ ℱ :=
        (isSkipless_def ℱ).mp hℱ_skip hAℱ (compFinset_subset ℱ C hFmaxC) hAY hYFmax
      have hY_card : (Finset.permChainSet σ (m + 1)).card = m + 1 :=
        Finset.card_permChainSet σ (by omega)
      have hA_card : (Finset.permChainSet σ m).card = m := Finset.card_permChainSet σ (by omega)
      have hadj : (compGraph ℱ).Adj ⟨_, hYℱ⟩ ⟨_, hAℱ⟩ := compGraph_adj_iff.mpr
        ⟨fun heq ↦ by have hc := congrArg (fun x : ↥ℱ ↦ x.1.card) heq; dsimp only at hc; omega,
          Or.inr hAY⟩
      have hAC : Finset.permChainSet σ m ∈ C' := by rw [hFm_eq]; exact hFmC
      have hYC : Finset.permChainSet σ (m + 1) ∈ C' := mem_compFinset_iff.mpr
        ⟨hYℱ, (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans
          (mem_compFinset_iff.mp hAC).2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hAC, hA_card⟩, Finset.mem_filter.mpr ⟨hYC, hY_card⟩⟩, hAY⟩⟩,
        ?_, ?_⟩
      · dsimp only [g]; rw [hFm_eq]; exact hFmσ
      · dsimp only [g]; exact Finset.mem_permChain_iff.mpr (by rw [hY_card])
    have hg_inj : Set.InjOn g (Mσ.erase mMax : Set ℕ) := fun m₁ h1 m₂ h2 heq ↦ by
      obtain ⟨Fm₁, hFm₁S, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_coe.mp h1)).2
      obtain ⟨Fm₂, hFm₂S, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_coe.mp h2)).2
      have hm₁ := (Finset.mem_Icc.mp (hC'_mid Fm₁ (Finset.mem_filter.mp hFm₁S).1)).2
      have hm₂ := (Finset.mem_Icc.mp (hC'_mid Fm₂ (Finset.mem_filter.mp hFm₂S).1)).2
      have hc := congrArg (fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1.card) heq
      dsimp only [g] at hc
      rwa [Finset.card_permChainSet σ (by omega), Finset.card_permChainSet σ (by omega)] at hc
    have hsub_le : permMeetsCount C' σ - 1 ≤
        (Eadj.filter fun e ↦ e.1 ∈ Finset.permChain σ ∧ e.2 ∈ Finset.permChain σ).card := by
      rw [← hM_card, ← Finset.card_erase_of_mem (Finset.max'_mem Mσ hM_ne),
        ← Finset.card_image_of_injOn hg_inj]
      exact Finset.card_le_card fun e he ↦ by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he; exact hg_map m hm
    omega
  have hE_disj : (Finset.Icc k (n - k - 1) : Set ℕ).PairwiseDisjoint E := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_left.mpr fun e he1 he2 ↦ hne <|
      ((Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1).2).symm.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp he2).1).1).2
  let wEdgeNat : ℕ → ℕ := fun m ↦ m.factorial * (n - m - 1).factorial
  let wEdge : ℕ → ℝ := fun m ↦ (wEdgeNat m : ℝ)
  let c : ℕ → ℝ := fun j ↦ ((L j).card : ℝ)
  have hB_nat : ∑ σ ∈ B, permMeetsCount C' σ ≤
      2 * ∑ m ∈ Finset.Icc k (n - k - 1), bipartiteEdges (L m) (L (m + 1)) * wEdgeNat m :=
    calc ∑ σ ∈ B, permMeetsCount C' σ
        ≤ 2 * ∑ σ ∈ B, (Eadj.filter fun e ↦
            e.1 ∈ Finset.permChain σ ∧ e.2 ∈ Finset.permChain σ).card := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hbad_perm
      _ ≤ 2 * ∑ σ : Equiv.Perm (Fin n), (Eadj.filter fun e ↦
            e.1 ∈ Finset.permChain σ ∧ e.2 ∈ Finset.permChain σ).card :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      _ = 2 * ∑ e ∈ Eadj, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            fun σ ↦ e.1 ∈ Finset.permChain σ ∧ e.2 ∈ Finset.permChain σ).card := by
          congr 1; simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = 2 * ∑ m ∈ Finset.Icc k (n - k - 1), bipartiteEdges (L m) (L (m + 1)) * wEdgeNat m := by
          congr 1; rw [Finset.sum_biUnion hE_disj]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hpair : ∀ e ∈ E m, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              fun σ ↦ e.1 ∈ Finset.permChain σ ∧ e.2 ∈ Finset.permChain σ).card = wEdgeNat m :=
            fun e he ↦ by
              obtain ⟨heprod, hesub⟩ := Finset.mem_filter.mp he
              obtain ⟨he1, he2⟩ := Finset.mem_product.mp heprod
              have hc1 := (Finset.mem_filter.mp he1).2
              have hc2 := (Finset.mem_filter.mp he2).2
              have hssub : e.1 ⊂ e.2 := Finset.ssubset_iff_subset_ne.mpr
                ⟨hesub, fun h ↦ by have := congrArg Finset.card h; omega⟩
              rw [Finset.card_filter_mem_permChain_pair hssub, hc1, hc2,
                show m + 1 - m = 1 by omega, Nat.factorial_one, mul_one, Nat.sub_add_eq]
          rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, bipartiteEdges_def]
  have hL_sub : ∀ j, L j ⊆ Finset.univ.powersetCard j := fun j F hF ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, (Finset.mem_filter.mp hF).2⟩
  have hcard_pair : ∀ j, (L j).card + (L (j + 1)).card ≤ t := fun j ↦ by
    have hdisj : Disjoint (L j) (L (j + 1)) := Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans hC'_card
  have hsum_shift₁ : ∑ m ∈ Finset.Icc k (n - k - 1), c m * wEdge m ≤
      ∑ j ∈ Finset.Icc k (n - k), c j * wEdge j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le _ 1))
      fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum_shift₂ : ∑ m ∈ Finset.Icc k (n - k - 1), c (m + 1) * wEdge m ≤
      ∑ j ∈ Finset.Icc k (n - k), c j * wEdge (j - 1) := by
    have himg : Finset.Icc (k + 1) (n - k) = (Finset.Icc k (n - k - 1)).image (· + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨m, hm, hm_eq⟩ ↦ by omega⟩
    rw [show ∑ m ∈ Finset.Icc k (n - k - 1), c (m + 1) * wEdge m =
        ∑ j ∈ Finset.Icc (k + 1) (n - k), c j * wEdge (j - 1) by
      rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]; simp only [Nat.add_sub_cancel]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.le_succ k))
      fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hw_bound : ∀ j ∈ Finset.Icc k (n - k),
      wEdge j + wEdge (j - 1) ≤ (16 / (n : ℝ)) * ((j.factorial * (n - j).factorial : ℕ) : ℝ) := by
    intro j hj; obtain ⟨hj1, hj_le, hlow, hhigh⟩ := hj_bounds j hj
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hj_fac : j.factorial = j * (j - 1).factorial :=
      (Nat.mul_factorial_pred (by omega : j ≠ 0)).symm
    have hnj_fac : (n - j).factorial = (n - j) * (n - j - 1).factorial :=
      (Nat.mul_factorial_pred (by omega : n - j ≠ 0)).symm
    have hsum_nat : wEdgeNat j + wEdgeNat (j - 1) =
        n * ((j - 1).factorial * (n - j - 1).factorial) := by
      dsimp only [wEdgeNat]; rw [show n - (j - 1) - 1 = n - j by omega, hj_fac, hnj_fac]
      calc j * (j - 1).factorial * (n - j - 1).factorial +
            (j - 1).factorial * ((n - j) * (n - j - 1).factorial)
          = (j + (n - j)) * ((j - 1).factorial * (n - j - 1).factorial) := by ring
        _ = n * ((j - 1).factorial * (n - j - 1).factorial) := by rw [Nat.add_sub_of_le (by omega)]
    have h16_nat : n * (n * ((j - 1).factorial * (n - j - 1).factorial)) ≤
        16 * (j.factorial * (n - j).factorial) :=
      calc n * (n * ((j - 1).factorial * (n - j - 1).factorial))
          = n ^ 2 * ((j - 1).factorial * (n - j - 1).factorial) := by ring
        _ ≤ 16 * j * (n - j) * ((j - 1).factorial * (n - j - 1).factorial) :=
            Nat.mul_le_mul_right _ (sq_le_sixteen_mul_mul_sub (by omega : j ≤ n) hlow hhigh)
        _ = 16 * ((j * (j - 1).factorial) * ((n - j) * (n - j - 1).factorial)) := by ring
        _ = 16 * (j.factorial * (n - j).factorial) := by rw [← hj_fac, ← hnj_fac]
    have h16_real : (n : ℝ) * (wEdge j + wEdge (j - 1)) ≤
        16 * ((j.factorial * (n - j).factorial : ℕ) : ℝ) := by
      have hwsum : wEdge j + wEdge (j - 1) =
          ((n * ((j - 1).factorial * (n - j - 1).factorial) : ℕ) : ℝ) := by
        dsimp only [wEdge]; exact_mod_cast hsum_nat
      rw [hwsum]; exact_mod_cast h16_nat
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; linarith
  have hB_le : (∑ σ ∈ B, (permMeetsCount C' σ : ℝ)) ≤ (16 * xiStarLe n t / (n : ℝ)) * T := by
    have hB_real : (∑ σ ∈ B, (permMeetsCount C' σ : ℝ)) ≤
        2 * ∑ m ∈ Finset.Icc k (n - k - 1), (bipartiteEdges (L m) (L (m + 1)) : ℝ) * wEdge m := by
      dsimp only [wEdge]; exact_mod_cast hB_nat
    have hxi_nn : 0 ≤ xiStarLe n t := xiStarLe_nonneg n t
    have hbe_sum : 2 * ∑ m ∈ Finset.Icc k (n - k - 1),
          (bipartiteEdges (L m) (L (m + 1)) : ℝ) * wEdge m ≤
        xiStarLe n t * ∑ m ∈ Finset.Icc k (n - k - 1), (c m * wEdge m + c (m + 1) * wEdge m) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmn : m < n := by have := (Finset.mem_Icc.mp hm).2; omega
      have hbe : (bipartiteEdges (L m) (L (m + 1)) : ℝ) ≤
          (c m + c (m + 1)) * xiStarLe n t / 2 := by
        simpa [c, Nat.cast_add] using bipartiteEdges_le_xiStarLe (n := n) (t := t) (k := m) hmn
          (hL_sub m) (hL_sub (m + 1)) (hcard_pair m)
      calc 2 * ((bipartiteEdges (L m) (L (m + 1)) : ℝ) * wEdge m)
          ≤ 2 * (((c m + c (m + 1)) * xiStarLe n t / 2) * wEdge m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hbe (Nat.cast_nonneg _)) zero_le_two
        _ = xiStarLe n t * (c m * wEdge m + c (m + 1) * wEdge m) := by ring
    calc (∑ σ ∈ B, (permMeetsCount C' σ : ℝ))
        ≤ xiStarLe n t * ∑ m ∈ Finset.Icc k (n - k - 1),
            (c m * wEdge m + c (m + 1) * wEdge m) := hB_real.trans hbe_sum
      _ ≤ xiStarLe n t * ∑ j ∈ Finset.Icc k (n - k), c j * (wEdge j + wEdge (j - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hxi_nn; rw [Finset.sum_add_distrib]
          exact (add_le_add hsum_shift₁ hsum_shift₂).trans_eq <| by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ xiStarLe n t * ∑ j ∈ Finset.Icc k (n - k),
            c j * ((16 / (n : ℝ)) * ((j.factorial * (n - j).factorial : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hw_bound j hj) (Nat.cast_nonneg _)) hxi_nn
      _ = (16 * xiStarLe n t / (n : ℝ)) * T := by
          rw [hT_layer, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hT_avg : T = avgLubell n C' * ((meetingPerms C').card : ℝ) := by
    rw [avgLubell_def, hT_eq_sum, div_mul_cancel₀ _ hmeet_card_pos.ne']
  have havg_ineq : avgLubell n C' ≤ 1 + (16 * xiStarLe n t / (n : ℝ)) * avgLubell n C' := by
    refine le_of_mul_le_mul_right ?_ hmeet_card_pos
    calc avgLubell n C' * ((meetingPerms C').card : ℝ)
        = ∑ σ ∈ meetingPerms C', (permMeetsCount C' σ : ℝ) := hT_avg.symm.trans hT_eq_sum.symm
      _ ≤ ((meetingPerms C').card : ℝ) + ∑ σ ∈ B, (permMeetsCount C' σ : ℝ) := hsplit
      _ ≤ ((meetingPerms C').card : ℝ) + (16 * xiStarLe n t / (n : ℝ)) * T :=
          add_le_add le_rfl hB_le
      _ = (1 + (16 * xiStarLe n t / (n : ℝ)) * avgLubell n C') * ((meetingPerms C').card : ℝ) := by
          rw [hT_avg]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : 0 < 1 - 16 * xiStarLe n t / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]; exact hxi_lt
  rw [inv_eq_one_div, le_div_iff₀ hden_pos]; linarith

private lemma laMid_le_inv_sub_xiStarLe_mul_choose_half {n t : ℕ} (hn : 4 ≤ n) (ht : 1 ≤ t)
    (hxi_lt : 16 * xiStarLe n t < (n : ℝ)) :
    (laMid n t (Nat.ceil ((n : ℝ) / 4)) : ℝ) ≤
      (1 - 16 * xiStarLe n t / (n : ℝ))⁻¹ * (n.choose (n / 2) : ℝ) := by
  obtain ⟨ℱ, hℱ_skip, hℱ_comp, hℱ_mid, hℱ_card⟩ :=
    exists_isSkipless_hasMaxComponentOrder_card_eq_laMid (n := n)
      (k := Nat.ceil ((n : ℝ) / 4)) ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : 0 < 1 - 16 * xiStarLe n t / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]; exact hxi_lt
  have hlub : lubell n ℱ ≤ (1 - 16 * xiStarLe n t / (n : ℝ))⁻¹ := by
    by_cases hne : ℱ.Nonempty
    · obtain ⟨C, h1, h2⟩ := exists_component_avgLubell_ge_avgLubell hne
      exact (h1.trans h2).trans
        (avgLubell_compFinset_le_of_isSkipless hn hxi_lt hℱ_skip hℱ_comp hℱ_mid C)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, lubell_empty]; exact (inv_pos.mpr hden_pos).le
  rw [← hℱ_card]
  exact (card_le_lubell_mul_choose_half n ℱ).trans
    (mul_le_mul_of_nonneg_right hlub (Nat.cast_nonneg _))

private lemma outer_filter_subset_rpow_lt (n : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
        fun X ↦ X.card < Nat.ceil ((n : ℝ) / 4) ∨ n - Nat.ceil ((n : ℝ) / 4) < X.card) ⊆
      (Finset.univ : Finset (Finset (Fin n))).filter
        fun X ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ) < |(X.card : ℝ) - (n : ℝ) / 2| := by
  intro X hX; refine Finset.mem_filter.mpr ⟨Finset.mem_univ X, ?_⟩; rw [Real.rpow_one]
  rcases (Finset.mem_filter.mp hX).2 with hlt | hgt
  · have hlt_real : (X.card : ℝ) < (n : ℝ) / 4 := Nat.lt_ceil.mp hlt
    exact (by linarith : (1 / 4 : ℝ) * (n : ℝ) < (n : ℝ) / 2 - (X.card : ℝ)).trans_le
      (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hX_le : X.card ≤ n := by simpa using X.card_le_univ
    have hsub_real : ((n - X.card : ℕ) : ℝ) < (n : ℝ) / 4 := Nat.lt_ceil.mp (by omega)
    rw [Nat.cast_sub hX_le] at hsub_real
    exact (by linarith : (1 / 4 : ℝ) * (n : ℝ) < (X.card : ℝ) - (n : ℝ) / 2).trans_le
      (le_abs_self _)

/-- **Repaired Lemma `\ref{main lemma}`**: if `t n ≥ 1` eventually and
`xiStarLe n (t n) = o(n)`, then `la n (t n) / choose n (n / 2) → 1` as `n → ∞`. -/
theorem tendsto_la_div_choose_half_of_xiStarLe_isLittleO {t : ℕ → ℕ}
    (ht : ∀ᶠ n in Filter.atTop, 1 ≤ t n)
    (hxi : (fun n ↦ xiStarLe n (t n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    Filter.Tendsto (fun n ↦ (la n (t n) : ℝ) / (n.choose (n / 2) : ℝ)) Filter.atTop (𝓝 1) := by
  have hratio_zero :
      Filter.Tendsto (fun n ↦ 16 * xiStarLe n (t n) / (n : ℝ)) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hxi.bound (show 0 < ε / 32 by positivity))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
    have hbnd := hN n ((le_max_left N 1).trans hn)
    rw [Real.norm_of_nonneg (xiStarLe_nonneg n (t n)), Real.norm_of_nonneg hn_pos.le] at hbnd
    have hnn : 0 ≤ 16 * xiStarLe n (t n) / (n : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (xiStarLe_nonneg n (t n))) hn_pos.le
    have hle : 16 * xiStarLe n (t n) / (n : ℝ) ≤ ε / 2 := by rw [div_le_iff₀ hn_pos]; linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  have hupper_tendsto :
      Filter.Tendsto (fun n ↦ (1 - 16 * xiStarLe n (t n) / (n : ℝ))⁻¹ +
        (((Finset.univ : Finset (Finset (Fin n))).filter
            fun X ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ) < |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) /
          (n.choose (n / 2) : ℝ)) Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun n ↦ (1 - 16 * xiStarLe n (t n) / (n : ℝ))⁻¹)
        Filter.atTop (𝓝 1) := by
      simpa only [sub_zero, inv_one] using
        (tendsto_const_nhds.sub hratio_zero).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa only [add_zero] using hinv.add
      (Finset.tendsto_card_filter_rpow_lt_abs_sub_div_choose_half (c := 1 / 4) (θ := 1)
        (by norm_num) (by norm_num))
  have hxi_lt : ∀ᶠ n in Filter.atTop, 16 * xiStarLe n (t n) < (n : ℝ) := by
    filter_upwards [hratio_zero.eventually (gt_mem_nhds one_pos), Filter.eventually_ge_atTop 1]
      with n hn hn1 using (div_lt_one (Nat.cast_pos.mpr hn1)).mp hn
  have hlower_le : ∀ᶠ n in Filter.atTop,
      (1 : ℝ) ≤ (la n (t n) : ℝ) / (n.choose (n / 2) : ℝ) := by
    filter_upwards [ht] with n hn
    rw [one_le_div (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2)))]
    exact_mod_cast choose_half_le_la hn
  have hupper_le : ∀ᶠ n in Filter.atTop,
      (la n (t n) : ℝ) / (n.choose (n / 2) : ℝ) ≤
        (1 - 16 * xiStarLe n (t n) / (n : ℝ))⁻¹ +
          (((Finset.univ : Finset (Finset (Fin n))).filter
              fun X ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ) <
                |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) /
            (n.choose (n / 2) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 4, ht, hxi_lt] with n hn4 htn hlt
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hsplit_real : (la n (t n) : ℝ) ≤
        (laMid n (t n) (Nat.ceil ((n : ℝ) / 4)) : ℝ) +
          (((Finset.univ : Finset (Finset (Fin n))).filter
              fun X ↦ X.card < Nat.ceil ((n : ℝ) / 4) ∨
                n - Nat.ceil ((n : ℝ) / 4) < X.card).card : ℝ) := by
      exact_mod_cast la_le_laMid_add_outer n (t n) (Nat.ceil ((n : ℝ) / 4))
    have hout_le :
        (((Finset.univ : Finset (Finset (Fin n))).filter
            fun X ↦ X.card < Nat.ceil ((n : ℝ) / 4) ∨
              n - Nat.ceil ((n : ℝ) / 4) < X.card).card : ℝ) ≤
          (((Finset.univ : Finset (Finset (Fin n))).filter
              fun X ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ) <
                |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (outer_filter_subset_rpow_lt n)
    calc (la n (t n) : ℝ) / (n.choose (n / 2) : ℝ)
        ≤ ((1 - 16 * xiStarLe n (t n) / (n : ℝ))⁻¹ * (n.choose (n / 2) : ℝ) +
            (((Finset.univ : Finset (Finset (Fin n))).filter
                fun X ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ) <
                  |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ)) /
            (n.choose (n / 2) : ℝ) :=
          div_le_div_of_nonneg_right (hsplit_real.trans
            (add_le_add (laMid_le_inv_sub_xiStarLe_mul_choose_half hn4 htn hlt) hout_le))
            hch_pos.le
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hch_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    hlower_le hupper_le

/-- `IsLittleO` formulation of the repaired Lemma `\ref{main lemma}`:
`la n (t n) - choose n (n / 2) = o(choose n (n / 2))`. -/
theorem la_sub_choose_half_isLittleO_of_xiStarLe_isLittleO {t : ℕ → ℕ}
    (ht : ∀ᶠ n in Filter.atTop, 1 ≤ t n)
    (hxi : (fun n ↦ xiStarLe n (t n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n ↦ (la n (t n) : ℝ) - (n.choose (n / 2) : ℝ)) =o[Filter.atTop]
      (fun n ↦ (n.choose (n / 2) : ℝ)) := by
  have hlim := tendsto_la_div_choose_half_of_xiStarLe_isLittleO ht hxi
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hev : ∀ᶠ n in Filter.atTop, |(la n (t n) : ℝ) / (n.choose (n / 2) : ℝ) - 1| < c := by
    rw [Filter.eventually_atTop]
    simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp hlim c hc
  filter_upwards [hev] with n hn
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hch_pos.le]
  calc |(la n (t n) : ℝ) - (n.choose (n / 2) : ℝ)|
      = |(la n (t n) : ℝ) / (n.choose (n / 2) : ℝ) - 1| * (n.choose (n / 2) : ℝ) := by
        rw [← (by rw [sub_div, div_self hch_pos.ne'] :
          ((la n (t n) : ℝ) - (n.choose (n / 2) : ℝ)) / (n.choose (n / 2) : ℝ) =
            (la n (t n) : ℝ) / (n.choose (n / 2) : ℝ) - 1),
          abs_div, abs_of_pos hch_pos, div_mul_cancel₀ _ hch_pos.ne']
    _ ≤ c * (n.choose (n / 2) : ℝ) := mul_le_mul_of_nonneg_right hn.le hch_pos.le

end RepairedMainLemma

/-! ### 3. Fixed-`t` Warmup (`condsperner.tex:373-415`) -/

section FixedTWarmup

/-- Fixed-$t$ warmup case of `Theorem \ref{main}`: for every constant $t \ge 1$,
$\mathrm{La}(n, t) / \binom{n}{\lfloor n / 2 \rfloor} \to 1$ as $n \to \infty$. -/
theorem tendsto_la_div_choose_half_of_const {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto (fun n ↦ (la n t : ℝ) / (n.choose (n / 2) : ℝ)) Filter.atTop (𝓝 1) := by
  refine tendsto_la_div_choose_half_of_xiStarLe_isLittleO
    (Filter.Eventually.of_forall fun _ ↦ ht) ?_
  rw [Asymptotics.isLittleO_iff]; intro c hc
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (((t : ℝ) / 2) / c) + 1, fun n hn ↦ ?_⟩
  have hceil : ((t : ℝ) / 2) / c ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (((t : ℝ) / 2) / c) ≤ n))
  have hmul : (t : ℝ) / 2 ≤ c * (n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hceil
  rw [Real.norm_of_nonneg (xiStarLe_nonneg n t), Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact (xiStarLe_le_half_self n t).trans hmul

end FixedTWarmup

/-! ### 4. `Theorem \ref{main}` (`condsperner.tex:159-162`, `651-657`) -/

section MainTheorem

private lemma eventually_div_logb_two_ge (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let N₀ : ℕ := max 2 (Nat.ceil (2 * max M 0 / Real.log 2))
  refine Filter.eventually_atTop.mpr ⟨N₀ * N₀, fun n hn ↦ ?_⟩
  have hN₀2 : 2 ≤ N₀ := le_max_left _ _
  have hn4 : 4 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ge : (N₀ : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg N₀) hn_pos.le]
    exact_mod_cast (by rw [sq]; exact hn : N₀ ^ 2 ≤ n)
  have hlog_n : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)).trans (by linarith)
    calc Real.log (n : ℝ) = Real.log ((Real.sqrt (n : ℝ)) ^ 2) := by rw [Real.sq_sqrt hn_pos.le]
      _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left h1 zero_le_two
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hlog2_pos
  have hdiv_ge : (Real.log 2 / 2) * Real.sqrt (n : ℝ) ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := by
    rw [le_div_iff₀ hlogb_pos]
    calc (Real.log 2 / 2) * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)
        ≤ (Real.log 2 / 2) * Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_n hlog2_pos.le) (by positivity)
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by field_simp [hlog2_pos.ne']
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hceil : 2 * max M 0 / Real.log 2 ≤ (N₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hmul : 2 * max M 0 ≤ (N₀ : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hceil
  exact ((le_max_left M 0).trans ((by linarith : max M 0 ≤ (Real.log 2 / 2) * (N₀ : ℝ)).trans
    (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)))).trans hdiv_ge

private lemma xiStarLe_isLittleO_of_bigO_two_pow {t : ℕ → ℕ} {g : ℕ → ℝ}
    (ht_bigO : (fun n ↦ (t n : ℝ)) =O[Filter.atTop] (fun n ↦ (2 : ℝ) ^ (g n)))
    (hg_littleO : g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ))) :
    (fun n ↦ xiStarLe n (t n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_const_xiStarLe_le_logb
  obtain ⟨C₁, hC₁⟩ := ht_bigO.bound
  let C₂ : ℝ := max C₁ 1
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans_le (le_max_right C₁ 1)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have ht_le : ∀ᶠ n in Filter.atTop, (t n : ℝ) ≤ C₂ * (2 : ℝ) ^ (g n) := by
    filter_upwards [hC₁] with n hn
    have h2pos : 0 < (2 : ℝ) ^ (g n) := Real.rpow_pos_of_pos zero_lt_two _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h2pos.le] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) h2pos.le)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  let δ : ℝ := min (1 / 2) (c / (4 * C₀))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hn_four : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ (c / 2) * (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (4 / (c / 2)), fun n hn ↦ ?_⟩
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans
      (by exact_mod_cast hn))
  filter_upwards [Filter.eventually_ge_atTop 3, ht_le, hg_littleO.bound hδ_pos,
      eventually_div_logb_two_ge (Real.logb 2 C₂ / δ), hn_four] with
      n hn3 htn hgn hdivn h4n
  have hlogb_n_gt1 : 1 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb, one_lt_div hlog2_pos]
    exact Real.log_lt_log zero_lt_two (by exact_mod_cast (by omega : 2 < n))
  have hlogb_n_pos : 0 < Real.logb 2 (n : ℝ) := zero_lt_one.trans hlogb_n_gt1
  have hdiv_nn : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (xiStarLe_nonneg n (t n)), Real.norm_of_nonneg (Nat.cast_nonneg n)]
  by_cases ht4 : t n < 4
  · exact (xiStarLe_le_four (by omega : t n < 5)).trans (by linarith)
  · have ht3 : 3 ≤ t n := by omega
    have hlogb_t_ge2 : 2 ≤ Real.logb 2 (t n : ℝ) := by
      have hlog_le := Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : 4 ≤ t n) : (2 : ℝ) ^ (2 : ℕ) ≤ (t n : ℝ))
      rw [Real.log_pow] at hlog_le; rw [Real.logb, le_div_iff₀ hlog2_pos]; simpa using hlog_le
    have hlogb_t_le : Real.logb 2 (t n : ℝ) ≤ Real.logb 2 C₂ + g n := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (g n) := Real.rpow_pos_of_pos zero_lt_two _
      have hlog_mul := Real.log_le_log (by exact_mod_cast (by omega : 0 < t n)) htn
      rw [Real.log_mul hC₂_pos.ne' h2pos.ne', Real.log_rpow zero_lt_two] at hlog_mul
      calc Real.logb 2 (t n : ℝ) = Real.log (t n : ℝ) / Real.log 2 := rfl
        _ ≤ (Real.log C₂ + g n * Real.log 2) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_mul hlog2_pos.le
        _ = Real.logb 2 C₂ + g n := by
          rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne', Real.logb]
    have hg_abs : |g n| ≤ δ * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hdiv_nn] using hgn
    have hC₂_abs : Real.logb 2 C₂ ≤ δ * ((n : ℝ) / Real.logb 2 (n : ℝ)) :=
      (div_le_iff₀ hδ_pos).mp hdivn |>.trans_eq (mul_comm _ _)
    have hlogb_t_bnd : Real.logb 2 (t n : ℝ) ≤ 2 * δ * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
      linarith [le_abs_self (g n)]
    have hlogb_t_le_n : Real.logb 2 (t n : ℝ) ≤ (n : ℝ) :=
      calc Real.logb 2 (t n : ℝ) ≤ 2 * δ * ((n : ℝ) / Real.logb 2 (n : ℝ)) := hlogb_t_bnd
        _ ≤ 1 * ((n : ℝ) / Real.logb 2 (n : ℝ)) := mul_le_mul_of_nonneg_right
            (by linarith [min_le_left (1 / 2) (c / (4 * C₀))]) hdiv_nn
        _ ≤ (n : ℝ) := by rw [one_mul]; exact div_le_self (Nat.cast_nonneg n) hlogb_n_gt1.le
    have hloglog_le : Real.logb 2 (Real.logb 2 (t n : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hlogb_t_le_n) hlog2_pos.le
    have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 (t n : ℝ)) :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀1
    have h2C₀δ : 2 * C₀ * δ ≤ c / 2 :=
      calc 2 * C₀ * δ ≤ 2 * C₀ * (c / (4 * C₀)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = c / 2 := by field_simp [hC₀_pos.ne']; ring
    calc xiStarLe n (t n)
        ≤ C₀ * Real.logb 2 (t n : ℝ) * Real.logb 2 (Real.logb 2 (t n : ℝ)) := hC₀ ht3
      _ ≤ C₀ * (2 * δ * ((n : ℝ) / Real.logb 2 (n : ℝ))) * Real.logb 2 (n : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogb_t_bnd hC₀_pos.le) hloglog_le hloglog_nn
            (mul_nonneg hC₀_pos.le (by positivity))
      _ = 2 * C₀ * δ * (n : ℝ) := by field_simp [hlogb_n_pos.ne']
      _ ≤ (c / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right h2C₀δ (Nat.cast_nonneg n)
      _ ≤ c * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Theorem `\ref{main}`** (`condsperner.tex:159-162`, `651-657`): if `t n ≥ 1` eventually,
`t n = O(2 ^ (g n))`, and `g n = o(n / log₂ n)`, then
$\mathrm{La}(n, t(n)) / \binom{n}{\lfloor n / 2 \rfloor} \to 1$ as $n \to \infty$. -/
theorem tendsto_la_div_choose_half_main {t : ℕ → ℕ} {g : ℕ → ℝ}
    (ht : ∀ᶠ n in Filter.atTop, 1 ≤ t n)
    (ht_bigO : (fun n ↦ (t n : ℝ)) =O[Filter.atTop] (fun n ↦ (2 : ℝ) ^ (g n)))
    (hg_littleO : g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ))) :
    Filter.Tendsto (fun n ↦ (la n (t n) : ℝ) / (n.choose (n / 2) : ℝ)) Filter.atTop (𝓝 1) :=
  tendsto_la_div_choose_half_of_xiStarLe_isLittleO ht
    (xiStarLe_isLittleO_of_bigO_two_pow ht_bigO hg_littleO)

/-- `IsLittleO` form of **Theorem `\ref{main}`**:
$\mathrm{La}(n, t(n)) - \binom{n}{\lfloor n / 2 \rfloor} =
o(\binom{n}{\lfloor n / 2 \rfloor})$. -/
theorem la_isLittleO_main {t : ℕ → ℕ} {g : ℕ → ℝ}
    (ht : ∀ᶠ n in Filter.atTop, 1 ≤ t n)
    (ht_bigO : (fun n ↦ (t n : ℝ)) =O[Filter.atTop] (fun n ↦ (2 : ℝ) ^ (g n)))
    (hg_littleO : g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ))) :
    (fun n ↦ (la n (t n) : ℝ) - (n.choose (n / 2) : ℝ)) =o[Filter.atTop]
      (fun n ↦ (n.choose (n / 2) : ℝ)) :=
  la_sub_choose_half_isLittleO_of_xiStarLe_isLittleO ht
    (xiStarLe_isLittleO_of_bigO_two_pow ht_bigO hg_littleO)

/-- Natural-logarithm variant of **Theorem `\ref{main}`**: if `t n ≥ 1` eventually,
`t n = O(2 ^ (g n))`, and `g n = o(n / log n)`, then
$\mathrm{La}(n, t(n)) / \binom{n}{\lfloor n / 2 \rfloor} \to 1$ as $n \to \infty$. -/
theorem tendsto_la_div_choose_half_main_log {t : ℕ → ℕ} {g : ℕ → ℝ}
    (ht : ∀ᶠ n in Filter.atTop, 1 ≤ t n)
    (ht_bigO : (fun n ↦ (t n : ℝ)) =O[Filter.atTop] (fun n ↦ (2 : ℝ) ^ (g n)))
    (hg_littleO : g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ))) :
    Filter.Tendsto (fun n ↦ (la n (t n) : ℝ) / (n.choose (n / 2) : ℝ)) Filter.atTop (𝓝 1) := by
  have hg_logb : g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ)) := by
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    rw [Asymptotics.isLittleO_iff] at hg_littleO ⊢; intro c hc
    filter_upwards [hg_littleO (mul_pos hc hlog2_pos)] with n hn
    have heq : (n : ℝ) / Real.log (n : ℝ) = ((n : ℝ) / Real.logb 2 (n : ℝ)) / Real.log 2 := by
      by_cases h0 : Real.log (n : ℝ) = 0
      · simp [Real.logb, h0]
      · rw [Real.logb]; field_simp [h0, hlog2_pos.ne']
    rw [heq, norm_div, Real.norm_of_nonneg hlog2_pos.le] at hn
    calc ‖g n‖ ≤ c * Real.log 2 * (‖(n : ℝ) / Real.logb 2 (n : ℝ)‖ / Real.log 2) := hn
      _ = c * ‖(n : ℝ) / Real.logb 2 (n : ℝ)‖ := by field_simp [hlog2_pos.ne']
  exact tendsto_la_div_choose_half_main ht ht_bigO hg_logb

end MainTheorem

end Papers.arxiv_2411_07985
