module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15579.ZarankiewiczSubcritical

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Super-Threshold $p$-Norm Zarankiewicz Asymptotics and Phase Transition

This module formalizes the super-threshold $p$-norm Zarankiewicz theorem, the full two-sided
phase transition,
and the $K_{3, 2}$ active-vertex counterexample from Section 7 and Appendix A
(`lines 1768–1797`, `1862–1872`) of `arXiv:2411.15579` (*Phase transition of degenerate Turán
problems in $p$-norms* by Jun Gao, Xizhi Liu, Jie Ma, and Oleg Pikhurko), proved under standard
Lean axioms inside `namespace Papers.arxiv_2411_15579`.

## Main declarations

- `prop_zaran_p_large`: super-threshold $p$-norm Zarankiewicz asymptotics for
  $p > \max(1, \frac{1}{2 - \alpha - \beta})$ with explicit $f = o_n(n^p)$ and $g = o_m(m^p)$
  remainders.
- `thm_zaran_threshold`: complete left and right $p$-norm Zarankiewicz phase transition across
  $1 \le p < p_*$, $1 \le p = p_*$, and $p > \max(1, p_*)$.
- `counterexample_zaran_threshold_indepCoverNum`: concrete $K_{3, 2}$ witness showing that above
  the Zarankiewicz threshold the sharp leading coefficient is `leftActiveCount F - 1 = 2` rather
  than `F.toUniformHypergraph.indepCoverNum - 1 = 1`.

## Source correspondence

- `arXiv-version.tex`:
  - Appendix A (`\label{PROP:Zaran-p-large}`, `lines 1862–1871`): `prop_zaran_p_large`.
  - Section 7 (`\label{THM:Zaran-threshold}`, `lines 1768–1793`): `thm_zaran_threshold`,
    `counterexample_zaran_threshold_indepCoverNum`.

## Formalization notes

1. In `THM:Zaran-threshold` (`lines 1779, 1789`) and `PROP:Zaran-p-large` (`line 1866`), the
   asymptotic leading coefficients above the threshold $p > \max(1, \frac{1}{2 - \alpha - \beta})$
   are `leftActiveCount F - 1` for $Z_{p, \mathrm{left}}$ (for $|W_1| \le m$) and
   `rightActiveCount F - 1` for $Z_{p, \mathrm{right}}$ (for $|W_2| \le n$) rather than
   $\tau_{\mathrm{ind}}(F) - 1$, as witnessed on $F = K_{3, 2}$ in
   `counterexample_zaran_threshold_indepCoverNum`. Additional boundary witnesses (covering
   $p \le 1$, critical $p_* < 1$, and $m < |W_1|$ with isolated vertices) live in
   `ZarankiewiczCounterexamples.lean`. See `Papers/arxiv_2411_15579/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter TauCeti
open scoped SimpleGraph Topology

/-! ### 4. Super-Threshold Regime (`PROP:Zaran-p-large`), `THM:Zaran-threshold`, and $K_{3, 2}$ -/

section ZarankiewiczLargeP

private lemma leftActiveCount_pos_of_ne_bot {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbip : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hne : F ≠ ⊥) :
    1 ≤ leftActiveCount F ∧ 1 ≤ rightActiveCount F := by
  classical
  have hex : ∃ x y, F.Adj x y := by
    by_contra! h
    apply hne
    ext x y
    simpa using h x y
  rcases hex with ⟨x, y, hxy⟩
  have has : ∃ (w₁ : W₁) (w₂ : W₂), F.Adj (.inl w₁) (.inr w₂) := by
    rcases hbip.2 hxy with ⟨⟨w₁, h1⟩, ⟨w₂, h2⟩⟩ | ⟨⟨w₂, h2⟩, ⟨w₁, h1⟩⟩
    · exact ⟨w₁, w₂, h1 ▸ h2 ▸ hxy⟩
    · exact ⟨w₁, w₂, (h1 ▸ h2 ▸ hxy).symm⟩
  rcases has with ⟨w₁, w₂, hadj⟩
  rw [leftActiveCount_def, rightActiveCount_def]
  have h1 : 0 < F.degree (.inl w₁) := by
    rw [← F.card_neighborFinset_eq_degree, card_pos]
    exact ⟨.inr w₂, (F.mem_neighborFinset _ _).mpr hadj⟩
  have h2 : 0 < F.degree (.inr w₂) := by
    rw [← F.card_neighborFinset_eq_degree, card_pos]
    exact ⟨.inl w₁, (F.mem_neighborFinset _ _).mpr hadj.symm⟩
  exact ⟨card_pos.mpr ⟨w₁, mem_filter.mpr ⟨mem_univ _, h1⟩⟩,
    card_pos.mpr ⟨w₂, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩

private lemma common_neighbors_card_lt_rightActiveCount {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {m n : ℕ} (hm : Fintype.card W₁ ≤ m) (hn : Fintype.card W₂ ≤ n)
    {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj]
    (hfree : ¬ HasBipartiteOrderedCopy F G)
    {S : Finset (Fin m)} (hScard : #S = leftActiveCount F) :
    #(univ.filter fun v : Fin n ↦ ∀ u ∈ S, G.Adj (.inl u) (.inr v)) ≤ rightActiveCount F - 1 := by
  classical
  set A₁ : Finset W₁ := univ.filter fun w₁ : W₁ ↦ 0 < F.degree (.inl w₁)
  set A₂ : Finset W₂ := univ.filter fun w₂ : W₂ ↦ 0 < F.degree (.inr w₂)
  set T : Finset (Fin n) := univ.filter fun v : Fin n ↦ ∀ u ∈ S, G.Adj (.inl u) (.inr v)
  by_contra! hgt
  have ht_le : rightActiveCount F ≤ #T := by omega
  obtain ⟨T₀, hT₀sub, hT₀card⟩ := exists_subset_card_eq ht_le
  have hA₁ : #A₁ = leftActiveCount F := by simp [A₁, leftActiveCount_def]
  have hA₂ : #A₂ = rightActiveCount F := by simp [A₂, rightActiveCount_def]
  have hc₁ : #(univ \ A₁) ≤ #(univ \ S) := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_univ, card_univ, Fintype.card_fin, hA₁, hScard]
    omega
  have hc₂ : #(univ \ A₂) ≤ #(univ \ T₀) := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_univ, card_univ, Fintype.card_fin, hA₂, hT₀card]
    omega
  let e₁ : ↥A₁ ≃ ↥S := Fintype.equivOfCardEq (by simp [hA₁, hScard])
  let e₂ : ↥A₂ ≃ ↥T₀ := Fintype.equivOfCardEq (by simp [hA₂, hT₀card])
  have hc₁' : Fintype.card ↥(univ \ A₁) ≤ Fintype.card ↥(univ \ S) := by
    simpa only [Fintype.card_coe] using hc₁
  have hc₂' : Fintype.card ↥(univ \ A₂) ≤ Fintype.card ↥(univ \ T₀) := by
    simpa only [Fintype.card_coe] using hc₂
  obtain ⟨g₁⟩ := Function.Embedding.nonempty_of_card_le hc₁'
  obtain ⟨g₂⟩ := Function.Embedding.nonempty_of_card_le hc₂'
  let f₁Fun : W₁ → Fin m := fun w₁ ↦
    if hw : w₁ ∈ A₁ then (e₁ ⟨w₁, hw⟩).1 else (g₁ ⟨w₁, mem_sdiff.mpr ⟨mem_univ _, hw⟩⟩).1
  let f₂Fun : W₂ → Fin n := fun w₂ ↦
    if hw : w₂ ∈ A₂ then (e₂ ⟨w₂, hw⟩).1 else (g₂ ⟨w₂, mem_sdiff.mpr ⟨mem_univ _, hw⟩⟩).1
  have hf₁_inj : Function.Injective f₁Fun := by
    intro x y hxy
    by_cases hx : x ∈ A₁ <;> by_cases hy : y ∈ A₁
    · simp only [f₁Fun, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (e₁.injective (Subtype.ext hxy))
    · simp only [f₁Fun, hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm1 : (e₁ ⟨x, hx⟩).1 ∈ S := (e₁ ⟨x, hx⟩).2
      have hm2 : (g₁ ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1 ∉ S :=
        (mem_sdiff.mp (g₁ ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).2).2
      exact hm2 (hxy ▸ hm1)
    · simp only [f₁Fun, hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm1 : (e₁ ⟨y, hy⟩).1 ∈ S := (e₁ ⟨y, hy⟩).2
      have hm2 : (g₁ ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1 ∉ S :=
        (mem_sdiff.mp (g₁ ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).2).2
      exact hm2 (hxy.symm ▸ hm1)
    · simp only [f₁Fun, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (g₁.injective (Subtype.ext hxy))
  have hf₂_inj : Function.Injective f₂Fun := by
    intro x y hxy
    by_cases hx : x ∈ A₂ <;> by_cases hy : y ∈ A₂
    · simp only [f₂Fun, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (e₂.injective (Subtype.ext hxy))
    · simp only [f₂Fun, hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm1 : (e₂ ⟨x, hx⟩).1 ∈ T₀ := (e₂ ⟨x, hx⟩).2
      have hm2 : (g₂ ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1 ∉ T₀ :=
        (mem_sdiff.mp (g₂ ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).2).2
      exact hm2 (hxy ▸ hm1)
    · simp only [f₂Fun, hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm1 : (e₂ ⟨y, hy⟩).1 ∈ T₀ := (e₂ ⟨y, hy⟩).2
      have hm2 : (g₂ ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1 ∉ T₀ :=
        (mem_sdiff.mp (g₂ ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).2).2
      exact hm2 (hxy.symm ▸ hm1)
    · simp only [f₂Fun, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (g₂.injective (Subtype.ext hxy))
  apply hfree
  refine hasBipartiteOrderedCopy_iff.mpr ⟨⟨f₁Fun, hf₁_inj⟩, ⟨f₂Fun, hf₂_inj⟩, fun x y hadj ↦ ?_⟩
  have hmemA : ∀ (w₁ : W₁) (w₂ : W₂), F.Adj (.inl w₁) (.inr w₂) →
      G.Adj (.inl (f₁Fun w₁)) (.inr (f₂Fun w₂)) := by
    intro w₁ w₂ hw
    have hw₁ : w₁ ∈ A₁ := mem_filter.mpr ⟨mem_univ _, by
      rw [← F.card_neighborFinset_eq_degree, card_pos]
      exact ⟨.inr w₂, (F.mem_neighborFinset _ _).mpr hw⟩⟩
    have hw₂ : w₂ ∈ A₂ := mem_filter.mpr ⟨mem_univ _, by
      rw [← F.card_neighborFinset_eq_degree, card_pos]
      exact ⟨.inl w₁, (F.mem_neighborFinset _ _).mpr hw.symm⟩⟩
    have h1 : f₁Fun w₁ ∈ S := by simp only [f₁Fun, hw₁, ↓reduceDIte]; exact (e₁ ⟨w₁, hw₁⟩).2
    have h2 : f₂Fun w₂ ∈ T₀ := by simp only [f₂Fun, hw₂, ↓reduceDIte]; exact (e₂ ⟨w₂, hw₂⟩).2
    exact (mem_filter.mp (hT₀sub h2)).2 (f₁Fun w₁) h1
  rcases x with w₁ | w₂ <;> rcases y with w₁' | w₂'
  · exact False.elim (not_adj_inl_inl_of_isBipartiteWith hbipF w₁ w₁' hadj)
  · exact hmemA w₁ w₂' hadj
  · exact (hmemA w₁' w₂ hadj.symm).symm
  · exact False.elim (not_adj_inr_inr_of_isBipartiteWith hbipF w₂ w₂' hadj)

private lemma ordered_kst_sum_degree_le {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hne : F ≠ ⊥)
    {m n : ℕ} (hm : Fintype.card W₁ ≤ m) (hn : Fintype.card W₂ ≤ n)
    {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj]
    (hbipG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hfree : ¬ HasBipartiteOrderedCopy F G) (U : Finset (Fin m)) :
    let s := leftActiveCount F
    let t := rightActiveCount F
    (∑ u ∈ U, G.degree (.inl u) : ℝ) ≤
      ((s - 1 : ℕ) : ℝ) * (n : ℝ) +
        ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#U : ℝ) *
          (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
  classical
  intro s t
  obtain ⟨hs1, ht1⟩ := leftActiveCount_pos_of_ne_bot hbipF hne
  by_cases hn0 : n = 0
  · subst hn0
    have hdeg0 : ∀ u ∈ U, G.degree (.inl u) = 0 := fun u _ ↦ by
      have := degree_inl_le_card hbipG u; simpa using this
    have hsum0 : (∑ u ∈ U, G.degree (.inl u) : ℝ) = 0 := by
      exact_mod_cast sum_eq_zero fun u hu ↦ hdeg0 u hu
    rw [hsum0, Nat.cast_zero, mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg le_rfl _)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    by_cases hU0 : #U = 0
    · rw [card_eq_zero.mp hU0, sum_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul]
      positivity
    · let E : ℝ := (∑ u ∈ U, G.degree (.inl u) : ℝ)
      by_cases hsmall : E ≤ ((s - 1 : ℕ) : ℝ) * (n : ℝ)
      · have : 0 ≤ ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#U : ℝ) *
            (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by positivity
        linarith
      · push Not at hsmall
        let X : ℝ := (E - ((s - 1 : ℕ) : ℝ) * (n : ℝ)) / (n : ℝ)
        have hX0 : 0 ≤ X := div_nonneg (by linarith) hn_pos.le
        let g : Fin n → ℝ := fun v ↦
          (((#(U.filter fun u ↦ G.Adj (.inl u) (.inr v)) - (s - 1) : ℕ)) : ℝ)
        have hsum_deg :
            (∑ v : Fin n, #(U.filter fun u ↦ G.Adj (.inl u) (.inr v)) : ℝ) = E := by
          have h1 : ∀ u : Fin m,
              G.degree (.inl u) = #(univ.filter fun v : Fin n ↦ G.Adj (.inl u) (.inr v)) :=
            degree_inl_eq_card_filter_inr hbipG
          dsimp only [E]
          norm_cast
          simp_rw [h1, card_eq_sum_ones, sum_filter]
          exact sum_comm
        have hdeg_le : ∀ v : Fin n,
            (#(U.filter fun u ↦ G.Adj (.inl u) (.inr v)) : ℝ) ≤
              g v + ((s - 1 : ℕ) : ℝ) := fun v ↦ by
          dsimp only [g]; exact_mod_cast (by omega :
            #(U.filter fun u ↦ G.Adj (.inl u) (.inr v)) ≤
              (#(U.filter fun u ↦ G.Adj (.inl u) (.inr v)) - (s - 1)) + (s - 1))
        have hX_le_mean : X ≤ ∑ v : Fin n, (n : ℝ)⁻¹ * g v := by
          have hle : E ≤ (∑ v : Fin n, g v) + (n : ℝ) * ((s - 1 : ℕ) : ℝ) := by
            rw [← hsum_deg]
            calc ∑ v : Fin n, (#(U.filter fun u ↦ G.Adj (.inl u) (.inr v)) : ℝ)
                ≤ ∑ v : Fin n, (g v + ((s - 1 : ℕ) : ℝ)) := sum_le_sum fun v _ ↦ hdeg_le v
              _ = (∑ v : Fin n, g v) + (n : ℝ) * ((s - 1 : ℕ) : ℝ) := by
                  rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul]
          have hmul : (n : ℝ) * X ≤ ∑ v : Fin n, g v := by
            have : (n : ℝ) * X = E - ((s - 1 : ℕ) : ℝ) * (n : ℝ) := mul_div_cancel₀ _ hn_ne
            linarith
          rw [← mul_sum]
          calc X = (n : ℝ)⁻¹ * ((n : ℝ) * X) := by field_simp
            _ ≤ (n : ℝ)⁻¹ * ∑ v : Fin n, g v := mul_le_mul_of_nonneg_left hmul (by positivity)
        have hjensen : (∑ v : Fin n, (n : ℝ)⁻¹ * g v) ^ s ≤
            ∑ v : Fin n, (n : ℝ)⁻¹ * (g v) ^ s :=
          Real.pow_arith_mean_le_arith_mean_pow univ (fun _ ↦ (n : ℝ)⁻¹) g
            (fun _ _ ↦ by positivity)
            (by rw [sum_const, card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_ne])
            (fun _ _ ↦ Nat.cast_nonneg _) s
        have hnXs : (n : ℝ) * X ^ s ≤ ∑ v : Fin n, (g v) ^ s := by
          have hpow := (pow_le_pow_left₀ hX0 hX_le_mean s).trans hjensen
          rw [← mul_sum] at hpow
          calc (n : ℝ) * X ^ s ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ v : Fin n, (g v) ^ s) :=
              mul_le_mul_of_nonneg_left hpow hn_pos.le
            _ = ∑ v : Fin n, (g v) ^ s := by field_simp
        have hcount :
            ∑ v : Fin n, (#(U.filter fun u ↦ G.Adj (.inl u) (.inr v))).choose s =
              ∑ S ∈ U.powersetCard s,
                #(univ.filter fun v : Fin n ↦ ∀ u ∈ S, G.Adj (.inl u) (.inr v)) := by
          have hrhs :
              ∑ S ∈ U.powersetCard s,
                  #(univ.filter fun v : Fin n ↦ ∀ u ∈ S, G.Adj (.inl u) (.inr v)) =
                ∑ v : Fin n, #((U.powersetCard s).filter
                  fun S ↦ ∀ u ∈ S, G.Adj (.inl u) (.inr v)) := by
            simp_rw [card_filter]; exact sum_comm
          rw [hrhs]
          refine sum_congr rfl fun v _ ↦ ?_
          have hfilt : (U.powersetCard s).filter (fun S ↦ ∀ u ∈ S, G.Adj (.inl u) (.inr v)) =
              (U.filter fun u ↦ G.Adj (.inl u) (.inr v)).powersetCard s := by
            ext S
            simp only [mem_filter, mem_powersetCard]
            exact ⟨fun ⟨⟨hSU, hSc⟩, hA⟩ ↦ ⟨fun u hu ↦ mem_filter.mpr ⟨hSU hu, hA u hu⟩, hSc⟩,
              fun ⟨hSA, hSc⟩ ↦
                ⟨⟨fun u hu ↦ (mem_filter.mp (hSA hu)).1, hSc⟩,
                  fun u hu ↦ (mem_filter.mp (hSA hu)).2⟩⟩
          rw [hfilt, card_powersetCard]
        have hstar : ∑ v : Fin n, (g v) ^ s ≤ ((t - 1 : ℕ) : ℝ) * (#U : ℝ) ^ s := by
          have hpow_ch : ∀ d : ℕ, (d - (s - 1)) ^ s ≤ s.factorial * d.choose s := fun d ↦ by
            rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
            calc (d - (s - 1)) ^ s = ∏ _i ∈ range s, (d - (s - 1)) := by simp
              _ ≤ ∏ i ∈ range s, (d - i) := prod_le_prod fun i hi ↦ by
                  have := mem_range.mp hi; omega
          have hchoose : ∑ v : Fin n,
              ((#(U.filter fun u ↦ G.Adj (.inl u) (.inr v))).choose s : ℝ) ≤
                ((t - 1 : ℕ) : ℝ) * ((#U).choose s : ℝ) := by
            have hnat : ∑ v : Fin n,
                (#(U.filter fun u ↦ G.Adj (.inl u) (.inr v))).choose s ≤
                  (t - 1) * (#U).choose s := by
              rw [hcount]
              calc ∑ S ∈ U.powersetCard s,
                    #(univ.filter fun v : Fin n ↦ ∀ u ∈ S, G.Adj (.inl u) (.inr v))
                  ≤ ∑ _S ∈ U.powersetCard s, (t - 1) := sum_le_sum fun S hS ↦
                    common_neighbors_card_lt_rightActiveCount hbipF hm hn hfree
                      (mem_powersetCard.mp hS).2
                _ = (t - 1) * (#U).choose s := by
                    rw [sum_const, card_powersetCard, smul_eq_mul, mul_comm]
            exact_mod_cast hnat
          have hdesc : (s.factorial : ℝ) * ((#U).choose s : ℝ) ≤ (#U : ℝ) ^ s := by
            have : s.factorial * (#U).choose s ≤ (#U) ^ s := by
              rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
            exact_mod_cast this
          calc ∑ v : Fin n, (g v) ^ s
              ≤ ∑ v : Fin n, (s.factorial : ℝ) *
                  ((#(U.filter fun u ↦ G.Adj (.inl u) (.inr v))).choose s : ℝ) :=
                sum_le_sum fun v _ ↦ by
                  dsimp only [g]
                  exact_mod_cast hpow_ch #(U.filter fun u ↦ G.Adj (.inl u) (.inr v))
            _ = (s.factorial : ℝ) *
                  ∑ v : Fin n, ((#(U.filter fun u ↦ G.Adj (.inl u) (.inr v))).choose s : ℝ) :=
                (mul_sum ..).symm
            _ ≤ (s.factorial : ℝ) * (((t - 1 : ℕ) : ℝ) * ((#U).choose s : ℝ)) :=
                mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)
            _ = ((t - 1 : ℕ) : ℝ) * ((s.factorial : ℝ) * ((#U).choose s : ℝ)) := by ring
            _ ≤ ((t - 1 : ℕ) : ℝ) * (#U : ℝ) ^ s :=
                mul_le_mul_of_nonneg_left hdesc (Nat.cast_nonneg _)
        have hXs : X ^ s ≤ ((t - 1 : ℕ) : ℝ) * (#U : ℝ) ^ s * (n : ℝ)⁻¹ := by
          have h1 := hnXs.trans hstar
          calc X ^ s = (n : ℝ)⁻¹ * ((n : ℝ) * X ^ s) := by field_simp
            _ ≤ (n : ℝ)⁻¹ * (((t - 1 : ℕ) : ℝ) * (#U : ℝ) ^ s) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((t - 1 : ℕ) : ℝ) * (#U : ℝ) ^ s * (n : ℝ)⁻¹ := by ring
        have hroot := Real.rpow_le_rpow (pow_nonneg hX0 s) hXs (by positivity : 0 ≤ 1 / (s : ℝ))
        rw [← Real.rpow_natCast X s, ← Real.rpow_mul hX0, mul_one_div_cancel hs_pos.ne',
          Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) s),
          ← Real.rpow_natCast (#U : ℝ) s, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_one_div_cancel hs_pos.ne', Real.rpow_one,
          Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le] at hroot
        have hmul : (n : ℝ) * X ≤ ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#U : ℝ) *
            (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
          have hnp : (n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / (s : ℝ))) =
              (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
          calc (n : ℝ) * X
              ≤ (n : ℝ) * (((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#U : ℝ) *
                  (n : ℝ) ^ (-((1 : ℝ) / (s : ℝ)))) := mul_le_mul_of_nonneg_left hroot hn_pos.le
            _ = ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#U : ℝ) *
                  ((n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / (s : ℝ)))) := by ring
            _ = ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#U : ℝ) *
                  (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by rw [hnp]
        have hEX : (n : ℝ) * X = E - ((s - 1 : ℕ) : ℝ) * (n : ℝ) := mul_div_cancel₀ _ hn_ne
        linarith

private lemma bipartiteZarankiewiczLeft_ge {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {m n : ℕ} (hm : leftActiveCount F - 1 ≤ m) {p : ℝ} (hp : 0 < p) :
    ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p ≤ bipartiteZarankiewiczLeft m n F p := by
  classical
  by_cases hs0 : leftActiveCount F = 0
  · rw [hs0, Nat.zero_sub, Nat.cast_zero, zero_mul]
    rw [bipartiteZarankiewiczLeft_def]
    refine Real.sSup_nonneg ?_
    rintro _ ⟨G, -, rfl⟩
    classical
    dsimp only
    rw [bipartiteLeftNorm_def]
    exact sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
  have hs1 : 1 ≤ leftActiveCount F := Nat.pos_of_ne_zero hs0
  let s₀ := leftActiveCount F - 1
  let G : SimpleGraph (Fin m ⊕ Fin n) :=
    { Adj := fun x y ↦
        match x, y with
        | .inl u, .inr _ => u.val < s₀
        | .inr _, .inl u => u.val < s₀
        | _, _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ }
  have hbipG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.mpr ?_, fun {x y} hadj ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
    · cases x <;> cases y <;> simp only [G] at hadj
      · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hfree : ¬ HasBipartiteOrderedCopy F G := by
    intro hord
    rcases hasBipartiteOrderedCopy_iff.mp hord with ⟨f₁, _, hadj⟩
    let A₁ : Finset W₁ := univ.filter fun w₁ ↦ 0 < F.degree (.inl w₁)
    have hcardA₁ : #A₁ = leftActiveCount F := by simp [A₁, leftActiveCount_def]
    let img := A₁.image (fun w₁ ↦ f₁ w₁)
    have hcard_img : #img = leftActiveCount F := by
      rw [card_image_of_injective _ f₁.injective, hcardA₁]
    have hsub : ∀ u ∈ img, u.val < s₀ := by
      intro u hu
      rcases mem_image.mp hu with ⟨w₁, hw₁, rfl⟩
      have hpos := (mem_filter.mp hw₁).2
      rw [← F.card_neighborFinset_eq_degree, card_pos] at hpos
      rcases hpos with ⟨y, hy⟩
      have hy_adj : F.Adj (.inl w₁) y := (F.mem_neighborFinset _ _).mp hy
      rcases y with w₁' | w₂
      · exact False.elim (not_adj_inl_inl_of_isBipartiteWith hbipF w₁ w₁' hy_adj)
      · exact hadj (.inl w₁) (.inr w₂) hy_adj
    have himg_sub : img ⊆ univ.filter (fun u : Fin m ↦ u.val < s₀) := fun u hu ↦
      mem_filter.mpr ⟨mem_univ u, hsub u hu⟩
    have hle_s₀ : leftActiveCount F ≤ s₀ := by
      have h1 : #img ≤ #(univ.filter fun u : Fin m ↦ u.val < s₀) := card_le_card himg_sub
      have h2 : #(univ.filter fun u : Fin m ↦ u.val < s₀) ≤ s₀ := by
        calc #(univ.filter fun u : Fin m ↦ u.val < s₀)
            ≤ #(range s₀) := card_le_card_of_injOn Fin.val
              (fun u hu ↦ by simp [(mem_filter.mp hu).2])
              (fun _ _ _ _ h ↦ Fin.ext h)
          _ = s₀ := card_range s₀
      omega
    omega
  have hnorm : bipartiteLeftNorm G p = (s₀ : ℝ) * (n : ℝ) ^ p := by
    rw [bipartiteLeftNorm_def]
    have hdeg : ∀ u : Fin m, G.degree (.inl u) = if u.val < s₀ then n else 0 := fun u ↦ by
      rw [degree_inl_eq_card_filter_inr hbipG u]
      split_ifs with hlt <;> simp [G, hlt]
    have hsum : ∑ u : Fin m, (G.degree (.inl u) : ℝ) ^ p =
        ∑ u ∈ univ.filter (fun u : Fin m ↦ u.val < s₀), (n : ℝ) ^ p := by
      rw [← sum_filter_add_sum_filter_not univ (fun u : Fin m ↦ u.val < s₀)]
      have h1 : ∑ u ∈ univ.filter (fun u : Fin m ↦ u.val < s₀), (G.degree (.inl u) : ℝ) ^ p =
          ∑ _u ∈ univ.filter (fun u : Fin m ↦ u.val < s₀), (n : ℝ) ^ p :=
        sum_congr rfl fun u hu ↦ by
          rw [hdeg u]; simp only [(mem_filter.mp hu).2, ↓reduceIte]
      have h2 : ∑ u ∈ univ.filter (fun u : Fin m ↦ ¬ u.val < s₀),
          (G.degree (.inl u) : ℝ) ^ p = 0 := sum_eq_zero fun u hu ↦ by
        rw [hdeg u]; simp only [(mem_filter.mp hu).2, ↓reduceIte, Nat.cast_zero,
          Real.zero_rpow hp.ne']
      rw [h1, h2, add_zero]
    have hcard_lt : #(univ.filter fun u : Fin m ↦ u.val < s₀) = s₀ := by
      refine (card_bij (fun u hu ↦ (⟨u.val, (mem_filter.mp hu).2⟩ : Fin s₀))
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        fun j _ ↦ ⟨⟨j.val, j.isLt.trans_le hm⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩).trans
        (card_fin s₀)
    rw [hsum, sum_const, hcard_lt, nsmul_eq_mul]
  exact hnorm ▸ bipartiteLeftNorm_le_bipartiteZarankiewiczLeft hbipG hfree p

private lemma bipartiteZarankiewiczRight_ge {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {m n : ℕ} (hn : rightActiveCount F - 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ((rightActiveCount F - 1 : ℕ) : ℝ) * (m : ℝ) ^ p ≤ bipartiteZarankiewiczRight m n F p := by
  rw [bipartiteZarankiewiczRight_eq_left_swap, rightActiveCount_eq_leftActiveCount_swap]
  exact bipartiteZarankiewiczLeft_ge (isBipartiteWith_swapBipartite hbipF)
    (by rwa [← rightActiveCount_eq_leftActiveCount_swap]) hp

private lemma mul_rpow_log2_le_sep {a b p C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < p)
    (hC : 0 ≤ C) :
    ∃ h : ℕ → ℝ, (∀ k : ℕ, 0 ≤ h k) ∧
      (h =o[Filter.atTop] fun k : ℕ ↦ (k : ℝ) ^ p) ∧
      ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
        C * ((m : ℝ) ^ a * (n : ℝ) ^ b * log2 (n : ℝ)) ≤ h n + h m := by
  let h : ℕ → ℝ := fun k ↦ if 2 ≤ k then C * (k : ℝ) ^ (a + b) * log2 (k : ℝ) else 0
  have hh_nn : ∀ k : ℕ, 0 ≤ h k := fun k ↦ by
    dsimp only [h]
    split_ifs with hk
    · have : 0 ≤ log2 (k : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      positivity
    · rfl
  have hp_pos : 0 < p := by linarith
  have hh_o : h =o[Filter.atTop] fun k : ℕ ↦ (k : ℝ) ^ p := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    by_cases hC0 : C = 0
    · filter_upwards with k
      have hk0 : h k = 0 := by dsimp only [h]; split_ifs <;> simp [hC0]
      rw [hk0, norm_zero]
      exact mul_nonneg hc.le (norm_nonneg _)
    · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      let γ : ℝ := p - (a + b)
      have hγ : 0 < γ := sub_pos.mpr hab
      have htend0 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ γ) Filter.atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
      have htend : Filter.Tendsto (fun x : ℝ ↦ C * log2 x / x ^ γ) Filter.atTop (nhds 0) := by
        have heq : (fun x : ℝ ↦ C * log2 x / x ^ γ) =
            fun x : ℝ ↦ (C / Real.log 2) * (Real.log x / x ^ γ) := by
          ext x; rw [log2_def, Real.logb]; ring
        rw [heq]
        simpa using htend0.const_mul (C / Real.log 2)
      obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp htend c hc
      filter_upwards [eventually_ge_atTop (max 2 ⌈R₀⌉₊)] with k hk
      have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
      have hkR : R₀ ≤ (k : ℝ) :=
        (Nat.le_ceil R₀).trans (by exact_mod_cast (le_max_right _ _).trans hk)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hdist := hR₀ (k : ℝ) hkR
      have hlogk : 0 ≤ log2 (k : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have hC_log : C * log2 (k : ℝ) ≤ c * (k : ℝ) ^ γ :=
        ((div_lt_iff₀ (Real.rpow_pos_of_pos hk_pos γ)).mp hdist).le
      have hh_eq : h k = (C * log2 (k : ℝ)) * (k : ℝ) ^ (a + b) := by
        dsimp only [h]; simp only [hk2, ↓reduceIte]; ring
      rw [Real.norm_of_nonneg (hh_nn k), Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le p),
        hh_eq]
      calc (C * log2 (k : ℝ)) * (k : ℝ) ^ (a + b)
          ≤ (c * (k : ℝ) ^ γ) * (k : ℝ) ^ (a + b) :=
            mul_le_mul_of_nonneg_right hC_log (by positivity)
        _ = c * (k : ℝ) ^ p := by
            rw [mul_assoc, ← Real.rpow_add hk_pos γ (a + b)]
            congr 2; dsimp only [γ]; ring
  refine ⟨h, hh_nn, hh_o, fun m n hm hn ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n : 0 ≤ log2 (n : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rcases le_total m n with hmn | hnm
  · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have h1 : (m : ℝ) ^ a * (n : ℝ) ^ b * log2 (n : ℝ) ≤ (n : ℝ) ^ (a + b) * log2 (n : ℝ) := by
      have ha_le : (m : ℝ) ^ a ≤ (n : ℝ) ^ a := Real.rpow_le_rpow hm_pos.le hmn' ha
      rw [Real.rpow_add hn_pos a b]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le (by positivity)) hlog_n
    have hn_eq : h n = C * (n : ℝ) ^ (a + b) * log2 (n : ℝ) := by
      dsimp only [h]; simp only [hn, ↓reduceIte]
    linarith [mul_le_mul_of_nonneg_left h1 hC, hh_nn m]
  · have hm2 : 2 ≤ m := hn.trans hnm
    have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    have hlog_m : 0 ≤ log2 (m : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have h1 : (m : ℝ) ^ a * (n : ℝ) ^ b * log2 (n : ℝ) ≤ (m : ℝ) ^ (a + b) * log2 (m : ℝ) := by
      have hb_le : (n : ℝ) ^ b ≤ (m : ℝ) ^ b := Real.rpow_le_rpow hn_pos.le hnm' hb
      have hlog_le : log2 (n : ℝ) ≤ log2 (m : ℝ) := log2_mono hn_pos hnm'
      rw [Real.rpow_add hm_pos a b]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb_le (by positivity)) hlog_le hlog_n
        (by positivity)
    have hm_eq : h m = C * (m : ℝ) ^ (a + b) * log2 (m : ℝ) := by
      dsimp only [h]; simp only [hm2, ↓reduceIte]
    linarith [mul_le_mul_of_nonneg_left h1 hC, hh_nn n]

private lemma rpow_sub_one_mul_rpow_eq_one_add {x δ : ℝ} (hx : 0 < x) :
    x / x ^ (1 - δ) = x ^ δ := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_sub hx]
  congr 1; ring

private lemma card_heavyLeft_le_of_upper_bound {W₁ W₂ : Type*} {F : SimpleGraph (W₁ ⊕ W₂)}
    {α β C₀ δ : ℝ} (hα1 : α < 1) (hC₀ : 0 < C₀) (hδ_pos : 0 < δ) (hαδβ_lt1 : α * δ + β < 1)
    (hZ : HasZarankiewiczUpperBound F α β C₀) {m n : ℕ} (hn1 : 1 ≤ n)
    (h2C0_le : 2 * C₀ ≤ (n : ℝ) ^ (1 - δ))
    {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj]
    (hbipG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hfree : ¬ HasBipartiteOrderedCopy F G)
    {U₁ : Finset (Fin m)} (hU₁_mem : ∀ u ∈ U₁, (n : ℝ) ^ (1 - δ) ≤ (G.degree (.inl u) : ℝ)) :
    (#U₁ : ℝ) ≤ max (4 * C₀) ((4 * C₀) ^ (1 / (1 - α))) * (n : ℝ) ^ δ := by
  rcases U₁.eq_empty_or_nonempty with hU₁_e | hU₁_ne
  · rw [hU₁_e, card_empty, Nat.cast_zero]; positivity
  have hu_pos : (0 : ℝ) < (#U₁ : ℝ) := Nat.cast_pos.mpr hU₁_ne.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hdeg_low : (#U₁ : ℝ) * (n : ℝ) ^ (1 - δ) ≤ ∑ u ∈ U₁, (G.degree (.inl u) : ℝ) := by
    calc (#U₁ : ℝ) * (n : ℝ) ^ (1 - δ)
        = ∑ _u ∈ U₁, (n : ℝ) ^ (1 - δ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U₁, (G.degree (.inl u) : ℝ) := sum_le_sum hU₁_mem
  have hZ_U₁ := sum_degree_inl_le_of_upper_bound hZ hn1 hbipG hfree hU₁_ne
  have hhalf_U₁ : (1 / 2 : ℝ) * (#U₁ : ℝ) * (n : ℝ) ^ (1 - δ) ≤
      C₀ * ((#U₁ : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ)) := by
    have h1 := hdeg_low.trans hZ_U₁
    have hCu : C₀ * (#U₁ : ℝ) ≤ (1 / 2 : ℝ) * (#U₁ : ℝ) * (n : ℝ) ^ (1 - δ) := by
      calc C₀ * (#U₁ : ℝ)
          = (1 / 2 : ℝ) * (#U₁ : ℝ) * (2 * C₀) := by ring
        _ ≤ (1 / 2 : ℝ) * (#U₁ : ℝ) * (n : ℝ) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_left h2C0_le (by positivity)
    linarith
  rcases le_total ((#U₁ : ℝ) ^ α * (n : ℝ) ^ β) (n : ℝ) with hle | hle
  · have hC_le : C₀ * ((#U₁ : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ)) ≤ C₀ * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    have h1 : (#U₁ : ℝ) * (n : ℝ) ^ (1 - δ) ≤ 4 * C₀ * (n : ℝ) := by linarith
    have hdiv : (#U₁ : ℝ) ≤ (4 * C₀ * (n : ℝ)) / (n : ℝ) ^ (1 - δ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr h1
    have h2 : (#U₁ : ℝ) ≤ 4 * C₀ * (n : ℝ) ^ δ :=
      hdiv.trans_eq (by rw [mul_div_assoc, rpow_sub_one_mul_rpow_eq_one_add hn_pos])
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hC_le : C₀ * ((#U₁ : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ)) ≤
        C₀ * (2 * ((#U₁ : ℝ) ^ α * (n : ℝ) ^ β)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    have h1 : (#U₁ : ℝ) * (n : ℝ) ^ (1 - δ) ≤ 4 * C₀ * ((#U₁ : ℝ) ^ α * (n : ℝ) ^ β) := by
      linarith
    have h1a_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hdiv : (#U₁ : ℝ) ^ (1 - α) ≤ 4 * C₀ * (n : ℝ) ^ (β - 1 + δ) := by
      have hu1a : (#U₁ : ℝ) / (#U₁ : ℝ) ^ α = (#U₁ : ℝ) ^ (1 - α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (#U₁ : ℝ)]
        exact (Real.rpow_sub hu_pos 1 α).symm
      have hnb : (n : ℝ) ^ β / (n : ℝ) ^ (1 - δ) = (n : ℝ) ^ (β - 1 + δ) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      rw [← hu1a, ← hnb, ← mul_div_assoc,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hn_pos _)]
      linarith [show 4 * C₀ * ((#U₁ : ℝ) ^ α * (n : ℝ) ^ β) =
        4 * C₀ * (n : ℝ) ^ β * (#U₁ : ℝ) ^ α by ring]
    have hnb_le : (n : ℝ) ^ (β - 1 + δ) ≤ (n : ℝ) ^ ((1 - α) * δ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hstep : (#U₁ : ℝ) ^ (1 - α) ≤ 4 * C₀ * (n : ℝ) ^ ((1 - α) * δ) :=
      hdiv.trans (mul_le_mul_of_nonneg_left hnb_le (by positivity))
    have hpow := Real.rpow_le_rpow (by positivity) hstep (by positivity : 0 ≤ 1 / (1 - α))
    rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel h1a_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
      show (1 - α) * δ * (1 / (1 - α)) = δ by field_simp [h1a_pos.ne']] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma sum_rpow_heavyLeft_le {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hne : F ≠ ⊥)
    {α β C₀ δ p : ℝ} (hα1 : α < 1) (hC₀ : 0 < C₀) (hδ_pos : 0 < δ)
    (hαδβ_lt1 : α * δ + β < 1)
    (hδ_le_s : δ ≤ 1 / (4 * (leftActiveCount F : ℝ))) (hp1 : 1 < p)
    (hZ : HasZarankiewiczUpperBound F α β C₀) {m n : ℕ}
    (hm_W : Fintype.card W₁ ≤ m) (hn_W : Fintype.card W₂ ≤ n) (hn_1 : 1 ≤ n)
    (h2C0_le : 2 * C₀ ≤ (n : ℝ) ^ (1 - δ))
    {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj]
    (hbipG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hfree : ¬ HasBipartiteOrderedCopy F G)
    {U₁ : Finset (Fin m)} (hU₁_mem : ∀ u ∈ U₁, (n : ℝ) ^ (1 - δ) ≤ (G.degree (.inl u) : ℝ)) :
    ∑ u ∈ U₁, (G.degree (.inl u) : ℝ) ^ p ≤
      ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p +
        (((rightActiveCount F - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (leftActiveCount F : ℝ)) *
          max (4 * C₀) ((4 * C₀) ^ (1 / (1 - α)))) *
          (n : ℝ) ^ (p - 3 / (4 * (leftActiveCount F : ℝ))) := by
  obtain ⟨hs1, _⟩ := leftActiveCount_pos_of_ne_bot hbipF hne
  let s := leftActiveCount F
  let t := rightActiveCount F
  let K₁ : ℝ := max (4 * C₀) ((4 * C₀) ^ (1 / (1 - α)))
  let K₂ : ℝ := ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * K₁
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_1
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp_sub1 : 0 ≤ p - 1 := sub_nonneg.mpr hp1.le
  have hU₁_card : (#U₁ : ℝ) ≤ K₁ * (n : ℝ) ^ δ :=
    card_heavyLeft_le_of_upper_bound hα1 hC₀ hδ_pos hαδβ_lt1 hZ hn_1 h2C0_le hbipG
      hfree hU₁_mem
  have hsum_deg_pow : ∑ u ∈ U₁, (G.degree (.inl u) : ℝ) ^ p ≤
      (n : ℝ) ^ (p - 1) * ∑ u ∈ U₁, (G.degree (.inl u) : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    have hd_le_n : (G.degree (.inl u) : ℝ) ≤ (n : ℝ) := by
      simpa using (Nat.cast_le.mpr (degree_inl_le_card hbipG u) : (G.degree (.inl u) : ℝ) ≤ _)
    rcases eq_or_lt_of_le (Nat.cast_nonneg (G.degree (.inl u)) : (0 : ℝ) ≤ _) with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow hp_pos.ne', mul_zero]
    · calc (G.degree (.inl u) : ℝ) ^ p
          = (G.degree (.inl u) : ℝ) ^ (p - 1) * (G.degree (.inl u) : ℝ) := by
            conv_rhs => arg 2; rw [← Real.rpow_one (G.degree (.inl u) : ℝ)]
            rw [← Real.rpow_add hd_pos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (p - 1) * (G.degree (.inl u) : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_le_n hp_sub1) hd_pos.le
  have hkst := ordered_kst_sum_degree_le hbipF hne hm_W hn_W hbipG hfree U₁
  dsimp only at hkst
  have hkst' : ∑ u ∈ U₁, (G.degree (.inl u) : ℝ) ≤
      ((s - 1 : ℕ) : ℝ) * (n : ℝ) + K₂ * (n : ℝ) ^ (1 + δ - 1 / (s : ℝ)) := by
    refine hkst.trans ?_
    have hmul : ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#U₁ : ℝ) *
        (n : ℝ) ^ (1 - 1 / (s : ℝ)) ≤ K₂ * (n : ℝ) ^ (1 + δ - 1 / (s : ℝ)) := by
      calc ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#U₁ : ℝ) *
            (n : ℝ) ^ (1 - 1 / (s : ℝ))
          ≤ ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (K₁ * (n : ℝ) ^ δ) *
              (n : ℝ) ^ (1 - 1 / (s : ℝ)) := by gcongr
        _ = K₂ * ((n : ℝ) ^ δ * (n : ℝ) ^ (1 - 1 / (s : ℝ))) := by dsimp only [K₂]; ring
        _ = K₂ * (n : ℝ) ^ (1 + δ - 1 / (s : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
    linarith
  have hnp1 : (n : ℝ) ^ (p - 1) * (n : ℝ) = (n : ℝ) ^ p := by
    conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hnp2 : (n : ℝ) ^ (p - 1) * (n : ℝ) ^ (1 + δ - 1 / (s : ℝ)) ≤
      (n : ℝ) ^ (p - 3 / (4 * (s : ℝ))) := by
    rw [← Real.rpow_add hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn_1) ?_
    have heq : 1 / (4 * (s : ℝ)) - 1 / (s : ℝ) = -(3 / (4 * (s : ℝ))) := by
      field_simp [hs_pos.ne']; ring
    have hgoal : p - 1 + (1 + δ - 1 / (s : ℝ)) ≤ p + -(3 / (4 * (s : ℝ))) := by linarith
    rwa [← sub_eq_add_neg] at hgoal
  calc ∑ u ∈ U₁, (G.degree (.inl u) : ℝ) ^ p
      ≤ (n : ℝ) ^ (p - 1) * ∑ u ∈ U₁, (G.degree (.inl u) : ℝ) := hsum_deg_pow
    _ ≤ (n : ℝ) ^ (p - 1) *
          (((s - 1 : ℕ) : ℝ) * (n : ℝ) + K₂ * (n : ℝ) ^ (1 + δ - 1 / (s : ℝ))) :=
        mul_le_mul_of_nonneg_left hkst' (by positivity)
    _ = ((s - 1 : ℕ) : ℝ) * ((n : ℝ) ^ (p - 1) * (n : ℝ)) +
          K₂ * ((n : ℝ) ^ (p - 1) * (n : ℝ) ^ (1 + δ - 1 / (s : ℝ))) := by ring
    _ ≤ ((s - 1 : ℕ) : ℝ) * (n : ℝ) ^ p + K₂ * (n : ℝ) ^ (p - 3 / (4 * (s : ℝ))) := by
        rw [hnp1]; gcongr

private lemma sum_rpow_lightLeft_le {W₁ W₂ : Type*} {F : SimpleGraph (W₁ ⊕ W₂)}
    {α β C₀ δ q p : ℝ} (hβ1 : β < 1) (hC₀ : 0 < C₀) (hq1 : 1 ≤ q) (hqp : q < p)
    (hZ : HasZarankiewiczUpperBound F α β C₀) {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj]
    (hbipG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hfree : ¬ HasBipartiteOrderedCopy F G)
    {U₂ : Finset (Fin m)} (hU₂_mem : ∀ u ∈ U₂, (G.degree (.inl u) : ℝ) < (n : ℝ) ^ (1 - δ)) :
    let C_q := 2 * (12 * C₀) ^ q
    ∑ u ∈ U₂, (G.degree (.inl u) : ℝ) ^ p ≤
      C_q * ((m : ℝ) ^ (1 - q * (1 - α)) * (n : ℝ) ^ (q * β + (p - q) * (1 - δ)) *
        log2 (n : ℝ)) +
      C_q * ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((p - q) * (1 - δ)) * log2 (n : ℝ)) +
      C_q * ((m : ℝ) ^ (0 : ℝ) * (n : ℝ) ^ (q + (p - q) * (1 - δ)) * log2 (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hp_pos : 0 < p := hq_pos.trans hqp
  have hqp_nn : 0 ≤ p - q := sub_nonneg.mpr hqp.le
  let G₂ : SimpleGraph (Fin m ⊕ Fin n) :=
    { Adj := fun x y ↦
        match x, y with
        | .inl u, .inr v => u ∈ U₂ ∧ G.Adj (.inl u) (.inr v)
        | .inr v, .inl u => u ∈ U₂ ∧ G.Adj (.inl u) (.inr v)
        | _, _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ }
  have hbipG₂ : G₂.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.mpr ?_, fun {x y} hadj ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
    · cases x <;> cases y <;> simp only [G₂] at hadj
      · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hfree₂ : ¬ HasBipartiteOrderedCopy F G₂ := by
    intro hord
    rcases hasBipartiteOrderedCopy_iff.mp hord with ⟨f₁, f₂, hadj⟩
    refine hfree (hasBipartiteOrderedCopy_iff.mpr ⟨f₁, f₂, fun x y hxy ↦ ?_⟩)
    have h := hadj x y hxy
    rcases x with w₁ | w₂ <;> rcases y with w₁' | w₂'
    · cases h
    · exact h.2
    · exact h.2.symm
    · cases h
  have hdeg₂ : ∀ u : Fin m, G₂.degree (.inl u) = if u ∈ U₂ then G.degree (.inl u) else 0 := by
    intro u
    rw [degree_inl_eq_card_filter_inr hbipG₂ u, degree_inl_eq_card_filter_inr hbipG u]
    split_ifs with hu
    · congr 1; ext v; simp [G₂, hu]
    · simp [G₂, hu]
  have hnorm₂_p : ∑ u ∈ U₂, (G.degree (.inl u) : ℝ) ^ p = bipartiteLeftNorm G₂ p := by
    rw [bipartiteLeftNorm_def, ← sum_sdiff (subset_univ U₂)]
    have h1 : ∑ u ∈ univ \ U₂, (G₂.degree (.inl u) : ℝ) ^ p = 0 := sum_eq_zero fun u hu ↦ by
      rw [hdeg₂ u]; simp [(mem_sdiff.mp hu).2, Real.zero_rpow hp_pos.ne']
    have h2 : ∑ u ∈ U₂, (G₂.degree (.inl u) : ℝ) ^ p = ∑ u ∈ U₂, (G.degree (.inl u) : ℝ) ^ p :=
      sum_congr rfl fun u hu ↦ by rw [hdeg₂ u]; simp [hu]
    linarith
  have hmax₂ : ∀ u : Fin m, (G₂.degree (.inl u) : ℝ) ≤ (n : ℝ) ^ (1 - δ) := fun u ↦ by
    rw [hdeg₂ u]
    split_ifs with hu
    · exact (hU₂_mem u hu).le
    · simp only [Nat.cast_zero]; exact Real.rpow_nonneg hn_pos.le _
  have hnorm_pq : bipartiteLeftNorm G₂ p ≤
      (n : ℝ) ^ ((p - q) * (1 - δ)) * bipartiteLeftNorm G₂ q := by
    rw [bipartiteLeftNorm_def, bipartiteLeftNorm_def, mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    rcases eq_or_lt_of_le (Nat.cast_nonneg (G₂.degree (.inl u)) : (0 : ℝ) ≤ _) with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne', mul_zero]
    · calc (G₂.degree (.inl u) : ℝ) ^ p
          = (G₂.degree (.inl u) : ℝ) ^ (p - q) * (G₂.degree (.inl u) : ℝ) ^ q := by
            rw [← Real.rpow_add hd_pos]; congr 1; ring
        _ ≤ ((n : ℝ) ^ (1 - δ)) ^ (p - q) * (G₂.degree (.inl u) : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le (hmax₂ u) hqp_nn)
              (by positivity)
        _ = (n : ℝ) ^ ((p - q) * (1 - δ)) * (G₂.degree (.inl u) : ℝ) ^ q := by
            rw [← Real.rpow_mul hn_pos.le, mul_comm (1 - δ) (p - q)]
  have hgen := (prop_zaran_general_of_upper_bound hβ1 hC₀ hZ hq1).2 m n hm hn G₂ hbipG₂ hfree₂
  let C_q := 2 * (12 * C₀) ^ q
  have hexp_split : (n : ℝ) ^ ((p - q) * (1 - δ)) *
      (C_q * ((m : ℝ) ^ (1 - q * (1 - α)) * (n : ℝ) ^ (q * β) * log2 (n : ℝ) +
        ((m : ℝ) + (n : ℝ) ^ q) * log2 (n : ℝ))) =
      C_q * ((m : ℝ) ^ (1 - q * (1 - α)) * (n : ℝ) ^ (q * β + (p - q) * (1 - δ)) *
        log2 (n : ℝ)) +
      C_q * ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((p - q) * (1 - δ)) * log2 (n : ℝ)) +
      C_q * ((m : ℝ) ^ (0 : ℝ) * (n : ℝ) ^ (q + (p - q) * (1 - δ)) * log2 (n : ℝ)) := by
    rw [Real.rpow_one, Real.rpow_zero, one_mul,
      Real.rpow_add hn_pos (q * β) _, Real.rpow_add hn_pos q _]
    ring
  calc ∑ u ∈ U₂, (G.degree (.inl u) : ℝ) ^ p
      = bipartiteLeftNorm G₂ p := hnorm₂_p
    _ ≤ (n : ℝ) ^ ((p - q) * (1 - δ)) * bipartiteLeftNorm G₂ q := hnorm_pq
    _ ≤ (n : ℝ) ^ ((p - q) * (1 - δ)) *
          (C_q * ((m : ℝ) ^ (1 - q * (1 - α)) * (n : ℝ) ^ (q * β) * log2 (n : ℝ) +
            ((m : ℝ) + (n : ℝ) ^ q) * log2 (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hgen (by positivity)
    _ = C_q * ((m : ℝ) ^ (1 - q * (1 - α)) * (n : ℝ) ^ (q * β + (p - q) * (1 - δ)) *
          log2 (n : ℝ)) +
        C_q * ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((p - q) * (1 - δ)) * log2 (n : ℝ)) +
        C_q * ((m : ℝ) ^ (0 : ℝ) * (n : ℝ) ^ (q + (p - q) * (1 - δ)) * log2 (n : ℝ)) := hexp_split

private lemma prop_zaran_p_large_of_upper_bound {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hne : F ≠ ⊥)
    {α β C₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hC₀ : 0 < C₀)
    (hZ : HasZarankiewiczUpperBound F α β C₀) {p : ℝ} (hp1 : 1 < p)
    (hp_gt : 1 / (2 - α - β) < p) :
    ∃ f g : ℕ → ℝ,
      (f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ p) ∧
      (g =o[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ p) ∧
      ∀ m n : ℕ, Fintype.card W₁ ≤ m → 1 ≤ n →
        ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p ≤ bipartiteZarankiewiczLeft m n F p ∧
        bipartiteZarankiewiczLeft m n F p ≤
          ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p + f n + g m := by
  obtain ⟨hs1, ht1⟩ := leftActiveCount_pos_of_ne_bot hbipF hne
  set s := leftActiveCount F
  set t := rightActiveCount F
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp_sub1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have h2ab_pos : 0 < 2 - α - β := by linarith
  let p_ast : ℝ := 1 / (2 - α - β)
  let δ : ℝ := (1 / 2) * min (1 - α) (min ((1 - β) / α) (min ((p - 1) / p)
    (min (1 / (2 * (s : ℝ))) ((2 - α - β) * (p - p_ast) / (p + 1)))))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα1
    have h1b : 0 < (1 - β) / α := div_pos (sub_pos.mpr hβ1) hα0
    have h2 : 0 < (p - 1) / p := div_pos hp_sub1_pos hp_pos
    have h3 : 0 < 1 / (2 * (s : ℝ)) := by positivity
    have h4 : 0 < (2 - α - β) * (p - p_ast) / (p + 1) := by
      have : 0 < p - p_ast := sub_pos.mpr hp_gt
      positivity
    positivity
  have hδ_le_1a : δ ≤ (1 - α) / 2 := by
    have h1 : δ ≤ (1 / 2) * (1 - α) := by dsimp only [δ]; gcongr; exact min_le_left _ _
    linarith
  have hδ_lt_1a : δ < 1 - α := by linarith
  have hδ_le_1b : δ ≤ (1 - β) / (2 * α) := by
    have h1 : δ ≤ (1 / 2) * ((1 - β) / α) := by
      dsimp only [δ]; gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
    have heq : (1 / 2 : ℝ) * ((1 - β) / α) = (1 - β) / (2 * α) := by ring
    linarith
  have hαδβ_lt1 : α * δ + β < 1 := by
    have h2ab : α * δ ≤ (1 - β) / 2 := by
      calc α * δ ≤ α * ((1 - β) / (2 * α)) := mul_le_mul_of_nonneg_left hδ_le_1b hα0.le
        _ = (1 - β) / 2 := by field_simp [hα0.ne']
    linarith
  have hδ_le_pr : δ ≤ (p - 1) / (2 * p) := by
    have h1 : δ ≤ (1 / 2) * ((p - 1) / p) := by
      dsimp only [δ]; gcongr
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have heq : (1 / 2 : ℝ) * ((p - 1) / p) = (p - 1) / (2 * p) := by ring
    linarith
  have hδ_le_s : δ ≤ 1 / (4 * (s : ℝ)) := by
    have h1 : δ ≤ (1 / 2) * (1 / (2 * (s : ℝ))) := by
      dsimp only [δ]; gcongr
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have heq : (1 / 2 : ℝ) * (1 / (2 * (s : ℝ))) = 1 / (4 * (s : ℝ)) := by ring
    linarith
  have hδ_le_gap : δ ≤ (2 - α - β) * (p - p_ast) / (2 * (p + 1)) := by
    have h1 : δ ≤ (1 / 2) * ((2 - α - β) * (p - p_ast) / (p + 1)) := by
      dsimp only [δ]; gcongr
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have heq : (1 / 2 : ℝ) * ((2 - α - β) * (p - p_ast) / (p + 1)) =
        (2 - α - β) * (p - p_ast) / (2 * (p + 1)) := by
      field_simp [show p + 1 ≠ 0 by positivity]
    linarith
  let α' : ℝ := α + δ
  have h2a'b_pos : 0 < 2 - α' - β := by dsimp only [α']; linarith
  let q : ℝ := max 1 ((1 - δ) / (2 - α' - β))
  have hq_ge1 : 1 ≤ q := le_max_left _ _
  have hq_lt_p : q < p := by
    refine max_lt hp1 ?_
    dsimp only [q, α']
    rw [div_lt_iff₀ h2a'b_pos]
    have h2ab_eq : p_ast * (2 - α - β) = 1 := by
      dsimp only [p_ast]; field_simp [h2ab_pos.ne']
    have hdiff : (p - p_ast) * (2 - α - β) = p * (2 - α - β) - 1 := by
      calc (p - p_ast) * (2 - α - β) = p * (2 - α - β) - p_ast * (2 - α - β) := by ring
        _ = p * (2 - α - β) - 1 := by rw [h2ab_eq]
    have hmul : (p + 1) * δ ≤ (2 - α - β) * (p - p_ast) / 2 := by
      have hle := mul_le_mul_of_nonneg_left hδ_le_gap (by positivity : 0 ≤ p + 1)
      have heq : (p + 1) * ((2 - α - β) * (p - p_ast) / (2 * (p + 1))) =
          (2 - α - β) * (p - p_ast) / 2 := by
        field_simp [show p + 1 ≠ 0 by positivity]
      linarith
    have hpos_diff : 0 < (p - p_ast) * (2 - α - β) := mul_pos (sub_pos.mpr hp_gt) h2ab_pos
    nlinarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hq_sub_pos : 0 < p - q := sub_pos.mpr hq_lt_p
  have h1_sub_δ_pos : 0 < 1 - δ := by linarith
  have hq_exp1_nn : 0 ≤ 1 - q * (1 - α) := by
    rcases le_total ((1 - δ) / (2 - α' - β)) 1 with hle1 | hgt1
    · rw [show q = 1 from max_eq_left hle1]; linarith
    · rw [show q = (1 - δ) / (2 - α' - β) from max_eq_right hgt1]
      have hmul : (1 - δ) / (2 - α' - β) * (1 - α) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one h2a'b_pos]
        dsimp only [α']; nlinarith [hαδβ_lt1]
      linarith
  have hq_sumA_lt : 1 - q * (1 - α) + (q * β + (p - q) * (1 - δ)) < p := by
    rcases le_total ((1 - δ) / (2 - α' - β)) 1 with hle1 | hgt1
    · rw [show q = 1 from max_eq_left hle1]
      have hαβ1 : α + β ≤ 1 := by
        have hle' : 1 - δ ≤ 2 - α' - β := (div_le_one h2a'b_pos).mp hle1
        dsimp only [α'] at hle'; linarith
      nlinarith
    · rw [show q = (1 - δ) / (2 - α' - β) from max_eq_right hgt1]
      have hq_id : ((1 - δ) / (2 - α' - β)) * (2 - α' - β) = 1 - δ :=
        div_mul_cancel₀ _ h2a'b_pos.ne'
      have heq_id : 1 - ((1 - δ) / (2 - α' - β)) * (1 - α) +
          (((1 - δ) / (2 - α' - β)) * β + (p - (1 - δ) / (2 - α' - β)) * (1 - δ)) =
          1 - ((1 - δ) / (2 - α' - β)) * (2 - α' - β) + p * (1 - δ) := by
        dsimp only [α']; ring
      rw [heq_id, hq_id]; nlinarith
  have hq_sumB_lt : 1 + (p - q) * (1 - δ) < p := by
    have : 0 < (q - 1) + (p - q) * δ := by nlinarith
    linarith
  have hq_sumC_lt : q + (p - q) * (1 - δ) < p := by
    have : 0 < (p - q) * δ := mul_pos hq_sub_pos hδ_pos
    linarith
  let C_q := 2 * (12 * C₀) ^ q
  have hC_q_pos : 0 < C_q := by positivity
  obtain ⟨hA, hhA_nn, hhA_o, hhA_le⟩ :=
    mul_rpow_log2_le_sep hq_exp1_nn (by positivity) hq_sumA_lt hC_q_pos.le
  obtain ⟨hB, hhB_nn, hhB_o, hhB_le⟩ :=
    mul_rpow_log2_le_sep zero_le_one (by positivity) hq_sumB_lt hC_q_pos.le
  obtain ⟨hC, hhC_nn, hhC_o, hhC_le⟩ :=
    mul_rpow_log2_le_sep (a := (0 : ℝ)) (b := q + (p - q) * (1 - δ))
      le_rfl (by positivity) (by simpa only [zero_add] using hq_sumC_lt) hC_q_pos.le
  let K₁ : ℝ := max (4 * C₀) ((4 * C₀) ^ (1 / (1 - α)))
  let K₂ : ℝ := ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * K₁
  have hK₂_nn : 0 ≤ K₂ := by positivity
  let N_heavy : ℕ := max 2 (max (Fintype.card W₂) (⌈(2 * C₀) ^ (1 / (1 - δ))⌉₊ + 1))
  let f : ℕ → ℝ := fun n ↦ K₂ * (n : ℝ) ^ (p - 3 / (4 * (s : ℝ))) + hA n + hB n + hC n
  let g : ℕ → ℝ := fun m ↦ (m : ℝ) * (N_heavy : ℝ) ^ p + hA m + hB m + hC m
  have hf_o : f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ p := by
    have hK_o : (fun n : ℕ ↦ K₂ * (n : ℝ) ^ (p - 3 / (4 * (s : ℝ)))) =o[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ p := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have htend : Filter.Tendsto (fun n : ℕ ↦ K₂ * (n : ℝ) ^ (-3 / (4 * (s : ℝ))))
          Filter.atTop (nhds 0) := by
        have h1 := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 3 / (4 * (s : ℝ)))).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div] using h1.const_mul K₂
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend c hc
      filter_upwards [eventually_ge_atTop (max 1 N₁)] with n hn
      have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hdist := hN₁ n ((le_max_right _ _).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      rw [Real.norm_of_nonneg (mul_nonneg hK₂_nn (Real.rpow_nonneg hn_pos.le _)),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le p)]
      calc K₂ * (n : ℝ) ^ (p - 3 / (4 * (s : ℝ)))
          = K₂ * ((n : ℝ) ^ (-3 / (4 * (s : ℝ))) * (n : ℝ) ^ p) := by
            rw [← Real.rpow_add hn_pos, show -3 / (4 * (s : ℝ)) + p = p - 3 / (4 * (s : ℝ)) by ring]
        _ = (K₂ * (n : ℝ) ^ (-3 / (4 * (s : ℝ)))) * (n : ℝ) ^ p := (mul_assoc _ _ _).symm
        _ ≤ c * (n : ℝ) ^ p := mul_le_mul_of_nonneg_right hdist.le (by positivity)
    exact ((hK_o.add hhA_o).add hhB_o).add hhC_o
  have hg_o : g =o[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ p := by
    have hm_o : (fun m : ℕ ↦ (m : ℝ) * (N_heavy : ℝ) ^ p) =o[Filter.atTop]
        fun m : ℕ ↦ (m : ℝ) ^ p := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have htend : Filter.Tendsto (fun m : ℕ ↦ (N_heavy : ℝ) ^ p * (m : ℝ) ^ (-(p - 1)))
          Filter.atTop (nhds 0) := by
        have h1 := (tendsto_rpow_neg_atTop hp_sub1_pos).comp tendsto_natCast_atTop_atTop
        simpa using h1.const_mul ((N_heavy : ℝ) ^ p)
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend c hc
      filter_upwards [eventually_ge_atTop (max 1 M₁)] with m hm
      have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hdist := hM₁ m ((le_max_right _ _).trans hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) p)),
        Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le p)]
      calc (m : ℝ) * (N_heavy : ℝ) ^ p
          = ((N_heavy : ℝ) ^ p * (m : ℝ) ^ (-(p - 1))) * (m : ℝ) ^ p := by
            rw [mul_assoc, ← Real.rpow_add hm_pos, show -(p - 1) + p = 1 by ring, Real.rpow_one,
              mul_comm]
        _ ≤ c * (m : ℝ) ^ p := mul_le_mul_of_nonneg_right hdist.le (by positivity)
    exact ((hm_o.add hhA_o).add hhB_o).add hhC_o
  refine ⟨f, g, hf_o, hg_o, fun m n hm_W hn_1 ↦ ?_⟩
  have hm_act : leftActiveCount F - 1 ≤ m := by
    classical
    have : leftActiveCount F ≤ Fintype.card W₁ := by
      rw [leftActiveCount_def]; exact (card_filter_le _ _).trans (by simp)
    omega
  have hm_pos : 1 ≤ m := by
    classical
    have : leftActiveCount F ≤ Fintype.card W₁ := by
      rw [leftActiveCount_def]; exact (card_filter_le _ _).trans (by simp)
    omega
  refine ⟨bipartiteZarankiewiczLeft_ge hbipF hm_act hp_pos, ?_⟩
  rw [bipartiteZarankiewiczLeft_def]
  refine Real.sSup_le ?_ (by
    dsimp only [f, g]
    have hK_nn : 0 ≤ K₂ * (n : ℝ) ^ (p - 3 / (4 * (s : ℝ))) :=
      mul_nonneg hK₂_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hs_nn : 0 ≤ ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p := by positivity
    have hmn_nh : 0 ≤ (m : ℝ) * (N_heavy : ℝ) ^ p := by positivity
    linarith [hhA_nn n, hhB_nn n, hhC_nn n, hhA_nn m, hhB_nn m, hhC_nn m])
  rintro _ ⟨G, ⟨hbipG, hfree⟩, rfl⟩
  classical
  dsimp only
  by_cases hn_heavy : N_heavy ≤ n
  · have hn_2 : 2 ≤ n := (le_max_left _ _).trans hn_heavy
    have hn_W : Fintype.card W₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn_heavy)
    have hn_N₁ : ⌈(2 * C₀) ^ (1 / (1 - δ))⌉₊ + 1 ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hn_heavy)
    have h2C0_le : 2 * C₀ ≤ (n : ℝ) ^ (1 - δ) := by
      have h1 : (2 * C₀) ^ (1 / (1 - δ)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn_N₁)
      have hpow := Real.rpow_le_rpow (by positivity) h1 h1_sub_δ_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1_sub_δ_pos.ne', Real.rpow_one]
        at hpow
    let U₁ : Finset (Fin m) := univ.filter fun u ↦ (n : ℝ) ^ (1 - δ) ≤ (G.degree (.inl u) : ℝ)
    let U₂ : Finset (Fin m) := univ \ U₁
    have hsplit : bipartiteLeftNorm G p =
        (∑ u ∈ U₁, (G.degree (.inl u) : ℝ) ^ p) + (∑ u ∈ U₂, (G.degree (.inl u) : ℝ) ^ p) := by
      rw [bipartiteLeftNorm_def, ← sum_sdiff (subset_univ U₁), add_comm]
    have hU₁_sum := sum_rpow_heavyLeft_le (U₁ := U₁) hbipF hne hα1 hC₀ hδ_pos hαδβ_lt1
      hδ_le_s hp1 hZ hm_W hn_W hn_1 h2C0_le hbipG hfree fun u hu ↦ (mem_filter.mp hu).2
    have hU₂_sum := sum_rpow_lightLeft_le (U₂ := U₂) hβ1 hC₀ hq_ge1 hq_lt_p hZ hm_pos hn_2
      hbipG hfree fun u hu ↦
      lt_of_not_ge (fun hle ↦ (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _, hle⟩))
    have hA_bound := hhA_le m n hm_pos hn_2
    have hB_bound := hhB_le m n hm_pos hn_2
    have hC_bound := hhC_le m n hm_pos hn_2
    change _ ≤ ((s - 1 : ℕ) : ℝ) * (n : ℝ) ^ p + K₂ * (n : ℝ) ^ (p - 3 / (4 * (s : ℝ))) at hU₁_sum
    have hmn_nh : 0 ≤ (m : ℝ) * (N_heavy : ℝ) ^ p := by positivity
    dsimp only [f, g]
    linarith
  · have hn_lt : n ≤ N_heavy := (not_le.mp hn_heavy).le
    have hnorm_le : bipartiteLeftNorm G p ≤ (m : ℝ) * (n : ℝ) ^ p := by
      rw [bipartiteLeftNorm_def]
      calc ∑ u : Fin m, (G.degree (.inl u) : ℝ) ^ p
          ≤ ∑ _u : Fin m, (n : ℝ) ^ p := sum_le_sum fun u _ ↦ by
            have hd_le : (G.degree (.inl u) : ℝ) ≤ (n : ℝ) := by
              simpa using (Nat.cast_le.mpr (degree_inl_le_card hbipG u) :
                (G.degree (.inl u) : ℝ) ≤ _)
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le hp_pos.le
        _ = (m : ℝ) * (n : ℝ) ^ p := by rw [sum_const, card_fin, nsmul_eq_mul]
    have hm_le_nh : (m : ℝ) * (n : ℝ) ^ p ≤ (m : ℝ) * (N_heavy : ℝ) ^ p :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_lt) hp_pos.le)
        (Nat.cast_nonneg _)
    have hs_nn : 0 ≤ ((s - 1 : ℕ) : ℝ) * (n : ℝ) ^ p := by positivity
    have hf_nn : 0 ≤ K₂ * (n : ℝ) ^ (p - 3 / (4 * (s : ℝ))) + hA n + hB n + hC n := by
      have h1 : 0 ≤ K₂ * (n : ℝ) ^ (p - 3 / (4 * (s : ℝ))) :=
        mul_nonneg hK₂_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith [hhA_nn n, hhB_nn n, hhC_nn n]
    have hg_rest : 0 ≤ hA m + hB m + hC m := by linarith [hhA_nn m, hhB_nn m, hhC_nn m]
    dsimp only [f, g]
    linarith

/-- Super-threshold $p$-norm Zarankiewicz asymptotics (`PROP:Zaran-p-large` and the
$p > \max(1, \frac{1}{2 - \alpha - \beta})$ branch of `THM:Zaran-threshold`): for any nonempty
bipartite graph $F[W_1, W_2]$ satisfying $Z(m, n, F) \le C_0 (m^\alpha n^\beta + n + m)$ with
$\alpha, \beta \in (0, 1)$, every $p > \max(1, \frac{1}{2 - \alpha - \beta})$ admits explicit
functions $f(n) = o_n(n^p)$ and $g(m) = o_m(m^p)$ such that for all $|W_1| \le m$ and $n \ge 1$,
$(\mathrm{leftActiveCount}(F) - 1) n^p \le Z_{p, \mathrm{left}}(m, n, F) \le
(\mathrm{leftActiveCount}(F) - 1) n^p + f(n) + g(m)$. -/
theorem prop_zaran_p_large {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hne : F ≠ ⊥)
    {α β C₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hC₀ : 0 < C₀)
    (hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        C₀ * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ)))
    {p : ℝ} (hp1 : 1 < p) (hp_gt : 1 / (2 - α - β) < p) :
    ∃ f g : ℕ → ℝ,
      (f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ p) ∧
      (g =o[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ p) ∧
      ∀ m n : ℕ, Fintype.card W₁ ≤ m → 1 ≤ n →
        ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p ≤ bipartiteZarankiewiczLeft m n F p ∧
        bipartiteZarankiewiczLeft m n F p ≤
          ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p + f n + g m :=
  prop_zaran_p_large_of_upper_bound hbipF hne hα0 hα1 hβ0 hβ1 hC₀
    (hasZarankiewiczUpperBound_of_zarankiewicz hZ) hp1 hp_gt

private lemma hasZarankiewiczUpperBound_swap_zarankiewicz {W₁ W₂ : Type*}
    {F : SimpleGraph (W₁ ⊕ W₂)} {α β C₀ : ℝ}
    (hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        C₀ * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ))) :
    HasZarankiewiczUpperBound (swapBipartite F) β α C₀ :=
  hasZarankiewiczUpperBound_swap (hasZarankiewiczUpperBound_of_zarankiewicz hZ)

/-- Complete phase-transition theorem for one-sided $p$-norm Zarankiewicz numbers
(`THM:Zaran-threshold`): if $F[W_1, W_2]$ is a nonempty bipartite graph satisfying
$Z(m, n, F) \le C_0 (m^\alpha n^\beta + n + m)$ for $\alpha, \beta \in (0, 1)$, then
$Z_{p, \mathrm{left}}(m, n, F)$ and $Z_{p, \mathrm{right}}(m, n, F)$ obey the sub-threshold
(`1 \le p < p_*`), critical (`1 \le p = p_*`), and super-threshold (`p > \max(1, p_*)`) bounds
with sharp leading coefficients `leftActiveCount F - 1` (for $|W_1| \le m$) and
`rightActiveCount F - 1` (for $|W_2| \le n$). -/
theorem thm_zaran_threshold {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F : SimpleGraph (W₁ ⊕ W₂)}
    (hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hne : F ≠ ⊥)
    {α β C₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hC₀ : 0 < C₀)
    (hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        C₀ * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ))) :
    let p_ast := 1 / (2 - α - β)
    (∀ {p : ℝ}, 1 ≤ p → p < p_ast →
      let δ := (1 - p * (2 - α - β)) / 2
      ∃ C_F : ℝ, 0 < C_F ∧ ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
        bipartiteZarankiewiczLeft m n F p ≤
          C_F * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (β * p) +
            ((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1))) ∧
    (∀ {p : ℝ}, 1 ≤ p → p = p_ast →
      ∃ C_F : ℝ, 0 < C_F ∧ ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
        bipartiteZarankiewiczLeft m n F p ≤
          C_F * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) +
            (m : ℝ) + (n : ℝ) ^ p) * log2 (n : ℝ)) ∧
    (∀ {p : ℝ}, max 1 p_ast < p →
      ∃ f g : ℕ → ℝ,
        (f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ p) ∧
        (g =o[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ p) ∧
        ∀ m n : ℕ, Fintype.card W₁ ≤ m → 1 ≤ n →
          ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p ≤ bipartiteZarankiewiczLeft m n F p ∧
          bipartiteZarankiewiczLeft m n F p ≤
            ((leftActiveCount F - 1 : ℕ) : ℝ) * (n : ℝ) ^ p + f n + g m) ∧
    (∀ {p : ℝ}, 1 ≤ p → p < p_ast →
      let δ := (1 - p * (2 - α - β)) / 2
      ∃ C_F : ℝ, 0 < C_F ∧ ∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
        bipartiteZarankiewiczRight m n F p ≤
          C_F * ((m : ℝ) ^ (α * p) * (n : ℝ) ^ (1 - p * (1 - β)) +
            ((m : ℝ) ^ p + (n : ℝ)) * (log2 (m : ℝ)) ^ ((p_ast - 1) / δ + 1))) ∧
    (∀ {p : ℝ}, 1 ≤ p → p = p_ast →
      ∃ C_F : ℝ, 0 < C_F ∧ ∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
        bipartiteZarankiewiczRight m n F p ≤
          C_F * ((m : ℝ) ^ (p * α) * (n : ℝ) ^ (1 - p * (1 - β)) +
            (m : ℝ) ^ p + (n : ℝ)) * log2 (m : ℝ)) ∧
    (∀ {p : ℝ}, max 1 p_ast < p →
      ∃ f g : ℕ → ℝ,
        (f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ p) ∧
        (g =o[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ p) ∧
        ∀ m n : ℕ, 1 ≤ m → Fintype.card W₂ ≤ n →
          ((rightActiveCount F - 1 : ℕ) : ℝ) * (m : ℝ) ^ p ≤
            bipartiteZarankiewiczRight m n F p ∧
          bipartiteZarankiewiczRight m n F p ≤
            ((rightActiveCount F - 1 : ℕ) : ℝ) * (m : ℝ) ^ p + f n + g m) := by
  intro p_ast
  have hZs := hasZarankiewiczUpperBound_swap_zarankiewicz hZ
  have hswap_bip : (swapBipartite F).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_swapBipartite hbipF
  have hswap_ne : swapBipartite F ≠ ⊥ := swapBipartite_ne_bot hne
  refine ⟨fun hp1 hp2 ↦ prop_zaran_p_small hα1 hβ1 hC₀ hZ hp1 hp2, fun hp1 _ ↦ ?_,
    fun hpgt ↦ prop_zaran_p_large hbipF hne hα0 hα1 hβ0 hβ1 hC₀ hZ
      (lt_of_le_of_lt (le_max_left _ _) hpgt) (lt_of_le_of_lt (le_max_right _ _) hpgt),
    fun {p} hp1 hp2 ↦ ?_, fun {p} hp1 _ ↦ ?_, fun {p} hpgt ↦ ?_⟩
  · obtain ⟨C_p, hCp, hbound⟩ := prop_zaran_general hβ1 hC₀ hZ hp1
    refine ⟨C_p, hCp, fun m n hm hn ↦ (hbound m n hm hn).trans_eq (by ring)⟩
  · obtain ⟨C_F, hCF, hbound⟩ :=
      prop_zaran_p_small_of_upper_bound hβ1 hα1 hC₀ hZs hp1
        (by simpa only [show 2 - β - α = 2 - α - β by ring] using hp2)
    refine ⟨C_F, hCF, fun m n hm hn ↦ ?_⟩
    rw [bipartiteZarankiewiczRight_eq_left_swap]
    refine (hbound n m hn hm).trans_eq ?_
    have heq1 : (1 - p * (2 - α - β)) / 2 = (1 - p * (2 - β - α)) / 2 := by ring_nf
    have heq2 : α * p = p * α := mul_comm α p
    have heq3 : (1 / (2 - β - α) - 1) / ((1 - p * (2 - β - α)) / 2) + 1 =
        (p_ast - 1) / ((1 - p * (2 - α - β)) / 2) + 1 := by
      dsimp only [p_ast]; rw [show 2 - β - α = 2 - α - β by ring]
    rw [heq1, heq2, heq3]
    ring_nf
  · have hgen := prop_zaran_general_of_upper_bound hα1 hC₀ hZs hp1
    refine ⟨2 * (12 * C₀) ^ p, hgen.1, fun m n hm hn ↦ ?_⟩
    rw [bipartiteZarankiewiczRight_eq_left_swap, bipartiteZarankiewiczLeft_def]
    have hlog_nn : 0 ≤ log2 (m : ℝ) := zero_le_one.trans (log2_ge_one_of_two_le hm)
    refine (Real.sSup_le (by
      rintro _ ⟨G, ⟨hbip, hfree⟩, rfl⟩
      exact hgen.2 n m hn hm G hbip hfree) (by positivity)).trans_eq ?_
    ring
  · obtain ⟨f_sw, g_sw, hf_sw, hg_sw, hbound⟩ :=
      prop_zaran_p_large_of_upper_bound hswap_bip hswap_ne hβ0 hβ1 hα0 hα1 hC₀ hZs
        (lt_of_le_of_lt (le_max_left _ _) hpgt)
        (by simpa only [show 2 - β - α = 2 - α - β by ring] using
          (lt_of_le_of_lt (le_max_right _ _) hpgt))
    refine ⟨g_sw, f_sw, hg_sw, hf_sw, fun m n hm hn ↦ ?_⟩
    rw [bipartiteZarankiewiczRight_eq_left_swap, rightActiveCount_eq_leftActiveCount_swap]
    have h1 := hbound n m hn hm
    exact ⟨h1.1, h1.2.trans_eq (by ring)⟩

/-- Concrete witness $F = K_{3, 2}$ (`completeBipartiteGraph (Fin 3) (Fin 2)`) showing that in the
super-threshold Zarankiewicz regime ($p = 3 > p_* = 12/5$ for $\alpha = 3/4, \beta = 5/6$), the
sharp leading coefficient of $Z_{p, \mathrm{left}}(m, n, F)$ is `leftActiveCount F - 1 = 2`
rather than `F.toUniformHypergraph.indepCoverNum - 1 = 1` (Source Erratum 2). -/
theorem counterexample_zaran_threshold_indepCoverNum :
    let F : SimpleGraph (Fin 3 ⊕ Fin 2) := completeBipartiteGraph (Fin 3) (Fin 2)
    F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      F ≠ ⊥ ∧
      F.toUniformHypergraph.indepCoverNum = 2 ∧
      leftActiveCount F = 3 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        bipartiteZarankiewiczLeft m n F 1 ≤
          2 * ((m : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) + (n : ℝ) + (m : ℝ))) ∧
      (∀ n : ℕ, 2 ≤ n → 2 * (n : ℝ) ^ (3 : ℝ) ≤ bipartiteZarankiewiczLeft n n F 3) ∧
      ¬ (∃ f g : ℕ → ℝ,
        (f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 : ℝ)) ∧
        (g =o[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ (3 : ℝ)) ∧
        ∀ m n : ℕ, 3 ≤ m → 1 ≤ n →
          bipartiteZarankiewiczLeft m n F 3 ≤
            ((F.toUniformHypergraph.indepCoverNum - 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 : ℝ) +
              f n + g m) := by
  classical
  intro F
  have hbipF : F.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 3) (Fin 2)
  have hne : F ≠ ⊥ := by
    intro h; have hadj : F.Adj (.inl 0) (.inr 0) := by simp [F]
    rw [h] at hadj; exact hadj
  have hleft : leftActiveCount F = 3 := by
    rw [leftActiveCount_def]
    have huniv : (univ.filter fun w₁ : Fin 3 ↦ 0 < F.degree (.inl w₁)) = univ := by
      ext w₁
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rw [← F.card_neighborFinset_eq_degree, card_pos]
      exact ⟨.inr 0, (F.mem_neighborFinset _ _).mpr (by simp [F])⟩
    rw [huniv, card_univ, Fintype.card_fin]
  have hright : rightActiveCount F = 2 := by
    rw [rightActiveCount_def]
    have huniv : (univ.filter fun w₂ : Fin 2 ↦ 0 < F.degree (.inr w₂)) = univ := by
      ext w₂
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rw [← F.card_neighborFinset_eq_degree, card_pos]
      exact ⟨.inl 0, (F.mem_neighborFinset _ _).mpr (by simp [F])⟩
    rw [huniv, card_univ, Fintype.card_fin]
  have hindep : F.toUniformHypergraph.indepCoverNum = 2 := by
    let R : Finset (Fin 3 ⊕ Fin 2) := univ.image Sum.inr
    have hR : ∀ e ∈ F.toUniformHypergraph.edges, #(e ∩ R) = 1 := by
      intro e he
      rcases SimpleGraph.mem_toUniformHypergraph_edges.mp he with hcl
      rcases card_eq_two.mp hcl.card_eq with ⟨x, y, hxy, rfl⟩
      have hadj : F.Adj x y := hcl.1 (by simp) (by simp) hxy
      rcases x with u | v <;> rcases y with u' | v'
      · exact False.elim (not_adj_inl_inl_of_isBipartiteWith hbipF u u' hadj)
      · have : ({.inl u, .inr v'} : Finset (Fin 3 ⊕ Fin 2)) ∩ R = {.inr v'} := by ext z; simp [R]
        rw [this, card_singleton]
      · have : ({.inr v, .inl u'} : Finset (Fin 3 ⊕ Fin 2)) ∩ R = {.inr v} := by ext z; simp [R]
        rw [this, card_singleton]
      · exact False.elim (not_adj_inr_inr_of_isBipartiteWith hbipF v v' hadj)
    have hle2 : F.toUniformHypergraph.indepCoverNum ≤ 2 := by
      refine (UniformHypergraph.indepCoverNum_le_of_forall_card_inter hR).trans_eq ?_
      dsimp only [R]
      rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    have hge2 : 2 ≤ F.toUniformHypergraph.indepCoverNum := by
      rw [UniformHypergraph.indepCoverNum_def]
      let T := (fun S : Finset (Fin 3 ⊕ Fin 2) ↦ #S) ''
        {S : Finset (Fin 3 ⊕ Fin 2) | ∀ e ∈ F.toUniformHypergraph.edges, #(e ∩ S) = 1}
      have hT_ne : T.Nonempty := ⟨#R, R, hR, rfl⟩
      rcases Nat.sInf_mem hT_ne with ⟨S, hS, hScard⟩
      rw [← hScard]
      by_contra! hlt
      have hS_le1 : #S ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos #S with h0 | h1
      · rw [card_eq_zero.mp h0] at hS
        have hmem : ({.inl 0, .inr 0} : Finset (Fin 3 ⊕ Fin 2)) ∈ F.toUniformHypergraph.edges :=
          SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp [F])
        have hbad := hS _ hmem
        simp at hbad
      · rcases card_eq_one.mp (by omega : #S = 1) with ⟨x, rfl⟩
        rcases x with u | v
        · let u' : Fin 3 := ⟨(u.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
          have hne_u : u' ≠ u := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [u'] at this; omega
          have hmem : ({.inl u', .inr 0} : Finset (Fin 3 ⊕ Fin 2)) ∈
              F.toUniformHypergraph.edges :=
            SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp [F])
          have hbad := hS _ hmem
          have hinter : ({.inl u', .inr 0} : Finset (Fin 3 ⊕ Fin 2)) ∩ {.inl u} = ∅ := by
            ext z
            simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
            rintro ⟨rfl | rfl, heq⟩
            · exact hne_u (Sum.inl.inj heq)
            · cases heq
          rw [hinter, card_empty] at hbad; omega
        · let v' : Fin 2 := ⟨(v.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
          have hne_v : v' ≠ v := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [v'] at this; omega
          have hmem : ({.inl 0, .inr v'} : Finset (Fin 3 ⊕ Fin 2)) ∈
              F.toUniformHypergraph.edges :=
            SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp [F])
          have hbad := hS _ hmem
          have hinter : ({.inl 0, .inr v'} : Finset (Fin 3 ⊕ Fin 2)) ∩ {.inr v} = ∅ := by
            ext z
            simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
            rintro ⟨rfl | rfl, heq⟩
            · cases heq
            · exact hne_v (Sum.inr.inj heq)
          rw [hinter, card_empty] at hbad; omega
    exact le_antisymm hle2 hge2
  have hZ1 : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      bipartiteZarankiewiczLeft m n F 1 ≤
        2 * ((m : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) + (n : ℝ) + (m : ℝ)) := by
    intro m n hm hn
    rw [bipartiteZarankiewiczLeft_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨G, ⟨hbipG, hfree⟩, rfl⟩
    dsimp only
    rw [bipartiteLeftNorm_one hbipG]
    by_cases hm2 : m ≤ 2
    · have hle : (#G.edgeFinset : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
        rw [← (sum_degree_inl_eq_card_edgeFinset hbipG).1, Nat.cast_sum]
        calc ∑ u : Fin m, (G.degree (.inl u) : ℝ)
            ≤ ∑ _u : Fin m, (n : ℝ) := sum_le_sum fun u _ ↦ by
              simpa using (Nat.cast_le.mpr (degree_inl_le_card hbipG u) :
                (G.degree (.inl u) : ℝ) ≤ _)
          _ = (m : ℝ) * (n : ℝ) := by rw [sum_const, card_fin, nsmul_eq_mul]
      have hm_le2 : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
      have hmn_le : (m : ℝ) * (n : ℝ) ≤ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hm_le2 (Nat.cast_nonneg n)
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) (3 / 4 : ℝ),
        Real.rpow_nonneg (Nat.cast_nonneg n) (5 / 6 : ℝ),
        (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · by_cases hn2 : n ≤ 2
      · have hle : (#G.edgeFinset : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
          rw [← (sum_degree_inl_eq_card_edgeFinset hbipG).2, Nat.cast_sum]
          calc ∑ v : Fin n, (G.degree (.inr v) : ℝ)
              ≤ ∑ _v : Fin n, (m : ℝ) := sum_le_sum fun v _ ↦ by
                rw [degree_inr_eq_card_filter_inl hbipG v]
                exact_mod_cast (card_le_univ _).trans_eq (card_fin m)
            _ = (n : ℝ) * (m : ℝ) := by rw [sum_const, card_fin, nsmul_eq_mul]
        have hn_le2 : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
        have hnm_le : (n : ℝ) * (m : ℝ) ≤ 2 * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hn_le2 (Nat.cast_nonneg m)
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) (3 / 4 : ℝ),
          Real.rpow_nonneg (Nat.cast_nonneg n) (5 / 6 : ℝ),
          (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · push Not at hm2 hn2
        have hb1 : (#G.edgeFinset : ℝ) ≤ 2 * (n : ℝ) + (m : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
          have hk := ordered_kst_sum_degree_le hbipF hne
            (by simp only [Fintype.card_fin]; omega)
            (by simp only [Fintype.card_fin]; omega) hbipG hfree univ
          dsimp only at hk
          rw [← (sum_degree_inl_eq_card_edgeFinset hbipG).1, Nat.cast_sum]
          refine hk.trans_eq ?_
          rw [hleft, hright]; norm_num
        have hb2 : (#G.edgeFinset : ℝ) ≤
            (m : ℝ) + (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
          have hswap_bip := isBipartiteWith_swapBipartite hbipF
          have hswap_ne : swapBipartite F ≠ ⊥ := swapBipartite_ne_bot hne
          have hfree_s : ¬ HasBipartiteOrderedCopy (swapBipartite F) (swapBipartite G) := fun h ↦
            hfree ((hasBipartiteOrderedCopy_swapBipartite_iff F G).mp h)
          have hk := ordered_kst_sum_degree_le hswap_bip hswap_ne
            (by simp only [Fintype.card_fin]; omega)
            (by simp only [Fintype.card_fin]; omega)
            (isBipartiteWith_swapBipartite hbipG) hfree_s univ
          dsimp only at hk
          have hs_swap : leftActiveCount (swapBipartite F) = 2 := by
            rw [← rightActiveCount_eq_leftActiveCount_swap, hright]
          have ht_swap : rightActiveCount (swapBipartite F) = 3 := by
            have heq : swapBipartite (swapBipartite F) = F := swapBipartite_swapBipartite F
            rw [rightActiveCount_eq_leftActiveCount_swap, heq, hleft]
          have hsum_s : (∑ v : Fin n, ((swapBipartite G).degree (.inl v) : ℝ)) =
              (#G.edgeFinset : ℝ) := by
            have := bipartiteLeftNorm_swapBipartite G 1
            rw [bipartiteLeftNorm_def, bipartiteRightNorm_one hbipG] at this
            simpa using this
          rw [hsum_s, hs_swap, ht_swap] at hk
          refine hk.trans_eq ?_
          norm_num [card_fin]
        let A : ℝ := (m : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)
        let B : ℝ := (m : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)
        have hAB : min A B ≤ (m : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) := by
          have hA_nn : 0 ≤ A := by positivity
          have hB_nn : 0 ≤ B := by positivity
          have hgm : min A B ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
            rcases le_total A B with h | h
            · rw [min_eq_left h]
              calc A = A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) := by
                    rw [← Real.rpow_add' hA_nn (by norm_num)]; norm_num
                _ ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow hA_nn h (by norm_num)) (by positivity)
            · rw [min_eq_right h]
              calc B = B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
                    rw [← Real.rpow_add' hB_nn (by norm_num)]; norm_num
                _ ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hB_nn h (by norm_num)) (by positivity)
          refine hgm.trans_eq ?_
          dsimp only [A, B]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg m),
            show (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 by norm_num,
            show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
          have hm_comb : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add' (Nat.cast_nonneg m) (by norm_num)]; norm_num
          have hn_comb : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
            rw [← Real.rpow_add' (Nat.cast_nonneg n) (by norm_num)]; norm_num
          calc (m : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
                ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
              = ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) *
                  ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = (m : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) := by rw [hm_comb, hn_comb]
        have hprod_nn : 0 ≤ (m : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) := by positivity
        rcases le_total A B with hAB_le | hBA_le
        · have hmin : A ≤ (m : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) :=
            (min_eq_left hAB_le) ▸ hAB
          dsimp only [A] at hmin
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        · have hmin : B ≤ (m : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ) :=
            (min_eq_right hBA_le) ▸ hAB
          have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) =
              (2 : ℝ) ^ (1 / 2 : ℝ) * B := by dsimp only [B]; ring
          have h3 : (2 : ℝ) ^ (1 / 2 : ℝ) * B ≤
              2 * ((m : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 6 : ℝ)) :=
            mul_le_mul hsqrt2 hmin (by positivity) (by norm_num)
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
  have hge3 : ∀ n : ℕ, 2 ≤ n → 2 * (n : ℝ) ^ (3 : ℝ) ≤ bipartiteZarankiewiczLeft n n F 3 := by
    intro n hn
    have h1 := bipartiteZarankiewiczLeft_ge hbipF (m := n) (n := n) (by omega)
      (by norm_num : (0 : ℝ) < 3)
    simpa [hleft] using h1
  refine ⟨hbipF, hne, hindep, hleft, hZ1, hge3, ?_⟩
  rintro ⟨f, g, hf, hg, hbound⟩
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (hf.bound (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨Ng, hNg⟩ := eventually_atTop.mp (hg.bound (by norm_num : (0 : ℝ) < 1 / 4))
  let N := max 3 (max Nf Ng)
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfN := hNf N ((le_max_left _ _).trans (le_max_right _ _))
  have hgN := hNg N ((le_max_right _ _).trans (le_max_right _ _))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le 3)] at hfN hgN
  have hf_le : f N ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (3 : ℝ) := (le_abs_self (f N)).trans hfN
  have hg_le : g N ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (3 : ℝ) := (le_abs_self (g N)).trans hgN
  have hup := hbound N N hN3 (by omega)
  rw [hindep] at hup
  have hup' : bipartiteZarankiewiczLeft N N F 3 ≤ (N : ℝ) ^ (3 : ℝ) + f N + g N := by
    simpa using hup
  have hlow := hge3 N hN2
  have hcontra : 2 * (N : ℝ) ^ (3 : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (3 : ℝ) := by
    calc 2 * (N : ℝ) ^ (3 : ℝ) ≤ bipartiteZarankiewiczLeft N N F 3 := hlow
      _ ≤ (N : ℝ) ^ (3 : ℝ) + f N + g N := hup'
      _ ≤ (N : ℝ) ^ (3 : ℝ) + (1 / 4 : ℝ) * (N : ℝ) ^ (3 : ℝ) +
            (1 / 4 : ℝ) * (N : ℝ) ^ (3 : ℝ) := by linarith
      _ = (3 / 2 : ℝ) * (N : ℝ) ^ (3 : ℝ) := by ring
  have hNp : (0 : ℝ) < (N : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos hN_pos 3
  linarith

end ZarankiewiczLargeP


end Papers.arxiv_2411_15579
