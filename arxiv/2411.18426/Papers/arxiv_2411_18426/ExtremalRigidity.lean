module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18426.CaseTwoAndMaximalF

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Configurations, Sufficiency, and Structural Rigidity

This module establishes the extremal configuration predicate, the full equality characterization
of Lemma `maximal-f`, sufficiency of all four extremal configurations `(i)`–`(iv)`, and
structural rigidity lemmas lifting cardinalities on arbitrary (not necessarily left-compressed or
L-initial) cross-intersecting families in Zhen Jia, Qing Xiang, Jimeng Xiao, and Huajun Zhang,
*"Non-uniform Cross-intersecting Families"* (`arXiv:2411.18426`):

1. `exists_perm_image_eq`: any two subsets `S, T : Finset (Fin n)` of equal cardinality are
   related by `S.image π = T` for some `π : Equiv.Perm (Fin n)`.
2. `IsExtremalMainConfig`: disjunction of the four extremal configurations `(i)`–`(iv)` up to
   permutations of `Fin n` (with `otherMaxMin` and exact `mainBound` attainment in `(ii)` and
   symmetric index ordering in `(iii)`).
3. `maximal_f_iff`: full Lemma `maximal-f` equality characterization when `n > k₁ + k₂`.
4. `maintheorem_sufficiency`: every `IsExtremalMainConfig` sequence is non-empty cross-intersecting
   and attains `∑ j, #(ℱ j) = mainBound m n R`.
5. `rigidity_case_iv`, `rigidity_case_iii`, `rigidity_case_ii`: exact structural rigidity for
   configurations `(iv)`, `(iii)`, and `(ii)` on arbitrary cross-intersecting sequences `ℱ`.

## Source correspondence

From `main.tex` (Section 1 & Section 3):
- `maximal_f_iff`: Lemma `\ref{maximal-f}` (equality characterization when `n > k_1 + k_2`).
- `IsExtremalMainConfig`, `maintheorem_sufficiency`, `rigidity_case_ii`, `rigidity_case_iii`,
  `rigidity_case_iv`: Theorem `\ref{maintheorem}` sufficiency and `(ii)`–`(iv)` rigidity.

## Formalization Notes

In Theorem `\ref{maintheorem}` (`main.tex`, lines 216–232 and 470–481):
1. `otherMaxMin m R γ` replaces `paperKMin m R γ` (Erratum 1).
2. Condition `(ii)` requires `mConfigSum m n (otherMaxMin m R γ) R γ = mainBound m n R` rather than
   merely `starSumBound m n R ≤ mConfigSum m n (otherMaxMin m R γ) R γ` (Erratum 2).
3. Condition `(iii)` allows either ordering `i₁ ≠ i₂` with `R i₁ = {k₁}` and `R i₂ = {k₂}` since
   `R` is not assumed sorted by `max R_i` (Erratum 3).
Concrete machine-checked counterexamples to the un-repaired statements appear in
`ErrataCounterexamples.lean`.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Ground-set permutation transport and extremal configuration predicate -/

section PermAndExtremalDef

/-- Any two subsets `S, T : Finset (Fin n)` of equal cardinality satisfy `S.image π = T` for some
permutation `π : Equiv.Perm (Fin n)`. -/
theorem exists_perm_image_eq {n : ℕ} {S T : Finset (Fin n)} (hcard : #S = #T) :
    ∃ π : Equiv.Perm (Fin n), S.image π = T := by
  let eSub : {x : Fin n // x ∈ S} ≃ {x : Fin n // x ∈ T} := Finset.equivOfCardEq hcard
  let π : Equiv.Perm (Fin n) := Equiv.extendSubtype eSub
  refine ⟨π, Subset.antisymm ?_ ?_⟩
  · intro y hy
    rcases mem_image.mp hy with ⟨x, hxS, rfl⟩
    exact Equiv.extendSubtype_mem eSub x hxS
  · refine fun y hyT ↦ ?_
    let x := eSub.symm ⟨y, hyT⟩
    have hxS : x.1 ∈ S := x.2
    have hπx : π x.1 = y := by
      change Equiv.extendSubtype eSub x.1 = y
      rw [Equiv.extendSubtype_apply_of_mem eSub x.1 hxS]
      exact congrArg Subtype.val (eSub.apply_symm_apply ⟨y, hyT⟩)
    exact mem_image.mpr ⟨x.1, hxS, hπx⟩

/-- Extremal configuration predicate `(i) ∨ (ii) ∨ (iii) ∨ (iv)` for Theorem `maintheorem`
(up to permutations of `Fin n`, with Errata 1–3 repairs). -/
def IsExtremalMainConfig {m n : ℕ} (hn : 0 < n) (R : Fin m → Finset ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) : Prop :=
  ((∀ γ : Fin m, mConfigSum m n (otherMaxMin m R γ) R γ ≤ starSumBound m n R) ∧
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin m, ℱ j = permFamily π (starFamily n hn (R j))) ∨
  (∃ γ : Fin m,
    starSumBound m n R ≤ mConfigSum m n (otherMaxMin m R γ) R γ ∧
    mConfigSum m n (otherMaxMin m R γ) R γ = mainBound m n R ∧
    ∃ π : Equiv.Perm (Fin n),
      ℱ γ = permFamily π (M1Init n (otherMaxMin m R γ) (R γ)) ∧
      ∀ α : Fin m, α ≠ γ → ℱ α = permFamily π (M2Init n (otherMaxMin m R γ) (R α))) ∨
  (n = (twoLargestMax m R).1 + (twoLargestMax m R).2 ∧ m = 2 ∧
    ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
      R i₁ = {(twoLargestMax m R).1} ∧ R i₂ = {(twoLargestMax m R).2} ∧
      ℱ i₂ ⊆ (univ : Finset (Fin n)).powersetCard (twoLargestMax m R).2 ∧
      0 < #(ℱ i₂) ∧ #(ℱ i₂) < n.choose (twoLargestMax m R).2 ∧
      ℱ i₁ = (univ : Finset (Fin n)).powersetCard (twoLargestMax m R).1 \
        (ℱ i₂).image compl) ∨
  (∃ k : ℕ, n = 2 * k ∧ 3 ≤ m ∧ (∀ j : Fin m, R j = {k}) ∧
    ∃ 𝒢 : Finset (Finset (Fin n)),
      (𝒢 : Set (Finset (Fin n))).Sized k ∧
      (𝒢 : Set (Finset (Fin n))).Intersecting ∧
      #𝒢 = (n - 1).choose (k - 1) ∧
      ∀ j : Fin m, ℱ j = 𝒢)

/-- Definitional unfolding of `IsExtremalMainConfig`. -/
theorem isExtremalMainConfig_def {m n : ℕ} (hn : 0 < n) (R : Fin m → Finset ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) :
    IsExtremalMainConfig hn R ℱ =
      (((∀ γ : Fin m, mConfigSum m n (otherMaxMin m R γ) R γ ≤ starSumBound m n R) ∧
        ∃ π : Equiv.Perm (Fin n), ∀ j : Fin m, ℱ j = permFamily π (starFamily n hn (R j))) ∨
      (∃ γ : Fin m,
        starSumBound m n R ≤ mConfigSum m n (otherMaxMin m R γ) R γ ∧
        mConfigSum m n (otherMaxMin m R γ) R γ = mainBound m n R ∧
        ∃ π : Equiv.Perm (Fin n),
          ℱ γ = permFamily π (M1Init n (otherMaxMin m R γ) (R γ)) ∧
          ∀ α : Fin m, α ≠ γ → ℱ α = permFamily π (M2Init n (otherMaxMin m R γ) (R α))) ∨
      (n = (twoLargestMax m R).1 + (twoLargestMax m R).2 ∧ m = 2 ∧
        ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
          R i₁ = {(twoLargestMax m R).1} ∧ R i₂ = {(twoLargestMax m R).2} ∧
          ℱ i₂ ⊆ (univ : Finset (Fin n)).powersetCard (twoLargestMax m R).2 ∧
          0 < #(ℱ i₂) ∧ #(ℱ i₂) < n.choose (twoLargestMax m R).2 ∧
          ℱ i₁ = (univ : Finset (Fin n)).powersetCard (twoLargestMax m R).1 \
            (ℱ i₂).image compl) ∨
      (∃ k : ℕ, n = 2 * k ∧ 3 ≤ m ∧ (∀ j : Fin m, R j = {k}) ∧
        ∃ 𝒢 : Finset (Finset (Fin n)),
          (𝒢 : Set (Finset (Fin n))).Sized k ∧
          (𝒢 : Set (Finset (Fin n))).Intersecting ∧
          #𝒢 = (n - 1).choose (k - 1) ∧
          ∀ j : Fin m, ℱ j = 𝒢)) := by rfl

/-- Unfolding equivalence for `IsExtremalMainConfig`. -/
@[grind =] theorem isExtremalMainConfig_iff {m n : ℕ} {hn : 0 < n} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} :
    IsExtremalMainConfig hn R ℱ ↔
      ((∀ γ : Fin m, mConfigSum m n (otherMaxMin m R γ) R γ ≤ starSumBound m n R) ∧
        ∃ π : Equiv.Perm (Fin n), ∀ j : Fin m, ℱ j = permFamily π (starFamily n hn (R j))) ∨
      (∃ γ : Fin m,
        starSumBound m n R ≤ mConfigSum m n (otherMaxMin m R γ) R γ ∧
        mConfigSum m n (otherMaxMin m R γ) R γ = mainBound m n R ∧
        ∃ π : Equiv.Perm (Fin n),
          ℱ γ = permFamily π (M1Init n (otherMaxMin m R γ) (R γ)) ∧
          ∀ α : Fin m, α ≠ γ → ℱ α = permFamily π (M2Init n (otherMaxMin m R γ) (R α))) ∨
      (n = (twoLargestMax m R).1 + (twoLargestMax m R).2 ∧ m = 2 ∧
        ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
          R i₁ = {(twoLargestMax m R).1} ∧ R i₂ = {(twoLargestMax m R).2} ∧
          ℱ i₂ ⊆ (univ : Finset (Fin n)).powersetCard (twoLargestMax m R).2 ∧
          0 < #(ℱ i₂) ∧ #(ℱ i₂) < n.choose (twoLargestMax m R).2 ∧
          ℱ i₁ = (univ : Finset (Fin n)).powersetCard (twoLargestMax m R).1 \
            (ℱ i₂).image compl) ∨
      (∃ k : ℕ, n = 2 * k ∧ 3 ≤ m ∧ (∀ j : Fin m, R j = {k}) ∧
        ∃ 𝒢 : Finset (Finset (Fin n)),
          (𝒢 : Set (Finset (Fin n))).Sized k ∧
          (𝒢 : Set (Finset (Fin n))).Intersecting ∧
          #𝒢 = (n - 1).choose (k - 1) ∧
          ∀ j : Fin m, ℱ j = 𝒢) := by rfl

/-- Full **Lemma `maximal-f`** equality characterization when `n > k₁ + k₂`: for
`1 ≤ l ≤ otherMaxMin m R γ`, `mConfigSum m n l R γ` achieves `max (F_γ(1)) (F_γ(\tilde{k}^γ))`
at a configuration `(M1Init n l (R γ), (M2Init n l (R α))_{α ≠ γ})` if and only if either
`F_γ(1) ≥ F_γ(\tilde{k}^γ)` and every component equals `starFamily n hn (R j)`, or
`F_γ(1) ≤ F_γ(\tilde{k}^γ)` and `l = otherMaxMin m R γ`. -/
theorem maximal_f_iff {m n l : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_strict : (twoLargestMax m R).1 + (twoLargestMax m R).2 < n) (γ : Fin m)
    (hl1 : 1 ≤ l) (hl_le : l ≤ otherMaxMin m R γ) :
    let ℱ : Fin m → Finset (Finset (Fin n)) :=
      fun j ↦ if j = γ then M1Init n l (R γ) else M2Init n l (R j)
    (mConfigSum m n l R γ =
        max (mConfigSum m n 1 R γ) (mConfigSum m n (otherMaxMin m R γ) R γ)) ↔
      ((mConfigSum m n (otherMaxMin m R γ) R γ ≤ mConfigSum m n 1 R γ ∧
          ∀ j : Fin m, ℱ j = starFamily n hn (R j)) ∨
        (mConfigSum m n 1 R γ ≤ mConfigSum m n (otherMaxMin m R γ) R γ ∧
          ℱ γ = M1Init n (otherMaxMin m R γ) (R γ) ∧
          ∀ α : Fin m, α ≠ γ → ℱ α = M2Init n (otherMaxMin m R γ) (R α))) := by
  intro ℱ
  have h1_star : mConfigSum m n 1 R γ = starSumBound m n R :=
    mConfigSum_one_eq_starSumBound hn hR γ
  have hI1 : finInitialSegment n 1 = {⟨0, hn⟩} := by
    ext x; simp only [mem_finInitialSegment, mem_singleton]
    exact ⟨fun hx ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩
  have hℱ_at_1 : l = 1 → ∀ j : Fin m, ℱ j = starFamily n hn (R j) := by
    rintro rfl j
    by_cases hj : j = γ
    · subst hj; simp only [ℱ, ite_true]
      ext A; rw [mem_M1Init, hI1, mem_starFamily]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨x, hx⟩ ↦ (mem_singleton.mp (mem_inter.mp hx).2) ▸ (mem_inter.mp hx).1,
          fun h0 ↦ ⟨⟨0, hn⟩, mem_inter.mpr ⟨h0, mem_singleton_self _⟩⟩⟩
    · simp only [ℱ, hj, ite_false]
      ext B; rw [mem_M2Init, hI1, singleton_subset_iff, mem_starFamily]
  constructor
  · intro heq
    rw [h1_star] at heq
    rcases eq_or_lt_of_le hl1 with rfl | hl_gt
    · rw [mConfigSum_one_eq_starSumBound hn hR γ] at heq
      by_cases hcmp : mConfigSum m n (otherMaxMin m R γ) R γ ≤ starSumBound m n R
      · exact Or.inl ⟨by rwa [h1_star], hℱ_at_1 rfl⟩
      · omega
    · rcases eq_or_lt_of_le hl_le with rfl | hl_lt
      · refine Or.inr ⟨by rw [h1_star]; omega, by simp [ℱ], fun α hα ↦ by simp [ℱ, hα]⟩
      · obtain ⟨hn_eq, _⟩ := (maximal_f hm hn hRne hR hn_strict.le γ hl1 hl_le).2 hl_gt hl_lt heq
        omega
  · rintro (⟨hcmp, hall⟩ | ⟨hcmp, hγ_eq, hα_eq⟩)
    · rw [max_eq_left hcmp]
      calc mConfigSum m n l R γ
          = #(ℱ γ) + ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℱ α) := by
            rw [mConfigSum_def]
            congr 1
            · simp [ℱ]
            · exact sum_congr rfl fun α hα ↦ by simp [ℱ, (mem_erase.mp hα).1]
        _ = ∑ j : Fin m, #(ℱ j) :=
            add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(ℱ j)) (mem_univ γ)
        _ = ∑ j : Fin m, #(starFamily n hn (R j)) :=
            sum_congr rfl fun j _ ↦ by rw [hall j]
        _ = starSumBound m n R := (starSumBound_eq_sum_card_starFamily hn hR).symm
        _ = mConfigSum m n 1 R γ := h1_star.symm
    · rw [max_eq_right hcmp]
      rw [mConfigSum_def, mConfigSum_def]
      have h1 : #(M1Init n l (R γ)) = #(M1Init n (otherMaxMin m R γ) (R γ)) := by
        have : ℱ γ = M1Init n l (R γ) := by simp [ℱ]
        rw [← this, hγ_eq]
      have h2 : ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(M2Init n l (R α)) =
          ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(M2Init n (otherMaxMin m R γ) (R α)) := by
        refine sum_congr rfl fun α hα ↦ ?_
        have hne := (mem_erase.mp hα).1
        have : ℱ α = M2Init n l (R α) := by simp [ℱ, hne]
        rw [← this, hα_eq α hne]
      rw [h1, h2]

end PermAndExtremalDef

/-! ### 2. Sufficiency of `(i)`–`(iv)` and structural rigidity lemmas -/

section SufficiencyAndRigidity

private lemma sum_two_fin {m : ℕ} (hm : m = 2) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (f : Fin m → ℕ) :
    ∑ j : Fin m, f j = f i₁ + f i₂ := by
  have huniv : (univ : Finset (Fin m)) = {i₁, i₂} :=
    (eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ, Fintype.card_fin, card_pair hne, hm])).symm
  rw [huniv, sum_pair hne]

/-- Sufficiency direction of `maintheorem`: every configuration satisfying `IsExtremalMainConfig`
is non-empty cross-intersecting and achieves `∑ j, #(ℱ j) = mainBound m n R`. -/
theorem maintheorem_sufficiency {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℱ : Fin m → Finset (Finset (Fin n))} (hext : IsExtremalMainConfig hn R ℱ) :
    IsNonemptyCrossIntersecting R ℱ ∧ ∑ j : Fin m, #(ℱ j) = mainBound m n R := by
  rw [isExtremalMainConfig_iff] at hext
  rcases hext with ⟨hbound_all, π, hπ⟩ | ⟨γ, hcmp, hmain_eq, π, hπγ, hπα⟩ |
    ⟨hn_eq, hm2, i₁, i₂, h₁₂, hRi₁, hRi₂, hℱi₂_sub, hℱi₂_pos, hℱi₂_lt, hℱi₁_eq⟩ |
    ⟨k, hn_2k, hm3, hRk, 𝒢, h𝒢_sz, h𝒢_int, h𝒢_card, hℱ_eq⟩
  · have hstar_valid : IsNonemptyCrossIntersecting R (fun j ↦ starFamily n hn (R j)) := by
      rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff]
      refine ⟨fun j ↦ starFamily_subset_uniformFamily n hn (R j), fun j ↦ ?_,
        fun _ _ _ A hA B hB ↦ not_disjoint_iff.mpr
          ⟨⟨0, hn⟩, (mem_starFamily.mp hA).2, (mem_starFamily.mp hB).2⟩⟩
      obtain ⟨a, ha⟩ := hRne j
      have ha_bd := mem_Icc.mp (hR j ha)
      exact ⟨finInitialSegment n a, mem_starFamily.mpr
        ⟨by rwa [card_finInitialSegment_of_le ha_bd.2],
          mem_finInitialSegment.mpr (by dsimp; omega)⟩⟩
    have hℱ_eq' : ℱ = fun j ↦ permFamily π (starFamily n hn (R j)) := funext hπ
    rw [hℱ_eq']
    refine ⟨(isNonemptyCrossIntersecting_permFamily π R _).mpr hstar_valid, ?_⟩
    have hsum : ∑ j : Fin m, #(permFamily π (starFamily n hn (R j))) = starSumBound m n R := by
      rw [starSumBound_eq_sum_card_starFamily hn hR]
      exact sum_congr rfl fun j _ ↦ card_permFamily π _
    have hsup_le : (univ.sup fun γ : Fin m ↦ mConfigSum m n (otherMaxMin m R γ) R γ) ≤
        starSumBound m n R := Finset.sup_le fun γ _ ↦ hbound_all γ
    rw [hsum, mainBound_def, max_eq_left hsup_le]
  · set kTilde := otherMaxMin m R γ
    have hk1 : 1 ≤ kTilde := one_le_otherMaxMin hm hRne hR γ
    let ℳ : Fin m → Finset (Finset (Fin n)) :=
      fun j ↦ if j = γ then M1Init n kTilde (R γ) else M2Init n kTilde (R j)
    have hℳ_valid : IsNonemptyCrossIntersecting R ℳ := by
      rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij A hA B hB ↦ ?_⟩
      · by_cases hj : j = γ
        · subst hj; simp only [ℳ, ite_true]; exact M1Init_subset_uniformFamily n kTilde (R j)
        · simp only [ℳ, hj, ite_false]; exact M2Init_subset_uniformFamily n kTilde (R j)
      · by_cases hj : j = γ
        · subst hj; simp only [ℳ, ite_true]
          obtain ⟨a, ha⟩ := hRne j
          have ha_bd := mem_Icc.mp (hR j ha)
          exact ⟨finInitialSegment n a, mem_M1Init.mpr
            ⟨by rwa [card_finInitialSegment_of_le ha_bd.2], ⟨0, hn⟩, mem_inter.mpr
              ⟨mem_finInitialSegment.mpr (by dsimp; omega),
               mem_finInitialSegment.mpr (by dsimp; omega)⟩⟩⟩
        · simp only [ℳ, hj, ite_false]
          have hb_ge : kTilde ≤ (R j).max' (hRne j) := otherMaxMin_le hRne hj
          have hb_mem := max'_mem (R j) (hRne j)
          have hb_le_n := (mem_Icc.mp (hR j hb_mem)).2
          exact ⟨finInitialSegment n ((R j).max' (hRne j)), mem_M2Init.mpr
            ⟨by rwa [card_finInitialSegment_of_le hb_le_n], finInitialSegment_mono hb_ge⟩⟩
      · rw [mem_coe] at hA hB
        by_cases hi : i = γ
        · subst hi; have hj : j ≠ i := hij.symm
          simp only [ℳ, ite_true, hj, ite_false] at hA hB
          exact crossIntersecting_M1Init_M2Init n kTilde (R i) (R j) hA hB
        · by_cases hj : j = γ
          · subst hj; simp only [ℳ, hi, ite_false, ite_true] at hA hB
            exact fun hdisj ↦ crossIntersecting_M1Init_M2Init n kTilde (R j) (R i) hB hA hdisj.symm
          · simp only [ℳ, hi, hj, ite_false] at hA hB
            exact not_disjoint_iff.mpr ⟨⟨0, hn⟩,
              (mem_M2Init.mp hA).2 (mem_finInitialSegment.mpr (by dsimp; omega)),
              (mem_M2Init.mp hB).2 (mem_finInitialSegment.mpr (by dsimp; omega))⟩
    have hℱ_eq' : ℱ = fun j ↦ permFamily π (ℳ j) := by
      ext j A; by_cases hj : j = γ
      · subst hj; simp [ℳ, hπγ]
      · simp [ℳ, hj, hπα j hj]
    rw [hℱ_eq']
    refine ⟨(isNonemptyCrossIntersecting_permFamily π R ℳ).mpr hℳ_valid, ?_⟩
    rw [← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(permFamily π (ℳ j))) (mem_univ γ),
      ← hmain_eq, mConfigSum_def]
    congr 1
    · simp [ℳ]
    · exact sum_congr rfl fun α hα ↦ by simp [ℳ, (mem_erase.mp hα).1]
  · set k₁ := (twoLargestMax m R).1
    set k₂ := (twoLargestMax m R).2
    have hk₁_bd := mem_Icc.mp (hR i₁ (hRi₁ ▸ mem_singleton_self k₁))
    have hk₂_bd := mem_Icc.mp (hR i₂ (hRi₂ ▸ mem_singleton_self k₂))
    have himg_sub : (ℱ i₂).image compl ⊆ (univ : Finset (Fin n)).powersetCard k₁ := by
      intro C hC
      rcases mem_image.mp hC with ⟨B, hB, rfl⟩
      have hBk₂ := mem_powersetCard_univ.mp (hℱi₂_sub hB)
      exact mem_powersetCard_univ.mpr (by rw [card_compl, Fintype.card_fin, hBk₂]; omega)
    have himg_card : #((ℱ i₂).image compl) = #(ℱ i₂) :=
      card_image_of_injective _ compl_involutive.injective
    have hℱi₁_card : #(ℱ i₁) = n.choose k₁ - #(ℱ i₂) := by
      rw [hℱi₁_eq, card_sdiff_of_subset himg_sub, card_powersetCard, card_univ,
        Fintype.card_fin, himg_card]
    have hchoose_symm : n.choose k₁ = n.choose k₂ := by
      rw [← Nat.choose_symm hk₂_bd.2, show n - k₂ = k₁ by omega]
    have hℱi₁_pos : 0 < #(ℱ i₁) := by omega
    have hvalid : IsNonemptyCrossIntersecting R ℱ := by
      rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
      have hall_idx : ∀ j : Fin m, j = i₁ ∨ j = i₂ := by
        intro j; by_contra! hne
        have hc : #({j, i₁, i₂} : Finset (Fin m)) = 3 := by
          rw [card_insert_of_notMem (by simp [hne.1, hne.2]), card_pair h₁₂]
        have hle := card_le_univ ({j, i₁, i₂} : Finset (Fin m))
        rw [hc, Fintype.card_fin] at hle; omega
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun a b hab A hA B hB hdisj ↦ ?_⟩
      · rcases hall_idx j with rfl | rfl
        · rw [hRi₁, uniformFamily_singleton, hℱi₁_eq]; exact sdiff_subset
        · rw [hRi₂, uniformFamily_singleton]; exact hℱi₂_sub
      · rcases hall_idx j with rfl | rfl
        · exact card_pos.mp hℱi₁_pos
        · exact card_pos.mp hℱi₂_pos
      · rw [mem_coe] at hA hB
        rcases hall_idx a with rfl | rfl <;> rcases hall_idx b with rfl | rfl
        · exact hab rfl
        · rw [hℱi₁_eq, mem_sdiff] at hA
          apply hA.2; refine mem_image.mpr ⟨B, hB, ?_⟩
          have hsub : A ⊆ Bᶜ := fun x hxA ↦ mem_compl.mpr (disjoint_left.mp hdisj hxA)
          have hAc := mem_powersetCard_univ.mp hA.1
          have hBc := mem_powersetCard_univ.mp (hℱi₂_sub hB)
          exact (eq_of_subset_of_card_le hsub
            (by rw [card_compl, Fintype.card_fin, hAc, hBc]; omega)).symm
        · rw [hℱi₁_eq, mem_sdiff] at hB
          apply hB.2; refine mem_image.mpr ⟨A, hA, ?_⟩
          have hsub : B ⊆ Aᶜ := fun x hxB ↦ mem_compl.mpr (disjoint_right.mp hdisj hxB)
          have hBc := mem_powersetCard_univ.mp hB.1
          have hAc := mem_powersetCard_univ.mp (hℱi₂_sub hA)
          exact (eq_of_subset_of_card_le hsub
            (by rw [card_compl, Fintype.card_fin, hBc, hAc]; omega)).symm
        · exact hab rfl
    have hsum_nk₁ : ∑ j : Fin m, #(ℱ j) = n.choose k₁ := by
      rw [sum_two_fin hm2 h₁₂, hℱi₁_card]; omega
    have hstar_eq : starSumBound m n R = n.choose k₁ := by
      rw [starSumBound_def, sum_two_fin hm2 h₁₂, hRi₁, hRi₂, sum_singleton, sum_singleton]
      have hsymm : (n - 1).choose (k₂ - 1) = (n - 1).choose k₁ := by
        rw [← Nat.choose_symm (by omega : k₂ - 1 ≤ n - 1), show n - 1 - (k₂ - 1) = k₁ by omega]
      rw [hsymm]
      simpa [show n - 1 + 1 = n by omega, Nat.sub_add_cancel hk₁_bd.1] using
        (Nat.choose_succ_succ (n - 1) (k₁ - 1)).symm
    have hpair_univ : ∀ x : Fin m, x = i₁ ∨ x = i₂ := by
      intro x; by_contra! hne
      have hc : #({x, i₁, i₂} : Finset (Fin m)) = 3 := by
        rw [card_insert_of_notMem (by simp [hne.1, hne.2]), card_pair h₁₂]
      have hle := card_le_univ ({x, i₁, i₂} : Finset (Fin m))
      rw [hc, Fintype.card_fin] at hle; omega
    have hmain_eq : mainBound m n R = starSumBound m n R := by
      rw [mainBound_def, max_eq_left]
      refine Finset.sup_le fun γ _ ↦ ?_
      rcases hpair_univ γ with hγ1 | hγ2
      · rw [hγ1]
        have hother : otherMaxMin m R i₁ = k₂ := by
          obtain ⟨j, hji₁, hj⟩ := exists_eq_otherMaxMin hm hRne i₁
          have hji₂ : j = i₂ := (hpair_univ j).resolve_left hji₁
          have hRj : R j = {k₂} := hji₂ ▸ hRi₂
          rw [← hj]; simp [hRj]
        have herase : (univ : Finset (Fin m)).erase i₁ = {i₂} := by
          ext x; simp only [mem_erase, mem_univ, and_true, mem_singleton]
          exact ⟨fun h ↦ (hpair_univ x).resolve_left h, fun h ↦ h ▸ h₁₂.symm⟩
        rw [hother, mConfigSum_eq_sum_choose hk₂_bd.2, hRi₁, sum_singleton, herase, sum_singleton,
          hRi₂, sum_singleton, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right,
          show n - k₂ = k₁ by omega, Nat.choose_self, hstar_eq]
        omega
      · rw [hγ2]
        have hother : otherMaxMin m R i₂ = k₁ := by
          obtain ⟨j, hji₂, hj⟩ := exists_eq_otherMaxMin hm hRne i₂
          have hji₁ : j = i₁ := (hpair_univ j).resolve_right hji₂
          have hRj : R j = {k₁} := hji₁ ▸ hRi₁
          rw [← hj]; simp [hRj]
        have herase : (univ : Finset (Fin m)).erase i₂ = {i₁} := by
          ext x; simp only [mem_erase, mem_univ, and_true, mem_singleton]
          exact ⟨fun h ↦ (hpair_univ x).resolve_right h, fun h ↦ h ▸ h₁₂⟩
        rw [hother, mConfigSum_eq_sum_choose hk₁_bd.2, hRi₂, sum_singleton, herase, sum_singleton,
          hRi₁, sum_singleton, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right,
          show n - k₁ = k₂ by omega, Nat.choose_self, hstar_eq]
        omega
    exact ⟨hvalid, hsum_nk₁.trans (hstar_eq.symm.trans hmain_eq.symm)⟩
  · have hk_bd := mem_Icc.mp (hR ⟨0, by omega⟩ (hRk _ ▸ mem_singleton_self k))
    have h𝒢_pos : 0 < #𝒢 := by rw [h𝒢_card]; exact Nat.choose_pos (by omega)
    have hvalid : IsNonemptyCrossIntersecting R ℱ := by
      rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j _ A hA B hB ↦ ?_⟩
      · rw [hℱ_eq j, hRk j, uniformFamily_singleton]
        exact fun A hA ↦ mem_powersetCard_univ.mpr (h𝒢_sz hA)
      · rw [hℱ_eq j]; exact card_pos.mp h𝒢_pos
      · rw [mem_coe, hℱ_eq i] at hA; rw [mem_coe, hℱ_eq j] at hB
        exact h𝒢_int hA hB
    have hsum_eq : ∑ j : Fin m, #(ℱ j) = starSumBound m n R := by
      rw [starSumBound_def]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hℱ_eq j, hRk j, sum_singleton, h𝒢_card]
    have hmain_eq : mainBound m n R = starSumBound m n R := by
      rw [mainBound_def, max_eq_left]
      refine Finset.sup_le fun γ _ ↦ ?_
      have hother_eq : otherMaxMin m R γ = k := by
        obtain ⟨j, hjγ, hj⟩ := exists_eq_otherMaxMin hm hRne γ
        rw [← hj]; simp [hRk j]
      rw [hother_eq]
      rcases eq_or_lt_of_le hk_bd.1 with rfl | hk2
      · rw [mConfigSum_one_eq_starSumBound hn hR γ]
      · exact (mConfigSum_lt_starSumBound_of_add_eq hm hRne hR hn_k
          (show (if γ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩) ≠ γ by
            split_ifs with h <;> intro heq
            · rw [h] at heq
              have hv := Fin.ext_iff.mp heq; dsimp at hv; omega
            · exact h heq.symm)
          (hRk γ) (by rw [hRk]; exact mem_singleton_self k) (by omega) hk2 le_rfl
          (fun h ↦ by omega)).le
    exact ⟨hvalid, hsum_eq.trans hmain_eq.symm⟩

/-- **Rigidity for Case `(iv)` (`m ≥ 3`, `n = 2k`, `∀ j, R j = {k}`)**: any non-empty
cross-intersecting sequence `ℱ` attaining `∑ j, #(ℱ j) = m * (n - 1).choose (k - 1)` is constant
(`∀ j, ℱ j = 𝒢`) for a `k`-uniform intersecting family `𝒢` of size `(n - 1).choose (k - 1)`. -/
theorem rigidity_case_iv {m n k : ℕ} (hm3 : 3 ≤ m) (hk1 : 1 ≤ k) (hn_2k : n = 2 * k)
    {R : Fin m → Finset ℕ} (hRk : ∀ j : Fin m, R j = {k})
    {ℱ : Fin m → Finset (Finset (Fin n))} (hℱ : IsNonemptyCrossIntersecting R ℱ)
    (hsum : ∑ j : Fin m, #(ℱ j) = m * (n - 1).choose (k - 1)) :
    ∃ 𝒢 : Finset (Finset (Fin n)),
      (𝒢 : Set (Finset (Fin n))).Sized k ∧
      (𝒢 : Set (Finset (Fin n))).Intersecting ∧
      #𝒢 = (n - 1).choose (k - 1) ∧
      ∀ j : Fin m, ℱ j = 𝒢 := by
  have hc_choose : n.choose k = 2 * (n - 1).choose (k - 1) := by
    have hsymm : (n - 1).choose k = (n - 1).choose (k - 1) := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 1), show n - 1 - (k - 1) = k by omega]
    have hp : n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
      simpa [show n - 1 + 1 = n by omega, Nat.sub_add_cancel hk1] using
        Nat.choose_succ_succ (n - 1) (k - 1)
    omega
  have hsub_pow : ∀ j : Fin m, ℱ j ⊆ (univ : Finset (Fin n)).powersetCard k := fun j ↦ by
    have h := hℱ.subset j; rwa [hRk j, uniformFamily_singleton] at h
  have hsz : ∀ j : Fin m, (ℱ j : Set (Finset (Fin n))).Sized k := fun j A hA ↦
    mem_powersetCard_univ.mp (hsub_pow j hA)
  have hcompl_sub : ∀ i j : Fin m, i ≠ j →
      ℱ i ⊆ (univ : Finset (Fin n)).powersetCard k \ (ℱ j).image compl := by
    intro i j hij A hA
    refine mem_sdiff.mpr ⟨hsub_pow i hA, fun hmem ↦ ?_⟩
    rcases mem_image.mp hmem with ⟨B, hB, hBc⟩
    exact hℱ.crossIntersecting_of_ne hij hA hB (hBc ▸ disjoint_compl_left)
  have hpair_le : ∀ i j : Fin m, i ≠ j → #(ℱ i) + #(ℱ j) ≤ 2 * (n - 1).choose (k - 1) := by
    intro i j hij
    have himg_sub : (ℱ j).image compl ⊆ (univ : Finset (Fin n)).powersetCard k := by
      intro C hC; rcases mem_image.mp hC with ⟨B, hB, rfl⟩
      exact mem_powersetCard_univ.mpr
        (by rw [card_compl, Fintype.card_fin, hsz j hB]; omega)
    have himg_le : #((ℱ j).image compl) ≤ #((univ : Finset (Fin n)).powersetCard k) :=
      card_le_card himg_sub
    rw [card_powersetCard, card_univ, Fintype.card_fin,
      card_image_of_injective _ compl_involutive.injective, hc_choose] at himg_le
    have hle := card_le_card (hcompl_sub i j hij)
    rw [card_sdiff_of_subset himg_sub, card_powersetCard, card_univ, Fintype.card_fin,
      card_image_of_injective _ compl_involutive.injective, hc_choose] at hle
    omega
  have hcard_each : ∀ j : Fin m, #(ℱ j) = (n - 1).choose (k - 1) := by
    let cyc : Fin m → Fin m := fun j ↦ ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hcyc_bij : Function.Bijective cyc := by
      refine (Fintype.bijective_iff_injective_and_card cyc).mpr ⟨fun a b hab ↦ ?_, rfl⟩
      have heq := Fin.ext_iff.mp hab; dsimp [cyc] at heq
      have ha := a.isLt; have hb := b.isLt
      by_cases ha1 : a.val + 1 < m <;> by_cases hb1 : b.val + 1 < m
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; exact Fin.ext (by omega)
      · have hbm : b.val + 1 = m := by omega
        rw [Nat.mod_eq_of_lt ha1, hbm, Nat.mod_self] at heq; omega
      · have ham : a.val + 1 = m := by omega
        rw [ham, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
      · exact Fin.ext (by omega)
    have hcyc_ne : ∀ i : Fin m, i ≠ cyc i := by
      intro i heq; have h := Fin.ext_iff.mp heq; dsimp [cyc] at h
      have hi := i.isLt
      by_cases hi1 : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hi1] at h; omega
      · have him : i.val + 1 = m := by omega
        rw [him, Nat.mod_self] at h; omega
    have hsum_cyc : ∑ i : Fin m, #(ℱ (cyc i)) = ∑ i : Fin m, #(ℱ i) :=
      Fintype.sum_bijective cyc hcyc_bij _ _ fun _ ↦ rfl
    have htot_eq : ∑ i : Fin m, (#(ℱ i) + #(ℱ (cyc i))) =
        ∑ i : Fin m, 2 * (n - 1).choose (k - 1) := by
      rw [sum_add_distrib, hsum_cyc, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hall_pair : ∀ i : Fin m, #(ℱ i) + #(ℱ (cyc i)) = 2 * (n - 1).choose (k - 1) := by
      intro i; by_contra hne
      have hlt_i : #(ℱ i) + #(ℱ (cyc i)) < 2 * (n - 1).choose (k - 1) :=
        lt_of_le_of_ne (hpair_le i (cyc i) (hcyc_ne i)) hne
      have hlt_sum := sum_lt_sum (fun x _ ↦ hpair_le x (cyc x) (hcyc_ne x)) ⟨i, mem_univ i, hlt_i⟩
      omega
    have hall_le : ∀ x : Fin m, #(ℱ x) ≤ (n - 1).choose (k - 1) := by
      intro x
      let x1 : Fin m := ⟨(x.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let x2 : Fin m := ⟨(x.val + 2) % m, Nat.mod_lt _ (by omega)⟩
      have hx_x1 : #(ℱ x) + #(ℱ x1) = 2 * (n - 1).choose (k - 1) := hall_pair x
      have hx1_x2 : #(ℱ x1) + #(ℱ x2) = 2 * (n - 1).choose (k - 1) := by
        have h := hall_pair x1
        have hmod : ((x.val + 1) % m + 1) % m = (x.val + 2) % m := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hc_eq : cyc x1 = x2 := Fin.ext hmod
        rwa [hc_eq] at h
      have hx_ne_x2 : x ≠ x2 := by
        intro heq; have h := Fin.ext_iff.mp heq; dsimp [x2] at h
        have hx_lt := x.isLt
        by_cases h1 : x.val + 2 < m
        · rw [Nat.mod_eq_of_lt h1] at h; omega
        · have hlt2m : x.val + 2 - m < m := by omega
          have hmod' : (x.val + 2) % m = x.val + 2 - m := by
            conv_lhs => rw [show x.val + 2 = (x.val + 2 - m) + m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2m]
          rw [hmod'] at h; omega
      have hx_x2_le := hpair_le x x2 hx_ne_x2
      omega
    intro j
    by_contra hne_j
    have hlt_j : #(ℱ j) < (n - 1).choose (k - 1) := lt_of_le_of_ne (hall_le j) hne_j
    have hlt_tot : ∑ x : Fin m, #(ℱ x) < m * (n - 1).choose (k - 1) := by
      calc ∑ x : Fin m, #(ℱ x)
          < ∑ _ : Fin m, (n - 1).choose (k - 1) :=
            sum_lt_sum (fun x _ ↦ hall_le x) ⟨j, mem_univ j, hlt_j⟩
        _ = m * (n - 1).choose (k - 1) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have heq_sdiff : ∀ i j : Fin m, i ≠ j →
      ℱ i = (univ : Finset (Fin n)).powersetCard k \ (ℱ j).image compl := by
    intro i j hij
    have himg_sub : (ℱ j).image compl ⊆ (univ : Finset (Fin n)).powersetCard k := by
      intro C hC; rcases mem_image.mp hC with ⟨B, hB, rfl⟩
      exact mem_powersetCard_univ.mpr (by rw [card_compl, Fintype.card_fin, hsz j hB]; omega)
    refine eq_of_subset_of_card_le (hcompl_sub i j hij) ?_
    rw [card_sdiff_of_subset himg_sub, card_powersetCard, card_univ, Fintype.card_fin,
      card_image_of_injective _ compl_involutive.injective, hc_choose, hcard_each i, hcard_each j]
    omega
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have hv := Fin.ext_iff.mp h; dsimp [i₀, i₁] at hv; omega
  have h02 : i₀ ≠ i₂ := fun h ↦ by have hv := Fin.ext_iff.mp h; dsimp [i₀, i₂] at hv; omega
  have h12 : i₁ ≠ i₂ := fun h ↦ by have hv := Fin.ext_iff.mp h; dsimp [i₁, i₂] at hv; omega
  have hall_eq : ∀ j : Fin m, ℱ j = ℱ i₀ := by
    intro j
    by_cases hj0 : j = i₀
    · rw [hj0]
    · by_cases hj1 : j = i₁
      · rw [hj1, heq_sdiff i₁ i₂ h12, ← heq_sdiff i₀ i₂ h02]
      · rw [heq_sdiff j i₁ hj1, ← heq_sdiff i₀ i₁ h01]
  refine ⟨ℱ i₀, hsz i₀, ?_, hcard_each i₀, hall_eq⟩
  intro A hA B hB
  rw [← hall_eq i₁] at hB
  exact hℱ.crossIntersecting_of_ne h01 hA hB

/-- **Rigidity for Case `(iii)` (`m = 2`, `n = k₁ + k₂`, `R i₁ = {k₁}`, `R i₂ = {k₂}`)**: any
non-empty cross-intersecting sequence `ℱ` attaining `∑ j, #(ℱ j) = mainBound m n R` satisfies
`0 < #(ℱ i₂) < n.choose k₂` and `ℱ i₁ = powersetCard k₁ \ (ℱ i₂).image compl`. -/
theorem rigidity_case_iii {m n : ℕ} (hm2 : m = 2)
    {R : Fin m → Finset ℕ} (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_eq : n = (twoLargestMax m R).1 + (twoLargestMax m R).2)
    {i₁ i₂ : Fin m} (h₁₂ : i₁ ≠ i₂)
    (hRi₁ : R i₁ = {(twoLargestMax m R).1}) (hRi₂ : R i₂ = {(twoLargestMax m R).2})
    {ℱ : Fin m → Finset (Finset (Fin n))} (hℱ : IsNonemptyCrossIntersecting R ℱ)
    (hsum : ∑ j : Fin m, #(ℱ j) = mainBound m n R) :
    ℱ i₂ ⊆ (univ : Finset (Fin n)).powersetCard (twoLargestMax m R).2 ∧
      0 < #(ℱ i₂) ∧ #(ℱ i₂) < n.choose (twoLargestMax m R).2 ∧
      ℱ i₁ = (univ : Finset (Fin n)).powersetCard (twoLargestMax m R).1 \
        (ℱ i₂).image compl := by
  set k₁ := (twoLargestMax m R).1
  set k₂ := (twoLargestMax m R).2
  have hk₁_bd := mem_Icc.mp (hR i₁ (hRi₁ ▸ mem_singleton_self k₁))
  have hk₂_bd := mem_Icc.mp (hR i₂ (hRi₂ ▸ mem_singleton_self k₂))
  have hsub₁ : ℱ i₁ ⊆ (univ : Finset (Fin n)).powersetCard k₁ := by
    have h := hℱ.subset i₁; rwa [hRi₁, uniformFamily_singleton] at h
  have hsub₂ : ℱ i₂ ⊆ (univ : Finset (Fin n)).powersetCard k₂ := by
    have h := hℱ.subset i₂; rwa [hRi₂, uniformFamily_singleton] at h
  have himg_sub : (ℱ i₂).image compl ⊆ (univ : Finset (Fin n)).powersetCard k₁ := by
    intro C hC; rcases mem_image.mp hC with ⟨B, hB, rfl⟩
    exact mem_powersetCard_univ.mpr
      (by rw [card_compl, Fintype.card_fin, mem_powersetCard_univ.mp (hsub₂ hB)]; omega)
  have hcompl_sub : ℱ i₁ ⊆ (univ : Finset (Fin n)).powersetCard k₁ \ (ℱ i₂).image compl := by
    intro A hA
    refine mem_sdiff.mpr ⟨hsub₁ hA, fun hmem ↦ ?_⟩
    rcases mem_image.mp hmem with ⟨B, hB, hBc⟩
    exact hℱ.crossIntersecting_of_ne h₁₂ hA hB (hBc ▸ disjoint_compl_left)
  have hstar_eq : starSumBound m n R = n.choose k₁ := by
    rw [starSumBound_def, sum_two_fin hm2 h₁₂, hRi₁, hRi₂, sum_singleton, sum_singleton]
    have hsymm : (n - 1).choose (k₂ - 1) = (n - 1).choose k₁ := by
      rw [← Nat.choose_symm (by omega : k₂ - 1 ≤ n - 1), show n - 1 - (k₂ - 1) = k₁ by omega]
    rw [hsymm]
    simpa [show n - 1 + 1 = n by omega, Nat.sub_add_cancel hk₁_bd.1] using
      (Nat.choose_succ_succ (n - 1) (k₁ - 1)).symm
  have hsum_ge : n.choose k₁ ≤ #(ℱ i₁) + #(ℱ i₂) := by
    have hle_mb := starSumBound_le_mainBound m n R
    have hs2 := sum_two_fin hm2 h₁₂ (fun j ↦ #(ℱ j))
    omega
  have hsdiff_card : #((univ : Finset (Fin n)).powersetCard k₁ \ (ℱ i₂).image compl) =
      n.choose k₁ - #(ℱ i₂) := by
    rw [card_sdiff_of_subset himg_sub, card_powersetCard, card_univ, Fintype.card_fin,
      card_image_of_injective _ compl_involutive.injective]
  have hle_sdiff := card_le_card hcompl_sub
  rw [hsdiff_card] at hle_sdiff
  have hpos₁ : 0 < #(ℱ i₁) := (hℱ.nonempty i₁).card_pos
  have hpos₂ : 0 < #(ℱ i₂) := (hℱ.nonempty i₂).card_pos
  have hchoose_symm : n.choose k₁ = n.choose k₂ := by
    rw [← Nat.choose_symm hk₂_bd.2, show n - k₂ = k₁ by omega]
  have hlt₂ : #(ℱ i₂) < n.choose k₂ := by omega
  refine ⟨hsub₂, hpos₂, hlt₂, eq_of_subset_of_card_le hcompl_sub ?_⟩
  rw [hsdiff_card]; omega

/-- **Rigidity for Case `(ii)` (`l = otherMaxMin m R γ`)**: if `ℱ` is non-empty
cross-intersecting with `#(ℱ γ) = #(M1Init n (otherMaxMin m R γ) (R γ))` and
`#(ℱ α) = #(M2Init n (otherMaxMin m R γ) (R α))` for all `α ≠ γ`, then `ℱ` is a ground-set
permutation of `(M1Init, M2Init)`. -/
theorem rigidity_case_ii {m n : ℕ} (hm : 2 ≤ m)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {γ : Fin m} {ℱ : Fin m → Finset (Finset (Fin n))}
    (hℱ : IsNonemptyCrossIntersecting R ℱ)
    (hcard_γ : #(ℱ γ) = #(M1Init n (otherMaxMin m R γ) (R γ)))
    (hcard_α : ∀ α : Fin m, α ≠ γ → #(ℱ α) = #(M2Init n (otherMaxMin m R γ) (R α))) :
    ∃ π : Equiv.Perm (Fin n),
      ℱ γ = permFamily π (M1Init n (otherMaxMin m R γ) (R γ)) ∧
      ∀ α : Fin m, α ≠ γ → ℱ α = permFamily π (M2Init n (otherMaxMin m R γ) (R α)) := by
  set l := otherMaxMin m R γ
  have hln : l ≤ n := by
    obtain ⟨a₀, ha₀⟩ := hRne γ
    have := (mem_Icc.mp (hR γ ha₀)).1
    have := (add_otherMaxMin_le_twoLargestMax hm hRne ha₀).trans hn_k
    omega
  obtain ⟨α₀, hα₀γ, hα₀_max⟩ := exists_eq_otherMaxMin hm hRne γ
  have hcard_α₀_one : #(ℱ α₀) = 1 := by
    rw [hcard_α α₀ hα₀γ, card_M2Init hln, ← add_sum_erase (R α₀) _ (max'_mem (R α₀) (hRne α₀))]
    have hhead : (if l ≤ (R α₀).max' (hRne α₀) then
        (n - l).choose ((R α₀).max' (hRne α₀) - l) else 0) = 1 := by
      rw [hα₀_max, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right]
    have htail : ∑ b ∈ (R α₀).erase ((R α₀).max' (hRne α₀)),
        (if l ≤ b then (n - l).choose (b - l) else 0) = 0 := by
      refine sum_eq_zero fun b hb ↦ ?_
      have hne := (mem_erase.mp hb).1
      have hle := le_max' (R α₀) b (mem_of_mem_erase hb)
      rw [ite_eq_right (by omega)]
    rw [hhead, htail, add_zero]
  obtain ⟨K, hℱα₀_eq⟩ := card_eq_one.mp hcard_α₀_one
  have hK_mem : K ∈ ℱ α₀ := hℱα₀_eq ▸ mem_singleton_self K
  have hKR : #K ∈ R α₀ := mem_uniformFamily.mp (hℱ.subset α₀ hK_mem)
  have hK_le_l : #K ≤ l := (le_max' (R α₀) #K hKR).trans_eq hα₀_max
  have hℱγ_sub_K : ℱ γ ⊆ M1Family n (R γ) K := by
    intro A hA
    have hnd := hℱ.crossIntersecting_of_ne hα₀γ.symm hA hK_mem
    exact mem_M1Family.mpr ⟨mem_uniformFamily.mp (hℱ.subset γ hA),
      not_disjoint_iff_nonempty_inter.mp hnd⟩
  have hK_card_eq : #K = l := by
    by_contra hne
    have hlt_K : #K < l := lt_of_le_of_ne hK_le_l hne
    obtain ⟨a, ha⟩ := hRne γ
    have ha_bd := mem_Icc.mp (hR γ ha)
    have hal : a + l ≤ n := (add_otherMaxMin_le_twoLargestMax hm hRne ha).trans hn_k
    have hstrict_a : n.choose a - (n - #K).choose a < n.choose a - (n - l).choose a := by
      have hpos : 0 < (n - l).choose (a - 1) := Nat.choose_pos (by omega)
      have hlt_ch : (n - l).choose a < (n - #K).choose a := by
        calc (n - l).choose a
            < (n - l + 1).choose a := by
              have hp : (n - l + 1).choose a = (n - l).choose (a - 1) + (n - l).choose a := by
                simpa [Nat.sub_add_cancel ha_bd.1] using Nat.choose_succ_succ (n - l) (a - 1)
              omega
          _ ≤ (n - #K).choose a := Nat.choose_le_choose a (by omega)
      have hle_n : (n - #K).choose a ≤ n.choose a := Nat.choose_le_choose a (Nat.sub_le n #K)
      omega
    have hlt_sum : #(M1Family n (R γ) K) < #(M1Init n l (R γ)) := by
      rw [card_M1Family, card_M1Init hln]
      exact sum_lt_sum (fun a' _ ↦ by
          have hle := Nat.choose_le_choose a' (by omega : n - l ≤ n - #K); omega)
        ⟨a, ha, hstrict_a⟩
    have hle_γ := card_le_card hℱγ_sub_K
    omega
  have hℱγ_eq : ℱ γ = M1Family n (R γ) K :=
    eq_of_subset_of_card_le hℱγ_sub_K
      (by rw [card_M1Family, hK_card_eq, ← card_M1Init hln, hcard_γ])
  have hℱα_eq : ∀ α : Fin m, α ≠ γ → ℱ α = M2Family n (R α) K := by
    intro α hαγ
    have hsub_M2 : ℱ α ⊆ M2Family n (R α) K := by
      intro B hB
      have hBR := mem_uniformFamily.mp (hℱ.subset α hB)
      refine mem_M2Family.mpr ⟨hBR, fun x hxK ↦ ?_⟩
      by_contra hxB
      set a_max := (R γ).max' (hRne γ)
      have ha_mem := max'_mem (R γ) (hRne γ)
      have ha_bd := mem_Icc.mp (hR γ ha_mem)
      have hab : a_max + #B ≤ n :=
        (Nat.add_le_add le_rfl (le_max' (R α) #B hBR)).trans
          ((max'_add_max'_le_twoLargestMax hm hRne hαγ.symm).trans hn_k)
      have hrem : a_max - 1 ≤ #(((univ : Finset (Fin n)).erase x) \ B) := by
        rw [card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ B, hxB⟩),
          card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq hrem
      have hxT : x ∉ T := fun h ↦ notMem_erase _ _ (mem_sdiff.mp (hT_sub h)).1
      set A := insert x T
      have hA_card : #A = a_max := by
        rw [card_insert_of_notMem hxT, hT_card, Nat.sub_add_cancel ha_bd.1]
      have hA_mem : A ∈ ℱ γ := by
        rw [hℱγ_eq, mem_M1Family]
        exact ⟨hA_card ▸ ha_mem, x, mem_inter.mpr ⟨mem_insert_self x T, hxK⟩⟩
      have hdisj : Disjoint A B := disjoint_left.mpr fun z hzA hzB ↦
        (mem_insert.mp hzA).elim (fun hzx ↦ hxB (hzx ▸ hzB))
          fun hzT ↦ (mem_sdiff.mp (hT_sub hzT)).2 hzB
      exact hℱ.crossIntersecting_of_ne hαγ.symm hA_mem hB hdisj
    exact eq_of_subset_of_card_le hsub_M2
      (by rw [card_M2Family, hK_card_eq, ← card_M2Init hln, hcard_α α hαγ])
  obtain ⟨π, hπ_img⟩ := exists_perm_image_eq (S := finInitialSegment n l) (T := K)
    (by rw [card_finInitialSegment_of_le hln, hK_card_eq])
  refine ⟨π, ?_, fun α hαγ ↦ ?_⟩
  · rw [M1Init_def, permFamily_M1Family, hπ_img, hℱγ_eq]
  · rw [M2Init_def, permFamily_M2Family, hπ_img, hℱα_eq α hαγ]

end SufficiencyAndRigidity

end Papers.arxiv_2411_18426
end
