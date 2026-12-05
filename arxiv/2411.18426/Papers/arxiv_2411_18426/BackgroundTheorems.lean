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

public import PaperLib.Combinatorics.SetFamily.ErdosKoRado
public import PaperLib.Combinatorics.SetFamily.HiltonMilner
public import PaperLib.Combinatorics.SetFamily.LovaszShadow
public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Background Theorems on Intersecting and Cross-Intersecting Set Families

This module formalizes the three classical intersecting and cross-intersecting set-family
results cited in the introduction of Jia, Xiang, Xiao, and Zhang,
"Non-uniform Cross-intersecting Families" (`arXiv:2411.18426`), under standard Lean axioms:

1. **Erdős–Ko–Rado theorem**:
   - `Papers.arxiv_2411_18426.erdosKoRado_bound`: any `k`-uniform intersecting family `ℱ` on
     `Fin n` with `1 ≤ k` and `2 * k ≤ n` satisfies `#ℱ ≤ (n - 1).choose (k - 1)`.
   - `Papers.arxiv_2411_18426.erdosKoRado_eq_iff`: for `1 ≤ k` and `2 * k < n`, equality holds
     if and only if `ℱ` is a principal `k`-star `{A ∈ univ.powersetCard k | a ∈ A}` for some
     `a : Fin n`.
2. **Hilton–Milner cross-intersecting sum theorem**:
   - `Papers.arxiv_2411_18426.hiltonMilner_crossIntersecting_sum`: any nonempty `k`-uniform
     cross-intersecting families `ℱ₁, ℱ₂` on `Fin n` with `1 ≤ k` and `2 * k ≤ n` satisfy
     `#ℱ₁ + #ℱ₂ ≤ 1 + n.choose k - (n - k).choose k`.
   - `Papers.arxiv_2411_18426.hiltonMilner_crossIntersecting_attainment`: explicit attainment by
     `{finInitialSegment n k}` and
     `{F ∈ univ.powersetCard k | (F ∩ finInitialSegment n k).Nonempty}`.
3. **Borg–Feghali non-uniform cross-intersecting sum theorem**:
   - `Papers.arxiv_2411_18426.borgFeghali_crossIntersecting_sum`: for `1 ≤ n` and `1 ≤ r ≤ s`,
     nonempty cross-intersecting families `ℱ₁, ℱ₂` on `Fin n` whose members have sizes in
     `[1, r]` and `[1, s]` respectively satisfy
     `#ℱ₁ + #ℱ₂ ≤ 1 + ∑ i ∈ Finset.Icc 1 s, (n.choose i - (n - r).choose i)`.
   - `Papers.arxiv_2411_18426.borgFeghali_crossIntersecting_attainment`: explicit attainment for
     `r ≤ n` by `{finInitialSegment n r}` and
     `{B ∈ univ | 1 ≤ #B ∧ #B ≤ s ∧ (B ∩ finInitialSegment n r).Nonempty}`.

## Source correspondence

From `main.tex` (Section 1, Introduction):
- `\cite{erdos1961intersection}`: `erdosKoRado_bound`, `erdosKoRado_eq_iff`.
- `\cite{hilton1967some}`: `hiltonMilner_crossIntersecting_sum`,
  `hiltonMilner_crossIntersecting_attainment`.
- `\cite{borg2022maximum}`: `borgFeghali_crossIntersecting_sum`,
  `borgFeghali_crossIntersecting_attainment`.
-/

@[expose] public section

open Finset PaperLib
open scoped FinsetFamily

namespace Papers.arxiv_2411_18426

/-! ### 1. The Erdős–Ko–Rado theorem and extremal star characterization -/

/-- **Erdős–Ko–Rado Cardinality Bound**: if `1 ≤ k`, `2 * k ≤ n`, and
`ℱ : Finset (Finset (Fin n))` is `k`-uniform and intersecting, then
`#ℱ ≤ (n - 1).choose (k - 1)`. -/
theorem erdosKoRado_bound {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (ℱ : Finset (Finset (Fin n))) (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    #ℱ ≤ (n - 1).choose (k - 1) := by
  simpa using Finset.card_le_choose_pred_of_sized_intersecting hk (by simpa using h2k) hsz hint

private lemma erdosKoRado_eq_iff_k_one {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) (hsz : (ℱ : Set (Finset (Fin n))).Sized 1) :
    #ℱ = (n - 1).choose (1 - 1) ↔
      ∃ a : Fin n, ℱ = (univ.powersetCard 1).filter fun A ↦ a ∈ A := by
  rw [Nat.sub_self, Nat.choose_zero_right]
  constructor
  · intro hcard
    obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hsz (Finset.mem_singleton_self A))
    refine ⟨a, ?_⟩
    ext B
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_powersetCard_univ]
    constructor
    · rintro rfl
      exact ⟨Finset.card_singleton a, Finset.mem_singleton_self a⟩
    · rintro ⟨hB, haB⟩
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB
      rw [Finset.mem_singleton.mp haB]
  · rintro ⟨a, rfl⟩
    simpa [Finset.starFamily_def] using Finset.card_starFamily a (by omega : 1 ≤ 1)

private lemma erdosKoRado_eq_imp_ge_two {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k < n)
    (ℱ : Finset (Finset (Fin n))) (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hcard : #ℱ = (n - 1).choose (k - 1)) :
    ∃ a : Fin n, ℱ = (univ.powersetCard k).filter fun A ↦ a ∈ A := by
  have hk1 : 1 ≤ k := by omega
  have hnk_pos : 1 ≤ n - k := by omega
  have hnk_le : n - k ≤ n - 1 := by omega
  have hcs_sz : (ℱᶜˢ : Set (Finset (Fin n))).Sized (n - k) := by
    simpa [Fintype.card_fin] using hsz.compls
  have hcs_card : #(ℱᶜˢ) = (n - 1).choose (n - k) := by
    rw [Finset.card_compls, hcard, ← Nat.choose_symm hnk_le]
    congr 1
    omega
  have hkk := Finset.card_add_card_shadow_iterate_compls_le_choose_fin
    (by omega : k + k ≤ n) hsz hsz hint
  have hpascal : n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
    have hp := Nat.choose_succ_succ (n - 1) (k - 1)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
      Nat.sub_add_cancel hk1] at hp
  have hiter_le : #(∂^[n - 2 * k] ℱᶜˢ) ≤ (n - 1).choose k := by
    rw [show n - k - k = n - 2 * k by omega] at hkk
    omega
  have hshad1_ge : (n - 1).choose (n - k - 1) ≤ #(∂ ℱᶜˢ) := by
    have hlov := Finset.choose_pred_le_card_shadow hnk_pos
      (show ((n - k : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by exact_mod_cast hnk_le)
      hcs_sz (by rw [Ring.choose_natCast, hcs_card])
    rw [Ring.choose_natCast] at hlov
    exact_mod_cast hlov
  have hshad1_le : #(∂ ℱᶜˢ) ≤ (n - 1).choose (n - k - 1) := by
    by_contra! hgt
    obtain ⟨s, hs_lo, hs_eq⟩ := Ring.exists_choose_real_eq (r := n - k - 1)
      (by omega : 1 ≤ n - k - 1) (show (0 : ℝ) ≤ (#(∂ ℱᶜˢ) : ℝ) by positivity)
    have hs_gt : ((n - 1 : ℕ) : ℝ) < s := by
      by_contra! hs_le
      have hch_le : Ring.choose s (n - k - 1) ≤ Ring.choose ((n - 1 : ℕ) : ℝ) (n - k - 1) :=
        (Ring.strictMonoOn_choose_real (r := n - k - 1) (by omega)).monotoneOn
          (Set.mem_Ici.mpr hs_lo)
          (Set.mem_Ici.mpr (by exact_mod_cast (by omega : n - k - 2 ≤ n - 1)))
          hs_le
      rw [hs_eq, Ring.choose_natCast] at hch_le
      have hgt' : (((n - 1).choose (n - k - 1) : ℕ) : ℝ) < (#(∂ ℱᶜˢ) : ℝ) := by
        exact_mod_cast hgt
      linarith
    have hs_ge_nk1 : ((n - k - 1 : ℕ) : ℝ) ≤ s :=
      (show ((n - k - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by exact_mod_cast (by omega)).trans hs_gt.le
    have hlov_iter := Finset.choose_sub_le_card_shadow_iterate
      (r := n - k - 1) (k := n - 2 * k - 1) (by omega) hs_ge_nk1
      (hcs_sz.shadow_iterate (k := 1)) hs_eq.le
    rw [Function.iterate_one, show (n - k - 1) - (n - 2 * k - 1) = k by omega,
      ← Function.iterate_succ_apply Finset.shadow (n - 2 * k - 1) ℱᶜˢ,
      Nat.succ_eq_add_one, show n - 2 * k - 1 + 1 = n - 2 * k by omega] at hlov_iter
    have hk_le_n1 : ((k - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hmono := Ring.strictMonoOn_choose_real (r := k) hk1
      (Set.mem_Ici.mpr hk_le_n1) (Set.mem_Ici.mpr (hk_le_n1.trans hs_gt.le)) hs_gt
    dsimp only at hmono
    rw [Ring.choose_natCast] at hmono
    have hiter_le' : (#(∂^[n - 2 * k] ℱᶜˢ) : ℝ) ≤ ((n - 1).choose k : ℝ) := by
      exact_mod_cast hiter_le
    linarith
  have hshad1_eq : #(∂ ℱᶜˢ) = (n - 1).choose (n - k - 1) := le_antisymm hshad1_le hshad1_ge
  obtain ⟨M, hM_card, hcs_pow⟩ := Finset.exists_eq_powersetCard_of_card_shadow_eq
    hnk_pos hnk_le hcs_sz hcs_card hshad1_eq
  have hdiff_card : #(univ \ M) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin,
      hM_card]
    omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have haM : a ∉ M := fun h ↦
    (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).2 h
  have hM_eq : M = univ.erase a := by
    ext x
    rw [Finset.mem_erase]
    constructor
    · intro hx
      exact ⟨fun hxa ↦ haM (hxa ▸ hx), Finset.mem_univ x⟩
    · rintro ⟨hxa, hx⟩
      by_contra hxM
      have hmem : x ∈ univ \ M := Finset.mem_sdiff.mpr ⟨hx, hxM⟩
      rw [ha_eq, Finset.mem_singleton] at hmem
      exact hxa hmem
  refine ⟨a, ?_⟩
  ext A
  have hA_compl : A ∈ ℱ ↔ Aᶜ ∈ ℱᶜˢ := by rw [Finset.mem_compls, compl_compl]
  rw [hA_compl, hcs_pow, hM_eq, Finset.mem_powersetCard,
    Finset.mem_filter, Finset.mem_powersetCard_univ]
  have hcompl_card : #Aᶜ = n - k ↔ #A = k := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hle : #A ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    omega
  have hcompl_sub : Aᶜ ⊆ univ.erase a ↔ a ∈ A := by
    rw [Finset.subset_erase, Finset.mem_compl]
    simp
  rw [hcompl_card, hcompl_sub, and_comm]

/-- **Erdős–Ko–Rado Extremal Star Characterization**: for `1 ≤ k`, `2 * k < n`, and a
`k`-uniform intersecting family `ℱ : Finset (Finset (Fin n))`, equality
`#ℱ = (n - 1).choose (k - 1)` holds if and only if `ℱ` is a principal `k`-star
`(univ.powersetCard k).filter fun A ↦ a ∈ A` for some `a : Fin n`. -/
theorem erdosKoRado_eq_iff {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < n)
    (ℱ : Finset (Finset (Fin n))) (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    #ℱ = (n - 1).choose (k - 1) ↔
      ∃ a : Fin n, ℱ = (univ.powersetCard k).filter fun A ↦ a ∈ A := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact erdosKoRado_eq_iff_k_one ℱ hsz
  · refine ⟨erdosKoRado_eq_imp_ge_two hk2 h2k ℱ hsz hint, ?_⟩
    rintro ⟨a, rfl⟩
    simpa [Finset.starFamily_def] using Finset.card_starFamily a hk

/-! ### 2. The Hilton–Milner cross-intersecting sum theorem -/

private lemma card_powersetCard_not_disjoint {m j : ℕ} (E : Finset (Fin m)) :
    #{B ∈ (univ : Finset (Fin m)).powersetCard j | ¬ Disjoint B E} =
      m.choose j - (m - #E).choose j := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin m)).powersetCard j) (fun B ↦ Disjoint B E)
  have htot : #((univ : Finset (Fin m)).powersetCard j) = m.choose j := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hdisj : #{B ∈ (univ : Finset (Fin m)).powersetCard j | Disjoint B E} =
      (m - #E).choose j := by
    have heq : {B ∈ (univ : Finset (Fin m)).powersetCard j | Disjoint B E} =
        ((univ : Finset (Fin m)) \ E).powersetCard j := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff,
        Finset.subset_univ, true_and]
      exact ⟨fun ⟨hB, hd⟩ ↦ ⟨hd, hB⟩, fun ⟨hd, hB⟩ ↦ ⟨hB, hd⟩⟩
    rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ E),
      Finset.card_univ, Fintype.card_fin]
  omega

/-- **Hilton–Milner Cross-Intersecting Sum Theorem**: if `1 ≤ k`, `2 * k ≤ n`, and
`ℱ₁, ℱ₂ : Finset (Finset (Fin n))` are nonempty, `k`-uniform, and cross-intersecting, then
`#ℱ₁ + #ℱ₂ ≤ 1 + n.choose k - (n - k).choose k`. -/
theorem hiltonMilner_crossIntersecting_sum {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) (h₁ne : ℱ₁.Nonempty) (h₂ne : ℱ₂.Nonempty)
    (h₁sz : (ℱ₁ : Set (Finset (Fin n))).Sized k) (h₂sz : (ℱ₂ : Set (Finset (Fin n))).Sized k)
    (hcross : Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n)))) :
    #ℱ₁ + #ℱ₂ ≤ 1 + n.choose k - (n - k).choose k := by
  have hbound := Finset.card_add_card_le_of_sized_crossIntersecting_fin hk h2k
    h₁ne h₂ne h₁sz h₂sz hcross
  have hle : (n - k).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n k)
  omega

/-- **Attainment for Hilton–Milner's Cross-Intersecting Sum Theorem**: for `1 ≤ k` and
`2 * k ≤ n`, the families `{finInitialSegment n k}` and
`{F ∈ univ.powersetCard k | (F ∩ finInitialSegment n k).Nonempty}` are nonempty, `k`-uniform,
cross-intersecting, and attain `#ℱ₁ + #ℱ₂ = 1 + n.choose k - (n - k).choose k`. -/
theorem hiltonMilner_crossIntersecting_attainment {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    let E := Finset.finInitialSegment n k
    let ℱ₁ : Finset (Finset (Fin n)) := {E}
    let ℱ₂ : Finset (Finset (Fin n)) := (univ.powersetCard k).filter fun F ↦ (F ∩ E).Nonempty
    ℱ₁.Nonempty ∧ ℱ₂.Nonempty ∧
      (ℱ₁ : Set (Finset (Fin n))).Sized k ∧ (ℱ₂ : Set (Finset (Fin n))).Sized k ∧
      Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n))) ∧
      #ℱ₁ + #ℱ₂ = 1 + n.choose k - (n - k).choose k := by
  dsimp only
  set E := Finset.finInitialSegment n k
  have hE_card : #E = k := Finset.card_finInitialSegment_of_le (by omega : k ≤ n)
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega : 0 < #E)
  let ℱ₁ : Finset (Finset (Fin n)) := {E}
  let ℱ₂ : Finset (Finset (Fin n)) := (univ.powersetCard k).filter fun F ↦ (F ∩ E).Nonempty
  have hE_mem₂ : E ∈ ℱ₂ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr hE_card, by simpa using hE_ne⟩
  have hℱ₂_eq : ℱ₂ = (univ.powersetCard k).filter fun F ↦ ¬ Disjoint F E := by
    ext F
    simp only [ℱ₂, Finset.mem_filter, Finset.not_disjoint_iff_nonempty_inter]
  have hℱ₂_card : #ℱ₂ = n.choose k - (n - k).choose k := by
    rw [hℱ₂_eq, card_powersetCard_not_disjoint E, hE_card]
  have hle : (n - k).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n k)
  refine ⟨Finset.singleton_nonempty E, ⟨E, hE_mem₂⟩, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_singleton] at hA
    exact hA ▸ hE_card
  · intro B hB
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  · intro A hA B hB
    rw [Finset.mem_coe, Finset.mem_singleton] at hA
    subst hA
    rw [Finset.not_disjoint_iff_nonempty_inter, Finset.inter_comm]
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
  · rw [Finset.card_singleton E, hℱ₂_card]
    omega

/-! ### 3. The Borg–Feghali non-uniform cross-intersecting sum theorem -/

private def bfBound (n r s : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.Icc 1 s, (n.choose i - (n - r).choose i)

private lemma bfBound_eq_min_right (n r s : ℕ) : bfBound n r s = bfBound n r (min s n) := by
  dsimp only [bfBound]
  congr 1
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left s n)) ?_).symm
  intro i hi hnot
  rw [Finset.mem_Icc] at hi hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : n < i), Nat.zero_sub]

private lemma bfBound_eq_min_left (n r s : ℕ) : bfBound n r s = bfBound n (min r n) s := by
  dsimp only [bfBound]
  rcases le_total r n with hrn | hnr
  · rw [min_eq_left hrn]
  · rw [min_eq_right hnr, Nat.sub_eq_zero_of_le hnr, Nat.sub_self]

private lemma bfBound_self_eq_two_pow (n : ℕ) : bfBound n n n = 2 ^ n := by
  have hsum : ∑ i ∈ Finset.Icc 1 n, (n.choose i - (n - n).choose i) =
      ∑ i ∈ Finset.Icc 1 n, n.choose i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (Finset.mem_Icc.mp hi).1, Nat.sub_zero]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have htot := Nat.sum_range_choose n
  rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right] at htot
  dsimp only [bfBound]
  omega

private lemma card_add_card_le_two_pow_of_crossIntersecting {n : ℕ}
    (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) (h₁sz : ∀ A ∈ ℱ₁, 1 ≤ #A) (h₂sz : ∀ B ∈ ℱ₂, 1 ≤ #B)
    (hcross : Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n)))) :
    #ℱ₁ + #ℱ₂ ≤ 2 ^ n := by
  let φ : Finset (Fin n) → Finset (Fin n) := fun B ↦ if B = univ then ∅ else univ \ B
  have hφ_inj : Set.InjOn φ (ℱ₂ : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have _h1 : 1 ≤ #B₁ := h₂sz B₁ hB₁
    have _h2 : 1 ≤ #B₂ := h₂sz B₂ hB₂
    dsimp only [φ] at heq
    split_ifs at heq with hu1 hu2
    · exact hu1.trans hu2.symm
    · exfalso
      apply hu2
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have hmem : x ∈ univ \ B₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [← heq] at hmem
      exact Finset.notMem_empty x hmem
    · exfalso
      apply hu1
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have hmem : x ∈ univ \ B₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [heq] at hmem
      exact Finset.notMem_empty x hmem
    · ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      exact not_iff_not.mp hx
  have hdisj : Disjoint ℱ₁ (ℱ₂.image φ) := by
    rw [Finset.disjoint_left]
    intro A hA hmem
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hmem
    dsimp only [φ] at hA
    split_ifs at hA with hBu
    · have := h₁sz ∅ hA
      simp at this
    · refine hcross hA hB (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_)
      exact (Finset.mem_sdiff.mp hx₁).2 hx₂
  calc #ℱ₁ + #ℱ₂
      = #ℱ₁ + #(ℱ₂.image φ) := by rw [Finset.card_image_of_injOn hφ_inj]
    _ = #(ℱ₁ ∪ ℱ₂.image φ) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ #(univ : Finset (Finset (Fin n))) := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private lemma sum_sub_of_le {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (h : ∀ i ∈ s, g i ≤ f i) :
    ∑ i ∈ s, (f i - g i) = ∑ i ∈ s, f i - ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_le : g a ≤ f a := h a (Finset.mem_insert_self a s)
    have hs_le : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i :=
      Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]
    omega

private lemma sum_Icc_choose_pred_eq_sum_range (m s : ℕ) :
    ∑ i ∈ Finset.Icc 1 s, m.choose (i - 1) = ∑ j ∈ Finset.range s, m.choose j := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, Nat.add_sub_cancel, add_comm]

private lemma sum_choose_sub_le_choose {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∑ i ∈ Finset.Icc 1 r, (m + 1 - r).choose i ≤ m.choose r := by
  have hv := Nat.add_choose_eq (m + 1 - r) (r - 1) r
  rw [show m + 1 - r + (r - 1) = m by omega] at hv
  rw [hv]
  let f : ℕ → ℕ × ℕ := fun i ↦ (i, r - i)
  have hf_inj : Set.InjOn f (Finset.Icc 1 r : Set ℕ) := fun i₁ _ i₂ _ h ↦ (Prod.ext_iff.mp h).1
  have hf_sub : (Finset.Icc 1 r).image f ⊆ Finset.antidiagonal r := fun ij hij ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hij
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_antidiagonal]
    dsimp only [f]
    omega
  calc ∑ i ∈ Finset.Icc 1 r, (m + 1 - r).choose i
      ≤ ∑ i ∈ Finset.Icc 1 r, (m + 1 - r).choose i * (r - 1).choose (r - i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
    _ = ∑ ij ∈ (Finset.Icc 1 r).image f, (m + 1 - r).choose ij.1 * (r - 1).choose ij.2 := by
        rw [Finset.sum_image hf_inj]
    _ ≤ ∑ ij ∈ Finset.antidiagonal r, (m + 1 - r).choose ij.1 * (r - 1).choose ij.2 :=
        Finset.sum_le_sum_of_subset hf_sub

private lemma sum_Icc_pred_choose_le_sum_choose_sub_succ {m r s : ℕ}
    (hr : 1 ≤ r) (hrs : r ≤ s) (hrm : r ≤ m) :
    ∑ i ∈ Finset.Icc 1 (r - 1), m.choose i ≤
      ∑ i ∈ Finset.Icc 1 s, (m.choose i - (m + 1 - r).choose i) := by
  have hsub_eq : ∑ i ∈ Finset.Icc 1 r, (m.choose i - (m + 1 - r).choose i) =
      ∑ i ∈ Finset.Icc 1 r, m.choose i - ∑ i ∈ Finset.Icc 1 r, (m + 1 - r).choose i :=
    sum_sub_of_le (Finset.Icc 1 r) fun i _ ↦ Nat.choose_le_choose i (by omega)
  have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : r ∉ Finset.Icc 1 (r - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hsum_r : ∑ i ∈ Finset.Icc 1 r, m.choose i =
      (∑ i ∈ Finset.Icc 1 (r - 1), m.choose i) + m.choose r := by
    rw [hIcc, Finset.sum_insert hnot, add_comm]
  have hv := sum_choose_sub_le_choose hr hrm
  have hle_r : ∑ i ∈ Finset.Icc 1 (r - 1), m.choose i ≤
      ∑ i ∈ Finset.Icc 1 r, (m.choose i - (m + 1 - r).choose i) := by
    omega
  exact hle_r.trans (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hrs))

private lemma one_add_sum_Icc_pred_choose_le_sum_choose_sub {m r s : ℕ}
    (hr : 1 ≤ r) (hrs : r ≤ s) (hrm : r ≤ m) :
    1 + ∑ i ∈ Finset.Icc 1 (r - 1), m.choose i ≤
      ∑ i ∈ Finset.Icc 1 s, (m.choose i - (m - r).choose i) := by
  have hp : ∑ i ∈ Finset.Icc 1 r, (m + 1 - r).choose i =
      (∑ i ∈ Finset.Icc 1 r, (m - r).choose (i - 1)) +
        ∑ i ∈ Finset.Icc 1 r, (m - r).choose i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    simpa [show m - r + 1 = m + 1 - r by omega, Nat.sub_add_cancel hi1] using
      Nat.choose_succ_succ (m - r) (i - 1)
  have h1le : 1 ≤ ∑ i ∈ Finset.Icc 1 r, (m - r).choose (i - 1) := by
    have hmem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
    simpa using Finset.single_le_sum (f := fun i ↦ (m - r).choose (i - 1))
      (fun _ _ ↦ Nat.zero_le _) hmem
  have hv := sum_choose_sub_le_choose hr hrm
  have hsub_eq : ∑ i ∈ Finset.Icc 1 r, (m.choose i - (m - r).choose i) =
      ∑ i ∈ Finset.Icc 1 r, m.choose i - ∑ i ∈ Finset.Icc 1 r, (m - r).choose i :=
    sum_sub_of_le (Finset.Icc 1 r) fun i _ ↦ Nat.choose_le_choose i (by omega)
  have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : r ∉ Finset.Icc 1 (r - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hsum_r : ∑ i ∈ Finset.Icc 1 r, m.choose i =
      (∑ i ∈ Finset.Icc 1 (r - 1), m.choose i) + m.choose r := by
    rw [hIcc, Finset.sum_insert hnot, add_comm]
  have hle_r : 1 + ∑ i ∈ Finset.Icc 1 (r - 1), m.choose i ≤
      ∑ i ∈ Finset.Icc 1 r, (m.choose i - (m - r).choose i) := by
    omega
  exact hle_r.trans (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hrs))

private lemma bfBound_succ_eq_pred_add {m r s : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m + 1) :
    bfBound (m + 1) r s = bfBound m (r - 1) s + ∑ j ∈ Finset.range s, m.choose j := by
  have hterm : ∑ i ∈ Finset.Icc 1 s, ((m + 1).choose i - (m + 1 - r).choose i) =
      (∑ i ∈ Finset.Icc 1 s, m.choose (i - 1)) +
        ∑ i ∈ Finset.Icc 1 s, (m.choose i - (m - (r - 1)).choose i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hp : (m + 1).choose i = m.choose (i - 1) + m.choose i := by
      simpa [Nat.sub_add_cancel hi1] using Nat.choose_succ_succ m (i - 1)
    have hle : (m - (r - 1)).choose i ≤ m.choose i := Nat.choose_le_choose i (by omega)
    rw [show m + 1 - r = m - (r - 1) by omega, hp]
    omega
  dsimp only [bfBound]
  rw [hterm, sum_Icc_choose_pred_eq_sum_range]
  omega

private lemma bfBound_succ_one (m s : ℕ) :
    bfBound (m + 1) 1 s = 1 + ∑ j ∈ Finset.range s, m.choose j := by
  have hterm : ∑ i ∈ Finset.Icc 1 s, ((m + 1).choose i - (m + 1 - 1).choose i) =
      ∑ i ∈ Finset.Icc 1 s, m.choose (i - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hp : (m + 1).choose i = m.choose (i - 1) + m.choose i := by
      simpa [Nat.sub_add_cancel hi1] using Nat.choose_succ_succ m (i - 1)
    rw [Nat.add_sub_cancel, hp]
    omega
  dsimp only [bfBound]
  rw [hterm, sum_Icc_choose_pred_eq_sum_range]

private lemma bfBound_succ_sub_self {m r s : ℕ} (hs : 1 ≤ s) (hrm : r ≤ m) :
    bfBound m r s + ∑ j ∈ Finset.Icc 1 (s - 1), (m.choose j - (m - r).choose j) =
      bfBound (m + 1) r s := by
  have hterm : ∑ i ∈ Finset.Icc 1 s, ((m + 1).choose i - (m + 1 - r).choose i) =
      (∑ i ∈ Finset.Icc 1 s, (m.choose i - (m - r).choose i)) +
        ∑ i ∈ Finset.Icc 1 s, (m.choose (i - 1) - (m - r).choose (i - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hp1 : (m + 1).choose i = m.choose (i - 1) + m.choose i := by
      simpa [Nat.sub_add_cancel hi1] using Nat.choose_succ_succ m (i - 1)
    have hp2 : (m + 1 - r).choose i = (m - r).choose (i - 1) + (m - r).choose i := by
      simpa [show m - r + 1 = m + 1 - r by omega, Nat.sub_add_cancel hi1] using
        Nat.choose_succ_succ (m - r) (i - 1)
    have hle1 : (m - r).choose i ≤ m.choose i := Nat.choose_le_choose i (by omega)
    have hle2 : (m - r).choose (i - 1) ≤ m.choose (i - 1) := Nat.choose_le_choose _ (by omega)
    rw [hp1, hp2]
    omega
  have hshift : ∑ i ∈ Finset.Icc 1 s, (m.choose (i - 1) - (m - r).choose (i - 1)) =
      ∑ j ∈ Finset.Icc 1 (s - 1), (m.choose j - (m - r).choose j) := by
    have hIcc : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, Nat.choose_zero_right,
      Nat.choose_zero_right, Nat.sub_self, zero_add]
    refine Finset.sum_bij' (fun i _ ↦ i - 1) (fun j _ ↦ j + 1)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; omega)
      (fun j _ ↦ by omega)
      (fun _ _ ↦ rfl)
  dsimp only [bfBound]
  rw [hterm, hshift]
  omega

private lemma bfBound_pred_pred_le {m r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (hrm : r ≤ m) :
    bfBound m (r - 1) (s - 1) ≤
      ∑ j ∈ Finset.Icc 1 (s - 1), (m.choose j - (m - r).choose j) := by
  have hsum : (∑ j ∈ Finset.Icc 1 (s - 1), (m.choose j - (m + 1 - r).choose j)) +
      ∑ j ∈ Finset.Icc 1 (s - 1), (m - r).choose (j - 1) =
      ∑ j ∈ Finset.Icc 1 (s - 1), (m.choose j - (m - r).choose j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hp : (m + 1 - r).choose j = (m - r).choose (j - 1) + (m - r).choose j := by
      simpa [show m - r + 1 = m + 1 - r by omega, Nat.sub_add_cancel hj1] using
        Nat.choose_succ_succ (m - r) (j - 1)
    have hle : (m + 1 - r).choose j ≤ m.choose j := Nat.choose_le_choose j (by omega)
    rw [hp]
    omega
  have hmem1 : 1 ∈ Finset.Icc 1 (s - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h1le : 1 ≤ ∑ j ∈ Finset.Icc 1 (s - 1), (m - r).choose (j - 1) := by
    have hsingle := Finset.single_le_sum
      (f := fun j ↦ (m - r).choose (j - 1)) (fun _ _ ↦ Nat.zero_le _) hmem1
    simpa using hsingle
  dsimp only [bfBound]
  rw [show m - (r - 1) = m + 1 - r by omega]
  omega

private lemma bfBound_mono_right {n r s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    bfBound n r s₁ ≤ bfBound n r s₂ := by
  dsimp only [bfBound]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hs)) 1

private lemma card_le_sum_range_of_forall_card_le {m k : ℕ} (𝒳 : Finset (Finset (Fin m)))
    (h𝒳 : ∀ X ∈ 𝒳, #X ≤ k) :
    #𝒳 ≤ ∑ j ∈ Finset.range (k + 1), m.choose j := by
  have hsub : 𝒳 ⊆ (Finset.range (k + 1)).biUnion fun j ↦
      (univ : Finset (Fin m)).powersetCard j := fun X hX ↦
    Finset.mem_biUnion.mpr ⟨#X, Finset.mem_range.mpr (Nat.lt_succ_of_le (h𝒳 X hX)),
      Finset.mem_powersetCard_univ.mpr rfl⟩
  calc #𝒳
      ≤ #((Finset.range (k + 1)).biUnion fun j ↦ (univ : Finset (Fin m)).powersetCard j) :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (k + 1), #((univ : Finset (Fin m)).powersetCard j) :=
        Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (k + 1), m.choose j := by
        simp [Finset.card_powersetCard]

private lemma card_le_sum_Icc_of_forall_card_mem_Icc {m a b : ℕ}
    (𝒳 : Finset (Finset (Fin m))) (h𝒳 : ∀ X ∈ 𝒳, a ≤ #X ∧ #X ≤ b) :
    #𝒳 ≤ ∑ j ∈ Finset.Icc a b, m.choose j := by
  have hsub : 𝒳 ⊆ (Finset.Icc a b).biUnion fun j ↦
      (univ : Finset (Fin m)).powersetCard j := fun X hX ↦
    Finset.mem_biUnion.mpr ⟨#X, Finset.mem_Icc.mpr (h𝒳 X hX),
      Finset.mem_powersetCard_univ.mpr rfl⟩
  calc #𝒳
      ≤ #((Finset.Icc a b).biUnion fun j ↦ (univ : Finset (Fin m)).powersetCard j) :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.Icc a b, #((univ : Finset (Fin m)).powersetCard j) :=
        Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.Icc a b, m.choose j := by
        simp [Finset.card_powersetCard]

private lemma card_le_sum_Icc_not_disjoint {m r u : ℕ} (𝒳 : Finset (Finset (Fin m)))
    (C : Finset (Fin m)) (hC : #C ≤ r) (h𝒳 : ∀ X ∈ 𝒳, 1 ≤ #X ∧ #X ≤ u)
    (hnd : ∀ X ∈ 𝒳, ¬ Disjoint X C) :
    #𝒳 ≤ ∑ j ∈ Finset.Icc 1 u, (m.choose j - (m - r).choose j) := by
  have hpart : #𝒳 = ∑ j ∈ Finset.Icc 1 u, #{X ∈ 𝒳 | #X = j} :=
    Finset.card_eq_sum_card_fiberwise (f := Finset.card) fun X hX ↦
      Finset.mem_Icc.mpr (h𝒳 X hX)
  rw [hpart]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsub : {X ∈ 𝒳 | #X = j} ⊆
      {X ∈ (univ : Finset (Fin m)).powersetCard j | ¬ Disjoint X C} := fun X hX ↦ by
    rw [Finset.mem_filter] at hX ⊢
    exact ⟨Finset.mem_powersetCard_univ.mpr hX.2, hnd X hX.1⟩
  have hle_choose : (m - r).choose j ≤ (m - #C).choose j := Nat.choose_le_choose j (by omega)
  calc #{X ∈ 𝒳 | #X = j}
      ≤ #{X ∈ (univ : Finset (Fin m)).powersetCard j | ¬ Disjoint X C} :=
        Finset.card_le_card hsub
    _ = m.choose j - (m - #C).choose j := card_powersetCard_not_disjoint C
    _ ≤ m.choose j - (m - r).choose j := by omega

private lemma crossIntersecting_finTraceNotMemLast {m : ℕ}
    {ℱ₁ ℱ₂ : Finset (Finset (Fin (m + 1)))}
    (hcross : Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin (m + 1))))
      (ℱ₂ : Set (Finset (Fin (m + 1))))) :
    Set.CrossIntersecting (Finset.finTraceNotMemLast ℱ₁ : Set (Finset (Fin m)))
      (Finset.finTraceNotMemLast ℱ₂ : Set (Finset (Fin m))) := by
  intro A hA B hB hdisj
  rw [Finset.mem_coe, Finset.mem_finTraceNotMemLast] at hA hB
  exact hcross hA hB ((Finset.disjoint_map Fin.castSuccEmb).mpr hdisj)

private lemma crossIntersecting_finTraceNotMemLast_memLast {m : ℕ}
    {ℱ₁ ℱ₂ : Finset (Finset (Fin (m + 1)))}
    (hcross : Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin (m + 1))))
      (ℱ₂ : Set (Finset (Fin (m + 1))))) :
    Set.CrossIntersecting (Finset.finTraceNotMemLast ℱ₁ : Set (Finset (Fin m)))
      (Finset.finTraceMemLast ℱ₂ : Set (Finset (Fin m))) := by
  intro A hA B hB hdisj
  rw [Finset.mem_coe, Finset.mem_finTraceNotMemLast] at hA
  rw [Finset.mem_coe, Finset.mem_finTraceMemLast] at hB
  refine hcross hA hB (Finset.disjoint_insert_right.mpr
    ⟨?_, (Finset.disjoint_map Fin.castSuccEmb).mpr hdisj⟩)
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  exact fun x _ ↦ Fin.castSucc_ne_last x

private lemma notMem_empty_of_crossIntersecting {m : ℕ} {𝒳 𝒴 : Finset (Finset (Fin m))}
    (h𝒳 : 𝒳.Nonempty)
    (hcross : Set.CrossIntersecting (𝒳 : Set (Finset (Fin m))) (𝒴 : Set (Finset (Fin m)))) :
    ∅ ∉ 𝒴 := by
  obtain ⟨X, hX⟩ := h𝒳
  exact fun h0 ↦ hcross hX h0 (Finset.disjoint_empty_right X)

private lemma borgFeghali_aux :
    ∀ (n : ℕ) {r s : ℕ}, 1 ≤ r → r ≤ s → s ≤ n →
      ∀ (ℱ₁ ℱ₂ : Finset (Finset (Fin n))),
        ℱ₁.Nonempty → ℱ₂.Nonempty →
        (∀ A ∈ ℱ₁, 1 ≤ #A ∧ #A ≤ r) →
        (∀ B ∈ ℱ₂, 1 ≤ #B ∧ #B ≤ s) →
        Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n))) →
        #ℱ₁ + #ℱ₂ ≤ bfBound n r s
  | 0, r, s, hr, hrs, hsn, _, _, _, _, _, _, _ => by omega
  | m + 1, r, s, hr, hrs, hsn, ℱ₁, ℱ₂, h₁ne, h₂ne, h₁sz, h₂sz, hcross => by
    by_cases hrm_eq : r = m + 1
    · subst hrm_eq
      have hsm : s = m + 1 := by omega
      subst hsm
      rw [bfBound_self_eq_two_pow]
      exact card_add_card_le_two_pow_of_crossIntersecting ℱ₁ ℱ₂
        (fun A hA ↦ (h₁sz A hA).1) (fun B hB ↦ (h₂sz B hB).1) hcross
    · have hrm : r ≤ m := by omega
      let 𝒜₀ := Finset.finTraceNotMemLast ℱ₁
      let 𝒜₁ := Finset.finTraceMemLast ℱ₁
      let ℬ₀ := Finset.finTraceNotMemLast ℱ₂
      let ℬ₁ := Finset.finTraceMemLast ℱ₂
      have h₁pos : 0 < #ℱ₁ := h₁ne.card_pos
      have h₂pos : 0 < #ℱ₂ := h₂ne.card_pos
      have hcard₁ : #ℱ₁ = #𝒜₀ + #𝒜₁ :=
        Finset.card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast ℱ₁
      have hcard₂ : #ℱ₂ = #ℬ₀ + #ℬ₁ :=
        Finset.card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast ℱ₂
      have h𝒜₀ : ∀ A ∈ 𝒜₀, 1 ≤ #A ∧ #A ≤ r := fun A hA ↦ by
        rw [Finset.mem_finTraceNotMemLast] at hA
        simpa using h₁sz (A.map Fin.castSuccEmb) hA
      have hℬ₀ : ∀ B ∈ ℬ₀, 1 ≤ #B ∧ #B ≤ s := fun B hB ↦ by
        rw [Finset.mem_finTraceNotMemLast] at hB
        simpa using h₂sz (B.map Fin.castSuccEmb) hB
      have h𝒜₁ : ∀ A ∈ 𝒜₁, #A ≤ r - 1 := fun A hA ↦ by
        rw [Finset.mem_finTraceMemLast] at hA
        have hc := (h₁sz _ hA).2
        have hnot : Fin.last m ∉ A.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hc
        omega
      have hℬ₁ : ∀ B ∈ ℬ₁, #B ≤ s - 1 := fun B hB ↦ by
        rw [Finset.mem_finTraceMemLast] at hB
        have hc := (h₂sz _ hB).2
        have hnot : Fin.last m ∉ B.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hc
        omega
      have hℬ₁_sum : #ℬ₁ ≤ ∑ j ∈ Finset.range s, m.choose j := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using
          card_le_sum_range_of_forall_card_le ℬ₁ hℬ₁
      have h𝒜₁_sum : #𝒜₁ ≤ ∑ j ∈ Finset.range r, m.choose j := by
        simpa [Nat.sub_add_cancel hr] using
          card_le_sum_range_of_forall_card_le 𝒜₁ h𝒜₁
      have hcross00 := crossIntersecting_finTraceNotMemLast hcross
      have hcross01 := crossIntersecting_finTraceNotMemLast_memLast hcross
      have hcross10 := (crossIntersecting_finTraceNotMemLast_memLast hcross.symm).symm
      by_cases h𝒜₀_ne : 𝒜₀.Nonempty
      · have h0_not_ℬ₁ : ∅ ∉ ℬ₁ := notMem_empty_of_crossIntersecting h𝒜₀_ne hcross01
        by_cases hℬ₀_ne : ℬ₀.Nonempty
        · let ℬ₀' := ℬ₀ ∪ ℬ₁
          let ℬ₁' := ℬ₀ ∩ ℬ₁
          have hℬ_union : #ℬ₀' + #ℬ₁' = #ℬ₀ + #ℬ₁ :=
            Finset.card_union_add_card_inter ℬ₀ ℬ₁
          have hℬ₀'_ne : ℬ₀'.Nonempty := hℬ₀_ne.mono Finset.subset_union_left
          have hℬ₀'_sz : ∀ B ∈ ℬ₀', 1 ≤ #B ∧ #B ≤ min s m := fun B hB ↦ by
            have hle_m : #B ≤ m := (Finset.card_le_univ B).trans_eq (Fintype.card_fin m)
            rcases Finset.mem_union.mp hB with hB0 | hB1
            · exact ⟨(hℬ₀ B hB0).1, le_min (hℬ₀ B hB0).2 hle_m⟩
            · have hB_ne : B ≠ ∅ := fun h ↦ h0_not_ℬ₁ (h ▸ hB1)
              have hB1' := hℬ₁ B hB1
              exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB_ne),
                le_min (by omega) hle_m⟩
          have hcross₀' : Set.CrossIntersecting
              (𝒜₀ : Set (Finset (Fin m))) (ℬ₀' : Set (Finset (Fin m))) := fun A hA B hB ↦ by
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hB) with hB0 | hB1
            · exact hcross00 hA hB0
            · exact hcross01 hA hB1
          have hih₀ := borgFeghali_aux m hr (le_min hrs hrm) (min_le_right s m)
            𝒜₀ ℬ₀' h𝒜₀_ne hℬ₀'_ne h𝒜₀ hℬ₀'_sz hcross₀'
          rw [← bfBound_eq_min_right] at hih₀
          have h1_bound : #𝒜₁ + #ℬ₁' ≤
              ∑ j ∈ Finset.Icc 1 (s - 1), (m.choose j - (m - r).choose j) := by
            by_cases h𝒜₁_ne : 𝒜₁.Nonempty
            · have h0_not_𝒜₁ : ∅ ∉ 𝒜₁ :=
                notMem_empty_of_crossIntersecting hℬ₀_ne hcross10.symm
              have h𝒜₁_sz' : ∀ A ∈ 𝒜₁, 1 ≤ #A ∧ #A ≤ r - 1 := fun A hA ↦
                ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ h0_not_𝒜₁ (h ▸ hA)),
                  h𝒜₁ A hA⟩
              have hr2 : 2 ≤ r := by
                obtain ⟨A, hA⟩ := h𝒜₁_ne
                have := h𝒜₁_sz' A hA
                omega
              by_cases hℬ₁'_ne : ℬ₁'.Nonempty
              · have hℬ₁'_sz : ∀ B ∈ ℬ₁', 1 ≤ #B ∧ #B ≤ s - 1 := fun B hB ↦ by
                  obtain ⟨hB0, hB1⟩ := Finset.mem_inter.mp hB
                  exact ⟨(hℬ₀ B hB0).1, hℬ₁ B hB1⟩
                have hcross₁' : Set.CrossIntersecting
                    (𝒜₁ : Set (Finset (Fin m))) (ℬ₁' : Set (Finset (Fin m))) :=
                  fun A hA B hB ↦ hcross10 hA (Finset.mem_inter.mp (Finset.mem_coe.mp hB)).1
                have hih₁ := borgFeghali_aux m (by omega : 1 ≤ r - 1) (by omega : r - 1 ≤ s - 1)
                  (by omega : s - 1 ≤ m) 𝒜₁ ℬ₁' h𝒜₁_ne hℬ₁'_ne h𝒜₁_sz' hℬ₁'_sz hcross₁'
                exact hih₁.trans (bfBound_pred_pred_le hr2 hrs hrm)
              · rw [Finset.not_nonempty_iff_eq_empty] at hℬ₁'_ne
                rw [hℬ₁'_ne, Finset.card_empty, add_zero]
                rcases eq_or_lt_of_le hrs with hrs_eq | hrs_lt
                · obtain ⟨B₀, hB₀_mem⟩ := hℬ₀_ne
                  exact card_le_sum_Icc_not_disjoint 𝒜₁ B₀
                    (by have := (hℬ₀ B₀ hB₀_mem).2; omega)
                    (fun A hA ↦ ⟨(h𝒜₁_sz' A hA).1, by have := (h𝒜₁_sz' A hA).2; omega⟩)
                    fun A hA ↦ hcross10 hA hB₀_mem
                · have hv := one_add_sum_Icc_pred_choose_le_sum_choose_sub
                    hr (by omega : r ≤ s - 1) hrm
                  have hc := card_le_sum_Icc_of_forall_card_mem_Icc 𝒜₁ h𝒜₁_sz'
                  omega
            · rw [Finset.not_nonempty_iff_eq_empty] at h𝒜₁_ne
              rw [h𝒜₁_ne, Finset.card_empty, zero_add]
              obtain ⟨A₀, hA₀_mem⟩ := h𝒜₀_ne
              have hℬ₁'_sz : ∀ B ∈ ℬ₁', 1 ≤ #B ∧ #B ≤ s - 1 := fun B hB ↦ by
                obtain ⟨hB0, hB1⟩ := Finset.mem_inter.mp hB
                exact ⟨(hℬ₀ B hB0).1, hℬ₁ B hB1⟩
              exact card_le_sum_Icc_not_disjoint ℬ₁' A₀ (h𝒜₀ A₀ hA₀_mem).2 hℬ₁'_sz
                fun B hB hdisj ↦ hcross00 hA₀_mem (Finset.mem_inter.mp hB).1 hdisj.symm
          have hstep := bfBound_succ_sub_self (by omega : 1 ≤ s) hrm
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hℬ₀_ne
          have hℬ₀_card : #ℬ₀ = 0 := by rw [hℬ₀_ne, Finset.card_empty]
          have hℬ₁_ne : ℬ₁.Nonempty := Finset.card_ne_zero.mp (by omega)
          have hℬ₁_sz' : ∀ B ∈ ℬ₁, 1 ≤ #B ∧ #B ≤ s - 1 := fun B hB ↦
            ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ h0_not_ℬ₁ (h ▸ hB)),
              hℬ₁ B hB⟩
          have hs2 : 2 ≤ s := by
            obtain ⟨B, hB⟩ := hℬ₁_ne
            have := hℬ₁_sz' B hB
            omega
          rcases eq_or_lt_of_le hrs with rfl | hrs_lt
          · have hih := borgFeghali_aux m (by omega : 1 ≤ r - 1) (by omega : r - 1 ≤ r) hrm
              ℬ₁ 𝒜₀ hℬ₁_ne h𝒜₀_ne hℬ₁_sz' h𝒜₀ hcross01.symm
            have hstep := bfBound_succ_eq_pred_add (s := r) hs2 (by omega : r ≤ m + 1)
            omega
          · have hih := borgFeghali_aux m hr (by omega : r ≤ s - 1) (by omega : s - 1 ≤ m)
              𝒜₀ ℬ₁ h𝒜₀_ne hℬ₁_ne h𝒜₀ hℬ₁_sz' hcross01
            have h𝒜₁_icc : #𝒜₁ ≤ 1 + ∑ i ∈ Finset.Icc 1 (r - 1), m.choose i := by
              rw [← sum_Icc_choose_pred_eq_sum_range] at h𝒜₁_sum
              have hIcc : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
                ext i
                simp only [Finset.mem_Icc, Finset.mem_insert]
                omega
              rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, Nat.choose_zero_right]
                at h𝒜₁_sum
              have hshift : ∑ i ∈ Finset.Icc 2 r, m.choose (i - 1) =
                  ∑ i ∈ Finset.Icc 1 (r - 1), m.choose i := by
                refine Finset.sum_bij' (fun i _ ↦ i - 1) (fun j _ ↦ j + 1)
                  (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
                  (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
                  (fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; omega)
                  (fun j _ ↦ by omega)
                  (fun _ _ ↦ rfl)
              omega
            have hv := one_add_sum_Icc_pred_choose_le_sum_choose_sub
              hr (by omega : r ≤ s - 1) hrm
            have hmono := bfBound_mono_right (n := m) (r := r) (by omega : s - 1 ≤ s)
            have hstep := bfBound_succ_sub_self (by omega : 1 ≤ s) hrm
            omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h𝒜₀_ne
        have h𝒜₀_card : #𝒜₀ = 0 := by rw [h𝒜₀_ne, Finset.card_empty]
        have h𝒜₁_ne : 𝒜₁.Nonempty := Finset.card_ne_zero.mp (by omega)
        rcases eq_or_lt_of_le hr with rfl | hr2
        · have h𝒜₁_sub : 𝒜₁ ⊆ {∅} := fun A hA ↦ by
            have := h𝒜₁ A hA
            rw [Finset.mem_singleton, ← Finset.card_eq_zero]
            omega
          have h𝒜₁_card : #𝒜₁ ≤ 1 :=
            (Finset.card_le_card h𝒜₁_sub).trans_eq (Finset.card_singleton ∅)
          have hℬ₀_emp : ℬ₀ = ∅ := by
            by_contra hℬ₀_ne
            have hℬ₀_ne' : ℬ₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hℬ₀_ne
            have h0_not : ∅ ∉ 𝒜₁ := notMem_empty_of_crossIntersecting hℬ₀_ne' hcross10.symm
            obtain ⟨A, hA⟩ := h𝒜₁_ne
            exact h0_not (Finset.mem_singleton.mp (h𝒜₁_sub hA) ▸ hA)
          have hℬ₀_card : #ℬ₀ = 0 := by rw [hℬ₀_emp, Finset.card_empty]
          have hstep := bfBound_succ_one m s
          omega
        · have h𝒜₁ℬ₀ : #𝒜₁ + #ℬ₀ ≤ bfBound m (r - 1) s := by
            by_cases hℬ₀_ne : ℬ₀.Nonempty
            · have h0_not_𝒜₁ : ∅ ∉ 𝒜₁ :=
                notMem_empty_of_crossIntersecting hℬ₀_ne hcross10.symm
              have h𝒜₁_sz' : ∀ A ∈ 𝒜₁, 1 ≤ #A ∧ #A ≤ r - 1 := fun A hA ↦
                ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ h0_not_𝒜₁ (h ▸ hA)),
                  h𝒜₁ A hA⟩
              have hℬ₀_sz' : ∀ B ∈ ℬ₀, 1 ≤ #B ∧ #B ≤ min s m := fun B hB ↦
                ⟨(hℬ₀ B hB).1, le_min (hℬ₀ B hB).2
                  ((Finset.card_le_univ B).trans_eq (Fintype.card_fin m))⟩
              have hih := borgFeghali_aux m (by omega : 1 ≤ r - 1) (by omega : r - 1 ≤ min s m)
                (min_le_right s m) 𝒜₁ ℬ₀ h𝒜₁_ne hℬ₀_ne h𝒜₁_sz' hℬ₀_sz' hcross10
              rwa [← bfBound_eq_min_right] at hih
            · rw [Finset.not_nonempty_iff_eq_empty] at hℬ₀_ne
              rw [hℬ₀_ne, Finset.card_empty, add_zero]
              rw [← sum_Icc_choose_pred_eq_sum_range] at h𝒜₁_sum
              have hIcc : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
                ext i
                simp only [Finset.mem_Icc, Finset.mem_insert]
                omega
              rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, Nat.choose_zero_right]
                at h𝒜₁_sum
              have hshift : ∑ i ∈ Finset.Icc 2 r, m.choose (i - 1) =
                  ∑ i ∈ Finset.Icc 1 (r - 1), m.choose i := by
                refine Finset.sum_bij' (fun i _ ↦ i - 1) (fun j _ ↦ j + 1)
                  (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
                  (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
                  (fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; omega)
                  (fun j _ ↦ by omega)
                  (fun _ _ ↦ rfl)
              have hv := sum_Icc_pred_choose_le_sum_choose_sub_succ
                (by omega : 1 ≤ r) hrs hrm
              dsimp only [bfBound]
              rw [show m - (r - 1) = m + 1 - r by omega]
              omega
          have hstep := bfBound_succ_eq_pred_add (s := s) hr2 (by omega : r ≤ m + 1)
          omega

/-- **Borg–Feghali Non-Uniform Cross-Intersecting Sum Theorem**: if `1 ≤ n`, `1 ≤ r`, `r ≤ s`,
and `ℱ₁, ℱ₂ : Finset (Finset (Fin n))` are nonempty cross-intersecting families such that
`1 ≤ #A ≤ r` for all `A ∈ ℱ₁` and `1 ≤ #B ≤ s` for all `B ∈ ℱ₂`, then
`#ℱ₁ + #ℱ₂ ≤ 1 + ∑ i ∈ Finset.Icc 1 s, (n.choose i - (n - r).choose i)`. -/
theorem borgFeghali_crossIntersecting_sum {n r s : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrs : r ≤ s)
    (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) (h₁ne : ℱ₁.Nonempty) (h₂ne : ℱ₂.Nonempty)
    (h₁sz : ∀ A ∈ ℱ₁, 1 ≤ #A ∧ #A ≤ r) (h₂sz : ∀ B ∈ ℱ₂, 1 ≤ #B ∧ #B ≤ s)
    (hcross : Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n)))) :
    #ℱ₁ + #ℱ₂ ≤ 1 + ∑ i ∈ Finset.Icc 1 s, (n.choose i - (n - r).choose i) := by
  change #ℱ₁ + #ℱ₂ ≤ bfBound n r s
  rw [bfBound_eq_min_right, bfBound_eq_min_left]
  refine borgFeghali_aux n (le_min hr hn) (min_le_min hrs le_rfl) (min_le_right s n)
    ℱ₁ ℱ₂ h₁ne h₂ne ?_ ?_ hcross
  · intro A hA
    exact ⟨(h₁sz A hA).1,
      le_min (h₁sz A hA).2 ((Finset.card_le_univ A).trans_eq (Fintype.card_fin n))⟩
  · intro B hB
    exact ⟨(h₂sz B hB).1,
      le_min (h₂sz B hB).2 ((Finset.card_le_univ B).trans_eq (Fintype.card_fin n))⟩

/-- **Attainment for Borg–Feghali's Cross-Intersecting Sum Theorem**: for `1 ≤ n`, `1 ≤ r`,
and `r ≤ s`, the families `{finInitialSegment n r}` and
`{B ∈ univ | 1 ≤ #B ∧ #B ≤ s ∧ (B ∩ finInitialSegment n r).Nonempty}` are nonempty, satisfy
the size bounds `[1, r]` and `[1, s]`, are cross-intersecting, and attain
`#ℱ₁ + #ℱ₂ = 1 + ∑ i ∈ Finset.Icc 1 s, (n.choose i - (n - r).choose i)`. -/
theorem borgFeghali_crossIntersecting_attainment {n r s : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hrs : r ≤ s) :
    let E := Finset.finInitialSegment n r
    let ℱ₁ : Finset (Finset (Fin n)) := {E}
    let ℱ₂ : Finset (Finset (Fin n)) :=
      univ.filter fun B ↦ 1 ≤ #B ∧ #B ≤ s ∧ (B ∩ E).Nonempty
    ℱ₁.Nonempty ∧ ℱ₂.Nonempty ∧
      (∀ A ∈ ℱ₁, 1 ≤ #A ∧ #A ≤ r) ∧
      (∀ B ∈ ℱ₂, 1 ≤ #B ∧ #B ≤ s) ∧
      Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n))) ∧
      #ℱ₁ + #ℱ₂ = 1 + ∑ i ∈ Finset.Icc 1 s, (n.choose i - (n - r).choose i) := by
  dsimp only
  set E := Finset.finInitialSegment n r
  have hE_card : #E = min r n := by
    by_cases hrn : r ≤ n
    · rw [Nat.min_eq_left hrn]
      exact Finset.card_finInitialSegment_of_le hrn
    · have hE_univ : E = univ := by
        ext x
        simp only [E, Finset.mem_finInitialSegment, Finset.mem_univ, iff_true]
        exact x.isLt.trans (by omega)
      rw [hE_univ, Finset.card_univ, Fintype.card_fin, Nat.min_eq_right (by omega)]
  have hE_ge1 : 1 ≤ #E := by
    rw [hE_card]
    exact le_min hr hn
  have hE_le_r : #E ≤ r := by
    rw [hE_card]
    exact min_le_left r n
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega : 0 < #E)
  let ℱ₁ : Finset (Finset (Fin n)) := {E}
  let ℱ₂ : Finset (Finset (Fin n)) :=
    univ.filter fun B ↦ 1 ≤ #B ∧ #B ≤ s ∧ (B ∩ E).Nonempty
  have hE_mem₂ : E ∈ ℱ₂ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ E, hE_ge1, hE_le_r.trans hrs, by simpa using hE_ne⟩
  have hℱ₂_card : #ℱ₂ = ∑ i ∈ Finset.Icc 1 s, (n.choose i - (n - r).choose i) := by
    have hpart : #ℱ₂ = ∑ i ∈ Finset.Icc 1 (min s n), #{B ∈ ℱ₂ | #B = i} :=
      Finset.card_eq_sum_card_fiberwise (f := Finset.card) fun B hB ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hB
        exact Finset.mem_Icc.mpr ⟨hB.2.1,
          le_min hB.2.2.1 ((Finset.card_le_univ B).trans_eq (Fintype.card_fin n))⟩
    have hsum_eq : ∑ i ∈ Finset.Icc 1 (min s n), #{B ∈ ℱ₂ | #B = i} =
        ∑ i ∈ Finset.Icc 1 (min s n), (n.choose i - (n - r).choose i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hfilt : {B ∈ ℱ₂ | #B = i} =
          {B ∈ ((univ : Finset (Fin n)).powersetCard i) | ¬ Disjoint B E} := by
        ext B
        simp only [ℱ₂, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard_univ, Finset.not_disjoint_iff_nonempty_inter]
        constructor
        · rintro ⟨⟨_, _, hBE⟩, rfl⟩
          exact ⟨rfl, hBE⟩
        · rintro ⟨rfl, hBE⟩
          exact ⟨⟨hi.1, hi.2.trans (min_le_left s n), hBE⟩, rfl⟩
      rw [hfilt, card_powersetCard_not_disjoint E, hE_card, show n - min r n = n - r by omega]
    have hmin_eq : 1 + ∑ i ∈ Finset.Icc 1 (min s n), (n.choose i - (n - r).choose i) =
        1 + ∑ i ∈ Finset.Icc 1 s, (n.choose i - (n - r).choose i) :=
      (bfBound_eq_min_right n r s).symm
    omega
  refine ⟨Finset.singleton_nonempty E, ⟨E, hE_mem₂⟩, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_singleton] at hA
    rw [hA]
    exact ⟨hE_ge1, hE_le_r⟩
  · intro B hB
    rw [Finset.mem_filter] at hB
    exact ⟨hB.2.1, hB.2.2.1⟩
  · intro A hA B hB
    rw [Finset.mem_coe, Finset.mem_singleton] at hA
    subst hA
    rw [Finset.not_disjoint_iff_nonempty_inter, Finset.inter_comm]
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.2.2
  · rw [Finset.card_singleton E, hℱ₂_card]

end Papers.arxiv_2411_18426
end
