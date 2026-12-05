module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Lvzhou Li, Jingquan Luo,
   "Tolerant Quantum Junta Testing", arXiv:2411.02244, https://arxiv.org/abs/2411.02244.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2411_02244.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Intersecting Families and Probability Tools (`arXiv:2411.02244`, Sections 2.1–2.2)

This module proves the combinatorial and probabilistic preliminaries of `arXiv:2411.02244`:

## Main results

* `pBiasedPMF_toOuterMeasure_toReal`: equivalence between the `p`-biased random subset
  distribution `pBiasedPMF` and the combinatorial sum `pBiasedMeasure`.
* `pBiasedMeasure_le_pow_of_isTIntersecting` and `lemma_biased_measure_bound`
  (`main.tex` Lemma `lemma:biased measure bound`, Dinur–Safra / Friedgut): for any
  `t`-intersecting family `F` (`t ≥ 1`) and `0 ≤ p ≤ 1 / (t + 1)`, `μ_p(F) ≤ p^t`,
  proved unconditionally under standard Lean axioms via upward-closure, left-shifting, and
  coordinate-splitting induction.
* `fact_chernoff_upper`, `fact_chernoff_lower`, `fact_chernoff_two_sided`
  (`main.tex` Fact `fact:chernoff bound`): multiplicative Chernoff bounds derived from
  `CslibFrontier.Probability.Chernoff`.
* `fact_union_bound` (`main.tex` Fact `fact:union bound`): finite union bound for `PMF` events.
-/

public section

namespace Papers.arxiv_2411_02244

open Finset Cslib.Probability.PMF
open scoped ENNReal

/-! ### 1. Basic API for `pBiasedPMF` and `pBiasedMeasure` -/

/-- Nonnegativity of `pBiasedWeight p S` for `p ∈ [0, 1]`. -/
theorem pBiasedWeight_nonneg {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) : 0 ≤ pBiasedWeight p S := by
  rw [pBiasedWeight_eq]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Nonnegativity of `pBiasedMeasure p F` for `p ∈ [0, 1]`. -/
theorem pBiasedMeasure_nonneg {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset α)) : 0 ≤ pBiasedMeasure p F := by
  rw [pBiasedMeasure_eq_sum]
  exact Finset.sum_nonneg fun S _ => pBiasedWeight_nonneg hp0 hp1 S

/-- Monotonicity of `pBiasedMeasure p` under inclusion for `p ∈ [0, 1]`. -/
theorem pBiasedMeasure_mono {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {F₁ F₂ : Finset (Finset α)} (hsub : F₁ ⊆ F₂) :
    pBiasedMeasure p F₁ ≤ pBiasedMeasure p F₂ := by
  rw [pBiasedMeasure_eq_sum, pBiasedMeasure_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => pBiasedWeight_nonneg hp0 hp1 S

/-- The `p`-biased measure of the empty family is zero. -/
@[simp] theorem pBiasedMeasure_empty {α : Type*} [Fintype α] (p : ℝ) :
    pBiasedMeasure p (∅ : Finset (Finset α)) = 0 := by
  rw [pBiasedMeasure_eq_sum, Finset.sum_empty]

/-- Additivity of `pBiasedMeasure p` on disjoint families. -/
theorem pBiasedMeasure_union_disjoint {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ)
    {F₁ F₂ : Finset (Finset α)} (hd : Disjoint F₁ F₂) :
    pBiasedMeasure p (F₁ ∪ F₂) = pBiasedMeasure p F₁ + pBiasedMeasure p F₂ := by
  rw [pBiasedMeasure_eq_sum, pBiasedMeasure_eq_sum, pBiasedMeasure_eq_sum]
  exact Finset.sum_union hd

/-- Point mass of `pBiasedPMF α p` at a subset `S : Finset α`. -/
theorem pBiasedPMF_apply {α : Type*} [Fintype α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) :
    pBiasedPMF α p hp0 hp1 S = ENNReal.ofReal (pBiasedWeight p S) := by
  classical
  rw [pBiasedPMF_eq_map, PMF.map_apply, tsum_fintype]
  let f₀ : α → Bool := fun i => decide (i ∈ S)
  have hchar : ∀ f : α → Bool,
      (S = Finset.univ.filter (fun i => f i = true)) ↔ f = f₀ := by
    intro f
    constructor
    · intro h
      funext i
      have hi : i ∈ S ↔ f i = true := by
        rw [h]
        simp
      by_cases hfi : f i = true
      · simp [f₀, hfi, hi.mpr hfi]
      · have hnot : i ∉ S := fun hmem => hfi (hi.mp hmem)
        have hfb : f i = false := Bool.eq_false_iff.mpr hfi
        simp [f₀, hfb, hnot]
    · intro h
      subst h
      ext i
      simp [f₀]
  rw [Finset.sum_eq_single f₀]
  · have hEqS : Finset.univ.filter (fun i => f₀ i = true) = S := ((hchar f₀).mpr rfl).symm
    simp only [hEqS, ↓reduceIte, pi_apply]
    have hprod : ∏ i : α, bernoulliPMF p hp0 hp1 (f₀ i) =
        (∏ i ∈ S, ENNReal.ofReal p) * (∏ i ∈ Sᶜ, ENNReal.ofReal (1 - p)) := by
      rw [← Finset.prod_mul_prod_compl S (fun i => bernoulliPMF p hp0 hp1 (f₀ i))]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [f₀, hi]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp [f₀, hnot]
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    rw [← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_pow h1p,
      ← ENNReal.ofReal_mul (pow_nonneg hp0 _), pBiasedWeight_eq]
  · intro f _ hf
    have hne : ¬ (S = Finset.univ.filter (fun i => f i = true)) := mt (hchar f).mp hf
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ f₀) h

/-- The `p`-biased PMF event probability of a family `F` equals `pBiasedMeasure p F`. -/
theorem pBiasedPMF_toOuterMeasure_toReal {α : Type*} [Fintype α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset (Finset α)) :
    ((pBiasedPMF α p hp0 hp1).toOuterMeasure (F : Set (Finset α))).toReal =
      pBiasedMeasure p F := by
  classical
  rw [toOuterMeasure_apply_toReal, pBiasedMeasure_eq_sum]
  trans (∑ a : Finset α, if a ∈ F then (pBiasedPMF α p hp0 hp1 a).toReal else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ F <;> simp [ha]
  · rw [← Finset.sum_filter, show Finset.univ.filter (fun a => a ∈ F) = F by ext a; simp]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [pBiasedPMF_apply, ENNReal.toReal_ofReal (pBiasedWeight_nonneg hp0 hp1 S)]

/-! ### 2. Shifting and Splitting Machinery for `lemma:biased measure bound` -/

private def IsUpwardClosed {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃A B : Finset (Fin n)⦄, A ∈ F → A ⊆ B → B ∈ F

private def upwardClosure {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun B => ∃ A ∈ F, A ⊆ B

private lemma subset_upwardClosure {n : ℕ} (F : Finset (Finset (Fin n))) :
    F ⊆ upwardClosure F := fun A hA =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, Finset.Subset.refl _⟩

private lemma isUpwardClosed_upwardClosure {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsUpwardClosed (upwardClosure F) := by
  intro A B hA hAB
  obtain ⟨C, hCF, hCA⟩ := (Finset.mem_filter.mp hA).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hCF, hCA.trans hAB⟩

private lemma isTIntersecting_upwardClosure {n t : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsTIntersecting F t) : IsTIntersecting (upwardClosure F) t := by
  rw [isTIntersecting_iff] at hF ⊢
  intro B₁ hB₁ B₂ hB₂
  obtain ⟨A₁, hA₁, hsub₁⟩ := (Finset.mem_filter.mp hB₁).2
  obtain ⟨A₂, hA₂, hsub₂⟩ := (Finset.mem_filter.mp hB₂).2
  exact (hF A₁ hA₁ A₂ hA₂).trans (Finset.card_le_card (Finset.inter_subset_inter hsub₁ hsub₂))

/-- Single-set left-shift replacing `j` by `i` when `j ∈ A`, `i ∉ A`, and the shifted set is
not already in `F`. -/
private def shiftElem {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A ∧ insert i (A.erase j) ∉ F then insert i (A.erase j) else A

/-- Left-shift operator `S_{ij}(F)` on a family of subsets of `Fin n`. -/
private def shiftFamily {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  F.image (shiftElem i j F)

/-- A family is left-shifted if for every `A ∈ F` and `i < j` with `j ∈ A` and `i ∉ A`,
`insert i (A.erase j) ∈ F`. -/
private def IsLeftShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃A : Finset (Fin n)⦄, A ∈ F → ∀ ⦃i j : Fin n⦄, i < j → j ∈ A → i ∉ A →
    insert i (A.erase j) ∈ F

private lemma card_shiftElem {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) : (shiftElem i j F A).card = A.card := by
  unfold shiftElem
  split_ifs with h
  · rcases h with ⟨hj, hi, _⟩
    have hi' : i ∉ A.erase j := fun hmem => hi (Finset.mem_of_mem_erase hmem)
    rw [Finset.card_insert_of_notMem hi', Finset.card_erase_of_mem hj]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hj⟩)
  · rfl

private lemma shiftElem_injOn {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (F : Finset (Finset (Fin n))) :
    Set.InjOn (shiftElem i j F) (F : Set (Finset (Fin n))) := by
  intro A hA B hB hEq
  unfold shiftElem at hEq
  split_ifs at hEq with h1 h2 h2
  · rcases h1 with ⟨hjA, hiA, _⟩
    rcases h2 with ⟨hjB, hiB, _⟩
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [hiA, hiB]
    · by_cases hxj : x = j
      · subst hxj; simp [hjA, hjB]
      · have hmem := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_insert, Finset.mem_erase, hxi, hxj, false_or, ne_eq,
          not_false_eq_true, true_and] at hmem
        exact hmem
  · exfalso
    exact h1.2.2 (hEq ▸ hB)
  · exfalso
    exact h2.2.2 (hEq.symm ▸ hA)
  · exact hEq

private lemma pBiasedMeasure_shiftFamily {n : ℕ} {i j : Fin n} (hij : i ≠ j) (p : ℝ)
    (F : Finset (Finset (Fin n))) :
    pBiasedMeasure p (shiftFamily i j F) = pBiasedMeasure p F := by
  rw [pBiasedMeasure_eq_sum, pBiasedMeasure_eq_sum, shiftFamily,
    Finset.sum_image (shiftElem_injOn hij F)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pBiasedWeight_eq, pBiasedWeight_eq, card_shiftElem]

private lemma isTIntersecting_shiftFamily {n t : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} (hF : IsTIntersecting F t) :
    IsTIntersecting (shiftFamily i j F) t := by
  rw [isTIntersecting_iff] at hF ⊢
  intro A' hA' B' hB'
  obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA'
  obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp hB'
  unfold shiftElem
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨hjA, hiA, _⟩
    rcases h2 with ⟨hjB, hiB, _⟩
    have hEq : insert i (A.erase j) ∩ insert i (B.erase j) = insert i ((A ∩ B).erase j) := by
      ext x
      by_cases hxi : x = i
      · subst hxi; simp
      · by_cases hxj : x = j
        · subst hxj; simp [hij.symm]
        · simp [hxi, hxj]
    rw [hEq]
    have hiAB : i ∉ (A ∩ B).erase j := fun hm => hiA (Finset.mem_inter.mp
      (Finset.mem_of_mem_erase hm)).1
    have hjAB : j ∈ A ∩ B := Finset.mem_inter.mpr ⟨hjA, hjB⟩
    rw [Finset.card_insert_of_notMem hiAB, Finset.card_erase_of_mem hjAB,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hjAB⟩)]
    exact hF A hAF B hBF
  · rcases h1 with ⟨hjA, hiA, _⟩
    by_cases hjB : j ∈ B
    · by_cases hiB : i ∈ B
      · have hEq : insert i ((A ∩ B).erase j) ⊆ insert i (A.erase j) ∩ B := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hiB⟩
          · rcases Finset.mem_erase.mp hx' with ⟨hxj, hxAB⟩
            rcases Finset.mem_inter.mp hxAB with ⟨hxA, hxB⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxA⟩),
              hxB⟩
        have hcard : (insert i ((A ∩ B).erase j)).card = (A ∩ B).card := by
          have hiAB : i ∉ (A ∩ B).erase j := fun hm =>
            hiA (Finset.mem_inter.mp (Finset.mem_of_mem_erase hm)).1
          have hjAB : j ∈ A ∩ B := Finset.mem_inter.mpr ⟨hjA, hjB⟩
          rw [Finset.card_insert_of_notMem hiAB, Finset.card_erase_of_mem hjAB,
            Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hjAB⟩)]
        exact (hF A hAF B hBF).trans (hcard ▸ Finset.card_le_card hEq)
      · have hBstar : insert i (B.erase j) ∈ F := by
          by_contra hnot
          exact h2 ⟨hjB, hiB, hnot⟩
        have hEq : insert i (A.erase j) ∩ B = A ∩ insert i (B.erase j) := by
          ext x
          by_cases hxi : x = i
          · subst hxi; simp [hiA, hiB]
          · by_cases hxj : x = j
            · subst hxj; simp [hij.symm]
            · simp [hxi, hxj]
        rw [hEq]
        exact hF A hAF _ hBstar
    · have hsub : A ∩ B ⊆ insert i (A.erase j) ∩ B := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
        have hxj : x ≠ j := fun h => hjB (h ▸ hxB)
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxA⟩), hxB⟩
      exact (hF A hAF B hBF).trans (Finset.card_le_card hsub)
  · rcases h2 with ⟨hjB, hiB, _⟩
    by_cases hjA : j ∈ A
    · by_cases hiA : i ∈ A
      · have hEq : insert i ((A ∩ B).erase j) ⊆ A ∩ insert i (B.erase j) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨hiA, Finset.mem_insert_self _ _⟩
          · rcases Finset.mem_erase.mp hx' with ⟨hxj, hxAB⟩
            rcases Finset.mem_inter.mp hxAB with ⟨hxA, hxB⟩
            exact Finset.mem_inter.mpr ⟨hxA,
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxB⟩)⟩
        have hcard : (insert i ((A ∩ B).erase j)).card = (A ∩ B).card := by
          have hiAB : i ∉ (A ∩ B).erase j := fun hm =>
            hiB (Finset.mem_inter.mp (Finset.mem_of_mem_erase hm)).2
          have hjAB : j ∈ A ∩ B := Finset.mem_inter.mpr ⟨hjA, hjB⟩
          rw [Finset.card_insert_of_notMem hiAB, Finset.card_erase_of_mem hjAB,
            Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hjAB⟩)]
        exact (hF A hAF B hBF).trans (hcard ▸ Finset.card_le_card hEq)
      · have hAstar : insert i (A.erase j) ∈ F := by
          by_contra hnot
          exact h1 ⟨hjA, hiA, hnot⟩
        have hEq : A ∩ insert i (B.erase j) = insert i (A.erase j) ∩ B := by
          ext x
          by_cases hxi : x = i
          · subst hxi; simp [hiA, hiB]
          · by_cases hxj : x = j
            · subst hxj; simp [hij.symm]
            · simp [hxi, hxj]
        rw [hEq]
        exact hF _ hAstar B hBF
    · have hsub : A ∩ B ⊆ A ∩ insert i (B.erase j) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
        have hxj : x ≠ j := fun h => hjA (h ▸ hxA)
        exact Finset.mem_inter.mpr
          ⟨hxA, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxB⟩)⟩
      exact (hF A hAF B hBF).trans (Finset.card_le_card hsub)
  · exact hF A hAF B hBF

private lemma isUpwardClosed_shiftFamily {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : Finset (Finset (Fin n))} (hup : IsUpwardClosed F) :
    IsUpwardClosed (shiftFamily i j F) := by
  intro A' B' hA' hsub
  obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA'
  have hmem_stay : ∀ C ∈ F, (j ∈ C ∧ i ∉ C → insert i (C.erase j) ∈ F) →
      C ∈ shiftFamily i j F := by
    intro C hCF hcond
    refine Finset.mem_image.mpr ⟨C, hCF, ?_⟩
    unfold shiftElem
    split_ifs with h
    · exfalso; exact h.2.2 (hcond ⟨h.1, h.2.1⟩)
    · rfl
  by_cases hiB : i ∈ B'
  · by_cases hjB : j ∈ B'
    · have hBF : B' ∈ F := by
        unfold shiftElem at hsub
        split_ifs at hsub with h
        · have hAsub : A ⊆ B' := by
            intro x hx
            by_cases hxj : x = j
            · exact hxj ▸ hjB
            · exact hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩))
          exact hup hAF hAsub
        · exact hup hAF hsub
      exact hmem_stay B' hBF (fun h => absurd hiB h.2)
    · unfold shiftElem at hsub
      split_ifs at hsub with h
      · have hAsub : A ⊆ insert j (B'.erase i) := by
          intro x hx
          by_cases hxj : x = j
          · exact hxj ▸ Finset.mem_insert_self _ _
          · have hxi : x ≠ i := fun hxi' => h.2.1 (hxi' ▸ hx)
            have hxB : x ∈ B' := hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩))
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxB⟩)
        have hBhashF : insert j (B'.erase i) ∈ F := hup hAF hAsub
        by_cases hBF : B' ∈ F
        · exact hmem_stay B' hBF (fun h' => absurd h'.1 hjB)
        · refine Finset.mem_image.mpr ⟨insert j (B'.erase i), hBhashF, ?_⟩
          have hEq : insert i ((insert j (B'.erase i)).erase j) = B' := by
            ext x
            by_cases hxi : x = i
            · subst hxi; simp [hiB]
            · by_cases hxj : x = j
              · subst hxj; simp [hjB, hij.symm]
              · simp [hxi, hxj]
          have hnotF : insert i ((insert j (B'.erase i)).erase j) ∉ F := by rwa [hEq]
          unfold shiftElem
          have hj_in : j ∈ insert j (B'.erase i) := Finset.mem_insert_self _ _
          have hi_not : i ∉ insert j (B'.erase i) := by simp [hij]
          split_ifs with hc
          · exact hEq
          · exfalso; exact hc ⟨hj_in, hi_not, hnotF⟩
      · exact hmem_stay B' (hup hAF hsub) (fun h' => absurd h'.1 hjB)
  · have hnotshift : ¬ (j ∈ A ∧ i ∉ A ∧ insert i (A.erase j) ∉ F) := by
      intro h
      unfold shiftElem at hsub
      split_ifs at hsub
      exact hiB (hsub (Finset.mem_insert_self _ _))
    unfold shiftElem at hsub
    split_ifs at hsub
    have hBF : B' ∈ F := hup hAF hsub
    refine hmem_stay B' hBF ?_
    rintro ⟨hjB, _⟩
    by_cases hjA : j ∈ A
    · have hiA : i ∉ A := fun h => hiB (hsub h)
      have hAstar : insert i (A.erase j) ∈ F := by
        by_contra hnot
        exact hnotshift ⟨hjA, hiA, hnot⟩
      have hsub' : insert i (A.erase j) ⊆ insert i (B'.erase j) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_erase.mp hx' with ⟨hxj, hxA⟩
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hsub hxA⟩)
      exact hup hAstar hsub'
    · have hsub' : A ⊆ insert i (B'.erase j) := by
        intro x hx
        have hxj : x ≠ j := fun h => hjA (h ▸ hx)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hsub hx⟩)
      exact hup hAF hsub'

private def weightPotential {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ F, ∑ a ∈ A, a.val

private lemma weightPotential_shiftFamily_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {F : Finset (Finset (Fin n))} {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ F)
    (hj₀ : j ∈ A₀) (hi₀ : i ∉ A₀) (hnot : insert i (A₀.erase j) ∉ F) :
    weightPotential (shiftFamily i j F) < weightPotential F := by
  unfold weightPotential shiftFamily
  rw [Finset.sum_image (shiftElem_injOn (ne_of_lt hij) F)]
  have hle : ∀ A ∈ F, (∑ a ∈ shiftElem i j F A, a.val) ≤ ∑ a ∈ A, a.val := by
    intro A _
    unfold shiftElem
    split_ifs with h
    · rcases h with ⟨hj, hi, _⟩
      have hi' : i ∉ A.erase j := fun hm => hi (Finset.mem_of_mem_erase hm)
      rw [Finset.sum_insert hi']
      have hsum := Finset.add_sum_erase A (fun a : Fin n => a.val) hj
      omega
    · exact le_rfl
  have hlt : (∑ a ∈ shiftElem i j F A₀, a.val) < ∑ a ∈ A₀, a.val := by
    unfold shiftElem
    split_ifs with hc
    · have hi' : i ∉ A₀.erase j := fun hm => hi₀ (Finset.mem_of_mem_erase hm)
      rw [Finset.sum_insert hi']
      have hsum := Finset.add_sum_erase A₀ (fun a : Fin n => a.val) hj₀
      have hval : i.val < j.val := hij
      omega
    · exfalso; exact hc ⟨hj₀, hi₀, hnot⟩
  exact Finset.sum_lt_sum hle ⟨A₀, hA₀, hlt⟩

private lemma exists_leftShifted_upwardClosed {n t : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset (Fin n))) (hF : IsTIntersecting F t) :
    ∃ F' : Finset (Finset (Fin n)),
      IsTIntersecting F' t ∧ IsUpwardClosed F' ∧ IsLeftShifted F' ∧
        pBiasedMeasure p F ≤ pBiasedMeasure p F' := by
  suffices hmain : ∀ m : ℕ, ∀ G : Finset (Finset (Fin n)),
      weightPotential G = m → IsTIntersecting G t → IsUpwardClosed G →
      ∃ G' : Finset (Finset (Fin n)),
        IsTIntersecting G' t ∧ IsUpwardClosed G' ∧ IsLeftShifted G' ∧
          pBiasedMeasure p G = pBiasedMeasure p G' by
    obtain ⟨G', h1, h2, h3, h4⟩ := hmain (weightPotential (upwardClosure F)) (upwardClosure F)
      rfl (isTIntersecting_upwardClosure hF) (isUpwardClosed_upwardClosure F)
    exact ⟨G', h1, h2, h3,
      (pBiasedMeasure_mono hp0 hp1 (subset_upwardClosure F)).trans_eq h4⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hm hGt hGup
    by_cases hls : IsLeftShifted G
    · exact ⟨G, hGt, hGup, hls, rfl⟩
    · simp only [IsLeftShifted, not_forall] at hls
      obtain ⟨A₀, hA₀, i, j, hij, hj₀, hi₀, hnot⟩ := hls
      have hlt : weightPotential (shiftFamily i j G) < m :=
        hm ▸ weightPotential_shiftFamily_lt hij hA₀ hj₀ hi₀ hnot
      obtain ⟨G', h1, h2, h3, h4⟩ := ih _ hlt (shiftFamily i j G) rfl
        (isTIntersecting_shiftFamily (ne_of_lt hij) hGt)
        (isUpwardClosed_shiftFamily (ne_of_lt hij) hGup)
      exact ⟨G', h1, h2, h3,
        (pBiasedMeasure_shiftFamily (ne_of_lt hij) p G).symm.trans h4⟩

/-- Inductive step on `Fin n` for `pBiasedMeasure_le_pow_of_isTIntersecting`. -/
private lemma pBiasedMeasure_le_pow_fin :
    ∀ n : ℕ, ∀ {t : ℕ} {p : ℝ}, 1 ≤ t → 0 ≤ p → p ≤ 1 / (t + 1 : ℝ) →
      ∀ F : Finset (Finset (Fin n)), IsTIntersecting F t → pBiasedMeasure p F ≤ p ^ t
  | 0, t, p, ht, hp0, _, F, hF => by
    have hF' := isTIntersecting_iff.mp hF
    have hEmpty : F = ∅ := by
      ext A
      simp only [Finset.notMem_empty, iff_false]
      intro hA
      have hcard := hF' A hA A hA
      simp only [Finset.inter_self, Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty A)] at hcard
      omega
    rw [hEmpty, pBiasedMeasure_empty]
    positivity
  | n + 1, t, p, ht, hp0, hp_ub, F, hF => by
    have hF' := isTIntersecting_iff.mp hF
    have hp_half : p ≤ 1 / 2 := by
      have ht2 : (2 : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (show 2 ≤ t + 1 by omega)
      exact hp_ub.trans (one_div_le_one_div_of_le (by norm_num) ht2)
    have hp1 : p ≤ 1 := hp_half.trans (by norm_num)
    by_cases hnt : n + 1 ≤ t
    · by_cases hlt : n + 1 < t
      · have hEmpty : F = ∅ := by
          ext A
          simp only [Finset.notMem_empty, iff_false]
          intro hA
          have h1 := hF' A hA A hA
          rw [Finset.inter_self] at h1
          have h2 : A.card ≤ n + 1 := by
            simpa [Fintype.card_fin] using Finset.card_le_univ A
          omega
        rw [hEmpty, pBiasedMeasure_empty]
        positivity
      · have heq : n + 1 = t := by omega
        have hsub : F ⊆ {Finset.univ} := by
          intro A hA
          rw [Finset.mem_singleton]
          have h1 := hF' A hA A hA
          rw [Finset.inter_self] at h1
          exact Finset.eq_univ_of_card A (le_antisymm
            (by simpa [Fintype.card_fin] using Finset.card_le_univ A)
            (by simpa [Fintype.card_fin, heq] using h1))
        calc pBiasedMeasure p F
            ≤ pBiasedMeasure p {Finset.univ} := pBiasedMeasure_mono hp0 hp1 hsub
          _ = p ^ t := by
              rw [pBiasedMeasure_eq_sum, Finset.sum_singleton, pBiasedWeight_eq]
              simp [Fintype.card_fin, heq]
    · have htn : t ≤ n := by omega
      obtain ⟨G, hGt, hGup, hGls, hFG⟩ :=
        exists_leftShifted_upwardClosed p hp0 hp1 F hF
      have hGt' := isTIntersecting_iff.mp hGt
      refine hFG.trans ?_
      let lift : Finset (Fin n) → Finset (Fin (n + 1)) := fun A => A.map Fin.castSuccEmb
      let liftIns : Finset (Fin n) → Finset (Fin (n + 1)) :=
        fun A => insert (Fin.last n) (lift A)
      let G₀ : Finset (Finset (Fin n)) := Finset.univ.filter fun A => lift A ∈ G
      let G₁ : Finset (Finset (Fin n)) := Finset.univ.filter fun A => liftIns A ∈ G
      have hG₀₁ : G₀ ⊆ G₁ := by
        intro A hA
        have hmem : lift A ∈ G := (Finset.mem_filter.mp hA).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hGup hmem (Finset.subset_insert _ _)⟩
      let H : Finset (Finset (Fin n)) := G₁ \ G₀
      have hG_eq : pBiasedMeasure p G = pBiasedMeasure p G₀ + p * pBiasedMeasure p H := by
        let G_no := G.filter fun B => Fin.last n ∉ B
        let G_yes := G.filter fun B => Fin.last n ∈ B
        have hpart : pBiasedMeasure p G = pBiasedMeasure p G_no + pBiasedMeasure p G_yes := by
          rw [pBiasedMeasure_eq_sum, pBiasedMeasure_eq_sum, pBiasedMeasure_eq_sum,
            ← Finset.sum_filter_add_sum_filter_not G (fun B => Fin.last n ∈ B), add_comm]
        have hno_eq : G_no = G₀.image lift := by
          ext B
          simp only [G_no, G₀, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hBG, hlast⟩
            let A : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ B
            have hEq : lift A = B := by
              ext x
              cases x using Fin.lastCases with
              | last =>
                simp only [lift, Finset.mem_map, Fin.castSuccEmb_apply, hlast, iff_false,
                  not_exists, not_and]
                intro i _
                exact Fin.castSucc_ne_last i
              | cast i =>
                simp [lift, A]
            exact ⟨A, hEq.symm ▸ hBG, hEq⟩
          · rintro ⟨A, hAG, rfl⟩
            refine ⟨hAG, ?_⟩
            simp only [lift, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro i _
            exact Fin.castSucc_ne_last i
        have hyes_eq : G_yes = G₁.image liftIns := by
          ext B
          simp only [G_yes, G₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hBG, hlast⟩
            let A : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ B
            have hEq : liftIns A = B := by
              ext x
              cases x using Fin.lastCases with
              | last => simp [liftIns, hlast]
              | cast i =>
                simp [liftIns, lift, A, Fin.castSucc_ne_last i]
            exact ⟨A, hEq.symm ▸ hBG, hEq⟩
          · rintro ⟨A, hAG, rfl⟩
            exact ⟨hAG, Finset.mem_insert_self _ _⟩
        have hlift_inj : Function.Injective lift := by
          intro A₁ A₂ h
          ext i
          have := Finset.ext_iff.mp h i.castSucc
          simpa [lift] using this
        have hliftIns_inj : Function.Injective liftIns := by
          intro A₁ A₂ h
          ext i
          have := Finset.ext_iff.mp h i.castSucc
          simpa [liftIns, lift, Fin.castSucc_ne_last i] using this
        have hlast_not_lift : ∀ A : Finset (Fin n), Fin.last n ∉ lift A := by
          intro A h
          rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i hi
        have hm_no : pBiasedMeasure p G_no = (1 - p) * pBiasedMeasure p G₀ := by
          rw [hno_eq, pBiasedMeasure_eq_sum, Finset.sum_image (fun _ _ _ _ h => hlift_inj h),
            pBiasedMeasure_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [pBiasedWeight_eq, pBiasedWeight_eq]
          have hcard : (lift A).card = A.card := Finset.card_map _
          have hle : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
          rw [hcard, Fintype.card_fin, Fintype.card_fin,
            show n + 1 - A.card = (n - A.card) + 1 by omega, pow_succ]
          ring
        have hm_yes : pBiasedMeasure p G_yes = p * pBiasedMeasure p G₁ := by
          rw [hyes_eq, pBiasedMeasure_eq_sum, Finset.sum_image (fun _ _ _ _ h => hliftIns_inj h),
            pBiasedMeasure_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [pBiasedWeight_eq, pBiasedWeight_eq]
          have hcard : (liftIns A).card = A.card + 1 := by
            rw [Finset.card_insert_of_notMem (hlast_not_lift A), Finset.card_map]
          have hle : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
          rw [hcard, Fintype.card_fin, Fintype.card_fin,
            show n + 1 - (A.card + 1) = n - A.card by omega, pow_succ]
          ring
        have hG₁_split : pBiasedMeasure p G₁ = pBiasedMeasure p G₀ + pBiasedMeasure p H := by
          have hunion : G₀ ∪ H = G₁ := Finset.union_sdiff_of_subset hG₀₁
          rw [← hunion, pBiasedMeasure_union_disjoint p disjoint_sdiff_self_right]
        rw [hpart, hm_no, hm_yes, hG₁_split]
        ring
      have hKey : ∀ H₁ ∈ H, ∀ H₂ ∈ H, (H₁ ∩ H₂).card < t →
          H₁ ∪ H₂ = Finset.univ ∧ (H₁ ∩ H₂).card = t - 1 := by
        intro H₁ hH₁ H₂ hH₂ hlt
        have h1G : liftIns H₁ ∈ G := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH₁).1).2
        have h2G : liftIns H₂ ∈ G := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH₂).1).2
        have hlast_not : ∀ A : Finset (Fin n), Fin.last n ∉ lift A := by
          intro A h; rcases Finset.mem_map.mp h with ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
        have hinter_card : (liftIns H₁ ∩ liftIns H₂).card = (H₁ ∩ H₂).card + 1 := by
          have hEq : liftIns H₁ ∩ liftIns H₂ = insert (Fin.last n) (lift (H₁ ∩ H₂)) := by
            ext x
            cases x using Fin.lastCases with
            | last => simp [liftIns]
            | cast i => simp [liftIns, lift, Fin.castSucc_ne_last i]
          rw [hEq, Finset.card_insert_of_notMem (hlast_not _), Finset.card_map]
        have hge : t ≤ (H₁ ∩ H₂).card + 1 := hinter_card ▸ hGt' _ h1G _ h2G
        have heq_t : (H₁ ∩ H₂).card = t - 1 := by omega
        refine ⟨?_, heq_t⟩
        by_contra hne
        have hss : H₁ ∪ H₂ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
        obtain ⟨x, _, hx_not⟩ := Finset.exists_of_ssubset hss
        rw [Finset.mem_union, not_or] at hx_not
        have hx_not_lift : x.castSucc ∉ liftIns H₁ := by
          simp [liftIns, lift, Fin.castSucc_ne_last x, hx_not.1]
        have hshift : insert x.castSucc ((liftIns H₁).erase (Fin.last n)) ∈ G :=
          hGls h1G (Fin.castSucc_lt_last x) (Finset.mem_insert_self _ _) hx_not_lift
        have hinter2 : insert x.castSucc ((liftIns H₁).erase (Fin.last n)) ∩ liftIns H₂ =
            lift (H₁ ∩ H₂) := by
          ext y
          cases y using Fin.lastCases with
          | last =>
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, ne_eq,
              not_true_eq_false, false_and, or_false, lift, Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨h, _⟩
              exact absurd h.symm (Fin.castSucc_ne_last x)
            · rintro ⟨a, _, ha⟩
              exact absurd ha (Fin.castSucc_ne_last a)
          | cast i =>
            by_cases hix : i = x
            · subst hix
              simp [liftIns, lift, Fin.castSucc_ne_last i, hx_not.1, hx_not.2]
            · simp [liftIns, lift, Fin.castSucc_ne_last i, hix]
        have hgt2 := hGt' _ hshift _ h2G
        rw [hinter2, Finset.card_map] at hgt2
        omega
      let Ha (a : ℕ) : Finset (Finset (Fin n)) := H.filter fun A => A.card = a
      let S : ℕ := n + t - 1
      have hmid_exists : ∀ a : ℕ, 2 * a = S →
          ∃ Hmid : Finset (Finset (Fin n)),
            Hmid ⊆ Ha a ∧ IsTIntersecting Hmid t ∧
              p * pBiasedMeasure p (Ha a) ≤ pBiasedMeasure p Hmid := by
        intro a ha
        have ha_ge_t : t ≤ a := by omega
        have hn_pos : 0 < n := by omega
        have hsum : ∑ x : Fin n, ((Ha a).filter fun A => x ∉ A).card =
            (Ha a).card * (n - a) := by
          calc ∑ x : Fin n, ((Ha a).filter fun A => x ∉ A).card
              = ∑ x : Fin n, ∑ A ∈ Ha a, if x ∉ A then 1 else 0 := by
                  simp [Finset.card_filter]
            _ = ∑ A ∈ Ha a, ∑ x : Fin n, if x ∉ A then 1 else 0 := Finset.sum_comm
            _ = ∑ A ∈ Ha a, (n - a) := by
                  refine Finset.sum_congr rfl fun A hA => ?_
                  have hcardA : A.card = a := (Finset.mem_filter.mp hA).2
                  rw [← Finset.card_filter]
                  have hEq : Finset.univ.filter (fun x : Fin n => x ∉ A) = Aᶜ := by
                    ext x; simp
                  rw [hEq, Finset.card_compl, Fintype.card_fin, hcardA]
            _ = (Ha a).card * (n - a) := by simp
        have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
          have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
          exact Finset.univ_nonempty
        obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
          (fun x => ((Ha a).filter fun A => x ∉ A).card) hne_fin
        have havg : (Ha a).card * (n - a) ≤ n * ((Ha a).filter fun A => x₀ ∉ A).card := by
          calc (Ha a).card * (n - a)
              = ∑ x : Fin n, ((Ha a).filter fun A => x ∉ A).card := hsum.symm
            _ ≤ ∑ _x : Fin n, ((Ha a).filter fun A => x₀ ∉ A).card :=
                Finset.sum_le_sum fun x _ => hx₀ x (Finset.mem_univ x)
            _ = n * ((Ha a).filter fun A => x₀ ∉ A).card := by simp
        let Hmid := (Ha a).filter fun A => x₀ ∉ A
        refine ⟨Hmid, Finset.filter_subset _ _, ?_, ?_⟩
        · rw [isTIntersecting_iff]
          intro A hA B hB
          by_contra hlt
          push Not at hlt
          have hAH : A ∈ H := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
          have hBH : B ∈ H := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
          have huniv := (hKey A hAH B hBH hlt).1
          have hmem : x₀ ∈ A ∪ B := huniv ▸ Finset.mem_univ x₀
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact (Finset.mem_filter.mp hA).2 h1
          · exact (Finset.mem_filter.mp hB).2 h2
        · have hwt : ∀ C ⊆ Ha a,
              pBiasedMeasure p C = (C.card : ℝ) * (p ^ a * (1 - p) ^ (n - a)) := by
            intro C hC
            rw [pBiasedMeasure_eq_sum]
            have hcongr : ∑ A ∈ C, pBiasedWeight p A =
                ∑ _A ∈ C, (p ^ a * (1 - p) ^ (n - a)) := by
              refine Finset.sum_congr rfl fun A hA => ?_
              rw [pBiasedWeight_eq, Fintype.card_fin, (Finset.mem_filter.mp (hC hA)).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hwt Hmid (Finset.filter_subset _ _), hwt (Ha a) (Finset.Subset.refl _)]
          have hw_nonneg : 0 ≤ p ^ a * (1 - p) ^ (n - a) := by
            have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
            positivity
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hw_nonneg
          have hratio : p * (n : ℝ) ≤ (n - a : ℕ) := by
            have hn_eq : n = 2 * a - t + 1 := by omega
            have hna : n - a = a - t + 1 := by omega
            have h1 : p * ((t : ℝ) + 1) ≤ 1 := by
              have htpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
              exact (le_div_iff₀ htpos).mp hp_ub
            have h2 : (n : ℝ) ≤ ((t : ℝ) + 1) * ((n - a : ℕ) : ℝ) := by
              have hnat : n ≤ (t + 1) * (n - a) := by
                have hexp : (t + 1) * (a - t + 1) = (2 * a - t + 1) + (t - 1) * (a - t) := by
                  zify [ha_ge_t, ht, show t ≤ 2 * a by omega]
                  ring
                rw [hna, hn_eq, hexp]
                omega
              exact_mod_cast hnat
            have htpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
            nlinarith
          have havgR : ((Ha a).card : ℝ) * ((n - a : ℕ) : ℝ) ≤ (n : ℝ) * (Hmid.card : ℝ) := by
            exact_mod_cast havg
          have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
          have hmul : (n : ℝ) * (p * (Ha a).card) ≤ (n : ℝ) * (Hmid.card : ℝ) := by
            calc (n : ℝ) * (p * (Ha a).card)
                = ((Ha a).card : ℝ) * (p * (n : ℝ)) := by ring
              _ ≤ ((Ha a).card : ℝ) * ((n - a : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
              _ ≤ (n : ℝ) * (Hmid.card : ℝ) := havgR
          exact le_of_mul_le_mul_left hmul hn_posR
      classical
      let layerPick (a : ℕ) : Finset (Finset (Fin n)) :=
        if hgt : S < a then Ha a
        else if hlt : 2 * a < S then
          if pBiasedMeasure p (Ha (S - a)) ≤ pBiasedMeasure p (Ha a) then Ha a else ∅
        else if hgt2 : S < 2 * a then
          if pBiasedMeasure p (Ha (S - a)) < pBiasedMeasure p (Ha a) then Ha a else ∅
        else
          (hmid_exists a (by omega)).choose
      have hlayer_sub : ∀ a, layerPick a ⊆ Ha a := by
        intro a
        dsimp only [layerPick]
        split_ifs with h1 h2 h3 h4 h5
        · exact Finset.Subset.refl _
        · exact Finset.Subset.refl _
        · exact Finset.empty_subset _
        · exact Finset.Subset.refl _
        · exact Finset.empty_subset _
        · exact (hmid_exists a (by omega)).choose_spec.1
      let Hplus : Finset (Finset (Fin n)) := (Finset.range (n + 1)).biUnion layerPick
      have hHplus_sub : Hplus ⊆ H := by
        intro A hA
        rcases Finset.mem_biUnion.mp hA with ⟨a, _, hAa⟩
        exact (Finset.mem_filter.mp (hlayer_sub a hAa)).1
      have hHplus_inter : IsTIntersecting Hplus t := by
        rw [isTIntersecting_iff]
        intro A hA B hB
        rcases Finset.mem_biUnion.mp hA with ⟨a, _, hAa⟩
        rcases Finset.mem_biUnion.mp hB with ⟨b, _, hBb⟩
        have hAcard : A.card = a := (Finset.mem_filter.mp (hlayer_sub a hAa)).2
        have hBcard : B.card = b := (Finset.mem_filter.mp (hlayer_sub b hBb)).2
        by_contra hlt
        push Not at hlt
        have ⟨huniv, hinter⟩ := hKey A (hHplus_sub hA) B (hHplus_sub hB) hlt
        have hsum_card : a + b = S := by
          have huc := Finset.card_union_add_card_inter A B
          rw [huniv, Finset.card_univ, Fintype.card_fin, hAcard, hBcard, hinter] at huc
          omega
        rcases lt_trichotomy a b with hab | rfl | hba
        · have h1a : ¬ S < a := by omega
          have h2a : 2 * a < S := by omega
          have h1b : ¬ S < b := by omega
          have h2b : ¬ 2 * b < S := by omega
          have h3b : S < 2 * b := by omega
          have hSb : S - a = b := by omega
          have hSa : S - b = a := by omega
          simp only [layerPick, h1a, h2a, h1b, h2b, h3b, hSb, hSa, ↓reduceDIte] at hAa hBb
          split_ifs at hAa with hle
          · split_ifs at hBb with hlt'
            · linarith
            · simp at hBb
          · simp at hAa
        · have h1a : ¬ S < a := by omega
          have h2a : ¬ 2 * a < S := by omega
          have h3a : ¬ S < 2 * a := by omega
          simp only [layerPick, h1a, h2a, h3a, ↓reduceDIte] at hAa hBb
          have := isTIntersecting_iff.mp (hmid_exists a (by omega)).choose_spec.2.1 A hAa B hBb
          omega
        · have h1a : ¬ S < a := by omega
          have h2a : ¬ 2 * a < S := by omega
          have h3a : S < 2 * a := by omega
          have h1b : ¬ S < b := by omega
          have h2b : 2 * b < S := by omega
          have hSb : S - a = b := by omega
          have hSa : S - b = a := by omega
          simp only [layerPick, h1a, h2a, h3a, h1b, h2b, hSb, hSa, ↓reduceDIte] at hAa hBb
          split_ifs at hAa with hlt'
          · split_ifs at hBb with hle
            · linarith
            · simp at hBb
          · simp at hAa
      have hH_part : H = (Finset.range (n + 1)).biUnion Ha := by
        ext A
        simp only [Ha, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hA
          have hle : A.card < n + 1 := by
            have := Finset.card_le_univ A
            rw [Fintype.card_fin] at this
            omega
          exact ⟨A.card, hle, hA, rfl⟩
        · rintro ⟨_, _, hA, _⟩
          exact hA
      have hHa_disj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) Ha := by
        intro a _ b _ hab
        change Disjoint (Ha a) (Ha b)
        rw [Finset.disjoint_left]
        intro A hAa hAb
        exact hab ((Finset.mem_filter.mp hAa).2.symm.trans (Finset.mem_filter.mp hAb).2)
      have hLP_disj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) layerPick :=
        fun a ha b hb hab =>
          (hHa_disj ha hb hab).mono (hlayer_sub a) (hlayer_sub b)
      have hH_meas : pBiasedMeasure p H = ∑ a ∈ Finset.range (n + 1), pBiasedMeasure p (Ha a) := by
        rw [hH_part, pBiasedMeasure_eq_sum, Finset.sum_biUnion hHa_disj]
        exact Finset.sum_congr rfl fun _ _ => (pBiasedMeasure_eq_sum _ _).symm
      have hHplus_meas : pBiasedMeasure p Hplus =
          ∑ a ∈ Finset.range (n + 1), pBiasedMeasure p (layerPick a) := by
        rw [pBiasedMeasure_eq_sum, Finset.sum_biUnion hLP_disj]
        exact Finset.sum_congr rfl fun _ _ => (pBiasedMeasure_eq_sum _ _).symm
      have hHplus_bound : p * pBiasedMeasure p H ≤ pBiasedMeasure p Hplus := by
        rw [hH_meas, hHplus_meas]
        have hpair : ∀ a ∈ Finset.range (n + 1),
            p * pBiasedMeasure p (Ha a) ≤
              if a ≤ S ∧ S - a < n + 1 ∧ 2 * a ≠ S then
                (pBiasedMeasure p (layerPick a) + pBiasedMeasure p (layerPick (S - a))) -
                  p * pBiasedMeasure p (Ha (S - a))
              else pBiasedMeasure p (layerPick a) := by
          intro a _
          split_ifs with hcond
          · rcases hcond with ⟨haS, hSna, hne⟩
            have h_sum_ge :
                p * (pBiasedMeasure p (Ha a) + pBiasedMeasure p (Ha (S - a))) ≤
                  pBiasedMeasure p (layerPick a) + pBiasedMeasure p (layerPick (S - a)) := by
              have hma := pBiasedMeasure_nonneg hp0 hp1 (Ha a)
              have hmb := pBiasedMeasure_nonneg hp0 hp1 (Ha (S - a))
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have h1a : ¬ S < a := by omega
                have h1b : ¬ S < S - a := by omega
                have h2b : ¬ 2 * (S - a) < S := by omega
                have h3b : S < 2 * (S - a) := by omega
                have hSSa : S - (S - a) = a := by omega
                simp only [layerPick, h1a, hlt, h1b, h2b, h3b, hSSa, ↓reduceDIte]
                split_ifs with hle hlt'
                · linarith
                · rw [pBiasedMeasure_empty, add_zero]
                  nlinarith
                · rw [pBiasedMeasure_empty, zero_add]
                  nlinarith
                · linarith
              · have h1a : ¬ S < a := by omega
                have h2a : ¬ 2 * a < S := by omega
                have h1b : ¬ S < S - a := by omega
                have h2b : 2 * (S - a) < S := by omega
                have hSSa : S - (S - a) = a := by omega
                simp only [layerPick, h1a, h2a, hgt, h1b, h2b, hSSa, ↓reduceDIte]
                split_ifs with hlt' hle
                · linarith
                · rw [pBiasedMeasure_empty, add_zero]
                  nlinarith
                · rw [pBiasedMeasure_empty, zero_add]
                  nlinarith
                · linarith
            linarith
          · push Not at hcond
            by_cases hgt : S < a
            · simp only [layerPick, hgt, ↓reduceDIte]
              have hma := pBiasedMeasure_nonneg hp0 hp1 (Ha a)
              nlinarith
            · by_cases hmid : 2 * a = S
              · have h1a : ¬ S < a := by omega
                have h2a : ¬ 2 * a < S := by omega
                have h3a : ¬ S < 2 * a := by omega
                simp only [layerPick, h1a, h2a, h3a, ↓reduceDIte]
                exact (hmid_exists a hmid).choose_spec.2.2
              · have hbig : n + 1 ≤ S - a := by
                  have := hcond (by omega)
                  by_contra hlt_n
                  push Not at hlt_n
                  exact hmid (this hlt_n)
                have hEmpty : Ha (S - a) = ∅ := by
                  ext A
                  simp only [Ha, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro _ hcard
                  have hle : A.card ≤ n := by
                    simpa [Fintype.card_fin] using Finset.card_le_univ A
                  omega
                have hma := pBiasedMeasure_nonneg hp0 hp1 (Ha a)
                rcases lt_or_gt_of_ne hmid with hlt | hgt2
                · simp only [layerPick, hgt, hlt, hEmpty, pBiasedMeasure_empty, hma, ↓reduceDIte,
                    ↓reduceIte]
                  nlinarith
                · have h2a : ¬ 2 * a < S := by omega
                  simp only [layerPick, hgt, h2a, hgt2, hEmpty, pBiasedMeasure_empty, ↓reduceDIte]
                  by_cases hpos : 0 < pBiasedMeasure p (Ha a)
                  · simp only [hpos, ↓reduceIte]; nlinarith
                  · have hz : pBiasedMeasure p (Ha a) = 0 := le_antisymm (not_lt.mp hpos) hma
                    rw [hz, mul_zero]
                    exact pBiasedMeasure_nonneg hp0 hp1 _
        let R := Finset.range (n + 1)
        let P := R.filter fun a => a ≤ S ∧ S - a < n + 1 ∧ 2 * a ≠ S
        let U := R.filter fun a => ¬ (a ≤ S ∧ S - a < n + 1 ∧ 2 * a ≠ S)
        have hsplit_H : ∑ a ∈ R, pBiasedMeasure p (Ha a) =
            (∑ a ∈ P, pBiasedMeasure p (Ha a)) + (∑ a ∈ U, pBiasedMeasure p (Ha a)) :=
          (Finset.sum_filter_add_sum_filter_not R _ _).symm
        have hsplit_LP : ∑ a ∈ R, pBiasedMeasure p (layerPick a) =
            (∑ a ∈ P, pBiasedMeasure p (layerPick a)) +
              (∑ a ∈ U, pBiasedMeasure p (layerPick a)) :=
          (Finset.sum_filter_add_sum_filter_not R _ _).symm
        have hU_le : p * ∑ a ∈ U, pBiasedMeasure p (Ha a) ≤
            ∑ a ∈ U, pBiasedMeasure p (layerPick a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a ha => ?_
          have h1 := hpair a (Finset.mem_filter.mp ha).1
          split_ifs at h1 with hc
          · exact absurd hc (Finset.mem_filter.mp ha).2
          · exact h1
        have hP_le : p * ∑ a ∈ P, pBiasedMeasure p (Ha a) ≤
            ∑ a ∈ P, pBiasedMeasure p (layerPick a) := by
          have hinv : ∀ f : ℕ → ℝ, ∑ a ∈ P, f (S - a) = ∑ a ∈ P, f a := by
            intro f
            refine Finset.sum_bij (fun a _ => S - a) ?_ ?_ ?_ ?_
            · intro a ha
              rcases Finset.mem_filter.mp ha with ⟨haR, haS, hSna, hne⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hSna, by omega, ?_, by omega⟩
              have hlt : a < n + 1 := Finset.mem_range.mp haR
              omega
            · intro a₁ ha₁ a₂ ha₂ h
              have h1 := (Finset.mem_filter.mp ha₁).2.1
              have h2 := (Finset.mem_filter.mp ha₂).2.1
              omega
            · intro b hb
              rcases Finset.mem_filter.mp hb with ⟨hbR, hbS, hSnb, hne⟩
              refine ⟨S - b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hSnb, by omega, ?_,
                by omega⟩, by omega⟩
              have hlt : b < n + 1 := Finset.mem_range.mp hbR
              omega
            · intro _ _; rfl
          have h2 : ∑ a ∈ P, (p * pBiasedMeasure p (Ha a) + p * pBiasedMeasure p (Ha (S - a))) ≤
              ∑ a ∈ P, (pBiasedMeasure p (layerPick a) + pBiasedMeasure p (layerPick (S - a))) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h1 := hpair a (Finset.mem_filter.mp ha).1
            split_ifs at h1 with hc
            · linarith
            · exact absurd (Finset.mem_filter.mp ha).2 hc
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
          rw [hinv (fun a => pBiasedMeasure p (Ha a)),
            hinv (fun a => pBiasedMeasure p (layerPick a))] at h2
          linarith
        rw [hsplit_H, hsplit_LP, mul_add]
        linarith
      let G' : Finset (Finset (Fin n)) := G₀ ∪ Hplus
      have hG'_disj : Disjoint G₀ Hplus :=
        disjoint_sdiff_self_right.mono_right hHplus_sub
      have hG'_inter : IsTIntersecting G' t := by
        rw [isTIntersecting_iff]
        intro A hA B hB
        rcases Finset.mem_union.mp hA with hA₀ | hA₁ <;>
          rcases Finset.mem_union.mp hB with hB₀ | hB₁
        · have h1 := (Finset.mem_filter.mp hA₀).2
          have h2 := (Finset.mem_filter.mp hB₀).2
          have hEq : lift A ∩ lift B = lift (A ∩ B) := (Finset.map_inter _ _).symm
          have hgt := hGt' _ h1 _ h2
          rwa [hEq, Finset.card_map] at hgt
        · have h1 := (Finset.mem_filter.mp hA₀).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hHplus_sub hB₁)).1).2
          have hEq : lift A ∩ liftIns B = lift (A ∩ B) := by
            ext x
            cases x using Fin.lastCases with
            | last =>
              simp [lift, liftIns, Fin.castSucc_ne_last]
            | cast i => simp [lift, liftIns]
          have hgt := hGt' _ h1 _ h2
          rwa [hEq, Finset.card_map] at hgt
        · have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hHplus_sub hA₁)).1).2
          have h2 := (Finset.mem_filter.mp hB₀).2
          have hEq : liftIns A ∩ lift B = lift (A ∩ B) := by
            ext x
            cases x using Fin.lastCases with
            | last =>
              simp [lift, liftIns, Fin.castSucc_ne_last]
            | cast i => simp [lift, liftIns]
          have hgt := hGt' _ h1 _ h2
          rwa [hEq, Finset.card_map] at hgt
        · exact isTIntersecting_iff.mp hHplus_inter A hA₁ B hB₁
      calc pBiasedMeasure p G
          = pBiasedMeasure p G₀ + p * pBiasedMeasure p H := hG_eq
        _ ≤ pBiasedMeasure p G₀ + pBiasedMeasure p Hplus := by linarith
        _ = pBiasedMeasure p G' := (pBiasedMeasure_union_disjoint p hG'_disj).symm
        _ ≤ p ^ t := pBiasedMeasure_le_pow_fin n ht hp0 hp_ub G' hG'_inter

/-- **Dinur–Safra / Friedgut `p`-biased measure bound** (`main.tex` Lemma
`lemma:biased measure bound`): for any finite universe `α`, `t ≥ 1`, `0 ≤ p ≤ 1 / (t + 1)`,
and `t`-intersecting family `F` of subsets of `α`, `μ_p(F) ≤ p^t`. -/
theorem pBiasedMeasure_le_pow_of_isTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} {p : ℝ} (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp : p ≤ 1 / (t + 1 : ℝ))
    {F : Finset (Finset α)} (hF : IsTIntersecting F t) :
    pBiasedMeasure p F ≤ p ^ t := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eFin : Finset α ↪ Finset (Fin (Fintype.card α)) :=
    (Finset.mapEmbedding e.toEmbedding).toEmbedding
  let F' : Finset (Finset (Fin (Fintype.card α))) := F.map eFin
  have hF' : IsTIntersecting F' t := by
    rw [isTIntersecting_iff] at hF ⊢
    intro S' hS' T' hT'
    obtain ⟨S, hSF, rfl⟩ := Finset.mem_map.mp hS'
    obtain ⟨T, hTF, rfl⟩ := Finset.mem_map.mp hT'
    have hEq : eFin S ∩ eFin T = eFin (S ∩ T) := by
      ext x
      simp [eFin]
    rw [hEq]
    simpa [eFin] using hF S hSF T hTF
  have hmeas : pBiasedMeasure p F = pBiasedMeasure p F' := by
    rw [pBiasedMeasure_eq_sum, pBiasedMeasure_eq_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [pBiasedWeight_eq, pBiasedWeight_eq]
    simp [eFin, Fintype.card_fin]
  rw [hmeas]
  exact pBiasedMeasure_le_pow_fin (Fintype.card α) ht hp0 hp F' hF'

/-- PMF form of `main.tex` Lemma `lemma:biased measure bound`: for `t ≥ 1` and
`0 < p < 1 / (t + 1)`, the `p`-biased probability of a `t`-intersecting family `F` is at
most `p^t`. -/
theorem lemma_biased_measure_bound {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} {p : ℝ} (ht : 1 ≤ t) (hp0 : 0 < p) (hp : p < 1 / (t + 1 : ℝ))
    {F : Finset (Finset α)} (hF : IsTIntersecting F t) :
    ((pBiasedPMF α p hp0.le
      (hp.le.trans (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg t))
        (add_nonneg (Nat.cast_nonneg t) zero_le_one)))).toOuterMeasure
        (F : Set (Finset α))).toReal ≤ p ^ t := by
  rw [pBiasedPMF_toOuterMeasure_toReal]
  exact pBiasedMeasure_le_pow_of_isTIntersecting ht hp0.le hp.le hF

/-! ### 3. Chernoff Bounds and Union Bound (`main.tex` Section 2.2) -/

/-- **Chernoff upper tail** (`main.tex` Fact `fact:chernoff bound`, first inequality): for
independent `[0, 1]`-valued random variables with sum `X` and mean `μ`,
`Pr[X > (1 + δ) μ] ≤ exp(-δ² μ / (2 + δ))` for every `δ > 0`. -/
theorem fact_chernoff_upper {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let μ := ∑ i, ∑ a, (p i a).toReal * score i a
    ((pi p).toOuterMeasure {ω | (1 + δ) * μ < ∑ i, score i (ω i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  intro μ
  have hsub : {ω : ∀ i, α i | (1 + δ) * μ < ∑ i, score i (ω i)} ⊆
      {ω : ∀ i, α i | (1 + δ) * μ ≤ ∑ i, score i (ω i)} :=
    fun _ h => Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp h))
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((pi p).toOuterMeasure.mono hsub)).trans
    (pi_sum_ge_one_add_mul p score hscore le_rfl hδ.le)

/-- **Chernoff lower tail** (`main.tex` Fact `fact:chernoff bound`, second inequality): for
independent `[0, 1]`-valued random variables with sum `X` and mean `μ`,
`Pr[X < (1 - δ) μ] ≤ exp(-δ² μ / 2)` for every `δ > 0`. -/
theorem fact_chernoff_lower {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let μ := ∑ i, ∑ a, (p i a).toReal * score i a
    ((pi p).toOuterMeasure {ω | ∑ i, score i (ω i) < (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  intro μ
  have hsub : {ω : ∀ i, α i | ∑ i, score i (ω i) < (1 - δ) * μ} ⊆
      {ω : ∀ i, α i | ∑ i, score i (ω i) ≤ (1 - δ) * μ} :=
    fun _ h => Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp h))
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((pi p).toOuterMeasure.mono hsub)).trans
    (pi_sum_le_one_sub_mul p score hscore le_rfl hδ.le)

/-- **Two-sided Chernoff bound** (`main.tex` Fact `fact:chernoff bound`, third inequality): for
independent `[0, 1]`-valued random variables with sum `X` and mean `μ`,
`Pr[|X - μ| > δ μ] ≤ 2 exp(-δ² μ / (2 + δ))` for every `δ > 0`. -/
theorem fact_chernoff_two_sided {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let μ := ∑ i, ∑ a, (p i a).toReal * score i a
    ((pi p).toOuterMeasure {ω | δ * μ < |∑ i, score i (ω i) - μ|}).toReal ≤
      2 * Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  intro μ
  have hsub : {ω : ∀ i, α i | δ * μ < |∑ i, score i (ω i) - μ|} ⊆
      {ω : ∀ i, α i | δ * μ ≤ |∑ i, score i (ω i) - μ|} :=
    fun _ h => Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp h))
  have h1 : ((pi p).toOuterMeasure {ω | δ * μ < |∑ i, score i (ω i) - μ|}).toReal ≤
      ((pi p).toOuterMeasure {ω | δ * μ ≤ |∑ i, score i (ω i) - μ|}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((pi p).toOuterMeasure.mono hsub)
  have h2 := toOuterMeasure_abs_sub_ge_toReal_le (pi p)
    (fun ω => ∑ i, score i (ω i)) μ (δ * μ)
  simp only [show μ + δ * μ = (1 + δ) * μ by ring,
    show μ - δ * μ = (1 - δ) * μ by ring] at h2
  have hμ0 : 0 ≤ μ := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ (p i).support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
    · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, ENNReal.toReal_zero, zero_mul]
  have hcmp : Real.exp (-(δ ^ 2 * μ / 2)) ≤ Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hup := pi_sum_ge_one_add_mul p score hscore (μ := μ) le_rfl hδ.le
  have hlo := pi_sum_le_one_sub_mul p score hscore (μ := μ) le_rfl hδ.le
  linarith

/-- **Finite union bound** (`main.tex` Fact `fact:union bound`): for any finite collection of
events `A_i`, `Pr[⋃_{i ∈ s} A_i] ≤ ∑_{i ∈ s} Pr[A_i]`. -/
theorem fact_union_bound {α ι : Type*} (p : PMF α) (s : Finset ι) (A : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, A i)).toReal ≤
      ∑ i ∈ s, (p.toOuterMeasure (A i)).toReal := by
  have hle : p.toOuterMeasure (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, p.toOuterMeasure (A i) :=
    MeasureTheory.measure_biUnion_finset_le s A
  have hfin : ∑ i ∈ s, p.toOuterMeasure (A i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => toOuterMeasure_ne_top p (A i)
  calc (p.toOuterMeasure (⋃ i ∈ s, A i)).toReal
      ≤ (∑ i ∈ s, p.toOuterMeasure (A i)).toReal := ENNReal.toReal_mono hfin hle
    _ = ∑ i ∈ s, (p.toOuterMeasure (A i)).toReal :=
        ENNReal.toReal_sum fun i _ => toOuterMeasure_ne_top p (A i)

/-- Indexed `Fin N` form of `fact_union_bound` (`main.tex` Fact `fact:union bound`). -/
theorem fact_union_bound_fin {α : Type*} {N : ℕ} (p : PMF α) (A : Fin N → Set α) :
    (p.toOuterMeasure (⋃ i : Fin N, A i)).toReal ≤
      ∑ i : Fin N, (p.toOuterMeasure (A i)).toReal := by
  have hEq : (⋃ i : Fin N, A i) = ⋃ i ∈ (Finset.univ : Finset (Fin N)), A i := by
    ext x; simp
  rw [hEq]
  exact fact_union_bound p Finset.univ A

end Papers.arxiv_2411_02244
