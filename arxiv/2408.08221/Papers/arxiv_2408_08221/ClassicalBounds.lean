module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, Andrey Kupavskii,
   "Intersection Problems and a Correlation Inequality for Integer Sequences", arXiv:2408.08221,
   https://arxiv.org/abs/2408.08221, DOI: https://doi.org/10.1137/24m168550x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08221.Defs
public import Papers.arxiv_2408_08221.Correlation

import PaperLib.Combinatorics.SetFamily.WeightedIntersection.Basic
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Intersection Bounds for Tuple Families and Binary Sequences

This module formalizes the three classical intersection theorems recalled in the Introduction and
used in Section 2 of Peter Frankl and Andrey Kupavskii (*Intersection Problems and a Correlation
Inequality for Integer Sequences*, `arXiv:2408.08221`, CC BY 4.0). All results are proved under
standard Lean axioms.

## Main declarations

- **Deza–Frankl (`\label{thmold1}`, `\eqref{eq1}`)**:
  `card_le_prod_erase_of_isTupleIntersecting`, `card_le_prod_succ_of_isTupleIntersecting`,
  `card_le_prod_succ_of_piFinset_isTupleIntersecting`.
- **Frankl–Füredi (`\label{thmold2}`, `\eqref{eq2}`, L184)**:
  `eq_empty_of_lt_of_isTupleTIntersecting`, `card_le_pow_sub_of_isTupleTIntersecting`,
  `card_div_pow_le_inv_pow_of_isTupleTIntersecting`, `pMax_single_eq_inv_pow`.
- **Daykin–Lovász / Seymour (`\label{thmold3}`, `\eqref{eq3}`, L108)**:
  `four_mul_card_le_two_pow_of_inter_nonempty_union_ne_univ`,
  `eq_empty_of_card_lt_two_of_inter_nonempty_union_ne_univ`,
  `card_le_two_pow_sub_two_of_inter_nonempty_union_ne_univ`,
  `four_mul_card_le_two_pow_of_isWordTIntersecting_one_one`,
  `eq_empty_of_lt_two_of_isWordTIntersecting_one_one`,
  `card_le_two_pow_sub_two_of_isWordTIntersecting_one_one`.
- **Witness**: `exists_classical_bounds_witness`.

## Source correspondence

From `main.tex`:

- Lines 86–88 and 97 (`\label{thmold1}`, `\eqref{eq1}`):
  `card_le_prod_erase_of_isTupleIntersecting`, `card_le_prod_succ_of_isTupleIntersecting`,
  `card_le_prod_succ_of_piFinset_isTupleIntersecting`.
- Lines 90–95, 97, and 184 (`\label{thmold2}`, `\eqref{eq2}`):
  `eq_empty_of_lt_of_isTupleTIntersecting`, `card_le_pow_sub_of_isTupleTIntersecting`,
  `card_div_pow_le_inv_pow_of_isTupleTIntersecting`, `pMax_single_eq_inv_pow`.
- Lines 100–108 (`\label{thmold3}`, `\eqref{eq3}` and binary-sequence restatement):
  `four_mul_card_le_two_pow_of_inter_nonempty_union_ne_univ`,
  `eq_empty_of_card_lt_two_of_inter_nonempty_union_ne_univ`,
  `card_le_two_pow_sub_two_of_inter_nonempty_union_ne_univ`,
  `four_mul_card_le_two_pow_of_isWordTIntersecting_one_one`,
  `eq_empty_of_lt_two_of_isWordTIntersecting_one_one`,
  `card_le_two_pow_sub_two_of_isWordTIntersecting_one_one`.

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_08221

open Finset

/-! ### 1. Deza–Frankl theorem for intersecting tuple families -/

section DezaFrankl

private noncomputable def injTupleFinset (s : ℕ) (Y : Type*) [Fintype Y] :
    Finset (Fin s → Y) :=
  by classical exact Finset.univ.filter Function.Injective

private lemma mem_injTupleFinset {s : ℕ} {Y : Type*} [Fintype Y] {f : Fin s → Y} :
    f ∈ injTupleFinset s Y ↔ Function.Injective f := by
  classical simp [injTupleFinset]

private lemma card_injTuple_filter_eq {s : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (k₀ k : Fin s) (y₀ y : Y) :
    #((injTupleFinset s Y).filter fun f ↦ f k = y) =
      #((injTupleFinset s Y).filter fun f ↦ f k₀ = y₀) := by
  let σ : Fin s ≃ Fin s := Equiv.swap k₀ k; let τ : Y ≃ Y := Equiv.swap y₀ y
  refine Finset.card_bij (fun f _ j ↦ τ (f (σ j))) (fun f hf ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun j ↦ τ.injective (by simpa [σ] using congr_fun h (σ.symm j)))
    (fun g hg ↦ ?_)
  · simp only [mem_filter, mem_injTupleFinset] at hf ⊢
    exact ⟨τ.injective.comp (hf.1.comp σ.injective), by simp [σ, τ, hf.2]⟩
  · simp only [mem_filter, mem_injTupleFinset] at hg
    refine ⟨fun j ↦ τ.symm (g (σ.symm j)), Finset.mem_filter.mpr
      ⟨mem_injTupleFinset.mpr (τ.symm.injective.comp (hg.1.comp σ.symm.injective)),
        by simp [σ, τ, hg.2]⟩, funext fun _ ↦ by simp⟩

private lemma card_mul_filter_eq_injTuple {s : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (k₀ : Fin s) (y₀ : Y) :
    Fintype.card Y * #((injTupleFinset s Y).filter fun f ↦ f k₀ = y₀) =
      #(injTupleFinset s Y) := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin s → Y ↦ f k₀)
    (fun _ _ ↦ Finset.mem_univ _), Finset.sum_congr rfl
    fun y _ ↦ card_injTuple_filter_eq k₀ k₀ y₀ y, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma card_injTuple_filter_pos {s : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (hle : s ≤ Fintype.card Y) (k₀ : Fin s) (y₀ : Y) :
    0 < #((injTupleFinset s Y).filter fun f ↦ f k₀ = y₀) := by
  let e := Fintype.equivFin Y
  let g : Fin s → Y := fun j ↦ e.symm (Fin.castLE hle j)
  have hg : Function.Injective g := fun _ _ h ↦ by
    simpa [g] using Fin.ext (congrArg (Fin.val ∘ e) h)
  let τ := Equiv.swap (g k₀) y₀
  exact Finset.card_pos.mpr ⟨fun j ↦ τ (g j), Finset.mem_filter.mpr
    ⟨mem_injTupleFinset.mpr (τ.injective.comp hg), by simp [τ]⟩⟩

/-- **Deza–Frankl theorem** for dependent tuple families: if `ℱ ⊆ ∀ i, Y i` is intersecting and
`Fintype.card (Y i₀) ≤ Fintype.card (Y i)` for all `i`, then
`#ℱ ≤ ∏ i ∈ Finset.univ.erase i₀, Fintype.card (Y i)`. -/
theorem card_le_prod_erase_of_isTupleIntersecting {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (hle : ∀ i, Fintype.card (Y i₀) ≤ Fintype.card (Y i))
    {ℱ : Finset (∀ i, Y i)} (hℱ : IsTupleIntersecting (ℱ : Set (∀ i, Y i))) :
    #ℱ ≤ ∏ i ∈ Finset.univ.erase i₀, Fintype.card (Y i) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card (Y i₀)) with hs0 | hs_pos
  · have hemp : IsEmpty (Y i₀) := Fintype.card_eq_zero_iff.mp hs0
    have hF : ℱ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y _ ↦ hemp.false (y i₀)
    simp [hF]
  · set s := Fintype.card (Y i₀); let k₀ : Fin s := ⟨0, hs_pos⟩
    have _ : ∀ i, Nonempty (Y i) := fun i ↦ Fintype.card_pos_iff.mp (hs_pos.trans_le (hle i))
    let y₀ : ∀ i, Y i := fun i ↦ Classical.arbitrary (Y i)
    let c : ι → ℕ := fun i ↦ #((injTupleFinset s (Y i)).filter fun f ↦ f k₀ = y₀ i)
    let Φ : Finset (∀ i, Fin s → Y i) := Fintype.piFinset fun i ↦ injTupleFinset s (Y i)
    let pairs : Finset (Fin s × (∀ i, Fin s → Y i)) :=
      (Finset.univ ×ˢ Φ).filter fun p ↦ (fun i ↦ p.2 i p.1) ∈ ℱ
    have hupper : #pairs ≤ #Φ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin s × _ ↦ p.2)
        (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2)]
      refine (Finset.sum_le_sum fun φ hφ ↦ Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_).trans
        (by simp)
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp₁ hp₂
      have hinj : ∀ i, Function.Injective (φ i) := fun i ↦
        mem_injTupleFinset.mp ((Fintype.mem_piFinset.mp hφ) i)
      obtain ⟨i, hi⟩ := isTupleIntersecting_iff.mp hℱ (hp₁.2 ▸ hp₁.1.2) (hp₂.2 ▸ hp₂.1.2)
      exact Prod.ext (hinj i hi) (hp₁.2.trans hp₂.2.symm)
    have hlower : #pairs = s * #ℱ * ∏ i : ι, c i := by
      let g : Fin s × (∀ i, Fin s → Y i) → Fin s × (∀ i, Y i) := fun p ↦ (p.1, fun i ↦ p.2 i p.1)
      have hmap : ∀ p ∈ pairs, g p ∈ (Finset.univ : Finset (Fin s)) ×ˢ ℱ := fun p hp ↦
        mem_product.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      have hfib : ∀ q ∈ (Finset.univ : Finset (Fin s)) ×ˢ ℱ,
          #(pairs.filter fun p ↦ g p = q) = ∏ i : ι, c i := by
        rintro ⟨k, y⟩ hky; have hy : y ∈ ℱ := (mem_product.mp hky).2
        have hbij : #(pairs.filter fun p ↦ g p = (k, y)) = #{φ ∈ Φ | (fun i ↦ φ i k) = y} :=
          Finset.card_bij (fun p _ ↦ p.2)
            (fun p hp ↦ by
              simp only [pairs, g, mem_filter, mem_product, mem_univ, true_and, Prod.mk.injEq]
                at hp
              exact mem_filter.mpr ⟨hp.1.1, hp.2.1 ▸ hp.2.2⟩)
            (fun p₁ hp₁ p₂ hp₂ h ↦ by
              simp only [g, mem_filter, Prod.mk.injEq] at hp₁ hp₂
              exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) h)
            (fun φ hφ ↦ ⟨(k, φ), by simp_all [pairs, g], rfl⟩)
        have hpi : (Φ.filter fun φ ↦ (fun i ↦ φ i k) = y) =
            Fintype.piFinset fun i ↦ (injTupleFinset s (Y i)).filter fun f ↦ f k = y i := by
          ext φ; simp only [Φ, mem_filter, Fintype.mem_piFinset, funext_iff, forall_and]
        rw [hbij, hpi, Fintype.card_piFinset]
        exact Finset.prod_congr rfl fun i _ ↦ card_injTuple_filter_eq k₀ k (y₀ i) (y i)
      simp [Finset.sum_congr rfl hfib, mul_assoc]
    have hΦ : #Φ = (∏ i : ι, Fintype.card (Y i)) * ∏ i : ι, c i := by
      rw [Fintype.card_piFinset, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (card_mul_filter_eq_injTuple k₀ (y₀ i)).symm
    have hsF := Nat.le_of_mul_le_mul_right ((hlower ▸ hupper).trans_eq hΦ)
      (Finset.prod_pos fun i _ ↦ card_injTuple_filter_pos (hle i) k₀ (y₀ i))
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Fintype.card (Y i)) (mem_univ i₀)] at hsF
    exact Nat.le_of_mul_le_mul_left hsF hs_pos

/-- **Deza–Frankl theorem** on `Fin (n + 1)` with minimum-cardinality coordinate `0`:
if `ℱ ⊆ ∀ i : Fin (n + 1), Y i` is intersecting and `Fintype.card (Y 0) ≤ Fintype.card (Y i)`
for all `i`, then `#ℱ ≤ ∏ i : Fin n, Fintype.card (Y i.succ)`. -/
theorem card_le_prod_succ_of_isTupleIntersecting {n : ℕ} {Y : Fin (n + 1) → Type*}
    [∀ i, Fintype (Y i)] (hle : ∀ i, Fintype.card (Y 0) ≤ Fintype.card (Y i))
    {ℱ : Finset (∀ i, Y i)} (hℱ : IsTupleIntersecting (ℱ : Set (∀ i, Y i))) :
    #ℱ ≤ ∏ i : Fin n, Fintype.card (Y i.succ) := by
  have h := card_le_prod_erase_of_isTupleIntersecting (0 : Fin (n + 1)) hle hℱ
  have herase : Finset.univ.erase (0 : Fin (n + 1)) = Finset.univ.image Fin.succ := by
    ext i; simp only [mem_erase, mem_univ, mem_image, true_and, and_true, ne_eq]
    exact ⟨Fin.exists_succ_eq.mpr, fun ⟨j, hj⟩ ↦ hj ▸ Fin.succ_ne_zero j⟩
  rwa [herase, Finset.prod_image (fun _ _ _ _ hab ↦ Fin.succ_injective n hab)] at h

/-- `n`-partite `Fintype.piFinset` form of the Deza–Frankl theorem: if
`ℱ ⊆ Fintype.piFinset Y` is intersecting for `Y : Fin (n + 1) → Finset α` with
`#(Y 0) ≤ #(Y i)` for all `i`, then `#ℱ ≤ ∏ i : Fin n, #(Y i.succ)`. -/
theorem card_le_prod_succ_of_piFinset_isTupleIntersecting {n : ℕ} {α : Type*}
    {Y : Fin (n + 1) → Finset α} (hle : ∀ i, #(Y 0) ≤ #(Y i))
    {ℱ : Finset (Fin (n + 1) → α)} (hsub : ℱ ⊆ Fintype.piFinset Y)
    (hℱ : IsTupleIntersecting (ℱ : Set (Fin (n + 1) → α))) :
    #ℱ ≤ ∏ i : Fin n, #(Y i.succ) := by
  classical
  let Y' : Fin (n + 1) → Type _ := fun i ↦ {a : α // a ∈ Y i}
  let ℱ' : Finset (∀ i, Y' i) := Finset.univ.filter fun y ↦ (fun i ↦ (y i).1) ∈ ℱ
  have hℱ'_card : #ℱ' = #ℱ := Finset.card_bij (fun y _ i ↦ (y i).1)
    (fun _ hy ↦ (mem_filter.mp hy).2)
    (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i))
    (fun y hy ↦ ⟨fun i ↦ ⟨y i, (Fintype.mem_piFinset.mp (hsub hy)) i⟩,
      mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩)
  have hℱ'_int : IsTupleIntersecting (ℱ' : Set (∀ i, Y' i)) := by
    rw [isTupleIntersecting_iff]; intro y hy z hz; rw [mem_coe, mem_filter] at hy hz
    obtain ⟨i, hi⟩ := isTupleIntersecting_iff.mp hℱ hy.2 hz.2; exact ⟨i, Subtype.ext hi⟩
  simpa [Y', hℱ'_card] using
    card_le_prod_succ_of_isTupleIntersecting (fun i ↦ by simpa [Y'] using hle i) hℱ'_int

end DezaFrankl

/-! ### 2. Frankl–Füredi theorem for $t$-intersecting sequence families -/

section FranklFuredi

private noncomputable def shiftZeroFun {n s : ℕ} [NeZero s] (j : Fin n) (a : Fin s)
    (ℱ : Finset (Fin n → Fin s)) (y : Fin n → Fin s) : Fin n → Fin s := by
  classical exact if y j = a ∧ Function.update y j 0 ∉ ℱ then Function.update y j 0 else y

private noncomputable def wordZeroShift {n s : ℕ} [NeZero s] (j : Fin n) (a : Fin s)
    (ℱ : Finset (Fin n → Fin s)) : Finset (Fin n → Fin s) :=
  ℱ.image (shiftZeroFun j a ℱ)

private lemma injOn_shiftZeroFun {n s : ℕ} [NeZero s] (j : Fin n) (a : Fin s)
    (ℱ : Finset (Fin n → Fin s)) :
    Set.InjOn (shiftZeroFun j a ℱ) (ℱ : Set (Fin n → Fin s)) := by
  classical
  intro y hy z hz hEq; dsimp only [shiftZeroFun] at hEq
  split_ifs at hEq with hy_mv hz_mv hz_mv
  · exact funext fun i ↦ if hij : i = j then hij ▸ hy_mv.1.trans hz_mv.1.symm else by
      simpa [Function.update, hij] using congr_fun hEq i
  · exact absurd (hEq ▸ hz) hy_mv.2
  · exact absurd (hEq.symm ▸ hy) hz_mv.2
  · exact hEq

private lemma card_coordMatchSet_shift_asym {n s t : ℕ} [NeZero s] (j : Fin n) {a : Fin s}
    (ha : a ≠ 0) {ℱ : Finset (Fin n → Fin s)}
    (hℱ : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s)))
    {y z : Fin n → Fin s} (hy : y ∈ ℱ) (hz : z ∈ ℱ)
    (hymv : y j = a ∧ Function.update y j 0 ∉ ℱ)
    (hzmv : ¬ (z j = a ∧ Function.update z j 0 ∉ ℱ)) :
    t ≤ #(coordMatchSet (Function.update y j 0) z) := by
  by_cases hyz : y j = z j
  · have hz0 : Function.update z j 0 ∈ ℱ := by
      by_contra hnot; exact hzmv ⟨hyz.symm.trans hymv.1, hnot⟩
    refine (isTupleTIntersecting_iff.mp hℱ hy hz0).trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [mem_coordMatchSet] at hi ⊢
    by_cases hij : i = j
    · subst hij; simp only [Function.update_self] at hi; exact absurd (hymv.1.symm.trans hi) ha
    · simpa [Function.update, hij] using hi
  · refine (isTupleTIntersecting_iff.mp hℱ hy hz).trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [mem_coordMatchSet] at hi ⊢
    have hij : i ≠ j := fun h ↦ hyz (h ▸ hi); simpa [Function.update, hij] using hi

private lemma isTupleTIntersecting_wordZeroShift {n s t : ℕ} [NeZero s] (j : Fin n)
    {a : Fin s} (ha : a ≠ 0) {ℱ : Finset (Fin n → Fin s)}
    (hℱ : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    IsTupleTIntersecting t (wordZeroShift j a ℱ : Set (Fin n → Fin s)) := by
  classical
  rw [isTupleTIntersecting_iff]; intro y' hy' z' hz'
  rw [mem_coe, wordZeroShift, mem_image] at hy' hz'
  obtain ⟨y, hy, rfl⟩ := hy'; obtain ⟨z, hz, rfl⟩ := hz'
  dsimp only [shiftZeroFun]; split_ifs with hymv hzmv hzmv
  · refine (isTupleTIntersecting_iff.mp hℱ hy hz).trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [mem_coordMatchSet] at hi ⊢; by_cases hij : i = j <;> simp [Function.update, hij, hi]
  · exact card_coordMatchSet_shift_asym j ha hℱ hy hz hymv hzmv
  · rw [coordMatchSet_comm]; exact card_coordMatchSet_shift_asym j ha hℱ hz hy hzmv hymv
  · exact isTupleTIntersecting_iff.mp hℱ hy hz

private noncomputable def nonZeroWeight {n s : ℕ} [NeZero s] (ℱ : Finset (Fin n → Fin s)) : ℕ :=
  by classical exact ∑ y ∈ ℱ, #(Finset.univ.filter fun i : Fin n ↦ y i ≠ 0)

private lemma nonZeroWeight_wordZeroShift_lt {n s : ℕ} [NeZero s] (j : Fin n) {a : Fin s}
    (ha : a ≠ 0) {ℱ : Finset (Fin n → Fin s)} (hne : wordZeroShift j a ℱ ≠ ℱ) :
    nonZeroWeight (wordZeroShift j a ℱ) < nonZeroWeight ℱ := by
  classical
  have hle : ∀ y : Fin n → Fin s,
      #(Finset.univ.filter fun i : Fin n ↦ shiftZeroFun j a ℱ y i ≠ 0) ≤
        #(Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) := fun y ↦ by
    dsimp only [shiftZeroFun]; split_ifs
    · refine Finset.card_le_card fun i hi ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_cases hij : i = j <;> simp_all [Function.update]
    · exact le_rfl
  obtain ⟨y₀, hy₀, hne₀⟩ : ∃ y ∈ ℱ, shiftZeroFun j a ℱ y ≠ y := by
    by_contra hnone; push Not at hnone; apply hne; ext z; simp only [wordZeroShift, mem_image]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ (hnone y hy ▸ hyz) ▸ hy, fun hz ↦ ⟨z, hz, hnone z hz⟩⟩
  have hmv : y₀ j = a ∧ Function.update y₀ j 0 ∉ ℱ := by
    by_contra hnot; exact hne₀ (by simp [shiftZeroFun, hnot])
  have hlt₀ : #(Finset.univ.filter fun i : Fin n ↦ shiftZeroFun j a ℱ y₀ i ≠ 0) <
      #(Finset.univ.filter fun i : Fin n ↦ y₀ i ≠ 0) := by
    have heq : (Finset.univ.filter fun i : Fin n ↦ shiftZeroFun j a ℱ y₀ i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ y₀ i ≠ 0).erase j := by
      ext i; simp only [mem_filter, mem_erase, mem_univ, true_and, shiftZeroFun, hmv]
      by_cases hij : i = j <;> simp [Function.update, hij]
    rw [heq]; exact Finset.card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, hmv.1 ▸ ha⟩)
  rw [nonZeroWeight, wordZeroShift, Finset.sum_image (injOn_shiftZeroFun j a ℱ)]
  exact Finset.sum_lt_sum (fun y _ ↦ hle y) ⟨y₀, hy₀, hlt₀⟩

private lemma exists_zeroClosed_isTupleTIntersecting {n s t : ℕ} [NeZero s]
    (ℱ : Finset (Fin n → Fin s)) (hℱ : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    ∃ ℱ' : Finset (Fin n → Fin s), #ℱ' = #ℱ ∧
      IsTupleTIntersecting t (ℱ' : Set (Fin n → Fin s)) ∧
      ∀ y ∈ ℱ', ∀ j : Fin n, Function.update y j 0 ∈ ℱ' := by
  suffices ∀ w : ℕ, ∀ ℱ₀ : Finset (Fin n → Fin s), nonZeroWeight ℱ₀ = w →
      IsTupleTIntersecting t (ℱ₀ : Set (Fin n → Fin s)) →
      ∃ ℱ' : Finset (Fin n → Fin s), #ℱ' = #ℱ₀ ∧
        IsTupleTIntersecting t (ℱ' : Set (Fin n → Fin s)) ∧
        ∀ y ∈ ℱ', ∀ j : Fin n, Function.update y j 0 ∈ ℱ' from this _ ℱ rfl hℱ
  intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro ℱ₀ hw hℱ₀
    by_cases hex : ∃ j : Fin n, ∃ a : Fin s, a ≠ 0 ∧ wordZeroShift j a ℱ₀ ≠ ℱ₀
    · obtain ⟨j, a, ha, hne⟩ := hex
      obtain ⟨ℱ', hcard', hℱ't, hclosed⟩ := ih _ (hw ▸ nonZeroWeight_wordZeroShift_lt j ha hne)
        (wordZeroShift j a ℱ₀) rfl (isTupleTIntersecting_wordZeroShift j ha hℱ₀)
      exact ⟨ℱ', hcard'.trans (Finset.card_image_of_injOn (injOn_shiftZeroFun j a ℱ₀)),
        hℱ't, hclosed⟩
    · push Not at hex; refine ⟨ℱ₀, rfl, hℱ₀, fun y hy j ↦ ?_⟩
      by_cases hy0 : y j = 0
      · rwa [show Function.update y j 0 = y by ext i; by_cases hij : i = j <;> simp [hij, hy0]]
      · by_contra hnot
        have him : shiftZeroFun j (y j) ℱ₀ y ∈ wordZeroShift j (y j) ℱ₀ := mem_image_of_mem _ hy
        rw [hex j (y j) hy0, show shiftZeroFun j (y j) ℱ₀ y = Function.update y j 0 by
          simp [shiftZeroFun, hnot]] at him
        exact hnot him

private lemma isTIntersecting_image_coordLetterSet_zero {n s t : ℕ} [NeZero s]
    {ℱ' : Finset (Fin n → Fin s)}
    (hℱ' : IsTupleTIntersecting t (ℱ' : Set (Fin n → Fin s)))
    (hclosed : ∀ y ∈ ℱ', ∀ j : Fin n, Function.update y j 0 ∈ ℱ') :
    ((ℱ'.image fun y ↦ coordLetterSet y 0 : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).IsTIntersecting t := by
  classical
  rw [Set.isTIntersecting_iff]; intro A hA B hB; rw [mem_coe, mem_image] at hA hB
  obtain ⟨y, hy, rfl⟩ := hA; obtain ⟨z, hz, rfl⟩ := hB
  have hshift : ∀ T : Finset (Fin n), (fun i ↦ if i ∈ T then 0 else z i) ∈ ℱ' := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simpa using hz
    | insert j T _ ih =>
      exact (funext fun i ↦ by by_cases hij : i = j <;>
        simp [Function.update, hij] : (fun i ↦ if i ∈ insert j T then (0 : Fin s) else z i) =
          Function.update (fun i ↦ if i ∈ T then 0 else z i) j 0) ▸ hclosed _ ih j
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ y i = z i ∧ y i ≠ 0
  have hinter := isTupleTIntersecting_iff.mp hℱ' hy (hshift S)
  have hmatch : coordMatchSet y (fun i ↦ if i ∈ S then 0 else z i) =
      coordLetterSet y 0 ∩ coordLetterSet z 0 := by
    ext i; simp only [mem_coordMatchSet, mem_inter, mem_coordLetterSet]
    by_cases hiS : i ∈ S
    · have hS := (mem_filter.mp hiS).2; simp only [hiS, ↓reduceIte]
      exact ⟨fun hy0 ↦ (hS.2 hy0).elim, fun ⟨hy0, _⟩ ↦ (hS.2 hy0).elim⟩
    · simp only [hiS, ↓reduceIte]; simp only [S, mem_filter, mem_univ, true_and, not_and,
        not_not] at hiS
      exact ⟨fun hyz ↦ ⟨hiS hyz, hyz ▸ hiS hyz⟩, fun ⟨hy0, hz0⟩ ↦ hy0.trans hz0.symm⟩
  rwa [hmatch] at hinter

private lemma card_filter_coordLetterSet_zero_le {n s : ℕ} [NeZero s]
    (ℱ' : Finset (Fin n → Fin s)) (A : Finset (Fin n)) :
    #(ℱ'.filter fun y ↦ coordLetterSet y 0 = A) ≤ (s - 1) ^ (n - #A) := by
  classical
  let ℱA := ℱ'.filter fun y ↦ coordLetterSet y 0 = A
  let mapFn : (y : ℱA) → ({i : Fin n // i ∉ A} → {x : Fin s // x ≠ 0}) := fun y i ↦
    ⟨y.1 i.1, fun h0 ↦ i.2 ((congrArg (i.1 ∈ ·) (mem_filter.mp y.2).2).mp
      (mem_coordLetterSet.mpr h0))⟩
  have hinj : Function.Injective mapFn := fun y₁ y₂ hEq ↦ Subtype.ext (funext fun i ↦ by
    by_cases hi : i ∈ A
    · have h1 : y₁.1 i = 0 := mem_coordLetterSet.mp (by rw [(mem_filter.mp y₁.2).2]; exact hi)
      have h2 : y₂.1 i = 0 := mem_coordLetterSet.mp (by rw [(mem_filter.mp y₂.2).2]; exact hi)
      exact h1.trans h2.symm
    · exact congrArg Subtype.val (congr_fun hEq ⟨i, hi⟩))
  have hsub1 : Fintype.card {x : Fin s // x ≠ 0} = s - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩]
  have hle := Fintype.card_le_of_injective mapFn hinj
  rwa [Fintype.card_coe, Fintype.card_fun, hsub1, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe] at hle

/-- Any `t`-intersecting sequence family in `Fin n → Fin s` with `n < t` is empty. -/
theorem eq_empty_of_lt_of_isTupleTIntersecting {n s t : ℕ} (htn : n < t)
    {ℱ : Finset (Fin n → Fin s)} (hℱ : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    ℱ = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
    have hinter := isTupleTIntersecting_iff.mp hℱ hy hy
    rw [coordMatchSet_self, card_univ, Fintype.card_fin] at hinter; omega

private lemma card_le_pow_sub_of_three_le_of_isTupleTIntersecting {n s t : ℕ}
    (hs : 3 ≤ s) (hts : t < s) (htn : t ≤ n)
    {ℱ : Finset (Fin n → Fin s)} (hℱ : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    #ℱ ≤ s ^ (n - t) := by
  classical
  have : NeZero s := ⟨by omega⟩
  obtain ⟨ℱ', hcard', hℱ't, hclosed⟩ := exists_zeroClosed_isTupleTIntersecting ℱ hℱ
  let 𝒜 : Finset (Finset (Fin n)) := ℱ'.image fun y ↦ coordLetterSet y 0
  have h𝒜t := isTIntersecting_image_coordLetterSet_zero hℱ't hclosed
  have hfib : #ℱ' = ∑ A ∈ 𝒜, #(ℱ'.filter fun y ↦ coordLetterSet y 0 = A) :=
    Finset.card_eq_sum_card_fiberwise fun y hy ↦ mem_image_of_mem _ hy
  have hs_pos : (0 : ℝ) < s := by positivity
  let p : ℝ := 1 / (s : ℝ)
  have hsum_le : (#ℱ' : ℝ) ≤ ∑ A ∈ 𝒜, ((s : ℝ) - 1) ^ (n - #A) := by
    have hnat : (#ℱ' : ℝ) ≤ ∑ A ∈ 𝒜, ((s - 1 : ℕ) : ℝ) ^ (n - #A) := by
      exact_mod_cast hfib ▸ Finset.sum_le_sum fun A _ ↦ card_filter_coordLetterSet_zero_le ℱ' A
    simpa [Nat.cast_sub (by omega : 1 ≤ s)] using hnat
  have hcard_real : (#ℱ' : ℝ) / (s : ℝ) ^ n ≤
      BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin n))) := by
    have hdiv : (#ℱ' : ℝ) / (s : ℝ) ^ n ≤ ∑ A ∈ 𝒜, BooleanFunction.pBiasedWeight p A :=
      (div_le_div_of_nonneg_right hsum_le (by positivity)).trans_eq (by
        rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun A _ ↦ ?_
        have hAn : #A ≤ n := by simpa using A.card_le_univ
        rw [← div_eq_mul_inv, BooleanFunction.pBiasedWeight_def, Fintype.card_fin]
        dsimp only [p]
        rw [show (1 : ℝ) - 1 / (s : ℝ) = ((s : ℝ) - 1) / (s : ℝ) by field_simp [hs_pos.ne'],
          div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add,
          Nat.add_sub_of_le hAn])
    rwa [BooleanFunction.pBiasedMeasure_def, ← Finset.sum_filter,
      show Finset.univ.filter (· ∈ (𝒜 : Set (Finset (Fin n)))) = 𝒜 by ext; simp]
  have hfilmus := Finset.pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting_fin (p := p)
    (by positivity) (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ s)) hs_pos.le) h𝒜t
  have hshift0 : Finset.akShiftIdx s t = 0 := Finset.akShiftIdx_of_le (Or.inr (by omega))
  have hwt : Finset.weightedTInterMax n t p = (1 / (s : ℝ)) ^ t := by
    simpa [p, hshift0] using
      Finset.weightedTInterMax_inv_nat_eq_akMeasure (n := n) (t := t) hs (by rw [hshift0]; omega)
  have hdensity : (#ℱ' : ℝ) / (s : ℝ) ^ n ≤ (1 / (s : ℝ)) ^ t :=
    hcard_real.trans (hfilmus.trans_eq hwt)
  have h1 : (1 / (s : ℝ)) ^ t * (s : ℝ) ^ n = (s : ℝ) ^ (n - t) := by
    rw [show (s : ℝ) ^ n = (s : ℝ) ^ (n - t) * (s : ℝ) ^ t by
      rw [← pow_add, Nat.sub_add_cancel htn], one_div, inv_pow, mul_left_comm,
      inv_mul_cancel₀ (pow_ne_zero t hs_pos.ne'), mul_one]
  rw [div_le_iff₀ (pow_pos hs_pos n)] at hdensity
  exact hcard' ▸ (by exact_mod_cast (hdensity.trans_eq h1) : #ℱ' ≤ s ^ (n - t))

/-- **Frankl–Füredi theorem** for `t`-intersecting sequence families: if `1 ≤ t < s`, `t ≤ n`,
and `ℱ : Finset (Fin n → Fin s)` is `t`-intersecting, then `#ℱ ≤ s ^ (n - t)`. -/
theorem card_le_pow_sub_of_isTupleTIntersecting {n s t : ℕ} (ht : 1 ≤ t) (hts : t < s)
    (htn : t ≤ n) {ℱ : Finset (Fin n → Fin s)}
    (hℱ : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    #ℱ ≤ s ^ (n - t) := by
  by_cases hs2 : s = 2
  · subst hs2; obtain rfl : t = 1 := by omega
    have hbound := card_le_prod_erase_of_isTupleIntersecting (⟨0, by omega⟩ : Fin n)
      (fun _ ↦ le_rfl) (hℱ : IsTupleIntersecting (ℱ : Set (Fin n → Fin 2)))
    simpa [card_erase_of_mem (mem_univ _)] using hbound
  · exact card_le_pow_sub_of_three_le_of_isTupleTIntersecting (by omega) hts htn hℱ

/-- Normalized density form of the Frankl–Füredi theorem: for `1 ≤ t < s` and any `t`-intersecting
family `ℱ : Finset (Fin n → Fin s)`, `(#ℱ : ℝ) / (s : ℝ) ^ n ≤ (s : ℝ) ^ (-(t : ℤ))`. -/
theorem card_div_pow_le_inv_pow_of_isTupleTIntersecting {n s t : ℕ} (ht : 1 ≤ t) (hts : t < s)
    {ℱ : Finset (Fin n → Fin s)} (hℱ : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    (#ℱ : ℝ) / (s : ℝ) ^ n ≤ (s : ℝ) ^ (-(t : ℤ)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  by_cases htn : n < t
  · simp [eq_empty_of_lt_of_isTupleTIntersecting htn hℱ]
  · push Not at htn
    have hle : (#ℱ : ℝ) ≤ (s : ℝ) ^ (n - t) := by
      exact_mod_cast card_le_pow_sub_of_isTupleTIntersecting ht hts htn hℱ
    refine (div_le_div_of_nonneg_right hle (by positivity)).trans_eq ?_
    rw [show (s : ℝ) ^ n = (s : ℝ) ^ (n - t) * (s : ℝ) ^ t by
      rw [← pow_add, Nat.sub_add_cancel htn], zpow_neg, zpow_natCast,
      div_mul_cancel_left₀ (pow_ne_zero (n - t) hs_pos.ne'), inv_eq_one_div]

/-- Exact single-letter extremal density: for `1 ≤ t < s`, `t ≤ n`, and any `i : Fin s`,
`pMax n s (Pi.single i t) = (s : ℝ) ^ (-(t : ℤ))`. -/
theorem pMax_single_eq_inv_pow {n s t : ℕ} (ht : 1 ≤ t) (hts : t < s) (htn : t ≤ n)
    (i : Fin s) :
    pMax n s (Pi.single i t) = (s : ℝ) ^ (-(t : ℤ)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱw, hℱeq⟩ := exists_maxTupleTInterCard n s (Pi.single i t)
    have hℱt : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s)) := by
      simpa only [Finset.sum_pi_single', mem_univ, ↓reduceIte] using hℱw.isTupleTIntersecting_sum
    rw [pMax_def, ← hℱeq]; exact card_div_pow_le_inv_pow_of_isTupleTIntersecting ht hts hℱt
  · classical
    let ℱ₀ : Finset (Fin n → Fin s) :=
      Finset.univ.filter fun y ↦ ∀ j : Fin t, y ⟨j.val, by omega⟩ = i
    have hℱ₀w : IsWordTIntersecting (Pi.single i t) (ℱ₀ : Set (Fin n → Fin s)) := by
      rw [isWordTIntersecting_iff]; intro y hy z hz a
      by_cases ha : a = i
      · subst ha
        simp only [Pi.single_eq_same, ℱ₀, mem_coe, mem_filter, mem_univ, true_and] at hy hz ⊢
        let f : Fin t → Fin n := fun j ↦ ⟨j.val, by omega⟩
        have hS_sub : (Finset.univ : Finset (Fin t)).image f ⊆
            coordLetterSet y a ∩ coordLetterSet z a := fun k hk ↦ by
          obtain ⟨j, _, rfl⟩ := mem_image.mp hk
          exact mem_inter.mpr ⟨mem_coordLetterSet.mpr (hy j), mem_coordLetterSet.mpr (hz j)⟩
        have hS_card : #((Finset.univ : Finset (Fin t)).image f) = t := by
          rw [Finset.card_image_of_injective Finset.univ fun _ _ h ↦
            Fin.ext (by simpa [f] using h), card_univ, Fintype.card_fin]
        exact hS_card ▸ Finset.card_le_card hS_sub
      · simp [Pi.single_eq_of_ne ha]
    let e : ℱ₀ ≃ (Fin (n - t) → Fin s) :=
      ⟨fun y k ↦ y.1 ⟨t + k.val, by omega⟩,
       fun g ↦ ⟨fun k ↦ if hk : k.val < t then i else g ⟨k.val - t, by omega⟩,
         mem_filter.mpr ⟨mem_univ _, fun j ↦ by simp [j.isLt]⟩⟩,
       fun y ↦ Subtype.ext (funext fun k ↦ by
         by_cases hk : k.val < t
         · simpa [hk] using ((mem_filter.mp y.2).2 ⟨k.val, hk⟩).symm
         · simp only [hk, ↓reduceDIte]
           rw [show (⟨t + (k.val - t), by omega⟩ : Fin n) = k from Fin.ext (by dsimp; omega)]),
       fun g ↦ funext fun k ↦ by
         have hk : ¬ t + k.val < t := by omega
         simp [hk]⟩
    have hpow : ((#ℱ₀ : ℝ) / (s : ℝ) ^ n) = (s : ℝ) ^ (-(t : ℤ)) := by
      rw [show #ℱ₀ = s ^ (n - t) by
        simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e,
        Nat.cast_pow, show (s : ℝ) ^ n = (s : ℝ) ^ (n - t) * (s : ℝ) ^ t by
          rw [← pow_add, Nat.sub_add_cancel htn], zpow_neg, zpow_natCast,
        div_mul_cancel_left₀ (pow_ne_zero (n - t) hs_pos.ne'), inv_eq_one_div]
    exact hpow ▸ card_div_pow_le_pMax hℱ₀w

end FranklFuredi

/-! ### 3. Daykin–Lovász / Seymour theorem -/

section DaykinLovaszSeymour

private noncomputable def finsetToBinaryEquiv (X : Type*) [Fintype X] : Finset X ≃ (X → Fin 2) :=
  by classical exact
    ⟨fun A x ↦ if x ∈ A then 1 else 0, fun y ↦ Finset.univ.filter fun x ↦ y x = 1,
     fun A ↦ by ext x; by_cases hx : x ∈ A <;> simp [hx],
     fun y ↦ by ext x; rcases (by omega : y x = 0 ∨ y x = 1) with hy | hy <;> simp [hy]⟩

private lemma le_two_pow_sub_two_of_four_mul_le {m k : ℕ} (hk : 2 ≤ k) (h4 : 4 * m ≤ 2 ^ k) :
    m ≤ 2 ^ (k - 2) := by
  have hpow : 4 * 2 ^ (k - 2) = 2 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hk]
  exact Nat.le_of_mul_le_mul_left (h4.trans_eq hpow.symm) (by norm_num)

/-- **Daykin–Lovász / Seymour theorem** (cleared-denominator form): if `𝒢 : Finset (Finset X)`
has pairwise nonempty intersections and pairwise proper unions, then
`4 * #𝒢 ≤ 2 ^ Fintype.card X`. -/
theorem four_mul_card_le_two_pow_of_inter_nonempty_union_ne_univ
    {X : Type*} [Fintype X] [DecidableEq X] {𝒢 : Finset (Finset X)}
    (hinter : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, (G ∩ G').Nonempty)
    (hunion : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∪ G' ≠ Finset.univ) :
    4 * #𝒢 ≤ 2 ^ Fintype.card X := by
  classical
  let 𝒰 : Finset (Finset X) := Finset.univ.filter fun A ↦ ∃ G ∈ 𝒢, G ⊆ A
  let 𝒟 : Finset (Finset X) := Finset.univ.filter fun A ↦ ∃ G ∈ 𝒢, A ⊆ G
  have h𝒰_int : (𝒰 : Set (Finset X)).Intersecting := fun A hA B hB ↦ by
    obtain ⟨G, hG, hGA⟩ := (mem_filter.mp hA).2; obtain ⟨G', hG', hG'B⟩ := (mem_filter.mp hB).2
    obtain ⟨x, hx⟩ := hinter G hG G' hG'
    exact Finset.not_disjoint_iff.mpr ⟨x, hGA (mem_inter.mp hx).1, hG'B (mem_inter.mp hx).2⟩
  have h𝒟_int : (𝒟.image compl : Set (Finset X)).Intersecting := by
    intro Ac hAc Bc hBc
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hAc; obtain ⟨B, hB, rfl⟩ := mem_image.mp hBc
    obtain ⟨G, hG, hAG⟩ := (mem_filter.mp hA).2; obtain ⟨G', hG', hBG'⟩ := (mem_filter.mp hB).2
    have hne := hunion G hG G' hG'; rw [ne_eq, eq_univ_iff_forall] at hne; push Not at hne
    obtain ⟨x, hx⟩ := hne; rw [mem_union, not_or] at hx
    exact Finset.not_disjoint_iff.mpr
      ⟨x, mem_compl.mpr fun h ↦ hx.1 (hAG h), mem_compl.mpr fun h ↦ hx.2 (hBG' h)⟩
  have h𝒰_le : 2 * #𝒰 ≤ 2 ^ Fintype.card X := by simpa [Fintype.card_finset] using h𝒰_int.card_le
  have h𝒟_le : 2 * #𝒟 ≤ 2 ^ Fintype.card X := by
    simpa [card_image_of_injective _ compl_injective, Fintype.card_finset] using h𝒟_int.card_le
  let e := finsetToBinaryEquiv X; let 𝒰' := 𝒰.map e.toEmbedding; let 𝒟' := 𝒟.map e.toEmbedding
  have h𝒰'P : IsPComplete ({1} : Set (Fin 2)) (𝒰' : Set (X → Fin 2)) := by
    rw [isPComplete_iff]; intro x y hxy hx; rw [mem_coe, mem_map] at hx ⊢
    obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨G, hG, hGA⟩ := (mem_filter.mp hA).2
    refine ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, G, hG, fun i hi ↦ ?_⟩, e.apply_symm_apply y⟩
    have hw := wordLtP_iff.mp hxy i; change e A i = y i ∨ e A i ∉ ({1} : Set (Fin 2)) at hw
    rw [show e A i = 1 by simp [e, finsetToBinaryEquiv, hGA hi]] at hw
    simpa [e, finsetToBinaryEquiv] using (hw.resolve_right (by simp)).symm
  have h𝒟'Q : IsPComplete ({0} : Set (Fin 2)) (𝒟' : Set (X → Fin 2)) := by
    rw [isPComplete_iff]; intro x y hxy hx; rw [mem_coe, mem_map] at hx ⊢
    obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨G, hG, hAG⟩ := (mem_filter.mp hA).2
    refine ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, G, hG, fun i hi ↦ hAG ?_⟩, e.apply_symm_apply y⟩
    by_contra hiA
    have hw := wordLtP_iff.mp hxy i; change e A i = y i ∨ e A i ∉ ({0} : Set (Fin 2)) at hw
    rw [show e A i = 0 by simp [e, finsetToBinaryEquiv, hiA]] at hw
    exact absurd ((hw.resolve_right (by simp)).trans
      (by simpa [e, finsetToBinaryEquiv] using hi)) (by decide)
  have hcorr := pComplete_correlation ⟨1, rfl⟩ ⟨0, rfl⟩ (Set.disjoint_singleton.mpr (by decide))
    h𝒰'P h𝒟'Q
  rw [Fintype.card_fin] at hcorr
  have h𝒢_le : #𝒢 ≤ #(𝒰' ∩ 𝒟') := by
    simpa using Finset.card_le_card (s := 𝒢.map e.toEmbedding) (t := 𝒰' ∩ 𝒟') fun y hy ↦ by
      obtain ⟨G, hG, rfl⟩ := mem_map.mp hy
      exact mem_inter.mpr ⟨mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, G, hG, le_rfl⟩),
        mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, G, hG, le_rfl⟩)⟩
  have h4 : 2 ^ Fintype.card X * (4 * #𝒢) ≤ (2 * #𝒰) * (2 * #𝒟) :=
    calc 2 ^ Fintype.card X * (4 * #𝒢) = 4 * (2 ^ Fintype.card X * #𝒢) := by ring
      _ ≤ 4 * (#𝒰' * #𝒟') :=
          Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_left _ h𝒢_le).trans hcorr)
      _ = (2 * #𝒰) * (2 * #𝒟) := by simp only [𝒰', 𝒟', card_map]; ring
  exact Nat.le_of_mul_le_mul_left (h4.trans (Nat.mul_le_mul h𝒰_le h𝒟_le)) (by positivity)

/-- When `Fintype.card X < 2`, any family `𝒢 : Finset (Finset X)` with pairwise nonempty
intersections and pairwise proper unions is empty. -/
theorem eq_empty_of_card_lt_two_of_inter_nonempty_union_ne_univ
    {X : Type*} [Fintype X] [DecidableEq X] (hX : Fintype.card X < 2) {𝒢 : Finset (Finset X)}
    (hinter : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, (G ∩ G').Nonempty)
    (hunion : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∪ G' ≠ Finset.univ) :
    𝒢 = ∅ := by
  have h4 := four_mul_card_le_two_pow_of_inter_nonempty_union_ne_univ hinter hunion
  rcases (by omega : Fintype.card X = 0 ∨ Fintype.card X = 1) with hc | hc <;>
    exact card_eq_zero.mp (by rw [hc] at h4; omega)

/-- **Daykin–Lovász / Seymour theorem**: if `2 ≤ Fintype.card X` and `𝒢 : Finset (Finset X)` has
pairwise nonempty intersections and pairwise proper unions, then
`#𝒢 ≤ 2 ^ (Fintype.card X - 2)`. -/
theorem card_le_two_pow_sub_two_of_inter_nonempty_union_ne_univ
    {X : Type*} [Fintype X] [DecidableEq X] (hX : 2 ≤ Fintype.card X) {𝒢 : Finset (Finset X)}
    (hinter : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, (G ∩ G').Nonempty)
    (hunion : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∪ G' ≠ Finset.univ) :
    #𝒢 ≤ 2 ^ (Fintype.card X - 2) :=
  le_two_pow_sub_two_of_four_mul_le hX
    (four_mul_card_le_two_pow_of_inter_nonempty_union_ne_univ hinter hunion)

/-- Cleared-denominator binary-sequence form of the Daykin–Lovász / Seymour theorem: if
`ℱ : Finset (Fin n → Fin 2)` is `(1, 1)`-intersecting, then `4 * #ℱ ≤ 2 ^ n`. -/
theorem four_mul_card_le_two_pow_of_isWordTIntersecting_one_one {n : ℕ}
    {ℱ : Finset (Fin n → Fin 2)}
    (hℱ : IsWordTIntersecting ![1, 1] (ℱ : Set (Fin n → Fin 2))) :
    4 * #ℱ ≤ 2 ^ n := by
  classical
  let e := finsetToBinaryEquiv (Fin n)
  let 𝒢 : Finset (Finset (Fin n)) := ℱ.map e.symm.toEmbedding
  have hinter : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, (G ∩ G').Nonempty := fun G hG G' hG' ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hG; obtain ⟨z, hz, rfl⟩ := mem_map.mp hG'
    obtain ⟨i, hi⟩ := one_le_card.mp (by simpa using isWordTIntersecting_iff.mp hℱ hy hz 1)
    obtain ⟨hyi, hzi⟩ := mem_inter.mp hi; rw [mem_coordLetterSet] at hyi hzi
    exact ⟨i, mem_inter.mpr
      ⟨by simp [e, finsetToBinaryEquiv, hyi], by simp [e, finsetToBinaryEquiv, hzi]⟩⟩
  have hunion : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∪ G' ≠ Finset.univ := fun G hG G' hG' ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hG; obtain ⟨z, hz, rfl⟩ := mem_map.mp hG'
    obtain ⟨i, hi⟩ := one_le_card.mp (by simpa using isWordTIntersecting_iff.mp hℱ hy hz 0)
    obtain ⟨hyi, hzi⟩ := mem_inter.mp hi; rw [mem_coordLetterSet] at hyi hzi
    intro hun; rcases mem_union.mp (hun ▸ mem_univ i) with hm | hm
    · exact absurd (hyi.symm.trans (by simpa [e, finsetToBinaryEquiv] using hm)) (by decide)
    · exact absurd (hzi.symm.trans (by simpa [e, finsetToBinaryEquiv] using hm)) (by decide)
  simpa [𝒢, Fintype.card_fin] using
    four_mul_card_le_two_pow_of_inter_nonempty_union_ne_univ hinter hunion

/-- When `n < 2`, any `(1, 1)`-intersecting binary sequence family `ℱ : Finset (Fin n → Fin 2)`
is empty. -/
theorem eq_empty_of_lt_two_of_isWordTIntersecting_one_one {n : ℕ} (hn : n < 2)
    {ℱ : Finset (Fin n → Fin 2)}
    (hℱ : IsWordTIntersecting ![1, 1] (ℱ : Set (Fin n → Fin 2))) :
    ℱ = ∅ := by
  have h4 := four_mul_card_le_two_pow_of_isWordTIntersecting_one_one hℱ
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> exact card_eq_zero.mp (by omega)

/-- Binary-sequence restatement of the Daykin–Lovász / Seymour theorem: if `2 ≤ n` and
`ℱ : Finset (Fin n → Fin 2)` is `(1, 1)`-intersecting, then `#ℱ ≤ 2 ^ (n - 2)`. -/
theorem card_le_two_pow_sub_two_of_isWordTIntersecting_one_one {n : ℕ} (hn : 2 ≤ n)
    {ℱ : Finset (Fin n → Fin 2)}
    (hℱ : IsWordTIntersecting ![1, 1] (ℱ : Set (Fin n → Fin 2))) :
    #ℱ ≤ 2 ^ (n - 2) :=
  le_two_pow_sub_two_of_four_mul_le hn
    (four_mul_card_le_two_pow_of_isWordTIntersecting_one_one hℱ)

end DaykinLovaszSeymour

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete nontrivial non-vacuity and sharpness witnesses on `Fin 3` and `Fin 2` for the
Deza–Frankl, Frankl–Füredi, and Daykin–Lovász / Seymour theorems. -/
theorem exists_classical_bounds_witness :
    let Y : Fin 3 → Type := fun i ↦ Fin (if i = 0 then 2 else 3)
    let ℱ₁ : Finset (∀ i, Y i) := Finset.univ.filter fun y ↦ y 0 = 0
    let ℱ₂ : Finset (Fin 3 → Fin 3) := Finset.univ.filter fun y ↦ y 0 = 0 ∧ y 1 = 0
    let 𝒢₃ : Finset (Finset (Fin 3)) := {{0}, {0, 1}}
    let ℱ₃ : Finset (Fin 3 → Fin 2) := {![1, 0, 0], ![1, 1, 0]}
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 2) ∧ Nontrivial (∀ i, Y i) ∧
      (∀ i, Fintype.card (Y 0) ≤ Fintype.card (Y i)) ∧
      IsTupleIntersecting (ℱ₁ : Set (∀ i, Y i)) ∧
      #ℱ₁ = ∏ i : Fin 2, Fintype.card (Y i.succ) ∧
      IsTupleTIntersecting 2 (ℱ₂ : Set (Fin 3 → Fin 3)) ∧ #ℱ₂ = 3 ^ (3 - 2) ∧
      pMax 3 3 (Pi.single 0 2) = (3 : ℝ) ^ (-(2 : ℤ)) ∧
      (∀ G ∈ 𝒢₃, ∀ G' ∈ 𝒢₃, (G ∩ G').Nonempty) ∧
      (∀ G ∈ 𝒢₃, ∀ G' ∈ 𝒢₃, G ∪ G' ≠ Finset.univ) ∧
      4 * #𝒢₃ = 2 ^ 3 ∧ #𝒢₃ = 2 ^ (3 - 2) ∧
      IsWordTIntersecting ![1, 1] (ℱ₃ : Set (Fin 3 → Fin 2)) ∧
      4 * #ℱ₃ = 2 ^ 3 ∧ #ℱ₃ = 2 ^ (3 - 2) := by
  dsimp only
  let Y : Fin 3 → Type := fun i ↦ Fin (if i = 0 then 2 else 3)
  let ℱ₁ : Finset (∀ i, Y i) := Finset.univ.filter fun y ↦ y 0 = 0
  let ℱ₂ : Finset (Fin 3 → Fin 3) := Finset.univ.filter fun y ↦ y 0 = 0 ∧ y 1 = 0
  let 𝒢₃ : Finset (Finset (Fin 3)) := {{0}, {0, 1}}
  let ℱ₃ : Finset (Fin 3 → Fin 2) := {![1, 0, 0], ![1, 1, 0]}
  have hY_nt : Nontrivial (∀ i, Y i) :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ absurd (congr_fun h 0) (by decide)⟩⟩
  have hY_le : ∀ i, Fintype.card (Y 0) ≤ Fintype.card (Y i) := fun i ↦ by fin_cases i <;> decide
  have hℱ₁_int : IsTupleIntersecting (ℱ₁ : Set (∀ i, Y i)) :=
    isTupleIntersecting_iff.mpr fun y hy z hz ↦
      ⟨0, (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm⟩
  have hℱ₁_card : #ℱ₁ = ∏ i : Fin 2, Fintype.card (Y i.succ) := by
    let e : ℱ₁ ≃ (∀ i : Fin 2, Y i.succ) :=
      ⟨fun y i ↦ y.1 i.succ,
       fun g ↦ ⟨fun i ↦ Fin.cases (0 : Y 0) g i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩,
       fun y ↦ Subtype.ext (funext fun i ↦ by
         induction i using Fin.cases with
         | zero => exact (mem_filter.mp y.2).2.symm
         | succ _ => rfl), fun _ ↦ rfl⟩
    simpa [Fintype.card_pi] using Fintype.card_congr e
  have hℱ₂_int : IsTupleTIntersecting 2 (ℱ₂ : Set (Fin 3 → Fin 3)) := by
    rw [isTupleTIntersecting_iff]; intro y hy z hz; rw [mem_coe, mem_filter] at hy hz
    refine (by decide : 2 ≤ #({0, 1} : Finset (Fin 3))).trans (Finset.card_le_card fun i hi ↦ ?_)
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_coordMatchSet.mpr
      (by first | exact hy.2.1.trans hz.2.1.symm | exact hy.2.2.trans hz.2.2.symm)
  have hℱ₂_card : #ℱ₂ = 3 ^ (3 - 2) := by
    let e : ℱ₂ ≃ Fin 3 :=
      ⟨fun y ↦ y.1 2,
       fun a ↦ ⟨fun i ↦ if i = 2 then a else 0, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩,
       fun y ↦ Subtype.ext (funext fun i ↦ by
         have hy := (mem_filter.mp y.2).2
         fin_cases i <;> simp [hy.1, hy.2]), fun a ↦ by simp⟩
    simpa using Fintype.card_congr e
  have hℱ₃_int : IsWordTIntersecting ![1, 1] (ℱ₃ : Set (Fin 3 → Fin 2)) := by
    rw [isWordTIntersecting_iff]; intro y hy z hz a
    simp only [ℱ₃, mem_coe, mem_insert, mem_singleton] at hy hz
    have hmem : y (if a = 0 then 2 else 0) = a ∧ z (if a = 0 then 2 else 0) = a := by
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> fin_cases a <;> decide
    exact (by fin_cases a <;> decide : ![1, 1] a ≤ 1).trans (one_le_card.mpr
      ⟨_, mem_inter.mpr ⟨mem_coordLetterSet.mpr hmem.1, mem_coordLetterSet.mpr hmem.2⟩⟩)
  refine ⟨inferInstance, inferInstance, hY_nt, hY_le, hℱ₁_int, hℱ₁_card,
    hℱ₂_int, hℱ₂_card, pMax_single_eq_inv_pow (by omega) (by omega) (by omega) 0,
    by decide, by decide, by decide, by decide, hℱ₃_int, by decide, by decide⟩

end Witnesses

end Papers.arxiv_2408_08221
