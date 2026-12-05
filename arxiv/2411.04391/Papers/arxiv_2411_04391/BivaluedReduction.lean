module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.Factored

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bivalued Reduction, Section 4 Corollaries & 15/13 Lower Bound (`arXiv:2411.04391`, §4, §6.1)

This module proves the Reduction Lemma for Bivalued Instances (`main.tex:569-638`), combines it
with `factored_reduction_lemma` to obtain the unified Reduction Lemma (`lem:reduction`,
`main.tex:424-430`) and its two corollaries (`cor:hffd` and `cor:monotonicity`,
`main.tex:435-449`), and proves the tight `15/13` lower bound example (`exm:15/13`,
`main.tex:647-656`).

## Main definitions

* `Papers.arxiv_2411_04391.largeChores`, `smallChores`: the large-chore subset `L(B)` and
  small-chore subset `S(B)` of a bundle `B` in a bivalued instance (`main.tex:575`).

## Main results

* `Papers.arxiv_2411_04391.bivalued_reduction_lemma`: Reduction Lemma for Bivalued Instances
  (`main.tex:569-573`).
* `Papers.arxiv_2411_04391.reduction_lemma`: Lemma `lem:reduction` (`main.tex:424-430`).
* `Papers.arxiv_2411_04391.hffd_reduction_cor`: Corollary `cor:hffd` (`main.tex:435-439`).
* `Papers.arxiv_2411_04391.ffd_monotone_cor`: Corollary `cor:monotonicity` (`main.tex:445-449`).
* `Papers.arxiv_2411_04391.bivalued_lower_bound_15_13`: Example `exm:15/13` (`main.tex:647-656`).
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Large and small chores in bivalued instances -/

/-- Set `L(B)` of chores in `B` with cost `l` (`main.tex:575`). -/
noncomputable def largeChores {m : ℕ} (v : Fin m → ℝ) (l : ℝ) (B : Finset (Fin m)) :
    Finset (Fin m) := by
  classical
  exact B.filter fun c ↦ v c = l

/-- Set `S(B)` of chores in `B` with cost `s` (`main.tex:575`). -/
noncomputable def smallChores {m : ℕ} (v : Fin m → ℝ) (s : ℝ) (B : Finset (Fin m)) :
    Finset (Fin m) := by
  classical
  exact B.filter fun c ↦ v c = s

theorem mem_largeChores {m : ℕ} {v : Fin m → ℝ} {l : ℝ} {B : Finset (Fin m)} {c : Fin m} :
    c ∈ largeChores v l B ↔ c ∈ B ∧ v c = l := by
  classical
  simp [largeChores]

theorem mem_smallChores {m : ℕ} {v : Fin m → ℝ} {s : ℝ} {B : Finset (Fin m)} {c : Fin m} :
    c ∈ smallChores v s B ↔ c ∈ B ∧ v c = s := by
  classical
  simp [smallChores]

theorem largeChores_subset {m : ℕ} (v : Fin m → ℝ) (l : ℝ) (B : Finset (Fin m)) :
    largeChores v l B ⊆ B := by
  intro c hc
  exact (mem_largeChores.mp hc).1

theorem smallChores_subset {m : ℕ} (v : Fin m → ℝ) (s : ℝ) (B : Finset (Fin m)) :
    smallChores v s B ⊆ B := by
  intro c hc
  exact (mem_smallChores.mp hc).1

theorem disjoint_large_small {m : ℕ} {v : Fin m → ℝ} {s l : ℝ} (hsl : s < l)
    (B : Finset (Fin m)) : Disjoint (largeChores v l B) (smallChores v s B) := by
  refine Finset.disjoint_left.mpr fun c hL hS ↦ ?_
  have h1 := (mem_largeChores.mp hL).2
  have h2 := (mem_smallChores.mp hS).2
  linarith

theorem union_large_small {m : ℕ} {v : Fin m → ℝ} {s l : ℝ} (hbv : IsBivaluedWith v s l)
    (B : Finset (Fin m)) : largeChores v l B ∪ smallChores v s B = B := by
  ext c
  simp only [Finset.mem_union, mem_largeChores, mem_smallChores]
  constructor
  · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  · intro hc
    rcases hbv.mem c with hs | hl
    · exact Or.inr ⟨hc, hs⟩
    · exact Or.inl ⟨hc, hl⟩

theorem card_eq_large_add_small {m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) (B : Finset (Fin m)) :
    B.card = (largeChores v l B).card + (smallChores v s B).card := by
  conv_lhs => rw [← union_large_small hbv B]
  exact Finset.card_union_of_disjoint (disjoint_large_small hsl B)

theorem bundleCost_largeChores {m : ℕ} (v : Fin m → ℝ) (l : ℝ) (B : Finset (Fin m)) :
    bundleCost v (largeChores v l B) = ((largeChores v l B).card : ℝ) * l := by
  rw [bundleCost_eq_sum, Finset.sum_congr rfl fun c hc ↦ (mem_largeChores.mp hc).2]
  simp

theorem bundleCost_smallChores {m : ℕ} (v : Fin m → ℝ) (s : ℝ) (B : Finset (Fin m)) :
    bundleCost v (smallChores v s B) = ((smallChores v s B).card : ℝ) * s := by
  rw [bundleCost_eq_sum, Finset.sum_congr rfl fun c hc ↦ (mem_smallChores.mp hc).2]
  simp

theorem bundleCost_bivalued {m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) (B : Finset (Fin m)) :
    bundleCost v B = ((largeChores v l B).card : ℝ) * l + ((smallChores v s B).card : ℝ) * s := by
  conv_lhs => rw [← union_large_small hbv B]
  rw [bundleCost_union v (disjoint_large_small hsl B),
    bundleCost_largeChores, bundleCost_smallChores]

theorem sortedBundle_map_bivalued {m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) (B : Finset (Fin m)) :
    (sortedBundle v B).map v =
      List.replicate (largeChores v l B).card l ++ List.replicate (smallChores v s B).card s := by
  classical
  set R := List.replicate (largeChores v l B).card l ++ List.replicate (smallChores v s B).card s
  have hpwR : R.Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
    rw [List.mem_replicate.mp hx |>.2, List.mem_replicate.mp hy |>.2]
    exact hsl.le
  have hperm : ((sortedBundle v B).map v).Perm R := by
    rw [List.perm_iff_count]
    intro w
    rw [count_sortedBundle_map, List.count_append, List.count_replicate, List.count_replicate]
    by_cases hwl : w = l
    · subst hwl
      have hne : s ≠ w := ne_of_lt hsl
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne, add_zero]
      rfl
    · by_cases hws : w = s
      · subst hws
        have hne : l ≠ w := ne_of_gt hsl
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne, zero_add]
        rfl
      · have hne1 : l ≠ w := Ne.symm hwl
        have hne2 : s ≠ w := Ne.symm hws
        simp only [beq_iff_eq, hne1, hne2, ↓reduceIte, add_zero]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ hvc
        rcases hbv.mem c with hs | hl
        · exact hws (hvc.symm.trans hs)
        · exact hwl (hvc.symm.trans hl)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (pairwise_cost_sortedBundle v B) hpwR

theorem nthCost_bivalued {m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) (B : Finset (Fin m)) (p : ℕ) :
    nthCost v B p =
      if p < (largeChores v l B).card then l
      else if p < (largeChores v l B).card + (smallChores v s B).card then s
      else 0 := by
  have hmap := sortedBundle_map_bivalued hbv hsl B
  have hcard := card_eq_large_add_small hbv hsl B
  by_cases h1 : p < (largeChores v l B).card
  · simp only [h1, ↓reduceIte]
    have hp : p < (sortedBundle v B).length := by
      rw [length_sortedBundle, hcard]; omega
    rw [nthCost_eq_getElem v B hp]
    have hopt := congrArg (fun xs ↦ xs[p]?) hmap
    simpa [hp, List.getElem?_append_left, h1] using hopt
  · by_cases h2 : p < (largeChores v l B).card + (smallChores v s B).card
    · simp only [h1, h2, ↓reduceIte]
      have hp : p < (sortedBundle v B).length := by
        rw [length_sortedBundle, hcard]; exact h2
      rw [nthCost_eq_getElem v B hp]
      have hopt := congrArg (fun xs ↦ xs[p]?) hmap
      have hge : (largeChores v l B).card ≤ p := le_of_not_gt h1
      have hsub : p - (largeChores v l B).card < (smallChores v s B).card := by omega
      simpa [hp, List.getElem?_append_right, hge, hsub] using hopt
    · simp only [h1, h2, ↓reduceIte]
      exact nthCost_eq_zero_of_ge v B (by rw [hcard]; omega)

theorem lexEq_bivalued_iff {m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {B₁ B₂ : Finset (Fin m)} :
    lexEq v B₁ B₂ ↔
      (largeChores v l B₁).card = (largeChores v l B₂).card ∧
      (smallChores v s B₁).card = (smallChores v s B₂).card := by
  rw [lexEq_iff_count_cost hbv.isPositiveCost]
  constructor
  · intro h
    exact ⟨h l, h s⟩
  · rintro ⟨hL, hS⟩ w
    by_cases hwl : w = l
    · subst hwl; exact hL
    · by_cases hws : w = s
      · subst hws; exact hS
      · have hemp : ∀ B : Finset (Fin m), (B.filter fun c ↦ v c = w) = ∅ := by
          intro B
          rw [Finset.filter_eq_empty_iff]
          intro c _ hvc
          rcases hbv.mem c with hs | hl
          · exact hws (hvc.symm.trans hs)
          · exact hwl (hvc.symm.trans hl)
        rw [hemp B₁, hemp B₂]

theorem lexLt_bivalued_iff {m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {B₁ B₂ : Finset (Fin m)} :
    lexLt v B₁ B₂ ↔
      (largeChores v l B₁).card < (largeChores v l B₂).card ∨
      ((largeChores v l B₁).card = (largeChores v l B₂).card ∧
        (smallChores v s B₁).card < (smallChores v s B₂).card) := by
  set a₁ := (largeChores v l B₁).card
  set a₂ := (largeChores v l B₂).card
  set b₁ := (smallChores v s B₁).card
  set b₂ := (smallChores v s B₂).card
  have hs_pos : 0 < s := hbv.s_pos
  rw [lexLt_iff]
  constructor
  · rintro ⟨q, heq, hlt⟩
    rw [nthCost_bivalued hbv hsl B₁ q, nthCost_bivalued hbv hsl B₂ q] at hlt
    rcases lt_trichotomy a₁ a₂ with hLa | hLa | hLa
    · exact Or.inl hLa
    · right
      refine ⟨hLa, ?_⟩
      by_contra hge
      have hle : b₂ ≤ b₁ := le_of_not_gt hge
      split_ifs at hlt <;> first | omega | linarith
    · exfalso
      have hqa : q ≤ a₂ := by
        by_contra hgt
        have hlt_a₂ : a₂ < q := lt_of_not_ge hgt
        have h_eq_a₂ := heq a₂ hlt_a₂
        rw [nthCost_bivalued hbv hsl B₁ a₂, nthCost_bivalued hbv hsl B₂ a₂] at h_eq_a₂
        split_ifs at h_eq_a₂ <;> first | omega | linarith
      split_ifs at hlt <;> first | omega | linarith
  · rintro (hLa | ⟨hLa, hSb⟩)
    · refine ⟨a₁, fun p hp ↦ ?_, ?_⟩
      · rw [nthCost_bivalued hbv hsl B₁ p, nthCost_bivalued hbv hsl B₂ p]
        have hp2 : p < a₂ := hp.trans hLa
        simp [a₁, a₂, hp, hp2]
      · rw [nthCost_bivalued hbv hsl B₁ a₁, nthCost_bivalued hbv hsl B₂ a₁]
        simp only [a₁, a₂, lt_irrefl, ↓reduceIte, hLa]
        split_ifs <;> linarith
    · refine ⟨a₁ + b₁, fun p hp ↦ ?_, ?_⟩
      · rw [nthCost_bivalued hbv hsl B₁ p, nthCost_bivalued hbv hsl B₂ p]
        have hp2 : p < a₂ + b₂ := by omega
        by_cases hpa : p < a₁
        · have hpa2 : p < a₂ := by omega
          simp [a₁, a₂, hpa, hpa2]
        · have hpa2 : ¬ p < a₂ := by omega
          simp [a₁, a₂, b₁, b₂, hpa, hpa2, hp, hp2]
      · rw [nthCost_bivalued hbv hsl B₁ (a₁ + b₁), nthCost_bivalued hbv hsl B₂ (a₁ + b₁)]
        have h1 : ¬ a₁ + b₁ < a₁ := by omega
        have h3 : ¬ a₁ + b₁ < a₂ := by omega
        have h4 : a₁ + b₁ < a₂ + b₂ := by omega
        simp [a₁, a₂, b₁, b₂, h1, h3, h4, hs_pos]

theorem lexLe_bivalued_iff {m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {B₁ B₂ : Finset (Fin m)} :
    lexLe v B₁ B₂ ↔
      (largeChores v l B₁).card < (largeChores v l B₂).card ∨
      ((largeChores v l B₁).card = (largeChores v l B₂).card ∧
        (smallChores v s B₁).card ≤ (smallChores v s B₂).card) := by
  rw [lexLe_iff, lexEq_bivalued_iff hbv hsl, lexLt_bivalued_iff hbv hsl]
  constructor
  · rintro (⟨hL, hS⟩ | hL | ⟨hL, hS⟩)
    · exact Or.inr ⟨hL, hS.le⟩
    · exact Or.inl hL
    · exact Or.inr ⟨hL, hS.le⟩
  · rintro (hL | ⟨hL, hS⟩)
    · exact Or.inr (Or.inl hL)
    · rcases eq_or_lt_of_le hS with hEq | hLt
      · exact Or.inl ⟨hL, hEq⟩
      · exact Or.inr (Or.inr ⟨hL, hLt⟩)

/-! ### Reduction Lemma for Bivalued Instances (`alg:reduce-bivalue`, `main.tex:569-638`) -/

/-- Helper: if `P` is complete, `∀ i < k, P_i =_lex Q_i`, and `|(P_k)_w| < |(Q_k)_w|`, then some
bundle `r > k` contains a chore of cost `w`. -/
private theorem exists_later_chore_of_count_lt {n m : ℕ} {v : Fin m → ℝ}
    (hv : IsPositiveCost v) {P Q : BundleAllocation n m} (hP : P.IsComplete)
    {k : Fin n} {w : ℝ}
    (hpref : ∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i))
    (hlt : ((P.bundle k).filter fun c ↦ v c = w).card <
      ((Q.bundle k).filter fun c ↦ v c = w).card) :
    ∃ r : Fin n, k < r ∧ ((P.bundle r).filter fun c ↦ v c = w).Nonempty := by
  classical
  set le_k : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≤ k
  have hsumP_lt_Q : ∑ i ∈ le_k, ((P.bundle i).filter fun c ↦ v c = w).card <
      ∑ i ∈ le_k, ((Q.bundle i).filter fun c ↦ v c = w).card := by
    have hk_in : k ∈ le_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hk_in, ← Finset.add_sum_erase _ _ hk_in]
    have hrest : ∑ i ∈ le_k.erase k, ((P.bundle i).filter fun c ↦ v c = w).card =
        ∑ i ∈ le_k.erase k, ((Q.bundle i).filter fun c ↦ v c = w).card := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      have hle : i ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      exact lexEq_count_cost hv (hpref i (lt_of_le_of_ne hle hne)) w
    omega
  have hQ_le_univ : ∑ i ∈ le_k, ((Q.bundle i).filter fun c ↦ v c = w).card ≤
      (Finset.univ.filter fun c : Fin m ↦ v c = w).card := by
    have hcard_u : ∑ i ∈ le_k, ((Q.bundle i).filter fun c ↦ v c = w).card =
        ((le_k.biUnion Q.bundle).filter fun c ↦ v c = w).card := by
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro a _ b _ hab
      exact (Q.pairwiseDisjoint hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hcard_u]
    exact Finset.card_le_card fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2⟩
  have hP_total : (Finset.univ.filter fun c : Fin m ↦ v c = w).card =
      ∑ i : Fin n, ((P.bundle i).filter fun c ↦ v c = w).card := by
    have hpart : (Finset.univ : Finset (Fin m)) = Finset.univ.biUnion P.bundle :=
      (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp hP).symm
    rw [hpart, Finset.filter_biUnion, Finset.card_biUnion]
    intro a _ b _ hab
    exact (P.pairwiseDisjoint hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  by_contra hnone
  push Not at hnone
  have hsum_eq : ∑ i : Fin n, ((P.bundle i).filter fun c ↦ v c = w).card =
      ∑ i ∈ le_k, ((P.bundle i).filter fun c ↦ v c = w).card := by
    refine (Finset.sum_subset (Finset.subset_univ le_k) fun i _ hi ↦ ?_).symm
    have hgt : k < i := lt_of_not_ge fun hle ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
    rw [hnone i hgt, Finset.card_empty]
  omega

/-- Move `t` large chores one by one from the last bundle `> k` holding a large chore into
`P.bundle k`, preserving completeness, prefix `< k`, small-chore counts everywhere, cost
non-increase on `> k`, and the untouched-before-last-large invariant. -/
private theorem move_large_from_last {n m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {P₀ Q : BundleAllocation n m} {k : Fin n} :
    ∀ t : ℕ, ∀ P : BundleAllocation n m,
      P.IsComplete →
      (∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i)) →
      (largeChores v l (P.bundle k)).card + t = (largeChores v l (Q.bundle k)).card →
      (∀ i : Fin n, k < i →
        (largeChores v l (P.bundle i)).card ≤ (largeChores v l (P₀.bundle i)).card) →
      (∀ i : Fin n, k < i →
        (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (P.bundle z)).card) →
        (largeChores v l (P.bundle i)).card = (largeChores v l (P₀.bundle i)).card ∧
        (smallChores v s (P.bundle i)).card ≤ (smallChores v s (P₀.bundle i)).card) →
      ∃ P' : BundleAllocation n m,
        P'.IsComplete ∧
        (∀ i : Fin n, i < k → P'.bundle i = P.bundle i) ∧
        (largeChores v l (P'.bundle k)).card = (largeChores v l (Q.bundle k)).card ∧
        (smallChores v s (P'.bundle k)).card = (smallChores v s (P.bundle k)).card ∧
        (∀ i : Fin n, k < i → bundleCost v (P'.bundle i) ≤ bundleCost v (P.bundle i)) ∧
        (∀ i : Fin n, k < i →
          (largeChores v l (P'.bundle i)).card ≤ (largeChores v l (P₀.bundle i)).card) ∧
        (∀ i : Fin n, k < i →
          (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (P'.bundle z)).card) →
          (largeChores v l (P'.bundle i)).card = (largeChores v l (P₀.bundle i)).card ∧
          (smallChores v s (P'.bundle i)).card ≤ (smallChores v s (P₀.bundle i)).card) := by
  classical
  intro t
  induction t with
  | zero =>
      intro P hP _ hcard hleL hinv
      exact ⟨P, hP, fun _ _ ↦ rfl, by omega, rfl, fun _ _ ↦ le_rfl, hleL, hinv⟩
  | succ t ih =>
      intro P hP hpref hcard hleL hinv
      have hltL : ((P.bundle k).filter fun c ↦ v c = l).card <
          ((Q.bundle k).filter fun c ↦ v c = l).card := by
        change (largeChores v l (P.bundle k)).card < (largeChores v l (Q.bundle k)).card
        omega
      obtain ⟨r₀, hr₀, hne_r₀⟩ :=
        exists_later_chore_of_count_lt hbv.isPositiveCost hP hpref hltL
      set cand : Finset (Fin n) :=
        Finset.univ.filter fun r : Fin n ↦ k < r ∧ 0 < (largeChores v l (P.bundle r)).card
      have hcand_ne : cand.Nonempty :=
        ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀, Finset.card_pos.mpr hne_r₀⟩⟩
      set z := cand.max' hcand_ne
      have hz_mem := Finset.mem_filter.mp (Finset.max'_mem cand hcand_ne)
      have hkz : k < z := hz_mem.2.1
      have hz_pos : 0 < (largeChores v l (P.bundle z)).card := hz_mem.2.2
      have hz_max : ∀ r : Fin n, z < r → (largeChores v l (P.bundle r)).card = 0 := by
        intro r hzr
        by_contra hne0
        have hr_in : r ∈ cand :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hkz.trans hzr, Nat.pos_of_ne_zero hne0⟩
        exact not_le_of_gt hzr (Finset.le_max' cand r hr_in)
      obtain ⟨c, hcL⟩ := Finset.card_pos.mp hz_pos
      have hc_z : c ∈ P.bundle z := (mem_largeChores.mp hcL).1
      have hvc : v c = l := (mem_largeChores.mp hcL).2
      have hc_not_k : c ∉ P.bundle k := fun hck ↦ (ne_of_lt hkz) (P.eq_of_mem_bundle hck hc_z)
      set P₁ := swap P (ne_of_lt hkz) ∅ {c} (Finset.empty_subset _)
        (Finset.singleton_subset_iff.mpr hc_z)
      have hP₁_k : P₁.bundle k = insert c (P.bundle k) := by
        rw [swap_bundle_left]
        ext x; simp [Finset.union_comm]
      have hP₁_z : P₁.bundle z = (P.bundle z).erase c := by
        rw [swap_bundle_right]
        ext x; simp [Finset.mem_erase, and_comm]
      have hL_k :
          (largeChores v l (P₁.bundle k)).card = (largeChores v l (P.bundle k)).card + 1 := by
        rw [hP₁_k]
        have hEq : largeChores v l (insert c (P.bundle k)) =
            insert c (largeChores v l (P.bundle k)) := by
          ext x
          simp only [mem_largeChores, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxl⟩
          · rintro (rfl | ⟨hx, hxl⟩)
            · exact ⟨Or.inl rfl, hvc⟩
            · exact ⟨Or.inr hx, hxl⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hc_not_k (largeChores_subset v l _ h))]
      have hS_k : (smallChores v s (P₁.bundle k)).card = (smallChores v s (P.bundle k)).card := by
        rw [hP₁_k]
        congr 1
        ext x
        simp only [mem_smallChores, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxs⟩
          · linarith
          · exact ⟨hx, hxs⟩
        · rintro ⟨hx, hxs⟩
          exact ⟨Or.inr hx, hxs⟩
      have hL_z :
          (largeChores v l (P₁.bundle z)).card + 1 = (largeChores v l (P.bundle z)).card := by
        rw [hP₁_z]
        have hEq : largeChores v l ((P.bundle z).erase c) =
            (largeChores v l (P.bundle z)).erase c := by
          ext x; simp [mem_largeChores]; tauto
        rw [hEq, Finset.card_erase_add_one hcL]
      have hP₁_other : ∀ i : Fin n, i ≠ k → i ≠ z → P₁.bundle i = P.bundle i :=
        fun i hik hiz ↦ swap_bundle_other P (ne_of_lt hkz) ∅ {c} _ _ hik hiz
      have hpref₁ : ∀ i : Fin n, i < k → lexEq v (P₁.bundle i) (Q.bundle i) := by
        intro i hi
        rw [hP₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))]
        exact hpref i hi
      have hleL₁ : ∀ i : Fin n, k < i →
          (largeChores v l (P₁.bundle i)).card ≤ (largeChores v l (P₀.bundle i)).card := by
        intro i hi
        by_cases hiz : i = z
        · subst hiz; have := hleL z hi; omega
        · rw [hP₁_other i (ne_of_gt hi) hiz]; exact hleL i hi
      have hinv₁ : ∀ i : Fin n, k < i →
          (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (P₁.bundle w)).card) →
          (largeChores v l (P₁.bundle i)).card = (largeChores v l (P₀.bundle i)).card ∧
          (smallChores v s (P₁.bundle i)).card ≤ (smallChores v s (P₀.bundle i)).card := by
        intro i hi ⟨w, hiw, hw_pos⟩
        have hw_le_z : w ≤ z := by
          by_contra hgt
          have hzw : z < w := lt_of_not_ge hgt
          rw [hP₁_other w (ne_of_gt (hi.trans hiw)) (ne_of_gt hzw), hz_max w hzw] at hw_pos
          omega
        have hiz : i ≠ z := ne_of_lt (lt_of_lt_of_le hiw hw_le_z)
        rw [hP₁_other i (ne_of_gt hi) hiz]
        have hw_pos_P : 0 < (largeChores v l (P.bundle w)).card := by
          by_cases hwz : w = z
          · subst hwz; exact hz_pos
          · rwa [hP₁_other w (ne_of_gt (hi.trans hiw)) hwz] at hw_pos
        exact hinv i hi ⟨w, hiw, hw_pos_P⟩
      obtain ⟨P', hP', hsame', hL', hS', hmon', hleL', hinv'⟩ :=
        ih P₁ (swap_isComplete _ _ _ _ _ hP) hpref₁ (by omega) hleL₁ hinv₁
      refine ⟨P', hP', fun i hi ↦ (hsame' i hi).trans
        (hP₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))),
        hL', hS'.trans hS_k, fun i hi ↦ (hmon' i hi).trans ?_, hleL', hinv'⟩
      by_cases hiz : i = z
      · subst hiz
        rw [bundleCost_swap_right, bundleCost_singleton, bundleCost_empty]
        linarith [hbv.s_pos]
      · rw [hP₁_other i (ne_of_gt hi) hiz]

/-- Move `t` small chores from bundles `> k` into `P.bundle k`, preserving completeness, prefix
`< k`, large-chore counts everywhere, cost non-increase on `> k`, and small-chore upper bounds on
`> k`. -/
private theorem move_small_from_later {n m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (hbv : IsBivaluedWith v s l) (hsl : s < l) {P₀ Q : BundleAllocation n m} {k : Fin n} :
    ∀ t : ℕ, ∀ P : BundleAllocation n m,
      P.IsComplete →
      (∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i)) →
      (smallChores v s (P.bundle k)).card + t = (smallChores v s (Q.bundle k)).card →
      (∀ i : Fin n, k < i →
        (largeChores v l (P.bundle i)).card ≤ (largeChores v l (P₀.bundle i)).card) →
      (∀ i : Fin n, k < i →
        (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (P.bundle z)).card) →
        (largeChores v l (P.bundle i)).card = (largeChores v l (P₀.bundle i)).card ∧
        (smallChores v s (P.bundle i)).card ≤ (smallChores v s (P₀.bundle i)).card) →
      ∃ P' : BundleAllocation n m,
        P'.IsComplete ∧
        (∀ i : Fin n, i < k → P'.bundle i = P.bundle i) ∧
        (largeChores v l (P'.bundle k)).card = (largeChores v l (P.bundle k)).card ∧
        (smallChores v s (P'.bundle k)).card = (smallChores v s (Q.bundle k)).card ∧
        (∀ i : Fin n, k < i → bundleCost v (P'.bundle i) ≤ bundleCost v (P.bundle i)) ∧
        (∀ i : Fin n, k < i →
          (largeChores v l (P'.bundle i)).card ≤ (largeChores v l (P₀.bundle i)).card) ∧
        (∀ i : Fin n, k < i →
          (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (P'.bundle z)).card) →
          (largeChores v l (P'.bundle i)).card = (largeChores v l (P₀.bundle i)).card ∧
          (smallChores v s (P'.bundle i)).card ≤ (smallChores v s (P₀.bundle i)).card) := by
  classical
  intro t
  induction t with
  | zero =>
      intro P hP _ hcard hleL hinv
      exact ⟨P, hP, fun _ _ ↦ rfl, rfl, by omega, fun _ _ ↦ le_rfl, hleL, hinv⟩
  | succ t ih =>
      intro P hP hpref hcard hleL hinv
      have hltS : ((P.bundle k).filter fun c ↦ v c = s).card <
          ((Q.bundle k).filter fun c ↦ v c = s).card := by
        change (smallChores v s (P.bundle k)).card < (smallChores v s (Q.bundle k)).card
        omega
      obtain ⟨r, hkr, c, hcS⟩ :=
        exists_later_chore_of_count_lt hbv.isPositiveCost hP hpref hltS
      have hc_r : c ∈ P.bundle r := (Finset.mem_filter.mp hcS).1
      have hvc : v c = s := (Finset.mem_filter.mp hcS).2
      have hc_not_k : c ∉ P.bundle k := fun hck ↦ (ne_of_lt hkr) (P.eq_of_mem_bundle hck hc_r)
      set P₁ := swap P (ne_of_lt hkr) ∅ {c} (Finset.empty_subset _)
        (Finset.singleton_subset_iff.mpr hc_r)
      have hP₁_k : P₁.bundle k = insert c (P.bundle k) := by
        rw [swap_bundle_left]; ext x; simp [Finset.union_comm]
      have hP₁_r : P₁.bundle r = (P.bundle r).erase c := by
        rw [swap_bundle_right]; ext x; simp [Finset.mem_erase, and_comm]
      have hP₁_other : ∀ i : Fin n, i ≠ k → i ≠ r → P₁.bundle i = P.bundle i :=
        fun i hik hir ↦ swap_bundle_other P (ne_of_lt hkr) ∅ {c} _ _ hik hir
      have hS_k :
          (smallChores v s (P₁.bundle k)).card = (smallChores v s (P.bundle k)).card + 1 := by
        rw [hP₁_k]
        have hEq : smallChores v s (insert c (P.bundle k)) =
            insert c (smallChores v s (P.bundle k)) := by
          ext x
          simp only [mem_smallChores, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxs⟩
          · rintro (rfl | ⟨hx, hxs⟩)
            · exact ⟨Or.inl rfl, hvc⟩
            · exact ⟨Or.inr hx, hxs⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hc_not_k (smallChores_subset v s _ h))]
      have hL_k : (largeChores v l (P₁.bundle k)).card = (largeChores v l (P.bundle k)).card := by
        rw [hP₁_k]
        congr 1; ext x; simp only [mem_largeChores, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxl⟩
          · linarith
          · exact ⟨hx, hxl⟩
        · rintro ⟨hx, hxl⟩; exact ⟨Or.inr hx, hxl⟩
      have hL_eq_later : ∀ i : Fin n, k < i →
          (largeChores v l (P₁.bundle i)).card = (largeChores v l (P.bundle i)).card := by
        intro i hi
        by_cases hir : i = r
        · subst hir
          rw [hP₁_r]
          congr 1; ext x; simp only [mem_largeChores, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hx⟩, hxl⟩; exact ⟨hx, hxl⟩
          · rintro ⟨hx, hxl⟩
            exact ⟨⟨fun hxc ↦ by subst hxc; linarith, hx⟩, hxl⟩
        · rw [hP₁_other i (ne_of_gt hi) hir]
      have hS_le_later : ∀ i : Fin n, k < i →
          (smallChores v s (P₁.bundle i)).card ≤ (smallChores v s (P.bundle i)).card := by
        intro i hi
        by_cases hir : i = r
        · subst hir
          rw [hP₁_r]
          exact Finset.card_le_card fun x hx ↦
            mem_smallChores.mpr ⟨Finset.mem_of_mem_erase (mem_smallChores.mp hx).1,
              (mem_smallChores.mp hx).2⟩
        · rw [hP₁_other i (ne_of_gt hi) hir]
      have hpref₁ : ∀ i : Fin n, i < k → lexEq v (P₁.bundle i) (Q.bundle i) := by
        intro i hi
        rw [hP₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkr))]
        exact hpref i hi
      have hleL₁ : ∀ i : Fin n, k < i →
          (largeChores v l (P₁.bundle i)).card ≤ (largeChores v l (P₀.bundle i)).card :=
        fun i hi ↦ (hL_eq_later i hi).le.trans (hleL i hi)
      have hinv₁ : ∀ i : Fin n, k < i →
          (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (P₁.bundle z)).card) →
          (largeChores v l (P₁.bundle i)).card = (largeChores v l (P₀.bundle i)).card ∧
          (smallChores v s (P₁.bundle i)).card ≤ (smallChores v s (P₀.bundle i)).card := by
        intro i hi ⟨z, hiz, hz_pos⟩
        rw [hL_eq_later z (hi.trans hiz)] at hz_pos
        obtain ⟨hLi, hSi⟩ := hinv i hi ⟨z, hiz, hz_pos⟩
        exact ⟨(hL_eq_later i hi).trans hLi, (hS_le_later i hi).trans hSi⟩
      obtain ⟨P', hP', hsame', hL', hS', hmon', hleL', hinv'⟩ :=
        ih P₁ (swap_isComplete _ _ _ _ _ hP) hpref₁ (by omega) hleL₁ hinv₁
      refine ⟨P', hP', fun i hi ↦ (hsame' i hi).trans
        (hP₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkr))),
        hL'.trans hL_k, hS', fun i hi ↦ (hmon' i hi).trans ?_, hleL', hinv'⟩
      by_cases hir : i = r
      · subst hir
        rw [bundleCost_swap_right, bundleCost_singleton, bundleCost_empty]
        linarith [hbv.s_pos]
      · rw [hP₁_other i (ne_of_gt hi) hir]

/-- **Reduction Lemma for Bivalued Instances** (`alg:reduce-bivalue`, `main.tex:569-638`):
For any threshold `τ > 0` and any bivalued cost function `v`, if `FFD(M, v, τ)` allocates all
chores into `n` bins and `(M, Q, v, τ)` is First Fit Valid, then `Q` contains all chores. -/
theorem bivalued_reduction_lemma {n m : ℕ} {v : Fin m → ℝ} (hv : IsBivalued v)
    {τ : ℝ} (hτ : 0 < τ)
    (hFFD : (ffdAlloc n hv.isPositiveCost.nonneg hτ.le).IsComplete)
    {Q : BundleAllocation n m} (hQ : IsFirstFitValid Q v τ) :
    Q.IsComplete := by
  classical
  obtain ⟨s, l, hbv⟩ := isBivalued_iff.mp hv
  rcases eq_or_lt_of_le hbv.s_le_l with rfl | hsl
  · -- Degenerate case `s = l`: `v` is constant, hence factored!
    have hfac : IsFactored v := by
      rw [isFactored_iff]
      refine ⟨hbv.isPositiveCost, fun c₁ c₂ _ ↦ ⟨1, Nat.one_pos, ?_⟩⟩
      rcases hbv.mem c₁ with h₁ | h₁ <;> rcases hbv.mem c₂ with h₂ | h₂ <;> simp [h₁, h₂]
    exact factored_reduction_lemma hfac hτ hFFD hQ
  · set P₀ := ffdAlloc n hv.isPositiveCost.nonneg hτ.le
    have hloop : ∀ r ≤ n,
        ∃ P : BundleAllocation n m,
          P.IsComplete ∧
          (∀ i : Fin n, i.val < r → lexEq v (P.bundle i) (Q.bundle i)) ∧
          (∀ i : Fin n, r ≤ i.val → bundleCost v (P.bundle i) ≤ τ) ∧
          (∀ i : Fin n, r ≤ i.val →
            (largeChores v l (P.bundle i)).card ≤ (largeChores v l (P₀.bundle i)).card) ∧
          (∀ i : Fin n, r ≤ i.val →
            (∃ z : Fin n, i < z ∧ 0 < (largeChores v l (P.bundle z)).card) →
            (largeChores v l (P.bundle i)).card = (largeChores v l (P₀.bundle i)).card ∧
            (smallChores v s (P.bundle i)).card ≤ (smallChores v s (P₀.bundle i)).card) := by
      intro r
      induction r with
      | zero =>
          intro _
          exact ⟨P₀, hFFD, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
            fun i _ ↦ ffdAlloc_cost_le hv.isPositiveCost.nonneg hτ.le i,
            fun _ _ ↦ le_rfl, fun _ _ _ ↦ ⟨rfl, le_rfl⟩⟩
      | succ r ih =>
          intro hr
          obtain ⟨P, hP, hpref, hcost, hleL, hinv⟩ := ih (Nat.le_of_succ_le hr)
          set k : Fin n := ⟨r, hr⟩
          have hpref_k : ∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i) :=
            fun i hi ↦ hpref i hi
          have hlex_k := lexLe_of_isFirstFitValid_of_prefix_lexEq hbv.isPositiveCost hτ.le
            hQ hpref_k (hcost k le_rfl)
          rcases (lexLe_bivalued_iff hbv hsl).mp hlex_k with hLtL | ⟨hEqL, hLeS⟩
          · -- Case |L(P_k)| < |L(Q_k)|: swap S(P_k) with last large chore cl in P_z (z > k)
            obtain ⟨r₀, hr₀, hne_r₀⟩ :=
              exists_later_chore_of_count_lt hbv.isPositiveCost hP hpref_k hLtL
            set cand : Finset (Fin n) :=
              Finset.univ.filter fun i : Fin n ↦ k < i ∧ 0 < (largeChores v l (P.bundle i)).card
            have hcand_ne : cand.Nonempty :=
              ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀, Finset.card_pos.mpr hne_r₀⟩⟩
            set z := cand.max' hcand_ne
            have hz_mem := Finset.mem_filter.mp (Finset.max'_mem cand hcand_ne)
            have hkz : k < z := hz_mem.2.1
            have hz_pos : 0 < (largeChores v l (P.bundle z)).card := hz_mem.2.2
            have hz_max : ∀ i : Fin n, z < i → (largeChores v l (P.bundle i)).card = 0 := by
              intro i hzi
              by_contra hne0
              have hi_in : i ∈ cand :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, hkz.trans hzi, Nat.pos_of_ne_zero hne0⟩
              exact not_le_of_gt hzi (Finset.le_max' cand i hi_in)
            -- Claim (2): P_k still has same |L| and ≤ |S| as P₀_k, and v(S(P_k)) < l!
            obtain ⟨hLk_eq, hSk_le⟩ := hinv k le_rfl ⟨z, hkz, hz_pos⟩
            have hLz_P0 : 0 < (largeChores v l (P₀.bundle z)).card :=
              lt_of_lt_of_le hz_pos (hleL z (le_of_lt hkz))
            obtain ⟨c₀, hc₀L⟩ := Finset.card_pos.mp hLz_P0
            have hc₀_z : c₀ ∈ P₀.bundle z := (mem_largeChores.mp hc₀L).1
            have hvc₀ : v c₀ = l := (mem_largeChores.mp hc₀L).2
            have hc₀_rem : c₀ ∈ ffdRem v τ k.val := by
              rw [← remainingBefore_ffdAlloc hv.isPositiveCost.nonneg hτ.le k, mem_remainingBefore]
              intro j hjk hcj
              exact (ne_of_lt (hjk.trans hkz)) (P₀.eq_of_mem_bundle hcj hc₀_z)
            have hP0_k_eq : ffdBundle v τ (ffdRem v τ k.val) = P₀.bundle k :=
              (ffdAlloc_bundle_eq_ffdBundle hv.isPositiveCost.nonneg hτ.le k).symm
            have hc₀_not_k : c₀ ∉ ffdBundle v τ (ffdRem v τ k.val) := by
              rw [hP0_k_eq]
              intro hck
              exact (ne_of_lt hkz) (P₀.eq_of_mem_bundle hck hc₀_z)
            have hrej := ffdBundle_reject_gt hv.isPositiveCost.nonneg hτ.le hc₀_rem hc₀_not_k
            have hfilt_eq : (P₀.bundle k).filter (fun d ↦ v c₀ ≤ v d) =
                largeChores v l (P₀.bundle k) := by
              ext d
              simp only [Finset.mem_filter, mem_largeChores, hvc₀]
              constructor
              · rintro ⟨hd, hle⟩
                rcases hbv.mem d with hs | hl
                · linarith
                · exact ⟨hd, hl⟩
              · rintro ⟨hd, hl⟩; exact ⟨hd, hl.ge⟩
            rw [hP0_k_eq, hfilt_eq, hvc₀, bundleCost_largeChores] at hrej
            have hP0_cost := ffdAlloc_cost_le hv.isPositiveCost.nonneg hτ.le k
            rw [bundleCost_bivalued hbv hsl] at hP0_cost
            have hSk_cost_lt : bundleCost v (smallChores v s (P.bundle k)) < l := by
              rw [bundleCost_smallChores]
              have hSk_real : ((smallChores v s (P.bundle k)).card : ℝ) ≤
                  ((smallChores v s (P₀.bundle k)).card : ℝ) := by exact_mod_cast hSk_le
              nlinarith [hbv.s_pos]
            -- Swap S(P_k) with one large chore cl ∈ P_z
            obtain ⟨cl, hclL⟩ := Finset.card_pos.mp hz_pos
            have hcl_z : cl ∈ P.bundle z := (mem_largeChores.mp hclL).1
            have hvcl : v cl = l := (mem_largeChores.mp hclL).2
            have hcl_not_k : cl ∉ P.bundle k := fun hck ↦
              (ne_of_lt hkz) (P.eq_of_mem_bundle hck hcl_z)
            set P₁ := swap P (ne_of_lt hkz) (smallChores v s (P.bundle k)) {cl}
              (smallChores_subset v s _) (Finset.singleton_subset_iff.mpr hcl_z)
            have hP₁_other : ∀ i : Fin n, i ≠ k → i ≠ z → P₁.bundle i = P.bundle i :=
              fun i hik hiz ↦ swap_bundle_other P (ne_of_lt hkz) _ _ _ _ hik hiz
            have hP₁_k_L : (largeChores v l (P₁.bundle k)).card =
                (largeChores v l (P.bundle k)).card + 1 := by
              rw [swap_bundle_left]
              have hEq : largeChores v l ((P.bundle k \ smallChores v s (P.bundle k)) ∪ {cl}) =
                  insert cl (largeChores v l (P.bundle k)) := by
                ext x
                simp only [mem_largeChores, Finset.mem_union, Finset.mem_sdiff, mem_smallChores,
                  Finset.mem_singleton, Finset.mem_insert]
                constructor
                · rintro ⟨⟨hx, _⟩ | rfl, hxl⟩
                  · exact Or.inr ⟨hx, hxl⟩
                  · exact Or.inl rfl
                · rintro (rfl | ⟨hx, hxl⟩)
                  · exact ⟨Or.inr rfl, hvcl⟩
                  · exact ⟨Or.inl ⟨hx, fun h ↦ by linarith [h.2]⟩, hxl⟩
              rw [hEq, Finset.card_insert_of_notMem
                (fun h ↦ hcl_not_k (largeChores_subset v l _ h))]
            have hP₁_k_S : (smallChores v s (P₁.bundle k)).card = 0 := by
              rw [swap_bundle_left, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro x hx
              obtain ⟨hx_u, hxs⟩ := mem_smallChores.mp hx
              rcases Finset.mem_union.mp hx_u with hx_sd | hx_cl
              · obtain ⟨hxk, hxnot⟩ := Finset.mem_sdiff.mp hx_sd
                exact hxnot (mem_smallChores.mpr ⟨hxk, hxs⟩)
              · rw [Finset.mem_singleton.mp hx_cl] at hxs
                linarith
            have hP₁_z_L : (largeChores v l (P₁.bundle z)).card + 1 =
                (largeChores v l (P.bundle z)).card := by
              rw [swap_bundle_right]
              have hEq : largeChores v l ((P.bundle z \ {cl}) ∪ smallChores v s (P.bundle k)) =
                  (largeChores v l (P.bundle z)).erase cl := by
                ext x
                simp only [mem_largeChores, Finset.mem_union, Finset.mem_sdiff,
                  Finset.mem_singleton, mem_smallChores, Finset.mem_erase]
                constructor
                · rintro ⟨⟨hxz, hne⟩ | ⟨_, hxs⟩, hxl⟩
                  · exact ⟨hne, hxz, hxl⟩
                  · linarith
                · rintro ⟨hne, hxz, hxl⟩
                  exact ⟨Or.inl ⟨hxz, hne⟩, hxl⟩
              rw [hEq, Finset.card_erase_add_one hclL]
            have hP₁_cost : ∀ i : Fin n, k < i → bundleCost v (P₁.bundle i) ≤ τ := by
              intro i hi
              by_cases hiz : i = z
              · subst hiz
                rw [bundleCost_swap_right, bundleCost_singleton, hvcl]
                linarith [hcost z (le_of_lt hi)]
              · rw [hP₁_other i (ne_of_gt hi) hiz]
                exact hcost i (le_of_lt hi)
            have hP₁_pref : ∀ i : Fin n, i < k → lexEq v (P₁.bundle i) (Q.bundle i) := by
              intro i hi
              rw [hP₁_other i (ne_of_lt hi) (ne_of_lt (hi.trans hkz))]
              exact hpref_k i hi
            have hP₁_leL : ∀ i : Fin n, k < i →
                (largeChores v l (P₁.bundle i)).card ≤ (largeChores v l (P₀.bundle i)).card := by
              intro i hi
              by_cases hiz : i = z
              · subst hiz; have := hleL z (le_of_lt hi); omega
              · rw [hP₁_other i (ne_of_gt hi) hiz]; exact hleL i (le_of_lt hi)
            have hP₁_inv : ∀ i : Fin n, k < i →
                (∃ w : Fin n, i < w ∧ 0 < (largeChores v l (P₁.bundle w)).card) →
                (largeChores v l (P₁.bundle i)).card = (largeChores v l (P₀.bundle i)).card ∧
                (smallChores v s (P₁.bundle i)).card ≤ (smallChores v s (P₀.bundle i)).card := by
              intro i hi ⟨w, hiw, hw_pos⟩
              have hw_le_z : w ≤ z := by
                by_contra hgt
                have hzw : z < w := lt_of_not_ge hgt
                rw [hP₁_other w (ne_of_gt (hi.trans hiw)) (ne_of_gt hzw), hz_max w hzw] at hw_pos
                omega
              have hiz : i ≠ z := ne_of_lt (lt_of_lt_of_le hiw hw_le_z)
              rw [hP₁_other i (ne_of_gt hi) hiz]
              have hw_pos_P : 0 < (largeChores v l (P.bundle w)).card := by
                by_cases hwz : w = z
                · subst hwz; exact hz_pos
                · rwa [hP₁_other w (ne_of_gt (hi.trans hiw)) hwz] at hw_pos
              exact hinv i (le_of_lt hi) ⟨w, hiw, hw_pos_P⟩
            -- Now move remaining large chores from last bundles, then remaining small chores
            set tL := (largeChores v l (Q.bundle k)).card - (largeChores v l (P₁.bundle k)).card
            obtain ⟨P₂, hP₂, hsame₂, hL₂, hS₂, hmon₂, hleL₂, hinv₂⟩ :=
              move_large_from_last hbv hsl tL P₁ (swap_isComplete _ _ _ _ _ hP) hP₁_pref
                (by omega) hP₁_leL hP₁_inv
            have hP₂_pref : ∀ i : Fin n, i < k → lexEq v (P₂.bundle i) (Q.bundle i) := by
              intro i hi; rw [hsame₂ i hi]; exact hP₁_pref i hi
            set tS := (smallChores v s (Q.bundle k)).card
            obtain ⟨P₃, hP₃, hsame₃, hL₃, hS₃, hmon₃, hleL₃, hinv₃⟩ :=
              move_small_from_later hbv hsl tS P₂ hP₂ hP₂_pref
                (by rw [hS₂, hP₁_k_S]; omega) hleL₂ hinv₂
            refine ⟨P₃, hP₃, ?_, ?_, ?_, ?_⟩
            · intro i hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
              · have hik : i < k := hlt
                rw [hsame₃ i hik]
                exact hP₂_pref i hik
              · have hik : i = k := Fin.ext heq
                subst hik
                exact (lexEq_bivalued_iff hbv hsl).mpr ⟨hL₃.trans hL₂, hS₃⟩
            · intro i hi
              have hki : k < i := hi
              exact (hmon₃ i hki).trans ((hmon₂ i hki).trans (hP₁_cost i hki))
            · intro i hi
              exact hleL₃ i hi
            · intro i hi hex
              exact hinv₃ i hi hex
          · -- Case |L(P_k)| = |L(Q_k)| and |S(P_k)| ≤ |S(Q_k)|: move ΔS small chores from > k
            set tS := (smallChores v s (Q.bundle k)).card - (smallChores v s (P.bundle k)).card
            obtain ⟨P', hP', hsame', hL', hS', hmon', hleL', hinv'⟩ :=
              move_small_from_later hbv hsl tS P hP hpref_k (by omega)
                (fun i hi ↦ hleL i (le_of_lt hi)) (fun i hi hex ↦ hinv i (le_of_lt hi) hex)
            refine ⟨P', hP', ?_, ?_, ?_, ?_⟩
            · intro i hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
              · have hik : i < k := hlt
                rw [hsame' i hik]
                exact hpref_k i hik
              · have hik : i = k := Fin.ext heq
                subst hik
                exact (lexEq_bivalued_iff hbv hsl).mpr ⟨hL'.trans hEqL, hS'⟩
            · intro i hi
              have hki : k < i := hi
              exact (hmon' i hki).trans (hcost i (le_of_lt hki))
            · intro i hi
              exact hleL' i hi
            · intro i hi hex
              exact hinv' i hi hex
    obtain ⟨P, hP, hlex_all, _, _, _⟩ := hloop n le_rfl
    have hcard_eq : ∀ i : Fin n, (Q.bundle i).card = (P.bundle i).card := fun i ↦
      (lexEq_card hbv.isPositiveCost (hlex_all i i.isLt)).symm
    have hcard_Q : (Finset.univ.biUnion Q.bundle).card = m := by
      rw [Finset.card_biUnion (fun x _ y _ hxy ↦ Q.pairwiseDisjoint hxy)]
      have hcard_P : (Finset.univ.biUnion P.bundle).card = m := by
        change P.allocatedGoods.card = m
        rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp hP,
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_biUnion (fun x _ y _ hxy ↦ P.pairwiseDisjoint hxy)] at hcard_P
      calc ∑ i : Fin n, (Q.bundle i).card
          = ∑ i : Fin n, (P.bundle i).card := Finset.sum_congr rfl fun i _ ↦ hcard_eq i
        _ = m := hcard_P
    rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
    exact Finset.eq_univ_of_card _ (by simpa [BundleAllocation.allocatedGoods] using hcard_Q)

/-! ### Unified Reduction Lemma and Corollaries (`main.tex:424-449`) -/

/-- **Lemma `lem:reduction` (Reduction Lemma)** (`main.tex:424-430`):
For any threshold `τ > 0` and any cost function `v` that is either factored or bivalued, if
`FFD(M, v, τ)` allocates all chores into `n` bins and `(M, Q, v, τ)` is First Fit Valid, then
`Q` contains all chores. -/
theorem reduction_lemma {n m : ℕ} {v : Fin m → ℝ} (hv : IsFactored v ∨ IsBivalued v)
    {τ : ℝ} (hτ : 0 < τ)
    (hpos : ∀ c : Fin m, 0 ≤ v c := by
      rcases hv with h | h
      · exact h.isPositiveCost.nonneg
      · exact h.isPositiveCost.nonneg)
    (hFFD : (ffdAlloc n hpos hτ.le).IsComplete)
    {Q : BundleAllocation n m} (hQ : IsFirstFitValid Q v τ) :
    Q.IsComplete := by
  rcases hv with hfac | hbv
  · exact factored_reduction_lemma hfac hτ hFFD hQ
  · exact bivalued_reduction_lemma hbv hτ hFFD hQ

/-- **Corollary `cor:hffd`** (`main.tex:435-439`):
For an IDO instance where every agent's cost function is factored or bivalued, if for every agent
`i` the single-agent `FFD(M, v_i, τ i)` allocates all chores into `n` bins (`τ i > 0`), then HFFD
with threshold vector `τ` allocates all chores and gives every agent cost at most `τ i`. -/
theorem hffd_reduction_cor {n m : ℕ} (hn : 0 < n) (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (hclass : ∀ i : Fin n, IsFactored (W.weight i) ∨ IsBivalued (W.weight i))
    (hIDO : IsIDO W) (hτ_pos : ∀ i : Fin n, 0 < τ i)
    (hFFD : ∀ i : Fin n, (ffdAlloc n (W.weight_nonneg i) (hτ_pos i).le).IsComplete) :
    let hτ : ∀ i, 0 ≤ τ i := fun i ↦ (hτ_pos i).le
    (hffdAgentAlloc W τ hn hIDO hτ).IsComplete ∧
    ∀ i : Fin n, bundleCost (W.weight i) ((hffdAgentAlloc W τ hn hIDO hτ).bundle i) ≤ τ i := by
  intro hτ
  refine ⟨?_, fun i ↦ hffdAgentAlloc_cost_le W τ hn hIDO hτ i⟩
  rw [hffdAgentAlloc_isComplete_iff]
  have hpos : IsPositiveProfile W := isPositiveProfile_iff.mpr fun i ↦ by
    rcases hclass i with h | h
    · exact h.isPositiveCost
    · exact h.isPositiveCost
  set ω := hffdLastAgent W τ hn
  have hFFV := hffd_firstFitValid W τ hn hpos hIDO hτ (hτ ω) le_rfl
  exact reduction_lemma (hclass ω) (hτ_pos ω) (W.weight_nonneg ω) (hFFD ω) hFFV

/-- **Corollary `cor:monotonicity`** (`main.tex:445-449`):
For a factored or bivalued cost function `v`, FFD is monotone in the threshold: if `FFD(M, v, τ)`
allocates all chores into `n` bins (`0 < τ`) and `τ ≤ β`, then `FFD(M, v, β)` allocates all
chores into `n` bins. -/
theorem ffd_monotone_cor {n m : ℕ} {v : Fin m → ℝ} (hv : IsFactored v ∨ IsBivalued v)
    {τ β : ℝ} (hτ : 0 < τ) (hle : τ ≤ β)
    (hpos : ∀ c : Fin m, 0 ≤ v c := by
      rcases hv with h | h
      · exact h.isPositiveCost.nonneg
      · exact h.isPositiveCost.nonneg)
    (hFFD : (ffdAlloc n hpos hτ.le).IsComplete) :
    (ffdAlloc n hpos (hτ.le.trans hle)).IsComplete := by
  have hvpos : IsPositiveCost v := by
    rcases hv with h | h
    · exact h.isPositiveCost
    · exact h.isPositiveCost
  have hFFV : IsFirstFitValid (ffdAlloc n hpos (hτ.le.trans hle)) v τ :=
    ffdAlloc_firstFitValid hvpos hτ.le hle
  exact reduction_lemma hv hτ hpos hFFD hFFV

/-! ### Tight `15/13` Lower Bound Example (`exm:15/13`, `main.tex:647-656`) -/

/-- Cost function of Example `exm:15/13` (`main.tex:647-656`): `m = 12` chores, with `3` large
chores of cost `4` (indices `0, 1, 2`) and `9` small chores of cost `3` (indices `3..11`). -/
def exm15_13Cost (c : Fin 12) : ℝ :=
  if c.val < 3 then 4 else 3

theorem exm15_13Cost_bivalued : IsBivaluedWith exm15_13Cost 3 4 := by
  rw [isBivaluedWith_iff]
  refine ⟨by norm_num, by norm_num, fun c ↦ ?_⟩
  unfold exm15_13Cost
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem exm15_13Cost_antitone : Antitone exm15_13Cost := by
  intro a b hab
  unfold exm15_13Cost
  split_ifs with hb ha ha
  · exact le_rfl
  · have : a.val ≤ b.val := hab
    omega
  · norm_num
  · exact le_rfl

/-- **Example `exm:15/13`** (`main.tex:647-656`):
With `n = 3` agents having identical bivalued costs `(l = 4, s = 3)` on `3` large and `9` small
chores:
1. `mms 3 _ exm15_13Cost = 13` (3 bundles of `{4, 3, 3, 3}` each).
2. For every threshold `τ` with `0 ≤ τ < 15`, `FFD` with `3` bins fails to allocate all chores.
3. Consequently, HFFD with identical valuation profile `exm15_13Cost` and any threshold `τ < 15`
   also fails to allocate all chores (showing `15/13` is tight for both FFD and HFFD). -/
theorem bivalued_lower_bound_15_13 :
    mms 3 (by decide : 0 < 3) exm15_13Cost = 13 ∧
    (∀ τ : ℝ, (hτ : 0 ≤ τ) → τ < 15 →
      ¬ (ffdAlloc 3 exm15_13Cost_bivalued.isPositiveCost.nonneg hτ).IsComplete) ∧
    (let W : AdditiveValuation 3 12 ℝ :=
       ⟨fun _ ↦ exm15_13Cost, fun _ ↦ exm15_13Cost_bivalued.isPositiveCost.nonneg⟩
     let hIDO : IsIDO W := isIDO_iff.mpr fun _ ↦ exm15_13Cost_antitone
     ∀ τ : ℝ, (hτ : 0 ≤ τ) → τ < 15 →
       ¬ (hffdAgentAlloc W (fun _ ↦ τ) (by decide) hIDO (fun _ ↦ hτ)).IsComplete) := by
  classical
  have hv_nonneg : ∀ c, 0 ≤ exm15_13Cost c := exm15_13Cost_bivalued.isPositiveCost.nonneg
  set L0 : Finset (Fin 12) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
  have htot_L : (largeChores exm15_13Cost 4 Finset.univ).card = 3 := by
    have hEq : largeChores exm15_13Cost 4 Finset.univ = L0 := by
      ext c
      simp only [mem_largeChores, Finset.mem_univ, true_and, L0, Finset.mem_insert,
        Finset.mem_singleton, exm15_13Cost]
      split_ifs with hc
      · constructor
        · intro _; fin_cases c <;> simp at hc ⊢
        · intro _; rfl
      · constructor
        · intro h; norm_num at h
        · rintro (rfl | rfl | rfl) <;> simp at hc
    rw [hEq]
    decide
  have htot_S : (smallChores exm15_13Cost 3 Finset.univ).card = 9 := by
    have h12 := card_eq_large_add_small exm15_13Cost_bivalued (by norm_num : (3 : ℝ) < 4)
      Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin, htot_L] at h12
    omega
  have htot : bundleCost exm15_13Cost Finset.univ = 39 := by
    rw [bundleCost_bivalued exm15_13Cost_bivalued (by norm_num : (3 : ℝ) < 4), htot_L, htot_S]
    norm_num
  -- Step 1: mms 3 _ exm15_13Cost = 13
  have hmms : mms 3 (by decide : 0 < 3) exm15_13Cost = 13 := by
    apply le_antisymm
    · rw [mms_le_iff]
      let Popt : BundleAllocation 3 12 :=
        { bundle j := Finset.univ.filter fun c : Fin 12 ↦ c.val % 3 = j.val
          pairwiseDisjoint x y hxy := by
            refine Finset.disjoint_left.mpr fun c hcx hcy ↦ hxy (Fin.ext ?_)
            exact (Finset.mem_filter.mp hcx).2.symm.trans (Finset.mem_filter.mp hcy).2 }
      have hPopt_comp : Popt.IsComplete := fun c ↦
        ⟨⟨c.val % 3, Nat.mod_lt _ (by decide)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
      refine ⟨Popt, hPopt_comp, fun j ↦ ?_⟩
      have hEqL : largeChores exm15_13Cost 4 (Popt.bundle j) = {⟨j.val, by omega⟩} := by
        ext c
        simp only [Popt, mem_largeChores, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, exm15_13Cost]
        constructor
        · rintro ⟨hmod, hvc⟩
          have hc3 : c.val < 3 := by
            by_contra hge
            simp only [hge, ↓reduceIte] at hvc
            norm_num at hvc
          rw [Nat.mod_eq_of_lt hc3] at hmod
          exact Fin.ext hmod
        · rintro rfl
          have hj3 : j.val < 3 := j.isLt
          refine ⟨Nat.mod_eq_of_lt hj3, ?_⟩
          simp [hj3]
      have hEqS : smallChores exm15_13Cost 3 (Popt.bundle j) =
          {⟨j.val + 3, by omega⟩, ⟨j.val + 6, by omega⟩, ⟨j.val + 9, by omega⟩} := by
        ext c
        simp only [Popt, mem_smallChores, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, exm15_13Cost]
        constructor
        · rintro ⟨hmod, hvc⟩
          have hc3 : ¬ c.val < 3 := by
            intro hlt
            simp only [hlt, ↓reduceIte] at hvc
            norm_num at hvc
          have hlt12 : c.val < 12 := c.isLt
          have : c.val = j.val + 3 ∨ c.val = j.val + 6 ∨ c.val = j.val + 9 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        · rintro (rfl | rfl | rfl)
          · refine ⟨by dsimp; omega, ?_⟩
            simp [show ¬ j.val + 3 < 3 by omega]
          · refine ⟨by dsimp; omega, ?_⟩
            simp [show ¬ j.val + 6 < 3 by omega]
          · refine ⟨by dsimp; omega, ?_⟩
            simp [show ¬ j.val + 9 < 3 by omega]
      have hcard_L : (largeChores exm15_13Cost 4 (Popt.bundle j)).card = 1 := by
        rw [hEqL, Finset.card_singleton]
      have hcard_S : (smallChores exm15_13Cost 3 (Popt.bundle j)).card = 3 := by
        rw [hEqS]
        have h1 : (⟨j.val + 3, by omega⟩ : Fin 12) ≠ ⟨j.val + 6, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨j.val + 3, by omega⟩ : Fin 12) ≠ ⟨j.val + 9, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h3 : (⟨j.val + 6, by omega⟩ : Fin 12) ≠ ⟨j.val + 9, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [Finset.card_insert_of_notMem, h1, h2, h3]
      rw [bundleCost_bivalued exm15_13Cost_bivalued (by norm_num : (3 : ℝ) < 4), hcard_L, hcard_S]
      norm_num
    · have hle := totalCost_le_mul_mms (by decide : 0 < 3) exm15_13Cost
      rw [htot] at hle
      norm_num at hle ⊢
      linarith
  have hno_ffv : ∀ (A : BundleAllocation 3 12) (τ : ℝ),
      0 ≤ τ → τ < 15 →
      IsFirstFitValid A exm15_13Cost τ →
      (∀ j : Fin 3, bundleCost exm15_13Cost (A.bundle j) ≤ τ) →
      ¬ A.IsComplete := by
    intro A τ hτ hlt15 hFFV hcost hcomp
    by_cases h13 : τ < 13
    · have hmms_le : mms 3 (by decide : 0 < 3) exm15_13Cost ≤ τ :=
        (mms_le_iff (by decide : 0 < 3) exm15_13Cost τ).mpr ⟨A, hcomp, hcost⟩
      linarith
    · have hge13 : 13 ≤ τ := le_of_not_gt h13
      have hL0_sub : L0 ⊆ remainingBefore A ⟨0, by decide⟩ := by
        intro c _
        rw [mem_remainingBefore]
        intro j hj
        exact (Nat.not_lt_zero j.val hj).elim
      have hL0_large : (largeChores exm15_13Cost 4 L0).card = 3 := by
        have hEq : largeChores exm15_13Cost 4 L0 = L0 := by
          ext c
          simp only [mem_largeChores, and_iff_left_iff_imp, L0, Finset.mem_insert,
            Finset.mem_singleton, exm15_13Cost]
          rintro (rfl | rfl | rfl) <;> norm_num
        rw [hEq]
        decide
      have hL0_small : (smallChores exm15_13Cost 3 L0).card = 0 := by
        have h3 := card_eq_large_add_small exm15_13Cost_bivalued (by norm_num : (3 : ℝ) < 4) L0
        have hcard3 : L0.card = 3 := by decide
        omega
      have hL0_cost : bundleCost exm15_13Cost L0 = 12 := by
        rw [bundleCost_bivalued exm15_13Cost_bivalued (by norm_num : (3 : ℝ) < 4),
          hL0_large, hL0_small]
        norm_num
      have hlex0 := (isFirstFitValid_iff exm15_13Cost_bivalued.isPositiveCost hτ).mp hFFV
        ⟨0, by decide⟩ L0 hL0_sub (by linarith)
      have hA0_L_ge : 3 ≤ (largeChores exm15_13Cost 4 (A.bundle ⟨0, by decide⟩)).card := by
        rcases (lexLe_bivalued_iff exm15_13Cost_bivalued (by norm_num : (3 : ℝ) < 4)).mp hlex0 with
          hlt | ⟨heq, _⟩
        · omega
        · omega
      have hA0_L_le : (largeChores exm15_13Cost 4 (A.bundle ⟨0, by decide⟩)).card ≤ 3 :=
        calc (largeChores exm15_13Cost 4 (A.bundle ⟨0, by decide⟩)).card
            ≤ (largeChores exm15_13Cost 4 Finset.univ).card :=
              Finset.card_le_card fun c hc ↦
                mem_largeChores.mpr ⟨Finset.mem_univ c, (mem_largeChores.mp hc).2⟩
          _ = 3 := htot_L
      have hA0_L : (largeChores exm15_13Cost 4 (A.bundle ⟨0, by decide⟩)).card = 3 :=
        le_antisymm hA0_L_le hA0_L_ge
      have hA0_S : (smallChores exm15_13Cost 3 (A.bundle (0 : Fin 3))).card = 0 := by
        have hc0 := hcost (0 : Fin 3)
        rw [bundleCost_bivalued exm15_13Cost_bivalued (by norm_num : (3 : ℝ) < 4)] at hc0
        have hA0_L0 : (largeChores exm15_13Cost 4 (A.bundle (0 : Fin 3))).card = 3 := hA0_L
        rw [hA0_L0] at hc0
        by_contra hne0
        have hge1 :
            (1 : ℝ) ≤ ((smallChores exm15_13Cost 3 (A.bundle (0 : Fin 3))).card : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hne0
        norm_num at hc0
        linarith
      have hS_le4 : ∀ j : Fin 3, j ≠ (0 : Fin 3) →
          (smallChores exm15_13Cost 3 (A.bundle j)).card ≤ 4 := by
        intro j _
        have hcj := hcost j
        rw [bundleCost_bivalued exm15_13Cost_bivalued (by norm_num : (3 : ℝ) < 4)] at hcj
        by_contra hgt4
        have hge5 : (5 : ℝ) ≤ ((smallChores exm15_13Cost 3 (A.bundle j)).card : ℝ) := by
          exact_mod_cast (by omega : 5 ≤ (smallChores exm15_13Cost 3 (A.bundle j)).card)
        have hL_nn : (0 : ℝ) ≤ ((largeChores exm15_13Cost 4 (A.bundle j)).card : ℝ) :=
          Nat.cast_nonneg _
        linarith
      have hsum_S : (smallChores exm15_13Cost 3 Finset.univ).card =
          ∑ j : Fin 3, (smallChores exm15_13Cost 3 (A.bundle j)).card := by
        have hEq : smallChores exm15_13Cost 3 Finset.univ =
            Finset.univ.biUnion fun j : Fin 3 ↦ smallChores exm15_13Cost 3 (A.bundle j) := by
          ext c
          simp only [mem_smallChores, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro hcs
            obtain ⟨j, hj⟩ := hcomp c
            exact ⟨j, hj, hcs⟩
          · rintro ⟨_, _, hcs⟩; exact hcs
        rw [hEq, Finset.card_biUnion]
        intro x _ y _ hxy
        exact (A.pairwiseDisjoint hxy).mono (smallChores_subset _ _ _) (smallChores_subset _ _ _)
      rw [Fin.sum_univ_three] at hsum_S
      have h1 := hS_le4 (1 : Fin 3) (by decide)
      have h2 := hS_le4 (2 : Fin 3) (by decide)
      omega
  refine ⟨hmms, ?_, ?_⟩
  · intro τ hτ hlt15
    exact hno_ffv (ffdAlloc 3 hv_nonneg hτ) τ hτ hlt15
      (ffdAlloc_firstFitValid exm15_13Cost_bivalued.isPositiveCost hτ le_rfl)
      (fun j ↦ ffdAlloc_cost_le hv_nonneg hτ j)
  · intro W hIDO τ hτ hlt15 hcomp
    rw [hffdAgentAlloc_isComplete_iff] at hcomp
    have hposW : IsPositiveProfile W := isPositiveProfile_iff.mpr fun _ ↦
      exm15_13Cost_bivalued.isPositiveCost
    have hFFV := hffd_firstFitValid W (fun _ ↦ τ) (by decide) hposW hIDO (fun _ ↦ hτ) hτ le_rfl
    have hcost : ∀ j : Fin 3,
        bundleCost exm15_13Cost
          ((hffdBundleAlloc W (fun _ ↦ τ) (by decide) hIDO (fun _ ↦ hτ)).bundle j) ≤ τ :=
      fun j ↦ hffd_agent_cost_le W (fun _ ↦ τ) (by decide) hIDO (fun _ ↦ hτ) j
    exact hno_ffv _ τ hτ hlt15 hFFV hcost hcomp

end Papers.arxiv_2411_04391
