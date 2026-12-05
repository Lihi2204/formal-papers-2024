module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Bodart, "A virtually nilpotent
   group whose Green series is not D-finite", arXiv:2409.13395,
   https://arxiv.org/abs/2409.13395v1, DOI: https://doi.org/10.1142/S0218196726500074. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13395.PathModel
public import Papers.arxiv_2409_13395.SegmentSeries

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Weighted Bartholdi–Grigorchuk Reduction for `{x, x⁻¹} + d • {t}`

This module establishes the general analytic-combinatorial reduction for the Green series of a
group `G` with weighted generating multiset `S = {x, x⁻¹} + d • {t}` in Section 3.2 of Corentin
Bodart, *A virtually nilpotent group whose Green series is not D-finite* (`arXiv:2409.13395`):

1. **Reduced skeletons and weighted Bartholdi–Grigorchuk identity**: decomposes words over
   `{x, x⁻¹} + d • {t}` into `x`-blocks separated by `m` occurrences of `t`, identifies the
   `x`-reduced closed walks (no adjacent `x x⁻¹` or `x⁻¹ x`) with `reducedWalkCount x t d m n`,
   and proves that for every `N : ℕ`,
   `[X^N] (Γ_S(subX) * invOneAddXSq) = ∑_{m ≤ N} [X^N] (R_m(X) * invOneSubXSq^{m + 1})`.
   Clearing denominators by `(1 - X²)⁷` separates the `m ∈ {0, 2, 4, 6}` terms from a tail
   divisible by `d⁸` (hence by `2²⁴` when `d = 8`).
2. **Specialization to `VirtHeisenberg` and Section 3.2 discrepancy witness**: proves
   `altEval_virtHeisenberg_eq_altWordEval`, `reducedWalkSeries_bodart_odd_eq_zero`, and the
   exact degree-`4` coefficient computation `4289 ≠ 4417` witnessing that
   `R(X) / (1 - X²) ≠ Γ_S(X / (1 + X²)) / (1 + X²)` without the per-block `(1 - X²)⁻ᵐ` factors.

## Main declarations

* `Papers.arxiv_2409_13395.stepGen`, `Papers.arxiv_2409_13395.boolWordSum`,
  `Papers.arxiv_2409_13395.altEval`,
  `Papers.arxiv_2409_13395.xNonCancelling`, `Papers.arxiv_2409_13395.IsXReduced`,
  `Papers.arxiv_2409_13395.reducedSkeletons`, `Papers.arxiv_2409_13395.reducedWalkCount`,
  `Papers.arxiv_2409_13395.reducedWalkSeries`, `Papers.arxiv_2409_13395.totalReducedSeries`,
  `Papers.arxiv_2409_13395.card_xReduced_closedWalks_eq`,
  `Papers.arxiv_2409_13395.coeff_greenSeries_subst_subX_mul_invOneAddXSq`,
  `Papers.arxiv_2409_13395.reducedWalkSeries_eq_zero_of_odd`,
  `Papers.arxiv_2409_13395.coeff_one_sub_X_sq_pow_seven_mul_F`,
  `Papers.arxiv_2409_13395.pow_dvd_coeff_reducedWalkSeries_mul`,
  `Papers.arxiv_2409_13395.pow_eight_dvd_tail_sum`,
  `Papers.arxiv_2409_13395.two_pow_twentyFour_dvd_tail_sum`.
* `Papers.arxiv_2409_13395.altEval_virtHeisenberg_eq_altWordEval`,
  `Papers.arxiv_2409_13395.reducedWalkSeries_bodart_odd_eq_zero`,
  `Papers.arxiv_2409_13395.coeff_four_totalReducedSeries_mul_invOneSubXSq`,
  `Papers.arxiv_2409_13395.coeff_four_greenSeries_bodart_subst_subX_mul_invOneAddXSq`,
  `Papers.arxiv_2409_13395.not_totalReducedSeries_mul_invOneSubXSq_eq_subst_subX`.

## Source correspondence

* `Source_files/sec3_proof.tex` (`\label{sec:main_proof}`):
  * Section 3.2 (reduction to paths without backtracking):
    `Papers.arxiv_2409_13395.card_xReduced_closedWalks_eq`,
    `Papers.arxiv_2409_13395.coeff_greenSeries_subst_subX_mul_invOneAddXSq`,
    `Papers.arxiv_2409_13395.coeff_one_sub_X_sq_pow_seven_mul_F`.
  * Section 3.3 (`8⁸` tail divisibility for `m ≥ 8`):
    `Papers.arxiv_2409_13395.pow_eight_dvd_tail_sum`,
    `Papers.arxiv_2409_13395.two_pow_twentyFour_dvd_tail_sum`.

## Formalization notes

* In Section 3.2 of `sec3_proof.tex` (line 38), the displayed identity
  `R(z) / (1 - z²) = Γ(z / (1 + z²)) / (1 + z²)` assigns a single factor `(1 - z²)⁻¹` to all
  reduced words regardless of the number `m` of `t`-letters. Because each of the `m + 1` maximal
  `x`-segments independently contributes a factor `(1 + z²)(1 - z²)⁻¹` upon substituting
  `z / (1 + z²)` while each `t`-letter contributes `(1 + z²)⁻¹`, the exact identity is
  `Γ(z / (1 + z²)) / (1 + z²) = ∑_{m ≥ 0} R_m(z) / (1 - z²)^{m + 1}` (formalized in
  `Papers.arxiv_2409_13395.coeff_greenSeries_subst_subX_mul_invOneAddXSq`). At degree `4` on
  `bodartMultiset`
  (`d = 8`), `[X⁴](R(X) * invOneSubXSq) = 4289 ≠ 4417 = [X⁴](Γ_S(subX) * invOneAddXSq)`
  (`not_totalReducedSeries_mul_invOneSubXSq_eq_subst_subX`). Clearing denominators by `(1 - z²)⁷`
  preserves `R_6(z)` with unit coefficient and multiplies `R_0, R_2, R_4` by polynomials in `z²`
  while leaving an `m ≥ 8` tail divisible by `8⁸ = 2²⁴`
  (`coeff_one_sub_X_sq_pow_seven_mul_F`, `two_pow_twentyFour_dvd_tail_sum`).
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2409_13395

/-! ### Word Decomposition, Reduced Skeletons, and Bartholdi–Grigorchuk Identity -/

section BartholdiReduction

variable {G : Type*} [Group G]

/-- Indexed generating family corresponding to the multiset `{x, x⁻¹} + d • {t}`:
`Sum.inl true ↦ x`, `Sum.inl false ↦ x⁻¹`, and `Sum.inr j ↦ t` for `j : Fin d`. -/
def stepGen (x t : G) (d : ℕ) : Bool ⊕ Fin d → G
  | Sum.inl true => x
  | Sum.inl false => x⁻¹
  | Sum.inr _ => t

/-- Net integer exponent sum of a `{x, x⁻¹}`-word encoded as `List Bool`. -/
def boolWordSum (u : List Bool) : ℤ :=
  (u.map fun b ↦ if b then (1 : ℤ) else -1).sum

/-- Alternating evaluation `x^{a₀} t x^{a₁} ⋯ t x^{a_m}` of an exponent tuple
`a : Fin (m + 1) → ℤ` in `G`. -/
def altEval (x t : G) : ∀ m : ℕ, (Fin (m + 1) → ℤ) → G
  | 0, a => x ^ a 0
  | m + 1, a => x ^ a 0 * t * altEval x t m (fun i ↦ a i.succ)

/-- Adjacency relation forbidding immediate `x x⁻¹` and `x⁻¹ x` cancellations in `Bool ⊕ Fin d`. -/
def xNonCancelling {d : ℕ} : (Bool ⊕ Fin d) → (Bool ⊕ Fin d) → Prop
  | Sum.inl true, Sum.inl false => False
  | Sum.inl false, Sum.inl true => False
  | _, _ => True

instance instDecidableRelXNonCancelling {d : ℕ} :
    DecidableRel (xNonCancelling (d := d)) := by
  intro a b
  cases a with
  | inl ba =>
    cases b with
    | inl bb =>
      cases ba <;> cases bb
      · exact isTrue (by simp [xNonCancelling])
      · exact isFalse (by simp [xNonCancelling])
      · exact isFalse (by simp [xNonCancelling])
      · exact isTrue (by simp [xNonCancelling])
    | inr _ => exact isTrue (by simp [xNonCancelling])
  | inr _ => exact isTrue (by simp [xNonCancelling])

/-- A word over `Bool ⊕ Fin d` is *`x`-reduced* if it has no adjacent `x x⁻¹` or `x⁻¹ x` pair. -/
def IsXReduced {d : ℕ} (w : List (Bool ⊕ Fin d)) : Prop :=
  w.IsChain xNonCancelling

/-- The finite set of exponent tuples `a : Fin (m + 1) → ℤ` with total reduced length
`m + ∑ i, |a i| = n` whose alternating evaluation `altEval x t m a` equals `1`. -/
noncomputable def reducedSkeletons (x t : G) (m n : ℕ) : Finset (Fin (m + 1) → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    fun a ↦ m + ∑ i : Fin (m + 1), (a i).natAbs = n ∧ altEval x t m a = 1

/-- Membership characterization for `reducedSkeletons`. -/
theorem mem_reducedSkeletons {x t : G} {m n : ℕ} {a : Fin (m + 1) → ℤ} :
    a ∈ reducedSkeletons x t m n ↔
      m + ∑ i : Fin (m + 1), (a i).natAbs = n ∧ altEval x t m a = 1 := by
  classical
  rw [reducedSkeletons, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, h⟩
    have hi : (a i).natAbs ≤ n :=
      (Finset.single_le_sum (f := fun j ↦ (a j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans (by omega)
    constructor <;> omega

/-- Number of `x`-reduced closed walks of length `n` over `{x, x⁻¹} + d • {t}` with exactly `m`
occurrences of `t`. -/
noncomputable def reducedWalkCount (x t : G) (d m n : ℕ) : ℕ :=
  d ^ m * (reducedSkeletons x t m n).card

/-- Definitional unfolding of `reducedWalkCount`. -/
theorem reducedWalkCount_def (x t : G) (d m n : ℕ) :
    reducedWalkCount x t d m n = d ^ m * (reducedSkeletons x t m n).card := rfl

/-- No reduced walk of length `n < m` can contain `m` occurrences of `t`. -/
theorem reducedWalkCount_eq_zero_of_lt (x t : G) (d : ℕ) {m n : ℕ} (hnm : n < m) :
    reducedWalkCount x t d m n = 0 := by
  rw [reducedWalkCount]
  have hemp : reducedSkeletons x t m n = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hlen := (mem_reducedSkeletons.mp ha).1
    omega
  rw [hemp, Finset.card_empty, mul_zero]

/-- Generating series `R_m(X) = ∑_{n ≥ 0} reducedWalkCount x t d m n * Xⁿ` of `x`-reduced closed
walks with `m` occurrences of `t`. -/
noncomputable def reducedWalkSeries (x t : G) (d m : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (reducedWalkCount x t d m n : ℤ)

/-- Coefficient formula for `reducedWalkSeries`. -/
@[simp]
theorem coeff_reducedWalkSeries (x t : G) (d m n : ℕ) :
    PowerSeries.coeff n (reducedWalkSeries x t d m) = (reducedWalkCount x t d m n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Coefficients of `reducedWalkSeries x t d m` vanish below degree `m`. -/
theorem coeff_reducedWalkSeries_eq_zero_of_lt (x t : G) (d : ℕ) {m n : ℕ} (hnm : n < m) :
    PowerSeries.coeff n (reducedWalkSeries x t d m) = 0 := by
  rw [coeff_reducedWalkSeries, reducedWalkCount_eq_zero_of_lt x t d hnm, Nat.cast_zero]

/-- Total generating series `R(X) = ∑_{n ≥ 0} (∑_{m ≤ n} reducedWalkCount x t d m n) * Xⁿ` of all
`x`-reduced closed walks over `{x, x⁻¹} + d • {t}`. -/
noncomputable def totalReducedSeries (x t : G) (d : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), (reducedWalkCount x t d m n : ℤ)

/-- Coefficient formula for `totalReducedSeries`. -/
@[simp]
theorem coeff_totalReducedSeries (x t : G) (d n : ℕ) :
    PowerSeries.coeff n (totalReducedSeries x t d) =
      ∑ m ∈ Finset.range (n + 1), (reducedWalkCount x t d m n : ℤ) :=
  PowerSeries.coeff_mk n _

/-! #### Block Split/Join Equivalence for Words over `Bool ⊕ Fin d` -/

private def joinBlocks {d : ℕ} :
    ∀ m : ℕ, (Fin (m + 1) → List Bool) → (Fin m → Fin d) → List (Bool ⊕ Fin d)
  | 0, u, _ => (u 0).map Sum.inl
  | m + 1, u, j =>
    (u 0).map Sum.inl ++ Sum.inr (j 0) :: joinBlocks m (fun i ↦ u i.succ) (fun i ↦ j i.succ)

private def splitBlocks {d : ℕ} :
    List (Bool ⊕ Fin d) → Σ m : ℕ, (Fin (m + 1) → List Bool) × (Fin m → Fin d)
  | [] => ⟨0, (fun _ ↦ []), Fin.elim0⟩
  | Sum.inl b :: rest =>
    let ⟨m, u, j⟩ := splitBlocks rest
    ⟨m, Fin.cons (b :: u 0) (fun i ↦ u i.succ), j⟩
  | Sum.inr c :: rest =>
    let ⟨m, u, j⟩ := splitBlocks rest
    ⟨m + 1, Fin.cons [] u, Fin.cons c j⟩

private lemma sigma_blocks_ext {d : ℕ}
    {s₁ s₂ : Σ m : ℕ, (Fin (m + 1) → List Bool) × (Fin m → Fin d)}
    (hm : s₁.1 = s₂.1)
    (hu : ∀ i : Fin (s₁.1 + 1), s₁.2.1 i = s₂.2.1 (i.cast (by omega)))
    (hj : ∀ i : Fin s₁.1, s₁.2.2 i = s₂.2.2 (i.cast hm)) :
    s₁ = s₂ := by
  rcases s₁ with ⟨m₁, u₁, j₁⟩
  rcases s₂ with ⟨m₂, u₂, j₂⟩
  dsimp only at hm hu hj
  subst hm
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · funext i; exact hu i
  · funext i; exact hj i

private theorem splitBlocks_map_inl_append {d : ℕ} (l : List Bool) (w : List (Bool ⊕ Fin d)) :
    splitBlocks (l.map Sum.inl ++ w) =
      let s := splitBlocks w
      ⟨s.1, Fin.cons (l ++ s.2.1 0) (fun i ↦ s.2.1 i.succ), s.2.2⟩ := by
  induction l with
  | nil =>
    change splitBlocks w = _
    rcases h : splitBlocks w with ⟨m, u, j⟩
    refine sigma_blocks_ext rfl ?_ (fun _ ↦ rfl)
    intro i
    refine Fin.cases ?_ ?_ i <;> simp
  | cons b l ih =>
    rw [List.map_cons, List.cons_append, splitBlocks, ih]
    rcases h : splitBlocks w with ⟨m, u, j⟩
    refine sigma_blocks_ext rfl ?_ (fun _ ↦ rfl)
    intro i
    refine Fin.cases ?_ ?_ i <;> simp

private theorem splitBlocks_joinBlocks {d : ℕ} :
    ∀ (m : ℕ) (u : Fin (m + 1) → List Bool) (j : Fin m → Fin d),
      splitBlocks (joinBlocks m u j) = ⟨m, u, j⟩
  | 0, u, j => by
    have h := splitBlocks_map_inl_append (d := d) (u 0) []
    rw [List.append_nil] at h
    rw [joinBlocks, h]
    refine sigma_blocks_ext rfl ?_ (fun i ↦ i.elim0)
    intro i
    fin_cases i
    simp [splitBlocks]
  | m + 1, u, j => by
    rw [joinBlocks, splitBlocks_map_inl_append, splitBlocks,
      splitBlocks_joinBlocks m (fun i ↦ u i.succ) (fun i ↦ j i.succ)]
    refine sigma_blocks_ext rfl ?_ ?_
    · intro i
      refine Fin.cases ?_ ?_ i <;> simp
    · intro i
      refine Fin.cases ?_ ?_ i <;> simp

private theorem joinBlocks_splitBlocks {d : ℕ} (w : List (Bool ⊕ Fin d)) :
    let s := splitBlocks w
    joinBlocks s.1 s.2.1 s.2.2 = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rcases h : splitBlocks rest with ⟨m, u, j⟩
    rw [h] at ih
    cases a with
    | inl b =>
      dsimp only
      rw [splitBlocks, h]
      cases m with
      | zero =>
        simp only [joinBlocks, Fin.cons_zero, List.map_cons]
        simpa [joinBlocks] using congrArg (Sum.inl b :: ·) ih
      | succ m =>
        simp only [joinBlocks, Fin.cons_zero, Fin.cons_succ, List.map_cons, List.cons_append]
        simpa [joinBlocks] using congrArg (Sum.inl b :: ·) ih
    | inr c =>
      dsimp only
      rw [splitBlocks, h]
      simp only [joinBlocks, Fin.cons_zero, Fin.cons_succ, List.map_nil, List.nil_append, ih]

private theorem length_joinBlocks {d : ℕ} :
    ∀ (m : ℕ) (u : Fin (m + 1) → List Bool) (j : Fin m → Fin d),
      (joinBlocks m u j).length = m + ∑ i : Fin (m + 1), (u i).length
  | 0, u, _ => by simp [joinBlocks]
  | m + 1, u, j => by
    rw [joinBlocks, List.length_append, List.length_map, List.length_cons,
      length_joinBlocks m (fun i ↦ u i.succ) (fun i ↦ j i.succ), Fin.sum_univ_succ (n := m + 1)]
    omega

private theorem map_boolWord_prod (x t : G) (d : ℕ) (u : List Bool) :
    (u.map fun b ↦ stepGen x t d (Sum.inl b)).prod = x ^ boolWordSum u := by
  induction u with
  | nil => simp [boolWordSum]
  | cons b u ih =>
    simp only [List.map_cons, List.prod_cons, boolWordSum, List.sum_cons, zpow_add]
    cases b
    · change x⁻¹ * (u.map fun b ↦ stepGen x t d (Sum.inl b)).prod = x ^ (-1 : ℤ) * x ^ boolWordSum u
      rw [ih, zpow_neg_one]
    · change x * (u.map fun b ↦ stepGen x t d (Sum.inl b)).prod = x ^ (1 : ℤ) * x ^ boolWordSum u
      rw [ih, zpow_one]

private theorem eval_joinBlocks (x t : G) (d : ℕ) :
    ∀ (m : ℕ) (u : Fin (m + 1) → List Bool) (j : Fin m → Fin d),
      ((joinBlocks m u j).map (stepGen x t d)).prod =
        altEval x t m (fun i ↦ boolWordSum (u i))
  | 0, u, _ => by
    rw [joinBlocks, List.map_map, altEval]
    exact map_boolWord_prod x t d (u 0)
  | m + 1, u, j => by
    rw [joinBlocks, List.map_append, List.prod_append, List.map_map, List.map_cons,
      List.prod_cons, stepGen, eval_joinBlocks x t d m (fun i ↦ u i.succ) (fun i ↦ j i.succ),
      altEval, ← mul_assoc]
    congr 2
    exact map_boolWord_prod x t d (u 0)

private theorem natAbs_boolWordSum_le (u : List Bool) :
    (boolWordSum u).natAbs ≤ u.length := by
  induction u with
  | nil => simp [boolWordSum]
  | cons b u ih =>
    simp only [boolWordSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem isXReduced_map_inl_iff {d : ℕ} (u : List Bool) :
    IsXReduced (d := d) (u.map Sum.inl) ↔ u.IsChain (· = ·) := by
  induction u with
  | nil => simp [IsXReduced]
  | cons a rest ih =>
    cases rest with
    | nil => simp [IsXReduced]
    | cons b rest' =>
      simp only [IsXReduced, List.map_cons, List.isChain_cons_cons] at ih ⊢
      constructor
      · rintro ⟨hab, hrest⟩
        refine ⟨?_, ih.mp hrest⟩
        cases a <;> cases b <;> simp [xNonCancelling] at hab ⊢
      · rintro ⟨hab, hrest⟩
        subst hab
        refine ⟨?_, ih.mpr hrest⟩
        cases a <;> trivial

private theorem isXReduced_map_inl_append_inr {d : ℕ} (l : List Bool) (c : Fin d)
    (w : List (Bool ⊕ Fin d)) :
    IsXReduced (l.map Sum.inl ++ Sum.inr c :: w) ↔ l.IsChain (· = ·) ∧ IsXReduced w := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.isChain_nil, true_and, IsXReduced]
    cases w with
    | nil => simp
    | cons a rest =>
      simp only [List.isChain_cons_cons, xNonCancelling, true_and]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.isChain_singleton, true_and, IsXReduced, List.isChain_cons_cons, xNonCancelling]
      cases w with
      | nil => simp
      | cons b rest' =>
        simp only [List.isChain_cons_cons, xNonCancelling, true_and]
    | cons b rest' =>
      simp only [List.map_cons, List.cons_append, IsXReduced, List.isChain_cons_cons] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨hab, hrest, hw⟩
        refine ⟨⟨?_, hrest⟩, hw⟩
        cases a <;> cases b <;> simp [xNonCancelling] at hab ⊢
      · rintro ⟨⟨hab, hrest⟩, hw⟩
        subst hab
        refine ⟨?_, hrest, hw⟩
        cases a <;> trivial

private theorem isXReduced_joinBlocks_iff {d : ℕ} :
    ∀ (m : ℕ) (u : Fin (m + 1) → List Bool) (j : Fin m → Fin d),
      IsXReduced (joinBlocks m u j) ↔ ∀ i : Fin (m + 1), (u i).IsChain (· = ·)
  | 0, u, _ => by
    rw [joinBlocks, isXReduced_map_inl_iff]
    constructor
    · intro h i; fin_cases i; exact h
    · intro h; exact h 0
  | m + 1, u, j => by
    rw [joinBlocks, isXReduced_map_inl_append_inr,
      isXReduced_joinBlocks_iff m (fun i ↦ u i.succ) (fun i ↦ j i.succ)]
    constructor
    · rintro ⟨h0, hrest⟩ i
      exact Fin.cases h0 hrest i
    · intro h
      exact ⟨h 0, fun i ↦ h i.succ⟩

/-- Canonical reduced `x`-block of exponent `a : ℤ`: `|a|` copies of `true` if `a ≥ 0` and `|a|`
copies of `false` if `a < 0`. -/
private def xBlock (a : ℤ) : List Bool :=
  List.replicate a.natAbs (decide (0 ≤ a))

private theorem xBlock_isChain (a : ℤ) : (xBlock a).IsChain (· = ·) := by
  rw [xBlock]
  induction a.natAbs with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [List.replicate_succ, List.isChain_cons_cons]
      exact ⟨rfl, ih⟩

private theorem boolWordSum_xBlock (a : ℤ) : boolWordSum (xBlock a) = a := by
  rw [xBlock, boolWordSum, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  by_cases ha : 0 ≤ a
  · simp [ha, Int.natAbs_of_nonneg ha]
  · have hlt : a < 0 := not_le.mp ha
    simp [ha, Int.ofNat_natAbs_of_nonpos hlt.le]

private theorem xBlock_boolWordSum {u : List Bool} (hu : u.IsChain (· = ·)) :
    xBlock (boolWordSum u) = u := by
  induction u with
  | nil => simp [boolWordSum, xBlock]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases a <;> simp [boolWordSum, xBlock]
    | cons b rest' =>
      rw [List.isChain_cons_cons] at hu
      rcases hu with ⟨rfl, hrest⟩
      have hsub := ih hrest
      cases a
      · have hneg : boolWordSum (false :: rest') < 0 := by
          by_contra h
          have hge : 0 ≤ boolWordSum (false :: rest') := not_lt.mp h
          have hne : (boolWordSum (false :: rest')).natAbs ≠ 0 := fun h0 ↦ by
            rw [xBlock, h0] at hsub
            simp at hsub
          have hhead : (xBlock (boolWordSum (false :: rest'))).head? = some true := by
            rw [xBlock, List.head?_replicate]
            simp [hne, hge]
          rw [hsub] at hhead
          simp at hhead
        have hsum : boolWordSum (false :: false :: rest') = boolWordSum (false :: rest') - 1 := by
          simp only [boolWordSum, List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte]
          ring
        rw [xBlock, hsum]
        have hnot : ¬ (0 ≤ boolWordSum (false :: rest') - 1) := by omega
        have habs : (boolWordSum (false :: rest') - 1).natAbs =
            (boolWordSum (false :: rest')).natAbs + 1 := by omega
        rw [habs, decide_eq_false hnot, List.replicate_succ]
        congr 1
        simpa [xBlock, decide_eq_false (not_le.mpr hneg)] using hsub
      · have hpos : 0 < boolWordSum (true :: rest') := by
          by_contra h
          have hle : boolWordSum (true :: rest') ≤ 0 := not_lt.mp h
          have hne : (boolWordSum (true :: rest')).natAbs ≠ 0 := fun h0 ↦ by
            rw [xBlock, h0] at hsub
            simp at hsub
          have hlt : boolWordSum (true :: rest') < 0 := by omega
          have hhead : (xBlock (boolWordSum (true :: rest'))).head? = some false := by
            rw [xBlock, List.head?_replicate]
            simp [hne, not_le.mpr hlt]
          rw [hsub] at hhead
          simp at hhead
        have hsum : boolWordSum (true :: true :: rest') = boolWordSum (true :: rest') + 1 := by
          simp only [boolWordSum, List.map_cons, List.sum_cons, ↓reduceIte]
          ring
        rw [xBlock, hsum]
        have hge : 0 ≤ boolWordSum (true :: rest') + 1 := by omega
        have habs : (boolWordSum (true :: rest') + 1).natAbs =
            (boolWordSum (true :: rest')).natAbs + 1 := by omega
        rw [habs, decide_eq_true hge, List.replicate_succ]
        congr 1
        simpa [xBlock, decide_eq_true (le_of_lt hpos)] using hsub

private theorem length_xBlock (a : ℤ) : (xBlock a).length = a.natAbs := by
  simp [xBlock]

private lemma card_xReduced_right_inv_aux {x t : G} {d n : ℕ}
    (s : Σ m : ℕ, (Fin (m + 1) → List Bool) × (Fin m → Fin d))
    (mv : ℕ) (hmv : mv < n + 1)
    (a : Fin (mv + 1) → ℤ) (ha : a ∈ reducedSkeletons x t mv n)
    (j : Fin mv → Fin d)
    (hs : s = ⟨mv, fun i ↦ xBlock (a i), j⟩)
    (hlt : s.1 < n + 1)
    (hmem : (fun i ↦ boolWordSum (s.2.1 i)) ∈ reducedSkeletons x t s.1 n) :
    (⟨⟨s.1, hlt⟩, ⟨fun i ↦ boolWordSum (s.2.1 i), hmem⟩, s.2.2⟩ :
      Σ m : Fin (n + 1),
        { a : Fin (m.1 + 1) → ℤ // a ∈ reducedSkeletons x t m.1 n } × (Fin m.1 → Fin d)) =
    ⟨⟨mv, hmv⟩, ⟨a, ha⟩, j⟩ := by
  subst hs
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (funext fun i ↦ ?_)) rfl))
  exact boolWordSum_xBlock (a i)

/-- Exact equivalence between `x`-reduced length-`n` closed `List`-words over `Bool ⊕ Fin d` and
the sum of `reducedWalkCount x t d m n` for `m ≤ n`. -/
theorem card_xReduced_closedWalks_eq (x t : G) (d n : ℕ) :
    Nat.card { w : List (Bool ⊕ Fin d) //
        w.length = n ∧ IsXReduced w ∧ (w.map (stepGen x t d)).prod = 1 } =
      ∑ m ∈ Finset.range (n + 1), reducedWalkCount x t d m n := by
  classical
  let e : { w : List (Bool ⊕ Fin d) //
        w.length = n ∧ IsXReduced w ∧ (w.map (stepGen x t d)).prod = 1 } ≃
      Σ m : Fin (n + 1),
        { a : Fin (m.1 + 1) → ℤ // a ∈ reducedSkeletons x t m.1 n } × (Fin m.1 → Fin d) :=
    { toFun := fun ⟨w, hlen, hred, heval⟩ ↦
        let s := splitBlocks w
        have hjoin : joinBlocks s.1 s.2.1 s.2.2 = w := joinBlocks_splitBlocks w
        have hchain : ∀ i, (s.2.1 i).IsChain (· = ·) :=
          (isXReduced_joinBlocks_iff s.1 s.2.1 s.2.2).mp (hjoin.symm ▸ hred)
        have hlen' : s.1 + ∑ i, (s.2.1 i).length = n := by
          rw [← length_joinBlocks s.1 s.2.1 s.2.2, hjoin, hlen]
        have hlt : s.1 < n + 1 := by omega
        have hsum_len : ∀ i, (boolWordSum (s.2.1 i)).natAbs = (s.2.1 i).length := fun i ↦ by
          rw [← length_xBlock, xBlock_boolWordSum (hchain i)]
        have hmem : (fun i ↦ boolWordSum (s.2.1 i)) ∈ reducedSkeletons x t s.1 n := by
          rw [mem_reducedSkeletons]
          refine ⟨by simp_rw [hsum_len]; exact hlen', ?_⟩
          rw [← eval_joinBlocks x t d s.1 s.2.1 s.2.2, hjoin, heval]
        ⟨⟨s.1, hlt⟩, ⟨fun i ↦ boolWordSum (s.2.1 i), hmem⟩, s.2.2⟩
      invFun := fun ⟨m, ⟨a, ha⟩, j⟩ ↦
        have ha' := mem_reducedSkeletons.mp ha
        ⟨joinBlocks m.1 (fun i ↦ xBlock (a i)) j,
          by rw [length_joinBlocks]; simp_rw [length_xBlock]; exact ha'.1,
          (isXReduced_joinBlocks_iff m.1 _ j).mpr fun i ↦ xBlock_isChain (a i),
          by rw [eval_joinBlocks]; simp_rw [boolWordSum_xBlock]; exact ha'.2⟩
      left_inv := fun ⟨w, _, hred, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hjoin := joinBlocks_splitBlocks w
        have hchain := (isXReduced_joinBlocks_iff _ _ _).mp (hjoin.symm ▸ hred)
        have hfun : (fun i ↦ xBlock (boolWordSum ((splitBlocks w).2.1 i))) = (splitBlocks w).2.1 :=
          funext fun i ↦ xBlock_boolWordSum (hchain i)
        rw [hfun, hjoin]
      right_inv := fun ⟨⟨mv, hmv⟩, ⟨a, ha⟩, j⟩ ↦
        card_xReduced_right_inv_aux _ mv hmv a ha j
          (splitBlocks_joinBlocks mv (fun i ↦ xBlock (a i)) j) _ _ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, mul_comm, reducedWalkCount]

/-! #### Unreduced Walk Decomposition and Weighted Bartholdi–Grigorchuk Identity -/

private theorem map_univ_stepGen (x t : G) (d : ℕ) :
    Finset.univ.val.map (stepGen x t d) = ({x, x⁻¹} : Multiset G) + d • {t} := by
  have huniv : (Finset.univ : Finset (Bool ⊕ Fin d)).val =
      (Finset.univ : Finset Bool).val.map Sum.inl +
        (Finset.univ : Finset (Fin d)).val.map Sum.inr := by
    change ((Finset.univ : Finset Bool).disjSum (Finset.univ : Finset (Fin d))).val = _
    rfl
  rw [huniv, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  have h1 : (Finset.univ : Finset Bool).val.map (stepGen x t d ∘ Sum.inl) =
      ({x, x⁻¹} : Multiset G) := by
    have hbool : (Finset.univ : Finset Bool).val = {true, false} := rfl
    rw [hbool]
    simp [stepGen]
  have h2 : (Finset.univ : Finset (Fin d)).val.map (stepGen x t d ∘ Sum.inr) = d • {t} := by
    have hconst : (stepGen x t d ∘ Sum.inr) = fun _ : Fin d ↦ t := rfl
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin,
      ← Multiset.nsmul_singleton]
  rw [h1, h2]

private theorem card_boolWord_with_sum (ℓ : ℕ) (a : ℤ) :
    Fintype.card { v : Fin ℓ → Bool // boolWordSum (List.ofFn v) = a } = xSegCount a.natAbs ℓ := by
  classical
  let gen : Bool → Multiplicative ℤ :=
    fun b ↦ if b then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (-1)
  have hgen : Finset.univ.val.map gen = Group.intSymmetricMultiset := by
    have hbool : (Finset.univ : Finset Bool).val = {true, false} := rfl
    rw [hbool, Group.intSymmetricMultiset_def]
    simp [gen]
  have hprod : ∀ v : Fin ℓ → Bool,
      (List.ofFn fun i ↦ gen (v i)).prod = Multiplicative.ofAdd (boolWordSum (List.ofFn v)) := by
    intro v
    have hlist : ∀ l : List Bool, (l.map gen).prod = Multiplicative.ofAdd (boolWordSum l) := by
      intro l
      induction l with
      | nil => simp [boolWordSum]
      | cons b l ih =>
        simp only [List.map_cons, List.prod_cons, boolWordSum, List.sum_cons, ih, ofAdd_add]
        cases b <;> simp [gen]
    change (List.ofFn (gen ∘ v)).prod = Multiplicative.ofAdd (boolWordSum (List.ofFn v))
    rw [← List.map_ofFn, hlist]
  have heq : { v : Fin ℓ → Bool // boolWordSum (List.ofFn v) = a } ≃
      { v : Fin ℓ → Bool // (List.ofFn fun i ↦ gen (v i)).prod = Multiplicative.ofAdd a } :=
    Equiv.subtypeEquivRight fun v ↦ by
      rw [hprod]
      exact Multiplicative.ofAdd.injective.eq_iff.symm
  rw [← Nat.card_eq_fintype_card, Nat.card_congr heq, ← Group.walkCount_def,
    ← Group.multisetWalkCount_map_univ, hgen, Group.multisetWalkCount_intSymmetric_eq,
    xSegCount_def]

private theorem coeff_fin_prod (r : ℕ) (f : Fin r → ℤ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (∏ i : Fin r, f i) =
      ∑ ℓ ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (k + 1)).filter
          (fun ℓ ↦ ∑ i : Fin r, ℓ i = k),
        ∏ i : Fin r, PowerSeries.coeff (ℓ i) (f i) := by
  induction r generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
    by_cases hk : k = 0
    · subst hk
      have hunique : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range 1).filter
          (fun _ ↦ (0 : ℕ) = 0) = {Fin.elim0} := by
        ext ℓ
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim ℓ Fin.elim0, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, trivial⟩⟩
      rw [ite_eq_left rfl, hunique, Finset.sum_singleton]
    · have hemp : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (k + 1)).filter
          (fun _ ↦ (0 : ℕ) = k) = ∅ := by
        ext ℓ
        simp [Ne.symm hk]
      rw [ite_eq_right hk, hemp, Finset.sum_empty]
  | succ r ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (f 0) * PowerSeries.coeff b (∏ i : Fin r, f i.succ))]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p ↦ Fin.cons p.1 p.2)
      (fun ℓ ↦ ⟨ℓ 0, fun i ↦ ℓ i.succ⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset] at hp
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ ?_, ?_⟩
      · refine Fin.cases (Finset.mem_range.mpr hp.1) (fun r' ↦ ?_) i
        have hm := Finset.mem_range.mp (hp.2.1 r')
        simp only [Fin.cons_succ]
        exact Finset.mem_range.mpr (by omega)
      · rw [Fin.sum_univ_succ]
        have := hp.2.2
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    · intro ℓ hℓ
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hℓ
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset]
      dsimp only
      have h0 : ℓ 0 ≤ k := by
        have := Finset.single_le_sum (f := ℓ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        omega
      have hsum : ∑ i : Fin r, ℓ i.succ = k - ℓ 0 := by
        rw [Fin.sum_univ_succ] at hℓ
        omega
      refine ⟨by omega, fun m ↦ Finset.mem_range.mpr ?_, hsum⟩
      have hm := Finset.single_le_sum (f := fun i : Fin r ↦ ℓ i.succ)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
      omega
    · intro p _
      refine Sigma.ext (by simp) (heq_of_eq (funext fun i ↦ by simp))
    · intro ℓ _
      funext i
      exact Fin.cases rfl (fun m ↦ rfl) i
    · intro p _
      rw [Fin.prod_univ_succ]
      simp

private noncomputable def reducedSkeletonsLe (x t : G) (m N : ℕ) :
    Finset (Fin (m + 1) → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    fun a ↦ m + ∑ i : Fin (m + 1), (a i).natAbs ≤ N ∧ altEval x t m a = 1

private theorem mem_reducedSkeletonsLe {x t : G} {m N : ℕ} {a : Fin (m + 1) → ℤ} :
    a ∈ reducedSkeletonsLe x t m N ↔
      m + ∑ i : Fin (m + 1), (a i).natAbs ≤ N ∧ altEval x t m a = 1 := by
  classical
  rw [reducedSkeletonsLe, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, h⟩
    have hi : (a i).natAbs ≤ N :=
      (Finset.single_le_sum (f := fun j ↦ (a j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans (by omega)
    constructor <;> omega

private lemma right_inv_sigma3 {α : Type*} {β : α → Type*} {γ : (x : α) → β x → Type*}
    {x₁ x₂ : α} (hx : x₁ = x₂)
    {y₁ : β x₁} {y₂ : β x₂} (hy : HEq y₁ y₂)
    {z₁ : γ x₁ y₁} {z₂ : γ x₂ y₂} (hz : HEq z₁ z₂) :
    (⟨x₁, y₁, z₁⟩ : Σ (x : α) (y : β x), γ x y) = ⟨x₂, y₂, z₂⟩ := by
  subst hx
  cases eq_of_heq hy
  cases eq_of_heq hz
  rfl

private theorem walkCount_eq_sum_skeletons (x t : G) (d N j : ℕ) (hjN : j ≤ N) :
    (Group.multisetWalkCount ({x, x⁻¹} + d • {t}) j 1 : ℤ) =
      ∑ m ∈ Finset.range (N + 1),
        (d : ℤ) ^ m * ∑ a ∈ reducedSkeletonsLe x t m N,
          PowerSeries.coeff j (PowerSeries.X ^ m * ∏ i : Fin (m + 1), xSegSeries (a i).natAbs) := by
  classical
  rw [← map_univ_stepGen x t d, Group.multisetWalkCount_map_univ_one, Group.closedWalkCount_def]
  let S_ℓ (m : ℕ) : Finset (Fin (m + 1) → ℕ) :=
    (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (j - m + 1)).filter
      fun ℓ ↦ ∑ i : Fin (m + 1), ℓ i = j - m
  let e : { w : Fin j → Bool ⊕ Fin d // (List.ofFn fun i ↦ stepGen x t d (w i)).prod = 1 } ≃
      Σ (m : Fin (j + 1))
        (a : { a : Fin (m.1 + 1) → ℤ // a ∈ reducedSkeletonsLe x t m.1 N })
        (ℓ : { ℓ : Fin (m.1 + 1) → ℕ // ℓ ∈ S_ℓ m.1 }),
        (Fin m.1 → Fin d) ×
          ∀ i : Fin (m.1 + 1), { v : Fin (ℓ.1 i) → Bool // boolWordSum (List.ofFn v) = a.1 i } :=
    { toFun := fun ⟨w, hw⟩ ↦
        let s := splitBlocks (List.ofFn w)
        have hjoin : joinBlocks s.1 s.2.1 s.2.2 = List.ofFn w := joinBlocks_splitBlocks _
        have hlen : s.1 + ∑ i, (s.2.1 i).length = j := by
          rw [← length_joinBlocks, hjoin, List.length_ofFn]
        have hm_lt : s.1 < j + 1 := by omega
        have heval : altEval x t s.1 (fun i ↦ boolWordSum (s.2.1 i)) = 1 := by
          rw [← eval_joinBlocks x t d, hjoin, List.map_ofFn]
          exact hw
        have ha_mem : (fun i ↦ boolWordSum (s.2.1 i)) ∈ reducedSkeletonsLe x t s.1 N := by
          rw [mem_reducedSkeletonsLe]
          refine ⟨?_, heval⟩
          have hsum_le : ∑ i : Fin (s.1 + 1), (boolWordSum (s.2.1 i)).natAbs ≤
              ∑ i : Fin (s.1 + 1), (s.2.1 i).length :=
            Finset.sum_le_sum fun i _ ↦ natAbs_boolWordSum_le (s.2.1 i)
          omega
        have hℓ_mem : (fun i ↦ (s.2.1 i).length) ∈ S_ℓ s.1 := by
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun i ↦ Finset.mem_range.mpr ?_, by dsimp only; omega⟩
          have hi : (s.2.1 i).length ≤ ∑ k, (s.2.1 k).length :=
            Finset.single_le_sum (f := fun k ↦ (s.2.1 k).length) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)
          omega
        ⟨⟨s.1, hm_lt⟩, ⟨_, ha_mem⟩, ⟨_, hℓ_mem⟩, s.2.2,
          fun i ↦ ⟨fun k ↦ (s.2.1 i)[k.1]'k.2, by
            have hof : List.ofFn (fun k : Fin (s.2.1 i).length ↦ (s.2.1 i)[k.1]'k.2) = s.2.1 i :=
              List.ofFn_getElem
            rw [hof]⟩⟩
      invFun := fun ⟨m, a, ℓ, f, v⟩ ↦
        let wL := joinBlocks m.1 (fun i ↦ List.ofFn (v i).1) f
        have hℓ_sum : ∑ i : Fin (m.1 + 1), ℓ.1 i = j - m.1 := (Finset.mem_filter.mp ℓ.2).2
        have hwL_len : wL.length = j := by
          rw [length_joinBlocks]
          simp_rw [List.length_ofFn]
          have := m.2
          omega
        let wFn : Fin j → Bool ⊕ Fin d := fun k ↦ wL[k.1]'(by omega)
        ⟨wFn, by
          have hof : List.ofFn wFn = wL :=
            List.ext_getElem (by simp [hwL_len]) fun i hi1 hi2 ↦ by simp [wFn]
          change (List.ofFn (stepGen x t d ∘ wFn)).prod = 1
          rw [← List.map_ofFn, hof, eval_joinBlocks]
          have ha_eq : (fun i ↦ boolWordSum (List.ofFn (v i).1)) = a.1 :=
            funext fun i ↦ (v i).2
          rw [ha_eq]
          exact (mem_reducedSkeletonsLe.mp a.2).2⟩
      left_inv := fun ⟨w, _⟩ ↦ by
        apply Subtype.ext
        funext k
        dsimp only
        have hfun : (fun i ↦ List.ofFn fun r : Fin ((splitBlocks (List.ofFn w)).2.1 i).length ↦
            ((splitBlocks (List.ofFn w)).2.1 i)[r.1]'r.2) = (splitBlocks (List.ofFn w)).2.1 :=
          funext fun i ↦ List.ofFn_getElem
        simp only [hfun, joinBlocks_splitBlocks, List.getElem_ofFn]
      right_inv := fun ⟨⟨mv, hmv⟩, ⟨a, ha⟩, ⟨ℓ, hℓ⟩, f, v⟩ ↦ by
        dsimp only
        have hℓ_sum : ∑ i : Fin (mv + 1), ℓ i = j - mv := (Finset.mem_filter.mp hℓ).2
        have hwL_len : (joinBlocks mv (fun i ↦ List.ofFn (v i).1) f).length = j := by
          rw [length_joinBlocks]; simp_rw [List.length_ofFn]; omega
        let wFn : Fin j → Bool ⊕ Fin d :=
          fun k ↦ (joinBlocks mv (fun i ↦ List.ofFn (v i).1) f)[k.1]'(by omega)
        have hof : List.ofFn wFn = joinBlocks mv (fun i ↦ List.ofFn (v i).1) f :=
          List.ext_getElem (by simp [hwL_len]) fun i _ _ ↦ by simp [wFn]
        have hsp : splitBlocks (List.ofFn wFn) = ⟨mv, fun i ↦ List.ofFn (v i).1, f⟩ := by
          rw [hof, splitBlocks_joinBlocks]
        suffices hgen : ∀ (s : Σ m : ℕ, (Fin (m + 1) → List Bool) × (Fin m → Fin d))
            (hs : s = ⟨mv, fun i ↦ List.ofFn (v i).1, f⟩)
            (hm' : s.1 < j + 1)
            (ha' : (fun i ↦ boolWordSum (s.2.1 i)) ∈ reducedSkeletonsLe x t s.1 N)
            (hℓ' : (fun i ↦ (s.2.1 i).length) ∈ S_ℓ s.1),
            (⟨⟨s.1, hm'⟩, ⟨_, ha'⟩, ⟨_, hℓ'⟩, s.2.2,
              fun i ↦ ⟨fun k ↦ (s.2.1 i)[k.1]'k.2, by
                have hof' : List.ofFn (fun k : Fin (s.2.1 i).length ↦ (s.2.1 i)[k.1]'k.2) =
                    s.2.1 i := List.ofFn_getElem
                rw [hof']⟩⟩ :
              Σ (m : Fin (j + 1))
                (a : { a : Fin (m.1 + 1) → ℤ // a ∈ reducedSkeletonsLe x t m.1 N })
                (ℓ : { ℓ : Fin (m.1 + 1) → ℕ // ℓ ∈ S_ℓ m.1 }),
                (Fin m.1 → Fin d) ×
                  ∀ i : Fin (m.1 + 1),
                    { v : Fin (ℓ.1 i) → Bool // boolWordSum (List.ofFn v) = a.1 i }) =
              ⟨⟨mv, hmv⟩, ⟨a, ha⟩, ⟨ℓ, hℓ⟩, f, v⟩ from
          hgen _ hsp _ _ _
        intro s hs hm' ha' hℓ'
        subst hs
        dsimp only at ha' hℓ' ⊢
        have ha_sub : (⟨fun i ↦ boolWordSum (List.ofFn (v i).1), ha'⟩ :
            { a : Fin (mv + 1) → ℤ // a ∈ reducedSkeletonsLe x t mv N }) = ⟨a, ha⟩ :=
          Subtype.ext (funext fun i ↦ (v i).2)
        have hℓ_sub : (⟨fun i ↦ (List.ofFn (v i).1).length, hℓ'⟩ :
            { ℓ : Fin (mv + 1) → ℕ // ℓ ∈ S_ℓ mv }) = ⟨ℓ, hℓ⟩ :=
          Subtype.ext (funext fun i ↦ List.length_ofFn)
        refine Sigma.ext rfl ?_
        dsimp only
        refine heq_of_eq (Sigma.ext ha_sub ?_)
        dsimp only
        have sigma_hext : ∀ {α : Type} {β₁ β₂ : α → Type} {x₁ x₂ : α} {y₁ : β₁ x₁} {y₂ : β₂ x₂},
            β₁ = β₂ → x₁ = x₂ → y₁ ≍ y₂ →
            (⟨x₁, y₁⟩ : Σ x : α, β₁ x) ≍ (⟨x₂, y₂⟩ : Σ x : α, β₂ x) := by
          rintro _ _ _ x _ y₁ y₂ rfl rfl hy; cases eq_of_heq hy; rfl
        have hpi_fn : ∀ g : Fin (mv + 1) → ℕ,
            ((i : Fin (mv + 1)) → { w : Fin (g i) → Bool //
              boolWordSum (List.ofFn w) = boolWordSum (List.ofFn (v i).1) }) =
            ((i : Fin (mv + 1)) → { w : Fin (g i) → Bool //
              boolWordSum (List.ofFn w) = a i }) := fun g ↦
          pi_congr fun i ↦ by rw [(v i).2]
        refine sigma_hext
          (funext fun ℓ₀ ↦ congrArg (Prod (Fin mv → Fin d)) (hpi_fn ℓ₀.1)) hℓ_sub ?_
        dsimp only
        have hv_heq :
            (fun i : Fin (mv + 1) ↦
              (⟨fun k : Fin (List.ofFn (v i).1).length ↦ (List.ofFn (v i).1)[k.1], by
                have hof_eq :
                    List.ofFn (fun k : Fin (List.ofFn (v i).1).length ↦ (List.ofFn (v i).1)[k.1]) =
                      List.ofFn (v i).1 := List.ofFn_getElem
                rw [hof_eq]⟩ :
                { w : Fin (List.ofFn (v i).1).length → Bool //
                  boolWordSum (List.ofFn w) = boolWordSum (List.ofFn (v i).1) })) ≍ v := by
          refine Function.hfunext rfl fun i _ hi ↦ ?_
          cases eq_of_heq hi
          have sub_hext : ∀ {n m : ℕ} {P : (Fin n → Bool) → Prop} {Q : (Fin m → Bool) → Prop}
              {w₁ : Fin n → Bool} {w₂ : Fin m → Bool} (hp₁ : P w₁)
              (hn : n = m) (hPQ : P = (fun u ↦ Q (hn ▸ u))) (hp₂ : Q w₂),
              (∀ k : Fin n, w₁ k = w₂ ⟨k.1, hn ▸ k.2⟩) →
              (⟨w₁, hp₁⟩ : { w : Fin n → Bool // P w }) ≍
                (⟨w₂, hp₂⟩ : { w : Fin m → Bool // Q w }) := by
            rintro n _ P _ w₁ w₂ hp₁ rfl rfl hp₂ hw
            exact heq_of_eq (Subtype.ext (funext hw))
          refine sub_hext _ List.length_ofFn (funext fun u ↦ ?_) (v i).2
            fun k ↦ List.getElem_ofFn k.2
          have hof_rec : ∀ (m : ℕ) (h : (List.ofFn (v i).1).length = m),
              List.ofFn (h ▸ u) = List.ofFn u := by rintro _ rfl; rfl
          rw [hof_rec _ List.length_ofFn, (v i).2]
        have prod_hext : ∀ {α β₁ β₂ : Type} {x : α} {y₁ : β₁} {y₂ : β₂},
            β₁ = β₂ → y₁ ≍ y₂ → ((x, y₁) : α × β₁) ≍ ((x, y₂) : α × β₂) := by
          rintro _ _ _ x y₁ y₂ rfl hy; cases eq_of_heq hy; rfl
        have hlen_pi :
            ((i : Fin (mv + 1)) → { w : Fin (List.ofFn (v i).1).length → Bool //
              boolWordSum (List.ofFn w) = boolWordSum (List.ofFn (v i).1) }) =
            ((i : Fin (mv + 1)) → { w : Fin (ℓ i) → Bool //
              boolWordSum (List.ofFn w) = boolWordSum (List.ofFn (v i).1) }) :=
          pi_congr fun i ↦ by
            have hlen_i : (List.ofFn (v i).1).length = ℓ i := List.length_ofFn
            rw [hlen_i]
        exact prod_hext (hlen_pi.trans (hpi_fn ℓ)) hv_heq }
  have hcard : Nat.card { w : Fin j → Bool ⊕ Fin d //
      (List.ofFn fun i ↦ stepGen x t d (w i)).prod = 1 } =
      ∑ m ∈ Finset.range (j + 1), d ^ m * ∑ a ∈ reducedSkeletonsLe x t m N,
        ∑ ℓ ∈ S_ℓ m, ∏ i : Fin (m + 1), xSegCount (a i).natAbs (ℓ i) := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.card_sigma, Finset.mul_sum]
    rw [← Finset.sum_coe_sort (reducedSkeletonsLe x t m.1 N)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.card_sigma, Finset.mul_sum]
    rw [← Finset.sum_coe_sort (S_ℓ m.1)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_pi]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ card_boolWord_with_sum (ℓ.1 i) (a.1 i)
  rw [hcard, Nat.cast_sum]
  have hsub : Finset.range (j + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hmj, coeff_fin_prod]
    dsimp only [S_ℓ]
    simp only [Nat.cast_sum, Nat.cast_prod, coeff_xSegSeries]
  · intro m _ hmj
    have hlt : j < m := by
      rw [Finset.mem_range] at hmj
      omega
    have hzero : ∀ a ∈ reducedSkeletonsLe x t m N,
        PowerSeries.coeff j (PowerSeries.X ^ m * ∏ i : Fin (m + 1), xSegSeries (a i).natAbs) = 0 :=
      fun a _ ↦ by rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt)]
    rw [Finset.sum_eq_zero hzero, mul_zero]

private theorem coeff_subst_subX_mul_invOneAddXSq (f : ℤ⟦X⟧) (N : ℕ) :
    PowerSeries.coeff N (f.subst subX * invOneAddXSq) =
      ∑ j ∈ Finset.range (N + 1),
        PowerSeries.coeff j f * PowerSeries.coeff N (subX ^ j * invOneAddXSq) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a (f.subst subX) * PowerSeries.coeff b invOneAddXSq)]
  have hsubst : ∀ k ∈ Finset.range (N + 1),
      PowerSeries.coeff k (f.subst subX) =
        ∑ j ∈ Finset.range (N + 1), PowerSeries.coeff j f * PowerSeries.coeff k (subX ^ j) := by
    intro k hk
    rw [PowerSeries.coeff_subst_eq_sum_range f constantCoeff_subX]
    have hle : k + 1 ≤ N + 1 := by
      have := Finset.mem_range.mp hk
      omega
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]
    · intro j _ hjk
      have hlt : k < j := by rw [Finset.mem_range] at hjk; omega
      have hpow : subX ^ j = PowerSeries.X ^ j * invOneAddXSq ^ j := by rw [subX_def, mul_pow]
      rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), mul_zero]
  calc ∑ k ∈ Finset.range (N + 1),
          PowerSeries.coeff k (f.subst subX) * PowerSeries.coeff (N - k) invOneAddXSq
      = ∑ k ∈ Finset.range (N + 1),
          (∑ j ∈ Finset.range (N + 1), PowerSeries.coeff j f * PowerSeries.coeff k (subX ^ j)) *
            PowerSeries.coeff (N - k) invOneAddXSq :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hsubst k hk]
    _ = ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          PowerSeries.coeff j f *
            (PowerSeries.coeff k (subX ^ j) * PowerSeries.coeff (N - k) invOneAddXSq) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    _ = ∑ j ∈ Finset.range (N + 1), PowerSeries.coeff j f *
          ∑ k ∈ Finset.range (N + 1),
            PowerSeries.coeff k (subX ^ j) * PowerSeries.coeff (N - k) invOneAddXSq := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j ∈ Finset.range (N + 1),
          PowerSeries.coeff j f * PowerSeries.coeff N (subX ^ j * invOneAddXSq) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ PowerSeries.coeff a (subX ^ j) * PowerSeries.coeff b invOneAddXSq)]

/-- **Weighted Bartholdi–Grigorchuk Identity**: for any group `G`, elements `x, t : G`, weight
`d : ℕ`, and degree `N : ℕ`,
`[X^N] (Γ_S(X / (1 + X²)) / (1 + X²)) = ∑_{m = 0}^N [X^N] (R_m(X) / (1 - X²)^{m + 1})`,
where `S = {x, x⁻¹} + d • {t}`. -/
theorem coeff_greenSeries_subst_subX_mul_invOneAddXSq (x t : G) (d N : ℕ) :
    PowerSeries.coeff N
        ((Group.multisetGreenSeries ({x, x⁻¹} + d • {t})).subst subX * invOneAddXSq) =
      ∑ m ∈ Finset.range (N + 1),
        PowerSeries.coeff N (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)) := by
  classical
  have hcoeff_zsmul : ∀ (k : ℕ) (c : ℤ) (g : ℤ⟦X⟧),
      PowerSeries.coeff k (c • g) = c * PowerSeries.coeff k g := fun k c g ↦ by
    rw [zsmul_eq_mul, ← map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧), PowerSeries.coeff_C_mul,
      Int.cast_id]
  let P : ℤ⟦X⟧ :=
    ∑ m ∈ Finset.range (N + 1),
      ((d : ℤ) ^ m) • ∑ a ∈ reducedSkeletonsLe x t m N,
        PowerSeries.X ^ m * ∏ i : Fin (m + 1), xSegSeries (a i).natAbs
  have hagree : ∀ j ∈ Finset.range (N + 1),
      PowerSeries.coeff j (Group.multisetGreenSeries ({x, x⁻¹} + d • {t})) =
        PowerSeries.coeff j P := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Group.coeff_multisetGreenSeries, walkCount_eq_sum_skeletons x t d N j hjN]
    simp only [P, map_sum, hcoeff_zsmul]
  have hstep :
      PowerSeries.coeff N
          ((Group.multisetGreenSeries ({x, x⁻¹} + d • {t})).subst subX * invOneAddXSq) =
        PowerSeries.coeff N (P.subst subX * invOneAddXSq) := by
    rw [coeff_subst_subX_mul_invOneAddXSq, coeff_subst_subX_mul_invOneAddXSq]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hagree j hj]
  rw [hstep]
  have hterm : ∀ (m : ℕ) (a : Fin (m + 1) → ℤ),
      (PowerSeries.X ^ m * ∏ i : Fin (m + 1), xSegSeries (a i).natAbs).subst subX * invOneAddXSq =
        PowerSeries.X ^ (m + ∑ i : Fin (m + 1), (a i).natAbs) * invOneSubXSq ^ (m + 1) := by
    intro m a
    have hsub := congrFun (PowerSeries.coe_substAlgHom hasSubst_subX)
      (PowerSeries.X ^ m * ∏ i : Fin (m + 1), xSegSeries (a i).natAbs)
    rw [← hsub, map_mul, map_pow, map_prod]
    simp only [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hasSubst_subX,
      subst_subX_xSegSeries]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, subX_def, mul_pow]
    calc PowerSeries.X ^ m * invOneAddXSq ^ m *
          (PowerSeries.X ^ (∑ i : Fin (m + 1), (a i).natAbs) *
            (1 + PowerSeries.X ^ 2) ^ (m + 1) * invOneSubXSq ^ (m + 1)) * invOneAddXSq
        = (PowerSeries.X ^ m * PowerSeries.X ^ (∑ i : Fin (m + 1), (a i).natAbs)) *
          (((1 + PowerSeries.X ^ 2) * invOneAddXSq) ^ (m + 1)) * invOneSubXSq ^ (m + 1) := by
            rw [mul_pow, pow_succ]; ring
      _ = PowerSeries.X ^ (m + ∑ i : Fin (m + 1), (a i).natAbs) * invOneSubXSq ^ (m + 1) := by
            rw [one_add_X_sq_mul_invOneAddXSq, one_pow, mul_one, ← pow_add]
  have hPsub : P.subst subX * invOneAddXSq =
      ∑ m ∈ Finset.range (N + 1),
        ((d : ℤ) ^ m) • ∑ a ∈ reducedSkeletonsLe x t m N,
          PowerSeries.X ^ (m + ∑ i : Fin (m + 1), (a i).natAbs) * invOneSubXSq ^ (m + 1) := by
    have hsub : P.subst subX = PowerSeries.substAlgHom hasSubst_subX P :=
      congrFun (PowerSeries.coe_substAlgHom hasSubst_subX).symm P
    rw [hsub]
    simp only [P, map_sum, map_smul, PowerSeries.coe_substAlgHom, Finset.sum_mul, smul_mul_assoc]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    exact Finset.sum_congr rfl fun a _ ↦ hterm m a
  rw [hPsub, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hcoeff_zsmul, map_sum]
  have hgroup : ∑ a ∈ reducedSkeletonsLe x t m N,
      PowerSeries.coeff N
        (PowerSeries.X ^ (m + ∑ i : Fin (m + 1), (a i).natAbs) * invOneSubXSq ^ (m + 1)) =
      ∑ L ∈ Finset.range (N + 1),
        ((reducedSkeletons x t m L).card : ℤ) *
          PowerSeries.coeff N (PowerSeries.X ^ L * invOneSubXSq ^ (m + 1)) := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := reducedSkeletonsLe x t m N) (t := Finset.range (N + 1))
      (g := fun a ↦ m + ∑ i : Fin (m + 1), (a i).natAbs)
      (f := fun a ↦ PowerSeries.coeff N
        (PowerSeries.X ^ (m + ∑ i : Fin (m + 1), (a i).natAbs) * invOneSubXSq ^ (m + 1)))
      (fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_reducedSkeletonsLe.mp ha).1))
    rw [← hfiber]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hLN : L ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
    have hfilt : (reducedSkeletonsLe x t m N).filter
        (fun a ↦ m + ∑ i : Fin (m + 1), (a i).natAbs = L) = reducedSkeletons x t m L := by
      ext a
      simp only [Finset.mem_filter, mem_reducedSkeletonsLe, mem_reducedSkeletons]
      constructor
      · rintro ⟨⟨_, heval⟩, hlen⟩; exact ⟨hlen, heval⟩
      · rintro ⟨hlen, heval⟩; exact ⟨⟨hlen.le.trans hLN, heval⟩, hlen⟩
    rw [hfilt]
    have hconst : ∑ a ∈ reducedSkeletons x t m L,
        PowerSeries.coeff N
          (PowerSeries.X ^ (m + ∑ i : Fin (m + 1), (a i).natAbs) * invOneSubXSq ^ (m + 1)) =
        ∑ _a ∈ reducedSkeletons x t m L,
          PowerSeries.coeff N (PowerSeries.X ^ L * invOneSubXSq ^ (m + 1)) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [(mem_reducedSkeletons.mp ha).1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup, Finset.mul_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (reducedWalkSeries x t d m) *
        PowerSeries.coeff b (invOneSubXSq ^ (m + 1)))]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hLN : L ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hLN, coeff_reducedWalkSeries, reducedWalkCount,
    Nat.cast_mul, Nat.cast_pow, mul_assoc]

/-! #### Parity Vanishing, Cleared-Denominator Identity, and Tail Divisibility -/

private theorem map_altEval_of_hom {H : Type*} [Group H] (π : G →* H) (x t : G) :
    ∀ (m : ℕ) (a : Fin (m + 1) → ℤ),
      π x = 1 → π (altEval x t m a) = (π t) ^ m
  | 0, a, hx => by simp [altEval, hx]
  | m + 1, a, hx => by
    rw [altEval, map_mul, map_mul, map_zpow, hx, one_zpow, one_mul,
      map_altEval_of_hom π x t m (fun i ↦ a i.succ) hx, pow_succ']

/-- If `G` admits a parity homomorphism `π : G →* Multiplicative (ZMod 2)` with `π x = 1` and
`π t ≠ 1`, then `reducedWalkSeries x t d m = 0` for every odd `m`. -/
theorem reducedWalkSeries_eq_zero_of_odd {x t : G} {d m : ℕ}
    (π : G →* Multiplicative (ZMod 2)) (hx : π x = 1) (ht : π t ≠ 1) (hm : Odd m) :
    reducedWalkSeries x t d m = 0 := by
  ext n
  rw [coeff_reducedWalkSeries, map_zero, Nat.cast_eq_zero, reducedWalkCount]
  have hemp : reducedSkeletons x t m n = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have heval := (mem_reducedSkeletons.mp ha).2
    have hpow : (π t) ^ m = 1 := by
      rw [← map_altEval_of_hom π x t m a hx, heval, map_one]
    have hadd : Multiplicative.toAdd (π t) = (1 : ZMod 2) := by
      have hne0 : Multiplicative.toAdd (π t) ≠ (0 : ZMod 2) := fun h0 ↦ ht (by
        rw [← ofAdd_toAdd (π t), h0]; rfl)
      generalize hy : Multiplicative.toAdd (π t) = y at hne0 ⊢
      fin_cases y
      · exact absurd rfl hne0
      · rfl
    rcases hm with ⟨k, rfl⟩
    have hmul : ((2 * k + 1 : ℕ) • Multiplicative.toAdd (π t)) = (0 : ZMod 2) := by
      have h1 := congrArg Multiplicative.toAdd hpow
      simpa only [toAdd_pow, toAdd_one] using h1
    rw [hadd, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hmul
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add] at hmul
    exact one_ne_zero hmul
  rw [hemp, Finset.card_empty, mul_zero]

private theorem coeff_mul_reducedWalkSeries_eq_zero_of_lt (x t : G) (d : ℕ) {m N : ℕ}
    (hNm : N < m) (h : ℤ⟦X⟧) :
    PowerSeries.coeff N (h * reducedWalkSeries x t d m) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp2 : p.2 < m := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega
  rw [coeff_reducedWalkSeries_eq_zero_of_lt x t d hp2, mul_zero]

private theorem coeff_mul_F_eq_sum (x t : G) (d N : ℕ) (g : ℤ⟦X⟧) :
    PowerSeries.coeff N
        (g * ((Group.multisetGreenSeries ({x, x⁻¹} + d • {t})).subst subX * invOneAddXSq)) =
      ∑ m ∈ Finset.range (N + 1),
        PowerSeries.coeff N (g * (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1))) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a g *
      PowerSeries.coeff b
        ((Group.multisetGreenSeries ({x, x⁻¹} + d • {t})).subst subX * invOneAddXSq))]
  simp_rw [coeff_greenSeries_subst_subX_mul_invOneAddXSq x t d]
  have hext : ∀ k ∈ Finset.range (N + 1),
      ∑ m ∈ Finset.range (N - k + 1),
        PowerSeries.coeff (N - k) (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)) =
      ∑ m ∈ Finset.range (N + 1),
        PowerSeries.coeff (N - k) (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)) := by
    intro k _
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hmk ↦ ?_
    have hlt : N - k < m := by rw [Finset.mem_range] at hmk; omega
    rw [mul_comm]
    exact coeff_mul_reducedWalkSeries_eq_zero_of_lt x t d hlt _
  calc ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k g *
          ∑ m ∈ Finset.range (N - k + 1),
            PowerSeries.coeff (N - k) (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1))
      = ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          PowerSeries.coeff k g *
            PowerSeries.coeff (N - k) (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hext k hk, Finset.mul_sum]
    _ = ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          PowerSeries.coeff k g *
            PowerSeries.coeff (N - k) (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)) :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.range (N + 1),
          PowerSeries.coeff N (g * (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ PowerSeries.coeff a g *
            PowerSeries.coeff b (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)))]

/-- **Cleared-denominator Bartholdi–Grigorchuk congruence identity** at cutoff `m = 6`: when odd-`m`
reduced walk series vanish, multiplying `F = Γ_S(subX) * invOneAddXSq` by `(1 - X²)⁷` separates
`(1 - X²)⁶ R₀ + (1 - X²)⁴ R₂ + (1 - X²)² R₄ + R₆` from the `m ≥ 8` tail. -/
theorem coeff_one_sub_X_sq_pow_seven_mul_F (x t : G) (d N : ℕ)
    (hodd : ∀ m, Odd m → reducedWalkSeries x t d m = 0) :
    PowerSeries.coeff N
        ((1 - PowerSeries.X ^ 2) ^ 7 *
          ((Group.multisetGreenSeries ({x, x⁻¹} + d • {t})).subst subX * invOneAddXSq)) =
      PowerSeries.coeff N
        ((1 - PowerSeries.X ^ 2) ^ 6 * reducedWalkSeries x t d 0 +
         (1 - PowerSeries.X ^ 2) ^ 4 * reducedWalkSeries x t d 2 +
         (1 - PowerSeries.X ^ 2) ^ 2 * reducedWalkSeries x t d 4 +
         reducedWalkSeries x t d 6) +
      ∑ m ∈ Finset.Icc 8 N,
        PowerSeries.coeff N (reducedWalkSeries x t d m * invOneSubXSq ^ (m - 6)) := by
  rw [coeff_mul_F_eq_sum]
  have hterm_le : ∀ m : ℕ, m ≤ 6 →
      (1 - PowerSeries.X ^ 2) ^ 7 * (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)) =
        (1 - PowerSeries.X ^ 2) ^ (6 - m) * reducedWalkSeries x t d m := by
    intro m hm
    have hsplit : (1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ 7 =
        (1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ (6 - m) * (1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ (m + 1) := by
      rw [← pow_add]
      congr 1; omega
    calc (1 - PowerSeries.X ^ 2) ^ 7 * (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1))
        = (1 - PowerSeries.X ^ 2) ^ (6 - m) * reducedWalkSeries x t d m *
            ((1 - PowerSeries.X ^ 2) ^ (m + 1) * invOneSubXSq ^ (m + 1)) := by rw [hsplit]; ring
      _ = (1 - PowerSeries.X ^ 2) ^ (6 - m) * reducedWalkSeries x t d m := by
            rw [one_sub_X_sq_pow_mul_invOneSubXSq_pow, mul_one]
  have hterm_ge : ∀ m : ℕ, 7 ≤ m →
      (1 - PowerSeries.X ^ 2) ^ 7 * (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)) =
        reducedWalkSeries x t d m * invOneSubXSq ^ (m - 6) := by
    intro m hm
    have hsplit : invOneSubXSq ^ (m + 1) = invOneSubXSq ^ 7 * invOneSubXSq ^ (m - 6) := by
      rw [← pow_add]
      congr 1; omega
    calc (1 - PowerSeries.X ^ 2) ^ 7 * (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1))
        = ((1 - PowerSeries.X ^ 2) ^ 7 * invOneSubXSq ^ 7) *
            (reducedWalkSeries x t d m * invOneSubXSq ^ (m - 6)) := by rw [hsplit]; ring
      _ = reducedWalkSeries x t d m * invOneSubXSq ^ (m - 6) := by
            rw [one_sub_X_sq_pow_mul_invOneSubXSq_pow, one_mul]
  let f : ℕ → ℤ := fun m ↦
    PowerSeries.coeff N
      ((1 - PowerSeries.X ^ 2) ^ 7 * (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)))
  have hf_zero : ∀ m, N < m → f m = 0 := fun m hNm ↦ by
    dsimp only [f]
    rw [show (1 - PowerSeries.X ^ 2) ^ 7 * (reducedWalkSeries x t d m * invOneSubXSq ^ (m + 1)) =
        ((1 - PowerSeries.X ^ 2) ^ 7 * invOneSubXSq ^ (m + 1)) * reducedWalkSeries x t d m by ring]
    exact coeff_mul_reducedWalkSeries_eq_zero_of_lt x t d hNm _
  have hlow_sum : ∑ m ∈ Finset.range 8, f m =
      PowerSeries.coeff N
        ((1 - PowerSeries.X ^ 2) ^ 6 * reducedWalkSeries x t d 0 +
         (1 - PowerSeries.X ^ 2) ^ 4 * reducedWalkSeries x t d 2 +
         (1 - PowerSeries.X ^ 2) ^ 2 * reducedWalkSeries x t d 4 +
         reducedWalkSeries x t d 6) := by
    have hr8 : Finset.range 8 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hr8]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    dsimp only [f]
    rw [hterm_le 0 (by omega), hterm_le 2 (by omega), hterm_le 4 (by omega),
      hterm_le 6 (by omega), hodd 1 ⟨0, rfl⟩, hodd 3 ⟨1, rfl⟩, hodd 5 ⟨2, rfl⟩, hodd 7 ⟨3, rfl⟩]
    simp only [zero_mul, mul_zero, map_zero, add_zero, zero_add, Nat.sub_zero, Nat.reduceSub,
      pow_zero, one_mul, map_add]
    ring
  by_cases hN : N < 8
  · have hIcc : Finset.Icc 8 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, add_zero, ← hlow_sum]
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦
      hf_zero m (by rw [Finset.mem_range] at hm; omega)
  · have h8N : 8 ≤ N := not_lt.mp hN
    have hunion : Finset.range (N + 1) = Finset.range 8 ∪ Finset.Icc 8 N := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range 8) (Finset.Icc 8 N) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_range] at hm1
      rw [Finset.mem_Icc] at hm2
      omega
    change ∑ m ∈ Finset.range (N + 1), f m = _
    rw [hunion, Finset.sum_union hdisj, hlow_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm8 : 8 ≤ m := (Finset.mem_Icc.mp hm).1
    dsimp only [f]
    rw [hterm_ge m (by omega)]

/-- For `k ≤ m`, `(d : ℤ) ^ k` divides every coefficient of `reducedWalkSeries x t d m * h`. -/
theorem pow_dvd_coeff_reducedWalkSeries_mul (x t : G) (d m k N : ℕ) (hkm : k ≤ m) (h : ℤ⟦X⟧) :
    (d : ℤ) ^ k ∣ PowerSeries.coeff N (reducedWalkSeries x t d m * h) := by
  rw [PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p _ ↦ ?_
  rw [coeff_reducedWalkSeries, reducedWalkCount, Nat.cast_mul, Nat.cast_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (d : ℤ) hkm) _) _

/-- `(d : ℤ) ^ 8` divides the `m ≥ 8` tail sum in `coeff_one_sub_X_sq_pow_seven_mul_F`. -/
theorem pow_eight_dvd_tail_sum (x t : G) (d N : ℕ) :
    (d : ℤ) ^ 8 ∣ ∑ m ∈ Finset.Icc 8 N,
      PowerSeries.coeff N (reducedWalkSeries x t d m * invOneSubXSq ^ (m - 6)) :=
  Finset.dvd_sum fun m hm ↦
    pow_dvd_coeff_reducedWalkSeries_mul x t d m 8 N (Finset.mem_Icc.mp hm).1 _

/-- For `d = 8`, `2 ^ 24` divides the `m ≥ 8` tail sum at every degree `N`. -/
theorem two_pow_twentyFour_dvd_tail_sum (x t : G) (N : ℕ) :
    (2 : ℤ) ^ 24 ∣ ∑ m ∈ Finset.Icc 8 N,
      PowerSeries.coeff N (reducedWalkSeries x t 8 m * invOneSubXSq ^ (m - 6)) := by
  have h8 : ((8 : ℕ) : ℤ) ^ 8 = (2 : ℤ) ^ 24 := by norm_num
  rw [← h8]
  exact pow_eight_dvd_tail_sum x t 8 N

end BartholdiReduction

/-! ### Specialization to `VirtHeisenberg` and Section 3.2 Discrepancy Witness -/

section VirtHeisenbergSpecialization

/-- On `VirtHeisenberg` with generators `genX` and `genT`, the generic alternating word evaluation
`altEval genX genT m a` coincides with `altWordEval m a`. -/
theorem altEval_virtHeisenberg_eq_altWordEval (m : ℕ) (a : Fin (m + 1) → ℤ) :
    altEval genX genT m a = altWordEval m a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [altEval, altWordEval_succ_left, ih (fun i ↦ a i.succ)]

/-- For every odd `m`, `reducedWalkSeries genX genT d m = 0` in `VirtHeisenberg`. -/
theorem reducedWalkSeries_bodart_odd_eq_zero (d : ℕ) {m : ℕ} (hm : Odd m) :
    reducedWalkSeries genX genT d m = 0 := by
  refine reducedWalkSeries_eq_zero_of_odd SemidirectProduct.rightHom rfl ?_ hm
  intro h
  have h01 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
  exact (by decide : (1 : ZMod 2) ≠ 0) h01

private lemma coeff_invOneSubXSq_pow_odd (k m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (invOneSubXSq ^ k) = 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = 2 * m + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases Nat.even_or_odd' p.1 with ⟨a, ha | ha⟩
    · rw [show p.2 = 2 * (m - a) + 1 by omega, ih (m - a), mul_zero]
    · rw [ha, coeff_invOneSubXSq, ite_eq_right (by rw [Nat.even_iff]; omega), zero_mul]

private lemma coeff_mul_invOneSubXSq_four (f : ℤ⟦X⟧) :
    PowerSeries.coeff 4 (f * invOneSubXSq) =
      PowerSeries.coeff 0 f + PowerSeries.coeff 2 f + PowerSeries.coeff 4 f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b invOneSubXSq)]
  have hr5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  rw [hr5]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  simp only [Nat.reduceSub, coeff_invOneSubXSq]
  norm_num [Nat.even_iff]
  ring

private lemma coeff_zero_invOneSubXSq_pow (k : ℕ) :
    PowerSeries.coeff 0 (invOneSubXSq ^ k) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_invOneSubXSq, one_pow]

private lemma coeff_two_invOneSubXSq_cube :
    PowerSeries.coeff 2 (invOneSubXSq ^ 3) = 3 := by
  have h1 : PowerSeries.coeff 2 invOneSubXSq = 1 := by simp
  have hsq : PowerSeries.coeff 2 (invOneSubXSq ^ 2) = 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a invOneSubXSq * PowerSeries.coeff b invOneSubXSq)]
    have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    rw [hr3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    simp [coeff_invOneSubXSq]
  rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a (invOneSubXSq ^ 2) * PowerSeries.coeff b invOneSubXSq)]
  have hr3 : Finset.range 3 = {0, 1, 2} := by decide
  rw [hr3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have h1odd := coeff_invOneSubXSq_pow_odd 2 0
  have h0 : PowerSeries.coeff 0 (invOneSubXSq ^ 2) = 1 := coeff_zero_invOneSubXSq_pow 2
  simp only [mul_zero, zero_add] at h1odd
  simp [h0, h1odd, hsq, h1]

private lemma reducedWalkCount_bodart_zero (L : ℕ) :
    reducedWalkCount genX genT 8 0 L = if L = 0 then 1 else 0 := by
  rw [reducedWalkCount, pow_zero, one_mul]
  by_cases hL : L = 0
  · subst hL
    have hsing : reducedSkeletons genX genT 0 0 = {fun _ ↦ 0} := by
      ext a
      rw [mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval, altWordEval_zero_eq_one_iff,
        Finset.mem_singleton]
      constructor
      · intro ⟨_, ha0⟩
        funext i; fin_cases i; exact ha0
      · rintro rfl; simp
    rw [ite_eq_left rfl, hsing, Finset.card_singleton]
  · have hemp : reducedSkeletons genX genT 0 L = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨hlen, heval⟩ := mem_reducedSkeletons.mp ha
      rw [altEval_virtHeisenberg_eq_altWordEval, altWordEval_zero_eq_one_iff] at heval
      rw [zero_add, Fin.sum_univ_one] at hlen
      change (a 0).natAbs = L at hlen
      rw [heval, Int.natAbs_zero] at hlen
      exact hL hlen.symm
    rw [ite_eq_right hL, hemp, Finset.card_empty]

private lemma reducedWalkCount_bodart_two_two :
    reducedWalkCount genX genT 8 2 2 = 64 := by
  rw [reducedWalkCount]
  have hsing : reducedSkeletons genX genT 2 2 = {fun _ ↦ 0} := by
    ext a
    rw [mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval, altWordEval_two_eq_one_iff,
      Finset.mem_singleton]
    constructor
    · intro ⟨hlen, hsum, _⟩
      rw [Fin.sum_univ_three] at hlen
      funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · rintro rfl; simp
  rw [hsing, Finset.card_singleton]
  norm_num

private lemma reducedWalkCount_bodart_two_three :
    reducedWalkCount genX genT 8 2 3 = 0 := by
  rw [reducedWalkCount]
  have hemp : reducedSkeletons genX genT 2 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨hlen, heval⟩ := mem_reducedSkeletons.mp ha
    rw [altEval_virtHeisenberg_eq_altWordEval, altWordEval_two_eq_one_iff] at heval
    rw [Fin.sum_univ_three] at hlen
    omega
  rw [hemp, Finset.card_empty, mul_zero]

private lemma reducedWalkCount_bodart_two_four :
    reducedWalkCount genX genT 8 2 4 = 128 := by
  rw [reducedWalkCount]
  let a₁ : Fin 3 → ℤ := ![1, 0, -1]
  let a₂ : Fin 3 → ℤ := ![-1, 0, 1]
  have hne : a₁ ≠ a₂ := fun h ↦ by
    have h0 := congrFun h 0
    simp [a₁, a₂] at h0
  have hpair : reducedSkeletons genX genT 2 4 = {a₁, a₂} := by
    ext a
    rw [mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval, altWordEval_two_eq_one_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hlen, hsum, ha1⟩
      rw [Fin.sum_univ_three] at hlen
      have habs : (a 0).natAbs = 1 := by omega
      rcases Int.natAbs_eq (a 0) with h0 | h0
      · left; funext i; fin_cases i <;> simp [a₁] <;> omega
      · right; funext i; fin_cases i <;> simp [a₂] <;> omega
    · rintro (rfl | rfl) <;> simp [a₁, a₂, Fin.sum_univ_three]
  rw [hpair, Finset.card_pair hne]
  norm_num

private lemma reducedWalkCount_bodart_four_four :
    reducedWalkCount genX genT 8 4 4 = 4096 := by
  rw [reducedWalkCount]
  have hsing : reducedSkeletons genX genT 4 4 = {fun _ ↦ 0} := by
    ext a
    rw [mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval, altWordEval_four_eq_one_iff,
      Finset.mem_singleton]
    constructor
    · intro ⟨hlen, _⟩
      rw [Fin.sum_univ_five] at hlen
      funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · rintro rfl; simp
  rw [hsing, Finset.card_singleton]
  norm_num

/-- Degree-`4` coefficient of `R(X) * (1 - X²)⁻¹` on `VirtHeisenberg` with `bodartMultiset`:
equals `1 + 64 + (128 + 4096) = 4289`. -/
theorem coeff_four_totalReducedSeries_mul_invOneSubXSq :
    PowerSeries.coeff 4 (totalReducedSeries genX genT 8 * invOneSubXSq) = 4289 := by
  rw [coeff_mul_invOneSubXSq_four]
  simp only [coeff_totalReducedSeries]
  have hr1 : Finset.range 1 = {0} := by decide
  have hr3 : Finset.range 3 = {0, 1, 2} := by decide
  have hr5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  have hodd : ∀ k n, Odd k → reducedWalkCount genX genT 8 k n = 0 := by
    intro k n hk
    have h := congrArg (PowerSeries.coeff n) (reducedWalkSeries_bodart_odd_eq_zero 8 hk)
    simpa [coeff_reducedWalkSeries] using h
  rw [hr1, hr3, hr5]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [reducedWalkCount_bodart_zero 0, reducedWalkCount_bodart_zero 2,
    reducedWalkCount_bodart_zero 4, hodd 1 2 ⟨0, rfl⟩, hodd 1 4 ⟨0, rfl⟩, hodd 3 4 ⟨1, rfl⟩,
    reducedWalkCount_bodart_two_two, reducedWalkCount_bodart_two_four,
    reducedWalkCount_bodart_four_four]
  norm_num

/-- Degree-`4` coefficient of `Γ_S(X / (1 + X²)) * (1 + X²)⁻¹` on `VirtHeisenberg` with
`bodartMultiset`: equals `1 + 320 + 4096 = 4417`. -/
theorem coeff_four_greenSeries_bodart_subst_subX_mul_invOneAddXSq :
    PowerSeries.coeff 4 ((Group.multisetGreenSeries bodartMultiset).subst subX * invOneAddXSq) =
      4417 := by
  rw [bodartMultiset_def, coeff_greenSeries_subst_subX_mul_invOneAddXSq]
  have hr5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  have hsum5 : ∀ f : ℕ → ℤ, ∑ k ∈ Finset.range 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
    intro f; rw [hr5]; simp [add_assoc]
  have h1 : reducedWalkSeries genX genT 8 1 = 0 := reducedWalkSeries_bodart_odd_eq_zero 8 ⟨0, rfl⟩
  have h3 : reducedWalkSeries genX genT 8 3 = 0 := reducedWalkSeries_bodart_odd_eq_zero 8 ⟨1, rfl⟩
  rw [hsum5]
  simp only [h1, h3, zero_mul, map_zero, zero_add]
  have ht0 : PowerSeries.coeff 4 (reducedWalkSeries genX genT 8 0 * invOneSubXSq ^ 1) = 1 := by
    rw [pow_one, coeff_mul_invOneSubXSq_four]
    simp only [coeff_reducedWalkSeries, reducedWalkCount_bodart_zero]
    norm_num
  have ht2 : PowerSeries.coeff 4 (reducedWalkSeries genX genT 8 2 * invOneSubXSq ^ 3) = 320 := by
    have h3odd : PowerSeries.coeff 3 (invOneSubXSq ^ 3) = 0 := coeff_invOneSubXSq_pow_odd 3 1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (reducedWalkSeries genX genT 8 2) *
        PowerSeries.coeff b (invOneSubXSq ^ 3)), hsum5]
    rw [coeff_reducedWalkSeries_eq_zero_of_lt genX genT 8 (by decide : 0 < 2),
      coeff_reducedWalkSeries_eq_zero_of_lt genX genT 8 (by decide : 1 < 2),
      h3odd, coeff_reducedWalkSeries, reducedWalkCount_bodart_two_two, coeff_two_invOneSubXSq_cube,
      coeff_reducedWalkSeries, reducedWalkCount_bodart_two_three,
      coeff_reducedWalkSeries, reducedWalkCount_bodart_two_four, coeff_zero_invOneSubXSq_pow 3]
    norm_num
  have ht4 : PowerSeries.coeff 4 (reducedWalkSeries genX genT 8 4 * invOneSubXSq ^ 5) = 4096 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (reducedWalkSeries genX genT 8 4) *
        PowerSeries.coeff b (invOneSubXSq ^ 5)), hsum5]
    rw [coeff_reducedWalkSeries_eq_zero_of_lt genX genT 8 (by decide : 0 < 4),
      coeff_reducedWalkSeries_eq_zero_of_lt genX genT 8 (by decide : 1 < 4),
      coeff_reducedWalkSeries_eq_zero_of_lt genX genT 8 (by decide : 2 < 4),
      coeff_reducedWalkSeries_eq_zero_of_lt genX genT 8 (by decide : 3 < 4),
      coeff_reducedWalkSeries, reducedWalkCount_bodart_four_four, coeff_zero_invOneSubXSq_pow 5]
    norm_num
  rw [ht0, ht2, ht4]
  norm_num

/-- **Section 3.2 erratum counterexample** (`sec3_proof.tex`, line 38): on `VirtHeisenberg` with
`bodartMultiset = {genX, genX⁻¹} + 8 • {genT}`, the unadjusted Bartholdi formula
`R(X) * invOneSubXSq` disagrees with `Γ_S(subX) * invOneAddXSq` already at degree `4`
(`4289 ≠ 4417`, difference `128`). -/
theorem not_totalReducedSeries_mul_invOneSubXSq_eq_subst_subX :
    totalReducedSeries genX genT 8 * invOneSubXSq ≠
      (Group.multisetGreenSeries bodartMultiset).subst subX * invOneAddXSq := by
  intro h
  have hc := congrArg (PowerSeries.coeff 4) h
  rw [coeff_four_totalReducedSeries_mul_invOneSubXSq,
    coeff_four_greenSeries_bodart_subst_subX_mul_invOneAddXSq] at hc
  omega

end VirtHeisenbergSpecialization

end Papers.arxiv_2409_13395
