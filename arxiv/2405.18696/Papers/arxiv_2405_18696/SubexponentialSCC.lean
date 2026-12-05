module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Letter frequency vs factor
   frequency in pure morphic words", arXiv:2405.18696, https://arxiv.org/abs/2405.18696, DOI:
   https://doi.org/10.1016/j.aam.2024.102834. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FactorFrequency

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.OrderOfElement

/-!
# Subexponential Growth and Strongly Connected Component Decompositions

This module proves the reachability, subexponential-growth, and non-branching structural
decomposition for unbounded letters of a pure morphic word whose unbounded letters all have factor
frequency `0`, supporting the $\alpha = 1$ regime of Theorem 1 of Shuo Li,
*Letter frequency vs factor frequency in pure morphic words*
(`factorfrequency.tex`, `arXiv:2405.18696`).

## Main declarations

* `Reach`, `ReachPos`: zero-or-more-step and positive-step letter
  reachability under iterates of a free monoid endomorphism `φ`.
* `letterRank`: number of letters reachable from `a` under `φ`.
* `sccFinset`: the strongly connected component of `u` under `Reach φ`.
* `scc_iterate_decomposition`: when every unbounded letter of `w` has frequency `0`,
  any multiple `m` of `(|A|)!` decomposes `(φ^[m] (of c)).toList` for each `c ∈ sccFinset φ u` as
  `L ++ c :: R` with all letters of `L` and `R` outside `sccFinset φ u`.

## Source correspondence

* `factorfrequency.tex`:
  reachability-rank and strongly connected component non-branching lemmas for the $\alpha = 1$
  regime.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18696

open Filter InfiniteWord

/-! ### 1. Reachability and Letter Rank -/

section Reachability

/-- `Reach φ a c` holds if `c` occurs in `(φ^[n] (FreeMonoid.of a)).toList` for some `n : ℕ`. -/
def Reach {A : Type*} (φ : FreeMonoid A →* FreeMonoid A) (a c : A) : Prop :=
  ∃ n : ℕ, c ∈ (φ^[n] (FreeMonoid.of a)).toList

/-- Definitional expansion of `Reach`. -/
theorem reach_def {A : Type*} (φ : FreeMonoid A →* FreeMonoid A) (a c : A) :
    Reach φ a c = ∃ n : ℕ, c ∈ (φ^[n] (FreeMonoid.of a)).toList := (rfl)

/-- Characterization of `Reach`. -/
@[simp, grind =]
theorem reach_iff {A : Type*} {φ : FreeMonoid A →* FreeMonoid A} {a c : A} :
    Reach φ a c ↔ ∃ n : ℕ, c ∈ (φ^[n] (FreeMonoid.of a)).toList := Iff.rfl

/-- `ReachPos φ a c` holds if `c` occurs in `(φ^[n] (FreeMonoid.of a)).toList` for some `n > 0`. -/
def ReachPos {A : Type*} (φ : FreeMonoid A →* FreeMonoid A) (a c : A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ c ∈ (φ^[n] (FreeMonoid.of a)).toList

/-- Definitional expansion of `ReachPos`. -/
theorem reachPos_def {A : Type*} (φ : FreeMonoid A →* FreeMonoid A) (a c : A) :
    ReachPos φ a c = ∃ n : ℕ, 0 < n ∧ c ∈ (φ^[n] (FreeMonoid.of a)).toList := (rfl)

/-- Characterization of `ReachPos`. -/
@[simp, grind =]
theorem reachPos_iff {A : Type*} {φ : FreeMonoid A →* FreeMonoid A} {a c : A} :
    ReachPos φ a c ↔ ∃ n : ℕ, 0 < n ∧ c ∈ (φ^[n] (FreeMonoid.of a)).toList := Iff.rfl

/-- Reflexivity of `Reach`. -/
theorem reach_refl {A : Type*} (φ : FreeMonoid A →* FreeMonoid A) (a : A) : Reach φ a a :=
  ⟨0, by simp⟩

/-- Transitivity of `Reach`. -/
theorem reach_trans {A : Type*} {φ : FreeMonoid A →* FreeMonoid A} {a b c : A}
    (hab : Reach φ a b) (hbc : Reach φ b c) : Reach φ a c := by
  obtain ⟨m, hm⟩ := hab; obtain ⟨n, hn⟩ := hbc
  exact ⟨m + n, (FreeMonoid.mem_toList_iterate_add φ m n (FreeMonoid.of a) c).mpr ⟨b, hm, hn⟩⟩

/-- Composition of `ReachPos` followed by `Reach`. -/
theorem reachPos_trans_reach {A : Type*} {φ : FreeMonoid A →* FreeMonoid A} {a b c : A}
    (hab : ReachPos φ a b) (hbc : Reach φ b c) : ReachPos φ a c := by
  obtain ⟨m, hm_pos, hm⟩ := hab; obtain ⟨n, hn⟩ := hbc
  exact ⟨m + n, by omega,
    (FreeMonoid.mem_toList_iterate_add φ m n (FreeMonoid.of a) c).mpr ⟨b, hm, hn⟩⟩

/-- Number of letters reachable from `a` under `φ`. -/
noncomputable def letterRank {A : Type*} [Fintype A]
    (φ : FreeMonoid A →* FreeMonoid A) (a : A) : ℕ := by
  classical
  exact (Finset.univ.filter (Reach φ a)).card

/-- Definitional formula for `letterRank`. -/
theorem letterRank_def {A : Type*} [Fintype A]
    (φ : FreeMonoid A →* FreeMonoid A) (a : A) :
    letterRank φ a = (by
      classical
      exact (Finset.univ.filter (Reach φ a)).card) := (rfl)

/-- Every letter has rank at least `1`. -/
theorem letterRank_pos {A : Type*} [Fintype A] (φ : FreeMonoid A →* FreeMonoid A) (a : A) :
    1 ≤ letterRank φ a := by
  classical
  rw [letterRank_def]
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, reach_refl φ a⟩⟩

/-- If `c` is reachable from `a` but `a` is not reachable from `c`, then `c` has strictly smaller
rank than `a`. -/
theorem letterRank_lt_of_reach_not_reach {A : Type*} [Fintype A]
    {φ : FreeMonoid A →* FreeMonoid A} {a c : A} (hac : Reach φ a c) (hca : ¬ Reach φ c a) :
    letterRank φ c < letterRank φ a := by
  classical
  rw [letterRank_def, letterRank_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ x, reach_trans hac hx.2⟩
  · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, reach_refl φ a⟩, fun h ↦ ?_⟩
    rw [Finset.mem_filter] at h; exact hca h.2

end Reachability

/-! ### 2. Subexponential Growth and SCC Decomposition -/

section SubexponentialAndSCC

private noncomputable def letterCountPred {A : Type*} (P : A → Prop) (u : List A) : ℕ := by
  classical
  exact (u.map fun a ↦ if P a then 1 else 0).sum

private lemma letterCountPred_singleton_pos {A : Type*} {P : A → Prop} {a : A} (ha : P a) :
    letterCountPred P [a] = 1 := by
  classical
  simp [letterCountPred, ha]

private lemma letterCountPred_singleton_neg {A : Type*} {P : A → Prop} {a : A} (ha : ¬ P a) :
    letterCountPred P [a] = 0 := by
  classical
  simp [letterCountPred, ha]

private lemma letterCountPred_le_length {A : Type*} (P : A → Prop) (u : List A) :
    letterCountPred P u ≤ u.length := by
  classical
  dsimp only [letterCountPred]
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split_ifs <;> omega

private lemma letterCountPred_add_neg {A : Type*} (P : A → Prop) (u : List A) :
    letterCountPred P u + letterCountPred (fun a ↦ ¬ P a) u = u.length := by
  classical
  dsimp only [letterCountPred]
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte, not_true_eq_false]; omega
    · simp only [ha, ↓reduceIte, not_false_eq_true]; omega

private lemma letterCountPred_append {A : Type*} (P : A → Prop) (u₁ u₂ : List A) :
    letterCountPred P (u₁ ++ u₂) = letterCountPred P u₁ + letterCountPred P u₂ := by
  classical
  simp only [letterCountPred, List.map_append, List.sum_append]

private lemma letterCountPred_iterate_ofList {A : Type*} (P : A → Prop)
    (φ : FreeMonoid A →* FreeMonoid A) (n : ℕ) (u : List A) :
    letterCountPred P (φ^[n] (FreeMonoid.ofList u)).toList =
      (u.map fun a ↦ letterCountPred P (φ^[n] (FreeMonoid.of a)).toList).sum := by
  induction u with
  | nil =>
    classical
    simp [letterCountPred]
  | cons a u ih =>
    rw [FreeMonoid.ofList_cons, iterate_map_mul, FreeMonoid.toList_mul,
      letterCountPred_append, ih, List.map_cons, List.sum_cons]

private lemma letterCountPred_eq_sum_count {A : Type*} [Fintype A] [DecidableEq A]
    (P : A → Prop) (u : List A) :
    letterCountPred P u = ∑ a : A, letterCountPred P [a] * u.count a := by
  induction u with
  | nil =>
    classical
    simp [letterCountPred]
  | cons x u ih =>
    rw [show x :: u = [x] ++ u from rfl, letterCountPred_append, ih]
    have hsplit : (∑ a : A, letterCountPred P [a] * ([x] ++ u).count a) =
        ∑ a : A, (letterCountPred P [a] * u.count a +
          if a = x then letterCountPred P [a] else 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [List.singleton_append, List.count_cons]
      by_cases hax : a = x
      · subst hax; simp [mul_add]
      · have hxa : (x == a) = false := beq_false_of_ne (Ne.symm hax); simp [hax, hxa]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Nat.add_comm]

private lemma boundedLen_iterate_single_unbounded {A : Type*}
    {φ : FreeMonoid A →* FreeMonoid A} {k₁ k₂ : ℕ}
    (hk₁ : ∀ a : A, FreeMonoid.IsBoundedLetter φ a →
      ∀ n : ℕ, (φ^[n] (FreeMonoid.of a)).toList.length ≤ k₁)
    (hk₂ : ∀ a : A, (φ (FreeMonoid.of a)).toList.length ≤ k₂) (n : ℕ) :
    ∀ a : A, FreeMonoid.IsUnboundedLetter φ a →
      letterCountPred (FreeMonoid.IsBoundedLetter φ) (φ^[n] (FreeMonoid.of a)).toList ≤
        k₁ * k₂ * ∑ j ∈ Finset.range n,
          letterCountPred (FreeMonoid.IsUnboundedLetter φ) (φ^[j] (FreeMonoid.of a)).toList := by
  induction n with
  | zero =>
    intro a ha
    have hnb : ¬ FreeMonoid.IsBoundedLetter φ a := by rwa [← FreeMonoid.isUnboundedLetter_def]
    rw [Function.iterate_zero, id_eq, FreeMonoid.toList_of, letterCountPred_singleton_neg hnb]
    exact Nat.zero_le _
  | succ n ih =>
    intro a ha
    rw [Function.iterate_succ_apply, ← FreeMonoid.ofList_toList (φ (FreeMonoid.of a)),
      letterCountPred_iterate_ofList]
    let t := (φ (FreeMonoid.of a)).toList
    have ht_def : (φ (FreeMonoid.of a)).toList = t := rfl
    rw [ht_def]
    have hpt : ∀ c : A,
        letterCountPred (FreeMonoid.IsBoundedLetter φ) (φ^[n] (FreeMonoid.of c)).toList ≤
          k₁ + k₁ * k₂ * ∑ j ∈ Finset.range n,
            letterCountPred (FreeMonoid.IsUnboundedLetter φ)
              (φ^[j] (FreeMonoid.of c)).toList := by
      intro c
      by_cases hc : FreeMonoid.IsBoundedLetter φ c
      · exact ((letterCountPred_le_length _ _).trans (hk₁ c hc n)).trans (Nat.le_add_right _ _)
      · have hcu : FreeMonoid.IsUnboundedLetter φ c := by
          rw [FreeMonoid.isUnboundedLetter_def]; exact hc
        exact (ih c hcu).trans (Nat.le_add_left _ _)
    have hsum_le := List.sum_le_sum fun c (_ : c ∈ t) ↦ hpt c
    have hsum_map : ∀ u : List A,
        (u.map fun c ↦ k₁ + k₁ * k₂ * ∑ j ∈ Finset.range n,
          letterCountPred (FreeMonoid.IsUnboundedLetter φ)
            (φ^[j] (FreeMonoid.of c)).toList).sum =
        u.length * k₁ + k₁ * k₂ * ∑ j ∈ Finset.range n, (u.map fun c ↦
          letterCountPred (FreeMonoid.IsUnboundedLetter φ)
            (φ^[j] (FreeMonoid.of c)).toList).sum := by
      intro u; induction u with
      | nil => simp
      | cons c u ih_u =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih_u,
          Finset.sum_add_distrib, Nat.mul_add, Nat.add_one_mul]; ring
    rw [hsum_map t] at hsum_le
    have hshift : ∀ j : ℕ, (t.map fun c ↦
        letterCountPred (FreeMonoid.IsUnboundedLetter φ) (φ^[j] (FreeMonoid.of c)).toList).sum =
        letterCountPred (FreeMonoid.IsUnboundedLetter φ)
          (φ^[j + 1] (FreeMonoid.of a)).toList := by
      intro j
      rw [← letterCountPred_iterate_ofList, ← ht_def, FreeMonoid.ofList_toList,
        ← Function.iterate_succ_apply]
    simp_rw [hshift] at hsum_le
    have h1 : t.length * k₁ ≤ k₁ * k₂ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k₁ (hk₂ a)
    have ha0 : letterCountPred (FreeMonoid.IsUnboundedLetter φ)
        (φ^[0] (FreeMonoid.of a)).toList = 1 := by
      rw [Function.iterate_zero, id_eq, FreeMonoid.toList_of]
      exact letterCountPred_singleton_pos ha
    have hsum_succ :
        ∑ j ∈ Finset.range (n + 1),
          letterCountPred (FreeMonoid.IsUnboundedLetter φ) (φ^[j] (FreeMonoid.of a)).toList =
          1 + ∑ j ∈ Finset.range n,
            letterCountPred (FreeMonoid.IsUnboundedLetter φ)
              (φ^[j + 1] (FreeMonoid.of a)).toList := by
      rw [Finset.sum_range_succ', ha0, Nat.add_comm]
    rw [hsum_succ, Nat.mul_add, Nat.mul_one]; omega

private lemma tendsto_unboundedLen_div_sum {A : Type*} [Finite A] {w : ℕ → A}
    {φ : FreeMonoid A →* FreeMonoid A} (hw : IsPureMorphicWith w φ)
    (hunb : ∀ a : A, FreeMonoid.IsUnboundedLetter φ a → HasFactorFrequency w [a] 0) :
    let b := (isPureMorphicWith_iff.mp hw).2.choose
    let s : ℕ → ℕ := fun n ↦
      letterCountPred (FreeMonoid.IsUnboundedLetter φ) (φ^[n] (FreeMonoid.of b)).toList
    let T : ℕ → ℕ := fun n ↦ ∑ j ∈ Finset.range n, s j
    Tendsto (fun n : ℕ ↦ (s n : ℝ) / (T n : ℝ)) atTop (nhds 0) ∧
      ∀ p : ℕ, 1 ≤ p → ∀ᶠ n in atTop, (T (n + p) : ℝ) < (3 / 2 : ℝ) * (T n : ℝ) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  intro b s T
  have hφ := (isPureMorphicWith_iff.mp hw).1
  obtain ⟨v₀, hv₀, hb, hpref⟩ := (isPureMorphicWith_iff.mp hw).2.choose_spec
  have hb_unb : FreeMonoid.IsUnboundedLetter φ b := isUnboundedLetter_of_prolongable hφ hv₀ hb
  let ℓ : ℕ → ℕ := fun n ↦ (φ^[n] (FreeMonoid.of b)).toList.length
  have hℓ_pos : ∀ n : ℕ, 0 < ℓ n := fun n ↦
    Nat.lt_of_lt_of_le Nat.zero_lt_one (by
      simpa only [Function.iterate_zero, id_eq, FreeMonoid.toList_of, List.length_singleton]
        using hφ.iterate_length_mono (FreeMonoid.of b) (Nat.zero_le n))
  have hℓ_top : Tendsto ℓ atTop atTop := FreeMonoid.IsUnboundedLetter.tendsto_length hφ hb_unb
  have hs_div_ℓ : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (ℓ n : ℝ)) atTop (nhds 0) := by
    have hsum : Tendsto (fun n : ℕ ↦
        ∑ a : A, (letterCountPred (FreeMonoid.IsUnboundedLetter φ) [a] : ℝ) *
          windowFrequency [a] w (ℓ n)) atTop (nhds 0) := by
      have heach : ∀ a ∈ (Finset.univ : Finset A), Tendsto (fun n : ℕ ↦
          (letterCountPred (FreeMonoid.IsUnboundedLetter φ) [a] : ℝ) *
            windowFrequency [a] w (ℓ n)) atTop (nhds 0) := fun a _ ↦ by
        by_cases ha : FreeMonoid.IsUnboundedLetter φ a
        · simp only [letterCountPred_singleton_pos ha, Nat.cast_one, one_mul]
          exact (hasFactorFrequency_iff.mp (hunb a ha)).comp hℓ_top
        · simp only [letterCountPred_singleton_neg ha, Nat.cast_zero, zero_mul]
          exact tendsto_const_nhds
      simpa using tendsto_finsetSum Finset.univ heach
    refine hsum.congr fun n ↦ ?_
    have hsn : s n = ∑ a : A, letterCountPred (FreeMonoid.IsUnboundedLetter φ) [a] *
        windowOccCount [a] w (ℓ n) := by
      dsimp only [s]; rw [letterCountPred_eq_sum_count]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hpref n, ← wordOccurrenceCount_singleton, ← windowOccCount_singleton]
    rw [hsn, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Nat.cast_mul, windowFrequency_def, mul_div_assoc]
  obtain ⟨k₁, _, hk₁⟩ := FreeMonoid.exists_bounded_length_lt φ
  let k₂ : ℕ := Finset.univ.sup (fun a ↦ (φ (FreeMonoid.of a)).toList.length)
  have hb_bound : ∀ n : ℕ,
      letterCountPred (FreeMonoid.IsBoundedLetter φ) (φ^[n] (FreeMonoid.of b)).toList ≤
        k₁ * k₂ * T n :=
    fun n ↦ boundedLen_iterate_single_unbounded (fun a ha m ↦ (hk₁ a ha m).le)
      (fun a ↦ Finset.le_sup (f := fun a ↦ (φ (FreeMonoid.of a)).toList.length)
        (Finset.mem_univ a)) n b hb_unb
  have hs0 : s 0 = 1 := by
    dsimp only [s]; rw [Function.iterate_zero, id_eq, FreeMonoid.toList_of]
    exact letterCountPred_singleton_pos hb_unb
  have hT_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ T n := fun n hn ↦
    hs0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn)
  have hs_div_T : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (T n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ ↦ (2 * ((k₁ * k₂ : ℕ) : ℝ)) * ((s n : ℝ) / (ℓ n : ℝ)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using hs_div_ℓ.const_mul (2 * ((k₁ * k₂ : ℕ) : ℝ))
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hhi
    filter_upwards [hs_div_ℓ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hlt hn1
    have hℓr : (0 : ℝ) < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ_pos n)
    have hTr : (0 : ℝ) < (T n : ℝ) := Nat.cast_pos.mpr (hT_pos n hn1)
    have hlen_eq : ℓ n = letterCountPred (FreeMonoid.IsBoundedLetter φ)
        (φ^[n] (FreeMonoid.of b)).toList + s n := by
      have hneg : (fun a ↦ ¬ FreeMonoid.IsBoundedLetter φ a) =
          FreeMonoid.IsUnboundedLetter φ := by ext a; rw [FreeMonoid.isUnboundedLetter_def]
      dsimp only [ℓ, s]; rw [← letterCountPred_add_neg (FreeMonoid.IsBoundedLetter φ), hneg]
    have hℓ_le : (ℓ n : ℝ) ≤ ((k₁ * k₂ : ℕ) : ℝ) * (T n : ℝ) + (s n : ℝ) := by
      exact_mod_cast (show ℓ n ≤ k₁ * k₂ * T n + s n by
        rw [hlen_eq]; exact Nat.add_le_add_right (hb_bound n) _)
    have hs_le_half : 2 * (s n : ℝ) ≤ (ℓ n : ℝ) := by rw [div_lt_iff₀ hℓr] at hlt; linarith
    have hℓ_le2 : (ℓ n : ℝ) ≤ 2 * ((k₁ * k₂ : ℕ) : ℝ) * (T n : ℝ) := by linarith
    rw [div_le_iff₀ hTr]
    calc (s n : ℝ) = ((s n : ℝ) / (ℓ n : ℝ)) * (ℓ n : ℝ) := by field_simp [hℓr.ne']
      _ ≤ ((s n : ℝ) / (ℓ n : ℝ)) * (2 * ((k₁ * k₂ : ℕ) : ℝ) * (T n : ℝ)) :=
          mul_le_mul_of_nonneg_left hℓ_le2 (div_nonneg (Nat.cast_nonneg _) hℓr.le)
      _ = 2 * ((k₁ * k₂ : ℕ) : ℝ) * ((s n : ℝ) / (ℓ n : ℝ)) * (T n : ℝ) := by ring
  refine ⟨hs_div_T, fun p _ ↦ ?_⟩
  have hstep : Tendsto (fun n : ℕ ↦ (T (n + 1) : ℝ) / (T n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (s n : ℝ) / (T n : ℝ)) atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hs_div_T
    refine h1.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hTr : (0 : ℝ) < (T n : ℝ) := Nat.cast_pos.mpr (hT_pos n hn)
    dsimp only; rw [show T (n + 1) = T n + s n from Finset.sum_range_succ s n]
    push_cast; field_simp [hTr.ne']
  have hprod_eq : ∀ q n : ℕ, 1 ≤ n →
      (∏ j ∈ Finset.range q, ((T (n + j + 1) : ℝ) / (T (n + j) : ℝ))) =
        (T (n + q) : ℝ) / (T n : ℝ) := fun q n hn ↦ by
    induction q with
    | zero => simp [(Nat.cast_pos.mpr (hT_pos n hn)).ne']
    | succ q ih_q =>
      rw [Finset.prod_range_succ, ih_q, ← Nat.add_assoc]
      have hTnq : (0 : ℝ) < (T (n + q) : ℝ) := Nat.cast_pos.mpr (hT_pos (n + q) (by omega))
      have hTn : (0 : ℝ) < (T n : ℝ) := Nat.cast_pos.mpr (hT_pos n hn)
      field_simp [hTnq.ne', hTn.ne']
  have hprod : Tendsto (fun n : ℕ ↦ (T (n + p) : ℝ) / (T n : ℝ)) atTop (nhds 1) := by
    have hp_lim : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range p, ((T (n + j + 1) : ℝ) / (T (n + j) : ℝ))) atTop (nhds 1) := by
      have heach : ∀ j ∈ Finset.range p,
          Tendsto (fun n : ℕ ↦ (T (n + j + 1) : ℝ) / (T (n + j) : ℝ)) atTop (nhds 1) :=
        fun j _ ↦ (hstep.comp (tendsto_add_atTop_nat j)).congr fun _ ↦ rfl
      simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range p) heach
    exact hp_lim.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ hprod_eq p n hn)
  filter_upwards [hprod.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
    eventually_ge_atTop 1] with n hlt hn1
  exact (div_lt_iff₀ (Nat.cast_pos.mpr (hT_pos n hn1))).mp hlt

private lemma count_map_ofList_ge {A : Type*} [DecidableEq A]
    (ψ : FreeMonoid A →* FreeMonoid A) (l : List A) (u : A) :
    l.count u * (ψ (FreeMonoid.of u)).toList.count u ≤
      (ψ (FreeMonoid.ofList l)).toList.count u := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.toList_mul, List.count_append, List.count_cons]
    by_cases hau : a = u <;> simp [hau, Nat.add_one_mul] <;> omega

private lemma count_iterate_le_one {A : Type*} [Finite A] [DecidableEq A] {w : ℕ → A}
    {φ : FreeMonoid A →* FreeMonoid A} (hw : IsPureMorphicWith w φ)
    (hunb : ∀ a : A, FreeMonoid.IsUnboundedLetter φ a → HasFactorFrequency w [a] 0)
    {u : A} (hbu : Reach φ (isPureMorphicWith_iff.mp hw).2.choose u)
    (hu : FreeMonoid.IsUnboundedLetter φ u) {p : ℕ} (hp : 1 ≤ p) :
    (φ^[p] (FreeMonoid.of u)).toList.count u ≤ 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  by_contra hgt; push Not at hgt
  have hge2 : 2 ≤ (φ^[p] (FreeMonoid.of u)).toList.count u := hgt
  obtain ⟨k₀, hk₀⟩ := hbu
  have hpow : ∀ m : ℕ, 2 ^ m ≤ (φ^[m * p] (FreeMonoid.of u)).toList.count u := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_one_mul, Nat.add_comm (m * p) p, Function.iterate_add_apply,
        ← FreeMonoid.ofList_toList (φ^[m * p] (FreeMonoid.of u)), ← FreeMonoid.iterHom_apply]
      have h1 := count_map_ofList_ge (FreeMonoid.iterHom φ p)
        (φ^[m * p] (FreeMonoid.of u)).toList u
      rw [FreeMonoid.iterHom_apply] at h1
      calc 2 ^ (m + 1) = 2 ^ m * 2 := by ring
        _ ≤ (φ^[m * p] (FreeMonoid.of u)).toList.count u *
              (φ^[p] (FreeMonoid.of u)).toList.count u := Nat.mul_le_mul ih hge2
        _ ≤ _ := h1
  let b := (isPureMorphicWith_iff.mp hw).2.choose
  let s : ℕ → ℕ := fun n ↦
    letterCountPred (FreeMonoid.IsUnboundedLetter φ) (φ^[n] (FreeMonoid.of b)).toList
  let T : ℕ → ℕ := fun n ↦ ∑ j ∈ Finset.range n, s j
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_unboundedLen_div_sum hw hunb).2 p hp)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hk₀
  have hs_ge : ∀ m : ℕ, 2 ^ m ≤ s (k₀ + m * p) := fun m ↦ by
    have hcount_le_s : (φ^[k₀ + m * p] (FreeMonoid.of b)).toList.count u ≤ s (k₀ + m * p) := by
      dsimp only [s]; rw [letterCountPred_eq_sum_count]
      have h1 := Finset.single_le_sum (f := fun a : A ↦
          letterCountPred (FreeMonoid.IsUnboundedLetter φ) [a] *
            (φ^[k₀ + m * p] (FreeMonoid.of b)).toList.count a)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      rwa [letterCountPred_singleton_pos hu, one_mul] at h1
    have hsub : (φ^[m * p] (FreeMonoid.of u)).toList.count u ≤
        (φ^[k₀ + m * p] (FreeMonoid.of b)).toList.count u := by
      rw [Nat.add_comm k₀ (m * p), Function.iterate_add_apply,
        ← FreeMonoid.ofList_toList (φ^[k₀] (FreeMonoid.of b)), hl,
        FreeMonoid.ofList_append, FreeMonoid.ofList_cons, iterate_map_mul,
        iterate_map_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
        List.count_append, List.count_append]
      omega
    exact (hpow m).trans (hsub.trans hcount_le_s)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge N
  have hT_grow : ∀ j : ℕ,
      (T (k₀ + (m₀ + j) * p) : ℝ) ≤ (3 / 2 : ℝ) ^ j * (T (k₀ + m₀ * p) : ℝ) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hidx : k₀ + (m₀ + (j + 1)) * p = (k₀ + (m₀ + j) * p) + p := by ring
      have hstep := hN (k₀ + (m₀ + j) * p) (by
        calc N ≤ m₀ := hm₀
          _ ≤ (m₀ + j) * p := Nat.le_trans (Nat.le_add_right m₀ j) (Nat.le_mul_of_pos_right _ hp)
          _ ≤ k₀ + (m₀ + j) * p := Nat.le_add_left _ _)
      rw [hidx, pow_succ']
      calc (T (k₀ + (m₀ + j) * p + p) : ℝ)
          ≤ (3 / 2 : ℝ) * (T (k₀ + (m₀ + j) * p) : ℝ) := hstep.le
        _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ j * (T (k₀ + m₀ * p) : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ j * (T (k₀ + m₀ * p) : ℝ) := by ring
  have hcontra : ∀ j : ℕ, (4 / 3 : ℝ) ^ j ≤
      ((3 / 2 : ℝ) * (T (k₀ + m₀ * p) : ℝ)) / (2 : ℝ) ^ m₀ := fun j ↦ by
    have hsT : s (k₀ + (m₀ + j) * p) ≤ T (k₀ + (m₀ + j + 1) * p) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by rw [Nat.add_one_mul]; omega))
    have hreal : (2 : ℝ) ^ (m₀ + j) ≤ (3 / 2 : ℝ) ^ (j + 1) * (T (k₀ + m₀ * p) : ℝ) := by
      have h1 : ((2 ^ (m₀ + j) : ℕ) : ℝ) ≤ (T (k₀ + (m₀ + j + 1) * p) : ℝ) := by
        exact_mod_cast (hs_ge (m₀ + j)).trans hsT
      push_cast at h1; rw [Nat.add_assoc m₀ j 1] at h1; exact h1.trans (hT_grow (j + 1))
    rw [pow_add, pow_succ'] at hreal
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (show (4 / 3 : ℝ) ^ j * (2 : ℝ) ^ m₀ * (3 / 2 : ℝ) ^ j ≤
          ((3 / 2 : ℝ) * (T (k₀ + m₀ * p) : ℝ)) * (3 / 2 : ℝ) ^ j by
        calc (4 / 3 : ℝ) ^ j * (2 : ℝ) ^ m₀ * (3 / 2 : ℝ) ^ j
            = (2 : ℝ) ^ m₀ * ((4 / 3 : ℝ) * (3 / 2 : ℝ)) ^ j := by rw [mul_pow]; ring
          _ = (2 : ℝ) ^ m₀ * (2 : ℝ) ^ j := by norm_num
          _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ j * (T (k₀ + m₀ * p) : ℝ) := hreal
          _ = ((3 / 2 : ℝ) * (T (k₀ + m₀ * p) : ℝ)) * (3 / 2 : ℝ) ^ j := by ring)
      (by positivity : (0 : ℝ) ≤ ((3 / 2 : ℝ) ^ j)⁻¹)
    simpa [mul_assoc, mul_inv_cancel₀ (by positivity : (3 / 2 : ℝ) ^ j ≠ 0)] using hmul
  have hlim := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
  obtain ⟨j, hj⟩ := (hlim.eventually
    (eventually_gt_atTop (((3 / 2 : ℝ) * (T (k₀ + m₀ * p) : ℝ)) / (2 : ℝ) ^ m₀))).exists
  linarith [hcontra j]

/-- The strongly connected component of `u` under `Reach φ`. -/
noncomputable def sccFinset {A : Type*} [Fintype A]
    (φ : FreeMonoid A →* FreeMonoid A) (u : A) : Finset A := by
  classical
  exact Finset.univ.filter fun c ↦ Reach φ u c ∧ Reach φ c u

/-- Definitional formula for `sccFinset`. -/
theorem sccFinset_def {A : Type*} [Fintype A]
    (φ : FreeMonoid A →* FreeMonoid A) (u : A) :
    sccFinset φ u = (by
      classical
      exact Finset.univ.filter fun c ↦ Reach φ u c ∧ Reach φ c u) := (rfl)

/-- Membership characterization for `sccFinset`. -/
@[simp, grind =]
theorem mem_sccFinset_iff {A : Type*} [Fintype A]
    {φ : FreeMonoid A →* FreeMonoid A} {u c : A} :
    c ∈ sccFinset φ u ↔ Reach φ u c ∧ Reach φ c u := by
  classical
  simp only [sccFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma list_exists_two_of_filter_ge_two {α : Type*} {P : α → Bool} {l : List α}
    (h : 2 ≤ (l.filter P).length) :
    ∃ d₁ d₂ : α, ∃ s₁ s₂ s₃ : List α,
      P d₁ = true ∧ P d₂ = true ∧ l = s₁ ++ d₁ :: s₂ ++ d₂ :: s₃ := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.filter_cons] at h
    cases hPa : P a with
    | true =>
      simp only [hPa, ↓reduceIte, List.length_cons] at h
      have hne : l.filter P ≠ [] := List.length_pos_iff.mp (by omega)
      obtain ⟨d₂, hd₂⟩ := List.exists_mem_of_ne_nil (l.filter P) hne
      rw [List.mem_filter] at hd₂; obtain ⟨s₂, s₃, hs⟩ := List.append_of_mem hd₂.1
      exact ⟨a, d₂, [], s₂, s₃, hPa, hd₂.2, by simpa using congrArg (a :: ·) hs⟩
    | false =>
      simp only [hPa, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨d₁, d₂, s₁, s₂, s₃, h1, h2, hl⟩ := ih h
      exact ⟨d₁, d₂, a :: s₁, s₂, s₃, h1, h2, by simp [hl]⟩

private lemma list_filter_flatMap_eq_of_nil {α : Type*} (l : List α) (f : α → List α)
    (P : α → Bool) (h0 : ∀ x ∈ l, P x = false → (f x).filter P = []) :
    (l.flatMap f).filter P = (l.filter P).flatMap (fun x ↦ (f x).filter P) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.filter_append, List.filter_cons,
      ih fun x hx ↦ h0 x (List.mem_cons_of_mem _ hx)]
    cases hPa : P a <;> simp [hPa, h0]

/-- When every unbounded letter under `φ` has frequency `0` in a pure morphic word `w`, any
multiple `m` of `(|A|)!` returns each letter `c ∈ sccFinset φ u` once inside `(φ^[m] (of c))`,
surrounded by letters strictly outside `sccFinset φ u`. -/
theorem scc_iterate_decomposition {A : Type*} [Fintype A] {w : ℕ → A}
    {φ : FreeMonoid A →* FreeMonoid A} (hw : IsPureMorphicWith w φ)
    (hunb : ∀ a : A, FreeMonoid.IsUnboundedLetter φ a → HasFactorFrequency w [a] 0)
    {u : A} (hbu : Reach φ (isPureMorphicWith_iff.mp hw).2.choose u)
    (hu : FreeMonoid.IsUnboundedLetter φ u) (hpos : ReachPos φ u u)
    {m : ℕ} (hm_dvd : (Fintype.card A).factorial ∣ m) :
    ∀ c ∈ sccFinset φ u, ∃ L R : List A,
      (φ^[m] (FreeMonoid.of c)).toList = L ++ c :: R ∧
        (∀ x ∈ L, x ∉ sccFinset φ u) ∧ (∀ x ∈ R, x ∉ sccFinset φ u) := by
  classical
  let C := sccFinset φ u
  have memC : ∀ c, c ∈ C ↔ Reach φ u c ∧ Reach φ c u := fun c ↦ mem_sccFinset_iff
  have hC_unb : ∀ c ∈ C, Reach φ (isPureMorphicWith_iff.mp hw).2.choose c ∧
      FreeMonoid.IsUnboundedLetter φ c := fun c hc ↦ by
    have hmem := (memC c).mp hc; obtain ⟨n, hn⟩ := hmem.2
    exact ⟨reach_trans hbu hmem.1, FreeMonoid.isUnboundedLetter_of_mem_iterate hu hn⟩
  have hC_ge_one : ∀ c ∈ C,
      1 ≤ ((φ (FreeMonoid.of c)).toList.filter fun x ↦ decide (x ∈ C)).length := fun c hc ↦ by
    have hmem := (memC c).mp hc
    have hpos_c : ReachPos φ c u := by
      by_cases hcu : c = u
      · exact hcu ▸ hpos
      · obtain ⟨k, hk⟩ := hmem.2
        exact ⟨k, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; exact hcu hk.symm, hk⟩
    obtain ⟨k, _, hk⟩ := hpos_c
    rw [show k = 1 + (k - 1) by omega, FreeMonoid.mem_toList_iterate_add] at hk
    obtain ⟨d, hd₁, hd₂⟩ := hk
    have hd_C : d ∈ C := (memC d).mpr ⟨reach_trans hmem.1 ⟨1, by simpa using hd₁⟩, ⟨k - 1, hd₂⟩⟩
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem
      (List.mem_filter.mpr ⟨by simpa using hd₁, decide_eq_true hd_C⟩))
  have hC_le_one : ∀ c ∈ C,
      ((φ (FreeMonoid.of c)).toList.filter fun x ↦ decide (x ∈ C)).length ≤ 1 := fun c hc ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨d₁, d₂, s₁, s₂, s₃, hd₁, hd₂, hsplit⟩ := list_exists_two_of_filter_ge_two hgt
    rw [decide_eq_true_eq] at hd₁ hd₂
    obtain ⟨m₁, hm₁⟩ := reach_trans ((memC d₁).mp hd₁).2 ((memC c).mp hc).1
    obtain ⟨m₂, hm₂⟩ := reach_trans ((memC d₂).mp hd₂).2 ((memC c).mp hc).1
    let n := m₁ + 1 + m₂
    have hcount1 : 1 ≤ (φ^[n] (FreeMonoid.of d₁)).toList.count c := by
      rw [List.one_le_count_iff, show n = m₁ + (1 + m₂) by omega, FreeMonoid.mem_toList_iterate_add]
      exact ⟨c, hm₁, (FreeMonoid.mem_toList_iterate_add _ _ _ _ _).mpr ⟨d₂, by simp [hsplit], hm₂⟩⟩
    have hcount2 : 1 ≤ (φ^[n] (FreeMonoid.of d₂)).toList.count c := by
      rw [List.one_le_count_iff, show n = m₂ + (1 + m₁) by omega, FreeMonoid.mem_toList_iterate_add]
      exact ⟨c, hm₂, (FreeMonoid.mem_toList_iterate_add _ _ _ _ _).mpr ⟨d₁, by simp [hsplit], hm₁⟩⟩
    have hcount_tot : 2 ≤ (φ^[1 + n] (FreeMonoid.of c)).toList.count c := by
      rw [Nat.add_comm 1 n, Function.iterate_add_apply, Function.iterate_one,
        ← FreeMonoid.ofList_toList (φ (FreeMonoid.of c)), hsplit]
      simp only [FreeMonoid.ofList_append, FreeMonoid.ofList_cons, iterate_map_mul,
        FreeMonoid.toList_mul, List.count_append]
      omega
    have hle := count_iterate_le_one hw hunb (hC_unb c hc).1 (hC_unb c hc).2 (by omega : 1 ≤ 1 + n)
    omega
  have hC_eq_one : ∀ c ∈ C,
      ((φ (FreeMonoid.of c)).toList.filter fun x ↦ decide (x ∈ C)).length = 1 := fun c hc ↦
    le_antisymm (hC_le_one c hc) (hC_ge_one c hc)
  let nextVal : C → A := fun c ↦
    ((φ (FreeMonoid.of c.1)).toList.filter fun x ↦ decide (x ∈ C))[0]'(by
      rw [hC_eq_one c.1 c.2]; exact Nat.zero_lt_one)
  have hnextMem : ∀ c : C, nextVal c ∈ C := fun c ↦ by
    have hmem := List.getElem_mem
      (l := (φ (FreeMonoid.of c.1)).toList.filter fun x ↦ decide (x ∈ C))
      (n := 0) (by rw [hC_eq_one c.1 c.2]; exact Nat.zero_lt_one)
    exact decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
  let next : C → C := fun c ↦ ⟨nextVal c, hnextMem c⟩
  have hnext_eq : ∀ c : C,
      ((φ (FreeMonoid.of c.1)).toList.filter fun x ↦ decide (x ∈ C)) = [(next c).1] := fun c ↦ by
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hC_eq_one c.1 c.2)
    have h0 : x = nextVal c := by dsimp only [nextVal]; simp [hx]
    change _ = [nextVal c]; rw [← h0]; exact hx
  have hnext_surj : Function.Surjective next := fun d ↦ by
    have hd_mem := (memC d.1).mp d.2
    have hpos_d : ReachPos φ u d.1 := by
      by_cases hdu : u = d.1
      · exact hdu ▸ hpos
      · obtain ⟨k, hk⟩ := hd_mem.1
        exact ⟨k, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; exact hdu hk.symm, hk⟩
    obtain ⟨k, _, hk⟩ := hpos_d
    rw [show k = (k - 1) + 1 by omega, FreeMonoid.mem_toList_iterate_add] at hk
    obtain ⟨c, hc₁, hc₂⟩ := hk
    have hc_C : c ∈ C := (memC c).mpr ⟨⟨k - 1, hc₁⟩, reach_trans ⟨1, by simpa using hc₂⟩ hd_mem.2⟩
    refine ⟨⟨c, hc_C⟩, Subtype.ext ?_⟩
    have hd_filt : d.1 ∈ ((φ (FreeMonoid.of c)).toList.filter fun x ↦ decide (x ∈ C)) :=
      List.mem_filter.mpr ⟨by simpa using hc₂, decide_eq_true d.2⟩
    rw [hnext_eq ⟨c, hc_C⟩, List.mem_singleton] at hd_filt; exact hd_filt.symm
  let σ : Equiv.Perm C :=
    Equiv.ofBijective next ⟨Finite.injective_iff_surjective.mpr hnext_surj, hnext_surj⟩
  have hσ_pow : σ ^ m = 1 := by
    have hcard_le : Fintype.card C ≤ Fintype.card A := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ C
    have hdvd : Fintype.card (Equiv.Perm C) ∣ m := by
      rw [Fintype.card_perm]; exact (Nat.factorial_dvd_factorial hcard_le).trans hm_dvd
    obtain ⟨k, hk⟩ := hdvd; rw [hk, pow_mul, pow_card_eq_one, one_pow]
  have hiter_filt : ∀ k : ℕ, ∀ c : C,
      ((φ^[k] (FreeMonoid.of c.1)).toList.filter fun x ↦ decide (x ∈ C)) =
        [((σ ^ k) c).1] := fun k ↦ by
    induction k with
    | zero => intro c; simp [c.2]
    | succ k ih =>
      intro c
      rw [Function.iterate_succ_apply', ← FreeMonoid.ofList_toList (φ^[k] (FreeMonoid.of c.1)),
        ← FreeMonoid.iterHom_apply, FreeMonoid.toList_map_ofList, FreeMonoid.iterHom_apply]
      have h0 : ∀ x ∈ (φ^[k] (FreeMonoid.of c.1)).toList, decide (x ∈ C) = false →
          ((φ (FreeMonoid.of x)).toList.filter fun y ↦ decide (y ∈ C)) = [] := fun x hx hnx ↦ by
        rw [List.filter_eq_nil_iff]
        intro y hy; rw [decide_eq_true_eq]; intro hyC
        have hx_C : x ∈ C := (memC x).mpr
          ⟨reach_trans ((memC c.1).mp c.2).1 ⟨k, hx⟩,
            reach_trans ⟨1, by simpa using hy⟩ ((memC y).mp hyC).2⟩
        simp [hx_C] at hnx
      rw [list_filter_flatMap_eq_of_nil _ _ _ h0, ih c, List.flatMap_singleton,
        hnext_eq ((σ ^ k) c), pow_succ', Equiv.Perm.mul_apply]
      rfl
  intro c hc
  have hm := hiter_filt m ⟨c, hc⟩; rw [hσ_pow, Equiv.Perm.one_apply] at hm
  obtain ⟨L, R, hLR⟩ := List.append_of_mem (List.mem_filter.mp (hm ▸ List.mem_singleton_self c)).1
  have hfilt_LR : ((L ++ c :: R).filter fun x ↦ decide (x ∈ C)) = [c] := hLR ▸ hm
  have hcC : c ∈ C := hc
  simp only [List.filter_append, List.filter_cons, decide_eq_true_eq, hcC, ↓reduceIte] at hfilt_LR
  have hlen_filt : (L.filter fun x ↦ decide (x ∈ C)).length +
      (R.filter fun x ↦ decide (x ∈ C)).length + 1 = 1 := by
    have hlen := congrArg List.length hfilt_LR
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
  have hL_len : (L.filter fun x ↦ decide (x ∈ C)).length = 0 := by omega
  have hR_len : (R.filter fun x ↦ decide (x ∈ C)).length = 0 := by omega
  have hL0 := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hL_len)
  have hR0 := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hR_len)
  exact ⟨L, R, hLR, fun x hx ↦ by simpa only [decide_eq_true_eq] using hL0 x hx,
    fun x hx ↦ by simpa only [decide_eq_true_eq] using hR0 x hx⟩

end SubexponentialAndSCC

end Papers.arxiv_2405_18696
