module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darsana N, S. S. Rout, "Zeros and $S$-units
   in sums of terms of recurrence sequences in function fields", arXiv:2408.09448,
   https://arxiv.org/abs/2408.09448. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2408_09448.ThreeRecurrencePartition
public import Mathlib.FieldTheory.RatFunc.Defs

/-!
# Theorem 2.2 and Three-Term Remarks (Theorem 2.2, Remarks 2.3, 5.4, and 5.5)

This module completes the formalization of `U_n + V_m + W_ℓ = 0` (`\eqref{eq22}`) under
three-term non-cancellation `a_i α_i^n + b_j β_j^m + c_k γ_k^ℓ ≠ 0` (`\eqref{eq11}`), proving
the forward dichotomy `theorem2_three_recurrence_sum_dichotomy` (via Propositions 5.2–5.3), the
exact bidirectional characterization `theorem2_three_recurrence_iff`, and Remarks 2.3, 5.4, and
5.5 of Darsana N and S. S. Rout, *"Zeros and $S$-units in sums of terms of recurrence sequences in
function fields"* (`arXiv:2408.09448v2`), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.09448».theorem2_three_recurrence_sum_dichotomy`: forward dichotomy of
  Theorem 2.2 (`\label{thm2}`).
* `Papers.«arxiv-2408.09448».theorem2_three_recurrence_iff`: exact `↔` equivalence between
  unbounded solutions to `\eqref{eq22}` + `\eqref{eq11}` and `ThreeRecurrenceInfiniteFamily`.
* `Papers.«arxiv-2408.09448».remark2_3_threeTerm_cancellation_example`: repaired Remark 2.3
  (`\label{rem3}`) exhibiting an infinite diagonal family violating `\eqref{eq11}`.
* `Papers.«arxiv-2408.09448».remark4_pairwise_mulIndep_bound`,
  `Papers.«arxiv-2408.09448».remark4_all_cross_mulIndep_bound`: Remark 5.4 (`\label{rem1}`) for
  pairwise multiplicatively independent characteristic roots.
* `Papers.«arxiv-2408.09448».remark5_mulDep_equal_step_family`,
  `Papers.«arxiv-2408.09448».remark5_mulDep_scaled_step_family`: Remark 5.5 (`\label{rem2}`) for
  multiplicatively dependent three-term subsums.

## Source correspondence

* `main.tex` (`arXiv:2408.09448v2`):
  * Section 2, Theorem 2.2 (`\label{thm2}`) and Subsection 5.1:
    `theorem2_three_recurrence_sum_dichotomy`, `theorem2_three_recurrence_iff`.
  * Section 2, Remark 2.3 (`\label{rem3}`): `remark2_3_threeTerm_cancellation_example`.
  * Section 5, Remark 5.4 (`\label{rem1}`): `remark4_pairwise_mulIndep_bound`,
    `remark4_all_cross_mulIndep_bound`.
  * Section 5, Remark 5.5 (`\label{rem2}`): `remark5_mulDep_equal_step_family`,
    `remark5_mulDep_scaled_step_family`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2408_09448

/-! ### 1. Forward dichotomy of Theorem 2 (`\label{thm2}`) -/

section Theorem2Forward

private theorem choose_bm_mono_thm2 {k L : Type*} [Field k] [Field L] [Algebra k L]
    (S : Finset (Place k L)) {m N : ℕ} (hm : m ≤ N + 1) :
    (Nat.choose (m - 1) 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2)) ≤
      ((Nat.choose N 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2))) : ℕ) : ℤ) := by
  have hch : Nat.choose (m - 1) 2 ≤ Nat.choose N 2 := Nat.choose_le_choose 2 (by omega)
  have hg : (0 : ℤ) ≤ (S.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2) := by
    have hs : (0 : ℤ) ≤ S.card := Nat.cast_nonneg _
    have hm0 : (0 : ℤ) ≤ max 0 (2 * (genus k L : ℤ) - 2) := le_max_left _ _
    omega
  have hcast : ((Nat.choose N 2 *
      (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2))) : ℕ) : ℤ) =
      (Nat.choose N 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k L : ℤ) - 2)) := by
    simp only [Nat.cast_mul, Nat.cast_add]
    congr 1
    rw [Int.toNat_of_nonneg (le_max_left _ _)]
  rw [hcast]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hch) hg

private theorem two_recurrence_add_const_dichotomy {k L : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ)
    (hα_nc : ∀ i, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j, (β j : L) ∉ Set.range (algebraMap k L))
    (hα_nd : IsNonDegenerate k L α) (hβ_nd : IsNonDegenerate k L β) (c : L) :
    (∃ C : ℕ, ∀ n m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m = c →
      max n m ≤ C) ∨
    (c = 0 ∧ ∃ n₀ m₀ p q : ℕ, TwoRecurrenceNegMatched a α b β n₀ m₀ p q) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · let neg_b : Fin d₂ → Lˣ := fun j ↦ -b j
    rcases fuchs_petho_two_recurrence_eq hL hd₁ hd₂ a α neg_b β
        hα_nc hβ_nc hα_nd hβ_nd with ⟨C, hC⟩ | ⟨hd_eq, n₀, m₀, p, q, σ, hp, hq, hmatch⟩
    · refine Or.inl ⟨C, fun n m hsum ↦ hC n m ?_⟩
      have hneg : LinearRecurrence.binetSeq (fun j ↦ (neg_b j : L)) (fun j ↦ (β j : L)) m =
          -LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m := by
        simp [neg_b, LinearRecurrence.binetSeq_apply, Finset.sum_neg_distrib]
      rw [hneg]
      exact eq_neg_of_add_eq_zero_left hsum
    · refine Or.inr ⟨rfl, n₀, m₀, p, q, hd_eq, σ, hp, hq, fun i ↦ ?_⟩
      obtain ⟨hinit, hstep⟩ := hmatch i
      refine ⟨?_, hstep⟩
      simp only [neg_b, Units.val_neg, neg_mul] at hinit
      rw [hinit, neg_add_cancel]
  · exact Or.inl (two_recurrence_eq_const_bound hL hd₁ hd₂ a α b β
      hα_nc hβ_nc hα_nd hβ_nd (Units.mk0 c hc0))

/-- **Three-recurrence zero-sum dichotomy**: for three simple non-degenerate linear recurrence
sequences `U_n`, `V_m`, `W_ℓ` of orders `d₁, d₂, d₃ ≥ 2` over a function field `L/k` (`k`
algebraically closed of characteristic `0`) with no root in `kˣ`, either there exists a constant
`C` such that every solution `(n, m, ℓ) ∈ ℕ³` to `U_n + V_m + W_ℓ = 0` satisfying
`a_i α_i^n + b_j β_j^m + c_k γ_k^ℓ ≠ 0` obeys `max(n, m, ℓ) ≤ C`, or
`ThreeRecurrenceInfiniteFamily a α b β c γ` holds. -/
theorem theorem2_three_recurrence_sum_dichotomy {k L : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hd₃ : 2 ≤ d₃)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hγ_nc : ∀ l : Fin d₃, (γ l : L) ∉ Set.range (algebraMap k L))
    (hα_nd : IsNonDegenerate k L α) (hβ_nd : IsNonDegenerate k L β)
    (hγ_nd : IsNonDegenerate k L γ) :
    (∃ C : ℕ, ∀ n m ℓ : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ = 0 →
      (∀ (i : Fin d₁) (j : Fin d₂) (l : Fin d₃),
        (a i : L) * (α i : L) ^ n + (b j : L) * (β j : L) ^ m +
          (c l : L) * (γ l : L) ^ ℓ ≠ 0) →
      max n (max m ℓ) ≤ C) ∨
    ThreeRecurrenceInfiniteFamily a α b β c γ := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hunb, hno_inf⟩ := hnot
  have hnoA1 : ∀ n₀ m₀ ℓ₀ q r : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀ = 0 →
      ¬ TwoRecurrenceNegMatched b β c γ m₀ ℓ₀ q r :=
    fun n₀ m₀ ℓ₀ q r hU hM ↦ hno_inf (Or.inl ⟨n₀, m₀, ℓ₀, q, r, hU, hM⟩)
  have hnoA2 : ∀ n₀ m₀ ℓ₀ p r : ℕ,
      LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀ = 0 →
      ¬ TwoRecurrenceNegMatched a α c γ n₀ ℓ₀ p r :=
    fun n₀ m₀ ℓ₀ p r hV hM ↦ hno_inf (Or.inr (Or.inl ⟨n₀, m₀, ℓ₀, p, r, hV, hM⟩))
  have hnoA3 : ∀ n₀ m₀ ℓ₀ p q : ℕ,
      LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ₀ = 0 →
      ¬ TwoRecurrenceNegMatched a α b β n₀ m₀ p q :=
    fun n₀ m₀ ℓ₀ p q hW hM ↦ hno_inf (Or.inr (Or.inr (Or.inl ⟨n₀, m₀, ℓ₀, p, q, hW, hM⟩)))
  have hnoB : ∀ (M : ThreeRecurrenceMatching d₁ d₂ d₃) (n₀ m₀ ℓ₀ p q r : ℕ),
      0 < p → 0 < q → 0 < r → ¬ MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r :=
    fun M n₀ m₀ ℓ₀ p q r hp hq hr hP ↦
      hno_inf (Or.inr (Or.inr (Or.inr ⟨M, n₀, m₀, ℓ₀, p, q, r, hp, hq, hr, hP⟩)))
  have hfixed_n : ∀ n₀ : ℕ, ∃ C : ℕ, ∀ m ℓ : ℕ,
      LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ =
        -LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀ →
      max m ℓ ≤ C := fun n₀ ↦ by
    rcases two_recurrence_add_const_dichotomy hL hd₂ hd₃ b β c γ hβ_nc hγ_nc hβ_nd hγ_nd
        (-LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀) with
      ⟨C, hC⟩ | ⟨hneg0, m₀, ℓ₀, q, r, hmatch⟩
    · exact ⟨C, hC⟩
    · exact absurd hmatch (hnoA1 n₀ m₀ ℓ₀ q r (neg_eq_zero.mp hneg0))
  have hfixed_m : ∀ m₀ : ℕ, ∃ C : ℕ, ∀ n ℓ : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ =
        -LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀ →
      max n ℓ ≤ C := fun m₀ ↦ by
    rcases two_recurrence_add_const_dichotomy hL hd₁ hd₃ a α c γ hα_nc hγ_nc hα_nd hγ_nd
        (-LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀) with
      ⟨C, hC⟩ | ⟨hneg0, n₀, ℓ₀, p, r, hmatch⟩
    · exact ⟨C, hC⟩
    · exact absurd hmatch (hnoA2 n₀ m₀ ℓ₀ p r (neg_eq_zero.mp hneg0))
  have hfixed_l : ∀ ℓ₀ : ℕ, ∃ C : ℕ, ∀ n m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m =
        -LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ₀ →
      max n m ≤ C := fun ℓ₀ ↦ by
    rcases two_recurrence_add_const_dichotomy hL hd₁ hd₂ a α b β hα_nc hβ_nc hα_nd hβ_nd
        (-LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ₀) with
      ⟨C, hC⟩ | ⟨hneg0, n₀, m₀, p, q, hmatch⟩
    · exact ⟨C, hC⟩
    · exact absurd hmatch (hnoA3 n₀ m₀ ℓ₀ p q (neg_eq_zero.mp hneg0))
  let S : Finset (Place k L) :=
    (Finset.univ.biUnion fun i : Fin d₁ ↦ (Divisor.principal hL (a i)).support) ∪
    (Finset.univ.biUnion fun i : Fin d₁ ↦ (Divisor.principal hL (α i)).support) ∪
    (Finset.univ.biUnion fun j : Fin d₂ ↦ (Divisor.principal hL (b j)).support) ∪
    (Finset.univ.biUnion fun j : Fin d₂ ↦ (Divisor.principal hL (β j)).support) ∪
    (Finset.univ.biUnion fun l : Fin d₃ ↦ (Divisor.principal hL (c l)).support) ∪
    (Finset.univ.biUnion fun l : Fin d₃ ↦ (Divisor.principal hL (γ l)).support)
  have ha_mem : ∀ i, a i ∈ Place.sUnits S := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := a i) (S := S)
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d₁ ↦ (Divisor.principal hL (a i')).support)
        (Finset.mem_univ i)).trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans
            (Finset.subset_union_left.trans Finset.subset_union_left)))))
  have hα_mem : ∀ i, α i ∈ Place.sUnits S := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := α i) (S := S)
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d₁ ↦ (Divisor.principal hL (α i')).support)
        (Finset.mem_univ i)).trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans
            (Finset.subset_union_left.trans Finset.subset_union_left)))))
  have hb_mem : ∀ j, b j ∈ Place.sUnits S := fun j ↦
    mem_sUnits_of_principal_support_subset hL (u := b j) (S := S)
      ((Finset.subset_biUnion_of_mem (fun j' : Fin d₂ ↦ (Divisor.principal hL (b j')).support)
        (Finset.mem_univ j)).trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))))
  have hβ_mem : ∀ j, β j ∈ Place.sUnits S := fun j ↦
    mem_sUnits_of_principal_support_subset hL (u := β j) (S := S)
      ((Finset.subset_biUnion_of_mem (fun j' : Fin d₂ ↦ (Divisor.principal hL (β j')).support)
        (Finset.mem_univ j)).trans (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hc_mem : ∀ l, c l ∈ Place.sUnits S := fun l ↦
    mem_sUnits_of_principal_support_subset hL (u := c l) (S := S)
      ((Finset.subset_biUnion_of_mem (fun l' : Fin d₃ ↦ (Divisor.principal hL (c l')).support)
        (Finset.mem_univ l)).trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have hγ_mem : ∀ l, γ l ∈ Place.sUnits S := fun l ↦
    mem_sUnits_of_principal_support_subset hL (u := γ l) (S := S)
      ((Finset.subset_biUnion_of_mem (fun l' : Fin d₃ ↦ (Divisor.principal hL (γ l')).support)
        (Finset.mem_univ l)).trans Finset.subset_union_right)
  let M_BM : ℕ :=
    Nat.choose (d₁ + d₂ + d₃) 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
  let B₁ : ℕ := Finset.univ.sup fun p : Fin d₁ × Fin d₁ ↦
    M_BM + Divisor.globalHeight hL (a p.2 / a p.1)
  let B₂ : ℕ := Finset.univ.sup fun p : Fin d₂ × Fin d₂ ↦
    M_BM + Divisor.globalHeight hL (b p.2 / b p.1)
  let B₃ : ℕ := Finset.univ.sup fun p : Fin d₃ × Fin d₃ ↦
    M_BM + Divisor.globalHeight hL (c p.2 / c p.1)
  have hdecomp : ∀ n m ℓ : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ = 0 →
      (∀ (i : Fin d₁) (j : Fin d₂) (l : Fin d₃),
        (a i : L) * (α i : L) ^ n + (b j : L) * (β j : L) ^ m +
          (c l : L) * (γ l : L) ^ ℓ ≠ 0) →
      B₁ < n → B₂ < m → B₃ < ℓ →
      HasTwoTermZeroSumPartition a α b β c γ n m ℓ := by
    intro n m ℓ hsum hnoThree hn_gt hm_gt hl_gt
    let term : ThreeIdx d₁ d₂ d₃ → Lˣ := fun
      | Sum.inl i => a i * (α i) ^ n
      | Sum.inr (Sum.inl j) => b j * (β j) ^ m
      | Sum.inr (Sum.inr l) => c l * (γ l) ^ ℓ
    have hterm_mem : ∀ y : ThreeIdx d₁ d₂ d₃, term y ∈ Place.sUnits S := fun y ↦ by
      rcases y with i | (j | l)
      · exact (Place.sUnits S).mul_mem (ha_mem i) ((Place.sUnits S).pow_mem (hα_mem i) n)
      · exact (Place.sUnits S).mul_mem (hb_mem j) ((Place.sUnits S).pow_mem (hβ_mem j) m)
      · exact (Place.sUnits S).mul_mem (hc_mem l) ((Place.sUnits S).pow_mem (hγ_mem l) ℓ)
    have hterm_1 : ∀ i, (term (Sum.inl i) : L) = (a i : L) * (α i : L) ^ n :=
      fun i ↦ by simp [term, Units.val_pow_eq_pow_val]
    have hterm_2 : ∀ j, (term (Sum.inr (Sum.inl j)) : L) = (b j : L) * (β j : L) ^ m :=
      fun j ↦ by simp [term, Units.val_pow_eq_pow_val]
    have hterm_3 : ∀ l, (term (Sum.inr (Sum.inr l)) : L) = (c l : L) * (γ l : L) ^ ℓ :=
      fun l ↦ by simp [term, Units.val_pow_eq_pow_val]
    have hterm_sum :
        ∑ y ∈ (Finset.univ : Finset (ThreeIdx d₁ d₂ d₃)), (term y : L) = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp_rw [hterm_1, hterm_2, hterm_3]
      simpa [LinearRecurrence.binetSeq_apply, add_assoc] using hsum
    obtain ⟨P, hPmin, hPdisj, hPunion⟩ := exists_minimal_zeroSum_partition
      Finset.univ (fun y : ThreeIdx d₁ d₂ d₃ ↦ (term y : L)) hterm_sum
    have hno_same_1 : ∀ I ∈ P, ∀ i₁ i₂ : Fin d₁, Sum.inl i₁ ∈ I → Sum.inl i₂ ∈ I → i₁ = i₂ := by
      intro I hIP i₁ i₂ hi₁ hi₂
      by_contra hi₁₂
      obtain ⟨_, _, hIsum, hImin⟩ := hPmin I hIP
      have hIcard : I.card ≤ d₁ + d₂ + d₃ + 1 :=
        (Finset.card_le_univ I).trans (by rw [card_threeIdx]; omega)
      have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
        (fun y _ ↦ hterm_mem y) hIsum hImin hi₁ hi₂
      have hH : Divisor.globalHeight hL ((a i₁ * (α i₁) ^ n) / (a i₂ * (α i₂) ^ n)) ≤ M_BM := by
        exact_mod_cast hBM.trans (choose_bm_mono_thm2 S hIcard)
      have hn_le := (height_ratio_zpow_bound hL (hα_nd i₁ i₂ hi₁₂) M_BM n hH).trans
        (Finset.le_sup (f := fun p : Fin d₁ × Fin d₁ ↦
          M_BM + Divisor.globalHeight hL (a p.2 / a p.1)) (Finset.mem_univ (i₁, i₂)))
      omega
    have hno_same_2 : ∀ I ∈ P, ∀ j₁ j₂ : Fin d₂,
        Sum.inr (Sum.inl j₁) ∈ I → Sum.inr (Sum.inl j₂) ∈ I → j₁ = j₂ := by
      intro I hIP j₁ j₂ hj₁ hj₂
      by_contra hj₁₂
      obtain ⟨_, _, hIsum, hImin⟩ := hPmin I hIP
      have hIcard : I.card ≤ d₁ + d₂ + d₃ + 1 :=
        (Finset.card_le_univ I).trans (by rw [card_threeIdx]; omega)
      have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
        (fun y _ ↦ hterm_mem y) hIsum hImin hj₁ hj₂
      have hH : Divisor.globalHeight hL ((b j₁ * (β j₁) ^ m) / (b j₂ * (β j₂) ^ m)) ≤ M_BM := by
        exact_mod_cast hBM.trans (choose_bm_mono_thm2 S hIcard)
      have hm_le := (height_ratio_zpow_bound hL (hβ_nd j₁ j₂ hj₁₂) M_BM m hH).trans
        (Finset.le_sup (f := fun p : Fin d₂ × Fin d₂ ↦
          M_BM + Divisor.globalHeight hL (b p.2 / b p.1)) (Finset.mem_univ (j₁, j₂)))
      omega
    have hno_same_3 : ∀ I ∈ P, ∀ l₁ l₂ : Fin d₃,
        Sum.inr (Sum.inr l₁) ∈ I → Sum.inr (Sum.inr l₂) ∈ I → l₁ = l₂ := by
      intro I hIP l₁ l₂ hl₁ hl₂
      by_contra hl₁₂
      obtain ⟨_, _, hIsum, hImin⟩ := hPmin I hIP
      have hIcard : I.card ≤ d₁ + d₂ + d₃ + 1 :=
        (Finset.card_le_univ I).trans (by rw [card_threeIdx]; omega)
      have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
        (fun y _ ↦ hterm_mem y) hIsum hImin hl₁ hl₂
      have hH : Divisor.globalHeight hL ((c l₁ * (γ l₁) ^ ℓ) / (c l₂ * (γ l₂) ^ ℓ)) ≤ M_BM := by
        exact_mod_cast hBM.trans (choose_bm_mono_thm2 S hIcard)
      have hl_le := (height_ratio_zpow_bound hL (hγ_nd l₁ l₂ hl₁₂) M_BM ℓ hH).trans
        (Finset.le_sup (f := fun p : Fin d₃ × Fin d₃ ↦
          M_BM + Divisor.globalHeight hL (c p.2 / c p.1)) (Finset.mem_univ (l₁, l₂)))
      omega
    refine extract_hasTwoTermZeroSumPartition a α b β c γ n m ℓ P hPdisj hPunion fun I hIP ↦ ?_
    obtain ⟨⟨x₀, hx₀⟩, _, hIsum, _⟩ := hPmin I hIP
    obtain ⟨x₁, hx₁, hx₀₁⟩ : ∃ x₁ ∈ I, x₀ ≠ x₁ := by
      by_contra hno
      push Not at hno
      have hIeq : I = {x₀} := Finset.Subset.antisymm
        (fun y hy ↦ Finset.mem_singleton.mpr (hno y hy).symm)
        (Finset.singleton_subset_iff.mpr hx₀)
      rw [hIeq, Finset.sum_singleton] at hIsum
      exact (term x₀).ne_zero hIsum
    have hnot_all3 : ¬ (∃ (i : Fin d₁) (j : Fin d₂) (l : Fin d₃),
        Sum.inl i ∈ I ∧ Sum.inr (Sum.inl j) ∈ I ∧ Sum.inr (Sum.inr l) ∈ I) := by
      rintro ⟨i, j, l, hi, hj, hl⟩
      have hIeq : I = {Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr l)} := by
        refine Finset.Subset.antisymm (fun y hy ↦ ?_) ?_
        · rcases y with i' | (j' | l')
          · rw [hno_same_1 I hIP i' i hy hi]; exact Finset.mem_insert_self _ _
          · rw [hno_same_2 I hIP j' j hy hj]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [hno_same_3 I hIP l' l hy hl]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hi
          · rcases Finset.mem_insert.mp hy' with rfl | hy''
            · exact hj
            · rw [Finset.mem_singleton.mp hy'']; exact hl
      rw [hIeq, Finset.sum_insert (by simp), Finset.sum_pair (by simp),
        hterm_1, hterm_2, hterm_3, ← add_assoc] at hIsum
      exact hnoThree i j l hIsum
    have hpair12 : ∀ (i : Fin d₁) (j : Fin d₂), Sum.inl i ∈ I → Sum.inr (Sum.inl j) ∈ I →
        I = {Sum.inl i, Sum.inr (Sum.inl j)} ∧
          (a i : L) * (α i : L) ^ n + (b j : L) * (β j : L) ^ m = 0 := fun i j hi hj ↦ by
      have hIeq : I = {Sum.inl i, Sum.inr (Sum.inl j)} := Finset.Subset.antisymm (fun y hy ↦ by
        rcases y with i' | (j' | l')
        · rw [hno_same_1 I hIP i' i hy hi]; exact Finset.mem_insert_self _ _
        · rw [hno_same_2 I hIP j' j hy hj]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact absurd ⟨i, j, l', hi, hj, hy⟩ hnot_all3) (fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hi
          · rw [Finset.mem_singleton.mp hy']; exact hj)
      refine ⟨hIeq, ?_⟩
      rw [hIeq, Finset.sum_pair (by simp), hterm_1, hterm_2] at hIsum
      exact hIsum
    have hpair13 : ∀ (i : Fin d₁) (l : Fin d₃), Sum.inl i ∈ I → Sum.inr (Sum.inr l) ∈ I →
        I = {Sum.inl i, Sum.inr (Sum.inr l)} ∧
          (a i : L) * (α i : L) ^ n + (c l : L) * (γ l : L) ^ ℓ = 0 := fun i l hi hl ↦ by
      have hIeq : I = {Sum.inl i, Sum.inr (Sum.inr l)} := Finset.Subset.antisymm (fun y hy ↦ by
        rcases y with i' | (j' | l')
        · rw [hno_same_1 I hIP i' i hy hi]; exact Finset.mem_insert_self _ _
        · exact absurd ⟨i, j', l, hi, hy, hl⟩ hnot_all3
        · rw [hno_same_3 I hIP l' l hy hl]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hi
          · rw [Finset.mem_singleton.mp hy']; exact hl)
      refine ⟨hIeq, ?_⟩
      rw [hIeq, Finset.sum_pair (by simp), hterm_1, hterm_3] at hIsum
      exact hIsum
    have hpair23 : ∀ (j : Fin d₂) (l : Fin d₃),
        Sum.inr (Sum.inl j) ∈ I → Sum.inr (Sum.inr l) ∈ I →
        I = {Sum.inr (Sum.inl j), Sum.inr (Sum.inr l)} ∧
          (b j : L) * (β j : L) ^ m + (c l : L) * (γ l : L) ^ ℓ = 0 := fun j l hj hl ↦ by
      have hIeq : I = {Sum.inr (Sum.inl j), Sum.inr (Sum.inr l)} := Finset.Subset.antisymm
        (fun y hy ↦ by
          rcases y with i' | (j' | l')
          · exact absurd ⟨i', j, l, hy, hj, hl⟩ hnot_all3
          · rw [hno_same_2 I hIP j' j hy hj]; exact Finset.mem_insert_self _ _
          · rw [hno_same_3 I hIP l' l hy hl]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hj
          · rw [Finset.mem_singleton.mp hy']; exact hl)
      refine ⟨hIeq, ?_⟩
      rw [hIeq, Finset.sum_pair (by simp), hterm_2, hterm_3] at hIsum
      exact hIsum
    rcases x₀ with i₀ | (j₀ | l₀) <;> rcases x₁ with i₁ | (j₁ | l₁)
    · exact absurd (hno_same_1 I hIP i₀ i₁ hx₀ hx₁) (fun h ↦ hx₀₁ (by rw [h]))
    · exact Or.inl ⟨i₀, j₁, hpair12 i₀ j₁ hx₀ hx₁⟩
    · exact Or.inr (Or.inl ⟨i₀, l₁, hpair13 i₀ l₁ hx₀ hx₁⟩)
    · exact Or.inl ⟨i₁, j₀, hpair12 i₁ j₀ hx₁ hx₀⟩
    · exact absurd (hno_same_2 I hIP j₀ j₁ hx₀ hx₁) (fun h ↦ hx₀₁ (by rw [h]))
    · exact Or.inr (Or.inr ⟨j₀, l₁, hpair23 j₀ l₁ hx₀ hx₁⟩)
    · exact Or.inr (Or.inl ⟨i₁, l₀, hpair13 i₁ l₀ hx₁ hx₀⟩)
    · exact Or.inr (Or.inr ⟨j₁, l₀, hpair23 j₁ l₀ hx₁ hx₀⟩)
    · exact absurd (hno_same_3 I hIP l₀ l₁ hx₀ hx₁) (fun h ↦ hx₀₁ (by rw [h]))
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℕ, ∀ n m ℓ : ℕ,
      HasTwoTermZeroSumPartition a α b β c γ n m ℓ → max n (max m ℓ) ≤ C₀ := by
    by_cases h1 : d₂ + d₃ ≤ d₁
    · rcases proposition2_twoTerm_ge_add hL hd₁ hd₂ hd₃ h1 a α b β c γ
          hα_nc hβ_nc hγ_nc with hbdd | ⟨_, M, n₀, m₀, ℓ₀, p, q, r, _, _, hp, hq, hr, hprog⟩
      · exact hbdd
      · exact absurd hprog (hnoB M n₀ m₀ ℓ₀ p q r hp hq hr)
    · by_cases h2 : d₁ + d₃ ≤ d₂
      · rcases twoTerm_partition_dichotomy hL (by omega) (by omega) (by omega) a α b β c γ
            hα_nc hβ_nc hγ_nc with hbdd | ⟨M, n₀, m₀, ℓ₀, p, q, r, hp, hq, hr, hprog⟩
        · exact hbdd
        · exact absurd hprog (hnoB M n₀ m₀ ℓ₀ p q r hp hq hr)
      · by_cases h3 : d₁ + d₂ ≤ d₃
        · rcases twoTerm_partition_dichotomy hL (by omega) (by omega) (by omega) a α b β c γ
              hα_nc hβ_nc hγ_nc with hbdd | ⟨M, n₀, m₀, ℓ₀, p, q, r, hp, hq, hr, hprog⟩
          · exact hbdd
          · exact absurd hprog (hnoB M n₀ m₀ ℓ₀ p q r hp hq hr)
        · rcases proposition3_twoTerm_lt_add hL hd₁ hd₂ hd₃
              (by omega) (by omega) (by omega) a α b β c γ hα_nc hβ_nc hγ_nc with
            hbdd | ⟨M, n₀, m₀, ℓ₀, p, q, r, _, _, _, hp, hq, hr, hprog⟩
          · exact hbdd
          · exact absurd hprog (hnoB M n₀ m₀ ℓ₀ p q r hp hq hr)
  let M : ℕ := max B₁ (max B₂ (max B₃ C₀))
  let C₁ : ℕ := (Finset.range (M + 1)).sup fun n₀ ↦ Classical.choose (hfixed_n n₀)
  let C₂ : ℕ := (Finset.range (M + 1)).sup fun m₀ ↦ Classical.choose (hfixed_m m₀)
  let C₃ : ℕ := (Finset.range (M + 1)).sup fun ℓ₀ ↦ Classical.choose (hfixed_l ℓ₀)
  obtain ⟨n, m, ℓ, hsum, hnoThree, hmax⟩ := hunb (max M (max C₁ (max C₂ C₃)))
  have hn_gt : M < n := by
    by_contra hn_le
    rw [not_lt] at hn_le
    have heq : LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ =
        -LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n := by
      rw [eq_neg_iff_add_eq_zero]
      linear_combination hsum
    have hmℓ_le : max m ℓ ≤ C₁ := (Classical.choose_spec (hfixed_n n) m ℓ heq).trans
      (Finset.le_sup (f := fun n₀ ↦ Classical.choose (hfixed_n n₀))
        (Finset.mem_range.mpr (by omega)))
    omega
  have hm_gt : M < m := by
    by_contra hm_le
    rw [not_lt] at hm_le
    have heq : LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ =
        -LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m := by
      rw [eq_neg_iff_add_eq_zero]
      linear_combination hsum
    have hnℓ_le : max n ℓ ≤ C₂ := (Classical.choose_spec (hfixed_m m) n ℓ heq).trans
      (Finset.le_sup (f := fun m₀ ↦ Classical.choose (hfixed_m m₀))
        (Finset.mem_range.mpr (by omega)))
    omega
  have hl_gt : M < ℓ := by
    by_contra hl_le
    rw [not_lt] at hl_le
    have heq : LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m =
        -LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ :=
      eq_neg_of_add_eq_zero_left hsum
    have hnm_le : max n m ≤ C₃ := (Classical.choose_spec (hfixed_l ℓ) n m heq).trans
      (Finset.le_sup (f := fun ℓ₀ ↦ Classical.choose (hfixed_l ℓ₀))
        (Finset.mem_range.mpr (by omega)))
    omega
  have hpart := hdecomp n m ℓ hsum hnoThree (by omega) (by omega) (by omega)
  have hle_C₀ := hC₀ n m ℓ hpart
  omega

end Theorem2Forward

/-! ### 2. Exact equivalence for Theorem 2 (`\label{thm2}`) -/

section Theorem2Iff

private theorem pow_notMem_range_of_pos {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) {α : Lˣ}
    (hα : (α : L) ∉ Set.range (algebraMap k L)) {p : ℕ} (hp : 0 < p) :
    ((α ^ p : Lˣ) : L) ∉ Set.range (algebraMap k L) := by
  intro hmem
  have h0 : Divisor.globalHeight hL (α ^ p) = 0 := (height_eq_zero_iff hL (α ^ p)).mpr hmem
  rw [Divisor.globalHeight_pow] at h0
  have h1 : 1 ≤ Divisor.globalHeight hL α := one_le_height_of_notMem_range hL hα
  nlinarith

private theorem height_mul_const_pow {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) (u c : Lˣ)
    (hc : (c : L) ∈ Set.range (algebraMap k L)) (t : ℕ) :
    Divisor.globalHeight hL (u * c ^ t) = Divisor.globalHeight hL u := by
  have hc0 : Divisor.globalHeight hL (c ^ t) = 0 := by
    rw [Divisor.globalHeight_pow, (height_eq_zero_iff hL c).mpr hc, mul_zero]
  have hle := height_mul_le hL u (c ^ t)
  have hge := sub_height_le_mul hL u (c ^ t)
  rw [hc0] at hle hge
  omega

private theorem twoTerm_add_const_nonvanishing {k L : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Field L] [Algebra k L] (hL : IsFunctionField k L)
    (A B C u v : Lˣ)
    (hu : (u : L) ∉ Set.range (algebraMap k L))
    (hv : (v : L) ∉ Set.range (algebraMap k L)) :
    ∃ T : ℕ, ∀ t : ℕ, T < t → (A : L) * (u : L) ^ t + (B : L) * (v : L) ^ t + (C : L) ≠ 0 := by
  classical
  let S : Finset (Place k L) :=
    (Divisor.principal hL A).support ∪ (Divisor.principal hL B).support ∪
      (Divisor.principal hL C).support ∪ (Divisor.principal hL u).support ∪
      (Divisor.principal hL v).support
  have hA : A ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := A) (S := S)
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hB : B ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := B) (S := S)
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hC : C ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := C) (S := S)
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have huS : u ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := u) (S := S)
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have hvS : v ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := v) (S := S)
    Finset.subset_union_right
  let M_BM : ℕ :=
    Nat.choose 2 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
  let T : ℕ := max (M_BM + Divisor.globalHeight hL (C / A)) (M_BM + Divisor.globalHeight hL (C / B))
  refine ⟨T, fun t ht hsum ↦ ?_⟩
  let term : Fin 3 → Lˣ := fun
    | 0 => A * u ^ t
    | 1 => B * v ^ t
    | 2 => C
  have hterm_mem : ∀ i : Fin 3, term i ∈ Place.sUnits S := fun i ↦ by
    fin_cases i
    · exact (Place.sUnits S).mul_mem hA ((Place.sUnits S).pow_mem huS t)
    · exact (Place.sUnits S).mul_mem hB ((Place.sUnits S).pow_mem hvS t)
    · exact hC
  have hsum' : ∑ i ∈ (Finset.univ : Finset (Fin 3)), (term i : L) = 0 := by
    rw [Fin.sum_univ_three]
    simpa [term, Units.val_pow_eq_pow_val] using hsum
  obtain ⟨I, h2I, _, hIsum, hImin⟩ := exists_minimal_zeroSum_mem
    Finset.univ (fun i : Fin 3 ↦ (term i : L)) hsum' (Finset.mem_univ 2)
  have hIcard : I.card ≤ 2 + 1 := (Finset.card_le_univ I).trans_eq (by simp)
  have h01 : (0 : Fin 3) ∈ I ∨ (1 : Fin 3) ∈ I := by
    by_contra hno
    push Not at hno
    have hIeq : I = {2} := Finset.Subset.antisymm
      (fun x hx ↦ by
        fin_cases x
        · exact absurd hx hno.1
        · exact absurd hx hno.2
        · exact Finset.mem_singleton_self _)
      (Finset.singleton_subset_iff.mpr h2I)
    rw [hIeq, Finset.sum_singleton] at hIsum
    exact C.ne_zero hIsum
  rcases h01 with h0I | h1I
  · have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
      (fun i _ ↦ hterm_mem i) hIsum hImin h0I h2I
    have hH : Divisor.globalHeight hL ((A * u ^ t) / C) ≤ M_BM := by
      exact_mod_cast hBM.trans (choose_bm_mono_thm2 S hIcard)
    have ht_le : t ≤ T := (height_unit_zpow_bound hL hu M_BM t hH).trans (le_max_left _ _)
    omega
  · have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
      (fun i _ ↦ hterm_mem i) hIsum hImin h1I h2I
    have hH : Divisor.globalHeight hL ((B * v ^ t) / C) ≤ M_BM := by
      exact_mod_cast hBM.trans (choose_bm_mono_thm2 S hIcard)
    have ht_le : t ≤ T := (height_unit_zpow_bound hL hv M_BM t hH).trans (le_max_right _ _)
    omega

private theorem threeTerm_nonvanishing_of_ratio {k L : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Field L] [Algebra k L] (hL : IsFunctionField k L)
    (A B C u v w : Lˣ)
    (hnot : ((u : L) / (v : L)) ∉ Set.range (algebraMap k L) ∨
      ((u : L) / (w : L)) ∉ Set.range (algebraMap k L) ∨
      ((v : L) / (w : L)) ∉ Set.range (algebraMap k L)) :
    ∃ T : ℕ, ∀ t : ℕ, T < t →
      (A : L) * (u : L) ^ t + (B : L) * (v : L) ^ t + (C : L) * (w : L) ^ t ≠ 0 := by
  have haux : ∀ (A₁ B₁ C₁ u₁ v₁ w₁ : Lˣ),
      ((u₁ : L) / (w₁ : L)) ∉ Set.range (algebraMap k L) →
      ∃ T : ℕ, ∀ t : ℕ, T < t →
        (A₁ : L) * (u₁ : L) ^ t + (B₁ : L) * (v₁ : L) ^ t + (C₁ : L) * (w₁ : L) ^ t ≠ 0 := by
    intro A₁ B₁ C₁ u₁ v₁ w₁ huw
    let q₁ : Lˣ := u₁ / w₁
    let q₂ : Lˣ := v₁ / w₁
    have hq₁ : (q₁ : L) = (u₁ : L) / (w₁ : L) := Units.val_div_eq_div_val u₁ w₁
    have hq₂ : (q₂ : L) = (v₁ : L) / (w₁ : L) := Units.val_div_eq_div_val v₁ w₁
    by_cases hvw : (q₂ : L) ∈ Set.range (algebraMap k L)
    · refine ⟨Divisor.globalHeight hL (B₁ / (-A₁)) + Divisor.globalHeight hL (C₁ / (-A₁)),
        fun t ht hsum ↦ ?_⟩
      have hpow_eq : ((q₁ ^ t : Lˣ) : L) =
          (((B₁ / (-A₁)) * q₂ ^ t : Lˣ) : L) + ((C₁ / (-A₁) : Lˣ) : L) := by
        have hzero : (A₁ : L) * (q₁ : L) ^ t + (B₁ : L) * (q₂ : L) ^ t + (C₁ : L) = 0 := by
          have hu_eq : (u₁ : L) = (q₁ : L) * (w₁ : L) := by rw [hq₁, div_mul_cancel₀ _ w₁.ne_zero]
          have hv_eq : (v₁ : L) = (q₂ : L) * (w₁ : L) := by rw [hq₂, div_mul_cancel₀ _ w₁.ne_zero]
          rw [hu_eq, hv_eq, mul_pow, mul_pow] at hsum
          have hfac : ((A₁ : L) * (q₁ : L) ^ t + (B₁ : L) * (q₂ : L) ^ t + (C₁ : L)) *
              (w₁ : L) ^ t = 0 := by linear_combination hsum
          exact (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero t w₁.ne_zero)
        simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_neg]
        have hA : (A₁ : L) ≠ 0 := A₁.ne_zero
        field_simp
        linear_combination hzero
      have hne : (((B₁ / (-A₁)) * q₂ ^ t : Lˣ) : L) + ((C₁ / (-A₁) : Lˣ) : L) ≠ 0 :=
        hpow_eq ▸ (q₁ ^ t).ne_zero
      have hmk : Units.mk0 _ hne = q₁ ^ t := Units.ext hpow_eq.symm
      have hH_le := height_add_le hL hne
      rw [hmk, Divisor.globalHeight_pow, height_mul_const_pow hL (B₁ / (-A₁)) q₂ hvw t] at hH_le
      have h1 : 1 ≤ Divisor.globalHeight hL q₁ :=
        one_le_height_of_notMem_range hL (by simpa [hq₁] using huw)
      have ht_le : t ≤
          Divisor.globalHeight hL (B₁ / (-A₁)) + Divisor.globalHeight hL (C₁ / (-A₁)) :=
        (Nat.le_mul_of_pos_right t (by omega)).trans hH_le
      omega
    · obtain ⟨T, hT⟩ := twoTerm_add_const_nonvanishing hL A₁ B₁ C₁ q₁ q₂
        (by simpa [hq₁] using huw) hvw
      refine ⟨T, fun t ht hsum ↦ hT t ht ?_⟩
      have hu_eq : (u₁ : L) = (q₁ : L) * (w₁ : L) := by rw [hq₁, div_mul_cancel₀ _ w₁.ne_zero]
      have hv_eq : (v₁ : L) = (q₂ : L) * (w₁ : L) := by rw [hq₂, div_mul_cancel₀ _ w₁.ne_zero]
      rw [hu_eq, hv_eq, mul_pow, mul_pow] at hsum
      have hfac : ((A₁ : L) * (q₁ : L) ^ t + (B₁ : L) * (q₂ : L) ^ t + (C₁ : L)) *
          (w₁ : L) ^ t = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero t w₁.ne_zero)
  rcases hnot with huv | huw | hvw
  · obtain ⟨T, hT⟩ := haux A C B u w v huv
    exact ⟨T, fun t ht hsum ↦ hT t ht (by linear_combination hsum)⟩
  · exact haux A B C u v w huw
  · obtain ⟨T, hT⟩ := haux B A C v u w hvw
    exact ⟨T, fun t ht hsum ↦ hT t ht (by linear_combination hsum)⟩

/-- **Exact characterization of infinite solution families for `U_n + V_m + W_ℓ = 0`**:
for simple non-degenerate recurrences `U_n`, `V_m`, `W_ℓ` (`d₁, d₂, d₃ ≥ 2`) with no root in `kˣ`,
`ThreeRecurrenceInfiniteFamily a α b β c γ` holds if and only if `U_n + V_m + W_ℓ = 0` together
with the three-term non-cancellation condition `a_i α_i^n + b_j β_j^m + c_k γ_k^ℓ ≠ 0` admits
solutions `(n, m, ℓ) ∈ ℕ³` with arbitrarily large `max(n, m, ℓ)`. -/
theorem theorem2_three_recurrence_iff {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hd₃ : 2 ≤ d₃)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hγ_nc : ∀ l : Fin d₃, (γ l : L) ∉ Set.range (algebraMap k L))
    (hα_nd : IsNonDegenerate k L α) (hβ_nd : IsNonDegenerate k L β)
    (hγ_nd : IsNonDegenerate k L γ) :
    (¬ ∃ C : ℕ, ∀ n m ℓ : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ = 0 →
      (∀ (i : Fin d₁) (j : Fin d₂) (l : Fin d₃),
        (a i : L) * (α i : L) ^ n + (b j : L) * (β j : L) ^ m +
          (c l : L) * (γ l : L) ^ ℓ ≠ 0) →
      max n (max m ℓ) ≤ C) ↔
    ThreeRecurrenceInfiniteFamily a α b β c γ := by
  refine ⟨fun hunb ↦ (theorem2_three_recurrence_sum_dichotomy hL hd₁ hd₂ hd₃ a α b β c γ
    hα_nc hβ_nc hγ_nc hα_nd hβ_nd hγ_nd).resolve_left hunb, ?_⟩
  have htwo_matched_fam : ∀ (e₁ e₂ e₃ : ℕ)
      (x ξ : Fin e₁ → Lˣ) (y η : Fin e₂ → Lˣ) (z ζ : Fin e₃ → Lˣ)
      (hη_nc : ∀ j, (η j : L) ∉ Set.range (algebraMap k L))
      (hζ_nc : ∀ l, (ζ l : L) ∉ Set.range (algebraMap k L))
      (n₀ m₀ ℓ₀ q r : ℕ)
      (hX0 : LinearRecurrence.binetSeq (fun i ↦ (x i : L)) (fun i ↦ (ξ i : L)) n₀ = 0)
      (hmatch : TwoRecurrenceNegMatched y η z ζ m₀ ℓ₀ q r),
      ∃ T : ℕ, ∀ t : ℕ, T < t →
        (LinearRecurrence.binetSeq (fun i ↦ (x i : L)) (fun i ↦ (ξ i : L)) n₀ +
          LinearRecurrence.binetSeq (fun j ↦ (y j : L)) (fun j ↦ (η j : L)) (m₀ + q * t) +
          LinearRecurrence.binetSeq (fun l ↦ (z l : L)) (fun l ↦ (ζ l : L)) (ℓ₀ + r * t) = 0) ∧
        (∀ (i : Fin e₁) (j : Fin e₂) (l : Fin e₃),
          (x i : L) * (ξ i : L) ^ n₀ + (y j : L) * (η j : L) ^ (m₀ + q * t) +
            (z l : L) * (ζ l : L) ^ (ℓ₀ + r * t) ≠ 0) := by
    rintro e₁ e₂ e₃ x ξ y η z ζ hη_nc hζ_nc n₀ m₀ ℓ₀ q r hX0
      ⟨rfl, σ, hq, hr, hpair⟩
    have htriple : ∀ p : Fin e₁ × Fin e₂ × Fin e₂, ∃ T_p : ℕ, ∀ t : ℕ, T_p < t →
        (x p.1 : L) * (ξ p.1 : L) ^ n₀ + (y p.2.1 : L) * (η p.2.1 : L) ^ (m₀ + q * t) +
          (z p.2.2 : L) * (ζ p.2.2 : L) ^ (ℓ₀ + r * t) ≠ 0 := by
      rintro ⟨i, j, l⟩
      obtain ⟨hinit, hstep⟩ := hpair j
      rcases eq_or_ne l (σ j) with rfl | _
      · refine ⟨0, fun t _ ↦ ?_⟩
        have hcancel : (y j : L) * (η j : L) ^ (m₀ + q * t) +
            (z (σ j) : L) * (ζ (σ j) : L) ^ (ℓ₀ + r * t) = 0 := by
          have h1 : (y j : L) * (η j : L) ^ (m₀ + q * t) =
              ((y j : L) * (η j : L) ^ m₀) * ((η j : L) ^ q) ^ t := by rw [pow_add, pow_mul]; ring
          have h2 : (z (σ j) : L) * (ζ (σ j) : L) ^ (ℓ₀ + r * t) =
              ((z (σ j) : L) * (ζ (σ j) : L) ^ ℓ₀) * ((ζ (σ j) : L) ^ r) ^ t := by
            rw [pow_add, pow_mul]; ring
          rw [h1, h2, hstep, ← add_mul, hinit, zero_mul]
        rw [add_assoc, hcancel, add_zero]
        exact mul_ne_zero (x i).ne_zero (pow_ne_zero n₀ (ξ i).ne_zero)
      · obtain ⟨T_p, hT_p⟩ := twoTerm_add_const_nonvanishing hL
          (y j * (η j) ^ m₀) (z l * (ζ l) ^ ℓ₀) (x i * (ξ i) ^ n₀) ((η j) ^ q) ((ζ l) ^ r)
          (pow_notMem_range_of_pos hL (hη_nc j) hq)
          (pow_notMem_range_of_pos hL (hζ_nc l) hr)
        refine ⟨T_p, fun t ht ↦ ?_⟩
        have hrew : (x i : L) * (ξ i : L) ^ n₀ + (y j : L) * (η j : L) ^ (m₀ + q * t) +
            (z l : L) * (ζ l : L) ^ (ℓ₀ + r * t) =
            ((y j * (η j) ^ m₀ : Lˣ) : L) * (((η j) ^ q : Lˣ) : L) ^ t +
              ((z l * (ζ l) ^ ℓ₀ : Lˣ) : L) * (((ζ l) ^ r : Lˣ) : L) ^ t +
              ((x i * (ξ i) ^ n₀ : Lˣ) : L) := by
          simp only [Units.val_mul, Units.val_pow_eq_pow_val]
          rw [pow_add, pow_add, pow_mul, pow_mul]
          ring
        rw [hrew]
        exact hT_p t ht
    refine ⟨Finset.univ.sup fun p : Fin e₁ × Fin e₂ × Fin e₂ ↦ Classical.choose (htriple p),
      fun t ht ↦ ⟨?_, fun i j l ↦ ?_⟩⟩
    · let σ' : (Finset.univ : Finset (Fin e₂)) ≃ (Finset.univ : Finset (Fin e₂)) :=
        { toFun := fun j ↦ ⟨σ j.1, Finset.mem_univ _⟩
          invFun := fun j ↦ ⟨σ.symm j.1, Finset.mem_univ _⟩
          left_inv := fun j ↦ Subtype.ext (σ.left_inv j.1)
          right_inv := fun j ↦ Subtype.ext (σ.right_inv j.1) }
      have hYZ0 :
          LinearRecurrence.binetSeq (fun j ↦ (y j : L)) (fun j ↦ (η j : L)) (m₀ + q * t) +
            LinearRecurrence.binetSeq (fun l ↦ (z l : L)) (fun l ↦ (ζ l : L)) (ℓ₀ + r * t) = 0 := by
        simpa [subBinetSeq_univ] using subBinetSeq_add_eq_zero_of_matched y η z ζ
          Finset.univ Finset.univ σ' m₀ ℓ₀ q r (fun ⟨j, _⟩ ↦ hpair j) t
      rw [hX0, zero_add]
      exact hYZ0
    · exact Classical.choose_spec (htriple (i, j, l)) t (lt_of_le_of_lt
        (Finset.le_sup (f := fun p : Fin e₁ × Fin e₂ × Fin e₂ ↦ Classical.choose (htriple p))
          (Finset.mem_univ (i, j, l))) ht)
  intro hfam ⟨C, hC⟩
  rcases hfam with
      ⟨n₀, m₀, ℓ₀, q, r, hU0, ⟨h23, σ, hq, hr, hpair⟩⟩ |
      ⟨n₀, m₀, ℓ₀, p, r, hV0, ⟨h13, σ, hp, hr, hpair⟩⟩ |
      ⟨n₀, m₀, ℓ₀, p, q, hW0, ⟨h12, σ, hp, hq, hpair⟩⟩ |
      ⟨M, n₀, m₀, ℓ₀, p, q, r, hp, hq, hr, hprog⟩
  · obtain ⟨T, hT⟩ := htwo_matched_fam d₁ d₂ d₃ a α b β c γ hβ_nc hγ_nc
      n₀ m₀ ℓ₀ q r hU0 ⟨h23, σ, hq, hr, hpair⟩
    obtain ⟨hsum, hnoThree⟩ := hT (T + C + 1) (by omega)
    have hle := hC n₀ (m₀ + q * (T + C + 1)) (ℓ₀ + r * (T + C + 1)) hsum hnoThree
    have h1 : T + C + 1 ≤ m₀ + q * (T + C + 1) := by nlinarith
    omega
  · obtain ⟨T, hT⟩ := htwo_matched_fam d₂ d₁ d₃ b β a α c γ hα_nc hγ_nc
      m₀ n₀ ℓ₀ p r hV0 ⟨h13, σ, hp, hr, hpair⟩
    obtain ⟨hsum, hnoThree⟩ := hT (T + C + 1) (by omega)
    have hle := hC (n₀ + p * (T + C + 1)) m₀ (ℓ₀ + r * (T + C + 1))
      (by linear_combination hsum) (fun i j l h0 ↦ hnoThree j i l (by linear_combination h0))
    have h1 : T + C + 1 ≤ n₀ + p * (T + C + 1) := by nlinarith
    omega
  · obtain ⟨T, hT⟩ := htwo_matched_fam d₃ d₁ d₂ c γ a α b β hα_nc hβ_nc
      ℓ₀ n₀ m₀ p q hW0 ⟨h12, σ, hp, hq, hpair⟩
    obtain ⟨hsum, hnoThree⟩ := hT (T + C + 1) (by omega)
    have hle := hC (n₀ + p * (T + C + 1)) (m₀ + q * (T + C + 1)) ℓ₀
      (by linear_combination hsum) (fun i j l h0 ↦ hnoThree l i j (by linear_combination h0))
    have h1 : T + C + 1 ≤ n₀ + p * (T + C + 1) := by nlinarith
    omega
  · have htriple : ∀ pt : Fin d₁ × Fin d₂ × Fin d₃, ∃ T_p : ℕ, ∀ t : ℕ, T_p < t →
        (a pt.1 : L) * (α pt.1 : L) ^ (n₀ + p * t) +
          (b pt.2.1 : L) * (β pt.2.1 : L) ^ (m₀ + q * t) +
          (c pt.2.2 : L) * (γ pt.2.2 : L) ^ (ℓ₀ + r * t) ≠ 0 := by
      rintro ⟨i, j, l⟩
      by_cases hi12 : i ∈ M.I₁₂
      · by_cases hj_match : j = (M.σ₁₂ ⟨i, hi12⟩ : Fin d₂)
        · refine ⟨0, fun t _ ↦ ?_⟩
          obtain ⟨hinit, hstep⟩ := hprog.1 ⟨i, hi12⟩
          rw [hj_match]
          have hcancel : (a i : L) * (α i : L) ^ (n₀ + p * t) +
              (b (M.σ₁₂ ⟨i, hi12⟩) : L) * (β (M.σ₁₂ ⟨i, hi12⟩) : L) ^ (m₀ + q * t) = 0 := by
            have h1 : (a i : L) * (α i : L) ^ (n₀ + p * t) =
                ((a i : L) * (α i : L) ^ n₀) * ((α i : L) ^ p) ^ t := by rw [pow_add, pow_mul]; ring
            have h2 : (b (M.σ₁₂ ⟨i, hi12⟩) : L) * (β (M.σ₁₂ ⟨i, hi12⟩) : L) ^ (m₀ + q * t) =
                ((b (M.σ₁₂ ⟨i, hi12⟩) : L) * (β (M.σ₁₂ ⟨i, hi12⟩) : L) ^ m₀) *
                  ((β (M.σ₁₂ ⟨i, hi12⟩) : L) ^ q) ^ t := by rw [pow_add, pow_mul]; ring
            rw [h1, h2, hstep, ← add_mul, hinit, zero_mul]
          rw [hcancel, zero_add]
          exact mul_ne_zero (c l).ne_zero (pow_ne_zero (ℓ₀ + r * t) (γ l).ne_zero)
        · have huv : (((α i ^ p : Lˣ) : L) / ((β j ^ q : Lˣ) : L)) ∉
              Set.range (algebraMap k L) := by
            let j₁ : Fin d₂ := M.σ₁₂ ⟨i, hi12⟩
            have hstep' : (α i : L) ^ p = (β j₁ : L) ^ q := (hprog.1 ⟨i, hi12⟩).2
            have hpow_eq : (((α i ^ p : Lˣ) : L) / ((β j ^ q : Lˣ) : L)) =
                (((β j₁ / β j) ^ q : Lˣ) : L) := by
              simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, hstep', div_pow]
            rw [hpow_eq]
            exact pow_notMem_range_of_pos hL
              (by simpa [Units.val_div_eq_div_val] using hβ_nd j₁ j (fun h ↦ hj_match h.symm)) hq
          obtain ⟨T_p, hT_p⟩ := threeTerm_nonvanishing_of_ratio hL
            (a i * (α i) ^ n₀) (b j * (β j) ^ m₀) (c l * (γ l) ^ ℓ₀)
            ((α i) ^ p) ((β j) ^ q) ((γ l) ^ r) (Or.inl huv)
          refine ⟨T_p, fun t ht ↦ ?_⟩
          have hrew : (a i : L) * (α i : L) ^ (n₀ + p * t) +
              (b j : L) * (β j : L) ^ (m₀ + q * t) +
              (c l : L) * (γ l : L) ^ (ℓ₀ + r * t) =
              ((a i * (α i) ^ n₀ : Lˣ) : L) * (((α i) ^ p : Lˣ) : L) ^ t +
                ((b j * (β j) ^ m₀ : Lˣ) : L) * (((β j) ^ q : Lˣ) : L) ^ t +
                ((c l * (γ l) ^ ℓ₀ : Lˣ) : L) * (((γ l) ^ r : Lˣ) : L) ^ t := by
            simp only [Units.val_mul, Units.val_pow_eq_pow_val]
            rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
            ring
          rw [hrew]
          exact hT_p t ht
      · have hi13 : i ∈ (Finset.univ \ M.I₁₂ : Finset (Fin d₁)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi12⟩
        by_cases hl_match : l = (M.σ₁₃ ⟨i, hi13⟩ : Fin d₃)
        · refine ⟨0, fun t _ ↦ ?_⟩
          obtain ⟨hinit, hstep⟩ := hprog.2.1 ⟨i, hi13⟩
          rw [hl_match]
          have hcancel : (a i : L) * (α i : L) ^ (n₀ + p * t) +
              (c (M.σ₁₃ ⟨i, hi13⟩) : L) * (γ (M.σ₁₃ ⟨i, hi13⟩) : L) ^ (ℓ₀ + r * t) = 0 := by
            have h1 : (a i : L) * (α i : L) ^ (n₀ + p * t) =
                ((a i : L) * (α i : L) ^ n₀) * ((α i : L) ^ p) ^ t := by rw [pow_add, pow_mul]; ring
            have h2 : (c (M.σ₁₃ ⟨i, hi13⟩) : L) * (γ (M.σ₁₃ ⟨i, hi13⟩) : L) ^ (ℓ₀ + r * t) =
                ((c (M.σ₁₃ ⟨i, hi13⟩) : L) * (γ (M.σ₁₃ ⟨i, hi13⟩) : L) ^ ℓ₀) *
                  ((γ (M.σ₁₃ ⟨i, hi13⟩) : L) ^ r) ^ t := by rw [pow_add, pow_mul]; ring
            rw [h1, h2, hstep, ← add_mul, hinit, zero_mul]
          have hrew : (a i : L) * (α i : L) ^ (n₀ + p * t) +
              (b j : L) * (β j : L) ^ (m₀ + q * t) +
              (c (M.σ₁₃ ⟨i, hi13⟩) : L) * (γ (M.σ₁₃ ⟨i, hi13⟩) : L) ^ (ℓ₀ + r * t) =
              ((a i : L) * (α i : L) ^ (n₀ + p * t) +
                (c (M.σ₁₃ ⟨i, hi13⟩) : L) * (γ (M.σ₁₃ ⟨i, hi13⟩) : L) ^ (ℓ₀ + r * t)) +
                (b j : L) * (β j : L) ^ (m₀ + q * t) := by ring
          rw [hrew, hcancel, zero_add]
          exact mul_ne_zero (b j).ne_zero (pow_ne_zero (m₀ + q * t) (β j).ne_zero)
        · have huw : (((α i ^ p : Lˣ) : L) / ((γ l ^ r : Lˣ) : L)) ∉
              Set.range (algebraMap k L) := by
            let l₁ : Fin d₃ := M.σ₁₃ ⟨i, hi13⟩
            have hstep' : (α i : L) ^ p = (γ l₁ : L) ^ r := (hprog.2.1 ⟨i, hi13⟩).2
            have hpow_eq : (((α i ^ p : Lˣ) : L) / ((γ l ^ r : Lˣ) : L)) =
                (((γ l₁ / γ l) ^ r : Lˣ) : L) := by
              simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, hstep', div_pow]
            rw [hpow_eq]
            exact pow_notMem_range_of_pos hL
              (by simpa [Units.val_div_eq_div_val] using hγ_nd l₁ l (fun h ↦ hl_match h.symm)) hr
          obtain ⟨T_p, hT_p⟩ := threeTerm_nonvanishing_of_ratio hL
            (a i * (α i) ^ n₀) (b j * (β j) ^ m₀) (c l * (γ l) ^ ℓ₀)
            ((α i) ^ p) ((β j) ^ q) ((γ l) ^ r) (Or.inr (Or.inl huw))
          refine ⟨T_p, fun t ht ↦ ?_⟩
          have hrew : (a i : L) * (α i : L) ^ (n₀ + p * t) +
              (b j : L) * (β j : L) ^ (m₀ + q * t) +
              (c l : L) * (γ l : L) ^ (ℓ₀ + r * t) =
              ((a i * (α i) ^ n₀ : Lˣ) : L) * (((α i) ^ p : Lˣ) : L) ^ t +
                ((b j * (β j) ^ m₀ : Lˣ) : L) * (((β j) ^ q : Lˣ) : L) ^ t +
                ((c l * (γ l) ^ ℓ₀ : Lˣ) : L) * (((γ l) ^ r : Lˣ) : L) ^ t := by
            simp only [Units.val_mul, Units.val_pow_eq_pow_val]
            rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
            ring
          rw [hrew]
          exact hT_p t ht
    let T : ℕ := Finset.univ.sup fun pt : Fin d₁ × Fin d₂ × Fin d₃ ↦
      Classical.choose (htriple pt)
    let t := T + C + 1
    have h1 := subBinetSeq_add_eq_zero_of_matched a α b β M.I₁₂ M.J₁₂ M.σ₁₂ n₀ m₀ p q hprog.1 t
    have h2 := subBinetSeq_add_eq_zero_of_matched a α c γ
      (Finset.univ \ M.I₁₂) M.K₁₃ M.σ₁₃ n₀ ℓ₀ p r hprog.2.1 t
    have h3 := subBinetSeq_add_eq_zero_of_matched b β c γ
      (Finset.univ \ M.J₁₂) (Finset.univ \ M.K₁₃) M.σ₂₃ m₀ ℓ₀ q r hprog.2.2 t
    have hsum :
        LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) (n₀ + p * t) +
          LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) (m₀ + q * t) +
          LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) (ℓ₀ + r * t) = 0 := by
      rw [← subBinetSeq_add_compl a α M.I₁₂ (n₀ + p * t),
        ← subBinetSeq_add_compl b β M.J₁₂ (m₀ + q * t),
        ← subBinetSeq_add_compl c γ M.K₁₃ (ℓ₀ + r * t)]
      linear_combination h1 + h2 + h3
    have hnoThree : ∀ (i : Fin d₁) (j : Fin d₂) (l : Fin d₃),
        (a i : L) * (α i : L) ^ (n₀ + p * t) + (b j : L) * (β j : L) ^ (m₀ + q * t) +
          (c l : L) * (γ l : L) ^ (ℓ₀ + r * t) ≠ 0 := fun i j l ↦
      Classical.choose_spec (htriple (i, j, l)) t (by
        have hle : Classical.choose (htriple (i, j, l)) ≤ T :=
          Finset.le_sup (f := fun pt : Fin d₁ × Fin d₂ × Fin d₃ ↦ Classical.choose (htriple pt))
            (Finset.mem_univ (i, j, l))
        omega)
    have hle := hC (n₀ + p * t) (m₀ + q * t) (ℓ₀ + r * t) hsum hnoThree
    have hn_ge : t ≤ n₀ + p * t := by nlinarith
    omega

end Theorem2Iff

/-! ### 3. Remarks 2.3, 5.4, and 5.5 (`\label{rem3}`, `\label{rem1}`, `\label{rem2}`) -/

section Remarks

/-- Over `k(x)` (`CharZero k`), for `U_n = (x - t)^n + (x - 2t)^n`,
`V_m = (x - t)^m - 2(x - 2t)^m`, and `W_ℓ = (x - 2t)^ℓ - 2(x - t)^ℓ`, every diagonal triple
`(n, n, n)` satisfies `U_n + V_n + W_n = 0` via two three-term vanishing subsums. -/
theorem remark2_3_threeTerm_cancellation_example {k : Type*} [Field k] [CharZero k] (t : k) :
    let twoU : (RatFunc k)ˣ := Units.mk0 (2 : RatFunc k) (by norm_num)
    let r₁ : (RatFunc k)ˣ := Units.mk0 (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C t))
      (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero t))
    let r₂ : (RatFunc k)ˣ :=
      Units.mk0 (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (2 * t)))
        (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (2 * t)))
    let a : Fin 2 → (RatFunc k)ˣ := ![1, 1]
    let b : Fin 2 → (RatFunc k)ˣ := ![1, -twoU]
    let c : Fin 2 → (RatFunc k)ˣ := ![-twoU, 1]
    let α : Fin 2 → (RatFunc k)ˣ := ![r₁, r₂]
    ∀ n : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc k)) (fun i ↦ (α i : RatFunc k)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc k)) (fun j ↦ (α j : RatFunc k)) n +
        LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc k)) (fun l ↦ (α l : RatFunc k)) n = 0 ∧
      (a 0 : RatFunc k) * (α 0 : RatFunc k) ^ n + (b 0 : RatFunc k) * (α 0 : RatFunc k) ^ n +
        (c 0 : RatFunc k) * (α 0 : RatFunc k) ^ n = 0 ∧
      (a 1 : RatFunc k) * (α 1 : RatFunc k) ^ n + (b 1 : RatFunc k) * (α 1 : RatFunc k) ^ n +
        (c 1 : RatFunc k) * (α 1 : RatFunc k) ^ n = 0 := by
  intro twoU r₁ r₂ a b c α n
  have htwoU : (twoU : RatFunc k) = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [a, b, c, α, htwoU, LinearRecurrence.binetSeq_apply, Fin.sum_univ_two]
    ring
  · simp [a, b, c, α, htwoU]
    ring
  · simp [a, b, c, α, htwoU]
    ring

/-- When `1 ≤ d` and `a_i α_i^n + b_i β_i^m + c_i γ_i^ℓ = 0` holds for all `i : Fin d` with
`α_i, γ_i` and `β_i, γ_i` multiplicatively independent modulo `kˣ`, all solutions `(n, m, ℓ) ∈ ℕ³`
satisfy `max(n, m, ℓ) ≤ C`. -/
theorem remark4_pairwise_mulIndep_bound {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L) {d : ℕ} (hd : 1 ≤ d)
    (a α b β c γ : Fin d → Lˣ)
    (hαγ_ind : ∀ i : Fin d, IsMulIndepModConstants k L (α i) (γ i))
    (hβγ_ind : ∀ i : Fin d, IsMulIndepModConstants k L (β i) (γ i)) :
    ∃ C : ℕ, ∀ n m ℓ : ℕ,
      (∀ i : Fin d,
        (a i : L) * (α i : L) ^ n + (b i : L) * (β i : L) ^ m +
          (c i : L) * (γ i : L) ^ ℓ = 0) →
      max n (max m ℓ) ≤ C := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let S : Finset (Place k L) :=
    (Divisor.principal hL (a i₀)).support ∪ (Divisor.principal hL (α i₀)).support ∪
      (Divisor.principal hL (b i₀)).support ∪ (Divisor.principal hL (β i₀)).support ∪
      (Divisor.principal hL (c i₀)).support ∪ (Divisor.principal hL (γ i₀)).support
  have ha : a i₀ ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := a i₀) (S := S)
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))))
  have hα : α i₀ ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := α i₀) (S := S)
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))))
  have hb : b i₀ ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := b i₀) (S := S)
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hβ : β i₀ ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := β i₀) (S := S)
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hc : c i₀ ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := c i₀) (S := S)
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have hγ : γ i₀ ∈ Place.sUnits S := mem_sUnits_of_principal_support_subset hL (u := γ i₀) (S := S)
    Finset.subset_union_right
  let M_BM : ℕ := Nat.choose 2 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
  let B₁ : ℕ := M_BM + Divisor.globalHeight hL (c i₀ / a i₀)
  let B₂ : ℕ := M_BM + Divisor.globalHeight hL (c i₀ / b i₀)
  obtain ⟨C₁, hC₁⟩ := exists_max_le_of_height_zpow_div_le hL (α i₀) (γ i₀) (hαγ_ind i₀) B₁
  obtain ⟨C₂, hC₂⟩ := exists_max_le_of_height_zpow_div_le hL (β i₀) (γ i₀) (hβγ_ind i₀) B₂
  refine ⟨max C₁ C₂, fun n m ℓ heq ↦ ?_⟩
  let term : Fin 3 → Lˣ := fun
    | 0 => a i₀ * (α i₀) ^ n
    | 1 => b i₀ * (β i₀) ^ m
    | 2 => c i₀ * (γ i₀) ^ ℓ
  have hterm_mem : ∀ j : Fin 3, term j ∈ Place.sUnits S := fun j ↦ by
    fin_cases j
    · exact (Place.sUnits S).mul_mem ha ((Place.sUnits S).pow_mem hα n)
    · exact (Place.sUnits S).mul_mem hb ((Place.sUnits S).pow_mem hβ m)
    · exact (Place.sUnits S).mul_mem hc ((Place.sUnits S).pow_mem hγ ℓ)
  have ht0 : (term 0 : L) = (a i₀ : L) * (α i₀ : L) ^ n := by simp [term, Units.val_pow_eq_pow_val]
  have ht1 : (term 1 : L) = (b i₀ : L) * (β i₀ : L) ^ m := by simp [term, Units.val_pow_eq_pow_val]
  have ht2 : (term 2 : L) = (c i₀ : L) * (γ i₀ : L) ^ ℓ := by simp [term, Units.val_pow_eq_pow_val]
  have hsum3 : (term 0 : L) + (term 1 : L) + (term 2 : L) = 0 := by
    rw [ht0, ht1, ht2]
    exact heq i₀
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), (term i : L) = 0 := by
    rw [Fin.sum_univ_three]
    exact hsum3
  have hmin : ∀ J : Finset (Fin 3), J.Nonempty → J ⊂ Finset.univ →
      ∑ i ∈ J, (term i : L) ≠ 0 := by
    intro J hJne hJssub hJsum
    have hcard : J.card ≤ 2 := by
      have : J.card < (Finset.univ : Finset (Fin 3)).card := Finset.card_lt_card hJssub
      simp at this
      omega
    rcases eq_or_lt_of_le hcard with hc2 | hc1
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      rw [Finset.sum_pair hxy] at hJsum
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · exact (term 2).ne_zero (by linear_combination hsum3 - hJsum)
      · exact (term 1).ne_zero (by linear_combination hsum3 - hJsum)
      · exact (term 2).ne_zero (by linear_combination hsum3 - hJsum)
      · exact absurd rfl hxy
      · exact (term 0).ne_zero (by linear_combination hsum3 - hJsum)
      · exact (term 1).ne_zero (by linear_combination hsum3 - hJsum)
      · exact (term 0).ne_zero (by linear_combination hsum3 - hJsum)
      · exact absurd rfl hxy
    · have hpos : 0 < J.card := Finset.Nonempty.card_pos hJne
      have hc1' : J.card = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1'
      rw [Finset.sum_singleton] at hJsum
      exact (term x).ne_zero hJsum
  have hBM1 := (brownawellMasser_minimal_zeroSum_bound hL S Finset.univ term
    (fun j _ ↦ hterm_mem j) hsum hmin (Finset.mem_univ 0) (Finset.mem_univ 2)).trans
    (choose_bm_mono_thm2 S (N := 2) (by simp))
  have hBM2 := (brownawellMasser_minimal_zeroSum_bound hL S Finset.univ term
    (fun j _ ↦ hterm_mem j) hsum hmin (Finset.mem_univ 1) (Finset.mem_univ 2)).trans
    (choose_bm_mono_thm2 S (N := 2) (by simp))
  have hH1 : Divisor.globalHeight hL (α i₀ ^ n / γ i₀ ^ ℓ) ≤ B₁ := by
    have hdiv : term 0 / term 2 = (α i₀ ^ n / γ i₀ ^ ℓ) / (c i₀ / a i₀) := Units.ext (by
      simp only [term, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]
      field_simp)
    rw [hdiv] at hBM1
    have hsub := sub_height_le_div hL (α i₀ ^ n / γ i₀ ^ ℓ) (c i₀ / a i₀)
    omega
  have hH2 : Divisor.globalHeight hL (β i₀ ^ m / γ i₀ ^ ℓ) ≤ B₂ := by
    have hdiv : term 1 / term 2 = (β i₀ ^ m / γ i₀ ^ ℓ) / (c i₀ / b i₀) := Units.ext (by
      simp only [term, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]
      field_simp)
    rw [hdiv] at hBM2
    have hsub := sub_height_le_div hL (β i₀ ^ m / γ i₀ ^ ℓ) (c i₀ / b i₀)
    omega
  have hnℓ := hC₁ ℓ n hH1
  have hmℓ := hC₂ ℓ m hH2
  omega

private theorem first_index_bound_of_cross_mulIndep {k L : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (hα_nd : IsNonDegenerate k L α)
    (hαβ : ∀ (i : Fin d₁) (j : Fin d₂), IsMulIndepModConstants k L (α i) (β j))
    (hαγ : ∀ (i : Fin d₁) (l : Fin d₃), IsMulIndepModConstants k L (α i) (γ l)) :
    ∃ C : ℕ, ∀ n m ℓ : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ = 0 →
      n ≤ C := by
  classical
  let i₀ : Fin d₁ := ⟨0, by omega⟩
  let S : Finset (Place k L) :=
    (Finset.univ.biUnion fun i : Fin d₁ ↦ (Divisor.principal hL (a i)).support) ∪
    (Finset.univ.biUnion fun i : Fin d₁ ↦ (Divisor.principal hL (α i)).support) ∪
    (Finset.univ.biUnion fun j : Fin d₂ ↦ (Divisor.principal hL (b j)).support) ∪
    (Finset.univ.biUnion fun j : Fin d₂ ↦ (Divisor.principal hL (β j)).support) ∪
    (Finset.univ.biUnion fun l : Fin d₃ ↦ (Divisor.principal hL (c l)).support) ∪
    (Finset.univ.biUnion fun l : Fin d₃ ↦ (Divisor.principal hL (γ l)).support)
  have ha_mem : ∀ i, a i ∈ Place.sUnits S := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := a i) (S := S)
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d₁ ↦ (Divisor.principal hL (a i')).support)
        (Finset.mem_univ i)).trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans
            (Finset.subset_union_left.trans Finset.subset_union_left)))))
  have hα_mem : ∀ i, α i ∈ Place.sUnits S := fun i ↦
    mem_sUnits_of_principal_support_subset hL (u := α i) (S := S)
      ((Finset.subset_biUnion_of_mem (fun i' : Fin d₁ ↦ (Divisor.principal hL (α i')).support)
        (Finset.mem_univ i)).trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans
            (Finset.subset_union_left.trans Finset.subset_union_left)))))
  have hb_mem : ∀ j, b j ∈ Place.sUnits S := fun j ↦
    mem_sUnits_of_principal_support_subset hL (u := b j) (S := S)
      ((Finset.subset_biUnion_of_mem (fun j' : Fin d₂ ↦ (Divisor.principal hL (b j')).support)
        (Finset.mem_univ j)).trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))))
  have hβ_mem : ∀ j, β j ∈ Place.sUnits S := fun j ↦
    mem_sUnits_of_principal_support_subset hL (u := β j) (S := S)
      ((Finset.subset_biUnion_of_mem (fun j' : Fin d₂ ↦ (Divisor.principal hL (β j')).support)
        (Finset.mem_univ j)).trans (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hc_mem : ∀ l, c l ∈ Place.sUnits S := fun l ↦
    mem_sUnits_of_principal_support_subset hL (u := c l) (S := S)
      ((Finset.subset_biUnion_of_mem (fun l' : Fin d₃ ↦ (Divisor.principal hL (c l')).support)
        (Finset.mem_univ l)).trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have hγ_mem : ∀ l, γ l ∈ Place.sUnits S := fun l ↦
    mem_sUnits_of_principal_support_subset hL (u := γ l) (S := S)
      ((Finset.subset_biUnion_of_mem (fun l' : Fin d₃ ↦ (Divisor.principal hL (γ l')).support)
        (Finset.mem_univ l)).trans Finset.subset_union_right)
  let M_BM : ℕ :=
    Nat.choose (d₁ + d₂ + d₃) 2 * (S.card + Int.toNat (max 0 (2 * (genus k L : ℤ) - 2)))
  let B_same : ℕ := Finset.univ.sup fun i : Fin d₁ ↦ M_BM + Divisor.globalHeight hL (a i / a i₀)
  have hB12 : ∀ j : Fin d₂, ∃ C_j : ℕ, ∀ m n : ℕ,
      Divisor.globalHeight hL (α i₀ ^ n / β j ^ m) ≤ M_BM + Divisor.globalHeight hL (b j / a i₀) →
      max n m ≤ C_j :=
    fun j ↦ exists_max_le_of_height_zpow_div_le hL (α i₀) (β j) (hαβ i₀ j) _
  have hB13 : ∀ l : Fin d₃, ∃ C_l : ℕ, ∀ ℓ n : ℕ,
      Divisor.globalHeight hL (α i₀ ^ n / γ l ^ ℓ) ≤ M_BM + Divisor.globalHeight hL (c l / a i₀) →
      max n ℓ ≤ C_l :=
    fun l ↦ exists_max_le_of_height_zpow_div_le hL (α i₀) (γ l) (hαγ i₀ l) _
  let B₁₂ : ℕ := Finset.univ.sup fun j : Fin d₂ ↦ Classical.choose (hB12 j)
  let B₁₃ : ℕ := Finset.univ.sup fun l : Fin d₃ ↦ Classical.choose (hB13 l)
  refine ⟨max B_same (max B₁₂ B₁₃), fun n m ℓ hsum ↦ ?_⟩
  let term : ThreeIdx d₁ d₂ d₃ → Lˣ := fun
    | Sum.inl i => a i * (α i) ^ n
    | Sum.inr (Sum.inl j) => b j * (β j) ^ m
    | Sum.inr (Sum.inr l) => c l * (γ l) ^ ℓ
  have hterm_mem : ∀ y : ThreeIdx d₁ d₂ d₃, term y ∈ Place.sUnits S := fun y ↦ by
    rcases y with i | (j | l)
    · exact (Place.sUnits S).mul_mem (ha_mem i) ((Place.sUnits S).pow_mem (hα_mem i) n)
    · exact (Place.sUnits S).mul_mem (hb_mem j) ((Place.sUnits S).pow_mem (hβ_mem j) m)
    · exact (Place.sUnits S).mul_mem (hc_mem l) ((Place.sUnits S).pow_mem (hγ_mem l) ℓ)
  have hterm_sum : ∑ y ∈ (Finset.univ : Finset (ThreeIdx d₁ d₂ d₃)), (term y : L) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∀ i, (term (Sum.inl i) : L) = (a i : L) * (α i : L) ^ n :=
      fun i ↦ by simp [term, Units.val_pow_eq_pow_val]
    have h2 : ∀ j, (term (Sum.inr (Sum.inl j)) : L) = (b j : L) * (β j : L) ^ m :=
      fun j ↦ by simp [term, Units.val_pow_eq_pow_val]
    have h3 : ∀ l, (term (Sum.inr (Sum.inr l)) : L) = (c l : L) * (γ l : L) ^ ℓ :=
      fun l ↦ by simp [term, Units.val_pow_eq_pow_val]
    simp_rw [h1, h2, h3]
    simpa [LinearRecurrence.binetSeq_apply, add_assoc] using hsum
  obtain ⟨I, hx₀, _, hIsum, hImin⟩ := exists_minimal_zeroSum_mem Finset.univ
    (fun y : ThreeIdx d₁ d₂ d₃ ↦ (term y : L)) hterm_sum (Finset.mem_univ (Sum.inl i₀))
  obtain ⟨y, hyI, hy_ne⟩ : ∃ y ∈ I, y ≠ Sum.inl i₀ := by
    by_contra hno
    push Not at hno
    have hIeq : I = {Sum.inl i₀} := Finset.Subset.antisymm
      (fun z hz ↦ Finset.mem_singleton.mpr (hno z hz))
      (Finset.singleton_subset_iff.mpr hx₀)
    rw [hIeq, Finset.sum_singleton] at hIsum
    exact (term (Sum.inl i₀)).ne_zero hIsum
  have hIcard : I.card ≤ d₁ + d₂ + d₃ + 1 :=
    (Finset.card_le_univ I).trans (by rw [card_threeIdx]; omega)
  have hBM := brownawellMasser_minimal_zeroSum_bound hL S I term
    (fun z _ ↦ hterm_mem z) hIsum hImin hx₀ hyI
  have hH : Divisor.globalHeight hL (term (Sum.inl i₀) / term y) ≤ M_BM := by
    exact_mod_cast hBM.trans (choose_bm_mono_thm2 S hIcard)
  rcases y with i | (j | l)
  · have hi₀i : i₀ ≠ i := fun h ↦ hy_ne (congrArg Sum.inl h.symm)
    have hn_le : n ≤ B_same :=
      (height_ratio_zpow_bound hL (hα_nd i₀ i hi₀i) M_BM n hH).trans
        (Finset.le_sup (f := fun i' : Fin d₁ ↦ M_BM + Divisor.globalHeight hL (a i' / a i₀))
          (Finset.mem_univ i))
    exact hn_le.trans (le_max_left _ _)
  · have hdiv : term (Sum.inl i₀) / term (Sum.inr (Sum.inl j)) =
        (α i₀ ^ n / β j ^ m) / (b j / a i₀) := Units.ext (by
      simp only [term, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]
      field_simp)
    rw [hdiv] at hH
    have hsub := sub_height_le_div hL (α i₀ ^ n / β j ^ m) (b j / a i₀)
    have hH_z : (Divisor.globalHeight hL ((α i₀ ^ n / β j ^ m) / (b j / a i₀)) : ℤ) ≤ M_BM :=
      Int.ofNat_le.mpr hH
    have hH' : Divisor.globalHeight hL (α i₀ ^ n / β j ^ m) ≤
        M_BM + Divisor.globalHeight hL (b j / a i₀) := by omega
    have hmax_le : max n m ≤ B₁₂ := (Classical.choose_spec (hB12 j) m n hH').trans
      (Finset.le_sup (f := fun j' : Fin d₂ ↦ Classical.choose (hB12 j')) (Finset.mem_univ j))
    exact (le_max_left _ _).trans (hmax_le.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have hdiv : term (Sum.inl i₀) / term (Sum.inr (Sum.inr l)) =
        (α i₀ ^ n / γ l ^ ℓ) / (c l / a i₀) := Units.ext (by
      simp only [term, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]
      field_simp)
    rw [hdiv] at hH
    have hsub := sub_height_le_div hL (α i₀ ^ n / γ l ^ ℓ) (c l / a i₀)
    have hH_z : (Divisor.globalHeight hL ((α i₀ ^ n / γ l ^ ℓ) / (c l / a i₀)) : ℤ) ≤ M_BM :=
      Int.ofNat_le.mpr hH
    have hH' : Divisor.globalHeight hL (α i₀ ^ n / γ l ^ ℓ) ≤
        M_BM + Divisor.globalHeight hL (c l / a i₀) := by omega
    have hmax_le : max n ℓ ≤ B₁₃ := (Classical.choose_spec (hB13 l) ℓ n hH').trans
      (Finset.le_sup (f := fun l' : Fin d₃ ↦ Classical.choose (hB13 l')) (Finset.mem_univ l))
    exact (le_max_left _ _).trans (hmax_le.trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- When three simple non-degenerate recurrences `U_n`, `V_m`, `W_ℓ` (`1 ≤ d₁, d₂, d₃`) have
characteristic roots that are pairwise multiplicatively independent modulo `kˣ` across distinct
recurrences, all solutions `(n, m, ℓ) ∈ ℕ³` to `U_n + V_m + W_ℓ = 0` satisfy `max(n, m, ℓ) ≤ C`. -/
theorem remark4_all_cross_mulIndep_bound {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (hα_nd : IsNonDegenerate k L α) (hβ_nd : IsNonDegenerate k L β)
    (hγ_nd : IsNonDegenerate k L γ)
    (hαβ : ∀ (i : Fin d₁) (j : Fin d₂), IsMulIndepModConstants k L (α i) (β j))
    (hαγ : ∀ (i : Fin d₁) (l : Fin d₃), IsMulIndepModConstants k L (α i) (γ l))
    (hβγ : ∀ (j : Fin d₂) (l : Fin d₃), IsMulIndepModConstants k L (β j) (γ l)) :
    ∃ C : ℕ, ∀ n m ℓ : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m +
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ = 0 →
      max n (max m ℓ) ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    first_index_bound_of_cross_mulIndep hL hd₁ a α b β c γ hα_nd hαβ hαγ
  obtain ⟨C₂, hC₂⟩ :=
    first_index_bound_of_cross_mulIndep hL hd₂ b β a α c γ hβ_nd
      (fun j i ↦ (hαβ i j).symm) hβγ
  obtain ⟨C₃, hC₃⟩ :=
    first_index_bound_of_cross_mulIndep hL hd₃ c γ a α b β hγ_nd
      (fun l i ↦ (hαγ i l).symm) (fun l j ↦ (hβγ j l).symm)
  refine ⟨max C₁ (max C₂ C₃), fun n m ℓ hsum ↦ ?_⟩
  have hn := hC₁ n m ℓ hsum
  have hm := hC₂ m n ℓ (by linear_combination hsum)
  have hl := hC₃ ℓ n m (by linear_combination hsum)
  omega

/-- When `a_i α_i^{n₀} + b_i β_i^{m₀} + c_i γ_i^{ℓ₀} = 0` for all `i : Fin d`, and
`(β_i / α_i)^{r_i} = (γ_i / α_i)^{t_i} = 1` with `0 < r_i, 0 < t_i`, setting
`h := Finset.univ.lcm (fun i ↦ Nat.lcm (r i) (t i))` gives `0 < h` and
`U_{n₀ + h u} + V_{m₀ + h u} + W_{ℓ₀ + h u} = 0` for every `u : ℕ`. -/
theorem remark5_mulDep_equal_step_family {L : Type*} [Field L] {d : ℕ}
    (a α b β c γ : Fin d → Lˣ) (r t : Fin d → ℕ)
    (hr : ∀ i : Fin d, 0 < r i) (ht : ∀ i : Fin d, 0 < t i)
    (hdep_β : ∀ i : Fin d, ((β i : L) / (α i : L)) ^ (r i) = 1)
    (hdep_γ : ∀ i : Fin d, ((γ i : L) / (α i : L)) ^ (t i) = 1)
    (n₀ m₀ ℓ₀ : ℕ)
    (hinit : ∀ i : Fin d,
      (a i : L) * (α i : L) ^ n₀ + (b i : L) * (β i : L) ^ m₀ +
        (c i : L) * (γ i : L) ^ ℓ₀ = 0) :
    let h : ℕ := Finset.univ.lcm (fun i : Fin d ↦ Nat.lcm (r i) (t i))
    0 < h ∧ ∀ u : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) (n₀ + h * u) +
        LinearRecurrence.binetSeq (fun i ↦ (b i : L)) (fun i ↦ (β i : L)) (m₀ + h * u) +
        LinearRecurrence.binetSeq (fun i ↦ (c i : L)) (fun i ↦ (γ i : L)) (ℓ₀ + h * u) = 0 := by
  intro h
  have hlcm_pos : ∀ s : Finset (Fin d),
      (∀ i ∈ s, 0 < Nat.lcm (r i) (t i)) →
      0 < s.lcm (fun i : Fin d ↦ Nat.lcm (r i) (t i)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' _ ih =>
      rw [Finset.lcm_insert]
      exact Nat.lcm_pos (hs a (Finset.mem_insert_self a s'))
        (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  refine ⟨hlcm_pos Finset.univ fun i _ ↦ Nat.lcm_pos (hr i) (ht i), fun u ↦ ?_⟩
  simp only [LinearRecurrence.binetSeq_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdvd_lcm : Nat.lcm (r i) (t i) ∣ h := Finset.dvd_lcm (Finset.mem_univ i)
  obtain ⟨k₁, hk₁⟩ := (Nat.dvd_lcm_left (r i) (t i)).trans hdvd_lcm
  obtain ⟨k₂, hk₂⟩ := (Nat.dvd_lcm_right (r i) (t i)).trans hdvd_lcm
  have hβ_pow : ((β i : L) / (α i : L)) ^ (h * u) = 1 := by
    rw [hk₁, mul_assoc, pow_mul, hdep_β i, one_pow]
  have hγ_pow : ((γ i : L) / (α i : L)) ^ (h * u) = 1 := by
    rw [hk₂, mul_assoc, pow_mul, hdep_γ i, one_pow]
  have hβ_eq : (β i : L) ^ (h * u) = (α i : L) ^ (h * u) := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero (h * u) (α i).ne_zero)] at hβ_pow
    exact hβ_pow
  have hγ_eq : (γ i : L) ^ (h * u) = (α i : L) ^ (h * u) := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero (h * u) (α i).ne_zero)] at hγ_pow
    exact hγ_pow
  calc (a i : L) * (α i : L) ^ (n₀ + h * u) + (b i : L) * (β i : L) ^ (m₀ + h * u) +
        (c i : L) * (γ i : L) ^ (ℓ₀ + h * u)
      = (a i : L) * ((α i : L) ^ n₀ * (α i : L) ^ (h * u)) +
          (b i : L) * ((β i : L) ^ m₀ * (β i : L) ^ (h * u)) +
          (c i : L) * ((γ i : L) ^ ℓ₀ * (γ i : L) ^ (h * u)) := by
        rw [pow_add, pow_add, pow_add]
    _ = ((a i : L) * (α i : L) ^ n₀ + (b i : L) * (β i : L) ^ m₀ +
          (c i : L) * (γ i : L) ^ ℓ₀) * (α i : L) ^ (h * u) := by
        rw [hβ_eq, hγ_eq]
        ring
    _ = 0 := by rw [hinit i, zero_mul]

/-- Whenever steps `p, q, w` satisfy `β_i^q = α_i^p` and `γ_i^w = α_i^p` for all `i : Fin d` and
`(n₀, m₀, ℓ₀)` solves `a_i α_i^{n₀} + b_i β_i^{m₀} + c_i γ_i^{ℓ₀} = 0` for all `i`, the
synchronized progression `(n₀ + p u, m₀ + q u, ℓ₀ + w u)` solves `U_n + V_m + W_ℓ = 0` for every
`u : ℕ`. -/
theorem remark5_mulDep_scaled_step_family {L : Type*} [CommRing L] {d : ℕ}
    (a α b β c γ : Fin d → Lˣ) (p q w n₀ m₀ ℓ₀ : ℕ)
    (hβ_step : ∀ i : Fin d, (β i : L) ^ q = (α i : L) ^ p)
    (hγ_step : ∀ i : Fin d, (γ i : L) ^ w = (α i : L) ^ p)
    (hinit : ∀ i : Fin d,
      (a i : L) * (α i : L) ^ n₀ + (b i : L) * (β i : L) ^ m₀ +
        (c i : L) * (γ i : L) ^ ℓ₀ = 0) (u : ℕ) :
    LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) (n₀ + p * u) +
      LinearRecurrence.binetSeq (fun i ↦ (b i : L)) (fun i ↦ (β i : L)) (m₀ + q * u) +
      LinearRecurrence.binetSeq (fun i ↦ (c i : L)) (fun i ↦ (γ i : L)) (ℓ₀ + w * u) = 0 := by
  simp only [LinearRecurrence.binetSeq_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  calc (a i : L) * (α i : L) ^ (n₀ + p * u) + (b i : L) * (β i : L) ^ (m₀ + q * u) +
        (c i : L) * (γ i : L) ^ (ℓ₀ + w * u)
      = ((a i : L) * (α i : L) ^ n₀) * ((α i : L) ^ p) ^ u +
          ((b i : L) * (β i : L) ^ m₀) * ((β i : L) ^ q) ^ u +
          ((c i : L) * (γ i : L) ^ ℓ₀) * ((γ i : L) ^ w) ^ u := by
        rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
        ring
    _ = ((a i : L) * (α i : L) ^ n₀ + (b i : L) * (β i : L) ^ m₀ +
          (c i : L) * (γ i : L) ^ ℓ₀) * ((α i : L) ^ p) ^ u := by
        rw [hβ_step i, hγ_step i]
        ring
    _ = 0 := by rw [hinit i, zero_mul]

end Remarks

end Papers.arxiv_2408_09448
