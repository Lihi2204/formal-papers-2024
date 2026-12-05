module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05279.EchoingArithmetic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Rational-Transcendental Dichotomy for Echoing Words

Proof of the main dichotomy theorem (`transcendental_or_mem_adjoin_of_isEchoing`) for echoing
words over an algebraic base `β : ℂ` with `1 < ‖β‖`: for every echoing word `u : ℕ → Fin b`,
`wordValue u β` is either transcendental over `ℚ` or belongs to `IntermediateField.adjoin ℚ {β}`.

## Main declarations

* `transcendental_or_mem_adjoin_of_isEchoing`: rational-transcendental dichotomy for echoing words
  over an algebraic base `β : ℂ` with `1 < ‖β‖`.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{thm:main}` (lines 911–1076): `transcendental_or_mem_adjoin_of_isEchoing`.

## Formalization Notes

* Proof-step note (`\label{thm:main}`, `CobhamPisotarXiv.tex:1060-1061`): the paper's proof applies
  the Laurent gap proposition claiming `deg(P_n) = O(s_n)`, which requires the upper gap bound
  `d(I_{n,j}, I_{n,j+1}) ≪ s_n` present in strongly echoing words rather
  than echoing words, and implicitly treats `α` as nonzero in the linear
  form `L`. Here the exact statement of `\label{thm:main}` is proved unconditionally for all
  `IsEchoing` words via strong induction on the active mismatch blocks (eliminating nonzero block
  relations without an upper gap bound and handling `α = 0` directly via `0 ∈ ℚ(β)`).
-/

@[expose] public section

open AbsoluteValue Finset Height IntermediateField Module NumberField

namespace Papers.arxiv_2405_05279

/-- Asymptotic limit analysis of a linear relation
`α₁ * β ^ s_n + α₂ * β ^ r_n + α₃ * a₃(n) + ∑_{j ∈ J'} α_J(j) * a_J(n, j) = 0`
along an infinite index set `A'`: dividing by `β ^ s_n` yields `α₁ + α₃ * wordValue u β = 0`
(putting `wordValue u β ∈ K` whenever `α₃ ≠ 0`), and when `α₃ = 0` dividing by `β ^ r_n` yields
`α₁ = α₂ = α₃ = 0`. -/
theorem asymptotic_rel_cases {b : ℕ} {u : ℕ → Fin b} {β : ℂ} (hβ_norm : 1 < ‖β‖)
    {K : IntermediateField ℚ ℂ} (bK : K) (hbK_coe : (bK : ℂ) = β)
    {r s : ℕ → ℕ} {I : ℕ → ℕ → Finset ℕ} (hrs : ∀ n, r n < s n) (h0 : ∀ n, I n 0 = {0})
    (hInt : ∀ n j, IsNatInterval (I n j)) (hLt : ∀ n j, NatIntervalLt (I n j) (I n (j + 1)))
    (hs : StrictMono s) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {N_base : ℕ} (hn₁ : ∀ n ≥ N_base, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ))
    (hn₂ : ∀ n ≥ N_base, ∀ j h₁ h₂, c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ))
    {J' : Finset ℕ} (hJ' : ∀ j ∈ J', 1 ≤ j) {A' : Set ℕ} (hA' : A'.Infinite)
    (hAN : ∀ n ∈ A', N_base ≤ n) (α₁ α₂ α₃ : K) (αJ : {j : ℕ // j ∈ J'} → K)
    (hrel : ∀ n ∈ A', α₁ * bK ^ s n + α₂ * bK ^ r n + α₃ * a3Elem u bK (r n) (s n) +
      ∑ j : {j : ℕ // j ∈ J'}, αJ j * ajElem u bK (r n) (s n) (I n j.1) = 0) :
    ((α₁ : ℂ) + (α₃ : ℂ) * wordValue u β = 0) ∧
      (wordValue u β ∈ K ∨ (α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 0)) := by
  classical
  set α : ℂ := wordValue u β
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_norm
  have hβ_ne : β ≠ 0 := fun h ↦ by rw [h, norm_zero] at hβ_norm; linarith
  have hinv_lt : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ_norm
  have haJ_small (j : {j : ℕ // j ∈ J'}) (η : ℝ) (hη : 0 < η) :
      ∃ N : ℕ, ∀ n ∈ A', N ≤ n → ‖((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ)‖ < η := by
    have h1sub : 0 < 1 - ‖β‖⁻¹ := sub_pos.mpr hinv_lt
    have hden_pos : 0 < (b : ℝ) / (1 - ‖β‖⁻¹) + 1 := by positivity
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hη hden_pos) hinv_lt
    refine ⟨Nat.ceil ((M : ℝ) / c₂) + 1, fun n hn hnM ↦ ?_⟩
    have hnb : N_base ≤ n := hAN n hn
    have hmin_ge : M ≤ (I n j.1).min' (hInt n j.1).nonempty := by
      have hj1 : 1 ≤ j.1 := hJ' j.1 j.2
      have hdist0 := hn₂ n hnb 0 (hInt n 0).nonempty (hInt n 1).nonempty
      rw [natSetDist_eq_min_sub_max (hLt n 0)] at hdist0
      have hmax0 : (I n 0).max' (hInt n 0).nonempty = 0 :=
        Finset.mem_singleton.mp (h0 n ▸ (I n 0).max'_mem (hInt n 0).nonempty)
      rw [hmax0, Nat.sub_zero] at hdist0
      have h1_le_j :
          (I n 1).min' (hInt n 1).nonempty ≤ (I n j.1).min' (hInt n j.1).nonempty := by
        rcases eq_or_lt_of_le hj1 with hj_eq | hj_gt
        · simp [← hj_eq]
        · exact (NatIntervalLt.of_chain_lt (fun q ↦ (hInt n q).nonempty) (hLt n) hj_gt
            _ ((I n 1).min'_mem (hInt n 1).nonempty)
            _ ((I n j.1).min'_mem (hInt n j.1).nonempty)).le
      have hs_id : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr (hs.id_le n)
      have hM_le : (M : ℝ) ≤ c₂ * (s n : ℝ) := by
        have h1 : (M : ℝ) / c₂ ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((M : ℝ) / c₂) ≤ n))
        have h2 : (M : ℝ) ≤ (n : ℝ) * c₂ := (div_le_iff₀ hc₂).mp h1
        have h3 : c₂ * (n : ℝ) ≤ c₂ * (s n : ℝ) := mul_le_mul_of_nonneg_left hs_id hc₂.le
        linarith
      exact Nat.cast_le.mp ((hM_le.trans hdist0).trans (Nat.cast_le.mpr h1_le_j))
    calc ‖((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ)‖
        ≤ (b : ℝ) / (1 - ‖β‖⁻¹) * (‖β‖⁻¹) ^ ((I n j.1).min' (hInt n j.1).nonempty) :=
          norm_ajElem_le u hβ_norm bK hbK_coe (r n) (s n) (hInt n j.1).nonempty
      _ ≤ ((b : ℝ) / (1 - ‖β‖⁻¹) + 1) * (‖β‖⁻¹) ^ M :=
          mul_le_mul (by linarith)
            (pow_le_pow_of_le_one (inv_nonneg.mpr hβ_pos.le) hinv_lt.le hmin_ge)
            (by positivity) (by positivity)
      _ < η := by rwa [lt_div_iff₀' hden_pos] at hM
  have hlim1 : (α₁ : ℂ) + (α₃ : ℂ) * α = 0 := by
    refine eq_zero_of_infinite_norm_lt hA' fun η hη ↦ ?_
    let M_sum : ℝ :=
      ‖(α₂ : ℂ)‖ + ‖(α₃ : ℂ)‖ * ((b : ℝ) / (‖β‖ - 1) + (b : ℝ) / (1 - ‖β‖⁻¹)) +
        ∑ j : {j : ℕ // j ∈ J'}, ‖(αJ j : ℂ)‖ + 1
    have hM_sum_pos : 0 < M_sum := by
      have h1 : 0 ≤ ∑ j : {j : ℕ // j ∈ J'}, ‖(αJ j : ℂ)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h2 : 0 ≤ (b : ℝ) / (‖β‖ - 1) + (b : ℝ) / (1 - ‖β‖⁻¹) :=
        add_nonneg (div_nonneg (Nat.cast_nonneg b) (sub_pos.mpr hβ_norm).le)
          (div_nonneg (Nat.cast_nonneg b) (sub_pos.mpr hinv_lt).le)
      have h3 : 0 ≤ ‖(α₃ : ℂ)‖ * ((b : ℝ) / (‖β‖ - 1) + (b : ℝ) / (1 - ‖β‖⁻¹)) :=
        mul_nonneg (norm_nonneg _) h2
      linarith [norm_nonneg (α₂ : ℂ)]
    let η' : ℝ := η / M_sum
    have hη' : 0 < η' := div_pos hη hM_sum_pos
    obtain ⟨P, hP⟩ := exists_pow_lt_of_lt_one hη' hinv_lt
    choose NJ hNJ using fun j : {j : ℕ // j ∈ J'} ↦ haJ_small j η' hη'
    let N_Jmax : ℕ := Finset.univ.sup NJ
    refine ⟨max (max P (Nat.ceil ((P : ℝ) / c₁) + 1)) N_Jmax, fun n hn hnN ↦ ?_⟩
    have hnb : N_base ≤ n := hAN n hn
    have hrelC : (α₁ : ℂ) * β ^ s n + (α₂ : ℂ) * β ^ r n +
        (α₃ : ℂ) * ((a3Elem u bK (r n) (s n) : K) : ℂ) +
        ∑ j : {j : ℕ // j ∈ J'},
          (αJ j : ℂ) * ((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) = 0 := by
      have := congrArg (algebraMap K ℂ) (hrel n hn)
      simpa [hbK_coe] using this
    have hdiv_eq : (α₁ : ℂ) + (α₃ : ℂ) * α =
        -((α₂ : ℂ) * (β ^ r n / β ^ s n) +
          (α₃ : ℂ) * (((a3Elem u bK (r n) (s n) : K) : ℂ) / β ^ s n - α) +
          ∑ j : {j : ℕ // j ∈ J'},
            (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ s n)) := by
      have hpow_ne : β ^ s n ≠ 0 := pow_ne_zero _ hβ_ne
      have h0div := congrArg (· / β ^ s n) hrelC
      rw [zero_div] at h0div
      have hstep : (α₁ : ℂ) + (α₂ : ℂ) * (β ^ r n / β ^ s n) +
          (α₃ : ℂ) * (((a3Elem u bK (r n) (s n) : K) : ℂ) / β ^ s n) +
          ∑ j : {j : ℕ // j ∈ J'},
            (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ s n) = 0 := by
        rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ hpow_ne, Finset.sum_div] at h0div
        simpa [mul_div_assoc] using h0div
      linear_combination hstep
    have hs_id : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr (hs.id_le n)
    have hsr_ge : P ≤ s n - r n := by
      have h1 : (P : ℝ) / c₁ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
          have : Nat.ceil ((P : ℝ) / c₁) + 1 ≤ n :=
            (le_max_right _ _).trans ((le_max_left _ _).trans hnN)
          omega))
      have h2 : (P : ℝ) ≤ c₁ * (s n : ℝ) := by
        have h1' : (P : ℝ) ≤ (n : ℝ) * c₁ := (div_le_iff₀ hc₁).mp h1
        have h2' : c₁ * (n : ℝ) ≤ c₁ * (s n : ℝ) := mul_le_mul_of_nonneg_left hs_id hc₁.le
        linarith
      exact Nat.cast_le.mp (h2.trans (hn₁ n hnb))
    have hs_ge : P ≤ s n :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans hnN)).trans (hs.id_le n)
    have hpow_sr : (‖β‖⁻¹) ^ (s n - r n) < η' :=
      (pow_le_pow_of_le_one (inv_nonneg.mpr hβ_pos.le) hinv_lt.le hsr_ge).trans_lt hP
    have hpow_s : (‖β‖⁻¹) ^ s n < η' :=
      (pow_le_pow_of_le_one (inv_nonneg.mpr hβ_pos.le) hinv_lt.le hs_ge).trans_lt hP
    have hbrs : ‖β ^ r n / β ^ s n‖ < η' := by
      have hpow_eq : ‖β‖ ^ s n = ‖β‖ ^ r n * ‖β‖ ^ (s n - r n) := by
        rw [← pow_add, Nat.add_sub_of_le (hrs n).le]
      rw [norm_div, norm_pow, norm_pow, hpow_eq, div_mul_eq_div_div,
        div_self (pow_ne_zero _ hβ_pos.ne'), one_div, ← inv_pow]
      exact hpow_sr
    have ha3_lt : ‖((a3Elem u bK (r n) (s n) : K) : ℂ) / β ^ s n - α‖ ≤
        ((b : ℝ) / (‖β‖ - 1) + (b : ℝ) / (1 - ‖β‖⁻¹)) * η' := by
      have h := norm_a3Elem_div_pow_sub_wordValue_le u hβ_norm bK hbK_coe (hrs n).le
      have h1 := mul_le_mul_of_nonneg_left hpow_s.le
        (div_nonneg (Nat.cast_nonneg b) (sub_pos.mpr hβ_norm).le)
      have h2 := mul_le_mul_of_nonneg_left hpow_sr.le
        (div_nonneg (Nat.cast_nonneg b) (sub_pos.mpr hinv_lt).le)
      linarith
    have hsumJ_lt : ‖∑ j : {j : ℕ // j ∈ J'},
        (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ s n)‖ ≤
        (∑ j : {j : ℕ // j ∈ J'}, ‖(αJ j : ℂ)‖) * η' := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_div, norm_pow]
      have hj_lt : ‖((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ)‖ < η' :=
        hNJ j n hn ((Finset.le_sup (f := NJ) (Finset.mem_univ j)).trans
          ((le_max_right _ _).trans hnN))
      have hdiv_le : ‖((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ)‖ / ‖β‖ ^ s n ≤
          ‖((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ)‖ :=
        div_le_self (norm_nonneg _) (one_le_pow₀ hβ_norm.le)
      exact mul_le_mul_of_nonneg_left (hdiv_le.trans hj_lt.le) (norm_nonneg _)
    have htri : ‖(α₂ : ℂ) * (β ^ r n / β ^ s n) +
        (α₃ : ℂ) * (((a3Elem u bK (r n) (s n) : K) : ℂ) / β ^ s n - α) +
        ∑ j : {j : ℕ // j ∈ J'},
          (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ s n)‖ ≤
        (M_sum - 1) * η' := by
      have h_ab := norm_add_le
        ((α₂ : ℂ) * (β ^ r n / β ^ s n) +
          (α₃ : ℂ) * (((a3Elem u bK (r n) (s n) : K) : ℂ) / β ^ s n - α))
        (∑ j : {j : ℕ // j ∈ J'},
          (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ s n))
      have h_a := norm_add_le
        ((α₂ : ℂ) * (β ^ r n / β ^ s n))
        ((α₃ : ℂ) * (((a3Elem u bK (r n) (s n) : K) : ℂ) / β ^ s n - α))
      have ht1 : ‖(α₂ : ℂ) * (β ^ r n / β ^ s n)‖ ≤ ‖(α₂ : ℂ)‖ * η' := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hbrs.le (norm_nonneg _)
      have ht2 : ‖(α₃ : ℂ) * (((a3Elem u bK (r n) (s n) : K) : ℂ) / β ^ s n - α)‖ ≤
          ‖(α₃ : ℂ)‖ * ((b : ℝ) / (‖β‖ - 1) + (b : ℝ) / (1 - ‖β‖⁻¹)) * η' := by
        rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left ha3_lt (norm_nonneg _)
      have heqM : ‖(α₂ : ℂ)‖ * η' +
          ‖(α₃ : ℂ)‖ * ((b : ℝ) / (‖β‖ - 1) + (b : ℝ) / (1 - ‖β‖⁻¹)) * η' +
          (∑ j : {j : ℕ // j ∈ J'}, ‖(αJ j : ℂ)‖) * η' = (M_sum - 1) * η' := by
        dsimp only [M_sum]; ring
      linarith
    rw [hdiv_eq, norm_neg]
    calc ‖(α₂ : ℂ) * (β ^ r n / β ^ s n) +
          (α₃ : ℂ) * (((a3Elem u bK (r n) (s n) : K) : ℂ) / β ^ s n - α) +
          ∑ j : {j : ℕ // j ∈ J'},
            (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ s n)‖
        ≤ (M_sum - 1) * η' := htri
      _ < M_sum * η' := by nlinarith
      _ = η := mul_div_cancel₀ η hM_sum_pos.ne'
  refine ⟨hlim1, ?_⟩
  by_cases hα₃ : α₃ ≠ 0
  · left
    have hα₃C : (α₃ : ℂ) ≠ 0 := fun h0 ↦ hα₃ (Subtype.ext h0)
    have hα_eq : α = ((-α₁ / α₃ : K) : ℂ) := by
      change α = -(α₁ : ℂ) / (α₃ : ℂ)
      exact eq_div_of_mul_eq hα₃C (by linear_combination hlim1)
    exact hα_eq ▸ (-α₁ / α₃).2
  push Not at hα₃
  right
  have hα₁ : α₁ = 0 := Subtype.ext (by simpa [hα₃] using hlim1)
  refine ⟨hα₁, ?_, hα₃⟩
  refine Subtype.ext (eq_zero_of_infinite_norm_lt hA' fun η hη ↦ ?_)
  let M_J : ℝ := (∑ j : {j : ℕ // j ∈ J'}, ‖(αJ j : ℂ)‖) + 1
  have hMJ_pos : 0 < M_J := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (αJ j : ℂ)]
  let η' : ℝ := η / M_J
  have hη' : 0 < η' := div_pos hη hMJ_pos
  choose NJ hNJ using fun j : {j : ℕ // j ∈ J'} ↦ haJ_small j η' hη'
  refine ⟨Finset.univ.sup NJ, fun n hn hnN ↦ ?_⟩
  have hrelC : (α₂ : ℂ) * β ^ r n +
      ∑ j : {j : ℕ // j ∈ J'},
        (αJ j : ℂ) * ((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) = 0 := by
    have := congrArg (algebraMap K ℂ) (hrel n hn)
    simpa [hα₁, hα₃, hbK_coe] using this
  have hdiv : (α₂ : ℂ) =
      -∑ j : {j : ℕ // j ∈ J'},
        (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ r n) := by
    have hpow_ne : β ^ r n ≠ 0 := pow_ne_zero _ hβ_ne
    have h0div := congrArg (· / β ^ r n) hrelC
    rw [zero_div, add_div, mul_div_cancel_right₀ _ hpow_ne, Finset.sum_div] at h0div
    have hstep : (α₂ : ℂ) +
        ∑ j : {j : ℕ // j ∈ J'},
          (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ r n) = 0 := by
      simpa [mul_div_assoc] using h0div
    linear_combination hstep
  rw [hdiv, norm_neg]
  have hsum_le : ‖∑ j : {j : ℕ // j ∈ J'},
      (αJ j : ℂ) * (((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ) / β ^ r n)‖ ≤
      (∑ j : {j : ℕ // j ∈ J'}, ‖(αJ j : ℂ)‖) * η' := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_div, norm_pow]
    have hj_lt : ‖((ajElem u bK (r n) (s n) (I n j.1) : K) : ℂ)‖ < η' :=
      hNJ j n hn ((Finset.le_sup (f := NJ) (Finset.mem_univ j)).trans hnN)
    exact mul_le_mul_of_nonneg_left
      ((div_le_self (norm_nonneg _) (one_le_pow₀ hβ_norm.le)).trans hj_lt.le) (norm_nonneg _)
  calc _ ≤ (M_J - 1) * η' := hsum_le.trans_eq (by dsimp only [M_J]; ring)
    _ < M_J * η' := by nlinarith
    _ = η := mul_div_cancel₀ η hMJ_pos.ne'

/-- **Rational-transcendental dichotomy for echoing words.**
For any echoing infinite word `u : ℕ → Fin b` and any `ℚ`-algebraic complex number `β` with
`1 < ‖β‖`, `wordValue u β` is either transcendental over `ℚ` or lies in
`IntermediateField.adjoin ℚ {β}`. -/
theorem transcendental_or_mem_adjoin_of_isEchoing {b : ℕ} {u : ℕ → Fin b}
    (hu : IsEchoing u) {β : ℂ} (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue u β) ∨
      wordValue u β ∈ IntermediateField.adjoin ℚ ({β} : Set ℂ) := by
  classical
  by_cases hmem : wordValue u β ∈ IntermediateField.adjoin ℚ ({β} : Set ℂ)
  · exact Or.inr hmem
  left
  intro hα_alg
  set α : ℂ := wordValue u β
  have hα_ne : α ≠ 0 := fun h0 ↦ hmem (h0 ▸ zero_mem _)
  have hβ_ne : β ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβ_norm; linarith
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_norm
  have hlogβ : 0 < Real.log ‖β‖ := Real.log_pos hβ_norm
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβ_alg.isIntegral
  have : NumberField K := {}
  let F : IntermediateField K ℂ := IntermediateField.adjoin K ({α} : Set ℂ)
  have hα_intK : IsIntegral K α := hα_alg.isIntegral.tower_top
  have : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional hα_intK
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
  let bK : K := ⟨β, IntermediateField.subset_adjoin ℚ {β} (Set.mem_singleton β)⟩
  have hbK_coe : (bK : ℂ) = β := rfl
  have hbK_ne : bK ≠ 0 := fun h0 ↦ hβ_ne (congrArg Subtype.val h0)
  let αF : F := ⟨α, IntermediateField.subset_adjoin K {α} (Set.mem_singleton α)⟩
  have hαF_ne : αF ≠ 0 := fun h0 ↦ hα_ne (congrArg Subtype.val h0)
  let v₀ : InfinitePlace K := InfinitePlace.mk (algebraMap K ℂ)
  have hv₀_apply (x : K) : v₀ x = ‖(x : ℂ)‖ := by simp [v₀]
  have hv₀_mult_pos : (0 : ℝ) < (v₀.mult : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero v₀.mult_ne_zero)
  let w₀ : AbsoluteValue F ℝ :=
    { toFun := fun x ↦ ‖(x : ℂ)‖
      map_mul' := fun x y ↦ by change ‖(x : ℂ) * (y : ℂ)‖ = _; exact norm_mul _ _
      nonneg' := fun x ↦ norm_nonneg _
      eq_zero' := fun x ↦ by
        rw [norm_eq_zero]; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h]; rfl⟩
      add_le' := fun x y ↦ norm_add_le _ _ }
  have hw₀_lo : w₀.LiesOver v₀.1 := ⟨AbsoluteValue.ext fun x ↦ by
    change ‖((algebraMap K F x : F) : ℂ)‖ = v₀ x
    rw [hv₀_apply]; rfl⟩
  let Sfin : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hbK_ne).toFinset
  have hSb : ∀ w : FinitePlace K, w ∉ Sfin → w bK = 1 := fun w hw ↦ by
    by_contra hne; exact hw ((FinitePlace.hasFiniteMulSupport hbK_ne).mem_toFinset.mpr hne)
  let W_S : ℕ := Module.finrank ℚ K + Sfin.card
  have hWS_pos : (0 : ℝ) < (W_S : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (Module.finrank_pos (R := ℚ) (M := K)) (Nat.le_add_right _ _)
  obtain ⟨κ, hκ2, hκb, hκ_inf, hκ_fin⟩ := exists_kappa_bound Sfin b bK
  have hκ1 : 1 < κ := by linarith
  have hlogκ : 0 < Real.log κ := Real.log_pos hκ1
  let ε : ℝ := (v₀.mult : ℝ) * Real.log ‖β‖ / (4 * (W_S : ℝ) * Real.log κ)
  have hε_pos : 0 < ε := by positivity
  let ρ : ℝ := max 1 ((4 * (W_S : ℝ) * Real.log κ) / ((v₀.mult : ℝ) * Real.log ‖β‖))
  obtain ⟨r, s, I, hrs, h0, hInt, hLt, hcov, ⟨δ₀, hδ₀, n₀, hn₀⟩, hs,
      ⟨c₁, hc₁, n₁, hn₁⟩, ⟨c₂, hc₂, n₂, hn₂⟩⟩ := isEchoing_iff.mp hu ε hε_pos
  let δ : ℕ := max δ₀ (Nat.ceil (ρ / c₂) + 1)
  have hδ1 : 1 ≤ δ := hδ₀.trans (le_max_left _ _)
  have hδ_ge : δ₀ ≤ δ := le_max_left _ _
  have hρ_le : ρ ≤ (δ : ℝ) * c₂ := by
    have h1 : ρ / c₂ ≤ (δ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (ρ / c₂) ≤ δ))
    exact (div_le_iff₀ hc₂).mp h1
  let N_base : ℕ := max n₀ (max n₁ n₂)
  let t : ℕ → ℕ := fun n ↦ (I n δ).max' (hInt n δ).nonempty
  have ht_ge_ρ (n : ℕ) (hn : N_base ≤ n) : ρ * (s n : ℝ) ≤ (t n : ℝ) :=
    (mul_le_mul_of_nonneg_right hρ_le (Nat.cast_nonneg _)).trans
      (max'_ge_mul_c2 (hInt n) (hLt n)
        (hn₂ n (le_trans (le_max_right _ _) ((le_max_right _ _).trans hn))) δ)
  have hs_le_t (n : ℕ) (hn : N_base ≤ n) : s n ≤ t n := by
    have h1 : (s n : ℝ) ≤ (t n : ℝ) :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)).trans (ht_ge_ρ n hn)
    exact_mod_cast h1
  have ht_pos (n : ℕ) : 1 ≤ t n := by
    have h0δ := NatIntervalLt.of_chain_lt (fun j ↦ (hInt n j).nonempty) (hLt n)
      (by omega : 0 < δ) 0 (by rw [h0 n]; exact Finset.mem_singleton_self 0)
      (t n) ((I n δ).max'_mem (hInt n δ).nonempty)
    omega
  have hcard_sum_le (n : ℕ) (hn : N_base ≤ n) (J' : Finset ℕ) (hJ' : J' ⊆ Finset.Icc 1 δ) :
      ((∑ j ∈ J', (I n j).card : ℕ) : ℝ) ≤ ε * (t n : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 δ : Set ℕ) (I n) := fun j₁ _ j₂ _ hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (NatIntervalLt.of_chain_lt (fun j ↦ (hInt n j).nonempty) (hLt n) hlt).disjoint
      · exact (NatIntervalLt.of_chain_lt (fun j ↦ (hInt n j).nonempty) (hLt n) hgt).disjoint.symm
    have hle1 : ∑ j ∈ J', (I n j).card ≤ ((Finset.Icc 1 δ).biUnion (I n)).card := by
      rw [Finset.card_biUnion hdisj]; exact Finset.sum_le_sum_of_subset hJ'
    have hneS : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty :=
      biUnion_Icc_one_nonempty (fun j ↦ (hInt n j).nonempty) hδ1
    have hden := hn₀ δ hδ_ge n (le_trans (le_max_left _ _) hn) hneS
    rw [finsetDensity_def, max'_biUnion_Icc_one_eq_max' (fun j ↦ (hInt n j).nonempty)
      (hLt n) hδ1 hneS] at hden
    have htR_pos : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast ht_pos n
    exact (Nat.cast_le.mpr hle1).trans ((div_le_iff₀ htR_pos).mp hden)
  let a₁ : ℕ → K := fun n ↦ bK ^ s n
  let a₂ : ℕ → K := fun n ↦ bK ^ r n
  let a₃ : ℕ → K := fun n ↦ a3Elem u bK (r n) (s n)
  let aJ : ℕ → ℕ → K := fun n j ↦ ajElem u bK (r n) (s n) (I n j)
  let C_H : ℝ := 3 * (W_S : ℝ) * Real.log κ / Real.log ‖β‖
  have hCH_pos : 0 < C_H := by positivity
  let C₀ : ℝ := (b : ℝ) / (‖β‖ - 1)
  have hC₀_pos : 0 < C₀ :=
    div_pos (by exact_mod_cast (Nat.zero_lt_of_lt (u 0).isLt)) (sub_pos.mpr hβ_norm)
  -- Strong induction on `J'.card` for `J' ⊆ Finset.Icc 1 δ`.
  suffices hind : ∀ m : ℕ, ∀ (J' : Finset ℕ), J' ⊆ Finset.Icc 1 δ → J'.card = m →
      ∀ (c : ℕ → K) (A : Set ℕ), A.Infinite → (∀ n ∈ A, N_base ≤ n) →
        (∀ n ∈ A, ‖α * β ^ s n - α * β ^ r n - (a₃ n : ℂ) -
            ∑ j ∈ J', (c j : ℂ) * (aJ n j : ℂ)‖ ≤ C₀ * ‖β‖ ^ (-(t n : ℤ))) → False by
    refine hind (Finset.Icc 1 δ).card (Finset.Icc 1 δ) Subset.rfl rfl (fun _ ↦ 1)
      {n : ℕ | N_base ≤ n} (Set.infinite_of_forall_exists_gt fun k ↦ ⟨max k N_base + 1,
        (le_max_right k N_base).trans (Nat.le_succ _),
        Nat.lt_succ_of_le (le_max_left k N_base)⟩) (fun _ hn ↦ hn) (fun n _ ↦ ?_)
    simpa [a₃, aJ, C₀, t] using wordValue_echo_approx hβ_norm bK hbK_coe (h0 n) (hInt n) (hLt n)
      (hcov n) δ
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
    intro J' hJ' hcard c A hA hAN happrox
    let ι := Fin 3 ⊕ {j : ℕ // j ∈ J'}
    have hι : 2 ≤ Fintype.card ι := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    let x : ℕ → ι → K := fun n ↦
      Sum.elim ![a₁ n, a₂ n, a₃ n] fun j ↦ aJ n j.1
    let L : Module.Dual F (ι → F) :=
      αF • LinearMap.proj (R := F) (Sum.inl 0) - αF • LinearMap.proj (R := F) (Sum.inl 1) -
        LinearMap.proj (R := F) (Sum.inl 2) -
        ∑ j : {j : ℕ // j ∈ J'}, algebraMap K F (c j.1) • LinearMap.proj (R := F) (Sum.inr j)
    have hL_single : L (Pi.single (Sum.inl 0) 1) ≠ 0 := by
      have h10 : (Sum.inl (1 : Fin 3) : ι) ≠ Sum.inl 0 := fun h ↦
        absurd (Sum.inl.inj h) (by decide)
      have h20 : (Sum.inl (2 : Fin 3) : ι) ≠ Sum.inl 0 := fun h ↦
        absurd (Sum.inl.inj h) (by decide)
      have heval : L (Pi.single (Sum.inl 0) 1) = αF := by
        simp [L, h10, h20]
      rw [heval]; exact hαF_ne
    let ε_sub : ℝ := (v₀.mult : ℝ) / (3 * C_H)
    have hε_sub : 0 < ε_sub := by positivity
    obtain ⟨T, hT_prop, hT_cov⟩ :=
      subspace_theorem_one_form hι Sfin v₀ w₀ L (Sum.inl 0) hL_single hε_sub
    let C_fac : ℝ := C₀ ^ v₀.mult * κ ^ (W_S * (2 + δ))
    have hC_fac_pos : 0 < C_fac := by positivity
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, N_base ≤ n →
        C_fac ≤ ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 6) := by
      let M_req : ℝ := 6 * Real.log C_fac / ((v₀.mult : ℝ) * Real.log ‖β‖)
      refine ⟨max N_base (Nat.ceil (M_req / c₂) + 1), fun n hn hnb ↦ ?_⟩
      have hs_ge : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr (hs.id_le n)
      have ht_ge : c₂ * (s n : ℝ) ≤ (t n : ℝ) := by
        have h1 := max'_ge_mul_c2 (hInt n) (hLt n)
          (hn₂ n (le_trans (le_max_right _ _) ((le_max_right _ _).trans hnb))) δ
        have hδ1R : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ1
        nlinarith [mul_nonneg hc₂.le (Nat.cast_nonneg (α := ℝ) (s n))]
      have hM_le : M_req ≤ (t n : ℝ) := by
        have h1 : M_req / c₂ ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (M_req / c₂) ≤ n))
        have h2 : M_req ≤ (n : ℝ) * c₂ := (div_le_iff₀ hc₂).mp h1
        have h3 : c₂ * (n : ℝ) ≤ c₂ * (s n : ℝ) := mul_le_mul_of_nonneg_left hs_ge hc₂.le
        linarith
      rw [← Real.exp_log hC_fac_pos, Real.rpow_def_of_pos hβ_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hM_le (mul_nonneg hv₀_mult_pos.le hlogβ.le)
      have heq : (v₀.mult : ℝ) * Real.log ‖β‖ * M_req = 6 * Real.log C_fac := by
        dsimp only [M_req]; field_simp [hv₀_mult_pos.ne', hlogβ.ne']
      linarith
    let A_big : Set ℕ := {n ∈ A | N₁ ≤ n}
    have hA_big : A_big.Infinite := by
      refine fun hfin_big ↦ hA ?_
      have hfin_lt : {n ∈ A | n < N₁}.Finite :=
        (Finset.finite_toSet (Finset.range N₁)).subset fun n hn ↦ Finset.mem_range.mpr hn.2
      refine (hfin_lt.union hfin_big).subset fun n hn ↦ ?_
      by_cases h : n < N₁
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, le_of_not_gt h⟩
    have hcov_big : ∀ n ∈ A_big, ∃ W ∈ T, x n ∈ W := fun n ⟨hnA, hnN₁⟩ ↦ by
      have hnb : N_base ≤ n := hAN n hnA
      have hx_ne : x n ≠ 0 := fun h0 ↦ pow_ne_zero (s n) hbK_ne (congrFun h0 (Sum.inl 0))
      have hx_sInt : ∀ w : FinitePlace K, w ∉ Sfin → ∀ i : ι, w (x n i) ≤ 1 := fun w hw i ↦ by
        rcases i with i | j
        · fin_cases i
          · change w (bK ^ s n) ≤ 1; rw [map_pow, hSb w hw, one_pow]
          · change w (bK ^ r n) ≤ 1; rw [map_pow, hSb w hw, one_pow]
          · exact a3Elem_sInt u (hSb w hw) (r n) (s n)
        · exact ajElem_sInt u (hSb w hw) (r n) (s n) (I n j.1)
      have hL_eval : w₀ (L fun j ↦ algebraMap K F (x n j)) =
          ‖α * β ^ s n - α * β ^ r n - (a₃ n : ℂ) - ∑ j ∈ J', (c j : ℂ) * (aJ n j : ℂ)‖ := by
        change ‖((L fun j ↦ algebraMap K F (x n j) : F) : ℂ)‖ = _
        congr 1
        simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          LinearMap.sum_apply, smul_eq_mul, x, Sum.elim_inl, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        have ha1 : algebraMap K ℂ (a₁ n) = β ^ s n := by simp [a₁, hbK_coe]
        have ha2 : algebraMap K ℂ (a₂ n) = β ^ r n := by simp [a₂, hbK_coe]
        have hsumJ : (∑ j : {j : ℕ // j ∈ J'},
            algebraMap K ℂ (c j.1) * algebraMap K ℂ (aJ n j.1)) =
            ∑ j ∈ J', (c j : ℂ) * (aJ n j : ℂ) := by
          rw [← Finset.sum_attach J']
          refine Finset.sum_congr (Finset.univ_eq_attach J') fun _ _ ↦ rfl
        rw [ha1, ha2, hsumJ]
        rfl
      have hL_pow : w₀ (L fun j ↦ algebraMap K F (x n j)) ^ v₀.mult ≤
          C₀ ^ v₀.mult * ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ)) := by
        rw [hL_eval]
        refine (pow_le_pow_left₀ (norm_nonneg _) (happrox n hnA) _).trans_eq ?_
        rw [mul_pow]
        congr 1
        rw [← zpow_natCast (‖β‖ ^ (-(t n : ℤ))) v₀.mult, ← zpow_mul, ← Real.rpow_intCast]
        congr 1; push_cast; ring
      have hprod_all : ∏ i : ι, prodS Sfin (x n i) ≤
          κ ^ (W_S * (2 + δ)) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 2) := by
        rw [Fintype.prod_sum_type, Fin.prod_univ_three]
        simp only [x, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hp1 : prodS Sfin (a₁ n) = 1 := by
          simpa only [a₁, zpow_natCast] using prodS_zpow_eq_one Sfin hbK_ne hSb (s n)
        have hp2 : prodS Sfin (a₂ n) = 1 := by
          simpa only [a₂, zpow_natCast] using prodS_zpow_eq_one Sfin hbK_ne hSb (r n)
        have hp3 : prodS Sfin (a₃ n) ≤ κ ^ (W_S * 2) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) := by
          have h1 := prodS_a3Elem_le u Sfin hκ2 hκb (fun v ↦ (hκ_inf v).1)
            (fun w hw ↦ (hκ_fin w hw).1) (hrs n).le
          have h2 : κ ^ (W_S * s n) ≤ ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) := by
            rw [← Real.rpow_natCast]
            refine rpow_le_rpow_of_log_le hκ1 hβ_norm ?_
            push_cast
            have hρ2 : (4 * (W_S : ℝ) * Real.log κ) /
                ((v₀.mult : ℝ) * Real.log ‖β‖) * (s n : ℝ) ≤ (t n : ℝ) :=
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans
                (ht_ge_ρ n hnb)
            have hmul := mul_le_mul_of_nonneg_left hρ2 (mul_nonneg hv₀_mult_pos.le hlogβ.le)
            have heq : (v₀.mult : ℝ) * Real.log ‖β‖ *
                ((4 * (W_S : ℝ) * Real.log κ) / ((v₀.mult : ℝ) * Real.log ‖β‖) * (s n : ℝ)) =
                4 * ((W_S : ℝ) * (s n : ℝ) * Real.log κ) := by
              field_simp [hv₀_mult_pos.ne', hlogβ.ne']
            linarith
          calc prodS Sfin (a₃ n) ≤ κ ^ (W_S * (s n + 2)) := h1
            _ = κ ^ (W_S * 2) * κ ^ (W_S * s n) := by rw [← pow_add]; congr 1; ring
            _ ≤ κ ^ (W_S * 2) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
        have hpJ : ∏ j : {j : ℕ // j ∈ J'}, prodS Sfin (aJ n j.1) ≤
            κ ^ (W_S * δ) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) := by
          have h1 : ∏ j : {j : ℕ // j ∈ J'}, prodS Sfin (aJ n j.1) ≤
              ∏ j : {j : ℕ // j ∈ J'}, κ ^ (W_S * ((I n j.1).card + 1)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ prodS_nonneg Sfin _) fun j _ ↦
              prodS_ajElem_le u Sfin hbK_ne hSb hκ2 hκb (fun v ↦ (hκ_inf v).2)
                (fun w hw ↦ (hκ_fin w hw).2) (r n) (s n) (hInt n j.1)
          have h2 : ∏ j : {j : ℕ // j ∈ J'}, κ ^ (W_S * ((I n j.1).card + 1)) =
              κ ^ (W_S * J'.card) * κ ^ (W_S * ∑ j ∈ J', (I n j).card) := by
            rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
            congr 1
            rw [← Finset.mul_sum, Finset.univ_eq_attach,
              Finset.sum_attach J' (fun j ↦ (I n j).card + 1)]
            simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            ring
          have hJ_card_le : J'.card ≤ δ :=
            (Finset.card_le_card hJ').trans (by simp [Nat.card_Icc])
          have h3 : κ ^ (W_S * J'.card) ≤ κ ^ (W_S * δ) :=
            pow_le_pow_right₀ hκ1.le (Nat.mul_le_mul_left W_S hJ_card_le)
          have h4 : κ ^ (W_S * ∑ j ∈ J', (I n j).card) ≤
              ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) := by
            rw [← Real.rpow_natCast]
            refine rpow_le_rpow_of_log_le hκ1 hβ_norm ?_
            have hc := hcard_sum_le n hnb J' hJ'
            push_cast at hc ⊢
            have hmul := mul_le_mul_of_nonneg_left hc (mul_nonneg hWS_pos.le hlogκ.le)
            have heq : (W_S : ℝ) * Real.log κ * (ε * (t n : ℝ)) =
                (v₀.mult : ℝ) * (t n : ℝ) / 4 * Real.log ‖β‖ := by
              dsimp only [ε]; field_simp [hWS_pos.ne', hlogκ.ne']
            linarith
          exact h1.trans
            (h2 ▸ mul_le_mul h3 h4 (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
        rw [hp1, hp2, one_mul, one_mul]
        calc prodS Sfin (a₃ n) * ∏ j : {j : ℕ // j ∈ J'}, prodS Sfin (aJ n j.1)
            ≤ (κ ^ (W_S * 2) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4)) *
                (κ ^ (W_S * δ) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4)) :=
              mul_le_mul hp3 hpJ (Finset.prod_nonneg fun _ _ ↦ prodS_nonneg Sfin _) (by positivity)
          _ = (κ ^ (W_S * 2) * κ ^ (W_S * δ)) *
                (‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) *
                  ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4)) := by ring
          _ = κ ^ (W_S * (2 + δ)) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 2) := by
              rw [← pow_add, ← Real.rpow_add hβ_pos]
              congr 1; · congr 1; ring
              · congr 1; ring
      have hP_omit_le : (∏ i ∈ Finset.univ.erase (Sum.inl 0), v₀ (x n i) ^ v₀.mult) *
            (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
              ∏ i : ι, v (x n i) ^ v.mult) *
            (∏ w ∈ Sfin, ∏ i : ι, w (x n i)) ≤ ∏ i : ι, prodS Sfin (x n i) := by
        rw [← prodS_omit_eq Sfin v₀ (Sum.inl 0) (x n)]
        have hge1 : 1 ≤ v₀ (x n (Sum.inl 0)) ^ v₀.mult := by
          change 1 ≤ v₀ (bK ^ s n) ^ v₀.mult
          rw [map_pow, hv₀_apply, hbK_coe]
          exact one_le_pow₀ (one_le_pow₀ hβ_norm.le)
        exact le_mul_of_one_le_left
          (mul_nonneg (mul_nonneg
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
            (Finset.prod_nonneg fun _ _ ↦
              Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _))
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)) hge1
      have hH_le : Height.mulHeight (x n) ≤ ‖β‖ ^ (C_H * (t n : ℝ)) := by
        have hlocal_inf (v : InfinitePlace K) (i : ι) : v (x n i) ≤ κ ^ (t n + 2) := by
          rcases i with i | j
          · fin_cases i
            · change v (bK ^ s n) ≤ _; rw [map_pow]
              exact (pow_le_pow_left₀ (apply_nonneg v bK) (hκ_inf v).1 _).trans
                (pow_le_pow_right₀ hκ1.le (by have := hs_le_t n hnb; omega))
            · change v (bK ^ r n) ≤ _; rw [map_pow]
              exact (pow_le_pow_left₀ (apply_nonneg v bK) (hκ_inf v).1 _).trans
                (pow_le_pow_right₀ hκ1.le (by have := hrs n; have := hs_le_t n hnb; omega))
            · exact (infinitePlace_a3Elem_le u hκ2 hκb (hκ_inf v).1 (hrs n).le).trans
                (pow_le_pow_right₀ hκ1.le (by have := hs_le_t n hnb; omega))
          · simpa only [x, Sum.elim_inr, aJ, Nat.cast_zero, zpow_zero, one_mul] using
              infinitePlace_ajElem_shift_le u hbK_ne hκ2 hκb (hκ_inf v).2 (r n) (s n) 0 (t n)
                (I n j.1) (fun _ _ ↦ Nat.zero_le _) (fun k hk ↦ by
                  have hj := Finset.mem_Icc.mp (hJ' j.2)
                  rcases eq_or_lt_of_le hj.2 with hjeq | hjlt
                  · rw [Nat.sub_zero]; rw [hjeq] at hk; exact (I n δ).le_max' k hk
                  · rw [Nat.sub_zero]
                    exact (NatIntervalLt.of_chain_lt (fun q ↦ (hInt n q).nonempty) (hLt n) hjlt
                      k hk (t n) ((I n δ).max'_mem (hInt n δ).nonempty)).le)
        have hlocal_fin (w : FinitePlace K) (hw : w ∈ Sfin) (i : ι) :
            w (x n i) ≤ κ ^ (t n + 2) := by
          rcases i with i | j
          · fin_cases i
            · change w (bK ^ s n) ≤ _; rw [map_pow]
              exact (pow_le_pow_left₀ (apply_nonneg w bK) (hκ_fin w hw).1 _).trans
                (pow_le_pow_right₀ hκ1.le (by have := hs_le_t n hnb; omega))
            · change w (bK ^ r n) ≤ _; rw [map_pow]
              exact (pow_le_pow_left₀ (apply_nonneg w bK) (hκ_fin w hw).1 _).trans
                (pow_le_pow_right₀ hκ1.le (by have := hrs n; have := hs_le_t n hnb; omega))
            · exact (finitePlace_a3Elem_le u hκ2 (hκ_fin w hw).1 (hrs n).le).trans
                (pow_le_pow_right₀ hκ1.le (by have := hs_le_t n hnb; omega))
          · simpa only [x, Sum.elim_inr, aJ, Nat.cast_zero, zpow_zero, one_mul] using
              finitePlace_ajElem_shift_le u hbK_ne hκ2 (hκ_fin w hw).2 (r n) (s n) 0 (t n)
                (I n j.1) (fun _ _ ↦ Nat.zero_le _) (fun k hk ↦ by
                  have hj := Finset.mem_Icc.mp (hJ' j.2)
                  rcases eq_or_lt_of_le hj.2 with hjeq | hjlt
                  · rw [Nat.sub_zero]; rw [hjeq] at hk; exact (I n δ).le_max' k hk
                  · rw [Nat.sub_zero]
                    exact (NatIntervalLt.of_chain_lt (fun q ↦ (hInt n q).nonempty) (hLt n) hjlt
                      k hk (t n) ((I n δ).max'_mem (hInt n δ).nonempty)).le)
        refine (mulHeight_le_of_local_le Sfin hx_ne hx_sInt (pow_nonneg (by linarith) _)
          hlocal_inf hlocal_fin).trans ?_
        rw [← pow_mul, ← Real.rpow_natCast]
        refine rpow_le_rpow_of_log_le hκ1 hβ_norm ?_
        have hle3 : ((t n + 2) * W_S : ℝ) ≤ 3 * (W_S : ℝ) * (t n : ℝ) := by
          have ht1 : (1 : ℝ) ≤ (t n : ℝ) := by exact_mod_cast ht_pos n
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hle3 hlogκ.le
        have heq : C_H * (t n : ℝ) * Real.log ‖β‖ = 3 * (W_S : ℝ) * (t n : ℝ) * Real.log κ := by
          dsimp only [C_H]; field_simp [hlogβ.ne']
        dsimp only [W_S] at hmul heq ⊢
        push_cast at hmul heq ⊢
        linarith
      refine hT_cov (x n) hx_ne hx_sInt ?_
      have hLHS_le : (w₀ (L fun j ↦ algebraMap K F (x n j)) ^ v₀.mult *
            ∏ i ∈ Finset.univ.erase (Sum.inl 0), v₀ (x n i) ^ v₀.mult) *
          (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
            ∏ i : ι, v (x n i) ^ v.mult) *
          (∏ w ∈ Sfin, ∏ i : ι, w (x n i)) ≤ ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 3) := by
        have hreassoc : (w₀ (L fun j ↦ algebraMap K F (x n j)) ^ v₀.mult *
              ∏ i ∈ Finset.univ.erase (Sum.inl 0), v₀ (x n i) ^ v₀.mult) *
            (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
              ∏ i : ι, v (x n i) ^ v.mult) *
            (∏ w ∈ Sfin, ∏ i : ι, w (x n i)) =
            w₀ (L fun j ↦ algebraMap K F (x n j)) ^ v₀.mult *
              ((∏ i ∈ Finset.univ.erase (Sum.inl 0), v₀ (x n i) ^ v₀.mult) *
                (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
                  ∏ i : ι, v (x n i) ^ v.mult) *
                (∏ w ∈ Sfin, ∏ i : ι, w (x n i))) := by ring
        rw [hreassoc]
        calc _ ≤ (C₀ ^ v₀.mult * ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ))) *
              (κ ^ (W_S * (2 + δ)) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 2)) :=
            mul_le_mul hL_pow (hP_omit_le.trans hprod_all)
              (mul_nonneg (mul_nonneg
                (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
                (Finset.prod_nonneg fun _ _ ↦
                  Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _))
                (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _))
              (by positivity)
          _ = C_fac * ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 2) := by
              rw [show (C₀ ^ v₀.mult * ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ))) *
                  (κ ^ (W_S * (2 + δ)) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 2)) =
                  C_fac * (‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ)) *
                    ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 2)) by dsimp only [C_fac]; ring,
                ← Real.rpow_add hβ_pos]
              congr 2; ring
          _ ≤ ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 6) *
                ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (hN₁ n hnN₁ hnb) (Real.rpow_nonneg hβ_pos.le _)
          _ = ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 3) := by
              rw [← Real.rpow_add hβ_pos]; congr 1; ring
      refine hLHS_le.trans ?_
      have hpow_eq : (‖β‖ ^ (C_H * (t n : ℝ))) ^ (-ε_sub) =
          ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 3) := by
        rw [← Real.rpow_mul hβ_pos.le]; congr 1
        dsimp only [ε_sub]; field_simp [hCH_pos.ne']
      rw [← hpow_eq]
      exact Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos _) hH_le (by linarith)
    -- Pigeonhole on subspaces `W ∈ T`.
    obtain ⟨W, hWT, hA'_inf⟩ :=
      exists_infinite_mem_of_finset_cover hA_big T (fun W n ↦ x n ∈ W) hcov_big
    let A' : Set ℕ := {n ∈ A_big | x n ∈ W}
    obtain ⟨φ, hφ_ne, hφ_zero⟩ := exists_ne_zero_dual_of_ne_top (hT_prop W hWT)
    let α₁ : K := φ (Sum.inl 0)
    let α₂ : K := φ (Sum.inl 1)
    let α₃ : K := φ (Sum.inl 2)
    let αJ : {j : ℕ // j ∈ J'} → K := fun j ↦ φ (Sum.inr j)
    have hrel (n : ℕ) (hn : n ∈ A') :
        α₁ * a₁ n + α₂ * a₂ n + α₃ * a₃ n +
          ∑ j : {j : ℕ // j ∈ J'}, αJ j * aJ n j.1 = 0 := by
      have h := hφ_zero (x n) hn.2
      rw [Fintype.sum_sum_type, Fin.sum_univ_three] at h
      exact h
    have ⟨_, hcases⟩ := asymptotic_rel_cases hβ_norm bK hbK_coe hrs h0 hInt hLt hs hc₁ hc₂
      (fun n hn ↦ hn₁ n (le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)))
      (fun n hn ↦ hn₂ n (le_trans (le_max_right _ _) ((le_max_right _ _).trans hn)))
      (fun j hj ↦ (Finset.mem_Icc.mp (hJ' hj)).1) hA'_inf (fun n hn ↦ hAN n hn.1.1)
      α₁ α₂ α₃ αJ hrel
    rcases hcases with hmemK | ⟨hα₁, hα₂, hα₃⟩
    · exact hmem hmemK
    -- Step 4: some `j_* ∈ J'` has `αJ j_* ≠ 0`; eliminate it and apply IH to `J'.erase j_*`.
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j : {j : ℕ // j ∈ J'}, αJ j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hφ_ne; funext i
      rcases i with i | j
      · fin_cases i
        · exact hα₁
        · exact hα₂
        · exact hα₃
      · exact hall j
    let J'' : Finset ℕ := J'.erase j₀.1
    have hJ''_sub : J'' ⊆ Finset.Icc 1 δ := (Finset.erase_subset _ _).trans hJ'
    have hJ''_lt : J''.card < m := by
      rw [← hcard]; exact Finset.card_erase_lt_of_mem j₀.2
    let c' : ℕ → K := fun j ↦
      if hj : j ∈ J' then c j - c j₀.1 * (αJ j₀)⁻¹ * αJ ⟨j, hj⟩ else 0
    refine ih J''.card hJ''_lt J'' hJ''_sub rfl c' A' hA'_inf (fun n hn ↦ hAN n hn.1.1)
      fun n hn ↦ ?_
    have hsum_zero : ∑ j : {j : ℕ // j ∈ J'}, αJ j * aJ n j.1 = 0 := by
      simpa [hα₁, hα₂, hα₃] using hrel n hn
    have hsubst : ∑ j ∈ J', c j * aJ n j = ∑ j ∈ J'', c' j * aJ n j := by
      have h0' : αJ j₀ * aJ n j₀.1 +
          ∑ j ∈ J''.attach, αJ ⟨j.1, Finset.mem_of_mem_erase j.2⟩ * aJ n j.1 = 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j : {j : ℕ // j ∈ J'} ↦ αJ j * aJ n j.1)
          (Finset.mem_univ j₀)] at hsum_zero
        convert hsum_zero using 2
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
          (fun j _ ↦ Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val heq),
              Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun j hj ↦
            ⟨⟨j.1, Finset.mem_erase.mpr
              ⟨fun h1 ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h1), j.2⟩⟩,
              Finset.mem_attach _ _, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      have ha_j0 : aJ n j₀.1 =
          -(αJ j₀)⁻¹ * ∑ j ∈ J''.attach, αJ ⟨j.1, Finset.mem_of_mem_erase j.2⟩ * aJ n j.1 := by
        apply mul_left_cancel₀ hj₀_ne
        calc αJ j₀ * aJ n j₀.1
            = -∑ j ∈ J''.attach, αJ ⟨j.1, Finset.mem_of_mem_erase j.2⟩ * aJ n j.1 :=
              eq_neg_of_add_eq_zero_left h0'
          _ = αJ j₀ * (-(αJ j₀)⁻¹ *
                ∑ j ∈ J''.attach, αJ ⟨j.1, Finset.mem_of_mem_erase j.2⟩ * aJ n j.1) := by
              rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hj₀_ne, neg_one_mul]
      rw [← Finset.add_sum_erase J' (fun j ↦ c j * aJ n j) j₀.2, ha_j0,
        show J'.erase j₀.1 = J'' from rfl, ← Finset.sum_attach J'' (fun j ↦ c j * aJ n j),
        ← Finset.sum_attach J'' (fun j ↦ c' j * aJ n j), ← mul_assoc, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj' : j.1 ∈ J' := Finset.mem_of_mem_erase j.2
      simp only [c', hj', ↓reduceDIte]
      ring
    have hsubstC : ∑ j ∈ J', (c j : ℂ) * (aJ n j : ℂ) = ∑ j ∈ J'', (c' j : ℂ) * (aJ n j : ℂ) := by
      have := congrArg (algebraMap K ℂ) hsubst
      simpa using this
    rw [← hsubstC]
    exact happrox n hn.1.1

end Papers.arxiv_2405_05279
