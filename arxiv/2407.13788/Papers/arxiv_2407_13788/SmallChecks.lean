module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, Aritram Dhar, "New
   Borwein-type conjectures", arXiv:2407.13788, https://arxiv.org/abs/2407.13788, DOI:
   https://doi.org/10.1080/10586458.2025.2471935. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13788.Computations

/-!
# Unconditional Small-n Verifications of Conjectures 2.1 and 2.2

Verifies the fixed-`n` modulo-`3` and modulo-`5` sign-pattern predicates `Conjecture21At`
(`i ∈ {4, 5, 6, 7, 8}`, `n ∈ {1, 2}`) and `Conjecture22At` (`i ∈ {2, 3}`, `n ∈ {1, 2}`)
unconditionally in Lean under standard Lean axioms using the verified truncated coefficient
evaluator from `Papers.«arxiv-2407.13788».Computations`.

## Main declarations

* `Papers.«arxiv-2407.13788».conjecture21At_of_mem_small`: unconditional verification of
  `Conjecture21At i n` for all `i ∈ {4, 5, 6, 7, 8}` and `n ∈ {1, 2}`.
* `Papers.«arxiv-2407.13788».conjecture22At_of_mem_small`: unconditional verification of
  `Conjecture22At i n` for all `i ∈ {2, 3}` and `n ∈ {1, 2}`.

## Source correspondence

* `main.tex` (`arXiv:2407.13788`):
  * Section 2 `\label{conj21}` (`n = 1, 2`): `conjecture21At_of_mem_small`.
  * Section 2 `\label{conj22}` (`n = 1, 2`): `conjecture22At_of_mem_small`.
-/

public section

namespace Papers.arxiv_2407_13788

private def checkModThreeAux (T rem quo : ℕ) : List ℤ → Bool
  | [] => true
  | x :: xs =>
    match rem with
    | 0 => decide (0 ≤ x) && checkModThreeAux T 1 quo xs
    | 1 => checkModThreeAux T 2 quo xs
    | _ => (if quo ≤ T then decide (0 ≤ x) else decide (x ≤ 0)) &&
        checkModThreeAux T 0 (quo + 1) xs

private def checkModFiveAux (T₁ T₂ rem quo : ℕ) : List ℤ → Bool
  | [] => true
  | x :: xs =>
    match rem with
    | 0 => decide (0 ≤ x) && checkModFiveAux T₁ T₂ 1 quo xs
    | 1 => checkModFiveAux T₁ T₂ 2 quo xs
    | 2 => checkModFiveAux T₁ T₂ 3 quo xs
    | 3 => (if quo ≤ T₁ then decide (0 ≤ x) else decide (x ≤ 0)) &&
        checkModFiveAux T₁ T₂ 4 quo xs
    | _ => (if quo ≤ T₂ then decide (0 ≤ x) else decide (x ≤ 0)) &&
        checkModFiveAux T₁ T₂ 0 (quo + 1) xs

private lemma checkModThreeAux_spec (T : ℕ) :
    ∀ (xs : List ℤ) (rem quo : ℕ), rem < 3 → checkModThreeAux T rem quo xs = true →
      ∀ j m : ℕ,
        (3 * quo + rem + j = 3 * m → 0 ≤ xs.getD j 0) ∧
        (3 * quo + rem + j = 3 * m + 2 →
          if m ≤ T then 0 ≤ xs.getD j 0 else xs.getD j 0 ≤ 0) := by
  intro xs
  induction xs with
  | nil =>
    intro rem quo _ _ j m
    refine ⟨fun _ ↦ by simp, fun _ ↦ by split_ifs <;> simp⟩
  | cons x xs ih =>
    intro rem quo hrem hchk j m
    rcases rem with _ | _ | _ | rem
    · simp only [checkModThreeAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
      cases j with
      | zero => exact ⟨fun _ ↦ hchk.1, fun hm ↦ by omega⟩
      | succ j =>
        have hrec := ih 1 quo (by decide) hchk.2 j m
        exact ⟨fun hm ↦ hrec.1 (by omega), fun hm ↦ hrec.2 (by omega)⟩
    · simp only [checkModThreeAux] at hchk
      cases j with
      | zero => exact ⟨fun hm ↦ by omega, fun hm ↦ by omega⟩
      | succ j =>
        have hrec := ih 2 quo (by decide) hchk j m
        exact ⟨fun hm ↦ hrec.1 (by omega), fun hm ↦ hrec.2 (by omega)⟩
    · simp only [checkModThreeAux, Bool.and_eq_true] at hchk
      cases j with
      | zero =>
        refine ⟨fun hm ↦ by omega, fun hm ↦ ?_⟩
        obtain rfl : m = quo := by omega
        by_cases hqT : m ≤ T
        · simpa [hqT] using hchk.1
        · simpa [hqT] using hchk.1
      | succ j =>
        have hrec := ih 0 (quo + 1) (by decide) hchk.2 j m
        exact ⟨fun hm ↦ hrec.1 (by omega), fun hm ↦ hrec.2 (by omega)⟩
    · omega

private lemma checkModFiveAux_spec (T₁ T₂ : ℕ) :
    ∀ (xs : List ℤ) (rem quo : ℕ), rem < 5 → checkModFiveAux T₁ T₂ rem quo xs = true →
      ∀ j m : ℕ,
        (5 * quo + rem + j = 5 * m → 0 ≤ xs.getD j 0) ∧
        (5 * quo + rem + j = 5 * m + 3 →
          if m ≤ T₁ then 0 ≤ xs.getD j 0 else xs.getD j 0 ≤ 0) ∧
        (5 * quo + rem + j = 5 * m + 4 →
          if m ≤ T₂ then 0 ≤ xs.getD j 0 else xs.getD j 0 ≤ 0) := by
  intro xs
  induction xs with
  | nil =>
    intro rem quo _ _ j m
    refine ⟨fun _ ↦ by simp, fun _ ↦ by split_ifs <;> simp, fun _ ↦ by split_ifs <;> simp⟩
  | cons x xs ih =>
    intro rem quo hrem hchk j m
    rcases rem with _ | _ | _ | _ | _ | rem
    · simp only [checkModFiveAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
      cases j with
      | zero => exact ⟨fun _ ↦ hchk.1, fun hm ↦ by omega, fun hm ↦ by omega⟩
      | succ j =>
        have hrec := ih 1 quo (by decide) hchk.2 j m
        exact ⟨fun hm ↦ hrec.1 (by omega), fun hm ↦ hrec.2.1 (by omega),
          fun hm ↦ hrec.2.2 (by omega)⟩
    · simp only [checkModFiveAux] at hchk
      cases j with
      | zero => exact ⟨fun hm ↦ by omega, fun hm ↦ by omega, fun hm ↦ by omega⟩
      | succ j =>
        have hrec := ih 2 quo (by decide) hchk j m
        exact ⟨fun hm ↦ hrec.1 (by omega), fun hm ↦ hrec.2.1 (by omega),
          fun hm ↦ hrec.2.2 (by omega)⟩
    · simp only [checkModFiveAux] at hchk
      cases j with
      | zero => exact ⟨fun hm ↦ by omega, fun hm ↦ by omega, fun hm ↦ by omega⟩
      | succ j =>
        have hrec := ih 3 quo (by decide) hchk j m
        exact ⟨fun hm ↦ hrec.1 (by omega), fun hm ↦ hrec.2.1 (by omega),
          fun hm ↦ hrec.2.2 (by omega)⟩
    · simp only [checkModFiveAux, Bool.and_eq_true] at hchk
      cases j with
      | zero =>
        refine ⟨fun hm ↦ by omega, fun hm ↦ ?_, fun hm ↦ by omega⟩
        obtain rfl : m = quo := by omega
        by_cases hqT : m ≤ T₁
        · simpa [hqT] using hchk.1
        · simpa [hqT] using hchk.1
      | succ j =>
        have hrec := ih 4 quo (by decide) hchk.2 j m
        exact ⟨fun hm ↦ hrec.1 (by omega), fun hm ↦ hrec.2.1 (by omega),
          fun hm ↦ hrec.2.2 (by omega)⟩
    · simp only [checkModFiveAux, Bool.and_eq_true] at hchk
      cases j with
      | zero =>
        refine ⟨fun hm ↦ by omega, fun hm ↦ by omega, fun hm ↦ ?_⟩
        obtain rfl : m = quo := by omega
        by_cases hqT : m ≤ T₂
        · simpa [hqT] using hchk.1
        · simpa [hqT] using hchk.1
      | succ j =>
        have hrec := ih 0 (quo + 1) (by decide) hchk.2 j m
        exact ⟨fun hm ↦ hrec.1 (by omega), fun hm ↦ hrec.2.1 (by omega),
          fun hm ↦ hrec.2.2 (by omega)⟩
    · omega

private lemma conjecture21At_of_check {i n lim0 lim : ℕ} (T : ℕ)
    (hlim0 : 3 * n ^ 2 < lim0)
    (hlim : i * (3 * n ^ 2) < lim)
    (hchk : checkModThreeAux T 0 0
      (truncPowLinear lim (truncProdOneSub lim0 (borweinExps n 3)) i) = true) :
    Conjecture21At i n := by
  have hspec := checkModThreeAux_spec T _ 0 0 (by decide) hchk
  have hdeg0 : 3 * (3 - 1) / 2 * n ^ 2 < lim0 := by simpa using hlim0
  have hdeg : i * (3 * (3 - 1) / 2 * n ^ 2) < lim := by simpa using hlim
  rw [conjecture21At_iff]
  refine ⟨fun m ↦ ?_, (T : ℝ), ?_⟩
  · rw [coeff_borweinPoly_pow_linear_eq hdeg0 hdeg]
    exact (hspec (3 * m) m).1 (by omega)
  · rw [QSeries.hasSingleNonnegNonposThreshold_iff]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hmT : m ≤ T := Nat.cast_le.mp hm
      rw [coeff_borweinPoly_pow_linear_eq hdeg0 hdeg]
      have h2 := (hspec (3 * m + 2) m).2 (by omega)
      simpa [hmT] using h2
    · have hTm : T < m := Nat.cast_lt.mp hm
      rw [coeff_borweinPoly_pow_linear_eq hdeg0 hdeg]
      have h2 := (hspec (3 * m + 2) m).2 (by omega)
      simpa [not_le.mpr hTm] using h2

private lemma conjecture22At_of_check {i n lim0 lim : ℕ} (T₁ T₂ : ℕ)
    (hlim0 : 10 * n ^ 2 < lim0)
    (hlim : i * (10 * n ^ 2) < lim)
    (hchk : checkModFiveAux T₁ T₂ 0 0
      (truncPowLinear lim (truncProdOneSub lim0 (borweinExps n 5)) i) = true) :
    Conjecture22At i n := by
  have hspec := checkModFiveAux_spec T₁ T₂ _ 0 0 (by decide) hchk
  have hdeg0 : 5 * (5 - 1) / 2 * n ^ 2 < lim0 := by simpa using hlim0
  have hdeg : i * (5 * (5 - 1) / 2 * n ^ 2) < lim := by simpa using hlim
  rw [conjecture22At_iff]
  refine ⟨fun m ↦ ?_, ⟨(T₁ : ℝ), ?_⟩, ⟨(T₂ : ℝ), ?_⟩⟩
  · rw [coeff_borweinPoly_pow_linear_eq hdeg0 hdeg]
    exact (hspec (5 * m) m).1 (by omega)
  · rw [QSeries.hasSingleNonnegNonposThreshold_iff]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hmT : m ≤ T₁ := Nat.cast_le.mp hm
      rw [coeff_borweinPoly_pow_linear_eq hdeg0 hdeg]
      have h3 := (hspec (5 * m + 3) m).2.1 (by omega)
      simpa [hmT] using h3
    · have hTm : T₁ < m := Nat.cast_lt.mp hm
      rw [coeff_borweinPoly_pow_linear_eq hdeg0 hdeg]
      have h3 := (hspec (5 * m + 3) m).2.1 (by omega)
      simpa [not_le.mpr hTm] using h3
  · rw [QSeries.hasSingleNonnegNonposThreshold_iff]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hmT : m ≤ T₂ := Nat.cast_le.mp hm
      rw [coeff_borweinPoly_pow_linear_eq hdeg0 hdeg]
      have h4 := (hspec (5 * m + 4) m).2.2 (by omega)
      simpa [hmT] using h4
    · have hTm : T₂ < m := Nat.cast_lt.mp hm
      rw [coeff_borweinPoly_pow_linear_eq hdeg0 hdeg]
      have h4 := (hspec (5 * m + 4) m).2.2 (by omega)
      simpa [not_le.mpr hTm] using h4

/-- Unconditional verification of `Papers.«arxiv-2407.13788».Conjecture21At i n` for all
`i ∈ {4, 5, 6, 7, 8}` and `n ∈ {1, 2}`. -/
theorem conjecture21At_of_mem_small :
    ∀ i ∈ ({4, 5, 6, 7, 8} : Finset ℕ), ∀ n ∈ ({1, 2} : Finset ℕ), Conjecture21At i n := by
  intro i hi n hn
  fin_cases hi <;> fin_cases hn
  · exact conjecture21At_of_check 0 (lim0 := 4) (lim := 13) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 2 (lim0 := 13) (lim := 49) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 0 (lim0 := 4) (lim := 16) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 4 (lim0 := 13) (lim := 61) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 1 (lim0 := 4) (lim := 19) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 6 (lim0 := 13) (lim := 73) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 1 (lim0 := 4) (lim := 22) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 8 (lim0 := 13) (lim := 85) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 2 (lim0 := 4) (lim := 25) (by decide) (by decide) (by decide)
  · exact conjecture21At_of_check 10 (lim0 := 13) (lim := 97) (by decide) (by decide) (by decide)

/-- Unconditional verification of `Papers.«arxiv-2407.13788».Conjecture22At i n` for all
`i ∈ {2, 3}` and `n ∈ {1, 2}`. -/
theorem conjecture22At_of_mem_small :
    ∀ i ∈ ({2, 3} : Finset ℕ), ∀ n ∈ ({1, 2} : Finset ℕ), Conjecture22At i n := by
  intro i hi n hn
  fin_cases hi <;> fin_cases hn
  · exact conjecture22At_of_check 0 0 (lim0 := 11) (lim := 21) (by decide) (by decide) (by decide)
  · exact conjecture22At_of_check 3 5 (lim0 := 41) (lim := 81) (by decide) (by decide) (by decide)
  · exact conjecture22At_of_check 1 2 (lim0 := 11) (lim := 31) (by decide) (by decide) (by decide)
  · exact conjecture22At_of_check 7 9 (lim0 := 41) (lim := 121) (by decide) (by decide) (by decide)

end Papers.arxiv_2407_13788
