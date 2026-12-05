module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01367.QuadraticPisot

/-!
# Quadratic Alternate Base Pair $\boldsymbol{\mathcal{B}}_m$ and Step (i)+(ii) Block Rewriting

This module formalizes the two-periodic alternate base
$\boldsymbol{\mathcal{B}}_m = (\delta_m / (\delta_m - 1), \delta_m - 1)$, the algebraic
rewriting identities `\eqref{eq:A}`–`\eqref{eq:C}`, the explicit radical formulas for `m = 2`,
and the Step (i)+(ii) block-rewriting algorithm (`\eqref{eq:rulefortypeA}`,
`\eqref{eq:rulefortypeB}`) in Section 6 (`\label{sec:example}`) of
`main.tex` (`arXiv:2402.01367`).

## Main declarations

* `Papers.«arxiv-2402.01367».quadBeta1`, `Papers.«arxiv-2402.01367».quadBeta2`,
  `Papers.«arxiv-2402.01367».quadAltBase`
* `Papers.«arxiv-2402.01367».quadBeta1_bounds`, `Papers.«arxiv-2402.01367».floor_quadBeta1`,
  `Papers.«arxiv-2402.01367».quadBeta2_bounds`, `Papers.«arxiv-2402.01367».floor_quadBeta2`,
  `Papers.«arxiv-2402.01367».quadBeta1_mul_quadBeta2`,
  `Papers.«arxiv-2402.01367».quadBeta1_mem_adjoin`,
  `Papers.«arxiv-2402.01367».quadBeta2_mem_adjoin`
* `Papers.«arxiv-2402.01367».quadBeta2_add_div_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».add_one_div_quadPisotDelta_eq_quadBeta2`,
  `Papers.«arxiv-2402.01367».add_quadBeta2_div_add_div_sq_eq`
* `Papers.«arxiv-2402.01367».quadPisotDelta_two`, `Papers.«arxiv-2402.01367».quadBeta1_two`,
  `Papers.«arxiv-2402.01367».quadBeta2_two`
* `Papers.«arxiv-2402.01367».exists_admissible_blocks_of_quadPisotDigits`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Section 6 (`\label{sec:example}`),
  Proposition 14 (`\label{pro:gama1}`), and Equations (`\eqref{eq:A}`, `\eqref{eq:B}`,
  `\eqref{eq:C}`, `\eqref{eq:rulefortypeA}`, `\eqref{eq:rulefortypeB}`):
  `Papers.«arxiv-2402.01367».quadBeta1`, `Papers.«arxiv-2402.01367».quadBeta2`,
  `Papers.«arxiv-2402.01367».quadAltBase`,
  `Papers.«arxiv-2402.01367».quadBeta2_add_div_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».add_one_div_quadPisotDelta_eq_quadBeta2`,
  `Papers.«arxiv-2402.01367».add_quadBeta2_div_add_div_sq_eq`,
  `Papers.«arxiv-2402.01367».quadPisotDelta_two`, `Papers.«arxiv-2402.01367».quadBeta1_two`,
  `Papers.«arxiv-2402.01367».quadBeta2_two`,
  `Papers.«arxiv-2402.01367».exists_admissible_blocks_of_quadPisotDigits`.
-/

public section

namespace Papers.arxiv_2402_01367

open Polynomial
open scoped IntermediateField

/-! ### 3. Alternate Base Pair `quadAltBase` and Step (i)+(ii) Block Rewriting -/

/-- First alternate base component `β₁ = δ_m / (δ_m - 1)`. -/
@[expose] noncomputable def quadBeta1 (m : ℕ) : ℝ := quadPisotDelta m / (quadPisotDelta m - 1)
/-- Definitional expansion of `quadBeta1`. -/
theorem quadBeta1_def (m : ℕ) : quadBeta1 m = quadPisotDelta m / (quadPisotDelta m - 1) := rfl
/-- Second alternate base component `β₂ = δ_m - 1`. -/
@[expose] noncomputable def quadBeta2 (m : ℕ) : ℝ := quadPisotDelta m - 1
/-- Definitional expansion of `quadBeta2`. -/
theorem quadBeta2_def (m : ℕ) : quadBeta2 m = quadPisotDelta m - 1 := rfl
/-- The two-periodic alternate base `![quadBeta1 m, quadBeta2 m]`. -/
@[expose] noncomputable def quadAltBase (m : ℕ) : Fin 2 → ℝ := ![quadBeta1 m, quadBeta2 m]
/-- Definitional expansion of `quadAltBase`. -/
theorem quadAltBase_def (m : ℕ) : quadAltBase m = ![quadBeta1 m, quadBeta2 m] := rfl
/-- Evaluation of `quadAltBase m` at index `0`. -/
@[simp, grind =] theorem quadAltBase_zero (m : ℕ) : quadAltBase m 0 = quadBeta1 m := rfl
/-- Evaluation of `quadAltBase m` at index `1`. -/
@[simp, grind =] theorem quadAltBase_one (m : ℕ) : quadAltBase m 1 = quadBeta2 m := rfl

/-- For `1 ≤ m`, `quadBeta1 m` lies strictly between `1` and `2`. -/
theorem quadBeta1_bounds {m : ℕ} (hm : 1 ≤ m) : 1 < quadBeta1 m ∧ quadBeta1 m < 2 := by
  have h2 := two_lt_quadPisotDelta hm; have hden : 0 < quadPisotDelta m - 1 := by linarith
  rw [quadBeta1_def, one_lt_div hden, div_lt_iff₀ hden]; exact ⟨by linarith, by linarith⟩
/-- For `1 ≤ m`, the natural floor of `quadBeta1 m` is `1`. -/
theorem floor_quadBeta1 {m : ℕ} (hm : 1 ≤ m) : ⌊quadBeta1 m⌋₊ = 1 := by
  obtain ⟨hl, hu⟩ := quadBeta1_bounds hm
  exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
/-- For every `m : ℕ`, `quadBeta2 m` lies strictly between `m` and `m + 1`. -/
theorem quadBeta2_bounds (m : ℕ) : (m : ℝ) < quadBeta2 m ∧ quadBeta2 m < (m : ℝ) + 1 := by
  obtain ⟨hl, hu⟩ := quadPisotDelta_bounds m; rw [quadBeta2_def]; exact ⟨by linarith, by linarith⟩
/-- The natural floor of `quadBeta2 m` is `m`. -/
@[simp, grind =] theorem floor_quadBeta2 (m : ℕ) : ⌊quadBeta2 m⌋₊ = m := by
  obtain ⟨hl, hu⟩ := quadBeta2_bounds m
  exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) m])).mpr ⟨hl.le, hu⟩
/-- Product identity `quadBeta1 m * quadBeta2 m = quadPisotDelta m`. -/
@[simp, grind =] theorem quadBeta1_mul_quadBeta2 (m : ℕ) :
    quadBeta1 m * quadBeta2 m = quadPisotDelta m := by
  rw [quadBeta1_def, quadBeta2_def, div_mul_cancel₀ _ (by linarith [one_lt_quadPisotDelta m])]
/-- `quadBeta1 m` belongs to the simple field extension `ℚ⟮quadPisotDelta m⟯`. -/
theorem quadBeta1_mem_adjoin (m : ℕ) : quadBeta1 m ∈ (ℚ⟮quadPisotDelta m⟯ : Set ℝ) := by
  rw [quadBeta1_def]; exact div_mem (IntermediateField.mem_adjoin_simple_self ℚ _)
    (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (one_mem _))
/-- `quadBeta2 m` belongs to the simple field extension `ℚ⟮quadPisotDelta m⟯`. -/
theorem quadBeta2_mem_adjoin (m : ℕ) : quadBeta2 m ∈ (ℚ⟮quadPisotDelta m⟯ : Set ℝ) := by
  rw [quadBeta2_def]; exact sub_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (one_mem _)

/-- Digit-rewriting identity `m + 1 = β₂ + β₂ / δ_m` for Step (i). -/
theorem quadBeta2_add_div_quadPisotDelta (m : ℕ) :
    (m : ℝ) + 1 = quadBeta2 m + quadBeta2 m / quadPisotDelta m := by
  rw [quadBeta2_def]; field_simp [(quadPisotDelta_pos m).ne']; linarith [quadPisotDelta_sq_sub m]
/-- Digit-rewriting identity `m + 1 / δ_m = β₂` for Step (ii) Type A. -/
theorem add_one_div_quadPisotDelta_eq_quadBeta2 (m : ℕ) :
    (m : ℝ) + 1 / quadPisotDelta m = quadBeta2 m := by
  rw [one_div, ← quadPisotDelta_sub_add_one, quadBeta2_def]; ring
/-- Digit-rewriting identity `m + β₂ / δ_m + β₂ / δ_m ^ 2 = β₂ + m / δ_m` for Step (ii) Type B. -/
theorem add_quadBeta2_div_add_div_sq_eq (m : ℕ) :
    (m : ℝ) + quadBeta2 m / quadPisotDelta m + quadBeta2 m / (quadPisotDelta m) ^ 2 =
      quadBeta2 m + (m : ℝ) / quadPisotDelta m := by
  have hA := congr_arg (· / quadPisotDelta m) (quadBeta2_add_div_quadPisotDelta m)
  linear_combination -hA + add_one_div_quadPisotDelta_eq_quadBeta2 m

/-- Explicit formula `quadPisotDelta 2 = (3 + √13) / 2` for `m = 2`. -/
theorem quadPisotDelta_two : quadPisotDelta 2 = (3 + Real.sqrt 13) / 2 := by
  rw [quadPisotDelta_def]; norm_num
/-- Explicit formula `quadBeta2 2 = (1 + √13) / 2` for `m = 2`. -/
theorem quadBeta2_two : quadBeta2 2 = (1 + Real.sqrt 13) / 2 := by
  rw [quadBeta2_def, quadPisotDelta_two]; ring
/-- Explicit formula `quadBeta1 2 = (5 + √13) / 6` for `m = 2`. -/
theorem quadBeta1_two : quadBeta1 2 = (5 + Real.sqrt 13) / 6 := by
  refine mul_right_cancel₀ (by linarith [(quadBeta2_bounds 2).1] : quadBeta2 2 ≠ 0) ?_
  rw [quadBeta1_mul_quadBeta2, quadPisotDelta_two, quadBeta2_two]
  calc (3 + Real.sqrt 13) / 2 = (5 + 6 * Real.sqrt 13 + Real.sqrt 13 ^ 2) / 12 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]; ring
    _ = (5 + Real.sqrt 13) / 6 * ((1 + Real.sqrt 13) / 2) := by ring

private lemma sum_fin_update_two {n : ℕ} {f f' : Fin n → ℝ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (hoff : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → f' i = f i)
    (hpair : f' i₀ + f' i₁ = f i₀ + f i₁) : ∑ i : Fin n, f' i = ∑ i : Fin n, f i := by
  classical
  have hi₀ : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
  have hi₁ : i₁ ∈ (Finset.univ : Finset (Fin n)).erase i₀ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
  rw [← Finset.add_sum_erase _ f' hi₀, ← Finset.add_sum_erase _ f' hi₁,
    ← Finset.add_sum_erase _ f hi₀, ← Finset.add_sum_erase _ f hi₁, ← add_assoc, ← add_assoc, hpair]
  exact congr_arg _ (Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hi; exact hoff i hi.2.1 hi.1)
private lemma sum_fin_update_three {n : ℕ} {f f' : Fin n → ℝ} {i₀ i₁ i₂ : Fin n}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hoff : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → f' i = f i)
    (htriple : f' i₀ + f' i₁ + f' i₂ = f i₀ + f i₁ + f i₂) :
    ∑ i : Fin n, f' i = ∑ i : Fin n, f i := by
  classical
  have hi₀ : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
  have hi₁ : i₁ ∈ (Finset.univ : Finset (Fin n)).erase i₀ :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩
  have hi₂ : i₂ ∈ ((Finset.univ : Finset (Fin n)).erase i₀).erase i₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i₂⟩⟩
  rw [← Finset.add_sum_erase _ f' hi₀, ← Finset.add_sum_erase _ f' hi₁,
    ← Finset.add_sum_erase _ f' hi₂, ← Finset.add_sum_erase _ f hi₀,
    ← Finset.add_sum_erase _ f hi₁, ← Finset.add_sum_erase _ f hi₂,
    ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, htriple]
  exact congr_arg _ (Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hi
    exact hoff i hi.2.2.1 hi.2.1 hi.1)

private noncomputable def blockTermVal (m n : ℕ) (b : ℕ × ℕ) (i : Fin n) : ℝ :=
  ((b.1 : ℝ) * quadBeta2 m + (b.2 : ℝ)) * (quadPisotDelta m) ^ (n - 1 - (i : ℕ))
private def StepTwoState (m n : ℕ) (hn : 2 ≤ n) (d : Fin n → ℕ) (k : ℕ)
    (B : Fin n → ℕ × ℕ) (P : Finset ℕ) : Prop :=
  k ≤ n ∧ (∀ i : Fin n, B i = (1, 0) ∨ ((B i).1 = 0 ∧ (B i).2 ≤ m)) ∧
  (∑ i : Fin n, blockTermVal m n (B i) i =
    ∑ i : Fin n, (d i : ℝ) * (quadPisotDelta m) ^ (n - 1 - (i : ℕ))) ∧
  (B ⟨n - 1, by omega⟩ = (0, 0) ∨ B ⟨n - 1, by omega⟩ = (1, 0)) ∧
  (∀ j : Fin n, (j : ℕ) < k → B j = (0, m) →
    ∃ hj : (j : ℕ) + 1 < n, B ⟨(j : ℕ) + 1, hj⟩ = (0, 0)) ∧
  (∀ p ∈ P, k ≤ p ∧ p + 1 < n) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p + 1 ≠ q) ∧
  (∀ j : Fin n, k ≤ (j : ℕ) → (B j = (1, 0) ↔ (j : ℕ) ∈ P ∨ (0 < (j : ℕ) ∧ (j : ℕ) - 1 ∈ P)))

private lemma exists_reduced_blocks_step_one {m n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd_le : ∀ i, d i ≤ m + 1) (hd_last : d ⟨n - 1, by omega⟩ = 0)
    (hd_succ : ∀ (i : ℕ) (hi : i + 1 < n), d ⟨i, by omega⟩ = m + 1 → d ⟨i + 1, hi⟩ = 0) :
    ∃ B P, StepTwoState m n hn d 0 B P := by
  have hpass : ∀ rem k, rem = n - k → k ≤ n → ∀ (B : Fin n → ℕ × ℕ) (P : Finset ℕ),
      (∀ i : Fin n, (i : ℕ) < k → B i = (1, 0) ∨ ((B i).1 = 0 ∧ (B i).2 ≤ m)) →
      (∀ i : Fin n, k ≤ (i : ℕ) → B i = (0, d i)) →
      (∑ i : Fin n, blockTermVal m n (B i) i =
        ∑ i : Fin n, (d i : ℝ) * (quadPisotDelta m) ^ (n - 1 - (i : ℕ))) →
      (B ⟨n - 1, by omega⟩ = (0, 0) ∨ B ⟨n - 1, by omega⟩ = (1, 0)) →
      (∀ p ∈ P, p + 1 < k) → (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p + 1 ≠ q) →
      (∀ i : Fin n, (i : ℕ) < k →
        (B i = (1, 0) ↔ (i : ℕ) ∈ P ∨ (0 < (i : ℕ) ∧ (i : ℕ) - 1 ∈ P))) →
      ∃ B' P', StepTwoState m n hn d 0 B' P' := by
    intro rem; induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro k _ hkn B P hpref hsuff hsum hlast hP_lt hP_disj hP_iff
      rcases eq_or_lt_of_le hkn with hkeq | hkltn
      · subst hkeq; exact ⟨B, P, Nat.zero_le _, fun i ↦ hpref i i.2, hsum, hlast,
          fun _ h ↦ (Nat.not_lt_zero _ h).elim,
          fun p hp ↦ ⟨Nat.zero_le p, hP_lt p hp⟩, hP_disj, fun i _ ↦ hP_iff i i.2⟩
      · let i₀ : Fin n := ⟨k, hkltn⟩
        by_cases hdk : d i₀ = m + 1
        · have hk1 : k + 1 < n := by
            have : k ≠ n - 1 := fun heq ↦ by
              rw [show i₀ = ⟨n - 1, by omega⟩ from Fin.ext heq, hd_last] at hdk; omega
            omega
          let i₁ : Fin n := ⟨k + 1, hk1⟩
          let B' : Fin n → ℕ × ℕ := fun i ↦
            if (i : ℕ) = k ∨ (i : ℕ) = k + 1 then (1, 0) else B i
          refine ih (n - (k + 2)) (by omega) (k + 2) rfl (by omega) B' (insert k P)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro i hi; dsimp [B']; split_ifs; exacts [Or.inl rfl, hpref i (by omega)]
          · intro i hi; have hnot : ¬ ((i : ℕ) = k ∨ (i : ℕ) = k + 1) := by omega
            simp only [B', hnot, ↓reduceIte]; exact hsuff i (by omega)
          · rw [← hsum]
            refine sum_fin_update_two (i₀ := i₀) (i₁ := i₁)
              (fun h ↦ by have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega)
              (fun i hi0 hi1 ↦ by
                have h0 : (i : ℕ) ≠ k := fun h ↦ hi0 (Fin.ext h)
                have h1 : (i : ℕ) ≠ k + 1 := fun h ↦ hi1 (Fin.ext h)
                simp [B', h0, h1]) ?_
            rw [show B' i₀ = (1, 0) by simp [B', i₀], show B' i₁ = (1, 0) by simp [B', i₁],
              hsuff i₀ le_rfl, hdk, hsuff i₁ (by dsimp [i₁]; omega), hd_succ k hk1 hdk]
            dsimp only [blockTermVal, i₀, i₁]; set e := n - 1 - (k + 1)
            rw [show n - 1 - k = e + 1 by omega, pow_succ]
            have hA := quadBeta2_add_div_quadPisotDelta m
            have hA' : ((m : ℝ) + 1) * quadPisotDelta m =
                quadBeta2 m * quadPisotDelta m + quadBeta2 m := by
              field_simp [(quadPisotDelta_pos m).ne'] at hA; linarith
            push_cast; linear_combination (quadPisotDelta m ^ e) * hA'.symm
          · dsimp [B']; split_ifs; exacts [Or.inr rfl, hlast]
          · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpP
            · omega
            · have := hP_lt p hpP; omega
          · intro p hp q hq hpq heq
            rcases Finset.mem_insert.mp hp with rfl | hpP <;>
              rcases Finset.mem_insert.mp hq with rfl | hqP <;>
                first | exact hpq rfl | exact hP_disj p hpP q hqP hpq heq |
                  (have := hP_lt q hqP; omega) | (have := hP_lt p hpP; omega)
          · intro i hi; dsimp only [B']; split_ifs with hik
            · simp only [true_iff, Finset.mem_insert]
              exact hik.imp Or.inl fun h1 ↦ ⟨by omega, Or.inl (by omega)⟩
            · rw [hP_iff i (by omega)]; simp only [Finset.mem_insert]
              refine ⟨fun h ↦ h.imp Or.inr fun ⟨h2, h3⟩ ↦ ⟨h2, Or.inr h3⟩, fun h ↦ ?_⟩
              rcases h with (rfl | h1) | ⟨h2, h3 | h3⟩ <;> first | omega | exact Or.inl h1 |
                exact Or.inr ⟨h2, h3⟩
        · have hd_le_m : d i₀ ≤ m := by have := hd_le i₀; omega
          refine ih (n - (k + 1)) (by omega) (k + 1) rfl (by omega) B P ?_
            (fun i hi ↦ hsuff i (by omega)) hsum hlast
            (fun p hp ↦ by have := hP_lt p hp; omega) hP_disj ?_
          · intro i hi; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
            · exact hpref i hilt
            · rw [show i = i₀ from Fin.ext hieq, hsuff i₀ le_rfl]; exact Or.inr ⟨rfl, hd_le_m⟩
          · intro i hi; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
            · exact hP_iff i hilt
            · rw [show i = i₀ from Fin.ext hieq, hsuff i₀ le_rfl]
              simp only [Prod.mk.injEq, zero_ne_one, false_and, false_iff, not_or, not_and]
              exact ⟨fun hkP ↦ by have := hP_lt k hkP; omega,
                fun _ hk1P ↦ by have := hP_lt (k - 1) hk1P; omega⟩
  exact hpass n 0 (by omega) (by omega) (fun i ↦ (0, d i)) ∅
    (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (fun _ _ ↦ rfl) (by simp [blockTermVal])
    (Or.inl (by simp [hd_last])) (by simp) (by simp) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)

private lemma hadm_prefix_of_eq_lt {m n k : ℕ} (hm : 1 ≤ m) {B B' : Fin n → ℕ × ℕ}
    (hkltn : k < n) (hBm : B ⟨k, hkltn⟩ = (0, m))
    (hadm : ∀ j : Fin n, (j : ℕ) < k → B j = (0, m) →
      ∃ hj : (j : ℕ) + 1 < n, B ⟨(j : ℕ) + 1, hj⟩ = (0, 0))
    (heq_lt : ∀ j : Fin n, (j : ℕ) < k → B' j = B j)
    {j : Fin n} (hjk : (j : ℕ) < k) (hB'j : B' j = (0, m)) :
    ∃ hj : (j : ℕ) + 1 < n, B' ⟨(j : ℕ) + 1, hj⟩ = (0, 0) := by
  rw [heq_lt j hjk] at hB'j; obtain ⟨hj1, hBj1⟩ := hadm j hjk hB'j
  have hj1_lt : (j : ℕ) + 1 < k := by
    by_contra hge
    have hfin : (⟨(j : ℕ) + 1, hj1⟩ : Fin n) = ⟨k, hkltn⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, hBm] at hBj1; simp at hBj1; omega
  exact ⟨hj1, (heq_lt ⟨(j : ℕ) + 1, hj1⟩ hj1_lt).trans hBj1⟩

private lemma stepTwo_typeB {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {d : Fin n → ℕ} {k : ℕ}
    {B : Fin n → ℕ × ℕ} {P : Finset ℕ} (hst : StepTwoState m n hn d k B P) (hkltn : k < n)
    (hkP : k ∉ P) (hBm : B ⟨k, hkltn⟩ = (0, m)) (hk1 : k + 1 < n)
    (hB1_one : B ⟨k + 1, hk1⟩ = (1, 0)) :
    ∃ k' B' P', k < k' ∧ StepTwoState m n hn d k' B' P' := by
  obtain ⟨_, halph, hsum, hlast, hadm, hP_bounds, hP_disj, hP_iff⟩ := hst
  let i₀ : Fin n := ⟨k, hkltn⟩; let i₁ : Fin n := ⟨k + 1, hk1⟩
  have hk1_in_P : k + 1 ∈ P := by
    have hiff := (hP_iff i₁ (by dsimp [i₁]; omega)).mp hB1_one
    dsimp [i₁] at hiff; exact hiff.resolve_right fun ⟨_, h2⟩ ↦ hkP (by simpa using h2)
  have hk2 : k + 2 < n := (hP_bounds (k + 1) hk1_in_P).2
  let i₂ : Fin n := ⟨k + 2, hk2⟩
  have hB2_one : B i₂ = (1, 0) := (hP_iff i₂ (by dsimp [i₂]; omega)).mpr
    (Or.inr ⟨by simp only [i₂]; omega, by simp only [i₂]; exact hk1_in_P⟩)
  let B' : Fin n → ℕ × ℕ := fun i ↦
    if (i : ℕ) = k then (1, 0) else if (i : ℕ) = k + 1 then (0, m)
    else if (i : ℕ) = k + 2 then (0, 0) else B i
  have hB'_ge : ∀ j : Fin n, (j : ℕ) ≠ k → (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → B' j = B j :=
    fun j h0 h1 h2 ↦ by simp only [B', h0, h1, h2, ↓reduceIte]
  refine ⟨k + 3, B', P.erase (k + 1), by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp [B']; split_ifs
    exacts [Or.inl rfl, Or.inr ⟨rfl, le_rfl⟩, Or.inr ⟨rfl, Nat.zero_le m⟩, halph i]
  · rw [← hsum]
    refine sum_fin_update_three (i₀ := i₀) (i₁ := i₁) (i₂ := i₂)
      (fun h ↦ by have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega)
      (fun h ↦ by have := congr_arg Fin.val h; dsimp [i₀, i₂] at this; omega)
      (fun h ↦ by have := congr_arg Fin.val h; dsimp [i₁, i₂] at this; omega)
      (fun i hi0 hi1 hi2 ↦ congr_arg (blockTermVal m n · i) (hB'_ge i (fun h ↦ hi0 (Fin.ext h))
        (fun h ↦ hi1 (Fin.ext h)) (fun h ↦ hi2 (Fin.ext h)))) ?_
    rw [show B' i₀ = (1, 0) by simp [B', i₀], show B' i₁ = (0, m) by simp [B', i₁],
      show B' i₂ = (0, 0) by simp [B', i₂], hBm, hB1_one, hB2_one]
    dsimp only [blockTermVal, i₀, i₁, i₂]; set e := n - 1 - (k + 2)
    rw [show n - 1 - (k + 1) = e + 1 by omega, show n - 1 - k = e + 2 by omega,
      pow_add, pow_add, pow_one]
    have hC := add_quadBeta2_div_add_div_sq_eq m
    have hC' : (m : ℝ) * quadPisotDelta m ^ 2 + quadBeta2 m * quadPisotDelta m + quadBeta2 m =
        quadBeta2 m * quadPisotDelta m ^ 2 + (m : ℝ) * quadPisotDelta m := by
      field_simp [(quadPisotDelta_pos m).ne'] at hC; linarith
    push_cast; linear_combination (quadPisotDelta m ^ e) * hC'.symm
  · dsimp only [B']; split_ifs; all_goals first | omega | exact Or.inl rfl
  · intro j hj hB'j; by_cases hjk : (j : ℕ) < k
    · exact hadm_prefix_of_eq_lt hm hkltn hBm hadm
        (fun l hl ↦ hB'_ge l (by omega) (by omega) (by omega)) hjk hB'j
    · rcases show (j : ℕ) = k ∨ (j : ℕ) = k + 1 ∨ (j : ℕ) = k + 2 by omega with h0 | h1 | h2
      · simp [B', h0] at hB'j
      · refine ⟨by omega, ?_⟩; dsimp only [B']; split_ifs <;> first | omega | rfl
      · dsimp only [B'] at hB'j; split_ifs at hB'j <;> simp_all; omega
  · intro p hp; obtain ⟨hp_ne, hp_in⟩ := Finset.mem_erase.mp hp; have hpb := hP_bounds p hp_in
    have : p ≠ k := fun heq ↦ hkP (heq ▸ hp_in)
    have : k + 2 ≠ p := hP_disj (k + 1) hk1_in_P p hp_in hp_ne.symm
    exact ⟨by omega, hpb.2⟩
  · intro p hp q hq; exact hP_disj p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)
  · intro j hj; rw [hB'_ge j (by omega) (by omega) (by omega), hP_iff j (by omega)]
    simp only [Finset.mem_erase]
    exact ⟨fun h ↦ h.imp (fun h1 ↦ ⟨by omega, h1⟩) (fun ⟨h2, h3⟩ ↦ ⟨h2, ⟨by omega, h3⟩⟩),
      fun h ↦ h.imp And.right (fun ⟨h2, _, h3⟩ ↦ ⟨h2, h3⟩)⟩

private lemma stepTwo_typeA {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {d : Fin n → ℕ} {k b : ℕ}
    {B : Fin n → ℕ × ℕ} {P : Finset ℕ} (hst : StepTwoState m n hn d k B P) (hkltn : k < n)
    (hkP : k ∉ P) (hBm : B ⟨k, hkltn⟩ = (0, m)) (hk1 : k + 1 < n)
    (hB1_eq : B ⟨k + 1, hk1⟩ = (0, b)) (hbpos : 0 < b) (hble : b ≤ m) :
    ∃ k' B' P', k < k' ∧ StepTwoState m n hn d k' B' P' := by
  obtain ⟨_, halph, hsum, hlast, hadm, hP_bounds, hP_disj, hP_iff⟩ := hst
  let i₀ : Fin n := ⟨k, hkltn⟩; let i₁ : Fin n := ⟨k + 1, hk1⟩
  have hk1_notin_P : k + 1 ∉ P := fun hin ↦ by
    have := (hP_iff i₁ (by dsimp [i₁]; omega)).mpr (Or.inl hin); rw [hB1_eq] at this; simp at this
  have hk1_ne_last : k + 1 ≠ n - 1 := fun heq ↦ by
    rw [show (⟨k + 1, hk1⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext heq] at hB1_eq
    rcases hlast with hl0 | hl1
    · rw [hl0] at hB1_eq; simp at hB1_eq; omega
    · rw [hl1] at hB1_eq; simp at hB1_eq
  let B' : Fin n → ℕ × ℕ := fun i ↦
    if (i : ℕ) = k then (1, 0) else if (i : ℕ) = k + 1 then (0, b - 1) else B i
  have hB'_off : ∀ j : Fin n, (j : ℕ) ≠ k → (j : ℕ) ≠ k + 1 → B' j = B j :=
    fun j h0 h1 ↦ by simp only [B', h0, h1, ↓reduceIte]
  refine ⟨k + 2, B', P, by omega, by omega, ?_, ?_, ?_, ?_, ?_, hP_disj, ?_⟩
  · intro i; dsimp [B']; split_ifs; exacts [Or.inl rfl, Or.inr ⟨rfl, by omega⟩, halph i]
  · rw [← hsum]
    refine sum_fin_update_two (i₀ := i₀) (i₁ := i₁)
      (fun h ↦ by have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega)
      (fun i hi0 hi1 ↦ congr_arg (blockTermVal m n · i) (hB'_off i (fun h ↦ hi0 (Fin.ext h))
        (fun h ↦ hi1 (Fin.ext h)))) ?_
    rw [show B' i₀ = (1, 0) by simp [B', i₀], show B' i₁ = (0, b - 1) by simp [B', i₁],
      hBm, hB1_eq]; dsimp only [blockTermVal, i₀, i₁]; set e := n - 1 - (k + 1)
    rw [show n - 1 - k = e + 1 by omega, pow_succ]
    have hB := add_one_div_quadPisotDelta_eq_quadBeta2 m
    have hB' : (m : ℝ) * quadPisotDelta m + 1 = quadBeta2 m * quadPisotDelta m := by
      field_simp [(quadPisotDelta_pos m).ne'] at hB; linarith
    rw [show ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 by rw [Nat.cast_sub hbpos, Nat.cast_one]]
    push_cast; linear_combination (quadPisotDelta m ^ e) * hB'.symm
  · rw [hB'_off ⟨n - 1, by omega⟩ (by dsimp; omega) (by dsimp; exact hk1_ne_last.symm)]; exact hlast
  · intro j hj hB'j; by_cases hjk : (j : ℕ) < k
    · exact hadm_prefix_of_eq_lt hm hkltn hBm hadm
        (fun l hl ↦ hB'_off l (by omega) (by omega)) hjk hB'j
    · rcases show (j : ℕ) = k ∨ (j : ℕ) = k + 1 by omega with h0 | h1
      · simp [B', h0] at hB'j
      · dsimp only [B'] at hB'j; split_ifs at hB'j <;> simp_all; omega
  · intro p hp; have hpb := hP_bounds p hp
    have : p ≠ k := fun h ↦ hkP (h ▸ hp)
    have : p ≠ k + 1 := fun h ↦ hk1_notin_P (h ▸ hp)
    exact ⟨by omega, hpb.2⟩
  · intro j hj; rw [hB'_off j (by omega) (by omega)]; exact hP_iff j (by omega)

private lemma stepTwo_advance {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {d : Fin n → ℕ} {k : ℕ}
    {B : Fin n → ℕ × ℕ} {P : Finset ℕ} (hst : StepTwoState m n hn d k B P) (hkltn : k < n) :
    ∃ k' B' P', k < k' ∧ StepTwoState m n hn d k' B' P' := by
  let i₀ : Fin n := ⟨k, hkltn⟩
  by_cases hkP : k ∈ P
  · obtain ⟨_, halph, hsum, hlast, hadm, hP_bounds, hP_disj, hP_iff⟩ := hst
    have hk1 : k + 1 < n := (hP_bounds k hkP).2
    have hB0 : B i₀ = (1, 0) := (hP_iff i₀ le_rfl).mpr (Or.inl hkP)
    have hB1 : B ⟨k + 1, hk1⟩ = (1, 0) := (hP_iff ⟨k + 1, hk1⟩ (by dsimp; omega)).mpr
      (Or.inr ⟨by dsimp; omega, by dsimp; exact hkP⟩)
    refine ⟨k + 2, B, P.erase k, by omega, by omega, halph, hsum, hlast, ?_, ?_, ?_, ?_⟩
    · intro j hj hBj; by_cases hjk : (j : ℕ) < k
      · exact hadm j hjk hBj
      · rcases show (j : ℕ) = k ∨ (j : ℕ) = k + 1 by omega with h0 | h1
        · rw [show j = i₀ from Fin.ext h0, hB0] at hBj; simp at hBj
        · rw [show j = ⟨k + 1, hk1⟩ from Fin.ext h1, hB1] at hBj; simp at hBj
    · intro p hp; obtain ⟨hp_ne, hp_in⟩ := Finset.mem_erase.mp hp; have hpb := hP_bounds p hp_in
      have := hP_disj k hkP p hp_in hp_ne.symm; exact ⟨by omega, hpb.2⟩
    · intro p hp q hq; exact hP_disj p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)
    · intro j hj; rw [hP_iff j (by omega)]; simp only [Finset.mem_erase]
      exact ⟨fun h ↦ h.imp (fun h1 ↦ ⟨by omega, h1⟩) (fun ⟨h2, h3⟩ ↦ ⟨h2, ⟨by omega, h3⟩⟩),
        fun h ↦ h.imp And.right (fun ⟨h2, _, h3⟩ ↦ ⟨h2, h3⟩)⟩
  · by_cases hBm : B i₀ = (0, m)
    · have hk1 : k + 1 < n := by
        have : k ≠ n - 1 := fun heq ↦ by
          rw [show i₀ = ⟨n - 1, by omega⟩ from Fin.ext heq] at hBm
          rcases hst.2.2.2.1 with hl0 | hl1
          · rw [hl0] at hBm; simp at hBm; omega
          · rw [hl1] at hBm; simp at hBm
        omega
      rcases hst.2.1 ⟨k + 1, hk1⟩ with hB1_one | ⟨hB1_fst, hB1_snd⟩
      · exact stepTwo_typeB hm hn hst hkltn hkP hBm hk1 hB1_one
      · have hB1_eq : B ⟨k + 1, hk1⟩ = (0, (B ⟨k + 1, hk1⟩).2) := Prod.ext hB1_fst rfl
        rcases Nat.eq_zero_or_pos (B ⟨k + 1, hk1⟩).2 with hb0 | hbpos
        · obtain ⟨_, halph, hsum, hlast, hadm, hP_bounds, hP_disj, hP_iff⟩ := hst
          have hB1_zero : B ⟨k + 1, hk1⟩ = (0, 0) := by rw [hB1_eq, hb0]
          have hk1_notin_P : k + 1 ∉ P := fun hin ↦ by
            have := (hP_iff ⟨k + 1, hk1⟩ (by dsimp; omega)).mpr (Or.inl hin)
            rw [hB1_zero] at this; simp at this
          refine ⟨k + 2, B, P, by omega, by omega, halph, hsum, hlast, ?_, ?_, hP_disj,
            fun j hj ↦ hP_iff j (by omega)⟩
          · intro j hj hBj; by_cases hjk : (j : ℕ) < k
            · exact hadm j hjk hBj
            · rcases show (j : ℕ) = k ∨ (j : ℕ) = k + 1 by omega with h0 | h1
              · exact ⟨by omega, by simpa [h0] using hB1_zero⟩
              · rw [show j = ⟨k + 1, hk1⟩ from Fin.ext h1, hB1_zero] at hBj; simp at hBj; omega
          · intro p hp; have hpb := hP_bounds p hp
            have : p ≠ k := fun h ↦ hkP (h ▸ hp)
            have : p ≠ k + 1 := fun h ↦ hk1_notin_P (h ▸ hp)
            exact ⟨by omega, hpb.2⟩
        · exact stepTwo_typeA hm hn hst hkltn hkP hBm hk1 hB1_eq hbpos hB1_snd
    · obtain ⟨_, halph, hsum, hlast, hadm, hP_bounds, hP_disj, hP_iff⟩ := hst
      refine ⟨k + 1, B, P, by omega, by omega, halph, hsum, hlast, ?_, ?_, hP_disj,
        fun j hj ↦ hP_iff j (by omega)⟩
      · intro j hj hBj; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjeq
        · exact hadm j hjk hBj
        · rw [show j = i₀ from Fin.ext hjeq] at hBj; exact (hBm hBj).elim
      · intro p hp; have hpb := hP_bounds p hp
        have : p ≠ k := fun h ↦ hkP (h ▸ hp)
        exact ⟨by omega, hpb.2⟩

/-- Given `1 ≤ m`, `2 ≤ n`, and a base-`δ_m` digit tuple `d : Fin n → ℕ` bounded by `m + 1`,
ending in `0`, and having every `m + 1` followed by `0`, there exists a sequence of blocks
`blocks : Fin n → ℕ × ℕ` in `{(1, 0)} ∪ {(0, b) | b ≤ m}` having the same base-`δ_m` evaluation,
ending in `(0, 0)` or `(1, 0)`, and having every `(0, m)` block immediately followed by
`(0, 0)`. -/
theorem exists_admissible_blocks_of_quadPisotDigits {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {d : Fin n → ℕ} (hd_le : ∀ i, d i ≤ m + 1) (hd_last : d ⟨n - 1, by omega⟩ = 0)
    (hd_succ : ∀ (i : ℕ) (hi : i + 1 < n), d ⟨i, by omega⟩ = m + 1 → d ⟨i + 1, hi⟩ = 0) :
    ∃ blocks : Fin n → ℕ × ℕ,
      (∀ i : Fin n, blocks i = (1, 0) ∨ ((blocks i).1 = 0 ∧ (blocks i).2 ≤ m)) ∧
      (∑ i : Fin n,
          (((blocks i).1 : ℝ) * quadBeta2 m + ((blocks i).2 : ℝ)) *
            (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) =
        ∑ i : Fin n, (d i : ℝ) * (quadPisotDelta m) ^ (n - 1 - (i : ℕ))) ∧
      (blocks ⟨n - 1, by omega⟩ = (0, 0) ∨ blocks ⟨n - 1, by omega⟩ = (1, 0)) ∧
      (∀ i : Fin n, blocks i = (0, m) →
        ∃ hi : (i : ℕ) + 1 < n, blocks ⟨(i : ℕ) + 1, hi⟩ = (0, 0)) := by
  obtain ⟨B₀, P₀, hst₀⟩ := exists_reduced_blocks_step_one hn hd_le hd_last hd_succ
  have hloop : ∀ rem k B P, rem = n - k → StepTwoState m n hn d k B P →
      ∃ blocks P', StepTwoState m n hn d n blocks P' := by
    intro rem; induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro k B P _ hst; rcases eq_or_lt_of_le hst.1 with hkeq | hkltn
      · subst hkeq; exact ⟨B, P, hst⟩
      · obtain ⟨k', B', P', hlt, hst'⟩ := stepTwo_advance hm hn hst hkltn
        have hk'le : k' ≤ n := hst'.1; exact ih (n - k') (by omega) k' B' P' rfl hst'
  obtain ⟨blocks, _, hst⟩ := hloop n 0 B₀ P₀ (by omega) hst₀
  exact ⟨blocks, hst.2.1, hst.2.2.1, hst.2.2.2.1, fun i hi ↦ hst.2.2.2.2.1 i i.2 hi⟩


end Papers.arxiv_2402_01367
