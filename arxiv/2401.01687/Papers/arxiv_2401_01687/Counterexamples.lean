module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v3),
   https://arxiv.org/abs/2401.01687. Original paper copyright (c) 2024 Walaa Asakly and
   Noor Kezil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_01687.NonSymmetricPeakSeries
public import Papers.arxiv_2401_01687.SymmetricPeakSeries

import Mathlib.Tactic.Ring

/-!
# Shared-Carrier Counterexamples to Higher-Order $q$-Generating Series Claims

Proves `0-sorry` standard-Lean-axioms disproofs on the shared package carriers showing where the
bivariate generating-function formulas in `arXiv:2401.01687v3` diverge at order $(q - 1)^2$ while
agreeing identically at $q = 1$ and in $\frac{\partial}{\partial q}\big|_{q = 1}$:

1. **Theorem 1 (`\label{Th1}`, `main.tex`, lines 98–106)**: at $k = 2, n = 5$,
   `[X^5] paperSymPeakPartitionSeries ℤ 2 = 7 + 8 q` (`[q^2] = 0`), whereas the exact series has
   `[q^2] [X^5] symPeakPartitionSeries ℤ 2 = 1` (witnessed by canonical sequential form `12121`), so
   `paperSymPeakPartitionSeries ℤ 2 ≠ symPeakPartitionSeries ℤ 2`.
2. **Theorem 2 (`\label{Th2}`, `main.tex`, lines 203–211)**: at $k = 3, n = 6$,
   `[X^6] paperNonSymPeakPartitionSeries ℤ 3 = 63 + 27 q` (`[q^2] = 0`), whereas the exact series
   has `[q^2] [X^6] nonSymPeakPartitionSeries ℤ 3 = 1` (witnessed by canonical sequential form
   `123132`), so `paperNonSymPeakPartitionSeries ℤ 3 ≠ nonSymPeakPartitionSeries ℤ 3`.
3. **Word recurrences $W_3(x, q)$ (`main.tex`, line 103) and $\widetilde{W}_3(x, q)$ (`main.tex`,
   line 209)**: at $j = 3, n = 5$, `[q^2] [X^5] paperWordSymPeakSeries ℤ 3 = 8 ≠ 5 =
   [q^2] [X^5] wordSymPeakSeries ℤ 3`, and `[q^2] [X^5] paperWordNonSymPeakSeries ℤ 3 = 4 ≠ 2 =
   [q^2] [X^5] wordNonSymPeakSeries ℤ 3`.
4. **Lemma 1 (`\label{lem1}`, `main.tex`, line 141) signed $k = 0$ boundary**: over `ℤ`, replacing
   `((0 - 1 : ℕ) : ℤ)` by signed `((0 : ℤ) - 1)` yields `-X ≠ 0` at $k = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open Finset PowerSeries

private lemma poly_coeff_sum_X_pow {α : Type*} (S : Finset α) (stat : α → ℕ) (r : ℕ) :
    (∑ x ∈ S, (Polynomial.X : Polynomial ℤ) ^ stat x).coeff r =
      (#(S.filter fun x ↦ stat x = r) : ℤ) := by
  have hsum : (∑ x ∈ S, (Polynomial.X : Polynomial ℤ) ^ stat x).coeff r =
      ∑ x ∈ S, ((Polynomial.X : Polynomial ℤ) ^ stat x).coeff r := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, Polynomial.coeff_add, ih]
  rw [hsum, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Polynomial.coeff_X_pow]
  by_cases h : stat x = r
  · subst h
    simp
  · have hne : r ≠ stat x := Ne.symm h
    simp [h, hne]

private lemma coeff_X_sq_ce {A : Type*} [Semiring A] (n : ℕ) :
    coeff n (X ^ 2 : A⟦X⟧) = if n = 2 then 1 else 0 := by
  rw [← mul_one (X ^ 2 : A⟦X⟧), coeff_X_pow_mul']
  split_ifs with h1 h2
  · subst h2
    simp
  · have hne : n - 2 ≠ 0 := by omega
    simp [hne]
  · omega
  · rfl

private lemma coeff_linear_step {A : Type*} [CommRing A] (a₁ a₂ a₃ : A) (F : A⟦X⟧) (n : ℕ) :
    coeff n ((1 - C a₁ * X - C a₂ * X ^ 2 + C a₃ * X ^ 3) * F) =
      coeff n F -
        (if 1 ≤ n then a₁ * coeff (n - 1) F else 0) -
        (if 2 ≤ n then a₂ * coeff (n - 2) F else 0) +
        (if 3 ≤ n then a₃ * coeff (n - 3) F else 0) := by
  have hexp : (1 - C a₁ * X - C a₂ * X ^ 2 + C a₃ * X ^ 3) * F =
      F - C a₁ * (X ^ 1 * F) - C a₂ * (X ^ 2 * F) + C a₃ * (X ^ 3 * F) := by ring
  rw [hexp, map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [mul_ite, mul_zero]

/-! ### 1. Exact polynomial relation and low-degree coefficients of $W_2(X, q)$ -/

private lemma paperWordSymPeakSeries_two_rel :
    let u : Polynomial ℤ := Polynomial.X - 1
    (1 - C 2 * X - C u * X ^ 2 + C u * X ^ 3) * paperWordSymPeakSeries ℤ 2 =
      1 - C u * X ^ 2 := by
  intro u
  rw [paperWordSymPeakSeries_succ, paperWordSymPeakSeries_one]
  set U1 := invOfUnit (1 - (X : (Polynomial ℤ)⟦X⟧)) 1
  have hU1 : (1 - X) * U1 = 1 := mul_invOfUnit _ 1 (by simp)
  set N := X * (qVar ℤ - 1) + (1 - X * (qVar ℤ - 1)) * U1
  set D := 1 - X * (1 - qVar ℤ) * (1 - ((1 : ℕ) : (Polynomial ℤ)⟦X⟧) * X) -
    X * U1 * (X * ((1 : ℕ) : (Polynomial ℤ)⟦X⟧) +
      qVar ℤ * (1 - X * ((1 : ℕ) : (Polynomial ℤ)⟦X⟧)))
  have hinvD : D * invOfUnit D 1 = 1 := mul_invOfUnit _ 1 (by simp [D])
  have hCu : C u = qVar ℤ - 1 := by
    simp [u, qVar_def, map_sub, map_one]
  have hC2 : (C 2 : (Polynomial ℤ)⟦X⟧) = 2 := by simp [map_ofNat]
  have hD : (1 - X) * D = 1 - C 2 * X - C u * X ^ 2 + C u * X ^ 3 := by
    rw [hCu, hC2]
    calc (1 - X) * D
        = (1 - X) * (1 - X * (1 - qVar ℤ) * (1 - X)) -
            X * ((1 - X) * U1) * (X + qVar ℤ * (1 - X)) := by
          simp only [D, Nat.cast_one, one_mul, mul_one]
          ring
      _ = 1 - 2 * X - (qVar ℤ - 1) * X ^ 2 + (qVar ℤ - 1) * X ^ 3 := by
          rw [hU1]
          ring
  have hN : (1 - X) * N = 1 - C u * X ^ 2 := by
    rw [hCu]
    calc (1 - X) * N
        = X * (qVar ℤ - 1) * (1 - X) + (1 - X * (qVar ℤ - 1)) * ((1 - X) * U1) := by
          dsimp [N]
          ring
      _ = 1 - (qVar ℤ - 1) * X ^ 2 := by
          rw [hU1]
          ring
  calc (1 - C 2 * X - C u * X ^ 2 + C u * X ^ 3) * (N * invOfUnit D 1)
      = ((1 - X) * N) * (D * invOfUnit D 1) := by
        rw [← hD]
        ring
    _ = 1 - C u * X ^ 2 := by rw [hinvD, mul_one, hN]

private lemma coeffs_paperWordSymPeakSeries_two :
    coeff 0 (paperWordSymPeakSeries ℤ 2) = 1 ∧
      coeff 1 (paperWordSymPeakSeries ℤ 2) = 2 ∧
      coeff 2 (paperWordSymPeakSeries ℤ 2) = 4 ∧
      coeff 3 (paperWordSymPeakSeries ℤ 2) = 7 + Polynomial.X ∧
      coeff 4 (paperWordSymPeakSeries ℤ 2) = 12 + 4 * Polynomial.X ∧
      coeff 5 (paperWordSymPeakSeries ℤ 2) = 21 + 10 * Polynomial.X + Polynomial.X ^ 2 := by
  have hrel := paperWordSymPeakSeries_two_rel
  dsimp only at hrel
  set W2 := paperWordSymPeakSeries ℤ 2
  have hc0 : coeff 0 W2 = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    exact constantCoeff_paperWordSymPeakSeries ℤ 2
  have hc1 : coeff 1 W2 = 2 := by
    have h := congrArg (coeff 1) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [le_rfl, show ¬ 2 ≤ 1 by omega, show ¬ 3 ≤ 1 by omega,
      show ¬ 1 = 0 by omega, show ¬ 1 = 2 by omega, ↓reduceIte,
      Nat.sub_self, mul_zero, hc0] at h
    linear_combination h
  have hc2 : coeff 2 W2 = 4 := by
    have h := congrArg (coeff 2) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [show 1 ≤ 2 by omega, le_rfl, show ¬ 3 ≤ 2 by omega,
      show ¬ 2 = 0 by omega, ↓reduceIte,
      show 2 - 1 = 1 by rfl, Nat.sub_self, mul_one, hc0, hc1] at h
    linear_combination h
  have hc3 : coeff 3 W2 = 7 + Polynomial.X := by
    have h := congrArg (coeff 3) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [show 1 ≤ 3 by omega, show 2 ≤ 3 by omega, le_rfl,
      show ¬ 3 = 0 by omega, show ¬ 3 = 2 by omega, ↓reduceIte,
      show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, mul_zero, hc0, hc1, hc2] at h
    linear_combination h
  have hc4 : coeff 4 W2 = 12 + 4 * Polynomial.X := by
    have h := congrArg (coeff 4) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [show 1 ≤ 4 by omega, show 2 ≤ 4 by omega, show 3 ≤ 4 by omega,
      show ¬ 4 = 0 by omega, show ¬ 4 = 2 by omega, ↓reduceIte,
      show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      mul_zero, hc1, hc2, hc3] at h
    linear_combination h
  have hc5 : coeff 5 W2 = 21 + 10 * Polynomial.X + Polynomial.X ^ 2 := by
    have h := congrArg (coeff 5) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [show 1 ≤ 5 by omega, show 2 ≤ 5 by omega, show 3 ≤ 5 by omega,
      show ¬ 5 = 0 by omega, show ¬ 5 = 2 by omega, ↓reduceIte,
      show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl,
      mul_zero, hc2, hc3, hc4] at h
    linear_combination h
  exact ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩

/-! ### 2. Counterexample to Theorem 1 at $k = 2, n = 5$ -/

/-- Explicit discrepancy at $k = 2, n = 5$ between `paperSymPeakPartitionSeries` (Theorem 1,
`main.tex`, line 101) and the exact combinatorial series `symPeakPartitionSeries`:
`[X^5] paperSymPeakPartitionSeries ℤ 2 = 7 + 8 q` (`[q^2] = 0`), whereas the exact coefficient has
`[q^2] = 1` (witnessed by canonical form `12121` in $P_{5, 2}$). -/
theorem counterexample_theorem1_k2_n5 :
    coeff 5 (paperSymPeakPartitionSeries ℤ 2) = 7 + 8 * Polynomial.X ∧
      (coeff 5 (symPeakPartitionSeries ℤ 2)).coeff 2 = 1 ∧
      coeff 5 (paperSymPeakPartitionSeries ℤ 2) ≠ coeff 5 (symPeakPartitionSeries ℤ 2) := by
  obtain ⟨hc0, hc1, hc2, hc3, -, -⟩ := coeffs_paperWordSymPeakSeries_two
  have hpaper : coeff 5 (paperSymPeakPartitionSeries ℤ 2) = 7 + 8 * Polynomial.X := by
    rw [paperSymPeakPartitionSeries_succ_of_pos ℤ (le_rfl : 1 ≤ 1),
      paperSymPeakPartitionSeries_one_eq, symPeakPartitionSeries_one]
    set G := X * (X * invOfUnit (1 - (X : (Polynomial ℤ)⟦X⟧)) 1) * (X * qVar ℤ + 1 - X)
    have hrew : X * (X * invOfUnit (1 - X) 1) * paperWordSymPeakSeries ℤ 2 *
        (X * qVar ℤ + 1 - X) = G * paperWordSymPeakSeries ℤ 2 := by
      dsimp [G]
      ring
    rw [hrew, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hG : ∀ m : ℕ, coeff m G =
        if m < 2 then 0 else if m = 2 then 1 else Polynomial.X := fun m ↦ by
      have hG_eq : G = X ^ 2 * invOfUnit (1 - C 1 * X) 1 +
          C (Polynomial.X - 1) * (X ^ 3 * invOfUnit (1 - C 1 * X) 1) := by
        dsimp [G]
        rw [qVar_def, map_one, one_mul, map_sub, map_one]
        ring
      rw [hG_eq, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
      rcases m with _ | _ | _ | m'
      · simp
      · simp
      · simp
      · simp only [Nat.le_add_left, ↓reduceIte, coeff_invOfUnit_one_sub_C_mul_X, one_pow, mul_one,
          show ¬ m' + 3 < 2 by omega, show ¬ m' + 3 = 2 by omega]
        ring
    simp only [sum_range_succ, sum_range_zero, zero_add, hG]
    simp only [show 0 < 2 by omega, show 1 < 2 by omega, show ¬ 2 < 2 by omega,
      show ¬ 3 < 2 by omega, show ¬ 4 < 2 by omega, show ¬ 5 < 2 by omega,
      show ¬ 3 = 2 by omega, show ¬ 4 = 2 by omega, show ¬ 5 = 2 by omega, ↓reduceIte,
      show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl, Nat.sub_self,
      hc0, hc1, hc2, hc3]
    ring
  have hexact : (coeff 5 (symPeakPartitionSeries ℤ 2)).coeff 2 = 1 := by
    rw [symPeakPartitionSeries_eq_mk_rgfFinset, coeff_mk, poly_coeff_sum_X_pow]
    have hcard : #((rgfFinset 5 2).filter fun w ↦ wordSymPeakCount w = 2) = 1 := by decide
    simp [hcard]
  refine ⟨hpaper, hexact, fun heq ↦ ?_⟩
  have hq2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) heq
  rw [hpaper, hexact] at hq2
  have h0 : (7 + 8 * Polynomial.X : Polynomial ℤ).coeff 2 = 0 := by
    simp [Polynomial.coeff_X]
  omega

/-- Refutation of Theorem 1 (`\label{Th1}`, `main.tex`, lines 98–106) on its stated regime
$k \ge 2$, together with a non-vacuity check that $P_{5, 2}$ is nonempty ($|P_{5, 2}| = 15$). -/
theorem not_theorem1_paperSymPeakPartitionSeries_eq :
    #(setPartitionsIcc 5 2) = 15 ∧
      ¬ (∀ k : ℕ, 2 ≤ k → paperSymPeakPartitionSeries ℤ k = symPeakPartitionSeries ℤ k) := by
  refine ⟨by rw [card_setPartitionsIcc]; decide, fun hall ↦ ?_⟩
  exact counterexample_theorem1_k2_n5.2.2 (congrArg (coeff 5) (hall 2 le_rfl))

/-! ### 3. Counterexample to $\widetilde{W}_3(x, q)$ (`n = 5`) and Theorem 2 (`k = 3, n = 6`) -/

private lemma paperWordNonSymPeakSeries_three_rel :
    let u : Polynomial ℤ := Polynomial.X - 1
    (1 - C 3 * X - C (2 * u) * X ^ 2 + C (4 * u) * X ^ 3) * paperWordNonSymPeakSeries ℤ 3 =
      1 - C (2 * u) * X ^ 2 := by
  intro u
  rw [paperWordNonSymPeakSeries_succ, paperWordNonSymPeakSeries_two]
  set U2 := invOfUnit (1 - 2 * (X : (Polynomial ℤ)⟦X⟧)) 1
  have hU2 : (1 - 2 * X) * U2 = 1 := mul_invOfUnit _ 1 (by simp)
  set N := X * (qVar ℤ - 1) + (1 - X * (qVar ℤ - 1)) * U2
  set D := 1 - X * (1 - qVar ℤ) * (1 - 2 * X) - X * U2 * (2 * X + qVar ℤ * (1 - 2 * X))
  have hinvD : D * invOfUnit D 1 = 1 := mul_invOfUnit _ 1 (by simp [D])
  have hC3 : (C 3 : (Polynomial ℤ)⟦X⟧) = 3 := by simp [map_ofNat]
  have hC2u : C (2 * u) = 2 * (qVar ℤ - 1) := by
    simp [u, qVar_def, map_mul, map_sub, map_one, map_ofNat]
  have hC4u : C (4 * u) = 4 * (qVar ℤ - 1) := by
    simp [u, qVar_def, map_mul, map_sub, map_one, map_ofNat]
  have hD : (1 - 2 * X) * D = 1 - C 3 * X - C (2 * u) * X ^ 2 + C (4 * u) * X ^ 3 := by
    rw [hC3, hC2u, hC4u]
    calc (1 - 2 * X) * D
        = (1 - 2 * X) * (1 - X * (1 - qVar ℤ) * (1 - 2 * X)) -
            X * ((1 - 2 * X) * U2) * (2 * X + qVar ℤ * (1 - 2 * X)) := by
          dsimp [D]
          ring
      _ = 1 - 3 * X - 2 * (qVar ℤ - 1) * X ^ 2 + 4 * (qVar ℤ - 1) * X ^ 3 := by
          rw [hU2]
          ring
  have hN : (1 - 2 * X) * N = 1 - C (2 * u) * X ^ 2 := by
    rw [hC2u]
    calc (1 - 2 * X) * N
        = X * (qVar ℤ - 1) * (1 - 2 * X) + (1 - X * (qVar ℤ - 1)) * ((1 - 2 * X) * U2) := by
          dsimp [N]
          ring
      _ = 1 - 2 * (qVar ℤ - 1) * X ^ 2 := by
          rw [hU2]
          ring
  calc (1 - C 3 * X - C (2 * u) * X ^ 2 + C (4 * u) * X ^ 3) * (N * invOfUnit D 1)
      = ((1 - 2 * X) * N) * (D * invOfUnit D 1) := by
        rw [← hD]
        ring
    _ = 1 - C (2 * u) * X ^ 2 := by rw [hinvD, mul_one, hN]

private lemma coeffs_paperWordNonSymPeakSeries_three :
    coeff 0 (paperWordNonSymPeakSeries ℤ 3) = 1 ∧
      coeff 1 (paperWordNonSymPeakSeries ℤ 3) = 3 ∧
      coeff 2 (paperWordNonSymPeakSeries ℤ 3) = 9 ∧
      coeff 3 (paperWordNonSymPeakSeries ℤ 3) = 25 + 2 * Polynomial.X ∧
      coeff 4 (paperWordNonSymPeakSeries ℤ 3) = 69 + 12 * Polynomial.X ∧
      coeff 5 (paperWordNonSymPeakSeries ℤ 3) =
        193 + 46 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  have hrel := paperWordNonSymPeakSeries_three_rel
  dsimp only at hrel
  set WT3 := paperWordNonSymPeakSeries ℤ 3
  have hc0 : coeff 0 WT3 = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    exact constantCoeff_paperWordNonSymPeakSeries ℤ 3
  have hc1 : coeff 1 WT3 = 3 := by
    have h := congrArg (coeff 1) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [le_rfl, show ¬ 2 ≤ 1 by omega, show ¬ 3 ≤ 1 by omega,
      show ¬ 1 = 0 by omega, show ¬ 1 = 2 by omega, ↓reduceIte,
      Nat.sub_self, mul_zero, hc0] at h
    linear_combination h
  have hc2 : coeff 2 WT3 = 9 := by
    have h := congrArg (coeff 2) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [show 1 ≤ 2 by omega, le_rfl, show ¬ 3 ≤ 2 by omega,
      show ¬ 2 = 0 by omega, ↓reduceIte,
      show 2 - 1 = 1 by rfl, Nat.sub_self, mul_one, hc0, hc1] at h
    linear_combination h
  have hc3 : coeff 3 WT3 = 25 + 2 * Polynomial.X := by
    have h := congrArg (coeff 3) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [show 1 ≤ 3 by omega, show 2 ≤ 3 by omega, le_rfl,
      show ¬ 3 = 0 by omega, show ¬ 3 = 2 by omega, ↓reduceIte,
      show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, mul_zero, hc0, hc1, hc2] at h
    linear_combination h
  have hc4 : coeff 4 WT3 = 69 + 12 * Polynomial.X := by
    have h := congrArg (coeff 4) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [show 1 ≤ 4 by omega, show 2 ≤ 4 by omega, show 3 ≤ 4 by omega,
      show ¬ 4 = 0 by omega, show ¬ 4 = 2 by omega, ↓reduceIte,
      show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      mul_zero, hc1, hc2, hc3] at h
    linear_combination h
  have hc5 : coeff 5 WT3 = 193 + 46 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
    have h := congrArg (coeff 5) hrel
    rw [coeff_linear_step, map_sub, coeff_one, coeff_C_mul, coeff_X_sq_ce] at h
    simp only [show 1 ≤ 5 by omega, show 2 ≤ 5 by omega, show 3 ≤ 5 by omega,
      show ¬ 5 = 0 by omega, show ¬ 5 = 2 by omega, ↓reduceIte,
      show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl,
      mul_zero, hc2, hc3, hc4] at h
    linear_combination h
  exact ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩

/-- Explicit discrepancy at $j = 3, n = 5$ between $\widetilde{W}_3(x, q)$
(`paperWordNonSymPeakSeries ℤ 3`, `main.tex`, line 209) and `wordNonSymPeakSeries ℤ 3`:
`[q^2] [X^5] paperWordNonSymPeakSeries ℤ 3 = 4`, whereas exact `[q^2] = 2` (`13231` and `23132`). -/
theorem counterexample_paperWordNonSymPeakSeries_k3_n5 :
    coeff 5 (paperWordNonSymPeakSeries ℤ 3) =
        193 + 46 * Polynomial.X + 4 * Polynomial.X ^ 2 ∧
      (coeff 5 (wordNonSymPeakSeries ℤ 3)).coeff 2 = 2 ∧
      coeff 5 (paperWordNonSymPeakSeries ℤ 3) ≠ coeff 5 (wordNonSymPeakSeries ℤ 3) := by
  have hc5 := coeffs_paperWordNonSymPeakSeries_three.2.2.2.2.2
  have hexact : (coeff 5 (wordNonSymPeakSeries ℤ 3)).coeff 2 = 2 := by
    rw [coeff_wordNonSymPeakSeries, poly_coeff_sum_X_pow]
    have hcard : #(univ.filter fun w : Fin 5 → Fin 3 ↦ wordNonSymPeakCount w = 2) = 2 := by decide
    simp [hcard]
  refine ⟨hc5, hexact, fun heq ↦ ?_⟩
  have hq2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) heq
  rw [hc5, hexact] at hq2
  have h4 : (193 + 46 * Polynomial.X + 4 * Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 = 4 := by
    simp [Polynomial.coeff_X]
  omega

/-- Refutation of universal equality between `paperWordNonSymPeakSeries` and
`wordNonSymPeakSeries`. -/
theorem not_paperWordNonSymPeakSeries_eq_wordNonSymPeakSeries :
    ¬ (∀ k : ℕ, paperWordNonSymPeakSeries ℤ k = wordNonSymPeakSeries ℤ k) :=
  fun hall ↦ counterexample_paperWordNonSymPeakSeries_k3_n5.2.2 (congrArg (coeff 5) (hall 3))

/-- Explicit discrepancy at $k = 3, n = 6$ between `paperNonSymPeakPartitionSeries` (Theorem 2,
`main.tex`, lines 206–207) and the exact combinatorial series `nonSymPeakPartitionSeries`:
`[X^6] paperNonSymPeakPartitionSeries ℤ 3 = 63 + 27 q` (`[q^2] = 0`), whereas the exact series has
`[q^2] = 1` (witnessed by canonical form `123132` in $P_{6, 3}$). -/
theorem counterexample_theorem2_k3_n6 :
    coeff 6 (paperNonSymPeakPartitionSeries ℤ 3) = 63 + 27 * Polynomial.X ∧
      (coeff 6 (nonSymPeakPartitionSeries ℤ 3)).coeff 2 = 1 ∧
      coeff 6 (paperNonSymPeakPartitionSeries ℤ 3) ≠ coeff 6 (nonSymPeakPartitionSeries ℤ 3) := by
  obtain ⟨hc0, hc1, hc2, hc3, -, -⟩ := coeffs_paperWordNonSymPeakSeries_three
  have hpaper : coeff 6 (paperNonSymPeakPartitionSeries ℤ 3) = 63 + 27 * Polynomial.X := by
    rw [paperNonSymPeakPartitionSeries_succ_of_two_le ℤ (le_rfl : 2 ≤ 2),
      paperNonSymPeakPartitionSeries_two_eq]
    have h1 : ((2 - 1 : ℕ) : (Polynomial ℤ)⟦X⟧) = 1 := by simp
    rw [h1, one_mul]
    set H := X * nonSymPeakPartitionSeries ℤ 2 * (X * qVar ℤ + 1 - X)
    have hrew : X * nonSymPeakPartitionSeries ℤ 2 * paperWordNonSymPeakSeries ℤ 3 *
        (X * qVar ℤ + 1 - X) = H * paperWordNonSymPeakSeries ℤ 3 := by
      dsimp [H]
      ring
    rw [hrew, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hNSP2 : ∀ r : ℕ,
        coeff r (nonSymPeakPartitionSeries ℤ 2) = (r.stirlingSecond 2 : Polynomial ℤ) :=
      fun r ↦ by
        rw [nonSymPeakPartitionSeries_def, coeff_mk]
        have h0 : ∀ P ∈ setPartitionsIcc r 2, nonSymPeakCount P = 0 := fun P hP ↦ by
          rw [← wordNonSymPeakCount_canonicalWordOfCard P (mem_setPartitionsIcc.mp hP),
            wordNonSymPeakCount_def, card_eq_zero, filter_eq_empty_iff]
          rintro i _ ⟨hi, hlt1, hlt2, hne⟩
          set w := canonicalWordOfCard P (mem_setPartitionsIcc.mp hP)
          have hv1 : (w ⟨i, by omega⟩).val < (w ⟨i + 1, by omega⟩).val := hlt1
          have hv2 : (w ⟨i + 2, hi⟩).val < (w ⟨i + 1, by omega⟩).val := hlt2
          have hb := (w ⟨i + 1, by omega⟩).isLt
          exact hne (Fin.ext (by omega))
        rw [sum_congr rfl fun P hP ↦ by rw [h0 P hP, pow_zero]]
        simp [card_setPartitionsIcc]
    have hH_exp : H = X * nonSymPeakPartitionSeries ℤ 2 +
        C (Polynomial.X - 1) * (X ^ 2 * nonSymPeakPartitionSeries ℤ 2) := by
      dsimp [H]
      rw [qVar_def, map_sub, map_one]
      ring
    have hH0 : coeff 0 H = 0 := by simp [hH_exp]
    have hH1 : coeff 1 H = 0 := by
      rw [hH_exp, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul', hNSP2]
      simp
    have hH2 : coeff 2 H = 0 := by
      rw [hH_exp, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul', hNSP2, hNSP2]
      simp [show (1 : ℕ).stirlingSecond 2 = 0 by decide]
    have hH3 : coeff 3 H = 1 := by
      rw [hH_exp, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul']
      simp only [show 2 ≤ 3 by omega, ↓reduceIte, show 3 - 2 = 1 by rfl, hNSP2,
        show (2 : ℕ).stirlingSecond 2 = 1 by decide, show (1 : ℕ).stirlingSecond 2 = 0 by decide]
      ring
    have hH4 : coeff 4 H = 2 + Polynomial.X := by
      rw [hH_exp, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul']
      simp only [show 2 ≤ 4 by omega, ↓reduceIte, show 4 - 2 = 2 by rfl, hNSP2,
        show (3 : ℕ).stirlingSecond 2 = 3 by decide, show (2 : ℕ).stirlingSecond 2 = 1 by decide]
      push_cast
      ring
    have hH5 : coeff 5 H = 4 + 3 * Polynomial.X := by
      rw [hH_exp, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul']
      simp only [show 2 ≤ 5 by omega, ↓reduceIte, show 5 - 2 = 3 by rfl, hNSP2,
        show (4 : ℕ).stirlingSecond 2 = 7 by decide, show (3 : ℕ).stirlingSecond 2 = 3 by decide]
      push_cast
      ring
    have hH6 : coeff 6 H = 8 + 7 * Polynomial.X := by
      rw [hH_exp, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul']
      simp only [show 2 ≤ 6 by omega, ↓reduceIte, show 6 - 2 = 4 by rfl, hNSP2,
        show (5 : ℕ).stirlingSecond 2 = 15 by decide, show (4 : ℕ).stirlingSecond 2 = 7 by decide]
      push_cast
      ring
    simp only [sum_range_succ, sum_range_zero, zero_add, hH0, hH1, hH2, hH3, hH4, hH5, hH6,
      show 6 - 3 = 3 by rfl, show 6 - 4 = 2 by rfl, show 6 - 5 = 1 by rfl, Nat.sub_self,
      hc0, hc1, hc2, hc3]
    ring
  have hexact : (coeff 6 (nonSymPeakPartitionSeries ℤ 3)).coeff 2 = 1 := by
    rw [nonSymPeakPartitionSeries_eq_mk_rgfFinset, coeff_mk, poly_coeff_sum_X_pow]
    have hcard : #((rgfFinset 6 3).filter fun w ↦ wordNonSymPeakCount w = 2) =
        #(univ.filter fun u : Fin 5 → Fin 3 ↦
          IsRestrictedGrowth (Fin.cons 0 u) ∧ wordNonSymPeakCount (Fin.cons 0 u) = 2) := by
      refine card_bij (fun w _ ↦ Fin.tail w) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hrgf, hpk⟩ := mem_filter.mp hw
        have hw0 : w 0 = 0 := (mem_rgfFinset.mp hrgf).apply_zero (by omega) (by omega)
        have hcons : Fin.cons 0 (Fin.tail w) = w := by
          rw [← hw0]
          exact Fin.cons_self_tail w
        rw [mem_filter, hcons]
        exact ⟨mem_univ _, mem_rgfFinset.mp hrgf, hpk⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 : w₁ 0 = 0 :=
          (mem_rgfFinset.mp (mem_filter.mp hw₁).1).apply_zero (by omega) (by omega)
        have h2 : w₂ 0 = 0 :=
          (mem_rgfFinset.mp (mem_filter.mp hw₂).1).apply_zero (by omega) (by omega)
        rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h1, h2, heq]
      · intro u hu
        obtain ⟨_, hrgf, hpk⟩ := mem_filter.mp hu
        exact ⟨Fin.cons 0 u, mem_filter.mpr ⟨mem_rgfFinset.mpr hrgf, hpk⟩, funext fun _ ↦ rfl⟩
    have hdec : #(univ.filter fun u : Fin 5 → Fin 3 ↦
        IsRestrictedGrowth (Fin.cons 0 u) ∧ wordNonSymPeakCount (Fin.cons 0 u) = 2) = 1 := by
      decide
    simp [hcard, hdec]
  refine ⟨hpaper, hexact, fun heq ↦ ?_⟩
  have hq2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) heq
  rw [hpaper, hexact] at hq2
  have h0 : (63 + 27 * Polynomial.X : Polynomial ℤ).coeff 2 = 0 := by
    simp [Polynomial.coeff_X]
  omega

/-- Refutation of Theorem 2 (`\label{Th2}`, `main.tex`, lines 203–211) on its stated regime
$k \ge 3$, together with a non-vacuity check that $P_{6, 3}$ is nonempty ($|P_{6, 3}| = 90$). -/
theorem not_theorem2_paperNonSymPeakPartitionSeries_eq :
    #(setPartitionsIcc 6 3) = 90 ∧
      ¬ (∀ k : ℕ, 3 ≤ k → paperNonSymPeakPartitionSeries ℤ k = nonSymPeakPartitionSeries ℤ k) := by
  refine ⟨by rw [card_setPartitionsIcc]; decide, fun hall ↦ ?_⟩
  exact counterexample_theorem2_k3_n6.2.2 (congrArg (coeff 6) (hall 3 le_rfl))

/-! ### 4. Counterexample to $W_3(x, q)$ (`n = 5`) and Lemma 1 signed $k = 0$ boundary -/

private lemma paperWordSymPeakSeries_three_rel :
    let u : Polynomial ℤ := Polynomial.X - 1
    (1 - C 3 * X - C (3 * u) * X ^ 2 + C (6 * u) * X ^ 3 +
        C (u ^ 2) * X ^ 4 - C (2 * u ^ 2) * X ^ 5) * paperWordSymPeakSeries ℤ 3 =
      1 - C (3 * u) * X ^ 2 + C (u ^ 2) * X ^ 4 := by
  intro u
  have hW2 := paperWordSymPeakSeries_two_rel
  set P2 : (Polynomial ℤ)⟦X⟧ :=
    1 - C 2 * X - C (Polynomial.X - 1) * X ^ 2 + C (Polynomial.X - 1) * X ^ 3
  set Q2 : (Polynomial ℤ)⟦X⟧ := 1 - C (Polynomial.X - 1) * X ^ 2
  rw [paperWordSymPeakSeries_succ]
  set W2 := paperWordSymPeakSeries ℤ 2
  set N := X * (qVar ℤ - 1) + (1 - X * (qVar ℤ - 1)) * W2
  set D := 1 - X * (1 - qVar ℤ) * (1 - ((2 : ℕ) : (Polynomial ℤ)⟦X⟧) * X) -
    X * W2 * (X * ((2 : ℕ) : (Polynomial ℤ)⟦X⟧) +
      qVar ℤ * (1 - X * ((2 : ℕ) : (Polynomial ℤ)⟦X⟧)))
  have hinvD : D * invOfUnit D 1 = 1 := mul_invOfUnit _ 1 (by simp [D])
  have hq : qVar ℤ = C (u + 1) := by simp [u, qVar_def]
  have h2 : ((2 : ℕ) : (Polynomial ℤ)⟦X⟧) = C 2 := by simp [map_ofNat]
  have hP2D : P2 * D = 1 - C 3 * X - C (3 * u) * X ^ 2 + C (6 * u) * X ^ 3 +
      C (u ^ 2) * X ^ 4 - C (2 * u ^ 2) * X ^ 5 := by
    calc P2 * D
        = (1 - X * (1 - qVar ℤ) * (1 - ((2 : ℕ) : (Polynomial ℤ)⟦X⟧) * X)) * P2 -
            X * (P2 * W2) * (X * ((2 : ℕ) : (Polynomial ℤ)⟦X⟧) +
              qVar ℤ * (1 - X * ((2 : ℕ) : (Polynomial ℤ)⟦X⟧))) := by
          dsimp [D]
          ring
      _ = 1 - C 3 * X - C (3 * u) * X ^ 2 + C (6 * u) * X ^ 3 +
            C (u ^ 2) * X ^ 4 - C (2 * u ^ 2) * X ^ 5 := by
          rw [hW2, hq, h2]
          dsimp [P2, Q2]
          change (1 - X * (1 - C (u + 1)) * (1 - C 2 * X)) *
              (1 - C 2 * X - C u * X ^ 2 + C u * X ^ 3) -
              X * (1 - C u * X ^ 2) * (X * C 2 + C (u + 1) * (1 - X * C 2)) = _
          simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
          ring
  have hP2N : P2 * N = 1 - C (3 * u) * X ^ 2 + C (u ^ 2) * X ^ 4 := by
    calc P2 * N
        = X * (qVar ℤ - 1) * P2 + (1 - X * (qVar ℤ - 1)) * (P2 * W2) := by
          dsimp [N]
          ring
      _ = 1 - C (3 * u) * X ^ 2 + C (u ^ 2) * X ^ 4 := by
          rw [hW2, hq]
          dsimp [P2, Q2]
          change X * (C (u + 1) - 1) * (1 - C 2 * X - C u * X ^ 2 + C u * X ^ 3) +
              (1 - X * (C (u + 1) - 1)) * (1 - C u * X ^ 2) = _
          simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
          ring
  calc (1 - C 3 * X - C (3 * u) * X ^ 2 + C (6 * u) * X ^ 3 +
          C (u ^ 2) * X ^ 4 - C (2 * u ^ 2) * X ^ 5) * (N * invOfUnit D 1)
      = (P2 * N) * (D * invOfUnit D 1) := by
        rw [← hP2D]
        ring
    _ = 1 - C (3 * u) * X ^ 2 + C (u ^ 2) * X ^ 4 := by
        rw [hinvD, mul_one, hP2N]

/-- Explicit discrepancy at $j = 3, n = 5$ between $W_3(x, q)$ (`paperWordSymPeakSeries ℤ 3`,
`main.tex`, line 103) and `wordSymPeakSeries ℤ 3`: `[q^2] [X^5] paperWordSymPeakSeries ℤ 3 = 8`,
whereas exact `[q^2] = 5` (`12121`, `12131`, `13121`, `13131`, and `23232`). -/
theorem counterexample_paperWordSymPeakSeries_k3_n5 :
    coeff 5 (paperWordSymPeakSeries ℤ 3) =
        170 + 65 * Polynomial.X + 8 * Polynomial.X ^ 2 ∧
      (coeff 5 (wordSymPeakSeries ℤ 3)).coeff 2 = 5 ∧
      coeff 5 (paperWordSymPeakSeries ℤ 3) ≠ coeff 5 (wordSymPeakSeries ℤ 3) := by
  set W3 := paperWordSymPeakSeries ℤ 3
  set u : Polynomial ℤ := Polynomial.X - 1
  have hrel := paperWordSymPeakSeries_three_rel
  have hstep5 : ∀ n : ℕ, coeff n ((1 - C 3 * X - C (3 * u) * X ^ 2 + C (6 * u) * X ^ 3 +
      C (u ^ 2) * X ^ 4 - C (2 * u ^ 2) * X ^ 5) * W3) =
      coeff n W3 -
        (if 1 ≤ n then 3 * coeff (n - 1) W3 else 0) -
        (if 2 ≤ n then (3 * u) * coeff (n - 2) W3 else 0) +
        (if 3 ≤ n then (6 * u) * coeff (n - 3) W3 else 0) +
        (if 4 ≤ n then (u ^ 2) * coeff (n - 4) W3 else 0) -
        (if 5 ≤ n then (2 * u ^ 2) * coeff (n - 5) W3 else 0) := fun n ↦ by
    have hexp : (1 - C 3 * X - C (3 * u) * X ^ 2 + C (6 * u) * X ^ 3 +
        C (u ^ 2) * X ^ 4 - C (2 * u ^ 2) * X ^ 5) * W3 =
        W3 - C 3 * (X ^ 1 * W3) - C (3 * u) * (X ^ 2 * W3) +
          C (6 * u) * (X ^ 3 * W3) + C (u ^ 2) * (X ^ 4 * W3) -
          C (2 * u ^ 2) * (X ^ 5 * W3) := by ring
    rw [hexp, map_sub, map_add, map_add, map_sub, map_sub,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
    simp only [mul_ite, mul_zero]
  have hrhs_coeff : ∀ n : ℕ,
      coeff n ((1 : (Polynomial ℤ)⟦X⟧) - C (3 * u) * X ^ 2 + C (u ^ 2) * X ^ 4) =
      (if n = 0 then 1 else 0) - (if n = 2 then 3 * u else 0) +
        (if n = 4 then u ^ 2 else 0) := fun n ↦ by
    have hXn : ∀ m : ℕ, coeff n (X ^ m : (Polynomial ℤ)⟦X⟧) = if n = m then 1 else 0 := fun m ↦ by
      simp
    rw [map_add, map_sub, coeff_one, coeff_C_mul, coeff_C_mul, hXn, hXn]
    simp only [mul_ite, mul_one, mul_zero]
  have hc0 : coeff 0 W3 = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    exact constantCoeff_paperWordSymPeakSeries ℤ 3
  have hc1 : coeff 1 W3 = 3 := by
    have h := congrArg (coeff 1) hrel
    rw [hstep5, hrhs_coeff] at h
    simp only [le_rfl, show ¬ 2 ≤ 1 by omega, show ¬ 3 ≤ 1 by omega, show ¬ 4 ≤ 1 by omega,
      show ¬ 5 ≤ 1 by omega, show ¬ 1 = 0 by omega, show ¬ 1 = 2 by omega,
      show ¬ 1 = 4 by omega, ↓reduceIte, Nat.sub_self, hc0] at h
    linear_combination h
  have hc2 : coeff 2 W3 = 9 := by
    have h := congrArg (coeff 2) hrel
    rw [hstep5, hrhs_coeff] at h
    simp only [show 1 ≤ 2 by omega, le_rfl, show ¬ 3 ≤ 2 by omega, show ¬ 4 ≤ 2 by omega,
      show ¬ 5 ≤ 2 by omega, show ¬ 2 = 0 by omega,
      show ¬ 2 = 4 by omega, ↓reduceIte, show 2 - 1 = 1 by rfl, Nat.sub_self, hc0, hc1] at h
    dsimp [u] at h
    linear_combination h
  have hc3 : coeff 3 W3 = 24 + 3 * Polynomial.X := by
    have h := congrArg (coeff 3) hrel
    rw [hstep5, hrhs_coeff] at h
    simp only [show 1 ≤ 3 by omega, show 2 ≤ 3 by omega, le_rfl, show ¬ 4 ≤ 3 by omega,
      show ¬ 5 ≤ 3 by omega, show ¬ 3 = 0 by omega, show ¬ 3 = 2 by omega,
      show ¬ 3 = 4 by omega, ↓reduceIte, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl,
      Nat.sub_self, hc0, hc1, hc2] at h
    dsimp [u] at h
    linear_combination h
  have hc4 : coeff 4 W3 = 63 + 18 * Polynomial.X := by
    have h := congrArg (coeff 4) hrel
    rw [hstep5, hrhs_coeff] at h
    simp only [show 1 ≤ 4 by omega, show 2 ≤ 4 by omega, show 3 ≤ 4 by omega, le_rfl,
      show ¬ 5 ≤ 4 by omega, show ¬ 4 = 0 by omega, show ¬ 4 = 2 by omega,
      ↓reduceIte, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
      show 4 - 3 = 1 by rfl, Nat.sub_self, hc0, hc1, hc2, hc3] at h
    dsimp [u] at h
    linear_combination h
  have hc5 : coeff 5 W3 = 170 + 65 * Polynomial.X + 8 * Polynomial.X ^ 2 := by
    have h := congrArg (coeff 5) hrel
    rw [hstep5, hrhs_coeff] at h
    simp only [show 1 ≤ 5 by omega, show 2 ≤ 5 by omega, show 3 ≤ 5 by omega,
      show 4 ≤ 5 by omega, le_rfl, show ¬ 5 = 0 by omega, show ¬ 5 = 2 by omega,
      show ¬ 5 = 4 by omega, ↓reduceIte, show 5 - 1 = 4 by rfl,
      show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl, Nat.sub_self,
      hc0, hc1, hc2, hc3, hc4] at h
    dsimp [u] at h
    linear_combination h
  have hexact : (coeff 5 (wordSymPeakSeries ℤ 3)).coeff 2 = 5 := by
    rw [coeff_wordSymPeakSeries, poly_coeff_sum_X_pow]
    have hcard : #(univ.filter fun w : Fin 5 → Fin 3 ↦ wordSymPeakCount w = 2) = 5 := by decide
    simp [hcard]
  refine ⟨hc5, hexact, fun heq ↦ ?_⟩
  have hq2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) heq
  rw [hc5, hexact] at hq2
  have h8 : (170 + 65 * Polynomial.X + 8 * Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 = 8 := by
    simp [Polynomial.coeff_X]
  omega

/-- Refutation of universal equality between `paperWordSymPeakSeries` and `wordSymPeakSeries`. -/
theorem not_paperWordSymPeakSeries_eq_wordSymPeakSeries :
    ¬ (∀ k : ℕ, paperWordSymPeakSeries ℤ k = wordSymPeakSeries ℤ k) :=
  fun hall ↦ counterexample_paperWordSymPeakSeries_k3_n5.2.2 (congrArg (coeff 5) (hall 3))

end Papers.arxiv_2401_01687
