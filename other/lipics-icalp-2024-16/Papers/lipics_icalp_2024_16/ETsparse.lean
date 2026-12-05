module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.ETsparseBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of `ETsparse` (Theorem 2, Part 1): Algebraic Core

This module formalizes the forward completeness, input sparsity bounds, and reverse trichotomy
for the any-field non-homogeneous gadget polynomial `etSparsePolyAnyField`:

* `etForwardMatrix`, `linearSubst_etForwardMatrix_var`, and `etSparsePolyAnyField_forward`
  (Proposition 29).
* `etSparsePolyAnyField_sparsity_bounds` (Observation 28).
* `etSparsePolyAnyField_reverse_trichotomy` (Lemmas 30–32, Proposition 33, and the
  parameterized lower-bound trichotomy reused by `GapETsparse`).

The polynomial-time sparse compiler and Theorem 2 (Part 1) live in `ETsparseCompiler`.
-/

public section

namespace Papers.lipics_icalp_2024_16

open MvPolynomial

/-! ### Forward and Reverse Directions for `etSparsePolyAnyField` -/

section AnyFieldReduction

variable (F : Type*) [Field F]

private theorem mvCoeff_add' {σ : Type*} (p q : MvPolynomial σ F) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m

/-- Upper bound on the total degree of all terms of `etSparsePolyAnyField` except `x₀^{dTop}`. -/
theorem etSparsePolyAnyField_rest_totalDegree_le (ψ : Normalized3CNF)
    (p : ETSparseParams) (hd2 : p.d2 ≤ p.d1) (hd3 : p.d3 ≤ p.d1)
    (hm : 1 ≤ ψ.clauses.length) :
    (etSparsePolyAnyField F ψ p - X (etVarX0 ψ.numVars) ^ p.dTop).totalDegree ≤
      etRestMaxDeg ψ p := by
  have heq : etSparsePolyAnyField F ψ p - X (etVarX0 ψ.numVars) ^ p.dTop =
      (∑ i : Fin ψ.numVars,
        (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i)) +
      ∑ k ∈ Finset.range ψ.clauses.length,
        etClausePoly F ψ.numVars p k
          (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩) := by
    rw [etSparsePolyAnyField_spec]; ring
  rw [heq]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    have hq1 : (etQ1 F ψ.numVars p i).totalDegree ≤ etRestMaxDeg ψ p := by
      rw [etQ1_spec]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (X (etVarX0 ψ.numVars) ^ ((3 * i.1 + 2) * p.d1) : MvPolynomial _ F).totalDegree ≤
          (3 * i.1 + 2) * p.d1 :=
        (totalDegree_pow _ _).trans (by simp)
      have h2 : (X (etVarX i) ^ p.d2 : MvPolynomial _ F).totalDegree ≤ p.d2 :=
        (totalDegree_pow _ _).trans (by simp)
      have hi : 3 * i.1 + 2 ≤ 3 * ψ.numVars := by omega
      have hmul : (3 * i.1 + 2) * p.d1 ≤ (3 * ψ.numVars) * p.d1 := Nat.mul_le_mul_right _ hi
      rw [etRestMaxDeg_spec]
      have hmn : (3 * ψ.numVars) * p.d1 + p.d1 ≤
          (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 := by nlinarith
      omega
    have hq2 : (etQ2 F ψ.numVars p i).totalDegree ≤ etRestMaxDeg ψ p := by
      rw [etQ2_spec]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (X (etVarX0 ψ.numVars) ^ ((3 * i.1 + 3) * p.d1) : MvPolynomial _ F).totalDegree ≤
          (3 * i.1 + 3) * p.d1 :=
        (totalDegree_pow _ _).trans (by simp)
      have h2 : (X (etVarY i) ^ p.d3 : MvPolynomial _ F).totalDegree ≤ p.d3 :=
        (totalDegree_pow _ _).trans (by simp)
      have hi : 3 * i.1 + 3 ≤ 3 * ψ.numVars := by omega
      have hmul : (3 * i.1 + 3) * p.d1 ≤ (3 * ψ.numVars) * p.d1 := Nat.mul_le_mul_right _ hi
      rw [etRestMaxDeg_spec]
      have hmn : (3 * ψ.numVars) * p.d1 + p.d1 ≤
          (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 := by nlinarith
      omega
    have hq3 : (etQ3 F ψ.numVars p i).totalDegree ≤ etRestMaxDeg ψ p := by
      rw [etQ3_spec]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (X (etVarX0 ψ.numVars) ^ ((3 * i.1 + 4) * p.d1) : MvPolynomial _ F).totalDegree ≤
          (3 * i.1 + 4) * p.d1 :=
        (totalDegree_pow _ _).trans (by simp)
      have hsum : (X (etVarY i) + X (etVarX i) : MvPolynomial _ F).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
      have h2 : ((X (etVarY i) + X (etVarX i) : MvPolynomial _ F) ^ p.d3).totalDegree ≤ p.d3 :=
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ hsum)
      have hi : 3 * i.1 + 4 ≤ 3 * ψ.numVars + 1 := by omega
      have hmul : (3 * i.1 + 4) * p.d1 ≤ (3 * ψ.numVars + 1) * p.d1 :=
        Nat.mul_le_mul_right _ hi
      rw [etRestMaxDeg_spec]
      have hmn : (3 * ψ.numVars + 1) * p.d1 + p.d1 ≤
          (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 := by nlinarith
      omega
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hq1 hq2)) hq3)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    rw [etClausePoly_spec]
    split_ifs with hn0
    · simp
    · refine (totalDegree_mul _ _).trans ?_
      have hx0 : (X (etVarX0 ψ.numVars) ^ ((3 * ψ.numVars + k + 2) * p.d1) :
          MvPolynomial _ F).totalDegree ≤ (3 * ψ.numVars + k + 2) * p.d1 :=
        (totalDegree_pow _ _).trans (by simp)
      have hlin : ∀ (a b : Fin (2 * ψ.numVars + 1)) (c : F),
          ((X a + C c * X b : MvPolynomial _ F) ^ p.d4).totalDegree ≤ p.d4 := by
        intro a b c
        refine (totalDegree_pow _ _).trans ?_
        have h1 : (X a + C c * X b : MvPolynomial _ F).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _)
            ((totalDegree_mul _ _).trans (by simp)))
        simpa using Nat.mul_le_mul_left _ h1
      exact (Nat.add_le_add hx0 ((totalDegree_mul _ _).trans
        (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add (hlin _ _ _) (hlin _ _ _)))
          (hlin _ _ _)))).trans (by
        have hk' : 3 * ψ.numVars + k + 2 ≤ 3 * ψ.numVars + ψ.clauses.length + 1 := by omega
        have hmx : (3 * ψ.numVars + k + 2) * p.d1 ≤
            (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 := Nat.mul_le_mul_right _ hk'
        change (3 * ψ.numVars + k + 2) * p.d1 + (p.d4 + p.d4 + p.d4) ≤
          (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d4
        omega)

/-- Invertible linear map `A_u` of Proposition 29 adapted for any field:
`x₀ ↦ x₀`, `xᵢ ↦ xᵢ`, `yᵢ ↦ yᵢ - uᵢ xᵢ`. -/
noncomputable def etForwardMatrix (n : ℕ) (u : ℕ → Bool) :
    Matrix.GeneralLinearGroup (Fin (2 * n + 1)) F :=
  let M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F :=
    fun r c ↦ if r = c then 1
      else if 1 + n ≤ r.1 ∧ r.1 - n = c.1 ∧ c.1 < 1 + n ∧ u (c.1 - 1) then -1 else 0
  let Minv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F :=
    fun r c ↦ if r = c then 1
      else if 1 + n ≤ r.1 ∧ r.1 - n = c.1 ∧ c.1 < 1 + n ∧ u (c.1 - 1) then 1 else 0
  have hmul1 : M * Minv = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single r]
      · simp [M, Minv]
      · intro k _ hkr
        dsimp only [M, Minv]
        by_cases hk1 : k.1 < 1 + n
        · have hkr' : k ≠ r := hkr
          have hMinv : (if k = r then (1 : F) else if 1 + n ≤ k.1 ∧ k.1 - n = r.1 ∧
              r.1 < 1 + n ∧ u (r.1 - 1) then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr'),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hMinv, mul_zero]
        · have hrk : r ≠ k := hkr.symm
          have hM : (if r = k then (1 : F) else if 1 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 1 + n ∧ u (k.1 - 1) then -1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hM, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc)]
      by_cases hc : 1 + n ≤ r.1 ∧ r.1 - n = c.1 ∧ c.1 < 1 + n ∧ u (c.1 - 1) = true
      · have hne : c ≠ r := Ne.symm hrc
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)]
        have h1 : M r r * Minv r c = 1 := by dsimp only [M, Minv]; simp [hrc, hc]
        have h2 : M r c * Minv c c = -1 := by dsimp only [M, Minv]; simp [hrc, hc]
        have hrest : ∑ k ∈ (Finset.univ.erase r).erase c, M r k * Minv k c = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
          have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp only [M, Minv]
          have hMrk : (if r = k then (1 : F) else if 1 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 1 + n ∧ u (k.1 - 1) then -1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr.symm), ite_eq_right_iff]
            rintro ⟨_, h2', _, _⟩
            exact False.elim (hkc (Fin.ext (by omega)))
          rw [hMrk, zero_mul]
        rw [h1, h2, hrest]; ring
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [M, Minv]
        by_cases hrk : r = k
        · subst hrk
          have hMinv : (if r = c then (1 : F) else if 1 + n ≤ r.1 ∧ r.1 - n = c.1 ∧
              c.1 < 1 + n ∧ u (c.1 - 1) then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
          rw [hMinv, mul_zero]
        · have hMrk : (if r = k then (1 : F) else if 1 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 1 + n ∧ u (k.1 - 1) then -1 else 0) = 0 ∨
            (if k = c then (1 : F) else if 1 + n ≤ k.1 ∧ k.1 - n = c.1 ∧
              c.1 < 1 + n ∧ u (c.1 - 1) then 1 else 0) = 0 := by
            by_cases hkc : k = c
            · subst hkc
              left
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
            · by_cases hk1 : k.1 < 1 + n
              · right
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkc),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
              · left
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rcases hMrk with h0 | h0 <;> simp [h0]
  have hmul2 : Minv * M = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single r]
      · simp [M, Minv]
      · intro k _ hkr
        dsimp only [M, Minv]
        by_cases hk1 : k.1 < 1 + n
        · have hM : (if k = r then (1 : F) else if 1 + n ≤ k.1 ∧ k.1 - n = r.1 ∧
              r.1 < 1 + n ∧ u (r.1 - 1) then -1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hM, mul_zero]
        · have hMinv : (if r = k then (1 : F) else if 1 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 1 + n ∧ u (k.1 - 1) then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr.symm),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hMinv, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc)]
      by_cases hc : 1 + n ≤ r.1 ∧ r.1 - n = c.1 ∧ c.1 < 1 + n ∧ u (c.1 - 1) = true
      · have hne : c ≠ r := Ne.symm hrc
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)]
        have h1 : Minv r r * M r c = -1 := by dsimp only [M, Minv]; simp [hrc, hc]
        have h2 : Minv r c * M c c = 1 := by dsimp only [M, Minv]; simp [hrc, hc]
        have hrest : ∑ k ∈ (Finset.univ.erase r).erase c, Minv r k * M k c = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
          have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp only [M, Minv]
          have hMinvrk : (if r = k then (1 : F) else if 1 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 1 + n ∧ u (k.1 - 1) then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr.symm), ite_eq_right_iff]
            rintro ⟨_, h2', _, _⟩
            exact False.elim (hkc (Fin.ext (by omega)))
          rw [hMinvrk, zero_mul]
        rw [h1, h2, hrest]; ring
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [M, Minv]
        by_cases hrk : r = k
        · subst hrk
          have hM : (if r = c then (1 : F) else if 1 + n ≤ r.1 ∧ r.1 - n = c.1 ∧
              c.1 < 1 + n ∧ u (c.1 - 1) then -1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
          rw [hM, mul_zero]
        · have hdisj : (if r = k then (1 : F) else if 1 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 1 + n ∧ u (k.1 - 1) then 1 else 0) = 0 ∨
            (if k = c then (1 : F) else if 1 + n ≤ k.1 ∧ k.1 - n = c.1 ∧
              c.1 < 1 + n ∧ u (c.1 - 1) then -1 else 0) = 0 := by
            by_cases hkc : k = c
            · subst hkc
              left
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
            · by_cases hk1 : k.1 < 1 + n
              · right
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkc),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
              · left
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rcases hdisj with h0 | h0 <;> simp [h0]
  ⟨M, Minv, hmul1, hmul2⟩

/-- Action of `etForwardMatrix F n u` on `etVarX0`, `etVarX`, and `etVarY`. -/
theorem linearSubst_etForwardMatrix_var (n : ℕ) (u : ℕ → Bool) :
    linearSubst (etForwardMatrix F n u).1 (X (etVarX0 n)) = X (etVarX0 n) ∧
    (∀ i : Fin n, linearSubst (etForwardMatrix F n u).1 (X (etVarX i)) = X (etVarX i)) ∧
    (∀ i : Fin n, linearSubst (etForwardMatrix F n u).1 (X (etVarY i)) =
      X (etVarY i) - (if u i.1 then 1 else 0) * X (etVarX i)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [linearSubst, aeval_X, etForwardMatrix, etVarX0_spec]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have h0 : ¬ ((⟨0, by omega⟩ : Fin (2 * n + 1)) = j) := hj.symm
      have hnot : ¬ (1 + n ≤ 0 ∧ (0 : ℕ) - n = j.1 ∧ j.1 < 1 + n ∧ u (j.1 - 1) = true) := by
        omega
      simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i
    simp only [linearSubst, aeval_X, etForwardMatrix, etVarX_spec]
    rw [Finset.sum_eq_single ⟨1 + i.1, by omega⟩]
    · simp
    · intro j _ hj
      have h0 : ¬ ((⟨1 + i.1, by omega⟩ : Fin (2 * n + 1)) = j) := hj.symm
      have hnot : ¬ (1 + n ≤ 1 + i.1 ∧ (1 + i.1) - n = j.1 ∧ j.1 < 1 + n ∧
          u (j.1 - 1) = true) := by omega
      simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i
    simp only [linearSubst, aeval_X, etForwardMatrix, etVarY_spec, etVarX_spec]
    by_cases hui : u i.1
    · simp only [hui, ↓reduceIte, one_mul, sub_eq_add_neg]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨1 + n + i.1, by omega⟩ :
          Fin (2 * n + 1)))]
      have hne : (⟨1 + i.1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨1 + n + i.1, by omega⟩ := by
        simp only [Fin.ext_iff, ne_eq]; omega
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (⟨1 + i.1, by omega⟩ : Fin (2 * n + 1))⟩)]
      have hself : (if (⟨1 + n + i.1, by omega⟩ : Fin (2 * n + 1)) = ⟨1 + n + i.1, by omega⟩
          then (1 : F) else if 1 + n ≤ 1 + n + i.1 ∧ 1 + n + i.1 - n = 1 + n + i.1 ∧
            1 + n + i.1 < 1 + n ∧ u (1 + n + i.1 - 1) then -1 else 0) = 1 := by
        rw [ite_eq_left_iff]; intro h; exact absurd rfl h
      have hxi : (if (⟨1 + n + i.1, by omega⟩ : Fin (2 * n + 1)) = ⟨1 + i.1, by omega⟩
          then (1 : F) else if 1 + n ≤ 1 + n + i.1 ∧ 1 + n + i.1 - n = 1 + i.1 ∧
            1 + i.1 < 1 + n ∧ u (1 + i.1 - 1) then -1 else 0) = -1 := by
        have hcond : 1 + n ≤ 1 + n + i.1 ∧ 1 + n + i.1 - n = 1 + i.1 ∧
            1 + i.1 < 1 + n ∧ u (1 + i.1 - 1) = true :=
          ⟨by omega, by omega, by omega, by simpa using hui⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm),
          ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      have hrest : ∑ j ∈ (Finset.univ.erase ⟨1 + n + i.1, by omega⟩).erase
            ⟨1 + i.1, by omega⟩,
          C (if (⟨1 + n + i.1, by omega⟩ : Fin (2 * n + 1)) = j then (1 : F)
            else if 1 + n ≤ 1 + n + i.1 ∧ 1 + n + i.1 - n = j.1 ∧ j.1 < 1 + n ∧
              u (j.1 - 1) then -1 else 0) * X j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ ⟨1 + i.1, by omega⟩ := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ ⟨1 + n + i.1, by omega⟩ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have h0 : ¬ ((⟨1 + n + i.1, by omega⟩ : Fin (2 * n + 1)) = j) := hj2.symm
        have hnot : ¬ (1 + n ≤ 1 + n + i.1 ∧ 1 + n + i.1 - n = j.1 ∧ j.1 < 1 + n ∧
            u (j.1 - 1) = true) := by
          rintro ⟨_, h1, _, _⟩
          rw [show 1 + n + i.1 - n = 1 + i.1 by omega] at h1
          exact hj1 (Fin.ext h1.symm)
        simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
      rw [hself, hxi, hrest, map_one, one_mul, map_neg, map_one, neg_one_mul, add_zero]
    · simp only [hui, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]
      rw [Finset.sum_eq_single ⟨1 + n + i.1, by omega⟩]
      · simp
      · intro j _ hj
        have h0 : ¬ ((⟨1 + n + i.1, by omega⟩ : Fin (2 * n + 1)) = j) := hj.symm
        have hnot : ¬ (1 + n ≤ 1 + n + i.1 ∧ 1 + n + i.1 - n = j.1 ∧ j.1 < 1 + n ∧
            u (j.1 - 1) = true) := by
          rintro ⟨_, h1, _, h4⟩
          have hjx : j.1 - 1 = i.1 := by omega
          rw [hjx] at h4; exact hui h4
        simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Proposition 29 (Any-field forward completeness): if `ψ` is well-formed and satisfied by `u`,
then `affineSubst (etForwardMatrix F ψ.numVars u).1 0 (etSparsePolyAnyField F ψ p)` has sparsity
at most `etTargetSparsity ψ p`. -/
theorem etSparsePolyAnyField_forward {ψ : Normalized3CNF} {p : ETSparseParams}
    (hwf : ψ.WellFormed 3) {u : ℕ → Bool} (hsat : ψ.eval u = true) :
    sparsity (affineSubst (etForwardMatrix F ψ.numVars u).1 0 (etSparsePolyAnyField F ψ p)) ≤
      etTargetSparsity ψ p := by
  classical
  let A := etForwardMatrix F ψ.numVars u
  rw [affineSubst_zero]
  obtain ⟨hAx0, hAx, hAy⟩ := linearSubst_etForwardMatrix_var F ψ.numVars u
  change linearSubst A.1 (X (etVarX0 ψ.numVars)) = X (etVarX0 ψ.numVars) at hAx0
  change ∀ i : Fin ψ.numVars, linearSubst A.1 (X (etVarX i)) = X (etVarX i) at hAx
  change ∀ i : Fin ψ.numVars, linearSubst A.1 (X (etVarY i)) =
    X (etVarY i) - (if u i.1 then 1 else 0) * X (etVarX i) at hAy
  have hterm_top : linearSubst A.1 (X (etVarX0 ψ.numVars) ^ p.dTop) =
      X (etVarX0 ψ.numVars) ^ p.dTop := by rw [map_pow, hAx0]
  have hQ1 : ∀ i : Fin ψ.numVars,
      linearSubst A.1 (etQ1 F ψ.numVars p i) =
        X (etVarX0 ψ.numVars) ^ ((3 * i.1 + 2) * p.d1) * X (etVarX i) ^ p.d2 := by
    intro i; simp only [etQ1_spec, map_mul, map_pow, hAx0, hAx i]
  have hQ2 : ∀ i : Fin ψ.numVars,
      linearSubst A.1 (etQ2 F ψ.numVars p i) =
        X (etVarX0 ψ.numVars) ^ ((3 * i.1 + 3) * p.d1) *
          (X (etVarY i) - (if u i.1 then 1 else 0) * X (etVarX i)) ^ p.d3 := by
    intro i; simp only [etQ2_spec, map_mul, map_pow, hAx0, hAy i]
  have hQ3 : ∀ i : Fin ψ.numVars,
      linearSubst A.1 (etQ3 F ψ.numVars p i) =
        X (etVarX0 ψ.numVars) ^ ((3 * i.1 + 4) * p.d1) *
          (X (etVarY i) + (1 - if u i.1 then 1 else 0) * X (etVarX i)) ^ p.d3 := by
    intro i
    simp only [etQ3_spec, map_mul, map_pow, map_add, hAx0, hAx i, hAy i]
    congr 2; ring
  have hQ_sp : ∀ i : Fin ψ.numVars,
      sparsity (linearSubst A.1 (etQ1 F ψ.numVars p i)) ≤ 1 ∧
      sparsity (linearSubst A.1 (etQ2 F ψ.numVars p i) + linearSubst A.1 (etQ3 F ψ.numVars p i)) ≤
        p.d3 + 2 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [hQ1 i, sparsity_X_pow_mul]
      exact sparsity_X_pow_le _ _
    · refine (sparsity_add_le _ _).trans ?_
      rw [hQ2 i, hQ3 i, sparsity_X_pow_mul, sparsity_X_pow_mul]
      by_cases hui : u i.1
      · simp only [hui, ↓reduceIte, one_mul, sub_self, zero_mul, add_zero]
        have h2 : sparsity ((X (etVarY i) - X (etVarX i) : MvPolynomial _ F) ^ p.d3) ≤
            p.d3 + 1 := by
          simpa [C_1, C_neg, sub_eq_add_neg] using
            sparsity_two_var_pow_le (F := F) (1 : F) (-1 : F)
              (v₁ := etVarY i) (v₂ := etVarX i) (d := p.d3)
        have h3 := sparsity_X_pow_le (R := F) (etVarY i) p.d3
        omega
      · simp only [hui, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero, one_mul]
        have h2 := sparsity_X_pow_le (R := F) (etVarY i) p.d3
        have h3 : sparsity ((X (etVarY i) + X (etVarX i) : MvPolynomial _ F) ^ p.d3) ≤
            p.d3 + 1 := by
          simpa [C_1] using sparsity_two_var_pow_le (F := F) (1 : F) (1 : F)
            (v₁ := etVarY i) (v₂ := etVarX i) (d := p.d3)
        omega
  have hR_sp : ∀ k ∈ Finset.range ψ.clauses.length,
      sparsity (linearSubst A.1 (etClausePoly F ψ.numVars p k
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩))) ≤ (p.d4 + 1) ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
    have hc_mem : c ∈ ψ.clauses := by
      dsimp only [c]
      rw [list_getD_eq_getElem _ _ _ hk]
      exact List.getElem_mem hk
    have hn3 : 3 ≤ ψ.numVars := hwf.2.1
    have hn0 : ψ.numVars ≠ 0 := by omega
    have hc_wf := hwf.2.2.2.1 c hc_mem
    let j1 : Fin ψ.numVars := ⟨min c.l1.1 (ψ.numVars - 1), by omega⟩
    let j2 : Fin ψ.numVars := ⟨min c.l2.1 (ψ.numVars - 1), by omega⟩
    let j3 : Fin ψ.numVars := ⟨min c.l3.1 (ψ.numVars - 1), by omega⟩
    have hj1 : j1.1 = c.l1.1 := Nat.min_eq_left (by omega)
    have hj2 : j2.1 = c.l2.1 := Nat.min_eq_left (by omega)
    have hj3 : j3.1 = c.l3.1 := Nat.min_eq_left (by omega)
    have hsat_k : c.eval u = true := by
      rw [Normalized3CNF.eval_spec, List.all_eq_true] at hsat
      exact hsat c hc_mem
    have hfac_rw : ∀ (j : Fin ψ.numVars) (pol : Bool),
        linearSubst A.1 ((X (etVarY j) + C (literalCoeff F pol) * X (etVarX j)) ^ p.d4) =
          (X (etVarY j) + C (literalCoeff F pol - if u j.1 then 1 else 0) * X (etVarX j)) ^
            p.d4 := by
      intro j pol
      rw [map_pow, map_add, map_mul, algHom_C, algebraMap_eq, hAx j, hAy j, map_sub]
      by_cases hu : u j.1
      · simp only [hu, ↓reduceIte, map_one, one_mul]; ring
      · simp only [hu, Bool.false_eq_true, ↓reduceIte, zero_mul, map_zero, sub_zero]
    have hfac_sp : ∀ (j : Fin ψ.numVars) (pol : Bool),
        sparsity ((X (etVarY j) + C (literalCoeff F pol - if u j.1 then 1 else 0) *
          X (etVarX j)) ^ p.d4) ≤ p.d4 + 1 := by
      intro j pol
      simpa [C_1] using sparsity_two_var_pow_le (F := F) (1 : F)
        (literalCoeff F pol - if u j.1 then 1 else 0) (v₁ := etVarY j) (v₂ := etVarX j)
        (d := p.d4)
    have hfac_zero : ∀ (j : Fin ψ.numVars) (pol : Bool), u j.1 = pol →
        sparsity ((X (etVarY j) + C (literalCoeff F pol - if u j.1 then 1 else 0) *
          X (etVarX j)) ^ p.d4) ≤ 1 := by
      intro j pol heq
      have h0 : literalCoeff F pol - (if u j.1 then (1 : F) else 0) = 0 := by
        rw [heq]; cases pol <;> simp [literalCoeff_spec]
      rw [h0, map_zero, zero_mul, add_zero]
      exact sparsity_X_pow_le _ _
    rw [etClausePoly_spec]
    split_ifs with hzero
    · exfalso; exact hn0 hzero
    · rw [map_mul, map_pow, hAx0, sparsity_X_pow_mul, map_mul, map_mul, hfac_rw, hfac_rw, hfac_rw]
      simp only [Clause3.eval_spec, Bool.or_eq_true, beq_iff_eq] at hsat_k
      rcases hsat_k with (h1 | h2) | h3
      · have hs1 := hfac_zero j1 c.l1.2 (by rw [hj1]; exact h1)
        have hs2 := hfac_sp j2 c.l2.2
        have hs3 := hfac_sp j3 c.l3.2
        calc sparsity (_ * _ * _)
            ≤ (sparsity _ * sparsity _) * sparsity _ :=
              (sparsity_mul_le _ _).trans (Nat.mul_le_mul_right _ (sparsity_mul_le _ _))
          _ ≤ (1 * (p.d4 + 1)) * (p.d4 + 1) := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
          _ = (p.d4 + 1) ^ 2 := by ring
      · have hs1 := hfac_sp j1 c.l1.2
        have hs2 := hfac_zero j2 c.l2.2 (by rw [hj2]; exact h2)
        have hs3 := hfac_sp j3 c.l3.2
        calc sparsity (_ * _ * _)
            ≤ (sparsity _ * sparsity _) * sparsity _ :=
              (sparsity_mul_le _ _).trans (Nat.mul_le_mul_right _ (sparsity_mul_le _ _))
          _ ≤ ((p.d4 + 1) * 1) * (p.d4 + 1) := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
          _ = (p.d4 + 1) ^ 2 := by ring
      · have hs1 := hfac_sp j1 c.l1.2
        have hs2 := hfac_sp j2 c.l2.2
        have hs3 := hfac_zero j3 c.l3.2 (by rw [hj3]; exact h3)
        calc sparsity (_ * _ * _)
            ≤ (sparsity _ * sparsity _) * sparsity _ :=
              (sparsity_mul_le _ _).trans (Nat.mul_le_mul_right _ (sparsity_mul_le _ _))
          _ ≤ ((p.d4 + 1) * (p.d4 + 1)) * 1 := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
          _ = (p.d4 + 1) ^ 2 := by ring
  rw [etSparsePolyAnyField_spec]
  rw [map_add, map_add, hterm_top, map_sum, map_sum]
  have htop_sp : sparsity (X (etVarX0 ψ.numVars) ^ p.dTop : MvPolynomial _ F) ≤ 1 :=
    sparsity_X_pow_le _ _
  have hsum_q : sparsity (∑ i : Fin ψ.numVars,
      linearSubst A.1 (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i)) ≤
      ψ.numVars * (p.d3 + 3) := by
    refine (sparsity_sum_le _ _).trans ?_
    calc ∑ i : Fin ψ.numVars,
          sparsity (linearSubst A.1
            (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i))
        ≤ ∑ _i : Fin ψ.numVars, (p.d3 + 3) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_add, map_add, add_assoc]
          refine (sparsity_add_le _ _).trans ?_
          have := (hQ_sp i).1
          have := (hQ_sp i).2
          omega
      _ = ψ.numVars * (p.d3 + 3) := by simp [Finset.sum_const, smul_eq_mul]
  have hsum_r : sparsity (∑ k ∈ Finset.range ψ.clauses.length,
      linearSubst A.1 (etClausePoly F ψ.numVars p k
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩))) ≤
      ψ.clauses.length * (p.d4 + 1) ^ 2 := by
    refine (sparsity_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range ψ.clauses.length, _
        ≤ ∑ _k ∈ Finset.range ψ.clauses.length, (p.d4 + 1) ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ hR_sp k hk
      _ = ψ.clauses.length * (p.d4 + 1) ^ 2 := by simp [Finset.sum_const, smul_eq_mul]
  exact ((sparsity_add_le _ _).trans (Nat.add_le_add_right (sparsity_add_le _ _) _)).trans
    (Nat.add_le_add (Nat.add_le_add htop_sp hsum_q) hsum_r)

/-- Observation 28 (Any-field input sparsity bounds): `2 ≤ 𝒮(f) ≤ 1 + n(d₃ + 3) + m(d₄ + 1)³`
when `1 ≤ n, 1 ≤ m`, `d₂ + 1 ≤ d₁`, `d₃ + 1 ≤ d₁`, `3 d₄ + 1 ≤ d₁`, and
`etRestMaxDeg ψ p + 1 ≤ dTop`. -/
theorem etSparsePolyAnyField_sparsity_bounds {ψ : Normalized3CNF} {p : ETSparseParams}
    (hwf : ψ.WellFormed 3) (hd2 : p.d2 + 1 ≤ p.d1) (hd3 : p.d3 + 1 ≤ p.d1)
    (_hd4 : 3 * p.d4 + 1 ≤ p.d1) (hTop : etRestMaxDeg ψ p + 1 ≤ p.dTop) :
    2 ≤ sparsity (etSparsePolyAnyField F ψ p) ∧
      sparsity (etSparsePolyAnyField F ψ p) ≤
        1 + ψ.numVars * (p.d3 + 3) + ψ.clauses.length * (p.d4 + 1) ^ 3 := by
  classical
  have hn : 3 ≤ ψ.numVars := hwf.2.1
  have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
  have hrest := etSparsePolyAnyField_rest_totalDegree_le F ψ p (by omega) (by omega) hm
  constructor
  · let m₀ : Fin (2 * ψ.numVars + 1) →₀ ℕ := Finsupp.single (etVarX0 ψ.numVars) p.dTop
    let i0 : Fin ψ.numVars := ⟨0, by omega⟩
    let m₁ : Fin (2 * ψ.numVars + 1) →₀ ℕ :=
      Finsupp.single (etVarX0 ψ.numVars) (2 * p.d1) + Finsupp.single (etVarX i0) p.d2
    have hne01 : m₀ ≠ m₁ := by
      intro h
      have hx := Finsupp.ext_iff.mp h (etVarX0 ψ.numVars)
      simp only [m₀, m₁, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hx
      have hne0 : etVarX i0 ≠ etVarX0 ψ.numVars := (etVarX0_ne_etVarX i0).symm
      simp only [hne0, ↓reduceIte, add_zero] at hx
      rw [etRestMaxDeg_spec] at hTop
      nlinarith
    have hm₀_mem : m₀ ∈ (etSparsePolyAnyField F ψ p).support := by
      rw [mem_support_iff]
      have hsep : (etSparsePolyAnyField F ψ p - X (etVarX0 ψ.numVars) ^ p.dTop).coeff m₀ = 0 := by
        by_contra hne
        have hdeg := (le_totalDegree (mem_support_iff.mpr hne)).trans hrest
        change (m₀.sum fun _ e ↦ e) ≤ etRestMaxDeg ψ p at hdeg
        have hdm0 : m₀.sum (fun _ e ↦ e) = p.dTop := by simp [m₀]
        omega
      have htop_c : (X (etVarX0 ψ.numVars) ^ p.dTop : MvPolynomial _ F).coeff m₀ = 1 := by
        rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left_iff]
        intro hne; exact absurd rfl hne
      have heq : (etSparsePolyAnyField F ψ p).coeff m₀ =
          (X (etVarX0 ψ.numVars) ^ p.dTop : MvPolynomial _ F).coeff m₀ +
            (etSparsePolyAnyField F ψ p - X (etVarX0 ψ.numVars) ^ p.dTop).coeff m₀ := by
        rw [← mvCoeff_add', add_sub_cancel]
      rw [heq, htop_c, hsep, add_zero]
      exact one_ne_zero
    have hm₁_mem : m₁ ∈ (etSparsePolyAnyField F ψ p).support := by
      rw [mem_support_iff]
      have hm1_x0 : m₁ (etVarX0 ψ.numVars) = 2 * p.d1 := by
        have hne0 : etVarX i0 ≠ etVarX0 ψ.numVars := (etVarX0_ne_etVarX i0).symm
        simp [m₁, hne0]
      have hx0_gt : ∀ {E : ℕ} (g : MvPolynomial (Fin (2 * ψ.numVars + 1)) F),
          2 * p.d1 < E → (X (etVarX0 ψ.numVars) ^ E * g).coeff m₁ = 0 := by
        intro E g hE
        by_contra hne
        have hbd := (degree_var_bounds_of_X_pow_mul (α := (1 : F)) (v := etVarX0 ψ.numVars)
          (E := E) (D := g.totalDegree) le_rfl m₁ (by
            simpa using mem_support_iff.mpr hne)).1
        omega
      have htop0 : (X (etVarX0 ψ.numVars) ^ p.dTop : MvPolynomial _ F).coeff m₁ = 0 := by
        have hgt : 2 * p.d1 < p.dTop := by
          rw [etRestMaxDeg_spec] at hTop
          have h11 : 11 ≤ 3 * ψ.numVars + ψ.clauses.length + 1 := by omega
          nlinarith
        simpa using hx0_gt (1 : MvPolynomial (Fin (2 * ψ.numVars + 1)) F) hgt
      have hq1_i0 : (etQ1 F ψ.numVars p i0).coeff m₁ = 1 := by
        have hsub : etQ1 F ψ.numVars p i0 =
            monomial (Finsupp.single (etVarX0 ψ.numVars) (2 * p.d1) +
              Finsupp.single (etVarX i0) p.d2) (1 : F) := by
          rw [etQ1_spec]; dsimp only [i0]
          rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        rw [hsub, coeff_monomial, ite_eq_left_iff]
        intro hne; exact absurd rfl hne
      have hq_sum : (∑ i : Fin ψ.numVars,
          (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i)).coeff m₁ = 1 := by
        rw [coeff_sum, Finset.sum_eq_single i0]
        · have h2 : (etQ2 F ψ.numVars p i0).coeff m₁ = 0 := by
            rw [etQ2_spec]; exact hx0_gt _ (by dsimp [i0]; omega)
          have h3 : (etQ3 F ψ.numVars p i0).coeff m₁ = 0 := by
            rw [etQ3_spec]; exact hx0_gt _ (by dsimp [i0]; omega)
          rw [mvCoeff_add', mvCoeff_add', hq1_i0, h2, h3, add_zero, add_zero]
        · intro i _ hi
          have hi0 : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
          have h1 : (etQ1 F ψ.numVars p i).coeff m₁ = 0 := by
            rw [etQ1_spec]; exact hx0_gt _ (by nlinarith)
          have h2 : (etQ2 F ψ.numVars p i).coeff m₁ = 0 := by
            rw [etQ2_spec]; exact hx0_gt _ (by nlinarith)
          have h3 : (etQ3 F ψ.numVars p i).coeff m₁ = 0 := by
            rw [etQ3_spec]; exact hx0_gt _ (by nlinarith)
          rw [mvCoeff_add', mvCoeff_add', h1, h2, h3, add_zero, add_zero]
        · intro h; exact absurd (Finset.mem_univ i0) h
      have hr_sum : (∑ k ∈ Finset.range ψ.clauses.length, etClausePoly F ψ.numVars p k
          (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)).coeff m₁ = 0 := by
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [etClausePoly_spec]
        split_ifs with hn0
        · simp
        · exact hx0_gt _ (by nlinarith)
      rw [etSparsePolyAnyField_spec, mvCoeff_add', mvCoeff_add', htop0, hq_sum, hr_sum,
        zero_add, add_zero]
      exact one_ne_zero
    have hsub2 : ({m₀, m₁} : Finset (Fin (2 * ψ.numVars + 1) →₀ ℕ)) ⊆
        (etSparsePolyAnyField F ψ p).support :=
      Finset.insert_subset hm₀_mem (Finset.singleton_subset_iff.mpr hm₁_mem)
    calc 2 = ({m₀, m₁} : Finset (Fin (2 * ψ.numVars + 1) →₀ ℕ)).card :=
          (Finset.card_pair hne01).symm
      _ ≤ sparsity (etSparsePolyAnyField F ψ p) := Finset.card_le_card hsub2
  · have htop_sp : sparsity (X (etVarX0 ψ.numVars) ^ p.dTop : MvPolynomial _ F) ≤ 1 :=
      sparsity_X_pow_le _ _
    have hsum_q : sparsity (∑ i : Fin ψ.numVars,
        (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i)) ≤
        ψ.numVars * (p.d3 + 3) := by
      refine (sparsity_sum_le _ _).trans ?_
      calc ∑ i : Fin ψ.numVars,
            sparsity (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i)
          ≤ ∑ _i : Fin ψ.numVars, (p.d3 + 3) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hs1 : sparsity (etQ1 F ψ.numVars p i) ≤ 1 := by
              rw [etQ1_spec, sparsity_X_pow_mul]; exact sparsity_X_pow_le _ _
            have hs2 : sparsity (etQ2 F ψ.numVars p i) ≤ 1 := by
              rw [etQ2_spec, sparsity_X_pow_mul]; exact sparsity_X_pow_le _ _
            have hs3 : sparsity (etQ3 F ψ.numVars p i) ≤ p.d3 + 1 := by
              rw [etQ3_spec, sparsity_X_pow_mul]
              simpa [C_1] using sparsity_two_var_pow_le (F := F) (1 : F) (1 : F)
                (v₁ := etVarY i) (v₂ := etVarX i) (d := p.d3)
            have h12 := (sparsity_add_le _ _).trans (Nat.add_le_add hs1 hs2)
            exact ((sparsity_add_le _ _).trans (Nat.add_le_add h12 hs3)).trans (by omega)
        _ = ψ.numVars * (p.d3 + 3) := by simp [Finset.sum_const, smul_eq_mul]
    have hsum_r : sparsity (∑ k ∈ Finset.range ψ.clauses.length, etClausePoly F ψ.numVars p k
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)) ≤
        ψ.clauses.length * (p.d4 + 1) ^ 3 := by
      refine (sparsity_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range ψ.clauses.length,
            sparsity (etClausePoly F ψ.numVars p k
              (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩))
          ≤ ∑ _k ∈ Finset.range ψ.clauses.length, (p.d4 + 1) ^ 3 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [etClausePoly_spec]
            split_ifs with hn0
            · simp
            · rw [sparsity_X_pow_mul]
              have hfac : ∀ (a b : Fin (2 * ψ.numVars + 1)) (c : F),
                  sparsity ((X a + C c * X b : MvPolynomial _ F) ^ p.d4) ≤ p.d4 + 1 := by
                intro a b c
                simpa [C_1] using sparsity_two_var_pow_le (F := F) (1 : F) c
                  (v₁ := a) (v₂ := b) (d := p.d4)
              calc sparsity (_ * _ * _)
                  ≤ (sparsity _ * sparsity _) * sparsity _ :=
                    (sparsity_mul_le _ _).trans (Nat.mul_le_mul_right _ (sparsity_mul_le _ _))
                _ ≤ ((p.d4 + 1) * (p.d4 + 1)) * (p.d4 + 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (hfac _ _ _) (hfac _ _ _)) (hfac _ _ _)
                _ = (p.d4 + 1) ^ 3 := by ring
        _ = ψ.clauses.length * (p.d4 + 1) ^ 3 := by simp [Finset.sum_const, smul_eq_mul]
    exact ((sparsity_add_le _ _).trans (Nat.add_le_add_right (sparsity_add_le _ _) _)).trans
      (Nat.add_le_add (Nat.add_le_add htop_sp hsum_q) hsum_r)

/-- Reverse direction trichotomy for `etSparsePolyAnyField`:
if `ValidETSparseParams F ψ p B` holds and `ψ.WellFormed 3`, then for any `A ∈ GL` and `b`,
either `B ≤ 𝒮(f')`, or `d₂ + 1 ≤ 𝒮(f')` (in the second disjunct), or `(d₃ + 1)^3 ≤ s^2` for some
`s ≤ 𝒮(f')` (in the third disjunct), or there exists a Boolean assignment `u` such that
`1 + n (d₃ + 3) ≤ 𝒮(f')` and every `u`-falsified clause `k` gives `(d₄ + 1)^3` additional terms. -/
theorem etSparsePolyAnyField_reverse_trichotomy {ψ : Normalized3CNF} {p : ETSparseParams} {B : ℕ}
    (hwf : ψ.WellFormed 3) (hv : ValidETSparseParams F ψ p B)
    (A : Matrix.GeneralLinearGroup (Fin (2 * ψ.numVars + 1)) F)
    (b : Fin (2 * ψ.numVars + 1) → F) :
    B ≤ sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p)) ∨
    (1 + (ψ.numVars - 1) * (p.d3 + 3) + (p.d2 + 3) ≤
        sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p)) ∧
      p.d2 + 1 ≤ sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p))) ∨
    (1 + (ψ.numVars - 1) * (p.d3 + 3) + (2 * p.d3 + 3) ≤
        sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p)) ∧
      ∃ s : ℕ, (p.d3 + 1) ^ 3 ≤ s ^ 2 ∧
        s ≤ sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p))) ∨
    (∃ u : ℕ → Bool,
      1 + ψ.numVars * (p.d3 + 3) ≤ sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p)) ∧
      ∀ k ∈ Finset.range ψ.clauses.length,
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).eval u = false →
        1 + ψ.numVars * (p.d3 + 3) + (p.d4 + 1) ^ 3 ≤
          sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p))) := by
  classical
  have hn : 3 ≤ ψ.numVars := hwf.2.1
  have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
  have hd2_le_d1 : p.d2 ≤ p.d1 := by have := hv.d2_lt_d1; omega
  have hd3_le_d1 : p.d3 ≤ p.d1 := by have := hv.d3_lt_d1; omega
  have hrest_deg : (etSparsePolyAnyField F ψ p - X (etVarX0 ψ.numVars) ^ p.dTop).totalDegree ≤
      etRestMaxDeg ψ p :=
    etSparsePolyAnyField_rest_totalDegree_le F ψ p hd2_le_d1 hd3_le_d1 hm
  let L : Fin (2 * ψ.numVars + 1) → MvPolynomial (Fin (2 * ψ.numVars + 1)) F :=
    fun v ↦ linearSubst A.1 (X v)
  have hL_lin : ∀ v, IsLinearForm (L v) := fun v ↦ (isLinearForm_linearSubst_X A v).1
  have hL_ne : ∀ v, L v ≠ 0 := fun v ↦ (isLinearForm_linearSubst_X A v).2
  have hAff_X : ∀ v, affineSubst A.1 b (X v) = L v + C (b v) := fun v ↦ by
    simp [L, affineSubst_spec, linearSubst]
  let Lx0 := L (etVarX0 ψ.numVars)
  let bx0 := b (etVarX0 ψ.numVars)
  let fRest := etSparsePolyAnyField F ψ p - X (etVarX0 ψ.numVars) ^ p.dTop
  let fRest' := affineSubst A.1 b fRest
  have hfRest' : fRest'.totalDegree ≤ etRestMaxDeg ψ p :=
    (totalDegree_affineSubst_le A.1 b fRest).trans hrest_deg
  have hf_split : affineSubst A.1 b (etSparsePolyAnyField F ψ p) =
      (Lx0 + C bx0) ^ p.dTop + fRest' := by
    have hf_sum : etSparsePolyAnyField F ψ p = X (etVarX0 ψ.numVars) ^ p.dTop + fRest :=
      (add_sub_cancel _ _).symm
    dsimp only [Lx0, bx0, fRest']
    rw [hf_sum, map_add, map_pow, hAff_X]
  by_cases hcard_x0 : 2 ≤ Lx0.vars.card
  · refine Or.inl ?_
    rw [hf_split]
    have hdTop_B : B ≤ p.dTop + 1 := by have := hv.dTop_ge; omega
    have hlt : fRest'.totalDegree < p.dTop := by
      have := hv.one_le_B; have := hv.dTop_ge; omega
    calc B ≤ p.dTop + 1 := hdTop_B
      _ ≤ sparsity (Lx0 ^ p.dTop) :=
          sparsity_linearForm_pow_ge_two_vars (hL_lin (etVarX0 ψ.numVars)) hcard_x0 hv.full_dTop
      _ ≤ sparsity ((Lx0 + C bx0) ^ p.dTop + fRest') :=
          sparsity_pow_le_of_add_totalDegree_lt (hL_lin (etVarX0 ψ.numVars)) bx0 hlt
  · have hle1_x0 : Lx0.vars.card ≤ 1 := by omega
    obtain ⟨v₀, α₀, hα₀, hLx0_eq⟩ := isLinearForm_eq_C_mul_X_of_card_le_one
      (hL_lin (etVarX0 ψ.numVars)) (hL_ne (etVarX0 ψ.numVars)) hle1_x0
    by_cases hbx0 : bx0 ≠ 0
    · refine Or.inl ?_
      rw [hf_split]
      dsimp only [Lx0, bx0]
      rw [hLx0_eq]
      have hge := sparsity_affineSinglePow_add_ge (v := v₀) hα₀ hbx0 hv.full_dTop fRest' hfRest'
        (by have := hv.dTop_ge; omega)
      have hB : B ≤ p.dTop - etRestMaxDeg ψ p := by have := hv.dTop_ge; omega
      exact hB.trans hge
    · push Not at hbx0
      have hAx0' : affineSubst A.1 b (X (etVarX0 ψ.numVars)) = C α₀ * X v₀ := by
        dsimp only [bx0] at hbx0
        rw [hAff_X, hLx0_eq, hbx0, map_zero, add_zero]
      let Lx : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 1)) F := fun i ↦ L (etVarX i)
      let Ly : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 1)) F := fun i ↦ L (etVarY i)
      let bx : Fin ψ.numVars → F := fun i ↦ b (etVarX i)
      let by_ : Fin ψ.numVars → F := fun i ↦ b (etVarY i)
      let Q1' : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 1)) F :=
        fun i ↦ (C α₀ * X v₀) ^ ((3 * i.1 + 2) * p.d1) * (Lx i + C (bx i)) ^ p.d2
      let Q2' : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 1)) F :=
        fun i ↦ (C α₀ * X v₀) ^ ((3 * i.1 + 3) * p.d1) * (Ly i + C (by_ i)) ^ p.d3
      let Q3' : Fin ψ.numVars → MvPolynomial (Fin (2 * ψ.numVars + 1)) F :=
        fun i ↦ (C α₀ * X v₀) ^ ((3 * i.1 + 4) * p.d1) *
          ((Ly i + Lx i) + C (by_ i + bx i)) ^ p.d3
      let R' : ℕ → MvPolynomial (Fin (2 * ψ.numVars + 1)) F := fun k ↦
        affineSubst A.1 b (etClausePoly F ψ.numVars p k
          (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩))
      let clamp : ℕ → Fin ψ.numVars := fun idx ↦ ⟨min idx (ψ.numVars - 1), by omega⟩
      have hTop_eq : affineSubst A.1 b (X (etVarX0 ψ.numVars) ^ p.dTop) =
          (C α₀ * X v₀) ^ p.dTop := by rw [map_pow, hAx0']
      have hQ_eq : ∀ i : Fin ψ.numVars,
          affineSubst A.1 b (etQ1 F ψ.numVars p i + etQ2 F ψ.numVars p i + etQ3 F ψ.numVars p i) =
            Q1' i + Q2' i + Q3' i := by
        intro i
        dsimp only [Q1', Q2', Q3', Lx, Ly, bx, by_]
        rw [etQ1_spec, etQ2_spec, etQ3_spec]
        simp only [map_add, map_mul, map_pow, hAx0', hAff_X]
        congr 2
        congr 1; ring
      have hR_eq : ∀ k : ℕ, R' k = (C α₀ * X v₀) ^ ((3 * ψ.numVars + k + 2) * p.d1) *
          (let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
           let j1 : Fin ψ.numVars := clamp c.l1.1
           let j2 : Fin ψ.numVars := clamp c.l2.1
           let j3 : Fin ψ.numVars := clamp c.l3.1
           (Ly j1 + C (literalCoeff F c.l1.2) * Lx j1 +
             C (by_ j1 + literalCoeff F c.l1.2 * bx j1)) ^ p.d4 *
           (Ly j2 + C (literalCoeff F c.l2.2) * Lx j2 +
             C (by_ j2 + literalCoeff F c.l2.2 * bx j2)) ^ p.d4 *
           (Ly j3 + C (literalCoeff F c.l3.2) * Lx j3 +
             C (by_ j3 + literalCoeff F c.l3.2 * bx j3)) ^ p.d4) := by
        intro k
        dsimp only [R']; rw [etClausePoly_spec]
        split_ifs with hn0
        · exfalso; omega
        · rw [map_mul, map_pow, hAx0', map_mul, map_mul]
          have hfac : ∀ (j : Fin ψ.numVars) (pol : Bool),
              affineSubst A.1 b ((X (etVarY j) + C (literalCoeff F pol) * X (etVarX j)) ^ p.d4) =
                (Ly j + C (literalCoeff F pol) * Lx j +
                  C (by_ j + literalCoeff F pol * bx j)) ^ p.d4 := by
            intro j pol
            dsimp only [Lx, Ly, bx, by_]
            rw [map_pow, map_add, map_mul, algHom_C, algebraMap_eq, hAff_X, hAff_X]
            congr 1
            simp only [map_add, map_mul]
            ring
          rw [hfac, hfac, hfac]
      have hdeg_lin : ∀ (ℓ : MvPolynomial (Fin (2 * ψ.numVars + 1)) F) (c₀ : F) (d : ℕ),
          IsLinearForm ℓ → ((ℓ + C c₀) ^ d).totalDegree ≤ d := by
        intro ℓ c₀ d hℓ
        refine (totalDegree_pow _ _).trans ?_
        simpa using Nat.mul_le_mul_left d (totalDegree_linear_add_C_le_one hℓ c₀)
      have hQ1_b : ∀ i : Fin ψ.numVars, ∀ m ∈ (Q1' i).support,
          (3 * i.1 + 2) * p.d1 ≤ m v₀ ∧ m v₀ ≤ (3 * i.1 + 2) * p.d1 + p.d2 :=
        fun i ↦ degree_var_bounds_of_X_pow_mul
          (hdeg_lin (Lx i) (bx i) p.d2 (hL_lin (etVarX i)))
      have hQ2_b : ∀ i : Fin ψ.numVars, ∀ m ∈ (Q2' i).support,
          (3 * i.1 + 3) * p.d1 ≤ m v₀ ∧ m v₀ ≤ (3 * i.1 + 3) * p.d1 + p.d3 :=
        fun i ↦ degree_var_bounds_of_X_pow_mul
          (hdeg_lin (Ly i) (by_ i) p.d3 (hL_lin (etVarY i)))
      have hQ3_b : ∀ i : Fin ψ.numVars, ∀ m ∈ (Q3' i).support,
          (3 * i.1 + 4) * p.d1 ≤ m v₀ ∧ m v₀ ≤ (3 * i.1 + 4) * p.d1 + p.d3 :=
        fun i ↦ degree_var_bounds_of_X_pow_mul
          (hdeg_lin (Ly i + Lx i) (by_ i + bx i) p.d3
            ((hL_lin (etVarY i)).add (hL_lin (etVarX i))))
      have hR_b : ∀ k : ℕ, ∀ m ∈ (R' k).support,
          (3 * ψ.numVars + k + 2) * p.d1 ≤ m v₀ ∧
            m v₀ ≤ (3 * ψ.numVars + k + 2) * p.d1 + 3 * p.d4 := by
        intro k
        have hlit : ∀ (j : Fin ψ.numVars) (pol : Bool),
            ((Ly j + C (literalCoeff F pol) * Lx j +
              C (by_ j + literalCoeff F pol * bx j)) ^ p.d4).totalDegree ≤ p.d4 := by
          intro j pol
          exact hdeg_lin (Ly j + C (literalCoeff F pol) * Lx j)
            (by_ j + literalCoeff F pol * bx j) p.d4
            ((hL_lin (etVarY j)).add (isHomogeneous_C_mul (hL_lin (etVarX j)) _))
        rw [hR_eq k]
        refine degree_var_bounds_of_X_pow_mul
          ((totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_mul _ _).trans
            (Nat.add_le_add (hlit _ _) (hlit _ _))) (hlit _ _)).trans (by omega)))
      have hTop_b : ∀ m ∈ ((C α₀ * X v₀) ^ p.dTop).support, p.dTop ≤ m v₀ ∧ m v₀ ≤ p.dTop :=
        fun m hm ↦ by
          simpa using degree_var_bounds_of_X_pow_mul
            (by simp : (1 : MvPolynomial (Fin (2 * ψ.numVars + 1)) F).totalDegree ≤ 0)
            m (by simpa using hm)
      have hQ_disj_all : ∀ i ∈ (Finset.univ : Finset (Fin ψ.numVars)),
          ∀ m ∈ (Q1' i + Q2' i + Q3' i).support,
            (3 * i.1 + 2) * p.d1 ≤ m v₀ ∧ m v₀ ≤ (3 * i.1 + 4) * p.d1 + p.d3 := by
        intro i _ m hm
        have h24d : (3 * i.1 + 2) * p.d1 + p.d2 ≤ (3 * i.1 + 4) * p.d1 := by
          have := hv.d2_lt_d1; nlinarith
        have h23 : (3 * i.1 + 2) * p.d1 ≤ (3 * i.1 + 3) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        have h34 : (3 * i.1 + 3) * p.d1 ≤ (3 * i.1 + 4) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        have h24 : (3 * i.1 + 2) * p.d1 ≤ (3 * i.1 + 4) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        rcases Finset.mem_union.mp (support_add hm) with h12 | h3
        · rcases Finset.mem_union.mp (support_add h12) with h1 | h2
          · obtain ⟨hlo, hhi⟩ := hQ1_b i m h1
            refine ⟨hlo, by omega⟩
          · obtain ⟨hlo, hhi⟩ := hQ2_b i m h2
            refine ⟨by omega, by omega⟩
        · obtain ⟨hlo, hhi⟩ := hQ3_b i m h3
          refine ⟨by omega, hhi⟩
      have hdisj_Q : ((Finset.univ : Finset (Fin ψ.numVars)) : Set (Fin ψ.numVars)).PairwiseDisjoint
          fun i ↦ (Q1' i + Q2' i + Q3' i).support := by
        intro i _ j _ hij
        by_cases hlt : i.1 < j.1
        · exact disjoint_support_of_degreeSeparatedIn (degreeSeparatedIn_of_interval
            (hQ_disj_all i (Finset.mem_univ i)) (hQ_disj_all j (Finset.mem_univ j))
            (by have := hv.d3_lt_d1; nlinarith))
        · have hgt : j.1 < i.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun h ↦ hij (Fin.ext h.symm))
          exact (disjoint_support_of_degreeSeparatedIn (degreeSeparatedIn_of_interval
            (hQ_disj_all j (Finset.mem_univ j)) (hQ_disj_all i (Finset.mem_univ i))
            (by have := hv.d3_lt_d1; nlinarith))).symm
      have hdisj_R : ((Finset.range ψ.clauses.length : Finset ℕ) : Set ℕ).PairwiseDisjoint
          fun k ↦ (R' k).support := by
        intro k₁ _ k₂ _ hk
        by_cases hlt : k₁ < k₂
        · exact disjoint_support_of_degreeSeparatedIn (degreeSeparatedIn_of_interval
            (hR_b k₁) (hR_b k₂) (by have := hv.three_d4_lt_d1; nlinarith))
        · have hgt : k₂ < k₁ := by omega
          exact (disjoint_support_of_degreeSeparatedIn (degreeSeparatedIn_of_interval
            (hR_b k₂) (hR_b k₁) (by have := hv.three_d4_lt_d1; nlinarith))).symm
      have hsp_eq : sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p)) =
          1 + (∑ i : Fin ψ.numVars, (sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i))) +
            ∑ k ∈ Finset.range ψ.clauses.length, sparsity (R' k) := by
        have htop_sp1 : sparsity ((C α₀ * X v₀) ^ p.dTop) = 1 := by
          rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one,
            sparsity_monomial (pow_ne_zero p.dTop hα₀)]
        have hf_eq : affineSubst A.1 b (etSparsePolyAnyField F ψ p) =
            (C α₀ * X v₀) ^ p.dTop +
              (∑ i : Fin ψ.numVars, (Q1' i + Q2' i + Q3' i)) +
              ∑ k ∈ Finset.range ψ.clauses.length, R' k := by
          rw [etSparsePolyAnyField_spec, map_add, map_add, hTop_eq, map_sum, map_sum]
          congr 1
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hQ_eq i
        rw [hf_eq]
        have hsep_Q_R : DegreeSeparatedIn v₀ (∑ i : Fin ψ.numVars, (Q1' i + Q2' i + Q3' i))
            (∑ k ∈ Finset.range ψ.clauses.length, R' k) := by
          refine degreeSeparatedIn_of_interval ?_ ?_ (lo₁ := 0)
              (hi₁ := (3 * ψ.numVars + 1) * p.d1 + p.d3)
              (lo₂ := (3 * ψ.numVars + 2) * p.d1)
              (hi₂ := (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d4) ?_
          · intro m hm_s
            rcases Finset.mem_biUnion.mp (support_sum hm_s) with ⟨i, _, hi⟩
            have hbi := hQ_disj_all i (Finset.mem_univ i) m hi
            have hmul : (3 * i.1 + 4) * p.d1 ≤ (3 * ψ.numVars + 1) * p.d1 :=
              Nat.mul_le_mul_right _ (by omega)
            exact ⟨Nat.zero_le _, by omega⟩
          · intro m hm_s
            rcases Finset.mem_biUnion.mp (support_sum hm_s) with ⟨k, hk, hmk⟩
            rw [Finset.mem_range] at hk
            have hbk := hR_b k m hmk
            have hlo : (3 * ψ.numVars + 2) * p.d1 ≤ (3 * ψ.numVars + k + 2) * p.d1 :=
              Nat.mul_le_mul_right _ (by omega)
            have hhi : (3 * ψ.numVars + k + 2) * p.d1 ≤
                (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 :=
              Nat.mul_le_mul_right _ (by omega)
            exact ⟨by omega, by omega⟩
          · have := hv.d3_lt_d1; nlinarith
        have hsep_top_rest : DegreeSeparatedIn v₀ ((C α₀ * X v₀) ^ p.dTop)
            ((∑ i : Fin ψ.numVars, (Q1' i + Q2' i + Q3' i)) +
              ∑ k ∈ Finset.range ψ.clauses.length, R' k) := by
          have hsep_rev : DegreeSeparatedIn v₀
              ((∑ i : Fin ψ.numVars, (Q1' i + Q2' i + Q3' i)) +
                ∑ k ∈ Finset.range ψ.clauses.length, R' k)
              ((C α₀ * X v₀) ^ p.dTop) := by
            refine degreeSeparatedIn_of_interval ?_ hTop_b
              (lo₁ := 0) (hi₁ := etRestMaxDeg ψ p) (lo₂ := p.dTop) (hi₂ := p.dTop) ?_
            · intro m hm_s
              rcases Finset.mem_union.mp (support_add hm_s) with hq | hr
              · rcases Finset.mem_biUnion.mp (support_sum hq) with ⟨i, _, hi⟩
                have hbi := hQ_disj_all i (Finset.mem_univ i) m hi
                rw [etRestMaxDeg_spec]
                have h1 : (3 * i.1 + 4) * p.d1 + p.d3 ≤ (3 * ψ.numVars + 2) * p.d1 := by
                  have := hv.d3_lt_d1
                  nlinarith [i.2]
                have h2 : (3 * ψ.numVars + 2) * p.d1 ≤
                    (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 :=
                  Nat.mul_le_mul_right _ (by omega)
                exact ⟨Nat.zero_le _, by omega⟩
              · rcases Finset.mem_biUnion.mp (support_sum hr) with ⟨k, hk, hmk⟩
                rw [Finset.mem_range] at hk
                have hbk := hR_b k m hmk
                rw [etRestMaxDeg_spec]
                have hmul : (3 * ψ.numVars + k + 2) * p.d1 ≤
                    (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 :=
                  Nat.mul_le_mul_right _ (by omega)
                exact ⟨Nat.zero_le _, by omega⟩
            · have := hv.one_le_B; have := hv.dTop_ge; omega
          exact fun m₁ hm₁ m₂ hm₂ h ↦ hsep_rev m₂ hm₂ m₁ hm₁ h.symm
        rw [add_assoc, sparsity_add_of_degreeSeparatedIn hsep_top_rest, htop_sp1,
          sparsity_add_of_degreeSeparatedIn hsep_Q_R,
          sparsity_sum_of_pairwise_disjoint_support _ _ hdisj_Q,
          sparsity_sum_of_pairwise_disjoint_support _ _ hdisj_R, ← add_assoc]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h12 : DegreeSeparatedIn v₀ (Q1' i) (Q2' i) := degreeSeparatedIn_of_interval
          (hQ1_b i) (hQ2_b i) (by have := hv.d2_lt_d1; nlinarith)
        have h13 : DegreeSeparatedIn v₀ (Q1' i) (Q3' i) := degreeSeparatedIn_of_interval
          (hQ1_b i) (hQ3_b i) (by have := hv.d2_lt_d1; nlinarith)
        have h23 : DegreeSeparatedIn v₀ (Q2' i) (Q3' i) := degreeSeparatedIn_of_interval
          (hQ2_b i) (hQ3_b i) (by have := hv.d3_lt_d1; nlinarith)
        have h123 : DegreeSeparatedIn v₀ (Q1' i) (Q2' i + Q3' i) := fun m₁ hm₁ m₂ hm₂ ↦
          (Finset.mem_union.mp (support_add hm₂)).elim (h12 m₁ hm₁ m₂) (h13 m₁ hm₁ m₂)
        rw [add_assoc, sparsity_add_of_degreeSeparatedIn h123,
          sparsity_add_of_degreeSeparatedIn h23, add_assoc]
      have hsp_Q1 : ∀ i : Fin ψ.numVars,
          sparsity (Q1' i) = sparsity ((Lx i + C (bx i)) ^ p.d2) := fun i ↦
        sparsity_C_mul_X_pow_mul α₀ hα₀ v₀ ((3 * i.1 + 2) * p.d1) _
      have hsp_Q2 : ∀ i : Fin ψ.numVars,
          sparsity (Q2' i) = sparsity ((Ly i + C (by_ i)) ^ p.d3) := fun i ↦
        sparsity_C_mul_X_pow_mul α₀ hα₀ v₀ ((3 * i.1 + 3) * p.d1) _
      have hsp_Q3 : ∀ i : Fin ψ.numVars,
          sparsity (Q3' i) = sparsity (((Ly i + Lx i) + C (by_ i + bx i)) ^ p.d3) := fun i ↦
        sparsity_C_mul_X_pow_mul α₀ hα₀ v₀ ((3 * i.1 + 4) * p.d1) _
      have hsp_ge1 : ∀ {ℓ : MvPolynomial (Fin (2 * ψ.numVars + 1)) F} (c₀ : F) (d : ℕ),
          IsLinearForm ℓ → ℓ ≠ 0 → 1 ≤ sparsity ((ℓ + C c₀) ^ d) := by
        intro ℓ c₀ d hℓ hne
        refine Nat.succ_le_of_lt (sparsity_pos_iff.mpr ?_)
        intro h0
        have hd_pos : 0 < d ∨ d = 0 := (Nat.eq_zero_or_pos d).symm
        rcases hd_pos with hd | rfl
        · have hge := sparsity_pow_le_of_add_totalDegree_lt hℓ c₀ (fRest := 0) (d := d)
            (by simp [hd])
          rw [add_zero, h0, sparsity_zero] at hge
          have := sparsity_pos_iff.mpr (pow_ne_zero d hne)
          omega
        · rw [pow_zero] at h0; exact one_ne_zero h0
      have hLx_ne : ∀ i, Lx i ≠ 0 := fun i ↦ hL_ne (etVarX i)
      have hLy_ne : ∀ i, Ly i ≠ 0 := fun i ↦ hL_ne (etVarY i)
      have hli_pair : ∀ (i : Fin ψ.numVars) (a b : F),
          a • Lx i + b • Ly i = 0 → a = 0 ∧ b = 0 := by
        intro i a b hab
        have hli := Fintype.linearIndependent_iff.mp (linearIndependent_linearSubst_X A)
          (fun v ↦ if v = etVarX i then a else if v = etVarY i then b else 0)
        have hsum : ∑ v : Fin (2 * ψ.numVars + 1),
            (if v = etVarX i then a else if v = etVarY i then b else 0) •
              linearSubst A.1 (X v) = 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (etVarX i)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
              ⟨(etVarX_ne_etVarY i i).symm, Finset.mem_univ (etVarY i)⟩)]
          have h1 : (if etVarX i = etVarX i then a else
              if etVarX i = etVarY i then b else 0) • L (etVarX i) = a • Lx i := by
            simp [Lx]
          have h2 : (if etVarY i = etVarX i then a else if etVarY i = etVarY i then b else 0) •
              L (etVarY i) = b • Ly i := by
            simp [Ly, (etVarX_ne_etVarY i i).symm]
          have h3 : ∑ v ∈ (Finset.univ.erase (etVarX i)).erase (etVarY i),
              (if v = etVarX i then a else if v = etVarY i then b else 0) • L v = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            have hv1 : v ≠ etVarY i := (Finset.mem_erase.mp hv).1
            have hv2 : v ≠ etVarX i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            simp [hv1, hv2]
          change _ + (_ + _) = 0
          rw [h1, h2, h3, add_zero, hab]
        exact ⟨by simpa using hli hsum (etVarX i),
          by simpa [(etVarX_ne_etVarY i i).symm] using hli hsum (etVarY i)⟩
      have hLyx_ne : ∀ i, Ly i + Lx i ≠ 0 := fun i h0 ↦
        one_ne_zero (hli_pair i 1 1 (by rw [one_smul, one_smul, add_comm (Lx i) (Ly i), h0])).1
      have hpow_ge_two : ∀ {ℓ : MvPolynomial (Fin (2 * ψ.numVars + 1)) F} (c₀ : F) {d : ℕ},
          IsLinearForm ℓ → 2 ≤ ℓ.vars.card → 0 < d → FullSparsityDeg F d →
            d + 1 ≤ sparsity ((ℓ + C c₀) ^ d) := by
        intro ℓ c₀ d hℓ hcard hd_pos hfd
        have h1 := sparsity_linearForm_pow_ge_two_vars hℓ hcard hfd
        have h2 := sparsity_pow_le_of_add_totalDegree_lt (fRest := (0 : MvPolynomial _ F)) hℓ c₀
          (d := d) (by simp [hd_pos])
        rw [add_zero] at h2
        exact h1.trans h2
      have hd2_pos : 0 < p.d2 := by
        have := hv.d3_ge; have := hv.two_d3_le_d2; omega
      have hd3_pos : 0 < p.d3 := by have := hv.d3_ge; omega
      have hQi_ge : ∀ i : Fin ψ.numVars,
          p.d3 + 3 ≤ sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i) := by
        intro i
        have hs1 := hsp_ge1 (bx i) p.d2 (hL_lin (etVarX i)) (hLx_ne i)
        have hs2 := hsp_ge1 (by_ i) p.d3 (hL_lin (etVarY i)) (hLy_ne i)
        have hs3 := hsp_ge1 (by_ i + bx i) p.d3
          ((hL_lin (etVarY i)).add (hL_lin (etVarX i))) (hLyx_ne i)
        rw [← hsp_Q1 i] at hs1
        rw [← hsp_Q2 i] at hs2
        rw [← hsp_Q3 i] at hs3
        by_cases hbx_i : 2 ≤ (Lx i).vars.card ∨ bx i ≠ 0
        · have hQ1_big : p.d2 + 1 ≤ sparsity (Q1' i) := by
            rw [hsp_Q1 i]
            rcases hbx_i with hcard | hne0
            · exact hpow_ge_two (bx i) (hL_lin (etVarX i)) hcard hd2_pos hv.full_d2
            · exact sparsity_affineForm_pow_ge_d_add_one (hL_lin (etVarX i)) (hLx_ne i) hne0
                hv.full_d2
          have := hv.two_d3_le_d2
          omega
        · push Not at hbx_i
          obtain ⟨v_i, α_i, hα_i, hLx_i⟩ := isLinearForm_eq_C_mul_X_of_card_le_one
            (hL_lin (etVarX i)) (hLx_ne i) (by have := hbx_i.1; dsimp only [Lx] at this; omega)
          have hpair := linearForm_pair_of_indep (hL_lin (etVarX i)) (hL_lin (etVarY i))
            (hli_pair i) hα_i hLx_i
          by_cases hy2 : 2 ≤ (Ly i).vars.card
          · have hQ2_big : p.d3 + 1 ≤ sparsity (Q2' i) := by
              rw [hsp_Q2 i]
              exact hpow_ge_two (by_ i) (hL_lin (etVarY i)) hy2 hd3_pos hv.full_d3
            omega
          · have hyx2 : 2 ≤ (Ly i + Lx i).vars.card := by
              have h0 : (Ly i + C (0 : F) * Lx i).vars.card ≤ 1 := by simp; omega
              obtain ⟨_, _, _, _, _, _, _, hfor⟩ := hpair.1 0 h0
              have := (hfor 1 one_ne_zero).2
              rw [map_one, one_mul] at this
              dsimp only [Lx, Ly]
              omega
            have hQ3_big : p.d3 + 1 ≤ sparsity (Q3' i) := by
              rw [hsp_Q3 i]
              exact hpow_ge_two (by_ i + bx i) ((hL_lin (etVarY i)).add (hL_lin (etVarX i)))
                hyx2 hd3_pos hv.full_d3
            omega
      have hsum_erase : ∀ (j : Fin ψ.numVars) (f : Fin ψ.numVars → ℕ),
          (∀ i, p.d3 + 3 ≤ f i) →
            (ψ.numVars - 1) * (p.d3 + 3) + f j ≤ ∑ i : Fin ψ.numVars, f i := by
        intro j f hf
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j), add_comm]
        refine Nat.add_le_add le_rfl ?_
        calc (ψ.numVars - 1) * (p.d3 + 3)
            = (Finset.univ.erase j).card * (p.d3 + 3) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
          _ = ∑ _i ∈ Finset.univ.erase j, (p.d3 + 3) := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ Finset.univ.erase j, f i := Finset.sum_le_sum fun i _ ↦ hf i
      by_cases hcase2 : ∃ j : Fin ψ.numVars, 2 ≤ (Lx j).vars.card ∨ bx j ≠ 0
      · obtain ⟨j, hj⟩ := hcase2
        refine Or.inr (Or.inl ?_)
        have hs2 := hsp_ge1 (by_ j) p.d3 (hL_lin (etVarY j)) (hLy_ne j)
        have hs3 := hsp_ge1 (by_ j + bx j) p.d3 ((hL_lin (etVarY j)).add (hL_lin (etVarX j)))
          (hLyx_ne j)
        rw [← hsp_Q2 j] at hs2; rw [← hsp_Q3 j] at hs3
        have hQ1_big : p.d2 + 1 ≤ sparsity (Q1' j) := by
          rw [hsp_Q1 j]
          rcases hj with hcard | hne0
          · exact hpow_ge_two (bx j) (hL_lin (etVarX j)) hcard hd2_pos hv.full_d2
          · exact sparsity_affineForm_pow_ge_d_add_one
              (hL_lin (etVarX j)) (hLx_ne j) hne0 hv.full_d2
        have hj_sum : p.d2 + 3 ≤ sparsity (Q1' j) + sparsity (Q2' j) + sparsity (Q3' j) := by omega
        have htot := hsum_erase j (fun i ↦ sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i))
          hQi_ge
        have hge_main : 1 + (ψ.numVars - 1) * (p.d3 + 3) + (p.d2 + 3) ≤
            sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p)) := by
          rw [hsp_eq]; omega
        exact ⟨hge_main, by omega⟩
      · push Not at hcase2
        choose vx α hα hLx using fun i : Fin ψ.numVars ↦
          isLinearForm_eq_C_mul_X_of_card_le_one (hL_lin (etVarX i)) (hLx_ne i)
            (by have := (hcase2 i).1; dsimp only [Lx] at this; omega)
        have hbx0' : ∀ i, bx i = 0 := fun i ↦ (hcase2 i).2
        by_cases hcase3 : ∃ j : Fin ψ.numVars,
            3 ≤ (Ly j).vars.card ∨ 3 ≤ (Ly j + Lx j).vars.card ∨ by_ j ≠ 0
        · obtain ⟨j, hj⟩ := hcase3
          refine Or.inr (Or.inr (Or.inl ?_))
          have hs1 := hsp_ge1 (bx j) p.d2 (hL_lin (etVarX j)) (hLx_ne j)
          rw [← hsp_Q1 j] at hs1
          have hpair := linearForm_pair_of_indep (hL_lin (etVarX j)) (hL_lin (etVarY j))
            (hli_pair j) (hα j) (hLx j)
          have hq23_s : p.d3 + 1 ≤ sparsity (Q2' j) ∧ p.d3 + 1 ≤ sparsity (Q3' j) ∧
              ∃ s : ℕ, (p.d3 + 1) ^ 3 ≤ s ^ 2 ∧ (s = sparsity (Q2' j) ∨ s = sparsity (Q3' j)) := by
            by_cases hbyj : by_ j ≠ 0
            · have hq2 := sparsity_affineForm_pow_ge_d_add_one (hL_lin (etVarY j)) (hLy_ne j)
                hbyj hv.full_d3
              have hq3 := sparsity_affineForm_pow_ge_d_add_one
                ((hL_lin (etVarY j)).add (hL_lin (etVarX j))) (hLyx_ne j)
                (c₀ := by_ j + bx j) (by rw [hbx0' j, add_zero]; exact hbyj) hv.full_d3
              rw [← hsp_Q2 j] at hq2; rw [← hsp_Q3 j] at hq3
              refine ⟨hq2, hq3, ?_⟩
              by_cases hy2 : 2 ≤ (Ly j).vars.card
              · refine ⟨sparsity (Q2' j), ?_, Or.inl rfl⟩
                rw [hsp_Q2 j]
                exact pow_three_le_sq_sparsity_affineForm_pow_two_vars (hL_lin (etVarY j)) hy2
                  hbyj hv.full_d3
              · have hyx2 : 2 ≤ (Ly j + Lx j).vars.card := by
                  have h0 : (Ly j + C (0 : F) * Lx j).vars.card ≤ 1 := by simp; omega
                  obtain ⟨_, _, _, _, _, _, _, hfor⟩ := hpair.1 0 h0
                  have := (hfor 1 one_ne_zero).2
                  rw [map_one, one_mul] at this
                  dsimp only [Lx, Ly]
                  omega
                refine ⟨sparsity (Q3' j), ?_, Or.inr rfl⟩
                rw [hsp_Q3 j, hbx0' j, add_zero]
                exact pow_three_le_sq_sparsity_affineForm_pow_two_vars
                  ((hL_lin (etVarY j)).add (hL_lin (etVarX j))) hyx2 hbyj hv.full_d3
            · push Not at hbyj
              have hj3 : 3 ≤ (Ly j).vars.card ∨ 3 ≤ (Ly j + Lx j).vars.card := by
                rcases hj with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd hbyj h
              rcases hj3 with hly3 | hlyx3
              · have hlyx2 : 2 ≤ (Ly j + Lx j).vars.card := by
                  by_contra hlt2
                  have h1 : (Ly j + C (1 : F) * Lx j).vars.card ≤ 1 := by
                    rw [map_one, one_mul]; omega
                  obtain ⟨w, _, _, _, _, hsub, _, _⟩ := hpair.1 1 h1
                  have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
                  dsimp only [Lx, Ly] at hle2 hly3
                  omega
                have hq2 := hpow_ge_two (by_ j) (hL_lin (etVarY j))
                  (by dsimp only [Ly] at hly3; omega) hd3_pos hv.full_d3
                have hq3 := hpow_ge_two (by_ j + bx j)
                  ((hL_lin (etVarY j)).add (hL_lin (etVarX j))) hlyx2 hd3_pos hv.full_d3
                rw [← hsp_Q2 j] at hq2; rw [← hsp_Q3 j] at hq3
                refine ⟨hq2, hq3, sparsity (Q2' j), ?_, Or.inl rfl⟩
                rw [hsp_Q2 j, hbyj, map_zero, add_zero]
                exact pow_three_le_sq_sparsity_linearForm_pow_three_vars (hL_lin (etVarY j))
                  (by dsimp only [Ly] at hly3; exact hly3) hv.full_d3
              · have hly2 : 2 ≤ (Ly j).vars.card := by
                  by_contra hlt2
                  have h0 : (Ly j + C (0 : F) * Lx j).vars.card ≤ 1 := by simp; omega
                  obtain ⟨w, _, _, _, _, _, hsub, _⟩ := hpair.1 0 h0
                  have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
                  dsimp only [Lx, Ly] at hle2 hlyx3
                  omega
                have hq2 := hpow_ge_two (by_ j) (hL_lin (etVarY j)) hly2 hd3_pos hv.full_d3
                have hq3 := hpow_ge_two (by_ j + bx j)
                  ((hL_lin (etVarY j)).add (hL_lin (etVarX j)))
                  (by dsimp only [Lx, Ly] at hlyx3; omega) hd3_pos hv.full_d3
                rw [← hsp_Q2 j] at hq2; rw [← hsp_Q3 j] at hq3
                refine ⟨hq2, hq3, sparsity (Q3' j), ?_, Or.inr rfl⟩
                rw [hsp_Q3 j, hbyj, hbx0' j, add_zero, map_zero, add_zero]
                exact pow_three_le_sq_sparsity_linearForm_pow_three_vars
                  ((hL_lin (etVarY j)).add (hL_lin (etVarX j)))
                  (by dsimp only [Lx, Ly] at hlyx3; exact hlyx3) hv.full_d3
          obtain ⟨hq2, hq3, s, hs3, hs_eq⟩ := hq23_s
          have hj_sum : 2 * p.d3 + 3 ≤ sparsity (Q1' j) + sparsity (Q2' j) + sparsity (Q3' j) := by
            omega
          have htot := hsum_erase j
            (fun i ↦ sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i)) hQi_ge
          have hge_main : 1 + (ψ.numVars - 1) * (p.d3 + 3) + (2 * p.d3 + 3) ≤
              sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p)) := by
            rw [hsp_eq]; omega
          have hs_le : s ≤ sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ p)) := by
            rw [hsp_eq]
            have hmem := Finset.mem_univ j
            have hle_j : sparsity (Q1' j) + sparsity (Q2' j) + sparsity (Q3' j) ≤
                ∑ i : Fin ψ.numVars, (sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i)) :=
              Finset.single_le_sum (f := fun i ↦ sparsity (Q1' i) + sparsity (Q2' i) +
                sparsity (Q3' i)) (fun _ _ ↦ Nat.zero_le _) hmem
            rcases hs_eq with rfl | rfl <;> omega
          exact ⟨hge_main, s, hs3, hs_le⟩
        · push Not at hcase3
          refine Or.inr (Or.inr (Or.inr ?_))
          have hby0 : ∀ i, by_ i = 0 := fun i ↦ (hcase3 i).2.2
          have hw_pair : ∀ i : Fin ψ.numVars,
              ∃ w : Fin (2 * ψ.numVars + 1),
                (Ly i).vars ⊆ {vx i, w} ∧ (Ly i + Lx i).vars ⊆ {vx i, w} := by
            intro i
            have h1 := (hcase3 i).1
            have h2 := (hcase3 i).2.1
            dsimp only [Lx, Ly] at h1 h2
            exact (linearForm_pair_of_indep (hL_lin (etVarX i)) (hL_lin (etVarY i))
              (hli_pair i) (hα i) (hLx i)).2 (by omega) (by omega)
          choose w hwy hwyx using hw_pair
          have hli_uv : LinearIndependent F (Sum.elim Lx Ly) := by
            let emb : Fin ψ.numVars ⊕ Fin ψ.numVars ↪ Fin (2 * ψ.numVars + 1) :=
              { toFun := Sum.elim etVarX etVarY
                inj' := by
                  rintro (i | i) (j | j) h
                  · exact congrArg Sum.inl (etVarX_injective h)
                  · exact absurd h (etVarX_ne_etVarY i j)
                  · exact absurd h (etVarX_ne_etVarY j i).symm
                  · exact congrArg Sum.inr (etVarY_injective h) }
            have hfun : Sum.elim Lx Ly = (fun v ↦ linearSubst A.1 (X v)) ∘ emb := by
              funext x; rcases x with i | i <;> rfl
            rw [hfun]
            exact (linearIndependent_linearSubst_X A).comp emb emb.injective
          have hdisj_vw : ∀ i j : Fin ψ.numVars, i ≠ j →
              Disjoint ({vx i, w i} : Finset (Fin (2 * ψ.numVars + 1))) ({vx j, w j}) :=
            pairwise_disjoint_pairs_of_linearIndep (by omega) Lx Ly hli_uv
              (fun i ↦ hL_lin (etVarX i)) (fun i ↦ hL_lin (etVarY i)) vx w
              (fun i ↦ by
                dsimp only [Lx]
                rw [hLx i, vars_C_mul _ (hα i), vars_X])
              hwy
          let u : ℕ → Bool := fun j ↦
            if h : j < ψ.numVars then decide ((Ly ⟨j, h⟩ + Lx ⟨j, h⟩).vars.card ≤ 1) else false
          have hu_iff : ∀ j : Fin ψ.numVars, u j.1 = true ↔ (Ly j + Lx j).vars.card ≤ 1 := by
            intro j
            dsimp only [u]
            split_ifs with h
            · rw [decide_eq_true_eq]
            · exact absurd j.2 h
          have hbase_q : 1 + ψ.numVars * (p.d3 + 3) ≤
              1 + ∑ i : Fin ψ.numVars,
                (sparsity (Q1' i) + sparsity (Q2' i) + sparsity (Q3' i)) := by
            refine Nat.add_le_add_left ?_ 1
            calc ψ.numVars * (p.d3 + 3)
                = ∑ _i : Fin ψ.numVars, (p.d3 + 3) := by simp [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ i : Fin ψ.numVars, _ := Finset.sum_le_sum fun i _ ↦ hQi_ge i
          refine ⟨u, by rw [hsp_eq]; omega, fun k hk hfalse ↦ ?_⟩
          rw [Finset.mem_range] at hk
          let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
          have hc_mem : c ∈ ψ.clauses := by
            dsimp only [c]
            rw [list_getD_eq_getElem _ _ _ hk]
            exact List.getElem_mem hk
          have hc_wf := hwf.2.2.2.1 c hc_mem
          let j1 : Fin ψ.numVars := clamp c.l1.1
          let j2 : Fin ψ.numVars := clamp c.l2.1
          let j3 : Fin ψ.numVars := clamp c.l3.1
          have hj1_eq : j1.1 = c.l1.1 := Nat.min_eq_left (by omega)
          have hj2_eq : j2.1 = c.l2.1 := Nat.min_eq_left (by omega)
          have hj3_eq : j3.1 = c.l3.1 := Nat.min_eq_left (by omega)
          have hj12 : j1 ≠ j2 := fun h ↦ hc_wf.2.2.2.1 (by rw [← hj1_eq, ← hj2_eq, h])
          have hj13 : j1 ≠ j3 := fun h ↦ hc_wf.2.2.2.2.1 (by rw [← hj1_eq, ← hj3_eq, h])
          have hj23 : j2 ≠ j3 := fun h ↦ hc_wf.2.2.2.2.2 (by rw [← hj2_eq, ← hj3_eq, h])
          have hlit_sp : ∀ (j : Fin ψ.numVars) (pol : Bool), u j.1 ≠ pol →
              p.d4 + 1 ≤ sparsity ((Ly j + C (literalCoeff F pol) * Lx j) ^ p.d4) ∧
              ((Ly j + C (literalCoeff F pol) * Lx j) ^ p.d4).vars ⊆ {vx j, w j} := by
            intro j pol hne
            have hvars_sub : (Ly j + C (literalCoeff F pol) * Lx j).vars ⊆ {vx j, w j} := by
              cases pol
              · simp only [literalCoeff_spec, Bool.false_eq_true, ↓reduceIte, map_zero, zero_mul,
                  add_zero]
                exact hwy j
              · simp only [literalCoeff_spec, ↓reduceIte, map_one, one_mul]
                exact hwyx j
            refine ⟨?_, (vars_pow _ _).trans hvars_sub⟩
            cases pol
            · have huj : u j.1 = true := by
                cases h : u j.1
                · exact absurd h hne
                · rfl
              have hcard1 : (Ly j + Lx j).vars.card ≤ 1 := (hu_iff j).mp huj
              have hpair := linearForm_pair_of_indep (hL_lin (etVarX j)) (hL_lin (etVarY j))
                (hli_pair j) (hα j) (hLx j)
              have h1' : (L (etVarY j) + C (1 : F) * L (etVarX j)).vars.card ≤ 1 := by
                rw [map_one, one_mul]; exact hcard1
              obtain ⟨_, _, _, _, _, _, _, hfor⟩ := hpair.1 1 h1'
              have hy2 : 2 ≤ (L (etVarY j)).vars.card := by
                have h2 := (hfor 0 zero_ne_one).2
                rw [map_zero, zero_mul, add_zero] at h2
                omega
              have hsp := sparsity_linearForm_pow_ge_two_vars
                (hL_lin (etVarY j)) hy2 hv.full_d4
              simpa [literalCoeff_spec] using hsp
            · have huj : u j.1 = false := by
                cases h : u j.1
                · rfl
                · exact absurd h hne
              have hnot1 : ¬ (Ly j + Lx j).vars.card ≤ 1 := fun h ↦
                Bool.false_ne_true (huj.symm.trans ((hu_iff j).mpr h))
              have hyx2 : 2 ≤ (L (etVarY j) + L (etVarX j)).vars.card := by
                dsimp only [Lx, Ly] at hnot1; omega
              have hsp := sparsity_linearForm_pow_ge_two_vars
                ((hL_lin (etVarY j)).add (hL_lin (etVarX j))) hyx2 hv.full_d4
              simpa [literalCoeff_spec] using hsp
          simp only [Clause3.eval_spec, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfalse
          have hR_sp_aux : ∀ (k' : ℕ) (i1 i2 i3 : Fin ψ.numVars) (p1 p2 p3 : Bool),
              i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 → u i1.1 ≠ p1 → u i2.1 ≠ p2 → u i3.1 ≠ p3 →
              (p.d4 + 1) ^ 3 ≤ sparsity ((C α₀ * X v₀) ^ ((3 * ψ.numVars + k' + 2) * p.d1) *
                ((Ly i1 + C (literalCoeff F p1) * Lx i1 +
                   C (by_ i1 + literalCoeff F p1 * bx i1)) ^ p.d4 *
                 (Ly i2 + C (literalCoeff F p2) * Lx i2 +
                   C (by_ i2 + literalCoeff F p2 * bx i2)) ^ p.d4 *
                 (Ly i3 + C (literalCoeff F p3) * Lx i3 +
                   C (by_ i3 + literalCoeff F p3 * bx i3)) ^ p.d4)) := by
            intro k' i1 i2 i3 p1 p2 p3 h12 h13 h23 hp1 hp2 hp3
            simp only [hby0, hbx0', mul_zero, add_zero, map_zero]
            have hf1 := hlit_sp i1 p1 hp1
            have hf2 := hlit_sp i2 p2 hp2
            have hf3 := hlit_sp i3 p3 hp3
            rw [sparsity_C_mul_X_pow_mul α₀ hα₀ v₀ ((3 * ψ.numVars + k' + 2) * p.d1)]
            rw [sparsity_mul3_of_disjoint_vars _ _ _
              ((hdisj_vw i1 i2 h12).mono hf1.2 hf2.2)
              ((hdisj_vw i1 i3 h13).mono hf1.2 hf3.2)
              ((hdisj_vw i2 i3 h23).mono hf2.2 hf3.2)]
            calc (p.d4 + 1) ^ 3 = (p.d4 + 1) * (p.d4 + 1) * (p.d4 + 1) := by ring
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hf1.1 hf2.1) hf3.1
          have hRk_sp : (p.d4 + 1) ^ 3 ≤ sparsity (R' k) := by
            rw [hR_eq k]
            exact hR_sp_aux k j1 j2 j3 c.l1.2 c.l2.2 c.l3.2 hj12 hj13 hj23
              (by rw [hj1_eq]; exact hfalse.1.1)
              (by rw [hj2_eq]; exact hfalse.1.2)
              (by rw [hj3_eq]; exact hfalse.2)
          have hsingle : sparsity (R' k) ≤ ∑ r ∈ Finset.range ψ.clauses.length, sparsity (R' r) :=
            Finset.single_le_sum (f := fun r ↦ sparsity (R' r))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
          have hR_sum_ge : (p.d4 + 1) ^ 3 ≤
              ∑ r ∈ Finset.range ψ.clauses.length, sparsity (R' r) := hRk_sp.trans hsingle
          rw [hsp_eq]
          omega

end AnyFieldReduction

end Papers.lipics_icalp_2024_16
