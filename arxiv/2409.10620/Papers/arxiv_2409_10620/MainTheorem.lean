module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10620.Relations
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

import Papers.arxiv_2409_10620.EdgeTripleFiveCounts
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomial Coefficient $c_6$, Theorem 2, and Conjecture

This module completes the main results of Reimbay Reimbayev, *"The Lower Bound for Number of
Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"*
(`arXiv:2409.10620v1`).

## Main declarations

- `srgCharpolySixBinomial`, `srgCharpolySixBinomial_def`: the binomial formula for $c_6$ in terms of
  the non-trivial eigenvalues $\lambda_1, \lambda_2$ and their multiplicities $r_1, r_2$
  (line 368), together with its definitional unfolding lemma.
- `IsUniqueTriangleQuad.charpoly_coeff_six_eq_binomial`: proof that $c_6$ equals
  `srgCharpolySixBinomial`.
- `srgCharpolySixClosedForm`, `srgCharpolySixClosedForm_def`: the closed-form polynomial formula
  $c_6 = -\frac{1}{576} n k (k - 2)(3k^5 + 6k^4 - 84k^3 + 116k^2 + 124k - 240)$ (line 395) and
  its definitional unfolding lemma, equated with the binomial expansion
  (`srgCharpolySixBinomial_eq_closedForm`) and verified on all five parameter pairs of Table 3
  via both closed-form (`table3_checks`) and binomial (`table3_binomial_checks`) formulas as well
  as directly on `paley9` (`charpoly_coeff_six_paley9`).
- `IsUniqueTriangleQuad.charpoly_coeff_six_closed_form`: proof of the closed-form $c_6$ via the
  polynomial differential identity for $(x - \lambda_1)^{r_1}(x - \lambda_2)^{r_2}$.
- `IsUniqueTriangleQuad.polyCount_six_eq_lowerBound_add_fig6Count_two`:
  $p_6 = \frac{1}{12} n k (k - 2)(2k^2 - 21k + 53) + n_3$ (line 397).
- `IsUniqueTriangleQuad.hexagonLowerBound`, `hexagonLowerBound_of_isSRGWith`: **Theorem 2**
  (line 401), $p_6 \ge \frac{1}{12} n k (k - 2)(2k^2 - 21k + 53)$.
- `IsUniqueTriangleQuad.polyCount_six_eq_lowerBound_iff_fig6Count_two_eq_zero`,
  `IsUniqueTriangleQuad.fig6Count_two_eq_zero_iff`: equality holds iff $n_3 = 0$ (Makhnev's
  condition: any two disjoint triangles joined by two edges are joined by the third, line 410).
- `HexagonLowerBoundConjecture`: the paper's concluding **Conjecture** (line 412), its
  equivalence with the Conditions I--II formulation and with $n_3 = 0$, and equality
  verification on $K_3$ and the Paley graph on 9 vertices.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Binomial $c_6$ formula (line 368): `srgCharpolySixBinomial`,
    `IsUniqueTriangleQuad.charpoly_coeff_six_eq_binomial`.
  - Table 3 (lines 374--386): `table3_checks`, `table3_binomial_checks`,
    `charpoly_coeff_six_paley9`.
  - Closed-form $c_6$ formula (line 395): `srgCharpolySixClosedForm`,
    `srgCharpolySixBinomial_eq_closedForm`,
    `IsUniqueTriangleQuad.charpoly_coeff_six_closed_form`.
  - Exact identity $n_{12} = \frac{1}{12}nk(k-2)(2k^2-21k+53) + n_3$ (line 397):
    `IsUniqueTriangleQuad.polyCount_six_eq_lowerBound_add_fig6Count_two`.
  - Theorem 2 (lines 400--402): `IsUniqueTriangleQuad.hexagonLowerBound`,
    `hexagonLowerBound_of_isSRGWith`.
  - Conjecture & Makhnev's condition (lines 410--415): `HexagonLowerBoundConjecture`,
    `IsUniqueTriangleQuad.polyCount_six_eq_lowerBound_iff_fig6Count_two_eq_zero`,
    `IsUniqueTriangleQuad.fig6Count_two_eq_zero_iff`,
    `hexagonLowerBoundConjecture_iff_isUniqueTriangleQuad`,
    `hexagonLowerBoundConjecture_iff_fig6Count_two_eq_zero`,
    `polyCount_six_completeGraph_three_eq_lowerBound`, `polyCount_six_paley9`,
    `polyCount_six_paley9_eq_lowerBound`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph Polynomial

section CharpolyCoefficientSix

/-- The binomial expansion of $c_6$ in terms of the non-trivial eigenvalues $\lambda_1, \lambda_2$
and their multiplicities $r_1, r_2$ (`arXiv:2409.10620v1`, line 368). -/
noncomputable def srgCharpolySixBinomial (k r₁ r₂ : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  (k : ℝ) * ∑ i ∈ Finset.range 6,
    (Nat.choose r₁ (5 - i) : ℝ) * (Nat.choose r₂ i : ℝ) * lam₁ ^ (5 - i) * lam₂ ^ i +
  ∑ i ∈ Finset.range 7,
    (Nat.choose r₁ (6 - i) : ℝ) * (Nat.choose r₂ i : ℝ) * lam₁ ^ (6 - i) * lam₂ ^ i

/-- Definitional unfolding of `srgCharpolySixBinomial`. -/
theorem srgCharpolySixBinomial_def (k r₁ r₂ : ℕ) (lam₁ lam₂ : ℝ) :
    srgCharpolySixBinomial k r₁ r₂ lam₁ lam₂ =
      (k : ℝ) * ∑ i ∈ Finset.range 6,
        (Nat.choose r₁ (5 - i) : ℝ) * (Nat.choose r₂ i : ℝ) * lam₁ ^ (5 - i) * lam₂ ^ i +
      ∑ i ∈ Finset.range 7,
        (Nat.choose r₁ (6 - i) : ℝ) * (Nat.choose r₂ i : ℝ) * lam₁ ^ (6 - i) * lam₂ ^ i := by
  unfold srgCharpolySixBinomial; rfl

/-- The closed-form polynomial expression for $c_6$ in terms of $n$ and $k$
(`arXiv:2409.10620v1`, line 395). -/
noncomputable def srgCharpolySixClosedForm (n k : ℝ) : ℝ :=
  -(1 / 576 : ℝ) * n * k * (k - 2) *
    (3 * k ^ 5 + 6 * k ^ 4 - 84 * k ^ 3 + 116 * k ^ 2 + 124 * k - 240)

/-- Definitional unfolding of `srgCharpolySixClosedForm`. -/
theorem srgCharpolySixClosedForm_def (n k : ℝ) :
    srgCharpolySixClosedForm n k =
      -(1 / 576 : ℝ) * n * k * (k - 2) *
        (3 * k ^ 5 + 6 * k ^ 4 - 84 * k ^ 3 + 116 * k ^ 2 + 124 * k - 240) := by
  unfold srgCharpolySixClosedForm; rfl

/-- Verification of all five entries of Table 3 (`arXiv:2409.10620v1`, lines 374--386) from
`srgCharpolySixClosedForm`. -/
theorem table3_checks :
    srgCharpolySixClosedForm 9 4 = -168 ∧
    srgCharpolySixClosedForm 99 14 = -47288703 ∧
    srgCharpolySixClosedForm 243 22 = -2975686065 ∧
    srgCharpolySixClosedForm 6273 112 = -7204770339625320 ∧
    srgCharpolySixClosedForm 494019 994 = -2466795174682153663896408 := by
  unfold srgCharpolySixClosedForm
  norm_num

private lemma natDegree_X_sub_C_pow (c : ℝ) (r : ℕ) :
    ((X - C c) ^ r).natDegree = r := by
  rw [(Polynomial.monic_X_sub_C c).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma coeff_X_sub_C_pow (c : ℝ) (r j : ℕ) (hj : j ≤ r) :
    ((X - C c) ^ r).coeff (r - j) = (-c) ^ j * (Nat.choose r j : ℝ) := by
  rw [sub_eq_add_neg, ← map_neg C c, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m : ℕ,
      (X ^ m * C (-c) ^ (r - m) * (Nat.choose r m : ℝ[X])).coeff (r - j) =
        if m = r - j then (-c) ^ (r - m) * (Nat.choose r m : ℝ) else 0 := fun m ↦ by
    have heq : X ^ m * C (-c) ^ (r - m) * (Nat.choose r m : ℝ[X]) =
        C ((-c) ^ (r - m) * (Nat.choose r m : ℝ)) * X ^ m := by
      rw [← C_pow, ← map_natCast C, map_mul]
      ring
    simp only [heq, Polynomial.coeff_C_mul_X_pow, eq_comm (a := r - j)]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (r - j)]
  · simp [Nat.sub_sub_self hj, Nat.choose_symm hj]
  · intro m _ hne
    simp [hne]
  · intro hnot
    exfalso; apply hnot; rw [Finset.mem_range]; omega

private lemma coeff_prod_X_sub_C_pow (lam₁ lam₂ : ℝ) (r₁ r₂ m : ℕ)
    (hm : m ≤ r₁ + r₂) :
    (((X - C lam₁) ^ r₁ * (X - C lam₂) ^ r₂)).coeff (r₁ + r₂ - m) =
      (-1 : ℝ) ^ m * ∑ i ∈ Finset.range (m + 1),
        (Nat.choose r₁ (m - i) : ℝ) * (Nat.choose r₂ i : ℝ) * lam₁ ^ (m - i) * lam₂ ^ i := by
  rw [Polynomial.coeff_mul]
  have hreindex :
      (∑ i ∈ Finset.range (m + 1),
        if i ≤ r₂ ∧ m - i ≤ r₁ then
          ((X - C lam₁) ^ r₁).coeff (r₁ - (m - i)) * ((X - C lam₂) ^ r₂).coeff (r₂ - i)
        else 0) =
      ∑ p ∈ Finset.antidiagonal (r₁ + r₂ - m),
        ((X - C lam₁) ^ r₁).coeff p.1 * ((X - C lam₂) ^ r₂).coeff p.2 := by
    refine Finset.sum_bij_ne_zero (fun i _ _ ↦ (r₁ - (m - i), r₂ - i)) ?_ ?_ ?_ ?_
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      have hcond : i ≤ r₂ ∧ m - i ≤ r₁ := by
        by_contra hnot
        simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hne
      rw [Finset.mem_antidiagonal]
      omega
    · intro i₁ _ hne₁ i₂ _ hne₂ hEq
      have hc1 : i₁ ≤ r₂ ∧ m - i₁ ≤ r₁ := by
        by_contra h; simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hne₁
      have hc2 : i₂ ≤ r₂ ∧ m - i₂ ≤ r₁ := by
        by_contra h; simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hne₂
      have hsnd := (Prod.mk.inj hEq).2
      omega
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≤ r₁ := by
        by_contra hlt
        have hdeg : ((X - C lam₁) ^ r₁).natDegree < p.1 := by
          rw [natDegree_X_sub_C_pow]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul] at hne
        exact hne rfl
      have hp2 : p.2 ≤ r₂ := by
        by_contra hlt
        have hdeg : ((X - C lam₂) ^ r₂).natDegree < p.2 := by
          rw [natDegree_X_sub_C_pow]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero] at hne
        exact hne rfl
      refine ⟨r₂ - p.2, Finset.mem_range.mpr (by omega), ?_, Prod.ext (by omega) (by omega)⟩
      have hcond : r₂ - p.2 ≤ r₂ ∧ m - (r₂ - p.2) ≤ r₁ := ⟨by omega, by omega⟩
      have he1 : r₁ - (m - (r₂ - p.2)) = p.1 := by omega
      have he2 : r₂ - (r₂ - p.2) = p.2 := by omega
      simp only [hcond, and_self, ↓reduceIte, he1, he2]
      exact hne
    · intro i _ hne
      have hcond : i ≤ r₂ ∧ m - i ≤ r₁ := by
        by_contra h; simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hne
      simp only [hcond, and_self, ↓reduceIte]
  rw [← hreindex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  by_cases hcond : i ≤ r₂ ∧ m - i ≤ r₁
  · simp only [hcond, and_self, ↓reduceIte]
    rw [coeff_X_sub_C_pow lam₁ r₁ (m - i) hcond.2, coeff_X_sub_C_pow lam₂ r₂ i hcond.1]
    have hpow : (-lam₁) ^ (m - i) * (-lam₂) ^ i = (-1 : ℝ) ^ m * (lam₁ ^ (m - i) * lam₂ ^ i) := by
      rw [neg_eq_neg_one_mul lam₁, neg_eq_neg_one_mul lam₂, mul_pow, mul_pow]
      have h1m : (-1 : ℝ) ^ (m - i) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ m)]
      calc
        (-1 : ℝ) ^ (m - i) * lam₁ ^ (m - i) * ((-1 : ℝ) ^ i * lam₂ ^ i)
          = ((-1 : ℝ) ^ (m - i) * (-1 : ℝ) ^ i) * (lam₁ ^ (m - i) * lam₂ ^ i) := by ring
        _ = (-1 : ℝ) ^ m * (lam₁ ^ (m - i) * lam₂ ^ i) := by rw [h1m]
    calc
      (-lam₁) ^ (m - i) * (Nat.choose r₁ (m - i) : ℝ) * ((-lam₂) ^ i * (Nat.choose r₂ i : ℝ))
        = ((-lam₁) ^ (m - i) * (-lam₂) ^ i) *
            ((Nat.choose r₁ (m - i) : ℝ) * (Nat.choose r₂ i : ℝ)) := by ring
      _ = (-1 : ℝ) ^ m * ((Nat.choose r₁ (m - i) : ℝ) * (Nat.choose r₂ i : ℝ) *
            lam₁ ^ (m - i) * lam₂ ^ i) := by rw [hpow]; ring
  · simp only [hcond, ↓reduceIte]
    rcases not_and_or.mp hcond with h2 | h1
    · simp [Nat.choose_eq_zero_of_lt (by omega : r₂ < i)]
    · simp [Nat.choose_eq_zero_of_lt (by omega : r₁ < m - i)]

/-- **Binomial formula for $c_6$** (`arXiv:2409.10620v1`, line 368). -/
theorem IsUniqueTriangleQuad.charpoly_coeff_six_eq_binomial {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (h6 : 6 ≤ Fintype.card V) :
    (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - 6) =
      srgCharpolySixBinomial k
        (G.eigenvalueMultiplicity (srgEigPos k 1 2))
        (G.eigenvalueMultiplicity (srgEigNeg k 1 2))
        (srgEigPos k 1 2) (srgEigNeg k 1 2) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hk2 := hG.two_le_degree_of_nontrivial hreg
  have h2n := hG.two_mul_card_eq_sq_add_two hreg
  have hk4 : 4 ≤ k := by
    by_contra hlt; have : k ≤ 3 := by omega
    nlinarith
  have hn9 : 9 ≤ Fintype.card V := by nlinarith
  have hsrg := hG.isSRGWith hreg
  have hkn : k + 1 < Fintype.card V := by nlinarith
  have h3 := hsrg.hasThreeEigenvalues (by decide) hkn
  have hcp := h3.charpoly_eq
  set r₁ := G.eigenvalueMultiplicity (srgEigPos k 1 2)
  set r₂ := G.eigenvalueMultiplicity (srgEigNeg k 1 2)
  set lam₁ := srgEigPos k 1 2
  set lam₂ := srgEigNeg k 1 2
  have hsum_mult : r₁ + r₂ = Fintype.card V - 1 := by
    have := hsrg.sum_eigenvalueMultiplicity (by decide) hkn
    omega
  let Q : ℝ[X] := (X - C lam₁) ^ r₁ * (X - C lam₂) ^ r₂
  have hcp_Q : (G.adjMatrix ℝ).charpoly = (X - C (k : ℝ)) * Q := by
    simpa [Q, mul_assoc] using hcp
  rw [hcp_Q, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hXQ : (X * Q).coeff (Fintype.card V - 6) = Q.coeff (r₁ + r₂ - 6) := by
    rw [show Fintype.card V - 6 = (r₁ + r₂ - 6) + 1 by omega, Polynomial.coeff_X_mul]
  rw [hXQ, show Fintype.card V - 6 = r₁ + r₂ - 5 by omega,
    coeff_prod_X_sub_C_pow lam₁ lam₂ r₁ r₂ 6 (by omega),
    coeff_prod_X_sub_C_pow lam₁ lam₂ r₁ r₂ 5 (by omega)]
  unfold srgCharpolySixBinomial
  norm_num
  ring

/-- Polynomial differential equation for $Q(x) = (x - \lambda_1)^{r_1}(x - \lambda_2)^{r_2}$ and
its closed-form coefficient extraction (`arXiv:2409.10620v1`, line 395). -/
private lemma prod_X_sub_C_pow_coeff_six_closed_form {n k : ℝ} {r₁ r₂ : ℕ} {lam₁ lam₂ : ℝ}
    (hn9 : 9 ≤ n) (hr_sum : (r₁ : ℝ) + (r₂ : ℝ) = n - 1)
    (hr_trace : (r₁ : ℝ) * lam₁ + (r₂ : ℝ) * lam₂ = -k)
    (hlam_sum : lam₁ + lam₂ = -1) (hlam_prod : lam₁ * lam₂ = -(k - 2))
    (h2n : 2 * n = k ^ 2 + 2) :
    let Q : ℝ[X] := (X - C lam₁) ^ r₁ * (X - C lam₂) ^ r₂
    Q.coeff (r₁ + r₂ - 6) - k * Q.coeff (r₁ + r₂ - 5) =
      srgCharpolySixClosedForm n k := by
  intro Q
  have hquad : (X - C lam₁) * (X - C lam₂) = X ^ 2 + X - C (k - 2) := by
    have hexp : (X - C lam₁) * (X - C lam₂) =
        X ^ 2 - C (lam₁ + lam₂) * X + C (lam₁ * lam₂) := by
      simp only [map_add, map_mul]
      ring
    rw [hexp, hlam_sum, hlam_prod]
    simp only [map_neg, map_sub, map_one, map_ofNat]
    ring
  have hode : (X ^ 2 + X - C (k - 2)) * Q.derivative =
      (C (n - 1) * X + C (n - 1 - k)) * Q := by
    rw [← hquad]
    have hderiv : Q.derivative =
        C (r₁ : ℝ) * (X - C lam₁) ^ (r₁ - 1) * (X - C lam₂) ^ r₂ +
        (X - C lam₁) ^ r₁ * (C (r₂ : ℝ) * (X - C lam₂) ^ (r₂ - 1)) := by
      dsimp only [Q]
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow,
        Polynomial.derivative_X_sub_C_pow]
    have hterm1 : (X - C lam₁) * (X - C lam₂) *
        (C (r₁ : ℝ) * (X - C lam₁) ^ (r₁ - 1) * (X - C lam₂) ^ r₂) =
        C (r₁ : ℝ) * (X - C lam₂) * Q := by
      rcases eq_or_ne r₁ 0 with rfl | hr1
      · simp
      · have hpow1 : (X - C lam₁) * (X - C lam₁) ^ (r₁ - 1) = (X - C lam₁) ^ r₁ := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr1)]
        calc
          (X - C lam₁) * (X - C lam₂) *
              (C (r₁ : ℝ) * (X - C lam₁) ^ (r₁ - 1) * (X - C lam₂) ^ r₂)
            = C (r₁ : ℝ) * (X - C lam₂) *
                (((X - C lam₁) * (X - C lam₁) ^ (r₁ - 1)) * (X - C lam₂) ^ r₂) := by ring
          _ = C (r₁ : ℝ) * (X - C lam₂) * Q := by rw [hpow1]
    have hterm2 : (X - C lam₁) * (X - C lam₂) *
        ((X - C lam₁) ^ r₁ * (C (r₂ : ℝ) * (X - C lam₂) ^ (r₂ - 1))) =
        C (r₂ : ℝ) * (X - C lam₁) * Q := by
      rcases eq_or_ne r₂ 0 with rfl | hr2
      · simp
      · have hpow2 : (X - C lam₂) * (X - C lam₂) ^ (r₂ - 1) = (X - C lam₂) ^ r₂ := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr2)]
        calc
          (X - C lam₁) * (X - C lam₂) *
              ((X - C lam₁) ^ r₁ * (C (r₂ : ℝ) * (X - C lam₂) ^ (r₂ - 1)))
            = C (r₂ : ℝ) * (X - C lam₁) *
                ((X - C lam₁) ^ r₁ * ((X - C lam₂) * (X - C lam₂) ^ (r₂ - 1))) := by ring
          _ = C (r₂ : ℝ) * (X - C lam₁) * Q := by rw [hpow2]
    have hlin : C (r₁ : ℝ) * (X - C lam₂) + C (r₂ : ℝ) * (X - C lam₁) =
        C (n - 1) * X + C (n - 1 - k) := by
      have hcross : (r₁ : ℝ) * lam₂ + (r₂ : ℝ) * lam₁ = k + 1 - n := by
        linear_combination (lam₁ + lam₂) * hr_sum + (n - 1) * hlam_sum - hr_trace
      have hexp : C (r₁ : ℝ) * (X - C lam₂) + C (r₂ : ℝ) * (X - C lam₁) =
          C ((r₁ : ℝ) + (r₂ : ℝ)) * X - C ((r₁ : ℝ) * lam₂ + (r₂ : ℝ) * lam₁) := by
        simp only [map_add, map_mul]
        ring
      rw [hexp, hr_sum, hcross]
      simp only [map_sub, map_add, map_one]
      ring
    rw [hderiv, mul_add, hterm1, hterm2, ← add_mul, hlin]
  let d := r₁ + r₂
  have hd_real : (d : ℝ) = n - 1 := by
    dsimp only [d]; push_cast; exact hr_sum
  have hd8 : 8 ≤ d := by
    have h8 : (8 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast h8
  have hdegQ : Q.natDegree = d := by
    rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C lam₁).pow r₁).ne_zero
      ((Polynomial.monic_X_sub_C lam₂).pow r₂).ne_zero,
      natDegree_X_sub_C_pow, natDegree_X_sub_C_pow]
  have hq0 : Q.coeff d = 1 := by
    have hmon : Q.Monic := (Polynomial.monic_X_sub_C lam₁).pow r₁ |>.mul
      ((Polynomial.monic_X_sub_C lam₂).pow r₂)
    rw [← hdegQ]; exact hmon.leadingCoeff
  have hq_gt : ∀ m > d, Q.coeff m = 0 := by
    intro m hm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hrec : ∀ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
      (j : ℝ) * Q.coeff (d - j) =
        (k + 1 - (j : ℝ)) * Q.coeff (d - j + 1) -
          (k - 2) * (n - (j : ℝ) + 1) * Q.coeff (d - j + 2) := by
    intro j hj
    have hj_bounds : 1 ≤ j ∧ j ≤ 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (d - j + 1)) hode
    have hcond : 2 ≤ d - j + 1 := by omega
    simp only [sub_mul, add_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul', hcond, ↓reduceIte, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_derivative] at hcoeff
    have hmulX : (C (n - 1) * X * Q).coeff (d - j + 1) =
        (n - 1) * Q.coeff (d - j) := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have hidxB : d - j + 1 - 2 = d - j - 1 := by omega
    have hidxA : d - j - 1 + 1 = d - j := by omega
    have hidxC : d - j + 1 + 1 = d - j + 2 := by omega
    rw [hmulX, hidxB, hidxA, hidxC] at hcoeff
    have hcast1 : ((d - j - 1 : ℕ) : ℝ) + 1 = n - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d - j), Nat.cast_sub (by omega : j ≤ d), hd_real]
      push_cast; ring
    have hcast2 : ((d - j : ℕ) : ℝ) + 1 = n - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ d), hd_real]; ring
    have hcast3 : ((d - j + 1 : ℕ) : ℝ) + 1 = n - (j : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : j ≤ d), hd_real]
      push_cast; ring
    rw [hcast1, hcast2, hcast3] at hcoeff
    linear_combination -hcoeff
  have h1 := hrec 1 (by simp)
  have h2 := hrec 2 (by simp)
  have h3 := hrec 3 (by simp)
  have h4 := hrec 4 (by simp)
  have h5 := hrec 5 (by simp)
  have h6 := hrec 6 (by simp)
  have hd_sub1 : d - 1 + 1 = d := by omega
  have hd_sub1_2 : d - 1 + 2 = d + 1 := by omega
  have hd_sub2 : d - 2 + 1 = d - 1 := by omega
  have hd_sub2_2 : d - 2 + 2 = d := by omega
  have hd_sub3 : d - 3 + 1 = d - 2 := by omega
  have hd_sub3_2 : d - 3 + 2 = d - 1 := by omega
  have hd_sub4 : d - 4 + 1 = d - 3 := by omega
  have hd_sub4_2 : d - 4 + 2 = d - 2 := by omega
  have hd_sub5 : d - 5 + 1 = d - 4 := by omega
  have hd_sub5_2 : d - 5 + 2 = d - 3 := by omega
  have hd_sub6 : d - 6 + 1 = d - 5 := by omega
  have hd_sub6_2 : d - 6 + 2 = d - 4 := by omega
  rw [hd_sub1, hd_sub1_2, hq0, hq_gt (d + 1) (by omega)] at h1
  rw [hd_sub2, hd_sub2_2, hq0] at h2
  rw [hd_sub3, hd_sub3_2] at h3
  rw [hd_sub4, hd_sub4_2] at h4
  rw [hd_sub5, hd_sub5_2] at h5
  rw [hd_sub6, hd_sub6_2] at h6
  norm_num at h1 h2 h3 h4 h5 h6
  unfold srgCharpolySixClosedForm
  set q1 := Q.coeff (d - 1)
  set q2 := Q.coeff (d - 2)
  set q3 := Q.coeff (d - 3)
  set q4 := Q.coeff (d - 4)
  set q5 := Q.coeff (d - 5)
  set q6 := Q.coeff (d - 6)
  have hq1_val : q1 = k := by linarith
  have hq2_val : 2 * q2 = (k - 1) * k - (k - 2) * (n - 1) := by rw [hq1_val] at h2; linarith
  have hq3_val : 6 * q3 = (k - 2) * (2 * q2) - 2 * (k - 2) * (n - 2) * k := by
    rw [hq1_val] at h3; linarith
  have hq4_val : 24 * q4 = (k - 3) * (6 * q3) - 3 * (k - 2) * (n - 3) * (2 * q2) := by linarith
  have hq5_val : 120 * q5 = (k - 4) * (24 * q4) - 4 * (k - 2) * (n - 4) * (6 * q3) := by linarith
  have hq6_val : 720 * q6 = (k - 5) * (120 * q5) - 5 * (k - 2) * (n - 5) * (24 * q4) := by
    linarith
  have hc6_scaled : 720 * (q6 - k * q5) = 720 * q6 - 6 * k * (120 * q5) := by ring
  rw [hq6_val, hq5_val, hq4_val, hq3_val, hq2_val] at hc6_scaled
  have hpoly : 720 * (q6 - k * q5) =
      720 * (-(1 / 576 : ℝ) * n * k * (k - 2) *
        (3 * k ^ 5 + 6 * k ^ 4 - 84 * k ^ 3 + 116 * k ^ 2 + 124 * k - 240)) := by
    rw [hc6_scaled]
    have hn_eq : n = (k ^ 2 + 2) / 2 := by linarith
    rw [hn_eq]
    ring
  linarith

/-- Equivalence between the binomial expansion `srgCharpolySixBinomial` and the closed-form
polynomial `srgCharpolySixClosedForm` under the spectral parameter relations of Proposition 2
and `arXiv:2409.10620v1`, lines 391--393. -/
theorem srgCharpolySixBinomial_eq_closedForm {n : ℝ} {k r₁ r₂ : ℕ} {lam₁ lam₂ : ℝ}
    (hn9 : 9 ≤ n) (hr_sum : (r₁ : ℝ) + (r₂ : ℝ) = n - 1)
    (hr_trace : (r₁ : ℝ) * lam₁ + (r₂ : ℝ) * lam₂ = -(k : ℝ))
    (hlam_sum : lam₁ + lam₂ = -1) (hlam_prod : lam₁ * lam₂ = -((k : ℝ) - 2))
    (h2n : 2 * n = (k : ℝ) ^ 2 + 2) :
    srgCharpolySixBinomial k r₁ r₂ lam₁ lam₂ = srgCharpolySixClosedForm n (k : ℝ) := by
  have hd6 : 6 ≤ r₁ + r₂ := by
    have h8 : (8 : ℝ) ≤ ((r₁ + r₂ : ℕ) : ℝ) := by push_cast; linarith
    have h8' : 8 ≤ r₁ + r₂ := by exact_mod_cast h8
    omega
  have hclosed := prod_X_sub_C_pow_coeff_six_closed_form hn9 hr_sum hr_trace
    hlam_sum hlam_prod h2n
  dsimp only at hclosed
  rw [coeff_prod_X_sub_C_pow lam₁ lam₂ r₁ r₂ 6 hd6,
    coeff_prod_X_sub_C_pow lam₁ lam₂ r₁ r₂ 5 (by omega)] at hclosed
  rw [← hclosed]
  unfold srgCharpolySixBinomial
  norm_num
  ring

/-- Verification of all five entries of Table 3 (`arXiv:2409.10620v1`, lines 374--386) from
the binomial expansion `srgCharpolySixBinomial` at the corresponding eigenvalue multiplicities
and non-trivial eigenvalues. -/
theorem table3_binomial_checks :
    srgCharpolySixBinomial 4 4 4 1 (-2) = -168 ∧
    srgCharpolySixBinomial 14 54 44 3 (-4) = -47288703 ∧
    srgCharpolySixBinomial 22 132 110 4 (-5) = -2975686065 ∧
    srgCharpolySixBinomial 112 3280 2992 10 (-11) = -7204770339625320 ∧
    srgCharpolySixBinomial 994 250914 243104 31 (-32) = -2466795174682153663896408 := by
  have ⟨h1, h2, h3, h4, h5⟩ := table3_checks
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [srgCharpolySixBinomial_eq_closedForm (n := 9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    simpa using h1
  · rw [srgCharpolySixBinomial_eq_closedForm (n := 99) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    simpa using h2
  · rw [srgCharpolySixBinomial_eq_closedForm (n := 243) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    simpa using h3
  · rw [srgCharpolySixBinomial_eq_closedForm (n := 6273) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    simpa using h4
  · rw [srgCharpolySixBinomial_eq_closedForm (n := 494019) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simpa using h5

/-- **Closed-form formula for $c_6$** (`arXiv:2409.10620v1`, line 395). -/
theorem IsUniqueTriangleQuad.charpoly_coeff_six_closed_form {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (h6 : 6 ≤ Fintype.card V) :
    (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - 6) =
      srgCharpolySixClosedForm (Fintype.card V : ℝ) (k : ℝ) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hk2 := hG.two_le_degree_of_nontrivial hreg
  have h2n := hG.two_mul_card_eq_sq_add_two hreg
  have hk4 : 4 ≤ k := by
    by_contra hlt; have : k ≤ 3 := by omega
    nlinarith
  have hn9 : 9 ≤ Fintype.card V := by nlinarith
  have hsrg := hG.isSRGWith hreg
  have hkn : k + 1 < Fintype.card V := by nlinarith
  have h3 := hsrg.hasThreeEigenvalues (by decide) hkn
  set r₁ := G.eigenvalueMultiplicity (srgEigPos k 1 2)
  set r₂ := G.eigenvalueMultiplicity (srgEigNeg k 1 2)
  set lam₁ := srgEigPos k 1 2
  set lam₂ := srgEigNeg k 1 2
  have hsum_mult : r₁ + r₂ = Fintype.card V - 1 := by
    have := hsrg.sum_eigenvalueMultiplicity (by decide) hkn
    omega
  have hcp_Q : (G.adjMatrix ℝ).charpoly =
      (X - C (k : ℝ)) * ((X - C lam₁) ^ r₁ * (X - C lam₂) ^ r₂) := by
    simpa [mul_assoc] using h3.charpoly_eq
  rw [hcp_Q, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hXQ :
      (X * ((X - C lam₁) ^ r₁ * (X - C lam₂) ^ r₂)).coeff (Fintype.card V - 6) =
        ((X - C lam₁) ^ r₁ * (X - C lam₂) ^ r₂).coeff (r₁ + r₂ - 6) := by
    rw [show Fintype.card V - 6 = (r₁ + r₂ - 6) + 1 by omega, Polynomial.coeff_X_mul]
  rw [hXQ, show Fintype.card V - 6 = r₁ + r₂ - 5 by omega]
  have hsum_mult_real : (r₁ : ℝ) + (r₂ : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have h1 : ((r₁ + r₂ : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_mult
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at h1
    push_cast at h1; exact h1
  have htrace_real : (r₁ : ℝ) * lam₁ + (r₂ : ℝ) * lam₂ = -(k : ℝ) := by
    linarith [hsrg.trace_eigenvalueMultiplicity_eq (by decide) hkn]
  have heig_sum : lam₁ + lam₂ = -1 := by
    rw [show lam₁ + lam₂ = srgEigPos k 1 2 + srgEigNeg k 1 2 from rfl,
      srgEigPos_add_srgEigNeg]
    norm_num
  have heig_prod : lam₁ * lam₂ = -((k : ℝ) - 2) := by
    rw [show lam₁ * lam₂ = srgEigPos k 1 2 * srgEigNeg k 1 2 from rfl,
      srgEigPos_mul_srgEigNeg (hsrg.srgDiscriminant_pos (by decide) hkn).le]
    norm_num
  have h2n_real : 2 * (Fintype.card V : ℝ) = (k : ℝ) ^ 2 + 2 := by exact_mod_cast h2n
  have hn9_real : (9 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn9
  exact prod_X_sub_C_pow_coeff_six_closed_form hn9_real hsum_mult_real htrace_real
    heig_sum heig_prod h2n_real

end CharpolyCoefficientSix

section MainTheoremAndConjecture

variable {V : Type*}

private lemma choose_two_mul_two (m : ℕ) : Nat.choose m 2 * 2 = m * (m - 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases m with _ | m
    · decide
    · rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma choose_three_mul_six (m : ℕ) :
    Nat.choose m 3 * 6 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases m with _ | _ | m
    · decide
    · decide
    · rw [Nat.choose_succ_succ]
      change ((m + 2).choose 2 + (m + 2).choose 3) * 6 = _
      rw [add_mul, show (m + 2).choose 2 * 6 = 3 * ((m + 2).choose 2 * 2) from by ring,
        choose_two_mul_two, ih]
      rw [show m + 1 + 1 + 1 - 1 = m + 2 by omega,
        show m + 1 + 1 + 1 - 2 = m + 1 by omega,
        show m + 1 + 1 - 1 = m + 1 by omega,
        show m + 1 + 1 - 2 = m by omega]
      ring

/-- **Exact hexagon identity** (`arXiv:2409.10620v1`, line 397): for any nonempty finite graph `G`
satisfying Conditions I--II and regular of degree `k`,
$$p_6 = \frac{1}{12} n k (k - 2)(2k^2 - 21k + 53) + n_3.$$ -/
theorem IsUniqueTriangleQuad.polyCount_six_eq_lowerBound_add_fig6Count_two
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (polyCount G 6 : ℝ) =
      (1 / 12 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
        (2 * (k : ℝ) ^ 2 - 21 * (k : ℝ) + 53) +
      (fig6Count G 2 : ℝ) := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hn1 : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨v₀, fun x ↦ Subsingleton.elim x v₀⟩
    have hk0 : k = 0 := by
      have hdeg := hreg v₀
      have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
      omega
    have hp0 : polyCount G 6 = 0 := by
      rw [polyCount_def]; exact inducedSubgraphCount_eq_zero_of_lt (cycleGraph 6) G (by simp; omega)
    have hn3_0 : fig6Count G 2 = 0 := by
      rw [fig6Count_def]; exact inducedSubgraphCount_eq_zero_of_lt (fig6Graph 2) G (by simp; omega)
    simp [hp0, hn3_0, hk0]
  have hk2 := hG.two_le_degree_of_nontrivial hreg
  have h2n := hG.two_mul_card_eq_sq_add_two hreg
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · -- Base case `k = 2`: `n = 3`, so `p_6 = 0`, `n_3 = 0`, and `k - 2 = 0`.
    have hn3 : Fintype.card V = 3 := by omega
    have hp0 : polyCount G 6 = 0 := by
      rw [polyCount_def]; exact inducedSubgraphCount_eq_zero_of_lt (cycleGraph 6) G (by simp; omega)
    have hn3_0 : fig6Count G 2 = 0 := by
      rw [fig6Count_def]; exact inducedSubgraphCount_eq_zero_of_lt (fig6Graph 2) G (by simp; omega)
    simp [hp0, hn3_0]
  · -- General case `k ≥ 3` (`k ≥ 4`, hence `n ≥ 9 ≥ 6`):
    have hn6 : 6 ≤ Fintype.card V := by nlinarith
    rw [hG.polyCount_six_eq_charpoly_add_fig6Count_two hreg hn6,
      hG.charpoly_coeff_six_closed_form hreg hn6]
    have he4 := hG.six_mul_card_edgeTriplesOnLeFour_real hreg
    have he5 := hG.eight_mul_card_edgeTriplesOnFive_real hreg
    have hedges2 : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hreg_sum : ∑ v : V, G.degree v = Fintype.card V * k := by simp [hreg.degree_eq]
      have : 2 * G.edgeFinset.card = Fintype.card V * k := by linarith
      exact_mod_cast this
    have hchoose3 : 6 * (Nat.choose G.edgeFinset.card 3 : ℝ) =
        (G.edgeFinset.card : ℝ) * ((G.edgeFinset.card : ℝ) - 1) *
          ((G.edgeFinset.card : ℝ) - 2) := by
      have hge3 : 3 ≤ G.edgeFinset.card := by
        have : 6 ≤ 2 * G.edgeFinset.card := by
          have : 2 * G.edgeFinset.card = Fintype.card V * k := by
            have hsum := G.sum_degrees_eq_twice_card_edges
            have hreg_sum : ∑ v : V, G.degree v = Fintype.card V * k := by simp [hreg.degree_eq]
            linarith
          nlinarith
        omega
      have hnat := choose_three_mul_six G.edgeFinset.card
      have hreal : ((Nat.choose G.edgeFinset.card 3 * 6 : ℕ) : ℝ) =
          ((G.edgeFinset.card * (G.edgeFinset.card - 1) * (G.edgeFinset.card - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ G.edgeFinset.card),
        Nat.cast_sub (by omega : 2 ≤ G.edgeFinset.card)] at hreal
      push_cast at hreal; linarith
    have h2n_real : 2 * (Fintype.card V : ℝ) = (k : ℝ) ^ 2 + 2 := by exact_mod_cast h2n
    unfold srgCharpolySixClosedForm
    set n : ℝ := (Fintype.card V : ℝ)
    set kr : ℝ := (k : ℝ)
    set E : ℝ := (G.edgeFinset.card : ℝ)
    set C3 : ℝ := (Nat.choose G.edgeFinset.card 3 : ℝ)
    set E4 : ℝ := ((edgeTriplesOnLeFour G).card : ℝ)
    set E5 : ℝ := ((edgeTriplesOnFive G).card : ℝ)
    have hC3_val : C3 = n * kr * (n * kr - 2) * (n * kr - 4) / 48 := by
      have h1 : 48 * C3 = 8 * (6 * C3) := by ring
      rw [hchoose3] at h1
      have h2 : 8 * (E * (E - 1) * (E - 2)) = (2 * E) * (2 * E - 2) * (2 * E - 4) := by ring
      rw [hedges2] at h2
      linarith
    have hE4_val : E4 = n * kr * (4 * kr ^ 2 - 9 * kr + 3) / 6 := by linarith
    have hE5_val : E5 = n * kr * (kr - 2) * (kr ^ 3 + kr ^ 2 - 8 * kr + 2) / 8 := by linarith
    have hn_val : n = (kr ^ 2 + 2) / 2 := by linarith
    rw [hC3_val, hE4_val, hE5_val, hn_val]
    ring

/-- **Theorem 2** (`arXiv:2409.10620v1`, lines 400--402): for any nonempty finite graph `G`
satisfying Conditions I--II and regular of degree `k`, the number of induced hexagons $p_6$ is at
least $\frac{1}{12} n k (k - 2)(2k^2 - 21k + 53)$. -/
theorem IsUniqueTriangleQuad.hexagonLowerBound
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (1 / 12 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
        (2 * (k : ℝ) ^ 2 - 21 * (k : ℝ) + 53) ≤
      (polyCount G 6 : ℝ) := by
  rw [hG.polyCount_six_eq_lowerBound_add_fig6Count_two hreg]
  have hn3_nonneg : (0 : ℝ) ≤ (fig6Count G 2 : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Theorem 2** stated directly for a finite strongly regular graph `G.IsSRGWith n k 1 2`. -/
theorem hexagonLowerBound_of_isSRGWith
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hsrg : G.IsSRGWith n k 1 2) :
    (1 / 12 : ℝ) * (n : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
        (2 * (k : ℝ) ^ 2 - 21 * (k : ℝ) + 53) ≤
      (polyCount G 6 : ℝ) := by
  rcases isEmpty_or_nonempty V with hEmp | hNe
  · have hn0 : n = 0 := hsrg.card.symm.trans (Fintype.card_eq_zero)
    have hp0 : (0 : ℝ) ≤ (polyCount G 6 : ℝ) := Nat.cast_nonneg _
    simp [hn0]
  · have hG : IsUniqueTriangleQuad G :=
      isUniqueTriangleQuad_iff_card_commonNeighbors.mpr
        ⟨fun _ _ h ↦ hsrg.of_adj _ _ h, fun _ _ hne hna ↦ hsrg.of_not_adj hne hna⟩
    simpa [hsrg.card] using hG.hexagonLowerBound hsrg.regular

/-- Equality in Theorem 2 holds for a given graph `G` if and only if $n_3 = 0$
(`arXiv:2409.10620v1`, line 410). -/
theorem IsUniqueTriangleQuad.polyCount_six_eq_lowerBound_iff_fig6Count_two_eq_zero
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (polyCount G 6 : ℝ) =
        (1 / 12 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
          (2 * (k : ℝ) ^ 2 - 21 * (k : ℝ) + 53) ↔
      fig6Count G 2 = 0 := by
  rw [hG.polyCount_six_eq_lowerBound_add_fig6Count_two hreg]
  constructor
  · intro hEq
    have hzero : (fig6Count G 2 : ℝ) = 0 := by linarith
    exact_mod_cast hzero
  · intro hn3
    simp [hn3]

private noncomputable def fig6GraphTwoIsoInduce [DecidableEq V] {G : SimpleGraph V}
    {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hae : G.Adj a e) (hbe : G.Adj b e) (hcf : G.Adj c f) (hdf : G.Adj d f)
    (hna_ac : ¬ G.Adj a c) (hna_af : ¬ G.Adj a f) (hna_bd : ¬ G.Adj b d)
    (hna_bf : ¬ G.Adj b f) (hna_ce : ¬ G.Adj c e) (hna_de : ¬ G.Adj d e)
    (hna_ef : ¬ G.Adj e f)
    (hne_ac : a ≠ c) (hne_af : a ≠ f) (hne_bd : b ≠ d) (hne_bf : b ≠ f)
    (hne_ce : c ≠ e) (hne_de : d ≠ e) (hne_ef : e ≠ f) :
    fig6Graph 2 ≃g G.induce (({a, b, c, d, e, f} : Finset V) : Set V) := by
  let S₀ : Finset V := {a, b, c, d, e, f}
  have hne_ab : a ≠ b := hab.ne
  have hne_ad : a ≠ d := hda.ne.symm
  have hne_ae : a ≠ e := hae.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_be : b ≠ e := hbe.ne
  have hne_cd : c ≠ d := hcd.ne
  have hne_cf : c ≠ f := hcf.ne
  have hne_df : d ≠ f := hdf.ne
  let g : Fin 6 ≃ (S₀ : Set V) :=
    { toFun := ![⟨a, by simp [S₀]⟩, ⟨b, by simp [S₀]⟩, ⟨c, by simp [S₀]⟩,
        ⟨d, by simp [S₀]⟩, ⟨e, by simp [S₀]⟩, ⟨f, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = a then 0 else if x.1 = b then 1 else if x.1 = c then 2 else
        if x.1 = d then 3 else if x.1 = e then 4 else 5
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [hne_ab.symm, hne_ac.symm, hne_ad.symm, hne_ae.symm, hne_af.symm,
            hne_bc.symm, hne_bd.symm, hne_be.symm, hne_bf.symm,
            hne_cd.symm, hne_ce.symm, hne_cf.symm, hne_de.symm, hne_df.symm, hne_ef.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hne_ab.symm, hne_ac.symm, hne_ad.symm, hne_ae.symm, hne_af.symm,
            hne_bc.symm, hne_bd.symm, hne_be.symm, hne_bf.symm,
            hne_cd.symm, hne_ce.symm, hne_cf.symm, hne_de.symm, hne_df.symm, hne_ef.symm] }
  change fig6Graph 2 ≃g G.induce (S₀ : Set V)
  refine ⟨g, fun {i j} ↦ ?_⟩
  have hna_ca : ¬ G.Adj c a := fun h ↦ hna_ac h.symm
  have hna_fa : ¬ G.Adj f a := fun h ↦ hna_af h.symm
  have hna_db : ¬ G.Adj d b := fun h ↦ hna_bd h.symm
  have hna_fb : ¬ G.Adj f b := fun h ↦ hna_bf h.symm
  have hna_ec : ¬ G.Adj e c := fun h ↦ hna_ce h.symm
  have hna_ed : ¬ G.Adj e d := fun h ↦ hna_de h.symm
  have hna_fe : ¬ G.Adj f e := fun h ↦ hna_ef h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [g, comap_adj, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hda, hda.symm,
          hae, hae.symm, hbe, hbe.symm, hcf, hcf.symm, hdf, hdf.symm]) (by decide)
    | exact iff_of_false (by
        simp [g, comap_adj, hna_ac, hna_ca, hna_af, hna_fa, hna_bd, hna_db, hna_bf, hna_fb,
          hna_ce, hna_ec, hna_de, hna_ed, hna_ef, hna_fe]) (by decide)

/-- **Makhnev's condition** (`arXiv:2409.10620v1`, line 410): $n_3 = 0$ holds if and only if
every pair of vertex-disjoint triangles connected through two edges is also connected through
the third edge. -/
theorem IsUniqueTriangleQuad.fig6Count_two_eq_zero_iff
    [Fintype V] {G : SimpleGraph V} (hG : IsUniqueTriangleQuad G) :
    fig6Count G 2 = 0 ↔
      ∀ {a b c d e f : V},
        Disjoint ({a, b, e} : Set V) {c, d, f} →
        G.Adj a b → G.Adj a e → G.Adj b e →
        G.Adj c d → G.Adj c f → G.Adj d f →
        G.Adj a d → G.Adj b c →
        G.Adj e f := by
  classical
  constructor
  · intro hn3 a b c d e f hdisj hab hae hbe hcd hcf hdf had hbc
    by_contra hna_ef
    have hdisj_pt : ∀ x ∈ ({a, b, e} : Set V), ∀ y ∈ ({c, d, f} : Set V), x ≠ y := by
      intro x hx y hy hEq
      exact Set.disjoint_left.mp hdisj hx (hEq ▸ hy)
    have hne_ac : a ≠ c := hdisj_pt a (by simp) c (by simp)
    have hne_ad : a ≠ d := hdisj_pt a (by simp) d (by simp)
    have hne_af : a ≠ f := hdisj_pt a (by simp) f (by simp)
    have hne_bc : b ≠ c := hdisj_pt b (by simp) c (by simp)
    have hne_bd : b ≠ d := hdisj_pt b (by simp) d (by simp)
    have hne_bf : b ≠ f := hdisj_pt b (by simp) f (by simp)
    have hne_ec : e ≠ c := hdisj_pt e (by simp) c (by simp)
    have hne_ed : e ≠ d := hdisj_pt e (by simp) d (by simp)
    have hne_ef : e ≠ f := hdisj_pt e (by simp) f (by simp)
    have hna_ac : ¬ G.Adj a c := fun hac ↦
      hne_ec ((hG.uniqueTrianglePartner_eq hab hae hbe).trans
        (hG.uniqueTrianglePartner_eq hab hac hbc).symm)
    have hna_bd : ¬ G.Adj b d := fun hbd ↦
      hne_ed ((hG.uniqueTrianglePartner_eq hab hae hbe).trans
        (hG.uniqueTrianglePartner_eq hab had hbd).symm)
    have hna_af : ¬ G.Adj a f := fun haf ↦
      hne_ac ((hG.uniqueTrianglePartner_eq hdf had.symm haf.symm).trans
        (hG.uniqueTrianglePartner_eq hdf hcd.symm hcf.symm).symm)
    have hna_bf : ¬ G.Adj b f := fun hbf ↦
      hne_bd ((hG.uniqueTrianglePartner_eq hcf hbc.symm hbf.symm).trans
        (hG.uniqueTrianglePartner_eq hcf hcd hdf.symm).symm)
    have hna_ce : ¬ G.Adj c e := fun hce ↦ by
      have hb_cm : b ∈ G.commonNeighbors a c := ⟨hab, hbc.symm⟩
      have hd_cm : d ∈ G.commonNeighbors a c := ⟨had, hcd⟩
      have he_cm : e ∈ G.commonNeighbors a c := ⟨hae, hce⟩
      have hsp := (hG.uniqueQuadPartner_spec hne_ac hna_ac hb_cm).2.2
      have hdb : d = hG.uniqueQuadPartner hne_ac hna_ac hb_cm :=
        (hsp d hd_cm).resolve_left hne_bd.symm
      rcases hsp e he_cm with hEq | hEq
      · exact hbe.ne.symm hEq
      · exact hne_ed (hEq.trans hdb.symm)
    have hna_de : ¬ G.Adj d e := fun hde ↦ by
      have ha_cm : a ∈ G.commonNeighbors b d := ⟨hab.symm, had.symm⟩
      have hc_cm : c ∈ G.commonNeighbors b d := ⟨hbc, hcd.symm⟩
      have he_cm : e ∈ G.commonNeighbors b d := ⟨hbe, hde⟩
      have hsp := (hG.uniqueQuadPartner_spec hne_bd hna_bd ha_cm).2.2
      have hca : c = hG.uniqueQuadPartner hne_bd hna_bd ha_cm :=
        (hsp c hc_cm).resolve_left hne_ac.symm
      rcases hsp e he_cm with hEq | hEq
      · exact hae.ne.symm hEq
      · exact hne_ec (hEq.trans hca.symm)
    let S : Finset V := {a, b, c, d, e, f}
    have hcardS : S.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, hne_ac, hne_ad, hae.ne, hne_af]),
        Finset.card_insert_of_notMem (by simp [hbc.ne, hne_bd, hbe.ne, hne_bf]),
        Finset.card_insert_of_notMem (by simp [hcd.ne, hne_ec.symm, hcf.ne]),
        Finset.card_insert_of_notMem (by simp [hne_ed.symm, hdf.ne]),
        Finset.card_pair hne_ef]
    have hiso : fig6Graph 2 ≃g G.induce (S : Set V) :=
      fig6GraphTwoIsoInduce hab hbc hcd had.symm hae hbe hcf hdf
        hna_ac hna_af hna_bd hna_bf hna_ce hna_de hna_ef
        hne_ac hne_af hne_bd hne_bf hne_ec.symm hne_ed.symm hne_ef
    have hpos : 0 < fig6Count G 2 := by
      rw [fig6Count_def, inducedSubgraphCount_def, Fintype.card_fin]
      exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS⟩, ⟨hiso⟩⟩⟩
    omega
  · intro hall
    by_contra hne0
    have hpos : 0 < fig6Count G 2 := Nat.pos_of_ne_zero hne0
    rw [fig6Count_def, inducedSubgraphCount_def, Fintype.card_fin] at hpos
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    obtain ⟨_, ⟨φ⟩⟩ := hS
    have hinj : Function.Injective (fun i : Fin 6 ↦ (φ i).1) :=
      Subtype.val_injective.comp φ.injective
    have hadj : ∀ i j : Fin 6, (fig6Graph 2).Adj i j ↔ G.Adj (φ i).1 (φ j).1 := fun i j ↦
      φ.map_adj_iff.symm
    have hdisj : Disjoint ({(φ 0).1, (φ 1).1, (φ 4).1} : Set V)
        {(φ 2).1, (φ 3).1, (φ 5).1} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;>
        exact absurd (hinj h.symm) (by decide)
    have hef : G.Adj (φ 4).1 (φ 5).1 :=
      hall hdisj ((hadj 0 1).mp (by decide)) ((hadj 0 4).mp (by decide))
        ((hadj 1 4).mp (by decide)) ((hadj 2 3).mp (by decide))
        ((hadj 2 5).mp (by decide)) ((hadj 3 5).mp (by decide))
        ((hadj 0 3).mp (by decide)) ((hadj 1 2).mp (by decide))
    exact (by decide : ¬ (fig6Graph 2).Adj 4 5) ((hadj 4 5).mpr hef)

/-- **Conjecture** (`arXiv:2409.10620v1`, line 412): the number of induced hexagons in every
strongly regular graph with parameters $\lambda = 1$ and $\mu = 2$ equals the lower bound
$\frac{1}{12} n k (k - 2)(2k^2 - 21k + 53)$. -/
@[expose]
def HexagonLowerBoundConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k : ℕ}, G.IsSRGWith n k 1 2 →
      (polyCount G 6 : ℝ) =
        (1 / 12 : ℝ) * (n : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
          (2 * (k : ℝ) ^ 2 - 21 * (k : ℝ) + 53)

/-- Definitional unfolding of `HexagonLowerBoundConjecture`. -/
theorem hexagonLowerBoundConjecture_def.{u} :
    HexagonLowerBoundConjecture.{u} =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {n k : ℕ}, G.IsSRGWith n k 1 2 →
          (polyCount G 6 : ℝ) =
            (1 / 12 : ℝ) * (n : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
              (2 * (k : ℝ) ^ 2 - 21 * (k : ℝ) + 53)) :=
  rfl

/-- Equivalence between `HexagonLowerBoundConjecture` and the Conditions I--II formulation. -/
theorem hexagonLowerBoundConjecture_iff_isUniqueTriangleQuad.{u} :
    HexagonLowerBoundConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsUniqueTriangleQuad G → ∀ {k : ℕ}, G.IsRegularOfDegree k →
          (polyCount G 6 : ℝ) =
            (1 / 12 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
              (2 * (k : ℝ) ^ 2 - 21 * (k : ℝ) + 53) := by
  constructor
  · intro hconj V _ _ G _ hG k hreg
    simpa using hconj G (hG.isSRGWith hreg)
  · intro huniq V _ G _ n k hsrg
    rcases isEmpty_or_nonempty V with hEmp | hNe
    · have hn0 : n = 0 := hsrg.card.symm.trans (Fintype.card_eq_zero)
      have hp0 : polyCount G 6 = 0 := by
        rw [polyCount_def]
        exact inducedSubgraphCount_eq_zero_of_lt (cycleGraph 6) G (by simp [Fintype.card_eq_zero])
      simp [hn0, hp0]
    · have hG : IsUniqueTriangleQuad G :=
        isUniqueTriangleQuad_iff_card_commonNeighbors.mpr
          ⟨fun _ _ h ↦ hsrg.of_adj _ _ h, fun _ _ hne hna ↦ hsrg.of_not_adj hne hna⟩
      simpa [hsrg.card] using huniq G hG hsrg.regular

/-- The paper's conjecture holds if and only if $n_3 = 0$ (Makhnev's condition, line 410). -/
theorem hexagonLowerBoundConjecture_iff_fig6Count_two_eq_zero.{u} :
    HexagonLowerBoundConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsUniqueTriangleQuad G → ∀ {k : ℕ}, G.IsRegularOfDegree k →
          fig6Count G 2 = 0 := by
  rw [hexagonLowerBoundConjecture_iff_isUniqueTriangleQuad]
  constructor
  · intro hconj V _ _ G _ hG k hreg
    exact (hG.polyCount_six_eq_lowerBound_iff_fig6Count_two_eq_zero hreg).mp (hconj G hG hreg)
  · intro hn3 V _ _ G _ hG k hreg
    exact (hG.polyCount_six_eq_lowerBound_iff_fig6Count_two_eq_zero hreg).mpr (hn3 G hG hreg)

/-- Exact sharpness of Theorem 2 on $K_3$ ($n = 3, k = 2$): $p_6 = 0$. -/
theorem polyCount_six_completeGraph_three :
    polyCount (⊤ : SimpleGraph (Fin 3)) 6 = 0 := by
  rw [polyCount_def]
  exact inducedSubgraphCount_eq_zero_of_lt (cycleGraph 6) (⊤ : SimpleGraph (Fin 3)) (by decide)

/-- The lower bound formula equals `polyCount` on $K_3$ ($n = 3, k = 2$). -/
theorem polyCount_six_completeGraph_three_eq_lowerBound :
    (polyCount (⊤ : SimpleGraph (Fin 3)) 6 : ℝ) =
      (1 / 12 : ℝ) * (3 : ℝ) * (2 : ℝ) * ((2 : ℝ) - 2) *
        (2 * (2 : ℝ) ^ 2 - 21 * (2 : ℝ) + 53) := by
  rw [polyCount_six_completeGraph_three]
  norm_num

private def paley9Complement (σ : Equiv.Perm (Fin 3)) : Finset (Fin 3 × Fin 3) :=
  Finset.univ \ (Finset.univ.image fun i : Fin 3 ↦ (i, σ i))

private def paley9CycleFun (σ : Equiv.Perm (Fin 3)) : Fin 6 → Fin 3 × Fin 3
  | 0 => (0, σ 1)
  | 1 => (2, σ 1)
  | 2 => (2, σ 0)
  | 3 => (1, σ 0)
  | 4 => (1, σ 2)
  | 5 => (0, σ 2)

private noncomputable def paley9CycleIso (σ : Equiv.Perm (Fin 3)) :
    cycleGraph 6 ≃g paley9.induce (paley9Complement σ : Set (Fin 3 × Fin 3)) := by
  let S := paley9Complement σ
  let f := paley9CycleFun σ
  have hσ : ∀ x y : Fin 3, σ x = σ y ↔ x = y := fun _ _ ↦ σ.injective.eq_iff
  have hf_mem : ∀ i : Fin 6, f i ∈ S := by
    intro i
    simp only [S, paley9Complement, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
      true_and, not_exists]
    intro j hj
    fin_cases i <;> fin_cases j <;>
      simp only [f, paley9CycleFun, Prod.mk.injEq, hσ] at hj <;>
      exact absurd hj (by decide)
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [f, paley9CycleFun, Prod.mk.injEq, hσ] at hij <;>
      first | rfl | exact absurd hij (by decide)
  have hS_card : S.card = 6 := by
    have hinj : Function.Injective (fun i : Fin 3 ↦ (i, σ i)) :=
      fun _ _ h ↦ (Prod.mk.inj h).1
    rw [show S = Finset.univ \ Finset.univ.image fun i : Fin 3 ↦ (i, σ i) from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hinj]
    decide
  let g : Fin 6 → (S : Set (Fin 3 × Fin 3)) := fun i ↦ ⟨f i, hf_mem i⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), by simp [hS_card]⟩
  refine ⟨Equiv.ofBijective g hg_bij, fun {i j} ↦ ?_⟩
  change paley9.Adj (f i) (f j) ↔ (cycleGraph 6).Adj i j
  fin_cases i <;> fin_cases j <;>
    simp only [f, paley9CycleFun, paley9_adj_iff, ne_eq, hσ] <;> decide

/-- Exact sharpness of Theorem 2 on the Paley graph on 9 vertices ($n = 9, k = 4$): $p_6 = 6$. -/
theorem polyCount_six_paley9 :
    polyCount paley9 6 = 6 := by
  classical
  rw [polyCount_def, inducedSubgraphCount_def, Fintype.card_fin]
  have hbij :
      (Finset.univ : Finset (Equiv.Perm (Fin 3))).card =
        (((Finset.univ : Finset (Fin 3 × Fin 3)).powersetCard 6).filter
          fun S : Finset (Fin 3 × Fin 3) ↦
            Nonempty (cycleGraph 6 ≃g paley9.induce (S : Set (Fin 3 × Fin 3)))).card := by
    refine Finset.card_bij (fun (σ : Equiv.Perm (Fin 3)) _ ↦ paley9Complement σ) ?_ ?_ ?_
    · intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        ⟨paley9CycleIso σ⟩⟩
      have hinj : Function.Injective (fun i : Fin 3 ↦ (i, σ i)) :=
        fun _ _ h ↦ (Prod.mk.inj h).1
      rw [paley9Complement, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ hinj]
      decide
    · intro σ₁ _ σ₂ _ hEq
      refine Equiv.ext fun i ↦ ?_
      have hnot : (i, σ₁ i) ∉ paley9Complement σ₁ := by
        simp [paley9Complement]
      rw [hEq] at hnot
      simp only [paley9Complement, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
        true_and, not_not] at hnot
      obtain ⟨j, hj⟩ := hnot
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hj
      exact h2.symm
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      obtain ⟨hS_card, ⟨φ⟩⟩ := hS
      let T := Finset.univ \ S
      have hT_card : T.card = 3 := by
        rw [show T = Finset.univ \ S from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          hS_card]
        decide
      have hS_deg : ∀ u ∈ S, (S.filter (paley9.Adj u ·)).card = 2 := by
        intro u hu
        have hinj : Function.Injective (fun i : Fin 6 ↦ (φ i).1) :=
          Subtype.val_injective.comp φ.injective
        have hS_img : S = Finset.univ.image fun i : Fin 6 ↦ (φ i).1 := by
          refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (φ i).2
          · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hS_card]
        let iu := φ.symm ⟨u, hu⟩
        have hiu : φ iu = ⟨u, hu⟩ := φ.apply_symm_apply _
        have hfilt : S.filter (paley9.Adj u ·) =
            (Finset.univ.filter fun j : Fin 6 ↦ (cycleGraph 6).Adj iu j).image
              fun j ↦ (φ j).1 := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hvS, huv⟩ ↦ ?_, fun ⟨j, hij, hjv⟩ ↦ ?_⟩
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hS_img ▸ hvS)
            exact ⟨j, φ.map_adj_iff.mp (by change paley9.Adj (φ iu).1 (φ j).1; rw [hiu]; exact huv),
              rfl⟩
          · subst hjv
            have hadj : (paley9.induce (S : Set (Fin 3 × Fin 3))).Adj (φ iu) (φ j) :=
              φ.map_adj_iff.mpr hij
            change paley9.Adj (φ iu).1 (φ j).1 at hadj
            rw [hiu] at hadj
            exact ⟨(φ j).2, hadj⟩
        have hdeg_c6 : ∀ i : Fin 6,
            (Finset.univ.filter fun j : Fin 6 ↦ (cycleGraph 6).Adj i j).card = 2 := by
          decide
        rw [hfilt, Finset.card_image_of_injective _ hinj, hdeg_c6 iu]
      have hST : ∀ x : Fin 3 × Fin 3,
          (S.filter (paley9.Adj x ·)).card + (T.filter (paley9.Adj x ·)).card = 4 := by
        intro x
        have hpart : S.filter (paley9.Adj x ·) ∪ T.filter (paley9.Adj x ·) =
            paley9.neighborFinset x := by
          ext y
          simp only [Finset.mem_union, Finset.mem_filter, T, Finset.mem_sdiff, Finset.mem_univ,
            true_and, mem_neighborFinset]
          tauto
        have hdisj : Disjoint (S.filter (paley9.Adj x ·)) (T.filter (paley9.Adj x ·)) :=
          Finset.disjoint_left.mpr fun y hy1 hy2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy2).1).2 (Finset.mem_filter.mp hy1).1
        rw [← Finset.card_union_of_disjoint hdisj, hpart, paley9.card_neighborFinset_eq_degree,
          isRegularOfDegree_paley9 x]
      have hdouble :
          ∑ u ∈ S, (T.filter (paley9.Adj u ·)).card =
            ∑ t ∈ T, (S.filter (paley9.Adj t ·)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [paley9.adj_comm u t]
      have hLHS : ∑ u ∈ S, (T.filter (paley9.Adj u ·)).card = 12 := by
        have heach : ∀ u ∈ S, (T.filter (paley9.Adj u ·)).card = 2 := fun u hu ↦ by
          have := hST u; have := hS_deg u hu; omega
        rw [Finset.sum_congr rfl heach, Finset.sum_const, hS_card, smul_eq_mul]
      have hT_indep : ∀ t ∈ T, (T.filter (paley9.Adj t ·)).card = 0 := by
        have hsum4 : ∑ t ∈ T, (S.filter (paley9.Adj t ·)).card +
            ∑ t ∈ T, (T.filter (paley9.Adj t ·)).card = 12 := by
          rw [← Finset.sum_add_distrib]
          have h4 : ∀ t ∈ T,
              (S.filter (paley9.Adj t ·)).card + (T.filter (paley9.Adj t ·)).card = 4 :=
            fun t _ ↦ hST t
          rw [Finset.sum_congr rfl h4, Finset.sum_const, hT_card, smul_eq_mul]
        have hzero : ∑ t ∈ T, (T.filter (paley9.Adj t ·)).card = 0 := by omega
        intro t ht
        exact Finset.sum_eq_zero_iff.mp hzero t ht
      have hT_noadj : ∀ x ∈ T, ∀ y ∈ T, ¬ paley9.Adj x y := fun x hx y hy hadj ↦ by
        have hc := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
        rw [hT_indep x hx] at hc
        omega
      have hfst_inj : Set.InjOn Prod.fst (T : Set (Fin 3 × Fin 3)) := fun x hx y hy hxy ↦ by
        by_contra hne
        exact hT_noadj x hx y hy ((paley9_adj_iff x y).mpr (Or.inr ⟨hxy, fun h2 ↦
          hne (Prod.ext hxy h2)⟩))
      have hfst_surj : Finset.image Prod.fst T = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hfst_inj, hT_card]; decide)
      have hex_i : ∀ i : Fin 3, ∃! j : Fin 3, (i, j) ∈ T := fun i ↦ by
        have hi : i ∈ Finset.image Prod.fst T := hfst_surj ▸ Finset.mem_univ i
        obtain ⟨⟨i', j⟩, hij, rfl⟩ := Finset.mem_image.mp hi
        refine ⟨j, hij, fun j' hj' ↦ ?_⟩
        exact (Prod.mk.inj (hfst_inj hj' hij rfl)).2
      choose f hf_mem _ using hex_i
      have hf_inj : Function.Injective f := fun i₁ i₂ hEq ↦ by
        by_contra hne
        exact hT_noadj (i₁, f i₁) (hf_mem i₁) (i₂, f i₂) (hf_mem i₂)
          ((paley9_adj_iff _ _).mpr (Or.inl ⟨hne, hEq⟩))
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      have hT_eq : T = Finset.univ.image fun i : Fin 3 ↦ (i, σ i) := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem i
        · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
            Finset.card_fin, hT_card]
      rw [paley9Complement, ← hT_eq]
      ext x
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  rw [← hbij]
  decide

/-- The lower bound formula equals `polyCount` on `paley9` ($n = 9, k = 4$), and $n_3 = 0$. -/
theorem polyCount_six_paley9_eq_lowerBound :
    (polyCount paley9 6 : ℝ) =
      (1 / 12 : ℝ) * (9 : ℝ) * (4 : ℝ) * ((4 : ℝ) - 2) *
        (2 * (4 : ℝ) ^ 2 - 21 * (4 : ℝ) + 53) ∧
      fig6Count paley9 2 = 0 := by
  have hp6 : (polyCount paley9 6 : ℝ) = 6 := by exact_mod_cast polyCount_six_paley9
  have heq : (polyCount paley9 6 : ℝ) =
      (1 / 12 : ℝ) * (9 : ℝ) * (4 : ℝ) * ((4 : ℝ) - 2) *
        (2 * (4 : ℝ) ^ 2 - 21 * (4 : ℝ) + 53) := by
    rw [hp6]; norm_num
  have hn3 : fig6Count paley9 2 = 0 :=
    (isUniqueTriangleQuad_paley9.polyCount_six_eq_lowerBound_iff_fig6Count_two_eq_zero
      isRegularOfDegree_paley9).mp (by simpa using heq)
  exact ⟨heq, hn3⟩

/-- Verification of $c_6 = -168$ (Table 3, first row) on `paley9` (`n = 9, k = 4`). -/
theorem charpoly_coeff_six_paley9 :
    (paley9.adjMatrix ℝ).charpoly.coeff 3 = -168 := by
  have h := isUniqueTriangleQuad_paley9.charpoly_coeff_six_closed_form
    isRegularOfDegree_paley9 (by decide)
  rw [show Fintype.card (Fin 3 × Fin 3) = 9 from by decide] at h
  norm_num at h
  rw [h, table3_checks.1]

end MainTheoremAndConjecture

end Papers.arxiv_2409_10620

