module

/- Source paper attribution (adapted work):
   Adapted from: Maciej Radziejewski, "Forbidden conductors and sequences of ±1s",
   arXiv:2408.10385 (v1), https://arxiv.org/abs/2408.10385v1 (DOI: 10.7169/facm/2121;
   Funct. Approx. Comment. Math. 71(1): 127-136, 2024). Copyright (c) 2024 Maciej
   Radziejewski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original author is implied.
-/

public import Mathlib.Topology.DerivedSet
public import Papers.arxiv_2408_10385.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# Alternating Continuant Polynomials and Density of Forbidden Conductors

This module formalizes Section 3 and Theorem 1 of Maciej Radziejewski,
*Forbidden conductors and sequences of $\pm 1$s* (`arXiv:2408.10385v1`), proving that the set of
forbidden conductors is dense in the open interval $(0, 4)$.

## Main declarations

- **Additive character, alternating sequences, and polynomials $g_n$**:
  - `Papers.arxiv_2408_10385.expTwoPiI`, `Papers.arxiv_2408_10385.expTwoPiI_add_neg`: additive
    character $e(x) = \exp(2\pi i x)$ and its symmetric sum $e(x) + e(-x) = 2\cos(2\pi x)$.
  - `Papers.arxiv_2408_10385.altPrefixList`, `Papers.arxiv_2408_10385.altShiftedSeq`: alternating
    $\pm 1$ prefix tuples $(1, -1, \dots, (-1)^{n-1})$ and shifted candidate loop tuples
    $(1, -1, \dots, (-1)^{n-1}, (-1)^n + c)$.
  - `Papers.arxiv_2408_10385.altContPoly`: alternating continuant polynomials
    $g_n(\lambda) = f_n(\lambda, 1, -1, \dots, (-1)^{n-1})$, together with base cases up to $g_4$,
    degree and leading coefficient (`altContPoly_natDegree`, `altContPoly_leadingCoeff`),
    three-term recurrence (`altContPoly_add_two`), and explicit binomial expansion
    (`altContPoly_eq_sum_choose`).
- **Root factorization and Cassini-type identity for $g_n$**:
  - `Papers.arxiv_2408_10385.aeval_two_mul_cos_altContPoly_mul_sin`,
    `Papers.arxiv_2408_10385.altContPoly_map_real_eq_prod`,
    `Papers.arxiv_2408_10385.altContPoly_map_complex_eq_prod`,
    `Papers.arxiv_2408_10385.exists_sign_altContPoly_map_complex_eq_prod`,
    `Papers.arxiv_2408_10385.aeval_altContPoly_eq_zero_iff`: trigonometric evaluation and exact
    root factorizations of $g_n$ over $\mathbb{R}[X]$ and $\mathbb{C}[X]$.
  - `Papers.arxiv_2408_10385.altContPoly_succ_sq_add_mul_eq_one`,
    `Papers.arxiv_2408_10385.altContPoly_sq_add_mul_eq_one`: identity
    $g_n^2 + g_{n+1} g_{n-1} = 1$.
- **Weights of shifted alternating loops**:
  - `Papers.arxiv_2408_10385.isConductorPath_altShiftedSeq_iff`,
    `Papers.arxiv_2408_10385.contFracVal_altShiftedSeq`,
    `Papers.arxiv_2408_10385.pathWeight_altShiftedSeq`: path criterion, continued-fraction value,
    and weight for shifted alternating tuples.
  - `Papers.arxiv_2408_10385.pathWeight_altShiftedSeq_eq_inv_sqrt`,
    `Papers.arxiv_2408_10385.pathWeight_altShiftedSeq_eq_one_of_zero_or_sign`,
    `Papers.arxiv_2408_10385.pathWeight_altShiftedSeq_ne_one`: closed-form loop weight
    $1 / \sqrt{|1 + c q (c + (-1)^n)|}$, unit weight at $c \in \{0, (-1)^{n+1}\}$, and non-unit
    weight for all $c \in \mathbb{Z} \setminus \{0, (-1)^{n+1}\}$.
- **Primitive root-square sets $U_n$, $U$, and density in $(0, 4)$**:
  - `Papers.arxiv_2408_10385.primRootSqSet`, `Papers.arxiv_2408_10385.primRootSqUnion`,
    `Papers.arxiv_2408_10385.pairwise_disjoint_primRootSqSet`,
    `Papers.arxiv_2408_10385.Ico_subset_closure_primRootSqUnion`,
    `Papers.arxiv_2408_10385.primRootSqUnion_subset_derivedSet`: pairwise disjoint finite sets
    $U_n \subseteq [0, 4)$ whose union $U = \bigcup_{n \ge 1} U_n$ is dense in $[0, 4)$ and
    consists of accumulation points of forbidden conductors in $(0, 4)$.
  - `Papers.arxiv_2408_10385.Ioo_subset_closure_forbiddenConductorSet_inter`,
    `Papers.arxiv_2408_10385.Ioo_subset_closure_forbiddenConductorSet`,
    `Papers.arxiv_2408_10385.dense_forbiddenConductorSet_Ioo`,
    `Papers.arxiv_2408_10385.exists_forbiddenConductor_mem_Ioo`: density of forbidden conductors
    in $(0, 4)$.

## Source correspondence

- Introduction, Theorem 1 `\label{thm:forbidden-qs-are-dense}` (lines 121–124) and Section 3
  `\label{sec:Proof1}` (lines 441–486): `primRootSqSet`, `primRootSqUnion`,
  `pairwise_disjoint_primRootSqSet`, `Ico_subset_closure_primRootSqUnion`,
  `primRootSqUnion_subset_derivedSet`, `Ioo_subset_closure_forbiddenConductorSet_inter`,
  `Ioo_subset_closure_forbiddenConductorSet`, `dense_forbiddenConductorSet_Ioo`,
  `exists_forbiddenConductor_mem_Ioo`.
- Introduction, Eq. `\label{eq:pm1+c}` (lines 140–148) and Section 1 notation (line 172):
  `expTwoPiI`, `expTwoPiI_add_neg`, `altPrefixList`, `altShiftedSeq`,
  `pathWeight_altShiftedSeq_eq_one_of_zero_or_sign`.
- Section 3, definition of $g_n$ and Lemma 7 `\label{lem:gn-roots}` (lines 326–379):
  `altContPoly`, `altContPoly_eq_sum_choose`, `aeval_two_mul_cos_altContPoly_mul_sin`,
  `altContPoly_map_real_eq_prod`, `altContPoly_map_complex_eq_prod`,
  `exists_sign_altContPoly_map_complex_eq_prod`, `aeval_altContPoly_eq_zero_iff`.
- Section 3, Lemma 8 `\label{eq:gn-recurrence}` (lines 380–409):
  `altContPoly_succ_sq_add_mul_eq_one`, `altContPoly_sq_add_mul_eq_one`.
- Section 3, Lemma 9 `\label{lem:non-unit-pm1+c}` and Eq. `\label{eq:value-as-ratio}`
  (lines 410–440): `isConductorPath_altShiftedSeq_iff`, `contFracVal_altShiftedSeq`,
  `pathWeight_altShiftedSeq`, `pathWeight_altShiftedSeq_eq_inv_sqrt`,
  `pathWeight_altShiftedSeq_ne_one`.
-/

public section

namespace Papers.arxiv_2408_10385

/-! ### 1. Additive character $e(x)$, alternating sequences, and polynomials $g_n$ -/

section AltPoly

/-- The standard additive character $e(x) = \exp(2\pi i x)$ on $\mathbb{R}$. -/
noncomputable def expTwoPiI (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

theorem expTwoPiI_def (x : ℝ) :
    expTwoPiI x = Complex.exp (2 * Real.pi * Complex.I * x) := by rfl

/-- Symmetric sum identity $e(x) + e(-x) = 2\cos(2\pi x)$ in $\mathbb{C}$. -/
theorem expTwoPiI_add_neg (x : ℝ) :
    expTwoPiI x + expTwoPiI (-x) = (2 * Real.cos (2 * Real.pi * x) : ℝ) := by
  have hpos : 2 * Real.pi * Complex.I * (x : ℂ) = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast
    ring
  have hneg : 2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) = ↑(-(2 * Real.pi * x)) * Complex.I := by
    push_cast
    ring
  rw [expTwoPiI_def, expTwoPiI_def, hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem expTwoPiI_div_two_mul_add_two (n j : ℕ) :
    expTwoPiI ((j : ℝ) / (2 * n + 2)) + expTwoPiI (-(j : ℝ) / (2 * n + 2)) =
      (2 * Real.cos (Real.pi * (j : ℝ) / (n + 1)) : ℝ) := by
  have hneg : -(j : ℝ) / (2 * (n : ℝ) + 2) = -((j : ℝ) / (2 * (n : ℝ) + 2)) := neg_div _ _
  have hang : 2 * Real.pi * ((j : ℝ) / (2 * (n : ℝ) + 2)) =
      Real.pi * (j : ℝ) / ((n : ℝ) + 1) := by
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    have hden2 : 2 * (n : ℝ) + 2 = 2 * ((n : ℝ) + 1) := by ring
    rw [hden2]
    field_simp [hden]
  rw [hneg, expTwoPiI_add_neg, hang]

/-- Alternating prefix tuple $(1, -1, \dots, (-1)^{n-1}) \in \mathbb{Z}^n$ of length $n$. -/
def altPrefixList (n : ℕ) : List ℤ :=
  (List.range n).map (fun i ↦ (-1) ^ i)

theorem altPrefixList_def (n : ℕ) :
    altPrefixList n = (List.range n).map (fun i ↦ (-1) ^ i) := by rfl

@[simp, grind =]
theorem length_altPrefixList (n : ℕ) : (altPrefixList n).length = n := by
  simp [altPrefixList]

@[simp, grind =]
theorem altPrefixList_zero : altPrefixList 0 = [] := by rfl

theorem altPrefixList_succ (n : ℕ) :
    altPrefixList (n + 1) = altPrefixList n ++ [(-1) ^ n] := by
  simp [altPrefixList, List.range_succ]

theorem take_altPrefixList {n j : ℕ} (hj : j ≤ n) :
    (altPrefixList n).take j = altPrefixList j := by
  simp [altPrefixList, ← List.map_take, List.take_range, Nat.min_eq_left hj]

/-- Shifted alternating tuple $(1, -1, \dots, (-1)^{n-1}, (-1)^n + c) \in \mathbb{Z}^{n+1}$. -/
def altShiftedSeq (n : ℕ) (c : ℤ) : List ℤ :=
  altPrefixList n ++ [(-1) ^ n + c]

theorem altShiftedSeq_def (n : ℕ) (c : ℤ) :
    altShiftedSeq n c = altPrefixList n ++ [(-1) ^ n + c] := by rfl

@[simp, grind =]
theorem length_altShiftedSeq (n : ℕ) (c : ℤ) : (altShiftedSeq n c).length = n + 1 := by
  simp [altShiftedSeq]

@[simp]
theorem altShiftedSeq_ne_nil (n : ℕ) (c : ℤ) : altShiftedSeq n c ≠ [] := by
  simp [altShiftedSeq]

@[simp, grind =]
theorem dropLast_altShiftedSeq (n : ℕ) (c : ℤ) :
    (altShiftedSeq n c).dropLast = altPrefixList n := by
  simp [altShiftedSeq]

@[simp, grind =]
theorem altShiftedSeq_zero_right (n : ℕ) :
    altShiftedSeq n 0 = altPrefixList (n + 1) := by
  simp [altShiftedSeq, altPrefixList_succ]

theorem take_altShiftedSeq {n j : ℕ} (hj : j ≤ n) (c : ℤ) :
    (altShiftedSeq n c).take j = altPrefixList j := by
  rw [altShiftedSeq_def, List.take_append_of_le_length (by simpa using hj), take_altPrefixList hj]

/-- Alternating continuant polynomial $g_n(\lambda) = f_n(\lambda, 1, -1, \dots, (-1)^{n-1}) \in
\mathbb{Z}[X]$. -/
noncomputable def altContPoly (n : ℕ) : Polynomial ℤ :=
  contPoly n (fun i ↦ (-1) ^ i)

theorem altContPoly_def (n : ℕ) :
    altContPoly n = contPoly n (fun i ↦ (-1) ^ i) := by rfl

/-- `altContPoly n` agrees with the tuple continuant `contPolyList (altPrefixList n)`. -/
theorem altContPoly_eq_contPolyList (n : ℕ) :
    altContPoly n = contPolyList (altPrefixList n) := by
  rw [altContPoly_def, contPolyList_def, length_altPrefixList]
  refine contPoly_congr fun i hi ↦ ?_
  simp [altPrefixList, List.getD_eq_getElem?_getD, hi]

@[simp, grind =]
theorem contPolyList_altPrefixList (n : ℕ) :
    contPolyList (altPrefixList n) = altContPoly n :=
  (altContPoly_eq_contPolyList n).symm

/-- Base case $g_0(\lambda) = 1$. -/
@[simp, grind =]
theorem altContPoly_zero : altContPoly 0 = 1 := by
  rw [altContPoly_def, contPoly_zero]

/-- Base case $g_1(\lambda) = \lambda$. -/
@[simp, grind =]
theorem altContPoly_one : altContPoly 1 = Polynomial.X := by
  rw [altContPoly_def, contPoly_one]
  simp

/-- Three-term recurrence $g_{n+2}(\lambda) = (-1)^{n+1}\lambda g_{n+1}(\lambda) + g_n(\lambda)$. -/
theorem altContPoly_add_two (n : ℕ) :
    altContPoly (n + 2) =
      Polynomial.C ((-1) ^ (n + 1)) * Polynomial.X * altContPoly (n + 1) + altContPoly n := by
  rw [altContPoly_def, altContPoly_def, altContPoly_def, contPoly_add_two]

/-- Three-term recurrence $g_{n+1}(\lambda) = (-1)^n \lambda g_n(\lambda) + g_{n-1}(\lambda)$ for
$n \ge 1$. -/
theorem altContPoly_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    altContPoly (n + 1) =
      Polynomial.C ((-1) ^ n) * Polynomial.X * altContPoly n + altContPoly (n - 1) := by
  rw [altContPoly_def, altContPoly_def, altContPoly_def, contPoly_succ_of_one_le hn]

/-- Explicit polynomial $g_2(\lambda) = -\lambda^2 + 1$. -/
theorem altContPoly_two : altContPoly 2 = -Polynomial.X ^ 2 + 1 := by
  rw [altContPoly_add_two 0, altContPoly_one, altContPoly_zero]
  simp
  ring

/-- Explicit polynomial $g_3(\lambda) = -\lambda^3 + 2\lambda$. -/
theorem altContPoly_three : altContPoly 3 = -Polynomial.X ^ 3 + 2 * Polynomial.X := by
  rw [altContPoly_add_two 1, altContPoly_two, altContPoly_one]
  simp
  ring

/-- Explicit polynomial $g_4(\lambda) = \lambda^4 - 3\lambda^2 + 1$. -/
theorem altContPoly_four :
    altContPoly 4 = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  rw [altContPoly_add_two 2, altContPoly_three, altContPoly_two]
  simp
  ring

private theorem prod_neg_one_pow_range (n : ℕ) :
    (∏ i ∈ Finset.range n, (-1 : ℤ) ^ i) = (-1) ^ (n / 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [Finset.prod_range_succ, Finset.prod_range_succ, ih k (by omega)]
      have hdiv : (k + 2) / 2 = k / 2 + 1 := Nat.add_div_right k (by positivity)
      rw [hdiv, pow_succ]
      have hsq : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
        rw [← mul_pow]
        simp
      calc
        (-1 : ℤ) ^ (k / 2) * (-1) ^ k * ((-1) ^ k * -1)
          = (-1 : ℤ) ^ (k / 2) * ((-1) ^ k * (-1) ^ k) * -1 := by ring
        _ = (-1 : ℤ) ^ (k / 2) * -1 := by rw [hsq]; ring
        _ = (-1) ^ (k / 2 + 1) := by ring

/-- The polynomial $g_n$ has exact degree $n$. -/
@[simp]
theorem altContPoly_natDegree (n : ℕ) : (altContPoly n).natDegree = n := by
  rw [altContPoly_def]
  apply contPoly_natDegree_eq
  rw [prod_neg_one_pow_range]
  exact pow_ne_zero _ (by decide)

/-- The leading coefficient of $g_n$ is $\prod_{i=0}^{n-1} (-1)^i = (-1)^{\lfloor n/2 \rfloor}$. -/
@[simp]
theorem altContPoly_leadingCoeff (n : ℕ) :
    (altContPoly n).leadingCoeff = (-1) ^ (n / 2) := by
  rw [altContPoly_def, contPoly_leadingCoeff, prod_neg_one_pow_range]
  rw [prod_neg_one_pow_range]
  exact pow_ne_zero _ (by decide)

theorem altContPoly_ne_zero (n : ℕ) : altContPoly n ≠ 0 := by
  intro h
  have hlc : (altContPoly n).leadingCoeff = 0 := by simp [h]
  rw [altContPoly_leadingCoeff] at hlc
  exact pow_ne_zero (n / 2) (by decide : (-1 : ℤ) ≠ 0) hlc

private noncomputable def altBinomSum (n : ℕ) : Polynomial ℤ :=
  (-1) ^ (n / 2) *
    ∑ ℓ ∈ Finset.range (n / 2 + 1),
      Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (n - ℓ) (n - 2 * ℓ) : ℤ)) *
        Polynomial.X ^ (n - 2 * ℓ)

private theorem choose_sub_two_mul {n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) :
    Nat.choose (n - ℓ) (n - 2 * ℓ) = Nat.choose (n - ℓ) ℓ := by
  have hle : n - 2 * ℓ ≤ n - ℓ := by omega
  have hsub : (n - ℓ) - (n - 2 * ℓ) = ℓ := by omega
  rw [← Nat.choose_symm hle, hsub]

private theorem altBinomSum_even_step (m : ℕ) :
    Polynomial.C ((-1 : ℤ) ^ (2 * m + 1)) * Polynomial.X * altBinomSum (2 * m + 1) +
        altBinomSum (2 * m) =
      altBinomSum (2 * m + 2) := by
  unfold altBinomSum
  have hd1 : (2 * m + 1) / 2 = m := by omega
  have hd0 : (2 * m) / 2 = m := by omega
  have hd2 : (2 * m + 2) / 2 = m + 1 := by omega
  have hsgn : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hd1, hd0, hd2, hsgn, Polynomial.C_neg, Polynomial.C_1]
  have hmul1 :
      -1 * Polynomial.X *
          ((-1) ^ m * ∑ ℓ ∈ Finset.range (m + 1),
            Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m + 1 - ℓ) (2 * m + 1 - 2 * ℓ) : ℤ)) *
              Polynomial.X ^ (2 * m + 1 - 2 * ℓ)) =
        (-1) ^ (m + 1) * ∑ ℓ ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m + 1 - ℓ) ℓ : ℤ)) *
            Polynomial.X ^ (2 * m + 2 - 2 * ℓ) := by
    set S₁ : Polynomial ℤ :=
      ∑ ℓ ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m + 1 - ℓ) (2 * m + 1 - 2 * ℓ) : ℤ)) *
          Polynomial.X ^ (2 * m + 1 - 2 * ℓ)
    set S₂ : Polynomial ℤ :=
      ∑ ℓ ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m + 1 - ℓ) ℓ : ℤ)) *
          Polynomial.X ^ (2 * m + 2 - 2 * ℓ)
    have hpow : (-1 : Polynomial ℤ) ^ (m + 1) = -((-1) ^ m) := by ring
    have hsum : Polynomial.X * S₁ = S₂ := by
      dsimp [S₁, S₂]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_range] at hℓ
      rw [choose_sub_two_mul (by omega)]
      have hexp : 2 * m + 2 - 2 * ℓ = (2 * m + 1 - 2 * ℓ) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    calc
      -1 * Polynomial.X * ((-1) ^ m * S₁) = (-((-1) ^ m)) * (Polynomial.X * S₁) := by ring
      _ = (-1) ^ (m + 1) * S₂ := by rw [hsum, hpow]
  have hmul2 :
      (-1 : Polynomial ℤ) ^ m * ∑ ℓ ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m - ℓ) (2 * m - 2 * ℓ) : ℤ)) *
            Polynomial.X ^ (2 * m - 2 * ℓ) =
        (-1) ^ (m + 1) * ∑ ℓ ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : ℤ) ^ (ℓ + 1) * (Nat.choose (2 * m - ℓ) ℓ : ℤ)) *
            Polynomial.X ^ (2 * m + 2 - 2 * (ℓ + 1)) := by
    have hsum :
        ∑ ℓ ∈ Finset.range (m + 1),
            Polynomial.C ((-1 : ℤ) ^ (ℓ + 1) * (Nat.choose (2 * m - ℓ) ℓ : ℤ)) *
              Polynomial.X ^ (2 * m + 2 - 2 * (ℓ + 1)) =
          -(∑ ℓ ∈ Finset.range (m + 1),
            Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m - ℓ) (2 * m - 2 * ℓ) : ℤ)) *
              Polynomial.X ^ (2 * m - 2 * ℓ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_range] at hℓ
      rw [choose_sub_two_mul (by omega)]
      have hexp : 2 * m + 2 - 2 * (ℓ + 1) = 2 * m - 2 * ℓ := by omega
      have hs : (-1 : ℤ) ^ (ℓ + 1) = -((-1) ^ ℓ) := by ring
      rw [hexp, hs]
      simp [mul_assoc]
    rw [hsum, pow_succ]
    ring
  rw [hmul1, hmul2, ← mul_add]
  congr 1
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hcomb :
      (∑ k ∈ Finset.range m,
          Polynomial.C ((-1 : ℤ) ^ (k + 1) * (Nat.choose (2 * m + 1 - (k + 1)) (k + 1) : ℤ)) *
            Polynomial.X ^ (2 * m + 2 - 2 * (k + 1))) +
        (∑ k ∈ Finset.range m,
          Polynomial.C ((-1 : ℤ) ^ (k + 1) * (Nat.choose (2 * m - k) k : ℤ)) *
            Polynomial.X ^ (2 * m + 2 - 2 * (k + 1))) =
      ∑ k ∈ Finset.range m,
        Polynomial.C ((-1 : ℤ) ^ (k + 1) *
            (Nat.choose (2 * m + 2 - (k + 1)) (2 * m + 2 - 2 * (k + 1)) : ℤ)) *
          Polynomial.X ^ (2 * m + 2 - 2 * (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [choose_sub_two_mul (by omega)]
    have hsub1 : 2 * m + 1 - (k + 1) = 2 * m - k := by omega
    have hsub2 : 2 * m + 2 - (k + 1) = (2 * m - k) + 1 := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add]
    simp [mul_add, add_mul, add_comm]
  have htop :
      Polynomial.C ((-1 : ℤ) ^ 0 * (Nat.choose (2 * m + 1 - 0) 0 : ℤ)) *
          Polynomial.X ^ (2 * m + 2 - 2 * 0) =
        Polynomial.C ((-1 : ℤ) ^ 0 * (Nat.choose (2 * m + 2 - 0) (2 * m + 2 - 2 * 0) : ℤ)) *
          Polynomial.X ^ (2 * m + 2 - 2 * 0) := by
    simp
  have hbot :
      Polynomial.C ((-1 : ℤ) ^ (m + 1) * (Nat.choose (2 * m - m) m : ℤ)) *
          Polynomial.X ^ (2 * m + 2 - 2 * (m + 1)) =
        Polynomial.C ((-1 : ℤ) ^ (m + 1) *
            (Nat.choose (2 * m + 2 - (m + 1)) (2 * m + 2 - 2 * (m + 1)) : ℤ)) *
          Polynomial.X ^ (2 * m + 2 - 2 * (m + 1)) := by
    have h1 : 2 * m - m = m := by omega
    have h2 : 2 * m + 2 - 2 * (m + 1) = 0 := by omega
    simp [h1, h2]
  rw [htop, hbot]
  conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ, ← hcomb]
  ring

private theorem altBinomSum_odd_step (m : ℕ) :
    Polynomial.C ((-1 : ℤ) ^ (2 * m + 2)) * Polynomial.X * altBinomSum (2 * m + 2) +
        altBinomSum (2 * m + 1) =
      altBinomSum (2 * m + 3) := by
  unfold altBinomSum
  have hd2 : (2 * m + 2) / 2 = m + 1 := by omega
  have hd1 : (2 * m + 1) / 2 = m := by omega
  have hd3 : (2 * m + 3) / 2 = m + 1 := by omega
  have hsgn : (-1 : ℤ) ^ (2 * m + 2) = 1 := by simp [pow_add, pow_mul]
  rw [hd2, hd1, hd3, hsgn, Polynomial.C_1, one_mul]
  have hmul1 :
      Polynomial.X *
          ((-1) ^ (m + 1) * ∑ ℓ ∈ Finset.range (m + 2),
            Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m + 2 - ℓ) (2 * m + 2 - 2 * ℓ) : ℤ)) *
              Polynomial.X ^ (2 * m + 2 - 2 * ℓ)) =
        (-1) ^ (m + 1) * ∑ ℓ ∈ Finset.range (m + 2),
          Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m + 2 - ℓ) ℓ : ℤ)) *
            Polynomial.X ^ (2 * m + 3 - 2 * ℓ) := by
    rw [← mul_assoc, mul_comm Polynomial.X, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    rw [choose_sub_two_mul (by omega)]
    have hexp : 2 * m + 3 - 2 * ℓ = (2 * m + 2 - 2 * ℓ) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hmul2 :
      (-1 : Polynomial ℤ) ^ m * ∑ ℓ ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m + 1 - ℓ) (2 * m + 1 - 2 * ℓ) : ℤ)) *
            Polynomial.X ^ (2 * m + 1 - 2 * ℓ) =
        (-1) ^ (m + 1) * ∑ ℓ ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : ℤ) ^ (ℓ + 1) * (Nat.choose (2 * m + 1 - ℓ) ℓ : ℤ)) *
            Polynomial.X ^ (2 * m + 3 - 2 * (ℓ + 1)) := by
    have hsum :
        ∑ ℓ ∈ Finset.range (m + 1),
            Polynomial.C ((-1 : ℤ) ^ (ℓ + 1) * (Nat.choose (2 * m + 1 - ℓ) ℓ : ℤ)) *
              Polynomial.X ^ (2 * m + 3 - 2 * (ℓ + 1)) =
          -(∑ ℓ ∈ Finset.range (m + 1),
            Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (2 * m + 1 - ℓ) (2 * m + 1 - 2 * ℓ) : ℤ)) *
              Polynomial.X ^ (2 * m + 1 - 2 * ℓ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_range] at hℓ
      rw [choose_sub_two_mul (by omega)]
      have hexp : 2 * m + 3 - 2 * (ℓ + 1) = 2 * m + 1 - 2 * ℓ := by omega
      have hs : (-1 : ℤ) ^ (ℓ + 1) = -((-1) ^ ℓ) := by ring
      rw [hexp, hs]
      simp [mul_assoc]
    rw [hsum, pow_succ]
    ring
  rw [hmul1, hmul2, ← mul_add]
  congr 1
  rw [Finset.sum_range_succ' _ (m + 1),
    Finset.sum_range_succ' (fun ℓ ↦ Polynomial.C ((-1 : ℤ) ^ ℓ *
      (Nat.choose (2 * m + 3 - ℓ) (2 * m + 3 - 2 * ℓ) : ℤ)) *
        Polynomial.X ^ (2 * m + 3 - 2 * ℓ)) (m + 1)]
  have htop :
      Polynomial.C ((-1 : ℤ) ^ 0 * (Nat.choose (2 * m + 2 - 0) 0 : ℤ)) *
          Polynomial.X ^ (2 * m + 3 - 2 * 0) =
        Polynomial.C ((-1 : ℤ) ^ 0 * (Nat.choose (2 * m + 3 - 0) (2 * m + 3 - 2 * 0) : ℤ)) *
          Polynomial.X ^ (2 * m + 3 - 2 * 0) := by
    simp
  rw [htop, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [choose_sub_two_mul (by omega)]
  have hsub1 : 2 * m + 2 - (k + 1) = 2 * m + 1 - k := by omega
  have hsub2 : 2 * m + 3 - (k + 1) = (2 * m + 1 - k) + 1 := by omega
  rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add]
  simp [mul_add, add_mul, add_comm]

/-- Explicit binomial expansion
$g_n(\lambda) = (-1)^{\lfloor n/2 \rfloor} \sum_{\ell=0}^{\lfloor n/2 \rfloor} (-1)^\ell
\binom{n-\ell}{n-2\ell} \lambda^{n-2\ell}$. -/
theorem altContPoly_eq_sum_choose (n : ℕ) :
    altContPoly n =
      (-1) ^ (n / 2) *
        ∑ ℓ ∈ Finset.range (n / 2 + 1),
          Polynomial.C ((-1 : ℤ) ^ ℓ * (Nat.choose (n - ℓ) (n - 2 * ℓ) : ℤ)) *
            Polynomial.X ^ (n - 2 * ℓ) := by
  suffices ∀ m : ℕ,
      altContPoly (2 * m) = altBinomSum (2 * m) ∧
        altContPoly (2 * m + 1) = altBinomSum (2 * m + 1) by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact (this m).1
    · exact (this m).2
  intro m
  induction m with
  | zero =>
    constructor <;> simp [altBinomSum]
  | succ m ih =>
    have heven : altContPoly (2 * m + 2) = altBinomSum (2 * m + 2) := by
      rw [altContPoly_add_two (2 * m), ih.1, ih.2, altBinomSum_even_step]
    have hodd : altContPoly (2 * m + 3) = altBinomSum (2 * m + 3) := by
      rw [show 2 * m + 3 = (2 * m + 1) + 2 by ring, altContPoly_add_two (2 * m + 1),
        heven, ih.2, altBinomSum_odd_step]
    simpa [Nat.mul_add] using And.intro heven hodd

end AltPoly

/-! ### 2. Chebyshev-type evaluation and root factorization of $g_n$ -/

section RootsOfAltPoly

/-- Trigonometric identity $g_n(2\cos\theta)\sin\theta = (-1)^{\lfloor n/2 \rfloor}
\sin((n + 1)\theta)$ for all $n \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
theorem aeval_two_mul_cos_altContPoly_mul_sin (n : ℕ) (θ : ℝ) :
    (Polynomial.aeval (2 * Real.cos θ) (altContPoly n)) * Real.sin θ =
      (-1) ^ (n / 2) * Real.sin (((n : ℝ) + 1) * θ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp only [zero_add, altContPoly_one, Polynomial.aeval_X, Nat.reduceDiv, pow_zero, one_mul,
        Nat.cast_one]
      rw [show (1 + 1 : ℝ) * θ = 2 * θ by ring, Real.sin_two_mul]
      ring
    · have ih0 := ih k (by omega)
      have ih1 := ih (k + 1) (by omega)
      rw [altContPoly_add_two k]
      simp only [map_add, map_mul, Polynomial.aeval_X, map_pow, map_neg, map_one]
      rw [add_mul, mul_assoc ((-1 : ℝ) ^ (k + 1) * (2 * Real.cos θ)), ih1, ih0]
      have hdiv2 : (k + 2) / 2 = k / 2 + 1 := Nat.add_div_right k (by positivity)
      have hsgn1 : (-1 : ℝ) ^ (k + 1) * (-1) ^ ((k + 1) / 2) = (-1) ^ ((k + 2) / 2) := by
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have h1 : (2 * m + 1) / 2 = m := by omega
          have h2 : (2 * m + 2) / 2 = m + 1 := by omega
          rw [h1, h2]
          simp [pow_add, pow_mul]
        · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          have h2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
          rw [h1, h2]
          have hev : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
            rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
            norm_num
          rw [hev, one_mul]
      have hsgn0 : (-1 : ℝ) ^ (k / 2) = -((-1) ^ ((k + 2) / 2)) := by
        rw [hdiv2, pow_succ]
        ring
      have htrig :
          2 * Real.cos θ * Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) -
              Real.sin (((k : ℝ) + 1) * θ) =
            Real.sin ((((k + 2 : ℕ) : ℝ) + 1) * θ) := by
        push_cast
        have ha : (k + 2 + 1 : ℝ) * θ = (k + 1 + 1 : ℝ) * θ + θ := by ring
        have hb : (k + 1 : ℝ) * θ = (k + 1 + 1 : ℝ) * θ - θ := by ring
        rw [ha, hb, Real.sin_add, Real.sin_sub]
        ring
      calc
        (-1 : ℝ) ^ (k + 1) * (2 * Real.cos θ) *
              ((-1) ^ ((k + 1) / 2) * Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ)) +
            (-1) ^ (k / 2) * Real.sin (((k : ℝ) + 1) * θ)
          = ((-1 : ℝ) ^ (k + 1) * (-1) ^ ((k + 1) / 2)) *
              (2 * Real.cos θ * Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ)) +
            (-1) ^ (k / 2) * Real.sin (((k : ℝ) + 1) * θ) := by ring
        _ = (-1 : ℝ) ^ ((k + 2) / 2) *
              (2 * Real.cos θ * Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) -
                Real.sin (((k : ℝ) + 1) * θ)) := by
              rw [hsgn1, hsgn0]
              ring
        _ = (-1 : ℝ) ^ ((k + 2) / 2) * Real.sin ((((k + 2 : ℕ) : ℝ) + 1) * θ) := by rw [htrig]

private theorem aeval_altContPoly_cos_eq_zero {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    Polynomial.aeval (2 * Real.cos (Real.pi * (j : ℝ) / (n + 1))) (altContPoly n) = 0 := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  set θ : ℝ := Real.pi * (j : ℝ) / (n + 1)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hj_lt : (j : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hjn
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos hj_pos) hden
  have hθ_lt_pi : θ < Real.pi := by
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have hm : ((n : ℝ) + 1) * θ = (j : ℝ) * Real.pi := by
    dsimp [θ]
    field_simp [hden.ne']
  have hmul := aeval_two_mul_cos_altContPoly_mul_sin n θ
  rw [hm, Real.sin_nat_mul_pi, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right hsin_ne

private theorem injOn_two_mul_cos_Icc (n : ℕ) :
    Set.InjOn (fun j : ℕ ↦ 2 * Real.cos (Real.pi * (j : ℝ) / (n + 1))) (Finset.Icc 1 n) := by
  intro i hi j hj hij
  rcases Finset.mem_coe.mp hi |> Finset.mem_Icc.mp with ⟨hi1, hin⟩
  rcases Finset.mem_coe.mp hj |> Finset.mem_Icc.mp with ⟨hj1, hjn⟩
  have hcos : Real.cos (Real.pi * (i : ℝ) / (n + 1)) =
      Real.cos (Real.pi * (j : ℝ) / (n + 1)) := by linarith
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmem : ∀ k : ℕ, k ≤ n → Real.pi * (k : ℝ) / (n + 1) ∈ Set.Icc 0 Real.pi := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_trans hk (Nat.le_succ n)
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hden]
    nlinarith [Real.pi_pos]
  have heq := Real.strictAntiOn_cos.injOn (hmem i hin) (hmem j hjn) hcos
  have hcast : (i : ℝ) = (j : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmul : Real.pi * (i : ℝ) = Real.pi * (j : ℝ) := by
      rwa [div_left_inj₀ hden.ne'] at heq
    exact mul_left_cancel₀ hpi hmul
  exact_mod_cast hcast

/-- Exact factorization of $g_n$ over $\mathbb{R}[X]$ into distinct linear factors at
$2\cos(\pi j / (n + 1))$ ($1 \le j \le n$). -/
theorem altContPoly_map_real_eq_prod (n : ℕ) :
    Polynomial.map (Int.castRingHom ℝ) (altContPoly n) =
      (-1) ^ (n / 2) *
        ∏ j ∈ Finset.Icc 1 n,
          (Polynomial.X - Polynomial.C (2 * Real.cos (Real.pi * (j : ℝ) / (n + 1)))) := by
  set p : Polynomial ℝ := Polynomial.map (Int.castRingHom ℝ) (altContPoly n)
  set r : ℕ → ℝ := fun j ↦ 2 * Real.cos (Real.pi * (j : ℝ) / (n + 1))
  set q : Polynomial ℝ := ∏ j ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (r j))
  have hmonic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hdvd : q ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 (r i - r j) (sub_ne_zero.mpr ((injOn_two_mul_cos_Icc n).ne hi hj hij)))
    · intro j hj
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
        show p = Polynomial.map (algebraMap ℤ ℝ) (altContPoly n) from rfl,
        Polynomial.eval_map_algebraMap]
      exact aeval_altContPoly_cos_eq_zero hj
  have hp_deg : p.natDegree ≤ q.natDegree := by
    have hq_deg : q.natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
      simp
    rw [hq_deg]
    exact (Polynomial.natDegree_map_le).trans_eq (altContPoly_natDegree n)
  have hp_lc : Polynomial.C p.leadingCoeff = ((-1 : Polynomial ℝ) ^ (n / 2)) := by
    have hmap_lc : p.leadingCoeff = ((altContPoly n).leadingCoeff : ℝ) := by
      apply Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero
      rw [altContPoly_leadingCoeff]
      simp
    rw [hmap_lc, altContPoly_leadingCoeff]
    simp
  have heq := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hmonic hdvd hp_deg
  rwa [hp_lc] at heq

/-- Exact factorization of $g_n$ over $\mathbb{C}[X]$ with explicit leading sign
$(-1)^{\lfloor n/2 \rfloor}$. -/
theorem altContPoly_map_complex_eq_prod (n : ℕ) :
    Polynomial.map (Int.castRingHom ℂ) (altContPoly n) =
      (-1) ^ (n / 2) *
        ∏ j ∈ Finset.Icc 1 n,
          (Polynomial.X -
            Polynomial.C
              (expTwoPiI ((j : ℝ) / (2 * n + 2)) + expTwoPiI (-(j : ℝ) / (2 * n + 2)))) := by
  have hcomp : (Complex.ofRealHom).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
    ext x
    simp
  rw [← hcomp, ← Polynomial.map_map, altContPoly_map_real_eq_prod]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.ofRealHom_eq_coe]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [expTwoPiI_div_two_mul_add_two]

/-- Factorization of $g_n$ over $\mathbb{C}[X]$ with existential sign
$\varepsilon \in \{1, -1\}$. -/
theorem exists_sign_altContPoly_map_complex_eq_prod (n : ℕ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Polynomial.map (Int.castRingHom ℂ) (altContPoly n) =
        Polynomial.C (ε : ℂ) *
          ∏ j ∈ Finset.Icc 1 n,
            (Polynomial.X -
              Polynomial.C
                (expTwoPiI ((j : ℝ) / (2 * n + 2)) + expTwoPiI (-(j : ℝ) / (2 * n + 2)))) := by
  refine ⟨(-1 : ℤ) ^ (n / 2), neg_one_pow_eq_or ℤ (n / 2), ?_⟩
  rw [altContPoly_map_complex_eq_prod]
  simp

/-- A real number $x$ is a root of $g_n$ if and only if $x = 2\cos(\pi j / (n + 1))$ for some
$1 \le j \le n$. -/
theorem aeval_altContPoly_eq_zero_iff (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (altContPoly n) = 0 ↔
      ∃ j ∈ Finset.Icc 1 n, x = 2 * Real.cos (Real.pi * (j : ℝ) / (n + 1)) := by
  have heval : Polynomial.aeval x (altContPoly n) =
      Polynomial.eval x (Polynomial.map (Int.castRingHom ℝ) (altContPoly n)) :=
    (Polynomial.eval_map_algebraMap (altContPoly n) x).symm
  rw [heval, altContPoly_map_real_eq_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
    Finset.prod_eq_zero_iff, sub_eq_zero]
  have hsgn : (-1 : ℝ) ^ (n / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [hsgn]

end RootsOfAltPoly

/-! ### 3. Cassini-type identity and weights of shifted alternating loops -/

section CassiniAndShiftedLoops

/-- Zero-indexed Cassini-type identity $g_{n+1}^2 + g_{n+2} g_n = 1$ in $\mathbb{Z}[X]$. -/
theorem altContPoly_succ_sq_add_mul_eq_one (n : ℕ) :
    altContPoly (n + 1) ^ 2 + altContPoly (n + 2) * altContPoly n = 1 := by
  induction n with
  | zero =>
    rw [altContPoly_zero, altContPoly_one, altContPoly_two]
    ring
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 1) + 2 from rfl, altContPoly_add_two (n + 1)]
    have hprev : altContPoly n = altContPoly (n + 2) -
        Polynomial.C ((-1) ^ (n + 1)) * Polynomial.X * altContPoly (n + 1) := by
      rw [altContPoly_add_two n]
      ring
    have hsgn : Polynomial.C ((-1 : ℤ) ^ (n + 1 + 1)) = -Polynomial.C ((-1 : ℤ) ^ (n + 1)) := by
      rw [pow_succ, mul_neg_one, Polynomial.C_neg]
    rw [hsgn]
    calc
      altContPoly (n + 2) ^ 2 +
            (-Polynomial.C ((-1) ^ (n + 1)) * Polynomial.X * altContPoly (n + 2) +
              altContPoly (n + 1)) * altContPoly (n + 1)
        = altContPoly (n + 1) ^ 2 +
            altContPoly (n + 2) *
              (altContPoly (n + 2) -
                Polynomial.C ((-1) ^ (n + 1)) * Polynomial.X * altContPoly (n + 1)) := by ring
      _ = altContPoly (n + 1) ^ 2 + altContPoly (n + 2) * altContPoly n := by rw [← hprev]
      _ = 1 := ih

/-- Cassini-type identity $g_n^2 + g_{n+1} g_{n-1} = 1$ in $\mathbb{Z}[X]$ for $n \ge 1$. -/
theorem altContPoly_sq_add_mul_eq_one {n : ℕ} (hn : 1 ≤ n) :
    altContPoly n ^ 2 + altContPoly (n + 1) * altContPoly (n - 1) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using altContPoly_succ_sq_add_mul_eq_one k

/-- Continuant polynomial of the shifted alternating tuple:
$f_{n+1}(\lambda, \mathbf{m}) = g_{n+1}(\lambda) + c \lambda g_n(\lambda)$. -/
theorem contPolyList_altShiftedSeq (n : ℕ) (c : ℤ) :
    contPolyList (altShiftedSeq n c) =
      altContPoly (n + 1) + Polynomial.C c * Polynomial.X * altContPoly n := by
  rw [altShiftedSeq_def, contPolyList_concat_add, ← altPrefixList_succ,
    contPolyList_altPrefixList, contPolyList_altPrefixList]

/-- For $q > 0$, the shifted alternating tuple `altShiftedSeq n c` is a conductor path for $q$ if
and only if $g_j(\sqrt{q}) \neq 0$ for every $1 \le j \le n$. -/
theorem isConductorPath_altShiftedSeq_iff {q : ℝ} (hq : 0 < q) (n : ℕ) (c : ℤ) :
    IsConductorPath q (altShiftedSeq n c) ↔
      ∀ j ∈ Finset.Icc 1 n, Polynomial.aeval (Real.sqrt q) (altContPoly j) ≠ 0 := by
  rw [isConductorPath_iff_contPolyList hq]
  simp only [altShiftedSeq_ne_nil, ne_eq, not_false_eq_true, length_altShiftedSeq,
    Nat.add_sub_cancel, true_and]
  refine forall₂_congr fun j hj ↦ ?_
  rw [take_altShiftedSeq (Finset.mem_Icc.mp hj).2, contPolyList_altPrefixList]

/-- Continued-fraction value of a valid shifted alternating path:
$c(q, \mathbf{m}) = c + \frac{g_{n+1}(\sqrt{q})}{\sqrt{q} \, g_n(\sqrt{q})}$. -/
theorem contFracVal_altShiftedSeq {q : ℝ} (hq : 0 < q) {n : ℕ} {c : ℤ}
    (h : IsConductorPath q (altShiftedSeq n c)) :
    contFracVal q (altShiftedSeq n c) =
      (c : ℝ) + Polynomial.aeval (Real.sqrt q) (altContPoly (n + 1)) /
        (Real.sqrt q * Polynomial.aeval (Real.sqrt q) (altContPoly n)) := by
  have hsqrt : Real.sqrt q ≠ 0 := (Real.sqrt_pos_of_pos hq).ne'
  have hgn : Polynomial.aeval (Real.sqrt q) (contPolyList (altPrefixList n)) ≠ 0 := by
    simpa using h.aeval_sqrt_contPolyList_dropLast_ne_zero hq
  rw [contFracVal_eq_contPolyList_div hq h, dropLast_altShiftedSeq, altShiftedSeq_def,
    aeval_contPolyList_concat_add_div hsqrt _ _ _ hgn, ← altPrefixList_succ,
    contPolyList_altPrefixList, contPolyList_altPrefixList, add_comm]

/-- Weight of a valid shifted alternating path:
$w(q, \mathbf{m}) = |g_n(\sqrt{q})|$. -/
theorem pathWeight_altShiftedSeq {q : ℝ} (hq : 0 < q) {n : ℕ} {c : ℤ}
    (h : IsConductorPath q (altShiftedSeq n c)) :
    pathWeight q (altShiftedSeq n c) = |Polynomial.aeval (Real.sqrt q) (altContPoly n)| := by
  rw [pathWeight_eq_abs_contPolyList hq h, dropLast_altShiftedSeq, contPolyList_altPrefixList]

private theorem sq_aeval_altContPoly_mul_of_mem_loop {n : ℕ} (hn : 1 ≤ n) {c : ℤ} {q : ℝ}
    (hq : 0 < q) (hloop : altShiftedSeq n c ∈ conductorLoopSet q) :
    (Polynomial.aeval (Real.sqrt q) (altContPoly n)) ^ 2 *
        (1 + (c : ℝ) * q * ((c : ℝ) + (-1 : ℝ) ^ n)) = 1 := by
  rw [mem_conductorLoopSet_iff, isConductorLoop_def] at hloop
  rcases hloop with ⟨hpath, hval⟩
  set s : ℝ := Real.sqrt q
  set G : ℝ := Polynomial.aeval s (altContPoly n)
  have hsqrt : s ≠ 0 := (Real.sqrt_pos_of_pos hq).ne'
  have hgn : G ≠ 0 :=
    (isConductorPath_altShiftedSeq_iff hq n c).mp hpath n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  rw [contFracVal_altShiftedSeq hq hpath] at hval
  have hgn1 : Polynomial.aeval s (altContPoly (n + 1)) = -(c : ℝ) * s * G := by
    have hdiv : Polynomial.aeval s (altContPoly (n + 1)) / (s * G) = -(c : ℝ) := by linarith
    have := (div_eq_iff (mul_ne_zero hsqrt hgn)).mp hdiv
    linarith
  have hcass : Polynomial.aeval s
      (altContPoly n ^ 2 + altContPoly (n + 1) * altContPoly (n - 1)) = 1 := by
    rw [altContPoly_sq_add_mul_eq_one hn, map_one]
  have hrec : Polynomial.aeval s (altContPoly (n - 1)) =
      Polynomial.aeval s (altContPoly (n + 1)) + (-1 : ℝ) ^ (n + 1) * s * G := by
    have h1 := congr_arg (Polynomial.aeval s) (altContPoly_succ_of_one_le hn)
    simp only [map_add, map_mul, Polynomial.aeval_X, map_pow, map_neg, map_one] at h1
    rw [pow_succ]
    linarith
  simp only [map_add, map_pow, map_mul] at hcass
  rw [hrec, hgn1] at hcass
  have hsq : s * s = q := Real.mul_self_sqrt hq.le
  have hsgn : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
  rw [hsgn] at hcass
  calc
    G ^ 2 * (1 + (c : ℝ) * q * ((c : ℝ) + (-1 : ℝ) ^ n))
      = G ^ 2 + (-(c : ℝ) * s * G) * (-(c : ℝ) * s * G + -((-1 : ℝ) ^ n) * s * G) := by
          rw [← hsq]
          ring
    _ = 1 := hcass

/-- Exact closed-form weight formula for any shifted alternating loop $\mathbf{m} \in L(q)$
($n \ge 1$, $q > 0$): $w(q, \mathbf{m}) = 1 / \sqrt{|1 + c q (c + (-1)^n)|}$. -/
theorem pathWeight_altShiftedSeq_eq_inv_sqrt {n : ℕ} (hn : 1 ≤ n) {c : ℤ} {q : ℝ} (hq : 0 < q)
    (hloop : altShiftedSeq n c ∈ conductorLoopSet q) :
    pathWeight q (altShiftedSeq n c) =
      1 / Real.sqrt |1 + (c : ℝ) * q * ((c : ℝ) + (-1 : ℝ) ^ n)| := by
  have hpath : IsConductorPath q (altShiftedSeq n c) :=
    ((mem_conductorLoopSet_iff _ _).mp hloop).isConductorPath
  have hsq := sq_aeval_altContPoly_mul_of_mem_loop hn hq hloop
  set D : ℝ := 1 + (c : ℝ) * q * ((c : ℝ) + (-1 : ℝ) ^ n)
  set G : ℝ := Polynomial.aeval (Real.sqrt q) (altContPoly n)
  have hD_pos : 0 < D := by
    by_contra! hle
    have hnonpos : G ^ 2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg G) hle
    linarith
  rw [pathWeight_altShiftedSeq hq hpath, abs_of_pos hD_pos]
  have hG2 : |G| ^ 2 = (1 / Real.sqrt D) ^ 2 := by
    rw [sq_abs, one_div, inv_pow, Real.sq_sqrt hD_pos.le, ← one_div, eq_div_iff hD_pos.ne']
    exact hsq
  exact (sq_eq_sq₀ (abs_nonneg G) (by positivity)).mp hG2

/-- When $c = 0$ or $c = (-1)^{n+1}$, any shifted alternating loop $\mathbf{m} \in L(q)$ ($n \ge 1$,
$q > 0$) has unit weight $w(q, \mathbf{m}) = 1$. -/
theorem pathWeight_altShiftedSeq_eq_one_of_zero_or_sign {n : ℕ} (hn : 1 ≤ n) {c : ℤ}
    (hc : c = 0 ∨ c = (-1) ^ (n + 1)) {q : ℝ} (hq : 0 < q)
    (hloop : altShiftedSeq n c ∈ conductorLoopSet q) :
    pathWeight q (altShiftedSeq n c) = 1 := by
  rw [pathWeight_altShiftedSeq_eq_inv_sqrt hn hq hloop]
  have hzero : (c : ℝ) * q * ((c : ℝ) + (-1 : ℝ) ^ n) = 0 := by
    rcases hc with rfl | rfl
    · simp
    · have hsgn : (((-1 : ℤ) ^ (n + 1) : ℤ) : ℝ) + (-1 : ℝ) ^ n = 0 := by
        push_cast
        rw [pow_succ]
        ring
      rw [hsgn, mul_zero]
  rw [hzero]
  simp

/-- For $n \ge 1$, $c \in \mathbb{Z} \setminus \{0, (-1)^{n+1}\}$, and $q > 0$, every loop
$\mathbf{m} = (1, -1, \dots, (-1)^{n-1}, (-1)^n + c) \in L(q)$ has non-unit weight
$w(q, \mathbf{m}) \neq 1$. -/
theorem pathWeight_altShiftedSeq_ne_one {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : c ≠ 0)
    (hc1 : c ≠ (-1) ^ (n + 1)) {q : ℝ} (hq : 0 < q)
    (hloop : altShiftedSeq n c ∈ conductorLoopSet q) :
    pathWeight q (altShiftedSeq n c) ≠ 1 := by
  have hpath : IsConductorPath q (altShiftedSeq n c) :=
    ((mem_conductorLoopSet_iff _ _).mp hloop).isConductorPath
  have hsq := sq_aeval_altContPoly_mul_of_mem_loop hn hq hloop
  rw [pathWeight_altShiftedSeq hq hpath]
  intro habs1
  have hG2 : (Polynomial.aeval (Real.sqrt q) (altContPoly n)) ^ 2 = 1 := by
    rw [← sq_abs, habs1, one_pow]
  rw [hG2, one_mul] at hsq
  have hprod_zero : (c : ℝ) * q * ((c : ℝ) + (-1 : ℝ) ^ n) = 0 := by linarith
  have hc_real : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hsum_int : c + (-1) ^ n ≠ 0 := by
    intro h0
    apply hc1
    rw [pow_succ]
    omega
  have hsum_real : (c : ℝ) + (-1 : ℝ) ^ n ≠ 0 := by
    exact_mod_cast hsum_int
  exact mul_ne_zero (mul_ne_zero hc_real hq.ne') hsum_real hprod_zero

end CassiniAndShiftedLoops

/-! ### 4. Primitive root-square sets $U_n$, $U$, and density of forbidden conductors in $(0, 4)$ -/

section DensityInZeroFour

/-- Set $U_n = \{(e(j / (2n + 2)) + e(-j / (2n + 2)))^2 : 1 \le j \le n,\, \gcd(j, n + 1) = 1\}$ of
squares of primitive roots of $g_n$. -/
def primRootSqSet (n : ℕ) : Set ℝ :=
  {q : ℝ | ∃ j ∈ Finset.Icc 1 n, Nat.Coprime j (n + 1) ∧
    (q : ℂ) = (expTwoPiI ((j : ℝ) / (2 * n + 2)) + expTwoPiI (-(j : ℝ) / (2 * n + 2))) ^ 2}

theorem primRootSqSet_def (n : ℕ) :
    primRootSqSet n =
      {q : ℝ | ∃ j ∈ Finset.Icc 1 n, Nat.Coprime j (n + 1) ∧
        (q : ℂ) =
          (expTwoPiI ((j : ℝ) / (2 * n + 2)) + expTwoPiI (-(j : ℝ) / (2 * n + 2))) ^ 2} := by rfl

@[simp, grind =]
theorem mem_primRootSqSet_iff (n : ℕ) (q : ℝ) :
    q ∈ primRootSqSet n ↔
      ∃ j ∈ Finset.Icc 1 n, Nat.Coprime j (n + 1) ∧
        (q : ℂ) =
          (expTwoPiI ((j : ℝ) / (2 * n + 2)) + expTwoPiI (-(j : ℝ) / (2 * n + 2))) ^ 2 := Iff.rfl

/-- Real cosine characterization of $U_n$: $q \in U_n$ iff $q = 4\cos^2(\pi j / (n + 1))$ for some
$1 \le j \le n$ with $\gcd(j, n + 1) = 1$. -/
theorem mem_primRootSqSet_iff_cos (n : ℕ) (q : ℝ) :
    q ∈ primRootSqSet n ↔
      ∃ j ∈ Finset.Icc 1 n, Nat.Coprime j (n + 1) ∧
        q = 4 * Real.cos (Real.pi * (j : ℝ) / (n + 1)) ^ 2 := by
  rw [mem_primRootSqSet_iff]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [expTwoPiI_div_two_mul_add_two]
  have hcast : ((2 * Real.cos (Real.pi * (j : ℝ) / (n + 1)) : ℝ) : ℂ) ^ 2 =
      ((4 * Real.cos (Real.pi * (j : ℝ) / (n + 1)) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_inj]

@[simp]
theorem primRootSqSet_zero : primRootSqSet 0 = ∅ := by
  ext q
  simp [primRootSqSet]

/-- Each set $U_n$ is finite. -/
theorem primRootSqSet_finite (n : ℕ) : (primRootSqSet n).Finite := by
  refine ((Finset.finite_toSet (Finset.Icc 1 n)).image
    (fun j : ℕ ↦ 4 * Real.cos (Real.pi * (j : ℝ) / (n + 1)) ^ 2)).subset ?_
  intro q hq
  rcases (mem_primRootSqSet_iff_cos n q).mp hq with ⟨j, hj, _, rfl⟩
  exact ⟨j, hj, rfl⟩

/-- Every element of $U_n$ lies in the half-open interval $[0, 4)$. -/
theorem primRootSqSet_subset_Ico (n : ℕ) : primRootSqSet n ⊆ Set.Ico 0 4 := by
  intro q hq
  rcases (mem_primRootSqSet_iff_cos n q).mp hq with ⟨j, hj, _, rfl⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  set θ : ℝ := Real.pi * (j : ℝ) / (n + 1)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hj_lt : (j : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hjn
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos hj_pos) hden
  have hθ_lt_pi : θ < Real.pi := by
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)
  have hcs := Real.cos_sq_add_sin_sq θ
  exact ⟨by positivity, by linarith⟩

/-- The union $U = \bigcup_{n=1}^\infty U_n$ of primitive root-square sets. -/
def primRootSqUnion : Set ℝ :=
  ⋃ n ∈ Set.Ici 1, primRootSqSet n

theorem primRootSqUnion_def :
    primRootSqUnion = ⋃ n ∈ Set.Ici 1, primRootSqSet n := by rfl

@[simp, grind =]
theorem mem_primRootSqUnion_iff (q : ℝ) :
    q ∈ primRootSqUnion ↔ ∃ n ≥ 1, q ∈ primRootSqSet n := by
  simp [primRootSqUnion]

theorem primRootSqUnion_subset_Ico : primRootSqUnion ⊆ Set.Ico 0 4 := by
  intro q hq
  rcases (mem_primRootSqUnion_iff q).mp hq with ⟨n, _, hqn⟩
  exact primRootSqSet_subset_Ico n hqn

/-- The sets $U_n$ ($n \ge 1$) are pairwise disjoint. -/
theorem pairwise_disjoint_primRootSqSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) :
    Disjoint (primRootSqSet m) (primRootSqSet n) := by
  rw [Set.disjoint_left]
  intro q hqm hqn
  rcases (mem_primRootSqSet_iff_cos m q).mp hqm with ⟨i, hi, hcop_i, hq_i⟩
  rcases (mem_primRootSqSet_iff_cos n q).mp hqn with ⟨j, hj, hcop_j, hq_j⟩
  rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  have hm_den : (0 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_add_right 1 hm
  have hn_den : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_add_right 1 hn
  set α : ℝ := Real.pi * (i : ℝ) / (m + 1)
  set β : ℝ := Real.pi * (j : ℝ) / (n + 1)
  have hα_mem : α ∈ Set.Icc 0 Real.pi := by
    have hle : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast le_trans him (Nat.le_succ m)
    exact ⟨by positivity, (div_le_iff₀ hm_den).mpr (by nlinarith [Real.pi_pos])⟩
  have hβ_mem : β ∈ Set.Icc 0 Real.pi := by
    have hle : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_trans hjn (Nat.le_succ n)
    exact ⟨by positivity, (div_le_iff₀ hn_den).mpr (by nlinarith [Real.pi_pos])⟩
  have hsq : Real.cos α ^ 2 = Real.cos β ^ 2 := by linarith
  have heq_m_n : ∀ k : ℕ, k ≤ n → Nat.Coprime k (n + 1) →
      α = Real.pi * (k : ℝ) / (n + 1) → m = n := by
    intro k _ hcop_k hαk
    have hmul_real : Real.pi * ((i : ℝ) * ((n : ℝ) + 1)) =
        Real.pi * ((k : ℝ) * ((m : ℝ) + 1)) := by
      have hdiv : Real.pi * (i : ℝ) / (m + 1) = Real.pi * (k : ℝ) / (n + 1) := hαk
      rw [div_eq_div_iff hm_den.ne' hn_den.ne'] at hdiv
      linarith
    have hmul_nat : i * (n + 1) = k * (m + 1) := by
      have := mul_left_cancel₀ Real.pi_pos.ne' hmul_real
      exact_mod_cast this
    have hdvd1 : m + 1 ∣ n + 1 := by
      refine hcop_i.symm.dvd_of_dvd_mul_left ?_
      exact ⟨k, by linarith⟩
    have hdvd2 : n + 1 ∣ m + 1 := by
      refine hcop_k.symm.dvd_of_dvd_mul_left ?_
      exact ⟨i, by linarith⟩
    have hsucc : m + 1 = n + 1 := Nat.dvd_antisymm hdvd1 hdvd2
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hcos_eq | hcos_neg
  · exact hmn (heq_m_n j hjn hcop_j (Real.strictAntiOn_cos.injOn hα_mem hβ_mem hcos_eq))
  · rw [← Real.cos_pi_sub] at hcos_neg
    have hpi_sub_mem : Real.pi - β ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hβ_mem.2], by linarith [hβ_mem.1]⟩
    have hα_sub : α = Real.pi - β := Real.strictAntiOn_cos.injOn hα_mem hpi_sub_mem hcos_neg
    have hle_jn : j ≤ n + 1 := le_trans hjn (Nat.le_succ n)
    have hsub_le : n + 1 - j ≤ n := by omega
    have hcop_sub : Nat.Coprime (n + 1 - j) (n + 1) := by
      rwa [Nat.coprime_self_sub_left hle_jn]
    have hpi_eq : Real.pi - β = Real.pi * ((n + 1 - j : ℕ) : ℝ) / (n + 1) := by
      dsimp [β]
      rw [Nat.cast_sub hle_jn, Nat.cast_add, Nat.cast_one]
      field_simp [hn_den.ne']
    exact hmn (heq_m_n (n + 1 - j) hsub_le hcop_sub (hα_sub.trans hpi_eq))

private theorem zero_mem_primRootSqSet_one : (0 : ℝ) ∈ primRootSqSet 1 := by
  rw [mem_primRootSqSet_iff_cos]
  refine ⟨1, by simp, by decide, ?_⟩
  push_cast
  rw [show Real.pi * 1 / (1 + 1) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

private theorem abs_four_mul_cos_sq_sub_le (x y : ℝ) :
    |4 * Real.cos x ^ 2 - 4 * Real.cos y ^ 2| ≤ 8 * |x - y| := by
  have hdiff : 4 * Real.cos x ^ 2 - 4 * Real.cos y ^ 2 =
      4 * (Real.cos x + Real.cos y) * (Real.cos x - Real.cos y) := by ring
  have hsum_le : |Real.cos x + Real.cos y| ≤ 2 := by
    calc
      |Real.cos x + Real.cos y| ≤ |Real.cos x| + |Real.cos y| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one x) (Real.abs_cos_le_one y)
      _ = 2 := by norm_num
  have hcos_lip : |Real.cos x - Real.cos y| ≤ |x - y| := by
    rw [Real.cos_sub_cos]
    have hsin1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
    have hsin2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
    calc
      |-2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2)|
        = 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * 1 * |(x - y) / 2| := by
            refine mul_le_mul ?_ hsin2 (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hsin1 (by positivity)
      _ = |x - y| := by
            rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            ring
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  calc
    4 * |Real.cos x + Real.cos y| * |Real.cos x - Real.cos y|
      ≤ 4 * 2 * |x - y| := by gcongr
    _ = 8 * |x - y| := by ring

/-- The set $U = \bigcup_{n=1}^\infty U_n$ is dense in $[0, 4)$, i.e., $[0, 4) \subseteq
\overline{U}$. -/
theorem Ico_subset_closure_primRootSqUnion :
    Set.Ico (0 : ℝ) 4 ⊆ closure primRootSqUnion := by
  intro y hy
  rcases hy with ⟨hy0, hy4⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · refine ⟨0, (mem_primRootSqUnion_iff 0).mpr ⟨1, le_rfl, zero_mem_primRootSqSet_one⟩, ?_⟩
    simpa using hε
  · set u : ℝ := Real.sqrt (y / 4)
    have hu_pos : 0 < u := Real.sqrt_pos_of_pos (by linarith)
    have hu_lt_one : u < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    set θ : ℝ := Real.arccos u
    have hcos_θ : Real.cos θ = u := Real.cos_arccos (by linarith) hu_lt_one.le
    have hy_eq : 4 * Real.cos θ ^ 2 = y := by
      rw [hcos_θ, Real.sq_sqrt (by linarith)]
      ring
    have hθ_pos : 0 < θ := by
      have h0 : 0 ≤ θ := Real.arccos_nonneg u
      rcases eq_or_lt_of_le h0 with hzero | hpos
      · exfalso
        have : u = 1 := by rw [← hcos_θ, ← hzero, Real.cos_zero]
        linarith
      · exact hpos
    have hθ_lt_pi : θ < Real.pi := by
      have hle : θ ≤ Real.pi := Real.arccos_le_pi u
      rcases eq_or_lt_of_le hle with hpi | hlt
      · exfalso
        have : u = -1 := by rw [← hcos_θ, hpi, Real.cos_pi]
        linarith
      · exact hlt
    set r : ℝ := θ / Real.pi
    have hr_pos : 0 < r := div_pos hθ_pos Real.pi_pos
    have hr_lt_one : r < 1 := (div_lt_one Real.pi_pos).mpr hθ_lt_pi
    set B : ℕ := max 3 (Nat.ceil (max (8 * Real.pi / ε) (max (1 / r) (1 / (1 - r)))) + 1)
    obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes B
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : 3 ≤ p := le_trans (le_max_left _ _) hpB
      exact_mod_cast (by omega : 0 < p)
    have hgt : max (8 * Real.pi / ε) (max (1 / r) (1 / (1 - r))) < (p : ℝ) := by
      have hceil_lt : Nat.ceil (max (8 * Real.pi / ε) (max (1 / r) (1 / (1 - r)))) < p := by
        have := le_trans (le_max_right 3 _) hpB
        omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hceil_lt)
    have hp_eps : 8 * Real.pi / (p : ℝ) < ε := by
      have h1 : 8 * Real.pi / ε < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hgt
      rw [div_lt_iff₀ hε] at h1
      rw [div_lt_iff₀ hp_pos]
      linarith
    have hpr_gt_one : 1 < (p : ℝ) * r := by
      have h1 : 1 / r < (p : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
      rwa [div_lt_iff₀ hr_pos] at h1
    have hpr_lt : (p : ℝ) * r < (p : ℝ) - 1 := by
      have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt_one
      have h1 : 1 / (1 - r) < (p : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt
      rw [div_lt_iff₀ h1mr] at h1
      linarith
    set j : ℕ := Nat.floor ((p : ℝ) * r)
    have hj_ge : 1 ≤ j := Nat.le_floor (by exact_mod_cast hpr_gt_one.le)
    have hj_le_real : (j : ℝ) ≤ (p : ℝ) * r := Nat.floor_le (by positivity)
    have hj_lt_succ : (p : ℝ) * r < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp_ge_two : 2 ≤ p := hp_prime.two_le
    have hj_le_pred : j ≤ p - 1 := by
      have hlt_p : (j : ℝ) < (p : ℝ) - 1 := lt_of_le_of_lt hj_le_real hpr_lt
      have hlt_nat : j < p := by
        have : (j : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hcop : Nat.Coprime j p := by
      rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    set q : ℝ := 4 * Real.cos (Real.pi * (j : ℝ) / p) ^ 2
    have hq_mem : q ∈ primRootSqUnion := by
      rw [mem_primRootSqUnion_iff]
      refine ⟨p - 1, by omega, ?_⟩
      rw [mem_primRootSqSet_iff_cos]
      have hsucc : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
      refine ⟨j, Finset.mem_Icc.mpr ⟨hj_ge, hj_le_pred⟩, ?_, ?_⟩
      · rwa [hsucc]
      · simp [q, ← Nat.cast_add_one, hsucc]
    refine ⟨q, hq_mem, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, ← hy_eq]
    have hang_diff : |Real.pi * (j : ℝ) / (p : ℝ) - θ| ≤ Real.pi / (p : ℝ) := by
      have hθ_eq : θ = Real.pi * r := by
        dsimp [r]
        exact (mul_div_cancel₀ θ Real.pi_pos.ne').symm
      rw [hθ_eq, show Real.pi * (j : ℝ) / (p : ℝ) - Real.pi * r =
          Real.pi * ((j : ℝ) / (p : ℝ) - r) by ring,
        abs_mul, abs_of_pos Real.pi_pos]
      have habs_r : |(j : ℝ) / (p : ℝ) - r| ≤ 1 / (p : ℝ) := by
        rw [div_sub' hp_pos.ne', abs_div, abs_of_pos hp_pos, div_le_div_iff_of_pos_right hp_pos,
          abs_le]
        exact ⟨by linarith, by linarith⟩
      calc
        Real.pi * |(j : ℝ) / (p : ℝ) - r| ≤ Real.pi * (1 / (p : ℝ)) := by gcongr
        _ = Real.pi / (p : ℝ) := by ring
    calc
      |q - 4 * Real.cos θ ^ 2| ≤ 8 * |Real.pi * (j : ℝ) / (p : ℝ) - θ| :=
          abs_four_mul_cos_sq_sub_le _ _
      _ ≤ 8 * (Real.pi / (p : ℝ)) := by gcongr
      _ = 8 * Real.pi / (p : ℝ) := by ring
      _ < ε := hp_eps

private theorem mem_biUnion_primRootSqSet_of_aeval_sqrt_eq_zero {m : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hzero : Polynomial.aeval (Real.sqrt x) (altContPoly m) = 0) :
    ∃ d ∈ Finset.Icc 1 m, x ∈ primRootSqSet d := by
  obtain ⟨j, hj, hsqrt_eq⟩ := (aeval_altContPoly_eq_zero_iff m (Real.sqrt x)).mp hzero
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
  have hx_eq : x = 4 * Real.cos (Real.pi * (j : ℝ) / (m + 1)) ^ 2 := by
    calc
      x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx).symm
      _ = (2 * Real.cos (Real.pi * (j : ℝ) / (m + 1))) ^ 2 := by rw [hsqrt_eq]
      _ = 4 * Real.cos (Real.pi * (j : ℝ) / (m + 1)) ^ 2 := by ring
  set g : ℕ := Nat.gcd j (m + 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (m + 1) hj1
  set j' : ℕ := j / g
  set M' : ℕ := (m + 1) / g
  have hj_mul : j' * g = j := Nat.div_mul_cancel (Nat.gcd_dvd_left j (m + 1))
  have hM_mul : M' * g = m + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right j (m + 1))
  have hj'_pos : 1 ≤ j' := by
    rcases Nat.eq_zero_or_pos j' with hj'0 | hpos
    · rw [hj'0, zero_mul] at hj_mul
      omega
    · exact hpos
  have hj'_lt : j' < M' := by
    have hlt : j' * g < M' * g := by omega
    exact (Nat.mul_lt_mul_right hg_pos).mp hlt
  have hM'_ge : 2 ≤ M' := by omega
  set d : ℕ := M' - 1
  have hd_succ : d + 1 = M' := Nat.sub_add_cancel (by omega)
  have hd_le_m : d ≤ m := by
    have hle : M' ≤ m + 1 := Nat.div_le_self (m + 1) g
    omega
  refine ⟨d, Finset.mem_Icc.mpr ⟨by omega, hd_le_m⟩, ?_⟩
  rw [mem_primRootSqSet_iff_cos]
  refine ⟨j', Finset.mem_Icc.mpr ⟨hj'_pos, by omega⟩, ?_, ?_⟩
  · rw [hd_succ]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  · have hdiv_eq : Real.pi * (j : ℝ) / (m + 1) = Real.pi * (j' : ℝ) / (d + 1) := by
      have hj_cast : (j : ℝ) = (j' : ℝ) * (g : ℝ) := by exact_mod_cast hj_mul.symm
      have hm_cast : (m : ℝ) + 1 = ((d : ℝ) + 1) * (g : ℝ) := by
        have : m + 1 = (d + 1) * g := by rw [hd_succ, hM_mul]
        exact_mod_cast this
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hd_ne : (d : ℝ) + 1 ≠ 0 := by positivity
      rw [hj_cast, hm_cast]
      field_simp [hg_ne, hd_ne]
    rwa [hdiv_eq] at hx_eq

private theorem aeval_sqrt_altContPoly_eq_zero_of_mem_primRootSqSet {n : ℕ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ primRootSqSet n) :
    Polynomial.aeval (Real.sqrt t₀) (altContPoly n) = 0 := by
  rcases (mem_primRootSqSet_iff_cos n t₀).mp ht₀ with ⟨j, hj, _, rfl⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  rw [aeval_altContPoly_eq_zero_iff]
  have hsqrt :
      Real.sqrt (4 * Real.cos (Real.pi * (j : ℝ) / (n + 1)) ^ 2) =
        |2 * Real.cos (Real.pi * (j : ℝ) / (n + 1))| := by
    rw [show 4 * Real.cos (Real.pi * (j : ℝ) / (n + 1)) ^ 2 =
        (2 * Real.cos (Real.pi * (j : ℝ) / (n + 1))) ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  by_cases hnonneg : 0 ≤ 2 * Real.cos (Real.pi * (j : ℝ) / (n + 1))
  · exact ⟨j, hj, abs_of_nonneg hnonneg⟩
  · push Not at hnonneg
    refine ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [abs_of_neg hnonneg]
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    have hle : j ≤ n + 1 := by omega
    have hang : Real.pi * ((n + 1 - j : ℕ) : ℝ) / (n + 1) =
        Real.pi - Real.pi * (j : ℝ) / (n + 1) := by
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      field_simp [hden]
    rw [hang, Real.cos_pi_sub]
    ring

private theorem exists_right_interval_no_roots {n : ℕ} {t₀ : ℝ}
    (ht₀_nonneg : 0 ≤ t₀) (ht₀_lt_four : t₀ < 4) :
    ∃ t₁ ∈ Set.Ioo t₀ 4, ∀ x ∈ Set.Ioc t₀ t₁, ∀ m ∈ Finset.Icc 1 (n + 1),
      Polynomial.aeval (Real.sqrt x) (altContPoly m) ≠ 0 := by
  set Ufin : Set ℝ := ⋃ k ∈ Finset.Icc 1 (n + 1), primRootSqSet k
  have hUfin_finite : Ufin.Finite :=
    (Finset.finite_toSet (Finset.Icc 1 (n + 1))).biUnion fun k _ ↦ primRootSqSet_finite k
  have hdiff_closed : IsClosed (Ufin \ {t₀}) := (hUfin_finite.subset Set.sdiff_subset).isClosed
  have ht₀_mem_compl : t₀ ∈ (Ufin \ {t₀})ᶜ := by simp
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ :=
    Metric.isOpen_iff.mp hdiff_closed.isOpen_compl t₀ ht₀_mem_compl
  set t₁ : ℝ := min ((t₀ + 4) / 2) (t₀ + δ₀ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min (by linarith) (by linarith)
  have ht₁_lt_four : t₁ < 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨t₁, ⟨ht₀_lt_t₁, ht₁_lt_four⟩, ?_⟩
  intro x hx m hm hzero
  have hx_nonneg : 0 ≤ x := le_trans ht₀_nonneg hx.1.le
  obtain ⟨d, hd, hxd⟩ := mem_biUnion_primRootSqSet_of_aeval_sqrt_eq_zero hx_nonneg hzero
  have hd_le : d ≤ n + 1 := le_trans (Finset.mem_Icc.mp hd).2 (Finset.mem_Icc.mp hm).2
  have hxU : x ∈ Ufin :=
    Set.mem_biUnion (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, hd_le⟩) hxd
  have hdist : dist x t₀ < δ₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    have : x ≤ t₀ + δ₀ / 2 := le_trans hx.2 (min_le_right _ _)
    linarith
  exact hball_sub hdist ⟨hxU, hx.1.ne'⟩

/-- Every point of $U = \bigcup_{n=1}^\infty U_n$ is an accumulation point of the set of forbidden
conductors in $(0, 4)$. -/
theorem primRootSqUnion_subset_derivedSet :
    primRootSqUnion ⊆ derivedSet (forbiddenConductorSet ∩ Set.Ioo 0 4) := by
  intro t₀ ht₀
  rcases (mem_primRootSqUnion_iff t₀).mp ht₀ with ⟨n, hn, ht₀_mem⟩
  rcases primRootSqSet_subset_Ico n ht₀_mem with ⟨ht₀_nonneg, ht₀_lt_four⟩
  obtain ⟨t₁, ⟨ht₀_lt_t₁, ht₁_lt_four⟩, hno_roots⟩ :=
    exists_right_interval_no_roots (n := n) ht₀_nonneg ht₀_lt_four
  set N : ℝ → ℝ := fun x ↦ Polynomial.aeval (Real.sqrt x) (altContPoly (n + 1))
  set D : ℝ → ℝ := fun x ↦ Real.sqrt x * Polynomial.aeval (Real.sqrt x) (altContPoly n)
  have hN_cont : Continuous N :=
    (altContPoly (n + 1)).continuous_aeval.comp Real.continuous_sqrt
  have hD_cont : Continuous D :=
    Real.continuous_sqrt.mul ((altContPoly n).continuous_aeval.comp Real.continuous_sqrt)
  have hgn_t₀ : Polynomial.aeval (Real.sqrt t₀) (altContPoly n) = 0 :=
    aeval_sqrt_altContPoly_eq_zero_of_mem_primRootSqSet ht₀_mem
  have hD_t₀ : D t₀ = 0 := by simp [D, hgn_t₀]
  have hN_t₀_ne : N t₀ ≠ 0 := by
    intro hN0
    have hcass := congr_arg (Polynomial.aeval (Real.sqrt t₀)) (altContPoly_sq_add_mul_eq_one hn)
    simp only [map_add, map_pow, map_mul, map_one, hgn_t₀, show Polynomial.aeval (Real.sqrt t₀)
      (altContPoly (n + 1)) = N t₀ from rfl, hN0] at hcass
    norm_num at hcass
  have hN_abs_pos : 0 < |N t₀| := abs_pos.mpr hN_t₀_ne
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  set b : ℝ := min t₁ (t₀ + ε / 2)
  have ht₀_lt_b : t₀ < b := lt_min ht₀_lt_t₁ (by linarith)
  have hb_le_t₁ : b ≤ t₁ := min_le_left _ _
  set R : ℝ → ℝ := fun x ↦ N x / D x
  set k : ℕ := max 3 (Nat.ceil |R b| + 1)
  have hk_ge_three : 3 ≤ k := le_max_left _ _
  have hRb_lt_k : |R b| < (k : ℝ) := by
    have hlt : Nat.ceil |R b| < k := by
      have := le_max_right 3 (Nat.ceil |R b| + 1)
      omega
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
  obtain ⟨δ₁, hδ₁_pos, hN_close⟩ :=
    Metric.continuousAt_iff.mp (hN_cont.continuousAt (x := t₀)) (|N t₀| / 2) (half_pos hN_abs_pos)
  have htarget_pos : 0 < |N t₀| / (2 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨δ₂, hδ₂_pos, hD_close⟩ :=
    Metric.continuousAt_iff.mp (hD_cont.continuousAt (x := t₀))
      (|N t₀| / (2 * ((k : ℝ) + 1))) htarget_pos
  set a : ℝ := min ((t₀ + b) / 2) (t₀ + min (δ₁ / 2) (δ₂ / 2))
  have ht₀_lt_a : t₀ < a := by
    refine lt_min (by linarith) ?_
    have : 0 < min (δ₁ / 2) (δ₂ / 2) := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
    linarith
  have ha_lt_b : a < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha_mem : a ∈ Set.Ioc t₀ t₁ := ⟨ht₀_lt_a, le_trans ha_lt_b.le hb_le_t₁⟩
  have hDa_ne : D a ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos_of_pos (lt_of_le_of_lt ht₀_nonneg ht₀_lt_a)).ne'
      (hno_roots a ha_mem n (Finset.mem_Icc.mpr ⟨hn, Nat.le_succ n⟩))
  have hNa_ge : |N t₀| / 2 ≤ |N a| := by
    have hdist : dist a t₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_a)]
      have h1 : a ≤ t₀ + min (δ₁ / 2) (δ₂ / 2) := min_le_right _ _
      have h2 : min (δ₁ / 2) (δ₂ / 2) ≤ δ₁ / 2 := min_le_left _ _
      linarith
    have hlt := hN_close hdist
    rw [Real.dist_eq, abs_sub_comm] at hlt
    have := abs_sub_abs_le_abs_sub (N t₀) (N a)
    linarith
  have hDa_le : |D a| ≤ |N t₀| / (2 * ((k : ℝ) + 1)) := by
    have hdist : dist a t₀ < δ₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_a)]
      have h1 : a ≤ t₀ + min (δ₁ / 2) (δ₂ / 2) := min_le_right _ _
      have h2 : min (δ₁ / 2) (δ₂ / 2) ≤ δ₂ / 2 := min_le_right _ _
      linarith
    have hlt := hD_close hdist
    rw [Real.dist_eq, hD_t₀, sub_zero] at hlt
    exact hlt.le
  have hk_le_Ra : (k : ℝ) ≤ |R a| := by
    rw [show |R a| = |N a| / |D a| from abs_div (N a) (D a)]
    rw [le_div_iff₀ (abs_pos.mpr hDa_ne)]
    calc
      (k : ℝ) * |D a| ≤ ((k : ℝ) + 1) * |D a| := by linarith [abs_nonneg (D a)]
      _ ≤ ((k : ℝ) + 1) * (|N t₀| / (2 * ((k : ℝ) + 1))) := by gcongr
      _ = |N t₀| / 2 := by
            have hkne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hkne]
      _ ≤ |N a| := hNa_ge
  have hcont_absR : ContinuousOn (fun x ↦ |R x|) (Set.Icc a b) := by
    refine continuous_abs.comp_continuousOn (hN_cont.continuousOn.div hD_cont.continuousOn ?_)
    intro x hx
    have hx_Ioc : x ∈ Set.Ioc t₀ t₁ :=
      ⟨lt_of_lt_of_le ht₀_lt_a hx.1, le_trans hx.2 hb_le_t₁⟩
    exact mul_ne_zero (Real.sqrt_pos_of_pos (lt_of_le_of_lt ht₀_nonneg hx_Ioc.1)).ne'
      (hno_roots x hx_Ioc n (Finset.mem_Icc.mpr ⟨hn, Nat.le_succ n⟩))
  obtain ⟨q, hq_Icc, hRq_abs⟩ :=
    intermediate_value_Icc' ha_lt_b.le hcont_absR ⟨hRb_lt_k.le, hk_le_Ra⟩
  have hq_Ioc : q ∈ Set.Ioc t₀ t₁ :=
    ⟨lt_of_lt_of_le ht₀_lt_a hq_Icc.1, le_trans hq_Icc.2 hb_le_t₁⟩
  have hq_pos : 0 < q := lt_of_le_of_lt ht₀_nonneg hq_Ioc.1
  have hq_lt_four : q < 4 := lt_of_le_of_lt hq_Ioc.2 ht₁_lt_four
  have hdist_q : dist q t₀ < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_Ioc.1)]
    have hqb : q ≤ t₀ + ε / 2 := le_trans hq_Icc.2 (min_le_right _ _)
    linarith
  obtain ⟨c, hc_abs, hc_add⟩ : ∃ c : ℤ, c.natAbs = k ∧ (c : ℝ) + R q = 0 := by
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ (k : ℝ))).mp hRq_abs with hpos | hneg
    · exact ⟨-(k : ℤ), by simp, by push_cast; linarith⟩
    · exact ⟨(k : ℤ), by simp, by push_cast; linarith⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc_abs
    omega
  have hc1 : c ≠ (-1) ^ (n + 1) := by
    intro h1
    have habs1 : ((-1 : ℤ) ^ (n + 1)).natAbs = 1 := by
      rcases neg_one_pow_eq_or ℤ (n + 1) with hp | hm
      · simp [hp]
      · simp [hm]
    rw [h1, habs1] at hc_abs
    omega
  have hpath_q : IsConductorPath q (altShiftedSeq n c) := by
    rw [isConductorPath_altShiftedSeq_iff hq_pos]
    intro j hj
    exact hno_roots q hq_Ioc j
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        le_trans (Finset.mem_Icc.mp hj).2 (Nat.le_succ n)⟩)
  have hloop_q : altShiftedSeq n c ∈ conductorLoopSet q := by
    rw [mem_conductorLoopSet_iff, isConductorLoop_def]
    refine ⟨hpath_q, ?_⟩
    rw [contFracVal_altShiftedSeq hq_pos hpath_q]
    exact hc_add
  have hw_ne : pathWeight q (altShiftedSeq n c) ≠ 1 :=
    pathWeight_altShiftedSeq_ne_one hn hc0 hc1 hq_pos hloop_q
  have hforb : q ∈ forbiddenConductorSet := by
    rw [mem_forbiddenConductorSet_iff, isForbiddenConductor_iff]
    exact ⟨hq_pos, altShiftedSeq n c, hloop_q, hw_ne⟩
  exact ⟨q, ⟨hball hdist_q, hforb, hq_pos, hq_lt_four⟩, hq_Ioc.1.ne'⟩

/-- Every point of $[0, 4)$ is an accumulation point of `forbiddenConductorSet ∩ Set.Ioo 0 4`. -/
theorem Ico_subset_derivedSet_forbiddenConductorSet_inter :
    Set.Ico (0 : ℝ) 4 ⊆ derivedSet (forbiddenConductorSet ∩ Set.Ioo 0 4) :=
  Ico_subset_closure_primRootSqUnion.trans
    ((isClosed_derivedSet _).closure_subset_iff.mpr primRootSqUnion_subset_derivedSet)

/-- The open interval $(0, 4)$ is contained in the closure of
`forbiddenConductorSet ∩ Set.Ioo 0 4`. -/
theorem Ioo_subset_closure_forbiddenConductorSet_inter :
    Set.Ioo (0 : ℝ) 4 ⊆ closure (forbiddenConductorSet ∩ Set.Ioo 0 4) :=
  Set.Ioo_subset_Ico_self.trans
    (Ico_subset_derivedSet_forbiddenConductorSet_inter.trans (derivedSet_subset_closure _))

/-- The open interval $(0, 4)$ is contained in the closure of the set of forbidden conductors. -/
theorem Ioo_subset_closure_forbiddenConductorSet :
    Set.Ioo (0 : ℝ) 4 ⊆ closure forbiddenConductorSet :=
  Ioo_subset_closure_forbiddenConductorSet_inter.trans (closure_mono Set.inter_subset_left)

/-- The set of forbidden conductors is dense as a subset of the subspace `Set.Ioo (0 : ℝ) 4`. -/
theorem dense_forbiddenConductorSet_Ioo :
    Dense {x : Set.Ioo (0 : ℝ) 4 | IsForbiddenConductor (x : ℝ)} := by
  intro x
  rw [closure_subtype]
  have himg : Subtype.val '' {y : Set.Ioo (0 : ℝ) 4 | IsForbiddenConductor (y : ℝ)} =
      forbiddenConductorSet ∩ Set.Ioo (0 : ℝ) 4 := by
    ext q
    simp [and_comm]
  rw [himg]
  exact Ioo_subset_closure_forbiddenConductorSet_inter x.2

/-- Every nonempty open subinterval $(a, b) \subseteq (0, 4)$ ($0 \le a < b \le 4$) contains a
forbidden conductor. -/
theorem exists_forbiddenConductor_mem_Ioo (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 4) :
    ∃ q ∈ Set.Ioo a b, IsForbiddenConductor q := by
  let m : ℝ := (a + b) / 2
  have hm_Ioo : m ∈ Set.Ioo (0 : ℝ) 4 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_ab : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_cl : m ∈ closure forbiddenConductorSet :=
    Ioo_subset_closure_forbiddenConductorSet hm_Ioo
  obtain ⟨q, hq_ab, hq_forb⟩ := (mem_closure_iff.mp hm_cl) (Set.Ioo a b) isOpen_Ioo hm_ab
  exact ⟨q, hq_ab, (mem_forbiddenConductorSet_iff q).mp hq_forb⟩

end DensityInZeroFour

end Papers.arxiv_2408_10385

end
