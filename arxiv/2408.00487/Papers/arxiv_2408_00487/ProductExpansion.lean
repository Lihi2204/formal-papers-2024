module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed Algebraic
Structure", arXiv:2408.00487 (staged source dated 2024-08-01), https://arxiv.org/abs/2408.00487v1.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_00487/README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Product Expansion in Powers of the Perturbation Parameter

This module formalizes Appendix A of Riccardo Bonetto and
Hildeberto Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed Algebraic Structure*
(`arXiv:2408.00487`), establishing the combinatorial expansion of finite products of the form
$\prod_{i} (x_i + \varepsilon y_i)$ in powers of the perturbation parameter $\varepsilon$,
both in arbitrary commutative semirings and as univariate polynomials in `R[X]`.

## Main declarations

* `fintypeProdExpansionCoeff`: combinatorial expansion coefficient over an arbitrary finite
  index type `ι` with decidable equality, summing `(∏ i ∈ sᶜ, x i) * (∏ i ∈ s, y i)` over all
  `r`-element subsets `s` of `Finset.univ`.
* `prodExpansionCoeff`: specialization to `Fin n`, corresponding to $C_{n,r}(x; y)$.
* `card_powersetCard_univ`: the number of `r`-element subsets of `Fin n` is `n.choose r`.
* `fintypeProdExpansionCoeff_zero`, `prodExpansionCoeff_zero`,
  `fintypeProdExpansionCoeff_card`, `prodExpansionCoeff_self`,
  `fintypeProdExpansionCoeff_of_lt`, `prodExpansionCoeff_of_lt`,
  `fintypeProdExpansionCoeff_one`, `fintypeProdExpansionCoeff_swap`,
  `fintypeProdExpansionCoeff_map`, `prodExpansionCoeff_map`: boundary, symmetry, and
  ring-homomorphism API lemmas for the expansion coefficients.
* `prod_add_mul_eq_sum_fintypeProdExpansionCoeff`,
  `prod_add_mul_eq_sum_prodExpansionCoeff`: the Appendix A product expansion identity
  `∏ i, (x i + ε * y i) = ∑ r ∈ Finset.range (n + 1), ε ^ r * prodExpansionCoeff n r x y`.
* `prod_C_add_C_mul_X_eq`, `natDegree_prod_C_add_C_mul_X_le`,
  `natDegree_prod_C_add_C_mul_X_eq`, `coeff_prod_C_add_C_mul_X`: polynomial
  form of the expansion in `R[X]`, degree bound (and equality criterion), and coefficient formula.
* `prodExpansionCoeff_two_one`, `prodExpansionCoeff_two_one_witness`: explicit
  `Fin 2` evaluation and concrete integer witness checking `prodExpansionCoeff 2 1`.

## Source correspondence

- `arXiv:2408.00487`, Appendix A (`\label{app:prod_fac}`, `appendix/exp.tex`):
  - Eq. `\label{eq:c_def}` ($C_{n,r}$ and $\binom{n}{r}$ combinations):
    `fintypeProdExpansionCoeff`, `prodExpansionCoeff`, `card_powersetCard_univ`.
  - Eq. `\label{eq:prod}` and the Appendix A Proposition:
    `prod_add_mul_eq_sum_fintypeProdExpansionCoeff`,
    `prod_add_mul_eq_sum_prodExpansionCoeff`, `prod_C_add_C_mul_X_eq`,
    `natDegree_prod_C_add_C_mul_X_le`, `coeff_prod_C_add_C_mul_X`.

## Formalization Notes

In `appendix/exp.tex`, the Appendix A Proposition describes
`\label{eq:prod}` as a polynomial of degree $n$ in $\epsilon$; over a general commutative semiring
its degree in $\epsilon$ is at most $n$, with equality holding when $\prod_{i=1}^n y_i \neq 0$
(formalized in `natDegree_prod_C_add_C_mul_X_le` and
`natDegree_prod_C_add_C_mul_X_eq`). Additionally, the proof display in `appendix/exp.tex`
writes $x^{k_i}$ and $y^{1-k_i}$ omitting the index subscript $i$.
-/

public section

namespace Papers.arxiv_2408_00487

open Finset Polynomial

section Coeff

/-- Combinatorial product-expansion coefficient of degree `r` over a finite index type `ι` with
decidable equality: the sum over all `r`-element subsets `s` of `Finset.univ` of the product of
`x` on `sᶜ` and `y` on `s`. -/
def fintypeProdExpansionCoeff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (r : ℕ) (x y : ι → R) : R :=
  ∑ s ∈ powersetCard r (univ : Finset ι), (∏ i ∈ sᶜ, x i) * (∏ i ∈ s, y i)

/-- Unfolding identity for `fintypeProdExpansionCoeff`. -/
theorem fintypeProdExpansionCoeff_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (r : ℕ) (x y : ι → R) :
    fintypeProdExpansionCoeff r x y =
      ∑ s ∈ powersetCard r (univ : Finset ι), (∏ i ∈ sᶜ, x i) * (∏ i ∈ s, y i) := by
  rfl

/-- Combinatorial product-expansion coefficient $C_{n,r}(x; y)$ over `Fin n`: the sum over all
`r`-element subsets `s` of `Fin n` of the product of `x` on `sᶜ` and `y` on `s`. -/
def prodExpansionCoeff {R : Type*} [CommSemiring R] (n r : ℕ) (x y : Fin n → R) : R :=
  fintypeProdExpansionCoeff r x y

/-- Unfolding identity for `prodExpansionCoeff`. -/
theorem prodExpansionCoeff_def {R : Type*} [CommSemiring R] (n r : ℕ) (x y : Fin n → R) :
    prodExpansionCoeff n r x y =
      ∑ s ∈ powersetCard r (univ : Finset (Fin n)), (∏ i ∈ sᶜ, x i) * (∏ i ∈ s, y i) := by
  rfl

/-- Expresses `prodExpansionCoeff` in terms of `fintypeProdExpansionCoeff`. -/
theorem prodExpansionCoeff_eq_fintypeProdExpansionCoeff {R : Type*} [CommSemiring R]
    (n r : ℕ) (x y : Fin n → R) :
    prodExpansionCoeff n r x y = fintypeProdExpansionCoeff r x y := by
  rfl

/-- The number of `r`-element subsets of `Finset.univ : Finset (Fin n)` is `n.choose r`. -/
theorem card_powersetCard_univ (n r : ℕ) :
    (powersetCard r (univ : Finset (Fin n))).card = n.choose r := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- For `r = 0`, `fintypeProdExpansionCoeff` equals the full product of `x`. -/
theorem fintypeProdExpansionCoeff_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x y : ι → R) :
    fintypeProdExpansionCoeff 0 x y = ∏ i : ι, x i := by
  rw [fintypeProdExpansionCoeff_def, powersetCard_zero, sum_singleton, compl_empty, prod_empty,
    mul_one]

/-- For `r = 0`, `prodExpansionCoeff n 0 x y` equals `∏ i : Fin n, x i`. -/
theorem prodExpansionCoeff_zero {R : Type*} [CommSemiring R] {n : ℕ} (x y : Fin n → R) :
    prodExpansionCoeff n 0 x y = ∏ i : Fin n, x i :=
  fintypeProdExpansionCoeff_zero x y

/-- For `r = Fintype.card ι`, `fintypeProdExpansionCoeff` equals the full product of `y`. -/
theorem fintypeProdExpansionCoeff_card {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x y : ι → R) :
    fintypeProdExpansionCoeff (Fintype.card ι) x y = ∏ i : ι, y i := by
  rw [fintypeProdExpansionCoeff_def, ← card_univ, powersetCard_self, sum_singleton, compl_univ,
    prod_empty, one_mul]

/-- For `r = n`, `prodExpansionCoeff n n x y` equals `∏ i : Fin n, y i`. -/
theorem prodExpansionCoeff_self {R : Type*} [CommSemiring R] {n : ℕ} (x y : Fin n → R) :
    prodExpansionCoeff n n x y = ∏ i : Fin n, y i := by
  simpa only [prodExpansionCoeff_eq_fintypeProdExpansionCoeff, Fintype.card_fin] using
    fintypeProdExpansionCoeff_card x y

/-- For `Fintype.card ι < r`, there are no `r`-element subsets of `ι`, so
`fintypeProdExpansionCoeff r x y = 0`. -/
theorem fintypeProdExpansionCoeff_of_lt {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {r : ℕ} (x y : ι → R) (hr : Fintype.card ι < r) :
    fintypeProdExpansionCoeff r x y = 0 := by
  have hempty : powersetCard r (univ : Finset ι) = ∅ :=
    powersetCard_eq_empty.mpr (by simpa only [card_univ] using hr)
  rw [fintypeProdExpansionCoeff_def, hempty, sum_empty]

/-- For `n < r`, `prodExpansionCoeff n r x y = 0`. -/
theorem prodExpansionCoeff_of_lt {R : Type*} [CommSemiring R] {n r : ℕ} (x y : Fin n → R)
    (hr : n < r) :
    prodExpansionCoeff n r x y = 0 :=
  fintypeProdExpansionCoeff_of_lt x y (by simpa only [Fintype.card_fin] using hr)

/-- For `r = 1`, `fintypeProdExpansionCoeff 1 x y` sums `(∏ i ∈ {j}ᶜ, x i) * y j` over
all `j : ι`. -/
theorem fintypeProdExpansionCoeff_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x y : ι → R) :
    fintypeProdExpansionCoeff 1 x y = ∑ j : ι, (∏ i ∈ {j}ᶜ, x i) * y j := by
  rw [fintypeProdExpansionCoeff_def, powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk, prod_singleton]

/-- Taking complements of `r`-element subsets swaps `x` and `y` in
`fintypeProdExpansionCoeff` whenever `r ≤ Fintype.card ι`. -/
theorem fintypeProdExpansionCoeff_swap {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {r : ℕ} (x y : ι → R) (hr : r ≤ Fintype.card ι) :
    fintypeProdExpansionCoeff r x y =
      fintypeProdExpansionCoeff (Fintype.card ι - r) y x := by
  rw [fintypeProdExpansionCoeff_def, fintypeProdExpansionCoeff_def]
  refine sum_bij' (fun s _ ↦ sᶜ) (fun t _ ↦ tᶜ) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hs' : s.card = r := (mem_powersetCard.mp hs).2
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_compl, hs']
  · intro t ht
    have ht' : t.card = Fintype.card ι - r := (mem_powersetCard.mp ht).2
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_compl, ht', Nat.sub_sub_self hr]
  · intro s _
    exact compl_compl s
  · intro t _
    exact compl_compl t
  · intro s _
    rw [compl_compl, mul_comm]

/-- A ring homomorphism maps `fintypeProdExpansionCoeff r x y` to the expansion coefficient
of the mapped sequences. -/
theorem fintypeProdExpansionCoeff_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [CommSemiring S] (f : R →+* S) (r : ℕ) (x y : ι → R) :
    f (fintypeProdExpansionCoeff r x y) =
      fintypeProdExpansionCoeff r (fun i ↦ f (x i)) (fun i ↦ f (y i)) := by
  simp only [fintypeProdExpansionCoeff_def, map_sum, map_mul, map_prod]

/-- A ring homomorphism maps `prodExpansionCoeff n r x y` to the expansion coefficient of
the mapped tuples. -/
theorem prodExpansionCoeff_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {n : ℕ} (r : ℕ) (x y : Fin n → R) :
    f (prodExpansionCoeff n r x y) =
      prodExpansionCoeff n r (fun i ↦ f (x i)) (fun i ↦ f (y i)) :=
  fintypeProdExpansionCoeff_map f r x y

end Coeff

section Expansion

/-- Product expansion in powers of `ε` over a finite index type `ι` with decidable equality in any
commutative semiring `R`. -/
theorem prod_add_mul_eq_sum_fintypeProdExpansionCoeff {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (x y : ι → R) (ε : R) :
    ∏ i : ι, (x i + ε * y i) =
      ∑ r ∈ range (Fintype.card ι + 1), ε ^ r * fintypeProdExpansionCoeff r x y := by
  calc
    ∏ i : ι, (x i + ε * y i)
        = ∏ i ∈ (univ : Finset ι), (ε * y i + x i) := by
          refine prod_congr rfl fun i _ ↦ ?_
          exact add_comm (x i) (ε * y i)
    _ = ∑ s ∈ (univ : Finset ι).powerset, (∏ i ∈ s, ε * y i) * (∏ i ∈ univ \ s, x i) :=
          Finset.prod_add (fun i ↦ ε * y i) x univ
    _ = ∑ s ∈ (univ : Finset ι).powerset,
          ε ^ s.card * ((∏ i ∈ sᶜ, x i) * (∏ i ∈ s, y i)) := by
          refine sum_congr rfl fun s _ ↦ ?_
          rw [prod_mul_distrib, prod_const, ← compl_eq_univ_sdiff]
          ac_rfl
    _ = ∑ r ∈ range ((univ : Finset ι).card + 1),
          ∑ s ∈ powersetCard r (univ : Finset ι),
            ε ^ s.card * ((∏ i ∈ sᶜ, x i) * (∏ i ∈ s, y i)) := by
          rw [powerset_card_biUnion,
            sum_biUnion fun _ _ _ _ hij ↦ disjoint_powersetCard_of_ne hij _ _]
    _ = ∑ r ∈ range (Fintype.card ι + 1), ε ^ r * fintypeProdExpansionCoeff r x y := by
          rw [card_univ]
          refine sum_congr rfl fun r _ ↦ ?_
          rw [fintypeProdExpansionCoeff_def, mul_sum]
          refine sum_congr rfl fun s hs ↦ ?_
          rw [(mem_powersetCard.mp hs).2]

/-- Product expansion in powers of `ε` over `Fin n` in any commutative semiring `R`. -/
theorem prod_add_mul_eq_sum_prodExpansionCoeff {R : Type*} [CommSemiring R] {n : ℕ}
    (x y : Fin n → R) (ε : R) :
    ∏ i : Fin n, (x i + ε * y i) =
      ∑ r ∈ range (n + 1), ε ^ r * prodExpansionCoeff n r x y := by
  simpa only [Fintype.card_fin, prodExpansionCoeff_eq_fintypeProdExpansionCoeff] using
    prod_add_mul_eq_sum_fintypeProdExpansionCoeff x y ε

end Expansion

section Witness

/-- Explicit expansion of `prodExpansionCoeff 2 1 x y` over any commutative semiring `R`. -/
theorem prodExpansionCoeff_two_one {R : Type*} [CommSemiring R] (x y : Fin 2 → R) :
    prodExpansionCoeff 2 1 x y = x 0 * y 1 + x 1 * y 0 := by
  rw [prodExpansionCoeff_eq_fintypeProdExpansionCoeff, fintypeProdExpansionCoeff_one,
    Fin.sum_univ_two]
  have h0 : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} := by decide
  have h1 : ({(1 : Fin 2)} : Finset (Fin 2))ᶜ = {0} := by decide
  rw [h0, h1, prod_singleton, prod_singleton, add_comm]

/-- Concrete integer witness checking `prodExpansionCoeff 2 1` on `![2, 3]` and
`![5, 7]`. -/
theorem prodExpansionCoeff_two_one_witness :
    prodExpansionCoeff 2 1 (![2, 3] : Fin 2 → ℤ) ![5, 7] = 29 := by
  rw [prodExpansionCoeff_two_one]
  norm_num

end Witness

section PolynomialExpansion

/-- Polynomial form of the Appendix A product expansion in `R[X]` over any commutative semiring
`R`. -/
theorem prod_C_add_C_mul_X_eq {R : Type*} [CommSemiring R] {n : ℕ} (x y : Fin n → R) :
    ∏ i : Fin n, (C (x i) + C (y i) * X) =
      ∑ r ∈ Finset.range (n + 1), C (prodExpansionCoeff n r x y) * X ^ r := by
  calc
    ∏ i : Fin n, (C (x i) + C (y i) * X)
        = ∏ i : Fin n, (C (x i) + X * C (y i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mul_comm (C (y i)) X]
    _ = ∑ r ∈ Finset.range (n + 1),
          X ^ r * prodExpansionCoeff n r (fun i ↦ C (x i)) (fun i ↦ C (y i)) :=
          prod_add_mul_eq_sum_prodExpansionCoeff (fun i ↦ C (x i)) (fun i ↦ C (y i)) X
    _ = ∑ r ∈ Finset.range (n + 1), C (prodExpansionCoeff n r x y) * X ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← prodExpansionCoeff_map (C : R →+* R[X]) r x y, mul_comm]

/-- The natural degree of `∏ i : Fin n, (C (x i) + C (y i) * X)` is at most `n` over any
commutative semiring `R`. -/
theorem natDegree_prod_C_add_C_mul_X_le {R : Type*} [CommSemiring R] {n : ℕ} (x y : Fin n → R) :
    (∏ i : Fin n, (C (x i) + C (y i) * X)).natDegree ≤ n := by
  rw [prod_C_add_C_mul_X_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact (natDegree_le_of_degree_le (degree_C_mul_X_pow_le r _)).trans hrle

/-- The coefficient of `X ^ r` in `∏ i : Fin n, (C (x i) + C (y i) * X)` is
`prodExpansionCoeff n r x y` for every `r : ℕ`. -/
theorem coeff_prod_C_add_C_mul_X {R : Type*} [CommSemiring R] {n : ℕ} (x y : Fin n → R) (r : ℕ) :
    (∏ i : Fin n, (C (x i) + C (y i) * X)).coeff r = prodExpansionCoeff n r x y := by
  rw [prod_C_add_C_mul_X_eq, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hr : r ≤ n
  · rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))]
    · simp only [↓reduceIte]
    · intro k _ hkr
      simp only [hkr.symm, ↓reduceIte]
  · have hlt : n < r := Nat.lt_of_not_ge hr
    rw [prodExpansionCoeff_of_lt x y hlt, Finset.sum_eq_zero]
    intro k hk
    have hklt : k < r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt hlt
    simp only [hklt.ne', ↓reduceIte]

/-- When `∏ i : Fin n, y i ≠ 0`, the natural degree of `∏ i : Fin n, (C (x i) + C (y i) * X)`
equals `n`. -/
theorem natDegree_prod_C_add_C_mul_X_eq {R : Type*} [CommSemiring R] {n : ℕ} (x y : Fin n → R)
    (hy : ∏ i : Fin n, y i ≠ 0) :
    (∏ i : Fin n, (C (x i) + C (y i) * X)).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_prod_C_add_C_mul_X_le x y) ?_
  rwa [coeff_prod_C_add_C_mul_X, prodExpansionCoeff_self]

/-- Concrete errata counterexample (`README.md#formalization-notes`, `appendix/exp.tex:9-19`): when
`n = 2`,
`x = ![1, 1]`, and `y = ![1, 0]` over `ℤ`, `∏ i : Fin 2, y i = 0` and the polynomial
`∏ i : Fin 2, (C (x i) + C (y i) * X) = 1 + X` has `natDegree = 1 < 2`. -/
theorem natDegree_prod_C_add_C_mul_X_lt_witness :
    let x : Fin 2 → ℤ := ![1, 1]
    let y : Fin 2 → ℤ := ![1, 0]
    (∏ i : Fin 2, y i = 0) ∧
      (∏ i : Fin 2, (C (x i) + C (y i) * X)).natDegree = 1 := by
  dsimp
  set x : Fin 2 → ℤ := ![1, 1]
  set y : Fin 2 → ℤ := ![1, 0]
  set P : ℤ[X] := ∏ i : Fin 2, (C (x i) + C (y i) * X)
  refine ⟨by simp [y, Fin.prod_univ_two], ?_⟩
  have h1 : P.coeff 2 = 0 := by
    rw [coeff_prod_C_add_C_mul_X, prodExpansionCoeff_self, Fin.prod_univ_two]
    simp [y]
  have hle : P.natDegree ≤ 1 := by
    have hle2 : P.natDegree ≤ 2 := natDegree_prod_C_add_C_mul_X_le x y
    by_contra hgt
    have heq2 : P.natDegree = 2 := by omega
    have hlead : P.leadingCoeff ≠ 0 := by
      rw [leadingCoeff_ne_zero]
      intro hzero
      rw [hzero, natDegree_zero] at heq2
      omega
    rw [leadingCoeff, heq2] at hlead
    exact hlead h1
  refine natDegree_eq_of_le_of_coeff_ne_zero hle ?_
  rw [coeff_prod_C_add_C_mul_X, prodExpansionCoeff_two_one]
  norm_num [x, y]

end PolynomialExpansion

end Papers.arxiv_2408_00487
