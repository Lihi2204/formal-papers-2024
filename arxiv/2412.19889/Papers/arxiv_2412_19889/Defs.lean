module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Diaz, Esmeralda Mainar, "Cauchy-type
   identities through collocation matrices", arXiv:2412.19889, https://arxiv.org/abs/2412.19889.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Definitions and Combinatorial API for Collocation Cauchy-Type Identities

This module defines the collocation matrix, descending Vandermonde determinant, Maclaurin
partition coefficients `G_λ` and factorial denominators `C_λ`, and the even/odd partition parity
subsets `P_{n,even}` and `P_{n,odd}`, together with bialternant, sorting-bijection,
power-series, and parity helpers used across the paper.

## Main declarations

* `collocationMatrix`: the `n × n` matrix `(g (a j * x i))_{i,j}`.
* `vandermondeDet`: the descending Vandermonde determinant `∏_{i < j} (x i - x j)`.
* `collocationCoeff`: the product `∏_l g^{(λ_l + n - 1 - l)}(0)` indexed by `YoungDiagram`.
* `hookFactorial`: the factorial denominator `∏_l (λ_l + n - 1 - l)!`.
* `evenPartitions`, `oddPartitions`: partition classes where all `λ_l + n - 1 - l` are even/odd.
* `injectiveTupleEquiv`, `partitionBetaEquiv`: bijections underlying steps (2) and (5).

## Source correspondence

* Collocation matrix `M_G(X)`, `G_λ`, `C_λ`, and Schur conventions:
  `main.tex`, Section 2 (`\label{Theorem}`, `\label{Cor}`).
* Partition parity classes `P_{n,even}` and `P_{n,odd}`:
  `main.tex`, lines 241–246.

## Formalization notes

* None in these base definitions (see `Papers/arxiv-2412.19889/Errata.lean` and
  `Papers/arxiv-2412.19889/README.md`).
-/

public section

namespace Papers.arxiv_2412_19889

open scoped BigOperators Nat Matrix

section Matrices

/-- The `n × n` collocation matrix `(g (a j * x i))_{i,j}` for node vector `x` and dilation
parameters `a`. -/
def collocationMatrix {𝕜 : Type*} [Mul 𝕜] {n : ℕ} (g : 𝕜 → 𝕜) (a x : Fin n → 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ g (a j * x i)

theorem collocationMatrix_def {𝕜 : Type*} [Mul 𝕜] {n : ℕ} (g : 𝕜 → 𝕜) (a x : Fin n → 𝕜) :
    collocationMatrix g a x = Matrix.of fun i j ↦ g (a j * x i) := by
  unfold collocationMatrix
  rfl

@[simp]
theorem collocationMatrix_apply {𝕜 : Type*} [Mul 𝕜] {n : ℕ} (g : 𝕜 → 𝕜) (a x : Fin n → 𝕜)
    (i j : Fin n) : collocationMatrix g a x i j = g (a j * x i) := by
  unfold collocationMatrix
  rfl

/-- Transposing the collocation matrix swaps the dilation vector `a` and node vector `x`. -/
@[simp]
theorem collocationMatrix_transpose {𝕜 : Type*} [CommSemigroup 𝕜] {n : ℕ} (g : 𝕜 → 𝕜)
    (a x : Fin n → 𝕜) : (collocationMatrix g x a)ᵀ = collocationMatrix g a x := by
  ext i j
  simp [mul_comm]

/-- Permuting the node vector `x` permutes the rows of the collocation matrix. -/
theorem collocationMatrix_comp_right {𝕜 : Type*} [Mul 𝕜] {n : ℕ} (g : 𝕜 → 𝕜) (a x : Fin n → 𝕜)
    (σ : Equiv.Perm (Fin n)) :
    collocationMatrix g a (x ∘ σ) = (collocationMatrix g a x).submatrix σ id := by
  ext i j
  simp

/-- Permuting the parameter vector `a` permutes the columns of the collocation matrix. -/
theorem collocationMatrix_comp_left {𝕜 : Type*} [Mul 𝕜] {n : ℕ} (g : 𝕜 → 𝕜) (a x : Fin n → 𝕜)
    (σ : Equiv.Perm (Fin n)) :
    collocationMatrix g (a ∘ σ) x = (collocationMatrix g a x).submatrix id σ := by
  ext i j
  simp

/-- The descending Vandermonde determinant `|V_{x_1,…,x_n}| = det(x_i^{n - 1 - j})`. -/
def vandermondeDet {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  (Matrix.projVandermonde (1 : Fin n → R) x).det

theorem vandermondeDet_def {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    vandermondeDet x = (Matrix.projVandermonde (1 : Fin n → R) x).det := by
  unfold vandermondeDet
  rfl

/-- The descending Vandermonde determinant equals `∏_{i < j} (x i - x j)`. -/
theorem vandermondeDet_eq_prod_sub {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    vandermondeDet x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  simp [vandermondeDet_def, Matrix.det_projVandermonde]

/-- The descending Vandermonde determinant is the evaluation of the staircase alternant
`TauCeti.alternant (Fin n) R (fun j ↦ n - 1 - j)`. -/
theorem vandermondeDet_eq_eval_alternant {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    vandermondeDet x =
      MvPolynomial.eval x (TauCeti.alternant (Fin n) R (fun j ↦ n - 1 - (j : ℕ))) := by
  rw [vandermondeDet_eq_prod_sub, TauCeti.alternant_staircase_eq_prod_sub, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ by simp

/-- Over an integral domain, the Vandermonde determinant is nonzero iff `x` is injective. -/
theorem vandermondeDet_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (x : Fin n → R) : vandermondeDet x ≠ 0 ↔ Function.Injective x := by
  rw [vandermondeDet_eq_prod_sub, Finset.prod_ne_zero_iff]
  constructor
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h i (Finset.mem_univ i)
      rw [Finset.prod_ne_zero_iff] at this
      exact this j (Finset.mem_Ioi.mpr hlt) (sub_eq_zero.mpr hij)
    · have := h j (Finset.mem_univ j)
      rw [Finset.prod_ne_zero_iff] at this
      exact this i (Finset.mem_Ioi.mpr hgt) (sub_eq_zero.mpr hij.symm)
  · intro hinj i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne)

/-- Permuting the variables multiplies `vandermondeDet` by `Equiv.Perm.sign σ`. -/
theorem vandermondeDet_comp_perm {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    vandermondeDet (x ∘ σ) = Equiv.Perm.sign σ • vandermondeDet x := by
  rw [vandermondeDet_def]
  have h1 : (1 : Fin n → R) = (fun _ : Fin n ↦ (1 : R)) ∘ σ := rfl
  rw [h1, Matrix.projVandermonde_comp, Matrix.det_permute]
  rw [show (fun _ : Fin n ↦ (1 : R)) = 1 from rfl, ← vandermondeDet_def]
  simp [Units.smul_def, zsmul_eq_mul]

end Matrices

section PartitionCoeffs

/-- The Maclaurin derivative product `G_λ = ∏_{l=0}^{n-1} g^{(λ_l + n - 1 - l)}(0)`. -/
noncomputable def collocationCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜] (n : ℕ) (g : 𝕜 → 𝕜)
    (μ : YoungDiagram) : 𝕜 :=
  ∏ l : Fin n, iteratedDeriv (μ.betaNumber n l) g 0

theorem collocationCoeff_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (n : ℕ) (g : 𝕜 → 𝕜)
    (μ : YoungDiagram) :
    collocationCoeff n g μ = ∏ l : Fin n, iteratedDeriv (μ.betaNumber n l) g 0 := by
  unfold collocationCoeff
  rfl

/-- The factorial denominator `C_λ = ∏_{l=0}^{n-1} (λ_l + n - 1 - l)!`. -/
def hookFactorial (n : ℕ) (μ : YoungDiagram) : ℕ :=
  ∏ l : Fin n, (μ.betaNumber n l)!

theorem hookFactorial_def (n : ℕ) (μ : YoungDiagram) :
    hookFactorial n μ = ∏ l : Fin n, (μ.betaNumber n l)! := by
  unfold hookFactorial
  rfl

/-- `hookFactorial n μ` is always strictly positive. -/
theorem hookFactorial_pos (n : ℕ) (μ : YoungDiagram) : 0 < hookFactorial n μ := by
  rw [hookFactorial_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- In characteristic zero, `(hookFactorial n μ : 𝕜)` is nonzero. -/
theorem hookFactorial_ne_zero {𝕜 : Type*} [Semiring 𝕜] [CharZero 𝕜] (n : ℕ)
    (μ : YoungDiagram) : (hookFactorial n μ : 𝕜) ≠ 0 :=
  Nat.cast_ne_zero.mpr (hookFactorial_pos n μ).ne'

/-- The set `P_{n,even}` of partitions whose beta-numbers `λ_l + n - 1 - l` (`0 ≤ l < n`)
are all even. -/
def evenPartitions (n : ℕ) : Set YoungDiagram :=
  {μ : YoungDiagram | ∀ l : Fin n, Even (μ.betaNumber n l)}

/-- The set `P_{n,odd}` of partitions whose beta-numbers `λ_l + n - 1 - l` (`0 ≤ l < n`)
are all odd. -/
def oddPartitions (n : ℕ) : Set YoungDiagram :=
  {μ : YoungDiagram | ∀ l : Fin n, Odd (μ.betaNumber n l)}

@[simp]
theorem mem_evenPartitions_iff {n : ℕ} {μ : YoungDiagram} :
    μ ∈ evenPartitions n ↔ ∀ l : Fin n, Even (μ.betaNumber n l) := by
  unfold evenPartitions
  rfl

@[simp]
theorem mem_oddPartitions_iff {n : ℕ} {μ : YoungDiagram} :
    μ ∈ oddPartitions n ↔ ∀ l : Fin n, Odd (μ.betaNumber n l) := by
  unfold oddPartitions
  rfl

private theorem two_mul_sum_staircase (n : ℕ) :
    2 * ∑ j : Fin n, (n - 1 - (j : ℕ)) = n * (n - 1) := by
  have hfin : ∑ j : Fin n, (n - 1 - (j : ℕ)) = ∑ i ∈ Finset.range n, i := by
    have hcongr : ∑ j : Fin n, (n - 1 - (j : ℕ)) = ∑ j : Fin n, ((Fin.revPerm j : Fin n) : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, add_comm]
    rw [hcongr, Equiv.sum_comp Fin.revPerm (fun j : Fin n ↦ (j : ℕ)),
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n]
  rw [hfin, mul_comm, Finset.sum_range_id_mul_two]

/-- For `μ ∈ evenPartitions n` with at most `n` rows, `4` divides `2 * μ.card + n * (n - 1)`. -/
theorem dvd_two_mul_card_add_mul_of_mem_evenPartitions {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (heven : μ ∈ evenPartitions n) :
    4 ∣ 2 * μ.card + n * (n - 1) := by
  rw [mem_evenPartitions_iff] at heven
  have hsum := μ.sum_betaNumber hμ
  have htri := two_mul_sum_staircase n
  have heven_sum : Even (∑ l : Fin n, μ.betaNumber n l) :=
    Finset.even_sum (fun l : Fin n ↦ μ.betaNumber n l) fun l _ ↦ heven l
  obtain ⟨k, hk⟩ := heven_sum
  refine ⟨k, ?_⟩
  omega

/-- For `μ ∈ evenPartitions n` with `μ.colLen 0 ≤ n`, the alternating product
`∏ l, (-1) ^ (μ.betaNumber n l / 2)` equals `(-1) ^ ((2 * μ.card + n * (n - 1)) / 4)`. -/
theorem neg_one_pow_evenPartitions {R : Type*} [CommRing R] {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (heven : μ ∈ evenPartitions n) :
    (∏ l : Fin n, (-1 : R) ^ (μ.betaNumber n l / 2)) =
      (-1 : R) ^ ((2 * μ.card + n * (n - 1)) / 4) := by
  rw [mem_evenPartitions_iff] at heven
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hdiv : ∀ l : Fin n, 2 * (μ.betaNumber n l / 2) = μ.betaNumber n l := fun l ↦
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (heven l))
  have hsum := μ.sum_betaNumber hμ
  have htri := two_mul_sum_staircase n
  have h2sum : 2 * ∑ l : Fin n, (μ.betaNumber n l / 2) = ∑ l : Fin n, μ.betaNumber n l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ hdiv l
  omega

private theorem two_mul_sum_staircase_int (n : ℕ) :
    2 * (∑ j : Fin n, (n - 1 - (j : ℕ) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h := two_mul_sum_staircase n
  cases hn : n with
  | zero => simp
  | succ m =>
    rw [hn] at h
    have h1 : 1 ≤ m + 1 := by omega
    have hz : ((2 * ∑ j : Fin (m + 1), (m + 1 - 1 - (j : ℕ)) : ℕ) : ℤ) =
        (((m + 1) * (m + 1 - 1) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast [h1] at hz
    simpa [Nat.cast_sum] using hz

private theorem sum_betaNumber_int_eq_odd {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (hodd : μ ∈ oddPartitions n) :
    2 * (μ.card : ℤ) + (n : ℤ) * ((n : ℤ) - 3) =
      4 * ∑ l : Fin n, (((μ.betaNumber n l - 1) / 2 : ℕ) : ℤ) := by
  rw [mem_oddPartitions_iff] at hodd
  have hs : ∑ j : Fin n, μ.betaNumber n j = μ.card + ∑ j : Fin n, (n - 1 - (j : ℕ)) :=
    μ.sum_betaNumber hμ
  have htri := two_mul_sum_staircase_int n
  have hsz : 2 * (∑ l : Fin n, (μ.betaNumber n l : ℤ)) =
      2 * (μ.card : ℤ) + (n : ℤ) * ((n : ℤ) - 1) := by
    have hsc : (∑ j : Fin n, (μ.betaNumber n j : ℤ)) =
        (μ.card : ℤ) + (∑ j : Fin n, (n - 1 - (j : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast hs
    omega
  have hsum_odd : (∑ l : Fin n, (μ.betaNumber n l : ℤ)) =
      2 * (∑ l : Fin n, (((μ.betaNumber n l - 1) / 2 : ℕ) : ℤ)) + n := by
    calc ∑ l : Fin n, (μ.betaNumber n l : ℤ)
        = ∑ l : Fin n, (2 * (((μ.betaNumber n l - 1) / 2 : ℕ) : ℤ) + 1) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          obtain ⟨k, hk⟩ := hodd l
          omega
      _ = 2 * (∑ l : Fin n, (((μ.betaNumber n l - 1) / 2 : ℕ) : ℤ)) + n := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_fin]
          simp
  have hsub : (n : ℤ) * ((n : ℤ) - 3) = (n : ℤ) * ((n : ℤ) - 1) - 2 * (n : ℤ) := by ring
  omega

/-- For `μ ∈ oddPartitions n` with `μ.colLen 0 ≤ n`, `4` divides the integer
`2 * μ.card + n * (n - 3)`. -/
theorem dvd_two_mul_card_add_sub_of_mem_oddPartitions {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hodd : μ ∈ oddPartitions n) :
    (4 : ℤ) ∣ 2 * (μ.card : ℤ) + (n : ℤ) * ((n : ℤ) - 3) :=
  ⟨_, sum_betaNumber_int_eq_odd hμ hodd⟩

/-- For `μ ∈ oddPartitions n` with `μ.colLen 0 ≤ n`, the alternating product
`∏ l, (-1) ^ ((μ.betaNumber n l - 1) / 2)` equals `(-1) ^ ((2 * μ.card + n * (n - 3)) / 4)`. -/
theorem neg_one_pow_oddPartitions {R : Type*} [Field R] {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hodd : μ ∈ oddPartitions n) :
    (∏ l : Fin n, (-1 : R) ^ ((μ.betaNumber n l - 1) / 2)) =
      (-1 : R) ^ ((2 * (μ.card : ℤ) + (n : ℤ) * ((n : ℤ) - 3)) / 4) := by
  rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast, Nat.cast_sum,
    sum_betaNumber_int_eq_odd hμ hodd, Int.mul_ediv_cancel_left _ (by norm_num)]

end PartitionCoeffs

section SchurBialternant

/-- Evaluating `TauCeti.diagramSchurPoly` agrees with evaluating `TauCeti.schurPoly` on
`TauCeti.shapePartition μ`. -/
theorem diagramSchurPoly_eval_eq_schurPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (μ : YoungDiagram) (x : Fin n → R) :
    MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ) =
      MvPolynomial.eval x (TauCeti.schurPoly (Fin n) R (TauCeti.shapePartition μ)) := by
  rw [TauCeti.schurPoly_fin_shapePartition]

/-- If `n < μ.colLen 0`, then `TauCeti.diagramSchurPoly n R μ = 0`. -/
theorem diagramSchurPoly_eq_zero_of_colLen_gt {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {μ : YoungDiagram} (hμ : n < μ.colLen 0) :
    TauCeti.diagramSchurPoly n R μ = 0 := by
  rw [← TauCeti.schurPoly_fin_shapePartition, TauCeti.schurPoly_eq_zero_iff,
    TauCeti.ofPartition_shapePartition, Fintype.card_fin]
  exact hμ

/-- Evaluating `TauCeti.diagramSchurPoly n R μ` is invariant under permuting the `n` variables. -/
theorem diagramSchurPoly_eval_comp_perm {R : Type*} [CommSemiring R] {n : ℕ}
    (μ : YoungDiagram) (x : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval (x ∘ σ) (TauCeti.diagramSchurPoly n R μ) =
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ) := by
  have hsym := TauCeti.isSymmetric_diagramSchurPoly n R μ σ
  calc MvPolynomial.eval (x ∘ σ) (TauCeti.diagramSchurPoly n R μ)
      = MvPolynomial.eval x (MvPolynomial.rename σ (TauCeti.diagramSchurPoly n R μ)) := by
        rw [MvPolynomial.eval_rename]
    _ = MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ) := by rw [hsym]

/-- Evaluating `TauCeti.alternant (Fin n) R k` at `x` equals `det (x_i ^ k_j)`. -/
theorem alternant_eval_eq_det {R : Type*} [CommRing R] {n : ℕ} (k : Fin n → ℕ)
    (x : Fin n → R) :
    MvPolynomial.eval x (TauCeti.alternant (Fin n) R k) =
      (Matrix.of fun i j : Fin n ↦ x i ^ k j).det := by
  rw [TauCeti.alternant_def, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Jacobi's bialternant identity: for `μ.colLen 0 ≤ n`,
`s_μ(x) * |V_x| = det (x_i^{μ_j + n - 1 - j})`. -/
theorem diagramSchurPoly_eval_mul_vandermondeDet {R : Type*} [CommRing R] {n : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (x : Fin n → R) :
    MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ) * vandermondeDet x =
      MvPolynomial.eval x (TauCeti.alternant (Fin n) R (fun j ↦ μ.betaNumber n j)) := by
  rw [vandermondeDet_eq_eval_alternant, ← map_mul,
    TauCeti.diagramSchurPoly_mul_alternant n μ hμ]

/-- Equivalence decomposing injective `n`-tuples `k : Fin n → ℕ` into a strictly decreasing
`n`-tuple `η` and a permutation `σ : Equiv.Perm (Fin n)` with `k = η ∘ σ`. -/
noncomputable def injectiveTupleEquiv (n : ℕ) :
    {k : Fin n → ℕ // Function.Injective k} ≃
      {η : Fin n → ℕ // StrictAnti η} × Equiv.Perm (Fin n) where
  toFun k :=
    (⟨k.1 ∘ Tuple.sortDesc k.1,
        (Tuple.antitone_sortDesc k.1).strictAnti_of_injective
          (k.2.comp (Equiv.injective _))⟩,
      (Tuple.sortDesc k.1)⁻¹)
  invFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  left_inv k := by
    ext i
    simp [Function.comp_apply]
  right_inv p := by
    rcases p with ⟨⟨η, hη⟩, σ⟩
    let τ : Equiv.Perm (Fin n) := Tuple.sortDesc (η ∘ σ)
    have h1 : Antitone (η ∘ (σ * τ : Equiv.Perm (Fin n))) := Tuple.antitone_sortDesc (η ∘ σ)
    have h2 : Antitone (η ∘ (Equiv.refl (Fin n) : Equiv.Perm (Fin n))) := hη.antitone
    have heq : η ∘ ⇑(σ * τ) = η ∘ ⇑(Equiv.refl (Fin n)) := Tuple.unique_antitone h1 h2
    have hperm : σ * τ = 1 := Equiv.ext fun i ↦ hη.injective (congrFun heq i)
    have hτ : τ⁻¹ = σ := by
      have : σ * τ * τ⁻¹ = 1 * τ⁻¹ := congrArg (· * τ⁻¹) hperm
      simpa [mul_assoc] using this.symm
    apply Prod.ext
    · ext i
      exact congrFun heq i
    · exact hτ

@[simp]
theorem injectiveTupleEquiv_symm_apply (n : ℕ)
    (p : {η : Fin n → ℕ // StrictAnti η} × Equiv.Perm (Fin n)) :
    ((injectiveTupleEquiv n).symm p).1 = p.1.1 ∘ p.2 := by
  unfold injectiveTupleEquiv
  rfl

/-- Equivalence between Young diagrams with at most `n` rows and strictly antitone `n`-tuples
via beta-numbers `l ↦ μ.rowLen l + (n - 1 - l)`. -/
noncomputable def partitionBetaEquiv (n : ℕ) :
    {μ : YoungDiagram // μ.colLen 0 ≤ n} ≃ {η : Fin n → ℕ // StrictAnti η} where
  toFun μ := ⟨fun j ↦ μ.1.betaNumber n j, μ.1.strictAnti_betaNumber n⟩
  invFun η := ⟨TauCeti.betaDiagram η.2, TauCeti.betaDiagram_colLen_le η.2⟩
  left_inv μ := Subtype.ext <| YoungDiagram.eq_of_betaNumber_eq
    (TauCeti.betaDiagram_colLen_le (μ.1.strictAnti_betaNumber n)) μ.2 fun i hi ↦ by
      simpa using TauCeti.betaDiagram_betaNumber (μ.1.strictAnti_betaNumber n) ⟨i, hi⟩
  right_inv η := Subtype.ext <| funext fun j ↦ TauCeti.betaDiagram_betaNumber η.2 j

@[simp]
theorem partitionBetaEquiv_apply (n : ℕ) (μ : {μ : YoungDiagram // μ.colLen 0 ≤ n})
    (j : Fin n) : (partitionBetaEquiv n μ).1 j = μ.1.betaNumber n j := by
  unfold partitionBetaEquiv
  rfl

@[simp]
theorem partitionBetaEquiv_symm_apply (n : ℕ) (η : {η : Fin n → ℕ // StrictAnti η})
    (j : Fin n) : ((partitionBetaEquiv n).symm η).1.betaNumber n j = η.1 j := by
  unfold partitionBetaEquiv
  exact TauCeti.betaDiagram_betaNumber η.2 j

end SchurBialternant

section AnalyticHelpers

/-- Build `HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕜 c) 0 r` directly from
pointwise `HasSum` on `Metric.eball 0 r` and absolute summability on smaller radii. -/
theorem hasFPowerSeriesOnBall_ofScalars {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {c : ℕ → 𝕜} {r : ENNReal} (hr : 0 < r)
    (hsum : ∀ y ∈ Metric.eball (0 : 𝕜) r, HasSum (fun n ↦ c n * y ^ n) (f y))
    (hsumm : ∀ r' : NNReal, (r' : ENNReal) < r → Summable fun n ↦ ‖c n‖ * (r' : ℝ) ^ n) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕜 c) 0 r where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    refine (FormalMultilinearSeries.ofScalars 𝕜 c).le_radius_of_summable ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsumm r' hr'
  r_pos := hr
  hasSum {y} hy := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum y hy

/-- From `HasFPowerSeriesOnBall f (ofScalars 𝕜 c) 0 r`, the `n`-th iterated derivative of `f`
at `0` equals `n! * c n`. -/
theorem iteratedDeriv_zero_of_hasFPowerSeriesOnBall {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {f : 𝕜 → 𝕜} {c : ℕ → 𝕜} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕜 c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 = (n ! : 𝕜) * c n := by
  have h := hf.factorial_smul (1 : 𝕜) n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at h
  exact h.symm

private theorem eq_zero_of_eq_neg' {𝕜 : Type*} [Ring 𝕜] [IsDomain 𝕜] [CharZero 𝕜]
    {a : 𝕜} (h : a = -a) : a = 0 := by
  have h2 : (2 : 𝕜) * a = 0 := by
    calc (2 : 𝕜) * a = a + a := two_mul a
      _ = a + -a := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel a
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- An even function has `iteratedDeriv n f 0 = 0` for every odd `n`. -/
theorem iteratedDeriv_zero_eq_zero_of_even {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {f : 𝕜 → 𝕜} (hf : Function.Even f) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n f 0 = 0 := by
  have heq : (fun x : 𝕜 ↦ f (-x)) = f := funext fun x ↦ hf x
  have h := iteratedDeriv_comp_neg n f (0 : 𝕜)
  rw [heq, neg_zero, hn.neg_one_pow, neg_one_smul] at h
  exact eq_zero_of_eq_neg' h

/-- An odd function has `iteratedDeriv n f 0 = 0` for every even `n`. -/
theorem iteratedDeriv_zero_eq_zero_of_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {f : 𝕜 → 𝕜} (hf : Function.Odd f) {n : ℕ} (hn : Even n) :
    iteratedDeriv n f 0 = 0 := by
  have heq : (fun x : 𝕜 ↦ f (-x)) = -f := funext fun x ↦ hf x
  have h := iteratedDeriv_comp_neg n f (0 : 𝕜)
  rw [heq, neg_zero, iteratedDeriv_neg, hn.neg_one_pow, one_smul] at h
  exact eq_zero_of_eq_neg' h.symm

end AnalyticHelpers

end Papers.arxiv_2412_19889
