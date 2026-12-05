module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.List.GetD

/-!
# Radial Laplace–Beltrami Operator: Definitions, Monomial Action, and Exponent Transfer

Core definitions and elementary properties of the radial Laplace–Beltrami operator `Δ` from
Subsection 4.5 (Eqs. (4.15)–(4.16), lines 527–542) of Haoming Wang,
*An explicit formula for zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.laplaceBeltramiRadial`: radial Laplace–Beltrami operator `Δ` on
  functions of symmetric matrix eigenvalues `(y₀, …, y_{n-1})` (Eq. (4.15)).
* `Papers.arxiv_2410_13558.laplaceBeltramiEigenvalue` and
  `Papers.arxiv_2410_13558.laplaceBeltramiRadialEigenvalue`: eigenvalue formulas for `Δ` on
  monomial symmetric polynomials `MvPolynomial.msymm` (Eq. (4.16)).
* `Papers.arxiv_2410_13558.padParts`, `Papers.arxiv_2410_13558.transferExp`,
  `Papers.arxiv_2410_13558.strictlyDominates_transfer`: zero-padded sorted partition parts and
  dominance-decreasing exponent transfers.
* `Papers.arxiv_2410_13558.bottomPartition`: alias for `TauCeti.Nat.Partition.ones`.
* `Papers.arxiv_2410_13558.erratum_eq4_16_eigenvalue_shift_counterexample`: counterexample to
  the unshifted eigenvalue formula in Eq. (4.16).

## Source correspondence

* `inventiones.tex` Subsection 4.5 (lines 527–542):
  * Eqs. (4.15)–(4.16): `laplaceBeltramiRadial`, `laplaceBeltramiEigenvalue`,
    `laplaceBeltramiRadialEigenvalue`, `laplaceBeltramiRadialEigenvalue_eq`,
    `laplaceBeltramiRadial_monomial`, `erratum_eq4_16_eigenvalue_shift_counterexample`.

## Formalization notes

* In `inventiones.tex` Subsection 4.5 (lines 535–539), the radial
  Laplace–Beltrami operator `Δ` in Eq. (4.15) includes the first-order term `-(n - 3) yᵢ ∂/∂yᵢ`,
  whose exact eigenvalue on `m_κ(y)` is `∑_{i=0}^{n-1} κᵢ (κᵢ - i + 1)`
  (`laplaceBeltramiRadialEigenvalue`), whereas Eq. (4.16) states `∑_{i=1}^n κᵢ (κᵢ + n - i - 1)`
  (`laplaceBeltramiEigenvalue`), which omits the uniform shift `-(n - 3) ∑ κᵢ`
  (`erratum_eq4_16_eigenvalue_shift_counterexample`). Since `∑ κᵢ = f` is constant across all
  partitions of `f`, eigenvalue differences `λ_f - λ_g` in Section 5 are unaffected.
-/

public section

namespace Papers.arxiv_2410_13558

section LaplaceBeltramiCore

/-- Radial Laplace–Beltrami operator `Δ` on functions of the eigenvalues `(y₀, …, y_{n-1})` of a
symmetric matrix. -/
noncomputable def laplaceBeltramiRadial (n : ℕ) (u : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n,
    (y i ^ 2 * iteratedDeriv 2 (fun t ↦ u (Function.update y i t)) (y i) -
      ((n : ℝ) - 3) * y i * deriv (fun t ↦ u (Function.update y i t)) (y i)) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (y i ^ 2 / (y i - y j)) * deriv (fun t ↦ u (Function.update y i t)) (y i)

theorem laplaceBeltramiRadial_def (n : ℕ) (u : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    laplaceBeltramiRadial n u y =
      ∑ i : Fin n,
        (y i ^ 2 * iteratedDeriv 2 (fun t ↦ u (Function.update y i t)) (y i) -
          ((n : ℝ) - 3) * y i * deriv (fun t ↦ u (Function.update y i t)) (y i)) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (y i ^ 2 / (y i - y j)) * deriv (fun t ↦ u (Function.update y i t)) (y i) := by rfl

/-- Shifted eigenvalue expression `∑_{i=0}^{n-1} kᵢ (kᵢ + n - (i + 1) - 1)` in 0-indexed
coordinates. -/
def laplaceBeltramiEigenvalue (n : ℕ) (k : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, (k i : ℝ) * ((k i : ℝ) + n - (i.1 + 1) - 1)

theorem laplaceBeltramiEigenvalue_def (n : ℕ) (k : Fin n → ℕ) :
    laplaceBeltramiEigenvalue n k =
      ∑ i : Fin n, (k i : ℝ) * ((k i : ℝ) + n - (i.1 + 1) - 1) := by rfl

/-- Exact leading eigenvalue `∑_{i=0}^{n-1} kᵢ (kᵢ - i + 1)` of `laplaceBeltramiRadial n` on
`MvPolynomial.msymm (Fin n) ℝ μ` for `k = padParts n μ`. -/
@[expose] def laplaceBeltramiRadialEigenvalue (n : ℕ) (k : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, (k i : ℝ) * ((k i : ℝ) - i.1 + 1)

theorem laplaceBeltramiRadialEigenvalue_def (n : ℕ) (k : Fin n → ℕ) :
    laplaceBeltramiRadialEigenvalue n k =
      ∑ i : Fin n, (k i : ℝ) * ((k i : ℝ) - i.1 + 1) := rfl

/-- Exact relation between `laplaceBeltramiRadialEigenvalue` and `laplaceBeltramiEigenvalue`:
they differ only by the constant `-(n - 3) ∑ kᵢ`. -/
theorem laplaceBeltramiRadialEigenvalue_eq (n : ℕ) (k : Fin n → ℕ) :
    laplaceBeltramiRadialEigenvalue n k =
      laplaceBeltramiEigenvalue n k - ((n : ℝ) - 3) * ∑ i : Fin n, (k i : ℝ) := by
  simp only [laplaceBeltramiRadialEigenvalue, laplaceBeltramiEigenvalue, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Padding the decreasingly sorted parts of a partition `μ` with trailing zeros to length `n`. -/
def padParts (n : ℕ) {f : ℕ} (μ : f.Partition) : Fin n → ℕ :=
  fun i ↦ (μ.parts.sort (· ≥ ·)).getD i.1 0

theorem padParts_def (n : ℕ) {f : ℕ} (μ : f.Partition) :
    padParts n μ = fun i ↦ (μ.parts.sort (· ≥ ·)).getD i.1 0 := by rfl

@[simp]
theorem padParts_apply (n : ℕ) {f : ℕ} (μ : f.Partition) (i : Fin n) :
    padParts n μ i = (μ.parts.sort (· ≥ ·)).getD i.1 0 := by rfl

/-- `padParts n μ` is antitone (non-increasing) in `i : Fin n`. -/
theorem padParts_antitone (n : ℕ) {f : ℕ} (μ : f.Partition) : Antitone (padParts n μ) := by
  intro i j hij
  have hsorted : (μ.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  simp only [padParts]
  rcases lt_or_ge j.1 (μ.parts.sort (· ≥ ·)).length with hj | hj
  · have hi : i.1 < (μ.parts.sort (· ≥ ·)).length := lt_of_le_of_lt hij hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rcases eq_or_lt_of_le hij with h_eq | h_lt
    · simp [h_eq]
    · exact List.Pairwise.rel_get_of_lt hsorted h_lt
  · rw [List.getD_eq_default _ _ hj]; exact Nat.zero_le _

/-- When `μ` has at most `n` parts, the entries of `padParts n μ` sum to `f`. -/
theorem sum_padParts_eq (n : ℕ) {f : ℕ} (μ : f.Partition) (hμ : μ.parts.card ≤ n) :
    ∑ i : Fin n, padParts n μ i = f := by
  have hlen : (μ.parts.sort (· ≥ ·)).length ≤ n := by rw [Multiset.length_sort]; exact hμ
  have hlist : ∀ (L : List ℕ) (m : ℕ), L.length ≤ m →
      ∑ k ∈ Finset.range m, L.getD k 0 = L.sum := fun L ↦ by
    induction L with
    | nil => intro m _; simp
    | cons x xs ih =>
      intro m hm; simp only [List.length_cons] at hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, add_comm _ x]
      congr 1; exact ih m' (by omega)
  have hfin := hlist (μ.parts.sort (· ≥ ·)) n hlen
  rw [Nat.Partition.sum_sort_parts] at hfin
  simp only [padParts]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (μ.parts.sort (· ≥ ·)).getD k 0) n]; exact hfin

/-- Linearity of `laplaceBeltramiRadial n` under addition of `C^2` functions. -/
theorem laplaceBeltramiRadial_add (n : ℕ) {u v : (Fin n → ℝ) → ℝ}
    (hu : ∀ (i : Fin n) (y : Fin n → ℝ), ContDiff ℝ 2 (fun t ↦ u (Function.update y i t)))
    (hv : ∀ (i : Fin n) (y : Fin n → ℝ), ContDiff ℝ 2 (fun t ↦ v (Function.update y i t)))
    (y : Fin n → ℝ) :
    laplaceBeltramiRadial n (fun z ↦ u z + v z) y =
      laplaceBeltramiRadial n u y + laplaceBeltramiRadial n v y := by
  have hd1 : ∀ i : Fin n,
      deriv (fun t ↦ u (Function.update y i t) + v (Function.update y i t)) (y i) =
        deriv (fun t ↦ u (Function.update y i t)) (y i) +
          deriv (fun t ↦ v (Function.update y i t)) (y i) := fun i ↦
    deriv_add ((hu i y).differentiable (by decide)).differentiableAt
      ((hv i y).differentiable (by decide)).differentiableAt
  have hd2 : ∀ i : Fin n,
      iteratedDeriv 2 (fun t ↦ u (Function.update y i t) + v (Function.update y i t)) (y i) =
        iteratedDeriv 2 (fun t ↦ u (Function.update y i t)) (y i) +
          iteratedDeriv 2 (fun t ↦ v (Function.update y i t)) (y i) := fun i ↦
    iteratedDeriv_add (hu i y).contDiffAt (hv i y).contDiffAt
  simp only [laplaceBeltramiRadial, hd1, hd2]
  have h1 : (∑ i : Fin n, (y i ^ 2 * (iteratedDeriv 2 (fun t ↦ u (Function.update y i t)) (y i) +
      iteratedDeriv 2 (fun t ↦ v (Function.update y i t)) (y i)) -
      ((n : ℝ) - 3) * y i * (deriv (fun t ↦ u (Function.update y i t)) (y i) +
        deriv (fun t ↦ v (Function.update y i t)) (y i)))) =
      (∑ i : Fin n, (y i ^ 2 * iteratedDeriv 2 (fun t ↦ u (Function.update y i t)) (y i) -
        ((n : ℝ) - 3) * y i * deriv (fun t ↦ u (Function.update y i t)) (y i))) +
      (∑ i : Fin n, (y i ^ 2 * iteratedDeriv 2 (fun t ↦ v (Function.update y i t)) (y i) -
        ((n : ℝ) - 3) * y i * deriv (fun t ↦ v (Function.update y i t)) (y i))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (y i ^ 2 / (y i - y j)) *
      (deriv (fun t ↦ u (Function.update y i t)) (y i) +
        deriv (fun t ↦ v (Function.update y i t)) (y i))) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (y i ^ 2 / (y i - y j)) * deriv (fun t ↦ u (Function.update y i t)) (y i)) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (y i ^ 2 / (y i - y j)) * deriv (fun t ↦ v (Function.update y i t)) (y i)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]; ring

/-- Homogeneity of `laplaceBeltramiRadial n` under scalar multiplication. -/
theorem laplaceBeltramiRadial_smul (n : ℕ) (c : ℝ) (u : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    laplaceBeltramiRadial n (fun z ↦ c * u z) y = c * laplaceBeltramiRadial n u y := by
  simp only [laplaceBeltramiRadial, deriv_const_mul_field, iteratedDeriv_const_mul_field]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linearity of `laplaceBeltramiRadial n` over finite sums of `C^2` functions. -/
theorem laplaceBeltramiRadial_sum {ι : Type*} (s : Finset ι) (n : ℕ)
    (g : ι → (Fin n → ℝ) → ℝ)
    (hg : ∀ k ∈ s, ∀ (i : Fin n) (y : Fin n → ℝ),
      ContDiff ℝ 2 (fun t ↦ g k (Function.update y i t)))
    (y : Fin n → ℝ) :
    laplaceBeltramiRadial n (fun z ↦ ∑ k ∈ s, g k z) y =
      ∑ k ∈ s, laplaceBeltramiRadial n (g k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laplaceBeltramiRadial]
  | insert a s ha ih =>
    have hsum_fn : (fun z ↦ ∑ k ∈ insert a s, g k z) = fun z ↦ g a z + ∑ k ∈ s, g k z := by
      ext z; exact Finset.sum_insert ha
    have hs_cd : ∀ (i : Fin n) (y : Fin n → ℝ),
        ContDiff ℝ 2 (fun t ↦ ∑ k ∈ s, g k (Function.update y i t)) := fun i y ↦
      ContDiff.sum fun k hk ↦ hg k (Finset.mem_insert_of_mem hk) i y
    rw [hsum_fn, laplaceBeltramiRadial_add n (hg a (Finset.mem_insert_self a s)) hs_cd,
      Finset.sum_insert ha, ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)]

private lemma monomial_update_eq {n : ℕ} (a : Fin n → ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (∏ r : Fin n, Function.update y i t r ^ a r) =
      (∏ r ∈ Finset.univ.erase i, y r ^ a r) * t ^ a i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1; refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

private lemma yi_mul_deriv_monomial {n : ℕ} (a : Fin n → ℕ) (y : Fin n → ℝ) (i : Fin n) :
    y i * deriv (fun t ↦ ∏ r : Fin n, Function.update y i t r ^ a r) (y i) =
      (a i : ℝ) * ∏ r : Fin n, y r ^ a r := by
  have hd : deriv (fun t ↦ ∏ r : Fin n, Function.update y i t r ^ a r) (y i) =
      (∏ r ∈ Finset.univ.erase i, y r ^ a r) * ((a i : ℝ) * y i ^ (a i - 1)) := by
    simp_rw [monomial_update_eq]; rw [deriv_const_mul_field]; simp
  rw [hd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  cases h : a i with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hpow : y i * y i ^ m = y i ^ (m + 1) := by rw [pow_succ']
    linear_combination ((m + 1 : ℕ) : ℝ) * (∏ r ∈ Finset.univ.erase i, y r ^ a r) * hpow

private lemma yi_sq_mul_iteratedDeriv_two_monomial {n : ℕ} (a : Fin n → ℕ) (y : Fin n → ℝ)
    (i : Fin n) :
    y i ^ 2 * iteratedDeriv 2 (fun t ↦ ∏ r : Fin n, Function.update y i t r ^ a r) (y i) =
      (a i : ℝ) * ((a i : ℝ) - 1) * ∏ r : Fin n, y r ^ a r := by
  have hd2 : iteratedDeriv 2 (fun t ↦ ∏ r : Fin n, Function.update y i t r ^ a r) (y i) =
      (∏ r ∈ Finset.univ.erase i, y r ^ a r) *
        ((a i : ℝ) * ((a i - 1 : ℕ) : ℝ) * y i ^ (a i - 2)) := by
    simp_rw [monomial_update_eq]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul, mul_one]
    congr 1; ring
  rw [hd2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rcases a i with _ | _ | m
  · simp
  · simp
  · have hpow : y i ^ 2 * y i ^ m = y i ^ (m + 2) := by ring
    simp only [show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 - 1 = m + 1 by omega,
      show m + 1 + 1 = m + 2 by omega]
    rw [show ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - 1 by push_cast; ring]
    linear_combination
      ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (∏ r ∈ Finset.univ.erase i, y r ^ a r) * hpow

/-- Exact action of `laplaceBeltramiRadial n` on a monomial `y ↦ ∏ r, y r ^ a r`. -/
theorem laplaceBeltramiRadial_monomial (n : ℕ) (a : Fin n → ℕ) (y : Fin n → ℝ) :
    laplaceBeltramiRadial n (fun z ↦ ∏ r : Fin n, z r ^ a r) y =
      (∑ i : Fin n, ((a i : ℝ) * ((a i : ℝ) - 1) - ((n : ℝ) - 3) * (a i : ℝ))) *
        (∏ r : Fin n, y r ^ a r) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((a i : ℝ) * (y i / (y i - y j))) * (∏ r : Fin n, y r ^ a r) := by
  simp only [laplaceBeltramiRadial, yi_sq_mul_iteratedDeriv_two_monomial]
  congr 1
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := yi_mul_deriv_monomial a y i; linear_combination -((n : ℝ) - 3) * h2
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : (y i ^ 2 / (y i - y j)) *
        deriv (fun t ↦ ∏ r : Fin n, Function.update y i t r ^ a r) (y i) =
        (y i / (y i - y j)) *
          (y i * deriv (fun t ↦ ∏ r : Fin n, Function.update y i t r ^ a r) (y i)) := by ring
    rw [hsplit, yi_mul_deriv_monomial]; ring

/-- Exponent transfer replacing `(a i, a j)` with `(a i - t, a j + t)`. -/
noncomputable def transferExp {n : ℕ} (a : Fin n →₀ ℕ) (i j : Fin n) (t : ℕ) : Fin n →₀ ℕ :=
  a.update i (a i - t) |>.update j (a j + t)

theorem transferExp_def {n : ℕ} (a : Fin n →₀ ℕ) (i j : Fin n) (t : ℕ) :
    transferExp a i j t = (a.update i (a i - t)).update j (a j + t) := by rfl

theorem transferExp_apply {n : ℕ} (a : Fin n →₀ ℕ) (i j : Fin n) (t : ℕ) (r : Fin n) :
    transferExp a i j t r =
      Function.update (Function.update (a : Fin n → ℕ) i (a i - t)) j (a j + t) r := by
  simp [transferExp]

@[simp]
theorem transferExp_apply_same_right {n : ℕ} (a : Fin n →₀ ℕ) (i j : Fin n) (t : ℕ) :
    transferExp a i j t j = a j + t := by simp [transferExp]

@[simp]
theorem transferExp_apply_same_left {n : ℕ} (a : Fin n →₀ ℕ) {i j : Fin n} (hij : i ≠ j) (t : ℕ) :
    transferExp a i j t i = a i - t := by simp [transferExp, hij]

@[simp]
theorem transferExp_apply_of_ne {n : ℕ} (a : Fin n →₀ ℕ) {i j r : Fin n}
    (hri : r ≠ i) (hrj : r ≠ j) (t : ℕ) :
    transferExp a i j t r = a r := by simp [transferExp, hrj, hri]

/-- Degree preservation `(transferExp a i j t).degree = a.degree` for `i ≠ j` and `t ≤ a i`. -/
theorem transferExp_degree {n : ℕ} (a : Fin n →₀ ℕ) {i j : Fin n} (hij : i ≠ j)
    {t : ℕ} (ht : t ≤ a i) :
    (transferExp a i j t).degree = a.degree := by
  simp only [transferExp, Finsupp.degree_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
    ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) a
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  simp only [Finsupp.coe_update, Function.update_self, Function.update_of_ne hij]
  have hrest : ∑ x ∈ (Finset.univ.erase j).erase i,
      Function.update (Function.update (⇑a) i (a i - t)) j (a j + t) x =
      ∑ x ∈ (Finset.univ.erase j).erase i, a x :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hxj, hxi]
  rw [hrest]; omega

private lemma multiset_le_of_notMem {x : ℕ} {U V : Multiset ℕ} (hUV : U ≤ x ::ₘ V) (hxU : x ∉ U) :
    U ≤ V :=
  Multiset.le_iff_count.mpr fun y ↦ by
    by_cases hyx : y = x
    · subst hyx; rw [Multiset.count_eq_zero.mpr hxU]; exact Nat.zero_le _
    · have hc := Multiset.count_le_of_le y hUV; rwa [Multiset.count_cons_of_ne hyx] at hc

private lemma sum_take_le_sum_take_sort {S : Multiset ℕ} {A : Multiset ℕ}
    (hAS : A ≤ S) (k : ℕ) (hAk : A.card ≤ k) :
    A.sum ≤ ((S.sort (· ≥ ·)).take k).sum := by
  have haux : ∀ (N : ℕ) {S A : Multiset ℕ},
      S.card = N → A ≤ S → ∀ k : ℕ, A.card ≤ k →
      A.sum ≤ ((S.sort (· ≥ ·)).take k).sum := by
    intro N; induction N with
    | zero =>
      intro S A hN hAS k _
      have hS0 : S = 0 := Multiset.card_eq_zero.mp hN
      rw [hS0] at hAS; rw [Multiset.le_zero.mp hAS]; simp
    | succ N ih =>
      intro S A hN hAS k hAk
      rcases eq_or_ne k 0 with rfl | hk0
      · have hA0 : A = 0 := Multiset.card_eq_zero.mp (by omega); simp [hA0]
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hnonempty : S.sort (· ≥ ·) ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [Multiset.length_sort, List.length_nil] at this; omega
        cases hs : S.sort (· ≥ ·) with
        | nil => exact absurd hs hnonempty
        | cons m L =>
          simp only [List.take_succ_cons, List.sum_cons]
          have hm_mem : m ∈ S := (Multiset.mem_sort (· ≥ ·)).mp (by rw [hs]; simp)
          have hm_ge : ∀ x ∈ S, x ≤ m := fun x hx ↦ by
            rcases List.mem_cons.mp (hs ▸ (Multiset.mem_sort (· ≥ ·)).mpr hx) with rfl | hxL
            · exact le_rfl
            · exact (List.pairwise_cons.mp (hs ▸ Multiset.pairwise_sort S (· ≥ ·))).1 x hxL
          obtain ⟨S', hS'_eq⟩ := Multiset.exists_cons_of_mem hm_mem
          have hS'_card : S'.card = N := by
            have hc := congrArg Multiset.card hS'_eq; simp at hc; omega
          have hL_eq : L = S'.sort (· ≥ ·) := by
            have hcoe1 : (m ::ₘ (L : Multiset ℕ)) = S := by
              have hc := Multiset.sort_eq S (· ≥ ·); rw [hs] at hc; exact hc
            have hL_perm : L.Perm (S'.sort (· ≥ ·)) := Multiset.coe_eq_coe.mp
              (((Multiset.cons_inj_right m).mp (hcoe1.trans hS'_eq)).trans
                (Multiset.sort_eq S' (· ≥ ·)).symm)
            have hL_pair : L.Pairwise (· ≥ ·) :=
              (List.pairwise_cons.mp (hs ▸ Multiset.pairwise_sort S (· ≥ ·))).2
            exact hL_perm.eq_of_pairwise' hL_pair (Multiset.pairwise_sort _ _)
          rw [hL_eq]
          by_cases hA_empty : A = 0
          · simp [hA_empty]
          · have hA_nonempty : A.sort (· ≥ ·) ≠ [] := by
              intro hnil; apply hA_empty; rw [← Multiset.sort_eq A (· ≥ ·), hnil]; rfl
            cases hAs : A.sort (· ≥ ·) with
            | nil => exact absurd hAs hA_nonempty
            | cons x LA =>
              have hxA : x ∈ A := (Multiset.mem_sort (· ≥ ·)).mp (by rw [hAs]; simp)
              have hx_max : ∀ y ∈ A, y ≤ x := fun y hy ↦ by
                rcases List.mem_cons.mp (hAs ▸ (Multiset.mem_sort (· ≥ ·)).mpr hy) with rfl | hyL
                · exact le_rfl
                · exact (List.pairwise_cons.mp (hAs ▸ Multiset.pairwise_sort A (· ≥ ·))).1 y hyL
              obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hxA
              have hxm : x ≤ m := hm_ge x (Multiset.mem_of_le hAS hxA)
              have hA'S' : A' ≤ S' := by
                rcases eq_or_lt_of_le hxm with rfl | hx_lt_m
                · exact (Multiset.cons_le_cons_iff x).mp (hS'_eq ▸ hAS)
                · have hm_notMem : m ∉ x ::ₘ A' := fun hm_in ↦
                    not_lt_of_ge (hx_max m hm_in) hx_lt_m
                  exact (Multiset.le_cons_self A' x).trans
                    (multiset_le_of_notMem (hS'_eq ▸ hAS) hm_notMem)
              have hA'k : A'.card ≤ k' := by simp at hAk; omega
              simp only [Multiset.sum_cons]
              exact Nat.add_le_add hxm (ih hS'_card hA'S' k' hA'k)
  exact haux S.card rfl hAS k hAk

/-- Transferring `1 ≤ t ≤ p - q - 1` units from a larger part `p` to a smaller part `q`
(`0 ≤ q < p`) produces a partition strictly dominated by the original partition in
`Nat.Partition.Dominates`. -/
theorem strictlyDominates_transfer {f : ℕ} (M : Multiset ℕ)
    {p q t : ℕ} (hpq : q < p) (ht1 : 1 ≤ t) (ht2 : t ≤ p - q - 1)
    (hsum1 : (p ::ₘ q ::ₘ M).sum = f) (hsum2 : ((p - t) ::ₘ (q + t) ::ₘ M).sum = f) :
    (Nat.Partition.ofSums f (p ::ₘ q ::ₘ M) hsum1).StrictlyDominates
      (Nat.Partition.ofSums f ((p - t) ::ₘ (q + t) ::ₘ M) hsum2) := by
  have hp1 : (Nat.Partition.ofSums f (p ::ₘ q ::ₘ M) hsum1).parts =
      (p ::ₘ q ::ₘ M).filter (· ≠ 0) := by simp [Nat.Partition.ofSums]
  have hp2 : (Nat.Partition.ofSums f ((p - t) ::ₘ (q + t) ::ₘ M) hsum2).parts =
      ((p - t) ::ₘ (q + t) ::ₘ M).filter (· ≠ 0) := by simp [Nat.Partition.ofSums]
  rw [Nat.Partition.strictlyDominates_iff]
  refine ⟨?_, ?_⟩
  · rw [Nat.Partition.dominates_iff, hp1, hp2]
    intro k
    set L := (((p - t) ::ₘ (q + t) ::ₘ M).filter (· ≠ 0)).sort (· ≥ ·)
    have htake_le : (L.take k : Multiset ℕ) ≤ (p - t) ::ₘ (q + t) ::ₘ M := by
      have h1 : (L.take k : Multiset ℕ) ≤ (L : Multiset ℕ) :=
        Multiset.coe_le.mpr (List.take_sublist k L).subperm
      rw [Multiset.sort_eq] at h1; exact h1.trans (Multiset.filter_le _ _)
    have htake_card : (L.take k : Multiset ℕ).card ≤ k := by
      rw [Multiset.coe_card]; exact List.length_take_le k L
    have hdecomp : ∃ A : Multiset ℕ, A ≤ p ::ₘ q ::ₘ M ∧ A.card ≤ k ∧ (L.take k).sum ≤ A.sum := by
      by_cases hpt : p - t ∈ (L.take k : Multiset ℕ)
      · obtain ⟨B₁, hB₁⟩ := Multiset.exists_cons_of_mem hpt
        have hB₁_le : B₁ ≤ (q + t) ::ₘ M := (Multiset.cons_le_cons_iff _).mp (hB₁ ▸ htake_le)
        by_cases hqt : q + t ∈ B₁
        · obtain ⟨B₂, hB₂⟩ := Multiset.exists_cons_of_mem hqt
          have heq12 := hB₁.trans (congrArg (Multiset.cons _) hB₂)
          refine ⟨p ::ₘ q ::ₘ B₂, Multiset.cons_le_cons p (Multiset.cons_le_cons q
              ((Multiset.cons_le_cons_iff _).mp (hB₂ ▸ hB₁_le))),
            by have hc := congrArg Multiset.card heq12; simp at hc ⊢; omega,
            by have hs := congrArg Multiset.sum heq12; simp at hs ⊢; omega⟩
        · refine ⟨p ::ₘ B₁, le_trans (Multiset.cons_le_cons p (multiset_le_of_notMem hB₁_le hqt))
              (Multiset.cons_le_cons p (Multiset.le_cons_self M q)),
            by have hc := congrArg Multiset.card hB₁; simp at hc ⊢; omega,
            by have hs := congrArg Multiset.sum hB₁; simp at hs ⊢; omega⟩
      · have hno_pt : (L.take k : Multiset ℕ) ≤ (q + t) ::ₘ M := multiset_le_of_notMem htake_le hpt
        by_cases hqt : q + t ∈ (L.take k : Multiset ℕ)
        · obtain ⟨B₁, hB₁⟩ := Multiset.exists_cons_of_mem hqt
          refine ⟨p ::ₘ B₁,
            le_trans (Multiset.cons_le_cons p ((Multiset.cons_le_cons_iff _).mp (hB₁ ▸ hno_pt)))
              (Multiset.cons_le_cons p (Multiset.le_cons_self M q)),
            by have hc := congrArg Multiset.card hB₁; simp at hc ⊢; omega,
            by have hs := congrArg Multiset.sum hB₁; simp at hs ⊢; omega⟩
        · refine ⟨(L.take k : Multiset ℕ), le_trans (multiset_le_of_notMem hno_pt hqt)
              (le_trans (Multiset.le_cons_self M q) (Multiset.le_cons_self _ p)),
            htake_card, by simp⟩
    obtain ⟨A, hAS, hAk, hsum_le⟩ := hdecomp
    have hA_pos_sum : (A.filter (· ≠ 0)).sum = A.sum := by
      have hzero : (A.filter (fun x ↦ ¬ x ≠ 0)).sum = 0 :=
        Multiset.sum_eq_zero fun x hx ↦ by have := (Multiset.mem_filter.mp hx).2; omega
      have hsum := congrArg Multiset.sum (Multiset.filter_add_not (· ≠ 0) A)
      rw [Multiset.sum_add, hzero, add_zero] at hsum; exact hsum
    exact hsum_le.trans (hA_pos_sum ▸ sum_take_le_sum_take_sort
      (Multiset.filter_le_filter _ hAS) k
      ((Multiset.card_le_card (Multiset.filter_le _ A)).trans hAk))
  · intro heq
    have hparts := congrArg Nat.Partition.parts heq
    rw [hp1, hp2] at hparts
    have hc := congrArg (Multiset.count p) hparts
    simp [show p ≠ 0 by omega, show p ≠ q by omega, show p ≠ p - t by omega,
      show p ≠ q + t by omega] at hc

/-- The bottom partition `(1^f)` of `f` consisting of `f` parts equal to `1`, canonically given
by `TauCeti.Nat.Partition.ones f`. -/
abbrev bottomPartition (f : ℕ) : f.Partition :=
  TauCeti.Nat.Partition.ones f

theorem bottomPartition_parts (f : ℕ) :
    (bottomPartition f).parts = Multiset.replicate f 1 :=
  TauCeti.Nat.Partition.ones_parts f

theorem card_parts_bottomPartition (f : ℕ) : (bottomPartition f).parts.card = f := by
  simp

/-- Counterexample to the shifted Laplace–Beltrami eigenvalue expression: at `n = 2`,
`y = ![1, 2]`, and `u(y) = y₀ + y₁` (`κ = (1)`), `laplaceBeltramiRadial` satisfies
`Δ u(y) = 2 * u(y)` (`laplaceBeltramiRadialEigenvalue 2 ![1, 0] = 2`), whereas
`laplaceBeltramiEigenvalue 2 ![1, 0] = 1` omits `-(n - 3) ∑ kᵢ`. -/
theorem erratum_eq4_16_eigenvalue_shift_counterexample :
    let y : Fin 2 → ℝ := ![1, 2]
    let u : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 + z 1
    laplaceBeltramiRadial 2 u y = 2 * u y ∧
      laplaceBeltramiRadial 2 u y ≠ laplaceBeltramiEigenvalue 2 ![1, 0] * u y := by
  intro y u
  have hu : u = fun z : Fin 2 → ℝ ↦ ∏ r : Fin 2, z r ^ (![1, 0] : Fin 2 → ℕ) r +
      ∏ r : Fin 2, z r ^ (![0, 1] : Fin 2 → ℕ) r := by
    ext z; simp [u, Fin.prod_univ_two]
  have hcd : ∀ (a : Fin 2 → ℕ) (i : Fin 2) (z : Fin 2 → ℝ),
      ContDiff ℝ 2 (fun t ↦ ∏ r : Fin 2, Function.update z i t r ^ a r) := fun a i z ↦ by
    simp_rw [monomial_update_eq]; fun_prop
  have hval : laplaceBeltramiRadial 2 u y = 6 := by
    rw [hu, laplaceBeltramiRadial_add 2 (hcd ![1, 0]) (hcd ![0, 1]) y,
      laplaceBeltramiRadial_monomial, laplaceBeltramiRadial_monomial]
    simp [Fin.sum_univ_two, Fin.prod_univ_two, y]; norm_num
  have huy : u y = 3 := by simp [u, y]; norm_num
  have heig : laplaceBeltramiEigenvalue 2 ![1, 0] = 1 := by
    simp [laplaceBeltramiEigenvalue, Fin.sum_univ_two]; norm_num
  rw [hval, huy, heig]; norm_num

end LaplaceBeltramiCore

end Papers.arxiv_2410_13558
