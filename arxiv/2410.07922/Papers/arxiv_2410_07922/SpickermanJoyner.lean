module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v1),
   https://arxiv.org/abs/2410.07922v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.BinetFormula
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Topology.Algebra.Polynomial

/-!
# Alternative Initial Conditions: Spickerman–Joyner and Lagrange Interpolation

This module formalizes Section 6 of S. R. Mane, *Solutions for $k$-generalized
Fibonacci numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v1`):

* Spickerman–Joyner sequence `sjU` ($u_0 = 1$, $u_n = 2^{n - 1}$ for $1 \le n < k$,
  $u_k = 2^{k - 1}$), geometric family `sjGeom` ($w_n(\mu) = \mu^n$ for $0 \le n < k$),
  `sjV` ($v_n = w_n(2)$), and the index-shift identity $w_n(2) = u_{n + 1}$.
* Lagrange coefficients `sjCoeff k μ j` ($L_j(\mu)$), product formula,
  Vandermonde system, Binet expansion $w_n(\mu) = \sum_j L_j(\mu) \zeta_j^n$, derivative
  $A_k'(\zeta_j)$, closed form, $\mu \to 1$
  limit, and root specialization $L_j(\zeta_i) = \delta_{ij}$.
* Proposition 6.1: $\mu = 2$ specialization, original coefficients
  `sjOrigCoeff` ($d_j$), $c_j(2) = d_j \zeta_j$, and
  $u_n = \sum_{j = 0}^{k - 1} d_j \zeta_j^n$ for all $n \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2410_07922.sjU`, `sjU_zero`, `sjU_init`, `sjU_order`, `sjGeom`, `sjV`,
  `sjGeom_two_eq_sjU_succ`: sequences and shift identity.
* `Papers.arxiv_2410_07922.sjCoeff`, `sjCoeff_eq_prod_div_prod`,
  `vandermonde_transpose_mulVec_sjCoeff`, `sjGeom_eq_sum_sjCoeff`,
  `derivative_auxPoly_eval_fibRoot`, `sjCoeff_eq_closedForm`, `sjCoeff_one`,
  `tendsto_sjCoeff_one`, `tendsto_sjCoeff_closedForm_one`, `sjCoeff_fibRoot`:
  Lagrange coefficients, limits, and root case.
* `Papers.arxiv_2410_07922.sjOrigCoeff`, `two_mul_fibRoot_pow_sub_ne_zero`,
  `sjCoeff_two_eq`, `sjCoeff_two_eq_sjOrigCoeff_mul`, `sjU_eq_sum_sjOrigCoeff`: Proposition 6.1.

## Source correspondence

* `\label{sec:SJ}`: `sjU`, `sjU_zero`, `sjU_init`, `sjU_order`, `sjGeom`, `sjV`,
  `sjGeom_two_eq_sjU_succ`, `sjV_eq_sjU_succ`, `sjCoeff_one`, `tendsto_sjCoeff_one`,
  `sjCoeff_fibRoot`
* `\label{eq:Lpoly}`, `\label{eq:cell_SJ}`: `sjCoeff`,
  `sjCoeff_eq_prod_div_prod`, `vandermonde_transpose_mulVec_sjCoeff`, `sjGeom_eq_sum_sjCoeff`,
  `derivative_auxPoly_eval_fibRoot`, `sjCoeff_eq_closedForm`, `tendsto_sjCoeff_closedForm_one`
* Proposition 6.1: `sjOrigCoeff`,
  `sjOrigCoeff_eq_pow_sub`, `two_mul_fibRoot_pow_sub_ne_zero`, `sjCoeff_two_eq`,
  `sjCoeff_two_eq_sjOrigCoeff_mul`, `sjU_eq_sum_sjOrigCoeff`, `sjU_eq_sum_pow_sub`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07922

open Finset Filter Polynomial
open scoped Matrix Topology

/-! ### 1. The Spickerman–Joyner and geometric initial-value sequences -/

section Sequences

/-- The Spickerman–Joyner sequence $u_n$ solving `fibRecurrence k R` with $u_0 = 1$ and
$u_n = 2^{n - 1}$ for $1 \le n < k$ (`\label{sec:SJ}` of `arXiv:2410.07922v1`), totalized to `0`
when `k = 0`. -/
@[expose]
noncomputable def sjU (k : ℕ) (R : Type*) [CommSemiring R] : ℕ → R :=
  if 0 < k then
    (fibRecurrence k R).mkSol fun i ↦
      if (i : ℕ) = 0 then (1 : R) else (2 : R) ^ ((i : ℕ) - 1)
  else
    0

/-- Unfolding formula for `sjU k R` when `0 < k`. -/
theorem sjU_def {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] :
    sjU k R = (fibRecurrence k R).mkSol fun i ↦
      if (i : ℕ) = 0 then (1 : R) else (2 : R) ^ ((i : ℕ) - 1) := by simp [sjU, hk]

/-- For `0 < k`, `sjU k R` solves `fibRecurrence k R`. -/
theorem isSolution_sjU {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] :
    (fibRecurrence k R).IsSolution (sjU k R) := by
  rw [sjU_def hk]; exact (fibRecurrence k R).is_sol_mkSol _

/-- Recurrence relation $u_{n + k} = \sum_{i = 0}^{k - 1} u_{n + i}$ for `0 < k`. -/
theorem sjU_add_order {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] (n : ℕ) :
    sjU k R (n + k) = ∑ i : Fin k, sjU k R (n + i) :=
  (isSolution_fibRecurrence_iff k (sjU k R)).mp (isSolution_sjU hk R) n

/-- Initial value $u_0 = 1$ for `0 < k`. -/
@[simp]
theorem sjU_zero {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] : sjU k R 0 = 1 := by
  rw [sjU_def hk]
  simpa using (fibRecurrence k R).mkSol_eq_init
    (fun i ↦ if (i : ℕ) = 0 then (1 : R) else (2 : R) ^ ((i : ℕ) - 1))
    ⟨0, lt_of_lt_of_eq hk (fibRecurrence_order k R).symm⟩

/-- Initial values $u_n = 2^{n - 1}$ for `1 ≤ n < k`. -/
@[simp]
theorem sjU_init {k n : ℕ} (R : Type*) [CommSemiring R] (hn1 : 1 ≤ n) (hnk : n < k) :
    sjU k R n = 2 ^ (n - 1) := by
  have hk : 0 < k := by omega
  rw [sjU_def hk]
  have hn0 : n ≠ 0 := by omega
  simpa [hn0] using (fibRecurrence k R).mkSol_eq_init
    (fun i ↦ if (i : ℕ) = 0 then (1 : R) else (2 : R) ^ ((i : ℕ) - 1))
    ⟨n, lt_of_lt_of_eq hnk (fibRecurrence_order k R).symm⟩

/-- Next-term identity $u_k = 1 + 1 + 2 + \dots + 2^{k - 2} = 2^{k - 1}$ for `2 ≤ k`. -/
theorem sjU_order {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommSemiring R] :
    sjU k R k = 2 ^ (k - 1) := by
  have hk0 : 0 < k := by omega
  have hrec := sjU_add_order hk0 R 0
  simp only [zero_add] at hrec
  rw [← Finset.sum_range (fun i ↦ sjU k R i), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hk0, sjU_zero hk0 R] at hrec
  have hsum : ∑ i ∈ Finset.Ico 1 k, sjU k R i = ∑ m ∈ Finset.range (k - 1), (2 : R) ^ m := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [sjU_init R (by omega) (by omega), add_comm 1 m, Nat.add_sub_cancel]
  have hgeom : ∀ M : ℕ, (1 : R) + ∑ m ∈ Finset.range M, (2 : R) ^ m = (2 : R) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ']; ring
  rw [hrec, hsum, hgeom (k - 1)]

/-- Explicit closed form $u_n = 2^{n - 1}$ for all $1 \le n \le k$ and $k \ge 2$
(`\label{sec:SJ}` of `arXiv:2410.07922v1`). -/
theorem sjU_eq_two_pow_sub {k n : ℕ} (hk : 2 ≤ k) (R : Type*) [CommSemiring R]
    (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    sjU k R n = 2 ^ (n - 1) := by
  rcases eq_or_lt_of_le hnk with rfl | hlt
  · exact sjU_order hk R
  · exact sjU_init R hn1 hlt

/-- Solution $w_n(\mu)$ of `fibRecurrence k R` with geometric initial values $w_n(\mu) = \mu^n$
for $0 \le n < k$ (`\label{sec:SJ}` of `arXiv:2410.07922v1`). -/
@[expose]
noncomputable def sjGeom (k : ℕ) {R : Type*} [CommSemiring R] (μ : R) : ℕ → R :=
  (fibRecurrence k R).mkSol (fun i ↦ μ ^ i.1)

/-- Definitional unfolding of `sjGeom`. -/
theorem sjGeom_def (k : ℕ) {R : Type*} [CommSemiring R] (μ : R) :
    sjGeom k μ = (fibRecurrence k R).mkSol (fun i ↦ μ ^ i.1) := rfl

/-- The shifted Spickerman–Joyner sequence $v_n = w_n(2)$ with initial tuple
$(1, 2, 4, \dots, 2^{k - 1})$. -/
@[expose]
noncomputable def sjV (k : ℕ) (R : Type*) [CommSemiring R] : ℕ → R := sjGeom k (2 : R)

/-- Definitional unfolding of `sjV`. -/
theorem sjV_def (k : ℕ) (R : Type*) [CommSemiring R] : sjV k R = sjGeom k (2 : R) := rfl

/-- `sjGeom k μ` solves `fibRecurrence k R`. -/
theorem isSolution_sjGeom (k : ℕ) {R : Type*} [CommSemiring R] (μ : R) :
    (fibRecurrence k R).IsSolution (sjGeom k μ) := (fibRecurrence k R).is_sol_mkSol _

/-- Initial values $w_n(\mu) = \mu^n$ for `n < k`. -/
@[simp]
theorem sjGeom_init (k : ℕ) {R : Type*} [CommSemiring R] (μ : R) {n : ℕ} (hn : n < k) :
    sjGeom k μ n = μ ^ n := by
  rw [sjGeom_def]
  exact (fibRecurrence k R).mkSol_eq_init (fun i ↦ μ ^ i.1)
    ⟨n, lt_of_lt_of_eq hn (fibRecurrence_order k R).symm⟩

/-- Index-shift identity relating `sjGeom k 2` ($w_n(2)$) and `sjU k` ($u_{n + 1}$) for `2 ≤ k`. -/
theorem sjGeom_two_eq_sjU_succ {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommSemiring R] (n : ℕ) :
    sjGeom k (2 : R) n = sjU k R (n + 1) := by
  have hk0 : 0 < k := by omega
  have hshift_sol : (fibRecurrence k R).IsSolution (fun m ↦ sjU k R (m + 1)) := by
    rw [isSolution_fibRecurrence_iff]
    intro m
    rw [show m + k + 1 = (m + 1) + k by omega, sjU_add_order hk0 R (m + 1)]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (sjU k R) (by omega)
  have hinit : Set.EqOn (sjGeom k (2 : R)) (fun m ↦ sjU k R (m + 1))
      ↑(Finset.range (fibRecurrence k R).order) := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_range, fibRecurrence_order] at hm
    rw [sjGeom_init k (2 : R) hm]
    dsimp only
    by_cases hlt : m + 1 < k
    · rw [sjU_init R (by omega) hlt, add_tsub_cancel_right]
    · have heq : m + 1 = k := by omega
      rw [heq, sjU_order hk R, show k - 1 = m by omega]
  exact congrFun (((fibRecurrence k R).eq_iff_eqOn_range_order (sjGeom k (2 : R))
    (fun m ↦ sjU k R (m + 1)) (isSolution_sjGeom k (2 : R)) hshift_sol).mpr hinit) n

/-- Index-shift identity $v_n = u_{n + 1}$ for `sjV` and `2 ≤ k`. -/
theorem sjV_eq_sjU_succ {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommSemiring R] (n : ℕ) :
    sjV k R n = sjU k R (n + 1) := by rw [sjV_def, sjGeom_two_eq_sjU_succ hk R n]

end Sequences

/-! ### 2. Lagrange interpolation coefficients and closed-form ratio -/

section LagrangeCoeff

private lemma isSolution_sum_fibRoot_pow {k : ℕ} (hk : 2 ≤ k) (c : Fin k → ℂ) :
    (fibRecurrence k ℂ).IsSolution (fun m ↦ ∑ j : Fin k, c j * fibRoot k j ^ m) := by
  rw [LinearRecurrence.is_sol_iff_mem_solSpace]
  have heq : (fun m ↦ ∑ j : Fin k, c j * fibRoot k j ^ m) =
      ∑ j : Fin k, c j • (fun m : ℕ ↦ fibRoot k j ^ m) := by ext m; simp [smul_eq_mul]
  rw [heq]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [← LinearRecurrence.is_sol_iff_mem_solSpace, LinearRecurrence.geom_sol_iff_root_charPoly]
  exact isRoot_fibRoot_auxPoly hk j

/-- The Lagrange basis coefficient $c_j(\mu) = L_j(\mu)$ at the Fuss-Catalan roots
$\zeta_0, \dots, \zeta_{k - 1}$ (`\label{eq:Lpoly}` of `arXiv:2410.07922v1`). -/
@[expose]
noncomputable def sjCoeff (k : ℕ) (μ : ℂ) (j : Fin k) : ℂ :=
  (Lagrange.basis Finset.univ (fibRoot k) j).eval μ

/-- Definitional unfolding of `sjCoeff`. -/
theorem sjCoeff_def (k : ℕ) (μ : ℂ) (j : Fin k) :
    sjCoeff k μ j = (Lagrange.basis Finset.univ (fibRoot k) j).eval μ := rfl

/-- Product-ratio formula for $L_j(\mu)$ (`\label{eq:Lpoly}` of `arXiv:2410.07922v1`):
$L_j(\mu) = \frac{\prod_{s \ne j} (\mu - \zeta_s)}{\prod_{s \ne j} (\zeta_j - \zeta_s)}$. -/
theorem sjCoeff_eq_prod_div_prod (k : ℕ) (μ : ℂ) (j : Fin k) :
    sjCoeff k μ j =
      (∏ s ∈ Finset.univ.erase j, (μ - fibRoot k s)) /
        ∏ s ∈ Finset.univ.erase j, (fibRoot k j - fibRoot k s) := by
  rw [sjCoeff_def, Lagrange.basis, Polynomial.eval_prod]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]

/-- For $k \ge 2$, `sjCoeff k μ` solves $V^\top c(\mu) = (1, \mu, \dots, \mu^{k - 1})^\top$. -/
theorem vandermonde_transpose_mulVec_sjCoeff {k : ℕ} (hk : 2 ≤ k) (μ : ℂ) :
    (Matrix.vandermonde (fibRoot k))ᵀ *ᵥ sjCoeff k μ = fun i : Fin k ↦ μ ^ i.1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hdeg : ((Polynomial.X : ℂ[X]) ^ (i : ℕ)).degree < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr i.isLt
  have hinterp := Lagrange.eq_interpolate_of_eval_eq (fun j : Fin k ↦ fibRoot k j ^ (i : ℕ))
    (fibRoot_injective hk).injOn hdeg (f := (Polynomial.X : ℂ[X]) ^ (i : ℕ)) fun j _ ↦ by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
  have heval := congrArg (Polynomial.eval μ) hinterp
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at heval
  simpa [sjCoeff_def] using heval.symm

/-- Binet-style expansion of $w_n(\mu)$ for $k \ge 2$:
$w_n(\mu) = \sum_{j = 0}^{k - 1} L_j(\mu) \zeta_j^n$. -/
theorem sjGeom_eq_sum_sjCoeff {k : ℕ} (hk : 2 ≤ k) (μ : ℂ) (n : ℕ) :
    sjGeom k μ n = ∑ j : Fin k, sjCoeff k μ j * fibRoot k j ^ n := by
  let u : ℕ → ℂ := fun m ↦ ∑ j : Fin k, sjCoeff k μ j * fibRoot k j ^ m
  have hinit : Set.EqOn (sjGeom k μ) u ↑(Finset.range (fibRecurrence k ℂ).order) := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_range, fibRecurrence_order] at hm
    have hv := congrFun (vandermonde_transpose_mulVec_sjCoeff hk μ) ⟨m, hm⟩
    rw [sjGeom_init k μ hm]
    simpa [u, Matrix.mulVec, dotProduct, mul_comm] using hv.symm
  exact congrFun (((fibRecurrence k ℂ).eq_iff_eqOn_range_order (sjGeom k μ) u
    (isSolution_sjGeom k μ) (isSolution_sum_fibRoot_pow hk (sjCoeff k μ))).mpr hinit) n

/-- Dual evaluations of $A_k'(\zeta_j)$ for $k \ge 2$ (`\label{eq:denom_Lpoly}` of
`arXiv:2410.07922v1`):
$A_k'(\zeta_j) = \frac{(k + 1)\zeta_j - 2k}{\zeta_j - 1} \zeta_j^{k - 1}
= \prod_{s \ne j} (\zeta_j - \zeta_s)$. -/
theorem derivative_auxPoly_eval_fibRoot {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (Polynomial.derivative (auxPoly k ℂ)).eval (fibRoot k j) =
        (((k + 1 : ℂ) * fibRoot k j - 2 * k) / (fibRoot k j - 1)) *
          fibRoot k j ^ (k - 1) ∧
      (Polynomial.derivative (auxPoly k ℂ)).eval (fibRoot k j) =
        ∏ s ∈ Finset.univ.erase j, (fibRoot k j - fibRoot k s) := by
  have hderiv_rel :
      (Polynomial.derivative (trinomialPoly k ℂ)).eval (fibRoot k j) =
        (fibRoot k j - 1) * (Polynomial.derivative (auxPoly k ℂ)).eval (fibRoot k j) := by
    rw [← X_sub_one_mul_auxPoly, Polynomial.derivative_mul]
    have hroot : (auxPoly k ℂ).eval (fibRoot k j) = 0 := isRoot_fibRoot_auxPoly hk j
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one,
      sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, hroot, zero_add]
  have hne : fibRoot k j - 1 ≠ 0 := sub_ne_zero.mpr (fibRoot_ne_one hk j)
  obtain ⟨hd1, hd2⟩ := derivative_trinomialPoly_eval_fibRoot hk j
  refine ⟨mul_left_cancel₀ hne ?_, mul_left_cancel₀ hne ?_⟩
  · rw [← hderiv_rel, hd1]; field_simp [hne]
  · rw [← hderiv_rel, hd2]

private lemma sjCoeff_eq_eval_div {k : ℕ} (hk : 2 ≤ k) {μ : ℂ} (j : Fin k)
    (hμj : μ - fibRoot k j ≠ 0) :
    sjCoeff k μ j =
      ((auxPoly k ℂ).eval μ / (μ - fibRoot k j)) *
        ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) /
        fibRoot k j ^ (k - 1) := by
  have hprod :
      (μ - fibRoot k j) * ∏ s ∈ Finset.univ.erase j, (μ - fibRoot k s) =
        (auxPoly k ℂ).eval μ := by
    rw [auxPoly_eq_prod_fibRoot hk, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.mul_prod_erase Finset.univ (fun s ↦ μ - fibRoot k s) (Finset.mem_univ j)
  have hnum : ∏ s ∈ Finset.univ.erase j, (μ - fibRoot k s) =
      (auxPoly k ℂ).eval μ / (μ - fibRoot k j) := by
    apply mul_left_cancel₀ hμj; rw [hprod, mul_div_cancel₀ _ hμj]
  have hden := derivative_auxPoly_eval_fibRoot hk j
  rw [sjCoeff_eq_prod_div_prod, hnum, hden.2.symm.trans hden.1]
  field_simp [hμj, sub_ne_zero.mpr (fibRoot_ne_one hk j),
    k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j, pow_ne_zero _ (fibRoot_ne_zero hk j)]

/-- Closed-form ratio for `sjCoeff k μ j` when $\mu \ne 1$ and $A_k(\mu) \ne 0$ for $k \ge 2$
(`\label{eq:cell_SJ}` of `arXiv:2410.07922v1`). -/
theorem sjCoeff_eq_closedForm {k : ℕ} (hk : 2 ≤ k) {μ : ℂ} (hμ1 : μ ≠ 1)
    (hμroot : ¬ (auxPoly k ℂ).IsRoot μ) (j : Fin k) :
    sjCoeff k μ j =
      ((μ ^ (k + 1) - 2 * μ ^ k + 1) / ((μ - 1) * (μ - fibRoot k j))) *
        ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) /
        fibRoot k j ^ (k - 1) := by
  have hμj : μ - fibRoot k j ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hμroot (h ▸ isRoot_fibRoot_auxPoly hk j)
  have htr : (auxPoly k ℂ).eval μ = (μ ^ (k + 1) - 2 * μ ^ k + 1) / (μ - 1) := by
    have h := congrArg (Polynomial.eval μ) (X_sub_one_mul_auxPoly k ℂ)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      trinomialPoly_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_ofNat] at h
    exact eq_div_of_mul_eq (sub_ne_zero.mpr hμ1) (by rw [mul_comm, h])
  rw [sjCoeff_eq_eval_div hk j hμj, htr, div_div]

end LagrangeCoeff

/-! ### 3. Limit as $\mu \to 1$ and specialization at roots $\mu = \zeta_i$ -/

section LimitAndRoots

/-- Explicit evaluation at $\mu = 1$ for $k \ge 2$:
$L_j(1) = \frac{k - 1}{((k + 1)\zeta_j - 2k)\zeta_j^{k - 1}}$. -/
theorem sjCoeff_one {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    sjCoeff k 1 j =
      ((k : ℂ) - 1) / (((k + 1 : ℂ) * fibRoot k j - 2 * k) * fibRoot k j ^ (k - 1)) := by
  have h1j : (1 : ℂ) - fibRoot k j ≠ 0 := sub_ne_zero.mpr (fibRoot_ne_one hk j).symm
  rw [sjCoeff_eq_eval_div hk j h1j, eval_one_auxPoly,
    show (1 : ℂ) - fibRoot k j = -(fibRoot k j - 1) by ring]
  field_simp [sub_ne_zero.mpr (fibRoot_ne_one hk j),
    k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j, pow_ne_zero _ (fibRoot_ne_zero hk j)]
  ring

/-- Continuity of the Lagrange coefficient $\mu \mapsto L_j(\mu)$ on $\mathbb{C}$. -/
theorem continuous_sjCoeff (k : ℕ) (j : Fin k) : Continuous (fun μ : ℂ ↦ sjCoeff k μ j) := by
  simpa only [sjCoeff_def] using (Lagrange.basis Finset.univ (fibRoot k) j).continuous

/-- Limit of `sjCoeff k μ j` as $\mu \to 1$ for $k \ge 2$ (`\label{sec:SJ}` of
`arXiv:2410.07922v1`):
$\lim_{\mu \to 1} L_j(\mu) = \frac{k - 1}{((k + 1)\zeta_j - 2k)\zeta_j^{k - 1}}$. -/
theorem tendsto_sjCoeff_one {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    Tendsto (fun μ : ℂ ↦ sjCoeff k μ j) (nhds 1)
      (nhds (((k : ℂ) - 1) /
        (((k + 1 : ℂ) * fibRoot k j - 2 * k) * fibRoot k j ^ (k - 1)))) := by
  rw [← sjCoeff_one hk j]; exact (continuous_sjCoeff k j).continuousAt

/-- Removable-singularity limit as $\mu \to 1$ ($\mu \ne 1$) of the closed-form expression
`\label{eq:cell_SJ}` for $L_j(\mu)$ ($k \ge 2$). -/
theorem tendsto_sjCoeff_closedForm_one {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    Tendsto
      (fun μ : ℂ ↦
        ((μ ^ (k + 1) - 2 * μ ^ k + 1) / ((μ - 1) * (μ - fibRoot k j))) *
          ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) /
          fibRoot k j ^ (k - 1))
      (𝓝[≠] (1 : ℂ))
      (nhds (((k : ℂ) - 1) /
        (((k + 1 : ℂ) * fibRoot k j - 2 * k) * fibRoot k j ^ (k - 1)))) := by
  have h1_not_mem : (1 : ℂ) ∉ Set.range (fibRoot k) := by
    rintro ⟨s, hs⟩
    exact fibRoot_ne_one hk s hs
  have hcompl_nhds : (Set.range (fibRoot k))ᶜ ∈ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_le_nhds
      ((Set.finite_range (fibRoot k)).isClosed.isOpen_compl.mem_nhds h1_not_mem)
  have hev :
      (fun μ : ℂ ↦ sjCoeff k μ j) =ᶠ[𝓝[≠] (1 : ℂ)]
        (fun μ : ℂ ↦
          ((μ ^ (k + 1) - 2 * μ ^ k + 1) / ((μ - 1) * (μ - fibRoot k j))) *
            ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) /
            fibRoot k j ^ (k - 1)) := by
    filter_upwards [self_mem_nhdsWithin, hcompl_nhds] with μ hμ1 hμrange
    have hμroot : ¬ (auxPoly k ℂ).IsRoot μ := by
      intro hroot
      rw [Polynomial.IsRoot.def, auxPoly_eq_prod_fibRoot hk, Polynomial.eval_prod] at hroot
      obtain ⟨s, _, hs⟩ := Finset.prod_eq_zero_iff.mp hroot
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hs
      exact hμrange ⟨s, hs.symm⟩
    exact sjCoeff_eq_closedForm hk hμ1 hμroot j
  exact ((tendsto_sjCoeff_one hk j).mono_left nhdsWithin_le_nhds).congr' hev

/-- Root specialization for $k \ge 2$: $L_j(\zeta_i) = \delta_{ij}$. -/
@[simp]
theorem sjCoeff_fibRoot {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    sjCoeff k (fibRoot k i) j = if i = j then 1 else 0 := by
  rw [sjCoeff_def]
  split_ifs with hij
  · subst hij; exact Lagrange.eval_basis_self (fibRoot_injective hk).injOn (Finset.mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)

end LimitAndRoots

/-! ### 4. Proposition 6.1: Specialization to $\mu = 2$ and Spickerman–Joyner's formula -/

section Proposition61

/-- Original Spickerman–Joyner coefficient
$d_j = \frac{\zeta_j^k (\zeta_j - 1)}{2\zeta_j^k - (k + 1)}$ (`\label{eq:SJ_dj}` of
`arXiv:2410.07922v1`). -/
@[expose]
noncomputable def sjOrigCoeff (k : ℕ) (j : Fin k) : ℂ :=
  fibRoot k j ^ k * (fibRoot k j - 1) / (2 * fibRoot k j ^ k - (k + 1 : ℂ))

/-- Definitional unfolding of `sjOrigCoeff`. -/
theorem sjOrigCoeff_def (k : ℕ) (j : Fin k) :
    sjOrigCoeff k j =
      fibRoot k j ^ k * (fibRoot k j - 1) / (2 * fibRoot k j ^ k - (k + 1 : ℂ)) := rfl

/-- Numerator-expanded form $d_j = \frac{\zeta_j^{k + 1} - \zeta_j^k}{2\zeta_j^k - (k + 1)}$
matching `\label{eq:SJ_dj}` and `\label{eq:SJ_un}`. -/
theorem sjOrigCoeff_eq_pow_sub (k : ℕ) (j : Fin k) :
    sjOrigCoeff k j =
      (fibRoot k j ^ (k + 1) - fibRoot k j ^ k) / (2 * fibRoot k j ^ k - (k + 1 : ℂ)) := by
  rw [sjOrigCoeff_def, pow_succ]; ring_nf

private lemma fibRoot_pow_mul_two_sub {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    fibRoot k j ^ k * (2 - fibRoot k j) = 1 := by
  have htr : (trinomialPoly k ℂ).eval (fibRoot k j) = 0 := by
    rw [← X_sub_one_mul_auxPoly, Polynomial.eval_mul]
    exact mul_eq_zero_of_right _ (isRoot_fibRoot_auxPoly hk j)
  rw [trinomialPoly_def] at htr
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at htr
  rw [pow_succ] at htr; linear_combination -htr

private lemma two_mul_fibRoot_pow_sub_eq {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    2 * fibRoot k j ^ k - (k + 1 : ℂ) =
      fibRoot k j ^ k * ((k + 1 : ℂ) * fibRoot k j - 2 * k) := by
  have hpow1 : fibRoot k j ^ (k + 1) = 2 * fibRoot k j ^ k - 1 := by
    rw [pow_succ]; linear_combination -(fibRoot_pow_mul_two_sub hk j)
  calc 2 * fibRoot k j ^ k - (k + 1 : ℂ)
      = (k + 1 : ℂ) * (2 * fibRoot k j ^ k - 1) - 2 * k * fibRoot k j ^ k := by ring
    _ = (k + 1 : ℂ) * fibRoot k j ^ (k + 1) - 2 * k * fibRoot k j ^ k := by rw [hpow1]
    _ = fibRoot k j ^ k * ((k + 1 : ℂ) * fibRoot k j - 2 * k) := by rw [pow_succ]; ring

/-- Nonvanishing of the Spickerman–Joyner denominator $2\zeta_j^k - (k + 1)$ for $k \ge 2$. -/
theorem two_mul_fibRoot_pow_sub_ne_zero {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    2 * fibRoot k j ^ k - (k + 1 : ℂ) ≠ 0 := by
  rw [two_mul_fibRoot_pow_sub_eq hk j]
  exact mul_ne_zero (pow_ne_zero k (fibRoot_ne_zero hk j))
    (k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j)

/-- Evaluating `auxPoly k R` at `2` gives `1`. -/
theorem eval_two_auxPoly (k : ℕ) (R : Type*) [CommRing R] : (auxPoly k R).eval 2 = 1 := by
  have h := congrArg (Polynomial.eval (2 : R)) (X_sub_one_mul_auxPoly k R)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    trinomialPoly_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_ofNat] at h
  rw [show (2 : R) - 1 = 1 by ring, one_mul,
    show (2 : R) ^ (k + 1) - 2 * (2 : R) ^ k + 1 = 1 by rw [pow_succ']; ring] at h
  exact h

/-- Proposition 6.1 ($\mu = 2$ Lagrange coefficient, `\label{eq:SJ_cj}` of
`arXiv:2410.07922v1`): for $k \ge 2$,
$L_j(2) = \frac{\zeta_j (\zeta_j - 1)}{(k + 1)\zeta_j - 2k}$. -/
theorem sjCoeff_two_eq {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    sjCoeff k 2 j =
      fibRoot k j * (fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k) := by
  have h2not : ¬ (auxPoly k ℂ).IsRoot 2 := by
    rw [Polynomial.IsRoot.def, eval_two_auxPoly]; exact one_ne_zero
  rw [sjCoeff_eq_closedForm hk (by norm_num) h2not j]
  have hfac := fibRoot_pow_mul_two_sub hk j
  have hsub_ne : (2 : ℂ) - fibRoot k j ≠ 0 := right_ne_zero_of_mul_eq_one hfac
  have hpow_eq : fibRoot k j ^ k = fibRoot k j * fibRoot k j ^ (k - 1) := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [pow_succ']
  rw [show (2 : ℂ) ^ (k + 1) - 2 * (2 : ℂ) ^ k + 1 = 1 by rw [pow_succ']; ring,
    show (2 : ℂ) - 1 = 1 by norm_num, one_mul,
    show 1 / (2 - fibRoot k j) = fibRoot k j ^ k from
      div_eq_of_eq_mul hsub_ne (by linear_combination -hfac),
    hpow_eq]
  field_simp [pow_ne_zero _ (fibRoot_ne_zero hk j), k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j]

/-- Proposition 6.1 coefficient relation $c_j(2) = d_j \zeta_j$ for $k \ge 2$. -/
theorem sjCoeff_two_eq_sjOrigCoeff_mul {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    sjCoeff k 2 j = sjOrigCoeff k j * fibRoot k j := by
  rw [sjCoeff_two_eq hk j, sjOrigCoeff_def, two_mul_fibRoot_pow_sub_eq hk j]
  field_simp [pow_ne_zero k (fibRoot_ne_zero hk j), k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j]

/-- Proposition 6.1 (`\label{eq:SJ_un}` of `arXiv:2410.07922v1`): for every $k \ge 2$ and
every $n \in \mathbb{N}$ (including $n = 0$),
$u_n = \sum_{j = 0}^{k - 1} d_j \zeta_j^n$. -/
theorem sjU_eq_sum_sjOrigCoeff {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    sjU k ℂ n = ∑ j : Fin k, sjOrigCoeff k j * fibRoot k j ^ n := by
  let g : ℕ → ℂ := fun m ↦ ∑ j : Fin k, sjOrigCoeff k j * fibRoot k j ^ m
  have hsucc : ∀ m : ℕ, sjU k ℂ (m + 1) = g (m + 1) := fun m ↦ by
    rw [← sjGeom_two_eq_sjU_succ hk ℂ m, sjGeom_eq_sum_sjCoeff hk 2 m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sjCoeff_two_eq_sjOrigCoeff_mul hk j, pow_succ']; ring
  rcases n with _ | m
  · have hk0 : 0 < k := by omega
    have hu_rec := sjU_add_order hk0 ℂ 0
    have hg_rec := (isSolution_fibRecurrence_iff k g).mp (isSolution_sum_fibRoot_pow hk _) 0
    simp only [zero_add] at hu_rec hg_rec
    rw [← Finset.sum_range (fun i ↦ sjU k ℂ i), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hk0] at hu_rec
    rw [← Finset.sum_range (fun i ↦ g i), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hk0] at hg_rec
    have hk_eq : sjU k ℂ k = g k := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hsucc (k - 1)
    have htail : ∑ i ∈ Finset.Ico 1 k, sjU k ℂ i = ∑ i ∈ Finset.Ico 1 k, g i :=
      Finset.sum_congr rfl fun i hi ↦ by
        simpa only [Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1] using hsucc (i - 1)
    change sjU k ℂ 0 = g 0
    linear_combination hk_eq - hu_rec + hg_rec - htail
  · exact hsucc m

/-- Expanded Spickerman–Joyner formula matching `\label{eq:SJ_un}`:
$u_n = \sum_{j = 0}^{k - 1} \frac{(\zeta_j^{k + 1} - \zeta_j^k) \zeta_j^n}{2\zeta_j^k - (k + 1)}$
for every $k \ge 2$ and $n \in \mathbb{N}$. -/
theorem sjU_eq_sum_pow_sub {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    sjU k ℂ n =
      ∑ j : Fin k,
        ((fibRoot k j ^ (k + 1) - fibRoot k j ^ k) * fibRoot k j ^ n) /
          (2 * fibRoot k j ^ k - (k + 1 : ℂ)) := by
  rw [sjU_eq_sum_sjOrigCoeff hk n]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sjOrigCoeff_eq_pow_sub, div_mul_eq_mul_div]

end Proposition61

end Papers.arxiv_2410_07922
