module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin J. Clark, Pietro Paparella,
   "Polynomials that preserve nonnegative monomial matrices", arXiv:2401.01471,
   https://arxiv.org/abs/2401.01471v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01471.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Main Theorems: Polynomials of Nonnegative Monomial Matrices and $\mathscr{P}_n^{\mathrm{mon}}$

This module formalizes Section 4 (and Equation `\eqref{necessary_condition}` of Section 1) of
Benjamin J. Clark and Pietro Paparella, *Polynomials that preserve nonnegative monomial matrices*
(`arXiv:2401.01471v1`):

1. **Polynomial of a fundamental monomial matrix** (Theorem 4.1):
   for $x > 0$ in $\mathbb{R}^n$,
   $$p(K_x) = \sum_{r=0}^{n-1} \frac{p_{(r,n)}(\alpha_x^{1/n})}{\alpha_x^{r/n}} K_x^r,$$
   together with the division-free polynomial-coefficient form valid for all $x \in R^n$
   (including vectors with zero entries).
2. **Polynomial of a nonnegative monomial matrix** (Corollary 4.2,
   Equation `\eqref{eq:monpoly}`): if $A = D_x P \ge 0$ has Frobenius normal form
   $Q^\top A Q = \bigoplus_{i=1}^k K_{y_i}$ with $y = Q^\top x$, then $p(A)$ is obtained by
   applying Theorem 4.1 blockwise to each permuted block $y_i$ (repairing the source typo $x_i$
   for $y_i$ and handling $\alpha_{y_i} = 0$ via the division-free coefficient formula).
3. **Numerical illustration** (Example 4.3): exact evaluation of
   $p(t) = t^{20} + 4t^{15} + 2t^8 + 3t^2 + t + 5$ at $K_{(3,5,2,1)}$, showing that the $A^3$
   coefficient is $4 \cdot 30^3$ (and disproving the printed $30^3$).
4. **Characterization of $\mathscr{P}_n^{\mathrm{mon}}$** (Theorem 4.4):
   $p \in \mathscr{P}_n^{\mathrm{mon}}$ if and only if $p_{(r,k)} \in \mathscr{P}_1$ for all
   $k \in \{1, \ldots, n\}$ and all $r \in \{0, \ldots, k - 1\}$ (equivalently, all
   $r \in \{0, \ldots, n - 1\}$).
5. **Necessary condition for $\mathscr{P}_n$** (Section 1, Equation `\eqref{necessary_condition}`)
   and a non-degenerate intended-domain witness $(t^6 - 1)^2 \in \mathscr{P}_3^{\mathrm{mon}}$.

## Main declarations

* `Papers.arxiv_2401_01471.aeval_fundamentalMonomial_eq_sum_quot`: division-free formula for
  $p(K_x)$ over any commutative ring $R$.
* `Papers.arxiv_2401_01471.aeval_fundamentalMonomial_of_pos`: Theorem 4.1.
* `Papers.arxiv_2401_01471.aeval_monomialMatrix_of_frobenius_normal_form`,
  `Papers.arxiv_2401_01471.aeval_monomialMatrix_of_frobenius_normal_form_of_pos`: Corollary 4.2.
* `Papers.arxiv_2401_01471.cor_monpoly_unpermuted_counterexample`: compiling counterexample
  showing why $y_i = (Q^\top x)_i$ cannot be replaced by unpermuted $x_i$ in `\eqref{eq:monpoly}`.
* `Papers.arxiv_2401_01471.example43Matrix`, `Papers.arxiv_2401_01471.example43Poly`,
  `Papers.arxiv_2401_01471.example_4_3_exact`,
  `Papers.arxiv_2401_01471.example_4_3_printed_disproof`: Example 4.3 and disproof of the
  printed $30^3 A^3$ coefficient.
* `Papers.arxiv_2401_01471.mem_nonnegMonomialPreservingPolys_iff_all_parts`,
  `Papers.arxiv_2401_01471.mem_nonnegMonomialPreservingPolys_iff_range_n`: Theorem 4.4.
* `Papers.arxiv_2401_01471.residueModPart_mem_of_mem_nonnegMatrixPreservingPolys`: Section 1
  Equation `\eqref{necessary_condition}`.
* `Papers.arxiv_2401_01471.nonnegMonomialPreservingPolys_three_witness`: non-degenerate
  intended-domain witness in $\mathscr{P}_3^{\mathrm{mon}}$ with a negative coefficient.

## Source correspondence

* `monomialmatrices.tex` (`arXiv:2401.01471v1`, Section 4,
  lines 217–301, and Section 1, lines 59–62):
  - Theorem 4.1 (`\label{thm:circpoly}`, lines 227–248):
    `aeval_fundamentalMonomial_eq_sum_quot`, `aeval_fundamentalMonomial_of_pos`.
  - Corollary 4.2 (`\label{cor:monpoly}`, lines 251–265):
    `aeval_monomialMatrix_of_frobenius_normal_form`,
    `aeval_monomialMatrix_of_frobenius_normal_form_of_pos`.
  - Example 4.3 (lines 268–289): `example43Matrix`, `example43Poly`, `example_4_3_exact`,
    `example_4_3_printed_disproof`.
  - Theorem 4.4 (`\label{thm:charmon}`, lines 292–301):
    `mem_nonnegMonomialPreservingPolys_iff_all_parts`,
    `mem_nonnegMonomialPreservingPolys_iff_range_n`.
  - Section 1 Equation `\eqref{necessary_condition}` (lines 59–62):
    `residueModPart_mem_of_mem_nonnegMatrixPreservingPolys`.

## Formalization Notes

* **Corollary 4.2 (`\label{cor:monpoly}`, line 258)**: the source writes $x_i$
  instead of the permuted block vectors $y_i$ ($y = Q^\top x$) from `\eqref{fnfmm}` and divides by
  $\alpha_{x_i}^{r/n_i}$ under $A = D_x P \ge 0$ even when $\alpha_{y_i} = 0$. Formalized using
  $y_i$ with both the division-free formula valid for all $y_i \ge 0$ and the fractional-power
  formula for $x > 0$, accompanied by `cor_monpoly_unpermuted_counterexample`.
* **Example 4.3 (line 287)**: for $p(t) = t^{20} + 4t^{15} + 2t^8 + 3t^2 + t + 5$, the $r = 3$
  coefficient is $p_{(3,4)}(30^{1/4}) / 30^{3/4} = 4 \cdot 30^3$, whereas line 287 omits the
  factor $4$ and prints $30^3 A^3$. Formalized in `example_4_3_exact` and disproved in
  `example_4_3_printed_disproof`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2401_01471

section FundamentalMonomialPolynomial

/-- Division-free closed-form evaluation of `p : R[X]` at `K_x = fundamentalMonomial R x` over any
commutative ring `R` and `0 < n`:
$$p(K_x) = \sum_{r=0}^{n-1}
  \left(\sum_{k \in \mathcal{I}_{(m, n, r)}} a_k \alpha_x^{\lfloor k/n \rfloor}\right) K_x^r.$$ -/
theorem aeval_fundamentalMonomial_eq_sum_quot {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (x : Fin n → R) (p : R[X]) :
    Polynomial.aeval (fundamentalMonomial R x) p =
      ∑ r ∈ Finset.range n,
        (∑ k ∈ residueIndexSet p.natDegree n r, p.coeff k * diagonalProd x ^ (k / n)) •
          (fundamentalMonomial R x) ^ r := by
  rw [Polynomial.aeval_eq_sum_range]
  have hmaps : ∀ k ∈ Finset.range (p.natDegree + 1), k % n ∈ Finset.range n := fun k _ ↦
    Finset.mem_range.mpr (Nat.mod_lt k hn)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mod : k % n = r := (Finset.mem_filter.mp hk).2
  rw [fundamentalMonomial_pow_eq_diagonalProd_pow_smul x k, hk_mod, smul_smul]

private lemma residueModPart_eval_rpow_div {n r : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) (p : ℝ[X]) :
    (residueModPart p n r).eval (α ^ ((1 : ℝ) / n)) / α ^ ((r : ℝ) / n) =
      ∑ k ∈ residueIndexSet p.natDegree n r, p.coeff k * α ^ (k / n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr_denom_ne : α ^ ((r : ℝ) / n) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  rw [residueModPart_def, Polynomial.eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mod : k % n = r := (mem_residueIndexSet_iff.mp hk).2
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : (α ^ ((1 : ℝ) / n)) ^ k = α ^ (k / n) * α ^ ((r : ℝ) / n) := by
    have hk_eq : k = n * (k / n) + r := by
      have := Nat.div_add_mod k n
      omega
    conv_lhs => rw [hk_eq, pow_add, pow_mul]
    have hbase : (α ^ ((1 : ℝ) / n)) ^ n = α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le, one_div_mul_cancel hn_ne, Real.rpow_one]
    have hrem : (α ^ ((1 : ℝ) / n)) ^ r = α ^ ((r : ℝ) / n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le, one_div_mul_eq_div]
    rw [hbase, hrem]
  rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ hr_denom_ne]

/-- **Theorem 4.1**: if $x > 0$ in $\mathbb{R}^n$ ($n \ge 1$) and $K_x$
is defined as in `\eqref{fundamental_monomial}`, then
$$p(K_x) = \sum_{r=0}^{n-1} \frac{p_{(r, n)}(\alpha_x^{1/n})}{\alpha_x^{r/n}} K_x^r.$$ -/
theorem aeval_fundamentalMonomial_of_pos {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (p : ℝ[X]) :
    Polynomial.aeval (fundamentalMonomial ℝ x) p =
      ∑ r ∈ Finset.range n,
        ((residueModPart p n r).eval (diagonalProd x ^ ((1 : ℝ) / n)) /
          diagonalProd x ^ ((r : ℝ) / n)) • (fundamentalMonomial ℝ x) ^ r := by
  rw [aeval_fundamentalMonomial_eq_sum_quot hn x p]
  have hα : 0 < diagonalProd x := diagonalProd_pos_of_pos hx
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [residueModPart_eval_rpow_div hn hα p]

end FundamentalMonomialPolynomial

section MonomialMatrixCorollaryAndExample

private lemma aeval_permMatrix_conj {n : ℕ} {R : Type*} [CommRing R]
    (γ : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    let Q := γ.permMatrix R
    Polynomial.aeval (Q * B * Qᵀ) p = Q * Polynomial.aeval B p * Qᵀ := by
  dsimp only
  let Q := γ.permMatrix R
  have hQQ : Q * Qᵀ = 1 := by
    simp only [Q, ← permMatrix_inv_eq_transpose, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hpow : ∀ m : ℕ, (Q * B * Qᵀ) ^ m = Q * B ^ m * Qᵀ := by
    intro m
    induction m with
    | zero => simp [hQQ]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      calc (Q * B ^ m * Qᵀ) * (Q * B * Qᵀ)
          = Q * B ^ m * ((Qᵀ * Q) * B) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (B ^ m * B) * Qᵀ := by
            have hQQ' : Qᵀ * Q = 1 := by
              simp only [Q, ← permMatrix_inv_eq_transpose, ← Matrix.permMatrix_mul,
                mul_inv_cancel, Matrix.permMatrix_one]
            rw [hQQ', one_mul]
            simp only [Matrix.mul_assoc]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hpow m, Algebra.smul_def, Algebra.smul_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Algebra.commutes]
  simp only [Matrix.mul_assoc, Q]

/-- **Corollary 4.2 (`\label{cor:monpoly}`, Equation `\eqref{eq:monpoly}`, division-free form)**:
for any nonnegative monomial matrix $A = D_x P_\sigma \ge 0$ ($n \ge 1$) with Frobenius normal
form $Q^\top A Q = \bigoplus_{i=1}^k K_{y_i}$ ($y = Q^\top x$),
$$p(A) = Q \left(\bigoplus_{i=1}^k \sum_{r=0}^{n_i - 1}
  \left(\sum_{k \in \mathcal{I}_{(m, n_i, r)}} a_k \alpha_{y_i}^{\lfloor k / n_i \rfloor}\right)
  K_{y_i}^r\right) Q^\top.$$ -/
theorem aeval_monomialMatrix_of_frobenius_normal_form {n : ℕ} {k : ℕ}
    {blockSizes : Fin k → ℕ} (hblocks_pos : ∀ i, 1 ≤ blockSizes i)
    (hsum : ∑ i : Fin k, blockSizes i = n) (γ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hfnf :
      let Q := γ.permMatrix ℝ
      let y := Qᵀ *ᵥ x
      Qᵀ * A * Q =
        blockDirectSum hsum (fun i ↦ fundamentalMonomial ℝ (blockPartitionSlice hsum y i)))
    (p : ℝ[X]) :
    let Q := γ.permMatrix ℝ
    let y := Qᵀ *ᵥ x
    Polynomial.aeval A p =
      Q *
        (blockDirectSum hsum fun i ↦
          ∑ r ∈ Finset.range (blockSizes i),
            (∑ m ∈ residueIndexSet p.natDegree (blockSizes i) r,
              p.coeff m * diagonalProd (blockPartitionSlice hsum y i) ^ (m / blockSizes i)) •
              (fundamentalMonomial ℝ (blockPartitionSlice hsum y i)) ^ r) *
        Qᵀ := by
  dsimp only at hfnf ⊢
  let Q := γ.permMatrix ℝ
  let y := Qᵀ *ᵥ x
  have hQQ : Q * Qᵀ = 1 := by
    simp only [Q, ← permMatrix_inv_eq_transpose, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hA_eq : A = Q * (Qᵀ * A * Q) * Qᵀ := by
    calc A = 1 * A * 1 := by simp
      _ = (Q * Qᵀ) * A * (Q * Qᵀ) := by rw [hQQ]
      _ = Q * (Qᵀ * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
  rw [hA_eq, hfnf, aeval_permMatrix_conj, aeval_blockDirectSum]
  congr 3
  funext i
  exact aeval_fundamentalMonomial_eq_sum_quot (Nat.pos_of_ne_zero (by have := hblocks_pos i; omega))
    (blockPartitionSlice hsum y i) p

/-- **Corollary 4.2 (`\label{cor:monpoly}`, Equation `\eqref{eq:monpoly}`, positive-entries form)**:
when $x > 0$ (so each permuted block $y_i > 0$ has $\alpha_{y_i} > 0$),
$$p(A) = Q \left(\bigoplus_{i=1}^k \sum_{r=0}^{n_i - 1}
  \frac{p_{(r, n_i)}(\alpha_{y_i}^{1/n_i})}{\alpha_{y_i}^{r/n_i}} K_{y_i}^r\right) Q^\top.$$ -/
theorem aeval_monomialMatrix_of_frobenius_normal_form_of_pos {n : ℕ} {k : ℕ}
    {blockSizes : Fin k → ℕ} (hblocks_pos : ∀ i, 1 ≤ blockSizes i)
    (hsum : ∑ i : Fin k, blockSizes i = n) (γ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hx : ∀ j, 0 < x j)
    (hfnf :
      let Q := γ.permMatrix ℝ
      let y := Qᵀ *ᵥ x
      Qᵀ * A * Q =
        blockDirectSum hsum (fun i ↦ fundamentalMonomial ℝ (blockPartitionSlice hsum y i)))
    (p : ℝ[X]) :
    let Q := γ.permMatrix ℝ
    let y := Qᵀ *ᵥ x
    Polynomial.aeval A p =
      Q *
        (blockDirectSum hsum fun i ↦
          ∑ r ∈ Finset.range (blockSizes i),
            ((residueModPart p (blockSizes i) r).eval
                (diagonalProd (blockPartitionSlice hsum y i) ^ ((1 : ℝ) / blockSizes i)) /
              diagonalProd (blockPartitionSlice hsum y i) ^ ((r : ℝ) / blockSizes i)) •
              (fundamentalMonomial ℝ (blockPartitionSlice hsum y i)) ^ r) *
        Qᵀ := by
  rw [aeval_monomialMatrix_of_frobenius_normal_form hblocks_pos hsum γ A x hfnf p]
  dsimp only
  congr 3
  funext i
  have hy_pos : ∀ j : Fin (blockSizes i),
      0 < blockPartitionSlice hsum ((γ.permMatrix ℝ)ᵀ *ᵥ x) i j := fun j ↦ by
    rw [blockPartitionSlice_apply, ← permMatrix_inv_eq_transpose, permMatrix_mulVec_eq_permAct,
      permAct_apply]
    exact hx _
  have hα : 0 < diagonalProd (blockPartitionSlice hsum ((γ.permMatrix ℝ)ᵀ *ᵥ x) i) :=
    diagonalProd_pos_of_pos hy_pos
  have hni : 0 < blockSizes i := Nat.pos_of_ne_zero (by have := hblocks_pos i; omega)
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [residueModPart_eval_rpow_div hni hα p]

/-- **Counterexample to unpermuted $x_i$ in Equation `\eqref{eq:monpoly}`
(`README.md#formalization-notes` Item 1)**:
for $x = (1, 2, 1) > 0$, $\sigma = (0\;1)$, $A = D_x P_\sigma$, $p(t) = t$, and permutation $\gamma$
putting the fixed index $2$ first ($n_0 = 1, n_1 = 2$, so $y = Q^\top x = (1, 1, 2)$), replacing
$y_i$ by the unpermuted partition slices $x_i$ yields a matrix whose `(0, 1)` entry is `2` instead
of `A 0 1 = 1`. -/
theorem cor_monpoly_unpermuted_counterexample :
    let x : Fin 3 → ℝ := ![1, 2, 1]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal x * σ.permMatrix ℝ
    let γ : Equiv.Perm (Fin 3) := finRotate 3
    let Q : Matrix (Fin 3) (Fin 3) ℝ := γ.permMatrix ℝ
    let blockSizes : Fin 2 → ℕ := ![1, 2]
    have hsum : ∑ i : Fin 2, blockSizes i = 3 := by decide
    let y : Fin 3 → ℝ := Qᵀ *ᵥ x
    (Qᵀ * A * Q =
      blockDirectSum hsum (fun i ↦ fundamentalMonomial ℝ (blockPartitionSlice hsum y i))) ∧
    (Polynomial.aeval A (Polynomial.X : ℝ[X]) ≠
      Q * (blockDirectSum hsum (fun i ↦ fundamentalMonomial ℝ (blockPartitionSlice hsum x i))) *
        Qᵀ) := by
  intro x σ A γ Q blockSizes hsum y
  have he00 : blockPartitionEquiv hsum ⟨0, ⟨0, by decide⟩⟩ = 0 := by decide
  have he10 : blockPartitionEquiv hsum ⟨1, ⟨0, by decide⟩⟩ = 1 := by decide
  have he11 : blockPartitionEquiv hsum ⟨1, ⟨1, by decide⟩⟩ = 2 := by decide
  have hγ_inv0 : γ⁻¹ 0 = 2 := by decide
  have hγ_inv1 : γ⁻¹ 1 = 0 := by decide
  have hγ_inv2 : γ⁻¹ 2 = 1 := by decide
  have hy_eq : y = ![1, 1, 2] := by
    ext i
    dsimp only [y, Q]
    rw [← permMatrix_inv_eq_transpose, permMatrix_mulVec_eq_permAct, permAct_apply]
    fin_cases i <;> dsimp only
    · exact congrArg x hγ_inv0
    · exact congrArg x hγ_inv1
    · exact congrArg x hγ_inv2
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hγ0 : γ 0 = 1 := by decide
  have hγ1 : γ 1 = 2 := by decide
  have hγ2 : γ 2 = 0 := by decide
  have hA_apply : ∀ a b : Fin 3, A a b = if σ a = b then x a else 0 := fun a b ↦ by
    simp [A, Matrix.diagonal_mul]
  have hQ_apply : ∀ a b : Fin 3, Q a b = if γ a = b then 1 else 0 := fun a b ↦ by
    simp [Q]
  have hQt_apply : ∀ a b : Fin 3, Qᵀ a b = if γ b = a then 1 else 0 := fun a b ↦ by
    simp [Q]
  have hblock_apply : ∀ (v : Fin 3 → ℝ) (a b : Fin 3),
      blockDirectSum hsum (fun i ↦ fundamentalMonomial ℝ (blockPartitionSlice hsum v i)) a b =
        match a, b with
        | 0, 0 => v 0
        | 1, 2 => v 1
        | 2, 1 => v 2
        | _, _ => 0 := by
    have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    intro v a b
    fin_cases a <;> fin_cases b <;> simp only [h0, h1, h2]
    · rw [← he00, blockDirectSum_apply_equiv]
      simp only [↓reduceDIte, fundamentalMonomial_apply, blockPartitionSlice_apply, he00,
        ite_eq_left_iff]
      intro h; exact absurd rfl h
    · rw [← he00, ← he10, blockDirectSum_apply_equiv]; simp
    · rw [← he00, ← he11, blockDirectSum_apply_equiv]; simp
    · rw [← he10, ← he00, blockDirectSum_apply_equiv]; simp
    · rw [← he10, blockDirectSum_apply_equiv]
      simp only [↓reduceDIte, fundamentalMonomial_apply, ite_eq_right_iff]
      intro h; cases h
    · rw [← he10, ← he11, blockDirectSum_apply_equiv]
      simp only [↓reduceDIte, fundamentalMonomial_apply, blockPartitionSlice_apply, he10,
        ite_eq_left_iff]
      intro h; exact absurd rfl h
    · rw [← he11, ← he00, blockDirectSum_apply_equiv]; simp
    · rw [← he11, ← he10, blockDirectSum_apply_equiv]
      simp only [↓reduceDIte, fundamentalMonomial_apply, blockPartitionSlice_apply, he11,
        ite_eq_left_iff]
      intro h; exact absurd rfl h
    · rw [← he11, blockDirectSum_apply_equiv]
      simp only [↓reduceDIte, fundamentalMonomial_apply, ite_eq_right_iff]
      intro h; cases h
  constructor
  · ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hA_apply, hQ_apply, hQt_apply, hblock_apply,
      hy_eq]
    fin_cases a <;> fin_cases b <;>
      simp [x, hσ0, hσ1, hσ2, hγ0, hγ1, hγ2]
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) heq
    rw [Polynomial.aeval_X, hA_apply, Matrix.mul_apply, Fin.sum_univ_three] at h01
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hQ_apply, hQt_apply, hblock_apply] at h01
    simp [x, hσ0, hγ0, hγ1] at h01

/-- The `4 × 4` fundamental monomial matrix $A = K_{(3, 5, 2, 1)}$ of Example 4.3. -/
def example43Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  fundamentalMonomial ℝ ![3, 5, 2, 1]

/-- The polynomial $p(t) = t^{20} + 4t^{15} + 2t^8 + 3t^2 + t + 5$ of Example 4.3. -/
noncomputable def example43Poly : ℝ[X] :=
  Polynomial.X ^ 20 + Polynomial.C 4 * Polynomial.X ^ 15 + Polynomial.C 2 * Polynomial.X ^ 8 +
    Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 5

private lemma example43Matrix_pow_four :
    example43Matrix ^ 4 = (30 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have h := fundamentalMonomial_pow (![3, 5, 2, 1] : Fin 4 → ℝ) 4
  have hprod : diagonalProd (![3, 5, 2, 1] : Fin 4 → ℝ) = 30 := by
    simp [diagonalProd_def, Fin.prod_univ_four]
    norm_num
  rw [example43Matrix, h, hprod]
  simp

/-- **Example 4.3 (exact formula)**: for $A = K_{(3, 5, 2, 1)}$ and
$p(t) = t^{20} + 4t^{15} + 2t^8 + 3t^2 + t + 5$,
$$p(A) = (30^5 + 2 \cdot 30^2 + 5) I_4 + A + 3 A^2 + 4 \cdot 30^3 A^3.$$ -/
theorem example_4_3_exact :
    Polynomial.aeval example43Matrix example43Poly =
      ((30 : ℝ) ^ 5 + 2 * 30 ^ 2 + 5) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        example43Matrix + (3 : ℝ) • example43Matrix ^ 2 +
        (4 * (30 : ℝ) ^ 3) • example43Matrix ^ 3 := by
  have h4 := example43Matrix_pow_four
  have h8 : example43Matrix ^ 8 = (30 : ℝ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4, smul_pow, one_pow]
  have h20 : example43Matrix ^ 20 = (30 : ℝ) ^ 5 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [show (20 : ℕ) = 4 * 5 by decide, pow_mul, h4, smul_pow, one_pow]
  have h15 : example43Matrix ^ 15 = (30 : ℝ) ^ 3 • example43Matrix ^ 3 := by
    rw [show (15 : ℕ) = 4 * 3 + 3 by decide, pow_add, pow_mul, h4, smul_pow, one_pow,
      smul_mul_assoc, one_mul]
  simp only [example43Poly, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, h20, h15, h8]
  ext i j
  simp
  ring

/-- **Disproof of printed coefficient in Example 4.3 (`README.md#formalization-notes` Item 2)**:
line 287 prints
$30^3 A^3$ instead of $4 \cdot 30^3 A^3$, which disagrees with $p(A)$ at entry `(0, 3)`
($3240000 \ne 810000$). -/
theorem example_4_3_printed_disproof :
    Polynomial.aeval example43Matrix example43Poly ≠
      ((30 : ℝ) ^ 5 + 2 * 30 ^ 2 + 5) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        example43Matrix + (3 : ℝ) • example43Matrix ^ 2 +
        ((30 : ℝ) ^ 3) • example43Matrix ^ 3 := by
  rw [example_4_3_exact]
  intro heq
  have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 3) heq
  have hr2 : (finRotate 4 ^ 2) 0 = 2 := by decide
  have hA03 : (example43Matrix ^ 3) 0 3 = 30 := by
    have h := fundamentalMonomial_pow_of_lt (![3, 5, 2, 1] : Fin 4 → ℝ) (show 3 < 4 by decide)
    rw [example43Matrix, h, prefixDiagProd_def, Matrix.diagonal_mul, cyclicPermMatrix_pow_apply]
    simp [Finset.prod_range_succ, Fin.ext_iff, finRotate_pow_apply_eq_add, hr2]
    norm_num
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, mul_zero, hA03] at h03
  have hA_03 : example43Matrix 0 3 = 0 := by simp [example43Matrix, fundamentalMonomial_apply]
  have hA2_03 : (example43Matrix ^ 2) 0 3 = 0 := by
    have h := fundamentalMonomial_pow_of_lt (![3, 5, 2, 1] : Fin 4 → ℝ) (show 2 < 4 by decide)
    rw [example43Matrix, h, prefixDiagProd_def, Matrix.diagonal_mul, cyclicPermMatrix_pow_apply]
    simp [Fin.ext_iff, finRotate_pow_apply_eq_add]
  rw [hA_03, hA2_03] at h03
  norm_num at h03

end MonomialMatrixCorollaryAndExample

section CharacterizationOfMonomialPreservers

private lemma aeval_zero_matrix {n : ℕ} {R : Type*} [CommRing R] (p : R[X]) :
    Polynomial.aeval (0 : Matrix (Fin n) (Fin n) R) p =
      p.coeff 0 • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [Polynomial.aeval_eq_sum_range]
  rcases Nat.eq_zero_or_pos (p.natDegree + 1) with h0 | hpos
  · omega
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hpos) hmem

private lemma fundamentalMonomial_pow_zero_apply {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    {s r : ℕ} (hs : s < m) (hr : r < m) :
    ((fundamentalMonomial ℝ x) ^ s) ⟨0, hm⟩ ⟨r, hr⟩ =
      if s = r then ∏ u ∈ Finset.range r, x ((finRotate m ^ u) ⟨0, hm⟩) else 0 := by
  rw [fundamentalMonomial_pow_of_lt x hs, prefixDiagProd_def, Matrix.diagonal_mul,
    cyclicPermMatrix_pow_apply]
  simp only [Fin.ext_iff, finRotate_pow_apply_eq_add, zero_add, Nat.mod_eq_of_lt hs]
  split_ifs with hsr
  · subst hsr
    simp
  · simp

private lemma residueModPart_mem_of_nonneg_aeval_fundamentalMonomial {m : ℕ} (hm : 0 < m)
    {p : ℝ[X]}
    (hp : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) →
      ∀ a b, 0 ≤ Polynomial.aeval (fundamentalMonomial ℝ x) p a b)
    {r : ℕ} (hr : r < m) :
    residueModPart p m r ∈ nonnegMatrixPreservingPolys 1 := by
  rw [mem_nonnegMatrixPreservingPolys_one_iff]
  have hzero : 0 ≤ (residueModPart p m r).eval 0 := by
    have h0mat : fundamentalMonomial ℝ (fun _ : Fin m ↦ (0 : ℝ)) = 0 := by
      ext a b
      simp
    have h0entry := hp (fun _ ↦ 0) (fun _ ↦ le_rfl) ⟨0, hm⟩ ⟨0, hm⟩
    rw [h0mat, aeval_zero_matrix, Matrix.smul_apply, Matrix.one_apply, ite_eq_left rfl,
      smul_eq_mul, mul_one] at h0entry
    rw [Polynomial.eval_eq_sum_range, Finset.sum_eq_single 0]
    · simp only [pow_zero, mul_one, coeff_residueModPart]
      split_ifs
      · exact h0entry
      · exact le_rfl
    · intro k _ hk
      simp [zero_pow hk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hmem
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hzero
  · set u : ℝ := t ^ (m : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos ht_pos _
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hu_rpow : u ^ ((1 : ℝ) / m) = t := by
      rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hm_ne, Real.rpow_one]
    let c : ℝ := u ^ ((1 : ℝ) / m)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hu_pos _
    let x : Fin m → ℝ := fun _ ↦ c
    have hx_pos : ∀ i, 0 < x i := fun _ ↦ hc_pos
    have hα : diagonalProd x = u := by
      rw [diagonalProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]
    have hentry := hp x (fun i ↦ (hx_pos i).le) ⟨0, hm⟩ ⟨r, hr⟩
    rw [aeval_fundamentalMonomial_of_pos hm hx_pos p, Matrix.sum_apply] at hentry
    have hsum_single :
        (∑ s ∈ Finset.range m,
            (((residueModPart p m s).eval (diagonalProd x ^ ((1 : ℝ) / m)) /
                diagonalProd x ^ ((s : ℝ) / m)) • (fundamentalMonomial ℝ x) ^ s) ⟨0, hm⟩ ⟨r, hr⟩) =
          ((residueModPart p m r).eval t / u ^ ((r : ℝ) / m)) * c ^ r := by
      rw [Finset.sum_eq_single r]
      · simp only [Matrix.smul_apply, smul_eq_mul, hα, hu_rpow]
        rw [fundamentalMonomial_pow_zero_apply hm x hr hr, ite_eq_left rfl]
        simp [x]
      · intro s hs hsr
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [fundamentalMonomial_pow_zero_apply hm x (Finset.mem_range.mp hs) hr,
          ite_eq_right hsr, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hr) hmem
    rw [hsum_single] at hentry
    have hfac_pos : 0 < (u ^ ((r : ℝ) / m))⁻¹ * c ^ r :=
      mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hu_pos _)) (pow_pos hc_pos r)
    have hrew : ((residueModPart p m r).eval t / u ^ ((r : ℝ) / m)) * c ^ r =
        (residueModPart p m r).eval t * ((u ^ ((r : ℝ) / m))⁻¹ * c ^ r) := by
      rw [div_eq_mul_inv, mul_assoc]
    rw [hrew] at hentry
    exact nonneg_of_mul_nonneg_left hentry hfac_pos

private lemma coeff_nonneg_of_residueModPart_mem {m r : ℕ} (hr : r < m) {p : ℝ[X]}
    (hp : residueModPart p m r ∈ nonnegMatrixPreservingPolys 1) :
    0 ≤ p.coeff r := by
  have heval := mem_nonnegMatrixPreservingPolys_one_iff.mp hp
  by_cases hr_le : r ≤ p.natDegree
  · let q : ℝ[X] := ∑ k ∈ residueIndexSet p.natDegree m r,
      Polynomial.C (p.coeff k) * Polynomial.X ^ (k - r)
    have hfactor : ∀ t : ℝ, (residueModPart p m r).eval t = t ^ r * q.eval t := by
      intro t
      rw [residueModPart_def, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mod : k % m = r := (mem_residueIndexSet_iff.mp hk).2
      have hrk : r ≤ k := hk_mod ▸ Nat.mod_le k m
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le hrk]
    have hq_pos : ∀ t : ℝ, 0 < t → 0 ≤ q.eval t := fun t ht ↦ by
      have h1 := heval t ht.le
      rw [hfactor t] at h1
      exact nonneg_of_mul_nonneg_right h1 (pow_pos ht r)
    have hq_zero : 0 ≤ q.eval 0 := by
      have htend : Filter.Tendsto (fun n : ℕ ↦ q.eval (1 / ((n : ℝ) + 1))) Filter.atTop
          (nhds (q.eval 0)) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact q.continuous.continuousAt.tendsto.comp h0
      exact ge_of_tendsto' htend fun n ↦ hq_pos _ (by positivity)
    have hq0_eq : q.eval 0 = p.coeff r := by
      rw [Polynomial.eval_finsetSum]
      have hr_mem : r ∈ residueIndexSet p.natDegree m r :=
        mem_residueIndexSet_iff.mpr ⟨hr_le, Nat.mod_eq_of_lt hr⟩
      rw [Finset.sum_eq_single r]
      · simp
      · intro k hk hkr
        have hk_mod : k % m = r := (mem_residueIndexSet_iff.mp hk).2
        have hrk : r ≤ k := hk_mod ▸ Nat.mod_le k m
        have hsub_ne : k - r ≠ 0 := by omega
        simp [zero_pow hsub_ne]
      · intro hmem
        exact absurd hr_mem hmem
    rwa [hq0_eq] at hq_zero
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hr_le)).ge

private lemma aeval_fundamentalMonomial_nonneg_of_residueModPart {m : ℕ} (hm : 0 < m)
    {p : ℝ[X]} (hp : ∀ r ∈ Finset.range m, residueModPart p m r ∈ nonnegMatrixPreservingPolys 1)
    {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∀ a b, 0 ≤ Polynomial.aeval (fundamentalMonomial ℝ x) p a b := by
  rw [aeval_fundamentalMonomial_eq_sum_quot hm x p]
  have hK_nonneg : ∀ a b, 0 ≤ fundamentalMonomial ℝ x a b :=
    (fundamentalMonomial_isNonnegMonomialMatrix hx).nonneg
  have hα_nonneg : 0 ≤ diagonalProd x := diagonalProd_nonneg_of_nonneg hx
  intro a b
  rw [Matrix.sum_apply]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  have hr_lt : r < m := Finset.mem_range.mp hr
  rw [Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg ?_ (Matrix.pow_apply_nonneg hK_nonneg r a b)
  rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
  · rw [← hα0]
    have hsum0 :
        (∑ k ∈ residueIndexSet p.natDegree m r, p.coeff k * (0 : ℝ) ^ (k / m)) =
          if r ≤ p.natDegree then p.coeff r else 0 := by
      by_cases hr_le : r ≤ p.natDegree
      · rw [ite_eq_left hr_le]
        have hr_mem : r ∈ residueIndexSet p.natDegree m r :=
          mem_residueIndexSet_iff.mpr ⟨hr_le, Nat.mod_eq_of_lt hr_lt⟩
        rw [Finset.sum_eq_single r]
        · simp [Nat.div_eq_of_lt hr_lt]
        · intro k hk hkr
          have hk_mod : k % m = r := (mem_residueIndexSet_iff.mp hk).2
          have hdiv_ne : k / m ≠ 0 := by
            intro h0
            have hdm := Nat.div_add_mod k m
            rw [h0, mul_zero, zero_add, hk_mod] at hdm
            exact hkr hdm.symm
          simp [zero_pow hdiv_ne]
        · intro hmem
          exact absurd hr_mem hmem
      · rw [ite_eq_right hr_le]
        exact Finset.sum_eq_zero fun k hk ↦ by
          have hk_le : k ≤ p.natDegree := (mem_residueIndexSet_iff.mp hk).1
          have hk_mod : k % m = r := (mem_residueIndexSet_iff.mp hk).2
          have hdiv_ne : k / m ≠ 0 := by
            intro h0
            have hdm := Nat.div_add_mod k m
            rw [h0, mul_zero, zero_add, hk_mod] at hdm
            omega
          simp [zero_pow hdiv_ne]
    rw [hsum0]
    split_ifs
    · exact coeff_nonneg_of_residueModPart_mem hr_lt (hp r hr)
    · exact le_rfl
  · rw [← residueModPart_eval_rpow_div hm hα_pos p]
    refine div_nonneg ?_ (Real.rpow_nonneg hα_nonneg _)
    exact mem_nonnegMatrixPreservingPolys_one_iff.mp (hp r hr) _ (Real.rpow_nonneg hα_nonneg _)

private def padFundamentalMonomial {m : ℕ} (n : ℕ) (x : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    if ha : a.val < m then
      if hb : b.val < m then fundamentalMonomial ℝ x ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else 0

private lemma padFundamentalMonomial_isNonnegMonomialMatrix {m n : ℕ} (hmn : m ≤ n)
    {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    IsNonnegMonomialMatrix (padFundamentalMonomial n x) := by
  let x' : Fin n → ℝ := fun a ↦ if ha : a.val < m then x ⟨a.val, ha⟩ else 0
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun a ↦
        if ha : a.val < m then Fin.castLE hmn (finRotate m ⟨a.val, ha⟩) else a
      invFun := fun a ↦
        if ha : a.val < m then Fin.castLE hmn ((finRotate m).symm ⟨a.val, ha⟩) else a
      left_inv := fun a ↦ by
        dsimp only
        split_ifs with ha hlt
        · exact congrArg (Fin.castLE hmn) ((finRotate m).symm_apply_apply ⟨a.val, ha⟩)
        · exact absurd (finRotate m ⟨a.val, ha⟩).isLt hlt
        · rfl
      right_inv := fun a ↦ by
        dsimp only
        split_ifs with ha hlt
        · exact congrArg (Fin.castLE hmn) ((finRotate m).apply_symm_apply ⟨a.val, ha⟩)
        · exact absurd ((finRotate m).symm ⟨a.val, ha⟩).isLt hlt
        · rfl }
  refine ⟨x', σ, fun a ↦ by
    dsimp only [x']; split_ifs with ha
    · exact hx _
    · exact le_rfl, ?_⟩
  ext a b
  rw [padFundamentalMonomial, Matrix.of_apply, Matrix.diagonal_mul, permMatrix_apply_eq]
  by_cases ha : a.val < m
  · have hσa : σ a = Fin.castLE hmn (finRotate m ⟨a.val, ha⟩) := by simp [σ, ha]
    have hx'a : x' a = x ⟨a.val, ha⟩ := by simp [x', ha]
    rw [hσa, hx'a, dite_eq_left ha]
    by_cases hb : b.val < m
    · rw [dite_eq_left hb, fundamentalMonomial_apply, mul_ite, mul_one, mul_zero]
      by_cases hrot : finRotate m ⟨a.val, ha⟩ = ⟨b.val, hb⟩
      · have hcast : Fin.castLE hmn (finRotate m ⟨a.val, ha⟩) = b :=
          congrArg (Fin.castLE hmn) hrot
        rw [ite_eq_left hrot, ite_eq_left hcast]
      · have hcast : Fin.castLE hmn (finRotate m ⟨a.val, ha⟩) ≠ b := fun h ↦
          hrot (Fin.ext (congrArg (fun z : Fin n ↦ z.val) h))
        rw [ite_eq_right hrot, ite_eq_right hcast]
    · rw [dite_eq_right hb]
      have hne : Fin.castLE hmn (finRotate m ⟨a.val, ha⟩) ≠ b := by
        intro heq
        have hlt := (finRotate m ⟨a.val, ha⟩).isLt
        have hval := congrArg (fun z : Fin n ↦ z.val) heq
        rw [Fin.val_castLE] at hval
        omega
      rw [ite_eq_right hne, mul_zero]
  · have hσa : σ a = a := by simp [σ, ha]
    have hx'a : x' a = 0 := by simp [x', ha]
    rw [hσa, hx'a, dite_eq_right ha, zero_mul]

private lemma padFundamentalMonomial_pow_block {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ)
    (s : ℕ) (i j : Fin m) :
    (padFundamentalMonomial n x ^ s) (Fin.castLE hmn i) (Fin.castLE hmn j) =
      ((fundamentalMonomial ℝ x) ^ s) i j := by
  induction s generalizing i j with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ s ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hsum_eq :
        (∑ l : Fin n,
            (padFundamentalMonomial n x ^ s) (Fin.castLE hmn i) l *
              padFundamentalMonomial n x l (Fin.castLE hmn j)) =
          ∑ l : Fin m,
            (padFundamentalMonomial n x ^ s) (Fin.castLE hmn i) (Fin.castLE hmn l) *
              padFundamentalMonomial n x (Fin.castLE hmn l) (Fin.castLE hmn j) := by
      have himg :
          (∑ l ∈ (Finset.univ : Finset (Fin m)).image (Fin.castLE hmn),
              (padFundamentalMonomial n x ^ s) (Fin.castLE hmn i) l *
                padFundamentalMonomial n x l (Fin.castLE hmn j)) =
            ∑ l : Fin m,
              (padFundamentalMonomial n x ^ s) (Fin.castLE hmn i) (Fin.castLE hmn l) *
                padFundamentalMonomial n x (Fin.castLE hmn l) (Fin.castLE hmn j) :=
        Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hmn hab)
      rw [← himg]
      refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
      have hnot_lt : ¬ l.val < m := fun hlt ↦
        hl (Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [padFundamentalMonomial, hnot_lt]
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ih i l]
    simp [padFundamentalMonomial, l.isLt, j.isLt]

/-- **Theorem 4.4 (`\label{thm:charmon}`, canonical residue range $0 \le r < k$)**:
$p \in \mathscr{P}_n^{\mathrm{mon}}$ if and only if $p_{(r, k)} \in \mathscr{P}_1$ for all
$k \in \{1, \ldots, n\}$ and all $r \in \{0, \ldots, k - 1\}$. -/
theorem mem_nonnegMonomialPreservingPolys_iff_all_parts {n : ℕ} {p : ℝ[X]} :
    p ∈ nonnegMonomialPreservingPolys n ↔
      ∀ k ∈ Finset.Icc 1 n, ∀ r ∈ Finset.range k,
        residueModPart p k r ∈ nonnegMatrixPreservingPolys 1 := by
  constructor
  · intro hp k hk r hr
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hk_pos : 0 < k := by omega
    refine residueModPart_mem_of_nonneg_aeval_fundamentalMonomial hk_pos (fun x hx i j ↦ ?_)
      (Finset.mem_range.mp hr)
    have hpad := hp (padFundamentalMonomial n x)
      (padFundamentalMonomial_isNonnegMonomialMatrix hkn hx)
      (Fin.castLE hkn i) (Fin.castLE hkn j)
    have heq : Polynomial.aeval (padFundamentalMonomial n x) p
          (Fin.castLE hkn i) (Fin.castLE hkn j) =
        Polynomial.aeval (fundamentalMonomial ℝ x) p i j := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_apply,
        Matrix.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        padFundamentalMonomial_pow_block]
    rwa [heq] at hpad
  · intro hparts A hA
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro i
      exact Fin.elim0 i
    · rcases hA with ⟨x, σ, hx, rfl⟩
      obtain ⟨k, _, blockSizes, hblocks_pos, hsum, γ, hfnf⟩ :=
        exists_monomialMatrix_frobenius_normal_form hn x σ
      dsimp only at hfnf
      let Q := γ.permMatrix ℝ
      let y := Qᵀ *ᵥ x
      have hy_nonneg : ∀ a, 0 ≤ y a := fun a ↦ by
        dsimp only [y, Q]
        rw [← permMatrix_inv_eq_transpose, permMatrix_mulVec_eq_permAct, permAct_apply]
        exact hx _
      have hQ_nonneg : ∀ a b, 0 ≤ Q a b := fun a b ↦ by
        simp only [Q, permMatrix_apply_eq]
        split_ifs <;> norm_num
      have hQt_nonneg : ∀ a b, 0 ≤ Qᵀ a b := fun a b ↦ hQ_nonneg b a
      have hblocks_nonneg : ∀ i : Fin k, ∀ u v : Fin (blockSizes i),
          0 ≤ Polynomial.aeval (fundamentalMonomial ℝ (blockPartitionSlice hsum y i)) p u v := by
        intro i u v
        have hni_pos : 0 < blockSizes i := Nat.pos_of_ne_zero (by have := hblocks_pos i; omega)
        have hni_le : blockSizes i ≤ n := by
          rw [← hsum]
          exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hni_mem : blockSizes i ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨hblocks_pos i, hni_le⟩
        exact aeval_fundamentalMonomial_nonneg_of_residueModPart hni_pos (hparts _ hni_mem)
          (fun j ↦ hy_nonneg _) u v
      have hdiag_nonneg : ∀ a b,
          0 ≤ blockDirectSum hsum
            (fun i ↦ Polynomial.aeval (fundamentalMonomial ℝ (blockPartitionSlice hsum y i)) p)
            a b :=
        (blockDirectSum_nonneg_iff hsum _).mpr hblocks_nonneg
      have hQQ : Q * Qᵀ = 1 := by
        simp only [Q, ← permMatrix_inv_eq_transpose, ← Matrix.permMatrix_mul, inv_mul_cancel,
          Matrix.permMatrix_one]
      have hA_eq : Matrix.diagonal x * σ.permMatrix ℝ =
          Q * (Qᵀ * (Matrix.diagonal x * σ.permMatrix ℝ) * Q) * Qᵀ := by
        calc Matrix.diagonal x * σ.permMatrix ℝ
            = 1 * (Matrix.diagonal x * σ.permMatrix ℝ) * 1 := by simp
          _ = (Q * Qᵀ) * (Matrix.diagonal x * σ.permMatrix ℝ) * (Q * Qᵀ) := by rw [hQQ]
          _ = Q * (Qᵀ * (Matrix.diagonal x * σ.permMatrix ℝ) * Q) * Qᵀ := by
              simp only [Matrix.mul_assoc]
      rw [hA_eq, hfnf, aeval_permMatrix_conj, aeval_blockDirectSum]
      intro a b
      rw [Matrix.mul_apply]
      refine Finset.sum_nonneg fun c _ ↦ ?_
      rw [Matrix.mul_apply]
      refine mul_nonneg (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hQ_nonneg a d)
        (hdiag_nonneg d c)) (hQt_nonneg c b)

/-- **Theorem 4.4 (`\label{thm:charmon}`, full range $0 \le r < n$ as printed on line 294)**:
$p \in \mathscr{P}_n^{\mathrm{mon}}$ if and only if $p_{(r, k)} \in \mathscr{P}_1$ for all
$k \in \{1, \ldots, n\}$ and all $r \in \{0, \ldots, n - 1\}$. -/
theorem mem_nonnegMonomialPreservingPolys_iff_range_n {n : ℕ} {p : ℝ[X]} :
    p ∈ nonnegMonomialPreservingPolys n ↔
      ∀ k ∈ Finset.Icc 1 n, ∀ r ∈ Finset.range n,
        residueModPart p k r ∈ nonnegMatrixPreservingPolys 1 := by
  rw [mem_nonnegMonomialPreservingPolys_iff_all_parts]
  constructor
  · intro h k hk r hr
    by_cases hrk : r < k
    · exact h k hk r (Finset.mem_range.mpr hrk)
    · have hemp : residueIndexSet p.natDegree k r = ∅ := by
        ext m
        simp only [mem_residueIndexSet_iff, Finset.notMem_empty, iff_false, not_and]
        intro _ hmod
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        have := Nat.mod_lt m (by omega : 0 < k)
        omega
      have hp0 : residueModPart p k r = 0 := by simp [residueModPart_def, hemp]
      rw [hp0]
      exact hasNonnegCoeffs_mem_nonnegMatrixPreservingPolys 1 fun _ ↦ by simp
  · intro h k hk r hr
    obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
    exact h k hk r (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hkn))

/-- **Section 1 Necessary Condition (Equation `\eqref{necessary_condition}`, lines 59–62)**: if
$p \in \mathscr{P}_n$, then $p_{(r, k)} \in \mathscr{P}_1$ for all $k \in \{1, \ldots, n\}$ and
all $r \in \{0, \ldots, k - 1\}$. -/
theorem residueModPart_mem_of_mem_nonnegMatrixPreservingPolys {n : ℕ} {p : ℝ[X]}
    (hp : p ∈ nonnegMatrixPreservingPolys n) :
    ∀ k ∈ Finset.Icc 1 n, ∀ r ∈ Finset.range k,
      residueModPart p k r ∈ nonnegMatrixPreservingPolys 1 :=
  mem_nonnegMonomialPreservingPolys_iff_all_parts.mp
    (nonnegMatrixPreservingPolys_subset_nonnegMonomialPreservingPolys n hp)

/-- **Intended-domain non-vacuity witness**: the polynomial
$p(t) = (t^6 - 1)^2 = t^{12} - 2t^6 + 1$ has a strictly negative coefficient (`p.coeff 6 = -2 < 0`),
yet $p \in \mathscr{P}_3^{\mathrm{mon}}$, and evaluating $p$ on the non-cyclic positive $3 \times 3$
monomial matrix $A = \mathrm{diag}(2, 3, 5) P_{(0\;1)}$ yields an entrywise nonnegative matrix. -/
theorem nonnegMonomialPreservingPolys_three_witness :
    let p : ℝ[X] := (Polynomial.X ^ 6 - 1) ^ 2
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![2, 3, 5] * (Equiv.swap (0 : Fin 3) 1).permMatrix ℝ
    p.coeff 6 < 0 ∧
      p ∈ nonnegMonomialPreservingPolys 3 ∧
      IsNonnegMonomialMatrix A ∧
      ∀ i j, 0 ≤ Polynomial.aeval A p i j := by
  intro p A
  have hp_expand : p = Polynomial.X ^ 12 - Polynomial.C 2 * Polynomial.X ^ 6 + 1 := by
    have hC2 : (2 : ℝ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    calc p = (Polynomial.X ^ 6 - 1) ^ 2 := rfl
      _ = Polynomial.X ^ 12 - 2 * Polynomial.X ^ 6 + 1 := by ring
      _ = Polynomial.X ^ 12 - Polynomial.C 2 * Polynomial.X ^ 6 + 1 := by rw [hC2]
  have hcoeff6 : p.coeff 6 < 0 := by
    rw [hp_expand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_one]
    norm_num
  have hp_mem : p ∈ nonnegMonomialPreservingPolys 3 := by
    rw [mem_nonnegMonomialPreservingPolys_iff_all_parts]
    intro k hk r hr
    rw [mem_nonnegMatrixPreservingPolys_one_iff]
    intro t ht
    have h6 : 6 % k = 0 := by fin_cases hk <;> decide
    have h12 : 12 % k = 0 := by fin_cases hk <;> decide
    have hpart_eval : (residueModPart p k r).eval t =
        if r = 0 then (t ^ 6 - 1) ^ 2 else 0 := by
      rw [Polynomial.eval_eq_sum_range]
      split_ifs with hr0
      · subst hr0
        have hp_r0 : residueModPart p k 0 = p := by
          ext m
          rw [coeff_residueModPart]
          by_cases hmod : m % k = 0
          · rw [ite_eq_left hmod]
          · rw [ite_eq_right hmod, hp_expand]
            have hm12 : m ≠ 12 := fun h ↦ hmod (h ▸ h12)
            have hm6 : m ≠ 6 := fun h ↦ hmod (h ▸ h6)
            have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hmod
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_one,
              hm12, hm6, hm0]
        rw [hp_r0, ← Polynomial.eval_eq_sum_range]
        dsimp only [p]
        simp
      · have hp_r : residueModPart p k r = 0 := by
          ext m
          rw [coeff_residueModPart, Polynomial.coeff_zero]
          by_cases hmod : m % k = r
          · rw [ite_eq_left hmod, hp_expand]
            have hm12 : m ≠ 12 := fun h ↦ hr0 (hmod.symm.trans (h ▸ h12))
            have hm6 : m ≠ 6 := fun h ↦ hr0 (hmod.symm.trans (h ▸ h6))
            have hm0 : m ≠ 0 := fun h ↦ hr0 (hmod.symm.trans (by simp [h]))
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_one,
              hm12, hm6, hm0]
          · rw [ite_eq_right hmod]
        rw [hp_r, ← Polynomial.eval_eq_sum_range, Polynomial.eval_zero]
    rw [hpart_eval]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hA_mon : IsNonnegMonomialMatrix A :=
    ⟨![2, 3, 5], Equiv.swap 0 1, fun i ↦ by fin_cases i <;> norm_num, rfl⟩
  exact ⟨hcoeff6, hp_mem, hA_mon, hp_mem A hA_mon⟩

end CharacterizationOfMonomialPreservers

end Papers.arxiv_2401_01471
