module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Rodríguez-Aldavero, Paula
   García-Molina, Luca Tagliacozzo, Juan José García-Ripoll, "Approximation and composition of
   functions in quantized tensor trains via orthogonal polynomial expansions", arXiv:2407.09609
   (v3), https://arxiv.org/abs/2407.09609v3, DOI: https://doi.org/10.1016/j.laa.2026.08.022.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09609.ChebyshevBasis
public import Papers.arxiv_2407_09609.BenchmarksAndSampling

/-!
# Analytical Polynomial QTT Encodings, MPS Clenshaw Evaluation, and Function Composition

Formalizes Section III.B (`\label{sec:3-orthogonal-qtt}`, Algorithm 1 `\label{alg:clenshaw}` lines
217--241, Eq. `\label{eq:affine}`, Eq. `\label{eq:qtt_direct}`, cost bound lines 243--246),
Section IV.B (`\label{sec:4_results_multivariate}`, Eq. `\label{eq:quartic_potential}`), Appendix A
(`\label{sec:A_polynomials}`, Eq. `\label{eq:recursion}`--`\label{eq:monomials-A}`), and Appendix B
(`\label{sec:B_clenshaw}`, Eq. `\label{eq:qtt_clenshaw}`) of `arXiv:2407.09609v3`: analytical
$\chi = d + 1$ QTT encodings of degree-$d$ polynomials, `MPSState` Chebyshev and general three-term
orthogonal polynomial recurrences, $\epsilon$-perturbed MPS Clenshaw evaluation with $(d +
2)\epsilon$
stability, Algorithm 1 composition $f(g(\mathbf{x}))$ with uniform and Bernstein-ellipse error
bounds (instantiated on `Real.exp` and `quarticPotentialBench`), and polynomial simplification cost
bounds ($\sum_{k=0}^d (k + 1)^3 \le (d + 1)^4$ and $\sum_{k=0}^d (k + 1)^4 \le (d + 1)^5$).

## Source correspondence (`main.tex`)

* Appendix A (`\label{sec:A_polynomials}`, `\label{eq:recursion}`--`\label{eq:monomials-A}`):
  `polyCoreA`, `polyMonomialChainA`, `qttGridPoint_pow_snoc_eq_sum_polyCoreA`, transposed dual
  `polyCoreB`, `polyMonomialChainB`, `eq33_displacement_factor_d_counterexample` (line 430
  factor-$d$ check), `eq_monomials_B_diag_counterexample` (diagonal vs. column-$0$ check on the
  transposed chain), `polyBondRank`, `qttPolyTT`, `eval_qttPolyTT`,
  `admitsTTWithRanks_qttUnivariate_poly`, `admitsTTWithRanks_qttUnivariate_poly_affine`.
* Section III.B (`\label{sec:3-orthogonal-qtt}`, Algorithm 1 `\label{alg:clenshaw}` lines
  217--241, cost bound lines 243--246), Section IV.B, and Appendix B: `MPSState`,
  `mpsChebyshevT`,
  `mpsChebyshevPartialSum`, `mpsThreeTermPoly`, `eval_mpsThreeTermPoly`,
  `mpsThreeTermClenshawYWithSimp`, `mpsThreeTermClenshawEvalWithSimp`, `mpsThreeTermClenshawEval`,
  `eval_mpsThreeTermClenshawEval`, `eval_mpsThreeTermClenshawEval_eq_sum`,
  `mpsClenshawEvalWithSimp`, `mpsClenshawEval`, `abs_eval_mpsClenshawEvalWithSimp_sub_le`,
  `mpsAffineFrom`, `mpsClenshawComposeWithSimp`, `mpsClenshawCompose`,
  `abs_sub_eval_mpsClenshawCompose_le`, `abs_sub_eval_mpsClenshawComposeWithSimp_le`,
  `abs_sub_eval_mpsClenshawCompose_le_bernstein`,
  `abs_sub_eval_mpsClenshawComposeWithSimp_le_bernstein`, `four_mul_sum_range_add_one_cube`,
  `sum_range_add_one_cube_le`, `sum_range_add_one_pow_four_le`,
  `abs_exp_sub_eval_mpsClenshawCompose_qttGrid_le`,
  `abs_exp_neg_sub_eval_mpsClenshawCompose_le`,
  `abs_quarticPotentialBench_sub_eval_mpsClenshawCompose_le`.
-/

public section

namespace Papers.arxiv_2407_09609

open TensorTrain Polynomial Polynomial.Chebyshev Matrix
open scoped Polynomial Matrix

/-! ### 1. Analytical MPS/QTT encoding of degree-$d$ polynomials (Appendix A) -/

section PolynomialEncoding

/-- Upper-triangular site-$m$ monomial core $A_{r, k}^{s} = (s / \ell^{m+1})^{k - r} \binom{k}{r}$
for $r \le k$. -/
noncomputable def polyCoreA (ℓ d m : ℕ) (s : Fin ℓ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r k ↦ if r.1 ≤ k.1 then
    ((s.1 : ℝ) / (ℓ : ℝ) ^ (m + 1)) ^ (k.1 - r.1) * (Nat.choose k.1 r.1 : ℝ) else 0
theorem polyCoreA_def (ℓ d m : ℕ) (s : Fin ℓ) :
    polyCoreA ℓ d m s = Matrix.of fun r k ↦ if r.1 ≤ k.1 then
      ((s.1 : ℝ) / (ℓ : ℝ) ^ (m + 1)) ^ (k.1 - r.1) * (Nat.choose k.1 r.1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem polyCoreA_apply (ℓ d m : ℕ) (s : Fin ℓ) (r k : Fin (d + 1)) :
    polyCoreA ℓ d m s r k = if r.1 ≤ k.1 then
      ((s.1 : ℝ) / (ℓ : ℝ) ^ (m + 1)) ^ (k.1 - r.1) * (Nat.choose k.1 r.1 : ℝ) else 0 := by rfl

/-- Check on `main.tex` (`arXiv:2407.09609v3`, Appendix A
`\label{sec:A_polynomials}`, line 430): line 430 writes
$x(\mathbf{s}_{n+1}) = x(\mathbf{s}_n) + \frac{d}{\ell^{n+1}} s_{n+1}$ (with factor $d$), whereas
the binomial expansion in Eq. `\label{eq:recursion}` (lines 433--437) uses $s_{n+1} / \ell^{n+1}$
without factor $d$. For $\ell = 2, n = 0, d = 2, a = 1$,
`qttGridPoint 2 1 (Fin.snoc ![] a) = 1 / 2 ≠ 1`. -/
theorem eq33_displacement_factor_d_counterexample :
    let s₀ : Fin 0 → Fin 2 := ![]
    let a : Fin 2 := 1
    qttGridPoint 2 1 (Fin.snoc s₀ a) = 1 / 2 ∧
      qttGridPoint 2 0 s₀ + (2 : ℝ) / (2 : ℝ) ^ 1 * (a.1 : ℝ) = 1 ∧
      qttGridPoint 2 1 (Fin.snoc s₀ a) ≠
        qttGridPoint 2 0 s₀ + (2 : ℝ) / (2 : ℝ) ^ 1 * (a.1 : ℝ) := by
  dsimp only
  have h1 : qttGridPoint 2 1 (Fin.snoc (![] : Fin 0 → Fin 2) (1 : Fin 2)) = 1 / 2 := by
    rw [qttGridPoint_snoc, qttGridPoint_zero]; norm_num
  have h2 : qttGridPoint 2 0 (![] : Fin 0 → Fin 2) +
      (2 : ℝ) / (2 : ℝ) ^ 1 * ((1 : Fin 2).1 : ℝ) = 1 := by rw [qttGridPoint_zero]; norm_num
  exact ⟨h1, h2, by linarith⟩

private lemma binomial_upper_mul (x y : ℝ) (d : ℕ) (r k : Fin (d + 1)) :
    (∑ α : Fin (d + 1),
        (if r.1 ≤ α.1 then x ^ (α.1 - r.1) * (Nat.choose α.1 r.1 : ℝ) else 0) *
          (if α.1 ≤ k.1 then y ^ (k.1 - α.1) * (Nat.choose k.1 α.1 : ℝ) else 0)) =
      if r.1 ≤ k.1 then (x + y) ^ (k.1 - r.1) * (Nat.choose k.1 r.1 : ℝ) else 0 := by
  by_cases hrk : r.1 ≤ k.1
  · simp only [hrk, ↓reduceIte]
    have hfin : (∑ α : Fin (d + 1),
          (if r.1 ≤ α.1 then x ^ (α.1 - r.1) * (Nat.choose α.1 r.1 : ℝ) else 0) *
            (if α.1 ≤ k.1 then y ^ (k.1 - α.1) * (Nat.choose k.1 α.1 : ℝ) else 0)) =
        ∑ α ∈ Finset.range (d + 1), if r.1 ≤ α ∧ α ≤ k.1 then
          x ^ (α - r.1) * y ^ (k.1 - α) * ((Nat.choose k.1 α * Nat.choose α r.1 : ℕ) : ℝ)
        else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases h1 : r.1 ≤ α.1 <;> by_cases h2 : α.1 ≤ k.1
      · simp only [h1, h2, and_self, ↓reduceIte, Nat.cast_mul]; ring
      all_goals simp [h1, h2]
    have hsub : Finset.Icc r.1 k.1 ⊆ Finset.range (d + 1) := fun α hα ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hα).2 k.2)
    have heq : Finset.Icc r.1 k.1 =
        (Finset.range (k.1 - r.1 + 1)).map ⟨fun j ↦ r.1 + j, add_right_injective r.1⟩ := by
      ext α; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨α - r.1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    rw [hfin, ← Finset.sum_subset hsub (fun α _ hn ↦ by rw [Finset.mem_Icc] at hn; simp [hn]),
      heq, Finset.sum_map, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k.1 - r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcond : r.1 ≤ r.1 + j ∧ r.1 + j ≤ k.1 := by omega
    simp only [Function.Embedding.coeFn_mk, hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hcm := Nat.choose_mul (n := k.1) (k := r.1 + j) (s := r.1) (by omega)
    rw [Nat.add_sub_cancel_left] at hcm
    rw [show k.1 - (r.1 + j) = (k.1 - r.1) - j by omega, hcm]; push_cast; ring
  · simp only [hrk, ↓reduceIte]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases h1 : r.1 ≤ α.1 <;> [simp [h1, show ¬ α.1 ≤ k.1 by omega]; simp [h1]]

/-- Prefix matrix product $A^{s_1} A^{s_2} \cdots A^{s_n}$. -/
noncomputable def polyMonomialChainA (ℓ d : ℕ) :
    (n : ℕ) → (Fin n → Fin ℓ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun s ↦ polyMonomialChainA ℓ d n (Fin.init s) * polyCoreA ℓ d n (s (Fin.last n))
@[simp, grind =] theorem polyMonomialChainA_zero (ℓ d : ℕ) (s : Fin 0 → Fin ℓ) :
    polyMonomialChainA ℓ d 0 s = 1 := by rfl
@[simp, grind =] theorem polyMonomialChainA_succ (ℓ d n : ℕ) (s : Fin (n + 1) → Fin ℓ) :
    polyMonomialChainA ℓ d (n + 1) s =
      polyMonomialChainA ℓ d n (Fin.init s) * polyCoreA ℓ d n (s (Fin.last n)) := by rfl

/-- Closed-form entry identity for `polyMonomialChainA`. -/
theorem polyMonomialChainA_apply (ℓ d n : ℕ) (s : Fin n → Fin ℓ) (r k : Fin (d + 1)) :
    polyMonomialChainA ℓ d n s r k =
      if r.1 ≤ k.1 then qttGridPoint ℓ n s ^ (k.1 - r.1) * (Nat.choose k.1 r.1 : ℝ) else 0 := by
  induction n generalizing r k with
  | zero =>
    rw [polyMonomialChainA_zero, Matrix.one_apply, qttGridPoint_zero]
    rcases eq_or_ne r k with rfl | heq
    · simp
    · have hne : r.1 ≠ k.1 := fun h ↦ heq (Fin.ext h)
      by_cases hle : r.1 ≤ k.1 <;> [simp [heq, hle, zero_pow (by omega : k.1 - r.1 ≠ 0)];
        simp [heq, hle]]
  | succ n ih =>
    rw [polyMonomialChainA_succ, Matrix.mul_apply]; simp_rw [ih (Fin.init s) r, polyCoreA_apply]
    rw [binomial_upper_mul, show qttGridPoint ℓ (n + 1) s = qttGridPoint ℓ n (Fin.init s) +
      ((s (Fin.last n)).1 : ℝ) / (ℓ : ℝ) ^ (n + 1) by
      conv_lhs => rw [← Fin.snoc_init_self s, qttGridPoint_snoc]]

/-- Row-$0$ evaluation of `polyMonomialChainA` recovers $x(\mathbf{s}_n)^k$. -/
@[simp, grind =] theorem polyMonomialChainA_zero_left (ℓ d n : ℕ) (s : Fin n → Fin ℓ)
    (k : Fin (d + 1)) : polyMonomialChainA ℓ d n s 0 k = qttGridPoint ℓ n s ^ k.1 := by
  rw [polyMonomialChainA_apply]; simp

/-- Binomial step recursion $x(\mathbf{s}_{n+1})^k = \sum_{r=0}^d x(\mathbf{s}_n)^r A_{r, k}^a$. -/
theorem qttGridPoint_pow_snoc_eq_sum_polyCoreA (ℓ d n : ℕ) (s : Fin n → Fin ℓ) (a : Fin ℓ)
    (k : Fin (d + 1)) :
    qttGridPoint ℓ (n + 1) (Fin.snoc s a) ^ k.1 =
      ∑ r : Fin (d + 1), qttGridPoint ℓ n s ^ r.1 * polyCoreA ℓ d n a r k := by
  rw [← polyMonomialChainA_zero_left ℓ d (n + 1) (Fin.snoc s a) k, polyMonomialChainA_succ,
    Fin.init_snoc, Fin.snoc_last, Matrix.mul_apply]; simp_rw [polyMonomialChainA_zero_left]

/-- Transposed lower-triangular monomial core $B^s = (A^s)^{\mathsf{T}}$ (dual to
`\label{eq:monomials-A}`). -/
noncomputable def polyCoreB (ℓ d m : ℕ) (s : Fin ℓ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (polyCoreA ℓ d m s)ᵀ
theorem polyCoreB_def (ℓ d m : ℕ) (s : Fin ℓ) : polyCoreB ℓ d m s = (polyCoreA ℓ d m s)ᵀ := by rfl
@[simp, grind =] theorem polyCoreB_apply (ℓ d m : ℕ) (s : Fin ℓ) (k r : Fin (d + 1)) :
    polyCoreB ℓ d m s k r = if r.1 ≤ k.1 then
      ((s.1 : ℝ) / (ℓ : ℝ) ^ (m + 1)) ^ (k.1 - r.1) * (Nat.choose k.1 r.1 : ℝ) else 0 := by rfl

/-- Forward matrix chain $B^{s_1} B^{s_2} \cdots B^{s_n}$ for the transposed lower-triangular
monomial cores $B^s = (A^s)^{\mathsf{T}}$ (dual to `\label{eq:monomials-A}`). -/
noncomputable def polyMonomialChainB (ℓ d : ℕ) :
    (n : ℕ) → (Fin n → Fin ℓ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun s ↦ polyMonomialChainB ℓ d n (Fin.init s) * polyCoreB ℓ d n (s (Fin.last n))
@[simp, grind =] theorem polyMonomialChainB_zero (ℓ d : ℕ) (s : Fin 0 → Fin ℓ) :
    polyMonomialChainB ℓ d 0 s = 1 := by rfl
@[simp, grind =] theorem polyMonomialChainB_succ (ℓ d n : ℕ) (s : Fin (n + 1) → Fin ℓ) :
    polyMonomialChainB ℓ d (n + 1) s =
      polyMonomialChainB ℓ d n (Fin.init s) * polyCoreB ℓ d n (s (Fin.last n)) := by rfl

/-- Closed-form entry identity for `polyMonomialChainB`. -/
theorem polyMonomialChainB_apply (ℓ d n : ℕ) (s : Fin n → Fin ℓ) (k r : Fin (d + 1)) :
    polyMonomialChainB ℓ d n s k r =
      if r.1 ≤ k.1 then qttGridPoint ℓ n s ^ (k.1 - r.1) * (Nat.choose k.1 r.1 : ℝ) else 0 := by
  induction n generalizing k r with
  | zero =>
    rw [← polyMonomialChainA_apply ℓ d 0 s r k, polyMonomialChainB_zero, polyMonomialChainA_zero]
    simp [Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [polyMonomialChainB_succ, Matrix.mul_apply]
    conv_lhs => arg 2; ext α; rw [mul_comm, polyCoreB_apply, ih (Fin.init s) k α]
    rw [binomial_upper_mul, show qttGridPoint ℓ (n + 1) s =
      ((s (Fin.last n)).1 : ℝ) / (ℓ : ℝ) ^ (n + 1) + qttGridPoint ℓ n (Fin.init s) by
      conv_lhs => rw [← Fin.snoc_init_self s, qttGridPoint_snoc, add_comm]]

/-- Column-$0$ contraction $(B^{s_1} \cdots B^{s_n})_{k, 0} = x(\mathbf{s}_n)^k$. -/
@[simp, grind =] theorem polyMonomialChainB_zero_right (ℓ d n : ℕ) (s : Fin n → Fin ℓ)
    (k : Fin (d + 1)) : polyMonomialChainB ℓ d n s k 0 = qttGridPoint ℓ n s ^ k.1 := by
  rw [polyMonomialChainB_apply]; simp

/-- Every diagonal entry $(k, k)$ of `polyMonomialChainB` equals $1$. -/
@[simp, grind =] theorem polyMonomialChainB_diag_eq_one (ℓ d n : ℕ) (s : Fin n → Fin ℓ)
    (k : Fin (d + 1)) : polyMonomialChainB ℓ d n s k k = 1 := by
  rw [polyMonomialChainB_apply]; simp

/-- Diagonal contraction check for the transposed monomial chain $B^{s_1} \cdots B^{s_n}$:
$(B^{s_1} \cdots B^{s_n})_{k, k} = 1$ rather than $x(\mathbf{s}_n)^k$, whereas column $0$
recovers $x(\mathbf{s}_n)^k$ (`polyMonomialChainB_zero_right`). For $\ell = 2, d = 1, n = 1,
s = ![1], k = 1$, `(polyMonomialChainB 2 1 1 ![1]) 1 1 = 1 ≠ 1 / 2 = qttGridPoint 2 1 ![1] ^ 1`. -/
theorem eq_monomials_B_diag_counterexample :
    let s : Fin 1 → Fin 2 := ![1]
    let k : Fin 2 := 1
    polyMonomialChainB 2 1 1 s k k = 1 ∧ qttGridPoint 2 1 s ^ k.1 = 1 / 2 ∧
      polyMonomialChainB 2 1 1 s k k ≠ qttGridPoint 2 1 s ^ k.1 ∧
      polyMonomialChainB 2 1 1 s k 0 = qttGridPoint 2 1 s ^ k.1 := by
  dsimp only
  have hd := polyMonomialChainB_diag_eq_one 2 1 1 (![1] : Fin 1 → Fin 2) 1
  have hg : qttGridPoint 2 1 (![1] : Fin 1 → Fin 2) ^ (1 : Fin 2).1 = 1 / 2 := by
    rw [qttGridPoint_def, Fin.sum_univ_one]; norm_num
  exact ⟨hd, hg, by linarith, polyMonomialChainB_zero_right 2 1 1 ![1] 1⟩

/-- Bond-rank profile with unit boundary ranks and interior bond rank $d + 1$. -/
def polyBondRank (d n : ℕ) (k : Fin (n + 1)) : ℕ := if k.1 = 0 ∨ k.1 = n then 1 else d + 1
theorem polyBondRank_def (d n : ℕ) (k : Fin (n + 1)) :
    polyBondRank d n k = if k.1 = 0 ∨ k.1 = n then 1 else d + 1 := by rfl
@[simp, grind =] theorem polyBondRank_zero (d n : ℕ) : polyBondRank d n 0 = 1 := by
  simp [polyBondRank]
@[simp, grind =] theorem polyBondRank_last (d n : ℕ) : polyBondRank d n (Fin.last n) = 1 := by
  simp [polyBondRank]

/-- The maximal virtual bond dimension of `polyBondRank d n` is at most $d + 1$. -/
theorem mpsMaxBond_polyBondRank_le (d n : ℕ) : mpsMaxBond (polyBondRank d n) ≤ d + 1 := by
  rw [mpsMaxBond_le_iff]; intro k; dsimp only [polyBondRank]; split_ifs <;> omega

instance instNeZeroPolyBondRank (d n : ℕ) (k : Fin (n + 1)) : NeZero (polyBondRank d n k) :=
  ⟨by rw [polyBondRank_def]; split_ifs <;> omega⟩

/-- Every virtual index in `Fin (polyBondRank d n k)` is strictly less than $d + 1$. -/
theorem fin_polyBondRank_lt (d n : ℕ) {k : Fin (n + 1)} (x : Fin (polyBondRank d n k)) :
    x.1 < d + 1 :=
  lt_of_lt_of_le x.2 ((mpsMaxBond_le_iff.mp (mpsMaxBond_polyBondRank_le d n)) k)

/-- Explicit bond-rank-$(d + 1)$ QTT decomposition of $p \in \mathbb{R}[X]$ (Appendix A
`\label{sec:A_polynomials}`, lines 450--454). -/
noncomputable def qttPolyTT (ℓ d n : ℕ) (p : ℝ[X]) :
    TTDecomposition n (fun _ ↦ ℓ) (polyBondRank d n) ℝ where
  cores i α s β :=
    if i.1 + 1 = n then
      ∑ k : Fin (d + 1), polyCoreA ℓ d i.1 s ⟨α.1, fin_polyBondRank_lt d n α⟩ k * p.coeff k.1
    else polyCoreA ℓ d i.1 s ⟨α.1, fin_polyBondRank_lt d n α⟩ ⟨β.1, fin_polyBondRank_lt d n β⟩
theorem qttPolyTT_def (ℓ d n : ℕ) (p : ℝ[X]) :
    qttPolyTT ℓ d n p = ⟨fun i α s β ↦
      if i.1 + 1 = n then
        ∑ k : Fin (d + 1), polyCoreA ℓ d i.1 s ⟨α.1, fin_polyBondRank_lt d n α⟩ k * p.coeff k.1
      else
        polyCoreA ℓ d i.1 s ⟨α.1, fin_polyBondRank_lt d n α⟩ ⟨β.1, fin_polyBondRank_lt d n β⟩⟩ := by
  rfl

private lemma prefixMat_qttPolyTT_interior (ℓ d n : ℕ) (p : ℝ[X]) (m : ℕ) (hm0 : 0 < m)
    (hmn : m < n) (s : Fin n → Fin ℓ) (β : Fin (polyBondRank d n ⟨m, Nat.lt_succ_of_le hmn.le⟩)) :
    (qttPolyTT ℓ d n p).prefixMat m hmn.le s
        ⟨0, NeZero.pos (polyBondRank d n ⟨0, Nat.zero_lt_succ n⟩)⟩ β =
      polyMonomialChainA ℓ d m (fun i : Fin m ↦ s ⟨i.1, Nat.lt_trans i.2 hmn⟩) 0
        ⟨β.1, fin_polyBondRank_lt d n β⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
        TTDecomposition.slice_apply]
      dsimp only [qttPolyTT]; simp only [zero_add, hmn.ne, ↓reduceIte]
      rw [polyMonomialChainA_succ, polyMonomialChainA_zero, Matrix.one_mul]; rfl
    · have hrank : polyBondRank d n ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hmn.le)⟩ = d + 1 := by
        dsimp [polyBondRank]; rw [ite_eq_right_iff]; rintro (h1 | h2) <;> omega
      let e := finCongr hrank.symm
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, ← e.sum_comp,
        polyMonomialChainA_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have heγ : (⟨(e γ).1, fin_polyBondRank_lt d n (e γ)⟩ : Fin (d + 1)) = γ := Fin.ext rfl
      rw [ih hm_pos (Nat.lt_of_succ_lt hmn) (e γ), heγ, TTDecomposition.slice_apply]
      dsimp only [qttPolyTT]; simp only [hmn.ne, ↓reduceIte, heγ]; rfl

/-- Evaluating `qttPolyTT ℓ d n p` for $\deg(p) \le d$ and $n \ge 1$ yields $p(x(\mathbf{s}))$. -/
theorem eval_qttPolyTT (ℓ d : ℕ) {n : ℕ} (hn : 0 < n) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (s : Fin n → Fin ℓ) : (qttPolyTT ℓ d n p).eval s = p.eval (qttGridPoint ℓ n s) := by
  have hsum_eval : (∑ k : Fin (d + 1), qttGridPoint ℓ n s ^ k.1 * p.coeff k.1) =
      p.eval (qttGridPoint ℓ n s) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero,
      Matrix.one_mul, TTDecomposition.slice_apply, ← hsum_eval]
    dsimp only [qttPolyTT]; simp only [zero_add, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ congr_arg (· * p.coeff k.1) ?_
    rw [← polyMonomialChainA_zero_left ℓ d 1 s k, polyMonomialChainA_succ,
      polyMonomialChainA_zero, Matrix.one_mul]; rfl
  · rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, Matrix.mul_apply, ← hsum_eval]
    have hrank : polyBondRank d (m + 1) ⟨m, Nat.lt_succ_of_le (Nat.le_succ m)⟩ = d + 1 := by
      dsimp [polyBondRank]; rw [ite_eq_right_iff]; rintro (h1 | h2) <;> omega
    let e := finCongr hrank.symm
    rw [← e.sum_comp]
    trans ∑ γ : Fin (d + 1), ∑ k : Fin (d + 1), polyMonomialChainA ℓ d m (Fin.init s) 0 γ *
      polyCoreA ℓ d m (s (Fin.last m)) γ k * p.coeff k.1
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have heγ : (⟨(e γ).1, fin_polyBondRank_lt d (m + 1) (e γ)⟩ : Fin (d + 1)) = γ := Fin.ext rfl
      rw [prefixMat_qttPolyTT_interior ℓ d (m + 1) p m hm_pos (Nat.lt_succ_self m) s (e γ), heγ,
        TTDecomposition.slice_apply]
      dsimp only [qttPolyTT]; simp only [↓reduceIte, heγ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]; rfl
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul, ← Matrix.mul_apply, ← polyMonomialChainA_succ,
        polyMonomialChainA_zero_left]

/-- Every polynomial $p \in \mathbb{R}[X]$ of degree at most $d$ on the $n$-digit $\ell$-ary grid
($n \ge 1$) admits an exact QTT decomposition with bond rank `polyBondRank d n`. -/
theorem admitsTTWithRanks_qttUnivariate_poly (ℓ : ℕ) {d n : ℕ} (hn : 0 < n) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) : AdmitsTTWithRanks (polyBondRank d n) (qttUnivariate ℓ n p.eval) := by
  rw [admitsTTWithRanks_iff_eval]
  refine ⟨polyBondRank_zero d n, polyBondRank_last d n, qttPolyTT ℓ d n p, ?_⟩
  ext s; rw [eval_qttPolyTT ℓ d hn hp s, qttUnivariate_apply]

/-- Every polynomial $p \in \mathbb{R}[X]$ of degree at most $d$ rescaled to $[a, b]$ via
$x \mapsto p(a + (b - a) x)$ admits bond rank `polyBondRank d n` (Appendix A
`\label{sec:A_polynomials}`, lines 422--454). -/
theorem admitsTTWithRanks_qttUnivariate_poly_affine (ℓ : ℕ) {d n : ℕ} (hn : 0 < n) (a b : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    AdmitsTTWithRanks (polyBondRank d n)
      (qttUnivariate ℓ n (fun x ↦ p.eval (a + (b - a) * x))) := by
  let q : ℝ[X] := p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  have hlin : (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hq_deg : q.natDegree ≤ d := by
    rw [Polynomial.natDegree_comp]
    exact (Nat.mul_le_mul_left p.natDegree hlin).trans (by simpa using hp)
  have hq_eval : qttUnivariate ℓ n (fun x ↦ p.eval (a + (b - a) * x)) =
      qttUnivariate ℓ n q.eval := by ext s; simp [q, Polynomial.eval_comp]
  rw [hq_eval]; exact admitsTTWithRanks_qttUnivariate_poly ℓ hn hq_deg

end PolynomialEncoding

/-! ### 2. Unit-boundary MPS wrapper, Chebyshev recurrence, and direct partial sum -/

/-- Bundled $m$-site matrix product state with unit boundary bond ranks over `TTDecomposition`. -/
structure MPSState (m : ℕ) (n : Fin m → ℕ) (R : Type*) where
  /-- Virtual bond-rank profile `r : Fin (m + 1) → ℕ`. -/
  ranks : Fin (m + 1) → ℕ
  /-- Left boundary bond has unit dimension. -/
  ranks_zero : ranks 0 = 1
  /-- Right boundary bond has unit dimension. -/
  ranks_last : ranks (Fin.last m) = 1
  /-- Underlying canonical tensor-train decomposition. -/
  decomp : TTDecomposition m n ranks R

namespace MPSState

variable {m : ℕ} {n : Fin m → ℕ} {R : Type*}

instance instNeZeroRanksZero (S : MPSState m n R) : NeZero (S.ranks 0) :=
  ⟨by rw [S.ranks_zero]; exact one_ne_zero⟩
instance instNeZeroRanksLast (S : MPSState m n R) : NeZero (S.ranks (Fin.last m)) :=
  ⟨by rw [S.ranks_last]; exact one_ne_zero⟩

/-- Pointwise evaluation of an `MPSState` at multi-index `i`. -/
def eval [Semiring R] (S : MPSState m n R) (i : (p : Fin m) → Fin (n p)) : R := S.decomp.eval i
theorem eval_def [Semiring R] (S : MPSState m n R) (i : (p : Fin m) → Fin (n p)) :
    S.eval i = S.decomp.eval i := by rfl

/-- Every `MPSState` witnesses `AdmitsTTWithRanks S.ranks S.eval`. -/
theorem admitsTTWithRanks [Semiring R] (S : MPSState m n R) : AdmitsTTWithRanks S.ranks S.eval := by
  rw [admitsTTWithRanks_iff_eval]; exact ⟨S.ranks_zero, S.ranks_last, S.decomp, rfl⟩

/-- Constant-$1$ identity MPS $\ket{\mathbf{I}}$ with uniform bond rank $1$. -/
def constOne (m : ℕ) (n : Fin m → ℕ) (R : Type*) [One R] : MPSState m n R :=
  ⟨fun _ ↦ 1, rfl, rfl, constOneTT m n R⟩
@[simp, grind =] theorem eval_constOne [CommSemiring R] (i : (p : Fin m) → Fin (n p)) :
    (constOne m n R).eval i = 1 := eval_constOneTT i

/-- Constant-$0$ zero MPS $\ket{0}$ with uniform bond rank $1$. -/
def constZero (m : ℕ) (n : Fin m → ℕ) (R : Type*) [Zero R] : MPSState m n R :=
  ⟨fun _ ↦ 1, rfl, rfl, constZeroTT m n R⟩
@[simp, grind =] theorem eval_constZero [CommSemiring R] (hm : 0 < m)
    (i : (p : Fin m) → Fin (n p)) : (constZero m n R).eval i = 0 := eval_constZeroTT hm i

/-- Scalar multiplication of an `MPSState` by scaling its first core. -/
def smul [Mul R] (S : MPSState m n R) (c : R) : MPSState m n R :=
  ⟨S.ranks, S.ranks_zero, S.ranks_last, S.decomp.smul c⟩
@[simp, grind =] theorem eval_smul [CommSemiring R] (hm : 0 < m) (S : MPSState m n R) (c : R)
    (i : (p : Fin m) → Fin (n p)) : (S.smul c).eval i = c * S.eval i := by
  simpa [MPSState.eval, MPSState.smul] using congr_fun (S.decomp.eval_smul c hm) i

/-- Direct-sum addition of two `MPSState`s via `TTDecomposition.add`. -/
def add [AddZeroClass R] (S₁ S₂ : MPSState m n R) : MPSState m n R :=
  ⟨sumRank S₁.ranks S₂.ranks, sumRank_zero S₁.ranks S₂.ranks, sumRank_last S₁.ranks S₂.ranks,
    S₁.decomp.add S₂.decomp S₁.ranks_zero S₁.ranks_last S₂.ranks_zero S₂.ranks_last⟩
@[simp, grind =] theorem eval_add [Semiring R] (hm : 0 < m) (S₁ S₂ : MPSState m n R)
    (i : (p : Fin m) → Fin (n p)) : (S₁.add S₂).eval i = S₁.eval i + S₂.eval i :=
  congr_fun
    (S₁.decomp.eval_add S₂.decomp S₁.ranks_zero S₁.ranks_last S₂.ranks_zero S₂.ranks_last hm) i

/-- Subtraction of two `MPSState`s as `S₁ + (-1) • S₂`. -/
def sub [CommRing R] (S₁ S₂ : MPSState m n R) : MPSState m n R := S₁.add (S₂.smul (-1))
theorem sub_def [CommRing R] (S₁ S₂ : MPSState m n R) : S₁.sub S₂ = S₁.add (S₂.smul (-1)) := by rfl
@[simp, grind =] theorem eval_sub [CommRing R] (hm : 0 < m) (S₁ S₂ : MPSState m n R)
    (i : (p : Fin m) → Fin (n p)) : (S₁.sub S₂).eval i = S₁.eval i - S₂.eval i := by
  rw [sub_def, eval_add hm, eval_smul hm]; ring

/-- Element-wise (Hadamard) product of two `MPSState`s via `hadamardTT`. -/
def hadamard [Mul R] (S₁ S₂ : MPSState m n R) : MPSState m n R :=
  ⟨hadamardRank S₁.ranks S₂.ranks, hadamardRank_zero_of_eq_one S₁.ranks_zero S₂.ranks_zero,
    hadamardRank_last_of_eq_one S₁.ranks_last S₂.ranks_last, hadamardTT S₁.decomp S₂.decomp⟩
@[simp, grind =] theorem eval_hadamard [CommSemiring R] (S₁ S₂ : MPSState m n R)
    (i : (p : Fin m) → Fin (n p)) : (S₁.hadamard S₂).eval i = S₁.eval i * S₂.eval i :=
  eval_hadamardTT S₁.decomp S₂.decomp i

/-- Packaging `qttPolyTT` from Appendix A as a unit-boundary `MPSState`. -/
noncomputable def ofQttPoly (ℓ d n : ℕ) (p : ℝ[X]) : MPSState n (fun _ ↦ ℓ) ℝ :=
  ⟨polyBondRank d n, polyBondRank_zero d n, polyBondRank_last d n, qttPolyTT ℓ d n p⟩
@[simp, grind =] theorem eval_ofQttPoly (ℓ d : ℕ) {n : ℕ} (hn : 0 < n) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (s : Fin n → Fin ℓ) :
    (ofQttPoly ℓ d n p).eval s = p.eval (qttGridPoint ℓ n s) := eval_qttPolyTT ℓ d hn hp s

end MPSState

section ClenshawAndComposition

variable {m : ℕ} {n : Fin m → ℕ}

/-- MPS Chebyshev polynomial sequence $\ket{T_k(X)}$ (Chebyshev specialization of Eq.
`\label{eq:qtt_direct}`). -/
noncomputable def mpsChebyshevT (X : MPSState m n ℝ) : ℕ → MPSState m n ℝ
  | 0 => MPSState.constOne m n ℝ
  | 1 => X
  | k + 2 => ((X.hadamard (mpsChebyshevT X (k + 1))).smul 2).sub (mpsChebyshevT X k)

/-- Evaluating `mpsChebyshevT X k` at multi-index `i` yields $T_k(X_i)$ ($m \ge 1$). -/
@[simp, grind =] theorem eval_mpsChebyshevT (hm : 0 < m) (X : MPSState m n ℝ) :
    ∀ (k : ℕ) (i : (p : Fin m) → Fin (n p)),
      (mpsChebyshevT X k).eval i = (T ℝ k).eval (X.eval i)
  | 0, i => by simp [mpsChebyshevT]
  | 1, i => by simp [mpsChebyshevT]
  | k + 2, i => by
    rw [mpsChebyshevT, MPSState.eval_sub hm, MPSState.eval_smul hm, MPSState.eval_hadamard,
      eval_mpsChebyshevT hm X (k + 1) i, eval_mpsChebyshevT hm X k i, eval_T_add_two_nat]; ring

/-- Direct MPS Chebyshev partial sum $\sum_{k=0}^d c_k \ket{T_k(X)}$ (Chebyshev specialization of
Eq. `\label{eq:cal_F_qtt}`). -/
noncomputable def mpsChebyshevPartialSum (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) :
    MPSState m n ℝ :=
  match d with
  | 0 => (MPSState.constOne m n ℝ).smul (c 0)
  | d' + 1 => (mpsChebyshevPartialSum d' c X).add ((mpsChebyshevT X (d' + 1)).smul (c (d' + 1)))

/-- Evaluating `mpsChebyshevPartialSum d c X` recovers $\sum_{k=0}^d c_k T_k(X_i)$ ($m \ge 1$). -/
@[simp, grind =] theorem eval_mpsChebyshevPartialSum (hm : 0 < m) (d : ℕ) (c : ℕ → ℝ)
    (X : MPSState m n ℝ) (i : (p : Fin m) → Fin (n p)) :
    (mpsChebyshevPartialSum d c X).eval i =
      ∑ k ∈ Finset.range (d + 1), c k * (T ℝ k).eval (X.eval i) := by
  induction d with
  | zero => simp [mpsChebyshevPartialSum, MPSState.eval_smul hm]
  | succ d' ih =>
    rw [mpsChebyshevPartialSum, MPSState.eval_add hm, ih, MPSState.eval_smul hm,
      eval_mpsChebyshevT hm, ← Finset.sum_range_succ]

/-! ### 3. MPS Clenshaw evaluation, $\epsilon$-perturbed stability, and Algorithm 1 composition -/

private noncomputable def mpsClenshawAuxWithSimp (simpOp : MPSState m n ℝ → MPSState m n ℝ)
    (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) : ℕ → MPSState m n ℝ × MPSState m n ℝ
  | 0 => (MPSState.constZero m n ℝ, MPSState.constZero m n ℝ)
  | j + 1 =>
    let p := mpsClenshawAuxWithSimp simpOp d c X j
    (simpOp ((((MPSState.constOne m n ℝ).smul (c (d - j))).sub p.2).add
      ((X.hadamard p.1).smul 2)), p.1)

private lemma mpsClenshawAuxWithSimp_snd (simpOp : MPSState m n ℝ → MPSState m n ℝ) (d : ℕ)
    (c : ℕ → ℝ) (X : MPSState m n ℝ) (j : ℕ) :
    (mpsClenshawAuxWithSimp simpOp d c X j).2 =
      (mpsClenshawAuxWithSimp simpOp d c X (j - 1)).1 := by cases j <;> rfl

/-- Intermediate MPS $\ket{y_k}$ of Clenshaw's backward recurrence with `simpOp`. -/
noncomputable def mpsClenshawYWithSimp (simpOp : MPSState m n ℝ → MPSState m n ℝ) (d : ℕ)
    (c : ℕ → ℝ) (X : MPSState m n ℝ) (k : ℕ) : MPSState m n ℝ :=
  (mpsClenshawAuxWithSimp simpOp d c X (d + 1 - k)).1
theorem mpsClenshawYWithSimp_gt (simpOp : MPSState m n ℝ → MPSState m n ℝ) (d : ℕ) (c : ℕ → ℝ)
    (X : MPSState m n ℝ) {k : ℕ} (hk : d < k) :
    mpsClenshawYWithSimp simpOp d c X k = MPSState.constZero m n ℝ := by
  rw [mpsClenshawYWithSimp, Nat.sub_eq_zero_of_le (by omega)]; rfl

/-- Three-term backward step of `mpsClenshawYWithSimp` for $k \le d$. -/
theorem mpsClenshawYWithSimp_rec (simpOp : MPSState m n ℝ → MPSState m n ℝ) (d : ℕ) (c : ℕ → ℝ)
    (X : MPSState m n ℝ) {k : ℕ} (hk : k ≤ d) :
    mpsClenshawYWithSimp simpOp d c X k =
      simpOp ((((MPSState.constOne m n ℝ).smul (c k)).sub
        (mpsClenshawYWithSimp simpOp d c X (k + 2))).add
          ((X.hadamard (mpsClenshawYWithSimp simpOp d c X (k + 1))).smul 2)) := by
  rw [mpsClenshawYWithSimp, show d + 1 - k = (d - k) + 1 by omega, mpsClenshawAuxWithSimp,
    mpsClenshawAuxWithSimp_snd, show d - (d - k) = k by omega,
    show d - k - 1 = d + 1 - (k + 2) by omega, show d - k = d + 1 - (k + 1) by omega]; rfl

/-- MPS Chebyshev Clenshaw evaluation $\mathrm{simpOp}(\ket{y_0} - \ket{X}\cdot\ket{y_1})$
(Chebyshev specialization of Algorithm 1 `\label{alg:clenshaw}` and Appendix B
`\label{eq:qtt_clenshaw}`). -/
noncomputable def mpsClenshawEvalWithSimp (simpOp : MPSState m n ℝ → MPSState m n ℝ) (d : ℕ)
    (c : ℕ → ℝ) (X : MPSState m n ℝ) : MPSState m n ℝ :=
  simpOp ((mpsClenshawYWithSimp simpOp d c X 0).sub
    (X.hadamard (mpsClenshawYWithSimp simpOp d c X 1)))
theorem mpsClenshawEvalWithSimp_def (simpOp : MPSState m n ℝ → MPSState m n ℝ) (d : ℕ)
    (c : ℕ → ℝ) (X : MPSState m n ℝ) :
    mpsClenshawEvalWithSimp simpOp d c X = simpOp ((mpsClenshawYWithSimp simpOp d c X 0).sub
      (X.hadamard (mpsClenshawYWithSimp simpOp d c X 1))) := by rfl

/-- Exact (untruncated) intermediate MPS $\ket{y_k}$ of Clenshaw's backward recurrence. -/
noncomputable def mpsClenshawY (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) (k : ℕ) :
    MPSState m n ℝ := mpsClenshawYWithSimp id d c X k
theorem mpsClenshawY_def (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) (k : ℕ) :
    mpsClenshawY d c X k = mpsClenshawYWithSimp id d c X k := by rfl

/-- Exact (untruncated) MPS Clenshaw evaluation $\ket{y_0} - \ket{X}\cdot\ket{y_1}$. -/
noncomputable def mpsClenshawEval (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) : MPSState m n ℝ :=
  mpsClenshawEvalWithSimp id d c X
theorem mpsClenshawEval_def (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) :
    mpsClenshawEval d c X = mpsClenshawEvalWithSimp id d c X := by rfl

private noncomputable def clenshawStepDelta (simpOp : MPSState m n ℝ → MPSState m n ℝ) (d : ℕ)
    (c : ℕ → ℝ) (X : MPSState m n ℝ) (i : (p : Fin m) → Fin (n p)) (k : ℕ) : ℝ :=
  if k ≤ d then
    let step := (((MPSState.constOne m n ℝ).smul (c k)).sub
      (mpsClenshawYWithSimp simpOp d c X (k + 2))).add
        ((X.hadamard (mpsClenshawYWithSimp simpOp d c X (k + 1))).smul 2)
    (simpOp step).eval i - step.eval i
  else 0

private lemma eval_mpsClenshawYWithSimp_eq_clenshawY_aux (hm : 0 < m)
    (simpOp : MPSState m n ℝ → MPSState m n ℝ) (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ)
    (i : (p : Fin m) → Fin (n p)) :
    ∀ (j k : ℕ), d + 1 - k = j →
      (mpsClenshawYWithSimp simpOp d c X k).eval i =
        clenshawY d (fun r ↦ c r + clenshawStepDelta simpOp d c X i r) (X.eval i) k
  | 0, k, _ => by
    rw [mpsClenshawYWithSimp_gt simpOp d c X (by omega), MPSState.eval_constZero hm,
      clenshawY_gt _ _ _ (by omega)]
  | j + 1, k, _ => by
    have hkd : k ≤ d := by omega
    rw [mpsClenshawYWithSimp_rec simpOp d c X hkd, clenshawY_rec _ _ _ hkd]
    set step := (((MPSState.constOne m n ℝ).smul (c k)).sub
      (mpsClenshawYWithSimp simpOp d c X (k + 2))).add
        ((X.hadamard (mpsClenshawYWithSimp simpOp d c X (k + 1))).smul 2)
    have hstep : step.eval i = c k - (mpsClenshawYWithSimp simpOp d c X (k + 2)).eval i +
        2 * X.eval i * (mpsClenshawYWithSimp simpOp d c X (k + 1)).eval i := by
      simp only [step, MPSState.eval_add hm, MPSState.eval_sub hm, MPSState.eval_smul hm,
        MPSState.eval_constOne, MPSState.eval_hadamard]; ring
    rw [show clenshawStepDelta simpOp d c X i k = (simpOp step).eval i - step.eval i by
        simp [clenshawStepDelta, hkd, step], hstep,
      eval_mpsClenshawYWithSimp_eq_clenshawY_aux hm simpOp d c X i j (k + 1) (by omega),
      eval_mpsClenshawYWithSimp_eq_clenshawY_aux hm simpOp d c X i (d + 1 - (k + 2)) (k + 2) rfl]
    ring

/-- Evaluating `mpsClenshawY d c X k` agrees pointwise with scalar `clenshawY` ($m \ge 1$). -/
@[simp, grind =] theorem eval_mpsClenshawY (hm : 0 < m) (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ)
    (k : ℕ) (i : (p : Fin m) → Fin (n p)) :
    (mpsClenshawY d c X k).eval i = clenshawY d c (X.eval i) k := by
  have h := eval_mpsClenshawYWithSimp_eq_clenshawY_aux hm id d c X i (d + 1 - k) k rfl
  rwa [show (fun r ↦ c r + clenshawStepDelta id d c X i r) = c from
    funext fun r ↦ by simp [clenshawStepDelta]] at h

/-- Evaluating `mpsClenshawEval d c X` agrees pointwise with scalar `clenshawEval` ($m \ge 1$). -/
@[simp, grind =] theorem eval_mpsClenshawEval (hm : 0 < m) (d : ℕ) (c : ℕ → ℝ)
    (X : MPSState m n ℝ) (i : (p : Fin m) → Fin (n p)) :
    (mpsClenshawEval d c X).eval i = clenshawEval d c (X.eval i) := by
  rw [mpsClenshawEval_def, mpsClenshawEvalWithSimp_def, id_eq, MPSState.eval_sub hm,
    MPSState.eval_hadamard, ← mpsClenshawY_def, ← mpsClenshawY_def, eval_mpsClenshawY hm,
    eval_mpsClenshawY hm, clenshawEval_def]

/-- Exact equivalence between `mpsClenshawEval` and `mpsChebyshevPartialSum` (Appendix B). -/
theorem eval_mpsClenshawEval_eq_eval_mpsChebyshevPartialSum (hm : 0 < m) (d : ℕ) (c : ℕ → ℝ)
    (X : MPSState m n ℝ) (i : (p : Fin m) → Fin (n p)) :
    (mpsClenshawEval d c X).eval i = (mpsChebyshevPartialSum d c X).eval i := by
  rw [eval_mpsClenshawEval hm, clenshawEval_eq_sum_eval_T, eval_mpsChebyshevPartialSum hm]

/-- **$\epsilon$-perturbed MPS Clenshaw stability** (Section III.B `\label{alg:clenshaw}` and
Appendix B `\label{sec:B_clenshaw}`): if each `simpOp` call perturbs
`eval i` by at most $\epsilon$ and $X_i \in [-1, 1]$, error is $\le (d+2)\epsilon$. -/
theorem abs_eval_mpsClenshawEvalWithSimp_sub_le (hm : 0 < m)
    (simpOp : MPSState m n ℝ → MPSState m n ℝ) {ε : ℝ} (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ)
    {i : (p : Fin m) → Fin (n p)}
    (hsimp : ∀ S : MPSState m n ℝ, |(simpOp S).eval i - S.eval i| ≤ ε)
    (hX : X.eval i ∈ Set.Icc (-1 : ℝ) 1) :
    |(mpsClenshawEvalWithSimp simpOp d c X).eval i - (mpsClenshawEval d c X).eval i| ≤
      (d + 2 : ℝ) * ε := by
  set finalStep := (mpsClenshawYWithSimp simpOp d c X 0).sub
    (X.hadamard (mpsClenshawYWithSimp simpOp d c X 1))
  have hfinal_eval : finalStep.eval i =
      clenshawEval d (fun r ↦ c r + clenshawStepDelta simpOp d c X i r) (X.eval i) := by
    rw [MPSState.eval_sub hm, MPSState.eval_hadamard,
      eval_mpsClenshawYWithSimp_eq_clenshawY_aux hm simpOp d c X i (d + 1) 0 rfl,
      eval_mpsClenshawYWithSimp_eq_clenshawY_aux hm simpOp d c X i d 1 (by omega), clenshawEval_def]
  have hsplit : clenshawEval d (fun r ↦ c r + clenshawStepDelta simpOp d c X i r) (X.eval i) -
      clenshawEval d c (X.eval i) = ∑ k ∈ Finset.range (d + 1),
        clenshawStepDelta simpOp d c X i k * (T ℝ k).eval (X.eval i) := by
    rw [clenshawEval_eq_sum_eval_T, clenshawEval_eq_sum_eval_T, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_le : |∑ k ∈ Finset.range (d + 1),
      clenshawStepDelta simpOp d c X i k * (T ℝ k).eval (X.eval i)| ≤ (d + 1 : ℝ) * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul (Finset.range (d + 1)) _ ε fun k hk ↦ ?_).trans ?_)
    · have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hT_le : |(T ℝ k).eval (X.eval i)| ≤ 1 := by
        rw [eval_T_eq_cos_arccos k hX]; exact Real.abs_cos_le_one _
      have hδ_le : |clenshawStepDelta simpOp d c X i k| ≤ ε := by
        simp only [clenshawStepDelta, hkd, ↓reduceIte]; exact hsimp _
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hT_le (abs_nonneg _)).trans (by linarith)
    · rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  rw [show (mpsClenshawEvalWithSimp simpOp d c X).eval i - (mpsClenshawEval d c X).eval i =
    ((simpOp finalStep).eval i - finalStep.eval i) + ∑ k ∈ Finset.range (d + 1),
      clenshawStepDelta simpOp d c X i k * (T ℝ k).eval (X.eval i) by
    rw [mpsClenshawEvalWithSimp_def, eval_mpsClenshawEval hm]; linarith]
  linarith [abs_add_le ((simpOp finalStep).eval i - finalStep.eval i)
    (∑ k ∈ Finset.range (d + 1), clenshawStepDelta simpOp d c X i k * (T ℝ k).eval (X.eval i)),
    hsimp finalStep, hsum_le]

/-- Direct MPS three-term orthogonal polynomial sequence $\ket{P_k(X)}$ with $P_0(x) = 1$,
$P_1(x) = \kappa x + \mu$, and $\mathbf{P}_{k+2} = (\alpha_{k+1} \mathbf{X} + \beta_{k+1}
\mathbf{1}) \odot \mathbf{P}_{k+1} - \gamma_{k+1} \mathbf{P}_k$ (v3 Eq.
`\label{eq:polynomial_recurrence}` and Eq. `\label{eq:qtt_direct}`). -/
noncomputable def mpsThreeTermPoly (α β γ : ℕ → ℝ) (κ μ : ℝ) (X : MPSState m n ℝ) :
    ℕ → MPSState m n ℝ
  | 0 => MPSState.constOne m n ℝ
  | 1 => (X.smul κ).add ((MPSState.constOne m n ℝ).smul μ)
  | k + 2 =>
    (((X.smul (α (k + 1))).add ((MPSState.constOne m n ℝ).smul (β (k + 1)))).hadamard
      (mpsThreeTermPoly α β γ κ μ X (k + 1))).sub
      ((mpsThreeTermPoly α β γ κ μ X k).smul (γ (k + 1)))

/-- Evaluating `mpsThreeTermPoly α β γ κ μ X k` at multi-index `i` yields
`threeTermPoly α β γ κ μ (X.eval i) k` ($m \ge 1$). -/
@[simp, grind =] theorem eval_mpsThreeTermPoly (hm : 0 < m) (α β γ : ℕ → ℝ) (κ μ : ℝ)
    (X : MPSState m n ℝ) :
    ∀ (k : ℕ) (i : (p : Fin m) → Fin (n p)),
      (mpsThreeTermPoly α β γ κ μ X k).eval i = threeTermPoly α β γ κ μ (X.eval i) k
  | 0, i => by simp [mpsThreeTermPoly]
  | 1, i => by simp [mpsThreeTermPoly, hm]
  | k + 2, i => by
    rw [mpsThreeTermPoly, MPSState.eval_sub hm, MPSState.eval_hadamard, MPSState.eval_add hm,
      MPSState.eval_smul hm, MPSState.eval_smul hm, MPSState.eval_constOne, MPSState.eval_smul hm,
      eval_mpsThreeTermPoly hm α β γ κ μ X (k + 1) i,
      eval_mpsThreeTermPoly hm α β γ κ μ X k i, threeTermPoly_add_two]
    ring

private noncomputable def mpsThreeTermClenshawAuxWithSimp
    (simpOp : MPSState m n ℝ → MPSState m n ℝ) (α β γ : ℕ → ℝ) (d : ℕ) (c : ℕ → ℝ)
    (X : MPSState m n ℝ) : ℕ → MPSState m n ℝ × MPSState m n ℝ
  | 0 => (MPSState.constZero m n ℝ, MPSState.constZero m n ℝ)
  | j + 1 =>
    let p := mpsThreeTermClenshawAuxWithSimp simpOp α β γ d c X j
    (simpOp ((((MPSState.constOne m n ℝ).smul (c (d - j))).add
      (((X.smul (α (d - j))).add ((MPSState.constOne m n ℝ).smul (β (d - j)))).hadamard
        p.1)).sub (p.2.smul (γ (d - j + 1)))), p.1)

private lemma mpsThreeTermClenshawAuxWithSimp_snd (simpOp : MPSState m n ℝ → MPSState m n ℝ)
    (α β γ : ℕ → ℝ) (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) (j : ℕ) :
    (mpsThreeTermClenshawAuxWithSimp simpOp α β γ d c X j).2 =
      (mpsThreeTermClenshawAuxWithSimp simpOp α β γ d c X (j - 1)).1 := by cases j <;> rfl

/-- Intermediate MPS $\mathbf{Y}_k$ of the general three-term Clenshaw backward recurrence with
rank-truncation operator `simpOp` (Algorithm 1 `\label{alg:clenshaw}` and Appendix B
`\label{eq:qtt_clenshaw}`). -/
noncomputable def mpsThreeTermClenshawYWithSimp (simpOp : MPSState m n ℝ → MPSState m n ℝ)
    (α β γ : ℕ → ℝ) (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) (k : ℕ) : MPSState m n ℝ :=
  (mpsThreeTermClenshawAuxWithSimp simpOp α β γ d c X (d + 1 - k)).1

private lemma mpsThreeTermClenshawYWithSimp_gt (simpOp : MPSState m n ℝ → MPSState m n ℝ)
    (α β γ : ℕ → ℝ) (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) {k : ℕ} (hk : d < k) :
    mpsThreeTermClenshawYWithSimp simpOp α β γ d c X k = MPSState.constZero m n ℝ := by
  rw [mpsThreeTermClenshawYWithSimp, Nat.sub_eq_zero_of_le (by omega)]; rfl

private lemma mpsThreeTermClenshawYWithSimp_rec (simpOp : MPSState m n ℝ → MPSState m n ℝ)
    (α β γ : ℕ → ℝ) (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) {k : ℕ} (hk : k ≤ d) :
    mpsThreeTermClenshawYWithSimp simpOp α β γ d c X k =
      simpOp ((((MPSState.constOne m n ℝ).smul (c k)).add
        (((X.smul (α k)).add ((MPSState.constOne m n ℝ).smul (β k))).hadamard
          (mpsThreeTermClenshawYWithSimp simpOp α β γ d c X (k + 1)))).sub
        ((mpsThreeTermClenshawYWithSimp simpOp α β γ d c X (k + 2)).smul (γ (k + 1)))) := by
  rw [mpsThreeTermClenshawYWithSimp, show d + 1 - k = (d - k) + 1 by omega,
    mpsThreeTermClenshawAuxWithSimp, mpsThreeTermClenshawAuxWithSimp_snd,
    show d - (d - k) = k by omega, show d - k - 1 = d + 1 - (k + 2) by omega,
    show d - k = d + 1 - (k + 1) by omega]; rfl

/-- General three-term MPS Clenshaw evaluation
$\mathrm{simpOp}(c_0 \mathbf{1} + (\kappa \mathbf{X} + \mu \mathbf{1}) \odot \mathbf{Y}_1 -
\gamma_1 \mathbf{Y}_2)$ (Algorithm 1 `\label{alg:clenshaw}` lines 229--238 and Appendix B
`\label{eq:qtt_clenshaw}` lines 473--479). -/
noncomputable def mpsThreeTermClenshawEvalWithSimp (simpOp : MPSState m n ℝ → MPSState m n ℝ)
    (α β γ : ℕ → ℝ) (κ μ : ℝ) (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) : MPSState m n ℝ :=
  simpOp ((((MPSState.constOne m n ℝ).smul (c 0)).add
    (((X.smul κ).add ((MPSState.constOne m n ℝ).smul μ)).hadamard
      (mpsThreeTermClenshawYWithSimp simpOp α β γ d c X 1))).sub
    ((mpsThreeTermClenshawYWithSimp simpOp α β γ d c X 2).smul (γ 1)))

/-- Exact (untruncated) general three-term MPS Clenshaw evaluation. -/
noncomputable def mpsThreeTermClenshawEval (α β γ : ℕ → ℝ) (κ μ : ℝ) (d : ℕ) (c : ℕ → ℝ)
    (X : MPSState m n ℝ) : MPSState m n ℝ :=
  mpsThreeTermClenshawEvalWithSimp id α β γ κ μ d c X

private lemma eval_mpsThreeTermClenshawY_aux (hm : 0 < m) (α β γ : ℕ → ℝ) (d : ℕ) (c : ℕ → ℝ)
    (X : MPSState m n ℝ) (i : (p : Fin m) → Fin (n p)) :
    ∀ (j k : ℕ), d + 1 - k = j →
      (mpsThreeTermClenshawYWithSimp id α β γ d c X k).eval i =
        threeTermClenshawY α β γ d c (X.eval i) k
  | 0, k, _ => by
    rw [mpsThreeTermClenshawYWithSimp_gt id α β γ d c X (by omega), MPSState.eval_constZero hm,
      threeTermClenshawY_gt _ _ _ _ _ _ (by omega)]
  | j + 1, k, _ => by
    have hkd : k ≤ d := by omega
    rw [mpsThreeTermClenshawYWithSimp_rec id α β γ d c X hkd,
      threeTermClenshawY_rec _ _ _ _ _ _ hkd]
    simp only [id_eq, MPSState.eval_sub hm, MPSState.eval_add hm, MPSState.eval_smul hm,
      MPSState.eval_constOne, MPSState.eval_hadamard,
      eval_mpsThreeTermClenshawY_aux hm α β γ d c X i j (k + 1) (by omega),
      eval_mpsThreeTermClenshawY_aux hm α β γ d c X i (d + 1 - (k + 2)) (k + 2) rfl]
    ring

/-- Pointwise evaluation of `mpsThreeTermClenshawEval` equals scalar `threeTermClenshawEval`
($m \ge 1$). -/
@[simp, grind =] theorem eval_mpsThreeTermClenshawEval (hm : 0 < m) (α β γ : ℕ → ℝ) (κ μ : ℝ)
    (d : ℕ) (c : ℕ → ℝ) (X : MPSState m n ℝ) (i : (p : Fin m) → Fin (n p)) :
    (mpsThreeTermClenshawEval α β γ κ μ d c X).eval i =
      threeTermClenshawEval α β γ κ μ d c (X.eval i) := by
  rw [mpsThreeTermClenshawEval, mpsThreeTermClenshawEvalWithSimp, id_eq, MPSState.eval_sub hm,
    MPSState.eval_add hm, MPSState.eval_smul hm, MPSState.eval_constOne, MPSState.eval_hadamard,
    MPSState.eval_add hm, MPSState.eval_smul hm, MPSState.eval_smul hm, MPSState.eval_constOne,
    MPSState.eval_smul hm, eval_mpsThreeTermClenshawY_aux hm α β γ d c X i d 1 (by omega),
    eval_mpsThreeTermClenshawY_aux hm α β γ d c X i (d + 1 - 2) 2 rfl,
    threeTermClenshawEval_def]
  ring

/-- Pointwise evaluation of `mpsThreeTermClenshawEval` equals the truncated orthogonal polynomial
expansion $\sum_{k=0}^d c_k P_k(X_i)$ ($m \ge 1$). -/
theorem eval_mpsThreeTermClenshawEval_eq_sum (hm : 0 < m) (α β γ : ℕ → ℝ) (κ μ : ℝ) (d : ℕ)
    (c : ℕ → ℝ) (X : MPSState m n ℝ) (i : (p : Fin m) → Fin (n p)) :
    (mpsThreeTermClenshawEval α β γ κ μ d c X).eval i =
      ∑ k ∈ Finset.range (d + 1), c k * threeTermPoly α β γ κ μ (X.eval i) k := by
  rw [eval_mpsThreeTermClenshawEval hm, threeTermClenshawEval_eq_sum]

/-- Affine rescaling $\ket{\tilde{g}} = \frac{1}{b - a}(2\ket{g} - (a + b)\ket{\mathbf{I}})$
onto $[-1, 1]$ (specialization of Eq. `\label{eq:affine}` to $[a', b'] \to [-1, 1]$). -/
noncomputable def mpsAffineFrom (a b : ℝ) (G : MPSState m n ℝ) : MPSState m n ℝ :=
  ((G.smul 2).sub ((MPSState.constOne m n ℝ).smul (a + b))).smul (1 / (b - a))
theorem mpsAffineFrom_def (a b : ℝ) (G : MPSState m n ℝ) :
    mpsAffineFrom a b G =
      ((G.smul 2).sub ((MPSState.constOne m n ℝ).smul (a + b))).smul (1 / (b - a)) := by rfl
@[simp, grind =] theorem eval_mpsAffineFrom (hm : 0 < m) (a b : ℝ) (G : MPSState m n ℝ)
    (i : (p : Fin m) → Fin (n p)) :
    (mpsAffineFrom a b G).eval i = intervalAffineFrom a b (G.eval i) := by
  rw [mpsAffineFrom_def, MPSState.eval_smul hm, MPSState.eval_sub hm, MPSState.eval_smul hm,
    MPSState.eval_smul hm, MPSState.eval_constOne, intervalAffineFrom_def]; ring

/-- Algorithm 1 (`\label{alg:clenshaw}`, Eq. `\label{eq:affine}`):
Chebyshev MPS composition with rank-truncation operator `simpOp`. -/
noncomputable def mpsClenshawComposeWithSimp (simpOp : MPSState m n ℝ → MPSState m n ℝ) (a b : ℝ)
    (d : ℕ) (f : ℝ → ℝ) (G : MPSState m n ℝ) : MPSState m n ℝ :=
  mpsClenshawEvalWithSimp simpOp d
    (chebyshevGaussDCTCoeff d (fun x ↦ f (intervalAffineTo a b x))) (mpsAffineFrom a b G)
theorem mpsClenshawComposeWithSimp_def (simpOp : MPSState m n ℝ → MPSState m n ℝ) (a b : ℝ)
    (d : ℕ) (f : ℝ → ℝ) (G : MPSState m n ℝ) :
    mpsClenshawComposeWithSimp simpOp a b d f G = mpsClenshawEvalWithSimp simpOp d
      (chebyshevGaussDCTCoeff d (fun x ↦ f (intervalAffineTo a b x))) (mpsAffineFrom a b G) := by
  rfl

/-- Exact (untruncated) Algorithm 1 MPS composition $f(g(\mathbf{x}))$. -/
noncomputable def mpsClenshawCompose (a b : ℝ) (d : ℕ) (f : ℝ → ℝ) (G : MPSState m n ℝ) :
    MPSState m n ℝ := mpsClenshawComposeWithSimp id a b d f G
theorem mpsClenshawCompose_def (a b : ℝ) (d : ℕ) (f : ℝ → ℝ) (G : MPSState m n ℝ) :
    mpsClenshawCompose a b d f G = mpsClenshawComposeWithSimp id a b d f G := by rfl

/-- Evaluating `mpsClenshawCompose` produces `chebyshevGaussDCTInterpolant` on rescaled input. -/
theorem eval_mpsClenshawCompose (hm : 0 < m) (a b : ℝ) (d : ℕ) (f : ℝ → ℝ) (G : MPSState m n ℝ)
    (i : (p : Fin m) → Fin (n p)) :
    (mpsClenshawCompose a b d f G).eval i =
      chebyshevGaussDCTInterpolant d (fun x ↦ f (intervalAffineTo a b x))
        (intervalAffineFrom a b (G.eval i)) := by
  rw [mpsClenshawCompose_def, mpsClenshawComposeWithSimp_def, ← mpsClenshawEval_def,
    eval_mpsClenshawEval hm, eval_mpsAffineFrom hm, clenshawEval_eq_sum_eval_T,
    chebyshevGaussDCTInterpolant_def]

/-- Pullback of a continuous function $f$ on $[a, b]$ ($a < b$) along `intervalAffineTo a b`. -/
noncomputable def intervalPullbackContinuousMap {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun x := f (intervalAffineTo a b x.1)
  continuous_toFun := hf.comp_continuous (by simp only [intervalAffineTo_def]; fun_prop)
    (fun x ↦ (intervalAffineTo_mem_Icc_iff hab).mpr x.2)
@[simp, grind =] theorem intervalPullbackContinuousMap_apply {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (x : Set.Icc (-1 : ℝ) 1) :
    intervalPullbackContinuousMap hab hf x = f (intervalAffineTo a b x.1) := by rfl

/-- **Uniform composition error bound for Algorithm 1** (`mpsClenshawCompose`). -/
theorem abs_sub_eval_mpsClenshawCompose_le (hm : 0 < m) {a b : ℝ} (hab : a < b) (d : ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (G : MPSState m n ℝ)
    {i : (p : Fin m) → Fin (n p)} (hG : G.eval i ∈ Set.Icc a b) :
    |f (G.eval i) - (mpsClenshawCompose a b d f G).eval i| ≤
      ‖intervalPullbackContinuousMap hab hf -
        chebyshevZeroProjector d (intervalPullbackContinuousMap hab hf)‖ := by
  let x₀ : Set.Icc (-1 : ℝ) 1 :=
    ⟨intervalAffineFrom a b (G.eval i), (intervalAffineFrom_mem_Icc_iff hab).mpr hG⟩
  have hcont_to : Continuous (intervalAffineTo a b) := by
    rw [funext (intervalAffineTo_def a b)]; fun_prop
  have hf_comp : ContinuousOn (fun x ↦ f (intervalAffineTo a b x)) (Set.Icc (-1) 1) :=
    hf.comp hcont_to.continuousOn (fun _ hx ↦ (intervalAffineTo_mem_Icc_iff hab).mpr hx)
  rw [show f (G.eval i) = intervalPullbackContinuousMap hab hf x₀ by
      change f (G.eval i) = f (intervalAffineTo a b (intervalAffineFrom a b (G.eval i)))
      rw [intervalAffineTo_intervalAffineFrom hab.ne],
    eval_mpsClenshawCompose hm,
    chebyshevGaussDCTInterpolant_eq_chebyshevZeroProjector d _ hf_comp x₀]
  exact ContinuousMap.norm_coe_le_norm (intervalPullbackContinuousMap hab hf -
    chebyshevZeroProjector d (intervalPullbackContinuousMap hab hf)) x₀

/-- **$\epsilon$-perturbed uniform composition error bound for Algorithm 1**. -/
theorem abs_sub_eval_mpsClenshawComposeWithSimp_le (hm : 0 < m)
    (simpOp : MPSState m n ℝ → MPSState m n ℝ) {a b ε : ℝ} (hab : a < b) (d : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (G : MPSState m n ℝ) {i : (p : Fin m) → Fin (n p)}
    (hG : G.eval i ∈ Set.Icc a b)
    (hsimp : ∀ S : MPSState m n ℝ, |(simpOp S).eval i - S.eval i| ≤ ε) :
    |f (G.eval i) - (mpsClenshawComposeWithSimp simpOp a b d f G).eval i| ≤
      ‖intervalPullbackContinuousMap hab hf -
        chebyshevZeroProjector d (intervalPullbackContinuousMap hab hf)‖ + (d + 2 : ℝ) * ε := by
  have hX : (mpsAffineFrom a b G).eval i ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [eval_mpsAffineFrom hm]; exact (intervalAffineFrom_mem_Icc_iff hab).mpr hG
  refine (abs_sub_le _ ((mpsClenshawCompose a b d f G).eval i) _).trans
    (add_le_add (abs_sub_eval_mpsClenshawCompose_le hm hab d hf G hG) ?_)
  rw [abs_sub_comm]; exact abs_eval_mpsClenshawEvalWithSimp_sub_le hm simpOp d
    (chebyshevGaussDCTCoeff d (fun x ↦ f (intervalAffineTo a b x))) (mpsAffineFrom a b G) hsimp hX

private lemma continuousOn_of_bernstein_pullback {a b ρ : ℝ} (hab : a < b) (hρ : 1 < ρ)
    {f : ℝ → ℝ} {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f (intervalAffineTo a b x.1) : ℂ)) :
    ContinuousOn f (Set.Icc a b) := by
  have hcont_re : ContinuousOn (fun x : ℝ ↦ (F (x : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn (hF_diff.continuousOn.comp
      Complex.continuous_ofReal.continuousOn
      (fun x hx ↦ Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩))
  have hcont_from : Continuous (intervalAffineFrom a b) := by
    rw [funext (intervalAffineFrom_def a b)]; fun_prop
  refine (hcont_re.comp hcont_from.continuousOn
    (fun _ hu ↦ (intervalAffineFrom_mem_Icc_iff hab).mpr hu)).congr fun u hu ↦ ?_
  simpa [Complex.ofReal_re, intervalAffineTo_intervalAffineFrom hab.ne] using
    (congr_arg Complex.re
      (hF_ext ⟨intervalAffineFrom a b u, (intervalAffineFrom_mem_Icc_iff hab).mpr hu⟩)).symm

/-- **Bernstein-ellipse geometric convergence of MPS Clenshaw composition**. -/
theorem abs_sub_eval_mpsClenshawCompose_le_bernstein (hm : 0 < m) {a b ρ M : ℝ} (hab : a < b)
    (hρ : 1 < ρ) (d : ℕ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f (intervalAffineTo a b x.1) : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (G : MPSState m n ℝ)
    {i : (p : Fin m) → Fin (n p)} (hG : G.eval i ∈ Set.Icc a b) :
    |f (G.eval i) - (mpsClenshawCompose a b d f G).eval i| ≤
      4 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) := by
  have hf := continuousOn_of_bernstein_pullback hab hρ hF_diff hF_ext
  exact (abs_sub_eval_mpsClenshawCompose_le hm hab d hf G hG).trans
    (norm_sub_chebyshevZeroProjector_le hρ (intervalPullbackContinuousMap hab hf) hF_diff
      hF_ext hF_bound d)

/-- **$\epsilon$-perturbed Bernstein-ellipse error bound for Algorithm 1**. -/
theorem abs_sub_eval_mpsClenshawComposeWithSimp_le_bernstein (hm : 0 < m)
    (simpOp : MPSState m n ℝ → MPSState m n ℝ) {a b ρ M ε : ℝ} (hab : a < b) (hρ : 1 < ρ) (d : ℕ)
    {f : ℝ → ℝ} {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f (intervalAffineTo a b x.1) : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (G : MPSState m n ℝ)
    {i : (p : Fin m) → Fin (n p)} (hG : G.eval i ∈ Set.Icc a b)
    (hsimp : ∀ S : MPSState m n ℝ, |(simpOp S).eval i - S.eval i| ≤ ε) :
    |f (G.eval i) - (mpsClenshawComposeWithSimp simpOp a b d f G).eval i| ≤
      4 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) + (d + 2 : ℝ) * ε := by
  have hf := continuousOn_of_bernstein_pullback hab hρ hF_diff hF_ext
  exact (abs_sub_eval_mpsClenshawComposeWithSimp_le hm simpOp hab d hf G hG hsimp).trans
    (add_le_add (norm_sub_chebyshevZeroProjector_le hρ (intervalPullbackContinuousMap hab hf)
      hF_diff hF_ext hF_bound d) le_rfl)

/-- Nichomachus identity $4 \sum_{k=0}^d (k + 1)^3 = ((d + 1)(d + 2))^2$ (cf. v3 Section III.B
cost discussion, line 245). -/
theorem four_mul_sum_range_add_one_cube (d : ℕ) :
    4 * ∑ k ∈ Finset.range (d + 1), (k + 1) ^ 3 = ((d + 1) * (d + 2)) ^ 2 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Quartic bound $\sum_{k=0}^d (k + 1)^3 \le (d + 1)^4$ (cf. v3 Section III.B cost discussion,
line 245). -/
theorem sum_range_add_one_cube_le (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (k + 1) ^ 3 ≤ (d + 1) ^ 4 :=
  (Finset.sum_le_sum fun k hk ↦ Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) 3).trans
    (by simp [pow_succ'])

/-- Quintic bound $\sum_{k=0}^d (k + 1)^4 \le (d + 1)^5$ matching v3 Section III.B line 245
($\sum_{k=0}^d \mathcal{O}(n r_{\mathbf{G}} (k+1)^4) = \mathcal{O}(n r_{\mathbf{G}} d^5)$). -/
theorem sum_range_add_one_pow_four_le (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (k + 1) ^ 4 ≤ (d + 1) ^ 5 :=
  (Finset.sum_le_sum fun k hk ↦ Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) 4).trans
    (by simp [pow_succ'])

/-- Concrete non-vacuity instantiation of Algorithm 1 composing `Real.exp` with the $k$-qubit QTT
coordinate state `MPSState.ofQttPoly 2 1 k Polynomial.X` on $[0, 1]$. -/
theorem abs_exp_sub_eval_mpsClenshawCompose_qttGrid_le {k : ℕ} (hk : 0 < k) (d : ℕ)
    (s : Fin k → Fin 2) :
    |Real.exp (qttGridPoint 2 k s) -
        (mpsClenshawCompose 0 1 d Real.exp (MPSState.ofQttPoly 2 1 k Polynomial.X)).eval s| ≤
      4 * Real.exp 2 * (2 : ℝ) ^ (-(d : ℤ)) := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp ((z + 1) / 2)
  have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2) :=
    (by unfold F; fun_prop : Differentiable ℂ F).differentiableOn
  have hF_ext (x : Set.Icc (-1 : ℝ) 1) :
      F (x.1 : ℂ) = (Real.exp (intervalAffineTo 0 1 x.1) : ℂ) := by
    rw [Complex.ofReal_exp, intervalAffineTo_def]; dsimp only [F]; congr 1; push_cast; ring
  have hF_bound (w : ℂ) (hw : w ∈ Complex.bernsteinEllipse 2) : ‖F w‖ ≤ Real.exp 2 := by
    have hmem := (Complex.mem_bernsteinEllipse_iff (by norm_num : (1 : ℝ) < 2)).mp hw
    rw [show Complex.bernsteinSemiMajor 2 = 5 / 4 by rw [Complex.bernsteinSemiMajor_def]; norm_num]
      at hmem
    have hre_sq : (w.re / (5 / 4)) ^ 2 < 1 :=
      by nlinarith [sq_nonneg (w.im / Complex.bernsteinSemiMinor 2)]
    dsimp only [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]; nlinarith
  have hG : (MPSState.ofQttPoly 2 1 k Polynomial.X).eval s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [MPSState.eval_ofQttPoly 2 1 hk (by simp) s, Polynomial.eval_X]
    exact ⟨qttGridPoint_nonneg 2 k s, (qttGridPoint_lt_one (by decide) k s).le⟩
  have hb := abs_sub_eval_mpsClenshawCompose_le_bernstein hk (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) d hF_diff hF_ext hF_bound (MPSState.ofQttPoly 2 1 k Polynomial.X) hG
  rw [MPSState.eval_ofQttPoly 2 1 hk (by simp) s, Polynomial.eval_X] at hb; linarith

/-- Bernstein-ellipse error bound for composing $f(u) = \exp(-u)$ on $[0, B]$ ($0 < B$) via
`mpsClenshawCompose 0 B d (fun u ↦ Real.exp (-u)) G` (v3 Section IV.B, line 386). -/
theorem abs_exp_neg_sub_eval_mpsClenshawCompose_le {N : ℕ} {dN : Fin N → ℕ} (hN : 0 < N)
    {B : ℝ} (hB : 0 < B) (d : ℕ) (G : MPSState N dN ℝ) {i : (p : Fin N) → Fin (dN p)}
    (hG : G.eval i ∈ Set.Icc 0 B) :
    |Real.exp (-(G.eval i)) -
        (mpsClenshawCompose 0 B d (fun u ↦ Real.exp (-u)) G).eval i| ≤
      4 * Real.exp (B / 8) * (2 : ℝ) ^ (-(d : ℤ)) := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp (-(((z + 1) / 2) * (B : ℂ)))
  have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2) :=
    (by unfold F; fun_prop : Differentiable ℂ F).differentiableOn
  have hF_ext (x : Set.Icc (-1 : ℝ) 1) :
      F (x.1 : ℂ) = (Real.exp (-(intervalAffineTo 0 B x.1)) : ℂ) := by
    rw [Complex.ofReal_exp, intervalAffineTo_def]; dsimp only [F]; congr 1; push_cast; ring
  have hF_bound (w : ℂ) (hw : w ∈ Complex.bernsteinEllipse 2) : ‖F w‖ ≤ Real.exp (B / 8) := by
    have hmem := (Complex.mem_bernsteinEllipse_iff (by norm_num : (1 : ℝ) < 2)).mp hw
    rw [show Complex.bernsteinSemiMajor 2 = 5 / 4 by rw [Complex.bernsteinSemiMajor_def]; norm_num]
      at hmem
    have hre_sq : (w.re / (5 / 4)) ^ 2 < 1 :=
      by nlinarith [sq_nonneg (w.im / Complex.bernsteinSemiMinor 2)]
    have hw_re : -(5 / 4 : ℝ) < w.re := by nlinarith
    dsimp only [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.neg_re, Complex.mul_re, Complex.div_ofNat_re, Complex.add_re,
      Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  have hb := abs_sub_eval_mpsClenshawCompose_le_bernstein hN hB (by norm_num : (1 : ℝ) < 2) d
    (f := fun u ↦ Real.exp (-u)) hF_diff hF_ext hF_bound G hG
  linarith

/-- Concrete composition error bound for the v3 Section IV.B quartic model
`\label{eq:quartic_potential}` (`quarticPotentialBench`): given an `MPSState` `G` encoding
`quarticPotentialArg m lam x` on $[-1, 1]^m$ ($\lambda \ge 0$, $m \ge 1$), composing
$f(u) = \exp(-u)$ over $[0, B]$ with $B = m + \lambda \binom{m}{2}$ via `mpsClenshawCompose`
converges geometrically in the Chebyshev degree $d$ (v3 Section IV.B, line 386). -/
theorem abs_quarticPotentialBench_sub_eval_mpsClenshawCompose_le {N : ℕ} {dN : Fin N → ℕ}
    (hN : 0 < N) {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (d : ℕ)
    (G : MPSState N dN ℝ) (i : (p : Fin N) → Fin (dN p)) {x : Fin m → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) (hG : G.eval i = quarticPotentialArg m lam x) :
    let B : ℝ := (m : ℝ) + lam * ((m * (m - 1) / 2 : ℕ) : ℝ)
    |quarticPotentialBench m lam x -
        (mpsClenshawCompose 0 B d (fun u ↦ Real.exp (-u)) G).eval i| ≤
      4 * Real.exp (B / 8) * (2 : ℝ) ^ (-(d : ℤ)) := by
  intro B
  have hB : 0 < B := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : 0 ≤ lam * ((m * (m - 1) / 2 : ℕ) : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
    linarith
  have hG_mem : G.eval i ∈ Set.Icc 0 B := by
    rw [hG]; exact ⟨quarticPotentialArg_nonneg hlam x, quarticPotentialArg_le_of_mem_Icc hlam hx⟩
  rw [quarticPotentialBench_def, ← hG]
  exact abs_exp_neg_sub_eval_mpsClenshawCompose_le hN hB d G hG_mem

end ClenshawAndComposition

end Papers.arxiv_2407_09609

end
