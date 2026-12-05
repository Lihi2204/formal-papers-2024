module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kurbatov, I. V. Kurbatova, "A
   complete pair of solvents of a quadratic matrix pencil", arXiv:2405.07210 (v1),
   https://arxiv.org/abs/2405.07210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07210.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Jordan Chains, Companion Invariant Subspaces, and Solvent Conditioning

This module formalizes the Jordan-chain theory, invariant-subspace characterization of right
solvents, and conditioning analysis for quadratic matrix pencils
$L(\lambda) = \lambda^2 \mathbf{1} + \lambda B + C$ over $\mathbb{C}$ from Kurbatov and
Kurbatova (`arXiv:2405.07210v1`):

1. **Jordan chains for matrices and quadratic pencils**: prefix stability of matrix Jordan chains,
   exponential-polynomial solutions `jordanExpPoly` of $x''(t) + B x'(t) + C x(t) = 0$, the
   companion-matrix chain lift `companionChainLift` intertwining pencil Jordan chains with Jordan
   chains of $\mathcal{C}_1$, and inheritance of pencil Jordan chains from right solvents.
2. **Invariant subspaces and solvent construction**: equivalence between right solvents $X$ and
   $\mathcal{C}_1$-invariance of $\mathrm{span}\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$,
   characterization of $\mathcal{A}$-invariant subspaces as spans of Jordan chains (including
   non-maximal prefixes), construction of $X = X_2 X_1^{-1}$ when $X_1$ is invertible,
   non-representability when $X_1$ is singular, and the explicit $2 \times 2$ non-invertible
   example.
3. **Conditioning and Van Loan's inequality**: matrix condition number `condNumber`, matrix
   exponential condition number `expCondNumber`, and the lower bound
   $\nu(X, t) \ge t \lVert X \rVert$ for $t \ge 0$.

## Main declarations

* `Papers.arxiv_2405_07210.IsMatrixJordanChain.prefix`.
* `Papers.arxiv_2405_07210.jordanExpPoly`, `Papers.arxiv_2405_07210.hasDerivAt_jordanExpPoly`,
  `Papers.arxiv_2405_07210.hasDerivAt_deriv_jordanExpPoly`,
  `Papers.arxiv_2405_07210.isPencilJordanChain_iff_expPoly_solves_ode`.
* `Papers.arxiv_2405_07210.companionChainLift`,
  `Papers.arxiv_2405_07210.isPencilJordanChain_iff_companionMatrix`,
  `Papers.arxiv_2405_07210.isPencilJordanChain_of_isRightSolvent`.
* `Papers.arxiv_2405_07210.span_jordanChainPrefix_invariant`,
  `Papers.arxiv_2405_07210.invariant_iff_span_jordanChains`.
* `Papers.arxiv_2405_07210.isRightSolvent_mul_inv_of_invariant`,
  `Papers.arxiv_2405_07210.not_eq_colSpan_fromRows_one_of_not_isUnit`,
  `Papers.arxiv_2405_07210.example_X1_not_invertible`.
* `Papers.arxiv_2405_07210.condNumber`, `Papers.arxiv_2405_07210.expCondNumber`,
  `Papers.arxiv_2405_07210.vanLoan_expCondNumber_ge`.

## Source correspondence

Formalizes the Jordan-chain results at the end of Section 2 and all of Section 3 of V. G. Kurbatov
and I. V. Kurbatova, *A complete pair of solvents of a quadratic matrix pencil*,
`arXiv:2405.07210v1`, under standard Lean axioms.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_07210

section JordanChains

/-- Every non-empty prefix of a matrix Jordan chain is again a matrix Jordan chain for the same
matrix and eigenvalue. -/
theorem IsMatrixJordanChain.prefix {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} {lam₀ : ℂ} {k : ℕ} {h : Fin (k + 1) → (m → ℂ)}
    (hh : IsMatrixJordanChain A lam₀ h) {l : ℕ} (hl : l ≤ k) :
    IsMatrixJordanChain A lam₀ (fun i : Fin (l + 1) ↦ h ⟨i, by omega⟩) := by
  rw [isMatrixJordanChain_def] at hh ⊢
  exact ⟨hh.1, hh.2.1, fun i hi ↦ hh.2.2 i (by omega)⟩

/-- Exponential-polynomial function
$t \mapsto e^{\lambda_0 t} \sum_{j=0}^{i} \frac{t^{i-j}}{(i-j)!} x_j$
associated with a sequence of vectors $x_0, \dots, x_k \in \mathbb{C}^n$. -/
noncomputable def jordanExpPoly {n k : ℕ} (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (i : Fin (k + 1)) (t : ℝ) : Fin n → ℂ :=
  Complex.exp (lam₀ * (t : ℂ)) •
    ∑ j : Fin (i + 1),
      (((t : ℂ) ^ ((i : ℕ) - (j : ℕ))) / (((i : ℕ) - (j : ℕ)).factorial : ℂ)) •
        x ⟨j, by omega⟩

/-- Unfolding lemma for `jordanExpPoly`. -/
theorem jordanExpPoly_def {n k : ℕ} (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (i : Fin (k + 1)) (t : ℝ) :
    jordanExpPoly lam₀ x i t =
      Complex.exp (lam₀ * (t : ℂ)) •
        ∑ j : Fin (i + 1),
          (((t : ℂ) ^ ((i : ℕ) - (j : ℕ))) / (((i : ℕ) - (j : ℕ)).factorial : ℂ)) •
            x ⟨j, by omega⟩ := rfl

private noncomputable def jordanPoly {n k : ℕ}
    (x : Fin (k + 1) → (Fin n → ℂ)) (m : ℕ) (hm : m < k + 1) (t : ℝ) : Fin n → ℂ :=
  ∑ j : Fin (m + 1),
    (((t : ℂ) ^ (m - (j : ℕ))) / ((m - (j : ℕ)).factorial : ℂ)) • x ⟨j, by omega⟩

private lemma jordanExpPoly_eq_exp_smul_jordanPoly {n k : ℕ} (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (i : Fin (k + 1)) (t : ℝ) :
    jordanExpPoly lam₀ x i t =
      Complex.exp (lam₀ * (t : ℂ)) • jordanPoly x i.1 i.2 t := rfl

private lemma hasDerivAt_invFactorial_pow_smul {n : ℕ} (d : ℕ) (v : Fin n → ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (((s : ℂ) ^ (d + 1)) / (((d + 1).factorial : ℕ) : ℂ)) • v)
      ((((t : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ)) • v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
  have h2 := (h1.pow (d + 1)).div_const (((d + 1).factorial : ℕ) : ℂ)
  have hcoef :
      (((d + 1 : ℕ) : ℂ) * (t : ℂ) ^ ((d + 1) - 1) * 1) / (((d + 1).factorial : ℕ) : ℂ) =
        ((t : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ) := by
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hdf : ((d.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp
  rw [hcoef] at h2
  exact h2.smul_const v

private lemma hasDerivAt_jordanPoly_zero {n k : ℕ}
    (x : Fin (k + 1) → (Fin n → ℂ)) (h0 : 0 < k + 1) (t : ℝ) :
    HasDerivAt (jordanPoly x 0 h0) 0 t := by
  have hconst : jordanPoly x 0 h0 = fun _ : ℝ ↦ x ⟨0, h0⟩ := by
    ext s a
    simp [jordanPoly]
  rw [hconst]
  exact hasDerivAt_const t (x ⟨0, h0⟩)

private lemma hasDerivAt_jordanPoly_succ {n k : ℕ}
    (x : Fin (k + 1) → (Fin n → ℂ)) (r : ℕ) (hr1 : r + 1 < k + 1) (t : ℝ) :
    HasDerivAt (jordanPoly x (r + 1) hr1) (jordanPoly x r (by omega) t) t := by
  have hsplit : jordanPoly x (r + 1) hr1 = fun s : ℝ ↦
      (∑ j : Fin (r + 1),
        (((s : ℂ) ^ ((r - (j : ℕ)) + 1)) /
          ((((r - (j : ℕ)) + 1).factorial : ℕ) : ℂ)) • x ⟨j, by omega⟩ : Fin n → ℂ) +
      x ⟨r + 1, hr1⟩ := by
    funext s
    rw [jordanPoly, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjr : (j : ℕ) < r + 1 := j.isLt
    have hsub : r + 1 - (j : ℕ) = (r - (j : ℕ)) + 1 := by omega
    rw [hsub]
  rw [hsplit]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ j : Fin (r + 1),
        (((s : ℂ) ^ ((r - (j : ℕ)) + 1)) /
          ((((r - (j : ℕ)) + 1).factorial : ℕ) : ℂ)) • x ⟨j, by omega⟩)
      (jordanPoly x r (by omega) t) t := by
    simpa [jordanPoly] using HasDerivAt.fun_sum fun (j : Fin (r + 1)) _ ↦
      hasDerivAt_invFactorial_pow_smul (r - (j : ℕ)) (x ⟨j, by omega⟩) t
  have hadd := hsum.add (hasDerivAt_const t (x ⟨r + 1, hr1⟩))
  rw [add_zero] at hadd
  exact hadd

/-- First derivative of `jordanExpPoly lam₀ x ⟨0, _⟩` at `t : ℝ`. -/
theorem hasDerivAt_jordanExpPoly_zero {n k : ℕ} (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (t : ℝ) :
    HasDerivAt (jordanExpPoly lam₀ x ⟨0, Nat.zero_lt_succ k⟩)
      (lam₀ • jordanExpPoly lam₀ x ⟨0, Nat.zero_lt_succ k⟩ t) t := by
  have heq : jordanExpPoly lam₀ x ⟨0, Nat.zero_lt_succ k⟩ =
      fun s : ℝ ↦ Complex.exp (lam₀ * (s : ℂ)) • jordanPoly x 0 (Nat.zero_lt_succ k) s := by
    funext s
    exact jordanExpPoly_eq_exp_smul_jordanPoly lam₀ x ⟨0, Nat.zero_lt_succ k⟩ s
  rw [heq]
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam₀ * (s : ℂ)))
      (Complex.exp (lam₀ * (t : ℂ)) * lam₀) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ lam₀ * (s : ℂ)) lam₀ t := by
      simpa using h1.const_mul lam₀
    exact (Complex.hasDerivAt_exp (lam₀ * (t : ℂ))).comp t hlin
  have hmul := hexp.smul (hasDerivAt_jordanPoly_zero x (Nat.zero_lt_succ k) t)
  convert hmul using 1
  rw [smul_zero, zero_add, mul_comm, smul_smul]

/-- First derivative of `jordanExpPoly lam₀ x ⟨m + 1, _⟩` at `t : ℝ`. -/
theorem hasDerivAt_jordanExpPoly_succ {n k : ℕ} (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (m : ℕ) (hm : m < k) (t : ℝ) :
    HasDerivAt (jordanExpPoly lam₀ x ⟨m + 1, Nat.succ_lt_succ hm⟩)
      (lam₀ • jordanExpPoly lam₀ x ⟨m + 1, Nat.succ_lt_succ hm⟩ t +
        jordanExpPoly lam₀ x ⟨m, Nat.lt_succ_of_lt hm⟩ t) t := by
  have heq : jordanExpPoly lam₀ x ⟨m + 1, Nat.succ_lt_succ hm⟩ =
      fun s : ℝ ↦ Complex.exp (lam₀ * (s : ℂ)) •
        jordanPoly x (m + 1) (Nat.succ_lt_succ hm) s := by
    funext s
    exact jordanExpPoly_eq_exp_smul_jordanPoly lam₀ x ⟨m + 1, Nat.succ_lt_succ hm⟩ s
  rw [heq]
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam₀ * (s : ℂ)))
      (Complex.exp (lam₀ * (t : ℂ)) * lam₀) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ lam₀ * (s : ℂ)) lam₀ t := by
      simpa using h1.const_mul lam₀
    exact (Complex.hasDerivAt_exp (lam₀ * (t : ℂ))).comp t hlin
  have hmul := hexp.smul (hasDerivAt_jordanPoly_succ x m (Nat.succ_lt_succ hm) t)
  have hderiv_eq :
      Complex.exp (lam₀ * (t : ℂ)) • jordanPoly x m (Nat.lt_succ_of_lt hm) t +
        (Complex.exp (lam₀ * (t : ℂ)) * lam₀) • jordanPoly x (m + 1) (Nat.succ_lt_succ hm) t =
      lam₀ • jordanExpPoly lam₀ x ⟨m + 1, Nat.succ_lt_succ hm⟩ t +
        jordanExpPoly lam₀ x ⟨m, Nat.lt_succ_of_lt hm⟩ t := by
    rw [jordanExpPoly_eq_exp_smul_jordanPoly, jordanExpPoly_eq_exp_smul_jordanPoly,
      smul_smul, mul_comm lam₀ (Complex.exp _), add_comm]
  exact hderiv_eq ▸ hmul

/-- Uniform first derivative of `jordanExpPoly lam₀ x i` at `t : ℝ`. -/
theorem hasDerivAt_jordanExpPoly {n k : ℕ} (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (i : Fin (k + 1)) (t : ℝ) :
    HasDerivAt (jordanExpPoly lam₀ x i)
      (lam₀ • jordanExpPoly lam₀ x i t +
        if _ : 0 < (i : ℕ) then jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ t else 0) t := by
  rcases i with ⟨_ | m, hi⟩
  · simpa using hasDerivAt_jordanExpPoly_zero lam₀ x t
  · simpa using hasDerivAt_jordanExpPoly_succ lam₀ x m (Nat.lt_of_succ_lt_succ hi) t

/-- Uniform second derivative of `jordanExpPoly lam₀ x i` at `t : ℝ`. -/
theorem hasDerivAt_deriv_jordanExpPoly {n k : ℕ} (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (i : Fin (k + 1)) (t : ℝ) :
    HasDerivAt (deriv (jordanExpPoly lam₀ x i))
      (lam₀ ^ 2 • jordanExpPoly lam₀ x i t +
        (2 * lam₀) • (if _ : 0 < (i : ℕ) then
          jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ t else 0) +
        (if _ : 1 < (i : ℕ) then
          jordanExpPoly lam₀ x ⟨(i : ℕ) - 2, by omega⟩ t else 0)) t := by
  have hderiv_eq : deriv (jordanExpPoly lam₀ x i) =
      (fun s : ℝ ↦ lam₀ • jordanExpPoly lam₀ x i s) +
      (fun s : ℝ ↦ if _ : 0 < (i : ℕ) then
        jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ s else 0) := by
    ext s a
    exact congrFun (hasDerivAt_jordanExpPoly lam₀ x i s).deriv a
  rw [hderiv_eq]
  have h1 := (hasDerivAt_jordanExpPoly lam₀ x i t).const_smul lam₀
  have h2 : HasDerivAt
      (fun s : ℝ ↦ if _ : 0 < (i : ℕ) then
        jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ s else 0)
      (lam₀ • (if _ : 0 < (i : ℕ) then
          jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ t else 0) +
        (if _ : 1 < (i : ℕ) then
          jordanExpPoly lam₀ x ⟨(i : ℕ) - 2, by omega⟩ t else 0)) t := by
    rcases i with ⟨_ | m, hi⟩
    · simpa using hasDerivAt_const t (0 : Fin n → ℂ)
    · have hprev := hasDerivAt_jordanExpPoly lam₀ x ⟨m, by omega⟩ t
      have hcond : (0 < m) ↔ (1 < m + 1) := by omega
      have hfn : (fun s : ℝ ↦ if _ : 0 < m + 1 then
          jordanExpPoly lam₀ x ⟨(m + 1) - 1, by omega⟩ s else 0) =
          jordanExpPoly lam₀ x ⟨m, by omega⟩ := by
        funext s
        rw [dite_eq_left (Nat.zero_lt_succ m)]
        rfl
      have hval :
          (lam₀ • (if _ : 0 < m + 1 then
              jordanExpPoly lam₀ x ⟨(m + 1) - 1, by omega⟩ t else 0) +
            if _ : 1 < m + 1 then
              jordanExpPoly lam₀ x ⟨(m + 1) - 2, by omega⟩ t else 0) =
          lam₀ • jordanExpPoly lam₀ x ⟨m, by omega⟩ t +
            if _ : 0 < m then jordanExpPoly lam₀ x ⟨m - 1, by omega⟩ t else 0 := by
        rw [dite_eq_left (Nat.zero_lt_succ m)]
        by_cases hm0 : 0 < m
        · have hm1 : 1 < m + 1 := hcond.mp hm0
          rw [dite_eq_left hm1, dite_eq_left hm0]
          rfl
        · have hm1 : ¬(1 < m + 1) := mt hcond.mpr hm0
          rw [dite_eq_right (fun h ↦ False.elim (hm1 h)),
            dite_eq_right (fun h ↦ False.elim (hm0 h))]
          rfl
      rw [hfn, hval]
      exact hprev
  convert h1.add h2 using 1
  rw [smul_add, smul_smul, ← sq]
  have h2lam : (2 * lam₀) •
      (if _ : 0 < (i : ℕ) then jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ t else 0) =
      lam₀ • (if _ : 0 < (i : ℕ) then jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ t else 0) +
      lam₀ • (if _ : 0 < (i : ℕ) then
        jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ t else 0) := by
    rw [← add_smul, two_mul]
  rw [h2lam]
  abel

private def pencilChainResidual {n k : ℕ}
    (B C : Matrix (Fin n) (Fin n) ℂ) (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (j : ℕ) : Fin n → ℂ :=
  if hj : j < k + 1 then
    Matrix.mulVec (quadPencil B C lam₀) (x ⟨j, hj⟩) +
      (if _ : 0 < j then
         Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B)
           (x ⟨j - 1, by omega⟩)
       else 0) +
      (if _ : 1 < j then x ⟨j - 2, by omega⟩ else 0)
  else 0

private lemma sum_range_shift_one {n : ℕ} (c : ℕ → ℂ) (g : ℕ → (Fin n → ℂ)) (m : ℕ) :
    (if _ : 0 < m then ∑ j ∈ Finset.range m, c ((m - 1) - j) • g j else 0) =
      ∑ j ∈ Finset.range (m + 1),
        c (m - j) • (if _ : 0 < j then g (j - 1) else 0) := by
  cases m with
  | zero => simp
  | succ r =>
    rw [dite_eq_left (Nat.zero_lt_succ r)]
    symm
    rw [Finset.sum_range_succ']
    simp

private lemma sum_range_shift_two {n : ℕ} (c : ℕ → ℂ) (g : ℕ → (Fin n → ℂ)) (m : ℕ) :
    (if _ : 1 < m then ∑ j ∈ Finset.range (m - 1), c ((m - 2) - j) • g j else 0) =
      ∑ j ∈ Finset.range (m + 1),
        c (m - j) • (if _ : 1 < j then g (j - 2) else 0) := by
  rcases m with _ | _ | r
  · simp
  · simp [Finset.sum_range_succ]
  · rw [dite_eq_left (by omega)]
    symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp

private lemma ode_jordanExpPoly_eq_sum_residual {n k : ℕ}
    (B C : Matrix (Fin n) (Fin n) ℂ) (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (i : Fin (k + 1)) (t : ℝ) :
    deriv (deriv (jordanExpPoly lam₀ x i)) t +
      Matrix.mulVec B (deriv (jordanExpPoly lam₀ x i) t) +
      Matrix.mulVec C (jordanExpPoly lam₀ x i t) =
      Complex.exp (lam₀ * (t : ℂ)) •
        ∑ j ∈ Finset.range ((i : ℕ) + 1),
          (((t : ℂ) ^ ((i : ℕ) - j)) / (((i : ℕ) - j).factorial : ℂ)) •
            pencilChainResidual B C lam₀ x j := by
  rw [(hasDerivAt_deriv_jordanExpPoly lam₀ x i t).deriv,
    (hasDerivAt_jordanExpPoly lam₀ x i t).deriv]
  set e : ℂ := Complex.exp (lam₀ * (t : ℂ))
  let u : ℕ → (Fin n → ℂ) := fun m ↦
    if hm : m < k + 1 then jordanPoly x m hm t else 0
  have hu_eq : ∀ (m : ℕ) (hm : m < k + 1),
      jordanExpPoly lam₀ x ⟨m, hm⟩ t = e • u m := fun m hm ↦ by
    rw [jordanExpPoly_eq_exp_smul_jordanPoly]
    dsimp only [u]
    rw [dite_eq_left hm]
  have hu0 : jordanExpPoly lam₀ x i t = e • u i.1 := by
    simpa using hu_eq i.1 i.2
  have hu1 : (if _ : 0 < (i : ℕ) then
      jordanExpPoly lam₀ x ⟨(i : ℕ) - 1, by omega⟩ t else 0) =
      e • (if _ : 0 < (i : ℕ) then u ((i : ℕ) - 1) else 0) := by
    split_ifs with h
    · exact hu_eq ((i : ℕ) - 1) (by omega)
    · rw [smul_zero]
  have hu2 : (if _ : 1 < (i : ℕ) then
      jordanExpPoly lam₀ x ⟨(i : ℕ) - 2, by omega⟩ t else 0) =
      e • (if _ : 1 < (i : ℕ) then u ((i : ℕ) - 2) else 0) := by
    split_ifs with h
    · exact hu_eq ((i : ℕ) - 2) (by omega)
    · rw [smul_zero]
  rw [hu0, hu1, hu2, Matrix.mulVec_add]
  simp only [Matrix.mulVec_smul]
  have hfactor :
      (lam₀ ^ 2 • (e • u i.1) +
        (2 * lam₀) • (e • if _ : 0 < (i : ℕ) then u (i.1 - 1) else 0) +
        e • if _ : 1 < (i : ℕ) then u (i.1 - 2) else 0) +
      (lam₀ • (e • Matrix.mulVec B (u i.1)) +
        e • Matrix.mulVec B (if _ : 0 < (i : ℕ) then u (i.1 - 1) else 0)) +
      e • Matrix.mulVec C (u i.1) =
      e • (Matrix.mulVec (quadPencil B C lam₀) (u i.1) +
        (if _ : 0 < (i : ℕ) then
          Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (u (i.1 - 1))
        else 0) +
        (if _ : 1 < (i : ℕ) then u (i.1 - 2) else 0)) := by
    simp only [quadPencil_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext a
    split_ifs <;> simp <;> ring
  rw [hfactor]
  congr 1
  let c : ℕ → ℂ := fun d ↦ ((t : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ)
  let xExt : ℕ → (Fin n → ℂ) := fun j ↦ if hj : j < k + 1 then x ⟨j, hj⟩ else 0
  have hu_sum : ∀ (m : ℕ) (hm : m < k + 1),
      u m = ∑ j ∈ Finset.range (m + 1), c (m - j) • xExt j := by
    intro m hm
    dsimp only [u]
    rw [dite_eq_left hm, jordanPoly]
    have hcongr : (∑ j : Fin (m + 1),
        (((t : ℂ) ^ (m - (j : ℕ))) / ((m - (j : ℕ)).factorial : ℂ)) • x ⟨j, by omega⟩) =
        ∑ j : Fin (m + 1), c (m - (j : ℕ)) • xExt (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj' : (j : ℕ) < k + 1 := by omega
      dsimp only [c, xExt]
      rw [dite_eq_left hj']
    exact hcongr.trans (Fin.sum_univ_eq_sum_range (fun k ↦ c (m - k) • xExt k) (m + 1))
  have hs0 : Matrix.mulVec (quadPencil B C lam₀) (u i.1) =
      ∑ j ∈ Finset.range (i.1 + 1),
        c (i.1 - j) • Matrix.mulVec (quadPencil B C lam₀) (xExt j) := by
    rw [hu_sum i.1 i.2, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
  have hs1 : (if _ : 0 < (i : ℕ) then
      Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (u (i.1 - 1)) else 0) =
      ∑ j ∈ Finset.range (i.1 + 1), c (i.1 - j) •
        (if _ : 0 < j then
          Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (xExt (j - 1))
        else 0) := by
    have hmul : ∀ (m : ℕ) (_ : m < k + 1),
        Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (u m) =
        ∑ j ∈ Finset.range (m + 1), c (m - j) •
          Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (xExt j) := by
      intro m hm
      rw [hu_sum m hm, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
    have hsplit : (if _ : 0 < (i : ℕ) then
        Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (u (i.1 - 1)) else 0) =
        if _ : 0 < (i : ℕ) then ∑ j ∈ Finset.range i.1, c ((i.1 - 1) - j) •
          Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (xExt j) else 0 := by
      split_ifs with h
      · rw [hmul (i.1 - 1) (by omega), Nat.sub_add_cancel h]
      · rfl
    rw [hsplit]
    exact sum_range_shift_one c
      (fun j ↦ Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (xExt j)) i.1
  have hs2 : (if _ : 1 < (i : ℕ) then u (i.1 - 2) else 0) =
      ∑ j ∈ Finset.range (i.1 + 1), c (i.1 - j) • (if _ : 1 < j then xExt (j - 2) else 0) := by
    have hsplit : (if _ : 1 < (i : ℕ) then u (i.1 - 2) else 0) =
        if _ : 1 < (i : ℕ) then ∑ j ∈ Finset.range (i.1 - 1), c ((i.1 - 2) - j) • xExt j
        else 0 := by
      split_ifs with h
      · rw [hu_sum (i.1 - 2) (by omega), show i.1 - 2 + 1 = i.1 - 1 by omega]
      · rfl
    rw [hsplit]
    exact sum_range_shift_two c xExt i.1
  rw [hs0, hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < k + 1 := by have := Finset.mem_range.mp hj; omega
  rw [← smul_add, ← smul_add]
  congr 1
  dsimp only [pencilChainResidual]
  rw [dite_eq_left hj']
  have hx0 : xExt j = x ⟨j, hj'⟩ := dite_eq_left hj'
  rw [hx0]
  congr 1
  · congr 1
    by_cases h0 : 0 < j
    · rw [dite_eq_left h0, dite_eq_left h0]
      have hx1 : xExt (j - 1) = x ⟨j - 1, by omega⟩ := dite_eq_left (by omega)
      rw [hx1]
    · rw [dite_eq_right (fun h ↦ False.elim (h0 h)), dite_eq_right (fun h ↦ False.elim (h0 h))]
  · by_cases h1 : 1 < j
    · rw [dite_eq_left h1, dite_eq_left h1]
      exact dite_eq_left (by omega)
    · rw [dite_eq_right (fun h ↦ False.elim (h1 h)), dite_eq_right (fun h ↦ False.elim (h1 h))]

/-- Exponential-polynomial characterization of pencil Jordan chains: for $x_0 \neq 0$,
$(x_0, \dots, x_k)$ is a Jordan chain of $L(\lambda)$ corresponding to $\lambda_0$ if and only
if every exponential-polynomial function `jordanExpPoly lam₀ x i` solves the homogeneous
second-order linear differential equation $u''(t) + B u'(t) + C u(t) = 0$ on $\mathbb{R}$. -/
theorem isPencilJordanChain_iff_expPoly_solves_ode {n k : ℕ}
    (B C : Matrix (Fin n) (Fin n) ℂ) (lam₀ : ℂ)
    (x : Fin (k + 1) → (Fin n → ℂ)) (hx₀ : x ⟨0, Nat.zero_lt_succ k⟩ ≠ 0) :
    IsPencilJordanChain B C lam₀ x ↔
      ∀ (i : Fin (k + 1)) (t : ℝ),
        deriv (deriv (jordanExpPoly lam₀ x i)) t +
          Matrix.mulVec B (deriv (jordanExpPoly lam₀ x i) t) +
          Matrix.mulVec C (jordanExpPoly lam₀ x i t) = 0 := by
  constructor
  · intro hx i t
    rw [ode_jordanExpPoly_eq_sum_residual]
    have hzero : ∑ j ∈ Finset.range ((i : ℕ) + 1),
        (((t : ℂ) ^ ((i : ℕ) - j)) / (((i : ℕ) - j).factorial : ℂ)) •
          pencilChainResidual B C lam₀ x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j < k + 1 := by have := Finset.mem_range.mp hj; omega
      have hres : pencilChainResidual B C lam₀ x j = 0 := by
        simpa [pencilChainResidual, hj'] using (isPencilJordanChain_def B C lam₀ x).mp hx |>.2 j hj'
      rw [hres, smul_zero]
    rw [hzero, smul_zero]
  · intro hode
    rw [isPencilJordanChain_def]
    refine ⟨hx₀, fun j hj ↦ ?_⟩
    have h0 := hode ⟨j, hj⟩ 0
    rw [ode_jordanExpPoly_eq_sum_residual] at h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h0
    rw [Finset.sum_range_succ] at h0
    have hprev : ∑ m ∈ Finset.range j,
        (((0 : ℂ) ^ (j - m)) / (((j - m).factorial : ℕ) : ℂ)) •
          pencilChainResidual B C lam₀ x m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj : m < j := Finset.mem_range.mp hm
      have hne : j - m ≠ 0 := by omega
      rw [zero_pow hne, zero_div, zero_smul]
    rw [hprev, zero_add, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_smul] at h0
    simpa [pencilChainResidual, hj] using h0

/-- Lift of a sequence $x_0, \dots, x_k \in \mathbb{C}^n$ to $\mathbb{C}^{2n}$ associated with
$\lambda_0 \in \mathbb{C}$:
$h_0 = \begin{pmatrix} x_0 \\ \lambda_0 x_0 \end{pmatrix}$ and
$h_i = \begin{pmatrix} x_i \\ \lambda_0 x_i + x_{i-1} \end{pmatrix}$ for $1 \le i \le k$. -/
def companionChainLift {n k : ℕ} (lam₀ : ℂ) (x : Fin (k + 1) → (Fin n → ℂ)) :
    Fin (k + 1) → (Fin n ⊕ Fin n → ℂ)
  | ⟨0, hk⟩ => Sum.elim (x ⟨0, hk⟩) (lam₀ • x ⟨0, hk⟩)
  | ⟨i + 1, hk⟩ =>
      Sum.elim (x ⟨i + 1, hk⟩) (lam₀ • x ⟨i + 1, hk⟩ + x ⟨i, Nat.lt_of_succ_lt hk⟩)

/-- Value of `companionChainLift` at index `0`. -/
@[simp]
theorem companionChainLift_zero {n k : ℕ} (lam₀ : ℂ) (x : Fin (k + 1) → (Fin n → ℂ)) :
    companionChainLift lam₀ x 0 = Sum.elim (x 0) (lam₀ • x 0) := rfl

/-- Value of `companionChainLift` at a successor index `i + 1`. -/
@[simp]
theorem companionChainLift_succ {n k : ℕ} (lam₀ : ℂ) (x : Fin (k + 1) → (Fin n → ℂ))
    (i : ℕ) (hi : i < k) :
    companionChainLift lam₀ x ⟨i + 1, Nat.succ_lt_succ hi⟩ =
      Sum.elim (x ⟨i + 1, Nat.succ_lt_succ hi⟩)
        (lam₀ • x ⟨i + 1, Nat.succ_lt_succ hi⟩ + x ⟨i, Nat.lt_succ_of_lt hi⟩) := rfl

/-- Uniform unfolding lemma for `companionChainLift`. -/
theorem companionChainLift_def {n k : ℕ} (lam₀ : ℂ) (x : Fin (k + 1) → (Fin n → ℂ))
    (i : Fin (k + 1)) :
    companionChainLift lam₀ x i =
      Sum.elim (x i)
        (lam₀ • x i + if _ : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0) := by
  rcases i with ⟨_ | m, hi⟩
  · dsimp only [companionChainLift]
    simp
  · dsimp only [companionChainLift]
    simp

private lemma companionMatrix_mulVec_sumElim {n : ℕ}
    (B C : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    Matrix.mulVec (companionMatrix B C) (Sum.elim u v) =
      Sum.elim v (-(Matrix.mulVec C u) - Matrix.mulVec B v) := by
  rw [companionMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp [Matrix.neg_mulVec, sub_eq_add_neg]

private lemma sumElim_eq_zero_iff {n : ℕ} (u v : Fin n → ℂ) :
    Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩
    ext (i | i) <;> rfl

private lemma sumElim_eq_iff {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → ℂ) :
    Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A sequence $x_0, \dots, x_k \in \mathbb{C}^n$ is a Jordan chain for the quadratic pencil
$L(\lambda)$ corresponding to $\lambda_0$ if and only if its companion lift `companionChainLift`
is a Jordan chain for the companion matrix $\mathcal{C}_1$ corresponding to $\lambda_0$. -/
theorem isPencilJordanChain_iff_companionMatrix {n k : ℕ}
    (B C : Matrix (Fin n) (Fin n) ℂ) (lam₀ : ℂ) (x : Fin (k + 1) → (Fin n → ℂ)) :
    IsPencilJordanChain B C lam₀ x ↔
      IsMatrixJordanChain (companionMatrix B C) lam₀ (companionChainLift lam₀ x) := by
  rw [isPencilJordanChain_def, isMatrixJordanChain_def]
  have h0fin : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
  have hne : companionChainLift lam₀ x ⟨0, Nat.zero_lt_succ k⟩ ≠ 0 ↔
      x ⟨0, Nat.zero_lt_succ k⟩ ≠ 0 := by
    rw [h0fin, companionChainLift_zero, ne_eq, sumElim_eq_zero_iff]
    constructor
    · intro h hx
      exact h ⟨hx, by rw [hx, smul_zero]⟩
    · rintro h ⟨hx, _⟩
      exact h hx
  have heq0 :
      Matrix.mulVec (companionMatrix B C) (companionChainLift lam₀ x ⟨0, Nat.zero_lt_succ k⟩) =
        lam₀ • companionChainLift lam₀ x ⟨0, Nat.zero_lt_succ k⟩ ↔
      Matrix.mulVec (quadPencil B C lam₀) (x ⟨0, Nat.zero_lt_succ k⟩) +
        (if _ : 0 < (0 : ℕ) then
           Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B)
             (x ⟨0 - 1, by omega⟩)
         else 0) +
        (if _ : 1 < (0 : ℕ) then x ⟨0 - 2, by omega⟩ else 0) = 0 := by
    rw [h0fin, companionChainLift_zero, companionMatrix_mulVec_sumElim]
    have hsmul : lam₀ • Sum.elim (x 0) (lam₀ • x 0) =
        Sum.elim (lam₀ • x 0) (lam₀ • (lam₀ • x 0)) := by
      ext (i | i) <;> rfl
    rw [hsmul, sumElim_eq_iff, and_iff_right rfl, ← h0fin]
    have h01 : ¬(1 < (0 : ℕ)) := by omega
    simp only [lt_self_iff_false, h01, ↓reduceDIte, add_zero, quadPencil_def, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
    constructor
    · intro h
      have h' : -(Matrix.mulVec C (x ⟨0, Nat.zero_lt_succ k⟩)) -
          lam₀ • Matrix.mulVec B (x ⟨0, Nat.zero_lt_succ k⟩) =
          lam₀ • lam₀ • x ⟨0, Nat.zero_lt_succ k⟩ := h
      ext a
      have ha := congrFun h' a
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at ha ⊢
      linear_combination -ha
    · intro h
      ext a
      have ha := congrFun h a
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at ha ⊢
      linear_combination -ha
  have heq_succ : ∀ i : ℕ, (hi : i < k) →
      (Matrix.mulVec (companionMatrix B C)
        (companionChainLift lam₀ x ⟨i + 1, Nat.succ_lt_succ hi⟩) =
        lam₀ • companionChainLift lam₀ x ⟨i + 1, Nat.succ_lt_succ hi⟩ +
          companionChainLift lam₀ x ⟨i, Nat.lt_succ_of_lt hi⟩ ↔
      Matrix.mulVec (quadPencil B C lam₀) (x ⟨i + 1, Nat.succ_lt_succ hi⟩) +
        (if _ : 0 < i + 1 then
           Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B)
             (x ⟨(i + 1) - 1, by omega⟩)
         else 0) +
        (if _ : 1 < i + 1 then x ⟨(i + 1) - 2, by omega⟩ else 0) = 0) := by
    intro i hi
    rw [companionChainLift_succ lam₀ x i hi,
      companionChainLift_def lam₀ x ⟨i, Nat.lt_succ_of_lt hi⟩,
      companionMatrix_mulVec_sumElim]
    have hrhs :
        lam₀ • Sum.elim (x ⟨i + 1, Nat.succ_lt_succ hi⟩)
            (lam₀ • x ⟨i + 1, Nat.succ_lt_succ hi⟩ + x ⟨i, Nat.lt_succ_of_lt hi⟩) +
          Sum.elim (x ⟨i, Nat.lt_succ_of_lt hi⟩)
            (lam₀ • x ⟨i, Nat.lt_succ_of_lt hi⟩ +
              if _ : 0 < i then x ⟨i - 1, by omega⟩ else 0) =
        Sum.elim (lam₀ • x ⟨i + 1, Nat.succ_lt_succ hi⟩ + x ⟨i, Nat.lt_succ_of_lt hi⟩)
          (lam₀ • (lam₀ • x ⟨i + 1, Nat.succ_lt_succ hi⟩ + x ⟨i, Nat.lt_succ_of_lt hi⟩) +
            (lam₀ • x ⟨i, Nat.lt_succ_of_lt hi⟩ +
              if _ : 0 < i then x ⟨i - 1, by omega⟩ else 0)) := by
      ext (a | a) <;> rfl
    rw [hrhs, sumElim_eq_iff, and_iff_right rfl]
    have h0 : 0 < i + 1 := Nat.zero_lt_succ i
    have h1 : (1 < i + 1) ↔ (0 < i) := by omega
    simp only [h0, ↓reduceDIte, Nat.add_sub_cancel, h1, quadPencil_def, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sq, Matrix.mulVec_add, Matrix.mulVec_smul]
    set x1 := x ⟨i + 1, Nat.succ_lt_succ hi⟩
    set x0 := x ⟨i, Nat.lt_succ_of_lt hi⟩
    set xm := if _ : 0 < i then x ⟨i - 1, by omega⟩ else 0
    have hxm : (if _ : 0 < i then x ⟨(i + 1) - 2, by omega⟩ else 0) = xm := rfl
    rw [hxm]
    constructor
    · intro h
      ext a
      have ha := congrFun h a
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at ha ⊢
      linear_combination -ha
    · intro h
      ext a
      have ha := congrFun h a
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at ha ⊢
      linear_combination -ha
  refine ⟨fun ⟨hx0, hfor⟩ ↦ ⟨hne.mpr hx0, heq0.mpr (hfor 0 (Nat.zero_lt_succ k)), fun i hi ↦
    (heq_succ i hi).mpr (hfor (i + 1) (Nat.succ_lt_succ hi))⟩, ?_⟩
  rintro ⟨hc0, hc_zero, hc_succ⟩
  refine ⟨hne.mp hc0, fun i hi ↦ ?_⟩
  cases i with
  | zero => exact heq0.mp hc_zero
  | succ m =>
    have hm : m < k := Nat.lt_of_succ_lt_succ hi
    exact (heq_succ m hm).mp (hc_succ m hm)

/-- Every Jordan chain of a right solvent $X$ of $L(\lambda)$ corresponding to $\lambda_0$ is
also a Jordan chain of the quadratic pencil $L(\lambda)$ corresponding to $\lambda_0$. -/
theorem isPencilJordanChain_of_isRightSolvent {n k : ℕ}
    (B C X : Matrix (Fin n) (Fin n) ℂ) (lam₀ : ℂ) (x : Fin (k + 1) → (Fin n → ℂ))
    (hX : IsRightSolvent B C X) (hx : IsMatrixJordanChain X lam₀ x) :
    IsPencilJordanChain B C lam₀ x := by
  rw [isMatrixJordanChain_def] at hx
  rw [isPencilJordanChain_def]
  refine ⟨hx.1, fun i hi ↦ ?_⟩
  have hfac := (isFactorization_neg_add_of_isRightSolvent hX).1 lam₀
  have hsub : ∀ j : ℕ, (hj : j < k + 1) →
      Matrix.mulVec (lam₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - X) (x ⟨j, hj⟩) =
        -(if _ : 0 < j then x ⟨j - 1, by omega⟩ else 0) := by
    intro j hj
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    cases j with
    | zero =>
      simp only [lt_self_iff_false, ↓reduceDIte, neg_zero]
      rw [hx.2.1, sub_self]
    | succ m =>
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hx.2.2 m (Nat.lt_of_succ_lt_succ hj)]
      abel
  rw [hfac, ← Matrix.mulVec_mulVec, hsub i hi]
  cases i with
  | zero =>
    have h01 : ¬(1 < (0 : ℕ)) := by omega
    simp only [lt_self_iff_false, h01, ↓reduceDIte, neg_zero, Matrix.mulVec_zero, add_zero]
  | succ m =>
    have h0 : 0 < m + 1 := Nat.zero_lt_succ m
    have h1 : (1 < m + 1) ↔ (0 < m) := by omega
    simp only [h0, ↓reduceDIte, Nat.add_sub_cancel, h1]
    have hcomb :
        Matrix.mulVec (lam₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - (-X - B)) (-(x ⟨m, by omega⟩)) +
          Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B) (x ⟨m, by omega⟩) =
          Matrix.mulVec (lam₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - X) (x ⟨m, by omega⟩) := by
      ext a
      simp only [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcomb, hsub m (by omega)]
    split_ifs <;> simp

end JordanChains

section InvariantSubspacesAndSolvents

private lemma sum_mul_piSingle {n : ℕ} (f : Fin n → ℂ) (j : Fin n) :
    (∑ x : Fin n, f x * (Pi.single j (1 : ℂ) : Fin n → ℂ) x) = f j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    simp [Pi.single_eq_of_ne hx]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma isRightSolvent_iff_invariant_colSpan {n : ℕ}
    (B C X : Matrix (Fin n) (Fin n) ℂ) :
    IsRightSolvent B C X ↔
      ∀ v ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X),
        Matrix.mulVec (companionMatrix B C) v ∈
          colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) := by
  have hcomp : companionMatrix B C * Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X =
      Matrix.fromRows X (-C - B * X) := by
    rw [companionMatrix_def, Matrix.fromBlocks_mul_fromRows]
    congr 1
    · simp
    · simp [sub_eq_add_neg]
  constructor
  · intro hX v hv
    rw [isRightSolvent_def] at hX
    rw [mem_colSpan_iff] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    refine ⟨Matrix.mulVec X c, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.fromRows_mul, Matrix.one_mul, hcomp]
    have hbot : -C - B * X = X * X := by
      calc
        -C - B * X = (X ^ 2 + B * X + C) - C - B * X := by rw [hX]; abel
        _ = X ^ 2 := by abel
        _ = X * X := sq X
    rw [hbot]
  · intro hinv
    have hcol : ∀ j : Fin n, ∃ q : Fin n → ℂ,
        Matrix.mulVec (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) q =
          Matrix.mulVec (companionMatrix B C *
            Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) (Pi.single j 1) := by
      intro j
      have hj_mem : Matrix.mulVec (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X)
          (Pi.single j 1) ∈ colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) :=
        (mem_colSpan_iff _ _).mpr ⟨Pi.single j 1, rfl⟩
      have hres := hinv _ hj_mem
      rw [mem_colSpan_iff] at hres
      obtain ⟨q, hq⟩ := hres
      exact ⟨q, by rw [hq, Matrix.mulVec_mulVec]⟩
    choose q hq using hcol
    let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ q j i
    have hmat_eq : Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X * Q =
        companionMatrix B C * Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X := by
      ext (i | i) j
      · have h1 := congrFun (hq j) (Sum.inl i)
        simp only [Q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.fromRows_apply_inl,
          Matrix.of_apply, sum_mul_piSingle] at h1 ⊢
        exact h1
      · have h2 := congrFun (hq j) (Sum.inr i)
        simp only [Q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.fromRows_apply_inr,
          Matrix.of_apply, sum_mul_piSingle] at h2 ⊢
        exact h2
    rw [Matrix.fromRows_mul, Matrix.one_mul, hcomp] at hmat_eq
    have hQX : Q = X := by
      ext i j
      exact congrFun (congrFun hmat_eq (Sum.inl i)) j
    have hXQ : X * Q = -C - B * X := by
      ext i j
      exact congrFun (congrFun hmat_eq (Sum.inr i)) j
    rw [hQX] at hXQ
    rw [isRightSolvent_def, sq, hXQ]
    abel

private lemma span_jordanChain_invariant {m k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (lam₀ : ℂ)
    (h : Fin (k + 1) → (Fin m → ℂ)) (hh : IsMatrixJordanChain A lam₀ h) :
    ∀ v ∈ Submodule.span ℂ (Set.range h),
      Matrix.mulVec A v ∈ Submodule.span ℂ (Set.range h) := by
  rw [isMatrixJordanChain_def] at hh
  set S : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range h)
  have hmap : S.map A.mulVecLin ≤ S := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change Matrix.mulVec A (h i) ∈ S
    rcases i with ⟨_ | j, hj⟩
    · rw [hh.2.1]
      exact S.smul_mem lam₀ (Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ k⟩, rfl⟩)
    · rw [hh.2.2 j (Nat.lt_of_succ_lt_succ hj)]
      exact S.add_mem
        (S.smul_mem lam₀ (Submodule.subset_span ⟨⟨j + 1, hj⟩, rfl⟩))
        (Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hj)⟩, rfl⟩)
  intro v hv
  exact hmap (Submodule.mem_map_of_mem hv)

/-- Every prefix of a Jordan chain of $\mathcal{A}$ spans an $\mathcal{A}$-invariant subspace. -/
theorem span_jordanChainPrefix_invariant {m k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (lam₀ : ℂ)
    (h : Fin (k + 1) → (Fin m → ℂ)) (hh : IsMatrixJordanChain A lam₀ h)
    {l : ℕ} (hl : l ≤ k) :
    ∀ v ∈ Submodule.span ℂ (Set.range fun i : Fin (l + 1) ↦ h ⟨i, by omega⟩),
      Matrix.mulVec A v ∈ Submodule.span ℂ (Set.range fun i : Fin (l + 1) ↦ h ⟨i, by omega⟩) :=
  span_jordanChain_invariant A lam₀ _ (hh.prefix hl)

private lemma jordanChain_of_jordanChainBasis {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (M : Submodule ℂ (Fin m → ℂ))
    (hM : ∀ v ∈ M, Matrix.mulVec A v ∈ M) (μ : ℂ) :
    ∃ (κ : Type) (_ : Fintype κ) (len : κ → ℕ)
      (h : ∀ r : κ, Fin (len r + 1) → (Fin m → ℂ)),
      (∀ r, IsMatrixJordanChain A μ (h r)) ∧
        (M.subtype) '' (Module.End.maxGenEigenspace (A.mulVecLin.restrict hM) μ : Set M) ⊆
          Submodule.span ℂ {v | ∃ r j, v = h r j} ∧
        ∀ r j, h r j ∈ M := by
  let fM : Module.End ℂ M := A.mulVecLin.restrict hM
  let E : Submodule ℂ M := fM.maxGenEigenspace μ
  have hE_inv : MapsTo (fM - algebraMap ℂ (Module.End ℂ M) μ) E E :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes fM μ) μ
  let g : Module.End ℂ E := (fM - algebraMap ℂ (Module.End ℂ M) μ).restrict hE_inv
  have hg_nilp : IsNilpotent g :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap fM μ hE_inv
  obtain ⟨κ, hfin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hg_nilp
  refine ⟨κ, hfin, fun r ↦ c.len r - 1,
    fun r a ↦ (((g ^ ((c.len r - 1) - (a : ℕ))) (c.head r) : E) : M), ?_, ?_, ?_⟩
  · intro r
    rw [isMatrixJordanChain_def]
    have hpos := c.len_pos r
    have hsub_add : (c.len r - 1) + 1 = c.len r := Nat.sub_add_cancel hpos
    have hg_amb : ∀ (u : E),
        (((g u : E) : M) : Fin m → ℂ) = Matrix.mulVec A ((u : M) : Fin m → ℂ) -
          μ • ((u : M) : Fin m → ℂ) := by
      intro u
      change (((fM (u : M) - μ • (u : M) : M) : Fin m → ℂ)) = _
      rw [Submodule.coe_sub, Submodule.coe_smul]
      rfl
    have hne : ((((g ^ (c.len r - 1)) (c.head r) : E) : M) : Fin m → ℂ) ≠ 0 := by
      intro hzero
      have hzero_E : (g ^ (c.len r - 1)) (c.head r) = 0 :=
        Subtype.ext (Subtype.ext hzero)
      have hbasis_ne := c.basis.ne_zero ⟨r, ⟨c.len r - 1, by omega⟩⟩
      rw [c.basis_apply] at hbasis_ne
      exact hbasis_ne hzero_E
    refine ⟨hne, ?_, ?_⟩
    · have hpow_end : (g ^ c.len r) (c.head r) = 0 := c.pow_len_apply_head r
      have hstep : g ((g ^ (c.len r - 1)) (c.head r)) = 0 := by
        change (g * g ^ (c.len r - 1)) (c.head r) = 0
        rw [← pow_succ', hsub_add, hpow_end]
      have hamb := hg_amb ((g ^ (c.len r - 1)) (c.head r))
      rw [hstep, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, eq_comm, sub_eq_zero] at hamb
      exact hamb
    · intro a ha
      dsimp only at ha
      have hstep : g ((g ^ ((c.len r - 1) - (a + 1))) (c.head r)) =
          (g ^ ((c.len r - 1) - a)) (c.head r) := by
        change (g * g ^ ((c.len r - 1) - (a + 1))) (c.head r) = _
        rw [← pow_succ']
        congr 2
        omega
      have hamb := hg_amb ((g ^ ((c.len r - 1) - (a + 1))) (c.head r))
      rw [hstep, eq_sub_iff_add_eq'] at hamb
      exact hamb.symm
  · rintro _ ⟨u, huE, rfl⟩
    have hu_span : (⟨u, huE⟩ : E) ∈ Submodule.span ℂ (Set.range fun p : Σ r, Fin (c.len r) ↦
        (g ^ (p.2 : ℕ)) (c.head p.1)) := by
      rw [c.span_eq_top]
      exact Submodule.mem_top
    let φ : E →ₗ[ℂ] (Fin m → ℂ) := M.subtype.comp E.subtype
    have hmem : φ ⟨u, huE⟩ ∈ Submodule.map φ (Submodule.span ℂ
        (Set.range fun p : Σ r, Fin (c.len r) ↦ (g ^ (p.2 : ℕ)) (c.head p.1))) :=
      Submodule.mem_map_of_mem hu_span
    rw [Submodule.map_span] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨_, ⟨⟨r, d⟩, rfl⟩, rfl⟩
    have hd : (d : ℕ) < c.len r := d.isLt
    have hlt : (c.len r - 1) - (d : ℕ) < (c.len r - 1) + 1 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _)
    have hidx : (c.len r - 1) - ((c.len r - 1) - (d : ℕ)) = (d : ℕ) :=
      Nat.sub_sub_self (Nat.le_sub_one_of_lt hd)
    refine ⟨r, ⟨(c.len r - 1) - (d : ℕ), hlt⟩, ?_⟩
    dsimp only [φ, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [hidx]
  · intro r j
    exact ((g ^ ((c.len r - 1) - (j : ℕ))) (c.head r) : E).1.2

/-- A subspace $\mathcal{M} \subseteq \mathbb{C}^m$ is invariant under a square matrix
$\mathcal{A} \in \mathbb{C}^{m \times m}$ if and only if $\mathcal{M}$ is the linear span of
finitely many Jordan chains of $\mathcal{A}$. -/
theorem invariant_iff_span_jordanChains {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (M : Submodule ℂ (Fin m → ℂ)) :
    (∀ v ∈ M, Matrix.mulVec A v ∈ M) ↔
      ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ) (lam : ι → ℂ)
        (h : ∀ r : ι, Fin (len r + 1) → (Fin m → ℂ)),
        (∀ r, IsMatrixJordanChain A (lam r) (h r)) ∧
          M = Submodule.span ℂ {v | ∃ r j, v = h r j} := by
  constructor
  · intro hM
    let fM : Module.End ℂ M := A.mulVecLin.restrict hM
    have htop : ⨆ μ : ℂ, fM.maxGenEigenspace μ = ⊤ :=
      Module.End.genEigenspace_restrict_eq_top hM (Module.End.iSup_maxGenEigenspace_eq_top _)
    let b := Module.finBasis ℂ M
    have hb_mem : ∀ i, b i ∈ ⨆ μ : ℂ, fM.maxGenEigenspace μ := fun i ↦ by
      rw [htop]; exact Submodule.mem_top
    choose φ hφ_mem hφ_sum using fun i ↦
      (Submodule.mem_iSup_iff_exists_finsupp (fM.maxGenEigenspace) (b i)).mp (hb_mem i)
    let S : Finset ℂ := Finset.univ.biUnion fun i ↦ (φ i).support
    have hchain : ∀ μ : S, ∃ (κ : Type) (_ : Fintype κ) (len : κ → ℕ)
        (h : ∀ r : κ, Fin (len r + 1) → (Fin m → ℂ)),
        (∀ r, IsMatrixJordanChain A μ.1 (h r)) ∧
          (M.subtype) '' (fM.maxGenEigenspace μ.1 : Set M) ⊆
            Submodule.span ℂ {v : Fin m → ℂ | ∃ r j, v = h r j} ∧
          ∀ r j, h r j ∈ M :=
      fun μ ↦ jordanChain_of_jordanChainBasis A M hM μ.1
    choose κ hfin_κ len_κ h_κ hh_κ hsub_κ hmem_κ using hchain
    let ι : Type := Σ μ : S, κ μ
    refine ⟨ι, inferInstance, fun r ↦ len_κ r.1 r.2, fun r ↦ r.1.1,
      fun r j ↦ h_κ r.1 r.2 j, fun r ↦ hh_κ r.1 r.2, ?_⟩
    apply le_antisymm
    · intro v hvM
      have hv_basis : (⟨v, hvM⟩ : M) ∈ Submodule.span ℂ (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      have hv_map : v ∈ Submodule.map M.subtype (Submodule.span ℂ (Set.range b)) :=
        ⟨⟨v, hvM⟩, hv_basis, rfl⟩
      rw [Submodule.map_span] at hv_map
      have hle : Submodule.span ℂ ((M.subtype) '' Set.range b) ≤
          Submodule.span ℂ {v : Fin m → ℂ | ∃ r : ι, ∃ j, v = h_κ r.1 r.2 j} := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        change (M.subtype (b i) : Fin m → ℂ) ∈
          Submodule.span ℂ {v : Fin m → ℂ | ∃ r : ι, ∃ j, v = h_κ r.1 r.2 j}
        rw [← hφ_sum i, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun μ hμ ↦ ?_
        have hμS : μ ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hμ⟩
        have hmem_E : (M.subtype) (φ i μ) ∈
            (M.subtype) '' (fM.maxGenEigenspace μ : Set M) :=
          ⟨φ i μ, hφ_mem i μ, rfl⟩
        have hsub_span := hsub_κ ⟨μ, hμS⟩ hmem_E
        refine Submodule.span_mono ?_ hsub_span
        rintro w ⟨r, j, rfl⟩
        exact ⟨⟨⟨μ, hμS⟩, r⟩, j, rfl⟩
      exact hle hv_map
    · rw [Submodule.span_le]
      rintro v ⟨⟨μ, r⟩, j, rfl⟩
      exact hmem_κ μ r j
  · rintro ⟨ι, _, len, lam, h, hh, rfl⟩ v hv
    set W : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ {w | ∃ r j, w = h r j}
    have hmap : W.map A.mulVecLin ≤ W := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨w, ⟨r, j, rfl⟩, rfl⟩
      have hinv := span_jordanChain_invariant A (lam r) (h r) (hh r)
      have hsub : Submodule.span ℂ (Set.range (h r)) ≤ W := by
        rw [Submodule.span_le]
        rintro u ⟨j', rfl⟩
        exact Submodule.subset_span ⟨r, j', rfl⟩
      exact hsub (hinv (h r j) (Submodule.subset_span ⟨j, rfl⟩))
    exact hmap (Submodule.mem_map_of_mem hv)

private lemma colSpan_mul_of_isUnit {α : Type*} {n : ℕ}
    (M : Matrix α (Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ) (hU : IsUnit U) :
    colSpan (M * U) = colSpan M := by
  have hu : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  ext v
  rw [mem_colSpan_iff, mem_colSpan_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨Matrix.mulVec U c, ?_⟩
    rw [Matrix.mulVec_mulVec]
  · rintro ⟨c, rfl⟩
    refine ⟨Matrix.mulVec U⁻¹ c, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hu, Matrix.mul_one]

/-- If the column span of $\begin{pmatrix} X_1 \\ X_2 \end{pmatrix}$ is invariant under the
companion matrix $\mathcal{C}_1$ and $X_1$ is invertible, then this column span equals that of
$\begin{pmatrix} \mathbf{1} \\ X_2 X_1^{-1} \end{pmatrix}$ and $X = X_2 X_1^{-1}$ is a right
solvent of $L(\lambda)$. -/
theorem isRightSolvent_mul_inv_of_invariant {n : ℕ}
    (B C X₁ X₂ : Matrix (Fin n) (Fin n) ℂ)
    (hinv : ∀ v ∈ colSpan (Matrix.fromRows X₁ X₂),
      Matrix.mulVec (companionMatrix B C) v ∈ colSpan (Matrix.fromRows X₁ X₂))
    (hX₁ : IsUnit X₁) :
    colSpan (Matrix.fromRows X₁ X₂) =
      colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) (X₂ * X₁⁻¹)) ∧
      IsRightSolvent B C (X₂ * X₁⁻¹) := by
  have hu : IsUnit X₁.det := (Matrix.isUnit_iff_isUnit_det X₁).mp hX₁
  have hUinv : IsUnit X₁⁻¹ :=
    ⟨⟨X₁⁻¹, X₁, Matrix.nonsing_inv_mul X₁ hu, Matrix.mul_nonsing_inv X₁ hu⟩, rfl⟩
  have hmul : Matrix.fromRows X₁ X₂ * X₁⁻¹ =
      Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) (X₂ * X₁⁻¹) := by
    rw [Matrix.fromRows_mul, Matrix.mul_nonsing_inv X₁ hu]
  have hspan : colSpan (Matrix.fromRows X₁ X₂) =
      colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) (X₂ * X₁⁻¹)) := by
    have h := colSpan_mul_of_isUnit (Matrix.fromRows X₁ X₂) X₁⁻¹ hUinv
    rw [hmul] at h
    exact h.symm
  refine ⟨hspan, (isRightSolvent_iff_invariant_colSpan B C (X₂ * X₁⁻¹)).mpr fun v hv ↦ ?_⟩
  rw [← hspan] at hv ⊢
  exact hinv v hv

/-- If $X_1$ is not invertible, then the column span of
$\begin{pmatrix} X_1 \\ X_2 \end{pmatrix}$ cannot be written as the column span of
$\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$ for any $X \in \mathbb{C}^{n \times n}$. -/
theorem not_eq_colSpan_fromRows_one_of_not_isUnit {n : ℕ}
    (X₁ X₂ : Matrix (Fin n) (Fin n) ℂ) (hX₁ : ¬IsUnit X₁) :
    ∀ X : Matrix (Fin n) (Fin n) ℂ,
      colSpan (Matrix.fromRows X₁ X₂) ≠
        colSpan (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) := by
  intro X heq
  have hcol : ∀ j : Fin n, ∃ q : Fin n → ℂ,
      Matrix.mulVec (Matrix.fromRows X₁ X₂) q =
        Matrix.mulVec (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) (Pi.single j 1) := by
    intro j
    have hj : Matrix.mulVec (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X) (Pi.single j 1) ∈
        colSpan (Matrix.fromRows X₁ X₂) := by
      rw [heq]
      exact (mem_colSpan_iff _ _).mpr ⟨Pi.single j 1, rfl⟩
    exact (mem_colSpan_iff _ _).mp hj
  choose q hq using hcol
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ q j i
  have hmat : Matrix.fromRows X₁ X₂ * Q =
      Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℂ) X := by
    ext (i | i) j
    · have h1 := congrFun (hq j) (Sum.inl i)
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.fromRows_apply_inl,
        Matrix.of_apply, sum_mul_piSingle] at h1 ⊢
      exact h1
    · have h2 := congrFun (hq j) (Sum.inr i)
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.fromRows_apply_inr,
        Matrix.of_apply, sum_mul_piSingle] at h2 ⊢
      exact h2
  rw [Matrix.fromRows_mul] at hmat
  have hX₁Q : X₁ * Q = 1 := by
    ext i j
    exact congrFun (congrFun hmat (Sum.inl i)) j
  have hdet : X₁.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hX₁Q, Matrix.det_one]
  exact hX₁ ((Matrix.isUnit_iff_isUnit_det X₁).mpr
    ⟨⟨X₁.det, Q.det, hdet, mul_comm X₁.det Q.det ▸ hdet⟩, rfl⟩)

/-- Explicit $2 \times 2$ example showing that $X_1$ can fail to be invertible: for
$B = \begin{pmatrix} 1 & 0 \\ 3 & 3 \end{pmatrix}$ and
$C = \begin{pmatrix} 1 & 0 \\ 2 & 2 \end{pmatrix}$, the companion matrix $\mathcal{C}_1$ has
the four distinct eigenvalues $-2$, $-1$, $\frac{-1 \pm i\sqrt{3}}{2}$, and the eigenvectors for
$-2$ and $-1$ form the columns of $\begin{pmatrix} X_1 \\ X_2 \end{pmatrix}$ with
$X_1 = \begin{pmatrix} 0 & 0 \\ 1 & 1 \end{pmatrix}$ singular, spanning a
$\mathcal{C}_1$-invariant subspace that cannot be written as
$\mathrm{span}\begin{pmatrix} \mathbf{1} \\ X \end{pmatrix}$. -/
theorem example_X1_not_invertible :
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 3, 3]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2, 2]
    let lam₁ : ℂ := -2
    let lam₂ : ℂ := -1
    let lam₃ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
    let lam₄ : ℂ := (-1 - Complex.I * Real.sqrt 3) / 2
    let X₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 1]
    let X₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; -2, -1]
    let v₁ : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![0, -2]
    let v₂ : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![0, -1]
    spectrum ℂ (companionMatrix B C) = {lam₁, lam₂, lam₃, lam₄} ∧
      List.Pairwise (· ≠ ·) [lam₁, lam₂, lam₃, lam₄] ∧
      Matrix.mulVec (companionMatrix B C) v₁ = lam₁ • v₁ ∧
      Matrix.mulVec (companionMatrix B C) v₂ = lam₂ • v₂ ∧
      (fun i ↦ Matrix.fromRows X₁ X₂ i 0) = v₁ ∧
      (fun i ↦ Matrix.fromRows X₁ X₂ i 1) = v₂ ∧
      (∀ v ∈ colSpan (Matrix.fromRows X₁ X₂),
        Matrix.mulVec (companionMatrix B C) v ∈ colSpan (Matrix.fromRows X₁ X₂)) ∧
      ¬IsUnit X₁ ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        colSpan (Matrix.fromRows X₁ X₂) ≠
          colSpan (Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℂ) X)) := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 3, 3]
  set C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2, 2]
  set lam₁ : ℂ := -2
  set lam₂ : ℂ := -1
  set lam₃ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  set lam₄ : ℂ := (-1 - Complex.I * Real.sqrt 3) / 2
  set X₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 1]
  set X₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; -2, -1]
  set v₁ : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![0, -2]
  set v₂ : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![0, -1]
  have hspec : spectrum ℂ (companionMatrix B C) = {lam₁, lam₂, lam₃, lam₄} := by
    rw [spectrum_companionMatrix]
    ext lam
    rw [mem_pencilSpectrum_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
    have hdet : (quadPencil B C lam).det =
        (lam - lam₁) * (lam - lam₂) * (lam - lam₃) * (lam - lam₄) := by
      rw [Matrix.det_fin_two]
      have h00 : quadPencil B C lam 0 0 = lam ^ 2 + lam + 1 := by
        simp [quadPencil_def, B, C]
      have h01 : quadPencil B C lam 0 1 = 0 := by
        simp [quadPencil_def, B, C]
      have h10 : quadPencil B C lam 1 0 = 3 * lam + 2 := by
        simp [quadPencil_def, B, C]; ring
      have h11 : quadPencil B C lam 1 1 = lam ^ 2 + 3 * lam + 2 := by
        simp [quadPencil_def, B, C]; ring
      rw [h00, h01, h10, h11, zero_mul, sub_zero]
      have hsqrt3 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hquad : lam ^ 2 + lam + 1 = (lam - lam₃) * (lam - lam₄) := by
        have hexp : (lam - lam₃) * (lam - lam₄) =
            lam ^ 2 + lam + (1 - (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2) / 4 := by
          simp only [lam₃, lam₄]
          ring
        rw [hexp, hsqrt3]
        norm_num
      rw [hquad]
      simp only [lam₁, lam₂]
      ring
    rw [hdet]
    simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him1 : lam₁.im = 0 := by simp [lam₁]
  have him2 : lam₂.im = 0 := by simp [lam₂]
  have him3 : lam₃.im = Real.sqrt 3 / 2 := by
    simp [lam₃, Complex.add_im]
  have him4 : lam₄.im = -(Real.sqrt 3 / 2) := by
    simp [lam₄, Complex.sub_im, neg_div]
  have h12 : lam₁ ≠ lam₂ := by norm_num [lam₁, lam₂]
  have h13 : lam₁ ≠ lam₃ := fun h ↦ by linarith [congrArg Complex.im h]
  have h14 : lam₁ ≠ lam₄ := fun h ↦ by linarith [congrArg Complex.im h]
  have h23 : lam₂ ≠ lam₃ := fun h ↦ by linarith [congrArg Complex.im h]
  have h24 : lam₂ ≠ lam₄ := fun h ↦ by linarith [congrArg Complex.im h]
  have h34 : lam₃ ≠ lam₄ := fun h ↦ by linarith [congrArg Complex.im h]
  have hpair : List.Pairwise (· ≠ ·) [lam₁, lam₂, lam₃, lam₄] := by
    simp [h12, h13, h14, h23, h24, h34]
  have hv1 : Matrix.mulVec (companionMatrix B C) v₁ = lam₁ • v₁ := by
    ext (i | i) <;> fin_cases i <;>
      simp [companionMatrix_def, B, C, v₁, lam₁, Matrix.mulVec, dotProduct]; norm_num
  have hv2 : Matrix.mulVec (companionMatrix B C) v₂ = lam₂ • v₂ := by
    ext (i | i) <;> fin_cases i <;>
      simp [companionMatrix_def, B, C, v₂, lam₂, Matrix.mulVec, dotProduct]; norm_num
  have hcol0 : (fun i ↦ Matrix.fromRows X₁ X₂ i 0) = v₁ := by
    ext (i | i) <;> fin_cases i <;> simp [X₁, X₂, v₁]
  have hcol1 : (fun i ↦ Matrix.fromRows X₁ X₂ i 1) = v₂ := by
    ext (i | i) <;> fin_cases i <;> simp [X₁, X₂, v₂]
  have hinv : ∀ v ∈ colSpan (Matrix.fromRows X₁ X₂),
      Matrix.mulVec (companionMatrix B C) v ∈ colSpan (Matrix.fromRows X₁ X₂) := by
    intro v hv
    rw [mem_colSpan_iff] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    have hmul : Matrix.mulVec (Matrix.fromRows X₁ X₂) c = c 0 • v₁ + c 1 • v₂ := by
      ext (i | i) <;> fin_cases i <;>
        simp [X₁, X₂, v₁, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    refine ⟨![lam₁ * c 0, lam₂ * c 1], ?_⟩
    have hmul' : Matrix.mulVec (Matrix.fromRows X₁ X₂) ![lam₁ * c 0, lam₂ * c 1] =
        (lam₁ * c 0) • v₁ + (lam₂ * c 1) • v₂ := by
      ext (i | i) <;> fin_cases i <;>
        simp [X₁, X₂, v₁, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hmul, hmul', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv1, hv2,
      smul_smul, smul_smul, mul_comm (c 0) lam₁, mul_comm (c 1) lam₂]
  have hnotUnit : ¬IsUnit X₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff, Matrix.det_fin_two]
    simp [X₁]
  exact ⟨hspec, hpair, hv1, hv2, hcol0, hcol1, hinv, hnotUnit,
    not_eq_colSpan_fromRows_one_of_not_isUnit X₁ X₂ hnotUnit⟩

end InvariantSubspacesAndSolvents

section Conditioning

/-- Matrix condition number $\varkappa(A) = \lVert A \rVert \cdot \lVert A^{-1} \rVert$ with
respect to the spectral ($L^2$ operator) norm. -/
noncomputable def condNumber {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖A‖ * ‖A⁻¹‖

/-- Unfolding lemma for `condNumber`. -/
theorem condNumber_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    condNumber A = ‖A‖ * ‖A⁻¹‖ := rfl

/-- Condition number of the matrix exponential map $X \mapsto e^{Xt}$ at time $t \in \mathbb{R}$:
$\nu(X, t) = \sup_{\lVert H \rVert \le 1}
\left\lVert \int_0^t e^{(t - s) X} H e^{s X} \, ds \right\rVert
\frac{\lVert X \rVert}{\lVert e^{t X} \rVert}$. -/
noncomputable def expCondNumber {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : ℝ :=
  (⨆ H : {H : Matrix (Fin n) (Fin n) ℂ // ‖H‖ ≤ 1},
    ‖∫ s in (0 : ℝ)..t,
      NormedSpace.exp (((t - s : ℝ) : ℂ) • X) * H.1 *
        NormedSpace.exp ((s : ℂ) • X)‖) *
    (‖X‖ / ‖NormedSpace.exp ((t : ℂ) • X)‖)

/-- Unfolding lemma for `expCondNumber`. -/
theorem expCondNumber_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    expCondNumber X t =
      (⨆ H : {H : Matrix (Fin n) (Fin n) ℂ // ‖H‖ ≤ 1},
        ‖∫ s in (0 : ℝ)..t,
          NormedSpace.exp (((t - s : ℝ) : ℂ) • X) * H.1 *
            NormedSpace.exp ((s : ℂ) • X)‖) *
        (‖X‖ / ‖NormedSpace.exp ((t : ℂ) • X)‖) := rfl

/-- Van Loan's lower bound on the matrix exponential condition number: for $n \ge 1$, any
$X \in \mathbb{C}^{n \times n}$, and $t \ge 0$, we have $\nu(X, t) \ge t \lVert X \rVert$. -/
theorem vanLoan_expCondNumber_ge {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖X‖ ≤ expCondNumber X t := by
  rw [expCondNumber_def]
  have hnorm_one : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ = 1 := by
    have hdiag : (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ ↦ (1 : ℂ)) :=
      Matrix.diagonal_one.symm
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
    exact le_trans (by simp) (norm_le_pi_norm (fun _ : Fin n ↦ (1 : ℂ)) ⟨0, NeZero.pos n⟩)
  let H₁ : {H : Matrix (Fin n) (Fin n) ℂ // ‖H‖ ≤ 1} := ⟨1, le_of_eq hnorm_one⟩
  let f : {H : Matrix (Fin n) (Fin n) ℂ // ‖H‖ ≤ 1} → ℝ := fun H ↦
    ‖∫ s in (0 : ℝ)..t,
      NormedSpace.exp (((t - s : ℝ) : ℂ) • X) * H.1 *
        NormedSpace.exp ((s : ℂ) • X)‖
  have hf_bdd : BddAbove (Set.range f) := by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    let g : ℝ → ℝ := fun s ↦
      ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • X)‖ *
        ‖NormedSpace.exp ((s : ℂ) • X)‖
    have hg_cont : Continuous g := by
      have h1 : Continuous (fun s : ℝ ↦ (((t - s : ℝ) : ℂ) • X)) :=
        (Complex.ofRealCLM.continuous.comp (continuous_const.sub continuous_id)).smul
          continuous_const
      have h2 : Continuous (fun s : ℝ ↦ ((s : ℂ) • X)) :=
        Complex.ofRealCLM.continuous.smul continuous_const
      exact (NormedSpace.exp_continuous.comp h1).norm.mul
        (NormedSpace.exp_continuous.comp h2).norm
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨M * |t - 0|, ?_⟩
    rintro _ ⟨H, rfl⟩
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le ht] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) t := Set.Ioc_subset_Icc_self hs
    have hle1 : ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • X) * H.1 *
        NormedSpace.exp ((s : ℂ) • X)‖ ≤
        ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • X) * H.1‖ *
          ‖NormedSpace.exp ((s : ℂ) • X)‖ := norm_mul_le _ _
    have hle2 : ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • X) * H.1‖ ≤
        ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • X)‖ * ‖H.1‖ := norm_mul_le _ _
    have hle3 : ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • X)‖ * ‖H.1‖ ≤
        ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • X)‖ * 1 :=
      mul_le_mul_of_nonneg_left H.2 (norm_nonneg _)
    have hle4 : ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • X)‖ * 1 *
        ‖NormedSpace.exp ((s : ℂ) • X)‖ ≤ M := by
      rw [mul_one]
      exact (le_abs_self (g s)).trans (hM s hs_icc)
    exact hle1.trans ((mul_le_mul_of_nonneg_right (hle2.trans hle3) (norm_nonneg _)).trans hle4)
  have hsup : f H₁ ≤ ⨆ H, f H := le_ciSup hf_bdd H₁
  have hH₁_eq : f H₁ = t * ‖NormedSpace.exp ((t : ℂ) • X)‖ := by
    simp only [f, H₁, mul_one]
    have hexp_eq : ∀ s : ℝ,
        NormedSpace.exp (((t - s : ℝ) : ℂ) • X) *
          NormedSpace.exp ((s : ℂ) • X) =
          NormedSpace.exp ((t : ℂ) • X) := by
      intro s
      have hcomm : Commute (((t - s : ℝ) : ℂ) • X) ((s : ℂ) • X) :=
        ((Commute.refl X).smul_left _).smul_right _
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, ← Complex.ofReal_add,
        sub_add_cancel]
    simp_rw [hexp_eq]
    rw [intervalIntegral.integral_const, sub_zero, norm_smul, Real.norm_of_nonneg ht]
  have hexp_pos : 0 < ‖NormedSpace.exp ((t : ℂ) • X)‖ := by
    obtain ⟨u, hu⟩ := Matrix.isUnit_exp ((t : ℂ) • X)
    have hne : ‖(u : Matrix (Fin n) (Fin n) ℂ)‖ ≠ 0 := by
      intro hzero
      have hle : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤
          ‖(u : Matrix (Fin n) (Fin n) ℂ)‖ * ‖((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
            Matrix (Fin n) (Fin n) ℂ)‖ := by
        rw [← Units.mul_inv u]
        exact norm_mul_le _ _
      rw [hnorm_one, hzero, zero_mul] at hle
      linarith
    rw [← hu]
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have hmul_le : (t * ‖NormedSpace.exp ((t : ℂ) • X)‖) *
      (‖X‖ / ‖NormedSpace.exp ((t : ℂ) • X)‖) ≤
      (⨆ H, f H) * (‖X‖ / ‖NormedSpace.exp ((t : ℂ) • X)‖) := by
    refine mul_le_mul_of_nonneg_right (hH₁_eq ▸ hsup) ?_
    exact div_nonneg (norm_nonneg X) (norm_nonneg _)
  have hcancel : (t * ‖NormedSpace.exp ((t : ℂ) • X)‖) *
      (‖X‖ / ‖NormedSpace.exp ((t : ℂ) • X)‖) = t * ‖X‖ := by
    have hne : ‖NormedSpace.exp ((t : ℂ) • X)‖ ≠ 0 := hexp_pos.ne'
    field_simp
  exact hcancel ▸ hmul_le

end Conditioning

end Papers.arxiv_2405_07210
