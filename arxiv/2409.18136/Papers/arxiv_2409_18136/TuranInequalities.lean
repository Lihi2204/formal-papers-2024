module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev, "Inequalities for exponential polynomials
with applications to moment sequences", arXiv:2409.18136 (arXiv:2409.18136v1),
https://arxiv.org/abs/2409.18136v1 (DOI: https://doi.org/10.4310/arkiv.2026.v64.n2.a5).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2409_18136.Basic
public import Papers.arxiv_2409_18136.ConvolutionAndMain
public import Papers.arxiv_2409_18136.ExtendedChebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Turán-Type Bounds for Fundamental Exponential Polynomials

Formalization of Section 3 (second half) of `arXiv:2409.18136v1`:
- Repaired `ThmMain4`: upper Turán-type inequality $(\Phi_{\Lambda_n}'(x))^2 < \frac{n}{n-1}
  \Phi_{\Lambda_n}''(x) \Phi_{\Lambda_n}(x)$ for $n \ge 2$, $\Lambda_n \ne 0$, and $x \in (0, B]$.
- `Example1`: $\Lambda_3 = (-1, 1, 0, 1)$, explicit closed form, bounds $1 \le F(x) < 3/2$ for
  $x > 0$, and breakdown $F(-3/5) > 3/2$ for $x < 0$.

## Main declarations

- `Papers.arxiv_2409_18136.turanSubmatrix`,
  `Papers.arxiv_2409_18136.turanSubmatrix_eq_submatrix_hankelMatrix_even`
- `Papers.arxiv_2409_18136.turan_ineq_fundamentalFun` (repaired `ThmMain4`),
  `Papers.arxiv_2409_18136.turan_sandwich_fundamentalFun` (Section 1 two-sided inequality)
- `Papers.arxiv_2409_18136.example1Λ`, `Papers.arxiv_2409_18136.example1_fundamentalFun`,
  `Papers.arxiv_2409_18136.example1_re`,
  `Papers.arxiv_2409_18136.example1_firstDeriv_re`,
  `Papers.arxiv_2409_18136.example1_secondDeriv_re`,
  `Papers.arxiv_2409_18136.example1_thirdDeriv_re`,
  `Papers.arxiv_2409_18136.example1_fourthDeriv_re`,
  `Papers.arxiv_2409_18136.example1_fourthDeriv_pos`,
  `Papers.arxiv_2409_18136.example1_chebyshev`,
  `Papers.arxiv_2409_18136.example1_ratio_eq`,
  `Papers.arxiv_2409_18136.example1_ratio_bounds`,
  `Papers.arxiv_2409_18136.example1_neg_point`,
  `Papers.arxiv_2409_18136.example1_ratio_neg_point_approx`,
  `Papers.arxiv_2409_18136.example1_hankelMatrix_not_posDef_neg_point` (`Example1`)

## Source correspondence

- `main.tex` (`arXiv:2409.18136v1`):
  - Section 3 (lines 683–750): `ThmMain4`, `\eqref{turanineq1}`, `Example1`.

## Formalization Notes

- `ThmMain4` (`main.tex` lines 686–697): the printed hypotheses omit $n \ge 2$ and
  $\Lambda_n \ne 0$, and the conclusion is stated for all $x > 0$ rather than $x \in (0, B]$.
  The formalized theorem `Papers.arxiv_2409_18136.turan_ineq_fundamentalFun` includes $2 \le n$,
  $\Lambda_n \ne 0$, and $x \in (0, B]$.
-/

public section

namespace Papers.arxiv_2409_18136

open scoped BigOperators
open Matrix

/-! ### `ThmMain4`: upper Turán-type inequality -/

section ThmMain4

/-- The $2 \times 2$ submatrix $A_n(x)$ of the Hankel matrix in `ThmMain4` and `Example1`. -/
@[expose] noncomputable def turanSubmatrix {n : ℕ} (Λ : Fin (n + 1) → ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦
    (Nat.factorial (n - 2 + (r.val + s.val)) : ℝ) *
      (iteratedDeriv (2 - (r.val + s.val)) (fundamentalFun Λ) x).re

/-- When $n = 2m$ ($m \ge 1$) is even, `turanSubmatrix Λ x` is the lower-right $2 \times 2$
principal submatrix of `hankelMatrix Λ m x` (`main.tex` lines 700–710). -/
theorem turanSubmatrix_eq_submatrix_hankelMatrix_even {m : ℕ} (hm : 1 ≤ m)
    (Λ : Fin (2 * m + 1) → ℂ) (x : ℝ) (r s : Fin 2) :
    turanSubmatrix Λ x r s =
      hankelMatrix Λ m x ⟨m - 1 + r.val, by omega⟩ ⟨m - 1 + s.val, by omega⟩ := by
  simp only [turanSubmatrix, Matrix.of_apply, hankelMatrix_apply]
  have h1 : 2 * m - 2 + (r.val + s.val) = (m - 1 + r.val) + (m - 1 + s.val) := by omega
  have h2 : 2 - (r.val + s.val) = 2 * m - ((m - 1 + r.val) + (m - 1 + s.val)) := by omega
  rw [h1, h2]

private theorem turanSubmatrix_isHermitian {n : ℕ} (Λ : Fin (n + 1) → ℂ) (x : ℝ) :
    (turanSubmatrix Λ x).IsHermitian := by
  ext r s
  simp [turanSubmatrix, add_comm]

private theorem turanSubmatrix_quadratic {n : ℕ} (hn : 2 ≤ n) (Λ : Fin (n + 1) → ℂ) (x : ℝ)
    (p : Fin 2 → ℝ) :
    let R : Polynomial ℝ :=
      Polynomial.X ^ (n - 2) * (Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X) ^ 2
    star p ⬝ᵥ (turanSubmatrix Λ x *ᵥ p) =
      ∑ k : Fin (n + 1), R.coeff k.val * ((Nat.factorial k.val : ℝ) *
        (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) := by
  intro R
  let Q : Polynomial ℝ := (Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X) ^ 2
  have hQ_eq : Q = Polynomial.C (p 0 * p 0) +
      Polynomial.C (2 * (p 0 * p 1)) * Polynomial.X +
      Polynomial.C (p 1 * p 1) * Polynomial.X ^ 2 := by
    dsimp only [Q]
    rw [sq]
    simp only [Polynomial.C_mul, Polynomial.C_ofNat]
    ring
  have hR_eq : R = Polynomial.C (p 0 * p 0) * Polynomial.X ^ (n - 2) +
      Polynomial.C (2 * (p 0 * p 1)) * Polynomial.X ^ (n - 1) +
      Polynomial.C (p 1 * p 1) * Polynomial.X ^ n := by
    change Polynomial.X ^ (n - 2) * Q = _
    rw [hQ_eq]
    have h1 : n - 2 + 1 = n - 1 := by omega
    have h2 : n - 2 + 2 = n := by omega
    calc
      Polynomial.X ^ (n - 2) * (Polynomial.C (p 0 * p 0) +
          Polynomial.C (2 * (p 0 * p 1)) * Polynomial.X +
          Polynomial.C (p 1 * p 1) * Polynomial.X ^ 2) =
          Polynomial.C (p 0 * p 0) * Polynomial.X ^ (n - 2) +
            Polynomial.C (2 * (p 0 * p 1)) * (Polynomial.X ^ (n - 2) * Polynomial.X) +
            Polynomial.C (p 1 * p 1) * (Polynomial.X ^ (n - 2) * Polynomial.X ^ 2) := by ring
      _ = Polynomial.C (p 0 * p 0) * Polynomial.X ^ (n - 2) +
            Polynomial.C (2 * (p 0 * p 1)) * Polynomial.X ^ (n - 1) +
            Polynomial.C (p 1 * p 1) * Polynomial.X ^ n := by
          rw [← pow_succ, ← pow_add, h1, h2]
  have hLHS : star p ⬝ᵥ (turanSubmatrix Λ x *ᵥ p) =
      (p 0 * p 0) * ((Nat.factorial (n - 2) : ℝ) *
        (iteratedDeriv 2 (fundamentalFun Λ) x).re) +
      (2 * (p 0 * p 1)) * ((Nat.factorial (n - 1) : ℝ) *
        (iteratedDeriv 1 (fundamentalFun Λ) x).re) +
      (p 1 * p 1) * ((Nat.factorial n : ℝ) *
        (fundamentalFun Λ x).re) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, turanSubmatrix,
      Matrix.of_apply, Fin.val_zero, Fin.val_one]
    have h01 : n - 2 + (0 + 1) = n - 1 := by omega
    have h11 : n - 2 + (1 + 1) = n := by omega
    simp only [add_zero, zero_add, h01, h11, show 2 - 2 = 0 from rfl,
      show 2 - 1 = 1 from rfl, iteratedDeriv_zero]
    ring
  let i0 : Fin (n + 1) := ⟨n - 2, by omega⟩
  let i1 : Fin (n + 1) := ⟨n - 1, by omega⟩
  let i2 : Fin (n + 1) := ⟨n, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have h' := congrArg Fin.val h; dsimp only [i0, i1] at h'; omega
  have hi02 : i0 ≠ i2 := by
    intro h; have h' := congrArg Fin.val h; dsimp only [i0, i2] at h'; omega
  have hi12 : i1 ≠ i2 := by
    intro h; have h' := congrArg Fin.val h; dsimp only [i1, i2] at h'; omega
  have hRHS : ∑ k : Fin (n + 1), R.coeff k.val * ((Nat.factorial k.val : ℝ) *
        (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) =
      R.coeff (n - 2) * ((Nat.factorial (n - 2) : ℝ) *
        (iteratedDeriv 2 (fundamentalFun Λ) x).re) +
      R.coeff (n - 1) * ((Nat.factorial (n - 1) : ℝ) *
        (iteratedDeriv 1 (fundamentalFun Λ) x).re) +
      R.coeff n * ((Nat.factorial n : ℝ) * (fundamentalFun Λ x).re) := by
    have hsub0 : n - (n - 2) = 2 := by omega
    have hsub1 : n - (n - 1) = 1 := by omega
    have hcoeff_other : ∀ k : Fin (n + 1), k ≠ i0 → k ≠ i1 → k ≠ i2 → R.coeff k.val = 0 := by
      intro k hk0 hk1 hk2
      have hv0 : n - 2 ≠ k.val := fun h ↦ hk0 (Fin.ext h.symm)
      have hv1 : n - 1 ≠ k.val := fun h ↦ hk1 (Fin.ext h.symm)
      have hv2 : n ≠ k.val := fun h ↦ hk2 (Fin.ext h.symm)
      rw [hR_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      simp [hv0.symm, hv1.symm, hv2.symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨hi12.symm, Finset.mem_erase.mpr ⟨hi02.symm, Finset.mem_univ i2⟩⟩)]
    have hrest : ∑ k ∈ ((Finset.univ.erase i0).erase i1).erase i2,
        R.coeff k.val * ((Nat.factorial k.val : ℝ) *
          (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : k ≠ i2 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk0 : k ≠ i0 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
      rw [hcoeff_other k hk0 hk1 hk2, zero_mul]
    rw [hrest, add_zero]
    simp only [i0, i1, i2, hsub0, hsub1, Nat.sub_self, iteratedDeriv_zero]
    ring
  have hc0 : R.coeff (n - 2) = p 0 * p 0 := by
    rw [hR_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  have hc1 : R.coeff (n - 1) = 2 * (p 0 * p 1) := by
    rw [hR_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  have hc2 : R.coeff n = p 1 * p 1 := by
    rw [hR_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  rw [hLHS, hRHS, hc0, hc1, hc2]

private theorem turanSubmatrix_posDef {n : ℕ} (hn : 2 ≤ n) {Λ : Fin (n + 1) → ℂ} (hΛ : Λ ≠ 0)
    {B : ℝ} (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 B) :
    (turanSubmatrix Λ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (turanSubmatrix_isHermitian Λ x) fun p hp ↦ ?_
  rw [turanSubmatrix_quadratic hn Λ x p]
  let L : Polynomial ℝ := Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X
  let R : Polynomial ℝ := Polynomial.X ^ (n - 2) * L ^ 2
  have hL_ne : L ≠ 0 := by
    intro hL0
    apply hp
    funext i
    fin_cases i
    · simpa [L] using congrArg (fun q : Polynomial ℝ ↦ q.coeff 0) hL0
    · simpa [L] using congrArg (fun q : Polynomial ℝ ↦ q.coeff 1) hL0
  have hR_ne : R ≠ 0 := mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero 2 hL_ne)
  have hR_deg : R.natDegree ≤ n := by
    have hL_deg : L.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    calc R.natDegree ≤ (Polynomial.X ^ (n - 2) : Polynomial ℝ).natDegree + (L ^ 2).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (n - 2) + 2 * L.natDegree :=
          Nat.add_le_add (Polynomial.natDegree_X_pow_le _) Polynomial.natDegree_pow_le
      _ ≤ (n - 2) + 2 := by omega
      _ = n := by omega
  have hR_nonneg : ∀ t ∈ Set.Icc 0 B, 0 ≤ R.eval t := fun t ht ↦ by
    simp only [R, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_nonneg (pow_nonneg ht.1 _) (sq_nonneg _)
  exact lt_of_le_of_lt (hR_nonneg x ⟨hx.1.le, hx.2⟩)
    (polynomial_strict_ineq_of_nonneg hΛ hreal hderiv hR_ne hR_deg hR_nonneg hx)

/-- Upper Turán-type inequality (`ThmMain4`, repaired): for $n \ge 2$, $\Lambda_n \ne 0$
conjugate-symmetric, $B > 0$, and $\Phi_{\Lambda_n}^{(n+1)}(t) \ge 0$ on $[0, B]$,
$(\Phi_{\Lambda_n}'(x))^2 < \frac{n}{n-1}\,\Phi_{\Lambda_n}''(x)\,\Phi_{\Lambda_n}(x)$
for all $x \in (0, B]$. -/
theorem turan_ineq_fundamentalFun {n : ℕ} (hn : 2 ≤ n) {Λ : Fin (n + 1) → ℂ} (hΛ : Λ ≠ 0)
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {B : ℝ}
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 B) :
    ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 <
      ((n : ℝ) / ((n : ℝ) - 1)) *
        (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re := by
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fundamentalFun_im_eq_zero_of_conj hconj
  have hdet : 0 < (turanSubmatrix Λ x).det :=
    (turanSubmatrix_posDef hn hΛ hreal hderiv hx).det_pos
  have hdet_eq : (turanSubmatrix Λ x).det =
      ((Nat.factorial (n - 1) : ℝ) ^ 2) *
        (((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re -
          ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2) := by
    rw [Matrix.det_fin_two]
    simp only [turanSubmatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, add_zero, zero_add,
      show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega,
      show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
      iteratedDeriv_zero]
    have hfac1 : (Nat.factorial (n - 1) : ℝ) = ((n - 1 : ℕ) : ℝ) * (Nat.factorial (n - 2) : ℝ) := by
      have hsucc : n - 1 = (n - 2) + 1 := by omega
      rw [hsucc, Nat.factorial_succ]; push_cast; ring
    have hfacn : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
      have hsucc : n = (n - 1) + 1 := by omega
      rw [hsucc, Nat.factorial_succ]; push_cast; ring
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hfacn, hfac1, hn1_cast]
    field_simp [hn1_ne]
  rw [hdet_eq] at hdet
  exact sub_pos.mp (pos_of_mul_pos_right hdet
    (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))).le)

/-- Combined two-sided Turán sandwich inequality on $(0, B)$ (`main.tex` lines 289–298):
for $n \ge 2$, $\Lambda_n \ne 0$, real-valued $\Phi_{\Lambda_n}$ with
$\Phi_{\Lambda_n}^{(n+1)} \ge 0$ on $[0, B]$ and $E_{\Lambda_n}$ an extended Chebyshev space on
$[0, B)$,
$\Phi_{\Lambda_n}''(x)\,\Phi_{\Lambda_n}(x) \le (\Phi_{\Lambda_n}'(x))^2 <
\frac{n}{n-1}\,\Phi_{\Lambda_n}''(x)\,\Phi_{\Lambda_n}(x)$ for all $x \in (0, B)$. -/
theorem turan_sandwich_fundamentalFun {n : ℕ} (hn : 2 ≤ n) {Λ : Fin (n + 1) → ℂ} (hΛ : Λ ≠ 0)
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    {B : ℝ} (hcheb : IsExtendedChebyshevSpace Λ (Set.Ico 0 B))
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 B) :
    (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re ≤
        ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 ∧
      ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 <
        ((n : ℝ) / ((n : ℝ) - 1)) *
          (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re := by
  have hconj := (fundamentalFun_im_eq_zero_iff_conj Λ).mp hreal
  exact ⟨secondDeriv_mul_le_deriv_sq_of_chebyshev hconj hcheb hx,
    turan_ineq_fundamentalFun hn hΛ hconj hderiv ⟨hx.1, hx.2.le⟩⟩

end ThmMain4

/-! ### `Example1` ($\Lambda_3 = (-1, 1, 0, 1)$) -/

section Example1

/-- Explicit exponent vector $\Lambda_3 = (-1, 1, 0, 1)$ of `Example1`. -/
@[expose] noncomputable def example1Λ : Fin 4 → ℂ := ![(-1 : ℂ), 1, 0, 1]

private noncomputable def example1FunR (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Real.exp x * (2 * x - 3) - Real.exp (-x) + 4)

private theorem example1FunR_eq_sinh (x : ℝ) :
    example1FunR x = (1 / 2 : ℝ) * (Real.exp x * (x - 2) + Real.sinh x + 2) := by
  simp only [example1FunR, Real.sinh_eq]
  ring

private theorem hasDerivAt_example1FunR (x : ℝ) :
    HasDerivAt example1FunR ((1 / 4 : ℝ) * (Real.exp x * (2 * x - 1) + Real.exp (-x))) x := by
  have hd_e : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * t - 3) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sub_const 3
  have hd_ne : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have h1 := (((hd_e.fun_mul hd_lin).fun_sub hd_ne).add_const 4).const_mul (1 / 4 : ℝ)
  change HasDerivAt example1FunR _ x at h1
  convert h1 using 1
  ring

private theorem hasDerivAt_example1FunR1 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t - 1) + Real.exp (-t)))
      ((1 / 4 : ℝ) * (Real.exp x * (2 * x + 1) - Real.exp (-x))) x := by
  have hd_e : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
  have hd_ne : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  convert ((hd_e.fun_mul hd_lin).fun_add hd_ne).const_mul (1 / 4 : ℝ) using 1
  ring

private theorem hasDerivAt_example1FunR2 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t + 1) - Real.exp (-t)))
      ((1 / 4 : ℝ) * (Real.exp x * (2 * x + 3) + Real.exp (-x))) x := by
  have hd_e : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
  have hd_ne : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  convert ((hd_e.fun_mul hd_lin).fun_sub hd_ne).const_mul (1 / 4 : ℝ) using 1
  ring

private theorem hasDerivAt_example1FunR3 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t + 3) + Real.exp (-t)))
      ((1 / 4 : ℝ) * (Real.exp x * (2 * x + 5) - Real.exp (-x))) x := by
  have hd_e : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * t + 3) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const 3
  have hd_ne : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  convert ((hd_e.fun_mul hd_lin).fun_add hd_ne).const_mul (1 / 4 : ℝ) using 1
  ring

private theorem example1FunR_iteratedDerivs :
    iteratedDeriv 1 example1FunR =
      (fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t - 1) + Real.exp (-t))) ∧
    iteratedDeriv 2 example1FunR =
      (fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t + 1) - Real.exp (-t))) ∧
    iteratedDeriv 3 example1FunR =
      (fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t + 3) + Real.exp (-t))) ∧
    iteratedDeriv 4 example1FunR =
      (fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t + 5) - Real.exp (-t))) := by
  have hd1 : iteratedDeriv 1 example1FunR =
      fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t - 1) + Real.exp (-t)) := by
    ext t; rw [iteratedDeriv_one]; exact (hasDerivAt_example1FunR t).deriv
  have hd2 : iteratedDeriv 2 example1FunR =
      fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t + 1) - Real.exp (-t)) := by
    ext t; rw [iteratedDeriv_succ, hd1]; exact (hasDerivAt_example1FunR1 t).deriv
  have hd3 : iteratedDeriv 3 example1FunR =
      fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t + 3) + Real.exp (-t)) := by
    ext t; rw [iteratedDeriv_succ, hd2]; exact (hasDerivAt_example1FunR2 t).deriv
  have hd4 : iteratedDeriv 4 example1FunR =
      fun t : ℝ ↦ (1 / 4 : ℝ) * (Real.exp t * (2 * t + 5) - Real.exp (-t)) := by
    ext t; rw [iteratedDeriv_succ, hd3]; exact (hasDerivAt_example1FunR3 t).deriv
  exact ⟨hd1, hd2, hd3, hd4⟩

private theorem iteratedDeriv_ofReal_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ (g t : ℂ)) x = ((iteratedDeriv j g x : ℝ) : ℂ) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv j (fun t : ℝ ↦ (g t : ℂ)) =
        fun t : ℝ ↦ ((iteratedDeriv j g t : ℝ) : ℂ) from funext ih]
    have hd : DifferentiableAt ℝ (iteratedDeriv j g) x :=
      (hg.differentiable_iteratedDeriv j (by simp)).differentiableAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

/-- Closed-form formula
$\Phi_{(-1, 1, 0, 1)}(x) = \frac{1}{2}(e^x(x - 2) + \sinh x + 2)$ (`Example1`). -/
theorem example1_fundamentalFun (x : ℝ) :
    fundamentalFun example1Λ x =
      (((1 / 2 : ℝ) * (Real.exp x * (x - 2) + Real.sinh x + 2) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ (example1FunR t : ℂ)
  have hcr : ContDiff ℝ ⊤ example1FunR :=
    contDiff_const.mul (((Real.contDiff_exp.mul
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
        (Real.contDiff_exp.comp contDiff_id.neg)).add contDiff_const)
  have hg_cont : ContDiff ℝ ⊤ g := Complex.ofRealCLM.contDiff.comp hcr
  obtain ⟨hd1, hd2, hd3, _⟩ := example1FunR_iteratedDerivs
  have hLop : expDiffOp example1Λ g = 0 := by
    have hstep1 : expDiffStep 1 g =
        fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.exp t + (1 / 2 : ℝ) * Real.exp (-t) - 1 : ℝ) : ℂ) := by
      ext t
      rw [expDiffStep_def]
      have hd_c := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_example1FunR t)).deriv
      change deriv g t =
        (((1 / 4 : ℝ) * (Real.exp t * (2 * t - 1) + Real.exp (-t)) : ℝ) : ℂ) at hd_c
      rw [hd_c]
      simp only [g, example1FunR]
      push_cast
      ring
    have hstep2 : expDiffStep 0 (expDiffStep 1 g) =
        fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.exp t - (1 / 2 : ℝ) * Real.exp (-t) : ℝ) : ℂ) := by
      ext t
      rw [hstep1, expDiffStep_def, zero_mul, sub_zero]
      have hsub : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp u +
            (1 / 2 : ℝ) * Real.exp (-u) - 1)
          ((1 / 2 : ℝ) * Real.exp t - (1 / 2 : ℝ) * Real.exp (-t)) t := by
        have hd_e := (Real.hasDerivAt_exp t).const_mul (1 / 2 : ℝ)
        have hd_ne : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-u))
            (-(1 / 2 : ℝ) * Real.exp (-t)) t := by
          simpa [mul_comm, neg_mul] using ((hasDerivAt_id t).neg.exp).const_mul (1 / 2 : ℝ)
        convert (hd_e.fun_add hd_ne).sub_const 1 using 1
        ring
      have hd_c := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsub).deriv
      change deriv (fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.exp t +
        (1 / 2 : ℝ) * Real.exp (-t) - 1 : ℝ) : ℂ)) t =
        (((1 / 2 : ℝ) * Real.exp t - (1 / 2 : ℝ) * Real.exp (-t) : ℝ) : ℂ) at hd_c
      exact hd_c
    have hstep3 : expDiffStep 1 (expDiffStep 0 (expDiffStep 1 g)) =
        fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) := by
      ext t
      rw [hstep2, expDiffStep_def]
      have hsub : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp u -
            (1 / 2 : ℝ) * Real.exp (-u))
          ((1 / 2 : ℝ) * Real.exp t + (1 / 2 : ℝ) * Real.exp (-t)) t := by
        have hd_e := (Real.hasDerivAt_exp t).const_mul (1 / 2 : ℝ)
        have hd_ne : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-u))
            (-(1 / 2 : ℝ) * Real.exp (-t)) t := by
          simpa [mul_comm, neg_mul] using ((hasDerivAt_id t).neg.exp).const_mul (1 / 2 : ℝ)
        convert hd_e.fun_sub hd_ne using 1
        ring
      have hd_c := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsub).deriv
      change deriv (fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.exp t -
        (1 / 2 : ℝ) * Real.exp (-t) : ℝ) : ℂ)) t =
        (((1 / 2 : ℝ) * Real.exp t + (1 / 2 : ℝ) * Real.exp (-t) : ℝ) : ℂ) at hd_c
      rw [hd_c]
      push_cast
      ring
    have hstep4 : expDiffStep (-1) (expDiffStep 1 (expDiffStep 0 (expDiffStep 1 g))) = 0 := by
      ext t
      rw [hstep3, expDiffStep_def, Pi.zero_apply]
      have hne : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hd_c := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hne).deriv
      change deriv (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) t =
        ((-Real.exp (-t) : ℝ) : ℂ) at hd_c
      rw [hd_c]
      push_cast
      ring
    simpa [expDiffOp_succ, expDiffOp_zero, example1Λ, Fin.init] using hstep4
  have heq : g = fundamentalFun example1Λ := by
    refine fundamentalFun_unique (mem_expPolySpace_iff.mpr ⟨hg_cont, hLop⟩) ?_ ?_
    · intro j hj
      rw [show g = fun t : ℝ ↦ (example1FunR t : ℂ) from rfl,
        iteratedDeriv_ofReal_comp hcr j 0]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [example1FunR]; norm_num
      · simp [hd1]
      · simp [hd2]
    · rw [show g = fun t : ℝ ↦ (example1FunR t : ℂ) from rfl,
        iteratedDeriv_ofReal_comp hcr 3 0, hd3]
      norm_num
  rw [← heq]
  simp only [g, example1FunR_eq_sinh]

/-- Real part of `fundamentalFun example1Λ` in closed form. -/
theorem example1_re (x : ℝ) :
    (fundamentalFun example1Λ x).re =
      (1 / 4 : ℝ) * (Real.exp x * (2 * x - 3) - Real.exp (-x) + 4) := by
  rw [example1_fundamentalFun, Complex.ofReal_re, ← example1FunR_eq_sinh]
  rfl

/-- First derivative of `fundamentalFun example1Λ` in closed form. -/
theorem example1_firstDeriv_re (x : ℝ) :
    (iteratedDeriv 1 (fundamentalFun example1Λ) x).re =
      (1 / 4 : ℝ) * (Real.exp x * (2 * x - 1) + Real.exp (-x)) := by
  have hfun : (fun t : ℝ ↦ (fundamentalFun example1Λ t).re) = example1FunR := funext example1_re
  rw [re_iteratedDeriv_fundamentalFun, hfun, example1FunR_iteratedDerivs.1]

/-- Second derivative of `fundamentalFun example1Λ` in closed form. -/
theorem example1_secondDeriv_re (x : ℝ) :
    (iteratedDeriv 2 (fundamentalFun example1Λ) x).re =
      (1 / 4 : ℝ) * (Real.exp x * (2 * x + 1) - Real.exp (-x)) := by
  have hfun : (fun t : ℝ ↦ (fundamentalFun example1Λ t).re) = example1FunR := funext example1_re
  rw [re_iteratedDeriv_fundamentalFun, hfun, example1FunR_iteratedDerivs.2.1]

/-- Third derivative of `fundamentalFun example1Λ` in closed form. -/
theorem example1_thirdDeriv_re (x : ℝ) :
    (iteratedDeriv 3 (fundamentalFun example1Λ) x).re =
      (1 / 4 : ℝ) * (Real.exp x * (2 * x + 3) + Real.exp (-x)) := by
  have hfun : (fun t : ℝ ↦ (fundamentalFun example1Λ t).re) = example1FunR := funext example1_re
  rw [re_iteratedDeriv_fundamentalFun, hfun, example1FunR_iteratedDerivs.2.2.1]

/-- Fourth derivative of `fundamentalFun example1Λ` in closed form (`main.tex` lines 732–733). -/
theorem example1_fourthDeriv_re (x : ℝ) :
    (iteratedDeriv 4 (fundamentalFun example1Λ) x).re =
      Real.exp x + (1 / 2 : ℝ) * Real.sinh x + (1 / 2 : ℝ) * x * Real.exp x := by
  have hfun : (fun t : ℝ ↦ (fundamentalFun example1Λ t).re) = example1FunR := funext example1_re
  rw [re_iteratedDeriv_fundamentalFun, hfun, example1FunR_iteratedDerivs.2.2.2]
  dsimp only
  rw [Real.sinh_eq]
  ring

/-- In `Example1`, $\Phi_{\Lambda_3}^{(4)}(x) > 0$ for all $x \ge 0$. -/
theorem example1_fourthDeriv_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < (iteratedDeriv 4 (fundamentalFun example1Λ) x).re := by
  rw [example1_fourthDeriv_re x]
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h3 : 0 ≤ (1 / 2 : ℝ) * x * Real.exp x := by positivity
  linarith

/-- In `Example1`, $E_{\Lambda_3}$ is an extended Chebyshev space over $\mathbb{R}$. -/
theorem example1_chebyshev : IsExtendedChebyshevSpace example1Λ Set.univ := by
  have hΛ : example1Λ = Complex.ofReal ∘ ![(-1 : ℝ), 1, 0, 1] := by
    ext i; fin_cases i <;> simp [example1Λ]
  rw [hΛ]
  exact isExtendedChebyshevSpace_of_real _

/-- Explicit hyperbolic expression for $F(x) = (\Phi_{\Lambda_3}'(x))^2 /
(\Phi_{\Lambda_3}''(x)\,\Phi_{\Lambda_3}(x))$ in `Example1` (`main.tex` lines 736–742). -/
theorem example1_ratio_eq (x : ℝ) :
    ((iteratedDeriv 1 (fundamentalFun example1Λ) x).re) ^ 2 /
        ((iteratedDeriv 2 (fundamentalFun example1Λ) x).re * (fundamentalFun example1Λ x).re) =
      2 * ((1 / 2 : ℝ) * Real.cosh x - (1 / 2 : ℝ) * Real.exp x +
          (1 / 2 : ℝ) * x * Real.exp x) ^ 2 /
        (((1 / 2 : ℝ) * Real.sinh x + (1 / 2 : ℝ) * x * Real.exp x) *
          (Real.exp x * (x - 2) + Real.sinh x + 2)) := by
  rw [example1_firstDeriv_re, example1_secondDeriv_re, example1_re]
  have hnum : (1 / 4 : ℝ) * (Real.exp x * (2 * x - 1) + Real.exp (-x)) =
      (1 / 2 : ℝ) * Real.cosh x - (1 / 2 : ℝ) * Real.exp x + (1 / 2 : ℝ) * x * Real.exp x := by
    rw [Real.cosh_eq]; ring
  have hd2 : (1 / 4 : ℝ) * (Real.exp x * (2 * x + 1) - Real.exp (-x)) =
      (1 / 2 : ℝ) * Real.sinh x + (1 / 2 : ℝ) * x * Real.exp x := by
    rw [Real.sinh_eq]; ring
  have hd0 : (1 / 4 : ℝ) * (Real.exp x * (2 * x - 3) - Real.exp (-x) + 4) =
      (1 / 2 : ℝ) * (Real.exp x * (x - 2) + Real.sinh x + 2) := by
    rw [Real.sinh_eq]; ring
  rw [hnum, hd2, hd0]
  set A := (1 / 2 : ℝ) * Real.cosh x - (1 / 2 : ℝ) * Real.exp x + (1 / 2 : ℝ) * x * Real.exp x
  set B := (1 / 2 : ℝ) * Real.sinh x + (1 / 2 : ℝ) * x * Real.exp x
  set C := Real.exp x * (x - 2) + Real.sinh x + 2
  calc
    A ^ 2 / (B * ((1 / 2 : ℝ) * C)) = (2 : ℝ) * A ^ 2 / (2 * (B * ((1 / 2 : ℝ) * C))) :=
      (mul_div_mul_left (A ^ 2) (B * ((1 / 2 : ℝ) * C)) two_ne_zero).symm
    _ = 2 * A ^ 2 / (B * C) := by congr 1; ring

/-- In `Example1`, for all $x > 0$,
$1 \le (\Phi_{\Lambda_3}'(x))^2 / (\Phi_{\Lambda_3}''(x)\,\Phi_{\Lambda_3}(x)) < 3/2$. -/
theorem example1_ratio_bounds {x : ℝ} (hx : 0 < x) :
    0 < (iteratedDeriv 2 (fundamentalFun example1Λ) x).re * (fundamentalFun example1Λ x).re ∧
    1 ≤ ((iteratedDeriv 1 (fundamentalFun example1Λ) x).re) ^ 2 /
      ((iteratedDeriv 2 (fundamentalFun example1Λ) x).re * (fundamentalFun example1Λ x).re) ∧
    ((iteratedDeriv 1 (fundamentalFun example1Λ) x).re) ^ 2 /
      ((iteratedDeriv 2 (fundamentalFun example1Λ) x).re * (fundamentalFun example1Λ x).re) <
      (3 / 2 : ℝ) := by
  have hconj : ∃ σ : Equiv.Perm (Fin 4), ∀ j, star (example1Λ j) = example1Λ (σ j) :=
    ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simp [example1Λ]⟩
  have hcheb : IsExtendedChebyshevSpace example1Λ (Set.Ico 0 (x + 1)) :=
    example1_chebyshev.mono (Set.subset_univ _)
  have hx_Ioo : x ∈ Set.Ioo 0 (x + 1) := ⟨hx, by linarith⟩
  have hpos_Phi : 0 < (fundamentalFun example1Λ x).re :=
    fundamentalFun_pos_of_chebyshev hconj hcheb hx_Ioo
  have h2_pos : 0 < (iteratedDeriv 2 (fundamentalFun example1Λ) x).re := by
    rw [example1_secondDeriv_re x]
    have hmul : Real.exp (-x) < Real.exp x :=
      Real.exp_lt_exp.mpr (by linarith)
    have hprod : 0 < Real.exp x * (2 * x) := mul_pos (Real.exp_pos x) (by linarith)
    linarith
  have hdenom_pos : 0 < (iteratedDeriv 2 (fundamentalFun example1Λ) x).re *
      (fundamentalFun example1Λ x).re := mul_pos h2_pos hpos_Phi
  have hlow := secondDeriv_mul_le_deriv_sq_of_chebyshev hconj hcheb hx_Ioo
  have hΛ_ne : example1Λ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1
    simp [example1Λ] at h1
  have hup := turan_ineq_fundamentalFun (n := 3) (by omega) hΛ_ne hconj (B := x)
    (fun t ht ↦ (example1_fourthDeriv_pos ht.1).le) ⟨hx, le_rfl⟩
  have hratio_eq : (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1)) = (3 / 2 : ℝ) := by norm_num
  rw [hratio_eq] at hup
  refine ⟨hdenom_pos, ?_, ?_⟩
  · exact (one_le_div hdenom_pos).mpr hlow
  · exact (div_lt_iff₀ hdenom_pos).mpr (by linarith)

private theorem exp_three_fifths_bounds :
    (1.822118 : ℝ) < Real.exp (3 / 5) ∧ Real.exp (3 / 5) < (1.822119 : ℝ) := by
  constructor
  · have hpow : (1.822118 : ℝ) ^ 5 < (Real.exp (3 / 5)) ^ 5 := by
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (3 / 5 : ℝ) = (3 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      have he3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
      linarith [show (1.822118 : ℝ) ^ 5 < (2.7182818283 : ℝ) ^ 3 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow
  · have hpow : (Real.exp (3 / 5)) ^ 5 < (1.822119 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (3 / 5 : ℝ) = (3 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      have he3 : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.7182818286 : ℝ) ^ 3 < (1.822119 : ℝ) ^ 5 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow

private theorem example1_neg_point_eval :
    let e : ℝ := Real.exp (3 / 5)
    (fundamentalFun example1Λ (-3 / 5)).re = (-5 * e ^ 2 + 20 * e - 21) / (20 * e) ∧
    (iteratedDeriv 1 (fundamentalFun example1Λ) (-3 / 5)).re = (5 * e ^ 2 - 11) / (20 * e) ∧
    (iteratedDeriv 2 (fundamentalFun example1Λ) (-3 / 5)).re = (-5 * e ^ 2 - 1) / (20 * e) := by
  set e : ℝ := Real.exp (3 / 5)
  have he_pos : 0 < e := Real.exp_pos _
  have hu : Real.exp (-3 / 5 : ℝ) = e⁻¹ := by
    rw [show (-3 / 5 : ℝ) = -(3 / 5) by ring, Real.exp_neg]
  have hneg : Real.exp (-(-3 / 5 : ℝ)) = e := by rw [show -(-3 / 5 : ℝ) = 3 / 5 by ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [example1_re (-3 / 5 : ℝ), hu, hneg]; field_simp [he_pos.ne']; ring
  · rw [example1_firstDeriv_re (-3 / 5 : ℝ), hu, hneg]; field_simp [he_pos.ne']; ring
  · rw [example1_secondDeriv_re (-3 / 5 : ℝ), hu, hneg]; field_simp [he_pos.ne']; ring

private theorem example1_neg_point_thirdDeriv :
    (iteratedDeriv 3 (fundamentalFun example1Λ) (-3 / 5)).re =
      (5 * (Real.exp (3 / 5)) ^ 2 + 9) / (20 * Real.exp (3 / 5)) := by
  set e : ℝ := Real.exp (3 / 5)
  have he_pos : 0 < e := Real.exp_pos _
  have hu : Real.exp (-3 / 5 : ℝ) = e⁻¹ := by
    rw [show (-3 / 5 : ℝ) = -(3 / 5) by ring, Real.exp_neg]
  have hneg : Real.exp (-(-3 / 5 : ℝ)) = e := by rw [show -(-3 / 5 : ℝ) = 3 / 5 by ring]
  rw [example1_thirdDeriv_re (-3 / 5 : ℝ), hu, hneg]
  field_simp [he_pos.ne']
  ring

/-- In `Example1`, at $x = -3/5$, the ratio exceeds $3/2$ and `turanSubmatrix example1Λ (-3/5)`
is not positive definite (`main.tex` lines 746–748). -/
theorem example1_neg_point :
    0 < (iteratedDeriv 2 (fundamentalFun example1Λ) (-3 / 5)).re *
        (fundamentalFun example1Λ (-3 / 5)).re ∧
    (3 / 2 : ℝ) <
      ((iteratedDeriv 1 (fundamentalFun example1Λ) (-3 / 5)).re) ^ 2 /
        ((iteratedDeriv 2 (fundamentalFun example1Λ) (-3 / 5)).re *
          (fundamentalFun example1Λ (-3 / 5)).re) ∧
    ¬ (turanSubmatrix example1Λ (-3 / 5)).PosDef := by
  obtain ⟨he_gt, he_lt⟩ := exp_three_fifths_bounds
  obtain ⟨h0', h1', h2'⟩ := example1_neg_point_eval
  set e : ℝ := Real.exp (3 / 5)
  have he_pos : 0 < e := Real.exp_pos _
  have hphi_neg : -5 * e ^ 2 + 20 * e - 21 < 0 := by nlinarith [he_gt, he_lt]
  have h2_neg : -5 * e ^ 2 - 1 < 0 := by nlinarith [he_gt]
  have h20e_pos : 0 < 20 * e := mul_pos (by norm_num) he_pos
  have hdenom_pos : 0 < (iteratedDeriv 2 (fundamentalFun example1Λ) (-3 / 5)).re *
      (fundamentalFun example1Λ (-3 / 5)).re := by
    rw [h2', h0']
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos h2_neg h20e_pos)
      (div_neg_of_neg_of_pos hphi_neg h20e_pos)
  have hpoly_pos : 0 < -25 * e ^ 4 + 300 * e ^ 3 - 550 * e ^ 2 + 60 * e + 179 := by
    have he2_lo : (3.3201 : ℝ) < e ^ 2 := by nlinarith [he_gt]
    have he2_hi : e ^ 2 < (3.3202 : ℝ) := by nlinarith [he_lt]
    have he3_lo : (6.0496 : ℝ) < e ^ 3 := by nlinarith [he_gt, he2_lo]
    have he4_hi : e ^ 4 < (11.024 : ℝ) := by nlinarith [he2_hi]
    nlinarith [he_gt, he_lt, he2_lo, he2_hi, he3_lo, he4_hi]
  have hstrict : (3 / 2 : ℝ) * ((iteratedDeriv 2 (fundamentalFun example1Λ) (-3 / 5)).re *
        (fundamentalFun example1Λ (-3 / 5)).re) <
      ((iteratedDeriv 1 (fundamentalFun example1Λ) (-3 / 5)).re) ^ 2 := by
    rw [h1', h2', h0', ← sub_pos]
    have hdiff : ((5 * e ^ 2 - 11) / (20 * e)) ^ 2 -
        (3 / 2 : ℝ) * (((-5 * e ^ 2 - 1) / (20 * e)) *
          ((-5 * e ^ 2 + 20 * e - 21) / (20 * e))) =
        (-25 * e ^ 4 + 300 * e ^ 3 - 550 * e ^ 2 + 60 * e + 179) / (800 * e ^ 2) := by
      field_simp [he_pos.ne']; ring
    rw [hdiff]
    exact div_pos hpoly_pos (mul_pos (by norm_num) (sq_pos_of_pos he_pos))
  refine ⟨hdenom_pos, (lt_div_iff₀ hdenom_pos).mpr hstrict, fun hpd ↦ ?_⟩
  have hdet := hpd.det_pos
  have hdet_eq : (turanSubmatrix example1Λ (-3 / 5)).det =
      4 * ((3 / 2 : ℝ) * ((iteratedDeriv 2 (fundamentalFun example1Λ) (-3 / 5)).re *
          (fundamentalFun example1Λ (-3 / 5)).re) -
        ((iteratedDeriv 1 (fundamentalFun example1Λ) (-3 / 5)).re) ^ 2) := by
    rw [Matrix.det_fin_two]
    simp only [turanSubmatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, add_zero, zero_add,
      show (3 : ℕ) - 2 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl, show 1 + 2 = 3 from rfl,
      show 2 - 0 = 2 from rfl, show 2 - 2 = 0 from rfl, iteratedDeriv_zero, Nat.factorial_one,
      Nat.factorial_two, show Nat.factorial 3 = 6 by rfl]
    norm_num
    ring
  rw [hdet_eq] at hdet
  linarith

/-- Numerical approximation $|F(-0.6) - 1.5387| < 10^{-4}$ in `Example1`
(`main.tex` lines 746–747). -/
theorem example1_ratio_neg_point_approx :
    |((iteratedDeriv 1 (fundamentalFun example1Λ) (-3 / 5)).re) ^ 2 /
        ((iteratedDeriv 2 (fundamentalFun example1Λ) (-3 / 5)).re *
          (fundamentalFun example1Λ (-3 / 5)).re) - 1.5387| < 1 / 10000 := by
  obtain ⟨he_gt, he_lt⟩ := exp_three_fifths_bounds
  obtain ⟨h0', h1', h2'⟩ := example1_neg_point_eval
  set e : ℝ := Real.exp (3 / 5)
  have he_pos : 0 < e := Real.exp_pos _
  have hden_pos : 0 < (-5 * e ^ 2 - 1) * (-5 * e ^ 2 + 20 * e - 21) := by
    have hphi_neg : -5 * e ^ 2 + 20 * e - 21 < 0 := by nlinarith [he_gt, he_lt]
    have h2_neg : -5 * e ^ 2 - 1 < 0 := by nlinarith [he_gt]
    exact mul_pos_of_neg_of_neg h2_neg hphi_neg
  have hrat : ((iteratedDeriv 1 (fundamentalFun example1Λ) (-3 / 5)).re) ^ 2 /
        ((iteratedDeriv 2 (fundamentalFun example1Λ) (-3 / 5)).re *
          (fundamentalFun example1Λ (-3 / 5)).re) =
      (5 * e ^ 2 - 11) ^ 2 / ((-5 * e ^ 2 - 1) * (-5 * e ^ 2 + 20 * e - 21)) := by
    rw [h1', h2', h0']
    field_simp [he_pos.ne']
  rw [hrat, abs_lt]
  have he2_lo : (1.822118 : ℝ) ^ 2 < e ^ 2 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  have he2_hi : e ^ 2 < (1.822119 : ℝ) ^ 2 := pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
  have he3_lo : (1.822118 : ℝ) ^ 3 < e ^ 3 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  have he3_hi : e ^ 3 < (1.822119 : ℝ) ^ 3 := pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
  have he4_lo : (1.822118 : ℝ) ^ 4 < e ^ 4 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  have he4_hi : e ^ 4 < (1.822119 : ℝ) ^ 4 := pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hden_pos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos]
    nlinarith

/-- In `Example1`, the Hankel matrix $H_{3,1}(-3/5)$ from `ThmMain2` is not positive definite
(`main.tex` lines 748–749). -/
theorem example1_hankelMatrix_not_posDef_neg_point :
    ¬ (hankelMatrix example1Λ 1 (-3 / 5)).PosDef := by
  intro hpd
  have hdet := hpd.det_pos
  obtain ⟨he_gt, he_lt⟩ := exp_three_fifths_bounds
  obtain ⟨_, h1', h2'⟩ := example1_neg_point_eval
  have h3' := example1_neg_point_thirdDeriv
  set e : ℝ := Real.exp (3 / 5)
  have he_pos : 0 < e := Real.exp_pos _
  have hdet_eq : (hankelMatrix example1Λ 1 (-3 / 5)).det =
      (25 * e ^ 4 - 30 * e ^ 2 - 199) / (400 * e ^ 2) := by
    rw [Matrix.det_fin_two]
    simp only [hankelMatrix_apply, Fin.val_zero, Fin.val_one, add_zero, zero_add,
      show 1 + 1 = 2 from rfl, show 3 - 0 = 3 from rfl, show 3 - 1 = 2 from rfl,
      show 3 - 2 = 1 from rfl, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, one_mul]
    rw [h1', h2', h3']
    field_simp [he_pos.ne']
    ring
  have he2_lo : (1.822118 : ℝ) ^ 2 < e ^ 2 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  have he4_hi : e ^ 4 < (1.822119 : ℝ) ^ 4 := pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
  have hnum_neg : 25 * e ^ 4 - 30 * e ^ 2 - 199 < 0 := by nlinarith
  have hdet_neg : (hankelMatrix example1Λ 1 (-3 / 5)).det < 0 := by
    rw [hdet_eq]
    exact div_neg_of_neg_of_pos hnum_neg (mul_pos (by norm_num) (sq_pos_of_pos he_pos))
  linarith

end Example1

end Papers.arxiv_2409_18136
