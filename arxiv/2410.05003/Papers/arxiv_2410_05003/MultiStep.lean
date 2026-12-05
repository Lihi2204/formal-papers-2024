module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Grandati, Christiane Quesne, "$m$-step
   rational extensions of the trigonometric Darboux-Pöschl-Teller potential based on para-Jacobi
   polynomials", arXiv:2410.05003, https://arxiv.org/abs/2410.05003. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.ParaJacobi
public import Papers.arxiv_2410_05003.Basic
public import Papers.arxiv_2410_05003.SpectralTools

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Step Regular Rational Extensions of the TDPT Potential

Formalizes Section VI.A–B of `arXiv:2410.05003v2` (*"$m$-step rational extensions of the
trigonometric Darboux–Pöschl–Teller potential based on para-Jacobi polynomials"*, Yves Grandati and
Christiane Quesne, J. Math. Phys. 66 (2025) 102101), together with the seed basis decomposition
(Eqs. (3.10)–(3.11)) and step-by-step Darboux chain potential recurrence (Eqs. (2.7) & (6.1)–(6.2)):

1. **Seed basis, `R` matrix, and polynomial Wronskian (Eqs. (3.10)–(3.11), (6.6)–(6.10) & (6.31))**:
   `tdptParaJacobi_basis_solutions`, `multiStepMultiShiftCoeff_prod`, `multiStepRMatrix`,
   `multiStepWronskianPoly`, `multiStepWronskianPoly_ne_zero_and_natDegree`,
   `eval_multiStepWronskianPoly`, and `multiStep_analyticWronskian_eq`.
2. **Falling-factorial Vandermonde determinant `D(n₁, ..., n_m) > 0` (Eq. (6.15))**:
   `multiStepVandermondeMatrix`, `multiStepVandermondeDet`,
   `multiStepVandermondeDet_eq_vandermonde`, and `multiStepVandermondeDet_pos`.
3. **Exact boundary Wronskian determinants at `z = ±1` (Eqs. (6.11)–(6.21))**:
   `det_multiStepRMatrix_neg_one` (Eq. (6.14)) and `det_multiStepRMatrix_one` (repaired Eq. (6.21)).
4. **Inductive regularity & nodelessness equivalence (Eqs. (6.3)–(6.5) & (6.22)–(6.28))**:
   `multiStepStepCond`, `multiStepRegCond`, `exists_multiStepRegCond`,
   `multiStep_nodeless_iff`, `multiStep_analyticWronskian_ne_zero_of_regCond`, and
   `multiStep_analyticWronskian_nodeless_iff`.
5. **`m`-step extended potential & chain recurrences (Eqs. (2.7), (6.1)–(6.2) & (6.29)–(6.33))**:
   `sum_tdptStepEnergy_one`, `multiStepPotential`, `multiStepPotential_succ_eq_darbouxPotential`,
   `continuousOn_multiStepPotential`, `multiStepPotential_eq`, and
   `multiStepPotential_eq_of_regCond`.

## Source correspondence

* `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101):
  - Eqs. (2.7) & (6.1)–(6.2): `multiStepPotential_succ_eq_darbouxPotential`.
  - Eqs. (3.10)–(3.11): `tdptParaJacobi_basis_solutions`.
  - Eqs. (6.3)–(6.5) & (6.11): `multiStep_nodeless_iff`, `multiStep_analyticWronskian_nodeless_iff`.
  - Eqs. (6.6)–(6.8): `multiStepMultiShiftCoeff_prod`.
  - Eqs. (6.9)–(6.10): `multiStepWronskianPoly`, `multiStepRMatrix`, `eval_multiStepWronskianPoly`.
  - Eqs. (6.12)–(6.14): `det_multiStepRMatrix_neg_one`.
  - Eq. (6.15): `multiStepVandermondeMatrix`, `multiStepVandermondeDet`,
    `multiStepVandermondeDet_pos`.
  - Eqs. (6.16)–(6.21): `det_multiStepRMatrix_one`.
  - Eqs. (6.22)–(6.28): `multiStepStepCond`, `multiStepRegCond`, `exists_multiStepRegCond`.
  - Eqs. (6.29)–(6.33): `multiStepPotential`, `multiStep_analyticWronskian_eq`,
    `sum_tdptStepEnergy_one`, `multiStepPotential_eq`, `multiStepPotential_eq_of_regCond`.
-/

@[expose] public section

noncomputable section

open Finset Filter Matrix Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

private lemma paraJacobiFalling_zero {m : ℕ} :
    Polynomial.paraJacobiFalling ℝ m 0 = 1 := by
  rw [Polynomial.paraJacobiFalling_def, Nat.descFactorial_zero, Nat.cast_one]

private lemma paraJacobiFalling_pos {m k : ℕ} (h : k ≤ m) :
    0 < Polynomial.paraJacobiFalling ℝ m k := by
  rw [Polynomial.paraJacobiFalling_def]
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h)

private lemma paraJacobiFalling_ne_zero {m k : ℕ} (h : k ≤ m) :
    Polynomial.paraJacobiFalling ℝ m k ≠ 0 :=
  (paraJacobiFalling_pos h).ne'

private lemma paraJacobiFalling_eq_zero_of_lt {m k : ℕ} (h : m < k) :
    Polynomial.paraJacobiFalling ℝ m k = 0 := by
  rw [Polynomial.paraJacobiFalling_def, Nat.descFactorial_of_lt h, Nat.cast_zero]

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have hab : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by rw [← pow_add]; exact h.neg_one_pow
  have hbb : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ a * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ b) := by rw [hbb, mul_one]
    _ = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by rw [mul_assoc]
    _ = (-1 : ℝ) ^ b := by rw [hab, one_mul]

/-! ### 1. Seed Basis, Multi-Step `R` Matrix, and Polynomial Wronskian (Eqs. (6.6)–(6.10)) -/

/-- Linearly independent seed basis decomposition for the general quasipolynomial para-Jacobi
solution at energy `E_{-n-1}(N, M)` (Eqs. (3.10)–(3.11)): the two parameter-free basis functions
`ψ₁(x) = ψ_{-n-1}(x; N, M; 0)` and `ψ₂(x) = ψ_{-n-1}(x; N, M; 1) - ψ_{-n-1}(x; N, M; 0)` both
solve `-ψ'' + V(x; N, M) ψ = E_{-n-1}(N, M) ψ` on `(0, π/2)`, span every para-Jacobi seed via
`ψ_{-n-1}(x; N, M; λ) = ψ₁(x) + λ ψ₂(x)`, and have nonvanishing polynomial Wronskian. -/
theorem tdptParaJacobi_basis_solutions (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) :
    let ψ₁ : ℝ → ℝ := tdptParaJacobiWave N M n 0
    let ψ₂ : ℝ → ℝ := fun x ↦ tdptParaJacobiWave N M n 1 x - tdptParaJacobiWave N M n 0 x
    (∀ x ∈ Set.Ioo 0 (π / 2),
      ODE.schrodingerOp (tdptPotential N M) ψ₁ x = tdptNegEnergy N M n * ψ₁ x) ∧
    (∀ x ∈ Set.Ioo 0 (π / 2),
      ODE.schrodingerOp (tdptPotential N M) ψ₂ x = tdptNegEnergy N M n * ψ₂ x) ∧
    (∀ (lam x : ℝ), tdptParaJacobiWave N M n lam x = ψ₁ x + lam * ψ₂ x) ∧
    polyWronskian
      ![Polynomial.paraJacobiPoly ℝ N M n 0,
        Polynomial.paraJacobiPoly ℝ N M n 1 - Polynomial.paraJacobiPoly ℝ N M n 0] ≠ 0 := by
  let P₁ : ℝ[X] := Polynomial.paraJacobiPoly ℝ N M n 0
  let P₂ : ℝ[X] := Polynomial.paraJacobiPoly ℝ N M n 1 - Polynomial.paraJacobiPoly ℝ N M n 0
  dsimp only
  refine ⟨fun x hx ↦ schrodingerOp_tdptParaJacobiWave N M n hN hM 0 hx, fun x hx ↦ ?_,
    fun lam x ↦ ?_, ?_⟩
  · have hfn : (fun t ↦ tdptParaJacobiWave N M n 1 t - tdptParaJacobiWave N M n 0 t) =
        fun t ↦ tdptParaJacobiWave N M n 1 t + (-tdptParaJacobiWave N M n 0 t) :=
      funext fun _ ↦ sub_eq_add_neg _ _
    rw [hfn, ODE.schrodingerOp_add ((contDiffAt_tdptParaJacobiWave N M n 1 hx).of_le le_top)
      (((contDiffAt_tdptParaJacobiWave N M n 0 hx).of_le le_top).neg),
      ODE.schrodingerOp_neg, schrodingerOp_tdptParaJacobiWave N M n hN hM 1 hx,
      schrodingerOp_tdptParaJacobiWave N M n hN hM 0 hx]
    ring
  · have hpoly : Polynomial.paraJacobiPoly ℝ N M n lam = P₁ + C lam * P₂ := by
      simp only [P₁, P₂, Polynomial.paraJacobiPoly_def, hnm, ↓reduceIte, zero_mul, one_mul,
        map_zero, map_mul]
      ring
    simp only [tdptParaJacobiWave_def]
    rw [hpoly]
    simp only [P₁, P₂, eval_add, eval_mul, eval_sub, eval_C]
    ring
  · have hn1 : 1 ≤ n := le_trans hN1 hN
    have hP₁_deg : P₁.natDegree = n := Polynomial.natDegree_paraJacobiPoly ℝ N M n hN hM 0
    have hP₁_ne : P₁ ≠ 0 := Polynomial.paraJacobiPoly_ne_zero ℝ N M n hN hM 0
    have hP₂_ev : P₂.eval (-1) = (-1 : ℝ) ^ n * Polynomial.paraJacobiBoundaryConst ℝ N M n := by
      dsimp only [P₂]
      rw [eval_sub, Polynomial.eval_neg_one_paraJacobiPoly ℝ N M n hM1 hN hM hnm 1,
        Polynomial.eval_neg_one_paraJacobiPoly ℝ N M n hM1 hN hM hnm 0]
      ring
    have hP₂_ne : P₂ ≠ 0 := fun h0 ↦ by
      rw [h0, eval_zero] at hP₂_ev
      exact mul_ne_zero (pow_ne_zero n (by norm_num))
        (Polynomial.paraJacobiBoundaryConst_pos ℝ N M n).ne' hP₂_ev.symm
    have hP₂_eq : P₂ =
        C (((-2 : ℝ) ^ n * (((2 * n - N - M + 1)! : ℕ) : ℝ) *
          (((N + M - 1 - n)! : ℕ) : ℝ)) / ((n ! : ℕ) : ℝ)) *
          Polynomial.jacobiPoly ℝ (-(N : ℝ)) (-(M : ℝ)) (N + M - 1 - n) := by
      dsimp only [P₂]
      rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ N M n hN hM hnm 1,
        Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ N M n hN hM hnm 0,
        one_mul, zero_mul, map_zero, zero_mul, add_zero]
      ring
    have hP₂_deg : P₂.natDegree < n := by
      rw [hP₂_eq]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
        ((Polynomial.natDegree_jacobiPoly_le ℝ _ _ (N + M - 1 - n)).trans_lt (by omega))
    change polyWronskian ![P₁, P₂] ≠ 0
    rcases eq_or_ne P₂.natDegree 0 with hd0 | hd_pos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hP₂_ne ⊢
      have hc0 : P₂.coeff 0 ≠ 0 := fun hc ↦ hP₂_ne (by rw [hc, map_zero])
      have hW2 : polyWronskian ![P₁, C (P₂.coeff 0)] = -(C (P₂.coeff 0) * P₁.derivative) := by
        rw [polyWronskian_def, Matrix.det_fin_two]
        simp only [polyWronskianMatrix_def, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Function.iterate_zero, Function.iterate_one, id_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, derivative_C]
        ring
      rw [hW2, neg_ne_zero]
      refine mul_ne_zero (C_ne_zero.mpr hc0) fun hder0 ↦ ?_
      have hcn : P₁.coeff n = 1 := by
        rw [← hP₁_deg, ← leadingCoeff,
          (Polynomial.monic_paraJacobiPoly ℝ N M n hN hM 0).leadingCoeff]
      have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (n - 1)) hder0
      rw [coeff_derivative, coeff_zero, show n - 1 + 1 = n by omega, hcn, one_mul] at hcoeff
      have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) + 1 := by positivity
      exact hpos.ne' hcoeff
    · refine (natDegree_and_leadingCoeff_polyWronskian ![P₁, P₂]
        (fun j ↦ by rcases j with ⟨_ | _ | _, hj⟩ <;> [exact hP₁_ne; exact hP₂_ne; omega])
        (fun j ↦ by
          rcases j with ⟨_ | _ | _, hj⟩
          · simpa [hP₁_deg] using hn1
          · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd_pos)
          · omega) ?_).1
      intro j₁ j₂ hj
      induction j₁ using Fin.cases with
      | zero =>
        induction j₂ using Fin.cases with
        | zero => rfl
        | succ k₂ =>
          rcases k₂ with ⟨_ | _, hk₂⟩ <;> [skip; omega]
          change P₁.natDegree = P₂.natDegree at hj
          omega
      | succ k₁ =>
        rcases k₁ with ⟨_ | _, hk₁⟩ <;> [skip; omega]
        induction j₂ using Fin.cases with
        | zero =>
          change P₂.natDegree = P₁.natDegree at hj
          omega
        | succ k₂ =>
          rcases k₂ with ⟨_ | _, hk₂⟩ <;> [rfl; omega]

private lemma prod_range_sub_eq_paraJacobiFalling (a k : ℕ) :
    (∏ r ∈ Finset.range k, ((a - r : ℕ) : ℝ)) = Polynomial.paraJacobiFalling ℝ a k := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Polynomial.paraJacobiFalling_def,
      Polynomial.paraJacobiFalling_def, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]

/-- Product formula for the iterated para-Jacobi derivative parameter-shift multiplier
`A_n^{(N,M;k)} = ∏_{r=0}^{k-1} a_{n - r}^{(N - r, M - r)}` (Eq. (6.7)). -/
theorem multiStepMultiShiftCoeff_prod (N M n k : ℕ) (hkN : k ≤ N) (hkM : k ≤ M)
    (hkn : k ≤ n) (hnm : n < N + M) :
    (∏ r ∈ Finset.range k, Polynomial.paraJacobiShiftCoeff ℝ (N - r) (M - r) (n - r)) =
      Polynomial.paraJacobiMultiShiftCoeff ℝ N M n k := by
  set d : ℕ := N + M - n - 1
  have hd_eq : (d : ℝ) = (N : ℝ) + (M : ℝ) - (n : ℝ) - 1 := by
    dsimp only [d]
    rw [Nat.cast_sub (by omega : 1 ≤ N + M - n), Nat.cast_sub hnm.le]
    push_cast; ring
  rcases le_or_gt k (d + 1) with hkd | hdk
  · have hfac : ∀ r ∈ Finset.range k,
        Polynomial.paraJacobiShiftCoeff ℝ (N - r) (M - r) (n - r) =
          ((d - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) := by
      intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      rw [Polynomial.paraJacobiShiftCoeff_def, Nat.cast_sub (le_trans hrk.le hkM),
        Nat.cast_sub (le_trans hrk.le hkN), Nat.cast_sub (le_trans hrk.le hkn),
        Nat.cast_sub (by omega : r ≤ d), hd_eq]
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib,
      prod_range_sub_eq_paraJacobiFalling d k, prod_range_sub_eq_paraJacobiFalling n k,
      Polynomial.paraJacobiMultiShiftCoeff_def]
  · have hdk' : d < k := by omega
    have hmem : d ∈ Finset.range k := Finset.mem_range.mpr hdk'
    have hzero : Polynomial.paraJacobiShiftCoeff ℝ (N - d) (M - d) (n - d) = 0 := by
      rw [Polynomial.paraJacobiShiftCoeff_def, Nat.cast_sub (le_trans hdk'.le hkM),
        Nat.cast_sub (le_trans hdk'.le hkN), Nat.cast_sub (le_trans hdk'.le hkn),
        show ((M : ℝ) - (d : ℝ)) + ((N : ℝ) - (d : ℝ)) - ((n : ℝ) - (d : ℝ)) - 1 =
          (N : ℝ) + (M : ℝ) - (n : ℝ) - 1 - (d : ℝ) by ring, ← hd_eq, sub_self, zero_div]
    rw [Finset.prod_eq_zero hmem hzero, Polynomial.paraJacobiMultiShiftCoeff_def,
      show N + M - n - 1 = d from rfl, paraJacobiFalling_eq_zero_of_lt hdk', zero_div]

/-- The `m × m` para-Jacobi derivative matrix `R(z; λ₁, ..., λ_m)` whose `(i, j)` entry is
`(n_j)_i p_{n_j - i}^{(-N + i, -M + i)}(z; A_j^{(i)} λ_j)` (Eq. (6.10)). -/
def multiStepRMatrix (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) (z : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    Polynomial.paraJacobiFalling ℝ (n j) i.val *
      (Polynomial.paraJacobiPoly ℝ (N - i.val) (M - i.val) (n j - i.val)
        (Polynomial.paraJacobiMultiShiftCoeff ℝ N M (n j) i.val * lam j)).eval z

/-- Definitional formula for `multiStepRMatrix`. -/
theorem multiStepRMatrix_def (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) (z : ℝ) :
    multiStepRMatrix N M n lam z =
      Matrix.of fun i j ↦
        Polynomial.paraJacobiFalling ℝ (n j) i.val *
          (Polynomial.paraJacobiPoly ℝ (N - i.val) (M - i.val) (n j - i.val)
            (Polynomial.paraJacobiMultiShiftCoeff ℝ N M (n j) i.val * lam j)).eval z :=
  rfl

/-- Entry formula for `multiStepRMatrix` (Eq. (6.9)). -/
@[simp, grind =]
theorem multiStepRMatrix_apply (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) (z : ℝ)
    (i j : Fin m) :
    multiStepRMatrix N M n lam z i j =
      Polynomial.paraJacobiFalling ℝ (n j) i.val *
        (Polynomial.paraJacobiPoly ℝ (N - i.val) (M - i.val) (n j - i.val)
          (Polynomial.paraJacobiMultiShiftCoeff ℝ N M (n j) i.val * lam j)).eval z :=
  rfl

/-- Multi-step para-Jacobi polynomial Wronskian
`W(p_{n₁}^{(-N,-M)}(X; λ₁), ..., p_{n_m}^{(-N,-M)}(X; λ_m)) ∈ ℝ[X]` (Eq. (6.9)). -/
def multiStepWronskianPoly (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) : ℝ[X] :=
  polyWronskian (fun j ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j))

/-- Definitional formula for `multiStepWronskianPoly`. -/
theorem multiStepWronskianPoly_def (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) :
    multiStepWronskianPoly N M n lam =
      polyWronskian (fun j ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)) :=
  rfl

/-- Nonvanishing and exact degree of `multiStepWronskianPoly` when `m ≤ N`, `max N M ≤ n j`, and
`n` is injective. -/
theorem multiStepWronskianPoly_ne_zero_and_natDegree (N M : ℕ) {m : ℕ}
    (hmN : m ≤ N) (n : Fin m → ℕ) (hn : ∀ j, max N M ≤ n j)
    (hinj : Function.Injective n) (lam : Fin m → ℝ) :
    multiStepWronskianPoly N M n lam ≠ 0 ∧
      (multiStepWronskianPoly N M n lam).natDegree = (∑ j, n j) - m * (m - 1) / 2 := by
  have hN : ∀ j, N ≤ n j := fun j ↦ le_trans (le_max_left N M) (hn j)
  have hM : ∀ j, M ≤ n j := fun j ↦ le_trans (le_max_right N M) (hn j)
  have hdeg : ∀ j, (Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)).natDegree = n j :=
    fun j ↦ Polynomial.natDegree_paraJacobiPoly ℝ N M (n j) (hN j) (hM j) (lam j)
  have hres := natDegree_and_leadingCoeff_polyWronskian
    (fun j ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j))
    (fun j ↦ Polynomial.paraJacobiPoly_ne_zero ℝ N M (n j) (hN j) (hM j) (lam j))
    (fun j ↦ by rw [hdeg j]; exact le_trans (by omega) (hN j))
    (fun j₁ j₂ h ↦ hinj (by simpa [hdeg] using h))
  refine ⟨hres.1, ?_⟩
  rw [multiStepWronskianPoly_def, hres.2]
  simp_rw [hdeg]

/-- Polynomial Wronskian evaluation identity `W(p_{n₁}^{(-N,-M)}, ..., p_{n_m}^{(-N,-M)} | z) =
det R(z; λ₁, ..., λ_m)` for `m ≤ N, M` and `max N M ≤ n j` (Eqs. (6.6)–(6.10)). -/
theorem eval_multiStepWronskianPoly (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn : ∀ j, max N M ≤ n j) (lam : Fin m → ℝ) (z : ℝ) :
    (multiStepWronskianPoly N M n lam).eval z = (multiStepRMatrix N M n lam z).det := by
  rw [multiStepWronskianPoly_def, polyWronskian_def]
  change (evalRingHom z)
    (polyWronskianMatrix fun j ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (evalRingHom z)
    (polyWronskianMatrix (fun j ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)) i j) =
    multiStepRMatrix N M n lam z i j
  rw [polyWronskianMatrix_def, Matrix.of_apply, coe_evalRingHom, multiStepRMatrix_apply,
    Polynomial.iterate_derivative_paraJacobiPoly ℝ i.val N M (n j) (by omega) (by omega)
      (le_trans (le_max_left N M) (hn j)) (le_trans (le_max_right N M) (hn j)) (lam j),
    eval_mul, eval_C]

/-- Analytic-to-polynomial Wronskian gauge identity on `(0, π/2)` (Eqs. (6.4) & (6.31)). -/
theorem multiStep_analyticWronskian_eq (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ODE.analyticWronskian (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t) x =
      (-2 : ℝ) ^ (m * (m - 1) / 2) * tdptNegOne N M x ^ m *
        Real.sin (2 * x) ^ (m * (m - 1) / 2) *
        (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x)) := by
  let F : Fin m → ℝ → ℝ :=
    fun j z ↦ (Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)).eval z
  have hfn : (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t) =
      fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t)) :=
    funext fun j ↦ funext fun t ↦ tdptParaJacobiWave_def N M (n j) (lam j) t
  rw [hfn, analyticWronskian_tdptNegOne_mul_comp_cos2 N M F hx
    (fun j ↦ (contDiffAt_poly_eval _ _).of_le le_top),
    multiStepWronskianPoly_def, eval_polyWronskian]

/-! ### 2. Falling-Factorial Vandermonde Determinant `D(n₁, ..., n_m) > 0` (Eq. (6.15)) -/

/-- Falling-factorial Vandermonde matrix with `(i, j)` entry `(n_j)_i (N + M - n_j - 1)_i`
(Eq. (6.15)). -/
def multiStepVandermondeMatrix (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    Polynomial.paraJacobiFalling ℝ (n j) i.val *
      Polynomial.paraJacobiFalling ℝ (N + M - n j - 1) i.val

/-- Definitional formula for `multiStepVandermondeMatrix`. -/
theorem multiStepVandermondeMatrix_def (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    multiStepVandermondeMatrix N M n =
      Matrix.of fun i j ↦
        Polynomial.paraJacobiFalling ℝ (n j) i.val *
          Polynomial.paraJacobiFalling ℝ (N + M - n j - 1) i.val :=
  rfl

/-- Entry formula for `multiStepVandermondeMatrix` (Eq. (6.15)). -/
@[simp, grind =]
theorem multiStepVandermondeMatrix_apply (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (i j : Fin m) :
    multiStepVandermondeMatrix N M n i j =
      Polynomial.paraJacobiFalling ℝ (n j) i.val *
        Polynomial.paraJacobiFalling ℝ (N + M - n j - 1) i.val :=
  rfl

/-- Determinant `D(n₁, ..., n_m)` of `multiStepVandermondeMatrix` (Eq. (6.15)). -/
def multiStepVandermondeDet (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) : ℝ :=
  (multiStepVandermondeMatrix N M n).det

/-- Definitional formula for `multiStepVandermondeDet`. -/
theorem multiStepVandermondeDet_def (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    multiStepVandermondeDet N M n = (multiStepVandermondeMatrix N M n).det :=
  rfl

private def shiftedProdPoly (S : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => shiftedProdPoly S k * (X - C ((k : ℝ) * (S - (k : ℝ))))

private lemma natDegree_and_monic_shiftedProdPoly (S : ℝ) (k : ℕ) :
    (shiftedProdPoly S k).natDegree = k ∧ (shiftedProdPoly S k).Monic := by
  induction k with
  | zero => simp [shiftedProdPoly]
  | succ k ih =>
    rw [shiftedProdPoly]
    have hm : (X - C ((k : ℝ) * (S - (k : ℝ)))).Monic := monic_X_sub_C _
    refine ⟨?_, ih.2.mul hm⟩
    rw [ih.2.natDegree_mul' hm.ne_zero, ih.1, natDegree_X_sub_C]

private lemma eval_shiftedProdPoly_eq (S : ℝ) (a b k : ℕ) (hab : (a : ℝ) + (b : ℝ) = S) :
    (shiftedProdPoly S k).eval ((a : ℝ) * (b : ℝ)) =
      Polynomial.paraJacobiFalling ℝ a k * Polynomial.paraJacobiFalling ℝ b k := by
  induction k with
  | zero =>
    rw [shiftedProdPoly, paraJacobiFalling_zero, paraJacobiFalling_zero, eval_one, mul_one]
  | succ k ih =>
    rw [shiftedProdPoly, eval_mul, eval_sub, eval_X, eval_C, ih]
    simp_rw [Polynomial.paraJacobiFalling_def, Nat.descFactorial_succ]
    rcases lt_or_ge a k with hak | hka
    · simp [Nat.descFactorial_of_lt hak]
    · rcases lt_or_ge b k with hbk | hkb
      · simp [Nat.descFactorial_of_lt hbk]
      · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hka, Nat.cast_sub hkb, ← hab]
        ring

/-- Exact Vandermonde evaluation of `D(n₁, ..., n_m)` in terms of seed energy differences:
`D(n₁, ..., n_m) = ∏_{i < j} (E_{-n_i-1}(N, M) - E_{-n_j-1}(N, M)) / 4`. -/
theorem multiStepVandermondeDet_eq_vandermonde (N M : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (hn : ∀ j, n j < N + M) :
    multiStepVandermondeDet N M n =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
        (tdptNegEnergy N M (n i) - tdptNegEnergy N M (n j)) / 4 := by
  set S : ℝ := (N : ℝ) + (M : ℝ) - 1
  let x : Fin m → ℝ := fun j ↦ (n j : ℝ) * (S - (n j : ℝ))
  have hmat : multiStepVandermondeMatrix N M n =
      Matrix.of fun i j : Fin m ↦ (shiftedProdPoly S i.val).eval (x j) := by
    ext i j
    rw [multiStepVandermondeMatrix_apply, Matrix.of_apply]
    have hnj : n j < N + M := hn j
    have hsum : ((n j : ℕ) : ℝ) + ((N + M - n j - 1 : ℕ) : ℝ) = S := by
      rw [Nat.cast_sub (by omega : 1 ≤ N + M - n j), Nat.cast_sub hnj.le]
      push_cast; dsimp only [S]; ring
    have hx : x j = (n j : ℝ) * ((N + M - n j - 1 : ℕ) : ℝ) := by
      dsimp only [x]; rw [← hsum]; ring
    rw [hx, eval_shiftedProdPoly_eq S (n j) (N + M - n j - 1) i.val hsum]
  rw [multiStepVandermondeDet_def, hmat,
    det_eval_monic_eq_vandermonde (fun i : Fin m ↦ shiftedProdPoly S i.val)
      (fun i ↦ (natDegree_and_monic_shiftedProdPoly S i.val).1)
      (fun i ↦ (natDegree_and_monic_shiftedProdPoly S i.val).2) x,
    Matrix.det_vandermonde]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [tdptNegEnergy_sub_tdptNegEnergy]; dsimp only [x, S]; ring

/-- Strict positivity `D(n₁, ..., n_m) > 0` for any strictly decreasing sequence
`N + M > n₁ > n₂ > ... > n_m ≥ max N M` (Eq. (6.15)). -/
theorem multiStepVandermondeDet_pos (N M : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (hn_anti : StrictAnti n) (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) :
    0 < multiStepVandermondeDet N M n := by
  rw [multiStepVandermondeDet_eq_vandermonde N M n (fun j ↦ (hn_range j).2)]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hij ↦ ?_
  have hlt := tdptNegEnergy_lt_of_lt
    (le_trans (le_max_left N M) (hn_range j).1)
    (le_trans (le_max_right N M) (hn_range j).1) (hn_anti (Finset.mem_Ioi.mp hij))
  linarith

/-! ### 3. Exact Boundary Wronskian Determinants at `z = ±1` (Eqs. (6.11)–(6.21)) -/

private lemma det_row_col_mul {m : ℕ} (r c : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.of fun i j : Fin m ↦ r i * c j * A i j).det =
      (∏ i, r i) * (∏ j, c j) * A.det := by
  have hmul : (Matrix.of fun i j : Fin m ↦ r i * c j * A i j) =
      Matrix.diagonal r * A * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp),
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
    simp only [↓reduceIte]; ring
  rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]; ring

/-- Exact determinant of `R(-1; λ₁, ..., λ_m)` (Eq. (6.14)). -/
theorem det_multiStepRMatrix_neg_one (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin m → ℝ) :
    (multiStepRMatrix N M n lam (-1)).det =
      ((∏ j, lam j) * (-1 : ℝ) ^ ((∑ j, n j) + m * (m - 1) / 2) *
          (∏ j, Polynomial.paraJacobiBoundaryConst ℝ N M (n j)) /
          ((2 : ℝ) ^ (m * (m - 1) / 2) *
            ∏ i : Fin m, Polynomial.paraJacobiFalling ℝ (M - 1) i.val)) *
        multiStepVandermondeDet N M n := by
  let r : Fin m → ℝ := fun i ↦
    (-1 : ℝ) ^ i.val / ((2 : ℝ) ^ i.val * Polynomial.paraJacobiFalling ℝ (M - 1) i.val)
  let c : Fin m → ℝ := fun j ↦
    lam j * (-1 : ℝ) ^ (n j) * Polynomial.paraJacobiBoundaryConst ℝ N M (n j)
  have hmat : multiStepRMatrix N M n lam (-1) =
      Matrix.of fun i j : Fin m ↦ r i * c j * multiStepVandermondeMatrix N M n i j := by
    ext i j
    rw [multiStepRMatrix_apply, Matrix.of_apply, multiStepVandermondeMatrix_apply]
    have hkN : i.val + 1 ≤ N := Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt hmN)
    have hkM : i.val + 1 ≤ M := Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt hmM)
    have hnN : N ≤ n j := le_trans (le_max_left N M) (hn_range j).1
    have hnM : M ≤ n j := le_trans (le_max_right N M) (hn_range j).1
    have hnm : n j < N + M := (hn_range j).2
    rcases lt_or_ge (i.val + n j) (N + M) with hknm | hknm
    · rw [Polynomial.eval_neg_one_paraJacobiPoly ℝ (N - i.val) (M - i.val) (n j - i.val)
          (by omega) (by omega) (by omega) (by omega),
        Polynomial.paraJacobiBoundaryConst_sub ℝ i.val N M (n j) hkN hkM hnN hnM,
        Polynomial.paraJacobiMultiShiftCoeff_def]
      have hfall_ne := paraJacobiFalling_ne_zero (by omega : i.val ≤ n j)
      have hM_ne := paraJacobiFalling_ne_zero (by omega : i.val ≤ M - 1)
      have hpow2 : (2 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ two_ne_zero
      have hsign : (-1 : ℝ) ^ (n j - i.val) = (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ (n j) := by
        rw [← pow_add]; exact neg_one_pow_eq_of_even_add ⟨n j, by omega⟩
      dsimp only [r, c]; rw [hsign]; field_simp [hfall_ne, hM_ne, hpow2]
    · rw [Polynomial.eval_neg_one_paraJacobiPoly_of_le ℝ (N - i.val) (M - i.val) (n j - i.val)
        (by omega) (by omega) (by omega) (by omega),
        paraJacobiFalling_eq_zero_of_lt (by omega : N + M - n j - 1 < i.val)]
      simp
  rw [hmat, det_row_col_mul, ← multiStepVandermondeDet_def]
  have hsum_i : ∑ i : Fin m, i.val = m * (m - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]
  have hr_prod : ∏ i : Fin m, r i = (-1 : ℝ) ^ (m * (m - 1) / 2) /
      ((2 : ℝ) ^ (m * (m - 1) / 2) *
        ∏ i : Fin m, Polynomial.paraJacobiFalling ℝ (M - 1) i.val) := by
    dsimp only [r]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, hsum_i]
  have hc_prod : ∏ j : Fin m, c j = (∏ j, lam j) * (-1 : ℝ) ^ (∑ j, n j) *
      (∏ j, Polynomial.paraJacobiBoundaryConst ℝ N M (n j)) := by
    dsimp only [c]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hr_prod, hc_prod, pow_add]; ring

/-- Exact determinant of `R(+1; λ₁, ..., λ_m)` (repaired Eq. (6.21)). -/
theorem det_multiStepRMatrix_one (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin m → ℝ) :
    (multiStepRMatrix N M n lam 1).det =
      ((-1 : ℝ) ^ (m * (N + M + 1)) *
          (∏ j, (lam j + (-1 : ℝ) ^ (n j - N + 1) * Polynomial.paraJacobiCritParam ℝ N M (n j))) *
          (∏ j, Polynomial.paraJacobiBoundaryConst ℝ M N (n j)) /
          ((2 : ℝ) ^ (m * (m - 1) / 2) *
            ∏ i : Fin m, Polynomial.paraJacobiFalling ℝ (N - 1) i.val)) *
        multiStepVandermondeDet N M n := by
  let r : Fin m → ℝ := fun i ↦
    (-1 : ℝ) ^ (N + M + 1) / ((2 : ℝ) ^ i.val * Polynomial.paraJacobiFalling ℝ (N - 1) i.val)
  let c : Fin m → ℝ := fun j ↦
    Polynomial.paraJacobiBoundaryConst ℝ M N (n j) *
      (lam j + (-1 : ℝ) ^ (n j - N + 1) * Polynomial.paraJacobiCritParam ℝ N M (n j))
  have hmat : multiStepRMatrix N M n lam 1 =
      Matrix.of fun i j : Fin m ↦ r i * c j * multiStepVandermondeMatrix N M n i j := by
    ext i j
    rw [multiStepRMatrix_apply, Matrix.of_apply, multiStepVandermondeMatrix_apply]
    have hkN : i.val + 1 ≤ N := Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt hmN)
    have hkM : i.val + 1 ≤ M := Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt hmM)
    have hnN : N ≤ n j := le_trans (le_max_left N M) (hn_range j).1
    have hnM : M ≤ n j := le_trans (le_max_right N M) (hn_range j).1
    have hnm : n j < N + M := (hn_range j).2
    rcases lt_or_ge (i.val + n j) (N + M) with hknm | hknm
    · rw [Polynomial.eval_one_paraJacobiPoly ℝ (N - i.val) (M - i.val) (n j - i.val)
          (by omega) (by omega) (by omega) (by omega),
        Polynomial.paraJacobiReflectMap_def,
        Polynomial.paraJacobiCritParam_sub ℝ i.val N M (n j) hkN hkM hnN hnM hknm,
        Polynomial.paraJacobiBoundaryConst_sub ℝ i.val M N (n j) hkM hkN hnM hnN,
        Polynomial.paraJacobiMultiShiftCoeff_def]
      have hfall_ne := paraJacobiFalling_ne_zero (by omega : i.val ≤ n j)
      have hN_ne := paraJacobiFalling_ne_zero (by omega : i.val ≤ N - 1)
      have hpow2 : (2 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ two_ne_zero
      have hsq : (-1 : ℝ) ^ (n j - N + 1) * (-1 : ℝ) ^ (n j - N + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsign : (-1 : ℝ) ^ (n j - M) * (-1 : ℝ) ^ (n j - N + 1) =
          (-1 : ℝ) ^ (N + M + 1) := by
        rw [← pow_add]; exact neg_one_pow_eq_of_even_add ⟨n j + 1, by omega⟩
      rw [show (n j - i.val) - (M - i.val) = n j - M by omega,
        show (n j - i.val) - (N - i.val) + 1 = n j - N + 1 by omega]
      set F := Polynomial.paraJacobiFalling ℝ (N + M - n j - 1) i.val /
        Polynomial.paraJacobiFalling ℝ (n j) i.val
      have hfact : (-1 : ℝ) ^ (n j - N + 1) * (F * lam j) +
          F * Polynomial.paraJacobiCritParam ℝ N M (n j) =
          (-1 : ℝ) ^ (n j - N + 1) * F *
            (lam j + (-1 : ℝ) ^ (n j - N + 1) * Polynomial.paraJacobiCritParam ℝ N M (n j)) := by
        calc
          _ = (-1 : ℝ) ^ (n j - N + 1) * F * lam j +
              ((-1 : ℝ) ^ (n j - N + 1) * (-1 : ℝ) ^ (n j - N + 1)) * F *
                Polynomial.paraJacobiCritParam ℝ N M (n j) := by rw [hsq]; ring
          _ = _ := by ring
      rw [hfact]; dsimp only [r, c, F]
      calc
        _ = ((-1 : ℝ) ^ (n j - M) * (-1 : ℝ) ^ (n j - N + 1)) *
              (Polynomial.paraJacobiFalling ℝ (n j) i.val *
                (Polynomial.paraJacobiFalling ℝ (n j) i.val /
                  ((2 : ℝ) ^ i.val * Polynomial.paraJacobiFalling ℝ (N - 1) i.val) *
                  Polynomial.paraJacobiBoundaryConst ℝ M N (n j)) *
                (Polynomial.paraJacobiFalling ℝ (N + M - n j - 1) i.val /
                  Polynomial.paraJacobiFalling ℝ (n j) i.val) *
                (lam j + (-1 : ℝ) ^ (n j - N + 1) *
                  Polynomial.paraJacobiCritParam ℝ N M (n j))) := by ring
        _ = _ := by rw [hsign]; field_simp [hfall_ne, hN_ne, hpow2]
    · rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_le ℝ (N - i.val) (M - i.val) (n j - i.val)
          (by omega) (by omega) (by omega),
        eval_mul, eval_mul, eval_pow, eval_add, eval_X, eval_one,
        Polynomial.eval_one_jacobiPoly]
      have harg : -((N - i.val : ℕ) : ℝ) + (((n j - i.val) - (M - i.val) : ℕ) : ℝ) =
          ((n j + i.val - (N + M) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : i.val ≤ N), Nat.cast_sub (by omega : M - i.val ≤ n j - i.val),
          Nat.cast_sub (by omega : i.val ≤ M), Nat.cast_sub (by omega : i.val ≤ n j),
          Nat.cast_sub (by omega : N + M ≤ n j + i.val)]
        push_cast; ring
      rw [harg, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega : n j + i.val - (N + M) < (n j - i.val) - (M - i.val)),
        paraJacobiFalling_eq_zero_of_lt (by omega : N + M - n j - 1 < i.val)]
      simp
  rw [hmat, det_row_col_mul, ← multiStepVandermondeDet_def]
  have hsum_i : ∑ i : Fin m, i.val = m * (m - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]
  have hr_prod : ∏ i : Fin m, r i = (-1 : ℝ) ^ (m * (N + M + 1)) /
      ((2 : ℝ) ^ (m * (m - 1) / 2) *
        ∏ i : Fin m, Polynomial.paraJacobiFalling ℝ (N - 1) i.val) := by
    dsimp only [r]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm (N + M + 1) m, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      hsum_i]
  have hc_prod : ∏ j : Fin m, c j = (∏ j, Polynomial.paraJacobiBoundaryConst ℝ M N (n j)) *
      (∏ j, (lam j + (-1 : ℝ) ^ (n j - N + 1) * Polynomial.paraJacobiCritParam ℝ N M (n j))) := by
    dsimp only [c]; rw [Finset.prod_mul_distrib]
  rw [hr_prod, hc_prod]; ring

/-! ### 4. Inductive Regularity Conditions & Nodelessness Equivalence (Eqs. (6.22)–(6.28)) -/

/-- Stepwise regularity condition on `λ_k` at 0-based step `k` (1-based step `k + 1`, so `Even k`
corresponds to odd 1-based steps Eq. (6.28) and `¬ Even k` to even 1-based steps Eq. (6.26)). -/
def multiStepStepCond (N M k n_k : ℕ) (lam_k : ℝ) : Prop :=
  let crit := Polynomial.paraJacobiCritParam ℝ N M n_k
  if Even k then
    if Even M then
      if Even (n_k - N) then 0 < lam_k ∧ lam_k < crit else lam_k < -crit ∨ 0 < lam_k
    else
      if Even (n_k - N) then lam_k < 0 ∨ crit < lam_k else -crit < lam_k ∧ lam_k < 0
  else
    if Even M then
      if Even (n_k - N) then crit < lam_k ∨ lam_k < 0 else -crit < lam_k ∧ lam_k < 0
    else
      if Even (n_k - N) then 0 < lam_k ∧ lam_k < crit else lam_k < -crit ∨ 0 < lam_k

/-- Definitional expansion of `multiStepStepCond`. -/
theorem multiStepStepCond_def (N M k n_k : ℕ) (lam_k : ℝ) :
    multiStepStepCond N M k n_k lam_k =
      (let crit := Polynomial.paraJacobiCritParam ℝ N M n_k
      if Even k then
        if Even M then
          if Even (n_k - N) then 0 < lam_k ∧ lam_k < crit else lam_k < -crit ∨ 0 < lam_k
        else
          if Even (n_k - N) then lam_k < 0 ∨ crit < lam_k else -crit < lam_k ∧ lam_k < 0
      else
        if Even M then
          if Even (n_k - N) then crit < lam_k ∨ lam_k < 0 else -crit < lam_k ∧ lam_k < 0
        else
          if Even (n_k - N) then 0 < lam_k ∧ lam_k < crit else lam_k < -crit ∨ 0 < lam_k) :=
  rfl

private lemma mul_neg_self_add_pos_iff' {x c : ℝ} (hc : 0 < c) :
    0 < x * (-x + c) ↔ 0 < x ∧ x < c := by
  rw [mul_pos_iff]
  exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact ⟨h1, by linarith⟩; linarith],
    fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by linarith⟩⟩

private lemma mul_self_add_pos_iff' {x c : ℝ} (hc : 0 < c) :
    0 < x * (x + c) ↔ x < -c ∨ 0 < x := by
  rw [mul_pos_iff]
  exact ⟨by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact Or.inr h1; exact Or.inl (by linarith)],
    by rintro (h | h) <;> [exact Or.inr ⟨by linarith, by linarith⟩; exact Or.inl ⟨h, by linarith⟩]⟩

private lemma mul_self_sub_pos_iff' {x c : ℝ} (hc : 0 < c) :
    0 < x * (x - c) ↔ x < 0 ∨ c < x := by
  rw [mul_pos_iff]
  exact ⟨by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact Or.inr (by linarith); exact Or.inl h1],
    by rintro (h | h) <;> [exact Or.inr ⟨h, by linarith⟩; exact Or.inl ⟨by linarith, by linarith⟩]⟩

private lemma mul_neg_self_sub_pos_iff' {x c : ℝ} (hc : 0 < c) :
    0 < x * (-x - c) ↔ -c < x ∧ x < 0 := by
  rw [mul_pos_iff]
  exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [linarith; exact ⟨by linarith, h1⟩],
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, by linarith⟩⟩

/-- Sign-product characterization of `multiStepStepCond` (Eqs. (6.24)–(6.28)). -/
theorem multiStepStepCond_iff_mul_pos (N M k n_k : ℕ) (lam_k : ℝ) :
    multiStepStepCond N M k n_k lam_k ↔
      0 < (-1 : ℝ) ^ (k + M) * lam_k *
        ((-1 : ℝ) ^ (n_k - N + 1) * lam_k + Polynomial.paraJacobiCritParam ℝ N M n_k) := by
  set crit := Polynomial.paraJacobiCritParam ℝ N M n_k
  have hc : 0 < crit := Polynomial.paraJacobiCritParam_pos ℝ N M n_k
  rw [multiStepStepCond_def, pow_add]
  by_cases hk : Even k <;> by_cases hM : Even M <;> by_cases hn : Even (n_k - N) <;>
    simp only [hk, hM, hn, ↓reduceIte]
  · rw [hk.neg_one_pow, hM.neg_one_pow, hn.add_one.neg_one_pow,
      show 1 * 1 * lam_k * (-1 * lam_k + crit) = lam_k * (-lam_k + crit) by ring]
    exact (mul_neg_self_add_pos_iff' hc).symm
  · rw [hk.neg_one_pow, hM.neg_one_pow, (Nat.not_even_iff_odd.mp hn).add_one.neg_one_pow,
      show 1 * 1 * lam_k * (1 * lam_k + crit) = lam_k * (lam_k + crit) by ring]
    exact (mul_self_add_pos_iff' hc).symm
  · rw [hk.neg_one_pow, (Nat.not_even_iff_odd.mp hM).neg_one_pow, hn.add_one.neg_one_pow,
      show 1 * -1 * lam_k * (-1 * lam_k + crit) = lam_k * (lam_k - crit) by ring]
    exact (mul_self_sub_pos_iff' hc).symm
  · rw [hk.neg_one_pow, (Nat.not_even_iff_odd.mp hM).neg_one_pow,
      (Nat.not_even_iff_odd.mp hn).add_one.neg_one_pow,
      show 1 * -1 * lam_k * (1 * lam_k + crit) = lam_k * (-lam_k - crit) by ring]
    exact (mul_neg_self_sub_pos_iff' hc).symm
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow, hM.neg_one_pow, hn.add_one.neg_one_pow,
      show -1 * 1 * lam_k * (-1 * lam_k + crit) = lam_k * (lam_k - crit) by ring, or_comm]
    exact (mul_self_sub_pos_iff' hc).symm
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow, hM.neg_one_pow,
      (Nat.not_even_iff_odd.mp hn).add_one.neg_one_pow,
      show -1 * 1 * lam_k * (1 * lam_k + crit) = lam_k * (-lam_k - crit) by ring]
    exact (mul_neg_self_sub_pos_iff' hc).symm
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow, (Nat.not_even_iff_odd.mp hM).neg_one_pow,
      hn.add_one.neg_one_pow,
      show -1 * -1 * lam_k * (-1 * lam_k + crit) = lam_k * (-lam_k + crit) by ring]
    exact (mul_neg_self_add_pos_iff' hc).symm
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow, (Nat.not_even_iff_odd.mp hM).neg_one_pow,
      (Nat.not_even_iff_odd.mp hn).add_one.neg_one_pow,
      show -1 * -1 * lam_k * (1 * lam_k + crit) = lam_k * (lam_k + crit) by ring]
    exact (mul_self_add_pos_iff' hc).symm

/-- Inductive `m`-step regularity condition `multiStepRegCond N M n lam` (Eqs. (6.22)–(6.28)). -/
def multiStepRegCond (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) : Prop :=
  ∀ k : Fin m, multiStepStepCond N M k.val (n k) (lam k)

/-- Definitional formula for `multiStepRegCond`. -/
theorem multiStepRegCond_def (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) :
    multiStepRegCond N M n lam = ∀ k : Fin m, multiStepStepCond N M k.val (n k) (lam k) :=
  rfl

/-- Joint satisfiability of `multiStepRegCond N M n lam` for any `N, M, m, n`. -/
theorem exists_multiStepRegCond (N M m : ℕ) (n : Fin m → ℕ) :
    ∃ lam : Fin m → ℝ, multiStepRegCond N M n lam := by
  classical
  refine ⟨fun k ↦
    let crit := Polynomial.paraJacobiCritParam ℝ N M (n k)
    if Even k.val then
      if Even M then if Even (n k - N) then crit / 2 else 1
      else if Even (n k - N) then -1 else -(crit / 2)
    else
      if Even M then if Even (n k - N) then crit + 1 else -(crit / 2)
      else if Even (n k - N) then crit / 2 else 1, fun k ↦ ?_⟩
  have hc : 0 < Polynomial.paraJacobiCritParam ℝ N M (n k) :=
    Polynomial.paraJacobiCritParam_pos ℝ N M (n k)
  rw [multiStepStepCond_def]
  by_cases hk : Even k.val <;> by_cases hM : Even M <;> by_cases hn : Even (n k - N) <;>
    simp only [hk, hM, hn, ↓reduceIte]
  · exact ⟨by linarith, by linarith⟩
  · exact Or.inr one_pos
  · exact Or.inl (by norm_num)
  · exact ⟨by linarith, by linarith⟩
  · exact Or.inl (by linarith)
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact Or.inr one_pos

private lemma eval_neg_one_mul_eval_one_multiStepWronskianPoly (N M : ℕ) {m : ℕ}
    (hmN : m ≤ N) (hmM : m ≤ M) (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin m → ℝ) :
    ∃ C > 0, (multiStepWronskianPoly N M n lam).eval (-1) *
        (multiStepWronskianPoly N M n lam).eval 1 =
      C * ∏ j : Fin m, ((-1 : ℝ) ^ (j.val + M) * lam j *
        ((-1 : ℝ) ^ (n j - N + 1) * lam j + Polynomial.paraJacobiCritParam ℝ N M (n j))) := by
  let C : ℝ :=
    ((∏ j, Polynomial.paraJacobiBoundaryConst ℝ N M (n j)) *
      (∏ j, Polynomial.paraJacobiBoundaryConst ℝ M N (n j))) /
    (((2 : ℝ) ^ (m * (m - 1) / 2) *
        ∏ i : Fin m, Polynomial.paraJacobiFalling ℝ (M - 1) i.val) *
      ((2 : ℝ) ^ (m * (m - 1) / 2) *
        ∏ i : Fin m, Polynomial.paraJacobiFalling ℝ (N - 1) i.val)) *
    multiStepVandermondeDet N M n ^ 2
  have hC : 0 < C := by
    have hp1 : 0 < ∏ j, Polynomial.paraJacobiBoundaryConst ℝ N M (n j) :=
      Finset.prod_pos fun j _ ↦ Polynomial.paraJacobiBoundaryConst_pos ℝ N M (n j)
    have hp2 : 0 < ∏ j, Polynomial.paraJacobiBoundaryConst ℝ M N (n j) :=
      Finset.prod_pos fun j _ ↦ Polynomial.paraJacobiBoundaryConst_pos ℝ M N (n j)
    have hp3 : 0 < ∏ i : Fin m, Polynomial.paraJacobiFalling ℝ (M - 1) i.val :=
      Finset.prod_pos fun i _ ↦ paraJacobiFalling_pos (by omega : i.val ≤ M - 1)
    have hp4 : 0 < ∏ i : Fin m, Polynomial.paraJacobiFalling ℝ (N - 1) i.val :=
      Finset.prod_pos fun i _ ↦ paraJacobiFalling_pos (by omega : i.val ≤ N - 1)
    have hD : 0 < multiStepVandermondeDet N M n :=
      multiStepVandermondeDet_pos N M n hn_anti hn_range
    positivity
  refine ⟨C, hC, ?_⟩
  rw [eval_multiStepWronskianPoly N M hmN hmM n (fun j ↦ (hn_range j).1) lam (-1),
    eval_multiStepWronskianPoly N M hmN hmM n (fun j ↦ (hn_range j).1) lam 1,
    det_multiStepRMatrix_neg_one N M hmN hmM n hn_range lam,
    det_multiStepRMatrix_one N M hmN hmM n hn_range lam]
  have hterm : ∀ j : Fin m,
      lam j * (lam j + (-1 : ℝ) ^ (n j - N + 1) * Polynomial.paraJacobiCritParam ℝ N M (n j)) =
      (-1 : ℝ) ^ (j.val + M + (n j - N + 1)) *
        ((-1 : ℝ) ^ (j.val + M) * lam j *
          ((-1 : ℝ) ^ (n j - N + 1) * lam j + Polynomial.paraJacobiCritParam ℝ N M (n j))) := by
    intro j
    set s1 : ℝ := (-1 : ℝ) ^ (j.val + M)
    set s2 : ℝ := (-1 : ℝ) ^ (n j - N + 1)
    have h1 : s1 * s1 = 1 := by
      dsimp only [s1]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h2 : s2 * s2 = 1 := by
      dsimp only [s2]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [pow_add]
    calc
      lam j * (lam j + s2 * Polynomial.paraJacobiCritParam ℝ N M (n j))
        = (s1 * s1) * lam j * (lam j + (s2 * s2) *
            (s2 * Polynomial.paraJacobiCritParam ℝ N M (n j))) := by rw [h1, h2, one_mul, one_mul]
      _ = (s1 * s2) * (s1 * lam j *
            (s2 * lam j + Polynomial.paraJacobiCritParam ℝ N M (n j))) := by
          have hpow : (s1 * s2) * (s1 * lam j *
              (s2 * lam j + Polynomial.paraJacobiCritParam ℝ N M (n j))) =
              (s1 * s1) * (s2 * s2) * lam j ^ 2 +
                (s1 * s1) * lam j * s2 * Polynomial.paraJacobiCritParam ℝ N M (n j) := by ring
          rw [hpow, h1, h2]
          ring
  have hprod_eq :
      (∏ j, lam j) *
        (∏ j, (lam j + (-1 : ℝ) ^ (n j - N + 1) * Polynomial.paraJacobiCritParam ℝ N M (n j))) =
      (-1 : ℝ) ^ (∑ j : Fin m, (j.val + M + (n j - N + 1))) *
        ∏ j : Fin m, ((-1 : ℝ) ^ (j.val + M) * lam j *
          ((-1 : ℝ) ^ (n j - N + 1) * lam j + Polynomial.paraJacobiCritParam ℝ N M (n j))) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  set E : ℕ :=
    ((∑ j, n j) + m * (m - 1) / 2) + m * (N + M + 1) +
      ∑ j : Fin m, (j.val + M + (n j - N + 1))
  have hE_even : Even E := by
    have hsum_i : ∑ j : Fin m, j.val = m * (m - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]
    have hcast : ∀ j : Fin m, ((j.val + M + (n j - N + 1) : ℕ) : ℤ) =
        (j.val : ℤ) + (M : ℤ) + (n j : ℤ) - (N : ℤ) + 1 := fun j ↦ by
      have hNj : N ≤ n j := le_trans (le_max_left N M) (hn_range j).1
      simp only [Nat.cast_add, Nat.cast_sub hNj, Nat.cast_one]
      ring
    have hsum_z : (∑ j : Fin m, ((j.val + M + (n j - N + 1) : ℕ) : ℤ)) =
        ((m * (m - 1) / 2 : ℕ) : ℤ) + (m : ℤ) * (M : ℤ) +
          (∑ j : Fin m, (n j : ℤ)) - (m : ℤ) * (N : ℤ) + (m : ℤ) := by
      simp_rw [hcast]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Nat.cast_sum, hsum_i]
      ring
    have hEz : (E : ℤ) =
        2 * ((∑ j : Fin m, (n j : ℤ)) + ((m * (m - 1) / 2 : ℕ) : ℤ) +
          (m : ℤ) * (M : ℤ) + (m : ℤ)) := by
      have hEz0 : (E : ℤ) = ((∑ j, n j : ℕ) : ℤ) + ((m * (m - 1) / 2 : ℕ) : ℤ) +
          ((m * (N + M + 1) : ℕ) : ℤ) +
          (∑ j : Fin m, ((j.val + M + (n j - N + 1) : ℕ) : ℤ)) := by
        dsimp only [E]; push_cast; rfl
      rw [hEz0, hsum_z]; push_cast; ring
    exact ⟨E / 2, by omega⟩
  have hE_pow : (-1 : ℝ) ^ ((∑ j, n j) + m * (m - 1) / 2) * (-1 : ℝ) ^ (m * (N + M + 1)) *
      (-1 : ℝ) ^ (∑ j : Fin m, (j.val + M + (n j - N + 1))) = 1 := by
    rw [← pow_add, ← pow_add]; exact hE_even.neg_one_pow
  calc
    _ = ((∏ j, lam j) *
          (∏ j, (lam j + (-1 : ℝ) ^ (n j - N + 1) *
            Polynomial.paraJacobiCritParam ℝ N M (n j)))) *
          ((-1 : ℝ) ^ ((∑ j, n j) + m * (m - 1) / 2) * (-1 : ℝ) ^ (m * (N + M + 1))) * C := by
        dsimp only [C]; ring
    _ = ((-1 : ℝ) ^ ((∑ j, n j) + m * (m - 1) / 2) * (-1 : ℝ) ^ (m * (N + M + 1)) *
          (-1 : ℝ) ^ (∑ j : Fin m, (j.val + M + (n j - N + 1)))) * C *
          ∏ j : Fin m, ((-1 : ℝ) ^ (j.val + M) * lam j *
            ((-1 : ℝ) ^ (n j - N + 1) * lam j +
              Polynomial.paraJacobiCritParam ℝ N M (n j))) := by
        rw [hprod_eq]; ring
    _ = _ := by rw [hE_pow, one_mul]

private lemma continuousOn_crumPotential_of_contDiffOn {m : ℕ} {V : ℝ → ℝ}
    {ψ : Fin m → ℝ → ℝ} (hV : ContinuousOn V (Set.Ioo 0 (π / 2)))
    (hψ : ∀ i, ContDiffOn ℝ ⊤ (ψ i) (Set.Ioo 0 (π / 2)))
    (hW_nz : ∀ x ∈ Set.Ioo 0 (π / 2), ODE.analyticWronskian ψ x ≠ 0) :
    ContinuousOn (ODE.crumPotential V ψ) (Set.Ioo 0 (π / 2)) := by
  refine hV.sub (continuousOn_const.mul fun x hx ↦ ?_)
  let W := ODE.analyticWronskian ψ
  have hW_cd : ContDiffAt ℝ 3 W x := ODE.contDiffAt_analyticWronskian (n := 3) fun i ↦
    ((hψ i).contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le le_top
  have hlog_eq : (fun t : ℝ ↦ Real.log |W t|) = fun t : ℝ ↦ Real.log (W t ^ 2) / 2 := by
    ext t; rw [← sq_abs, Real.log_pow]; push_cast; ring
  have hlog_cd : ContDiffAt ℝ 3 (fun t : ℝ ↦ Real.log |W t|) x := by
    rw [hlog_eq]; exact ((hW_cd.pow 2).log (pow_ne_zero 2 (hW_nz x hx))).div_const 2
  exact ((hlog_cd.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).continuousAt.continuousWithinAt

private lemma contDiffAt_analyticWronskian_tdpt (N M : ℕ) {k : ℕ} (n : Fin k → ℕ)
    (lam : Fin k → ℝ) (d : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ContDiffAt ℝ d (ODE.analyticWronskian fun i t ↦ tdptParaJacobiWave N M (n i) (lam i) t) x :=
  ODE.contDiffAt_analyticWronskian (n := d) fun i ↦
    (contDiffAt_tdptParaJacobiWave N M (n i) (lam i) hx).of_le le_top

private lemma schrodingerOp_crumTransform_tdpt (N M : ℕ) {k : ℕ} (n : Fin k → ℕ)
    (hnN : ∀ i, N ≤ n i) (hnM : ∀ i, M ≤ n i) (lam : Fin k → ℝ) (n_last : ℕ)
    (hlN : N ≤ n_last) (hlM : M ≤ n_last) (lam_last : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2))
    (hW : ∀ (r : ℕ) (hr : r ≤ k), ODE.analyticWronskian
      (fun i : Fin r ↦
        tdptParaJacobiWave N M (n (Fin.castLE hr i)) (lam (Fin.castLE hr i))) x ≠ 0) :
    ODE.schrodingerOp
        (ODE.crumPotential (tdptPotential N M) fun i t ↦ tdptParaJacobiWave N M (n i) (lam i) t)
        (ODE.crumTransform (fun i t ↦ tdptParaJacobiWave N M (n i) (lam i) t)
          (tdptParaJacobiWave N M n_last lam_last)) x =
      tdptNegEnergy N M n_last *
        ODE.crumTransform (fun i t ↦ tdptParaJacobiWave N M (n i) (lam i) t)
          (tdptParaJacobiWave N M n_last lam_last) x :=
  ODE.schrodingerOp_crumTransform
    (fun i ↦ (contDiffAt_tdptParaJacobiWave N M (n i) (lam i) hx).of_le le_top)
    ((contDiffAt_tdptParaJacobiWave N M n_last lam_last hx).of_le le_top)
    (fun i ↦ Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hs ↦
      schrodingerOp_tdptParaJacobiWave N M (n i) (hnN i) (hnM i) (lam i) hs)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hs ↦
      schrodingerOp_tdptParaJacobiWave N M n_last hlN hlM lam_last hs) hW

private lemma multiStep_step_nodeless_Icc_iff (N M m : ℕ) (hmN : m + 1 ≤ N)
    (n : Fin (m + 1) → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin (m + 1) → ℝ)
    (hW_le : ∀ (k : ℕ) (hk : k ≤ m), ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      (multiStepWronskianPoly N M
        (fun i : Fin k ↦ n (Fin.castLE (by omega) i))
        (fun i : Fin k ↦ lam (Fin.castLE (by omega) i))).eval z ≠ 0) :
    (∀ z ∈ Set.Icc (-1 : ℝ) 1, (multiStepWronskianPoly N M n lam).eval z ≠ 0) ↔
      0 < (multiStepWronskianPoly N M n lam).eval (-1) *
        (multiStepWronskianPoly N M n lam).eval 1 := by
  set P := multiStepWronskianPoly N M n lam
  have hnN : ∀ j, N ≤ n j := fun j ↦ le_trans (le_max_left N M) (hn_range j).1
  have hnM : ∀ j, M ≤ n j := fun j ↦ le_trans (le_max_right N M) (hn_range j).1
  have hP_ne : P ≠ 0 :=
    (multiStepWronskianPoly_ne_zero_and_natDegree N M hmN n (fun j ↦ (hn_range j).1)
      hn_anti.injective lam).1
  cases m with
  | zero =>
    have hP_eq : P = Polynomial.paraJacobiPoly ℝ N M (n 0) (lam 0) := by
      rw [show P = multiStepWronskianPoly N M n lam from rfl, multiStepWronskianPoly_def,
        polyWronskian_def, Matrix.det_fin_one, polyWronskianMatrix_def, Matrix.of_apply,
        Fin.val_zero, Function.iterate_zero, id_eq]
    let ψ := tdptParaJacobiWave N M (n 0) (lam 0)
    have hψ_nz : ∃ x ∈ Set.Ioo 0 (π / 2), ψ x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP_ne (Polynomial.eq_zero_of_infinite_isRoot P
        ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun z hz ↦ by
          obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz
          have h0 := hall x hx
          dsimp only [ψ] at h0
          rw [tdptParaJacobiWave_def, mul_eq_zero] at h0
          rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hP_eq]
          exact h0.resolve_left (tdptNegOne_ne_zero N M hx)))
    obtain ⟨hsimp, hsub⟩ := schrodinger_at_most_one_zero_and_simple_of_lt_energy
      (tdptNegEnergy_neg (hn_range 0).2) (continuousOn_tdptPotential N M)
      ((contDiffOn_tdptGround N M).of_le le_top)
      ((contDiffOn_tdptParaJacobiWave N M (n 0) (lam 0)).of_le le_top)
      (fun x hx ↦ by simpa using schrodingerOp_tdptGround N M hx)
      (fun x hx ↦ schrodingerOp_tdptParaJacobiWave N M (n 0) (hnN 0) (hnM 0) (lam 0) hx)
      (fun x hx ↦ tdptGround_ne_zero N M hx) hψ_nz
    exact poly_nodeless_Icc_of_wronskian_factor (W := ψ) (c := tdptNegOne N M) (P := P)
      (fun x _ ↦ by rw [hP_eq]; exact tdptParaJacobiWave_def N M (n 0) (lam 0) x)
      (fun x hx ↦ (contDiffAt_tdptNegOne N M hx).differentiableAt (by norm_num)) hsimp hsub
  | succ r =>
    let n' : Fin (r + 1) → ℕ := fun i ↦ n i.castSucc
    let lam' : Fin (r + 1) → ℝ := fun i ↦ lam i.castSucc
    let ψ : Fin (r + 1) → ℝ → ℝ := fun i t ↦ tdptParaJacobiWave N M (n' i) (lam' i) t
    let ψ_prev : Fin r → ℝ → ℝ := fun i ↦ ψ i.castSucc
    let φ_r : ℝ → ℝ := ψ (Fin.last r)
    let ψ_last : ℝ → ℝ := fun t ↦
      tdptParaJacobiWave N M (n (Fin.last (r + 1))) (lam (Fin.last (r + 1))) t
    have hsnoc_prev : Fin.snoc ψ_prev φ_r = ψ := by
      ext i t; refine Fin.lastCases (by simp [φ_r]) (fun j ↦ by simp [ψ_prev]) i
    have hsnoc : Fin.snoc ψ ψ_last = fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t := by
      ext j t; refine Fin.lastCases (by simp [ψ_last]) (fun i ↦ by simp [ψ, n', lam']) j
    have hW_prefix_nz : ∀ (k : ℕ) (hk : k ≤ r + 1) (x : ℝ), x ∈ Set.Ioo 0 (π / 2) →
        ODE.analyticWronskian (fun i : Fin k ↦ ψ (Fin.castLE hk i)) x ≠ 0 := by
      intro k hk x hx
      have hfn : (fun i : Fin k ↦ ψ (Fin.castLE hk i)) = fun i : Fin k ↦ fun t ↦
          tdptParaJacobiWave N M (n (Fin.castLE (by omega) i))
            (lam (Fin.castLE (by omega) i)) t := rfl
      rw [hfn, multiStep_analyticWronskian_eq _ _ _ _ hx]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (tdptNegOne_ne_zero N M hx)))
        (pow_ne_zero _ (sin_two_mul_pos_of_mem_Ioo hx).ne'))
        (hW_le k hk (Real.cos (2 * x)) (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx)))
    have hWψ_nz : ∀ x ∈ Set.Ioo 0 (π / 2), ODE.analyticWronskian ψ x ≠ 0 :=
      fun x hx ↦ hW_prefix_nz (r + 1) le_rfl x hx
    have hWprev_nz : ∀ x ∈ Set.Ioo 0 (π / 2), ODE.analyticWronskian ψ_prev x ≠ 0 :=
      fun x hx ↦ hW_prefix_nz r (Nat.le_succ r) x hx
    let Vm : ℝ → ℝ := ODE.crumPotential (tdptPotential N M) ψ
    have hVm_cont : ContinuousOn Vm (Set.Ioo 0 (π / 2)) :=
      continuousOn_crumPotential_of_contDiffOn (continuousOn_tdptPotential N M)
        (fun i ↦ contDiffOn_tdptParaJacobiWave N M (n' i) (lam' i)) hWψ_nz
    let φ_tilde : ℝ → ℝ := ODE.crumTransform ψ_prev φ_r
    have hφ_tilde_eq : φ_tilde =
        fun t ↦ ODE.analyticWronskian ψ t / ODE.analyticWronskian ψ_prev t := by
      ext t; dsimp only [φ_tilde]; rw [ODE.crumTransform_def, hsnoc_prev]
    have hφ_tilde_nz : ∀ x ∈ Set.Ioo 0 (π / 2), φ_tilde x ≠ 0 := fun x hx ↦ by
      rw [hφ_tilde_eq]; exact div_ne_zero (hWψ_nz x hx) (hWprev_nz x hx)
    have hφ_tilde_cd : ∀ x ∈ Set.Ioo 0 (π / 2), ContDiffAt ℝ 2 φ_tilde x := fun x hx ↦ by
      rw [hφ_tilde_eq]
      exact (contDiffAt_analyticWronskian_tdpt N M n' lam' 2 hx).div
        (contDiffAt_analyticWronskian_tdpt N M (fun i ↦ n' i.castSucc)
          (fun i ↦ lam' i.castSucc) 2 hx) (hWprev_nz x hx)
    let g : ℝ → ℝ := fun t ↦ (φ_tilde t)⁻¹
    have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo 0 (π / 2)) := fun x hx ↦
      ((hφ_tilde_cd x hx).inv (hφ_tilde_nz x hx)).contDiffWithinAt
    have hg_ode : ∀ x ∈ Set.Ioo 0 (π / 2),
        ODE.schrodingerOp Vm g x = tdptNegEnergy N M (n' (Fin.last r)) * g x := by
      intro x hx
      have hpot_eq : ODE.darbouxPotential (ODE.crumPotential (tdptPotential N M) ψ_prev)
          φ_tilde x = Vm x := by
        have hdiv := ODE.deriv_deriv_log_abs_div
          (contDiffAt_analyticWronskian_tdpt N M n' lam' 2 hx)
          (contDiffAt_analyticWronskian_tdpt N M (fun i ↦ n' i.castSucc)
            (fun i ↦ lam' i.castSucc) 2 hx) (hWψ_nz x hx) (hWprev_nz x hx)
        have hfn_div : (fun t ↦ Real.log |ODE.analyticWronskian ψ t /
            ODE.analyticWronskian ψ_prev t|) = fun t ↦ Real.log |φ_tilde t| := by
          ext t; rw [hφ_tilde_eq]
        rw [hfn_div] at hdiv
        rw [ODE.darbouxPotential_def, ODE.crumPotential_def, hdiv]
        dsimp only [Vm]; rw [ODE.crumPotential_def]; ring
      have heig_prev :
          ODE.schrodingerOp (ODE.crumPotential (tdptPotential N M) ψ_prev) φ_tilde =ᶠ[𝓝 x]
            fun t ↦ tdptNegEnergy N M (n' (Fin.last r)) * φ_tilde t :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
          schrodingerOp_crumTransform_tdpt N M (fun i ↦ n' i.castSucc)
            (fun i ↦ hnN i.castSucc.castSucc) (fun i ↦ hnM i.castSucc.castSucc)
            (fun i ↦ lam' i.castSucc) (n' (Fin.last r)) (hnN (Fin.last r).castSucc)
            (hnM (Fin.last r).castSucc) (lam' (Fin.last r)) ht
            (fun k hk ↦ hW_prefix_nz k (by omega) t ht)
      have hinv := schrodingerOp_darbouxPotential_inv
        (hφ_tilde_cd x hx) (hφ_tilde_nz x hx) heig_prev
      rwa [ODE.schrodingerOp_congr hpot_eq Filter.EventuallyEq.rfl] at hinv
    let u : ℝ → ℝ := ODE.crumTransform ψ ψ_last
    have hu_cd : ContDiffOn ℝ 2 u (Set.Ioo 0 (π / 2)) := fun x hx ↦ by
      have h1 : ContDiffAt ℝ 2 (ODE.analyticWronskian (Fin.snoc ψ ψ_last)) x := by
        rw [hsnoc]; exact contDiffAt_analyticWronskian_tdpt N M n lam 2 hx
      exact (h1.div (contDiffAt_analyticWronskian_tdpt N M n' lam' 2 hx)
        (hWψ_nz x hx)).contDiffWithinAt
    have hu_ode : ∀ x ∈ Set.Ioo 0 (π / 2),
        ODE.schrodingerOp Vm u x = tdptNegEnergy N M (n (Fin.last (r + 1))) * u x := fun x hx ↦
      schrodingerOp_crumTransform_tdpt N M n' (fun i ↦ hnN i.castSucc) (fun i ↦ hnM i.castSucc)
        lam' (n (Fin.last (r + 1))) (hnN (Fin.last (r + 1))) (hnM (Fin.last (r + 1)))
        (lam (Fin.last (r + 1))) hx (fun k hk ↦ hW_prefix_nz k hk x hx)
    let c : ℝ → ℝ := fun x ↦
      (-2 : ℝ) ^ ((r + 2) * (r + 1) / 2) * tdptNegOne N M x ^ (r + 2) *
        Real.sin (2 * x) ^ ((r + 2) * (r + 1) / 2) / ODE.analyticWronskian ψ x
    have hu_eq : ∀ x ∈ Set.Ioo 0 (π / 2), u x = c x * P.eval (Real.cos (2 * x)) := fun x hx ↦ by
      dsimp only [u, c, P]
      rw [ODE.crumTransform_def, hsnoc, multiStep_analyticWronskian_eq N M n lam hx]
      simp only [Nat.add_sub_cancel]; ring
    have hc_ne : ∀ x ∈ Set.Ioo 0 (π / 2), c x ≠ 0 := fun x hx ↦
      div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (tdptNegOne_ne_zero N M hx)))
        (pow_ne_zero _ (sin_two_mul_pos_of_mem_Ioo hx).ne')) (hWψ_nz x hx)
    have hc_diff : ∀ x ∈ Set.Ioo 0 (π / 2), DifferentiableAt ℝ c x := fun x hx ↦
      ((((((contDiffAt_tdptNegOne N M hx).differentiableAt (by norm_num)).pow _ |>.const_mul
        _).mul ((((Real.hasDerivAt_sin (2 * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul 2)).differentiableAt).pow _))).div
        ((contDiffAt_analyticWronskian_tdpt N M n' lam' 1 hx).differentiableAt (by norm_num))
        (hWψ_nz x hx))
    have hu_nz : ∃ x ∈ Set.Ioo 0 (π / 2), u x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hP_ne (Polynomial.eq_zero_of_infinite_isRoot P
        ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun z hz ↦ by
          obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz
          exact (mul_eq_zero.mp (by rw [← hu_eq x hx]; exact hall x hx)).resolve_left
            (hc_ne x hx)))
    have hlt_E : tdptNegEnergy N M (n (Fin.last (r + 1))) <
        tdptNegEnergy N M (n' (Fin.last r)) :=
      tdptNegEnergy_lt_of_lt (hnN (Fin.last (r + 1))) (hnM (Fin.last (r + 1)))
        (hn_anti (Fin.castSucc_lt_last (Fin.last r)))
    obtain ⟨hsimp, hsub⟩ := schrodinger_at_most_one_zero_and_simple_of_lt_energy
      hlt_E hVm_cont hg_cd hu_cd hg_ode hu_ode (fun x hx ↦ inv_ne_zero (hφ_tilde_nz x hx)) hu_nz
    exact poly_nodeless_Icc_of_wronskian_factor hu_eq hc_diff hsimp hsub

/-- Two-way nodelessness equivalence for all prefix polynomial Wronskians of order `k ≤ m` on
`[-1, 1]`. -/
theorem multiStep_nodeless_Icc_iff (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin m → ℝ) :
    multiStepRegCond N M n lam ↔
      ∀ (k : ℕ) (hk : k ≤ m), ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        (multiStepWronskianPoly N M
          (fun i : Fin k ↦ n (Fin.castLE hk i))
          (fun i : Fin k ↦ lam (Fin.castLE hk i))).eval z ≠ 0 := by
  induction m with
  | zero =>
    refine ⟨fun _ k hk z _ ↦ ?_, fun _ k ↦ Fin.elim0 k⟩
    obtain rfl : k = 0 := by omega
    rw [multiStepWronskianPoly_def, polyWronskian_def, Matrix.det_isEmpty, eval_one]
    exact one_ne_zero
  | succ m ih =>
    let n' : Fin m → ℕ := fun i ↦ n i.castSucc
    let lam' : Fin m → ℝ := fun i ↦ lam i.castSucc
    have hn'_anti : StrictAnti n' := fun a b hab ↦ hn_anti (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hn'_range : ∀ j, max N M ≤ n' j ∧ n' j < N + M := fun j ↦ hn_range j.castSucc
    have hreg_split : multiStepRegCond N M n lam ↔
        multiStepRegCond N M n' lam' ∧
          multiStepStepCond N M m (n (Fin.last m)) (lam (Fin.last m)) := by
      rw [multiStepRegCond_def, Fin.forall_fin_succ']; rfl
    have hW_split :
        (∀ (k : ℕ) (hk : k ≤ m + 1), ∀ z ∈ Set.Icc (-1 : ℝ) 1,
          (multiStepWronskianPoly N M
            (fun i : Fin k ↦ n (Fin.castLE hk i))
            (fun i : Fin k ↦ lam (Fin.castLE hk i))).eval z ≠ 0) ↔
        (∀ (k : ℕ) (hk : k ≤ m), ∀ z ∈ Set.Icc (-1 : ℝ) 1,
          (multiStepWronskianPoly N M
            (fun i : Fin k ↦ n' (Fin.castLE hk i))
            (fun i : Fin k ↦ lam' (Fin.castLE hk i))).eval z ≠ 0) ∧
        (∀ z ∈ Set.Icc (-1 : ℝ) 1, (multiStepWronskianPoly N M n lam).eval z ≠ 0) := by
      constructor
      · intro h; exact ⟨fun k hk ↦ h k (by omega), by simpa using h (m + 1) le_rfl⟩
      · rintro ⟨h1, h2⟩ k hk
        rcases lt_or_eq_of_le hk with hlt | rfl
        · exact h1 k (Nat.lt_succ_iff.mp hlt)
        · exact h2
    rw [hreg_split, hW_split, ih (by omega) (by omega) n' hn'_anti hn'_range lam',
      and_congr_right_iff]
    intro hW_le
    have hreg' : multiStepRegCond N M n' lam' :=
      (ih (by omega) (by omega) n' hn'_anti hn'_range lam').mpr hW_le
    rw [multiStep_step_nodeless_Icc_iff N M m hmN n hn_anti hn_range lam hW_le]
    obtain ⟨C, hC, hprod⟩ :=
      eval_neg_one_mul_eval_one_multiStepWronskianPoly N M hmN hmM n hn_anti hn_range lam
    let Q : Fin (m + 1) → ℝ := fun j ↦
      (-1 : ℝ) ^ (j.val + M) * lam j *
        ((-1 : ℝ) ^ (n j - N + 1) * lam j + Polynomial.paraJacobiCritParam ℝ N M (n j))
    change _ ↔ 0 < (multiStepWronskianPoly N M n lam).eval (-1) *
      (multiStepWronskianPoly N M n lam).eval 1
    change (multiStepWronskianPoly N M n lam).eval (-1) *
      (multiStepWronskianPoly N M n lam).eval 1 = C * ∏ j : Fin (m + 1), Q j at hprod
    rw [hprod, Fin.prod_univ_castSucc]
    have hprev_pos : 0 < C * ∏ i : Fin m, Q i.castSucc :=
      mul_pos hC (Finset.prod_pos fun j _ ↦
        (multiStepStepCond_iff_mul_pos N M j.val (n' j) (lam' j)).mp (hreg' j))
    rw [← mul_assoc, mul_pos_iff_of_pos_left hprev_pos]
    exact multiStepStepCond_iff_mul_pos N M m (n (Fin.last m)) (lam (Fin.last m))

/-- Two-way nodelessness equivalence (Eqs. (6.3)–(6.5), (6.11) & (6.22)–(6.28)): for `m ≤ N, M`
and strictly decreasing `N + M > n₁ > ⋯ > n_m ≥ max N M`, `multiStepRegCond N M n lam` holds if
and only if every prefix polynomial Wronskian (`0 ≤ k < m`, order `k + 1`) is nonvanishing on
`[-1, 1]`. -/
theorem multiStep_nodeless_iff (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin m → ℝ) :
    multiStepRegCond N M n lam ↔
      ∀ k : ℕ, (hk : k < m) → ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        (multiStepWronskianPoly N M
          (fun i : Fin (k + 1) ↦ n (Fin.castLE (Nat.succ_le_of_lt hk) i))
          (fun i : Fin (k + 1) ↦ lam (Fin.castLE (Nat.succ_le_of_lt hk) i))).eval z ≠ 0 := by
  rw [multiStep_nodeless_Icc_iff N M hmN hmM n hn_anti hn_range lam]
  refine ⟨fun h k hk ↦ h (k + 1) (Nat.succ_le_of_lt hk), fun h k hk z hz ↦ ?_⟩
  cases k with
  | zero =>
    rw [multiStepWronskianPoly_def, polyWronskian_def, Matrix.det_isEmpty, eval_one]
    exact one_ne_zero
  | succ r => exact h r (Nat.lt_of_succ_le hk) z hz

/-- Nonvanishing of all prefix analytic Wronskians on `(0, π/2)` under `multiStepRegCond`. -/
theorem multiStep_analyticWronskian_ne_zero_of_regCond (N M : ℕ) {m : ℕ}
    (hmN : m ≤ N) (hmM : m ≤ M) (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) {lam : Fin m → ℝ}
    (hreg : multiStepRegCond N M n lam) (k : ℕ) (hk : k ≤ m) :
    ∀ x ∈ Set.Ioo 0 (π / 2),
      ODE.analyticWronskian (fun i : Fin k ↦
        tdptParaJacobiWave N M (n (Fin.castLE hk i)) (lam (Fin.castLE hk i))) x ≠ 0 := by
  have hIcc := (multiStep_nodeless_Icc_iff N M hmN hmM n hn_anti hn_range lam).mp hreg k hk
  intro x hx
  rw [multiStep_analyticWronskian_eq _ _ _ _ hx]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (tdptNegOne_ne_zero N M hx)))
    (pow_ne_zero _ (sin_two_mul_pos_of_mem_Ioo hx).ne'))
    (hIcc (Real.cos (2 * x)) (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx)))

/-- Two-way nodelessness equivalence on `(0, π/2)` augmented with endpoint nonvanishing at
`z = ±1` for all prefix polynomial Wronskians (Eqs. (6.3)–(6.5) & (6.22)–(6.28)). -/
theorem multiStep_analyticWronskian_nodeless_iff (N M : ℕ) {m : ℕ}
    (hmN : m ≤ N) (hmM : m ≤ M) (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin m → ℝ) :
    multiStepRegCond N M n lam ↔
      ∀ k : ℕ, (hk : k < m) →
        (∀ x ∈ Set.Ioo 0 (π / 2),
          ODE.analyticWronskian (fun i : Fin (k + 1) ↦
            tdptParaJacobiWave N M (n (Fin.castLE (Nat.succ_le_of_lt hk) i))
              (lam (Fin.castLE (Nat.succ_le_of_lt hk) i))) x ≠ 0) ∧
        (multiStepWronskianPoly N M
          (fun i : Fin (k + 1) ↦ n (Fin.castLE (Nat.succ_le_of_lt hk) i))
          (fun i : Fin (k + 1) ↦ lam (Fin.castLE (Nat.succ_le_of_lt hk) i))).eval (-1) ≠ 0 ∧
        (multiStepWronskianPoly N M
          (fun i : Fin (k + 1) ↦ n (Fin.castLE (Nat.succ_le_of_lt hk) i))
          (fun i : Fin (k + 1) ↦ lam (Fin.castLE (Nat.succ_le_of_lt hk) i))).eval 1 ≠ 0 := by
  rw [multiStep_nodeless_iff N M hmN hmM n hn_anti hn_range lam]
  refine forall₂_congr fun k hk ↦ ?_
  let Wk := multiStepWronskianPoly N M
    (fun i : Fin (k + 1) ↦ n (Fin.castLE (Nat.succ_le_of_lt hk) i))
    (fun i : Fin (k + 1) ↦ lam (Fin.castLE (Nat.succ_le_of_lt hk) i))
  change (∀ z ∈ Set.Icc (-1 : ℝ) 1, Wk.eval z ≠ 0) ↔
    (∀ x ∈ Set.Ioo 0 (π / 2), ODE.analyticWronskian (fun i : Fin (k + 1) ↦
      tdptParaJacobiWave N M (n (Fin.castLE (Nat.succ_le_of_lt hk) i))
        (lam (Fin.castLE (Nat.succ_le_of_lt hk) i))) x ≠ 0) ∧
    Wk.eval (-1) ≠ 0 ∧ Wk.eval 1 ≠ 0
  constructor
  · intro hIcc
    refine ⟨fun x hx ↦ ?_, hIcc (-1) (by norm_num), hIcc 1 (by norm_num)⟩
    rw [multiStep_analyticWronskian_eq _ _ _ _ hx]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (tdptNegOne_ne_zero N M hx)))
      (pow_ne_zero _ (sin_two_mul_pos_of_mem_Ioo hx).ne'))
      (hIcc (Real.cos (2 * x)) (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx)))
  · rintro ⟨hIoo, hm1, hp1⟩ z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hlo
    · exact hm1
    · rcases eq_or_lt_of_le hz.2 with rfl | hhi
      · exact hp1
      · obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo ⟨hlo, hhi⟩
        have h0 := hIoo x hx
        rw [multiStep_analyticWronskian_eq _ _ _ _ hx] at h0
        exact right_ne_zero_of_mul h0

/-! ### 5. `m`-Step Extended Potential & Chain Recurrences (Eqs. (2.7) & (6.29)–(6.33)) -/

/-- Additive step-energy identity `∑_{i=0}^{m-1} E_{-1}(N - i, M - i) = E_{-m}(N, M)`
(Eq. (6.33)). -/
theorem sum_tdptStepEnergy_one (N M m : ℕ) (hmN : m ≤ N) (hmM : m ≤ M) :
    (∑ i ∈ Finset.range m, tdptStepEnergy (N - i) (M - i) 1) = tdptStepEnergy N M m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hmN) (Nat.le_of_succ_le hmM),
      ← tdptStepEnergy_succ N M r (Nat.le_of_succ_le hmN) (Nat.le_of_succ_le hmM)]

/-- `m`-step Darboux–Crum rationally-extended TDPT potential
`V^{(N_m)}(x; N, M; λ₁, ..., λ_m)` (Eqs. (2.7) & (6.29)). -/
def multiStepPotential (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) (x : ℝ) : ℝ :=
  ODE.crumPotential (tdptPotential N M)
    (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t) x

/-- Definitional formula for `multiStepPotential`. -/
theorem multiStepPotential_def (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) (x : ℝ) :
    multiStepPotential N M n lam x =
      ODE.crumPotential (tdptPotential N M)
        (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t) x :=
  rfl

/-- Step-by-step Darboux potential recurrence along a seed chain: appending `(n_last, lam_last)` to
`(n₀, lam₀)` transforms `multiStepPotential N M n₀ lam₀` by a single Darboux transformation with
seed `ODE.crumTransform (fun j t ↦ tdptParaJacobiWave N M (n₀ j) (lam₀ j) t)
(tdptParaJacobiWave N M n_last lam_last)` (Eqs. (2.7) & (6.1)–(6.2)). -/
theorem multiStepPotential_succ_eq_darbouxPotential (N M : ℕ) {m : ℕ}
    (n₀ : Fin m → ℕ) (lam₀ : Fin m → ℝ) (n_last : ℕ) (lam_last : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2))
    (hW₀ : ODE.analyticWronskian (fun j t ↦ tdptParaJacobiWave N M (n₀ j) (lam₀ j) t) x ≠ 0)
    (hW₁ : ODE.analyticWronskian
      (Fin.snoc (fun j t ↦ tdptParaJacobiWave N M (n₀ j) (lam₀ j) t)
        (tdptParaJacobiWave N M n_last lam_last)) x ≠ 0) :
    multiStepPotential N M (Fin.snoc n₀ n_last) (Fin.snoc lam₀ lam_last) x =
      ODE.darbouxPotential (multiStepPotential N M n₀ lam₀)
        (ODE.crumTransform (fun j t ↦ tdptParaJacobiWave N M (n₀ j) (lam₀ j) t)
          (tdptParaJacobiWave N M n_last lam_last)) x := by
  let ψ₀ : Fin m → ℝ → ℝ := fun j t ↦ tdptParaJacobiWave N M (n₀ j) (lam₀ j) t
  let ψ_last : ℝ → ℝ := tdptParaJacobiWave N M n_last lam_last
  have hsnoc : (fun j : Fin (m + 1) ↦ fun t ↦
      tdptParaJacobiWave N M (Fin.snoc (α := fun _ ↦ ℕ) n₀ n_last j)
        (Fin.snoc (α := fun _ ↦ ℝ) lam₀ lam_last j) t) =
      Fin.snoc (α := fun _ ↦ ℝ → ℝ) ψ₀ ψ_last := by
    ext j t; refine Fin.lastCases (by simp [ψ_last]) (fun i ↦ by simp [ψ₀]) j
  have hcd₀ : ContDiffAt ℝ 2 (ODE.analyticWronskian ψ₀) x :=
    contDiffAt_analyticWronskian_tdpt N M n₀ lam₀ 2 hx
  have hcd₁ : ContDiffAt ℝ 2 (ODE.analyticWronskian (Fin.snoc ψ₀ ψ_last)) x := by
    rw [← hsnoc]
    exact contDiffAt_analyticWronskian_tdpt N M (Fin.snoc n₀ n_last) (Fin.snoc lam₀ lam_last) 2 hx
  have hdiv := ODE.deriv_deriv_log_abs_div hcd₁ hcd₀ hW₁ hW₀
  have hfn : (fun t ↦ Real.log |ODE.analyticWronskian (Fin.snoc ψ₀ ψ_last) t /
      ODE.analyticWronskian ψ₀ t|) = fun t ↦ Real.log |ODE.crumTransform ψ₀ ψ_last t| := by
    ext t; rw [ODE.crumTransform_def]
  rw [hfn] at hdiv
  have hV_prev : multiStepPotential N M n₀ lam₀ x = ODE.crumPotential (tdptPotential N M) ψ₀ x :=
    multiStepPotential_def N M n₀ lam₀ x
  rw [multiStepPotential_def, hsnoc, ODE.darbouxPotential_def, hV_prev, hdiv,
    ODE.crumPotential_def, ODE.crumPotential_def]
  ring

/-- Continuity of `multiStepPotential N M n lam` on `(0, π/2)` under `multiStepRegCond`. -/
theorem continuousOn_multiStepPotential (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) {lam : Fin m → ℝ}
    (hreg : multiStepRegCond N M n lam) :
    ContinuousOn (multiStepPotential N M n lam) (Set.Ioo 0 (π / 2)) := by
  have hW_nz : ∀ x ∈ Set.Ioo 0 (π / 2),
      ODE.analyticWronskian (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t) x ≠ 0 :=
    fun x hx ↦ by
      simpa using multiStep_analyticWronskian_ne_zero_of_regCond N M hmN hmM n hn_anti hn_range
        hreg m le_rfl x hx
  exact continuousOn_crumPotential_of_contDiffOn (continuousOn_tdptPotential N M)
    (fun j ↦ contDiffOn_tdptParaJacobiWave N M (n j) (lam j)) hW_nz

/-- Rational-extension formula for `multiStepPotential` (Eq. (6.30)). -/
theorem multiStepPotential_eq (N M : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (lam : Fin m → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2))
    (hW : (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x)) ≠ 0) :
    multiStepPotential N M n lam x =
      tdptPotential ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x + tdptStepEnergy N M m -
        8 * (1 - Real.cos (2 * x) ^ 2) *
          deriv (deriv (fun z ↦ Real.log |(multiStepWronskianPoly N M n lam).eval z|))
            (Real.cos (2 * x)) +
        8 * Real.cos (2 * x) *
          deriv (fun z ↦ Real.log |(multiStepWronskianPoly N M n lam).eval z|)
            (Real.cos (2 * x)) := by
  let F : Fin m → ℝ → ℝ :=
    fun j z ↦ (Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)).eval z
  have hfn : (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t) =
      fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t)) :=
    funext fun j ↦ funext fun t ↦ tdptParaJacobiWave_def N M (n j) (lam j) t
  have hW_eq : ODE.analyticWronskian F =
      fun z ↦ (multiStepWronskianPoly N M n lam).eval z := by
    ext z; rw [multiStepWronskianPoly_def, eval_polyWronskian]
  rw [multiStepPotential_def, hfn, crumPotential_tdptNegOne_mul N M hm1 hmN hmM F
    (fun j z _ ↦ ((contDiffAt_poly_eval _ z).of_le le_top).contDiffWithinAt)
    hx (by rw [hW_eq]; exact hW), hW_eq]

/-- Rational-extension formula for `multiStepPotential` under `multiStepRegCond` (Eq. (6.30)). -/
theorem multiStepPotential_eq_of_regCond (N M : ℕ) {m : ℕ} (hm1 : 1 ≤ m)
    (hmN : m ≤ N) (hmM : m ≤ M) (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) {lam : Fin m → ℝ}
    (hreg : multiStepRegCond N M n lam) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    multiStepPotential N M n lam x =
      tdptPotential ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x + tdptStepEnergy N M m -
        8 * (1 - Real.cos (2 * x) ^ 2) *
          deriv (deriv (fun z ↦ Real.log |(multiStepWronskianPoly N M n lam).eval z|))
            (Real.cos (2 * x)) +
        8 * Real.cos (2 * x) *
          deriv (fun z ↦ Real.log |(multiStepWronskianPoly N M n lam).eval z|)
            (Real.cos (2 * x)) := by
  have hW : (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x)) ≠ 0 := by
    simpa using (multiStep_nodeless_Icc_iff N M hmN hmM n hn_anti hn_range lam).mp hreg m le_rfl
      (Real.cos (2 * x)) (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx))
  exact multiStepPotential_eq N M hm1 hmN hmM n lam hx hW

end Papers.arxiv_2410_05003
