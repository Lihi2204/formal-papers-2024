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
public import Papers.arxiv_2410_05003.MultiStep
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Multi-Step Eigenstates, Exceptional Para-Jacobi Polynomials, and `L²` Orthogonality

Formalizes the multi-step spectral theory and exceptional orthogonal polynomials of
`arXiv:2410.05003v2` (*"$m$-step rational extensions of the trigonometric Darboux–Pöschl–Teller
potential based on para-Jacobi polynomials"*, Yves Grandati and Christiane Quesne,
J. Math. Phys. 66 (2025) 102101):

1. **Asymptotic Dirichlet boundary conditions (Eq. (3.3))**: `tendsto_tdptWave_zero` and
   `tendsto_tdptWave_pi_div_two`.
2. **Multi-step eigenstates and omitted-seed indexing (Eqs. (6.34)–(6.35))**: `omitFin`,
   `multiStepExcitedWave`, and `multiStepAddedWave`.
3. **Exceptional para-Jacobi polynomials `Q_k^{(n₁,...,n_m)}` and Wronskian factorization
   (Eqs. (6.36)–(6.42))**: `multiStepRPolyMatrix`, `multiStepPolyQMatrix`, `multiStepPolyQ`,
   `multiStepRMatrixMinor`, `multiStepPolyQ_neg_eq_minor`, `polyWronskian_multiStep_jacobi_eq`,
   `multiStepPolyQ_nat_ne_zero_and_natDegree`, `multiStepExcitedWave_eq`, and
   `multiStepAddedWave_eq`.
4. **Schrödinger eigenvalue equations, confining boundary couplings, and `L²((-1, 1), μ)`
   orthogonality (Eqs. (6.34)–(6.35) & (6.43))**: `multiStepExcitedWave_schrodingerOp`,
   `multiStepAddedWave_schrodingerOp`, `multiStepMeasure`, `multiStep_l2_orthogonality`,
   `multiStep_confining_coupling`, and the general-`m` witness `multiStep_spectral_witness`.

## Source correspondence

* `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101):
  - Eq. (3.3): `tendsto_tdptWave_zero`, `tendsto_tdptWave_pi_div_two`.
  - Section VI.B (confining coupling): `multiStep_confining_coupling`.
  - Eqs. (6.34)–(6.35): `multiStepExcitedWave`, `multiStepAddedWave`,
    `multiStepExcitedWave_schrodingerOp`, `multiStepAddedWave_schrodingerOp`,
    `multiStepEigenWave`, `multiStepEigenWave_schrodingerOp`.
  - Eq. (6.36): `jacobiPoly_mul_pow_iteratedDeriv` (used in
    `polyWronskian_multiStep_jacobi_eq`).
  - Eqs. (6.37)–(6.42): `multiStepPolyQMatrix`, `multiStepPolyQ`,
    `polyWronskian_multiStep_jacobi_eq`, `multiStepPolyQ_nat_ne_zero_and_natDegree`,
    `multiStepExcitedWave_eq`, `multiStepAddedWave_eq`, `multiStepPolyQ_neg_eq_minor`.
  - Eq. (6.43): `multiStepMeasure`, `multiStep_l2_orthogonality`.
-/

@[expose] public section

noncomputable section

open Finset Filter Matrix MeasureTheory Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

/-! ### 1. Asymptotic Dirichlet Boundary Conditions for TDPT Eigenstates (Eq. (3.3)) -/

/-- Left Dirichlet boundary limit `ψ_k(0⁺; α, β) = 0` for `α, β > 1/2` (Eq. (3.3)). -/
theorem tendsto_tdptWave_zero (α β : ℝ) (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (k : ℕ) :
    Tendsto (tdptWave α β k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦
    (1 - Real.cos (2 * x)) ^ ((α + 1 / 2) / 2) *
      (1 + Real.cos (2 * x)) ^ ((β + 1 / 2) / 2) *
      (Polynomial.jacobiPoly ℝ α β k).eval (Real.cos (2 * x))
  have hg_cont : Continuous g :=
    (((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr (by linarith)).mul
      ((continuous_const.add (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr (by linarith))).mul
      ((Polynomial.jacobiPoly ℝ α β k).continuous.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hg0 : g 0 = 0 := by
    have hpow : (0 : ℝ) ^ ((α + 1 / 2) / 2) = 0 := Real.zero_rpow (by linarith)
    dsimp only [g]
    rw [mul_zero, Real.cos_zero, sub_self, hpow, zero_mul, zero_mul]
  have ht : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hg_cont.continuousAt (x := 0) |>.tendsto
    rw [hg0] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ht.congr' (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ rfl)

/-- Right Dirichlet boundary limit `ψ_k((π/2)⁻; α, β) = 0` for `α, β > 1/2` (Eq. (3.3)). -/
theorem tendsto_tdptWave_pi_div_two (α β : ℝ) (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (k : ℕ) :
    Tendsto (tdptWave α β k) (𝓝[<] (π / 2)) (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦
    (1 - Real.cos (2 * x)) ^ ((α + 1 / 2) / 2) *
      (1 + Real.cos (2 * x)) ^ ((β + 1 / 2) / 2) *
      (Polynomial.jacobiPoly ℝ α β k).eval (Real.cos (2 * x))
  have hg_cont : Continuous g :=
    (((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr (by linarith)).mul
      ((continuous_const.add (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr (by linarith))).mul
      ((Polynomial.jacobiPoly ℝ α β k).continuous.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hgpi : g (π / 2) = 0 := by
    have hpow : (0 : ℝ) ^ ((β + 1 / 2) / 2) = 0 := Real.zero_rpow (by linarith)
    dsimp only [g]
    rw [show 2 * (π / 2) = π by ring, Real.cos_pi, add_neg_cancel, hpow, mul_zero, zero_mul]
  have ht : Tendsto g (𝓝[<] (π / 2)) (𝓝 0) := by
    have h := hg_cont.continuousAt (x := π / 2) |>.tendsto
    rw [hgpi] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ht.congr' (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ rfl)

/-! ### 2. Omitted-Seed Indexing and Multi-Step Eigenstates (Eqs. (6.34)–(6.35)) -/

/-- Order-preserving embedding `Fin (m - 1) → Fin m` omitting index `i : Fin m`. -/
def omitFin {m : ℕ} (i : Fin m) (j : Fin (m - 1)) : Fin m :=
  ⟨if j.val < i.val then j.val else j.val + 1,
    by have := i.isLt; have := j.isLt; split_ifs <;> omega⟩

/-- Definitional formula for `omitFin`. -/
theorem omitFin_def {m : ℕ} (i : Fin m) (j : Fin (m - 1)) :
    omitFin i j =
      ⟨if j.val < i.val then j.val else j.val + 1,
        by have := i.isLt; have := j.isLt; split_ifs <;> omega⟩ :=
  rfl

/-- Strict monotonicity of `omitFin i`. -/
theorem omitFin_strictMono {m : ℕ} (i : Fin m) : StrictMono (omitFin i) := by
  intro a b hab
  rw [Fin.lt_def] at hab ⊢
  rw [omitFin_def, omitFin_def]
  dsimp only
  split_ifs <;> omega

/-- Injectivity of `omitFin i`. -/
theorem omitFin_injective {m : ℕ} (i : Fin m) : Function.Injective (omitFin i) :=
  (omitFin_strictMono i).injective

/-- Image of `omitFin i` omits `i`. -/
theorem omitFin_ne {m : ℕ} (i : Fin m) (j : Fin (m - 1)) : omitFin i j ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [omitFin_def] at hv
  dsimp only at hv
  split_ifs at hv <;> omega

/-- `m`-step Darboux–Crum excited eigenstate `ψ_k^{(N_m)}(x; N, M; λ₁, ..., λ_m)` for `k : ℕ`
(Eq. (6.34)). -/
def multiStepExcitedWave (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    (k : ℕ) (x : ℝ) : ℝ :=
  ODE.crumTransform (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t)
    (tdptWave (N : ℝ) (M : ℝ) k) x

/-- Definitional formula for `multiStepExcitedWave`. -/
theorem multiStepExcitedWave_def (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    (k : ℕ) (x : ℝ) :
    multiStepExcitedWave N M n lam k x =
      ODE.crumTransform (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t)
        (tdptWave (N : ℝ) (M : ℝ) k) x :=
  rfl

/-- `m`-step Darboux–Crum added low-lying eigenstate
`ψ_{-n_i-1}^{(N_m)}(x; N, M; λ₁, ..., λ_m)` obtained by omitting the `i`-th seed wavefunction
from the numerator Wronskian (Eq. (6.35)). -/
def multiStepAddedWave (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    (i : Fin m) (x : ℝ) : ℝ :=
  ODE.analyticWronskian
      (fun j : Fin (m - 1) ↦ fun t ↦
        tdptParaJacobiWave N M (n (omitFin i j)) (lam (omitFin i j)) t) x /
    ODE.analyticWronskian
      (fun j : Fin m ↦ fun t ↦ tdptParaJacobiWave N M (n j) (lam j) t) x

/-- Definitional formula for `multiStepAddedWave`. -/
theorem multiStepAddedWave_def (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    (i : Fin m) (x : ℝ) :
    multiStepAddedWave N M n lam i x =
      ODE.analyticWronskian
          (fun j : Fin (m - 1) ↦ fun t ↦
            tdptParaJacobiWave N M (n (omitFin i j)) (lam (omitFin i j)) t) x /
        ODE.analyticWronskian
          (fun j : Fin m ↦ fun t ↦ tdptParaJacobiWave N M (n j) (lam j) t) x :=
  rfl

/-! ### 3. Exceptional Para-Jacobi Polynomials `Q_k` and Waveforms (Eqs. (6.36)–(6.42)) -/

/-- Polynomial `r × m` para-Jacobi derivative matrix extending `multiStepRMatrix`. -/
def multiStepRPolyMatrix (N M : ℕ) {m r : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) :
    Matrix (Fin r) (Fin m) ℝ[X] :=
  Matrix.of fun i j ↦
    C (Polynomial.paraJacobiFalling ℝ (n j) i.val) *
      Polynomial.paraJacobiPoly ℝ (N - i.val) (M - i.val) (n j - i.val)
        (Polynomial.paraJacobiMultiShiftCoeff ℝ N M (n j) i.val * lam j)

/-- Entry formula for `multiStepRPolyMatrix`. -/
@[simp]
theorem multiStepRPolyMatrix_apply (N M : ℕ) {m r : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    (i : Fin r) (j : Fin m) :
    multiStepRPolyMatrix N M n lam i j =
      C (Polynomial.paraJacobiFalling ℝ (n j) i.val) *
        Polynomial.paraJacobiPoly ℝ (N - i.val) (M - i.val) (n j - i.val)
          (Polynomial.paraJacobiMultiShiftCoeff ℝ N M (n j) i.val * lam j) :=
  rfl

/-- `(m + 1) × (m + 1)` matrix defining `Q_k^{(n₁,...,n_m)}(X; N, M; λ₁, ..., λ_m)` for `k : ℕ`
(Eq. (6.38)). -/
def multiStepPolyQMatrix (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) (k : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ[X] :=
  Matrix.of fun l c ↦
    Fin.lastCases
      (C ((-2 : ℝ) ^ l.val * Polynomial.paraJacobiFalling ℝ (k + l.val) l.val) *
        (1 - X ^ 2 : ℝ[X]) ^ (m - l.val) *
        Polynomial.jacobiPoly ℝ ((N - l.val : ℕ) : ℝ) ((M - l.val : ℕ) : ℝ) (k + l.val))
      (fun j ↦ multiStepRPolyMatrix N M n lam l j) c

/-- Seed-column entry of `multiStepPolyQMatrix` at `Fin.castSucc j`. -/
@[simp]
theorem multiStepPolyQMatrix_castSucc (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    (k : ℕ) (l : Fin (m + 1)) (j : Fin m) :
    multiStepPolyQMatrix N M n lam k l (Fin.castSucc j) =
      multiStepRPolyMatrix N M n lam l j := by
  simp [multiStepPolyQMatrix]

/-- Final Jacobi-column entry of `multiStepPolyQMatrix` at `Fin.last m`. -/
@[simp]
theorem multiStepPolyQMatrix_last (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    (k : ℕ) (l : Fin (m + 1)) :
    multiStepPolyQMatrix N M n lam k l (Fin.last m) =
      C ((-2 : ℝ) ^ l.val * Polynomial.paraJacobiFalling ℝ (k + l.val) l.val) *
        (1 - X ^ 2 : ℝ[X]) ^ (m - l.val) *
        Polynomial.jacobiPoly ℝ ((N - l.val : ℕ) : ℝ) ((M - l.val : ℕ) : ℝ) (k + l.val) := by
  simp [multiStepPolyQMatrix]

/-- Multi-indexed exceptional para-Jacobi polynomials `Q_k^{(n₁,...,n_m)}(X; N, M; λ₁, ..., λ_m)`
indexed by `k ∈ {-(n_i : ℤ) - 1} ∪ ℕ` (Eqs. (6.38) & (6.42)). -/
def multiStepPolyQ (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) : ℤ → ℝ[X]
  | Int.ofNat k => (multiStepPolyQMatrix N M n lam k).det
  | Int.negSucc r =>
    match Fin.find? (fun i : Fin m ↦ n i = r) with
    | some i =>
      polyWronskian (fun j : Fin (m - 1) ↦
        Polynomial.paraJacobiPoly ℝ N M (n (omitFin i j)) (lam (omitFin i j)))
    | none => 0

/-- Evaluation of `multiStepPolyQ` at nonnegative excited-state index `(k : ℤ)` (Eq. (6.38)). -/
theorem multiStepPolyQ_nat (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) (k : ℕ) :
    multiStepPolyQ N M n lam (k : ℤ) = (multiStepPolyQMatrix N M n lam k).det :=
  rfl

/-- Evaluation of `multiStepPolyQ` at low-lying index `-(n_i : ℤ) - 1` (Eqs. (6.40)–(6.42)). -/
theorem multiStepPolyQ_neg (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (hinj : Function.Injective n)
    (lam : Fin m → ℝ) (i : Fin m) :
    multiStepPolyQ N M n lam (-(n i : ℤ) - 1) =
      polyWronskian (fun j : Fin (m - 1) ↦
        Polynomial.paraJacobiPoly ℝ N M (n (omitFin i j)) (lam (omitFin i j))) := by
  rw [show -(n i : ℤ) - 1 = Int.negSucc (n i) by omega, multiStepPolyQ]
  have hfind : Fin.find? (fun j : Fin m ↦ n j = n i) = some i :=
    Fin.mem_find?_iff.mpr ⟨decide_eq_true rfl, fun j hj ↦ by simp [hinj.ne hj.ne]⟩
  rw [hfind]

/-- `(m - 1, i)` minor of `multiStepRMatrix N M n lam z` obtained by deleting the last row
`Fin.last (m - 1)` and column `i` (Eq. (6.42)). -/
def multiStepRMatrixMinor (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ)
    (i : Fin m) (z : ℝ) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  Matrix.of fun r j ↦ multiStepRMatrix N M n lam z ⟨r.val, by have := r.isLt; omega⟩ (omitFin i j)

/-- Minor identity `Q_{-n_i-1}^{(n₁,...,n_m)}(z) = det[R(z)]^{m, i}` (Eq. (6.42)). -/
theorem multiStepPolyQ_neg_eq_minor (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn : ∀ j, max N M ≤ n j) (hinj : Function.Injective n)
    (lam : Fin m → ℝ) (i : Fin m) (z : ℝ) :
    (multiStepPolyQ N M n lam (-(n i : ℤ) - 1)).eval z =
      (multiStepRMatrixMinor N M n lam i z).det := by
  rw [multiStepPolyQ_neg N M n hinj lam i]
  change (multiStepWronskianPoly N M (n ∘ omitFin i) (lam ∘ omitFin i)).eval z = _
  rw [eval_multiStepWronskianPoly N M (by omega) (by omega) (n ∘ omitFin i)
    (fun j ↦ hn (omitFin i j)) (lam ∘ omitFin i) z]
  congr 1

/-- Polynomial Wronskian factorization for excited states (Eqs. (6.36) & (6.38)):
`W(p_{n₁}^{(-N,-M)}, ..., p_{n_m}^{(-N,-M)}, (1 - X)^N (1 + X)^M P_k^{(N,M)}) =`
`(1 - X)^{N - m} (1 + X)^{M - m} Q_k^{(n₁,...,n_m)}`. -/
theorem polyWronskian_multiStep_jacobi_eq (N M : ℕ) {m : ℕ} (hmN : m + 1 ≤ N) (hmM : m + 1 ≤ M)
    (n : Fin m → ℕ) (hn : ∀ j, max N M ≤ n j) (lam : Fin m → ℝ) (k : ℕ) :
    polyWronskian (Fin.snoc
        (fun j : Fin m ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j))
        ((1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M *
          Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k)) =
      (1 - X : ℝ[X]) ^ (N - m) * (1 + X : ℝ[X]) ^ (M - m) *
        multiStepPolyQ N M n lam (k : ℤ) := by
  let S : ℝ[X] := (1 - X : ℝ[X]) ^ (N - m) * (1 + X : ℝ[X]) ^ (M - m)
  let colScale : Fin (m + 1) → ℝ[X] := Fin.snoc (fun _ : Fin m ↦ (1 : ℝ[X])) S
  have hmat :
      polyWronskianMatrix (Fin.snoc
        (fun j : Fin m ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j))
        ((1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M *
          Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k)) =
      multiStepPolyQMatrix N M n lam k * Matrix.diagonal colScale := by
    ext l c
    simp only [polyWronskianMatrix_def, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single c (fun r _ hr ↦ by simp [hr]) (by simp)]
    simp only [↓reduceIte]
    refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · simp only [colScale, Fin.snoc_last, multiStepPolyQMatrix_last]
      have hlm : l.val ≤ m := Nat.lt_succ_iff.mp l.isLt
      have hder := jacobiPoly_mul_pow_iteratedDeriv l.val N M k (by omega) (by omega)
      have h1X : (1 - X : ℝ[X]) ^ (N - l.val) =
          (1 - X : ℝ[X]) ^ (N - m) * (1 - X : ℝ[X]) ^ (m - l.val) := by
        rw [← pow_add, show (N - m) + (m - l.val) = N - l.val by omega]
      have h2X : (1 + X : ℝ[X]) ^ (M - l.val) =
          (1 + X : ℝ[X]) ^ (M - m) * (1 + X : ℝ[X]) ^ (m - l.val) := by
        rw [← pow_add, show (M - m) + (m - l.val) = M - l.val by omega]
      have hsq : (1 - X : ℝ[X]) ^ (m - l.val) * (1 + X : ℝ[X]) ^ (m - l.val) =
          (1 - X ^ 2 : ℝ[X]) ^ (m - l.val) := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hder, h1X, h2X, ← hsq]
      dsimp +zetaDelta only [S]
      ac_rfl
    · simp only [colScale, Fin.snoc_castSucc, multiStepPolyQMatrix_castSucc,
        multiStepRPolyMatrix_apply]
      have hlm : l.val ≤ m := Nat.lt_succ_iff.mp l.isLt
      rw [Polynomial.iterate_derivative_paraJacobiPoly ℝ l.val N M (n j) (by omega) (by omega)
        (le_trans (le_max_left N M) (hn j)) (le_trans (le_max_right N M) (hn j)) (lam j),
        mul_one]
  have hdiag : (Matrix.diagonal colScale).det = S := by
    rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
    simp [colScale]
  rw [polyWronskian_def, hmat, Matrix.det_mul, hdiag, multiStepPolyQ_nat]
  dsimp +zetaDelta only [S]
  ring

private lemma natDegree_one_sub_X_pow (a : ℕ) :
    ((1 - X : ℝ[X]) ^ a).natDegree = a ∧ ((1 - X : ℝ[X]) ^ a).leadingCoeff = (-1 : ℝ) ^ a := by
  have h1 : (1 - X : ℝ[X]) ^ a = C ((-1 : ℝ) ^ a) * (X - C (1 : ℝ)) ^ a := by
    have hsub : (1 - X : ℝ[X]) = C (-1 : ℝ) * (X - C (1 : ℝ)) := by simp
    rw [hsub, mul_pow, ← map_pow]
  have hm : ((X - C (1 : ℝ)) ^ a).Monic := (monic_X_sub_C (1 : ℝ)).pow a
  have hdm : ((X - C (1 : ℝ)) ^ a).natDegree = a := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hne : (-1 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  have hd : ((1 - X : ℝ[X]) ^ a).natDegree = a := by
    rw [h1, Polynomial.natDegree_C_mul hne, hdm]
  refine ⟨hd, ?_⟩
  rw [h1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hm.leadingCoeff, mul_one]

private lemma natDegree_one_add_X_pow (b : ℕ) :
    ((1 + X : ℝ[X]) ^ b).natDegree = b ∧ ((1 + X : ℝ[X]) ^ b).leadingCoeff = 1 := by
  have h1 : (1 + X : ℝ[X]) = X - C (-1 : ℝ) := by simp; ring
  have hm : ((1 + X : ℝ[X]) ^ b).Monic := by
    rw [h1]
    exact (monic_X_sub_C (-1 : ℝ)).pow b
  refine ⟨?_, hm.leadingCoeff⟩
  rw [h1, natDegree_pow, natDegree_X_sub_C, mul_one]

private lemma jacobiPoly_nat_ne_zero_and_natDegree (N M k : ℕ) :
    Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k ≠ 0 ∧
      (Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k).natDegree = k := by
  set P := Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k
  have hcoeff : P.coeff k = ((Nat.choose (N + M + 2 * k) k : ℕ) : ℝ) / 2 ^ k := by
    dsimp only [P]
    rw [Polynomial.coeff_jacobiPoly_self]
    have hsum : (N : ℝ) + (M : ℝ) + 2 * (k : ℝ) = ((N + M + 2 * k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hsum, Ring.choose_natCast]
  have hpos : (0 : ℝ) < P.coeff k := by
    rw [hcoeff]
    have hc : 0 < Nat.choose (N + M + 2 * k) k := Nat.choose_pos (by omega)
    positivity
  have hne : P ≠ 0 := fun h0 ↦ by
    rw [h0, coeff_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hne, le_antisymm (Polynomial.natDegree_jacobiPoly_le ℝ (N : ℝ) (M : ℝ) k)
    (le_natDegree_of_ne_zero hpos.ne')⟩

private lemma poly_mul_weights_ne_zero_and_natDegree (a b : ℕ) {P : ℝ[X]} (hP : P ≠ 0) :
    (1 - X : ℝ[X]) ^ a * (1 + X : ℝ[X]) ^ b * P ≠ 0 ∧
      ((1 - X : ℝ[X]) ^ a * (1 + X : ℝ[X]) ^ b * P).natDegree = a + b + P.natDegree := by
  obtain ⟨hdA, hlcA⟩ := natDegree_one_sub_X_pow a
  obtain ⟨hdB, hlcB⟩ := natDegree_one_add_X_pow b
  have hneA : (1 - X : ℝ[X]) ^ a ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [hlcA]; exact pow_ne_zero a (by norm_num))
  have hneB : (1 + X : ℝ[X]) ^ b ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hlcB]; exact one_ne_zero)
  have hneAB : (1 - X : ℝ[X]) ^ a * (1 + X : ℝ[X]) ^ b ≠ 0 := mul_ne_zero hneA hneB
  refine ⟨mul_ne_zero hneAB hP, ?_⟩
  rw [natDegree_mul hneAB hP, natDegree_mul hneA hneB, hdA, hdB]

private lemma tri_succ_nat (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => simp
  | succ r =>
    rw [show (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) by ring,
      Nat.add_mul_div_left _ _ zero_lt_two, Nat.add_sub_cancel]

/-- Nonvanishing and exact degree `∑ n_j - m(m-1)/2 + m + k` of `Q_k^{(n₁,...,n_m)}` for `k : ℕ`
(Eq. (6.38)). -/
theorem multiStepPolyQ_nat_ne_zero_and_natDegree (N M : ℕ) {m : ℕ}
    (hmN : m + 1 ≤ N) (hmM : m + 1 ≤ M)
    (n : Fin m → ℕ) (hinj : Function.Injective n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) (lam : Fin m → ℝ) (k : ℕ) :
    multiStepPolyQ N M n lam (k : ℤ) ≠ 0 ∧
      (multiStepPolyQ N M n lam (k : ℤ)).natDegree =
        (∑ j, n j) - m * (m - 1) / 2 + m + k := by
  have hnN : ∀ j, N ≤ n j := fun j ↦ le_trans (le_max_left N M) (hn_range j).1
  have hnM : ∀ j, M ≤ n j := fun j ↦ le_trans (le_max_right N M) (hn_range j).1
  set R : ℝ[X] :=
    (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k
  obtain ⟨hJ_ne, hJ_deg⟩ := jacobiPoly_nat_ne_zero_and_natDegree N M k
  obtain ⟨hR_ne, hR_deg0⟩ := poly_mul_weights_ne_zero_and_natDegree N M hJ_ne
  have hR_deg : R.natDegree = N + M + k := by rw [hR_deg0, hJ_deg]
  let Q : Fin (m + 1) → ℝ[X] :=
    Fin.snoc (fun j : Fin m ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)) R
  have hQ_ne : ∀ c : Fin (m + 1), Q c ≠ 0 := by
    refine Fin.lastCases (by rw [show Q (Fin.last m) = R by simp [Q]]; exact hR_ne) fun j ↦ ?_
    simpa [Q] using Polynomial.paraJacobiPoly_ne_zero ℝ N M (n j) (hnN j) (hnM j) (lam j)
  have hQ_deg : ∀ c : Fin (m + 1),
      (Q c).natDegree = Fin.lastCases (N + M + k) n c := by
    refine Fin.lastCases (by simpa [Q] using hR_deg) fun j ↦ ?_
    simpa [Q] using Polynomial.natDegree_paraJacobiPoly ℝ N M (n j) (hnN j) (hnM j) (lam j)
  have hQ_min : ∀ c : Fin (m + 1), (m + 1) - 1 ≤ (Q c).natDegree := by
    refine Fin.lastCases ?_ fun j ↦ ?_
    · rw [hQ_deg]; simp only [Fin.lastCases_last]; omega
    · rw [hQ_deg]; simp only [Fin.lastCases_castSucc]; have := hnN j; omega
  have hQ_inj : Function.Injective (fun c : Fin (m + 1) ↦ (Q c).natDegree) := by
    intro c₁ c₂ h
    dsimp only at h
    rw [hQ_deg c₁, hQ_deg c₂] at h
    induction c₁ using Fin.lastCases with
    | last =>
      induction c₂ using Fin.lastCases with
      | last => rfl
      | cast j₂ =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have := (hn_range j₂).2
        omega
    | cast j₁ =>
      induction c₂ using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have := (hn_range j₁).2
        omega
      | cast j₂ =>
        simp only [Fin.lastCases_castSucc] at h
        rw [hinj h]
  obtain ⟨hW_ne, hW_deg⟩ := natDegree_and_leadingCoeff_polyWronskian Q hQ_ne hQ_min hQ_inj
  have hfac := polyWronskian_multiStep_jacobi_eq N M hmN hmM n (fun j ↦ (hn_range j).1) lam k
  change polyWronskian Q = (1 - X : ℝ[X]) ^ (N - m) * (1 + X : ℝ[X]) ^ (M - m) *
    multiStepPolyQ N M n lam (k : ℤ) at hfac
  have hQk_ne : multiStepPolyQ N M n lam (k : ℤ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact hW_ne hfac
  refine ⟨hQk_ne, ?_⟩
  obtain ⟨_, hdeg_mul⟩ := poly_mul_weights_ne_zero_and_natDegree (N - m) (M - m) hQk_ne
  rw [← hfac, hW_deg, Fin.sum_univ_castSucc] at hdeg_mul
  have hsum_cast : (∑ j : Fin m, (Q j.castSucc).natDegree) = ∑ j : Fin m, n j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hQ_deg]
    simp
  have hlast_deg : (Q (Fin.last m)).natDegree = N + M + k := by
    rw [hQ_deg]
    simp
  have htri : (m + 1) * ((m + 1) - 1) / 2 = m * (m - 1) / 2 + m := by
    rw [Nat.add_sub_cancel]
    exact tri_succ_nat m
  have hsum_le : m * (m - 1) / 2 ≤ ∑ j : Fin m, n j := by
    have hsum_i : ∑ i : Fin m, i.val = m * (m - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ r) m, Finset.sum_range_id]
    rw [← hsum_i]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · calc ∑ i : Fin m, i.val ≤ ∑ _ : Fin m, (m - 1) :=
          Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt i.isLt
        _ ≤ ∑ j : Fin m, n j := Finset.sum_le_sum fun j _ ↦ by have := hnN j; omega
  rw [hsum_cast, hlast_deg, htri] at hdeg_mul
  omega

/-- Nonvanishing of `Q_{-n_i-1}^{(n₁,...,n_m)}` for every `i : Fin m`. -/
theorem multiStepPolyQ_neg_ne_zero (N M : ℕ) {m : ℕ} (hmN : m ≤ N)
    (n : Fin m → ℕ) (hn : ∀ j, max N M ≤ n j) (hinj : Function.Injective n)
    (lam : Fin m → ℝ) (i : Fin m) :
    multiStepPolyQ N M n lam (-(n i : ℤ) - 1) ≠ 0 := by
  rw [multiStepPolyQ_neg N M n hinj lam i]
  exact (multiStepWronskianPoly_ne_zero_and_natDegree N M (by omega) (n ∘ omitFin i)
    (fun j ↦ hn (omitFin i j)) (hinj.comp (omitFin_injective i)) (lam ∘ omitFin i)).1

private lemma two_mul_sin_two_mul_sq (x : ℝ) :
    (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) = Real.sin (2 * x) ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq (2 * x)]

private lemma tdptNegOne_mul_pow_sub_eq_ground (N M m : ℕ) (hmN : m ≤ N) (hmM : m ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    tdptNegOne N M x * Real.sin (2 * x) ^ m *
        (1 - Real.cos (2 * x)) ^ (N - m) * (1 + Real.cos (2 * x)) ^ (M - m) =
      tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x := by
  have h1 := one_sub_cos_two_mul_pos hx
  have h2 := one_add_cos_two_mul_pos hx
  have hs := sin_two_mul_pos_of_mem_Ioo hx
  have hsin : Real.sin (2 * x) =
      (1 - Real.cos (2 * x)) ^ (1 / 2 : ℝ) * (1 + Real.cos (2 * x)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow h1.le h2.le, two_mul_sin_two_mul_sq,
      ← Real.rpow_natCast (Real.sin (2 * x)) 2, ← Real.rpow_mul hs.le]
    norm_num
  rw [tdptNegOne_def, tdptGround_def, hsin, mul_pow,
    ← Real.rpow_natCast _ m, ← Real.rpow_mul h1.le,
    ← Real.rpow_natCast _ m, ← Real.rpow_mul h2.le,
    ← Real.rpow_natCast (1 - Real.cos (2 * x)) (N - m),
    ← Real.rpow_natCast (1 + Real.cos (2 * x)) (M - m)]
  calc
    (1 - Real.cos (2 * x)) ^ ((-(N : ℝ) + 1 / 2) / 2) *
        (1 + Real.cos (2 * x)) ^ ((-(M : ℝ) + 1 / 2) / 2) *
        ((1 - Real.cos (2 * x)) ^ ((1 / 2 : ℝ) * (m : ℝ)) *
          (1 + Real.cos (2 * x)) ^ ((1 / 2 : ℝ) * (m : ℝ))) *
        (1 - Real.cos (2 * x)) ^ ((N - m : ℕ) : ℝ) *
        (1 + Real.cos (2 * x)) ^ ((M - m : ℕ) : ℝ)
      = ((1 - Real.cos (2 * x)) ^ ((-(N : ℝ) + 1 / 2) / 2) *
          (1 - Real.cos (2 * x)) ^ ((1 / 2 : ℝ) * (m : ℝ)) *
          (1 - Real.cos (2 * x)) ^ ((N - m : ℕ) : ℝ)) *
        ((1 + Real.cos (2 * x)) ^ ((-(M : ℝ) + 1 / 2) / 2) *
          (1 + Real.cos (2 * x)) ^ ((1 / 2 : ℝ) * (m : ℝ)) *
          (1 + Real.cos (2 * x)) ^ ((M - m : ℕ) : ℝ)) := by ring
    _ = (1 - Real.cos (2 * x)) ^ (((((N - m : ℕ) : ℝ)) + 1 / 2) / 2) *
          (1 + Real.cos (2 * x)) ^ (((((M - m : ℕ) : ℝ)) + 1 / 2) / 2) := by
        rw [← Real.rpow_add h1, ← Real.rpow_add h1,
          ← Real.rpow_add h2, ← Real.rpow_add h2, Nat.cast_sub hmN, Nat.cast_sub hmM]
        congr 1 <;> congr 1 <;> ring

private lemma tdptNegOne_mul_sin_pow_pred_inv (N M m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hmM : m ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    (tdptNegOne N M x * Real.sin (2 * x) ^ (m - 1))⁻¹ =
      tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x := by
  have h1 := one_sub_cos_two_mul_pos hx
  have h2 := one_add_cos_two_mul_pos hx
  have hs := sin_two_mul_pos_of_mem_Ioo hx
  have hsin : Real.sin (2 * x) =
      (1 - Real.cos (2 * x)) ^ (1 / 2 : ℝ) * (1 + Real.cos (2 * x)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow h1.le h2.le, two_mul_sin_two_mul_sq,
      ← Real.rpow_natCast (Real.sin (2 * x)) 2, ← Real.rpow_mul hs.le]
    norm_num
  rw [tdptNegOne_def, tdptGround_def, hsin, mul_pow, mul_inv, mul_inv, mul_inv,
    ← Real.rpow_natCast _ (m - 1), ← Real.rpow_mul h1.le,
    ← Real.rpow_natCast _ (m - 1), ← Real.rpow_mul h2.le,
    ← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le, ← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le]
  calc
    (1 - Real.cos (2 * x)) ^ (-((-(N : ℝ) + 1 / 2) / 2)) *
        (1 + Real.cos (2 * x)) ^ (-((-(M : ℝ) + 1 / 2) / 2)) *
        ((1 - Real.cos (2 * x)) ^ (-((1 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ))) *
          (1 + Real.cos (2 * x)) ^ (-((1 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ))))
      = ((1 - Real.cos (2 * x)) ^ (-((-(N : ℝ) + 1 / 2) / 2)) *
          (1 - Real.cos (2 * x)) ^ (-((1 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ)))) *
        ((1 + Real.cos (2 * x)) ^ (-((-(M : ℝ) + 1 / 2) / 2)) *
          (1 + Real.cos (2 * x)) ^ (-((1 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ)))) := by ring
    _ = (1 - Real.cos (2 * x)) ^ (((((N - m : ℕ) : ℝ)) + 1 / 2) / 2) *
          (1 + Real.cos (2 * x)) ^ (((((M - m : ℕ) : ℝ)) + 1 / 2) / 2) := by
        rw [← Real.rpow_add h1, ← Real.rpow_add h2, Nat.cast_sub hmN, Nat.cast_sub hmM,
          Nat.cast_sub hm1, Nat.cast_one]
        congr 1 <;> congr 1 <;> ring

/-- Exact closed form of the `m`-step excited eigenstate `ψ_k^{(N_m)}` with `(-2)^m` prefactor
(Eq. (6.37) & repaired Eq. (6.39)). -/
theorem multiStepExcitedWave_eq (N M : ℕ) {m : ℕ} (hmN : m + 1 ≤ N) (hmM : m + 1 ≤ M)
    (n : Fin m → ℕ) (hn : ∀ j, max N M ≤ n j) (lam : Fin m → ℝ) (k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    multiStepExcitedWave N M n lam k x =
      (-2 : ℝ) ^ m * tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x *
        ((multiStepPolyQ N M n lam (k : ℤ)).eval (Real.cos (2 * x)) /
          (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x))) := by
  let R : ℝ[X] :=
    (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k
  let F : Fin (m + 1) → ℝ → ℝ :=
    Fin.snoc (α := fun _ ↦ ℝ → ℝ)
      (fun j : Fin m ↦ fun z ↦ (Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)).eval z)
      (fun z ↦ R.eval z)
  have hsn : ∀ j : Fin (m + 1),
      Fin.snoc (α := fun _ ↦ ℝ → ℝ)
        (fun r : Fin m ↦ fun t ↦ tdptParaJacobiWave N M (n r) (lam r) t)
        (tdptWave (N : ℝ) (M : ℝ) k) j =ᶠ[𝓝 x]
      fun t ↦ tdptNegOne N M t * F j (Real.cos (2 * t)) := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      simp only [Fin.snoc_last, F, tdptWave_def]
      dsimp only [R]
      simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
      rw [← tdptNegOne_mul_pow_eq_ground]
      · ring
      · exact ht
    | cast r =>
      filter_upwards with t
      simp [F, tdptParaJacobiWave_def]
  have hF_cd : ∀ j : Fin (m + 1), ContDiffAt ℝ (m + 1) (F j) (Real.cos (2 * x)) := by
    intro j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simpa [F] using (contDiffAt_poly_eval R (Real.cos (2 * x))).of_le le_top
    · simpa [F] using
        (contDiffAt_poly_eval (Polynomial.paraJacobiPoly ℝ N M (n r) (lam r))
          (Real.cos (2 * x))).of_le le_top
  have hnum :
      ODE.analyticWronskian
        (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
          (fun r : Fin m ↦ fun t ↦ tdptParaJacobiWave N M (n r) (lam r) t)
          (tdptWave (N : ℝ) (M : ℝ) k)) x =
      (-2 : ℝ) ^ ((m + 1) * ((m + 1) - 1) / 2) * tdptNegOne N M x ^ (m + 1) *
        Real.sin (2 * x) ^ ((m + 1) * ((m + 1) - 1) / 2) *
        ((1 - Real.cos (2 * x)) ^ (N - m) * (1 + Real.cos (2 * x)) ^ (M - m) *
          (multiStepPolyQ N M n lam (k : ℤ)).eval (Real.cos (2 * x))) := by
    rw [ODE.analyticWronskian_congr hsn,
      analyticWronskian_tdptNegOne_mul_comp_cos2 N M F hx hF_cd]
    have hF_poly : ODE.analyticWronskian F (Real.cos (2 * x)) =
        (polyWronskian (Fin.snoc
          (fun j : Fin m ↦ Polynomial.paraJacobiPoly ℝ N M (n j) (lam j)) R)).eval
          (Real.cos (2 * x)) := by
      rw [eval_polyWronskian]
      congr 1
      ext j z
      refine Fin.lastCases (by simp [F]) (fun r ↦ by simp [F]) j
    rw [hF_poly, polyWronskian_multiStep_jacobi_eq N M hmN hmM n hn lam k]
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
  rw [multiStepExcitedWave_def, ODE.crumTransform_def, hnum,
    multiStep_analyticWronskian_eq N M n lam hx]
  by_cases hW : (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x)) = 0
  · simp [hW]
  have htri : (m + 1) * ((m + 1) - 1) / 2 = m * (m - 1) / 2 + m := by
    rw [Nat.add_sub_cancel]
    exact tri_succ_nat m
  have hneg_ne : tdptNegOne N M x ≠ 0 := tdptNegOne_ne_zero N M hx
  have hsin_ne : Real.sin (2 * x) ≠ 0 := (sin_two_mul_pos_of_mem_Ioo hx).ne'
  rw [htri, pow_add, pow_add, pow_succ]
  rw [← tdptNegOne_mul_pow_sub_eq_ground N M m (Nat.le_of_succ_le hmN) (Nat.le_of_succ_le hmM) hx]
  field_simp [hW, hneg_ne, hsin_ne]
  ring
where
  tdptNegOne_mul_pow_eq_ground (A B : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 (π / 2)) :
      tdptNegOne A B t * (1 - Real.cos (2 * t)) ^ A * (1 + Real.cos (2 * t)) ^ B =
        tdptGround A B t :=
    tdptNegOne_mul_pow_eq_tdptGround A B ht

/-- Exact closed form of the `m`-step added eigenstate `ψ_{-n_i-1}^{(N_m)}` with `(-2)^{-(m-1)}`
prefactor (Eq. (6.40) & repaired Eq. (6.41)). -/
theorem multiStepAddedWave_eq (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hinj : Function.Injective n) (lam : Fin m → ℝ) (i : Fin m)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    multiStepAddedWave N M n lam i x =
      (1 / (-2 : ℝ)) ^ (m - 1) * tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x *
        ((multiStepPolyQ N M n lam (-(n i : ℤ) - 1)).eval (Real.cos (2 * x)) /
          (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x))) := by
  have hm1 : 1 ≤ m := Fin.pos i
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hnum_w : ODE.analyticWronskian
      (fun j t ↦ tdptParaJacobiWave N M (n (omitFin i j)) (lam (omitFin i j)) t) x =
      ODE.analyticWronskian
        (fun j t ↦ tdptParaJacobiWave N M ((n ∘ omitFin i) j) ((lam ∘ omitFin i) j) t) x := rfl
  have hQ_eq : multiStepWronskianPoly N M (n ∘ omitFin i) (lam ∘ omitFin i) =
      multiStepPolyQ N M n lam (-(n i : ℤ) - 1) :=
    (multiStepPolyQ_neg N M n hinj lam i).symm
  rw [multiStepAddedWave_def, hnum_w,
    multiStep_analyticWronskian_eq N M (n ∘ omitFin i) (lam ∘ omitFin i) hx,
    multiStep_analyticWronskian_eq N M n lam hx, hQ_eq]
  simp only [Nat.add_sub_cancel]
  by_cases hW : (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x)) = 0
  · simp [hW]
  have hinv := tdptNegOne_mul_sin_pow_pred_inv N M (r + 1) hm1 hmN hmM hx
  rw [Nat.add_sub_cancel] at hinv
  have hneg_ne : tdptNegOne N M x ≠ 0 := tdptNegOne_ne_zero N M hx
  have hsin_ne : Real.sin (2 * x) ≠ 0 := (sin_two_mul_pos_of_mem_Ioo hx).ne'
  have hpow2 : (-2 : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp2a : (-2 : ℝ) ^ (r * (r - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpown : tdptNegOne N M x ^ r ≠ 0 := pow_ne_zero _ hneg_ne
  have hpows : Real.sin (2 * x) ^ r ≠ 0 := pow_ne_zero _ hsin_ne
  have hpsa : Real.sin (2 * x) ^ (r * (r - 1) / 2) ≠ 0 := pow_ne_zero _ hsin_ne
  rw [tri_succ_nat r, pow_add, pow_add, pow_succ, one_div, inv_pow, ← hinv, mul_inv]
  field_simp [hW, hneg_ne, hsin_ne, hpow2, hp2a, hpown, hpows, hpsa]
  rw [pow_add]
  ring

/-! ### 4. Schrödinger Eigenvalue Equations & `L²((-1, 1), μ)` Orthogonality (Eqs. (6.34)–(6.43)) -/

/-- Schrödinger eigenvalue equation on `(0, π/2)` for the `m`-step excited eigenstate
`multiStepExcitedWave N M n lam k` with energy `tdptEnergy N M k` (Eq. (6.34)). -/
theorem multiStepExcitedWave_schrodingerOp (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) {lam : Fin m → ℝ}
    (hreg : multiStepRegCond N M n lam) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ODE.schrodingerOp (multiStepPotential N M n lam) (multiStepExcitedWave N M n lam k) x =
      tdptEnergy (N : ℝ) (M : ℝ) k * multiStepExcitedWave N M n lam k x := by
  have hnN : ∀ j, N ≤ n j := fun j ↦ le_trans (le_max_left N M) (hn_range j).1
  have hnM : ∀ j, M ≤ n j := fun j ↦ le_trans (le_max_right N M) (hn_range j).1
  have hV : multiStepPotential N M n lam =
      ODE.crumPotential (tdptPotential N M)
        (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t) :=
    funext fun t ↦ multiStepPotential_def N M n lam t
  have hψ : multiStepExcitedWave N M n lam k =
      ODE.crumTransform (fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t)
        (tdptWave (N : ℝ) (M : ℝ) k) :=
    funext fun t ↦ multiStepExcitedWave_def N M n lam k t
  rw [hV, hψ]
  exact ODE.schrodingerOp_crumTransform
    (fun j ↦ (contDiffAt_tdptParaJacobiWave N M (n j) (lam j) hx).of_le le_top)
    ((contDiffAt_tdptWave (N : ℝ) (M : ℝ) k hx).of_le le_top)
    (fun j ↦ eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦
      schrodingerOp_tdptParaJacobiWave N M (n j) (hnN j) (hnM j) (lam j) ht)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦
      schrodingerOp_tdptWave (N : ℝ) (M : ℝ) k ht)
    fun r hr ↦ multiStep_analyticWronskian_ne_zero_of_regCond N M hmN hmM n hn_anti hn_range
      hreg r hr x hx

private def snocOmitPerm {r : ℕ} (i : Fin (r + 1)) : Equiv.Perm (Fin (r + 1)) :=
  Equiv.ofBijective (Fin.snoc (omitFin (m := r + 1) i) i) <|
    Finite.injective_iff_bijective.mp fun a b hab ↦ by
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast k =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact False.elim (omitFin_ne i k hab.symm)
      | cast k₁ =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact False.elim (omitFin_ne i k₁ hab)
        | cast k₂ =>
          simp only [Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (omitFin_injective i hab)

private lemma analyticWronskian_permute {m : ℕ} (f : Fin m → ℝ → ℝ)
    (σ : Equiv.Perm (Fin m)) (x : ℝ) :
    ODE.analyticWronskian (fun j ↦ f (σ j)) x =
      (Equiv.Perm.sign σ : ℝ) * ODE.analyticWronskian f x := by
  rw [ODE.analyticWronskian_def, ODE.analyticWronskian_def]
  have hmat : ODE.analyticWronskianMatrix (fun j ↦ f (σ j)) x =
      (ODE.analyticWronskianMatrix f x).submatrix id σ := by
    ext i j
    rfl
  rw [hmat, Matrix.det_permute']

/-- Schrödinger eigenvalue equation on `(0, π/2)` for the `m`-step added eigenstate
`multiStepAddedWave N M n lam i` with energy `tdptNegEnergy N M (n i)` (Eq. (6.35)). -/
theorem multiStepAddedWave_schrodingerOp (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) {lam : Fin m → ℝ}
    (hreg : multiStepRegCond N M n lam) (i : Fin m) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ODE.schrodingerOp (multiStepPotential N M n lam) (multiStepAddedWave N M n lam i) x =
      tdptNegEnergy N M (n i) * multiStepAddedWave N M n lam i x := by
  have hm1 : 1 ≤ m := Fin.pos i
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hnN : ∀ j, N ≤ n j := fun j ↦ le_trans (le_max_left N M) (hn_range j).1
  have hnM : ∀ j, M ≤ n j := fun j ↦ le_trans (le_max_right N M) (hn_range j).1
  let ψ : Fin (r + 1) → ℝ → ℝ := fun j t ↦ tdptParaJacobiWave N M (n j) (lam j) t
  let ψ_omit : Fin r → ℝ → ℝ := fun j ↦ ψ (omitFin i j)
  let σ : Equiv.Perm (Fin (r + 1)) := snocOmitPerm i
  let s : ℝ := (Equiv.Perm.sign σ : ℝ)
  have hs_sq : s ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [s, hσ]
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h] at hs_sq; norm_num at hs_sq
  have hs_abs : |s| = 1 := by
    rw [← sq_abs] at hs_sq
    nlinarith [abs_nonneg s]
  have hsnoc_perm : Fin.snoc ψ_omit (ψ i) = fun j ↦ ψ (σ j) := by
    ext j t
    induction j using Fin.lastCases with
    | last => simp [σ, snocOmitPerm]
    | cast k => simp [σ, snocOmitPerm, ψ_omit]
  have hW_snoc : ∀ t, ODE.analyticWronskian (Fin.snoc ψ_omit (ψ i)) t =
      s * ODE.analyticWronskian ψ t := by
    intro t
    rw [hsnoc_perm]
    exact analyticWronskian_permute ψ σ t
  have hV_eq : multiStepPotential N M n lam =
      ODE.crumPotential (tdptPotential N M) (Fin.snoc ψ_omit (ψ i)) := by
    ext t
    rw [multiStepPotential_def, ODE.crumPotential_def, ODE.crumPotential_def]
    simp_rw [hW_snoc, abs_mul, hs_abs, one_mul]
    rfl
  let φ_tilde : ℝ → ℝ := ODE.crumTransform ψ_omit (ψ i)
  let g : ℝ → ℝ := fun t ↦ (φ_tilde t)⁻¹
  have hadded_eq : multiStepAddedWave N M n lam i = fun t ↦ s * g t := by
    ext t
    rw [multiStepAddedWave_def]
    change ODE.analyticWronskian ψ_omit t / ODE.analyticWronskian ψ t =
      s * (ODE.analyticWronskian (Fin.snoc ψ_omit (ψ i)) t / ODE.analyticWronskian ψ_omit t)⁻¹
    rw [hW_snoc t, inv_div]
    by_cases h1 : ODE.analyticWronskian ψ_omit t = 0
    · simp [h1]
    · by_cases h2 : ODE.analyticWronskian ψ t = 0
      · simp [h2]
      · field_simp [h1, h2, hs_ne]
  have hWψ_nz : ∀ t ∈ Set.Ioo 0 (π / 2), ODE.analyticWronskian ψ t ≠ 0 :=
    fun t ht ↦ multiStep_analyticWronskian_ne_zero_of_regCond N M hmN hmM n hn_anti hn_range
      hreg (r + 1) le_rfl t ht
  have hψ_cd : ∀ j, ContDiffOn ℝ ⊤ (ψ j) (Set.Ioo 0 (π / 2)) :=
    fun j ↦ contDiffOn_tdptParaJacobiWave N M (n j) (lam j)
  have h_good : ∀ y ∈ Set.Ioo 0 (π / 2),
      (∀ (k : ℕ) (hk : k ≤ r), ODE.analyticWronskian
        (fun j : Fin k ↦ ψ_omit (Fin.castLE hk j)) y ≠ 0) →
      ODE.schrodingerOp (multiStepPotential N M n lam) (multiStepAddedWave N M n lam i) y =
        tdptNegEnergy N M (n i) * multiStepAddedWave N M n lam i y := by
    intro y hy hW_pref
    have hWomit_nz : ODE.analyticWronskian ψ_omit y ≠ 0 := hW_pref r le_rfl
    have hWsnoc_nz : ODE.analyticWronskian (Fin.snoc ψ_omit (ψ i)) y ≠ 0 := by
      rw [hW_snoc y]
      exact mul_ne_zero hs_ne (hWψ_nz y hy)
    have hcd_snoc : ContDiffAt ℝ 2 (ODE.analyticWronskian (Fin.snoc ψ_omit (ψ i))) y := by
      have hev : ODE.analyticWronskian (Fin.snoc ψ_omit (ψ i)) =
          fun t ↦ s * ODE.analyticWronskian ψ t := funext hW_snoc
      rw [hev]
      exact contDiffAt_const.mul (ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦
        ((hψ_cd j).contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le le_top)
    have hcd_omit : ContDiffAt ℝ 2 (ODE.analyticWronskian ψ_omit) y :=
      ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦
        ((hψ_cd (omitFin i j)).contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le le_top
    have hφ_cd : ContDiffAt ℝ 2 φ_tilde y := hcd_snoc.div hcd_omit hWomit_nz
    have hφ_nz : φ_tilde y ≠ 0 := div_ne_zero hWsnoc_nz hWomit_nz
    have hpot_eq : ODE.darbouxPotential (ODE.crumPotential (tdptPotential N M) ψ_omit)
        φ_tilde y = multiStepPotential N M n lam y := by
      have hdiv := ODE.deriv_deriv_log_abs_div hcd_snoc hcd_omit hWsnoc_nz hWomit_nz
      change deriv (deriv (fun t ↦ Real.log |φ_tilde t|)) y = _ at hdiv
      rw [ODE.darbouxPotential_def, ODE.crumPotential_def, hdiv, hV_eq, ODE.crumPotential_def]
      ring
    have heig_prev :
        ODE.schrodingerOp (ODE.crumPotential (tdptPotential N M) ψ_omit) φ_tilde =ᶠ[𝓝 y]
          fun t ↦ tdptNegEnergy N M (n i) * φ_tilde t := by
      have hopen : ∀ (k : ℕ) (hk : k ≤ r), ∀ᶠ t in 𝓝 y,
          ODE.analyticWronskian (fun j : Fin k ↦ ψ_omit (Fin.castLE hk j)) t ≠ 0 := by
        intro k hk
        have hcont : ContinuousAt
            (ODE.analyticWronskian (fun j : Fin k ↦ ψ_omit (Fin.castLE hk j))) y :=
          (ODE.contDiffAt_analyticWronskian (n := 1) fun j ↦
            ((hψ_cd (omitFin i (Fin.castLE hk j))).contDiffAt
              (isOpen_Ioo.mem_nhds hy)).of_le le_top).continuousAt
        exact hcont.eventually_ne (hW_pref k hk)
      have hall_pref : ∀ᶠ t in 𝓝 y, ∀ k : Fin (r + 1),
          ODE.analyticWronskian
            (fun j : Fin k.val ↦ ψ_omit (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j)) t ≠ 0 :=
        Filter.eventually_all.mpr fun k ↦ hopen k.val (Nat.lt_succ_iff.mp k.isLt)
      filter_upwards [isOpen_Ioo.mem_nhds hy, hall_pref] with t ht ht_pref
      refine ODE.schrodingerOp_crumTransform
        (fun j ↦ ((hψ_cd (omitFin i j)).contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top)
        ((hψ_cd i).contDiffAt (isOpen_Ioo.mem_nhds ht) |>.of_le le_top)
        (fun j ↦ eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hu ↦
          schrodingerOp_tdptParaJacobiWave N M (n (omitFin i j)) (hnN _) (hnM _) (lam _) hu)
        (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hu ↦
          schrodingerOp_tdptParaJacobiWave N M (n i) (hnN i) (hnM i) (lam i) hu)
        fun k hk ↦ ht_pref ⟨k, Nat.lt_succ_of_le hk⟩
    have hinv := schrodingerOp_darbouxPotential_inv hφ_cd hφ_nz heig_prev
    rw [ODE.schrodingerOp_congr hpot_eq Filter.EventuallyEq.rfl] at hinv
    rw [hadded_eq, ODE.schrodingerOp_smul, hinv]
    ring
  let P_pref : Fin (r + 1) → ℝ[X] := fun k ↦
    multiStepWronskianPoly N M
      (fun j : Fin k.val ↦ n (omitFin i (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j)))
      (fun j : Fin k.val ↦ lam (omitFin i (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j)))
  have hP_ne : ∀ k : Fin (r + 1), P_pref k ≠ 0 := by
    intro k
    have hinj_k : Function.Injective
        (fun j : Fin k.val ↦ n (omitFin i (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) j))) :=
      hn_anti.injective.comp ((omitFin_injective i).comp
        (Fin.castLE_injective (Nat.lt_succ_iff.mp k.isLt)))
    exact (multiStepWronskianPoly_ne_zero_and_natDegree N M (by omega) _
      (fun j ↦ (hn_range _).1) hinj_k _).1
  let Z : Set ℝ :=
    ⋃ k : Fin (r + 1), {t ∈ Set.Ioo 0 (π / 2) | (P_pref k).eval (Real.cos (2 * t)) = 0}
  have hZ_fin : Z.Finite := by
    refine Set.finite_iUnion fun k ↦ ?_
    have hroots : ((P_pref k).roots.toFinset : Set ℝ).Finite :=
      (P_pref k).roots.toFinset.finite_toSet
    have hinj_cos : Set.InjOn (fun t : ℝ ↦ Real.cos (2 * t)) (Set.Ioo 0 (π / 2)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rw [Set.mem_Ioo] at ht₁ ht₂
      have h1 : 2 * t₁ ∈ Set.Icc 0 π := Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
      have h2 : 2 * t₂ ∈ Set.Icc 0 π := Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
      linarith [Real.injOn_cos h1 h2 heq]
    have hinj_sub : Set.InjOn (fun t : ℝ ↦ Real.cos (2 * t))
        {t ∈ Set.Ioo 0 (π / 2) | (P_pref k).eval (Real.cos (2 * t)) = 0} :=
      hinj_cos.mono fun _ ht ↦ ht.1
    have himg : (fun t : ℝ ↦ Real.cos (2 * t)) ''
        {t ∈ Set.Ioo 0 (π / 2) | (P_pref k).eval (Real.cos (2 * t)) = 0} ⊆
        ((P_pref k).roots.toFinset : Set ℝ) := by
      rintro _ ⟨t, ⟨_, ht0⟩, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne k)).mpr ht0)
    exact Set.Finite.of_finite_image (hroots.subset himg) hinj_sub
  let f : ℝ → ℝ := multiStepAddedWave N M n lam i
  have hf_cd : ContDiffOn ℝ 3 f (Set.Ioo 0 (π / 2)) := by
    have heq : Set.EqOn f
        (fun t ↦ ODE.analyticWronskian ψ_omit t / ODE.analyticWronskian ψ t) (Set.Ioo 0 (π / 2)) :=
      fun _ _ ↦ rfl
    refine ContDiffOn.congr (fun t ht ↦ ?_) heq
    have h1 : ContDiffAt ℝ 3 (ODE.analyticWronskian ψ_omit) t :=
      ODE.contDiffAt_analyticWronskian (n := 3) fun j ↦
        ((hψ_cd (omitFin i j)).contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top
    have h2 : ContDiffAt ℝ 3 (ODE.analyticWronskian ψ) t :=
      ODE.contDiffAt_analyticWronskian (n := 3) fun j ↦
        ((hψ_cd j).contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top
    exact (h1.div h2 (hWψ_nz t ht)).contDiffWithinAt
  have hf_d1 : ContDiffOn ℝ 2 (deriv f) (Set.Ioo 0 (π / 2)) :=
    (hf_cd.derivWithin isOpen_Ioo.uniqueDiffOn (m := 2) (by norm_num)).congr fun t ht ↦
      (derivWithin_of_isOpen isOpen_Ioo ht).symm
  have hf_d2 : ContinuousOn (deriv (deriv f)) (Set.Ioo 0 (π / 2)) :=
    (hf_d1.derivWithin isOpen_Ioo.uniqueDiffOn (m := 1) (by norm_num)).continuousOn.congr
      fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioo ht).symm
  have hV_cont : ContinuousOn (multiStepPotential N M n lam) (Set.Ioo 0 (π / 2)) :=
    continuousOn_multiStepPotential N M hmN hmM n hn_anti hn_range hreg
  let lhs : ℝ → ℝ := fun t ↦ ODE.schrodingerOp (multiStepPotential N M n lam) f t
  let rhs : ℝ → ℝ := fun t ↦ tdptNegEnergy N M (n i) * f t
  have hlhs_cont : ContinuousOn lhs (Set.Ioo 0 (π / 2)) := by
    have heq : Set.EqOn lhs (fun t ↦ -deriv (deriv f) t + multiStepPotential N M n lam t * f t)
        (Set.Ioo 0 (π / 2)) := fun t _ ↦ ODE.schrodingerOp_def _ _ _
    exact ContinuousOn.congr (hf_d2.neg.add (hV_cont.mul hf_cd.continuousOn)) heq
  have hrhs_cont : ContinuousOn rhs (Set.Ioo 0 (π / 2)) :=
    continuousOn_const.mul hf_cd.continuousOn
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp
    (hlhs_cont.continuousAt (isOpen_Ioo.mem_nhds hx)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp
    (hrhs_cont.continuousAt (isOpen_Ioo.mem_nhds hx)) (ε / 2) (half_pos hε)
  set δ := min (min δ₁ δ₂) (min x (π / 2 - x))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hx.1 (sub_pos.mpr hx.2))
  have hsub : Set.Ioo (x - δ) (x + δ) ⊆ Set.Ioo 0 (π / 2) := Set.Ioo_subset_Ioo
    (by linarith [le_trans (min_le_right (min δ₁ δ₂) _) (min_le_left x (π / 2 - x))])
    (by linarith [le_trans (min_le_right (min δ₁ δ₂) _) (min_le_right x (π / 2 - x))])
  obtain ⟨y, hy, hyZ⟩ := ((Set.Ioo_infinite (by linarith : x - δ < x + δ)).sdiff hZ_fin).nonempty
  have hy_ioo : y ∈ Set.Ioo 0 (π / 2) := hsub hy
  have hy_pref : ∀ (k : ℕ) (hk : k ≤ r),
      ODE.analyticWronskian (fun j : Fin k ↦ ψ_omit (Fin.castLE hk j)) y ≠ 0 := by
    intro k hk
    have hP_nz : (P_pref ⟨k, Nat.lt_succ_of_le hk⟩).eval (Real.cos (2 * y)) ≠ 0 := by
      intro h0
      exact hyZ (Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, hy_ioo, h0⟩)
    have hfn : (fun j : Fin k ↦ ψ_omit (Fin.castLE hk j)) =
        fun j : Fin k ↦ fun t ↦ tdptParaJacobiWave N M
          (n (omitFin i (Fin.castLE (Nat.lt_succ_iff.mp (Nat.lt_succ_of_le hk)) j)))
          (lam (omitFin i (Fin.castLE (Nat.lt_succ_iff.mp (Nat.lt_succ_of_le hk)) j))) t := rfl
    rw [hfn, multiStep_analyticWronskian_eq _ _ _ _ hy_ioo]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (tdptNegOne_ne_zero N M hy_ioo)))
      (pow_ne_zero _ (sin_two_mul_pos_of_mem_Ioo hy_ioo).ne')) hP_nz
  have hy_eq : lhs y = rhs y := h_good y hy_ioo hy_pref
  have hd1 : dist (lhs y) (lhs x) < ε / 2 := hball₁ (by
    rw [Real.dist_eq, abs_lt]
    have h1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hd2 : dist (rhs y) (rhs x) < ε / 2 := hball₂ (by
    rw [Real.dist_eq, abs_lt]
    have h2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [Real.dist_eq, abs_lt] at hd1 hd2
  change |lhs x - rhs x| ≤ ε
  rw [abs_le]
  constructor <;> linarith

/-- Spectral index map sending `Sum.inl k ↦ k` and `Sum.inr i ↦ -n_i - 1`. -/
def multiStepEigenIdx {m : ℕ} (n : Fin m → ℕ) : ℕ ⊕ Fin m → ℤ
  | Sum.inl k => (k : ℤ)
  | Sum.inr i => -(n i : ℤ) - 1

/-- Discrete eigenvalue `E_{idx}` for `idx : ℕ ⊕ Fin m`. -/
def multiStepEigenEnergy (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) : ℕ ⊕ Fin m → ℝ
  | Sum.inl k => tdptEnergy (N : ℝ) (M : ℝ) k
  | Sum.inr i => tdptNegEnergy N M (n i)

/-- Injectivity of `multiStepEigenEnergy N M n` across the full discrete spectrum `ℕ ⊕ Fin m`. -/
theorem multiStepEigenEnergy_injective (N M : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (hn_anti : StrictAnti n) (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) :
    Function.Injective (multiStepEigenEnergy N M n) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ tdptEnergy (N : ℝ) (M : ℝ) k := fun k ↦ by
    rw [tdptEnergy_def]
    positivity
  intro a b hab
  rcases a with k₁ | i₁ <;> rcases b with k₂ | i₂
  · exact congrArg Sum.inl ((tdptEnergy_strictMono N M).injective hab)
  · exfalso
    have hlt := tdptNegEnergy_neg (hn_range i₂).2
    have hge := hnonneg k₁
    change tdptEnergy (N : ℝ) (M : ℝ) k₁ = tdptNegEnergy N M (n i₂) at hab
    linarith
  · exfalso
    have hlt := tdptNegEnergy_neg (hn_range i₁).2
    have hge := hnonneg k₂
    change tdptNegEnergy N M (n i₁) = tdptEnergy (N : ℝ) (M : ℝ) k₂ at hab
    linarith
  · have hlt_iff : ∀ u v : Fin m, u < v →
        tdptNegEnergy N M (n v) < tdptNegEnergy N M (n u) := fun u v huv ↦
      tdptNegEnergy_lt_of_lt (le_trans (le_max_left N M) (hn_range v).1)
        (le_trans (le_max_right N M) (hn_range v).1) (hn_anti huv)
    rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
    · exfalso; exact (hlt_iff i₁ i₂ h12).ne' hab
    · rfl
    · exfalso; exact (hlt_iff i₂ i₁ h21).ne hab

/-- Unified multi-step eigenstate `ψ_{idx}^{(N_m)}` indexed by `idx : ℕ ⊕ Fin m`. -/
def multiStepEigenWave (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) :
    ℕ ⊕ Fin m → ℝ → ℝ
  | Sum.inl k => multiStepExcitedWave N M n lam k
  | Sum.inr i => multiStepAddedWave N M n lam i

/-- Unified Schrödinger eigenvalue equation across `ℕ ⊕ Fin m` (Eqs. (6.34)–(6.35)). -/
theorem multiStepEigenWave_schrodingerOp (N M : ℕ) {m : ℕ} (hmN : m ≤ N) (hmM : m ≤ M)
    (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) {lam : Fin m → ℝ}
    (hreg : multiStepRegCond N M n lam) (idx : ℕ ⊕ Fin m)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ODE.schrodingerOp (multiStepPotential N M n lam) (multiStepEigenWave N M n lam idx) x =
      multiStepEigenEnergy N M n idx * multiStepEigenWave N M n lam idx x := by
  rcases idx with k | i
  · exact multiStepExcitedWave_schrodingerOp N M hmN hmM n hn_anti hn_range hreg k hx
  · exact multiStepAddedWave_schrodingerOp N M hmN hmM n hn_anti hn_range hreg i hx

/-- Orthogonality weight measure
`μ_{n₁...n_m}^{(-N,-M)}(z) = (1 - z)^{N - m} (1 + z)^{M - m} / (det R(z))²` on `(-1, 1)`
(Eq. (6.43)). -/
def multiStepMeasure (N M : ℕ) {m : ℕ} (n : Fin m → ℕ) (lam : Fin m → ℝ) : Measure ℝ :=
  Measure.withDensity (volume.restrict (Set.Ioo (-1 : ℝ) 1))
    (fun z ↦ ENNReal.ofReal
      ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) /
        (multiStepWronskianPoly N M n lam).eval z ^ 2))

private def multiStepEigenCoeff (m : ℕ) : ℕ ⊕ Fin m → ℝ
  | Sum.inl _ => (-2 : ℝ) ^ m
  | Sum.inr _ => (1 / (-2 : ℝ)) ^ (m - 1)

private lemma multiStepEigenCoeff_ne_zero (m : ℕ) (idx : ℕ ⊕ Fin m) :
    multiStepEigenCoeff m idx ≠ 0 := by
  rcases idx with _ | _
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ (by norm_num)

private lemma multiStepEigenWave_eq_ground_mul_div (N M : ℕ) {m : ℕ}
    (hmN : m + 1 ≤ N) (hmM : m + 1 ≤ M)
    (n : Fin m → ℕ) (hinj : Function.Injective n) (hn : ∀ j, max N M ≤ n j)
    (lam : Fin m → ℝ) (idx : ℕ ⊕ Fin m) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    multiStepEigenWave N M n lam idx x =
      multiStepEigenCoeff m idx * tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x *
        ((multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval (Real.cos (2 * x)) /
          (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x))) := by
  rcases idx with k | i
  · exact multiStepExcitedWave_eq N M hmN hmM n hn lam k hx
  · exact multiStepAddedWave_eq N M (Nat.le_of_succ_le hmN) (Nat.le_of_succ_le hmM)
      n hinj lam i hx

private lemma exists_mem_Ioo_poly_eval_ne_zero' {a b : ℝ} (hab : a < b) {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ z ∈ Set.Ioo a b, P.eval z ≠ 0 := by
  have hfin : {z : ℝ | P.eval z = 0}.Finite :=
    P.roots.toFinset.finite_toSet.subset fun z hz ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hz)
  obtain ⟨z, hz, hne⟩ := ((Set.Ioo_infinite hab).sdiff hfin).nonempty
  exact ⟨z, hz, hne⟩

/-- Full `L²((-1, 1), μ_{n₁...n_m}^{(-N,-M)})` orthogonality and strict norm positivity for the
multi-step exceptional para-Jacobi polynomials `Q_k^{(n₁,...,n_m)}` across `k ∈ {-n_i - 1} ∪ ℕ`
(Eq. (6.43)). -/
theorem multiStep_l2_orthogonality (N M : ℕ) {m : ℕ} (hmN : m + 1 ≤ N) (hmM : m + 1 ≤ M)
    (n : Fin m → ℕ) (hn_anti : StrictAnti n)
    (hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M) {lam : Fin m → ℝ}
    (hreg : multiStepRegCond N M n lam) :
    let μ := multiStepMeasure N M n lam
    ∃ hLp : ∀ idx : ℕ ⊕ Fin m,
        MemLp (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval z) 2 μ,
      (∀ idx : ℕ ⊕ Fin m,
        0 < ‖(hLp idx).toLp
          (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval z)‖) ∧
      (∀ idx₁ idx₂ : ℕ ⊕ Fin m, idx₁ ≠ idx₂ →
        @inner ℝ _ _
          ((hLp idx₁).toLp
            (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx₁)).eval z))
          ((hLp idx₂).toLp
            (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx₂)).eval z)) = 0) := by
  have hmN0 : m ≤ N := Nat.le_of_succ_le hmN
  have hmM0 : m ≤ M := Nat.le_of_succ_le hmM
  have hD_ne : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      (multiStepWronskianPoly N M n lam).eval z ≠ 0 :=
    (multiStep_nodeless_Icc_iff N M hmN0 hmM0 n hn_anti hn_range lam).mp hreg m le_rfl
  have hQ_ne : ∀ idx : ℕ ⊕ Fin m,
      multiStepPolyQ N M n lam (multiStepEigenIdx n idx) ≠ 0 := by
    intro idx
    rcases idx with k | i
    · exact (multiStepPolyQ_nat_ne_zero_and_natDegree N M hmN hmM n hn_anti.injective hn_range
        lam k).1
    · exact multiStepPolyQ_neg_ne_zero N M hmN0 n (fun j ↦ (hn_range j).1) hn_anti.injective lam i
  have hQ_nz : ∀ idx : ℕ ⊕ Fin m, ∃ z₀ ∈ Set.Ioo (-1 : ℝ) 1,
      (multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval z₀ ≠ 0 :=
    fun idx ↦ exists_mem_Ioo_poly_eval_ne_zero' (by norm_num) (hQ_ne idx)
  have hnorm_mem : ∀ idx : ℕ ⊕ Fin m,
      0 < ∫ z in Set.Ioo (-1 : ℝ) 1,
        ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) /
          (multiStepWronskianPoly N M n lam).eval z ^ 2) *
          (multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval z ^ 2 ∧
      MemLp (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval z) 2
        (multiStepMeasure N M n lam) :=
    fun idx ↦ normSq_pos_and_memLp_on_Ioo_neg_one_one (N := N) (M := M) (m := m)
      hD_ne (multiStepPolyQ N M n lam (multiStepEigenIdx n idx)) (hQ_nz idx)
  have hode_idx : ∀ idx : ℕ ⊕ Fin m, ∀ x ∈ Set.Ioo 0 (π / 2),
      ODE.schrodingerOp (multiStepPotential N M n lam)
        (fun t ↦ multiStepEigenCoeff m idx *
          tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) t *
          ((multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval (Real.cos (2 * t)) /
            (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * t)))) x =
      multiStepEigenEnergy N M n idx *
        (multiStepEigenCoeff m idx *
          tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x *
          ((multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval (Real.cos (2 * x)) /
            (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * x)))) := by
    intro idx x hx
    have hev : (fun t ↦ multiStepEigenCoeff m idx *
        tdptGround ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) t *
        ((multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval (Real.cos (2 * t)) /
          (multiStepWronskianPoly N M n lam).eval (Real.cos (2 * t)))) =ᶠ[𝓝 x]
        multiStepEigenWave N M n lam idx :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
        (multiStepEigenWave_eq_ground_mul_div N M hmN hmM n hn_anti.injective
          (fun j ↦ (hn_range j).1) lam idx ht).symm
    rw [ODE.schrodingerOp_congr rfl hev, hev.eq_of_nhds]
    exact multiStepEigenWave_schrodingerOp N M hmN0 hmM0 n hn_anti hn_range hreg idx hx
  have horth : ∀ idx₁ idx₂ : ℕ ⊕ Fin m, idx₁ ≠ idx₂ →
      ∫ z in Set.Ioo (-1 : ℝ) 1,
        ((1 - z) ^ (N - m) * (1 + z) ^ (M - m) /
          (multiStepWronskianPoly N M n lam).eval z ^ 2) *
          (multiStepPolyQ N M n lam (multiStepEigenIdx n idx₁)).eval z *
          (multiStepPolyQ N M n lam (multiStepEigenIdx n idx₂)).eval z = 0 := by
    intro idx₁ idx₂ hne
    have h1 := hode_idx idx₁
    have h2 := hode_idx idx₂
    rw [Nat.cast_sub hmN0, Nat.cast_sub hmM0] at h1 h2
    exact orthogonality_on_Ioo_neg_one_one (N := N) (M := M) (m := m)
      hmN0 hmM0 hD_ne (multiStepEigenCoeff_ne_zero m idx₁) (multiStepEigenCoeff_ne_zero m idx₂)
      ((multiStepEigenEnergy_injective N M n hn_anti hn_range).ne hne) h1 h2
  dsimp only
  refine ⟨fun idx ↦ (hnorm_mem idx).2, fun idx ↦ ?_, fun idx₁ idx₂ hne ↦ ?_⟩
  · let other : ℕ ⊕ Fin m := match idx with
      | Sum.inl k => Sum.inl (k + 1)
      | Sum.inr _ => Sum.inl 0
    have hne : idx ≠ other := by
      rcases idx with _ | _ <;> simp [other]
    exact (l2_inner_eq_zero_and_norm_pos (N := N) (M := M) (m := m)
      (hnorm_mem idx).2 (hnorm_mem other).2 (horth idx other hne) (hnorm_mem idx).1).2
  · exact (l2_inner_eq_zero_and_norm_pos (N := N) (M := M) (m := m)
      (hnorm_mem idx₁).2 (hnorm_mem idx₂).2 (horth idx₁ idx₂ hne) (hnorm_mem idx₁).1).1

/-- Strong-repulsion coupling bound `g ≥ 3/4` at both singularities `0` and `π/2` for
`tdptPotential (N - m) (M - m)` when `m + 1 ≤ N, M` (Sec. VI.B). -/
theorem multiStep_confining_coupling (N M m : ℕ) (hmN : m + 1 ≤ N) (hmM : m + 1 ≤ M) :
    3 / 4 ≤ (((N - m : ℕ) : ℝ) + 1 / 2) * (((N - m : ℕ) : ℝ) - 1 / 2) ∧
      3 / 4 ≤ (((M - m : ℕ) : ℝ) + 1 / 2) * (((M - m : ℕ) : ℝ) - 1 / 2) := by
  have h1 : (1 : ℝ) ≤ ((N - m : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have h2 : (1 : ℝ) ≤ ((M - m : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  constructor <;> nlinarith

/-- General-`m` non-vacuity and full spectral witness for arbitrary chain length `m`:
constructs explicit `N = M = m + 1`, strictly decreasing `n j = 2 * m + 1 - j`, and regular
parameters `lam : Fin m → ℝ` satisfying every regularity, potential continuity, Schrödinger
eigenvalue, and `L²((-1, 1), μ)` orthogonality property simultaneously. -/
theorem multiStep_spectral_witness (m : ℕ) :
    ∃ (N M : ℕ) (n : Fin m → ℕ) (lam : Fin m → ℝ),
      m + 1 ≤ N ∧ m + 1 ≤ M ∧ StrictAnti n ∧
      (∀ j, max N M ≤ n j ∧ n j < N + M) ∧
      multiStepRegCond N M n lam ∧
      ContinuousOn (multiStepPotential N M n lam) (Set.Ioo 0 (π / 2)) ∧
      (∀ idx : ℕ ⊕ Fin m, ∀ x ∈ Set.Ioo 0 (π / 2),
        ODE.schrodingerOp (multiStepPotential N M n lam) (multiStepEigenWave N M n lam idx) x =
          multiStepEigenEnergy N M n idx * multiStepEigenWave N M n lam idx x) ∧
      (let μ := multiStepMeasure N M n lam
       ∃ hLp : ∀ idx : ℕ ⊕ Fin m,
           MemLp (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval z) 2 μ,
         (∀ idx : ℕ ⊕ Fin m,
           0 < ‖(hLp idx).toLp
             (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx)).eval z)‖) ∧
         (∀ idx₁ idx₂ : ℕ ⊕ Fin m, idx₁ ≠ idx₂ →
           @inner ℝ _ _
             ((hLp idx₁).toLp
               (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx₁)).eval z))
             ((hLp idx₂).toLp
               (fun z ↦ (multiStepPolyQ N M n lam (multiStepEigenIdx n idx₂)).eval z)) = 0)) := by
  let N := m + 1
  let M := m + 1
  let n : Fin m → ℕ := fun j ↦ 2 * m + 1 - j.val
  have hn_anti : StrictAnti n := by
    intro a b hab
    simp only [n]
    have ha : a.val < m := a.isLt
    have hb : b.val < m := b.isLt
    have hlt : a.val < b.val := hab
    omega
  have hn_range : ∀ j, max N M ≤ n j ∧ n j < N + M := by
    intro j
    have hj : j.val < m := j.isLt
    simp only [N, M, n]
    omega
  obtain ⟨lam, hreg⟩ := exists_multiStepRegCond N M m n
  refine ⟨N, M, n, lam, le_rfl, le_rfl, hn_anti, hn_range, hreg,
    continuousOn_multiStepPotential N M (by omega) (by omega) n hn_anti hn_range hreg,
    fun idx x hx ↦
      multiStepEigenWave_schrodingerOp N M (by omega) (by omega) n hn_anti hn_range hreg idx hx,
    multiStep_l2_orthogonality N M (by omega) (by omega) n hn_anti hn_range hreg⟩

end Papers.arxiv_2410_05003
