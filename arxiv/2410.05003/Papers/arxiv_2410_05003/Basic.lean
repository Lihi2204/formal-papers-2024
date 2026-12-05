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
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.ParaJacobi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trigonometric Darboux–Pöschl–Teller Potential, Para-Jacobi Seeds, and Darboux–Crum Gauge Tools

Foundational definitions and Schrödinger / Darboux–Crum gauge reductions for the formalization of
`arXiv:2410.05003v2` (*"$m$-step rational extensions of the trigonometric Darboux–Pöschl–Teller
potential based on para-Jacobi polynomials"*, Yves Grandati and Christiane Quesne,
J. Math. Phys. 66 (2025) 102101):

1. **TDPT baseline (Sec. III)**: `tdptPotential` (Eqs. (3.1)–(3.2)), `tdptGround` (Eq. (3.5)),
   `tdptEnergy` and `tdptWave` (Eq. (3.4)), `tdptNegOne` (Eq. (3.12)), `tdptParaJacobiWave`
   (Eq. (3.11)), `tdptNegEnergy`, and `tdptStepEnergy`.
2. **Trigonometric & gauge identities on `(0, π/2)`**: `sin_pos_of_mem_Ioo`,
   `cos_pos_of_mem_Ioo`, positivity and range of `cos (2x)`, `tdptNegOne_eq_inv_tdptGround`,
   `tdptNegOne_mul_deriv_cos2_pow`, and energy ordering.
3. **Schrödinger eigenvalue equations & Darboux–Crum gauge reductions (Secs. II–III)**:
   `contDiffAt_cos2`, exact eigenvalue equations on `(0, π/2)`, shape invariance
   `darbouxPotential_tdptNegOne` (Eq. (5.21)), reciprocal Darboux eigenfunctions
   `schrodingerOp_darbouxPotential_inv`, analytic-to-polynomial Wronskian reductions
   `analyticWronskian_tdptNegOne_mul_comp_cos2`, and the `m`-step Crum potential identity
   `crumPotential_tdptNegOne_mul`.

## Source correspondence

* `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101):
  - Section II, Eqs. (2.1)–(2.7): `schrodingerOp_darbouxPotential_inv`,
    `analyticWronskian_tdptNegOne_mul_comp_cos2`, `crumPotential_tdptNegOne_mul`.
  - Section III.A, Eqs. (3.1)–(3.7): `tdptPotential`, `tdptPotential_eq_cos_two_mul`, `tdptGround`,
    `tdptGround_eq_sin_cos`, `tdptEnergy`, `tdptWave`, `schrodingerOp_tdptWave`.
  - Section III.B, Eqs. (3.8)–(3.12): `tdptNegOne`, `tdptNegOne_eq_inv_tdptGround`,
    `tdptParaJacobiWave`, `tdptNegEnergy`, `schrodingerOp_tdptParaJacobiWave`.
  - Sections IV–VI, Eqs. (4.2), (5.3), (5.21)–(5.23), (6.30)–(6.33): `tdptStepEnergy`,
    `tdptNegEnergy_sub_tdptNegEnergy`, `darbouxPotential_tdptNegOne`,
    `crumPotential_tdptNegOne_mul`.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

/-! ### 1. TDPT Potential, Ground State, Eigenstates, Energies, and Para-Jacobi Seeds -/

/-- Trigonometric Darboux–Pöschl–Teller (TDPT) potential with zero ground-state energy on
`(0, π/2)` (Eq. (3.1)):
`V(x; α, β) = (α + 1/2)(α - 1/2) / sin² x + (β + 1/2)(β - 1/2) / cos² x - (α + β + 1)²`. -/
def tdptPotential (α β x : ℝ) : ℝ :=
  (α + 1 / 2) * (α - 1 / 2) / Real.sin x ^ 2 +
    (β + 1 / 2) * (β - 1 / 2) / Real.cos x ^ 2 - (α + β + 1) ^ 2

/-- Definitional formula for `tdptPotential`. -/
theorem tdptPotential_def (α β x : ℝ) :
    tdptPotential α β x =
      (α + 1 / 2) * (α - 1 / 2) / Real.sin x ^ 2 +
        (β + 1 / 2) * (β - 1 / 2) / Real.cos x ^ 2 - (α + β + 1) ^ 2 :=
  rfl

/-- Exact equality `tdptPotential α β x = Polynomial.jacobiPotential (α + 1/2) (β + 1/2) x`. -/
theorem tdptPotential_eq_jacobiPotential (α β x : ℝ) :
    tdptPotential α β x = Polynomial.jacobiPotential (α + 1 / 2) (β + 1 / 2) x := by
  rw [tdptPotential_def, Polynomial.jacobiPotential_def]
  ring

/-- Expression of `tdptPotential` in the adapted variable `z = cos (2 * x)` (Eq. (3.2)):
`V(x; α, β) = 2(α + 1/2)(α - 1/2) / (1 - z) + 2(β + 1/2)(β - 1/2) / (1 + z) - (α + β + 1)²`. -/
theorem tdptPotential_eq_cos_two_mul (α β x : ℝ) :
    tdptPotential α β x =
      2 * (α + 1 / 2) * (α - 1 / 2) / (1 - Real.cos (2 * x)) +
        2 * (β + 1 / 2) * (β - 1 / 2) / (1 + Real.cos (2 * x)) - (α + β + 1) ^ 2 := by
  have hsin : 1 - Real.cos (2 * x) = 2 * Real.sin x ^ 2 := by
    have := Real.sin_sq_add_cos_sq x
    rw [Real.cos_two_mul]
    linarith
  have hcos : 1 + Real.cos (2 * x) = 2 * Real.cos x ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  rw [tdptPotential_def, hsin, hcos]
  ring

/-- Ground-state wavefunction `ψ₀(x; α, β) = (1 - cos 2x)^((α + 1/2)/2) (1 + cos 2x)^((β + 1/2)/2)`
of the TDPT potential (Eq. (3.5)). -/
def tdptGround (α β x : ℝ) : ℝ :=
  (1 - Real.cos (2 * x)) ^ ((α + 1 / 2) / 2) * (1 + Real.cos (2 * x)) ^ ((β + 1 / 2) / 2)

/-- Definitional formula for `tdptGround`. -/
theorem tdptGround_def (α β x : ℝ) :
    tdptGround α β x =
      (1 - Real.cos (2 * x)) ^ ((α + 1 / 2) / 2) *
        (1 + Real.cos (2 * x)) ^ ((β + 1 / 2) / 2) :=
  rfl

/-- Discrete eigenvalue `E_k(α, β) = 4 k (α + β + 1 + k)` of the TDPT potential (Eq. (3.4)). -/
def tdptEnergy (α β : ℝ) (k : ℕ) : ℝ :=
  4 * (k : ℝ) * (α + β + 1 + (k : ℝ))

/-- Definitional formula for `tdptEnergy`. -/
theorem tdptEnergy_def (α β : ℝ) (k : ℕ) :
    tdptEnergy α β k = 4 * (k : ℝ) * (α + β + 1 + (k : ℝ)) :=
  rfl

@[simp]
theorem tdptEnergy_zero (α β : ℝ) : tdptEnergy α β 0 = 0 := by
  simp [tdptEnergy_def]

/-- Exact equality `tdptEnergy α β k = Polynomial.jacobiEnergy (α + 1/2) (β + 1/2) k`. -/
theorem tdptEnergy_eq_jacobiEnergy (α β : ℝ) (k : ℕ) :
    tdptEnergy α β k = Polynomial.jacobiEnergy (α + 1 / 2) (β + 1 / 2) k := by
  rw [tdptEnergy_def, Polynomial.jacobiEnergy_def]
  ring

/-- Physical eigenfunction `ψ_k(x; α, β) = ψ₀(x; α, β) P_k^{(α, β)}(cos 2x)` (Eq. (3.4)). -/
def tdptWave (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  tdptGround α β x * (Polynomial.jacobiPoly ℝ α β k).eval (Real.cos (2 * x))

/-- Definitional formula for `tdptWave`. -/
theorem tdptWave_def (α β : ℝ) (k : ℕ) (x : ℝ) :
    tdptWave α β k x =
      tdptGround α β x * (Polynomial.jacobiPoly ℝ α β k).eval (Real.cos (2 * x)) :=
  rfl

@[simp]
theorem tdptWave_zero (α β x : ℝ) : tdptWave α β 0 x = tdptGround α β x := by
  simp [tdptWave_def]

/-- Para-Jacobi gauge factor `ψ_{-1}(x; N, M) = ψ₀(x; -N, -M)` (Eq. (3.12)). -/
def tdptNegOne (N M : ℕ) (x : ℝ) : ℝ :=
  tdptGround (-(N : ℝ)) (-(M : ℝ)) x

/-- Definitional formula for `tdptNegOne`. -/
theorem tdptNegOne_def (N M : ℕ) (x : ℝ) :
    tdptNegOne N M x = tdptGround (-(N : ℝ)) (-(M : ℝ)) x :=
  rfl

/-- Para-Jacobi seed wavefunction `ψ_{-n-1}(x; N, M; λ) = ψ_{-1}(x; N, M) p_n^{(-N,-M)}(cos 2x; λ)`
(Eq. (3.11)). -/
def tdptParaJacobiWave (N M n : ℕ) (lam x : ℝ) : ℝ :=
  tdptNegOne N M x * (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x))

/-- Definitional formula for `tdptParaJacobiWave`. -/
theorem tdptParaJacobiWave_def (N M n : ℕ) (lam x : ℝ) :
    tdptParaJacobiWave N M n lam x =
      tdptNegOne N M x * (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * x)) :=
  rfl

/-- Formal seed eigenvalue `E_{-n-1}(N, M) = -4 (n + 1) (N + M - n)` (Eq. (3.4) at `-n - 1`). -/
def tdptNegEnergy (N M n : ℕ) : ℝ :=
  -4 * ((n : ℝ) + 1) * ((N : ℝ) + (M : ℝ) - (n : ℝ))

/-- Definitional formula for `tdptNegEnergy`. -/
theorem tdptNegEnergy_def (N M n : ℕ) :
    tdptNegEnergy N M n = -4 * ((n : ℝ) + 1) * ((N : ℝ) + (M : ℝ) - (n : ℝ)) :=
  rfl

/-- Energy shift `E_{-m}(N, M) = -4 m (N + M - m + 1)` under `m` shape-invariance steps. -/
def tdptStepEnergy (N M m : ℕ) : ℝ :=
  -4 * (m : ℝ) * ((N : ℝ) + (M : ℝ) - (m : ℝ) + 1)

/-- Definitional formula for `tdptStepEnergy`. -/
theorem tdptStepEnergy_def (N M m : ℕ) :
    tdptStepEnergy N M m = -4 * (m : ℝ) * ((N : ℝ) + (M : ℝ) - (m : ℝ) + 1) :=
  rfl

@[simp]
theorem tdptStepEnergy_zero (N M : ℕ) : tdptStepEnergy N M 0 = 0 := by
  simp [tdptStepEnergy_def]

/-- One-step shape-invariance energy shift `E_{-1}(N, M) = -4 (N + M)`. -/
theorem tdptStepEnergy_one (N M : ℕ) : tdptStepEnergy N M 1 = -4 * ((N : ℝ) + (M : ℝ)) := by
  simp [tdptStepEnergy_def]

/-- Two-step shape-invariance energy shift `E_{-2}(N, M) = -8 (N + M - 1)`. -/
theorem tdptStepEnergy_two (N M : ℕ) : tdptStepEnergy N M 2 = -8 * ((N : ℝ) + (M : ℝ) - 1) := by
  simp [tdptStepEnergy_def]
  ring

/-- Additive step recursion `E_{-(m+1)}(N, M) = E_{-m}(N, M) + E_{-1}(N - m, M - m)` (Eqs. (5.22)
and (6.33)). -/
theorem tdptStepEnergy_succ (N M m : ℕ) (hmN : m ≤ N) (hmM : m ≤ M) :
    tdptStepEnergy N M (m + 1) =
      tdptStepEnergy N M m + tdptStepEnergy (N - m) (M - m) 1 := by
  simp only [tdptStepEnergy_def, Nat.cast_sub hmN, Nat.cast_sub hmM]
  push_cast
  ring

/-! ### 2. Basic Trigonometric & Gauge Identities on `(0, π/2)` -/

/-- Strict positivity `0 < sin x` on `(0, π/2)`. -/
theorem sin_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])

/-- Strict positivity `0 < cos x` on `(0, π/2)`. -/
theorem cos_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩

/-- Strict positivity `0 < sin (2 * x)` on `(0, π/2)`. -/
theorem sin_two_mul_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : 0 < Real.sin (2 * x) := by
  rw [Real.sin_two_mul]
  exact mul_pos (mul_pos two_pos (sin_pos_of_mem_Ioo hx)) (cos_pos_of_mem_Ioo hx)

/-- Half-angle identity `1 - cos (2 * x) = 2 * sin² x`. -/
theorem one_sub_cos_two_mul_eq (x : ℝ) : 1 - Real.cos (2 * x) = 2 * Real.sin x ^ 2 := by
  have := Real.sin_sq_add_cos_sq x
  rw [Real.cos_two_mul]
  linarith

/-- Half-angle identity `1 + cos (2 * x) = 2 * cos² x`. -/
theorem one_add_cos_two_mul_eq (x : ℝ) : 1 + Real.cos (2 * x) = 2 * Real.cos x ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- Strict positivity `0 < 1 - cos (2 * x)` on `(0, π/2)`. -/
theorem one_sub_cos_two_mul_pos {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : 0 < 1 - Real.cos (2 * x) := by
  rw [one_sub_cos_two_mul_eq]
  exact mul_pos two_pos (sq_pos_of_pos (sin_pos_of_mem_Ioo hx))

/-- Strict positivity `0 < 1 + cos (2 * x)` on `(0, π/2)`. -/
theorem one_add_cos_two_mul_pos {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : 0 < 1 + Real.cos (2 * x) := by
  rw [one_add_cos_two_mul_eq]
  exact mul_pos two_pos (sq_pos_of_pos (cos_pos_of_mem_Ioo hx))

/-- For `x ∈ (0, π/2)`, the adapted coordinate `cos (2 * x)` lies in `(-1, 1)`. -/
theorem cos_two_mul_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    Real.cos (2 * x) ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [one_add_cos_two_mul_pos hx], by linarith [one_sub_cos_two_mul_pos hx]⟩

/-- For all `x : ℝ`, `cos (2 * x)` lies in `[-1, 1]`. -/
theorem cos_two_mul_mem_Icc (x : ℝ) : Real.cos (2 * x) ∈ Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos (2 * x), Real.cos_le_one (2 * x)⟩

/-- Surjectivity of `x ↦ cos (2 * x)` from `(0, π/2)` onto `(-1, 1)`. -/
theorem exists_cos_two_mul_eq_of_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    ∃ x ∈ Ioo 0 (π / 2), Real.cos (2 * x) = z := by
  refine ⟨Real.arccos z / 2, ⟨?_, ?_⟩, ?_⟩
  · have hpos : 0 < Real.arccos z := Real.arccos_pos.mpr hz.2
    linarith
  · have hlt : Real.arccos z < π := Real.arccos_lt_pi.mpr hz.1
    linarith
  · rw [show 2 * (Real.arccos z / 2) = Real.arccos z by ring,
      Real.cos_arccos hz.1.le hz.2.le]

/-- Strict positivity of `tdptGround α β x` on `(0, π/2)`. -/
theorem tdptGround_pos (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    0 < tdptGround α β x :=
  mul_pos (Real.rpow_pos_of_pos (one_sub_cos_two_mul_pos hx) _)
    (Real.rpow_pos_of_pos (one_add_cos_two_mul_pos hx) _)

/-- Nonvanishing of `tdptGround α β x` on `(0, π/2)`. -/
theorem tdptGround_ne_zero (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptGround α β x ≠ 0 :=
  (tdptGround_pos α β hx).ne'

/-- Strict positivity of `tdptNegOne N M x` on `(0, π/2)`. -/
theorem tdptNegOne_pos (N M : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    0 < tdptNegOne N M x :=
  tdptGround_pos _ _ hx

/-- Nonvanishing of `tdptNegOne N M x` on `(0, π/2)`. -/
theorem tdptNegOne_ne_zero (N M : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptNegOne N M x ≠ 0 :=
  (tdptNegOne_pos N M hx).ne'

private lemma two_mul_sq_rpow_half {y : ℝ} (hy : 0 < y) (p : ℝ) :
    (2 * y ^ 2) ^ (p / 2) = (2 : ℝ) ^ (p / 2) * y ^ p := by
  rw [Real.mul_rpow two_pos.le (sq_nonneg y), ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]
  congr 2
  ring

/-- Repaired Eq. (3.5): on `(0, π/2)`,
`tdptGround α β x = 2^((α + β + 1)/2) * sin x ^ (α + 1/2) * cos x ^ (β + 1/2)`. -/
theorem tdptGround_eq_sin_cos (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptGround α β x =
      (2 : ℝ) ^ ((α + β + 1) / 2) *
        Real.sin x ^ (α + 1 / 2) * Real.cos x ^ (β + 1 / 2) := by
  rw [tdptGround_def, one_sub_cos_two_mul_eq, one_add_cos_two_mul_eq,
    two_mul_sq_rpow_half (sin_pos_of_mem_Ioo hx), two_mul_sq_rpow_half (cos_pos_of_mem_Ioo hx),
    show (α + β + 1) / 2 = (α + 1 / 2) / 2 + (β + 1 / 2) / 2 by ring,
    Real.rpow_add two_pos]
  ring

/-- Comparison between `tdptGround α β` and `Polynomial.jacobiGround (α + 1/2) (β + 1/2)` on
`(0, π/2)`. -/
theorem tdptGround_eq_jacobiGround (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptGround α β x =
      (2 : ℝ) ^ ((α + β + 1) / 2) *
        Polynomial.jacobiGround (α + 1 / 2) (β + 1 / 2) x := by
  rw [tdptGround_eq_sin_cos α β hx, Polynomial.jacobiGround_def]
  ring

/-- Comparison between `tdptWave α β k` and `Polynomial.jacobiWave (α + 1/2) (β + 1/2) k` on
`(0, π/2)`. -/
theorem tdptWave_eq_jacobiWave (α β : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptWave α β k x =
      (2 : ℝ) ^ ((α + β + 1) / 2) *
        Polynomial.jacobiWave (α + 1 / 2) (β + 1 / 2) k x := by
  rw [tdptWave_def, tdptGround_eq_jacobiGround α β hx, Polynomial.jacobiWave_def]
  simp only [add_sub_cancel_right]
  ring

/-- Eq. (3.12): `ψ_{-1}(x; N, M) = (ψ₀(x; N - 1, M - 1))⁻¹` on `(0, π/2)` for `1 ≤ N, 1 ≤ M`. -/
theorem tdptNegOne_eq_inv_tdptGround (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptNegOne N M x = (tdptGround ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x)⁻¹ := by
  rw [tdptNegOne_def, tdptGround_def, tdptGround_def, mul_inv,
    ← Real.rpow_neg (one_sub_cos_two_mul_pos hx).le,
    ← Real.rpow_neg (one_add_cos_two_mul_pos hx).le, Nat.cast_sub hN, Nat.cast_sub hM]
  push_cast
  congr 1 <;> congr 1 <;> ring

/-- Step identity for `ψ_{-1}(x; N, M)` under `(dz/dx)^m = (-2 * sin 2x)^m`. -/
theorem tdptNegOne_mul_deriv_cos2_pow (N M m : ℕ) (hmN : m ≤ N) (hmM : m ≤ M)
    {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptNegOne N M x * (-2 * Real.sin (2 * x)) ^ m =
      (-2 : ℝ) ^ m * tdptNegOne (N - m) (M - m) x := by
  have h1 := one_sub_cos_two_mul_pos hx
  have h2 := one_add_cos_two_mul_pos hx
  have hsin2 : Real.sin (2 * x) =
      (1 - Real.cos (2 * x)) ^ (1 / 2 : ℝ) * (1 + Real.cos (2 * x)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow h1.le h2.le,
      show (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) = Real.sin (2 * x) ^ 2 by
        have := Real.sin_sq_add_cos_sq (2 * x)
        linarith,
      ← Real.rpow_natCast (Real.sin (2 * x)) 2,
      ← Real.rpow_mul (sin_two_mul_pos_of_mem_Ioo hx).le]
    norm_num
  have hpow : (-2 * Real.sin (2 * x)) ^ m =
      (-2 : ℝ) ^ m *
        ((1 - Real.cos (2 * x)) ^ ((m : ℝ) / 2) * (1 + Real.cos (2 * x)) ^ ((m : ℝ) / 2)) := by
    rw [mul_pow, hsin2, mul_pow,
      show ((1 - Real.cos (2 * x)) ^ (1 / 2 : ℝ)) ^ m =
          (1 - Real.cos (2 * x)) ^ ((m : ℝ) / 2) by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul h1.le]
        ring_nf,
      show ((1 + Real.cos (2 * x)) ^ (1 / 2 : ℝ)) ^ m =
          (1 + Real.cos (2 * x)) ^ ((m : ℝ) / 2) by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul h2.le]
        ring_nf]
  rw [hpow, tdptNegOne_def, tdptNegOne_def, tdptGround_def, tdptGround_def]
  calc
    (1 - Real.cos (2 * x)) ^ ((-(N : ℝ) + 1 / 2) / 2) *
        (1 + Real.cos (2 * x)) ^ ((-(M : ℝ) + 1 / 2) / 2) *
        ((-2 : ℝ) ^ m *
          ((1 - Real.cos (2 * x)) ^ ((m : ℝ) / 2) * (1 + Real.cos (2 * x)) ^ ((m : ℝ) / 2)))
      = (-2 : ℝ) ^ m *
          (((1 - Real.cos (2 * x)) ^ ((-(N : ℝ) + 1 / 2) / 2) *
            (1 - Real.cos (2 * x)) ^ ((m : ℝ) / 2)) *
           ((1 + Real.cos (2 * x)) ^ ((-(M : ℝ) + 1 / 2) / 2) *
            (1 + Real.cos (2 * x)) ^ ((m : ℝ) / 2))) := by ring
    _ = (-2 : ℝ) ^ m *
          ((1 - Real.cos (2 * x)) ^ ((-((N - m : ℕ) : ℝ) + 1 / 2) / 2) *
           (1 + Real.cos (2 * x)) ^ ((-((M - m : ℕ) : ℝ) + 1 / 2) / 2)) := by
        rw [← Real.rpow_add h1, ← Real.rpow_add h2, Nat.cast_sub hmN, Nat.cast_sub hmM]
        congr 2 <;> congr 1 <;> ring

/-- Gauge conversion `ψ_{-1}(x; A, B) (1 - z)^A (1 + z)^B = ψ₀(x; A, B)` on `(0, π/2)`. -/
theorem tdptNegOne_mul_pow_eq_tdptGround (A B : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptNegOne A B x * (1 - Real.cos (2 * x)) ^ A * (1 + Real.cos (2 * x)) ^ B =
      tdptGround A B x := by
  have h1 := one_sub_cos_two_mul_pos hx
  have h2 := one_add_cos_two_mul_pos hx
  rw [tdptNegOne_def, tdptGround_def, tdptGround_def,
    ← Real.rpow_natCast (1 - Real.cos (2 * x)) A,
    ← Real.rpow_natCast (1 + Real.cos (2 * x)) B]
  calc
    (1 - Real.cos (2 * x)) ^ ((-(A : ℝ) + 1 / 2) / 2) *
        (1 + Real.cos (2 * x)) ^ ((-(B : ℝ) + 1 / 2) / 2) *
        (1 - Real.cos (2 * x)) ^ (A : ℝ) * (1 + Real.cos (2 * x)) ^ (B : ℝ)
      = ((1 - Real.cos (2 * x)) ^ ((-(A : ℝ) + 1 / 2) / 2) *
          (1 - Real.cos (2 * x)) ^ (A : ℝ)) *
        ((1 + Real.cos (2 * x)) ^ ((-(B : ℝ) + 1 / 2) / 2) *
          (1 + Real.cos (2 * x)) ^ (B : ℝ)) := by ring
    _ = (1 - Real.cos (2 * x)) ^ (((A : ℝ) + 1 / 2) / 2) *
        (1 + Real.cos (2 * x)) ^ (((B : ℝ) + 1 / 2) / 2) := by
        rw [← Real.rpow_add h1, ← Real.rpow_add h2]
        congr 1 <;> congr 1 <;> ring

/-- Energy separation identity (Eq. (5.3)):
`E_{-n₁-1}(N, M) - E_{-n₂-1}(N, M) = 4 (n₁ - n₂)(n₁ + n₂ - N - M + 1)`. -/
theorem tdptNegEnergy_sub_tdptNegEnergy (N M n₁ n₂ : ℕ) :
    tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂ =
      4 * ((n₁ : ℝ) - (n₂ : ℝ)) * ((n₁ : ℝ) + (n₂ : ℝ) - (N : ℝ) - (M : ℝ) + 1) := by
  rw [tdptNegEnergy_def, tdptNegEnergy_def]
  ring

/-- Negativity `E_{-n-1}(N, M) < 0` whenever `n < N + M`. -/
theorem tdptNegEnergy_neg {N M n : ℕ} (hnm : n < N + M) : tdptNegEnergy N M n < 0 := by
  rw [tdptNegEnergy_def]
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (N : ℝ) + (M : ℝ) - (n : ℝ) := by
    have : (n : ℝ) < (N : ℝ) + (M : ℝ) := by exact_mod_cast hnm
    linarith
  nlinarith

/-- Strict monotonicity `E_{-n₂-1}(N, M) < E_{-n₁-1}(N, M)` for `max N M ≤ n₂ < n₁`. -/
theorem tdptNegEnergy_lt_of_lt {N M n₁ n₂ : ℕ} (hN : N ≤ n₂) (hM : M ≤ n₂)
    (hlt : n₂ < n₁) :
    tdptNegEnergy N M n₂ < tdptNegEnergy N M n₁ := by
  rw [← sub_pos, tdptNegEnergy_sub_tdptNegEnergy]
  have h1 : (0 : ℝ) < (n₁ : ℝ) - (n₂ : ℝ) := by
    have : (n₂ : ℝ) < (n₁ : ℝ) := by exact_mod_cast hlt
    linarith
  have h2 : (0 : ℝ) < (n₁ : ℝ) + (n₂ : ℝ) - (N : ℝ) - (M : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hN
    have : (M : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hM
    have : (n₂ : ℝ) < (n₁ : ℝ) := by exact_mod_cast hlt
    linarith
  positivity

/-- `tdptNegEnergy N M` is strictly increasing on `{n : ℕ | max N M ≤ n}`. -/
theorem tdptNegEnergy_strictMonoOn (N M : ℕ) :
    StrictMonoOn (tdptNegEnergy N M) {n : ℕ | max N M ≤ n} := fun _ ha _ _ hab ↦
  tdptNegEnergy_lt_of_lt (le_trans (le_max_left N M) ha)
    (le_trans (le_max_right N M) ha) hab

/-- Strict monotonicity of the physical TDPT spectrum `k ↦ E_k(N, M)`. -/
theorem tdptEnergy_strictMono (N M : ℕ) : StrictMono (tdptEnergy (N : ℝ) (M : ℝ)) := by
  intro a b hab
  rw [tdptEnergy_def, tdptEnergy_def]
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

/-! ### 3. Smoothness & Schrödinger Eigenvalue Equations on `(0, π/2)` -/

/-- `C^∞` smoothness of `t ↦ cos (2 * t)` at any `x : ℝ`. -/
theorem contDiffAt_cos2 (x : ℝ) : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ Real.cos (2 * t)) x :=
  Real.contDiff_cos.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id)

/-- First derivative `d/dx (cos 2x) = -2 sin 2x`. -/
theorem deriv_cos2 (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.cos (2 * t)) x = -2 * Real.sin (2 * x) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * x) * 2) x :=
    (Real.hasDerivAt_cos (2 * x)).comp x (by simpa using (hasDerivAt_id x).const_mul 2)
  rw [hd.deriv]
  ring

/-- Second derivative `d²/dx² (cos 2x) = -4 cos 2x`. -/
theorem deriv2_cos2 (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.cos (2 * t))) x = -4 * Real.cos (2 * x) := by
  have hfn : deriv (fun t : ℝ ↦ Real.cos (2 * t)) = fun t ↦ -2 * Real.sin (2 * t) :=
    funext deriv_cos2
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ -2 * Real.sin (2 * t)) (-2 * (Real.cos (2 * x) * 2)) x :=
    ((Real.hasDerivAt_sin (2 * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul 2)).const_mul (-2)
  rw [hd.deriv]
  ring

/-- `C^∞` smoothness of polynomial evaluation `t ↦ P.eval t` at `z : ℝ`. -/
theorem contDiffAt_poly_eval (P : ℝ[X]) (z : ℝ) :
    ContDiffAt ℝ ⊤ (fun t : ℝ ↦ P.eval t) z :=
  P.induction_on' (fun _ _ hp hq ↦ by simpa only [eval_add] using hp.add hq) fun k a ↦ by
    simpa only [eval_monomial] using
      (contDiffAt_const.mul (contDiffAt_id.pow k) : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ a * t ^ k) z)

/-- Global `C^∞` smoothness of polynomial evaluation `t ↦ P.eval t`. -/
theorem contDiff_poly_eval (P : ℝ[X]) : ContDiff ℝ ⊤ (fun t : ℝ ↦ P.eval t) :=
  contDiff_iff_contDiffAt.mpr (contDiffAt_poly_eval P)

/-- First derivative of `t ↦ P.eval t` equals `P.derivative.eval z`. -/
theorem deriv_poly_eval (P : ℝ[X]) (z : ℝ) :
    deriv (fun t : ℝ ↦ P.eval t) z = P.derivative.eval z :=
  (P.hasDerivAt z).deriv

/-- Second derivative of `t ↦ P.eval t` equals `P.derivative.derivative.eval z`. -/
theorem deriv2_poly_eval (P : ℝ[X]) (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ P.eval t)) z = P.derivative.derivative.eval z := by
  have hfn : deriv (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ P.derivative.eval t :=
    funext (deriv_poly_eval P)
  rw [hfn, deriv_poly_eval P.derivative z]

/-- Pointwise `C^∞` smoothness of `tdptGround α β` on `(0, π/2)`. -/
theorem contDiffAt_tdptGround (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ContDiffAt ℝ ⊤ (tdptGround α β) x := by
  have h1 : ContDiffAt ℝ ⊤ (fun t ↦ 1 - Real.cos (2 * t)) x :=
    contDiffAt_const.sub (contDiffAt_cos2 x)
  have h2 : ContDiffAt ℝ ⊤ (fun t ↦ 1 + Real.cos (2 * t)) x :=
    contDiffAt_const.add (contDiffAt_cos2 x)
  exact (h1.rpow_const_of_ne (one_sub_cos_two_mul_pos hx).ne').mul
    (h2.rpow_const_of_ne (one_add_cos_two_mul_pos hx).ne')

/-- `C^∞` smoothness of `tdptGround α β` on `(0, π/2)`. -/
theorem contDiffOn_tdptGround (α β : ℝ) :
    ContDiffOn ℝ ⊤ (tdptGround α β) (Ioo 0 (π / 2)) := fun _ hx ↦
  (contDiffAt_tdptGround α β hx).contDiffWithinAt

/-- Pointwise `C^∞` smoothness of `tdptNegOne N M` on `(0, π/2)`. -/
theorem contDiffAt_tdptNegOne (N M : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ContDiffAt ℝ ⊤ (tdptNegOne N M) x :=
  contDiffAt_tdptGround _ _ hx

/-- `C^∞` smoothness of `tdptNegOne N M` on `(0, π/2)`. -/
theorem contDiffOn_tdptNegOne (N M : ℕ) :
    ContDiffOn ℝ ⊤ (tdptNegOne N M) (Ioo 0 (π / 2)) :=
  contDiffOn_tdptGround _ _

/-- Pointwise `C^∞` smoothness of `tdptWave α β k` on `(0, π/2)`. -/
theorem contDiffAt_tdptWave (α β : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ContDiffAt ℝ ⊤ (tdptWave α β k) x :=
  (contDiffAt_tdptGround α β hx).mul
    ((contDiffAt_poly_eval _ _).comp x (contDiffAt_cos2 x))

/-- `C^∞` smoothness of `tdptWave α β k` on `(0, π/2)`. -/
theorem contDiffOn_tdptWave (α β : ℝ) (k : ℕ) :
    ContDiffOn ℝ ⊤ (tdptWave α β k) (Ioo 0 (π / 2)) := fun _ hx ↦
  (contDiffAt_tdptWave α β k hx).contDiffWithinAt

/-- Pointwise `C^∞` smoothness of `tdptParaJacobiWave N M n lam` on `(0, π/2)`. -/
theorem contDiffAt_tdptParaJacobiWave (N M n : ℕ) (lam : ℝ) {x : ℝ}
    (hx : x ∈ Ioo 0 (π / 2)) :
    ContDiffAt ℝ ⊤ (tdptParaJacobiWave N M n lam) x :=
  (contDiffAt_tdptNegOne N M hx).mul
    ((contDiffAt_poly_eval _ _).comp x (contDiffAt_cos2 x))

/-- `C^∞` smoothness of `tdptParaJacobiWave N M n lam` on `(0, π/2)`. -/
theorem contDiffOn_tdptParaJacobiWave (N M n : ℕ) (lam : ℝ) :
    ContDiffOn ℝ ⊤ (tdptParaJacobiWave N M n lam) (Ioo 0 (π / 2)) := fun _ hx ↦
  (contDiffAt_tdptParaJacobiWave N M n lam hx).contDiffWithinAt

/-- Continuity of `tdptPotential α β` on `(0, π/2)`. -/
theorem continuousOn_tdptPotential (α β : ℝ) :
    ContinuousOn (tdptPotential α β) (Ioo 0 (π / 2)) := by
  refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
  · exact continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2)
      fun _ hx ↦ pow_ne_zero 2 (sin_pos_of_mem_Ioo hx).ne'
  · exact continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
      fun _ hx ↦ pow_ne_zero 2 (cos_pos_of_mem_Ioo hx).ne'

/-- Ground-state kernel equation `(-d²/dx² + V(x; α, β)) ψ₀(x; α, β) = 0` on `(0, π/2)`. -/
theorem schrodingerOp_tdptGround (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.schrodingerOp (tdptPotential α β) (tdptGround α β) x = 0 := by
  have hev : tdptGround α β =ᶠ[𝓝 x]
      fun t ↦ (2 : ℝ) ^ ((α + β + 1) / 2) *
        Polynomial.jacobiGround (α + 1 / 2) (β + 1 / 2) t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ tdptGround_eq_jacobiGround α β ht
  rw [ODE.schrodingerOp_congr (tdptPotential_eq_jacobiPotential α β x) hev,
    ODE.schrodingerOp_smul, Polynomial.schrodingerOp_jacobiGround _ _ hx, mul_zero]

private lemma tdpt_drift_eq (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    2 * (deriv (tdptGround α β) x / tdptGround α β x) * (-2 * Real.sin (2 * x)) =
      4 * (β - α) - 4 * (α + β + 1) * Real.cos (2 * x) := by
  have hs := sin_pos_of_mem_Ioo hx
  have hc := cos_pos_of_mem_Ioo hx
  have hjg_fn : Polynomial.jacobiGround (α + 1 / 2) (β + 1 / 2) =
      fun t : ℝ ↦ Real.sin t ^ (α + 1 / 2) * Real.cos t ^ (β + 1 / 2) :=
    funext (Polynomial.jacobiGround_def _ _)
  have hd : HasDerivAt (Polynomial.jacobiGround (α + 1 / 2) (β + 1 / 2))
      (((α + 1 / 2) * (Real.cos x / Real.sin x) -
        (β + 1 / 2) * (Real.sin x / Real.cos x)) *
        Polynomial.jacobiGround (α + 1 / 2) (β + 1 / 2) x) x := by
    rw [hjg_fn]
    refine (((Real.hasDerivAt_sin x).rpow_const (Or.inl hs.ne')).fun_mul
      ((Real.hasDerivAt_cos x).rpow_const (Or.inl hc.ne'))).congr_deriv ?_
    rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_sub hc, Real.rpow_one]
    field_simp [hs.ne', hc.ne']
    ring
  have hev : tdptGround α β =ᶠ[𝓝 x]
      fun t ↦ (2 : ℝ) ^ ((α + β + 1) / 2) *
        Polynomial.jacobiGround (α + 1 / 2) (β + 1 / 2) t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ tdptGround_eq_jacobiGround α β ht
  have hder : deriv (tdptGround α β) x =
      (2 : ℝ) ^ ((α + β + 1) / 2) *
        deriv (Polynomial.jacobiGround (α + 1 / 2) (β + 1 / 2)) x := by
    rw [hev.deriv_eq, deriv_const_mul_field]
  have h2ne : (2 : ℝ) ^ ((α + β + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [hder, tdptGround_eq_jacobiGround α β hx, mul_div_mul_left _ _ h2ne, hd.deriv,
    mul_div_cancel_right₀ _ (Polynomial.jacobiGround_pos _ _ hx).ne']
  have hsin2 : -2 * Real.sin (2 * x) = -4 * Real.sin x * Real.cos x := by
    rw [Real.sin_two_mul]
    ring
  have htrig : ((α + 1 / 2) * (Real.cos x / Real.sin x) -
      (β + 1 / 2) * (Real.sin x / Real.cos x)) * (-4 * Real.sin x * Real.cos x) =
      -4 * (α + 1 / 2) * Real.cos x ^ 2 + 4 * (β + 1 / 2) * Real.sin x ^ 2 := by
    field_simp [hs.ne', hc.ne']
    ring
  rw [mul_assoc, hsin2, htrig]
  have hcs : 2 * (-4 * (α + 1 / 2) * Real.cos x ^ 2 + 4 * (β + 1 / 2) * Real.sin x ^ 2) =
      -4 * (α + 1 / 2) * (2 * Real.cos x ^ 2) + 4 * (β + 1 / 2) * (2 * Real.sin x ^ 2) := by
    ring
  rw [hcs, ← one_add_cos_two_mul_eq, ← one_sub_cos_two_mul_eq]
  ring

/-- Action of `schrodingerOp (tdptPotential α β)` on `tdptGround α β * (P ∘ cos 2·)` on
`(0, π/2)`. -/
theorem schrodingerOp_tdptGround_mul_poly (α β : ℝ) (P : ℝ[X]) {x : ℝ}
    (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.schrodingerOp (tdptPotential α β)
        (fun t ↦ tdptGround α β t * P.eval (Real.cos (2 * t))) x =
      tdptGround α β x * (-4 * ((1 - Real.cos (2 * x) ^ 2) *
        P.derivative.derivative.eval (Real.cos (2 * x)) +
        ((β - α) - (α + β + 2) * Real.cos (2 * x)) *
        P.derivative.eval (Real.cos (2 * x)))) := by
  have hφ0 := tdptGround_pos α β hx
  have hgauge := ODE.inv_mul_schrodingerOp_div_comp (U := tdptPotential α β)
    (φ₀ := tdptGround α β) (η := fun t ↦ Real.cos (2 * t)) (Ξ := fun _ ↦ 1)
    (P := fun t ↦ P.eval t) ((contDiffAt_tdptGround α β hx).of_le le_top)
    ((contDiffAt_cos2 x).of_le le_top) contDiffAt_const
    ((contDiffAt_poly_eval P _).of_le le_top) hφ0.ne' one_ne_zero
  simp only [div_one, deriv_const', zero_div, mul_zero, sub_zero, add_zero,
    schrodingerOp_tdptGround α β hx, deriv_cos2, deriv2_cos2,
    deriv_poly_eval P, deriv2_poly_eval P] at hgauge
  have hsin2 : (-2 * Real.sin (2 * x)) ^ 2 = 4 * (1 - Real.cos (2 * x) ^ 2) := by
    have := Real.sin_sq_add_cos_sq (2 * x)
    linarith
  rw [hsin2, tdpt_drift_eq α β hx, inv_mul_eq_iff_eq_mul₀ hφ0.ne'] at hgauge
  exact hgauge.trans (by ring)

/-- Parameter-negation shift `V(x; -α, -β) = V(x; α, β) + 4 (α + β)`. -/
theorem tdptPotential_neg (α β x : ℝ) :
    tdptPotential (-α) (-β) x = tdptPotential α β x + 4 * (α + β) := by
  rw [tdptPotential_def, tdptPotential_def]
  ring

/-- Exact Schrödinger eigenvalue equation for `tdptWave` on `(0, π/2)` (Eq. (3.7)). -/
theorem schrodingerOp_tdptWave (α β : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.schrodingerOp (tdptPotential α β) (tdptWave α β k) x =
      tdptEnergy α β k * tdptWave α β k x := by
  have hode := congrArg (eval (Real.cos (2 * x))) (Polynomial.jacobiPoly_ode ℝ α β k)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero] at hode
  have hfn : tdptWave α β k =
      fun t ↦ tdptGround α β t * (Polynomial.jacobiPoly ℝ α β k).eval (Real.cos (2 * t)) :=
    funext (tdptWave_def α β k)
  rw [hfn, schrodingerOp_tdptGround_mul_poly α β (Polynomial.jacobiPoly ℝ α β k) hx, tdptEnergy_def]
  linear_combination -4 * tdptGround α β x * hode

/-- Exact Schrödinger eigenvalue equation for `tdptParaJacobiWave` on `(0, π/2)` (Eq. (3.10)). -/
theorem schrodingerOp_tdptParaJacobiWave (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.schrodingerOp (tdptPotential N M) (tdptParaJacobiWave N M n lam) x =
      tdptNegEnergy N M n * tdptParaJacobiWave N M n lam x := by
  have hode := congrArg (eval (Real.cos (2 * x)))
    (Polynomial.paraJacobiPoly_ode ℝ N M n hN hM lam)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero] at hode
  have hfn : tdptParaJacobiWave N M n lam =
      fun t ↦ tdptGround (-(N : ℝ)) (-(M : ℝ)) t *
        (Polynomial.paraJacobiPoly ℝ N M n lam).eval (Real.cos (2 * t)) :=
    funext (tdptParaJacobiWave_def N M n lam)
  have hpot : tdptPotential (N : ℝ) (M : ℝ) x =
      tdptPotential (-(N : ℝ)) (-(M : ℝ)) x - 4 * ((N : ℝ) + (M : ℝ)) := by
    rw [tdptPotential_neg]
    ring
  rw [hfn, ODE.schrodingerOp_def, hpot]
  have hmul := schrodingerOp_tdptGround_mul_poly (-(N : ℝ)) (-(M : ℝ))
    (Polynomial.paraJacobiPoly ℝ N M n lam) hx
  rw [ODE.schrodingerOp_def] at hmul
  rw [tdptNegEnergy_def]
  linear_combination hmul - 4 * tdptGround (-(N : ℝ)) (-(M : ℝ)) x * hode

/-- Exact Schrödinger eigenvalue equation for `tdptNegOne N M` on `(0, π/2)`. -/
theorem schrodingerOp_tdptNegOne (N M : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.schrodingerOp (tdptPotential N M) (tdptNegOne N M) x =
      tdptStepEnergy N M 1 * tdptNegOne N M x := by
  have h1 : tdptNegOne N M = fun t ↦ tdptGround (-(N : ℝ)) (-(M : ℝ)) t * (1 : ℝ[X]).eval
      (Real.cos (2 * t)) := funext fun t ↦ by simp [tdptNegOne_def]
  have hpot : tdptPotential (N : ℝ) (M : ℝ) x =
      tdptPotential (-(N : ℝ)) (-(M : ℝ)) x - 4 * ((N : ℝ) + (M : ℝ)) := by
    rw [tdptPotential_neg]
    ring
  rw [h1, ODE.schrodingerOp_def, hpot]
  have hmul := schrodingerOp_tdptGround_mul_poly (-(N : ℝ)) (-(M : ℝ)) (1 : ℝ[X]) hx
  rw [ODE.schrodingerOp_def] at hmul
  simp only [derivative_one, derivative_zero, eval_zero, mul_zero, add_zero, eval_one] at hmul ⊢
  rw [tdptStepEnergy_one]
  linear_combination hmul

private lemma hasDerivAt_log_one_sub_cos2 {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 - Real.cos (2 * s)))
      (2 * Real.cos t / Real.sin t) t := by
  have h1 := one_sub_cos_two_mul_pos ht
  have hs := sin_pos_of_mem_Ioo ht
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (2 * s)) (2 * Real.sin (2 * t)) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).sub
      ((Real.hasDerivAt_cos (2 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul 2))).congr_deriv ?_
    ring
  refine (hd.log h1.ne').congr_deriv ?_
  rw [one_sub_cos_two_mul_eq, Real.sin_two_mul]
  field_simp [hs.ne']

private lemma hasDerivAt_log_one_add_cos2 {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.cos (2 * s)))
      (-2 * Real.sin t / Real.cos t) t := by
  have h2 := one_add_cos_two_mul_pos ht
  have hc := cos_pos_of_mem_Ioo ht
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).add
      ((Real.hasDerivAt_cos (2 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul 2))).congr_deriv ?_
    ring
  refine (hd.log h2.ne').congr_deriv ?_
  rw [one_add_cos_two_mul_eq, Real.sin_two_mul]
  field_simp [hc.ne']

private lemma deriv_deriv_log_sin {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    HasDerivAt (fun t ↦ Real.cos t / Real.sin t) (-(1 / Real.sin x ^ 2)) x := by
  have hs := sin_pos_of_mem_Ioo hx
  refine ((Real.hasDerivAt_cos x).fun_div (Real.hasDerivAt_sin x) hs.ne').congr_deriv ?_
  field_simp [hs.ne']
  rw [show Real.sin x ^ 2 = 1 - Real.cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]]
  ring

private lemma deriv_deriv_log_cos {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    HasDerivAt (fun t ↦ Real.sin t / Real.cos t) (1 / Real.cos x ^ 2) x := by
  have hc := cos_pos_of_mem_Ioo hx
  refine ((Real.hasDerivAt_sin x).fun_div (Real.hasDerivAt_cos x) hc.ne').congr_deriv ?_
  field_simp [hc.ne']
  rw [show Real.cos x ^ 2 = 1 - Real.sin x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]]
  ring

/-- Second logarithmic derivative of `|tdptGround α β|` on `(0, π/2)`. -/
theorem deriv_deriv_log_abs_tdptGround (α β : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    deriv (deriv (fun t ↦ Real.log |tdptGround α β t|)) x =
      -(α + 1 / 2) / Real.sin x ^ 2 - (β + 1 / 2) / Real.cos x ^ 2 := by
  have h1_ev : deriv (fun t ↦ Real.log |tdptGround α β t|) =ᶠ[𝓝 x]
      fun t ↦ (α + 1 / 2) * (Real.cos t / Real.sin t) -
        (β + 1 / 2) * (Real.sin t / Real.cos t) := by
    refine eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ ?_
    have hev_log : (fun s ↦ Real.log |tdptGround α β s|) =ᶠ[𝓝 t]
        fun s ↦ ((α + 1 / 2) / 2) * Real.log (1 - Real.cos (2 * s)) +
          ((β + 1 / 2) / 2) * Real.log (1 + Real.cos (2 * s)) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
        have hs1 := one_sub_cos_two_mul_pos hs
        have hs2 := one_add_cos_two_mul_pos hs
        simp only [tdptGround_def]
        rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs1 _) (Real.rpow_pos_of_pos hs2 _)),
          Real.log_mul (Real.rpow_pos_of_pos hs1 _).ne' (Real.rpow_pos_of_pos hs2 _).ne',
          Real.log_rpow hs1, Real.log_rpow hs2]
    have hlog := (((hasDerivAt_log_one_sub_cos2 ht).const_mul ((α + 1 / 2) / 2)).add
      ((hasDerivAt_log_one_add_cos2 ht).const_mul ((β + 1 / 2) / 2))).congr_of_eventuallyEq
      hev_log
    rw [hlog.deriv]
    ring
  rw [h1_ev.deriv_eq]
  have hd2 : HasDerivAt
      (fun t ↦ (α + 1 / 2) * (Real.cos t / Real.sin t) -
        (β + 1 / 2) * (Real.sin t / Real.cos t))
      ((α + 1 / 2) * (-(1 / Real.sin x ^ 2)) - (β + 1 / 2) * (1 / Real.cos x ^ 2)) x :=
    ((deriv_deriv_log_sin hx).const_mul (α + 1 / 2)).sub
      ((deriv_deriv_log_cos hx).const_mul (β + 1 / 2))
  rw [hd2.deriv]
  ring

/-- Shape invariance of the TDPT potential under `ψ_{-1}(x; N, M)` (Eq. (5.21)):
`darbouxPotential (tdptPotential N M) (tdptNegOne N M) x =
  tdptPotential (N - 1) (M - 1) x + tdptStepEnergy N M 1`. -/
theorem darbouxPotential_tdptNegOne (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.darbouxPotential (tdptPotential N M) (tdptNegOne N M) x =
      tdptPotential ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) x + tdptStepEnergy N M 1 := by
  simp_rw [ODE.darbouxPotential_def, tdptNegOne_def]
  rw [deriv_deriv_log_abs_tdptGround (-(N : ℝ)) (-(M : ℝ)) hx,
    tdptPotential_def, tdptPotential_def, tdptStepEnergy_one, Nat.cast_sub hN, Nat.cast_sub hM]
  push_cast
  ring

/-- Reciprocal Darboux eigenfunction theorem: if `φ₀` is `C^2` and nonzero near `x` and solves
`schrodingerOp U φ₀ =ᶠ[𝓝 x] fun t ↦ E₀ * φ₀ t`, then `t ↦ (φ₀ t)⁻¹` solves
`schrodingerOp (darbouxPotential U φ₀) (fun t ↦ (φ₀ t)⁻¹) x = E₀ * (φ₀ x)⁻¹`. -/
theorem schrodingerOp_darbouxPotential_inv {U φ₀ : ℝ → ℝ} {E₀ x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (h0 : φ₀ x ≠ 0)
    (heig₀ : ODE.schrodingerOp U φ₀ =ᶠ[𝓝 x] fun t ↦ E₀ * φ₀ t) :
    ODE.schrodingerOp (ODE.darbouxPotential U φ₀) (fun t ↦ (φ₀ t)⁻¹) x = E₀ * (φ₀ x)⁻¹ := by
  have hd1 : HasDerivAt φ₀ (deriv φ₀ x) x := (hφ₀.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (deriv φ₀) (deriv (deriv φ₀) x) x :=
    ((hφ₀.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hev_inv : deriv (fun t ↦ (φ₀ t)⁻¹) =ᶠ[𝓝 x] fun t ↦ -(deriv φ₀ t / φ₀ t ^ 2) := by
    filter_upwards [(hφ₀.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num),
      hφ₀.continuousAt.eventually_ne h0] with t hdt hnt
    have hd_t : HasDerivAt (fun s ↦ (φ₀ s)⁻¹) (-(deriv φ₀ t / φ₀ t ^ 2)) t := by
      convert hdt.hasDerivAt.inv hnt using 1
      ring
    exact hd_t.deriv
  have hinv_dd : deriv (deriv (fun t ↦ (φ₀ t)⁻¹)) x =
      -(deriv (deriv φ₀) x * φ₀ x ^ 2 - deriv φ₀ x * (2 * φ₀ x * deriv φ₀ x)) /
        (φ₀ x ^ 2) ^ 2 := by
    have hpow2 : HasDerivAt (fun t ↦ φ₀ t ^ 2) (2 * φ₀ x * deriv φ₀ x) x := by
      simpa [pow_two, mul_comm, mul_assoc] using hd1.fun_pow 2
    have hq : HasDerivAt (fun t ↦ deriv φ₀ t / φ₀ t ^ 2)
        ((deriv (deriv φ₀) x * φ₀ x ^ 2 - deriv φ₀ x * (2 * φ₀ x * deriv φ₀ x)) /
          (φ₀ x ^ 2) ^ 2) x :=
      hd2.fun_div hpow2 (pow_ne_zero 2 h0)
    have hneg : HasDerivAt (fun t ↦ -(deriv φ₀ t / φ₀ t ^ 2))
        (-((deriv (deriv φ₀) x * φ₀ x ^ 2 - deriv φ₀ x * (2 * φ₀ x * deriv φ₀ x)) /
          (φ₀ x ^ 2) ^ 2)) x :=
      hq.neg
    rw [hev_inv.deriv_eq, hneg.deriv]
    ring
  have hd0 : deriv (deriv φ₀) x = (U x - E₀) * φ₀ x := by
    have := heig₀.eq_of_nhds
    rw [ODE.schrodingerOp_def] at this
    linarith
  rw [ODE.schrodingerOp_def, ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs hφ₀ h0,
    hinv_dd, hd0]
  field_simp [h0]
  ring

/-- Analytic Wronskian reduction (Eqs. (2.5), (4.4), (6.31)):
`W(ψ_{-1}(·; N, M) * (F_j ∘ cos 2·))(x) =
  (-2)^(m(m-1)/2) * ψ_{-1}(x; N, M)^m * sin(2x)^(m(m-1)/2) * W(F)(cos 2x)`. -/
theorem analyticWronskian_tdptNegOne_mul_comp_cos2 {m : ℕ} (N M : ℕ)
    (F : Fin m → ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2))
    (hF : ∀ j, ContDiffAt ℝ m (F j) (Real.cos (2 * x))) :
    ODE.analyticWronskian (fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t))) x =
      (-2 : ℝ) ^ (m * (m - 1) / 2) * tdptNegOne N M x ^ m *
        Real.sin (2 * x) ^ (m * (m - 1) / 2) * ODE.analyticWronskian F (Real.cos (2 * x)) := by
  have hη : ContDiffAt ℝ m (fun t : ℝ ↦ Real.cos (2 * t)) x :=
    (contDiffAt_cos2 x).of_le le_top
  have hmul := ODE.analyticWronskian_mul_left
    (g := tdptNegOne N M) (f := fun j t ↦ F j (Real.cos (2 * t)))
    ((contDiffAt_tdptNegOne N M hx).of_le le_top)
    (fun j ↦ ((hF j).comp x ((contDiffAt_cos2 x).of_le le_top)))
  have hcomp := ODE.analyticWronskian_comp hη hF
  rw [hmul, hcomp, deriv_cos2, mul_pow]
  ring

private lemma deriv_deriv_log_abs_comp_cos2 {W : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioo 0 (π / 2)) (hW : ContDiffOn ℝ 2 W (Ioo (-1) 1))
    (hWz : W (Real.cos (2 * x)) ≠ 0) :
    deriv (deriv (fun t ↦ Real.log |W (Real.cos (2 * t))|)) x =
      4 * (1 - Real.cos (2 * x) ^ 2) *
          deriv (deriv (fun z ↦ Real.log |W z|)) (Real.cos (2 * x)) -
        4 * Real.cos (2 * x) *
          deriv (fun z ↦ Real.log |W z|) (Real.cos (2 * x)) := by
  set z := Real.cos (2 * x)
  have hz_ioo : z ∈ Ioo (-1 : ℝ) 1 := cos_two_mul_mem_Ioo hx
  have hW_at : ContDiffAt ℝ 2 W z := hW.contDiffAt (isOpen_Ioo.mem_nhds hz_ioo)
  have h1 : deriv W z / W z = deriv (fun s ↦ Real.log |W s|) z := by
    have hd : HasDerivAt (fun s ↦ Real.log (W s ^ 2) / 2)
        ((2 * W z * deriv W z / W z ^ 2) / 2) z := by
      have hsq : HasDerivAt (fun s ↦ W s ^ 2) (2 * W z * deriv W z) z := by
        simpa [pow_two, mul_comm, mul_assoc] using
          ((hW_at.differentiableAt (by norm_num)).hasDerivAt.fun_pow 2)
      exact (hsq.log (pow_ne_zero 2 hWz)).div_const 2
    have hev : (fun s ↦ Real.log |W s|) = fun s ↦ Real.log (W s ^ 2) / 2 := by
      ext s
      rw [← sq_abs, Real.log_pow]
      push_cast
      ring
    rw [hev, hd.deriv]
    field_simp [hWz]
  have hcomp_cd : ContDiffAt ℝ 2 (W ∘ fun t : ℝ ↦ Real.cos (2 * t)) x :=
    hW_at.comp x ((contDiffAt_cos2 x).of_le le_top)
  have hlog_comp := ODE.deriv_deriv_log_abs hcomp_cd hWz
  have hcomp_fn : (W ∘ fun t : ℝ ↦ Real.cos (2 * t)) = fun t ↦ W (Real.cos (2 * t)) := rfl
  rw [hcomp_fn] at hlog_comp
  change deriv (deriv (fun t ↦ Real.log |W (Real.cos (2 * t))|)) x =
    (deriv (deriv (fun t ↦ W (Real.cos (2 * t)))) x * W (Real.cos (2 * x)) -
      deriv (fun t ↦ W (Real.cos (2 * t))) x ^ 2) / W (Real.cos (2 * x)) ^ 2 at hlog_comp
  have hd_comp : deriv (fun t ↦ W (Real.cos (2 * t))) x =
      deriv W z * (-2 * Real.sin (2 * x)) := by
    have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-2 * Real.sin (2 * x)) x := by
      simpa [deriv_cos2] using ((contDiffAt_cos2 x).differentiableAt (by norm_num)).hasDerivAt
    exact ((hW_at.differentiableAt (by norm_num)).hasDerivAt.comp x hcos_d).deriv
  have hd2_comp : deriv (deriv (fun t ↦ W (Real.cos (2 * t)))) x =
      (-2 * Real.sin (2 * x)) ^ 2 * deriv (deriv W) z +
        (-4 * Real.cos (2 * x)) * deriv W z := by
    have hev : deriv (fun t ↦ W (Real.cos (2 * t))) =ᶠ[𝓝 x]
        fun t ↦ (-2 * Real.sin (2 * t)) * deriv W (Real.cos (2 * t)) := by
      refine eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ ?_
      have ht' : ContDiffAt ℝ 2 W (Real.cos (2 * t)) :=
        hW.contDiffAt (isOpen_Ioo.mem_nhds (cos_two_mul_mem_Ioo ht))
      have hcos_dt : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t := by
        simpa [deriv_cos2] using ((contDiffAt_cos2 t).differentiableAt (by norm_num)).hasDerivAt
      have hd_t : HasDerivAt (fun s ↦ W (Real.cos (2 * s)))
          (deriv W (Real.cos (2 * t)) * (-2 * Real.sin (2 * t))) t :=
        (ht'.differentiableAt (by norm_num)).hasDerivAt.comp t hcos_dt
      rw [hd_t.deriv, mul_comm]
    have hsin_d : HasDerivAt (fun t ↦ -2 * Real.sin (2 * t))
        (-4 * Real.cos (2 * x)) x := by
      refine (((Real.hasDerivAt_sin (2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul 2)).const_mul (-2)).congr_deriv ?_
      ring
    have hW'_d : HasDerivAt (fun t ↦ deriv W (Real.cos (2 * t)))
        (deriv (deriv W) z * (-2 * Real.sin (2 * x))) x := by
      have hdW : DifferentiableAt ℝ (deriv W) z :=
        ((hW_at.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
      have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-2 * Real.sin (2 * x)) x := by
        simpa [deriv_cos2] using ((contDiffAt_cos2 x).differentiableAt (by norm_num)).hasDerivAt
      exact hdW.hasDerivAt.comp x hcos_d
    rw [hev.deriv_eq, (hsin_d.fun_mul hW'_d).deriv]
    ring
  have hlog_W := ODE.deriv_deriv_log_abs hW_at hWz
  have hsin2 : (-2 * Real.sin (2 * x)) ^ 2 = 4 * (1 - z ^ 2) := by
    have := Real.sin_sq_add_cos_sq (2 * x)
    linarith
  have hsin_sq : Real.sin (2 * x) ^ 2 = 1 - z ^ 2 := by
    have := Real.sin_sq_add_cos_sq (2 * x)
    linarith
  rw [hlog_comp, hd_comp, hd2_comp, hsin2, ← h1, hlog_W]
  dsimp only [z]
  field_simp [hWz]
  rw [show Real.sin (2 * x) ^ 2 = 1 - Real.cos (2 * x) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (2 * x)]]
  ring

/-- Master `m`-step Crum potential identity (Eqs. (4.2), (5.23), (6.30)):
`crumPotential (tdptPotential N M) (fun j t ↦ tdptNegOne N M t * F j (cos 2t)) x =
  tdptPotential (N - m) (M - m) x + tdptStepEnergy N M m -
  8(1 - z²) (log |W(F)|)''(z) + 8 z (log |W(F)|)'(z)`. -/
theorem crumPotential_tdptNegOne_mul {m : ℕ} (N M : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (hmM : m ≤ M)
    (F : Fin m → ℝ → ℝ) (hF : ∀ j, ContDiffOn ℝ (m + 1 : ℕ) (F j) (Ioo (-1) 1))
    {x : ℝ} (hx : x ∈ Ioo 0 (π / 2))
    (hW : ODE.analyticWronskian F (Real.cos (2 * x)) ≠ 0) :
    ODE.crumPotential (tdptPotential N M)
        (fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t))) x =
      tdptPotential ((N - m : ℕ) : ℝ) ((M - m : ℕ) : ℝ) x + tdptStepEnergy N M m -
        8 * (1 - Real.cos (2 * x) ^ 2) *
          deriv (deriv (fun z ↦ Real.log |ODE.analyticWronskian F z|)) (Real.cos (2 * x)) +
        8 * Real.cos (2 * x) *
          deriv (fun z ↦ Real.log |ODE.analyticWronskian F z|) (Real.cos (2 * x)) := by
  set z := Real.cos (2 * x)
  set W := ODE.analyticWronskian F
  set k : ℕ := m * (m - 1) / 2
  set G : ℝ → ℝ := fun t ↦
    (-2 : ℝ) ^ k * tdptNegOne N M t ^ m * Real.sin (2 * t) ^ k
  have hW_on : ContDiffOn ℝ 2 W (Ioo (-1) 1) := fun y hy ↦
    (ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦
      ((hF j).contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le
        (by exact_mod_cast (by omega : 2 + (m - 1) ≤ m + 1))).contDiffWithinAt
  have hW_cd : ContDiffAt ℝ 2 W z := hW_on.contDiffAt (isOpen_Ioo.mem_nhds (cos_two_mul_mem_Ioo hx))
  have hW_comp_cd : ContDiffAt ℝ 2 (W ∘ fun t : ℝ ↦ Real.cos (2 * t)) x :=
    hW_cd.comp x ((contDiffAt_cos2 x).of_le le_top)
  have hG_cd : ContDiffAt ℝ 2 G x :=
    ((contDiffAt_const.mul ((contDiffAt_tdptNegOne N M hx).of_le le_top |>.pow m)).mul
      ((Real.contDiff_sin.contDiffAt.comp x
        (contDiffAt_const.mul contDiffAt_id)).pow k |>.of_le le_top))
  have hG_ne : G x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num))
      (pow_ne_zero m (tdptNegOne_ne_zero N M hx)))
      (pow_ne_zero k (sin_two_mul_pos_of_mem_Ioo hx).ne')
  have hev_W :
      ODE.analyticWronskian (fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t))) =ᶠ[𝓝 x]
        fun t ↦ G t * W (Real.cos (2 * t)) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      analyticWronskian_tdptNegOne_mul_comp_cos2 N M F ht fun j ↦
        ((hF j).contDiffAt (isOpen_Ioo.mem_nhds (cos_two_mul_mem_Ioo ht))).of_le
          (by exact_mod_cast (by omega : m ≤ m + 1))
  set α_m : ℝ := (m : ℝ) ^ 2 / 2 - (m : ℝ) * (N : ℝ) - 1 / 2
  set β_m : ℝ := (m : ℝ) ^ 2 / 2 - (m : ℝ) * (M : ℝ) - 1 / 2
  have hk_cast : (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have hdvd : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
    rw [show k = m * (m - 1) / 2 from rfl, Nat.cast_div hdvd two_ne_zero]
    cases m with
    | zero => omega
    | succ r =>
      rw [Nat.add_sub_cancel]
      push_cast
      ring
  have hev_G : (fun t ↦ Real.log |G t|) =ᶠ[𝓝 x]
      fun t ↦ (k : ℝ) * Real.log 2 + Real.log |tdptGround α_m β_m t| := by
    refine eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ ?_
    have h1 := one_sub_cos_two_mul_pos ht
    have h2 := one_add_cos_two_mul_pos ht
    have hs2 := sin_two_mul_pos_of_mem_Ioo ht
    have hsin_eq : Real.sin (2 * t) ^ k =
        (1 - Real.cos (2 * t)) ^ ((k : ℝ) / 2) * (1 + Real.cos (2 * t)) ^ ((k : ℝ) / 2) := by
      have h12 : Real.sin (2 * t) =
          (1 - Real.cos (2 * t)) ^ (1 / 2 : ℝ) * (1 + Real.cos (2 * t)) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow h1.le h2.le,
          show (1 - Real.cos (2 * t)) * (1 + Real.cos (2 * t)) = Real.sin (2 * t) ^ 2 by
            have := Real.sin_sq_add_cos_sq (2 * t)
            linarith,
          ← Real.rpow_natCast (Real.sin (2 * t)) 2, ← Real.rpow_mul hs2.le]
        norm_num
      rw [h12, mul_pow, ← Real.rpow_natCast _ k, ← Real.rpow_natCast _ k,
        ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
      congr 1 <;> congr 1 <;> ring
    have hneg_eq : tdptNegOne N M t ^ m =
        (1 - Real.cos (2 * t)) ^ ((m : ℝ) * (-(N : ℝ) + 1 / 2) / 2) *
          (1 + Real.cos (2 * t)) ^ ((m : ℝ) * (-(M : ℝ) + 1 / 2) / 2) := by
      rw [tdptNegOne_def, tdptGround_def, mul_pow, ← Real.rpow_natCast _ m,
        ← Real.rpow_natCast _ m, ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
      congr 1 <;> congr 1 <;> ring
    have hG_abs : |G t| = (2 : ℝ) ^ k * tdptGround α_m β_m t := by
      rw [show G t = (-2 : ℝ) ^ k * tdptNegOne N M t ^ m * Real.sin (2 * t) ^ k from rfl,
        abs_mul, abs_mul, abs_pow, show |(-2 : ℝ)| = 2 by norm_num,
        abs_of_pos (pow_pos (tdptNegOne_pos N M ht) m),
        abs_of_pos (pow_pos hs2 k), hneg_eq, hsin_eq, tdptGround_def]
      have hα : (m : ℝ) * (-(N : ℝ) + 1 / 2) / 2 + (k : ℝ) / 2 = (α_m + 1 / 2) / 2 := by
        rw [hk_cast]
        dsimp only [α_m]
        ring
      have hβ : (m : ℝ) * (-(M : ℝ) + 1 / 2) / 2 + (k : ℝ) / 2 = (β_m + 1 / 2) / 2 := by
        rw [hk_cast]
        dsimp only [β_m]
        ring
      calc
        (2 : ℝ) ^ k *
            ((1 - Real.cos (2 * t)) ^ ((m : ℝ) * (-(N : ℝ) + 1 / 2) / 2) *
              (1 + Real.cos (2 * t)) ^ ((m : ℝ) * (-(M : ℝ) + 1 / 2) / 2)) *
            ((1 - Real.cos (2 * t)) ^ ((k : ℝ) / 2) * (1 + Real.cos (2 * t)) ^ ((k : ℝ) / 2))
          = (2 : ℝ) ^ k *
              (((1 - Real.cos (2 * t)) ^ ((m : ℝ) * (-(N : ℝ) + 1 / 2) / 2) *
                (1 - Real.cos (2 * t)) ^ ((k : ℝ) / 2)) *
               ((1 + Real.cos (2 * t)) ^ ((m : ℝ) * (-(M : ℝ) + 1 / 2) / 2) *
                (1 + Real.cos (2 * t)) ^ ((k : ℝ) / 2))) := by ring
        _ = (2 : ℝ) ^ k *
              ((1 - Real.cos (2 * t)) ^ ((α_m + 1 / 2) / 2) *
                (1 + Real.cos (2 * t)) ^ ((β_m + 1 / 2) / 2)) := by
            rw [← Real.rpow_add h1, ← Real.rpow_add h2, hα, hβ]
    change Real.log |G t| = (k : ℝ) * Real.log 2 + Real.log |tdptGround α_m β_m t|
    rw [hG_abs, Real.log_mul (pow_ne_zero k two_ne_zero) (tdptGround_ne_zero α_m β_m ht),
      Real.log_pow, abs_of_pos (tdptGround_pos α_m β_m ht)]
  have hG_dd : deriv (deriv (fun t ↦ Real.log |G t|)) x =
      -(α_m + 1 / 2) / Real.sin x ^ 2 - (β_m + 1 / 2) / Real.cos x ^ 2 := by
    have hev1 : deriv (fun t ↦ Real.log |G t|) =ᶠ[𝓝 x]
        deriv (fun t ↦ Real.log |tdptGround α_m β_m t|) :=
      hev_G.deriv.mono fun t ht ↦ by
        change deriv (fun s ↦ Real.log |G s|) t =
          deriv (fun s ↦ (k : ℝ) * Real.log 2 + Real.log |tdptGround α_m β_m s|) t at ht
        rw [ht, deriv_const_add]
    rw [hev1.deriv_eq, deriv_deriv_log_abs_tdptGround α_m β_m hx]
  have hmul := ODE.deriv_deriv_log_abs_mul hG_cd hW_comp_cd hG_ne hW
  have hcomp_fn : (W ∘ fun t : ℝ ↦ Real.cos (2 * t)) = fun t ↦ W (Real.cos (2 * t)) := rfl
  rw [hcomp_fn] at hmul
  have hev_log :
      (fun t ↦ Real.log
        |ODE.analyticWronskian (fun j s ↦ tdptNegOne N M s * F j (Real.cos (2 * s))) t|) =ᶠ[𝓝 x]
        fun t ↦ Real.log |G t * W (Real.cos (2 * t))| :=
    hev_W.mono fun t ht ↦ by
      dsimp only at ht ⊢
      rw [ht]
  rw [ODE.crumPotential_def, hev_log.deriv.deriv_eq, hmul, hG_dd,
    deriv_deriv_log_abs_comp_cos2 hx hW_on hW, tdptPotential_def, tdptPotential_def,
    tdptStepEnergy_def, Nat.cast_sub hmN, Nat.cast_sub hmM]
  dsimp only [α_m, β_m]
  ring

end Papers.arxiv_2410_05003
