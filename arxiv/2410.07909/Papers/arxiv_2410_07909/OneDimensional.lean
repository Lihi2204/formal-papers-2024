module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Over, Sergio Bengoechea, Peter
   Brearley, Sylvain Laizet, Thomas Rung, "Quantum Algorithm for the Advection-Diffusion
   Equation by Direct Block Encoding of the Time-Marching Operator", arXiv:2410.07909,
   https://arxiv.org/abs/2410.07909, DOI: https://doi.org/10.1103/d8hb-fv93. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_07909.HamiltonianAdvection

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# One-Dimensional Periodic Advection-Diffusion Algorithm and Continuous Probability Limit

This module formalizes Sections II, II.A, and II.C (Eqs. (6)–(11), (15)–(18)) of
`arXiv:2410.07909` (Over, Bengoechea, Brearley, Laizet, Rung):

1. Forward Euler / second-order central finite-difference discretization of the 1D periodic
   advection-diffusion equation (Eqs. (6)–(8)).
2. Exact matrix decomposition `A / (1 - 2 r_h) = Ahat + (2 r_h / (1 - 2 r_h)) S` into an
   advection-like operator `Ahat` and the unitary periodic shift `S` (Eqs. (9)–(11)).
3. The explicit 2-ancilla LCU circuit using the `2 × 2` state-preparation unitary `V` (Eq. (15)),
   proving exact cancellation of the `1 - 2 r_h` scaling factor (`κ₀ + κ₁ = (1 - 2 r_h)⁻¹`,
   Eq. (16)), explicit operator-norm error bound and `O((r_a + r_h)²)` asymptotics at `θ = π / 2`.
4. Exact discrete Fourier–von Neumann stability criterion (`0 ≤ r_h ≤ 1/2`, `r_a² ≤ 2 r_h`).
5. Continuous limit `Δx → 0` of the cumulative success probability
   `‖φ(T)‖² / ‖φ(0)‖² → (∫ |φ(x,T)|² dx) / (∫ |φ(x,0)|² dx)` (Eq. (18)).

## Main definitions

* `Papers.arxiv_2410_07909.shiftOp`: periodic shift operator `S` on `ZMod N` (Eq. (11)).
* `Papers.arxiv_2410_07909.advectionDiffusionOp1D`: 1D periodic time-marching operator `A`
  (Eq. (8)).
* `Papers.arxiv_2410_07909.advectionLikeOp1D`: 1D advection-like operator `Ahat` (Eq. (10)).
* `Papers.arxiv_2410_07909.lcuKappa1D`, `Papers.arxiv_2410_07909.lcuPrepare1D`,
  `Papers.arxiv_2410_07909.lcuCircuit1D`: 1D LCU weights, `2 × 2` unitary `V` (Eq. (15)), and
  full 2-ancilla unitary circuit (Eq. (16)).

## Main results

* `Papers.arxiv_2410_07909.finiteDifference1D_iff_timeMarching`: equivalence of Eq. (6) and
  Eq. (7).
* `Papers.arxiv_2410_07909.advectionDiffusionOp1D_decomp`: exact decomposition Eq. (9).
* `Papers.arxiv_2410_07909.lcuIdeal1D_eq` and
  `Papers.arxiv_2410_07909.lcuCircuit1D_isBlockEncoding`: exact cancellation of `1 - 2 r_h` and
  direct (`α = 1`) unitary block encoding (Eq. (16)).
* `Papers.arxiv_2410_07909.lcuCircuit1D_error_bound_pi_div_two` and
  `Papers.arxiv_2410_07909.lcuCircuit1D_error_isBigO`: explicit and asymptotic
  `O((r_a + r_h)²)` error bounds at `θ = π / 2`.
* `Papers.arxiv_2410_07909.norm_advectionDiffusionOp1D_le_one`: 1D Fourier–von Neumann
  contraction theorem.
* `Papers.arxiv_2410_07909.tendsto_continuous_success_prob`: exact Riemann-sum convergence
  limit Eq. (18).
-/

public section

namespace Papers.arxiv_2410_07909

open Matrix Cslib.Quantum Filter Topology Asymptotics
open scoped Matrix Kronecker

section ShiftAndOperators1D

/-- Periodic shift operator `S = |N-1⟩⟨0| + ∑_{j=1}^{N-1} |j-1⟩⟨j|` on `ZMod N` (Eq. (11) of
`arXiv:2410.07909`), shifting amplitudes to the preceding basis state: `(S φ)_m = φ_{m+1}`. -/
def shiftOp (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j => if i + 1 = j then 1 else 0

@[simp]
theorem shiftOp_apply (N : ℕ) (i j : ZMod N) :
    shiftOp N i j = if i + 1 = j then 1 else 0 := by
  rfl

/-- Action of `shiftOp N` on a vector: `(S *ᵥ φ) m = φ (m + 1)`. -/
theorem shiftOp_mulVec (N : ℕ) [NeZero N] (φ : ZMod N → ℂ) (m : ZMod N) :
    (shiftOp N *ᵥ φ) m = φ (m + 1) := by
  simp only [Matrix.mulVec, dotProduct, shiftOp_apply]
  rw [Finset.sum_eq_single (m + 1)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ (m + 1)) h

/-- Action of `(shiftOp N)ᴴ` on a vector: `(Sᴴ *ᵥ φ) m = φ (m - 1)`. -/
theorem shiftOp_conjTranspose_mulVec (N : ℕ) [NeZero N] (φ : ZMod N → ℂ) (m : ZMod N) :
    ((shiftOp N)ᴴ *ᵥ φ) m = φ (m - 1) := by
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, shiftOp_apply]
  rw [Finset.sum_eq_single (m - 1)]
  · simp
  · intro j _ hj
    have hne : ¬ j + 1 = m := fun h => hj (eq_sub_of_add_eq h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (m - 1)) h

/-- Exact Eq. (11) outer-product expansion `S = |N-1⟩⟨0| + ∑_{j ≠ 0} |j-1⟩⟨j|`. -/
theorem shiftOp_eq_sum_single (N : ℕ) [NeZero N] :
    shiftOp N =
      Matrix.single (-1 : ZMod N) 0 1 +
        ∑ j ∈ Finset.univ.erase (0 : ZMod N), Matrix.single (j - 1) j 1 := by
  ext i j
  simp only [shiftOp_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.single, Matrix.of_apply]
  by_cases hj : j = 0
  · subst hj
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod N),
        (if x - 1 = i ∧ x = 0 then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_erase.mp hx).1]
    rw [hrest, add_zero]
    have hiff : i + 1 = 0 ↔ (-1 : ZMod N) = i := by
      constructor
      · intro h; linear_combination -h
      · intro h; rw [← h]; ring
    simp [hiff]
  · have hfirst : (if (-1 : ZMod N) = i ∧ (0 : ZMod N) = j then (1 : ℂ) else 0) = 0 := by
      simp [Ne.symm hj]
    rw [hfirst, zero_add, Finset.sum_eq_single j]
    · have hiff : i + 1 = j ↔ j - 1 = i := by
        constructor
        · intro h; linear_combination -h
        · intro h; linear_combination -h
      simp [hiff]
    · intro x _ hxj; simp [hxj]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h

/-- `shiftOp N` is a permutation matrix and hence unitary (Section II.A, `main.tex:199`). -/
theorem shiftOp_mem_unitaryGroup (N : ℕ) [NeZero N] :
    shiftOp N ∈ Matrix.unitaryGroup (ZMod N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply, shiftOp_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · have h1 : i - 1 + 1 = i := sub_add_cancel i 1
    simp [h1]
  · intro k _ hk
    have hne : ¬ k + 1 = i := fun h => hk (by linear_combination h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (i - 1)) h

/-- The operator norm of `shiftOp N` is at most `1`. -/
theorem norm_toEuclideanCLM_shiftOp_le (N : ℕ) [NeZero N] :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (shiftOp N)‖ ≤ 1 := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x
  rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp (shiftOp_mem_unitaryGroup N),
    one_mul]

/-- The operator norm of `(shiftOp N)ᴴ` is at most `1`. -/
theorem norm_toEuclideanCLM_shiftOp_conjTranspose_le (N : ℕ) [NeZero N] :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (shiftOp N)ᴴ‖ ≤ 1 := by
  have hU : (shiftOp N)ᴴ ∈ Matrix.unitaryGroup (ZMod N) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (shiftOp_mem_unitaryGroup N)
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x
  rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU, one_mul]

/-- Equivalence of the 1D forward-Euler central finite-difference equation Eq. (6) and the
explicit time-marching recurrence Eq. (7) of `arXiv:2410.07909` (`main.tex:154–161`). -/
theorem finiteDifference1D_iff_timeMarching {N : ℕ}
    {dt dx v D : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (φ φ_next : ZMod N → ℝ) (m : ZMod N) :
    let r_a := v * dt / dx
    let r_h := D * dt / dx ^ 2
    ((φ_next m - φ m) / dt + v * (φ (m + 1) - φ (m - 1)) / (2 * dx) =
        D * (φ (m + 1) - 2 * φ m + φ (m - 1)) / dx ^ 2) ↔
      φ_next m =
        φ (m - 1) * (r_h + r_a / 2) + φ m * (1 - 2 * r_h) + φ (m + 1) * (r_h - r_a / 2) := by
  intro r_a r_h
  dsimp only [r_a, r_h]
  constructor
  · intro h
    have hmul := congrArg (· * dt) h
    field_simp [hdt, hdx] at hmul ⊢
    linarith
  · intro h
    field_simp [hdt, hdx] at h ⊢
    linarith

/-- One-dimensional periodic advection-diffusion time-marching operator `A` (Eq. (8) of
`arXiv:2410.07909`). -/
noncomputable def advectionDiffusionOp1D (N : ℕ) (r_a r_h : ℝ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  ((1 - 2 * r_h : ℝ) : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ) +
    ((r_h + r_a / 2 : ℝ) : ℂ) • (shiftOp N)ᴴ +
    ((r_h - r_a / 2 : ℝ) : ℂ) • shiftOp N

/-- Action of `advectionDiffusionOp1D` matches Eq. (7) (`eq:time_marching_eq`). -/
theorem advectionDiffusionOp1D_mulVec (N : ℕ) [NeZero N] (r_a r_h : ℝ)
    (φ : ZMod N → ℂ) (m : ZMod N) :
    (advectionDiffusionOp1D N r_a r_h *ᵥ φ) m =
      φ (m - 1) * ((r_h + r_a / 2 : ℝ) : ℂ) +
        φ m * ((1 - 2 * r_h : ℝ) : ℂ) +
        φ (m + 1) * ((r_h - r_a / 2 : ℝ) : ℂ) := by
  simp only [advectionDiffusionOp1D, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftOp_mulVec, shiftOp_conjTranspose_mulVec]
  ring

/-- Explicit entry formula of `advectionDiffusionOp1D` for `N ≥ 3`, matching the tridiagonal plus
periodic-corner matrix display Eq. (8) (`main.tex:163–171`). -/
theorem advectionDiffusionOp1D_entries_of_three_le {N : ℕ} (hN : 3 ≤ N)
    (r_a r_h : ℝ) (i j : ZMod N) :
    advectionDiffusionOp1D N r_a r_h i j =
      if i = j then ((1 - 2 * r_h : ℝ) : ℂ)
      else if i + 1 = j then ((r_h - r_a / 2 : ℝ) : ℂ)
      else if j + 1 = i then ((r_h + r_a / 2 : ℝ) : ℂ)
      else 0 := by
  have : NeZero N := ⟨by omega⟩
  have h1ne0 : (1 : ZMod N) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod] at hval
    have : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  have h2ne0 : (2 : ZMod N) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero] at hval
    have h2 : (2 : ZMod N).val = 2 % N := ZMod.val_natCast (n := N) 2
    rw [h2, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  simp only [advectionDiffusionOp1D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    conjTranspose_apply, shiftOp_apply, smul_eq_mul]
  by_cases h0 : i = j
  · subst h0
    have hne1 : ¬ i + 1 = i := fun h => h1ne0 (by linear_combination h)
    simp [hne1]
  · by_cases h1 : i + 1 = j
    · have hne2 : ¬ j + 1 = i := by
        intro h2
        apply h2ne0
        linear_combination h1 + h2
      simp [h0, h1, hne2]
    · by_cases h2 : j + 1 = i
      · simp [h0, h1, h2]
      · simp [h0, h1, h2]

/-- One-dimensional advection-like operator `Ahat` (Eq. (10) of `arXiv:2410.07909`):
`Ahat = I + ((r_h + r_a / 2) / (1 - 2 r_h)) (Sᴴ - S)`. -/
noncomputable def advectionLikeOp1D (N : ℕ) (r_a r_h : ℝ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  1 + (((r_h + r_a / 2) / (1 - 2 * r_h) : ℝ) : ℂ) • ((shiftOp N)ᴴ - shiftOp N)

/-- **1D Matrix Decomposition** (Eq. (9) of `arXiv:2410.07909`, `main.tex:180`):
for `1 - 2 r_h ≠ 0`, `A / (1 - 2 r_h) = Ahat + (2 r_h / (1 - 2 r_h)) S`. -/
theorem advectionDiffusionOp1D_decomp (N : ℕ) (r_a r_h : ℝ) (h : 1 - 2 * r_h ≠ 0) :
    (((1 - 2 * r_h)⁻¹ : ℝ) : ℂ) • advectionDiffusionOp1D N r_a r_h =
      advectionLikeOp1D N r_a r_h + ((2 * r_h / (1 - 2 * r_h) : ℝ) : ℂ) • shiftOp N := by
  ext i j
  simp only [advectionDiffusionOp1D, advectionLikeOp1D, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hc : (1 - 2 * (r_h : ℂ)) ≠ 0 := by exact_mod_cast h
  push_cast
  field_simp [hc]
  ring

/-- The off-diagonal part `K = Ahat - I` is skew-Hermitian (`Kᴴ = -K`). -/
theorem advectionLikeOp1D_sub_one_skew (N : ℕ) (r_a r_h : ℝ) :
    (advectionLikeOp1D N r_a r_h - 1)ᴴ = -(advectionLikeOp1D N r_a r_h - 1) := by
  have hsub : advectionLikeOp1D N r_a r_h - 1 =
      (((r_h + r_a / 2) / (1 - 2 * r_h) : ℝ) : ℂ) • ((shiftOp N)ᴴ - shiftOp N) := by
    simp [advectionLikeOp1D]
  rw [hsub, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_ofReal, ← neg_sub (shiftOp N)ᴴ, smul_neg]

/-- Operator-norm bound on `K = Ahat - I`: bounded by the equivalent advection stability parameter
`|(2 r_h + r_a) / (1 - 2 r_h)|` (`main.tex:231`). -/
theorem norm_advectionLikeOp1D_sub_one_le (N : ℕ) [NeZero N] (r_a r_h : ℝ) :
    ‖Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (advectionLikeOp1D N r_a r_h - 1)‖ ≤
      |(2 * r_h + r_a) / (1 - 2 * r_h)| := by
  have hsub : advectionLikeOp1D N r_a r_h - 1 =
      (((r_h + r_a / 2) / (1 - 2 * r_h) : ℝ) : ℂ) • ((shiftOp N)ᴴ - shiftOp N) := by
    simp [advectionLikeOp1D]
  rw [hsub, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, map_sub]
  have hdiff : ‖Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (shiftOp N)ᴴ -
      Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (shiftOp N)‖ ≤ 2 := by
    calc
      ‖Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (shiftOp N)ᴴ -
          Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (shiftOp N)‖
          ≤ ‖Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (shiftOp N)ᴴ‖ +
            ‖Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (shiftOp N)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_toEuclideanCLM_shiftOp_conjTranspose_le N)
            (norm_toEuclideanCLM_shiftOp_le N)
      _ = 2 := by norm_num
  calc
    |(r_h + r_a / 2) / (1 - 2 * r_h)| *
        ‖Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (shiftOp N)ᴴ -
          Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (shiftOp N)‖
        ≤ |(r_h + r_a / 2) / (1 - 2 * r_h)| * 2 :=
          mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = |((r_h + r_a / 2) / (1 - 2 * r_h)) * 2| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = |(2 * r_h + r_a) / (1 - 2 * r_h)| := by
          congr 1
          ring

end ShiftAndOperators1D

section LCU1D

/-- The 1D LCU coefficients `κ₀ = 1` and `κ₁ = 2 r_h / (1 - 2 r_h)` (Section II.C,
`main.tex:252`). -/
noncomputable def lcuKappa1D (r_h : ℝ) : Bool → ℝ
  | false => 1
  | true => 2 * r_h / (1 - 2 * r_h)

/-- Exact normalization sum `κ₀ + κ₁ = 1 / (1 - 2 r_h)` (Section II.C, `main.tex:260`), which
cancels the `1 - 2 r_h` factor of Eq. (9) completely. -/
theorem sum_lcuKappa1D {r_h : ℝ} (h : 1 - 2 * r_h ≠ 0) :
    ∑ b : Bool, lcuKappa1D r_h b = (1 - 2 * r_h)⁻¹ := by
  rw [Fintype.sum_bool]
  simp only [lcuKappa1D]
  field_simp [h]
  ring

/-- The explicit `2 × 2` LCU state-preparation unitary `V` (Eq. (15) of `arXiv:2410.07909`):
`[[√(κ₀/(κ₀+κ₁)), -√(κ₁/(κ₀+κ₁))], [√(κ₁/(κ₀+κ₁)), √(κ₀/(κ₀+κ₁))]]`. -/
noncomputable def lcuPrepare1D (r_h : ℝ) : Matrix Bool Bool ℂ :=
  let s_tot := lcuKappa1D r_h false + lcuKappa1D r_h true
  let c := Real.sqrt (lcuKappa1D r_h false / s_tot)
  let s := Real.sqrt (lcuKappa1D r_h true / s_tot)
  Matrix.of fun a b =>
    match a, b with
    | false, false => (c : ℂ)
    | false, true => -(s : ℂ)
    | true, false => (s : ℂ)
    | true, true => (c : ℂ)

/-- First column of `lcuPrepare1D r_h` encodes `√(κ_i / (κ₀ + κ₁))` (Eq. (15)). -/
theorem lcuPrepare1D_col_false (r_h : ℝ) (b : Bool) :
    lcuPrepare1D r_h b false =
      (Real.sqrt (lcuKappa1D r_h b / ∑ m : Bool, lcuKappa1D r_h m) : ℂ) := by
  cases b <;> simp [lcuPrepare1D, add_comm]

/-- `lcuPrepare1D r_h` is unitary whenever `0 ≤ r_h` and `2 r_h < 1` (Eq. (15)). -/
theorem lcuPrepare1D_mem_unitaryGroup {r_h : ℝ} (hr0 : 0 ≤ r_h) (hr1 : 2 * r_h < 1) :
    lcuPrepare1D r_h ∈ Matrix.unitaryGroup Bool ℂ := by
  have hden : 0 < 1 - 2 * r_h := by linarith
  have hκ0 : 0 ≤ lcuKappa1D r_h false := by simp [lcuKappa1D]
  have hκ1 : 0 ≤ lcuKappa1D r_h true := by
    simp only [lcuKappa1D]
    exact div_nonneg (by linarith) hden.le
  have hsum_pos : 0 < lcuKappa1D r_h false + lcuKappa1D r_h true := by
    simp only [lcuKappa1D]
    have : 0 ≤ 2 * r_h / (1 - 2 * r_h) := div_nonneg (by linarith) hden.le
    linarith
  set s_tot := lcuKappa1D r_h false + lcuKappa1D r_h true
  have hc2 : Real.sqrt (lcuKappa1D r_h false / s_tot) ^ 2 = lcuKappa1D r_h false / s_tot :=
    Real.sq_sqrt (div_nonneg hκ0 hsum_pos.le)
  have hs2 : Real.sqrt (lcuKappa1D r_h true / s_tot) ^ 2 = lcuKappa1D r_h true / s_tot :=
    Real.sq_sqrt (div_nonneg hκ1 hsum_pos.le)
  have hcs : Real.sqrt (lcuKappa1D r_h false / s_tot) ^ 2 +
      Real.sqrt (lcuKappa1D r_h true / s_tot) ^ 2 = 1 := by
    rw [hc2, hs2, ← add_div, div_self hsum_pos.ne']
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      lcuPrepare1D, Matrix.of_apply, Fintype.sum_bool, Matrix.one_apply, Complex.star_def,
      Complex.conj_ofReal, map_neg, neg_mul, mul_neg, neg_neg, reduceCtorEq, ite_true, ite_false]
  · have := congrArg (Complex.ofReal) hcs
    rw [add_comm]
    simpa [pow_two, s_tot] using this
  · ring
  · ring
  · have := congrArg (Complex.ofReal) hcs
    simpa [pow_two, s_tot] using this

/-- **Exact 1D LCU Cancellation** (Eq. (16) of `arXiv:2410.07909`):
`(κ₀ Ahat + κ₁ S) / (κ₀ + κ₁) = A` with unit subnormalization `α = 1`. -/
theorem lcuIdeal1D_eq (N : ℕ) (r_a r_h : ℝ) (h : 1 - 2 * r_h ≠ 0) :
    (((∑ b : Bool, lcuKappa1D r_h b)⁻¹ : ℝ) : ℂ) •
        ((lcuKappa1D r_h false : ℂ) • advectionLikeOp1D N r_a r_h +
          (lcuKappa1D r_h true : ℂ) • shiftOp N) =
      advectionDiffusionOp1D N r_a r_h := by
  rw [sum_lcuKappa1D h, inv_inv]
  have hdec := advectionDiffusionOp1D_decomp N r_a r_h h
  have hmul := congrArg (fun M => ((1 - 2 * r_h : ℝ) : ℂ) • M) hdec
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul] at hmul
  simpa [lcuKappa1D, one_smul] using hmul.symm

/-- The actual operator implemented in the `(|00⟩, |00⟩)` block of the 1D quantum circuit
(Eq. (16) with the Hamiltonian advection block from Eq. (14) at angle `θ`). -/
noncomputable def lcuApproxOp1D (N : ℕ) [NeZero N] (r_a r_h θ : ℝ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  let Ahat := advectionLikeOp1D N r_a r_h
  ((1 - 2 * r_h : ℝ) : ℂ) • (Ahat * sincSqrtMul (Ahatᴴ * Ahat) θ) +
    ((2 * r_h : ℝ) : ℂ) • shiftOp N

/-- Full 2-ancilla unitary LCU circuit for a single 1D time step (Fig. 1a & Eq. (16) of
`arXiv:2410.07909`). -/
noncomputable def lcuCircuit1D (N : ℕ) [NeZero N] (r_a r_h θ : ℝ) :
    Matrix ((Bool × Bool) × ZMod N) ((Bool × Bool) × ZMod N) ℂ :=
  let branches : Bool → Matrix (Bool × ZMod N) (Bool × ZMod N) ℂ
    | false => advectionBlockUnitary (advectionLikeOp1D N r_a r_h) θ
    | true => (1 : Matrix Bool Bool ℂ) ⊗ₖ shiftOp N
  Matrix.reindex (Equiv.prodAssoc Bool Bool (ZMod N)).symm
    (Equiv.prodAssoc Bool Bool (ZMod N)).symm
    (lcuUnitary (lcuPrepare1D r_h) branches)

/-- **1D Direct Block-Encoding Theorem** (Eq. (16) of `arXiv:2410.07909`): for `0 ≤ r_h < 1/2`,
`lcuCircuit1D N r_a r_h θ` is a genuine direct (`α = 1`) unitary block encoding of
`lcuApproxOp1D N r_a r_h θ` on the two-ancilla state `|00⟩`. -/
theorem lcuCircuit1D_isBlockEncoding (N : ℕ) [NeZero N] (r_a r_h θ : ℝ)
    (hr0 : 0 ≤ r_h) (hr1 : 2 * r_h < 1) :
    IsBlockEncoding (lcuCircuit1D N r_a r_h θ) (lcuApproxOp1D N r_a r_h θ) 1 (false, false) := by
  have hden : 1 - 2 * r_h ≠ 0 := by linarith
  have hκ_nonneg : ∀ b : Bool, 0 ≤ lcuKappa1D r_h b := by
    intro b
    cases b
    · simp [lcuKappa1D]
    · simp only [lcuKappa1D]; exact div_nonneg (by linarith) (by linarith)
  have hκ_pos : 0 < ∑ b : Bool, lcuKappa1D r_h b := by
    rw [sum_lcuKappa1D hden]
    exact inv_pos.mpr (by linarith)
  let branches : Bool → Matrix (Bool × ZMod N) (Bool × ZMod N) ℂ
    | false => advectionBlockUnitary (advectionLikeOp1D N r_a r_h) θ
    | true => (1 : Matrix Bool Bool ℂ) ⊗ₖ shiftOp N
  let blocks : Bool → Matrix (ZMod N) (ZMod N) ℂ
    | false => advectionLikeOp1D N r_a r_h *
        sincSqrtMul ((advectionLikeOp1D N r_a r_h)ᴴ * advectionLikeOp1D N r_a r_h) θ
    | true => shiftOp N
  have hU_unit : ∀ b, branches b ∈ Matrix.unitaryGroup (Bool × ZMod N) ℂ := by
    intro b
    cases b
    · exact advectionBlockUnitary_mem_unitaryGroup _ θ
    · exact kronecker_mem_unitaryGroup (Submonoid.one_mem _) (shiftOp_mem_unitaryGroup N)
  have hB : ∀ b i j, branches b (false, i) (false, j) = blocks b i j := by
    intro b i j
    cases b
    · exact advectionBlockUnitary_block_ff _ θ i j
    · simp [branches, blocks, Matrix.kroneckerMap_apply]
  have hnest := isBlockEncoding_lcuUnitary_nested
    (lcuPrepare1D_mem_unitaryGroup hr0 hr1) hU_unit hB hκ_nonneg hκ_pos
    (lcuPrepare1D_col_false r_h)
  refine ⟨hnest.unitary, one_pos, fun i j => ?_⟩
  dsimp only [lcuCircuit1D]
  rw [hnest.block_eq i j]
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_bool, lcuKappa1D, lcuApproxOp1D, blocks]
  push_cast
  have hc : (1 - 2 * (r_h : ℂ)) ≠ 0 := by exact_mod_cast hden
  field_simp [hc]
  ring

/-- **Explicit 1D Circuit Error Bound at `θ = π / 2`** (Sections II.B–II.C, `main.tex:231, 260`):
for `2 r_h < 1`, the operator-norm error between the implemented 1D LCU block and the exact
time-marching operator `A` is bounded explicitly by
`(1 - 2 r_h) * ((1 / 2) r_eq² + (π² / 32) r_eq⁴)` where `r_eq = |(2 r_h + r_a) / (1 - 2 r_h)|`. -/
theorem lcuCircuit1D_error_bound_pi_div_two (N : ℕ) [NeZero N] (r_a r_h : ℝ)
    (hr1 : 2 * r_h < 1) :
    let r_eq := |(2 * r_h + r_a) / (1 - 2 * r_h)|
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (lcuApproxOp1D N r_a r_h (Real.pi / 2) - advectionDiffusionOp1D N r_a r_h)‖ ≤
      (1 - 2 * r_h) * ((1 / 2 : ℝ) * r_eq ^ 2 + (Real.pi ^ 2 / 32) * r_eq ^ 4) := by
  intro r_eq
  have hden : 1 - 2 * r_h ≠ 0 := by linarith
  have hden_pos : 0 < 1 - 2 * r_h := by linarith
  let Ahat := advectionLikeOp1D N r_a r_h
  let K := Ahat - 1
  have hAhat : Ahat = 1 + K := by simp [K]
  have hK : Kᴴ = -K := advectionLikeOp1D_sub_one_skew N r_a r_h
  have hdiff : lcuApproxOp1D N r_a r_h (Real.pi / 2) - advectionDiffusionOp1D N r_a r_h =
      ((1 - 2 * r_h : ℝ) : ℂ) •
        (Ahat * sincSqrtMul (Ahatᴴ * Ahat) (Real.pi / 2) - Ahat) := by
    have hA : advectionDiffusionOp1D N r_a r_h =
        ((1 - 2 * r_h : ℝ) : ℂ) • Ahat + ((2 * r_h : ℝ) : ℂ) • shiftOp N := by
      have hdec := advectionDiffusionOp1D_decomp N r_a r_h hden
      have hmul := congrArg (fun M => ((1 - 2 * r_h : ℝ) : ℂ) • M) hdec
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hden, Complex.ofReal_one, one_smul,
        smul_add, smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hden] at hmul
      exact hmul
    rw [hA]
    simp only [lcuApproxOp1D, Ahat]
    rw [smul_sub]
    abel
  rw [hdiff, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
  have h1 := norm_advectionBlock_sub_le hK
  rw [← hAhat] at h1
  have hK_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ≤ r_eq :=
    norm_advectionLikeOp1D_sub_one_le N r_a r_h
  have h2 : (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 2 +
      (Real.pi ^ 2 / 32) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 4 ≤
      (1 / 2 : ℝ) * r_eq ^ 2 + (Real.pi ^ 2 / 32) * r_eq ^ 4 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hK_le 2
    have hq := pow_le_pow_left₀ (norm_nonneg _) hK_le 4
    nlinarith [sq_nonneg Real.pi]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hden_pos.le

/-- **Asymptotic `O((|r_a| + |r_h|)²)` Error Bound** (`main.tex:231, 260`): as `(r_a, r_h) → (0, 0)`
with `r_h ≥ 0`, the 1D LCU approximation error is `O((|r_a| + |r_h|)²)`. -/
theorem lcuCircuit1D_error_isBigO (N : ℕ) [NeZero N] :
    (fun p : ℝ × ℝ =>
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (lcuApproxOp1D N p.1 p.2 (Real.pi / 2) - advectionDiffusionOp1D N p.1 p.2)‖) =O[
      𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] ((0 : ℝ), (0 : ℝ))]
      (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 + 8 * Real.pi ^ 2, ?_⟩
  have hball : Metric.ball ((0 : ℝ), (0 : ℝ)) (1 / 4) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    Metric.ball_mem_nhds _ (by norm_num)
  refine Filter.mem_of_superset
    (Filter.inter_mem (nhdsWithin_le_nhds hball) self_mem_nhdsWithin) ?_
  rintro ⟨r_a, r_h⟩ ⟨hmem, hnonneg⟩
  have ha0 : 0 ≤ r_a := hnonneg.1
  have hh0 : 0 ≤ r_h := hnonneg.2
  have hdist : max |r_a| |r_h| < 1 / 4 := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hmem
  have ha_lt : r_a < 1 / 4 := by
    have := lt_of_le_of_lt (le_max_left _ _) hdist
    rwa [abs_of_nonneg ha0] at this
  have hh_lt : r_h < 1 / 4 := by
    have := lt_of_le_of_lt (le_max_right _ _) hdist
    rwa [abs_of_nonneg hh0] at this
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - 2 * r_h := by linarith
  have hden_le : 1 - 2 * r_h ≤ 1 := by linarith
  have hreq_le : |(2 * r_h + r_a) / (1 - 2 * r_h)| ≤ 4 * (r_a + r_h) := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsum_le : r_a + r_h ≤ 1 / 2 := by linarith
  have hreq_le2 : |(2 * r_h + r_a) / (1 - 2 * r_h)| ≤ 2 := by linarith
  have hbound := lcuCircuit1D_error_bound_pi_div_two N r_a r_h (by linarith)
  change ‖‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (lcuApproxOp1D N r_a r_h (Real.pi / 2) - advectionDiffusionOp1D N r_a r_h)‖‖ ≤
    (8 + 8 * Real.pi ^ 2) * ‖(r_a + r_h) ^ 2‖
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  set r_eq := |(2 * r_h + r_a) / (1 - 2 * r_h)|
  have hr2 : r_eq ^ 2 ≤ (4 * (r_a + r_h)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hreq_le 2
  have hr4 : r_eq ^ 4 ≤ 4 * (4 * (r_a + r_h)) ^ 2 := by
    have : r_eq ^ 4 = r_eq ^ 2 * r_eq ^ 2 := by ring
    rw [this]
    have hr2_4 : r_eq ^ 2 ≤ 4 := by nlinarith [abs_nonneg ((2 * r_h + r_a) / (1 - 2 * r_h))]
    exact mul_le_mul hr2_4 hr2 (sq_nonneg _) (by norm_num)
  have hinner : (1 / 2 : ℝ) * r_eq ^ 2 + (Real.pi ^ 2 / 32) * r_eq ^ 4 ≤
      (8 + 8 * Real.pi ^ 2) * (r_a + r_h) ^ 2 := by
    nlinarith [sq_nonneg Real.pi]
  calc
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (lcuApproxOp1D N r_a r_h (Real.pi / 2) - advectionDiffusionOp1D N r_a r_h)‖
        ≤ (1 - 2 * r_h) * ((1 / 2 : ℝ) * r_eq ^ 2 + (Real.pi ^ 2 / 32) * r_eq ^ 4) := hbound
    _ ≤ 1 * ((8 + 8 * Real.pi ^ 2) * (r_a + r_h) ^ 2) :=
          mul_le_mul hden_le hinner (by positivity) (by positivity)
    _ = (8 + 8 * Real.pi ^ 2) * (r_a + r_h) ^ 2 := one_mul _

end LCU1D

section FourierStability1D

/-- 1D Fourier–von Neumann amplification factor (eigenvalue) for wavenumber `θ ∈ ℝ`:
`λ(θ) = 1 - 4 r_h sin²(θ / 2) - i r_a sin(θ)` (Section IV, `main.tex:336`). -/
noncomputable def vonNeumannFactor1D (r_a r_h θ : ℝ) : ℂ :=
  ((1 - 4 * r_h * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) -
    ((r_a * Real.sin θ : ℝ) : ℂ) * Complex.I

/-- Exact squared modulus identity for the 1D Fourier–von Neumann factor:
`1 - ‖λ(θ)‖² = 4 s (1 - s) (2 r_h - r_a²) + 8 s² r_h (1 - 2 r_h)` with `s = sin²(θ / 2)`. -/
theorem one_sub_norm_sq_vonNeumannFactor1D (r_a r_h θ : ℝ) :
    let s := Real.sin (θ / 2) ^ 2
    1 - ‖vonNeumannFactor1D r_a r_h θ‖ ^ 2 =
      4 * s * (1 - s) * (2 * r_h - r_a ^ 2) + 8 * s ^ 2 * r_h * (1 - 2 * r_h) := by
  intro s
  have hnorm : ‖vonNeumannFactor1D r_a r_h θ‖ ^ 2 =
      (1 - 4 * r_h * s) ^ 2 + (r_a * Real.sin θ) ^ 2 := by
    rw [vonNeumannFactor1D, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, s]
    ring
  have hsin2 : Real.sin θ ^ 2 = 4 * s * (1 - s) := by
    have hdbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at this
    rw [hdbl]
    have hpyth : Real.cos (θ / 2) ^ 2 = 1 - s := by
      have := Real.sin_sq_add_cos_sq (θ / 2)
      dsimp only [s]
      linarith
    calc
      (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ 2 = 4 * s * Real.cos (θ / 2) ^ 2 := by
        dsimp only [s]; ring
      _ = 4 * s * (1 - s) := by rw [hpyth]
  rw [hnorm, mul_pow, hsin2]
  ring

/-- 1D Fourier–von Neumann stability bound: `‖λ(θ)‖ ≤ 1` for all `θ ∈ ℝ` whenever
`0 ≤ r_h ≤ 1 / 2` and `r_a² ≤ 2 r_h` (and for pure diffusion `r_a = 0`, iff `0 ≤ r_h ≤ 1 / 2`). -/
theorem norm_vonNeumannFactor1D_le_one {r_a r_h : ℝ}
    (hr0 : 0 ≤ r_h) (hr1 : 2 * r_h ≤ 1) (hra : r_a ^ 2 ≤ 2 * r_h) (θ : ℝ) :
    ‖vonNeumannFactor1D r_a r_h θ‖ ≤ 1 := by
  have h := one_sub_norm_sq_vonNeumannFactor1D r_a r_h θ
  set s := Real.sin (θ / 2) ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := Real.sin_sq_le_one _
  have hnonneg : 0 ≤ 4 * s * (1 - s) * (2 * r_h - r_a ^ 2) + 8 * s ^ 2 * r_h * (1 - 2 * r_h) := by
    have t1 : 0 ≤ 4 * s * (1 - s) * (2 * r_h - r_a ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) (by linarith)) (by linarith)
    have t2 : 0 ≤ 8 * s ^ 2 * r_h * (1 - 2 * r_h) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hr0) (by linarith)
    linarith
  have hsq : ‖vonNeumannFactor1D r_a r_h θ‖ ^ 2 ≤ 1 ^ 2 := by linarith
  exact le_of_sq_le_sq hsq zero_le_one

/-- Fourier mode `e_k(m) = (1 / √N) exp(2 π i k m / N)` on `ZMod N`. -/
noncomputable def fourierMode1D (N : ℕ) (k : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 fun m : ZMod N =>
    ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ))

/-- Every Fourier mode `fourierMode1D N k` is an eigenvector of `advectionDiffusionOp1D N r_a r_h`
with eigenvalue `vonNeumannFactor1D r_a r_h (2 π k / N)`. -/
theorem advectionDiffusionOp1D_mulVec_fourierMode (N : ℕ) [NeZero N] (r_a r_h : ℝ) (k : ZMod N) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionDiffusionOp1D N r_a r_h) (fourierMode1D N k) =
      vonNeumannFactor1D r_a r_h (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) • fourierMode1D N k := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))
  have hstep_add : ∀ m : ZMod N,
      (fourierMode1D N k).ofLp (m + 1) = ω * (fourierMode1D N k).ofLp m := by
    intro m
    simp only [fourierMode1D, ω]
    have hval : ((m + 1 : ZMod N).val : ℤ) ≡ (m.val : ℤ) + 1 [ZMOD (N : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    obtain ⟨q, hq⟩ := Int.ModEq.dvd hval.symm
    have hcast : ((m + 1 : ZMod N).val : ℂ) = (m.val : ℂ) + 1 + (N : ℂ) * (q : ℂ) := by
      have hq' : ((m + 1 : ZMod N).val : ℤ) = (m.val : ℤ) + 1 + (N : ℤ) * q := by linarith
      exact_mod_cast hq'
    rw [hcast]
    have hexp_eq :
        2 * Real.pi * Complex.I * (k.val : ℂ) * ((m.val : ℂ) + 1 + (N : ℂ) * (q : ℂ)) / (N : ℂ) =
          2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ) +
            ((k.val : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hNne]
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    ring
  have hstep_sub : ∀ m : ZMod N,
      (fourierMode1D N k).ofLp (m - 1) =
        Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))) *
          (fourierMode1D N k).ofLp m := by
    intro m
    have h1 := hstep_add (m - 1)
    rw [sub_add_cancel] at h1
    have hinv : Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))) * ω = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc
      (fourierMode1D N k).ofLp (m - 1)
          = 1 * (fourierMode1D N k).ofLp (m - 1) := (one_mul _).symm
      _ = Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))) *
            (ω * (fourierMode1D N k).ofLp (m - 1)) := by rw [← hinv, mul_assoc]
      _ = Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))) *
            (fourierMode1D N k).ofLp m := by rw [← h1]
  have heig_id :
      let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (N : ℝ)
      Complex.exp (-(θ : ℂ) * Complex.I) * ((r_h + r_a / 2 : ℝ) : ℂ) +
        ((1 - 2 * r_h : ℝ) : ℂ) +
        Complex.exp ((θ : ℂ) * Complex.I) * ((r_h - r_a / 2 : ℝ) : ℂ) =
      vonNeumannFactor1D r_a r_h θ := by
    intro θ
    rw [show -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    simp only [vonNeumannFactor1D]
    have hcos_half : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hcosC : Complex.cos (θ : ℂ) = ((1 - 2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, hcos_half]
    have hsinC : Complex.sin (θ : ℂ) = ((Real.sin θ : ℝ) : ℂ) := (Complex.ofReal_sin θ).symm
    rw [hcosC, hsinC]
    push_cast
    ring
  ext m
  rw [Matrix.ofLp_toEuclideanCLM, advectionDiffusionOp1D_mulVec, hstep_add, hstep_sub,
    PiLp.smul_apply, smul_eq_mul]
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (N : ℝ)
  have hθ_eq : 2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have hω : ω = Complex.exp ((θ : ℂ) * Complex.I) := by simp only [ω, hθ_eq]
  rw [hω, hθ_eq]
  calc
    Complex.exp (-((θ : ℂ) * Complex.I)) * (fourierMode1D N k).ofLp m * ((r_h + r_a / 2 : ℝ) : ℂ) +
        (fourierMode1D N k).ofLp m * ((1 - 2 * r_h : ℝ) : ℂ) +
        Complex.exp ((θ : ℂ) * Complex.I) * (fourierMode1D N k).ofLp m * ((r_h - r_a / 2 : ℝ) : ℂ)
        = (Complex.exp (-(θ : ℂ) * Complex.I) * ((r_h + r_a / 2 : ℝ) : ℂ) +
            ((1 - 2 * r_h : ℝ) : ℂ) +
            Complex.exp ((θ : ℂ) * Complex.I) * ((r_h - r_a / 2 : ℝ) : ℂ)) *
          (fourierMode1D N k).ofLp m := by
          rw [show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring]
          ring
    _ = vonNeumannFactor1D r_a r_h θ * (fourierMode1D N k).ofLp m := by rw [heig_id]

/-- The discrete Fourier modes `fourierMode1D N` form an orthonormal family in
`EuclideanSpace ℂ (ZMod N)`. -/
theorem orthonormal_fourierMode1D (N : ℕ) [NeZero N] :
    Orthonormal ℂ (fourierMode1D N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [orthonormal_iff_ite]
  intro j k
  rw [PiLp.inner_apply]
  have hterm : ∀ m : ZMod N,
      inner ℂ ((fourierMode1D N j).ofLp m) ((fourierMode1D N k).ofLp m) =
        ((N : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℤ) - (j.val : ℤ)) / (N : ℂ)) ^
            m.val := by
    intro m
    rw [RCLike.inner_apply, mul_comm]
    simp only [fourierMode1D, map_mul, map_inv₀, Complex.conj_ofReal,
      ← Complex.exp_conj, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_natCast]
    have hsq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
    calc
      (↑√↑N)⁻¹ * Complex.exp (2 * ↑Real.pi * -Complex.I * ↑j.val * ↑m.val / ↑N) *
          ((↑√↑N)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑k.val * ↑m.val / ↑N))
          = ((↑√↑N)⁻¹ * (↑√↑N)⁻¹) *
            (Complex.exp (2 * ↑Real.pi * -Complex.I * ↑j.val * ↑m.val / ↑N) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑k.val * ↑m.val / ↑N)) := by ring
      _ = (N : ℂ)⁻¹ *
            Complex.exp ((m.val : ℕ) *
              (2 * Real.pi * Complex.I * ((k.val : ℤ) - (j.val : ℤ)) / (N : ℂ))) := by
            rw [hsq, ← Complex.exp_add]
            congr 2
            push_cast
            field_simp [hNne]
            ring
      _ = (N : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℤ) - (j.val : ℤ)) / (N : ℂ)) ^
              m.val := by
            rw [Complex.exp_nat_mul]
  rw [Finset.sum_congr rfl fun m _ => hterm m, ← Finset.mul_sum]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℤ) - (j.val : ℤ)) / (N : ℂ))
  have hsum_range : ∑ m : ZMod N, ζ ^ m.val = ∑ m ∈ Finset.range N, ζ ^ m := by
    let e : ZMod N ≃ Fin N :=
      { toFun := fun m => ⟨m.val, m.val_lt⟩
        invFun := fun m => (m.1 : ZMod N)
        left_inv := fun m => ZMod.natCast_zmod_val m
        right_inv := fun m => Fin.ext (ZMod.val_natCast_of_lt m.2) }
    rw [Fintype.sum_equiv e (fun m : ZMod N => ζ ^ m.val) (fun m : Fin N => ζ ^ m.val)
      (fun _ => rfl)]
    exact Fin.sum_univ_eq_sum_range (fun m : ℕ => ζ ^ m) N
  rw [hsum_range]
  by_cases hjk : j = k
  · subst hjk
    have hζ : ζ = 1 := by
      simp only [ζ, sub_self, mul_zero, zero_div, Complex.exp_zero]
    rw [hζ]
    simp [hNne]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) = (n : ℂ) * (N : ℂ) := by
        have h2 : (2 * Real.pi * Complex.I) * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) =
            (2 * Real.pi * Complex.I) * ((n : ℂ) * (N : ℂ)) := by
          have := congrArg (· * (N : ℂ)) hn
          rw [div_mul_cancel₀ _ hNne] at this
          push_cast at this ⊢
          linear_combination this
        exact mul_left_cancel₀ hpi h2
      have hint : (k.val : ℤ) - (j.val : ℤ) = n * (N : ℤ) := by exact_mod_cast hdiv
      have hmod : (k.val : ℤ) ≡ (j.val : ℤ) [ZMOD (N : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-n, by linarith⟩
      rw [← ZMod.intCast_eq_intCast_iff] at hmod
      have : k = j := by simpa using hmod
      exact hjk this.symm
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (N : ℂ) * (2 * Real.pi * Complex.I * ((k.val : ℤ) - (j.val : ℤ)) / (N : ℂ)) =
          (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hNne]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζne, hζN, sub_self, zero_div, mul_zero]
    simp [hjk]

/-- **1D Fourier–von Neumann Contraction Theorem**: under the stability conditions `0 ≤ r_h ≤ 1/2`
and `r_a² ≤ 2 r_h`, `‖toEuclideanCLM (advectionDiffusionOp1D N r_a r_h)‖ ≤ 1` (Section IV,
`main.tex:336`). -/
theorem norm_advectionDiffusionOp1D_le_one (N : ℕ) [NeZero N] {r_a r_h : ℝ}
    (hr0 : 0 ≤ r_h) (hr1 : 2 * r_h ≤ 1) (hra : r_a ^ 2 ≤ 2 * r_h) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionDiffusionOp1D N r_a r_h)‖ ≤ 1 := by
  let bas : Module.Basis (ZMod N) ℂ (EuclideanSpace ℂ (ZMod N)) :=
    basisOfLinearIndependentOfCardEqFinrank (orthonormal_fourierMode1D N).linearIndependent
      (by simp)
  have hbas : ⇑bas = fourierMode1D N := by
    ext k i
    simp [bas]
  let b : OrthonormalBasis (ZMod N) ℂ (EuclideanSpace ℂ (ZMod N)) :=
    bas.toOrthonormalBasis (hbas.symm ▸ orthonormal_fourierMode1D N)
  have hb : ∀ k, b k = fourierMode1D N k := fun k => by
    rw [Module.Basis.coe_toOrthonormalBasis, hbas]
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x
  rw [one_mul]
  have hrepr : Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionDiffusionOp1D N r_a r_h) x =
      ∑ k : ZMod N,
        (vonNeumannFactor1D r_a r_h (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) *
          inner ℂ (b k) x) • b k := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hb k, advectionDiffusionOp1D_mulVec_fourierMode, smul_smul, mul_comm]
  have hnorm_sum : ∀ (c : ZMod N → ℂ), ‖∑ k : ZMod N, c k • b k‖ ^ 2 = ∑ k : ZMod N, ‖c k‖ ^ 2 := by
    intro c
    have h1 : ‖∑ k : ZMod N, c k • b k‖ = ‖b.repr (∑ k : ZMod N, c k • b k)‖ :=
      (b.repr.norm_map _).symm
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heval : (b.repr (∑ j : ZMod N, c j • b j)).ofLp k = c k := by
      rw [map_sum]
      change (WithLp.linearEquiv 2 ℂ (ZMod N → ℂ) (∑ j : ZMod N, b.repr (c j • b j))) k = c k
      rw [map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [map_smul, b.repr_self]
      · intro j _ hjk
        simp [map_smul, b.repr_self, Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [heval]
  have hsq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionDiffusionOp1D N r_a r_h) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hrepr, hnorm_sum, ← b.sum_sq_norm_inner_right x]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, mul_pow]
    have hle1 : ‖vonNeumannFactor1D r_a r_h (2 * Real.pi * (k.val : ℝ) / (N : ℝ))‖ ^ 2 ≤ 1 := by
      have := norm_vonNeumannFactor1D_le_one hr0 hr1 hra (2 * Real.pi * (k.val : ℝ) / (N : ℝ))
      nlinarith [norm_nonneg (vonNeumannFactor1D r_a r_h (2 * Real.pi * (k.val : ℝ) / (N : ℝ)))]
    nlinarith [sq_nonneg ‖inner ℂ (b k) x‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

end FourierStability1D

section ContinuousProbabilityLimit

/-- Left-endpoint uniform Riemann sum convergence for continuous functions on `[a, b]` (`a < b`). -/
theorem tendsto_leftRiemannSum {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto
      (fun n : ℕ => ((b - a) / (n : ℝ)) * ∑ k : Fin n, f (a + (k : ℝ) * (b - a) / (n : ℝ)))
      atTop (𝓝 (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  have hunif : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hδ_bound⟩ := hunif (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hstep_lt : (b - a) / (n : ℝ) < δ := by
    have hN₀n : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
    have hgt : (b - a) / δ < (n : ℝ) := lt_of_lt_of_le hN₀ hN₀n
    rw [div_lt_iff₀ hδ] at hgt
    rw [div_lt_iff₀ hn_pos]
    linarith
  let pts : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / (n : ℝ)
  have hpts_mono : ∀ k ≤ n, a ≤ pts k ∧ pts k ≤ b := by
    intro k hk
    have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    constructor
    · dsimp only [pts]
      have : 0 ≤ (k : ℝ) * (b - a) / (n : ℝ) := by positivity
      linarith
    · dsimp only [pts]
      have : (k : ℝ) * (b - a) / (n : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hn_pos]
        nlinarith
      linarith
  have hpts_le : ∀ k, pts k ≤ pts (k + 1) := by
    intro k
    dsimp only [pts]
    push_cast
    have hdiff : a + ((k : ℝ) + 1) * (b - a) / (n : ℝ) - (a + (k : ℝ) * (b - a) / (n : ℝ)) =
        (b - a) / (n : ℝ) := by ring
    have hpos : 0 ≤ (b - a) / (n : ℝ) := by positivity
    linarith
  have hint_sub : ∀ k < n, IntervalIntegrable f MeasureTheory.volume (pts k) (pts (k + 1)) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hpts_le k)]
    refine hf.mono fun x hx => ?_
    exact ⟨le_trans (hpts_mono k (Nat.le_of_lt hk)).1 hx.1,
      le_trans hx.2 (hpts_mono (k + 1) (Nat.succ_le_of_lt hk)).2⟩
  have hsplit : ∫ x in a..b, f x = ∑ k ∈ Finset.range n, ∫ x in pts k..pts (k + 1), f x := by
    have h0 : pts 0 = a := by simp [pts]
    have hn_pt : pts n = b := by
      simp only [pts]
      rw [mul_div_cancel_left₀ _ hn_pos.ne']
      ring
    rw [← h0, ← hn_pt]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
  have hsum_eq :
      ((b - a) / (n : ℝ)) * ∑ k : Fin n, f (a + (k : ℝ) * (b - a) / (n : ℝ)) =
        ∑ k ∈ Finset.range n, ∫ _ in pts k..pts (k + 1), f (pts k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => f (pts k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    simp only [pts]
    push_cast
    field_simp [hn_pos.ne']
    ring
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ k ∈ Finset.range n,
      |((∫ _ in pts k..pts (k + 1), f (pts k)) - ∫ x in pts k..pts (k + 1), f x)| ≤
        (ε / (2 * (b - a))) * ((b - a) / (n : ℝ)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hkn)]
    have hdiff_pt : ∀ x ∈ Set.Icc (pts k) (pts (k + 1)),
        ‖f (pts k) - f x‖ ≤ ε / (2 * (b - a)) := by
      intro x hx
      have hxk : pts k ∈ Set.Icc a b := hpts_mono k (Nat.le_of_lt hkn)
      have hxab : x ∈ Set.Icc a b :=
        ⟨le_trans hxk.1 hx.1, le_trans hx.2 (hpts_mono (k + 1) (Nat.succ_le_of_lt hkn)).2⟩
      have hdist_x : dist (pts k) x < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.1])]
        have hstep_eq : pts (k + 1) - pts k = (b - a) / (n : ℝ) := by
          simp only [pts]; push_cast; field_simp [hn_pos.ne']; ring
        linarith [hx.2]
      have hlt := hδ_bound (pts k) hxk x hxab hdist_x
      rw [Real.dist_eq] at hlt
      exact le_of_lt hlt
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k) (b := pts (k + 1))
      (C := ε / (2 * (b - a))) (fun x hx => by
        have hx' : x ∈ Set.Icc (pts k) (pts (k + 1)) := by
          rw [Set.uIoc_of_le (hpts_le k)] at hx
          exact ⟨le_of_lt hx.1, hx.2⟩
        exact hdiff_pt x hx')
    have hstep_eq : |pts (k + 1) - pts k| = (b - a) / (n : ℝ) := by
      have : pts (k + 1) - pts k = (b - a) / (n : ℝ) := by
        simp only [pts]; push_cast; field_simp [hn_pos.ne']; ring
      rw [this, abs_of_pos (by positivity)]
    simpa [Real.norm_eq_abs, hstep_eq] using hnorm
  calc
    |∑ k ∈ Finset.range n,
        ((∫ _ in pts k..pts (k + 1), f (pts k)) - ∫ x in pts k..pts (k + 1), f x)|
        ≤ ∑ k ∈ Finset.range n,
            |((∫ _ in pts k..pts (k + 1), f (pts k)) - ∫ x in pts k..pts (k + 1), f x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range n, (ε / (2 * (b - a))) * ((b - a) / (n : ℝ)) :=
          Finset.sum_le_sum hterm_le
    _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hba.ne', hn_pos.ne']
    _ < ε := by linarith

/-- **Continuous Limit of Cumulative Success Probability** (Eq. (18) of `arXiv:2410.07909`,
`main.tex:268–273`): as `Δx = (b - a) / n → 0`, the ratio of discrete squared `ℓ²` norms
`‖φ(T)‖² / ‖φ(0)‖²` converges to the intrinsic continuous `L²` ratio
`(∫_a^b |φ(x, T)|² dx) / (∫_a^b |φ(x, 0)|² dx)`. -/
theorem tendsto_continuous_success_prob {φ₀ φT : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hφ₀ : ContinuousOn φ₀ (Set.Icc a b)) (hφT : ContinuousOn φT (Set.Icc a b))
    (hpos : 0 < ∫ x in a..b, ‖φ₀ x‖ ^ 2) :
    Tendsto
      (fun n : ℕ =>
        (∑ k : Fin n, ‖φT (a + (k : ℝ) * (b - a) / (n : ℝ))‖ ^ 2) /
          (∑ k : Fin n, ‖φ₀ (a + (k : ℝ) * (b - a) / (n : ℝ))‖ ^ 2))
      atTop (𝓝 ((∫ x in a..b, ‖φT x‖ ^ 2) / (∫ x in a..b, ‖φ₀ x‖ ^ 2))) := by
  have hnum := tendsto_leftRiemannSum hab (by fun_prop : ContinuousOn (fun x => ‖φT x‖ ^ 2) _)
  have hden := tendsto_leftRiemannSum hab (by fun_prop : ContinuousOn (fun x => ‖φ₀ x‖ ^ 2) _)
  have hdiv := hnum.div hden hpos.ne'
  refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdx : (b - a) / (n : ℝ) ≠ 0 := div_ne_zero hba hn0
  exact mul_div_mul_left _ _ hdx

end ContinuousProbabilityLimit

end Papers.arxiv_2410_07909
