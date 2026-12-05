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

public import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Block Encoding, Time-Marching Probability, and Linear Combination of Unitaries

This module formalizes Section I (`eq:ODEs`, `eq:explicit_time_stepping`, `eq:block_encoding`,
`eq:general`) and the general Linear Combination of Unitaries (LCU) framework used in Sections II.C
and II.D of `arXiv:2410.07909` (Over, Bengoechea, Brearley, Laizet, Rung).

## Main definitions

* `Papers.arxiv_2410_07909.eulerTimeMarchingOp`: the forward Euler time-marching operator
  `A = I + Δt • M` (Eq. (3)).
* `Papers.arxiv_2410_07909.IsBlockEncoding`: unitary `(α, a₀)`-block encoding of a matrix `A`
  acting on a bipartite ancilla-system space `EuclideanSpace ℂ (ι_a × ι_s)` (Eq. (4)).
* `Papers.arxiv_2410_07909.hermitianPart`, `Papers.arxiv_2410_07909.skewHermitianPart`,
  `Papers.arxiv_2410_07909.fourUnitaryLCU`: the general four-unitary LCU approximation of an
  arbitrary matrix `A` (Eq. (5)).
* `Papers.arxiv_2410_07909.selectUnitary`, `Papers.arxiv_2410_07909.lcuUnitary`: the general
  `PREP† · SELECT · PREP` LCU unitary circuit.

## Main results

* `Papers.arxiv_2410_07909.ode_solution_eq_exp`: analytical solution `φ(t) = exp(t M) φ(0)`
  of `dφ/dt = M φ` (Eq. (2)).
* `Papers.arxiv_2410_07909.IsBlockEncoding.prob_ancilla_eq`,
  `Papers.arxiv_2410_07909.cumulative_prob_eq`,
  `Papers.arxiv_2410_07909.cumulative_prob_direct`: single-step and cumulative postselection
  success probabilities, showing exponential decay for `α > 1` and exact intrinsic probability
  `‖A ^ N_T φ₀‖² / ‖φ₀‖²` for direct encodings (`α = 1`).
* `Papers.arxiv_2410_07909.tendsto_fourUnitaryLCU`: exact matrix limit Eq. (5) as `τ → 0`,
  together with unitarity of the four exponential factors and divergence `2 / |τ| → ∞` of the
  subnormalization factor.
* `Papers.arxiv_2410_07909.isBlockEncoding_lcuUnitary` and
  `Papers.arxiv_2410_07909.exists_prepareUnitary`: correctness of the general LCU circuit and
  existence of a state-preparation unitary for arbitrary nonnegative weights.
-/

public section

namespace Papers.arxiv_2410_07909

open Matrix Cslib.Quantum Filter Topology
open scoped Matrix Kronecker

section ODEAndEuler

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Analytical solution of the semi-discretized linear ODE system `dφ/dt = M φ` (Eq. (2) of
`arXiv:2410.07909`): any solution on `[0, ∞)` satisfies `φ(t) = exp(t • M) *ᵥ φ(0)`. -/
theorem ode_solution_eq_exp {M : Matrix ι ι ℝ} {φ : ℝ → ι → ℝ}
    (hφ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (M *ᵥ φ t) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t = NormedSpace.exp (t • M) *ᵥ φ 0 :=
  Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt hφ ht

/-- The forward Euler explicit time-marching operator `A = I + Δt • M` (Eq. (3) of
`arXiv:2410.07909`). -/
def eulerTimeMarchingOp {R : Type*} [CommRing R] (M : Matrix ι ι R) (dt : R) :
    Matrix ι ι R :=
  1 + dt • M

/-- Applying `eulerTimeMarchingOp M dt` advances `φ` by one forward Euler step
`φ + dt • (M *ᵥ φ)`. -/
theorem eulerTimeMarchingOp_mulVec {R : Type*} [CommRing R] (M : Matrix ι ι R) (dt : R)
    (φ : ι → R) :
    eulerTimeMarchingOp M dt *ᵥ φ = φ + dt • (M *ᵥ φ) := by
  simp [eulerTimeMarchingOp, add_mulVec, smul_mulVec]

/-- The `k`-step forward Euler iterate `(eulerTimeMarchingOp M dt) ^ k *ᵥ φ₀` satisfies the
single-step recurrence `φ(t + Δt) = (I + Δt • M) φ(t) = φ(t) + Δt • (M φ(t))`. -/
theorem eulerTimeMarchingOp_pow_succ_mulVec {R : Type*} [CommRing R] (M : Matrix ι ι R) (dt : R)
    (φ₀ : ι → R) (k : ℕ) :
    eulerTimeMarchingOp M dt ^ (k + 1) *ᵥ φ₀ =
      eulerTimeMarchingOp M dt ^ k *ᵥ φ₀ + dt • (M *ᵥ (eulerTimeMarchingOp M dt ^ k *ᵥ φ₀)) := by
  rw [pow_succ', ← mulVec_mulVec, eulerTimeMarchingOp_mulVec]

end ODEAndEuler

section UnitaryBlockEncoding

variable {ι_a ι_s : Type*} [Fintype ι_a] [DecidableEq ι_a] [Fintype ι_s] [DecidableEq ι_s]

/-- Unitary `(α, a₀)`-block encoding of a matrix `A` on `ι_s` inside a larger unitary `U` on
`ι_a × ι_s` (Eq. (4) of `arXiv:2410.07909`): `U` is unitary, `0 < α`, and the `(a₀, a₀)` block of
`U` equals `(1 / α) • A`. -/
structure IsBlockEncoding (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) (A : Matrix ι_s ι_s ℂ)
    (α : ℝ) (a₀ : ι_a) : Prop where
  /-- The dilation matrix `U` is unitary. -/
  unitary : U ∈ Matrix.unitaryGroup (ι_a × ι_s) ℂ
  /-- The subnormalization factor `α` is positive. -/
  alpha_pos : 0 < α
  /-- The `(a₀, a₀)` block of `U` equals `A / α`. -/
  block_eq : ∀ i j : ι_s, U (a₀, i) (a₀, j) = ((α : ℂ)⁻¹) * A i j

/-- A unitary block encoding maps `|a₀⟩ ⊗ |φ⟩` to a state whose conditional state on ancilla
outcome `a₀` is `(A / α) |φ⟩` (Eq. (4) of `arXiv:2410.07909`). -/
theorem IsBlockEncoding.condState_apply {U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ}
    {A : Matrix ι_s ι_s ℂ} {α : ℝ} {a₀ : ι_a} (hU : IsBlockEncoding U A α a₀)
    (φ : EuclideanSpace ℂ ι_s) :
    condState a₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) U (prodState (ket a₀) φ)) =
      ((α : ℂ)⁻¹) • Matrix.toEuclideanCLM (𝕜 := ℂ) A φ := by
  ext i
  rw [Cslib.Quantum.condState_apply, Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply,
    Matrix.ofLp_toEuclideanCLM, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, prodState_apply, ket_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
  · simp only [ite_true, one_mul, hU.block_eq, mul_assoc, Finset.mul_sum]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a₀) h

/-- The squared norm of the conditional state after applying a block encoding equals
`α⁻² ‖A φ‖²` (Eq. (4) of `arXiv:2410.07909`). -/
theorem IsBlockEncoding.norm_condState_sq {U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ}
    {A : Matrix ι_s ι_s ℂ} {α : ℝ} {a₀ : ι_a} (hU : IsBlockEncoding U A α a₀)
    (φ : EuclideanSpace ℂ ι_s) :
    ‖condState a₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) U (prodState (ket a₀) φ))‖ ^ 2 =
      (α ^ 2)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A φ‖ ^ 2 := by
  rw [hU.condState_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hU.alpha_pos, mul_pow, inv_pow]

/-- Measuring the ancilla register of `U (|a₀⟩ ⊗ |φ⟩)` for a normalized state `‖φ‖ = 1` yields
outcome `a₀` with probability `(1 / α²) ‖A |φ⟩‖²` (Eq. (4) of `arXiv:2410.07909`). -/
theorem IsBlockEncoding.prob_ancilla_eq {U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ}
    {A : Matrix ι_s ι_s ℂ} {α : ℝ} {a₀ : ι_a} (hU : IsBlockEncoding U A α a₀)
    (φ : EuclideanSpace ℂ ι_s) (hφ : ‖φ‖ = 1) :
    let Ψ := Matrix.toEuclideanCLM (𝕜 := ℂ) U (prodState (ket a₀) φ)
    have hΨ : ‖Ψ‖ = 1 := by
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU.unitary,
        norm_prodState, norm_ket, hφ, one_mul]
    (measure Ψ hΨ).map Prod.fst a₀ =
      ENNReal.ofReal ((α ^ 2)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A φ‖ ^ 2) := by
  intro Ψ hΨ
  rw [measure_map_fst_apply Ψ hΨ a₀, hU.norm_condState_sq]

/-- The post-measurement system state upon observing ancilla outcome `a₀` equals the normalized
vector `A |φ⟩ / ‖A |φ⟩‖` whenever `A |φ⟩ ≠ 0`. -/
theorem IsBlockEncoding.postMeasure_eq {U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ}
    {A : Matrix ι_s ι_s ℂ} {α : ℝ} {a₀ : ι_a} (hU : IsBlockEncoding U A α a₀)
    (φ : EuclideanSpace ℂ ι_s) :
    postMeasure a₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) U (prodState (ket a₀) φ)) =
      ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) A φ‖⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) A φ := by
  rw [postMeasure_def, hU.condState_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hU.alpha_pos, smul_smul]
  congr 1
  have hα : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU.alpha_pos.ne'
  push_cast
  rw [mul_inv, inv_inv, mul_comm (α : ℂ), mul_assoc, mul_inv_cancel₀ hα, mul_one]

/-- The squared Euclidean norm `‖A φ‖²` equals the inner product `⟨φ, Aᴴ A φ⟩` (Eq. (17) of
`arXiv:2410.07909`). -/
theorem norm_toEuclideanCLM_sq_eq_inner (A : Matrix ι_s ι_s ℂ) (φ : EuclideanSpace ℂ ι_s) :
    ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) A φ‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ φ (Matrix.toEuclideanCLM (𝕜 := ℂ) (Aᴴ * A) φ) := by
  calc
    ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) A φ‖ ^ 2 : ℝ) : ℂ)
        = inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) A φ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A φ) := by
          rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    _ = inner ℂ φ (Matrix.toEuclideanCLM (𝕜 := ℂ) (Aᴴ * A) φ) := by
          rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]

/-- For an unnormalized vector `v`, applying `A` to the normalized state `v / ‖v‖` gives
single-step success probability `(1 / α²) * (‖A v‖² / ‖v‖²)` (Eq. (4) & Eq. (17)). -/
theorem singleStep_prob_unnormalized (A : Matrix ι_s ι_s ℂ) (α : ℝ)
    (v : EuclideanSpace ℂ ι_s) :
    (α ^ 2)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ ^ 2 =
      (α ^ 2)⁻¹ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 / ‖v‖ ^ 2) := by
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), mul_pow, inv_pow, div_eq_inv_mul]

/-- Cumulative success probability over `N_T` repeated time steps with subnormalization `α`
telescopes to `(α ^ 2)⁻¹ ^ N_T * (‖A ^ N_T v₀‖² / ‖v₀‖²)` (Eq. (4) & Eq. (17)). -/
theorem cumulative_prob_eq (A : Matrix ι_s ι_s ℂ) (α : ℝ) (v₀ : EuclideanSpace ℂ ι_s)
    (hv₀ : v₀ ≠ 0) (N_T : ℕ)
    (hstep : ∀ t < N_T, Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ t) v₀ ≠ 0) :
    ∏ t ∈ Finset.range N_T,
        ((α ^ 2)⁻¹ *
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ (t + 1)) v₀‖ ^ 2 /
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ t) v₀‖ ^ 2)) =
      ((α ^ 2)⁻¹) ^ N_T *
        (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ N_T) v₀‖ ^ 2 / ‖v₀‖ ^ 2) := by
  induction N_T with
  | zero =>
    simp [pow_zero, map_one, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀))]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))]
    have hk : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ k) v₀‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (hstep k (Nat.lt_succ_self k)))
    have h0 : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀)
    calc
      ((α ^ 2)⁻¹) ^ k * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ k) v₀‖ ^ 2 / ‖v₀‖ ^ 2) *
          ((α ^ 2)⁻¹ *
            (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ (k + 1)) v₀‖ ^ 2 /
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ k) v₀‖ ^ 2))
          = (((α ^ 2)⁻¹) ^ k * (α ^ 2)⁻¹) *
            ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ k) v₀‖ ^ 2 /
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ k) v₀‖ ^ 2) *
              (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ (k + 1)) v₀‖ ^ 2 / ‖v₀‖ ^ 2)) := by ring
      _ = ((α ^ 2)⁻¹) ^ (k + 1) *
            (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ (k + 1)) v₀‖ ^ 2 / ‖v₀‖ ^ 2) := by
          rw [← pow_succ, div_self hk, one_mul]

/-- For a direct block encoding (`α = 1`), the cumulative success probability over `N_T` time steps
is identically `‖A ^ N_T v₀‖² / ‖v₀‖²`, independent of `N_T` (Section I & Section II.C). -/
theorem cumulative_prob_direct (A : Matrix ι_s ι_s ℂ) (v₀ : EuclideanSpace ℂ ι_s)
    (hv₀ : v₀ ≠ 0) (N_T : ℕ)
    (hstep : ∀ t < N_T, Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ t) v₀ ≠ 0) :
    ∏ t ∈ Finset.range N_T,
        (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ (t + 1)) v₀‖ ^ 2 /
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ t) v₀‖ ^ 2) =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ^ N_T) v₀‖ ^ 2 / ‖v₀‖ ^ 2 := by
  simpa using cumulative_prob_eq A 1 v₀ hv₀ N_T hstep

/-- Whenever `α > 1`, the subnormalization prefactor `(α ^ 2)⁻¹ ^ N_T` decays exponentially to `0`
as the number of time steps `N_T → ∞` (Section I, `main.tex:140`). -/
theorem tendsto_subnorm_factor_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun N_T : ℕ => ((α ^ 2)⁻¹) ^ N_T) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · positivity
  · rw [inv_lt_one_iff₀]
    right
    nlinarith

end UnitaryBlockEncoding

section FourUnitaryBasic

variable {ι : Type*}

/-- Hermitian part `H₁ = (A + Aᴴ) / 2` of a complex matrix `A` (Eq. (5) of `arXiv:2410.07909`). -/
noncomputable def hermitianPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((2 : ℂ)⁻¹) • (A + Aᴴ)

/-- Skew-Hermitian-divided-by-`i` part `H₂ = (A - Aᴴ) / (2i)` of a complex matrix `A` (Eq. (5) of
`arXiv:2410.07909`). -/
noncomputable def skewHermitianPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((2 * Complex.I)⁻¹) • (A - Aᴴ)

/-- `H₁ = (A + Aᴴ) / 2` is Hermitian. -/
theorem hermitianPart_isHermitian (A : Matrix ι ι ℂ) : (hermitianPart A).IsHermitian := by
  change (hermitianPart A)ᴴ = hermitianPart A
  simp only [hermitianPart, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
    star_inv₀, Complex.star_def, map_ofNat, add_comm]

/-- `H₂ = (A - Aᴴ) / (2i)` is Hermitian. -/
theorem skewHermitianPart_isHermitian (A : Matrix ι ι ℂ) : (skewHermitianPart A).IsHermitian := by
  change (skewHermitianPart A)ᴴ = skewHermitianPart A
  ext i j
  simp only [skewHermitianPart, conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    star_mul', star_inv₀, star_sub, Complex.star_def, map_ofNat, Complex.conj_I, smul_eq_mul,
    starRingEnd_self_apply]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Cartesian decomposition `A = H₁ + i H₂` into Hermitian matrices (Section I, `main.tex:147`). -/
theorem cartesian_decomp (A : Matrix ι ι ℂ) :
    A = hermitianPart A + Complex.I • skewHermitianPart A := by
  ext i j
  simp only [hermitianPart, skewHermitianPart, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

end FourUnitaryBasic

section FourUnitaryLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any Hermitian matrix `H` and real parameter `t`, `exp (i t H)` is unitary. -/
theorem exp_I_smul_hermitian_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose]
  have hconj : ((Complex.I * (t : ℂ)) • H)ᴴ = -((Complex.I * (t : ℂ)) • H) := by
    rw [conjTranspose_smul, hH.eq, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hconj]
  have hcomm : Commute (-((Complex.I * (t : ℂ)) • H)) ((Complex.I * (t : ℂ)) • H) :=
    Commute.neg_left rfl
  rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-- The general four-unitary LCU approximant at step size `τ` (Eq. (5) of `arXiv:2410.07909`):
`(1 / (2 τ)) (i e^{-i τ H₁} - i e^{i τ H₁} + e^{i τ H₂} - e^{-i τ H₂})`. -/
noncomputable def fourUnitaryLCU (A : Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  let H₁ := hermitianPart A
  let H₂ := skewHermitianPart A
  ((2 * (τ : ℂ))⁻¹) •
    (Complex.I • NormedSpace.exp ((Complex.I * (-τ : ℝ)) • H₁) -
      Complex.I • NormedSpace.exp ((Complex.I * (τ : ℝ)) • H₁) +
      NormedSpace.exp ((Complex.I * (τ : ℝ)) • H₂) -
      NormedSpace.exp ((Complex.I * (-τ : ℝ)) • H₂))

/-- All four exponential operators in Eq. (5) are unitary for every real `τ`. -/
theorem fourUnitaryLCU_terms_mem_unitaryGroup (A : Matrix ι ι ℂ) (τ : ℝ) :
    (Complex.I • NormedSpace.exp ((Complex.I * (-τ : ℝ)) • hermitianPart A) ∈
        Matrix.unitaryGroup ι ℂ) ∧
      ((-Complex.I) • NormedSpace.exp ((Complex.I * (τ : ℝ)) • hermitianPart A) ∈
        Matrix.unitaryGroup ι ℂ) ∧
      (NormedSpace.exp ((Complex.I * (τ : ℝ)) • skewHermitianPart A) ∈
        Matrix.unitaryGroup ι ℂ) ∧
      ((-1 : ℂ) • NormedSpace.exp ((Complex.I * (-τ : ℝ)) • skewHermitianPart A) ∈
        Matrix.unitaryGroup ι ℂ) := by
  have h1 := exp_I_smul_hermitian_mem_unitaryGroup (hermitianPart_isHermitian A) (-τ)
  have h2 := exp_I_smul_hermitian_mem_unitaryGroup (hermitianPart_isHermitian A) τ
  have h3 := exp_I_smul_hermitian_mem_unitaryGroup (skewHermitianPart_isHermitian A) τ
  have h4 := exp_I_smul_hermitian_mem_unitaryGroup (skewHermitianPart_isHermitian A) (-τ)
  have smul_unit : ∀ (c : ℂ) (U : Matrix ι ι ℂ), star c * c = 1 → U ∈ Matrix.unitaryGroup ι ℂ →
      c • U ∈ Matrix.unitaryGroup ι ℂ := by
    intro c U hc hU
    rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
    rw [Matrix.star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm, hc, one_smul,
      ← Matrix.star_eq_conjTranspose, hU]
  refine ⟨smul_unit _ _ ?_ h1, smul_unit _ _ ?_ h2, h3, smul_unit _ _ ?_ h4⟩ <;> simp

/-- Exact matrix limit Eq. (5) of `arXiv:2410.07909`: the four-unitary LCU approximant converges
to `A` as `τ → 0`. -/
theorem tendsto_fourUnitaryLCU (A : Matrix ι ι ℂ) :
    Tendsto (fourUnitaryLCU A) (𝓝[≠] (0 : ℝ)) (𝓝 A) := by
  let E := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  let T₁ : E := e (hermitianPart A)
  let T₂ : E := e (skewHermitianPart A)
  have hderiv : ∀ (X : E), HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • X)) X 0 := fun X => by
    simpa [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  let f : ℝ → E := fun τ =>
    Complex.I • NormedSpace.exp (τ • (-(Complex.I • T₁))) -
      Complex.I • NormedSpace.exp (τ • (Complex.I • T₁)) +
      NormedSpace.exp (τ • (Complex.I • T₂)) -
      NormedSpace.exp (τ • (-(Complex.I • T₂)))
  have hdf : HasDerivAt f ((2 : ℂ) • e A) 0 := by
    have hd1n := (hderiv (-(Complex.I • T₁))).const_smul Complex.I
    have hd1 := (hderiv (Complex.I • T₁)).const_smul Complex.I
    have hd2 := hderiv (Complex.I • T₂)
    have hd2n := hderiv (-(Complex.I • T₂))
    have hcomb := ((hd1n.sub hd1).add hd2).sub hd2n
    have heq : Complex.I • (-(Complex.I • T₁)) - Complex.I • (Complex.I • T₁) +
        Complex.I • T₂ - (-(Complex.I • T₂)) = (2 : ℂ) • e A := by
      have hA : e A = T₁ + Complex.I • T₂ := by
        conv_lhs => rw [cartesian_decomp A]
        rw [map_add, map_smul]
      rw [hA]
      ext x i
      simp only [add_apply, sub_apply, smul_apply, neg_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rwa [heq] at hcomb
  have hf0 : f 0 = 0 := by
    simp [f, NormedSpace.exp_zero]
  have hslope : Tendsto (fun τ : ℝ => τ⁻¹ • f τ) (𝓝[≠] (0 : ℝ)) (𝓝 ((2 : ℂ) • e A)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hdf
    simpa [hf0, zero_add, sub_zero] using hs
  have hscaled : Tendsto (fun τ : ℝ => ((2 : ℂ)⁻¹) • (τ⁻¹ • f τ)) (𝓝[≠] (0 : ℝ)) (𝓝 (e A)) := by
    have h := hslope.const_smul ((2 : ℂ)⁻¹)
    simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using h
  have hbridge : ∀ τ : ℝ, e (fourUnitaryLCU A τ) = ((2 : ℂ)⁻¹) • (τ⁻¹ • f τ) := by
    intro τ
    have hsmul_exp : ∀ (c : ℂ) (M : Matrix ι ι ℂ),
        e (NormedSpace.exp ((c * (τ : ℂ)) • M)) = NormedSpace.exp (τ • (c • e M)) := by
      intro c M
      rw [Matrix.toEuclideanCLM_exp, map_smul]
      congr 1
      ext x i
      simp only [smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    have hsmul_exp_neg : ∀ (c : ℂ) (M : Matrix ι ι ℂ),
        e (NormedSpace.exp ((c * (-τ : ℝ)) • M)) = NormedSpace.exp (τ • (-(c • e M))) := by
      intro c M
      rw [Matrix.toEuclideanCLM_exp, map_smul]
      congr 1
      ext x i
      simp only [smul_apply, neg_apply, PiLp.smul_apply, PiLp.neg_apply, Complex.real_smul,
        smul_eq_mul]
      push_cast
      ring
    simp only [fourUnitaryLCU, map_smul, map_sub, map_add, hsmul_exp, hsmul_exp_neg, T₁, T₂, f]
    ext x i
    simp only [smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    rw [mul_inv]
    ring
  have hback := (Matrix.continuous_toEuclideanCLM_symm (ι := ι) (𝕜 := ℂ)).continuousAt.tendsto.comp
    hscaled
  simpa [Function.comp_def, ← hbridge, e] using hback

/-- The LCU subnormalization factor of the four-unitary decomposition in Eq. (5) is
`4 * |1 / (2 τ)| = 2 / |τ|`, which diverges to `∞` as `τ → 0` (Section I, `main.tex:147`). -/
theorem tendsto_fourUnitarySubnorm_atTop :
    Tendsto (fun τ : ℝ => (4 : ℝ) * |(2 * τ)⁻¹|) (𝓝[≠] (0 : ℝ)) atTop := by
  have h1 : Tendsto (fun τ : ℝ => |2 * τ|⁻¹) (𝓝[≠] (0 : ℝ)) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ => ?_⟩
    · have hcont : Continuous (fun τ : ℝ => |2 * τ|) := by fun_prop
      have h0 : Tendsto (fun τ : ℝ => |2 * τ|) (𝓝 (0 : ℝ)) (𝓝 |2 * (0 : ℝ)|) :=
        hcont.continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    · exact abs_pos.mpr (mul_ne_zero two_ne_zero hτ)
  have h2 := h1.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  refine h2.congr fun τ => ?_
  rw [abs_inv]

end FourUnitaryLimit

section GeneralLCU

/-- The LCU `SELECT` operator `∑ j, |j⟩⟨j| ⊗ U_j` acting on `ι_a × ι_s`. -/
def selectUnitary {ι_a ι_s : Type*} [DecidableEq ι_a]
    (U : ι_a → Matrix ι_s ι_s ℂ) : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then U p.1 p.2 q.2 else 0

/-- Entry formula for `selectUnitary`. -/
@[simp]
theorem selectUnitary_apply {ι_a ι_s : Type*} [DecidableEq ι_a]
    (U : ι_a → Matrix ι_s ι_s ℂ) (p q : ι_a × ι_s) :
    selectUnitary U p q = if p.1 = q.1 then U p.1 p.2 q.2 else 0 := by
  rfl

variable {ι_a ι_s : Type*} [Fintype ι_a] [DecidableEq ι_a] [Fintype ι_s] [DecidableEq ι_s]

/-- `selectUnitary U` is unitary whenever every controlled branch `U j` is unitary. -/
theorem selectUnitary_mem_unitaryGroup {U : ι_a → Matrix ι_s ι_s ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup ι_s ℂ) :
    selectUnitary U ∈ Matrix.unitaryGroup (ι_a × ι_s) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    selectUnitary_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp only [ite_true]
      have hUa := Matrix.mem_unitaryGroup_iff'.mp (hU a)
      have hij := congr_fun (congr_fun hUa i) j
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
        Matrix.one_apply] using hij
    · intro c _ hca
      simp [hca]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · simp only [hab, false_and, ite_false]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hca : c = a
    · subst hca; simp [hab]
    · simp [hca]

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {V : Matrix ι_a ι_a ℂ} {W : Matrix ι_s ι_s ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι_a ℂ) (hW : W ∈ Matrix.unitaryGroup ι_s ℂ) :
    V ⊗ₖ W ∈ Matrix.unitaryGroup (ι_a × ι_s) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hV hW ⊢
  have hconj : (V ⊗ₖ W)ᴴ = Vᴴ ⊗ₖ Wᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [Matrix.kroneckerMap_apply, conjTranspose_apply, star_mul']
  rw [Matrix.star_eq_conjTranspose, hconj, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    hV, hW, Matrix.one_kronecker_one]

/-- The full LCU unitary circuit `(Vᴴ ⊗ I) · SELECT(U) · (V ⊗ I)`. -/
def lcuUnitary (V : Matrix ι_a ι_a ℂ) (U : ι_a → Matrix ι_s ι_s ℂ) :
    Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ :=
  (Vᴴ ⊗ₖ (1 : Matrix ι_s ι_s ℂ)) * selectUnitary U * (V ⊗ₖ (1 : Matrix ι_s ι_s ℂ))

/-- `lcuUnitary V U` is unitary whenever `V` and every `U j` are unitary. -/
theorem lcuUnitary_mem_unitaryGroup {V : Matrix ι_a ι_a ℂ} {U : ι_a → Matrix ι_s ι_s ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι_a ℂ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup ι_s ℂ) :
    lcuUnitary V U ∈ Matrix.unitaryGroup (ι_a × ι_s) ℂ := by
  have hV' : Vᴴ ∈ Matrix.unitaryGroup ι_a ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hV
  have h1 : (1 : Matrix ι_s ι_s ℂ) ∈ Matrix.unitaryGroup ι_s ℂ := Submonoid.one_mem _
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (kronecker_mem_unitaryGroup hV' h1) (selectUnitary_mem_unitaryGroup hU))
    (kronecker_mem_unitaryGroup hV h1)

/-- Exact `(a₀, a₀)` block entry of `lcuUnitary V U`: equals `∑ k, ‖V k a₀‖² U_k`. -/
theorem lcuUnitary_block_apply (V : Matrix ι_a ι_a ℂ) (U : ι_a → Matrix ι_s ι_s ℂ)
    (a₀ : ι_a) (i j : ι_s) :
    lcuUnitary V U (a₀, i) (a₀, j) =
      ∑ k : ι_a, (star (V k a₀) * V k a₀) * U k i j := by
  simp only [lcuUnitary, Matrix.mul_apply, Matrix.kroneckerMap_apply, conjTranspose_apply,
    selectUnitary_apply, Matrix.one_apply, Fintype.sum_prod_type]
  trans ∑ k : ι_a, (star (V k a₀) * U k i j) * V k a₀
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, mul_one]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hri; simp [Ne.symm hri]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro c _ hck
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [hck]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro r _ hrj
      simp [hrj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **General LCU Block-Encoding Theorem** (Childs–Wiebe, used in Sections II.C & II.D of
`arXiv:2410.07909`): if `V` is unitary with first column `V k a₀ = √(κ k / ∑ κ)` for nonnegative
weights `κ` with positive sum `K = ∑ k, κ k`, and each `U k` is unitary, then `lcuUnitary V U`
is a unitary `(K, a₀)`-block encoding of `∑ k, (κ k : ℂ) • U k`. -/
theorem isBlockEncoding_lcuUnitary {V : Matrix ι_a ι_a ℂ} {U : ι_a → Matrix ι_s ι_s ℂ}
    {κ : ι_a → ℝ} {a₀ : ι_a}
    (hV : V ∈ Matrix.unitaryGroup ι_a ℂ) (hU : ∀ k, U k ∈ Matrix.unitaryGroup ι_s ℂ)
    (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_pos : 0 < ∑ k, κ k)
    (hcol : ∀ k, V k a₀ = (Real.sqrt (κ k / ∑ m, κ m) : ℂ)) :
    IsBlockEncoding (lcuUnitary V U) (∑ k, (κ k : ℂ) • U k) (∑ k, κ k) a₀ where
  unitary := lcuUnitary_mem_unitaryGroup hV hU
  alpha_pos := hκ_pos
  block_eq i j := by
    rw [lcuUnitary_block_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcol k, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (hκ_nonneg k) hκ_pos.le)]
    push_cast
    ring

/-- Composing an LCU unitary with inner block encodings: if each branch `U k` on `ι_b × ι_s` is
unitary with `(b₀, b₀)` block `B k`, then `lcuUnitary V U` on `ι_a × (ι_b × ι_s)` block-encodes
`∑ k, (κ k : ℂ) • B k` with subnormalization `∑ k, κ k` on the combined ancilla `(a₀, b₀)`. -/
theorem isBlockEncoding_lcuUnitary_nested {ι_b : Type*} [Fintype ι_b] [DecidableEq ι_b]
    {V : Matrix ι_a ι_a ℂ} {U : ι_a → Matrix (ι_b × ι_s) (ι_b × ι_s) ℂ}
    {B : ι_a → Matrix ι_s ι_s ℂ} {κ : ι_a → ℝ} {a₀ : ι_a} {b₀ : ι_b}
    (hV : V ∈ Matrix.unitaryGroup ι_a ℂ) (hU : ∀ k, U k ∈ Matrix.unitaryGroup (ι_b × ι_s) ℂ)
    (hB : ∀ k i j, U k (b₀, i) (b₀, j) = B k i j)
    (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_pos : 0 < ∑ k, κ k)
    (hcol : ∀ k, V k a₀ = (Real.sqrt (κ k / ∑ m, κ m) : ℂ)) :
    IsBlockEncoding
      (Matrix.reindex (Equiv.prodAssoc ι_a ι_b ι_s).symm (Equiv.prodAssoc ι_a ι_b ι_s).symm
        (lcuUnitary V U))
      (∑ k, (κ k : ℂ) • B k) (∑ k, κ k) (a₀, b₀) where
  unitary := by
    have hL := Matrix.mem_unitaryGroup_iff'.mp (lcuUnitary_mem_unitaryGroup hV hU)
    rw [Matrix.mem_unitaryGroup_iff']
    let e := (Equiv.prodAssoc ι_a ι_b ι_s).symm
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hsum :
        ∑ j : (ι_a × ι_b) × ι_s,
          star (lcuUnitary V U (e.symm j) (e.symm p)) *
            lcuUnitary V U (e.symm j) (e.symm q) =
        ∑ k : ι_a × ι_b × ι_s,
          star (lcuUnitary V U k (e.symm p)) * lcuUnitary V U k (e.symm q) :=
      Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hsum]
    have hpq := congr_fun (congr_fun hL (e.symm p)) (e.symm q)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Matrix.one_apply] using hpq
  alpha_pos := hκ_pos
  block_eq i j := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply]
    rw [lcuUnitary_block_apply]
    simp only [hB, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcol k, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (hκ_nonneg k) hκ_pos.le)]
    push_cast
    ring

/-- **Existence of LCU state-preparation unitary `V`** (Section II.D, `main.tex:282–284`): for any
finite index type `ι_a`, distinguished state `a₀`, and nonnegative weights `κ` with positive sum,
there exists a real orthogonal (hence unitary) matrix `V ∈ unitaryGroup ι_a ℂ` whose `a₀`-column
is `k ↦ √(κ k / ∑ m, κ m)`. Constructed explicitly via a Householder reflection. -/
theorem exists_prepareUnitary {κ : ι_a → ℝ} {a₀ : ι_a}
    (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_pos : 0 < ∑ k, κ k) :
    ∃ V : Matrix ι_a ι_a ℂ, V ∈ Matrix.unitaryGroup ι_a ℂ ∧
      ∀ k, V k a₀ = (Real.sqrt (κ k / ∑ m, κ m) : ℂ) := by
  let v : ι_a → ℝ := fun k => Real.sqrt (κ k / ∑ m, κ m)
  have hv_sq : ∑ k, v k ^ 2 = 1 := by
    simp only [v]
    have hsq : ∀ k, Real.sqrt (κ k / ∑ m, κ m) ^ 2 = κ k / ∑ m, κ m :=
      fun k => Real.sq_sqrt (div_nonneg (hκ_nonneg k) hκ_pos.le)
    simp_rw [hsq, ← Finset.sum_div, div_self hκ_pos.ne']
  have hv_le : v a₀ ≤ 1 := by
    have hle : v a₀ ^ 2 ≤ 1 := by
      rw [← hv_sq]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ a₀)
    nlinarith [Real.sqrt_nonneg (κ a₀ / ∑ m, κ m)]
  by_cases hv1 : v a₀ = 1
  · refine ⟨1, Submonoid.one_mem _, fun k => ?_⟩
    by_cases hk : k = a₀
    · subst hk
      rw [Matrix.one_apply_eq]
      exact_mod_cast hv1.symm
    · have hzero : v k = 0 := by
        have hsum_ge : v a₀ ^ 2 + v k ^ 2 ≤ ∑ m, v m ^ 2 := by
          have hpair : ({a₀, k} : Finset ι_a) ⊆ Finset.univ := Finset.subset_univ _
          calc
            v a₀ ^ 2 + v k ^ 2 = ∑ m ∈ ({a₀, k} : Finset ι_a), v m ^ 2 := by
              rw [Finset.sum_pair (Ne.symm hk)]
            _ ≤ ∑ m, v m ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair fun m _ _ => sq_nonneg _
        rw [hv_sq, hv1] at hsum_ge
        nlinarith [sq_nonneg (v k)]
      change (if k = a₀ then (1 : ℂ) else 0) = (v k : ℂ)
      simp [hk, hzero]
  · have hlt : v a₀ < 1 := lt_of_le_of_ne hv_le hv1
    let e : ι_a → ℝ := fun k => if k = a₀ then 1 else 0
    let u : ι_a → ℝ := fun k => v k - e k
    have hu_sq : ∑ k, u k ^ 2 = 2 * (1 - v a₀) := by
      have hmid : ∑ k, 2 * v k * e k = 2 * ∑ k, v k * e k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hexp : ∑ k, u k ^ 2 = ∑ k, v k ^ 2 - 2 * ∑ k, v k * e k + ∑ k, e k ^ 2 := by
        simp only [u, sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid]
      have hve : ∑ k, v k * e k = v a₀ := by
        rw [Finset.sum_eq_single a₀]
        · simp [e]
        · intro k _ hk; simp [e, hk]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      have hee : ∑ k, e k ^ 2 = 1 := by
        rw [Finset.sum_eq_single a₀]
        · simp [e]
        · intro k _ hk; simp [e, hk]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      rw [hexp, hv_sq, hve, hee]
      ring
    have hu_pos : 0 < ∑ k, u k ^ 2 := by linarith
    let H : Matrix ι_a ι_a ℝ := Matrix.of fun i j =>
      (if i = j then (1 : ℝ) else 0) - (2 / (∑ k, u k ^ 2)) * u i * u j
    have hH_symm : Hᵀ = H := by
      ext i j
      simp only [transpose_apply, H, of_apply, eq_comm]
      ring
    have hH_sq : H * H = 1 := by
      ext i j
      simp only [Matrix.mul_apply, H, of_apply, Matrix.one_apply]
      set c := 2 / (∑ k, u k ^ 2)
      have hcu : c * (∑ k, u k ^ 2) = 2 := div_mul_cancel₀ 2 hu_pos.ne'
      have hsplit : ∑ k, ((if i = k then (1 : ℝ) else 0) - c * u i * u k) *
          ((if k = j then (1 : ℝ) else 0) - c * u k * u j) =
          (if i = j then 1 else 0) - 2 * c * u i * u j +
            c ^ 2 * u i * u j * ∑ k, u k ^ 2 := by
        have h1 : ∑ k, (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
            if i = j then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h2 : ∑ k, (if i = k then (1 : ℝ) else 0) * (c * u k * u j) = c * u i * u j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h3 : ∑ k, (c * u i * u k) * (if k = j then (1 : ℝ) else 0) = c * u i * u j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        have h4 : ∑ k, (c * u i * u k) * (c * u k * u j) =
            c ^ 2 * u i * u j * ∑ k, u k ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        calc
          ∑ k, ((if i = k then (1 : ℝ) else 0) - c * u i * u k) *
              ((if k = j then (1 : ℝ) else 0) - c * u k * u j)
              = ∑ k, ((if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) -
                  (if i = k then (1 : ℝ) else 0) * (c * u k * u j) -
                  (c * u i * u k) * (if k = j then 1 else 0) +
                  (c * u i * u k) * (c * u k * u j)) :=
                Finset.sum_congr rfl fun k _ => by ring
          _ = (if i = j then 1 else 0) - c * u i * u j - c * u i * u j +
                c ^ 2 * u i * u j * ∑ k, u k ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4]
          _ = _ := by ring
      rw [hsplit]
      have hterm : c ^ 2 * u i * u j * ∑ k, u k ^ 2 = 2 * c * u i * u j := by
        calc
          c ^ 2 * u i * u j * ∑ k, u k ^ 2 = c * (c * ∑ k, u k ^ 2) * u i * u j := by ring
          _ = c * 2 * u i * u j := by rw [hcu]
          _ = 2 * c * u i * u j := by ring
      linarith
    let V : Matrix ι_a ι_a ℂ := H.map Complex.ofReal
    refine ⟨V, ?_, fun k => ?_⟩
    · have hVH : V.IsHermitian := by
        change Vᴴ = V
        ext i j
        simp only [V, conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
        exact congrArg Complex.ofReal (congr_fun (congr_fun hH_symm i) j)
      have hV2 : V * V = 1 := by
        ext i j
        have hij := congr_fun (congr_fun hH_sq i) j
        simp only [V, Matrix.mul_apply, map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
          Matrix.one_apply]
        have hmul : ∑ x, H i x * H x j = (if i = j then (1 : ℝ) else 0) := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using hij
        rw [hmul]
        by_cases h : i = j <;> simp [h]
      exact hVH.mem_unitaryGroup_of_mul_self hV2
    · simp only [V, map_apply, H, of_apply, hu_sq]
      congr 1
      have hne : 1 - v a₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hua0 : u a₀ = v a₀ - 1 := by simp [u, e]
      rw [hua0]
      by_cases hk : k = a₀
      · subst hk
        simp only [ite_true, u, e]
        field_simp [hne]
        ring
      · simp only [hk, ite_false, u, e, sub_zero]
        field_simp [hne]
        ring

end GeneralLCU

end Papers.arxiv_2410_07909
