module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11744.NumericalIntegration
public import Papers.arxiv_2407_11744.PolyApprox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3.1.1–3.2: Quantum Numerical Integration Schemes

This module formalizes Sections 3.1.1, 3.1.2, 3.1.3, and 3.2 (`main.tex:450-595`) of
Nghiem–Sukeno–Zhang–Wei (`arXiv:2407.11744`):

1. **Uniform-superposition amplitude extraction** (`main.tex:491-502`):
   `blockEncoding_uniform_diag_amplitude` and `exists_uniform_diag_amplitude`, extracting the
   average `(1 / |ι|) ∑_i d_i` of a block-encoded diagonal matrix as a quantum circuit amplitude.
2. **Rectangular rule integration** (`main.tex:450-505`): `rectangularRule_integration`
   (combining `lemma_uniformloading`, `lemma_gridpoly_scaled`, and uniform amplitude extraction)
   and `rectangularRule_1d_tendsto` (Riemann-sum convergence to `∫_{-1/2}^{1/2} f(x) dx` via
   `TauCeti.intervalIntegral.tendsto_riemannSum`).
3. **Monte Carlo integration** (`main.tex:506-549`): uniform sampling (`mc_uniform_loading_exact`,
   `mc_uniform_integration`) and importance sampling (`mc_importance_weight_blockEncoding`,
   `mc_importance_integration`).
4. **Chebyshev–Gauss quadrature** (`main.tex:551-570`): `chebyshev_angle_loading`,
   `chebyshev_nodes_blockEncoding` (via `polyApprox_cos (2 π)` and `lemma_qsvt`),
   `chebyshev_gauss_weighted_quadrature` (exact weighted quadrature via
   `Polynomial.Chebyshev.integral_eq_sumZeroes`), `chebyshev_gauss_amplitude`, and the public
   compiling Case-1 counterexample `chebyshev_unweighted_counterexample` showing that omitting the
   weight `1 / √(1 - x²)` in `main.tex:554, 566` fails for `f(x) = 1` (`2 ≠ π`).
5. **Beyond polynomial functions** (`main.tex:572-595`): `beyondPoly_1d_integration`,
   `beyondPoly_1d_tendsto` (convergence to `∫_0^1 f(x) dx` via
   `TauCeti.intervalIntegral.tendsto_riemannSum_zero_one`), and `beyondPoly_dD_integration`
   (highlighting the `d`-dimensional amplification factor `√(N^d) = N^{d/2}` on `N^d` grid points,
   cf. `main.tex:594`).
6. **Non-vacuity witnesses** (`section3_nonvacuous_witnesses`): concrete intended-domain
   instantiations for the main Section 3 theorems.
-/

public section

namespace Papers.arxiv_2407_11744

open Matrix Finset Polynomial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Helper: Polynomial Evaluation on Real Diagonal Matrices -/

/-- Evaluating a real polynomial `P` on a real diagonal matrix `diag(d)` applies `P.eval`
entrywise along the diagonal. -/
theorem aeval_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (P : ℝ[X]) :
    aeval (Matrix.diagonal fun i ↦ (d i : ℂ)) P =
      Matrix.diagonal fun i ↦ ((P.eval (d i) : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext i j
    simp only [Matrix.add_apply, diagonal_apply, eval_add, Complex.ofReal_add]
    split_ifs <;> simp
  | monomial n a =>
    have hpow : ∀ m : ℕ, (Matrix.diagonal fun i : ι ↦ (d i : ℂ)) ^ m =
        Matrix.diagonal fun i : ι ↦ ((d i : ℂ) ^ m) := fun m ↦ by
      induction m with
      | zero => ext i j; simp [Matrix.one_apply, diagonal_apply]
      | succ m ih =>
        rw [pow_succ, ih, diagonal_mul_diagonal]
        ext i j; simp only [diagonal_apply, pow_succ]
    ext i j
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hpow,
      Matrix.smul_apply, diagonal_apply, eval_monomial, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_pow]
    split_ifs <;> simp

/-! ### Uniform-Superposition / Hadamard-Sandwich Amplitude Extraction (`main.tex:491-502`) -/

/-- **Uniform-superposition amplitude extraction** (`main.tex:491-502`):
given an `(α, ε)`-block-encoding `U_A` of `diag(d)` and a unitary `U_H ∈ U(ι)` whose column `i₀`
is the uniform superposition `(1 / √|ι|)` (e.g. `H^{⊗ log M}`), the `(z₀, i₀)`-amplitude of
`(I ⊗ U_Hᴴ) · U_A · (I ⊗ U_H)` estimates `(1 / (α |ι|)) ∑_i d_i`, i.e., `α` times that amplitude
is within `ε` of the grid average `(1 / |ι|) ∑_i d_i`. -/
theorem blockEncoding_uniform_diag_amplitude {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    {z₀ : κ} (i₀ : ι) {α ε : ℝ} {d : ι → ℂ}
    {U_A : Matrix (κ × ι) (κ × ι) ℂ} (hU_A : IsBlockEncoding z₀ α ε (Matrix.diagonal d) U_A)
    {U_H : Matrix ι ι ℂ}
    (hcol : ∀ i : ι, U_H i i₀ = (((Real.sqrt (Fintype.card ι) : ℝ)⁻¹ : ℝ) : ℂ)) :
    ‖(α : ℂ) * ((((1 : Matrix κ κ ℂ) ⊗ₖ U_Hᴴ) * U_A * ((1 : Matrix κ κ ℂ) ⊗ₖ U_H))
          (z₀, i₀) (z₀, i₀)) -
        ((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ i : ι, d i‖ ≤ ε := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hcard_rpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard_pos
  set u : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (fun _ : ι ↦ (((Real.sqrt (Fintype.card ι) : ℝ)⁻¹ : ℝ) : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : ι, ‖u.ofLp j‖ ^ 2 = ((Fintype.card ι : ℝ))⁻¹ := fun j ↦ by
        simp only [u, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt hcard_rpos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hcard_rpos)
    nlinarith [norm_nonneg u]
  set M : Matrix ι ι ℂ := topLeftBlock z₀ U_A
  have hamp_eq :
      (((1 : Matrix κ κ ℂ) ⊗ₖ U_Hᴴ) * U_A * ((1 : Matrix κ κ ℂ) ⊗ₖ U_H)) (z₀, i₀) (z₀, i₀) =
      inner ℂ u (toEuclideanCLM (𝕜 := ℂ) M u) := by
    have hmul :
        (((1 : Matrix κ κ ℂ) ⊗ₖ U_Hᴴ) * U_A * ((1 : Matrix κ κ ℂ) ⊗ₖ U_H)) (z₀, i₀) (z₀, i₀) =
        ∑ i : ι, ∑ j : ι, star (U_H i i₀) * M i j * U_H j i₀ := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        conjTranspose_apply, topLeftBlock_apply, M]
      rw [Finset.sum_eq_single z₀]
      · simp only [↓reduceIte, one_mul]
        have hinner : ∀ j : ι,
            ∑ a : κ, ∑ i : ι, (if z₀ = a then 1 else 0) * star (U_H i i₀) * U_A (a, i) (z₀, j) =
            ∑ i : ι, star (U_H i i₀) * U_A (z₀, i) (z₀, j) := fun j ↦ by
          rw [Finset.sum_eq_single z₀]
          · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun i _ ↦ by simp [Ne.symm ha]
          · simp
        simp_rw [hinner, Finset.sum_mul]
        rw [Finset.sum_comm]
      · intro b _ hb
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hb]
      · simp
    rw [hmul, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hcol, u, Complex.star_def, Complex.conj_ofReal]
    ring
  have hdiag_eq :
      ((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ i : ι, d i =
      inner ℂ u (toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d) u) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, mulVec_diagonal]
    simp only [u, Complex.conj_ofReal]
    have hsq : (((Real.sqrt (Fintype.card ι) : ℝ)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card ι) : ℝ)⁻¹ : ℝ) : ℂ) = ((Fintype.card ι : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hcard_rpos.le, Complex.ofReal_inv]
    linear_combination -(d i) * hsq
  have herr := ((isBlockEncoding_iff _ _ _ _ _).mp hU_A).2
  rw [hamp_eq, hdiag_eq, ← inner_smul_right, ← inner_sub_right]
  have hclm_sub : (α : ℂ) • toEuclideanCLM (𝕜 := ℂ) M u -
      toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d) u =
      toEuclideanCLM (𝕜 := ℂ) ((α : ℂ) • M - Matrix.diagonal d) u := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM, smul_mulVec]
  rw [hclm_sub]
  calc ‖inner ℂ u (toEuclideanCLM (𝕜 := ℂ) ((α : ℂ) • M - Matrix.diagonal d) u)‖
      ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℂ) ((α : ℂ) • M - Matrix.diagonal d) u‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖toEuclideanCLM (𝕜 := ℂ) ((α : ℂ) • M - Matrix.diagonal d)‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖(α : ℂ) • M - Matrix.diagonal d‖ := by
        rw [hu_norm, mul_one, one_mul, Matrix.cstar_norm_def]
    _ = ‖Matrix.diagonal d - (α : ℂ) • M‖ := norm_sub_rev _ _
    _ ≤ ε := herr

/-- Existence of a uniform-superposition amplitude-extraction unitary `U_H ∈ U(ι)` for any
nonempty finite grid `ι` (`main.tex:491-502`). -/
theorem exists_uniform_diag_amplitude {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    {z₀ : κ} (i₀ : ι) {α ε : ℝ} {d : ι → ℂ}
    {U_A : Matrix (κ × ι) (κ × ι) ℂ} (hU_A : IsBlockEncoding z₀ α ε (Matrix.diagonal d) U_A) :
    ∃ U_H : Matrix ι ι ℂ, U_H ∈ unitaryGroup ι ℂ ∧
      ‖(α : ℂ) * ((((1 : Matrix κ κ ℂ) ⊗ₖ U_Hᴴ) * U_A * ((1 : Matrix κ κ ℂ) ⊗ₖ U_H))
            (z₀, i₀) (z₀, i₀)) -
          ((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ i : ι, d i‖ ≤ ε := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hcard_rpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard_pos
  let u : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (fun _ : ι ↦ (((Real.sqrt (Fintype.card ι) : ℝ)⁻¹ : ℝ) : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : ι, ‖u.ofLp j‖ ^ 2 = ((Fintype.card ι : ℝ))⁻¹ := fun j ↦ by
        simp only [u, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt hcard_rpos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hcard_rpos)
    nlinarith [norm_nonneg u]
  obtain ⟨U_H, hUH_unit, hUH_col⟩ := exists_unitary_col_eq i₀ hu_norm
  exact ⟨U_H, hUH_unit, blockEncoding_uniform_diag_amplitude i₀ hU_A hUH_col⟩

/-! ### Section 3.1.1: Integration According to the Rectangular Rule (`main.tex:450-505`) -/

/-- **Quantum Rectangular-Rule Integration on `(-1/2, 1/2)^d`** (`main.tex:450-505`):
for any dimension `d`, grid resolution `N ≥ 2`, precision `ε ∈ (0, 1 / 2)`, and nonzero
multivariate polynomial `f : MvPolynomial (Fin d) ℝ`, combining `lemma_uniformloading`,
`lemma_gridpoly_scaled`, and uniform amplitude extraction constructs a unitary circuit whose
rescaled amplitude estimates the `d`-dimensional rectangular-rule sum
`(1 / N^d) ∑_{j ∈ {0,...,N-1}^d} f((j₁ - N/2)/N, ..., (j_d - N/2)/N)` within
`‖f‖₁ · deg(f) · ε`. -/
theorem rectangularRule_integration {d N : ℕ} (hN : 2 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f : MvPolynomial (Fin d) ℝ} (hf : f ≠ 0) :
    have : NeZero N := ⟨by omega⟩
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (z₀ : κ)
      (U_circ : Matrix (κ × (Fin d → Fin N)) (κ × (Fin d → Fin N)) ℂ),
      U_circ ∈ unitaryGroup (κ × (Fin d → Fin N)) ℂ ∧
      ‖(polyL1Norm f : ℂ) * U_circ (z₀, fun _ ↦ 0) (z₀, fun _ ↦ 0) -
          (((N ^ d : ℕ) : ℝ)⁻¹ : ℂ) * ∑ idx : Fin d → Fin N,
            ((MvPolynomial.eval (fun r ↦ uniformGridPt N (idx r)) f : ℝ) : ℂ)‖ ≤
        polyL1Norm f * ((f.totalDegree : ℝ) * ε) := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : 0 < N := by omega
  obtain ⟨W_1d, deg_amp, Ψ_amp, _, _, hU_1d⟩ := lemma_uniformloading hN hε0 hε1
  let κ₀ := Bool × ((Bool × Fin N) × Bool)
  let : Fintype κ₀ := inferInstanceAs (Fintype (Bool × ((Bool × Fin N) × Bool)))
  let : DecidableEq κ₀ := inferInstanceAs (DecidableEq (Bool × ((Bool × Fin N) × Bool)))
  let z_1d : κ₀ := (false, ((false, (0 : Fin N)), false))
  let U_1d : Matrix (κ₀ × Fin N) (κ₀ × Fin N) ℂ :=
    qsvtRealUnitary ((false, (0 : Fin N)), false) W_1d deg_amp Ψ_amp
  have hx : ∀ (_ : Fin d) (j : Fin N), |uniformGridPt N j| ≤ 1 := fun _ j ↦
    (uniformGridMatrix_entry_abs_le_half hNpos j).trans (by norm_num)
  have hU_all : ∀ _ : Fin d,
      IsBlockEncoding z_1d 1 ε (Matrix.diagonal fun j ↦ (uniformGridPt N j : ℂ)) U_1d :=
    fun _ ↦ by rwa [← uniformGridMatrix_eq_diagonal]
  obtain ⟨μ₀, W_grid, hW_grid⟩ := lemma_gridpoly_scaled (le_of_lt hε0) hx hU_all hf
  rw [gridPolyMatrix_eq_diagonal] at hW_grid
  obtain ⟨U_H, hUH_unit, hamp⟩ :=
    exists_uniform_diag_amplitude (fun _ : Fin d ↦ (0 : Fin N)) hW_grid
  let κ_tot := f.support × (Fin d → IterAnc κ₀ f.totalDegree)
  let z_tot : κ_tot := (μ₀, fun _ ↦ paddedAncZero z_1d f.totalDegree)
  let U_circ : Matrix (κ_tot × (Fin d → Fin N)) (κ_tot × (Fin d → Fin N)) ℂ :=
    ((1 : Matrix κ_tot κ_tot ℂ) ⊗ₖ U_Hᴴ) * W_grid * ((1 : Matrix κ_tot κ_tot ℂ) ⊗ₖ U_H)
  have hW_unit : W_grid ∈ unitaryGroup (κ_tot × (Fin d → Fin N)) ℂ :=
    ((isBlockEncoding_iff _ _ _ _ _).mp hW_grid).1
  have hcirc_unit : U_circ ∈ unitaryGroup (κ_tot × (Fin d → Fin N)) ℂ :=
    mul_mem (mul_mem (kronecker_mem_unitary (one_mem _) (conjTranspose_mem_unitaryGroup hUH_unit))
      hW_unit) (kronecker_mem_unitary (one_mem _) hUH_unit)
  refine ⟨κ_tot, inferInstance, inferInstance, z_tot, U_circ, hcirc_unit, ?_⟩
  have hcard : Fintype.card (Fin d → Fin N) = N ^ d := by simp
  simpa only [hcard] using hamp

/-- **1D Rectangular-Rule Convergence on `[-1/2, 1/2]`** (`main.tex:457, 491`):
for any function `f : ℝ → ℝ` continuous on `[-1/2, 1/2]`, the uniform rectangular-rule Riemann sums
evaluated at `uniformGridPt (N + 1)` converge to `∫ x in (-1/2)..(1/2), f x` as `N → ∞`
(via `TauCeti.intervalIntegral.tendsto_riemannSum`). -/
theorem rectangularRule_1d_tendsto {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℝ)⁻¹) * ∑ j : Fin (N + 1), f (((j : ℝ) - (N + 1 : ℝ) / 2) / (N + 1)))
      Filter.atTop (nhds (∫ x in (-1 / 2 : ℝ)..(1 / 2), f x)) := by
  have huIcc : Set.uIcc (-1 / 2 : ℝ) (1 / 2) = Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    Set.uIcc_of_le (by norm_num)
  have ht := TauCeti.intervalIntegral.tendsto_riemannSum (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by rwa [huIcc])
  refine ht.congr fun N ↦ ?_
  have hlen : ((1 / 2 : ℝ) - (-1 / 2 : ℝ)) / (N + 1 : ℝ) = (N + 1 : ℝ)⁻¹ := by ring
  rw [smul_eq_mul, hlen]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (((k : ℝ) - (N + 1 : ℝ) / 2) / (N + 1)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
  have hNpos : (N + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hNpos]
  ring

/-! ### Section 3.1.2: Monte Carlo Integration (`main.tex:506-549`) -/

/-- Sample `ℓ²`-norm `√(∑_{i=0}^{M-1} x'_i²)` used in Monte Carlo normalization (`main.tex:515`). -/
noncomputable def mcNormFactor {M : ℕ} (x' : Fin M → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin M, (x' i) ^ 2)

/-- **Uniform Monte Carlo pre-amplification loading** (`main.tex:515-523`):
given `M ≥ 1` sample points `x' : Fin M → ℝ` with `∑ i, x'_i² > 0`, amplitude encoding +
`lemma_diagonal_fin` prepares an exact block encoding of `(1 / √(∑ x'_j²)) · diag(x')`. -/
theorem mc_uniform_loading_exact {M : ℕ} [NeZero M] {x' : Fin M → ℝ}
    (hx_pos : 0 < ∑ i : Fin M, (x' i) ^ 2) :
    ∃ U : Matrix (Fin M) (Fin M) ℂ,
      U ∈ unitaryGroup (Fin M) ℂ ∧
      IsExactBlockEncoding (0 : Fin M)
        (((mcNormFactor x' : ℝ)⁻¹ : ℂ) • Matrix.diagonal fun i ↦ (x' i : ℂ))
        (diagonalBlockEncodingFin U) := by
  have hSsq : (mcNormFactor x') ^ 2 = ∑ i : Fin M, (x' i) ^ 2 := Real.sq_sqrt hx_pos.le
  let v : EuclideanSpace ℂ (Fin M) :=
    WithLp.toLp 2 (fun i : Fin M ↦ (((x' i / mcNormFactor x' : ℝ)) : ℂ))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin M, ‖v.ofLp i‖ ^ 2 = (x' i) ^ 2 / (mcNormFactor x') ^ 2 := fun i ↦ by
        simp only [v, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      simp_rw [hterm, ← Finset.sum_div, hSsq]
      exact div_self (ne_of_gt hx_pos)
    nlinarith [norm_nonneg v]
  obtain ⟨U, hU_unit, hU_col⟩ := exists_unitary_col_eq (0 : Fin M) hv_norm
  refine ⟨U, hU_unit, ?_⟩
  have hdiag := lemma_diagonal_fin hU_unit
  have heq : Matrix.diagonal (fun i : Fin M ↦ U i 0) =
      ((mcNormFactor x' : ℝ)⁻¹ : ℂ) • Matrix.diagonal (fun i ↦ (x' i : ℂ)) := by
    ext i j
    simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [hU_col i]
      simp only [v]
      push_cast
      ring
    · ring
  rwa [heq] at hdiag

/-- **Uniform Monte Carlo Quantum Integration** (`main.tex:513-525`):
given `M ≥ 1` sample points `x' : Fin M → ℝ` in `[-1/2, 1/2]` with `S = mcNormFactor x' > 1`,
amplification error `ε ∈ (0, 1 / 2)`, and a real polynomial `P : ℝ[X]` of degree `≤ deg` with
`|P(t)| ≤ 1 / 2` on `[-1, 1]`, combining `mc_uniform_loading_exact`, `lemma_amp_amp`
(`γ = S ≤ √M / 2`, `δ = 1 / 4`), `lemma_qsvt`, and uniform amplitude extraction constructs a
unitary circuit whose amplitude estimates `(1 / M) ∑_{i=0}^{M-1} P(x'_i)` within `4 deg √ε`,
using QSVT amplification degree `d_amp ≤ 4800 S log(32 S / ε) + 21` (`O(√M log(M / ε))`). -/
theorem mc_uniform_integration {M : ℕ} [NeZero M] {x' : Fin M → ℝ}
    (hx_bdd : ∀ i : Fin M, |x' i| ≤ 1 / 2) (hS : 1 < mcNormFactor x')
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {deg : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ deg)
    (hPbdd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ 1 / 2) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (z₀ : κ)
      (d_amp : ℕ) (U_circ : Matrix (κ × Fin M) (κ × Fin M) ℂ),
      Odd d_amp ∧
      (d_amp : ℝ) ≤ 4800 * mcNormFactor x' * Real.log (32 * mcNormFactor x' / ε) + 21 ∧
      U_circ ∈ unitaryGroup (κ × Fin M) ℂ ∧
      ‖U_circ (z₀, 0) (z₀, 0) -
          ((M : ℝ)⁻¹ : ℂ) * ∑ i : Fin M, ((P.eval (x' i) : ℝ) : ℂ)‖ ≤
        4 * (deg : ℝ) * Real.sqrt ε := by
  have hS_pos : 0 < mcNormFactor x' := by linarith
  have hx_pos : 0 < ∑ i : Fin M, (x' i) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : mcNormFactor x' = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  obtain ⟨U_x, _, hUx_exact⟩ := mc_uniform_loading_exact hx_pos
  have hDiagNorm : ‖Matrix.diagonal fun i : Fin M ↦ (x' i : ℂ)‖ ≤ 1 / 2 :=
    l2_opNorm_diagonal_le _ (by norm_num) fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx_bdd i
  have hAnorm : ‖((mcNormFactor x' : ℝ)⁻¹ : ℂ) • Matrix.diagonal fun i : Fin M ↦ (x' i : ℂ)‖ ≤
      (1 - (1 / 4 : ℝ)) / mcNormFactor x' := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    calc (mcNormFactor x')⁻¹ * ‖Matrix.diagonal fun i : Fin M ↦ (x' i : ℂ)‖
        ≤ (mcNormFactor x')⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hDiagNorm (inv_nonneg.mpr hS_pos.le)
      _ ≤ (1 - 1 / 4) / mcNormFactor x' := by
          rw [show (1 - (1 / 4 : ℝ)) / mcNormFactor x' = (mcNormFactor x')⁻¹ * (1 - 1 / 4) by ring]
          exact mul_le_mul_of_nonneg_left (by norm_num) (inv_nonneg.mpr hS_pos.le)
  obtain ⟨d_amp, Ψ_amp, hd_odd, hd_le, hamp⟩ :=
    lemma_amp_amp hS (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      hε0 hε1 hAnorm hUx_exact
  have hscale : ((mcNormFactor x' : ℂ) •
      (((mcNormFactor x' : ℝ)⁻¹ : ℂ) • Matrix.diagonal fun i : Fin M ↦ (x' i : ℂ))) =
      Matrix.diagonal fun i : Fin M ↦ (x' i : ℂ) := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hS_pos)), one_smul]
  rw [hscale] at hamp
  -- Apply lemma_qsvt (α = 1) to diagonal Hermitian matrix diag(x')
  have hHerm : (Matrix.diagonal fun i : Fin M ↦ (x' i : ℂ)).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  obtain ⟨U_P, hU_P⟩ := lemma_qsvt (α := 1) zero_lt_one hHerm (hDiagNorm.trans (by norm_num))
    hamp hdeg hPbdd
  rw [Complex.ofReal_one, inv_one, one_smul, div_one, aeval_diagonal_real] at hU_P
  obtain ⟨U_H, hUH_unit, hUH_amp⟩ := exists_uniform_diag_amplitude (0 : Fin M) hU_P
  let κ_tot := Bool × (Bool × (Bool × Fin M))
  let z_tot : κ_tot := (false, (false, (false, 0)))
  let U_circ : Matrix (κ_tot × Fin M) (κ_tot × Fin M) ℂ :=
    ((1 : Matrix κ_tot κ_tot ℂ) ⊗ₖ U_Hᴴ) * U_P * ((1 : Matrix κ_tot κ_tot ℂ) ⊗ₖ U_H)
  have hUP_unit : U_P ∈ unitaryGroup (κ_tot × Fin M) ℂ :=
    ((isBlockEncoding_iff _ _ _ _ _).mp hU_P).1
  have hcirc_unit : U_circ ∈ unitaryGroup (κ_tot × Fin M) ℂ :=
    mul_mem (mul_mem (kronecker_mem_unitary (one_mem _) (conjTranspose_mem_unitaryGroup hUH_unit))
      hUP_unit) (kronecker_mem_unitary (one_mem _) hUH_unit)
  refine ⟨κ_tot, inferInstance, inferInstance, z_tot, d_amp, U_circ, hd_odd, ?_, hcirc_unit, ?_⟩
  · have h4800 : 1200 * (mcNormFactor x' / (1 / 4 : ℝ)) * Real.log (32 * mcNormFactor x' / ε) + 21 =
        4800 * mcNormFactor x' * Real.log (32 * mcNormFactor x' / ε) + 21 := by ring
    linarith
  · simpa only [Complex.ofReal_one, one_mul, Fintype.card_fin] using hUH_amp

/-- Importance-sampling normalization factor `γ = (√(∑_{i=0}^{M-1} (1 / g(x'_i))²))⁻¹`
(`main.tex:535`). -/
noncomputable def impGamma {M : ℕ} (g : Fin M → ℝ) : ℝ :=
  (Real.sqrt (∑ i : Fin M, (1 / g i) ^ 2))⁻¹

/-- **Importance-sampling weight block encoding** (`main.tex:535-537`):
given positive density values `g : Fin M → ℝ` (`M ≥ 1`), constructs an exact block encoding of
`B = diag(γ / g(x'_i))` via `exists_unitary_col_eq` and `lemma_diagonal_fin`. -/
theorem mc_importance_weight_blockEncoding {M : ℕ} [NeZero M] {g : Fin M → ℝ}
    (hg : ∀ i : Fin M, 0 < g i) :
    ∃ U_B : Matrix (Fin M) (Fin M) ℂ,
      U_B ∈ unitaryGroup (Fin M) ℂ ∧
      IsExactBlockEncoding (0 : Fin M)
        (Matrix.diagonal fun i : Fin M ↦ (((impGamma g / g i : ℝ)) : ℂ))
        (diagonalBlockEncodingFin U_B) := by
  have hsum_pos : 0 < ∑ i : Fin M, (1 / g i) ^ 2 := by
    have h0 : 0 < (1 / g 0) ^ 2 := by have := hg 0; positivity
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun i : Fin M ↦ (1 / g i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  have hsq_pos : 0 < Real.sqrt (∑ i : Fin M, (1 / g i) ^ 2) := Real.sqrt_pos.mpr hsum_pos
  let v : EuclideanSpace ℂ (Fin M) :=
    WithLp.toLp 2 (fun i : Fin M ↦ (((impGamma g / g i : ℝ)) : ℂ))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin M,
          ‖v.ofLp i‖ ^ 2 = (impGamma g) ^ 2 * (1 / g i) ^ 2 := fun i ↦ by
        simp only [v, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_div]
        ring
      simp_rw [hterm, ← Finset.mul_sum, impGamma, inv_pow, Real.sq_sqrt hsum_pos.le]
      exact inv_mul_cancel₀ (ne_of_gt hsum_pos)
    nlinarith [norm_nonneg v]
  obtain ⟨U_B, hUB_unit, hUB_col⟩ := exists_unitary_col_eq (0 : Fin M) hv_norm
  refine ⟨U_B, hUB_unit, ?_⟩
  have hdiag := lemma_diagonal_fin hUB_unit
  have heq : Matrix.diagonal (fun i : Fin M ↦ U_B i 0) =
      Matrix.diagonal (fun i : Fin M ↦ (((impGamma g / g i : ℝ)) : ℂ)) := by
    ext i j; simp only [diagonal_apply, hUB_col i, v]
  rwa [heq] at hdiag

/-- **Importance-Sampling Monte Carlo Quantum Integration** (`main.tex:538-544`):
given a `(1, ε)`-block-encoding `U_fA` of `diag(f(x'_i))` (`|f(x'_i)| ≤ 1`) and positive density
values `g(x'_i) > 0`, multiplying by the exact importance-weight block encoding `B = diag(γ / g_i)`
via `lemma_product` and extracting the uniform amplitude estimates `(γ / M) ∑_{i=0}^{M-1} f_i / g_i`
within `ε` (`main.tex:543`). -/
theorem mc_importance_integration {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : ℕ} [NeZero M] {z₀ : κ} {ε : ℝ}
    {fval g : Fin M → ℝ} (hg : ∀ i : Fin M, 0 < g i)
    {U_fA : Matrix (κ × Fin M) (κ × Fin M) ℂ}
    (hU_fA : IsBlockEncoding z₀ 1 ε (Matrix.diagonal fun i ↦ (fval i : ℂ)) U_fA) :
    ∃ (U_B : Matrix (Fin M) (Fin M) ℂ) (U_H : Matrix (Fin M) (Fin M) ℂ),
      U_B ∈ unitaryGroup (Fin M) ℂ ∧ U_H ∈ unitaryGroup (Fin M) ℂ ∧
      ‖((((1 : Matrix (κ × Fin M) (κ × Fin M) ℂ) ⊗ₖ U_Hᴴ) *
            productBlockEncoding U_fA (diagonalBlockEncodingFin U_B) *
            ((1 : Matrix (κ × Fin M) (κ × Fin M) ℂ) ⊗ₖ U_H)) ((z₀, 0), 0) ((z₀, 0), 0)) -
          (((impGamma g / (M : ℝ) : ℝ)) : ℂ) *
            ∑ i : Fin M, (((fval i / g i : ℝ)) : ℂ)‖ ≤ ε := by
  obtain ⟨U_B, hUB_unit, hUB_exact⟩ := mc_importance_weight_blockEncoding hg
  have hUB_be : IsBlockEncoding (0 : Fin M) 1 0
      (Matrix.diagonal fun i : Fin M ↦ (((impGamma g / g i : ℝ)) : ℂ))
      (diagonalBlockEncodingFin U_B) := by
    have h := (isExactBlockEncoding_iff _ _ _).mp hUB_exact
    exact (isBlockEncoding_iff _ _ _ _ _).mpr ⟨h.1, by simp [h.2]⟩
  have hprod := lemma_product (α₁ := 1) (α₂ := 1) zero_le_one hU_fA hUB_be
  have hprod' : IsBlockEncoding (z₀, (0 : Fin M)) 1 ε
      (Matrix.diagonal fun i : Fin M ↦ (fval i : ℂ) * (((impGamma g / g i : ℝ)) : ℂ))
      (productBlockEncoding U_fA (diagonalBlockEncodingFin U_B)) := by
    rw [diagonal_mul_diagonal] at hprod
    simpa only [one_mul, mul_zero, zero_add] using hprod
  obtain ⟨U_H, hUH_unit, hamp⟩ := exists_uniform_diag_amplitude (0 : Fin M) hprod'
  refine ⟨U_B, U_H, hUB_unit, hUH_unit, ?_⟩
  have hsum_eq :
      ((Fintype.card (Fin M) : ℝ)⁻¹ : ℂ) *
        ∑ i : Fin M, (fval i : ℂ) * (((impGamma g / g i : ℝ)) : ℂ) =
      (((impGamma g / (M : ℝ) : ℝ)) : ℂ) *
        ∑ i : Fin M, (((fval i / g i : ℝ)) : ℂ) := by
    simp only [Fintype.card_fin, Finset.mul_sum, Complex.ofReal_div]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [Complex.ofReal_one, one_mul, hsum_eq] using hamp

/-! ### Section 3.1.3: Chebyshev–Gauss Quadrature (`main.tex:551-570`) -/

/-- `i`-th root `x_i = cos((2i + 1) π / (2n))` of the `n`-th Chebyshev polynomial
(`main.tex:556`). -/
noncomputable def chebyshevNode (n : ℕ) (i : Fin n) : ℝ :=
  Real.cos (((2 * (i : ℝ) + 1) / (2 * (n : ℝ))) * Real.pi)

/-- Scaled angle coordinate `(2i + 1) / (4n)` loaded by the controlled rotation in
`main.tex:558`. -/
noncomputable def chebyshevAngle (n : ℕ) (i : Fin n) : ℝ :=
  (2 * (i : ℝ) + 1) / (4 * (n : ℝ))

theorem chebyshevAngle_abs_le_half {n : ℕ} (hn : 0 < n) (i : Fin n) :
    |chebyshevAngle n i| ≤ 1 / 2 := by
  unfold chebyshevAngle
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi_lt : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith

/-- **Chebyshev angle loading** (`main.tex:558-560`):
for `n ≥ 2` and `ε ∈ (0, 1 / 2)`, controlled rotation + `lemma_amp_amp` (`γ = √n`, `δ = 1 / 4`)
produces a `(1, ε)`-block-encoding of `diag((2i + 1) / (4n))` with QSVT degree
`≤ 4800 √n log(32 √n / ε) + 21`. -/
theorem chebyshev_angle_loading {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    have : NeZero n := ⟨by omega⟩
    ∃ (W : Matrix (((Bool × Fin n) × Bool) × Fin n) (((Bool × Fin n) × Bool) × Fin n) ℂ)
      (d : ℕ) (Ψ : Fin (d + 1) → ℝ),
      Odd d ∧
      (d : ℝ) ≤ 4800 * Real.sqrt (n : ℝ) * Real.log (32 * Real.sqrt (n : ℝ) / ε) + 21 ∧
      IsBlockEncoding (false, ((false, (0 : Fin n)), false)) 1 ε
        (Matrix.diagonal fun i : Fin n ↦ (chebyshevAngle n i : ℂ))
        (qsvtRealUnitary ((false, (0 : Fin n)), false) W d Ψ) := by
  have : NeZero n := ⟨by omega⟩
  have hnpos : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ : 1 < Real.sqrt (n : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hγ_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hf : ∀ i : Fin n, |chebyshevAngle n i| ≤ 1 := fun i ↦
    (chebyshevAngle_abs_le_half hnpos i).trans (by norm_num)
  obtain ⟨W, hW⟩ := controlledRot_diagBlockEncoding_exact (0 : Fin n) hf
  rw [Fintype.card_fin] at hW
  have hAnorm : ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) •
      Matrix.diagonal (fun i : Fin n ↦ (chebyshevAngle n i : ℂ))‖ ≤
      (1 - (1 / 4 : ℝ)) / Real.sqrt (n : ℝ) := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    have hdiag : ‖Matrix.diagonal fun i : Fin n ↦ (chebyshevAngle n i : ℂ)‖ ≤ 1 / 2 :=
      l2_opNorm_diagonal_le _ (by norm_num) fun i ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact chebyshevAngle_abs_le_half hnpos i
    calc (Real.sqrt (n : ℝ))⁻¹ * ‖Matrix.diagonal fun i : Fin n ↦ (chebyshevAngle n i : ℂ)‖
        ≤ (Real.sqrt (n : ℝ))⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr hγ_pos.le)
      _ ≤ (1 - 1 / 4) / Real.sqrt (n : ℝ) := by
          rw [show (1 - (1 / 4 : ℝ)) / Real.sqrt (n : ℝ) =
              (Real.sqrt (n : ℝ))⁻¹ * (1 - 1 / 4) by ring]
          exact mul_le_mul_of_nonneg_left (by norm_num) (inv_nonneg.mpr hγ_pos.le)
  obtain ⟨d, Ψ, hd_odd, hd_le, hamp⟩ :=
    lemma_amp_amp hγ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      hε0 hε1 hAnorm hW
  have hscale : ((Real.sqrt (n : ℝ) : ℂ) • (((Real.sqrt (n : ℝ))⁻¹ : ℂ) •
      Matrix.diagonal fun i : Fin n ↦ (chebyshevAngle n i : ℂ))) =
      Matrix.diagonal fun i : Fin n ↦ (chebyshevAngle n i : ℂ) := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hγ_pos)), one_smul]
  rw [hscale] at hamp
  refine ⟨W, d, Ψ, hd_odd, ?_, hamp⟩
  have h4800 :
      1200 * (Real.sqrt (n : ℝ) / (1 / 4 : ℝ)) * Real.log (32 * Real.sqrt (n : ℝ) / ε) + 21 =
      4800 * Real.sqrt (n : ℝ) * Real.log (32 * Real.sqrt (n : ℝ) / ε) + 21 := by ring
  linarith

/-- **Chebyshev node block encoding via cosine QSVT** (`main.tex:562`):
given a `(1, ε₁)`-block-encoding of `diag((2i + 1) / (4n))` and `ε₂ ∈ (0, 1 / 2]`, applying
`polyApprox_cos (2 π)` (scaled by `1 / 4` so `|Q| ≤ 1 / 2`) and `lemma_qsvt` yields a
`(4, 16 d_cos √ε₁ + ε₂)`-block-encoding of `diag(cos((2i + 1) π / (2n)))` with
`d_cos = 2 (⌈(6 π + log(1 / ε₂)) / 2⌉₊ + 1)` (`O(log(1 / ε₂))`). -/
theorem chebyshev_nodes_blockEncoding {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} (hn : 0 < n) {z₀ : κ} {ε₁ ε₂ : ℝ} (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1 / 2)
    {U_ang : Matrix (κ × Fin n) (κ × Fin n) ℂ}
    (hU_ang : IsBlockEncoding z₀ 1 ε₁
      (Matrix.diagonal fun i : Fin n ↦ (chebyshevAngle n i : ℂ)) U_ang) :
    let d_cos := 2 * (⌈(3 * |2 * Real.pi| + Real.log (1 / ε₂)) / 2⌉₊ + 1)
    ∃ U_nodes : Matrix ((Bool × (Bool × κ)) × Fin n) ((Bool × (Bool × κ)) × Fin n) ℂ,
      IsBlockEncoding (false, (false, z₀)) 4
        (16 * (d_cos : ℝ) * Real.sqrt ε₁ + ε₂)
        (Matrix.diagonal fun i : Fin n ↦ (chebyshevNode n i : ℂ)) U_nodes := by
  intro d_cos
  obtain ⟨Q, _, hQ_deg, hQ_approx⟩ := polyApprox_cos (2 * Real.pi) hε₂0 hε₂1
  let Qs : ℝ[X] := C (1 / 4 : ℝ) * Q
  have hQs_deg : Qs.natDegree ≤ d_cos :=
    (Polynomial.natDegree_C_mul_le _ _).trans hQ_deg
  have hQs_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Qs.eval x| ≤ 1 / 2 := fun x hx ↦ by
    simp only [Qs, eval_mul, eval_C, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hcos_bdd : |Real.cos (2 * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    have hQx : |Q.eval x| ≤ 1 + ε₂ := by
      have h1 := hQ_approx x hx
      rw [abs_le] at h1 hcos_bdd ⊢
      constructor <;> linarith
    linarith
  have hHerm : (Matrix.diagonal fun i : Fin n ↦ (chebyshevAngle n i : ℂ)).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hNorm : ‖Matrix.diagonal fun i : Fin n ↦ (chebyshevAngle n i : ℂ)‖ ≤ 1 :=
    l2_opNorm_diagonal_le _ zero_le_one fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (chebyshevAngle_abs_le_half hn i).trans (by norm_num)
  obtain ⟨U_nodes, hU_qsvt⟩ := lemma_qsvt (α := 1) zero_lt_one hHerm hNorm hU_ang hQs_deg hQs_bdd
  rw [Complex.ofReal_one, inv_one, one_smul, div_one, aeval_diagonal_real] at hU_qsvt
  rw [isBlockEncoding_iff] at hU_qsvt
  refine ⟨U_nodes, (isBlockEncoding_iff _ _ _ _ _).mpr ⟨hU_qsvt.1, ?_⟩⟩
  set M_qsvt : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i : Fin n ↦ ((Qs.eval (chebyshevAngle n i) : ℝ) : ℂ)
  set M_nodes : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i : Fin n ↦ (chebyshevNode n i : ℂ)
  have happrox_mat : ‖M_nodes - (4 : ℂ) • M_qsvt‖ ≤ ε₂ := by
    have hdiff : M_nodes - (4 : ℂ) • M_qsvt =
        Matrix.diagonal fun i : Fin n ↦
          ((chebyshevNode n i - Q.eval (chebyshevAngle n i) : ℝ) : ℂ) := by
      ext i j
      simp only [M_nodes, M_qsvt, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul,
        Qs, eval_mul, eval_C]
      split_ifs <;> push_cast <;> ring
    rw [hdiff]
    refine l2_opNorm_diagonal_le _ hε₂0.le fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hang_mem : chebyshevAngle n i ∈ Set.Icc (-1 : ℝ) 1 := by
      have := (chebyshevAngle_abs_le_half hn i).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact abs_le.mp this
    have hcos_eq : Real.cos (2 * Real.pi * chebyshevAngle n i) = chebyshevNode n i := by
      unfold chebyshevAngle chebyshevNode
      congr 1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
      field_simp [hn_ne]; ring
    rw [← hcos_eq]
    exact hQ_approx (chebyshevAngle n i) hang_mem
  have hsplit : M_nodes - (4 : ℂ) • topLeftBlock (false, (false, z₀)) U_nodes =
      (M_nodes - (4 : ℂ) • M_qsvt) +
        (4 : ℂ) • (M_qsvt - (1 : ℂ) • topLeftBlock (false, (false, z₀)) U_nodes) := by
    simp only [one_smul, smul_sub]; abel
  calc ‖M_nodes - (4 : ℂ) • topLeftBlock (false, (false, z₀)) U_nodes‖
      ≤ ‖M_nodes - (4 : ℂ) • M_qsvt‖ +
          ‖(4 : ℂ) • (M_qsvt - (1 : ℂ) • topLeftBlock (false, (false, z₀)) U_nodes)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ε₂ + 4 * (4 * (d_cos : ℝ) * Real.sqrt ε₁) := by
        refine add_le_add happrox_mat ?_
        rw [norm_smul, show ‖(4 : ℂ)‖ = 4 by norm_num]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Complex.ofReal_one] using hU_qsvt.2) (by norm_num)
    _ = 16 * (d_cos : ℝ) * Real.sqrt ε₁ + ε₂ := by ring

/-- Explicit `n`-node Chebyshev–Gauss quadrature sum
`(π / n) ∑_{i=0}^{n-1} P(cos((2i + 1) π / (2n)))` (`main.tex:566`). -/
noncomputable def chebyshevQuadSum (n : ℕ) (P : ℝ[X]) : ℝ :=
  (Real.pi / (n : ℝ)) * ∑ i : Fin n, P.eval (chebyshevNode n i)

private theorem chebyshevQuadSum_T_of_not_dvd {n : ℕ} {k : ℤ} (hn : n ≠ 0)
    (hk : ¬ (2 * n : ℤ) ∣ k) :
    chebyshevQuadSum n (Polynomial.Chebyshev.T ℝ k) = 0 := by
  unfold chebyshevQuadSum
  suffices hsum : ∑ i : Fin n,
      (Polynomial.Chebyshev.T ℝ k).eval (chebyshevNode n i) = 0 by
    rw [hsum, mul_zero]
  have hcos_eq : ∀ i : Fin n,
      (Polynomial.Chebyshev.T ℝ k).eval (chebyshevNode n i) =
        Real.cos (k * (((2 * (i : ℝ) + 1) / (2 * (n : ℝ))) * Real.pi)) := fun i ↦ by
    unfold chebyshevNode
    exact Polynomial.Chebyshev.T_real_cos _ k
  simp_rw [hcos_eq]
  -- Evaluate via the complex geometric series on roots of unity
  set ζ : ℂ := Complex.exp (((k : ℂ) / (n : ℂ)) * (Real.pi : ℂ) * Complex.I)
  set α : ℂ := Complex.exp (((k : ℂ) / (2 * (n : ℂ))) * (Real.pi : ℂ) * Complex.I)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    apply hk
    refine ⟨m, ?_⟩
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have hkc : (k : ℂ) = (2 * (n : ℤ) * m : ℤ) := by
      push_cast
      have hmul := congrArg (fun z : ℂ ↦ z * (n : ℂ)) hm
      have hL : (k : ℂ) / (n : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
          (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        field_simp [hn_ne]
      have hR : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) =
          (2 * (n : ℂ) * (m : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by ring
      rw [hL, hR] at hmul
      exact mul_right_cancel₀ (mul_ne_zero hpi_ne hI_ne) hmul
    exact Int.cast_injective hkc
  have hgeom : ∀ (s : ℤ), s = 1 ∨ s = -1 →
      ∑ i : Fin n,
        Complex.exp ((s : ℂ) * ((k : ℂ) * (((2 * (i : ℂ) + 1) / (2 * (n : ℂ))) * (Real.pi : ℂ)))
          * Complex.I) =
      (Complex.exp ((s : ℂ) * (((k : ℂ) / (2 * (n : ℂ))) * (Real.pi : ℂ) * Complex.I)) /
        (Complex.exp ((s : ℂ) * (((k : ℂ) / (n : ℂ)) * (Real.pi : ℂ) * Complex.I)) - 1)) *
        ((-1 : ℂ) ^ k - 1) := by
    intro s hs
    set w : ℂ := Complex.exp ((s : ℂ) * (((k : ℂ) / (n : ℂ)) * (Real.pi : ℂ) * Complex.I))
    set a : ℂ := Complex.exp ((s : ℂ) * (((k : ℂ) / (2 * (n : ℂ))) * (Real.pi : ℂ) * Complex.I))
    have hw_ne : w ≠ 1 := by
      rcases hs with rfl | rfl
      · simpa [w, ζ] using hζ_ne
      · intro h1
        apply hζ_ne
        have hinv : ζ⁻¹ = 1 := by
          rw [← Complex.exp_neg]
          simpa [w, ζ] using h1
        exact inv_eq_one.mp hinv
    have hterm : ∀ i : ℕ,
        Complex.exp ((s : ℂ) * ((k : ℂ) * (((2 * (i : ℂ) + 1) / (2 * (n : ℂ))) * (Real.pi : ℂ)))
          * Complex.I) = a * w ^ i := fun i ↦ by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hn_ne]; ring
    have hwn : w ^ n = (-1 : ℂ) ^ k := by
      rw [← Complex.exp_nat_mul]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have harg : (n : ℂ) * ((s : ℂ) * ((k : ℂ) / (n : ℂ) * (Real.pi : ℂ) * Complex.I)) =
          ((s * k : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rcases hs with rfl | rfl
      · simp
      · rw [neg_one_mul, _root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      Complex.exp ((s : ℂ) * ((k : ℂ) * (((2 * (i : ℂ) + 1) / (2 * (n : ℂ))) * (Real.pi : ℂ)))
        * Complex.I))]
    simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hw_ne, hwn]
    ring
  have hcsum : (∑ i : Fin n,
      (Real.cos (k * (((2 * (i : ℝ) + 1) / (2 * (n : ℝ))) * Real.pi)) : ℂ)) = 0 := by
    have h2cos : ∀ i : Fin n,
        2 * (Real.cos (k * (((2 * (i : ℝ) + 1) / (2 * (n : ℝ))) * Real.pi)) : ℂ) =
        Complex.exp ((1 : ℤ) * ((k : ℂ) * (((2 * (i : ℂ) + 1) / (2 * (n : ℂ))) * (Real.pi : ℂ)))
          * Complex.I) +
        Complex.exp ((-1 : ℤ) * ((k : ℂ) * (((2 * (i : ℂ) + 1) / (2 * (n : ℂ))) * (Real.pi : ℂ)))
          * Complex.I) := fun i ↦ by
      rw [show (Real.cos (k * (((2 * (i : ℝ) + 1) / (2 * (n : ℝ))) * Real.pi)) : ℂ) =
          Complex.cos ((k * (((2 * (i : ℝ) + 1) / (2 * (n : ℝ))) * Real.pi) : ℝ) : ℂ) from
          Complex.ofReal_cos _, Complex.cos]
      push_cast
      have harg1 : (k : ℂ) * ((2 * (i : ℂ) + 1) / (2 * (n : ℂ)) * (Real.pi : ℂ)) * Complex.I =
          (1 : ℂ) * ((k : ℂ) * ((2 * (i : ℂ) + 1) / (2 * (n : ℂ)) * (Real.pi : ℂ))) *
            Complex.I := by ring
      have harg2 : -((k : ℂ) * ((2 * (i : ℂ) + 1) / (2 * (n : ℂ)) * (Real.pi : ℂ))) * Complex.I =
          (-1 : ℂ) * ((k : ℂ) * ((2 * (i : ℂ) + 1) / (2 * (n : ℂ)) * (Real.pi : ℂ))) * Complex.I :=
        by ring
      rw [harg1, harg2]; ring
    have h2sum : 2 * ∑ i : Fin n,
        (Real.cos (k * (((2 * (i : ℝ) + 1) / (2 * (n : ℝ))) * Real.pi)) : ℂ) = 0 := by
      rw [Finset.mul_sum]
      simp_rw [h2cos, Finset.sum_add_distrib]
      rw [hgeom 1 (Or.inl rfl), hgeom (-1) (Or.inr rfl)]
      have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
      have hζ_eq : ζ = α ^ 2 := by
        simp only [ζ, α, sq, ← Complex.exp_add]
        congr 1; ring
      have hpos : Complex.exp ((1 : ℤ) * (((k : ℂ) / (2 * (n : ℂ))) * (Real.pi : ℂ) * Complex.I)) /
          (Complex.exp ((1 : ℤ) * (((k : ℂ) / (n : ℂ)) * (Real.pi : ℂ) * Complex.I)) - 1) =
          α / (α ^ 2 - 1) := by
        simp only [Int.cast_one, one_mul]; rw [← hζ_eq]
      have hneg : Complex.exp ((-1 : ℤ) * (((k : ℂ) / (2 * (n : ℂ))) * (Real.pi : ℂ) * Complex.I)) /
          (Complex.exp ((-1 : ℤ) * (((k : ℂ) / (n : ℂ)) * (Real.pi : ℂ) * Complex.I)) - 1) =
          α⁻¹ / ((α ^ 2)⁻¹ - 1) := by
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Complex.exp_neg]
        rw [← hζ_eq]
      rw [hpos, hneg, ← add_mul]
      have hα2_ne : α ^ 2 - 1 ≠ 0 := by rw [← hζ_eq]; exact sub_ne_zero.mpr hζ_ne
      have h1_α2_ne : 1 - α ^ 2 ≠ 0 := fun h ↦ hα2_ne (by linear_combination -h)
      have hα2_inv_ne : (α ^ 2)⁻¹ - 1 ≠ 0 := by
        intro h0
        apply hζ_ne
        have : (α ^ 2)⁻¹ = 1 := sub_eq_zero.mp h0
        rw [hζ_eq]; exact inv_eq_one.mp this
      have hcancel : α / (α ^ 2 - 1) + α⁻¹ / ((α ^ 2)⁻¹ - 1) = 0 := by
        field_simp [hα_ne, hα2_ne, h1_α2_ne, hα2_inv_ne]; ring
      rw [hcancel, zero_mul]
    exact (mul_eq_zero.mp h2sum).resolve_left two_ne_zero
  exact Complex.ofReal_injective (by rw [Complex.ofReal_sum, hcsum, Complex.ofReal_zero])

/-- Agreement of the explicit Chebyshev–Gauss sum `chebyshevQuadSum n P` with Mathlib's
`Polynomial.Chebyshev.sumZeroes n P` for every polynomial of degree `< 2 n`. -/
theorem chebyshevQuadSum_eq_sumZeroes {n : ℕ} (hn : n ≠ 0) {P : ℝ[X]}
    (hP : P.degree < 2 * n) :
    chebyshevQuadSum n P = Polynomial.Chebyshev.sumZeroes n P := by
  have hmem : P ∈ Polynomial.degreeLT ℝ (2 * n) := by rwa [Polynomial.mem_degreeLT]
  rw [← Polynomial.Sequence.span_degreeLT (Polynomial.Chebyshev.chebyshevTSequence ℝ) (by simp),
    show Set.Iio (2 * n) = Finset.range (2 * n) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have hquad_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
      chebyshevQuadSum n (∑ i ∈ s, f i) = ∑ i ∈ s, chebyshevQuadSum n (f i) := fun s f ↦ by
    unfold chebyshevQuadSum
    simp_rw [eval_finsetSum]
    rw [Finset.sum_comm, Finset.mul_sum]
  have hquad_smul : ∀ (a : ℝ) (Q : ℝ[X]),
      chebyshevQuadSum n (a • Q) = a * chebyshevQuadSum n Q := fun a Q ↦ by
    unfold chebyshevQuadSum
    simp_rw [eval_smul, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hquad_sum, Polynomial.Chebyshev.sumZeroes_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hquad_smul, Polynomial.Chebyshev.sumZeroes_smul]
  congr 1
  simp only [Polynomial.Chebyshev.chebyshevTSequence]
  by_cases hi0 : i = 0
  · subst hi0
    rw [Nat.cast_zero, Polynomial.Chebyshev.sumZeroes_T_zero hn, chebyshevQuadSum,
      Polynomial.Chebyshev.T_zero]
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    field_simp [hnpos]
  · have hndvd : ¬ (2 * n : ℤ) ∣ (i : ℤ) := by
      have hilt : i < 2 * n := Finset.mem_range.mp hi
      intro ⟨m, hm⟩
      have hm_pos : 0 < m := by
        by_contra hle
        have : (2 * (n : ℤ)) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      have : (2 * (n : ℤ)) * 1 ≤ (2 * (n : ℤ)) * m :=
        mul_le_mul_of_nonneg_left hm_pos (by omega)
      omega
    rw [chebyshevQuadSum_T_of_not_dvd hn hndvd,
      Polynomial.Chebyshev.sumZeroes_T_of_not_dvd hndvd]

/-- **Exact Weighted Chebyshev–Gauss Quadrature** (repaired `main.tex:566` via Mathlib's
`Polynomial.Chebyshev.integral_eq_sumZeroes`):
for any `n ≥ 1` and polynomial `P : ℝ[X]` of degree `< 2 n`, the weighted integral against the
Chebyshev measure `measureT` (density `1 / √(1 - x²)` on `[-1, 1]`) equals
`chebyshevQuadSum n P = (π / n) ∑_{i=0}^{n-1} P(cos((2i + 1) π / (2n)))`. -/
theorem chebyshev_gauss_weighted_quadrature {n : ℕ} (hn : n ≠ 0) {P : ℝ[X]}
    (hP : P.degree < 2 * n) :
    ∫ x, P.eval x ∂Polynomial.Chebyshev.measureT =
      (Real.pi / (n : ℝ)) * ∑ i : Fin n, P.eval (chebyshevNode n i) := by
  rw [Polynomial.Chebyshev.integral_eq_sumZeroes hn hP, ← chebyshevQuadSum_eq_sumZeroes hn hP,
    chebyshevQuadSum]

/-- **Quantum amplitude extraction for Chebyshev–Gauss quadrature** (`main.tex:564-568`):
given an `(α, ε)`-block-encoding `U_f` of `diag(P(chebyshevNode n i))` (`n ≥ 1`), the uniform
amplitude extraction unitary yields an amplitude `a` such that `π · α · a` approximates
`chebyshevQuadSum n P` within `π · ε`. -/
theorem chebyshev_gauss_amplitude {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {z₀ : κ} {α ε : ℝ} (P : ℝ[X])
    {U_f : Matrix (κ × Fin n) (κ × Fin n) ℂ}
    (hU_f : IsBlockEncoding z₀ α ε
      (Matrix.diagonal fun i : Fin n ↦ ((P.eval (chebyshevNode n i) : ℝ) : ℂ)) U_f) :
    ∃ U_H : Matrix (Fin n) (Fin n) ℂ, U_H ∈ unitaryGroup (Fin n) ℂ ∧
      ‖(Real.pi : ℂ) * ((α : ℂ) *
            ((((1 : Matrix κ κ ℂ) ⊗ₖ U_Hᴴ) * U_f * ((1 : Matrix κ κ ℂ) ⊗ₖ U_H))
              (z₀, 0) (z₀, 0))) -
          (chebyshevQuadSum n P : ℂ)‖ ≤ Real.pi * ε := by
  obtain ⟨U_H, hUH_unit, hamp⟩ := exists_uniform_diag_amplitude (0 : Fin n) hU_f
  refine ⟨U_H, hUH_unit, ?_⟩
  have hsum : (chebyshevQuadSum n P : ℂ) =
      (Real.pi : ℂ) * (((Fintype.card (Fin n) : ℝ)⁻¹ : ℂ) *
        ∑ i : Fin n, ((P.eval (chebyshevNode n i) : ℝ) : ℂ)) := by
    rw [chebyshevQuadSum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum,
      Fintype.card_fin]
    ring
  rw [hsum, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left hamp Real.pi_pos.le

/-- **Case-1 Counterexample to Unweighted Chebyshev–Gauss Equations (`main.tex:554, 566`)**:
`main.tex:554` and `main.tex:566` write `∫_{-1}^1 f(x) dx = ∑_{i=1}^n (π / n) f(x_i)` omitting the
Chebyshev weight `1 / √(1 - x²)`. For the constant polynomial `P(x) = 1` and any `n ≥ 1`, the
unweighted integral equals `2`, whereas the Chebyshev–Gauss quadrature sum equals `π ≠ 2`. -/
theorem chebyshev_unweighted_counterexample {n : ℕ} (hn : n ≠ 0) :
    (∫ _x in (-1 : ℝ)..1, ((1 : ℝ[X]).eval _x)) = 2 ∧
    chebyshevQuadSum n 1 = Real.pi ∧
    Polynomial.Chebyshev.sumZeroes n 1 = Real.pi ∧
    (∫ x in (-1 : ℝ)..1, ((1 : ℝ[X]).eval x)) ≠ chebyshevQuadSum n 1 := by
  have hint : (∫ x in (-1 : ℝ)..1, ((1 : ℝ[X]).eval x)) = 2 := by
    simp only [eval_one, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hsum : Polynomial.Chebyshev.sumZeroes n 1 = Real.pi := by
    rw [← Polynomial.Chebyshev.T_zero ℝ]
    exact Polynomial.Chebyshev.sumZeroes_T_zero hn
  have hquad : chebyshevQuadSum n 1 = Real.pi := by
    have hdeg : (1 : ℝ[X]).degree < 2 * n := by
      rw [Polynomial.degree_one]
      have : 0 < 2 * n := by omega
      exact_mod_cast this
    rw [chebyshevQuadSum_eq_sumZeroes hn hdeg, hsum]
  have hne : (2 : ℝ) ≠ Real.pi := by linarith [Real.pi_gt_three]
  exact ⟨hint, hquad, hsum, by rw [hint, hquad]; exact hne⟩

/-! ### Section 3.2: Beyond Polynomial Functions (`main.tex:572-595`) -/

/-- **1D Beyond-Polynomial Quantum Integration** (`main.tex:576-585`):
for `N ≥ 2`, any function `f : ℝ → ℝ` with `|f(x)| ≤ 1 / 2` on `[0, 1]`, and `ε ∈ (0, 1 / 2)`,
controlled rotation + `lemma_amp_amp` (`γ = √N`, `δ = 1 / 4`) + uniform amplitude extraction
constructs a unitary circuit of QSVT degree `≤ 4800 √N log(32 √N / ε) + 21` whose amplitude
estimates `(1 / N) ∑_{j=0}^{N-1} f(j / N)` within `ε`. -/
theorem beyondPoly_1d_integration {N : ℕ} (hN : 2 ≤ N)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    have : NeZero N := ⟨by omega⟩
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (z₀ : κ)
      (d_amp : ℕ) (U_circ : Matrix (κ × Fin N) (κ × Fin N) ℂ),
      Odd d_amp ∧
      (d_amp : ℝ) ≤ 4800 * Real.sqrt (N : ℝ) * Real.log (32 * Real.sqrt (N : ℝ) / ε) + 21 ∧
      U_circ ∈ unitaryGroup (κ × Fin N) ℂ ∧
      ‖U_circ (z₀, 0) (z₀, 0) -
          ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, ((f ((j : ℝ) / (N : ℝ)) : ℝ) : ℂ)‖ ≤ ε := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hγ : 1 < Real.sqrt (N : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hγ_pos : 0 < Real.sqrt (N : ℝ) := by linarith
  have hf_pt : ∀ j : Fin N, |f ((j : ℝ) / (N : ℝ))| ≤ 1 / 2 := fun j ↦ by
    refine hf _ ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity : (0 : ℝ) < N)]
    exact_mod_cast le_of_lt j.isLt
  obtain ⟨W, hW⟩ := controlledRot_diagBlockEncoding_exact (0 : Fin N)
    (fun j ↦ (hf_pt j).trans (by norm_num))
  rw [Fintype.card_fin] at hW
  have hAnorm : ‖((Real.sqrt (N : ℝ))⁻¹ : ℂ) •
      Matrix.diagonal (fun j : Fin N ↦ ((f ((j : ℝ) / (N : ℝ)) : ℝ) : ℂ))‖ ≤
      (1 - (1 / 4 : ℝ)) / Real.sqrt (N : ℝ) := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    have hdiag : ‖Matrix.diagonal fun j : Fin N ↦ ((f ((j : ℝ) / (N : ℝ)) : ℝ) : ℂ)‖ ≤ 1 / 2 :=
      l2_opNorm_diagonal_le _ (by norm_num) fun j ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hf_pt j
    calc (Real.sqrt (N : ℝ))⁻¹ * _
        ≤ (Real.sqrt (N : ℝ))⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr hγ_pos.le)
      _ ≤ (1 - 1 / 4) / Real.sqrt (N : ℝ) := by
          rw [show (1 - (1 / 4 : ℝ)) / Real.sqrt (N : ℝ) =
              (Real.sqrt (N : ℝ))⁻¹ * (1 - 1 / 4) by ring]
          exact mul_le_mul_of_nonneg_left (by norm_num) (inv_nonneg.mpr hγ_pos.le)
  obtain ⟨d_amp, Ψ, hd_odd, hd_le, hamp⟩ :=
    lemma_amp_amp hγ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      hε0 hε1 hAnorm hW
  have hscale : ((Real.sqrt (N : ℝ) : ℂ) • (((Real.sqrt (N : ℝ))⁻¹ : ℂ) •
      Matrix.diagonal fun j : Fin N ↦ ((f ((j : ℝ) / (N : ℝ)) : ℝ) : ℂ))) =
      Matrix.diagonal fun j : Fin N ↦ ((f ((j : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hγ_pos)), one_smul]
  rw [hscale] at hamp
  obtain ⟨U_H, hUH_unit, hUH_amp⟩ := exists_uniform_diag_amplitude (0 : Fin N) hamp
  let κ_tot := Bool × ((Bool × Fin N) × Bool)
  let z_tot : κ_tot := (false, ((false, (0 : Fin N)), false))
  let U_amp := qsvtRealUnitary ((false, (0 : Fin N)), false) W d_amp Ψ
  let U_circ : Matrix (κ_tot × Fin N) (κ_tot × Fin N) ℂ :=
    ((1 : Matrix κ_tot κ_tot ℂ) ⊗ₖ U_Hᴴ) * U_amp * ((1 : Matrix κ_tot κ_tot ℂ) ⊗ₖ U_H)
  have hU_unit : U_amp ∈ unitaryGroup (κ_tot × Fin N) ℂ :=
    ((isBlockEncoding_iff _ _ _ _ _).mp hamp).1
  have hcirc_unit : U_circ ∈ unitaryGroup (κ_tot × Fin N) ℂ :=
    mul_mem (mul_mem (kronecker_mem_unitary (one_mem _) (conjTranspose_mem_unitaryGroup hUH_unit))
      hU_unit) (kronecker_mem_unitary (one_mem _) hUH_unit)
  refine ⟨κ_tot, inferInstance, inferInstance, z_tot, d_amp, U_circ, hd_odd, ?_, hcirc_unit, ?_⟩
  · have h4800 :
        1200 * (Real.sqrt (N : ℝ) / (1 / 4 : ℝ)) * Real.log (32 * Real.sqrt (N : ℝ) / ε) + 21 =
        4800 * Real.sqrt (N : ℝ) * Real.log (32 * Real.sqrt (N : ℝ) / ε) + 21 := by ring
    linarith
  · simpa only [Complex.ofReal_one, one_mul, Fintype.card_fin] using hUH_amp

/-- **1D Beyond-Polynomial Riemann-Sum Convergence on `[0, 1]`** (`main.tex:584`):
for any continuous `f : ℝ → ℝ` on `[0, 1]`, `(1 / (N + 1)) ∑_{j=0}^N f(j / (N + 1)) → ∫_0^1 f(x) dx`
(via `TauCeti.intervalIntegral.tendsto_riemannSum_zero_one`). -/
theorem beyondPoly_1d_tendsto {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℝ)⁻¹) * ∑ j : Fin (N + 1), f ((j : ℝ) / (N + 1 : ℝ)))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  have ht := TauCeti.intervalIntegral.tendsto_riemannSum_zero_one hf
  refine ht.congr fun N ↦ ?_
  rw [smul_eq_mul, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f ((k : ℝ) / (N + 1 : ℝ)))]

/-- **`d`-Dimensional Beyond-Polynomial Quantum Integration** (`main.tex:586-594`):
for `d ≥ 1`, `N ≥ 2`, any bounded function `f : (Fin d → ℝ) → ℝ` with `|f(x)| ≤ 1 / 2` on
`[0, 1]^d`, and `ε ∈ (0, 1 / 2)`, controlled rotation over the `N^d`-point grid + `lemma_amp_amp`
+ uniform amplitude extraction constructs a unitary circuit whose amplitude estimates
`(1 / N^d) ∑_{j ∈ {0,...,N-1}^d} f(j₁/N, ..., j_d/N)` within `ε`.
Note (`main.tex:594`): the uniform superposition over `N^d` grid points has normalization factor
`1 / √(N^d) = N^{-d/2}`, so the amplification factor is `γ = √(N^d) = N^{d/2}` (not `√N` for
`d ≥ 2`), giving QSVT degree `≤ 4800 √(N^d) log(32 √(N^d) / ε) + 21`. -/
theorem beyondPoly_dD_integration {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ x : Fin d → ℝ, (∀ r, x r ∈ Set.Icc (0 : ℝ) 1) → |f x| ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    have : NeZero N := ⟨by omega⟩
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (z₀ : κ)
      (d_amp : ℕ) (U_circ : Matrix (κ × (Fin d → Fin N)) (κ × (Fin d → Fin N)) ℂ),
      Odd d_amp ∧
      (d_amp : ℝ) ≤
        4800 * Real.sqrt ((N ^ d : ℕ) : ℝ) * Real.log (32 * Real.sqrt ((N ^ d : ℕ) : ℝ) / ε) + 21 ∧
      U_circ ∈ unitaryGroup (κ × (Fin d → Fin N)) ℂ ∧
      ‖U_circ (z₀, fun _ ↦ 0) (z₀, fun _ ↦ 0) -
          (((N ^ d : ℕ) : ℝ)⁻¹ : ℂ) * ∑ idx : Fin d → Fin N,
            ((f (fun r ↦ (idx r : ℝ) / (N : ℝ)) : ℝ) : ℂ)‖ ≤ ε := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : 0 < N := by omega
  have hNd_ge2 : 2 ≤ N ^ d := by
    calc 2 ≤ N := hN
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ d := Nat.pow_le_pow_right hNpos hd
  have hNd_r : (2 : ℝ) ≤ ((N ^ d : ℕ) : ℝ) := by exact_mod_cast hNd_ge2
  have hγ : 1 < Real.sqrt ((N ^ d : ℕ) : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hγ_pos : 0 < Real.sqrt ((N ^ d : ℕ) : ℝ) := by linarith
  have hf_pt : ∀ idx : Fin d → Fin N, |f (fun r ↦ (idx r : ℝ) / (N : ℝ))| ≤ 1 / 2 := fun idx ↦ by
    refine hf _ fun r ↦ ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity : (0 : ℝ) < N)]
    exact_mod_cast le_of_lt (idx r).isLt
  obtain ⟨W, hW⟩ := controlledRot_diagBlockEncoding_exact (fun _ : Fin d ↦ (0 : Fin N))
    (fun idx ↦ (hf_pt idx).trans (by norm_num))
  have hcard : Fintype.card (Fin d → Fin N) = N ^ d := by simp
  rw [hcard] at hW
  have hAnorm : ‖((Real.sqrt ((N ^ d : ℕ) : ℝ))⁻¹ : ℂ) •
      Matrix.diagonal (fun idx : Fin d → Fin N ↦
        ((f (fun r ↦ (idx r : ℝ) / (N : ℝ)) : ℝ) : ℂ))‖ ≤
      (1 - (1 / 4 : ℝ)) / Real.sqrt ((N ^ d : ℕ) : ℝ) := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    have hdiag : ‖Matrix.diagonal fun idx : Fin d → Fin N ↦
        ((f (fun r ↦ (idx r : ℝ) / (N : ℝ)) : ℝ) : ℂ)‖ ≤ 1 / 2 :=
      l2_opNorm_diagonal_le _ (by norm_num) fun idx ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hf_pt idx
    calc (Real.sqrt ((N ^ d : ℕ) : ℝ))⁻¹ * _
        ≤ (Real.sqrt ((N ^ d : ℕ) : ℝ))⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr hγ_pos.le)
      _ ≤ (1 - 1 / 4) / Real.sqrt ((N ^ d : ℕ) : ℝ) := by
          rw [show (1 - (1 / 4 : ℝ)) / Real.sqrt ((N ^ d : ℕ) : ℝ) =
              (Real.sqrt ((N ^ d : ℕ) : ℝ))⁻¹ * (1 - 1 / 4) by ring]
          exact mul_le_mul_of_nonneg_left (by norm_num) (inv_nonneg.mpr hγ_pos.le)
  obtain ⟨d_amp, Ψ, hd_odd, hd_le, hamp⟩ :=
    lemma_amp_amp hγ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      hε0 hε1 hAnorm hW
  have hscale : ((Real.sqrt ((N ^ d : ℕ) : ℝ) : ℂ) • (((Real.sqrt ((N ^ d : ℕ) : ℝ))⁻¹ : ℂ) •
      Matrix.diagonal fun idx : Fin d → Fin N ↦
        ((f (fun r ↦ (idx r : ℝ) / (N : ℝ)) : ℝ) : ℂ))) =
      Matrix.diagonal fun idx : Fin d → Fin N ↦
        ((f (fun r ↦ (idx r : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hγ_pos)), one_smul]
  rw [hscale] at hamp
  obtain ⟨U_H, hUH_unit, hUH_amp⟩ :=
    exists_uniform_diag_amplitude (fun _ : Fin d ↦ (0 : Fin N)) hamp
  let κ_tot := Bool × ((Bool × (Fin d → Fin N)) × Bool)
  let z_tot : κ_tot := (false, ((false, fun _ : Fin d ↦ (0 : Fin N)), false))
  let U_amp := qsvtRealUnitary ((false, fun _ : Fin d ↦ (0 : Fin N)), false) W d_amp Ψ
  let U_circ : Matrix (κ_tot × (Fin d → Fin N)) (κ_tot × (Fin d → Fin N)) ℂ :=
    ((1 : Matrix κ_tot κ_tot ℂ) ⊗ₖ U_Hᴴ) * U_amp * ((1 : Matrix κ_tot κ_tot ℂ) ⊗ₖ U_H)
  have hU_unit : U_amp ∈ unitaryGroup (κ_tot × (Fin d → Fin N)) ℂ :=
    ((isBlockEncoding_iff _ _ _ _ _).mp hamp).1
  have hcirc_unit : U_circ ∈ unitaryGroup (κ_tot × (Fin d → Fin N)) ℂ :=
    mul_mem (mul_mem (kronecker_mem_unitary (one_mem _) (conjTranspose_mem_unitaryGroup hUH_unit))
      hU_unit) (kronecker_mem_unitary (one_mem _) hUH_unit)
  refine ⟨κ_tot, inferInstance, inferInstance, z_tot, d_amp, U_circ, hd_odd, ?_, hcirc_unit, ?_⟩
  · have h4800 :
        1200 * (Real.sqrt ((N ^ d : ℕ) : ℝ) / (1 / 4 : ℝ)) *
            Real.log (32 * Real.sqrt ((N ^ d : ℕ) : ℝ) / ε) + 21 =
        4800 * Real.sqrt ((N ^ d : ℕ) : ℝ) *
            Real.log (32 * Real.sqrt ((N ^ d : ℕ) : ℝ) / ε) + 21 := by ring
    linarith
  · simpa only [Complex.ofReal_one, one_mul, hcard] using hUH_amp

/-! ### Joint Non-Vacuity Witnesses for Section 3 -/

/-- Non-degenerate intended-domain witness jointly inhabiting the hypotheses of Section 3:
`N = 4`, `d = 2`, `ε = 1 / 8`, bivariate polynomial `f(x, y) = x^2 + x y`, Monte Carlo sample
vector of `M = 8` points with `mcNormFactor > 1`, Chebyshev–Gauss quadrature for `n = 4` and
`P(x) = x^2`, and 2D beyond-polynomial integration. -/
theorem section3_nonvacuous_witnesses :
    (∃ (W : Matrix (((Bool × Fin 4) × Bool) × Fin 4) (((Bool × Fin 4) × Bool) × Fin 4) ℂ)
        (d : ℕ) (Ψ : Fin (d + 1) → ℝ),
        Odd d ∧
        IsBlockEncoding (false, ((false, (0 : Fin 4)), false)) 1 (1 / 8) (uniformGridMatrix 4)
          (qsvtRealUnitary ((false, (0 : Fin 4)), false) W d Ψ)) ∧
    (∃ U : Matrix (Fin 4) (Fin 4) ℂ,
        U ∈ unitaryGroup (Fin 4) ℂ ∧
        IsExactBlockEncoding (0 : Fin 4) (linearGridMatrix 4) (diagonalBlockEncodingFin U)) ∧
    (∫ x, ((X ^ 2 : ℝ[X]).eval x) ∂Polynomial.Chebyshev.measureT =
      (Real.pi / 4) * ∑ i : Fin 4, ((X ^ 2 : ℝ[X]).eval (chebyshevNode 4 i))) ∧
    (∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (z₀ : κ)
        (d_amp : ℕ) (U_circ : Matrix (κ × (Fin 2 → Fin 4)) (κ × (Fin 2 → Fin 4)) ℂ),
        Odd d_amp ∧ U_circ ∈ unitaryGroup (κ × (Fin 2 → Fin 4)) ℂ ∧
        ‖U_circ (z₀, fun _ ↦ 0) (z₀, fun _ ↦ 0) -
            (((16 : ℕ) : ℝ)⁻¹ : ℂ) * ∑ idx : Fin 2 → Fin 4,
              (((Real.sin ((idx 0 : ℝ) / 4 + (idx 1 : ℝ) / 4) / 2 : ℝ)) : ℂ)‖ ≤ 1 / 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨W, d, Ψ, hd, _, hbe⟩ :=
      lemma_uniformloading (N := 4) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
    exact ⟨W, d, Ψ, hd, hbe⟩
  · exact lemma_linearloading (N := 4) (by norm_num)
  · have hdeg : (X ^ 2 : ℝ[X]).degree < 2 * (4 : ℕ) := by
      rw [Polynomial.degree_X_pow]; norm_num
    simpa only [Nat.cast_ofNat] using chebyshev_gauss_weighted_quadrature (n := 4) (by decide) hdeg
  · have hf : ∀ x : Fin 2 → ℝ, (∀ r, x r ∈ Set.Icc (0 : ℝ) 1) →
        |Real.sin (x 0 + x 1) / 2| ≤ 1 / 2 := fun x _ ↦ by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.abs_sin_le_one (x 0 + x 1)]
    obtain ⟨κ, hfin, hdec, z₀, d_amp, U_circ, hd, _, hunit, herr⟩ :=
      beyondPoly_dD_integration (d := 2) (N := 4) (by norm_num) (by norm_num) hf
        (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
    refine ⟨κ, hfin, hdec, z₀, d_amp, U_circ, hd, hunit, ?_⟩
    rw [show (4 ^ 2 : ℕ) = 16 by norm_num] at herr
    simpa only [Nat.cast_ofNat] using herr

end Papers.arxiv_2407_11744
