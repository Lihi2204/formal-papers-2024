module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut Munteanu, "A simple pole-shifting
   gain matrix $K$ which avoids solving Lyapunov equations", arXiv:2402.10489,
   https://arxiv.org/abs/2402.10489. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2402_10489.ComplexODE

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Complex Euclidean Norm, Exponential Stabilization, Hurwitz Matrices, and Lyapunov Decay

This module develops the Euclidean norm API on `ℂ^n`, asymptotic exponential stabilization,
complex Hurwitz stability, and Hermitian quadratic Lyapunov energy decay used across
`arXiv:2402.10489`:

1. **Euclidean norm on `ℂ^n`**: `euclideanNormSq`, `euclideanNorm`, and norm equivalences with
   `EuclideanSpace ℂ n` and `star x ⬝ᵥ x`.
2. **Asymptotic exponential stabilization**: `AsymptoticallyExponentiallyStabilizesWithRate`,
   `AsymptoticallyExponentiallyStabilizes`, `IsExponentiallyStabilizable`, and equivalence with
   uniform matrix-exponential decay (`asymptoticallyExponentiallyStabilizesWithRate_iff_exp`).
3. **Complex Hurwitz stability**: `IsHurwitzComplex`, conjugate-transpose invariance, existence of
   sufficiently large shifts `-(ρ : ℂ) • 1 - A` that are complex Hurwitz stable, and $L^2$-operator
   exponential decay (`IsHurwitzComplex.exists_l2_opNorm_exp_smul_le`).
4. **Hermitian quadratic Lyapunov decay**: spectral coercivity
   (`exists_pos_normSq_le_re_dotProduct_mulVec_le`), energy derivative
   (`hasDerivAt_re_star_dotProduct_mulVec`), differential inequality decay
   (`lyapunov_energy_le_of_deriv_le`), and reusable stabilization from a positive definite Lyapunov
   certificate (`asymptoticallyExponentiallyStabilizesWithRate_of_lyapunov`).

## Main declarations

- `Papers.arxiv_2402_10489.euclideanNormSq`, `Papers.arxiv_2402_10489.euclideanNorm`,
  `Papers.arxiv_2402_10489.euclideanNormSq_eq_re_dotProduct`,
  `Papers.arxiv_2402_10489.euclideanNorm_sq`.
- `Papers.arxiv_2402_10489.AsymptoticallyExponentiallyStabilizesWithRate`,
  `Papers.arxiv_2402_10489.AsymptoticallyExponentiallyStabilizes`,
  `Papers.arxiv_2402_10489.IsExponentiallyStabilizable`,
  `Papers.arxiv_2402_10489.asymptoticallyExponentiallyStabilizesWithRate_iff_exp`.
- `Papers.arxiv_2402_10489.IsHurwitzComplex`,
  `Papers.arxiv_2402_10489.exists_pos_isHurwitzComplex_neg_smul_sub`,
  `Papers.arxiv_2402_10489.IsHurwitzComplex.exists_l2_opNorm_exp_smul_le`,
  `Papers.arxiv_2402_10489.IsHurwitzComplex.tendsto_exp_smul_atTop_zero`.
- `Papers.arxiv_2402_10489.exists_pos_normSq_le_re_dotProduct_mulVec_le`,
  `Papers.arxiv_2402_10489.hasDerivAt_re_star_dotProduct_mulVec`,
  `Papers.arxiv_2402_10489.lyapunov_energy_le_of_deriv_le`,
  `Papers.arxiv_2402_10489.asymptoticallyExponentiallyStabilizesWithRate_of_lyapunov`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (asymptotic exponential
stabilization and Euclidean norm $\|\cdot\|_N$, lines 158–163) and Section 2 (Hermitian
positive-definiteness setup on line 168, Hurwitz shift on line 174, and Lyapunov energy method on
lines 197–204).
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2402_10489

/-! ### 1. Euclidean Norm on `ℂ^n` -/

section EuclideanNorm

variable {n : Type*} [Fintype n]

/-- Squared Euclidean norm `∑ i, ‖x i‖ ^ 2` on `n → ℂ`. -/
noncomputable def euclideanNormSq (x : n → ℂ) : ℝ :=
  ∑ i : n, ‖x i‖ ^ 2

/-- Euclidean norm `‖WithLp.toLp 2 x‖` on `n → ℂ`. -/
noncomputable def euclideanNorm (x : n → ℂ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Definitional expansion of `euclideanNormSq`. -/
theorem euclideanNormSq_def (x : n → ℂ) :
    euclideanNormSq x = ∑ i : n, ‖x i‖ ^ 2 := by rfl

/-- Definitional expansion of `euclideanNorm`. -/
theorem euclideanNorm_def (x : n → ℂ) :
    euclideanNorm x = ‖WithLp.toLp 2 x‖ := by rfl

@[simp]
theorem euclideanNormSq_zero : euclideanNormSq (0 : n → ℂ) = 0 := by
  simp [euclideanNormSq]

theorem euclideanNormSq_nonneg (x : n → ℂ) : 0 ≤ euclideanNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem euclideanNormSq_eq_re_dotProduct (x : n → ℂ) :
    euclideanNormSq x = (star x ⬝ᵥ x).re := by
  simp only [euclideanNormSq, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem euclideanNormSq_eq_zero_iff (x : n → ℂ) : euclideanNormSq x = 0 ↔ x = 0 := by
  rw [euclideanNormSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [funext_iff]

theorem euclideanNorm_nonneg (x : n → ℂ) : 0 ≤ euclideanNorm x :=
  norm_nonneg _

theorem euclideanNorm_sq (x : n → ℂ) : euclideanNorm x ^ 2 = euclideanNormSq x := by
  rw [euclideanNorm, EuclideanSpace.norm_sq_eq, euclideanNormSq]

theorem euclideanNorm_eq_sqrt (x : n → ℂ) : euclideanNorm x = Real.sqrt (euclideanNormSq x) := by
  rw [← euclideanNorm_sq, Real.sqrt_sq (euclideanNorm_nonneg x)]

@[simp]
theorem euclideanNorm_zero : euclideanNorm (0 : n → ℂ) = 0 := by
  simp [euclideanNorm]

theorem euclideanNorm_eq_zero_iff (x : n → ℂ) : euclideanNorm x = 0 ↔ x = 0 := by
  rw [euclideanNorm, norm_eq_zero]
  exact WithLp.toLp_eq_zero 2

theorem euclideanNorm_smul (c : ℂ) (x : n → ℂ) :
    euclideanNorm (c • x) = ‖c‖ * euclideanNorm x := by
  rw [euclideanNorm, WithLp.toLp_smul, norm_smul, euclideanNorm]

theorem pi_norm_le_euclideanNorm (x : n → ℂ) : ‖x‖ ≤ euclideanNorm x := by
  rw [pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg x)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

theorem euclideanNorm_le_sqrt_card_mul_pi_norm (x : n → ℂ) :
    euclideanNorm x ≤ Real.sqrt (Fintype.card n : ℝ) * ‖x‖ := by
  have hsq : euclideanNorm x ^ 2 ≤ (Fintype.card n : ℝ) * ‖x‖ ^ 2 := by
    rw [euclideanNorm_sq, euclideanNormSq]
    calc ∑ i : n, ‖x i‖ ^ 2
        ≤ ∑ _i : n, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = (Fintype.card n : ℝ) * ‖x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (euclideanNorm_nonneg x), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h

end EuclideanNorm

private noncomputable def mulVecRealCLMC {p q : Type*} [Fintype q] (M : Matrix p q ℂ) :
    (q → ℂ) →L[ℝ] (p → ℂ) :=
  (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

/-! ### 2. Asymptotic Exponential Stabilization -/

section ExponentialStabilization

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Linear state feedback `u = K *ᵥ x` asymptotically exponentially stabilizes the controlled
complex linear system `x'(t) = A *ᵥ x(t) + B *ᵥ u(t)` with decay rate `μ > 0` when every
continuous-on-`[0, ∞)` classical solution of `x'(t) = (A + B * K) *ᵥ x(t)` on `(0, ∞)` satisfies
`‖x(t)‖₂ ≤ C * exp (-μ * t) * ‖x(0)‖₂` for some `C > 0` independent of `x`. -/
def AsymptoticallyExponentiallyStabilizesWithRate (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (K : Matrix m n ℂ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ C > 0, ∀ x : ℝ → n → ℂ, ContinuousOn x (Set.Ici 0) →
    (∀ t > 0, HasDerivAt x ((A + B * K) *ᵥ x t) t) →
    ∀ t ≥ 0, euclideanNorm (x t) ≤ C * Real.exp (-μ * t) * euclideanNorm (x 0)

/-- Defining formula for `AsymptoticallyExponentiallyStabilizesWithRate`. -/
theorem asymptoticallyExponentiallyStabilizesWithRate_def (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (K : Matrix m n ℂ) (μ : ℝ) :
    AsymptoticallyExponentiallyStabilizesWithRate A B K μ ↔
      0 < μ ∧ ∃ C > 0, ∀ x : ℝ → n → ℂ, ContinuousOn x (Set.Ici 0) →
        (∀ t > 0, HasDerivAt x ((A + B * K) *ᵥ x t) t) →
        ∀ t ≥ 0, euclideanNorm (x t) ≤ C * Real.exp (-μ * t) * euclideanNorm (x 0) := by
  rfl

/-- Linear feedback `u = K *ᵥ x` asymptotically exponentially stabilizes `(A, B)` with some
positive decay rate `μ > 0`. -/
def AsymptoticallyExponentiallyStabilizes (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (K : Matrix m n ℂ) : Prop :=
  ∃ μ : ℝ, AsymptoticallyExponentiallyStabilizesWithRate A B K μ

/-- Defining formula for `AsymptoticallyExponentiallyStabilizes`. -/
theorem asymptoticallyExponentiallyStabilizes_def (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (K : Matrix m n ℂ) :
    AsymptoticallyExponentiallyStabilizes A B K ↔
      ∃ μ : ℝ, AsymptoticallyExponentiallyStabilizesWithRate A B K μ := by
  rfl

/-- System `(A, B)` is asymptotically exponentially stabilizable via linear state feedback
`u = K *ᵥ x`. -/
def IsExponentiallyStabilizable (A : Matrix n n ℂ) (B : Matrix n m ℂ) : Prop :=
  ∃ K : Matrix m n ℂ, AsymptoticallyExponentiallyStabilizes A B K

/-- Defining formula for `IsExponentiallyStabilizable`. -/
theorem isExponentiallyStabilizable_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    IsExponentiallyStabilizable A B ↔
      ∃ K : Matrix m n ℂ, AsymptoticallyExponentiallyStabilizes A B K := by
  rfl

/-- Equivalence between `AsymptoticallyExponentiallyStabilizesWithRate` and the uniform
matrix-exponential vector bound. -/
theorem asymptoticallyExponentiallyStabilizesWithRate_iff_exp [DecidableEq n] (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (K : Matrix m n ℂ) (μ : ℝ) :
    AsymptoticallyExponentiallyStabilizesWithRate A B K μ ↔
      0 < μ ∧ ∃ C > 0, ∀ t ≥ (0 : ℝ), ∀ x₀ : n → ℂ,
        euclideanNorm (NormedSpace.exp ((t : ℂ) • (A + B * K)) *ᵥ x₀) ≤
          C * Real.exp (-μ * t) * euclideanNorm x₀ := by
  rw [asymptoticallyExponentiallyStabilizesWithRate_def]
  constructor
  · rintro ⟨hμ, C, hC, hbound⟩
    refine ⟨hμ, C, hC, fun t ht x₀ ↦ ?_⟩
    let x : ℝ → n → ℂ := fun s ↦ NormedSpace.exp ((s : ℂ) • (A + B * K)) *ᵥ x₀
    have hx_cont : ContinuousOn x (Set.Ici 0) :=
      (continuous_mulVec_uncurryC.comp
        ((continuous_exp_smulC (A + B * K)).prodMk continuous_const)).continuousOn
    have hx_deriv : ∀ s > 0, HasDerivAt x ((A + B * K) *ᵥ x s) s := by
      intro s _
      simpa [x, Matrix.mulVec_mulVec] using hasDerivAt_exp_smul_mulVecC (A + B * K) x₀ s
    have hx0 : x 0 = x₀ := by simp [x]
    simpa [x, hx0] using hbound x hx_cont hx_deriv t ht
  · rintro ⟨hμ, C, hC, hexp⟩
    refine ⟨hμ, C, hC, fun x hx_cont hx_deriv t ht ↦ ?_⟩
    have huniq := eq_exp_smul_mulVecC_of_hasDerivAt_zero ht
      (hx_cont.mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ hx_deriv s hs.1) t ⟨ht, le_rfl⟩
    rw [sub_zero] at huniq
    rw [huniq]
    exact hexp t ht (x 0)

end ExponentialStabilization

/-! ### 3. Complex Hurwitz Stability -/

section ComplexHurwitz

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex Hurwitz stability: every root of `M.charpoly` has strictly negative real part. -/
def IsHurwitzComplex (M : Matrix n n ℂ) : Prop :=
  ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0

/-- Defining characterization of `IsHurwitzComplex`. -/
theorem isHurwitzComplex_def (M : Matrix n n ℂ) :
    IsHurwitzComplex M ↔ ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0 := by rfl

/-- Conjugate-transpose preserves `IsHurwitzComplex`. -/
theorem isHurwitzComplex_conjTranspose_iff (M : Matrix n n ℂ) :
    IsHurwitzComplex Mᴴ ↔ IsHurwitzComplex M := by
  have hchar : Mᴴ.charpoly = M.charpoly.map (starRingEnd ℂ) := by
    change ((Mᵀ).map (starRingEnd ℂ)).charpoly = _
    rw [Matrix.charpoly_map, Matrix.charpoly_transpose]
  constructor <;> intro h z hz
  · have hstar : Mᴴ.charpoly.eval (star z) = 0 := by
      rw [hchar]
      change (M.charpoly.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) z) = 0
      rw [Polynomial.eval_map_apply, hz, map_zero]
    simpa [Complex.star_def, Complex.conj_re] using h (star z) hstar
  · have hstar : M.charpoly.eval (star z) = 0 := by
      rw [hchar] at hz
      have hsub : (M.charpoly.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) (star z)) = 0 := by
        simpa [Complex.star_def] using hz
      rw [Polynomial.eval_map_apply] at hsub
      exact (starRingEnd ℂ).map_eq_zero_iff.mp hsub
    simpa [Complex.star_def, Complex.conj_re] using h (star z) hstar

/-- For every `A : Matrix n n ℂ`, there exists `ρ > 0` such that `-(ρ : ℂ) • 1 - A` is complex
Hurwitz stable. -/
theorem exists_pos_isHurwitzComplex_neg_smul_sub (A : Matrix n n ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsHurwitzComplex (-(ρ : ℂ) • 1 - A) := by
  let ρ : ℝ := 1 + (A.charpoly.roots.map fun w : ℂ ↦ |w.re|).sum
  have hsum_nn : 0 ≤ (A.charpoly.roots.map fun w : ℂ ↦ |w.re|).sum :=
    Multiset.sum_nonneg fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨w, _, rfl⟩
      exact abs_nonneg _
  have hρ : 0 < ρ := by linarith
  refine ⟨ρ, hρ, fun z hz ↦ ?_⟩
  have hdet0 : (z • (1 : Matrix n n ℂ) - (-(ρ : ℂ) • 1 - A)).det = 0 := by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hz
    exact hz
  have hmat : z • (1 : Matrix n n ℂ) - (-(ρ : ℂ) • 1 - A) =
      -((-(z + (ρ : ℂ))) • (1 : Matrix n n ℂ) - A) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [hmat, Matrix.det_neg, mul_eq_zero] at hdet0
  have hneg_ne : (-1 : ℂ) ^ Fintype.card n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdetA : ((-(z + (ρ : ℂ))) • (1 : Matrix n n ℂ) - A).det = 0 :=
    hdet0.resolve_left hneg_ne
  have hroot : (-(z + (ρ : ℂ))) ∈ A.charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero, Polynomial.IsRoot,
      Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    exact hdetA
  have hle : |(-(z + (ρ : ℂ))).re| ≤ (A.charpoly.roots.map fun w : ℂ ↦ |w.re|).sum :=
    Multiset.single_le_sum (fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨w, _, rfl⟩
      exact abs_nonneg _) _ (Multiset.mem_map.mpr ⟨_, hroot, rfl⟩)
  have habs : |-(z.re + ρ)| ≤ ρ - 1 := by
    simpa [ρ, Complex.neg_re, Complex.add_re, Complex.ofReal_re] using hle
  linarith [neg_le_abs (-(z.re + ρ))]

section L2OpDecay

open scoped Matrix.Norms.L2Operator

/-- $L^2$-operator exponential decay for complex Hurwitz matrices. -/
theorem IsHurwitzComplex.exists_l2_opNorm_exp_smul_le {M : Matrix n n ℂ} (hM : IsHurwitzComplex M) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • M)‖ ≤ K * Real.exp (-α * t) := by
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  let φ : Matrix n n ℂ →ₐ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).toAlgEquiv.toAlgHom
  have hchar : Polynomial.aeval T M.charpoly = 0 := by
    have hA : Polynomial.aeval M M.charpoly = 0 := M.aeval_self_charpoly
    have hmap := congrArg φ hA
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at hmap
    exact hmap
  obtain ⟨K, α, hK, hα, hdecay⟩ :=
    ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero' T hchar hM
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := .restrictScalars ℚ ℂ _
  have hcont : Continuous (φ.toRingHom) :=
    φ.toLinearMap.continuous_of_finiteDimensional
  have hexp : Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • M)) =
      NormedSpace.exp ((t : ℂ) • T) := by
    change φ.toRingHom (NormedSpace.exp ((t : ℂ) • M)) = NormedSpace.exp ((t : ℂ) • T)
    rw [NormedSpace.map_exp φ.toRingHom hcont]
    congr 1
    exact map_smul φ (t : ℂ) M
  rw [← Matrix.l2_opNorm_toEuclideanCLM, hexp]
  exact hdecay t ht

/-- Under `IsHurwitzComplex M`, `NormedSpace.exp ((t : ℂ) • M)` converges to `0` as `t → +∞`. -/
theorem IsHurwitzComplex.tendsto_exp_smul_atTop_zero {M : Matrix n n ℂ} (hM : IsHurwitzComplex M) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • M)) atTop (𝓝 0) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hM.exists_l2_opNorm_exp_smul_le
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp ((t : ℂ) • M)) i j).trans
      (hdecay t ht)
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul K

end L2OpDecay

end ComplexHurwitz

/-! ### 4. Hermitian Lyapunov Coercivity and Exponential Stabilization -/

section HermitianLyapunovHelpers

variable {n : Type*} [Fintype n]

/-- For a Hermitian positive definite matrix `P : Matrix n n ℂ`, there exist constants
`0 < c₁, c₂` such that `c₁ * euclideanNormSq x ≤ (star x ⬝ᵥ (P *ᵥ x)).re ≤ c₂ * euclideanNormSq x`
for all `x : n → ℂ`. -/
theorem exists_pos_normSq_le_re_dotProduct_mulVec_le {P : Matrix n n ℂ} (hP : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : n → ℂ, c₁ * euclideanNormSq x ≤ (star x ⬝ᵥ (P *ᵥ x)).re ∧
        (star x ⬝ᵥ (P *ᵥ x)).re ≤ c₂ * euclideanNormSq x := by
  classical
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · refine ⟨1, 1, one_pos, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · let eigs : Finset ℝ := Finset.univ.image hP.1.eigenvalues
    have heigs_ne : eigs.Nonempty := Finset.univ_nonempty.image _
    let c₁ : ℝ := eigs.min' heigs_ne
    let c₂ : ℝ := eigs.max' heigs_ne
    have hc₁ : 0 < c₁ := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem eigs heigs_ne)
      dsimp [c₁]
      rw [← hi]
      exact hP.eigenvalues_pos i
    have hc₂ : 0 < c₂ := by
      have hc₁₂ : c₁ ≤ c₂ := Finset.min'_le eigs _ (Finset.max'_mem eigs heigs_ne)
      exact lt_of_lt_of_le hc₁ hc₁₂
    refine ⟨c₁, c₂, hc₁, hc₂, fun x ↦ ?_⟩
    let U : Matrix n n ℂ := hP.1.eigenvectorUnitary
    let y : n → ℂ := Uᴴ *ᵥ x
    have hUUH : U * Uᴴ = 1 := by
      change (hP.1.eigenvectorUnitary : Matrix n n ℂ) *
        star (hP.1.eigenvectorUnitary : Matrix n n ℂ) = 1
      exact Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
    have hy_norm : euclideanNormSq y = euclideanNormSq x := by
      rw [euclideanNormSq_eq_re_dotProduct, euclideanNormSq_eq_re_dotProduct]
      congr 1
      calc star y ⬝ᵥ y
          = (star x ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ x) := by
            dsimp [y]
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by
            rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
        _ = star x ⬝ᵥ x := by
            rw [hUUH, Matrix.one_mulVec]
    have hdiag : P = U * (Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * Uᴴ) := by
      have hspec := hP.1.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        using hspec
    have hquad : star x ⬝ᵥ (P *ᵥ x) =
        ∑ i : n, (hP.1.eigenvalues i : ℂ) * (star (y i) * y i) := by
      calc star x ⬝ᵥ (P *ᵥ x)
          = star x ⬝ᵥ (U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) *ᵥ y)) := by
            conv_lhs => rw [hdiag]
            simp only [y, Matrix.mulVec_mulVec]
        _ = (star x ᵥ* U) ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) *ᵥ y) := by
            rw [Matrix.dotProduct_mulVec]
        _ = star y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) *ᵥ y) := by
            dsimp [y]
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = ∑ i : n, star (y i) * ((hP.1.eigenvalues i : ℂ) * y i) := by
            simp [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply]
        _ = ∑ i : n, (hP.1.eigenvalues i : ℂ) * (star (y i) * y i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    have hre : (star x ⬝ᵥ (P *ᵥ x)).re = ∑ i : n, hP.1.eigenvalues i * ‖y i‖ ^ 2 := by
      rw [hquad, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : star (y i) * y i = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsq, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [hre, ← hy_norm, euclideanNormSq_def, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (Finset.min'_le eigs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (Finset.le_max' eigs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (sq_nonneg _)

/-- Derivative of the real-valued Hermitian quadratic energy `t ↦ (star (x t) ⬝ᵥ (P *ᵥ x t)).re`
along a differentiable curve `x` with `HasDerivAt x x' t` when `P` is Hermitian. -/
theorem hasDerivAt_re_star_dotProduct_mulVec {P : Matrix n n ℂ} (hP : P.IsHermitian)
    {x : ℝ → n → ℂ} {x' : n → ℂ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s : ℝ ↦ (star (x s) ⬝ᵥ (P *ᵥ x s)).re)
      (2 * (star x' ⬝ᵥ (P *ᵥ x t)).re) t := by
  have hstar : HasDerivAt (fun s : ℝ ↦ star (x s)) (star x') t := by
    change HasDerivAt (fun s : ℝ ↦ fun i : n ↦ star (x s i)) (fun i : n ↦ star (x' i)) t
    rw [hasDerivAt_pi]
    intro i
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.mp hx) i)
  have hPx : HasDerivAt (fun s : ℝ ↦ P *ᵥ x s) (P *ᵥ x') t :=
    (mulVecRealCLMC P).hasFDerivAt.comp_hasDerivAt t hx
  have hdot : HasDerivAt (fun s : ℝ ↦ star (x s) ⬝ᵥ (P *ᵥ x s))
      (∑ i : n, (star (x' i) * (P *ᵥ x t) i + star (x t i) * (P *ᵥ x') i)) t := by
    change HasDerivAt (fun s : ℝ ↦ ∑ i : n, star (x s i) * (P *ᵥ x s) i) _ t
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_pi.mp hstar) i).mul ((hasDerivAt_pi.mp hPx) i)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdot
  refine hre.congr_deriv ?_
  change (∑ i : n, (star (x' i) * (P *ᵥ x t) i + star (x t i) * (P *ᵥ x') i)).re =
    2 * (star x' ⬝ᵥ (P *ᵥ x t)).re
  have hcomm : star (x t) ⬝ᵥ (P *ᵥ x') = star (star x' ⬝ᵥ (P *ᵥ x t)) :=
    (hP.star_dotProduct_mulVec_comm x' (x t)).symm
  have hsum : (∑ i : n, (star (x' i) * (P *ᵥ x t) i + star (x t i) * (P *ᵥ x') i)) =
      star x' ⬝ᵥ (P *ᵥ x t) + star (x t) ⬝ᵥ (P *ᵥ x') := by
    rw [Finset.sum_add_distrib]
    rfl
  rw [hsum, Complex.add_re, hcomm, Complex.star_def, Complex.conj_re]
  ring

/-- Exponential energy decay from a Lyapunov differential inequality `V' ≤ -2 * μ * V` on
`(0, ∞)` when `V` is continuous on `[0, ∞)`. -/
theorem lyapunov_energy_le_of_deriv_le {V : ℝ → ℝ} {μ : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici 0))
    (hV_deriv : ∀ t > 0, ∃ V', HasDerivAt V V' t ∧ V' ≤ -2 * μ * V t) :
    ∀ t ≥ 0, V t ≤ Real.exp (-2 * μ * t) * V 0 := by
  classical
  let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * s) * V s
  let V' : ℝ → ℝ := fun s ↦ if h : 0 < s then Classical.choose (hV_deriv s h) else 0
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hV_cont
  have hφ_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt φ (Real.exp (2 * μ * s) * (V' s + 2 * μ * V s))
        (interior (Set.Ici (0 : ℝ))) s := by
    intro s hs
    have hs_pos : 0 < s := by simpa [interior_Ici] using hs
    have hV'_spec := (Classical.choose_spec (hV_deriv s hs_pos)).1
    have hV's : V' s = Classical.choose (hV_deriv s hs_pos) := by simp [V', hs_pos]
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * μ * r))
        (Real.exp (2 * μ * s) * (2 * μ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * μ)).exp
    have hprod := (hexp.mul hV'_spec).hasDerivWithinAt (s := interior (Set.Ici (0 : ℝ)))
    refine hprod.congr_deriv ?_
    rw [hV's]
    ring
  have hφ_nonpos : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      Real.exp (2 * μ * s) * (V' s + 2 * μ * V s) ≤ 0 := by
    intro s hs
    have hs_pos : 0 < s := by simpa [interior_Ici] using hs
    have hV'_le := (Classical.choose_spec (hV_deriv s hs_pos)).2
    have hV's : V' s = Classical.choose (hV_deriv s hs_pos) := by simp [V', hs_pos]
    have hsum : V' s + 2 * μ * V s ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum
  have hφ_anti : AntitoneOn φ (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hφ_cont hφ_deriv hφ_nonpos
  intro t ht
  have hle : φ t ≤ φ 0 := hφ_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  dsimp only [φ] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  calc V t = Real.exp (-2 * μ * t) * (Real.exp (2 * μ * t) * V t) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (-2 * μ * t) * V 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Reusable quadratic Lyapunov stabilization criterion: if `P : Matrix n n ℂ` is positive definite
and `(star ((A + B * K) *ᵥ z) ⬝ᵥ (P *ᵥ z)).re ≤ -μ * (star z ⬝ᵥ (P *ᵥ z)).re` for all `z`, then
`K` asymptotically exponentially stabilizes `(A, B)` with rate `μ > 0`. -/
theorem asymptoticallyExponentiallyStabilizesWithRate_of_lyapunov {m : Type*}
    [Fintype m] {A : Matrix n n ℂ} {B : Matrix n m ℂ} {K : Matrix m n ℂ} {P : Matrix n n ℂ}
    {μ : ℝ} (hμ : 0 < μ) (hP : P.PosDef)
    (hdiss : ∀ z : n → ℂ,
      (star ((A + B * K) *ᵥ z) ⬝ᵥ (P *ᵥ z)).re ≤ -μ * (star z ⬝ᵥ (P *ᵥ z)).re) :
    AsymptoticallyExponentiallyStabilizesWithRate A B K μ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcoerc⟩ := exists_pos_normSq_le_re_dotProduct_mulVec_le hP
  refine ⟨hμ, Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁),
    fun x hx_cont hx_deriv t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ (star (x s) ⬝ᵥ (P *ᵥ x s)).re
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    Complex.continuous_re.comp_continuousOn
      ((continuous_fst.dotProduct continuous_snd).comp_continuousOn
        ((continuous_star.comp_continuousOn hx_cont).prodMk
          ((mulVecRealCLMC P).continuous.comp_continuousOn hx_cont)))
  have hV_deriv : ∀ s > 0, ∃ V', HasDerivAt V V' s ∧ V' ≤ -2 * μ * V s := by
    intro s hs
    have hd := hasDerivAt_re_star_dotProduct_mulVec hP.isHermitian (hx_deriv s hs)
    refine ⟨_, hd, ?_⟩
    have hle := mul_le_mul_of_nonneg_left (hdiss (x s)) (by positivity : (0 : ℝ) ≤ 2)
    simpa [V, mul_assoc, mul_left_comm, mul_comm] using hle
  have hdec := lyapunov_energy_le_of_deriv_le hV_cont hV_deriv t ht
  have hlow : c₁ * euclideanNormSq (x t) ≤ V t := (hcoerc (x t)).1
  have hup : V 0 ≤ c₂ * euclideanNormSq (x 0) := (hcoerc (x 0)).2
  have hexp_mul : Real.exp (-2 * μ * t) = Real.exp (-μ * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsq : euclideanNorm (x t) ^ 2 ≤ (Real.sqrt (c₂ / c₁) * Real.exp (-μ * t) *
      euclideanNorm (x 0)) ^ 2 := by
    rw [euclideanNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le),
      ← hexp_mul, euclideanNorm_sq]
    have h1 : euclideanNormSq (x t) ≤ (Real.exp (-2 * μ * t) * (c₂ * euclideanNormSq (x 0))) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by rw [mul_comm]; exact hlow.trans (hdec.trans
        (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)))
    refine h1.trans_eq ?_
    field_simp [hc₁.ne']
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (euclideanNorm_nonneg _))

end HermitianLyapunovHelpers

end Papers.arxiv_2402_10489
