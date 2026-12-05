module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2404_13429.PeriodicOU

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Covariance Recursion, Stationary Series, Lyapunov BVP, and Kronecker Inverse

Multi-period covariance recursion, stationary infinite-series covariance, asymptotic convergence,
periodic Lyapunov boundary-value problem uniqueness, and bordered Kronecker inverse formula along
hyperbolic periodic orbits (Ahsan, Dankowicz, and Kuehn, `arXiv:2404.13429v1`, second half of
Section 2.1.2) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.covEvol_natCast_succ`: Lemma 2.12.
* `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.IsTransversallyStable`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.stationaryInitCov`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.exists_stationary_initCov`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.tendsto_covEvol_sub_stationaryInitCov`:
  Proposition 2.13 (`\label{prop: perorbseries}`, `\label{eq:C0explicit}`) and Corollary 2.14.
* `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.periodicCov`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.lyapunovRHS`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.eq_zero_of_periodic_lyapunov`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.existsUnique_periodic_lyapunov_zero`:
  Proposition 2.15 (`\label{prop: perorbbvp}`, `\label{eq:covardiff}`).
* `Papers.«arxiv-2404.13429».vecMat`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.borderedLyapunovMat`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.isUnit_borderedLyapunovMat`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.borderedLyapunovMat_inv_mulVec_periodicCov`:
  Corollary 2.16 (`\label{cor:perorbinvform}`).

## Source correspondence

- `arXiv:2404.13429v1`, Section 2.1.2 (lines 457–539 of `AhsanDankowiczKuehn.tex`): Lemma 2.12,
  `\label{prop: perorbseries}`, `\label{eq:C0explicit}`, Corollary 2.14,
  `\label{prop: perorbbvp}`, `\label{eq:covardiff}`, `\label{cor:perorbinvform}`.

## Formalization notes

- **Section 2.1.2, Corollary 2.16, lines 531 and 535 (`arXiv:2404.13429v1`)**: `(531)` omits the
  period factor $T$ multiplying $Q(0) X(1) \mathcal{I} X^{\mathsf{T}}(1) Q^{\mathsf{T}}(0)$ (from
  Lemma 2.12 `(464)` at $C(1) = C(0)$), and `(535)` writes $I_{2n}$ for $I_{n^2}$. Both are
  repaired in `borderedLyapunovMat` and `borderedLyapunovMat_inv_mulVec_periodicCov`; see
  `Papers/arxiv-2404.13429/PeriodicExamples.lean` and `README.md#formalization-notes`.
- **Section 2.1.2, Proof of Proposition 2.13, `(498)` (`arXiv:2404.13429v1`)**: For $b \neq 0$,
  conjugating `(494)` by $X(1)$ retains $b f(\gamma(0)) f(\gamma(0))^{\mathsf{T}}$
  (`fundMat_one_mul_stationaryInitCov`).
-/

public section

open Filter Set MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.Operator Kronecker RealInnerProductSpace Topology

namespace Papers.arxiv_2404_13429

section MatrixHelpers

private noncomputable def matrixPiCLE (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def matrixEntryCLM (a b : ℕ) (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ) i)).comp
    (matrixPiCLE a b).toContinuousLinearMap

private theorem continuous_matrix_iff {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} : Continuous M ↔ ∀ i j, Continuous (fun x ↦ M x i j) :=
  ⟨fun hM i j ↦ (matrixEntryCLM a b i j).continuous.comp hM,
    fun h ↦ (matrixPiCLE a b).symm.continuous.comp (continuous_pi fun i ↦ continuous_pi (h i))⟩

private theorem continuous_matrix_mul {X : Type*} [TopologicalSpace X] {a b c : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} {B : X → Matrix (Fin b) (Fin c) ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ A x * B x) := by
  rw [continuous_matrix_iff]; intro i k; simp only [Matrix.mul_apply]
  have := fun j : Fin b ↦ (continuous_matrix_iff.mp hA i j).mul (continuous_matrix_iff.mp hB j k)
  fun_prop

private theorem continuous_matrix_transpose {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} (hA : Continuous A) : Continuous (fun x ↦ (A x)ᵀ) :=
  continuous_matrix_iff.mpr fun i j ↦ continuous_matrix_iff.mp hA j i

private theorem intervalIntegral_matrix_apply {a b : ℕ} {φ : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hφ : Continuous φ) (u v : ℝ) (i : Fin a) (k : Fin b) :
    (∫ s in u..v, φ s) i k = ∫ s in u..v, φ s i k :=
  ((matrixEntryCLM a b i k).intervalIntegral_comp_comm (hφ.intervalIntegrable u v)).symm

private theorem norm_transpose_le (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Mᵀ‖ ≤ (n : ℝ) * ‖M‖ := by
  have hnn : ‖Mᵀ‖₊ ≤ n • ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]; refine Finset.sup_le fun i _ ↦ ?_
    exact (Finset.sum_le_sum fun j _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm M j i).trans_eq
      (by simp)
  simpa [nsmul_eq_mul] using NNReal.coe_le_coe.mpr hnn

private theorem conj_mul {n : ℕ} (A B M : Matrix (Fin n) (Fin n) ℝ) :
    A * (B * M * Bᵀ) * Aᵀ = (A * B) * M * (A * B)ᵀ := by simp only [Matrix.transpose_mul, mul_assoc]

private theorem norm_conj_le (n : ℕ) (A M : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * M * Aᵀ‖ ≤ (n : ℝ) * ‖A‖ ^ 2 * ‖M‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (norm_transpose_le n A) (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

private theorem hasDerivAt_integral_matrix {a b : ℕ} {φ : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hφ : Continuous φ) (t : ℝ) : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, φ u) (φ t) t := by
  have hc := (matrixPiCLE a b).continuous.comp hφ
  have hpi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  refine (((matrixPiCLE a b).symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv
    ((matrixPiCLE a b).symm_apply_apply (φ t))).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_def]; ext i j; rw [intervalIntegral_matrix_apply hφ 0 s i j]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ)
      i)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 s)

end MatrixHelpers

namespace HyperbolicPeriodicOrbit

variable {n m : ℕ} (o : HyperbolicPeriodicOrbit n)

/-! ### Part 3: Lemma 2.12 — Multi-Period Covariance Recursion & Semigroup Shift -/

/-- Monodromy commutation $X(1) Q(0) = Q(0) X(1)$. -/
theorem monodromy_mul_proj0 : o.fundMat 1 * o.proj0 = o.proj0 * o.fundMat 1 := by
  have h1 := o.fundMat_mul_proj0 1
  rwa [show o.proj 1 = o.proj0 by simpa using o.isPeriodic_proj 0] at h1

/-- Multi-period continuous-time shift identity $C(\tau + k) = C_{C(k)}(\tau)$ for
$k \in \mathbb{N}$. -/
theorem covEvol_add_natCast {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hF : Continuous F) (C₀ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (k : ℕ) :
    o.covEvol F C₀ (τ + k) = o.covEvol F (o.covEvol F C₀ k) τ := by
  have hg_cont : Continuous (fun s ↦ o.noiseG F s * (o.noiseG F s)ᵀ) :=
    continuous_matrix_mul (o.continuous_noiseG hF)
      (continuous_matrix_transpose (o.continuous_noiseG hF))
  have hadj : (∫ s in (0 : ℝ)..(τ + k), o.noiseG F s * (o.noiseG F s)ᵀ) =
      (∫ s in (0 : ℝ)..(k : ℝ), o.noiseG F s * (o.noiseG F s)ᵀ) +
        ∫ s in ((0 : ℝ) + k)..(τ + k), o.noiseG F s * (o.noiseG F s)ᵀ := by
    simpa only [zero_add] using (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 k) (hg_cont.intervalIntegrable k (τ + k))).symm
  have hQτk : o.proj (τ + k) = o.proj τ := by simpa using o.isPeriodic_proj.nat_mul k τ
  have hQX : o.proj τ * o.fundMat τ = o.fundMat τ * o.proj0 := (o.fundMat_mul_proj0 τ).symm
  have hQXt : (o.fundMat τ)ᵀ * (o.proj τ)ᵀ = o.proj0ᵀ * (o.fundMat τ)ᵀ := by
    rw [← Matrix.transpose_mul, hQX, Matrix.transpose_mul]
  rw [covEvol_def, o.fundMat_add_natCast, hQτk, hadj, covEvol_def, covEvol_def, o.proj_natCast k,
    mul_add, add_mul, add_mul, smul_add]
  set I0k := ∫ s in (0 : ℝ)..(k : ℝ), o.noiseG F s * (o.noiseG F s)ᵀ
  set Ikτ := ∫ s in ((0 : ℝ) + k)..(τ + k), o.noiseG F s * (o.noiseG F s)ᵀ
  have hp1 : o.proj τ * (o.fundMat τ * o.fundMat k) * I0k * (o.fundMat τ * o.fundMat k)ᵀ *
      (o.proj τ)ᵀ = o.fundMat τ * (o.proj0 * o.fundMat k * I0k * (o.fundMat k)ᵀ * o.proj0ᵀ) *
        (o.fundMat τ)ᵀ := by
    calc o.proj τ * (o.fundMat τ * o.fundMat k) * I0k * (o.fundMat τ * o.fundMat k)ᵀ * (o.proj τ)ᵀ
        = (o.proj τ * o.fundMat τ) * o.fundMat k * I0k * (o.fundMat k)ᵀ *
            ((o.fundMat τ)ᵀ * (o.proj τ)ᵀ) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [hQX, hQXt]; simp only [mul_assoc]
  have hp2 : o.proj τ * (o.fundMat τ * o.fundMat k) * Ikτ * (o.fundMat τ * o.fundMat k)ᵀ *
      (o.proj τ)ᵀ = o.proj τ * o.fundMat τ * (∫ s in (0 : ℝ)..τ, o.noiseG F s * (o.noiseG F s)ᵀ) *
        (o.fundMat τ)ᵀ * (o.proj τ)ᵀ := by
    calc o.proj τ * (o.fundMat τ * o.fundMat k) * Ikτ * (o.fundMat τ * o.fundMat k)ᵀ * (o.proj τ)ᵀ
        = o.proj τ * o.fundMat τ * (o.fundMat k * Ikτ * (o.fundMat k)ᵀ) * (o.fundMat τ)ᵀ *
            (o.proj τ)ᵀ := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [o.fundMat_mul_integral_noiseG_add hF k 0 τ]
  rw [hp1, hp2]
  simp only [Matrix.transpose_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

/-- Continuous-time unit-period shift identity $C(\tau + 1) = C_{C(1)}(\tau)$. -/
theorem covEvol_add_one {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hF : Continuous F) (C₀ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    o.covEvol F C₀ (τ + 1) = o.covEvol F (o.covEvol F C₀ 1) τ := by
  simpa using o.covEvol_add_natCast hF C₀ τ 1

/-- **Lemma 2.12** (`(464)`):
$C(k + 1) = X(1) C(k) X^{\mathsf{T}}(1) + T Q(0) X(1) \mathcal{I} X^{\mathsf{T}}(1)
Q^{\mathsf{T}}(0)$. -/
theorem covEvol_natCast_succ {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hF : Continuous F) (C₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    o.covEvol F C₀ ((k + 1 : ℕ) : ℝ) = o.fundMat 1 * o.covEvol F C₀ k * (o.fundMat 1)ᵀ +
      o.T • (o.proj0 * o.fundMat 1 * o.periodNoiseGram F * (o.fundMat 1)ᵀ * o.proj0ᵀ) := by
  have hQ1 : o.proj 1 = o.proj0 := by simpa using o.isPeriodic_proj 0
  rw [Nat.cast_succ, add_comm (k : ℝ) 1, o.covEvol_add_natCast hF C₀ 1 k, covEvol_def, hQ1,
    ← o.periodNoiseGram_def]

/-! ### Part 4: Proposition 2.13 & Corollary 2.14 — Stationary Infinite-Series Covariance -/

/-- Transversal exponential stability `(482)` of a hyperbolic periodic orbit. -/
def IsTransversallyStable : Prop :=
  ∃ M > 0, ∃ τ_tr > 0, ∀ k : ℕ,
    ‖o.fundMat k - Matrix.vecMulVec (o.f (o.γ 0)).ofLp o.w.ofLp‖ ≤ M * Real.exp (-(k : ℝ) / τ_tr)

/-- Explicit definition of `HyperbolicPeriodicOrbit.IsTransversallyStable`. -/
theorem isTransversallyStable_def :
    o.IsTransversallyStable ↔ ∃ M > 0, ∃ τ_tr > 0, ∀ k : ℕ,
      ‖o.fundMat k - Matrix.vecMulVec (o.f (o.γ 0)).ofLp o.w.ofLp‖ ≤
        M * Real.exp (-(k : ℝ) / τ_tr) := by rfl

/-- Multi-period left fixed-point identity $X(k)^{\mathsf{T}} w = w$ for all $k \in \mathbb{N}$. -/
theorem fundMat_natCast_transpose_w (k : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat k)ᵀ o.w = o.w := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, o.fundMat_add_one, Matrix.transpose_mul, map_mul, mul_apply_eq_comp, ih,
      o.monodromy_transpose_w]

/-- Multi-period projected fundamental matrix decomposition
$Q(0) X(k) = X(k) - f(\gamma(0)) w^{\mathsf{T}}$. -/
theorem proj0_mul_fundMat_natCast (k : ℕ) :
    o.proj0 * o.fundMat k = o.fundMat k - Matrix.vecMulVec (o.f (o.γ 0)).ofLp o.w.ofLp := by
  refine eq_of_toEuclideanCLM fun v ↦ ?_
  rw [map_mul, mul_apply_eq_comp, ← o.proj_zero, o.toEuclideanCLM_proj_apply, o.adjointSol_zero,
    ← inner_toEuclideanCLM_transpose, o.fundMat_natCast_transpose_w, map_sub, sub_apply,
    toEuclideanCLM_vecMulVec]

/-- Summability of the infinite series in `(eq:C0explicit)` under `IsTransversallyStable`. -/
theorem summable_stationarySeries (hst : o.IsTransversallyStable)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    Summable fun k : ℕ ↦ o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
      (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ := by
  obtain ⟨M, _, τ_tr, hτ, hbd⟩ := hst; let r : ℝ := Real.exp (-2 / τ_tr)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (a := (-2 : ℝ)) (by norm_num) hτ))).mul_left
    ((n : ℝ) * M ^ 2 * ‖o.periodNoiseGram F‖ * r)) fun k ↦ ?_
  let QXk := o.proj0 * o.fundMat (k + 1 : ℕ)
  have hQXk : ‖QXk‖ ≤ M * Real.exp (-((k + 1 : ℕ) : ℝ) / τ_tr) := by
    simpa [QXk, o.proj0_mul_fundMat_natCast] using hbd (k + 1)
  have hexp : (Real.exp (-((k + 1 : ℕ) : ℝ) / τ_tr)) ^ 2 = r * r ^ k := by
    rw [sq, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [show o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
        (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ =
      QXk * o.periodNoiseGram F * QXkᵀ by simp only [QXk, Matrix.transpose_mul, mul_assoc]]
  exact (norm_conj_le n QXk (o.periodNoiseGram F)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hQXk 2) (Nat.cast_nonneg n)) (norm_nonneg _)).trans_eq
      (by rw [mul_pow, hexp]; ring))

/-- Explicit stationary initial covariance `(eq:C0explicit)` (line 494). -/
noncomputable def stationaryInitCov
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  b • Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp +
    o.T • ∑' k : ℕ, (o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
      (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ)

/-- Explicit definition of `HyperbolicPeriodicOrbit.stationaryInitCov`. -/
theorem stationaryInitCov_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (b : ℝ) :
    o.stationaryInitCov F b = b • Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp +
      o.T • ∑' k : ℕ, (o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
        (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ) := by rfl

/-- Normalization $w^{\mathsf{T}} C(0) w = b$ for `stationaryInitCov`. -/
theorem inner_w_stationaryInitCov (hst : o.IsTransversallyStable)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (b : ℝ) :
    ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.stationaryInitCov F b) o.w⟫ = b := by
  let φ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) M o.w⟫
      map_add' := fun _ _ ↦ by simp [inner_add_right]
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
  have hQt : Matrix.toEuclideanCLM (𝕜 := ℝ) o.proj0ᵀ o.w = 0 := by
    have h := o.proj_transpose_mulVec_adjointSol 0
    rw [o.proj_zero, o.adjointSol_zero, ← Matrix.ofLp_toEuclideanCLM] at h
    exact WithLp.ofLp_injective 2 h
  have htsum : φ (∑' k : ℕ, (o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
      (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ)) = 0 := by
    rw [φ.map_tsum (o.summable_stationarySeries hst F)]
    have h0 (k : ℕ) : φ (o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
        (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ) = 0 := by
      change ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) (_ * o.proj0ᵀ) o.w⟫ = 0
      rw [map_mul, mul_apply_eq_comp, hQt, map_zero, inner_zero_right]
    simp only [h0, tsum_zero]
  change φ (o.stationaryInitCov F b) = b
  rw [stationaryInitCov_def, map_add, map_smul, map_smul, htsum, smul_zero, add_zero]
  change b * ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp) o.w⟫ = b
  have hwf : ⟪o.f (o.γ 0), o.w⟫ = 1 := by rw [real_inner_comm, o.inner_w_f_zero]
  rw [toEuclideanCLM_vecMulVec, inner_smul_right, hwf, o.inner_w_f_zero, mul_one, mul_one]

/-- Repaired conjugation identity `(498)` retaining $b f(\gamma(0)) f^{\mathsf{T}}(\gamma(0))$. -/
theorem fundMat_one_mul_stationaryInitCov (hst : o.IsTransversallyStable)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (b : ℝ) :
    o.fundMat 1 * o.stationaryInitCov F b * (o.fundMat 1)ᵀ =
      b • Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp +
        o.T • ∑' k : ℕ, (o.proj0 * o.fundMat (k + 2 : ℕ) * o.periodNoiseGram F *
          (o.fundMat (k + 2 : ℕ))ᵀ * o.proj0ᵀ) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ o.fundMat 1 * M * (o.fundMat 1)ᵀ
        map_add' := fun _ _ ↦ by simp [mul_add, add_mul], map_smul' := fun _ _ ↦ by simp }
  have hf0 : L (Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp) =
      Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp := eq_of_toEuclideanCLM fun v ↦ by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat 1 *
      Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp * (o.fundMat 1)ᵀ) v = _
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, toEuclideanCLM_vecMulVec, map_smul,
      o.toEuclideanCLM_monodromy_f, ← inner_toEuclideanCLM_transpose, Matrix.transpose_transpose,
      o.toEuclideanCLM_monodromy_f, toEuclideanCLM_vecMulVec]
  have hterm (k : ℕ) : L (o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
      (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ) = o.proj0 * o.fundMat (k + 2 : ℕ) *
        o.periodNoiseGram F * (o.fundMat (k + 2 : ℕ))ᵀ * o.proj0ᵀ := by
    have hXk :
        o.fundMat 1 * (o.proj0 * o.fundMat (k + 1 : ℕ)) = o.proj0 * o.fundMat (k + 2 : ℕ) := by
      rw [← mul_assoc, o.monodromy_mul_proj0, mul_assoc, ← o.fundMat_add_natCast 1 (k + 1),
        show (1 : ℝ) + ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) by push_cast; ring]
    change o.fundMat 1 * (o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
      (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ) * (o.fundMat 1)ᵀ = _
    rw [show o.fundMat 1 * (o.proj0 * o.fundMat (k + 1 : ℕ) * o.periodNoiseGram F *
        (o.fundMat (k + 1 : ℕ))ᵀ * o.proj0ᵀ) * (o.fundMat 1)ᵀ =
      (o.fundMat 1 * (o.proj0 * o.fundMat (k + 1 : ℕ))) * o.periodNoiseGram F *
        (o.fundMat 1 * (o.proj0 * o.fundMat (k + 1 : ℕ)))ᵀ by
      simp only [Matrix.transpose_mul, mul_assoc], hXk]
    simp only [Matrix.transpose_mul, mul_assoc]
  change L (o.stationaryInitCov F b) = _
  rw [stationaryInitCov_def, map_add, map_smul, map_smul, hf0,
    L.map_tsum (o.summable_stationarySeries hst F)]
  simp_rw [hterm]

/-- Fixed-point identity $C(1) = C(0)$ for `stationaryInitCov`. -/
theorem covEvol_stationaryInitCov_one (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F) (b : ℝ) :
    o.covEvol F (o.stationaryInitCov F b) 1 = o.stationaryInitCov F b := by
  have h1 := o.covEvol_natCast_succ hF (o.stationaryInitCov F b) 0
  simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, covEvol_zero] at h1
  rw [h1, o.fundMat_one_mul_stationaryInitCov hst F b, add_assoc, ← smul_add, stationaryInitCov_def]
  congr 2; rw [(o.summable_stationarySeries hst F).tsum_eq_zero_add, add_comm]
  simp only [Nat.zero_add, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
  exact congrArg _ (tsum_congr fun k ↦ by rw [show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring])

/-- Continuous-time `1`-periodicity of `covEvol` initialized at `stationaryInitCov`. -/
theorem periodic_covEvol_stationaryInitCov (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F) (b : ℝ) :
    Function.Periodic (o.covEvol F (o.stationaryInitCov F b)) 1 := fun τ ↦ by
  rw [o.covEvol_add_one hF, o.covEvol_stationaryInitCov_one hst hF]

/-- Discrete stationarity $C(k) = C(0)$ for all $k \in \mathbb{N}$ at `stationaryInitCov`. -/
theorem covEvol_stationaryInitCov_natCast (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F) (b : ℝ)
    (k : ℕ) : o.covEvol F (o.stationaryInitCov F b) k = o.stationaryInitCov F b := by
  simpa using (o.periodic_covEvol_stationaryInitCov hst hF b).nat_mul_eq k

/-- **Proposition 2.13** (`\label{prop: perorbseries}`, line 487). -/
theorem exists_stationary_initCov (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F) (b : ℝ) :
    ∃ C₀ : Matrix (Fin n) (Fin n) ℝ, ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) C₀ o.w⟫ = b ∧
      (∀ k : ℕ, o.covEvol F C₀ k = C₀) ∧ Function.Periodic (o.covEvol F C₀) 1 :=
  ⟨o.stationaryInitCov F b, o.inner_w_stationaryInitCov hst F b,
    o.covEvol_stationaryInitCov_natCast hst hF b, o.periodic_covEvol_stationaryInitCov hst hF b⟩

/-- Exponential decay of $X(\tau) \Delta X(\tau)^{\mathsf{T}}$ as $\tau \to +\infty$ when
$w^{\mathsf{T}} \Delta w = 0$. -/
theorem tendsto_fundMat_conj_of_inner_w_eq_zero (hst : o.IsTransversallyStable)
    {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) Δ o.w⟫ = 0) :
    Tendsto (fun τ : ℝ ↦ o.fundMat τ * Δ * (o.fundMat τ)ᵀ) atTop (𝓝 0) := by
  obtain ⟨M, _, τ_tr, hτ, hbd⟩ := hst
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    o.contDiff_fundMat.continuous.continuousOn
  let B_X := max B₀ 0; let P_w := Matrix.vecMulVec (o.f (o.γ 0)).ofLp o.w.ofLp
  have hPw_zero : P_w * Δ * P_wᵀ = 0 := eq_of_toEuclideanCLM fun v ↦ by
    have hPwt : Matrix.toEuclideanCLM (𝕜 := ℝ) P_wᵀ v = ⟪o.f (o.γ 0), v⟫ • o.w := by
      simp [P_w, toEuclideanCLM_vecMulVec]
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hPwt, map_smul,
      toEuclideanCLM_vecMulVec, inner_smul_right, hΔ, mul_zero, zero_smul, map_zero, zero_apply]
  have hconj_nat (k : ℕ) : ‖o.fundMat k * Δ * (o.fundMat k)ᵀ‖ ≤
      ((n : ℝ) * M ^ 2 * ‖Δ‖ * Real.exp (-(k : ℝ) / τ_tr) +
        M * (‖P_wᵀ‖ + (n : ℝ) * ‖P_w‖) * ‖Δ‖) * Real.exp (-(k : ℝ) / τ_tr) := by
    let R := o.fundMat k - P_w; have hR := hbd k
    have hRt := (norm_transpose_le n R).trans (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n))
    rw [show o.fundMat k * Δ * (o.fundMat k)ᵀ = (R * Δ * Rᵀ + R * Δ * P_wᵀ) + P_w * Δ * Rᵀ by
      rw [show o.fundMat k = R + P_w from (sub_add_cancel _ _).symm, Matrix.transpose_add]
      simp only [add_mul, mul_add, hPw_zero, add_zero]; abel]
    have h1 := (norm_conj_le n R Δ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR 2) (Nat.cast_nonneg n))
      (norm_nonneg _))
    have h2 : ‖R * Δ * P_wᵀ‖ ≤ M * ‖P_wᵀ‖ * ‖Δ‖ * Real.exp (-(k : ℝ) / τ_tr) :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring))
    have h3 : ‖P_w * Δ * Rᵀ‖ ≤ (n : ℝ) * M * ‖P_w‖ * ‖Δ‖ * Real.exp (-(k : ℝ) / τ_tr) :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left hRt (by positivity)).trans_eq (by ring))
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))
  have hexp_lim : Tendsto (fun τ : ℝ ↦ Real.exp (-(⌊τ⌋₊ : ℝ) / τ_tr)) atTop (𝓝 0) :=
    ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (one_div_pos.mpr hτ)) tendsto_natCast_atTop_atTop)).comp
      tendsto_nat_floor_atTop).congr fun τ ↦ by dsimp only [Function.comp_def]; congr 1; ring
  have hg_lim : Tendsto (fun τ : ℝ ↦ (n : ℝ) * B_X ^ 2 *
      (((n : ℝ) * M ^ 2 * ‖Δ‖ * Real.exp (-(⌊τ⌋₊ : ℝ) / τ_tr) +
        M * (‖P_wᵀ‖ + (n : ℝ) * ‖P_w‖) * ‖Δ‖) * Real.exp (-(⌊τ⌋₊ : ℝ) / τ_tr))) atTop (𝓝 0) := by
    simpa using (((hexp_lim.const_mul ((n : ℝ) * M ^ 2 * ‖Δ‖)).add
      tendsto_const_nhds).mul hexp_lim).const_mul ((n : ℝ) * B_X ^ 2)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ hg_lim)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with τ hτ0
  rw [Real.norm_of_nonneg (norm_nonneg _)]; let k : ℕ := ⌊τ⌋₊; let s : ℝ := τ - k
  have hXs : ‖o.fundMat s‖ ≤ B_X := (hB₀ s
    ⟨sub_nonneg.mpr (Nat.floor_le hτ0), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one τ).le⟩).trans
    (le_max_left _ _)
  rw [show o.fundMat τ * Δ * (o.fundMat τ)ᵀ =
      o.fundMat s * (o.fundMat k * Δ * (o.fundMat k)ᵀ) * (o.fundMat s)ᵀ by
    rw [show τ = s + k from (sub_add_cancel τ k).symm, o.fundMat_add_natCast, conj_mul]]
  exact (norm_conj_le n (o.fundMat s) _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hXs 2) (Nat.cast_nonneg n)) (hconj_nat k) (norm_nonneg _)
    (by positivity))

/-- **Corollary 2.14** (lines 502–504). -/
theorem tendsto_covEvol_sub_stationaryInitCov (hst : o.IsTransversallyStable)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) {C₀ : Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ} (hb : ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) C₀ o.w⟫ = b) :
    Tendsto (fun τ : ℝ ↦ o.covEvol F C₀ τ - o.covEvol F (o.stationaryInitCov F b) τ)
      atTop (𝓝 0) := by
  simp_rw [show ∀ τ, o.covEvol F C₀ τ - o.covEvol F (o.stationaryInitCov F b) τ =
    o.fundMat τ * (C₀ - o.stationaryInitCov F b) * (o.fundMat τ)ᵀ from fun τ ↦ by
    simp only [covEvol_def, mul_sub, sub_mul]; abel]
  refine o.tendsto_fundMat_conj_of_inner_w_eq_zero hst ?_
  rw [map_sub, sub_apply, inner_sub_right, hb, o.inner_w_stationaryInitCov hst F b, sub_self]

/-! ### Part 5: Proposition 2.15 — Periodic Lyapunov Boundary-Value Problem -/

/-- Unique `1`-periodic covariance $C_{\mathrm{per}}(\tau)$ (Proposition 2.15, line 508). -/
noncomputable def periodicCov (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := o.covEvol F (o.stationaryInitCov F 0) τ

/-- Explicit definition of `HyperbolicPeriodicOrbit.periodicCov`. -/
theorem periodicCov_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (τ : ℝ) :
    o.periodicCov F τ = o.covEvol F (o.stationaryInitCov F 0) τ := by rfl

/-- Right-hand side of the periodic Lyapunov differential equation `(eq:covardiff)` (line 511). -/
noncomputable def lyapunovRHS (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (a t : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.varCoeff t * C + C * (o.varCoeff t)ᵀ +
    o.T • (o.proj t * F (o.γ t) * (F (o.γ t))ᵀ * (o.proj t)ᵀ +
      a • Matrix.vecMulVec (o.f (o.γ t)).ofLp (o.f (o.γ t)).ofLp)

/-- Explicit definition of `HyperbolicPeriodicOrbit.lyapunovRHS`. -/
theorem lyapunovRHS_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (a t : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    o.lyapunovRHS F a t C = o.varCoeff t * C + C * (o.varCoeff t)ᵀ +
      o.T • (o.proj t * F (o.γ t) * (F (o.γ t))ᵀ * (o.proj t)ᵀ +
        a • Matrix.vecMulVec (o.f (o.γ t)).ofLp (o.f (o.γ t)).ofLp) := by rfl

/-- Time derivative of `covEvol F C₀` satisfies the periodic Lyapunov ODE with $a = 0$. -/
theorem hasDerivAt_covEvol {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hF : Continuous F) (C₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (o.covEvol F C₀) (o.lyapunovRHS F 0 t (o.covEvol F C₀ t)) t := by
  let g (s : ℝ) := o.noiseG F s * (o.noiseG F s)ᵀ
  have hg : Continuous g := continuous_matrix_mul (o.continuous_noiseG hF)
    (continuous_matrix_transpose (o.continuous_noiseG hF))
  let Ct (s : ℝ) := C₀ + o.T • (o.proj0 * (∫ u in (0 : ℝ)..s, g u) * o.proj0ᵀ)
  have hcov_eq : o.covEvol F C₀ = fun s ↦ (o.fundMat s * Ct s) * (o.fundMat s)ᵀ := by
    ext s i j
    have hQX := (o.fundMat_mul_proj0 s).symm
    have hQXt : (o.fundMat s)ᵀ * (o.proj s)ᵀ = o.proj0ᵀ * (o.fundMat s)ᵀ := by
      rw [← Matrix.transpose_mul, hQX, Matrix.transpose_mul]
    have hmat : o.covEvol F C₀ s = (o.fundMat s * Ct s) * (o.fundMat s)ᵀ := by
      rw [covEvol_def, hQX, show (o.fundMat s * o.proj0 * ∫ (u : ℝ) in 0..s, g u) *
            (o.fundMat s)ᵀ * (o.proj s)ᵀ =
          o.fundMat s * (o.proj0 * (∫ (u : ℝ) in 0..s, g u) * ((o.fundMat s)ᵀ * (o.proj s)ᵀ)) by
        simp only [g, mul_assoc], hQXt]
      simp only [Ct, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    exact congrFun (congrFun hmat i) j
  have hCt_d : HasDerivAt Ct (o.T • (o.proj0 * g t * o.proj0ᵀ)) t :=
    ((((hasDerivAt_integral_matrix hg t).const_mul o.proj0).mul_const o.proj0ᵀ).const_smul
      o.T).const_add C₀
  rw [hcov_eq]
  refine (((o.hasDerivAt_fundMat t).mul hCt_d).mul
    (hasDerivAt_transpose_mat (o.hasDerivAt_fundMat t))).congr_deriv ?_
  have hXG : o.fundMat t * o.noiseG F t = F (o.γ t) := by
    rw [o.noiseG_def, ← Matrix.mul_assoc, o.fundMat_mul_inv, Matrix.one_mul]
  have hnoise : o.fundMat t * (o.T • (o.proj0 * g t * o.proj0ᵀ)) * (o.fundMat t)ᵀ =
      o.T • (o.proj t * F (o.γ t) * (F (o.γ t))ᵀ * (o.proj t)ᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    calc o.fundMat t * (o.proj0 * g t * o.proj0ᵀ) * (o.fundMat t)ᵀ
        = ((o.fundMat t * o.proj0) * o.noiseG F t) *
            ((o.fundMat t * o.proj0) * o.noiseG F t)ᵀ := by
          dsimp only [g]
          rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [o.fundMat_mul_proj0 t, Matrix.mul_assoc (o.proj t), hXG]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [lyapunovRHS_def, zero_smul, add_zero, ← hnoise]
  simp only [Pi.mul_apply, Matrix.transpose_mul, add_mul, Matrix.mul_assoc]; abel

/-- Adjoint quadratic rate identity `(518)` (line 518). -/
theorem hasDerivAt_inner_adjointSol_of_lyapunov
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {a : ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hC : HasDerivAt C (o.lyapunovRHS F a t (C t)) t) :
    HasDerivAt (fun s ↦ ⟪o.adjointSol s, Matrix.toEuclideanCLM (𝕜 := ℝ) (C s) (o.adjointSol s)⟫)
      (a * o.T) t := by
  refine (HasDerivAt.inner ℝ (o.hasDerivAt_adjointSol t)
    (hasDerivAt_toEuclideanCLM_apply hC (o.hasDerivAt_adjointSol t))).congr_deriv ?_
  have hQt : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)ᵀ (o.adjointSol t) = 0 :=
    WithLp.ofLp_injective 2 (o.proj_transpose_mulVec_adjointSol t)
  have hfa : ⟪o.f (o.γ t), o.adjointSol t⟫ = 1 := by rw [real_inner_comm, o.inner_adjointSol_f t]
  rw [lyapunovRHS_def]
  simp only [map_add, map_smul, map_mul, map_neg, map_zero, add_apply, FunLike.coe_smul,
    Pi.smul_apply, mul_apply_eq_comp, inner_add_right, inner_smul_right, inner_neg_left,
    inner_neg_right, ← inner_toEuclideanCLM_transpose (o.varCoeff t), hQt, zero_add,
    toEuclideanCLM_vecMulVec, hfa, o.inner_adjointSol_f t]; ring

/-- **Proposition 2.15(i)** (lines 513 & 520): if a `1`-periodic differentiable curve $C$ solves
`(eq:covardiff)`, then $a = 0$. -/
theorem eq_zero_of_periodic_lyapunov {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {a : ℝ} {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC_ode : ∀ t, HasDerivAt C (o.lyapunovRHS F a t (C t)) t) (hC_per : Function.Periodic C 1) :
    a = 0 := by
  let φ (s : ℝ) : ℝ := ⟪o.adjointSol s, Matrix.toEuclideanCLM (𝕜 := ℝ) (C s) (o.adjointSol s)⟫
  have hφ_d (t : ℝ) : HasDerivAt (fun s ↦ φ s - (a * o.T) * s) 0 t :=
    ((o.hasDerivAt_inner_adjointSol_of_lyapunov (hC_ode t)).sub
      (((hasDerivAt_id t).const_mul (a * o.T)).congr_deriv (mul_one _))).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hφ_d t).differentiableAt)
    (fun t ↦ (hφ_d t).deriv) 1 0
  have hφ10 : φ 1 = φ 0 := by
    simp only [φ]
    rw [show o.adjointSol 1 = o.adjointSol 0 by simpa using o.adjointSol_periodic 0,
      show C 1 = C 0 by simpa using hC_per 0]
  exact (mul_eq_zero.mp (by linarith : a * o.T = 0)).resolve_right o.hT.ne'

/-- Variation-of-constants representation `(522)` when $a = 0$. -/
theorem eq_covEvol_of_lyapunov_zero {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hF : Continuous F) {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC_ode : ∀ t, HasDerivAt C (o.lyapunovRHS F 0 t (C t)) t) : C = o.covEvol F (C 0) := by
  let D (s : ℝ) := C s - o.covEvol F (C 0) s
  let Z (s : ℝ) := (o.fundMatInv s * D s) * (o.fundMatInv s)ᵀ
  have hZ_d (t : ℝ) : HasDerivAt Z 0 t := by
    have hD_d : HasDerivAt D (o.varCoeff t * D t + D t * (o.varCoeff t)ᵀ) t :=
      ((hC_ode t).sub (o.hasDerivAt_covEvol hF (C 0) t)).congr_deriv
        (by simp only [D, lyapunovRHS_def, mul_sub, sub_mul]; abel)
    refine (((o.hasDerivAt_fundMatInv t).mul hD_d).mul
      (hasDerivAt_transpose_mat (o.hasDerivAt_fundMatInv t))).congr_deriv ?_
    change ((-(o.fundMatInv t * o.varCoeff t) * D t +
        o.fundMatInv t * (o.varCoeff t * D t + D t * (o.varCoeff t)ᵀ)) * (o.fundMatInv t)ᵀ +
      (o.fundMatInv t * D t) * (-(o.fundMatInv t * o.varCoeff t))ᵀ) = 0
    rw [Matrix.transpose_neg, Matrix.transpose_mul]
    simp only [neg_mul, mul_neg, mul_add, add_mul, mul_assoc]; abel
  have hZ_zero (t : ℝ) : Z t = 0 := by
    simpa [Z, D] using is_const_of_deriv_eq_zero (fun s ↦ (hZ_d s).differentiableAt)
      (fun s ↦ (hZ_d s).deriv) t 0
  ext t i j
  have hDt : D t = 0 := by
    calc D t = (o.fundMat t * o.fundMatInv t) * D t * (o.fundMat t * o.fundMatInv t)ᵀ := by
          simp [o.fundMat_mul_inv]
      _ = o.fundMat t * Z t * (o.fundMat t)ᵀ := by simp only [Z, Matrix.transpose_mul, mul_assoc]
      _ = 0 := by rw [hZ_zero t, mul_zero, zero_mul]
  exact congrFun (congrFun (sub_eq_zero.mp hDt) i) j

/-- **Proposition 2.15(ii)** (`\label{prop: perorbbvp}`, lines 507–514). -/
theorem existsUnique_periodic_lyapunov_zero (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F) :
    ∃! C : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, HasDerivAt C (o.lyapunovRHS F 0 t (C t)) t) ∧
        Function.Periodic C 1 ∧ ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) (C 0) o.w⟫ = 0 := by
  refine ⟨o.periodicCov F, ⟨fun t ↦ o.hasDerivAt_covEvol hF (o.stationaryInitCov F 0) t,
    o.periodic_covEvol_stationaryInitCov hst hF 0, ?_⟩, ?_⟩
  · rw [periodicCov_def, covEvol_zero]; exact o.inner_w_stationaryInitCov hst F 0
  · rintro C ⟨hC_ode, hC_per, hC0⟩
    have hC_eq := o.eq_covEvol_of_lyapunov_zero hF hC_ode
    have hlim := o.tendsto_covEvol_sub_stationaryInitCov hst F hC0
    ext t i j
    have hdiff_per := hC_per.sub (o.periodic_covEvol_stationaryInitCov hst hF 0)
    have hseq : Tendsto (fun k : ℕ ↦ C (t + k) - o.periodicCov F (t + k)) atTop (𝓝 0) := by
      have h2 := hlim.comp (tendsto_atTop_add_const_left atTop t tendsto_natCast_atTop_atTop)
      rwa [← hC_eq] at h2
    have hseq_ij :
        Tendsto (fun k : ℕ ↦ (C (t + k) - o.periodicCov F (t + k)) i j) atTop (𝓝 0) :=
      ((matrixEntryCLM n n i j).continuous.tendsto (0 : Matrix (Fin n) (Fin n) ℝ)).comp hseq
    have hconst_ij : (fun k : ℕ ↦ (C (t + k) - o.periodicCov F (t + k)) i j) =
        fun _ ↦ (C t - o.periodicCov F t) i j := funext fun k ↦ by
      have hk : C (t + k) - o.periodicCov F (t + k) = C t - o.periodicCov F t := by
        simpa [periodicCov_def] using hdiff_per.nat_mul k t
      exact congrFun (congrFun hk i) j
    rw [hconst_ij] at hseq_ij
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hseq_ij)

/-! ### Part 6: Corollary 2.16 — Bordered Kronecker Inverse Formula -/

end HyperbolicPeriodicOrbit

/-- Row-pair matrix vectorization operator $\mathfrak{vec}(M)_{(i, j)} = M_{i j}$. -/
def vecMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) : ℝ := M p.1 p.2

/-- Explicit definition of `vecMat`. -/
theorem vecMat_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) :
    vecMat M p = M p.1 p.2 := by rfl

/-- Kronecker-product vectorization identity $(A \otimes B)\,\mathfrak{vec}(M) =
\mathfrak{vec}(A M B^{\mathsf{T}})$. -/
theorem kronecker_mulVec_vecMat {n : ℕ} (A B M : Matrix (Fin n) (Fin n) ℝ) :
    (A ⊗ₖ B) *ᵥ vecMat M = vecMat (A * M * Bᵀ) := by
  ext ⟨i, j⟩
  simp only [vecMat_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

namespace HyperbolicPeriodicOrbit

variable {n m : ℕ} (o : HyperbolicPeriodicOrbit n)

/-- Repaired `(n² + 1) × (n² + 1)` bordered Kronecker matrix from Corollary 2.16 `(535)`. -/
noncomputable def borderedLyapunovMat :
    Matrix ((Fin n × Fin n) ⊕ Unit) ((Fin n × Fin n) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (1 - o.fundMat 1 ⊗ₖ o.fundMat 1)
    (Matrix.of fun p _ ↦ vecMat (Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp) p)
    (Matrix.of fun _ p ↦ vecMat (Matrix.vecMulVec o.w.ofLp o.w.ofLp) p) 0

/-- Explicit definition of `HyperbolicPeriodicOrbit.borderedLyapunovMat`. -/
theorem borderedLyapunovMat_def :
    o.borderedLyapunovMat = Matrix.fromBlocks (1 - o.fundMat 1 ⊗ₖ o.fundMat 1)
      (Matrix.of fun p _ ↦ vecMat (Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp) p)
      (Matrix.of fun _ p ↦ vecMat (Matrix.vecMulVec o.w.ofLp o.w.ofLp) p) 0 := by rfl

private theorem borderedLyapunovMat_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    o.borderedLyapunovMat *ᵥ Sum.elim (vecMat M) (fun _ ↦ α) =
      Sum.elim (vecMat (M - o.fundMat 1 * M * (o.fundMat 1)ᵀ +
        α • Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp))
        (fun _ ↦ ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) M o.w⟫) := by
  rw [borderedLyapunovMat_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, kronecker_mulVec_vecMat]
    ext p; simp [vecMat_def, Matrix.mulVec, mul_comm]
  · ext ⟨⟩
    simp only [Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
      Matrix.of_apply, vecMat_def, Matrix.vecMulVec_apply, Fintype.sum_prod_type]
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Invertibility of `o.borderedLyapunovMat` under `IsTransversallyStable` (Corollary 2.16). -/
theorem isUnit_borderedLyapunovMat (hst : o.IsTransversallyStable) :
    IsUnit o.borderedLyapunovMat := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  have hdiff : o.borderedLyapunovMat *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (u - v) (Sum.inl (i, j))
  let α : ℝ := (u - v) (Sum.inr ())
  have huv_eq : u - v = Sum.elim (vecMat M) (fun _ ↦ α) := by
    ext x; rcases x with ⟨i, j⟩ | ⟨⟩ <;> rfl
  rw [huv_eq, o.borderedLyapunovMat_mulVec] at hdiff
  have h1 : M - o.fundMat 1 * M * (o.fundMat 1)ᵀ +
      α • Matrix.vecMulVec (o.f (o.γ 0)).ofLp (o.f (o.γ 0)).ofLp = 0 := by
    ext i j; exact congrFun hdiff (Sum.inl (i, j))
  have h2 : ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) M o.w⟫ = 0 := congrFun hdiff (Sum.inr ())
  have hα0 : α = 0 := by
    have hwf : ⟪o.f (o.γ 0), o.w⟫ = 1 := by rw [real_inner_comm, o.inner_w_f_zero]
    have hpair := congrArg (fun N ↦ ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) N o.w⟫) h1
    simpa [toEuclideanCLM_vecMulVec, map_add, map_sub, map_smul, map_mul, map_zero,
      ← inner_toEuclideanCLM_transpose, o.monodromy_transpose_w, h2, hwf, o.inner_w_f_zero,
      inner_add_right, inner_sub_right, inner_smul_right] using hpair
  rw [hα0, zero_smul, add_zero, sub_eq_zero] at h1
  have hMk (k : ℕ) : o.fundMat k * M * (o.fundMat k)ᵀ = M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_comm (k : ℝ) 1, o.fundMat_add_natCast 1 k, ← conj_mul, ih, ← h1]
  have hlim := (o.tendsto_fundMat_conj_of_inner_w_eq_zero hst h2).comp tendsto_natCast_atTop_atTop
  rw [Function.comp_def,
      show (fun k : ℕ ↦ o.fundMat k * M * (o.fundMat k)ᵀ) = fun _ ↦ M from funext hMk] at hlim
  have hM0 : M = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  refine sub_eq_zero.mp ?_; rw [huv_eq, hM0, hα0]; ext x; rcases x with ⟨i, j⟩ | ⟨⟩ <;> rfl

/-- **Corollary 2.16** (`\label{cor:perorbinvform}`, lines 527–538, with repaired period factor $T$
and $I_{n^2}$). -/
theorem borderedLyapunovMat_inv_mulVec_periodicCov (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F) :
    o.borderedLyapunovMat⁻¹ *ᵥ Sum.elim (vecMat (o.T •
        (o.proj0 * o.fundMat 1 * o.periodNoiseGram F * (o.fundMat 1)ᵀ * o.proj0ᵀ))) 0 =
      Sum.elim (vecMat (o.periodicCov F 0)) 0 := by
  have hinv_mul : o.borderedLyapunovMat⁻¹ * o.borderedLyapunovMat = 1 :=
    o.borderedLyapunovMat.nonsing_inv_mul
      ((Matrix.isUnit_iff_isUnit_det _).mp (o.isUnit_borderedLyapunovMat hst))
  have hfixed : o.periodicCov F 0 - o.fundMat 1 * o.periodicCov F 0 * (o.fundMat 1)ᵀ =
      o.T • (o.proj0 * o.fundMat 1 * o.periodNoiseGram F * (o.fundMat 1)ᵀ * o.proj0ᵀ) := by
    have h1 := o.covEvol_natCast_succ hF (o.stationaryInitCov F 0) 0
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, covEvol_zero] at h1
    rw [o.covEvol_stationaryInitCov_one hst hF 0] at h1
    rw [periodicCov_def, covEvol_zero]; nth_rw 1 [h1]; exact add_sub_cancel_left _ _
  have hw0 : ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.periodicCov F 0) o.w⟫ = 0 := by
    rw [periodicCov_def, covEvol_zero]; exact o.inner_w_stationaryInitCov hst F 0
  have hfwd : o.borderedLyapunovMat *ᵥ Sum.elim (vecMat (o.periodicCov F 0)) 0 =
      Sum.elim (vecMat (o.T • (o.proj0 * o.fundMat 1 * o.periodNoiseGram F *
        (o.fundMat 1)ᵀ * o.proj0ᵀ))) 0 := by
    change o.borderedLyapunovMat *ᵥ Sum.elim (vecMat (o.periodicCov F 0)) (fun _ ↦ 0) = _
    rw [o.borderedLyapunovMat_mulVec, zero_smul, add_zero, hfixed, hw0]; rfl
  rw [← hfwd, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]

end HyperbolicPeriodicOrbit

end Papers.arxiv_2404_13429
