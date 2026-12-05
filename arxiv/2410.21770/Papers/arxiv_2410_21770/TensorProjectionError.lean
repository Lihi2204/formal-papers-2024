module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brij Nandan Tripathi, Hanumant Singh
   Shekhawat, Seip Weiland, "Tensor-based empirical interpolation method and its application in
   model reduction", arXiv:2410.21770, https://arxiv.org/abs/2410.21770. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21770.TwoDimDeim

/-!
# Relative Frobenius Error, Benchmark Examples, and Tensor Orthogonal Projection

Formalization of Section 4.1 and Appendix B
of Tripathi, Shekhawat, and Weiland,
*"Tensor-based empirical interpolation method and its application in model reduction"*
(`arXiv:2410.21770`):

1. **Relative average Frobenius norm error and subspace comparison** (`relAvgFrobeniusError`,
   `relAvgFrobeniusError_nonneg`, `relAvgFrobeniusError_self`, `relAvgFrobeniusError_teim_le`,
   `betterApproxSubspace`).
2. **Parameterized 2D benchmark functions (Examples 1 & 2)**:
   `example1Kernel`, `example1Kernel_pos`, `example1GridCoord`, `example1GridCoord_mem_Icc`,
   `example1SnapshotMatrix`, `example1SnapshotTensor`, `example1SnapshotMatrix_frobNorm_pos`,
   `example2Kernel`, `example2Kernel_pos`, `example2GridCoord`, `example2GridCoord_mem_Icc`,
   `example2SnapshotMatrix`, `example2SnapshotMatrix_frobNorm_pos`.
3. **Repaired Appendix B tensor orthogonal projection and vector POD projection**:
   `tensorOrthProjApprox`, `tensorOrthProjApprox_eq_mul_proj`, `tensorOrthProjApprox_idem`,
   `tensorOrthProjApprox_best_approx`, `podVecOrthProjApprox`, `podVecOrthProjApprox_eq`,
   `podVecOrthProjApprox_idem`, and the formal counterexample
   `appendixB_unrepaired_counterexample`.

## Source correspondence

* Section 4.1, eq. (7) & Examples 1–2: `relAvgFrobeniusError`,
  `relAvgFrobeniusError_nonneg`, `relAvgFrobeniusError_self`, `relAvgFrobeniusError_teim_le`,
  `betterApproxSubspace`, `example1Kernel`, `example1GridCoord`, `example1SnapshotMatrix`,
  `example1SnapshotTensor`, `example1SnapshotMatrix_frobNorm_pos`, `example2Kernel`,
  `example2GridCoord`, `example2SnapshotMatrix`, `example2SnapshotMatrix_frobNorm_pos`.
* Appendix B, eq. `\label{eqa1}` (repaired) & vector POD
  projection: `tensorOrthProjApprox`, `tensorOrthProjApprox_eq_mul_proj`,
  `tensorOrthProjApprox_idem`, `tensorOrthProjApprox_best_approx`, `podVecOrthProjApprox`,
  `podVecOrthProjApprox_eq`, `podVecOrthProjApprox_idem`, `appendixB_unrepaired_counterexample`.

## Formalization Notes

* Appendix B (`\label{sec:OrthogonalProjection}`, eq. `\label{eqa1}`) writes
  `Â(t) = U Uᵀ A(t) Vᵀ V`: for orthonormal column bases `U ∈ ℝ^{n₁ × m₁}`, `V ∈ ℝ^{n₂ × m₂}`,
  `Vᵀ V ∈ ℝ^{m₂ × m₂}` is non-conformable for right multiplication on `A(t) ∈ ℝ^{n₁ × n₂}`
  whenever `m₂ ≠ n₂` and fails to equal `V Vᵀ` on proper reduced subspaces (`m₂ < n₂`). The sharp
  formula is `U Uᵀ A(t) V Vᵀ` (`tensorOrthProjApprox_eq_mul_proj`; disproof
  `appendixB_unrepaired_counterexample`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2410_21770

section AccuracyExamplesAndProjection

variable {m₁ m₂ n₁ n₂ : ℕ}

/-- Relative average Frobenius norm error
`ξ(f) = (1 / n_μ) ∑ i, ‖f(μ_i) - f̂(μ_i)‖_F / ‖f(μ_i)‖_F` over `n_μ` parameter samples
(Section 4.1). -/
noncomputable def relAvgFrobeniusError (nμ : ℕ)
    (f fhat : Fin nμ → Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  (1 / (nμ : ℝ)) * ∑ i : Fin nμ,
    Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
        (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (f i - fhat i) /
      Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
        (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (f i)

/-- Definitional expansion of `relAvgFrobeniusError`. -/
theorem relAvgFrobeniusError_def (nμ : ℕ) (f fhat : Fin nμ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    relAvgFrobeniusError nμ f fhat =
      (1 / (nμ : ℝ)) * ∑ i : Fin nμ,
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
            (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (f i - fhat i) /
          Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
            (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (f i) := rfl

/-- Nonnegativity of `relAvgFrobeniusError`. -/
theorem relAvgFrobeniusError_nonneg (nμ : ℕ) (f fhat : Fin nμ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ relAvgFrobeniusError nμ f fhat := by
  rw [relAvgFrobeniusError_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg nμ)) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact div_nonneg (Matrix.weightedFrobeniusNorm_nonneg _ _ _)
    (Matrix.weightedFrobeniusNorm_nonneg _ _ _)

/-- Zero relative average error for exact reproduction (`fhat = f`). -/
@[simp]
theorem relAvgFrobeniusError_self (nμ : ℕ) (f : Fin nμ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    relAvgFrobeniusError nμ f f = 0 := by
  simp [relAvgFrobeniusError_def]

/-- Termwise a priori bound on `relAvgFrobeniusError` for fast two-sided matrix TEIM. -/
theorem relAvgFrobeniusError_teim_le [NeZero n₁] [NeZero n₂]
    [Nonempty (Fin m₁)] [Nonempty (Fin m₂)] (nμ : ℕ)
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : Matrix.IsQOrthonormal (1 : Matrix (Fin n₁) (Fin n₁) ℝ) U₁)
    (hU₂ : Matrix.IsQOrthonormal (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂)
    (f : Fin nμ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    let P₅ := twoDimDeimRowSelector U₁
    let P₆ := twoDimDeimColSelector U₂
    relAvgFrobeniusError nμ f (fun i ↦ teimMatrixApprox U₁ U₂ (f i)) ≤
      (1 / (nμ : ℝ)) * ∑ i : Fin nμ,
        (Matrix.qOpNorm (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (P₅ * U₁)⁻¹ *
            Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
              (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
              ((1 - Matrix.qOrthProj (1 : Matrix (Fin n₁) (Fin n₁) ℝ) U₁) * f i) +
          Matrix.qOpNorm (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (P₅ * U₁)⁻¹ *
            Matrix.qOpNorm (1 : Matrix (Fin m₂) (Fin m₂) ℝ) (P₆ * U₂)⁻¹ *
            Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
              (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
              (f i * (1 - Matrix.qOrthProj (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂)ᵀ)) /
          Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
            (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (f i) := by
  dsimp only
  rw [relAvgFrobeniusError_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (one_div_nonneg.mpr (Nat.cast_nonneg nμ))
  exact div_le_div_of_nonneg_right (teimMatrixApprox_frobenius_error_bound hU₁ hU₂ (f i))
    (Matrix.weightedFrobeniusNorm_nonneg _ _ _)

/-- Subspace quality comparison (Section 4.1.2): a projection family `f1` outperforms `f2` on
sample set `f` when `relAvgFrobeniusError nμ f f1 < relAvgFrobeniusError nμ f f2`. -/
def betterApproxSubspace (nμ : ℕ) (f f1 f2 : Fin nμ → Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  relAvgFrobeniusError nμ f f1 < relAvgFrobeniusError nμ f f2

/-- Characterization of `betterApproxSubspace`. -/
@[simp, grind =]
theorem betterApproxSubspace_iff (nμ : ℕ) (f f1 f2 : Fin nμ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    betterApproxSubspace nμ f f1 f2 ↔
      relAvgFrobeniusError nμ f f1 < relAvgFrobeniusError nμ f f2 := Iff.rfl

/-- Parameterized 2D kernel of Example 1 (Section 4.1.1):
`f₁(x, y, μ) = ((x - μ₁)² + (y - μ₂)² + 0.1²)⁻¹/²`. -/
noncomputable def example1Kernel (x y μ₁ μ₂ : ℝ) : ℝ :=
  1 / Real.sqrt ((x - μ₁) ^ 2 + (y - μ₂) ^ 2 + (0.1 : ℝ) ^ 2)

/-- Definitional expansion of `example1Kernel`. -/
theorem example1Kernel_def (x y μ₁ μ₂ : ℝ) :
    example1Kernel x y μ₁ μ₂ =
      1 / Real.sqrt ((x - μ₁) ^ 2 + (y - μ₂) ^ 2 + (0.1 : ℝ) ^ 2) := rfl

/-- Strict positivity of `example1Kernel` for all spatial and parameter coordinates. -/
theorem example1Kernel_pos (x y μ₁ μ₂ : ℝ) : 0 < example1Kernel x y μ₁ μ₂ := by
  rw [example1Kernel_def]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Uniform 20-point spatial coordinate on `[0.1, 0.9]` in Example 1. -/
noncomputable def example1GridCoord (k : Fin 20) : ℝ :=
  0.1 + 0.8 * ((k.1 : ℝ) / 19)

/-- Definitional expansion of `example1GridCoord`. -/
theorem example1GridCoord_def (k : Fin 20) :
    example1GridCoord k = 0.1 + 0.8 * ((k.1 : ℝ) / 19) := rfl

/-- Every `example1GridCoord k` lies in `[0.1, 0.9]`. -/
theorem example1GridCoord_mem_Icc (k : Fin 20) :
    example1GridCoord k ∈ Set.Icc (0.1 : ℝ) 0.9 := by
  rw [example1GridCoord_def, Set.mem_Icc]
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
  have hk19 : (k.1 : ℝ) ≤ 19 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor <;> linarith

/-- Discretized `20 × 20` snapshot matrix `S(μ)` in Example 1 (Section 4.1.1). -/
noncomputable def example1SnapshotMatrix (μ₁ μ₂ : ℝ) : Matrix (Fin 20) (Fin 20) ℝ :=
  Matrix.of fun i j ↦ example1Kernel (example1GridCoord i) (example1GridCoord j) μ₁ μ₂

/-- Definitional expansion of `example1SnapshotMatrix`. -/
theorem example1SnapshotMatrix_def (μ₁ μ₂ : ℝ) :
    example1SnapshotMatrix μ₁ μ₂ =
      Matrix.of fun i j ↦ example1Kernel (example1GridCoord i) (example1GridCoord j) μ₁ μ₂ := rfl

/-- Entrywise evaluation of `example1SnapshotMatrix`. -/
@[simp, grind =]
theorem example1SnapshotMatrix_apply (μ₁ μ₂ : ℝ) (i j : Fin 20) :
    example1SnapshotMatrix μ₁ μ₂ i j =
      example1Kernel (example1GridCoord i) (example1GridCoord j) μ₁ μ₂ := rfl

/-- Nonvanishing Frobenius norm of `example1SnapshotMatrix μ₁ μ₂` for all parameters. -/
theorem example1SnapshotMatrix_frobNorm_pos (μ₁ μ₂ : ℝ) :
    0 < Matrix.weightedFrobeniusNorm (1 : Matrix (Fin 20) (Fin 20) ℝ)
      (1 : Matrix (Fin 20) (Fin 20) ℝ) (example1SnapshotMatrix μ₁ μ₂) := by
  rw [Matrix.weightedFrobeniusNorm_def, Matrix.weightedFrobeniusNormSq_def,
    Matrix.weightedFrobeniusInner_def]
  simp only [Matrix.one_mul, Matrix.mul_one]
  refine Real.sqrt_pos.mpr (Finset.sum_pos'
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    ⟨0, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨0, Finset.mem_univ _, mul_self_pos.mpr
        (example1Kernel_pos (example1GridCoord 0) (example1GridCoord 0) μ₁ μ₂).ne'⟩⟩)

/-- Order-3 snapshot tensor `X ∈ ℝ^{20 × 20 × 225}` of Example 1 (Section 4.1.1). -/
noncomputable def example1SnapshotTensor (μ : Fin 225 → ℝ × ℝ)
    (i j : Fin 20) (k : Fin 225) : ℝ :=
  example1SnapshotMatrix (μ k).1 (μ k).2 i j

/-- Definitional expansion of `example1SnapshotTensor`. -/
theorem example1SnapshotTensor_def (μ : Fin 225 → ℝ × ℝ) (i j : Fin 20) (k : Fin 225) :
    example1SnapshotTensor μ i j k = example1SnapshotMatrix (μ k).1 (μ k).2 i j := rfl

/-- Parameterized 2D kernel of Example 2 (Section 4.1.2):
`f₂(x, y, t) = ((x + y - t)² + (2x - 3t)² + 0.01²)⁻¹/²`. -/
noncomputable def example2Kernel (x y t : ℝ) : ℝ :=
  1 / Real.sqrt ((x + y - t) ^ 2 + (2 * x - 3 * t) ^ 2 + (0.01 : ℝ) ^ 2)

/-- Definitional expansion of `example2Kernel`. -/
theorem example2Kernel_def (x y t : ℝ) :
    example2Kernel x y t =
      1 / Real.sqrt ((x + y - t) ^ 2 + (2 * x - 3 * t) ^ 2 + (0.01 : ℝ) ^ 2) := rfl

/-- Strict positivity of `example2Kernel` for all spatial and temporal coordinates. -/
theorem example2Kernel_pos (x y t : ℝ) : 0 < example2Kernel x y t := by
  rw [example2Kernel_def]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Uniform 50-point spatial coordinate on `[0, 2]` in Example 2. -/
noncomputable def example2GridCoord (k : Fin 50) : ℝ :=
  2 * ((k.1 : ℝ) / 49)

/-- Definitional expansion of `example2GridCoord`. -/
theorem example2GridCoord_def (k : Fin 50) :
    example2GridCoord k = 2 * ((k.1 : ℝ) / 49) := rfl

/-- Every `example2GridCoord k` lies in `[0, 2]`. -/
theorem example2GridCoord_mem_Icc (k : Fin 50) :
    example2GridCoord k ∈ Set.Icc (0 : ℝ) 2 := by
  rw [example2GridCoord_def, Set.mem_Icc]
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
  have hk49 : (k.1 : ℝ) ≤ 49 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor <;> linarith

/-- Discretized `50 × 50` snapshot matrix of Example 2 (Section 4.1.2). -/
noncomputable def example2SnapshotMatrix (t : ℝ) : Matrix (Fin 50) (Fin 50) ℝ :=
  Matrix.of fun i j ↦ example2Kernel (example2GridCoord i) (example2GridCoord j) t

/-- Definitional expansion of `example2SnapshotMatrix`. -/
theorem example2SnapshotMatrix_def (t : ℝ) :
    example2SnapshotMatrix t =
      Matrix.of fun i j ↦ example2Kernel (example2GridCoord i) (example2GridCoord j) t := rfl

/-- Entrywise evaluation of `example2SnapshotMatrix`. -/
@[simp, grind =]
theorem example2SnapshotMatrix_apply (t : ℝ) (i j : Fin 50) :
    example2SnapshotMatrix t i j =
      example2Kernel (example2GridCoord i) (example2GridCoord j) t := rfl

/-- Nonvanishing Frobenius norm of `example2SnapshotMatrix t` for all `t`. -/
theorem example2SnapshotMatrix_frobNorm_pos (t : ℝ) :
    0 < Matrix.weightedFrobeniusNorm (1 : Matrix (Fin 50) (Fin 50) ℝ)
      (1 : Matrix (Fin 50) (Fin 50) ℝ) (example2SnapshotMatrix t) := by
  rw [Matrix.weightedFrobeniusNorm_def, Matrix.weightedFrobeniusNormSq_def,
    Matrix.weightedFrobeniusInner_def]
  simp only [Matrix.one_mul, Matrix.mul_one]
  refine Real.sqrt_pos.mpr (Finset.sum_pos'
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    ⟨0, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨0, Finset.mem_univ _, mul_self_pos.mpr
        (example2Kernel_pos (example2GridCoord 0) (example2GridCoord 0) t).ne'⟩⟩)

/-- **Repaired Appendix B tensor orthogonal projection** (eq. `\label{eqa1}`):
`Â = U * (Uᵀ * A * V) * Vᵀ = (U * Uᵀ) * A * (V * Vᵀ)`. -/
def tensorOrthProjApprox (U : Matrix (Fin n₁) (Fin m₁) ℝ)
    (V : Matrix (Fin n₂) (Fin m₂) ℝ) (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.tensorOrthProj U V A

/-- Definitional expansion of `tensorOrthProjApprox`. -/
theorem tensorOrthProjApprox_def (U : Matrix (Fin n₁) (Fin m₁) ℝ)
    (V : Matrix (Fin n₂) (Fin m₂) ℝ) (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    tensorOrthProjApprox U V A = Matrix.tensorOrthProj U V A := rfl

/-- Factorized projector identity `tensorOrthProjApprox U V A = (U * Uᵀ) * A * (V * Vᵀ)`
repairing eq. `\label{eqa1}`. -/
theorem tensorOrthProjApprox_eq_mul_proj (U : Matrix (Fin n₁) (Fin m₁) ℝ)
    (V : Matrix (Fin n₂) (Fin m₂) ℝ) (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    tensorOrthProjApprox U V A = (U * Uᵀ) * A * (V * Vᵀ) :=
  Matrix.tensorOrthProj_eq_mul_proj U V A

/-- Idempotence of `tensorOrthProjApprox` when `Uᵀ * U = 1` and `Vᵀ * V = 1`. -/
theorem tensorOrthProjApprox_idem {U : Matrix (Fin n₁) (Fin m₁) ℝ}
    {V : Matrix (Fin n₂) (Fin m₂) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    tensorOrthProjApprox U V (tensorOrthProjApprox U V A) = tensorOrthProjApprox U V A :=
  Matrix.tensorOrthProj_idem hU hV A

/-- Frobenius best-approximation optimality of `tensorOrthProjApprox` over `U * C * Vᵀ`
(Appendix B). -/
theorem tensorOrthProjApprox_best_approx {U : Matrix (Fin n₁) (Fin m₁) ℝ}
    {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin n₁) (Fin n₁) ℝ) U)
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n₂) (Fin n₂) ℝ) V)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) (C : Matrix (Fin m₁) (Fin m₂) ℝ) :
    Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
        (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (A - tensorOrthProjApprox U V A) ≤
      Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
        (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (A - tensorPodSynthesisOp U V C) := by
  rw [tensorOrthProjApprox_def, tensorPodSynthesisOp_eq_mul, ← Matrix.tensorSynthesisOp_def]
  exact Matrix.weightedFrobeniusNorm_sub_tensorOrthProj_le hU hV A C

/-- POD vector orthogonal projection `f̂ = Z *ᵥ (Zᵀ *ᵥ f)` (Appendix B, eq. (20)). -/
def podVecOrthProjApprox {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) (f : Fin N → ℝ) :
    Fin N → ℝ :=
  Z *ᵥ (Zᵀ *ᵥ f)

/-- Definitional expansion of `podVecOrthProjApprox`. -/
theorem podVecOrthProjApprox_def {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) (f : Fin N → ℝ) :
    podVecOrthProjApprox Z f = Z *ᵥ (Zᵀ *ᵥ f) := rfl

/-- Matrix-vector projector form `podVecOrthProjApprox Z f = (Z * Zᵀ) *ᵥ f`. -/
theorem podVecOrthProjApprox_eq {N m : ℕ} (Z : Matrix (Fin N) (Fin m) ℝ) (f : Fin N → ℝ) :
    podVecOrthProjApprox Z f = (Z * Zᵀ) *ᵥ f := by
  rw [podVecOrthProjApprox_def, Matrix.mulVec_mulVec]

/-- Idempotence of `podVecOrthProjApprox` when `Zᵀ * Z = 1`. -/
theorem podVecOrthProjApprox_idem {N m : ℕ} {Z : Matrix (Fin N) (Fin m) ℝ}
    (hZ : Zᵀ * Z = 1) (f : Fin N → ℝ) :
    podVecOrthProjApprox Z (podVecOrthProjApprox Z f) = podVecOrthProjApprox Z f := by
  rw [podVecOrthProjApprox_def, podVecOrthProjApprox_def]
  conv_lhs => arg 2; rw [Matrix.mulVec_mulVec (Zᵀ *ᵥ f) Zᵀ Z, hZ, Matrix.one_mulVec]

/-- **Counterexample to the literal formula in Appendix B (`\label{sec:OrthogonalProjection}`,
eq. `\label{eqa1}`)**: on `n₁ = n₂ = 2` with `1`-dimensional orthonormal column bases
`U = [1, 0]ᵀ ∈ ℝ^{2 × 1}` and `V = [0, 1]ᵀ ∈ ℝ^{2 × 1}` (`Uᵀ U = I₁`, `Vᵀ V = I₁`), `Vᵀ V` has
size `1 × 1` (non-conformable on the right of `A ∈ ℝ^{2 × 2}` since `m₂ = 1 ≠ 2 = n₂`), and
embedding `V` into `ℝ^{2 × 2}` by zero-padding (`Vpad = [V | 0]`) yields
`U * Uᵀ * A * (Vpadᵀ * Vpad) = 0 ≠ A = tensorOrthProjApprox U V A` on `A = Matrix.single 0 1 1`.
-/
theorem appendixB_unrepaired_counterexample :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 1 then 1 else 0
    let Vpad : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then V i 0 else 0
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
    (Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) U ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) V) ∧
      (1 ≠ 2) ∧
      (U * Uᵀ * A * (Vpadᵀ * Vpad) ≠ tensorOrthProjApprox U V A) := by
  intro U V Vpad A
  have hU : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) U := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j
    fin_cases i
    fin_cases j
    simp [U, Matrix.mul_apply]
  have hV : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) V := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j
    fin_cases i
    fin_cases j
    simp [V, Matrix.mul_apply]
  refine ⟨⟨hU, hV⟩, by decide, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  rw [tensorOrthProjApprox_eq_mul_proj] at h01
  simp [U, V, Vpad, A, Matrix.mul_apply] at h01

end AccuracyExamplesAndProjection

end Papers.arxiv_2410_21770
