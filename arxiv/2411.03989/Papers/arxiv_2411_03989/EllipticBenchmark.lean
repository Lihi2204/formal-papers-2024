module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_03989.EllipticRankBound

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity

/-!
# 1D and 2D Uncertain Elliptic PDE Benchmark Models and TT Rank Bounds

Formalization of the Section 4.1 uncertain elliptic PDE optimal control benchmark on both the
one-dimensional domain `D = (0, 1)` (`d = 4` random parameters) and the two-dimensional domain
`D = (0, 1)²` (`d = 6` random parameters) of Harbir Antil, Sergey Dolgov, and Akwum Onwunta,
*Tensor train solution to uncertain optimization problems with shared sparsity penalty*
(`arXiv:2411.03989`, `2025-09-17` staged revision), proved under standard Lean axioms.

## Main declarations

- **Shared PDE coefficients, uniform density, and target profile**: `elliptic1DViscosity`,
  `elliptic1DViscosity_pos`, `elliptic1DForcingScalar`, `ellipticUniformDensity`,
  `ellipticUniformDensity_pos`, `ellipticUniformDensity_mul_pow_two`, `elliptic1DTargetState`,
  `continuous_elliptic1DTargetState`, `abs_elliptic1DTargetState_le_one`, `elliptic1DStiffness`,
  `posDef_elliptic1DStiffness`.
- **1D (`d = 4`) Dirichlet model & rank-`≤ 7` theorem**: `elliptic1DBoundaryLeft`,
  `elliptic1DBoundaryRight`, `elliptic1DBenchmark_rank_le_seven`,
  `exists_ellipticRankBound_fin2_witness`.
- **2D (`d = 6`) corner/edge Dirichlet model & rank-`≤ 11` splitting**: `elliptic2DCorner1`,
  `elliptic2DCorner2`, `elliptic2DCorner3`, `elliptic2DCorner4`, `elliptic2DEdgeLeft`,
  `elliptic2DEdgeTop`, `elliptic2DEdgeRight`, `elliptic2DEdgeBottom`,
  `elliptic2DEdge_corner_continuity`, `elliptic2DBilinearLift`,
  `elliptic2DBilinearLift_matches_edges`, `elliptic2DKKTRhs`, `elliptic2DLamRank`,
  `elliptic2DSolRank`, `elliptic2DLamTT`, `elliptic2DStackedTT`,
  `elliptic2DBenchmark_rank_le_eleven`, `exists_elliptic2DBenchmark_fin2_witness`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 773–785 and 798–799 (`\eqref{eq:elliptic}`): `elliptic1DViscosity`,
  `elliptic1DForcingScalar`, `elliptic1DBoundaryLeft`, `elliptic1DBoundaryRight`,
  `ellipticUniformDensity`, `elliptic1DTargetState`, `elliptic1DStiffness`,
  `elliptic1DBenchmark_rank_le_seven`, `exists_ellipticRankBound_fin2_witness`.
- `sparsity2.tex` lines 786–797 and 1249–1251 (`D = (0, 1)²`, `d = 6` Dirichlet boundary traces
  and 6-mode KKT splitting): `elliptic2DCorner1`–`elliptic2DCorner4`,
  `elliptic2DEdgeLeft`–`elliptic2DEdgeBottom`, `elliptic2DEdge_corner_continuity`,
  `elliptic2DBilinearLift`, `elliptic2DBilinearLift_matches_edges`,
  `elliptic2DBenchmark_rank_le_eleven`, `exists_elliptic2DBenchmark_fin2_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_03989

open Matrix TensorTrain

/-! ### 1. Shared Elliptic PDE Parameters, Target Profile, and 1D (`d = 4`) Benchmark -/

section Benchmark1D

/-- Log-uniform viscosity coefficient `ν(ξ₁) = 10^(ξ₁ - 2)` of the elliptic PDE benchmark. -/
def elliptic1DViscosity (ξ₁ : ℝ) : ℝ := (10 : ℝ) ^ (ξ₁ - 2)

theorem elliptic1DViscosity_def (ξ₁ : ℝ) : elliptic1DViscosity ξ₁ = (10 : ℝ) ^ (ξ₁ - 2) := by rfl

theorem elliptic1DViscosity_pos (ξ₁ : ℝ) : 0 < elliptic1DViscosity ξ₁ := by
  rw [elliptic1DViscosity_def]; positivity

/-- Stochastic forcing scalar `ξ₂ / 100` of the elliptic PDE benchmark. -/
def elliptic1DForcingScalar (ξ₂ : ℝ) : ℝ := ξ₂ / 100

theorem elliptic1DForcingScalar_def (ξ₂ : ℝ) : elliptic1DForcingScalar ξ₂ = ξ₂ / 100 := by rfl

/-- Constant probability density `ρ(ξ) = 2^(-d)` of the uniform law on `[-1, 1]^d`. -/
def ellipticUniformDensity (d : ℕ) : ℝ := (2 : ℝ) ^ (-(d : ℤ))

theorem ellipticUniformDensity_def (d : ℕ) : ellipticUniformDensity d = (2 : ℝ) ^ (-(d : ℤ)) := by
  rfl

theorem ellipticUniformDensity_pos (d : ℕ) : 0 < ellipticUniformDensity d := by
  rw [ellipticUniformDensity_def]; positivity

/-- Normalization identity `2^(-d) * 2^d = 1` over the hypercube `[-1, 1]^d` of volume `2^d`. -/
theorem ellipticUniformDensity_mul_pow_two (d : ℕ) :
    ellipticUniformDensity d * (2 : ℝ) ^ d = 1 := by
  rw [ellipticUniformDensity_def, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

/-- Desired target state profile `y_d(x) = -sin(50 x / π)` for the elliptic PDE benchmark. -/
def elliptic1DTargetState (x : ℝ) : ℝ := -Real.sin (50 * x / Real.pi)

theorem elliptic1DTargetState_def (x : ℝ) :
    elliptic1DTargetState x = -Real.sin (50 * x / Real.pi) := by rfl

@[simp] theorem elliptic1DTargetState_zero : elliptic1DTargetState 0 = 0 := by
  simp [elliptic1DTargetState_def]

theorem continuous_elliptic1DTargetState : Continuous elliptic1DTargetState := by
  unfold elliptic1DTargetState
  fun_prop

theorem abs_elliptic1DTargetState_le_one (x : ℝ) : |elliptic1DTargetState x| ≤ 1 := by
  rw [elliptic1DTargetState_def, abs_neg]
  exact Real.abs_sin_le_one _

/-- Left Dirichlet boundary value `-1 - ξ₃ / 1000` at `x = 0` for the 1D elliptic benchmark. -/
def elliptic1DBoundaryLeft (ξ₃ : ℝ) : ℝ := -1 - ξ₃ / 1000

theorem elliptic1DBoundaryLeft_def (ξ₃ : ℝ) :
    elliptic1DBoundaryLeft ξ₃ = -1 - ξ₃ / 1000 := by rfl

/-- Right Dirichlet boundary value `-(2 + ξ₄) / 1000` at `x = 1` for the 1D elliptic benchmark. -/
def elliptic1DBoundaryRight (ξ₄ : ℝ) : ℝ := -(2 + ξ₄) / 1000

theorem elliptic1DBoundaryRight_def (ξ₄ : ℝ) :
    elliptic1DBoundaryRight ξ₄ = -(2 + ξ₄) / 1000 := by rfl

section Stiffness
variable {n_x : ℕ}

/-- Parametric stiffness matrix `A(ξ₁) = elliptic1DViscosity ξ₁ • K₀` for discrete operator `K₀`. -/
def elliptic1DStiffness (K₀ : Matrix (Fin n_x) (Fin n_x) ℝ) (ξ₁ : ℝ) :
    Matrix (Fin n_x) (Fin n_x) ℝ := elliptic1DViscosity ξ₁ • K₀

theorem elliptic1DStiffness_def (K₀ : Matrix (Fin n_x) (Fin n_x) ℝ) (ξ₁ : ℝ) :
    elliptic1DStiffness K₀ ξ₁ = elliptic1DViscosity ξ₁ • K₀ := by rfl

/-- For any SPD discrete stiffness matrix `K₀`, `elliptic1DStiffness K₀ ξ₁` is SPD for all `ξ₁`. -/
theorem posDef_elliptic1DStiffness {K₀ : Matrix (Fin n_x) (Fin n_x) ℝ} (hK₀ : K₀.PosDef) (ξ₁ : ℝ) :
    (elliptic1DStiffness K₀ ξ₁).PosDef := by
  rw [elliptic1DStiffness_def]; exact hK₀.smul (elliptic1DViscosity_pos ξ₁)

theorem isSymm_elliptic1DStiffness {K₀ : Matrix (Fin n_x) (Fin n_x) ℝ} (hK₀ : K₀.IsSymm) (ξ₁ : ℝ) :
    (elliptic1DStiffness K₀ ξ₁).IsSymm := by
  rw [Matrix.IsSymm, elliptic1DStiffness_def, Matrix.transpose_smul, hK₀.eq]

theorem isUnit_elliptic1DStiffness {K₀ : Matrix (Fin n_x) (Fin n_x) ℝ} (hK₀ : IsUnit K₀) (ξ₁ : ℝ) :
    IsUnit (elliptic1DStiffness K₀ ξ₁) := by
  rw [elliptic1DStiffness_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (elliptic1DViscosity_pos ξ₁).ne')).mul
    ((Matrix.isUnit_iff_isUnit_det K₀).mp hK₀)

/-- Specialization of the exact TT rank-`≤ 7` decomposition (semi-discrete and grid-sampled) to the
1D elliptic PDE benchmark over `Fin 4 → ℝ` for any symmetric invertible `K₀` (`±Δ_h`). -/
theorem elliptic1DBenchmark_rank_le_seven {M_y M_u K₀ : Matrix (Fin n_x) (Fin n_x) ℝ}
    (B : Matrix (Fin n_x) (Fin n_x) ℝ) (y_d g₀ b₃₀ b₄₀ : Fin n_x → ℝ)
    (hK₀_symm : K₀.IsSymm) (hK₀_unit : IsUnit K₀) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) :
    let U_sol := ellipticStackedTT (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀)
      y_d g₀ b₃₀ b₄₀ elliptic1DForcingScalar elliptic1DBoundaryLeft elliptic1DBoundaryRight
    (∀ k : Fin 5, ellipticSolRank k ≤ 7) ∧
      (∀ ξ : Fin 4 → ℝ, ellipticKKTMat (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀) (ξ 0) *ᵥ
          Matrix.vec3 (fun i ↦ U_sol.eval ξ (Fin.castAdd n_x (Fin.castAdd n_x i)))
            (fun i ↦ U_sol.eval ξ (Fin.castAdd n_x (Fin.natAdd n_x i)))
            (fun i ↦ U_sol.eval ξ (Fin.natAdd (n_x + n_x) i)) =
        ellipticKKTRhs (X := fun _ ↦ ℝ) M_y y_d (fun ξ₂ ↦ elliptic1DForcingScalar ξ₂ • g₀)
          (fun ξ₃ ↦ elliptic1DBoundaryLeft ξ₃ • b₃₀)
          (fun ξ₄ ↦ elliptic1DBoundaryRight ξ₄ • b₄₀) ξ) ∧
      ∀ {n : Fin 4 → ℕ} (pts : (p : Fin 4) → Fin (n p) → ℝ) (row : Fin (n_x + n_x + n_x)),
        TensorTrain.AdmitsTTWithRanks ellipticSolRank ((U_sol.sampleToBlockTT pts).eval row) := by
  have h := ellipticStackedTT_rank_le_seven_and_solves_kkt (X := fun _ ↦ ℝ) B y_d g₀ b₃₀ b₄₀
    elliptic1DForcingScalar elliptic1DBoundaryLeft elliptic1DBoundaryRight
    (isSymm_elliptic1DStiffness hK₀_symm) (isUnit_elliptic1DStiffness hK₀_unit) hMy hMu
  exact ⟨h.1, h.2.2, fun pts row ↦
    ((ellipticStackedTT ..).sampleToBlockTT pts).admitsTTWithRanks_sliceAtSpatial
      ellipticSolRank_zero ellipticSolRank_last row⟩
end Stiffness

/-- Concrete `n_x = 2` non-vacuity witness with the `2 × 2` discrete 1D Dirichlet Laplacian
`K₀ = Matrix.of ![![2, -1], ![-1, 2]]`, `M_y = M_u = B = 1`, and `y_d ≠ 0`. -/
theorem exists_ellipticRankBound_fin2_witness :
    ∃ (K₀ M_y M_u B : Matrix (Fin 2) (Fin 2) ℝ) (y_d g₀ b₃₀ b₄₀ : Fin 2 → ℝ),
      K₀ = Matrix.of ![![(2 : ℝ), -1], ![-1, 2]] ∧ K₀.PosDef ∧ M_y.PosSemidef ∧ M_u.PosDef ∧
      y_d ≠ 0 ∧ (∀ ξ₁ : ℝ, (elliptic1DStiffness K₀ ξ₁).PosDef) ∧
      (∀ k : Fin 5, ellipticSolRank k ≤ 7) ∧ ∀ ξ : Fin 4 → ℝ,
        let U_sol := ellipticStackedTT (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀)
          y_d g₀ b₃₀ b₄₀ elliptic1DForcingScalar elliptic1DBoundaryLeft elliptic1DBoundaryRight
        ellipticKKTMat (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀) (ξ 0) *ᵥ
            Matrix.vec3 (fun i ↦ U_sol.eval ξ (Fin.castAdd 2 (Fin.castAdd 2 i)))
              (fun i ↦ U_sol.eval ξ (Fin.castAdd 2 (Fin.natAdd 2 i)))
              (fun i ↦ U_sol.eval ξ (Fin.natAdd (2 + 2) i)) =
          ellipticKKTRhs (X := fun _ ↦ ℝ) M_y y_d (fun ξ₂ ↦ elliptic1DForcingScalar ξ₂ • g₀)
            (fun ξ₃ ↦ elliptic1DBoundaryLeft ξ₃ • b₃₀)
            (fun ξ₄ ↦ elliptic1DBoundaryRight ξ₄ • b₄₀) ξ := by
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  have hK₀_symm : K₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [K₀]
  have hK₀ : K₀.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hK₀_symm, fun {x} hx ↦ by
      have hquad : star x ⬝ᵥ (K₀ *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
        simp [K₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hquad]; by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])⟩
  have hyd : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  have hbench := elliptic1DBenchmark_rank_le_seven (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] ![1, 1]
    ![1, 0] ![0, 1] hK₀_symm hK₀.isUnit Matrix.PosDef.one.posSemidef Matrix.PosDef.one
  exact ⟨K₀, 1, 1, 1, ![1, -1], ![1, 1], ![1, 0], ![0, 1], rfl, hK₀,
    Matrix.PosDef.one.posSemidef, Matrix.PosDef.one, hyd, posDef_elliptic1DStiffness hK₀,
    hbench.1, hbench.2.1⟩

end Benchmark1D

/-! ### 2. 2D (`D = (0, 1)²`, `d = 6`) Stochastic Corner/Edge Dirichlet Model & KKT Rank Bound -/

section Benchmark2D

/-- Bottom-left `(0, 0)` stochastic corner value `b₁(ξ) = -1 - ξ₃ / 1000` (`ξ 2` in `Fin 6`). -/
def elliptic2DCorner1 (ξ : Fin 6 → ℝ) : ℝ := -1 - ξ 2 / 1000

theorem elliptic2DCorner1_def (ξ : Fin 6 → ℝ) : elliptic2DCorner1 ξ = -1 - ξ 2 / 1000 := by rfl

/-- Top-left `(0, 1)` stochastic corner value `b₂(ξ) = -(2 + ξ₄) / 1000` (`ξ 3` in `Fin 6`). -/
def elliptic2DCorner2 (ξ : Fin 6 → ℝ) : ℝ := -(2 + ξ 3) / 1000

theorem elliptic2DCorner2_def (ξ : Fin 6 → ℝ) : elliptic2DCorner2 ξ = -(2 + ξ 3) / 1000 := by rfl

/-- Top-right `(1, 1)` stochastic corner value `b₃(ξ) = -1 - ξ₅ / 1000` (`ξ 4` in `Fin 6`). -/
def elliptic2DCorner3 (ξ : Fin 6 → ℝ) : ℝ := -1 - ξ 4 / 1000

theorem elliptic2DCorner3_def (ξ : Fin 6 → ℝ) : elliptic2DCorner3 ξ = -1 - ξ 4 / 1000 := by rfl

/-- Bottom-right `(1, 0)` stochastic corner value `b₄(ξ) = -(2 + ξ₆) / 1000` (`ξ 5` in `Fin 6`). -/
def elliptic2DCorner4 (ξ : Fin 6 → ℝ) : ℝ := -(2 + ξ 5) / 1000

theorem elliptic2DCorner4_def (ξ : Fin 6 → ℝ) : elliptic2DCorner4 ξ = -(2 + ξ 5) / 1000 := by rfl

/-- Left vertical edge (`x₁ = 0`) Dirichlet trace `b₁(ξ)(1 - x₂) + b₂(ξ) x₂`. -/
def elliptic2DEdgeLeft (ξ : Fin 6 → ℝ) (x₂ : ℝ) : ℝ :=
  elliptic2DCorner1 ξ * (1 - x₂) + elliptic2DCorner2 ξ * x₂

theorem elliptic2DEdgeLeft_def (ξ : Fin 6 → ℝ) (x₂ : ℝ) :
    elliptic2DEdgeLeft ξ x₂ = elliptic2DCorner1 ξ * (1 - x₂) + elliptic2DCorner2 ξ * x₂ := by rfl

/-- Top horizontal edge (`x₂ = 1`) Dirichlet trace `b₂(ξ)(1 - x₁) + b₃(ξ) x₁`. -/
def elliptic2DEdgeTop (ξ : Fin 6 → ℝ) (x₁ : ℝ) : ℝ :=
  elliptic2DCorner2 ξ * (1 - x₁) + elliptic2DCorner3 ξ * x₁

theorem elliptic2DEdgeTop_def (ξ : Fin 6 → ℝ) (x₁ : ℝ) :
    elliptic2DEdgeTop ξ x₁ = elliptic2DCorner2 ξ * (1 - x₁) + elliptic2DCorner3 ξ * x₁ := by rfl

/-- Right vertical edge (`x₁ = 1`) Dirichlet trace `b₄(ξ)(1 - x₂) + b₃(ξ) x₂`. -/
def elliptic2DEdgeRight (ξ : Fin 6 → ℝ) (x₂ : ℝ) : ℝ :=
  elliptic2DCorner4 ξ * (1 - x₂) + elliptic2DCorner3 ξ * x₂

theorem elliptic2DEdgeRight_def (ξ : Fin 6 → ℝ) (x₂ : ℝ) :
    elliptic2DEdgeRight ξ x₂ = elliptic2DCorner4 ξ * (1 - x₂) + elliptic2DCorner3 ξ * x₂ := by rfl

/-- Bottom horizontal edge (`x₂ = 0`) Dirichlet trace `b₁(ξ)(1 - x₁) + b₄(ξ) x₁`. -/
def elliptic2DEdgeBottom (ξ : Fin 6 → ℝ) (x₁ : ℝ) : ℝ :=
  elliptic2DCorner1 ξ * (1 - x₁) + elliptic2DCorner4 ξ * x₁

theorem elliptic2DEdgeBottom_def (ξ : Fin 6 → ℝ) (x₁ : ℝ) :
    elliptic2DEdgeBottom ξ x₁ = elliptic2DCorner1 ξ * (1 - x₁) + elliptic2DCorner4 ξ * x₁ := by rfl

/-- Corner compatibility of the four 2D affine Dirichlet boundary traces on `∂(0, 1)²`: adjacent
edges agree at all four vertices `(0, 0)`, `(0, 1)`, `(1, 1)`, and `(1, 0)` with values
`b₁(ξ)`, `b₂(ξ)`, `b₃(ξ)`, and `b₄(ξ)`. -/
theorem elliptic2DEdge_corner_continuity (ξ : Fin 6 → ℝ) :
    (elliptic2DEdgeLeft ξ 0 = elliptic2DCorner1 ξ ∧
      elliptic2DEdgeBottom ξ 0 = elliptic2DCorner1 ξ) ∧
    (elliptic2DEdgeLeft ξ 1 = elliptic2DCorner2 ξ ∧
      elliptic2DEdgeTop ξ 0 = elliptic2DCorner2 ξ) ∧
    (elliptic2DEdgeTop ξ 1 = elliptic2DCorner3 ξ ∧
      elliptic2DEdgeRight ξ 1 = elliptic2DCorner3 ξ) ∧
    (elliptic2DEdgeBottom ξ 1 = elliptic2DCorner4 ξ ∧
      elliptic2DEdgeRight ξ 0 = elliptic2DCorner4 ξ) := by
  simp [elliptic2DEdgeLeft_def, elliptic2DEdgeTop_def, elliptic2DEdgeRight_def,
    elliptic2DEdgeBottom_def]

/-- Separable bilinear Dirichlet extension on `[0, 1]²` interpolating the four stochastic corner
values `b₁(ξ), b₂(ξ), b₃(ξ), b₄(ξ)`. -/
def elliptic2DBilinearLift (ξ : Fin 6 → ℝ) (x : ℝ × ℝ) : ℝ :=
  elliptic2DCorner1 ξ * (1 - x.1) * (1 - x.2) +
    elliptic2DCorner2 ξ * (1 - x.1) * x.2 +
    elliptic2DCorner3 ξ * x.1 * x.2 +
    elliptic2DCorner4 ξ * x.1 * (1 - x.2)

theorem elliptic2DBilinearLift_def (ξ : Fin 6 → ℝ) (x : ℝ × ℝ) :
    elliptic2DBilinearLift ξ x =
      elliptic2DCorner1 ξ * (1 - x.1) * (1 - x.2) +
        elliptic2DCorner2 ξ * (1 - x.1) * x.2 +
        elliptic2DCorner3 ξ * x.1 * x.2 +
        elliptic2DCorner4 ξ * x.1 * (1 - x.2) := by rfl

/-- `elliptic2DBilinearLift` restricts identically to all four affine edge Dirichlet traces on the
boundary of `(0, 1)²`. -/
theorem elliptic2DBilinearLift_matches_edges (ξ : Fin 6 → ℝ) (x₁ x₂ : ℝ) :
    elliptic2DBilinearLift ξ (0, x₂) = elliptic2DEdgeLeft ξ x₂ ∧
      elliptic2DBilinearLift ξ (x₁, 1) = elliptic2DEdgeTop ξ x₁ ∧
      elliptic2DBilinearLift ξ (1, x₂) = elliptic2DEdgeRight ξ x₂ ∧
      elliptic2DBilinearLift ξ (x₁, 0) = elliptic2DEdgeBottom ξ x₁ := by
  simp only [elliptic2DBilinearLift_def, elliptic2DEdgeLeft_def, elliptic2DEdgeTop_def,
    elliptic2DEdgeRight_def, elliptic2DEdgeBottom_def]
  exact ⟨by ring, by ring, by ring, by ring⟩

private def modeFactor6 (q : Fin 6) (φ : ℝ → ℝ) (p : Fin 6) (x_p : ℝ) : ℝ :=
  if p = q then φ x_p else 1

private lemma eval_ofRankOne6_const {m : ℕ} (v : ℝ → Fin m → ℝ) (ξ : Fin 6 → ℝ) :
    (SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ) v (fun _ _ ↦ (1 : ℝ))).eval ξ = v (ξ 0) := by
  rw [SemiDiscreteBlockTT.eval_ofRankOne, Finset.prod_const_one, one_smul]; rfl

private lemma eval_ofRankOne6_mode {m : ℕ} (v : ℝ → Fin m → ℝ) {q : Fin 6} (hq0 : q ≠ 0)
    (φ : ℝ → ℝ) (ξ : Fin 6 → ℝ) :
    (SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ) v (modeFactor6 q φ)).eval ξ =
      φ (ξ q) • v (ξ 0) := by
  rw [SemiDiscreteBlockTT.eval_ofRankOne]
  change (∏ p ∈ Finset.univ.erase (0 : Fin 6), modeFactor6 q φ p (ξ p)) • v (ξ 0) = _
  rw [Finset.prod_eq_single q (fun p _ hpq ↦ by simp [modeFactor6, hpq])
    (fun hq ↦ absurd (Finset.mem_erase.mpr ⟨hq0, Finset.mem_univ q⟩) hq)]
  simp [modeFactor6]

/-- Right-hand side `[M_y y_d, 0, -g(ξ₂) - b₁(ξ₃) d₁ - b₂(ξ₄) d₂ - b₃(ξ₅) d₃ - b₄(ξ₆) d₄]` of the
discrete 2D (`d = 6`) elliptic KKT system after eliminating the four corner-interpolated Dirichlet
boundary modes `d₁, d₂, d₃, d₄`. -/
def elliptic2DKKTRhs {n_x : ℕ} (M_y : Matrix (Fin n_x) (Fin n_x) ℝ)
    (y_d g₀ d₁ d₂ d₃ d₄ : Fin n_x → ℝ) (ξ : Fin 6 → ℝ) : (Fin n_x ⊕ Fin n_x) ⊕ Fin n_x → ℝ :=
  Matrix.vec3 (M_y *ᵥ y_d) 0
    (-(elliptic1DForcingScalar (ξ 1) • g₀) - elliptic2DCorner1 ξ • d₁ -
      elliptic2DCorner2 ξ • d₂ - elliptic2DCorner3 ξ • d₃ - elliptic2DCorner4 ξ • d₄)

theorem elliptic2DKKTRhs_def {n_x : ℕ} (M_y : Matrix (Fin n_x) (Fin n_x) ℝ)
    (y_d g₀ d₁ d₂ d₃ d₄ : Fin n_x → ℝ) (ξ : Fin 6 → ℝ) :
    elliptic2DKKTRhs M_y y_d g₀ d₁ d₂ d₃ d₄ ξ =
      Matrix.vec3 (M_y *ᵥ y_d) 0
        (-(elliptic1DForcingScalar (ξ 1) • g₀) - elliptic2DCorner1 ξ • d₁ -
          elliptic2DCorner2 ξ • d₂ - elliptic2DCorner3 ξ • d₃ - elliptic2DCorner4 ξ • d₄) := by rfl

/-- TT rank vector `![1, 6, 6, 6, 6, 6, 1]` for the 6-term decomposition of `λ, u, y_u` in `d = 6`.
-/
def elliptic2DLamRank : Fin 7 → ℕ :=
  sumRank (sumRank (sumRank (sumRank (sumRank (fun _ ↦ 1) (fun _ ↦ 1)) (fun _ ↦ 1)) (fun _ ↦ 1))
    (fun _ ↦ 1)) (fun _ ↦ 1)

theorem elliptic2DLamRank_eq_vec : elliptic2DLamRank = ![1, 6, 6, 6, 6, 6, 1] := by
  ext k; fin_cases k <;> simp [elliptic2DLamRank, sumRank_def]

@[simp, grind =] theorem elliptic2DLamRank_zero : elliptic2DLamRank 0 = 1 := by
  rw [elliptic2DLamRank_eq_vec]; rfl

@[simp, grind =] theorem elliptic2DLamRank_last : elliptic2DLamRank (Fin.last 6) = 1 := by
  rw [elliptic2DLamRank_eq_vec]; rfl

instance instNeZeroElliptic2DLamRankZero : NeZero (elliptic2DLamRank 0) :=
  ⟨by rw [elliptic2DLamRank_zero]; exact one_ne_zero⟩

instance instNeZeroElliptic2DLamRankLast : NeZero (elliptic2DLamRank (Fin.last 6)) :=
  ⟨by rw [elliptic2DLamRank_last]; exact one_ne_zero⟩

theorem elliptic2DLamRank_le_six (k : Fin 7) : elliptic2DLamRank k ≤ 6 := by
  rw [elliptic2DLamRank_eq_vec]; fin_cases k <;> decide

/-- TT rank vector `![1, 11, 11, 11, 11, 11, 1]` (`≤ 11`) for the stacked 2D (`d = 6`) KKT solution
`[y(ξ), u(ξ), λ(ξ)]`. -/
def elliptic2DSolRank : Fin 7 → ℕ :=
  sumRank (sumRank (sumRank (sumRank (sumRank elliptic2DLamRank (fun _ ↦ 1)) (fun _ ↦ 1))
    (fun _ ↦ 1)) (fun _ ↦ 1)) (fun _ ↦ 1)

theorem elliptic2DSolRank_eq_vec : elliptic2DSolRank = ![1, 11, 11, 11, 11, 11, 1] := by
  ext k; fin_cases k <;> simp [elliptic2DSolRank, elliptic2DLamRank_eq_vec, sumRank_def]

@[simp, grind =] theorem elliptic2DSolRank_zero : elliptic2DSolRank 0 = 1 := by
  rw [elliptic2DSolRank_eq_vec]; rfl

@[simp, grind =] theorem elliptic2DSolRank_last : elliptic2DSolRank (Fin.last 6) = 1 := by
  rw [elliptic2DSolRank_eq_vec]; rfl

instance instNeZeroElliptic2DSolRankZero : NeZero (elliptic2DSolRank 0) :=
  ⟨by rw [elliptic2DSolRank_zero]; exact one_ne_zero⟩

instance instNeZeroElliptic2DSolRankLast : NeZero (elliptic2DSolRank (Fin.last 6)) :=
  ⟨by rw [elliptic2DSolRank_last]; exact one_ne_zero⟩

theorem elliptic2DSolRank_le_eleven (k : Fin 7) : elliptic2DSolRank k ≤ 11 := by
  rw [elliptic2DSolRank_eq_vec]; fin_cases k <;> decide

/-- Rank-`≤ 6` semi-discrete Block TT for the 2D (`d = 6`) Lagrange multiplier `λ(ξ)`. -/
def elliptic2DLamTT {n_x : ℕ} (M_y M_u B : Matrix (Fin n_x) (Fin n_x) ℝ)
    (A : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (y_d g₀ d₁ d₂ d₃ d₄ : Fin n_x → ℝ) :
    SemiDiscreteBlockTT 6 n_x (fun _ ↦ ℝ) elliptic2DLamRank ℝ :=
  let Q := ellipticQ (X := fun _ ↦ ℝ) M_y M_u B A
  let T₀ := SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ) (fun x₀ ↦ Q x₀ *ᵥ y_d) (fun _ _ ↦ 1)
  let Tg := SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
    (fun x₀ ↦ Q x₀ *ᵥ ((A x₀)⁻¹ *ᵥ g₀)) (modeFactor6 1 elliptic1DForcingScalar)
  let T₁ := SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
    (fun x₀ ↦ Q x₀ *ᵥ ((A x₀)⁻¹ *ᵥ d₁)) (modeFactor6 2 elliptic1DBoundaryLeft)
  let T₂ := SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
    (fun x₀ ↦ Q x₀ *ᵥ ((A x₀)⁻¹ *ᵥ d₂)) (modeFactor6 3 elliptic1DBoundaryRight)
  let T₃ := SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
    (fun x₀ ↦ Q x₀ *ᵥ ((A x₀)⁻¹ *ᵥ d₃)) (modeFactor6 4 elliptic1DBoundaryLeft)
  let T₄ := SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
    (fun x₀ ↦ Q x₀ *ᵥ ((A x₀)⁻¹ *ᵥ d₄)) (modeFactor6 5 elliptic1DBoundaryRight)
  (((((T₀.add Tg rfl rfl).add T₁ (sumRank_last _ _) rfl).add T₂ (sumRank_last _ _) rfl).add
      T₃ (sumRank_last _ _) rfl).add T₄ (sumRank_last _ _) rfl)

/-- Rank-`≤ 11` semi-discrete Block TT for the stacked 2D (`d = 6`) KKT solution `[y, u, λ]`. -/
def elliptic2DStackedTT {n_x : ℕ} (M_y M_u B : Matrix (Fin n_x) (Fin n_x) ℝ)
    (A : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (y_d g₀ d₁ d₂ d₃ d₄ : Fin n_x → ℝ) :
    SemiDiscreteBlockTT 6 (n_x + n_x + n_x) (fun _ ↦ ℝ) elliptic2DSolRank ℝ :=
  let I : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun _ ↦ 1
  let Z : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun _ ↦ 0
  let S₀ := (elliptic2DLamTT M_y M_u B A y_d g₀ d₁ d₂ d₃ d₄).stack3
    (fun x₀ ↦ (A x₀)⁻¹ * B * M_u⁻¹ * Bᵀ) (fun _ ↦ M_u⁻¹ * Bᵀ) I
  let Yg := (SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ) (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ g₀)
    (modeFactor6 1 elliptic1DForcingScalar)).stack3 I Z Z
  let Y₁ := (SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ) (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ d₁)
    (modeFactor6 2 elliptic1DBoundaryLeft)).stack3 I Z Z
  let Y₂ := (SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ) (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ d₂)
    (modeFactor6 3 elliptic1DBoundaryRight)).stack3 I Z Z
  let Y₃ := (SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ) (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ d₃)
    (modeFactor6 4 elliptic1DBoundaryLeft)).stack3 I Z Z
  let Y₄ := (SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ) (fun x₀ ↦ -(A x₀)⁻¹ *ᵥ d₄)
    (modeFactor6 5 elliptic1DBoundaryRight)).stack3 I Z Z
  (((((S₀.add Yg elliptic2DLamRank_last rfl).add Y₁ (sumRank_last _ _) rfl).add
      Y₂ (sumRank_last _ _) rfl).add Y₃ (sumRank_last _ _) rfl).add Y₄ (sumRank_last _ _) rfl)

/-- Exact TT rank-`≤ 11` (`![1, 11, 11, 11, 11, 11, 1]`) solution theorem for the 2D (`d = 6`)
uncertain elliptic PDE KKT system with stochastic corner/edge Dirichlet data and stiffness
`elliptic1DStiffness K₀`. -/
theorem elliptic2DBenchmark_rank_le_eleven {n_x : ℕ} {M_y M_u K₀ : Matrix (Fin n_x) (Fin n_x) ℝ}
    (B : Matrix (Fin n_x) (Fin n_x) ℝ) (y_d g₀ d₁ d₂ d₃ d₄ : Fin n_x → ℝ)
    (hK₀_symm : K₀.IsSymm) (hK₀_unit : IsUnit K₀) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) :
    let U_sol := elliptic2DStackedTT M_y M_u B (elliptic1DStiffness K₀) y_d g₀ d₁ d₂ d₃ d₄
    (∀ k : Fin 7, elliptic2DSolRank k ≤ 11) ∧
      (∀ ξ : Fin 6 → ℝ, ellipticKKTMat (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀) (ξ 0) *ᵥ
          Matrix.vec3 (fun i ↦ U_sol.eval ξ (Fin.castAdd n_x (Fin.castAdd n_x i)))
            (fun i ↦ U_sol.eval ξ (Fin.castAdd n_x (Fin.natAdd n_x i)))
            (fun i ↦ U_sol.eval ξ (Fin.natAdd (n_x + n_x) i)) =
        elliptic2DKKTRhs M_y y_d g₀ d₁ d₂ d₃ d₄ ξ) ∧
      ∀ {n : Fin 6 → ℕ} (pts : (p : Fin 6) → Fin (n p) → ℝ) (row : Fin (n_x + n_x + n_x)),
        TensorTrain.AdmitsTTWithRanks elliptic2DSolRank ((U_sol.sampleToBlockTT pts).eval row) := by
  intro U_sol
  refine ⟨elliptic2DSolRank_le_eleven, fun ξ ↦ ?_, fun pts row ↦
    (U_sol.sampleToBlockTT pts).admitsTTWithRanks_sliceAtSpatial
      elliptic2DSolRank_zero elliptic2DSolRank_last row⟩
  let btot : Fin n_x → ℝ := elliptic1DBoundaryLeft (ξ 2) • d₁ +
    elliptic1DBoundaryRight (ξ 3) • d₂ + elliptic1DBoundaryLeft (ξ 4) • d₃ +
    elliptic1DBoundaryRight (ξ 5) • d₄
  let ξ4 : Fin 4 → ℝ := fun p ↦
    if p = 0 then ξ 0 else if p = 1 then ξ 1 else if p = 2 then 1 else 0
  have hξ4_0 : ξ4 0 = ξ 0 := rfl
  have hξ4_1 : ξ4 1 = ξ 1 := rfl
  have hξ4_2 : ξ4 2 = 1 := rfl
  have hsol4 := ellipticKKTMat_mulVec_solution (X := fun _ ↦ ℝ) B y_d
    (fun x₁ ↦ elliptic1DForcingScalar x₁ • g₀) (fun x₂ ↦ x₂ • btot) (fun _ ↦ 0) (ξ := ξ4)
    (isSymm_elliptic1DStiffness hK₀_symm (ξ 0)) (isUnit_elliptic1DStiffness hK₀_unit (ξ 0)) hMy hMu
  have hlam_eq : (elliptic2DLamTT M_y M_u B (elliptic1DStiffness K₀) y_d g₀ d₁ d₂ d₃ d₄).eval ξ =
      ellipticLam (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀) y_d
        (fun x₁ ↦ elliptic1DForcingScalar x₁ • g₀) (fun x₂ ↦ x₂ • btot) (fun _ ↦ 0) ξ4 := by
    change ((((((SemiDiscreteBlockTT.ofRankOne _ _).add _ rfl rfl).add _ (sumRank_last _ _) rfl).add
      _ (sumRank_last _ _) rfl).add _ (sumRank_last _ _) rfl).add
      _ (sumRank_last _ _) rfl).eval ξ = _
    simp only [SemiDiscreteBlockTT.eval_add, Pi.add_apply, eval_ofRankOne6_const,
      eval_ofRankOne6_mode _ (by decide : (1 : Fin 6) ≠ 0),
      eval_ofRankOne6_mode _ (by decide : (2 : Fin 6) ≠ 0),
      eval_ofRankOne6_mode _ (by decide : (3 : Fin 6) ≠ 0),
      eval_ofRankOne6_mode _ (by decide : (4 : Fin 6) ≠ 0),
      eval_ofRankOne6_mode _ (by decide : (5 : Fin 6) ≠ 0),
      ellipticLam_def, ellipticYg_def, ellipticY3_def, ellipticY4_def, hξ4_0, hξ4_1, hξ4_2]
    dsimp only [btot]
    ext i
    simp only [one_smul, Matrix.mulVec_zero, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.neg_mulVec, sub_zero, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum (row : Fin (n_x + n_x + n_x)) : U_sol.eval ξ row =
      ((elliptic2DLamTT M_y M_u B (elliptic1DStiffness K₀) y_d g₀ d₁ d₂ d₃ d₄).stack3
        (fun x₀ ↦ (elliptic1DStiffness K₀ x₀)⁻¹ * B * M_u⁻¹ * Bᵀ) (fun _ ↦ M_u⁻¹ * Bᵀ)
        (fun _ ↦ 1)).eval ξ row +
      ((SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
        (fun x₀ ↦ -(elliptic1DStiffness K₀ x₀)⁻¹ *ᵥ g₀)
        (modeFactor6 1 elliptic1DForcingScalar)).stack3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)).eval ξ
        row +
      ((SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
        (fun x₀ ↦ -(elliptic1DStiffness K₀ x₀)⁻¹ *ᵥ d₁)
        (modeFactor6 2 elliptic1DBoundaryLeft)).stack3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)).eval ξ
        row +
      ((SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
        (fun x₀ ↦ -(elliptic1DStiffness K₀ x₀)⁻¹ *ᵥ d₂)
        (modeFactor6 3 elliptic1DBoundaryRight)).stack3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)).eval ξ
        row +
      ((SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
        (fun x₀ ↦ -(elliptic1DStiffness K₀ x₀)⁻¹ *ᵥ d₃)
        (modeFactor6 4 elliptic1DBoundaryLeft)).stack3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)).eval ξ
        row +
      ((SemiDiscreteBlockTT.ofRankOne (X := fun _ ↦ ℝ)
        (fun x₀ ↦ -(elliptic1DStiffness K₀ x₀)⁻¹ *ᵥ d₄)
        (modeFactor6 5 elliptic1DBoundaryRight)).stack3 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)).eval ξ
        row := by
    change ((((((SemiDiscreteBlockTT.stack3 _ _ _ _).add _ elliptic2DLamRank_last rfl).add
      _ (sumRank_last _ _) rfl).add _ (sumRank_last _ _) rfl).add
      _ (sumRank_last _ _) rfl).add _ (sumRank_last _ _) rfl).eval ξ row = _
    simp only [SemiDiscreteBlockTT.eval_add, Pi.add_apply]
  have hy_eq : (fun i ↦ U_sol.eval ξ (Fin.castAdd n_x (Fin.castAdd n_x i))) =
      ellipticY (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀) y_d
        (fun x₁ ↦ elliptic1DForcingScalar x₁ • g₀) (fun x₂ ↦ x₂ • btot) (fun _ ↦ 0) ξ4 := by
    ext i; rw [hsum]
    rw [SemiDiscreteBlockTT.eval_stack3_left, SemiDiscreteBlockTT.eval_stack3_left,
      SemiDiscreteBlockTT.eval_stack3_left, SemiDiscreteBlockTT.eval_stack3_left,
      SemiDiscreteBlockTT.eval_stack3_left, SemiDiscreteBlockTT.eval_stack3_left,
      hlam_eq, eval_ofRankOne6_mode _ (by decide : (1 : Fin 6) ≠ 0),
      eval_ofRankOne6_mode _ (by decide : (2 : Fin 6) ≠ 0),
      eval_ofRankOne6_mode _ (by decide : (3 : Fin 6) ≠ 0),
      eval_ofRankOne6_mode _ (by decide : (4 : Fin 6) ≠ 0),
      eval_ofRankOne6_mode _ (by decide : (5 : Fin 6) ≠ 0),
      show (⟨0, NeZero.pos 6⟩ : Fin 6) = 0 from rfl,
      ← hξ4_0, ← ellipticYu_eq_mul_ellipticLam, ellipticY_def, ellipticYg_def, ellipticY3_def,
      ellipticY4_def, hξ4_0, hξ4_1, hξ4_2]
    dsimp only [btot]
    simp only [Matrix.one_mulVec, one_smul, Matrix.neg_mulVec, Matrix.mulVec_zero,
      Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    ring
  have hu_eq : (fun i ↦ U_sol.eval ξ (Fin.castAdd n_x (Fin.natAdd n_x i))) =
      ellipticU (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀) y_d
        (fun x₁ ↦ elliptic1DForcingScalar x₁ • g₀) (fun x₂ ↦ x₂ • btot) (fun _ ↦ 0) ξ4 := by
    ext i; rw [hsum]
    rw [SemiDiscreteBlockTT.eval_stack3_mid, SemiDiscreteBlockTT.eval_stack3_mid,
      SemiDiscreteBlockTT.eval_stack3_mid, SemiDiscreteBlockTT.eval_stack3_mid,
      SemiDiscreteBlockTT.eval_stack3_mid, SemiDiscreteBlockTT.eval_stack3_mid,
      hlam_eq, ellipticU_def]
    simp only [Matrix.zero_mulVec, Pi.zero_apply, add_zero]
  have hl_eq : (fun i ↦ U_sol.eval ξ (Fin.natAdd (n_x + n_x) i)) =
      ellipticLam (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀) y_d
        (fun x₁ ↦ elliptic1DForcingScalar x₁ • g₀) (fun x₂ ↦ x₂ • btot) (fun _ ↦ 0) ξ4 := by
    ext i; rw [hsum]
    rw [SemiDiscreteBlockTT.eval_stack3_right, SemiDiscreteBlockTT.eval_stack3_right,
      SemiDiscreteBlockTT.eval_stack3_right, SemiDiscreteBlockTT.eval_stack3_right,
      SemiDiscreteBlockTT.eval_stack3_right, SemiDiscreteBlockTT.eval_stack3_right, hlam_eq]
    simp only [Matrix.one_mulVec, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
  have hrhs_eq : ellipticKKTRhs (X := fun _ ↦ ℝ) M_y y_d
      (fun x₁ ↦ elliptic1DForcingScalar x₁ • g₀) (fun x₂ ↦ x₂ • btot) (fun _ ↦ 0) ξ4 =
      elliptic2DKKTRhs M_y y_d g₀ d₁ d₂ d₃ d₄ ξ := by
    rw [ellipticKKTRhs_def, elliptic2DKKTRhs_def, hξ4_1, hξ4_2]
    congr 1; ext i
    dsimp only [btot, elliptic1DBoundaryLeft, elliptic1DBoundaryRight,
      elliptic2DCorner1, elliptic2DCorner2, elliptic2DCorner3, elliptic2DCorner4]
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]
    ring
  rw [hy_eq, hu_eq, hl_eq, ← hrhs_eq]
  exact hsol4

/-- Concrete `n_x = 2` non-vacuity witness for the 2D (`d = 6`) uncertain elliptic PDE benchmark
with the non-identity 5-point 2D Dirichlet block `K₀ = Matrix.of ![![4, -1], ![-1, 4]]`,
simultaneously verifying corner continuity, positive uniform density `2^(-6)`, SPD stiffness, and
exact TT rank `≤ 11` across all `ξ ∈ ℝ⁶`. -/
theorem exists_elliptic2DBenchmark_fin2_witness :
    ellipticUniformDensity 6 = 1 / 64 ∧
      (∀ ξ : Fin 6 → ℝ, elliptic2DEdgeLeft ξ 0 = elliptic2DCorner1 ξ ∧
        elliptic2DEdgeTop ξ 1 = elliptic2DCorner3 ξ) ∧
      ∃ (K₀ M_y M_u B : Matrix (Fin 2) (Fin 2) ℝ) (y_d g₀ d₁ d₂ d₃ d₄ : Fin 2 → ℝ),
        K₀ ≠ 1 ∧ K₀.PosDef ∧ M_y.PosSemidef ∧ M_u.PosDef ∧ y_d ≠ 0 ∧
        (∀ k : Fin 7, elliptic2DSolRank k ≤ 11) ∧ ∀ ξ : Fin 6 → ℝ,
          let U_sol := elliptic2DStackedTT M_y M_u B (elliptic1DStiffness K₀) y_d g₀ d₁ d₂ d₃ d₄
          ellipticKKTMat (X := fun _ ↦ ℝ) M_y M_u B (elliptic1DStiffness K₀) (ξ 0) *ᵥ
              Matrix.vec3 (fun i ↦ U_sol.eval ξ (Fin.castAdd 2 (Fin.castAdd 2 i)))
                (fun i ↦ U_sol.eval ξ (Fin.castAdd 2 (Fin.natAdd 2 i)))
                (fun i ↦ U_sol.eval ξ (Fin.natAdd (2 + 2) i)) =
            elliptic2DKKTRhs M_y y_d g₀ d₁ d₂ d₃ d₄ ξ := by
  refine ⟨by rw [ellipticUniformDensity_def]; norm_num,
    fun ξ ↦ ⟨(elliptic2DEdge_corner_continuity ξ).1.1,
      (elliptic2DEdge_corner_continuity ξ).2.2.1.1⟩, ?_⟩
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(4 : ℝ), -1], ![-1, 4]]
  have hK₀_ne : K₀ ≠ 1 := fun h ↦ by
    have h00 : K₀ 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
    norm_num [K₀] at h00
  have hK₀_symm : K₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [K₀]
  have hK₀ : K₀.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hK₀_symm, fun {x} hx ↦ by
      have hquad : star x ⬝ᵥ (K₀ *ᵥ x) = 3 * (x 0) ^ 2 + 3 * (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
        simp [K₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hquad]; by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])⟩
  have hyd : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  have hbench := elliptic2DBenchmark_rank_le_eleven (K₀ := K₀)
    (M_y := 1) (M_u := 1) 1 ![1, -1] ![1, 1] ![1, 0] ![0, 1] ![1, 0] ![0, 1]
    hK₀_symm hK₀.isUnit Matrix.PosDef.one.posSemidef Matrix.PosDef.one
  exact ⟨K₀, 1, 1, 1, ![1, -1], ![1, 1], ![1, 0], ![0, 1], ![1, 0], ![0, 1],
    hK₀_ne, hK₀, Matrix.PosDef.one.posSemidef, Matrix.PosDef.one, hyd,
    hbench.1, hbench.2.1⟩

end Benchmark2D

end Papers.arxiv_2411_03989
