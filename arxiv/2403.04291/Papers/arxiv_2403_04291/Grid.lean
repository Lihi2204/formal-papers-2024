module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenghua Tong, Yongyong Cai, "Positivity
   preserving and mass conservative projection method for the Poisson-Nernst-Planck equation",
   arXiv:2403.04291, https://arxiv.org/abs/2403.04291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Periodic 2D Finite-Difference Grid, Operators, Norms, and Elliptic Solvers

2D periodic finite-difference discretization on $[a_l, a_l + L] \times [b_l, b_l + L]$ from
Section 2.1 of Tong and Cai (arXiv:2403.04291), built on
`PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D`
(`p.2` = $x$-index $i$, `p.1` = $y$-index $j$).

## Main declarations

* `GridFun`, `meshSize`, `gridPoint`, `interpGrid`, `constOne`, `IsMeanZero`, `avgX`, `avgY`.
* `diffFwdX`, `diffBwdX`, `diffFwdY`, `diffBwdY`, `laplacianH`, `divAvgGrad`.
* `l2Inner`, `l2Norm`, `lInfNorm`, `gradL2Inner`, `gradL2Norm`, `gradLInfNorm`, `h1Inner`,
  `h1Norm`, `gradH1Norm`, Cauchy–Schwarz, triangle, polarization, and averaging bounds.
* `summation_by_parts_laplacian`, `summation_by_parts_divAvgGrad`, `isMeanZero_laplacianH`,
  `isMeanZero_divAvgGrad`, `l2Norm_le_mul_gradL2Norm`, `lInfNorm_le_inv_mul_l2Norm`,
  `gradLInfNorm_le_inv_mul_gradL2Norm`, `l2Norm_laplacianH_sq`, `gradH1Norm_sq_eq`.
* `existsUnique_id_sub_smul_laplacianH`, `solveShiftedLaplacian`, `existsUnique_neg_laplacianH`,
  `solvePoisson`, `gradL2Norm_le_of_neg_laplacianH`, `gradH1Norm_le_of_neg_laplacianH`,
  `lInfNorm_le_of_isMeanZero_laplacianH`.

## Source correspondence

* `PNP_mp_arxiv.tex` (arXiv:2403.04291):
  * `\label{periobc}`: `GridFun`, `gridPoint`, `interpGrid`, `IsMeanZero`
  * `\label{lem:summation}`: `summation_by_parts_laplacian`, `summation_by_parts_divAvgGrad`
  * Sections 2.2 & 3.2: `l2Norm_le_mul_gradL2Norm`, `lInfNorm_le_inv_mul_l2Norm`,
    `gradLInfNorm_le_inv_mul_gradL2Norm`, `existsUnique_id_sub_smul_laplacianH`,
    `existsUnique_neg_laplacianH`, `gradL2Norm_le_of_neg_laplacianH`,
    `gradH1Norm_le_of_neg_laplacianH`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2403_04291

/-! ### 1. Discrete Grid, Mesh Size, Interpolation, Mean-Zero Space, and Averaging -/

section GridBasics

/-- Periodic grid function on `ZMod N × ZMod N` (`p.2` = $x$-index, `p.1` = $y$-index). -/
abbrev GridFun (N : ℕ) := ZMod N × ZMod N → ℝ

/-- Uniform mesh spacing $h = L / N$ on a square domain of side length $L$. -/
noncomputable def meshSize (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)
theorem meshSize_def (L : ℝ) (N : ℕ) : meshSize L N = L / (N : ℝ) := rfl
theorem meshSize_pos {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) : 0 < meshSize L N :=
  div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))
theorem meshSize_ne_zero {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) : meshSize L N ≠ 0 :=
  (meshSize_pos hL).ne'
theorem natCast_mul_meshSize (L : ℝ) (N : ℕ) [NeZero N] : (N : ℝ) * meshSize L N = L := by
  rw [meshSize_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-- Physical coordinates `(aₗ + i h, bₗ + j h)` corresponding to `p = (j, i)`. -/
noncomputable def gridPoint (aₗ bₗ L : ℝ) (N : ℕ) (p : ZMod N × ZMod N) : ℝ × ℝ :=
  (aₗ + (p.2.val : ℝ) * meshSize L N, bₗ + (p.1.val : ℝ) * meshSize L N)
theorem gridPoint_def (aₗ bₗ L : ℝ) (N : ℕ) (p : ZMod N × ZMod N) : gridPoint aₗ bₗ L N p =
    (aₗ + (p.2.val : ℝ) * meshSize L N, bₗ + (p.1.val : ℝ) * meshSize L N) := rfl
@[simp] theorem gridPoint_fst (aₗ bₗ L : ℝ) (N : ℕ) (p : ZMod N × ZMod N) :
    (gridPoint aₗ bₗ L N p).1 = aₗ + (p.2.val : ℝ) * meshSize L N := rfl
@[simp] theorem gridPoint_snd (aₗ bₗ L : ℝ) (N : ℕ) (p : ZMod N × ZMod N) :
    (gridPoint aₗ bₗ L N p).2 = bₗ + (p.1.val : ℝ) * meshSize L N := rfl

/-- Nodal interpolation operator $I_h f$ evaluating `f : ℝ × ℝ → ℝ` on the periodic grid. -/
noncomputable def interpGrid (aₗ bₗ L : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) : GridFun N :=
  fun p ↦ f (gridPoint aₗ bₗ L N p)
theorem interpGrid_def (aₗ bₗ L : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) :
    interpGrid aₗ bₗ L N f = fun p ↦ f (gridPoint aₗ bₗ L N p) := rfl
@[simp] theorem interpGrid_apply (aₗ bₗ L : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) (p : ZMod N × ZMod N) :
    interpGrid aₗ bₗ L N f p = f (gridPoint aₗ bₗ L N p) := rfl

/-- Constant-one grid function `1 ∈ X`. -/
def constOne (N : ℕ) : GridFun N := fun _ ↦ 1
theorem constOne_def (N : ℕ) : constOne N = fun _ ↦ 1 := rfl
@[simp] theorem constOne_apply (N : ℕ) (p : ZMod N × ZMod N) : constOne N p = 1 := rfl

/-- Membership predicate for the mean-zero periodic subspace $X_0$. -/
def IsMeanZero {N : ℕ} [NeZero N] (u : GridFun N) : Prop := ∑ p : ZMod N × ZMod N, u p = 0
@[simp] theorem isMeanZero_iff {N : ℕ} [NeZero N] (u : GridFun N) :
    IsMeanZero u ↔ ∑ p : ZMod N × ZMod N, u p = 0 := Iff.rfl
theorem isMeanZero_zero (N : ℕ) [NeZero N] : IsMeanZero (0 : GridFun N) := by simp
theorem isMeanZero_add {N : ℕ} [NeZero N] {u v : GridFun N}
    (hu : IsMeanZero u) (hv : IsMeanZero v) : IsMeanZero (u + v) := by
  simp [Finset.sum_add_distrib, (isMeanZero_iff u).mp hu, (isMeanZero_iff v).mp hv]
theorem isMeanZero_sub {N : ℕ} [NeZero N] {u v : GridFun N}
    (hu : IsMeanZero u) (hv : IsMeanZero v) : IsMeanZero (u - v) := by
  simp [Finset.sum_sub_distrib, (isMeanZero_iff u).mp hu, (isMeanZero_iff v).mp hv]
theorem isMeanZero_neg {N : ℕ} [NeZero N] {u : GridFun N} (hu : IsMeanZero u) :
    IsMeanZero (-u) := by simp [(isMeanZero_iff u).mp hu]
theorem isMeanZero_smul {N : ℕ} [NeZero N] (c : ℝ) {u : GridFun N} (hu : IsMeanZero u) :
    IsMeanZero (c • u) := by simp [← Finset.mul_sum, (isMeanZero_iff u).mp hu]

/-- Backward averaging operator $\mathcal{A}_x$ in the $x$ (`p.2`) direction. -/
noncomputable def avgX {N : ℕ} (u : GridFun N) : GridFun N :=
  fun p ↦ (u p + u (p.1, p.2 - 1)) / 2
/-- Backward averaging operator $\mathcal{A}_y$ in the $y$ (`p.1`) direction. -/
noncomputable def avgY {N : ℕ} (u : GridFun N) : GridFun N :=
  fun p ↦ (u p + u (p.1 - 1, p.2)) / 2

private lemma avg_add {N : ℕ} (f : ZMod N × ZMod N → ZMod N × ZMod N) (u v : GridFun N) :
    (fun p ↦ ((u + v) p + (u + v) (f p)) / 2) =
      (fun p ↦ (u p + u (f p)) / 2) + (fun p ↦ (v p + v (f p)) / 2) := by
  ext p; simp only [Pi.add_apply]; ring
private lemma avg_sub {N : ℕ} (f : ZMod N × ZMod N → ZMod N × ZMod N) (u v : GridFun N) :
    (fun p ↦ ((u - v) p + (u - v) (f p)) / 2) =
      (fun p ↦ (u p + u (f p)) / 2) - (fun p ↦ (v p + v (f p)) / 2) := by
  ext p; simp only [Pi.sub_apply]; ring
private lemma avg_smul {N : ℕ} (f : ZMod N × ZMod N → ZMod N × ZMod N) (c : ℝ) (u : GridFun N) :
    (fun p ↦ ((c • u) p + (c • u) (f p)) / 2) = c • (fun p ↦ (u p + u (f p)) / 2) := by
  ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring

variable {N : ℕ} (c : ℝ) (u v : GridFun N)

theorem avgX_def : avgX u = fun p ↦ (u p + u (p.1, p.2 - 1)) / 2 := rfl
theorem avgY_def : avgY u = fun p ↦ (u p + u (p.1 - 1, p.2)) / 2 := rfl
theorem avgX_apply (p : ZMod N × ZMod N) : avgX u p = (u p + u (p.1, p.2 - 1)) / 2 := rfl
theorem avgY_apply (p : ZMod N × ZMod N) : avgY u p = (u p + u (p.1 - 1, p.2)) / 2 := rfl
@[simp] theorem avgX_zero (N : ℕ) : avgX (0 : GridFun N) = 0 := by ext p; simp [avgX_apply]
@[simp] theorem avgY_zero (N : ℕ) : avgY (0 : GridFun N) = 0 := by ext p; simp [avgY_apply]
@[simp] theorem avgX_constOne (N : ℕ) : avgX (constOne N) = constOne N := by
  ext p; rw [avgX_apply, constOne_apply, constOne_apply]; norm_num
@[simp] theorem avgY_constOne (N : ℕ) : avgY (constOne N) = constOne N := by
  ext p; rw [avgY_apply, constOne_apply, constOne_apply]; norm_num
theorem avgX_add : avgX (u + v) = avgX u + avgX v := avg_add _ u v
theorem avgY_add : avgY (u + v) = avgY u + avgY v := avg_add _ u v
theorem avgX_sub : avgX (u - v) = avgX u - avgX v := avg_sub _ u v
theorem avgY_sub : avgY (u - v) = avgY u - avgY v := avg_sub _ u v
theorem avgX_smul : avgX (c • u) = c • avgX u := avg_smul _ c u
theorem avgY_smul : avgY (c • u) = c • avgY u := avg_smul _ c u

end GridBasics

/-! ### 2. Finite-Difference and Discrete Elliptic Operators -/

section DifferenceOperators

open Matrix

private lemma mv_zero {N : ℕ} [NeZero N] (a : ℝ)
    (A : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) :
    a • (A *ᵥ (0 : GridFun N)) = 0 := by rw [mulVec_zero, smul_zero]
private lemma mv_add {N : ℕ} [NeZero N] (a : ℝ)
    (A : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) (u v : GridFun N) :
    a • (A *ᵥ (u + v)) = a • (A *ᵥ u) + a • (A *ᵥ v) := by rw [mulVec_add, smul_add]
private lemma mv_sub {N : ℕ} [NeZero N] (a : ℝ)
    (A : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) (u v : GridFun N) :
    a • (A *ᵥ (u - v)) = a • (A *ᵥ u) - a • (A *ᵥ v) := by rw [mulVec_sub, smul_sub]
private lemma mv_neg {N : ℕ} [NeZero N] (a : ℝ)
    (A : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) (u : GridFun N) :
    a • (A *ᵥ (-u)) = -(a • (A *ᵥ u)) := by rw [mulVec_neg, smul_neg]
private lemma mv_smul {N : ℕ} [NeZero N] (a c : ℝ)
    (A : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) (u : GridFun N) :
    a • (A *ᵥ (c • u)) = c • (a • (A *ᵥ u)) := by rw [mulVec_smul, smul_comm]
private lemma mv_comm {N : ℕ} [NeZero N] (a : ℝ)
    {A B : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ} (h : A * B = B * A) (u : GridFun N) :
    a • (A *ᵥ (a • (B *ᵥ u))) = a • (B *ᵥ (a • (A *ᵥ u))) := by
  simp only [mulVec_smul, mulVec_mulVec, h]

variable (L : ℝ) (N : ℕ) [NeZero N]

/-- Periodic forward finite-difference operator $D_x^+$ in the $x$ (`p.2`) direction. -/
noncomputable def diffFwdX (u : GridFun N) : GridFun N := (meshSize L N)⁻¹ • (periodicDiffX N *ᵥ u)
/-- Periodic backward finite-difference operator $D_x^-$ in the $x$ (`p.2`) direction. -/
noncomputable def diffBwdX (u : GridFun N) : GridFun N :=
  (meshSize L N)⁻¹ • (periodicBackwardDiffX N *ᵥ u)
/-- Periodic forward finite-difference operator $D_y^+$ in the $y$ (`p.1`) direction. -/
noncomputable def diffFwdY (u : GridFun N) : GridFun N := (meshSize L N)⁻¹ • (periodicDiffY N *ᵥ u)
/-- Periodic backward finite-difference operator $D_y^-$ in the $y$ (`p.1`) direction. -/
noncomputable def diffBwdY (u : GridFun N) : GridFun N :=
  (meshSize L N)⁻¹ • (periodicBackwardDiffY N *ᵥ u)
/-- Standard 2D periodic five-point discrete Laplacian $\Delta_h u = -h^{-2} L_{2D} u$. -/
noncomputable def laplacianH (u : GridFun N) : GridFun N :=
  -((meshSize L N) ^ 2)⁻¹ • (periodicLaplacian2D N *ᵥ u)
/-- Variable-coefficient discrete divergence $\nabla_h^+ \cdot ((\mathcal{A} w) \nabla_h^- u)$. -/
noncomputable def divAvgGrad (w u : GridFun N) : GridFun N :=
  diffFwdX L N (fun p ↦ avgX w p * diffBwdX L N u p) +
    diffFwdY L N (fun p ↦ avgY w p * diffBwdY L N u p)

variable (c : ℝ) (u v w : GridFun N)

theorem diffFwdX_def : diffFwdX L N u = (meshSize L N)⁻¹ • (periodicDiffX N *ᵥ u) := rfl
theorem diffBwdX_def : diffBwdX L N u = (meshSize L N)⁻¹ • (periodicBackwardDiffX N *ᵥ u) := rfl
theorem diffFwdY_def : diffFwdY L N u = (meshSize L N)⁻¹ • (periodicDiffY N *ᵥ u) := rfl
theorem diffBwdY_def : diffBwdY L N u = (meshSize L N)⁻¹ • (periodicBackwardDiffY N *ᵥ u) := rfl
theorem laplacianH_def :
    laplacianH L N u = -((meshSize L N) ^ 2)⁻¹ • (periodicLaplacian2D N *ᵥ u) := rfl
theorem divAvgGrad_def : divAvgGrad L N w u = diffFwdX L N (fun p ↦ avgX w p * diffBwdX L N u p) +
    diffFwdY L N (fun p ↦ avgY w p * diffBwdY L N u p) := rfl

theorem diffFwdX_apply (p : ZMod N × ZMod N) :
    diffFwdX L N u p = (meshSize L N)⁻¹ * (u (p.1, p.2 + 1) - u p) := by
  rcases p with ⟨j, i⟩; rw [diffFwdX_def, Pi.smul_apply, smul_eq_mul, periodicDiffX_mulVec]
theorem diffBwdX_apply (p : ZMod N × ZMod N) :
    diffBwdX L N u p = (meshSize L N)⁻¹ * (u p - u (p.1, p.2 - 1)) := by
  rcases p with ⟨j, i⟩; rw [diffBwdX_def, Pi.smul_apply, smul_eq_mul, periodicBackwardDiffX_mulVec]
theorem diffFwdY_apply (p : ZMod N × ZMod N) :
    diffFwdY L N u p = (meshSize L N)⁻¹ * (u (p.1 + 1, p.2) - u p) := by
  rcases p with ⟨j, i⟩; rw [diffFwdY_def, Pi.smul_apply, smul_eq_mul, periodicDiffY_mulVec]
theorem diffBwdY_apply (p : ZMod N × ZMod N) :
    diffBwdY L N u p = (meshSize L N)⁻¹ * (u p - u (p.1 - 1, p.2)) := by
  rcases p with ⟨j, i⟩; rw [diffBwdY_def, Pi.smul_apply, smul_eq_mul, periodicBackwardDiffY_mulVec]
theorem laplacianH_apply (p : ZMod N × ZMod N) : laplacianH L N u p = ((meshSize L N) ^ 2)⁻¹ *
    (u (p.1, p.2 + 1) + u (p.1, p.2 - 1) + u (p.1 + 1, p.2) + u (p.1 - 1, p.2) - 4 * u p) := by
  rcases p with ⟨j, i⟩
  rw [laplacianH_def, Pi.smul_apply, smul_eq_mul, periodicLaplacian2D_mulVec]; ring

@[simp] theorem diffFwdX_zero : diffFwdX L N 0 = 0 := mv_zero _ _
@[simp] theorem diffBwdX_zero : diffBwdX L N 0 = 0 := mv_zero _ _
@[simp] theorem diffFwdY_zero : diffFwdY L N 0 = 0 := mv_zero _ _
@[simp] theorem diffBwdY_zero : diffBwdY L N 0 = 0 := mv_zero _ _
@[simp] theorem laplacianH_zero : laplacianH L N 0 = 0 := mv_zero _ _
@[simp] theorem diffFwdX_const : diffFwdX L N (fun _ ↦ c) = 0 := by ext p; simp [diffFwdX_apply]
@[simp] theorem diffBwdX_const : diffBwdX L N (fun _ ↦ c) = 0 := by ext p; simp [diffBwdX_apply]
@[simp] theorem diffFwdY_const : diffFwdY L N (fun _ ↦ c) = 0 := by ext p; simp [diffFwdY_apply]
@[simp] theorem diffBwdY_const : diffBwdY L N (fun _ ↦ c) = 0 := by ext p; simp [diffBwdY_apply]
@[simp] theorem laplacianH_const : laplacianH L N (fun _ ↦ c) = 0 := by
  rw [laplacianH_def, periodicLaplacian2D_mulVec_const, smul_zero]

theorem diffFwdX_add : diffFwdX L N (u + v) = diffFwdX L N u + diffFwdX L N v := mv_add _ _ u v
theorem diffBwdX_add : diffBwdX L N (u + v) = diffBwdX L N u + diffBwdX L N v := mv_add _ _ u v
theorem diffFwdY_add : diffFwdY L N (u + v) = diffFwdY L N u + diffFwdY L N v := mv_add _ _ u v
theorem diffBwdY_add : diffBwdY L N (u + v) = diffBwdY L N u + diffBwdY L N v := mv_add _ _ u v
theorem laplacianH_add : laplacianH L N (u + v) = laplacianH L N u + laplacianH L N v :=
  mv_add _ _ u v
theorem diffFwdX_sub : diffFwdX L N (u - v) = diffFwdX L N u - diffFwdX L N v := mv_sub _ _ u v
theorem diffBwdX_sub : diffBwdX L N (u - v) = diffBwdX L N u - diffBwdX L N v := mv_sub _ _ u v
theorem diffFwdY_sub : diffFwdY L N (u - v) = diffFwdY L N u - diffFwdY L N v := mv_sub _ _ u v
theorem diffBwdY_sub : diffBwdY L N (u - v) = diffBwdY L N u - diffBwdY L N v := mv_sub _ _ u v
theorem laplacianH_sub : laplacianH L N (u - v) = laplacianH L N u - laplacianH L N v :=
  mv_sub _ _ u v
theorem diffFwdX_neg : diffFwdX L N (-u) = -diffFwdX L N u := mv_neg _ _ u
theorem diffBwdX_neg : diffBwdX L N (-u) = -diffBwdX L N u := mv_neg _ _ u
theorem diffFwdY_neg : diffFwdY L N (-u) = -diffFwdY L N u := mv_neg _ _ u
theorem diffBwdY_neg : diffBwdY L N (-u) = -diffBwdY L N u := mv_neg _ _ u
theorem laplacianH_neg : laplacianH L N (-u) = -laplacianH L N u := mv_neg _ _ u
theorem diffFwdX_smul : diffFwdX L N (c • u) = c • diffFwdX L N u := mv_smul _ c _ u
theorem diffBwdX_smul : diffBwdX L N (c • u) = c • diffBwdX L N u := mv_smul _ c _ u
theorem diffFwdY_smul : diffFwdY L N (c • u) = c • diffFwdY L N u := mv_smul _ c _ u
theorem diffBwdY_smul : diffBwdY L N (c • u) = c • diffBwdY L N u := mv_smul _ c _ u
theorem laplacianH_smul : laplacianH L N (c • u) = c • laplacianH L N u := mv_smul _ c _ u

theorem diffFwdX_diffFwdY_comm : diffFwdX L N (diffFwdY L N u) = diffFwdY L N (diffFwdX L N u) :=
  mv_comm _ (periodicDiffX_mul_periodicDiffY_comm N) u
theorem diffBwdX_diffBwdY_comm : diffBwdX L N (diffBwdY L N u) = diffBwdY L N (diffBwdX L N u) :=
  mv_comm _ (periodicBackwardDiffX_mul_periodicBackwardDiffY_comm N) u
theorem diffFwdX_diffBwdY_comm : diffFwdX L N (diffBwdY L N u) = diffBwdY L N (diffFwdX L N u) :=
  mv_comm _ (periodicDiffX_mul_periodicBackwardDiffY_comm N) u
theorem diffBwdX_diffFwdY_comm : diffBwdX L N (diffFwdY L N u) = diffFwdY L N (diffBwdX L N u) :=
  mv_comm _ (periodicBackwardDiffX_mul_periodicDiffY_comm N) u
theorem diffFwdX_diffBwdX_comm : diffFwdX L N (diffBwdX L N u) = diffBwdX L N (diffFwdX L N u) :=
  mv_comm _ (periodicDiffX_mul_periodicBackwardDiffX_comm N) u
theorem diffFwdY_diffBwdY_comm : diffFwdY L N (diffBwdY L N u) = diffBwdY L N (diffFwdY L N u) :=
  mv_comm _ (periodicDiffY_mul_periodicBackwardDiffY_comm N) u

/-- Factorization $\Delta_h u = D_x^+ D_x^- u + D_y^+ D_y^- u$. -/
theorem laplacianH_eq_diffFwdX_diffBwdX_add :
    laplacianH L N u = diffFwdX L N (diffBwdX L N u) + diffFwdY L N (diffBwdY L N u) := by
  ext ⟨j, i⟩
  rw [laplacianH_apply, Pi.add_apply, diffFwdX_apply, diffBwdX_apply, diffBwdX_apply,
    diffFwdY_apply, diffBwdY_apply, diffBwdY_apply, add_sub_cancel_right, add_sub_cancel_right,
    sq, mul_inv]; ring

/-- Specialization $\Delta_h u = \nabla_h^+ \cdot ((\mathcal{A} 1) \nabla_h^- u)$. -/
theorem laplacianH_eq_divAvgGrad_one : laplacianH L N u = divAvgGrad L N (constOne N) u := by
  rw [divAvgGrad_def, avgX_constOne, avgY_constOne]; simp only [constOne_apply, one_mul]
  exact laplacianH_eq_diffFwdX_diffBwdX_add L N u

@[simp] theorem divAvgGrad_zero_left : divAvgGrad L N 0 u = 0 := by
  ext p; simp [divAvgGrad_def, avgX_apply, avgY_apply]
@[simp] theorem divAvgGrad_zero_right : divAvgGrad L N w 0 = 0 := by ext p; simp [divAvgGrad_def]
theorem divAvgGrad_add_left :
    divAvgGrad L N (u + v) w = divAvgGrad L N u w + divAvgGrad L N v w := by
  ext p; simp only [divAvgGrad_def, Pi.add_apply, diffFwdX_apply, diffFwdY_apply,
    avgX_apply, avgY_apply]; ring
theorem divAvgGrad_sub_left :
    divAvgGrad L N (u - v) w = divAvgGrad L N u w - divAvgGrad L N v w := by
  ext p; simp only [divAvgGrad_def, Pi.add_apply, Pi.sub_apply, diffFwdX_apply, diffFwdY_apply,
    avgX_apply, avgY_apply]; ring
theorem divAvgGrad_smul_left : divAvgGrad L N (c • w) u = c • divAvgGrad L N w u := by
  ext p; simp only [divAvgGrad_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, diffFwdX_apply,
    diffFwdY_apply, avgX_apply, avgY_apply]; ring
theorem divAvgGrad_add_right :
    divAvgGrad L N w (u + v) = divAvgGrad L N w u + divAvgGrad L N w v := by
  ext p; simp only [divAvgGrad_def, Pi.add_apply, diffFwdX_apply, diffFwdY_apply,
    diffBwdX_add, diffBwdY_add]; ring
theorem divAvgGrad_sub_right :
    divAvgGrad L N w (u - v) = divAvgGrad L N w u - divAvgGrad L N w v := by
  ext p; simp only [divAvgGrad_def, Pi.add_apply, Pi.sub_apply, diffFwdX_apply, diffFwdY_apply,
    diffBwdX_sub, diffBwdY_sub]; ring
theorem divAvgGrad_smul_right : divAvgGrad L N w (c • u) = c • divAvgGrad L N w u := by
  ext p; simp only [divAvgGrad_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, diffFwdX_apply,
    diffFwdY_apply, diffBwdX_smul, diffBwdY_smul]; ring

end DifferenceOperators

/-! ### 3. Discrete Inner Products, Norms, and Algebraic Identities -/

section BilinearHelpers

private lemma bil_cs {N : ℕ} {B : GridFun N → GridFun N → ℝ}
    (hc : ∀ u v, B u v = B v u) (ha : ∀ u v w, B (u + v) w = B u w + B v w)
    (hs : ∀ c u v, B (c • u) v = c * B u v) (hn : ∀ u, 0 ≤ B u u) (u v : GridFun N) :
    |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  have hb : ∀ x y z, B x (y + z) = B x y + B x z := fun x y z ↦ by rw [hc, ha, hc, hc z]
  have hq : ∀ t : ℝ, 0 ≤ B u u * t ^ 2 + 2 * B u v * t + B v v := fun t ↦ by
    have h := hn (t • u + v)
    rw [ha, hb, hb, hs, hc u (t • u), hs, hs, hc v (t • u), hs] at h; nlinarith
  have hd : B u v ^ 2 ≤ B u u * B v v := by
    by_cases h0 : B u u = 0
    · have hb0 : B u v = 0 := by
        by_contra hb0; have h1 := hq (-(B v v + 1) / (2 * B u v))
        have : B u u * (-(B v v + 1) / (2 * B u v)) ^ 2 +
            2 * B u v * (-(B v v + 1) / (2 * B u v)) + B v v = -1 := by
          rw [h0]; field_simp; ring
        linarith
      simp [hb0, h0]
    · have hp : 0 < B u u := lt_of_le_of_ne (hn u) (Ne.symm h0)
      have h := hq (-B u v / B u u)
      have he : B u u * (-B u v / B u u) ^ 2 + 2 * B u v * (-B u v / B u u) + B v v =
          (B u u * B v v - B u v ^ 2) / B u u := by field_simp; ring
      rw [he] at h; have := mul_nonneg h hp.le; rw [div_mul_cancel₀ _ hp.ne'] at this; linarith
  rw [← Real.sqrt_mul (hn u), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hd

private lemma bil_tri {N : ℕ} {B : GridFun N → GridFun N → ℝ}
    (hc : ∀ u v, B u v = B v u) (ha : ∀ u v w, B (u + v) w = B u w + B v w)
    (hn : ∀ u, 0 ≤ B u u) (hcs : ∀ u v, |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v))
    (u v : GridFun N) : Real.sqrt (B (u + v) (u + v)) ≤ Real.sqrt (B u u) + Real.sqrt (B v v) := by
  have hb : ∀ x y z, B x (y + z) = B x y + B x z := fun x y z ↦ by rw [hc, ha, hc, hc z]
  have hsq : Real.sqrt (B (u + v) (u + v)) ^ 2 ≤ (Real.sqrt (B u u) + Real.sqrt (B v v)) ^ 2 := by
    rw [Real.sq_sqrt (hn _), ha, hb, hb, hc v u]
    nlinarith [(le_abs_self _).trans (hcs u v), Real.sq_sqrt (hn u), Real.sq_sqrt (hn v)]
  nlinarith [Real.sqrt_nonneg (B (u + v) (u + v)), Real.sqrt_nonneg (B u u),
    Real.sqrt_nonneg (B v v)]

end BilinearHelpers

section Norms

variable (L : ℝ) (N : ℕ) [NeZero N]

/-- Discrete $L^2$ inner product $\langle u, v \rangle = h^2 \sum_p u_p v_p$. -/
noncomputable def l2Inner (u v : GridFun N) : ℝ := (meshSize L N) ^ 2 * dotProduct u v
/-- Discrete $L^2$ norm $\|u\| = \sqrt{\langle u, u \rangle}$. -/
noncomputable def l2Norm (u : GridFun N) : ℝ := Real.sqrt (l2Inner L N u u)
/-- Discrete $L^\infty$ norm $\|u\|_\infty = \max_p |u_p|$. -/
noncomputable def lInfNorm (u : GridFun N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |u p|)
/-- Discrete gradient $L^2$ inner product $\langle \nabla_h^- u, \nabla_h^- v \rangle$. -/
noncomputable def gradL2Inner (u v : GridFun N) : ℝ :=
  l2Inner L N (diffBwdX L N u) (diffBwdX L N v) + l2Inner L N (diffBwdY L N u) (diffBwdY L N v)
/-- Discrete semi-$H^1$ norm $\|\nabla_h^- u\|$. -/
noncomputable def gradL2Norm (u : GridFun N) : ℝ := Real.sqrt (gradL2Inner L N u u)
private noncomputable def gMag (u : GridFun N) (p : ZMod N × ZMod N) : ℝ :=
  Real.sqrt ((diffBwdX L N u p) ^ 2 + (diffBwdY L N u p) ^ 2)
/-- Discrete gradient $L^\infty$ norm $\|\nabla_h^- u\|_\infty$. -/
noncomputable def gradLInfNorm (u : GridFun N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p ↦ Real.sqrt ((diffBwdX L N u p) ^ 2 + (diffBwdY L N u p) ^ 2))
/-- Discrete $H^1$ inner product $\langle u, v \rangle_{H^1}$. -/
noncomputable def h1Inner (u v : GridFun N) : ℝ := l2Inner L N u v + gradL2Inner L N u v
/-- Discrete $H^1$ norm $\|u\|_{H^1} = \sqrt{\|u\|^2 + \|\nabla_h^- u\|^2}$. -/
noncomputable def h1Norm (u : GridFun N) : ℝ := Real.sqrt (h1Inner L N u u)
/-- Discrete vector $H^1$ norm $\|\nabla_h^- u\|_{H^1}$. -/
noncomputable def gradH1Norm (u : GridFun N) : ℝ :=
  Real.sqrt (gradL2Inner L N u u + gradL2Inner L N (diffBwdX L N u) (diffBwdX L N u) +
    gradL2Inner L N (diffBwdY L N u) (diffBwdY L N u))

variable (c : ℝ) (u v w : GridFun N)

theorem l2Inner_def : l2Inner L N u v = (meshSize L N) ^ 2 * dotProduct u v := rfl
theorem l2Inner_comm : l2Inner L N u v = l2Inner L N v u := by
  rw [l2Inner_def, l2Inner_def, dotProduct_comm]
theorem l2Inner_add_left : l2Inner L N (u + v) w = l2Inner L N u w + l2Inner L N v w := by
  rw [l2Inner_def, add_dotProduct, mul_add]; rfl
theorem l2Inner_add_right : l2Inner L N u (v + w) = l2Inner L N u v + l2Inner L N u w := by
  rw [l2Inner_def, dotProduct_add, mul_add]; rfl
theorem l2Inner_sub_left : l2Inner L N (u - v) w = l2Inner L N u w - l2Inner L N v w := by
  rw [l2Inner_def, sub_dotProduct, mul_sub]; rfl
theorem l2Inner_sub_right : l2Inner L N u (v - w) = l2Inner L N u v - l2Inner L N u w := by
  rw [l2Inner_def, dotProduct_sub, mul_sub]; rfl
theorem l2Inner_smul_left : l2Inner L N (c • u) v = c * l2Inner L N u v := by
  rw [l2Inner_def, smul_dotProduct, smul_eq_mul, l2Inner_def]; ring
theorem l2Inner_smul_right : l2Inner L N u (c • v) = c * l2Inner L N u v := by
  rw [l2Inner_def, dotProduct_smul, smul_eq_mul, l2Inner_def]; ring
theorem l2Inner_neg_left : l2Inner L N (-u) v = -l2Inner L N u v := by
  rw [l2Inner_def, neg_dotProduct, mul_neg]; rfl
theorem l2Inner_neg_right : l2Inner L N u (-v) = -l2Inner L N u v := by
  rw [l2Inner_def, dotProduct_neg, mul_neg]; rfl
@[simp] theorem l2Inner_zero_left : l2Inner L N 0 v = 0 := by simp [l2Inner_def]
@[simp] theorem l2Inner_zero_right : l2Inner L N u 0 = 0 := by simp [l2Inner_def]
theorem l2Inner_self_nonneg : 0 ≤ l2Inner L N u u :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (u p))
theorem l2Inner_constOne_constOne : l2Inner L N (constOne N) (constOne N) = L ^ 2 := by
  rw [l2Inner_def, dotProduct]; simp only [constOne_apply, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
  calc (meshSize L N) ^ 2 * ((N : ℝ) * (N : ℝ)) = ((N : ℝ) * meshSize L N) ^ 2 := by ring
    _ = L ^ 2 := by rw [natCast_mul_meshSize]

theorem l2Norm_def : l2Norm L N u = Real.sqrt (l2Inner L N u u) := rfl
theorem l2Norm_nonneg : 0 ≤ l2Norm L N u := Real.sqrt_nonneg _
theorem l2Norm_sq : l2Norm L N u ^ 2 = l2Inner L N u u := Real.sq_sqrt (l2Inner_self_nonneg L N u)
@[simp] theorem l2Norm_zero : l2Norm L N 0 = 0 := by simp [l2Norm_def]
theorem l2Norm_neg : l2Norm L N (-u) = l2Norm L N u := by
  rw [l2Norm_def, l2Inner_neg_left, l2Inner_neg_right, neg_neg, l2Norm_def]
theorem l2Norm_smul : l2Norm L N (c • u) = |c| * l2Norm L N u := by
  rw [l2Norm_def, l2Inner_smul_left, l2Inner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm_def]

private lemma sup'_mul_nonneg {f : ZMod N × ZMod N → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    Finset.univ.sup' Finset.univ_nonempty (fun p ↦ a * f p) =
      a * Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' (f := f) (Finset.mem_univ p)) ha) ?_
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty f with ⟨p, _, hp⟩
  rw [hp]; exact Finset.le_sup' (f := fun q ↦ a * f q) (Finset.mem_univ p)

theorem lInfNorm_def : lInfNorm N u = Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |u p|) := rfl
theorem abs_apply_le_lInfNorm (p : ZMod N × ZMod N) : |u p| ≤ lInfNorm N u :=
  Finset.le_sup' (f := fun q ↦ |u q|) (Finset.mem_univ p)
theorem lInfNorm_nonneg : 0 ≤ lInfNorm N u :=
  (abs_nonneg (u (0, 0))).trans (abs_apply_le_lInfNorm N u (0, 0))
@[simp] theorem lInfNorm_zero : lInfNorm N 0 = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (lInfNorm_nonneg N 0)
theorem lInfNorm_neg : lInfNorm N (-u) = lInfNorm N u := by simp [lInfNorm_def]
theorem lInfNorm_smul : lInfNorm N (c • u) = |c| * lInfNorm N u := by
  simpa only [lInfNorm_def, Pi.smul_apply, smul_eq_mul, abs_mul] using
    sup'_mul_nonneg N (f := fun p ↦ |u p|) (abs_nonneg c)
theorem lInfNorm_add_le : lInfNorm N (u + v) ≤ lInfNorm N u + lInfNorm N v :=
  Finset.sup'_le _ _ fun p _ ↦ (abs_add_le (u p) (v p)).trans
    (add_le_add (abs_apply_le_lInfNorm N u p) (abs_apply_le_lInfNorm N v p))
theorem lInfNorm_sub_le : lInfNorm N (u - v) ≤ lInfNorm N u + lInfNorm N v := by
  rw [sub_eq_add_neg, ← lInfNorm_neg N v]; exact lInfNorm_add_le N u (-v)
theorem lInfNorm_eq_zero_iff : lInfNorm N u = 0 ↔ u = 0 :=
  ⟨fun h ↦ funext fun p ↦ abs_nonpos_iff.mp (h ▸ abs_apply_le_lInfNorm N u p),
    fun h ↦ h ▸ lInfNorm_zero N⟩

theorem gradL2Inner_def : gradL2Inner L N u v =
    l2Inner L N (diffBwdX L N u) (diffBwdX L N v) + l2Inner L N (diffBwdY L N u) (diffBwdY L N v) :=
  rfl
theorem gradL2Inner_comm : gradL2Inner L N u v = gradL2Inner L N v u := by
  rw [gradL2Inner_def, l2Inner_comm, l2Inner_comm (u := diffBwdY L N u)]; rfl
theorem gradL2Inner_add_left :
    gradL2Inner L N (u + v) w = gradL2Inner L N u w + gradL2Inner L N v w := by
  simp only [gradL2Inner_def, diffBwdX_add, diffBwdY_add, l2Inner_add_left]; ring
theorem gradL2Inner_add_right :
    gradL2Inner L N u (v + w) = gradL2Inner L N u v + gradL2Inner L N u w := by
  simp only [gradL2Inner_def, diffBwdX_add, diffBwdY_add, l2Inner_add_right]; ring
theorem gradL2Inner_sub_left :
    gradL2Inner L N (u - v) w = gradL2Inner L N u w - gradL2Inner L N v w := by
  simp only [gradL2Inner_def, diffBwdX_sub, diffBwdY_sub, l2Inner_sub_left]; ring
theorem gradL2Inner_sub_right :
    gradL2Inner L N u (v - w) = gradL2Inner L N u v - gradL2Inner L N u w := by
  simp only [gradL2Inner_def, diffBwdX_sub, diffBwdY_sub, l2Inner_sub_right]; ring
theorem gradL2Inner_smul_left : gradL2Inner L N (c • u) v = c * gradL2Inner L N u v := by
  simp only [gradL2Inner_def, diffBwdX_smul, diffBwdY_smul, l2Inner_smul_left]; ring
theorem gradL2Inner_smul_right : gradL2Inner L N u (c • v) = c * gradL2Inner L N u v := by
  simp only [gradL2Inner_def, diffBwdX_smul, diffBwdY_smul, l2Inner_smul_right]; ring
theorem gradL2Inner_neg_left : gradL2Inner L N (-u) v = -gradL2Inner L N u v := by
  simp only [gradL2Inner_def, diffBwdX_neg, diffBwdY_neg, l2Inner_neg_left]; ring
theorem gradL2Inner_neg_right : gradL2Inner L N u (-v) = -gradL2Inner L N u v := by
  simp only [gradL2Inner_def, diffBwdX_neg, diffBwdY_neg, l2Inner_neg_right]; ring
@[simp] theorem gradL2Inner_zero_left : gradL2Inner L N 0 v = 0 := by simp [gradL2Inner_def]
@[simp] theorem gradL2Inner_zero_right : gradL2Inner L N u 0 = 0 := by simp [gradL2Inner_def]
theorem gradL2Inner_self_nonneg : 0 ≤ gradL2Inner L N u u :=
  add_nonneg (l2Inner_self_nonneg L N _) (l2Inner_self_nonneg L N _)

theorem gradL2Norm_def : gradL2Norm L N u = Real.sqrt (gradL2Inner L N u u) := rfl
theorem gradL2Norm_nonneg : 0 ≤ gradL2Norm L N u := Real.sqrt_nonneg _
theorem gradL2Norm_sq : gradL2Norm L N u ^ 2 = gradL2Inner L N u u :=
  Real.sq_sqrt (gradL2Inner_self_nonneg L N u)
@[simp] theorem gradL2Norm_zero : gradL2Norm L N 0 = 0 := by simp [gradL2Norm_def]
theorem gradL2Norm_neg : gradL2Norm L N (-u) = gradL2Norm L N u := by
  rw [gradL2Norm_def, gradL2Inner_neg_left, gradL2Inner_neg_right, neg_neg, gradL2Norm_def]
theorem gradL2Norm_smul : gradL2Norm L N (c • u) = |c| * gradL2Norm L N u := by
  rw [gradL2Norm_def, gradL2Inner_smul_left, gradL2Inner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, gradL2Norm_def]

theorem gradLInfNorm_def : gradLInfNorm L N u = Finset.univ.sup' Finset.univ_nonempty
    (fun p ↦ Real.sqrt ((diffBwdX L N u p) ^ 2 + (diffBwdY L N u p) ^ 2)) := rfl
theorem gradLInfNorm_nonneg : 0 ≤ gradLInfNorm L N u :=
  (Real.sqrt_nonneg _).trans (Finset.le_sup' (f := gMag L N u) (Finset.mem_univ (0, 0)))
@[simp] theorem gradLInfNorm_zero : gradLInfNorm L N 0 = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (gradLInfNorm_nonneg L N 0)
theorem abs_diffBwdX_le_gradLInfNorm (p : ZMod N × ZMod N) :
    |diffBwdX L N u p| ≤ gradLInfNorm L N u :=
  (Real.sqrt_sq_eq_abs _).symm.le.trans <|
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans
      (Finset.le_sup' (f := gMag L N u) (Finset.mem_univ p))
theorem abs_diffBwdY_le_gradLInfNorm (p : ZMod N × ZMod N) :
    |diffBwdY L N u p| ≤ gradLInfNorm L N u :=
  (Real.sqrt_sq_eq_abs _).symm.le.trans <|
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans
      (Finset.le_sup' (f := gMag L N u) (Finset.mem_univ p))
theorem gradLInfNorm_neg : gradLInfNorm L N (-u) = gradLInfNorm L N u := by
  simp only [gradLInfNorm_def, diffBwdX_neg, diffBwdY_neg, Pi.neg_apply, neg_sq]
theorem gradLInfNorm_smul : gradLInfNorm L N (c • u) = |c| * gradLInfNorm L N u := by
  have h : gMag L N (c • u) = fun p ↦ |c| * gMag L N u p := by
    ext p; simp only [gMag, diffBwdX_smul, diffBwdY_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← mul_add, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  change Finset.univ.sup' Finset.univ_nonempty (gMag L N (c • u)) = _
  rw [h, sup'_mul_nonneg N (abs_nonneg c)]; rfl
theorem gradLInfNorm_add_le :
    gradLInfNorm L N (u + v) ≤ gradLInfNorm L N u + gradLInfNorm L N v := by
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  set a₁ := diffBwdX L N u p; set a₂ := diffBwdY L N u p
  set b₁ := diffBwdX L N v p; set b₂ := diffBwdY L N v p
  rw [diffBwdX_add, diffBwdY_add, Pi.add_apply, Pi.add_apply]
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.le.trans <|
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])
  have ht : Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤ gMag L N u p + gMag L N v p := by
    dsimp only [gMag]
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact Real.sqrt_le_sqrt (by
      nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg a₁) (sq_nonneg a₂)),
        Real.sq_sqrt (add_nonneg (sq_nonneg b₁) (sq_nonneg b₂))])
  exact ht.trans (add_le_add (Finset.le_sup' (f := gMag L N u) (Finset.mem_univ p))
    (Finset.le_sup' (f := gMag L N v) (Finset.mem_univ p)))

theorem h1Inner_def : h1Inner L N u v = l2Inner L N u v + gradL2Inner L N u v := rfl
theorem h1Inner_comm : h1Inner L N u v = h1Inner L N v u := by
  rw [h1Inner_def, l2Inner_comm, gradL2Inner_comm]; rfl
theorem h1Inner_add_left : h1Inner L N (u + v) w = h1Inner L N u w + h1Inner L N v w := by
  simp only [h1Inner_def, l2Inner_add_left, gradL2Inner_add_left]; ring
theorem h1Inner_add_right : h1Inner L N u (v + w) = h1Inner L N u v + h1Inner L N u w := by
  simp only [h1Inner_def, l2Inner_add_right, gradL2Inner_add_right]; ring
theorem h1Inner_sub_left : h1Inner L N (u - v) w = h1Inner L N u w - h1Inner L N v w := by
  simp only [h1Inner_def, l2Inner_sub_left, gradL2Inner_sub_left]; ring
theorem h1Inner_sub_right : h1Inner L N u (v - w) = h1Inner L N u v - h1Inner L N u w := by
  simp only [h1Inner_def, l2Inner_sub_right, gradL2Inner_sub_right]; ring
theorem h1Inner_smul_left : h1Inner L N (c • u) v = c * h1Inner L N u v := by
  simp only [h1Inner_def, l2Inner_smul_left, gradL2Inner_smul_left]; ring
theorem h1Inner_smul_right : h1Inner L N u (c • v) = c * h1Inner L N u v := by
  simp only [h1Inner_def, l2Inner_smul_right, gradL2Inner_smul_right]; ring
theorem h1Inner_neg_left : h1Inner L N (-u) v = -h1Inner L N u v := by
  simp only [h1Inner_def, l2Inner_neg_left, gradL2Inner_neg_left]; ring
theorem h1Inner_neg_right : h1Inner L N u (-v) = -h1Inner L N u v := by
  simp only [h1Inner_def, l2Inner_neg_right, gradL2Inner_neg_right]; ring
@[simp] theorem h1Inner_zero_left : h1Inner L N 0 v = 0 := by simp [h1Inner_def]
@[simp] theorem h1Inner_zero_right : h1Inner L N u 0 = 0 := by simp [h1Inner_def]
theorem h1Inner_self_nonneg : 0 ≤ h1Inner L N u u :=
  add_nonneg (l2Inner_self_nonneg L N u) (gradL2Inner_self_nonneg L N u)

theorem h1Norm_def : h1Norm L N u = Real.sqrt (h1Inner L N u u) := rfl
theorem h1Norm_nonneg : 0 ≤ h1Norm L N u := Real.sqrt_nonneg _
theorem h1Norm_sq : h1Norm L N u ^ 2 = h1Inner L N u u := Real.sq_sqrt (h1Inner_self_nonneg L N u)
@[simp] theorem h1Norm_zero : h1Norm L N 0 = 0 := by simp [h1Norm_def]
theorem h1Norm_neg : h1Norm L N (-u) = h1Norm L N u := by
  rw [h1Norm_def, h1Inner_neg_left, h1Inner_neg_right, neg_neg, h1Norm_def]
theorem h1Norm_smul : h1Norm L N (c • u) = |c| * h1Norm L N u := by
  rw [h1Norm_def, h1Inner_smul_left, h1Inner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, h1Norm_def]
theorem l2Norm_le_h1Norm : l2Norm L N u ≤ h1Norm L N u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (gradL2Inner_self_nonneg L N u))
theorem gradL2Norm_le_h1Norm : gradL2Norm L N u ≤ h1Norm L N u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (l2Inner_self_nonneg L N u))

theorem gradH1Norm_def : gradH1Norm L N u = Real.sqrt (gradL2Inner L N u u +
    gradL2Inner L N (diffBwdX L N u) (diffBwdX L N u) +
    gradL2Inner L N (diffBwdY L N u) (diffBwdY L N u)) := rfl
theorem gradH1Norm_nonneg : 0 ≤ gradH1Norm L N u := Real.sqrt_nonneg _
theorem gradH1Norm_sq : gradH1Norm L N u ^ 2 = gradL2Inner L N u u +
    gradL2Inner L N (diffBwdX L N u) (diffBwdX L N u) +
    gradL2Inner L N (diffBwdY L N u) (diffBwdY L N u) :=
  Real.sq_sqrt (add_nonneg (add_nonneg (gradL2Inner_self_nonneg L N u)
    (gradL2Inner_self_nonneg L N _)) (gradL2Inner_self_nonneg L N _))
@[simp] theorem gradH1Norm_zero : gradH1Norm L N 0 = 0 := by simp [gradH1Norm_def]

theorem abs_l2Inner_le : |l2Inner L N u v| ≤ l2Norm L N u * l2Norm L N v :=
  bil_cs (l2Inner_comm L N) (l2Inner_add_left L N) (l2Inner_smul_left L N)
    (l2Inner_self_nonneg L N) u v
theorem abs_gradL2Inner_le : |gradL2Inner L N u v| ≤ gradL2Norm L N u * gradL2Norm L N v :=
  bil_cs (gradL2Inner_comm L N) (gradL2Inner_add_left L N) (gradL2Inner_smul_left L N)
    (gradL2Inner_self_nonneg L N) u v
theorem abs_h1Inner_le : |h1Inner L N u v| ≤ h1Norm L N u * h1Norm L N v :=
  bil_cs (h1Inner_comm L N) (h1Inner_add_left L N) (h1Inner_smul_left L N)
    (h1Inner_self_nonneg L N) u v
theorem l2Norm_add_le : l2Norm L N (u + v) ≤ l2Norm L N u + l2Norm L N v :=
  bil_tri (l2Inner_comm L N) (l2Inner_add_left L N) (l2Inner_self_nonneg L N)
    (abs_l2Inner_le L N) u v
theorem l2Norm_sub_le : l2Norm L N (u - v) ≤ l2Norm L N u + l2Norm L N v := by
  rw [sub_eq_add_neg, ← l2Norm_neg L N v]; exact l2Norm_add_le L N u (-v)
theorem gradL2Norm_add_le : gradL2Norm L N (u + v) ≤ gradL2Norm L N u + gradL2Norm L N v :=
  bil_tri (gradL2Inner_comm L N) (gradL2Inner_add_left L N) (gradL2Inner_self_nonneg L N)
    (abs_gradL2Inner_le L N) u v
theorem gradL2Norm_sub_le : gradL2Norm L N (u - v) ≤ gradL2Norm L N u + gradL2Norm L N v := by
  rw [sub_eq_add_neg, ← gradL2Norm_neg L N v]; exact gradL2Norm_add_le L N u (-v)
theorem h1Norm_add_le : h1Norm L N (u + v) ≤ h1Norm L N u + h1Norm L N v :=
  bil_tri (h1Inner_comm L N) (h1Inner_add_left L N) (h1Inner_self_nonneg L N)
    (abs_h1Inner_le L N) u v
theorem h1Norm_sub_le : h1Norm L N (u - v) ≤ h1Norm L N u + h1Norm L N v := by
  rw [sub_eq_add_neg, ← h1Norm_neg L N v]; exact h1Norm_add_le L N u (-v)

theorem l2Inner_sub_self_eq :
    2 * l2Inner L N (u - v) u = l2Norm L N u ^ 2 - l2Norm L N v ^ 2 + l2Norm L N (u - v) ^ 2 := by
  rw [l2Norm_sq, l2Norm_sq, l2Norm_sq, l2Inner_sub_left, l2Inner_sub_left, l2Inner_sub_right,
    l2Inner_sub_right, l2Inner_comm L N v u]; ring
theorem l2Inner_sub_add_eq : l2Inner L N (u - v) (u + v) = l2Norm L N u ^ 2 - l2Norm L N v ^ 2 := by
  rw [l2Norm_sq, l2Norm_sq, l2Inner_sub_left, l2Inner_add_right, l2Inner_add_right,
    l2Inner_comm L N v u]; ring
theorem h1Inner_sub_self_eq :
    2 * h1Inner L N (u - v) u = h1Norm L N u ^ 2 - h1Norm L N v ^ 2 + h1Norm L N (u - v) ^ 2 := by
  rw [h1Norm_sq, h1Norm_sq, h1Norm_sq, h1Inner_sub_left, h1Inner_sub_left, h1Inner_sub_right,
    h1Inner_sub_right, h1Inner_comm L N v u]; ring
theorem h1Inner_sub_add_eq : h1Inner L N (u - v) (u + v) = h1Norm L N u ^ 2 - h1Norm L N v ^ 2 := by
  rw [h1Norm_sq, h1Norm_sq, h1Inner_sub_left, h1Inner_add_right, h1Inner_add_right,
    h1Inner_comm L N v u]; ring

private lemma l2Norm_avg_equiv_le (e : Equiv.Perm (ZMod N × ZMod N)) :
    l2Norm L N (fun p ↦ (u p + u (e p)) / 2) ≤ l2Norm L N u := by
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  calc ∑ p : ZMod N × ZMod N, ((u p + u (e p)) / 2) * ((u p + u (e p)) / 2)
      ≤ ∑ p : ZMod N × ZMod N, (u p * u p + u (e p) * u (e p)) / 2 :=
        Finset.sum_le_sum fun p _ ↦ by nlinarith [sq_nonneg (u p - u (e p))]
    _ = ∑ p : ZMod N × ZMod N, u p * u p := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp e (fun p ↦ u p * u p)]; ring
theorem l2Norm_avgX_le : l2Norm L N (avgX u) ≤ l2Norm L N u :=
  l2Norm_avg_equiv_le L N u (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight 1))
theorem l2Norm_avgY_le : l2Norm L N (avgY u) ≤ l2Norm L N u :=
  l2Norm_avg_equiv_le L N u (Equiv.prodCongr (Equiv.subRight 1) (Equiv.refl _))
private lemma lInfNorm_avg_le (f : ZMod N × ZMod N → ZMod N × ZMod N) :
    lInfNorm N (fun p ↦ (u p + u (f p)) / 2) ≤ lInfNorm N u := by
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (u p) (u (f p)), abs_apply_le_lInfNorm N u p,
    abs_apply_le_lInfNorm N u (f p)]
theorem lInfNorm_avgX_le : lInfNorm N (avgX u) ≤ lInfNorm N u := lInfNorm_avg_le N u _
theorem lInfNorm_avgY_le : lInfNorm N (avgY u) ≤ lInfNorm N u := lInfNorm_avg_le N u _

private lemma l2Norm_eq_of_perm (e : Equiv.Perm (ZMod N × ZMod N)) (h : ∀ p, u p = v (e p)) :
    l2Norm L N u = l2Norm L N v := by
  rw [l2Norm_def, l2Norm_def, l2Inner_def, l2Inner_def]; congr 2
  simp only [dotProduct, h]; exact Equiv.sum_comp e (fun p ↦ v p * v p)
theorem l2Norm_diffFwdX_eq_diffBwdX : l2Norm L N (diffFwdX L N u) = l2Norm L N (diffBwdX L N u) :=
  l2Norm_eq_of_perm L N _ _ (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)) fun ⟨j, i⟩ ↦ by
    simp [diffFwdX_apply, diffBwdX_apply]
theorem l2Norm_diffFwdY_eq_diffBwdY : l2Norm L N (diffFwdY L N u) = l2Norm L N (diffBwdY L N u) :=
  l2Norm_eq_of_perm L N _ _ (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)) fun ⟨j, i⟩ ↦ by
    simp [diffFwdY_apply, diffBwdY_apply]

end Norms

section NormsPos

variable {L : ℝ} {N : ℕ} [NeZero N]

/-- For `L > 0` and `[NeZero N]`, `u` has mean zero iff $\langle u, 1 \rangle = 0$. -/
theorem isMeanZero_iff_l2Inner_constOne (hL : 0 < L) (u : GridFun N) :
    IsMeanZero u ↔ l2Inner L N u (constOne N) = 0 := by
  rw [l2Inner_def, dotProduct]
  simp only [constOne_apply, mul_one, mul_eq_zero, sq_eq_zero_iff, meshSize_ne_zero hL, false_or,
    isMeanZero_iff]

/-- Positive definiteness of `l2Norm` for `L > 0`. -/
theorem l2Norm_eq_zero_iff (hL : 0 < L) (u : GridFun N) : l2Norm L N u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ l2Norm_zero L N⟩
  have h0 : l2Inner L N u u = 0 := by rw [← l2Norm_sq, h]; ring
  rw [l2Inner_def, mul_eq_zero] at h0
  have hdot := h0.resolve_left (pow_ne_zero 2 (meshSize_ne_zero hL))
  ext p; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    mul_self_nonneg (u q)).mp hdot p (Finset.mem_univ p))

/-- Positive definiteness of `h1Norm` for `L > 0`. -/
theorem h1Norm_eq_zero_iff (hL : 0 < L) (u : GridFun N) : h1Norm L N u = 0 ↔ u = 0 :=
  ⟨fun h ↦ (l2Norm_eq_zero_iff hL u).mp
    (le_antisymm (h ▸ l2Norm_le_h1Norm L N u) (l2Norm_nonneg L N u)),
    fun h ↦ h ▸ h1Norm_zero L N⟩

/-- Comparison bound $\|u\| \le L \|u\|_\infty$ for `0 ≤ L`. -/
theorem l2Norm_le_mul_lInfNorm (hL : 0 ≤ L) (u : GridFun N) : l2Norm L N u ≤ L * lInfNorm N u := by
  have hsq : l2Norm L N u ^ 2 ≤ (L * lInfNorm N u) ^ 2 := by
    rw [l2Norm_sq, l2Inner_def, dotProduct]
    have hsum : ∑ p : ZMod N × ZMod N, u p * u p ≤ ∑ _p : ZMod N × ZMod N, (lInfNorm N u) ^ 2 :=
      Finset.sum_le_sum fun p _ ↦ by
        rw [← sq, ← sq_abs (u p)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_lInfNorm N u p) 2
    calc (meshSize L N) ^ 2 * ∑ p : ZMod N × ZMod N, u p * u p
        ≤ (meshSize L N) ^ 2 * ∑ _p : ZMod N × ZMod N, (lInfNorm N u) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (L * lInfNorm N u) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
            Nat.cast_mul]
          calc (meshSize L N) ^ 2 * ((N : ℝ) * (N : ℝ) * lInfNorm N u ^ 2)
              = ((N : ℝ) * meshSize L N * lInfNorm N u) ^ 2 := by ring
            _ = (L * lInfNorm N u) ^ 2 := by rw [natCast_mul_meshSize]
  nlinarith [l2Norm_nonneg L N u, mul_nonneg hL (lInfNorm_nonneg N u)]

end NormsPos

/-! ### 4. Summation by Parts and Conservation Laws -/

section SummationByParts

variable (L : ℝ) (N : ℕ) [NeZero N]

private lemma l2Inner_mulVec_neg_transpose {A B : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ}
    (hBA : B = -Aᵀ) (u v : GridFun N) :
    l2Inner L N ((meshSize L N)⁻¹ • (A *ᵥ u)) v = -l2Inner L N u ((meshSize L N)⁻¹ • (B *ᵥ v)) := by
  have hdot : dotProduct (A *ᵥ u) v = -dotProduct u (B *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
      show Aᵀ = -B by rw [hBA, neg_neg], Matrix.neg_mulVec, dotProduct_neg]
  rw [l2Inner_def, l2Inner_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot]
  ring

theorem l2Inner_diffFwdX_eq_neg_diffBwdX (u v : GridFun N) :
    l2Inner L N (diffFwdX L N u) v = -l2Inner L N u (diffBwdX L N v) :=
  l2Inner_mulVec_neg_transpose L N (Matrix.periodicBackwardDiffX_eq_neg_transpose N) u v
theorem l2Inner_diffFwdY_eq_neg_diffBwdY (u v : GridFun N) :
    l2Inner L N (diffFwdY L N u) v = -l2Inner L N u (diffBwdY L N v) :=
  l2Inner_mulVec_neg_transpose L N (Matrix.periodicBackwardDiffY_eq_neg_transpose N) u v

/-- Discrete summation by parts for the Laplacian:
$\langle \nabla_h^- u, \nabla_h^- v \rangle = -\langle \Delta_h u, v \rangle$. -/
theorem summation_by_parts_laplacian (u v : GridFun N) :
    gradL2Inner L N u v = -l2Inner L N (laplacianH L N u) v := by
  rw [laplacianH_eq_diffFwdX_diffBwdX_add, l2Inner_add_left, l2Inner_diffFwdX_eq_neg_diffBwdX,
    l2Inner_diffFwdY_eq_neg_diffBwdY, gradL2Inner_def]; ring

/-- Variable-coefficient summation by parts:
$\langle (\mathcal{A} w) \nabla_h^- u, \nabla_h^- v \rangle =
-\langle \nabla_h^+ \cdot ((\mathcal{A} w) \nabla_h^- u), v \rangle$. -/
theorem summation_by_parts_divAvgGrad (w u v : GridFun N) :
    l2Inner L N (fun p ↦ avgX w p * diffBwdX L N u p) (diffBwdX L N v) +
      l2Inner L N (fun p ↦ avgY w p * diffBwdY L N u p) (diffBwdY L N v) =
      -l2Inner L N (divAvgGrad L N w u) v := by
  rw [divAvgGrad_def, l2Inner_add_left, l2Inner_diffFwdX_eq_neg_diffBwdX,
    l2Inner_diffFwdY_eq_neg_diffBwdY]; ring

/-- Operator identity $\langle u, v \rangle_{H^1} = \langle (I - \Delta_h) u, v \rangle$. -/
theorem h1Inner_eq_l2Inner_sub_laplacianH (u v : GridFun N) :
    h1Inner L N u v = l2Inner L N (u - laplacianH L N u) v := by
  rw [h1Inner_def, summation_by_parts_laplacian, l2Inner_sub_left]; ring

@[simp] theorem l2Inner_laplacianH_constOne (u : GridFun N) :
    l2Inner L N (laplacianH L N u) (constOne N) = 0 := by
  have h := summation_by_parts_laplacian L N u (constOne N)
  rw [gradL2Inner_def, show diffBwdX L N (constOne N) = 0 from diffBwdX_const L N 1,
    show diffBwdY L N (constOne N) = 0 from diffBwdY_const L N 1] at h; simp at h; linarith

@[simp] theorem l2Inner_divAvgGrad_constOne (w u : GridFun N) :
    l2Inner L N (divAvgGrad L N w u) (constOne N) = 0 := by
  have h := summation_by_parts_divAvgGrad L N w u (constOne N)
  rw [show diffBwdX L N (constOne N) = 0 from diffBwdX_const L N 1,
    show diffBwdY L N (constOne N) = 0 from diffBwdY_const L N 1] at h; simp at h; linarith

/-- Conservation law: $\Delta_h u$ has zero discrete mean. -/
theorem isMeanZero_laplacianH (u : GridFun N) : IsMeanZero (laplacianH L N u) := by
  rw [isMeanZero_iff, laplacianH_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Matrix.sum_periodicLaplacian2D_mulVec,
    mul_zero]

private lemma sum_shift_sub (e : Equiv.Perm (ZMod N × ZMod N)) (v : GridFun N) :
    ∑ p : ZMod N × ZMod N, (meshSize L N)⁻¹ * (v (e p) - v p) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Equiv.sum_comp e v, sub_self, mul_zero]

/-- Conservation law: $\nabla_h^+ \cdot ((\mathcal{A} w) \nabla_h^- u)$ has zero discrete mean. -/
theorem isMeanZero_divAvgGrad (w u : GridFun N) : IsMeanZero (divAvgGrad L N w u) := by
  have hx : ∑ p : ZMod N × ZMod N, diffFwdX L N (fun q ↦ avgX w q * diffBwdX L N u q) p = 0 := by
    convert sum_shift_sub L N (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))
      (fun q ↦ avgX w q * diffBwdX L N u q) using 1
    exact Finset.sum_congr rfl fun ⟨j, i⟩ _ ↦ by simp [diffFwdX_apply]
  have hy : ∑ p : ZMod N × ZMod N, diffFwdY L N (fun q ↦ avgY w q * diffBwdY L N u q) p = 0 := by
    convert sum_shift_sub L N (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _))
      (fun q ↦ avgY w q * diffBwdY L N u q) using 1
    exact Finset.sum_congr rfl fun ⟨j, i⟩ _ ↦ by simp [diffFwdY_apply]
  rw [isMeanZero_iff, divAvgGrad_def]; simp [Pi.add_apply, Finset.sum_add_distrib, hx, hy]

end SummationByParts

/-! ### 5. Discrete Poincaré, 2D Inverse Inequalities, and Exact Periodic $H^2$ Identity -/

section InequalitiesAndH2

private lemma sq_sub_le_card_mul_sum_bwd_sq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (a b : ZMod N) :
    (f a - f b) ^ 2 ≤ (N : ℝ) * ∑ k : ZMod N, (f k - f (k - 1)) ^ 2 := by
  let d : ℕ := (a - b).val; have hd : d < N := ZMod.val_lt (a - b)
  let g : ℕ → ℝ := fun m ↦ f (b + (m : ZMod N))
  have htele : f a - f b = ∑ m ∈ Finset.range d, (g (m + 1) - g m) := by
    rw [Finset.sum_range_sub g d]
    simp only [g, d, Nat.cast_zero, add_zero, ZMod.natCast_zmod_val, add_sub_cancel]
  have hcs : (f a - f b) ^ 2 ≤ (d : ℝ) * ∑ m ∈ Finset.range d, (g (m + 1) - g m) ^ 2 := by
    rw [htele]; simpa only [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq (s := Finset.range d) (f := fun m ↦ g (m + 1) - g m)
  let ι : ℕ → ZMod N := fun m ↦ b + ((m + 1 : ℕ) : ZMod N)
  have hinj : Set.InjOn ι (Finset.range d : Set ℕ) := fun m₁ hm₁ m₂ hm₂ h ↦ by
    have hcast : (m₁ : ZMod N) = (m₂ : ZMod N) := by
      have := add_left_cancel h; push_cast at this; exact add_right_cancel this
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hm₁).trans hd),
      ZMod.val_natCast_of_lt ((Finset.mem_range.mp hm₂).trans hd)] at hv
  have hsub : ∑ m ∈ Finset.range d, (g (m + 1) - g m) ^ 2 ≤
      ∑ k : ZMod N, (f k - f (k - 1)) ^ 2 := by
    calc ∑ m ∈ Finset.range d, (g (m + 1) - g m) ^ 2
        = ∑ m ∈ Finset.range d, (f (ι m) - f (ι m - 1)) ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by
            simp only [g, ι, Nat.cast_add, Nat.cast_one]; rw [add_sub_assoc, add_sub_cancel_right]
      _ = ∑ k ∈ (Finset.range d).image ι, (f k - f (k - 1)) ^ 2 :=
          (Finset.sum_image (f := fun k ↦ (f k - f (k - 1)) ^ 2) hinj).symm
      _ ≤ ∑ k : ZMod N, (f k - f (k - 1)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact hcs.trans <| (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg d)).trans <|
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Discrete Poincaré inequality: for `IsMeanZero u` and `L > 0`, $\|u\| \le L \|\nabla_h^- u\|$. -/
theorem l2Norm_le_mul_gradL2Norm {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) {u : GridFun N}
    (hu : IsMeanZero u) : l2Norm L N u ≤ L * gradL2Norm L N u := by
  have hvar : ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N, (u p - u q) ^ 2 =
      2 * (N : ℝ) ^ 2 * ∑ p : ZMod N × ZMod N, u p ^ 2 := by
    calc ∑ p, ∑ q, (u p - u q) ^ 2 = ∑ p, ∑ q, (u p ^ 2 - 2 * (u p * u q) + u q ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ p, ∑ _q : ZMod N × ZMod N, u p ^ 2) - 2 * ((∑ p, u p) * (∑ q, u q)) +
            (∑ _p : ZMod N × ZMod N, ∑ q, u q ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = 2 * (N : ℝ) ^ 2 * ∑ p, u p ^ 2 := by
          rw [(isMeanZero_iff u).mp hu]; simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]; ring
  have hpt : ∀ p q : ZMod N × ZMod N, (u p - u q) ^ 2 ≤
      2 * (N : ℝ) * (∑ x : ZMod N, (u (p.1, x) - u (p.1, x - 1)) ^ 2) +
      2 * (N : ℝ) * (∑ y : ZMod N, (u (y, q.2) - u (y - 1, q.2)) ^ 2) := fun ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ ↦ by
    have hx := sq_sub_le_card_mul_sum_bwd_sq (fun x ↦ u (y₁, x)) x₁ x₂
    have hy := sq_sub_le_card_mul_sum_bwd_sq (fun y ↦ u (y, x₂)) y₁ y₂
    nlinarith [sq_nonneg ((u (y₁, x₁) - u (y₁, x₂)) - (u (y₁, x₂) - u (y₂, x₂)))]
  have hbound : ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N, (u p - u q) ^ 2 ≤
      2 * (N : ℝ) ^ 4 * ((∑ p : ZMod N × ZMod N, (u p - u (p.1, p.2 - 1)) ^ 2) +
        ∑ p : ZMod N × ZMod N, (u p - u (p.1 - 1, p.2)) ^ 2) := by
    calc ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N, (u p - u q) ^ 2
        ≤ ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N,
            (2 * (N : ℝ) * (∑ x : ZMod N, (u (p.1, x) - u (p.1, x - 1)) ^ 2) +
             2 * (N : ℝ) * (∑ y : ZMod N, (u (y, q.2) - u (y - 1, q.2)) ^ 2)) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpt p q
      _ = 2 * (N : ℝ) ^ 4 * ((∑ y, ∑ x, (u (y, x) - u (y, x - 1)) ^ 2) +
            ∑ x, ∑ y, (u (y, x) - u (y - 1, x)) ^ 2) := by
          simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const,
            Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul,
            ← Finset.mul_sum]; ring
      _ = _ := by
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_comm (f := fun y x ↦ (u (y, x) - u (y - 1, x)) ^ 2)]
  have hsum : ∑ p : ZMod N × ZMod N, u p ^ 2 ≤ (N : ℝ) ^ 2 *
      ((∑ p, (u p - u (p.1, p.2 - 1)) ^ 2) + ∑ p, (u p - u (p.1 - 1, p.2)) ^ 2) := by
    have hN2 : (0 : ℝ) < 2 * (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N); positivity
    exact le_of_mul_le_mul_left (by linarith :
      2 * (N : ℝ) ^ 2 * (∑ p : ZMod N × ZMod N, u p ^ 2) ≤
      2 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 *
        ((∑ p, (u p - u (p.1, p.2 - 1)) ^ 2) + ∑ p, (u p - u (p.1 - 1, p.2)) ^ 2))) hN2
  have hsq : l2Norm L N u ^ 2 ≤ (L * gradL2Norm L N u) ^ 2 := by
    rw [l2Norm_sq, mul_pow, gradL2Norm_sq, gradL2Inner_def, l2Inner_def, l2Inner_def, l2Inner_def]
    simp only [dotProduct, ← sq, diffBwdX_apply, diffBwdY_apply, mul_pow, ← Finset.mul_sum]
    have hLsq : L ^ 2 = (N : ℝ) ^ 2 * (meshSize L N) ^ 2 := by rw [← mul_pow, natCast_mul_meshSize]
    have heq : (meshSize L N) ^ 2 * ((N : ℝ) ^ 2 *
        ((∑ p, (u p - u (p.1, p.2 - 1)) ^ 2) + ∑ p, (u p - u (p.1 - 1, p.2)) ^ 2)) =
        L ^ 2 * ((meshSize L N) ^ 2 * (((meshSize L N)⁻¹) ^ 2 *
          ∑ p, (u p - u (p.1, p.2 - 1)) ^ 2) + (meshSize L N) ^ 2 * (((meshSize L N)⁻¹) ^ 2 *
          ∑ p, (u p - u (p.1 - 1, p.2)) ^ 2)) := by rw [hLsq]; field_simp [meshSize_ne_zero hL]
    exact heq ▸ mul_le_mul_of_nonneg_left hsum (sq_nonneg (meshSize L N))
  nlinarith [l2Norm_nonneg L N u, mul_nonneg hL.le (gradL2Norm_nonneg L N u)]

/-- 2D discrete inverse inequality: $\|u\|_\infty \le h^{-1} \|u\|$. -/
theorem lInfNorm_le_inv_mul_l2Norm {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) (u : GridFun N) :
    lInfNorm N u ≤ (meshSize L N)⁻¹ * l2Norm L N u := by
  have hh := meshSize_pos (N := N) hL; refine Finset.sup'_le _ _ fun p _ ↦ ?_
  rw [le_inv_mul_iff₀ hh]
  have hsq : (meshSize L N * |u p|) ^ 2 ≤ l2Norm L N u ^ 2 := by
    rw [mul_pow, sq_abs, l2Norm_sq, l2Inner_def, dotProduct]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [sq] using Finset.single_le_sum (f := fun q ↦ u q * u q)
      (fun q _ ↦ mul_self_nonneg (u q)) (Finset.mem_univ p)
  nlinarith [mul_nonneg hh.le (abs_nonneg (u p)), l2Norm_nonneg L N u]

/-- 2D discrete inverse inequality for the gradient:
$\|\nabla_h^- u\|_\infty \le h^{-1} \|\nabla_h^- u\|$. -/
theorem gradLInfNorm_le_inv_mul_gradL2Norm {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L)
    (u : GridFun N) : gradLInfNorm L N u ≤ (meshSize L N)⁻¹ * gradL2Norm L N u := by
  have hh := meshSize_pos (N := N) hL; refine Finset.sup'_le _ _ fun p _ ↦ ?_
  rw [le_inv_mul_iff₀ hh]
  have hsq : (meshSize L N * gMag L N u p) ^ 2 ≤ gradL2Norm L N u ^ 2 := by
    rw [mul_pow, gMag, Real.sq_sqrt (by positivity), gradL2Norm_sq, gradL2Inner_def,
      l2Inner_def, l2Inner_def, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    · simpa only [dotProduct, sq] using Finset.single_le_sum
        (f := fun q ↦ diffBwdX L N u q * diffBwdX L N u q)
        (fun q _ ↦ mul_self_nonneg _) (Finset.mem_univ p)
    · simpa only [dotProduct, sq] using Finset.single_le_sum
        (f := fun q ↦ diffBwdY L N u q * diffBwdY L N u q)
        (fun q _ ↦ mul_self_nonneg _) (Finset.mem_univ p)
  dsimp only [gMag] at hsq
  nlinarith [mul_nonneg hh.le (Real.sqrt_nonneg ((diffBwdX L N u p) ^ 2 + (diffBwdY L N u p) ^ 2)),
    gradL2Norm_nonneg L N u]

/-- Exact periodic discrete $H^2$ identity:
$\|\Delta_h u\|^2 = \|D_x^- D_x^- u\|^2 + 2 \|D_y^- D_x^- u\|^2 + \|D_y^- D_y^- u\|^2$. -/
theorem l2Norm_laplacianH_sq (L : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) :
    l2Norm L N (laplacianH L N u) ^ 2 = l2Norm L N (diffBwdX L N (diffBwdX L N u)) ^ 2 +
      2 * l2Norm L N (diffBwdY L N (diffBwdX L N u)) ^ 2 +
      l2Norm L N (diffBwdY L N (diffBwdY L N u)) ^ 2 := by
  have hcross : l2Inner L N (diffFwdX L N (diffBwdX L N u)) (diffFwdY L N (diffBwdY L N u)) =
      l2Norm L N (diffBwdY L N (diffBwdX L N u)) ^ 2 := by
    rw [l2Inner_diffFwdX_eq_neg_diffBwdX, diffBwdX_diffFwdY_comm, l2Inner_comm,
      l2Inner_diffFwdY_eq_neg_diffBwdY, neg_neg, diffBwdX_diffBwdY_comm, l2Inner_comm, l2Norm_sq]
  rw [laplacianH_eq_diffFwdX_diffBwdX_add, l2Norm_sq, l2Inner_add_left, l2Inner_add_right,
    l2Inner_add_right, l2Inner_comm L N (diffFwdY L N (diffBwdY L N u)), hcross, ← l2Norm_sq,
    ← l2Norm_sq, l2Norm_diffFwdX_eq_diffBwdX, l2Norm_diffFwdY_eq_diffBwdY]; ring

/-- Exact periodic identity $\|\nabla_h^- u\|_{H^1}^2 = \|\nabla_h^- u\|^2 + \|\Delta_h u\|^2$. -/
theorem gradH1Norm_sq_eq (L : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) :
    gradH1Norm L N u ^ 2 = gradL2Norm L N u ^ 2 + l2Norm L N (laplacianH L N u) ^ 2 := by
  rw [gradH1Norm_sq, gradL2Norm_sq, l2Norm_laplacianH_sq]
  simp only [gradL2Inner_def, diffBwdX_diffBwdY_comm, l2Norm_sq]; ring

/-- Pure $x$-second difference bound $\|D_x^+ D_x^- u\| \le \|\Delta_h u\|$. -/
theorem l2Norm_diffFwdX_diffBwdX_le_laplacianH (L : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) :
    l2Norm L N (diffFwdX L N (diffBwdX L N u)) ≤ l2Norm L N (laplacianH L N u) := by
  have h : l2Norm L N (diffFwdX L N (diffBwdX L N u)) ^ 2 ≤ l2Norm L N (laplacianH L N u) ^ 2 := by
    rw [l2Norm_diffFwdX_eq_diffBwdX, l2Norm_laplacianH_sq]
    linarith [sq_nonneg (l2Norm L N (diffBwdY L N (diffBwdX L N u))),
      sq_nonneg (l2Norm L N (diffBwdY L N (diffBwdY L N u)))]
  nlinarith [l2Norm_nonneg L N (diffFwdX L N (diffBwdX L N u)),
    l2Norm_nonneg L N (laplacianH L N u)]

/-- Pure $y$-second difference bound $\|D_y^+ D_y^- u\| \le \|\Delta_h u\|$. -/
theorem l2Norm_diffFwdY_diffBwdY_le_laplacianH (L : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) :
    l2Norm L N (diffFwdY L N (diffBwdY L N u)) ≤ l2Norm L N (laplacianH L N u) := by
  have h : l2Norm L N (diffFwdY L N (diffBwdY L N u)) ^ 2 ≤ l2Norm L N (laplacianH L N u) ^ 2 := by
    rw [l2Norm_diffFwdY_eq_diffBwdY, l2Norm_laplacianH_sq]
    linarith [sq_nonneg (l2Norm L N (diffBwdX L N (diffBwdX L N u))),
      sq_nonneg (l2Norm L N (diffBwdY L N (diffBwdX L N u)))]
  nlinarith [l2Norm_nonneg L N (diffFwdY L N (diffBwdY L N u)),
    l2Norm_nonneg L N (laplacianH L N u)]

end InequalitiesAndH2

/-! ### 6. Unique Solvability of Linear Elliptic Systems and Regularity -/

section EllipticSolvers

private lemma shiftedMatrix_mulVec (L : ℝ) (N : ℕ) [NeZero N] (c : ℝ) (u : GridFun N) :
    (1 + (c * ((meshSize L N) ^ 2)⁻¹) • Matrix.periodicLaplacian2D N) *ᵥ u =
      u - c • laplacianH L N u := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, laplacianH_def, smul_smul,
    mul_neg, neg_smul, sub_neg_eq_add]

private lemma shiftedMatrix_isUnit_det (L : ℝ) (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 + (c * ((meshSize L N) ^ 2)⁻¹) • Matrix.periodicLaplacian2D N).det :=
  isUnit_iff_ne_zero.mpr (Matrix.posDef_one_add_smul_periodicLaplacian2D N
    (mul_nonneg hc (inv_nonneg.mpr (sq_nonneg _)))).det_pos.ne'

/-- Canonical solver $(I - c \Delta_h)^{-1} f$ for the shifted periodic discrete Laplacian. -/
noncomputable def solveShiftedLaplacian (L : ℝ) (N : ℕ) [NeZero N] (c : ℝ)
    (f : GridFun N) : GridFun N :=
  (1 + (c * ((meshSize L N) ^ 2)⁻¹) • Matrix.periodicLaplacian2D N)⁻¹ *ᵥ f
theorem solveShiftedLaplacian_def (L : ℝ) (N : ℕ) [NeZero N] (c : ℝ) (f : GridFun N) :
    solveShiftedLaplacian L N c f =
      (1 + (c * ((meshSize L N) ^ 2)⁻¹) • Matrix.periodicLaplacian2D N)⁻¹ *ᵥ f := rfl

/-- Specification of `solveShiftedLaplacian`: for `c ≥ 0`, $(I - c \Delta_h) u = f$. -/
theorem solveShiftedLaplacian_spec (L : ℝ) (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c)
    (f : GridFun N) :
    solveShiftedLaplacian L N c f - c • laplacianH L N (solveShiftedLaplacian L N c f) = f := by
  rw [solveShiftedLaplacian_def, ← shiftedMatrix_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (shiftedMatrix_isUnit_det L N hc), Matrix.one_mulVec]

/-- Unique solvability of $(I - c \Delta_h) u = f$ for every `c ≥ 0`. -/
theorem existsUnique_id_sub_smul_laplacianH (L : ℝ) (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c)
    (f : GridFun N) : ∃! u : GridFun N, u - c • laplacianH L N u = f := by
  refine ⟨solveShiftedLaplacian L N c f, solveShiftedLaplacian_spec L N hc f, fun u h ↦ ?_⟩
  dsimp only at h
  rw [← shiftedMatrix_mulVec] at h
  rw [solveShiftedLaplacian_def, ← h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (shiftedMatrix_isUnit_det L N hc), Matrix.one_mulVec]

/-- Uniqueness of `solveShiftedLaplacian`. -/
theorem solveShiftedLaplacian_unique (L : ℝ) (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 ≤ c)
    {u f : GridFun N} (hu : u - c • laplacianH L N u = f) :
    u = solveShiftedLaplacian L N c f :=
  (existsUnique_id_sub_smul_laplacianH L N hc f).unique hu (solveShiftedLaplacian_spec L N hc f)

/-- Unique solvability of the discrete Poisson equation $-\Delta_h \varphi = f$ on $X_0$. -/
theorem existsUnique_neg_laplacianH {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) {f : GridFun N}
    (hf : IsMeanZero f) : ∃! φ : GridFun N, IsMeanZero φ ∧ -laplacianH L N φ = f := by
  let V : Submodule ℝ (GridFun N) :=
    { carrier := { u | IsMeanZero u }, add_mem' := fun hu hv ↦ isMeanZero_add hu hv
      zero_mem' := isMeanZero_zero N, smul_mem' := fun c _ hu ↦ isMeanZero_smul c hu }
  let T : V →ₗ[ℝ] V :=
    { toFun := fun u ↦ ⟨-laplacianH L N u.1, isMeanZero_neg (isMeanZero_laplacianH L N u.1)⟩
      map_add' := fun u v ↦ Subtype.ext (by
        change -laplacianH L N (u.1 + v.1) = -laplacianH L N u.1 + -laplacianH L N v.1
        rw [laplacianH_add, neg_add])
      map_smul' := fun c u ↦ Subtype.ext (by
        change -laplacianH L N (c • u.1) = c • (-laplacianH L N u.1)
        rw [laplacianH_smul, smul_neg]) }
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; rintro ⟨u, hu⟩ hTu
    have h0 : -laplacianH L N u = 0 := congrArg Subtype.val hTu
    rw [laplacianH_def, ← neg_smul, neg_neg, smul_eq_zero] at h0
    have hc := (Matrix.periodicLaplacian2D_mulVec_eq_zero_iff N u).mp
      (h0.resolve_left (inv_ne_zero (pow_ne_zero 2 (meshSize_ne_zero hL))))
    have hsum : ∑ p : ZMod N × ZMod N, u p = (N : ℝ) ^ 2 * u (0, 0) := by
      have : ∀ p : ZMod N × ZMod N, u p = u (0, 0) := fun p ↦ hc p (0, 0)
      simp [this, sq]
    have hu0 : u (0, 0) = 0 := ((isMeanZero_iff u).mp hu |> fun h ↦ by rwa [hsum] at h |>
      mul_eq_zero.mp).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    exact Subtype.ext (funext fun p ↦ (hc p (0, 0)).trans hu0)
  rcases (LinearMap.injective_iff_surjective.mp hT) ⟨f, hf⟩ with ⟨⟨φ, hφ⟩, hTφ⟩
  refine ⟨φ, ⟨hφ, congrArg Subtype.val hTφ⟩, fun ψ ⟨hψ, heq⟩ ↦ ?_⟩
  have hTψ : (T ⟨ψ, hψ⟩ : GridFun N) = (T ⟨φ, hφ⟩ : GridFun N) :=
    heq.trans (congrArg Subtype.val hTφ).symm
  exact congrArg Subtype.val (hT (Subtype.ext hTψ))

/-- Canonical mean-zero solution $\varphi \in X_0$ to $-\Delta_h \varphi = f$. -/
noncomputable def solvePoisson (L : ℝ) (N : ℕ) [NeZero N] (f : GridFun N) : GridFun N :=
  @dite _ (0 < L ∧ IsMeanZero f) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_neg_laplacianH h.1 h.2).choose) (fun _ ↦ 0)
theorem solvePoisson_isMeanZero (L : ℝ) (N : ℕ) [NeZero N] (f : GridFun N) :
    IsMeanZero (solvePoisson L N f) := by
  unfold solvePoisson; split_ifs with h
  · exact (existsUnique_neg_laplacianH h.1 h.2).choose_spec.1.1
  · exact isMeanZero_zero N
theorem solvePoisson_spec {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) {f : GridFun N}
    (hf : IsMeanZero f) : -laplacianH L N (solvePoisson L N f) = f := by
  unfold solvePoisson; simp only [hL, hf, and_self, ↓reduceDIte]
  exact (existsUnique_neg_laplacianH hL hf).choose_spec.1.2
theorem solvePoisson_unique {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) {φ f : GridFun N}
    (hφ : IsMeanZero φ) (heq : -laplacianH L N φ = f) : φ = solvePoisson L N f := by
  have hf : IsMeanZero f := heq ▸ isMeanZero_neg (isMeanZero_laplacianH L N φ)
  exact (existsUnique_neg_laplacianH hL hf).unique ⟨hφ, heq⟩
    ⟨solvePoisson_isMeanZero L N f, solvePoisson_spec hL hf⟩

/-- Discrete $H^1$ elliptic regularity: $\|\nabla_h^- \varphi\| \le L \|f\|$. -/
theorem gradL2Norm_le_of_neg_laplacianH {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L)
    {φ f : GridFun N} (hφ : IsMeanZero φ) (heq : -laplacianH L N φ = f) :
    gradL2Norm L N φ ≤ L * l2Norm L N f := by
  have h1 : gradL2Norm L N φ ^ 2 = l2Inner L N f φ := by
    rw [gradL2Norm_sq, summation_by_parts_laplacian, ← l2Inner_neg_left, heq]
  have h2 := (le_abs_self _).trans (abs_l2Inner_le L N f φ)
  have h3 := l2Norm_le_mul_gradL2Norm hL hφ
  have h4 : gradL2Norm L N φ ^ 2 ≤ (L * l2Norm L N f) * gradL2Norm L N φ := by
    nlinarith [l2Norm_nonneg L N f]
  by_cases hg : gradL2Norm L N φ = 0
  · rw [hg]; exact mul_nonneg hL.le (l2Norm_nonneg L N f)
  · have := lt_of_le_of_ne (gradL2Norm_nonneg L N φ) (Ne.symm hg); nlinarith

/-- Discrete $H^2$ elliptic regularity:
$\|\nabla_h^- \varphi\|_{H^1} \le \sqrt{L^2 + 1} \|f\|$. -/
theorem gradH1Norm_le_of_neg_laplacianH {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L)
    {φ f : GridFun N} (hφ : IsMeanZero φ) (heq : -laplacianH L N φ = f) :
    gradH1Norm L N φ ≤ Real.sqrt (L ^ 2 + 1) * l2Norm L N f := by
  have hlap : l2Norm L N (laplacianH L N φ) = l2Norm L N f := by rw [← l2Norm_neg, heq]
  have hgrad := gradL2Norm_le_of_neg_laplacianH hL hφ heq
  have hsq : gradH1Norm L N φ ^ 2 ≤ (Real.sqrt (L ^ 2 + 1) * l2Norm L N f) ^ 2 := by
    rw [gradH1Norm_sq_eq, hlap, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [pow_le_pow_left₀ (gradL2Norm_nonneg L N φ) hgrad 2]
  nlinarith [gradH1Norm_nonneg L N φ,
    mul_nonneg (Real.sqrt_nonneg (L ^ 2 + 1)) (l2Norm_nonneg L N f)]

private lemma sq_sub_le_sum_abs_mul_bwd {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (f : ZMod N → ℝ) (a b : ZMod N) :
    f a ^ 2 - f b ^ 2 ≤
      2 * h * (∑ k : ZMod N, f k ^ 2) +
        (h / 2) * ∑ k : ZMod N, ((f k - f (k - 1)) / h) ^ 2 := by
  let d : ℕ := (a - b).val; have hd : d < N := ZMod.val_lt (a - b)
  let g : ℕ → ℝ := fun m ↦ f (b + (m : ZMod N)) ^ 2
  let ι : ℕ → ZMod N := fun m ↦ b + ((m + 1 : ℕ) : ZMod N)
  have htele : f a ^ 2 - f b ^ 2 = ∑ m ∈ Finset.range d, (g (m + 1) - g m) := by
    rw [Finset.sum_range_sub g d]
    simp only [g, d, Nat.cast_zero, add_zero, ZMod.natCast_zmod_val, add_sub_cancel]
  have hinj : Set.InjOn ι (Finset.range d : Set ℕ) := fun m₁ hm₁ m₂ hm₂ he ↦ by
    have hcast : (m₁ : ZMod N) = (m₂ : ZMod N) := by
      have := add_left_cancel he; push_cast at this; exact add_right_cancel this
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hm₁).trans hd),
      ZMod.val_natCast_of_lt ((Finset.mem_range.mp hm₂).trans hd)] at hv
  have hterm : ∀ k : ZMod N, f k ^ 2 - f (k - 1) ^ 2 ≤
      h * (f k ^ 2 + f (k - 1) ^ 2) + (h / 2) * ((f k - f (k - 1)) / h) ^ 2 := fun k ↦ by
    have hsq : 0 ≤ (h * (f k + f (k - 1)) - (f k - f (k - 1))) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (f k - f (k - 1)) ^ 2 := sq_nonneg _
    have hmul : 2 * h * (f k ^ 2 - f (k - 1) ^ 2) ≤
        h ^ 2 * (f k + f (k - 1)) ^ 2 + (f k - f (k - 1)) ^ 2 := by nlinarith
    have hmul2 : 2 * h * (f k ^ 2 - f (k - 1) ^ 2) ≤
        2 * h ^ 2 * (f k ^ 2 + f (k - 1) ^ 2) + (f k - f (k - 1)) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul2 (show 0 ≤ 2 * h by linarith)
    have hlhs : 2 * h * (f k ^ 2 - f (k - 1) ^ 2) / (2 * h) = f k ^ 2 - f (k - 1) ^ 2 := by
      field_simp [hh.ne']
    have hrhs : (2 * h ^ 2 * (f k ^ 2 + f (k - 1) ^ 2) + (f k - f (k - 1)) ^ 2) / (2 * h) =
        h * (f k ^ 2 + f (k - 1) ^ 2) + (h / 2) * ((f k - f (k - 1)) / h) ^ 2 := by
      field_simp [hh.ne']
    linarith
  have hnn : ∀ k : ZMod N, 0 ≤ h * (f k ^ 2 + f (k - 1) ^ 2) +
      (h / 2) * ((f k - f (k - 1)) / h) ^ 2 := fun k ↦ by positivity
  calc f a ^ 2 - f b ^ 2
      = ∑ m ∈ Finset.range d, (f (ι m) ^ 2 - f (ι m - 1) ^ 2) := by
        rw [htele]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [g, ι, Nat.cast_add, Nat.cast_one]; rw [add_sub_assoc, add_sub_cancel_right]
    _ ≤ ∑ m ∈ Finset.range d, (h * (f (ι m) ^ 2 + f (ι m - 1) ^ 2) +
          (h / 2) * ((f (ι m) - f (ι m - 1)) / h) ^ 2) :=
        Finset.sum_le_sum fun m _ ↦ hterm (ι m)
    _ = ∑ k ∈ (Finset.range d).image ι, (h * (f k ^ 2 + f (k - 1) ^ 2) +
          (h / 2) * ((f k - f (k - 1)) / h) ^ 2) :=
        (Finset.sum_image (f := fun k ↦ h * (f k ^ 2 + f (k - 1) ^ 2) +
          (h / 2) * ((f k - f (k - 1)) / h) ^ 2) hinj).symm
    _ ≤ ∑ k : ZMod N, (h * (f k ^ 2 + f (k - 1) ^ 2) +
          (h / 2) * ((f k - f (k - 1)) / h) ^ 2) := Finset.sum_le_univ_sum_of_nonneg hnn
    _ = 2 * h * (∑ k : ZMod N, f k ^ 2) +
          (h / 2) * ∑ k : ZMod N, ((f k - f (k - 1)) / h) ^ 2 := by
        have hshift : ∑ k : ZMod N, f (k - 1) ^ 2 = ∑ k : ZMod N, f k ^ 2 :=
          Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun k ↦ f k ^ 2)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          hshift]; ring

private lemma sq_le_one_dim_h1 {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L)
    (f : ZMod N → ℝ) (a : ZMod N) :
    f a ^ 2 ≤ (L⁻¹ + 2) * (meshSize L N * (∑ k : ZMod N, f k ^ 2) +
      meshSize L N * ∑ k : ZMod N, ((meshSize L N)⁻¹ * (f k - f (k - 1))) ^ 2) := by
  have hh : 0 < meshSize L N := meshSize_pos hL
  let S₀ : ℝ := meshSize L N * ∑ k : ZMod N, f k ^ 2
  let S₁ : ℝ := meshSize L N * ∑ k : ZMod N, ((meshSize L N)⁻¹ * (f k - f (k - 1))) ^ 2
  have hS0 : 0 ≤ S₀ := mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS1 : 0 ≤ S₁ := mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum : ∑ b : ZMod N, (f a ^ 2 - f b ^ 2) ≤
      ∑ _b : ZMod N, (2 * S₀ + (1 / 2) * S₁) := Finset.sum_le_sum fun b _ ↦ by
    have h1 := sq_sub_le_sum_abs_mul_bwd hh f a b
    have h2 : ∑ k : ZMod N, ((f k - f (k - 1)) / meshSize L N) ^ 2 =
        ∑ k : ZMod N, ((meshSize L N)⁻¹ * (f k - f (k - 1))) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_inv_mul]
    rw [h2] at h1; dsimp only [S₀, S₁]; linarith
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hh.le
  have hNL : (N : ℝ) * meshSize L N = L := natCast_mul_meshSize L N
  have hLfa : L * f a ^ 2 - S₀ ≤ L * (2 * S₀ + (1 / 2) * S₁) := by
    have h1 : meshSize L N * ((N : ℝ) * f a ^ 2 - ∑ b : ZMod N, f b ^ 2) =
        L * f a ^ 2 - S₀ := by
      calc meshSize L N * ((N : ℝ) * f a ^ 2 - ∑ b : ZMod N, f b ^ 2)
          = ((N : ℝ) * meshSize L N) * f a ^ 2 - S₀ := by dsimp only [S₀]; ring
        _ = L * f a ^ 2 - S₀ := by rw [hNL]
    have h2 : meshSize L N * ((N : ℝ) * (2 * S₀ + 1 / 2 * S₁)) =
        L * (2 * S₀ + 1 / 2 * S₁) := by
      calc meshSize L N * ((N : ℝ) * (2 * S₀ + 1 / 2 * S₁))
          = ((N : ℝ) * meshSize L N) * (2 * S₀ + 1 / 2 * S₁) := by ring
        _ = L * (2 * S₀ + 1 / 2 * S₁) := by rw [hNL]
    linarith
  have hdiv := div_le_div_of_nonneg_right (by linarith : L * f a ^ 2 ≤ (1 + 2 * L) * S₀ +
      (L / 2) * S₁) hL.le
  have hl : L * f a ^ 2 / L = f a ^ 2 := mul_div_cancel_left₀ _ hL.ne'
  have hr : ((1 + 2 * L) * S₀ + (L / 2) * S₁) / L = (L⁻¹ + 2) * S₀ + (1 / 2) * S₁ := by
    field_simp [hL.ne']
  have hhalf : (1 / 2 : ℝ) * S₁ ≤ (L⁻¹ + 2) * S₁ :=
    mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr hL]) hS1
  linarith

/-- Discrete 2D Sobolev embedding $H^2 \hookrightarrow L^\infty$ on the periodic grid:
$\|u\|_\infty \le (L^{-1} + 2)(L^2 + 1) \|\Delta_h u\|$ for mean-zero $u \in X_0$. -/
theorem lInfNorm_le_of_isMeanZero_laplacianH {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L)
    {u : GridFun N} (hu : IsMeanZero u) :
    lInfNorm N u ≤ (L⁻¹ + 2) * (L ^ 2 + 1) * l2Norm L N (laplacianH L N u) := by
  have hh : 0 < meshSize L N := meshSize_pos hL
  set C₁ : ℝ := L⁻¹ + 2
  have hC1 : 0 < C₁ := by positivity
  have hpt : ∀ p : ZMod N × ZMod N, u p ^ 2 ≤
      C₁ ^ 2 * (l2Norm L N u ^ 2 + gradL2Norm L N u ^ 2 +
        l2Norm L N (laplacianH L N u) ^ 2) := fun ⟨j, i⟩ ↦ by
    have hy := sq_le_one_dim_h1 hL (fun y ↦ u (y, i)) j
    have h1 : meshSize L N * ∑ y : ZMod N, u (y, i) ^ 2 ≤
        C₁ * (l2Norm L N u ^ 2 + l2Norm L N (diffBwdX L N u) ^ 2) := by
      have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦
        sq_le_one_dim_h1 hL (fun x ↦ u (y, x)) i
      have hm := mul_le_mul_of_nonneg_left hs hh.le
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hm
      have hl : l2Norm L N u ^ 2 + l2Norm L N (diffBwdX L N u) ^ 2 =
          meshSize L N * (meshSize L N * ∑ y : ZMod N, ∑ x : ZMod N, u (y, x) ^ 2) +
          meshSize L N * (meshSize L N * ∑ y : ZMod N, ∑ x : ZMod N,
            ((meshSize L N)⁻¹ * (u (y, x) - u (y, x - 1))) ^ 2) := by
        rw [l2Norm_sq, l2Norm_sq, l2Inner_def, l2Inner_def]
        simp only [dotProduct, Fintype.sum_prod_type, ← sq, diffBwdX_apply]; ring
      rw [hl]; linarith
    have h2 : meshSize L N * ∑ y : ZMod N,
          ((meshSize L N)⁻¹ * (u (y, i) - u (y - 1, i))) ^ 2 ≤
        C₁ * (l2Norm L N (diffBwdY L N u) ^ 2 +
          l2Norm L N (diffBwdY L N (diffBwdX L N u)) ^ 2) := by
      have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦
        sq_le_one_dim_h1 hL (fun x ↦ diffBwdY L N u (y, x)) i
      have hm := mul_le_mul_of_nonneg_left hs hh.le
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hm
      have hsub : ∀ y : ZMod N,
          (meshSize L N)⁻¹ * (u (y, i) - u (y - 1, i)) = diffBwdY L N u (y, i) := fun y ↦
        (diffBwdY_apply L N u (y, i)).symm
      simp_rw [hsub]
      have hl : l2Norm L N (diffBwdY L N u) ^ 2 +
            l2Norm L N (diffBwdY L N (diffBwdX L N u)) ^ 2 =
          meshSize L N * (meshSize L N * ∑ y : ZMod N, ∑ x : ZMod N, diffBwdY L N u (y, x) ^ 2) +
          meshSize L N * (meshSize L N * ∑ y : ZMod N, ∑ x : ZMod N,
            ((meshSize L N)⁻¹ * (diffBwdY L N u (y, x) - diffBwdY L N u (y, x - 1))) ^ 2) := by
        rw [← diffBwdX_diffBwdY_comm L N u, l2Norm_sq, l2Norm_sq, l2Inner_def, l2Inner_def]
        simp only [dotProduct, Fintype.sum_prod_type, ← sq, diffBwdX_apply]; ring
      rw [hl]; linarith
    have hgrad : gradL2Norm L N u ^ 2 =
        l2Norm L N (diffBwdX L N u) ^ 2 + l2Norm L N (diffBwdY L N u) ^ 2 := by
      rw [gradL2Norm_sq, gradL2Inner_def, l2Norm_sq, l2Norm_sq]
    have hlap : l2Norm L N (diffBwdY L N (diffBwdX L N u)) ^ 2 ≤
        l2Norm L N (laplacianH L N u) ^ 2 := by
      rw [l2Norm_laplacianH_sq]
      linarith [sq_nonneg (l2Norm L N (diffBwdX L N (diffBwdX L N u))),
        sq_nonneg (l2Norm L N (diffBwdY L N (diffBwdX L N u))),
        sq_nonneg (l2Norm L N (diffBwdY L N (diffBwdY L N u)))]
    nlinarith
  have hpoin := l2Norm_le_mul_gradL2Norm hL hu
  have hellip : gradL2Norm L N u ≤ L * l2Norm L N (laplacianH L N u) := by
    simpa [l2Norm_neg] using
      gradL2Norm_le_of_neg_laplacianH hL hu (f := -laplacianH L N u) rfl
  have hsum_sq : l2Norm L N u ^ 2 + gradL2Norm L N u ^ 2 + l2Norm L N (laplacianH L N u) ^ 2 ≤
      (L ^ 2 + 1) ^ 2 * l2Norm L N (laplacianH L N u) ^ 2 := by
    have h1 : l2Norm L N u ^ 2 ≤ (L * gradL2Norm L N u) ^ 2 :=
      pow_le_pow_left₀ (l2Norm_nonneg L N u) hpoin 2
    have h2 : gradL2Norm L N u ^ 2 ≤ (L * l2Norm L N (laplacianH L N u)) ^ 2 :=
      pow_le_pow_left₀ (gradL2Norm_nonneg L N u) hellip 2
    nlinarith [sq_nonneg L, sq_nonneg (l2Norm L N (laplacianH L N u))]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  have hsq : |u p| ^ 2 ≤ (C₁ * (L ^ 2 + 1) * l2Norm L N (laplacianH L N u)) ^ 2 := by
    rw [sq_abs]
    calc u p ^ 2 ≤ C₁ ^ 2 * (l2Norm L N u ^ 2 + gradL2Norm L N u ^ 2 +
            l2Norm L N (laplacianH L N u) ^ 2) := hpt p
      _ ≤ C₁ ^ 2 * ((L ^ 2 + 1) ^ 2 * l2Norm L N (laplacianH L N u) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg C₁)
      _ = (C₁ * (L ^ 2 + 1) * l2Norm L N (laplacianH L N u)) ^ 2 := by ring
  nlinarith [abs_nonneg (u p),
    mul_nonneg (mul_nonneg hC1.le (by positivity : (0 : ℝ) ≤ L ^ 2 + 1))
      (l2Norm_nonneg L N (laplacianH L N u))]

end EllipticSolvers

end Papers.arxiv_2403_04291
