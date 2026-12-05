module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions and Optimizer Iterates

Foundational definitions for the formalization of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and
Inderjit S. Dhillon, *Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`,
2024): quadratic objectives, spectral and Jacobi-preconditioned matrix quantities, and GD / Adam
variants (including the coordinate- and iteration-dependent stabilization rule and the algebraic
connection to Kingma–Ba Adam).

## Main declarations

- `Papers.«arxiv-2402.07114».quadObj`, `Papers.«arxiv-2402.07114».quadGrad`,
  `Papers.«arxiv-2402.07114».hasFDerivAt_quadObj`, `Papers.«arxiv-2402.07114».quadObj_nonneg`,
  `Papers.«arxiv-2402.07114».quadObj_eq_zero_iff`.
- `Papers.«arxiv-2402.07114».eigVecUnitary`, `Papers.«arxiv-2402.07114».eigMax`,
  `Papers.«arxiv-2402.07114».eigMin`, `Papers.«arxiv-2402.07114».diagPart`,
  `Papers.«arxiv-2402.07114».qMax`, `Papers.«arxiv-2402.07114».qMin`,
  `Papers.«arxiv-2402.07114».kappaDiag`, `Papers.«arxiv-2402.07114».diagInvSqrt`,
  `Papers.«arxiv-2402.07114».diagInv`, `Papers.«arxiv-2402.07114».sqrtEigDiag`,
  `Papers.«arxiv-2402.07114».qBar`, `Papers.«arxiv-2402.07114».jacobiPrecond`,
  `Papers.«arxiv-2402.07114».kappaBar`, `Papers.«arxiv-2402.07114».mu1`,
  `Papers.«arxiv-2402.07114».mu2`, `Papers.«arxiv-2402.07114».qHat`,
  `Papers.«arxiv-2402.07114».rho1`, `Papers.«arxiv-2402.07114».rho2`,
  `Papers.«arxiv-2402.07114».kappaHat`, `Papers.«arxiv-2402.07114».gBar`,
  `Papers.«arxiv-2402.07114».gHat`.
- `Papers.«arxiv-2402.07114».gdIter`, `Papers.«arxiv-2402.07114».AdamPaperState`,
  `Papers.«arxiv-2402.07114».adamPaperStep`, `Papers.«arxiv-2402.07114».adamPaperIter`,
  `Papers.«arxiv-2402.07114».adamNoMomIter`,
  `Papers.«arxiv-2402.07114».connection_vanilla_adam_eq`.

## Source correspondence

- `eq:f`, `prelim`, `definitions` (`main-adam.tex`, lines 35–43, 101–143): quadratic objective,
  spectral quantities, Jacobi preconditioning, and Adam update rules. Note that every proof in the
  source unfolds `v_k = ∑_{l=0}^k β₂^{k-l} g_l²` (initial `v_{-1} = 0` prior to step `0`), which
  is captured directly by `AdamPaperState`.
- `connection-app` (`main-adam.tex`, lines 569–604): `connection_vanilla_adam_eq`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Quadratic objective, gradient, and `ℓ_∞` norm helpers -/

section QuadraticObjective

variable {d : ℕ}

/-- Quadratic objective `f(x) = (1 / 2) * ⟪x - xStar, Q *ᵥ (x - xStar)⟫` on
`EuclideanSpace ℝ (Fin d)`. -/
def quadObj (Q : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - xStar, Q.toEuclideanLin (x - xStar)⟫

/-- Definitional formula for `quadObj`. -/
theorem quadObj_def (Q : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadObj Q xStar x = (1 / 2 : ℝ) * ⟪x - xStar, Q.toEuclideanLin (x - xStar)⟫ := rfl

@[simp]
theorem quadObj_self (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    quadObj Q xStar xStar = 0 := by
  simp [quadObj_def]

/-- Gradient map `∇ f(x) = Q *ᵥ (x - xStar)` on `EuclideanSpace ℝ (Fin d)`. -/
def quadGrad (Q : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Q.toEuclideanLin (x - xStar)

/-- Definitional formula for `quadGrad`. -/
theorem quadGrad_def (Q : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadGrad Q xStar x = Q.toEuclideanLin (x - xStar) := rfl

@[simp]
theorem quadGrad_self (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    quadGrad Q xStar xStar = 0 := by
  simp [quadGrad_def]

/-- Coordinate evaluation of `quadGrad`: `(quadGrad Q xStar x) i = (Q *ᵥ (x - xStar)) i`. -/
theorem quadGrad_apply (Q : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : quadGrad Q xStar x i = (Q *ᵥ (x.ofLp - xStar.ofLp)) i := by
  rfl

/-- Exact Fréchet derivative of `quadObj Q xStar` when `Q` is symmetric (`Q.IsHermitian`). -/
theorem hasFDerivAt_quadObj {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadObj Q xStar) (innerSL ℝ (quadGrad Q xStar x)) x := by
  let L := Q.toEuclideanLin.toContinuousLinearMap
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪u, L v⟫ = ⟪L u, v⟫ := fun u v ↦
    ((isSymmetric_toEuclideanLin_iff.mpr hQ) u v).symm
  rw [hasFDerivAt_iff_tendsto]
  have hdiff : ∀ y : EuclideanSpace ℝ (Fin d),
      quadObj Q xStar y - quadObj Q xStar x - innerSL ℝ (quadGrad Q xStar x) (y - x) =
        (1 / 2 : ℝ) * ⟪y - x, L (y - x)⟫ := fun y ↦ by
    have hy : y - xStar = (x - xStar) + (y - x) := by abel
    have hL : L (y - xStar) = L (x - xStar) + L (y - x) := by rw [hy, map_add]
    have hsym_uv : ⟪x - xStar, L (y - x)⟫ = ⟪L (x - xStar), y - x⟫ := hsym _ _
    have hcomm : ⟪y - x, L (x - xStar)⟫ = ⟪L (x - xStar), y - x⟫ := real_inner_comm _ _
    simp only [quadObj_def, quadGrad_def, innerSL_apply_apply]
    change (1 / 2 : ℝ) * ⟪y - xStar, L (y - xStar)⟫ -
        (1 / 2 : ℝ) * ⟪x - xStar, L (x - xStar)⟫ - ⟪L (x - xStar), y - x⟫ =
      (1 / 2 : ℝ) * ⟪y - x, L (y - x)⟫
    rw [hy, map_add, inner_add_left, inner_add_right, inner_add_right, hsym_uv, hcomm]
    ring
  have hbound : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖y - x‖⁻¹ * ‖quadObj Q xStar y - quadObj Q xStar x -
          innerSL ℝ (quadGrad Q xStar x) (y - x)‖ ≤
        (1 / 2 : ℝ) * ‖L‖ * ‖y - x‖ := fun y ↦ by
    rw [hdiff y, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hin : ‖⟪y - x, L (y - x)⟫‖ ≤ ‖y - x‖ * (‖L‖ * ‖y - x‖) := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
    by_cases hyx : ‖y - x‖ = 0
    · simp [hyx]
    · calc
        ‖y - x‖⁻¹ * ((1 / 2 : ℝ) * ‖⟪y - x, L (y - x)⟫‖)
          ≤ ‖y - x‖⁻¹ * ((1 / 2 : ℝ) * (‖y - x‖ * (‖L‖ * ‖y - x‖))) := by gcongr
        _ = (1 / 2 : ℝ) * ‖L‖ * ‖y - x‖ := by field_simp [hyx]
  have hzero : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖L‖ * ‖y - x‖)
      (nhds x) (nhds 0) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖L‖ * ‖y - x‖) := by
      fun_prop
    simpa using hcont.tendsto x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hbound

/-- Nonnegativity of `quadObj` for positive semidefinite `Q`. -/
theorem quadObj_nonneg {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (xStar x : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadObj Q xStar x := by
  rw [quadObj_def]
  refine mul_nonneg (by norm_num) ?_
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply] using
    hQ.dotProduct_mulVec_nonneg (x.ofLp - xStar.ofLp)

/-- Under `Q.PosDef`, `quadObj Q xStar x = 0 ↔ x = xStar`. -/
theorem quadObj_eq_zero_iff {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) : quadObj Q xStar x = 0 ↔ x = xStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [quadObj_def, mul_eq_zero, or_iff_right (by norm_num)] at h
  have hdot : (x.ofLp - xStar.ofLp) ⬝ᵥ Q *ᵥ (x.ofLp - xStar.ofLp) = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply] using h
  by_contra hne
  have hsub : x.ofLp - xStar.ofLp ≠ 0 := fun hz ↦ hne (WithLp.ofLp_injective 2 (sub_eq_zero.1 hz))
  have hpos := hQ.dotProduct_mulVec_pos hsub
  simp only [star_trivial] at hpos
  linarith

/-- Under `Q.PosDef`, `quadGrad Q xStar x = 0 ↔ x = xStar`. -/
theorem quadGrad_eq_zero_iff {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) : quadGrad Q xStar x = 0 ↔ x = xStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : quadObj Q xStar x = 0 := by
    rw [quadObj_def, ← quadGrad_def, h, inner_zero_right, mul_zero]
  exact (quadObj_eq_zero_iff hQ xStar x).mp h0

/-- Supremum (`ℓ_∞`) norm `‖x‖_∞` of a Euclidean vector `x : EuclideanSpace ℝ (Fin d)`. -/
def infNorm (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖x.ofLp‖

/-- Definitional formula for `infNorm`. -/
theorem infNorm_def (x : EuclideanSpace ℝ (Fin d)) : infNorm x = ‖x.ofLp‖ := rfl

theorem infNorm_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ infNorm x := norm_nonneg _

theorem abs_apply_le_infNorm (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ infNorm x :=
  norm_le_pi_norm x.ofLp i

theorem infNorm_le_iff {x : EuclideanSpace ℝ (Fin d)} {b : ℝ} (hb : 0 ≤ b) :
    infNorm x ≤ b ↔ ∀ i : Fin d, |x i| ≤ b :=
  pi_norm_le_iff_of_nonneg hb

theorem infNorm_le_norm (x : EuclideanSpace ℝ (Fin d)) : infNorm x ≤ ‖x‖ :=
  (infNorm_le_iff (norm_nonneg x)).2 fun i ↦ PiLp.norm_apply_le x i

theorem norm_le_sqrt_mul_infNorm (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * infNorm x := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
    (infNorm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, infNorm x ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_infNorm x i) 2
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

end QuadraticObjective

/-! ### Spectral, diagonal, and Jacobi-preconditioned quantities (`definitions`) -/

section MatrixDefs

variable {d : ℕ}

/-- Unitary matrix `U` of eigenvectors of symmetric positive-definite `Q`. -/
def eigVecUnitary {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : Matrix (Fin d) (Fin d) ℝ :=
  hQ.isHermitian.eigenvectorUnitary

/-- Diagonal matrix `Λ` of eigenvalues of symmetric positive-definite `Q`. -/
def eigDiag {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal hQ.isHermitian.eigenvalues

/-- Largest eigenvalue `λ_max(Q) = κ` (for normalized `λ_min(Q) = 1`). -/
def eigMax [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : ℝ :=
  hQ.isHermitian.eigenvalues₀ ⟨0, by simpa using Nat.pos_of_neZero d⟩

/-- Smallest eigenvalue `λ_min(Q)`. -/
def eigMin [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : ℝ :=
  hQ.isHermitian.eigenvalues₀ ⟨d - 1, by simpa using Nat.sub_lt (Nat.pos_of_neZero d) one_pos⟩

/-- Diagonal part `D = Q ∘ I` of `Q`. -/
def diagPart (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal fun i ↦ Q i i

/-- Maximum diagonal entry `q_max = max_i Q[i,i]`. -/
def qMax [NeZero d] (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ Q i i

/-- Minimum diagonal entry `q_min = min_i Q[i,i]`. -/
def qMin [NeZero d] (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty fun i ↦ Q i i

/-- Diagonal condition number `κ_diag = q_max / q_min`. -/
def kappaDiag [NeZero d] (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ := qMax Q / qMin Q

/-- Inverse square root `D^{-1/2}` of the diagonal part of `Q`. -/
def diagInvSqrt (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal fun i ↦ (Real.sqrt (Q i i))⁻¹

/-- Inverse `D^{-1}` of the diagonal part of `Q`. -/
def diagInv (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal fun i ↦ (Q i i)⁻¹

/-- Diagonal square-root eigenvalue matrix `Λ^{1/2}`. -/
def sqrtEigDiag {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal fun i ↦ Real.sqrt (hQ.isHermitian.eigenvalues i)

/-- Preconditioned factor `Q̄ = D^{-1/2} U Λ^{1/2}`. -/
def qBar {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : Matrix (Fin d) (Fin d) ℝ :=
  diagInvSqrt Q * eigVecUnitary hQ * sqrtEigDiag hQ

/-- Jacobi-preconditioned matrix `D^{-1/2} Q D^{-1/2}`. -/
def jacobiPrecond (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diagInvSqrt Q * Q * diagInvSqrt Q

/-- Condition number `κ̄ = cond(D^{-1/2} Q D^{-1/2})` of the Jacobi-preconditioned Hessian. -/
def kappaBar (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ := (jacobiPrecond Q).l2CondNumber

/-- Squared minimum singular value `μ₁ = σ_min(Q̄)²`. -/
def mu1 {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : ℝ := ‖(qBar hQ)⁻¹‖⁻¹ ^ 2

/-- Squared maximum singular value `μ₂ = σ_max(Q̄)²`. -/
def mu2 {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : ℝ := ‖qBar hQ‖ ^ 2

/-- Scaled factor `Q̂ = D^{-1} U Λ^{1/2} = D^{-1/2} Q̄`. -/
def qHat {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : Matrix (Fin d) (Fin d) ℝ :=
  diagInv Q * eigVecUnitary hQ * sqrtEigDiag hQ

/-- Minimum singular value `ρ₁ = σ_min(Q̂)`. -/
def rho1 {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : ℝ := ‖(qHat hQ)⁻¹‖⁻¹

/-- Maximum singular value `ρ₂ = σ_max(Q̂)`. -/
def rho2 {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : ℝ := ‖qHat hQ‖

/-- Condition number `κ̂ = cond(Q̂)`. -/
def kappaHat {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) : ℝ := (qHat hQ).l2CondNumber

/-- Transformed error vector `ḡ(x) = Λ^{1/2} Uᵀ (x - xStar)`, satisfying `f(x) = 1/2 ‖ḡ(x)‖₂²`. -/
def gBar {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (sqrtEigDiag hQ * (eigVecUnitary hQ)ᵀ).toEuclideanLin (x - xStar)

/-- Jacobi-scaled gradient `ĝ(x) = D^{-1} Q (x - xStar)`. -/
def gHat (Q : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (diagInv Q).toEuclideanLin (quadGrad Q xStar x)

theorem gHat_apply (Q : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : gHat Q xStar x i = quadGrad Q xStar x i / Q i i := by
  simp only [gHat, diagInv, toLpLin_apply, mulVec_diagonal, div_eq_inv_mul]

/-- Definitional formula for `eigVecUnitary`. -/
theorem eigVecUnitary_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    eigVecUnitary hQ = hQ.isHermitian.eigenvectorUnitary := rfl

/-- Definitional formula for `eigDiag`. -/
theorem eigDiag_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    eigDiag hQ = diagonal hQ.isHermitian.eigenvalues := rfl

/-- Definitional formula for `eigMax`. -/
theorem eigMax_def [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    eigMax hQ = hQ.isHermitian.eigenvalues₀ ⟨0, by simpa using Nat.pos_of_neZero d⟩ := rfl

/-- Definitional formula for `eigMin`. -/
theorem eigMin_def [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    eigMin hQ = hQ.isHermitian.eigenvalues₀
      ⟨d - 1, by simpa using Nat.sub_lt (Nat.pos_of_neZero d) one_pos⟩ :=
  rfl

/-- Definitional formula for `diagPart`. -/
theorem diagPart_def (Q : Matrix (Fin d) (Fin d) ℝ) :
    diagPart Q = diagonal (fun i ↦ Q i i) := rfl

/-- Definitional formula for `qMax`. -/
theorem qMax_def [NeZero d] (Q : Matrix (Fin d) (Fin d) ℝ) :
    qMax Q = Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ Q i i) := rfl

/-- Definitional formula for `qMin`. -/
theorem qMin_def [NeZero d] (Q : Matrix (Fin d) (Fin d) ℝ) :
    qMin Q = Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ Q i i) := rfl

/-- Definitional formula for `kappaDiag`. -/
theorem kappaDiag_def [NeZero d] (Q : Matrix (Fin d) (Fin d) ℝ) :
    kappaDiag Q = qMax Q / qMin Q := rfl

/-- Definitional formula for `diagInvSqrt`. -/
theorem diagInvSqrt_def (Q : Matrix (Fin d) (Fin d) ℝ) :
    diagInvSqrt Q = diagonal (fun i ↦ (Real.sqrt (Q i i))⁻¹) := rfl

/-- Definitional formula for `diagInv`. -/
theorem diagInv_def (Q : Matrix (Fin d) (Fin d) ℝ) :
    diagInv Q = diagonal (fun i ↦ (Q i i)⁻¹) := rfl

/-- Definitional formula for `sqrtEigDiag`. -/
theorem sqrtEigDiag_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    sqrtEigDiag hQ = diagonal (fun i ↦ Real.sqrt (hQ.isHermitian.eigenvalues i)) := rfl

/-- Definitional formula for `qBar`. -/
theorem qBar_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    qBar hQ = diagInvSqrt Q * eigVecUnitary hQ * sqrtEigDiag hQ := rfl

/-- Definitional formula for `jacobiPrecond`. -/
theorem jacobiPrecond_def (Q : Matrix (Fin d) (Fin d) ℝ) :
    jacobiPrecond Q = diagInvSqrt Q * Q * diagInvSqrt Q := rfl

/-- Definitional formula for `kappaBar`. -/
theorem kappaBar_def (Q : Matrix (Fin d) (Fin d) ℝ) :
    kappaBar Q = (jacobiPrecond Q).l2CondNumber := rfl

/-- Definitional formula for `mu1`. -/
theorem mu1_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    mu1 hQ = ‖(qBar hQ)⁻¹‖⁻¹ ^ 2 := rfl

/-- Definitional formula for `mu2`. -/
theorem mu2_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    mu2 hQ = ‖qBar hQ‖ ^ 2 := rfl

/-- Definitional formula for `qHat`. -/
theorem qHat_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    qHat hQ = diagInv Q * eigVecUnitary hQ * sqrtEigDiag hQ := rfl

/-- Definitional formula for `rho1`. -/
theorem rho1_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    rho1 hQ = ‖(qHat hQ)⁻¹‖⁻¹ := rfl

/-- Definitional formula for `rho2`. -/
theorem rho2_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    rho2 hQ = ‖qHat hQ‖ := rfl

/-- Definitional formula for `kappaHat`. -/
theorem kappaHat_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    kappaHat hQ = (qHat hQ).l2CondNumber := rfl

/-- Definitional formula for `gBar`. -/
theorem gBar_def {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    gBar hQ xStar x = (sqrtEigDiag hQ * (eigVecUnitary hQ)ᵀ).toEuclideanLin (x - xStar) := rfl

/-- Definitional formula for `gHat`. -/
theorem gHat_def (Q : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    gHat Q xStar x = (diagInv Q).toEuclideanLin (quadGrad Q xStar x) := rfl

/-- Exact spectral factorization `Q = U * Λ * Uᵀ` over `ℝ`. -/
theorem eq_eigVecUnitary_mul_eigDiag_mul_transpose {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    Q = eigVecUnitary hQ * eigDiag hQ * (eigVecUnitary hQ)ᵀ := by
  have hsp := hQ.isHermitian.spectral_theorem
  simpa [eigVecUnitary, eigDiag, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hsp

/-- `qBar hQ * (qBar hQ)ᵀ = jacobiPrecond Q`. -/
theorem qBar_mul_transpose_eq_jacobiPrecond {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    qBar hQ * (qBar hQ)ᵀ = jacobiPrecond Q := by
  have hQfac := eq_eigVecUnitary_mul_eigDiag_mul_transpose hQ
  have hsq : sqrtEigDiag hQ * (sqrtEigDiag hQ)ᵀ = eigDiag hQ := by
    rw [sqrtEigDiag, diagonal_transpose, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    exact Real.mul_self_sqrt (hQ.eigenvalues_pos i).le
  calc
    qBar hQ * (qBar hQ)ᵀ
      = (diagInvSqrt Q * eigVecUnitary hQ * sqrtEigDiag hQ) *
          ((sqrtEigDiag hQ)ᵀ * (eigVecUnitary hQ)ᵀ * (diagInvSqrt Q)ᵀ) := by
        simp [qBar, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = diagInvSqrt Q * (eigVecUnitary hQ * (sqrtEigDiag hQ * (sqrtEigDiag hQ)ᵀ) *
          (eigVecUnitary hQ)ᵀ) * diagInvSqrt Q := by
        simp [diagInvSqrt, diagonal_transpose, Matrix.mul_assoc]
    _ = diagInvSqrt Q * Q * diagInvSqrt Q := by rw [hsq, ← hQfac]
    _ = jacobiPrecond Q := rfl

/-- `qHat hQ = diagInvSqrt Q * qBar hQ`. -/
theorem qHat_eq_diagInvSqrt_mul_qBar {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    qHat hQ = diagInvSqrt Q * qBar hQ := by
  have hpos : ∀ i : Fin d, 0 ≤ Q i i := fun i ↦ (hQ.diag_pos (i := i)).le
  have hmul : diagInvSqrt Q * diagInvSqrt Q = diagInv Q := by
    rw [diagInvSqrt, diagInv, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    rw [← mul_inv, Real.mul_self_sqrt (hpos i)]
  rw [qBar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, qHat, Matrix.mul_assoc]

/-- `f(x) = 1/2 * ‖gBar hQ xStar x‖²`. -/
theorem quadObj_eq_half_norm_gBar_sq {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadObj Q xStar x = (1 / 2 : ℝ) * ‖gBar hQ xStar x‖ ^ 2 := by
  have hQfac := eq_eigVecUnitary_mul_eigDiag_mul_transpose hQ
  have hmat : (sqrtEigDiag hQ * (eigVecUnitary hQ)ᵀ)ᵀ * (sqrtEigDiag hQ * (eigVecUnitary hQ)ᵀ) =
      Q := by
    have hsq : (sqrtEigDiag hQ)ᵀ * sqrtEigDiag hQ = eigDiag hQ := by
      rw [sqrtEigDiag, diagonal_transpose, diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      exact Real.mul_self_sqrt (hQ.eigenvalues_pos i).le
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (sqrtEigDiag hQ)ᵀ, hsq, ← Matrix.mul_assoc, ← hQfac]
  have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin
    (sqrtEigDiag hQ * (eigVecUnitary hQ)ᵀ) (1 : Matrix (Fin d) (Fin d) ℝ) (x - xStar)
  simp only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial,
    hmat, real_inner_self_eq_norm_sq] at hinner
  rw [quadObj_def, gBar, ← hinner]

/-- `gHat Q xStar x = (qHat hQ).toEuclideanLin (gBar hQ xStar x)`. -/
theorem gHat_eq_qHat_gBar {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    gHat Q xStar x = (qHat hQ).toEuclideanLin (gBar hQ xStar x) := by
  have hsq : sqrtEigDiag hQ * sqrtEigDiag hQ = eigDiag hQ := by
    rw [sqrtEigDiag, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ Real.mul_self_sqrt (hQ.eigenvalues_pos i).le)
  have hmat : qHat hQ * (sqrtEigDiag hQ * (eigVecUnitary hQ)ᵀ) = diagInv Q * Q := by
    calc
      qHat hQ * (sqrtEigDiag hQ * (eigVecUnitary hQ)ᵀ)
        = diagInv Q * eigVecUnitary hQ * (sqrtEigDiag hQ * sqrtEigDiag hQ) *
            (eigVecUnitary hQ)ᵀ := by simp [qHat, Matrix.mul_assoc]
      _ = diagInv Q * (eigVecUnitary hQ * eigDiag hQ * (eigVecUnitary hQ)ᵀ) := by
          rw [hsq]; simp [Matrix.mul_assoc]
      _ = diagInv Q * Q := by rw [← eq_eigVecUnitary_mul_eigDiag_mul_transpose hQ]
  simp only [gHat, quadGrad_def, gBar, ← LinearMap.comp_apply, ← toLpLin_mul_same, hmat]

end MatrixDefs

/-! ### Gradient descent, Adam variants, and Appendix A equivalence -/

section Algorithms

variable {d : ℕ}

/-- `k`-step explicit gradient descent trajectory `x_{k+1} = x_k - α • grad x_k`. -/
def gdIter {E : Type*} [Sub E] [SMul ℝ E] (grad : E → E) (alpha : ℝ) (x0 : E) (k : ℕ) : E :=
  (fun u ↦ u - alpha • grad u)^[k] x0

theorem gdIter_zero {E : Type*} [Sub E] [SMul ℝ E] (grad : E → E) (alpha : ℝ) (x0 : E) :
    gdIter grad alpha x0 0 = x0 := rfl

theorem gdIter_succ {E : Type*} [Sub E] [SMul ℝ E] (grad : E → E) (alpha : ℝ) (x0 : E) (k : ℕ) :
    gdIter grad alpha x0 (k + 1) =
      gdIter grad alpha x0 k - alpha • grad (gdIter grad alpha x0 k) := by
  simp [gdIter, Function.iterate_succ_apply']

/-- State of the paper's Adam / RMSProp iteration before applying gradient step `k`.
Here `prevFirstMoment` and `prevSecondMoment` store `m_{k-1}` and `v_{k-1}` (initialized at `0`),
so step `k` computes `m_k = β₁ m_{k-1} + g_k` and
`v_k = β₂ v_{k-1} + g_k² = ∑_{l=0}^k β₂^{k-l} g_l²`,
matching the recurrence unfolded in every proof of the paper. -/
@[ext]
structure AdamPaperState (d : ℕ) where
  /-- Current parameter vector `x_k : EuclideanSpace ℝ (Fin d)`. -/
  params : EuclideanSpace ℝ (Fin d)
  /-- Previous first-moment accumulator `m_{k-1} : Fin d → ℝ`. -/
  prevFirstMoment : Fin d → ℝ
  /-- Previous second-moment accumulator `v_{k-1} : Fin d → ℝ`. -/
  prevSecondMoment : Fin d → ℝ

/-- Initial state `(x₀, 0, 0)` prior to iteration `0`. -/
def AdamPaperState.init (x0 : EuclideanSpace ℝ (Fin d)) : AdamPaperState d :=
  ⟨x0, 0, 0⟩

@[simp] theorem AdamPaperState.init_params (x0 : EuclideanSpace ℝ (Fin d)) :
    (AdamPaperState.init x0).params = x0 := rfl
@[simp] theorem AdamPaperState.init_prevFirstMoment (x0 : EuclideanSpace ℝ (Fin d)) :
    (AdamPaperState.init x0).prevFirstMoment = 0 := rfl
@[simp] theorem AdamPaperState.init_prevSecondMoment (x0 : EuclideanSpace ℝ (Fin d)) :
    (AdamPaperState.init x0).prevSecondMoment = 0 := rfl

/-- Single transition of the paper's Adam update rule (`eq:3-dec28`) at step `k`. -/
def adamPaperStep (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta1 beta2 phi : ℝ) (delta : ℕ → ℝ) (g0 : Fin d → ℝ) (k : ℕ)
    (st : AdamPaperState d) : AdamPaperState d :=
  let gk := grad st.params
  let m : Fin d → ℝ := fun i ↦ beta1 * st.prevFirstMoment i + gk i
  let v : Fin d → ℝ := fun i ↦ beta2 * st.prevSecondMoment i + (gk i) ^ 2
  let xNext : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦
      st.params i -
        alpha * m i / Real.sqrt (v i + max ((g0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2)
  { params := xNext, prevFirstMoment := m, prevSecondMoment := v }

/-- `k`-step rollout of `adamPaperStep` from `(x₀, 0, 0)`. -/
def adamPaperIter (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta1 beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    ℕ → AdamPaperState d
  | 0 => AdamPaperState.init x0
  | k + 1 =>
    adamPaperStep grad alpha beta1 beta2 phi delta (grad x0) k
      (adamPaperIter grad alpha beta1 beta2 phi delta x0 k)

/-- Current second-moment EMA `v_k(i) = β₂ v_{k-1}(i) + (g_k(i))²` used during step `k`. -/
def adamPaperV (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta1 beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) : ℝ :=
  beta2 * (adamPaperIter grad alpha beta1 beta2 phi delta x0 k).prevSecondMoment i +
    (grad (adamPaperIter grad alpha beta1 beta2 phi delta x0 k).params i) ^ 2

@[simp]
theorem adamPaperIter_zero (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta1 beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    adamPaperIter grad alpha beta1 beta2 phi delta x0 0 = AdamPaperState.init x0 := rfl

theorem adamPaperIter_succ_params (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta1 beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    (adamPaperIter grad alpha beta1 beta2 phi delta x0 (k + 1)).params i =
      (adamPaperIter grad alpha beta1 beta2 phi delta x0 k).params i -
        alpha * (beta1 * (adamPaperIter grad alpha beta1 beta2 phi delta x0 k).prevFirstMoment i +
          grad (adamPaperIter grad alpha beta1 beta2 phi delta x0 k).params i) /
          Real.sqrt (adamPaperV grad alpha beta1 beta2 phi delta x0 k i +
            max ((grad x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2) := rfl

theorem adamPaperV_eq_next_prevSecondMoment
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta1 beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    adamPaperV grad alpha beta1 beta2 phi delta x0 k =
      (adamPaperIter grad alpha beta1 beta2 phi delta x0 (k + 1)).prevSecondMoment := rfl

theorem adamPaperV_eq_sum (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta1 beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    adamPaperV grad alpha beta1 beta2 phi delta x0 k i =
      ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) *
        (grad (adamPaperIter grad alpha beta1 beta2 phi delta x0 l).params i) ^ 2 := by
  induction k with
  | zero =>
    simp [adamPaperV]
  | succ k ih =>
    have hsum : beta2 * ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) *
          (grad (adamPaperIter grad alpha beta1 beta2 phi delta x0 l).params i) ^ 2 =
        ∑ l ∈ Finset.range (k + 1), beta2 ^ (k + 1 - l) *
          (grad (adamPaperIter grad alpha beta1 beta2 phi delta x0 l).params i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [← mul_assoc, ← pow_succ', show k - l + 1 = k + 1 - l by omega]
    rw [adamPaperV, ← adamPaperV_eq_next_prevSecondMoment, ih, hsum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]

theorem adamPaperV_nonneg (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta1 beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (hβ2 : 0 ≤ beta2) (k : ℕ) (i : Fin d) :
    0 ≤ adamPaperV grad alpha beta1 beta2 phi delta x0 k i := by
  rw [adamPaperV_eq_sum]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hβ2 _) (sq_nonneg _)

/-- Specialization to Adam without momentum (`β₁ = 0`, RMSProp). -/
abbrev adamNoMomIter (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (adamPaperIter grad alpha 0 beta2 phi delta x0 k).params

theorem adamNoMomIter_zero (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    adamNoMomIter grad alpha beta2 phi delta x0 0 = x0 := rfl

theorem adamNoMomIter_succ (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    adamNoMomIter grad alpha beta2 phi delta x0 (k + 1) i =
      adamNoMomIter grad alpha beta2 phi delta x0 k i -
        alpha * grad (adamNoMomIter grad alpha beta2 phi delta x0 k) i /
          Real.sqrt (adamPaperV grad alpha 0 beta2 phi delta x0 k i +
            max ((grad x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2) := by
  rw [adamNoMomIter, adamPaperIter_succ_params]
  simp [adamNoMomIter]

/-- Appendix A (`connection-app`): exact algebraic connection between Kingma–Ba Adam moments
(`Optimization.adamRollout`, which maintains `m̄_k = (1 - β₁) m_k` and `v̄_k = (1 - β₂) v_k`) and
the unnormalized moments `m_k, v_k` in `adamPaperIter` (with constant `delta² / (1 - β₂)`), as
well as the bias-corrected step equality (`eq:1-dec28-new`). -/
theorem connection_vanilla_adam_eq
    (cfg : Optimization.AdamParams) (hcfg : cfg.IsAdmissible)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    let m : ℕ → ℝ := Nat.rec 0 fun n prev ↦ cfg.beta1 * prev + g n i
    let v : ℕ → ℝ := Nat.rec 0 fun n prev ↦ cfg.beta2 * prev + (g n i) ^ 2
    let st := Optimization.adamRollout cfg (fun n _ ↦ g n) (k + 1) (Optimization.AdamState.init x0)
    st.firstMoment i = (1 - cfg.beta1) * m (k + 1) ∧
      st.secondMoment i = (1 - cfg.beta2) * v (k + 1) ∧
      cfg.lr * (Optimization.adamFirstMomentHat cfg st i /
          (Real.sqrt (Optimization.adamSecondMomentHat cfg st i) + cfg.eps)) =
        cfg.lr * ((1 - cfg.beta1) / Real.sqrt (1 - cfg.beta2)) *
          (Real.sqrt (1 - cfg.beta2 ^ (k + 1)) / (1 - cfg.beta1 ^ (k + 1))) *
          (m (k + 1) / (Real.sqrt (v (k + 1)) +
            cfg.eps * Real.sqrt ((1 - cfg.beta2 ^ (k + 1)) / (1 - cfg.beta2)))) := by
  intro m v st
  have h1m : ∀ n, (Optimization.adamRollout cfg (fun n _ ↦ g n) n
      (Optimization.AdamState.init x0)).firstMoment i = (1 - cfg.beta1) * m n := by
    intro n
    induction n with
    | zero => simp [m]
    | succ n ih =>
      simp only [Optimization.adamRollout_succ, Optimization.adamStep_firstMoment,
        Optimization.adamRollout_step, Optimization.AdamState.init_step, Nat.zero_add, m]
      rw [ih]; ring
  have h1v : ∀ n, (Optimization.adamRollout cfg (fun n _ ↦ g n) n
      (Optimization.AdamState.init x0)).secondMoment i = (1 - cfg.beta2) * v n := by
    intro n
    induction n with
    | zero => simp [v]
    | succ n ih =>
      simp only [Optimization.adamRollout_succ, Optimization.adamStep_secondMoment,
        Optimization.adamRollout_step, Optimization.AdamState.init_step, Nat.zero_add, v]
      rw [ih]; ring
  have hm := h1m (k + 1)
  have hv := h1v (k + 1)
  refine ⟨hm, hv, ?_⟩
  have hv_nn : 0 ≤ v (k + 1) := by
    have hnn : ∀ n, 0 ≤ v n := fun n ↦ by
      induction n with
      | zero => simp [v]
      | succ n ih => exact add_nonneg (mul_nonneg hcfg.beta2_nonneg ih) (sq_nonneg _)
    exact hnn (k + 1)
  have hb1 : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have hb2 : 0 < 1 - cfg.beta2 := sub_pos.mpr hcfg.beta2_lt_one
  have hb1k : 0 < 1 - cfg.beta1 ^ (k + 1) := Optimization.one_sub_beta1_pow_succ_pos hcfg k
  have hb2k : 0 < 1 - cfg.beta2 ^ (k + 1) := Optimization.one_sub_beta2_pow_succ_pos hcfg k
  have hstep : st.step = k + 1 := by simp [st]
  rw [Optimization.adamFirstMomentHat_def, Optimization.adamSecondMomentHat_def, hstep, hm, hv]
  have hsqrt1 : Real.sqrt ((1 - cfg.beta2) * v (k + 1) / (1 - cfg.beta2 ^ (k + 1))) =
      Real.sqrt (v (k + 1)) / Real.sqrt ((1 - cfg.beta2 ^ (k + 1)) / (1 - cfg.beta2)) := by
    rw [show (1 - cfg.beta2) * v (k + 1) / (1 - cfg.beta2 ^ (k + 1)) =
        v (k + 1) / ((1 - cfg.beta2 ^ (k + 1)) / (1 - cfg.beta2)) by
      have h1 : 1 - cfg.beta2 ≠ 0 := hb2.ne'
      have h2 : 1 - cfg.beta2 ^ (k + 1) ≠ 0 := hb2k.ne'
      field_simp]
    rw [Real.sqrt_div hv_nn]
  have hsqrt2 : Real.sqrt ((1 - cfg.beta2 ^ (k + 1)) / (1 - cfg.beta2)) =
      Real.sqrt (1 - cfg.beta2 ^ (k + 1)) / Real.sqrt (1 - cfg.beta2) :=
    Real.sqrt_div hb2k.le _
  have hden_pos : 0 < Real.sqrt (v (k + 1)) +
      cfg.eps * Real.sqrt ((1 - cfg.beta2 ^ (k + 1)) / (1 - cfg.beta2)) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (mul_pos hcfg.eps_pos (Real.sqrt_pos.mpr (div_pos hb2k hb2)))
  have hden_left : 0 < Real.sqrt ((1 - cfg.beta2) * v (k + 1) / (1 - cfg.beta2 ^ (k + 1))) +
      cfg.eps := by
    rw [hsqrt1]
    exact add_pos_of_nonneg_of_pos (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hcfg.eps_pos
  rw [hsqrt1]
  have hsqrt_pos : 0 < Real.sqrt ((1 - cfg.beta2 ^ (k + 1)) / (1 - cfg.beta2)) :=
    Real.sqrt_pos.mpr (div_pos hb2k hb2)
  have hsqrt_b2 : 0 < Real.sqrt (1 - cfg.beta2) := Real.sqrt_pos.mpr hb2
  have hleft_ne : Real.sqrt (v (k + 1)) / Real.sqrt ((1 - cfg.beta2 ^ (k + 1)) / (1 - cfg.beta2)) +
      cfg.eps ≠ 0 := by
    rw [← hsqrt1]; exact hden_left.ne'
  rw [hsqrt2] at hden_pos hsqrt_pos ⊢
  field_simp [hb1k.ne', hden_pos.ne', hleft_ne, hsqrt_b2.ne']

end Algorithms

end Papers.arxiv_2402_07114
