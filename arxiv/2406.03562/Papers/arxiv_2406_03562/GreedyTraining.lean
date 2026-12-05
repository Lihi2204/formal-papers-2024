module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hirsch, Federico Pichi, Jan S.
   Hesthaven, "Neural Empirical Interpolation Method for Nonlinear Model Reduction",
   arXiv:2406.03562, https://arxiv.org/abs/2406.03562, DOI: https://doi.org/10.1137/24m1681434.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03562.Orthogonalization
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Max

/-!
# Greedy Parameter Selection, Normal Equations, and Error Monotonicity

Weighted least-squares coefficient optimization, normal equations, closed-form coefficient
identities, offline greedy parameter selection without replacement, and monotonic error-decay
analysis of NEIM from Sections 3.1–3.4 of Hirsch, Pichi, and Hesthaven (`arXiv:2406.03562`),
proved under standard Lean axioms.

## Main declarations

- `neimSystemMatrix`, `neimSystemRhs`, `neimThetaLocalObj`, `neimThetaGlobalObj`,
  `isMin_neimThetaLocalObj_iff_normalEq`, `exists_neimThetaLocalObj_min`,
  `isMin_neimThetaLocalObj_iff_eq_inv_mulVec`.
- `isMin_neimThetaLocalObj_one_iff`, `neimStepOne_equalWeight_eq`,
  `neimSystemMatrix_eq_diagonal_of_pairwise_ortho`, `neimApprox_eq_of_pairwise_ortho`.
- `neimGreedySelectIdx`, `NeimIterate`, `neimTrainSteps`, `neimTrainSteps_selIdx_injective`.
- `neimTrainSteps_weightedSqError_le`, `neimWeightedSqError_antitone`,
  `neimWeightedSqError_antitoneOn_Ici_one`, `neimPointwiseError_antitone_of_kroneckerWeight`,
  `neimGeneralObj_antitone`, `neimWeightedSqError_le_of_frozen_prev`.

## Source correspondence

From `NEIM.tex` (`arXiv:2406.03562`):
- `\label{eq:theta1_optimization}` (`NEIM.tex:194-208`): `isMin_neimThetaLocalObj_one_iff`,
  `neimStepOne_equalWeight_eq`.
- `\label{alg:NEIM_initialization}`, `\label{alg:NEIM_full}`
  (`NEIM.tex:182-184`, `211-223`, `229-235`, `287-309`): `neimGreedySelectIdx`,
  `neimGreedySelectIdx_notMem`, `neimGreedySelectIdx_le`, `NeimIterate`, `neimTrainSteps`,
  `neimTrainSteps_selIdx_injective`.
- `\label{eq:theta_minimization_problem}`, `\label{eq:theta_system}` (`NEIM.tex:262-284`,
  `302`): `neimThetaLocalObj`, `neimThetaGlobalObj`,
  `isMin_neimThetaGlobalObj_iff_forall_local`, `neimSystemMatrix`, `neimSystemRhs`,
  `neimThetaLocalObj_stationarity_identity`, `isMin_neimThetaLocalObj_iff_normalEq`,
  `exists_neimThetaLocalObj_min`, `isMin_neimThetaLocalObj_iff_eq_inv_mulVec`.
- Remark 3 (`NEIM.tex:314-328`): `neimSystemMatrix_eq_diagonal_of_pairwise_ortho`,
  `isMin_neimThetaLocalObj_iff_of_pairwise_ortho`, `neimApprox_eq_of_pairwise_ortho`.
- Proposition 1, `\label{prop:error-nonincreasing}` (`NEIM.tex:344-369`), and Remarks 4–5
  (`NEIM.tex:370-387`): `neimWeightedSqError_antitone`,
  `neimWeightedSqError_antitoneOn_Ici_one`, `neimTrainSteps_weightedSqError_le`,
  `neimPointwiseError_antitone_of_kroneckerWeight`, `neimGeneralObj`,
  `neimGeneralObj_antitone`, `neimWeightedSqError_le_of_frozen_prev`,
  `isMin_frozen_prev_iff_eq_quotient`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2406_03562

open scoped InnerProductSpace
open Matrix
local notation "Euclid " d:max => EuclideanSpace ℝ (Fin d)

variable {n r m j : ℕ} {P : Type*} (U : Matrix (Fin n) (Fin r) ℝ)
  (N : Euclid n → P → Euclid n) (w_e : P → P → ℝ) (μs : Fin m → P) (vs : Fin m → Euclid n)

/-! ### Weighted Least-Squares Objective and Normal Equations -/

/-- Normal-equation Gram matrix with `(k, ℓ)` entry `∑ i, w_e(μ_i; μ) ⟪M_k ṽ_i, M_ℓ ṽ_i⟫`. -/
noncomputable def neimSystemMatrix (vTildes : Fin m → Euclid r)
    (M : Fin j → Euclid r → Euclid r) (μ : P) : Matrix (Fin j) (Fin j) ℝ :=
  fun k ℓ ↦ ∑ i : Fin m, w_e (μs i) μ * ⟪M k (vTildes i), M ℓ (vTildes i)⟫_ℝ
lemma neimSystemMatrix_def (vTildes : Fin m → Euclid r) (M : Fin j → Euclid r → Euclid r)
    (μ : P) : neimSystemMatrix w_e μs vTildes M μ =
      fun k ℓ ↦ ∑ i : Fin m, w_e (μs i) μ * ⟪M k (vTildes i), M ℓ (vTildes i)⟫_ℝ := by rfl
@[simp, grind =] lemma neimSystemMatrix_apply (vTildes : Fin m → Euclid r)
    (M : Fin j → Euclid r → Euclid r) (μ : P) (k ℓ : Fin j) :
    neimSystemMatrix w_e μs vTildes M μ k ℓ =
      ∑ i : Fin m, w_e (μs i) μ * ⟪M k (vTildes i), M ℓ (vTildes i)⟫_ℝ := by rfl
/-- Symmetry of the normal-equation Gram matrix `neimSystemMatrix`. -/
theorem neimSystemMatrix_isSymm (vTildes : Fin m → Euclid r) (M : Fin j → Euclid r → Euclid r)
    (μ : P) : (neimSystemMatrix w_e μs vTildes M μ).IsSymm := by
  ext k ℓ; simp [Matrix.transpose_apply, real_inner_comm]
/-- Diagonalization of `neimSystemMatrix` under pointwise mode orthogonality. -/
theorem neimSystemMatrix_eq_diagonal_of_pairwise_ortho (vTildes : Fin m → Euclid r)
    (M : Fin j → Euclid r → Euclid r) (μ : P)
    (horth : ∀ i, Pairwise fun k ℓ ↦ ⟪M k (vTildes i), M ℓ (vTildes i)⟫_ℝ = 0) :
    neimSystemMatrix w_e μs vTildes M μ =
      Matrix.diagonal (fun k ↦ ∑ i, w_e (μs i) μ * ‖M k (vTildes i)‖ ^ 2) := by
  ext k ℓ; by_cases hkℓ : k = ℓ
  · subst hkℓ; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ hkℓ, horth _ hkℓ]
private lemma isMin_weighted_one_dim_lsq {w : Fin m → ℝ} (res mVec : Fin m → Euclid r)
    (hpos : 0 < ∑ i, w i * ‖mVec i‖ ^ 2) (c₀ : ℝ) :
    (∀ c : ℝ, ∑ i, w i * ‖res i - c₀ • mVec i‖ ^ 2 ≤ ∑ i, w i * ‖res i - c • mVec i‖ ^ 2) ↔
      c₀ = (∑ i, w i * ⟪mVec i, res i⟫_ℝ) / (∑ i, w i * ‖mVec i‖ ^ 2) := by
  set A := ∑ i, w i * ‖mVec i‖ ^ 2; set B := ∑ i, w i * ⟪mVec i, res i⟫_ℝ
  have hdiff (c₁ c₂ : ℝ) : ∑ i, w i * ‖res i - c₂ • mVec i‖ ^ 2 -
      ∑ i, w i * ‖res i - c₁ • mVec i‖ ^ 2 = (c₂ - c₁) * ((c₂ + c₁) * A - 2 * B) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs, real_inner_comm (res i) (mVec i)]; ring
  refine ⟨fun h ↦ ?_, fun hc₀ c ↦ ?_⟩
  · have hspec := sub_nonneg.mpr (h (B / A))
    rw [hdiff, show (B / A - c₀) * ((B / A + c₀) * A - 2 * B) = -((c₀ - B / A) ^ 2 * A) by
      field_simp [hpos.ne']; ring] at hspec
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c₀ - B / A)]))
  · rw [← sub_nonneg, hdiff, hc₀, show (c - B / A) * ((c + B / A) * A - 2 * B) =
      (c - B / A) ^ 2 * A by field_simp [hpos.ne']; ring]
    exact mul_nonneg (sq_nonneg _) hpos.le

section WithModes
variable (M : Fin j → Euclid r → Euclid r)

/-- Local weighted least-squares objective at parameter `μ` over `θ ∈ ℝ^j`. -/
noncomputable def neimThetaLocalObj (μ : P) (θ : Fin j → ℝ) : ℝ :=
  ∑ i : Fin m, w_e (μs i) μ *
    ‖projNonlin U N (vs i) μ - ∑ ℓ : Fin j, θ ℓ • M ℓ (podProj U (vs i))‖ ^ 2
lemma neimThetaLocalObj_def (μ : P) (θ : Fin j → ℝ) : neimThetaLocalObj U N w_e μs vs M μ θ =
    ∑ i : Fin m, w_e (μs i) μ *
      ‖projNonlin U N (vs i) μ - ∑ ℓ : Fin j, θ ℓ • M ℓ (podProj U (vs i))‖ ^ 2 := by rfl
/-- Agreement between `neimThetaLocalObj` at `θ μ` and `neimWeightedSqError` of `neimApprox`. -/
theorem neimThetaLocalObj_eq_neimWeightedSqError (θ : P → Fin j → ℝ) (μ : P) :
    neimThetaLocalObj U N w_e μs vs M μ (θ μ) =
      neimWeightedSqError U N w_e μs vs (neimApprox θ M) μ := by
  simp [neimThetaLocalObj_def, neimWeightedSqError_def, neimPointwiseError_def, neimApprox_def]
/-- Global weighted least-squares objective summed across the training parameter sample `μs`. -/
noncomputable def neimThetaGlobalObj (θ : P → Fin j → ℝ) : ℝ :=
  ∑ k : Fin m, neimThetaLocalObj U N w_e μs vs M (μs k) (θ (μs k))
lemma neimThetaGlobalObj_def (θ : P → Fin j → ℝ) : neimThetaGlobalObj U N w_e μs vs M θ =
    ∑ k : Fin m, neimThetaLocalObj U N w_e μs vs M (μs k) (θ (μs k)) := by rfl
/-- Equivalence of pointwise and global `θ`-minimization when `μs` is injective. -/
theorem isMin_neimThetaGlobalObj_iff_forall_local (hμs : Function.Injective μs)
    (θ : P → Fin j → ℝ) : (∀ η, neimThetaGlobalObj U N w_e μs vs M θ ≤
      neimThetaGlobalObj U N w_e μs vs M η) ↔ ∀ (k : Fin m) (c : Fin j → ℝ),
        neimThetaLocalObj U N w_e μs vs M (μs k) (θ (μs k)) ≤
          neimThetaLocalObj U N w_e μs vs M (μs k) c := by
  classical
  refine ⟨fun hglob k c ↦ ?_, fun hloc η ↦ Finset.sum_le_sum fun k _ ↦ hloc k (η (μs k))⟩
  let η : P → Fin j → ℝ := Function.update θ (μs k) c; have hle := hglob η
  rw [neimThetaGlobalObj_def, neimThetaGlobalObj_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hle
  have hrest : ∑ a ∈ Finset.univ.erase k, neimThetaLocalObj U N w_e μs vs M (μs a) (η (μs a)) =
      ∑ a ∈ Finset.univ.erase k, neimThetaLocalObj U N w_e μs vs M (μs a) (θ (μs a)) :=
    Finset.sum_congr rfl fun a ha ↦ by
      simp [η, Function.update_of_ne (hμs.ne (Finset.ne_of_mem_erase ha))]
  rw [hrest] at hle; dsimp only [η] at hle; rw [Function.update_self] at hle; linarith
/-- Right-hand side vector `b(μ)` of the normal-equation system. -/
noncomputable def neimSystemRhs (μ : P) : Fin j → ℝ :=
  fun k ↦ ∑ i : Fin m, w_e (μs i) μ * ⟪M k (podProj U (vs i)), projNonlin U N (vs i) μ⟫_ℝ
lemma neimSystemRhs_def (μ : P) : neimSystemRhs U N w_e μs vs M μ = fun k ↦ ∑ i : Fin m,
    w_e (μs i) μ * ⟪M k (podProj U (vs i)), projNonlin U N (vs i) μ⟫_ℝ := by rfl
@[simp, grind =] lemma neimSystemRhs_apply (μ : P) (k : Fin j) :
    neimSystemRhs U N w_e μs vs M μ k =
      ∑ i : Fin m, w_e (μs i) μ * ⟪M k (podProj U (vs i)), projNonlin U N (vs i) μ⟫_ℝ := by rfl
/-- Partial-derivative stationarity identity for `neimThetaLocalObj`. -/
theorem neimThetaLocalObj_stationarity_identity (μ : P) (θ : Fin j → ℝ) (k : Fin j) :
    -2 * ∑ i : Fin m, w_e (μs i) μ * ⟪M k (podProj U (vs i)),
        projNonlin U N (vs i) μ - ∑ ℓ : Fin j, θ ℓ • M ℓ (podProj U (vs i))⟫_ℝ =
      2 * ((neimSystemMatrix w_e μs (fun i ↦ podProj U (vs i)) M μ *ᵥ θ) k -
        neimSystemRhs U N w_e μs vs M μ k) := by
  have hsum : ∑ i, w_e (μs i) μ * ⟪M k (podProj U (vs i)),
        projNonlin U N (vs i) μ - ∑ ℓ, θ ℓ • M ℓ (podProj U (vs i))⟫_ℝ =
      neimSystemRhs U N w_e μs vs M μ k -
        (neimSystemMatrix w_e μs (fun i ↦ podProj U (vs i)) M μ *ᵥ θ) k := by
    simp only [inner_sub_right, inner_sum, real_inner_smul_right, mul_sub,
      Finset.sum_sub_distrib, neimSystemRhs_apply, Matrix.mulVec, dotProduct,
      neimSystemMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hsum]; ring
/-- Exact second-order Taylor expansion of `neimThetaLocalObj` under perturbation `θ + δ`. -/
theorem neimThetaLocalObj_add (μ : P) (θ δ : Fin j → ℝ) :
    neimThetaLocalObj U N w_e μs vs M μ (θ + δ) = neimThetaLocalObj U N w_e μs vs M μ θ +
      2 * (δ ⬝ᵥ (neimSystemMatrix w_e μs (fun i ↦ podProj U (vs i)) M μ *ᵥ θ -
        neimSystemRhs U N w_e μs vs M μ)) +
      ∑ i : Fin m, w_e (μs i) μ * ‖∑ ℓ : Fin j, δ ℓ • M ℓ (podProj U (vs i))‖ ^ 2 := by
  let vT (i : Fin m) := podProj U (vs i)
  let rVec (i : Fin m) := projNonlin U N (vs i) μ - ∑ ℓ : Fin j, θ ℓ • M ℓ (vT i)
  let dVec (i : Fin m) := ∑ ℓ : Fin j, δ ℓ • M ℓ (vT i)
  have hterm (i : Fin m) : w_e (μs i) μ *
        ‖projNonlin U N (vs i) μ - ∑ ℓ : Fin j, (θ + δ) ℓ • M ℓ (vT i)‖ ^ 2 =
      w_e (μs i) μ * ‖rVec i‖ ^ 2 + (-2 * ∑ k : Fin j, δ k * (w_e (μs i) μ *
        ⟪M k (vT i), rVec i⟫_ℝ)) + w_e (μs i) μ * ‖dVec i‖ ^ 2 := by
    have hsub : projNonlin U N (vs i) μ - ∑ ℓ, (θ + δ) ℓ • M ℓ (vT i) = rVec i - dVec i := by
      simp [rVec, dVec, Pi.add_apply, add_smul, Finset.sum_add_distrib, sub_sub]
    rw [hsub, norm_sub_sq_real, mul_add, mul_sub, sub_eq_add_neg]; congr 1; congr 1
    simp only [dVec, inner_sum, real_inner_smul_right, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm _ (M k _)]; ring
  rw [neimThetaLocalObj_def, neimThetaLocalObj_def]
  simp_rw [show ∀ i, podProj U (vs i) = vT i from fun _ ↦ rfl, hterm, Finset.sum_add_distrib]
  congr 1; congr 1; simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, show -2 * (δ k * ∑ i, w_e (μs i) μ * ⟪M k (vT i), rVec i⟫_ℝ) =
      δ k * (-2 * ∑ i, w_e (μs i) μ * ⟪M k (vT i), rVec i⟫_ℝ) by ring,
    neimThetaLocalObj_stationarity_identity U N w_e μs vs M μ θ k, Pi.sub_apply]; ring
/-- Normal-equation characterization of global minimizers of `neimThetaLocalObj` (`w_e ≥ 0`). -/
theorem isMin_neimThetaLocalObj_iff_normalEq {μ : P} (hw : ∀ i, 0 ≤ w_e (μs i) μ)
    (θ : Fin j → ℝ) : (∀ η, neimThetaLocalObj U N w_e μs vs M μ θ ≤
      neimThetaLocalObj U N w_e μs vs M μ η) ↔
    neimSystemMatrix w_e μs (fun i ↦ podProj U (vs i)) M μ *ᵥ θ =
      neimSystemRhs U N w_e μs vs M μ := by
  refine ⟨fun hmin ↦ ?_, fun hnorm η ↦ ?_⟩
  · set g := neimSystemMatrix w_e μs (fun i ↦ podProj U (vs i)) M μ *ᵥ θ -
      neimSystemRhs U N w_e μs vs M μ
    set Q : ℝ := ∑ i, w_e (μs i) μ * ‖∑ ℓ, g ℓ • M ℓ (podProj U (vs i))‖ ^ 2
    have hQ1 : 0 < Q + 1 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hw i)
        (sq_nonneg ‖∑ ℓ, g ℓ • M ℓ (podProj U (vs i))‖)]
    set S : ℝ := g ⬝ᵥ g; let t : ℝ := S / (Q + 1); have hstep := hmin (θ + (-t) • g)
    have hquad : ∑ i, w_e (μs i) μ * ‖∑ ℓ, ((-t) • g) ℓ • M ℓ (podProj U (vs i))‖ ^ 2 =
        t ^ 2 * Q := by
      simp only [Q, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [neimThetaLocalObj_add, show ((-t) • g) ⬝ᵥ g = -t * S by simp [S, smul_dotProduct],
      hquad] at hstep
    have hmul := mul_nonneg (show 0 ≤ -2 * t * S + t ^ 2 * Q by linarith) (sq_nonneg (Q + 1))
    rw [show (-2 * t * S + t ^ 2 * Q) * (Q + 1) ^ 2 = -(S ^ 2 * (Q + 2)) by
      dsimp only [t]; field_simp [hQ1.ne']; ring] at hmul
    have hS0 : S = 0 := by nlinarith
    ext k; exact sub_eq_zero.mp (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ mul_self_nonneg (g a))).mp hS0 k (Finset.mem_univ k)))
  · rw [show η = θ + (η - θ) by abel, neimThetaLocalObj_add, hnorm, sub_self, dotProduct_zero]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hw i) (sq_nonneg ‖∑ ℓ, (η - θ) ℓ • M ℓ (podProj U (vs i))‖)]
/-- Unconditional existence of a global minimizer of `neimThetaLocalObj` under `w_e ≥ 0`. -/
theorem exists_neimThetaLocalObj_min (μ : P) (hw : ∀ i, 0 ≤ w_e (μs i) μ) :
    ∃ θ : Fin j → ℝ, ∀ η,
      neimThetaLocalObj U N w_e μs vs M μ θ ≤ neimThetaLocalObj U N w_e μs vs M μ η := by
  let φ : Fin j → PiLp 2 (fun _ : Fin m ↦ Euclid r) := fun ℓ ↦
    WithLp.toLp 2 (fun i ↦ Real.sqrt (w_e (μs i) μ) • M ℓ (podProj U (vs i)))
  let y : PiLp 2 (fun _ : Fin m ↦ Euclid r) :=
    WithLp.toLp 2 (fun i ↦ Real.sqrt (w_e (μs i) μ) • projNonlin U N (vs i) μ)
  have hobj (η : Fin j → ℝ) :
      neimThetaLocalObj U N w_e μs vs M μ η = ‖y - ∑ ℓ, η ℓ • φ ℓ‖ ^ 2 := by
    rw [neimThetaLocalObj_def, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvec : (y - ∑ ℓ, η ℓ • φ ℓ) i = Real.sqrt (w_e (μs i) μ) •
        (projNonlin U N (vs i) μ - ∑ ℓ, η ℓ • M ℓ (podProj U (vs i))) := by
      simp only [PiLp.sub_apply, y, φ, smul_sub, Finset.smul_sum]; congr 1
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun ℓ _ ↦ smul_comm (η ℓ) _ _
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hw i)]
  let K := Submodule.span ℝ (Set.range φ); let p := K.starProjection y
  have hp_mem : p ∈ K := Submodule.starProjection_apply_mem K y
  obtain ⟨θ, hθ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp_mem
  refine ⟨θ, fun η ↦ ?_⟩; rw [hobj θ, hobj η, hθ]; let x := ∑ ℓ, η ℓ • φ ℓ
  have hx_mem : x ∈ K := sum_mem fun ℓ _ ↦ K.smul_mem (η ℓ) (Submodule.subset_span ⟨ℓ, rfl⟩)
  have horth := Submodule.starProjection_inner_eq_zero y (p - x) (K.sub_mem hp_mem hx_mem)
  change ‖y - p‖ ^ 2 ≤ ‖y - x‖ ^ 2
  rw [show y - x = (y - p) + (p - x) by abel, norm_add_sq_real, horth]
  nlinarith [sq_nonneg ‖p - x‖]
/-- Unique matrix-inverse minimizer formula when `neimSystemMatrix` is nonsingular. -/
theorem isMin_neimThetaLocalObj_iff_eq_inv_mulVec {μ : P} (hw : ∀ i, 0 ≤ w_e (μs i) μ)
    (hA : IsUnit (neimSystemMatrix w_e μs (fun i ↦ podProj U (vs i)) M μ)) (θ : Fin j → ℝ) :
    (∀ η, neimThetaLocalObj U N w_e μs vs M μ θ ≤ neimThetaLocalObj U N w_e μs vs M μ η) ↔
      θ = (neimSystemMatrix w_e μs (fun i ↦ podProj U (vs i)) M μ)⁻¹ *ᵥ
        neimSystemRhs U N w_e μs vs M μ := by
  rw [isMin_neimThetaLocalObj_iff_normalEq U N w_e μs vs M hw θ]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec],
    fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
/-- Closed-form optimal coefficients under pointwise mode orthogonality. -/
theorem isMin_neimThetaLocalObj_iff_of_pairwise_ortho {μ : P} (hw : ∀ i, 0 ≤ w_e (μs i) μ)
    (horth : ∀ i, Pairwise fun k ℓ ↦ ⟪M k (podProj U (vs i)), M ℓ (podProj U (vs i))⟫_ℝ = 0)
    (hpos : ∀ k, 0 < ∑ i, w_e (μs i) μ * ‖M k (podProj U (vs i))‖ ^ 2) (θ : Fin j → ℝ) :
    (∀ η, neimThetaLocalObj U N w_e μs vs M μ θ ≤ neimThetaLocalObj U N w_e μs vs M μ η) ↔
      ∀ k, θ k = (∑ i, w_e (μs i) μ * ⟪M k (podProj U (vs i)), projNonlin U N (vs i) μ⟫_ℝ) /
        (∑ i, w_e (μs i) μ * ‖M k (podProj U (vs i))‖ ^ 2) := by
  rw [isMin_neimThetaLocalObj_iff_normalEq U N w_e μs vs M hw θ,
    neimSystemMatrix_eq_diagonal_of_pairwise_ortho w_e μs (fun i ↦ podProj U (vs i)) M μ horth,
    funext_iff]
  exact forall_congr' fun k ↦ by
    rw [mulVec_diagonal, neimSystemRhs_apply, mul_comm, eq_div_iff (hpos k).ne']
/-- Projection-sum formula for `neimApprox θ M` under pointwise mode orthogonality. -/
theorem neimApprox_eq_of_pairwise_ortho {θ : P → Fin j → ℝ} {μ : P}
    (hw : ∀ i, 0 ≤ w_e (μs i) μ)
    (horth : ∀ i, Pairwise fun k ℓ ↦ ⟪M k (podProj U (vs i)), M ℓ (podProj U (vs i))⟫_ℝ = 0)
    (hpos : ∀ k, 0 < ∑ i, w_e (μs i) μ * ‖M k (podProj U (vs i))‖ ^ 2)
    (hMin : ∀ η, neimThetaLocalObj U N w_e μs vs M μ (θ μ) ≤
      neimThetaLocalObj U N w_e μs vs M μ η) (vTilde : Euclid r) :
    neimApprox θ M vTilde μ = ∑ k,
      ((∑ i, w_e (μs i) μ * ⟪M k (podProj U (vs i)), projNonlin U N (vs i) μ⟫_ℝ) /
        (∑ i, w_e (μs i) μ * ‖M k (podProj U (vs i))‖ ^ 2)) • M k vTilde := by
  have hθ := (isMin_neimThetaLocalObj_iff_of_pairwise_ortho U N w_e μs vs M hw horth hpos
    (θ μ)).mp hMin
  rw [neimApprox_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hθ k]
private lemma neimThetaLocalObj_snoc_zero (M_new : Euclid r → Euclid r) (μ : P)
    (c : Fin j → ℝ) : neimThetaLocalObj U N w_e μs vs (Fin.snoc M M_new) μ (Fin.snoc c 0) =
      neimThetaLocalObj U N w_e μs vs M μ c := by
  simp [neimThetaLocalObj_def, Fin.sum_univ_castSucc]
private lemma neimWeightedSqError_snoc_le (M_new : Euclid r → Euclid r)
    (θ_prev : P → Fin j → ℝ) (θ_next : P → Fin (j + 1) → ℝ) {μ : P}
    (hMin : ∀ η, neimThetaLocalObj U N w_e μs vs (Fin.snoc M M_new) μ (θ_next μ) ≤
      neimThetaLocalObj U N w_e μs vs (Fin.snoc M M_new) μ η) :
    neimWeightedSqError U N w_e μs vs (neimApprox θ_next (Fin.snoc M M_new)) μ ≤
      neimWeightedSqError U N w_e μs vs (neimApprox θ_prev M) μ := by
  rw [← neimThetaLocalObj_eq_neimWeightedSqError, ← neimThetaLocalObj_eq_neimWeightedSqError]
  exact (hMin (Fin.snoc (θ_prev μ) 0)).trans_eq
    (neimThetaLocalObj_snoc_zero U N w_e μs vs M M_new μ (θ_prev μ))
/-- Freezing `θ_prev` and optimizing `θ_new μ` keeps `neimWeightedSqError` nonincreasing. -/
theorem neimWeightedSqError_le_of_frozen_prev (M_new : Euclid r → Euclid r)
    (θ_prev : P → Fin j → ℝ) (θ_new : P → ℝ) {μ : P}
    (hMin : ∀ c, neimThetaLocalObj U N w_e μs vs (Fin.snoc M M_new) μ
        (Fin.snoc (θ_prev μ) (θ_new μ)) ≤
      neimThetaLocalObj U N w_e μs vs (Fin.snoc M M_new) μ (Fin.snoc (θ_prev μ) c)) :
    neimWeightedSqError U N w_e μs vs
        (neimApprox (fun μ' ↦ Fin.snoc (θ_prev μ') (θ_new μ')) (Fin.snoc M M_new)) μ ≤
      neimWeightedSqError U N w_e μs vs (neimApprox θ_prev M) μ := by
  rw [← neimThetaLocalObj_eq_neimWeightedSqError, ← neimThetaLocalObj_eq_neimWeightedSqError]
  exact (hMin 0).trans_eq (neimThetaLocalObj_snoc_zero U N w_e μs vs M M_new μ (θ_prev μ))
/-- Closed-form optimal scalar coefficient `c₀` when holding `θ_prev` fixed along `M_new`. -/
theorem isMin_frozen_prev_iff_eq_quotient (M_new : Euclid r → Euclid r)
    (θ_prev : P → Fin j → ℝ) {μ : P}
    (hpos : 0 < ∑ i, w_e (μs i) μ * ‖M_new (podProj U (vs i))‖ ^ 2) (c₀ : ℝ) :
    (∀ c, neimThetaLocalObj U N w_e μs vs (Fin.snoc M M_new) μ (Fin.snoc (θ_prev μ) c₀) ≤
        neimThetaLocalObj U N w_e μs vs (Fin.snoc M M_new) μ (Fin.snoc (θ_prev μ) c)) ↔
      c₀ = (∑ i, w_e (μs i) μ * ⟪M_new (podProj U (vs i)),
          projNonlin U N (vs i) μ - neimApprox θ_prev M (podProj U (vs i)) μ⟫_ℝ) /
        (∑ i, w_e (μs i) μ * ‖M_new (podProj U (vs i))‖ ^ 2) := by
  have hrew (c : ℝ) : neimThetaLocalObj U N w_e μs vs (Fin.snoc M M_new) μ
      (Fin.snoc (θ_prev μ) c) = ∑ i, w_e (μs i) μ *
        ‖(projNonlin U N (vs i) μ - neimApprox θ_prev M (podProj U (vs i)) μ) -
          c • M_new (podProj U (vs i))‖ ^ 2 := by
    simp [neimThetaLocalObj_def, neimApprox_def, Fin.sum_univ_castSucc, sub_sub]
  simp_rw [hrew]
  exact isMin_weighted_one_dim_lsq (fun i ↦ projNonlin U N (vs i) μ -
    neimApprox θ_prev M (podProj U (vs i)) μ) (fun i ↦ M_new (podProj U (vs i))) hpos c₀
end WithModes

/-! ### First-Step Closed Form, Greedy Selection, and Error Monotonicity -/

/-- Closed-form optimality for the single-mode (`j = 1`) weighted least-squares step. -/
theorem isMin_neimThetaLocalObj_one_iff (M₁ : Euclid r → Euclid r) {μ : P}
    (hpos : 0 < ∑ i, w_e (μs i) μ * ‖M₁ (podProj U (vs i))‖ ^ 2) (θ : Fin 1 → ℝ) :
    (∀ η, neimThetaLocalObj U N w_e μs vs (fun _ : Fin 1 ↦ M₁) μ θ ≤
        neimThetaLocalObj U N w_e μs vs (fun _ : Fin 1 ↦ M₁) μ η) ↔
      θ 0 = (∑ i, w_e (μs i) μ * ⟪M₁ (podProj U (vs i)), projNonlin U N (vs i) μ⟫_ℝ) /
        (∑ i, w_e (μs i) μ * ‖M₁ (podProj U (vs i))‖ ^ 2) := by
  rw [← isMin_weighted_one_dim_lsq (fun i ↦ projNonlin U N (vs i) μ)
    (fun i ↦ M₁ (podProj U (vs i))) hpos (θ 0)]
  exact ⟨fun h c ↦ by simpa [neimThetaLocalObj_def] using h (fun _ ↦ c),
    fun h η ↦ by simpa [neimThetaLocalObj_def] using h (η 0)⟩
/-- Equal-weight exact-fit identity giving the sample mean `(1 / m) ∑ i, ‖Uᵀ N(v_i; μ₁)‖₂`. -/
theorem neimStepOne_equalWeight_eq [NeZero m] {M₁ : Euclid r → Euclid r} {μ₁ : P} {C : ℝ}
    (hC : C ≠ 0) (hw : ∀ i, w_e (μs i) μ₁ = C) (hnz : ∀ i, projNonlin U N (vs i) μ₁ ≠ 0)
    (hM₁ : ∀ i, M₁ (podProj U (vs i)) = neimGramSchmidt (projNonlin U N (vs i) μ₁) Fin.elim0) :
    (∑ i, w_e (μs i) μ₁ * ⟪M₁ (podProj U (vs i)), projNonlin U N (vs i) μ₁⟫_ℝ) /
      (∑ i, w_e (μs i) μ₁ * ‖M₁ (podProj U (vs i))‖ ^ 2) =
      (1 / (m : ℝ)) * ∑ i, ‖projNonlin U N (vs i) μ₁‖ := by
  have hnum (i : Fin m) : w_e (μs i) μ₁ * ⟪M₁ (podProj U (vs i)), projNonlin U N (vs i) μ₁⟫_ℝ =
      C * ‖projNonlin U N (vs i) μ₁‖ := by
    rw [hw i, hM₁ i, neimGramSchmidt_zero, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr (hnz i)]
  have hden (i : Fin m) : w_e (μs i) μ₁ * ‖M₁ (podProj U (vs i))‖ ^ 2 = C := by
    have hu : neimGramSchmidtUnnorm (projNonlin U N (vs i) μ₁) Fin.elim0 ≠ 0 := by
      simpa using hnz i
    rw [hw i, hM₁ i, norm_neimGramSchmidt hu, one_pow, mul_one]
  simp_rw [hnum, hden, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hC, (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m : ℝ) ≠ 0)]
private lemma sdiff_univ_nonempty (used : Finset (Fin m)) (hcard : used.card < m) :
    (Finset.univ \ used).Nonempty := by
  rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_fin]
  omega
private lemma greedyMax_aux (approx : Euclid r → P → Euclid r) (used : Finset (Fin m))
    (hcard : used.card < m) : ∃ i ∈ Finset.univ \ used, ∀ a ∈ Finset.univ \ used,
      neimWeightedSqError U N w_e μs vs approx (μs a) ≤
        neimWeightedSqError U N w_e μs vs approx (μs i) :=
  Finset.exists_max_image (Finset.univ \ used)
    (fun i ↦ neimWeightedSqError U N w_e μs vs approx (μs i)) (sdiff_univ_nonempty used hcard)
/-- Greedy parameter-sample index selection without replacement over `Finset.univ \ used`. -/
noncomputable def neimGreedySelectIdx (approx : Euclid r → P → Euclid r)
    (used : Finset (Fin m)) (hcard : used.card < m) : Fin m :=
  (greedyMax_aux U N w_e μs vs approx used hcard).choose
/-- The greedily selected parameter index does not belong to `used`. -/
theorem neimGreedySelectIdx_notMem (approx : Euclid r → P → Euclid r) (used : Finset (Fin m))
    (hcard : used.card < m) : neimGreedySelectIdx U N w_e μs vs approx used hcard ∉ used :=
  (Finset.mem_sdiff.mp (greedyMax_aux U N w_e μs vs approx used hcard).choose_spec.1).2
/-- The greedily selected index maximizes `neimWeightedSqError` across unselected indices. -/
theorem neimGreedySelectIdx_le (approx : Euclid r → P → Euclid r) (used : Finset (Fin m))
    (hcard : used.card < m) {i : Fin m} (hi : i ∉ used) :
    neimWeightedSqError U N w_e μs vs approx (μs i) ≤ neimWeightedSqError U N w_e μs vs approx
      (μs (neimGreedySelectIdx U N w_e μs vs approx used hcard)) :=
  (greedyMax_aux U N w_e μs vs approx used hcard).choose_spec.2 i
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)

/-- State of the offline greedy NEIM training procedure after `j` iterations. -/
structure NeimIterate (r m j : ℕ) (P : Type*) where
  /-- Selected parameter-sample indices in greedy selection order. -/
  selIdx : Fin j → Fin m
  /-- Fitted reduced-space mode maps `M_1, …, M_j : ℝ^r → ℝ^r`. -/
  modes : Fin j → Euclid r → Euclid r
  /-- Optimal expansion coefficient map `θ^{(j)} : P → Fin j → ℝ`. -/
  θ : P → Fin j → ℝ
/-- NEIM expansion `neimApprox st.θ st.modes` associated with an offline iterate `st`. -/
noncomputable def NeimIterate.approx (st : NeimIterate r m j P) : Euclid r → P → Euclid r :=
  neimApprox st.θ st.modes
lemma NeimIterate.approx_def (st : NeimIterate r m j P) :
    st.approx = neimApprox st.θ st.modes := by rfl
private lemma card_image_selIdx_lt (st : NeimIterate r m j P) (hj : j + 1 ≤ m) :
    (Finset.univ.image st.selIdx).card < m := by
  have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin j))) (f := st.selIdx)
  simp only [Finset.card_fin] at hle; omega

section TrainSteps
variable (hw : ∀ (i : Fin m) (μ : P), 0 ≤ w_e (μs i) μ)
  (fitMode : P → (Fin m → Euclid r) → (Euclid r → Euclid r))

/-- Iterative `j`-step offline greedy NEIM training builder (`j ≤ m`). -/
noncomputable def neimTrainSteps : (j : ℕ) → j ≤ m → NeimIterate r m j P
  | 0, _ => { selIdx := Fin.elim0, modes := Fin.elim0, θ := fun _ ↦ Fin.elim0 }
  | j + 1, hj =>
    let prev := neimTrainSteps j (Nat.le_of_succ_le hj)
    let idxNew := neimGreedySelectIdx U N w_e μs vs prev.approx
      (Finset.univ.image prev.selIdx) (card_image_selIdx_lt prev hj)
    let targets (i : Fin m) := neimGramSchmidt (projNonlin U N (vs i) (μs idxNew))
      (fun k ↦ prev.modes k (podProj U (vs i)))
    let modes' := Fin.snoc prev.modes (fitMode (μs idxNew) targets)
    { selIdx := Fin.snoc prev.selIdx idxNew, modes := modes'
      θ := fun μ ↦ (exists_neimThetaLocalObj_min U N w_e μs vs modes' μ (hw · μ)).choose }
/-- Greedy selection without replacement ensures injective `selIdx` in `neimTrainSteps`. -/
theorem neimTrainSteps_selIdx_injective : ∀ (j : ℕ) (hj : j ≤ m),
    Function.Injective (neimTrainSteps U N w_e μs vs hw fitMode j hj).selIdx
  | 0, _ => fun a ↦ Fin.elim0 a
  | j + 1, hj => by
    set prev := neimTrainSteps U N w_e μs vs hw fitMode j (Nat.le_of_succ_le hj)
    have ih := neimTrainSteps_selIdx_injective j (Nat.le_of_succ_le hj)
    set used := Finset.univ.image prev.selIdx; have hc := card_image_selIdx_lt prev hj
    set idxNew := neimGreedySelectIdx U N w_e μs vs prev.approx used hc
    have hne (a : Fin j) (heq : prev.selIdx a = idxNew) : False := by
      have hm := Finset.mem_image_of_mem prev.selIdx (Finset.mem_univ a)
      rw [heq] at hm; exact neimGreedySelectIdx_notMem U N w_e μs vs prev.approx used hc hm
    change Function.Injective (Fin.snoc prev.selIdx idxNew); intro a b
    refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b <;>
      intro hab
    · rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact (hne b₀ hab.symm).elim
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact (hne a₀ hab).elim
    · simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (ih hab)
/-- At every step `j ≤ m`, `(neimTrainSteps ...).θ μ` minimizes `neimThetaLocalObj`. -/
theorem neimTrainSteps_θ_isMin : ∀ (j : ℕ) (hj : j ≤ m) (μ : P) (η : Fin j → ℝ),
    neimThetaLocalObj U N w_e μs vs (neimTrainSteps U N w_e μs vs hw fitMode j hj).modes μ
        ((neimTrainSteps U N w_e μs vs hw fitMode j hj).θ μ) ≤
      neimThetaLocalObj U N w_e μs vs (neimTrainSteps U N w_e μs vs hw fitMode j hj).modes μ η
  | 0, h0, μ, η => by
    rw [Subsingleton.elim ((neimTrainSteps U N w_e μs vs hw fitMode 0 h0).θ μ) η]
  | j + 1, hj, μ, η => (exists_neimThetaLocalObj_min U N w_e μs vs
      (neimTrainSteps U N w_e μs vs hw fitMode (j + 1) hj).modes μ (hw · μ)).choose_spec η
/-- Monotonicity of `neimWeightedSqError` along the offline greedy iterates `neimTrainSteps`. -/
theorem neimTrainSteps_weightedSqError_le (μ : P) {j₁ j₂ : ℕ} (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ m) :
    neimWeightedSqError U N w_e μs vs
        (neimTrainSteps U N w_e μs vs hw fitMode j₂ hj₂).approx μ ≤
      neimWeightedSqError U N w_e μs vs
        (neimTrainSteps U N w_e μs vs hw fitMode j₁ (hj₁₂.trans hj₂)).approx μ := by
  induction hj₁₂ with
  | refl => exact le_rfl
  | @step k hk ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hj₂
    let st := neimTrainSteps U N w_e μs vs hw fitMode
    exact (neimWeightedSqError_snoc_le U N w_e μs vs (st k hk_le).modes _ (st k hk_le).θ
      (st (k + 1) hj₂).θ (neimTrainSteps_θ_isMin U N w_e μs vs hw fitMode (k + 1) hj₂ μ)).trans
      (ih hk_le)
end TrainSteps

section SeqMonotone
variable (M_seq : ℕ → Euclid r → Euclid r) (θ_seq : (j : ℕ) → P → Fin j → ℝ)

/-- Quadrature-weighted squared NEIM error is `Antitone` across iterations. -/
theorem neimWeightedSqError_antitone {μ : P}
    (hMin : ∀ (j : ℕ) (η : Fin j → ℝ),
      neimThetaLocalObj U N w_e μs vs (fun ℓ : Fin j ↦ M_seq ℓ) μ (θ_seq j μ) ≤
        neimThetaLocalObj U N w_e μs vs (fun ℓ : Fin j ↦ M_seq ℓ) μ η) :
    Antitone (fun j : ℕ ↦ neimWeightedSqError U N w_e μs vs
      (neimApprox (θ_seq j) (fun ℓ : Fin j ↦ M_seq ℓ)) μ) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hsnoc : Fin.snoc (fun ℓ : Fin k ↦ M_seq ℓ) (M_seq k) =
      fun ℓ : Fin (k + 1) ↦ M_seq ℓ := by
    ext ℓ v; exact Fin.lastCases (by simp) (fun ℓ₀ ↦ by simp) ℓ
  rw [← hsnoc]
  exact neimWeightedSqError_snoc_le U N w_e μs vs (fun ℓ : Fin k ↦ M_seq ℓ) (M_seq k)
    (θ_seq k) (θ_seq (k + 1)) (by simpa [hsnoc] using hMin (k + 1))
/-- One-indexed formulation of quadrature-weighted squared error monotonicity on `Set.Ici 1`. -/
theorem neimWeightedSqError_antitoneOn_Ici_one {μ : P}
    (hMin : ∀ (j : ℕ) (η : Fin j → ℝ),
      neimThetaLocalObj U N w_e μs vs (fun ℓ : Fin j ↦ M_seq ℓ) μ (θ_seq j μ) ≤
        neimThetaLocalObj U N w_e μs vs (fun ℓ : Fin j ↦ M_seq ℓ) μ η) :
    AntitoneOn (fun j : ℕ ↦ neimWeightedSqError U N w_e μs vs
      (neimApprox (θ_seq (j - 1)) (fun ℓ : Fin (j - 1) ↦ M_seq ℓ)) μ) (Set.Ici 1) :=
  ((neimWeightedSqError_antitone U N w_e μs vs M_seq θ_seq hMin).comp_monotone
    fun _ _ h ↦ Nat.sub_le_sub_right h 1).antitoneOn (Set.Ici 1)
/-- Under `kroneckerWeight` and consistent snapshots, pointwise error is `Antitone`. -/
theorem neimPointwiseError_antitone_of_kroneckerWeight
    (hvs : ∀ a b, μs a = μs b → vs a = vs b) (i : Fin m)
    (hMin : ∀ (j : ℕ) (η : Fin j → ℝ), neimThetaLocalObj U N kroneckerWeight μs vs
        (fun ℓ : Fin j ↦ M_seq ℓ) (μs i) (θ_seq j (μs i)) ≤
      neimThetaLocalObj U N kroneckerWeight μs vs (fun ℓ : Fin j ↦ M_seq ℓ) (μs i) η) :
    Antitone (fun j : ℕ ↦ neimPointwiseError U N
      (neimApprox (θ_seq j) (fun ℓ : Fin j ↦ M_seq ℓ)) (vs i) (μs i)) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun a ↦ μs a = μs i
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  have hcollapse (approx : Euclid r → P → Euclid r) :
      neimWeightedSqError U N kroneckerWeight μs vs approx (μs i) =
        (S.card : ℝ) * (neimPointwiseError U N approx (vs i) (μs i)) ^ 2 := by
    rw [neimWeightedSqError_def]
    have hterm (a : Fin m) :
        kroneckerWeight (μs a) (μs i) * (neimPointwiseError U N approx (vs a) (μs i)) ^ 2 =
          if a ∈ S then (neimPointwiseError U N approx (vs i) (μs i)) ^ 2 else 0 := by
      by_cases ha : μs a = μs i
      · simp [S, ha, hvs a i ha]
      · simp [S, ha, kroneckerWeight_of_ne ha]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  intro j₁ j₂ hj
  have hle := neimWeightedSqError_antitone U N kroneckerWeight μs vs M_seq θ_seq hMin hj
  dsimp only at hle ⊢; rw [hcollapse, hcollapse] at hle
  have hsq := le_of_mul_le_mul_left hle hcard_pos
  have h1 := neimPointwiseError_nonneg U N (neimApprox (θ_seq j₁) (M_seq ·)) (vs i) (μs i)
  have h2 := neimPointwiseError_nonneg U N (neimApprox (θ_seq j₂) (M_seq ·)) (vs i) (μs i)
  nlinarith
end SeqMonotone

/-- Collapse of `neimWeightedSqError` under `kroneckerWeight` and injective `μs`. -/
theorem neimWeightedSqError_kroneckerWeight_of_injective (hμs : Function.Injective μs)
    (approx : Euclid r → P → Euclid r) (i : Fin m) :
    neimWeightedSqError U N kroneckerWeight μs vs approx (μs i) =
      (neimPointwiseError U N approx (vs i) (μs i)) ^ 2 := by
  rw [neimWeightedSqError_def, Finset.sum_eq_single i (fun a _ hai ↦ by
    rw [kroneckerWeight_of_ne (hμs.ne hai), zero_mul]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    kroneckerWeight_self, one_mul]
/-- General mode-combination error functional `g (fun i ↦ ∑ ℓ, θ_ℓ M_ℓ(ṽ_i)) μ` on `ℝ^j`. -/
noncomputable def neimGeneralObj (g : (Fin m → Euclid r) → P → ℝ)
    (vTildes : Fin m → Euclid r) (M : Fin j → Euclid r → Euclid r) (μ : P)
    (θ : Fin j → ℝ) : ℝ :=
  g (fun i : Fin m ↦ ∑ ℓ : Fin j, θ ℓ • M ℓ (vTildes i)) μ
lemma neimGeneralObj_def (g : (Fin m → Euclid r) → P → ℝ) (vTildes : Fin m → Euclid r)
    (M : Fin j → Euclid r → Euclid r) (μ : P) (θ : Fin j → ℝ) :
    neimGeneralObj g vTildes M μ θ =
      g (fun i : Fin m ↦ ∑ ℓ : Fin j, θ ℓ • M ℓ (vTildes i)) μ := by rfl
/-- Monotonicity for general mode-combination error functionals `neimGeneralObj`. -/
theorem neimGeneralObj_antitone (g : (Fin m → Euclid r) → P → ℝ) (vTildes : Fin m → Euclid r)
    (M : ℕ → Euclid r → Euclid r) (θ : (j : ℕ) → P → Fin j → ℝ) {μ : P}
    (hMin : ∀ (j : ℕ) (η : Fin j → ℝ),
      neimGeneralObj g vTildes (fun ℓ : Fin j ↦ M ℓ) μ (θ j μ) ≤
        neimGeneralObj g vTildes (fun ℓ : Fin j ↦ M ℓ) μ η) :
    Antitone (fun j : ℕ ↦ neimGeneralObj g vTildes (fun ℓ : Fin j ↦ M ℓ) μ (θ j μ)) := by
  refine antitone_nat_of_succ_le fun k ↦ (hMin (k + 1) (Fin.snoc (θ k μ) 0)).trans_eq ?_
  rw [neimGeneralObj_def, neimGeneralObj_def]; congr 1; ext i a; simp [Fin.sum_univ_castSucc]

end Papers.arxiv_2406_03562
