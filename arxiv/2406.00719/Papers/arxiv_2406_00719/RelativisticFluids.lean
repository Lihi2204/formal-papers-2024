module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Linear Degeneracy in
   a Class of Nonlinear Second-Order Hyperbolic Systems", arXiv:2406.00719 (v1),
   https://arxiv.org/abs/2406.00719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00719.RelativisticCovariance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relativistic Pure-Radiation Viscous Fluid Dynamics in $1+3$ Dimensions

Proves pointwise semi-strict definite hyperbolicity and linear degeneracy of the boosted
$\nu = 2$ transverse shear mode for the $O(1,3)$-Lorentz-covariant causal dissipative
pure-radiation fluid system `relativisticPureRadiationFluid : FirstOrderDissipativeSystem 3 4`
defined in `Papers.arxiv_2406_00719.RelativisticCovariance`, illustrating Corollary 1 of
Heinrich Freistühler, *Linear Degeneracy in a Class of Nonlinear Second-Order Hyperbolic Systems*
(`arXiv:2406.00719v1`).

## Main declarations

- `isPointwiseSSDH_relativisticPureRadiationFluid`: pointwise semi-strict definite hyperbolicity
  on `pureRadiationDomain` with constant multiplicity profile `{1, 1, 2, 2, 1, 1}`.
- `relativisticShearModeLam`, `relativisticShearModeSpace`: boosted $\nu = 2$ transverse shear mode
  ($c_{\mathrm{sh}} = 1/\sqrt{2}$).
- `isSmoothQuasiModeOn_relativisticShearMode`: $C^\infty$ smoothness and global rank-2 frame on
  `relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain`.
- `isLinearlyDegenerate_relativisticShearMode`: linear degeneracy via `corollary_1`.
- `relativisticShearModeLam_nonconstant`: genuine state-dependence of the boosted shear speed.

## Source correspondence

- `main.tex` (`arXiv:2406.00719v1`): Corollary 1 (`main.tex:441-444`) instantiated on
  $(1+3)$-dimensional causal dissipative relativistic pure-radiation hydrodynamics
  (`[FT14, FT17, FT18, BDN18, BDN19, FS24]`).
-/

public section

namespace Papers.arxiv_2406_00719

open Matrix Polynomial
open scoped ContDiff

/-! ### Pointwise Semi-Strict Definite Hyperbolicity on $\mathbb{R}^{1+3}$ -/

private lemma sphere_fin3_sq_sum_eq_one
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 = 1 := by
  have hnorm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ
  have hs := EuclideanSpace.norm_sq_eq ξ
  rw [hnorm, one_pow, Fin.sum_univ_three] at hs
  simpa [Real.norm_eq_abs, sq_abs, add_assoc] using hs.symm

private def lorentzSpatialDot (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 1 * ξ 0 + u 2 * ξ 1 + u 3 * ξ 2

private lemma lorentzSpatialDot_sq_le (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    lorentzSpatialDot u ξ ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) := by
  have hlag : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) -
      lorentzSpatialDot u ξ ^ 2 = (u 1 * ξ 1 - u 2 * ξ 0) ^ 2 +
      (u 1 * ξ 2 - u 3 * ξ 0) ^ 2 + (u 2 * ξ 2 - u 3 * ξ 1) ^ 2 := by
    simp only [lorentzSpatialDot]; ring
  linarith [show 0 ≤ (u 1 * ξ 1 - u 2 * ξ 0) ^ 2 + (u 1 * ξ 2 - u 3 * ξ 0) ^ 2 +
      (u 2 * ξ 2 - u 3 * ξ 1) ^ 2 by positivity]

private lemma lorentzSpatialDot_sq_lt_third {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lorentzSpatialDot (radiationFourVelocity ψ) ξ ^ 2 < 1 / 3 := by
  have hle := lorentzSpatialDot_sq_le (radiationFourVelocity ψ) ξ
  rw [sphere_fin3_sq_sum_eq_one hξ, mul_one] at hle
  exact lt_of_le_of_lt hle (spatial_sq_radiationFourVelocity_lt hψ)

private def lorentzWaveA (u : Fin 4 → ℝ) (s : ℝ) : ℝ := (1 - s) * u 0 ^ 2 + s
private def lorentzWaveB (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  -2 * (1 - s) * u 0 * lorentzSpatialDot u ξ
private def lorentzWaveC (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  s - (1 - s) * lorentzSpatialDot u ξ ^ 2
private noncomputable def lorentzWavePoly (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) : Polynomial ℝ :=
  negQuadPoly (lorentzWaveA u s) (lorentzWaveB u ξ s) (lorentzWaveC u ξ s)
private noncomputable def lorentzPosRoot (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) : ℝ :=
  (lorentzWaveB u ξ s + √(lorentzWaveB u ξ s ^ 2 + 4 * lorentzWaveA u s * lorentzWaveC u ξ s)) /
    (2 * lorentzWaveA u s)
private noncomputable def lorentzNegRoot (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) : ℝ :=
  (lorentzWaveB u ξ s - √(lorentzWaveB u ξ s ^ 2 + 4 * lorentzWaveA u s * lorentzWaveC u ξ s)) /
    (2 * lorentzWaveA u s)

private lemma lorentzWaveA_pos (u : Fin 4 → ℝ) (s : ℝ) (hs_lo : 1 / 3 ≤ s) (hs_hi : s ≤ 1) :
    0 < lorentzWaveA u s := by rw [lorentzWaveA]; nlinarith [sq_nonneg (u 0), hs_lo, hs_hi]

private lemma lorentzWaveC_pos {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (s : ℝ) (hs_lo : 1 / 3 ≤ s) : 0 < lorentzWaveC (radiationFourVelocity ψ) ξ s := by
  rw [lorentzWaveC]
  nlinarith [lorentzSpatialDot_sq_lt_third hψ hξ,
    sq_nonneg (lorentzSpatialDot (radiationFourVelocity ψ) ξ), hs_lo]

private lemma lorentzWavePoly_props {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (s : ℝ) (hs_lo : 1 / 3 ≤ s) (hs_hi : s ≤ 1) :
    let q := lorentzWavePoly (radiationFourVelocity ψ) ξ s
    q ≠ 0 ∧ q.natDegree = 2 ∧ q.Splits ∧ q.eval 0 ≠ 0 ∧
      q.roots = {lorentzPosRoot (radiationFourVelocity ψ) ξ s,
        lorentzNegRoot (radiationFourVelocity ψ) ξ s} ∧
      lorentzPosRoot (radiationFourVelocity ψ) ξ s ≠
        lorentzNegRoot (radiationFourVelocity ψ) ξ s ∧
      q.IsRoot (lorentzPosRoot (radiationFourVelocity ψ) ξ s) ∧
      q.IsRoot (lorentzNegRoot (radiationFourVelocity ψ) ξ s) := by
  intro q
  have ha := lorentzWaveA_pos (radiationFourVelocity ψ) s hs_lo hs_hi
  have hc := lorentzWaveC_pos hψ hξ s hs_lo
  have hne : q ≠ 0 := negQuadPoly_ne_zero hc
  have hr : q.roots = {lorentzPosRoot (radiationFourVelocity ψ) ξ s,
      lorentzNegRoot (radiationFourVelocity ψ) ξ s} := negQuadPoly_roots ha hc
  refine ⟨hne, negQuadPoly_natDegree ha hc, negQuadPoly_splits ha hc,
    by simp [q, lorentzWavePoly, hc.ne'], hr, negQuadPoly_roots_ne ha hc, ?_, ?_⟩ <;>
    (rw [← Polynomial.mem_roots hne, hr]; simp)

private lemma eval_lorentzWavePoly (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (s x : ℝ) :
    (lorentzWavePoly u ξ s).eval x = -(u 0 * x + lorentzSpatialDot u ξ) ^ 2 +
      s * ((u 0 * x + lorentzSpatialDot u ξ) ^ 2 - x ^ 2 + 1) := by
  simp only [lorentzWavePoly, eval_negQuadPoly, lorentzWaveA, lorentzWaveB, lorentzWaveC]; ring

private lemma lorentzWavePoly_roots_disjoint {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {s₁ s₂ : ℝ} (hs : s₁ ≠ s₂) {r₁ r₂ : ℝ}
    (hr₁ : (lorentzWavePoly (radiationFourVelocity ψ) ξ s₁).IsRoot r₁)
    (hr₂ : (lorentzWavePoly (radiationFourVelocity ψ) ξ s₂).IsRoot r₂) : r₁ ≠ r₂ := by
  intro heq; subst heq; set u := radiationFourVelocity ψ
  rw [Polynomial.IsRoot, eval_lorentzWavePoly] at hr₁ hr₂
  have hsub : (s₁ - s₂) * ((u 0 * r₁ + lorentzSpatialDot u ξ) ^ 2 - r₁ ^ 2 + 1) = 0 := by linarith
  have hcone := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs)
  rw [hcone, mul_zero, add_zero, neg_eq_zero] at hr₁
  have horth : u 0 * r₁ + lorentzSpatialDot u ξ = 0 := sq_eq_zero_iff.mp hr₁
  have hr1_sq : r₁ ^ 2 = 1 := by linarith
  have hdot_sq : lorentzSpatialDot u ξ ^ 2 = u 0 ^ 2 := by
    have hdot_eq : lorentzSpatialDot u ξ = -(u 0 * r₁) := by linarith
    calc lorentzSpatialDot u ξ ^ 2 = u 0 ^ 2 * r₁ ^ 2 := by rw [hdot_eq]; ring
      _ = u 0 ^ 2 := by rw [hr1_sq, mul_one]
  have hle := lorentzSpatialDot_sq_le u ξ
  rw [sphere_fin3_sq_sum_eq_one hξ, mul_one, hdot_sq] at hle
  linarith [minkowski_norm_radiationFourVelocity hψ]

private noncomputable def lorentzBoostMatrix (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β ↦
    if α = 0 then u β
    else if β = 0 then u α
    else (if α = β then (1 : ℝ) else 0) + u α * u β / (u 0 + 1)

private lemma lorentzBoostMatrix_mulVec_e0 (u : Fin 4 → ℝ) :
    (lorentzBoostMatrix u).mulVec ![1, 0, 0, 0] = u := by
  ext α; fin_cases α <;> simp [lorentzBoostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma lorentzBoostMatrix_isLorentz {u : Fin 4 → ℝ} (hu0 : 0 < u 0)
    (hnorm : -u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = -1) :
    IsLorentzMatrix (lorentzBoostMatrix u) := by
  have hu1 : u 0 + 1 ≠ 0 := by linarith
  rw [isLorentzMatrix_iff]
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp [lorentzBoostMatrix, minkowskiEta_def, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four]
  · linarith [hnorm]
  · field_simp [hu1]; linear_combination u 1 * hnorm
  · field_simp [hu1]; linear_combination u 2 * hnorm
  · field_simp [hu1]; linear_combination u 3 * hnorm
  · field_simp [hu1]; linear_combination u 1 * hnorm
  · field_simp [hu1]; linear_combination u 1 ^ 2 * hnorm
  · field_simp [hu1]; linear_combination u 1 * u 2 * hnorm
  · field_simp [hu1]; linear_combination u 1 * u 3 * hnorm
  · field_simp [hu1]; linear_combination u 2 * hnorm
  · field_simp [hu1]; linear_combination u 1 * u 2 * hnorm
  · field_simp [hu1]; linear_combination u 2 ^ 2 * hnorm
  · field_simp [hu1]; linear_combination u 2 * u 3 * hnorm
  · field_simp [hu1]; linear_combination u 3 * hnorm
  · field_simp [hu1]; linear_combination u 1 * u 3 * hnorm
  · field_simp [hu1]; linear_combination u 2 * u 3 * hnorm
  · field_simp [hu1]; linear_combination u 3 ^ 2 * hnorm

private noncomputable def dissipativeSymbolMatrix (u ξ4 : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β ↦
    ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ * pureRadiationDissipativeTensor u γ δ α β

private lemma sum4_swap_22 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) =
      ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c d := by
  trans ∑ a : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, f a b c d
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

private lemma lorentz_dissipativeSymbolMatrix {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) (u ξ4 : Fin 4 → ℝ) :
    Λᵀ * dissipativeSymbolMatrix (Λ.mulVec u) ξ4 * Λ =
      dissipativeSymbolMatrix u (Λᵀ.mulVec ξ4) := by
  ext α' β'
  have hcov := lorentzCovariant_pureRadiationDissipativeTensor hΛ u
  calc (Λᵀ * dissipativeSymbolMatrix (Λ.mulVec u) ξ4 * Λ) α' β'
      = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          ξ4 γ * ξ4 δ * (Λ α α' * Λ β β' *
            pureRadiationDissipativeTensor (Λ.mulVec u) γ δ α β) := by
          simp only [dissipativeSymbolMatrix, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
            Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
    _ = ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
          (∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
            pureRadiationDissipativeTensor (Λ.mulVec u) γ δ α β) := by
          rw [sum4_swap_22]
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
          simp only [Finset.mul_sum]
    _ = ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
          (∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ γ₀ * Λ δ δ₀ *
            pureRadiationDissipativeTensor u γ₀ δ₀ α' β') := by
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [hcov γ δ α' β']
    _ = ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4,
          (Λᵀ.mulVec ξ4) γ₀ * (Λᵀ.mulVec ξ4) δ₀ *
            pureRadiationDissipativeTensor u γ₀ δ₀ α' β' := by
          simp only [Finset.mul_sum]
          rw [sum4_swap_22]
          refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun δ₀ _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun δ _ ↦ by ring
    _ = dissipativeSymbolMatrix u (Λᵀ.mulVec ξ4) α' β' := rfl

private lemma relativisticPureRadiationFluid_pencil_eq_symbol (ψ : Fin 4 → ℝ) (ξ₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    (relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).pencil ξ₀ ξ =
      dissipativeSymbolMatrix (radiationFourVelocity ψ) ![ξ₀, ξ 0, ξ 1, ξ 2] := by
  ext α β
  simp only [LinearSecondOrderSystem.pencil_apply, LinearSecondOrderSystem.CMat_apply,
    LinearSecondOrderSystem.BMat_apply, QuasisemilinearSecondOrderSystem.freeze_B00,
    QuasisemilinearSecondOrderSystem.freeze_C, QuasisemilinearSecondOrderSystem.freeze_B,
    FirstOrderDissipativeSystem.toQuasisemilinear_B00,
    FirstOrderDissipativeSystem.toQuasisemilinear_C,
    FirstOrderDissipativeSystem.toQuasisemilinear_B, relativisticPureRadiationFluid_B00,
    relativisticPureRadiationFluid_D0j, relativisticPureRadiationFluid_Dk0,
    relativisticPureRadiationFluid_B, dissipativeSymbolMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma relativisticPureRadiationFluid_negB00_eq_neg_symbol (ψ : Fin 4 → ℝ) :
    -(relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).B00 =
      -dissipativeSymbolMatrix (radiationFourVelocity ψ) ![1, 0, 0, 0] := by
  ext α β
  simp [dissipativeSymbolMatrix, relativisticPureRadiationFluid_B00, Fin.sum_univ_four]

private lemma fin_cases_one {m : ℕ} {α : Sort*} (z : α) (s : Fin (m + 1) → α) :
    Fin.cases z s 1 = s 0 := rfl

private lemma fin_cases_two {m : ℕ} {α : Sort*} (z : α) (s : Fin (m + 2) → α) :
    Fin.cases z s 2 = s 1 := rfl

private lemma fin_cases_three {m : ℕ} {α : Sort*} (z : α) (s : Fin (m + 3) → α) :
    Fin.cases z s 3 = s 2 := rfl

private lemma fin_cases_succ_val {m : ℕ} {α : Sort*} (z : α) (s : Fin (m + 1) → α)
    {k : ℕ} (hk : k + 1 < m + 2) :
    Fin.cases z s ⟨k + 1, hk⟩ = s ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := rfl

private def blockDiag1x3 (d₀ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β ↦
    Fin.cases (Fin.cases d₀ (fun _ ↦ 0) β) (fun i ↦ Fin.cases 0 (fun j ↦ M i j) β) α

private lemma blockDiag1x3_det (d₀ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockDiag1x3 d₀ M).det = d₀ * M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h00 : blockDiag1x3 d₀ M 0 0 = d₀ := rfl
  have h01 : blockDiag1x3 d₀ M 0 1 = 0 := rfl
  have h02 : blockDiag1x3 d₀ M 0 2 = 0 := rfl
  have h03 : blockDiag1x3 d₀ M 0 3 = 0 := rfl
  have hsub : (blockDiag1x3 d₀ M).submatrix Fin.succ (Fin.succAbove 0) = M := by
    ext i j; rfl
  rw [h00, h01, h02, h03, hsub]
  simp

private lemma blockDiag1x3_mulVec (d₀ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 4 → ℝ) :
    (blockDiag1x3 d₀ M).mulVec y =
      Fin.cases (d₀ * y 0) (fun i ↦ M.mulVec (fun j ↦ y j.succ) i) := by
  ext α
  rcases Fin.eq_zero_or_eq_succ α with rfl | ⟨i, rfl⟩ <;>
    simp [blockDiag1x3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def rankOneUpdate3 (a c : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (if i = j then a else 0) + c * w i * w j

private lemma rankOneUpdate3_det (a c : ℝ) (w : Fin 3 → ℝ) :
    (rankOneUpdate3 a c w).det = a ^ 2 * (a + c * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) := by
  rw [Matrix.det_fin_three]
  simp only [rankOneUpdate3, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

private lemma dissipativeSymbolMatrix_rest (η : Fin 4 → ℝ) :
    let w : Fin 3 → ℝ := fun i ↦ η i.succ
    let wsq := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2
    dissipativeSymbolMatrix ![1, 0, 0, 0] η =
      blockDiag1x3 (-η 0 ^ 2 + (1 / 3 : ℝ) * wsq)
        (rankOneUpdate3 (-η 0 ^ 2 + (1 / 2 : ℝ) * wsq) (1 / 2) w) := by
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp [dissipativeSymbolMatrix, pureRadiationDissipativeTensor_apply, covariantWaveTensor_apply,
      covariantProjPar_apply, covariantProjPerp_apply, covariantSpatialProj_apply,
      covariantShearTensor_apply, minkowskiLower_apply, minkowskiEta_def, blockDiag1x3,
      rankOneUpdate3, Fin.sum_univ_four, Fin.cases_zero, fin_cases_one, fin_cases_two,
      fin_cases_three] <;>
    ring

private lemma radiationFourVelocity_0_pos {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    0 < radiationFourVelocity ψ 0 := by
  rw [radiationFourVelocity_apply]
  exact mul_pos (radiationTemp_pos hψ) (mem_pureRadiationDomain_iff.mp hψ).1

private lemma eval_lorentzWavePoly_rest {u ξ4 : Fin 4 → ℝ}
    (hΛ : IsLorentzMatrix (lorentzBoostMatrix u))
    (hu0 : (lorentzBoostMatrix u).mulVec ![1, 0, 0, 0] = u)
    (ξ : EuclideanSpace ℝ (Fin 3)) (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ξ₀ s : ℝ) (hξ4 : ξ4 = ![ξ₀, ξ 0, ξ 1, ξ 2]) :
    let η := (lorentzBoostMatrix u)ᵀ.mulVec ξ4;
    let wsq := η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2;
    -η 0 ^ 2 + s * wsq = (lorentzWavePoly u ξ s).eval ξ₀ := by
  intro η wsq
  have hsq := sphere_fin3_sq_sum_eq_one hξ
  have hη0 : η 0 = u 0 * ξ₀ + lorentzSpatialDot u ξ := by
    have he0 : η 0 = dotProduct (![1, 0, 0, 0] : Fin 4 → ℝ)
        ((lorentzBoostMatrix u)ᵀ.mulVec ξ4) := by
      dsimp only [η]; simp [dotProduct, Fin.sum_univ_four]
    rw [he0, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hu0, hξ4]
    simp [dotProduct, lorentzSpatialDot, Fin.sum_univ_four]; ring
  have heta : dotProduct η (minkowskiEta.mulVec η) = dotProduct ξ4 (minkowskiEta.mulVec ξ4) := by
    calc dotProduct η (minkowskiEta.mulVec η)
        = dotProduct (Matrix.vecMul ξ4 (lorentzBoostMatrix u))
            (minkowskiEta.mulVec ((lorentzBoostMatrix u)ᵀ.mulVec ξ4)) := by
            simp only [η, Matrix.mulVec_transpose]
      _ = dotProduct ξ4 ((lorentzBoostMatrix u * minkowskiEta *
            (lorentzBoostMatrix u)ᵀ).mulVec ξ4) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec]
      _ = dotProduct ξ4 (minkowskiEta.mulVec ξ4) := by rw [hΛ.mul_eta_mul_transpose]
  have hmink : -η 0 ^ 2 + wsq = -ξ₀ ^ 2 + 1 := by
    have hL : dotProduct η (minkowskiEta.mulVec η) = -η 0 ^ 2 + wsq := by
      simp [wsq, dotProduct, minkowskiEta_def, Matrix.mulVec_diagonal, Fin.sum_univ_four]; ring
    have hR : dotProduct ξ4 (minkowskiEta.mulVec ξ4) = -ξ₀ ^ 2 + 1 := by
      rw [hξ4]
      simp only [dotProduct, minkowskiEta_def, Matrix.mulVec_diagonal, Fin.sum_univ_four,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hsq
    linarith
  rw [hη0] at hmink
  have hwsq : wsq = (u 0 * ξ₀ + lorentzSpatialDot u ξ) ^ 2 - ξ₀ ^ 2 + 1 := by linarith
  rw [eval_lorentzWavePoly, hη0, hwsq]

private lemma relativisticPureRadiationFluid_dispersionPoly (ψ : Fin 4 → ℝ)
    (hψ : ψ ∈ pureRadiationDomain) {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let u := radiationFourVelocity ψ
    (relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).dispersionPoly ξ =
      lorentzWavePoly u ξ (1 / 3) * lorentzWavePoly u ξ (1 / 2) ^ 2 * lorentzWavePoly u ξ 1 := by
  intro u
  have hΛ : IsLorentzMatrix (lorentzBoostMatrix u) :=
    lorentzBoostMatrix_isLorentz (radiationFourVelocity_0_pos hψ)
      (minkowski_norm_radiationFourVelocity hψ)
  have hu0 : (lorentzBoostMatrix u).mulVec ![1, 0, 0, 0] = u := lorentzBoostMatrix_mulVec_e0 u
  have heval : ∀ ξ₀ : ℝ,
      ((relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).dispersionPoly ξ).eval ξ₀ =
        (lorentzWavePoly u ξ (1 / 3) * lorentzWavePoly u ξ (1 / 2) ^ 2 *
          lorentzWavePoly u ξ 1).eval ξ₀ := by
    intro ξ₀
    rw [LinearSecondOrderSystem.eval_dispersionPoly,
      relativisticPureRadiationFluid_pencil_eq_symbol ψ ξ₀ ξ]
    let Λ := lorentzBoostMatrix u
    let ξ4 : Fin 4 → ℝ := ![ξ₀, ξ 0, ξ 1, ξ 2]
    let η := Λᵀ.mulVec ξ4
    have hsym := lorentz_dissipativeSymbolMatrix hΛ ![1, 0, 0, 0] ξ4
    rw [hu0] at hsym
    have hdet :
        (dissipativeSymbolMatrix u ξ4).det = (dissipativeSymbolMatrix ![1, 0, 0, 0] η).det := by
      have hd := congrArg Matrix.det hsym
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
      have hsq : Λ.det * (dissipativeSymbolMatrix u ξ4).det * Λ.det =
          Λ.det ^ 2 * (dissipativeSymbolMatrix u ξ4).det := by ring
      rw [← hd, hsq, hΛ.det_sq, one_mul]
    rw [hdet, dissipativeSymbolMatrix_rest η, blockDiag1x3_det, rankOneUpdate3_det]
    have e1 := eval_lorentzWavePoly_rest hΛ hu0 ξ hξ ξ₀ (1 / 3) rfl
    have e2 := eval_lorentzWavePoly_rest hΛ hu0 ξ hξ ξ₀ (1 / 2) rfl
    have e3 := eval_lorentzWavePoly_rest hΛ hu0 ξ hξ ξ₀ 1 rfl
    dsimp only at e1 e2 e3
    have hw3 : (fun i : Fin 3 ↦ η i.succ) 0 ^ 2 + (fun i : Fin 3 ↦ η i.succ) 1 ^ 2 +
        (fun i : Fin 3 ↦ η i.succ) 2 ^ 2 = η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2 := by
      simp [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [hw3]
    have hsum : -η 0 ^ 2 + (1 / 2 : ℝ) * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) +
        (1 / 2 : ℝ) * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) =
        -η 0 ^ 2 + 1 * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) := by ring
    rw [hsum, e1, e2, e3]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow]
    ring
  exact Polynomial.funext fun x ↦ heval x

private lemma six_roots_counts {r₁ r₂ r₃ r₄ r₅ r₆ : ℝ}
    (hnd : (r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ)).Nodup) :
    let M : Multiset ℝ := r₃ ::ₘ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆}
    Multiset.count r₃ M = 2 ∧ Multiset.count r₄ M = 2 ∧
      Multiset.count r₁ M = 1 ∧ Multiset.count r₂ M = 1 ∧
      Multiset.count r₅ M = 1 ∧ Multiset.count r₆ M = 1 ∧
      M.dedup = r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆} := by
  intro M; have hnd' := hnd
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton] at hnd'
  have hm3 : r₃ ∈ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ) := by simp
  have hm3_no : r₃ ∉ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ) := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton]; tauto
  have hm4 : r₄ ∈ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ) := by simp
  have hdedup : M.dedup = r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆} := by
    rw [Multiset.dedup_cons_of_mem hm3, Multiset.dedup_cons_of_notMem hm3_no,
      Multiset.dedup_cons_of_mem hm4, Multiset.dedup_eq_self.mpr (Multiset.nodup_cons.mp hnd).2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdedup⟩ <;>
    (simp only [M, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> simp_all)

private lemma multiset_six_roots_multiplicities (p : Polynomial ℝ) {r₁ r₂ r₃ r₄ r₅ r₆ : ℝ}
    (hroots : p.roots = r₃ ::ₘ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆})
    (hnd : (r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ)).Nodup) :
    polyRootMultiplicities p = {1, 1, 2, 2, 1, 1} := by
  obtain ⟨hc3, hc4, hc1, hc2, hc5, hc6, hdedup⟩ := six_roots_counts hnd
  rw [polyRootMultiplicities_def]
  change Multiset.map p.rootMultiplicity p.roots.dedup = {1, 1, 2, 2, 1, 1}
  have hcnt (x : ℝ) : p.rootMultiplicity x =
      Multiset.count x (r₃ ::ₘ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆}) := by
    rw [← Polynomial.count_roots, hroots]
  rw [hroots, hdedup]
  simp only [Multiset.map_cons, Multiset.map_singleton, hcnt, hc3, hc4, hc1, hc2, hc5, hc6]; decide

private lemma rest_B00_posDef (u : Fin 4 → ℝ)
    (hnorm : -u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = -1) :
    (-dissipativeSymbolMatrix ![1, 0, 0, 0] u).PosDef := by
  rw [dissipativeSymbolMatrix_rest u]
  let d₀ := -u 0 ^ 2 + (1 / 3 : ℝ) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)
  let a := -u 0 ^ 2 + (1 / 2 : ℝ) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)
  have hsymm : (-blockDiag1x3 d₀ (rankOneUpdate3 a (1 / 2) (fun i ↦ u i.succ))).IsHermitian := by
    ext α β
    fin_cases α <;> fin_cases β <;>
      simp [blockDiag1x3, rankOneUpdate3, Fin.cases_zero, fin_cases_one, fin_cases_two,
        fin_cases_three] <;> ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun α ↦ by fin_cases α <;> simp [h])
  have husq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 - 1 := by linarith
  have hcs : (u 1 * x 1 + u 2 * x 2 + u 3 * x 3) ^ 2 ≤
      (u 0 ^ 2 - 1) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    have hlag : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
        (u 1 * x 1 + u 2 * x 2 + u 3 * x 3) ^ 2 =
        (u 1 * x 2 - u 2 * x 1) ^ 2 + (u 1 * x 3 - u 3 * x 1) ^ 2 +
          (u 2 * x 3 - u 3 * x 2) ^ 2 := by ring
    rw [husq] at hlag
    linarith [show 0 ≤ (u 1 * x 2 - u 2 * x 1) ^ 2 + (u 1 * x 3 - u 3 * x 1) ^ 2 +
        (u 2 * x 3 - u 3 * x 2) ^ 2 by positivity]
  have hdot : star x ⬝ᵥ ((-blockDiag1x3 d₀ (rankOneUpdate3 a (1 / 2) (fun i ↦ u i.succ))) *ᵥ x) =
      ((2 / 3 : ℝ) * u 0 ^ 2 + 1 / 3) * x 0 ^ 2 +
      ((1 / 2 : ℝ) * u 0 ^ 2 + 1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
      (1 / 2 : ℝ) * (u 1 * x 1 + u 2 * x 2 + u 3 * x 3) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, blockDiag1x3,
      rankOneUpdate3, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Fin.cases_zero,
      fin_cases_one, fin_cases_two, fin_cases_three, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, Fin.reduceEq, ↓reduceIte,
      zero_add, d₀, a]
    linear_combination -((1 / 3 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) *
      husq
  have hlb : ((2 / 3 : ℝ) * u 0 ^ 2 + 1 / 3) * x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤
      star x ⬝ᵥ ((-blockDiag1x3 d₀ (rankOneUpdate3 a (1 / 2) (fun i ↦ u i.succ))) *ᵥ x) := by
    rw [hdot]; linarith
  have hpos :
      0 < ((2 / 3 : ℝ) * u 0 ^ 2 + 1 / 3) * x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    have hcoeff : 0 < (2 / 3 : ℝ) * u 0 ^ 2 + 1 / 3 := by positivity
    rcases hx' with h0 | h1 | h2 | h3
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      have : 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by positivity
      nlinarith
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2; positivity
    · have : 0 < x 3 ^ 2 := sq_pos_of_ne_zero h3; positivity
  exact lt_of_lt_of_le hpos hlb

private lemma finrank_ker_rest_blockDiag (d₀ a : ℝ) (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    (d₀ = 0 ∧ a ≠ 0 ∧ a + (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ≠ 0 →
      Module.finrank ℝ
        (LinearMap.ker (blockDiag1x3 d₀ (rankOneUpdate3 a (1 / 2) w)).mulVecLin) = 1) ∧
    (d₀ ≠ 0 ∧ a = 0 →
      Module.finrank ℝ
        (LinearMap.ker (blockDiag1x3 d₀ (rankOneUpdate3 a (1 / 2) w)).mulVecLin) = 2) ∧
    (d₀ ≠ 0 ∧ a + (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) = 0 →
      Module.finrank ℝ
        (LinearMap.ker (blockDiag1x3 d₀ (rankOneUpdate3 a (1 / 2) w)).mulVecLin) = 1) := by
  let M := blockDiag1x3 d₀ (rankOneUpdate3 a (1 / 2) w)
  have hwsq : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    by_contra hle
    push Not at hle
    have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    exact hw (funext fun i ↦ by fin_cases i <;> assumption)
  have hmul (y : Fin 4 → ℝ) :
      M.mulVec y = 0 ↔
        d₀ * y 0 = 0 ∧
        ∀ i : Fin 3, a * y i.succ +
          (1 / 2 : ℝ) * (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) * w i = 0 := by
    have hM := blockDiag1x3_mulVec d₀ (rankOneUpdate3 a (1 / 2) w) y
    have hrow (i : Fin 3) :
        (rankOneUpdate3 a (1 / 2) w).mulVec (fun j ↦ y j.succ) i =
          a * y i.succ + (1 / 2 : ℝ) * (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) * w i := by
      simp only [rankOneUpdate3, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, ite_mul,
        zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl]; ring
    constructor
    · intro hy
      rw [show M.mulVec y = _ from hM] at hy
      refine ⟨congrFun hy 0, fun i ↦ ?_⟩
      have h := congrFun hy i.succ
      change (rankOneUpdate3 a (1 / 2) w).mulVec (fun j ↦ y j.succ) i = 0 at h
      rwa [hrow i] at h
    · rintro ⟨hy0, hyi⟩
      rw [show M.mulVec y = _ from hM]
      ext α; rcases Fin.eq_zero_or_eq_succ α with rfl | ⟨i, rfl⟩
      · simpa using hy0
      · change (rankOneUpdate3 a (1 / 2) w).mulVec (fun j ↦ y j.succ) i = 0
        rw [hrow i]; exact hyi i
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hd0, ha, ha3⟩
    let v₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    have hv₀ : v₀ ≠ 0 := fun h ↦ by simpa [v₀] using congrFun h 0
    have hker : LinearMap.ker M.mulVecLin = Submodule.span ℝ {v₀} := by
      ext y; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul y, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨_, hyi⟩
        have hdot : (a + (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) *
            (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) = 0 := by
          have c0 := congrArg (w 0 * ·) (hyi 0)
          have c1 := congrArg (w 1 * ·) (hyi 1)
          have c2 := congrArg (w 2 * ·) (hyi 2)
          simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
            show (2 : Fin 3).succ = 3 from rfl] at c0 c1 c2
          linarith
        have hwy : w 0 * y 1 + w 1 * y 2 + w 2 * y 3 = 0 := (mul_eq_zero.mp hdot).resolve_left ha3
        have hy1 : y 1 = 0 := (mul_eq_zero.mp (by
          have := hyi 0; rw [hwy] at this; simpa using this)).resolve_left ha
        have hy2 : y 2 = 0 := (mul_eq_zero.mp (by
          have := hyi 1; rw [hwy] at this; simpa using this)).resolve_left ha
        have hy3 : y 3 = 0 := (mul_eq_zero.mp (by
          have := hyi 2; rw [hwy] at this; simpa using this)).resolve_left ha
        exact ⟨y 0, funext fun α ↦ by fin_cases α <;> simp [v₀, hy1, hy2, hy3]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨by simp [hd0], fun i ↦ by fin_cases i <;> simp [v₀]⟩
    rw [hker, finrank_span_singleton hv₀]
  · rintro ⟨hd0, ha0⟩
    let f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun y := ![y 0, w 0 * y 1 + w 1 * y 2 + w 2 * y 3]
        map_add' y z := by ext k; fin_cases k <;> simp; ring
        map_smul' c y := by ext k; fin_cases k <;> simp; ring }
    have hker : LinearMap.ker M.mulVecLin = LinearMap.ker f := by
      ext y; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul y]
      constructor
      · rintro ⟨hy0, hyi⟩
        have hy0' : y 0 = 0 := (mul_eq_zero.mp hy0).resolve_left hd0
        have hdot : (1 / 2 : ℝ) * (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) *
            (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) = 0 := by
          have c0 := congrArg (w 0 * ·) (hyi 0)
          have c1 := congrArg (w 1 * ·) (hyi 1)
          have c2 := congrArg (w 2 * ·) (hyi 2)
          simp only [ha0, zero_mul, zero_add, Fin.isValue, Fin.succ_zero_eq_one,
            Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl] at c0 c1 c2
          linarith
        have hwy : w 0 * y 1 + w 1 * y 2 + w 2 * y 3 = 0 := by
          rcases mul_eq_zero.mp hdot with h | h
          · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
          · linarith
        ext k; fin_cases k <;> simp [f, hy0', hwy]
      · intro hf
        have hf0 : y 0 = 0 := by simpa [f] using congrFun hf 0
        have hf1 : w 0 * y 1 + w 1 * y 2 + w 2 * y 3 = 0 := by simpa [f] using congrFun hf 1
        exact ⟨by simp [hf0], fun i ↦ by fin_cases i <;> simp [ha0, hf1]⟩
    have hsurj : Function.Surjective f := by
      intro z
      have hk : ∃ k : Fin 3, w k ≠ 0 := by
        by_contra h; push Not at h; exact hw (funext h)
      rcases hk with ⟨k, hwk⟩
      refine ⟨Fin.cases (z 0) (fun i ↦ if i = k then z 1 / w k else 0), ?_⟩
      ext m; fin_cases m
      · simp [f]
      · have hs : ∑ i : Fin 3, w i * (if i = k then z 1 / w k else 0) = z 1 := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact mul_div_cancel₀ (z 1) hwk
        rw [Fin.sum_univ_three] at hs
        simpa [f, fin_cases_one, fin_cases_two, fin_cases_three] using hs
    have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hsum := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hsum
    rw [hker]; omega
  · rintro ⟨hd0, ha3⟩
    let v₁ : Fin 4 → ℝ := ![0, w 0, w 1, w 2]
    have hv₁ : v₁ ≠ 0 := fun h ↦ hw (funext fun i ↦ by
      fin_cases i
      · simpa [v₁] using congrFun h 1
      · simpa [v₁] using congrFun h 2
      · simpa [v₁] using congrFun h 3)
    have ha_eq : a = -(1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by linarith
    have hker : LinearMap.ker M.mulVecLin = Submodule.span ℝ {v₁} := by
      ext y; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul y, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨hy0, hyi⟩
        have hy0' : y 0 = 0 := (mul_eq_zero.mp hy0).resolve_left hd0
        let c := (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) / (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
        refine ⟨c, funext fun α ↦ ?_⟩
        fin_cases α
        · simp [v₁, hy0']
        · change (c • v₁) 1 = y 1
          have h0 := hyi 0; rw [ha_eq] at h0
          simp only [Fin.isValue, Fin.succ_zero_eq_one] at h0
          have heq : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * y 1 =
              (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) * w 0 := by linarith
          dsimp only [c]; simp only [Pi.smul_apply, smul_eq_mul]; simp [v₁]
          field_simp [hwsq.ne']; linarith [heq]
        · change (c • v₁) 2 = y 2
          have h1 := hyi 1; rw [ha_eq] at h1
          simp only [Fin.isValue, Fin.succ_one_eq_two] at h1
          have heq : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * y 2 =
              (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) * w 1 := by linarith
          dsimp only [c]; simp only [Pi.smul_apply, smul_eq_mul]; simp [v₁]
          field_simp [hwsq.ne']; linarith [heq]
        · change (c • v₁) 3 = y 3
          have h2 := hyi 2; rw [ha_eq] at h2
          simp only [Fin.isValue, show (2 : Fin 3).succ = 3 from rfl] at h2
          have heq : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * y 3 =
              (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) * w 2 := by linarith
          dsimp only [c]; simp only [Pi.smul_apply, smul_eq_mul]; simp [v₁]
          field_simp [hwsq.ne']; linarith [heq]
      · rintro ⟨c, rfl⟩
        refine ⟨by simp [v₁], fun i ↦ ?_⟩
        fin_cases i <;> (simp [v₁, ha_eq]; ring)
    rw [hker, finrank_span_singleton hv₁]

/-- Pointwise semi-strict definite hyperbolicity of `relativisticPureRadiationFluid` on the open
subsonic future timelike cone `pureRadiationDomain`, with constant root-multiplicity multiset
`{1, 1, 2, 2, 1, 1}` across $S^2$ (total dispersion degree $2n = 8$). -/
theorem isPointwiseSSDH_relativisticPureRadiationFluid :
    relativisticPureRadiationFluid.toQuasisemilinear.IsPointwiseSSDH := by
  rw [QuasisemilinearSecondOrderSystem.isPointwiseSSDH_iff]
  intro ψ hψU
  have hψ : ψ ∈ pureRadiationDomain := by simpa using hψU
  let u := radiationFourVelocity ψ
  have hu0 : 0 < u 0 := radiationFourVelocity_0_pos hψ
  have hnorm := minkowski_norm_radiationFourVelocity hψ
  have hΛ : IsLorentzMatrix (lorentzBoostMatrix u) := lorentzBoostMatrix_isLorentz hu0 hnorm
  have hu_e0 : (lorentzBoostMatrix u).mulVec ![1, 0, 0, 0] = u := lorentzBoostMatrix_mulVec_e0 u
  set L := relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ
  have hB00 : (-L.B00).PosDef := by
    let Λ := lorentzBoostMatrix u
    have hsym := lorentz_dissipativeSymbolMatrix hΛ ![1, 0, 0, 0] ![1, 0, 0, 0]
    rw [hu_e0] at hsym
    have hneg : Λᵀ * (-L.B00) * Λ =
        -dissipativeSymbolMatrix ![1, 0, 0, 0] (Λᵀ.mulVec ![1, 0, 0, 0]) := by
      have hnb : -L.B00 = -dissipativeSymbolMatrix u ![1, 0, 0, 0] :=
        relativisticPureRadiationFluid_negB00_eq_neg_symbol ψ
      rw [hnb, Matrix.mul_neg, Matrix.neg_mul, hsym]
    have hrest : (Λᵀ * (-L.B00) * Λ).PosDef := by
      rw [hneg]
      apply rest_B00_posDef
      have heta := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦
          dotProduct ![1, 0, 0, 0] (M.mulVec ![1, 0, 0, 0])) hΛ.mul_eta_mul_transpose
      have hL : dotProduct ![1, 0, 0, 0] ((Λ * minkowskiEta * Λᵀ).mulVec ![1, 0, 0, 0]) =
          -(Λᵀ.mulVec ![1, 0, 0, 0] 0) ^ 2 + (Λᵀ.mulVec ![1, 0, 0, 0] 1) ^ 2 +
            (Λᵀ.mulVec ![1, 0, 0, 0] 2) ^ 2 + (Λᵀ.mulVec ![1, 0, 0, 0] 3) ^ 2 := by
        calc dotProduct ![1, 0, 0, 0] ((Λ * minkowskiEta * Λᵀ).mulVec ![1, 0, 0, 0])
            = dotProduct (Λᵀ.mulVec ![1, 0, 0, 0])
                (minkowskiEta.mulVec (Λᵀ.mulVec ![1, 0, 0, 0])) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                  ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
          _ = -(Λᵀ.mulVec ![1, 0, 0, 0] 0) ^ 2 + (Λᵀ.mulVec ![1, 0, 0, 0] 1) ^ 2 +
              (Λᵀ.mulVec ![1, 0, 0, 0] 2) ^ 2 + (Λᵀ.mulVec ![1, 0, 0, 0] 3) ^ 2 := by
              simp [dotProduct, minkowskiEta_def, Matrix.mulVec_diagonal, Fin.sum_univ_four]
              ring
      have hR : dotProduct ![1, 0, 0, 0] (minkowskiEta.mulVec ![1, 0, 0, 0]) = -1 := by
        simp [dotProduct, minkowskiEta_def, Matrix.mulVec_diagonal, Fin.sum_univ_four]
      linarith
    have hsymm : (-L.B00).IsHermitian := by
      ext α β
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply, neg_inj, L,
        QuasisemilinearSecondOrderSystem.freeze_B00,
        FirstOrderDissipativeSystem.toQuasisemilinear_B00, relativisticPureRadiationFluid_B00,
        Matrix.of_apply, pureRadiationDissipativeTensor_apply, covariantWaveTensor_apply,
        covariantProjPar_apply, covariantProjPerp_apply, covariantShearTensor_apply]
      have he0 : minkowskiEta α β = minkowskiEta β α :=
        (congrFun (congrFun minkowskiEta_isSymm α) β).symm
      simp only [he0]; ring
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    have hinv : ∃ y : Fin 4 → ℝ, Λ.mulVec y = x :=
      ⟨(minkowskiEta * Λᵀ * minkowskiEta).mulVec x, by
        rw [Matrix.mulVec_mulVec, hΛ.mul_inv_right, Matrix.one_mulVec]⟩
    rcases hinv with ⟨y, rfl⟩
    have hy : y ≠ 0 := fun hy0 ↦ hx (by simp [hy0])
    have hpos := hrest.dotProduct_mulVec_pos hy
    have hquad : dotProduct (Λ.mulVec y) ((-L.B00).mulVec (Λ.mulVec y)) =
        dotProduct y ((Λᵀ * (-L.B00) * Λ).mulVec y) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      nth_rw 2 [Matrix.dotProduct_mulVec]
      rw [Matrix.vecMul_transpose]
    simp only [star_trivial] at hpos ⊢
    rw [hquad]; exact hpos
  have hroots : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      let q₁ := lorentzWavePoly u ξ (1 / 3)
      let q₂ := lorentzWavePoly u ξ (1 / 2)
      let q₃ := lorentzWavePoly u ξ 1
      (L.dispersionPoly ξ ≠ 0 ∧ (L.dispersionPoly ξ).natDegree = 2 * 4 ∧
        (L.dispersionPoly ξ).Splits ∧ (L.dispersionPoly ξ).eval 0 ≠ 0) ∧
      ∃ r₁ r₂ r₃ r₄ r₅ r₆ : ℝ, q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₃ ≠ 0 ∧
        q₁.roots = {r₁, r₂} ∧ q₂.roots = {r₃, r₄} ∧ q₃.roots = {r₅, r₆} ∧
        (L.dispersionPoly ξ).roots = r₃ ::ₘ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆} ∧
        (r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ)).Nodup := by
    intro ξ hξ q₁ q₂ q₃
    obtain ⟨hq1_ne, hd1, hsp1, hev1, hrq1, h12, hr1, hr2⟩ :=
      lorentzWavePoly_props hψ hξ (1 / 3) le_rfl (by norm_num)
    obtain ⟨hq2_ne, hd2, hsp2, hev2, hrq2, h34, hr3, hr4⟩ :=
      lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨hq3_ne, hd3, hsp3, hev3, hrq3, h56, hr5, hr6⟩ :=
      lorentzWavePoly_props hψ hξ 1 (by norm_num) le_rfl
    have hdp : L.dispersionPoly ξ = q₁ * q₂ ^ 2 * q₃ :=
      relativisticPureRadiationFluid_dispersionPoly ψ hψ hξ
    have hp_ne : L.dispersionPoly ξ ≠ 0 := by
      rw [hdp]; exact mul_ne_zero (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)) hq3_ne
    refine ⟨⟨hp_ne, ?_, ?_, ?_⟩, lorentzPosRoot u ξ (1 / 3), lorentzNegRoot u ξ (1 / 3),
      lorentzPosRoot u ξ (1 / 2), lorentzNegRoot u ξ (1 / 2), lorentzPosRoot u ξ 1,
      lorentzNegRoot u ξ 1, hq1_ne, hq2_ne, hq3_ne, hrq1, hrq2, hrq3, ?_, ?_⟩
    · rw [hdp, Polynomial.natDegree_mul (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)) hq3_ne,
        Polynomial.natDegree_mul hq1_ne (pow_ne_zero 2 hq2_ne), Polynomial.natDegree_pow,
        hd1, hd2, hd3]
    · rw [hdp]; exact ((hsp1.mul (hsp2.pow 2)).mul hsp3)
    · rw [hdp]; simp only [Polynomial.eval_mul, sq]
      exact mul_ne_zero (mul_ne_zero hev1 (mul_ne_zero hev2 hev2)) hev3
    · rw [hdp,
        Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)) hq3_ne),
        Polynomial.roots_mul (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)),
        sq, Polynomial.roots_mul (mul_ne_zero hq2_ne hq2_ne), hrq1, hrq2, hrq3]
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
        Multiset.count_singleton]; ring
    · have hd := @lorentzWavePoly_roots_disjoint ψ hψ ξ hξ
      simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, not_or]
      exact ⟨⟨h34, hd (by norm_num) hr3 hr1, hd (by norm_num) hr3 hr2,
          hd (by norm_num) hr3 hr5, hd (by norm_num) hr3 hr6⟩,
        ⟨hd (by norm_num) hr4 hr1, hd (by norm_num) hr4 hr2,
          hd (by norm_num) hr4 hr5, hd (by norm_num) hr4 hr6⟩,
        ⟨h12, hd (by norm_num) hr1 hr5, hd (by norm_num) hr1 hr6⟩,
        ⟨hd (by norm_num) hr2 hr5, hd (by norm_num) hr2 hr6⟩, h56, trivial⟩
  rw [LinearSecondOrderSystem.isSemiStrictlyDefinitelyHyperbolic_iff]
  refine ⟨hB00, fun ξ hξ ↦ (hroots ξ hξ).1.2, fun ξ hξ η hη ↦ ?_, fun ξ hξ ξ₀ hroot ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrx, hnx⟩ := hroots ξ hξ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hry, hny⟩ := hroots η hη
    rw [multiset_six_roots_multiplicities _ hrx hnx, multiset_six_roots_multiplicities _ hry hny]
  · obtain ⟨⟨hp_ne, _⟩, r₁, r₂, r₃, r₄, r₅, r₆, hq1_ne, hq2_ne, hq3_ne, hrq1, hrq2, hrq3,
      hroots_all, hnd⟩ := hroots ξ hξ
    obtain ⟨hc_r3, hc_r4, hc_r1, hc_r2, hc_r5, hc_r6, _⟩ := six_roots_counts hnd
    let Λ := lorentzBoostMatrix u
    let ξ4 : Fin 4 → ℝ := ![ξ₀, ξ 0, ξ 1, ξ 2]
    let η := Λᵀ.mulVec ξ4
    let w : Fin 3 → ℝ := fun i ↦ η i.succ
    have hsym := lorentz_dissipativeSymbolMatrix hΛ ![1, 0, 0, 0] ξ4
    rw [hu_e0] at hsym
    have hpen : L.pencil ξ₀ ξ = dissipativeSymbolMatrix u ξ4 :=
      relativisticPureRadiationFluid_pencil_eq_symbol ψ ξ₀ ξ
    have hker_iso : Module.finrank ℝ (LinearMap.ker (L.pencil ξ₀ ξ).mulVecLin) =
        Module.finrank ℝ
          (LinearMap.ker (dissipativeSymbolMatrix ![1, 0, 0, 0] η).mulVecLin) := by
      rw [hpen, ← hsym]
      have hinj1 : Function.Injective Λᵀ.mulVecLin := hΛ.transpose_mulVec_injective
      have hinj2 : Function.Injective Λ.mulVecLin := hΛ.mulVec_injective
      have hcomp : LinearMap.ker ((Λᵀ * dissipativeSymbolMatrix u ξ4 * Λ).mulVecLin) =
          (LinearMap.ker (dissipativeSymbolMatrix u ξ4).mulVecLin).comap Λ.mulVecLin := by
        ext y
        simp only [LinearMap.mem_ker, Submodule.mem_comap, Matrix.mulVecLin_apply]
        constructor
        · intro hy
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hy
          have h0 : Λᵀ.mulVec ((dissipativeSymbolMatrix u ξ4 * Λ).mulVec y) = Λᵀ.mulVec 0 := by
            rw [hy, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec]
          exact hinj1 h0
        · intro hy
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy,
            Matrix.mulVec_zero]
      rw [hcomp]
      have hsurj : Function.Surjective Λ.mulVecLin := by
        intro x
        exact ⟨(minkowskiEta * Λᵀ * minkowskiEta).mulVec x, by
          change Λ.mulVec ((minkowskiEta * Λᵀ * minkowskiEta).mulVec x) = x
          rw [Matrix.mulVec_mulVec, hΛ.mul_inv_right, Matrix.one_mulVec]⟩
      let e := LinearEquiv.ofBijective Λ.mulVecLin ⟨hinj2, hsurj⟩
      let K := LinearMap.ker (dissipativeSymbolMatrix u ξ4).mulVecLin
      have hmap : K = Submodule.map Λ.mulVecLin (Submodule.comap Λ.mulVecLin K) :=
        (Submodule.map_comap_eq_of_surjective hsurj K).symm
      have hmap' :
          K = Submodule.map (e : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (Submodule.comap Λ.mulVecLin K) :=
        hmap
      exact (congrArg (fun S : Submodule ℝ (Fin 4 → ℝ) ↦ Module.finrank ℝ S) hmap').trans
        (e.finrank_map_eq _)
    have hmem := (Polynomial.mem_roots hp_ne).mpr hroot
    rw [hroots_all] at hmem; simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hcases : (ξ₀ = r₃ ∨ ξ₀ = r₄) ∨ (ξ₀ = r₁ ∨ ξ₀ = r₂) ∨ (ξ₀ = r₅ ∨ ξ₀ = r₆) := by tauto
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hwsq0 : η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2 = 0 := by
        have h1 : η 1 = 0 := congrFun hw0 0
        have h2 : η 2 = 0 := congrFun hw0 1
        have h3 : η 3 = 0 := congrFun hw0 2
        rw [h1, h2, h3]; norm_num
      have hroot_s : ∃ s ∈ ({(1 / 3 : ℝ), 1 / 2, 1} : Finset ℝ),
          (lorentzWavePoly u ξ s).eval ξ₀ = 0 := by
        rcases hcases with hsh | hac | hlu
        · refine ⟨1 / 2, by simp, ?_⟩
          have : (lorentzWavePoly u ξ (1 / 2)).IsRoot ξ₀ := by
            rw [← Polynomial.mem_roots hq2_ne, hrq2]; rcases hsh with rfl | rfl <;> simp
          exact this
        · refine ⟨1 / 3, by simp, ?_⟩
          have : (lorentzWavePoly u ξ (1 / 3)).IsRoot ξ₀ := by
            rw [← Polynomial.mem_roots hq1_ne, hrq1]; rcases hac with rfl | rfl <;> simp
          exact this
        · refine ⟨1, by simp, ?_⟩
          have : (lorentzWavePoly u ξ 1).IsRoot ξ₀ := by
            rw [← Polynomial.mem_roots hq3_ne, hrq3]; rcases hlu with rfl | rfl <;> simp
          exact this
      rcases hroot_s with ⟨s, _, hs_eval⟩
      have es := eval_lorentzWavePoly_rest hΛ hu_e0 ξ hξ ξ₀ s rfl
      dsimp only at es
      have hη0_sq : η 0 ^ 2 = 0 := by
        have he0 : -η 0 ^ 2 + s * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) = 0 := es.trans hs_eval
        rw [hwsq0, mul_zero, add_zero, neg_eq_zero] at he0
        exact he0
      have hη0 : η 0 = 0 := sq_eq_zero_iff.mp hη0_sq
      have hη_zero : η = 0 := by
        ext α; fin_cases α
        · exact hη0
        · exact congrFun hw0 0
        · exact congrFun hw0 1
        · exact congrFun hw0 2
      have hξ4_zero : ξ4 = 0 := hΛ.transpose_mulVec_injective (by simpa [η] using hη_zero)
      have hsq := sphere_fin3_sq_sum_eq_one hξ
      have h1 : ξ 0 = 0 := by simpa [ξ4] using congrFun hξ4_zero 1
      have h2 : ξ 1 = 0 := by simpa [ξ4] using congrFun hξ4_zero 2
      have h3 : ξ 2 = 0 := by simpa [ξ4] using congrFun hξ4_zero 3
      rw [h1, h2, h3] at hsq; norm_num at hsq
    have e1 := eval_lorentzWavePoly_rest hΛ hu_e0 ξ hξ ξ₀ (1 / 3) rfl
    have e2 := eval_lorentzWavePoly_rest hΛ hu_e0 ξ hξ ξ₀ (1 / 2) rfl
    have e3 := eval_lorentzWavePoly_rest hΛ hu_e0 ξ hξ ξ₀ 1 rfl
    dsimp only at e1 e2 e3
    have hfr := finrank_ker_rest_blockDiag (-η 0 ^ 2 + (1 / 3 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))
      (-η 0 ^ 2 + (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) w hw_ne
    have hw3 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2 := by
      simp [w, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hd0_eq : -η 0 ^ 2 + (1 / 3 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) =
        (lorentzWavePoly u ξ (1 / 3)).eval ξ₀ := by rw [hw3, e1]
    have ha_eq : -η 0 ^ 2 + (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) =
        (lorentzWavePoly u ξ (1 / 2)).eval ξ₀ := by rw [hw3, e2]
    have ha3_eq : (-η 0 ^ 2 + (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) +
        (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) =
        (lorentzWavePoly u ξ 1).eval ξ₀ := by
      rw [hw3, ← e3]; ring
    rw [LinearSecondOrderSystem.amplitudeSpace_def]; dsimp only
    rw [hker_iso, dissipativeSymbolMatrix_rest η]
    have hmat_eq :
        blockDiag1x3 (-η 0 ^ 2 + (1 / 3 : ℝ) * ((fun i : Fin 3 ↦ η i.succ) 0 ^ 2 +
            (fun i : Fin 3 ↦ η i.succ) 1 ^ 2 + (fun i : Fin 3 ↦ η i.succ) 2 ^ 2))
          (rankOneUpdate3 (-η 0 ^ 2 + (1 / 2 : ℝ) * ((fun i : Fin 3 ↦ η i.succ) 0 ^ 2 +
            (fun i : Fin 3 ↦ η i.succ) 1 ^ 2 + (fun i : Fin 3 ↦ η i.succ) 2 ^ 2)) (1 / 2)
            (fun i ↦ η i.succ)) =
        blockDiag1x3 (-η 0 ^ 2 + (1 / 3 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))
          (rankOneUpdate3 (-η 0 ^ 2 + (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) (1 / 2) w) :=
      rfl
    rw [hmat_eq, ← Polynomial.count_roots, hroots_all]
    rcases hcases with hsh | hac | hlu
    · have h0 : (lorentzWavePoly u ξ (1 / 2)).IsRoot ξ₀ := by
        rw [← Polynomial.mem_roots hq2_ne, hrq2]; rcases hsh with rfl | rfl <;> simp
      have hq1_nz : (lorentzWavePoly u ξ (1 / 3)).eval ξ₀ ≠ 0 := fun h ↦
        lorentzWavePoly_roots_disjoint hψ hξ (by norm_num) h0 h rfl
      rw [hfr.2.1 ⟨hd0_eq ▸ hq1_nz, ha_eq ▸ h0⟩]
      rcases hsh with rfl | rfl <;> simp [hc_r3, hc_r4]
    · have h0 : (lorentzWavePoly u ξ (1 / 3)).IsRoot ξ₀ := by
        rw [← Polynomial.mem_roots hq1_ne, hrq1]; rcases hac with rfl | rfl <;> simp
      have hq2_nz : (lorentzWavePoly u ξ (1 / 2)).eval ξ₀ ≠ 0 := fun h ↦
        lorentzWavePoly_roots_disjoint hψ hξ (by norm_num) h0 h rfl
      have hq3_nz : (lorentzWavePoly u ξ 1).eval ξ₀ ≠ 0 := fun h ↦
        lorentzWavePoly_roots_disjoint hψ hξ (by norm_num) h0 h rfl
      rw [hfr.1 ⟨hd0_eq ▸ h0, ha_eq ▸ hq2_nz, ha3_eq ▸ hq3_nz⟩]
      rcases hac with rfl | rfl <;> simp [hc_r1, hc_r2]
    · have h0 : (lorentzWavePoly u ξ 1).IsRoot ξ₀ := by
        rw [← Polynomial.mem_roots hq3_ne, hrq3]; rcases hlu with rfl | rfl <;> simp
      have hq1_nz : (lorentzWavePoly u ξ (1 / 3)).eval ξ₀ ≠ 0 := fun h ↦
        lorentzWavePoly_roots_disjoint hψ hξ (by norm_num) h0 h rfl
      rw [hfr.2.2 ⟨hd0_eq ▸ hq1_nz, ha3_eq ▸ h0⟩]
      rcases hlu with rfl | rfl <;> simp [hc_r5, hc_r6]

/-! ### Smooth $\nu = 2$ Boosted Shear Mode and Linear Degeneracy -/

/-- Characteristic speed $\lambda(\mathcal{V}, \boldsymbol{\xi}) = -r_+$ of the forward-propagating
transverse shear mode ($c_{\mathrm{sh}}^2 = 1/2$, multiplicity $\nu = 2$) of
`relativisticPureRadiationFluid`. -/
noncomputable def relativisticShearModeLam (ξ : EuclideanSpace ℝ (Fin 3))
    (v : QuasiState 3 4) : ℝ :=
  -lorentzPosRoot (radiationFourVelocity (quasiU 3 4 v)) ξ (1 / 2)

/-- Mode eigenspace $\ker(-\lambda(\mathcal{V}, \boldsymbol{\xi})\mathcal{A}^0(\mathcal{V}) +
\mathcal{A}(\mathcal{V}, \boldsymbol{\xi}))$ associated to `relativisticShearModeLam`. -/
noncomputable def relativisticShearModeSpace (ξ : EuclideanSpace ℝ (Fin 3))
    (v : QuasiState 3 4) : Submodule ℝ (QuasiState 3 4) :=
  LinearMap.ker
    ((-relativisticShearModeLam ξ v) • relativisticPureRadiationFluid.toQuasisemilinear.quasiA0 v +
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDirMat v ξ).mulVecLin

private lemma contDiffOn_radiationFourVelocity_coord (α : Fin 4) :
    ContDiffOn ℝ ∞ (fun ψ ↦ radiationFourVelocity ψ α) pureRadiationDomain := by
  have hc (β : Fin 4) : ContDiffOn ℝ ∞ (fun ψ : Fin 4 → ℝ ↦ ψ β) pureRadiationDomain :=
    ((ContinuousLinearMap.proj (R := ℝ) β : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).contDiffOn
  have hg : ContDiffOn ℝ ∞ godunovLorentzSq pureRadiationDomain := by
    rw [show godunovLorentzSq = fun ψ ↦ ψ 0 ^ 2 - (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) from
      funext godunovLorentzSq_apply]
    exact (hc 0).pow 2 |>.sub (((hc 1).pow 2).add ((hc 2).pow 2) |>.add ((hc 3).pow 2))
  have hθ : ContDiffOn ℝ ∞ radiationTemp pureRadiationDomain := by
    rw [show radiationTemp = fun ψ ↦ (Real.sqrt (godunovLorentzSq ψ))⁻¹ from
      funext radiationTemp_apply]
    exact (hg.sqrt fun _ hψ ↦ (godunovLorentzSq_pos hψ).ne').inv
      fun _ hψ ↦ (Real.sqrt_pos.mpr (godunovLorentzSq_pos hψ)).ne'
  rw [show (fun ψ ↦ radiationFourVelocity ψ α) = fun ψ ↦ radiationTemp ψ * ψ α from
    funext fun ψ ↦ radiationFourVelocity_apply ψ α]
  exact hθ.mul (hc α)

private lemma contDiffOn_relativisticShearModeLam
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContDiffOn ℝ ∞ (relativisticShearModeLam ξ)
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain := by
  set Ω := relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain
  let u (v : QuasiState 3 4) := radiationFourVelocity (quasiU 3 4 v)
  have hmaps : Set.MapsTo (quasiU 3 4) Ω pureRadiationDomain := fun v hv ↦ by simpa [Ω] using hv
  have hu (α : Fin 4) : ContDiffOn ℝ ∞ (fun v ↦ u v α) Ω :=
    (contDiffOn_radiationFourVelocity_coord α).comp (quasiU 3 4).contDiff.contDiffOn hmaps
  let aFn (v : QuasiState 3 4) := lorentzWaveA (u v) (1 / 2)
  let bFn (v : QuasiState 3 4) := lorentzWaveB (u v) ξ (1 / 2)
  let cFn (v : QuasiState 3 4) := lorentzWaveC (u v) ξ (1 / 2)
  have hdot : ContDiffOn ℝ ∞ (fun v ↦ lorentzSpatialDot (u v) ξ) Ω :=
    ((hu 1).mul contDiffOn_const).add ((hu 2).mul contDiffOn_const) |>.add
      ((hu 3).mul contDiffOn_const)
  have ha : ContDiffOn ℝ ∞ aFn Ω := (contDiffOn_const.mul ((hu 0).pow 2)).add contDiffOn_const
  have hb : ContDiffOn ℝ ∞ bFn Ω := (contDiffOn_const.mul (hu 0)).mul hdot
  have hc : ContDiffOn ℝ ∞ cFn Ω := contDiffOn_const.sub (contDiffOn_const.mul (hdot.pow 2))
  have hdisc : ContDiffOn ℝ ∞ (fun v ↦ bFn v ^ 2 + 4 * aFn v * cFn v) Ω :=
    (hb.pow 2).add ((contDiffOn_const.mul ha).mul hc)
  have hdisc_ne : ∀ v ∈ Ω, bFn v ^ 2 + 4 * aFn v * cFn v ≠ 0 := fun v hv ↦ by
    have ha_pos : 0 < aFn v := lorentzWaveA_pos _ (1 / 2) (by norm_num) (by norm_num)
    have hc_pos : 0 < cFn v :=
      lorentzWaveC_pos (by simpa [Ω] using hv) hξ (1 / 2) (by norm_num)
    positivity
  have h2a_ne : ∀ v ∈ Ω, 2 * aFn v ≠ 0 := fun v _ ↦
    mul_ne_zero two_ne_zero (lorentzWaveA_pos _ (1 / 2) (by norm_num) (by norm_num)).ne'
  exact ((hb.add (hdisc.sqrt hdisc_ne)).div (contDiffOn_const.mul ha) h2a_ne).neg

private noncomputable def shearSpatialBasis (ξ : EuclideanSpace ℝ (Fin 3)) : Fin 2 → Fin 3 → ℝ :=
  if ξ 0 ≠ 0 then ![![-ξ 1, ξ 0, 0], ![-ξ 2, 0, ξ 0]]
  else if ξ 1 ≠ 0 then ![![ξ 1, -ξ 0, 0], ![0, -ξ 2, ξ 1]]
  else ![![ξ 2, 0, -ξ 0], ![0, ξ 2, -ξ 1]]

private lemma shearSpatialBasis_orth {ξ : EuclideanSpace ℝ (Fin 3)}
    (_hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 2) :
    ξ 0 * shearSpatialBasis ξ i 0 + ξ 1 * shearSpatialBasis ξ i 1 +
      ξ 2 * shearSpatialBasis ξ i 2 = 0 := by
  by_cases h0 : ξ 0 ≠ 0
  · fin_cases i <;> simp [shearSpatialBasis, h0] <;> ring
  · by_cases h1 : ξ 1 ≠ 0
    · fin_cases i <;> simp [shearSpatialBasis, h0, h1] <;> ring
    · fin_cases i <;> simp [shearSpatialBasis, h0, h1] <;> ring

private lemma shearSpatialBasis_linearIndependent {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    LinearIndependent ℝ (shearSpatialBasis ξ) := by
  have hsq := sphere_fin3_sq_sum_eq_one hξ
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hev (k : Fin 3) := congrFun hg k
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  by_cases h0 : ξ 0 ≠ 0
  · have hg0 : g 0 = 0 := by simpa [shearSpatialBasis, h0] using hev 1
    have hg1 : g 1 = 0 := by simpa [shearSpatialBasis, h0] using hev 2
    intro i; fin_cases i <;> simp [hg0, hg1]
  · by_cases h1 : ξ 1 ≠ 0
    · have hg0 : g 0 = 0 := by simpa [shearSpatialBasis, h0, h1] using hev 0
      have hg1 : g 1 = 0 := by simpa [shearSpatialBasis, h0, h1] using hev 2
      intro i; fin_cases i <;> simp [hg0, hg1]
    · have h2 : ξ 2 ≠ 0 := by
        intro hz; simp only [not_not] at h0 h1; rw [h0, h1, hz] at hsq; norm_num at hsq
      have hg0 : g 0 = 0 :=
        (by simpa [shearSpatialBasis, h0, h1] using hev 0 : g 0 = 0 ∨ ξ 2 = 0).resolve_right h2
      have hg1 : g 1 = 0 :=
        (by simpa [shearSpatialBasis, h0, h1] using hev 1 : g 1 = 0 ∨ ξ 2 = 0).resolve_right h2
      intro i; fin_cases i <;> simp [hg0, hg1]

private noncomputable def shearCovariantAmp (ξ : EuclideanSpace ℝ (Fin 3))
    (i : Fin 2) (v : QuasiState 3 4) : Fin 4 → ℝ :=
  let u := radiationFourVelocity (quasiU 3 4 v)
  let ξ₀ := -relativisticShearModeLam ξ v
  let e := shearSpatialBasis ξ i
  let udot_e := u 1 * e 0 + u 2 * e 1 + u 3 * e 2
  let c := u 0 + ξ₀ * lorentzSpatialDot u ξ
  Fin.cases udot_e (fun k ↦ c * e k - ξ₀ * udot_e * ξ k)

private lemma shearCovariantAmp_contDiffOn {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (shearCovariantAmp ξ i)
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain := by
  intro i
  set Ω := relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain
  let u (v : QuasiState 3 4) := radiationFourVelocity (quasiU 3 4 v)
  have hmaps : Set.MapsTo (quasiU 3 4) Ω pureRadiationDomain := fun v hv ↦ by simpa [Ω] using hv
  have hu (α : Fin 4) : ContDiffOn ℝ ∞ (fun v ↦ u v α) Ω :=
    (contDiffOn_radiationFourVelocity_coord α).comp (quasiU 3 4).contDiff.contDiffOn hmaps
  have hξ₀ : ContDiffOn ℝ ∞ (fun v ↦ -relativisticShearModeLam ξ v) Ω :=
    (contDiffOn_relativisticShearModeLam hξ).neg
  have hdot : ContDiffOn ℝ ∞ (fun v ↦ lorentzSpatialDot (u v) ξ) Ω :=
    ((hu 1).mul contDiffOn_const).add ((hu 2).mul contDiffOn_const) |>.add
      ((hu 3).mul contDiffOn_const)
  have hudot_e : ContDiffOn ℝ ∞ (fun v ↦
      u v 1 * shearSpatialBasis ξ i 0 + u v 2 * shearSpatialBasis ξ i 1 +
        u v 3 * shearSpatialBasis ξ i 2) Ω :=
    ((hu 1).mul contDiffOn_const).add ((hu 2).mul contDiffOn_const) |>.add
      ((hu 3).mul contDiffOn_const)
  have hc : ContDiffOn ℝ ∞ (fun v ↦ u v 0 + (-relativisticShearModeLam ξ v) *
      lorentzSpatialDot (u v) ξ) Ω := (hu 0).add (hξ₀.mul hdot)
  have hsp (k : Fin 3) : ContDiffOn ℝ ∞ (fun v ↦
      (u v 0 + (-relativisticShearModeLam ξ v) * lorentzSpatialDot (u v) ξ) *
          shearSpatialBasis ξ i k -
        (-relativisticShearModeLam ξ v) * (u v 1 * shearSpatialBasis ξ i 0 +
          u v 2 * shearSpatialBasis ξ i 1 + u v 3 * shearSpatialBasis ξ i 2) * ξ k) Ω :=
    (hc.mul contDiffOn_const).sub ((hξ₀.mul hudot_e).mul contDiffOn_const)
  rw [contDiffOn_pi]
  intro α; fin_cases α
  · simpa [shearCovariantAmp, u, Fin.cases_zero] using hudot_e
  · simpa [shearCovariantAmp, u, fin_cases_one] using hsp 0
  · simpa [shearCovariantAmp, u, fin_cases_two] using hsp 1
  · simpa [shearCovariantAmp, u, fin_cases_three] using hsp 2

private lemma sum_covariantWaveTensor (u : Fin 4 → ℝ) {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ξ₀ s : ℝ) :
    let ξ4 : Fin 4 → ℝ := ![ξ₀, ξ 0, ξ 1, ξ 2]
    ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ * covariantWaveTensor u s γ δ =
      (lorentzWavePoly u ξ s).eval ξ₀ := by
  intro ξ4
  have hsq := sphere_fin3_sq_sum_eq_one hξ
  simp only [ξ4, covariantWaveTensor_apply, minkowskiEta_def, Matrix.diagonal_apply,
    Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_neg, mul_one, eval_lorentzWavePoly,
    lorentzSpatialDot]
  linear_combination s * hsq

private lemma dissipativeSymbolMatrix_mulVec (u : Fin 4 → ℝ) {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ξ₀ : ℝ) (x : Fin 4 → ℝ)
    (α : Fin 4) :
    let ξ4 : Fin 4 → ℝ := ![ξ₀, ξ 0, ξ 1, ξ 2]
    (dissipativeSymbolMatrix u ξ4).mulVec x α =
      (lorentzWavePoly u ξ (1 / 3)).eval ξ₀ * minkowskiLower u α *
        dotProduct (minkowskiLower u) x +
      (lorentzWavePoly u ξ (1 / 2)).eval ξ₀ *
        (minkowskiEta.mulVec x α + minkowskiLower u α * dotProduct (minkowskiLower u) x) +
      (1 / 2 : ℝ) * (covariantSpatialProj u).mulVec ξ4 α *
        dotProduct ((covariantSpatialProj u).mulVec ξ4) x := by
  intro ξ4
  have hw1 := sum_covariantWaveTensor u hξ ξ₀ (1 / 3)
  have hw2 := sum_covariantWaveTensor u hξ ξ₀ (1 / 2)
  dsimp only at hw1 hw2
  have hshear_sum (α' β' : Fin 4) :
      ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ * covariantShearTensor u γ δ α' β' =
        (covariantSpatialProj u).mulVec ξ4 α' * (covariantSpatialProj u).mulVec ξ4 β' := by
    simp only [covariantShearTensor_apply, Matrix.mulVec, dotProduct]
    have h1 :
        ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
            (covariantSpatialProj u α' γ * covariantSpatialProj u β' δ) =
          (∑ γ : Fin 4, covariantSpatialProj u α' γ * ξ4 γ) *
            (∑ δ : Fin 4, covariantSpatialProj u β' δ * ξ4 δ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ by ring
    have h2 :
        ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
            (covariantSpatialProj u α' δ * covariantSpatialProj u β' γ) =
          (∑ δ : Fin 4, covariantSpatialProj u α' δ * ξ4 δ) *
            (∑ γ : Fin 4, covariantSpatialProj u β' γ * ξ4 γ) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by ring
    calc ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
            ((1 / 2 : ℝ) * (covariantSpatialProj u α' γ * covariantSpatialProj u β' δ +
              covariantSpatialProj u α' δ * covariantSpatialProj u β' γ))
        = (1 / 2 : ℝ) * ((∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
              (covariantSpatialProj u α' γ * covariantSpatialProj u β' δ)) +
            (∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
              (covariantSpatialProj u α' δ * covariantSpatialProj u β' γ))) := by
            simp only [mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
      _ = _ := by rw [h1, h2]; ring
  calc (dissipativeSymbolMatrix u ξ4).mulVec x α
      = ∑ β : Fin 4, (∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
            pureRadiationDissipativeTensor u γ δ α β) * x β := rfl
    _ = ∑ β : Fin 4,
          ((lorentzWavePoly u ξ (1 / 3)).eval ξ₀ * covariantProjPar u α β +
            (lorentzWavePoly u ξ (1 / 2)).eval ξ₀ * covariantProjPerp u α β +
            (1 / 2 : ℝ) * ((covariantSpatialProj u).mulVec ξ4 α *
              (covariantSpatialProj u).mulVec ξ4 β)) * x β := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [pureRadiationDissipativeTensor_apply, mul_add, Finset.sum_add_distrib]
          have t1 : ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
              (covariantWaveTensor u (1 / 3) γ δ * covariantProjPar u α β) =
              (lorentzWavePoly u ξ (1 / 3)).eval ξ₀ * covariantProjPar u α β := by
            rw [← hw1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun δ _ ↦ by ring
          have t2 : ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
              (covariantWaveTensor u (1 / 2) γ δ * covariantProjPerp u α β) =
              (lorentzWavePoly u ξ (1 / 2)).eval ξ₀ * covariantProjPerp u α β := by
            rw [← hw2, Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun δ _ ↦ by ring
          have t3 : ∑ γ : Fin 4, ∑ δ : Fin 4, ξ4 γ * ξ4 δ *
              ((1 / 2 : ℝ) * covariantShearTensor u γ δ α β) =
              (1 / 2 : ℝ) * ((covariantSpatialProj u).mulVec ξ4 α *
                (covariantSpatialProj u).mulVec ξ4 β) := by
            rw [← hshear_sum α β, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ ↦ by ring
          rw [t1, t2, t3]
    _ = _ := by
          simp only [add_mul, Finset.sum_add_distrib, covariantProjPar_apply,
            covariantProjPerp_apply, dotProduct, Matrix.mulVec, mul_assoc, ← Finset.mul_sum]

private lemma shearCovariantAmp_mem_amplitudeSpace {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {v : QuasiState 3 4} (hv : v ∈ relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain)
    (i : Fin 2) :
    shearCovariantAmp ξ i v ∈
      (relativisticPureRadiationFluid.toQuasisemilinear.freeze (quasiU 3 4 v)).amplitudeSpace
        (-relativisticShearModeLam ξ v) ξ := by
  let ψ := quasiU 3 4 v
  have hψ : ψ ∈ pureRadiationDomain := by simpa [ψ] using hv
  let u := radiationFourVelocity ψ
  let ξ₀ := -relativisticShearModeLam ξ v
  have hξ₀_eq : ξ₀ = lorentzPosRoot u ξ (1 / 2) := by simp [ξ₀, relativisticShearModeLam, u, ψ]
  have hroot : (lorentzWavePoly u ξ (1 / 2)).IsRoot ξ₀ := by
    rw [hξ₀_eq]
    exact (lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1
  have hroot_ev : (lorentzWavePoly u ξ (1 / 2)).eval ξ₀ = 0 := hroot
  have hsq := sphere_fin3_sq_sum_eq_one hξ
  have horth := shearSpatialBasis_orth hξ i
  let x := shearCovariantAmp ξ i v
  have hx_u : dotProduct (minkowskiLower u) x = 0 := by
    dsimp only [x, shearCovariantAmp, u, ψ]
    simp only [dotProduct, minkowskiLower_apply, minkowskiEta_def, Matrix.diagonal_apply,
      Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.cases_zero, fin_cases_one, fin_cases_two, fin_cases_three, ↓reduceIte,
      lorentzSpatialDot, neg_mul]
    ring
  have hx_xi : dotProduct ![ξ₀, ξ 0, ξ 1, ξ 2] x = 0 := by
    dsimp only [x, shearCovariantAmp, ξ₀, u, ψ]
    simp only [dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.cases_zero, fin_cases_one, fin_cases_two,
      fin_cases_three, lorentzSpatialDot]
    linear_combination relativisticShearModeLam ξ v *
        (radiationFourVelocity (quasiU 3 4 v) 1 * shearSpatialBasis ξ i 0 +
          radiationFourVelocity (quasiU 3 4 v) 2 * shearSpatialBasis ξ i 1 +
          radiationFourVelocity (quasiU 3 4 v) 3 * shearSpatialBasis ξ i 2) * hsq +
      (radiationFourVelocity (quasiU 3 4 v) 0 +
        (-relativisticShearModeLam ξ v) *
          (radiationFourVelocity (quasiU 3 4 v) 1 * ξ 0 +
            radiationFourVelocity (quasiU 3 4 v) 2 * ξ 1 +
            radiationFourVelocity (quasiU 3 4 v) 3 * ξ 2)) * horth
  have hx_proj : dotProduct ((covariantSpatialProj u).mulVec ![ξ₀, ξ 0, ξ 1, ξ 2]) x = 0 := by
    have heq : ∀ α : Fin 4, (covariantSpatialProj u).mulVec ![ξ₀, ξ 0, ξ 1, ξ 2] α =
        ![ξ₀, ξ 0, ξ 1, ξ 2] α +
          minkowskiLower u α * dotProduct u ![ξ₀, ξ 0, ξ 1, ξ 2] := by
      intro α
      simp only [covariantSpatialProj_apply, Matrix.mulVec, dotProduct, add_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_assoc, ← Finset.mul_sum]
    calc dotProduct ((covariantSpatialProj u).mulVec ![ξ₀, ξ 0, ξ 1, ξ 2]) x
        = ∑ α : Fin 4, (![ξ₀, ξ 0, ξ 1, ξ 2] α +
            minkowskiLower u α * dotProduct u ![ξ₀, ξ 0, ξ 1, ξ 2]) * x α := by
            refine Finset.sum_congr rfl fun α _ ↦ by rw [heq α]
      _ = dotProduct ![ξ₀, ξ 0, ξ 1, ξ 2] x +
            dotProduct u ![ξ₀, ξ 0, ξ 1, ξ 2] * dotProduct (minkowskiLower u) x := by
            simp only [add_mul, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
            refine congrArg (_ + ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ = 0 := by rw [hx_xi, hx_u]; ring
  rw [LinearSecondOrderSystem.mem_amplitudeSpace_iff,
    relativisticPureRadiationFluid_pencil_eq_symbol ψ ξ₀ ξ]
  ext α
  rw [dissipativeSymbolMatrix_mulVec u hξ ξ₀ x α, hx_u, hroot_ev, hx_proj]
  simp

private lemma shearCovariantAmp_linearIndependent {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {v : QuasiState 3 4} (hv : v ∈ relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain) :
    LinearIndependent ℝ (fun i ↦ shearCovariantAmp ξ i v) := by
  let ψ := quasiU 3 4 v
  have hψ : ψ ∈ pureRadiationDomain := by simpa [ψ] using hv
  let u := radiationFourVelocity ψ
  let ξ₀ := -relativisticShearModeLam ξ v
  have hroot : (lorentzWavePoly u ξ (1 / 2)).IsRoot ξ₀ := by
    simpa [ξ₀, relativisticShearModeLam, u, ψ] using
      (lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1
  have hwave2 : (lorentzWavePoly u ξ (1 / 2)).eval ξ₀ = 0 := hroot
  rw [eval_lorentzWavePoly] at hwave2
  have hxi0_sq : ξ₀ ^ 2 ≤ 1 := by
    have : (u 0 * ξ₀ + lorentzSpatialDot u ξ) ^ 2 + ξ₀ ^ 2 = 1 := by linarith
    nlinarith [sq_nonneg (u 0 * ξ₀ + lorentzSpatialDot u ξ)]
  have hu0_pos : 0 < u 0 := radiationFourVelocity_0_pos hψ
  have hu0_ge_one : 1 ≤ u 0 := by
    have hn := minkowski_norm_radiationFourVelocity hψ
    have hsq : 1 ≤ u 0 ^ 2 := by linarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    nlinarith
  have hdot_lt : lorentzSpatialDot u ξ ^ 2 < 1 := by
    linarith [lorentzSpatialDot_sq_lt_third hψ hξ]
  have hc_pos : 0 < u 0 + ξ₀ * lorentzSpatialDot u ξ := by
    have hprod_sq : (ξ₀ * lorentzSpatialDot u ξ) ^ 2 < u 0 ^ 2 := by
      calc (ξ₀ * lorentzSpatialDot u ξ) ^ 2
          = ξ₀ ^ 2 * lorentzSpatialDot u ξ ^ 2 := by ring
        _ ≤ 1 * lorentzSpatialDot u ξ ^ 2 := by
            exact mul_le_mul_of_nonneg_right hxi0_sq (sq_nonneg _)
        _ < 1 := by linarith
        _ ≤ u 0 ^ 2 := by nlinarith
    nlinarith
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let e : Fin 3 → ℝ := fun k ↦ g 0 * shearSpatialBasis ξ 0 k + g 1 * shearSpatialBasis ξ 1 k
  have he_orth : ξ 0 * e 0 + ξ 1 * e 1 + ξ 2 * e 2 = 0 := by
    have o0 := shearSpatialBasis_orth hξ 0
    have o1 := shearSpatialBasis_orth hξ 1
    simp only [e]; linear_combination g 0 * o0 + g 1 * o1
  have hsp (k : Fin 3) :
      (u 0 + ξ₀ * lorentzSpatialDot u ξ) * e k -
        ξ₀ * (u 1 * e 0 + u 2 * e 1 + u 3 * e 2) * ξ k = 0 := by
    have hk := congrFun hg k.succ
    simp only [Fin.sum_univ_two, shearCovariantAmp] at hk
    change g 0 * ((u 0 + ξ₀ * lorentzSpatialDot u ξ) * shearSpatialBasis ξ 0 k -
          ξ₀ * (u 1 * shearSpatialBasis ξ 0 0 + u 2 * shearSpatialBasis ξ 0 1 +
            u 3 * shearSpatialBasis ξ 0 2) * ξ k) +
        g 1 * ((u 0 + ξ₀ * lorentzSpatialDot u ξ) * shearSpatialBasis ξ 1 k -
          ξ₀ * (u 1 * shearSpatialBasis ξ 1 0 + u 2 * shearSpatialBasis ξ 1 1 +
            u 3 * shearSpatialBasis ξ 1 2) * ξ k) = 0 at hk
    simp only [e]; linear_combination hk
  have he_sq : (u 0 + ξ₀ * lorentzSpatialDot u ξ) * (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) = 0 := by
    have s0 := congrArg (e 0 * ·) (hsp 0)
    have s1 := congrArg (e 1 * ·) (hsp 1)
    have s2 := congrArg (e 2 * ·) (hsp 2)
    linear_combination s0 + s1 + s2 + ξ₀ * (u 1 * e 0 + u 2 * e 1 + u 3 * e 2) * he_orth
  have hsq0 : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 0 := (mul_eq_zero.mp he_sq).resolve_left hc_pos.ne'
  have he_zero : e = 0 := funext fun k ↦ by
    fin_cases k
    · dsimp; nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
    · dsimp; nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
    · dsimp; nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
  exact Fintype.linearIndependent_iff.mp (shearSpatialBasis_linearIndependent hξ) g
    (by ext k; simpa [e, Fin.sum_univ_two] using congrFun he_zero k)

/-- The boosted transverse shear mode `(relativisticShearModeLam ξ, relativisticShearModeSpace ξ)`
is a smooth rank-2 mode (`IsSmoothQuasiModeOn`) on the entire open state domain
`relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain`. -/
theorem isSmoothQuasiModeOn_relativisticShearMode
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    relativisticPureRadiationFluid.toQuasisemilinear.IsSmoothQuasiModeOn
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain ξ
      (relativisticShearModeLam ξ) (relativisticShearModeSpace ξ) := by
  set S := relativisticPureRadiationFluid.toQuasisemilinear
  have hopen : IsOpen S.quasiDomain :=
    S.isOpen_quasiDomain (by simpa [S] using isOpen_pureRadiationDomain)
  let frame (i : Fin 2) (v : QuasiState 3 4) : QuasiState 3 4 :=
    zeroEndStateLin 3 4
      (liftAmplitudeLin (-relativisticShearModeLam ξ v) ξ (shearCovariantAmp ξ i v))
  have hframe_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (frame i) S.quasiDomain := by
    have hξ₀ : ContDiffOn ℝ ∞ (fun v ↦ -relativisticShearModeLam ξ v) S.quasiDomain :=
      (contDiffOn_relativisticShearModeLam hξ).neg
    have hamp := shearCovariantAmp_contDiffOn hξ i
    have hamp_coord (α : Fin 4) :
        ContDiffOn ℝ ∞ (fun v ↦ shearCovariantAmp ξ i v α) S.quasiDomain :=
      (contDiffOn_pi.mp hamp) α
    rw [contDiffOn_pi]; intro a; rcases a with (α | ⟨j, α⟩) | α
    · simp only [frame, zeroEndStateLin_inl, liftAmplitudeLin_inl]
      exact hξ₀.mul (hamp_coord α)
    · simp only [frame, zeroEndStateLin_inl, liftAmplitudeLin_inr]
      exact contDiffOn_const.mul (hamp_coord α)
    · simp only [frame, zeroEndStateLin_inr]; exact contDiffOn_const
  have hspan_ker : ∀ v ∈ S.quasiDomain,
      LinearIndependent ℝ (fun i ↦ frame i v) ∧
        Submodule.span ℝ (Set.range fun i ↦ frame i v) = relativisticShearModeSpace ξ v := by
    intro v hv
    let ψ := quasiU 3 4 v
    have hψ : ψ ∈ pureRadiationDomain := by simpa [S, ψ] using hv
    let u := radiationFourVelocity ψ
    obtain ⟨_, _, _, hev0, _, _, hpos_root, _⟩ :=
      lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)
    let ξ₀ := -relativisticShearModeLam ξ v
    have hξ₀_eq : ξ₀ = lorentzPosRoot u ξ (1 / 2) := by simp [ξ₀, relativisticShearModeLam, u, ψ]
    have hroot : (lorentzWavePoly u ξ (1 / 2)).IsRoot ξ₀ := by rw [hξ₀_eq]; exact hpos_root
    have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦
      hev0 ((congrArg (lorentzWavePoly u ξ (1 / 2)).eval h0).symm.trans hroot)
    have hq1_ne := (lorentzWavePoly_props hψ hξ (1 / 3) le_rfl (by norm_num)).1
    have hq2_ne := (lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)).1
    have hq3_ne := (lorentzWavePoly_props hψ hξ 1 (by norm_num) le_rfl).1
    have hdp := relativisticPureRadiationFluid_dispersionPoly ψ hψ hξ
    have hdisp_root : ((S.freeze ψ).dispersionPoly ξ).IsRoot ξ₀ := by
      rw [Polynomial.IsRoot, hdp]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow]
      rw [show (lorentzWavePoly u ξ (1 / 2)).eval ξ₀ = 0 from hroot]
      ring
    have hmult : ((S.freeze ψ).dispersionPoly ξ).rootMultiplicity ξ₀ = 2 := by
      have hq1_nz : (lorentzWavePoly u ξ (1 / 3)).eval ξ₀ ≠ 0 := fun h0 ↦
        lorentzWavePoly_roots_disjoint hψ hξ (by norm_num) hroot h0 rfl
      have hq3_nz : (lorentzWavePoly u ξ 1).eval ξ₀ ≠ 0 := fun h0 ↦
        lorentzWavePoly_roots_disjoint hψ hξ (by norm_num) hroot h0 rfl
      have hm1 : (lorentzWavePoly u ξ (1 / 3)).rootMultiplicity ξ₀ = 0 :=
        Polynomial.rootMultiplicity_eq_zero hq1_nz
      have hm3 : (lorentzWavePoly u ξ 1).rootMultiplicity ξ₀ = 0 :=
        Polynomial.rootMultiplicity_eq_zero hq3_nz
      have hroots2 := (lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.1
      have hne2 := (lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.1
      have hm2 : (lorentzWavePoly u ξ (1 / 2)).rootMultiplicity ξ₀ = 1 := by
        rw [← Polynomial.count_roots, hroots2, hξ₀_eq]
        simpa [u, ψ, Multiset.insert_eq_cons] using hne2
      rw [hdp,
        Polynomial.rootMultiplicity_mul
          (mul_ne_zero (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)) hq3_ne),
        Polynomial.rootMultiplicity_mul (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)),
        sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hq2_ne hq2_ne), hm1, hm2, hm3]
    have hfr_amp : Module.finrank ℝ ((S.freeze ψ).amplitudeSpace ξ₀ ξ) = 2 := by
      have hssdh := isPointwiseSSDH_relativisticPureRadiationFluid
      rw [QuasisemilinearSecondOrderSystem.isPointwiseSSDH_iff] at hssdh
      have hssdh' := hssdh ψ (by simpa [S, ψ] using hv)
      rw [LinearSecondOrderSystem.isSemiStrictlyDefinitelyHyperbolic_iff] at hssdh'
      rw [hssdh'.2.2.2 ξ hξ ξ₀ hdisp_root, hmult]
    have hli_amp := shearCovariantAmp_linearIndependent hξ hv
    have hle_amp : Submodule.span ℝ (Set.range fun i ↦ shearCovariantAmp ξ i v) ≤
        (S.freeze ψ).amplitudeSpace ξ₀ ξ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact shearCovariantAmp_mem_amplitudeSpace hξ hv i
    have hfr_span : Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun i ↦ shearCovariantAmp ξ i v)) = 2 := by
      rw [finrank_span_eq_card hli_amp, Fintype.card_fin]
    have hamp : Submodule.span ℝ (Set.range fun i ↦ shearCovariantAmp ξ i v) =
        (S.freeze ψ).amplitudeSpace ξ₀ ξ :=
      Submodule.eq_of_le_of_finrank_eq hle_amp (by rw [hfr_span, hfr_amp])
    let L := (zeroEndStateLin 3 4).comp (liftAmplitudeLin ξ₀ ξ)
    have hLinj := (zeroEndStateLin_injective 3 4).comp (liftAmplitudeLin_injective hξ₀_ne ξ)
    refine ⟨hli_amp.map' L (LinearMap.ker_eq_bot.mpr hLinj), ?_⟩
    calc Submodule.span ℝ (Set.range fun i ↦ frame i v)
        = (Submodule.span ℝ (Set.range fun i ↦ shearCovariantAmp ξ i v)).map L := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = relativisticShearModeSpace ξ v := by
            rw [hamp, Submodule.map_comp, relativisticShearModeSpace, ← S.quasiPencil_apply v ξ₀ ξ,
              S.ker_quasiPencil_of_ne_zero v hξ₀_ne ξ,
              LinearSecondOrderSystem.liftedAmplitudeSpace_def]
  rw [QuasisemilinearSecondOrderSystem.isSmoothQuasiModeOn_iff]
  refine ⟨hopen, Set.Subset.rfl, contDiffOn_relativisticShearModeLam hξ, fun v hv ↦ ⟨?_, rfl⟩,
    fun v₀ hv₀ ↦ ⟨S.quasiDomain, 2, frame, hopen, hv₀, Set.Subset.rfl, hframe_smooth, hspan_ker⟩⟩
  intro hbot; obtain ⟨hli, hsp⟩ := hspan_ker v hv
  exact hli.ne_zero 0 ((Submodule.mem_bot ℝ).mp (hbot ▸ hsp ▸ Submodule.subset_span ⟨0, rfl⟩))

/-- Linear degeneracy of the boosted $\nu = 2$ shear mode of `relativisticPureRadiationFluid`
for every propagation direction $\boldsymbol{\xi} \in S^2$. -/
theorem isLinearlyDegenerate_relativisticShearMode
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsLinearlyDegenerateModeOn
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain
      (relativisticShearModeLam ξ) (relativisticShearModeSpace ξ) :=
  relativisticPureRadiationFluid.corollary_1 hξ
    isPointwiseSSDH_relativisticPureRadiationFluid
    (isSmoothQuasiModeOn_relativisticShearMode hξ)

/-- Genuine state-dependence of the boosted shear speed: in direction $e_1 \in S^2$,
`relativisticShearModeLam` takes strictly distinct values at the rest state
$\psi_{\mathrm{rest}} = (1, 0, 0, 0)$ and the boosted state $\psi_{\mathrm{boost}} =
(1, \tfrac{1}{4}, 0, 0)$ inside `pureRadiationDomain`. -/
theorem relativisticShearModeLam_nonconstant :
    let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let v₀ : QuasiState 3 4 := uOnlyStateLin 3 4 ![1, 0, 0, 0]
    let v₁ : QuasiState 3 4 := uOnlyStateLin 3 4 ![1, 1 / 4, 0, 0]
    ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      v₀ ∈ relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain ∧
      v₁ ∈ relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain ∧
      relativisticShearModeLam ξ v₀ ≠ relativisticShearModeLam ξ v₁ := by
  intro ξ v₀ v₁
  have hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp [ξ]
  have hU₀ : quasiU 3 4 v₀ = ![1, 0, 0, 0] := by ext α; simp [v₀]
  have hU₁ : quasiU 3 4 v₁ = ![1, 1 / 4, 0, 0] := by ext α; simp [v₁]
  have hψ₀ : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ pureRadiationDomain := by
    rw [mem_pureRadiationDomain_iff]; norm_num
  have hψ₁ : (![1, 1 / 4, 0, 0] : Fin 4 → ℝ) ∈ pureRadiationDomain := by
    rw [mem_pureRadiationDomain_iff]; norm_num
  refine ⟨hξ, by simpa [hU₀] using hψ₀, by simpa [hU₁] using hψ₁, fun heq ↦ ?_⟩
  let r₀ := lorentzPosRoot (radiationFourVelocity ![1, 0, 0, 0]) ξ (1 / 2)
  have hu0 : radiationFourVelocity ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
    ext α
    fin_cases α <;>
      simp [radiationFourVelocity_apply, radiationTemp_apply, godunovLorentzSq_apply]
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀, lorentzPosRoot]; rw [hu0]
    simp only [lorentzWaveA, lorentzWaveB, lorentzWaveC, lorentzSpatialDot,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]; positivity
  have hroot0 : (lorentzWavePoly (radiationFourVelocity ![1, 0, 0, 0]) ξ (1 / 2)).IsRoot r₀ :=
    (lorentzWavePoly_props hψ₀ hξ (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1
  have hr1_eq : r₀ = lorentzPosRoot (radiationFourVelocity ![1, 1 / 4, 0, 0]) ξ (1 / 2) := by
    simpa [relativisticShearModeLam, hU₀, hU₁, r₀] using neg_inj.mp heq
  have hroot1 :
      (lorentzWavePoly (radiationFourVelocity ![1, 1 / 4, 0, 0]) ξ (1 / 2)).IsRoot r₀ :=
    hr1_eq.symm ▸ (lorentzWavePoly_props hψ₁ hξ (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1
  rw [Polynomial.IsRoot, eval_lorentzWavePoly] at hroot0 hroot1
  have hr₀_sq : r₀ ^ 2 = 1 / 2 := by
    rw [hu0] at hroot0
    simp only [Matrix.cons_val_zero, lorentzSpatialDot, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero, one_mul] at hroot0; linarith
  set θ₁ := radiationTemp ![1, 1 / 4, 0, 0]
  have hθ₁_pos : 0 < θ₁ := radiationTemp_pos hψ₁
  have hθ₁_gt_one : 1 < θ₁ := by
    have hn := radiationTemp_sq_mul_godunovLorentzSq hψ₁
    have hg1 : godunovLorentzSq ![1, 1 / 4, 0, 0] = 15 / 16 := by
      simp [godunovLorentzSq_apply]; norm_num
    rw [hg1] at hn; nlinarith [hθ₁_pos, hn]
  have hξ0 : ξ 0 = 1 := by simp [ξ]
  have hdot1 : lorentzSpatialDot (radiationFourVelocity ![1, 1 / 4, 0, 0]) ξ =
      (1 / 4 : ℝ) * θ₁ := by
    simp [lorentzSpatialDot, radiationFourVelocity_apply, θ₁, hξ0]; ring
  have hu1_0 : radiationFourVelocity ![1, 1 / 4, 0, 0] 0 = θ₁ := by
    simp [radiationFourVelocity_apply, θ₁]
  rw [hu1_0, hdot1] at hroot1
  have hgt : r₀ < θ₁ * r₀ + (1 / 4 : ℝ) * θ₁ := by nlinarith [hr₀_pos, hθ₁_gt_one, hθ₁_pos]
  linarith [hr₀_sq, show r₀ ^ 2 < (θ₁ * r₀ + (1 / 4 : ℝ) * θ₁) ^ 2 by nlinarith [hr₀_pos, hgt],
    hroot1]

end Papers.arxiv_2406_00719
