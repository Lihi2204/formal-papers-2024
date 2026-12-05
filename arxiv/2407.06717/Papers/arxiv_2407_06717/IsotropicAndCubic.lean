module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Acoustic axes conditions
   revised", arXiv:2407.06717 (v1), https://arxiv.org/abs/2407.06717. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import Papers.arxiv_2407_06717.PolarizationAndEquiv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applications: Isotropic Media and Cubic Crystals

Formalization of Sections 7.1 and 7.2 (including Figure 3) of Yakov Itin, *Acoustic axes
conditions revised* (`arXiv:2407.06717v1`), under standard Lean axioms.

## Main declarations

- **Isotropic media (Section 7.1)**: `isotropicTensor`, `isHookeTensor_isotropicTensor`,
  `voigtMatrixOfTensor_isotropicTensor_posDef_iff`, `christoffelTensor_isotropic`,
  `traceParam_isotropic`, `reducedChristoffel_isotropic`, `reducedChristoffel_isotropic_pol`,
  `speedParam_isotropic`, `isotropic_isAcousticAxis`, `isotropic_polarization_iff`,
  `isotropic_wave_speeds`, `isotropic_isProlateAxis_iff`, `isotropic_posDef_iff`,
  `isotropic_stability_implies_posDef`, `exists_isotropic_posDef_not_stable`,
  `isotropic_reduced_sq`, `isotropic_reduced_cube`, `isotropic_reduced_traces_and_discriminant`.
- **Cubic crystals (Section 7.2)**: `cubicTensor`, `isHookeTensor_cubicTensor`,
  `cubicTensor_isotropic_eq`, `voigtMatrixOfTensor_cubicTensor`, `cubic_bornStability_iff`,
  `christoffelTensor_cubic_apply`, `traceParam_cubic`, `reducedChristoffel_cubic_apply`,
  `IsCoordAxisDir`, `IsBodyDiagDir`, `cubic_coordAxis_isAcousticAxis`,
  `cubic_bodyDiag_isAcousticAxis`, `cubic_isAcousticAxis_iff`,
  `cubic_isAcousticAxis_iff_of_bornStable`, `bornStability_implies_cubic_axis_bounds`,
  `cubic_fig3_dimensionless_bounds`, `exists_cubic_axis_bounds_not_bornStable`, and
  `exists_anisotropic_bornStable_cubic_crystal`.

## Source correspondence and errata

Section 7.1 (`iso1`–`iso4x`, wave speeds, stability comparison, discriminant traces) and
Section 7.2 (`cub-Cau-Christof`–`bound2`, Born's stability criterion, Figure 3 `Slide2.JPG`).
- Line 1047 prints $v_L^2 = (2\mu + \lambda)/(3\rho)$ instead of $(\lambda + 2\mu)/\rho$;
  `isotropic_wave_speeds` proves the exact identity $\gamma - 2\sigma = (\lambda + 2\mu)/\rho$.
- Lines 1054–1058 omit $\rho$ in $\mathbf{Y}^2, \mathbf{Y}^3, \mathrm{tr}\,\mathbf{Y}^2,
  \mathrm{tr}\,\mathbf{Y}^3$; the theorems below retain exact $\rho$-dependence.
- Line 1068 (`cub-Cau-Christof`) prints $\gamma n_1 n_2$ in the $(2, 1)$ entry instead of
  $\delta n_1 n_2$; `christoffelTensor_cubic_apply` proves the symmetric tensor with $\delta$.
-/

@[expose] public section

namespace Papers.arxiv_2407_06717

open Matrix

/-! ### Private Algebraic Helpers -/

private lemma dotProduct_fin_three (u v : Fin 3 → ℝ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma ne_zero_of_dotProduct_eq_one {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) : n ≠ 0 := by
  intro h0; rw [h0] at hn; simp at hn

private lemma vecMulVec_mulVec (q v : Fin 3 → ℝ) :
    Matrix.vecMulVec q q *ᵥ v = (dotProduct q v) • q := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma vecMulVec_sq_of_unit_dir {q : Fin 3 → ℝ} (hq : dotProduct q q = 1) :
    Matrix.vecMulVec q q * Matrix.vecMulVec q q = Matrix.vecMulVec q q := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc
    ∑ k : Fin 3, q i * q k * (q k * q j) = q i * q j * ∑ k : Fin 3, q k * q k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = q i * q j := by change q i * q j * dotProduct q q = q i * q j; rw [hq, mul_one]

private lemma speedParam_polarization (σ : ℝ) {q : Fin 3 → ℝ} (hq : dotProduct q q = 1) :
    speedParam (σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q)) = σ := by
  by_cases hσ : σ = 0
  · subst hσ; simp [speedParam_def]
  · set Y : Matrix (Fin 3) (Fin 3) ℝ :=
      σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q)
    have hYsymm : Y.IsSymm := (Matrix.isSymm_one.sub (by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm])).smul σ
    have hYtr : Y.trace = 0 := by
      have htrq : (Matrix.vecMulVec q q).trace = 1 := by
        simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using hq
      rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
        Fintype.card_fin, htrq]
      simp [smul_eq_mul]
    have hY0 : Y ≠ 0 := by
      intro h0
      have hmul : Y *ᵥ q = (-2 * σ) • q := (polarization_is_single_eigenvector hq rfl).1
      rw [h0, Matrix.zero_mulVec] at hmul
      have hd := congrArg (dotProduct q) hmul
      rw [dotProduct_zero, dotProduct_smul, smul_eq_mul, hq, mul_one] at hd
      exact hσ (by linarith)
    have hmin : Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      have hP2 := vecMulVec_sq_of_unit_dir hq
      have hsq : Y ^ 2 = σ ^ 2 • ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (3 : ℝ) • Matrix.vecMulVec q q) := by
        dsimp only [Y]; rw [smul_pow]; congr 1
        rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hP2]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsq]; ext i j
      simp only [Y, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]; ring
    exact (eq_speedParam_of_minpoly_eq hYsymm hYtr hY0 hmin).symm

private lemma isAcousticAxis_of_polarization {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.IsSymm)
    {σ : ℝ} {q : Fin 3 → ℝ} (hq : dotProduct q q = 1)
    (hY : reducedChristoffel Γ =
      σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q)) :
    IsAcousticAxis Γ := by
  rw [isAcousticAxis_iff_reduced,
    isAcousticAxis_iff_polarization (isSymm_reducedChristoffel hΓ) (trace_reducedChristoffel Γ)]
  exact ⟨σ, q, hq, hY⟩

private lemma polarization_mulVec_christoffel {Γ : Matrix (Fin 3) (Fin 3) ℝ} {σ : ℝ}
    {n : Fin 3 → ℝ} (hn : dotProduct n n = 1)
    (hY : reducedChristoffel Γ =
      σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec n n)) :
    Γ *ᵥ n = (traceParam Γ - 2 * σ) • n ∧ IsPureLongitudinal Γ n := by
  have hYmul := (polarization_is_single_eigenvector hn hY).1
  have hΓmul : Γ *ᵥ n = (traceParam Γ - 2 * σ) • n := by
    conv_lhs => rw [christoffel_eq_reduced_add_traceParam Γ]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hYmul, ← add_smul]
    congr 1; ring
  exact ⟨hΓmul, ne_zero_of_dotProduct_eq_one hn, traceParam Γ - 2 * σ, hΓmul⟩

private lemma speedParam_bounds_iff_add_sub {γ σ : ℝ} :
    (-γ < σ ∧ σ < γ / 2) ↔ 0 < γ + σ ∧ 0 < γ - 2 * σ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma div_neg_iff_of_pos {a b : ℝ} (hb : 0 < b) : a / b < 0 ↔ a < 0 := by
  rw [div_neg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith, fun h ↦ Or.inr ⟨h, hb⟩⟩

/-- Sylvester positive-definiteness criterion for the symmetric $3 \times 3$ cubic normal block. -/
private lemma posDef_cubicNormalBlock_iff (c11 c12 : ℝ) :
    (Matrix.of ![![c11, c12, c12], ![c12, c11, c12], ![c12, c12, c11]] :
        Matrix (Fin 3) (Fin 3) ℝ).PosDef ↔
      0 < c11 - c12 ∧ 0 < c11 + 2 * c12 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![c11, c12, c12], ![c12, c11, c12], ![c12, c12, c11]]
  have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = (c11 - c12) ^ 2 * (c11 + 2 * c12) := by
    rw [Matrix.det_fin_three]; simp [A]; ring
  change A.PosDef ↔ _
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff, hdet]
  change (A.IsSymm ∧ 0 < c11 ∧ 0 < c11 * c11 - c12 * c12 ∧ 0 < (c11 - c12) ^ 2 * (c11 + 2 * c12))
    ↔ _
  refine ⟨fun ⟨_, hc11, hΔ2, hΔ3⟩ ↦ ?_, fun ⟨hsub, h2⟩ ↦
    ⟨hsymm, by linarith, by nlinarith, mul_pos (sq_pos_of_pos hsub) h2⟩⟩
  have hsub : 0 < c11 - c12 := by by_contra hle; push Not at hle; nlinarith
  have hsq : 0 < (c11 - c12) ^ 2 := sq_pos_of_pos hsub
  have h2 : 0 < c11 + 2 * c12 := by by_contra hle; push Not at hle; nlinarith
  exact ⟨hsub, h2⟩

/-! ### 1. Isotropic Media (Section 7.1) -/

/-- The isotropic fourth-order elasticity tensor parameterized by Lamé moduli $\lambda$ and $\mu$,
defined directly on `Elasticity.isotropicElasticity` with $K = \lambda + \frac{2}{3}\mu$ and
$G = \mu$ (Eq. `iso1`). -/
noncomputable def isotropicTensor (lam mu : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  Elasticity.isotropicElasticity (lam + (2 / 3 : ℝ) * mu) mu

theorem isotropicTensor_def (lam mu : ℝ) :
    isotropicTensor lam mu = Elasticity.isotropicElasticity (lam + (2 / 3 : ℝ) * mu) mu := rfl

/-- Explicit index formula $C^{ijkl} = \lambda \delta^{ij}\delta^{kl} +
\mu(\delta^{ik}\delta^{jl} + \delta^{il}\delta^{jk})$ (Eq. `iso1`). -/
@[simp]
theorem isotropicTensor_apply (lam mu : ℝ) (i j k l : Fin 3) :
    isotropicTensor lam mu i j k l =
      lam * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) +
        mu * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) := by
  rw [isotropicTensor_def, Elasticity.isotropicElasticity_fin_three_apply]; ring

/-- The isotropic elasticity tensor satisfies both minor and major Hooke symmetries. -/
theorem isHookeTensor_isotropicTensor (lam mu : ℝ) :
    Elasticity.IsHookeTensor (isotropicTensor lam mu) := by
  rw [isotropicTensor_def, Elasticity.isotropicElasticity_def, Elasticity.isHookeTensor_iff]
  exact ⟨Elasticity.hasMinorSymm_isotropicTensor _ _,
    Elasticity.hasMajorSymm_isotropicTensor _ _⟩

/-- Block-diagonal Voigt stiffness matrix of `isotropicTensor lam mu`. -/
theorem voigtMatrixOfTensor_isotropicTensor (lam mu : ℝ) :
    Elasticity.voigtMatrixOfTensor (isotropicTensor lam mu) =
      Elasticity.orthotropicBlockMatrix
        (Matrix.of ![![lam + 2 * mu, lam, lam], ![lam, lam + 2 * mu, lam],
          ![lam, lam, lam + 2 * mu]])
        mu mu mu := by
  rw [Elasticity.orthotropicBlockMatrix_def]; ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Elasticity.voigtMatrixOfTensor_apply, isotropicTensor_apply] <;> ring

/-- Hooke / Born elastic stability criterion for an isotropic medium: the $6 \times 6$ Voigt
stiffness matrix is positive definite iff $\lambda + \frac{2}{3}\mu > 0$ and $\mu > 0$. -/
theorem voigtMatrixOfTensor_isotropicTensor_posDef_iff (lam mu : ℝ) :
    (Elasticity.voigtMatrixOfTensor (isotropicTensor lam mu)).PosDef ↔
      0 < lam + (2 / 3 : ℝ) * mu ∧ 0 < mu := by
  rw [voigtMatrixOfTensor_isotropicTensor, Elasticity.posDef_orthotropicBlockMatrix_iff,
    posDef_cubicNormalBlock_iff]
  exact ⟨fun ⟨⟨_, h2⟩, hmu, _, _⟩ ↦ ⟨by linarith, hmu⟩,
    fun ⟨hbulk, hmu⟩ ↦ ⟨⟨by linarith, by linarith⟩, hmu, hmu, hmu⟩⟩

/-- Christoffel tensor of an isotropic elastic medium along a unit wave-normal vector `n`:
$\Gamma = \rho^{-1}(\mu \mathbf{I} + (\lambda + \mu) n \otimes n)$ (Eq. `iso-chris`). -/
theorem christoffelTensor_isotropic (lam mu ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    christoffelTensor (isotropicTensor lam mu) ρ n =
      ρ⁻¹ • (mu • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (lam + mu) • Matrix.vecMulVec n n) := by
  ext i l; rw [christoffelTensor_def, isotropicTensor_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    Elasticity.acousticTensor_isotropicElasticity_apply, Fintype.card_fin, Nat.cast_ofNat, hn,
    smul_eq_mul]; ring

/-- Trace parameter $\gamma = \frac{1}{3}\,\mathrm{tr}\,\Gamma = (4\mu + \lambda)/(3\rho)$. -/
theorem traceParam_isotropic (lam mu ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    traceParam (christoffelTensor (isotropicTensor lam mu) ρ n) = (4 * mu + lam) / (3 * ρ) := by
  rw [traceParam_def, christoffelTensor_isotropic lam mu ρ hn, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    show (Matrix.vecMulVec n n).trace = 1 by
      simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using hn]
  simp only [Nat.cast_ofNat, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring

/-- Reduced (traceless) Christoffel tensor of an isotropic medium:
$\mathbf{Y} = \frac{\lambda + \mu}{\rho}(n \otimes n - \frac{1}{3}\mathbf{I})$ (Eq. `iso3`). -/
theorem reducedChristoffel_isotropic (lam mu ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n) =
      ((lam + mu) / ρ) • (Matrix.vecMulVec n n - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [reducedChristoffel_eq, traceParam_isotropic lam mu ρ hn,
    christoffelTensor_isotropic lam mu ρ hn]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_inv]; ring

/-- Explicit polarization representation of the reduced isotropic Christoffel tensor:
$\mathbf{Y} = -\frac{\lambda + \mu}{3\rho}(\mathbf{I} - 3\, n \otimes n)$. -/
theorem reducedChristoffel_isotropic_pol (lam mu ρ : ℝ) {n : Fin 3 → ℝ}
    (hn : dotProduct n n = 1) :
    reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n) =
      (-(lam + mu) / (3 * ρ)) •
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec n n) := by
  rw [reducedChristoffel_isotropic lam mu ρ hn]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

/-- Speed parameter $\sigma = -(\lambda + \mu)/(3\rho)$ of an isotropic medium along unit `n`. -/
theorem speedParam_isotropic (lam mu ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    speedParam (reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n)) =
      -(lam + mu) / (3 * ρ) := by
  rw [reducedChristoffel_isotropic_pol lam mu ρ hn]; exact speedParam_polarization _ hn

/-- Every unit direction `n` is an acoustic axis in an isotropic elastic medium. -/
theorem isotropic_isAcousticAxis (lam mu ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    IsAcousticAxis (christoffelTensor (isotropicTensor lam mu) ρ n) :=
  isAcousticAxis_of_polarization
    (isSymm_christoffelTensor
      (Elasticity.isHookeTensor_iff.mp (isHookeTensor_isotropicTensor lam mu)).2 ρ n)
    hn (reducedChristoffel_isotropic_pol lam mu ρ hn)

/-- Polarization uniqueness for isotropic media (Eqs. `iso4`–`iso4x`): for unit `n`, `q` and
$\lambda + \mu \ne 0$, $\rho \ne 0$, the polarization equation holds iff $q = \pm n$ and
$\sigma = -(\lambda + \mu)/(3\rho)$. -/
theorem isotropic_polarization_iff {lam mu ρ σ : ℝ} {n q : Fin 3 → ℝ}
    (hn : dotProduct n n = 1) (hq : dotProduct q q = 1) (hlm : lam + mu ≠ 0) (hρ : ρ ≠ 0) :
    reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n) =
        σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q) ↔
      (q = n ∨ q = -n) ∧ σ = -(lam + mu) / (3 * ρ) := by
  have hpol := reducedChristoffel_isotropic_pol lam mu ρ hn
  constructor
  · intro h
    have hY0 : reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n) ≠ 0 := by
      intro h0; have hmul := (polarization_is_single_eigenvector hn hpol).1
      rw [h0, Matrix.zero_mulVec] at hmul
      have hd := congrArg (dotProduct n) hmul
      rw [dotProduct_zero, dotProduct_smul, smul_eq_mul, hn, mul_one] at hd
      have hdiv : -(lam + mu) / (3 * ρ) ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr hlm) (mul_ne_zero (by norm_num) hρ)
      exact hdiv (by linarith)
    obtain ⟨hσ, hqn⟩ := polarization_unique_of_ne_zero hY0 hq hn h hpol
    exact ⟨hqn, hσ⟩
  · rintro ⟨rfl | rfl, rfl⟩
    · exact hpol
    · rw [hpol]; congr 2; ext i j; simp [Matrix.vecMulVec_apply]

/-- Wave speeds and eigenpolarizations of an isotropic elastic medium: double shear speed squared
$\gamma + \sigma = \mu / \rho$ (eigenvectors orthogonal to `n`) and single longitudinal speed
squared $\gamma - 2\sigma = (\lambda + 2\mu)/\rho$ (longitudinal eigenvector `n`). -/
theorem isotropic_wave_speeds (lam mu ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    let Γ := christoffelTensor (isotropicTensor lam mu) ρ n
    traceParam Γ + speedParam (reducedChristoffel Γ) = mu / ρ ∧
      traceParam Γ - 2 * speedParam (reducedChristoffel Γ) = (lam + 2 * mu) / ρ ∧
      Γ *ᵥ n = ((lam + 2 * mu) / ρ) • n ∧
      IsPureLongitudinal Γ n ∧
      ∀ v : Fin 3 → ℝ, dotProduct n v = 0 → Γ *ᵥ v = (mu / ρ) • v := by
  intro Γ
  have hγ : traceParam Γ = (4 * mu + lam) / (3 * ρ) := traceParam_isotropic lam mu ρ hn
  have hσ : speedParam (reducedChristoffel Γ) = -(lam + mu) / (3 * ρ) :=
    speedParam_isotropic lam mu ρ hn
  have hS : traceParam Γ + speedParam (reducedChristoffel Γ) = mu / ρ := by
    rw [hγ, hσ]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hL : traceParam Γ - 2 * speedParam (reducedChristoffel Γ) = (lam + 2 * mu) / ρ := by
    rw [hγ, hσ]; simp only [div_eq_mul_inv, mul_inv]; ring
  obtain ⟨hlong, hpl⟩ :=
    polarization_mulVec_christoffel hn (reducedChristoffel_isotropic_pol lam mu ρ hn)
  rw [← hσ, hL] at hlong
  refine ⟨hS, hL, hlong, hpl, fun v hv ↦ ?_⟩
  dsimp only [Γ]
  rw [christoffelTensor_isotropic lam mu ρ hn, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, hv, zero_smul,
    smul_zero, add_zero, smul_smul, div_eq_mul_inv, mul_comm]

/-- For $\rho > 0$, every acoustic axis of an isotropic medium is prolate iff $\lambda + \mu > 0$.
-/
theorem isotropic_isProlateAxis_iff {lam mu ρ : ℝ} {n : Fin 3 → ℝ} (hn : dotProduct n n = 1)
    (hρ : 0 < ρ) :
    IsProlateAxis (reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n)) ↔
      0 < lam + mu := by
  have hax := isAcousticAxis_iff_reduced.mp (isotropic_isAcousticAxis lam mu ρ hn)
  rw [isProlateAxis_iff, speedParam_isotropic lam mu ρ hn, div_neg_iff_of_pos (by linarith)]
  simp only [hax, true_and, neg_lt_zero]

/-- Positive definiteness of the isotropic Christoffel tensor holds iff $\mu > 0$ and
$\lambda + 2\mu > 0$. -/
theorem isotropic_posDef_iff {lam mu ρ : ℝ} {n : Fin 3 → ℝ} (hn : dotProduct n n = 1)
    (hρ : 0 < ρ) :
    (christoffelTensor (isotropicTensor lam mu) ρ n).PosDef ↔ 0 < mu ∧ 0 < lam + 2 * mu := by
  have hΓsymm := isSymm_christoffelTensor
    (Elasticity.isHookeTensor_iff.mp (isHookeTensor_isotropicTensor lam mu)).2 ρ n
  obtain ⟨hS, hL, _, _, _⟩ := isotropic_wave_speeds lam mu ρ hn
  rw [posDef_iff_speedParam_bounds hΓsymm (isotropic_isAcousticAxis lam mu ρ hn),
    speedParam_bounds_iff_add_sub, hS, hL, div_pos_iff_of_pos_right hρ,
    div_pos_iff_of_pos_right hρ]

/-- Voigt elastic stability ($\lambda + \frac{2}{3}\mu > 0, \mu > 0$) implies positive definiteness
of the isotropic Christoffel tensor along every unit direction. -/
theorem isotropic_stability_implies_posDef {lam mu ρ : ℝ} {n : Fin 3 → ℝ}
    (hstab : (Elasticity.voigtMatrixOfTensor (isotropicTensor lam mu)).PosDef)
    (hρ : 0 < ρ) (hn : dotProduct n n = 1) :
    (christoffelTensor (isotropicTensor lam mu) ρ n).PosDef := by
  obtain ⟨hbulk, hmu⟩ := (voigtMatrixOfTensor_isotropicTensor_posDef_iff lam mu).mp hstab
  exact (isotropic_posDef_iff hn hρ).mpr ⟨hmu, by linarith⟩

/-- Strictness witness (Section 7.1, line 1050): $\mu > 0, \lambda + 2\mu > 0$ is strictly weaker
than Voigt elastic stability $\mu > 0, \lambda + \frac{2}{3}\mu > 0$. -/
theorem exists_isotropic_posDef_not_stable :
    ∃ lam mu : ℝ,
      (∀ (ρ : ℝ) (n : Fin 3 → ℝ), 0 < ρ → dotProduct n n = 1 →
        (christoffelTensor (isotropicTensor lam mu) ρ n).PosDef) ∧
      ¬ (Elasticity.voigtMatrixOfTensor (isotropicTensor lam mu)).PosDef := by
  refine ⟨-1, 1, fun ρ n hρ hn ↦ (isotropic_posDef_iff hn hρ).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [voigtMatrixOfTensor_isotropicTensor_posDef_iff]; rintro ⟨hbulk, _⟩; linarith

/-- Square of the reduced isotropic Christoffel tensor (exact with mass density $\rho$):
$\mathbf{Y}^2 = \frac{(\lambda + \mu)^2}{3\rho^2}(n \otimes n + \frac{1}{3}\mathbf{I})$. -/
theorem isotropic_reduced_sq (lam mu ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n) ^ 2 =
      ((lam + mu) ^ 2 / (3 * ρ ^ 2)) •
        (Matrix.vecMulVec n n + (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hP2 := vecMulVec_sq_of_unit_dir hn
  rw [reducedChristoffel_isotropic lam mu ρ hn, smul_pow,
    sq (Matrix.vecMulVec n n - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)),
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, div_eq_mul_inv,
    mul_inv]; ring

/-- Cube of the reduced isotropic Christoffel tensor (exact with mass density $\rho$):
$\mathbf{Y}^3 = \frac{(\lambda + \mu)^3}{3\rho^3}(n \otimes n - \frac{1}{9}\mathbf{I})$. -/
theorem isotropic_reduced_cube (lam mu ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n) ^ 3 =
      ((lam + mu) ^ 3 / (3 * ρ ^ 3)) •
        (Matrix.vecMulVec n n - (1 / 9 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hP2 := vecMulVec_sq_of_unit_dir hn
  rw [pow_succ, isotropic_reduced_sq lam mu ρ hn, reducedChristoffel_isotropic lam mu ρ hn,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, div_eq_mul_inv,
    mul_inv]; ring

/-- Exact quadratic and cubic traces of the reduced isotropic Christoffel tensor and identical
satisfaction of $6(\mathrm{tr}\,\mathbf{Y}^3)^2 = (\mathrm{tr}\,\mathbf{Y}^2)^3$. -/
theorem isotropic_reduced_traces_and_discriminant (lam mu ρ : ℝ) {n : Fin 3 → ℝ}
    (hn : dotProduct n n = 1) :
    let Y := reducedChristoffel (christoffelTensor (isotropicTensor lam mu) ρ n)
    (Y ^ 2).trace = (2 / 3 : ℝ) * (lam + mu) ^ 2 / ρ ^ 2 ∧
      (Y ^ 3).trace = (2 / 9 : ℝ) * (lam + mu) ^ 3 / ρ ^ 3 ∧
      6 * (Y ^ 3).trace ^ 2 = (Y ^ 2).trace ^ 3 := by
  intro Y
  have htrP : (Matrix.vecMulVec n n).trace = 1 := by
    simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using hn
  have htr2 : (Y ^ 2).trace = (2 / 3 : ℝ) * (lam + mu) ^ 2 / ρ ^ 2 := by
    dsimp only [Y]; rw [isotropic_reduced_sq lam mu ρ hn, Matrix.trace_smul, Matrix.trace_add,
      htrP, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [Nat.cast_ofNat, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
  have htr3 : (Y ^ 3).trace = (2 / 9 : ℝ) * (lam + mu) ^ 3 / ρ ^ 3 := by
    dsimp only [Y]; rw [isotropic_reduced_cube lam mu ρ hn, Matrix.trace_smul, Matrix.trace_sub,
      htrP, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [Nat.cast_ofNat, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
  exact ⟨htr2, htr3, by rw [htr2, htr3]; ring⟩

/-! ### 2. Cubic System (Section 7.2) -/

/-- Fourth-order Hooke elasticity tensor of a cubic crystal with Voigt moduli $C_{11}$, $C_{12}$,
and $C_{44}$. -/
def cubicTensor (c11 c12 c44 : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  fun i j k l ↦
    c12 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) +
      c44 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) +
      (c11 - c12 - 2 * c44) * (if i = j ∧ j = k ∧ k = l then 1 else 0)

theorem cubicTensor_def (c11 c12 c44 : ℝ) :
    cubicTensor c11 c12 c44 = fun i j k l ↦
      c12 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) +
        c44 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) +
        (c11 - c12 - 2 * c44) * (if i = j ∧ j = k ∧ k = l then 1 else 0) := rfl

@[simp]
theorem cubicTensor_apply (c11 c12 c44 : ℝ) (i j k l : Fin 3) :
    cubicTensor c11 c12 c44 i j k l =
      c12 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) +
        c44 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) +
        (c11 - c12 - 2 * c44) * (if i = j ∧ j = k ∧ k = l then 1 else 0) := rfl

private def cubicDiag4 : Elasticity.FourthOrderTensor (Fin 3) :=
  fun i j k l ↦ if i = j ∧ j = k ∧ k = l then 1 else 0

private lemma cubicTensor_eq_isotropic_add (c11 c12 c44 : ℝ) :
    cubicTensor c11 c12 c44 = isotropicTensor c12 c44 + (c11 - c12 - 2 * c44) • cubicDiag4 := by
  funext i j k l
  simp only [cubicTensor_apply, Pi.add_apply, Pi.smul_apply, isotropicTensor_apply, cubicDiag4,
    smul_eq_mul]

/-- The cubic elasticity tensor satisfies both minor and major Hooke symmetries. -/
theorem isHookeTensor_cubicTensor (c11 c12 c44 : ℝ) :
    Elasticity.IsHookeTensor (cubicTensor c11 c12 c44) := by
  have hmin_d : Elasticity.HasMinorSymm cubicDiag4 := Elasticity.hasMinorSymm_iff.mpr
    fun i j k l ↦ ⟨by simp only [cubicDiag4, show (j = i ∧ i = k ∧ k = l) ↔
        (i = j ∧ j = k ∧ k = l) from ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h1.symm ▸ h2, h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h1 ▸ h2, h3⟩⟩],
      by simp only [cubicDiag4, show (i = j ∧ j = l ∧ l = k) ↔ (i = j ∧ j = k ∧ k = l) from
        ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3 ▸ h2, h3.symm⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.trans h3, h3.symm⟩⟩]⟩
  have hmaj_d : Elasticity.HasMajorSymm cubicDiag4 := Elasticity.hasMajorSymm_iff.mpr
    fun i j k l ↦ by simp only [cubicDiag4, show (k = l ∧ l = i ∧ i = j) ↔
      (i = j ∧ j = k ∧ k = l) from
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h3.symm.trans (h2.symm.trans h1.symm), h1⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h3, (h1.trans (h2.trans h3)).symm, h1⟩⟩]
  have hiso := Elasticity.isHookeTensor_iff.mp (isHookeTensor_isotropicTensor c12 c44)
  rw [cubicTensor_eq_isotropic_add, Elasticity.isHookeTensor_iff]
  exact ⟨Elasticity.hasMinorSymm_add hiso.1 (Elasticity.hasMinorSymm_smul _ hmin_d),
    Elasticity.hasMajorSymm_add hiso.2 (Elasticity.hasMajorSymm_smul _ hmaj_d)⟩

/-- Isotropic specialization ($\xi = 1$, $C_{11} = \lambda + 2\mu$, $C_{12} = \lambda$,
$C_{44} = \mu$) of the cubic elasticity tensor. -/
theorem cubicTensor_isotropic_eq (lam mu : ℝ) :
    cubicTensor (lam + 2 * mu) lam mu = isotropicTensor lam mu := by
  funext i j k l; simp only [cubicTensor_apply, isotropicTensor_apply]; ring

/-- Block-diagonal Voigt stiffness matrix of `cubicTensor c11 c12 c44`. -/
theorem voigtMatrixOfTensor_cubicTensor (c11 c12 c44 : ℝ) :
    Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44) =
      Elasticity.orthotropicBlockMatrix
        (Matrix.of ![![c11, c12, c12], ![c12, c11, c12], ![c12, c12, c11]])
        c44 c44 c44 := by
  rw [Elasticity.orthotropicBlockMatrix_def]; ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Elasticity.voigtMatrixOfTensor_apply, cubicTensor_apply] <;> ring

/-- Born's stability criterion for cubic crystals (Section 7.2, line 1149): the $6 \times 6$ Voigt
stiffness matrix is positive definite iff $C_{11} - C_{12} > 0$, $C_{11} + 2 C_{12} > 0$, and
$C_{44} > 0$. -/
theorem cubic_bornStability_iff (c11 c12 c44 : ℝ) :
    (Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44)).PosDef ↔
      0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44 := by
  rw [voigtMatrixOfTensor_cubicTensor, Elasticity.posDef_orthotropicBlockMatrix_iff,
    posDef_cubicNormalBlock_iff]
  tauto

/-- Closed-form Christoffel tensor of a cubic crystal along unit `n` (Eq. `cub-Cau-Christof`). -/
theorem christoffelTensor_cubic_apply (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ}
    (hn : dotProduct n n = 1) (i l : Fin 3) :
    christoffelTensor (cubicTensor c11 c12 c44) ρ n i l =
      if i = l then ρ⁻¹ * ((c11 - c44) * n i ^ 2 + c44)
      else ρ⁻¹ * ((c12 + c44) * n i * n l) := by
  have hdiag : Elasticity.acousticTensor cubicDiag4 n i l = if i = l then n i ^ 2 else 0 := by
    rw [Elasticity.acousticTensor_apply]
    by_cases hil : i = l
    · subst hil; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [cubicDiag4, sq]
        · intro k _ hki; simp [cubicDiag4, Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _ hji; exact Finset.sum_eq_zero fun k _ ↦ by simp [cubicDiag4, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hil, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        have hne : ¬ (i = j ∧ j = l ∧ l = k) := fun ⟨h1, h2, _⟩ ↦ hil (h1.trans h2)
        simp [cubicDiag4, hne]
  rw [christoffelTensor_def, cubicTensor_eq_isotropic_add, Elasticity.acousticTensor_add_left,
    Elasticity.acousticTensor_smul_left, smul_add, smul_smul,
    show ρ⁻¹ • Elasticity.acousticTensor (isotropicTensor c12 c44) n =
      christoffelTensor (isotropicTensor c12 c44) ρ n from rfl,
    christoffelTensor_isotropic c12 c44 ρ hn]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    hdiag, smul_eq_mul]
  by_cases hil : i = l
  · subst hil; simp only [↓reduceIte]; ring
  · simp only [hil, ↓reduceIte]; ring

/-- Trace parameter $\gamma = (C_{11} + 2 C_{44}) / (3\rho)$ of a cubic crystal along unit `n`. -/
theorem traceParam_cubic (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    traceParam (christoffelTensor (cubicTensor c11 c12 c44) ρ n) = (c11 + 2 * c44) / (3 * ρ) := by
  rw [traceParam_eq_sum]
  simp only [christoffelTensor_cubic_apply c11 c12 c44 ρ hn, ↓reduceIte]
  rw [dotProduct_fin_three] at hn; simp only [div_eq_mul_inv, mul_inv]
  linear_combination (1 / 3 : ℝ) * ρ⁻¹ * (c11 - c44) * hn

/-- Reduced (traceless) Christoffel tensor of a cubic crystal (Eq. `cub-nonCau-Christof`). -/
theorem reducedChristoffel_cubic_apply (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ}
    (hn : dotProduct n n = 1) (i l : Fin 3) :
    reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44) ρ n) i l =
      if i = l then ((c11 - c44) / ρ) * (n i ^ 2 - 1 / 3)
      else ((c12 + c44) / ρ) * (n i * n l) := by
  rw [reducedChristoffel_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    christoffelTensor_cubic_apply c11 c12 c44 ρ hn, traceParam_cubic c11 c12 c44 ρ hn, smul_eq_mul]
  by_cases hil : i = l
  · subst hil; simp only [↓reduceIte, div_eq_mul_inv, mul_inv]; ring
  · simp only [hil, ↓reduceIte, div_eq_mul_inv]; ring

/-! #### Coordinate-Axis and Body-Diagonal Directions -/

/-- Unit vectors aligned with one of the three crystallographic coordinate axes $\pm e_1, \pm e_2,
\pm e_3$. -/
def IsCoordAxisDir (n : Fin 3 → ℝ) : Prop :=
  (n 0 ^ 2 = 1 ∧ n 1 = 0 ∧ n 2 = 0) ∨
    (n 0 = 0 ∧ n 1 ^ 2 = 1 ∧ n 2 = 0) ∨
    (n 0 = 0 ∧ n 1 = 0 ∧ n 2 ^ 2 = 1)

theorem isCoordAxisDir_def (n : Fin 3 → ℝ) :
    IsCoordAxisDir n = ((n 0 ^ 2 = 1 ∧ n 1 = 0 ∧ n 2 = 0) ∨
      (n 0 = 0 ∧ n 1 ^ 2 = 1 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 1 = 0 ∧ n 2 ^ 2 = 1)) := rfl

@[simp]
theorem isCoordAxisDir_iff {n : Fin 3 → ℝ} :
    IsCoordAxisDir n ↔ (n 0 ^ 2 = 1 ∧ n 1 = 0 ∧ n 2 = 0) ∨
      (n 0 = 0 ∧ n 1 ^ 2 = 1 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 1 = 0 ∧ n 2 ^ 2 = 1) := Iff.rfl

/-- Unit vectors along the four crystallographic body diagonals
$\frac{1}{\sqrt{3}}(\pm 1, \pm 1, \pm 1)$ (Eq. `cub-ax`). -/
def IsBodyDiagDir (n : Fin 3 → ℝ) : Prop :=
  n 0 ^ 2 = 1 / 3 ∧ n 1 ^ 2 = 1 / 3 ∧ n 2 ^ 2 = 1 / 3

theorem isBodyDiagDir_def (n : Fin 3 → ℝ) :
    IsBodyDiagDir n = (n 0 ^ 2 = 1 / 3 ∧ n 1 ^ 2 = 1 / 3 ∧ n 2 ^ 2 = 1 / 3) := rfl

@[simp]
theorem isBodyDiagDir_iff {n : Fin 3 → ℝ} :
    IsBodyDiagDir n ↔ n 0 ^ 2 = 1 / 3 ∧ n 1 ^ 2 = 1 / 3 ∧ n 2 ^ 2 = 1 / 3 := Iff.rfl

/-- Every coordinate-axis direction is a unit vector. -/
theorem IsCoordAxisDir.dotProduct_self_eq_one {n : Fin 3 → ℝ} (h : IsCoordAxisDir n) :
    dotProduct n n = 1 := by
  rw [dotProduct_fin_three]; rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> nlinarith

/-- Every body-diagonal direction is a unit vector. -/
theorem IsBodyDiagDir.dotProduct_self_eq_one {n : Fin 3 → ℝ} (h : IsBodyDiagDir n) :
    dotProduct n n = 1 := by
  rw [dotProduct_fin_three]; rcases h with ⟨h0, h1, h2⟩; nlinarith

/-- Polarization form along a cubic coordinate axis:
$\mathbf{Y} = \frac{C_{44} - C_{11}}{3\rho}(\mathbf{I} - 3\, n \otimes n)$. -/
theorem reducedChristoffel_cubic_coordAxis (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ}
    (hdir : IsCoordAxisDir n) :
    reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44) ρ n) =
      ((c44 - c11) / (3 * ρ)) •
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec n n) := by
  have hoff : ∀ i l : Fin 3, i ≠ l → n i * n l = 0 := fun i l hil ↦ by
    fin_cases i <;> fin_cases l <;>
      first | exact absurd rfl hil |
        (rcases hdir with ⟨_, h1, h2⟩ | ⟨h0, _, h2⟩ | ⟨h0, h1, _⟩ <;> simp_all)
  ext i l; rw [reducedChristoffel_cubic_apply c11 c12 c44 ρ hdir.dotProduct_self_eq_one]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  by_cases hil : i = l
  · subst hil; simp only [↓reduceIte, div_eq_mul_inv, mul_inv]; ring
  · simp only [hil, ↓reduceIte, hoff i l hil]; ring

/-- Speed parameter $\sigma = (C_{44} - C_{11})/(3\rho)$ along a cubic coordinate axis. -/
theorem speedParam_cubic_coordAxis (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ} (hdir : IsCoordAxisDir n) :
    speedParam (reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44) ρ n)) =
      (c44 - c11) / (3 * ρ) := by
  rw [reducedChristoffel_cubic_coordAxis c11 c12 c44 ρ hdir]
  exact speedParam_polarization _ hdir.dotProduct_self_eq_one

/-- Every coordinate-axis direction is an acoustic axis of a cubic crystal (Section 7.2(i)). -/
theorem cubic_coordAxis_isAcousticAxis (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ}
    (hdir : IsCoordAxisDir n) :
    IsAcousticAxis (christoffelTensor (cubicTensor c11 c12 c44) ρ n) :=
  isAcousticAxis_of_polarization
    (isSymm_christoffelTensor
      (Elasticity.isHookeTensor_iff.mp (isHookeTensor_cubicTensor c11 c12 c44)).2 ρ n)
    hdir.dotProduct_self_eq_one (reducedChristoffel_cubic_coordAxis c11 c12 c44 ρ hdir)

/-- Along a cubic coordinate axis, `n` is a pure longitudinal eigenvector with eigenvalue
$C_{11}/\rho$. -/
theorem cubic_coordAxis_isPureLongitudinal (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ}
    (hdir : IsCoordAxisDir n) :
    christoffelTensor (cubicTensor c11 c12 c44) ρ n *ᵥ n = (c11 / ρ) • n ∧
      IsPureLongitudinal (christoffelTensor (cubicTensor c11 c12 c44) ρ n) n := by
  have hn := hdir.dotProduct_self_eq_one
  obtain ⟨hΓmul, hpl⟩ := polarization_mulVec_christoffel hn
    (reducedChristoffel_cubic_coordAxis c11 c12 c44 ρ hdir)
  rw [traceParam_cubic c11 c12 c44 ρ hn,
    show (c11 + 2 * c44) / (3 * ρ) - 2 * ((c44 - c11) / (3 * ρ)) = c11 / ρ by
      simp only [div_eq_mul_inv, mul_inv]; ring] at hΓmul
  exact ⟨hΓmul, hpl⟩

/-- For $\rho > 0$, a cubic coordinate axis is prolate iff $C_{44} < C_{11}$. -/
theorem cubic_coordAxis_isProlateAxis_iff {c11 c12 c44 ρ : ℝ} {n : Fin 3 → ℝ}
    (hdir : IsCoordAxisDir n) (hρ : 0 < ρ) :
    IsProlateAxis (reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44) ρ n)) ↔
      c44 < c11 := by
  have hax := isAcousticAxis_iff_reduced.mp (cubic_coordAxis_isAcousticAxis c11 c12 c44 ρ hdir)
  rw [isProlateAxis_iff, speedParam_cubic_coordAxis c11 c12 c44 ρ hdir,
    div_neg_iff_of_pos (by linarith)]
  simp only [hax, true_and, sub_lt_zero]

/-- Positive definiteness along a cubic coordinate axis holds iff $C_{11} > 0, C_{44} > 0$
(Eq. `bound1`). -/
theorem cubic_coordAxis_posDef_iff {c11 c12 c44 ρ : ℝ} {n : Fin 3 → ℝ}
    (hdir : IsCoordAxisDir n) (hρ : 0 < ρ) :
    (christoffelTensor (cubicTensor c11 c12 c44) ρ n).PosDef ↔ 0 < c11 ∧ 0 < c44 := by
  have hΓsymm := isSymm_christoffelTensor
    (Elasticity.isHookeTensor_iff.mp (isHookeTensor_cubicTensor c11 c12 c44)).2 ρ n
  rw [posDef_iff_speedParam_bounds hΓsymm (cubic_coordAxis_isAcousticAxis c11 c12 c44 ρ hdir),
    speedParam_bounds_iff_add_sub, traceParam_cubic c11 c12 c44 ρ hdir.dotProduct_self_eq_one,
    speedParam_cubic_coordAxis c11 c12 c44 ρ hdir,
    show (c11 + 2 * c44) / (3 * ρ) + (c44 - c11) / (3 * ρ) = c44 / ρ by
      simp only [div_eq_mul_inv, mul_inv]; ring,
    show (c11 + 2 * c44) / (3 * ρ) - 2 * ((c44 - c11) / (3 * ρ)) = c11 / ρ by
      simp only [div_eq_mul_inv, mul_inv]; ring,
    div_pos_iff_of_pos_right hρ, div_pos_iff_of_pos_right hρ]
  exact and_comm

/-- Polarization form along a cubic body diagonal:
$\mathbf{Y} = -\frac{C_{12} + C_{44}}{3\rho}(\mathbf{I} - 3\, n \otimes n)$. -/
theorem reducedChristoffel_cubic_bodyDiag (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ}
    (hdir : IsBodyDiagDir n) :
    reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44) ρ n) =
      (-(c12 + c44) / (3 * ρ)) •
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec n n) := by
  have hsq : ∀ i : Fin 3, n i ^ 2 = 1 / 3 := fun i ↦ by
    fin_cases i
    · exact hdir.1
    · exact hdir.2.1
    · exact hdir.2.2
  ext i l; rw [reducedChristoffel_cubic_apply c11 c12 c44 ρ hdir.dotProduct_self_eq_one]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  by_cases hil : i = l
  · subst hil; have hi : n i * n i = 1 / 3 := by simpa [sq] using hsq i
    simp only [↓reduceIte, hsq i, hi]; ring
  · simp only [hil, ↓reduceIte, div_eq_mul_inv, mul_inv]; ring

/-- Speed parameter $\sigma = -(C_{12} + C_{44})/(3\rho)$ along a cubic body diagonal. -/
theorem speedParam_cubic_bodyDiag (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ} (hdir : IsBodyDiagDir n) :
    speedParam (reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44) ρ n)) =
      -(c12 + c44) / (3 * ρ) := by
  rw [reducedChristoffel_cubic_bodyDiag c11 c12 c44 ρ hdir]
  exact speedParam_polarization _ hdir.dotProduct_self_eq_one

/-- Every body-diagonal direction is an acoustic axis of a cubic crystal (Section 7.2(ii)). -/
theorem cubic_bodyDiag_isAcousticAxis (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ}
    (hdir : IsBodyDiagDir n) :
    IsAcousticAxis (christoffelTensor (cubicTensor c11 c12 c44) ρ n) :=
  isAcousticAxis_of_polarization
    (isSymm_christoffelTensor
      (Elasticity.isHookeTensor_iff.mp (isHookeTensor_cubicTensor c11 c12 c44)).2 ρ n)
    hdir.dotProduct_self_eq_one (reducedChristoffel_cubic_bodyDiag c11 c12 c44 ρ hdir)

/-- Along a cubic body diagonal, `n` is a pure longitudinal eigenvector with eigenvalue
$(C_{11} + 2 C_{12} + 4 C_{44})/(3\rho)$. -/
theorem cubic_bodyDiag_isPureLongitudinal (c11 c12 c44 ρ : ℝ) {n : Fin 3 → ℝ}
    (hdir : IsBodyDiagDir n) :
    christoffelTensor (cubicTensor c11 c12 c44) ρ n *ᵥ n =
        ((c11 + 2 * c12 + 4 * c44) / (3 * ρ)) • n ∧
      IsPureLongitudinal (christoffelTensor (cubicTensor c11 c12 c44) ρ n) n := by
  have hn := hdir.dotProduct_self_eq_one
  obtain ⟨hΓmul, hpl⟩ := polarization_mulVec_christoffel hn
    (reducedChristoffel_cubic_bodyDiag c11 c12 c44 ρ hdir)
  rw [traceParam_cubic c11 c12 c44 ρ hn,
    show (c11 + 2 * c44) / (3 * ρ) - 2 * (-(c12 + c44) / (3 * ρ)) =
      (c11 + 2 * c12 + 4 * c44) / (3 * ρ) by simp only [div_eq_mul_inv, mul_inv]; ring] at hΓmul
  exact ⟨hΓmul, hpl⟩

/-- For $\rho > 0$, a cubic body diagonal is prolate iff $C_{12} + C_{44} > 0$. -/
theorem cubic_bodyDiag_isProlateAxis_iff {c11 c12 c44 ρ : ℝ} {n : Fin 3 → ℝ}
    (hdir : IsBodyDiagDir n) (hρ : 0 < ρ) :
    IsProlateAxis (reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44) ρ n)) ↔
      0 < c12 + c44 := by
  have hax := isAcousticAxis_iff_reduced.mp (cubic_bodyDiag_isAcousticAxis c11 c12 c44 ρ hdir)
  rw [isProlateAxis_iff, speedParam_cubic_bodyDiag c11 c12 c44 ρ hdir,
    div_neg_iff_of_pos (by linarith)]
  simp only [hax, true_and, neg_lt_zero]

/-- Positive definiteness along a cubic body diagonal holds iff
$-\frac{1}{2} C_{11} - 2 C_{44} < C_{12} < C_{11} + C_{44}$ (Eq. `bound2`). -/
theorem cubic_bodyDiag_posDef_iff {c11 c12 c44 ρ : ℝ} {n : Fin 3 → ℝ}
    (hdir : IsBodyDiagDir n) (hρ : 0 < ρ) :
    (christoffelTensor (cubicTensor c11 c12 c44) ρ n).PosDef ↔
      -(1 / 2 : ℝ) * c11 - 2 * c44 < c12 ∧ c12 < c11 + c44 := by
  have hΓsymm := isSymm_christoffelTensor
    (Elasticity.isHookeTensor_iff.mp (isHookeTensor_cubicTensor c11 c12 c44)).2 ρ n
  have h3ρ : 0 < 3 * ρ := by linarith
  rw [posDef_iff_speedParam_bounds hΓsymm (cubic_bodyDiag_isAcousticAxis c11 c12 c44 ρ hdir),
    speedParam_bounds_iff_add_sub, traceParam_cubic c11 c12 c44 ρ hdir.dotProduct_self_eq_one,
    speedParam_cubic_bodyDiag c11 c12 c44 ρ hdir,
    show (c11 + 2 * c44) / (3 * ρ) + -(c12 + c44) / (3 * ρ) = (c11 - c12 + c44) / (3 * ρ) by
      simp only [div_eq_mul_inv, mul_inv]; ring,
    show (c11 + 2 * c44) / (3 * ρ) - 2 * (-(c12 + c44) / (3 * ρ)) =
        (c11 + 2 * c12 + 4 * c44) / (3 * ρ) by
      simp only [div_eq_mul_inv, mul_inv]; ring,
    div_pos_iff_of_pos_right h3ρ, div_pos_iff_of_pos_right h3ρ]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! #### Complete Classification of Acoustic Axes in Anisotropic Cubic Crystals -/

private lemma cubic_oblique_sq_eq {D s a b c u v w : ℝ} (hD : D ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : D * (a * b) = s * (u * v)) (hac : D * (a * c) = s * (u * w))
    (hbc : D * (b * c) = s * (v * w)) : D * a ^ 2 = s * u ^ 2 := by
  have hmul : (D * (a * b)) * (D * (a * c)) = (s * (u * v)) * (s * (u * w)) := by rw [hab, hac]
  have hfac : D * (b * c) * (D * a ^ 2 - s * u ^ 2) = 0 := by
    linear_combination hmul - s * u ^ 2 * hbc
  linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hD (mul_ne_zero hb hc))]

private lemma cubic_oblique_coord {A D s x y : ℝ} (hD : D ≠ 0) (hsub : A - D ≠ 0) (hs : s = D)
    (hq : D * x ^ 2 = s * y ^ 2) (hd : A * (x ^ 2 - 1 / 3) = s * (y ^ 2 - 1 / 3)) :
    x ^ 2 = 1 / 3 := by
  rw [hs] at hq hd
  have hyx : y ^ 2 = x ^ 2 := by
    linarith [(mul_eq_zero.mp (show D * (y ^ 2 - x ^ 2) = 0 by linarith)).resolve_left hD]
  rw [hyx] at hd
  linarith [(mul_eq_zero.mp (show (A - D) * (x ^ 2 - 1 / 3) = 0 by linarith)).resolve_left hsub]

private lemma cubic_coordPlane_imp_axis {A D s a b u v w : ℝ}
    (hD : D ≠ 0) (hsub : A - D ≠ 0) (hadd : A + D ≠ 0)
    (hd1 : A * (a ^ 2 - 1 / 3) = s * (u ^ 2 - 1 / 3))
    (hd2 : A * (b ^ 2 - 1 / 3) = s * (v ^ 2 - 1 / 3))
    (hd3 : A * ((0 : ℝ) ^ 2 - 1 / 3) = s * (w ^ 2 - 1 / 3))
    (ho12 : D * (a * b) = s * (u * v)) (ho13 : D * (a * 0) = s * (u * w)) :
    a = 0 ∨ b = 0 := by
  by_contra h; push Not at h; obtain ⟨ha, hb⟩ := h
  have hsuv : s * (u * v) ≠ 0 := by rw [← ho12]; exact mul_ne_zero hD (mul_ne_zero ha hb)
  have hs : s ≠ 0 := left_ne_zero_of_mul hsuv
  have hu : u ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hsuv)
  have hw : w = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hs)).resolve_left
    hu
  have hsA : s = A := by rw [hw] at hd3; linarith
  subst hsA
  have hu2 : u ^ 2 = a ^ 2 := by
    linarith [(mul_eq_zero.mp (show s * (u ^ 2 - a ^ 2) = 0 by linarith)).resolve_left hs]
  have hv2 : v ^ 2 = b ^ 2 := by
    linarith [(mul_eq_zero.mp (show s * (v ^ 2 - b ^ 2) = 0 by linarith)).resolve_left hs]
  have hsq : (s - D) * (s + D) * (a ^ 2 * b ^ 2) = 0 := by
    have h1 : (D * (a * b)) ^ 2 = (s * (u * v)) ^ 2 := congrArg (· ^ 2) ho12
    linear_combination -h1 - s ^ 2 * b ^ 2 * hu2 - s ^ 2 * u ^ 2 * hv2
  exact mul_ne_zero (mul_ne_zero hsub hadd)
    (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)) hsq

/-- Complete classification of acoustic axes in an anisotropic cubic crystal (Section 7.2): under
the sharp nondegeneracy hypotheses $\rho \ne 0$, $C_{12} + C_{44} \ne 0$,
$C_{11} - C_{12} \ne 2 C_{44}$ ($\xi \ne 1$), and $C_{11} + C_{12} \ne 0$ ($\xi \ne -1$), a unit
vector `n` is an acoustic axis iff it lies along one of the $3$ coordinate axes or one of the $4$
body diagonals. -/
theorem cubic_isAcousticAxis_iff {c11 c12 c44 ρ : ℝ} {n : Fin 3 → ℝ}
    (hn : dotProduct n n = 1) (hρ : ρ ≠ 0) (hδ : c12 + c44 ≠ 0)
    (haniso : c11 - c12 ≠ 2 * c44) (hsum : c11 + c12 ≠ 0) :
    IsAcousticAxis (christoffelTensor (cubicTensor c11 c12 c44) ρ n) ↔
      IsCoordAxisDir n ∨ IsBodyDiagDir n := by
  constructor
  · intro hax
    have hΓsymm := isSymm_christoffelTensor
      (Elasticity.isHookeTensor_iff.mp (isHookeTensor_cubicTensor c11 c12 c44)).2 ρ n
    have hYsymm := isSymm_reducedChristoffel hΓsymm
    obtain ⟨σ, q, hq, hpol⟩ := (isAcousticAxis_iff_polarization hYsymm
      (trace_reducedChristoffel _)).mp (isAcousticAxis_iff_reduced.mp hax)
    obtain ⟨⟨hd0, hd1, hd2⟩, ⟨ho01, ho02, ho12⟩⟩ := (polarization_iff_entries hYsymm σ q).mp hpol
    simp only [reducedChristoffel_cubic_apply c11 c12 c44 ρ hn, ↓reduceIte, Fin.reduceEq]
      at hd0 hd1 hd2 ho01 ho02 ho12
    set A : ℝ := (c11 - c44) / ρ; set D : ℝ := (c12 + c44) / ρ; set s : ℝ := -3 * σ
    have hD : D ≠ 0 := div_ne_zero hδ hρ
    have hsub : A - D ≠ 0 := by
      rw [show A - D = (c11 - c12 - 2 * c44) / ρ by simp only [A, D]; ring]
      exact div_ne_zero (sub_ne_zero.mpr haniso) hρ
    have hadd : A + D ≠ 0 := by
      rw [show A + D = (c11 + c12) / ρ by simp only [A, D]; ring]
      exact div_ne_zero hsum hρ
    have hn_sum : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by rw [dotProduct_fin_three] at hn; linarith
    have hq_sum : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by rw [dotProduct_fin_three] at hq; linarith
    by_cases hprod : n 0 * n 1 * n 2 ≠ 0
    · right
      have hn0 : n 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
      have hn1 : n 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
      have hn2 : n 2 ≠ 0 := right_ne_zero_of_mul hprod
      have hq0 : D * n 0 ^ 2 = s * q 0 ^ 2 := cubic_oblique_sq_eq hD hn1 hn2 ho01 ho02 ho12
      have hq1 : D * n 1 ^ 2 = s * q 1 ^ 2 := cubic_oblique_sq_eq (v := q 0) (w := q 2) hD hn0 hn2
        (by linear_combination ho01) ho12 (by linear_combination ho02)
      have hq2 : D * n 2 ^ 2 = s * q 2 ^ 2 := cubic_oblique_sq_eq (v := q 0) (w := q 1) hD hn0 hn1
        (by linear_combination ho02) (by linear_combination ho12) ho01
      have hsD : s = D := by linear_combination -(hq0 + hq1 + hq2) + D * hn_sum - s * hq_sum
      exact ⟨cubic_oblique_coord hD hsub hsD hq0 hd0, cubic_oblique_coord hD hsub hsD hq1 hd1,
        cubic_oblique_coord hD hsub hsD hq2 hd2⟩
    · left; push Not at hprod
      rcases mul_eq_zero.mp hprod with h01 | hn2
      · rcases mul_eq_zero.mp h01 with hn0 | hn1
        · rw [hn0] at hd0 ho01 ho02
          rcases cubic_coordPlane_imp_axis hD hsub hadd hd1 hd2 hd0 ho12
              (by linear_combination ho01) with h1 | h2
          · exact Or.inr (Or.inr ⟨hn0, h1, by nlinarith⟩)
          · exact Or.inr (Or.inl ⟨hn0, by nlinarith, h2⟩)
        · rw [hn1] at hd1 ho01 ho12
          rcases cubic_coordPlane_imp_axis hD hsub hadd hd0 hd2 hd1 ho02 ho01 with h0 | h2
          · exact Or.inr (Or.inr ⟨h0, hn1, by nlinarith⟩)
          · exact Or.inl ⟨by nlinarith, hn1, h2⟩
      · rw [hn2] at hd2 ho02 ho12
        rcases cubic_coordPlane_imp_axis hD hsub hadd hd0 hd1 hd2 ho01 ho02 with h0 | h1
        · exact Or.inr (Or.inl ⟨h0, by nlinarith, hn2⟩)
        · exact Or.inl ⟨by nlinarith, h1, hn2⟩
  · rintro (hdir | hdir)
    · exact cubic_coordAxis_isAcousticAxis c11 c12 c44 ρ hdir
    · exact cubic_bodyDiag_isAcousticAxis c11 c12 c44 ρ hdir

/-- Acoustic-axis classification for a Born-stable anisotropic cubic crystal: Born stability
automatically implies $C_{11} + C_{12} > 0$, leaving only $\rho \ne 0$, $C_{12} + C_{44} \ne 0$,
and $C_{11} - C_{12} \ne 2 C_{44}$. -/
theorem cubic_isAcousticAxis_iff_of_bornStable {c11 c12 c44 ρ : ℝ} {n : Fin 3 → ℝ}
    (hstab : (Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44)).PosDef)
    (hn : dotProduct n n = 1) (hρ : ρ ≠ 0) (hδ : c12 + c44 ≠ 0)
    (haniso : c11 - c12 ≠ 2 * c44) :
    IsAcousticAxis (christoffelTensor (cubicTensor c11 c12 c44) ρ n) ↔
      IsCoordAxisDir n ∨ IsBodyDiagDir n := by
  obtain ⟨hsub, h2, _⟩ := (cubic_bornStability_iff c11 c12 c44).mp hstab
  exact cubic_isAcousticAxis_iff hn hρ hδ haniso (by linarith)

/-! #### Born Stability vs. Acoustic-Axis Bounds and Figure 3 -/

/-- Born's stability criterion implies the acoustic-axis positivity bounds (`bound1`, `bound2`). -/
theorem bornStability_implies_cubic_axis_bounds {c11 c12 c44 : ℝ}
    (h1 : 0 < c11 - c12) (h2 : 0 < c11 + 2 * c12) (h3 : 0 < c44) :
    0 < c11 ∧ 0 < c44 ∧ -(1 / 2 : ℝ) * c11 - 2 * c44 < c12 ∧ c12 < c11 + c44 :=
  ⟨by linarith, h3, by linarith, by linarith⟩

/-- Born stability implies positive definiteness of the cubic Christoffel tensor along every
coordinate-axis and body-diagonal acoustic axis for $\rho > 0$. -/
theorem bornStability_implies_cubic_axes_posDef {c11 c12 c44 ρ : ℝ} {n : Fin 3 → ℝ}
    (hstab : (Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44)).PosDef)
    (hρ : 0 < ρ) (hdir : IsCoordAxisDir n ∨ IsBodyDiagDir n) :
    (christoffelTensor (cubicTensor c11 c12 c44) ρ n).PosDef := by
  obtain ⟨h1, h2, h3⟩ := (cubic_bornStability_iff c11 c12 c44).mp hstab
  obtain ⟨hc11, hc44, hlo, hhi⟩ := bornStability_implies_cubic_axis_bounds h1 h2 h3
  rcases hdir with hax | hax
  · exact (cubic_coordAxis_posDef_iff hax hρ).mpr ⟨hc11, hc44⟩
  · exact (cubic_bodyDiag_posDef_iff hax hρ).mpr ⟨hlo, hhi⟩

/-- Dimensionless Figure 3 region comparison (`Slide2.JPG`, Section 7.2, lines 1151–1157): with
$X = C_{44} / C_{11}$ and $Y = C_{12} / C_{11}$ ($C_{11} > 0$), Born's stability strip
$X > 0, -\frac{1}{2} < Y < 1$ is strictly contained in the acoustic-axis wedge
$X > 0, -\frac{1}{2} - 2 X < Y < 1 + X$. -/
theorem cubic_fig3_dimensionless_bounds {c11 c12 c44 : ℝ} (hc11 : 0 < c11) :
    let X : ℝ := c44 / c11
    let Y : ℝ := c12 / c11
    ((Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44)).PosDef ↔
        0 < X ∧ -(1 / 2 : ℝ) < Y ∧ Y < 1) ∧
      ((0 < c44 ∧ -(1 / 2 : ℝ) * c11 - 2 * c44 < c12 ∧ c12 < c11 + c44) ↔
        0 < X ∧ -(1 / 2 : ℝ) - 2 * X < Y ∧ Y < 1 + X) ∧
      ((0 < X ∧ -(1 / 2 : ℝ) < Y ∧ Y < 1) →
        0 < X ∧ -(1 / 2 : ℝ) - 2 * X < Y ∧ Y < 1 + X) := by
  intro X Y
  have hX : 0 < c44 ↔ 0 < X := (div_pos_iff_of_pos_right hc11).symm
  have hY1 : 0 < c11 - c12 ↔ Y < 1 := by
    rw [show Y < 1 ↔ c12 < c11 from div_lt_one hc11]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hY2 : 0 < c11 + 2 * c12 ↔ -(1 / 2 : ℝ) < Y := by
    rw [show -(1 / 2 : ℝ) < Y ↔ -(1 / 2 : ℝ) * c11 < c12 from lt_div_iff₀ hc11]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hWlo : -(1 / 2 : ℝ) * c11 - 2 * c44 < c12 ↔ -(1 / 2 : ℝ) - 2 * X < Y := by
    rw [show -(1 / 2 : ℝ) - 2 * X < Y ↔ (-(1 / 2 : ℝ) - 2 * X) * c11 < c12 from lt_div_iff₀ hc11,
      show (-(1 / 2 : ℝ) - 2 * X) * c11 = -(1 / 2 : ℝ) * c11 - 2 * c44 by
        dsimp only [X]; field_simp [hc11.ne']]
  have hWhi : c12 < c11 + c44 ↔ Y < 1 + X := by
    rw [show Y < 1 + X ↔ c12 < (1 + X) * c11 from div_lt_iff₀ hc11,
      show (1 + X) * c11 = c11 + c44 by dsimp only [X]; field_simp [hc11.ne']]
  refine ⟨by rw [cubic_bornStability_iff, hY1, hY2, hX]; tauto, by rw [hX, hWlo, hWhi],
    fun ⟨hXp, hlo, hhi⟩ ↦ ⟨hXp, by linarith, by linarith⟩⟩

/-- Strictness witness for Figure 3: cubic moduli satisfying `bound1` and `bound2` (hence positive
definite along all seven acoustic axes for every $\rho > 0$) while violating Born stability. -/
theorem exists_cubic_axis_bounds_not_bornStable :
    ∃ c11 c12 c44 : ℝ,
      0 < c11 ∧ 0 < c44 ∧ -(1 / 2 : ℝ) * c11 - 2 * c44 < c12 ∧ c12 < c11 + c44 ∧
        (∀ (ρ : ℝ) (n : Fin 3 → ℝ), 0 < ρ → (IsCoordAxisDir n ∨ IsBodyDiagDir n) →
          (christoffelTensor (cubicTensor c11 c12 c44) ρ n).PosDef) ∧
        ¬ (Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44)).PosDef := by
  refine ⟨1, 3 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, fun ρ n hρ hdir ↦ ?_, ?_⟩
  · rcases hdir with hax | hax
    · exact (cubic_coordAxis_posDef_iff hax hρ).mpr ⟨by norm_num, by norm_num⟩
    · exact (cubic_bodyDiag_posDef_iff hax hρ).mpr ⟨by norm_num, by norm_num⟩
  · rw [cubic_bornStability_iff]; rintro ⟨hsub, _, _⟩; linarith

/-- Non-vacuity and sharpness witness for `cubic_isAcousticAxis_iff_of_bornStable`: an anisotropic
Born-stable cubic crystal ($C_{11} = 3, C_{12} = 1, C_{44} = 2$) with coordinate-axis and
body-diagonal acoustic axes and a non-axis unit direction `![3 / 5, 4 / 5, 0]`. -/
theorem exists_anisotropic_bornStable_cubic_crystal :
    ∃ (c11 c12 c44 : ℝ) (n₁ n₂ n₃ : Fin 3 → ℝ),
      (Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44)).PosDef ∧
      c12 + c44 ≠ 0 ∧ c11 - c12 ≠ 2 * c44 ∧
      dotProduct n₁ n₁ = 1 ∧ dotProduct n₂ n₂ = 1 ∧ dotProduct n₃ n₃ = 1 ∧
      IsAcousticAxis (christoffelTensor (cubicTensor c11 c12 c44) 1 n₁) ∧
      IsAcousticAxis (christoffelTensor (cubicTensor c11 c12 c44) 1 n₂) ∧
      ¬ IsAcousticAxis (christoffelTensor (cubicTensor c11 c12 c44) 1 n₃) := by
  let n₁ : Fin 3 → ℝ := ![1, 0, 0]
  let n₂ : Fin 3 → ℝ := ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  let n₃ : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]
  have hstab : (Elasticity.voigtMatrixOfTensor (cubicTensor 3 1 2)).PosDef :=
    (cubic_bornStability_iff 3 1 2).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have h1 : IsCoordAxisDir n₁ := Or.inl ⟨by norm_num [n₁], rfl, rfl⟩
  have h2 : IsBodyDiagDir n₂ := ⟨by simp [n₂], by simp [n₂], by simp [n₂]⟩
  have hn3 : dotProduct n₃ n₃ = 1 := by rw [dotProduct_fin_three]; norm_num [n₃]
  refine ⟨3, 1, 2, n₁, n₂, n₃, hstab, by norm_num, by norm_num,
    h1.dotProduct_self_eq_one, h2.dotProduct_self_eq_one, hn3,
    cubic_coordAxis_isAcousticAxis 3 1 2 1 h1,
    cubic_bodyDiag_isAcousticAxis 3 1 2 1 h2, ?_⟩
  rw [cubic_isAcousticAxis_iff_of_bornStable hstab hn3 (by norm_num) (by norm_num) (by norm_num)]
  rintro ((⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) | ⟨h, _, _⟩) <;> norm_num [n₃] at h

end Papers.arxiv_2407_06717
