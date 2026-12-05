module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_04196.FourthOrderSchemes
public import Papers.arxiv_2401_04196.SpectralSuperconvergence
public import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Basic
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative

/-!
# Matrix Evolution ODEs, Real/Complex Imaginary-Part Regimes, and Adaptive Step Control

Matrix initial value problems, negative-time inverses, nonautonomous splitting generators, Banach
`dexp` / adjoint-exponential logarithmic derivative relations, real versus complex-symmetric
imaginary-part convergence regimes, and automatic stepsize control based on imaginary-part local
error estimators for linear evolution equations $u'(t) = (A + B) u(t)$, formalizing Section 3,
Section 4, and Table 2 of Blanes, Casas, González, and Thalhammer (`arXiv:2401.04196v1`).

## Main declarations

- **Matrix evolution ODEs, nonautonomous generator, and Banach `dexp` relation**:
  `exactRealMatOp_add`, `exactRealMatOp_mul_neg`, `exactRealMatOp_neg_mul`,
  `isUnit_exactRealMatOp`, `exactRealMatOp_inv`, `hasDerivAt_exactRealMatOp`,
  `exactRealMatOp_sub_self_mulVec`, `hasDerivAt_exactRealMatSol`,
  `exp_sub_self_diagonal_mulVec`, `hasDerivAt_exp_diagonal_mulVec`,
  `SplittingScheme.matStepOp_pow_eq_unitary_conj_diagonal_flow`,
  `twoFactorExpProd`, `twoFactorExpProd_eq_lieTrotter`, `twoFactorExpProd_inv`,
  `hasDerivAt_twoFactorExpProd`, `deriv_twoFactorExpProd_mul_inv`,
  `SplittingScheme.isUnit_matStepOp`, `SplittingScheme.nonautonomousGenerator`,
  `SplittingScheme.hasDerivAt_matStepOp_nonautonomousGenerator`,
  `SplittingScheme.nonautonomousGenerator_zero`, `lieTrotterScheme_nonautonomousGenerator`,
  `SplittingScheme.nonautonomousGenerator_eq_banachDexpFactor`,
  `SplittingScheme.exp_ad_sub_one_deriv_eq_ad_nonautonomousGenerator`,
  `SplittingScheme.eventually_omegaOp_dexp_nonautonomousGenerator`.
- **Real and complex imaginary-part regimes**: `SplittingScheme.HasRealCoeffs`,
  `lieTrotterScheme_hasRealCoeffs`, `strangScheme_hasRealCoeffs`,
  `yoshidaRealScheme_hasRealCoeffs`, `SplittingScheme.matStepOp_eq_map_ofReal_of_hasRealCoeffs`,
  `SplittingScheme.vecImPart_matStepOp_pow_eq_zero_of_hasRealCoeffs`,
  `SplittingScheme.exists_imPart_bound_of_hasClassicalOrderOn`,
  `yoshidaComplexSymmScheme_exists_imPart_bound`,
  `fourthOrderSymmConjScheme_exists_imPart_superconvergence`.
- **Adaptive time integration**: `imSupNorm`, `imL2Norm`, `imSupNorm_le_imL2Norm`,
  `adaptiveOptimalStep`, `adaptiveOptimalStep_pos`, `adaptiveOptimalStep_model_error_eq`,
  `adaptiveOptimalStep_imL2Norm_le_imSupNorm`,
  `adaptiveOptimalStep_imL2Norm_lt_imSupNorm_witness`.

## Source correspondence

- `arXiv:2401.04196v1` (`CCParabolic.tex`, Sections 3 and 4, and `\label{tab:Table2}`):
  - Matrix ODEs, negative-time inverses, diagonal conjugacy, nonautonomous generator $G(t)$, and
    adjoint-exponential relation $(\exp(\mathrm{ad}_\Omega) - I)\Omega' = \mathrm{ad}_\Omega G$
    (`\label{eq:CACB}`, lines 524–541,
    585–605, 725–735): `exactRealMatOp_mul_neg`, `exactRealMatOp_neg_mul`, `isUnit_exactRealMatOp`,
    `exactRealMatOp_inv`, `hasDerivAt_exactRealMatOp`, `exactRealMatOp_sub_self_mulVec`,
    `hasDerivAt_exactRealMatSol`, `exp_sub_self_diagonal_mulVec`,
    `hasDerivAt_exp_diagonal_mulVec`,
    `SplittingScheme.matStepOp_pow_eq_unitary_conj_diagonal_flow`, `twoFactorExpProd`,
    `twoFactorExpProd_eq_lieTrotter`, `twoFactorExpProd_inv`, `hasDerivAt_twoFactorExpProd`,
    `deriv_twoFactorExpProd_mul_inv`, `SplittingScheme.isUnit_matStepOp`,
    `SplittingScheme.nonautonomousGenerator`,
    `SplittingScheme.hasDerivAt_matStepOp_nonautonomousGenerator`,
    `SplittingScheme.nonautonomousGenerator_zero`, `lieTrotterScheme_nonautonomousGenerator`,
    `SplittingScheme.nonautonomousGenerator_eq_banachDexpFactor`,
    `SplittingScheme.exp_ad_sub_one_deriv_eq_ad_nonautonomousGenerator`,
    `SplittingScheme.eventually_omegaOp_dexp_nonautonomousGenerator`.
  - Real and complex-symmetric imaginary-part behavior (`\label{tab:Table2}`, lines 1174–1191):
    `SplittingScheme.HasRealCoeffs`, `lieTrotterScheme_hasRealCoeffs`,
    `strangScheme_hasRealCoeffs`, `yoshidaRealScheme_hasRealCoeffs`,
    `SplittingScheme.matStepOp_eq_map_ofReal_of_hasRealCoeffs`,
    `SplittingScheme.vecImPart_matStepOp_pow_eq_zero_of_hasRealCoeffs`,
    `SplittingScheme.exists_imPart_bound_of_hasClassicalOrderOn`,
    `yoshidaComplexSymmScheme_exists_imPart_bound`,
    `fourthOrderSymmConjScheme_exists_imPart_superconvergence`.
  - Imaginary-part local error estimators and optimal adaptive step size (Section 4, lines
    939–960): `imSupNorm`, `imL2Norm`, `imSupNorm_le_imL2Norm`, `adaptiveOptimalStep`,
    `adaptiveOptimalStep_pos`, `adaptiveOptimalStep_model_error_eq`,
    `adaptiveOptimalStep_imL2Norm_le_imSupNorm`,
    `adaptiveOptimalStep_imL2Norm_lt_imSupNorm_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators
open Asymptotics Filter

namespace Papers.arxiv_2401_04196

/-! ### 1. Matrix Evolution ODEs, Negative-Time Inverses, and Nonautonomous Generator -/

private lemma coe_smul_eq_real_smul {m : Type*} (u : ℝ) (M : Matrix m m ℂ) :
    (u : ℂ) • M = u • M := by
  ext i j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]

section MatrixEvolutionFlows
variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def mulVecRightCLM (v : n → ℝ) : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y v
      map_smul' := fun c X ↦ Matrix.smul_mulVec c X v }
    ((Fintype.card n : ℝ) * ‖v‖)
    fun M ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : n, ‖M i j * v j‖
          ≤ ∑ _j : n, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (Matrix.norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm v j)
              (norm_nonneg _) (norm_nonneg _)
        _ = (Fintype.card n : ℝ) * ‖v‖ * ‖M‖ := by simp [mul_assoc, mul_comm ‖M‖ ‖v‖]

omit [DecidableEq n] in
private lemma hasDerivAt_mulVec_const {f : ℝ → Matrix n n ℝ} {f' : Matrix n n ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (v : n → ℝ) :
    HasDerivAt (fun s : ℝ ↦ f s *ᵥ v) (f' *ᵥ v) t := by
  classical
  simpa only [Function.comp_def, mulVecRightCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk] using (mulVecRightCLM v).hasFDerivAt.comp_hasDerivAt t hf

private lemma map_ofReal_exp (X : Matrix n n ℝ) :
    (NormedSpace.exp X).map Complex.ofReal = NormedSpace.exp (X.map Complex.ofReal) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hcont : Continuous (RingHom.mapMatrix (m := n) Complex.ofRealHom) :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  exact NormedSpace.map_exp (RingHom.mapMatrix (m := n) Complex.ofRealHom) hcont X

private lemma isUnit_exp_complex_matrix (Z : Matrix n n ℂ) : IsUnit (NormedSpace.exp Z) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  exact NormedSpace.isUnit_exp Z

/-- One-parameter group law $\mathcal{E}(t + s) = \mathcal{E}(t)\mathcal{E}(s)$ for the exact real
matrix evolution operator. -/
theorem exactRealMatOp_add (A B : Matrix n n ℝ) (t s : ℝ) :
    exactRealMatOp A B (t + s) = exactRealMatOp A B t * exactRealMatOp A B s := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  rw [exactRealMatOp_def, exactRealMatOp_def, exactRealMatOp_def, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (A + B)).smul_left t).smul_right s)

/-- Right inverse identity $\mathcal{E}(t)\mathcal{E}(-t) = I$ for the exact real matrix flow. -/
theorem exactRealMatOp_mul_neg (A B : Matrix n n ℝ) (t : ℝ) :
    exactRealMatOp A B t * exactRealMatOp A B (-t) = 1 := by
  rw [← exactRealMatOp_add, add_neg_cancel, exactRealMatOp_zero]

/-- Left inverse identity $\mathcal{E}(-t)\mathcal{E}(t) = I$ for the exact real matrix flow. -/
theorem exactRealMatOp_neg_mul (A B : Matrix n n ℝ) (t : ℝ) :
    exactRealMatOp A B (-t) * exactRealMatOp A B t = 1 := by
  simpa only [neg_neg] using exactRealMatOp_mul_neg A B (-t)

/-- For finite-dimensional real matrices $A, B$, the exact evolution operator $\mathcal{E}(t)$ is
invertible for every $t \in \mathbb{R}$. -/
theorem isUnit_exactRealMatOp (A B : Matrix n n ℝ) (t : ℝ) : IsUnit (exactRealMatOp A B t) :=
  ⟨⟨exactRealMatOp A B t, exactRealMatOp A B (-t),
    exactRealMatOp_mul_neg A B t, exactRealMatOp_neg_mul A B t⟩, rfl⟩

/-- Negative-time inverse formula $(\mathcal{E}(t))^{-1} = \mathcal{E}(-t)$ for the exact real
matrix evolution operator. -/
theorem exactRealMatOp_inv (A B : Matrix n n ℝ) (t : ℝ) :
    (exactRealMatOp A B t)⁻¹ = exactRealMatOp A B (-t) :=
  Matrix.inv_eq_left_inv (exactRealMatOp_neg_mul A B t)

/-- Matrix differential equation $\mathcal{E}'(t) = (A + B)\mathcal{E}(t)$ for the exact real
matrix evolution operator. -/
theorem hasDerivAt_exactRealMatOp (A B : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (exactRealMatOp A B) ((A + B) * exactRealMatOp A B t) t := by
  rw [show exactRealMatOp A B = fun u : ℝ ↦ NormedSpace.exp (u • (A + B)) from
    funext (exactRealMatOp_def A B)]
  exact hasDerivAt_exp_smul_const' (A + B) t

/-- Initial-value identity $\mathcal{E}(t_0 - t_0) u_0 = u_0$ at $t = t_0$ for the exact real
matrix evolution trajectory. -/
theorem exactRealMatOp_sub_self_mulVec (A B : Matrix n n ℝ) (t₀ : ℝ) (u₀ : n → ℝ) :
    exactRealMatOp A B (t₀ - t₀) *ᵥ u₀ = u₀ := by
  rw [sub_self, exactRealMatOp_zero, Matrix.one_mulVec]

/-- For any initial vector $u_0 \in \mathbb{R}^n$, the trajectory $u(t) = \mathcal{E}(t - t_0) u_0$
satisfies $u'(t) = (A + B) u(t)$ at every $t \in \mathbb{R}$, with $u(t_0) = u_0$. -/
theorem hasDerivAt_exactRealMatSol (A B : Matrix n n ℝ) (t₀ : ℝ) (u₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exactRealMatOp A B (s - t₀) *ᵥ u₀)
      ((A + B) *ᵥ (exactRealMatOp A B (t - t₀) *ᵥ u₀)) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ exactRealMatOp A B (s - t₀))
      ((A + B) * exactRealMatOp A B (t - t₀)) t := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hasDerivAt_exactRealMatOp A B (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
  simpa only [Matrix.mulVec_mulVec] using hasDerivAt_mulVec_const hshift u₀

/-- Initial-value identity $\exp((t_0 - t_0)\mathrm{diag}(d)) v_0 = v_0$ at $t = t_0$ for the
diagonal matrix exponential trajectory. -/
theorem exp_sub_self_diagonal_mulVec (d : n → ℝ) (t₀ : ℝ) (v₀ : n → ℝ) :
    NormedSpace.exp ((t₀ - t₀) • Matrix.diagonal d) *ᵥ v₀ = v₀ := by
  rw [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- For any real diagonal entries $d : n \to \mathbb{R}$ and initial vector $v_0 \in \mathbb{R}^n$,
$v(t) = \exp((t - t_0) \mathrm{diag}(d)) v_0$ satisfies $v'(t) = \mathrm{diag}(d) v(t)$ at every
$t \in \mathbb{R}$, with $v(t_0) = v_0$. -/
theorem hasDerivAt_exp_diagonal_mulVec (d : n → ℝ) (t₀ : ℝ) (v₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • Matrix.diagonal d) *ᵥ v₀)
      (Matrix.diagonal d *ᵥ (NormedSpace.exp ((t - t₀) • Matrix.diagonal d) *ᵥ v₀)) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • Matrix.diagonal d))
      (Matrix.diagonal d * NormedSpace.exp ((t - t₀) • Matrix.diagonal d)) t := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hasDerivAt_exp_smul_const' (Matrix.diagonal d) (t - t₀)).scomp t
        ((hasDerivAt_id t).sub_const t₀)
  simpa only [Matrix.mulVec_mulVec] using hasDerivAt_mulVec_const hshift v₀

/-- On the uniform grid $t_k = t_0 + k h$ with $h = (T - t_0) / N$, the $k$-step matrix
$(\mathcal{S}_h)^k$ of any symmetric-conjugate splitting scheme on real symmetric matrices $A, B$ is
unitarily conjugate via $U_h$ to the exact real diagonal flow $\exp((t_k - t_0) D_h)$. -/
theorem SplittingScheme.matStepOp_pow_eq_unitary_conj_diagonal_flow {s : ℕ}
    (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (t₀ T : ℝ) (N k : ℕ) :
    let h := uniformTimeStep t₀ T N
    let hH := S.effectiveGenerator_isHermitian hS hA hB h
    let U_h : Matrix n n ℂ := ↑hH.eigenvectorUnitary
    (S.matStepOp A B h) ^ k =
      U_h * (NormedSpace.exp ((uniformGridPoint t₀ T N k - t₀) •
        Matrix.diagonal hH.eigenvalues)).map Complex.ofReal * U_hᴴ := by
  dsimp only
  set h := uniformTimeStep t₀ T N
  let hH := S.effectiveGenerator_isHermitian hS hA hB h
  have hexp_eq :
      NormedSpace.exp (((k : ℝ) * h : ℂ) • (Matrix.diagonal hH.eigenvalues).map Complex.ofReal) =
        (NormedSpace.exp ((uniformGridPoint t₀ T N k - t₀) •
          Matrix.diagonal hH.eigenvalues)).map Complex.ofReal := by
    rw [uniformGridPoint_sub_initial, map_ofReal_exp]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij, h]
  rw [S.matStepOp_pow_eq_spectral hS hA hB h k, hexp_eq]

/-! #### Two-Factor Lie–Trotter Flow and Nonautonomous Generator -/

/-- Two-factor complex matrix exponential product $t \mapsto \exp(t X)\exp(t Y)$. -/
noncomputable def twoFactorExpProd (X Y : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((t : ℂ) • X) * NormedSpace.exp ((t : ℂ) • Y)

lemma twoFactorExpProd_def (X Y : Matrix n n ℂ) (t : ℝ) :
    twoFactorExpProd X Y t = NormedSpace.exp ((t : ℂ) • X) * NormedSpace.exp ((t : ℂ) • Y) := rfl

@[simp, grind =] lemma twoFactorExpProd_zero (X Y : Matrix n n ℂ) :
    twoFactorExpProd X Y 0 = 1 := by simp [twoFactorExpProd_def]

/-- Evaluating `twoFactorExpProd` on $(B, A)$ recovers `lieTrotterScheme.matStepOp A B`. -/
theorem twoFactorExpProd_eq_lieTrotter (A B : Matrix n n ℝ) (t : ℝ) :
    twoFactorExpProd (B.map Complex.ofReal) (A.map Complex.ofReal) t =
      lieTrotterScheme.matStepOp A B t := by
  rw [twoFactorExpProd_def, SplittingScheme.matStepOp_def, lieTrotterScheme_stepOp]

private lemma exp_neg_coe_mul_exp_coe (Z : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp (((-t : ℝ) : ℂ) • Z) * NormedSpace.exp ((t : ℂ) • Z) = 1 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl Z).smul_left _).smul_right _), ← add_smul]
  simp

private lemma exp_coe_mul_exp_neg_coe (Z : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • Z) * NormedSpace.exp (((-t : ℝ) : ℂ) • Z) = 1 := by
  simpa only [neg_neg] using exp_neg_coe_mul_exp_coe Z (-t)

/-- Reversed-order negative-time inverse $(\exp(t X)\exp(t Y))^{-1} = \exp(-t Y)\exp(-t X)$. -/
theorem twoFactorExpProd_inv (X Y : Matrix n n ℂ) (t : ℝ) :
    (twoFactorExpProd X Y t)⁻¹ =
      NormedSpace.exp (((-t : ℝ) : ℂ) • Y) * NormedSpace.exp (((-t : ℝ) : ℂ) • X) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [twoFactorExpProd_def]
  calc (NormedSpace.exp (((-t : ℝ) : ℂ) • Y) * NormedSpace.exp (((-t : ℝ) : ℂ) • X)) *
          (NormedSpace.exp ((t : ℂ) • X) * NormedSpace.exp ((t : ℂ) • Y))
      = NormedSpace.exp (((-t : ℝ) : ℂ) • Y) *
          (NormedSpace.exp (((-t : ℝ) : ℂ) • X) * NormedSpace.exp ((t : ℂ) • X)) *
          NormedSpace.exp ((t : ℂ) • Y) := by simp only [mul_assoc]
    _ = NormedSpace.exp (((-t : ℝ) : ℂ) • Y) * NormedSpace.exp ((t : ℂ) • Y) := by
          rw [exp_neg_coe_mul_exp_coe, mul_one]
    _ = 1 := exp_neg_coe_mul_exp_coe Y t

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}t}(\exp(t X)\exp(t Y)) = \exp(t X)(X + Y)\exp(t Y)$
of the two-factor matrix exponential product. -/
theorem hasDerivAt_twoFactorExpProd (X Y : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (twoFactorExpProd X Y)
      (NormedSpace.exp ((t : ℂ) • X) * (X + Y) * NormedSpace.exp ((t : ℂ) • Y)) t := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hX : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • X))
      (NormedSpace.exp ((t : ℂ) • X) * X) t := by
    simpa only [coe_smul_eq_real_smul] using hasDerivAt_exp_smul_const X t
  have hY : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • Y))
      (Y * NormedSpace.exp ((t : ℂ) • Y)) t := by
    simpa only [coe_smul_eq_real_smul] using hasDerivAt_exp_smul_const' Y t
  rw [show twoFactorExpProd X Y =
      fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • X) * NormedSpace.exp ((u : ℂ) • Y) from
    funext (twoFactorExpProd_def X Y)]
  exact (hX.mul hY).congr_deriv (by noncomm_ring)

/-- Nonautonomous generator identity $\mathcal{S}'(t)(\mathcal{S}(t))^{-1} =
\exp(t X)(X + Y)\exp(-t X)$ for $\mathcal{S}(t) = \exp(t X)\exp(t Y)$. -/
theorem deriv_twoFactorExpProd_mul_inv (X Y : Matrix n n ℂ) (t : ℝ) :
    deriv (twoFactorExpProd X Y) t * (twoFactorExpProd X Y t)⁻¹ =
      NormedSpace.exp ((t : ℂ) • X) * (X + Y) * NormedSpace.exp (((-t : ℝ) : ℂ) • X) := by
  rw [(hasDerivAt_twoFactorExpProd X Y t).deriv, twoFactorExpProd_inv]
  calc NormedSpace.exp ((t : ℂ) • X) * (X + Y) * NormedSpace.exp ((t : ℂ) • Y) *
          (NormedSpace.exp (((-t : ℝ) : ℂ) • Y) * NormedSpace.exp (((-t : ℝ) : ℂ) • X))
      = NormedSpace.exp ((t : ℂ) • X) * (X + Y) *
          (NormedSpace.exp ((t : ℂ) • Y) * NormedSpace.exp (((-t : ℝ) : ℂ) • Y)) *
          NormedSpace.exp (((-t : ℝ) : ℂ) • X) := by simp only [mul_assoc]
    _ = NormedSpace.exp ((t : ℂ) • X) * (X + Y) * NormedSpace.exp (((-t : ℝ) : ℂ) • X) := by
          rw [exp_coe_mul_exp_neg_coe, mul_one]

/-! #### General $s$-Stage Nonautonomous Differential Equation -/

section GeneralStageNonautonomous
variable {s : ℕ}

private lemma isUnit_stagePrefixOp (S : SplittingScheme s) (A B : Matrix n n ℝ) (t : ℝ)
    (k : ℕ) (hk : k ≤ s) :
    IsUnit (S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (t : ℂ) k hk) := by
  induction k with
  | zero => rw [SplittingScheme.stagePrefixOp_zero]; exact isUnit_one
  | succ m ih =>
    rw [SplittingScheme.stagePrefixOp_succ]
    exact ((isUnit_exp_complex_matrix _).mul (isUnit_exp_complex_matrix _)).mul
      (ih (Nat.le_of_succ_le hk))

/-- For any $s$-stage splitting scheme and real matrices $A, B$, the numerical matrix evolution
operator $\mathcal{S}(t)$ is an invertible matrix unit for all $t \in \mathbb{R}$. -/
theorem SplittingScheme.isUnit_matStepOp (S : SplittingScheme s) (A B : Matrix n n ℝ) (t : ℝ) :
    IsUnit (S.matStepOp A B t) := by
  rw [SplittingScheme.matStepOp_def, SplittingScheme.stepOp_def,
    SplittingScheme.complexStepOp_def]
  exact isUnit_stagePrefixOp S A B t s le_rfl

private lemma differentiableAt_stagePrefixOp (S : SplittingScheme s) (A B : Matrix n n ℝ)
    (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    DifferentiableAt ℝ
      (fun u : ℝ ↦ S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) k hk)
      t := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hexp_diff : ∀ (c : ℂ) (M : Matrix n n ℂ),
      DifferentiableAt ℝ (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • M)) t := fun c M ↦ by
    have heq : (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • M)) =
        fun u : ℝ ↦ NormedSpace.exp (u • (c • M)) := by
      funext u; rw [← coe_smul_eq_real_smul, smul_smul, mul_comm]
    rw [heq]; exact (hasDerivAt_exp_smul_const (c • M) t).differentiableAt
  induction k with
  | zero =>
    rw [show (fun u : ℝ ↦
        S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) 0 hk) =
        fun _ : ℝ ↦ (1 : Matrix n n ℂ) from funext fun u ↦ S.stagePrefixOp_zero _ _ _ hk]
    exact differentiableAt_const (1 : Matrix n n ℂ)
  | succ m ih =>
    rw [show (fun u : ℝ ↦
        S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) (m + 1) hk) =
        fun u : ℝ ↦
          NormedSpace.exp ((S.b ⟨m, hk⟩ * (u : ℂ)) • B.map Complex.ofReal) *
            NormedSpace.exp ((S.a ⟨m, hk⟩ * (u : ℂ)) • A.map Complex.ofReal) *
            S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) m
              (Nat.le_of_succ_le hk) from funext fun u ↦ S.stagePrefixOp_succ _ _ _ m hk]
    exact ((hexp_diff _ _).mul (hexp_diff _ _)).mul (ih (Nat.le_of_succ_le hk))

private lemma hasDerivAt_stagePrefixOp_zero (S : SplittingScheme s) (A B : Matrix n n ℝ)
    (k : ℕ) (hk : k ≤ s) :
    HasDerivAt
      (fun u : ℝ ↦ S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) k hk)
      ((∑ j : Fin k, S.a ⟨j.val, by omega⟩) • A.map Complex.ofReal +
        (∑ j : Fin k, S.b ⟨j.val, by omega⟩) • B.map Complex.ofReal) 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hexp_d0 : ∀ (c : ℂ) (M : Matrix n n ℂ),
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • M)) (c • M) 0 := fun c M ↦ by
    have heq : (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • M)) =
        fun u : ℝ ↦ NormedSpace.exp (u • (c • M)) := by
      funext u; rw [← coe_smul_eq_real_smul, smul_smul, mul_comm]
    rw [heq]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (c • M) (0 : ℝ)
  induction k with
  | zero =>
    simpa [SplittingScheme.stagePrefixOp_zero] using hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ)
  | succ m ih =>
    have hab := (hexp_d0 (S.b ⟨m, hk⟩) (B.map Complex.ofReal)).mul
      (hexp_d0 (S.a ⟨m, hk⟩) (A.map Complex.ofReal))
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, mul_one,
      one_mul] at hab
    have hprod := hab.mul (ih (Nat.le_of_succ_le hk))
    have h0 : S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) ((0 : ℝ) : ℂ) m
        (Nat.le_of_succ_le hk) = 1 := by
      rw [Complex.ofReal_zero]; exact S.stagePrefixOp_at_zero _ _ m _
    have h1_0 : ((fun u : ℝ ↦ NormedSpace.exp ((S.b ⟨m, hk⟩ * (u : ℂ)) • B.map Complex.ofReal)) *
        fun u : ℝ ↦ NormedSpace.exp ((S.a ⟨m, hk⟩ * (u : ℂ)) • A.map Complex.ofReal)) 0 = 1 := by
      simp
    rw [h0, h1_0, mul_one, one_mul] at hprod
    rw [show (fun u : ℝ ↦
        S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) (m + 1) hk) =
        ((fun u : ℝ ↦ NormedSpace.exp ((S.b ⟨m, hk⟩ * (u : ℂ)) • B.map Complex.ofReal)) *
          fun u : ℝ ↦ NormedSpace.exp ((S.a ⟨m, hk⟩ * (u : ℂ)) • A.map Complex.ofReal)) *
          fun u : ℝ ↦ S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) m
            (Nat.le_of_succ_le hk) from funext fun u ↦ S.stagePrefixOp_succ _ _ _ m hk]
    refine hprod.congr_deriv ?_
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_smul]; abel

/-- For any consistent $s$-stage splitting scheme, the derivative of $\mathcal{S}(t)$ at $t = 0$
equals the exact generator $A + B$. -/
theorem SplittingScheme.hasDerivAt_matStepOp_zero {S : SplittingScheme s} (hcons : S.IsConsistent)
    (A B : Matrix n n ℝ) :
    HasDerivAt (S.matStepOp A B) ((A + B).map Complex.ofReal) 0 := by
  rw [show S.matStepOp A B = fun u : ℝ ↦
      S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) s le_rfl from
    funext fun u ↦ by
      rw [SplittingScheme.matStepOp_def, SplittingScheme.stepOp_def,
        SplittingScheme.complexStepOp_def]]
  obtain ⟨ha, hb⟩ := SplittingScheme.isConsistent_iff S |>.mp hcons
  refine (hasDerivAt_stagePrefixOp_zero S A B s le_rfl).congr_deriv ?_
  have ha' : (∑ j : Fin s, S.a ⟨j.val, j.isLt⟩) = 1 := ha
  have hb' : (∑ j : Fin s, S.b ⟨j.val, j.isLt⟩) = 1 := hb
  rw [ha', hb', one_smul, one_smul]; ext i j; simp

/-- Nonautonomous generator $G(t) = \mathcal{S}'(t) (\mathcal{S}(t))^{-1} \in \mathbb{C}^{n \times
n}$ governing $\mathcal{S}'(t) = G(t)\mathcal{S}(t)$ for an $s$-stage matrix splitting operator. -/
noncomputable def SplittingScheme.nonautonomousGenerator (S : SplittingScheme s)
    (A B : Matrix n n ℝ) (t : ℝ) : Matrix n n ℂ :=
  deriv (S.matStepOp A B) t * (S.matStepOp A B t)⁻¹

lemma SplittingScheme.nonautonomousGenerator_def (S : SplittingScheme s)
    (A B : Matrix n n ℝ) (t : ℝ) :
    S.nonautonomousGenerator A B t = deriv (S.matStepOp A B) t * (S.matStepOp A B t)⁻¹ := rfl

/-- Every $s$-stage matrix splitting operator satisfies the nonautonomous linear differential
equation $\mathcal{S}'(t) = G(t)\mathcal{S}(t)$ for all $t \in \mathbb{R}$, with
$\mathcal{S}(0) = I$. -/
theorem SplittingScheme.hasDerivAt_matStepOp_nonautonomousGenerator (S : SplittingScheme s)
    (A B : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (S.matStepOp A B) (S.nonautonomousGenerator A B t * S.matStepOp A B t) t := by
  have hdiff : DifferentiableAt ℝ (S.matStepOp A B) t := by
    rw [show S.matStepOp A B = fun u : ℝ ↦
        S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (u : ℂ) s le_rfl from
      funext fun u ↦ by
        rw [SplittingScheme.matStepOp_def, SplittingScheme.stepOp_def,
          SplittingScheme.complexStepOp_def]]
    exact differentiableAt_stagePrefixOp S A B s le_rfl t
  obtain ⟨u, hu⟩ := S.isUnit_matStepOp A B t
  have hinv_mul : (S.matStepOp A B t)⁻¹ * S.matStepOp A B t = 1 := by
    rw [← hu, Matrix.inv_eq_left_inv u.inv_mul]; exact u.inv_mul
  refine hdiff.hasDerivAt.congr_deriv ?_
  rw [SplittingScheme.nonautonomousGenerator_def, mul_assoc, hinv_mul, mul_one]

/-- For a consistent splitting scheme, $G(0) = A + B$. -/
theorem SplittingScheme.nonautonomousGenerator_zero {S : SplittingScheme s}
    (hcons : S.IsConsistent) (A B : Matrix n n ℝ) :
    S.nonautonomousGenerator A B 0 = (A + B).map Complex.ofReal := by
  rw [SplittingScheme.nonautonomousGenerator_def, (S.hasDerivAt_matStepOp_zero hcons A B).deriv,
    S.matStepOp_zero, inv_one, mul_one]

/-- Explicit conjugate formula $G(t) = \exp(t B)(A + B)\exp(-t B)$ for the nonautonomous generator
of the $1$-stage Lie–Trotter splitting scheme. -/
theorem lieTrotterScheme_nonautonomousGenerator (A B : Matrix n n ℝ) (t : ℝ) :
    lieTrotterScheme.nonautonomousGenerator A B t =
      NormedSpace.exp ((t : ℂ) • B.map Complex.ofReal) * (A + B).map Complex.ofReal *
        NormedSpace.exp (((-t : ℝ) : ℂ) • B.map Complex.ofReal) := by
  have hfun : lieTrotterScheme.matStepOp A B =
      twoFactorExpProd (B.map Complex.ofReal) (A.map Complex.ofReal) :=
    funext fun u ↦ (twoFactorExpProd_eq_lieTrotter A B u).symm
  rw [SplittingScheme.nonautonomousGenerator_def, hfun, deriv_twoFactorExpProd_mul_inv]
  congr 2; ext i j; simp [add_comm]

/-- For any logarithmic branch $\Omega : \mathbb{R} \to \mathbb{C}^{n \times n}$ satisfying
$\exp(\Omega(u)) = \mathcal{S}(u)$ on a neighborhood of $t$ and $\Omega'(t) = \Omega'$, the
nonautonomous generator $G(t) = \mathcal{S}'(t)(\mathcal{S}(t))^{-1}$ equals the Banach
`dexp` factor $((I - \exp(\mathrm{ad}_{\Omega(t)})) / (-\mathrm{ad}_{\Omega(t)}))(\Omega') =
\mathrm{dexp}_{-\Omega(t)}(\Omega')$. -/
theorem SplittingScheme.nonautonomousGenerator_eq_banachDexpFactor (S : SplittingScheme s)
    (A B : Matrix n n ℝ) {Ω : ℝ → Matrix n n ℂ} {Ω' : Matrix n n ℂ} {t : ℝ}
    (hΩ : ∀ᶠ u in 𝓝 t, NormedSpace.exp (Ω u) = S.matStepOp A B u)
    (hderiv : HasDerivAt Ω Ω' t) :
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    S.nonautonomousGenerator A B t = TauCeti.Lie.banachDexpFactor (-Ω t) Ω' := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hexp_mul_neg : ∀ X : Matrix n n ℂ, NormedSpace.exp X * NormedSpace.exp (-X) = 1 :=
    fun X ↦ by
      let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
      rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
  have hΩt : NormedSpace.exp (Ω t) = S.matStepOp A B t := hΩ.self_of_nhds
  have hinv : (S.matStepOp A B t)⁻¹ = NormedSpace.exp (-Ω t) :=
    Matrix.inv_eq_right_inv (by rw [← hΩt, hexp_mul_neg])
  have hd_exp_neg : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-Ω u))
      (NormedSpace.exp (-Ω t) * TauCeti.Lie.banachDexpFactor (-Ω t) (-Ω')) t := by
    have hf : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
        ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (NormedSpace.exp (-Ω t))).comp
          (TauCeti.Lie.banachDexpFactor (-Ω t))) (-Ω t) := by
      rw [← TauCeti.Lie.fderiv_exp_eq_exp_mul_banachDexpFactor (-Ω t)]
      exact (NormedSpace.exp_analytic (-Ω t)).differentiableAt.hasFDerivAt
    simpa only [Function.comp_def, Pi.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply'] using hf.comp_hasDerivAt t hderiv.neg
  have hd_step : HasDerivAt (S.matStepOp A B) (deriv (S.matStepOp A B) t) t :=
    (S.hasDerivAt_matStepOp_nonautonomousGenerator A B t).differentiableAt.hasDerivAt
  have hd_prod := hd_step.mul hd_exp_neg
  have hd_zero : HasDerivAt (fun u : ℝ ↦ S.matStepOp A B u * NormedSpace.exp (-Ω u)) 0 t :=
    (hasDerivAt_const t (1 : Matrix n n ℂ)).congr_of_eventuallyEq
      (hΩ.mono fun u hu ↦ by dsimp only; rw [← hu, hexp_mul_neg])
  have hrel := hd_prod.unique hd_zero
  have hcancel : S.matStepOp A B t *
      (NormedSpace.exp (-Ω t) * TauCeti.Lie.banachDexpFactor (-Ω t) (-Ω')) =
      -TauCeti.Lie.banachDexpFactor (-Ω t) Ω' := by
    rw [← hΩt, ← mul_assoc, hexp_mul_neg, one_mul, map_neg]
  have hgen : deriv (S.matStepOp A B) t * NormedSpace.exp (-Ω t) =
      S.nonautonomousGenerator A B t := by
    rw [← hinv, SplittingScheme.nonautonomousGenerator_def]
  rw [hgen, hcancel] at hrel
  exact sub_eq_zero.mp ((show S.nonautonomousGenerator A B t -
    TauCeti.Lie.banachDexpFactor (-Ω t) Ω' = _ by abel).trans hrel)

/-- Exponential-adjoint differential relation
$(\exp(\mathrm{ad}_{\Omega(t)}) - I)(\Omega'(t)) = \mathrm{ad}_{\Omega(t)}(G(t))$ between the
time derivative of a logarithmic curve $\exp(\Omega(u)) = \mathcal{S}(u)$ and the nonautonomous
generator $G(t) = \mathcal{S}'(t)(\mathcal{S}(t))^{-1}$. -/
theorem SplittingScheme.exp_ad_sub_one_deriv_eq_ad_nonautonomousGenerator (S : SplittingScheme s)
    (A B : Matrix n n ℝ) {Ω : ℝ → Matrix n n ℂ} {Ω' : Matrix n n ℂ} {t : ℝ}
    (hΩ : ∀ᶠ u in 𝓝 t, NormedSpace.exp (Ω u) = S.matStepOp A B u)
    (hderiv : HasDerivAt Ω Ω' t) :
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    (NormedSpace.exp (TauCeti.Lie.continuousCommutator ℝ (Ω t)) - 1) Ω' =
      TauCeti.Lie.continuousCommutator ℝ (Ω t) (S.nonautonomousGenerator A B t) := by
  dsimp only
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [S.nonautonomousGenerator_eq_banachDexpFactor A B hΩ hderiv, sub_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    TauCeti.Lie.exp_continuousCommutator_apply]
  have hneg : TauCeti.Lie.continuousCommutator ℝ (Ω t) =
      -TauCeti.Lie.continuousCommutator ℝ (-Ω t) := by rw [map_neg, neg_neg]
  conv_rhs => rw [hneg, neg_apply,
    TauCeti.Lie.continuousCommutator_banachDexpFactor_apply, neg_neg]
  abel

/-- For any symmetric-conjugate splitting scheme on real symmetric matrices $A, B$, the canonical
Hermitian logarithmic generator $\Omega_t = \log(\mathcal{S}_t)$ is differentiable on a
neighborhood of $t = 0$ and satisfies both $G(t) = \mathrm{dexp}_{-\Omega_t}(\Omega'_t)$ and
$(\exp(\mathrm{ad}_{\Omega_t}) - I)(\Omega'_t) = \mathrm{ad}_{\Omega_t}(G(t))$. -/
theorem SplittingScheme.eventually_omegaOp_dexp_nonautonomousGenerator (S : SplittingScheme s)
    (hS : S.IsSymmetricConjugate) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (S.omegaOp A B) t ∧
      S.nonautonomousGenerator A B t =
        TauCeti.Lie.banachDexpFactor (-S.omegaOp A B t) (deriv (S.omegaOp A B) t) ∧
      (NormedSpace.exp (TauCeti.Lie.continuousCommutator ℝ (S.omegaOp A B t)) - 1)
          (deriv (S.omegaOp A B) t) =
        TauCeti.Lie.continuousCommutator ℝ (S.omegaOp A B t) (S.nonautonomousGenerator A B t) := by
  dsimp only
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  filter_upwards [(S.analyticAt_omegaOp hS hA hB).eventually_analyticAt] with t ht
  have hdiff : DifferentiableAt ℝ (S.omegaOp A B) t := ht.differentiableAt
  have hΩ : ∀ᶠ u in 𝓝 t, NormedSpace.exp (S.omegaOp A B u) = S.matStepOp A B u :=
    Filter.Eventually.of_forall (S.exp_omegaOp hS hA hB)
  exact ⟨hdiff, S.nonautonomousGenerator_eq_banachDexpFactor A B hΩ hdiff.hasDerivAt,
    S.exp_ad_sub_one_deriv_eq_ad_nonautonomousGenerator A B hΩ hdiff.hasDerivAt⟩

end GeneralStageNonautonomous
end MatrixEvolutionFlows

/-! ### 2. Real and Complex-Symmetric Imaginary-Part Convergence Regimes -/

namespace SplittingScheme

/-- Predicate stating that every stage weight $(a_j, b_j)$ of an $s$-stage splitting scheme has
vanishing imaginary part. -/
def HasRealCoeffs {s : ℕ} (S : SplittingScheme s) : Prop :=
  (∀ j : Fin s, (S.a j).im = 0) ∧ (∀ j : Fin s, (S.b j).im = 0)

lemma hasRealCoeffs_def {s : ℕ} (S : SplittingScheme s) :
    S.HasRealCoeffs = ((∀ j : Fin s, (S.a j).im = 0) ∧ (∀ j : Fin s, (S.b j).im = 0)) := rfl

@[simp, grind =] lemma hasRealCoeffs_iff {s : ℕ} (S : SplittingScheme s) :
    S.HasRealCoeffs ↔ (∀ j : Fin s, (S.a j).im = 0) ∧ (∀ j : Fin s, (S.b j).im = 0) := Iff.rfl

end SplittingScheme

/-- The $1$-stage Lie–Trotter splitting scheme has purely real stage coefficients. -/
theorem lieTrotterScheme_hasRealCoeffs : lieTrotterScheme.HasRealCoeffs :=
  SplittingScheme.hasRealCoeffs_iff _ |>.mpr ⟨fun j ↦ by fin_cases j; simp,
    fun j ↦ by fin_cases j; simp⟩

/-- The $2$-stage Strang splitting scheme has purely real stage coefficients. -/
theorem strangScheme_hasRealCoeffs : strangScheme.HasRealCoeffs :=
  SplittingScheme.hasRealCoeffs_iff _ |>.mpr ⟨fun j ↦ by fin_cases j <;> simp,
    fun j ↦ by fin_cases j <;> simp⟩

/-- The $4$-stage real symmetric Yoshida triple-jump scheme has purely real stage coefficients. -/
theorem yoshidaRealScheme_hasRealCoeffs : yoshidaRealScheme.HasRealCoeffs := by
  rw [yoshidaRealScheme_def, SplittingScheme.hasRealCoeffs_iff]
  exact ⟨fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp⟩

private lemma norm_vecImPart_le {m : Type*} [Fintype m] (v : EuclideanSpace ℂ m) :
    ‖vecImPart v.ofLp‖ ≤ ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [vecImPart_apply, Real.norm_eq_abs, ← sq_abs, abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

section RealAndComplexImPartBounds
variable {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_real_matrix_stagePrefixOp {S : SplittingScheme s} (hreal : S.HasRealCoeffs)
    (A B : Matrix n n ℝ) (h : ℝ) (k : ℕ) (hk : k ≤ s) :
    ∃ M : Matrix n n ℝ,
      S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) k hk =
        M.map Complex.ofReal := by
  obtain ⟨ha, hb⟩ := SplittingScheme.hasRealCoeffs_iff S |>.mp hreal
  let ψ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix Complex.ofRealHom
  have hψ : ∀ X : Matrix n n ℝ, X.map Complex.ofReal = ψ X := fun _ ↦ rfl
  have hexp_real : ∀ {c : ℂ}, c.im = 0 → ∀ X : Matrix n n ℝ,
      NormedSpace.exp ((c * (h : ℂ)) • X.map Complex.ofReal) =
        ψ (NormedSpace.exp ((c.re * h) • X)) := fun {c} hc X ↦ by
    have hc_eq : c = (c.re : ℂ) := by apply Complex.ext <;> simp [hc]
    rw [← hψ, map_ofReal_exp]; congr 1; rw [hc_eq]; ext i j; simp [mul_assoc]
  induction k with
  | zero => exact ⟨1, by rw [SplittingScheme.stagePrefixOp_zero, hψ, map_one]⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨NormedSpace.exp (((S.b ⟨m, hk⟩).re * h) • B) *
      NormedSpace.exp (((S.a ⟨m, hk⟩).re * h) • A) * M, ?_⟩
    rw [SplittingScheme.stagePrefixOp_succ, hexp_real (hb ⟨m, hk⟩) B,
      hexp_real (ha ⟨m, hk⟩) A, hM, hψ M, ← map_mul, ← map_mul, ← hψ]

/-- When a splitting scheme $S$ has purely real stage coefficients, its step matrix
$\mathcal{S}_h$ on real matrices $A, B$ coincides with the complexification of its real part. -/
theorem SplittingScheme.matStepOp_eq_map_ofReal_of_hasRealCoeffs {S : SplittingScheme s}
    (hreal : S.HasRealCoeffs) (A B : Matrix n n ℝ) (h : ℝ) :
    S.matStepOp A B h = ((S.matStepOp A B h).map Complex.re).map Complex.ofReal := by
  obtain ⟨M, hM⟩ := exists_real_matrix_stagePrefixOp hreal A B h s le_rfl
  rw [show S.matStepOp A B h = M.map Complex.ofReal by
    rw [SplittingScheme.matStepOp_def, SplittingScheme.stepOp_def,
      SplittingScheme.complexStepOp_def]; exact hM]
  ext i j; simp

/-- For any splitting scheme with purely real stage coefficients applied to real matrices $A, B$
and real initial data $u_0$, the $k$-step numerical approximation $(\mathcal{S}_h)^k u_0$ has
identically zero imaginary part for all $h \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem SplittingScheme.vecImPart_matStepOp_pow_eq_zero_of_hasRealCoeffs {S : SplittingScheme s}
    (hreal : S.HasRealCoeffs) (A B : Matrix n n ℝ) (h : ℝ) (k : ℕ) (u₀ : EuclideanSpace ℝ n) :
    vecImPart (((S.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ)) = 0 := by
  let ψ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix Complex.ofRealHom
  set M : Matrix n n ℝ := (S.matStepOp A B h).map Complex.re
  have hpow : (S.matStepOp A B h) ^ k = (M ^ k).map Complex.ofReal := by
    rw [show S.matStepOp A B h = ψ M from
      S.matStepOp_eq_map_ofReal_of_hasRealCoeffs hreal A B h, ← map_pow]; rfl
  ext i; rw [hpow, vecImPart_apply]; simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma toEuclideanCLM_exp (M : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    .restrictScalars ℚ ℂ _
  let e := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  have hcont : Continuous e := AddMonoidHomClass.continuous_of_bound e 1 fun X ↦ by
    rw [one_mul, Matrix.l2_opNorm_toEuclideanCLM]
  exact NormedSpace.map_exp e.toRingEquiv.toRingHom hcont M

private lemma toEuclideanCLM_stagePrefixOp (S : SplittingScheme s) (Ac Bc : Matrix n n ℂ) (z : ℂ)
    (k : ℕ) (hk : k ≤ s) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (S.stagePrefixOp Ac Bc z k hk) =
      S.stagePrefixOp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Ac)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Bc) z k hk := by
  induction k with
  | zero =>
    rw [SplittingScheme.stagePrefixOp_zero, SplittingScheme.stagePrefixOp_zero, map_one]
  | succ m ih =>
    rw [SplittingScheme.stagePrefixOp_succ, SplittingScheme.stagePrefixOp_succ, map_mul, map_mul,
      toEuclideanCLM_exp, toEuclideanCLM_exp, map_smul, map_smul, ih (Nat.le_of_succ_le hk)]

private lemma toEuclideanCLM_stepOp (S : SplittingScheme s) (Ac Bc : Matrix n n ℂ) (h : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (S.stepOp Ac Bc h) =
      S.stepOp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Ac)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Bc) h := by
  rw [SplittingScheme.stepOp_def, SplittingScheme.complexStepOp_def,
    SplittingScheme.stepOp_def, SplittingScheme.complexStepOp_def]
  exact toEuclideanCLM_stagePrefixOp S Ac Bc (h : ℂ) s le_rfl

private lemma toEuclideanCLM_exactStepOp (Ac Bc : Matrix n n ℂ) (h : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (exactStepOp Ac Bc h) =
      exactStepOp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Ac)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Bc) h := by
  rw [exactStepOp_def, exactComplexStepOp_def, exactStepOp_def, exactComplexStepOp_def,
    toEuclideanCLM_exp, map_smul, map_add]

/-- For any $s$-stage complex splitting scheme (without requiring symmetric-conjugacy or matrix
symmetry) that achieves classical order $p$ on the complexified real matrices $A, B \in
\mathbb{R}^{n \times n}$, the Euclidean imaginary-part error of $u_k = (\mathcal{S}_h)^k u_0$ for
real initial data $u_0$ is uniformly $\mathcal{O}(h^p)$ across all steps $0 \le k \le N$. -/
theorem SplittingScheme.exists_imPart_bound_of_hasClassicalOrderOn (S : SplittingScheme s)
    {A B : Matrix n n ℝ} {t₀ T : ℝ} (hT : t₀ < T) {p : ℕ}
    (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    ∃ K > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep t₀ T N ≤ h₀ →
      ∀ (k : ℕ), k ≤ N → ∀ (u₀ : EuclideanSpace ℝ n),
        ‖vecImPart (((S.matStepOp A B (uniformTimeStep t₀ T N)) ^ k) *ᵥ
            fun i ↦ (u₀.ofLp i : ℂ))‖ ≤
          K * (uniformTimeStep t₀ T N) ^ p * ‖u₀‖ := by
  let e := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  set Ac := A.map Complex.ofReal; set Bc := B.map Complex.ofReal
  have hord_clm : S.HasClassicalOrderOn (e Ac) (e Bc) p := by
    rw [SplittingScheme.hasClassicalOrderOn_iff]
    refine (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)).trans
      (SplittingScheme.hasClassicalOrderOn_iff S Ac Bc p |>.mp hord)
    rw [one_mul, SplittingScheme.localErrorOp_def, SplittingScheme.localErrorOp_def,
      ← toEuclideanCLM_stepOp, ← toEuclideanCLM_exactStepOp, ← map_sub,
      Matrix.l2_opNorm_toEuclideanCLM]
  obtain ⟨K, hK, h₀, hh₀, hbound⟩ :=
    exists_globalError_bound_of_hasClassicalOrderOn S (e Ac) (e Bc) hT hord_clm
  refine ⟨K, hK, h₀, hh₀, fun N hN hh_le k hk u₀ ↦ ?_⟩
  set h := uniformTimeStep t₀ T N
  set u_C : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i ↦ (u₀.ofLp i : ℂ))
  have hu_norm : ‖u_C‖ = ‖u₀‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u_C]
  have herr := hbound N hN hh_le k hk u_C u_C
  rw [sub_self, norm_zero, zero_add, hu_norm] at herr
  have hnum_apply : (((S.stepOp (e Ac) (e Bc) h) ^ k) u_C).ofLp =
      ((S.matStepOp A B h) ^ k) *ᵥ u_C.ofLp := by
    rw [← toEuclideanCLM_stepOp, ← map_pow, ← S.matStepOp_def]
    exact Matrix.ofLp_toEuclideanCLM _ u_C
  have hexact_apply : (exactStepOp (e Ac) (e Bc) ((k : ℝ) * h) u_C).ofLp =
      ((exactRealMatOp A B ((k : ℝ) * h)).map Complex.ofReal) *ᵥ u_C.ofLp := by
    rw [← toEuclideanCLM_exactStepOp, ← exactRealMatOp_map_ofReal]
    exact Matrix.ofLp_toEuclideanCLM _ u_C
  have him_eq : vecImPart (((S.matStepOp A B h) ^ k) *ᵥ u_C.ofLp) =
      vecImPart ((((S.stepOp (e Ac) (e Bc) h) ^ k) u_C -
        exactStepOp (e Ac) (e Bc) ((k : ℝ) * h) u_C).ofLp) := by
    ext i
    rw [vecImPart_apply, vecImPart_apply, WithLp.ofLp_sub, Pi.sub_apply, hnum_apply,
      hexact_apply, Complex.sub_im]
    have him0 :
        ((((exactRealMatOp A B ((k : ℝ) * h)).map Complex.ofReal) *ᵥ u_C.ofLp) i).im = 0 := by
      simp [u_C, Matrix.mulVec, dotProduct, Complex.im_sum]
    rw [him0, sub_zero]
  change ‖vecImPart (((S.matStepOp A B h) ^ k) *ᵥ u_C.ofLp)‖ ≤ K * h ^ p * ‖u₀‖
  rw [him_eq]
  exact (norm_vecImPart_le _).trans (herr.trans_eq (by ring))

/-- Uniform $\mathcal{O}(h^4)$ Euclidean imaginary-part bound for the fourth-order complex
symmetric triple-jump scheme `yoshidaComplexSymmScheme` on any finite-dimensional real matrix
evolution system $u'(t) = (A + B) u(t)$ with real initial data. -/
theorem yoshidaComplexSymmScheme_exists_imPart_bound (A B : Matrix n n ℝ)
    {t₀ T : ℝ} (hT : t₀ < T) :
    ∃ K > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep t₀ T N ≤ h₀ →
      ∀ (k : ℕ), k ≤ N → ∀ (u₀ : EuclideanSpace ℝ n),
        ‖vecImPart (((yoshidaComplexSymmScheme.matStepOp A B (uniformTimeStep t₀ T N)) ^ k) *ᵥ
            fun i ↦ (u₀.ofLp i : ℂ))‖ ≤
          K * (uniformTimeStep t₀ T N) ^ 4 * ‖u₀‖ :=
  yoshidaComplexSymmScheme.exists_imPart_bound_of_hasClassicalOrderOn hT
    (yoshidaComplexSymmScheme_hasClassicalOrderOn _ _)

/-- Uniform $\mathcal{O}(h^5)$ fifth-order imaginary-part superconvergence for the fourth-order
symmetric-conjugate triple-jump scheme `fourthOrderSymmConjScheme` on real symmetric matrices
$A, B$ with real initial data. -/
theorem fourthOrderSymmConjScheme_exists_imPart_superconvergence
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {t₀ T : ℝ} (hT : t₀ < T) :
    ∃ C > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep t₀ T N ≤ h₀ →
      ∀ (k : ℕ), k ≤ N → ∀ (u₀ : EuclideanSpace ℝ n),
        ‖vecImPart (((fourthOrderSymmConjScheme.matStepOp A B (uniformTimeStep t₀ T N)) ^ k) *ᵥ
            fun i ↦ (u₀.ofLp i : ℂ))‖ ≤
          C * (uniformTimeStep t₀ T N) ^ 5 * ‖u₀‖ :=
  fourthOrderSymmConjScheme.exists_imPart_superconvergence_of_even
    fourthOrderSymmConjScheme_isSymmetricConjugate fourthOrderSymmConjScheme_isConsistent
    hA hB hT (by decide : Even 4) (fourthOrderSymmConjScheme_hasClassicalOrderOn _ _)

end RealAndComplexImPartBounds

/-! ### 3. Adaptive Time Integration via Imaginary-Part Local Error Estimators -/

section AdaptiveStepControl

/-- Supremum-norm imaginary-part local error estimator $\|\mathrm{Im}(u)\|_\infty$ of a discrete
complex state vector $u : n \to \mathbb{C}$. -/
noncomputable def imSupNorm {n : Type*} [Fintype n] (u : n → ℂ) : ℝ := ‖fun i ↦ (u i).im‖

lemma imSupNorm_def {n : Type*} [Fintype n] (u : n → ℂ) : imSupNorm u = ‖fun i ↦ (u i).im‖ := rfl

/-- Euclidean-norm imaginary-part local error estimator $\|\mathrm{Im}(u)\|_2$ of a discrete
complex state vector $u : n \to \mathbb{C}$. -/
noncomputable def imL2Norm {n : Type*} [Fintype n] (u : n → ℂ) : ℝ := ‖vecImPart u‖

lemma imL2Norm_def {n : Type*} [Fintype n] (u : n → ℂ) : imL2Norm u = ‖vecImPart u‖ := rfl

/-- Pointwise norm dominance $\|\mathrm{Im}(u)\|_\infty \le \|\mathrm{Im}(u)\|_2$ between the
supremum and Euclidean imaginary-part local error estimators. -/
theorem imSupNorm_le_imL2Norm {n : Type*} [Fintype n] (u : n → ℂ) :
    imSupNorm u ≤ imL2Norm u := by
  rw [imSupNorm_def, imL2Norm_def]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (vecImPart u))).mpr fun i ↦ by
    simpa only [vecImPart_apply] using PiLp.norm_apply_le (vecImPart u) i

/-- Standard asymptotic optimal time-step update
$\tau_{\mathrm{opt}} = \tau \, (\mathrm{tol} / \mathrm{est})^{1 / (p + 1)}$ for a splitting method
whose local error estimator scales as $\mathcal{O}(\tau^{p + 1})$. -/
noncomputable def adaptiveOptimalStep (τ tol est : ℝ) (p : ℕ) : ℝ :=
  τ * (tol / est) ^ (1 / ((p : ℝ) + 1))

lemma adaptiveOptimalStep_def (τ tol est : ℝ) (p : ℕ) :
    adaptiveOptimalStep τ tol est p = τ * (tol / est) ^ (1 / ((p : ℝ) + 1)) := rfl

/-- When $\tau > 0$, $\mathrm{tol} > 0$, and $\mathrm{est} > 0$, `adaptiveOptimalStep` is strictly
positive. -/
theorem adaptiveOptimalStep_pos {τ tol est : ℝ} (hτ : 0 < τ) (htol : 0 < tol)
    (hest : 0 < est) (p : ℕ) :
    0 < adaptiveOptimalStep τ tol est p := by
  rw [adaptiveOptimalStep_def]
  exact mul_pos hτ (Real.rpow_pos_of_pos (div_pos htol hest) _)

/-- Exact asymptotic calibration identity: if $\mathrm{est} = C \tau^{p + 1}$ with $C > 0$, then
$C \, (\mathrm{adaptiveOptimalStep}(\tau, \mathrm{tol}, \mathrm{est}, p))^{p + 1}$ equals
$\mathrm{tol}$. -/
theorem adaptiveOptimalStep_model_error_eq {τ tol C est : ℝ} (hτ : 0 < τ) (htol : 0 < tol)
    (hC : 0 < C) (p : ℕ) (hest : est = C * τ ^ (p + 1)) :
    C * (adaptiveOptimalStep τ tol est p) ^ (p + 1) = tol := by
  subst hest; rw [adaptiveOptimalStep_def, mul_pow]
  have hden_pos : 0 < C * τ ^ (p + 1) := mul_pos hC (pow_pos hτ (p + 1))
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hrpow : ((tol / (C * τ ^ (p + 1))) ^ (1 / ((p : ℝ) + 1))) ^ (p + 1) =
      tol / (C * τ ^ (p + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos htol hden_pos).le]
    rw [show 1 / ((p : ℝ) + 1) * ((p + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp [hp_pos.ne'],
      Real.rpow_one]
  rw [hrpow]; field_simp [hC.ne', (pow_pos hτ (p + 1)).ne']

/-- Because $\|\mathrm{Im}(u)\|_\infty \le \|\mathrm{Im}(u)\|_2$, the Euclidean imaginary-part
local error estimator yields an adaptive step size no larger than the supremum estimator whenever
$\tau \ge 0$, $\mathrm{tol} \ge 0$, and $\|\mathrm{Im}(u)\|_\infty > 0$. -/
theorem adaptiveOptimalStep_imL2Norm_le_imSupNorm {n : Type*} [Fintype n] {τ tol : ℝ}
    (hτ : 0 ≤ τ) (htol : 0 ≤ tol) {u : n → ℂ} (hu : 0 < imSupNorm u) (p : ℕ) :
    adaptiveOptimalStep τ tol (imL2Norm u) p ≤ adaptiveOptimalStep τ tol (imSupNorm u) p := by
  rw [adaptiveOptimalStep_def, adaptiveOptimalStep_def]
  have hle := imSupNorm_le_imL2Norm u
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg htol (hu.trans_le hle).le)
      (div_le_div_of_nonneg_left htol hu hle) (by positivity)) hτ

/-- Concrete strict-inequality witness on $\mathbb{C}^2$: for $u = (\mathrm{i}, \mathrm{i})$,
$\tau = 1$, $\mathrm{tol} = 1$, and $p = 3$, the Euclidean estimator $\|\mathrm{Im}(u)\|_2 =
\sqrt{2}$ yields a strictly smaller adaptive step size than $\|\mathrm{Im}(u)\|_\infty = 1$. -/
theorem adaptiveOptimalStep_imL2Norm_lt_imSupNorm_witness :
    let u : Fin 2 → ℂ := ![Complex.I, Complex.I]
    adaptiveOptimalStep 1 1 (imL2Norm u) 3 < adaptiveOptimalStep 1 1 (imSupNorm u) 3 := by
  dsimp only
  set u : Fin 2 → ℂ := ![Complex.I, Complex.I]
  have hsup : imSupNorm u = 1 := by
    rw [imSupNorm_def]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [u])
      (by simpa [u] using norm_le_pi_norm (fun i : Fin 2 ↦ (u i).im) 0)
  have hl2 : imL2Norm u = Real.sqrt 2 := by
    rw [imL2Norm_def, PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two, vecImPart_apply, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.I_im, Real.norm_eq_abs, abs_one, one_pow]
    norm_num
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hsup, hl2, adaptiveOptimalStep_def, adaptiveOptimalStep_def, one_mul, one_mul, div_one,
    Real.one_rpow]
  have hdiv_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one (zero_lt_one.trans hsqrt)).mpr hsqrt
  have hdiv_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (zero_lt_one.trans hsqrt)
  exact (Real.rpow_lt_rpow hdiv_pos.le hdiv_lt (by norm_num)).trans_eq (Real.one_rpow _)

end AdaptiveStepControl

end Papers.arxiv_2401_04196

end
