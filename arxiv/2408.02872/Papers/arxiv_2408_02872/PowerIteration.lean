module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generalized Power Iteration, NEPv Perturbation Analysis, and Block-Diagonal Inversion

Formalization of the generic algorithmic and spectral building blocks of Section III-B Step IV
(`GPI-RS-NOUM` update rule and Algorithm 1 stopping criterion), Remark 2 (conventional power
iteration eigenbasis convergence, first-order Fréchet/Taylor expansion of the nonlinear eigenvector
problem (NEPv) projection, and orthonormal Parseval residual bounds), and Remark 3 (diagonal,
two-block-diagonal, and indexed $(K + 1)$-block-diagonal matrix inversion) of Jaehyup Seong,
Juha Park, Dong-Hyun Jung, Jeonghun Park, and Wonjae Shin, *Rate-Splitting for Joint Unicast and
Multicast Transmission in LEO Satellite Networks with Non-Uniform Traffic Demand*
(`arXiv:2408.02872v1`), proved under standard Lean axioms.

## Main declarations

* **Step IV generic GPI update rule and Algorithm 1 stopping criterion**:
  `gpiNormalize`, `norm_gpiNormalize`, `gpiNormalize_smul_pos`, `gpiStep`, `norm_gpiStep`,
  `gpiStep_eq_self_iff_eigenvector`, `gpiIterate`, `gpiIterate_succ`, `gpiIterate_eq_of_fixedPt`,
  `gpiStoppingCriterion`, `gpiStoppingCriterion_self`, `gpiStoppingCriterion_symm`.
* **Remark 2 conventional power iteration, NEPv Taylor expansion, and Parseval bounds**:
  `gpiMatrixPow_mulVec_eigenvector`, `gpiPowerIteration_decomp`, `gpiPowerIteration_factored`,
  `gpiNonLeadingMode_tendsto_zero`, `gpiPowerIteration_direction_tendsto`,
  `gpiTaylorProjection_isLittleO`, `gpiLeadingTaylorResidual_isBigO`,
  `gpiLeadingTaylorResidual_tendsto_zero`, `gpiLeadingTaylorResidual_isLittleO_of_ortho`,
  `gpiBasisExpansion_dotProduct`, `gpiLeadingProjection_sq`,
  `gpiLeadingProjection_sq_at_eigenvector`, `gpiSub_dotProduct_self`,
  `gpiOrthonormalResidual_bound`, `gpiNonLeadingProjection_sum_le`,
  `gpiNonLeadingProjection_le_norm_sub_sq`.
* **Remark 3 diagonal, pair block-diagonal, and indexed block-diagonal inversion**:
  `gpiDiagonal_mul_inv`, `gpiDiagonal_inv`, `gpiDiagonal_inv_mulVec`, `gpiFromBlocks_mul_inv`,
  `gpiFromBlocks_inv`, `gpiBlockDiagProd_mul`, `gpiBlockDiagProd_inv`.

## Source correspondence

In `arXiv.tex` (Section III-B Step IV, Remarks 2–3, and Algorithm 1,
lines 1462–1604):
* , ,  (Eqs. (51) and (53), lines 1465–1476,
  1507–1510, and 1586–1604): `gpiNormalize`–`gpiStoppingCriterion_symm`.
*  (Remark 2, Eq. (52), lines 1487–1502): `gpiMatrixPow_mulVec_eigenvector`–
  `gpiPowerIteration_direction_tendsto`.
*  (Remark 2, Eq. (53a), lines 1512–1520): `gpiTaylorProjection_isLittleO`.
* , , ,  (Remark 2, Eqs. (54)–(57),
  lines 1521–1553): `gpiLeadingTaylorResidual_isBigO`–`gpiNonLeadingProjection_le_norm_sub_sq`.
* Remark 3 (Algorithm complexity and block/diagonal matrix inversion, lines 1562–1569):
  `gpiDiagonal_mul_inv`–`gpiBlockDiagProd_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators
open Asymptotics

/-! ### Step IV: Generic GPI Update Rule and Stopping Criterion -/

section GpiUpdateAndStopping

/-- Radial unit-norm normalization operator $y \mapsto \|y\|^{-1} y$ on a real-normed space. -/
noncomputable def gpiNormalize {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (y : E) :
    E :=
  (‖y‖⁻¹ : ℝ) • y

theorem gpiNormalize_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (y : E) :
    gpiNormalize y = (‖y‖⁻¹ : ℝ) • y := by rfl

@[simp, grind =]
theorem gpiNormalize_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    gpiNormalize (0 : E) = 0 := by rw [gpiNormalize_def, smul_zero]

/-- For any nonzero vector $y \neq 0$, the radially normalized vector `gpiNormalize y` has unit
norm. -/
@[simp]
theorem norm_gpiNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}
    (hy : y ≠ 0) : ‖gpiNormalize y‖ = 1 := by
  rw [gpiNormalize_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Radial normalization is invariant under scaling by any strictly positive real scalar $c > 0$. -/
theorem gpiNormalize_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (y : E) : gpiNormalize (c • y) = gpiNormalize y := by
  rw [gpiNormalize_def, gpiNormalize_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  congr 1
  field_simp [hc.ne']

/-- One-step generalized power iteration (GPI) update $x \mapsto \|T(x)\|^{-1} T(x)$ associated
with a nonlinear operator $T : E \to E$. -/
noncomputable def gpiStep {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x : E) : E :=
  gpiNormalize (T x)

theorem gpiStep_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x : E) : gpiStep T x = gpiNormalize (T x) := by rfl

/-- Whenever $T(x) \neq 0$, the GPI update produces a unit-norm iterate
$\|\mathrm{gpiStep}\ T\ x\| = 1$. -/
@[simp]
theorem norm_gpiStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E} {x : E}
    (hTx : T x ≠ 0) : ‖gpiStep T x‖ = 1 := by
  rw [gpiStep_def]
  exact norm_gpiNormalize hTx

/-- A unit vector $x$ ($\|x\| = 1$) satisfies the nonlinear eigenvalue equation $T(x) = \lambda x$
with positive eigenvalue $\lambda > 0$ if and only if $x$ is a fixed point of the GPI update
($\mathrm{gpiStep}\ T\ x = x$) and $\|T(x)\| = \lambda$. -/
theorem gpiStep_eq_self_iff_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {x : E} {lam : ℝ} (hx : ‖x‖ = 1) (hlam : 0 < lam) :
    T x = lam • x ↔ gpiStep T x = x ∧ ‖T x‖ = lam := by
  constructor
  · intro hTx
    have hnorm : ‖T x‖ = lam := by
      rw [hTx, norm_smul, Real.norm_of_nonneg hlam.le, hx, mul_one]
    refine ⟨?_, hnorm⟩
    rw [gpiStep_def, gpiNormalize_def, hnorm, hTx, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  · rintro ⟨hstep, hnorm⟩
    rw [gpiStep_def, gpiNormalize_def, hnorm] at hstep
    calc
      T x = (1 : ℝ) • T x := (one_smul ℝ (T x)).symm
      _ = (lam * lam⁻¹) • T x := by rw [mul_inv_cancel₀ hlam.ne']
      _ = lam • (lam⁻¹ • T x) := mul_smul lam lam⁻¹ (T x)
      _ = lam • x := by rw [hstep]

/-- Sequence of GPI iterates $x^{[t]} = (\mathrm{gpiStep}\ T)^{[t]}(x_0)$ generated from initial
state $x_0$. -/
noncomputable def gpiIterate {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x0 : E) (t : ℕ) : E :=
  (gpiStep T)^[t] x0

theorem gpiIterate_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x0 : E) (t : ℕ) : gpiIterate T x0 t = (gpiStep T)^[t] x0 := by rfl

@[simp, grind =]
theorem gpiIterate_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x0 : E) : gpiIterate T x0 0 = x0 := by rfl

/-- One-step recurrence $\mathrm{gpiIterate}\ T\ x_0\ (t + 1) =
\mathrm{gpiStep}\ T\ (\mathrm{gpiIterate}\ T\ x_0\ t)$ for the GPI trajectory. -/
theorem gpiIterate_succ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x0 : E) (t : ℕ) :
    gpiIterate T x0 (t + 1) = gpiStep T (gpiIterate T x0 t) := by
  rw [gpiIterate_def, gpiIterate_def, Function.iterate_succ_apply']

/-- Any fixed point $x^{[\star]}$ of the GPI update remains stationary under all subsequent
iterations $t \in \mathbb{N}$. -/
theorem gpiIterate_eq_of_fixedPt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {xStar : E} (hfix : gpiStep T xStar = xStar) (t : ℕ) :
    gpiIterate T xStar t = xStar := by
  rw [gpiIterate_def]
  exact Function.IsFixedPt.iterate hfix t

/-- Dual-norm convergence stopping criterion $\|f_{\mathrm{curr}} - f_{\mathrm{prev}}\| < \epsilon
\land \|v_{\mathrm{curr}} - v_{\mathrm{prev}}\| < \epsilon$ for joint precoder and portion-vector
iterates. -/
def gpiStoppingCriterion {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (ε : ℝ) (fCurr fPrev : E₁) (vCurr vPrev : E₂) : Prop :=
  ‖fCurr - fPrev‖ < ε ∧ ‖vCurr - vPrev‖ < ε

theorem gpiStoppingCriterion_def {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (ε : ℝ) (fCurr fPrev : E₁) (vCurr vPrev : E₂) :
    gpiStoppingCriterion ε fCurr fPrev vCurr vPrev =
      (‖fCurr - fPrev‖ < ε ∧ ‖vCurr - vPrev‖ < ε) := by rfl

@[simp, grind =]
theorem gpiStoppingCriterion_iff {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (ε : ℝ) (fCurr fPrev : E₁) (vCurr vPrev : E₂) :
    gpiStoppingCriterion ε fCurr fPrev vCurr vPrev ↔
      ‖fCurr - fPrev‖ < ε ∧ ‖vCurr - vPrev‖ < ε := by rfl

/-- For any positive tolerance $\epsilon > 0$, the dual-norm stopping criterion holds immediately at
a stationary iterate pair $(f, v)$. -/
theorem gpiStoppingCriterion_self {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {ε : ℝ} (hε : 0 < ε) (f : E₁) (v : E₂) : gpiStoppingCriterion ε f f v v := by
  rw [gpiStoppingCriterion_iff, sub_self, norm_zero, sub_self, norm_zero]
  exact ⟨hε, hε⟩

/-- Symmetry of the dual-norm stopping criterion with respect to current and previous iterates. -/
theorem gpiStoppingCriterion_symm {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (ε : ℝ) (fCurr fPrev : E₁) (vCurr vPrev : E₂) :
    gpiStoppingCriterion ε fCurr fPrev vCurr vPrev ↔
      gpiStoppingCriterion ε fPrev fCurr vPrev vCurr := by
  simp only [gpiStoppingCriterion_iff, norm_sub_rev fCurr fPrev, norm_sub_rev vCurr vPrev]

end GpiUpdateAndStopping

/-! ### Remark 2: Conventional Power Iteration, NEPv Taylor Expansion, and Parseval Bounds -/

section PowerIterationAnalysis

/-- Repeated application of a matrix $M$ to an eigenvector $x$ with eigenvalue $\lambda$ satisfies
$(M^t) x = \lambda^t x$ for all $t \in \mathbb{N}$. -/
theorem gpiMatrixPow_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (M : Matrix ι ι R) (x : ι → R) (lam : R)
    (heig : M.mulVec x = lam • x) (t : ℕ) : (M ^ t).mulVec x = (lam ^ t) • x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]

/-- Eigenbasis expansion of the $t$-th power-iteration vector $(M^t) q_0$ when
$q_0 = \alpha_1 x^{[\star]} + \sum_i \alpha_i x_i$ is decomposed into a leading eigenvector
$x^{[\star]}$ and non-leading eigenvectors $x_i$. -/
theorem gpiPowerIteration_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix ι ι R) (xStar : ι → R) (lamStar : R) (xVec : Fin m → ι → R) (lam : Fin m → R)
    (α1 : R) (α : Fin m → R) (q0 : ι → R)
    (hStar : M.mulVec xStar = lamStar • xStar)
    (hVec : ∀ i : Fin m, M.mulVec (xVec i) = lam i • xVec i)
    (hq0 : q0 = α1 • xStar + ∑ i : Fin m, α i • xVec i) (t : ℕ) :
    (M ^ t).mulVec q0 =
      (α1 * lamStar ^ t) • xStar + ∑ i : Fin m, (α i * (lam i) ^ t) • xVec i := by
  rw [hq0, Matrix.mulVec_add, Matrix.mulVec_smul,
    gpiMatrixPow_mulVec_eigenvector M xStar lamStar hStar t, smul_smul]
  congr 1
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul, gpiMatrixPow_mulVec_eigenvector M (xVec i) (lam i) (hVec i) t, smul_smul]

/-- Factored leading-mode representation of the $t$-th power-iteration vector
$(M^t) q_0 = (\alpha_1 (\lambda^{[\star]})^t) \bigl(x^{[\star]} + \sum_i (\alpha_i / \alpha_1)
(\lambda_i / \lambda^{[\star]})^t x_i\bigr)$ when $\alpha_1 \neq 0$ and
$\lambda^{[\star]} \neq 0$. -/
theorem gpiPowerIteration_factored {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {m : ℕ}
    (M : Matrix ι ι 𝕜) (xStar : ι → 𝕜) (lamStar : 𝕜) (xVec : Fin m → ι → 𝕜) (lam : Fin m → 𝕜)
    (α1 : 𝕜) (α : Fin m → 𝕜) (q0 : ι → 𝕜)
    (hStar : M.mulVec xStar = lamStar • xStar)
    (hVec : ∀ i : Fin m, M.mulVec (xVec i) = lam i • xVec i)
    (hq0 : q0 = α1 • xStar + ∑ i : Fin m, α i • xVec i)
    (hα1 : α1 ≠ 0) (hlamStar : lamStar ≠ 0) (t : ℕ) :
    (M ^ t).mulVec q0 =
      (α1 * lamStar ^ t) •
        (xStar + ∑ i : Fin m, ((α i / α1) * (lam i / lamStar) ^ t) • xVec i) := by
  rw [gpiPowerIteration_decomp M xStar lamStar xVec lam α1 α q0 hStar hVec hq0 t,
    smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, div_pow]
  congr 1
  have hpow : lamStar ^ t ≠ 0 := pow_ne_zero t hlamStar
  field_simp [hα1, hpow]

/-- Asymptotic vanishing of the non-leading eigenvector combination
$\sum_i (\alpha_i / \alpha_1) (\lambda_i / \lambda^{[\star]})^t x_i \to 0$ as $t \to \infty$
whenever every non-leading eigenvalue satisfies $\|\lambda_i\| < \|\lambda^{[\star]}\|$. -/
theorem gpiNonLeadingMode_tendsto_zero {ι : Type*} {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    (lamStar : 𝕜) (lam : Fin m → 𝕜) (α1 : 𝕜) (α : Fin m → 𝕜) (xVec : Fin m → ι → 𝕜)
    (hdom : ∀ i : Fin m, ‖lam i‖ < ‖lamStar‖) :
    Filter.Tendsto
      (fun t : ℕ ↦ ∑ i : Fin m, ((α i / α1) * (lam i / lamStar) ^ t) • xVec i)
      Filter.atTop (nhds 0) := by
  have hsum :
      Filter.Tendsto
        (fun t : ℕ ↦ ∑ i : Fin m, ((α i / α1) * (lam i / lamStar) ^ t) • xVec i)
        Filter.atTop (nhds (∑ _i : Fin m, (0 : ι → 𝕜))) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hlamPos : 0 < ‖lamStar‖ := (norm_nonneg (lam i)).trans_lt (hdom i)
    have hratio : ‖lam i / lamStar‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one hlamPos).mpr (hdom i)
    have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hratio
    have hcoeff :
        Filter.Tendsto (fun t : ℕ ↦ (α i / α1) * (lam i / lamStar) ^ t) Filter.atTop (nhds 0) := by
      simpa using hpow.const_mul (α i / α1)
    simpa using hcoeff.smul_const (xVec i)
  simpa using hsum

/-- Convergence of the factored power-iteration direction
$x^{[\star]} + \sum_i (\alpha_i / \alpha_1) (\lambda_i / \lambda^{[\star]})^t x_i \to x^{[\star]}$
as $t \to \infty$ whenever $\|\lambda_i\| < \|\lambda^{[\star]}\|$ for all non-leading modes. -/
theorem gpiPowerIteration_direction_tendsto {ι : Type*} {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    (xStar : ι → 𝕜) (lamStar : 𝕜) (lam : Fin m → 𝕜) (α1 : 𝕜) (α : Fin m → 𝕜)
    (xVec : Fin m → ι → 𝕜) (hdom : ∀ i : Fin m, ‖lam i‖ < ‖lamStar‖) :
    Filter.Tendsto
      (fun t : ℕ ↦ xStar + ∑ i : Fin m, ((α i / α1) * (lam i / lamStar) ^ t) • xVec i)
      Filter.atTop (nhds xStar) := by
  simpa using tendsto_const_nhds.add (gpiNonLeadingMode_tendsto_zero lamStar lam α1 α xVec hdom)

private theorem norm_star_dotProduct_le {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ‖star v ⬝ᵥ w‖ ≤ (Fintype.card ι : ℝ) * ‖v‖ * ‖w‖ := by
  calc
    ‖star v ⬝ᵥ w‖ = ‖∑ i : ι, star (v i) * w i‖ := rfl
    _ ≤ ∑ i : ι, ‖star (v i) * w i‖ := norm_sum_le Finset.univ _
    _ ≤ ∑ _i : ι, ‖v‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖v‖ * ‖w‖ := by simp [mul_assoc]

private theorem star_eig_dotProduct {ι : Type*} [Fintype ι] {Fx xStar : ι → ℂ} {lamStar : ℝ}
    (heig : Fx = (lamStar : ℂ) • xStar) (hnorm : star xStar ⬝ᵥ xStar = 1) :
    star Fx ⬝ᵥ xStar = (lamStar : ℂ) := by
  rw [heig, star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul,
    hnorm, mul_one]

/-- First-order Taylor expansion of the complex inner-product projection $F(x)^{\sf H} x$ around
$x^{[\star]}$ for a real-Fréchet-differentiable NEPv map $F : (\iota \to \mathbb{C}) \to
(\iota \to \mathbb{C})$ with derivative $DF$:
$$F(x)^{\sf H} x - \bigl(F(x^{[\star]})^{\sf H} x + (DF(x - x^{[\star]}))^{\sf H} x\bigr)
  = o(\|x - x^{[\star]}\|) \quad \text{as } x \to x^{[\star]}.$$ -/
theorem gpiTaylorProjection_isLittleO {ι : Type*} [Fintype ι]
    (F : (ι → ℂ) → (ι → ℂ)) (DF : (ι → ℂ) →L[ℝ] (ι → ℂ)) (xStar : ι → ℂ)
    (hDF : HasFDerivAt F DF xStar) :
    (fun x ↦ star (F x) ⬝ᵥ x - (star (F xStar) ⬝ᵥ x + star (DF (x - xStar)) ⬝ᵥ x))
      =o[nhds xStar] (fun x ↦ x - xStar) := by
  have hr := hasFDerivAt_iff_isLittleO.mp hDF
  rw [isLittleO_iff]
  intro c hc
  set M : ℝ := (Fintype.card ι : ℝ) * (‖xStar‖ + 1) + 1
  have hM : 0 < M := by positivity
  filter_upwards [isLittleO_iff.mp hr (div_pos hc hM),
    Metric.ball_mem_nhds xStar zero_lt_one] with x hx_r hx_ball
  have hx_norm : ‖x‖ ≤ ‖xStar‖ + 1 := by
    have hdist : ‖x - xStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
    have htri : ‖x‖ ≤ ‖x - xStar‖ + ‖xStar‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - xStar) xStar
    linarith
  have hid : star (F x) ⬝ᵥ x - (star (F xStar) ⬝ᵥ x + star (DF (x - xStar)) ⬝ᵥ x) =
      star (F x - F xStar - DF (x - xStar)) ⬝ᵥ x := by
    simp only [star_sub, sub_dotProduct]; ring
  rw [hid]
  set r := F x - F xStar - DF (x - xStar)
  calc
    ‖star r ⬝ᵥ x‖ ≤ (Fintype.card ι : ℝ) * ‖r‖ * ‖x‖ := norm_star_dotProduct_le r x
    _ ≤ (Fintype.card ι : ℝ) * ‖r‖ * (‖xStar‖ + 1) := by gcongr
    _ = ((Fintype.card ι : ℝ) * (‖xStar‖ + 1)) * ‖r‖ := by ring
    _ ≤ M * ‖r‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg r)
    _ ≤ M * ((c / M) * ‖x - xStar‖) := mul_le_mul_of_nonneg_left hx_r hM.le
    _ = c * ‖x - xStar‖ := by field_simp [hM.ne']

/-- First-order Lipschitz asymptotic bound for the leading-eigenvector projection residual: if
$F : (\iota \to \mathbb{C}) \to (\iota \to \mathbb{C})$ is Fréchet-differentiable at a unit
eigenvector $x^{[\star]}$ satisfying $F(x^{[\star]}) = \lambda^{[\star]} x^{[\star]}$ with real
eigenvalue $\lambda^{[\star]} \in \mathbb{R}$ and $(x^{[\star]})^{\sf H} x^{[\star]} = 1$, then
$F(x)^{\sf H} x^{[\star]} - \lambda^{[\star]} = O(\|x - x^{[\star]}\|)$ as $x \to x^{[\star]}$. -/
theorem gpiLeadingTaylorResidual_isBigO {ι : Type*} [Fintype ι]
    (F : (ι → ℂ) → (ι → ℂ)) (DF : (ι → ℂ) →L[ℝ] (ι → ℂ)) (xStar : ι → ℂ) (lamStar : ℝ)
    (hDF : HasFDerivAt F DF xStar) (heig : F xStar = (lamStar : ℂ) • xStar)
    (hnorm : star xStar ⬝ᵥ xStar = 1) :
    (fun x ↦ star (F x) ⬝ᵥ xStar - (lamStar : ℂ)) =O[nhds xStar] (fun x ↦ x - xStar) := by
  have hStarVal := star_eig_dotProduct heig hnorm
  have hlip :
      (fun x ↦ star (F x) ⬝ᵥ xStar - (lamStar : ℂ)) =O[nhds xStar] (fun x ↦ F x - F xStar) := by
    refine (IsBigOWith.of_bound (c := (Fintype.card ι : ℝ) * ‖xStar‖) ?_).isBigO
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hid : star (F x) ⬝ᵥ xStar - (lamStar : ℂ) = star (F x - F xStar) ⬝ᵥ xStar := by
      rw [← hStarVal, star_sub, sub_dotProduct]
    rw [hid]
    calc
      ‖star (F x - F xStar) ⬝ᵥ xStar‖
        ≤ (Fintype.card ι : ℝ) * ‖F x - F xStar‖ * ‖xStar‖ :=
          norm_star_dotProduct_le (F x - F xStar) xStar
      _ = ((Fintype.card ι : ℝ) * ‖xStar‖) * ‖F x - F xStar‖ := by ring
  exact hlip.trans hDF.isBigO_sub

/-- Under the hypotheses of `gpiLeadingTaylorResidual_isBigO`, the leading-eigenvector projection
residual $F(x)^{\sf H} x^{[\star]} - \lambda^{[\star]}$ converges to $0$ as $x \to x^{[\star]}$. -/
theorem gpiLeadingTaylorResidual_tendsto_zero {ι : Type*} [Fintype ι]
    (F : (ι → ℂ) → (ι → ℂ)) (DF : (ι → ℂ) →L[ℝ] (ι → ℂ)) (xStar : ι → ℂ) (lamStar : ℝ)
    (hDF : HasFDerivAt F DF xStar) (heig : F xStar = (lamStar : ℂ) • xStar)
    (hnorm : star xStar ⬝ᵥ xStar = 1) :
    Filter.Tendsto (fun x ↦ star (F x) ⬝ᵥ xStar - (lamStar : ℂ)) (nhds xStar) (nhds 0) := by
  refine (gpiLeadingTaylorResidual_isBigO F DF xStar lamStar hDF heig hnorm).trans_tendsto ?_
  have hcont : Continuous (fun x : ι → ℂ ↦ x - xStar) := continuous_id.sub continuous_const
  simpa [sub_self] using hcont.tendsto xStar

/-- When the Fréchet derivative $DF$ has zero projection onto $x^{[\star]}$ (i.e.,
$(DF(v))^{\sf H} x^{[\star]} = 0$ for all perturbations $v$), the leading-eigenvector projection
residual satisfies the sharper little-$o$ bound
$F(x)^{\sf H} x^{[\star]} - \lambda^{[\star]} = o(\|x - x^{[\star]}\|)$ as $x \to x^{[\star]}$. -/
theorem gpiLeadingTaylorResidual_isLittleO_of_ortho {ι : Type*} [Fintype ι]
    (F : (ι → ℂ) → (ι → ℂ)) (DF : (ι → ℂ) →L[ℝ] (ι → ℂ)) (xStar : ι → ℂ) (lamStar : ℝ)
    (hDF : HasFDerivAt F DF xStar) (heig : F xStar = (lamStar : ℂ) • xStar)
    (hnorm : star xStar ⬝ᵥ xStar = 1) (hortho : ∀ v : ι → ℂ, star (DF v) ⬝ᵥ xStar = 0) :
    (fun x ↦ star (F x) ⬝ᵥ xStar - (lamStar : ℂ)) =o[nhds xStar] (fun x ↦ x - xStar) := by
  have hStarVal := star_eig_dotProduct heig hnorm
  have hlip : (fun x ↦ star (F x) ⬝ᵥ xStar - (lamStar : ℂ))
      =O[nhds xStar] (fun x ↦ F x - F xStar - DF (x - xStar)) := by
    refine (IsBigOWith.of_bound (c := (Fintype.card ι : ℝ) * ‖xStar‖) ?_).isBigO
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hid : star (F x) ⬝ᵥ xStar - (lamStar : ℂ) =
        star (F x - F xStar - DF (x - xStar)) ⬝ᵥ xStar := by
      rw [← hStarVal, star_sub, star_sub, sub_dotProduct, sub_dotProduct, hortho (x - xStar),
        sub_zero]
    rw [hid]
    calc
      ‖star (F x - F xStar - DF (x - xStar)) ⬝ᵥ xStar‖
        ≤ (Fintype.card ι : ℝ) * ‖F x - F xStar - DF (x - xStar)‖ * ‖xStar‖ :=
          norm_star_dotProduct_le (F x - F xStar - DF (x - xStar)) xStar
      _ = ((Fintype.card ι : ℝ) * ‖xStar‖) * ‖F x - F xStar - DF (x - xStar)‖ := by ring
  exact hlip.trans_isLittleO (hasFDerivAt_iff_isLittleO.mp hDF)

/-- Linear expansion of the dot product $y \cdot x$ along a basis decomposition
$x = \alpha_1 x^{[\star]} + \sum_i \alpha_i u_i$. -/
theorem gpiBasisExpansion_dotProduct {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {m : ℕ}
    (y x xStar : ι → R) (u : Fin m → ι → R) (α1 : R) (α : Fin m → R)
    (hx : x = α1 • xStar + ∑ i : Fin m, α i • u i) :
    y ⬝ᵥ x = α1 * (y ⬝ᵥ xStar) + ∑ i : Fin m, α i * (y ⬝ᵥ u i) := by
  rw [hx, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]

/-- Leading-mode squared projection identity $(y \cdot x^{[\star]})^2 = (\lambda^{[\star]} + e)^2$
given the additive residual decomposition $y \cdot x^{[\star]} = \lambda^{[\star]} + e$. -/
theorem gpiLeadingProjection_sq {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    (y xStar : ι → R) (lamStar err : R) (hproj : y ⬝ᵥ xStar = lamStar + err) :
    (y ⬝ᵥ xStar) ^ 2 = (lamStar + err) ^ 2 := by rw [hproj]

/-- At an eigenvector $x^{[\star]}$ satisfying $M x^{[\star]} = \lambda^{[\star]} x^{[\star]}$ and
$x^{[\star]} \cdot x^{[\star]} = 1$, the squared projection $(M x^{[\star]} \cdot x^{[\star]})^2$
equals $(\lambda^{[\star]})^2$. -/
theorem gpiLeadingProjection_sq_at_eigenvector {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    (M : Matrix ι ι R) (xStar : ι → R) (lamStar : R)
    (heig : M.mulVec xStar = lamStar • xStar) (hnorm : xStar ⬝ᵥ xStar = 1) :
    (M.mulVec xStar ⬝ᵥ xStar) ^ 2 = lamStar ^ 2 := by
  rw [heig, smul_dotProduct, smul_eq_mul, hnorm, mul_one]

/-- For unit real vectors $x$ and $x^{[\star]}$ ($x \cdot x = 1$ and
$x^{[\star]} \cdot x^{[\star]} = 1$), the squared Euclidean distance satisfies
$(x - x^{[\star]}) \cdot (x - x^{[\star]}) = 2(1 - x \cdot x^{[\star]})$. -/
theorem gpiSub_dotProduct_self {ι : Type*} [Fintype ι] (x xStar : ι → ℝ)
    (hx : x ⬝ᵥ x = 1) (hxStar : xStar ⬝ᵥ xStar = 1) :
    (x - xStar) ⬝ᵥ (x - xStar) = 2 * (1 - x ⬝ᵥ xStar) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hx, hxStar, dotProduct_comm xStar x]
  ring

/-- Orthonormal Parseval residual bound: for unit vectors $x$ and $x^{[\star]}$ satisfying
Parseval's identity $(x \cdot x^{[\star]})^2 + \sum_i (x \cdot u_i)^2 = x \cdot x$,
$$\sum_i (x \cdot u_i)^2 = 1 - (x \cdot x^{[\star]})^2
  \le 2(1 - x \cdot x^{[\star]}) = (x - x^{[\star]}) \cdot (x - x^{[\star]}).$$ -/
theorem gpiOrthonormalResidual_bound {ι : Type*} [Fintype ι] {m : ℕ}
    (x xStar : ι → ℝ) (u : Fin m → ι → ℝ)
    (hParseval : (x ⬝ᵥ xStar) ^ 2 + ∑ i : Fin m, (x ⬝ᵥ u i) ^ 2 = x ⬝ᵥ x)
    (hx : x ⬝ᵥ x = 1) (hxStar : xStar ⬝ᵥ xStar = 1) :
    (∑ i : Fin m, (x ⬝ᵥ u i) ^ 2 = 1 - (x ⬝ᵥ xStar) ^ 2) ∧
      1 - (x ⬝ᵥ xStar) ^ 2 ≤ 2 * (1 - x ⬝ᵥ xStar) ∧
      2 * (1 - x ⬝ᵥ xStar) = (x - xStar) ⬝ᵥ (x - xStar) := by
  refine ⟨by linarith, ?_, (gpiSub_dotProduct_self x xStar hx hxStar).symm⟩
  linarith [sq_nonneg (1 - x ⬝ᵥ xStar)]

/-- Non-leading projection sum bound: if $|y \cdot u_i| \le \lambda_2 |x \cdot u_i|$ for every $i$
and $\sum_i (x \cdot u_i)^2 \le d$, then $\sum_i (y \cdot u_i)^2 \le \lambda_2^2 d$. -/
theorem gpiNonLeadingProjection_sum_le {ι : Type*} [Fintype ι] {m : ℕ}
    (y x : ι → ℝ) (u : Fin m → ι → ℝ) (lam2 distSq : ℝ)
    (hproj : ∀ i : Fin m, |y ⬝ᵥ u i| ≤ lam2 * |x ⬝ᵥ u i|)
    (hres : (∑ i : Fin m, (x ⬝ᵥ u i) ^ 2) ≤ distSq) :
    (∑ i : Fin m, (y ⬝ᵥ u i) ^ 2) ≤ lam2 ^ 2 * distSq := by
  calc
    (∑ i : Fin m, (y ⬝ᵥ u i) ^ 2) = ∑ i : Fin m, |y ⬝ᵥ u i| ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq_abs (y ⬝ᵥ u i)).symm
    _ ≤ ∑ i : Fin m, (lam2 * |x ⬝ᵥ u i|) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hproj i) 2
    _ = lam2 ^ 2 * ∑ i : Fin m, (x ⬝ᵥ u i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, sq_abs]
    _ ≤ lam2 ^ 2 * distSq := mul_le_mul_of_nonneg_left hres (sq_nonneg lam2)

/-- Combined non-leading mode contraction bound: under Parseval's identity for unit vectors $x$
and $x^{[\star]}$, if $|y \cdot u_i| \le \lambda_2 |x \cdot u_i|$ for each non-leading basis
vector $u_i$, then
$\sum_i (y \cdot u_i)^2 \le \lambda_2^2 \bigl((x - x^{[\star]}) \cdot (x - x^{[\star]})\bigr)$. -/
theorem gpiNonLeadingProjection_le_norm_sub_sq {ι : Type*} [Fintype ι] {m : ℕ}
    (y x xStar : ι → ℝ) (u : Fin m → ι → ℝ) (lam2 : ℝ)
    (hParseval : (x ⬝ᵥ xStar) ^ 2 + ∑ i : Fin m, (x ⬝ᵥ u i) ^ 2 = x ⬝ᵥ x)
    (hx : x ⬝ᵥ x = 1) (hxStar : xStar ⬝ᵥ xStar = 1)
    (hproj : ∀ i : Fin m, |y ⬝ᵥ u i| ≤ lam2 * |x ⬝ᵥ u i|) :
    (∑ i : Fin m, (y ⬝ᵥ u i) ^ 2) ≤ lam2 ^ 2 * ((x - xStar) ⬝ᵥ (x - xStar)) := by
  obtain ⟨h1, h2, h3⟩ := gpiOrthonormalResidual_bound x xStar u hParseval hx hxStar
  exact gpiNonLeadingProjection_sum_le y x u lam2 ((x - xStar) ⬝ᵥ (x - xStar)) hproj (by linarith)

end PowerIterationAnalysis

/-! ### Remark 3: Diagonal, Pair Block-Diagonal, and Indexed Block-Diagonal Inversion -/

section BlockDiagonalComplexity

/-- When every diagonal entry $d_m \neq 0$ is nonzero, $\mathrm{diag}(d)$ and
$\mathrm{diag}(d^{-1})$ are two-sided multiplicative inverses. -/
theorem gpiDiagonal_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜]
    (d : ι → 𝕜) (hd : ∀ m : ι, d m ≠ 0) :
    Matrix.diagonal d * Matrix.diagonal (fun m ↦ (d m)⁻¹) = 1 ∧
      Matrix.diagonal (fun m ↦ (d m)⁻¹) * Matrix.diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  constructor
  · convert Matrix.diagonal_one using 1
    congr 1; ext m; exact mul_inv_cancel₀ (hd m)
  · convert Matrix.diagonal_one using 1
    congr 1; ext m; exact inv_mul_cancel₀ (hd m)

/-- The inverse of a diagonal matrix $\mathrm{diag}(d)$ with nonzero entries $d_m \neq 0$ is the
diagonal matrix of entrywise reciprocals $\mathrm{diag}(d^{-1})$. -/
theorem gpiDiagonal_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜]
    (d : ι → 𝕜) (hd : ∀ m : ι, d m ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun m ↦ (d m)⁻¹) :=
  Matrix.inv_eq_left_inv (gpiDiagonal_mul_inv d hd).2

/-- Applying the inverse of a diagonal matrix $\mathrm{diag}(d)$ with nonzero entries $d_m \neq 0$
to a vector $v$ scales each coordinate $v_m$ by $d_m^{-1}$. -/
theorem gpiDiagonal_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜]
    (d : ι → 𝕜) (v : ι → 𝕜) (hd : ∀ m : ι, d m ≠ 0) :
    ((Matrix.diagonal d)⁻¹).mulVec v = fun m ↦ (d m)⁻¹ * v m := by
  ext m
  rw [gpiDiagonal_inv d hd, Matrix.mulVec_diagonal]

/-- Block-diagonal multiplication identity: if $B B_{\mathrm{inv}} = I$ and
$E E_{\mathrm{inv}} = I$, then $\mathrm{fromBlocks}(B, 0, 0, E) \cdot
\mathrm{fromBlocks}(B_{\mathrm{inv}}, 0, 0, E_{\mathrm{inv}}) = I$. -/
theorem gpiFromBlocks_mul_inv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {R : Type*} [CommRing R]
    (B BInv : Matrix ι₁ ι₁ R) (E EInv : Matrix ι₂ ι₂ R)
    (hB : B * BInv = 1) (hE : E * EInv = 1) :
    Matrix.fromBlocks B 0 0 E * Matrix.fromBlocks BInv 0 0 EInv = 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp [hB, hE]

/-- The inverse of an invertible two-block-diagonal matrix $\mathrm{fromBlocks}(B, 0, 0, E)$
decomposes into the block-diagonal matrix $\mathrm{fromBlocks}(B^{-1}, 0, 0, E^{-1})$ of the
individual block inverses. -/
theorem gpiFromBlocks_inv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {R : Type*} [CommRing R]
    (B : Matrix ι₁ ι₁ R) (E : Matrix ι₂ ι₂ R) (hB : IsUnit B) (hE : IsUnit E) :
    (Matrix.fromBlocks B 0 0 E)⁻¹ = Matrix.fromBlocks B⁻¹ 0 0 E⁻¹ := by
  simpa using Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff B 0 E (iff_of_true hB hE)

/-- Product of two $(m \times n) \times (m \times n)$ block-diagonal matrices indexed on the first
coordinate equals the block-diagonal matrix of the blockwise products $(A_i C_i)_{i \in m}$. -/
theorem gpiBlockDiagProd_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Type*} [Semiring R] (A C : m → Matrix n n R) :
    (Matrix.of fun p q : m × n ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0) *
        (Matrix.of fun p q : m × n ↦ if p.1 = q.1 then C p.1 p.2 q.2 else 0) =
      Matrix.of fun p q : m × n ↦ if p.1 = q.1 then (A p.1 * C p.1) p.2 q.2 else 0 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · simp only [↓reduceIte]
    by_cases hpq : p.1 = q.1 <;> simp [hpq]
  · intro i _ hi
    have hpi : p.1 ≠ i := Ne.symm hi
    simp [hpi]
  · intro hp
    exact absurd (Finset.mem_univ p.1) hp

private theorem blockDiagProd_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    {R : Type*} [Semiring R] :
    (Matrix.of fun p q : m × n ↦ if p.1 = q.1 then (1 : Matrix n n R) p.2 q.2 else 0) = 1 := by
  ext p q
  simp only [Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> tauto

/-- Indexed block-diagonal inversion: if a matrix in
$\mathrm{Mat}_{(m \times n) \times (m \times n)}(\mathbb{k})$ is assembled from invertible
$n \times n$ blocks $B_{\mathrm{blk}}(i)$ along the first-coordinate index $i \in m$, then it is
invertible and its inverse is assembled blockwise from $(B_{\mathrm{blk}}(i))^{-1}$. -/
theorem gpiBlockDiagProd_inv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜]
    (B_blk : m → Matrix n n 𝕜) (hUnit : ∀ i : m, IsUnit (B_blk i)) :
    IsUnit (Matrix.of fun p q : m × n ↦ if p.1 = q.1 then B_blk p.1 p.2 q.2 else 0) ∧
      (Matrix.of fun p q : m × n ↦ if p.1 = q.1 then B_blk p.1 p.2 q.2 else 0)⁻¹ =
        Matrix.of fun p q : m × n ↦ if p.1 = q.1 then (B_blk p.1)⁻¹ p.2 q.2 else 0 := by
  let B : Matrix (m × n) (m × n) 𝕜 :=
    Matrix.of fun p q : m × n ↦ if p.1 = q.1 then B_blk p.1 p.2 q.2 else 0
  let BInv : Matrix (m × n) (m × n) 𝕜 :=
    Matrix.of fun p q : m × n ↦ if p.1 = q.1 then (B_blk p.1)⁻¹ p.2 q.2 else 0
  have hRight : B * BInv = 1 := by
    calc
      B * BInv = Matrix.of fun p q : m × n ↦
          if p.1 = q.1 then (B_blk p.1 * (B_blk p.1)⁻¹) p.2 q.2 else 0 :=
        gpiBlockDiagProd_mul B_blk (fun i ↦ (B_blk i)⁻¹)
      _ = 1 := by
        have hblk (i : m) : B_blk i * (B_blk i)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv (B_blk i) ((B_blk i).isUnit_iff_isUnit_det.mp (hUnit i))
        simpa [hblk] using (blockDiagProd_one (m := m) (n := n) (R := 𝕜))
  have hLeft : BInv * B = 1 := by
    calc
      BInv * B = Matrix.of fun p q : m × n ↦
          if p.1 = q.1 then ((B_blk p.1)⁻¹ * B_blk p.1) p.2 q.2 else 0 :=
        gpiBlockDiagProd_mul (fun i ↦ (B_blk i)⁻¹) B_blk
      _ = 1 := by
        have hblk (i : m) : (B_blk i)⁻¹ * B_blk i = 1 :=
          Matrix.nonsing_inv_mul (B_blk i) ((B_blk i).isUnit_iff_isUnit_det.mp (hUnit i))
        simpa [hblk] using (blockDiagProd_one (m := m) (n := n) (R := 𝕜))
  exact ⟨⟨⟨B, BInv, hRight, hLeft⟩, rfl⟩, Matrix.inv_eq_left_inv hLeft⟩

end BlockDiagonalComplexity

end Papers.arxiv_2408_02872
