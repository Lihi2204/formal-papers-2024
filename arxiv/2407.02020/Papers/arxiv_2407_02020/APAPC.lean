module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Accelerated Proximal Alternating Predictor-Corrector (APAPC)

Formalizes Section 4.3 of Yarmoshik, Rogozin, Kiselev, Dorin, Gasnikov, and Kovalev,
*Decentralized Optimization with Coupled Constraints* (arXiv:2407.02020): the APAPC algorithm of
Salim, Condat, Kovalev, and Richtárik (2022) for strongly convex smooth minimization under affine
constraints $K u = b'$, primal-dual KKT optimality, and accelerated linear convergence.

## Main declarations
- `APAPCState`, `apapcStep`, `apapcIter`: state $(u, u_f, z)$
  and iteration of APAPC initialized at $(u_0, u_0, 0)$.
- `apapcPrimalSol`, `apapcDualSol`,
  `existsUnique_apapc_primal_sol`, `apapcPrimalSol_spec`,
  `eq_apapcPrimalSol_of_isMinOn`, `eq_apapcPrimalSol_of_kkt`,
  `existsUnique_apapc_dual_sol`, `apapcDualSol_spec`,
  `eq_apapcDualSol`: primal minimizer $u^\star$, minimum-norm dual KKT multiplier
  $z^\star = (K^\top)^\dagger (-\nabla G(u^\star)) \in \mathrm{range}(K)$, and uniqueness.
- `apapcIter_convergence`, `apapcIter_convergence_endomorphism`,
  `exists_apapc_witness_finTwo`: accelerated linear convergence of APAPC, endomorphism
  specialization (`Y = U`), and rank-deficient `EuclideanSpace ℝ (Fin 2)` witness.

## Source correspondence
- `\eqref{eq:compact}`: `apapcPrimalSol`, `apapcDualSol`,
  `existsUnique_apapc_primal_sol`, `apapcPrimalSol_spec`,
  `existsUnique_apapc_dual_sol`, `apapcDualSol_spec`.
- `\label{alg:apapc}` (lines 448–464): `APAPCState`, `apapcStep`,
  `apapcIter`, `apapcIter_zero`, `apapcIter_succ`.
- `\label{prop:apapc}` (lines 475–493): `apapcIter_convergence`,
  `apapcIter_convergence_endomorphism`.

## Formalization Notes
None. For general $K : U \to_L Y$, $z^k \in U$ and $z^\star \in Y$, so the initial dual term is
$\frac{1}{\theta}\|0 - z^\star\|^2$ (`apapcIter_convergence`), specializing verbatim
to $\frac{1}{\theta}\|z^0 - z^\star\|^2$ when `Y = U`
(`apapcIter_convergence_endomorphism`).
-/

@[expose] public section

open PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace

namespace Papers.arxiv_2407_02020

/-- State of the Accelerated Proximal Alternating Predictor-Corrector (APAPC) method at a single
iteration, storing primal iterate `u`, extrapolated iterate `uF`, and dual image `z`. -/
@[ext]
structure APAPCState (U : Type*) where
  /-- Current primal iterate $u^k$. -/
  u : U
  /-- Current extrapolated/averaged primal iterate $u_f^k$. -/
  uF : U
  /-- Current primal-space dual iterate $z^k$. -/
  z : U

section Algorithm
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One step of the APAPC algorithm for minimizing `G : U → ℝ` subject to `K u = b'` with step-size
parameters `η θ α τ : ℝ`. -/
noncomputable def apapcStep (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) (η θ α τ : ℝ)
    (s : APAPCState U) : APAPCState U :=
  let uG := τ • s.u + (1 - τ) • s.uF
  let uHalf := (1 + η * α)⁻¹ • (s.u - η • (gradient G uG - α • uG + s.z))
  let zNext := s.z + θ • K.adjoint (K uHalf - b')
  let uNext := (1 + η * α)⁻¹ • (s.u - η • (gradient G uG - α • uG + zNext))
  let uFNext := uG + (2 * τ / (2 - τ)) • (uNext - s.u)
  { u := uNext, uF := uFNext, z := zNext }

/-- Definitional unfolding of `apapcStep`. -/
theorem apapcStep_def (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) (η θ α τ : ℝ) (s : APAPCState U) :
    apapcStep G K b' η θ α τ s =
      let uG := τ • s.u + (1 - τ) • s.uF
      let uHalf := (1 + η * α)⁻¹ • (s.u - η • (gradient G uG - α • uG + s.z))
      let zNext := s.z + θ • K.adjoint (K uHalf - b')
      let uNext := (1 + η * α)⁻¹ • (s.u - η • (gradient G uG - α • uG + zNext))
      let uFNext := uG + (2 * τ / (2 - τ)) • (uNext - s.u)
      { u := uNext, uF := uFNext, z := zNext } := rfl

@[simp, grind =] theorem apapcStep_z (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) (η θ α τ : ℝ)
    (s : APAPCState U) : (apapcStep G K b' η θ α τ s).z = s.z + θ • K.adjoint
      (K ((1 + η * α)⁻¹ • (s.u - η • (gradient G (τ • s.u + (1 - τ) • s.uF) -
        α • (τ • s.u + (1 - τ) • s.uF) + s.z))) - b') := rfl

@[simp, grind =] theorem apapcStep_u (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) (η θ α τ : ℝ)
    (s : APAPCState U) : (apapcStep G K b' η θ α τ s).u = (1 + η * α)⁻¹ •
      (s.u - η • (gradient G (τ • s.u + (1 - τ) • s.uF) -
        α • (τ • s.u + (1 - τ) • s.uF) + (apapcStep G K b' η θ α τ s).z)) := rfl

@[simp, grind =] theorem apapcStep_uF (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) (η θ α τ : ℝ)
    (s : APAPCState U) : (apapcStep G K b' η θ α τ s).uF = (τ • s.u + (1 - τ) • s.uF) +
      (2 * τ / (2 - τ)) • ((apapcStep G K b' η θ α τ s).u - s.u) := rfl

/-- Sequence of APAPC iterates initialized at `(u₀, u₀, 0)`. -/
noncomputable def apapcIter (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) (η θ α τ : ℝ) (u₀ : U) :
    ℕ → APAPCState U
  | 0 => { u := u₀, uF := u₀, z := 0 }
  | k + 1 => apapcStep G K b' η θ α τ (apapcIter G K b' η θ α τ u₀ k)

/-- Definitional formula for `apapcIter` at `k = 0`. -/
@[simp, grind =] theorem apapcIter_zero (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) (η θ α τ : ℝ)
    (u₀ : U) : apapcIter G K b' η θ α τ u₀ 0 = { u := u₀, uF := u₀, z := 0 } := rfl

/-- One-step recursion formula for `apapcIter`. -/
@[simp, grind =] theorem apapcIter_succ (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) (η θ α τ : ℝ)
    (u₀ : U) (k : ℕ) : apapcIter G K b' η θ α τ u₀ (k + 1) =
      apapcStep G K b' η θ α τ (apapcIter G K b' η θ α τ u₀ k) := rfl
end Algorithm

section PrimalSolDef
variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Canonical primal solution of $\min_{K u = b'} G(u)$, selected when a minimizer exists. -/
noncomputable def apapcPrimalSol (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) : U :=
  Classical.epsilon fun u ↦ K u = b' ∧ IsMinOn G {v : U | K v = b'} u

/-- Definitional unfolding of `apapcPrimalSol`. -/
theorem apapcPrimalSol_def (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) : apapcPrimalSol G K b' =
    Classical.epsilon fun u ↦ K u = b' ∧ IsMinOn G {v : U | K v = b'} u := rfl
end PrimalSolDef

section InnerProductHelpers
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private lemma bregmanDivergence_shifted_eq {G : U → ℝ} (hDiff : Differentiable ℝ G)
    (α : ℝ) (u v : U) :
    bregmanDivergence (fun x ↦ G x - α / 2 * ‖x‖ ^ 2) u v =
      bregmanDivergence G u v - α / 2 * ‖u - v‖ ^ 2 := by
  have hfun : (fun x : U ↦ G x - α / 2 * ‖x‖ ^ 2) =
      fun x ↦ 1 * G x + (-α) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by ext x; ring
  rw [hfun, bregmanDivergence_linear_comb (hDiff v) (hasFDerivAt_half_norm_sq v).differentiableAt,
    bregmanDivergence_half_norm_sq]; ring

private lemma norm_affine_comb_sq {p q : ℝ} (hpq : p + q = 1) (a b : U) :
    ‖p • a + q • b‖ ^ 2 = p * ‖a‖ ^ 2 + q * ‖b‖ ^ 2 - p * q * ‖a - b‖ ^ 2 := by
  have hq : q = 1 - p := by linarith
  subst hq
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

private lemma apapc_quad_uF_step {τ α : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (hα_nn : 0 ≤ α)
    {u uNext uF uG uFNext uStar : U} (huG : uG = τ • u + (1 - τ) • uF)
    (huFNext : uFNext = uG + (2 * τ / (2 - τ)) • (uNext - u)) :
    (1 + 2 * (1 - τ) / τ) * (α / 2) * ‖uFNext - uStar‖ ^ 2 -
      (2 * (1 - τ) / τ) * (α / 2) * ‖uF - uStar‖ ^ 2 ≤
      α * ‖uNext - uStar‖ ^ 2 - (α / 2) * ‖uG - uStar‖ ^ 2 +
        (α * τ ^ 2 / (2 - τ)) * ‖uNext - u‖ ^ 2 := by
  set c := 2 * (1 - τ) / τ
  have h2τ : 0 < 2 - τ := by linarith
  have h1τ : 0 ≤ 1 - τ := by linarith
  have hcomb : (1 - τ / 2) • (uFNext - uStar) + (τ / 2) • (uG - uStar) =
      τ • (uNext - uStar) + (1 - τ) • (uF - uStar) := by
    have hstep : (1 - τ / 2) • ((2 * τ / (2 - τ)) • (uNext - u)) = τ • (uNext - u) := by
      rw [smul_smul]; congr 1; field_simp [h2τ.ne']
    rw [show τ • (uNext - uStar) + (1 - τ) • (uF - uStar) = (uG - uStar) + τ • (uNext - u) by
      rw [huG]; module, ← hstep, huFNext]; module
  have hlhs := norm_affine_comb_sq (p := 1 - τ / 2) (q := τ / 2) (by ring)
    (uFNext - uStar) (uG - uStar)
  have hrhs_le : ‖τ • (uNext - uStar) + (1 - τ) • (uF - uStar)‖ ^ 2 ≤
      τ * ‖uNext - uStar‖ ^ 2 + (1 - τ) * ‖uF - uStar‖ ^ 2 := by
    rw [norm_affine_comb_sq (p := τ) (q := 1 - τ) (by ring)]
    linarith [show 0 ≤ τ * (1 - τ) * ‖(uNext - uStar) - (uF - uStar)‖ ^ 2 by positivity]
  rw [hcomb, show (uFNext - uStar) - (uG - uStar) = (2 * τ / (2 - τ)) • (uNext - u) by
    rw [huFNext]; abel] at hlhs
  have hdiff_sq : (1 - τ / 2) * (τ / 2) * ‖(2 * τ / (2 - τ)) • (uNext - u)‖ ^ 2 =
      (τ ^ 3 / (2 - τ)) * ‖uNext - u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; field_simp [h2τ.ne']
  rw [hdiff_sq] at hlhs
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (1 - τ / 2) * ‖uFNext - uStar‖ ^ 2 + (τ / 2) * ‖uG - uStar‖ ^ 2 -
      (τ ^ 3 / (2 - τ)) * ‖uNext - u‖ ^ 2 ≤
      τ * ‖uNext - uStar‖ ^ 2 + (1 - τ) * ‖uF - uStar‖ ^ 2) (div_nonneg hα_nn hτ_pos.le)
  rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    show (α / τ) * (1 - τ / 2) = (1 + c) * (α / 2) by
      dsimp only [c]; field_simp [hτ_pos.ne']; ring,
    show (α / τ) * (τ / 2) = α / 2 by field_simp [hτ_pos.ne'],
    show (α / τ) * (τ ^ 3 / (2 - τ)) = α * τ ^ 2 / (2 - τ) by field_simp [hτ_pos.ne', h2τ.ne'],
    div_mul_cancel₀ α hτ_pos.ne',
    show (α / τ) * (1 - τ) = c * (α / 2) by dsimp only [c]; field_simp [hτ_pos.ne']] at hmul
  linarith
end InnerProductHelpers

section HilbertPotentialHelpers
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma bregmanDivergence_eq_of_differentiable {G : U → ℝ} (hDiff : Differentiable ℝ G)
    (u₂ u₁ : U) : bregmanDivergence G u₂ u₁ = G u₂ - G u₁ - ⟪gradient G u₁, u₂ - u₁⟫_ℝ := by
  rw [(hasGradientAt_iff_hasFDerivAt_innerSL.mp (hDiff u₁).hasGradientAt).bregmanDivergence_eq,
    innerSL_apply_apply]

private lemma strongConvexOn_of_bregman_lower {G : U → ℝ} {μ_G : ℝ}
    (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁) :
    StrongConvexOn univ μ_G G := by
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ fun u _ ↦ (hDiff u).hasGradientAt]
  exact fun u₁ _ u₂ _ ↦ by
    linarith [hStrong u₁ u₂, bregmanDivergence_eq_of_differentiable hDiff u₂ u₁]

private lemma hasFDerivAt_shifted_potential {G : U → ℝ} (hDiff : Differentiable ℝ G)
    (α : ℝ) (u : U) :
    HasFDerivAt (fun x ↦ G x - α / 2 * ‖x‖ ^ 2) (innerSL ℝ (gradient G u - α • u)) u := by
  rw [show (fun x : U ↦ G x - α / 2 * ‖x‖ ^ 2) =
      fun x ↦ G x - α * ((1 / 2 : ℝ) * ‖x‖ ^ 2) by ext x; ring,
    show innerSL ℝ (gradient G u - α • u) = innerSL ℝ (gradient G u) - α • innerSL ℝ u by
      ext w; simp]
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hDiff u).hasGradientAt).sub
    ((hasFDerivAt_half_norm_sq u).const_smul α)

private lemma apapc_nesterov_bregman_step {G : U → ℝ} {μ_G L_G τ : ℝ}
    (hμG : 0 < μ_G) (hLG_pos : 0 < L_G) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    (hSmooth : ∀ u₁ u₂ : U, bregmanDivergence G u₂ u₁ ≤ L_G / 2 * ‖u₂ - u₁‖ ^ 2)
    {u uNext uF uG uFNext uStar : U} (huG : uG = τ • u + (1 - τ) • uF)
    (huFNext : uFNext = uG + (2 * τ / (2 - τ)) • (uNext - u)) :
    (1 + 2 * (1 - τ) / τ) * bregmanDivergence G uFNext uStar -
      (2 * (1 - τ) / τ) * bregmanDivergence G uF uStar +
      (1 / L_G) * ‖(gradient G uG - μ_G • uG) - (gradient G uStar - μ_G • uStar)‖ ^ 2 -
      μ_G * ‖uNext - uStar‖ ^ 2 - (2 * τ * L_G) * ‖uNext - u‖ ^ 2 ≤
      2 * ⟪(gradient G uG - μ_G • uG) - (gradient G uStar - μ_G • uStar), uNext - uStar⟫_ℝ := by
  set H : U → ℝ := fun x ↦ G x - μ_G / 2 * ‖x‖ ^ 2
  set gH : U → U := fun x ↦ gradient G x - μ_G • x; set c := 2 * (1 - τ) / τ
  have h2τ : 0 < 2 - τ := by linarith
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have huFNext_sub : uFNext - uG = (2 * τ / (2 - τ)) • (uNext - u) :=
    huFNext.symm ▸ add_sub_cancel_left _ _
  have hvec : (2 : ℝ) • (uNext - uStar) =
      (1 + c) • (uFNext - uG) + (2 : ℝ) • (uG - uStar) - c • (uF - uG) := by
    have h1 : (1 + c) * (2 * τ / (2 - τ)) = 2 := by
      dsimp only [c]; field_simp [hτ_pos.ne', h2τ.ne']; ring
    rw [huFNext_sub, smul_smul, h1, huG]; dsimp only [c]
    rw [show (2 * (1 - τ) / τ) • (uF - (τ • u + (1 - τ) • uF)) = (2 * (1 - τ)) • (uF - u) by
      rw [show uF - (τ • u + (1 - τ) • uF) = τ • (uF - u) by module, smul_smul]
      congr 1; field_simp [hτ_pos.ne']]; module
  have hinner_split : 2 * ⟪gH uG - gH uStar, uNext - uStar⟫_ℝ =
      (1 + c) * ⟪gH uG - gH uStar, uFNext - uG⟫_ℝ +
        2 * ⟪gH uG - gH uStar, uG - uStar⟫_ℝ - c * ⟪gH uG - gH uStar, uF - uG⟫_ℝ := by
    rw [← inner_smul_right, hvec, inner_sub_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_smul_right]
  have hfd_uG := hasFDerivAt_shifted_potential hDiff μ_G uG
  have hfd_star := hasFDerivAt_shifted_potential hDiff μ_G uStar
  have h3_next : ⟪gH uG - gH uStar, uFNext - uG⟫_ℝ = bregmanDivergence H uFNext uStar -
      bregmanDivergence H uG uStar - bregmanDivergence H uFNext uG := by
    have h := hfd_uG.bregmanDivergence_three_point hfd_star uFNext
    simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left] at h; linarith
  have h3_uF : ⟪gH uG - gH uStar, uF - uG⟫_ℝ = bregmanDivergence H uF uStar -
      bregmanDivergence H uG uStar - bregmanDivergence H uF uG := by
    have h := hfd_uG.bregmanDivergence_three_point hfd_star uF
    simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left] at h; linarith
  have hsymm : ⟪gH uG - gH uStar, uG - uStar⟫_ℝ =
      bregmanDivergence H uG uStar + bregmanDivergence H uStar uG := by
    have h := hfd_uG.bregmanDivergence_add_symm hfd_star
    simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left] at h; linarith
  have hgrad : (1 / L_G) * ‖gH uG - gH uStar‖ ^ 2 ≤ 2 * bregmanDivergence H uStar uG := by
    set w : U := uStar - (1 / L_G) • (gH uStar - gH uG)
    have h3w := hfd_star.bregmanDivergence_three_point hfd_uG w
    have h0 : 0 ≤ bregmanDivergence H w uG := by
      rw [bregmanDivergence_shifted_eq hDiff μ_G w uG]; linarith [hStrong uG w]
    have hwu : bregmanDivergence H w uStar ≤ L_G / 2 * ‖w - uStar‖ ^ 2 := by
      rw [bregmanDivergence_shifted_eq hDiff μ_G w uStar]
      linarith [hSmooth uStar w, show 0 ≤ μ_G / 2 * ‖w - uStar‖ ^ 2 by positivity]
    have hw_sub : w - uStar = -((1 / L_G) • (gH uStar - gH uG)) := by simp [w]
    have hin : (innerSL ℝ (gH uStar) - innerSL ℝ (gH uG)) (w - uStar) =
        -(1 / L_G) * ‖gH uStar - gH uG‖ ^ 2 := by
      rw [hw_sub, map_neg, map_smul, sub_apply, innerSL_apply_apply, innerSL_apply_apply,
        ← inner_sub_left, smul_eq_mul, real_inner_self_eq_norm_sq]; ring
    have hnm : L_G / 2 * ‖w - uStar‖ ^ 2 = (1 / 2) * ((1 / L_G) * ‖gH uStar - gH uG‖ ^ 2) := by
      rw [hw_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      field_simp [hLG_pos.ne']
    change bregmanDivergence H w uG = bregmanDivergence H w uStar + bregmanDivergence H uStar uG +
      (innerSL ℝ (gH uStar) - innerSL ℝ (gH uG)) (w - uStar) at h3w
    rw [norm_sub_rev (gH uG) (gH uStar)]; linarith
  have hH_uFuG_nn : 0 ≤ c * bregmanDivergence H uF uG := mul_nonneg hc_nn (by
    rw [bregmanDivergence_shifted_eq hDiff μ_G uF uG]; linarith [hStrong uG uF])
  have hH_uG_nn : 0 ≤ bregmanDivergence H uG uStar := by
    rw [bregmanDivergence_shifted_eq hDiff μ_G uG uStar]; linarith [hStrong uStar uG]
  have hH_next_le : (1 + c) * bregmanDivergence H uFNext uG ≤
      (2 * τ * (L_G - μ_G) / (2 - τ)) * ‖uNext - u‖ ^ 2 := by
    have hsm : bregmanDivergence H uFNext uG ≤ (L_G - μ_G) / 2 * ‖uFNext - uG‖ ^ 2 := by
      rw [bregmanDivergence_shifted_eq hDiff μ_G uFNext uG]; linarith [hSmooth uG uFNext]
    refine (mul_le_mul_of_nonneg_left hsm (by linarith)).trans_eq ?_
    rw [huFNext_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    dsimp only [c]; field_simp [hτ_pos.ne', h2τ.ne']; ring
  have hquad := apapc_quad_uF_step hτ_pos hτ_le hμG.le huG huFNext (uStar := uStar)
  have hsp1 : (1 + c) * bregmanDivergence H uFNext uStar +
      (1 + c) * (μ_G / 2) * ‖uFNext - uStar‖ ^ 2 = (1 + c) * bregmanDivergence G uFNext uStar := by
    rw [bregmanDivergence_shifted_eq hDiff μ_G uFNext uStar]; ring
  have hsp0 : c * bregmanDivergence H uF uStar + c * (μ_G / 2) * ‖uF - uStar‖ ^ 2 =
      c * bregmanDivergence G uF uStar := by
    rw [bregmanDivergence_shifted_eq hDiff μ_G uF uStar]; ring
  have hloss : (2 * τ * (L_G - μ_G) / (2 - τ)) * ‖uNext - u‖ ^ 2 +
      (μ_G * τ ^ 2 / (2 - τ)) * ‖uNext - u‖ ^ 2 ≤ (2 * τ * L_G) * ‖uNext - u‖ ^ 2 := by
    rw [← add_mul]
    have halg : 2 * τ * (L_G - μ_G) / (2 - τ) + μ_G * τ ^ 2 / (2 - τ) =
        2 * τ * L_G / (2 - τ) - τ * μ_G := by field_simp [h2τ.ne']; ring
    have hdiv : 2 * τ * L_G / (2 - τ) ≤ 2 * τ * L_G := div_le_self (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hτ_pos hμG]) (sq_nonneg _)
  have hG_uG_nn : 0 ≤ (μ_G / 2) * ‖uG - uStar‖ ^ 2 := by positivity
  change (1 + c) * bregmanDivergence G uFNext uStar - c * bregmanDivergence G uF uStar +
    (1 / L_G) * ‖gH uG - gH uStar‖ ^ 2 - μ_G * ‖uNext - uStar‖ ^ 2 -
    (2 * τ * L_G) * ‖uNext - u‖ ^ 2 ≤ 2 * ⟪gH uG - gH uStar, uNext - uStar⟫_ℝ
  change (1 + c) * (μ_G / 2) * ‖uFNext - uStar‖ ^ 2 - c * (μ_G / 2) * ‖uF - uStar‖ ^ 2 ≤ _ at hquad
  rw [hinner_split, h3_next, h3_uF, hsymm]; linarith
end HilbertPotentialHelpers

private lemma weighted_norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {a₁ a₂ a₃ : E} {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) :
    ‖a₁ + a₂ + a₃‖ ^ 2 ≤
      (1 / w₁ + 1 / w₂ + 1 / w₃) * (w₁ * ‖a₁‖ ^ 2 + w₂ * ‖a₂‖ ^ 2 + w₃ * ‖a₃‖ ^ 2) := by
  set x₁ := ‖a₁‖; set x₂ := ‖a₂‖; set x₃ := ‖a₃‖
  have htri : ‖a₁ + a₂ + a₃‖ ^ 2 ≤ (x₁ + x₂ + x₃) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      ((norm_add_le (a₁ + a₂) a₃).trans (add_le_add_left (norm_add_le a₁ a₂) x₃))
  have hident : (w₁ * w₂ * w₃) * ((1 / w₁ + 1 / w₂ + 1 / w₃) *
      (w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 + w₃ * x₃ ^ 2)) - (w₁ * w₂ * w₃) * (x₁ + x₂ + x₃) ^ 2 =
      w₃ * (w₁ * x₁ - w₂ * x₂) ^ 2 + w₁ * (w₂ * x₂ - w₃ * x₃) ^ 2 +
        w₂ * (w₃ * x₃ - w₁ * x₁) ^ 2 := by field_simp [hw₁.ne', hw₂.ne', hw₃.ne']; ring
  have hnn : 0 ≤ w₃ * (w₁ * x₁ - w₂ * x₂) ^ 2 + w₁ * (w₂ * x₂ - w₃ * x₃) ^ 2 +
      w₂ * (w₃ * x₃ - w₁ * x₁) ^ 2 := by positivity
  exact htri.trans (le_of_mul_le_mul_left (by linarith) (show 0 < w₁ * w₂ * w₃ by positivity))

section PrimalKKT
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Existence and uniqueness of the primal minimizer of a differentiable $\mu_G$-strongly convex
potential `G` over the nonempty affine subspace `{u : U | K u = b'}`. -/
theorem existsUnique_apapc_primal_sol {G : U → ℝ} {K : U →L[ℝ] Y} {b' : Y} {μ_G : ℝ}
    (hμG : 0 < μ_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    (hb' : b' ∈ LinearMap.range K.toLinearMap) :
    ∃! uStar : U, K uStar = b' ∧ IsMinOn G {u : U | K u = b'} uStar := by
  obtain ⟨u₀, hu₀⟩ := hb'; change K u₀ = b' at hu₀
  let N : Submodule ℝ U := LinearMap.ker K.toLinearMap; let φ : N → ℝ := fun v ↦ G (u₀ + v)
  have hG_sc := strongConvexOn_of_bregman_lower hDiff hStrong
  have hφ_sc : StrongConvexOn univ μ_G φ := ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ by
    have hcomb : u₀ + ((a • v₁ + b • v₂ : N) : U) = a • (u₀ + (v₁ : U)) + b • (u₀ + (v₂ : U)) := by
      nth_rw 1 [show u₀ = a • u₀ + b • u₀ by rw [← add_smul, hab, one_smul]]
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]; module
    have hnorm : ‖(u₀ + (v₁ : U)) - (u₀ + (v₂ : U))‖ = ‖v₁ - v₂‖ := by
      rw [show (u₀ + (v₁ : U)) - (u₀ + (v₂ : U)) = ((v₁ - v₂ : N) : U) by
        rw [Submodule.coe_sub]; abel, Submodule.norm_coe]
    simpa only [φ, hcomb, hnorm] using
      hG_sc.2 (mem_univ (u₀ + (v₁ : U))) (mem_univ (u₀ + (v₂ : U))) ha hb hab⟩
  obtain ⟨vStar, hv_min, hv_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμG hφ_sc
  rw [isMinOn_iff] at hv_min
  refine ⟨u₀ + vStar, ⟨?_, isMinOn_iff.mpr fun u hu ↦ ?_⟩, fun u' ⟨hu'_eq, hu'_min⟩ ↦ ?_⟩
  · have hv0 : K vStar = 0 := LinearMap.mem_ker.mp vStar.2; rw [map_add, hu₀, hv0, add_zero]
  · rw [Set.mem_ofPred_eq] at hu
    have hmem : u - u₀ ∈ N := LinearMap.mem_ker.mpr (by change K (u - u₀) = 0; simp [hu, hu₀])
    simpa only [φ, add_sub_cancel] using hv_min ⟨u - u₀, hmem⟩ (mem_univ _)
  · rw [isMinOn_iff] at hu'_min
    have hmem' : u' - u₀ ∈ N :=
      LinearMap.mem_ker.mpr (by change K (u' - u₀) = 0; simp [hu'_eq, hu₀])
    let v' : N := ⟨u' - u₀, hmem'⟩
    have hv'_min : IsMinOn φ univ v' := isMinOn_iff.mpr fun v _ ↦ by
      have hv0 : K v = 0 := LinearMap.mem_ker.mp v.2
      have hfeas : K (u₀ + (v : U)) = b' := by rw [map_add, hu₀, hv0, add_zero]
      simpa only [φ, v', add_sub_cancel] using hu'_min (u₀ + (v : U)) hfeas
    rw [← add_sub_cancel u₀ u', show (u' - u₀ : U) = (v' : U) from rfl, hv_uniq v' hv'_min]

/-- `apapcPrimalSol` is feasible (`K uStar = b'`) and minimizes `G` over
`{u : U | K u = b'}`. -/
theorem apapcPrimalSol_spec {G : U → ℝ} {K : U →L[ℝ] Y} {b' : Y} {μ_G : ℝ}
    (hμG : 0 < μ_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    (hb' : b' ∈ LinearMap.range K.toLinearMap) :
    K (apapcPrimalSol G K b') = b' ∧
      IsMinOn G {u : U | K u = b'} (apapcPrimalSol G K b') := by
  obtain ⟨uStar, huStar, _⟩ := existsUnique_apapc_primal_sol hμG hDiff hStrong hb'
  exact Classical.epsilon_spec
    (p := fun u ↦ K u = b' ∧ IsMinOn G {v : U | K v = b'} u) ⟨uStar, huStar⟩

/-- Uniqueness of `apapcPrimalSol`: any feasible minimizer of `G` on
`{v : U | K v = b'}` equals `apapcPrimalSol G K b'`. -/
theorem eq_apapcPrimalSol_of_isMinOn {G : U → ℝ} {K : U →L[ℝ] Y} {b' : Y} {μ_G : ℝ}
    (hμG : 0 < μ_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    {u : U} (hu : K u = b') (hmin : IsMinOn G {v : U | K v = b'} u) :
    u = apapcPrimalSol G K b' := by
  have hb' : b' ∈ LinearMap.range K.toLinearMap := ⟨u, hu⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_apapc_primal_sol hμG hDiff hStrong hb'
  exact (huniq u ⟨hu, hmin⟩).trans
    (huniq (apapcPrimalSol G K b') (apapcPrimalSol_spec hμG hDiff hStrong hb')).symm
end PrimalKKT

section PrimalKKTSuff
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- KKT sufficiency for `apapcPrimalSol`: any feasible `u : U` admitting some dual
multiplier `z : Y` with `gradient G u + K.adjoint z = 0` equals `apapcPrimalSol G K b'`. -/
theorem eq_apapcPrimalSol_of_kkt {G : U → ℝ} {K : U →L[ℝ] Y} {b' : Y} {μ_G : ℝ}
    (hμG : 0 < μ_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    {u : U} {z : Y} (hu : K u = b') (hkkt : gradient G u + K.adjoint z = 0) :
    u = apapcPrimalSol G K b' := by
  refine eq_apapcPrimalSol_of_isMinOn hμG hDiff hStrong hu (isMinOn_iff.mpr fun v hv ↦ ?_)
  rw [Set.mem_ofPred_eq] at hv
  have hlow := hStrong u v; rw [bregmanDivergence_eq_of_differentiable hDiff v u] at hlow
  have hinner : ⟪gradient G u, v - u⟫_ℝ = 0 := by
    rw [eq_neg_of_add_eq_zero_left hkkt, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
      map_sub, hv, hu, sub_self, inner_zero_right, neg_zero]
  linarith [show 0 ≤ μ_G / 2 * ‖v - u‖ ^ 2 by positivity]
end PrimalKKTSuff

section DualKKT
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Canonical dual KKT solution $z^\star = (K^\top)^\dagger (-\nabla G(u^\star)) \in Y$ in
$\mathrm{range}(K)$ associated with `apapcPrimalSol`. -/
noncomputable def apapcDualSol (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) : Y :=
  (K.adjoint.moorePenrose (Submodule.isClosed_of_finiteDimensional _))
    (-gradient G (apapcPrimalSol G K b'))

/-- Definitional unfolding of `apapcDualSol`. -/
theorem apapcDualSol_def (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y) :
    apapcDualSol G K b' =
      (K.adjoint.moorePenrose (Submodule.isClosed_of_finiteDimensional _))
        (-gradient G (apapcPrimalSol G K b')) := rfl

private lemma range_eq_ker_adjoint_orthogonal (K : U →L[ℝ] Y) :
    LinearMap.range K.toLinearMap = (LinearMap.ker K.adjoint.toLinearMap)ᗮ := by
  have h := K.adjoint.range_adjoint_eq_orthogonal_ker_of_isClosed_range
    (Submodule.isClosed_of_finiteDimensional _)
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- `apapcDualSol` lies in `LinearMap.range K.toLinearMap` and satisfies the KKT
stationarity equation `gradient G (apapcPrimalSol G K b') + K.adjoint zStar = 0`. -/
theorem apapcDualSol_spec {G : U → ℝ} {K : U →L[ℝ] Y} {b' : Y} {μ_G : ℝ}
    (hμG : 0 < μ_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    (hb' : b' ∈ LinearMap.range K.toLinearMap) :
    apapcDualSol G K b' ∈ LinearMap.range K.toLinearMap ∧
      gradient G (apapcPrimalSol G K b') + K.adjoint (apapcDualSol G K b') = 0 := by
  obtain ⟨huStar_eq, huStar_min⟩ := apapcPrimalSol_spec hμG hDiff hStrong hb'
  rw [isMinOn_iff] at huStar_min
  set uStar := apapcPrimalSol G K b'
  have hClosed : IsClosed (K.adjoint.range : Set U) := Submodule.isClosed_of_finiteDimensional _
  let N : Submodule ℝ U := LinearMap.ker K.toLinearMap; let ψ : N → ℝ := fun v ↦ G (uStar + v)
  have hloc : IsLocalMin ψ 0 := Filter.Eventually.of_forall fun v ↦ by
    have hv0 : K v = 0 := LinearMap.mem_ker.mp v.2
    have hfeas : K (uStar + (v : U)) = b' := by rw [map_add, huStar_eq, hv0, add_zero]
    simpa [ψ] using huStar_min (uStar + (v : U)) hfeas
  have hfd_G : HasFDerivAt G (innerSL ℝ (gradient G uStar)) (uStar + ((0 : N) : U)) := by
    simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hDiff uStar).hasGradientAt
  have hfd_sub : HasFDerivAt (fun v : N ↦ uStar + (v : U)) N.subtypeL 0 := by
    simpa using (N.subtypeL.hasFDerivAt (x := (0 : N))).const_add uStar
  have hzero_clm := hloc.hasFDerivAt_eq_zero
    (HasFDerivAt.comp (g := G) (f := fun v : N ↦ uStar + (v : U)) 0 hfd_G hfd_sub)
  have horth : -gradient G uStar ∈ (LinearMap.ker K.toLinearMap)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
      have hw_zero := DFunLike.congr_fun hzero_clm ⟨w, hw⟩
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply,
        zero_apply] at hw_zero
      rw [inner_neg_right, real_inner_comm, hw_zero, neg_zero]
  have hmem_adj : -gradient G uStar ∈ K.adjoint.range := by
    rwa [K.range_adjoint_eq_orthogonal_ker_of_isClosed_range
      (Submodule.isClosed_of_finiteDimensional _)]
  exact ⟨by rw [apapcDualSol_def, range_eq_ker_adjoint_orthogonal]
            exact K.adjoint.moorePenrose_apply_mem_ker_orthogonal hClosed (-gradient G uStar),
    by rw [apapcDualSol_def, K.adjoint.apply_moorePenrose_of_mem_range hClosed hmem_adj,
           add_neg_cancel]⟩

/-- Uniqueness of `apapcDualSol`: any multiplier `z ∈ LinearMap.range K.toLinearMap`
satisfying KKT stationarity at `apapcPrimalSol G K b'` equals `apapcDualSol G K b'`. -/
theorem eq_apapcDualSol {G : U → ℝ} {K : U →L[ℝ] Y} {b' : Y} {μ_G : ℝ}
    (hμG : 0 < μ_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    (hb' : b' ∈ LinearMap.range K.toLinearMap) {z : Y}
    (hz_mem : z ∈ LinearMap.range K.toLinearMap)
    (hz_kkt : gradient G (apapcPrimalSol G K b') + K.adjoint z = 0) :
    z = apapcDualSol G K b' := by
  obtain ⟨hzStar_mem, hzStar_kkt⟩ := apapcDualSol_spec hμG hDiff hStrong hb'
  have hsub_orth : z - apapcDualSol G K b' ∈ (LinearMap.ker K.adjoint.toLinearMap)ᗮ := by
    rw [← range_eq_ker_adjoint_orthogonal]; exact Submodule.sub_mem _ hz_mem hzStar_mem
  have hsub_ker : z - apapcDualSol G K b' ∈ LinearMap.ker K.adjoint.toLinearMap :=
    LinearMap.mem_ker.mpr (by
      change K.adjoint (z - apapcDualSol G K b') = 0
      rw [map_sub, eq_neg_of_add_eq_zero_right hz_kkt, eq_neg_of_add_eq_zero_right hzStar_kkt,
        sub_self])
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp hsub_orth _ hsub_ker))

/-- Existence and uniqueness of the dual KKT solution in `LinearMap.range K.toLinearMap`. -/
theorem existsUnique_apapc_dual_sol {G : U → ℝ} {K : U →L[ℝ] Y} {b' : Y} {μ_G : ℝ}
    (hμG : 0 < μ_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    (hb' : b' ∈ LinearMap.range K.toLinearMap) :
    ∃! zStar : Y, zStar ∈ LinearMap.range K.toLinearMap ∧
      gradient G (apapcPrimalSol G K b') + K.adjoint zStar = 0 :=
  ⟨apapcDualSol G K b', apapcDualSol_spec hμG hDiff hStrong hb',
    fun _ ⟨hz_mem, hz_kkt⟩ ↦ eq_apapcDualSol hμG hDiff hStrong hb' hz_mem hz_kkt⟩
end DualKKT

section PrecondAndDualSeq
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
private noncomputable def apapcDualSeq (G : U → ℝ) (K : U →L[ℝ] Y) (b' : Y)
    (η θ α τ : ℝ) (u₀ : U) : ℕ → Y
  | 0 => 0
  | k + 1 =>
    let s := apapcIter G K b' η θ α τ u₀ k; let uG := τ • s.u + (1 - τ) • s.uF
    apapcDualSeq G K b' η θ α τ u₀ k +
      θ • (K ((1 + η * α)⁻¹ • (s.u - η • (gradient G uG - α • uG + s.z))) - b')
private lemma apapcDualSeq_mem_and_z_eq (G : U → ℝ) {K : U →L[ℝ] Y} {b' : Y}
    (hb' : b' ∈ LinearMap.range K.toLinearMap) (η θ α τ : ℝ) (u₀ : U) (k : ℕ) :
    apapcDualSeq G K b' η θ α τ u₀ k ∈ LinearMap.range K.toLinearMap ∧
      (apapcIter G K b' η θ α τ u₀ k).z = K.adjoint (apapcDualSeq G K b' η θ α τ u₀ k) := by
  induction k with
  | zero => exact ⟨Submodule.zero_mem _, by simp [apapcDualSeq]⟩
  | succ k ih =>
    rcases ih with ⟨hy_mem, hz_eq⟩; dsimp only [apapcDualSeq, apapcIter_succ]
    exact ⟨Submodule.add_mem _ hy_mem
      (Submodule.smul_mem _ θ (Submodule.sub_mem _ (LinearMap.mem_range_self _ _) hb')),
      by rw [apapcStep_z, K.adjoint.map_add, K.adjoint.map_smul, hz_eq]⟩
private noncomputable def apapcPrecond (K : U →L[ℝ] Y) (η θ α : ℝ) : Y →L[ℝ] Y :=
  (1 / θ) • ContinuousLinearMap.id ℝ Y - (η / (1 + η * α)) • (K.comp K.adjoint)
private lemma apapcPrecond_three_point (K : U →L[ℝ] Y) (η θ α : ℝ) (a b : Y) :
    2 * ⟪a, apapcPrecond K η θ α (a - b)⟫_ℝ = ⟪a, apapcPrecond K η θ α a⟫_ℝ -
      ⟪b, apapcPrecond K η θ α b⟫_ℝ + ⟪a - b, apapcPrecond K η θ α (a - b)⟫_ℝ := by
  set P := apapcPrecond K η θ α
  have hsymm : ⟪b, P a⟫_ℝ = ⟪a, P b⟫_ℝ := by
    rw [real_inner_comm (P a) b]; simp only [P, apapcPrecond, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  simp only [map_sub, inner_sub_left, inner_sub_right]; linarith
private lemma apapcPrecond_bounds {K : U →L[ℝ] Y} {η θ α L_K : ℝ} (hη : 0 < η) (hα : 0 < α)
    (hLK : 0 < L_K) (hK_max : ‖K‖ ^ 2 ≤ L_K) (hθ : θ = 1 / (η * L_K)) (v : Y) :
    η * α / (θ * (1 + η * α)) * ‖v‖ ^ 2 ≤ ⟪v, apapcPrecond K η θ α v⟫_ℝ ∧
      ⟪v, apapcPrecond K η θ α v⟫_ℝ ≤ (1 / θ) * ‖v‖ ^ 2 := by
  have h1ηα : 0 < 1 + η * α := by positivity
  simp only [apapcPrecond, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_sub_right, inner_smul_right]
  rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  refine ⟨?_, by linarith [show 0 ≤ (η / (1 + η * α)) * ‖K.adjoint v‖ ^ 2 by positivity]⟩
  have h1 : ‖K.adjoint v‖ ≤ ‖K‖ * ‖v‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using K.adjoint.le_opNorm v
  have hadj : ‖K.adjoint v‖ ^ 2 ≤ L_K * ‖v‖ ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1).trans
      ((by linarith [mul_pow ‖K‖ ‖v‖ 2] : (‖K‖ * ‖v‖) ^ 2 ≤ ‖K‖ ^ 2 * ‖v‖ ^ 2).trans
        (mul_le_mul_of_nonneg_right hK_max (sq_nonneg _)))
  have hmul := mul_le_mul_of_nonneg_left hadj (show 0 ≤ η / (1 + η * α) by positivity)
  have hcoef : (1 / θ) - (η / (1 + η * α)) * L_K = η * α / (θ * (1 + η * α)) := by
    rw [hθ]; field_simp [hη.ne', hLK.ne', h1ηα.ne']; ring
  nlinarith

private lemma apapc_apply_sub_eq_precond (G : U → ℝ) {K : U →L[ℝ] Y} {b' : Y}
    (hb' : b' ∈ LinearMap.range K.toLinearMap) {uStar : U} (huStar : K uStar = b')
    {η θ α τ : ℝ} (hθ : 0 < θ) (u₀ : U) (k : ℕ) :
    K ((apapcIter G K b' η θ α τ u₀ (k + 1)).u - uStar) =
      apapcPrecond K η θ α
        (apapcDualSeq G K b' η θ α τ u₀ (k + 1) - apapcDualSeq G K b' η θ α τ u₀ k) := by
  set y := apapcDualSeq G K b' η θ α τ u₀; set s := apapcIter G K b' η θ α τ u₀ k
  set g := gradient G (τ • s.u + (1 - τ) • s.uF) - α • (τ • s.u + (1 - τ) • s.uF)
  set uHalf := (1 + η * α)⁻¹ • (s.u - η • (g + s.z))
  have hz_k : s.z = K.adjoint (y k) := (apapcDualSeq_mem_and_z_eq G hb' η θ α τ u₀ k).2
  have hz_succ := (apapcDualSeq_mem_and_z_eq G hb' η θ α τ u₀ (k + 1)).2
  have hy_diff : y (k + 1) - y k = θ • (K uHalf - b') := add_sub_cancel_left _ _
  have hu_diff : (apapcIter G K b' η θ α τ u₀ (k + 1)).u =
      uHalf - (η / (1 + η * α)) • K.adjoint (y (k + 1) - y k) := by
    rw [show (apapcIter G K b' η θ α τ u₀ (k + 1)).u =
      (1 + η * α)⁻¹ • (s.u - η • (g + (apapcIter G K b' η θ α τ u₀ (k + 1)).z)) by
      simp only [apapcIter_succ, apapcStep_u, s, g], hz_succ]; dsimp only [uHalf]
    rw [hz_k, div_eq_inv_mul, mul_smul, map_sub, show s.u - η • (g + K.adjoint (y (k + 1))) =
      (s.u - η • (g + K.adjoint (y k))) - η • (K.adjoint (y (k + 1)) - K.adjoint (y k)) by
      module, smul_sub]
  rw [K.map_sub, huStar, hu_diff, K.map_sub, sub_right_comm, show K uHalf - b' =
    (1 / θ) • (y (k + 1) - y k) by rw [hy_diff, smul_smul, one_div_mul_cancel hθ.ne', one_smul],
    K.map_smul]
  simp only [apapcPrecond, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]

private lemma apapc_primal_optimality_step (G : U → ℝ) {K : U →L[ℝ] Y} {b' : Y}
    (hb' : b' ∈ LinearMap.range K.toLinearMap) {uStar uG : U} {zStar : Y}
    (hkkt : gradient G uStar + K.adjoint zStar = 0)
    (η θ α τ : ℝ) (hη : 0 < η) (h1ηα : 0 < 1 + η * α) (u₀ : U) (k : ℕ)
    (huG : uG = τ • (apapcIter G K b' η θ α τ u₀ k).u +
      (1 - τ) • (apapcIter G K b' η θ α τ u₀ k).uF) :
    (1 / η + α) • ((apapcIter G K b' η θ α τ u₀ (k + 1)).u - uStar) -
      (1 / η) • ((apapcIter G K b' η θ α τ u₀ k).u - uStar) +
      ((gradient G uG - α • uG) - (gradient G uStar - α • uStar)) +
      K.adjoint (apapcDualSeq G K b' η θ α τ u₀ (k + 1) - zStar) = 0 := by
  set s_k := apapcIter G K b' η θ α τ u₀ k; set s_succ := apapcIter G K b' η θ α τ u₀ (k + 1)
  have hz_succ := (apapcDualSeq_mem_and_z_eq G hb' η θ α τ u₀ (k + 1)).2
  have hu_eq : (1 + η * α) • s_succ.u = s_k.u - η • (gradient G uG - α • uG + s_succ.z) := by
    rw [show s_succ.u = (1 + η * α)⁻¹ • (s_k.u - η • (gradient G uG - α • uG + s_succ.z)) by
      simp only [s_succ, apapcIter_succ, apapcStep_u, s_k, ← huG],
      smul_smul, mul_inv_cancel₀ h1ηα.ne', one_smul]
  have hu_scaled : (1 / η + α) • s_succ.u =
      (1 / η) • s_k.u - (gradient G uG - α • uG) - s_succ.z := by
    rw [← show (1 / η) • ((1 + η * α) • s_succ.u) = (1 / η + α) • s_succ.u by
      rw [smul_smul]; congr 1; field_simp [hη.ne'], hu_eq, smul_sub, smul_smul,
      one_div_mul_cancel hη.ne', one_smul, sub_add_eq_sub_sub]
  have hstar_zero : α • uStar + (gradient G uStar - α • uStar) + K.adjoint zStar = 0 := by
    rw [show α • uStar + (gradient G uStar - α • uStar) = gradient G uStar by abel, hkkt]
  rw [smul_sub, smul_sub, hu_scaled, hz_succ, map_sub, ← neg_eq_zero]
  convert hstar_zero using 1; module
end PrecondAndDualSeq

private lemma apapc_rate_param_bounds {μ_K L_K μ_G L_G : ℝ}
    (hμK : 0 < μ_K) (hLK_ge : μ_K ≤ L_K) (hμG : 0 < μ_G) (hLG : μ_G ≤ L_G) :
    let κ_K := L_K / μ_K; let κ_G := L_G / μ_G
    let τ := min 1 (1 / 2 * Real.sqrt (κ_K / κ_G)); let η := 1 / (4 * τ * L_G)
    let c := 2 * (1 - τ) / τ; let δ := 1 / 4 * min (1 / Real.sqrt (κ_G * κ_K)) (1 / κ_K)
    0 < δ ∧ 2 * δ ≤ η * μ_G ∧ c * δ ≤ 1 ∧ δ * (κ_K * (2 + 2 * η * μ_G + η * L_G)) ≤ 1 := by
  dsimp only
  set κ_K := L_K / μ_K; set κ_G := L_G / μ_G
  set r := Real.sqrt (κ_K / κ_G); set s := Real.sqrt (κ_G * κ_K)
  set τ := min 1 (1 / 2 * r); set η := 1 / (4 * τ * L_G)
  set c := 2 * (1 - τ) / τ; set δ := 1 / 4 * min (1 / s) (1 / κ_K)
  have hLG_pos : 0 < L_G := lt_of_lt_of_le hμG hLG
  have hκK_ge : 1 ≤ κ_K := (one_le_div hμK).mpr hLK_ge
  have hκG_ge : 1 ≤ κ_G := (one_le_div hμG).mpr hLG
  have hκK_pos : 0 < κ_K := lt_of_lt_of_le zero_lt_one hκK_ge
  have hκG_pos : 0 < κ_G := lt_of_lt_of_le zero_lt_one hκG_ge
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_le_s : δ ≤ 1 / (4 * s) :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (by ring)
  have hδ_le_κK : δ ≤ 1 / (4 * κ_K) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)
  have hrs_prod : r * s = κ_K := by
    dsimp only [r, s]; rw [← Real.sqrt_mul (by positivity),
      show (κ_K / κ_G) * (κ_G * κ_K) = κ_K ^ 2 by field_simp [hκG_pos.ne'],
      Real.sqrt_sq hκK_pos.le]
  have hr_mul_κG : r * κ_G = s := by
    dsimp only [r, s]; rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (κ_K / κ_G) * κ_G),
      mul_pow, Real.sq_sqrt (by positivity)]; congr 1; field_simp [hκG_pos.ne']
  have h2δ_le : 2 * δ ≤ η * μ_G := by
    have h4τκ : 4 * τ * κ_G ≤ 2 * s := by nlinarith [min_le_right 1 (1 / 2 * r), hκG_pos, hr_mul_κG]
    rw [show η * μ_G = 1 / (4 * τ * κ_G) by
      dsimp only [η, κ_G]; field_simp [hτ_pos.ne', hLG_pos.ne', hμG.ne']]
    exact ((mul_le_mul_of_nonneg_left hδ_le_s (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by ring)).trans (one_div_le_one_div_of_le (by positivity) h4τκ)
  have hcδ_le : c * δ ≤ 1 := by
    rcases le_total 1 (1 / 2 * r) with hcase | hcase
    · have hτ1 : τ = 1 := min_eq_left hcase; simp [c, hτ1]
    · have hprod : (2 / τ) * (1 / (4 * s)) = 1 / κ_K := by
        dsimp only [τ]; rw [min_eq_right hcase]; field_simp [hr_pos.ne', hs_pos.ne', hκK_pos.ne']
        nlinarith [hrs_prod]
      exact (mul_le_mul (div_le_div_of_nonneg_right (by linarith) hτ_pos.le) hδ_le_s hδ_pos.le
        (by positivity)).trans (hprod.le.trans (div_le_one_of_le₀ hκK_ge hκK_pos.le))
  have hbudget_le : δ * (κ_K * (2 + 2 * η * μ_G + η * L_G)) ≤ 1 := by
    set M := max s κ_K
    have hM_ge_s : s ≤ M := le_max_left _ _; have hM_ge_κK : κ_K ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le hκK_pos hM_ge_κK
    have hδM : δ ≤ 1 / (4 * M) := by
      rcases le_total s κ_K with hm | hm <;>
        [rwa [show M = κ_K from max_eq_right hm]; rwa [show M = s from max_eq_left hm]]
    suffices hsum : κ_K * (2 + 2 * η * μ_G + η * L_G) ≤ 4 * M by
      exact (mul_le_mul hδM hsum (by positivity) (by positivity)).trans_eq
        (one_div_mul_cancel (by positivity))
    rcases le_total 1 (1 / 2 * r) with hcase | hcase
    · have hηL : η * L_G = 1 / 4 := by
        dsimp only [η, τ]; rw [min_eq_left hcase]; field_simp [hLG_pos.ne']
      nlinarith [(mul_le_mul_of_nonneg_left hLG (by dsimp only [η]; positivity)).trans_eq hηL]
    · have hτ_eq : τ = 1 / 2 * r := min_eq_right hcase
      have heq2 : κ_K * (2 * η * μ_G) = r := by
        dsimp only [η]; rw [hτ_eq, show L_G = κ_G * μ_G by dsimp only [κ_G]; field_simp [hμG.ne']]
        field_simp [hr_pos.ne', hκG_pos.ne', hμG.ne']; nlinarith [hr_mul_κG, hrs_prod]
      have hr_le : r ≤ κ_K := (Real.sqrt_le_sqrt ((div_le_div_of_nonneg_left hκK_pos.le
        zero_lt_one hκG_ge).trans (by nlinarith))).trans_eq (Real.sqrt_sq hκK_pos.le)
      have heq3 : κ_K * (η * L_G) = (1 / 2) * s := by
        dsimp only [η]; rw [hτ_eq]; field_simp [hr_pos.ne', hLG_pos.ne']; nlinarith [hrs_prod]
      nlinarith
  exact ⟨hδ_pos, h2δ_le, hcδ_le, hbudget_le⟩

section Convergence
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma moorePenrose_apapcIter_z_eq (G : U → ℝ) {K : U →L[ℝ] Y} {b' : Y}
    (hb' : b' ∈ LinearMap.range K.toLinearMap) (η θ α τ : ℝ) (u₀ : U) (k : ℕ) :
    (K.adjoint.moorePenrose (Submodule.isClosed_of_finiteDimensional _))
      (apapcIter G K b' η θ α τ u₀ k).z = apapcDualSeq G K b' η θ α τ u₀ k := by
  obtain ⟨hy_mem, hz_eq⟩ := apapcDualSeq_mem_and_z_eq G hb' η θ α τ u₀ k
  have hcomp := DFunLike.congr_fun
    (K.adjoint.moorePenrose_comp_eq_starProjection_ker_orthogonal
      (Submodule.isClosed_of_finiteDimensional _)) (apapcDualSeq G K b' η θ α τ u₀ k)
  rw [ContinuousLinearMap.comp_apply] at hcomp; rw [hz_eq, hcomp]
  exact Submodule.starProjection_eq_self_iff.mpr (by
    rwa [show K.adjoint.ker = LinearMap.ker K.adjoint.toLinearMap from rfl,
      ← range_eq_ker_adjoint_orthogonal])

private lemma apapcPrecond_le_of_mem_range {K : U →L[ℝ] Y} {η θ α μ_K L_K : ℝ}
    (hμK : 0 < μ_K) (hK_min : μ_K ≤ K.smallestNonzeroSingularValue ^ 2)
    (hη : 0 < η) (hα : 0 < α) (hLK : 0 < L_K) (hK_max : ‖K‖ ^ 2 ≤ L_K)
    (hθ : θ = 1 / (η * L_K)) {v : Y} (hv : v ∈ LinearMap.range K.toLinearMap) :
    ⟪v, apapcPrecond K η θ α v⟫_ℝ ≤ η * (L_K / μ_K) * ‖K.adjoint v‖ ^ 2 := by
  have hupp := (apapcPrecond_bounds hη hα hLK hK_max hθ v).2
  have hsv := K.adjoint.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
    (by rwa [← range_eq_ker_adjoint_orthogonal] : v ∈ (LinearMap.ker K.adjoint.toLinearMap)ᗮ)
  rw [K.smallestNonzeroSingularValue_adjoint] at hsv
  have hsv_nn := K.smallestNonzeroSingularValue_nonneg
  have hcoer : μ_K * ‖v‖ ^ 2 ≤ ‖K.adjoint v‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hK_min (sq_nonneg _)).trans
      (by simpa only [mul_pow] using (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hsv)
  have hnorm_le : ‖v‖ ^ 2 ≤ (1 / μ_K) * ‖K.adjoint v‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hμK]; linarith
  rw [show 1 / θ = η * L_K by rw [hθ]; field_simp [hη.ne', hLK.ne']] at hupp
  exact hupp.trans ((mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq (by ring))

/-- **Accelerated linear convergence of APAPC**: under $\mu_K > 0$ with
$\mu_K \le \sigma_{\min^+}(K)^2$, $\|K\|^2 \le L_K$, $b' \in \mathrm{range}(K)$, and
$\mu_G$-strong convexity and $L_G$-smoothness of $G$ ($0 < \mu_G \le L_G$), the APAPC iterates
contract linearly with rate $\frac{1}{4}\min\{(\kappa_G \kappa_K)^{-1/2}, \kappa_K^{-1}\}$. -/
theorem apapcIter_convergence
    {G : U → ℝ} {K : U →L[ℝ] Y} {b' : Y} {μ_K L_K μ_G L_G : ℝ}
    (hμK : 0 < μ_K) (hK_min : μ_K ≤ K.smallestNonzeroSingularValue ^ 2)
    (hK_max : ‖K‖ ^ 2 ≤ L_K) (hb' : b' ∈ LinearMap.range K.toLinearMap)
    (hμG : 0 < μ_G) (hLG : μ_G ≤ L_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    (hSmooth : ∀ u₁ u₂ : U, bregmanDivergence G u₂ u₁ ≤ L_G / 2 * ‖u₂ - u₁‖ ^ 2)
    (u₀ : U) (k : ℕ) :
    let κ_K := L_K / μ_K; let κ_G := L_G / μ_G
    let τ := min 1 (1 / 2 * Real.sqrt (κ_K / κ_G)); let η := 1 / (4 * τ * L_G)
    let θ := 1 / (η * L_K); let α := μ_G
    let uStar := apapcPrimalSol G K b'; let zStar := apapcDualSol G K b'
    let s_k := apapcIter G K b' η θ α τ u₀ k
    1 / η * ‖s_k.u - uStar‖ ^ 2 +
      η * α / (θ * (1 + η * α)) *
        ‖(K.adjoint.moorePenrose (Submodule.isClosed_of_finiteDimensional _)) s_k.z - zStar‖ ^ 2 +
      2 * (1 - τ) / τ * bregmanDivergence G s_k.uF uStar ≤
      (1 + 1 / 4 * min (1 / Real.sqrt (κ_G * κ_K)) (1 / κ_K)) ^ (-(k : ℤ)) *
        (1 / η * ‖u₀ - uStar‖ ^ 2 + 1 / θ * ‖(0 : Y) - zStar‖ ^ 2 +
          2 * (1 - τ) / τ * bregmanDivergence G u₀ uStar) := by
  intro κ_K κ_G τ η θ α uStar zStar s_k
  have hLK_ge : μ_K ≤ L_K := hK_min.trans
    (((sq_le_sq₀ K.smallestNonzeroSingularValue_nonneg (norm_nonneg K)).mpr
      K.smallestNonzeroSingularValue_le_opNorm).trans hK_max)
  have hLK_pos : 0 < L_K := lt_of_lt_of_le hμK hLK_ge
  have hLG_pos : 0 < L_G := lt_of_lt_of_le hμG hLG
  have hτ_pos : 0 < τ := lt_min zero_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr
    (div_pos (div_pos hLK_pos hμK) (div_pos hLG_pos hμG))))
  have hτ_le : τ ≤ 1 := min_le_left _ _; have hθ_def : θ = 1 / (η * L_K) := rfl
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hα_pos : 0 < α := hμG; have h1ηα_pos : 0 < 1 + η * α := by positivity
  obtain ⟨huStar_eq, _⟩ := apapcPrimalSol_spec hμG hDiff hStrong hb'
  obtain ⟨hzStar_mem, hzStar_kkt⟩ := apapcDualSol_spec hμG hDiff hStrong hb'
  set P := apapcPrecond K η θ α; set y := apapcDualSeq G K b' η θ α τ u₀
  set c := 2 * (1 - τ) / τ; set δ := 1 / 4 * min (1 / Real.sqrt (κ_G * κ_K)) (1 / κ_K)
  have hparams : 0 < δ ∧ 2 * δ ≤ η * α ∧ c * δ ≤ 1 ∧
      δ * (κ_K * (2 + 2 * η * α + η * L_G)) ≤ 1 := apapc_rate_param_bounds hμK hLK_ge hμG hLG
  rcases hparams with ⟨hδ_pos, h2δ_le, hcδ_le, hbudget_le⟩
  let Ψ : ℕ → ℝ := fun m ↦ (1 / η) * ‖(apapcIter G K b' η θ α τ u₀ m).u - uStar‖ ^ 2 +
    ⟪y m - zStar, P (y m - zStar)⟫_ℝ +
    c * bregmanDivergence G (apapcIter G K b' η θ α τ u₀ m).uF uStar
  have hstep : ∀ m : ℕ, (1 + δ) * Ψ (m + 1) ≤ Ψ m := fun m ↦ by
    set sm := apapcIter G K b' η θ α τ u₀ m; set sm1 := apapcIter G K b' η θ α τ u₀ (m + 1)
    set uG := τ • sm.u + (1 - τ) • sm.uF; set gH : U → U := fun x ↦ gradient G x - α • x
    have hopt : (1 / η + α) • (sm1.u - uStar) - (1 / η) • (sm.u - uStar) +
        (gH uG - gH uStar) + K.adjoint (y (m + 1) - zStar) = 0 :=
      apapc_primal_optimality_step G hb' hzStar_kkt η θ α τ hη_pos h1ηα_pos u₀ m rfl
    have hinner0 : 2 * ⟪(1 / η + α) • (sm1.u - uStar) - (1 / η) • (sm.u - uStar) +
        (gH uG - gH uStar) + K.adjoint (y (m + 1) - zStar), sm1.u - uStar⟫_ℝ = 0 := by
      rw [hopt, inner_zero_left, mul_zero]
    have hprim_id : 2 * ⟪(1 / η + α) • (sm1.u - uStar) - (1 / η) • (sm.u - uStar),
        sm1.u - uStar⟫_ℝ = (1 / η + 2 * α) * ‖sm1.u - uStar‖ ^ 2 -
        (1 / η) * ‖sm.u - uStar‖ ^ 2 + (1 / η) * ‖sm1.u - sm.u‖ ^ 2 := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        real_inner_comm (sm1.u - uStar) (sm.u - uStar),
        show sm1.u - sm.u = (sm1.u - uStar) - (sm.u - uStar) by abel]
      linear_combination -(1 / η) * norm_sub_sq_real (sm1.u - uStar) (sm.u - uStar)
    have hdual_id : 2 * ⟪K.adjoint (y (m + 1) - zStar), sm1.u - uStar⟫_ℝ =
        ⟪y (m + 1) - zStar, P (y (m + 1) - zStar)⟫_ℝ - ⟪y m - zStar, P (y m - zStar)⟫_ℝ +
          ⟪y (m + 1) - y m, P (y (m + 1) - y m)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left,
        apapc_apply_sub_eq_precond G hb' huStar_eq hθ_pos u₀ m]
      have hdiff_y : y (m + 1) - y m = (y (m + 1) - zStar) - (y m - zStar) := by abel
      rw [hdiff_y]; simpa only [← hdiff_y] using
        apapcPrecond_three_point K η θ α (y (m + 1) - zStar) (y m - zStar)
    have hP_diff_nn : 0 ≤ ⟪y (m + 1) - y m, P (y (m + 1) - y m)⟫_ℝ := le_trans (by positivity)
      (apapcPrecond_bounds hη_pos hα_pos hLK_pos hK_max hθ_def (y (m + 1) - y m)).1
    have hnest : (1 + c) * bregmanDivergence G sm1.uF uStar -
        c * bregmanDivergence G sm.uF uStar + (1 / L_G) * ‖gH uG - gH uStar‖ ^ 2 -
        α * ‖sm1.u - uStar‖ ^ 2 - (2 * τ * L_G) * ‖sm1.u - sm.u‖ ^ 2 ≤
        2 * ⟪gH uG - gH uStar, sm1.u - uStar⟫_ℝ :=
      apapc_nesterov_bregman_step hμG hLG_pos hτ_pos hτ_le hDiff hStrong hSmooth rfl
        (by simp only [sm1, apapcIter_succ, apapcStep_uF, sm, uG])
    have h2τL : (2 * τ * L_G) * ‖sm1.u - sm.u‖ ^ 2 = (1 / (2 * η)) * ‖sm1.u - sm.u‖ ^ 2 := by
      congr 1; dsimp only [η]; field_simp [hτ_pos.ne', hLG_pos.ne']; norm_num
    rw [inner_add_left, inner_add_left, left_distrib, left_distrib, hprim_id, hdual_id] at hinner0
    have h1η_split : (1 / η) * ‖sm1.u - sm.u‖ ^ 2 =
        (1 / (2 * η)) * ‖sm1.u - sm.u‖ ^ 2 + (1 / (2 * η)) * ‖sm1.u - sm.u‖ ^ 2 := by ring
    have hmaster : (1 / η + α) * ‖sm1.u - uStar‖ ^ 2 +
        ⟪y (m + 1) - zStar, P (y (m + 1) - zStar)⟫_ℝ +
        (1 + c) * bregmanDivergence G sm1.uF uStar +
        ((1 / (2 * η)) * ‖sm1.u - sm.u‖ ^ 2 + (1 / L_G) * ‖gH uG - gH uStar‖ ^ 2) ≤
        (1 / η) * ‖sm.u - uStar‖ ^ 2 + ⟪y m - zStar, P (y m - zStar)⟫_ℝ +
          c * bregmanDivergence G sm.uF uStar := by linarith
    have hP_le_adj := apapcPrecond_le_of_mem_range hμK hK_min hη_pos hα_pos hLK_pos hK_max hθ_def
      (Submodule.sub_mem _ (apapcDualSeq_mem_and_z_eq G hb' η θ α τ u₀ (m + 1)).1 hzStar_mem)
    set B := (1 / (2 * η)) * ‖sm1.u - sm.u‖ ^ 2 + (α / 2) * ‖sm1.u - uStar‖ ^ 2 +
      (1 / L_G) * ‖gH uG - gH uStar‖ ^ 2
    have hadj_sq : ‖K.adjoint (y (m + 1) - zStar)‖ ^ 2 ≤ (2 / η + 2 * α + L_G) * B := by
      rw [show K.adjoint (y (m + 1) - zStar) =
        -((1 / η) • (sm1.u - sm.u)) + -(α • (sm1.u - uStar)) + -(gH uG - gH uStar) by
        rw [eq_neg_of_add_eq_zero_right hopt]; module]
      have hcs := weighted_norm_add_three_sq_le
        (a₁ := -((1 / η) • (sm1.u - sm.u))) (a₂ := -(α • (sm1.u - uStar)))
        (a₃ := -(gH uG - gH uStar)) (w₁ := η / 2) (w₂ := 1 / (2 * α)) (w₃ := 1 / L_G)
        (by positivity) (by positivity) (by positivity)
      rwa [show 1 / (η / 2) + 1 / (1 / (2 * α)) + 1 / (1 / L_G) = 2 / η + 2 * α + L_G by
        field_simp [hη_pos.ne', hα_pos.ne', hLG_pos.ne'],
        show (η / 2) * ‖-((1 / η) • (sm1.u - sm.u))‖ ^ 2 = (1 / (2 * η)) * ‖sm1.u - sm.u‖ ^ 2 by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
          field_simp [hη_pos.ne'],
        show (1 / (2 * α)) * ‖-(α • (sm1.u - uStar))‖ ^ 2 = (α / 2) * ‖sm1.u - uStar‖ ^ 2 by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]; field_simp [hα_pos.ne'],
        norm_neg] at hcs
    have hδP_le : δ * ⟪y (m + 1) - zStar, P (y (m + 1) - zStar)⟫_ℝ ≤ B := by
      have hcoef : (η * (L_K / μ_K)) * (2 / η + 2 * α + L_G) = κ_K * (2 + 2 * η * α + η * L_G) := by
        dsimp only [κ_K]; field_simp [hη_pos.ne']
      have h1 : ⟪y (m + 1) - zStar, P (y (m + 1) - zStar)⟫_ℝ ≤
          (κ_K * (2 + 2 * η * α + η * L_G)) * B :=
        hP_le_adj.trans ((mul_le_mul_of_nonneg_left hadj_sq (by positivity)).trans_eq
          (by rw [← mul_assoc, hcoef]))
      exact (mul_le_mul_of_nonneg_left h1 hδ_pos.le).trans ((mul_assoc _ _ _).symm.le.trans
        ((mul_le_mul_of_nonneg_right hbudget_le (by positivity : 0 ≤ B)).trans_eq (one_mul B)))
    have hprim_δ : (1 + δ) * ((1 / η) * ‖sm1.u - uStar‖ ^ 2) + (α / 2) * ‖sm1.u - uStar‖ ^ 2 ≤
        (1 / η + α) * ‖sm1.u - uStar‖ ^ 2 := by
      have hdiv : δ / η ≤ α / 2 := (div_le_iff₀ hη_pos).mpr (by linarith)
      have hcoef : (1 + δ) * (1 / η) + α / 2 ≤ 1 / η + α := by
        linarith [show (1 + δ) * (1 / η) = 1 / η + δ / η by ring]
      linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖sm1.u - uStar‖)]
    have hbreg_δ : (1 + δ) * (c * bregmanDivergence G sm1.uF uStar) ≤
        (1 + c) * bregmanDivergence G sm1.uF uStar := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith : (1 + δ) * c ≤ 1 + c)
        (le_trans (by positivity) (hStrong uStar sm1.uF))
    change (1 + δ) * ((1 / η) * ‖sm1.u - uStar‖ ^ 2 +
      ⟪y (m + 1) - zStar, P (y (m + 1) - zStar)⟫_ℝ + c * bregmanDivergence G sm1.uF uStar) ≤
      (1 / η) * ‖sm.u - uStar‖ ^ 2 + ⟪y m - zStar, P (y m - zStar)⟫_ℝ +
        c * bregmanDivergence G sm.uF uStar
    dsimp only [B] at hδP_le
    rw [mul_add, mul_add, one_add_mul δ ⟪y (m + 1) - zStar, P (y (m + 1) - zStar)⟫_ℝ]; linarith
  have hpow : (1 + δ) ^ k * Ψ k ≤ Ψ 0 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc]; exact (mul_le_mul_of_nonneg_left (hstep m) (by positivity)).trans ih
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hΨk_le : Ψ k ≤ (1 + δ) ^ (-(k : ℤ)) * Ψ 0 := by
    rw [zpow_neg, zpow_natCast]; exact (le_inv_mul_iff₀ (pow_pos h1δ_pos k)).mpr hpow
  have hlhs_le_Ψk : 1 / η * ‖s_k.u - uStar‖ ^ 2 +
      η * α / (θ * (1 + η * α)) *
        ‖(K.adjoint.moorePenrose (Submodule.isClosed_of_finiteDimensional _)) s_k.z - zStar‖ ^ 2 +
      c * bregmanDivergence G s_k.uF uStar ≤ Ψ k := by
    dsimp only [Ψ]; rw [moorePenrose_apapcIter_z_eq G hb' η θ α τ u₀ k]
    linarith [(apapcPrecond_bounds hη_pos hμG hLK_pos hK_max hθ_def (y k - zStar)).1]
  have hΨ0_le_rhs : Ψ 0 ≤ 1 / η * ‖u₀ - uStar‖ ^ 2 + 1 / θ * ‖(0 : Y) - zStar‖ ^ 2 +
      c * bregmanDivergence G u₀ uStar := by
    dsimp only [Ψ, y, apapcDualSeq]; simp only [apapcIter_zero]
    linarith [(apapcPrecond_bounds hη_pos hμG hLK_pos hK_max hθ_def ((0 : Y) - zStar)).2]
  exact hlhs_le_Ψk.trans (hΨk_le.trans
    (mul_le_mul_of_nonneg_left hΨ0_le_rhs (zpow_nonneg h1δ_pos.le _)))
end Convergence

section EndomorphismAndWitness
/-- **Endomorphism specialization of APAPC convergence (`Y = U`)**: when `K : U →L[ℝ] U`, `(0 : U)`
equals `z⁰ = (apapcIter G K b' η θ α τ u₀ 0).z`, matching `1 / θ * ‖z⁰ - z⋆‖ ^ 2` verbatim. -/
theorem apapcIter_convergence_endomorphism
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {G : U → ℝ} {K : U →L[ℝ] U} {b' : U} {μ_K L_K μ_G L_G : ℝ}
    (hμK : 0 < μ_K) (hK_min : μ_K ≤ K.smallestNonzeroSingularValue ^ 2)
    (hK_max : ‖K‖ ^ 2 ≤ L_K) (hb' : b' ∈ LinearMap.range K.toLinearMap)
    (hμG : 0 < μ_G) (hLG : μ_G ≤ L_G) (hDiff : Differentiable ℝ G)
    (hStrong : ∀ u₁ u₂ : U, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁)
    (hSmooth : ∀ u₁ u₂ : U, bregmanDivergence G u₂ u₁ ≤ L_G / 2 * ‖u₂ - u₁‖ ^ 2)
    (u₀ : U) (k : ℕ) :
    let κ_K := L_K / μ_K; let κ_G := L_G / μ_G
    let τ := min 1 (1 / 2 * Real.sqrt (κ_K / κ_G)); let η := 1 / (4 * τ * L_G)
    let θ := 1 / (η * L_K); let α := μ_G
    let uStar := apapcPrimalSol G K b'; let zStar := apapcDualSol G K b'
    let s_k := apapcIter G K b' η θ α τ u₀ k
    1 / η * ‖s_k.u - uStar‖ ^ 2 +
      η * α / (θ * (1 + η * α)) *
        ‖(K.adjoint.moorePenrose (Submodule.isClosed_of_finiteDimensional _)) s_k.z - zStar‖ ^ 2 +
      2 * (1 - τ) / τ * bregmanDivergence G s_k.uF uStar ≤
      (1 + 1 / 4 * min (1 / Real.sqrt (κ_G * κ_K)) (1 / κ_K)) ^ (-(k : ℤ)) *
        (1 / η * ‖u₀ - uStar‖ ^ 2 +
          1 / θ * ‖(apapcIter G K b' η θ α τ u₀ 0).z - zStar‖ ^ 2 +
          2 * (1 - τ) / τ * bregmanDivergence G u₀ uStar) :=
  apapcIter_convergence hμK hK_min hK_max hb' hμG hLG hDiff hStrong hSmooth u₀ k

/-- Concrete rank-deficient witness on `EuclideanSpace ℝ (Fin 2)` demonstrating joint consistency
of all hypotheses of `apapcIter_convergence` with `K ≠ 0`, `K.ker ≠ ⊥`, `b' ≠ 0`,
and `0 < μ_G < L_G`. -/
theorem exists_apapc_witness_finTwo :
    ∃ (G : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : Differentiable ℝ G)
      (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b' : EuclideanSpace ℝ (Fin 2))
      (μ_K : ℝ) (_ : 0 < μ_K) (L_K : ℝ) (_ : ‖K‖ ^ 2 ≤ L_K)
      (μ_G : ℝ) (_ : 0 < μ_G) (L_G : ℝ) (_ : μ_G < L_G),
      K ≠ 0 ∧ LinearMap.ker K.toLinearMap ≠ ⊥ ∧ b' ≠ 0 ∧
      μ_K ≤ K.smallestNonzeroSingularValue ^ 2 ∧ b' ∈ LinearMap.range K.toLinearMap ∧
      (∀ u₁ u₂, μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence G u₂ u₁) ∧
      (∀ u₁ u₂, bregmanDivergence G u₂ u₁ ≤ L_G / 2 * ‖u₂ - u₁‖ ^ 2) := by
  obtain ⟨K, y, xStar, x, hK_ne, hsv, hsol, _, _, hdiff_sq, hres_sq, _⟩ :=
    ContinuousLinearMap.exists_smallestNonzeroSingularValue_leastSquares_finTwo_witness
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ‖u‖ ^ 2; let b' := K (x - xStar)
  have hG_eq : G = fun u ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by ext u; dsimp [G]; ring
  have hDiff : Differentiable ℝ G := hG_eq ▸ fun u ↦
    ((hasFDerivAt_half_norm_sq u).const_smul (2 : ℝ)).differentiableAt
  have hbreg_G : ∀ u₁ u₂, bregmanDivergence G u₂ u₁ = ‖u₂ - u₁‖ ^ 2 := fun u₁ u₂ ↦ by
    rw [hG_eq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; ring
  have hker_ne : LinearMap.ker K.toLinearMap ≠ ⊥ := fun hker_bot ↦ by
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker_bot) y
    have hle := ContinuousLinearMap.isLeastSquaresSol_iff_sq.mp hsol w
    change ‖K xStar - y‖ ^ 2 ≤ ‖K.toLinearMap w - y‖ ^ 2 at hle
    rw [hw, sub_self, norm_zero, zero_pow two_ne_zero] at hle; linarith
  have hb'_ne : b' ≠ 0 := fun hb0 ↦ by
    linarith [hdiff_sq, show ‖b'‖ ^ 2 = 0 by rw [hb0, norm_zero, zero_pow two_ne_zero]]
  refine ⟨G, hDiff, K, b', 4, by norm_num, max 4 (‖K‖ ^ 2), le_max_right _ _, 1, by norm_num,
    3, by norm_num, hK_ne, hker_ne, hb'_ne, by rw [hsv]; norm_num, ⟨x - xStar, rfl⟩,
    fun u₁ u₂ ↦ by rw [hbreg_G]; nlinarith [sq_nonneg ‖u₂ - u₁‖],
    fun u₁ u₂ ↦ by rw [hbreg_G]; nlinarith [sq_nonneg ‖u₂ - u₁‖]⟩
end EndomorphismAndWitness

end Papers.arxiv_2407_02020
