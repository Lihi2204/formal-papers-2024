module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2412_13990.CanonicalForm
public import Papers.arxiv_2412_13990.OrthogonalComponents
public import Papers.arxiv_2412_13990.OrthogonalDistanceBounds
public import Papers.arxiv_2412_13990.OrthogonalGeometry
public import Papers.arxiv_2412_13990.OrthogonalLogarithm
public import Papers.arxiv_2412_13990.ProcrustesLandscape

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Geodesic Smoothness and Projected Riemannian Hessian on $\mathbb{O}(n)$

This module formalizes Section 4 smoothness definitions, parallel-transport analysis, and the
projected Riemannian Hessian of Alimisis and Vandereycken (`arXiv:2412.13990`):
Definition 6 under both the literal paper transport
`IsOrthLSmooth` and its Levi-Civita repair `IsOrthLSmoothLC`, an explicit `Fin 3` counterexample
showing literal `orthParallelTransport` violates Proposition 7, the repaired smoothness theorem
`procrustes_geodesic_lSmooth`, an explicit `Fin 3` counterexample
showing literal `\label{eq:riem_hess}` fails tangency, and the repaired projected Riemannian
Hessian `procrustesProjectedHess` with its linearity and symmetry API.

## Main declarations

* `Papers.arxiv_2412_13990.IsOrthLSmooth`: literal Definition 6
  using `orthParallelTransport`.
* `Papers.arxiv_2412_13990.IsOrthLSmoothLC`: Definition 6 using bi-invariant Levi-Civita
  parallel transport `orthLeviCivitaPT` along minimal geodesics.
* `Papers.arxiv_2412_13990.smoothness_paper_pt_counterexample`: explicit `Fin 3` disproof of
  `IsOrthLSmooth (procrustesGrad C) (sigmaMax C)` under literal `orthParallelTransport`.
* `procrustes_geodesic_lSmooth`: repaired Proposition 7 proving `IsOrthLSmoothLC (procrustesGrad
  C) (sigmaMax C)`.
* `Papers.arxiv_2412_13990.riem_hess_not_tangent_fin_three`: explicit `Fin 3` counterexample
  showing unprojected `procrustesHess` fails tangency.
* `Papers.arxiv_2412_13990.procrustesProjectedHess`: orthogonal projection of `procrustesHess`
  onto $T_X \mathbb{O}(n)$, together with linearity and symmetry lemmas.

## Source correspondence

* `main.tex` Section 3 (line 197) and Section 4.

## Formalization Notes

* Line 197 defines $\Gamma_X^Y(X\Omega) = Y(X^T Y \Omega Y^T X)$ (`orthParallelTransport`), which
  is false for $n \ge 3$ and invalidates Definition 6 / Proposition 7 literally; see
  `smoothness_paper_pt_counterexample` and repaired `procrustes_geodesic_lSmooth`.
* Line 322 omits the tangent projection $P_X$; see
  `riem_hess_not_tangent_fin_three` and repaired `procrustesProjectedHess`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

section SmoothnessAndProjectedHess

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Literal Definition 6: a function
$f : \mathbb{O}(n) \to \mathbb{R}$ with Riemannian gradient $\mathrm{grad}\,f$ satisfies the
literal paper $L$-smoothness condition if
$\|\mathrm{grad}\,f(X) - \Gamma_Y^X \mathrm{grad}\,f(Y)\|_F \leq L\,\mathrm{dist}(X,Y)$
for all $X, Y$ in the same connected component of $\mathbb{O}(n)$ under `orthParallelTransport`. -/
@[expose] def IsOrthLSmooth (gradf : Matrix.orthogonalGroup n ℝ → Matrix n n ℝ) (L : ℝ) : Prop :=
  ∀ X Y : Matrix.orthogonalGroup n ℝ,
    (∃ γ : ℝ → Matrix n n ℝ,
      IsOrthSmoothCurve γ ∧ γ 0 = (X : Matrix n n ℝ) ∧ γ 1 = (Y : Matrix n n ℝ)) →
    ‖gradf X - orthParallelTransport Y X (gradf Y)‖ ≤ L * orthDist X Y

/-- Unfolding lemma for `IsOrthLSmooth`. -/
theorem isOrthLSmooth_def (gradf : Matrix.orthogonalGroup n ℝ → Matrix n n ℝ) (L : ℝ) :
    IsOrthLSmooth gradf L =
      (∀ X Y : Matrix.orthogonalGroup n ℝ,
        (∃ γ : ℝ → Matrix n n ℝ,
          IsOrthSmoothCurve γ ∧ γ 0 = (X : Matrix n n ℝ) ∧ γ 1 = (Y : Matrix n n ℝ)) →
        ‖gradf X - orthParallelTransport Y X (gradf Y)‖ ≤ L * orthDist X Y) :=
  rfl

/-- Repaired Definition 6: geodesic $L$-smoothness along
minimal geodesics with bi-invariant Levi-Civita parallel transport `orthLeviCivitaPT`.
For every minimal geodesic $s \mapsto Y \exp_m(s A)$ from $Y$ to $X$ (`Aᵀ = -A`,
`orthExp Y (Y * A) = X`, `‖A‖_F = orthDist Y X`),
$\|\mathrm{grad}\,f(X) - \Gamma_{Y \to X}^{\mathrm{LC}}(\mathrm{grad}\,f(Y))\|_F \leq
L\,\mathrm{dist}(X,Y)$. -/
@[expose] def IsOrthLSmoothLC (gradf : Matrix.orthogonalGroup n ℝ → Matrix n n ℝ) (L : ℝ) : Prop :=
  ∀ X Y : Matrix.orthogonalGroup n ℝ, ∀ A : Matrix n n ℝ,
    Aᵀ = -A → orthExp Y ((Y : Matrix n n ℝ) * A) = X → ‖A‖ = orthDist Y X →
    ‖gradf X - orthLeviCivitaPT Y X A (gradf Y)‖ ≤ L * orthDist X Y

/-- Unfolding lemma for `IsOrthLSmoothLC`. -/
theorem isOrthLSmoothLC_def (gradf : Matrix.orthogonalGroup n ℝ → Matrix n n ℝ) (L : ℝ) :
    IsOrthLSmoothLC gradf L =
      (∀ X Y : Matrix.orthogonalGroup n ℝ, ∀ A : Matrix n n ℝ,
        Aᵀ = -A → orthExp Y ((Y : Matrix n n ℝ) * A) = X → ‖A‖ = orthDist Y X →
        ‖gradf X - orthLeviCivitaPT Y X A (gradf Y)‖ ≤ L * orthDist X Y) :=
  rfl

private lemma l2_opNorm_symmPart_le (M : Matrix n n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖(1 / 2 : ℝ) • (M + Mᵀ)‖) ≤ sigmaMax M := by
  open scoped Matrix.Norms.L2Operator in
  rw [sigmaMax_def]
  have hsmul : ‖(1 / 2 : ℝ) • (M + Mᵀ)‖ = (1 / 2 : ℝ) * ‖M + Mᵀ‖ := by
    rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, map_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hMT : ‖Mᵀ‖ = ‖M‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  have hadd : ‖M + Mᵀ‖ ≤ ‖M‖ + ‖Mᵀ‖ := by
    rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, map_add]
    exact ContinuousLinearMap.opNorm_add_le _ _
  rw [hsmul]
  calc
    (1 / 2 : ℝ) * ‖M + Mᵀ‖ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᵀ‖) := by gcongr
    _ = ‖M‖ := by rw [hMT]; ring

private lemma exp_half_sub_half_cancel (A : Matrix n n ℝ) (s : ℝ) :
    NormedSpace.exp ((-(1 / 2) * s) • A) * NormedSpace.exp ((1 / 2 * s) • A) = 1 ∧
      NormedSpace.exp ((1 / 2 * s) • A) * NormedSpace.exp ((-(1 / 2) * s) • A) = 1 := by
  have hcomm : Commute ((-(1 / 2) * s) • A) ((1 / 2 * s) • A) :=
    (Commute.refl A).smul_left _ |>.smul_right _
  refine ⟨?_, ?_⟩
  · rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    norm_num
  · rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, ← add_smul]
    norm_num

private lemma hasDerivAt_mul_mat {α : Type*} [Fintype α]
    {f g : ℝ → Matrix α α ℝ} {f' g' : Matrix α α ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g s + f s * g') s := by
  classical
  exact hf.mul hg

private lemma hasDerivAt_exp_smul_scaled (A : Matrix n n ℝ) (c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((c * t) • A))
      (NormedSpace.exp ((c * s) • A) * (c • A)) s := by
  have hc : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  have hcomp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((c * t) • A))
      (c • (NormedSpace.exp ((c * s) • A) * A)) s :=
    (hasDerivAt_exp_smul_const A (c * s)).scomp s hc
  refine hcomp.congr_deriv ?_
  rw [Matrix.mul_smul]

private lemma hasDerivAt_exp_smul_scaled_left (A : Matrix n n ℝ) (c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((c * t) • A))
      ((c • A) * NormedSpace.exp ((c * s) • A)) s := by
  have hc : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  have hcomp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((c * t) • A))
      (c • (A * NormedSpace.exp ((c * s) • A))) s :=
    (hasDerivAt_exp_smul_const' A (c * s)).scomp s hc
  refine hcomp.congr_deriv ?_
  rw [Matrix.smul_mul]

/-- Repaired Proposition 7: for every $C \in \mathbb{R}^{n \times n}$,
`procrustesGrad C` is geodesically $\sigma_{\max}(C)$-smooth (`IsOrthLSmoothLC`) along minimal
geodesics with respect to the bi-invariant Levi-Civita parallel transport `orthLeviCivitaPT`. -/
theorem procrustes_geodesic_lSmooth (C : Matrix n n ℝ) :
    IsOrthLSmoothLC (procrustesGrad C) (sigmaMax C) := by
  intro X Y A hA hexp hnormA
  have hX_eq : (X : Matrix n n ℝ) = (Y : Matrix n n ℝ) * NormedSpace.exp A := by
    have h1 := congrArg Subtype.val hexp.symm
    rwa [coe_orthExp_mul_of_transpose_eq_neg Y hA] at h1
  let L₁ : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp ((1 / 2 * s) • A)
  let R₁ : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp ((-(1 / 2) * s) • A)
  let γ : ℝ → Matrix n n ℝ := fun s ↦ (Y : Matrix n n ℝ) * NormedSpace.exp (s • A)
  let M : ℝ → Matrix n n ℝ := fun s ↦ -skewPart ((γ s)ᵀ * Cᵀ)
  let V : ℝ → Matrix n n ℝ := fun s ↦ L₁ s * M s * R₁ s
  have hL_deriv : ∀ s : ℝ, HasDerivAt L₁ (L₁ s * ((1 / 2 : ℝ) • A)) s :=
    fun s ↦ hasDerivAt_exp_smul_scaled A (1 / 2) s
  have hR_deriv : ∀ s : ℝ, HasDerivAt R₁ ((-(1 / 2 : ℝ) • A) * R₁ s) s :=
    fun s ↦ hasDerivAt_exp_smul_scaled_left A (-(1 / 2)) s
  have hγ_orth : ∀ s : ℝ, γ s ∈ Matrix.orthogonalGroup n ℝ := fun s ↦ by
    refine Submonoid.mul_mem _ Y.2 (exp_mem_orthogonalGroup_of_transpose_eq_neg ?_)
    rw [Matrix.transpose_smul, hA, smul_neg]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (γ s * A) s := fun s ↦ by
    have hmul := hasDerivAt_mul_mat (hasDerivAt_const s (Y : Matrix n n ℝ))
      (hasDerivAt_exp_smul_const A s)
    refine hmul.congr_deriv ?_
    dsimp only [γ]
    rw [Matrix.zero_mul, zero_add, Matrix.mul_assoc]
    rfl
  have hM_deriv : ∀ s : ℝ,
      HasDerivAt M ((1 / 2 : ℝ) • (A * (γ s)ᵀ * Cᵀ + C * γ s * A)) s := by
    intro s
    let trCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      ({ toFun := Matrix.transpose
         map_add' := Matrix.transpose_add
         map_smul' := fun c A ↦ Matrix.transpose_smul c A } :
        Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ).toContinuousLinearMap
    have hγT_deriv : HasDerivAt (fun t ↦ (γ t)ᵀ) ((γ s * A)ᵀ) s :=
      trCLM.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    have hZ_deriv : HasDerivAt (fun t ↦ (γ t)ᵀ * Cᵀ) ((γ s * A)ᵀ * Cᵀ) s := by
      have hmul := hasDerivAt_mul_mat hγT_deriv (hasDerivAt_const s Cᵀ)
      refine hmul.congr_deriv ?_
      simp
    have hZT_deriv : HasDerivAt (fun t ↦ ((γ t)ᵀ * Cᵀ)ᵀ) (((γ s * A)ᵀ * Cᵀ)ᵀ) s :=
      trCLM.hasFDerivAt.comp_hasDerivAt s hZ_deriv
    have hM_fun : M = fun t ↦ (-(1 / 2 : ℝ)) • ((γ t)ᵀ * Cᵀ - ((γ t)ᵀ * Cᵀ)ᵀ) := by
      funext t
      dsimp only [M]
      rw [skewPart_def, neg_smul]
    rw [hM_fun]
    have hM1 := (hZ_deriv.sub hZT_deriv).const_smul (-(1 / 2 : ℝ))
    refine hM1.congr_deriv ?_
    have htr1 : ((γ s * A)ᵀ * Cᵀ)ᵀ = C * (γ s * A) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
    rw [htr1, Matrix.transpose_mul, hA]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.neg_mul, smul_eq_mul, Matrix.mul_assoc]
    ring
  have hV_deriv : ∀ s : ℝ,
      HasDerivAt V (L₁ s * ((1 / 2 : ℝ) •
        (A * ((1 / 2 : ℝ) • (C * γ s + (C * γ s)ᵀ)) +
          ((1 / 2 : ℝ) • (C * γ s + (C * γ s)ᵀ)) * A)) * R₁ s) s := by
    intro s
    have hLM := hasDerivAt_mul_mat (hL_deriv s) (hM_deriv s)
    have hLMR := hasDerivAt_mul_mat hLM (hR_deriv s)
    refine hLMR.congr_deriv ?_
    have hM_eq : M s = (1 / 2 : ℝ) • (C * γ s - (γ s)ᵀ * Cᵀ) := by
      dsimp only [M]
      have htr : ((γ s)ᵀ * Cᵀ)ᵀ = C * γ s := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
      rw [skewPart_def, htr]
      ext i j
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [hM_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      smul_eq_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    ring
  have hV_norm_le : ∀ s : ℝ,
      ‖L₁ s * ((1 / 2 : ℝ) •
        (A * ((1 / 2 : ℝ) • (C * γ s + (C * γ s)ᵀ)) +
          ((1 / 2 : ℝ) • (C * γ s + (C * γ s)ᵀ)) * A)) * R₁ s‖ ≤
        sigmaMax C * ‖A‖ := by
    intro s
    have hL_orth : L₁ s ∈ Matrix.orthogonalGroup n ℝ := by
      refine exp_mem_orthogonalGroup_of_transpose_eq_neg ?_
      rw [Matrix.transpose_smul, hA, smul_neg]
    have hR_orth : R₁ s ∈ Matrix.orthogonalGroup n ℝ := by
      refine exp_mem_orthogonalGroup_of_transpose_eq_neg ?_
      rw [Matrix.transpose_smul, hA, smul_neg]
    let Qs : Matrix.orthogonalGroup n ℝ := ⟨γ s, hγ_orth s⟩
    let S := (1 / 2 : ℝ) • (C * γ s + (C * γ s)ᵀ)
    rw [frobenius_norm_mul_right_orth ⟨R₁ s, hR_orth⟩,
      frobenius_norm_mul_left_orth ⟨L₁ s, hL_orth⟩,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hS_op : (open scoped Matrix.Norms.L2Operator in ‖S‖) ≤ sigmaMax C := by
      calc
        (open scoped Matrix.Norms.L2Operator in ‖S‖)
          ≤ sigmaMax (C * γ s) := l2_opNorm_symmPart_le (C * γ s)
        _ = sigmaMax C := sigmaMax_mul_orth C Qs
    have h1 : ‖A * S‖ ≤ ‖A‖ * sigmaMax C := by
      calc
        ‖A * S‖ ≤ ‖A‖ * (open scoped Matrix.Norms.L2Operator in ‖S‖) :=
          frobenius_norm_mul_le_frobenius_mul_l2_opNorm A S
        _ ≤ ‖A‖ * sigmaMax C := mul_le_mul_of_nonneg_left hS_op (norm_nonneg A)
    have h2 : ‖S * A‖ ≤ sigmaMax C * ‖A‖ := by
      calc
        ‖S * A‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖S‖) * ‖A‖ :=
          frobenius_norm_mul_le_l2_opNorm_mul_frobenius S A
        _ ≤ sigmaMax C * ‖A‖ := mul_le_mul_of_nonneg_right hS_op (norm_nonneg A)
    have hadd := (norm_add_le (A * S) (S * A)).trans (add_le_add h1 h2)
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hV_deriv s).hasDerivWithinAt)
    (fun s _ ↦ hV_norm_le s)
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hV1 : V 1 = L₁ 1 * ((X : Matrix n n ℝ)ᵀ * procrustesGrad C X) * R₁ 1 := by
    have hγ1 : γ 1 = (X : Matrix n n ℝ) := by simp [γ, hX_eq]
    have hM1 : M 1 = (X : Matrix n n ℝ)ᵀ * procrustesGrad C X := by
      dsimp only [M]
      rw [hγ1, procrustesGrad_def, neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        orth_transpose_mul_self X, Matrix.one_mul]
    dsimp only [V]
    rw [hM1]
  have hV0 : V 0 = (Y : Matrix n n ℝ)ᵀ * procrustesGrad C Y := by
    dsimp only [V, L₁, R₁]
    simp only [mul_zero, zero_smul, NormedSpace.exp_zero, one_mul, Matrix.mul_one]
    dsimp only [M, γ]
    rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, procrustesGrad_def, neg_mul,
      Matrix.mul_neg, ← Matrix.mul_assoc, orth_transpose_mul_self Y, Matrix.one_mul]
  have hL1_orth : L₁ 1 ∈ Matrix.orthogonalGroup n ℝ := by
    refine exp_mem_orthogonalGroup_of_transpose_eq_neg ?_
    rw [Matrix.transpose_smul, hA, smul_neg]
  have hR1_orth : R₁ 1 ∈ Matrix.orthogonalGroup n ℝ := by
    refine exp_mem_orthogonalGroup_of_transpose_eq_neg ?_
    rw [Matrix.transpose_smul, hA, smul_neg]
  have hLR1 : L₁ 1 * R₁ 1 = 1 :=
    (exp_half_sub_half_cancel A 1).2
  have hRL1 : R₁ 1 * L₁ 1 = 1 :=
    (exp_half_sub_half_cancel A 1).1
  have hdiff_eq : procrustesGrad C X - orthLeviCivitaPT Y X A (procrustesGrad C Y) =
      (X : Matrix n n ℝ) * (R₁ 1 * (V 1 - V 0) * L₁ 1) := by
    rw [orthLeviCivitaPT_def, hV1, hV0]
    have hL1_eq : L₁ 1 = NormedSpace.exp ((1 / 2 : ℝ) • A) := by simp [L₁]
    have hR1_eq : R₁ 1 = NormedSpace.exp (-(1 / 2 : ℝ) • A) := by simp [R₁]
    rw [← hL1_eq, ← hR1_eq]
    calc
      procrustesGrad C X -
          (X : Matrix n n ℝ) * (R₁ 1 * ((Y : Matrix n n ℝ)ᵀ * procrustesGrad C Y) * L₁ 1)
        = (X : Matrix n n ℝ) * ((X : Matrix n n ℝ)ᵀ * procrustesGrad C X) -
            (X : Matrix n n ℝ) * (R₁ 1 * ((Y : Matrix n n ℝ)ᵀ * procrustesGrad C Y) * L₁ 1) := by
          conv_lhs =>
            rw [← Matrix.one_mul (procrustesGrad C X), ← orth_mul_transpose_self X,
              Matrix.mul_assoc]
      _ = (X : Matrix n n ℝ) * (R₁ 1 * (L₁ 1 * ((X : Matrix n n ℝ)ᵀ * procrustesGrad C X) *
            R₁ 1) * L₁ 1) -
            (X : Matrix n n ℝ) * (R₁ 1 * ((Y : Matrix n n ℝ)ᵀ * procrustesGrad C Y) * L₁ 1) := by
          congr 2
          calc
            (X : Matrix n n ℝ)ᵀ * procrustesGrad C X
              = (R₁ 1 * L₁ 1) * ((X : Matrix n n ℝ)ᵀ * procrustesGrad C X) * (R₁ 1 * L₁ 1) := by
                rw [hRL1, Matrix.one_mul, Matrix.mul_one]
            _ = R₁ 1 * (L₁ 1 * ((X : Matrix n n ℝ)ᵀ * procrustesGrad C X) * R₁ 1) * L₁ 1 := by
                simp only [Matrix.mul_assoc]
      _ = (X : Matrix n n ℝ) *
            (R₁ 1 * (L₁ 1 * ((X : Matrix n n ℝ)ᵀ * procrustesGrad C X) * R₁ 1 -
              (Y : Matrix n n ℝ)ᵀ * procrustesGrad C Y) * L₁ 1) := by
          rw [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hdiff_eq, frobenius_norm_mul_left_orth X,
    frobenius_norm_mul_right_orth ⟨L₁ 1, hL1_orth⟩,
    frobenius_norm_mul_left_orth ⟨R₁ 1, hR1_orth⟩]
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one, mul_one] at hmv
  exact hmv.trans (by rw [hnormA, orthDist_comm])

/-- Erratum 1 counterexample (`main.tex` line 197, Definition 6 / Proposition 7): on
$\mathbb{O}(3)$, for the cyclic permutation matrix
$C = \begin{pmatrix}0&1&0\\0&0&1\\1&0&0\end{pmatrix}$ ($\sigma_{\max}(C) = 1$), $X = I_3$, and
$Y = \mathrm{diag}(R(\pi/2), 1) \in \mathbb{SO}(3)$ (connected to $I_3$ by a smooth curve in
$\mathbb{O}(3)$), the literal parallel transport `orthParallelTransport` violates Proposition 7:
$\|\mathrm{grad}\,f(X) - \Gamma_Y^X \mathrm{grad}\,f(Y)\|_F >
\sigma_{\max}(C)\,\mathrm{dist}(X,Y)$. -/
theorem smoothness_paper_pt_counterexample :
    let C : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    ¬IsOrthLSmooth (procrustesGrad C) (sigmaMax C) := by
  dsimp only
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  let X : Matrix.orthogonalGroup (Fin 3) ℝ := 1
  let Ymat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hY_orth : Ymat ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ymat, Matrix.mul_apply, Fin.sum_univ_three]
  let Y : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨Ymat, hY_orth⟩
  let Ω₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, -(Real.pi / 2), 0], ![Real.pi / 2, 0, 0], ![0, 0, 0]]
  have hΩ₀_skew : Ω₀ᵀ = -Ω₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω₀]
  have hexp_Ω₀ : NormedSpace.exp Ω₀ = Ymat := by
    let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
      { toFun := fun s ↦ match s with
          | Sum.inl 0 => 0
          | Sum.inl 1 => 1
          | Sum.inr 0 => 2
        invFun := fun i ↦ match i with
          | 0 => Sum.inl 0
          | 1 => Sum.inl 1
          | 2 => Sum.inr 0
        left_inv := fun s ↦ by rcases s with i | j <;> [fin_cases i; fin_cases j] <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    have hΩ₀_blk :
        Ω₀ = Matrix.reindex e e (Matrix.fromBlocks (skew2Block (Real.pi / 2)) 0 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Ω₀, e, Matrix.reindex_apply]
    have hY_blk :
        Ymat = Matrix.reindex e e (Matrix.fromBlocks (rot2Block (Real.pi / 2)) 0 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Ymat, e, Matrix.reindex_apply]
    rw [hΩ₀_blk, exp_reindex_self, exp_fromBlocks_diag, exp_skew2Block, NormedSpace.exp_zero,
      ← hY_blk]
  have hY_eq_exp : orthExp X ((X : Matrix (Fin 3) (Fin 3) ℝ) * Ω₀) = Y := by
    ext1
    rw [coe_orthExp_mul_of_transpose_eq_neg X hΩ₀_skew]
    simp [X, Y, hexp_Ω₀]
  have hconn : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      IsOrthSmoothCurve γ ∧ γ 0 = (X : Matrix (Fin 3) (Fin 3) ℝ) ∧
        γ 1 = (Y : Matrix (Fin 3) (Fin 3) ℝ) := by
    let γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ (X : Matrix (Fin 3) (Fin 3) ℝ) * NormedSpace.exp (t • Ω₀)
    refine ⟨γ, isOrthSmoothCurve_mul_exp_smul X hΩ₀_skew, by simp [γ], ?_⟩
    simp [γ, X, Y, hexp_Ω₀]
  have hdist_le : orthDist X Y ≤ Real.pi / Real.sqrt 2 := by
    have h1 := orthDist_orthExp_le X hΩ₀_skew
    rw [hY_eq_exp] at h1
    have hnormΩ₀ : ‖Ω₀‖ = Real.pi / Real.sqrt 2 := by
      have hsq : ‖Ω₀‖ ^ 2 = (Real.pi / Real.sqrt 2) ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_three, Fin.sum_univ_three,
          Fin.sum_univ_three, Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        simp [Ω₀]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rwa [hnormΩ₀] at h1
  have hsigma : sigmaMax C = 1 := by
    have hC_orth : C ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_three]
    have hC_eq :
        C = ((⟨C, hC_orth⟩ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          Matrix.diagonal ![1, 1, 1] *
          ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
      have hdiag1 : Matrix.diagonal (![1, 1, 1] : Fin 3 → ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hdiag1]
      simp
    have hσ : ∀ i : Fin 3, 0 ≤ (![1, 1, 1] : Fin 3 → ℝ) i := by
      intro i; fin_cases i <;> norm_num
    rw [sigmaMax_eq_sup_svd hσ hC_eq]
    have hsup :
        (Finset.univ.sup fun i : Fin 3 ↦ Real.toNNReal ((![1, 1, 1] : Fin 3 → ℝ) i)) = 1 := by
      ext
      simp [Fin.univ_succ]
    rw [hsup]
    norm_num
  have hdiff_sq : ‖procrustesGrad C X - orthParallelTransport Y X (procrustesGrad C Y)‖ ^ 2 =
      11 / 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [procrustesGrad_def, orthParallelTransport_def, skewPart_def, X, Y, Ymat, C,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul]
    norm_num
  intro hsmooth
  have hle := hsmooth X Y hconn
  rw [hsigma, one_mul] at hle
  have hsq1 : (11 / 2 : ℝ) ≤ (Real.pi / Real.sqrt 2) ^ 2 := by
    calc
      (11 / 2 : ℝ) = ‖procrustesGrad C X - orthParallelTransport Y X (procrustesGrad C Y)‖ ^ 2 :=
        hdiff_sq.symm
      _ ≤ orthDist X Y ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ (Real.pi / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (orthDist_nonneg X Y) hdist_le 2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq2 : (Real.pi / Real.sqrt 2) ^ 2 < 11 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.pi_pos]
  linarith

/-- Erratum 2 counterexample (`\label{eq:riem_hess}`, line 322): the literal formula
$\mathrm{Hess}\,f(X)[\dot{X}] = -\dot{X}\,\mathrm{skew}(X^T C^T) - X\,\mathrm{skew}(\dot{X}^T C^T)$
(`procrustesHess`) omits the orthogonal projection $P_X$ onto $T_X \mathbb{O}(n)$. On
$\mathbb{O}(3)$, with cyclic $C$, $X = I_3$, and $V = E_{01} - E_{10} \in T_{I_3}\mathbb{O}(3)$,
`procrustesHess C X V` has $(0,0)$ entry $-1/2 \neq 0$, hence does not lie in
$T_{I_3}\mathbb{O}(3)$. -/
theorem riem_hess_not_tangent_fin_three :
    let C : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    let X : Matrix.orthogonalGroup (Fin 3) ℝ := 1
    let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
    IsOrthTangent X V ∧ ¬IsOrthTangent X (procrustesHess C X V) := by
  dsimp only
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  let X : Matrix.orthogonalGroup (Fin 3) ℝ := 1
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  refine ⟨?_, ?_⟩
  · rw [isOrthTangent_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [isOrthTangent_def]
    intro hT
    have h00 := congrFun (congrFun hT 0) 0
    simp only [procrustesHess_def, skewPart_def, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_three,
      smul_eq_mul] at h00
    norm_num at h00

/-- Repaired Riemannian Hessian (`\label{eq:riem_hess}`, line 322): orthogonal projection of
`procrustesHess C X V` onto $T_X \mathbb{O}(n)$, i.e.,
$\mathrm{Hess}\,f(X)[V] = P_X(-V\,\mathrm{skew}(X^T C^T) - X\,\mathrm{skew}(V^T C^T))$. -/
@[expose] noncomputable def procrustesProjectedHess (C : Matrix n n ℝ)
    (X : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) : Matrix n n ℝ :=
  orthProj X (procrustesHess C X V)

/-- Definitional expansion of `procrustesProjectedHess`. -/
theorem procrustesProjectedHess_def (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    (V : Matrix n n ℝ) :
    procrustesProjectedHess C X V = orthProj X (procrustesHess C X V) :=
  rfl

/-- `procrustesProjectedHess C X V` always belongs to $T_X \mathbb{O}(n)$. -/
theorem procrustesProjectedHess_mem_tangent (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    (V : Matrix n n ℝ) :
    IsOrthTangent X (procrustesProjectedHess C X V) :=
  orthProj_mem_tangent X _

private lemma procrustesHess_add (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    (V W : Matrix n n ℝ) :
    procrustesHess C X (V + W) = procrustesHess C X V + procrustesHess C X W := by
  have hneg : -(V + W) = -V + -W := neg_add V W
  rw [procrustesHess_def, procrustesHess_def, procrustesHess_def, hneg, Matrix.add_mul,
    Matrix.transpose_add, Matrix.add_mul, skewPart_add, Matrix.mul_add]
  abel

private lemma procrustesHess_smul (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    (r : ℝ) (V : Matrix n n ℝ) :
    procrustesHess C X (r • V) = r • procrustesHess C X V := by
  have hneg : -(r • V) = r • (-V) := (smul_neg r V).symm
  rw [procrustesHess_def, procrustesHess_def, hneg, Matrix.smul_mul, Matrix.transpose_smul,
    Matrix.smul_mul, skewPart_smul, Matrix.mul_smul, smul_sub]

/-- `procrustesProjectedHess C X` is `ℝ`-linear (additive). -/
theorem procrustesProjectedHess_add (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    (V W : Matrix n n ℝ) :
    procrustesProjectedHess C X (V + W) =
      procrustesProjectedHess C X V + procrustesProjectedHess C X W := by
  rw [procrustesProjectedHess_def, procrustesProjectedHess_def, procrustesProjectedHess_def,
    procrustesHess_add, orthProj_def, orthProj_def, orthProj_def, Matrix.mul_add,
    skewPart_add, Matrix.mul_add]

/-- `procrustesProjectedHess C X` is `ℝ`-linear (scalar multiplication). -/
theorem procrustesProjectedHess_smul (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    (r : ℝ) (V : Matrix n n ℝ) :
    procrustesProjectedHess C X (r • V) = r • procrustesProjectedHess C X V := by
  rw [procrustesProjectedHess_def, procrustesProjectedHess_def, procrustesHess_smul,
    orthProj_def, orthProj_def, Matrix.mul_smul, skewPart_smul, Matrix.mul_smul]

/-- `procrustesProjectedHess C X` has the exact same Riemannian bilinear/quadratic form as
`procrustesHess C X` on $T_X \mathbb{O}(n)$. -/
theorem procrustesProjectedHess_inner_eq (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    {W V : Matrix n n ℝ} (hW : IsOrthTangent X W) :
    Inner.inner ℝ W (procrustesProjectedHess C X V) =
      Inner.inner ℝ W (procrustesHess C X V) := by
  have horth := frobenius_inner_sub_orthProj_eq_zero X (procrustesHess C X V) hW
  rw [real_inner_comm] at horth
  rw [← procrustesProjectedHess_def, inner_sub_right] at horth
  linarith

private lemma trace_orth_hess_formula (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    {Ω₁ Ω₂ : Matrix n n ℝ} (hΩ₁ : Ω₁ᵀ = -Ω₁) (hΩ₂ : Ω₂ᵀ = -Ω₂) :
    Matrix.trace (((X : Matrix n n ℝ) * Ω₂)ᵀ *
        procrustesHess C X ((X : Matrix n n ℝ) * Ω₁)) =
      -(1 / 2 : ℝ) * Matrix.trace (C * (X : Matrix n n ℝ) * (Ω₁ * Ω₂ + Ω₂ * Ω₁)) := by
  let S := skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ)
  have hS_skew : Sᵀ = -S := transpose_skewPart _
  have hterm1 : Matrix.trace (((X : Matrix n n ℝ) * Ω₂)ᵀ *
      (-((X : Matrix n n ℝ) * Ω₁) * S)) =
      -(Matrix.trace (Ω₁ * (Ω₂ * S))) := by
    rw [Matrix.transpose_mul, hΩ₂]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X : Matrix n n ℝ)ᵀ (X : Matrix n n ℝ), orth_transpose_mul_self X,
      Matrix.one_mul, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      hS_skew, hΩ₁, hΩ₂]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [Matrix.trace_neg, Matrix.trace_mul_comm S (Ω₁ * Ω₂), Matrix.mul_assoc]
  have hterm2 : Matrix.trace (((X : Matrix n n ℝ) * Ω₂)ᵀ *
      ((X : Matrix n n ℝ) * skewPart (((X : Matrix n n ℝ) * Ω₁)ᵀ * Cᵀ))) =
      Matrix.trace (C * (X : Matrix n n ℝ) * (Ω₁ * Ω₂)) := by
    rw [Matrix.transpose_mul, hΩ₂]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X : Matrix n n ℝ)ᵀ (X : Matrix n n ℝ), orth_transpose_mul_self X,
      Matrix.one_mul, Matrix.trace_neg, skewPart_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
      Matrix.trace_sub]
    have hc1 : Matrix.trace (Ω₂ * (Ω₁ᵀ * ((X : Matrix n n ℝ)ᵀ * Cᵀ))) =
        -(Matrix.trace (C * (X : Matrix n n ℝ) * (Ω₁ * Ω₂))) := by
      rw [hΩ₁, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, ← Matrix.trace_transpose,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, hΩ₁, hΩ₂]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hc2 : Matrix.trace (Ω₂ * (C * ((X : Matrix n n ℝ) * Ω₁))) =
        Matrix.trace (C * (X : Matrix n n ℝ) * (Ω₁ * Ω₂)) := by
      rw [Matrix.trace_mul_comm Ω₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Ω₁ᵀ, hc1, hc2, Matrix.mul_assoc C (X : Matrix n n ℝ)]
    simp only [smul_eq_mul]
    ring
  have hS_expand : Matrix.trace (Ω₁ * (Ω₂ * S)) =
      (1 / 2 : ℝ) * (Matrix.trace (C * (X : Matrix n n ℝ) * (Ω₂ * Ω₁)) -
        Matrix.trace (C * (X : Matrix n n ℝ) * (Ω₁ * Ω₂))) := by
    dsimp only [S]
    rw [skewPart_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub]
    have hc3 : Matrix.trace (Ω₁ * (Ω₂ * ((X : Matrix n n ℝ)ᵀ * Cᵀ))) =
        Matrix.trace (C * (X : Matrix n n ℝ) * (Ω₂ * Ω₁)) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
        hΩ₁, hΩ₂]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hc4 : Matrix.trace (Ω₁ * (Ω₂ * (C * (X : Matrix n n ℝ)))) =
        Matrix.trace (C * (X : Matrix n n ℝ) * (Ω₁ * Ω₂)) := by
      rw [← Matrix.mul_assoc Ω₁ Ω₂ (C * (X : Matrix n n ℝ)),
        Matrix.trace_mul_comm (Ω₁ * Ω₂) (C * (X : Matrix n n ℝ))]
    rw [hc3, hc4]
    simp only [smul_eq_mul]
  rw [procrustesHess_def, Matrix.mul_sub, Matrix.trace_sub]
  change Matrix.trace (((X : Matrix n n ℝ) * Ω₂)ᵀ * (-((X : Matrix n n ℝ) * Ω₁) * S)) -
      Matrix.trace (((X : Matrix n n ℝ) * Ω₂)ᵀ *
        ((X : Matrix n n ℝ) * skewPart (((X : Matrix n n ℝ) * Ω₁)ᵀ * Cᵀ))) = _
  rw [hterm1, hterm2, hS_expand, Matrix.mul_add (C * (X : Matrix n n ℝ)), Matrix.trace_add]
  ring

/-- Symmetry of `procrustesProjectedHess C X` on $T_X \mathbb{O}(n)$:
$\langle W, \mathrm{Hess}\,f(X)[V] \rangle = \langle V, \mathrm{Hess}\,f(X)[W] \rangle$ for
$V, W \in T_X \mathbb{O}(n)$. -/
theorem procrustesProjectedHess_symm (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    {V W : Matrix n n ℝ} (hV : IsOrthTangent X V) (hW : IsOrthTangent X W) :
    Inner.inner ℝ W (procrustesProjectedHess C X V) =
      Inner.inner ℝ V (procrustesProjectedHess C X W) := by
  rw [procrustesProjectedHess_inner_eq C X hW, procrustesProjectedHess_inner_eq C X hV,
    frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul]
  rcases (isOrthTangent_iff X V).mp hV with ⟨Ω₁, hΩ₁, rfl⟩
  rcases (isOrthTangent_iff X W).mp hW with ⟨Ω₂, hΩ₂, rfl⟩
  rw [trace_orth_hess_formula C X hΩ₁ hΩ₂, trace_orth_hess_formula C X hΩ₂ hΩ₁,
    add_comm (Ω₁ * Ω₂)]

end SmoothnessAndProjectedHess

end Papers.arxiv_2412_13990
