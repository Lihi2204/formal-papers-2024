module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.RelativeSmooth
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Relative Smoothness Examples and Closed-Form RRCD Subproblems

This module formalizes Subsection 5.3 (`Implementation details in relative smooth case`, lines
1814–1960) of Chorobura and Necoara, *Coordinate descent methods beyond smoothness and
separability* (`arXiv:2401.04640`).

## Main declarations

- `quarticComposite`, `quarticComposite_isBlockRelSmooth`,
  `quarticComposite_isBlockRelSmooth_quarter`, `quarticComposite_isBlockRelSmooth_half`: block
  coordinate-wise relative smoothness of
  `F(x) = f(x) + (1/4) ‖E x‖^4 + c_A ∑_r (A x - b)_r^4` with respect to canonical
  `Optimization.quarticKernel`.
- `pNormKernel`, `pNormKernel_four_eq_quarticKernel`, `hasGradientAt_pNormKernel`,
  `strongConvexOn_pNormKernel`, `pKernelAuxGrad`, `pKernelPoly`,
  `existsUnique_root_pKernelPoly`, `existsUnique_root_quarticPoly`,
  `isRRCDSubproblemSol_pNormKernel_iff`, `existsUnique_rrcdSubproblemSol_pNormKernel`:
  closed-form RRCD subproblem solution (`eq:24`, `eq:pol4`) for
  `φ₁(x) = (1/p) ‖x‖^p + (1/2) ‖x‖^2` (`p > 2`, including `p = 4`).
- `quadKernel`, `hasGradientAt_quadKernel`, `isRRCDSubproblemSol_quadKernel_iff`,
  `existsUnique_rrcdSubproblemSol_quadKernel`,
  `hasBlockLipschitzGradOn_quarticKernel_closedBall`, `hasBlockLipschitzGradOn_quadKernel_univ`:
  closed-form scalar RRCD subproblem for `φ₂(x) = (1/2) ⟪A x, x⟫` and Assumption 5 [A3]
  verification on bounded level sets (`quarticKernel`) and globally (`quadKernel`).

## Source correspondence

- `Revision1-COAP.tex`, Subsection 5.3 (lines 1814–1960).
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace BigOperators

/-! ### Part 1: Quartic composite relative smoothness (lines 1819–1843) -/

/-- Composite quartic objective from Subsection 5.3:
`F(x) = f(x) + (1/4) ‖E x‖^4 + cA ∑_r ((A x - b)_r)^4`. -/
noncomputable def quarticComposite {n m₁ m₂ : ℕ} (f : Euc n → ℝ)
    (E : Euc n →L[ℝ] Euc m₁) (A : Euc n →L[ℝ] Euc m₂) (b : Euc m₂) (cA : ℝ) (x : Euc n) : ℝ :=
  f x + (1 / 4 : ℝ) * ‖E x‖ ^ 4 + cA * ∑ r : Fin m₂, ((A x - b) r) ^ 4

lemma quarticComposite_def {n m₁ m₂ : ℕ} (f : Euc n → ℝ)
    (E : Euc n →L[ℝ] Euc m₁) (A : Euc n →L[ℝ] Euc m₂) (b : Euc m₂) (cA : ℝ) (x : Euc n) :
    quarticComposite f E A b cA x =
      f x + (1 / 4 : ℝ) * ‖E x‖ ^ 4 + cA * ∑ r : Fin m₂, ((A x - b) r) ^ 4 := rfl

private lemma hasDerivAt_norm_sq_line {m : ℕ} (u v : Euc m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖u + s • v‖ ^ 2) (2 * ⟪u + t • v, v⟫) t := by
  have hfun : (fun s : ℝ ↦ ‖u + s • v‖ ^ 2) =
      fun s : ℝ ↦ ‖u‖ ^ 2 + (2 * ⟪u, v⟫) * s + ‖v‖ ^ 2 * s ^ 2 := by
    ext s; rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ ↦ (2 * ⟪u, v⟫) * s) (2 * ⟪u, v⟫) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * ⟪u, v⟫)
  have hsq : HasDerivAt (fun s : ℝ ↦ ‖v‖ ^ 2 * s ^ 2) (2 * ‖v‖ ^ 2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (‖v‖ ^ 2) using 1; ring
  have hd := ((hasDerivAt_const t (‖u‖ ^ 2)).fun_add hlin).fun_add hsq
  convert hd using 1
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring

private lemma hasDerivAt_inner_line {m : ℕ} (u v : Euc m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪u + s • v, v⟫) (‖v‖ ^ 2) t := by
  have hfun : (fun s : ℝ ↦ ⟪u + s • v, v⟫) = fun s : ℝ ↦ ⟪u, v⟫ + ‖v‖ ^ 2 * s := by
    ext s; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ ↦ ‖v‖ ^ 2 * s) (‖v‖ ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (‖v‖ ^ 2)
  simpa using (hasDerivAt_const t ⟪u, v⟫).fun_add hlin

private lemma hasDerivAt_quarticKernel_line {m : ℕ} (u v : Euc m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Optimization.quarticKernel (u + s • v))
      ((‖u + t • v‖ ^ 2 + 1) * ⟪u + t • v, v⟫) t := by
  have hfun : (fun s : ℝ ↦ Optimization.quarticKernel (u + s • v)) =
      fun s : ℝ ↦ (1 / 4 : ℝ) * (‖u + s • v‖ ^ 2) ^ 2 + (1 / 2 : ℝ) * ‖u + s • v‖ ^ 2 := by
    ext s; rw [Optimization.quarticKernel_def]; ring
  rw [hfun]
  have hs := hasDerivAt_norm_sq_line u v t
  convert ((hs.pow 2).const_mul (1 / 4 : ℝ)).fun_add (hs.const_mul (1 / 2 : ℝ)) using 1; ring

private lemma hasDeriv2At_quarticKernel_line {m : ℕ} (u v : Euc m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (‖u + s • v‖ ^ 2 + 1) * ⟪u + s • v, v⟫)
      (2 * ⟪u + t • v, v⟫ ^ 2 + (‖u + t • v‖ ^ 2 + 1) * ‖v‖ ^ 2) t := by
  have h1 := (hasDerivAt_norm_sq_line u v t).fun_add (hasDerivAt_const t (1 : ℝ))
  have h2 := hasDerivAt_inner_line u v t
  convert h1.fun_mul h2 using 1; ring

private lemma hasDerivAt_norm_pow_four_quarter_line {m : ℕ} (u v : Euc m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * ‖u + s • v‖ ^ 4)
      (‖u + t • v‖ ^ 2 * ⟪u + t • v, v⟫) t := by
  have hfun : (fun s : ℝ ↦ (1 / 4 : ℝ) * ‖u + s • v‖ ^ 4) =
      fun s : ℝ ↦ (1 / 4 : ℝ) * (‖u + s • v‖ ^ 2) ^ 2 := by ext s; ring
  rw [hfun]
  convert ((hasDerivAt_norm_sq_line u v t).pow 2).const_mul (1 / 4 : ℝ) using 1; ring

private lemma hasDeriv2At_norm_pow_four_quarter_line {m : ℕ} (u v : Euc m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖u + s • v‖ ^ 2 * ⟪u + s • v, v⟫)
      (2 * ⟪u + t • v, v⟫ ^ 2 + ‖u + t • v‖ ^ 2 * ‖v‖ ^ 2) t := by
  convert (hasDerivAt_norm_sq_line u v t).fun_mul (hasDerivAt_inner_line u v t) using 1; ring

private lemma hasDerivAt_slice_of_differentiable {n N : ℕ} {P : BlockPartition n N}
    {g : Euc n → ℝ} (hg : Differentiable ℝ g) (x : Euc n) (i : Fin N) (d : Euc (P.blockDim i)) :
    HasDerivAt (fun t : ℝ ↦ g (x + t • P.embed i d)) ⟪P.proj i (gradient g x), d⟫ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • d) d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const d
  have h2 : HasFDerivAt (P.partialFun g x i)
      (InnerProductSpace.toDual ℝ (Euc (P.blockDim i)) (P.proj i (gradient g x)))
      ((0 : ℝ) • d) := by
    simpa [zero_smul, map_zero, add_zero] using
      (P.hasGradientAt_partialFun (hg (x + P.embed i 0))).hasFDerivAt
  have hcomp := h2.comp_hasDerivAt 0 h1
  convert hcomp using 1
  · ext t; change g (x + t • P.embed i d) = g (x + P.embed i (t • d)); rw [map_smul]
  · simp [InnerProductSpace.toDual_apply_apply]

private lemma differentiable_norm_E_pow_four {n m₁ : ℕ} (E : Euc n →L[ℝ] Euc m₁) :
    Differentiable ℝ (fun x : Euc n ↦ (1 / 4 : ℝ) * ‖E x‖ ^ 4) := fun x ↦ by
  have hsq : DifferentiableAt ℝ (fun z : Euc n ↦ ‖E z‖ ^ 2) x :=
    ((hasStrictFDerivAt_norm_sq (E x)).hasFDerivAt.comp x E.hasFDerivAt).differentiableAt
  have hrew : (fun z : Euc n ↦ (1 / 4 : ℝ) * ‖E z‖ ^ 4) =
      fun z : Euc n ↦ (1 / 4 : ℝ) * (‖E z‖ ^ 2) ^ 2 := by ext z; ring
  rw [hrew]
  exact (hsq.pow 2).const_mul (1 / 4 : ℝ)

private lemma differentiable_sum_coord_pow_four {n m₂ : ℕ}
    (A : Euc n →L[ℝ] Euc m₂) (b : Euc m₂) :
    Differentiable ℝ (fun x : Euc n ↦ ∑ r : Fin m₂, ((A x - b) r) ^ 4) := fun x ↦ by
  refine DifferentiableAt.fun_sum fun r _ ↦ ?_
  have hev : (fun y : Euc m₂ ↦ y r) = innerSL ℝ (EuclideanSpace.single r (1 : ℝ)) := by
    ext y; simpa [innerSL_apply_apply] using (EuclideanSpace.inner_single_left r (1 : ℝ) y).symm
  have hcoord : DifferentiableAt ℝ (fun z : Euc n ↦ (A z - b) r) x := by
    have hproj : DifferentiableAt ℝ (fun y : Euc m₂ ↦ y r) (A x - b) :=
      hev ▸ (innerSL ℝ (EuclideanSpace.single r (1 : ℝ))).differentiableAt
    exact hproj.comp x (A.differentiableAt.sub (differentiableAt_const b))
  exact hcoord.pow 4

private lemma bregman_bound_of_deriv2_le {n N : ℕ} {P : BlockPartition n N}
    {g : Euc n → ℝ} (hg : Differentiable ℝ g) {L₀ : ℝ}
    {i : Fin N} {x : Euc n} {d : Euc (P.blockDim i)} {g1 g2 : ℝ → ℝ}
    (h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g (x + s • P.embed i d)) (g1 t) t)
    (h2 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t)
    (hbound : ∀ t : ℝ, g2 t ≤ L₀ * (2 * ⟪x + t • P.embed i d, P.embed i d⟫ ^ 2 +
      (‖x + t • P.embed i d‖ ^ 2 + 1) * ‖P.embed i d‖ ^ 2)) :
    g (x + P.embed i d) - g x - ⟪P.proj i (gradient g x), d⟫ ≤
      L₀ * P.coordBregman Optimization.quarticKernel i x d := by
  let v := P.embed i d
  let h : ℝ → ℝ := fun s ↦ L₀ * Optimization.quarticKernel (x + s • v) - g (x + s • v)
  let h1' : ℝ → ℝ := fun s ↦ L₀ * ((‖x + s • v‖ ^ 2 + 1) * ⟪x + s • v, v⟫) - g1 s
  let h2' : ℝ → ℝ := fun s ↦ L₀ * (2 * ⟪x + s • v, v⟫ ^ 2 +
    (‖x + s • v‖ ^ 2 + 1) * ‖v‖ ^ 2) - g2 s
  have hh1 : ∀ t : ℝ, HasDerivAt h (h1' t) t := fun t ↦
    ((hasDerivAt_quarticKernel_line x v t).const_mul L₀).fun_sub (h1 t)
  have hh2 : ∀ t : ℝ, HasDerivAt h1' (h2' t) t := fun t ↦
    ((hasDeriv2At_quarticKernel_line x v t).const_mul L₀).fun_sub (h2 t)
  have hconv : ConvexOn ℝ Set.univ h := strongConvexOn_zero.mp
    (strongConvexOn_of_deriv2_ge convex_univ (fun t _ ↦ hh1 t) (fun t _ ↦ hh2 t)
      (fun t _ ↦ sub_nonneg.mpr (hbound t)))
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun t _ ↦ (hh1 t).hasGradientAt')).mp hconv
    0 (Set.mem_univ 0) 1 (Set.mem_univ 1)
  have hg0 : g1 0 = ⟪P.proj i (gradient g x), d⟫ :=
    (h1 0).unique (hasDerivAt_slice_of_differentiable hg x i d)
  have hφ0 : (‖x + (0 : ℝ) • v‖ ^ 2 + 1) * ⟪x + (0 : ℝ) • v, v⟫ =
      ⟪P.proj i (gradient Optimization.quarticKernel x), d⟫ :=
    (hasDerivAt_quarticKernel_line x v 0).unique
      (hasDerivAt_slice_of_differentiable
        (fun z ↦ (Optimization.hasFDerivAt_quarticKernel z).differentiableAt) x i d)
  simp only [h, h1', Real.inner_apply, sub_zero, mul_one, zero_smul, one_smul, add_zero] at htan
  rw [zero_smul, add_zero] at hφ0
  rw [hg0, hφ0] at htan
  rw [P.coordBregman_def]
  linarith

private lemma quartic_E_bregman_bound {n N m₁ : ℕ} (P : BlockPartition n N)
    (E : Euc n →L[ℝ] Euc m₁) (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)) :
    (1 / 4 : ℝ) * ‖E (x + P.embed i d)‖ ^ 4 - (1 / 4 : ℝ) * ‖E x‖ ^ 4 -
        ⟪P.proj i (gradient (fun z : Euc n ↦ (1 / 4 : ℝ) * ‖E z‖ ^ 4) x), d⟫ ≤
      (3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2) *
        P.coordBregman Optimization.quarticKernel i x d := by
  let v := P.embed i d
  have hnv : ‖v‖ = ‖d‖ := P.norm_embed i d
  have hline : (fun s : ℝ ↦ (1 / 4 : ℝ) * ‖E (x + s • v)‖ ^ 4) =
      fun s : ℝ ↦ (1 / 4 : ℝ) * ‖E x + s • E v‖ ^ 4 := by
    ext s; simp only [map_add, map_smul]
  refine bregman_bound_of_deriv2_le (differentiable_norm_E_pow_four E)
    (g1 := fun s ↦ ‖E x + s • E v‖ ^ 2 * ⟪E x + s • E v, E v⟫)
    (g2 := fun s ↦ 2 * ⟪E x + s • E v, E v⟫ ^ 2 + ‖E x + s • E v‖ ^ 2 * ‖E v‖ ^ 2)
    (fun t ↦ hline ▸ hasDerivAt_norm_pow_four_quarter_line (E x) (E v) t)
    (fun t ↦ hasDeriv2At_norm_pow_four_quarter_line (E x) (E v) t)
    (fun t ↦ ?_)
  have hcs : ⟪E x + t • E v, E v⟫ ^ 2 ≤ ‖E x + t • E v‖ ^ 2 * ‖E v‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (E x + t • E v) (E v)) 2
    rwa [sq_abs, mul_pow] at h2
  have hw : ‖E x + t • E v‖ ^ 2 ≤ ‖E‖ ^ 2 * ‖x + t • v‖ ^ 2 := by
    rw [← map_smul, ← map_add, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (E.le_opNorm _) 2
  have hEv : ‖E v‖ ^ 2 ≤ ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hnv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((E.comp (P.embed i).toContinuousLinearMap).le_opNorm d) 2
  have hprod : ‖E x + t • E v‖ ^ 2 * ‖E v‖ ^ 2 ≤
      (‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2) *
        (‖x + t • v‖ ^ 2 * ‖v‖ ^ 2) := by
    have h := mul_le_mul hw hEv (sq_nonneg _) (by positivity)
    linarith
  have hnn : 0 ≤ 3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2 *
      (2 * ⟪x + t • v, v⟫ ^ 2 + ‖v‖ ^ 2) := by positivity
  linarith

private lemma norm_sub_sq_le_quad {n m : ℕ} (A : Euc n →L[ℝ] Euc m) (b : Euc m) (y : Euc n) :
    ‖A y - b‖ ^ 2 ≤ (‖b‖ + ‖A‖) ^ 2 * (‖y‖ ^ 2 + 1) := by
  have htri : ‖A y - b‖ ≤ ‖b‖ + ‖A‖ * ‖y‖ := by
    calc ‖A y - b‖ ≤ ‖A y‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖y‖ + ‖b‖ := by linarith [A.le_opNorm y]
      _ = ‖b‖ + ‖A‖ * ‖y‖ := add_comm _ _
  have hu : ‖y‖ ≤ ‖y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
  have hb2 : ‖b‖ ^ 2 * 1 ≤ ‖b‖ ^ 2 * (‖y‖ ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖y‖]) (sq_nonneg _)
  have hmid : (2 * ‖b‖ * ‖A‖) * ‖y‖ ≤ (2 * ‖b‖ * ‖A‖) * (‖y‖ ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have hA2 : ‖A‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖A‖ ^ 2 * (‖y‖ ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  calc ‖A y - b‖ ^ 2
      ≤ (‖b‖ + ‖A‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = ‖b‖ ^ 2 * 1 + (2 * ‖b‖ * ‖A‖) * ‖y‖ + ‖A‖ ^ 2 * ‖y‖ ^ 2 := by ring
    _ ≤ ‖b‖ ^ 2 * (‖y‖ ^ 2 + 1) + (2 * ‖b‖ * ‖A‖) * (‖y‖ ^ 2 + 1) +
          ‖A‖ ^ 2 * (‖y‖ ^ 2 + 1) := by linarith
    _ = (‖b‖ + ‖A‖) ^ 2 * (‖y‖ ^ 2 + 1) := by ring

private lemma quartic_A_bregman_bound {n N m₂ : ℕ} (P : BlockPartition n N)
    (A : Euc n →L[ℝ] Euc m₂) (b : Euc m₂) (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)) :
    (∑ r : Fin m₂, ((A (x + P.embed i d) - b) r) ^ 4) - (∑ r : Fin m₂, ((A x - b) r) ^ 4) -
        ⟪P.proj i (gradient (fun z : Euc n ↦ ∑ r : Fin m₂, ((A z - b) r) ^ 4) x), d⟫ ≤
      (12 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2) *
        P.coordBregman Optimization.quarticKernel i x d := by
  let v := P.embed i d
  have hnv : ‖v‖ = ‖d‖ := P.norm_embed i d
  have ha : ∀ (r : Fin m₂) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ (A (x + s • v) - b) r) ((A v) r) t := fun r t ↦ by
    have hrew : (fun s : ℝ ↦ (A (x + s • v) - b) r) =
        fun s : ℝ ↦ (A x - b) r + (A v) r * s := by
      ext s; simp only [map_add, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    rw [hrew]
    have hlin : HasDerivAt (fun s : ℝ ↦ (A v) r * s) ((A v) r) t := by
      simpa using (hasDerivAt_id t).const_mul ((A v) r)
    simpa using (hasDerivAt_const t ((A x - b) r)).fun_add hlin
  refine bregman_bound_of_deriv2_le (differentiable_sum_coord_pow_four A b)
    (g1 := fun s ↦ ∑ r : Fin m₂, 4 * ((A (x + s • v) - b) r) ^ 3 * (A v) r)
    (g2 := fun s ↦ ∑ r : Fin m₂, 12 * ((A (x + s • v) - b) r) ^ 2 * ((A v) r) ^ 2)
    (fun t ↦ HasDerivAt.fun_sum fun r _ ↦ by
      have h := (ha r t).pow 4; convert h using 1)
    (fun t ↦ HasDerivAt.fun_sum fun r _ ↦ by
      have h := (((ha r t).pow 3).const_mul 4).mul_const ((A v) r); convert h using 1; ring)
    (fun t ↦ ?_)
  have hsum_le : ∑ r : Fin m₂, 12 * ((A (x + t • v) - b) r) ^ 2 * ((A v) r) ^ 2 ≤
      12 * ‖A (x + t • v) - b‖ ^ 2 * ‖A v‖ ^ 2 := by
    have hterm : ∀ r : Fin m₂,
        12 * ((A (x + t • v) - b) r) ^ 2 * ((A v) r) ^ 2 ≤
          (12 * ‖A (x + t • v) - b‖ ^ 2) * ((A v) r) ^ 2 := fun r ↦ by
      have hle : ((A (x + t • v) - b) r) ^ 2 ≤ ‖A (x + t • v) - b‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (A (x + t • v) - b) r) 2
      nlinarith [sq_nonneg ((A v) r)]
    calc ∑ r : Fin m₂, 12 * ((A (x + t • v) - b) r) ^ 2 * ((A v) r) ^ 2
        ≤ ∑ r : Fin m₂, (12 * ‖A (x + t • v) - b‖ ^ 2) * ((A v) r) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (12 * ‖A (x + t • v) - b‖ ^ 2) * ∑ r : Fin m₂, ((A v) r) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = 12 * ‖A (x + t • v) - b‖ ^ 2 * ‖A v‖ ^ 2 := by
          congr 1; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  have hAb := norm_sub_sq_le_quad A b (x + t • v)
  have hAv : ‖A v‖ ^ 2 ≤ ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hnv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((A.comp (P.embed i).toContinuousLinearMap).le_opNorm d) 2
  have hprod : 12 * ‖A (x + t • v) - b‖ ^ 2 * ‖A v‖ ^ 2 ≤
      12 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 *
        ((‖x + t • v‖ ^ 2 + 1) * ‖v‖ ^ 2) := by
    have h := mul_le_mul hAb hAv (sq_nonneg _) (by positivity)
    linarith
  have hnn : 0 ≤ 12 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 *
      (2 * ⟪x + t • v, v⟫ ^ 2) := by positivity
  linarith

/-- General block relative smoothness for `quarticComposite` with respect to
`Optimization.quarticKernel` (`cA ≥ 0`, without requiring `f` to be `C²`). -/
theorem quarticComposite_isBlockRelSmooth {n N m₁ m₂ : ℕ} (P : BlockPartition n N)
    {f : Euc n → ℝ} {Lf : Fin N → ℝ} (hLip : P.HasBlockLipschitzGradOn Set.univ f Lf)
    (E : Euc n →L[ℝ] Euc m₁) (A : Euc n →L[ℝ] Euc m₂) (b : Euc m₂) {cA : ℝ} (hcA : 0 ≤ cA) :
    P.IsBlockRelSmooth (quarticComposite f E A b cA) Optimization.quarticKernel
      (fun i ↦ Lf i +
        12 * cA * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
        3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2) := by
  let ψE : Euc n → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖E x‖ ^ 4
  let ψA : Euc n → ℝ := fun x ↦ ∑ r : Fin m₂, ((A x - b) r) ^ 4
  have hdiffE : Differentiable ℝ ψE := differentiable_norm_E_pow_four E
  have hdiffA : Differentiable ℝ ψA := differentiable_sum_coord_pow_four A b
  have hdiffφ : Differentiable ℝ (Optimization.quarticKernel : Euc n → ℝ) := fun x ↦
    (Optimization.hasFDerivAt_quarticKernel x).differentiableAt
  have hdiffF : Differentiable ℝ (quarticComposite f E A b cA) := by
    have hfun : quarticComposite f E A b cA = fun x ↦ f x + ψE x + cA * ψA x := rfl
    rw [hfun]; exact (hLip.2.1.add hdiffE).add (hdiffA.const_mul cA)
  refine ⟨fun i ↦ by have := hLip.1 i; positivity, hdiffF, hdiffφ, fun i x d ↦ ?_⟩
  let v := P.embed i d
  have hf_bound : f (x + v) - f x - ⟪P.proj i (gradient f x), d⟫ ≤
      Lf i * P.coordBregman Optimization.quarticKernel i x d := by
    have hq := (P.hasBlockQuadUpperOn_of_hasBlockLipschitzGradOn convex_univ hLip).2.2
      i x d (Set.mem_univ _) (Set.mem_univ _)
    have hsc := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ (hdiffφ z).hasGradientAt)).mp
      (Optimization.strongConvexOn_quarticKernel (H := Euc n))
      x (Set.mem_univ _) (x + v) (Set.mem_univ _)
    rw [add_sub_cancel_left, show ⟪gradient Optimization.quarticKernel x, v⟫ =
      ⟪P.proj i (gradient Optimization.quarticKernel x), d⟫ from P.inner_embed_right i _ d,
      P.norm_embed i d] at hsc
    have hbreg : (1 / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.coordBregman Optimization.quarticKernel i x d := by
      rw [P.coordBregman_def]; linarith
    have hmul := mul_le_mul_of_nonneg_left hbreg (hLip.1 i).le
    linarith [show Lf i * ((1 / 2 : ℝ) * ‖d‖ ^ 2) = (Lf i / 2) * ‖d‖ ^ 2 by ring]
  have hE_bound := quartic_E_bregman_bound P E i x d
  have hA_bound := mul_le_mul_of_nonneg_left (quartic_A_bregman_bound P A b i x d) hcA
  have hgradF : gradient (quarticComposite f E A b cA) x =
      gradient f x + gradient ψE x + cA • gradient ψA x := by
    have hfd : HasGradientAt (quarticComposite f E A b cA)
        (gradient f x + gradient ψE x + cA • gradient ψA x) x := by
      rw [hasGradientAt_iff_hasFDerivAt,
        show quarticComposite f E A b cA = fun z ↦ f z + ψE z + cA * ψA z from rfl]
      refine (((hLip.2.1 x).hasGradientAt.hasFDerivAt.fun_add
        (hdiffE x).hasGradientAt.hasFDerivAt).fun_add
        ((hdiffA x).hasGradientAt.hasFDerivAt.const_mul cA)).congr_fderiv ?_
      ext w; simp [add_apply, smul_apply]
    exact hfd.gradient
  rw [hgradF, map_add, map_add, map_smul, inner_add_left, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  simp only [quarticComposite_def]
  linarith

/-- Specialization of `quarticComposite_isBlockRelSmooth` to `cA = 1/4` (factor `3`, matching the
Hessian computation in line 1824 and line 1840 of `Revision1-COAP.tex`). -/
theorem quarticComposite_isBlockRelSmooth_quarter {n N m₁ m₂ : ℕ} (P : BlockPartition n N)
    {f : Euc n → ℝ} {Lf : Fin N → ℝ} (hLip : P.HasBlockLipschitzGradOn Set.univ f Lf)
    (E : Euc n →L[ℝ] Euc m₁) (A : Euc n →L[ℝ] Euc m₂) (b : Euc m₂) :
    P.IsBlockRelSmooth (quarticComposite f E A b (1 / 4)) Optimization.quarticKernel
      (fun i ↦ Lf i +
        3 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
        3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2) := by
  convert quarticComposite_isBlockRelSmooth P hLip E A b (by norm_num : (0 : ℝ) ≤ 1 / 4) using 1
  ext i; ring

/-- Specialization of `quarticComposite_isBlockRelSmooth` to `cA = 1/2` (factor `6`, matching the
objective definition on line 1820 of `Revision1-COAP.tex`). -/
theorem quarticComposite_isBlockRelSmooth_half {n N m₁ m₂ : ℕ} (P : BlockPartition n N)
    {f : Euc n → ℝ} {Lf : Fin N → ℝ} (hLip : P.HasBlockLipschitzGradOn Set.univ f Lf)
    (E : Euc n →L[ℝ] Euc m₁) (A : Euc n →L[ℝ] Euc m₂) (b : Euc m₂) :
    P.IsBlockRelSmooth (quarticComposite f E A b (1 / 2)) Optimization.quarticKernel
      (fun i ↦ Lf i +
        6 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
        3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2) := by
  convert quarticComposite_isBlockRelSmooth P hLip E A b (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
  ext i; ring

/-! ### Part 2: Closed-form RRCD subproblem for `φ₁(x) = (1/p) ‖x‖^p + (1/2) ‖x‖^2` (`p > 2`) -/

/-- The `p`-norm reference kernel `φ₁(x) = (1/p) ‖x‖^p + (1/2) ‖x‖^2` (`p > 2`, line 1869). -/
noncomputable def pNormKernel {n : ℕ} (p : ℝ) (x : Euc n) : ℝ :=
  (1 / p) * ‖x‖ ^ p + (1 / 2 : ℝ) * ‖x‖ ^ 2

lemma pNormKernel_def {n : ℕ} (p : ℝ) (x : Euc n) :
    pNormKernel p x = (1 / p) * ‖x‖ ^ p + (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- At `p = 4`, `pNormKernel 4` coincides with canonical `Optimization.quarticKernel`. -/
lemma pNormKernel_four_eq_quarticKernel {n : ℕ} (x : Euc n) :
    pNormKernel 4 x = Optimization.quarticKernel x := by
  rw [pNormKernel_def, Optimization.quarticKernel_def]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Gradient of `pNormKernel p` for `p > 2` (line 1870): `∇φ₁(x) = (‖x‖^{p-2} + 1) x`. -/
theorem hasGradientAt_pNormKernel {n : ℕ} {p : ℝ} (hp : 2 < p) (x : Euc n) :
    HasGradientAt (pNormKernel p) ((‖x‖ ^ (p - 2) + 1) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hp0 : p ≠ 0 := by linarith
  have hpow_eq : (fun z : Euc n ↦ (1 / p) * ‖z‖ ^ p) =
      fun z : Euc n ↦ (1 / p) * (‖z‖ ^ 2) ^ (p / 2) := by
    ext z; congr 1
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    congr 1; ring
  have hnorm_sq : HasFDerivAt (fun z : Euc n ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v; simp [smul_apply, innerSL_apply_apply]
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (p / 2)) ((p / 2) * (‖x‖ ^ 2) ^ (p / 2 - 1))
      (‖x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ p / 2))
  have hterm1 : HasFDerivAt (fun z : Euc n ↦ (1 / p) * ‖z‖ ^ p)
      (innerSL ℝ (‖x‖ ^ (p - 2) • x)) x := by
    rw [hpow_eq]
    have hcomp := (hrpow.comp_hasFDerivAt x hnorm_sq).const_mul (1 / p)
    refine hcomp.congr_fderiv ?_
    ext v
    have hsimp : (‖x‖ ^ 2) ^ (p / 2 - 1) = ‖x‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      congr 1; ring
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, hsimp]
    field_simp [hp0]
  have hterm2 : HasFDerivAt (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
    refine (hnorm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  rw [show pNormKernel p = fun z : Euc n ↦ (1 / p) * ‖z‖ ^ p + (1 / 2 : ℝ) * ‖z‖ ^ 2 from rfl]
  refine (hterm1.fun_add hterm2).congr_fderiv ?_
  ext v
  simp only [add_apply, innerSL_apply_apply, add_smul, one_smul, inner_add_left]

lemma differentiable_pNormKernel {n : ℕ} {p : ℝ} (hp : 2 < p) :
    Differentiable ℝ (pNormKernel p : Euc n → ℝ) := fun x ↦
  (hasGradientAt_pNormKernel hp x).differentiableAt

/-- `pNormKernel p` (`p > 2`) is `1`-strongly convex on `ℝ^n`. -/
theorem strongConvexOn_pNormKernel {n : ℕ} {p : ℝ} (hp : 2 < p) :
    StrongConvexOn (Set.univ : Set (Euc n)) 1 (pNormKernel p) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_pNormKernel hp x)]
  intro x _ y _
  have hsplit : ⟪(‖y‖ ^ (p - 2) + 1) • y - (‖x‖ ^ (p - 2) + 1) • x, y - x⟫ =
      ‖y - x‖ ^ 2 +
        (‖y‖ ^ (p - 2) * ‖y‖ ^ 2 - (‖y‖ ^ (p - 2) + ‖x‖ ^ (p - 2)) * ⟪x, y⟫ +
          ‖x‖ ^ (p - 2) * ‖x‖ ^ 2) := by
    simp only [add_smul, one_smul, inner_sub_left, inner_add_left, inner_sub_right,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real, real_inner_comm y x]; ring
  have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsum_nn : 0 ≤ ‖y‖ ^ (p - 2) + ‖x‖ ^ (p - 2) :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (Real.rpow_nonneg (norm_nonneg x) _)
  have hmono : 0 ≤ (‖y‖ ^ (p - 2) * ‖y‖ - ‖x‖ ^ (p - 2) * ‖x‖) * (‖y‖ - ‖x‖) := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · have hp_le : ‖x‖ ^ (p - 2) ≤ ‖y‖ ^ (p - 2) :=
        Real.rpow_le_rpow (norm_nonneg x) hxy (by linarith)
      exact mul_nonneg (sub_nonneg.mpr (mul_le_mul hp_le hxy (norm_nonneg x)
        (Real.rpow_nonneg (norm_nonneg y) _))) (sub_nonneg.mpr hxy)
    · have hp_le : ‖y‖ ^ (p - 2) ≤ ‖x‖ ^ (p - 2) :=
        Real.rpow_le_rpow (norm_nonneg y) hyx (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (mul_le_mul hp_le hyx (norm_nonneg y) (Real.rpow_nonneg (norm_nonneg x) _)))
        (sub_nonpos.mpr hyx)
  rw [hsplit, one_mul]
  nlinarith [show ‖y‖ ^ (p - 2) * ‖y‖ ^ 2 - (‖y‖ ^ (p - 2) + ‖x‖ ^ (p - 2)) * (‖x‖ * ‖y‖) +
      ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 =
      (‖y‖ ^ (p - 2) * ‖y‖ - ‖x‖ ^ (p - 2) * ‖x‖) * (‖y‖ - ‖x‖) by ring]

/-- Auxiliary vector `g_i(x) = U_i^T ∇F(x) - L_i ‖x‖^{p-2} U_i^T x` (line 1876). -/
noncomputable def pKernelAuxGrad {n N : ℕ} (P : BlockPartition n N) (F : Euc n → ℝ)
    (L : Fin N → ℝ) (p : ℝ) (x : Euc n) (i : Fin N) : Euc (P.blockDim i) :=
  P.proj i (gradient F x) - (L i * ‖x‖ ^ (p - 2)) • P.proj i x

/-- Scalar norm equation function for the `p`-norm kernel subproblem (line 1919):
`Φ(α) = (1 + α^{p-2})^2 (a α^2 - b) - (c - b)`. -/
noncomputable def pKernelPoly (p a b c α : ℝ) : ℝ :=
  (1 + α ^ (p - 2)) ^ 2 * (a * α ^ 2 - b) - (c - b)

lemma pKernelPoly_expand {p a b c α : ℝ} (hp : 2 < p) (hα : 0 ≤ α) :
    pKernelPoly p a b c α =
      a * α ^ (2 * (p - 1)) - b * α ^ (2 * (p - 2)) +
        2 * a * α ^ p - 2 * b * α ^ (p - 2) + a * α ^ 2 - c := by
  have h1 : α ^ (p - 2) * α ^ (p - 2) = α ^ (2 * (p - 2)) := by
    rw [← sq, ← Real.rpow_natCast (α ^ (p - 2)) 2, ← Real.rpow_mul hα]; congr 1; push_cast; ring
  have h2 : α ^ (p - 2) * α ^ 2 = α ^ p := by
    rcases eq_or_lt_of_le hα with rfl | hpos
    · rw [Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_natCast α 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
  have h3 : α ^ (2 * (p - 2)) * α ^ 2 = α ^ (2 * (p - 1)) := by
    rcases eq_or_lt_of_le hα with rfl | hpos
    · rw [Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_natCast α 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
  unfold pKernelPoly
  calc (1 + α ^ (p - 2)) ^ 2 * (a * α ^ 2 - b) - (c - b)
      = a * ((α ^ (p - 2) * α ^ (p - 2)) * α ^ 2) - b * (α ^ (p - 2) * α ^ (p - 2)) +
          2 * a * (α ^ (p - 2) * α ^ 2) - 2 * b * α ^ (p - 2) + a * α ^ 2 - c := by ring
    _ = a * α ^ (2 * (p - 1)) - b * α ^ (2 * (p - 2)) +
          2 * a * α ^ p - 2 * b * α ^ (p - 2) + a * α ^ 2 - c := by rw [h1, h2, h3]

/-- At `p = 4`, `pKernelPoly 4` reduces to the degree-6 polynomial `eq:pol4` (line 1931):
`a α^6 + (2a - b) α^4 + (a - 2b) α^2 - c`. -/
lemma pKernelPoly_four (a b c α : ℝ) :
    pKernelPoly 4 a b c α =
      a * α ^ 6 + (2 * a - b) * α ^ 4 + (a - 2 * b) * α ^ 2 - c := by
  unfold pKernelPoly
  rw [show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

/-- Existence and uniqueness of the nonnegative root `α ≥ 0` of `pKernelPoly p a b c α = 0`
for all `p > 2`, `a > 0`, `0 ≤ b ≤ c`, with `α > 0` iff `c > 0` and `α = 0` iff `c = 0`. -/
theorem existsUnique_root_pKernelPoly {p a b c : ℝ} (hp : 2 < p)
    (ha : 0 < a) (hb : 0 ≤ b) (hbc : b ≤ c) :
    ∃! α : ℝ, 0 ≤ α ∧ pKernelPoly p a b c α = 0 := by
  let α₀ : ℝ := Real.sqrt (b / a)
  let α₁ : ℝ := Real.sqrt (c / a)
  have hα₀_nn : 0 ≤ α₀ := Real.sqrt_nonneg _
  have hα₀_sq : a * α₀ ^ 2 = b := by
    rw [Real.sq_sqrt (div_nonneg hb ha.le), mul_div_cancel₀ _ ha.ne']
  have hα₁_sq : a * α₁ ^ 2 = c := by
    rw [Real.sq_sqrt (div_nonneg (hb.trans hbc) ha.le), mul_div_cancel₀ _ ha.ne']
  have hα₀_le : α₀ ≤ α₁ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hbc ha.le)
  have hcont : ContinuousOn (pKernelPoly p a b c) (Set.Icc α₀ α₁) := by
    have hrpow : ContinuousOn (fun t : ℝ ↦ t ^ (p - 2)) (Set.Icc α₀ α₁) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
    exact ((((continuousOn_const.add hrpow).pow 2).mul
      ((continuousOn_const.mul (continuousOn_id.pow 2)).sub continuousOn_const)).sub
      continuousOn_const)
  have hval0 : pKernelPoly p a b c α₀ ≤ 0 := by unfold pKernelPoly; rw [hα₀_sq]; linarith
  have hval1 : 0 ≤ pKernelPoly p a b c α₁ := by
    unfold pKernelPoly; rw [hα₁_sq]
    have hfac : 1 ≤ (1 + α₁ ^ (p - 2)) ^ 2 := by
      have hnn : 0 ≤ α₁ ^ (p - 2) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
      nlinarith
    nlinarith [sub_nonneg.mpr hbc]
  obtain ⟨α, ⟨hα_ge, _⟩, hα_root⟩ := intermediate_value_Icc hα₀_le hcont ⟨hval0, hval1⟩
  have hmono : StrictMonoOn (pKernelPoly p a b c) (Set.Ici α₀) := by
    intro s hs t ht hst
    have hs_nn : 0 ≤ s := hα₀_nn.trans hs
    have hpow_lt : s ^ (p - 2) < t ^ (p - 2) := Real.rpow_lt_rpow hs_nn hst (by linarith)
    have hs1 : 0 ≤ s ^ (p - 2) := Real.rpow_nonneg hs_nn _
    have hf1_lt : (1 + s ^ (p - 2)) ^ 2 < (1 + t ^ (p - 2)) ^ 2 := by nlinarith
    have hf2_lt : a * s ^ 2 - b < a * t ^ 2 - b := by
      have hsq : s ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst hs_nn two_ne_zero
      nlinarith
    have hf2_nn : 0 ≤ a * s ^ 2 - b := by
      have hsq : α₀ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hα₀_nn hs 2
      nlinarith [hα₀_sq]
    have hf1_pos : 0 < (1 + s ^ (p - 2)) ^ 2 := by nlinarith
    unfold pKernelPoly; nlinarith
  refine ⟨α, ⟨hα₀_nn.trans hα_ge, hα_root⟩, fun β ⟨hβ_nn, hβ_root⟩ ↦ ?_⟩
  have hβ_ge : α₀ ≤ β := by
    by_contra hlt; push Not at hlt
    have hsq : β ^ 2 < α₀ ^ 2 := pow_lt_pow_left₀ hlt hβ_nn two_ne_zero
    have hneg : a * β ^ 2 - b < 0 := by nlinarith [hα₀_sq]
    have hf1_pos : 0 < (1 + β ^ (p - 2)) ^ 2 := by
      have h1 : 0 ≤ β ^ (p - 2) := Real.rpow_nonneg hβ_nn _
      nlinarith
    have hprod_neg : (1 + β ^ (p - 2)) ^ 2 * (a * β ^ 2 - b) < 0 :=
      mul_neg_of_pos_of_neg hf1_pos hneg
    unfold pKernelPoly at hβ_root; linarith
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · exact absurd (hβ_root.trans hα_root.symm) (ne_of_lt (hmono hβ_ge hα_ge hlt))
  · rfl
  · exact absurd (hα_root.trans hβ_root.symm) (ne_of_lt (hmono hα_ge hβ_ge hgt))

/-- Specialization of `existsUnique_root_pKernelPoly` to `p = 4` (`eq:pol4`, lines 1931–1935):
unique positive root when `c > 0`, and unique root `α = 0` when `c = 0`. -/
theorem existsUnique_root_quarticPoly {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hbc : b ≤ c) :
    (∃! α : ℝ, 0 ≤ α ∧ a * α ^ 6 + (2 * a - b) * α ^ 4 + (a - 2 * b) * α ^ 2 - c = 0) ∧
    (0 < c → ∃! α : ℝ, 0 < α ∧
      a * α ^ 6 + (2 * a - b) * α ^ 4 + (a - 2 * b) * α ^ 2 - c = 0) ∧
    (c = 0 → ∀ α : ℝ, 0 ≤ α →
      a * α ^ 6 + (2 * a - b) * α ^ 4 + (a - 2 * b) * α ^ 2 - c = 0 → α = 0) := by
  have hbase := existsUnique_root_pKernelPoly (by norm_num : (2 : ℝ) < 4) ha hb hbc
  simp_rw [pKernelPoly_four] at hbase
  refine ⟨hbase, fun hc ↦ ?_, fun hc0 α hα hroot ↦ ?_⟩
  · rcases hbase with ⟨α, ⟨hα_nn, hα_eq⟩, huniq⟩
    have hα_pos : 0 < α := lt_of_le_of_ne hα_nn fun h0 ↦ by
      rw [← h0] at hα_eq; norm_num at hα_eq; linarith
    exact ⟨α, ⟨hα_pos, hα_eq⟩, fun β ⟨hβ_pos, hβ_eq⟩ ↦ huniq β ⟨hβ_pos.le, hβ_eq⟩⟩
  · have hb0 : b = 0 := le_antisymm (hc0 ▸ hbc) hb
    rw [hc0, hb0] at hroot
    have hfac : a * α ^ 2 * (α ^ 2 + 1) ^ 2 = 0 := by linarith
    have hα2 : α ^ 2 = 0 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left ha.ne'
      · exfalso; nlinarith [sq_nonneg α]
    exact sq_eq_zero_iff.mp hα2

/-- Exact closed-form characterization (`eq:24`, lines 1886–1926) of the RRCD subproblem for
`φ₁(x) = (1/p) ‖x‖^p + (1/2) ‖x‖^2` (`p > 2`): `d` minimizes the subproblem if and only if
`d = (L_i (1 + α^{p-2}))⁻¹ (-g_i(x) - L_i α^{p-2} U_i^T x)` where `α ≥ 0` is the unique root of
`pKernelPoly p a b c α = 0`. -/
theorem isRRCDSubproblemSol_pNormKernel_iff {n N : ℕ} (P : BlockPartition n N) (F : Euc n → ℝ)
    (L : Fin N → ℝ) {p : ℝ} (hp : 2 < p) (x : Euc n) (i : Fin N) (hLi : 0 < L i)
    (d : Euc (P.blockDim i)) :
    let g := pKernelAuxGrad P F L p x i
    let a := L i ^ 2
    let b := L i ^ 2 * ∑ j ∈ Finset.univ.erase i, ‖P.proj j x‖ ^ 2
    let c := ‖g - L i • P.proj i x‖ ^ 2 + b
    IsRRCDSubproblemSol P F (pNormKernel p) L x i d ↔
      ∃ α : ℝ, 0 ≤ α ∧ pKernelPoly p a b c α = 0 ∧
        d = (L i * (1 + α ^ (p - 2)))⁻¹ • (-g - (L i * α ^ (p - 2)) • P.proj i x) := by
  intro g a b c
  have hconv : P.IsConvexAlongCoord (pNormKernel p) :=
    P.isConvexAlongCoord_of_convexOn
      ((strongConvexOn_pNormKernel hp).convexOn (fun _ ↦ by positivity))
  have hgrad_p : ∀ z : Euc n, gradient (pNormKernel p) z = (‖z‖ ^ (p - 2) + 1) • z := fun z ↦
    (hasGradientAt_pNormKernel hp z).gradient
  have hnorm_decomp : ∀ v : Euc (P.blockDim i),
      ‖x + P.embed i v‖ ^ 2 =
        ‖P.proj i x + v‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖P.proj j x‖ ^ 2 := fun v ↦ by
    rw [P.norm_sq_eq_sum_proj, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [map_add, P.proj_embed_self]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_add, P.proj_embed_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [isRRCDSubproblemSol_iff_optimality hconv (differentiable_pNormKernel hp) hLi.le]
  have hopt_iff :
      (P.proj i (gradient F x) +
        L i • (P.proj i (gradient (pNormKernel p) (x + P.embed i d)) -
          P.proj i (gradient (pNormKernel p) x)) = 0) ↔
      (L i * (1 + ‖x + P.embed i d‖ ^ (p - 2))) • d =
        -g - (L i * ‖x + P.embed i d‖ ^ (p - 2)) • P.proj i x := by
    rw [hgrad_p (x + P.embed i d), hgrad_p x, map_smul, map_smul, map_add, P.proj_embed_self]
    constructor <;> intro h
    · have h1 : P.proj i (gradient F x) +
          L i • ((‖x + P.embed i d‖ ^ (p - 2) + 1) • (P.proj i x + d) -
            (‖x‖ ^ (p - 2) + 1) • P.proj i x) = 0 := h
      rw [show g = P.proj i (gradient F x) - (L i * ‖x‖ ^ (p - 2)) • P.proj i x from rfl,
        ← sub_eq_zero]
      calc (L i * (1 + ‖x + P.embed i d‖ ^ (p - 2))) • d -
            (-(P.proj i (gradient F x) - (L i * ‖x‖ ^ (p - 2)) • P.proj i x) -
              (L i * ‖x + P.embed i d‖ ^ (p - 2)) • P.proj i x)
          = P.proj i (gradient F x) +
              L i • ((‖x + P.embed i d‖ ^ (p - 2) + 1) • (P.proj i x + d) -
                (‖x‖ ^ (p - 2) + 1) • P.proj i x) := by module
        _ = 0 := h1
    · rw [show g = P.proj i (gradient F x) - (L i * ‖x‖ ^ (p - 2)) • P.proj i x from rfl] at h
      calc P.proj i (gradient F x) +
            L i • ((‖x + P.embed i d‖ ^ (p - 2) + 1) • (P.proj i x + d) -
              (‖x‖ ^ (p - 2) + 1) • P.proj i x)
          = (L i * (1 + ‖x + P.embed i d‖ ^ (p - 2))) • d -
              (-(P.proj i (gradient F x) - (L i * ‖x‖ ^ (p - 2)) • P.proj i x) -
                (L i * ‖x + P.embed i d‖ ^ (p - 2)) • P.proj i x) := by module
        _ = 0 := sub_eq_zero.mpr h
  rw [hopt_iff]
  constructor
  · intro heq
    let α := ‖x + P.embed i d‖
    have hα_nn : 0 ≤ α := norm_nonneg _
    have hden_pos : 0 < L i * (1 + α ^ (p - 2)) :=
      mul_pos hLi (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hα_nn _))
    have hd_eq : d = (L i * (1 + α ^ (p - 2)))⁻¹ • (-g - (L i * α ^ (p - 2)) • P.proj i x) := by
      rw [← heq, inv_smul_smul₀ hden_pos.ne']
    have hxd_eq : (L i * (1 + α ^ (p - 2))) • (P.proj i x + d) = L i • P.proj i x - g := by
      rw [smul_add, heq]; module
    have hnorm_xd : (L i * (1 + α ^ (p - 2))) ^ 2 * ‖P.proj i x + d‖ ^ 2 =
        ‖g - L i • P.proj i x‖ ^ 2 := by
      have h1 := congrArg (fun u ↦ ‖u‖ ^ 2) hxd_eq
      rw [norm_smul, Real.norm_of_nonneg hden_pos.le, mul_pow, norm_sub_rev] at h1
      exact h1
    have hroot : pKernelPoly p a b c α = 0 := by
      set s : ℝ := (L i * (1 + α ^ (p - 2))) ^ 2
      have hmul : s * ‖x + P.embed i d‖ ^ 2 =
          s * ‖P.proj i x + d‖ ^ 2 + s * ∑ j ∈ Finset.univ.erase i, ‖P.proj j x‖ ^ 2 := by
        rw [← mul_add, ← hnorm_decomp d]
      rw [hnorm_xd] at hmul
      have hs_eq : s = a * (1 + α ^ (p - 2)) ^ 2 := by dsimp only [s, a]; ring
      unfold pKernelPoly
      rw [hs_eq] at hmul
      dsimp only [a, b, c, α] at hmul ⊢
      linarith
    exact ⟨α, hα_nn, hroot, hd_eq⟩
  · rintro ⟨α, hα_nn, hroot, hd_eq⟩
    have hden_pos : 0 < L i * (1 + α ^ (p - 2)) :=
      mul_pos hLi (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hα_nn _))
    have hxd_eq : P.proj i x + d = (L i * (1 + α ^ (p - 2)))⁻¹ • (L i • P.proj i x - g) := by
      apply smul_right_injective (Euc (P.blockDim i)) hden_pos.ne'
      dsimp only
      rw [smul_add, hd_eq, smul_inv_smul₀ hden_pos.ne', smul_inv_smul₀ hden_pos.ne']
      module
    have hnorm_sq : ‖x + P.embed i d‖ ^ 2 = α ^ 2 := by
      rw [hnorm_decomp d, hxd_eq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), mul_pow, inv_pow, norm_sub_rev]
      unfold pKernelPoly at hroot
      have hfac_pos : 0 < (L i * (1 + α ^ (p - 2))) ^ 2 := sq_pos_of_pos hden_pos
      have hmul_eq : (L i * (1 + α ^ (p - 2))) ^ 2 *
          (((L i * (1 + α ^ (p - 2))) ^ 2)⁻¹ * ‖g - L i • P.proj i x‖ ^ 2 +
            ∑ j ∈ Finset.univ.erase i, ‖P.proj j x‖ ^ 2) =
          (L i * (1 + α ^ (p - 2))) ^ 2 * α ^ 2 := by
        rw [mul_add, mul_inv_cancel_left₀ hfac_pos.ne']
        dsimp only [a, b, c] at hroot
        linarith [show (L i * (1 + α ^ (p - 2))) ^ 2 = L i ^ 2 * (1 + α ^ (p - 2)) ^ 2 by ring]
      exact mul_left_cancel₀ hfac_pos.ne' hmul_eq
    have hα_eq : ‖x + P.embed i d‖ = α := by nlinarith [norm_nonneg (x + P.embed i d), hα_nn]
    rw [hα_eq, hd_eq, smul_inv_smul₀ hden_pos.ne']

/-- Complete existence, uniqueness, and closed-form solution of the RRCD subproblem for
`φ₁(x) = (1/p) ‖x‖^p + (1/2) ‖x‖^2` (`p > 2`). -/
theorem existsUnique_rrcdSubproblemSol_pNormKernel {n N : ℕ} (P : BlockPartition n N)
    (F : Euc n → ℝ) (L : Fin N → ℝ) {p : ℝ} (hp : 2 < p) (x : Euc n) (i : Fin N)
    (hLi : 0 < L i) :
    ∃! d : Euc (P.blockDim i), IsRRCDSubproblemSol P F (pNormKernel p) L x i d := by
  let g := pKernelAuxGrad P F L p x i
  let a := L i ^ 2
  let b := L i ^ 2 * ∑ j ∈ Finset.univ.erase i, ‖P.proj j x‖ ^ 2
  let c := ‖g - L i • P.proj i x‖ ^ 2 + b
  have ha : 0 < a := sq_pos_of_pos hLi
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbc : b ≤ c := le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨α, ⟨hα_nn, hα_root⟩, hα_uniq⟩ := existsUnique_root_pKernelPoly hp ha hb hbc
  refine ⟨(L i * (1 + α ^ (p - 2)))⁻¹ • (-g - (L i * α ^ (p - 2)) • P.proj i x), ?_, ?_⟩
  · exact (isRRCDSubproblemSol_pNormKernel_iff P F L hp x i hLi _).mpr ⟨α, hα_nn, hα_root, rfl⟩
  · intro d hd
    rcases (isRRCDSubproblemSol_pNormKernel_iff P F L hp x i hLi d).mp hd with
      ⟨β, hβ_nn, hβ_root, rfl⟩
    rw [hα_uniq β ⟨hβ_nn, hβ_root⟩]

/-! ### Part 3: Closed-form RRCD subproblem for quadratic kernel `φ₂(x) = (1/2) ⟪A x, x⟫` -/

/-- Quadratic reference kernel `φ₂(x) = (1/2) ⟪A x, x⟫` (lines 1865 & 1939). -/
noncomputable def quadKernel {n : ℕ} (A : Euc n →L[ℝ] Euc n) (x : Euc n) : ℝ :=
  (1 / 2 : ℝ) * ⟪A x, x⟫

lemma quadKernel_def {n : ℕ} (A : Euc n →L[ℝ] Euc n) (x : Euc n) :
    quadKernel A x = (1 / 2 : ℝ) * ⟪A x, x⟫ := rfl

/-- Gradient of `quadKernel A` for a symmetric operator `A`: `∇φ₂(x) = A x` (line 1939). -/
theorem hasGradientAt_quadKernel {n : ℕ} {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ u v : Euc n, ⟪A u, v⟫ = ⟪u, A v⟫) (x : Euc n) :
    HasGradientAt (quadKernel A) (A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL,
    show quadKernel A = fun z : Euc n ↦ (1 / 2 : ℝ) * ⟪A z, z⟫ from rfl]
  have hinner := HasFDerivAt.inner ℝ (A.hasFDerivAt (x := x)) (hasFDerivAt_id x)
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
  rw [hAsym v x, real_inner_comm v (A x)]
  ring

/-- Closed-form characterization of the scalar RRCD subproblem (`U_i = e_i`, lines 1939–1958)
for `φ₂(x) = (1/2) ⟪A x, x⟫` with symmetric `A` and positive diagonal entry
`A_{ii} = ⟪A e_i, e_i⟫ > 0`: `d* = (-e_i^T ∇F(x) / (L_i A_{ii})) • e_0`. -/
theorem isRRCDSubproblemSol_quadKernel_iff {n : ℕ} (F : Euc n → ℝ)
    {A : Euc n →L[ℝ] Euc n} (hAsym : ∀ u v : Euc n, ⟪A u, v⟫ = ⟪u, A v⟫)
    (L : Fin n → ℝ) (x : Euc n) (i : Fin n) (hLi : 0 < L i)
    (hAii : 0 < ⟪A (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫)
    (d : Euc ((BlockPartition.scalar n).blockDim i)) :
    IsRRCDSubproblemSol (BlockPartition.scalar n) F (quadKernel A) L x i d ↔
      d = WithLp.toLp 2 (fun _ : Fin 1 ↦
        -(gradient F x i) /
          (L i * ⟪A (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫)) := by
  let e : Euc n := EuclideanSpace.single i (1 : ℝ)
  let Aii : ℝ := ⟪A e, e⟫
  let z0 : Fin ((BlockPartition.scalar n).blockDim i) := (0 : Fin 1)
  have hfin1 : ∀ j : Fin ((BlockPartition.scalar n).blockDim i), j = z0 := fun j ↦
    Subsingleton.elim (α := Fin 1) j z0
  have he_apply : ∀ k : Fin n, e k = Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) k := fun _ ↦ rfl
  have hembed : ∀ v : Euc ((BlockPartition.scalar n).blockDim i),
      (BlockPartition.scalar n).embed i v = (v z0) • e := fun v ↦ by
    ext k
    by_cases hki : k = i
    · subst hki
      have h1 : (BlockPartition.scalar n).embed k v k = v z0 :=
        (BlockPartition.scalar n).embed_apply_equiv k v z0
      have h2 : ((v z0) • e) k = v z0 := by
        rw [PiLp.smul_apply, smul_eq_mul, he_apply, Pi.single_eq_same, mul_one]
      exact h1.trans h2.symm
    · have h1 : (BlockPartition.scalar n).embed i v k = 0 :=
        (BlockPartition.scalar n).embed_apply_equiv_ne hki v z0
      have h2 : ((v z0) • e) k = 0 := by
        rw [PiLp.smul_apply, smul_eq_mul, he_apply, Pi.single_eq_of_ne hki, mul_zero]
      exact h1.trans h2.symm
  have hinner1 : ∀ (u : Euc n) (v : Euc ((BlockPartition.scalar n).blockDim i)),
      ⟪(BlockPartition.scalar n).proj i u, v⟫ = u i * v z0 := fun u v ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single z0]
    · change v z0 * u i = u i * v z0; ring
    · intro j _ hj; exact absurd (hfin1 j) hj
    · intro h0; exact absurd (Finset.mem_univ z0) h0
  have hgradA : gradient (quadKernel A) x = A x := (hasGradientAt_quadKernel hAsym x).gradient
  have he_Ax : ⟪e, A x⟫ = A x i := by
    simpa [e] using EuclideanSpace.inner_single_left i (1 : ℝ) (A x)
  have hAx_e : ⟪A x, e⟫ = A x i := by rw [real_inner_comm, he_Ax]
  have hquad_exp : ∀ v : Euc ((BlockPartition.scalar n).blockDim i),
      F x + ⟪(BlockPartition.scalar n).proj i (gradient F x), v⟫ +
          L i * (BlockPartition.scalar n).coordBregman (quadKernel A) i x v =
        (F x - (gradient F x i) ^ 2 / (2 * L i * Aii)) +
          (L i * Aii / 2) * (v z0 + gradient F x i / (L i * Aii)) ^ 2 := fun v ↦ by
    rw [(BlockPartition.scalar n).coordBregman_def, quadKernel_def, quadKernel_def, hembed v,
      hgradA, hinner1, hinner1, map_add, map_smul, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hAsym e x, he_Ax, hAx_e]
    dsimp only [Aii]
    have hAii' : ⟪A e, e⟫ ≠ 0 := hAii.ne'
    field_simp [hLi.ne', hAii']; ring
  have hcoef_pos : 0 < L i * Aii / 2 := half_pos (mul_pos hLi hAii)
  let dStar : Euc ((BlockPartition.scalar n).blockDim i) :=
    WithLp.toLp 2 (fun _ : Fin 1 ↦ -(gradient F x i) / (L i * Aii))
  have hdStar0 : dStar z0 + gradient F x i / (L i * Aii) = 0 := by
    change -(gradient F x i) / (L i * Aii) + gradient F x i / (L i * Aii) = 0; ring
  constructor
  · intro hmin
    have hle : F x + ⟪(BlockPartition.scalar n).proj i (gradient F x), d⟫ +
          L i * (BlockPartition.scalar n).coordBregman (quadKernel A) i x d ≤
        F x + ⟪(BlockPartition.scalar n).proj i (gradient F x), dStar⟫ +
          L i * (BlockPartition.scalar n).coordBregman (quadKernel A) i x dStar :=
      hmin (Set.mem_univ dStar)
    rw [hquad_exp d, hquad_exp dStar, hdStar0, zero_pow two_ne_zero, mul_zero, add_zero] at hle
    have hsq0 : (d z0 + gradient F x i / (L i * Aii)) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    have hd0 : d z0 = -(gradient F x i) / (L i * Aii) := by linarith [sq_eq_zero_iff.mp hsq0]
    ext j
    rw [hfin1 j]; exact hd0
  · rintro rfl
    intro v _
    change F x + ⟪(BlockPartition.scalar n).proj i (gradient F x), dStar⟫ +
        L i * (BlockPartition.scalar n).coordBregman (quadKernel A) i x dStar ≤
      F x + ⟪(BlockPartition.scalar n).proj i (gradient F x), v⟫ +
        L i * (BlockPartition.scalar n).coordBregman (quadKernel A) i x v
    rw [hquad_exp dStar, hquad_exp v, hdStar0, zero_pow two_ne_zero, mul_zero, add_zero]
    linarith [mul_nonneg hcoef_pos.le (sq_nonneg (v z0 + gradient F x i / (L i * Aii)))]

/-- Existence and uniqueness of the scalar RRCD subproblem solution for `φ₂(x) = (1/2) ⟪A x, x⟫`
(lines 1939–1958). -/
theorem existsUnique_rrcdSubproblemSol_quadKernel {n : ℕ} (F : Euc n → ℝ)
    {A : Euc n →L[ℝ] Euc n} (hAsym : ∀ u v : Euc n, ⟪A u, v⟫ = ⟪u, A v⟫)
    (L : Fin n → ℝ) (x : Euc n) (i : Fin n) (hLi : 0 < L i)
    (hAii : 0 < ⟪A (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫) :
    ∃! d : Euc ((BlockPartition.scalar n).blockDim i),
      IsRRCDSubproblemSol (BlockPartition.scalar n) F (quadKernel A) L x i d := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦
      -(gradient F x i) /
        (L i * ⟪A (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫)),
    (isRRCDSubproblemSol_quadKernel_iff F hAsym L x i hLi hAii _).mpr rfl,
    fun d hd ↦ (isRRCDSubproblemSol_quadKernel_iff F hAsym L x i hLi hAii d).mp hd⟩

/-- Assumption 5 [A3] verification for `Optimization.quarticKernel` (`φ₁` with `p = 4`) on any
closed ball `closedBall 0 R` (`0 ≤ R`, line 1865), with explicit constant `H_i = 1 + 3 R^2`. -/
theorem hasBlockLipschitzGradOn_quarticKernel_closedBall {n N : ℕ} (P : BlockPartition n N)
    {R : ℝ} (hR : 0 ≤ R) :
    P.HasBlockLipschitzGradOn (Metric.closedBall (0 : Euc n) R)
      Optimization.quarticKernel (fun _ ↦ 1 + 3 * R ^ 2) := by
  have hdiff : Differentiable ℝ (Optimization.quarticKernel : Euc n → ℝ) := fun z ↦
    (Optimization.hasFDerivAt_quarticKernel z).differentiableAt
  have hgrad : ∀ z : Euc n, gradient Optimization.quarticKernel z = (1 + ‖z‖ ^ 2) • z := fun z ↦ by
    have hg : HasGradientAt (Optimization.quarticKernel : Euc n → ℝ)
        (Optimization.quarticKernelGrad z) z :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mpr (Optimization.hasFDerivAt_quarticKernel z)
    rw [hg.gradient, Optimization.quarticKernelGrad_def]
  refine ⟨fun _ ↦ by positivity, hdiff, fun i x h hx hxh ↦ ?_⟩
  set y := x + P.embed i h
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxh
  have hyx : y - x = P.embed i h := by simp only [y, add_sub_cancel_left]
  have hdiff_grad : gradient Optimization.quarticKernel y - gradient Optimization.quarticKernel x =
      (1 + ‖y‖ ^ 2) • (y - x) + (‖y‖ ^ 2 - ‖x‖ ^ 2) • x := by
    rw [hgrad y, hgrad x]; module
  have hnorm_sub : ‖gradient Optimization.quarticKernel y - gradient Optimization.quarticKernel x‖ ≤
      (1 + 3 * R ^ 2) * ‖h‖ := by
    have hsq_diff : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * R * ‖h‖ := by
      have habs : |‖y‖ - ‖x‖| ≤ ‖h‖ := by
        simpa [hyx, P.norm_embed i h] using abs_norm_sub_norm_le y x
      rw [show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
      have hsum : ‖y‖ + ‖x‖ ≤ 2 * R := by linarith
      calc |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) ≤ ‖h‖ * (2 * R) :=
            mul_le_mul habs hsum (add_nonneg (norm_nonneg y) (norm_nonneg x)) (norm_nonneg h)
        _ = 2 * R * ‖h‖ := by ring
    have hy2 : ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y]
    rw [hdiff_grad]
    calc ‖(1 + ‖y‖ ^ 2) • (y - x) + (‖y‖ ^ 2 - ‖x‖ ^ 2) • x‖
        ≤ ‖(1 + ‖y‖ ^ 2) • (y - x)‖ + ‖(‖y‖ ^ 2 - ‖x‖ ^ 2) • x‖ := norm_add_le _ _
      _ = (1 + ‖y‖ ^ 2) * ‖h‖ + |‖y‖ ^ 2 - ‖x‖ ^ 2| * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
            hyx, P.norm_embed i h]
      _ ≤ (1 + R ^ 2) * ‖h‖ + (2 * R * ‖h‖) * R := by
          have h1 : (1 + ‖y‖ ^ 2) * ‖h‖ ≤ (1 + R ^ 2) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
          have h2 : |‖y‖ ^ 2 - ‖x‖ ^ 2| * ‖x‖ ≤ (2 * R * ‖h‖) * R :=
            mul_le_mul hsq_diff hxR (norm_nonneg x) (by positivity)
          linarith
      _ = (1 + 3 * R ^ 2) * ‖h‖ := by ring
  exact (P.norm_proj_le i _).trans hnorm_sub

/-- Assumption 5 [A3] verification for `quadKernel A` (`φ₂`, symmetric `A`) globally on `ℝ^n`
(line 1865), with positive block constants `H_i = ‖A‖ + 1`. -/
theorem hasBlockLipschitzGradOn_quadKernel_univ {n N : ℕ} (P : BlockPartition n N)
    {A : Euc n →L[ℝ] Euc n} (hAsym : ∀ u v : Euc n, ⟪A u, v⟫ = ⟪u, A v⟫) :
    P.HasBlockLipschitzGradOn Set.univ (quadKernel A) (fun _ ↦ ‖A‖ + 1) := by
  refine ⟨fun _ ↦ by positivity, fun z ↦ (hasGradientAt_quadKernel hAsym z).differentiableAt,
    fun i x h _ _ ↦ ?_⟩
  rw [(hasGradientAt_quadKernel hAsym (x + P.embed i h)).gradient,
    (hasGradientAt_quadKernel hAsym x).gradient, map_add, add_sub_cancel_left]
  calc ‖P.proj i (A (P.embed i h))‖ ≤ ‖A (P.embed i h)‖ := P.norm_proj_le i _
    _ ≤ ‖A‖ * ‖P.embed i h‖ := A.le_opNorm _
    _ = ‖A‖ * ‖h‖ := by rw [P.norm_embed i h]
    _ ≤ (‖A‖ + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

end Papers.arxiv_2401_04640
