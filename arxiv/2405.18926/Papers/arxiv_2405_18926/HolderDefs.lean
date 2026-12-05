module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.LocalNorms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Third-Order Directional Derivative Vector and Local-Norm Hölder Smoothness Definitions

Third-order directional derivative vector `thirdDerivVec`, local-norm `p`-th order Hölder
smoothness (`p : ℕ`, `ν ∈ [0, 1]`), and restricted real-exponent smoothness (`q = p + ν ∈ [2, 4]`
with `p ∈ {2, 3}`) on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- **Third-order directional derivative vector**:
  - `Papers.arxiv_2405_18926.thirdDerivVec`,
    `Papers.arxiv_2405_18926.inner_thirdDerivVec`,
    `Papers.arxiv_2405_18926.thirdDerivVec_comm`,
    `Papers.arxiv_2405_18926.inner_thirdDerivVec_swap_right`,
    `Papers.arxiv_2405_18926.continuous_thirdDerivVec`,
    `Papers.arxiv_2405_18926.continuous_gradHessian_of_contDiff2`,
    `Papers.arxiv_2405_18926.hasDerivAt_gradHessian_line`.
- **Local-norm Hölder smoothness predicates**:
  - `Papers.arxiv_2405_18926.IsLocalHessianHolder`,
    `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmooth`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ`,
    `Papers.arxiv_2405_18926.isLocalHessianHolder_iff_abs_iteratedFDeriv_le`,
    `Papers.arxiv_2405_18926.isLocalThirdDerivHolder_iff_abs_iteratedFDeriv_le`,
    `Papers.arxiv_2405_18926.isLocalHolderSmooth_two`,
    `Papers.arxiv_2405_18926.isLocalHolderSmooth_three`,
    `Papers.arxiv_2405_18926.isLocalHolderSmooth_iff_forall_unit_localNorm`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Section 3.1 (Definition 1 `\label{def:holder}`, lines 307–313): `IsLocalHessianHolder`,
    `IsLocalThirdDerivHolder`, `IsLocalHolderSmooth`, `IsLocalHolderSmoothQ`.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Third-order directional derivative vector -/

section ThirdDerivVec

variable {d : ℕ}

/-- Third-order directional derivative vector `∇^3 f(x)[u, v] ∈ EuclideanSpace ℝ (Fin d)`
defined as `(fderiv ℝ (gradHessian f) x u) v`. -/
noncomputable def thirdDerivVec (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (gradHessian f) x u v

lemma thirdDerivVec_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x u v = fderiv ℝ (gradHessian f) x u v := by
  unfold thirdDerivVec; rfl

@[simp]
lemma thirdDerivVec_zero_left (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x 0 v = 0 := by simp [thirdDerivVec_def]

@[simp]
lemma thirdDerivVec_zero_right (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x u 0 = 0 := by simp [thirdDerivVec_def]

/-- Additivity of `thirdDerivVec` in the first direction argument. -/
theorem thirdDerivVec_add_left (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x (u₁ + u₂) v = thirdDerivVec f x u₁ v + thirdDerivVec f x u₂ v := by
  simp [thirdDerivVec_def]

/-- Additivity of `thirdDerivVec` in the second direction argument. -/
theorem thirdDerivVec_add_right (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x u (v₁ + v₂) = thirdDerivVec f x u v₁ + thirdDerivVec f x u v₂ := by
  simp [thirdDerivVec_def]

/-- Real scalar homogeneity of `thirdDerivVec` in the first direction argument. -/
theorem thirdDerivVec_smul_left (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x (c • u) v = c • thirdDerivVec f x u v := by
  simp [thirdDerivVec_def]

/-- Real scalar homogeneity of `thirdDerivVec` in the second direction argument. -/
theorem thirdDerivVec_smul_right (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x u (c • v) = c • thirdDerivVec f x u v := by
  simp [thirdDerivVec_def]

@[simp]
lemma thirdDerivVec_neg_left (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x (-u) v = -thirdDerivVec f x u v := by
  simp [thirdDerivVec_def]

@[simp]
lemma thirdDerivVec_neg_right (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x u (-v) = -thirdDerivVec f x u v := by
  simp [thirdDerivVec_def]

private noncomputable def dualSymmCLM (d : ℕ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
    |>.toContinuousLinearMap

private lemma gradHessian_eq_compL_fderiv2 (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradHessian f = fun z ↦
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))
        (dualSymmCLM d)) (fderiv ℝ (fderiv ℝ f) z) := by
  funext z; ext u : 1
  rw [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    fderiv_fderiv_eq_innerSL_comp_gradHessian f z, ContinuousLinearMap.comp_apply]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply _).symm

private lemma differentiableAt_gradHessian_of_contDiffAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 3 f x) :
    DifferentiableAt ℝ (gradHessian f) x := by
  have hf2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  let L := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) (dualSymmCLM d)
  have hcd : ContDiffAt ℝ 1 (gradHessian f) x := by
    rw [gradHessian_eq_compL_fderiv2]
    exact L.contDiff.contDiffAt.comp x hf2
  exact hcd.differentiableAt one_ne_zero

/-- Inner-product representation of `thirdDerivVec`: when `f` is `C^3` at `x`,
`⟪thirdDerivVec f x u v, w⟫_ℝ = iteratedFDeriv ℝ 3 f x ![u, v, w]`. -/
theorem inner_thirdDerivVec {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 3 f x)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    ⟪thirdDerivVec f x u v, w⟫_ℝ = iteratedFDeriv ℝ 3 f x ![u, v, w] := by
  have hdH : DifferentiableAt ℝ (gradHessian f) x :=
    differentiableAt_gradHessian_of_contDiffAt hf
  have h1 : HasFDerivAt (fun z ↦ ⟪gradHessian f z v, w⟫_ℝ)
      ((innerSL ℝ w).comp ((fderiv ℝ (gradHessian f) x).flip v)) x := by
    have happly : HasFDerivAt (fun z ↦ gradHessian f z v)
        ((fderiv ℝ (gradHessian f) x).flip v) x := by
      simpa using hdH.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have hcomp := (innerSL ℝ w).hasFDerivAt.comp x happly
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    change ⟪gradHessian f z v, w⟫_ℝ = ⟪w, gradHessian f z v⟫_ℝ
    exact real_inner_comm w (gradHessian f z v)
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x :=
    hf.differentiableAt_iteratedFDeriv (by norm_num)
  have h2 : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ 2 f z ![v, w])
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![v, w])
        |>.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) x)) x :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ ![v, w]).hasFDerivAt.comp x hd2.hasFDerivAt
  have heq : (fun z ↦ ⟪gradHessian f z v, w⟫_ℝ) = (fun z ↦ iteratedFDeriv ℝ 2 f z ![v, w]) := by
    ext z
    rw [inner_gradHessian_apply_left, iteratedFDeriv_two_apply]
    rfl
  rw [heq] at h1
  have hderiv := congr_arg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ T u) (h1.unique h2)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
    real_inner_comm] at hderiv
  simpa [thirdDerivVec_def, iteratedFDeriv_succ_apply_left, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one] using hderiv

/-- Symmetry of `thirdDerivVec` when `f` is `C^3` at `x`. -/
theorem thirdDerivVec_comm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 3 f x)
    (u v : EuclideanSpace ℝ (Fin d)) :
    thirdDerivVec f x u v = thirdDerivVec f x v u := by
  have hgrad_eq : gradient f = fun z ↦ dualSymmCLM d (fderiv ℝ f z) := rfl
  have hgrad_cd : ContDiffAt ℝ 2 (gradient f) x := by
    rw [hgrad_eq]
    exact (dualSymmCLM d).contDiff.contDiffAt.comp x (hf.fderiv_right (m := 2) (by norm_num))
  have hH : gradHessian f = fderiv ℝ (gradient f) := funext fun z ↦ gradHessian_def f z
  simpa only [thirdDerivVec_def, hH] using (hgrad_cd.isSymmSndFDerivAt (by simp)).eq u v

/-- Right symmetry of `thirdDerivVec` under the inner product when `f` is `C^3` at `x`:
`⟪thirdDerivVec f x u v, w⟫_ℝ = ⟪thirdDerivVec f x u w, v⟫_ℝ`. -/
theorem inner_thirdDerivVec_swap_right {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 3 f x)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    ⟪thirdDerivVec f x u v, w⟫_ℝ = ⟪thirdDerivVec f x u w, v⟫_ℝ := by
  have hdH : DifferentiableAt ℝ (gradHessian f) x :=
    differentiableAt_gradHessian_of_contDiffAt hf
  have hfd : ∀ a b : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun z ↦ ⟪gradHessian f z a, b⟫_ℝ)
        ((innerSL ℝ b).comp ((fderiv ℝ (gradHessian f) x).flip a)) x := by
    intro a b
    have happly : HasFDerivAt (fun z ↦ gradHessian f z a)
        ((fderiv ℝ (gradHessian f) x).flip a) x := by
      simpa using hdH.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
    have hcomp := (innerSL ℝ b).hasFDerivAt.comp x happly
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    change ⟪gradHessian f z a, b⟫_ℝ = ⟪b, gradHessian f z a⟫_ℝ
    exact real_inner_comm b (gradHessian f z a)
  have hev : (fun z ↦ ⟪gradHessian f z v, w⟫_ℝ) =ᶠ[nhds x]
      (fun z ↦ ⟪gradHessian f z w, v⟫_ℝ) := by
    filter_upwards [hf.eventually (by simp)] with z hz
    exact ((isSymmetric_gradHessian hz (by norm_num)).apply_clm v w).trans
      (real_inner_comm _ _)
  have hderiv := congr_arg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ T u)
    ((hfd v w).fderiv.symm.trans (hev.fderiv_eq.trans (hfd w v).fderiv))
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    innerSL_apply_apply, real_inner_comm, thirdDerivVec_def] using hderiv

/-- Continuity of `x ↦ thirdDerivVec f x u v` when `f` is `C^3`. -/
theorem continuous_thirdDerivVec {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 3 f)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x ↦ thirdDerivVec f x u v) := by
  have hf2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  let L := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) (dualSymmCLM d)
  have hH_cd : ContDiff ℝ 1 (gradHessian f) := by
    rw [gradHessian_eq_compL_fderiv2]
    exact L.contDiff.comp hf2
  exact ((hH_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
    continuous_const

/-- Directional derivative of `τ ↦ gradHessian f (x + τ • p) h` along a line for `C^3` `f`. -/
theorem hasDerivAt_gradHessian_line {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 3 f)
    (x p h : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ gradHessian f (x + τ • p) h)
      (thirdDerivVec f (x + t • p) p h) t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • p) p t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add x
  have hdH : DifferentiableAt ℝ (gradHessian f) (x + t • p) :=
    differentiableAt_gradHessian_of_contDiffAt hf.contDiffAt
  have hcomp : HasDerivAt (fun τ : ℝ ↦ gradHessian f (x + τ • p))
      ((fderiv ℝ (gradHessian f) (x + t • p)) p) t :=
    hdH.hasFDerivAt.comp_hasDerivAt t hline
  simpa [thirdDerivVec_def] using hcomp.clm_apply (hasDerivAt_const t h)


/-- Continuity of `gradHessian f` when `f` is `C^2`. -/
theorem continuous_gradHessian_of_contDiff2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContDiff ℝ 2 f) : Continuous (gradHessian f) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hc.fderiv_right (m := 1) (by norm_num)
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  let L := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) (dualSymmCLM d)
  rw [gradHessian_eq_compL_fderiv2]
  exact L.continuous.comp hf2


end ThirdDerivVec

/-! ### Local-norm Hölder smoothness predicates and log-convexity -/

section HolderDefs

variable {d : ℕ}

/-- Symmetry of local-norm difference `localNorm f x (y - x) = localNorm f x (x - y)`. -/
theorem localNorm_sub_comm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    localNorm f x (y - x) = localNorm f x (x - y) := by
  rw [← localNorm_neg, neg_sub]

/-- Second-order local-norm Hölder continuity (`p = 2`): `f` has symmetric positive-definite
Hessian everywhere, `ν ∈ [0, 1]`, `0 ≤ L`, and
`‖(∇^2 f(x) - ∇^2 f(y)) h‖_x^* ≤ L * ‖x - y‖_x ^ ν * ‖h‖_x` for all `x, y, h`. -/
def IsLocalHessianHolder (f : EuclideanSpace ℝ (Fin d) → ℝ) (ν L : ℝ) : Prop :=
  HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
    ∀ x y h : EuclideanSpace ℝ (Fin d),
      localDualNorm f x (gradHessian f x h - gradHessian f y h) ≤
        L * localNorm f x (x - y) ^ ν * localNorm f x h

lemma isLocalHessianHolder_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ν L : ℝ) :
    IsLocalHessianHolder f ν L =
      (HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y h : EuclideanSpace ℝ (Fin d),
          localDualNorm f x (gradHessian f x h - gradHessian f y h) ≤
            L * localNorm f x (x - y) ^ ν * localNorm f x h) := by
  unfold IsLocalHessianHolder; rfl

@[grind =]
lemma isLocalHessianHolder_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} :
    IsLocalHessianHolder f ν L ↔
      HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y h : EuclideanSpace ℝ (Fin d),
          localDualNorm f x (gradHessian f x h - gradHessian f y h) ≤
            L * localNorm f x (x - y) ^ ν * localNorm f x h := by
  rw [isLocalHessianHolder_def]

/-- `HasPosDefHessian` projection from `IsLocalHessianHolder`. -/
theorem IsLocalHessianHolder.hasPosDefHessian {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalHessianHolder f ν L) : HasPosDefHessian f := hf.1

/-- Membership `ν ∈ Icc 0 1` from `IsLocalHessianHolder`. -/
theorem IsLocalHessianHolder.nu_mem_Icc {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalHessianHolder f ν L) : ν ∈ Icc 0 1 := hf.2.1

/-- Nonnegativity `0 ≤ ν` from `IsLocalHessianHolder`. -/
theorem IsLocalHessianHolder.nu_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalHessianHolder f ν L) : 0 ≤ ν := hf.2.1.1

/-- Upper bound `ν ≤ 1` from `IsLocalHessianHolder`. -/
theorem IsLocalHessianHolder.nu_le_one {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalHessianHolder f ν L) : ν ≤ 1 := hf.2.1.2

/-- Nonnegativity `0 ≤ L` from `IsLocalHessianHolder`. -/
theorem IsLocalHessianHolder.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalHessianHolder f ν L) : 0 ≤ L := hf.2.2.1

/-- Operator-difference Hölder inequality from `IsLocalHessianHolder`. -/
theorem IsLocalHessianHolder.localDualNorm_sub_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalHessianHolder f ν L) (x y h : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (gradHessian f x h - gradHessian f y h) ≤
      L * localNorm f x (x - y) ^ ν * localNorm f x h :=
  hf.2.2.2 x y h

/-- Monotonicity of `IsLocalHessianHolder` in the Hölder constant `L`. -/
theorem IsLocalHessianHolder.mono {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L₁ L₂ : ℝ}
    (hf : IsLocalHessianHolder f ν L₁) (hL : L₁ ≤ L₂) : IsLocalHessianHolder f ν L₂ :=
  ⟨hf.hasPosDefHessian, hf.nu_mem_Icc, hf.nonneg.trans hL, fun x y h ↦
    (hf.localDualNorm_sub_le x y h).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (localNorm_nonneg f x (x - y)) ν))
        (localNorm_nonneg f x h)⟩

/-- Variational equivalence for `IsLocalHessianHolder` in terms of `iteratedFDeriv ℝ 2`. -/
theorem isLocalHessianHolder_iff_abs_iteratedFDeriv_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} :
    IsLocalHessianHolder f ν L ↔
      HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y h v : EuclideanSpace ℝ (Fin d),
          |iteratedFDeriv ℝ 2 f x ![h, v] - iteratedFDeriv ℝ 2 f y ![h, v]| ≤
            L * localNorm f x (x - y) ^ ν * localNorm f x h * localNorm f x v := by
  rw [isLocalHessianHolder_iff]
  refine and_congr_right fun hf ↦ and_congr_right fun _ ↦ and_congr_right fun hL ↦ ?_
  constructor
  · intro h x y h₁ v
    have heq : iteratedFDeriv ℝ 2 f x ![h₁, v] - iteratedFDeriv ℝ 2 f y ![h₁, v] =
        ⟪gradHessian f x h₁ - gradHessian f y h₁, v⟫_ℝ := by
      simp [iteratedFDeriv_two_apply, inner_gradHessian_apply_left, inner_sub_left]
    rw [heq]
    calc |⟪gradHessian f x h₁ - gradHessian f y h₁, v⟫_ℝ|
        ≤ localDualNorm f x (gradHessian f x h₁ - gradHessian f y h₁) * localNorm f x v :=
          hf.abs_inner_le_localDualNorm_mul_localNorm x _ v
      _ ≤ (L * localNorm f x (x - y) ^ ν * localNorm f x h₁) * localNorm f x v :=
          mul_le_mul_of_nonneg_right (h x y h₁) (localNorm_nonneg f x v)
  · intro h x y h₁
    have hB : 0 ≤ L * localNorm f x (x - y) ^ ν * localNorm f x h₁ :=
      mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (localNorm_nonneg f x (x - y)) ν))
        (localNorm_nonneg f x h₁)
    refine (hf.localDualNorm_le_iff_forall_inner_le x hB).mpr fun v hv ↦ ?_
    have heq : ⟪gradHessian f x h₁ - gradHessian f y h₁, v⟫_ℝ =
        iteratedFDeriv ℝ 2 f x ![h₁, v] - iteratedFDeriv ℝ 2 f y ![h₁, v] := by
      simp [iteratedFDeriv_two_apply, inner_gradHessian_apply_left, inner_sub_left]
    rw [heq]
    exact (h x y h₁ v).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hv hB)

/-- Third-order local-norm Hölder continuity (`p = 3`): `f` is `C^3`, has symmetric
positive-definite Hessian everywhere, `ν ∈ [0, 1]`, `0 ≤ L`, and
`‖(∇^3 f(x) - ∇^3 f(y))[h₁, h₂]‖_x^* ≤ L * ‖x - y‖_x ^ ν * ‖h₁‖_x * ‖h₂‖_x`. -/
def IsLocalThirdDerivHolder (f : EuclideanSpace ℝ (Fin d) → ℝ) (ν L : ℝ) : Prop :=
  ContDiff ℝ 3 f ∧ HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
    ∀ x y h₁ h₂ : EuclideanSpace ℝ (Fin d),
      localDualNorm f x (thirdDerivVec f x h₁ h₂ - thirdDerivVec f y h₁ h₂) ≤
        L * localNorm f x (x - y) ^ ν * localNorm f x h₁ * localNorm f x h₂

lemma isLocalThirdDerivHolder_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ν L : ℝ) :
    IsLocalThirdDerivHolder f ν L =
      (ContDiff ℝ 3 f ∧ HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y h₁ h₂ : EuclideanSpace ℝ (Fin d),
          localDualNorm f x (thirdDerivVec f x h₁ h₂ - thirdDerivVec f y h₁ h₂) ≤
            L * localNorm f x (x - y) ^ ν * localNorm f x h₁ * localNorm f x h₂) := by
  unfold IsLocalThirdDerivHolder; rfl

@[grind =]
lemma isLocalThirdDerivHolder_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} :
    IsLocalThirdDerivHolder f ν L ↔
      ContDiff ℝ 3 f ∧ HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y h₁ h₂ : EuclideanSpace ℝ (Fin d),
          localDualNorm f x (thirdDerivVec f x h₁ h₂ - thirdDerivVec f y h₁ h₂) ≤
            L * localNorm f x (x - y) ^ ν * localNorm f x h₁ * localNorm f x h₂ := by
  rw [isLocalThirdDerivHolder_def]

/-- `C^3` smoothness projection from `IsLocalThirdDerivHolder`. -/
theorem IsLocalThirdDerivHolder.contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L) : ContDiff ℝ 3 f := hf.1

/-- `HasPosDefHessian` projection from `IsLocalThirdDerivHolder`. -/
theorem IsLocalThirdDerivHolder.hasPosDefHessian {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L) : HasPosDefHessian f := hf.2.1

/-- Membership `ν ∈ Icc 0 1` from `IsLocalThirdDerivHolder`. -/
theorem IsLocalThirdDerivHolder.nu_mem_Icc {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L) : ν ∈ Icc 0 1 := hf.2.2.1

/-- Nonnegativity `0 ≤ ν` from `IsLocalThirdDerivHolder`. -/
theorem IsLocalThirdDerivHolder.nu_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L) : 0 ≤ ν := hf.2.2.1.1

/-- Upper bound `ν ≤ 1` from `IsLocalThirdDerivHolder`. -/
theorem IsLocalThirdDerivHolder.nu_le_one {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L) : ν ≤ 1 := hf.2.2.1.2

/-- Nonnegativity `0 ≤ L` from `IsLocalThirdDerivHolder`. -/
theorem IsLocalThirdDerivHolder.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L) : 0 ≤ L := hf.2.2.2.1

/-- Third-derivative difference Hölder inequality from `IsLocalThirdDerivHolder`. -/
theorem IsLocalThirdDerivHolder.localDualNorm_sub_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L) (x y h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (thirdDerivVec f x h₁ h₂ - thirdDerivVec f y h₁ h₂) ≤
      L * localNorm f x (x - y) ^ ν * localNorm f x h₁ * localNorm f x h₂ :=
  hf.2.2.2.2 x y h₁ h₂

/-- Monotonicity of `IsLocalThirdDerivHolder` in the Hölder constant `L`. -/
theorem IsLocalThirdDerivHolder.mono {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L₁ L₂ : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L₁) (hL : L₁ ≤ L₂) : IsLocalThirdDerivHolder f ν L₂ :=
  ⟨hf.contDiff, hf.hasPosDefHessian, hf.nu_mem_Icc, hf.nonneg.trans hL, fun x y h₁ h₂ ↦
    (hf.localDualNorm_sub_le x y h₁ h₂).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (localNorm_nonneg f x (x - y)) ν))
          (localNorm_nonneg f x h₁))
        (localNorm_nonneg f x h₂)⟩

/-- Variational equivalence for `IsLocalThirdDerivHolder` in terms of `iteratedFDeriv ℝ 3`. -/
theorem isLocalThirdDerivHolder_iff_abs_iteratedFDeriv_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} :
    IsLocalThirdDerivHolder f ν L ↔
      ContDiff ℝ 3 f ∧ HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y h₁ h₂ h₃ : EuclideanSpace ℝ (Fin d),
          |iteratedFDeriv ℝ 3 f x ![h₁, h₂, h₃] - iteratedFDeriv ℝ 3 f y ![h₁, h₂, h₃]| ≤
            L * localNorm f x (x - y) ^ ν *
              localNorm f x h₁ * localNorm f x h₂ * localNorm f x h₃ := by
  rw [isLocalThirdDerivHolder_iff]
  refine and_congr_right fun hcd ↦ and_congr_right fun hf ↦
    and_congr_right fun _ ↦ and_congr_right fun hL ↦ ?_
  constructor
  · intro h x y h₁ h₂ h₃
    rw [← inner_thirdDerivVec hcd.contDiffAt h₁ h₂ h₃,
      ← inner_thirdDerivVec hcd.contDiffAt h₁ h₂ h₃, ← inner_sub_left]
    calc |⟪thirdDerivVec f x h₁ h₂ - thirdDerivVec f y h₁ h₂, h₃⟫_ℝ|
        ≤ localDualNorm f x (thirdDerivVec f x h₁ h₂ - thirdDerivVec f y h₁ h₂) *
            localNorm f x h₃ := hf.abs_inner_le_localDualNorm_mul_localNorm x _ h₃
      _ ≤ (L * localNorm f x (x - y) ^ ν * localNorm f x h₁ * localNorm f x h₂) *
            localNorm f x h₃ :=
          mul_le_mul_of_nonneg_right (h x y h₁ h₂) (localNorm_nonneg f x h₃)
  · intro h x y h₁ h₂
    have hB : 0 ≤ L * localNorm f x (x - y) ^ ν * localNorm f x h₁ * localNorm f x h₂ :=
      mul_nonneg
        (mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (localNorm_nonneg f x (x - y)) ν))
          (localNorm_nonneg f x h₁))
        (localNorm_nonneg f x h₂)
    refine (hf.localDualNorm_le_iff_forall_inner_le x hB).mpr fun h₃ hh₃ ↦ ?_
    rw [inner_sub_left, inner_thirdDerivVec hcd.contDiffAt h₁ h₂ h₃,
      inner_thirdDerivVec hcd.contDiffAt h₁ h₂ h₃]
    exact (h x y h₁ h₂ h₃).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh₃ hB)

/-- Definition 1: local-norm $p$-th order Hölder smoothness of `f` (`p : ℕ`)
with exponent `ν ∈ [0, 1]` and constant `L ≥ 0`. -/
def IsLocalHolderSmooth (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (ν L : ℝ) : Prop :=
  ContDiff ℝ p f ∧ HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
    ∀ x y (v : Fin p → EuclideanSpace ℝ (Fin d)),
      |iteratedFDeriv ℝ p f x v - iteratedFDeriv ℝ p f y v| ≤
        L * localNorm f x (x - y) ^ ν * ∏ i : Fin p, localNorm f x (v i)

lemma isLocalHolderSmooth_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (ν L : ℝ) :
    IsLocalHolderSmooth f p ν L =
      (ContDiff ℝ p f ∧ HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y (v : Fin p → EuclideanSpace ℝ (Fin d)),
          |iteratedFDeriv ℝ p f x v - iteratedFDeriv ℝ p f y v| ≤
            L * localNorm f x (x - y) ^ ν * ∏ i : Fin p, localNorm f x (v i)) := by
  unfold IsLocalHolderSmooth; rfl

lemma isLocalHolderSmooth_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℕ} {ν L : ℝ} :
    IsLocalHolderSmooth f p ν L ↔
      ContDiff ℝ p f ∧ HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y (v : Fin p → EuclideanSpace ℝ (Fin d)),
          |iteratedFDeriv ℝ p f x v - iteratedFDeriv ℝ p f y v| ≤
            L * localNorm f x (x - y) ^ ν * ∏ i : Fin p, localNorm f x (v i) := by
  rw [isLocalHolderSmooth_def]

@[simp, grind =]
lemma isLocalHolderSmooth_two (f : EuclideanSpace ℝ (Fin d) → ℝ) (ν L : ℝ) :
    IsLocalHolderSmooth f 2 ν L ↔ IsLocalHessianHolder f ν L := by
  rw [isLocalHolderSmooth_def, isLocalHessianHolder_iff_abs_iteratedFDeriv_le]
  constructor
  · rintro ⟨_, hf, hν, hL, h⟩
    refine ⟨hf, hν, hL, fun x y h₁ v ↦ ?_⟩
    simpa [Fin.prod_univ_two, mul_assoc] using h x y ![h₁, v]
  · rintro ⟨hf, hν, hL, h⟩
    refine ⟨hf.contDiff, hf, hν, hL, fun x y v ↦ ?_⟩
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]
    simpa [Fin.prod_univ_two, mul_assoc] using h x y (v 0) (v 1)

@[simp, grind =]
lemma isLocalHolderSmooth_three (f : EuclideanSpace ℝ (Fin d) → ℝ) (ν L : ℝ) :
    IsLocalHolderSmooth f 3 ν L ↔ IsLocalThirdDerivHolder f ν L := by
  rw [isLocalHolderSmooth_def, isLocalThirdDerivHolder_iff_abs_iteratedFDeriv_le]
  constructor
  · rintro ⟨hcd, hf, hν, hL, h⟩
    refine ⟨hcd, hf, hν, hL, fun x y h₁ h₂ h₃ ↦ ?_⟩
    simpa [Fin.prod_univ_three, mul_assoc] using h x y ![h₁, h₂, h₃]
  · rintro ⟨hcd, hf, hν, hL, h⟩
    refine ⟨hcd, hf, hν, hL, fun x y v ↦ ?_⟩
    have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    rw [hv]
    simpa [Fin.prod_univ_three, mul_assoc] using h x y (v 0) (v 1) (v 2)

/-- Unit-ball variational characterization of `IsLocalHolderSmooth f p ν L`.
-/
theorem isLocalHolderSmooth_iff_forall_unit_localNorm
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℕ} {ν L : ℝ} :
    IsLocalHolderSmooth f p ν L ↔
      ContDiff ℝ p f ∧ HasPosDefHessian f ∧ ν ∈ Icc 0 1 ∧ 0 ≤ L ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), ∀ v : Fin p → EuclideanSpace ℝ (Fin d),
          (∀ i : Fin p, localNorm f x (v i) ≤ 1) →
            |iteratedFDeriv ℝ p f x v - iteratedFDeriv ℝ p f y v| ≤
              L * localNorm f x (x - y) ^ ν := by
  rw [isLocalHolderSmooth_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hf ↦
    and_congr_right fun _ ↦ and_congr_right fun hL ↦ ⟨fun h x y v hv ↦ ?_, fun h x y v ↦ ?_⟩
  · have hprod : ∏ i : Fin p, localNorm f x (v i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ localNorm_nonneg f x (v i)) fun i _ ↦ hv i
    have hfac : 0 ≤ L * localNorm f x (x - y) ^ ν :=
      mul_nonneg hL (Real.rpow_nonneg (localNorm_nonneg f x (x - y)) ν)
    exact (h x y v).trans (mul_le_of_le_one_right hfac hprod)
  · by_cases hzero : ∃ i : Fin p, v i = 0
    · obtain ⟨i, hi⟩ := hzero
      rw [(iteratedFDeriv ℝ p f x).map_coord_zero i hi,
        (iteratedFDeriv ℝ p f y).map_coord_zero i hi, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (localNorm_nonneg f x (x - y)) ν))
        (Finset.prod_nonneg fun j _ ↦ localNorm_nonneg f x (v j))
    · push Not at hzero
      let s : Fin p → ℝ := fun i ↦ localNorm f x (v i)
      have hs : ∀ i : Fin p, 0 < s i := fun i ↦ (hf.localNorm_pos_iff x).mpr (hzero i)
      let u : Fin p → EuclideanSpace ℝ (Fin d) := fun i ↦ (s i)⁻¹ • v i
      have hu : ∀ i : Fin p, localNorm f x (u i) ≤ 1 := fun i ↦ by
        dsimp only [u]
        rw [localNorm_smul, abs_of_pos (inv_pos.mpr (hs i))]
        exact (inv_mul_cancel₀ (hs i).ne').le
      have hv_eq : v = fun i ↦ s i • u i := by
        funext i
        simp only [u, smul_smul, mul_inv_cancel₀ (hs i).ne', one_smul]
      have hprod_nonneg : 0 ≤ ∏ i : Fin p, s i := Finset.prod_nonneg fun i _ ↦ (hs i).le
      conv_lhs =>
        rw [hv_eq, (iteratedFDeriv ℝ p f x).map_smul_univ s u,
          (iteratedFDeriv ℝ p f y).map_smul_univ s u]
      simp only [smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hprod_nonneg]
      calc (∏ i : Fin p, s i) * |iteratedFDeriv ℝ p f x u - iteratedFDeriv ℝ p f y u|
          ≤ (∏ i : Fin p, s i) * (L * localNorm f x (x - y) ^ ν) :=
            mul_le_mul_of_nonneg_left (h x y u hu) hprod_nonneg
        _ = L * localNorm f x (x - y) ^ ν * ∏ i : Fin p, localNorm f x (v i) := mul_comm _ _

/-- `C^p` smoothness projection from `IsLocalHolderSmooth`. -/
theorem IsLocalHolderSmooth.contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L : ℝ} (hf : IsLocalHolderSmooth f p ν L) : ContDiff ℝ p f := hf.1

/-- `HasPosDefHessian` projection from `IsLocalHolderSmooth`. -/
theorem IsLocalHolderSmooth.hasPosDefHessian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L : ℝ} (hf : IsLocalHolderSmooth f p ν L) : HasPosDefHessian f := hf.2.1

/-- Membership `ν ∈ Icc 0 1` from `IsLocalHolderSmooth`. -/
theorem IsLocalHolderSmooth.nu_mem_Icc {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L : ℝ} (hf : IsLocalHolderSmooth f p ν L) : ν ∈ Icc 0 1 := hf.2.2.1

/-- Nonnegativity `0 ≤ ν` from `IsLocalHolderSmooth`. -/
theorem IsLocalHolderSmooth.nu_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L : ℝ} (hf : IsLocalHolderSmooth f p ν L) : 0 ≤ ν := hf.2.2.1.1

/-- Upper bound `ν ≤ 1` from `IsLocalHolderSmooth`. -/
theorem IsLocalHolderSmooth.nu_le_one {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L : ℝ} (hf : IsLocalHolderSmooth f p ν L) : ν ≤ 1 := hf.2.2.1.2

/-- Nonnegativity `0 ≤ L` from `IsLocalHolderSmooth`. -/
theorem IsLocalHolderSmooth.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L : ℝ} (hf : IsLocalHolderSmooth f p ν L) : 0 ≤ L := hf.2.2.2.1

/-- Multilinear derivative difference Hölder inequality from `IsLocalHolderSmooth`. -/
theorem IsLocalHolderSmooth.abs_iteratedFDeriv_sub_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L : ℝ} (hf : IsLocalHolderSmooth f p ν L)
    (x y : EuclideanSpace ℝ (Fin d)) (v : Fin p → EuclideanSpace ℝ (Fin d)) :
    |iteratedFDeriv ℝ p f x v - iteratedFDeriv ℝ p f y v| ≤
      L * localNorm f x (x - y) ^ ν * ∏ i : Fin p, localNorm f x (v i) :=
  hf.2.2.2.2 x y v

/-- Monotonicity of `IsLocalHolderSmooth` in `L`. -/
theorem IsLocalHolderSmooth.mono {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L₁ L₂ : ℝ} (hf : IsLocalHolderSmooth f p ν L₁) (hL : L₁ ≤ L₂) :
    IsLocalHolderSmooth f p ν L₂ :=
  ⟨hf.contDiff, hf.hasPosDefHessian, hf.nu_mem_Icc, hf.nonneg.trans hL, fun x y v ↦
    (hf.2.2.2.2 x y v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (localNorm_nonneg f x (x - y)) ν))
      (Finset.prod_nonneg fun i _ ↦ localNorm_nonneg f x (v i))⟩

/-- Restricted real-exponent local-norm Hölder smoothness predicate (`q = p + ν ∈ [2, 4]` with
`p ∈ {2, 3}` and `L = M_q`). -/
def IsLocalHolderSmoothQ (f : EuclideanSpace ℝ (Fin d) → ℝ) (q L : ℝ) : Prop :=
  ∃ (p : ℕ) (ν : ℝ), (p = 2 ∨ p = 3) ∧ IsLocalHolderSmooth f p ν L ∧ q = (p : ℝ) + ν

lemma isLocalHolderSmoothQ_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (q L : ℝ) :
    IsLocalHolderSmoothQ f q L =
      (∃ (p : ℕ) (ν : ℝ), (p = 2 ∨ p = 3) ∧ IsLocalHolderSmooth f p ν L ∧ q = (p : ℝ) + ν) := by
  unfold IsLocalHolderSmoothQ; rfl

@[grind =]
lemma isLocalHolderSmoothQ_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {q L : ℝ} :
    IsLocalHolderSmoothQ f q L ↔
      ∃ (p : ℕ) (ν : ℝ), (p = 2 ∨ p = 3) ∧ IsLocalHolderSmooth f p ν L ∧ q = (p : ℝ) + ν := by
  rw [isLocalHolderSmoothQ_def]

/-- Packaging `IsLocalHessianHolder f ν L` as `IsLocalHolderSmoothQ f (2 + ν) L`. -/
theorem IsLocalHessianHolder.isLocalHolderSmoothQ {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalHessianHolder f ν L) : IsLocalHolderSmoothQ f (2 + ν) L :=
  ⟨2, ν, Or.inl rfl, (isLocalHolderSmooth_two f ν L).mpr hf, by norm_num⟩

/-- Packaging `IsLocalThirdDerivHolder f ν L` as `IsLocalHolderSmoothQ f (3 + ν) L`. -/
theorem IsLocalThirdDerivHolder.isLocalHolderSmoothQ {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ}
    (hf : IsLocalThirdDerivHolder f ν L) : IsLocalHolderSmoothQ f (3 + ν) L :=
  ⟨3, ν, Or.inr rfl, (isLocalHolderSmooth_three f ν L).mpr hf, by norm_num⟩

/-- Packaging `IsLocalHolderSmooth f p ν L` (for `p = 2 ∨ p = 3`) as
`IsLocalHolderSmoothQ f (p + ν) L`. -/
theorem IsLocalHolderSmooth.isLocalHolderSmoothQ {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L : ℝ} (hf : IsLocalHolderSmooth f p ν L) (hp : p = 2 ∨ p = 3) :
    IsLocalHolderSmoothQ f ((p : ℝ) + ν) L :=
  ⟨p, ν, hp, hf, rfl⟩

/-- `HasPosDefHessian` projection from `IsLocalHolderSmoothQ`. -/
theorem IsLocalHolderSmoothQ.hasPosDefHessian {f : EuclideanSpace ℝ (Fin d) → ℝ} {q L : ℝ}
    (hf : IsLocalHolderSmoothQ f q L) : HasPosDefHessian f := by
  obtain ⟨_, _, _, h, _⟩ := hf
  exact h.hasPosDefHessian

/-- Lower bound `2 ≤ q` from `IsLocalHolderSmoothQ f q L`. -/
theorem IsLocalHolderSmoothQ.q_ge_two {f : EuclideanSpace ℝ (Fin d) → ℝ} {q L : ℝ}
    (hf : IsLocalHolderSmoothQ f q L) : 2 ≤ q := by
  obtain ⟨p, ν, hp, h, rfl⟩ := hf
  have hν := h.nu_mem_Icc
  rcases hp with rfl | rfl <;> push_cast <;> linarith [hν.1]

/-- Upper bound `q ≤ 4` from `IsLocalHolderSmoothQ f q L`. -/
theorem IsLocalHolderSmoothQ.q_le_four {f : EuclideanSpace ℝ (Fin d) → ℝ} {q L : ℝ}
    (hf : IsLocalHolderSmoothQ f q L) : q ≤ 4 := by
  obtain ⟨p, ν, hp, h, rfl⟩ := hf
  have hν := h.nu_mem_Icc
  rcases hp with rfl | rfl <;> push_cast <;> linarith [hν.2]

/-- Membership `q ∈ Icc 2 4` from `IsLocalHolderSmoothQ f q L`. -/
theorem IsLocalHolderSmoothQ.q_mem_Icc {f : EuclideanSpace ℝ (Fin d) → ℝ} {q L : ℝ}
    (hf : IsLocalHolderSmoothQ f q L) : q ∈ Icc 2 4 :=
  ⟨hf.q_ge_two, hf.q_le_four⟩

/-- Nonnegativity `0 ≤ L` from `IsLocalHolderSmoothQ f q L`. -/
theorem IsLocalHolderSmoothQ.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {q L : ℝ}
    (hf : IsLocalHolderSmoothQ f q L) : 0 ≤ L := by
  obtain ⟨_, _, _, h, _⟩ := hf
  exact h.nonneg

/-- Monotonicity of `IsLocalHolderSmoothQ` in `L`. -/
theorem IsLocalHolderSmoothQ.mono {f : EuclideanSpace ℝ (Fin d) → ℝ} {q L₁ L₂ : ℝ}
    (hf : IsLocalHolderSmoothQ f q L₁) (hL : L₁ ≤ L₂) : IsLocalHolderSmoothQ f q L₂ := by
  obtain ⟨p, ν, hp, h, rfl⟩ := hf
  exact ⟨p, ν, hp, h.mono hL, rfl⟩

end HolderDefs

end Papers.arxiv_2405_18926
