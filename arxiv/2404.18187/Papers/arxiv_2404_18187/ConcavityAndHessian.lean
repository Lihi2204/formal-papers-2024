/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mohamed Abouelmaati, Sylvester
   Aboagye, Hina Tabassum, "Joint Spectrum Partitioning and Power Allocation for Energy
   Efficient Semi-Integrated Sensing and Communications", arXiv:2404.18187 (v1),
   https://arxiv.org/abs/2404.18187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18187.SystemModel
public import PaperLib.Analysis.Convex.PerspectiveConcave
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Hessian

/-!
# Hessian Analysis, Joint Concavity, and Continuity of Semi-ISaC Rates

Formalization of Section III.A of Abouelmaati, Aboagye, and Tabassum (`arXiv:2404.18187v1`) under
standard Lean axioms:

* `miHessian*`, `posSemidef_neg_miHessian`: Eq. (10) Hessian $H_{\mathcal{M}}$ and NSD proof.
* `hasFDerivAt_miFun`, `hessianMatrix_miFun_eq_miHessian`, `concaveOn_miFun_*`: concavity of
  `miFun` via `TauCeti.convexOn_of_hasFDerivAt_gradient`.
* `rateHessian*`, `concaveOn_rateFun_*`: repaired $H_{\mathcal{K}}$ and concavity.
* `printedRateHessian*`: Eq. (11) erratum (`Writeup.tex:242-248`, omitted bandwidth $W$).
* `posOrthant`, `concaveOn_*`, `continuousOn_*`: concavity and continuity on `posOrthant`.
-/

public section

namespace Papers.arxiv_2404_18187

open Filter Set Matrix Topology
open scoped Gradient InnerProductSpace

/-! ### 1. Hessian Matrix $H_{\mathcal{M}}$ and Negative Semidefiniteness -/

/-- Explicit $2 \times 2$ Hessian matrix of the cluttered mutual information $\mathcal{M}$. -/
noncomputable def miHessian (W a b c x q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(W * (a ^ 2 * x * q ^ 2 * c ^ 2 + 2 * a * x * q ^ 2 * b * c ^ 2 +
        2 * a * q ^ 3 * b ^ 2 * c + 2 * a ^ 2 * q ^ 3 * b * c) /
      (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2)),
     a * c * W * (2 * x ^ 2 * q * b * c + a * x ^ 2 * q * c +
        2 * x * q ^ 2 * b ^ 2 + 2 * a * x * q ^ 2 * b) /
      (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2);
     W * (2 * a * x * q ^ 2 * b ^ 2 * c + 2 * a ^ 2 * x * q ^ 2 * b * c +
        a ^ 2 * x ^ 2 * q * c ^ 2 + 2 * a * x ^ 2 * q * b * c ^ 2) /
      (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2),
     -(a * x ^ 2 * c * W * (2 * q * b ^ 2 + 2 * a * q * b + a * x * c + 2 * x * b * c) /
      (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2))]

/-- Definitional unfolding of `miHessian`. -/
lemma miHessian_def (W a b c x q : ℝ) :
    miHessian W a b c x q =
      !![-(W * (a ^ 2 * x * q ^ 2 * c ^ 2 + 2 * a * x * q ^ 2 * b * c ^ 2 +
            2 * a * q ^ 3 * b ^ 2 * c + 2 * a ^ 2 * q ^ 3 * b * c) /
          (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2)),
         a * c * W * (2 * x ^ 2 * q * b * c + a * x ^ 2 * q * c +
            2 * x * q ^ 2 * b ^ 2 + 2 * a * x * q ^ 2 * b) /
          (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2);
         W * (2 * a * x * q ^ 2 * b ^ 2 * c + 2 * a ^ 2 * x * q ^ 2 * b * c +
            a ^ 2 * x ^ 2 * q * c ^ 2 + 2 * a * x ^ 2 * q * b * c ^ 2) /
          (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2),
         -(a * x ^ 2 * c * W * (2 * q * b ^ 2 + 2 * a * q * b + a * x * c + 2 * x * b * c) /
          (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2))] := by rw [miHessian]

/-- Entry `(0, 0)` of `miHessian`. -/
@[simp, grind =] lemma miHessian_zero_zero (W a b c x q : ℝ) :
    miHessian W a b c x q 0 0 =
      -(W * (a ^ 2 * x * q ^ 2 * c ^ 2 + 2 * a * x * q ^ 2 * b * c ^ 2 +
          2 * a * q ^ 3 * b ^ 2 * c + 2 * a ^ 2 * q ^ 3 * b * c) /
        (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2)) := by
  rw [miHessian_def]; rfl

/-- Entry `(0, 1)` of `miHessian`. -/
@[simp, grind =] lemma miHessian_zero_one (W a b c x q : ℝ) :
    miHessian W a b c x q 0 1 =
      a * c * W * (2 * x ^ 2 * q * b * c + a * x ^ 2 * q * c +
          2 * x * q ^ 2 * b ^ 2 + 2 * a * x * q ^ 2 * b) /
        (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2) := by
  rw [miHessian_def]; rfl

/-- Entry `(1, 0)` of `miHessian`. -/
@[simp, grind =] lemma miHessian_one_zero (W a b c x q : ℝ) :
    miHessian W a b c x q 1 0 =
      W * (2 * a * x * q ^ 2 * b ^ 2 * c + 2 * a ^ 2 * x * q ^ 2 * b * c +
          a ^ 2 * x ^ 2 * q * c ^ 2 + 2 * a * x ^ 2 * q * b * c ^ 2) /
        (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2) := by
  rw [miHessian_def]; rfl

/-- Entry `(1, 1)` of `miHessian`. -/
@[simp, grind =] lemma miHessian_one_one (W a b c x q : ℝ) :
    miHessian W a b c x q 1 1 =
      -(a * x ^ 2 * c * W * (2 * q * b ^ 2 + 2 * a * q * b + a * x * c + 2 * x * b * c) /
        (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2)) := by
  rw [miHessian_def]; rfl

/-- Symmetry of `miHessian`. -/
theorem miHessian_isSymm (W a b c x q : ℝ) : (miHessian W a b c x q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [miHessian_zero_one, miHessian_one_zero] <;> ring

/-- Hermitian property of the real symmetric matrix `miHessian`. -/
theorem miHessian_isHermitian (W a b c x q : ℝ) : (miHessian W a b c x q).IsHermitian :=
  miHessian_isSymm W a b c x q

/-- Strict negativity of the first leading principal minor of `miHessian`. -/
theorem miHessian_first_minor_neg {W a b c x q : ℝ} (hW : 0 < W) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 < x) (hq : 0 < q) : miHessian W a b c x q 0 0 < 0 := by
  rw [miHessian_zero_zero, neg_lt_zero]
  have hlog := Real.log_pos one_lt_two; have h1 : 0 < x * c + a * q + q * b := (by positivity)
  have h2 : 0 < x * c + q * b := (by positivity); positivity

/-- Strict negativity of the `(1, 1)` entry of `miHessian` under positive parameters. -/
theorem miHessian_one_one_neg {W a b c x q : ℝ} (hW : 0 < W) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 < x) (hq : 0 ≤ q) : miHessian W a b c x q 1 1 < 0 := by
  rw [miHessian_one_one, neg_lt_zero]
  have hlog := Real.log_pos one_lt_two; have h1 : 0 < x * c + a * q + q * b := (by positivity)
  have h2 : 0 < x * c + q * b := (by positivity); positivity

/-- Vanishing of the determinant of `miHessian`. -/
theorem miHessian_det_eq_zero (W a b c x q : ℝ) : (miHessian W a b c x q).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [miHessian_zero_zero, miHessian_one_one, miHessian_zero_one, miHessian_one_zero]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  by_cases h1 : x * c + a * q + q * b = 0
  · simp [h1]
  · by_cases h2 : x * c + q * b = 0 <;> [simp [h2]; (field_simp [h1, h2, hlog]; ring)]

/-- Rank-one quadratic form factorization of `miHessian`. -/
theorem dotProduct_miHessian_mulVec (W a b c x q : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (miHessian W a b c x q *ᵥ v) =
      -(W * a * c * ((a + 2 * b) * x * c + 2 * b * (a + b) * q) /
          (Real.log 2 * (x * c + a * q + q * b) ^ 2 * (x * c + q * b) ^ 2)) *
        (q * v 0 - x * v 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, miHessian_zero_zero,
    miHessian_zero_one, miHessian_one_zero, miHessian_one_one]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  by_cases h1 : x * c + a * q + q * b = 0
  · simp [h1]
  · by_cases h2 : x * c + q * b = 0 <;> [simp [h2]; (field_simp [h1, h2, hlog]; ring)]

/-- Negative semidefiniteness of `miHessian` (`(-miHessian).PosSemidef`). -/
theorem posSemidef_neg_miHessian {W a b c x q : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hq : 0 ≤ q) : (-miHessian W a b c x q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (miHessian_isHermitian W a b c x q).neg fun v ↦ ?_
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, dotProduct_miHessian_mulVec, neg_mul,
    neg_neg]
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le; positivity

/-! ### 2. Derivatives and Hessian Identification of `miFun` -/

private noncomputable def miGradFst (W a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  W * Real.logb 2 (1 + a * p.2 / (b * p.2 + c * p.1)) -
    W * a * c * p.1 * p.2 /
      ((p.1 * c + a * p.2 + p.2 * b) * (p.1 * c + p.2 * b) * Real.log 2)

private noncomputable def miGradSnd (W a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  W * a * c * p.1 ^ 2 /
    ((p.1 * c + a * p.2 + p.2 * b) * (p.1 * c + p.2 * b) * Real.log 2)

private noncomputable def eucProjCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) (p := (2 : ENNReal)) (fun _ : Fin 2 ↦ ℝ) i

private lemma eucProjCLM_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    eucProjCLM i v = v.ofLp i := rfl

private noncomputable def eucPairCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (eucProjCLM 0).prod (eucProjCLM 1)

private lemma eucPairCLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    eucPairCLM v = (v.ofLp 0, v.ofLp 1) := rfl

private noncomputable abbrev fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
private noncomputable abbrev sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
private lemma fd_fst (p : ℝ × ℝ) : HasFDerivAt Prod.fst fstCLM p := hasFDerivAt_fst
private lemma fd_snd (p : ℝ × ℝ) : HasFDerivAt Prod.snd sndCLM p := hasFDerivAt_snd

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x := by
    convert (hasDerivAt_inv hgx).comp_hasFDerivAt x hg using 1; ext v; simp
  convert hf.fun_mul hinv using 1 <;> ext _ <;> simp [div_eq_mul_inv]; ring

private lemma mi_arg_eq {a b c x q : ℝ} (hden : x * c + q * b ≠ 0) :
    1 + a * q / (b * q + c * x) = (x * c + a * q + q * b) / (x * c + q * b) := by
  rw [show b * q + c * x = x * c + q * b by ring, one_add_div hden]; ring_nf

private lemma hasFDerivAt_miLog {a b c : ℝ} {p : ℝ × ℝ}
    (hden : p.1 * c + p.2 * b ≠ 0) (hnum : p.1 * c + a * p.2 + p.2 * b ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log (1 + a * q.2 / (b * q.2 + c * q.1)))
      ((1 + a * p.2 / (b * p.2 + c * p.1))⁻¹ •
        ((((b * p.2 + c * p.1)⁻¹ * a - a * p.2 / (b * p.2 + c * p.1) ^ 2 * b) • sndCLM) -
          ((a * p.2 / (b * p.2 + c * p.1) ^ 2 * c) • fstCLM))) p := by
  have hden' : b * p.2 + c * p.1 ≠ 0 := by convert hden using 1; ring
  refine (((hasFDerivAt_fun_div ((fd_snd p).const_mul a) (((fd_snd p).const_mul b).fun_add
    ((fd_fst p).const_mul c)) hden').const_add 1).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)).log
    (by rw [mi_arg_eq hden]; exact div_ne_zero hnum hden)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

private lemma hasFDerivAt_miDen (a b c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 * c + a * q.2 + q.2 * b) * (q.1 * c + q.2 * b) * Real.log 2)
      ((Real.log 2) • ((p.1 * c + p.2 * b) • (c • fstCLM + a • sndCLM + b • sndCLM) +
        (p.1 * c + a * p.2 + p.2 * b) • (c • fstCLM + b • sndCLM))) p := by
  refine ((((fd_fst p).mul_const c).fun_add ((fd_snd p).const_mul a) |>.fun_add
    ((fd_snd p).mul_const b)).fun_mul (((fd_fst p).mul_const c).fun_add
    ((fd_snd p).mul_const b))).mul_const (Real.log 2) |>.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]; ring

private lemma hasFDerivAt_miFun_of_ne (W a b c : ℝ) {p : ℝ × ℝ}
    (hden : p.1 * c + p.2 * b ≠ 0) (hnum : p.1 * c + a * p.2 + p.2 * b ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ miFun W a b c q.1 q.2)
      ((miGradFst W a b c p) • fstCLM + (miGradSnd W a b c p) • sndCLM) p := by
  have hprod := ((fd_fst p).fun_mul (hasFDerivAt_miLog hden hnum)).const_mul W
    |>.mul_const (Real.log 2)⁻¹
  rw [show (fun q : ℝ × ℝ ↦ W * (q.1 * Real.log (1 + a * q.2 / (b * q.2 + c * q.1))) *
      (Real.log 2)⁻¹) = fun q ↦ miFun W a b c q.1 q.2 by
    ext q; simp only [miFun_apply, Real.logb, div_eq_mul_inv]; ring] at hprod
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, miGradFst, miGradSnd, Real.logb]
  rw [mi_arg_eq hden, show b * p.2 + c * p.1 = p.1 * c + p.2 * b by ring]
  field_simp [hden, hnum, hlog2]; ring

private lemma hasFDerivAt_miGradFst_of_ne (W a b c : ℝ) {p : ℝ × ℝ}
    (hden : p.1 * c + p.2 * b ≠ 0) (hnum : p.1 * c + a * p.2 + p.2 * b ≠ 0) :
    HasFDerivAt (miGradFst W a b c)
      ((miHessian W a b c p.1 p.2 0 0) • fstCLM +
        (miHessian W a b c p.1 p.2 0 1) • sndCLM) p := by
  have hnum2 : HasFDerivAt (fun q : ℝ × ℝ ↦ W * a * c * q.1 * q.2)
      ((W * a * c) • (p.1 • sndCLM + p.2 • fstCLM)) p := by
    convert ((fd_fst p).fun_mul (fd_snd p)).const_mul (W * a * c) using 1; ext q; ring
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsub := (((hasFDerivAt_miLog hden hnum).mul_const (Real.log 2)⁻¹).const_mul W).sub
    (hasFDerivAt_fun_div hnum2 (hasFDerivAt_miDen a b c p)
      (mul_ne_zero (mul_ne_zero hnum hden) hlog2))
  rw [show ((fun q : ℝ × ℝ ↦
        W * (Real.log (1 + a * q.2 / (b * q.2 + c * q.1)) * (Real.log 2)⁻¹)) -
      fun q : ℝ × ℝ ↦ W * a * c * q.1 * q.2 /
        ((q.1 * c + a * q.2 + q.2 * b) * (q.1 * c + q.2 * b) * Real.log 2)) =
      miGradFst W a b c by ext q; simp [miGradFst, Real.logb, div_eq_mul_inv]] at hsub
  refine hsub.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, miHessian_zero_zero, miHessian_zero_one]
  rw [mi_arg_eq hden, show b * p.2 + c * p.1 = p.1 * c + p.2 * b by ring]
  field_simp [hden, hnum, hlog2]; ring

private lemma hasFDerivAt_miGradSnd_of_ne (W a b c : ℝ) {p : ℝ × ℝ}
    (hden : p.1 * c + p.2 * b ≠ 0) (hnum : p.1 * c + a * p.2 + p.2 * b ≠ 0) :
    HasFDerivAt (miGradSnd W a b c)
      ((miHessian W a b c p.1 p.2 1 0) • fstCLM +
        (miHessian W a b c p.1 p.2 1 1) • sndCLM) p := by
  have hnum2 : HasFDerivAt (fun q : ℝ × ℝ ↦ W * a * c * q.1 ^ 2)
      ((W * a * c) • ((2 * p.1 ^ (2 - 1)) • fstCLM)) p := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using ((fd_fst p).pow 2).const_mul (W * a * c)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine (hasFDerivAt_fun_div hnum2 (hasFDerivAt_miDen a b c p)
    (mul_ne_zero (mul_ne_zero hnum hden) hlog2) :
    HasFDerivAt (miGradSnd W a b c) _ p).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, miHessian_one_zero, miHessian_one_one]
  field_simp [hden, hnum, hlog2]; ring

/-- Fréchet differentiability of `miFun` on `{0 < p.1 ∧ 0 ≤ p.2}` for `0 ≤ a, b`, `0 < c`. -/
theorem hasFDerivAt_miFun (W : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    {p : ℝ × ℝ} (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ miFun W a b c q.1 q.2)
      ((W * Real.logb 2 (1 + a * p.2 / (b * p.2 + c * p.1)) -
          W * a * c * p.1 * p.2 /
            ((p.1 * c + a * p.2 + p.2 * b) * (p.1 * c + p.2 * b) * Real.log 2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (W * a * c * p.1 ^ 2 /
            ((p.1 * c + a * p.2 + p.2 * b) * (p.1 * c + p.2 * b) * Real.log 2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hasFDerivAt_miFun_of_ne W a b c (by positivity) (by positivity)

private lemma hasFDerivAt_grad_miFun_euc (W a b c : ℝ) {u : EuclideanSpace ℝ (Fin 2)}
    (hden : u 0 * c + u 1 * b ≠ 0) (hnum : u 0 * c + a * u 1 + u 1 * b ≠ 0) :
    HasFDerivAt (∇ fun w : EuclideanSpace ℝ (Fin 2) ↦ miFun W a b c (w 0) (w 1))
      (Matrix.toEuclideanLin (miHessian W a b c (u 0) (u 1))).toContinuousLinearMap u := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ miFun W a b c (w 0) (w 1)
  have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 2) |
      w 0 * c + w 1 * b ≠ 0 ∧ w 0 * c + a * w 1 + w 1 * b ≠ 0} :=
    (isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop))
  let psi : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun w i ↦
    if i = 0 then miGradFst W a b c (w 0, w 1) else miGradSnd W a b c (w 0, w 1)
  have hev : ∇ φ =ᶠ[𝓝 u] fun w ↦ WithLp.toLp 2 (psi w) := by
    refine (hU_open.eventually_mem ⟨hden, hnum⟩).mono fun w hw ↦ ?_
    have hfd := (hasFDerivAt_miFun_of_ne W a b c (p := (w 0, w 1)) hw.1 hw.2).comp w
      eucPairCLM.hasFDerivAt
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2
      (hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)))
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [psi, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', eucPairCLM_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
  have hpi : HasFDerivAt psi (ContinuousLinearMap.pi fun i ↦ if i = 0 then
      (miHessian W a b c (u 0) (u 1) 0 0) • eucProjCLM 0 +
        (miHessian W a b c (u 0) (u 1) 0 1) • eucProjCLM 1
    else (miHessian W a b c (u 0) (u 1) 1 0) • eucProjCLM 0 +
        (miHessian W a b c (u 0) (u 1) 1 1) • eucProjCLM 1) u := by
    refine hasFDerivAt_pi.2 fun i ↦ ?_; fin_cases i
    · exact ((hasFDerivAt_miGradFst_of_ne W a b c hden hnum).comp u
        eucPairCLM.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [eucPairCLM_apply, eucProjCLM_apply])
    · exact ((hasFDerivAt_miGradSnd_of_ne W a b c hden hnum).comp u
        eucPairCLM.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [eucPairCLM_apply, eucProjCLM_apply])
  have hcle (f : Fin 2 → ℝ) (i : Fin 2) :
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm :
        (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) f).ofLp i = f i := rfl
  refine (((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (p := (2 : ENNReal)) (psi u)).comp u
    hpi).congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; rw [ContinuousLinearMap.comp_apply, hcle]
  change _ = (miHessian W a b c (u 0) (u 1) *ᵥ v.ofLp) i
  fin_cases i <;> simp [ContinuousLinearMap.pi_apply, eucProjCLM_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Identification of `Optimization.hessianMatrix` of `miFun` with `miHessian`. -/
theorem hessianMatrix_miFun_eq_miHessian (W : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) {u : EuclideanSpace ℝ (Fin 2)} (hu₀ : 0 < u 0) (hu₁ : 0 ≤ u 1) :
    Optimization.hessianMatrix (fun w : EuclideanSpace ℝ (Fin 2) ↦ miFun W a b c (w 0) (w 1)) u =
      miHessian W a b c (u 0) (u 1) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ miFun W a b c (w 0) (w 1)
  have hgrad := hasFDerivAt_grad_miFun_euc W a b c (u := u) (by positivity) (by positivity)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ φ) u := by
    rw [show fderiv ℝ φ =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap ∘ ∇ φ by
      ext w v; simp [gradient]]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
      |>.hasFDerivAt.comp u hgrad).differentiableAt
  ext j k; rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j k, hgrad.fderiv]
  change (miHessian W a b c (u 0) (u 1) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = _
  have hsymm := miHessian_isSymm W a b c (u 0) (u 1)
  fin_cases j <;> fin_cases k <;> simp [Matrix.mulVec, dotProduct, hsymm.apply]

/-- Continuity of `miFun` on `{0 < p.1 ∧ 0 ≤ p.2}` when `0 ≤ a`, `0 ≤ b`, and `0 < c`. -/
theorem continuousOn_miFun (W : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ miFun W a b c p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} :=
  fun _ hp ↦ (hasFDerivAt_miFun W ha hb hc hp.1 hp.2).continuousAt.continuousWithinAt

/-! ### 3. Joint Concavity of `miFun` via `TauCeti.convexOn_of_hasFDerivAt_gradient` -/

private lemma concaveOn_miFun_pos_of_c_pos {W a b c : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} (fun p ↦ miFun W a b c p.1 p.2) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := (fun q : ℝ × ℝ ↦ miFun W a b c q.1 q.2) ∘ eucPairCLM
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := -φ
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0 < u 0 ∧ 0 < u 1}
  have hs_conv : Convex ℝ s := ((convex_Ioi 0).linear_preimage (eucProjCLM 0).toLinearMap).inter
    ((convex_Ioi 0).linear_preimage (eucProjCLM 1).toLinearMap)
  have hs_open : IsOpen s := (isOpen_Ioi.preimage (eucProjCLM 0).continuous).inter
    (isOpen_Ioi.preimage (eucProjCLM 1).continuous)
  have hF_diff : ∀ u ∈ s, DifferentiableAt ℝ F u := fun u hu ↦
    ((hasFDerivAt_miFun W ha hb hc (p := (u 0, u 1)) hu.1 hu.2.le).comp u
      eucPairCLM.hasFDerivAt).neg.differentiableAt
  let H : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun u ↦
    (Matrix.toEuclideanLin (-miHessian W a b c (u 0) (u 1))).toContinuousLinearMap
  have hH_ofLp : ∀ (u v : EuclideanSpace ℝ (Fin 2)),
      (H u v).ofLp = (-miHessian W a b c (u 0) (u 1)) *ᵥ v.ofLp := fun _ _ ↦ rfl
  have hH : ∀ u ∈ s, HasFDerivAt (∇ F) (H u) u := fun u hu ↦ by
    have ⟨hu₀, hu₁⟩ := hu
    have hgrad := hasFDerivAt_grad_miFun_euc W a b c (u := u) (by positivity) (by positivity)
    refine (by ext v i; simp [H] :
        -(Matrix.toEuclideanLin (miHessian W a b c (u 0) (u 1))).toContinuousLinearMap =
          H u) ▸ hgrad.neg.congr_of_eventuallyEq
      ((hs_open.eventually_mem hu).mono fun w _ ↦ by
        simp only [gradient, F, fderiv_neg, Pi.neg_apply, map_neg]; rfl)
  have hpos : ∀ u ∈ s, ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ inner ℝ (H u v) v := fun u hu v ↦ by
    have hdot := (posSemidef_neg_miHessian hW ha hb hc.le hu.1.le hu.2.le)
      |>.dotProduct_mulVec_nonneg (WithLp.ofLp v)
    rw [star_trivial] at hdot
    rw [PiLp.inner_apply, Fin.sum_univ_two, hH_ofLp]; simp only [RCLike.inner_apply, conj_trivial]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hdot ⊢; linarith
  have hconv := TauCeti.convexOn_of_hasFDerivAt_gradient hs_conv hs_open hF_diff hH hpos
  let fromPairL : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
      ({ toFun := fun p i ↦ if i = 0 then p.1 else p.2
         map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
         map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } :
        (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
  exact (((hconv.comp_linearMap fromPairL).subset (fun _ hp ↦ hp)
    ((convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)))).neg).congr fun p _ ↦ by
    simp [F, φ, eucPairCLM_apply, fromPairL]

private lemma concaveOn_miFun_quadrant_of_c_zero {W a b : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} (fun p ↦ miFun W a b 0 p.1 p.2) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ici (0 : ℝ)), fun p₁ hp₁ p₂ hp₂ u v hu hv huv ↦ ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [miFun_apply]
  · set C : ℝ := W * Real.logb 2 (1 + a / b)
    have hC : 0 ≤ C :=
      mul_nonneg hW (Real.logb_nonneg one_lt_two (by linarith [div_nonneg ha hb_pos.le]))
    have hval (x q : ℝ) (hq : 0 ≤ q) : miFun W a b 0 x q = if q = 0 then 0 else C * x := by
      rcases eq_or_lt_of_le hq with rfl | hq_pos
      · simp [miFun_apply]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.ne', miFun_apply,
          show a * q / (b * q + 0 * x) = a / b by field_simp [hq_pos.ne', hb_pos.ne']; ring]
        simp only [C]; ring
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have hq_comb : 0 ≤ u * p₁.2 + v * p₂.2 :=
      add_nonneg (mul_nonneg hu hp₁.2) (mul_nonneg hv hp₂.2)
    rw [hval p₁.1 p₁.2 hp₁.2, hval p₂.1 p₂.2 hp₂.2, hval _ _ hq_comb]
    rcases eq_or_lt_of_le hq_comb with h0 | hpos
    · have hterm (p : ℝ × ℝ) (t : ℝ) (htp : t * p.2 = 0) :
          t * (if p.2 = 0 then 0 else C * p.1) = 0 := by
        rcases mul_eq_zero.1 htp with rfl | hq0 <;> [simp; simp [hq0]]
      rw [← h0, hterm p₁ u (by nlinarith [hp₁.2, hp₂.2]),
        hterm p₂ v (by nlinarith [hp₁.2, hp₂.2]), add_zero]; simp only [↓reduceIte]; exact le_rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
      have hle (p : ℝ × ℝ) (t : ℝ) (hx : 0 < p.1) (ht : 0 ≤ t) :
          t * (if p.2 = 0 then 0 else C * p.1) ≤ C * (t * p.1) := by
        split_ifs <;> [(simp only [mul_zero]; exact mul_nonneg hC (mul_nonneg ht hx.le));
          exact le_of_eq (by ring)]
      nlinarith [hle p₁ u hp₁.1 hu, hle p₂ v hp₂.1 hv]

private lemma convex_miDom : Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2} := by
  rw [show {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2} = Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) by
    ext p; simp [and_assoc]]
  exact (convex_Ioc (0 : ℝ) 1).prod (convex_Ioi (0 : ℝ))

/-- Joint concavity of `miFun W a b c` on `{0 < p.1 ∧ 0 < p.2}`, proved via
`TauCeti.convexOn_of_hasFDerivAt_gradient` and `posSemidef_neg_miHessian`. -/
theorem concaveOn_miFun_pos {W a b c : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} (fun p ↦ miFun W a b c p.1 p.2) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact (concaveOn_miFun_quadrant_of_c_zero hW ha hb).subset
      (fun p hp ↦ ⟨hp.1, hp.2.le⟩) ((convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)))
  · exact concaveOn_miFun_pos_of_c_pos hW ha hb hc_pos

/-- Joint concavity of `miFun W a b c` on `{0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2}`. -/
theorem concaveOn_miFun_dom {W a b c : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2} (fun p ↦ miFun W a b c p.1 p.2) :=
  (concaveOn_miFun_pos hW ha hb hc).subset (by rintro p ⟨hp₁, _, hp₂⟩; exact ⟨hp₁, hp₂⟩)
    convex_miDom

/-- Joint concavity of `miFun W a b c` on `{0 < p.1 ∧ 0 ≤ p.2}` (boundary continuity). -/
theorem concaveOn_miFun_quadrant {W a b c : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} (fun p ↦ miFun W a b c p.1 p.2) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact concaveOn_miFun_quadrant_of_c_zero hW ha hb
  · refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ici (0 : ℝ)), fun p₁ hp₁ p₂ hp₂ u v hu hv huv ↦ ?_⟩
    have hpos_conc := concaveOn_miFun_pos_of_c_pos hW ha hb hc_pos
    let ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    have hε : ∀ n, 0 < ε n := fun n ↦ one_div_pos.2 (Nat.cast_add_one_pos n)
    have hcont {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) :
        Tendsto (fun n ↦ miFun W a b c x (q + ε n)) atTop (𝓝 (miFun W a b c x q)) :=
      ((hasFDerivAt_miFun W ha hb hc_pos hx hq).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt).tendsto.comp (by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have hx_comb : 0 < u * p₁.1 + v * p₂.1 := by
      rcases eq_or_lt_of_le hu with rfl | _ <;>
        [(rw [show v = 1 by linarith]; simp [hp₂.1]); positivity [hp₁.1, hp₂.1]]
    refine le_of_tendsto_of_tendsto
      (((tendsto_const_nhds (x := u)).mul (hcont hp₁.1 hp₁.2)).add
        ((tendsto_const_nhds (x := v)).mul (hcont hp₂.1 hp₂.2)))
      (hcont hx_comb (add_nonneg (mul_nonneg hu hp₁.2) (mul_nonneg hv hp₂.2)))
      (Eventually.of_forall fun n ↦ ?_)
    have hineq := hpos_conc.2
      (x := (p₁.1, p₁.2 + ε n)) ⟨hp₁.1, add_pos_of_nonneg_of_pos hp₁.2 (hε n)⟩
      (y := (p₂.1, p₂.2 + ε n)) ⟨hp₂.1, add_pos_of_nonneg_of_pos hp₂.2 (hε n)⟩ hu hv huv
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] at hineq ⊢
    rwa [show u * (p₁.2 + ε n) + v * (p₂.2 + ε n) = u * p₁.2 + v * p₂.2 + ε n by
      linear_combination ε n * huv] at hineq

/-! ### 4. Repaired Hessian $H_{\mathcal{K}}$, Erratum Counterexample, and Concavity -/

/-- Bridge equating `rateFun W d e x q` with `Convex.shannonRatePerspective W (d / e) (x, q)`. -/
theorem rateFun_eq_shannonRatePerspective (W d : ℝ) {e : ℝ} (_he : e ≠ 0) (x q : ℝ) :
    rateFun W d e x q = Convex.shannonRatePerspective W (d / e) (x, q) := by
  rw [rateFun_apply, Convex.shannonRatePerspective_apply, div_mul_eq_mul_div, div_div]

/-- Repaired $2 \times 2$ Hessian matrix $H_{\mathcal{K}}$ of `rateFun W d e`. -/
noncomputable def rateHessian (W d e x q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(W * d ^ 2 * q ^ 2 / (Real.log 2 * x * (x * e + d * q) ^ 2)),
      W * d ^ 2 * q / (Real.log 2 * (x * e + d * q) ^ 2);
     W * d ^ 2 * q / (Real.log 2 * (x * e + d * q) ^ 2),
     -(W * d ^ 2 * x / (Real.log 2 * (x * e + d * q) ^ 2))]

/-- Definitional unfolding of `rateHessian`. -/
lemma rateHessian_def (W d e x q : ℝ) :
    rateHessian W d e x q =
      !![-(W * d ^ 2 * q ^ 2 / (Real.log 2 * x * (x * e + d * q) ^ 2)),
          W * d ^ 2 * q / (Real.log 2 * (x * e + d * q) ^ 2);
         W * d ^ 2 * q / (Real.log 2 * (x * e + d * q) ^ 2),
         -(W * d ^ 2 * x / (Real.log 2 * (x * e + d * q) ^ 2))] := by rw [rateHessian]

/-- Entry `(0, 0)` of `rateHessian`. -/
@[simp, grind =] lemma rateHessian_zero_zero (W d e x q : ℝ) :
    rateHessian W d e x q 0 0 =
      -(W * d ^ 2 * q ^ 2 / (Real.log 2 * x * (x * e + d * q) ^ 2)) := by
  rw [rateHessian_def]; rfl

/-- Entry `(0, 1)` of `rateHessian`. -/
@[simp, grind =] lemma rateHessian_zero_one (W d e x q : ℝ) :
    rateHessian W d e x q 0 1 = W * d ^ 2 * q / (Real.log 2 * (x * e + d * q) ^ 2) := by
  rw [rateHessian_def]; rfl

/-- Entry `(1, 0)` of `rateHessian`. -/
@[simp, grind =] lemma rateHessian_one_zero (W d e x q : ℝ) :
    rateHessian W d e x q 1 0 = W * d ^ 2 * q / (Real.log 2 * (x * e + d * q) ^ 2) := by
  rw [rateHessian_def]; rfl

/-- Entry `(1, 1)` of `rateHessian`. -/
@[simp, grind =] lemma rateHessian_one_one (W d e x q : ℝ) :
    rateHessian W d e x q 1 1 = -(W * d ^ 2 * x / (Real.log 2 * (x * e + d * q) ^ 2)) := by
  rw [rateHessian_def]; rfl

/-- Identification of `rateHessian W d e x q` with `Convex.shannonRateHessian W (d / e) x q`. -/
theorem rateHessian_eq_shannonRateHessian (W d : ℝ) {e : ℝ} (he : e ≠ 0) (x q : ℝ) :
    rateHessian W d e x q = Convex.shannonRateHessian W (d / e) x q := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsum_eq : d / e * q + x = (x * e + d * q) / e := by field_simp [he]; ring
  have hsum_iff : d / e * q + x = 0 ↔ x * e + d * q = 0 := by
    rw [hsum_eq, div_eq_zero_iff]; exact or_iff_left he
  ext i j
  by_cases hsum : x * e + d * q = 0
  · fin_cases i <;> fin_cases j <;> simp [hsum, hsum_iff.2 hsum]
  · match i, j with
    | 0, 0 =>
      simp only [rateHessian_zero_zero, Convex.shannonRateHessian_zero_zero]
      by_cases hx : x = 0 <;> [simp [hx]; (rw [hsum_eq]; field_simp [he, hx, hsum, hlog])]
    | 0, 1 => simp only [rateHessian_zero_one, Convex.shannonRateHessian_zero_one]
              rw [hsum_eq]; field_simp [he, hsum, hlog]
    | 1, 0 => simp only [rateHessian_one_zero, Convex.shannonRateHessian_one_zero]
              rw [hsum_eq]; field_simp [he, hsum, hlog]
    | 1, 1 => simp only [rateHessian_one_one, Convex.shannonRateHessian_one_one]
              rw [hsum_eq]; field_simp [he, hsum, hlog]

/-- Strict negativity of the first leading principal minor of `rateHessian`. -/
theorem rateHessian_first_minor_neg {W d e x q : ℝ} (hW : 0 < W) (hd : 0 < d) (he : 0 < e)
    (hx : 0 < x) (hq : 0 < q) : rateHessian W d e x q 0 0 < 0 := by
  rw [rateHessian_zero_zero, neg_lt_zero]
  have hlog := Real.log_pos one_lt_two; have hden : 0 < x * e + d * q := by positivity
  positivity

/-- Vanishing determinant of `rateHessian` for `x ≠ 0`. -/
theorem rateHessian_det_eq_zero (W d : ℝ) {e : ℝ} (he : e ≠ 0) {x : ℝ} (hx : x ≠ 0) (q : ℝ) :
    (rateHessian W d e x q).det = 0 := by
  rw [rateHessian_eq_shannonRateHessian W d he x q]; exact Convex.det_shannonRateHessian W _ hx q

/-- Negative semidefiniteness of `rateHessian` (`(-rateHessian).PosSemidef`). -/
theorem posSemidef_neg_rateHessian {W d e x : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (he : 0 < e)
    (hx : 0 < x) (q : ℝ) : (-rateHessian W d e x q).PosSemidef := by
  rw [rateHessian_eq_shannonRateHessian W d he.ne' x q]
  exact Convex.posSemidef_neg_shannonRateHessian hW (div_nonneg hd he.le) hx q

/-- Identification of `Optimization.hessianMatrix` of `rateFun` with `rateHessian`. -/
theorem hessianMatrix_rateFun_eq_rateHessian (W : ℝ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 < e)
    {u : EuclideanSpace ℝ (Fin 2)} (hu₀ : 0 < u 0) (hu₁ : 0 ≤ u 1) :
    Optimization.hessianMatrix
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ rateFun W d e (w 0) (w 1)) u =
      rateHessian W d e (u 0) (u 1) := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ rateFun W d e (w 0) (w 1)) =
      fun w ↦ miFun W d 0 e (w 0) (w 1) := by ext w; exact rateFun_eq_miFun_zero W d e _ _
  rw [hfun, hessianMatrix_miFun_eq_miHessian W hd le_rfl he hu₀ hu₁]
  have hsum : u 0 * e + d * u 1 ≠ 0 := by positivity
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [miHessian_zero_zero, miHessian_zero_one, miHessian_one_zero, miHessian_one_one,
      rateHessian_zero_zero, rateHessian_zero_one, rateHessian_one_zero, rateHessian_one_one]
    field_simp [hu₀.ne', he.ne', hsum, hlog])

/-- Joint concavity of `rateFun W d e` on `{0 < p.1 ∧ 0 < p.2}`. -/
theorem concaveOn_rateFun_pos {W d e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (he : 0 < e) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} (fun p ↦ rateFun W d e p.1 p.2) :=
  (Convex.concaveOn_shannonRatePerspective_Ioi_of_hessian hW (div_nonneg hd he.le)).congr
    fun p _ ↦ (rateFun_eq_shannonRatePerspective W d he.ne' p.1 p.2).symm

/-- Joint concavity of `rateFun W d e` on `{0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2}`. -/
theorem concaveOn_rateFun_dom {W d e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (he : 0 < e) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2} (fun p ↦ rateFun W d e p.1 p.2) :=
  ((Convex.concaveOn_shannonRatePerspective hW (div_nonneg hd he.le)).subset
    (by rintro p ⟨hp₁, _, hp₂⟩; exact ⟨hp₁.le, hp₂.le⟩) convex_miDom).congr
    fun p _ ↦ (rateFun_eq_shannonRatePerspective W d he.ne' p.1 p.2).symm

/-- Joint concavity of `rateFun W d e` on `{0 < p.1 ∧ 0 ≤ p.2}`. -/
theorem concaveOn_rateFun_quadrant {W d e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (he : 0 < e) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} (fun p ↦ rateFun W d e p.1 p.2) :=
  ((Convex.concaveOn_shannonRatePerspective hW (div_nonneg hd he.le)).subset
    (by rintro p ⟨hp₁, hp₂⟩; exact ⟨hp₁.le, hp₂⟩)
    ((convex_Ioi (0 : ℝ)).prod (convex_Ici (0 : ℝ)))).congr
    fun p _ ↦ (rateFun_eq_shannonRatePerspective W d he.ne' p.1 p.2).symm

/-- Continuity of `rateFun W d e` on `{0 < p.1 ∧ 0 ≤ p.2}` when `0 ≤ d` and `0 < e`. -/
theorem continuousOn_rateFun (W : ℝ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 < e) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rateFun W d e p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} :=
  (continuousOn_miFun W hd le_rfl he).congr fun p _ ↦ rateFun_eq_miFun_zero W d e p.1 p.2

/-- Printed Eq. (11) Hessian (using `(a, b)` for `(d, e)` and omitting bandwidth `W`). -/
noncomputable def printedRateHessian (a b x q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(a ^ 2 * q ^ 2 / (Real.log 2 * x * (x * b + a * q) ^ 2)),
      a ^ 2 * q / (Real.log 2 * (x * b + a * q) ^ 2);
     a ^ 2 * q / (Real.log 2 * (x * b + a * q) ^ 2),
     -(a ^ 2 * x / (Real.log 2 * (x * b + a * q) ^ 2))]

/-- Definitional unfolding of `printedRateHessian`. -/
lemma printedRateHessian_def (a b x q : ℝ) :
    printedRateHessian a b x q =
      !![-(a ^ 2 * q ^ 2 / (Real.log 2 * x * (x * b + a * q) ^ 2)),
          a ^ 2 * q / (Real.log 2 * (x * b + a * q) ^ 2);
         a ^ 2 * q / (Real.log 2 * (x * b + a * q) ^ 2),
         -(a ^ 2 * x / (Real.log 2 * (x * b + a * q) ^ 2))] := by rw [printedRateHessian]

/-- Entry `(0, 0)` of `printedRateHessian`. -/
@[simp, grind =] lemma printedRateHessian_zero_zero (a b x q : ℝ) :
    printedRateHessian a b x q 0 0 =
      -(a ^ 2 * q ^ 2 / (Real.log 2 * x * (x * b + a * q) ^ 2)) := by
  rw [printedRateHessian_def]; rfl

/-- Entry `(0, 1)` of `printedRateHessian`. -/
@[simp, grind =] lemma printedRateHessian_zero_one (a b x q : ℝ) :
    printedRateHessian a b x q 0 1 = a ^ 2 * q / (Real.log 2 * (x * b + a * q) ^ 2) := by
  rw [printedRateHessian_def]; rfl

/-- Entry `(1, 0)` of `printedRateHessian`. -/
@[simp, grind =] lemma printedRateHessian_one_zero (a b x q : ℝ) :
    printedRateHessian a b x q 1 0 = a ^ 2 * q / (Real.log 2 * (x * b + a * q) ^ 2) := by
  rw [printedRateHessian_def]; rfl

/-- Entry `(1, 1)` of `printedRateHessian`. -/
@[simp, grind =] lemma printedRateHessian_one_one (a b x q : ℝ) :
    printedRateHessian a b x q 1 1 = -(a ^ 2 * x / (Real.log 2 * (x * b + a * q) ^ 2)) := by
  rw [printedRateHessian_def]; rfl

/-- `printedRateHessian d e x q` equals `rateHessian 1 d e x q`. -/
lemma printedRateHessian_eq_rateHessian_one (d e x q : ℝ) :
    printedRateHessian d e x q = rateHessian 1 d e x q := by
  rw [printedRateHessian_def, rateHessian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `printedRateHessian` disagrees with `Optimization.hessianMatrix` of `rateFun` for `W ≠ 1`. -/
theorem printedRateHessian_ne_hessianMatrix {W d e : ℝ} (hW : W ≠ 1) (hd : 0 < d) (he : 0 < e)
    {u : EuclideanSpace ℝ (Fin 2)} (hu₀ : 0 < u 0) (hu₁ : 0 ≤ u 1) :
    printedRateHessian d e (u 0) (u 1) ≠ Optimization.hessianMatrix
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ rateFun W d e (w 0) (w 1)) u := by
  rw [hessianMatrix_rateFun_eq_rateHessian W hd.le he hu₀ hu₁]; intro heq
  have h11 := congr_fun (congr_fun heq 1) 1
  simp only [printedRateHessian_one_one, rateHessian_one_one, neg_inj] at h11
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : Real.log 2 * (u 0 * e + d * u 1) ^ 2 ≠ 0 := by positivity
  have hfac : d ^ 2 * u 0 ≠ 0 := by positivity
  rw [div_eq_div_iff hden hden] at h11
  exact hW (mul_right_cancel₀ (mul_ne_zero hfac hden) (by linear_combination -h11))

section
open SemiISaCNetwork

/-- Concrete disproof witness on `benchmarkNetwork` at `(τ₃, P₃) = (1 / 3, 1)`. -/
theorem printedRateHessian_ne_hessianMatrix_benchmark :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1]
    printedRateHessian benchmarkNetwork.commCoeffD3 benchmarkNetwork.commCoeffE (u 0) (u 1) ≠
      Optimization.hessianMatrix (fun w : EuclideanSpace ℝ (Fin 2) ↦
        rateFun benchmarkNetwork.bandwidth benchmarkNetwork.commCoeffD3
          benchmarkNetwork.commCoeffE (w 0) (w 1)) u := by
  intro u; have hbench := benchmarkNetwork_isPhysical
  exact printedRateHessian_ne_hessianMatrix (by change (1e8 : ℝ) ≠ 1; norm_num)
    (commCoeffD3_pos hbench.1 hbench.2) (commCoeffE_pos hbench.1) (by simp [u]) (by simp [u])

/-! ### 5. Positive Orthant, Joint Concavity, and Continuity of Network Functions -/

/-- Strict positive orthant of joint power and bandwidth-fraction vectors `(P, τ)`. -/
def posOrthant : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {x | (∀ s, 0 < x.1 s) ∧ (∀ s, 0 < x.2 s)}

/-- Definitional unfolding of `posOrthant`. -/
lemma posOrthant_def :
    posOrthant = {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) | (∀ s, 0 < x.1 s) ∧ (∀ s, 0 < x.2 s)} :=
  by rw [posOrthant]

/-- Membership characterization for `posOrthant`. -/
@[simp, grind =] lemma mem_posOrthant_iff (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    x ∈ posOrthant ↔ (∀ s, 0 < x.1 s) ∧ (∀ s, 0 < x.2 s) := by
  rw [posOrthant_def, Set.mem_ofPred_eq]

private lemma posOrthant_eq_prod :
    posOrthant = (Set.pi Set.univ fun (_ : Fin 3) ↦ Ioi (0 : ℝ)) ×ˢ
      (Set.pi Set.univ fun (_ : Fin 3) ↦ Ioi (0 : ℝ)) := by rw [posOrthant_def]; ext x; simp

/-- Convexity of `posOrthant`. -/
theorem convex_posOrthant : Convex ℝ posOrthant := by
  rw [posOrthant_eq_prod]
  exact (convex_pi fun _ _ ↦ convex_Ioi 0).prod (convex_pi fun _ _ ↦ convex_Ioi 0)

/-- Openness of `posOrthant`. -/
theorem isOpen_posOrthant : IsOpen posOrthant := by
  rw [posOrthant_eq_prod]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).prod
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)

private def slotPairLM (s : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] (ℝ × ℝ) :=
  { toFun := fun x ↦ (x.2 s, x.1 s)
    map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }

private lemma slotPairLM_mem {s : Fin 3} {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ posOrthant) :
    slotPairLM s x ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  rw [mem_posOrthant_iff] at hx; exact ⟨hx.2 s, hx.1 s⟩

private lemma slotPairLM_continuous (s : Fin 3) : Continuous (slotPairLM s) :=
  ((continuous_apply s).comp continuous_snd).prodMk ((continuous_apply s).comp continuous_fst)

private lemma concaveOn_netMI (s : Fin 3) {W a b c : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) {f : ℝ → ℝ → ℝ} (hf : ∀ P τ, f P τ = miFun W a b c τ P) :
    ConcaveOn ℝ posOrthant (fun x ↦ f (x.1 s) (x.2 s)) :=
  (((concaveOn_miFun_pos hW ha hb hc).comp_linearMap (slotPairLM s)).subset
    (fun _ hx ↦ slotPairLM_mem hx) convex_posOrthant).congr fun x _ ↦ (hf (x.1 s) (x.2 s)).symm

private lemma continuousOn_netMI (s : Fin 3) {W a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    {f : ℝ → ℝ → ℝ} (hf : ∀ P τ, f P τ = miFun W a b c τ P) :
    ContinuousOn (fun x ↦ f (x.1 s) (x.2 s)) posOrthant :=
  ((continuousOn_miFun W ha hb hc).comp (slotPairLM_continuous s).continuousOn
    fun _ hx ↦ ⟨(slotPairLM_mem hx).1, (slotPairLM_mem hx).2.le⟩).congr fun x _ ↦
    hf (x.1 s) (x.2 s)

/-- Joint concavity of radar target 1 mutual information $I_1(P_1, \tau_1)$ on `posOrthant`. -/
theorem concaveOn_mi1 {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ConcaveOn ℝ posOrthant fun x ↦ net.mi1 (x.1 0) (x.2 0) :=
  concaveOn_netMI 0 ((isPhysical_iff net).1 hnet).1.le (radarCoeffA1_nonneg hnet)
    (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet).le net.mi1_eq_miFun

/-- Joint concavity of ISaC downlink data rate $I_2^d(P_2, \tau_2)$ on `posOrthant`. -/
theorem concaveOn_rate2d {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ConcaveOn ℝ posOrthant fun x ↦ net.rate2d (x.1 1) (x.2 1) :=
  concaveOn_netMI 1 ((isPhysical_iff net).1 hnet).1.le (commCoeffD2_nonneg hnet) le_rfl
    (commCoeffE_pos hnet).le fun P τ ↦
    (net.rate2d_eq_rateFun P τ).trans (rateFun_eq_miFun_zero _ _ _ τ P)

/-- Joint concavity of ISaC uplink radar MI $I_2^u(P_2, \tau_2)$ on `posOrthant`. -/
theorem concaveOn_mi2u {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ConcaveOn ℝ posOrthant fun x ↦ net.mi2u (x.1 1) (x.2 1) :=
  concaveOn_netMI 1 ((isPhysical_iff net).1 hnet).1.le (radarCoeffA2_nonneg hnet)
    (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet).le net.mi2u_eq_miFun

/-- Joint concavity of aggregate ISaC performance $I_2 = I_2^d + I_2^u$ on `posOrthant`. -/
theorem concaveOn_isacMI {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ConcaveOn ℝ posOrthant fun x ↦ net.isacMI (x.1 1) (x.2 1) :=
  ((concaveOn_rate2d hnet).add (concaveOn_mi2u hnet)).congr fun x _ ↦
    (isacMI_def net (x.1 1) (x.2 1)).symm

/-- Joint concavity of communication-only user 3 data rate $I_3(P_3, \tau_3)$ on `posOrthant`. -/
theorem concaveOn_rate3 {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ConcaveOn ℝ posOrthant fun x ↦ net.rate3 (x.1 2) (x.2 2) :=
  concaveOn_netMI 2 ((isPhysical_iff net).1 hnet).1.le (commCoeffD3_nonneg hnet) le_rfl
    (commCoeffE_pos hnet).le fun P τ ↦
    (net.rate3_eq_rateFun P τ).trans (rateFun_eq_miFun_zero _ _ _ τ P)

/-- Joint concavity of aggregate weighted utility $\mathcal{A}(\mathbf{P}, \boldsymbol{\tau})$. -/
theorem concaveOn_aggregateUtility {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ConcaveOn ℝ posOrthant fun x ↦ net.aggregateUtility x.1 x.2 := by
  have hΓ := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ((((concaveOn_mi1 hnet).smul (hΓ 0)).add ((concaveOn_isacMI hnet).smul (hΓ 1))).add
    ((concaveOn_rate3 hnet).smul (hΓ 2))).congr fun x _ ↦ by
    simp only [Pi.add_apply, smul_eq_mul]; rw [aggregateUtility_def, isacMI_def]

/-- Continuity of `mi1` on `posOrthant`. -/
theorem continuousOn_mi1 {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ContinuousOn (fun x ↦ net.mi1 (x.1 0) (x.2 0)) posOrthant :=
  continuousOn_netMI 0 (radarCoeffA1_nonneg hnet) (radarCoeffB_nonneg hnet)
    (radarCoeffC_pos hnet) net.mi1_eq_miFun

/-- Continuity of `rate2d` on `posOrthant`. -/
theorem continuousOn_rate2d {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ContinuousOn (fun x ↦ net.rate2d (x.1 1) (x.2 1)) posOrthant :=
  continuousOn_netMI 1 (commCoeffD2_nonneg hnet) le_rfl (commCoeffE_pos hnet) fun P τ ↦
    (net.rate2d_eq_rateFun P τ).trans (rateFun_eq_miFun_zero _ _ _ τ P)

/-- Continuity of `mi2u` on `posOrthant`. -/
theorem continuousOn_mi2u {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ContinuousOn (fun x ↦ net.mi2u (x.1 1) (x.2 1)) posOrthant :=
  continuousOn_netMI 1 (radarCoeffA2_nonneg hnet) (radarCoeffB_nonneg hnet)
    (radarCoeffC_pos hnet) net.mi2u_eq_miFun

/-- Continuity of `isacMI` on `posOrthant`. -/
theorem continuousOn_isacMI {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ContinuousOn (fun x ↦ net.isacMI (x.1 1) (x.2 1)) posOrthant :=
  ((continuousOn_rate2d hnet).add (continuousOn_mi2u hnet)).congr fun x _ ↦
    isacMI_def net (x.1 1) (x.2 1)

/-- Continuity of `rate3` on `posOrthant`. -/
theorem continuousOn_rate3 {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ContinuousOn (fun x ↦ net.rate3 (x.1 2) (x.2 2)) posOrthant :=
  continuousOn_netMI 2 (commCoeffD3_nonneg hnet) le_rfl (commCoeffE_pos hnet) fun P τ ↦
    (net.rate3_eq_rateFun P τ).trans (rateFun_eq_miFun_zero _ _ _ τ P)

/-- Continuity of `aggregateUtility` on `posOrthant`. -/
theorem continuousOn_aggregateUtility {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ContinuousOn (fun x ↦ net.aggregateUtility x.1 x.2) posOrthant := by
  refine ((((continuousOn_mi1 hnet).const_smul (net.priority 0)).add
    ((continuousOn_isacMI hnet).const_smul (net.priority 1))).add
    ((continuousOn_rate3 hnet).const_smul (net.priority 2))).congr fun x _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [aggregateUtility_def, isacMI_def]

/-- Continuity of `totalPower` on `posOrthant`. -/
theorem continuousOn_totalPower {J : ℕ} (net : SemiISaCNetwork J) :
    ContinuousOn (fun x ↦ net.totalPower x.1) posOrthant :=
  ((((continuous_apply 0).comp continuous_fst).add ((continuous_apply 1).comp continuous_fst)
    |>.add ((continuous_apply 2).comp continuous_fst)).add
    continuous_const).continuousOn.congr fun x _ ↦ totalPower_def net x.1

/-- Continuity of `energyEfficiency` on `posOrthant`. -/
theorem continuousOn_energyEfficiency {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ContinuousOn (fun x ↦ net.energyEfficiency x.1 x.2) posOrthant :=
  ((continuousOn_aggregateUtility hnet).div (continuousOn_totalPower net)
    fun x hx ↦ (totalPower_pos hnet (mem_posOrthant_iff x |>.1 hx).1).ne').congr
      fun x _ ↦ energyEfficiency_def net x.1 x.2

end

end Papers.arxiv_2404_18187
