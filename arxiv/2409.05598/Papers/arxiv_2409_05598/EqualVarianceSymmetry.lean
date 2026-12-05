module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Obuchi, Toshiyuki Tanaka, "When
   resampling/reweighting improves feature learning in imbalanced classification?: A toy-model
   study", arXiv:2409.05598 (v1), https://arxiv.org/abs/2409.05598v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05598.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-Variance Symmetry at No Reweighting (`s = 1 / 2`) for `arxiv-2409.05598`

Formalization of Section 3.4 and Appendix C (Eqs. 37–38, 66–82): when `σ_+ = σ_- = σ > 0` and
`b = 0`, any smooth symmetric branch of zero-temperature EOS solutions satisfies
`dm / ds_+ |_{s_+=1/2} = 0` whenever `1 - A` is invertible, together with a quadratic-loss
non-vacuity witness and disproofs of five intermediate Appendix C misprints (`69c`, `69d`, `74`,
`76f`, `76h`).

## Source correspondence

- `paper_ver1_submitarXiv_finalver_20250423.tex`: Section 3.4 (lines 1058–1117, Eqs. 37–38) and
  Appendix C (lines 1572–1739, Eqs. 66–82).

Also formalizes disproofs of five printed intermediate Appendix C discrepancies on a smooth
quadratic-loss branch and simple parameter values—Eq. (69c) `D_y`, Eq. (69d) `c_2`, Eq. (74)
`b = \tilde{T} T c`, Eq. (76f) `T_{12}`, and Eq. (76h) `T_{22}`—together with their repaired forms;
see `Papers/arxiv_2409_05598/README.md`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_05598

/-! ### Section 1: Smooth EOS Branch Setup -/

/-- Negative derivative `g(h) = -ℓ'(h)`, `g'(h) = -ℓ''(h)`, and repaired denominator `D_y`. -/
noncomputable def lossG (ℓ : ℝ → ℝ) (x : ℝ) : ℝ := -deriv ℓ x
lemma lossG_def (ℓ : ℝ → ℝ) (x : ℝ) : lossG ℓ x = -deriv ℓ x := by rfl
lemma lossG_eq (ℓ : ℝ → ℝ) : lossG ℓ = fun x ↦ -deriv ℓ x := funext (lossG_def ℓ)
/-- Derivative `g'(x) = -ℓ''(x)`. -/
noncomputable def lossGp (ℓ : ℝ → ℝ) (x : ℝ) : ℝ := deriv (lossG ℓ) x
lemma lossGp_def (ℓ : ℝ → ℝ) (x : ℝ) : lossGp ℓ x = deriv (lossG ℓ) x := by rfl
/-- Repaired Appendix C denominator `D_y = 1 - σ^2 χ s_y g'_y`. -/
noncomputable def denomD (σ χ s_y gp : ℝ) : ℝ := 1 - σ ^ 2 * χ * s_y * gp
@[simp] lemma denomD_def (σ χ s_y gp : ℝ) :
    denomD σ χ s_y gp = 1 - σ ^ 2 * χ * s_y * gp := by rfl

/-- Smooth equal-variance (`σ_+ = σ_- = σ > 0`, `b = 0`) branch of zero-temperature EOS
solutions on an open neighborhood `U` of `s = 1 / 2`. -/
structure EOSSmoothBranch (ℓ : ℝ → ℝ) (α r σ : ℝ) : Type where
  /-- Open neighborhood of `s = 1 / 2` on which the smooth EOS branch is defined. -/
  U : Set ℝ
  U_open : IsOpen U
  half_mem_U : (1 / 2 : ℝ) ∈ U
  alpha_pos : 0 < α
  sigma_pos : 0 < σ
  r_mem : r ∈ Set.Icc 0 1
  contDiff_loss : ContDiff ℝ 2 ℓ
  /-- Conjugate order parameter `\tilde{Q}(s)`. -/
  Qtilde : ℝ → ℝ
  /-- Conjugate order parameter `\tilde{χ}(s)`. -/
  chitilde : ℝ → ℝ
  /-- Conjugate order parameter `\tilde{m}(s)`. -/
  mtilde : ℝ → ℝ
  /-- Susceptibility order parameter `χ(s)`. -/
  χ : ℝ → ℝ
  /-- Overlap order parameter `m(s)`. -/
  m : ℝ → ℝ
  /-- Local field `h_y(s, z)` solving the saddle equation. -/
  h : Bool → ℝ → ℝ → ℝ
  Qtilde_pos : ∀ s ∈ U, 0 < Qtilde s
  chi_pos : ∀ s ∈ U, 0 < χ s
  Qtilde_sq : ∀ s ∈ U, Qtilde s ^ 2 = mtilde s ^ 2 + chitilde s
  m_eq : ∀ s ∈ U, m s = mtilde s / Qtilde s
  chi_eq : ∀ s ∈ U, χ s = (Qtilde s)⁻¹
  h_eq : ∀ y, ∀ s ∈ U, ∀ z,
    h y s z = σ ^ 2 * χ s * reweightFactor s y * lossG ℓ (h y s z) + σ * z + m s
  mtilde_eq : ∀ s ∈ U, mtilde s = α * ∑ y : Bool,
    classPriorProb r y * reweightFactor s y * ∫ z, lossG ℓ (h y s z) ∂gaussianReal 0 1
  chitilde_eq : ∀ s ∈ U, chitilde s = σ ^ 2 * α * ∑ y : Bool,
    classPriorProb r y * reweightFactor s y ^ 2 * ∫ z, (lossG ℓ (h y s z)) ^ 2 ∂gaussianReal 0 1
  diff_m : DifferentiableAt ℝ m (1 / 2)
  diff_χ : DifferentiableAt ℝ χ (1 / 2)
  diff_h : ∀ y z, ∀ s ∈ U, DifferentiableAt ℝ (fun t ↦ h y t z) s
  integrable_g_half : ∀ y, Integrable (fun z ↦ lossG ℓ (h y (1 / 2) z)) (gaussianReal 0 1)
  integrable_gSq_half :
    ∀ y, Integrable (fun z ↦ (lossG ℓ (h y (1 / 2) z)) ^ 2) (gaussianReal 0 1)
  hasDerivAt_int_g : ∀ y, HasDerivAt (fun s ↦ ∫ z, lossG ℓ (h y s z) ∂gaussianReal 0 1)
    (∫ z, lossGp ℓ (h y (1 / 2) z) * deriv (fun t ↦ h y t z) (1 / 2) ∂gaussianReal 0 1) (1 / 2)
  hasDerivAt_int_gSq : ∀ y, HasDerivAt (fun s ↦ ∫ z, (lossG ℓ (h y s z)) ^ 2 ∂gaussianReal 0 1)
    (∫ z, 2 * lossG ℓ (h y (1 / 2) z) *
      (lossGp ℓ (h y (1 / 2) z) * deriv (fun t ↦ h y t z) (1 / 2)) ∂gaussianReal 0 1) (1 / 2)
  denomD_ne_zero_ae : ∀ y, ∀ᵐ z ∂gaussianReal 0 1,
    denomD σ (χ (1 / 2)) (reweightFactor (1 / 2) y) (lossGp ℓ (h y (1 / 2) z)) ≠ 0
  integrable_inv_denomD_half : ∀ y, Integrable (fun z ↦ (denomD σ (χ (1 / 2))
    (reweightFactor (1 / 2) y) (lossGp ℓ (h y (1 / 2) z)))⁻¹) (gaussianReal 0 1)
  integrable_g_div_denomD_half : ∀ y, Integrable (fun z ↦ lossG ℓ (h y (1 / 2) z) / denomD σ
    (χ (1 / 2)) (reweightFactor (1 / 2) y) (lossGp ℓ (h y (1 / 2) z))) (gaussianReal 0 1)
  integrable_gSq_div_denomD_half : ∀ y, Integrable (fun z ↦ (lossG ℓ (h y (1 / 2) z)) ^ 2 /
    denomD σ (χ (1 / 2)) (reweightFactor (1 / 2) y) (lossGp ℓ (h y (1 / 2) z)))
    (gaussianReal 0 1)

/-- Saddle variable `v_y(s, z) = s_y σ √χ g(h_y(s, z))` linking to `IsEOSSolution`. -/
noncomputable def EOSSmoothBranch.v {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ)
    (y : Bool) (s z : ℝ) : ℝ := reweightFactor s y * σ * √(B.χ s) * lossG ℓ (B.h y s z)
lemma EOSSmoothBranch.v_def {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) (y : Bool)
    (s z : ℝ) : B.v y s z = reweightFactor s y * σ * √(B.χ s) * lossG ℓ (B.h y s z) := by rfl

/-- Every `s ∈ B.U` on a smooth branch defines an `IsEOSSolution` at `σPos = σNeg = σ`, `b = 0`. -/
theorem toIsEOSSolution {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) {s : ℝ}
    (hs : s ∈ B.U) : IsEOSSolution ℓ α 0 s r σ σ (B.Qtilde s) (B.chitilde s) (B.mtilde s)
      (B.χ s) (B.m s) (fun y z ↦ B.v y s z) where
  Qtilde_pos := B.Qtilde_pos s hs; chi_pos := B.chi_pos s hs
  Qtilde_sq := B.Qtilde_sq s hs; m_eq := B.m_eq s hs; chi_eq := B.chi_eq s hs
  saddle_v y z := by
    have hc : classStd σ σ y = σ := by cases y <;> simp
    have h1 : σ * (√(B.χ s) * (reweightFactor s y * σ * √(B.χ s) * lossG ℓ (B.h y s z)) + z) +
        B.m s = σ ^ 2 * (√(B.χ s) * √(B.χ s)) * reweightFactor s y * lossG ℓ (B.h y s z) +
        σ * z + B.m s := by ring
    rw [hc, rsZeroTempField_def, EOSSmoothBranch.v_def, mul_zero, add_zero, h1,
      Real.mul_self_sqrt (B.chi_pos s hs).le, ← B.h_eq y s hs z, lossG_def]
  mtilde_eq := by
    rw [B.mtilde_eq s hs, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hc : classStd σ σ y = σ := by cases y <;> simp
    have hsq := (Real.sqrt_pos.mpr (B.chi_pos s hs)).ne'
    simp_rw [EOSSmoothBranch.v_def, hc, integral_const_mul]; field_simp [B.sigma_pos.ne']
  chitilde_eq := by
    have hχ := B.chi_pos s hs; rw [B.chitilde_eq s hs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hv : (fun z ↦ (B.v y s z) ^ 2) = fun z ↦
        (reweightFactor s y ^ 2 * σ ^ 2 * B.χ s) * (lossG ℓ (B.h y s z)) ^ 2 := by
      ext z; rw [EOSSmoothBranch.v_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hχ.le]
    rw [hv, integral_const_mul]; field_simp [hχ.ne']

private lemma reweightFactor_half (y : Bool) : reweightFactor (1 / 2 : ℝ) y = 1 / 2 := by
  cases y <;> simp; norm_num

/-- For convex `ℓ` (`g' ≤ 0`), `h_+(1/2, z) = h_-(1/2, z)` holds automatically for every `z`. -/
theorem equal_field_at_half_of_strictly_monotone {ℓ : ℝ → ℝ} {α r σ : ℝ}
    (B : EOSSmoothBranch ℓ α r σ) (hgp : ∀ x, lossGp ℓ x ≤ 0) (z : ℝ) :
    B.h true (1 / 2) z = B.h false (1 / 2) z := by
  have hc1 : ContDiff ℝ 1 (lossG ℓ) := by
    rw [lossG_eq]; exact (contDiff_succ_iff_deriv.mp B.contDiff_loss).2.2.neg
  have hanti := antitone_of_deriv_nonpos (hc1.differentiable (by simp)) hgp
  have hc : 0 ≤ σ ^ 2 * B.χ (1 / 2) * (1 / 2) := by
    nlinarith [(B.chi_pos _ B.half_mem_U).le, sq_nonneg σ]
  have h1 := B.h_eq true (1 / 2) B.half_mem_U z; have h2 := B.h_eq false (1 / 2) B.half_mem_U z
  rw [reweightFactor_half] at h1 h2; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt <;>
    linarith [h1, h2, hlt, mul_le_mul_of_nonneg_left (hanti hlt.le) hc]

/-! ### Section 2: Appendix C Derivative System & Identities (Eqs. 66–82) -/

/-- Matrix `\tilde{T}` (Eq. 67b), vector `c` (repaired Eq. 69d), matrix `T` (repaired Eqs.
69e–69i), vector `b = \tilde{T} c` and matrix `A = \tilde{T} T` (Eq. 74). -/
noncomputable def TtildeMat (Qtilde mtilde chitilde : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => chitilde / Qtilde ^ 3
    | 0, 1 => -mtilde / (2 * Qtilde ^ 3)
    | 1, 0 => -mtilde / Qtilde ^ 3
    | 1, 1 => -1 / (2 * Qtilde ^ 3)
lemma TtildeMat_def (Qtilde mtilde chitilde : ℝ) : TtildeMat Qtilde mtilde chitilde =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => chitilde / Qtilde ^ 3
      | 0, 1 => -mtilde / (2 * Qtilde ^ 3)
      | 1, 0 => -mtilde / Qtilde ^ 3
      | 1, 1 => -1 / (2 * Qtilde ^ 3) := by rfl

/-- Repaired inhomogeneous vector `c` in Appendix C (Eq. 69d). -/
noncomputable def cVec (g gp : ℝ → ℝ) (α r σ χ s : ℝ) (h : Bool → ℝ → ℝ) : Fin 2 → ℝ :=
  ![α * ∑ y : Bool, labelSign y * classPriorProb r y *
      ∫ z, g (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1,
    2 * σ ^ 2 * α * ∑ y : Bool, labelSign y * classPriorProb r y * reweightFactor s y *
      ∫ z, (g (h y z)) ^ 2 / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1]
lemma cVec_def (g gp : ℝ → ℝ) (α r σ χ s : ℝ) (h : Bool → ℝ → ℝ) : cVec g gp α r σ χ s h =
    ![α * ∑ y : Bool, labelSign y * classPriorProb r y *
        ∫ z, g (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1,
      2 * σ ^ 2 * α * ∑ y : Bool, labelSign y * classPriorProb r y * reweightFactor s y *
        ∫ z, (g (h y z)) ^ 2 / denomD σ χ (reweightFactor s y) (gp (h y z))
          ∂gaussianReal 0 1] := by rfl

/-- Repaired Jacobian matrix `T` in Appendix C (Eqs. 69e–69i). -/
noncomputable def TMat (g gp : ℝ → ℝ) (α r σ χ s : ℝ) (h : Bool → ℝ → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => α * ∑ y : Bool, classPriorProb r y * reweightFactor s y *
        ∫ z, gp (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1
    | 0, 1 => σ ^ 2 * α * ∑ y : Bool, classPriorProb r y * reweightFactor s y ^ 2 * ∫ z,
        g (h y z) * gp (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1
    | 1, 0 => 2 * σ ^ 2 * α * ∑ y : Bool, classPriorProb r y * reweightFactor s y ^ 2 * ∫ z,
        g (h y z) * gp (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1
    | 1, 1 => 2 * σ ^ 4 * α * ∑ y : Bool, classPriorProb r y * reweightFactor s y ^ 3 * ∫ z,
        (g (h y z)) ^ 2 * gp (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z))
          ∂gaussianReal 0 1
lemma TMat_def (g gp : ℝ → ℝ) (α r σ χ s : ℝ) (h : Bool → ℝ → ℝ) : TMat g gp α r σ χ s h =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => α * ∑ y : Bool, classPriorProb r y * reweightFactor s y *
          ∫ z, gp (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1
      | 0, 1 => σ ^ 2 * α * ∑ y : Bool, classPriorProb r y * reweightFactor s y ^ 2 * ∫ z,
          g (h y z) * gp (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1
      | 1, 0 => 2 * σ ^ 2 * α * ∑ y : Bool, classPriorProb r y * reweightFactor s y ^ 2 * ∫ z,
          g (h y z) * gp (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z)) ∂gaussianReal 0 1
      | 1, 1 => 2 * σ ^ 4 * α * ∑ y : Bool, classPriorProb r y * reweightFactor s y ^ 3 * ∫ z,
          (g (h y z)) ^ 2 * gp (h y z) / denomD σ χ (reweightFactor s y) (gp (h y z))
            ∂gaussianReal 0 1 := by rfl

/-- Repaired inhomogeneous vector `b = \tilde{T} c` in Appendix C (Eq. 74). -/
noncomputable def bVec (g gp : ℝ → ℝ) (α r σ Qtilde mtilde chitilde χ s : ℝ)
    (h : Bool → ℝ → ℝ) : Fin 2 → ℝ := TtildeMat Qtilde mtilde chitilde *ᵥ cVec g gp α r σ χ s h
lemma bVec_def (g gp : ℝ → ℝ) (α r σ Qtilde mtilde chitilde χ s : ℝ) (h : Bool → ℝ → ℝ) :
    bVec g gp α r σ Qtilde mtilde chitilde χ s h =
      TtildeMat Qtilde mtilde chitilde *ᵥ cVec g gp α r σ χ s h := by rfl
/-- Matrix `A = \tilde{T} T` in Appendix C (Eq. 74). -/
noncomputable def AMat (g gp : ℝ → ℝ) (α r σ Qtilde mtilde chitilde χ s : ℝ)
    (h : Bool → ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TtildeMat Qtilde mtilde chitilde * TMat g gp α r σ χ s h
lemma AMat_def (g gp : ℝ → ℝ) (α r σ Qtilde mtilde chitilde χ s : ℝ) (h : Bool → ℝ → ℝ) :
    AMat g gp α r σ Qtilde mtilde chitilde χ s h =
      TtildeMat Qtilde mtilde chitilde * TMat g gp α r σ χ s h := by rfl

private lemma EOSSmoothBranch.contDiff_g {ℓ : ℝ → ℝ} {α r σ : ℝ}
    (B : EOSSmoothBranch ℓ α r σ) : ContDiff ℝ 1 (lossG ℓ) := by
  rw [lossG_eq]; exact (contDiff_succ_iff_deriv.mp B.contDiff_loss).2.2.neg

private lemma hasDerivAt_reweightFactor (y : Bool) (s : ℝ) :
    HasDerivAt (fun t ↦ reweightFactor t y) (labelSign y) s := by
  cases y
  · rw [labelSign_false]; exact (((hasDerivAt_const s (1 : ℝ)).fun_sub
      (hasDerivAt_id' s)).congr_of_eventuallyEq (Eventually.of_forall
      reweightFactor_false)).congr_deriv (by ring)
  · rw [labelSign_true]; exact (hasDerivAt_id' s).congr_of_eventuallyEq
      (Eventually.of_forall reweightFactor_true)

/-- Derivative of the field equation `h_y(s, z)` at `s = 1 / 2` (product form and divided). -/
theorem eos_deriv_h_mul {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) (y : Bool) (z : ℝ) :
    denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y) (lossGp ℓ (B.h y (1 / 2) z)) *
        deriv (fun t ↦ B.h y t z) (1 / 2) = deriv B.m (1 / 2) + σ ^ 2 * deriv B.χ (1 / 2) *
      reweightFactor (1 / 2) y * lossG ℓ (B.h y (1 / 2) z) +
      σ ^ 2 * B.χ (1 / 2) * labelSign y * lossG ℓ (B.h y (1 / 2) z) := by
  have hg : HasDerivAt (lossG ℓ) (lossGp ℓ (B.h y (1 / 2) z)) (B.h y (1 / 2) z) := by
    rw [lossGp_def]; exact (B.contDiff_g.differentiable (by simp) _).hasDerivAt
  have hh := (B.diff_h y z (1 / 2) B.half_mem_U).hasDerivAt
  have hrhs := (((((hasDerivAt_const (1 / 2 : ℝ) (σ ^ 2)).fun_mul B.diff_χ.hasDerivAt).fun_mul
      (hasDerivAt_reweightFactor y (1 / 2))).fun_mul (hg.comp (1 / 2) hh :
        HasDerivAt (lossG ℓ ∘ fun t ↦ B.h y t z) _ (1 / 2))).fun_add
      (hasDerivAt_const (1 / 2 : ℝ) (σ * z))).fun_add B.diff_m.hasDerivAt
  have hd := (hrhs.congr_of_eventuallyEq (eventually_of_mem (B.U_open.mem_nhds B.half_mem_U)
    fun t ht ↦ B.h_eq y t ht z)).unique hh
  simp only [Function.comp_apply] at hd; rw [denomD_def]; linarith

theorem eos_deriv_h {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) (y : Bool) (z : ℝ)
    (hD : denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y) (lossGp ℓ (B.h y (1 / 2) z)) ≠ 0) :
    deriv (fun t ↦ B.h y t z) (1 / 2) = (deriv B.m (1 / 2) + σ ^ 2 * deriv B.χ (1 / 2) *
      reweightFactor (1 / 2) y * lossG ℓ (B.h y (1 / 2) z) + σ ^ 2 * B.χ (1 / 2) * labelSign y *
      lossG ℓ (B.h y (1 / 2) z)) / denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y)
      (lossGp ℓ (B.h y (1 / 2) z)) :=
  eq_div_of_mul_eq hD (by rw [mul_comm]; exact eos_deriv_h_mul B y z)

/-- Algebraic rewriting of `g'_y / D_y` (lines 1642–1645). -/
theorem denomD_rewriting (σ χ s_y gp : ℝ) (hσ : σ ≠ 0) (hχ : χ ≠ 0) (hs : s_y ≠ 0)
    (hD : denomD σ χ s_y gp ≠ 0) :
    gp / denomD σ χ s_y gp = (-1 + (denomD σ χ s_y gp)⁻¹) / (σ ^ 2 * χ * s_y) := by
  have h1 := denomD_def σ χ s_y gp; field_simp [hσ, hχ, hs, hD]; rw [h1]; ring

private lemma integral_mul_gp_div_denomD {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ)
    (y : Bool) {f D : ℝ → ℝ} (hD : ∀ z, D z = denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y)
      (lossGp ℓ (B.h y (1 / 2) z))) (hf : Integrable f (gaussianReal 0 1))
    (hfd : Integrable (fun z ↦ f z / D z) (gaussianReal 0 1)) :
    Integrable (fun z ↦ f z * lossGp ℓ (B.h y (1 / 2) z) / D z) (gaussianReal 0 1) ∧
      ∫ z, f z * lossGp ℓ (B.h y (1 / 2) z) / D z ∂gaussianReal 0 1 =
        (-∫ z, f z ∂gaussianReal 0 1 + ∫ z, f z / D z ∂gaussianReal 0 1) /
          (σ ^ 2 * B.χ (1 / 2) * reweightFactor (1 / 2) y) := by
  have hs : reweightFactor (1 / 2 : ℝ) y ≠ 0 := by rw [reweightFactor_half]; norm_num
  have hae : ∀ᵐ z ∂gaussianReal 0 1, f z * lossGp ℓ (B.h y (1 / 2) z) / D z =
      (-f z + f z / D z) / (σ ^ 2 * B.χ (1 / 2) * reweightFactor (1 / 2) y) :=
    (B.denomD_ne_zero_ae y).mono fun z hz ↦ by
      rw [hD z, mul_div_assoc, denomD_rewriting _ _ _ _ B.sigma_pos.ne'
        (B.chi_pos _ B.half_mem_U).ne' hs hz]; ring
  refine ⟨((hf.fun_neg.fun_add hfd).div_const _).congr (hae.mono fun _ h ↦ h.symm), ?_⟩
  rw [integral_congr_ae hae, integral_div, integral_add hf.fun_neg hfd, integral_neg]

/-- Rewritten `TMat` formulas (Eqs. 70–73) at `s = 1 / 2`. -/
theorem TMat_rewritten {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) :
    let T := TMat (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
    T 0 0 = (α / (σ ^ 2 * B.χ (1 / 2))) * (-1 + ∑ y : Bool, classPriorProb r y * ∫ z,
        (denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y)
          (lossGp ℓ (B.h y (1 / 2) z)))⁻¹ ∂gaussianReal 0 1) ∧
    T 0 1 = (α / B.χ (1 / 2)) * (-∑ y : Bool, classPriorProb r y * reweightFactor (1 / 2) y *
          ∫ z, lossG ℓ (B.h y (1 / 2) z) ∂gaussianReal 0 1 + ∑ y : Bool, classPriorProb r y *
          reweightFactor (1 / 2) y * ∫ z, lossG ℓ (B.h y (1 / 2) z) / denomD σ (B.χ (1 / 2))
            (reweightFactor (1 / 2) y) (lossGp ℓ (B.h y (1 / 2) z)) ∂gaussianReal 0 1) ∧
    T 1 0 = 2 * T 0 1 ∧
    T 1 1 = (2 * σ ^ 2 * α / B.χ (1 / 2)) * (-∑ y : Bool, classPriorProb r y *
          reweightFactor (1 / 2) y ^ 2 * ∫ z, (lossG ℓ (B.h y (1 / 2) z)) ^ 2 ∂gaussianReal 0 1 +
        ∑ y : Bool, classPriorProb r y * reweightFactor (1 / 2) y ^ 2 * ∫ z,
          (lossG ℓ (B.h y (1 / 2) z)) ^ 2 / denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y)
            (lossGp ℓ (B.h y (1 / 2) z)) ∂gaussianReal 0 1) := by
  have hσ := B.sigma_pos.ne'; have hχ := (B.chi_pos (1 / 2) B.half_mem_U).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [TMat_def] <;> simp only [of_apply]
  · have hsum (y : Bool) := (integral_mul_gp_div_denomD B y (fun _ ↦ rfl) (integrable_const 1)
      ((B.integrable_inv_denomD_half y).congr (Eventually.of_forall fun _ ↦ (one_div _).symm))).2
    have hinv (y : Bool) : (fun z ↦ (1 : ℝ) / denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y)
        (lossGp ℓ (B.h y (1 / 2) z))) = fun z ↦ (denomD σ (B.χ (1 / 2))
        (reweightFactor (1 / 2) y) (lossGp ℓ (B.h y (1 / 2) z)))⁻¹ := funext fun _ ↦ one_div _
    simp only [one_mul, integral_const, smul_eq_mul, probReal_univ] at hsum; simp_rw [hinv] at hsum
    simp_rw [hsum, reweightFactor_half, Fintype.sum_bool, classPriorProb_true, classPriorProb_false]
    field_simp [hσ, hχ]; ring
  · have hsum (y : Bool) := (integral_mul_gp_div_denomD B y (fun _ ↦ rfl)
      (B.integrable_g_half y) (B.integrable_g_div_denomD_half y)).2
    simp_rw [hsum, reweightFactor_half, Fintype.sum_bool]; field_simp [hσ, hχ]; ring
  · ring
  · have hsum (y : Bool) := (integral_mul_gp_div_denomD B y (fun _ ↦ rfl)
      (B.integrable_gSq_half y) (B.integrable_gSq_div_denomD_half y)).2
    simp_rw [hsum, reweightFactor_half, Fintype.sum_bool]; field_simp [hσ, hχ]; ring

private lemma integral_deriv_h_split {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ)
    (y : Bool) {f k D : ℝ → ℝ} (hD : ∀ z, D z = denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y)
      (lossGp ℓ (B.h y (1 / 2) z))) (hk_eq : ∀ z, k z = f z * lossG ℓ (B.h y (1 / 2) z))
    (hf : Integrable f (gaussianReal 0 1)) (hk : Integrable k (gaussianReal 0 1))
    (hfD : Integrable (fun z ↦ f z / D z) (gaussianReal 0 1))
    (hkD : Integrable (fun z ↦ k z / D z) (gaussianReal 0 1)) :
    labelSign y * ∫ z, k z ∂gaussianReal 0 1 + reweightFactor (1 / 2) y * ∫ z, f z *
        (lossGp ℓ (B.h y (1 / 2) z) * deriv (fun t ↦ B.h y t z) (1 / 2)) ∂gaussianReal 0 1 =
      labelSign y * ∫ z, k z / D z ∂gaussianReal 0 1 + (reweightFactor (1 / 2) y *
        ∫ z, f z * lossGp ℓ (B.h y (1 / 2) z) / D z ∂gaussianReal 0 1) * deriv B.m (1 / 2) +
      (σ ^ 2 * reweightFactor (1 / 2) y ^ 2 * ∫ z, k z * lossGp ℓ (B.h y (1 / 2) z) / D z
        ∂gaussianReal 0 1) * deriv B.χ (1 / 2) := by
  have h2 := (integral_mul_gp_div_denomD B y hD hf hfD).1
  have h3 := (integral_mul_gp_div_denomD B y hD hk hkD).1
  set c₁ := reweightFactor (1 / 2) y * deriv B.m (1 / 2)
  set c₂ := σ ^ 2 * reweightFactor (1 / 2) y ^ 2 * deriv B.χ (1 / 2)
  set c₃ := σ ^ 2 * B.χ (1 / 2) * reweightFactor (1 / 2) y * labelSign y
  have hint : Integrable (fun z ↦ reweightFactor (1 / 2) y * (f z * (lossGp ℓ (B.h y (1 / 2) z) *
      deriv (fun t ↦ B.h y t z) (1 / 2)))) (gaussianReal 0 1) :=
    (((h2.const_mul c₁).fun_add (h3.const_mul c₂)).fun_add (h3.const_mul c₃)).congr
      ((B.denomD_ne_zero_ae y).mono fun z hz ↦ by
        dsimp; rw [eos_deriv_h B y z hz, ← hD z, hk_eq z]; ring)
  have hcongr : ∫ z, labelSign y * k z + reweightFactor (1 / 2) y * (f z *
        (lossGp ℓ (B.h y (1 / 2) z) * deriv (fun t ↦ B.h y t z) (1 / 2))) ∂gaussianReal 0 1 =
      ∫ z, labelSign y * (k z / D z) + c₁ * (f z * lossGp ℓ (B.h y (1 / 2) z) / D z) +
        c₂ * (k z * lossGp ℓ (B.h y (1 / 2) z) / D z) ∂gaussianReal 0 1 :=
    integral_congr_ae ((B.denomD_ne_zero_ae y).mono fun z hz ↦ by
      have hDz : D z ≠ 0 := (hD z).symm ▸ hz
      dsimp [c₁, c₂]; rw [eos_deriv_h B y z hz, ← hD z, hk_eq z]
      field_simp [hDz]; rw [hD z, denomD_def]; ring)
  rw [integral_add (hk.const_mul _) hint, integral_const_mul, integral_const_mul,
    integral_add ((hkD.const_mul _).fun_add (h2.const_mul _)) (h3.const_mul _),
    integral_add (hkD.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hcongr; linarith

/-- Derivative system for `\tilde{\Omega} = (\tilde{m}, \tilde{\chi})` (Eq. 68) at `s = 1 / 2`. -/
theorem eos_deriv_tildeOmega {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) :
    DifferentiableAt ℝ B.mtilde (1 / 2) ∧ DifferentiableAt ℝ B.chitilde (1 / 2) ∧
      ![deriv B.mtilde (1 / 2), deriv B.chitilde (1 / 2)] =
        cVec (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) +
          TMat (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) *ᵥ
            ![deriv B.m (1 / 2), deriv B.χ (1 / 2)] := by
  have hm_d (y : Bool) := (((hasDerivAt_const (1 / 2 : ℝ) (classPriorProb r y)).fun_mul
    (hasDerivAt_reweightFactor y (1 / 2))).fun_mul (B.hasDerivAt_int_g y)).congr_deriv (by
      ring : _ = classPriorProb r y * (labelSign y * ∫ z, lossG ℓ (B.h y (1 / 2) z)
        ∂gaussianReal 0 1 + reweightFactor (1 / 2) y * ∫ z, lossGp ℓ (B.h y (1 / 2) z) *
        deriv (fun t ↦ B.h y t z) (1 / 2) ∂gaussianReal 0 1))
  have hm_tot := (HasDerivAt.const_mul α
      (HasDerivAt.fun_sum fun y _ ↦ hm_d y)).congr_of_eventuallyEq
    (eventually_of_mem (B.U_open.mem_nhds B.half_mem_U) fun s hs ↦ B.mtilde_eq s hs)
  have hc_d (y : Bool) := (((hasDerivAt_const (1 / 2 : ℝ) (classPriorProb r y)).fun_mul
    ((hasDerivAt_reweightFactor y (1 / 2)).fun_pow 2)).fun_mul
    (B.hasDerivAt_int_gSq y)).congr_deriv (by ring : _ = classPriorProb r y *
      (2 * reweightFactor (1 / 2) y * labelSign y * ∫ z, (lossG ℓ (B.h y (1 / 2) z)) ^ 2
        ∂gaussianReal 0 1 + reweightFactor (1 / 2) y ^ 2 * ∫ z, 2 * lossG ℓ (B.h y (1 / 2) z) *
        (lossGp ℓ (B.h y (1 / 2) z) * deriv (fun t ↦ B.h y t z) (1 / 2)) ∂gaussianReal 0 1))
  have hc_tot := (HasDerivAt.const_mul (σ ^ 2 * α)
    (HasDerivAt.fun_sum fun y _ ↦ hc_d y)).congr_of_eventuallyEq
    (eventually_of_mem (B.U_open.mem_nhds B.half_mem_U) fun s hs ↦ B.chitilde_eq s hs)
  refine ⟨hm_tot.differentiableAt, hc_tot.differentiableAt, funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [hm_tot.deriv]; simp only [Pi.add_apply, cVec_def, TMat_def, mulVec, dotProduct, of_apply,
      cons_val_zero, cons_val_one, Fin.sum_univ_two]
    have hsplit (y : Bool) := integral_deriv_h_split B y (fun _ ↦ rfl) (f := fun _ ↦ 1)
      (k := fun z ↦ lossG ℓ (B.h y (1 / 2) z)) (fun _ ↦ (one_mul _).symm) (integrable_const 1)
      (B.integrable_g_half y) ((B.integrable_inv_denomD_half y).congr
        (Eventually.of_forall fun _ ↦ (one_div _).symm)) (B.integrable_g_div_denomD_half y)
    simp only [one_mul] at hsplit; simp_rw [hsplit, Fintype.sum_bool]; ring
  · rw [hc_tot.deriv]; simp only [Pi.add_apply, cVec_def, TMat_def, mulVec, dotProduct, of_apply,
      cons_val_zero, cons_val_one, Fin.sum_univ_two]
    have hsplit (y : Bool) := integral_deriv_h_split B y (fun _ ↦ rfl)
      (f := fun z ↦ lossG ℓ (B.h y (1 / 2) z)) (k := fun z ↦ (lossG ℓ (B.h y (1 / 2) z)) ^ 2)
      (fun _ ↦ sq _) (B.integrable_g_half y) (B.integrable_gSq_half y)
      (B.integrable_g_div_denomD_half y) (B.integrable_gSq_div_denomD_half y)
    have hmul2 (y : Bool) : ∫ z, 2 * lossG ℓ (B.h y (1 / 2) z) * (lossGp ℓ (B.h y (1 / 2) z) *
        deriv (fun t ↦ B.h y t z) (1 / 2)) ∂gaussianReal 0 1 = 2 * ∫ z, lossG ℓ (B.h y (1 / 2) z)
        * (lossGp ℓ (B.h y (1 / 2) z) * deriv (fun t ↦ B.h y t z) (1 / 2)) ∂gaussianReal 0 1 := by
      simp_rw [mul_assoc, integral_const_mul]
    simp_rw [hmul2, Fintype.sum_bool]
    linear_combination 2 * σ ^ 2 * α * classPriorProb r true * reweightFactor (1 / 2) true *
      hsplit true + 2 * σ ^ 2 * α * classPriorProb r false * reweightFactor (1 / 2) false *
      hsplit false

private lemma EOSSmoothBranch.hasDerivAt_Qtilde {ℓ : ℝ → ℝ} {α r σ : ℝ}
    (B : EOSSmoothBranch ℓ α r σ) :
    HasDerivAt B.Qtilde ((B.mtilde (1 / 2) / B.Qtilde (1 / 2)) * deriv B.mtilde (1 / 2) +
      (1 / (2 * B.Qtilde (1 / 2))) * deriv B.chitilde (1 / 2)) (1 / 2) := by
  have ⟨hm, hc, _⟩ := eos_deriv_tildeOmega B; have hQpos := B.Qtilde_pos (1 / 2) B.half_mem_U
  have hsq : B.mtilde (1 / 2) ^ 2 + B.chitilde (1 / 2) ≠ 0 := by
    rw [← B.Qtilde_sq (1 / 2) B.half_mem_U]; exact (pow_pos hQpos 2).ne'
  have hinner : HasDerivAt (fun s ↦ B.mtilde s ^ 2 + B.chitilde s)
      (2 * B.mtilde (1 / 2) * deriv B.mtilde (1 / 2) + deriv B.chitilde (1 / 2)) (1 / 2) := by
    simpa [pow_one] using (hm.hasDerivAt.fun_pow 2).fun_add hc.hasDerivAt
  have hd : HasDerivAt B.Qtilde ((2 * B.mtilde (1 / 2) * deriv B.mtilde (1 / 2) +
      deriv B.chitilde (1 / 2)) / (2 * √(B.mtilde (1 / 2) ^ 2 + B.chitilde (1 / 2)))) (1 / 2) :=
    (hinner.sqrt hsq).congr_of_eventuallyEq (eventually_of_mem (B.U_open.mem_nhds B.half_mem_U)
      fun s hs ↦ by dsimp; rw [← B.Qtilde_sq s hs, Real.sqrt_sq (B.Qtilde_pos s hs).le])
  rw [← B.Qtilde_sq (1 / 2) B.half_mem_U, Real.sqrt_sq hQpos.le] at hd
  exact hd.congr_deriv (by field_simp [hQpos.ne'])

/-- Eq. (66), Eqs. (67a)–(67b), and Eqs. (74)–(75) at `s = 1 / 2`. -/
theorem eos_deriv_Qt {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) :
    deriv B.Qtilde (1 / 2) = (B.mtilde (1 / 2) / B.Qtilde (1 / 2)) * deriv B.mtilde (1 / 2) +
      (1 / (2 * B.Qtilde (1 / 2))) * deriv B.chitilde (1 / 2) := B.hasDerivAt_Qtilde.deriv

theorem eos_deriv_omega {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) :
    ![deriv B.m (1 / 2), deriv B.χ (1 / 2)] =
      TtildeMat (B.Qtilde (1 / 2)) (B.mtilde (1 / 2)) (B.chitilde (1 / 2)) *ᵥ
        ![deriv B.mtilde (1 / 2), deriv B.chitilde (1 / 2)] := by
  have ⟨hm_diff, _, _⟩ := eos_deriv_tildeOmega B
  have hQ_hd := B.hasDerivAt_Qtilde; have hQpos := (B.Qtilde_pos (1 / 2) B.half_mem_U).ne'
  have hdm := ((hm_diff.hasDerivAt.fun_div hQ_hd hQpos).congr_of_eventuallyEq
    (eventually_of_mem (B.U_open.mem_nhds B.half_mem_U) fun s hs ↦ B.m_eq s hs)).deriv
  have hdχ := ((hQ_hd.fun_inv hQpos).congr_of_eventuallyEq
    (eventually_of_mem (B.U_open.mem_nhds B.half_mem_U) fun s hs ↦ B.chi_eq s hs)).deriv
  have hQsq := B.Qtilde_sq (1 / 2) B.half_mem_U
  refine funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [cons_val_zero, cons_val_one,
    TtildeMat_def, mulVec, dotProduct, of_apply, Fin.sum_univ_two]
  · rw [hdm]; field_simp [hQpos]; linear_combination 2 * deriv B.mtilde (1 / 2) * hQsq
  · rw [hdχ]; field_simp [hQpos]; ring

theorem eos_deriv_combined {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ) :
    let ωDot : Fin 2 → ℝ := ![deriv B.m (1 / 2), deriv B.χ (1 / 2)]
    let b := bVec (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
      (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
    let A := AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
      (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
    ωDot = b + A *ᵥ ωDot ∧ (deriv B.m (1 / 2) = 0 → A 0 1 ≠ 0 → 1 - A 1 1 ≠ 0 →
        -b 0 / A 0 1 = b 1 / (1 - A 1 1) ∧ b 1 / (1 - A 1 1) = deriv B.χ (1 / 2)) := by
  dsimp only
  set b := bVec (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
    (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
  set A := AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
    (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
  have h1 := eos_deriv_omega B; have ⟨_, _, h2⟩ := eos_deriv_tildeOmega B
  have hcomb : ![deriv B.m (1 / 2), deriv B.χ (1 / 2)] =
      b + A *ᵥ ![deriv B.m (1 / 2), deriv B.χ (1 / 2)] := by
    dsimp [b, A]; rw [bVec_def, AMat_def, ← mulVec_mulVec, ← mulVec_add, ← h2, ← h1]
  refine ⟨hcomb, fun hm hA12 hA22 ↦ ?_⟩
  have hr0 := congr_fun hcomb 0; have hr1 := congr_fun hcomb 1
  simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero,
    cons_val_one, hm, mul_zero, zero_add] at hr0 hr1
  have hχ1 : deriv B.χ (1 / 2) = -b 0 / A 0 1 := by field_simp [hA12]; linarith [hr0]
  have hχ2 : deriv B.χ (1 / 2) = b 1 / (1 - A 1 1) := by field_simp [hA22]; linarith [hr1]
  exact ⟨hχ1.symm.trans hχ2, hχ2.symm⟩

private lemma det_one_sub_AMat_raw {α σ Q₀ mtilde chitilde χ₀ I₁ I₂ J₁ J₂ K : ℝ}
    {T : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q₀ ≠ 0) (hσ : σ ≠ 0) (hχ : χ₀ = Q₀⁻¹)
    (hmt : mtilde = α * (1 / 2) * I₁) (hct : chitilde = σ ^ 2 * α * (1 / 2) ^ 2 * I₂)
    (hQsq : Q₀ ^ 2 = mtilde ^ 2 + chitilde) (hT00 : T 0 0 = α / (σ ^ 2 * χ₀) * (-1 + K))
    (hT01 : T 0 1 = α * (1 / 2) / χ₀ * (-I₁ + J₁)) (hT10 : T 1 0 = 2 * T 0 1)
    (hT11 : T 1 1 = 2 * σ ^ 2 * α * (1 / 2) ^ 2 / χ₀ * (-I₂ + J₂)) :
    let A := TtildeMat Q₀ mtilde chitilde * T
    A 0 1 = (σ ^ 2 * α ^ 2 * (1 / 2) ^ 3 / Q₀ ^ 2) * (I₂ * J₁ - I₁ * J₂) ∧
    A 1 1 = 1 - (α * (1 / 2) ^ 2 / Q₀ ^ 2) * (α * I₁ * J₁ + σ ^ 2 * J₂) ∧
    (1 - A).det = (α * (1 / 2) ^ 2 / Q₀ ^ 2) * ((σ ^ 2 + α * (1 - K)) * J₂ + α * J₁ ^ 2) := by
  dsimp only
  obtain ⟨hA00, hA01, hA10, hA11⟩ := Matrix.two_mul_expl (TtildeMat Q₀ mtilde chitilde) T
  have hQ2 : Q₀ ^ 2 = α ^ 2 * (1 / 2 : ℝ) ^ 2 * I₁ ^ 2 + σ ^ 2 * α * (1 / 2 : ℝ) ^ 2 * I₂ := by
    rw [hQsq, hmt, hct]; ring
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hA01]; rw [hA11];
    (rw [Matrix.det_fin_two]; change (1 - (TtildeMat Q₀ mtilde chitilde * T) 0 0) *
      (1 - (TtildeMat Q₀ mtilde chitilde * T) 1 1) - (0 - (TtildeMat Q₀ mtilde chitilde * T) 0 1) *
      (0 - (TtildeMat Q₀ mtilde chitilde * T) 1 0) = _; rw [hA00, hA01, hA10, hA11])] <;>
    simp only [TtildeMat_def, of_apply]
  · rw [hT01, hT11, hmt, hct, hχ]; field_simp [hQ]; ring
  · rw [hT01, hT11, hmt, hχ]; field_simp [hQ]; linear_combination -4 * hQ2
  · rw [hT00, hT10, hT01, hT11, hmt, hct, hχ]; field_simp [hQ, hσ]; rw [hQ2]; ring

/-- Eqs. (76a)–(76h) and (77)–(80): symmetric-point simplifications at `s = 1 / 2`. -/
theorem symmetric_point_simplifications {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ)
    (hsym : ∀ᵐ z ∂gaussianReal 0 1, B.h true (1 / 2) z = B.h false (1 / 2) z) :
    let h₀ := B.h true (1 / 2); let s₀ : ℝ := 1 / 2; let Q₀ := B.Qtilde s₀; let χ₀ := B.χ s₀
    let I₁ := ∫ z, lossG ℓ (h₀ z) ∂gaussianReal 0 1
    let I₂ := ∫ z, (lossG ℓ (h₀ z)) ^ 2 ∂gaussianReal 0 1
    let J₁ := ∫ z, lossG ℓ (h₀ z) / denomD σ χ₀ s₀ (lossGp ℓ (h₀ z)) ∂gaussianReal 0 1
    let J₂ := ∫ z, (lossG ℓ (h₀ z)) ^ 2 / denomD σ χ₀ s₀ (lossGp ℓ (h₀ z)) ∂gaussianReal 0 1
    let K := ∫ z, (denomD σ χ₀ s₀ (lossGp ℓ (h₀ z)))⁻¹ ∂gaussianReal 0 1
    let c := cVec (lossG ℓ) (lossGp ℓ) α r σ χ₀ s₀ (fun y z ↦ B.h y s₀ z)
    let T := TMat (lossG ℓ) (lossGp ℓ) α r σ χ₀ s₀ (fun y z ↦ B.h y s₀ z)
    let b := bVec (lossG ℓ) (lossGp ℓ) α r σ Q₀ (B.mtilde s₀) (B.chitilde s₀) χ₀ s₀
      (fun y z ↦ B.h y s₀ z)
    let A := AMat (lossG ℓ) (lossGp ℓ) α r σ Q₀ (B.mtilde s₀) (B.chitilde s₀) χ₀ s₀
      (fun y z ↦ B.h y s₀ z)
    B.mtilde s₀ = α * s₀ * I₁ ∧ B.chitilde s₀ = σ ^ 2 * α * s₀ ^ 2 * I₂ ∧
    Q₀ ^ 2 / (α * s₀ ^ 2) = α * I₁ ^ 2 + σ ^ 2 * I₂ ∧ c 0 = α * (2 * r - 1) * J₁ ∧
    c 1 = 2 * σ ^ 2 * α * s₀ * (2 * r - 1) * J₂ ∧ T 0 0 = (α / (σ ^ 2 * χ₀)) * (-1 + K) ∧
    T 0 1 = (α * s₀ / χ₀) * (-I₁ + J₁) ∧ T 1 0 = 2 * T 0 1 ∧
    T 1 1 = (2 * σ ^ 2 * α * s₀ ^ 2 / χ₀) * (-I₂ + J₂) ∧
    b 0 = (σ ^ 2 * α ^ 2 * s₀ ^ 2 * (2 * r - 1) / Q₀ ^ 3) * (I₂ * J₁ - I₁ * J₂) ∧
    b 1 = -(α * s₀ * (2 * r - 1) / Q₀ ^ 3) * (α * I₁ * J₁ + σ ^ 2 * J₂) ∧
    A 0 1 = (σ ^ 2 * α ^ 2 * s₀ ^ 3 / Q₀ ^ 2) * (I₂ * J₁ - I₁ * J₂) ∧
    A 1 1 = 1 - (α * s₀ ^ 2 / Q₀ ^ 2) * (α * I₁ * J₁ + σ ^ 2 * J₂) := by
  dsimp only; set h₀ := B.h true (1 / 2)
  have hc (F : ℝ → ℝ) : ∫ z, F (B.h false (1 / 2) z) ∂gaussianReal 0 1 =
      ∫ z, F (h₀ z) ∂gaussianReal 0 1 := integral_congr_ae (hsym.mono fun z hz ↦ by dsimp; rw [hz])
  have hI₁ := hc (lossG ℓ); have hI₂ := hc (fun x ↦ (lossG ℓ x) ^ 2)
  have hJ₁ := hc (fun x ↦ lossG ℓ x / denomD σ (B.χ (1 / 2)) (1 / 2) (lossGp ℓ x))
  have hJ₂ := hc (fun x ↦ (lossG ℓ x) ^ 2 / denomD σ (B.χ (1 / 2)) (1 / 2) (lossGp ℓ x))
  have hK := hc (fun x ↦ (denomD σ (B.χ (1 / 2)) (1 / 2) (lossGp ℓ x))⁻¹)
  have hmt : B.mtilde (1 / 2) = α * (1 / 2) * ∫ z, lossG ℓ (h₀ z) ∂gaussianReal 0 1 := by
    rw [B.mtilde_eq _ B.half_mem_U, Fintype.sum_bool]
    simp_rw [reweightFactor_half, hI₁, classPriorProb_true, classPriorProb_false]; ring
  have hct : B.chitilde (1 / 2) =
      σ ^ 2 * α * (1 / 2 : ℝ) ^ 2 * ∫ z, (lossG ℓ (h₀ z)) ^ 2 ∂gaussianReal 0 1 := by
    rw [B.chitilde_eq _ B.half_mem_U, Fintype.sum_bool]
    simp_rw [reweightFactor_half, hI₂, classPriorProb_true, classPriorProb_false]; ring
  have hQ := (B.Qtilde_pos (1 / 2) B.half_mem_U).ne'
  have hQdiv : B.Qtilde (1 / 2) ^ 2 / (α * (1 / 2 : ℝ) ^ 2) =
      α * (∫ z, lossG ℓ (h₀ z) ∂gaussianReal 0 1) ^ 2 +
        σ ^ 2 * ∫ z, (lossG ℓ (h₀ z)) ^ 2 ∂gaussianReal 0 1 := by
    rw [B.Qtilde_sq (1 / 2) B.half_mem_U, hmt, hct]; field_simp [B.alpha_pos.ne']
  have hc0 : cVec (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) 0 =
      α * (2 * r - 1) * ∫ z, lossG ℓ (h₀ z) / denomD σ (B.χ (1 / 2)) (1 / 2)
        (lossGp ℓ (h₀ z)) ∂gaussianReal 0 1 := by
    rw [cVec_def]; simp only [cons_val_zero, Fintype.sum_bool]
    simp_rw [reweightFactor_half, hJ₁, labelSign_true, labelSign_false, classPriorProb_true,
      classPriorProb_false]; ring
  have hc1 : cVec (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) 1 =
      2 * σ ^ 2 * α * (1 / 2) * (2 * r - 1) * ∫ z, (lossG ℓ (h₀ z)) ^ 2 / denomD σ (B.χ (1 / 2))
        (1 / 2) (lossGp ℓ (h₀ z)) ∂gaussianReal 0 1 := by
    rw [cVec_def]; simp only [cons_val_one, cons_val_zero, Fintype.sum_bool]
    simp_rw [reweightFactor_half, hJ₂, labelSign_true, labelSign_false, classPriorProb_true,
      classPriorProb_false]; ring
  obtain ⟨hT00, hT01, hT10, hT11⟩ := TMat_rewritten B
  simp_rw [Fintype.sum_bool, reweightFactor_half, hI₁, hI₂, hJ₁, hJ₂, hK, classPriorProb_true,
    classPriorProb_false] at hT00 hT01 hT11
  replace hT00 : TMat (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
      0 0 = α / (σ ^ 2 * B.χ (1 / 2)) * (-1 + ∫ z, (denomD σ (B.χ (1 / 2)) (1 / 2)
        (lossGp ℓ (h₀ z)))⁻¹ ∂gaussianReal 0 1) := by rw [hT00]; ring
  replace hT01 : TMat (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
      0 1 = α * (1 / 2) / B.χ (1 / 2) * (-∫ z, lossG ℓ (h₀ z) ∂gaussianReal 0 1 + ∫ z,
        lossG ℓ (h₀ z) / denomD σ (B.χ (1 / 2)) (1 / 2) (lossGp ℓ (h₀ z)) ∂gaussianReal 0 1) := by
    rw [hT01]; ring
  replace hT11 : TMat (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
      1 1 = 2 * σ ^ 2 * α * (1 / 2 : ℝ) ^ 2 / B.χ (1 / 2) * (-∫ z, (lossG ℓ (h₀ z)) ^ 2
        ∂gaussianReal 0 1 + ∫ z, (lossG ℓ (h₀ z)) ^ 2 / denomD σ (B.χ (1 / 2)) (1 / 2)
        (lossGp ℓ (h₀ z)) ∂gaussianReal 0 1) := by rw [hT11]; ring
  obtain ⟨hA01, hA11, _⟩ := det_one_sub_AMat_raw hQ B.sigma_pos.ne' (B.chi_eq _ B.half_mem_U)
    hmt hct (B.Qtilde_sq _ B.half_mem_U) hT00 hT01 hT10 hT11
  refine ⟨hmt, hct, hQdiv, hc0, hc1, hT00, hT01, hT10, hT11, ?_, ?_, hA01, hA11⟩ <;>
    simp only [bVec_def, TtildeMat_def, mulVec, dotProduct, of_apply,
      Fin.sum_univ_two] <;> [rw [hc0, hc1, hmt, hct]; rw [hc0, hc1, hmt]] <;>
    field_simp [hQ] <;> ring

/-- Determinant of `1 - A`, linear system solution, Eq. (82) ratios, and Main Theorem (Eq. 37). -/
theorem det_one_sub_AMat_sym {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ)
    (hsym : ∀ᵐ z ∂gaussianReal 0 1, B.h true (1 / 2) z = B.h false (1 / 2) z) :
    let h₀ := B.h true (1 / 2); let Q₀ := B.Qtilde (1 / 2); let χ₀ := B.χ (1 / 2)
    let J₁ := ∫ z, lossG ℓ (h₀ z) / denomD σ χ₀ (1 / 2) (lossGp ℓ (h₀ z)) ∂gaussianReal 0 1
    let J₂ := ∫ z, (lossG ℓ (h₀ z)) ^ 2 / denomD σ χ₀ (1 / 2) (lossGp ℓ (h₀ z)) ∂gaussianReal 0 1
    let K := ∫ z, (denomD σ χ₀ (1 / 2) (lossGp ℓ (h₀ z)))⁻¹ ∂gaussianReal 0 1
    (1 - AMat (lossG ℓ) (lossGp ℓ) α r σ Q₀ (B.mtilde (1 / 2)) (B.chitilde (1 / 2)) χ₀ (1 / 2)
        (fun y z ↦ B.h y (1 / 2) z)).det =
      (α * (1 / 2 : ℝ) ^ 2 / Q₀ ^ 2) * ((σ ^ 2 + α * (1 - K)) * J₂ + α * J₁ ^ 2) := by
  dsimp only; obtain ⟨hmt, hct, _, _, _, hT00, hT01, hT10, hT11, _, _, _, _⟩ :=
    symmetric_point_simplifications B hsym
  exact (det_one_sub_AMat_raw (B.Qtilde_pos _ B.half_mem_U).ne' B.sigma_pos.ne'
    (B.chi_eq _ B.half_mem_U) hmt hct (B.Qtilde_sq _ B.half_mem_U) hT00 hT01 hT10 hT11).2.2

private lemma one_sub_mulVec_zero_col (A : Matrix (Fin 2) (Fin 2) ℝ) (y : ℝ) :
    ((1 - A) *ᵥ ![0, y]) 0 = -A 0 1 * y ∧ ((1 - A) *ᵥ ![0, y]) 1 = (1 - A 1 1) * y := by
  refine ⟨?_, ?_⟩ <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    simp only [cons_val_zero, cons_val_one, mul_zero, zero_add]
  · change (0 - A 0 1) * y = _; ring
  · rfl

theorem noReweighting_linearSystem_sol {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ)
    (hsym : ∀ᵐ z ∂gaussianReal 0 1, B.h true (1 / 2) z = B.h false (1 / 2) z) :
    let Q₀ := B.Qtilde (1 / 2)
    let b := bVec (lossG ℓ) (lossGp ℓ) α r σ Q₀ (B.mtilde (1 / 2)) (B.chitilde (1 / 2))
      (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
    let A := AMat (lossG ℓ) (lossGp ℓ) α r σ Q₀ (B.mtilde (1 / 2)) (B.chitilde (1 / 2))
      (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
    (1 - A) *ᵥ ![0, -(2 * r - 1) / (Q₀ * (1 / 2))] = b := by
  dsimp only; obtain ⟨_, _, _, _, _, _, _, _, _, hb0, hb1, hA01, hA11⟩ :=
    symmetric_point_simplifications B hsym
  have hQ := (B.Qtilde_pos (1 / 2) B.half_mem_U).ne'
  obtain ⟨hr0, hr1⟩ := one_sub_mulVec_zero_col _ (-(2 * r - 1) / (B.Qtilde (1 / 2) * (1 / 2)))
  refine funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [hr0, hA01, hb0]; field_simp [hQ]
  · rw [hr1, hA11, hb1]; field_simp [hQ]; ring

theorem noReweighting_ratio_identity {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ)
    (hsym : ∀ᵐ z ∂gaussianReal 0 1, B.h true (1 / 2) z = B.h false (1 / 2) z)
    (hA12 : AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
      (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) 0 1 ≠ 0)
    (hA22 : 1 - AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
      (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) 1 1 ≠ 0) :
    let Q₀ := B.Qtilde (1 / 2)
    let b := bVec (lossG ℓ) (lossGp ℓ) α r σ Q₀ (B.mtilde (1 / 2)) (B.chitilde (1 / 2))
      (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
    let A := AMat (lossG ℓ) (lossGp ℓ) α r σ Q₀ (B.mtilde (1 / 2)) (B.chitilde (1 / 2))
      (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)
    b 0 / A 0 1 = (2 * r - 1) / (Q₀ * (1 / 2)) ∧
      (2 * r - 1) / (Q₀ * (1 / 2)) = -b 1 / (1 - A 1 1) := by
  have hsol := noReweighting_linearSystem_sol B hsym
  obtain ⟨hm0, hm1⟩ := one_sub_mulVec_zero_col _ (-(2 * r - 1) / (B.Qtilde (1 / 2) * (1 / 2)))
  have hQ := (B.Qtilde_pos (1 / 2) B.half_mem_U).ne'
  exact ⟨by rw [(congr_fun hsol 0).symm.trans hm0]; field_simp [hA12, hQ],
    by rw [(congr_fun hsol 1).symm.trans hm1]; field_simp [hA22, hQ]⟩

theorem deriv_m_at_half_eq_zero {ℓ : ℝ → ℝ} {α r σ : ℝ} (B : EOSSmoothBranch ℓ α r σ)
    (hsym : ∀ᵐ z ∂gaussianReal 0 1, B.h true (1 / 2) z = B.h false (1 / 2) z)
    (hunit : IsUnit (1 - AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
      (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z))) :
    deriv B.m (1 / 2) = 0 := by
  have heq1 := sub_eq_of_eq_add (eos_deriv_combined B).1
  nth_rw 1 [← one_mulVec ![deriv B.m (1 / 2), deriv B.χ (1 / 2)]] at heq1
  rw [← sub_mulVec] at heq1
  obtain ⟨u, hu⟩ := hunit; have hsol := noReweighting_linearSystem_sol B hsym
  dsimp only at heq1 hsol; rw [← hu] at heq1 hsol
  have hmul := congr_arg ((↑(u⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ·) (heq1.trans hsol.symm)
  rw [mulVec_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, one_mulVec] at hmul
  exact congr_fun hmul 0

/-! ### Section 3: Non-Vacuity Witness (Quadratic Loss) -/

private lemma integrable_abs_pow_gaussian (n : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ n) (gaussianReal 0 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (((memLp_id_gaussianReal (n : ℝ≥0)).norm_rpow (Nat.cast_ne_zero.mpr hn)
      ENNReal.coe_ne_top).integrable le_rfl).congr (Eventually.of_forall fun z ↦ by
        simp [Real.norm_eq_abs])

private lemma integral_affine_gaussian (a b : ℝ) :
    ∫ z : ℝ, (a * z + b) ∂gaussianReal 0 1 = b := by
  have h1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (h1.const_mul a) (integrable_const b), integral_const_mul,
    integral_id_gaussianReal]; simp

private lemma integral_quad_gaussian (a b : ℝ) :
    ∫ z : ℝ, (a * z + b) ^ 2 ∂gaussianReal 0 1 = a ^ 2 + b ^ 2 := by
  have h1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (integrable_abs_pow_gaussian 2).congr (Eventually.of_forall fun z ↦ sq_abs z)
  have hv : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hs := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at hs; simpa using hs.symm
  have heq : (fun z : ℝ ↦ (a * z + b) ^ 2) = fun z ↦ a ^ 2 * z ^ 2 + (2 * a * b * z + b ^ 2) :=
    funext fun z ↦ by ring
  rw [heq, integral_add (h2.const_mul _) ((h1.const_mul _).fun_add (integrable_const _)),
    integral_const_mul, hv, integral_affine_gaussian]; ring

private lemma integral_pos_of_cont_nonneg_pos {f : ℝ → ℝ} (hc : Continuous f)
    (hnn : ∀ z, 0 ≤ f z) (hi : Integrable f (gaussianReal 0 1)) {z₀ : ℝ} (hz : 0 < f z₀) :
    0 < ∫ z, f z ∂gaussianReal 0 1 := by
  rw [integral_pos_iff_support_of_nonneg hnn hi]
  obtain ⟨δ, hδ, hmem⟩ := Metric.continuousAt_iff.mp hc.continuousAt (f z₀) hz
  have hsub : Ioo (z₀ - δ) (z₀ + δ) ⊆ Function.support f := fun z hz' ↦ by
    have hf := hmem (Real.dist_eq z z₀ ▸ abs_lt.mpr ⟨by linarith [hz'.1], by linarith [hz'.2]⟩)
    rw [Real.dist_eq] at hf; exact ne_of_gt (by linarith [(abs_lt.mp hf).1])
  have hvol : (0 : ℝ≥0∞) < volume (Ioo (z₀ - δ) (z₀ + δ)) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (mt (fun h0 ↦
    gaussianReal_absolutelyContinuous' 0 one_ne_zero h0) hvol.ne')) (measure_mono hsub)

private lemma continuous_lossG_gp {ℓ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 ℓ) :
    Continuous (lossG ℓ) ∧ Continuous (lossGp ℓ) := by
  have h1 : ContDiff ℝ 1 (lossG ℓ) := by
    rw [lossG_eq]; exact (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hc2 |>.2.2.neg
  have h0 : ContDiff ℝ 0 (lossGp ℓ) := by
    have : lossGp ℓ = deriv (lossG ℓ) := funext (lossGp_def ℓ)
    rw [this]; exact (contDiff_succ_iff_deriv (n := (0 : ℕ))).mp h1 |>.2.2
  exact ⟨h1.continuous, h0.continuous⟩

private lemma convex_denomD_integrable {ℓ : ℝ → ℝ} {σ : ℝ}
    (hc2 : ContDiff ℝ 2 ℓ) (hgp : ∀ x, lossGp ℓ x ≤ 0) {χ : ℝ → ℝ} (hχ : 0 < χ (1 / 2))
    {h : Bool → ℝ → ℝ → ℝ} (hcont : ∀ y, Continuous (fun z ↦ h y (1 / 2) z))
    (hg : ∀ y, Integrable (fun z ↦ lossG ℓ (h y (1 / 2) z)) (gaussianReal 0 1))
    (hg2 : ∀ y, Integrable (fun z ↦ (lossG ℓ (h y (1 / 2) z)) ^ 2) (gaussianReal 0 1)) :
    (∀ y, ∀ᵐ z ∂gaussianReal 0 1,
      denomD σ (χ (1 / 2)) (reweightFactor (1 / 2) y) (lossGp ℓ (h y (1 / 2) z)) ≠ 0) ∧
    (∀ y, Integrable (fun z ↦ (denomD σ (χ (1 / 2)) (reweightFactor (1 / 2) y)
      (lossGp ℓ (h y (1 / 2) z)))⁻¹) (gaussianReal 0 1)) ∧
    (∀ y, Integrable (fun z ↦ lossG ℓ (h y (1 / 2) z) / denomD σ (χ (1 / 2))
      (reweightFactor (1 / 2) y) (lossGp ℓ (h y (1 / 2) z))) (gaussianReal 0 1)) ∧
    (∀ y, Integrable (fun z ↦ (lossG ℓ (h y (1 / 2) z)) ^ 2 / denomD σ (χ (1 / 2))
      (reweightFactor (1 / 2) y) (lossGp ℓ (h y (1 / 2) z))) (gaussianReal 0 1)) := by
  have ⟨hcg, hcgp⟩ := continuous_lossG_gp hc2
  have hc0 : 0 ≤ σ ^ 2 * χ (1 / 2) * (1 / 2) := by nlinarith [hχ.le, sq_nonneg σ]
  have hD1 : ∀ y z, 1 ≤ denomD σ (χ (1 / 2)) (reweightFactor (1 / 2) y)
      (lossGp ℓ (h y (1 / 2) z)) := fun y z ↦ by
    rw [denomD_def, reweightFactor_half]; nlinarith [hgp (h y (1 / 2) z), hc0]
  have hcD (y : Bool) : Continuous fun z ↦
      denomD σ (χ (1 / 2)) (reweightFactor (1 / 2) y) (lossGp ℓ (h y (1 / 2) z)) :=
    continuous_const.sub (continuous_const.mul (hcgp.comp (hcont y)))
  refine ⟨fun y ↦ ae_of_all _ fun z ↦ by linarith [hD1 y z], ?_, ?_, ?_⟩
  · exact fun y ↦ (integrable_const (1 : ℝ)).mono'
      ((hcD y).inv₀ (fun z ↦ by linarith [hD1 y z])).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hD1 y z])]
        exact inv_le_one_of_one_le₀ (hD1 y z))
  · exact fun y ↦ (hg y).abs.mono'
      (((hcg.comp (hcont y)).div (hcD y) (fun z ↦ by linarith [hD1 y z])).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hD1 y z] : 0 < denomD _ _ _ _)]
        exact div_le_self (abs_nonneg _) (hD1 y z))
  · exact fun y ↦ (hg2 y).abs.mono'
      ((((hcg.comp (hcont y)).pow 2).div (hcD y)
        (fun z ↦ by linarith [hD1 y z])).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hD1 y z] : 0 < denomD _ _ _ _)]
        exact div_le_self (abs_nonneg _) (hD1 y z))

private lemma isUnit_one_sub_AMat_of_convex {ℓ : ℝ → ℝ} {α r σ : ℝ}
    (B : EOSSmoothBranch ℓ α r σ) (hgp : ∀ x, lossGp ℓ x ≤ 0)
    (hcont_h : Continuous (fun z ↦ B.h true (1 / 2) z))
    (hz₀ : ∃ z₀, lossG ℓ (B.h true (1 / 2) z₀) ≠ 0) :
    IsUnit (1 - AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
      (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)) := by
  have hsym : ∀ᵐ z ∂gaussianReal 0 1, B.h true (1 / 2) z = B.h false (1 / 2) z :=
    ae_of_all _ (equal_field_at_half_of_strictly_monotone B hgp)
  have hdet := det_one_sub_AMat_sym B hsym; dsimp only at hdet
  set J₁ := ∫ z, lossG ℓ (B.h true (1 / 2) z) / denomD σ (B.χ (1 / 2)) (1 / 2)
    (lossGp ℓ (B.h true (1 / 2) z)) ∂gaussianReal 0 1
  set J₂ := ∫ z, (lossG ℓ (B.h true (1 / 2) z)) ^ 2 / denomD σ (B.χ (1 / 2)) (1 / 2)
    (lossGp ℓ (B.h true (1 / 2) z)) ∂gaussianReal 0 1
  set K := ∫ z, (denomD σ (B.χ (1 / 2)) (1 / 2) (lossGp ℓ (B.h true (1 / 2) z)))⁻¹
    ∂gaussianReal 0 1
  have ⟨hcg, hcgp⟩ := continuous_lossG_gp B.contDiff_loss
  have hc0 : 0 ≤ σ ^ 2 * B.χ (1 / 2) * (1 / 2) := by
    nlinarith [(B.chi_pos _ B.half_mem_U).le, sq_nonneg σ]
  have hD1 : ∀ z, 1 ≤ denomD σ (B.χ (1 / 2)) (1 / 2) (lossGp ℓ (B.h true (1 / 2) z)) := fun z ↦ by
    rw [denomD_def]; nlinarith [hgp (B.h true (1 / 2) z), hc0]
  have hK : K ≤ 1 := by
    have hinv := B.integrable_inv_denomD_half true; rw [reweightFactor_half] at hinv
    simpa [K, probReal_univ] using integral_mono hinv (integrable_const (1 : ℝ))
      fun z ↦ inv_le_one_of_one_le₀ (hD1 z)
  have hJ₂ : 0 < J₂ := by
    obtain ⟨z₀, hz⟩ := hz₀
    have hi := B.integrable_gSq_div_denomD_half true; rw [reweightFactor_half] at hi
    exact integral_pos_of_cont_nonneg_pos (((hcg.comp hcont_h).pow 2).div
      (continuous_const.sub (continuous_const.mul (hcgp.comp hcont_h))) fun z ↦ by
        linarith [hD1 z]) (fun z ↦ div_nonneg (sq_nonneg _) (by linarith [hD1 z])) hi (z₀ := z₀)
      (div_pos (sq_pos_of_ne_zero hz) (by linarith [hD1 z₀]))
  have hpos : 0 < (1 - AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
      (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)).det := by
    rw [hdet]
    have hfac : 0 < α * (1 / 2 : ℝ) ^ 2 / B.Qtilde (1 / 2) ^ 2 :=
      div_pos (mul_pos B.alpha_pos (by norm_num)) (pow_pos (B.Qtilde_pos _ B.half_mem_U) 2)
    have h1 := mul_nonneg B.alpha_pos.le (sub_nonneg.mpr hK)
    have h2 : 0 < (σ ^ 2 + α * (1 - K)) * J₂ :=
      mul_pos (by linarith [sq_pos_of_pos B.sigma_pos]) hJ₂
    exact mul_pos hfac (by linarith [mul_nonneg B.alpha_pos.le (sq_nonneg J₁)])
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hpos.ne')

/-- Quadratic loss `ℓ(h) = (1 - h)^2 / 2` for Witness 1 (`α = 1, σ = 1, r = 1/5`). -/
noncomputable def quadLoss (h : ℝ) : ℝ := (1 - h) ^ 2 / 2
lemma quadLoss_def (h : ℝ) : quadLoss h = (1 - h) ^ 2 / 2 := by rfl

private lemma contDiff_quadLoss : ContDiff ℝ 2 quadLoss :=
  ((contDiff_const.sub contDiff_id).pow 2).div_const 2

private lemma lossG_quadLoss (x : ℝ) : lossG quadLoss x = 1 - x := by
  have hd : HasDerivAt quadLoss (-(1 - x)) x :=
    ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).pow 2).div_const 2).congr_deriv
      (by ring)
  rw [lossG_def, hd.deriv]; ring

private lemma lossGp_quadLoss (x : ℝ) : lossGp quadLoss x = -1 := by
  have hge : lossG quadLoss = fun t ↦ 1 - t := funext lossG_quadLoss
  rw [lossGp_def, hge]
  exact (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)).deriv

private noncomputable def qD (y : Bool) (s χ : ℝ) : ℝ := 1 + χ * reweightFactor s y
private noncomputable def qK (s χ : ℝ) : ℝ :=
  χ * ∑ y : Bool, classPriorProb (1 / 5) y * reweightFactor s y / qD y s χ
private noncomputable def qB (s χ : ℝ) : ℝ :=
  ∑ y : Bool, classPriorProb (1 / 5) y * reweightFactor s y ^ 2 / qD y s χ ^ 2
private noncomputable def qF (s χ : ℝ) : ℝ :=
  (1 + 2 * qK s χ) / χ ^ 2 - (1 + (1 + qK s χ) ^ 2) * qB s χ
private noncomputable def qPoly (χ : ℝ) : ℝ := 16 + 48 * χ + 40 * χ ^ 2 + 8 * χ ^ 3 - 2 * χ ^ 4

private lemma qK_eq (s χ : ℝ) :
    qK s χ = χ * ((1 / 5) * s / qD true s χ + (4 / 5) * (1 - s) / qD false s χ) := by
  simp only [qK, Fintype.sum_bool, classPriorProb_true, classPriorProb_false, reweightFactor_true,
    reweightFactor_false]; ring

private lemma qB_eq (s χ : ℝ) :
    qB s χ = (1 / 5) * s ^ 2 / qD true s χ ^ 2 + (4 / 5) * (1 - s) ^ 2 / qD false s χ ^ 2 := by
  simp only [qB, Fintype.sum_bool, classPriorProb_true, classPriorProb_false, reweightFactor_true,
    reweightFactor_false]; ring

private lemma qF_half {χ : ℝ} (hχ : χ ≠ 0) (h2 : 2 + χ ≠ 0) :
    qF (1 / 2) χ = qPoly χ / (χ ^ 2 * (2 + χ) ^ 4) := by
  dsimp only [qF, qK, qB, qD, qPoly]
  simp only [Fintype.sum_bool, reweightFactor_half, classPriorProb_true, classPriorProb_false]
  field_simp [hχ, h2]; ring

private lemma quadBranch_exists : ∃ B : EOSSmoothBranch quadLoss 1 (1 / 5) 1,
    6 < B.χ (1 / 2) ∧ B.χ (1 / 2) < 8 ∧ 0 < B.m (1 / 2) ∧ B.m (1 / 2) < 1 ∧
      (∀ z, B.h true (1 / 2) z =
        (B.χ (1 / 2) * (1 / 2) + z + B.m (1 / 2)) / (1 + B.χ (1 / 2) * (1 / 2))) ∧
      IsUnit (1 - AMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.Qtilde (1 / 2))
        (B.mtilde (1 / 2)) (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2)
        (fun y z ↦ B.h y (1 / 2) z)) := by
  have h6 : (0 : ℝ) < qPoly 6 := by dsimp [qPoly]; norm_num
  have h8 : qPoly 8 < 0 := by dsimp [qPoly]; norm_num
  obtain ⟨χ₀, hχ₀_mem, hχ₀_eq⟩ := intermediate_value_Icc' (by norm_num : (6 : ℝ) ≤ 8)
    (by rw [show qPoly = fun χ ↦ 16 + 48 * χ + 40 * χ ^ 2 + 8 * χ ^ 3 - 2 * χ ^ 4 from rfl]
        fun_prop : ContinuousOn qPoly (Icc 6 8)) ⟨h8.le, h6.le⟩
  have hχ₀ : χ₀ ∈ Ioo 6 8 := ⟨lt_of_le_of_ne hχ₀_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hχ₀_mem.2 (by rintro rfl; linarith)⟩
  have hχ₀_pos : 0 < χ₀ := by linarith [hχ₀.1]
  set W : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioi 0
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioi
  have hqD_pos : ∀ y, ∀ p ∈ W, 1 ≤ qD y p.1 p.2 := fun y p hp ↦ by
    have h0 : 0 < p.2 := hp.2
    cases y <;> simp only [qD, reweightFactor_true, reweightFactor_false]
    · linarith [mul_nonneg h0.le (by linarith [hp.1.1, hp.1.2] : 0 ≤ 1 - p.1)]
    · linarith [mul_nonneg h0.le hp.1.1.le]
  have hqD_cd (y : Bool) : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ qD y p.1 p.2) W := by
    cases y <;> simp only [qD, reweightFactor_true, reweightFactor_false] <;>
      exact (by fun_prop : ContDiff ℝ 1 _).contDiffOn
  have hqK_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ qK p.1 p.2) W := by
    simp_rw [qK_eq]
    refine contDiffOn_snd.mul (ContDiffOn.add ?_ ?_)
    · exact ((contDiffOn_const.mul contDiffOn_fst).div (hqD_cd true) fun p hp ↦
        by linarith [hqD_pos true p hp])
    · exact ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst)).div (hqD_cd false)
        fun p hp ↦ by linarith [hqD_pos false p hp])
  have hqB_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ qB p.1 p.2) W := by
    simp_rw [qB_eq]
    refine ContDiffOn.add ?_ ?_
    · exact ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).div ((hqD_cd true).pow 2) fun p hp ↦
        pow_ne_zero 2 (by linarith [hqD_pos true p hp]))
    · exact ((contDiffOn_const.mul ((contDiffOn_const.sub contDiffOn_fst).pow 2)).div
        ((hqD_cd false).pow 2) fun p hp ↦ pow_ne_zero 2 (by linarith [hqD_pos false p hp]))
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, qF p.1 p.2)
  have hΦ_cd : ContDiffAt ℝ 1 Φ ((1 / 2 : ℝ), χ₀) := by
    have hqF_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ qF p.1 p.2) W :=
      ((contDiffOn_const.add (contDiffOn_const.mul hqK_cd)).div (contDiffOn_snd.pow 2) fun p hp ↦
        pow_ne_zero 2 (ne_of_gt (hp.2 : 0 < p.2))).sub ((contDiffOn_const.add ((contDiffOn_const.add
          hqK_cd).pow 2)).mul hqB_cd)
    exact (contDiffOn_fst.prodMk hqF_cd).contDiffAt
      (hW.mem_nhds ⟨⟨by norm_num, by norm_num⟩, hχ₀_pos⟩)
  have hqF_at : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ qF p.1 p.2) ((1 / 2 : ℝ), χ₀) :=
    (hΦ_cd.differentiableAt (by simp)).snd
  set L := fderiv ℝ (fun p : ℝ × ℝ ↦ qF p.1 p.2) ((1 / 2 : ℝ), χ₀)
  set a := L (1, 0); set b := L (0, 1)
  have hd_qF : HasDerivAt (fun χ ↦ qF (1 / 2) χ)
      ((48 + 80 * χ₀ + 24 * χ₀ ^ 2 - 8 * χ₀ ^ 3) / (χ₀ ^ 2 * (2 + χ₀) ^ 4)) χ₀ := by
    have hP : HasDerivAt qPoly (48 + 80 * χ₀ + 24 * χ₀ ^ 2 - 8 * χ₀ ^ 3) χ₀ := by
      rw [show qPoly = fun χ ↦ 16 + 48 * χ + 40 * χ ^ 2 + 8 * χ ^ 3 - 2 * χ ^ 4 from rfl]
      exact (((((hasDerivAt_const χ₀ (16 : ℝ)).fun_add ((hasDerivAt_id' χ₀).const_mul 48)).fun_add
        (((hasDerivAt_id' χ₀).pow 2).const_mul 40)).fun_add
        (((hasDerivAt_id' χ₀).pow 3).const_mul 8)).fun_sub
        (((hasDerivAt_id' χ₀).pow 4).const_mul 2)).congr_deriv (by ring)
    have hDen : HasDerivAt (fun χ ↦ χ ^ 2 * (2 + χ) ^ 4)
        (2 * χ₀ * (2 + χ₀) ^ 4 + χ₀ ^ 2 * (4 * (2 + χ₀) ^ 3)) χ₀ :=
      (((hasDerivAt_id' χ₀).pow 2).fun_mul
        (((hasDerivAt_const χ₀ (2 : ℝ)).fun_add (hasDerivAt_id' χ₀)).pow 4)).congr_deriv (by simp)
    have hden0 : χ₀ ^ 2 * (2 + χ₀) ^ 4 ≠ 0 := by positivity
    refine ((hP.fun_div hDen hden0).congr_of_eventuallyEq (eventually_of_mem
      (isOpen_Ioi.mem_nhds hχ₀_pos) fun χ (hχ : 0 < χ) ↦
        qF_half hχ.ne' (by linarith))).congr_deriv ?_
    rw [hχ₀_eq]; field_simp [hden0]; ring
  have hb_eq : b = (48 + 80 * χ₀ + 24 * χ₀ ^ 2 - 8 * χ₀ ^ 3) / (χ₀ ^ 2 * (2 + χ₀) ^ 4) :=
    (hqF_at.hasFDerivAt.comp_hasDerivAt χ₀
      ((hasDerivAt_const χ₀ (1 / 2 : ℝ)).prodMk (hasDerivAt_id' χ₀))).unique hd_qF
  have hb_ne : b ≠ 0 := by
    rw [hb_eq]; apply div_ne_zero _ (by positivity)
    have : 0 ≤ (χ₀ - 6) * (χ₀ ^ 2 + 3 * χ₀ + 8) := by nlinarith [hχ₀.1]
    linarith
  let tri : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (b⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (fun ⟨u, v⟩ ↦ by ext <;> simp [hb_ne])
    (fun ⟨u, v⟩ ↦ by ext <;> simp; field_simp [hb_ne]; ring)
  have hΦ_fd : HasFDerivAt Φ (tri : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ((1 / 2 : ℝ), χ₀) := by
    refine hasFDerivAt_fst.prodMk ?_
    have hL : (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) = L := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
      conv_rhs => rw [hp, map_add, map_smul, map_smul]
      simp [a, b, smul_eq_mul, mul_comm]
    rw [hL]; exact hqF_at.hasFDerivAt
  let ψ := hΦ_cd.localInverse hΦ_fd one_ne_zero
  have hΦ0 : Φ ((1 / 2 : ℝ), χ₀) = ((1 / 2 : ℝ), (0 : ℝ)) := by
    dsimp [Φ]; ext
    · rfl
    · rw [qF_half hχ₀_pos.ne' (by linarith), hχ₀_eq, zero_div]
  have hψ_cd : ContDiffAt ℝ 1 ψ ((1 / 2 : ℝ), (0 : ℝ)) := by
    rw [← hΦ0]; exact hΦ_cd.to_localInverse hΦ_fd one_ne_zero
  have hψ0 : ψ ((1 / 2 : ℝ), (0 : ℝ)) = ((1 / 2 : ℝ), χ₀) := by
    rw [← hΦ0]; exact hΦ_cd.localInverse_apply_image hΦ_fd one_ne_zero
  obtain ⟨V, hV_nhds, hV_cd⟩ := hψ_cd.contDiffOn le_rfl (by simp)
  have h_inv : ∀ᶠ q in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), Φ (ψ q) = q := by
    rw [← hΦ0]; exact (hΦ_cd.hasStrictFDerivAt hΦ_fd one_ne_zero).eventually_right_inverse
  have h_range : ∀ᶠ q in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ψ q ∈ Ioo 0 1 ×ˢ Ioo 6 8 :=
    hψ_cd.continuousAt.eventually_mem (by
      rw [hψ0]; exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by norm_num, by norm_num⟩, hχ₀⟩)
  let S : Set ℝ := {s : ℝ | (s, (0 : ℝ)) ∈ interior V ∧ Φ (ψ (s, (0 : ℝ))) = (s, (0 : ℝ)) ∧
    ψ (s, (0 : ℝ)) ∈ Ioo 0 1 ×ˢ Ioo 6 8}
  let U : Set ℝ := interior S
  have hU_half : (1 / 2 : ℝ) ∈ U := mem_interior_iff_mem_nhds.mpr
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (Filter.Eventually.and (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV_nhds))
        (h_inv.and h_range)))
  let χ : ℝ → ℝ := fun s ↦ (ψ (s, 0)).2
  let m : ℝ → ℝ := fun s ↦ qK s (χ s) / (1 + qK s (χ s))
  let Qtilde : ℝ → ℝ := fun s ↦ (χ s)⁻¹
  let mtilde : ℝ → ℝ := fun s ↦ m s / χ s
  let chitilde : ℝ → ℝ := fun s ↦ Qtilde s ^ 2 - mtilde s ^ 2
  let h : Bool → ℝ → ℝ → ℝ := fun y s z ↦ (χ s * reweightFactor s y + z + m s) / qD y s (χ s)
  have hU_mem : ∀ s ∈ U, s ∈ Ioo 0 1 ∧ χ s ∈ Ioo 6 8 ∧ qF s (χ s) = 0 ∧
      (s, (0 : ℝ)) ∈ interior V := fun s hs ↦ by
    have hs' := interior_subset hs
    have hψ1 : (ψ (s, 0)).1 = s := congr_arg Prod.fst hs'.2.1
    have hψ2 : qF (ψ (s, 0)).1 (ψ (s, 0)).2 = 0 := congr_arg Prod.snd hs'.2.1
    rw [hψ1] at hψ2
    exact ⟨⟨by linarith [hs'.2.2.1.1, hψ1], by linarith [hs'.2.2.1.2, hψ1]⟩,
      hs'.2.2.2, hψ2, hs'.1⟩
  have hχ_half : χ (1 / 2) = χ₀ := by dsimp [χ]; rw [hψ0]
  have hqD_U : ∀ y, ∀ s ∈ U, 1 ≤ qD y s (χ s) := fun y s hs ↦
    hqD_pos y (s, χ s) ⟨(hU_mem s hs).1, mem_Ioi.mpr (by linarith [(hU_mem s hs).2.1.1])⟩
  have hqK_pos : ∀ s ∈ U, 0 < qK s (χ s) := fun s hs ↦ by
    rw [qK_eq]; have hs1 := (hU_mem s hs).1; have hχ1 := (hU_mem s hs).2.1.1
    have hD1 := hqD_U true s hs; have hD2 := hqD_U false s hs
    have h1s : 0 < 1 - s := by linarith [hs1.2]
    have hs0 : 0 < s := hs1.1
    positivity
  have hdiff_χ : ∀ s ∈ U, DifferentiableAt ℝ χ s := fun s hs ↦ by
    have hψ_at := ((hV_cd.mono interior_subset).differentiableOn (by simp) (s, 0)
      (hU_mem s hs).2.2.2).differentiableAt (isOpen_interior.mem_nhds (hU_mem s hs).2.2.2)
    exact (hψ_at.comp s ((differentiableAt_id (x := s)).prodMk (differentiableAt_const 0))).snd
  have hdiff_qD : ∀ y, ∀ s ∈ U, DifferentiableAt ℝ (fun t ↦ qD y t (χ t)) s := fun y s hs ↦ by
    cases y <;> simp only [qD, reweightFactor_true, reweightFactor_false]
    · exact (differentiableAt_const 1).add ((hdiff_χ s hs).mul
        ((differentiableAt_const 1).sub (differentiableAt_id (x := s))))
    · exact (differentiableAt_const 1).add ((hdiff_χ s hs).mul (differentiableAt_id (x := s)))
  have hdiff_m : ∀ s ∈ U, DifferentiableAt ℝ m s := fun s hs ↦ by
    have hqK_d : DifferentiableAt ℝ (fun t ↦ qK t (χ t)) s := by
      simp_rw [qK_eq]; refine (hdiff_χ s hs).mul (DifferentiableAt.add ?_ ?_)
      · exact ((differentiableAt_const _).mul (differentiableAt_id (x := s))).div
          (hdiff_qD true s hs) (by linarith [hqD_U true s hs])
      · exact ((differentiableAt_const _).mul ((differentiableAt_const 1).sub
          (differentiableAt_id (x := s)))).div (hdiff_qD false s hs)
          (by linarith [hqD_U false s hs])
    exact hqK_d.div ((differentiableAt_const 1).add hqK_d) (by linarith [hqK_pos s hs])
  have hdiff_h : ∀ y z, ∀ s ∈ U, DifferentiableAt ℝ (fun t ↦ h y t z) s := fun y z s hs ↦
    ((((hdiff_χ s hs).mul (hasDerivAt_reweightFactor y s).differentiableAt).add
      (differentiableAt_const z)).add (hdiff_m s hs)).div (hdiff_qD y s hs)
      (by linarith [hqD_U y s hs])
  have hcont_h : ∀ y, Continuous (fun z ↦ h y (1 / 2) z) := fun y ↦ by dsimp [h]; fun_prop
  let a0 (y : Bool) (s : ℝ) : ℝ := -1 / qD y s (χ s)
  let b0 (y : Bool) (s : ℝ) : ℝ := (1 - m s) / qD y s (χ s)
  have h_aff (y : Bool) {s : ℝ} (hs : s ∈ U) (z : ℝ) :
      lossG quadLoss (h y s z) = a0 y s * z + b0 y s := by
    have hDne : qD y s (χ s) ≠ 0 := by linarith [hqD_U y s hs]
    rw [lossG_quadLoss]; dsimp [h, a0, b0, qD] at *; field_simp [hDne]; ring
  have ha0 (y : Bool) : DifferentiableAt ℝ (a0 y) (1 / 2) :=
    (differentiableAt_const (-1)).div (hdiff_qD y _ hU_half) (by linarith [hqD_U y _ hU_half])
  have hb0 (y : Bool) : DifferentiableAt ℝ (b0 y) (1 / 2) :=
    ((differentiableAt_const 1).sub (hdiff_m _ hU_half)).div (hdiff_qD y _ hU_half)
      (by linarith [hqD_U y _ hU_half])
  have hd_h (y : Bool) (z : ℝ) : deriv (fun t ↦ h y t z) (1 / 2) =
      -(deriv (a0 y) (1 / 2) * z + deriv (b0 y) (1 / 2)) := by
    have heqh : (fun t ↦ h y t z) =ᶠ[𝓝 (1 / 2)] fun t ↦ 1 - (a0 y t * z + b0 y t) :=
      eventually_of_mem (isOpen_interior.mem_nhds hU_half) fun s hs ↦ by
        linarith [h_aff y hs z, lossG_quadLoss (h y s z)]
    exact (((hasDerivAt_const (1 / 2 : ℝ) 1).fun_sub (((ha0 y).hasDerivAt.mul_const z).fun_add
      (hb0 y).hasDerivAt)).congr_of_eventuallyEq heqh).congr_deriv (by ring) |>.deriv
  have h1z : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2z : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (integrable_abs_pow_gaussian 2).congr (Eventually.of_forall fun z ↦ sq_abs z)
  have hint_g : ∀ y, Integrable (fun z ↦ lossG quadLoss (h y (1 / 2) z)) (gaussianReal 0 1) :=
    fun y ↦ ((h1z.const_mul (a0 y (1 / 2))).add (integrable_const (b0 y (1 / 2)))).congr
      (ae_of_all _ fun z ↦ (h_aff y hU_half z).symm)
  have hint_g2 : ∀ y, Integrable (fun z ↦ (lossG quadLoss (h y (1 / 2) z)) ^ 2)
      (gaussianReal 0 1) := fun y ↦ by
    have heq : (fun z ↦ (lossG quadLoss (h y (1 / 2) z)) ^ 2) = fun z ↦
        a0 y (1 / 2) ^ 2 * z ^ 2 + (2 * a0 y (1 / 2) * b0 y (1 / 2) * z + b0 y (1 / 2) ^ 2) :=
      funext fun z ↦ by rw [h_aff y hU_half z]; ring
    rw [heq]; exact (h2z.const_mul _).add ((h1z.const_mul _).add (integrable_const _))
  obtain ⟨hDnz, hDinv, hDg, hDg2⟩ := convex_denomD_integrable (χ := χ) contDiff_quadLoss
    (fun x ↦ by rw [lossGp_quadLoss]; norm_num) (by linarith [hχ₀.1, hχ_half])
    hcont_h hint_g hint_g2
  let B : EOSSmoothBranch quadLoss 1 (1 / 5) 1 :=
    { U := U, U_open := isOpen_interior, half_mem_U := hU_half, alpha_pos := one_pos,
      sigma_pos := one_pos, r_mem := ⟨by norm_num, by norm_num⟩, contDiff_loss := contDiff_quadLoss,
      Qtilde := Qtilde, chitilde := chitilde, mtilde := mtilde, χ := χ, m := m, h := h,
      Qtilde_pos := fun s hs ↦ inv_pos.mpr (by linarith [(hU_mem s hs).2.1.1]),
      chi_pos := fun s hs ↦ by linarith [(hU_mem s hs).2.1.1],
      Qtilde_sq := fun s _ ↦ by dsimp [Qtilde, mtilde, chitilde]; ring,
      m_eq := fun s hs ↦ by
        have hχne : χ s ≠ 0 := by linarith [(hU_mem s hs).2.1.1]
        dsimp [Qtilde, mtilde]; field_simp [hχne],
      chi_eq := fun s _ ↦ by dsimp [Qtilde]; rw [inv_inv],
      h_eq := fun y s hs z ↦ by
        have hDne : qD y s (χ s) ≠ 0 := by linarith [hqD_U y s hs]
        rw [lossG_quadLoss]; dsimp [h, qD] at *; field_simp [hDne]; ring,
      mtilde_eq := fun s hs ↦ by
        have h1k : 1 + qK s (χ s) ≠ 0 := by linarith [hqK_pos s hs]
        have hχne : χ s ≠ 0 := by linarith [(hU_mem s hs).2.1.1]
        have hint (y : Bool) : ∫ z, lossG quadLoss (h y s z) ∂gaussianReal 0 1 =
            (1 - m s) / qD y s (χ s) := by
          simp_rw [h_aff y hs, integral_affine_gaussian]; dsimp only [b0]
        simp_rw [hint]
        have hsum : ∑ y : Bool, classPriorProb (1 / 5) y * reweightFactor s y *
            ((1 - m s) / qD y s (χ s)) = (1 - m s) * (qK s (χ s) / χ s) := by
          simp only [qK, Fintype.sum_bool]; field_simp [hχne]
        rw [one_mul, hsum]; dsimp [mtilde, m]; field_simp [h1k, hχne]; ring,
      chitilde_eq := fun s hs ↦ by
        have hχne : χ s ≠ 0 := by linarith [(hU_mem s hs).2.1.1]
        have h1k : 1 + qK s (χ s) ≠ 0 := by linarith [hqK_pos s hs]
        have hint (y : Bool) : ∫ z, (lossG quadLoss (h y s z)) ^ 2 ∂gaussianReal 0 1 =
            (1 + (1 - m s) ^ 2) / qD y s (χ s) ^ 2 := by
          have hDne : qD y s (χ s) ≠ 0 := by linarith [hqD_U y s hs]
          simp_rw [h_aff y hs, integral_quad_gaussian]; dsimp [a0, b0]; field_simp [hDne]
        simp_rw [hint]
        have hF0 := (hU_mem s hs).2.2.1; dsimp [qF] at hF0
        have hm1 : 1 - m s = 1 / (1 + qK s (χ s)) := by dsimp [m]; field_simp [h1k]; ring
        have hsum : (∑ y : Bool, classPriorProb (1 / 5) y * reweightFactor s y ^ 2 *
            ((1 + (1 - m s) ^ 2) / qD y s (χ s) ^ 2)) = (1 + (1 - m s) ^ 2) * qB s (χ s) := by
          simp only [qB, Fintype.sum_bool]; ring
        rw [one_pow, one_mul, one_mul, hsum, hm1]; dsimp [chitilde, Qtilde, mtilde, m]
        have hqB : qB s (χ s) = (1 + 2 * qK s (χ s)) /
            (χ s ^ 2 * (1 + (1 + qK s (χ s)) ^ 2)) := by
          have hden : 1 + (1 + qK s (χ s)) ^ 2 ≠ 0 := by positivity
          field_simp [hχne, hden] at hF0 ⊢; linarith
        rw [hqB]; field_simp [hχne, h1k]; ring,
      diff_m := hdiff_m _ hU_half, diff_χ := hdiff_χ _ hU_half, diff_h := hdiff_h,
      integrable_g_half := hint_g, integrable_gSq_half := hint_g2,
      hasDerivAt_int_g := fun y ↦ by
        have hh_int : (fun s ↦ ∫ z, lossG quadLoss (h y s z) ∂gaussianReal 0 1) =ᶠ[𝓝 (1 / 2)]
            b0 y := eventually_of_mem (isOpen_interior.mem_nhds hU_half) fun s hs ↦ by
          simp_rw [h_aff y hs, integral_affine_gaussian]
        simp_rw [lossGp_quadLoss, hd_h y]
        have heq : (fun z ↦ (-1 : ℝ) * -(deriv (a0 y) (1 / 2) * z + deriv (b0 y) (1 / 2))) =
            fun z ↦ deriv (a0 y) (1 / 2) * z + deriv (b0 y) (1 / 2) := funext fun z ↦ by ring
        rw [heq, integral_affine_gaussian]; exact (hb0 y).hasDerivAt.congr_of_eventuallyEq hh_int,
      hasDerivAt_int_gSq := fun y ↦ by
        have hh_int : (fun s ↦ ∫ z, (lossG quadLoss (h y s z)) ^ 2 ∂gaussianReal 0 1) =ᶠ[𝓝 (1 / 2)]
            fun s ↦ a0 y s ^ 2 + b0 y s ^ 2 :=
          eventually_of_mem (isOpen_interior.mem_nhds hU_half) fun s hs ↦ by
            simp_rw [h_aff y hs, integral_quad_gaussian]
        simp_rw [lossGp_quadLoss, hd_h y, h_aff y hU_half]
        have hint_lhs : (fun z ↦ 2 * (a0 y (1 / 2) * z + b0 y (1 / 2)) *
            (-1 * -(deriv (a0 y) (1 / 2) * z + deriv (b0 y) (1 / 2)))) = fun z ↦
            2 * a0 y (1 / 2) * deriv (a0 y) (1 / 2) * z ^ 2 + (2 * (a0 y (1 / 2) *
            deriv (b0 y) (1 / 2) + b0 y (1 / 2) * deriv (a0 y) (1 / 2)) * z +
            2 * b0 y (1 / 2) * deriv (b0 y) (1 / 2)) := funext fun z ↦ by ring
        have hv : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_quad_gaussian 1 0
        rw [hint_lhs, integral_add (h2z.const_mul _)
            ((h1z.const_mul _).fun_add (integrable_const _)),
          integral_const_mul, hv, integral_affine_gaussian]
        exact ((((ha0 y).hasDerivAt.pow 2).fun_add ((hb0 y).hasDerivAt.pow 2)).congr_deriv
          (by ring)).congr_of_eventuallyEq hh_int,
      denomD_ne_zero_ae := hDnz, integrable_inv_denomD_half := hDinv,
      integrable_g_div_denomD_half := hDg, integrable_gSq_div_denomD_half := hDg2 }
  have hm0 : 0 < B.m (1 / 2) :=
    div_pos (hqK_pos _ hU_half) (by linarith [hqK_pos _ hU_half])
  have hm1 : B.m (1 / 2) < 1 := by
    dsimp [B, m]; rw [div_lt_one (by linarith [hqK_pos _ hU_half])]; linarith [hqK_pos _ hU_half]
  refine ⟨B, by linarith [hχ₀.1, hχ_half], by linarith [hχ₀.2, hχ_half], hm0, hm1,
    fun z ↦ by dsimp [B, h, qD]; rw [reweightFactor_half], ?_⟩
  refine isUnit_one_sub_AMat_of_convex B (fun x ↦ by rw [lossGp_quadLoss]; norm_num) (hcont_h true)
    ⟨0, ?_⟩
  rw [lossG_quadLoss]; dsimp [B, h, qD]; rw [reweightFactor_half]
  have hD : 0 < 1 + χ (1 / 2) * (1 / 2) := by linarith [hχ₀.1, hχ_half]
  intro heq; have h1 : (χ (1 / 2) * (1 / 2) + 0 + m (1 / 2)) / (1 + χ (1 / 2) * (1 / 2)) = 1 := by
    linarith
  rw [div_eq_one_iff_eq hD.ne'] at h1; linarith

/-- Witness 1 (quadratic loss): `EOSSmoothBranch quadLoss 1 (1/5) 1` satisfies `IsEOSSolution`
on `B.U`, `IsUnit (1 - A)`, and `deriv B.m (1 / 2) = 0`. -/
theorem quadratic_witness_exists : ∃ B : EOSSmoothBranch quadLoss 1 (1 / 5) 1,
    (∀ s ∈ B.U, IsEOSSolution quadLoss 1 0 s (1 / 5) 1 1 (B.Qtilde s) (B.chitilde s) (B.mtilde s)
      (B.χ s) (B.m s) (fun y z ↦ B.v y s z)) ∧
    IsUnit (1 - AMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.Qtilde (1 / 2))
      (B.mtilde (1 / 2)) (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z)) ∧
    deriv B.m (1 / 2) = 0 := by
  obtain ⟨B, _, _, _, _, _, hunit⟩ := quadBranch_exists
  exact ⟨B, fun s hs ↦ toIsEOSSolution B hs, hunit,
    deriv_m_at_half_eq_zero B (ae_of_all _ (equal_field_at_half_of_strictly_monotone B
      (fun x ↦ by rw [lossGp_quadLoss]; norm_num))) hunit⟩

/-! ### Section 4: Appendix C Printed-Discrepancy Disproofs (Eqs. 69c, 69d, 74, 76f, 76h) -/

private lemma quadBranch_sym_setup :
    ∃ B : EOSSmoothBranch quadLoss 1 (1 / 5) 1,
      6 < B.χ (1 / 2) ∧ B.χ (1 / 2) < 8 ∧ 0 < B.m (1 / 2) ∧ B.m (1 / 2) < 1 ∧
      (∀ z, B.h true (1 / 2) z = (B.χ (1 / 2) * (1 / 2) + z + B.m (1 / 2)) /
        (1 + B.χ (1 / 2) * (1 / 2))) ∧
      (∀ z, B.h true (1 / 2) z = B.h false (1 / 2) z) ∧
      IsUnit (1 - AMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.Qtilde (1 / 2))
        (B.mtilde (1 / 2)) (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2)
        (fun y z ↦ B.h y (1 / 2) z)) := by
  obtain ⟨B, hχ6, hχ8, hm0, hm1, hht, hunit⟩ := quadBranch_exists
  exact ⟨B, hχ6, hχ8, hm0, hm1, hht, equal_field_at_half_of_strictly_monotone B
    (fun x ↦ by rw [lossGp_quadLoss]; norm_num), hunit⟩

private lemma quadBranch_sym_I1_J1 {B : EOSSmoothBranch quadLoss 1 (1 / 5) 1}
    (hD0 : 1 + B.χ (1 / 2) * (1 / 2) ≠ 0) (hht : ∀ z, B.h true (1 / 2) z =
      (B.χ (1 / 2) * (1 / 2) + z + B.m (1 / 2)) / (1 + B.χ (1 / 2) * (1 / 2))) :
    let D₀ := 1 + B.χ (1 / 2) * (1 / 2)
    (∀ z, denomD 1 (B.χ (1 / 2)) (1 / 2) (lossGp quadLoss (B.h true (1 / 2) z)) = D₀) ∧
    (∫ z, lossG quadLoss (B.h true (1 / 2) z) ∂gaussianReal 0 1 = (1 - B.m (1 / 2)) / D₀) ∧
    (∫ z, lossG quadLoss (B.h true (1 / 2) z) / denomD 1 (B.χ (1 / 2)) (1 / 2)
      (lossGp quadLoss (B.h true (1 / 2) z)) ∂gaussianReal 0 1 = (1 - B.m (1 / 2)) / D₀ ^ 2) := by
  dsimp only
  have hD_eq : ∀ z, denomD 1 (B.χ (1 / 2)) (1 / 2) (lossGp quadLoss (B.h true (1 / 2) z)) =
      1 + B.χ (1 / 2) * (1 / 2) := fun z ↦ by rw [denomD_def, lossGp_quadLoss]; ring
  have hI₁ : ∫ z, lossG quadLoss (B.h true (1 / 2) z) ∂gaussianReal 0 1 =
      (1 - B.m (1 / 2)) / (1 + B.χ (1 / 2) * (1 / 2)) := by
    have heq : (fun z ↦ lossG quadLoss (B.h true (1 / 2) z)) = fun z ↦
        (-1 / (1 + B.χ (1 / 2) * (1 / 2))) * z +
          (1 - B.m (1 / 2)) / (1 + B.χ (1 / 2) * (1 / 2)) := funext fun z ↦ by
      have h2 : 2 + B.χ (1 / 2) ≠ 0 := by intro h; apply hD0; linarith
      rw [lossG_quadLoss, hht]; field_simp [hD0, h2]; ring
    rw [heq, integral_affine_gaussian]
  refine ⟨hD_eq, hI₁, ?_⟩
  simp_rw [hD_eq, integral_div, hI₁]; rw [div_div, ← sq]

/-- Counterexample showing printed Eq. (69c) (`1 - σ χ s_y g'`) differs from `denomD`
and violates line 1644 at `σ = 2, χ = 1, s_y = 1/2, g' = -1`. -/
theorem printed_D_eq_counterexample :
    ∃ σ χ s_y gp : ℝ, 0 < σ ∧ 0 < χ ∧ 0 < s_y ∧ s_y ≤ 1 ∧ gp ≠ 0 ∧
      1 - σ * χ * s_y * gp ≠ denomD σ χ s_y gp ∧
      gp / (1 - σ * χ * s_y * gp) ≠
        (-1 + (1 - σ * χ * s_y * gp)⁻¹) / (σ ^ 2 * χ * s_y) := by
  refine ⟨2, 1, 1 / 2, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩ <;> norm_num [denomD_def]

/-- Counterexample showing printed Eq. (69d) for `c_2` (missing `2 σ^2`) disagrees with
`cVec ... 1` on a smooth quadratic-loss EOS branch (`σ = 1, α = 1, r = 1/5`). -/
theorem printed_c2_counterexample :
    ∃ (ℓ : ℝ → ℝ) (α r σ : ℝ) (B : EOSSmoothBranch ℓ α r σ),
      r ∈ Set.Ioo 0 1 ∧ r ≠ 1 / 2 ∧ (∀ z, B.h true (1 / 2) z = B.h false (1 / 2) z) ∧
      IsUnit (1 - AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
        (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)) ∧
      α * ∑ y : Bool, labelSign y * classPriorProb r y * reweightFactor (1 / 2) y *
        ∫ z, (lossG ℓ (B.h y (1 / 2) z)) ^ 2 / denomD σ (B.χ (1 / 2)) (reweightFactor (1 / 2) y)
          (lossGp ℓ (B.h y (1 / 2) z)) ∂gaussianReal 0 1 ≠
      cVec (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) 1 := by
  obtain ⟨B, hχ6, _, _, _, hht, hsym_pt, hunit⟩ := quadBranch_sym_setup
  refine ⟨quadLoss, 1, 1 / 5, 1, B, ⟨by norm_num, by norm_num⟩, by norm_num, hsym_pt, hunit, ?_⟩
  have hc1 := (symmetric_point_simplifications B (ae_of_all _ hsym_pt)).2.2.2.2.1
  set J₂ := ∫ z, (lossG quadLoss (B.h true (1 / 2) z)) ^ 2 / denomD 1 (B.χ (1 / 2)) (1 / 2)
    (lossGp quadLoss (B.h true (1 / 2) z)) ∂gaussianReal 0 1
  have hD : ∀ z, 0 < denomD 1 (B.χ (1 / 2)) (1 / 2) (lossGp quadLoss (B.h true (1 / 2) z)) :=
    fun z ↦ by rw [denomD_def, lossGp_quadLoss]; linarith
  have hD0 : 0 < 1 + B.χ (1 / 2) * (1 / 2) := by linarith
  have hJ₂ : 0 < J₂ := integral_pos_of_cont_nonneg_pos
    (by simp_rw [lossG_quadLoss, lossGp_quadLoss, hht]; fun_prop)
    (fun z ↦ div_nonneg (sq_nonneg _) (hD z).le)
    (by simpa [reweightFactor_half] using B.integrable_gSq_div_denomD_half true) (z₀ := 0)
    (div_pos (sq_pos_of_ne_zero (by
      rw [lossG_quadLoss, hht 0]; intro heq
      have h1 : (B.χ (1 / 2) * (1 / 2) + 0 + B.m (1 / 2)) / (1 + B.χ (1 / 2) * (1 / 2)) = 1 := by
        linarith
      rw [div_eq_one_iff_eq hD0.ne'] at h1; linarith)) (hD 0))
  have hprint : 1 * ∑ y : Bool, labelSign y * classPriorProb (1 / 5) y *
        reweightFactor (1 / 2) y * ∫ z, (lossG quadLoss (B.h y (1 / 2) z)) ^ 2 /
          denomD 1 (B.χ (1 / 2)) (reweightFactor (1 / 2) y)
            (lossGp quadLoss (B.h y (1 / 2) z)) ∂gaussianReal 0 1 = -(3 / 10 : ℝ) * J₂ := by
    have heq (F : ℝ → ℝ) : ∫ z, F (B.h false (1 / 2) z) ∂gaussianReal 0 1 =
        ∫ z, F (B.h true (1 / 2) z) ∂gaussianReal 0 1 :=
      integral_congr_ae ((ae_of_all _ hsym_pt).mono fun z hz ↦ by dsimp; rw [hz])
    rw [Fintype.sum_bool, reweightFactor_half, reweightFactor_half,
      heq (fun x ↦ (lossG quadLoss x) ^ 2 / denomD 1 (B.χ (1 / 2)) (1 / 2) (lossGp quadLoss x))]
    simp only [labelSign_true, labelSign_false, classPriorProb_true, classPriorProb_false]
    change _ = -(3 / 10 : ℝ) * _; ring
  rw [hprint, hc1]; linarith

/-- Counterexample showing printed Eq. (76f) (`g'` for `g`, missing `s`) disagrees
with `T_{12}`. -/
theorem printed_T12_sym_counterexample :
    ∃ (ℓ : ℝ → ℝ) (α r σ : ℝ) (B : EOSSmoothBranch ℓ α r σ),
      r ∈ Set.Ioo 0 1 ∧ r ≠ 1 / 2 ∧ (∀ z, B.h true (1 / 2) z = B.h false (1 / 2) z) ∧
      IsUnit (1 - AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
        (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)) ∧
      (α / B.χ (1 / 2)) * (-∫ z, lossGp ℓ (B.h true (1 / 2) z) ∂gaussianReal 0 1 +
        ∫ z, lossGp ℓ (B.h true (1 / 2) z) / denomD σ (B.χ (1 / 2)) (1 / 2)
          (lossGp ℓ (B.h true (1 / 2) z)) ∂gaussianReal 0 1) ≠
      TMat (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) 0 1 := by
  obtain ⟨B, hχ6, _, _, hm1, hht, hsym_pt, hunit⟩ := quadBranch_sym_setup
  refine ⟨quadLoss, 1, 1 / 5, 1, B, ⟨by norm_num, by norm_num⟩, by norm_num, hsym_pt, hunit, ?_⟩
  have hT12 := (symmetric_point_simplifications B (ae_of_all _ hsym_pt)).2.2.2.2.2.2.1
  set D₀ := 1 + B.χ (1 / 2) * (1 / 2)
  have hD0 : 1 < D₀ := by dsimp [D₀]; linarith
  obtain ⟨hD_eq, hI₁, hJ₁⟩ := quadBranch_sym_I1_J1 (by linarith) hht
  have htrue : TMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z) 0 1 < 0 := by
    rw [hT12, hI₁, hJ₁]
    have hlt : (1 - B.m (1 / 2)) / D₀ ^ 2 < (1 - B.m (1 / 2)) / D₀ :=
      div_lt_div_of_pos_left (by linarith) (by linarith) (lt_self_pow₀ hD0 one_lt_two)
    have hneg : -(1 - B.m (1 / 2)) / D₀ + (1 - B.m (1 / 2)) / D₀ ^ 2 < 0 := by
      rw [neg_div]; linarith
    have hfac : 0 < (1 * (1 / 2 : ℝ)) / B.χ (1 / 2) := by positivity
    nlinarith
  have hprint : 0 < (1 / B.χ (1 / 2)) * (-∫ z, lossGp quadLoss (B.h true (1 / 2) z)
      ∂gaussianReal 0 1 + ∫ z, lossGp quadLoss (B.h true (1 / 2) z) / denomD 1 (B.χ (1 / 2))
        (1 / 2) (lossGp quadLoss (B.h true (1 / 2) z)) ∂gaussianReal 0 1) := by
    simp only [lossGp_quadLoss, denomD_def, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have h1 : (1 : ℝ) / D₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hpos : 0 < -(-1 : ℝ) + (-1 : ℝ) / (1 - 1 ^ 2 * B.χ (1 / 2) * (1 / 2) * -1) := by
      have : 1 - 1 ^ 2 * B.χ (1 / 2) * (1 / 2) * (-1 : ℝ) = D₀ := by dsimp [D₀]; ring
      rw [this, neg_div]; linarith
    exact mul_pos (div_pos one_pos (by linarith)) hpos
  linarith

/-- Counterexample showing printed Eq. (76h) (`g'^2` for `g^2`, missing `s^2`) disagrees
with `T_{22}`. -/
theorem printed_T22_sym_counterexample :
    ∃ (ℓ : ℝ → ℝ) (α r σ : ℝ) (B : EOSSmoothBranch ℓ α r σ),
      r ∈ Set.Ioo 0 1 ∧ r ≠ 1 / 2 ∧ (∀ z, B.h true (1 / 2) z = B.h false (1 / 2) z) ∧
      IsUnit (1 - AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
        (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)) ∧
      (2 * σ ^ 2 * α / B.χ (1 / 2)) * (-∫ z, (lossGp ℓ (B.h true (1 / 2) z)) ^ 2 ∂gaussianReal 0 1 +
        ∫ z, (lossGp ℓ (B.h true (1 / 2) z)) ^ 2 / denomD σ (B.χ (1 / 2)) (1 / 2)
          (lossGp ℓ (B.h true (1 / 2) z)) ∂gaussianReal 0 1) ≠
      TMat (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) 1 1 := by
  obtain ⟨B, hχ6, _, hm0, hm1, hht, hsym_pt, hunit⟩ := quadBranch_sym_setup
  refine ⟨quadLoss, 1, 1 / 5, 1, B, ⟨by norm_num, by norm_num⟩, by norm_num, hsym_pt, hunit, ?_⟩
  have hT22 := (symmetric_point_simplifications B (ae_of_all _ hsym_pt)).2.2.2.2.2.2.2.2.1
  set D₀ := 1 + B.χ (1 / 2) * (1 / 2)
  have hD0 : 4 < D₀ := by dsimp [D₀]; linarith
  have hχne : B.χ (1 / 2) ≠ 0 := by linarith
  have hD0ne : D₀ ≠ 0 := by linarith
  obtain ⟨hD_eq, _, _⟩ := quadBranch_sym_I1_J1 hD0ne hht
  set I₂ := ∫ z, (lossG quadLoss (B.h true (1 / 2) z)) ^ 2 ∂gaussianReal 0 1
  have hI₂_eq : I₂ = (1 + (1 - B.m (1 / 2)) ^ 2) / D₀ ^ 2 := by
    have heq : (fun z ↦ (lossG quadLoss (B.h true (1 / 2) z)) ^ 2) =
        fun z ↦ ((-1 / D₀) * z + (1 - B.m (1 / 2)) / D₀) ^ 2 := funext fun z ↦ by
      rw [lossG_quadLoss, hht]; dsimp [D₀]; field_simp [hD0ne]; ring
    dsimp [I₂]; rw [heq, integral_quad_gaussian]; field_simp [hD0ne]
  have hI₂_lt : I₂ < 1 := by
    rw [hI₂_eq, div_lt_one (by positivity)]; nlinarith [hm0, hm1]
  have hJ₂ : ∫ z, (lossG quadLoss (B.h true (1 / 2) z)) ^ 2 / denomD 1 (B.χ (1 / 2)) (1 / 2)
      (lossGp quadLoss (B.h true (1 / 2) z)) ∂gaussianReal 0 1 = I₂ / D₀ := by
    dsimp [I₂, D₀]; simp_rw [hD_eq, integral_div]
  have hprint_eq : (2 * 1 ^ 2 * 1 / B.χ (1 / 2)) * (-∫ z, (lossGp quadLoss (B.h true (1 / 2) z)) ^ 2
      ∂gaussianReal 0 1 + ∫ z, (lossGp quadLoss (B.h true (1 / 2) z)) ^ 2 / denomD 1 (B.χ (1 / 2))
        (1 / 2) (lossGp quadLoss (B.h true (1 / 2) z)) ∂gaussianReal 0 1) = -(1 / D₀) := by
    simp only [lossGp_quadLoss, denomD_def, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hden : 1 - 1 ^ 2 * B.χ (1 / 2) * (1 / 2) * (-1 : ℝ) = D₀ := by dsimp [D₀]; ring
    rw [hden]; dsimp [D₀]; field_simp [hχne, hD0ne]; ring
  have htrue_eq : TMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z) 1 1 = -(I₂ / 4) / D₀ := by
    rw [hT22, hJ₂]; dsimp [D₀]; field_simp [hχne, hD0ne]; ring
  rw [hprint_eq, htrue_eq, neg_div]
  have hlt : (I₂ / 4) / D₀ < 1 / D₀ := div_lt_div_of_pos_right (by linarith) (by linarith)
  linarith

/-- Counterexample showing printed Eq. (74) (`\tilde{T} T c` for `b = \tilde{T} c`)
disagrees with `bVec` on a smooth quadratic-loss EOS branch (`σ = 1, α = 1, r = 1/5`). -/
theorem printed_b_eq_counterexample :
    ∃ (ℓ : ℝ → ℝ) (α r σ : ℝ) (B : EOSSmoothBranch ℓ α r σ),
      r ∈ Set.Ioo 0 1 ∧ r ≠ 1 / 2 ∧ (∀ z, B.h true (1 / 2) z = B.h false (1 / 2) z) ∧
      IsUnit (1 - AMat (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
        (B.chitilde (1 / 2)) (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)) ∧
      TtildeMat (B.Qtilde (1 / 2)) (B.mtilde (1 / 2)) (B.chitilde (1 / 2)) *ᵥ
        (TMat (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) *ᵥ
          cVec (lossG ℓ) (lossGp ℓ) α r σ (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)) ≠
      bVec (lossG ℓ) (lossGp ℓ) α r σ (B.Qtilde (1 / 2)) (B.mtilde (1 / 2)) (B.chitilde (1 / 2))
        (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) := by
  obtain ⟨B, hχ6, _, _, hm1, hht, hsym_pt, hunit⟩ := quadBranch_sym_setup
  refine ⟨quadLoss, 1, 1 / 5, 1, B, ⟨by norm_num, by norm_num⟩, by norm_num, hsym_pt, hunit,
    fun heq ↦ ?_⟩
  obtain ⟨_, _, _, hc0, hc1, hT00, hT01, _, _, _, _, _, _⟩ :=
    symmetric_point_simplifications B (ae_of_all _ hsym_pt)
  set D₀ := 1 + B.χ (1 / 2) * (1 / 2)
  have hD0 : 4 < D₀ := by dsimp [D₀]; linarith
  obtain ⟨hD_eq, hI₁, hJ₁⟩ := quadBranch_sym_I1_J1 (by linarith) hht
  have hJ₂_pos : 0 < ∫ z, (lossG quadLoss (B.h true (1 / 2) z)) ^ 2 / denomD 1 (B.χ (1 / 2))
      (1 / 2) (lossGp quadLoss (B.h true (1 / 2) z)) ∂gaussianReal 0 1 := by
    refine integral_pos_of_cont_nonneg_pos (by simp_rw [lossG_quadLoss, hD_eq, hht]; fun_prop)
      (fun z ↦ div_nonneg (sq_nonneg _) (by rw [hD_eq]; linarith))
      (by simpa [reweightFactor_half] using B.integrable_gSq_div_denomD_half true) (z₀ := 0) ?_
    rw [hD_eq, lossG_quadLoss, hht 0]; refine div_pos (sq_pos_of_ne_zero fun h1 ↦ ?_) (by linarith)
    have hD0ne : D₀ ≠ 0 := by linarith
    have h2 : (B.χ (1 / 2) * (1 / 2) + 0 + B.m (1 / 2)) / D₀ = 1 := by dsimp [D₀]; linarith
    rw [div_eq_one_iff_eq hD0ne] at h2; dsimp [D₀] at h2; linarith
  have hc0_neg : cVec (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z) 0 < 0 := by
    rw [hc0, hJ₁]; have : 0 < (1 - B.m (1 / 2)) / D₀ ^ 2 := div_pos (by linarith) (by positivity)
    nlinarith
  have hc1_neg : cVec (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z) 1 < 0 := by
    rw [hc1]; nlinarith
  have hT00_neg : TMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z) 0 0 < 0 := by
    rw [hT00]; simp_rw [hD_eq, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hK1 : 1 / D₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact mul_neg_of_pos_of_neg (by positivity) (by rw [← one_div]; linarith)
  have hT01_neg : TMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z) 0 1 < 0 := by
    rw [hT01, hI₁, hJ₁]
    have hlt : (1 - B.m (1 / 2)) / D₀ ^ 2 < (1 - B.m (1 / 2)) / D₀ :=
      div_lt_div_of_pos_left (by linarith) (by linarith) (lt_self_pow₀ (by linarith) one_lt_two)
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hrow_id (x : Fin 2 → ℝ) :
      (TtildeMat (B.Qtilde (1 / 2)) (B.mtilde (1 / 2)) (B.chitilde (1 / 2)) *ᵥ x) 0 -
        B.mtilde (1 / 2) * (TtildeMat (B.Qtilde (1 / 2)) (B.mtilde (1 / 2))
          (B.chitilde (1 / 2)) *ᵥ x) 1 = x 0 / B.Qtilde (1 / 2) := by
    have hQpos := (B.Qtilde_pos (1 / 2) B.half_mem_U).ne'
    have hQsq := B.Qtilde_sq (1 / 2) B.half_mem_U
    simp only [TtildeMat_def, mulVec, dotProduct, of_apply, Fin.sum_univ_two]
    field_simp [hQpos]; linear_combination -2 * x 0 * hQsq
  have h0 : (TMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z) *ᵥ cVec (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1
      (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)) 0 = cVec (lossG quadLoss) (lossGp quadLoss)
      1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z) 0 := by
    have hcomb := congr_arg (fun v : Fin 2 → ℝ ↦ v 0 - B.mtilde (1 / 2) * v 1) heq
    dsimp only [bVec] at hcomb
    rw [hrow_id, hrow_id] at hcomb
    exact (div_left_inj₀ (B.Qtilde_pos (1 / 2) B.half_mem_U).ne').mp hcomb
  have hTc_pos : 0 < (TMat (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1 (B.χ (1 / 2)) (1 / 2)
      (fun y z ↦ B.h y (1 / 2) z) *ᵥ cVec (lossG quadLoss) (lossGp quadLoss) 1 (1 / 5) 1
      (B.χ (1 / 2)) (1 / 2) (fun y z ↦ B.h y (1 / 2) z)) 0 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    exact add_pos (mul_pos_of_neg_of_neg hT00_neg hc0_neg) (mul_pos_of_neg_of_neg hT01_neg hc1_neg)
  linarith

end Papers.arxiv_2409_05598
