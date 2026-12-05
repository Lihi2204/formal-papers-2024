module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzPicone
public import PaperLib.Analysis.Sobolev.PiconeIdentity
public import Papers.arxiv_2411_12322.AnisotropicCalculus
public import Papers.arxiv_2411_12322.Defs
public import Papers.arxiv_2411_12322.OptimalParameters

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Calculus.Gradient

/-!
# General $L^p$ Anisotropic Hardy Lower Bounds and Existence Theorems (Theorems A, B, 1.2, 5.1)

This module proves the pointwise $p$-Laplacian weight identities, the sharp $L^p$ ($p \ge 1$)
anisotropic Hardy lower bounds for both $\beta \ge 0$ and $\beta < 0$, the $p = 1$ weighted Hardy
inequality at $C^{1,1}(\Omega)$ regularity, and the unconditional existence of positive constants
in the full locally integrable range $k + p\alpha > 0$, $p(\alpha + \beta) > -n$ for Xia Huang
and Dong Ye, *On sharp anisotropic Hardy inequalities* (`arXiv:2411.12322`, IMRN 2025, DOI
`10.1093/imrn/rnaf110`).

## Main declarations

* Weighted $L^1$ Hardy inequality for locally Lipschitz gradients (Remark 1.1 / $C^{1,1}$):
  `hardy_l1_of_locallyLipschitz_gradient`.
* Pointwise $L^p$ anisotropic weight identities:
  `lp_hardy_weight_identity`, `lp_hardy_weight_identity_tilde`.
* Sharp general-$k$ and codimension-one $L^p$ ($p \ge 1$) lower bounds:
  `anisotropic_hardy_lp_general_beta_nonneg`, `anisotropic_hardy_lp_general_beta_nonneg_eLpNorm`,
  `anisotropic_hardy_lp_general_beta_neg`, `anisotropic_hardy_lp_general_beta_neg_eLpNorm`,
  `anisotropic_hardy_lp_prime_beta_nonneg`, `anisotropic_hardy_lp_prime_beta_nonneg_eLpNorm`,
  `anisotropic_hardy_lp_prime_beta_neg`, `anisotropic_hardy_lp_prime_beta_neg_eLpNorm`.
* Unconditional existence of positive constants in the full range (Theorem B part 1 and Theorem A):
  `theorem_B_existence`, `theorem_B_existence_eLpNorm`,
  `theorem_A_li_yan`, `theorem_A_li_yan_eLpNorm`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12322`):
* Section 1, Remark 1.1 ($p = 1$, $f \in C^{1,1}(\Omega)$):
  `hardy_l1_of_locallyLipschitz_gradient`.
* Theorem A: `theorem_A_li_yan`, `theorem_A_li_yan_eLpNorm`.
* Theorem B part 1: `theorem_B_existence`, `theorem_B_existence_eLpNorm`.
* Theorem 1.2 (`\label{thmp}`, lower bounds): `anisotropic_hardy_lp_prime_beta_nonneg`,
  `anisotropic_hardy_lp_prime_beta_neg`.
* Section 3 & Section 5 Theorem 5.1 (lower bounds): `lp_hardy_weight_identity`,
  `lp_hardy_weight_identity_tilde`, `anisotropic_hardy_lp_general_beta_nonneg`,
  `anisotropic_hardy_lp_general_beta_neg`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2411_12322

/-! ### 1. Pointwise $L^p$ Anisotropic Weight Identities -/

section WeightIdentity

/-- Restricting Lebesgue volume to `anisotropicOpen n k` leaves it unchanged whenever
`1 ≤ k ≤ n`. -/
private lemma restrict_anisotropicOpen_eq_self {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (anisotropicOpen n k) = volume := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  simpa [mem_anisotropicOpen_iff] using volume_projSub_eq_zero hk1 hkn

/-- Pointwise $L^p$ anisotropic weight identity on `anisotropicOpen n k` in `(Hbar1, Hbar2)` form.
For `V(x) = ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β)` and `f(x) = ‖projSub n k x‖ ^ γ`,
`-div(V |∇f|^(p-2) ∇f) / f^(p-1) = (Hbar1 + Hbar2 * (‖y‖² / ‖x‖²)) * (‖y‖^(pα) ‖x‖^(pβ))`. -/
theorem lp_hardy_weight_identity {n k : ℕ} (hk : k ≤ n) (p α β γ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) :
    -euclideanDiv
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((‖projSub n k y‖ ^ (p * (α + 1)) * ‖y‖ ^ (p * β)) *
              ‖gradient (fun z ↦ ‖projSub n k z‖ ^ γ) y‖ ^ (p - 2)) •
            gradient (fun z ↦ ‖projSub n k z‖ ^ γ) y) x /
        (‖projSub n k x‖ ^ γ) ^ (p - 1) =
      (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
        (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) := by
  set A : ℝ := p * α + (p - 1) * γ
  set B : ℝ := p * β
  have hvf :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((‖projSub n k y‖ ^ (p * (α + 1)) * ‖y‖ ^ (p * β)) *
              ‖gradient (fun z ↦ ‖projSub n k z‖ ^ γ) y‖ ^ (p - 2)) •
            gradient (fun z ↦ ‖projSub n k z‖ ^ γ) y) =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin n) ↦
          (|γ| ^ (p - 2) * γ) • ((‖projSub n k y‖ ^ A * ‖y‖ ^ B) • projSub n k y) := by
    filter_upwards [(isOpen_anisotropicOpen n k).mem_nhds hx] with y hy
    have hs : 0 < ‖projSub n k y‖ := norm_pos_iff.mpr hy
    rw [gradient_norm_projSub_rpow hy, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs _), smul_smul, smul_smul]
    congr 1
    have hgrad_norm :
        |γ| * ‖projSub n k y‖ ^ (γ - 2) * ‖projSub n k y‖ = |γ| * ‖projSub n k y‖ ^ (γ - 1) := by
      rw [mul_assoc, ← Real.rpow_add_one hs.ne', show γ - 2 + 1 = γ - 1 by ring]
    rw [hgrad_norm, Real.mul_rpow (abs_nonneg γ) (Real.rpow_nonneg hs.le _),
      ← Real.rpow_mul hs.le]
    have hexp :
        ‖projSub n k y‖ ^ (p * (α + 1)) * ‖projSub n k y‖ ^ ((γ - 1) * (p - 2)) *
            ‖projSub n k y‖ ^ (γ - 2) = ‖projSub n k y‖ ^ A := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
      dsimp only [A]
      ring
    calc ‖projSub n k y‖ ^ (p * (α + 1)) * ‖y‖ ^ (p * β) *
            (|γ| ^ (p - 2) * ‖projSub n k y‖ ^ ((γ - 1) * (p - 2))) *
            (γ * ‖projSub n k y‖ ^ (γ - 2))
        = |γ| ^ (p - 2) * γ *
            ((‖projSub n k y‖ ^ (p * (α + 1)) * ‖projSub n k y‖ ^ ((γ - 1) * (p - 2)) *
                ‖projSub n k y‖ ^ (γ - 2)) * ‖y‖ ^ (p * β)) := by ring
      _ = |γ| ^ (p - 2) * γ * (‖projSub n k y‖ ^ A * ‖y‖ ^ B) := by rw [hexp]
  rw [euclideanDiv_congr_of_eventuallyEq hvf, euclideanDiv_const_smul,
    euclideanDiv_weight_projSub_smul hk A B hx]
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx
  have hden : (‖projSub n k x‖ ^ γ) ^ (p - 1) = ‖projSub n k x‖ ^ ((p - 1) * γ) := by
    rw [← Real.rpow_mul hs.le, mul_comm]
  have hsA : ‖projSub n k x‖ ^ A =
      ‖projSub n k x‖ ^ (p * α) * ‖projSub n k x‖ ^ ((p - 1) * γ) := by
    rw [← Real.rpow_add hs]
  have hsA2 : ‖projSub n k x‖ ^ (A + 2) =
      ‖projSub n k x‖ ^ (p * α) * ‖projSub n k x‖ ^ ((p - 1) * γ) * ‖projSub n k x‖ ^ 2 := by
    rw [← Real.rpow_two ‖projSub n k x‖, ← Real.rpow_add hs, ← Real.rpow_add hs]
  have hrB2 : ‖x‖ ^ (B - 2) = ‖x‖ ^ (p * β) / ‖x‖ ^ 2 := by
    rw [Real.rpow_sub hr, Real.rpow_two]
  have hden_ne : ‖projSub n k x‖ ^ ((p - 1) * γ) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hr2_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  rw [hden, hsA, hsA2, hrB2, Hbar1_def, Hbar2_def]
  dsimp only [A, B]
  field_simp [hden_ne, hr2_ne]
  ring

/-- Pointwise $L^p$ anisotropic weight identity on `anisotropicOpen n k` in
`(Htilde1, Htilde2)` form, expressing the remainder in terms of `‖projOrth n k x‖² / ‖x‖²`. -/
theorem lp_hardy_weight_identity_tilde {n k : ℕ} (hk : k ≤ n) (p α β γ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) :
    -euclideanDiv
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((‖projSub n k y‖ ^ (p * (α + 1)) * ‖y‖ ^ (p * β)) *
              ‖gradient (fun z ↦ ‖projSub n k z‖ ^ γ) y‖ ^ (p - 2)) •
            gradient (fun z ↦ ‖projSub n k z‖ ^ γ) y) x /
        (‖projSub n k x‖ ^ γ) ^ (p - 1) =
      (Htilde1 k p α β γ + Htilde2 p β γ * (‖projOrth n k x‖ ^ 2 / ‖x‖ ^ 2)) *
        (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) := by
  rw [lp_hardy_weight_identity hk p α β γ hx]
  have hr2_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_of_projSub_ne_zero hx)).ne'
  have hpyth : ‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2 = 1 - ‖projOrth n k x‖ ^ 2 / ‖x‖ ^ 2 := by
    have hsub : ‖projSub n k x‖ ^ 2 = ‖x‖ ^ 2 - ‖projOrth n k x‖ ^ 2 := by
      linarith [norm_sq_eq_projSub_sq_add_projOrth_sq n k x]
    rw [hsub, sub_div, div_self hr2_ne]
  rw [hpyth, Hbar1_def, Hbar2_def, Htilde1_def, Htilde2_def]
  ring

end WeightIdentity

/-! ### 2. Sharp General-$k$ and Codimension-One $L^p$ ($p \ge 1$) Lower Bounds -/

section SharpLpLowerBounds

/-- Shared open-set $L^p$ Hardy lower bound for all `1 ≤ p` (handling both `p = 1` and `1 < p`)
from a pointwise lower bound on `Hbar1 + Hbar2 * (‖y‖² / ‖x‖²)` at a nonzero exponent `γ`. -/
private lemma anisotropic_hardy_lp_open_of_gamma {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β γ C : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hαβ : -(n : ℝ) < p * (α + β))
    (hγ : γ ≠ 0)
    (hC : ∀ x ∈ anisotropicOpen n k,
      C ≤ Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ anisotropicOpen n k) :
    C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
      ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ‖projSub n k y‖ ^ (p * (α + 1)) * ‖y‖ ^ (p * β)
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖projSub n k y‖ ^ γ
  have hΩ : IsOpen (anisotropicOpen n k) := isOpen_anisotropicOpen n k
  have hV_cd : ContDiffOn ℝ 1 V (anisotropicOpen n k) :=
    (contDiffOn_norm_projSub_rpow n k _).mul (contDiffOn_norm_rpow_anisotropic n k _)
  have hV_nn : ∀ x ∈ anisotropicOpen n k, 0 ≤ V x := fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hf_cd : ContDiffOn ℝ 2 f (anisotropicOpen n k) := contDiffOn_norm_projSub_rpow n k γ
  have hf_pos : ∀ x ∈ anisotropicOpen n k, 0 < f x := fun x hx ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) γ
  have hgrad_ne : ∀ x ∈ anisotropicOpen n k, gradient f x ≠ 0 := fun x hx ↦ by
    rw [gradient_norm_projSub_rpow hx]
    exact smul_ne_zero (mul_ne_zero hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne') hx
  have hres : volume.restrict (anisotropicOpen n k) = volume :=
    restrict_anisotropicOpen_eq_self hk1 hkn.le
  have hint_lhs : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        C * (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p))
      (anisotropicOpen n k) := by
    rw [IntegrableOn, hres]
    exact (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by linarith) (by linarith) (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le)
      (hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']))).const_mul C
  have hint_mid : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
          (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) * |u x| ^ p)
      (anisotropicOpen n k) := by
    have hcont : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
            (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) * |u x| ^ p)
        (anisotropicOpen n k) := by
      have hratio : ContinuousOn
          (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)
          (anisotropicOpen n k) :=
        (((projSub n k).continuous.norm.pow 2).continuousOn).div
          (continuous_norm.pow 2).continuousOn
          fun x hx ↦ (sq_pos_of_pos (norm_pos_of_projSub_ne_zero hx)).ne'
      have hwt : ContinuousOn
          (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β))
          (anisotropicOpen n k) :=
        (contDiffOn_norm_projSub_rpow (m := 0) n k _).continuousOn.mul
          (contDiffOn_norm_rpow_anisotropic (m := 0) n k _).continuousOn
      exact ((continuousOn_const.add (continuousOn_const.mul hratio)).mul hwt).mul
        (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
    have hsupp_mid : HasCompactSupport
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
            (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) * |u x| ^ p) :=
      hsupp.mono' fun x hx ↦ by_contra fun hu0 ↦
        hx (by simp [image_eq_zero_of_notMem_tsupport hu0, Real.zero_rpow hp0.ne'])
    have hsub_mid : tsupport
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
            (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) * |u x| ^ p) ⊆ anisotropicOpen n k :=
      (closure_mono fun x hx ↦ by_contra fun hu0 ↦
        (Function.mem_support.mp hx)
          (by simp [show u x = 0 by simpa using hu0, Real.zero_rpow hp0.ne'])).trans hsub
    have hglob : Continuous
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
            (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) * |u x| ^ p) := by
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      by_cases hx : x ∈ anisotropicOpen n k
      · exact hcont.continuousAt (hΩ.mem_nhds hx)
      · have h0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub_mid h)
        exact continuousAt_const.congr h0.symm
    exact (hglob.integrable_of_hasCompactSupport hsupp_mid).integrableOn
  have hmono :
      C * (∫ x in anisotropicOpen n k, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
        ∫ x in anisotropicOpen n k,
          (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
            (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) * |u x| ^ p := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs hint_mid hΩ.measurableSet fun x hx ↦ ?_
    have hfac_nn : 0 ≤ ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    have hmul := mul_le_mul_of_nonneg_right (hC x hx) hfac_nn
    linarith
  have hhardy :
      ∫ x in anisotropicOpen n k,
          (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
            (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) * |u x| ^ p ≤
        ∫ x in anisotropicOpen n k, V x * ‖gradient u x‖ ^ p := by
    rcases eq_or_lt_of_le hp with rfl | hp1
    · have h1 := setIntegral_mul_norm_gradient_ge_hardy_one (μ := volume)
        hΩ hV_cd hV_nn hf_cd hgrad_ne hu hsupp hsub
      rw [← integral_neg] at h1
      have hcongr_l :
          ∫ x in anisotropicOpen n k,
              (Hbar1 k 1 α γ + Hbar2 1 β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
                (‖projSub n k x‖ ^ (1 * α) * ‖x‖ ^ (1 * β)) * |u x| ^ (1 : ℝ) =
            ∫ x in anisotropicOpen n k,
              -(euclideanDiv (fun y ↦ (V y * ‖gradient f y‖⁻¹) • gradient f y) x * |u x|) := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
        have hid := lp_hardy_weight_identity hkn.le 1 α β γ hx
        simp only [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, sub_self,
          Real.rpow_zero, div_one] at hid
        rw [Real.rpow_one, ← hid, neg_mul]
      have hcongr_r :
          ∫ x in anisotropicOpen n k, V x * ‖gradient u x‖ ^ (1 : ℝ) =
            ∫ x in anisotropicOpen n k, V x * ‖gradient u x‖ :=
        setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by rw [Real.rpow_one]
      rw [hcongr_l, hcongr_r]
      exact h1
    · have hp_h := setIntegral_mul_norm_gradient_rpow_ge_hardy (μ := volume)
        hp1 hΩ hV_cd hV_nn hf_cd hf_pos hgrad_ne hu hsupp hsub
      rw [← integral_neg] at hp_h
      have hcongr_l :
          ∫ x in anisotropicOpen n k,
              (Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2)) *
                (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β)) * |u x| ^ p =
            ∫ x in anisotropicOpen n k,
              -((euclideanDiv (fun y ↦ (V y * ‖gradient f y‖ ^ (p - 2)) • gradient f y) x /
                f x ^ (p - 1)) * |u x| ^ p) := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
        have hid := lp_hardy_weight_identity hkn.le p α β γ hx
        rw [← hid, neg_div, neg_mul]
      rw [hcongr_l]
      exact hp_h
  have hcomb := hmono.trans hhardy
  simpa only [V, hres] using hcomb

/-- Helper converting an anisotropic $L^p$ integral Hardy inequality into its `eLpNorm` form. -/
private lemma anisotropic_hardy_eLpNorm_of_integral {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β C : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hαβ : -(n : ℝ) < p * (α + β))
    (hC : 0 ≤ C) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u)
    (hint : C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
      ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p) :
    ENNReal.ofReal (C ^ (1 / p)) *
        eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x)
        (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x
  have hf_norm : (fun x ↦ ‖f x‖ ^ p) =
      fun x ↦ ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p := by
    ext x
    have h1 : 0 ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 ≤ ‖projSub n k x‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg h1 h2),
      Real.mul_rpow (mul_nonneg h1 h2) (abs_nonneg _), Real.mul_rpow h1 h2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm β p, mul_comm α p, mul_comm (‖x‖ ^ (p * β))]
  have hg_norm : (fun x ↦ ‖g x‖ ^ p) =
      fun x ↦ ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
    ext x
    have h1 : 0 ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 ≤ ‖projSub n k x‖ ^ (α + 1) := Real.rpow_nonneg (norm_nonneg _) _
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2),
      Real.mul_rpow (mul_nonneg h1 h2) (norm_nonneg _), Real.mul_rpow h1 h2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm β p, mul_comm (α + 1) p, mul_comm (‖x‖ ^ (p * β))]
  have hf_meas : AEStronglyMeasurable f volume :=
    (((continuous_norm.measurable.pow_const β).mul
      ((continuous_norm.comp (projSub n k).continuous).measurable.pow_const α)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (((continuous_norm.measurable.pow_const β).mul
      ((continuous_norm.comp (projSub n k).continuous).measurable.pow_const (α + 1))).smul
      (hu.continuous_gradient one_ne_zero).measurable).aestronglyMeasurable
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ p) volume := by
    rw [hf_norm]
    exact integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by linarith) (by linarith) (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le)
      (hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']))
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ p) volume := by
    rw [hg_norm]
    exact integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by nlinarith) (by nlinarith)
      ((hu.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
      (hsupp.mono_of_forall_gradient fun _ _ hgx ↦ by simp [hgx, Real.zero_rpow hp0.ne'])
  exact (eLpNorm_le_iff_integral_rpow_le hp0 hC hf_meas hg_meas hf_int hg_int).mpr
    (by simpa only [hf_norm, hg_norm] using hint)

/-- General-codimension sharp $L^p$ anisotropic Hardy lower bound for all `1 ≤ p` and `0 ≤ β`:
`sharpConstLp k p α * ∫ ‖y‖^(pα) ‖x‖^(pβ) |u|^p ≤ ∫ ‖y‖^(p(α+1)) ‖x‖^(pβ) ‖∇u‖^p`. -/
theorem anisotropic_hardy_lp_general_beta_nonneg {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hβ : 0 ≤ β)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    sharpConstLp k p α * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
      ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hknR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
  have hαβ : -(n : ℝ) < p * (α + β) := by nlinarith
  refine anisotropic_hardy_extend_to_all hk1 hkn hp hα hαβ ?_ hu hsupp
  intro v hv hsupp_v hsub_v
  have hγ_ne : gamma0Lp k p α ≠ 0 := by
    rw [gamma0Lp_def]
    exact neg_ne_zero.mpr (div_pos hα hp0).ne'
  refine anisotropic_hardy_lp_open_of_gamma hk1 hkn hp hα hαβ hγ_ne (fun x _ ↦ ?_) hv hsupp_v hsub_v
  rw [Hbar1_at_gamma0 hp0 hα]
  have hH2 := Hbar2_at_gamma0_nonneg hp0 hα hβ
  have hq : 0 ≤ ‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2 := by positivity
  linarith [mul_nonneg hH2 hq]

/-- `eLpNorm` form of `anisotropic_hardy_lp_general_beta_nonneg`:
`((k + pα) / p) * ‖|x|^β |y|^α u‖_{L^p} ≤ ‖|x|^β |y|^{α+1} ∇u‖_{L^p}`. -/
theorem anisotropic_hardy_lp_general_beta_nonneg_eLpNorm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hβ : 0 ≤ β)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ENNReal.ofReal (((k : ℝ) + p * α) / p) *
        eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x)
        (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hknR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
  have hαβ : -(n : ℝ) < p * (α + β) := by nlinarith
  have hc_pos : 0 < ((k : ℝ) + p * α) / p := div_pos hα hp0
  have hC_nn : 0 ≤ sharpConstLp k p α := Real.rpow_nonneg hc_pos.le p
  have hpow : sharpConstLp k p α ^ (1 / p) = ((k : ℝ) + p * α) / p := by
    rw [sharpConstLp_def, ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  simpa only [hpow] using anisotropic_hardy_eLpNorm_of_integral hk1 hkn hp hα hαβ hC_nn hu hsupp
    (anisotropic_hardy_lp_general_beta_nonneg hk1 hkn hp hα hβ hu hsupp)

/-- General-codimension $L^p$ anisotropic Hardy lower bound for all `1 ≤ p`, `β < 0`, and
`0 < k + p * (α + β)`:
`sharpConstLp k p (α + β) * ∫ ‖y‖^(pα) ‖x‖^(pβ) |u|^p ≤ ∫ ‖y‖^(p(α+1)) ‖x‖^(pβ) ‖∇u‖^p`. -/
theorem anisotropic_hardy_lp_general_beta_neg {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} (hp : 1 ≤ p) (hαβ : 0 < (k : ℝ) + p * (α + β)) (hβ : β < 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    sharpConstLp k p (α + β) * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
      ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hknR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
  have hα : 0 < (k : ℝ) + p * α := by nlinarith
  have hαβ_n : -(n : ℝ) < p * (α + β) := by linarith
  refine anisotropic_hardy_extend_to_all hk1 hkn hp hα hαβ_n ?_ hu hsupp
  intro v hv hsupp_v hsub_v
  set γ : ℝ := tildeGamma0Lp k p α β
  have hγ_ne : γ ≠ 0 := by
    dsimp only [γ]
    rw [tildeGamma0Lp_def]
    exact neg_ne_zero.mpr (div_pos hαβ hp0).ne'
  refine anisotropic_hardy_lp_open_of_gamma hk1 hkn hp hα hαβ_n hγ_ne (fun x hx ↦ ?_) hv hsupp_v
    hsub_v
  have hr2_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_of_projSub_ne_zero hx)).ne'
  have hpyth : ‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2 = 1 - ‖projOrth n k x‖ ^ 2 / ‖x‖ ^ 2 := by
    have hsub : ‖projSub n k x‖ ^ 2 = ‖x‖ ^ 2 - ‖projOrth n k x‖ ^ 2 := by
      linarith [norm_sq_eq_projSub_sq_add_projOrth_sq n k x]
    rw [hsub, sub_div, div_self hr2_ne]
  have hrew :
      Hbar1 k p α γ + Hbar2 p β γ * (‖projSub n k x‖ ^ 2 / ‖x‖ ^ 2) =
        Htilde1 k p α β γ + Htilde2 p β γ * (‖projOrth n k x‖ ^ 2 / ‖x‖ ^ 2) := by
    rw [hpyth, Hbar1_def, Hbar2_def, Htilde1_def, Htilde2_def]
    ring
  rw [hrew, Htilde1_at_tildeGamma0 hp0 hαβ]
  have hH2 := Htilde2_at_tildeGamma0_nonneg hp0 hαβ hβ.le
  have hq : 0 ≤ ‖projOrth n k x‖ ^ 2 / ‖x‖ ^ 2 := by positivity
  linarith [mul_nonneg hH2 hq]

/-- `eLpNorm` form of `anisotropic_hardy_lp_general_beta_neg`. -/
theorem anisotropic_hardy_lp_general_beta_neg_eLpNorm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} (hp : 1 ≤ p) (hαβ : 0 < (k : ℝ) + p * (α + β)) (hβ : β < 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ENNReal.ofReal (((k : ℝ) + p * (α + β)) / p) *
        eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x)
        (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hknR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
  have hα : 0 < (k : ℝ) + p * α := by nlinarith
  have hαβ_n : -(n : ℝ) < p * (α + β) := by linarith
  have hc_pos : 0 < ((k : ℝ) + p * (α + β)) / p := div_pos hαβ hp0
  have hC_nn : 0 ≤ sharpConstLp k p (α + β) := Real.rpow_nonneg hc_pos.le p
  have hpow : sharpConstLp k p (α + β) ^ (1 / p) = ((k : ℝ) + p * (α + β)) / p := by
    rw [sharpConstLp_def, ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  simpa only [hpow] using anisotropic_hardy_eLpNorm_of_integral hk1 hkn hp hα hαβ_n hC_nn hu hsupp
    (anisotropic_hardy_lp_general_beta_neg hk1 hkn hp hαβ hβ hu hsupp)

/-- Codimension-one (`k = n - 1`, `projPrime n`) sharp $L^p$ anisotropic Hardy lower bound for
all `1 ≤ p` and `0 ≤ β`. -/
theorem anisotropic_hardy_lp_prime_beta_nonneg {n : ℕ} (hn : 2 ≤ n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 1 - (n : ℝ) < p * α) (hβ : 0 ≤ β)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    (((n : ℝ) - 1 + p * α) / p) ^ p *
        (∫ x, ‖projPrime n x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
      ∫ x, ‖projPrime n x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h := anisotropic_hardy_lp_general_beta_nonneg hk1 hkn (α := α) hp (by linarith) hβ hu hsupp
  simpa only [projPrime_def, sharpConstLp_def, hcast] using h

/-- `eLpNorm` form of `anisotropic_hardy_lp_prime_beta_nonneg`. -/
theorem anisotropic_hardy_lp_prime_beta_nonneg_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 1 - (n : ℝ) < p * α) (hβ : 0 ≤ β)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ENNReal.ofReal (((n : ℝ) - 1 + p * α) / p) *
        eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projPrime n x‖ ^ α * u x) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projPrime n x‖ ^ (α + 1)) • gradient u x)
        (ENNReal.ofReal p) volume := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h := anisotropic_hardy_lp_general_beta_nonneg_eLpNorm hk1 hkn (α := α) hp (by linarith) hβ
    hu hsupp
  simpa only [projPrime_def, hcast] using h

/-- Codimension-one (`k = n - 1`, `projPrime n`) $L^p$ anisotropic Hardy lower bound for all
`1 ≤ p`, `β < 0`, and `1 - n < p * (α + β)`. -/
theorem anisotropic_hardy_lp_prime_beta_neg {n : ℕ} (hn : 2 ≤ n)
    {p α β : ℝ} (hp : 1 ≤ p) (hαβ : 1 - (n : ℝ) < p * (α + β)) (hβ : β < 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    (((n : ℝ) - 1 + p * α + p * β) / p) ^ p *
        (∫ x, ‖projPrime n x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
      ∫ x, ‖projPrime n x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h := anisotropic_hardy_lp_general_beta_neg hk1 hkn (α := α) hp (by linarith) hβ hu hsupp
  simpa only [projPrime_def, sharpConstLp_def, hcast, mul_add, add_assoc] using h

/-- `eLpNorm` form of `anisotropic_hardy_lp_prime_beta_neg`. -/
theorem anisotropic_hardy_lp_prime_beta_neg_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {p α β : ℝ} (hp : 1 ≤ p) (hαβ : 1 - (n : ℝ) < p * (α + β)) (hβ : β < 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ENNReal.ofReal (((n : ℝ) - 1 + p * α + p * β) / p) *
        eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projPrime n x‖ ^ α * u x) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projPrime n x‖ ^ (α + 1)) • gradient u x)
        (ENNReal.ofReal p) volume := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h := anisotropic_hardy_lp_general_beta_neg_eLpNorm hk1 hkn (α := α) hp (by linarith) hβ
    hu hsupp
  simpa only [projPrime_def, hcast, mul_add, add_assoc] using h

end SharpLpLowerBounds

/-! ### 3. Unconditional Existence in the Full Locally Integrable Range (Theorems A and B) -/

section ExistenceTheorems

/-- Unconditional $L^1$ anisotropic Hardy inequality on `anisotropicOpen n k` for arbitrary
exponents `a, b : ℝ` satisfying `0 < k + a` and `-n < a + b`, constructed via the bounded
vector field `F(x) = (c₁ / ‖y‖) • y + (c₂ / ‖x‖) • x`. -/
private lemma anisotropic_hardy_l1_open_existence {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {a b : ℝ} (ha : 0 < (k : ℝ) + a) (hab : -(n : ℝ) < a + b) :
    ∃ C > 0, ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 w → HasCompactSupport w → tsupport w ⊆ anisotropicOpen n k →
      C * (∫ x, ‖projSub n k x‖ ^ a * ‖x‖ ^ b * |w x|) ≤
        ∫ x, ‖projSub n k x‖ ^ (a + 1) * ‖x‖ ^ b * ‖gradient w x‖ := by
  set c₂ : ℝ := 1 / 2
  set c₁ : ℝ := min (1 / 2) (((n : ℝ) + a + b) / (4 * (|b| + 1)))
  have hnab : 0 < (n : ℝ) + a + b := by linarith
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (div_pos hnab (by positivity))
  have hc₁_le_half : c₁ ≤ 1 / 2 := min_le_left _ _
  have hc₁_b : c₁ * |b| ≤ c₂ * ((n : ℝ) + a + b) := by
    have h1 : c₁ ≤ ((n : ℝ) + a + b) / (4 * (|b| + 1)) := min_le_right _ _
    have h2 : c₁ * (|b| + 1) ≤ ((n : ℝ) + a + b) / 4 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ |b| + 1)
      have hne : |b| + 1 ≠ 0 := by positivity
      calc c₁ * (|b| + 1)
          ≤ ((n : ℝ) + a + b) / (4 * (|b| + 1)) * (|b| + 1) := hmul
        _ = ((n : ℝ) + a + b) / 4 := by field_simp [hne]
    dsimp only [c₂]
    linarith
  refine ⟨c₁ * ((k : ℝ) + a), mul_pos hc₁_pos ha, fun w hw hsupp_w hsub_w ↦ ?_⟩
  set V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖projSub n k x‖ ^ (a + 1) * ‖x‖ ^ b
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (c₁ / ‖projSub n k x‖) • projSub n k x + (c₂ / ‖x‖) • x
  have hΩ : IsOpen (anisotropicOpen n k) := isOpen_anisotropicOpen n k
  have hV_cd : ContDiffOn ℝ 1 V (anisotropicOpen n k) :=
    (contDiffOn_norm_projSub_rpow n k _).mul (contDiffOn_norm_rpow_anisotropic n k _)
  have hV_nn : ∀ x ∈ anisotropicOpen n k, 0 ≤ V x := fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hF_cd : ContDiffOn ℝ 1 F (anisotropicOpen n k) := by
    have h1 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ c₁ / ‖projSub n k x‖)
        (anisotropicOpen n k) :=
      contDiffOn_const.div ((projSub n k).contDiff.contDiffOn.norm ℝ fun _ hx ↦ hx)
        fun _ hx ↦ norm_ne_zero_iff.mpr hx
    have h2 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ c₂ / ‖x‖)
        (anisotropicOpen n k) :=
      contDiffOn_const.div (contDiffOn_id.norm ℝ fun _ hx ↦ ne_zero_of_mem_anisotropicOpen hx)
        fun _ hx ↦ norm_ne_zero_iff.mpr (ne_zero_of_mem_anisotropicOpen hx)
    exact (h1.smul (projSub n k).contDiff.contDiffOn).add (h2.smul contDiffOn_id)
  have hF_norm : ∀ x ∈ anisotropicOpen n k, ‖F x‖ ≤ 1 := fun x hx ↦ by
    have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
    have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx
    calc ‖F x‖
        ≤ ‖(c₁ / ‖projSub n k x‖) • projSub n k x‖ + ‖(c₂ / ‖x‖) • x‖ := norm_add_le _ _
      _ = |c₁ / ‖projSub n k x‖| * ‖projSub n k x‖ + |c₂ / ‖x‖| * ‖x‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
      _ = (c₁ / ‖projSub n k x‖) * ‖projSub n k x‖ + (c₂ / ‖x‖) * ‖x‖ := by
            rw [abs_of_pos (div_pos hc₁_pos hs), abs_of_pos (div_pos (by norm_num) hr)]
      _ = c₁ + c₂ := by rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hr.ne']
      _ ≤ 1 := by dsimp only [c₂]; linarith
  have hdiv_ge : ∀ x ∈ anisotropicOpen n k,
      c₁ * ((k : ℝ) + a) * (‖projSub n k x‖ ^ a * ‖x‖ ^ b) ≤
        euclideanDiv (fun y ↦ V y • F y) x := fun x hx ↦ by
    have hvf : (fun y ↦ V y • F y) =ᶠ[𝓝 x]
        fun y ↦ c₁ • ((‖projSub n k y‖ ^ a * ‖y‖ ^ b) • projSub n k y) +
          c₂ • ((‖projSub n k y‖ ^ (a + 1) * ‖y‖ ^ (b - 1)) • y) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hs : 0 < ‖projSub n k y‖ := norm_pos_iff.mpr hy
      have hr : 0 < ‖y‖ := norm_pos_of_projSub_ne_zero hy
      dsimp only [V, F]
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1
        have hsp : ‖projSub n k y‖ ^ (a + 1) / ‖projSub n k y‖ = ‖projSub n k y‖ ^ a := by
          rw [Real.rpow_add_one hs.ne', mul_div_cancel_right₀ _ hs.ne']
        calc ‖projSub n k y‖ ^ (a + 1) * ‖y‖ ^ b * (c₁ / ‖projSub n k y‖)
            = c₁ * ((‖projSub n k y‖ ^ (a + 1) / ‖projSub n k y‖) * ‖y‖ ^ b) := by ring
          _ = c₁ * (‖projSub n k y‖ ^ a * ‖y‖ ^ b) := by rw [hsp]
      · congr 1
        have hrp : ‖y‖ ^ b / ‖y‖ = ‖y‖ ^ (b - 1) := by
          rw [Real.rpow_sub_one hr.ne', div_eq_mul_inv]
        calc ‖projSub n k y‖ ^ (a + 1) * ‖y‖ ^ b * (c₂ / ‖y‖)
            = c₂ * (‖projSub n k y‖ ^ (a + 1) * (‖y‖ ^ b / ‖y‖)) := by ring
          _ = c₂ * (‖projSub n k y‖ ^ (a + 1) * ‖y‖ ^ (b - 1)) := by rw [hrp]
    have hd1 : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          c₁ • ((‖projSub n k y‖ ^ a * ‖y‖ ^ b) • projSub n k y)) x :=
      ((((contDiffOn_norm_projSub_rpow (m := 1) n k a).mul
        (contDiffOn_norm_rpow_anisotropic (m := 1) n k b)).smul
        (projSub n k).contDiff.contDiffOn).const_smul c₁).differentiableOn one_ne_zero
        |>.differentiableAt (hΩ.mem_nhds hx)
    have hd2 : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          c₂ • ((‖projSub n k y‖ ^ (a + 1) * ‖y‖ ^ (b - 1)) • y)) x :=
      ((((contDiffOn_norm_projSub_rpow (m := 1) n k (a + 1)).mul
        (contDiffOn_norm_rpow_anisotropic (m := 1) n k (b - 1))).smul
        contDiffOn_id).const_smul c₂).differentiableOn one_ne_zero
        |>.differentiableAt (hΩ.mem_nhds hx)
    rw [euclideanDiv_congr_of_eventuallyEq hvf, euclideanDiv_add hd1 hd2,
      euclideanDiv_const_smul, euclideanDiv_const_smul,
      euclideanDiv_weight_projSub_smul hkn.le a b hx,
      euclideanDiv_weight_id_smul (a + 1) (b - 1) hx]
    have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
    have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx
    set t : ℝ := ‖projSub n k x‖ / ‖x‖
    have ht_pos : 0 < t := div_pos hs hr
    have ht_le : t ≤ 1 := (div_le_one hr).mpr (norm_projSub_le n k x)
    have ht1 : ‖projSub n k x‖ ^ (a + 1) * ‖x‖ ^ (b - 1) =
        t * (‖projSub n k x‖ ^ a * ‖x‖ ^ b) := by
      rw [Real.rpow_add_one hs.ne', Real.rpow_sub_one hr.ne']
      dsimp only [t]
      field_simp [hr.ne']
    have ht2 : ‖projSub n k x‖ ^ (a + 2) * ‖x‖ ^ (b - 2) =
        t ^ 2 * (‖projSub n k x‖ ^ a * ‖x‖ ^ b) := by
      rw [show a + 2 = a + (2 : ℝ) from rfl, Real.rpow_add hs, Real.rpow_two,
        Real.rpow_sub hr, Real.rpow_two]
      dsimp only [t]
      field_simp [hr.ne']
    have hcomb :
        c₁ * (((k : ℝ) + a) * ‖projSub n k x‖ ^ a * ‖x‖ ^ b +
            b * ‖projSub n k x‖ ^ (a + 2) * ‖x‖ ^ (b - 2)) +
          c₂ * (((n : ℝ) + (a + 1) + (b - 1)) * ‖projSub n k x‖ ^ (a + 1) * ‖x‖ ^ (b - 1)) =
        (c₁ * ((k : ℝ) + a) + c₂ * ((n : ℝ) + a + b) * t + c₁ * b * t ^ 2) *
          (‖projSub n k x‖ ^ a * ‖x‖ ^ b) := by
      have h1 : b * ‖projSub n k x‖ ^ (a + 2) * ‖x‖ ^ (b - 2) =
          b * (‖projSub n k x‖ ^ (a + 2) * ‖x‖ ^ (b - 2)) := by ring
      have h2 : ((n : ℝ) + (a + 1) + (b - 1)) * ‖projSub n k x‖ ^ (a + 1) * ‖x‖ ^ (b - 1) =
          ((n : ℝ) + a + b) * (‖projSub n k x‖ ^ (a + 1) * ‖x‖ ^ (b - 1)) := by ring
      rw [h1, h2, ht1, ht2]
      ring
    rw [hcomb]
    have hwt_nn : 0 ≤ ‖projSub n k x‖ ^ a * ‖x‖ ^ b :=
      mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _)
    have hextra : 0 ≤ c₂ * ((n : ℝ) + a + b) * t + c₁ * b * t ^ 2 := by
      have ht2_le : t ^ 2 ≤ t := by nlinarith
      have hb_ge : -|b| ≤ b := neg_abs_le b
      have hstep1 : -(c₁ * |b| * t) ≤ c₁ * b * t ^ 2 := by
        calc -(c₁ * |b| * t)
            ≤ -(c₁ * |b| * t ^ 2) := by nlinarith [mul_nonneg hc₁_pos.le (abs_nonneg b)]
          _ = c₁ * (-|b|) * t ^ 2 := by ring
          _ ≤ c₁ * b * t ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_ge hc₁_pos.le) (sq_nonneg t)
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) hwt_nn
  have hres : volume.restrict (anisotropicOpen n k) = volume :=
    restrict_anisotropicOpen_eq_self hk1 hkn.le
  have hint_l : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        c₁ * ((k : ℝ) + a) * (‖projSub n k x‖ ^ a * ‖x‖ ^ b * |w x|))
      (anisotropicOpen n k) := by
    rw [IntegrableOn, hres]
    exact (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
      (by linarith) (by linarith) hw.continuous.abs
      (hsupp_w.comp_left (g := abs) abs_zero)).const_mul _
  have hint_r : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦ euclideanDiv (fun y ↦ V y • F y) x * |w x|)
      (anisotropicOpen n k) := by
    have hcont : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦ euclideanDiv (fun y ↦ V y • F y) x * |w x|)
        (anisotropicOpen n k) :=
      (continuousOn_euclideanDiv (hV_cd.smul hF_cd) hΩ).mul hw.continuous.abs.continuousOn
    have hsupp_r : HasCompactSupport
        (fun x : EuclideanSpace ℝ (Fin n) ↦ euclideanDiv (fun y ↦ V y • F y) x * |w x|) :=
      hsupp_w.mono' fun x hx ↦ by_contra fun hw0 ↦
        hx (by simp [image_eq_zero_of_notMem_tsupport hw0])
    have hsub_r : tsupport
        (fun x : EuclideanSpace ℝ (Fin n) ↦ euclideanDiv (fun y ↦ V y • F y) x * |w x|) ⊆
          anisotropicOpen n k :=
      (closure_mono fun x hx ↦ by_contra fun hw0 ↦
        (Function.mem_support.mp hx)
          (by simp [show w x = 0 by simpa using hw0])).trans hsub_w
    have hglob : Continuous
        (fun x : EuclideanSpace ℝ (Fin n) ↦ euclideanDiv (fun y ↦ V y • F y) x * |w x|) := by
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      by_cases hx : x ∈ anisotropicOpen n k
      · exact hcont.continuousAt (hΩ.mem_nhds hx)
      · have h0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub_r h)
        exact continuousAt_const.congr h0.symm
    exact (hglob.integrable_of_hasCompactSupport hsupp_r).integrableOn
  have hmono :
      c₁ * ((k : ℝ) + a) * (∫ x in anisotropicOpen n k, ‖projSub n k x‖ ^ a * ‖x‖ ^ b * |w x|) ≤
        ∫ x in anisotropicOpen n k, euclideanDiv (fun y ↦ V y • F y) x * |w x| := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_l hint_r hΩ.measurableSet fun x hx ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (hdiv_ge x hx) (abs_nonneg (w x))
    linarith
  have hdiv_bd := setIntegral_mul_norm_gradient_ge_div_abs (μ := volume)
    hΩ hV_cd hV_nn hF_cd hF_norm hw hsupp_w hsub_w
  have hcomb := hmono.trans hdiv_bd
  simpa only [V, hres] using hcomb

/-- Unconditional existence of a positive constant `C > 0` in the general-`k` anisotropic `L^p`
Hardy inequality for all `1 ≤ k < n`, `1 ≤ p`, `0 < k + p * α`, and `-n < p * (α + β)`. -/
theorem theorem_B_existence {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hαβ : -(n : ℝ) < p * (α + β)) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      C * (∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
        ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨C₁, hC₁_pos, hL1⟩ :=
    anisotropic_hardy_l1_open_existence hk1 hkn (a := p * α) (b := p * β) hα (by linarith)
  set C : ℝ := (C₁ / p) ^ p
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos hC₁_pos hp0) p
  refine ⟨C, hC_pos, fun u hu hsupp ↦ ?_⟩
  refine anisotropic_hardy_extend_to_all hk1 hkn hp hα hαβ ?_ hu hsupp
  intro v hv hsupp_v hsub_v
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hv1 := hL1 v hv hsupp_v hsub_v
    simpa only [C, div_one, Real.rpow_one, one_mul] using hv1
  · set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |v x| ^ p
    have hw_cd : ContDiff ℝ 1 w := contDiff_abs_rpow_comp hp1 hv
    have hw_supp : HasCompactSupport w :=
      hsupp_v.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne'])
    have hw_sub : tsupport w ⊆ anisotropicOpen n k :=
      (closure_mono fun x hx ↦ by_contra fun hv0 ↦
        (Function.mem_support.mp hx)
          (by simp [w, show v x = 0 by simpa using hv0, Real.zero_rpow hp0.ne'])).trans hsub_v
    have hstep1 := hL1 w hw_cd hw_supp hw_sub
    have hgrad_w : ∀ x, ‖gradient w x‖ = p * |v x| ^ (p - 1) * ‖gradient v x‖ := fun x ↦ by
      rw [(hasGradientAt_abs_rpow hp1 (hv.differentiable one_ne_zero x)).gradient,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hvx : v x = 0
      · simp [hvx, Real.zero_rpow (sub_ne_zero.mpr hp1.ne')]
      · rw [mul_assoc p, ← Real.rpow_add_one (abs_pos.mpr hvx).ne',
          show p - 2 + 1 = p - 1 by ring]
    have hw_abs : ∀ x, |w x| = |v x| ^ p := fun x ↦
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    set q : ℝ := p.conjExponent
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    set c : ℝ := C₁ / p
    have hc_pos : 0 < c := div_pos hC₁_pos hp0
    set t : ℝ := c ^ (-(1 / q))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hc_pos _
    have htp : t ^ p = c ^ (1 - p) := by
      rw [← Real.rpow_mul hc_pos.le]
      congr 1
      have hdiv : p / q = p - 1 := hpq.div_conj_eq_sub_one
      calc -(1 / q) * p = -(p / q) := by ring
        _ = -(p - 1) := by rw [hdiv]
        _ = 1 - p := by ring
    have htq : (t⁻¹) ^ q = c := by
      rw [Real.inv_rpow ht_pos.le]
      dsimp only [t]
      rw [← Real.rpow_mul hc_pos.le, ← Real.rpow_neg hc_pos.le,
        neg_mul, neg_neg, one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
    have hint_u : Integrable
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p) :=
      integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (by linarith) (by linarith)
        (hv.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le) hw_supp
    have hint_g : Integrable
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) :=
      integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
        (by nlinarith) (by nlinarith)
        ((hv.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
        (hsupp_v.mono_of_forall_gradient fun _ _ hgx ↦ by simp [hgx, Real.zero_rpow hp0.ne'])
    have hint_wgrad : Integrable
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖projSub n k x‖ ^ (p * α + 1) * ‖x‖ ^ (p * β) * ‖gradient w x‖) :=
      integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn
        (by linarith) (by linarith) (hw_cd.continuous_gradient one_ne_zero).norm
        (hw_supp.mono_of_forall_gradient fun _ _ hgx ↦ by simp [hgx])
    have hyoung_pt : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
        ‖projSub n k x‖ ^ (p * α + 1) * ‖x‖ ^ (p * β) * ‖gradient w x‖ ≤
          p * ((c ^ (1 - p) / p) *
              (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) +
            (c / q) * (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p)) := by
      have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∈ anisotropicOpen n k := by
        rw [ae_iff]
        simpa [mem_anisotropicOpen_iff] using volume_projSub_eq_zero hk1 hkn.le
      filter_upwards [hae] with x hx
      have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
      have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx
      set f₁ : ℝ := ‖projSub n k x‖ ^ (α + 1) * ‖x‖ ^ β * ‖gradient v x‖
      set f₂ : ℝ := ‖projSub n k x‖ ^ ((p - 1) * α) * ‖x‖ ^ ((p - 1) * β) * |v x| ^ (p - 1)
      have hf₁_nn : 0 ≤ f₁ := by positivity
      have hf₂_nn : 0 ≤ f₂ := by positivity
      have hy := Real.young_inequality_of_nonneg (mul_nonneg ht_pos.le hf₁_nn)
        (mul_nonneg (inv_nonneg.mpr ht_pos.le) hf₂_nn) hpq
      have hprod : (t * f₁) * (t⁻¹ * f₂) =
          ‖projSub n k x‖ ^ (p * α + 1) * ‖x‖ ^ (p * β) * (|v x| ^ (p - 1) * ‖gradient v x‖) := by
        have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
        have hs_comb : ‖projSub n k x‖ ^ (α + 1) * ‖projSub n k x‖ ^ ((p - 1) * α) =
            ‖projSub n k x‖ ^ (p * α + 1) := by
          rw [← Real.rpow_add hs]; congr 1; ring
        have hr_comb : ‖x‖ ^ β * ‖x‖ ^ ((p - 1) * β) = ‖x‖ ^ (p * β) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        calc (t * f₁) * (t⁻¹ * f₂)
            = (t * t⁻¹) * ((‖projSub n k x‖ ^ (α + 1) * ‖projSub n k x‖ ^ ((p - 1) * α)) *
                (‖x‖ ^ β * ‖x‖ ^ ((p - 1) * β)) * (|v x| ^ (p - 1) * ‖gradient v x‖)) := by
              dsimp only [f₁, f₂]; ring
          _ = ‖projSub n k x‖ ^ (p * α + 1) * ‖x‖ ^ (p * β) *
                (|v x| ^ (p - 1) * ‖gradient v x‖) := by rw [h1, one_mul, hs_comb, hr_comb]
      have hf₁_p : (t * f₁) ^ p =
          c ^ (1 - p) * (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) := by
        rw [Real.mul_rpow ht_pos.le hf₁_nn, htp]
        congr 1
        dsimp only [f₁]
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _))
            (norm_nonneg _),
          Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hs.le, ← Real.rpow_mul hr.le, mul_comm (α + 1) p, mul_comm β p]
      have hf₂_q : (t⁻¹ * f₂) ^ q =
          c * (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p) := by
        rw [Real.mul_rpow (inv_nonneg.mpr ht_pos.le) hf₂_nn, htq]
        congr 1
        dsimp only [f₂]
        have hsub_mul : (p - 1) * q = p := hpq.sub_one_mul_conj
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _))
            (Real.rpow_nonneg (abs_nonneg _) _),
          Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hs.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul (abs_nonneg _),
          hsub_mul, show (p - 1) * α * q = p * α by nlinarith,
          show (p - 1) * β * q = p * β by nlinarith]
      rw [hprod, hf₁_p, hf₂_q] at hy
      rw [hgrad_w x]
      have hmul := mul_le_mul_of_nonneg_left hy hp0.le
      calc ‖projSub n k x‖ ^ (p * α + 1) * ‖x‖ ^ (p * β) * (p * |v x| ^ (p - 1) * ‖gradient v x‖)
          = p * (‖projSub n k x‖ ^ (p * α + 1) * ‖x‖ ^ (p * β) *
              (|v x| ^ (p - 1) * ‖gradient v x‖)) := by ring
        _ ≤ p * (c ^ (1 - p) *
              (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) / p +
              c * (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p) / q) := hmul
        _ = p * ((c ^ (1 - p) / p) *
              (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) +
            (c / q) * (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p)) := by ring
    have hint_rhs : Integrable
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          p * ((c ^ (1 - p) / p) *
              (‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p) +
            (c / q) * (‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p))) :=
      ((hint_g.const_mul _).add (hint_u.const_mul _)).const_mul p
    have hstep2 := integral_mono_ae hint_wgrad hint_rhs hyoung_pt
    rw [integral_const_mul, integral_add (hint_g.const_mul _) (hint_u.const_mul _),
      integral_const_mul, integral_const_mul] at hstep2
    simp_rw [hw_abs] at hstep1
    have hstep3 := hstep1.trans hstep2
    set Iu := ∫ x, ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |v x| ^ p
    set Ig := ∫ x, ‖projSub n k x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient v x‖ ^ p
    have hC₁_eq : C₁ = p * c := by
      dsimp only [c]
      field_simp [hp0.ne']
    have h1 : c * (1 - 1 / q) * Iu ≤ (c ^ (1 - p) / p) * Ig := by
      have hdiv_p : c * Iu ≤ (c ^ (1 - p) / p) * Ig + (c / q) * Iu := by
        rw [hC₁_eq] at hstep3
        nlinarith
      have hlin : c * (1 - 1 / q) * Iu = c * Iu - (c / q) * Iu := by ring
      linarith
    have hinv_sub : 1 - 1 / q = 1 / p := by
      have hsum : p⁻¹ + q⁻¹ = 1 := (Real.holderConjugate_iff.mp hpq).2
      simp only [one_div]
      linarith
    rw [hinv_sub] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p * c ^ (p - 1))
    have hcp1 : p * c ^ (p - 1) * (c * (1 / p) * Iu) = C * Iu := by
      have hcp : c ^ (p - 1) * c = C := by
        dsimp only [C]
        rw [← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
      calc p * c ^ (p - 1) * (c * (1 / p) * Iu)
          = (p * (1 / p)) * (c ^ (p - 1) * c) * Iu := by ring
        _ = C * Iu := by rw [mul_one_div_cancel hp0.ne', one_mul, hcp]
    have hcp2 : p * c ^ (p - 1) * (c ^ (1 - p) / p * Ig) = Ig := by
      have hc0 : c ^ (p - 1) * c ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hc_pos, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
      calc p * c ^ (p - 1) * (c ^ (1 - p) / p * Ig)
          = (p / p) * (c ^ (p - 1) * c ^ (1 - p)) * Ig := by ring
        _ = Ig := by rw [div_self hp0.ne', hc0, one_mul, one_mul]
    rw [hcp1, hcp2] at hmul
    exact hmul

/-- `eLpNorm` form of unconditional existence in the general-`k` anisotropic `L^p` Hardy
inequality. -/
theorem theorem_B_existence_eLpNorm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α) (hαβ : -(n : ℝ) < p * (α + β)) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      ENNReal.ofReal C *
          eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x) (ENNReal.ofReal p) volume ≤
        eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x)
          (ENNReal.ofReal p) volume := by
  obtain ⟨C₀, hC₀, hB⟩ := theorem_B_existence hk1 hkn hp hα hαβ
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀ _, fun u hu hsupp ↦ ?_⟩
  exact anisotropic_hardy_eLpNorm_of_integral hk1 hkn hp hα hαβ hC₀.le hu hsupp (hB u hu hsupp)

/-- Unconditional existence of a positive constant `C > 0` in the codimension-one anisotropic
`L^p` Hardy inequality for all `2 ≤ n`, `1 ≤ p`, `1 - n < p * α`, and `-n < p * (α + β)`. -/
theorem theorem_A_li_yan {n : ℕ} (hn : 2 ≤ n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 1 - (n : ℝ) < p * α) (hαβ : -(n : ℝ) < p * (α + β)) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      C * (∫ x, ‖projPrime n x‖ ^ (p * α) * ‖x‖ ^ (p * β) * |u x| ^ p) ≤
        ∫ x, ‖projPrime n x‖ ^ (p * (α + 1)) * ‖x‖ ^ (p * β) * ‖gradient u x‖ ^ p := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simpa only [projPrime_def] using
    theorem_B_existence hk1 hkn hp (by linarith) hαβ

/-- `eLpNorm` form of unconditional existence in the codimension-one anisotropic `L^p` Hardy
inequality: `‖|x|^β |x'|^{α+1} ∇u‖_{L^p(ℝ^n)} ≥ C ‖|x|^β |x'|^α u‖_{L^p(ℝ^n)}`. -/
theorem theorem_A_li_yan_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {p α β : ℝ} (hp : 1 ≤ p) (hα : 1 - (n : ℝ) < p * α) (hαβ : -(n : ℝ) < p * (α + β)) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      ENNReal.ofReal C *
          eLpNorm (fun x ↦ ‖x‖ ^ β * ‖projPrime n x‖ ^ α * u x) (ENNReal.ofReal p) volume ≤
        eLpNorm (fun x ↦ (‖x‖ ^ β * ‖projPrime n x‖ ^ (α + 1)) • gradient u x)
          (ENNReal.ofReal p) volume := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simpa only [projPrime_def] using
    theorem_B_existence_eLpNorm hk1 hkn hp (by linarith) hαβ

end ExistenceTheorems

section WeightedL1Hardy

/-- Weighted $L^1$ Hardy inequality on an open subset `Ω ⊆ EuclideanSpace ℝ (Fin n)` for a
nonnegative `C¹` weight `V` and a profile `f` with locally Lipschitz nonvanishing gradient on `Ω`
(in particular every `f ∈ C^{1,1}(Ω)` with `∇f ≠ 0`):
`-∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖gradient f y‖⁻¹) • gradient f y) x * |u x| ≤
  ∫ x in Ω, V x * ‖gradient u x‖`. -/
theorem hardy_l1_of_locallyLipschitz_gradient {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V Ω)
    (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgf : LocallyLipschitzOn Ω (gradient f)) (hgrad_ne : ∀ x ∈ Ω, gradient f x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) :
    -(∫ x in Ω,
        euclideanDiv (fun y ↦ (V y * ‖gradient f y‖⁻¹) • gradient f y) x * |u x|) ≤
      ∫ x in Ω, V x * ‖gradient u x‖ :=
  setIntegral_mul_norm_gradient_ge_hardy_one_of_locallyLipschitzOn hΩ hV hV_nonneg hgf hgrad_ne
    hu hsupp hsub

end WeightedL1Hardy

end Papers.arxiv_2411_12322
