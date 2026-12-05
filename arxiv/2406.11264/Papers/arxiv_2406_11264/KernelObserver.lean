module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.CharCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Closed-Form Observer Backstepping Kernels `m` and `n`

Defines the closed-form forward and inverse observer backstepping kernels `kernelM` (`m`, §4
Lemma `kernel proposition`) and `kernelN` (`n`, equation `(31)`) via the parametric family
`M_gen μ`, proves `C^∞(ℝ²)` regularity, verifies `IsKernelMTypeSolOn` for `(22)` and `(31)`,
proves the Bessel `J₁` formula from Lemma `kernel proposition` (`kernelM_eq_besselJ`), and proves
the uniform sharp bound `kernelMaxNorm (kernelM c₀) = c₀ / 2` (cf. `(23)`).

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §4 `(22)`,
  Lemma `kernel proposition`, `(23)`, Lemma `lem.2'` `(31)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Parametric and Closed-Form Observer Kernels `M_gen`, `kernelM`, `kernelN` -/

/-- Parametric closed-form observer kernel `M_gen μ (x, z)` from §4 Lemma `kernel proposition`. -/
def M_gen (μ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (μ / 2) * (1 - p.1) * regHypE 1 (-μ * ((1 - p.2) ^ 2 - (1 - p.1) ^ 2) / 4)

/-- Closed-form observer backstepping kernel `m(x, z)` from §4 Lemma `kernel proposition`. -/
def kernelM (c₀ : ℝ) (p : ℝ × ℝ) : ℝ := M_gen c₀ p

/-- Closed-form inverse observer kernel `n(x, z) = -M_gen(-c₀)(x, z)` for `(31)`. -/
def kernelN (c₀ : ℝ) (p : ℝ × ℝ) : ℝ := -M_gen (-c₀) p

theorem M_gen_def (μ : ℝ) (p : ℝ × ℝ) :
    M_gen μ p = (μ / 2) * (1 - p.1) * regHypE 1 (-μ * ((1 - p.2) ^ 2 - (1 - p.1) ^ 2) / 4) := by
  rfl

theorem kernelM_def (c₀ : ℝ) (p : ℝ × ℝ) : kernelM c₀ p = M_gen c₀ p := by rfl

theorem kernelN_def (c₀ : ℝ) (p : ℝ × ℝ) : kernelN c₀ p = -M_gen (-c₀) p := by rfl

private theorem M_gen_eq_char (μ : ℝ) (p : ℝ × ℝ) :
    M_gen μ p = (μ / 4) * linWave (-1) (-μ) (2 - p.1 - p.2, p.1 - p.2) := by
  rw [M_gen_def, linWave_def]
  have h1 : (2 - p.1 - p.2) + (-1) * (p.1 - p.2) = 2 * (1 - p.1) := by ring
  have h2 : (-μ) * (2 - p.1 - p.2) * (p.1 - p.2) / 4 =
      -μ * ((1 - p.2) ^ 2 - (1 - p.1) ^ 2) / 4 := by ring
  rw [h1, h2]
  ring

/-- `M_gen μ` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_M_gen (μ : ℝ) : ContDiff ℝ ∞ (M_gen μ) := by
  have heq : M_gen μ = fun p ↦ (μ / 4) * linWave (-1) (-μ) (2 - p.1 - p.2, p.1 - p.2) := by
    ext p; exact M_gen_eq_char μ p
  rw [heq]
  exact contDiff_const.mul ((contDiff_linWave (-1) (-μ)).comp (by fun_prop))

/-- `M_gen μ` satisfies `IsKernelMTypeSolOn μ (-(μ / 2))`. -/
theorem isKernelMTypeSolOn_M_gen (μ : ℝ) :
    IsKernelMTypeSolOn μ (-(μ / 2)) (M_gen μ) := by
  have hCD : ContDiff ℝ ∞ (M_gen μ) := contDiff_M_gen μ
  have hCD2 : ContDiff ℝ 2 (M_gen μ) := hCD.of_le (by simp)
  rw [isKernelMTypeSolOn_iff]
  refine ⟨hCD2.contDiffOn, ?_, ?_, ?_⟩
  · intro p hp
    rw [triPartialFst_triPartialFst_eq_of_contDiff hCD2 hp,
      triPartialSnd_triPartialSnd_eq_of_contDiff hCD2 hp]
    let F : ℝ × ℝ → ℝ := fun q ↦ (μ / 4) * linWave (-1) (-μ) q
    have hF_cd : ContDiff ℝ 2 F := (contDiff_const.mul (contDiff_linWave (-1) (-μ))).of_le (by simp)
    have hF_char : ∀ ξ η : ℝ, partialFst (partialSnd F) (ξ, η) = (-μ / 4) * F (ξ, η) := by
      intro ξ η
      have hlw_pS : ContDiff ℝ 1 (partialSnd (linWave (-1) (-μ))) :=
        contDiff_partialSnd (n := 1) ((contDiff_linWave (-1) (-μ)).of_le (by simp))
      have hS_eq : (fun u ↦ partialSnd F (u, η)) =
          fun u ↦ (μ / 4) * partialSnd (linWave (-1) (-μ)) (u, η) := by
        ext u
        have h := (((contDiff_linWave (-1) (-μ)).differentiable (by simp)
          (u, η)).hasFDerivAt.hasDerivAt_snd).const_mul (μ / 4)
        rw [partialSnd_def]
        change deriv (fun y ↦ (μ / 4) * linWave (-1) (-μ) (u, y)) η = _
        have hd : deriv (fun y ↦ (μ / 4) * linWave (-1) (-μ) (u, y)) η =
            (μ / 4) * (fderiv ℝ (linWave (-1) (-μ)) (u, η) (0, 1)) := h.deriv
        rw [hd, ← ((contDiff_linWave (-1) (-μ)).differentiable (by simp)
          (u, η)).hasFDerivAt.partialSnd_eq]
      have d1 : HasDerivAt (fun u ↦ (μ / 4) * partialSnd (linWave (-1) (-μ)) (u, η))
          ((μ / 4) * partialFst (partialSnd (linWave (-1) (-μ))) (ξ, η)) ξ := by
        have h := ((hlw_pS.differentiable one_ne_zero (ξ, η)).hasFDerivAt.hasDerivAt_fst).const_mul
          (μ / 4)
        simpa [((hlw_pS.differentiable one_ne_zero (ξ, η)).hasFDerivAt.partialFst_eq)] using h
      rw [partialFst_def]
      change deriv (fun u ↦ partialSnd F (u, η)) ξ = _
      rw [hS_eq, d1.deriv, partialFst_partialSnd_linWave]
      dsimp [F]
      ring
    have heqM : M_gen μ = fun q ↦ F (2 - q.1 - q.2, q.1 - q.2) := by
      ext q; exact M_gen_eq_char μ q
    rw [heqM]
    simpa using wave_of_char_bwd hF_cd (-μ) hF_char p.1 p.2
  · intro x hx
    have hxx : (x, x) ∈ kernelTriangle := by simp [hx.1, hx.2]
    rw [triPartialFst_eq_of_contDiff hCD2 hxx, triPartialSnd_eq_of_contDiff hCD2 hxx]
    have hdiag : (fun s : ℝ ↦ M_gen μ (s, s)) = fun s : ℝ ↦ (μ / 2) * (1 - s) := by
      ext s; simp [M_gen_def]
    have hline : HasDerivAt (fun s : ℝ ↦ M_gen μ (s, s))
        (partialFst (M_gen μ) (x, x) + partialSnd (M_gen μ) (x, x)) x := by
      have h := hasDerivAt_comp_curve isOpen_univ (hCD.of_le (by simp)).contDiffOn
        (x := id) (y := id) (x' := 1) (y' := 1) (t := x) (mem_univ _)
        (hasDerivAt_id x) (hasDerivAt_id x)
      simpa using h
    have hlin : HasDerivAt (fun s : ℝ ↦ (μ / 2) * (1 - s)) (-(μ / 2)) x := by
      have h := ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul (μ / 2)
      simpa using h
    rw [hdiag] at hline
    exact hline.unique hlin
  · intro z _
    simp [M_gen_def]

/-- `kernelM c₀` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_kernelM (c₀ : ℝ) : ContDiff ℝ ∞ (kernelM c₀) :=
  contDiff_M_gen c₀

/-- `kernelN c₀` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_kernelN (c₀ : ℝ) : ContDiff ℝ ∞ (kernelN c₀) :=
  (contDiff_M_gen (-c₀)).neg

/-- `kernelM c₀` solves `(22)`. -/
theorem kernelM_isKernelMTypeSolOn (c₀ : ℝ) :
    IsKernelMTypeSolOn c₀ (-(c₀ / 2)) (kernelM c₀) :=
  isKernelMTypeSolOn_M_gen c₀

/-- `kernelN c₀` solves `(31)`. -/
theorem kernelN_isKernelMTypeSolOn (c₀ : ℝ) :
    IsKernelMTypeSolOn (-c₀) (-(c₀ / 2)) (kernelN c₀) := by
  have hM := isKernelMTypeSolOn_M_gen (-c₀)
  rw [isKernelMTypeSolOn_iff] at hM ⊢
  have hN_eq : kernelN c₀ = fun p ↦ -M_gen (-c₀) p := funext (kernelN_def c₀)
  have hCD : ContDiff ℝ 2 (M_gen (-c₀)) := (contDiff_M_gen (-c₀)).of_le (by simp)
  have hCDN : ContDiff ℝ 2 (kernelN c₀) := by rw [hN_eq]; exact hCD.neg
  have hp1 : ∀ p, partialFst (kernelN c₀) p = -partialFst (M_gen (-c₀)) p := fun p ↦ by
    rw [hN_eq, partialFst_neg]
  have hp2 : ∀ p, partialSnd (kernelN c₀) p = -partialSnd (M_gen (-c₀)) p := fun p ↦ by
    rw [hN_eq, partialSnd_neg]
  have hp11 : ∀ p, partialFst (partialFst (kernelN c₀)) p =
      -partialFst (partialFst (M_gen (-c₀))) p := fun p ↦ by
    have : partialFst (kernelN c₀) = fun q ↦ -partialFst (M_gen (-c₀)) q := funext hp1
    rw [this, partialFst_neg]
  have hp22 : ∀ p, partialSnd (partialSnd (kernelN c₀)) p =
      -partialSnd (partialSnd (M_gen (-c₀))) p := fun p ↦ by
    have : partialSnd (kernelN c₀) = fun q ↦ -partialSnd (M_gen (-c₀)) q := funext hp2
    rw [this, partialSnd_neg]
  refine ⟨hM.1.neg, fun p hp ↦ ?_, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hM_eq := hM.2.1 p hp
    rw [triPartialFst_triPartialFst_eq_of_contDiff hCD hp,
      triPartialSnd_triPartialSnd_eq_of_contDiff hCD hp] at hM_eq
    rw [triPartialFst_triPartialFst_eq_of_contDiff hCDN hp,
      triPartialSnd_triPartialSnd_eq_of_contDiff hCDN hp, hp11, hp22, kernelN_def]
    linarith
  · have hxx : (x, x) ∈ kernelTriangle := by simp [hx.1, hx.2]
    have hM_eq := hM.2.2.1 x hx
    rw [triPartialFst_eq_of_contDiff hCD hxx, triPartialSnd_eq_of_contDiff hCD hxx] at hM_eq
    rw [triPartialFst_eq_of_contDiff hCDN hxx, triPartialSnd_eq_of_contDiff hCDN hxx, hp1, hp2]
    linarith
  · simp [kernelN_def, hM.2.2.2 z hz]

@[simp]
theorem kernelM_diag (c₀ x : ℝ) : kernelM c₀ (x, x) = (c₀ / 2) * (1 - x) := by
  simp [kernelM_def, M_gen_def]

theorem kernelM_zero_zero (c₀ : ℝ) : kernelM c₀ (0, 0) = c₀ / 2 := by
  simp

/-- Closed-form Bessel `J₁` formula (Lemma `kernel proposition`) for `kernelM c₀ (x, z)` when
`0 < c₀` and `z < x ≤ 1`. -/
theorem kernelM_eq_besselJ {c₀ : ℝ} (hc₀ : 0 < c₀) {x z : ℝ} (hzx : z < x) (hx1 : x ≤ 1) :
    kernelM c₀ (x, z) =
      c₀ * (1 - x) *
        (Real.besselJ 1 (√(c₀ * (z ^ 2 - x ^ 2 + 2 * (x - z)))) /
          √(c₀ * (z ^ 2 - x ^ 2 + 2 * (x - z)))) := by
  have hpoly : z ^ 2 - x ^ 2 + 2 * (x - z) = (1 - z) ^ 2 - (1 - x) ^ 2 := by ring
  have hfact : (1 - z) ^ 2 - (1 - x) ^ 2 = (x - z) * (2 - x - z) := by ring
  have h1 : 0 < x - z := by linarith
  have h2 : 0 < 2 - x - z := by linarith
  have hdiff_pos : 0 < (1 - z) ^ 2 - (1 - x) ^ 2 := by rw [hfact]; positivity
  have hprod_pos : 0 < c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) := by positivity
  have hw_pos : 0 < c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4 := by positivity
  have h1J := regHypE_one_neg_eq_besselJ_div hw_pos
  have hw_sq : 2 * √(c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4) =
      √(c₀ * (z ^ 2 - x ^ 2 + 2 * (x - z))) := by
    rw [hpoly, show c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4 =
      (c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2)) * (1 / 2) ^ 2 by ring,
      Real.sqrt_mul hprod_pos.le, Real.sqrt_sq (by norm_num)]
    ring
  have hw_half : √(c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4) =
      √(c₀ * (z ^ 2 - x ^ 2 + 2 * (x - z))) / 2 := by linarith
  rw [kernelM_def, M_gen_def]
  have hneg : -c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4 =
      -(c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4) := by ring
  rw [hneg, h1J, hw_sq, hw_half]
  have hs_ne : √(c₀ * (z ^ 2 - x ^ 2 + 2 * (x - z))) ≠ 0 := by
    rw [hpoly]; exact (Real.sqrt_pos.2 hprod_pos).ne'
  field_simp [hs_ne]

/-- Uniform kernel bound `max_{(x,z) ∈ D} |m(x, z)| = c₀ / 2 = m(0, 0)` (cf. `(23)`). -/
theorem kernelMaxNorm_kernelM {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    kernelMaxNorm (kernelM c₀) = c₀ / 2 := by
  have hle : kernelMaxNorm (kernelM c₀) ≤ c₀ / 2 := by
    rw [kernelMaxNorm_def]
    refine csSup_le ⟨|kernelM c₀ (0, 0)|, (0, 0), by simp, rfl⟩ ?_
    rintro _ ⟨⟨x, z⟩, hD, rfl⟩
    rw [mem_kernelTriangle_iff] at hD
    have hw : 0 ≤ c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4 := by
      have : (1 - z) ^ 2 - (1 - x) ^ 2 = (x - z) * (2 - x - z) := by ring
      rw [this]
      have h1 : 0 ≤ x - z := by linarith [hD.2.1]
      have h2 : 0 ≤ 2 - x - z := by linarith [hD.1, hD.2.1, hD.2.2]
      positivity
    have hE := abs_regHypE_one_neg_le hw
    change |kernelM c₀ (x, z)| ≤ c₀ / 2
    rw [kernelM_def, M_gen_def, abs_mul, abs_mul]
    have hneg : -c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4 =
        -(c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4) := by ring
    have hc_nn : 0 ≤ c₀ / 2 := div_nonneg hc₀ zero_le_two
    rw [hneg, abs_of_nonneg hc_nn, abs_of_nonneg (sub_nonneg.2 hD.2.2)]
    calc (c₀ / 2) * (1 - x) * |regHypE 1 (-(c₀ * ((1 - z) ^ 2 - (1 - x) ^ 2) / 4))|
        ≤ (c₀ / 2) * (1 - x) * 1 :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg hc_nn (sub_nonneg.2 hD.2.2))
      _ = (c₀ / 2) * (1 - x) := mul_one _
      _ ≤ (c₀ / 2) * 1 := mul_le_mul_of_nonneg_left (by linarith [hD.1, hD.2.1]) hc_nn
      _ = c₀ / 2 := mul_one _
  have hge : c₀ / 2 ≤ kernelMaxNorm (kernelM c₀) := by
    have hle0 := abs_le_kernelMaxNorm_of_continuousOn
      (contDiff_kernelM c₀).continuous.continuousOn (p := (0, 0)) (by simp)
    rw [kernelM_zero_zero, abs_of_nonneg (div_nonneg hc₀ zero_le_two)] at hle0
    exact hle0
  exact le_antisymm hle hge

theorem kernelMaxNorm_kernelM_eq_eval_zero {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    kernelMaxNorm (kernelM c₀) = kernelM c₀ (0, 0) := by
  rw [kernelMaxNorm_kernelM hc₀, kernelM_zero_zero]

end Papers.arxiv_2406_11264
